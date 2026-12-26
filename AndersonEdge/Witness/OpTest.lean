module

public import AndersonEdge.Witness.Extension

/-!
# The operator test of a chart

§41.2 [inw:35.2]: the Gaussian form `XᵀL₀⁻¹X` of a square, the constant form `1ᵀL₀⁻¹1`, and the
test that the extension of the pencil at a late time has row sums at most `2` for every small
point shift, with its failure probability.
-/

@[expose] public section

open Matrix MeasureTheory Anderson2D.Grid
open AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

/-- The second moments of the standard Gaussian law, used in §41.2 [inw:35.2]. -/
private lemma opTest_moment {ι : Type*} [Fintype ι] [DecidableEq ι] (x z : ι) :
    Integrable (fun X : ι → ℝ => X x * X z) (stdGauss ι) ∧
      ∫ X, X x * X z ∂stdGauss ι = if x = z then 1 else 0 := by
  set γ := ProbabilityTheory.gaussianReal 0 1 with hγ
  set f : ι → ℝ → ℝ := fun i t => (if i = x then t else 1) * (if i = z then t else 1) with hf
  have hprod : ∀ X : ι → ℝ, ∏ i, f i (X i) = X x * X z := by
    intro X
    simp only [hf, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have h1 : Integrable (fun t : ℝ => t) γ :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  have h2 : Integrable (fun t : ℝ => t * t) γ := by
    have := (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    simpa only [id_eq, sq] using this
  have m1 : ∫ t, t ∂γ = 0 := ProbabilityTheory.integral_id_gaussianReal
  have m2 : ∫ t, t * t ∂γ = 1 := by
    have h := ProbabilityTheory.variance_of_integral_eq_zero (μ := γ) (X := id)
      measurable_id.aemeasurable m1
    rw [hγ, ProbabilityTheory.variance_id_gaussianReal, ← hγ] at h
    simpa only [id_eq, sq, NNReal.coe_one] using h.symm
  have hint : ∀ i, Integrable (f i) γ := by
    intro i
    simp only [hf]
    split_ifs
    · exact h2
    · simpa only [mul_one] using h1
    · simpa only [one_mul] using h1
    · simpa only [mul_one] using integrable_const (1 : ℝ)
  refine ⟨?_, ?_⟩
  · have h := Integrable.fintype_prod (μ := fun _ : ι => γ) hint
    simp only [hprod] at h
    exact h
  · have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) f (μ := fun _ : ι => γ)
    simp only [hprod] at h
    refine h.trans ?_
    split_ifs with hxz
    · refine Finset.prod_eq_one fun i _ => ?_
      simp only [hf, ← hxz]
      split_ifs
      · exact m2
      · simp
    · refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      simp only [hf, ite_true, ite_eq_right hxz, mul_one]
      exact m1

/-- `L₀` is symmetric, §41.2 [inw:35.2]. -/
private lemma opTest_transpose (n : ℕ) : (dirKin ℝ n)ᵀ = dirKin ℝ n := by
  ext x z
  simp only [transpose_apply, dirKin, of_apply, eq_comm (a := z), abs_sub_comm (z.1.val : ℤ),
    abs_sub_comm (z.2.val : ℤ)]

/-- The kinetic form at a real vector is the real quadratic form of `L₀`, §41.2 [inw:35.2]. -/
private lemma opTest_kinForm (n : ℕ) (g : Sq n → ℝ) :
    kinForm (cvec g) = g ⬝ᵥ (dirKin ℝ n *ᵥ g) := by
  have e : ∀ x z : Sq n, dirKin ℂ n x z = (dirKin ℝ n x z : ℂ) := by
    intro x z
    simp only [dirKin, of_apply]
    split_ifs <;> norm_num
  have h : star (cvec g) ⬝ᵥ (dirKin ℂ n *ᵥ cvec g) =
      ((g ⬝ᵥ (dirKin ℝ n *ᵥ g) : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, Pi.star_apply, cvec, e, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_sum, Complex.ofReal_mul]
  rw [kinForm, h, Complex.ofReal_re]

/-- The form of `L₀⁻¹` on a square of side `n`: it is nonnegative, at most `Cn²|g|²`, and its
diagonal entries are at most `C(1 + log n)`, §41.2 [inw:35.2]. -/
private lemma opTest_inverse : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    (∀ g : Sq n → ℝ, 0 ≤ g ⬝ᵥ ((dirKin ℝ n)⁻¹ *ᵥ g)) ∧
    (∀ g : Sq n → ℝ, g ⬝ᵥ ((dirKin ℝ n)⁻¹ *ᵥ g) ≤ C * n ^ 2 * ∑ x, g x ^ 2) ∧
    ∀ x, (dirKin ℝ n)⁻¹ x x ≤ C * (1 + Real.log n) := by
  obtain ⟨C, hC, H⟩ := dirKin_inverse
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨hu, hcoer, hdiag⟩ := H n hn
  have hc : 0 < C * (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have key : ∀ g : Sq n → ℝ, 0 ≤ g ⬝ᵥ ((dirKin ℝ n)⁻¹ *ᵥ g) ∧
      g ⬝ᵥ ((dirKin ℝ n)⁻¹ *ᵥ g) ≤ C * n ^ 2 * ∑ x, g x ^ 2 := by
    intro g
    obtain ⟨h, hh⟩ : ∃ h : Sq n → ℝ, h = (dirKin ℝ n)⁻¹ *ᵥ g := ⟨_, rfl⟩
    have hLh : dirKin ℝ n *ᵥ h = g := by
      rw [hh, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    have h1 : ∑ x, h x ^ 2 ≤ C * n ^ 2 * (g ⬝ᵥ h) := by
      have h2 := hcoer (cvec h)
      rw [opTest_kinForm, vlen, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), hLh,
        dotProduct_comm] at h2
      simpa only [cvec, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h2
    have h0 : 0 ≤ g ⬝ᵥ h :=
      nonneg_of_mul_nonneg_right ((Finset.sum_nonneg fun i _ => sq_nonneg (h i)).trans h1) hc
    have hs : 0 ≤ ∑ x, g x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs : (g ⬝ᵥ h) ^ 2 ≤ (∑ x, g x ^ 2) * ∑ x, h x ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g h
    have h3 : (g ⬝ᵥ h) * (g ⬝ᵥ h) ≤ (C * n ^ 2 * ∑ x, g x ^ 2) * (g ⬝ᵥ h) := by
      rw [← sq]
      refine (hcs.trans (mul_le_mul_of_nonneg_left h1 hs)).trans_eq ?_
      ring
    rw [← hh]
    refine ⟨h0, ?_⟩
    rcases h0.eq_or_lt with h4 | h4
    · rw [← h4]
      exact mul_nonneg hc.le hs
    · exact le_of_mul_le_mul_right h3 h4
  exact ⟨fun g => (key g).1, fun g => (key g).2, fun x => (hdiag x).1⟩

/-- Cauchy–Schwarz for a symmetric real matrix with a nonnegative quadratic form,
§41.2 [inw:35.2]. -/
private lemma opTest_cs {σ : Type*} [Fintype σ] {G : Matrix σ σ ℝ} (hG : Gᵀ = G)
    (h0 : ∀ g : σ → ℝ, 0 ≤ g ⬝ᵥ (G *ᵥ g)) (g h : σ → ℝ) :
    (g ⬝ᵥ (G *ᵥ h)) ^ 2 ≤ (g ⬝ᵥ (G *ᵥ g)) * (h ⬝ᵥ (G *ᵥ h)) := by
  have e : h ⬝ᵥ (G *ᵥ g) = g ⬝ᵥ (G *ᵥ h) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hG, dotProduct_comm]
  have hq : ∀ t : ℝ, 0 ≤ (h ⬝ᵥ (G *ᵥ h)) * (t * t) + 2 * (g ⬝ᵥ (G *ᵥ h)) * t +
      g ⬝ᵥ (G *ᵥ g) := by
    intro t
    have := h0 (g + t • h)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, e] at this
    linarith
  have := discrim_le_zero hq
  unfold discrim at this
  nlinarith

/-- The Gaussian form `XᵀL₀⁻¹X` on a square of side `n` exceeds `Cpn²(1 + log n)` with probability
at most `e^{−p}`, §41.2 [inw:35.2]. -/
theorem kin_tail : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (p : ℝ), 0 < n → 1 ≤ p →
    stdGauss (Sq n) {X | C * p * n ^ 2 * (1 + Real.log n) < X ⬝ᵥ ((dirKin ℝ n)⁻¹ *ᵥ X)} ≤
      ENNReal.ofReal (Real.exp (-p)) := by
  obtain ⟨C, hC, H⟩ := opTest_inverse
  refine ⟨8 * C, by positivity, fun n p hn hp => ?_⟩
  have : IsProbabilityMeasure (stdGauss (Sq n)) := by unfold stdGauss; infer_instance
  obtain ⟨hpos, hop, hdiag⟩ := H n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_natCast_nonneg n
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Sq n) (Sq n) ℝ, G = (dirKin ℝ n)⁻¹ := ⟨_, rfl⟩
  rw [← hG] at hpos hop hdiag ⊢
  have hsym : Gᵀ = G := by rw [hG, transpose_nonsing_inv, opTest_transpose]
  obtain ⟨φ, hφ⟩ : ∃ φ : (Sq n → ℝ) → ℝ, ∀ X, φ X = √(X ⬝ᵥ (G *ᵥ X)) :=
    ⟨_, fun _ => rfl⟩
  have hφ0 : ∀ X, 0 ≤ φ X := fun X => (hφ X).symm ▸ Real.sqrt_nonneg _
  have hφ2 : ∀ X, φ X ^ 2 = X ⬝ᵥ (G *ᵥ X) := fun X => by rw [hφ, Real.sq_sqrt (hpos X)]
  set lam : ℝ := √C * n with hlam
  have hlam0 : 0 < lam := mul_pos (Real.sqrt_pos.2 hC) hnR
  have hlam2 : lam ^ 2 = C * n ^ 2 := by rw [hlam, mul_pow, Real.sq_sqrt hC.le]
  have hbd : ∀ Z, φ Z ≤ lam * √(∑ i, Z i ^ 2) := by
    intro Z
    rw [hφ, Real.sqrt_le_left (by positivity), mul_pow, hlam2,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hop Z
  have htri : ∀ Y Z, φ (Y + Z) ≤ φ Y + φ Z := by
    intro Y Z
    have h1 : Y ⬝ᵥ (G *ᵥ Z) ≤ φ Y * φ Z := by
      rw [hφ, hφ, ← Real.sqrt_mul (hpos Y)]
      exact Real.le_sqrt_of_sq_le (opTest_cs hsym hpos Y Z)
    have e : Z ⬝ᵥ (G *ᵥ Y) = Y ⬝ᵥ (G *ᵥ Z) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
    refine (sq_le_sq₀ (hφ0 _) (add_nonneg (hφ0 _) (hφ0 _))).1 ?_
    rw [add_sq, hφ2, hφ2, hφ2]
    simp only [mulVec_add, add_dotProduct, dotProduct_add, e]
    linarith
  have hneg : ∀ Z, φ (-Z) = φ Z := fun Z => by
    rw [hφ, hφ, mulVec_neg, neg_dotProduct_neg]
  have hlip : ∀ X Y, |φ X - φ Y| ≤ lam * √(∑ i, (X i - Y i) ^ 2) := by
    intro X Y
    have h := hbd (X - Y)
    simp only [Pi.sub_apply] at h
    have h1 := htri Y (X - Y)
    rw [add_sub_cancel] at h1
    have h2 := htri X (-(X - Y))
    rw [hneg, show X + -(X - Y) = Y by abel] at h2
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  set s : ℝ := lam * √(2 * p) with hs
  set t : ℝ := √(2 * p) / lam with ht
  obtain ⟨hint, hexp, hmgf⟩ := gauss_conc φ lam t hlam0.le hlip
  set a := ∫ X, φ X ∂stdGauss (Sq n) with ha
  have h2p : √(2 * p) * √(2 * p) = 2 * p := Real.mul_self_sqrt (by linarith)
  have hts : t * s = 2 * p := by
    rw [ht, hs, div_mul_eq_mul_div, ← mul_assoc, mul_comm (√(2 * p)) lam, mul_assoc,
      mul_div_cancel_left₀ _ hlam0.ne', h2p]
  have htn : t ^ 2 * lam ^ 2 / 2 = p := by
    rw [ht, div_pow, sq (√(2 * p)), h2p]; field_simp
  have ha0 : 0 ≤ a := integral_nonneg hφ0
  have hmean : a ^ 2 ≤ C * n ^ 2 * (1 + Real.log n) := by
    have hfun : (fun X => φ X ^ 2) = fun X => ∑ x, ∑ z, X x * X z * G x z := by
      funext X
      rw [hφ2]
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
    have hterm : ∀ x z : Sq n, Integrable (fun X : Sq n → ℝ => X x * X z * G x z)
        (stdGauss (Sq n)) := fun x z => (opTest_moment x z).1.mul_const _
    have hI2 : Integrable (fun X => φ X ^ 2) (stdGauss (Sq n)) := by
      rw [hfun]
      exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun z _ => hterm x z
    have hE2 : ∫ X, φ X ^ 2 ∂stdGauss (Sq n) = ∑ x, G x x := by
      rw [hfun, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun z _ => hterm x z]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum _ fun z _ => hterm x z]
      simp only [integral_mul_const, (opTest_moment x _).2, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hvar : a ^ 2 ≤ ∫ X, φ X ^ 2 ∂stdGauss (Sq n) := by
      have h0 : 0 ≤ ∫ X, (φ X - a) ^ 2 ∂stdGauss (Sq n) :=
        integral_nonneg fun _ => sq_nonneg _
      have e : (fun X => (φ X - a) ^ 2) = fun X => (φ X ^ 2 - 2 * a * φ X) + a ^ 2 := by
        funext X; ring
      have i2 : Integrable (fun X => φ X ^ 2 - 2 * a * φ X) (stdGauss (Sq n)) :=
        hI2.sub (hint.const_mul _)
      rw [e, integral_add i2 (integrable_const _), integral_sub hI2 (hint.const_mul _),
        integral_const_mul, integral_const, probReal_univ, one_smul, ← ha] at h0
      nlinarith
    refine hvar.trans (hE2.trans_le ?_)
    refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => hdiag x).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have htail : stdGauss (Sq n) {X | s ≤ φ X - a} ≤ ENNReal.ofReal (Real.exp (-p)) := by
    have hsub : {X | s ≤ φ X - a} ⊆ {X | Real.exp (t * s) ≤ Real.exp (t * (φ X - a))} := by
      intro X hX
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hX (by positivity))
    have hM := mul_meas_ge_le_integral_of_nonneg (μ := stdGauss (Sq n))
      (f := fun X => Real.exp (t * (φ X - a)))
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hexp (Real.exp (t * s))
    have h7 := hM.trans hmgf
    rw [htn, hts] at h7
    have h8 : (stdGauss (Sq n)).real {X | Real.exp (t * s) ≤ Real.exp (t * (φ X - a))} ≤
        Real.exp (-p) := by
      rw [hts]
      have e : Real.exp p = Real.exp (2 * p) * Real.exp (-p) := by
        rw [← Real.exp_add]; ring_nf
      rw [e] at h7
      exact le_of_mul_le_mul_left h7 (Real.exp_pos _)
    refine (measure_mono hsub).trans ?_
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2 h8
  refine le_trans (measure_mono fun X hX => ?_) htail
  have hX' : 8 * C * p * n ^ 2 * (1 + Real.log n) < φ X ^ 2 := (hφ2 X).symm ▸ hX
  by_contra hc
  have h1 : φ X ≤ a + s := by
    have := not_le.1 (show ¬ s ≤ φ X - a from hc)
    linarith
  have h2 := pow_le_pow_left₀ (hφ0 X) h1 2
  have hs2 : s ^ 2 = 2 * p * (C * n ^ 2) := by
    rw [hs, mul_pow, hlam2, Real.sq_sqrt (by linarith)]
    ring
  have h3 : (a + s) ^ 2 ≤ 2 * a ^ 2 + 2 * s ^ 2 := by nlinarith [sq_nonneg (a - s)]
  have hCn : 0 ≤ C * (n : ℝ) ^ 2 := by positivity
  have h4 : C * n ^ 2 * (1 + Real.log n) ≤ p * (C * n ^ 2 * (1 + Real.log n)) :=
    le_mul_of_one_le_left (mul_nonneg hCn (by linarith)) hp
  have h5 : p * (C * n ^ 2) ≤ p * (C * n ^ 2) * (1 + Real.log n) :=
    le_mul_of_one_le_right (mul_nonneg (by linarith) hCn) (by linarith)
  have h6 : 0 ≤ p * (C * n ^ 2) * (1 + Real.log n) :=
    mul_nonneg (mul_nonneg (by linarith) hCn) (by linarith)
  linarith

/-- The constant form `1ᵀL₀⁻¹1 ≤ Cn⁴`, §41.2 [inw:35.2]. -/
theorem kin_const : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    (1 : Sq n → ℝ) ⬝ᵥ ((dirKin ℝ n)⁻¹ *ᵥ 1) ≤ C * n ^ 4 := by
  obtain ⟨C, hC, H⟩ := opTest_inverse
  refine ⟨C, hC, fun n hn => ?_⟩
  have h := (H n hn).2.1 1
  simp only [Pi.one_apply, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul] at h
  exact h.trans_eq (by ring)

/-- The form of a sum, §41.2 [inw:35.2]: `(a + c)ᵀL₀⁻¹(a + c) ≤ 2aᵀL₀⁻¹a + 2cᵀL₀⁻¹c`. -/
theorem kin_add {n : ℕ} (a c : Sq n → ℝ) :
    (a + c) ⬝ᵥ ((dirKin ℝ n)⁻¹ *ᵥ (a + c)) ≤
      2 * (a ⬝ᵥ ((dirKin ℝ n)⁻¹ *ᵥ a)) + 2 * (c ⬝ᵥ ((dirKin ℝ n)⁻¹ *ᵥ c)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dotProduct]
  obtain ⟨C, _, H⟩ := opTest_inverse
  have h := (H n hn).1 (a - c)
  simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub] at h ⊢
  linarith

/-- The operator test of §41.2 [inw:35.2] on a square: the form bound `1/4`, and row sums at most
`2` of the extension for every point shift `|y| ≤ y₀` at the center `o`. -/
def ExtTest (M d y₀ : ℝ) (n : ℕ) (o : Sq n) (X : Sq n → ℝ) : Prop :=
  FormLe M d n (cvec X) (1 / 4) ∧ ∀ y : ℝ, |y| ≤ y₀ → ∀ x,
    ∑ e, |((chartPencil M d n X + y • pointProj ℝ o)⁻¹ * bdry ℝ n) x e| ≤ 2

/-- **The operator test fails rarely**, §41.2 [inw:35.2]: with the sizes of Proposition 23
[pr:chart] at the precision `U` and the shifts `y₀ ≤ U^{−2}`, the test fails with probability at
most `2e^{−4U²}` for a standard Gaussian field. -/
theorem extTest_prob : ∃ B₁ : ℝ, ∀ B : ℝ, B₁ ≤ B → ∀ Cr : ℝ, ∃ U₀ : ℝ,
    ∀ (U M d y₀ : ℝ) (N n r : ℕ) (o : Sq n), ChartPar B Cr U₀ U M d N n r → y₀ ≤ U ^ (-2 : ℝ) →
      stdGauss (Sq n) {X | ¬ ExtTest M d y₀ n o X} ≤
        ENNReal.ofReal (2 * Real.exp (-(4 * U ^ 2))) := by
  obtain ⟨B₁, Hf⟩ := form_prob
  obtain ⟨Ce, hCe, He⟩ := chart_ext
  obtain ⟨Ct, hCt, Ht⟩ := kin_tail
  obtain ⟨Ck, hCk, Hk⟩ := kin_const
  obtain ⟨C₁, hC₁, H₁⟩ := opTest_inverse
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 40960000 * Ck + 204800 * Ct + 16 * C₁ := ⟨_, rfl⟩
  refine ⟨max B₁ 1, fun B hB Cr => ?_⟩
  obtain ⟨u₀, Hu⟩ := Hf B ((le_max_left _ _).trans hB) Cr
  refine ⟨max u₀ (max 8 (max (32 * Ce) (16 * Ce * K))), ?_⟩
  intro U M d y₀ N n r o hP hy₀
  have hB1 : 1 ≤ B := (le_max_right _ _).trans hB
  have hU₀ := hP.large
  simp only [max_le_iff] at hU₀
  obtain ⟨hU0, hU8, hUe, hUK⟩ := hU₀
  have hU : 0 < U := by linarith
  have hU1 : 1 ≤ U := by linarith
  have hM : 0 < M := lt_of_lt_of_le one_pos hP.one_le
  have hPf : ChartPar B Cr u₀ U M d N n r := { hP with large := hU0 }
  -- the sizes: `n ≤ 40 √M w` with `w U³ ≤ 1`
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = √M := ⟨_, rfl⟩
  have hR0 : 0 < R := hR ▸ Real.sqrt_pos.2 hM
  have hRM : R ^ 2 = M := hR ▸ Real.sq_sqrt hM.le
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = U ^ (-(24 * B)) := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ Real.rpow_pos_of_pos hU _
  have hw3 : w * U ^ 3 ≤ 1 := by
    have h1 : w ≤ U ^ (-((3 : ℕ) : ℝ)) :=
      hw ▸ Real.rpow_le_rpow_of_exponent_le hU1 (by push_cast; linarith)
    rw [Real.rpow_neg hU.le, Real.rpow_natCast] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hU.le 3)
    rwa [inv_mul_cancel₀ (pow_ne_zero _ hU.ne')] at h2
  have hw1 : w ≤ 1 :=
    (le_mul_of_one_le_right hw0.le (one_le_pow₀ hU1)).trans hw3
  have hN1 : (1 : ℝ) ≤ N :=
    (Real.one_le_rpow hU1 (by linarith)).trans hP.fine
  have hNle : (N : ℝ) ≤ R * w := by
    rw [hP.side, hR, hw]
    exact Nat.floor_le (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hU.le _))
  have hN1' : 1 ≤ N := by exact_mod_cast hN1
  have hn : 0 < n := by have := hP.size_ge; omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnle : (n : ℝ) ≤ 40 * (R * w) := by
    have h : n ≤ 40 * N := by have := hP.size_le; omega
    have h' : (n : ℝ) ≤ 40 * N := by exact_mod_cast h
    linarith
  have hl := Real.log_natCast_nonneg n
  have hlog : 1 + Real.log n ≤ 8 * U := by
    have hnR : (n : ℝ) ≤ 40 * R :=
      hnle.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hR0.le hw1) (by norm_num))
    have h1 : Real.log n ≤ Real.log (40 * R) := Real.log_le_log (by linarith) hnR
    rw [Real.log_mul (by norm_num) hR0.ne', hR, Real.log_sqrt hM.le] at h1
    have h2 : Real.log 40 ≤ 6 := by
      have h3 : Real.log 40 ≤ Real.log ((2 : ℝ) ^ 6) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h3
      have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      push_cast at h3
      linarith
    have := hP.log_le
    linarith
  -- the two exceptional events
  have hsub : {X | ¬ ExtTest M d y₀ n o X} ⊆
      {X | ¬ FormLe M d n (cvec X) (1 / 8)} ∪
      {X | Ct * (4 * U ^ 2) * n ^ 2 * (1 + Real.log n) <
        X ⬝ᵥ ((dirKin ℝ n)⁻¹ *ᵥ X)} := by
    intro X hX
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    have hf : FormLe M d n (cvec X) (1 / 8) := not_not.1 hc.1
    have hq : X ⬝ᵥ ((dirKin ℝ n)⁻¹ *ᵥ X) ≤ Ct * (4 * U ^ 2) * n ^ 2 * (1 + Real.log n) :=
      not_lt.1 hc.2
    apply hX
    have hf4 : FormLe M d n (cvec X) (1 / 4) := fun f g => (hf f g).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    refine ⟨hf4, fun y hy x => ?_⟩
    have hyU : |y| ≤ (U ^ 2)⁻¹ := by
      refine (hy.trans hy₀).trans_eq ?_
      rw [Real.rpow_neg hU.le, Real.rpow_two]
    have hsmall : Ce * |y| * (1 + Real.log n) ≤ 1 / 4 := by
      have h1 : Ce * |y| * (1 + Real.log n) ≤ Ce * (U ^ 2)⁻¹ * (8 * U) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hyU hCe.le) hlog (by linarith) (by positivity)
      have h2 : Ce * (U ^ 2)⁻¹ * (8 * U) = 8 * Ce / U := by field_simp
      have h3 : 8 * Ce / U ≤ 1 / 4 := by
        rw [div_le_iff₀ hU]
        linarith
      linarith
    obtain ⟨-, hpos, hrow⟩ := He n M d y X o hn hM hf4 hsmall
    obtain ⟨hAxx, hsum, hsq⟩ := hrow x
    rw [hsum]
    -- the form of `b = d + X / √M - y 1_o`
    have hb : (fun z => d + X z / √M - if z = o then y else 0) =
        (d • (1 : Sq n → ℝ) + R⁻¹ • X) + Pi.single o (-y) := by
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.single_apply,
        ← hR]
      split_ifs <;> ring
    obtain ⟨hnn, -, hdiag⟩ := H₁ n hn
    obtain ⟨G, hG⟩ : ∃ G : Matrix (Sq n) (Sq n) ℝ, G = (dirKin ℝ n)⁻¹ := ⟨_, rfl⟩
    have hsmul : ∀ (c : ℝ) (v : Sq n → ℝ), (c • v) ⬝ᵥ (G *ᵥ (c • v)) = c ^ 2 * (v ⬝ᵥ (G *ᵥ v)) := by
      intro c v
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    have hsingle : ∀ c : ℝ, (Pi.single o c : Sq n → ℝ) ⬝ᵥ (G *ᵥ Pi.single o c) = c ^ 2 * G o o := by
      intro c
      rw [single_dotProduct, mulVec_single]
      simp only [Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      ring
    have hadd := kin_add (d • (1 : Sq n → ℝ) + R⁻¹ • X) (Pi.single o (-y))
    have hadd' := kin_add (d • (1 : Sq n → ℝ)) (R⁻¹ • X)
    have h1 := Hk n hn
    rw [← hG] at hadd hadd' h1 hnn hdiag hq
    rw [hsingle, neg_sq] at hadd
    rw [hsmul, hsmul, inv_pow, hRM] at hadd'
    have hfirst : 4 * (d ^ 2 * ((1 : Sq n → ℝ) ⬝ᵥ (G *ᵥ 1))) ≤ 40960000 * Ck / U ^ 3 := by
      have h2 : (n : ℝ) ^ 4 ≤ 2560000 * (M ^ 2 * w ^ 4) := by
        refine (pow_le_pow_left₀ (Nat.cast_nonneg n) hnle 4).trans_eq ?_
        rw [← hRM]; ring
      have h3 : (|d| * M) ^ 2 ≤ (2 * U) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hM.le) hP.shift_le 2
      have h4 : U ^ 2 * w ^ 4 ≤ 1 / U ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        have h5 : (w * U ^ 3) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) hw3
        have h6 : U ^ 5 ≤ U ^ 12 := pow_le_pow_right₀ hU1 (by norm_num)
        refine le_trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right h6
          (pow_nonneg hw0.le 4))) (le_of_eq_of_le (by ring) h5)
      have h7 : d ^ 2 * (n : ℝ) ^ 4 ≤ 10240000 * (1 / U ^ 3) := by
        refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg d)).trans ?_
        have e : d ^ 2 * (2560000 * (M ^ 2 * w ^ 4)) = 2560000 * ((|d| * M) ^ 2 * w ^ 4) := by
          rw [mul_pow, sq_abs]; ring
        rw [e]
        have h8 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hw0.le 4)
        linarith
      have h9 := mul_le_mul_of_nonneg_left h1 (sq_nonneg d)
      have h10 := mul_le_mul_of_nonneg_left h7 hCk.le
      have e : 40960000 * Ck / U ^ 3 = 40960000 * Ck * (1 / U ^ 3) := by ring
      rw [e]
      linarith
    have hsecond : 4 * (M⁻¹ * (X ⬝ᵥ (G *ᵥ X))) ≤ 204800 * Ct / U ^ 3 := by
      have h2 : (n : ℝ) ^ 2 ≤ 1600 * (M * w ^ 2) := by
        refine (pow_le_pow_left₀ (Nat.cast_nonneg n) hnle 2).trans_eq ?_
        rw [← hRM]; ring
      have h3 : X ⬝ᵥ (G *ᵥ X) ≤ Ct * (4 * U ^ 2) * (1600 * (M * w ^ 2)) * (8 * U) :=
        hq.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) hlog (by linarith)
          (by positivity))
      have h4 : U ^ 3 * w ^ 2 ≤ 1 / U ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        exact le_of_eq_of_le (by ring) (pow_le_one₀ (n := 2) (by positivity) hw3)
      have h5 : M⁻¹ * (X ⬝ᵥ (G *ᵥ X)) ≤ 51200 * Ct * (U ^ 3 * w ^ 2) := by
        rw [inv_mul_le_iff₀ hM]
        exact h3.trans_eq (by ring)
      have h6 := mul_le_mul_of_nonneg_left h4 hCt.le
      have e : 204800 * Ct / U ^ 3 = 204800 * Ct * (1 / U ^ 3) := by ring
      rw [e]
      linarith
    have hthird : 2 * (y ^ 2 * G o o) ≤ 16 * C₁ / U ^ 3 := by
      have h2 : y ^ 2 ≤ ((U ^ 2)⁻¹) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hyU 2
      have h3 : G o o ≤ C₁ * (8 * U) := (hdiag o).trans (mul_le_mul_of_nonneg_left hlog hC₁.le)
      have h4 : 0 ≤ G o o := by
        have := hnn (Pi.single o 1)
        rwa [hsingle, one_pow, one_mul] at this
      have h5 := mul_le_mul h2 h3 h4 (sq_nonneg _)
      have e : ((U ^ 2)⁻¹) ^ 2 * (C₁ * (8 * U)) = 8 * C₁ / U ^ 3 := by field_simp
      have e' : 16 * C₁ / U ^ 3 = 2 * (8 * C₁ / U ^ 3) := by ring
      linarith
    have hQb : (fun z => d + X z / √M - if z = o then y else 0) ⬝ᵥ
        (G *ᵥ fun z => d + X z / √M - if z = o then y else 0) ≤ K / U ^ 3 := by
      have e : K / U ^ 3 = 40960000 * Ck / U ^ 3 + 204800 * Ct / U ^ 3 + 16 * C₁ / U ^ 3 := by
        rw [hK]; ring
      rw [hb, e]
      linarith
    have hQ0 := hnn (fun z => d + X z / √M - if z = o then y else 0)
    rw [← hG] at hsq
    have hsq1 : ((chartPencil M d n X + y • pointProj ℝ o)⁻¹ *ᵥ
        fun z => d + X z / √M - if z = o then y else 0) x ^ 2 ≤ 1 := by
      refine hsq.trans ?_
      have h2 : (chartPencil M d n X + y • pointProj ℝ o)⁻¹ x x ≤ Ce * (8 * U) :=
        hAxx.trans (mul_le_mul_of_nonneg_left hlog hCe.le)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h2 zero_le_two) hQb hQ0
        (by positivity)).trans ?_
      have e : 2 * (Ce * (8 * U)) * (K / U ^ 3) = 16 * Ce * K / U ^ 2 := by
        field_simp
        ring
      rw [e, div_le_one (by positivity)]
      exact hUK.trans (le_self_pow₀ hU1 two_ne_zero)
    have h9 := (abs_le_one_iff_mul_self_le_one.2 (le_of_eq_of_le (sq _).symm hsq1))
    have h10 := (le_abs_self _).trans h9
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have hp : (1 : ℝ) ≤ 4 * U ^ 2 := by nlinarith
  refine (add_le_add (Hu U M d N n r hPf) (Ht n (4 * U ^ 2) hn hp)).trans_eq ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

end AndersonEdge
