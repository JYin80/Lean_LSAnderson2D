module

public import Anderson2D.Stage.Scalar
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.RootBranch
public import Anderson2D.Evol.Inverse
public import Anderson2D.Evol.LatePrimitive
public import Anderson2D.SiteTest.Closure
public import Anderson2D.Spatial.StoppedSteps

/-!
# The stage tests and the reductions of the stage steps

The primitive, chaos and draw tests of §13.9 started at a stage join, conditionally on the past;
the base continuation branch; the stopped stage tests of §14.1; and the reductions of the three
stage steps to a test piece and a pathwise piece.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Tools: dilations, Gaussian moments and grid chaos -/

section Dilation

variable {d : Type*}

/-- The dilation `[[0, A], [A*, 0]]` is Hermitian. -/
private theorem stepTests_dil_herm (A : Matrix d d ℂ) :
    (fromBlocks 0 A Aᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ).IsHermitian :=
  IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero

/-- The dilation of a measurable matrix-valued map is measurable. -/
private theorem stepTests_dil_meas {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → Matrix d d ℂ}
    (hf : Measurable f) :
    Measurable fun ω => (fromBlocks 0 (f ω) (f ω)ᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ) := by
  refine Matrix.measurable_iff.2 ?_
  rintro (i | i) (j | j)
  · exact measurable_const
  · exact hf.eval_matrix
  · exact Complex.continuous_conj.measurable.comp hf.eval_matrix
  · exact measurable_const

/-- The squared norm of the dilation applied to `u = (a, b)` is `‖A b‖² + ‖A* a‖²`. -/
private theorem stepTests_dil_normSq [Fintype d] (A : Matrix d d ℂ) (u : d ⊕ d → ℂ) :
    ∑ p, ‖((fromBlocks 0 A Aᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ) *ᵥ u) p‖ ^ 2 =
      (∑ p, ‖(A *ᵥ (u ∘ Sum.inr)) p‖ ^ 2) + ∑ p, ‖(Aᴴ *ᵥ (u ∘ Sum.inl)) p‖ ^ 2 := by
  rw [fromBlocks_mulVec, Fintype.sum_sum_type]
  simp

/-- A sum with real coefficients of dilations is the dilation of the sum. -/
private theorem stepTests_dil_sum {κ : Type*} (s : Finset κ) (a : κ → ℝ) (A : κ → Matrix d d ℂ) :
    ∑ i ∈ s, ((a i : ℝ) : ℂ) • (fromBlocks 0 (A i) (A i)ᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ) =
      fromBlocks 0 (∑ i ∈ s, ((a i : ℝ) : ℂ) • A i) (∑ i ∈ s, ((a i : ℝ) : ℂ) • A i)ᴴ 0 := by
  ext (i | i) (j | j) <;> simp [Matrix.sum_apply, Complex.conj_ofReal]

/-- The quadratic form of the dilation at `u = (a, b)` is `a* A b + b* A* a`. -/
private theorem stepTests_dil_quad [Fintype d] (A : Matrix d d ℂ) (a b : d → ℂ) :
    star (Sum.elim a b) ⬝ᵥ ((fromBlocks 0 A Aᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ) *ᵥ Sum.elim a b) =
      star a ⬝ᵥ (A *ᵥ b) + star (A *ᵥ b) ⬝ᵥ a := by
  rw [fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr,
    Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, add_zero]
  congr 1
  have h := dotProduct_mulVec (star b) Aᴴ a
  rw [← star_mulVec] at h
  simpa [dotProduct] using h

/-- `v* v = ∑_p |v_p|²`. -/
private theorem stepTests_star_dot_self [Fintype d] (v : d → ℂ) :
    star v ⬝ᵥ v = ((∑ p, ‖v p‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

/-- `∑_p |(c v)_p|² = c² ∑_p |v_p|²` for a real scalar `c`. -/
private theorem stepTests_normSq_smul [Fintype d] (c : ℝ) (v : d → ℂ) :
    ∑ p, ‖(((c : ℝ) : ℂ) • v) p‖ ^ 2 = c ^ 2 * ∑ p, ‖v p‖ ^ 2 := by
  simp [mul_pow, Finset.mul_sum]

/-- For a unit vector `w` with `t ≤ ‖Aw‖` and `Aw ≠ 0`, the unit vector
`u = (Aw/‖Aw‖, w)/√2` has dilation quadratic form `‖Aw‖ ≥ t`. -/
private theorem stepTests_dil_witness [Fintype d] (A : Matrix d d ℂ) (w : d → ℂ)
    (hw : ∑ p, ‖w p‖ ^ 2 = 1) {t : ℝ} (hs0 : 0 < ∑ p, ‖(A *ᵥ w) p‖ ^ 2)
    (htw : t ≤ Real.sqrt (∑ p, ‖(A *ᵥ w) p‖ ^ 2)) :
    ∃ u : d ⊕ d → ℂ, ∑ p, ‖u p‖ ^ 2 = 1 ∧
      t ≤ (star u ⬝ᵥ ((fromBlocks 0 A Aᴴ 0 : Matrix (d ⊕ d) (d ⊕ d) ℂ) *ᵥ u)).re := by
  set s : ℝ := ∑ p, ‖(A *ᵥ w) p‖ ^ 2 with hs
  set r : ℝ := Real.sqrt s with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hs0
  have hrs : r ^ 2 = s := Real.sq_sqrt hs0.le
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  set α : ℝ := 1 / (Real.sqrt 2 * r) with hα
  set β : ℝ := 1 / Real.sqrt 2 with hβ
  refine ⟨Sum.elim (((α : ℝ) : ℂ) • (A *ᵥ w)) (((β : ℝ) : ℂ) • w), ?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [stepTests_normSq_smul, stepTests_normSq_smul, hw, ← hs, ← hrs, hα, hβ]
    field_simp
    rw [h2]
    ring
  · rw [stepTests_dil_quad, mulVec_smul, star_smul, star_smul, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, stepTests_star_dot_self, ← hs]
    simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    have hval : (((α : ℝ) : ℂ) * (((β : ℝ) : ℂ) * ((s : ℝ) : ℂ)) +
        ((β : ℝ) : ℂ) * (((α : ℝ) : ℂ) * ((s : ℝ) : ℂ))) = ((r : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      rw [hα, hβ, ← hrs]
      field_simp
      rw [h2]
      ring
    rw [hval, Complex.ofReal_re]
    exact htw

end Dilation

/-- The `ℓ²` norm of a vector is the Euclidean norm. -/
private theorem stepTests_l2 {d : Type*} [Fintype d] (v : d → ℂ) :
    Real.sqrt (∑ p, ‖v p‖ ^ 2) = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ d)‖ := by
  rw [EuclideanSpace.norm_eq]

/-- The nodes `j < n` with `a ≤ j < a + t` are the nodes of `[a, min(a + t, n))`. -/
private theorem stepTests_filter_eq (a t n : ℕ) :
    (Finset.range n).filter (fun j => a ≤ j ∧ j < a + t) = Finset.Ico a (min (a + t) n) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, lt_min_iff]
  tauto

/-- The nodes `j < k` with `a ≤ j < a + t` are the nodes of `[a, k)` when `k ≤ a + t`. -/
private theorem stepTests_filter_eq' {a t k : ℕ} (hk : k ≤ a + t) :
    (Finset.range k).filter (fun j => a ≤ j ∧ j < a + t) = Finset.Ico a k := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-! ### Moments of the standard Gaussian -/

/-- The absolute moments of a standard Gaussian through the Gamma function. -/
private theorem stepTests_gauss_abs_rpow {q : ℝ} (hq : -1 < q) :
    ∫ x, |x| ^ q ∂(gaussianReal 0 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (2 * ((1 / 2 : ℝ) ^ (-(q + 1) / 2) * (1 / 2) * Real.Gamma ((q + 1) / 2))) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x| ^ q =
      (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
        (y ^ q * Real.exp (-(1 / 2) * y ^ (2 : ℝ)))) |x| := by
    intro x
    simp only [gaussianPDFReal_def, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero,
      Real.rpow_two, sq_abs]
    rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]
    ring
  rw [integral_congr_ae (ae_of_all _ h1), integral_comp_abs (f := fun y : ℝ =>
    (Real.sqrt (2 * Real.pi))⁻¹ * (y ^ q * Real.exp (-(1 / 2) * y ^ (2 : ℝ))))]
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow two_pos hq (by norm_num)]
  ring

/-- `(1/2)^{-a} = 2^a`. -/
private theorem stepTests_half_rpow_neg (a : ℝ) : (1 / 2 : ℝ) ^ (-a) = 2 ^ a := by
  rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]

/-- `√(2π) = √2 √π`. -/
private theorem stepTests_sqrt_two_pi :
    Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
  Real.sqrt_mul (by norm_num) _

/-- The second moment of a standard Gaussian is `1`. -/
private theorem stepTests_gauss_two : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := stepTests_gauss_abs_rpow (q := 2) (by norm_num)
  have he : ∀ x : ℝ, |x| ^ (2 : ℝ) = x ^ 2 := fun x => by rw [Real.rpow_two, sq_abs]
  simp_rw [he] at h
  rw [h, show -((2 : ℝ) + 1) / 2 = -(3 / 2) by norm_num, stepTests_half_rpow_neg,
    show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add two_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, stepTests_sqrt_two_pi]
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp

/-- The fourth moment of a standard Gaussian is `3`. -/
private theorem stepTests_gauss_four : ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have h := stepTests_gauss_abs_rpow (q := 4) (by norm_num)
  have he : ∀ x : ℝ, |x| ^ (4 : ℝ) = x ^ 4 := fun x => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs,
      abs_of_nonneg (by positivity)]
  simp_rw [he] at h
  rw [h, show -((4 : ℝ) + 1) / 2 = -(5 / 2) by norm_num, stepTests_half_rpow_neg,
    show ((4 : ℝ) + 1) / 2 = (1 / 2 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_two,
    ← Real.sqrt_eq_rpow, stepTests_sqrt_two_pi]
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  ring

/-- The odd moments of a standard Gaussian vanish. -/
private theorem stepTests_gauss_odd (k : ℕ) (hk : Odd k) :
    ∫ x, x ^ k ∂(gaussianReal 0 1) = 0 := by
  have h := integral_map (μ := gaussianReal 0 1) (φ := fun x : ℝ => -x)
    measurable_neg.aemeasurable (f := fun x : ℝ => x ^ k) (by fun_prop)
  rw [gaussianReal_map_neg, neg_zero] at h
  simp only [hk.neg_pow, integral_neg] at h
  linarith

/-- The moments `∫ x^k` of a standard Gaussian for `k ≤ 4`: `1, 0, 1, 0, 3`. -/
private theorem stepTests_gauss_mom (k : ℕ) (hk : k ≤ 4) :
    ∫ x, x ^ k ∂(gaussianReal 0 1) =
      if k = 0 then 1 else if k = 2 then 1 else if k = 4 then 3 else 0 := by
  interval_cases k
  · simp
  · simp
  · simpa using stepTests_gauss_two
  · simpa using stepTests_gauss_odd 3 (by decide)
  · simpa using stepTests_gauss_four

/-- The natural powers are integrable for the standard Gaussian law. -/
private theorem stepTests_gauss_int_pow (p : ℕ) :
    Integrable (fun x : ℝ => x ^ p) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp; simp
  · have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) ((p : ℕ) : ENNReal)
      (by simp)).integrable_norm_pow hp.ne'
    refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    simp [Real.norm_eq_abs]

section Isserlis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exponent `[e = a]`. -/
private theorem stepTests_prod_single (x : ι → ℝ) (a : ι) (k : ι → ℕ) :
    ∏ e, x e ^ ((if e = a then 1 else 0) + k e) = x a * ∏ e, x e ^ k e := by
  simp_rw [pow_add, Finset.prod_mul_distrib]
  congr 1
  have : ∀ e, x e ^ (if e = a then 1 else 0) = if e = a then x e else 1 := fun e => by
    split_ifs <;> simp
  simp_rw [this, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- The monomial `x_a x_b x_c x_d` as a product over the coordinates. -/
private theorem stepTests_mono4 (x : ι → ℝ) (a b c d : ι) :
    x a * x b * x c * x d = ∏ e, x e ^ ((if e = a then 1 else 0) + ((if e = b then 1 else 0) +
      ((if e = c then 1 else 0) + ((if e = d then 1 else 0) + 0)))) := by
  rw [stepTests_prod_single, stepTests_prod_single, stepTests_prod_single,
    stepTests_prod_single]
  simp only [pow_zero, Finset.prod_const_one, mul_one]
  ring

omit [DecidableEq ι] in
/-- The integral of a monomial over the standard Gaussian law on `ℝ^ι`. -/
private theorem stepTests_mono_int (N : ι → ℕ) :
    Integrable (fun x : ι → ℝ => ∏ e, x e ^ N e) (stdGauss ι) ∧
      ∫ x, ∏ e, x e ^ N e ∂(stdGauss ι) = ∏ e, ∫ t, t ^ N e ∂(gaussianReal 0 1) := by
  unfold stdGauss
  exact ⟨Integrable.fintype_prod_dep (f := fun e t => t ^ N e)
    (fun e => stepTests_gauss_int_pow (N e)),
    integral_fintype_prod_eq_prod (f := fun e (t : ℝ) => t ^ N e)⟩

/-- Isserlis' formula for four coordinates of a standard Gaussian vector:
`E[x_a x_b x_c x_d] = δ_ab δ_cd + δ_ac δ_bd + δ_ad δ_bc`. -/
private theorem stepTests_isserlis (a b c d : ι) :
    ∫ x, x a * x b * x c * x d ∂(stdGauss ι) =
      (if a = b ∧ c = d then 1 else 0) + (if a = c ∧ b = d then 1 else 0) +
        (if a = d ∧ b = c then 1 else 0) := by
  simp_rw [stepTests_mono4]
  rw [(stepTests_mono_int _).2]
  set N : ι → ℕ := fun e => (if e = a then 1 else 0) + ((if e = b then 1 else 0) +
      ((if e = c then 1 else 0) + ((if e = d then 1 else 0) + 0))) with hN
  have hN4 : ∀ e, N e ≤ 4 := fun e => by simp only [hN]; split_ifs <;> omega
  change ∏ e, ∫ t, t ^ N e ∂(gaussianReal 0 1) = _
  rw [Finset.prod_congr rfl (fun e _ => stepTests_gauss_mom (N e) (hN4 e))]
  -- a factor with an odd exponent vanishes
  have hzero : ∀ e₀, (N e₀ = 1 ∨ N e₀ = 3) →
      ∏ e, (if N e = 0 then (1 : ℝ) else if N e = 2 then 1 else if N e = 4 then 3 else 0) = 0 :=
    fun e₀ h => Finset.prod_eq_zero (Finset.mem_univ e₀) (by rcases h with h | h <;> simp [h])
  -- all exponents in `{0, 2}`
  have hone : (∀ e, N e = 0 ∨ N e = 2) →
      ∏ e, (if N e = 0 then (1 : ℝ) else if N e = 2 then 1 else if N e = 4 then 3 else 0) = 1 :=
    fun h => Finset.prod_eq_one fun e _ => by rcases h e with h | h <;> simp [h]
  rcases eq_or_ne a b with rfl | hab
  · rcases eq_or_ne a c with rfl | hac
    · rcases eq_or_ne a d with rfl | had
      · rw [Finset.prod_eq_single a (fun e _ he => by simp [hN, he]) (by simp)]
        simp [hN]
        norm_num
      · rw [hzero a (Or.inr (by simp [hN, had]))]
        simp [had]
    · rcases eq_or_ne a d with rfl | had
      · rw [hzero a (Or.inr (by simp [hN, hac]))]
        simp [hac, hac.symm]
      · rcases eq_or_ne c d with rfl | hcd
        · rw [hone fun e => by
            by_cases h1 : e = a <;> by_cases h2 : e = c <;> simp_all]
          simp [hac]
        · rw [hzero c (Or.inl (by simp [hN, hac.symm, hcd]))]
          simp [hac, had, hcd]
  · rcases eq_or_ne a c with rfl | hac
    · rcases eq_or_ne a d with rfl | had
      · rw [hzero b (Or.inl (by simp [hN, hab.symm]))]
        simp [hab, hab.symm]
      · rcases eq_or_ne b d with rfl | hbd
        · rw [hone fun e => by
            by_cases h1 : e = a <;> by_cases h2 : e = b <;> simp_all]
          simp [hab]
        · rw [hzero b (Or.inl (by simp [hN, hab.symm, hbd]))]
          simp [hab, had, hbd]
    · rcases eq_or_ne a d with rfl | had
      · rcases eq_or_ne b c with rfl | hbc
        · rw [hone fun e => by
            by_cases h1 : e = a <;> by_cases h2 : e = b <;> simp_all]
          simp [hab]
        · rw [hzero b (Or.inl (by simp [hN, hab.symm, hbc]))]
          simp [hab, hac, hbc]
      · rw [hzero a (Or.inl (by simp [hN, hab, hac, had]))]
        simp [hab, hac, had]

/-- `E[x_a x_b] = δ_ab` for a standard Gaussian vector. -/
private theorem stepTests_pair (a b : ι) :
    ∫ x, x a * x b ∂(stdGauss ι) = if a = b then 1 else 0 := by
  have hm : ∀ x : ι → ℝ, x a * x b = ∏ e, x e ^ ((if e = a then 1 else 0) +
      ((if e = b then 1 else 0) + 0)) := fun x => by
    rw [stepTests_prod_single, stepTests_prod_single]
    simp
  simp_rw [hm]
  rw [(stepTests_mono_int _).2]
  set N : ι → ℕ := fun e => (if e = a then 1 else 0) + ((if e = b then 1 else 0) + 0) with hN
  have hN4 : ∀ e, N e ≤ 4 := fun e => by simp only [hN]; split_ifs <;> omega
  change ∏ e, ∫ t, t ^ N e ∂(gaussianReal 0 1) = _
  rw [Finset.prod_congr rfl (fun e _ => stepTests_gauss_mom (N e) (hN4 e))]
  rcases eq_or_ne a b with rfl | hab
  · rw [Finset.prod_eq_one fun e _ => by by_cases h : e = a <;> simp [hN, h]]
    simp
  · rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hN, hab])]
    simp [hab]

omit [DecidableEq ι] in
/-- Integrability of the product of four coordinates under the standard Gaussian law. -/
private theorem stepTests_int4 (a b c d : ι) :
    Integrable (fun x : ι → ℝ => x a * x b * x c * x d) (stdGauss ι) := by
  classical
  simp_rw [stepTests_mono4]
  exact (stepTests_mono_int _).1

omit [DecidableEq ι] in
/-- Integrability of the product of two coordinates under the standard Gaussian law. -/
private theorem stepTests_int2 (a b : ι) :
    Integrable (fun x : ι → ℝ => x a * x b) (stdGauss ι) := by
  classical
  have hm : ∀ x : ι → ℝ, x a * x b = ∏ e, x e ^ ((if e = a then 1 else 0) +
      ((if e = b then 1 else 0) + 0)) := fun x => by
    rw [stepTests_prod_single, stepTests_prod_single]
    simp
  simp_rw [hm]
  exact (stepTests_mono_int _).1

/-- The covariance of the centered products:
`E[(x_a x_b − δ_ab)(x_c x_d − δ_cd)] = δ_ac δ_bd + δ_ad δ_bc`. -/
private theorem stepTests_cov (a b c d : ι) :
    ∫ x, (x a * x b - if a = b then 1 else 0) * (x c * x d - if c = d then 1 else 0)
        ∂(stdGauss ι) =
      (if a = c ∧ b = d then 1 else 0) + (if a = d ∧ b = c then 1 else 0) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have he : ∀ x : ι → ℝ, (x a * x b - if a = b then 1 else 0) *
      (x c * x d - if c = d then 1 else 0) =
      x a * x b * x c * x d - ((if c = d then 1 else 0) * (x a * x b) +
        (if a = b then 1 else 0) * (x c * x d)) +
        (if a = b then 1 else 0) * (if c = d then 1 else 0) := fun x => by ring
  simp_rw [he]
  rw [integral_add (f := fun x : ι → ℝ => x a * x b * x c * x d -
      ((if c = d then 1 else 0) * (x a * x b) + (if a = b then 1 else 0) * (x c * x d)))
      ((stepTests_int4 a b c d).sub (((stepTests_int2 a b).const_mul _).add
      ((stepTests_int2 c d).const_mul _))) (integrable_const _),
    integral_sub (f := fun x : ι → ℝ => x a * x b * x c * x d)
      (g := fun x => (if c = d then 1 else 0) * (x a * x b) +
        (if a = b then 1 else 0) * (x c * x d))
      (stepTests_int4 a b c d) (((stepTests_int2 a b).const_mul _).add
      ((stepTests_int2 c d).const_mul _)),
    integral_add (f := fun x : ι → ℝ => (if c = d then 1 else 0) * (x a * x b))
      (g := fun x => (if a = b then 1 else 0) * (x c * x d))
      ((stepTests_int2 a b).const_mul _) ((stepTests_int2 c d).const_mul _),
    integral_const_mul, integral_const_mul, stepTests_isserlis, stepTests_pair, stepTests_pair,
    integral_const, probReal_univ, one_smul]
  split_ifs <;> simp_all

end Isserlis

/-! ### Centered products of the draws of the grid -/

section GridChaos

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

omit [Fintype ι] [DecidableEq ι] in
/-- The draw of step `i` is measurable for the past at every node after `i`. -/
private theorem stepTests_drawAt_past {i j : ℕ} (hij : i < j) :
    Measurable[gridPast j] (fun ω : GridSpace ι n Ωs => drawAt ω i) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast j
  by_cases h : i < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨i, h⟩ : Fin n) hij le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

omit [Fintype ι] [DecidableEq ι] in
/-- The draw of step `j` is measurable for the future after node `j`. -/
private theorem stepTests_drawAt_future (j : ℕ) :
    Measurable[gridFuture j] (fun ω : GridSpace ι n Ωs => drawAt ω j) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridFuture j
  by_cases h : j < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le (⟨j, h⟩ : Fin n) le_rfl le_rfl)))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

omit [Fintype ι] in
/-- The centered product `w_aw_b − δ_ab` of the draw of step `j` is measurable for the future
after node `j` and for the past at node `j + 1`. -/
private theorem stepTests_u_meas (j : ℕ) (a b : ι) :
    Measurable[gridFuture j] (fun ω : GridSpace ι n Ωs =>
      drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) ∧
    Measurable[gridPast (j + 1)] (fun ω : GridSpace ι n Ωs =>
      drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) := by
  constructor
  · let _ : MeasurableSpace (GridSpace ι n Ωs) := gridFuture j
    have h := stepTests_drawAt_future (ι := ι) (n := n) (Ωs := Ωs) j
    exact (((measurable_pi_apply a).comp h).mul ((measurable_pi_apply b).comp h)).sub
      measurable_const
  · let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (j + 1)
    have h := stepTests_drawAt_past (ι := ι) (n := n) (Ωs := Ωs) (Nat.lt_succ_self j)
    exact (((measurable_pi_apply a).comp h).mul ((measurable_pi_apply b).comp h)).sub
      measurable_const

variable (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]

omit [DecidableEq ι] in
/-- The grid law is a probability measure. -/
private theorem stepTests_isProb : IsProbabilityMeasure (gridMeasure (ι := ι) (n := n) P) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  unfold gridMeasure; infer_instance

omit [DecidableEq ι] in
/-- The draw of a step `j < n` has the standard Gaussian law on `ℝ^ι`. -/
private theorem stepTests_draw_mp {j : ℕ} (hj : j < n) :
    MeasurePreserving (fun ω : GridSpace ι n Ωs => drawAt ω j) (gridMeasure P) (stdGauss ι) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have h : (fun ω : GridSpace ι n Ωs => drawAt ω j) = fun ω => ω.2.1 ⟨j, hj⟩ := by
    funext ω; simp only [drawAt, dite_eq_left hj]
  rw [h]
  exact (measurePreserving_eval (fun _ : Fin n => stdGauss ι) ⟨j, hj⟩).comp
    (measurePreserving_fst.comp measurePreserving_snd)

/-- The centered products of the draws are square integrable. -/
private theorem stepTests_u_memLp (j : ℕ) (a b : ι) :
    MemLp (fun ω : GridSpace ι n Ωs => drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) 2
      (gridMeasure P) := by
  have := stepTests_isProb (ι := ι) P
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  by_cases hj : j < n
  · have hm : Measurable fun x : ι → ℝ => x a * x b - if a = b then 1 else 0 := by fun_prop
    have h2 : MemLp (fun x : ι → ℝ => x a * x b - if a = b then 1 else 0) 2 (stdGauss ι) := by
      refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
      have he : (fun x : ι → ℝ => (x a * x b - if a = b then 1 else 0) ^ 2) =
          fun x => x a * x b * x a * x b - 2 * (if a = b then 1 else 0) * (x a * x b) +
            (if a = b then 1 else 0) ^ 2 := by
        funext x; ring
      rw [he]
      exact ((stepTests_int4 a b a b).sub ((stepTests_int2 a b).const_mul _)).add
        (integrable_const _)
    exact h2.comp_measurePreserving (stepTests_draw_mp P hj)
  · simp only [drawAt, dite_eq_right hj, Pi.zero_apply, mul_zero, zero_sub]
    exact memLp_const _

/-- The centered products of the draw of a step `j < n` have mean zero. -/
private theorem stepTests_u_mean {j : ℕ} (hj : j < n) (a b : ι) :
    ∫ ω, (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) ∂(gridMeasure P) = 0 := by
  have := stepTests_isProb (ι := ι) P
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have h := integral_map (μ := gridMeasure (ι := ι) P)
    (stepTests_draw_mp P hj).measurable.aemeasurable
    (f := fun x : ι → ℝ => x a * x b - if a = b then 1 else 0) (by fun_prop)
  rw [(stepTests_draw_mp P hj).map_eq] at h
  rw [← h, integral_sub (stepTests_int2 a b) (integrable_const _), stepTests_pair,
    integral_const, probReal_univ, one_smul, sub_self]

/-- The covariance of the centered products of the draw of a step `j < n`. -/
private theorem stepTests_u_cov {j : ℕ} (hj : j < n) (a b c d : ι) :
    ∫ ω, (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) *
        (drawAt ω j c * drawAt ω j d - if c = d then 1 else 0) ∂(gridMeasure P) =
      (if a = c ∧ b = d then 1 else 0) + (if a = d ∧ b = c then 1 else 0) := by
  have h := integral_map (μ := gridMeasure (ι := ι) P)
    (stepTests_draw_mp P hj).measurable.aemeasurable
    (f := fun x : ι → ℝ => (x a * x b - if a = b then 1 else 0) *
      (x c * x d - if c = d then 1 else 0)) (by fun_prop)
  rw [(stepTests_draw_mp P hj).map_eq] at h
  rw [← h, stepTests_cov]

variable {P}

/-- Orthogonality: a chaos increment `∑_{a,b} α_ab(w_aw_b − δ_ab)` of a step `j < n` with
bounded coefficients measurable for the past at `j` is orthogonal to every square integrable
function measurable for the past at `j`. -/
private theorem stepTests_orth {j : ℕ} (hj : j < n) {F : GridSpace ι n Ωs → ℝ}
    (hF : Measurable[gridPast j] F) (hF2 : MemLp F 2 (gridMeasure P))
    {α : GridSpace ι n Ωs → Matrix ι ι ℝ} (hα : Measurable[gridPast j] α) {h : ℝ}
    (hαb : ∀ ω a b, |α ω a b| ≤ h) :
    ∫ ω, F ω * ∑ a, ∑ b, α ω a b * (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0)
      ∂(gridMeasure P) = 0 := by
  have := stepTests_isProb (ι := ι) P
  have hFH : ∀ a b, Measurable[gridPast j] (fun ω => F ω * α ω a b) := fun a b => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast j
    exact hF.mul hα.eval_matrix
  have hFH2 : ∀ a b, MemLp (fun ω => F ω * α ω a b) 2 (gridMeasure P) := fun a b => by
    have hm := (hFH a b).mono (gridPast_le j) le_rfl
    refine (hF2.const_mul h).of_le hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have h0 : 0 ≤ h := (abs_nonneg _).trans (hαb ω a b)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    rw [mul_comm h]
    exact mul_le_mul_of_nonneg_left (hαb ω a b) (abs_nonneg _)
  have hint : ∀ a b, Integrable (fun ω => (F ω * α ω a b) *
      (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0)) (gridMeasure P) := fun a b =>
    (hFH2 a b).integrable_mul (stepTests_u_memLp P j a b)
  have heq : (fun ω => F ω * ∑ a, ∑ b,
      α ω a b * (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0)) =
      fun ω => ∑ a, ∑ b, (F ω * α ω a b) *
        (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) := by
    funext ω
    simp only [Finset.mul_sum, mul_assoc]
  rw [heq, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hint a b]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hind : IndepFun (fun ω => F ω * α ω a b)
      (fun ω => drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) (gridMeasure P) :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (gridFuture_indep P j) (stepTests_u_meas j a b).1.comap_le) (hFH a b).comap_le)
  have h1 := IndepFun.integral_mul_eq_mul_integral hind
    ((hFH a b).mono (gridPast_le j) le_rfl).aestronglyMeasurable
    (stepTests_u_memLp P j a b).aestronglyMeasurable
  simp only [Pi.mul_apply] at h1
  rw [h1, stepTests_u_mean P hj a b, mul_zero]

/-- The weighted second moment of a chaos increment of a step `j < n`: for a weight `F ∈ [0, 1]`
and coefficients `α`, both measurable for the past at `j`,
`E[F(∑ α_ab(w_aw_b − δ_ab))²] = E[F ∑ α_ab(α_ab + α_ba)]`. -/
private theorem stepTests_second {j : ℕ} (hj : j < n) {F : GridSpace ι n Ωs → ℝ}
    (hF : Measurable[gridPast j] F) (hF01 : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1)
    {α : GridSpace ι n Ωs → Matrix ι ι ℝ} (hα : Measurable[gridPast j] α) {h : ℝ}
    (hαb : ∀ ω a b, |α ω a b| ≤ h) :
    ∫ ω, F ω * (∑ a, ∑ b, α ω a b *
        (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0)) ^ 2 ∂(gridMeasure P) =
      ∫ ω, F ω * ∑ a, ∑ b, α ω a b * (α ω a b + α ω b a) ∂(gridMeasure P) := by
  have := stepTests_isProb (ι := ι) P
  set u : ι → ι → GridSpace ι n Ωs → ℝ := fun a b ω =>
    drawAt ω j a * drawAt ω j b - if a = b then 1 else 0 with hu
  have hW : ∀ a b c d, Measurable[gridPast j] (fun ω => F ω * α ω a b * α ω c d) :=
    fun a b c d => by
      let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast j
      exact (hF.mul hα.eval_matrix).mul hα.eval_matrix
  have hWb : ∀ a b c d ω, ‖F ω * α ω a b * α ω c d‖ ≤ h * h := fun a b c d ω => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hF01 ω).1]
    have h1 := hαb ω a b
    have h2 := hαb ω c d
    have h3 := (hF01 ω).2
    have h0 : 0 ≤ h := (abs_nonneg _).trans h1
    calc F ω * |α ω a b| * |α ω c d| ≤ 1 * h * h := by gcongr
      _ = h * h := by ring
  have huu : ∀ a b c d, Integrable (fun ω => u a b ω * u c d ω) (gridMeasure P) :=
    fun a b c d => (stepTests_u_memLp P j a b).integrable_mul (stepTests_u_memLp P j c d)
  have hint : ∀ a b c d, Integrable (fun ω => (F ω * α ω a b * α ω c d) * (u a b ω * u c d ω))
      (gridMeasure P) := fun a b c d =>
    (huu a b c d).bdd_mul ((hW a b c d).mono (gridPast_le j) le_rfl).aestronglyMeasurable
      (ae_of_all _ (hWb a b c d))
  have hterm : ∀ a b c d, ∫ ω, (F ω * α ω a b * α ω c d) * (u a b ω * u c d ω)
      ∂(gridMeasure P) = (∫ ω, F ω * α ω a b * α ω c d ∂(gridMeasure P)) *
        ((if a = c ∧ b = d then 1 else 0) + (if a = d ∧ b = c then 1 else 0)) := by
    intro a b c d
    have hm : Measurable[gridFuture j] (fun ω => u a b ω * u c d ω) := by
      let _ : MeasurableSpace (GridSpace ι n Ωs) := gridFuture j
      exact (stepTests_u_meas j a b).1.mul (stepTests_u_meas j c d).1
    have hind : IndepFun (fun ω => F ω * α ω a b * α ω c d) (fun ω => u a b ω * u c d ω)
        (gridMeasure P) :=
      (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (indep_of_indep_of_le_right
        (gridFuture_indep P j) hm.comap_le) (hW a b c d).comap_le)
    have h1 := IndepFun.integral_mul_eq_mul_integral hind
      ((hW a b c d).mono (gridPast_le j) le_rfl).aestronglyMeasurable
      (huu a b c d).aestronglyMeasurable
    simp only [Pi.mul_apply] at h1
    rw [h1]
    congr 1
    exact stepTests_u_cov P hj a b c d
  have hexp : ∀ ω, F ω * (∑ a, ∑ b, α ω a b * u a b ω) ^ 2 =
      ∑ a, ∑ b, ∑ c, ∑ d, (F ω * α ω a b * α ω c d) * (u a b ω * u c d ω) := fun ω => by
    rw [sq]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  have hI : ∀ a b c d, Integrable (fun ω => F ω * α ω a b * α ω c d) (gridMeasure P) :=
    fun a b c d => Integrable.of_bound
      ((hW a b c d).mono (gridPast_le j) le_rfl).aestronglyMeasurable
      (h * h) (ae_of_all _ (hWb a b c d))
  have hI2 : ∀ a b, Integrable (fun ω => F ω * α ω a b * α ω a b + F ω * α ω a b * α ω b a)
      (gridMeasure P) := fun a b => (hI a b a b).add (hI a b b a)
  have hR : ∀ ω, F ω * ∑ a, ∑ b, α ω a b * (α ω a b + α ω b a) =
      ∑ a, ∑ b, (F ω * α ω a b * α ω a b + F ω * α ω a b * α ω b a) := fun ω => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [integral_congr_ae (ae_of_all _ hexp), integral_congr_ae (ae_of_all _ hR),
    integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hint a b c d,
    integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI2 a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
      integrable_finsetSum _ fun d _ => hint a b c d,
    integral_finsetSum _ fun b _ => hI2 a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hint a b c d,
    integral_add (hI a b a b) (hI a b b a)]
  have hc : ∀ c, ∫ ω, ∑ d, F ω * α ω a b * α ω c d * (u a b ω * u c d ω) ∂(gridMeasure P) =
      ∑ d, (∫ ω, F ω * α ω a b * α ω c d ∂(gridMeasure P)) *
        ((if a = c ∧ b = d then 1 else 0) + (if a = d ∧ b = c then 1 else 0)) := fun c => by
    rw [integral_finsetSum _ fun d _ => hint a b c d]
    exact Finset.sum_congr rfl fun d _ => hterm a b c d
  simp_rw [hc, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_and]
  simp [Finset.sum_ite_eq]

/-- Doob's inequality for a chaos sum `X_k = ∑_{i<k} ∑ α_i(w_iw_iᵀ − I)` started at node `a` and
weighted by an event `E` of the past at `a`: the expected maximum of `1_E X²` over the nodes
`a, …, n` is at most four times `E[1_E ∑_{i<n} ∑ α_i,ab(α_i,ab + α_i,ba)]`; the coefficients are
bounded, measurable for the past and vanish outside `[a, n)`. -/
private theorem stepTests_condDoob {a : ℕ} (han : a ≤ n) {E : Set (GridSpace ι n Ωs)}
    (hE : MeasurableSet[gridPast a] E) {α : ℕ → GridSpace ι n Ωs → Matrix ι ι ℝ}
    (hα : ∀ i, Measurable[gridPast i] (α i)) {h : ℝ} (hαb : ∀ i ω y y', |α i ω y y'| ≤ h)
    (hα0 : ∀ i ω, ¬ (a ≤ i ∧ i < n) → α i ω = 0) :
    Integrable (fun ω => ⨆ j : Fin (n - a + 1), (E.indicator (fun ω =>
      ∑ i ∈ Finset.range (a + j), ∑ y, ∑ y', α i ω y y' *
        (drawAt ω i y * drawAt ω i y' - if y = y' then 1 else 0)) ω) ^ 2) (gridMeasure P) ∧
    ∫ ω, ⨆ j : Fin (n - a + 1), (E.indicator (fun ω =>
      ∑ i ∈ Finset.range (a + j), ∑ y, ∑ y', α i ω y y' *
        (drawAt ω i y * drawAt ω i y' - if y = y' then 1 else 0)) ω) ^ 2 ∂(gridMeasure P) ≤
      4 * ∫ ω, E.indicator (fun ω => ∑ i ∈ Finset.range n, ∑ y, ∑ y',
        α i ω y y' * (α i ω y y' + α i ω y' y)) ω ∂(gridMeasure P) ∧
    Integrable (fun ω => E.indicator (fun ω => ∑ i ∈ Finset.range n, ∑ y, ∑ y',
        α i ω y y' * (α i ω y y' + α i ω y' y)) ω) (gridMeasure P) := by
  have := stepTests_isProb (ι := ι) P
  set D : ℕ → GridSpace ι n Ωs → ℝ := fun i ω => ∑ y, ∑ y', α i ω y y' *
    (drawAt ω i y * drawAt ω i y' - if y = y' then 1 else 0) with hDdef
  set X : ℕ → GridSpace ι n Ωs → ℝ := fun k ω => ∑ i ∈ Finset.range k, D i ω with hXdef
  set T : ℕ → GridSpace ι n Ωs → ℝ := fun i ω => ∑ y, ∑ y',
    α i ω y y' * (α i ω y y' + α i ω y' y) with hTdef
  have hEm : MeasurableSet E := gridPast_le a _ hE
  have hEk : ∀ k, a ≤ k → MeasurableSet[gridPast k] E := fun k hk => gridPast_mono hk _ hE
  have hD0 : ∀ i ω, ¬ (a ≤ i ∧ i < n) → D i ω = 0 := fun i ω hi => by
    simp [hDdef, hα0 i ω hi]
  have hT0 : ∀ i ω, ¬ (a ≤ i ∧ i < n) → T i ω = 0 := fun i ω hi => by
    simp [hTdef, hα0 i ω hi]
  have hDm : ∀ i k, i < k → Measurable[gridPast k] (D i) := fun i k hik => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
    refine Finset.measurable_sum _ fun y _ => Finset.measurable_sum _ fun y' _ => ?_
    exact ((hα i).mono (gridPast_mono hik.le) le_rfl).eval_matrix.mul
      ((stepTests_u_meas i y y').2.mono (gridPast_mono (Nat.succ_le_of_lt hik)) le_rfl)
  have hXm : ∀ k, Measurable[gridPast k] (X k) := fun k => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
    exact Finset.measurable_sum _ fun i hi => hDm i k (Finset.mem_range.1 hi)
  have hDL : ∀ i, MemLp (D i) 2 (gridMeasure P) := fun i => by
    refine memLp_finsetSum _ fun y _ => memLp_finsetSum _ fun y' _ => ?_
    have hm : Measurable fun ω => α i ω y y' :=
      ((hα i).mono (gridPast_le i) le_rfl).eval_matrix
    have hu := stepTests_u_memLp P i y y'
    refine (hu.const_mul h).of_le (hm.aestronglyMeasurable.mul hu.aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    have h0 : 0 ≤ h := (abs_nonneg _).trans (hαb i ω y y')
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (hαb i ω y y') (abs_nonneg _)
  have hXL : ∀ k, MemLp (X k) 2 (gridMeasure P) := fun k =>
    memLp_finsetSum _ fun i _ => hDL i
  have hTm : ∀ i, Measurable[gridPast i] (T i) := fun i => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast i
    exact Finset.measurable_sum _ fun y _ => Finset.measurable_sum _ fun y' _ =>
      (hα i).eval_matrix.mul ((hα i).eval_matrix.add (hα i).eval_matrix)
  have hTb : ∀ i ω, |T i ω| ≤ (Fintype.card ι : ℝ) ^ 2 * (2 * h ^ 2) := fun i ω => by
    calc |T i ω| ≤ ∑ y, ∑ y', |α i ω y y' * (α i ω y y' + α i ω y' y)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y : ι, ∑ _y' : ι, 2 * h ^ 2 := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => ?_
          rw [abs_mul]
          have h0 : 0 ≤ h := (abs_nonneg _).trans (hαb i ω y y')
          have h1 := hαb i ω y y'
          have h2 : |α i ω y y' + α i ω y' y| ≤ 2 * h :=
            (abs_add_le _ _).trans (by linarith [hαb i ω y' y])
          nlinarith [abs_nonneg (α i ω y y'), abs_nonneg (α i ω y y' + α i ω y' y)]
      _ = (Fintype.card ι : ℝ) ^ 2 * (2 * h ^ 2) := by
          simp [Finset.card_univ]; ring
  have hTi : ∀ i, Integrable (fun ω => E.indicator (fun _ => (1 : ℝ)) ω * T i ω)
      (gridMeasure P) := fun i =>
    Integrable.of_bound (((measurable_const.indicator hEm)).mul
      ((hTm i).mono (gridPast_le i) le_rfl)).aestronglyMeasurable
      ((Fintype.card ι : ℝ) ^ 2 * (2 * h ^ 2)) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hω : ω ∈ E
        · simp only [Set.indicator_of_mem hω, abs_one, one_mul]; exact hTb i ω
        · simp only [Set.indicator_of_notMem hω, abs_zero, zero_mul]
          exact (abs_nonneg _).trans (hTb i ω))
  -- the indicator of `E` as a weight
  set FE : GridSpace ι n Ωs → ℝ := E.indicator (fun _ => (1 : ℝ)) with hFE
  have hFE01 : ∀ ω, 0 ≤ FE ω ∧ FE ω ≤ 1 := fun ω => by
    by_cases hω : ω ∈ E <;> simp [hFE, hω]
  have hind : ∀ (f : GridSpace ι n Ωs → ℝ) ω, E.indicator f ω = FE ω * f ω := fun f ω => by
    by_cases hω : ω ∈ E <;> simp [hFE, hω]
  have hFEm : ∀ k, a ≤ k → Measurable[gridPast k] FE := fun k hk => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
    exact measurable_const.indicator (hEk k hk)
  -- the weighted second moment of the sum
  have hsecond : ∀ k, ∫ ω, FE ω * X k ω ^ 2 ∂(gridMeasure P) =
      ∑ i ∈ Finset.range k, ∫ ω, FE ω * T i ω ∂(gridMeasure P) := by
    intro k
    induction k with
    | zero => simp [hXdef]
    | succ k ih =>
      have hexp : (fun ω => FE ω * X (k + 1) ω ^ 2) = fun ω => FE ω * X k ω ^ 2 +
          (2 * (FE ω * X k ω * D k ω) + FE ω * D k ω ^ 2) := by
        funext ω
        simp only [hXdef, Finset.sum_range_succ]
        ring
      have hFX : MemLp (fun ω => FE ω * X k ω) 2 (gridMeasure P) := by
        refine (hXL k).of_le (((measurable_const.indicator hEm)).aestronglyMeasurable.mul
          (hXL k).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        have := hFE01 ω
        rw [abs_of_nonneg this.1]
        exact mul_le_of_le_one_left (abs_nonneg _) this.2
      have hi1 : Integrable (fun ω => FE ω * X k ω ^ 2) (gridMeasure P) := by
        have h1 := hFX.integrable_mul (hXL k)
        refine h1.congr (ae_of_all _ fun ω => ?_)
        simp only [Pi.mul_apply]
        ring
      have hi2 : Integrable (fun ω => FE ω * X k ω * D k ω) (gridMeasure P) :=
        hFX.integrable_mul (hDL k)
      have hi3 : Integrable (fun ω => FE ω * D k ω ^ 2) (gridMeasure P) := by
        have hFD : MemLp (fun ω => FE ω * D k ω) 2 (gridMeasure P) := by
          refine (hDL k).of_le (((measurable_const.indicator hEm)).aestronglyMeasurable.mul
            (hDL k).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          have := hFE01 ω
          rw [abs_of_nonneg this.1]
          exact mul_le_of_le_one_left (abs_nonneg _) this.2
        refine (hFD.integrable_mul (hDL k)).congr (ae_of_all _ fun ω => ?_)
        simp only [Pi.mul_apply]
        ring
      have hi23 : Integrable (fun ω => 2 * (FE ω * X k ω * D k ω) + FE ω * D k ω ^ 2)
          (gridMeasure P) := (hi2.const_mul 2).add hi3
      have hi2' : Integrable (fun ω => 2 * (FE ω * X k ω * D k ω)) (gridMeasure P) :=
        hi2.const_mul 2
      rw [hexp, integral_add hi1 hi23, integral_add hi2' hi3, integral_const_mul, ih,
        Finset.sum_range_succ]
      by_cases hk : a ≤ k ∧ k < n
      · have horth : ∫ ω, FE ω * X k ω * D k ω ∂(gridMeasure P) = 0 := by
          have h1 := stepTests_orth (P := P) hk.2 (F := fun ω => FE ω * X k ω)
            (by
              let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
              exact (hFEm k hk.1).mul (hXm k)) hFX (hα k) (hαb k)
          exact h1
        have hsec := stepTests_second (P := P) hk.2 (hFEm k hk.1) hFE01 (hα k) (hαb k)
        rw [horth, mul_zero, zero_add]
        simp only [hDdef, hTdef] at hsec ⊢
        rw [hsec]
      · have h1 : (fun ω => FE ω * X k ω * D k ω) = fun _ => 0 := by
          funext ω; rw [hD0 k ω hk, mul_zero]
        have h2 : (fun ω => FE ω * D k ω ^ 2) = fun _ => 0 := by
          funext ω; rw [hD0 k ω hk]; ring
        have h3 : (fun ω => FE ω * T k ω) = fun _ => 0 := by
          funext ω; rw [hT0 k ω hk, mul_zero]
        rw [h1, h2, h3]
        simp
  -- the stopped process from node `a`
  set Z : ℕ → GridSpace ι n Ωs → ℝ := fun j => E.indicator (X (a + j)) with hZdef
  have hZm : ∀ j, Measurable[gridPast (a + j)] (Z j) := fun j => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (a + j)
    exact (hXm (a + j)).indicator (hEk (a + j) (Nat.le_add_right a j))
  have hZL : ∀ j, MemLp (Z j) 2 (gridMeasure P) := fun j =>
    (hXL (a + j)).indicator hEm.nullMeasurableSet
  have hmart : ∀ j, (gridMeasure P)[fun ω => Z (j + 1) ω - Z j ω | gridPast (a + j)]
      =ᵐ[gridMeasure P] 0 := by
    intro j
    have hdiff : (fun ω => Z (j + 1) ω - Z j ω) = fun ω => FE ω * D (a + j) ω := by
      funext ω
      simp only [hZdef, hind, show a + (j + 1) = a + j + 1 by ring, hXdef,
        Finset.sum_range_succ]
      ring
    rw [hdiff]
    by_cases hj : a + j < n
    · have h0 : (0 : GridSpace ι n Ωs → ℝ) =ᵐ[gridMeasure P]
          (gridMeasure P)[fun ω => FE ω * D (a + j) ω | gridPast (a + j)] := by
        have hint : Integrable (fun ω => FE ω * D (a + j) ω) (gridMeasure P) := by
          refine ((hDL (a + j)).integrable one_le_two).bdd_mul
            (c := 1) (measurable_const.indicator hEm).aestronglyMeasurable
            (ae_of_all _ fun ω => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hFE01 ω).1]
          exact (hFE01 ω).2
        refine ae_eq_condExp_of_forall_setIntegral_eq (gridPast_le (a + j)) hint
          (fun s _ _ => integrableOn_zero) (fun s hs _ => ?_) aestronglyMeasurable_zero
        have hs' : MeasurableSet s := gridPast_le (a + j) s hs
        have hsE : MeasurableSet[gridPast (a + j)] (s ∩ E) :=
          MeasurableSet.inter (m := gridPast (a + j)) hs (hEk (a + j) (Nat.le_add_right a j))
        have hF : Measurable[gridPast (a + j)] ((s ∩ E).indicator fun _ => (1 : ℝ)) := by
          let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (a + j)
          exact measurable_const.indicator hsE
        have hF2 : MemLp ((s ∩ E).indicator fun _ => (1 : ℝ)) 2 (gridMeasure P) :=
          (memLp_const (1 : ℝ)).indicator (hs'.inter hEm).nullMeasurableSet
        have h1 := stepTests_orth (P := P) hj hF hF2 (hα (a + j)) (hαb (a + j))
        simp only [Pi.zero_apply, integral_zero]
        rw [← integral_indicator hs']
        refine (Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) h1).symm
        by_cases hω : ω ∈ s <;> by_cases hωE : ω ∈ E <;> simp [hω, hωE, hFE, hDdef]
      exact h0.symm
    · have : (fun ω => FE ω * D (a + j) ω) = (0 : GridSpace ι n Ωs → ℝ) := by
        funext ω
        rw [hD0 (a + j) ω (fun h => hj h.2), mul_zero]
        rfl
      rw [this, condExp_zero]
  have hdoob := grid_doobL2 P a (n - a) Z hZm (fun j => (hZL j).integrable_sq) hmart
  -- the supremum of the squares
  have hbdd : ∀ ω, BddAbove (Set.range fun j : Fin (n - a + 1) => Z j ω ^ 2) := fun ω =>
    (Set.finite_range _).bddAbove
  have hM0 : ∀ ω, 0 ≤ ⨆ j : Fin (n - a + 1), Z j ω ^ 2 := fun ω =>
    (sq_nonneg _).trans (le_ciSup (hbdd ω) 0)
  have e2 : (fun ω => E.indicator (fun ω => ∑ i ∈ Finset.range n, T i ω) ω) =
      fun ω => ∑ i ∈ Finset.range n, FE ω * T i ω := by
    funext ω
    rw [hind, Finset.mul_sum]
  refine ⟨?_, ?_, ?_⟩
  · refine (integrable_finsetSum (Finset.univ : Finset (Fin (n - a + 1)))
      fun j _ => (hZL (j : ℕ)).integrable_sq).mono'
      (Measurable.iSup fun j : Fin (n - a + 1) =>
        ((hZm j).mono (gridPast_le _) le_rfl).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hM0 ω)]
    exact ciSup_le fun j => Finset.single_le_sum (f := fun j : Fin (n - a + 1) => Z j ω ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  · have hlast : ∫ ω, Z (n - a) ω ^ 2 ∂(gridMeasure P) = ∫ ω, E.indicator (fun ω =>
        ∑ i ∈ Finset.range n, T i ω) ω ∂(gridMeasure P) := by
      have e1 : (fun ω => Z (n - a) ω ^ 2) = fun ω => FE ω * X n ω ^ 2 := by
        funext ω
        simp only [hZdef, hind, Nat.add_sub_cancel' han]
        have := hFE01 ω
        by_cases hω : ω ∈ E <;> simp [hFE, hω]
      rw [e1, e2, hsecond, integral_finsetSum _ fun i _ => hTi i]
    simp only [hZdef] at hdoob hlast ⊢
    rw [← hlast]
    exact hdoob
  · simp only [hTdef] at e2
    rw [e2]
    exact integrable_finsetSum _ fun i _ => hTi i

end GridChaos


/-- The quadratic form minus the trace, entrywise, for a complex matrix and a real vector:
`wᵀMw − tr M = ∑_{a,b} M_ab(w_aw_b − δ_ab)`. -/
private theorem stepTests_quadC {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (w : ι → ℝ) :
    (fun y => ((w y : ℝ) : ℂ)) ⬝ᵥ (M *ᵥ fun y => ((w y : ℝ) : ℂ)) - M.trace =
      ∑ a, ∑ b, M a b * ((w a * w b - if a = b then 1 else 0 : ℝ) : ℂ) := by
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Complex.ofReal_sub,
    Complex.ofReal_mul, mul_sub, Finset.sum_sub_distrib, apply_ite (fun x : ℝ => (x : ℂ)),
    Complex.ofReal_one, Complex.ofReal_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The standard Gaussian tail: `P(|g| > t) ≤ 2e^{−t²/2}` for `t ≥ 0`. -/
private theorem stepTests_gauss_tail {t : ℝ} (ht : 0 ≤ t) :
    gaussianReal 0 1 {x | t < |x|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) := by
  have hint : ∀ s : ℝ, Integrable (fun x : ℝ => Real.exp (s * x)) (gaussianReal 0 1) :=
    fun s => integrable_exp_mul_gaussianReal s
  have h1 : (gaussianReal 0 1).real {x | t ≤ x} ≤ Real.exp (-t ^ 2 / 2) := by
    have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) t ht (hint t)
    rw [mgf_id_gaussianReal] at h
    refine h.trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have h2 : (gaussianReal 0 1).real {x | t ≤ -x} ≤ Real.exp (-t ^ 2 / 2) := by
    have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := fun x => -x) t ht
      (by simpa [mul_neg, ← neg_mul] using hint (-t))
    rw [show (fun x : ℝ => -x) = -id from rfl, mgf_neg, mgf_id_gaussianReal] at h
    refine h.trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hsub : {x : ℝ | t < |x|} ⊆ {x | t ≤ x} ∪ {x | t ≤ -x} := by
    intro x hx
    rcases lt_abs.1 (show t < |x| from hx) with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  have hreal : (gaussianReal 0 1).real {x | t < |x|} ≤ 2 * Real.exp (-t ^ 2 / 2) := by
    calc (gaussianReal 0 1).real {x | t < |x|}
        ≤ (gaussianReal 0 1).real ({x | t ≤ x} ∪ {x | t ≤ -x}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (gaussianReal 0 1).real {x | t ≤ x} + (gaussianReal 0 1).real {x | t ≤ -x} :=
          measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-t ^ 2 / 2) := by linarith
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-! ### Conditional tests from a start node `a` -/

section Tests

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]


/-- The nodes `a ≤ j < a + τ` of a stopping index `τ` from node `a` form an event of the past
at `j`. -/
private theorem stepTests_stop_meas {a : ℕ} {τ : GridSpace (Site l) n Ωs → ℕ}
    (hτ : IsStopIdx a τ) (j : ℕ) :
    MeasurableSet[gridPast j] {ω : GridSpace (Site l) n Ωs | a ≤ j ∧ j < a + τ ω} := by
  by_cases haj : a ≤ j
  · have h := hτ (j - a)
    rw [Nat.add_sub_cancel' haj] at h
    have e : {ω : GridSpace (Site l) n Ωs | a ≤ j ∧ j < a + τ ω} = {ω | τ ω ≤ j - a}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      omega
    rw [e]
    exact h.compl
  · have e : {ω : GridSpace (Site l) n Ωs | a ≤ j ∧ j < a + τ ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h
      exact absurd h haj
    rw [e]
    exact @MeasurableSet.empty _ (gridPast j)

/-- Every step variance is nonnegative for `γ > 0`. -/
private theorem stepTests_stepVarN_nonneg (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (j : ℕ) :
    0 ≤ g.stepVarN γ j := by
  unfold GridNodes.stepVarN
  split_ifs with h
  · unfold GridNodes.stepVar remVar
    have h1 : g.time (Fin.castSucc ⟨j, h⟩) ≤ g.time (Fin.succ ⟨j, h⟩) :=
      g.strictMono.monotone Fin.castSucc_lt_succ.le
    have h2 := Real.exp_le_exp.2 (neg_le_neg h1)
    nlinarith
  · exact le_rfl


/-- The primitive test of §13.9 started at node `a` and stopped at `a + τ`,
conditionally on every event of the past at `a`. -/
theorem condPrim_test (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ σ r : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hr : 0 ≤ r) (a : ℕ)
    (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
    (hB : ∀ j y, Measurable[gridPast j] (B j y)) (τ : GridSpace (Site l) n Ωs → ℕ)
    (hτ : IsStopIdx a τ)
    (hcap : ∀ ω (w : Site l → ℂ), ∑ j ∈ Finset.Ico a (min (a + τ ω) n), g.stepVarN γ j *
      ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2)
    (hcap' : ∀ ω (w : Site l → ℂ), ∑ j ∈ Finset.Ico a (min (a + τ ω) n), g.stepVarN γ j *
      ∑ y, ∑ p, ‖((B j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast a)
      {ω | ∃ k₁ k₂ : ℕ, a ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ min (a + τ ω) n ∧
        r ≤ opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • B i y ω)}
      (2 * Fintype.card (Site l) * Real.exp (-r ^ 2 / (8 * σ ^ 2))) := by
  classical
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  intro E hE
  set A := {ω : GridSpace (Site l) n Ωs | ∃ k₁ k₂ : ℕ, a ≤ k₁ ∧ k₁ ≤ k₂ ∧
      k₂ ≤ min (a + τ ω) n ∧
      r ≤ opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
        ∑ y, ((drawAt ω i y : ℝ) : ℂ) • B i y ω)} with hA
  rcases lt_or_ge n a with han | han
  · have h0 : E ∩ A = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, hA, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro - ⟨k₁, k₂, h1, h2, h3, -⟩
      have := h3.trans (min_le_right _ _)
      omega
    rw [h0, measure_empty]
    exact bot_le
  -- the coefficient stopped outside `[a, a + τ)`
  set B' : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ :=
    fun j y ω => if a ≤ j ∧ j < a + τ ω then B j y ω else 0 with hB'
  have hB'm : ∀ j y, Measurable[gridPast j] (B' j y) := by
    intro j y
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    exact Measurable.ite (stepTests_stop_meas hτ j) (hB j y) measurable_const
  set H : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ :=
    fun j y ω => fromBlocks 0 (B' j y ω) (B' j y ω)ᴴ 0 with hH
  have hHm : ∀ j y, Measurable[gridPast j] (H j y) := fun j y =>
    @stepTests_dil_meas _ _ (gridPast j) _ (hB'm j y)
  have hH0 : ∀ j < a, ∀ y ω, H j y ω = 0 := by
    intro j hj y ω
    have : ¬ (a ≤ j ∧ j < a + τ ω) := fun h => absurd h.1 (not_le.2 hj)
    simp only [hH, hB', this, ite_false, conjTranspose_zero, fromBlocks_zero]
  have hstop : ∀ ω (u : Site l → ℂ) (C : Matrix (Site l) (Site l) ℂ → Matrix (Site l) (Site l) ℂ),
      C 0 = 0 → ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, ∑ p, ‖(C (B' j y ω) *ᵥ u) p‖ ^ 2 =
        ∑ j ∈ Finset.Ico a (min (a + τ ω) n), g.stepVarN γ j *
          ∑ y, ∑ p, ‖(C (B j y ω) *ᵥ u) p‖ ^ 2 := by
    intro ω u C hC
    rw [← stepTests_filter_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : a ≤ j ∧ j < a + τ ω
    · simp [hB', h]
    · simp [hB', h, hC]
  have hcapH : ∀ ω (u : Site l ⊕ Site l → ℂ), ∑ j ∈ Finset.range n, g.stepVarN γ j *
      ∑ c, ∑ p, ‖(H j c ω *ᵥ u) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖u p‖ ^ 2 := by
    intro ω u
    have h1 := hcap ω (u ∘ Sum.inr)
    have h2 := hcap' ω (u ∘ Sum.inl)
    have e1 := hstop ω (u ∘ Sum.inr) id rfl
    have e2 := hstop ω (u ∘ Sum.inl) conjTranspose conjTranspose_zero
    simp only [id] at e1 e2
    simp only [hH, stepTests_dil_normSq, Finset.sum_add_distrib, mul_add]
    rw [Fintype.sum_sum_type]
    simp only [Function.comp_apply] at h1 h2 e1 e2 ⊢
    linarith
  -- the primitive with the stopped coefficient
  set M : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ := fun k ω =>
    ∑ j ∈ Finset.range k, ((Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
      ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B' j y ω with hM
  have hMB : ∀ ω k, k ≤ a + τ ω → M k ω = ∑ j ∈ Finset.Ico a k,
      ((Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) • ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω := by
    intro ω k hk
    rw [← stepTests_filter_eq' hk, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : a ≤ j ∧ j < a + τ ω
    · simp [hB', h]
    · simp [hB', h]
  have hXM : ∀ k ω, (∑ j ∈ Finset.range k,
      (((fun (_ : ℕ) (_ : GridSpace (Site l) n Ωs) (_ : Site l → ℝ) => (1 : ℝ)) j ω
        (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
        ∑ c, ((drawAt ω j c : ℝ) : ℂ) • H j c ω) = fromBlocks 0 (M k ω) (M k ω)ᴴ 0 := by
    intro k ω
    simp only [hH, stepTests_dil_sum, one_mul, hM]
  -- the bound at every level `r' < r`
  have key : ∀ r' : ℝ, 0 ≤ r' → r' < r → gridMeasure P (E ∩ A) ≤
      ENNReal.ofReal (2 * Fintype.card (Site l) * Real.exp (-r' ^ 2 / (8 * σ ^ 2))) *
        gridMeasure P E := by
    intro r' hr' hrr
    have hr2 : 0 ≤ r' / 2 := by linarith
    have hmax := Anderson2D.Spatial.stoppedSteps_matrixCond P g hγ H hHm
      (fun j y ω => stepTests_dil_herm _)
      (fun _ _ _ => (1 : ℝ)) (fun _ => measurable_const) (fun _ _ _ => Or.inr rfl)
      (fun _ _ _ => rfl) hσ hr2 hcapH a han hH0 E hE
    have he : (Fintype.card (Site l ⊕ Site l) : ℝ) * Real.exp (-(r' / 2) ^ 2 / (2 * σ ^ 2)) =
        2 * Fintype.card (Site l) * Real.exp (-r' ^ 2 / (8 * σ ^ 2)) := by
      rw [Fintype.card_sum, Nat.cast_add, ← two_mul]
      congr 2
      field_simp
      ring
    rw [he] at hmax
    refine (measure_mono ?_).trans hmax
    rintro ω ⟨hωE, k₁, k₂, hak, hk12, hk2, hrS⟩
    refine ⟨hωE, ?_⟩
    have hk2τ : k₂ ≤ a + τ ω := hk2.trans (min_le_left _ _)
    have hk2n : k₂ ≤ n := hk2.trans (min_le_right _ _)
    have hS : (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
        ∑ y, ((drawAt ω i y : ℝ) : ℂ) • B i y ω) = M k₂ ω - M k₁ ω := by
      rw [hMB ω k₂ hk2τ, hMB ω k₁ (hk12.trans hk2τ), ← Finset.sum_Ico_consecutive _ hak hk12,
        add_sub_cancel_left]
    rw [hS] at hrS
    set S := M k₂ ω - M k₁ ω with hSdef
    -- a unit vector on which `S` exceeds `r'`
    have hnot : ¬ OpNormLe S r' := by
      intro h
      have : opNorm S ≤ r' := csInf_le ⟨0, fun t ht => ht.1⟩ ⟨hr', h⟩
      linarith
    simp only [OpNormLe, not_forall, not_le] at hnot
    obtain ⟨x, hx⟩ := hnot
    have hx0 : 0 < ∑ a, ‖x a‖ ^ 2 := by
      rcases (Finset.sum_nonneg fun a _ => sq_nonneg ‖x a‖ :
        (0 : ℝ) ≤ ∑ a, ‖x a‖ ^ 2).eq_or_lt with h0 | h0
      · have hle := opNormLe_opNorm S x
        rw [← h0, mul_zero] at hle hx
        linarith
      · exact h0
    set N := Real.sqrt (∑ a, ‖x a‖ ^ 2) with hN
    have hN0 : 0 < N := Real.sqrt_pos.2 hx0
    have hNN : N ^ 2 = ∑ a, ‖x a‖ ^ 2 := Real.sq_sqrt hx0.le
    set w : Site l → ℂ := (((1 / N : ℝ) : ℂ)) • x with hw
    have hw1 : ∑ p, ‖w p‖ ^ 2 = 1 := by
      rw [hw, stepTests_normSq_smul, ← hNN]
      field_simp
    have hSw : r' < Real.sqrt (∑ p, ‖(S *ᵥ w) p‖ ^ 2) := by
      rw [hw, mulVec_smul, stepTests_normSq_smul]
      rw [show (1 / N) ^ 2 * ∑ p, ‖(S *ᵥ x) p‖ ^ 2 = (∑ p, ‖(S *ᵥ x) p‖ ^ 2) / N ^ 2 by
        field_simp]
      rw [Real.lt_sqrt hr', lt_div_iff₀ (by positivity), hNN]
      exact hx
    -- one of the two endpoints exceeds `r'/2`
    have htri : Real.sqrt (∑ p, ‖(S *ᵥ w) p‖ ^ 2) ≤
        Real.sqrt (∑ p, ‖(M k₂ ω *ᵥ w) p‖ ^ 2) + Real.sqrt (∑ p, ‖(M k₁ ω *ᵥ w) p‖ ^ 2) := by
      rw [stepTests_l2, stepTests_l2, stepTests_l2, hSdef, sub_mulVec, WithLp.toLp_sub]
      exact norm_sub_le _ _
    have hend : ∃ k, k ≤ n ∧ r' / 2 < Real.sqrt (∑ p, ‖(M k ω *ᵥ w) p‖ ^ 2) := by
      by_contra hno
      push Not at hno
      have h1 := hno k₂ hk2n
      have h2 := hno k₁ (hk12.trans hk2n)
      linarith
    obtain ⟨k, hkn, hk⟩ := hend
    have hpos : 0 < ∑ p, ‖(M k ω *ᵥ w) p‖ ^ 2 := by
      by_contra h0
      push Not at h0
      have : ∑ p, ‖(M k ω *ᵥ w) p‖ ^ 2 = 0 :=
        le_antisymm h0 (Finset.sum_nonneg fun p _ => sq_nonneg _)
      rw [this, Real.sqrt_zero] at hk
      linarith
    obtain ⟨u, hu, hqu⟩ := stepTests_dil_witness (M k ω) w hw1 hpos hk.le
    refine ⟨k, hkn, u, hu, ?_⟩
    rw [hXM k ω]
    exact hqu
  -- passing to the limit `r' → r`
  have hfin : gridMeasure P E ≠ ⊤ := measure_ne_top _ _
  rcases hr.eq_or_lt with h0 | hpos
  · subst h0
    have hcard : (1 : ℝ) ≤ Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
    have h1 : (1 : ENNReal) ≤ ENNReal.ofReal (2 * Fintype.card (Site l) *
        Real.exp (-(0 : ℝ) ^ 2 / (8 * σ ^ 2))) := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [this, neg_zero, zero_div, Real.exp_zero, mul_one]
      linarith
    calc gridMeasure P (E ∩ A) ≤ gridMeasure P E := measure_mono Set.inter_subset_left
      _ = 1 * gridMeasure P E := (one_mul _).symm
      _ ≤ _ := by gcongr
  · set f : ℝ → ℝ := fun x => 2 * (Fintype.card (Site l) : ℝ) * Real.exp (-x ^ 2 / (8 * σ ^ 2))
      with hf
    have hcont : Continuous f := by fun_prop
    have hf0 : ∀ x, 0 ≤ f x := fun x => by positivity
    have hreal : (gridMeasure P).real (E ∩ A) ≤ f r * (gridMeasure P).real E := by
      have hcont' : Continuous fun x => f x * (gridMeasure P).real E := hcont.mul continuous_const
      refine ge_of_tendsto (x := nhdsWithin r (Set.Iio r))
        ((hcont'.tendsto r).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsLT hpos] with x hx
      have h := key x hx.1.le hx.2
      have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf0 x)] at h'
    rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal hfin,
      ← ENNReal.ofReal_mul (hf0 r)]
    exact ENNReal.ofReal_le_ofReal hreal

/-- The second-order chaos sums `Σ (v_i/2)(wᵢᵀHᵢwᵢ − tr Hᵢ)` started at `a`, stopped at
`a + τ`, conditionally on the past at `a`. -/
theorem condChaos_test (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ σ₂ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) (a : ℕ)
    (H : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
    (hH : ∀ j, Measurable[gridPast j] (H j)) (τ : GridSpace (Site l) n Ωs → ℕ)
    (hτ : IsStopIdx a τ)
    (hcap : ∀ ω, ∑ j ∈ Finset.Ico a (min (a + τ ω) n), g.stepVarN γ j ^ 2 *
      ∑ y, ∑ y', ‖H j ω y y'‖ ^ 2 ≤ σ₂ ^ 2) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast a)
      {ω | ∃ k₁ k₂ : ℕ, a ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ min (a + τ ω) n ∧
        r ≤ ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
            (H i ω *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) - (H i ω).trace)‖}
      (8 * σ₂ ^ 2 / r ^ 2) := by
  classical
  have := stepTests_isProb (ι := Site l) P
  intro E hE
  rcases lt_or_ge n a with han | han
  · have h0 : E ∩ {ω : GridSpace (Site l) n Ωs | ∃ k₁ k₂ : ℕ, a ≤ k₁ ∧ k₁ ≤ k₂ ∧
        k₂ ≤ min (a + τ ω) n ∧
        r ≤ ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
            (H i ω *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) - (H i ω).trace)‖} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro - ⟨k₁, k₂, h1, h2, h3, -⟩
      have := h3.trans (min_le_right _ _)
      omega
    rw [h0, measure_empty]
    exact bot_le
  have hv0 := stepTests_stepVarN_nonneg g hγ
  have hvn : ∀ i, n ≤ i → g.stepVarN γ i = 0 := fun i hi => by
    simp [GridNodes.stepVarN, not_lt.2 hi]
  -- the stopped half step variance
  set cc : ℕ → GridSpace (Site l) n Ωs → ℂ := fun i ω =>
    if a ≤ i ∧ i < a + τ ω then ((g.stepVarN γ i / 2 : ℝ) : ℂ) else 0 with hcc
  have hccm : ∀ i, Measurable[gridPast i] (cc i) := fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
    exact Measurable.ite (stepTests_stop_meas hτ i) measurable_const measurable_const
  have hcc0 : ∀ i ω, ¬ (a ≤ i ∧ i < n) → cc i ω = 0 := fun i ω hi => by
    by_cases h : a ≤ i ∧ i < a + τ ω
    · have : n ≤ i := by omega
      simp [hcc, h, hvn i this]
    · simp [hcc, h]
  have hHb : ∀ i ω y y', ‖cc i ω‖ * ‖H i ω y y'‖ ≤ |σ₂| / 2 := by
    intro i ω y y'
    by_cases h : a ≤ i ∧ i < a + τ ω ∧ i < n
    · have hc : cc i ω = ((g.stepVarN γ i / 2 : ℝ) : ℂ) := by
        simp [hcc, h.1, h.2.1]
      have hv := hv0 i
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hmem : i ∈ Finset.Ico a (min (a + τ ω) n) :=
        Finset.mem_Ico.2 ⟨h.1, lt_min h.2.1 h.2.2⟩
      have h1 : (g.stepVarN γ i * ‖H i ω y y'‖) ^ 2 ≤ σ₂ ^ 2 := by
        rw [mul_pow]
        refine le_trans ?_ (hcap ω)
        refine le_trans ?_ (Finset.single_le_sum (f := fun j => g.stepVarN γ j ^ 2 *
          ∑ y, ∑ y', ‖H j ω y y'‖ ^ 2) (fun j _ => by positivity) hmem)
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact (Finset.single_le_sum (f := fun y' => ‖H i ω y y'‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ y')).trans (Finset.single_le_sum
            (f := fun y => ∑ y', ‖H i ω y y'‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ y))
      have h2 : g.stepVarN γ i * ‖H i ω y y'‖ ≤ |σ₂| :=
        (le_abs_self _).trans (sq_le_sq.1 h1)
      linarith
    · have : cc i ω = 0 := by
        by_cases h' : a ≤ i ∧ i < a + τ ω
        · have : n ≤ i := by omega
          simp [hcc, h', hvn i this]
        · simp [hcc, h']
      rw [this, norm_zero, zero_mul]
      positivity
  -- the real and imaginary coefficient matrices
  set α : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ := fun i ω =>
    of fun y y' => (cc i ω * H i ω y y').re with hα
  set β : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ := fun i ω =>
    of fun y y' => (cc i ω * H i ω y y').im with hβ
  have hαm : ∀ i, Measurable[gridPast i] (α i) := fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
    refine Measurable.of_eval fun y => Measurable.of_eval fun y' => ?_
    exact Complex.measurable_re.comp ((hccm i).mul (hH i).eval_matrix)
  have hβm : ∀ i, Measurable[gridPast i] (β i) := fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
    refine Measurable.of_eval fun y => Measurable.of_eval fun y' => ?_
    exact Complex.measurable_im.comp ((hccm i).mul (hH i).eval_matrix)
  have hαb : ∀ i ω y y', |α i ω y y'| ≤ |σ₂| / 2 := fun i ω y y' => by
    simp only [hα, of_apply]
    exact (Complex.abs_re_le_norm _).trans ((norm_mul _ _).le.trans (hHb i ω y y'))
  have hβb : ∀ i ω y y', |β i ω y y'| ≤ |σ₂| / 2 := fun i ω y y' => by
    simp only [hβ, of_apply]
    exact (Complex.abs_im_le_norm _).trans ((norm_mul _ _).le.trans (hHb i ω y y'))
  have hα0 : ∀ i ω, ¬ (a ≤ i ∧ i < n) → α i ω = 0 := fun i ω hi => by
    ext y y'
    simp [hα, hcc0 i ω hi]
  have hβ0 : ∀ i ω, ¬ (a ≤ i ∧ i < n) → β i ω = 0 := fun i ω hi => by
    ext y y'
    simp [hβ, hcc0 i ω hi]
  obtain ⟨hIα, hDα, hTα⟩ := stepTests_condDoob (P := P) han hE hαm hαb hα0
  obtain ⟨hIβ, hDβ, hTβ⟩ := stepTests_condDoob (P := P) han hE hβm hβb hβ0
  have hEm : MeasurableSet E := gridPast_le a _ hE
  -- the brackets along the path
  set Tα : GridSpace (Site l) n Ωs → ℝ := fun ω => ∑ i ∈ Finset.range n, ∑ y, ∑ y',
    α i ω y y' * (α i ω y y' + α i ω y' y) with hTαdef
  set Tβ : GridSpace (Site l) n Ωs → ℝ := fun ω => ∑ i ∈ Finset.range n, ∑ y, ∑ y',
    β i ω y y' * (β i ω y y' + β i ω y' y) with hTβdef
  have hsym : ∀ M : Matrix (Site l) (Site l) ℝ, ∑ y, ∑ y', M y y' * (M y y' + M y' y) ≤
      2 * ∑ y, ∑ y', M y y' ^ 2 := by
    intro M
    have h1 : ∑ y, ∑ y', M y y' * M y' y ≤ ∑ y, ∑ y', (M y y' ^ 2 + M y' y ^ 2) / 2 :=
      Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => by
        nlinarith [sq_nonneg (M y y' - M y' y)]
    have hc : ∑ y, ∑ y', M y' y ^ 2 = ∑ y, ∑ y', M y y' ^ 2 := Finset.sum_comm
    have h2 : ∑ y, ∑ y', (M y y' ^ 2 + M y' y ^ 2) / 2 =
        ((∑ y, ∑ y', M y y' ^ 2) + ∑ y, ∑ y', M y' y ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
    have h3 : ∑ y, ∑ y', M y y' * (M y y' + M y' y) =
        (∑ y, ∑ y', M y y' ^ 2) + ∑ y, ∑ y', M y y' * M y' y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y' _ => ?_
      ring
    rw [h3]
    rw [h2, hc] at h1
    linarith
  have hpath : ∀ ω, Tα ω + Tβ ω ≤ σ₂ ^ 2 / 2 := by
    intro ω
    have hn : ∀ i y y', α i ω y y' ^ 2 + β i ω y y' ^ 2 = ‖cc i ω‖ ^ 2 * ‖H i ω y y'‖ ^ 2 :=
      fun i y y' => by
        simp only [hα, hβ, of_apply]
        rw [← mul_pow, ← norm_mul, Complex.sq_norm, Complex.normSq_apply]
        ring
    have hstep : ∀ i, (∑ y, ∑ y', α i ω y y' * (α i ω y y' + α i ω y' y)) +
        ∑ y, ∑ y', β i ω y y' * (β i ω y y' + β i ω y' y) ≤
        2 * (‖cc i ω‖ ^ 2 * ∑ y, ∑ y', ‖H i ω y y'‖ ^ 2) := by
      intro i
      have h1 := hsym (α i ω)
      have h2 := hsym (β i ω)
      have h3 : (∑ y, ∑ y', α i ω y y' ^ 2) + ∑ y, ∑ y', β i ω y y' ^ 2 =
          ‖cc i ω‖ ^ 2 * ∑ y, ∑ y', ‖H i ω y y'‖ ^ 2 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y' _ => hn i y y'
      linarith
    have hcap' : ∑ i ∈ Finset.range n, ‖cc i ω‖ ^ 2 * ∑ y, ∑ y', ‖H i ω y y'‖ ^ 2 ≤
        σ₂ ^ 2 / 4 := by
      have hc0 := hcap ω
      rw [← stepTests_filter_eq a (τ ω) n, Finset.sum_filter] at hc0
      calc ∑ i ∈ Finset.range n, ‖cc i ω‖ ^ 2 * ∑ y, ∑ y', ‖H i ω y y'‖ ^ 2
          = (∑ i ∈ Finset.range n, (if a ≤ i ∧ i < a + τ ω then
            g.stepVarN γ i ^ 2 * ∑ y, ∑ y', ‖H i ω y y'‖ ^ 2 else 0)) / 4 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h : a ≤ i ∧ i < a + τ ω
            · simp only [h, and_self, ite_true, hcc, Complex.norm_real, Real.norm_eq_abs,
                sq_abs]
              ring
            · simp [hcc, h]
        _ ≤ σ₂ ^ 2 / 4 := div_le_div_of_nonneg_right hc0 (by norm_num)
    calc Tα ω + Tβ ω = ∑ i ∈ Finset.range n, ((∑ y, ∑ y', α i ω y y' * (α i ω y y' + α i ω y' y)) +
          ∑ y, ∑ y', β i ω y y' * (β i ω y y' + β i ω y' y)) := by
          rw [Finset.sum_add_distrib]
      _ ≤ ∑ i ∈ Finset.range n, 2 * (‖cc i ω‖ ^ 2 * ∑ y, ∑ y', ‖H i ω y y'‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hstep i
      _ ≤ σ₂ ^ 2 / 2 := by
          rw [← Finset.mul_sum]
          linarith
  have hEint : ∫ ω, E.indicator Tα ω ∂(gridMeasure P) + ∫ ω, E.indicator Tβ ω ∂(gridMeasure P) ≤
      σ₂ ^ 2 / 2 * (gridMeasure P).real E := by
    rw [← integral_add hTα hTβ]
    calc ∫ ω, (E.indicator Tα ω + E.indicator Tβ ω) ∂(gridMeasure P)
        ≤ ∫ ω, E.indicator (fun _ => σ₂ ^ 2 / 2) ω ∂(gridMeasure P) := by
          refine integral_mono (hTα.add hTβ) ((integrable_const _).indicator hEm) fun ω => ?_
          by_cases hω : ω ∈ E
          · simp only [Set.indicator_of_mem hω]
            exact hpath ω
          · simp [Set.indicator_of_notMem hω]
      _ = σ₂ ^ 2 / 2 * (gridMeasure P).real E := by
          rw [integral_indicator_const _ hEm, smul_eq_mul, mul_comm]
  -- the complex sums from node `0` and their real and imaginary parts
  set Q : ℕ → GridSpace (Site l) n Ωs → ℂ := fun i ω =>
    (fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (H i ω *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
      (H i ω).trace with hQ
  set Sc : ℕ → GridSpace (Site l) n Ωs → ℂ := fun k ω =>
    ∑ i ∈ Finset.range k, cc i ω * Q i ω with hSc
  set Mα : GridSpace (Site l) n Ωs → ℝ := fun ω => ⨆ j : Fin (n - a + 1), (E.indicator
    (fun ω => ∑ i ∈ Finset.range (a + j), ∑ y, ∑ y', α i ω y y' *
      (drawAt ω i y * drawAt ω i y' - if y = y' then 1 else 0)) ω) ^ 2 with hMα
  set Mβ : GridSpace (Site l) n Ωs → ℝ := fun ω => ⨆ j : Fin (n - a + 1), (E.indicator
    (fun ω => ∑ i ∈ Finset.range (a + j), ∑ y, ∑ y', β i ω y y' *
      (drawAt ω i y * drawAt ω i y' - if y = y' then 1 else 0)) ω) ^ 2 with hMβ
  have hre : ∀ k ω, (Sc k ω).re = ∑ i ∈ Finset.range k, ∑ y, ∑ y', α i ω y y' *
      (drawAt ω i y * drawAt ω i y' - if y = y' then 1 else 0) := fun k ω => by
    simp only [hSc, hQ, stepTests_quadC, Finset.mul_sum, Complex.re_sum, ← mul_assoc,
      Complex.re_mul_ofReal, hα, of_apply]
  have him : ∀ k ω, (Sc k ω).im = ∑ i ∈ Finset.range k, ∑ y, ∑ y', β i ω y y' *
      (drawAt ω i y * drawAt ω i y' - if y = y' then 1 else 0) := fun k ω => by
    simp only [hSc, hQ, stepTests_quadC, Finset.mul_sum, Complex.im_sum, ← mul_assoc,
      Complex.im_mul_ofReal, hβ, of_apply]
  have hSa : ∀ ω, Sc a ω = 0 := fun ω => by
    refine Finset.sum_eq_zero fun i hi => ?_
    have : cc i ω = 0 := by simp [hcc, (Finset.mem_range.1 hi).not_ge]
    rw [this, zero_mul]
  have hptw : ∀ ω ∈ E, ∀ k, a ≤ k → k ≤ n → ‖Sc k ω‖ ^ 2 ≤ Mα ω + Mβ ω := by
    intro ω hω k hak hkn
    have hj : k - a < n - a + 1 := by omega
    have hk : a + ((⟨k - a, hj⟩ : Fin (n - a + 1)) : ℕ) = k := by simp; omega
    have hbα : BddAbove (Set.range fun j : Fin (n - a + 1) => (E.indicator
        (fun ω => ∑ i ∈ Finset.range (a + j), ∑ y, ∑ y', α i ω y y' *
          (drawAt ω i y * drawAt ω i y' - if y = y' then 1 else 0)) ω) ^ 2) :=
      (Set.finite_range _).bddAbove
    have hbβ : BddAbove (Set.range fun j : Fin (n - a + 1) => (E.indicator
        (fun ω => ∑ i ∈ Finset.range (a + j), ∑ y, ∑ y', β i ω y y' *
          (drawAt ω i y * drawAt ω i y' - if y = y' then 1 else 0)) ω) ^ 2) :=
      (Set.finite_range _).bddAbove
    have h1 := le_ciSup hbα ⟨k - a, hj⟩
    have h2 := le_ciSup hbβ ⟨k - a, hj⟩
    rw [Set.indicator_of_mem hω, hk] at h1 h2
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    nlinarith
  have hsub : E ∩ {ω : GridSpace (Site l) n Ωs | ∃ k₁ k₂ : ℕ, a ≤ k₁ ∧ k₁ ≤ k₂ ∧
      k₂ ≤ min (a + τ ω) n ∧
      r ≤ ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
          (H i ω *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) - (H i ω).trace)‖} ⊆
      {ω | r ^ 2 / 4 ≤ Mα ω + Mβ ω} := by
    rintro ω ⟨hω, k₁, k₂, h1, h2, h3, h4⟩
    have hk₂ : k₂ ≤ a + τ ω := h3.trans (min_le_left _ _)
    have hk₂n : k₂ ≤ n := h3.trans (min_le_right _ _)
    have hwin : ∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) * Q i ω =
        Sc k₂ ω - Sc k₁ ω := by
      rw [hSc, ← Finset.sum_Ico_eq_sub _ h2]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_Ico.1 hi
      have : a ≤ i ∧ i < a + τ ω := ⟨h1.trans hi'.1, lt_of_lt_of_le hi'.2 hk₂⟩
      simp only [hcc, this, and_self, ite_true]
    have h5 : r ≤ ‖Sc k₂ ω‖ + ‖Sc k₁ ω‖ := by
      refine h4.trans ?_
      rw [show (∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
            (H i ω *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) - (H i ω).trace)) =
          Sc k₂ ω - Sc k₁ ω from hwin]
      exact norm_sub_le _ _
    change r ^ 2 / 4 ≤ Mα ω + Mβ ω
    rcases le_total (r / 2) ‖Sc k₂ ω‖ with h6 | h6
    · have := hptw ω hω k₂ (h1.trans h2) hk₂n
      nlinarith
    · have h7 : r / 2 ≤ ‖Sc k₁ ω‖ := by linarith
      have := hptw ω hω k₁ h1 (h2.trans hk₂n)
      nlinarith
  -- Markov's inequality at level `r²/4`
  have hM0 : ∀ ω, 0 ≤ Mα ω + Mβ ω := fun ω => by
    have h1 : 0 ≤ Mα ω := Real.iSup_nonneg fun _ => sq_nonneg _
    have h2 : 0 ≤ Mβ ω := Real.iSup_nonneg fun _ => sq_nonneg _
    linarith
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hM0) (hIα.add hIβ) (r ^ 2 / 4)
  rw [integral_add hIα hIβ] at hmark
  have hreal : (gridMeasure P).real (E ∩ {ω : GridSpace (Site l) n Ωs | ∃ k₁ k₂ : ℕ,
      a ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ min (a + τ ω) n ∧
      r ≤ ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
          (H i ω *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) - (H i ω).trace)‖}) ≤
      8 * σ₂ ^ 2 / r ^ 2 * (gridMeasure P).real E := by
    have hr2 : 0 < r ^ 2 / 4 := by positivity
    have h1 := measureReal_mono (μ := gridMeasure P) hsub
    have h2 : r ^ 2 / 4 * (gridMeasure P).real {ω | r ^ 2 / 4 ≤ Mα ω + Mβ ω} ≤
        4 * (σ₂ ^ 2 / 2 * (gridMeasure P).real E) := by
      refine hmark.trans ?_
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  rw [← ofReal_measureReal, ← ofReal_measureReal (s := E), ← ENNReal.ofReal_mul
    (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The draw test `‖wᵢ‖_∞ ≤ vᵢ^{−1/12}` at the nodes `a ≤ i < b`, conditionally on the
past at `a`, at a rate summed against the nodes. -/
theorem condDraw_test (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (a b : ℕ) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast a)
      {ω | ∃ i, a ≤ i ∧ i < b ∧ i < n ∧ ∃ y,
        g.stepVarN γ i ^ (-(1 / 12 : ℝ)) < |drawAt ω i y|}
      (2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico a (min b n),
        Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2)) := by
  classical
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  intro E hE
  set t : ℕ → ℝ := fun i => g.stepVarN γ i ^ (-(1 / 12 : ℝ)) with ht
  set T : ℕ → Site l → Set (GridSpace (Site l) n Ωs) := fun i y => {ω | t i < |drawAt ω i y|}
    with hT
  have hsub : E ∩ {ω : GridSpace (Site l) n Ωs | ∃ i, a ≤ i ∧ i < b ∧ i < n ∧ ∃ y,
      g.stepVarN γ i ^ (-(1 / 12 : ℝ)) < |drawAt ω i y|} ⊆
      ⋃ i ∈ Finset.Ico a (min b n), ⋃ y, E ∩ T i y := by
    rintro ω ⟨hωE, i, hai, hib, hin, y, hy⟩
    refine Set.mem_iUnion₂.2 ⟨i, Finset.mem_Ico.2 ⟨hai, lt_min hib hin⟩, ?_⟩
    exact Set.mem_iUnion.2 ⟨y, hωE, hy⟩
  have hone : ∀ i ∈ Finset.Ico a (min b n), ∀ y, gridMeasure P (E ∩ T i y) ≤
      ENNReal.ofReal (2 * Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2)) *
        gridMeasure P E := by
    intro i hi y
    have hai : a ≤ i := (Finset.mem_Ico.1 hi).1
    have hin : i < n := (Finset.mem_Ico.1 hi).2.trans_le (min_le_right _ _)
    have hEi : MeasurableSet[gridPast i] E := gridPast_mono hai _ hE
    have hTi : MeasurableSet[gridFuture i] (T i y) := by
      have hfut : MeasurableSpace.comap (fun ω : GridSpace (Site l) n Ωs => ω.2.1 ⟨i, hin⟩)
          inferInstance ≤ gridFuture i :=
        le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le (⟨i, hin⟩ : Fin n) le_rfl le_rfl))
      refine hfut _ ⟨{w : Site l → ℝ | t i < |w y|}, ?_, ?_⟩
      · exact measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (measurable_pi_apply y))
      · ext ω
        simp [hT, drawAt, hin]
    have hind := (Indep_iff _ _ _).1 (gridFuture_indep P i) E (T i y) hEi hTi
    have hmp : MeasurePreserving (fun ω : GridSpace (Site l) n Ωs => ω.2.1 ⟨i, hin⟩ y)
        (gridMeasure P) (gaussianReal 0 1) :=
      (measurePreserving_eval (fun _ : Site l => gaussianReal 0 1) y).comp
        ((measurePreserving_eval (fun _ : Fin n => stdGauss (Site l)) ⟨i, hin⟩).comp
          (measurePreserving_fst.comp measurePreserving_snd))
    have hlaw : gridMeasure P (T i y) = gaussianReal 0 1 {x | t i < |x|} := by
      have h := hmp.measure_preimage (s := {x : ℝ | t i < |x|})
        (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet
      rw [← h]
      congr 1
      ext ω
      simp [hT, drawAt, hin]
    have ht0 : 0 ≤ t i := Real.rpow_nonneg (stepTests_stepVarN_nonneg g hγ i) _
    have htsq : t i ^ 2 = g.stepVarN γ i ^ (-(1 / 6 : ℝ)) := by
      rw [ht]
      simp only
      rw [← Real.rpow_natCast, ← Real.rpow_mul (stepTests_stepVarN_nonneg g hγ i)]
      norm_num
    rw [hind, hlaw, mul_comm (gridMeasure P E)]
    gcongr
    refine (stepTests_gauss_tail ht0).trans (le_of_eq ?_)
    rw [htsq]
  calc gridMeasure P (E ∩ _) ≤ gridMeasure P (⋃ i ∈ Finset.Ico a (min b n), ⋃ y, E ∩ T i y) :=
        measure_mono hsub
    _ ≤ ∑ i ∈ Finset.Ico a (min b n), gridMeasure P (⋃ y, E ∩ T i y) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.Ico a (min b n), ∑ y, gridMeasure P (E ∩ T i y) :=
        Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le _ _
    _ ≤ ∑ i ∈ Finset.Ico a (min b n), ∑ _y : Site l,
        ENNReal.ofReal (2 * Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2)) *
          gridMeasure P E :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun y _ => hone i hi y
    _ = ENNReal.ofReal (2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico a (min b n),
        Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2)) * gridMeasure P E := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        congr 1
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end Tests

/-! ### The base continuation branch -/

/-- A `C³` branch of positive roots of (4.2) for `H₀ + diag Z` on an open set of states. -/
def IsBranch' (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
    (U : Set ((Site l → ℝ) × ℝ)) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 3 ν U ∧ ∀ p ∈ U, IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (ν p)

/-- The frozen data of a branch for the base `H₀` (unscaled, as `branchData`). -/
def branchData' (H0 : Matrix (Site l) (Site l) ℂ) (N E γ : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) : RespData l :=
  ⟨N, remVar γ p.2, (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (ν p))⁻¹, ν p⟩

/-! ## Target 2: the stage tests and the pathwise lemmas -/

section StageTests

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The state of stage `j` at node `i` as a function of the potential `Z`: the base step of
`H₀^{(j+1)}` at `(Z, s_i)` from the realized root at node `i`. -/
def stageLocal (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j i : ℕ) (Z : Site l → ℝ) : RespData l :=
  baseData (stageBase m.im c ω (j + 1)) E (1 / 𝔪) m.im (Z, gridTime g i)
    ((baseStep (stageBase m.im c ω (j + 1)) E (1 / 𝔪) ρ (Z, gridTime g i)
      ((stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0)).getD 0)

/-- An observable `X(d_i, d)` of stage `j` at node `i` (frozen data `d_i` of the realized node,
local data `d` at the potential `Z`). -/
def stageObsFn (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ) (i : ℕ)
    (Z : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  X (stageData E 𝔪 𝔟 ρ m g c k ω i) (stageLocal E 𝔪 𝔟 ρ m g c k ω j i Z)

/-- The stop of stage `j`: the first `r < k_{j+1} − k_j` with `¬ OK (k_j + r)`, else
`k_{j+1} − k_j`. -/
def stageStop (OK : ℕ → Prop) (k : ℕ → ℕ) (j : ℕ) : ℕ := by
  classical
  exact if h : ∃ r, r < k (j + 1) - k j ∧ ¬ OK (k j + r) then Nat.find h else k (j + 1) - k j

/-- The Hessian `(∂²_{Z_y Z_y'} F_ab)` of an entry of a matrix function of the potential. -/
def stageHess (F : (Site l → ℝ) → Matrix (Site l) (Site l) ℂ) (Z : Site l → ℝ) (a b : Site l) :
    Matrix (Site l) (Site l) ℂ :=
  of fun y y' => iteratedFDeriv ℝ 2 (fun Z' => F Z' a b) Z ![Pi.single y 1, Pi.single y' 1]

/-- The node condition of the stop: the root exists and the scalar part of (14.2) holds. -/
def stageOrd (E 𝔪 𝔟 ρ CP Bs C ϑ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : Prop :=
  let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  (stageRoot E 𝔪 𝔟 ρ m g c k ω i).isSome ∧
    OrdScalar (stageData E 𝔪 𝔟 ρ m g c k ω i) d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟
      (Real.log 𝔪) (capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i)) CP C
      (C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ))

/-- The generic test of stage `j` up to its stop: the draw bound at every node, the primitives of
the observables `obs` at tolerance `tol` and the chaos sums of the observables `obsχ` at
tolerance `tolχ`, on every window. -/
def StageTestOK (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop)
    (obs obsχ : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)) (tol tolχ : ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Prop :=
  let γ := 1 / 𝔪
  let b := k j + stageStop (OK ω) k j
  let F := stageObsFn E 𝔪 𝔟 ρ m g c k ω j
  let w : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ)
  (∀ i, k j ≤ i → i < b → i < n → ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) ∧
  (∀ X ∈ obs, ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ b →
    opNorm (gridPrimitive g γ (F X) ω k₁ k₂) ≤ tol) ∧
  ∀ X ∈ obsχ, ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ b → ∀ a a' : Site l,
    ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
      (w i ⬝ᵥ (stageHess (F X i) (gridX g γ i ω) a a' *ᵥ w i) -
        (stageHess (F X i) (gridX g γ i ω) a a').trace)‖ ≤ tolχ

/-- `𝒦 = 𝓛⁻¹` on the complement of constants, as an observable. -/
def kObs : RespData l → RespData l → Matrix (Site l) (Site l) ℂ :=
  fun _ d => (offConstInv d.Lap).map fun r => (r : ℂ)

/-- The normalized inverse test (13.14) of stage `j`: the primitive of `𝒦` on windows inside
`[r − 1, r]`, `r` the next integer time or the stage end, within `±tol·U_r` in form order. -/
def InvTestOK (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop) (L₀ tol : ℝ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : Prop :=
  let γ := 1 / 𝔪
  let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  let c₀ := d₀.β / d₀.m
  let b := k j + stageStop (OK ω) k j
  let F := stageObsFn E 𝔪 𝔟 ρ m g c k ω j kObs
  ∀ e : ℕ, 1 ≤ e → e ≤ ⌈2 * L₀⌉₊ →
    let r := min (gridTime g (k j) + e) (gridTime g (k (j + 1)))
    ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ b →
      (∀ i ∈ Finset.Ico k₁ k₂, r - 1 ≤ gridTime g i ∧ gridTime g i ≤ r) →
      LoewnerLe ((gridPrimitive g γ F ω k₁ k₂).map Complex.re) (tol • refU d₀.Lap c₀ r) ∧
      LoewnerLe (-(tol • refU d₀.Lap c₀ r)) ((gridPrimitive g γ F ω k₁ k₂).map Complex.re)

/-- The observables of the scalar primitives: the field `ν/y_i`, `Q` and `𝒫^♮`. -/
def scObs : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ) :=
  [fun d₀ d => diagonal fun a => d.ν a / ((d₀.y a : ℝ) : ℂ), fun _ d => analyticQ d.G d.β,
    fun _ d => pNat d]

/-- The observables of the smoothing primitives: `Q` and `𝒫^♮`. -/
def smObs : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ) :=
  [fun _ d => analyticQ d.G d.β, fun _ d => pNat d]

/-- The observables of the row primitives: `diag(𝒬^j1)` for `j ≤ j_* + 1` and
`diag(‖Y_x‖⁴_{4,c})`. -/
def rowObs (jstar : ℕ) : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ) :=
  (List.range (jstar + 2)).map (fun j => fun _ d => diagonal (d.Qd ^ j *ᵥ fun _ => 1)) ++
    [fun _ d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ)]

/-- The scalar tests `𝒯^sc` of stage `j`. -/
def scTests (E 𝔪 𝔟 aρ CP Bs C ϑ L₀ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (j : ℕ) : Set (GridSpace (Site l) n Ωs) :=
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let OK := stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k
  {ω | StageTestOK E 𝔪 𝔟 ρ m g c k OK scObs (scObs ++ [kObs]) (𝔟 ^ (-(dExp / 100)))
      (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j ∧
    InvTestOK E 𝔪 𝔟 ρ m g c k OK L₀ (𝔟 ^ (-(dExp / 100))) ω j}

/-- The smoothing tests `𝒯^sm` of stage `j`. -/
def smTests (E 𝔪 𝔟 aρ CP Bs C ϑ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (j : ℕ) : Set (GridSpace (Site l) n Ωs) :=
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  {ω | StageTestOK E 𝔪 𝔟 ρ m g c k (stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k) smObs smObs
      (𝔟 ^ (-(dExp / 100))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}

end StageTests

/-- The mesh condition is monotone in `A_g` (`l² ≥ 1`). -/
theorem stageStep_mesh_mono {n : ℕ} (g : GridNodes n) {A A' : ℝ} (h : A ≤ A')
    (hg : g.MeshCond ((l : ℝ) ^ 2) A') : g.MeshCond ((l : ℝ) ^ 2) A := by
  have hl : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    nlinarith
  exact le_trans hg (Real.rpow_le_rpow_of_exponent_le hl (by linarith))

end Anderson2D.Stage
