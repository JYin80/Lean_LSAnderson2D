module

public import AndersonEdge.Mesh.Gauge
public import AndersonEdge.Packet.Space

/-!
# Crude form bounds of the noise

The bounds (60.1) [disp:well:1] and (60.2) [disp:well:2] on a square of `m × m` sites of a periodic
square, with a free failure exponent `p`. In the unit `h⁻¹` the side of the square is `r = h m`, and
`log (r/h) = log m`. The case `m = N` is the periodic square itself.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Well

open Packet Anderson2D.Fourier

/-! ### The sum of the symbols -/

/-- The symbol `ρ` is nonnegative. -/
private lemma crude_symbol_nonneg {N : ℕ} (k : Site N) : 0 ≤ gridSymbol k := by
  unfold gridSymbol
  positivity

/-- The larger absolute value of the two coordinates of a frequency. -/
def crude_shell {N : ℕ} (k : Site N) : ℕ := max k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs

/-- `j² ≤ |k|²` on the shell `j`. -/
private lemma crude_shell_sq {N : ℕ} (k : Site N) : (crude_shell k : ℝ) ^ 2 ≤ freqSq k := by
  have h : ∀ z : ℤ, (z.natAbs : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  unfold freqSq crude_shell
  rw [← h, ← h]
  rcases max_choice k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs with e | e <;> rw [e]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

/-- At most `8 j` frequencies lie on the shell `j ≥ 1`, and one on the shell `0`. -/
private lemma crude_shell_card {N : ℕ} [NeZero N] (j : ℕ) :
    (Finset.univ.filter fun k : Site N => crude_shell k = j).card ≤ if j = 0 then 1 else 8 * j := by
  have hinj : Function.Injective fun k : Site N => (k.1.valMinAbs, k.2.valMinAbs) := by
    intro a b h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (ZMod.injective_valMinAbs h.1) (ZMod.injective_valMinAbs h.2)
  have hc : ∀ i : ℕ, (Finset.Icc (-(i : ℤ)) i).card = 2 * i + 1 := fun i => by
    rw [Int.card_Icc]; omega
  rcases j with _ | i
  · refine (Finset.card_le_card_of_injOn (t := {((0 : ℤ), (0 : ℤ))}) _ (fun k hk => ?_)
      hinj.injOn).trans (by simp)
    have h := (Finset.mem_filter.mp hk).2
    unfold crude_shell at h
    simp only [Finset.coe_singleton, Set.mem_singleton_iff, Prod.mk.injEq]
    omega
  · set A := Finset.Icc (-((i + 1 : ℕ) : ℤ)) (i + 1 : ℕ) with hA
    set B := Finset.Icc (-(i : ℤ)) i with hB
    have hsub : B ×ˢ B ⊆ A ×ˢ A := by
      refine Finset.product_subset_product ?_ ?_ <;>
        exact Finset.Icc_subset_Icc (by omega) (by omega)
    refine (Finset.card_le_card_of_injOn (t := (A ×ˢ A) \ (B ×ˢ B)) _ (fun k hk => ?_)
      hinj.injOn).trans ?_
    · have h := (Finset.mem_filter.mp hk).2
      unfold crude_shell at h
      simp only [Finset.coe_sdiff, Finset.coe_product, hA, hB, Finset.coe_Icc, Set.mem_sdiff,
        Set.mem_prod, Set.mem_Icc]
      omega
    · rw [Finset.card_sdiff_of_subset hsub, Finset.card_product, Finset.card_product, hA, hB,
        hc, hc, ite_eq_right (by omega)]
      have e : (2 * (i + 1) + 1) * (2 * (i + 1) + 1) =
        (2 * i + 1) * (2 * i + 1) + 8 * (i + 1) := by ring
      omega

/-- The sum over the shells is a logarithm, and its denominators are not zero. -/
private lemma crude_series {s : ℝ} (hs : 0 < s) (J : ℕ) :
    (∀ j : ℕ, s ^ 2 + 16 * ((j : ℝ) + 1) ^ 2 ≠ 0) ∧
    ∑ j ∈ Finset.range J, 8 * ((j : ℝ) + 1) * (s ^ 2 + 16 * ((j : ℝ) + 1) ^ 2)⁻¹ ≤
      (Real.log (s ^ 2 + 16 * (J : ℝ) ^ 2) - Real.log (s ^ 2)) / 2 := by
  refine ⟨fun j => by positivity, ?_⟩
  induction J with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hb : 0 < s ^ 2 + 16 * (j : ℝ) ^ 2 := by positivity
    have hb' : 0 < s ^ 2 + 16 * ((j : ℝ) + 1) ^ 2 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hb hb')
    rw [Real.log_div hb.ne' hb'.ne'] at h
    have h2 : 8 * ((j : ℝ) + 1) * (s ^ 2 + 16 * ((j : ℝ) + 1) ^ 2)⁻¹ ≤
        (1 - (s ^ 2 + 16 * (j : ℝ) ^ 2) / (s ^ 2 + 16 * ((j : ℝ) + 1) ^ 2)) / 2 := by
      rw [one_sub_div hb'.ne', div_div, ← div_eq_mul_inv, div_le_div_iff₀ hb' (by positivity)]
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have : 0 ≤ (j : ℝ) * (s ^ 2 + 16 * ((j : ℝ) + 1) ^ 2) := by positivity
      nlinarith
    push_cast
    linarith

/-- `Σ_k (s² + ρ(k))⁻¹ = O(1 + log m)` at `s = N / m`, the variances of `Y` and `∇ Y` of §60.1
[ss:well:1]; the denominators are not zero. -/
private lemma crude_symbol_sum {N : ℕ} [NeZero N] {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    (∀ k : Site N, ((N : ℝ) / m) ^ 2 + gridSymbol k ≠ 0) ∧
    ∑ k : Site N, (((N : ℝ) / m) ^ 2 + gridSymbol k)⁻¹ ≤ 5 / 2 * (1 + Real.log m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (hm.trans hmN)
  have hs1 : 1 ≤ (N : ℝ) / m := by
    rw [le_div_iff₀ hm0, one_mul]; exact_mod_cast hmN
  set s := (N : ℝ) / m with hs
  have hs0 : 0 < s := by linarith
  refine ⟨fun k => (add_pos_of_pos_of_nonneg (by positivity) (crude_symbol_nonneg k)).ne', ?_⟩
  set g : ℕ → ℝ := fun j => (s ^ 2 + 16 * (j : ℝ) ^ 2)⁻¹ with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => by simp only [hg]; positivity
  have h1 : ∀ k : Site N, (s ^ 2 + gridSymbol k)⁻¹ ≤ g (crude_shell k) := by
    intro k
    refine inv_anti₀ (by positivity) ?_
    have := (gridSymbol_bounds k).1
    have := crude_shell_sq k
    linarith
  have hT : ∀ k ∈ (Finset.univ : Finset (Site N)), crude_shell k ∈ Finset.range (N + 1) := by
    intro k _
    refine Finset.mem_range.2 (Nat.lt_succ_of_le (max_le ?_ ?_)) <;>
      exact (ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _)
  have h2 : ∑ k : Site N, g (crude_shell k) ≤
      ∑ j ∈ Finset.range (N + 1), ((if j = 0 then 1 else 8 * j : ℕ) : ℝ) * g j := by
    rw [← Finset.sum_fiberwise_of_maps_to' hT g]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast crude_shell_card j) (hg0 j)
  have h3 : ∑ j ∈ Finset.range (N + 1), ((if j = 0 then 1 else 8 * j : ℕ) : ℝ) * g j =
      (∑ j ∈ Finset.range N, 8 * ((j : ℝ) + 1) * (s ^ 2 + 16 * ((j : ℝ) + 1) ^ 2)⁻¹) +
        (s ^ 2)⁻¹ := by
    rw [Finset.sum_range_succ']
    simp [hg]
  have h4 := (crude_series hs0 N).2
  have h5 : Real.log (s ^ 2 + 16 * (N : ℝ) ^ 2) - Real.log (s ^ 2) ≤ 3 + 2 * Real.log m := by
    have e : (s ^ 2 + 16 * (N : ℝ) ^ 2) / s ^ 2 = 1 + 16 * (m : ℝ) ^ 2 := by
      rw [hs]; field_simp
    rw [← Real.log_div (by positivity) (by positivity), e,
      Real.log_le_iff_le_exp (by positivity), Real.exp_add, two_mul, Real.exp_add,
      Real.exp_log hm0]
    have h17 : (17 : ℝ) ≤ Real.exp 3 := by
      have h := Real.exp_one_gt_d9
      have e3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [e3]
      have := pow_le_pow_left₀ (by norm_num) (show (2.7 : ℝ) ≤ Real.exp 1 by linarith) 3
      norm_num at this ⊢
      linarith
    have := mul_le_mul_of_nonneg_right h17 (mul_self_nonneg (m : ℝ))
    nlinarith
  have h6 : (s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have h7 : 0 ≤ Real.log m := Real.log_nonneg hm1
  have h8 := (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 k).trans h2
  rw [h3] at h8
  linarith

/-! ### Linear forms in the noise -/

/-- A field with multiplier `a` is a linear form in the noise with square sum at most `Σ |a_k|²`. -/
private lemma crude_linear {N : ℕ} [NeZero N] (a : Site N → ℂ) (x : Site N) :
    ∃ w : Site N → ℝ, (∀ V, gridMult a V x = ∑ y, w y * V y) ∧
      ∑ y, w y ^ 2 ≤ ∑ k, ‖a k‖ ^ 2 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set b : Site N → ℂ := fun k => a k * phase N k x with hb
  have hcomm : ∀ k y : Site N, phase N k y = phase N y k := fun k y => by
    simp only [phase, mul_comm]
  refine ⟨fun y => (N * gridHat b y).re, fun V => ?_, ?_⟩
  · have h : ∑ k, a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k * phase N k x =
        ∑ y, N * gridHat b y * (V y : ℂ) := by
      simp only [gridHat, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hb, hcomm k y]
      push_cast
      ring
    rw [gridMult, h, Complex.re_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [Complex.re_mul_ofReal]
  · have h1 : ∀ y, (N * gridHat b y).re ^ 2 ≤ (N : ℝ) ^ 2 * ‖gridHat b y‖ ^ 2 := by
      intro y
      rw [← mul_pow, ← Complex.norm_natCast (n := N), ← norm_mul, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    refine (Finset.sum_le_sum fun y _ => h1 y).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, gridHat_parseval, gridMass, mul_inv_cancel_left₀ (pow_ne_zero 2 hN')]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : ‖phase N k x‖ = 1 := by
      simp only [phase, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
    rw [hb, norm_mul, h2, mul_one]

/-- The upper tail of a linear form of independent standard Gaussians. -/
private lemma crude_tail_one {ι : Type*} [Fintype ι] (b : ι → ℝ) {t v : ℝ} (ht : 0 ≤ t)
    (hv : 0 < v) (hb : ∑ z, b z ^ 2 ≤ v) :
    stdGauss ι {X | t ≤ ∑ z, b z * X z} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * v)))) := by
  have hP : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  set s := t / v with hs
  have hs0 : 0 ≤ s := div_nonneg ht hv.le
  have hexp : ∀ X : ι → ℝ, Real.exp (s * ∑ z, b z * X z) = ∏ z, Real.exp (s * b z * X z) := by
    intro X
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun z _ => by rw [mul_assoc]
  have hint : Integrable (fun X => Real.exp (s * ∑ z, b z * X z)) (stdGauss ι) := by
    simp only [hexp]
    unfold stdGauss
    exact Integrable.fintype_prod (f := fun z x => Real.exp (s * b z * x))
      fun z => ProbabilityTheory.integrable_exp_mul_gaussianReal _
  have h1 : ∀ c : ℝ, ∫ x, Real.exp (c * x) ∂ProbabilityTheory.gaussianReal 0 1 =
      Real.exp (c ^ 2 / 2) := by
    intro c
    have h := ProbabilityTheory.mgf_gaussianReal
      (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.gaussianReal 0 1)) c
    simpa only [ProbabilityTheory.mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] using h
  have hmgf : ProbabilityTheory.mgf (fun X : ι → ℝ => ∑ z, b z * X z) (stdGauss ι) s =
      Real.exp (s ^ 2 * (∑ z, b z ^ 2) / 2) := by
    simp only [ProbabilityTheory.mgf, hexp]
    unfold stdGauss
    rw [integral_fintype_prod_eq_prod (fun z x => Real.exp (s * b z * x))]
    simp only [h1]
    rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_div]
    exact congrArg _ (Finset.sum_congr rfl fun z _ => by ring)
  have h := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := stdGauss ι)
    (X := fun X => ∑ z, b z * X z) t hs0 hint
  rw [hmgf, ← Real.exp_add] at h
  have hle : -s * t + s ^ 2 * (∑ z, b z ^ 2) / 2 ≤ -(t ^ 2 / (2 * v)) := by
    have h2 := mul_le_mul_of_nonneg_left hb (sq_nonneg s)
    have h3 : -s * t + s ^ 2 * v / 2 = -(t ^ 2 / (2 * v)) := by
      rw [hs]; field_simp; ring
    linarith
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2
    (h.trans (Real.exp_le_exp.2 hle))

/-- The two-sided tail of a field with multiplier `a`. -/
private lemma crude_tail {N : ℕ} [NeZero N] (a : Site N → ℂ) (x : Site N) {t v : ℝ} (ht : 0 ≤ t)
    (hv : 0 < v) (ha : ∑ k, ‖a k‖ ^ 2 ≤ v) :
    stdGauss (Site N) {V | ¬ |gridMult a V x| ≤ t} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * v)))) := by
  obtain ⟨w, h1, h2⟩ := crude_linear a x
  have h3 := crude_tail_one w ht hv (h2.trans ha)
  have h4 := crude_tail_one (fun y => -w y) ht hv (by simpa only [neg_sq] using h2.trans ha)
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine (measure_mono fun V hV => ?_).trans ((measure_union_le _ _).trans (add_le_add h3 h4))
  rw [Set.mem_ofPred_eq, not_le, h1, lt_abs] at hV
  rcases hV with h | h
  · exact Or.inl h.le
  · refine Or.inr ?_
    rw [Set.mem_ofPred_eq]
    simpa only [neg_mul, Finset.sum_neg_distrib] using h.le

/-! ### The field `Y` and its gradient -/

/-- One step costs at most the symbol: `|N (e_k(e) - 1)|² ≤ ρ(k)`. -/
private lemma crude_step_le {N : ℕ} [NeZero N] (k : Site N) {e : Site N}
    (he : e = (1, 0) ∨ e = (0, 1)) : ((N : ℝ) * ‖phase N k e - 1‖) ^ 2 ≤ gridSymbol k := by
  have hj : ∀ j : ZMod N, ‖(ZMod.stdAddChar j : ℂ) - 1‖ ^ 2 =
      4 * Real.sin (Real.pi * j.val / N) ^ 2 := by
    intro j
    have h : (ZMod.stdAddChar j : ℂ) =
        Complex.exp (Complex.I * ((2 * Real.pi * j.val / N : ℝ) : ℂ)) := by
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
      refine congrArg Complex.exp ?_
      push_cast
      ring
    have harg : 2 * Real.pi * j.val / N / 2 = Real.pi * j.val / N := by ring
    rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, harg, Real.norm_eq_abs, sq_abs]
    ring
  rw [mul_pow, gridSymbol]
  have p1 : 0 ≤ 4 * (N : ℝ) ^ 2 * Real.sin (Real.pi * k.1.val / N) ^ 2 := by positivity
  have p2 : 0 ≤ 4 * (N : ℝ) ^ 2 * Real.sin (Real.pi * k.2.val / N) ^ 2 := by positivity
  rcases he with rfl | rfl
  · have h : phase N k (1, 0) = ZMod.stdAddChar k.1 := by simp [phase]
    rw [h, hj]
    linarith
  · have h : phase N k (0, 1) = ZMod.stdAddChar k.2 := by simp [phase]
    rw [h, hj]
    linarith

/-- The bound `T` for `Y` on the square and for `m ∇ Y` on the bonds that meet the square, §60.1
[ss:well:1]. -/
def crude_good {N : ℕ} (a : Site N) (m : ℕ) (T : ℝ) (Y : Site N → ℝ) : Prop :=
  ∀ x ∈ latBox a m m, |Y x| ≤ T ∧ ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) →
    |m * (Y (x + e) - Y x)| ≤ T ∧ |m * (Y x - Y (x - e))| ≤ T

/-- The union bound for `Y` and `∇ Y`, §60.1 [ss:well:1]. -/
private lemma crude_field_prob {N : ℕ} [NeZero N] (a : Site N) {m : ℕ} {p : ℝ} (hm : 1 ≤ m)
    (hmN : m ≤ N) (hp : 1 ≤ p) :
    stdGauss (Site N) {V | ¬ crude_good a m (4 * (1 + Real.log m + p))
      (massField ((N : ℝ) / m) V)} ≤ ENNReal.ofReal (Real.exp (-p)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (hm.trans hmN)
  have hl : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hsum := (crude_symbol_sum (N := N) hm hmN).2
  set s := (N : ℝ) / m with hs
  have hs0 : 0 < s := div_pos hN0 hm0
  have hsN : s⁻¹ * N = m := by rw [hs]; field_simp
  set L := 1 + Real.log m with hL
  have hL1 : 1 ≤ L := by linarith
  set T := 4 * (L + p) with hT
  have hT0 : 0 ≤ T := by linarith
  set q := ENNReal.ofReal (2 * Real.exp (-(T ^ 2 / (2 * (5 / 2 * L))))) with hq
  have hpos : ∀ k : Site N, 0 < s ^ 2 + gridSymbol k := fun k => by
    have := crude_symbol_nonneg k
    positivity
  have hY : ∀ x, stdGauss (Site N) {V | ¬ |massField s V x| ≤ T} ≤ q := by
    intro x
    refine crude_tail _ x hT0 (by linarith) (le_trans (Finset.sum_le_sum fun k _ => ?_) hsum)
    have h := hpos k
    rw [Complex.norm_of_nonneg (by positivity), div_pow, ← one_div, div_le_div_iff₀
      (by positivity) h]
    nlinarith [crude_symbol_nonneg k]
  have hD : ∀ (e : Site N), e = (1, 0) ∨ e = (0, 1) → ∀ x,
      stdGauss (Site N) {V | ¬ |m * (massField s V (x + e) - massField s V x)| ≤ T} ≤ q := by
    intro e he x
    have h1 := (massField_gradient hs0 (e := e) (by tauto)).2
    have h2 : ∀ V, m * (massField s V (x + e) - massField s V x) =
        gridMult (gradSymbol s e) V x := fun V => by rw [← h1, ← mul_assoc, hsN]
    simp only [h2]
    refine crude_tail _ x hT0 (by linarith) (le_trans (Finset.sum_le_sum fun k _ => ?_) hsum)
    have h := hpos k
    have h3 := crude_step_le k he
    rw [gradSymbol, norm_mul, norm_mul, Complex.norm_natCast, norm_inv,
      Complex.norm_of_nonneg h.le, mul_pow, inv_pow, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (by positivity) h]
    nlinarith [sq_nonneg s]
  have hone : ∀ x, stdGauss (Site N) {V | ¬ (|massField s V x| ≤ T ∧
      ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) →
        |m * (massField s V (x + e) - massField s V x)| ≤ T ∧
        |m * (massField s V x - massField s V (x - e))| ≤ T)} ≤ 5 * q := by
    intro x
    have h1 := hD (1, 0) (Or.inl rfl)
    have h2 := hD (0, 1) (Or.inr rfl)
    have h1' := h1 (x - (1, 0))
    have h2' := h2 (x - (0, 1))
    rw [sub_add_cancel] at h1' h2'
    have e5 : (5 : ENNReal) * q = q + (q + q + (q + q)) := by ring
    rw [e5]
    refine (measure_mono fun V hV => ?_).trans ((measure_union_le _ _).trans (add_le_add (hY x)
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (h1 x) h1'))
        ((measure_union_le _ _).trans (add_le_add (h2 x) h2'))))))
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hV ⊢
    by_contra hc
    push Not at hc
    refine hV ⟨hc.1, fun e he => ?_⟩
    rcases he with rfl | rfl
    · exact hc.2.1
    · exact hc.2.2
  have hcard : (latBox a m m).card ≤ m * m :=
    Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range])
  have hfin : (m : ℝ) * m * (5 * (2 * Real.exp (-(T ^ 2 / (2 * (5 / 2 * L)))))) ≤
      Real.exp (-p) := by
    have h1 : 16 / 5 * (L + 2 * p) ≤ T ^ 2 / (2 * (5 / 2 * L)) := by
      rw [le_div_iff₀ (by linarith), hT]
      nlinarith [sq_nonneg p]
    have h2 : (10 : ℝ) ≤ Real.exp 5 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num)
      linarith
    have h3 : (m : ℝ) * m = Real.exp (2 * Real.log m) := by
      rw [two_mul, Real.exp_add, Real.exp_log hm0]
    calc (m : ℝ) * m * (5 * (2 * Real.exp (-(T ^ 2 / (2 * (5 / 2 * L))))))
        = Real.exp (2 * Real.log m) * (10 * Real.exp (-(T ^ 2 / (2 * (5 / 2 * L))))) := by
          rw [h3]; ring
      _ ≤ Real.exp (2 * Real.log m) * (Real.exp 5 *
            Real.exp (-(T ^ 2 / (2 * (5 / 2 * L))))) := by gcongr
      _ = Real.exp (2 * Real.log m + (5 + -(T ^ 2 / (2 * (5 / 2 * L))))) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-p) := Real.exp_le_exp.2 (by linarith)
  have hsub : {V | ¬ crude_good a m T (massField s V)} ⊆ ⋃ x ∈ latBox a m m,
      {V | ¬ (|massField s V x| ≤ T ∧ ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) →
        |m * (massField s V (x + e) - massField s V x)| ≤ T ∧
        |m * (massField s V x - massField s V (x - e))| ≤ T)} := by
    intro V hV
    simp only [Set.mem_ofPred_eq, crude_good] at hV
    push Not at hV
    obtain ⟨x, hx, h⟩ := hV
    refine Set.mem_iUnion₂.2 ⟨x, hx, fun hc => ?_⟩
    obtain ⟨e, he, h'⟩ := h hc.1
    exact absurd (hc.2 e he).2 (not_le.2 (h' (hc.2 e he).1))
  calc stdGauss (Site N) {V | ¬ crude_good a m T (massField s V)}
      ≤ ∑ x ∈ latBox a m m, 5 * q := (measure_mono hsub).trans
        ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun x _ => hone x))
    _ ≤ ((m * m : ℕ) : ENNReal) * (5 * q) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
    _ = ENNReal.ofReal ((m : ℝ) * m * (5 * (2 * Real.exp (-(T ^ 2 / (2 * (5 / 2 * L))))))) := by
        rw [← Nat.cast_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hq]
    _ ≤ ENNReal.ofReal (Real.exp (-p)) := ENNReal.ofReal_le_ofReal hfin

/-! ### Summation by parts -/

/-- `Σ f V g = m⁻¹ Σ f g Y + m Σ ∇(f g) · ∇ Y`, §60.1 [ss:well:1]. -/
private lemma crude_parts {N : ℕ} [NeZero N] {m : ℕ} (hm : 1 ≤ m) (V f g : Site N → ℝ) :
    ∑ x, f x * V x * g x =
      (m : ℝ)⁻¹ * (∑ x, f x * g x * massField ((N : ℝ) / m) V x) +
      m * ∑ x, ((f (x + (1, 0)) * g (x + (1, 0)) - f x * g x) *
          (massField ((N : ℝ) / m) V (x + (1, 0)) - massField ((N : ℝ) / m) V x) +
        (f (x + (0, 1)) * g (x + (0, 1)) - f x * g x) *
          (massField ((N : ℝ) / m) V (x + (0, 1)) - massField ((N : ℝ) / m) V x)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hrel := gridLap_massField (div_pos hN0 hm0) V
  set Y := massField ((N : ℝ) / m) V with hY
  have hV : ∀ x, V x = (m : ℝ)⁻¹ * (latLap (m : ℝ)⁻¹ Y x + Y x) := by
    intro x
    have h := hrel x
    simp only [gridLap, nbrSum, smul_eq_mul] at h
    have h2 : (m : ℝ) ^ 2 * (4 * Y x - (Y (x + (1, 0)) + Y (x - (1, 0)) + Y (x + (0, 1)) +
        Y (x - (0, 1)))) = m * V x - Y x := by
      have hne : ((N : ℝ) / m) ^ 2 ≠ 0 := by positivity
      refine mul_left_cancel₀ hne ?_
      have e1 : ((N : ℝ) / m) ^ 2 * (m : ℝ) ^ 2 = (N : ℝ) ^ 2 := by field_simp
      have e2 : (N : ℝ) * V x / ((N : ℝ) / m) = m * V x := by field_simp
      rw [e2] at h
      rw [← h, ← mul_assoc, e1]
      ring
    rw [latLap, inv_pow, inv_inv, h2]
    field_simp
    ring
  have hP := latPair_latLap (inv_ne_zero hm0.ne') (fun x => f x * g x) Y
  rw [← hP, latPair, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hV x]
  field_simp
  ring

/-- Cauchy–Schwarz for the gradient of a product along one step. -/
private lemma crude_product {N : ℕ} [NeZero N] (f g : Site N → ℝ) (e : Site N) :
    ∑ x, |f (x + e) * g (x + e) - f x * g x| ≤
      Real.sqrt (∑ x, f x ^ 2) * Real.sqrt (∑ x, (g (x + e) - g x) ^ 2) +
        Real.sqrt (∑ x, (f (x + e) - f x) ^ 2) * Real.sqrt (∑ x, g x ^ 2) := by
  have hcs : ∀ u v : Site N → ℝ, ∑ x, |u x| * |v x| ≤
      Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, v x ^ 2) := by
    intro u v
    simpa only [sq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => |u x|) (fun x => |v x|)
  have hshift : ∑ x, f (x + e) ^ 2 = ∑ x, f x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight e) fun x => f x ^ 2
  have h1 := hcs (fun x => f (x + e)) (fun x => g (x + e) - g x)
  have h2 := hcs (fun x => f (x + e) - f x) g
  rw [hshift] at h1
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← abs_mul, ← abs_mul]
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  refine congrArg _ ?_
  ring

/-- The bound of the bilinear form on the event for `Y`, §60.1 [ss:well:1]. -/
private lemma crude_good_bound {N : ℕ} [NeZero N] {a : Site N} {m : ℕ} (hm : 1 ≤ m) {T : ℝ}
    (hT : 0 ≤ T) {V : Site N → ℝ} (hY : crude_good a m T (massField ((N : ℝ) / m) V))
    {f g : Site N → ℝ} (hf : SuppIn (latBox a m m : Set (Site N)) f) :
    |∑ x, f x * V x * g x| ≤ 3 * m * T *
      (Real.sqrt (latMass (m : ℝ)⁻¹ f) * Real.sqrt (latH1 (m : ℝ)⁻¹ g) +
        Real.sqrt (latH1 (m : ℝ)⁻¹ f) * Real.sqrt (latMass (m : ℝ)⁻¹ g)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [crude_parts hm]
  set Y := massField ((N : ℝ) / m) V with hYdef
  have hf0 : ∀ x ∉ latBox a m m, f x = 0 := fun x hx => hf x (by simpa using hx)
  have hmass : ∀ u : Site N → ℝ,
      Real.sqrt (∑ x, u x ^ 2) = m * Real.sqrt (latMass (m : ℝ)⁻¹ u) := by
    intro u
    have e : ∑ x, u x ^ 2 = (m : ℝ) ^ 2 * latMass (m : ℝ)⁻¹ u := by
      rw [latMass]; field_simp
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm0.le]
  have hM0 : ∀ u : Site N → ℝ, 0 ≤ latMass (m : ℝ)⁻¹ u := fun u =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hmain : |∑ x, f x * g x * Y x| ≤ T * (m * Real.sqrt (latMass (m : ℝ)⁻¹ f) *
      (m * Real.sqrt (latMass (m : ℝ)⁻¹ g))) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => |f x|) (fun x => |g x|)
    simp only [sq_abs, hmass] at hcs
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hcs hT))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ latBox a m m
    · rw [abs_mul, abs_mul, mul_comm T]
      exact mul_le_mul_of_nonneg_left (hY x hx).1 (by positivity)
    · simp [hf0 x hx]
  have hstep : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) →
      ∑ x, (g (x + e) - g x) ^ 2 ≤ latGrad g → ∑ x, (f (x + e) - f x) ^ 2 ≤ latGrad f →
      |∑ x, m * ((f (x + e) * g (x + e) - f x * g x) * (Y (x + e) - Y x))| ≤
        T * (m * (Real.sqrt (latMass (m : ℝ)⁻¹ f) * Real.sqrt (latH1 (m : ℝ)⁻¹ g) +
          Real.sqrt (latH1 (m : ℝ)⁻¹ f) * Real.sqrt (latMass (m : ℝ)⁻¹ g))) := by
    intro e he hg1 hf1
    have h1 : ∑ x, |m * ((f (x + e) * g (x + e) - f x * g x) * (Y (x + e) - Y x))| ≤
        T * ∑ x, |f (x + e) * g (x + e) - f x * g x| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hbond : x ∈ latBox a m m ∨ x + e ∈ latBox a m m →
          |m * (Y (x + e) - Y x)| ≤ T := by
        rintro (hx | hx)
        · exact ((hY x hx).2 e he).1
        · have h := ((hY _ hx).2 e he).2
          rwa [add_sub_cancel_right] at h
      by_cases hx : x ∈ latBox a m m ∨ x + e ∈ latBox a m m
      · rw [mul_left_comm, abs_mul, mul_comm T]
        exact mul_le_mul_of_nonneg_left (hbond hx) (abs_nonneg _)
      · rw [not_or] at hx
        simp [hf0 x hx.1, hf0 _ hx.2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (h1.trans (mul_le_mul_of_nonneg_left ?_ hT))
    refine (crude_product f g e).trans ?_
    rw [hmass f, hmass g]
    have h2 : Real.sqrt (∑ x, (g (x + e) - g x) ^ 2) ≤ Real.sqrt (latH1 (m : ℝ)⁻¹ g) :=
      Real.sqrt_le_sqrt (hg1.trans (le_add_of_nonneg_left (hM0 g)))
    have h3 : Real.sqrt (∑ x, (f (x + e) - f x) ^ 2) ≤ Real.sqrt (latH1 (m : ℝ)⁻¹ f) :=
      Real.sqrt_le_sqrt (hf1.trans (le_add_of_nonneg_left (hM0 f)))
    calc _ ≤ m * Real.sqrt (latMass (m : ℝ)⁻¹ f) * Real.sqrt (latH1 (m : ℝ)⁻¹ g) +
          Real.sqrt (latH1 (m : ℝ)⁻¹ f) * (m * Real.sqrt (latMass (m : ℝ)⁻¹ g)) := by gcongr
      _ = _ := by ring
  have hG : ∀ u : Site N → ℝ, ∑ x, (u (x + (1, 0)) - u x) ^ 2 ≤ latGrad u ∧
      ∑ x, (u (x + (0, 1)) - u x) ^ 2 ≤ latGrad u := by
    intro u
    unfold latGrad
    exact ⟨Finset.sum_le_sum fun x _ => le_add_of_nonneg_right (sq_nonneg _),
      Finset.sum_le_sum fun x _ => le_add_of_nonneg_left (sq_nonneg _)⟩
  have s1 := hstep (1, 0) (Or.inl rfl) (hG g).1 (hG f).1
  have s2 := hstep (0, 1) (Or.inr rfl) (hG g).2 (hG f).2
  rw [Finset.mul_sum Finset.univ _ (m : ℝ)]
  simp only [mul_add (m : ℝ), Finset.sum_add_distrib]
  have hH : Real.sqrt (latMass (m : ℝ)⁻¹ g) ≤ Real.sqrt (latH1 (m : ℝ)⁻¹ g) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => by positivity))
  set A := Real.sqrt (latMass (m : ℝ)⁻¹ f)
  set B := Real.sqrt (latH1 (m : ℝ)⁻¹ g)
  set A' := Real.sqrt (latH1 (m : ℝ)⁻¹ f)
  set B' := Real.sqrt (latMass (m : ℝ)⁻¹ g)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hA' : 0 ≤ A' := Real.sqrt_nonneg _
  have hB' : 0 ≤ B' := Real.sqrt_nonneg _
  have s0 : |(m : ℝ)⁻¹ * ∑ x, f x * g x * Y x| ≤ m * T * (A * B + A' * B') := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hm0.le)]
    calc (m : ℝ)⁻¹ * |∑ x, f x * g x * Y x| ≤ (m : ℝ)⁻¹ * (T * (m * A * (m * B'))) := by gcongr
      _ = m * T * (A * B') := by field_simp
      _ ≤ m * T * (A * B + A' * B') := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (mul_le_mul_of_nonneg_left hH hA).trans (le_add_of_nonneg_right (by positivity))
  refine (abs_add_le _ _).trans ((add_le_add s0 ((abs_add_le _ _).trans
    (add_le_add s1 s2))).trans (le_of_eq ?_))
  ring

/-! ### The bounds -/

/-- The pairing with `V / h` is `h Σ f V g`. -/
private lemma crude_pair {N : ℕ} [NeZero N] {h : ℝ} (hh : h ≠ 0) (V f g : Site N → ℝ) :
    latPair h f (fun x => V x / h * g x) = h * ∑ x, f x * V x * g x := by
  rw [latPair, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp

/-- The mass at mesh `h` is `(h m)²` times the mass in the unit `m`. -/
private lemma crude_mass_scale {N : ℕ} [NeZero N] {m : ℝ} (hm : m ≠ 0) (h : ℝ) (f : Site N → ℝ) :
    latMass h f = (h * m) ^ 2 * latMass m⁻¹ f := by
  rw [latMass, latMass]
  field_simp

/-- `𝒟 + r⁻² ‖·‖²` at `r = h m` is the `H¹` norm in the unit `m`. -/
private lemma crude_side_norm {N : ℕ} [NeZero N] {m h : ℝ} (hm : m ≠ 0) (hh : h ≠ 0)
    (f : Site N → ℝ) :
    latGrad f + ((h * m) ^ 2)⁻¹ * latMass h f = latH1 m⁻¹ f := by
  rw [crude_mass_scale hm h f, inv_mul_cancel_left₀ (pow_ne_zero 2 (mul_ne_zero hh hm)), latH1,
    add_comm]

/-- The bilinear form of the noise on a square of `m × m` sites, §60.1 [ss:well:1], in the norms of
the unit `m`: one of the two factors is in `L²`. It follows from the bounds of `Y = (1 + L)⁻¹ V` and
of `∇ Y` by summation by parts. -/
theorem noise_form_box : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (a : Site N) (m : ℕ) (p : ℝ),
    1 ≤ m → m ≤ N → 1 ≤ p →
    stdGauss (Site N) {V | ¬ ∀ f g : Site N → ℝ, SuppIn (latBox a m m : Set (Site N)) f →
      SuppIn (latBox a m m : Set (Site N)) g →
      |∑ x, f x * V x * g x| ≤ C * m * (1 + Real.log m + p) *
        (Real.sqrt (latMass (m : ℝ)⁻¹ f) * Real.sqrt (latH1 (m : ℝ)⁻¹ g) +
          Real.sqrt (latH1 (m : ℝ)⁻¹ f) * Real.sqrt (latMass (m : ℝ)⁻¹ g))} ≤
      ENNReal.ofReal (Real.exp (-p)) := by
  refine ⟨12, by norm_num, fun N _ a m p hm hmN hp => ?_⟩
  refine (measure_mono fun V hV => ?_).trans (crude_field_prob a hm hmN hp)
  intro hY
  refine hV fun f g hf _ => ?_
  have hl : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  refine (crude_good_bound hm (by linarith) hY hf).trans (le_of_eq ?_)
  ring

/-- (60.1) [disp:well:1] on a square of side `r = h m`, for all `ε > 0` on one event. With
`log m + p = O(k)` and `r ≥ 1` the last factor is `O(k²/ε)` for `ε ≤ 1`. -/
theorem crude_form : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (a : Site N) (m : ℕ) (h p : ℝ),
    1 ≤ m → m ≤ N → 0 < h → 1 ≤ p →
    stdGauss (Site N) {V | ¬ ∀ (f : Site N → ℝ) (ε : ℝ), SuppIn (latBox a m m : Set (Site N)) f →
      0 < ε → |latPair h f (fun x => V x / h * f x)| ≤ ε * latGrad f +
        C * ((1 + Real.log m + p) ^ 2 / ε + (1 + Real.log m + p) / (h * m)) * latMass h f} ≤
      ENNReal.ofReal (Real.exp (-p)) := by
  obtain ⟨C, hC, H⟩ := noise_form_box
  refine ⟨2 * C + C ^ 2, by positivity, fun N _ a m h p hm hmN hh hp => ?_⟩
  refine (measure_mono fun V hV => ?_).trans (H N a m p hm hmN hp)
  intro hY
  refine hV fun f ε hf hε => ?_
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hl : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have h1 := hY f f hf hf
  set P := 1 + Real.log m + p with hP
  have hP0 : 0 < P := by linarith
  have hG0 : 0 ≤ latGrad f := Finset.sum_nonneg fun x _ => by positivity
  have hM0 : 0 ≤ latMass (m : ℝ)⁻¹ f :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [crude_pair hh.ne', abs_mul, abs_of_pos hh, crude_mass_scale hm0.ne' h f]
  set x := Real.sqrt (latMass (m : ℝ)⁻¹ f) with hx
  set y := Real.sqrt (latGrad f) with hy
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hx2 : latMass (m : ℝ)⁻¹ f = x ^ 2 := (Real.sq_sqrt hM0).symm
  have hy2 : latGrad f = y ^ 2 := (Real.sq_sqrt hG0).symm
  have hH : Real.sqrt (latH1 (m : ℝ)⁻¹ f) ≤ x + y := by
    rw [latH1, hx2, hy2]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_nonneg hx0 hy0]⟩
  rw [hx2, hy2]
  have h2 : h * |∑ z, f z * V z * f z| ≤ h * (C * m * P * (x * (x + y) + (x + y) * x)) := by
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) hh.le
    gcongr
  refine h2.trans ?_
  have hsq : 0 ≤ (ε * y - C * P * (h * m) * x) ^ 2 / ε := by positivity
  have e1 : (ε * y - C * P * (h * m) * x) ^ 2 / ε =
      ε * y ^ 2 - 2 * C * P * (h * m) * x * y + C ^ 2 * (P ^ 2 / ε) * ((h * m) ^ 2 * x ^ 2) := by
    field_simp
    ring
  have e2 : P / (h * m) * ((h * m) ^ 2 * x ^ 2) = P * (h * m) * x ^ 2 := by
    field_simp
  have p1 : 0 ≤ C * (P ^ 2 / ε * ((h * m) ^ 2 * x ^ 2)) := by positivity
  have p2 : 0 ≤ C ^ 2 * (P / (h * m) * ((h * m) ^ 2 * x ^ 2)) := by positivity
  rw [e1] at hsq
  have e3 : ε * y ^ 2 + (2 * C + C ^ 2) * (P ^ 2 / ε + P / (h * m)) * ((h * m) ^ 2 * x ^ 2) =
      ε * y ^ 2 + 2 * (C * (P ^ 2 / ε * ((h * m) ^ 2 * x ^ 2))) +
      C ^ 2 * (P ^ 2 / ε) * ((h * m) ^ 2 * x ^ 2) +
      2 * C * (P / (h * m) * ((h * m) ^ 2 * x ^ 2)) +
      C ^ 2 * (P / (h * m) * ((h * m) ^ 2 * x ^ 2)) := by ring
  rw [e3, e2]
  rw [e2] at p2
  nlinarith

/-- The relative bound `C r k` of §60.1 [ss:well:1] on a square of side `r = h m`, in the bilinear
form, against `𝒟 + r⁻² ‖·‖²`. -/
theorem crude_form_side : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (a : Site N) (m : ℕ) (h p : ℝ),
    1 ≤ m → m ≤ N → 0 < h → 1 ≤ p →
    stdGauss (Site N) {V | ¬ ∀ f g : Site N → ℝ, SuppIn (latBox a m m : Set (Site N)) f →
      SuppIn (latBox a m m : Set (Site N)) g →
      |latPair h f (fun x => V x / h * g x)| ≤ C * (h * m) * (1 + Real.log m + p) *
        (Real.sqrt (latGrad f + ((h * m) ^ 2)⁻¹ * latMass h f) *
          Real.sqrt (latGrad g + ((h * m) ^ 2)⁻¹ * latMass h g))} ≤
      ENNReal.ofReal (Real.exp (-p)) := by
  obtain ⟨C, hC, H⟩ := noise_form_box
  refine ⟨2 * C, by positivity, fun N _ a m h p hm hmN hh hp => ?_⟩
  refine (measure_mono fun V hV => ?_).trans (H N a m p hm hmN hp)
  intro hY
  refine hV fun f g hf hg => ?_
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hl : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have h1 := hY f g hf hg
  have hP0 : 0 < 1 + Real.log m + p := by linarith
  have hG : ∀ u : Site N → ℝ, Real.sqrt (latMass (m : ℝ)⁻¹ u) ≤ Real.sqrt (latH1 (m : ℝ)⁻¹ u) :=
    fun u => Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => by positivity))
  rw [crude_pair hh.ne', abs_mul, abs_of_pos hh, crude_side_norm hm0.ne' hh.ne' f,
    crude_side_norm hm0.ne' hh.ne' g]
  set A := Real.sqrt (latH1 (m : ℝ)⁻¹ f)
  set B := Real.sqrt (latH1 (m : ℝ)⁻¹ g)
  calc h * |∑ x, f x * V x * g x| ≤ h * (C * m * (1 + Real.log m + p) * (A * B + A * B)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hh.le
        gcongr
        · exact hG f
        · exact hG g
    _ = _ := by ring

/-- (60.2) [disp:well:2] at side `r = h m`, for every function on a periodic square that contains
the square of side `r`. -/
theorem sup_le_side : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (m : ℕ) (h : ℝ), 1 ≤ m → m ≤ N →
    0 < h → ∀ (f : Site N → ℝ) (x : Site N),
      f x ^ 2 ≤ C * (1 + Real.log m) * (latGrad f + ((h * m) ^ 2)⁻¹ * latMass h f) := by
  obtain ⟨C, hC, H⟩ := lat_sup_le
  refine ⟨C, hC, fun N _ m h hm hmN hh f x => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := H N (m : ℝ)⁻¹ (inv_pos.2 hm0) (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
    (by rw [inv_mul_eq_div, le_div_iff₀ hm0, one_mul]; exact_mod_cast hmN) f x
  rwa [one_div, inv_inv, ← crude_side_norm hm0.ne' hh.ne' f] at h1

end AndersonEdge.Well
