module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Oscillatory integrals

The second-derivative test with amplitude for one-dimensional oscillatory integrals, and the
Fourier decay of a compactly supported `C^N` function on the square.
-/

@[expose] public section

open scoped Real
open Filter Topology MeasureTheory

noncomputable section

namespace Anderson2D.Free

/-- `‖e^{iθ}‖ = 1` for real `θ`. -/
private theorem norm_exp_I_mul_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

/-- The derivative of `e^{iφ}`. -/
private theorem hasDerivAt_exp_I_mul {φ : ℝ → ℝ} {φ' x : ℝ} (h : HasDerivAt φ φ' x) :
    HasDerivAt (fun y => Complex.exp (Complex.I * (φ y : ℂ)))
      (Complex.exp (Complex.I * (φ x : ℂ)) * (Complex.I * (φ' : ℂ))) x :=
  (h.ofReal_comp.const_mul Complex.I).cexp

/-- First-derivative test: if `|φ'| ≥ l > 0` and `φ'' ≥ 0` on `[p, q]`, then
`|∫_p^q e^{iφ}| ≤ 4/l`. -/
private theorem oscillatory_first_deriv_le (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) {p q l : ℝ}
    (hpq : p ≤ q) (hl : 0 < l) (h1 : ∀ y ∈ Set.Icc p q, l ≤ |deriv φ y|)
    (h2 : ∀ y ∈ Set.Icc p q, 0 ≤ deriv (deriv φ) y) :
    ‖∫ x in p..q, Complex.exp (Complex.I * (φ x : ℂ))‖ ≤ 4 / l := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ1 : ContDiff ℝ 1 (deriv φ) := by
    have := hφ.iterate_deriv' 1 1
    simpa using this
  have hd1 : Differentiable ℝ (deriv φ) := hφ1.differentiable one_ne_zero
  have hc2 : Continuous (deriv (deriv φ)) := hφ1.continuous_deriv le_rfl
  set φ1 := deriv φ with hφ1_def
  set φ2 := deriv φ1 with hφ2_def
  have hc1 : Continuous φ1 := hd1.continuous
  have hne : ∀ y ∈ Set.uIcc p q, φ1 y ≠ 0 := by
    intro y hy h0
    rw [Set.uIcc_of_le hpq] at hy
    have := h1 y hy
    rw [h0, abs_zero] at this
    linarith
  set E : ℝ → ℂ := fun y => Complex.exp (Complex.I * (φ y : ℂ)) with hE
  set u : ℝ → ℂ := fun y => (Complex.I * (φ1 y : ℂ))⁻¹ with hu
  set u' : ℝ → ℂ := fun y => -(Complex.I * (φ2 y : ℂ)) / (Complex.I * (φ1 y : ℂ)) ^ 2 with hu'
  set v' : ℝ → ℂ := fun y => E y * (Complex.I * (φ1 y : ℂ)) with hv'
  have hIφ : ∀ y ∈ Set.uIcc p q, Complex.I * (φ1 y : ℂ) ≠ 0 := fun y hy =>
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hne y hy))
  have hderu : ∀ y ∈ Set.uIcc p q, HasDerivAt u (u' y) y := by
    intro y hy
    have h := HasDerivAt.inv (HasDerivAt.const_mul Complex.I
      (HasDerivAt.ofReal_comp (hd1 y).hasDerivAt)) (hIφ y hy)
    convert h using 1
  have hderv : ∀ y ∈ Set.uIcc p q, HasDerivAt E (v' y) y := fun y _ =>
    hasDerivAt_exp_I_mul (hd y).hasDerivAt
  have hcu' : ContinuousOn u' (Set.uIcc p q) := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro y hy; exact pow_ne_zero 2 (hIφ y hy)
  have hcv' : Continuous v' := by
    simp only [v', E]; fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderu hderv
    (hcu'.intervalIntegrable) (hcv'.intervalIntegrable p q)
  have hEq : ∫ x in p..q, E x = ∫ x in p..q, u x * v' x := by
    apply intervalIntegral.integral_congr
    intro y hy
    simp only [u, v']
    field_simp [hIφ y hy, Complex.ofReal_ne_zero.mpr (hne y hy)]
  rw [show (∫ x in p..q, Complex.exp (Complex.I * (φ x : ℂ))) = ∫ x in p..q, E x from rfl, hEq,
    hibp]
  -- boundary terms
  have hbd : ∀ y ∈ Set.Icc p q, ‖u y * E y‖ ≤ 1 / l := by
    intro y hy
    simp only [u, E, norm_mul, norm_exp_I_mul_ofReal, mul_one, norm_inv, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← one_div]
    exact one_div_le_one_div_of_le hl (h1 y hy)
  -- the remaining integral
  have hw : ∀ y ∈ Set.uIcc p q, HasDerivAt (fun y => -(φ1 y)⁻¹) (φ2 y / φ1 y ^ 2) y := by
    intro y hy
    have h := HasDerivAt.neg (HasDerivAt.inv (hd1 y).hasDerivAt (hne y hy))
    convert h using 1
    ring
  have hcw : ContinuousOn (fun y => φ2 y / φ1 y ^ 2) (Set.uIcc p q) := by
    apply ContinuousOn.div hc2.continuousOn (by fun_prop)
    intro y hy; exact pow_ne_zero 2 (hne y hy)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hw hcw.intervalIntegrable
  have hint : ‖∫ x in p..q, u' x * E x‖ ≤ (φ1 p)⁻¹ - (φ1 q)⁻¹ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hpq).trans (le_of_eq ?_)
    rw [show (φ1 p)⁻¹ - (φ1 q)⁻¹ = -(φ1 q)⁻¹ - -(φ1 p)⁻¹ by ring, ← hftc]
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' := hy
    rw [Set.uIcc_of_le hpq] at hy'
    simp only [u', E, norm_mul, norm_exp_I_mul_ofReal, mul_one, norm_div, norm_neg, norm_pow,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [abs_of_nonneg (h2 y hy')]
  have hinv : ∀ y ∈ Set.Icc p q, |(φ1 y)⁻¹| ≤ 1 / l := by
    intro y hy
    rw [abs_inv, ← one_div]
    exact one_div_le_one_div_of_le hl (h1 y hy)
  have hp : p ∈ Set.Icc p q := ⟨le_rfl, hpq⟩
  have hq : q ∈ Set.Icc p q := ⟨hpq, le_rfl⟩
  have hdiff : (φ1 p)⁻¹ - (φ1 q)⁻¹ ≤ 2 / l := by
    have a1 := hinv p hp
    have a2 := hinv q hq
    have := abs_le.mp a1
    have := abs_le.mp a2
    have : 2 / l = 1 / l + 1 / l := by ring
    linarith
  calc ‖u q * E q - u p * E p - ∫ x in p..q, u' x * E x‖
      ≤ ‖u q * E q‖ + ‖u p * E p‖ + ‖∫ x in p..q, u' x * E x‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ 1 / l + 1 / l + 2 / l := by
        gcongr
        · exact hbd q hq
        · exact hbd p hp
        · exact hint.trans hdiff
    _ = 4 / l := by ring

/-- If `φ'' ≥ κ > 0` on `[s, x]`, then `φ'` vanishes at most at one point `c` of `[s, x]` and
`|φ'(y)| ≥ κ|y − c|` there. -/
private theorem oscillatory_exists_center (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) {s x κ : ℝ}
    (hsx : s ≤ x) (h2 : ∀ y ∈ Set.Icc s x, κ ≤ deriv (deriv φ) y) :
    ∃ c ∈ Set.Icc s x, ∀ y ∈ Set.Icc s x, κ * |y - c| ≤ |deriv φ y| := by
  have hφ1 : ContDiff ℝ 1 (deriv φ) := by
    have := hφ.iterate_deriv' 1 1
    simpa using this
  have hd1 : Differentiable ℝ (deriv φ) := hφ1.differentiable one_ne_zero
  have hM : ∀ y ∈ Set.Icc s x, ∀ z ∈ Set.Icc s x, y ≤ z →
      κ * (z - y) ≤ deriv φ z - deriv φ y := by
    intro y hy z hz hyz
    refine (convex_Icc s x).mul_sub_le_image_sub_of_le_deriv hd1.continuous.continuousOn
      hd1.differentiableOn (fun w hw => h2 w (interior_subset hw)) y hy z hz hyz
  by_cases hs0 : 0 ≤ deriv φ s
  · refine ⟨s, ⟨le_rfl, hsx⟩, fun y hy => ?_⟩
    have := hM s ⟨le_rfl, hsx⟩ y hy hy.1
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
    exact (by linarith : κ * (y - s) ≤ deriv φ y).trans (le_abs_self _)
  by_cases hx0 : deriv φ x ≤ 0
  · refine ⟨x, ⟨hsx, le_rfl⟩, fun y hy => ?_⟩
    have := hM y hy x ⟨hsx, le_rfl⟩ hy.2
    rw [abs_of_nonpos (sub_nonpos.mpr hy.2)]
    exact (by linarith : κ * -(y - x) ≤ -deriv φ y).trans (neg_le_abs _)
  push Not at hs0 hx0
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hsx hd1.continuous.continuousOn
    (⟨hs0.le, hx0.le⟩ : (0 : ℝ) ∈ Set.Icc (deriv φ s) (deriv φ x))
  refine ⟨c, hc, fun y hy => ?_⟩
  rcases le_total y c with hyc | hcy
  · have := hM y hy c hc hyc
    rw [abs_of_nonpos (sub_nonpos.mpr hyc)]
    exact (by linarith : κ * -(y - c) ≤ -deriv φ y).trans (neg_le_abs _)
  · have := hM c hc y hy hcy
    rw [abs_of_nonneg (sub_nonneg.mpr hcy)]
    exact (by linarith : κ * (y - c) ≤ deriv φ y).trans (le_abs_self _)

/-- The second-derivative test without amplitude when `φ'' ≥ κ > 0` on `[s, x]`:
`|∫_s^x e^{iφ}| ≤ 10 κ^{−1/2}`. -/
private theorem oscillatory_second_deriv_pos (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) {s x κ : ℝ}
    (hsx : s ≤ x) (hκ : 0 < κ) (h2 : ∀ y ∈ Set.Icc s x, κ ≤ deriv (deriv φ) y) :
    ‖∫ y in s..x, Complex.exp (Complex.I * (φ y : ℂ))‖ ≤ 10 / √κ := by
  obtain ⟨c, hc, hcen⟩ := oscillatory_exists_center φ hφ hsx h2
  have hsq : 0 < √κ := Real.sqrt_pos.mpr hκ
  set r := (√κ)⁻¹ with hr
  have hr0 : 0 < r := inv_pos.mpr hsq
  have hκr : κ * r = √κ := by
    rw [hr, ← div_eq_mul_inv, Real.div_sqrt]
  set E : ℝ → ℂ := fun y => Complex.exp (Complex.I * (φ y : ℂ)) with hE
  have hEc : Continuous E := by
    have := hφ.continuous
    simp only [E]; fun_prop
  have hint : ∀ a b : ℝ, IntervalIntegrable E volume a b := fun a b => hEc.intervalIntegrable a b
  set p := max s (c - r) with hp
  set q := min x (c + r) with hq
  have hsp : s ≤ p := le_max_left _ _
  have hpc : p ≤ c := max_le hc.1 (by linarith)
  have hcq : c ≤ q := le_min hc.2 (by linarith)
  have hqx : q ≤ x := min_le_left _ _
  have hsplit : ∫ y in s..x, E y = (∫ y in s..p, E y) + (∫ y in p..q, E y) + ∫ y in q..x, E y := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint s p) (hint p q),
      intervalIntegral.integral_add_adjacent_intervals (hint s q) (hint q x)]
  have h0 : ∀ y ∈ Set.Icc s x, 0 ≤ deriv (deriv φ) y := fun y hy =>
    hκ.le.trans (h2 y hy)
  have hl : ∀ y ∈ Set.Icc s x, r ≤ |y - c| → √κ ≤ |deriv φ y| := by
    intro y hy hry
    rw [← hκr]
    exact (mul_le_mul_of_nonneg_left hry hκ.le).trans (hcen y hy)
  have b1 : ‖∫ y in s..p, E y‖ ≤ 4 / √κ := by
    by_cases hcs : c - r ≤ s
    · rw [hp, max_eq_left hcs, intervalIntegral.integral_same, norm_zero]
      positivity
    · push Not at hcs
      have hpe : p = c - r := max_eq_right hcs.le
      refine oscillatory_first_deriv_le φ hφ hsp hsq (fun y hy => ?_)
        (fun y hy => h0 y ⟨hy.1, hy.2.trans (hpc.trans hc.2)⟩)
      refine hl y ⟨hy.1, hy.2.trans (hpc.trans hc.2)⟩ ?_
      rw [abs_of_nonpos (by linarith [hy.2])]
      linarith [hy.2]
  have b3 : ‖∫ y in q..x, E y‖ ≤ 4 / √κ := by
    by_cases hcx : x ≤ c + r
    · rw [hq, min_eq_left hcx, intervalIntegral.integral_same, norm_zero]
      positivity
    · push Not at hcx
      have hqe : q = c + r := min_eq_right hcx.le
      refine oscillatory_first_deriv_le φ hφ hqx hsq (fun y hy => ?_)
        (fun y hy => h0 y ⟨hsp.trans (hpc.trans (hcq.trans hy.1)), hy.2⟩)
      refine hl y ⟨hsp.trans (hpc.trans (hcq.trans hy.1)), hy.2⟩ ?_
      rw [abs_of_nonneg (by linarith [hy.1])]
      linarith [hy.1]
  have b2 : ‖∫ y in p..q, E y‖ ≤ 2 / √κ := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (fun y _ => ?_)).trans ?_
    · simp only [E, norm_exp_I_mul_ofReal, le_refl]
    · rw [one_mul, abs_of_nonneg (by linarith)]
      have : q - p ≤ 2 * r := by
        have : q ≤ c + r := min_le_right _ _
        have : c - r ≤ p := le_max_right _ _
        linarith
      rw [hr] at this
      calc q - p ≤ 2 * (√κ)⁻¹ := this
        _ = 2 / √κ := by ring
  rw [show (∫ y in s..x, Complex.exp (Complex.I * (φ y : ℂ))) = ∫ y in s..x, E y from rfl, hsplit]
  calc ‖(∫ y in s..p, E y) + (∫ y in p..q, E y) + ∫ y in q..x, E y‖
      ≤ ‖∫ y in s..p, E y‖ + ‖∫ y in p..q, E y‖ + ‖∫ y in q..x, E y‖ := norm_add₃_le
    _ ≤ 4 / √κ + 2 / √κ + 4 / √κ := by gcongr
    _ = 10 / √κ := by ring

/-- A continuous `ψ` with `|ψ| ≥ κ > 0` on `[s, x]` has one sign there. -/
private theorem oscillatory_sign (ψ : ℝ → ℝ) (hψ : Continuous ψ) {s x κ : ℝ} (hκ : 0 < κ)
    (h : ∀ y ∈ Set.Icc s x, κ ≤ |ψ y|) :
    (∀ y ∈ Set.Icc s x, κ ≤ ψ y) ∨ ∀ y ∈ Set.Icc s x, κ ≤ -ψ y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨y, hy, hy1⟩, ⟨z, hz, hz1⟩⟩ := hcon
  have hyn : ψ y < 0 := by
    have := h y hy
    rcases le_or_gt 0 (ψ y) with h0 | h0
    · rw [abs_of_nonneg h0] at this; linarith
    · exact h0
  have hzp : 0 < ψ z := by
    have := h z hz
    rcases le_or_gt (ψ z) 0 with h0 | h0
    · rw [abs_of_nonpos h0] at this; linarith
    · exact h0
  obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc (a := y) (b := z) hψ.continuousOn
    (Set.mem_uIcc.mpr (Or.inl ⟨hyn.le, hzp.le⟩))
  have := h w (Set.uIcc_subset_Icc hy hz hw)
  rw [hw0, abs_zero] at this
  linarith

/-- The second-derivative test without amplitude: `|φ''| ≥ κ > 0` on `[s, x]` gives
`|∫_s^x e^{iφ}| ≤ 10 κ^{−1/2}`. -/
private theorem oscillatory_second_deriv_abs (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) {s x κ : ℝ}
    (hsx : s ≤ x) (hκ : 0 < κ) (h2 : ∀ y ∈ Set.Icc s x, κ ≤ |deriv (deriv φ) y|) :
    ‖∫ y in s..x, Complex.exp (Complex.I * (φ y : ℂ))‖ ≤ 10 / √κ := by
  have hφ1 : ContDiff ℝ 1 (deriv φ) := by
    have := hφ.iterate_deriv' 1 1
    simpa using this
  rcases oscillatory_sign _ (hφ1.continuous_deriv le_rfl) hκ h2 with hpos | hneg
  · exact oscillatory_second_deriv_pos φ hφ hsx hκ hpos
  · have hφn : ContDiff ℝ 2 (fun y => -φ y) := hφ.neg
    have hdd : deriv (deriv (fun y => -φ y)) = fun y => -deriv (deriv φ) y := by
      funext y
      rw [deriv.fun_neg', deriv.fun_neg']
    have := oscillatory_second_deriv_pos (fun y => -φ y) hφn hsx hκ (by rw [hdd]; exact hneg)
    have hconj : (∫ y in s..x, Complex.exp (Complex.I * ((-φ y : ℝ) : ℂ))) =
        (starRingEnd ℂ) (∫ y in s..x, Complex.exp (Complex.I * (φ y : ℂ))) := by
      rw [← intervalIntegral.intervalIntegral_conj]
      congr 1
      funext y
      rw [← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal]
    rw [hconj, Complex.norm_conj] at this
    exact this

/-- The second-derivative test with amplitude: if `|φ''| ≥ κ > 0` on `[s, t]`, then
`|∫_s^t e^{iφ} a| ≤ C κ^{−1/2}(|a(t)| + ∫_s^t |a'|)`. -/
theorem oscillatory_second_deriv_le : ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℝ → ℝ) (a : ℝ → ℂ) (s t κ : ℝ), s ≤ t → 0 < κ → ContDiff ℝ 2 φ → ContDiff ℝ 1 a →
    (∀ x ∈ Set.Icc s t, κ ≤ |deriv (deriv φ) x|) →
    ‖∫ x in s..t, Complex.exp (Complex.I * (φ x : ℂ)) * a x‖ ≤
      C * κ ^ (-(1 / 2 : ℝ)) * (‖a t‖ + ∫ x in s..t, ‖deriv a x‖) := by
  refine ⟨10, by norm_num, fun φ a s t κ hst hκ hφ ha h2 => ?_⟩
  have hpow : κ ^ (-(1 / 2 : ℝ)) = (√κ)⁻¹ := by
    rw [Real.rpow_neg hκ.le, ← Real.sqrt_eq_rpow]
  set E : ℝ → ℂ := fun y => Complex.exp (Complex.I * (φ y : ℂ)) with hE
  have hEc : Continuous E := by
    have := hφ.continuous
    simp only [E]; fun_prop
  set F : ℝ → ℂ := fun y => ∫ x in s..y, E x with hF
  have hFd : ∀ y, HasDerivAt F (E y) y := fun y =>
    (hEc.integral_hasStrictDerivAt s y).hasDerivAt
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun y => (hFd y).continuousAt
  set M := 10 / √κ with hM
  have hFb : ∀ y ∈ Set.Icc s t, ‖F y‖ ≤ M := fun y hy =>
    oscillatory_second_deriv_abs φ hφ hy.1 hκ (fun z hz => h2 z ⟨hz.1, hz.2.trans hy.2⟩)
  have had : Differentiable ℝ a := ha.differentiable one_ne_zero
  have hac : Continuous (deriv a) := ha.continuous_deriv le_rfl
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y _ => (had y).hasDerivAt) (fun y _ => hFd y)
    (hac.intervalIntegrable s t) (hEc.intervalIntegrable s t)
  have hFs : F s = 0 := intervalIntegral.integral_same
  have hcomm : (∫ x in s..t, Complex.exp (Complex.I * (φ x : ℂ)) * a x) =
      ∫ x in s..t, a x * E x := by
    congr 1; funext x; exact mul_comm _ _
  rw [hcomm, hibp, hFs, mul_zero, sub_zero]
  have hM0 : 0 ≤ M := by positivity
  have hrest : ‖∫ x in s..t, deriv a x * F x‖ ≤ M * ∫ x in s..t, ‖deriv a x‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hst).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hst ?_ ?_ (fun y hy => ?_)
    · exact (by fun_prop : Continuous fun x => ‖deriv a x * F x‖).intervalIntegrable s t
    · exact (by fun_prop : Continuous fun x => M * ‖deriv a x‖).intervalIntegrable s t
    · rw [norm_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hFb y hy) (norm_nonneg _)
  calc ‖a t * F t - ∫ x in s..t, deriv a x * F x‖
      ≤ ‖a t‖ * ‖F t‖ + ‖∫ x in s..t, deriv a x * F x‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
    _ ≤ ‖a t‖ * M + M * ∫ x in s..t, ‖deriv a x‖ := by
        gcongr
        exact hFb t ⟨hst, le_rfl⟩
    _ = 10 * κ ^ (-(1 / 2 : ℝ)) * (‖a t‖ + ∫ x in s..t, ‖deriv a x‖) := by
        rw [hpow, hM]; ring

/-- A continuous function vanishing off `[−1, 1]` also vanishes at `±1`. -/
private theorem oscillatory_zero_off_Ioo {h : ℝ → ℂ} (hc : Continuous h)
    (h0 : ∀ x ∉ Set.Icc (-1 : ℝ) 1, h x = 0) : ∀ x ∉ Set.Ioo (-1 : ℝ) 1, h x = 0 := by
  have hcl : IsClosed {y | h y = 0} := isClosed_eq hc continuous_const
  intro x hx
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
  rcases hx with hx | hx
  · have hsub : Set.Iio (-1 : ℝ) ⊆ {y | h y = 0} := fun y hy =>
      h0 y (fun hy' => absurd hy'.1 (not_le.mpr hy))
    have := hcl.closure_subset_iff.mpr hsub
    rw [closure_Iio] at this
    exact this hx
  · have hsub : Set.Ioi (1 : ℝ) ⊆ {y | h y = 0} := fun y hy =>
      h0 y (fun hy' => absurd hy'.2 (not_le.mpr hy))
    have := hcl.closure_subset_iff.mpr hsub
    rw [closure_Ioi] at this
    exact this hx

/-- The derivative of a function vanishing off `[−1, 1]` vanishes off `[−1, 1]`. -/
private theorem oscillatory_deriv_zero {h : ℝ → ℂ} (h0 : ∀ x ∉ Set.Icc (-1 : ℝ) 1, h x = 0) :
    ∀ x ∉ Set.Icc (-1 : ℝ) 1, deriv h x = 0 := by
  intro x hx
  have hev : h =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
    Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hx) (fun y hy => h0 y hy)
  rw [hev.deriv_eq, deriv_const]

/-- An integral over `ℝ` of a function vanishing off `[−1, 1]` is the integral over `[−1, 1]`. -/
private theorem oscillatory_integral_eq_interval {F : ℝ → ℂ}
    (hF : ∀ x ∉ Set.Icc (-1 : ℝ) 1, F x = 0) : ∫ x, F x = ∫ x in (-1 : ℝ)..1, F x := by
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero hF]

/-- One integration by parts against `e^{iξx}`, `ξ ≠ 0`, for a `C¹` function vanishing off
`[−1, 1]`. -/
private theorem oscillatory_ibp_one {h : ℝ → ℂ} (hh : ContDiff ℝ 1 h)
    (h0 : ∀ x ∉ Set.Icc (-1 : ℝ) 1, h x = 0) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∫ x in (-1 : ℝ)..1, Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)) * h x =
      -(Complex.I * (ξ : ℂ))⁻¹ *
        ∫ x in (-1 : ℝ)..1, Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)) * deriv h x := by
  have hIξ : Complex.I * (ξ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ)
  set e : ℝ → ℂ := fun x => Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)) with he
  have hed : ∀ x, HasDerivAt e (e x * (Complex.I * (ξ : ℂ))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => ξ * y) ξ x := by
      simpa using (hasDerivAt_id x).const_mul ξ
    exact hasDerivAt_exp_I_mul h1
  have hec : Continuous e := by simp only [e]; fun_prop
  set v : ℝ → ℂ := fun x => (Complex.I * (ξ : ℂ))⁻¹ * e x with hv
  have hvd : ∀ x, HasDerivAt v (e x) x := fun x => by
    have := (hed x).const_mul (Complex.I * (ξ : ℂ))⁻¹
    convert this using 1
    field_simp [Complex.ofReal_ne_zero.mpr hξ]
  have hd : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => (hd x).hasDerivAt) (fun x _ => hvd x)
    ((hh.continuous_deriv le_rfl).intervalIntegrable _ _) (hec.intervalIntegrable (-1) 1)
  have hz := oscillatory_zero_off_Ioo hh.continuous h0
  have h1 : h 1 = 0 := hz 1 (by simp)
  have hm1 : h (-1) = 0 := hz (-1) (by simp)
  calc ∫ x in (-1 : ℝ)..1, e x * h x = ∫ x in (-1 : ℝ)..1, h x * e x := by
        congr 1; funext x; ring
    _ = -∫ x in (-1 : ℝ)..1, deriv h x * v x := by
        rw [hibp, h1, hm1]; ring
    _ = -(Complex.I * (ξ : ℂ))⁻¹ * ∫ x in (-1 : ℝ)..1, e x * deriv h x := by
        rw [neg_mul, ← intervalIntegral.integral_const_mul]
        congr 2; funext x; simp only [v]; ring

/-- `n` integrations by parts against `e^{iξx}`, `ξ ≠ 0`, for a `C^n` function vanishing off
`[−1, 1]`. -/
private theorem oscillatory_ibp (n : ℕ) : ∀ h : ℝ → ℂ, ContDiff ℝ n h →
    (∀ x ∉ Set.Icc (-1 : ℝ) 1, h x = 0) → ∀ {ξ : ℝ}, ξ ≠ 0 →
    ∫ x in (-1 : ℝ)..1, Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)) * h x =
      (-(Complex.I * (ξ : ℂ))⁻¹) ^ n *
        ∫ x in (-1 : ℝ)..1, Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)) * iteratedDeriv n h x := by
  induction n with
  | zero => intro h _ _ ξ _; simp
  | succ n ih =>
    intro h hh h0 ξ hξ
    have hh1 : ContDiff ℝ 1 h := hh.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    have hh' : ContDiff ℝ ((n : WithTop ℕ∞) + 1) h := by exact_mod_cast hh
    have hdh : ContDiff ℝ n (deriv h) := (contDiff_succ_iff_deriv.mp hh').2.2
    rw [oscillatory_ibp_one hh1 h0 hξ, ih (deriv h) hdh (oscillatory_deriv_zero h0) hξ,
      iteratedDeriv_succ', pow_succ']
    ring

/-- One-dimensional Fourier decay: a `C^N` function vanishing off `[−1, 1]`, with it and its
`N`-th derivative bounded by `B`, has `|∫ e^{iξx} h| ≤ 2^{N+1} B (1 + |ξ|)^{−N}`. -/
private theorem oscillatory_fourier_one_le (N : ℕ) (B : ℝ) (h : ℝ → ℂ) (hh : ContDiff ℝ N h)
    (h0 : ∀ x ∉ Set.Icc (-1 : ℝ) 1, h x = 0) (hB0 : ∀ x, ‖h x‖ ≤ B)
    (hBN : ∀ x, ‖iteratedDeriv N h x‖ ≤ B) (ξ : ℝ) :
    ‖∫ x, Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)) * h x‖ ≤
      2 ^ (N + 1) * B / (1 + |ξ|) ^ N := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hB0 0)
  rw [oscillatory_integral_eq_interval (fun x hx => by simp [h0 x hx])]
  have hpos : 0 < (1 + |ξ|) ^ N := by positivity
  rcases le_or_gt |ξ| 1 with hξ | hξ
  · have hI : ‖∫ x in (-1 : ℝ)..1, Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)) * h x‖ ≤
        B * |1 - (-1 : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => ?_)
      rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]; exact hB0 x
    refine hI.trans ?_
    rw [le_div_iff₀ hpos]
    have h2 : (1 + |ξ|) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
    calc B * |1 - (-1 : ℝ)| * (1 + |ξ|) ^ N ≤ B * 2 * 2 ^ N := by
          norm_num; gcongr
      _ = 2 ^ (N + 1) * B := by ring
  · have hξ0 : ξ ≠ 0 := by
      intro h'; rw [h', abs_zero] at hξ; linarith
    rw [oscillatory_ibp N h hh h0 hξ0, norm_mul, norm_pow]
    have hc : ‖-(Complex.I * (ξ : ℂ))⁻¹‖ = |ξ|⁻¹ := by
      rw [norm_neg, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    have hI : ‖∫ x in (-1 : ℝ)..1,
        Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)) * iteratedDeriv N h x‖ ≤ B * 2 := by
      have h2 : |1 - (-1 : ℝ)| = 2 := by norm_num
      rw [← h2]
      exact intervalIntegral.norm_integral_le_of_norm_le_const
        (fun x _ => by rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]; exact hBN x)
    rw [hc]
    have hξp : 0 < |ξ| := by linarith
    calc (|ξ|⁻¹) ^ N * ‖∫ x in (-1 : ℝ)..1,
          Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)) * iteratedDeriv N h x‖
        ≤ (|ξ|⁻¹) ^ N * (B * 2) := by gcongr
      _ = 2 * B / |ξ| ^ N := by rw [inv_pow]; field_simp
      _ ≤ 2 ^ (N + 1) * B / (1 + |ξ|) ^ N := by
        rw [div_le_div_iff₀ (by positivity) hpos]
        have h2 : (1 + |ξ|) ^ N ≤ (2 * |ξ|) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith) N
        calc 2 * B * (1 + |ξ|) ^ N ≤ 2 * B * (2 * |ξ|) ^ N := by gcongr
          _ = 2 ^ (N + 1) * B * |ξ| ^ N := by rw [mul_pow]; ring

/-- The `k`-th derivative of the section `x ↦ g(x, z)` is bounded by the `k`-th derivative
of `g`. -/
private theorem oscillatory_iteratedDeriv_section_le {N : ℕ} {g : ℝ × ℝ → ℂ}
    (hg : ContDiff ℝ N g) (z x : ℝ) {k : ℕ} (hk : k ≤ N) :
    ‖iteratedDeriv k (fun y => g (y, z)) x‖ ≤ ‖iteratedFDeriv ℝ k g (x, z)‖ := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  set L := ContinuousLinearMap.inl ℝ ℝ ℝ with hL
  set G : ℝ × ℝ → ℂ := fun Q => g (Q + (0, z)) with hG
  have hGc : ContDiff ℝ N G := hg.comp (contDiff_id.add contDiff_const)
  have hfun : (fun y => g (y, z)) = G ∘ L := by funext y; simp [G, L]
  rw [hfun, L.iteratedFDeriv_comp_right hGc x (by exact_mod_cast hk)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hL1 : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by simp [L, Prod.norm_def])
  have hprod : ∏ _i : Fin k, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL1
  have hGx : iteratedFDeriv ℝ k G (L x) = iteratedFDeriv ℝ k g (x, z) := by
    rw [hG, iteratedFDeriv_comp_add_right]; simp [L]
  rw [hGx]
  calc ‖iteratedFDeriv ℝ k g (x, z)‖ * ∏ _i : Fin k, ‖L‖
      ≤ ‖iteratedFDeriv ℝ k g (x, z)‖ * 1 := by gcongr
    _ = ‖iteratedFDeriv ℝ k g (x, z)‖ := mul_one _

/-- Fourier decay in the first frequency: under the hypotheses of `chart_fourier_smooth_le`,
`|ĝ(ξ, ζ)| ≤ 2^{N+2} B (1 + |ξ|)^{−N}`. -/
private theorem oscillatory_fourier_two_le (N : ℕ) (B : ℝ) (g : ℝ × ℝ → ℂ)
    (hg : ContDiff ℝ N g)
    (h0 : ∀ P : ℝ × ℝ, P ∉ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1) → g P = 0)
    (hB : ∀ k : ℕ, k ≤ N → ∀ P : ℝ × ℝ, ‖iteratedFDeriv ℝ k g P‖ ≤ B) (ξ ζ : ℝ) :
    ‖∫ P : ℝ × ℝ, Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) * g P‖ ≤
      2 ^ (N + 2) * B / (1 + |ξ|) ^ N := by
  set F : ℝ × ℝ → ℂ := fun P => Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) * g P
    with hF
  have hgc : Continuous g := hg.continuous
  have hFc : Continuous F := by simp only [F]; fun_prop
  have hFs : HasCompactSupport F :=
    HasCompactSupport.intro (isCompact_Icc (a := ((-1 : ℝ), (-1 : ℝ))) (b := (1, 1)))
      (fun P hP => by simp [F, h0 P hP])
  have hFi : Integrable F := hFc.integrable_of_hasCompactSupport hFs
  rw [show (∫ P : ℝ × ℝ, Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) * g P) =
    ∫ P, F P from rfl, Measure.volume_eq_prod, integral_prod_symm F
      (by rw [← Measure.volume_eq_prod]; exact hFi)]
  have hsec : ∀ z, ‖∫ x, F (x, z)‖ ≤ 2 ^ (N + 1) * B / (1 + |ξ|) ^ N := by
    intro z
    have hsplit : ∫ x, F (x, z) = Complex.exp (Complex.I * ((ζ * z : ℝ) : ℂ)) *
        ∫ x, Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)) * g (x, z) := by
      rw [← integral_const_mul]
      congr 1; funext x
      simp only [F]
      push_cast
      rw [mul_add, Complex.exp_add]; ring
    rw [hsplit, norm_mul, norm_exp_I_mul_ofReal, one_mul]
    refine oscillatory_fourier_one_le N B (fun x => g (x, z))
      (hg.comp (contDiff_id.prodMk contDiff_const)) (fun x hx => h0 _ ?_)
      (fun x => ?_) (fun x => ?_) ξ
    · intro hP; exact hx ⟨hP.1.1, hP.2.1⟩
    · have := hB 0 (Nat.zero_le _) (x, z)
      rwa [norm_iteratedFDeriv_zero] at this
    · exact (oscillatory_iteratedDeriv_section_le hg z x le_rfl).trans (hB N le_rfl _)
  have hzero : ∀ z ∉ Set.Icc (-1 : ℝ) 1, ∫ x, F (x, z) = 0 := by
    intro z hz
    have : (fun x => F (x, z)) = fun _ => 0 := funext fun x => by
      simp [F, h0 (x, z) (fun hP => hz ⟨hP.1.2, hP.2.2⟩)]
    rw [this, integral_zero]
  rw [oscillatory_integral_eq_interval hzero]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun z _ => hsec z)).trans
    (le_of_eq ?_)
  norm_num
  ring

/-- A `C^N` function supported in the square `[−1, 1]²` with derivatives at most `B` has Fourier
transform `O((1 + max(|ξ|, |ζ|))^{−N})`: the bound for the outer annuli in the proof of
Lemma 4 [fr:kernel]. -/
theorem chart_fourier_smooth_le (N : ℕ) (B : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ g : ℝ × ℝ → ℂ, ContDiff ℝ N g →
    (∀ P : ℝ × ℝ, P ∉ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1) → g P = 0) →
    (∀ k : ℕ, k ≤ N → ∀ P : ℝ × ℝ, ‖iteratedFDeriv ℝ k g P‖ ≤ B) →
    ∀ ξ ζ : ℝ, ‖∫ P : ℝ × ℝ, Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) * g P‖ ≤
      C * (1 + max |ξ| |ζ|) ^ (-(N : ℝ)) := by
  refine ⟨2 ^ (N + 2) * (|B| + 1), by positivity, fun g hg h0 hB ξ ζ => ?_⟩
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have key : ∀ g : ℝ × ℝ → ℂ, ContDiff ℝ N g →
      (∀ P : ℝ × ℝ, P ∉ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1) → g P = 0) →
      (∀ k : ℕ, k ≤ N → ∀ P : ℝ × ℝ, ‖iteratedFDeriv ℝ k g P‖ ≤ B) →
      ∀ ξ ζ : ℝ, |ζ| ≤ |ξ| →
      ‖∫ P : ℝ × ℝ, Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) * g P‖ ≤
        2 ^ (N + 2) * (|B| + 1) * ((1 + max |ξ| |ζ|) ^ N)⁻¹ := by
    intro g hg h0 hB ξ ζ hle
    rw [max_eq_left hle]
    refine (oscillatory_fourier_two_le N B g hg h0 hB ξ ζ).trans ?_
    rw [div_eq_mul_inv]
    gcongr
    linarith [le_abs_self B]
  rcases le_total |ζ| |ξ| with hle | hle
  · exact key g hg h0 hB ξ ζ hle
  · set S := LinearIsometryEquiv.prodComm ℝ ℝ ℝ with hS
    have hgs : ContDiff ℝ N (g ∘ S) := hg.comp S.contDiff
    have h0s : ∀ P : ℝ × ℝ, P ∉ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1) → (g ∘ S) P = 0 := by
      intro P hP
      refine h0 _ (fun hP' => hP ?_)
      simp only [S, LinearIsometryEquiv.prodComm_apply] at hP'
      exact ⟨⟨hP'.1.2, hP'.1.1⟩, ⟨hP'.2.2, hP'.2.1⟩⟩
    have hBs : ∀ k : ℕ, k ≤ N → ∀ P : ℝ × ℝ, ‖iteratedFDeriv ℝ k (g ∘ S) P‖ ≤ B := by
      intro k hk P
      rw [S.norm_iteratedFDeriv_comp_right]
      exact hB k hk _
    have := key (g ∘ S) hgs h0s hBs ζ ξ hle
    rw [max_comm] at this
    have hswap : (∫ P : ℝ × ℝ,
        Complex.exp (Complex.I * ((ζ * P.1 + ξ * P.2 : ℝ) : ℂ)) * (g ∘ S) P) =
        ∫ P : ℝ × ℝ, Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) * g P := by
      have h := integral_prod_swap
        (fun P : ℝ × ℝ => Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) * g P)
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      rw [Measure.volume_eq_prod, ← h]
      congr 1; funext P
      simp only [S, LinearIsometryEquiv.prodComm_apply, Function.comp_apply, Prod.fst_swap,
        Prod.snd_swap]
      rw [add_comm (ζ * P.1)]
    rwa [hswap] at this

end Anderson2D.Free
