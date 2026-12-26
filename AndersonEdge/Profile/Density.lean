module

public import AndersonEdge.Profile.Shift
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.CDF

/-!
# The function `ρ`

`ρ(v) = a P(Z - Y ≤ v)` for independent `Z` and `Y`: monotone from zero to `a`, real analytic and
strictly increasing, for every law `Y`, §9.3 [ss:density:3].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- `ρ(v) = a P(Z - Y ≤ v)` of (9.1) [disp:density:1], with `a = 1/(4π)`. -/
def edgeProfile (Z Y : ProbabilityMeasure ℝ) (v : ℝ) : ℝ :=
  1 / (4 * Real.pi) * (((Z : Measure ℝ).prod (Y : Measure ℝ)) {p | p.1 - p.2 ≤ v}).toReal

/-- `ρ` is `a` times the distribution function of the law of `Z - Y`. -/
private lemma density_profile_eq (Z Y : ProbabilityMeasure ℝ) :
    edgeProfile Z Y = fun v => 1 / (4 * Real.pi) *
      ((((Z : Measure ℝ).prod (Y : Measure ℝ)).map fun p => p.1 - p.2) (Set.Iic v)).toReal := by
  funext v
  have hs : (fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' Set.Iic v = {p : ℝ × ℝ | p.1 - p.2 ≤ v} := by
    ext p
    simp
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, hs, edgeProfile]

/-- For any two laws the function is nondecreasing from zero to `a`, §9 [density]. -/
theorem edgeProfile_limits (Z Y : ProbabilityMeasure ℝ) : Monotone (edgeProfile Z Y) ∧
    (∀ v, 0 ≤ edgeProfile Z Y v ∧ edgeProfile Z Y v ≤ 1 / (4 * Real.pi)) ∧
      Tendsto (edgeProfile Z Y) atBot (𝓝 0) ∧
        Tendsto (edgeProfile Z Y) atTop (𝓝 (1 / (4 * Real.pi))) := by
  rw [density_profile_eq]
  set ν : Measure ℝ := ((Z : Measure ℝ).prod (Y : Measure ℝ)).map fun p => p.1 - p.2 with hν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have ha : 0 < 1 / (4 * Real.pi) := by positivity
  have hcdf : (fun v => 1 / (4 * Real.pi) * (ν (Set.Iic v)).toReal) =
      fun v => 1 / (4 * Real.pi) * ProbabilityTheory.cdf ν v := by
    funext v
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
  rw [hcdf]
  refine ⟨fun x y hxy => mul_le_mul_of_nonneg_left (ProbabilityTheory.monotone_cdf ν hxy) ha.le,
    fun v => ⟨mul_nonneg ha.le (ProbabilityTheory.cdf_nonneg ν v),
      mul_le_of_le_one_right ha.le (ProbabilityTheory.cdf_le_one ν v)⟩, ?_, ?_⟩
  · simpa using (ProbabilityTheory.tendsto_cdf_atBot ν).const_mul (1 / (4 * Real.pi))
  · simpa using (ProbabilityTheory.tendsto_cdf_atTop ν).const_mul (1 / (4 * Real.pi))

/-- `e^{-b|w|}` is integrable on the line for `b > 0`. -/
private lemma density_integrable_exp {b : ℝ} (hb : 0 < b) :
    Integrable fun w : ℝ => Real.exp (-(b * |w|)) := by
  have h1 : IntegrableOn (fun w : ℝ => Real.exp (-(b * |w|))) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hb) 0).congr_fun (fun w hw => ?_)
      measurableSet_Ioi
    simp only [abs_of_pos (Set.mem_Ioi.1 hw), neg_mul]
  have h2 : IntegrableOn (fun w : ℝ => Real.exp (-(b * |w|))) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic hb 0).congr_fun (fun w hw => ?_) measurableSet_Iic
    simp only [abs_of_nonpos (Set.mem_Iic.1 hw), mul_neg, neg_neg]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

/-- `|w| e^{-b|w|} ≤ (2/b) e^{-b|w|/2}` for `b > 0`. -/
private lemma density_mul_exp_le {b : ℝ} (hb : 0 < b) (w : ℝ) :
    |w| * Real.exp (-(b * |w|)) ≤ 2 / b * Real.exp (-(b / 2 * |w|)) := by
  have h1 := Real.add_one_le_exp (b / 2 * |w|)
  have h2 : |w| ≤ 2 / b * Real.exp (b / 2 * |w|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    nlinarith
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  exact congrArg (fun t => 2 / b * Real.exp t) (by ring)

/-- An exponentially decaying continuous function is integrable, and its inverse Fourier integral is
holomorphic on a strip around the real line. -/
private lemma density_strip {φ : ℝ → ℂ} (hφ : Continuous φ) {C b : ℝ} (hb : 0 < b)
    (h : ∀ w, ‖φ w‖ ≤ C * Real.exp (-(b * |w|))) :
    Integrable φ ∧ DifferentiableOn ℂ
      (fun z : ℂ => ∫ w : ℝ, Complex.exp (-(2 * Real.pi * w : ℝ) * Complex.I * z) * φ w)
      {z : ℂ | |z.im| < b / (4 * Real.pi)} := by
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (φ 0)).trans (h 0)) (Real.exp_pos _)
  have hS : IsOpen {z : ℂ | |z.im| < b / (4 * Real.pi)} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hnorm : ∀ (z : ℂ) (w : ℝ), ‖Complex.exp (-(2 * Real.pi * w : ℝ) * Complex.I * z)‖ =
      Real.exp (2 * Real.pi * w * z.im) := fun z w => by
    rw [Complex.norm_exp]
    exact congrArg Real.exp (by simp [Complex.mul_re, Complex.mul_im])
  have hG : ∀ z : ℂ, |z.im| < b / (4 * Real.pi) → ∀ w : ℝ,
      ‖Complex.exp (-(2 * Real.pi * w : ℝ) * Complex.I * z)‖ * ‖φ w‖ ≤
        C * Real.exp (-(b / 2 * |w|)) := by
    intro z hz w
    have h1 : 2 * Real.pi * w * z.im ≤ b / 2 * |w| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      refine (mul_le_mul_of_nonneg_left hz.le (by positivity)).trans_eq ?_
      field_simp
      ring
    rw [hnorm]
    refine (mul_le_mul (Real.exp_le_exp.2 h1) (h w) (norm_nonneg _)
      (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    exact congrArg (fun t => C * Real.exp t) (by ring)
  have hφi : Integrable φ :=
    ((density_integrable_exp hb).const_mul C).mono' hφ.aestronglyMeasurable
      (Eventually.of_forall h)
  refine ⟨hφi, fun z₀ hz₀ => ?_⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (F := fun z w => Complex.exp (-(2 * Real.pi * w : ℝ) * Complex.I * z) * φ w)
    (F' := fun z w => Complex.exp (-(2 * Real.pi * w : ℝ) * Complex.I * z) *
      (-(2 * Real.pi * w : ℝ) * Complex.I) * φ w)
    (bound := fun w => 2 * Real.pi * C * (2 / (b / 2)) * Real.exp (-(b / 2 / 2 * |w|)))
    (hS.mem_nhds hz₀) (Eventually.of_forall fun z => ?_) ?_ ?_ ?_ ?_
    ?_).2.differentiableAt.differentiableWithinAt
  · exact (by fun_prop : Continuous fun w : ℝ =>
      Complex.exp (-(2 * Real.pi * w : ℝ) * Complex.I * z) * φ w).aestronglyMeasurable
  · refine ((density_integrable_exp (half_pos hb)).const_mul C).mono'
      (by fun_prop : Continuous fun w : ℝ =>
        Complex.exp (-(2 * Real.pi * w : ℝ) * Complex.I * z₀) * φ w).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [norm_mul]
    exact hG z₀ hz₀ w
  · exact (by fun_prop : Continuous fun w : ℝ =>
      Complex.exp (-(2 * Real.pi * w : ℝ) * Complex.I * z₀) *
        (-(2 * Real.pi * w : ℝ) * Complex.I) * φ w).aestronglyMeasurable
  · refine Eventually.of_forall fun w z hz => ?_
    have h2 : ‖-((2 * Real.pi * w : ℝ) : ℂ) * Complex.I‖ = 2 * Real.pi * |w| := by
      rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [norm_mul, norm_mul, h2, mul_right_comm]
    refine (mul_le_mul_of_nonneg_right (hG z hz w) (by positivity)).trans ?_
    have h3 := mul_le_mul_of_nonneg_left (density_mul_exp_le (half_pos hb) w)
      (by positivity : 0 ≤ 2 * Real.pi * C)
    refine le_trans (le_of_eq (by ring)) (h3.trans_eq (by ring))
  · exact (density_integrable_exp (half_pos (half_pos hb))).const_mul _
  · refine Eventually.of_forall fun w z _ => ?_
    have h4 := (((hasDerivAt_id z).const_mul
      (-((2 * Real.pi * w : ℝ) : ℂ) * Complex.I)).cexp).mul_const (φ w)
    simpa only [id_eq, mul_one] using h4

open scoped FourierTransform SchwartzMap in
/-- Integrating a Schwartz function against `μ` is integrating it against the inverse Fourier
integral of the characteristic function of `μ`. -/
private lemma density_schwartz_pairing {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : Integrable fun w : ℝ => charFun μ (2 * Real.pi * w)) (f : 𝓢(ℝ, ℂ)) :
    ∫ x, f x ∂μ = ∫ y : ℝ, f y * ∫ w : ℝ,
      Complex.exp (-(2 * Real.pi * w : ℝ) * Complex.I * (y : ℂ)) *
        charFun μ (2 * Real.pi * w) := by
  have hinv : ∀ x : ℝ, f x =
      ∫ w : ℝ, Complex.exp ((2 * Real.pi * w * x : ℝ) * Complex.I) * (𝓕 f) w := by
    intro x
    have h1 : 𝓕⁻ (𝓕 f) = f := FourierTransform.fourierInv_fourier_eq f
    conv_lhs => rw [← h1]
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have h2 : 2 * Real.pi * inner ℝ w x = 2 * Real.pi * w * x := by
      rw [RCLike.inner_apply, conj_trivial]
      ring
    simp only [h2, smul_eq_mul]
  have hfour : ∀ w : ℝ, (𝓕 f) w =
      ∫ y : ℝ, Complex.exp ((-2 * Real.pi * y * w : ℝ) * Complex.I) * f y := by
    intro w
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
  have hone : ∀ r : ℝ, ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hsw1 : Integrable (Function.uncurry fun x w : ℝ =>
      Complex.exp ((2 * Real.pi * w * x : ℝ) * Complex.I) * (𝓕 f) w) (μ.prod volume) := by
    refine ((𝓕 f).integrable.comp_snd μ).mono
      (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun p => ?_)
    · have := (𝓕 f).continuous
      unfold Function.uncurry
      fun_prop
    · rw [Function.uncurry_apply_pair, norm_mul, hone, one_mul]
  have step1 : ∫ x, f x ∂μ = ∫ w : ℝ, charFun μ (2 * Real.pi * w) * (𝓕 f) w := by
    rw [integral_congr_ae (Eventually.of_forall hinv), integral_integral_swap hsw1]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only []
    rw [integral_mul_const, charFun_apply_real]
    refine congrArg (· * (𝓕 f) w) (integral_congr_ae (Eventually.of_forall fun x => ?_))
    exact congrArg Complex.exp (by push_cast; ring)
  have hsw2 : Integrable (Function.uncurry fun w y : ℝ => charFun μ (2 * Real.pi * w) *
      (Complex.exp ((-2 * Real.pi * y * w : ℝ) * Complex.I) * f y)) (volume.prod volume) := by
    refine (hφ.norm.mul_prod f.integrable.norm).mono'
      (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun p => ?_)
    · have h1 : Continuous fun w : ℝ => charFun μ (2 * Real.pi * w) :=
        continuous_charFun.comp (continuous_const.mul continuous_id)
      have h2 : Continuous (f : ℝ → ℂ) := f.continuous
      unfold Function.uncurry
      fun_prop
    · rw [Function.uncurry_apply_pair, norm_mul, norm_mul, hone, one_mul]
  rw [step1]
  simp only [hfour, ← integral_const_mul]
  rw [integral_integral_swap hsw2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have he : Complex.exp ((-2 * Real.pi * y * w : ℝ) * Complex.I) =
      Complex.exp (-(2 * Real.pi * w : ℝ) * Complex.I * (y : ℂ)) :=
    congrArg Complex.exp (by push_cast; ring)
  simp only [he]
  ring

/-- There are Schwartz functions of norm at most one, supported in `[p, q + 1]`, which converge
pointwise to the indicator of `(p, q]`. -/
private lemma density_cutoff (p q : ℝ) : ∃ f : ℕ → SchwartzMap ℝ ℂ,
    (∀ n x, ‖f n x‖ ≤ (Set.Icc p (q + 1)).indicator (fun _ => (1 : ℝ)) x) ∧
      ∀ x, Tendsto (fun n => f n x) atTop
        (𝓝 ((Set.Ioc p q).indicator (fun _ => (1 : ℂ)) x)) := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ → ℝ, T = fun (n : ℕ) (x : ℝ) =>
      Real.smoothTransition (((n : ℝ) + 1) * (x - p)) *
        Real.smoothTransition (((n : ℝ) + 1) * (q - x) + 1) := ⟨_, rfl⟩
  have hsupp : ∀ n x, x ∉ Set.Icc p (q + 1) → T n x = 0 := by
    intro n x hx
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    rw [hT]
    rcases not_and_or.1 hx with h | h
    · have h0 : ((n : ℝ) + 1) * (x - p) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [not_le.1 h])
      simp only [Real.smoothTransition.zero_of_nonpos h0, zero_mul]
    · have h0 : ((n : ℝ) + 1) * (q - x) + 1 ≤ 0 := by
        have h1 : q - x ≤ -1 := by linarith [not_le.1 h]
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
        linarith
      simp only [Real.smoothTransition.zero_of_nonpos h0, mul_zero]
  have hc : ∀ n, HasCompactSupport fun x => ((T n x : ℝ) : ℂ) := fun n =>
    HasCompactSupport.intro (isCompact_Icc (a := p) (b := q + 1)) fun x hx => by
      simp only [hsupp n x hx, Complex.ofReal_zero]
  have hd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) fun x => ((T n x : ℝ) : ℂ) := fun n => by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (T n) := by
      rw [hT]
      exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        (Real.smoothTransition.contDiff.comp (by fun_prop))
    exact Complex.ofRealCLM.contDiff.comp h1
  refine ⟨fun n => (hc n).toSchwartzMap (hd n), fun n x => ?_, fun x => ?_⟩
  · rw [HasCompactSupport.toSchwartzMap_toFun]
    by_cases hx : x ∈ Set.Icc p (q + 1)
    · rw [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs, hT]
      refine abs_le.2 ⟨?_, ?_⟩
      · exact le_trans (by norm_num) (mul_nonneg (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.nonneg _))
      · exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
    · rw [Set.indicator_of_notMem hx, hsupp n x hx, Complex.ofReal_zero, norm_zero]
  · simp only [HasCompactSupport.toSchwartzMap_toFun]
    have hbig : ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop, 1 ≤ ((n : ℝ) + 1) * d := fun d hd' =>
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
        hd').eventually_ge_atTop 1
    refine tendsto_const_nhds.congr' ?_
    by_cases h1 : p < x
    · by_cases h2 : x ≤ q
      · filter_upwards [hbig (x - p) (sub_pos.2 h1)] with n hn
        have h3 : 1 ≤ ((n : ℝ) + 1) * (q - x) + 1 :=
          le_add_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.2 h2))
        rw [Set.indicator_of_mem (show x ∈ Set.Ioc p q from ⟨h1, h2⟩), hT]
        simp only [Real.smoothTransition.one_of_one_le hn,
          Real.smoothTransition.one_of_one_le h3, mul_one, Complex.ofReal_one]
      · filter_upwards [hbig (x - q) (sub_pos.2 (not_le.1 h2))] with n hn
        have h3 : ((n : ℝ) + 1) * (q - x) + 1 ≤ 0 := by linarith
        rw [Set.indicator_of_notMem (show x ∉ Set.Ioc p q from fun h => h2 h.2), hT]
        simp only [Real.smoothTransition.zero_of_nonpos h3, mul_zero, Complex.ofReal_zero]
    · refine Eventually.of_forall fun n => ?_
      have h3 : ((n : ℝ) + 1) * (x - p) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [not_lt.1 h1])
      rw [Set.indicator_of_notMem (show x ∉ Set.Ioc p q from fun h => h1 h.1), hT]
      simp only [Real.smoothTransition.zero_of_nonpos h3, zero_mul, Complex.ofReal_zero]

/-- A law whose characteristic function decays exponentially has a real analytic distribution
function, by Fourier inversion, §9.3 [ss:density:3]. -/
theorem analytic_of_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ] {C c : ℝ} (hc : 0 < c)
    (h : ∀ θ : ℝ, ‖charFun μ θ‖ ≤ C * Real.exp (-(c * |θ|))) :
    AnalyticOnNhd ℝ (fun v => (μ (Set.Iic v)).toReal) Set.univ := by
  have hb : 0 < 2 * Real.pi * c := by positivity
  have hφc : Continuous fun w : ℝ => charFun μ (2 * Real.pi * w) :=
    continuous_charFun.comp (continuous_const.mul continuous_id)
  have hφb : ∀ w : ℝ, ‖charFun μ (2 * Real.pi * w)‖ ≤
      C * Real.exp (-(2 * Real.pi * c * |w|)) := fun w => by
    refine (h _).trans_eq ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    exact congrArg (fun t => C * Real.exp t) (by ring)
  obtain ⟨hφi, hg⟩ := density_strip hφc hb hφb
  obtain ⟨g, hgdef⟩ : ∃ g : ℂ → ℂ, g = fun z : ℂ => ∫ w : ℝ,
      Complex.exp (-(2 * Real.pi * w : ℝ) * Complex.I * z) * charFun μ (2 * Real.pi * w) :=
    ⟨_, rfl⟩
  have hr : 2 * Real.pi * c / (4 * Real.pi) = c / 2 := by
    field_simp
    ring
  rw [← hgdef, hr] at hg
  have hgc : Continuous fun x : ℝ => g x :=
    hg.continuousOn.comp_continuous Complex.continuous_ofReal fun x => by
      simp [hc]
  have hgb : ∀ x : ℝ, ‖g x‖ ≤ ∫ w : ℝ, ‖charFun μ (2 * Real.pi * w)‖ := fun x => by
    rw [hgdef]
    refine norm_integral_le_of_norm_le hφi.norm (Eventually.of_forall fun w => ?_)
    have h1 : ‖Complex.exp (-(2 * Real.pi * w : ℝ) * Complex.I * (x : ℂ))‖ = 1 := by
      have h2 : -((2 * Real.pi * w : ℝ) : ℂ) * Complex.I * (x : ℂ) =
          ((-(2 * Real.pi * w * x) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h2, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, h1, one_mul]
  have hinc : ∀ p q : ℝ, p ≤ q → (μ (Set.Iic q)).toReal - (μ (Set.Iic p)).toReal =
      ∫ x in p..q, (g x).re := by
    intro p q hpq
    obtain ⟨f, hfb, hfl⟩ := density_cutoff p q
    have l1 : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (μ.real (Set.Ioc p q) • (1 : ℂ))) := by
      rw [← integral_indicator_const (1 : ℂ) measurableSet_Ioc]
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (f n).continuous.aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall hfl)
      exact (hfb n x).trans (Set.indicator_le_self' (fun _ _ => zero_le_one) x)
    have l2 : Tendsto (fun n => ∫ y : ℝ, f n y * g y) atTop
        (𝓝 (∫ y in Set.Ioc p q, g y)) := by
      rw [← integral_indicator measurableSet_Ioc]
      refine tendsto_integral_of_dominated_convergence
        ((Set.Icc p (q + 1)).indicator fun _ => ∫ w : ℝ, ‖charFun μ (2 * Real.pi * w)‖)
        (fun n => ((f n).continuous.mul hgc).aestronglyMeasurable)
        ((integrable_indicator_iff measurableSet_Icc).2
          (integrableOn_const (by simp)))
        (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
      · rw [norm_mul]
        refine (mul_le_mul (hfb n y) (hgb y) (norm_nonneg _)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) y)).trans_eq ?_
        by_cases hy : y ∈ Set.Icc p (q + 1)
        · simp only [Set.indicator_of_mem hy, one_mul]
        · simp only [Set.indicator_of_notMem hy, zero_mul]
      · have h1 := (hfl y).mul_const (g y)
        have h2 : (Set.Ioc p q).indicator (fun _ => (1 : ℂ)) y * g y =
            (Set.Ioc p q).indicator (fun x : ℝ => g x) y := by
          by_cases hy : y ∈ Set.Ioc p q
          · simp only [Set.indicator_of_mem hy, one_mul]
          · simp only [Set.indicator_of_notMem hy, zero_mul]
        rwa [h2] at h1
    have heq : ∀ n, ∫ x, f n x ∂μ = ∫ y : ℝ, f n y * g y := fun n => by
      rw [hgdef]
      exact density_schwartz_pairing hφi (f n)
    have l3 : μ.real (Set.Ioc p q) • (1 : ℂ) = ∫ y in Set.Ioc p q, g y :=
      tendsto_nhds_unique l1 (l2.congr fun n => (heq n).symm)
    have hint : IntegrableOn (fun x : ℝ => g x) (Set.Ioc p q) := hgc.integrableOn_Ioc
    have l4 := congrArg Complex.re l3
    rw [Complex.real_smul, mul_one, Complex.ofReal_re] at l4
    have l5 : (∫ y in Set.Ioc p q, g y).re = ∫ y in Set.Ioc p q, (g y).re :=
      (Complex.reCLM.integral_comp_comm hint).symm
    have hsplit : μ.real (Set.Iic q) = μ.real (Set.Iic p) + μ.real (Set.Ioc p q) := by
      rw [← measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
        Set.Iic_union_Ioc_eq_Iic hpq]
    rw [intervalIntegral.integral_of_le hpq, ← l5, ← l4, ← measureReal_def, ← measureReal_def,
      hsplit, add_sub_cancel_left]
  have hF : ∀ v : ℝ, HasDerivAt (fun v => (μ (Set.Iic v)).toReal) (g v).re v := by
    intro v
    have hre : Continuous fun x : ℝ => (g x).re := Complex.continuous_re.comp hgc
    have heq : (fun v => (μ (Set.Iic v)).toReal) =
        fun v => (μ (Set.Iic 0)).toReal + ∫ x in (0 : ℝ)..v, (g x).re := by
      funext u
      rcases le_total 0 u with h0 | h0
      · rw [← hinc 0 u h0]
        ring
      · rw [intervalIntegral.integral_symm, ← hinc u 0 h0]
        ring
    rw [heq]
    exact (hre.integral_hasStrictDerivAt 0 v).hasDerivAt.const_add _
  intro v₀ _
  have hball : Metric.ball (v₀ : ℂ) (c / 2) ⊆ {z : ℂ | |z.im| < c / 2} := fun z hz => by
    have h1 := Complex.abs_im_le_norm (z - v₀)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
    exact h1.trans_lt (mem_ball_iff_norm.1 hz)
  obtain ⟨G, hG⟩ := (hg.mono hball).isExactOn_ball
  have hGd : DifferentiableOn ℂ G (Metric.ball (v₀ : ℂ) (c / 2)) := fun z hz =>
    (hG z hz).differentiableAt.differentiableWithinAt
  have hGa : AnalyticAt ℝ (fun x : ℝ => (G x).re) v₀ := by
    have h1 : AnalyticAt ℂ G (Complex.ofRealCLM v₀) :=
      hGd.analyticAt (Metric.ball_mem_nhds _ (half_pos hc))
    exact (Complex.reCLM.analyticAt _).comp
      ((h1.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt v₀))
  have hmem : ∀ x ∈ Set.Ioo (v₀ - c / 2) (v₀ + c / 2),
      (x : ℂ) ∈ Metric.ball (v₀ : ℂ) (c / 2) := fun x hx => by
    rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hd : ∀ x ∈ Set.Ioo (v₀ - c / 2) (v₀ + c / 2),
      HasDerivAt (fun x : ℝ => (μ (Set.Iic x)).toReal - (G x).re) 0 x := fun x hx => by
    have h1 := (hF x).sub ((hG _ (hmem x hx)).real_of_complex)
    rwa [sub_self] at h1
  have hv₀ : v₀ ∈ Set.Ioo (v₀ - c / 2) (v₀ + c / 2) :=
    ⟨by linarith, by linarith⟩
  refine (hGa.add (analyticAt_const
    (v := (μ (Set.Iic v₀)).toReal - (G v₀).re))).congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hv₀] with x hx
  have h2 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).deriv) hx hv₀
  simp only [Pi.add_apply]
  linarith

/-- The characteristic function of `Z - Y` is bounded by `e^{-|θ|/8}` for every law `Y`,
§9.3 [ss:density:3]. -/
theorem edgeProfile_charFun {Z : ProbabilityMeasure ℝ} (hZ : IsShiftLaw Z)
    (Y : ProbabilityMeasure ℝ) (θ : ℝ) :
    ‖charFun (((Z : Measure ℝ).prod (Y : Measure ℝ)).map fun p => p.1 - p.2) θ‖ ≤
      Real.exp (-(|θ| / 8)) := by
  have h1 : charFun (((Z : Measure ℝ).prod (Y : Measure ℝ)).map fun p => p.1 - p.2) θ =
      charFun (Z : Measure ℝ) θ * charFun (Y : Measure ℝ) (-θ) := by
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_apply_real,
      charFun_apply_real, ← integral_prod_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only []
    rw [← Complex.exp_add]
    exact congrArg Complex.exp (by push_cast; ring)
  rw [h1, norm_mul, ← shiftLaw_charFun hZ θ]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one _)

/-- The function `ρ` is real analytic, §9 [density]. -/
theorem edgeProfile_analytic {Z : ProbabilityMeasure ℝ} (hZ : IsShiftLaw Z)
    (Y : ProbabilityMeasure ℝ) : AnalyticOnNhd ℝ (edgeProfile Z Y) Set.univ := by
  have : IsProbabilityMeasure (((Z : Measure ℝ).prod (Y : Measure ℝ)).map fun p => p.1 - p.2) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have h1 := analytic_of_charFun
    (μ := ((Z : Measure ℝ).prod (Y : Measure ℝ)).map fun p => p.1 - p.2)
    (C := 1) (c := 1 / 8) (by norm_num) (fun θ => by
      rw [one_mul, show 1 / 8 * |θ| = |θ| / 8 by ring]
      exact edgeProfile_charFun hZ Y θ)
  rw [density_profile_eq]
  exact analyticOnNhd_const.mul h1

/-- The function `ρ` is constant on no interval, by analyticity and its two limits. -/
private lemma density_not_flat {Z : ProbabilityMeasure ℝ} (hZ : IsShiftLaw Z)
    (Y : ProbabilityMeasure ℝ) {x y : ℝ} (hlt : x < y)
    (hxy : edgeProfile Z Y x = edgeProfile Z Y y) : False := by
  obtain ⟨hm, -, h0, h1⟩ := edgeProfile_limits Z Y
  have ha : 0 < 1 / (4 * Real.pi) := by positivity
  have hc : ∀ v ∈ Set.Icc x y, edgeProfile Z Y v = edgeProfile Z Y x := fun v hv =>
    le_antisymm ((hm hv.2).trans hxy.symm.le) (hm hv.1)
  have hev : edgeProfile Z Y =ᶠ[𝓝 ((x + y) / 2)] fun _ => edgeProfile Z Y x := by
    filter_upwards [Icc_mem_nhds (show x < (x + y) / 2 by linarith)
      (show (x + y) / 2 < y by linarith)] with v hv using hc v hv
  have hall := (edgeProfile_analytic hZ Y).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := edgeProfile Z Y x)) isPreconnected_univ
    (Set.mem_univ ((x + y) / 2)) hev
  have h2 : edgeProfile Z Y = fun _ => edgeProfile Z Y x := funext fun v => hall (Set.mem_univ v)
  rw [h2] at h0 h1
  have e0 := tendsto_nhds_unique h0 tendsto_const_nhds
  have e1 := tendsto_nhds_unique h1 tendsto_const_nhds
  linarith [e0.trans e1.symm]

/-- The function `ρ` is strictly increasing, §9 [density]. -/
theorem edgeProfile_strictMono {Z : ProbabilityMeasure ℝ} (hZ : IsShiftLaw Z)
    (Y : ProbabilityMeasure ℝ) : StrictMono (edgeProfile Z Y) := by
  refine (edgeProfile_limits Z Y).1.strictMono_of_injective fun x y hxy => ?_
  rcases lt_trichotomy x y with h | h | h
  · exact (density_not_flat hZ Y h hxy).elim
  · exact h
  · exact (density_not_flat hZ Y h hxy.symm).elim

end AndersonEdge
