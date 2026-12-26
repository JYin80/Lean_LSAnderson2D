module

public import AndersonEdge.Chart.Form
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration

/-!
# The density of a flow under the conditional law

§39.1 [inw:33.1]: `X' = aX + sZ`, the law of `X'` for a fixed `X`, the logarithmic derivative (39.1)
[eq:L44] of its density along a flow, and the change of measure for one square. The set on which the
derivative is bounded is a condition on the output `X'`.
-/

@[expose] public section

open MeasureTheory Matrix Anderson2D.Grid
open AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

variable {κ : Type} [Fintype κ]

/-- The law of `X' = aX + sZ` for a fixed `X` and a standard Gaussian vector `Z`, §39.1
[inw:33.1]. -/
def condLaw (a s : ℝ) (X : κ → ℝ) : Measure (κ → ℝ) := (stdGauss κ).map fun Z => a • X + s • Z

/-- The vector `Z' = −sX + aZ = (aX' − X)/s`, which is independent of `X'`, §39.1 [inw:33.1]. -/
def backNoise (a s : ℝ) (X Y : κ → ℝ) : κ → ℝ := s⁻¹ • (a • Y - X)

variable [DecidableEq κ]

/-- What §39.1 [inw:33.1] reads of a flow `Φ` with the field `b` on an inner domain, for the times
`|t| ≤ ρ`: (29.4) [eq:P29], the bound `Λ` of the field, of its Gaussian divergence and of its
Lipschitz constant along a path, the group law, injectivity, and the density `exp ∫ L_b` for the
standard Gaussian law. -/
structure FlowOk (ρ Λ : ℝ) (Dom : Set (κ → ℝ)) (b : (κ → ℝ) → κ → ℝ) (Φ : ℝ → (κ → ℝ) → κ → ℝ) :
    Prop where
  /-- The inner domain is measurable. -/
  meas_dom : MeasurableSet Dom
  /-- The field is measurable. -/
  meas_field : Measurable b
  /-- The flow is jointly measurable. -/
  meas_flow : Measurable fun p : ℝ × (κ → ℝ) => Φ p.1 p.2
  /-- The start of the flow. -/
  start : ∀ w ∈ Dom, Φ 0 w = w
  /-- The equation of the flow and the bounds of the field and of its Gaussian divergence. -/
  flow : ∀ w ∈ Dom, ∀ t : ℝ, |t| ≤ ρ → HasDerivAt (fun r => Φ r w) (b (Φ t w)) t ∧
    vlen (b (Φ t w)) ≤ Λ ∧ DifferentiableAt ℝ b (Φ t w) ∧ |gaussDiv b (Φ t w)| ≤ Λ
  /-- The Lipschitz bound of the field along a path. -/
  lip : ∀ w ∈ Dom, ∀ r t : ℝ, |r| ≤ ρ → |t| ≤ ρ → vlen (b (Φ t w) - b (Φ r w)) ≤ Λ * |t - r|
  /-- The group law. -/
  group : ∀ w ∈ Dom, ∀ r t : ℝ, |r| + |t| ≤ ρ → Φ t (Φ r w) = Φ (r + t) w
  /-- The flow maps are one-to-one and change the Gaussian law with density `exp ∫ L_b`. -/
  density : ∀ t : ℝ, |t| ≤ ρ → Set.InjOn (Φ t) Dom ∧ ∀ A ⊆ Dom, MeasurableSet A →
    stdGauss κ (Φ t '' A) = ∫⁻ X in A, ENNReal.ofReal
      (Real.exp (∫ r in (0 : ℝ)..t, gaussDiv b (Φ r X))) ∂stdGauss κ

/-- The integrand (39.1) [eq:L44]: `L_b(Y) − (a/s)Z'·b(Y) + (1 − s^{−2})v·b(Y)` with the start `Y₀`,
`v = Y − Y₀`, and `Z'` at the start. -/
def logRate (a s : ℝ) (b : (κ → ℝ) → κ → ℝ) (X Y₀ Y : κ → ℝ) : ℝ :=
  gaussDiv b Y - a / s * (backNoise a s X Y₀ ⬝ᵥ b Y) + (1 - (s ^ 2)⁻¹) * ((Y - Y₀) ⬝ᵥ b Y)

/-- The outputs at which `|Z'·b_z| ≤ W` for all `|z| ≤ ρ`, §39.1 [inw:33.1]. -/
def goodOut (a s ρ W : ℝ) (Dom : Set (κ → ℝ)) (b : (κ → ℝ) → κ → ℝ) (Φ : ℝ → (κ → ℝ) → κ → ℝ)
    (X : κ → ℝ) : Set (κ → ℝ) :=
  {Y | Y ∈ Dom ∧ ∀ t : ℝ, |t| ≤ ρ → |backNoise a s X Y ⬝ᵥ b (Φ t Y)| ≤ W}

/-- The bound of the logarithm of the density for the times `|t| ≤ ρ`, after (39.1) [eq:L44]. -/
def rateBd (s ρ Λ W : ℝ) : ℝ := ρ * (Λ + W / s + ρ * Λ ^ 2 / s ^ 2)

variable {ρ Λ a s : ℝ} {Dom : Set (κ → ℝ)} {b : (κ → ℝ) → κ → ℝ} {Φ : ℝ → (κ → ℝ) → κ → ℝ}

/-! ### The density of the law of `X'` for a fixed `X`, §39.1 [inw:33.1] -/

omit [DecidableEq κ] in
/-- A product of probability measures with densities has the product density. -/
private lemma flowRate_pi_density (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : κ → ℝ → ENNReal)
    (hf : ∀ i, Measurable (f i)) [∀ i, SigmaFinite (μ.withDensity (f i))] :
    Measure.pi (fun i => μ.withDensity (f i)) =
      (Measure.pi fun _ : κ => μ).withDensity fun Y => ∏ i, f i (Y i) := by
  refine Measure.pi_eq fun S hS => ?_
  have hpi : MeasurableSet (Set.univ.pi S) := MeasurableSet.univ_pi hS
  have hg : ∀ i, Measurable ((S i).indicator (f i)) := fun i => (hf i).indicator (hS i)
  have key : (Set.univ.pi S).indicator (fun Y : κ → ℝ => ∏ i, f i (Y i)) =
      fun Y => ∏ i, (S i).indicator (f i) (Y i) := by
    funext Y
    by_cases hY : Y ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hY]
      exact Finset.prod_congr rfl fun i _ => by rw [Set.indicator_of_mem (hY i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hY]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hY
      obtain ⟨i, hi⟩ := hY
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)]
  have hind : ProbabilityTheory.iIndepFun (fun i (Y : κ → ℝ) => (S i).indicator (f i) (Y i))
      (Measure.pi fun _ : κ => μ) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : κ => μ) fun i => (hg i).aemeasurable
  rw [withDensity_apply _ hpi, ← lintegral_indicator hpi, key,
    ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
      fun i => (hg i).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hS i), ← lintegral_indicator (hS i)]
  exact (measurePreserving_eval (fun _ : κ => μ) i).lintegral_comp (hg i)

/-- The law of `m + sz` for a standard Gaussian `z` has the density
`exp (y²/2 − (y − m)²/(2s²) − log s)` with respect to the law of `z`. -/
private lemma flowRate_one {s : ℝ} (hs : 0 < s) (m : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).map (fun z => m + s * z) =
      (ProbabilityTheory.gaussianReal 0 1).withDensity fun y =>
        ENNReal.ofReal (Real.exp (y ^ 2 / 2 - (y - m) ^ 2 / (2 * s ^ 2) - Real.log s)) := by
  have h1 : (ProbabilityTheory.gaussianReal 0 1).map (fun z => m + s * z) =
      ProbabilityTheory.gaussianReal m (.mk (s ^ 2) (sq_nonneg s)) := by
    have h2 : (fun z => m + s * z) = (fun z => m + z) ∘ fun z => s * z := rfl
    rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop),
      ProbabilityTheory.gaussianReal_map_const_mul, ProbabilityTheory.gaussianReal_map_const_add,
      mul_zero, zero_add, mul_one]
  have hv : (NNReal.mk (s ^ 2) (sq_nonneg s)) ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_inj]
    exact (pow_pos hs 2).ne'
  rw [h1, ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv,
    ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (ProbabilityTheory.measurable_gaussianPDF _ _) (by fun_prop)]
  refine congrArg _ (funext fun y => ?_)
  rw [Pi.mul_apply, ProbabilityTheory.gaussianPDF_def, ProbabilityTheory.gaussianPDF_def,
    ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
    ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
  refine congrArg _ ?_
  have h3 : √(2 * Real.pi * s ^ 2) = √(2 * Real.pi) * s := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  have h4 : Real.exp (y ^ 2 / 2 - (y - m) ^ 2 / (2 * s ^ 2) - Real.log s) =
      Real.exp (y ^ 2 / 2) * Real.exp (-(y - m) ^ 2 / (2 * s ^ 2)) * s⁻¹ := by
    rw [Real.exp_sub, Real.exp_log hs, div_eq_mul_inv, ← Real.exp_add]
    ring_nf
  have h5 : Real.exp (-(y - 0) ^ 2 / (2 * 1)) * Real.exp (y ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, Real.exp_eq_one_iff]
    ring
  simp only [NNReal.coe_mk, NNReal.coe_one]
  rw [h3, h4, mul_one (2 * Real.pi), mul_inv]
  linear_combination (-(√(2 * Real.pi))⁻¹ * s⁻¹ * Real.exp (-(y - m) ^ 2 / (2 * s ^ 2))) * h5

omit [DecidableEq κ] in
/-- The law of `X'` for a fixed `X` has the density
`exp ∑ (Y_v²/2 − (Y_v − aX_v)²/(2s²) − log s)` with respect to the standard Gaussian law. -/
private lemma flowRate_law (a : ℝ) {s : ℝ} (hs : 0 < s) (X : κ → ℝ) :
    condLaw a s X = (stdGauss κ).withDensity fun Y => ENNReal.ofReal (Real.exp
      (∑ i, (Y i ^ 2 / 2 - (Y i - a * X i) ^ 2 / (2 * s ^ 2) - Real.log s))) := by
  have hp : ∀ i, IsProbabilityMeasure
      ((ProbabilityTheory.gaussianReal 0 1).map fun z => a * X i + s * z) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have h1 : (fun Z : κ → ℝ => a • X + s • Z) = fun Z i => a * X i + s * Z i := by
    funext Z i
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hσ : ∀ i, SigmaFinite ((ProbabilityTheory.gaussianReal 0 1).withDensity fun y =>
      ENNReal.ofReal (Real.exp (y ^ 2 / 2 - (y - a * X i) ^ 2 / (2 * s ^ 2) - Real.log s))) :=
    fun i => by rw [← flowRate_one hs]; infer_instance
  unfold condLaw stdGauss
  rw [h1, Measure.pi_map_pi (f := fun i z => a * X i + s * z) (fun i => by fun_prop)]
  simp only [flowRate_one hs]
  rw [flowRate_pi_density _ (fun i y => ENNReal.ofReal (Real.exp
    (y ^ 2 / 2 - (y - a * X i) ^ 2 / (2 * s ^ 2) - Real.log s))) fun i => by fun_prop]
  refine congrArg _ (funext fun Y => ?_)
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]

/-! ### The flow, the field and its divergence along a path, (29.4) [eq:P29] -/

omit [DecidableEq κ] in
private lemma flowRate_coord_le (v : κ → ℝ) (i : κ) : |v i| ≤ vlen v := by
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

/-- The field is continuous along a path. -/
private lemma flowRate_field_cont (h : FlowOk ρ Λ Dom b Φ) {Y : κ → ℝ} (hY : Y ∈ Dom) (i : κ) :
    ContinuousOn (fun r => b (Φ r Y) i) (Set.Icc (-ρ) ρ) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := Λ.toNNReal) fun t ht r hr => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq]
  refine ((flowRate_coord_le (b (Φ t Y) - b (Φ r Y)) i).trans
    (h.lip Y hY r t (abs_le.2 hr) (abs_le.2 ht))).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Λ) (abs_nonneg _)

/-- The coordinates of the flow are continuous along a path. -/
private lemma flowRate_path_cont (h : FlowOk ρ Λ Dom b Φ) {Y : κ → ℝ} (hY : Y ∈ Dom) (i : κ) :
    ContinuousOn (fun r => Φ r Y i) (Set.Icc (-ρ) ρ) := fun r hr =>
  ((hasDerivAt_pi.1 (h.flow Y hY r (abs_le.2 hr)).1) i).continuousAt.continuousWithinAt

/-- The Gaussian divergence of a measurable field is measurable. -/
private lemma flowRate_div_meas (hb : Measurable b) : Measurable (gaussDiv b) := by
  unfold gaussDiv
  refine Finset.measurable_sum _ fun i _ => Measurable.sub ?_ ?_
  · exact (measurable_pi_apply i).comp (measurable_fderiv_apply_const ℝ b (Pi.single i 1))
  · exact (measurable_pi_apply i).mul ((measurable_pi_apply i).comp hb)

/-- The integral of the divergence along a path is measurable in the start. -/
private lemma flowRate_int_meas (h : FlowOk ρ Λ Dom b Φ) (t : ℝ) :
    Measurable fun Y => ∫ r in (0 : ℝ)..t, gaussDiv b (Φ r Y) := by
  have h1 : Measurable fun p : (κ → ℝ) × ℝ => gaussDiv b (Φ p.2 p.1) :=
    (flowRate_div_meas h.meas_field).comp (h.meas_flow.comp measurable_swap)
  unfold intervalIntegral
  have h2 := h1.stronglyMeasurable
  exact (h2.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 t))).measurable.sub
    (h2.integral_prod_right' (ν := volume.restrict (Set.Ioc t 0))).measurable

/-- The times between `0` and `t`. -/
private lemma flowRate_time {t r : ℝ} (ht : |t| ≤ ρ) (hr : r ∈ Set.uIcc 0 t) : |r| ≤ ρ := by
  have h1 := Set.abs_sub_left_of_mem_uIcc hr
  rw [sub_zero, sub_zero] at h1
  exact h1.trans ht

/-- The change of variables of the field `density` for integrals. -/
private lemma flowRate_image (h : FlowOk ρ Λ Dom b Φ) {t : ℝ} (ht : |t| ≤ ρ) {A : Set (κ → ℝ)}
    (hA : A ⊆ Dom) (hAm : MeasurableSet A) {g : (κ → ℝ) → ENNReal} (hg : Measurable g) :
    ∫⁻ Y in Φ t '' A, g Y ∂stdGauss κ = ∫⁻ Y in A, ENNReal.ofReal
      (Real.exp (∫ r in (0 : ℝ)..t, gaussDiv b (Φ r Y))) * g (Φ t Y) ∂stdGauss κ := by
  obtain ⟨hinj, hden⟩ := h.density t ht
  have hΦ : Measurable (Φ t) := h.meas_flow.comp measurable_prodMk_left
  have hJ : Measurable fun Y => ENNReal.ofReal
      (Real.exp (∫ r in (0 : ℝ)..t, gaussDiv b (Φ r Y))) :=
    (Real.measurable_exp.comp (flowRate_int_meas h t)).ennreal_ofReal
  have h1 : (stdGauss κ).restrict (Φ t '' A) = (((stdGauss κ).restrict A).withDensity
      fun Y => ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..t, gaussDiv b (Φ r Y)))).map (Φ t) := by
    refine Measure.ext fun B hB => ?_
    have h2 : MeasurableSet (Φ t ⁻¹' B ∩ A) := (hΦ hB).inter hAm
    rw [Measure.restrict_apply hB, Measure.map_apply hΦ hB, withDensity_apply _ (hΦ hB),
      Measure.restrict_restrict (hΦ hB), ← hden _ (Set.inter_subset_right.trans hA) h2,
      Set.image_preimage_inter]
  have h2 := lintegral_withDensity_eq_lintegral_mul ((stdGauss κ).restrict A) hJ (hg.comp hΦ)
  simp only [Function.comp_apply, Pi.mul_apply] at h2
  rw [h1, lintegral_map hg hΦ, h2]

/-- Along a path the logarithm of the density of `X'`, with the integral of the divergence added,
changes by the integral of (39.1) [eq:L44]. -/
private lemma flowRate_log (h : FlowOk ρ Λ Dom b Φ) (has : a ^ 2 + s ^ 2 = 1) (hs : 0 < s)
    (X : κ → ℝ) {t : ℝ} (ht : |t| ≤ ρ) {Y : κ → ℝ} (hY : Y ∈ Dom) :
    (∫ r in (0 : ℝ)..t, gaussDiv b (Φ r Y)) +
        ∑ i, (Φ t Y i ^ 2 / 2 - (Φ t Y i - a * X i) ^ 2 / (2 * s ^ 2) - Real.log s) =
      (∑ i, (Y i ^ 2 / 2 - (Y i - a * X i) ^ 2 / (2 * s ^ 2) - Real.log s)) +
        ∫ r in (0 : ℝ)..t, logRate a s b X Y (Φ r Y) := by
  have hsub : Set.uIcc 0 t ⊆ Set.Icc (-ρ) ρ := fun r hr => abs_le.1 (flowRate_time ht hr)
  -- the derivative of the logarithm of the density
  have hd : ∀ r ∈ Set.uIcc 0 t, HasDerivAt
      (fun r => ∑ i, (Φ r Y i ^ 2 / 2 - (Φ r Y i - a * X i) ^ 2 / (2 * s ^ 2) - Real.log s))
      (∑ i, (Φ r Y i - (Φ r Y i - a * X i) / s ^ 2) * b (Φ r Y) i) r := by
    intro r hr
    have h1 := hasDerivAt_pi.1 (h.flow Y hY r (flowRate_time ht hr)).1
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h2 := ((((h1 i).pow 2).div_const 2).sub
      ((((h1 i).sub_const (a * X i)).pow 2).div_const (2 * s ^ 2))).sub_const (Real.log s)
    refine h2.congr_deriv ?_
    field_simp
    ring
  have hc : ContinuousOn (fun r => ∑ i, (Φ r Y i - (Φ r Y i - a * X i) / s ^ 2) * b (Φ r Y) i)
      (Set.uIcc 0 t) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    have h1 := (flowRate_path_cont h hY i).mono hsub
    exact (h1.sub ((h1.sub continuousOn_const).div_const _)).mul
      ((flowRate_field_cont h hY i).mono hsub)
  have hL : IntervalIntegrable (fun r => gaussDiv b (Φ r Y)) volume 0 t := by
    have h1 : Measurable fun r => gaussDiv b (Φ r Y) :=
      (flowRate_div_meas h.meas_field).comp (h.meas_flow.comp measurable_prodMk_right)
    refine (intervalIntegrable_const (c := Λ)).mono_fun' h1.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun r hr => ?_)
    exact (h.flow Y hY r (flowRate_time ht (Set.uIoc_subset_uIcc hr))).2.2.2
  have hrate : ∀ r, logRate a s b X Y (Φ r Y) =
      gaussDiv b (Φ r Y) + ∑ i, (Φ r Y i - (Φ r Y i - a * X i) / s ^ 2) * b (Φ r Y) i := by
    intro r
    unfold logRate backNoise dotProduct
    rw [sub_add, sub_eq_add_neg, add_right_inj, neg_sub, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : a ^ 2 = 1 - s ^ 2 := by linarith
    field_simp
    linear_combination (-(Y i * b (Φ r Y) i)) * h1
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  simp only [h.start Y hY] at h3
  simp only [hrate]
  rw [intervalIntegral.integral_add hL hc.intervalIntegrable, h3]
  ring

/-- **(39.1) [eq:L44]**: under the law of `X'` for a fixed `X` the flow maps have the density
`exp ∫ logRate`. -/
theorem cond_flow_density (h : FlowOk ρ Λ Dom b Φ) (has : a ^ 2 + s ^ 2 = 1) (hs : 0 < s)
    (X : κ → ℝ) {t : ℝ} (ht : |t| ≤ ρ) {A : Set (κ → ℝ)} (hA : A ⊆ Dom) (hAm : MeasurableSet A) :
    condLaw a s X (Φ t '' A) = ∫⁻ Y in A, ENNReal.ofReal
      (Real.exp (∫ r in (0 : ℝ)..t, logRate a s b X Y (Φ r Y))) ∂condLaw a s X := by
  have hG : Measurable fun Y : κ → ℝ => ENNReal.ofReal (Real.exp
      (∑ i, (Y i ^ 2 / 2 - (Y i - a * X i) ^ 2 / (2 * s ^ 2) - Real.log s))) := by fun_prop
  have him : MeasurableSet (Φ t '' A) :=
    hAm.image_of_measurable_injOn (h.meas_flow.comp measurable_prodMk_left)
      ((h.density t ht).1.mono hA)
  rw [flowRate_law a hs X, withDensity_apply _ him, flowRate_image h ht hA hAm hG,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ hG _ hAm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setLIntegral_congr_fun hAm fun Y hY => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add, flowRate_log h has hs X ht (hA hY)]

/-- The set of good outputs is measurable jointly in `X` and `X'`, §39.1 [inw:33.1]. -/
theorem goodOut_meas (h : FlowOk ρ Λ Dom b Φ) (a s W : ℝ) :
    MeasurableSet {p : (κ → ℝ) × (κ → ℝ) | p.2 ∈ goodOut a s ρ W Dom b Φ p.1} := by
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (-ρ) ρ)
  have h1 : {p : (κ → ℝ) × (κ → ℝ) | p.2 ∈ goodOut a s ρ W Dom b Φ p.1} =
      Prod.snd ⁻¹' Dom ∩ ⋂ t ∈ T, {p | |backNoise a s p.1 p.2 ⬝ᵥ b (Φ t p.2)| ≤ W} := by
    ext p
    simp only [goodOut, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    refine and_congr_right fun hp => ⟨fun h2 t _ => h2 t (abs_le.2 t.property), fun h2 t ht => ?_⟩
    have h3 : Continuous fun t : Set.Icc (-ρ) ρ =>
        |backNoise a s p.1 p.2 ⬝ᵥ b (Φ (t : ℝ) p.2)| := by
      unfold dotProduct
      exact continuous_abs.comp (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (flowRate_field_cont h hp i).domRestrict)
    have h4 : closure T ⊆ {t | |backNoise a s p.1 p.2 ⬝ᵥ b (Φ (t : ℝ) p.2)| ≤ W} :=
      (isClosed_le h3 continuous_const).closure_subset_iff.2 h2
    exact h4 (hTd ⟨t, abs_le.1 ht⟩)
  rw [h1]
  refine (measurable_snd h.meas_dom).inter (MeasurableSet.biInter hTc fun t _ => ?_)
  have h2 : Measurable fun p : (κ → ℝ) × (κ → ℝ) => b (Φ (t : ℝ) p.2) :=
    h.meas_field.comp (h.meas_flow.comp (measurable_const.prodMk measurable_snd))
  refine measurableSet_le (continuous_abs.measurable.comp ?_) measurable_const
  unfold backNoise dotProduct
  refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ ((measurable_pi_apply i).comp h2)
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  fun_prop

/-- The change of measure on one square, read at the output, §39.1 [inw:33.1]: a set of good
outputs is at most `exp rateBd` times as likely as its image under a flow map. -/
theorem cond_flow_move (h : FlowOk ρ Λ Dom b Φ) (has : a ^ 2 + s ^ 2 = 1) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    {W : ℝ} (hW : 0 ≤ W) (X : κ → ℝ) {t : ℝ} (ht : |t| ≤ ρ) {A : Set (κ → ℝ)}
    (hA : A ⊆ goodOut a s ρ W Dom b Φ X) (hAm : MeasurableSet A) :
    condLaw a s X A ≤ ENNReal.ofReal (Real.exp (rateBd s ρ Λ W)) * condLaw a s X (Φ t '' A) := by
  have hρ : 0 ≤ ρ := (abs_nonneg t).trans ht
  have hs1 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
  have ha1 : |a| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg s])
  rw [cond_flow_density h has hs X ht (fun y hy => (hA hy).1) hAm]
  have hcs : ∀ v w : κ → ℝ, |v ⬝ᵥ w| ≤ vlen v * vlen w := by
    intro v w
    unfold vlen dotProduct
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  -- the path moves by at most `ρΛ`
  have hmove : ∀ Y ∈ Dom, ∀ r : ℝ, |r| ≤ ρ → vlen (Φ r Y - Y) ≤ ρ * Λ := by
    intro Y hY r hr
    obtain ⟨v, hv⟩ : ∃ v, v = Φ r Y - Y := ⟨_, rfl⟩
    have h0 : 0 ≤ vlen v := Real.sqrt_nonneg _
    have hd : ∀ r' ∈ Set.Icc (-ρ) ρ, HasDerivWithinAt (fun r => v ⬝ᵥ Φ r Y) (v ⬝ᵥ b (Φ r' Y))
        (Set.Icc (-ρ) ρ) r' := by
      intro r' hr'
      have h1 := (h.flow Y hY r' (abs_le.2 hr')).1
      rw [hasDerivAt_pi] at h1
      unfold dotProduct
      exact (HasDerivAt.fun_sum fun i _ => (h1 i).const_mul (v i)).hasDerivWithinAt
    have h1 := (convex_Icc (-ρ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := vlen v * Λ) hd (fun r' hr' => (hcs _ _).trans (mul_le_mul_of_nonneg_left
        (h.flow Y hY r' (abs_le.2 hr')).2.1 h0)) (abs_le.1 (show |(0 : ℝ)| ≤ ρ by simpa using hρ))
      (abs_le.1 hr)
    rw [h.start Y hY, ← dotProduct_sub, ← hv, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h1
    have h2 : v ⬝ᵥ v = vlen v ^ 2 := by
      unfold vlen dotProduct
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [h2, abs_of_nonneg (sq_nonneg _)] at h1
    rw [← hv]
    rcases h0.eq_or_lt with h3 | h3
    · rw [← h3]; positivity
    · have h4 : vlen v ≤ Λ * |r| := by nlinarith
      exact h4.trans (by rw [mul_comm]; gcongr)
  have hrate : ∀ Y ∈ A, ∀ r : ℝ, |r| ≤ ρ →
      |logRate a s b X Y (Φ r Y)| ≤ Λ + W / s + ρ * Λ ^ 2 / s ^ 2 := by
    intro Y hY r hr
    obtain ⟨hYD, hYg⟩ := hA hY
    obtain ⟨-, h1, -, h2⟩ := h.flow Y hYD r hr
    unfold logRate
    have h3 : |a / s * (backNoise a s X Y ⬝ᵥ b (Φ r Y))| ≤ W / s := by
      rw [abs_mul, abs_div, abs_of_pos hs, div_mul_eq_mul_div]
      gcongr
      calc |a| * _ ≤ 1 * W := mul_le_mul ha1 (hYg r hr) (abs_nonneg _) zero_le_one
        _ = W := one_mul _
    have h4 : |(1 - (s ^ 2)⁻¹) * ((Φ r Y - Y) ⬝ᵥ b (Φ r Y))| ≤ ρ * Λ ^ 2 / s ^ 2 := by
      have h5 : 1 ≤ (s ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 hs1
      rw [abs_mul, abs_of_nonpos (by linarith), div_eq_inv_mul]
      have h6 : |(Φ r Y - Y) ⬝ᵥ b (Φ r Y)| ≤ ρ * Λ ^ 2 :=
        calc _ ≤ vlen (Φ r Y - Y) * vlen (b (Φ r Y)) := hcs _ _
          _ ≤ (ρ * Λ) * Λ := mul_le_mul (hmove Y hYD r hr) h1 (Real.sqrt_nonneg _) (by positivity)
          _ = _ := by ring
      exact mul_le_mul (by linarith) h6 (abs_nonneg _) (by positivity)
    calc _ ≤ |gaussDiv b (Φ r Y) - a / s * (backNoise a s X Y ⬝ᵥ b (Φ r Y))| + _ := abs_add_le _ _
      _ ≤ (|gaussDiv b (Φ r Y)| + |a / s * (backNoise a s X Y ⬝ᵥ b (Φ r Y))|) + _ := by
          gcongr; exact abs_sub _ _
      _ ≤ _ := by linarith
  have hint : ∀ Y ∈ A, -rateBd s ρ Λ W ≤ ∫ r in (0 : ℝ)..t, logRate a s b X Y (Φ r Y) := by
    intro Y hY
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := fun r => logRate a s b X Y (Φ r Y)) (C := Λ + W / s + ρ * Λ ^ 2 / s ^ 2)
      fun r hr => hrate Y hY r (by
        rw [Set.uIoc, Set.mem_Ioc] at hr
        refine le_trans (abs_le.2 ?_) ht
        rcases le_total 0 t with h0 | h0
        · rw [min_eq_left h0, max_eq_right h0] at hr
          rw [abs_of_nonneg h0]; constructor <;> linarith [hr.1, hr.2]
        · rw [min_eq_right h0, max_eq_left h0] at hr
          rw [abs_of_nonpos h0]; constructor <;> linarith [hr.1, hr.2])
    rw [Real.norm_eq_abs, sub_zero] at h1
    have h2 : (Λ + W / s + ρ * Λ ^ 2 / s ^ 2) * |t| ≤ rateBd s ρ Λ W := by
      unfold rateBd
      rw [mul_comm]
      gcongr
    linarith [(abs_le.1 (h1.trans h2)).1]
  have h1 : ENNReal.ofReal (Real.exp (-rateBd s ρ Λ W)) * condLaw a s X A ≤
      ∫⁻ Y in A, ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..t, logRate a s b X Y (Φ r Y)))
        ∂condLaw a s X := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hAm fun Y hY =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hint Y hY))
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  simp

end AndersonEdge
