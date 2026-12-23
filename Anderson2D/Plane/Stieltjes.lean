module

public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.VectorMeasure.Prod

/-!
# Stieltjes inversion for complex measures on the line

The variation of a complex measure is finite; the Cauchy kernel is an approximate identity on
bounded continuous functions; a finite complex measure on `ℝ` is determined by its Stieltjes
transform on both half-planes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ComplexConjugate BoundedContinuousFunction

noncomputable section

namespace Anderson2D

/-- The variation of a complex measure is a finite measure. -/
theorem ComplexMeasure.isFiniteMeasure_variation {X : Type*} [MeasurableSpace X]
    (ν : ComplexMeasure X) : IsFiniteMeasure ν.variation := by
  have h : ν.variation ≤ (ComplexMeasure.re ν).totalVariation +
      (ComplexMeasure.im ν).totalVariation := by
    apply VectorMeasure.variation_le_of_forall_eNorm_le
    intro E _
    calc ‖ν E‖ₑ = ENNReal.ofReal ‖ν E‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (‖(ν E).re‖ + ‖(ν E).im‖) := ENNReal.ofReal_le_ofReal (by
          simpa [Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im (ν E))
      _ = ‖(ν E).re‖ₑ + ‖(ν E).im‖ₑ := by
          rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
      _ ≤ _ := by
          rw [FunLike.coe_add, Pi.add_apply]
          exact add_le_add ((ComplexMeasure.re ν).eNorm_le_totalVariation E)
            ((ComplexMeasure.im ν).eNorm_le_totalVariation E)
  exact isFiniteMeasure_of_le _ h

attribute [instance] ComplexMeasure.isFiniteMeasure_variation

/-- The Cauchy density is nonnegative. -/
private theorem cauchyPDFReal_nonneg' (E : ℝ) (γ : ℝ≥0) (v : ℝ) : 0 ≤ cauchyPDFReal E γ v := by
  rw [cauchyPDFReal_def]; positivity

/-- `|(P_γ * φ)(E)| ≤ sup |φ|`. -/
theorem norm_integral_cauchyPDFReal_mul_le (φ : ℝ →ᵇ ℂ) (E : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    ‖∫ v, (cauchyPDFReal E γ v : ℂ) * φ v‖ ≤ ‖φ‖ := by
  have hi : Integrable (fun v => cauchyPDFReal E γ v * ‖φ‖) :=
    (integrable_cauchyPDFReal E).mul_const _
  calc ‖∫ v, (cauchyPDFReal E γ v : ℂ) * φ v‖ ≤ ∫ v, cauchyPDFReal E γ v * ‖φ‖ := by
        refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun v => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cauchyPDFReal_nonneg' E γ v)]
        exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm v) (cauchyPDFReal_nonneg' E γ v)
    _ = ‖φ‖ := by rw [integral_mul_const, integral_cauchyPDFReal_eq_one E hγ, one_mul]

/-- The substitution `v = E + γu` in `∫ P_γ(v − E) φ(v) dv`. -/
private theorem integral_cauchyPDFReal_mul_eq (φ : ℝ → ℂ) (E : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    ∫ v, (cauchyPDFReal E γ v : ℂ) * φ v =
      ∫ u, (cauchyPDFReal 0 1 u : ℂ) * φ (E + γ * u) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hγ)
  set g : ℝ → ℂ := fun v => (cauchyPDFReal E γ v : ℂ) * φ v
  have h1 : ∫ u, g (E + γ * u) = (γ : ℝ)⁻¹ • ∫ v, g v := by
    rw [Measure.integral_comp_mul_left (fun w => g (E + w)) (γ : ℝ),
      integral_add_left_eq_self (fun w => g w) E, abs_of_pos (inv_pos.2 hγ')]
  have h2 : ∫ v, g v = ∫ u, (γ : ℝ) • g (E + γ * u) := by
    rw [integral_smul, h1, smul_smul, mul_inv_cancel₀ hγ'.ne', one_smul]
  rw [h2]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [g, cauchyPDFReal_def, Complex.real_smul]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hγc : ((γ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hγ'.ne'
  field_simp
  rw [show ((E : ℂ) + ((γ : ℝ) : ℂ) * (u : ℂ) - (E : ℂ)) ^ 2 + ((γ : ℝ) : ℂ) ^ 2 =
      ((γ : ℝ) : ℂ) ^ 2 * (((u : ℂ) - 0) ^ 2 + 1) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hγc)

/-- The Poisson (Cauchy) kernel is an approximate identity on bounded continuous
tests: `(P_γ * φ)(E) → φ(E)` as `γ → 0⁺`. -/
theorem tendsto_integral_cauchyPDFReal_mul (φ : ℝ →ᵇ ℂ) (E : ℝ) :
    Tendsto (fun γ : ℝ≥0 => ∫ v, (cauchyPDFReal E γ v : ℂ) * φ v) (𝓝[>] 0) (𝓝 (φ E)) := by
  have hev : (fun γ : ℝ≥0 => ∫ u, (cauchyPDFReal 0 1 u : ℂ) * φ (E + γ * u)) =ᶠ[𝓝[>] 0]
      (fun γ : ℝ≥0 => ∫ v, (cauchyPDFReal E γ v : ℂ) * φ v) := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact (integral_cauchyPDFReal_mul_eq φ E (ne_of_gt hγ)).symm
  refine Tendsto.congr' hev ?_
  have hlim : ∫ u, (cauchyPDFReal 0 1 u : ℂ) * φ E = φ E := by
    rw [integral_mul_const, integral_complex_ofReal,
      integral_cauchyPDFReal_eq_one 0 one_ne_zero]
    simp
  have hmeas : ∀ γ : ℝ≥0, AEStronglyMeasurable
      (fun u => (cauchyPDFReal 0 1 u : ℂ) * φ (E + γ * u)) := fun γ =>
    (Complex.continuous_ofReal.measurable.comp
      (measurable_cauchyPDFReal 0 1)).aestronglyMeasurable.mul
      (φ.continuous.comp (by fun_prop)).aestronglyMeasurable
  have h := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[>] (0 : ℝ≥0)) (μ := volume)
    (F := fun (γ : ℝ≥0) u => (cauchyPDFReal 0 1 u : ℂ) * φ (E + γ * u))
    (f := fun u => (cauchyPDFReal 0 1 u : ℂ) * φ E)
    (fun u => cauchyPDFReal 0 1 u * ‖φ‖)
    (Eventually.of_forall hmeas)
    (Eventually.of_forall fun γ => Eventually.of_forall fun u => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cauchyPDFReal_nonneg' 0 1 u)]
      exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (cauchyPDFReal_nonneg' 0 1 u))
    ((integrable_cauchyPDFReal 0).mul_const _)
    (Eventually.of_forall fun u => by
      have hc : Continuous fun γ : ℝ≥0 => φ (E + γ * u) := φ.continuous.comp (by fun_prop)
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simp only [NNReal.coe_zero, zero_mul, add_zero] at this
      exact tendsto_const_nhds.mul this)
  rwa [hlim] at h

/-- A bounded continuous function is integrable for the variation of a complex measure. -/
private theorem integrable_of_continuous_of_bound (ν : ComplexMeasure ℝ) {f : ℝ → ℂ}
    (hf : Continuous f) (C : ℝ) (hC : ∀ v, ‖f v‖ ≤ C) : Integrable f ν.variation :=
  (BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC).integrable ν.variation

/-- `|(v − z)⁻¹| ≤ 1/|Im z|` for real `v`. -/
private theorem norm_inv_sub_le {z : ℂ} (hz : z.im ≠ 0) (v : ℝ) :
    ‖((v : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
  have h1 : |z.im| ≤ ‖(v : ℂ) - z‖ := by
    have := Complex.abs_im_le_norm ((v : ℂ) - z)
    simpa using this
  rw [norm_inv]
  exact inv_anti₀ (abs_pos.2 hz) h1

/-- `v − z ≠ 0` for real `v` and nonreal `z`. -/
private theorem sub_ne_zero_of_im {z : ℂ} (hz : z.im ≠ 0) (v : ℝ) : (v : ℂ) - z ≠ 0 := by
  intro h
  apply hz
  simpa using congrArg Complex.im h

/-- The Stieltjes integrand `(v − z)⁻¹` is integrable for nonreal `z`. -/
private theorem integrable_inv_sub (ν : ComplexMeasure ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun v : ℝ => ((v : ℂ) - z)⁻¹) ν.variation :=
  integrable_of_continuous_of_bound ν
    ((Complex.continuous_ofReal.sub continuous_const).inv₀ (sub_ne_zero_of_im hz))
    _ (norm_inv_sub_le hz)

/-- A complex constant factor on the right comes out of the integral. -/
private theorem integral_mul_const_of_integrable {X : Type*} [MeasurableSpace X]
    (ν : ComplexMeasure X) {f : X → ℂ} (hf : Integrable f ν.variation) (c : ℂ) :
    ν.integral (fun v => f v * c) (ContinuousLinearMap.mul ℝ ℂ) =
      ν.integral f (ContinuousLinearMap.mul ℝ ℂ) * c := by
  let C : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).flip c
  have h1 := VectorMeasure.continuousLinearMap_apply_integral (μ := ν) (C := C)
    (B := ContinuousLinearMap.mul ℝ ℂ) hf
  have h2 := VectorMeasure.integral_continuousLinearMap_comp (μ := ν) (C := C)
    (B := ContinuousLinearMap.mul ℝ ℂ) hf
  have h3 : (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ C) ∘L (ContinuousLinearMap.mul ℝ ℂ) =
      (ContinuousLinearMap.mul ℝ ℂ) ∘L C := by
    ext x y
    simp [C]
    ring
  have h4 : C (ν.integral f (ContinuousLinearMap.mul ℝ ℂ)) =
      ν.integral f (ContinuousLinearMap.mul ℝ ℂ) * c := rfl
  rw [← h4, h1, h3, ← h2]
  rfl

/-- `(F(E+iγ) − F(E−iγ))/(2πi) = ∫ P_γ(v − E) dν(v)`. -/
theorem ComplexMeasure.integral_cauchyPDFReal (ν : ComplexMeasure ℝ) (E : ℝ) {γ : ℝ≥0}
    (hγ : γ ≠ 0) :
    ν.integral (fun v : ℝ => (cauchyPDFReal E γ v : ℂ)) (ContinuousLinearMap.mul ℝ ℂ) =
      (ν.integral (fun v : ℝ => ((v : ℂ) - ((E : ℂ) + (γ : ℝ) * Complex.I))⁻¹)
          (ContinuousLinearMap.mul ℝ ℂ) -
        ν.integral (fun v : ℝ => ((v : ℂ) - ((E : ℂ) - (γ : ℝ) * Complex.I))⁻¹)
          (ContinuousLinearMap.mul ℝ ℂ)) / (2 * Real.pi * Complex.I) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hγ)
  have hp : ((E : ℂ) + (γ : ℝ) * Complex.I).im ≠ 0 := by simp [hγ'.ne']
  have hm : ((E : ℂ) - (γ : ℝ) * Complex.I).im ≠ 0 := by simp [hγ'.ne']
  have hpt : (fun v : ℝ => (cauchyPDFReal E γ v : ℂ)) = fun v : ℝ =>
      (((v : ℂ) - ((E : ℂ) + (γ : ℝ) * Complex.I))⁻¹ -
        ((v : ℂ) - ((E : ℂ) - (γ : ℝ) * Complex.I))⁻¹) * (2 * Real.pi * Complex.I)⁻¹ := by
    funext v
    have h1 := sub_ne_zero_of_im hp v
    have h2 := sub_ne_zero_of_im hm v
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hd : ((v : ℂ) - E) ^ 2 + ((γ : ℝ) : ℂ) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < (v - E) ^ 2 + (γ : ℝ) ^ 2 := by positivity
      exact_mod_cast this.ne'
    rw [cauchyPDFReal_def]
    push_cast
    field_simp
    ring_nf
    rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    ring
  have hi : Integrable (fun v : ℝ => ((v : ℂ) - ((E : ℂ) + (γ : ℝ) * Complex.I))⁻¹ -
      ((v : ℂ) - ((E : ℂ) - (γ : ℝ) * Complex.I))⁻¹) ν.variation :=
    (integrable_inv_sub ν hp).sub (integrable_inv_sub ν hm)
  rw [hpt, integral_mul_const_of_integrable ν hi,
    VectorMeasure.integral_fun_sub (integrable_inv_sub ν hp) (integrable_inv_sub ν hm),
    div_eq_mul_inv]

/-- `P_γ(b − a) = P_γ(a − b)`. -/
private theorem cauchyPDFReal_comm (a : ℝ) (γ : ℝ≥0) (b : ℝ) :
    cauchyPDFReal a γ b = cauchyPDFReal b γ a := by
  rw [cauchyPDFReal_def, cauchyPDFReal_def, ← neg_sub, neg_sq]

/-- `(a, b) ↦ P_γ(b − a)` is continuous for `γ ≠ 0`. -/
private theorem continuous_cauchyPDFReal_uncurry {γ : ℝ≥0} (hγ : γ ≠ 0) :
    Continuous (fun p : ℝ × ℝ => cauchyPDFReal p.1 γ p.2) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hγ)
  change Continuous (fun p : ℝ × ℝ => Real.pi⁻¹ * γ * ((p.2 - p.1) ^ 2 + (γ : ℝ) ^ 2)⁻¹)
  have hc : Continuous (fun p : ℝ × ℝ => (p.2 - p.1) ^ 2 + (γ : ℝ) ^ 2) := by fun_prop
  exact continuous_const.mul (hc.inv₀ fun p =>
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hγ' 2)).ne')

/-- `b ↦ P_γ(b − a)` is continuous for `γ ≠ 0`. -/
private theorem continuous_cauchyPDFReal {γ : ℝ≥0} (hγ : γ ≠ 0) (a : ℝ) :
    Continuous (cauchyPDFReal a γ) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hγ)
  change Continuous (fun v : ℝ => Real.pi⁻¹ * γ * ((v - a) ^ 2 + (γ : ℝ) ^ 2)⁻¹)
  have hc : Continuous (fun v : ℝ => (v - a) ^ 2 + (γ : ℝ) ^ 2) := by fun_prop
  exact continuous_const.mul (hc.inv₀ fun v =>
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hγ' 2)).ne')

/-- `P_γ ≤ 1/(πγ)`. -/
private theorem cauchyPDFReal_le {γ : ℝ≥0} (hγ : γ ≠ 0) (a b : ℝ) :
    cauchyPDFReal a γ b ≤ Real.pi⁻¹ * γ * ((γ : ℝ) ^ 2)⁻¹ := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hγ)
  rw [cauchyPDFReal_def]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by positivity)
  nlinarith [sq_nonneg (b - a)]

/-- Fubini step: `∫ (P_γ * φ) dν = ∫ φ(E) (∫ P_γ(v − E) dν(v)) dE`. -/
theorem ComplexMeasure.integral_conv_cauchyPDFReal (ν : ComplexMeasure ℝ) (φ : ℝ →ᵇ ℂ)
    {γ : ℝ≥0} (hγ : γ ≠ 0) :
    ν.integral (fun v : ℝ => ∫ E, (cauchyPDFReal v γ E : ℂ) * φ E)
        (ContinuousLinearMap.mul ℝ ℂ) =
      ∫ E, φ E * ν.integral (fun v : ℝ => (cauchyPDFReal E γ v : ℂ))
        (ContinuousLinearMap.mul ℝ ℂ) := by
  -- the finite measure `ρ = (1 + E²)⁻¹ dE` carries the `E`-integrals
  let w : ℝ → ℝ≥0 := fun E => Real.toNNReal ((1 + E ^ 2)⁻¹)
  have hw_meas : Measurable w := (by fun_prop : Measurable fun E : ℝ => (1 + E ^ 2)⁻¹).real_toNNReal
  have hw : ∀ E, ((w E : ℝ) : ℝ) = (1 + E ^ 2)⁻¹ := fun E => Real.coe_toNNReal _ (by positivity)
  have hw1 : ∀ E, (w E : ℝ) * (1 + E ^ 2) = 1 := fun E => by
    rw [hw]; exact inv_mul_cancel₀ (by positivity)
  let ρ : Measure ℝ := volume.withDensity fun E => ((w E : ℝ≥0) : ENNReal)
  have hρ : IsFiniteMeasure ρ :=
    isFiniteMeasure_withDensity_ofReal integrable_inv_one_add_sq.2
  let ρs : SignedMeasure ℝ := ρ.toSignedMeasure
  have : IsFiniteMeasure ρs.variation := by
    rw [Measure.variation_toSignedMeasure]; infer_instance
  have hconv : ∀ g : ℝ → ℂ, ρs.integral g (ContinuousLinearMap.lsmul ℝ ℝ).flip =
      ∫ E, (w E : ℝ) • g E := fun g => by
    rw [VectorMeasure.integral_toSignedMeasure, integral_withDensity_eq_integral_smul hw_meas]
    rfl
  let F : ℝ → ℝ → ℂ := fun v E => (cauchyPDFReal v γ E : ℂ) * φ E * ((1 + E ^ 2 : ℝ) : ℂ)
  have hF : ∀ v E, (w E : ℝ) • F v E = (cauchyPDFReal v γ E : ℂ) * φ E := fun v E => by
    simp only [F, Complex.real_smul]
    rw [show ((w E : ℝ) : ℂ) * ((cauchyPDFReal v γ E : ℂ) * φ E * ((1 + E ^ 2 : ℝ) : ℂ)) =
      (((w E : ℝ) * (1 + E ^ 2) : ℝ) : ℂ) * ((cauchyPDFReal v γ E : ℂ) * φ E) by push_cast; ring,
      hw1]
    simp
  have hcont : Continuous (Function.uncurry F) := by
    have := continuous_cauchyPDFReal_uncurry hγ
    simp only [F, Function.uncurry_def]
    exact ((Complex.continuous_ofReal.comp this).mul (φ.continuous.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp (by fun_prop))
  have hint : Integrable (Function.uncurry F) (ν.variation.prod ρs.variation) := by
    rw [Measure.variation_toSignedMeasure]
    refine (integrable_prod_iff hcont.aestronglyMeasurable).2 ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [Function.uncurry_apply_pair]
      rw [integrable_withDensity_iff_integrable_smul hw_meas]
      simp_rw [NNReal.smul_def, hF]
      exact (integrable_cauchyPDFReal v).ofReal.mul_bdd φ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun E => φ.norm_coe_le_norm E)
    · refine Integrable.mono' (integrable_const ‖φ‖)
        (hcont.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
        (Eventually.of_forall fun v => ?_)
      simp only [Function.uncurry_apply_pair]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
        integral_withDensity_eq_integral_smul hw_meas]
      have hpt : ∀ E, w E • ‖F v E‖ = cauchyPDFReal v γ E * ‖φ E‖ := fun E => by
        have h := congrArg norm (hF v E)
        rw [norm_smul, NNReal.norm_eq] at h
        rw [NNReal.smul_def, smul_eq_mul, h, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (cauchyPDFReal_nonneg' v γ E)]
      simp_rw [hpt]
      calc ∫ E, cauchyPDFReal v γ E * ‖φ E‖ ≤ ∫ E, cauchyPDFReal v γ E * ‖φ‖ :=
            integral_mono_of_nonneg
              (Eventually.of_forall fun E => mul_nonneg (cauchyPDFReal_nonneg' v γ E)
                (norm_nonneg _))
              ((integrable_cauchyPDFReal v).mul_const _)
              (Eventually.of_forall fun E => mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm E)
                (cauchyPDFReal_nonneg' v γ E))
        _ = ‖φ‖ := by rw [integral_mul_const, integral_cauchyPDFReal_eq_one v hγ, one_mul]
  have hswap := VectorMeasure.integral_integral_swap (μ := ν) (ν := ρs) (f := F)
    (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip) (C := ContinuousLinearMap.mul ℝ ℂ)
    (A := ContinuousLinearMap.mul ℝ ℂ) (D := (ContinuousLinearMap.lsmul ℝ ℝ).flip) hint
    (fun x y z => by simp; ring)
  have hL : (fun v : ℝ => ∫ E, (cauchyPDFReal v γ E : ℂ) * φ E) =
      fun v => ρs.integral (fun E => F v E) (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
    funext v
    rw [hconv]
    simp_rw [hF]
  have hR : ∀ E, ν.integral (fun v => F v E) (ContinuousLinearMap.mul ℝ ℂ) =
      ν.integral (fun v => (cauchyPDFReal E γ v : ℂ)) (ContinuousLinearMap.mul ℝ ℂ) *
        (φ E * ((1 + E ^ 2 : ℝ) : ℂ)) := fun E => by
    have hc : Continuous fun v : ℝ => (cauchyPDFReal E γ v : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_cauchyPDFReal hγ E)
    have hi : Integrable (fun v => (cauchyPDFReal E γ v : ℂ)) ν.variation :=
      integrable_of_continuous_of_bound ν hc _ fun v => by
        rw [Complex.norm_real, Real.norm_of_nonneg (cauchyPDFReal_nonneg' E γ v)]
        exact cauchyPDFReal_le hγ E v
    rw [← integral_mul_const_of_integrable ν hi]
    congr 1
    funext v
    simp only [F]
    rw [cauchyPDFReal_comm v γ E]
    ring
  rw [hL, hswap, hconv]
  congr 1
  funext E
  rw [hR, Complex.real_smul]
  rw [show ((w E : ℝ) : ℂ) * (ν.integral (fun v => (cauchyPDFReal E γ v : ℂ))
      (ContinuousLinearMap.mul ℝ ℂ) * (φ E * ((1 + E ^ 2 : ℝ) : ℂ))) =
      (((w E : ℝ) * (1 + E ^ 2) : ℝ) : ℂ) * (φ E * ν.integral (fun v => (cauchyPDFReal E γ v : ℂ))
      (ContinuousLinearMap.mul ℝ ℂ)) by push_cast; ring, hw1]
  simp

/-- The approximating functions of a closed set take values in `[0, 1]`. -/
private theorem norm_apprSeq_le {F : Set ℝ} (hF : IsClosed F) (n : ℕ) (x : ℝ) :
    ‖((hF.apprSeq n x : ℝ≥0) : ℝ)‖ ≤ 1 := by
  rw [NNReal.norm_eq]
  exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n x

/-- `∫ fₙ dμ → μ(F)` for the approximating functions `fₙ ↓ 1_F` of a closed set `F`. -/
private theorem tendsto_integral_apprSeq (μ : ComplexMeasure ℝ) {F : Set ℝ}
    (hF : IsClosed F) :
    Tendsto (fun n => μ.integral (fun v => (((hF.apprSeq n v : ℝ≥0) : ℝ) : ℂ))
      (ContinuousLinearMap.mul ℝ ℂ)) atTop (𝓝 (μ F)) := by
  have hlim : Tendsto (fun n => μ.integral (fun v => (((hF.apprSeq n v : ℝ≥0) : ℝ) : ℂ))
      (ContinuousLinearMap.mul ℝ ℂ)) atTop
      (𝓝 (μ.integral (F.indicator fun _ => (1 : ℂ)) (ContinuousLinearMap.mul ℝ ℂ))) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp
        (hF.apprSeq n).continuous)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n => Eventually.of_forall fun v => by
        rw [Complex.norm_real]
        exact norm_apprSeq_le hF n v)
      (Eventually.of_forall fun v => by
        have h1 := tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hF) v
        have h2 := ((Complex.continuous_ofReal.comp NNReal.continuous_coe).tendsto _).comp h1
        have e2 : F.indicator (fun _ => (1 : ℂ)) v =
            (Complex.ofReal ∘ NNReal.toReal) (F.indicator (fun _ => (1 : ℝ≥0)) v) := by
          by_cases hv : v ∈ F <;> simp [hv]
        rw [e2]
        exact h2)
  rw [VectorMeasure.integral_indicator_const (1 : ℂ) hF.measurableSet] at hlim
  simpa using hlim

/-- Complex measures on `ℝ` with equal integrals of every real bounded
continuous function are equal (real-part bridge to the Jordan parts inside). -/
theorem ComplexMeasure.ext_of_integral {ν ν' : ComplexMeasure ℝ}
    (h : ∀ φ : ℝ →ᵇ ℝ, ν.integral (fun v => (φ v : ℂ)) (ContinuousLinearMap.mul ℝ ℂ) =
      ν'.integral (fun v => (φ v : ℂ)) (ContinuousLinearMap.mul ℝ ℂ)) :
    ν = ν' := by
  have hclosed : ∀ F : Set ℝ, IsClosed F → ν F = ν' F := fun F hF =>
    tendsto_nhds_unique ((tendsto_integral_apprSeq ν hF).congr fun n =>
      h (BoundedContinuousFunction.ofNormedAddCommGroup _
        (NNReal.continuous_coe.comp (hF.apprSeq n).continuous) 1 (norm_apprSeq_le hF n)))
      (tendsto_integral_apprSeq ν' hF)
  refine VectorMeasure.ext fun A hA => ?_
  refine MeasurableSpace.induction_on_inter (C := fun A _ => ν A = ν' A)
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    ?_ ?_ ?_ ?_ A hA
  · simp
  · exact fun t ht => hclosed t ht
  · intro t htm ih
    rw [VectorMeasure.of_compl htm, VectorMeasure.of_compl htm, ih, hclosed _ isClosed_univ]
  · intro f hd hfm ih
    rw [VectorMeasure.of_disjoint_iUnion hfm hd, VectorMeasure.of_disjoint_iUnion hfm hd]
    exact tsum_congr ih

/-- Stieltjes inversion from both half-planes. -/
theorem ComplexMeasure.ext_of_stieltjes {ν ν' : ComplexMeasure ℝ}
    (h : ∀ z : ℂ, z.im ≠ 0 →
      ν.integral (fun v : ℝ => ((v : ℂ) - z)⁻¹) (ContinuousLinearMap.mul ℝ ℂ) =
        ν'.integral (fun v : ℝ => ((v : ℂ) - z)⁻¹) (ContinuousLinearMap.mul ℝ ℂ)) :
    ν = ν' := by
  have hker : ∀ {γ : ℝ≥0}, γ ≠ 0 → ∀ E : ℝ,
      ν.integral (fun v : ℝ => (cauchyPDFReal E γ v : ℂ)) (ContinuousLinearMap.mul ℝ ℂ) =
        ν'.integral (fun v : ℝ => (cauchyPDFReal E γ v : ℂ)) (ContinuousLinearMap.mul ℝ ℂ) := by
    intro γ hγ E
    have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hγ)
    rw [ComplexMeasure.integral_cauchyPDFReal ν E hγ, ComplexMeasure.integral_cauchyPDFReal ν' E hγ,
      h _ (by simp [hγ'.ne']), h _ (by simp [hγ'.ne'])]
  have hφ : ∀ φ : ℝ →ᵇ ℂ, ν.integral (fun v => φ v) (ContinuousLinearMap.mul ℝ ℂ) =
      ν'.integral (fun v => φ v) (ContinuousLinearMap.mul ℝ ℂ) := by
    intro φ
    have hg : ∀ γ : ℝ≥0, γ ≠ 0 →
        ν.integral (fun v : ℝ => ∫ E, (cauchyPDFReal v γ E : ℂ) * φ E)
          (ContinuousLinearMap.mul ℝ ℂ) =
        ν'.integral (fun v : ℝ => ∫ E, (cauchyPDFReal v γ E : ℂ) * φ E)
          (ContinuousLinearMap.mul ℝ ℂ) := by
      intro γ hγ
      rw [ComplexMeasure.integral_conv_cauchyPDFReal ν φ hγ,
        ComplexMeasure.integral_conv_cauchyPDFReal ν' φ hγ]
      simp only [hker hγ]
    have hlim : ∀ μ : ComplexMeasure ℝ, Tendsto (fun γ : ℝ≥0 =>
        μ.integral (fun v : ℝ => ∫ E, (cauchyPDFReal v γ E : ℂ) * φ E)
          (ContinuousLinearMap.mul ℝ ℂ)) (𝓝[>] 0)
        (𝓝 (μ.integral (fun v => φ v) (ContinuousLinearMap.mul ℝ ℂ))) := by
      intro μ
      refine VectorMeasure.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖φ‖) ?_ ?_
        (integrable_const _) (Eventually.of_forall fun v => tendsto_integral_cauchyPDFReal_mul φ v)
      · filter_upwards [self_mem_nhdsWithin] with γ hγ
        have hc : Continuous (Function.uncurry fun v E : ℝ => (cauchyPDFReal v γ E : ℂ) * φ E) :=
          (Complex.continuous_ofReal.comp (continuous_cauchyPDFReal_uncurry (ne_of_gt hγ))).mul
            (φ.continuous.comp continuous_snd)
        exact (hc.stronglyMeasurable.integral_prod_right (ν := volume)).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with γ hγ
        exact Eventually.of_forall fun v => norm_integral_cauchyPDFReal_mul_le φ v (ne_of_gt hγ)
    have hev : ∀ᶠ γ in 𝓝[>] (0 : ℝ≥0),
        ν.integral (fun v : ℝ => ∫ E, (cauchyPDFReal v γ E : ℂ) * φ E)
          (ContinuousLinearMap.mul ℝ ℂ) =
        ν'.integral (fun v : ℝ => ∫ E, (cauchyPDFReal v γ E : ℂ) * φ E)
          (ContinuousLinearMap.mul ℝ ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with γ hγ
      exact hg γ (ne_of_gt hγ)
    exact tendsto_nhds_unique ((hlim ν).congr' hev) (hlim ν')
  refine ComplexMeasure.ext_of_integral fun φ => ?_
  exact hφ (BoundedContinuousFunction.ofNormedAddCommGroup (fun v => (φ v : ℂ))
    (Complex.continuous_ofReal.comp φ.continuous) ‖φ‖
    fun v => by rw [Complex.norm_real]; exact φ.norm_coe_le_norm v)

end Anderson2D
