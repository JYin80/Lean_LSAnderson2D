module

public import Anderson2D.Scatter.Copies
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The Cayley image of the Cauchy law, §37.2.2

Under the full Cauchy law of scale `β`, the phase `z = (y + iβ)/(y − iβ)` is uniform on the unit
circle; hence `μ = 𝖤γ = 0`, `𝖤|γ|^2 = 1/ϖ` and `𝖤|γ|^4 = (1 + |b|^2)/ϖ^3` for `|b| < 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Transmission

/-- The angle `θ(y) = π − 2 arctan(y/β)` of the phase: `e^{iθ(y)} = (y + iβ)/(y − iβ)`. -/
private theorem haar_exp_angle {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    Complex.exp (((Real.pi - 2 * Real.arctan (y / β) : ℝ) : ℂ) * Complex.I) =
      closePhase β y := by
  set t := y / β with ht
  have hy : y = β * t := by rw [ht]; field_simp
  have hc2 : Real.cos (Real.arctan t) ^ 2 = 1 / (1 + t ^ 2) := Real.cos_sq_arctan t
  have hcpos : 0 < Real.cos (Real.arctan t) := Real.cos_arctan_pos t
  have hs : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
    have h := Real.tan_arctan t
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hcpos.ne'] at h
    exact h
  have h1t : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hcos : Real.cos (Real.pi - 2 * Real.arctan t) = (t ^ 2 - 1) / (1 + t ^ 2) := by
    rw [Real.cos_pi_sub, Real.cos_two_mul, hc2]
    field_simp
    ring
  have hsin : Real.sin (Real.pi - 2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
    rw [Real.sin_pi_sub, Real.sin_two_mul, hs]
    have : 2 * (t * Real.cos (Real.arctan t)) * Real.cos (Real.arctan t) =
        2 * t * Real.cos (Real.arctan t) ^ 2 := by ring
    rw [this, hc2]
    field_simp
  have hne : ((y : ℂ) - β * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin, closePhase,
    eq_div_iff hne, hy]
  have h1t' : (1 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1t.ne'
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `θ(y) = π − 2 arctan(y/β)` maps `ℝ` onto `(0, 2π)`. -/
private theorem haar_image_angle {β : ℝ} (hβ : 0 < β) :
    (fun y : ℝ => Real.pi - 2 * Real.arctan (y / β)) '' Set.univ =
      Set.Ioo 0 (2 * Real.pi) := by
  ext θ
  simp only [Set.image_univ, Set.mem_range, Set.mem_Ioo]
  constructor
  · rintro ⟨y, rfl⟩
    have h1 := Real.arctan_lt_pi_div_two (y / β)
    have h2 := Real.neg_pi_div_two_lt_arctan (y / β)
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨β * Real.tan ((Real.pi - θ) / 2), ?_⟩
    have hb : β * Real.tan ((Real.pi - θ) / 2) / β = Real.tan ((Real.pi - θ) / 2) := by
      field_simp
    rw [hb, Real.arctan_tan (by linarith) (by linarith)]
    ring

/-- The derivative of `θ(y) = π − 2 arctan(y/β)`. -/
private theorem haar_hasDerivAt_angle {β : ℝ} (y : ℝ) :
    HasDerivAt (fun y : ℝ => Real.pi - 2 * Real.arctan (y / β))
      (-(2 * (1 / (1 + (y / β) ^ 2) * (1 / β)))) y := by
  have h := ((Real.hasDerivAt_arctan (y / β)).comp y ((hasDerivAt_id y).div_const β)).const_mul 2
  simpa using (h.const_sub Real.pi)

/-- `θ(y) = π − 2 arctan(y/β)` is injective. -/
private theorem haar_injective_angle {β : ℝ} (hβ : 0 < β) :
    Function.Injective (fun y : ℝ => Real.pi - 2 * Real.arctan (y / β)) := by
  intro y₁ y₂ h
  have h' : Real.arctan (y₁ / β) = Real.arctan (y₂ / β) := by
    simp only at h
    linarith
  have := Real.arctan_injective h'
  field_simp at this
  exact this

/-- The Cauchy density is `|θ'(y)|/(2π)`. -/
private theorem haar_density_angle {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    cauchyPDFReal 0 β.toNNReal y =
      (2 * Real.pi)⁻¹ * |-(2 * (1 / (1 + (y / β) ^ 2) * (1 / β)))| := by
  rw [cauchyPDFReal_def, Real.coe_toNNReal _ hβ.le, abs_neg, abs_of_pos (by positivity)]
  field_simp
  ring

/-- Under the Cauchy law of scale `β > 0`, the phase `z = (y + iβ)/(y − iβ)` is uniform on the unit
circle, for every integrand `f` on `ℂ` (Section 37.2.2). -/
theorem haar_closePhase_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℝ} (hβ : 0 < β) (f : ℂ → E) :
    ∫ y, f (closePhase β y) ∂(cauchyMeasure 0 β.toNNReal) =
      (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (θ * Complex.I)) := by
  have hβ0 : β.toNNReal ≠ 0 := by simpa using hβ
  rw [cauchyMeasure_of_scale_ne_zero 0 hβ0,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
    ← haar_image_angle hβ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun y _ => (haar_hasDerivAt_angle y).hasDerivWithinAt)
      (haar_injective_angle hβ).injOn,
    Measure.restrict_univ, ← integral_smul]
  congr 1
  ext y
  rw [smul_smul, haar_exp_angle hβ, cauchyPDF,
    ENNReal.toReal_ofReal (cauchyPDF_pos 0 hβ0 y).le, haar_density_angle hβ]

/-- A Haar average as a contour integral: if `G(z) = z H(z)` on `|z| = 1`, then
`∫₀^{2π} G(e^{iθ}) dθ = i⁻¹ ∮_{|z|=1} H(z) dz`. -/
private theorem haar_circle {G H : ℂ → ℂ} (h : ∀ z : ℂ, ‖z‖ = 1 → G z = z * H z) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), G (Complex.exp (θ * Complex.I)) =
      Complex.I⁻¹ * ∮ z in C(0, 1), H z := by
  have hc : (∮ z in C(0, 1), H z) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), G (Complex.exp (θ * Complex.I)) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    congr 1
    ext θ
    rw [deriv_circleMap, circleMap_zero, h _ (Complex.norm_exp_ofReal_mul_I θ)]
    simp only [Complex.ofReal_one, one_mul, smul_eq_mul]
    ring
  rw [hc, ← mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, one_mul]

/-- `1 − bz ≠ 0` on the closed unit disc when `|b| < 1`. -/
private theorem haar_one_sub_ne {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - b * z ≠ 0 := by
  intro h
  have h1 : b * z = 1 := by linear_combination -h
  have : ‖b * z‖ < 1 := by
    rw [norm_mul]
    calc ‖b‖ * ‖z‖ ≤ ‖b‖ * 1 := by gcongr
      _ < 1 := by simpa using hb
  rw [h1, norm_one] at this
  exact lt_irrefl _ this

/-- The open set `{z : 1 − bz ≠ 0}`. -/
private theorem haar_isOpen (b : ℂ) : IsOpen {z : ℂ | 1 - b * z ≠ 0} :=
  isOpen_ne_fun (continuous_const.sub (continuous_const.mul continuous_id)) continuous_const

/-- `|γ|^2 = z/((1 − bz)(z − b̄))` on `|z| = 1`. -/
private theorem haar_normSq_gamma {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) :
    ((‖closeGamma b z‖ ^ 2 : ℝ) : ℂ) = z / ((1 - b * z) * (z - (starRingEnd ℂ) b)) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  have hd : 1 - b * z ≠ 0 := haar_one_sub_ne hb hz.le
  have hd' : z - (starRingEnd ℂ) b ≠ 0 := by
    intro h
    have : z = (starRingEnd ℂ) b := by linear_combination h
    rw [this, Complex.norm_conj] at hz
    linarith
  have hzc : (starRingEnd ℂ) z = z⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [Complex.mul_conj', hz]
    simp
  push_cast
  rw [← Complex.mul_conj', closeGamma, map_div₀, map_sub, map_one, map_mul, hzc]
  field_simp

/-- The Haar mean of `γ` vanishes. -/
private theorem haar_gamma_mean {b : ℂ} (hb : ‖b‖ < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), closeGamma b (Complex.exp (θ * Complex.I)) = 0 := by
  have hcirc := haar_circle (G := closeGamma b) (H := fun z => (z - 0)⁻¹ • closeGamma b z)
    (fun z hz => by
      have hz0 : z ≠ 0 := by
        intro h
        rw [h, norm_zero] at hz
        exact zero_ne_one hz
      simp only [sub_zero, smul_eq_mul]
      field_simp)
  have hd : DifferentiableOn ℂ (closeGamma b) (Metric.closedBall 0 1) := by
    refine DifferentiableOn.div differentiableOn_id
      ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id))
      (fun z hz => haar_one_sub_ne hb ?_)
    simpa using hz
  rw [hcirc, hd.circleIntegral_sub_inv_smul (by simp)]
  simp [closeGamma]

/-- `∫₀^{2π} |γ(e^{iθ})|^2 dθ = 2π/ϖ`. -/
private theorem haar_gamma_sq {b : ℂ} (hb : ‖b‖ < 1) :
    ((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖closeGamma b (Complex.exp (θ * Complex.I))‖ ^ 2 : ℝ) : ℂ)
      = 2 * Real.pi / (1 - ‖b‖ ^ 2 : ℝ) := by
  rw [← intervalIntegral.integral_ofReal]
  have hcirc := haar_circle (G := fun z => ((‖closeGamma b z‖ ^ 2 : ℝ) : ℂ))
    (H := fun z => (z - (starRingEnd ℂ) b)⁻¹ • (1 - b * z)⁻¹)
    (fun z hz => by
      have hz0 : z ≠ 0 := by
        intro h
        rw [h, norm_zero] at hz
        exact zero_ne_one hz
      rw [haar_normSq_gamma hb hz, smul_eq_mul]
      field_simp)
  have hd : DifferentiableOn ℂ (fun z : ℂ => (1 - b * z)⁻¹) (Metric.closedBall 0 1) := by
    refine DifferentiableOn.inv
      ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id))
      (fun z hz => haar_one_sub_ne hb ?_)
    simpa using hz
  have hw : (starRingEnd ℂ) b ∈ Metric.ball (0 : ℂ) 1 := by simpa using hb
  rw [hcirc, hd.circleIntegral_sub_inv_smul hw, smul_eq_mul, Complex.mul_conj']
  have hϖ : (1 - ‖b‖ ^ 2 : ℝ) ≠ 0 := by
    have : ‖b‖ ^ 2 < 1 := by
      have h0 := norm_nonneg b
      nlinarith
    linarith
  have hϖ' : (1 - (‖b‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hϖ
  push_cast
  field_simp

/-- `d/dw [w/(1 − bw)^2] = (1 + bw)/(1 − bw)^3`. -/
private theorem haar_deriv_k {b w : ℂ} (hw : 1 - b * w ≠ 0) :
    deriv (fun z : ℂ => z / (1 - b * z) ^ 2) w = (1 + b * w) / (1 - b * w) ^ 3 := by
  have h := (hasDerivAt_id w).div
    (((hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).const_mul b)).pow 2)
    (pow_ne_zero 2 hw)
  have e : deriv (fun z : ℂ => z / (1 - b * z) ^ 2) w = _ := h.deriv
  rw [e]
  simp only [id, Pi.sub_apply, Pi.pow_apply]
  field_simp
  ring

/-- `∫₀^{2π} |γ(e^{iθ})|^4 dθ = 2π(1 + |b|^2)/ϖ^3`. -/
private theorem haar_gamma_four {b : ℂ} (hb : ‖b‖ < 1) :
    ((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖closeGamma b (Complex.exp (θ * Complex.I))‖ ^ 4 : ℝ) : ℂ)
      = 2 * Real.pi * (1 + ‖b‖ ^ 2 : ℝ) / (1 - ‖b‖ ^ 2 : ℝ) ^ 3 := by
  rw [← intervalIntegral.integral_ofReal]
  have hcirc := haar_circle (G := fun z => ((‖closeGamma b z‖ ^ 4 : ℝ) : ℂ))
    (H := fun z => ((z - (starRingEnd ℂ) b) ^ 2)⁻¹ • (z / (1 - b * z) ^ 2))
    (fun z hz => by
      have hz0 : z ≠ 0 := by
        intro h
        rw [h, norm_zero] at hz
        exact zero_ne_one hz
      have h4 : ((‖closeGamma b z‖ ^ 4 : ℝ) : ℂ) = ((‖closeGamma b z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
        push_cast
        ring
      rw [h4, haar_normSq_gamma hb hz, smul_eq_mul]
      field_simp)
  have hdU : DifferentiableOn ℂ (fun z : ℂ => z / (1 - b * z) ^ 2) {z : ℂ | 1 - b * z ≠ 0} :=
    DifferentiableOn.div differentiableOn_id
      (((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)).pow 2)
      (fun z hz => pow_ne_zero 2 hz)
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ {z : ℂ | 1 - b * z ≠ 0} := by
    intro z hz
    exact haar_one_sub_ne hb (by simpa using hz)
  have hw : (starRingEnd ℂ) b ∈ Metric.ball (0 : ℂ) 1 := by simpa using hb
  have hcf := two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    (haar_isOpen b) hsub hdU hw
  have hint : (∮ z in C(0, 1), ((z - (starRingEnd ℂ) b) ^ 2)⁻¹ • (z / (1 - b * z) ^ 2)) =
      (2 * Real.pi * Complex.I) * deriv (fun z : ℂ => z / (1 - b * z) ^ 2) ((starRingEnd ℂ) b) := by
    rw [← hcf, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by simp [Real.pi_ne_zero]), one_mul]
  rw [hcirc, hint, haar_deriv_k (haar_one_sub_ne hb (by simpa using hb.le)),
    Complex.mul_conj']
  have hϖ : (1 - ‖b‖ ^ 2 : ℝ) ≠ 0 := by
    have : ‖b‖ ^ 2 < 1 := by
      have h0 := norm_nonneg b
      nlinarith
    linarith
  have hϖ' : (1 - (‖b‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hϖ
  push_cast
  field_simp

/-- The full Cauchy law (`Λ = ∞`): `z` is Haar distributed and `μ = 0` for `|b| < 1`. -/
theorem closeMean_cauchy {β : ℝ} (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ < 1) :
    closeMean (cauchyMeasure 0 β.toNNReal) β b = 0 := by
  unfold closeMean
  split_ifs
  · rfl
  · rw [haar_closePhase_integral hβ, haar_gamma_mean hb, smul_zero]

/-- Under the full Cauchy law, `𝖤|γ|^2 = 1/ϖ` for `|b| < 1`. -/
theorem cauchy_gamma_sq {β : ℝ} (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ < 1) :
    ∫ y, ‖closeGamma b (closePhase β y)‖ ^ 2 ∂(cauchyMeasure 0 β.toNNReal) =
      1 / closeAperture b := by
  rw [haar_closePhase_integral hβ (fun z => ‖closeGamma b z‖ ^ 2), smul_eq_mul, closeAperture]
  apply Complex.ofReal_injective
  have hϖ : (1 - ‖b‖ ^ 2 : ℝ) ≠ 0 := by
    have : ‖b‖ ^ 2 < 1 := by
      have h0 := norm_nonneg b
      nlinarith
    linarith
  push_cast
  rw [haar_gamma_sq hb]
  have hϖ' : (1 - (‖b‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hϖ
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- Under the full Cauchy law, `𝖤|γ|^4 = (1 + |b|^2)/ϖ^3` for `|b| < 1`. -/
theorem cauchy_gamma_four {β : ℝ} (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ < 1) :
    ∫ y, ‖closeGamma b (closePhase β y)‖ ^ 4 ∂(cauchyMeasure 0 β.toNNReal) =
      (1 + ‖b‖ ^ 2) / closeAperture b ^ 3 := by
  rw [haar_closePhase_integral hβ (fun z => ‖closeGamma b z‖ ^ 4), smul_eq_mul, closeAperture]
  apply Complex.ofReal_injective
  have hϖ : (1 - ‖b‖ ^ 2 : ℝ) ≠ 0 := by
    have : ‖b‖ ^ 2 < 1 := by
      have h0 := norm_nonneg b
      nlinarith
    linarith
  push_cast
  rw [haar_gamma_four hb]
  have hϖ' : (1 - (‖b‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hϖ
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

end Anderson2D.Transmission
