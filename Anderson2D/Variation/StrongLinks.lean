module

public import Anderson2D.Variation.FirstVariation
public import Anderson2D.Variation.Closure
public import Anderson2D.Scatter.Angular
public import Anderson2D.Scatter.Haar
public import Anderson2D.Boundary.DeletedArc

/-!
# Strong links, (41.20)–(41.21)

Lower moments of the closing amplitude at a regular mark; in scalar form, a set of shifts of
probability `≳ ϖ/R` on which the closing update has size `≍ R`; and the bridge from an active
copy at an admissible physical state to the scalar form.
-/

@[expose] public section

open MeasureTheory Matrix Complex ComplexConjugate
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary

section Law

open ProbabilityTheory

variable {χ : ℝ → ℝ}

/-- A cutoff takes values in `[0, 1]`. -/
private theorem sl_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
  have habs : χ |y| = χ y := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hχ.1]
  rw [← habs]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have ha : |y| ∈ Set.Ici (0 : ℝ) := abs_nonneg y
  have h2 : |y| + 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; positivity
  constructor
  · have := hχ.2.2.1 ha h2 (by linarith)
    rwa [hχ.2.2.2.2 _ (by rw [abs_of_nonneg h2]; linarith [abs_nonneg y])] at this
  · have := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at this

/-- A cutoff is measurable. -/
private theorem sl_chi_measurable (hχ : IsShiftCutoff χ) : Measurable χ := by
  obtain ⟨K, hK⟩ := hχ.2.1
  exact hK.continuous.measurable

/-- The weight `χ(y/Λ)` is integrable under the Cauchy law. -/
private theorem sl_chi_integrable (hχ : IsShiftCutoff χ) (Λ : ℝ) (b : NNReal) :
    Integrable (fun y => χ (y / Λ)) (cauchyMeasure 0 b) :=
  Integrable.of_bound
    ((sl_chi_measurable hχ).comp (measurable_id.div_const Λ)).aestronglyMeasurable 1
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sl_chi_mem hχ _).1]
      exact (sl_chi_mem hχ _).2)

/-- Integrals under the law (37.3): `∫ f dν = Z⁻¹ ∫ χ(y/Λ) f(y) dCauchy(0, β)`. -/
private theorem sl_law_integral (hχ : IsShiftCutoff χ) (Λ : ℝ) (b : NNReal) (f : ℝ → ℝ) :
    ∫ y, f y ∂(shiftLaw χ Λ b) =
      (∫ y, χ (y / Λ) ∂(cauchyMeasure 0 b))⁻¹ *
        ∫ y, χ (y / Λ) * f y ∂(cauchyMeasure 0 b) := by
  have hm : Measurable fun y : ℝ => ENNReal.ofReal (χ (y / Λ)) :=
    ENNReal.measurable_ofReal.comp ((sl_chi_measurable hχ).comp (measurable_id.div_const Λ))
  have hZ : 0 ≤ ∫ y, χ (y / Λ) ∂(cauchyMeasure 0 b) :=
    integral_nonneg fun y => (sl_chi_mem hχ _).1
  unfold shiftLaw
  simp only
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (sl_chi_integrable hχ Λ b)
      (ae_of_all _ fun y => (sl_chi_mem hχ _).1), ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hZ, smul_eq_mul]
  congr 1
  congr 1
  ext y
  rw [ENNReal.toReal_ofReal (sl_chi_mem hχ _).1, smul_eq_mul]

/-- `∫_{y₁}^{y₂} dy/((y − a)² + b²) = (arctan((y₂ − a)/b) − arctan((y₁ − a)/b))/b`. -/
private theorem sl_lorentz (a : ℝ) {b : ℝ} (hb : 0 < b) (y₁ y₂ : ℝ) :
    ∫ y in y₁..y₂, 1 / ((y - a) ^ 2 + b ^ 2) =
      (Real.arctan ((y₂ - a) / b) - Real.arctan ((y₁ - a) / b)) / b := by
  have hderiv : ∀ y, HasDerivAt (fun y => Real.arctan ((y - a) / b) / b)
      (1 / ((y - a) ^ 2 + b ^ 2)) y := by
    intro y
    have h1 : HasDerivAt (fun y => (y - a) / b) (1 / b) y :=
      ((hasDerivAt_id y).sub_const a).div_const b
    have h2 := ((Real.hasDerivAt_arctan ((y - a) / b)).comp y h1).div_const b
    refine h2.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)]
  · ring
  · apply Continuous.intervalIntegrable
    exact continuous_const.div (by fun_prop) (fun y => by positivity)

/-- The Cauchy mass of `[y₁, y₂]` is `(β/π) ∫_{y₁}^{y₂} dy/(y² + β²)`. -/
private theorem sl_cauchy_Icc {β : ℝ} (hβ : 0 < β) {y₁ y₂ : ℝ} (h : y₁ ≤ y₂) :
    (cauchyMeasure 0 β.toNNReal).real (Set.Icc y₁ y₂) =
      β / Real.pi * ∫ y in y₁..y₂, 1 / ((y - 0) ^ 2 + β ^ 2) := by
  have hβ0 : β.toNNReal ≠ 0 := by simpa using hβ
  rw [measureReal_def, cauchyMeasure_of_scale_ne_zero 0 hβ0,
    withDensity_apply _ measurableSet_Icc]
  simp only [cauchyPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_cauchyPDFReal 0).integrableOn
      (ae_of_all _ fun y => (cauchyPDF_pos 0 hβ0 y).le),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun y _ => (cauchyPDF_pos 0 hβ0 y).le),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
    ← intervalIntegral.integral_const_mul]
  congr 1
  ext y
  rw [cauchyPDFReal_def, Real.coe_toNNReal _ hβ.le]
  field_simp

/-- The Cauchy mass of `|y| > L` is at most `2β/(πL)`, and that of `[-L, L]` is positive. -/
private theorem sl_cauchy_tail {β : ℝ} (hβ : 0 < β) {L : ℝ} (hL : 0 < L) :
    (cauchyMeasure 0 β.toNNReal).real {y | L < |y|} ≤ 2 * β / (Real.pi * L) ∧
      0 < (cauchyMeasure 0 β.toNNReal).real (Set.Icc (-L) L) := by
  have hc : {y : ℝ | L < |y|} = (Set.Icc (-L) L)ᶜ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le]
  have hI : (cauchyMeasure 0 β.toNNReal).real (Set.Icc (-L) L) =
      2 / Real.pi * Real.arctan (L / β) := by
    rw [sl_cauchy_Icc hβ (by linarith), sl_lorentz 0 hβ]
    simp only [sub_zero, neg_div, Real.arctan_neg]
    field_simp
    ring
  have h1 : Real.arctan (L / β) = Real.pi / 2 - Real.arctan (β / L) := by
    rw [← Real.arctan_inv_of_pos (by positivity), inv_div]
  have h2 : Real.arctan (β / L) ≤ β / L := Real.arctan_le_self (by positivity)
  have h3 : 0 < Real.arctan (L / β) := Real.arctan_pos.2 (by positivity)
  refine ⟨?_, by rw [hI]; positivity⟩
  rw [hc, probReal_compl_eq_one_sub measurableSet_Icc, hI, h1]
  have hπ := Real.pi_pos
  rw [show 2 * β / (Real.pi * L) = 2 / Real.pi * (β / L) by field_simp]
  have : 1 - 2 / Real.pi * (Real.pi / 2 - Real.arctan (β / L)) =
      2 / Real.pi * Real.arctan (β / L) := by field_simp; ring
  rw [this]
  gcongr

/-- Under the law (37.3), if `0 ≤ f` and `f ≤ M` on `|y| > Λ/2`, then
`∫ f dν ≥ ∫ f dCauchy − M · Cauchy(|y| > Λ/2)`. -/
private theorem sl_law_ge (hχ : IsShiftCutoff χ) {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ)
    {f : ℝ → ℝ} (hf : Integrable f (cauchyMeasure 0 β.toNNReal)) (hf0 : ∀ y, 0 ≤ f y)
    {M : ℝ} (hM : ∀ y, Λ / 2 < |y| → f y ≤ M) :
    ∫ y, f y ∂(cauchyMeasure 0 β.toNNReal) -
        M * (cauchyMeasure 0 β.toNNReal).real {y | Λ / 2 < |y|} ≤
      ∫ y, f y ∂(shiftLaw χ Λ β.toNNReal) := by
  set C := cauchyMeasure 0 β.toNNReal with hC
  have hT : MeasurableSet {y : ℝ | Λ / 2 < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hchi1 : ∀ y, ¬ (Λ / 2 < |y|) → χ (y / Λ) = 1 := fun y hy =>
    hχ.2.2.2.1 _ (by rw [abs_div, abs_of_pos hΛ, div_le_iff₀ hΛ]; linarith)
  have hmχ : Measurable fun y => χ (y / Λ) :=
    (sl_chi_measurable hχ).comp (measurable_id.div_const Λ)
  have hZ1 : ∫ y, χ (y / Λ) ∂C ≤ 1 := by
    calc ∫ y, χ (y / Λ) ∂C ≤ ∫ _y, (1 : ℝ) ∂C :=
          integral_mono (sl_chi_integrable hχ Λ _) (integrable_const 1)
            (fun y => (sl_chi_mem hχ _).2)
      _ = 1 := by simp
  have hZ0 : 0 < ∫ y, χ (y / Λ) ∂C := by
    have hpos := (sl_cauchy_tail hβ (half_pos hΛ)).2
    rw [← integral_indicator_one measurableSet_Icc] at hpos
    refine lt_of_lt_of_le hpos (integral_mono ((integrable_const 1).indicator measurableSet_Icc)
      (sl_chi_integrable hχ Λ _) fun y => ?_)
    by_cases hy : y ∈ Set.Icc (-(Λ / 2)) (Λ / 2)
    · rw [Set.indicator_of_mem hy, Pi.one_apply, hchi1 y (by rw [not_lt, abs_le]; exact hy)]
    · rw [Set.indicator_of_notMem hy]
      exact (sl_chi_mem hχ _).1
  have hχf : Integrable (fun y => χ (y / Λ) * f y) C :=
    hf.bdd_mul hmχ.aestronglyMeasurable (c := 1) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sl_chi_mem hχ _).1]
      exact (sl_chi_mem hχ _).2)
  have hX0 : 0 ≤ ∫ y, χ (y / Λ) * f y ∂C :=
    integral_nonneg fun y => mul_nonneg (sl_chi_mem hχ _).1 (hf0 y)
  have hX : ∫ y, f y ∂C - M * C.real {y | Λ / 2 < |y|} ≤ ∫ y, χ (y / Λ) * f y ∂C := by
    rw [show M * C.real {y | Λ / 2 < |y|} =
        ∫ y, Set.indicator {y : ℝ | Λ / 2 < |y|} (fun _ => M) y ∂C by
          rw [integral_indicator_const _ hT, smul_eq_mul, mul_comm],
      ← integral_sub hf ((integrable_const M).indicator hT)]
    refine integral_mono (hf.sub ((integrable_const M).indicator hT)) hχf fun y => ?_
    by_cases hy : Λ / 2 < |y|
    · rw [Set.indicator_of_mem (by exact hy)]
      have := mul_nonneg (sl_chi_mem hχ (y / Λ)).1 (hf0 y)
      have := hM y hy
      simp only
      linarith
    · rw [Set.indicator_of_notMem (by exact hy), hchi1 y hy]
      simp
  rw [sl_law_integral hχ Λ _ f]
  calc ∫ y, f y ∂C - M * C.real {y | Λ / 2 < |y|} ≤ ∫ y, χ (y / Λ) * f y ∂C := hX
    _ ≤ (∫ y, χ (y / Λ) ∂C)⁻¹ * ∫ y, χ (y / Λ) * f y ∂C :=
        le_mul_of_one_le_left hX0 ((one_le_inv₀ hZ0).2 hZ1)

end Law

section Gamma

open ProbabilityTheory

/-- `ϖ = 4β(Im G − β|G|²)` at `s = 1 + 2iβG`. -/
private theorem sl_aperture (β : ℝ) (G : ℂ) :
    closeAperture (1 + 2 * Complex.I * β * G) = 4 * β * (G.im - β * ‖G‖ ^ 2) := by
  rw [closeAperture, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- `1 + G(y + iβ) ≠ 0` when `β|G|² < Im G`. -/
private theorem sl_one_add_ne {β : ℝ} {G : ℂ} (hG : β * ‖G‖ ^ 2 < G.im) (y : ℝ) :
    1 + G * (y + β * Complex.I) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im] at h1 h2
  rw [Complex.sq_norm, Complex.normSq_apply] at hG
  have : G.im - β * (G.re * G.re + G.im * G.im) = 0 := by
    linear_combination G.im * h1 - G.re * h2
  linarith

/-- `γ(z(y)) = i(y + iβ)/(2β(1 + G(y + iβ)))` at `s = 1 + 2iβG`. -/
private theorem sl_gamma_eq {β : ℝ} (hβ : 0 < β) {G : ℂ} (hG : β * ‖G‖ ^ 2 < G.im) (y : ℝ) :
    closeGamma (1 + 2 * Complex.I * β * G) (closePhase β y) =
      Complex.I * (y + β * Complex.I) / (2 * β * (1 + G * (y + β * Complex.I))) := by
  have hw : (y : ℂ) - β * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hd := sl_one_add_ne hG y
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have h1 : 1 - (1 + 2 * Complex.I * β * G) * closePhase β y =
      -2 * β * Complex.I * (1 + G * (y + β * Complex.I)) / (y - β * Complex.I) := by
    rw [closePhase, eq_div_iff hw, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hw]
    ring
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  rw [closeGamma, h1, closePhase, div_div_div_cancel_right₀ hw,
    div_eq_div_iff (by simp [hβ', hd, hI]) (by simp [hβ', hd])]
  ring_nf
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring,
    show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; ring]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `‖γ(z(y))‖ = |y + iβ|/(2β|1 + G(y + iβ)|)`. -/
private theorem sl_gamma_norm {β : ℝ} (hβ : 0 < β) {G : ℂ} (hG : β * ‖G‖ ^ 2 < G.im) (y : ℝ) :
    ‖closeGamma (1 + 2 * Complex.I * β * G) (closePhase β y)‖ =
      ‖(y : ℂ) + β * Complex.I‖ / (2 * β * ‖1 + G * (y + β * Complex.I)‖) := by
  rw [sl_gamma_eq hβ hG y, norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]

/-- `|y + iβ|² = y² + β²`. -/
private theorem sl_w_sq (β y : ℝ) : ‖(y : ℂ) + β * Complex.I‖ ^ 2 = y ^ 2 + β ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- On `|y| > Λ/2`, at a regular mark (`Λ|G| ≥ B₀ ≥ 20π`): `|γ|² ≤ 25/(81β²|G|²)`. -/
private theorem sl_gamma_tail {β Λ B₀ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) (hB₀ : 20 * Real.pi ≤ B₀)
    {G : ℂ} (hreg : B₀ ≤ Λ * ‖G‖) (hG : β * ‖G‖ ^ 2 < G.im) {y : ℝ} (hy : Λ / 2 < |y|) :
    ‖closeGamma (1 + 2 * Complex.I * β * G) (closePhase β y)‖ ^ 2 ≤
      25 / (81 * β ^ 2 * ‖G‖ ^ 2) := by
  set m := ‖(y : ℂ) + β * Complex.I‖ with hm
  have hm2 := sl_w_sq β y
  rw [← hm] at hm2
  have hym : |y| ≤ m := by
    have : |y| ^ 2 ≤ m ^ 2 := by rw [sq_abs, hm2]; nlinarith
    exact abs_le_of_sq_le_sq' this (norm_nonneg _) |>.2 |> fun h => by
      nlinarith [abs_nonneg y, norm_nonneg ((y : ℂ) + β * Complex.I)]
  have hπ := Real.pi_gt_three
  have hGm : 10 ≤ ‖G‖ * m := by
    have : Λ / 2 * ‖G‖ ≤ |y| * ‖G‖ := by gcongr
    nlinarith [norm_nonneg G]
  have hGpos : 0 < ‖G‖ := by
    by_contra h
    have : ‖G‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this] at hGm
    linarith
  have hmpos : 0 < m := by
    by_contra h
    have : m = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this] at hGm
    linarith
  have hd : 9 / 10 * (‖G‖ * m) ≤ ‖1 + G * (y + β * Complex.I)‖ := by
    have h := norm_sub_norm_le (G * (y + β * Complex.I)) (-1)
    have e : G * (y + β * Complex.I) - (-1) = 1 + G * (y + β * Complex.I) := by ring
    rw [e, norm_mul, norm_neg, norm_one, ← hm] at h
    linarith
  have hγ : ‖closeGamma (1 + 2 * Complex.I * β * G) (closePhase β y)‖ ≤ 5 / (9 * β * ‖G‖) := by
    rw [sl_gamma_norm hβ hG y, ← hm, div_le_div_iff₀
      (mul_pos (by positivity) (norm_pos_iff.2 (sl_one_add_ne hG y))) (by positivity)]
    nlinarith
  calc ‖closeGamma (1 + 2 * Complex.I * β * G) (closePhase β y)‖ ^ 2
      ≤ (5 / (9 * β * ‖G‖)) ^ 2 := by gcongr
    _ = 25 / (81 * β ^ 2 * ‖G‖ ^ 2) := by field_simp; ring

/-- `y ↦ γ(z(y))` is measurable. -/
private theorem sl_gamma_measurable (b : ℂ) (β : ℝ) :
    Measurable fun y => closeGamma b (closePhase β y) := by
  unfold closeGamma closePhase
  fun_prop

/-- `‖γ(z)‖ ≤ 1/(1 − |b|)` on the unit circle. -/
private theorem sl_gamma_le {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) :
    ‖closeGamma b z‖ ≤ 1 / (1 - ‖b‖) := by
  have h1 : 1 - ‖b‖ ≤ ‖1 - b * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (b * z)
    rw [norm_one, norm_mul, hz, mul_one] at this
    linarith
  rw [closeGamma, norm_div, hz]
  exact one_div_le_one_div_of_le (by linarith) h1

/-- `y ↦ γ(z(y))` is integrable under the Cauchy law, for `|b| < 1`. -/
private theorem sl_gamma_integrable {b : ℂ} (hb : ‖b‖ < 1) {β : ℝ} (hβ : 0 < β)
    {E : Type*} [NormedAddCommGroup E] {g : ℂ → E} (hg : Continuous g) :
    Integrable (fun y => g (closeGamma b (closePhase β y))) (cauchyMeasure 0 β.toNNReal) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (1 / (1 - ‖b‖))).exists_bound_of_continuousOn
    hg.continuousOn
  refine Integrable.of_bound (hg.comp_aestronglyMeasurable
      (sl_gamma_measurable b β).aestronglyMeasurable)
    C (ae_of_all _ fun y => hC _ ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact sl_gamma_le hb (norm_closePhase hβ y)

/-- The Haar mean of `γ²` vanishes: `∫₀^{2π} γ(e^{iθ})² dθ = 0` for `|b| < 1`. -/
private theorem sl_haar_gamma_sq {b : ℂ} (hb : ‖b‖ < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), closeGamma b (Complex.exp (θ * Complex.I)) ^ 2 = 0 := by
  have hne : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - b * z ≠ 0 := by
    intro z hz h
    have h1 : b * z = 1 := by linear_combination -h
    have : ‖b * z‖ < 1 := by
      rw [norm_mul]
      calc ‖b‖ * ‖z‖ ≤ ‖b‖ * 1 := by gcongr
        _ < 1 := by simpa using hb
    rw [h1, norm_one] at this
    exact lt_irrefl _ this
  have hc : (∮ z in C(0, 1), (z - 0)⁻¹ • (z ^ 2 / (1 - b * z) ^ 2)) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        closeGamma b (Complex.exp (θ * Complex.I)) ^ 2 := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    congr 1
    ext θ
    rw [deriv_circleMap, circleMap_zero]
    have hz : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hd := hne (Complex.exp (θ * Complex.I)) (Complex.norm_exp_ofReal_mul_I θ).le
    simp only [Complex.ofReal_one, one_mul, smul_eq_mul, sub_zero, closeGamma]
    field_simp
  have hd : DifferentiableOn ℂ (fun z : ℂ => z ^ 2 / (1 - b * z) ^ 2) (Metric.closedBall 0 1) := by
    refine DifferentiableOn.div (differentiableOn_id.pow 2)
      (((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)).pow 2)
      (fun z hz => pow_ne_zero 2 (hne z ?_))
    simpa using hz
  have h0 := hd.circleIntegral_sub_inv_smul (w := 0) (by simp)
  rw [hc] at h0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, smul_zero,
    mul_eq_zero, Complex.I_ne_zero, false_or] at h0
  exact h0

/-- Under the full Cauchy law, `𝖤γ² = 0` for `|b| < 1`. -/
private theorem sl_cauchy_gamma_sq_mean {β : ℝ} (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ < 1) :
    ∫ y, closeGamma b (closePhase β y) ^ 2 ∂(cauchyMeasure 0 β.toNNReal) = 0 := by
  rw [haar_closePhase_integral hβ (fun z => closeGamma b z ^ 2), sl_haar_gamma_sq hb, smul_zero]

end Gamma

section Lower

open ProbabilityTheory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `|Re(w p)|² = |w|²|p|²/2 + Re(w²)(|p₁|² − |p₂|²)/2 − Im(w²)⟨p₁, p₂⟩`. -/
private theorem sl_cmul_sq (w : ℂ) (p : F × F) :
    ‖(cmul w p).1‖ ^ 2 = ‖w‖ ^ 2 / 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) +
      (w ^ 2).re / 2 * (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) - (w ^ 2).im * inner ℝ p.1 p.2 := by
  simp only [cmul]
  rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, Complex.sq_norm,
    Complex.normSq_apply, pow_two w, Complex.mul_re, Complex.mul_im]
  ring

/-- `|Re(w p)|² ≤ |w|²|p|²`. -/
private theorem sl_cmul_sq_le (w : ℂ) (p : F × F) :
    ‖(cmul w p).1‖ ^ 2 ≤ ‖w‖ ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
  have h := norm_sub_le (w.re • p.1) (w.im • p.2)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hw : ‖w‖ ^ 2 = |w.re| ^ 2 + |w.im| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
  simp only [cmul]
  calc ‖w.re • p.1 - w.im • p.2‖ ^ 2 ≤ (|w.re| * ‖p.1‖ + |w.im| * ‖p.2‖) ^ 2 := by
        gcongr
    _ ≤ ‖w‖ ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
        rw [hw]
        nlinarith [sq_nonneg (|w.re| * ‖p.2‖ - |w.im| * ‖p.1‖)]

/-- Under the full Cauchy law, `𝖤|Re(γ p)|² = |p|²/(2ϖ)` for `|b| < 1`. -/
private theorem sl_cauchy_cmul_sq {β : ℝ} (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ < 1) (p : F × F) :
    ∫ y, ‖(cmul (closeGamma b (closePhase β y)) p).1‖ ^ 2 ∂(cauchyMeasure 0 β.toNNReal) =
      (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / (2 * closeAperture b) := by
  set C := cauchyMeasure 0 β.toNNReal
  have i1 : Integrable (fun y => ‖closeGamma b (closePhase β y)‖ ^ 2) C :=
    sl_gamma_integrable hb hβ (g := fun w => ‖w‖ ^ 2) (by fun_prop)
  have i2 : Integrable (fun y => closeGamma b (closePhase β y) ^ 2) C :=
    sl_gamma_integrable hb hβ (g := fun w => w ^ 2) (by fun_prop)
  have hre : ∫ y, (closeGamma b (closePhase β y) ^ 2).re ∂C = 0 := by
    have := integral_re i2
    simp only [RCLike.re_to_complex] at this
    rw [this, sl_cauchy_gamma_sq_mean hβ hb, Complex.zero_re]
  have him : ∫ y, (closeGamma b (closePhase β y) ^ 2).im ∂C = 0 := by
    have := integral_im i2
    simp only [RCLike.im_to_complex] at this
    rw [this, sl_cauchy_gamma_sq_mean hβ hb, Complex.zero_im]
  have i3 : Integrable (fun y => (closeGamma b (closePhase β y) ^ 2).re) C := i2.re
  have i4 : Integrable (fun y => (closeGamma b (closePhase β y) ^ 2).im) C := i2.im
  simp_rw [sl_cmul_sq]
  have j1 := (i1.div_const 2).mul_const (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
  have j2 := (i3.div_const 2).mul_const (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2)
  have j3 := i4.mul_const (inner ℝ p.1 p.2)
  rw [integral_sub (by exact j1.add j2) j3, integral_add j1 j2,
    integral_mul_const, integral_mul_const, integral_mul_const, integral_div, integral_div,
    hre, him, cauchy_gamma_sq hβ hb]
  have hϖ : 0 < closeAperture b := by
    rw [closeAperture]; nlinarith [norm_nonneg b]
  field_simp
  ring

/-- `M T ≤ 1/(4ϖ)` for the deletion at a regular mark, with `M = 25/(81β²|G|²)` and
`T ≤ 4β/(πΛ)`. -/
private theorem sl_loss {β Λ B₀ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) (hB₀ : 20 * Real.pi ≤ B₀)
    {G : ℂ} (hreg : B₀ ≤ Λ * ‖G‖) (hG : β * ‖G‖ ^ 2 < G.im) {T : ℝ}
    (hT : T ≤ 2 * β / (Real.pi * (Λ / 2))) :
    25 / (81 * β ^ 2 * ‖G‖ ^ 2) * T ≤ 1 / (4 * closeAperture (1 + 2 * Complex.I * β * G)) := by
  have hπ := Real.pi_gt_three
  have hGpos : 0 < ‖G‖ := by
    by_contra h
    have : ‖G‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this, mul_zero] at hreg
    linarith
  have hϖ := sl_aperture β G
  have him := Complex.im_le_norm G
  have hϖpos : 0 < closeAperture (1 + 2 * Complex.I * β * G) := by
    rw [hϖ]; have := sub_pos.2 hG; positivity
  have hϖle : closeAperture (1 + 2 * Complex.I * β * G) ≤ 4 * β * ‖G‖ := by
    rw [hϖ]
    have := mul_le_mul_of_nonneg_left him (by positivity : (0 : ℝ) ≤ 4 * β)
    nlinarith [sq_nonneg ‖G‖, mul_pos hβ hβ]
  have hLG : 20 * Real.pi ≤ Λ * ‖G‖ := hB₀.trans hreg
  calc 25 / (81 * β ^ 2 * ‖G‖ ^ 2) * T ≤
        25 / (81 * β ^ 2 * ‖G‖ ^ 2) * (2 * β / (Real.pi * (Λ / 2))) := by gcongr
    _ = 100 / (81 * Real.pi * β * (Λ * ‖G‖) * ‖G‖) := by field_simp; ring
    _ ≤ 1 / (4 * closeAperture (1 + 2 * Complex.I * β * G)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : 81 * Real.pi * β * (20 * Real.pi) * ‖G‖ ≤
            81 * Real.pi * β * (Λ * ‖G‖) * ‖G‖ := by gcongr
        have h2 : 81 * 9 * 20 * β * ‖G‖ ≤ 81 * Real.pi * β * (20 * Real.pi) * ‖G‖ := by
          have : 9 ≤ Real.pi * Real.pi := by nlinarith
          have hb : 0 ≤ β * ‖G‖ := by positivity
          nlinarith
        nlinarith

end Lower

section Arc

/-- `U·(1 + G(y + iβ)) = 2iη(y + iβ)` with `η = Im G − β|G|²` (§41.2.3). -/
private theorem sl_U_mul {β : ℝ} (hβ : 0 < β) {G : ℂ} (hG : β * ‖G‖ ^ 2 < G.im) (y : ℝ) :
    closeU (1 + 2 * Complex.I * β * G) (closePhase β y) * (1 + G * (y + β * Complex.I)) =
      2 * Complex.I * ((G.im - β * ‖G‖ ^ 2 : ℝ) : ℂ) * (y + β * Complex.I) := by
  have hd := sl_one_add_ne hG y
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  rw [closeU, sl_gamma_eq hβ hG y, sl_aperture]
  generalize 1 + G * (y + β * Complex.I) = X at hd ⊢
  push_cast
  field_simp
  ring

/-- `|U| |1 + G(y + iβ)| = 2η|y + iβ|`. -/
private theorem sl_U_norm {β : ℝ} (hβ : 0 < β) {G : ℂ} (hG : β * ‖G‖ ^ 2 < G.im) (y : ℝ) :
    ‖closeU (1 + 2 * Complex.I * β * G) (closePhase β y)‖ * ‖1 + G * (y + β * Complex.I)‖ =
      2 * (G.im - β * ‖G‖ ^ 2) * ‖(y : ℂ) + β * Complex.I‖ := by
  rw [← norm_mul, sl_U_mul hβ hG y, norm_mul, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hG)]
  ring

/-- `|G|² |1 + G(y + iβ)|² = (|G|² y + Re G)² + (Im G − β|G|²)²`. -/
private theorem sl_one_add_sq (β : ℝ) (G : ℂ) (y : ℝ) :
    ‖G‖ ^ 2 * ‖1 + G * (y + β * Complex.I)‖ ^ 2 =
      (‖G‖ ^ 2 * y + G.re) ^ 2 + (G.im - β * ‖G‖ ^ 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- With `ψ = arctan t`, `cos θ₀ = −P/ρ`, `sin θ₀ = −Q/ρ`:
`1 + ρ² + 2P cos 2ψ + 2Q sin 2ψ = (1 − ρ)² + 4ρ sin²(ψ − θ₀/2)`. -/
private theorem sl_trig {ρ P Q θ₀ : ℝ} (hρ : 0 < ρ) (hc : Real.cos θ₀ = -P / ρ)
    (hs : Real.sin θ₀ = -Q / ρ) (t : ℝ) :
    (1 + ρ ^ 2) + 2 * P * ((1 - t ^ 2) / (1 + t ^ 2)) + 4 * Q * (t / (1 + t ^ 2)) =
      (1 - ρ) ^ 2 + 4 * ρ * Real.sin (Real.arctan t - θ₀ / 2) ^ 2 := by
  have hq : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hq.le
  have hsq0 : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 hq
  have hc2 : Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, hsq]
    field_simp
    ring
  have hs2 : Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
    rw [Real.sin_two_mul, Real.cos_arctan, Real.sin_arctan]
    field_simp
    rw [hsq]
  have hx : Real.sin (Real.arctan t - θ₀ / 2) ^ 2 =
      (1 - Real.cos (2 * Real.arctan t - θ₀)) / 2 := by
    have h1 := Real.cos_two_mul (Real.arctan t - θ₀ / 2)
    have h2 := Real.sin_sq_add_cos_sq (Real.arctan t - θ₀ / 2)
    rw [show 2 * (Real.arctan t - θ₀ / 2) = 2 * Real.arctan t - θ₀ by ring] at h1
    linarith
  rw [hx, Real.cos_sub, hc2, hs2, hc, hs]
  field_simp
  ring

/-- An interval of angles of length `3R/4` inside `[−π/2 + R/4, π/2 − R/4]` on which
`R/4 ≤ |ψ − ψ₀| ≤ R`, for `−π/2 < ψ₀ ≤ π/2` and `0 < R ≤ 1`. -/
private theorem sl_arc {ψ₀ R : ℝ} (h1 : -(Real.pi / 2) < ψ₀) (h2 : ψ₀ ≤ Real.pi / 2)
    (hR0 : 0 < R) (hR1 : R ≤ 1) :
    ∃ ψ₁ ψ₂ : ℝ, -(Real.pi / 2) + R / 4 ≤ ψ₁ ∧ ψ₂ ≤ Real.pi / 2 - R / 4 ∧
      ψ₂ - ψ₁ = 3 * R / 4 ∧
      ∀ ψ, ψ₁ ≤ ψ → ψ ≤ ψ₂ → R / 4 ≤ |ψ - ψ₀| ∧ |ψ - ψ₀| ≤ R := by
  have hπ := Real.pi_gt_three
  rcases le_or_gt ψ₀ 0 with h | h
  · refine ⟨ψ₀ + R / 4, ψ₀ + R, by linarith, by linarith, by ring, fun ψ ha hb => ?_⟩
    rw [abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · refine ⟨ψ₀ - R, ψ₀ - R / 4, by linarith, by linarith, by ring, fun ψ ha hb => ?_⟩
    rw [abs_of_nonpos (by linarith)]
    constructor <;> linarith

/-- `R/4 ≤ |U| ≤ 5R` when `|U|² = (1 − ρ)² + 4ρ sin² x`, `R/4 ≤ |x| ≤ R ≤ 1`,
`1/2 ≤ ρ ≤ 1`, `1 − ρ ≤ 3R`. -/
private theorem sl_U_bounds {u ρ x R : ℝ} (hR0 : 0 < R) (hu0 : 0 ≤ u)
    (hu : u ^ 2 = (1 - ρ) ^ 2 + 4 * ρ * Real.sin x ^ 2) (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ ≤ 1)
    (hρR : 1 - ρ ≤ 3 * R) (hx1 : R / 4 ≤ |x|) (hx2 : |x| ≤ R) (hR1 : R ≤ 1) :
    R / 4 ≤ u ∧ u ≤ 5 * R := by
  have hsabs : Real.sin x ^ 2 = Real.sin |x| ^ 2 := by
    rcases abs_choice x with h | h <;> rw [h]
    rw [Real.sin_neg, neg_sq]
  have hxpos : 0 < |x| := by linarith
  have hs1 : Real.sin |x| ≤ |x| := Real.sin_le (abs_nonneg x)
  have hs2 : |x| - |x| ^ 3 / 6 < Real.sin |x| := Real.sin_gt_sub_cube hxpos
  have hx3 : |x| ^ 3 ≤ |x| := by
    have : |x| ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hslo : 5 / 6 * |x| ≤ Real.sin |x| := by linarith
  have hsin0 : 0 ≤ Real.sin |x| := by linarith
  rw [hsabs] at hu
  have hlo : R ^ 2 / 16 ≤ u ^ 2 := by
    have h1 : (5 / 6 * (R / 4)) ^ 2 ≤ Real.sin |x| ^ 2 := by
      have : 5 / 6 * (R / 4) ≤ Real.sin |x| := by linarith
      gcongr
    nlinarith [sq_nonneg (1 - ρ)]
  have hhi : u ^ 2 ≤ (5 * R) ^ 2 := by
    have h1 : Real.sin |x| ^ 2 ≤ R ^ 2 := by
      have : Real.sin |x| ≤ R := by linarith
      gcongr
    have h2 : (1 - ρ) ^ 2 ≤ (3 * R) ^ 2 := by gcongr
    nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- At a regular mark the arc stays in `|y| ≤ Λ/2`: from `|U|²(1 + t²) = 4|G|²(y² + β²)`,
`|U| ≤ 5R`, `|arctan t| ≤ π/2 − R/4` and `Λ²|G|² ≥ 400π²`. -/
private theorem sl_y_reg {u y t n R Λ β : ℝ} (hR0 : 0 < R) (hn : 0 < n) (hu0 : 0 ≤ u)
    (hu5 : u ≤ 5 * R) (hut : u ^ 2 * (1 + t ^ 2) = 4 * n * (y ^ 2 + β ^ 2))
    (habs : |Real.arctan t| ≤ Real.pi / 2 - R / 4) (hΛn : 400 * Real.pi ^ 2 ≤ n * Λ ^ 2)
    (hΛ : 0 < Λ) : |y| ≤ Λ / 2 := by
  have hπ := Real.pi_gt_three
  have hcos : R / (2 * Real.pi) ≤ Real.cos (Real.arctan t) := by
    rw [← Real.cos_abs, ← Real.sin_pi_div_two_sub]
    have := Real.mul_le_sin (x := Real.pi / 2 - |Real.arctan t|) (by linarith)
      (by linarith [abs_nonneg (Real.arctan t)])
    calc R / (2 * Real.pi) = 2 / Real.pi * (R / 4) := by field_simp; ring
      _ ≤ 2 / Real.pi * (Real.pi / 2 - |Real.arctan t|) := by gcongr; linarith
      _ ≤ _ := this
  have hq : 0 < 1 + t ^ 2 := by positivity
  have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hq.le
  have hsq0 : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 hq
  rw [Real.cos_arctan, le_div_iff₀ hsq0] at hcos
  have hs2 : Real.sqrt (1 + t ^ 2) * R ≤ 2 * Real.pi := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)] at hcos
    linarith
  have hq2 : (1 + t ^ 2) * R ^ 2 ≤ 4 * Real.pi ^ 2 := by
    rw [← hsq]
    have h0 : 0 ≤ Real.sqrt (1 + t ^ 2) * R := by positivity
    nlinarith
  have h25 : u ^ 2 ≤ 25 * R ^ 2 := by nlinarith
  have hy4 : 4 * n * y ^ 2 ≤ 100 * Real.pi ^ 2 := by
    have : u ^ 2 * (1 + t ^ 2) ≤ 25 * R ^ 2 * (1 + t ^ 2) := by gcongr
    nlinarith [sq_nonneg β, mul_pos hn hn]
  have hy2 : y ^ 2 ≤ (Λ / 2) ^ 2 := by nlinarith
  exact abs_le_of_sq_le_sq' hy2 (by linarith) |> fun h => abs_le.2 h

/-- In the second case of (41.20) the arc stays in `|y| ≤ Λ/2`: from `|U||1 + Gw| = 2η|w|`,
`|1 + Gw| ≤ 1 + |G||w|`, `|U| ≤ 5R`, `η ≥ (31/32) Im G`, `5R|G| ≤ (5/7) Im G`, `HR ≤ Λ Im G`,
`H ≥ 10`. -/
private theorem sl_y_sec {u m y X η Gi g R H Λ : ℝ} (hR0 : 0 < R) (hGi : 0 < Gi)
    (hH : 10 ≤ H) (hu5 : u ≤ 5 * R) (hX0 : 0 ≤ X) (hux : u * X = 2 * η * m)
    (hX : X ≤ 1 + g * m) (hm0 : 0 ≤ m) (hym : |y| ≤ m) (hη : 31 / 32 * Gi ≤ η)
    (hRg : 5 * R * g ≤ 5 / 7 * Gi) (hHR : H * R ≤ Λ * Gi) : |y| ≤ Λ / 2 := by
  have hmain : 2 * η * m ≤ 5 * R * (1 + g * m) := by
    rw [← hux]
    calc u * X ≤ 5 * R * X := by gcongr
      _ ≤ 5 * R * (1 + g * m) := by gcongr
  have hGm : Gi * m ≤ 5 * R := by nlinarith
  have hyG : |y| * Gi ≤ 5 * R := by nlinarith
  have h1 : |y| * Gi * H ≤ 5 * Λ * Gi := by nlinarith
  have h2 : |y| * H ≤ 5 * Λ := by
    have h' : Gi * (|y| * H) ≤ Gi * (5 * Λ) := by nlinarith
    exact le_of_mul_le_mul_left h' hGi
  nlinarith [abs_nonneg y]

/-- In the second case of (41.20): `HR ≤ Λ Im G`, and `5R|G| ≤ (5/7) Im G` when `Λ|G| < B₀`,
`7B₀ ≤ H`. -/
private theorem sl_sec {R g Gi Λ B₀ H : ℝ} (hR0 : 0 < R) (hΛ : 0 < Λ) (hGi : 0 < Gi)
    (hg : 0 ≤ g) (hsec : H ≤ (1 / R - 1) * Λ * Gi) (hreg : Λ * g < B₀) (hH : 7 * B₀ ≤ H)
    (hB₀ : 0 < B₀) : H * R ≤ Λ * Gi ∧ 5 * R * g ≤ 5 / 7 * Gi := by
  have hHR : H * R ≤ Λ * Gi := by
    have e : (1 / R - 1) * Λ * Gi * R = (1 - R) * (Λ * Gi) := by field_simp
    have : H * R ≤ (1 - R) * (Λ * Gi) := by
      rw [← e]; exact mul_le_mul_of_nonneg_right hsec hR0.le
    nlinarith [mul_pos hΛ hGi]
  refine ⟨hHR, ?_⟩
  have hHpos : 0 < H := by linarith
  have h1 : 5 * R * g * H ≤ 5 * Λ * Gi * g := by nlinarith
  have h2 : 5 * Λ * Gi * g ≤ 5 / 7 * Gi * H := by nlinarith
  have h3 : 5 * R * g * H ≤ 5 / 7 * Gi * H := le_trans h1 h2
  exact le_of_mul_le_mul_right h3 hHpos

/-- `|y| ≤ |y + iβ|`. -/
private theorem sl_abs_le_w (β y : ℝ) : |y| ≤ ‖(y : ℂ) + β * Complex.I‖ := by
  have h := sl_w_sq β y
  exact abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg β]) (norm_nonneg _))

/-- `H ≥ 7B₀ ≥ 140π` gives `H ≥ 10`. -/
private theorem sl_ten_le {B₀ H : ℝ} (hB₀ : 20 * Real.pi ≤ B₀) (hH : 7 * B₀ ≤ H) : 10 ≤ H := by
  linarith [Real.pi_gt_three]

/-- The density bound on the arc: `|U|² D = 4nb² E` and `|U|² ≤ 25R²` give
`(4nb²/(25R²))/D ≤ 1/E`. -/
private theorem sl_density {u D E n b R : ℝ} (hR0 : 0 < R) (hD : 0 < D) (hE : 0 < E)
    (h : u ^ 2 * D = 4 * n * b ^ 2 * E) (h25 : u ^ 2 ≤ 25 * R ^ 2) :
    4 * n * b ^ 2 / (25 * R ^ 2) * (1 / D) ≤ 1 / E := by
  rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) hE]
  have : 4 * n * b ^ 2 * E ≤ 25 * R ^ 2 * D := by rw [← h]; gcongr
  linarith

/-- `4β(nb)/(100πR) ≤ (β/π)(4nb²/(25R²))(3R/4)/b`. -/
private theorem sl_mass {β n b R : ℝ} (hβ : 0 < β) (hn : 0 < n) (hb : 0 < b) (hR : 0 < R) :
    4 * β * (n * b) / (100 * Real.pi * R) ≤
      β / Real.pi * (4 * n * b ^ 2 / (25 * R ^ 2) * (3 * R / 4 / b)) := by
  have hπ := Real.pi_pos
  have e : β / Real.pi * (4 * n * b ^ 2 / (25 * R ^ 2) * (3 * R / 4 / b)) =
      3 * (4 * β * (n * b) / (100 * Real.pi * R)) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ 4 * β * (n * b) / (100 * Real.pi * R) := by positivity
  linarith

end Arc

section Bridge

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `‖U_aa‖² + ‖U_ab‖² ≤ 1` and `‖U_bb‖² + ‖U_ab‖² ≤ 1` for a unitary `U` and `a ≠ b`. -/
private theorem sl_unitary_pair {U : Matrix κ κ ℂ} (hU : U ∈ unitaryGroup κ ℂ) {a b : κ}
    (hab : a ≠ b) :
    ‖U a a‖ ^ 2 + ‖U a b‖ ^ 2 ≤ 1 ∧ ‖U b b‖ ^ 2 + ‖U a b‖ ^ 2 ≤ 1 := by
  have hrow : ∑ c, ‖U a c‖ ^ 2 = 1 := by
    have h := congrFun (congrFun (mem_unitaryGroup_iff.1 hU) a) a
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    rfl
  have hcol : ∑ r, ‖U r b‖ ^ 2 = 1 := by
    have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 hU) b) b
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← h]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm]
    rfl
  have hsub : ({a, b} : Finset κ) ⊆ Finset.univ := Finset.subset_univ _
  constructor
  · have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun c => ‖U a c‖ ^ 2) (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_pair hab, hrow] at this
    exact this
  · have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun r => ‖U r b‖ ^ 2) (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_pair hab, hcol] at this
    linarith

/-- `x · (W/(y x)) ≤ 1` for `0 ≤ W ≤ y`. -/
private theorem sl_frac {x y W : ℝ} (hW0 : 0 ≤ W) (hW : W ≤ y) : x * (W / (y * x)) ≤ 1 := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  rw [mul_div_assoc', mul_comm y x, mul_div_mul_left _ _ hx]
  rcases (hW0.trans hW).eq_or_lt with hy | hy
  · rw [← hy, div_zero]; norm_num
  · exact (div_le_one hy).2 hW

/-- For a unitary `U` and `a, c ≠ b`: `ϖ_b (1 + û_ab + û_bc) ≤ 3`. -/
private theorem sl_cAp_three {U : Matrix κ κ ℂ} (hU : U ∈ unitaryGroup κ ℂ) {a b c : κ}
    (ha : a ≠ b) (hc : c ≠ b) : cAp U b * (1 + cU U a b + cU U b c) ≤ 3 := by
  have hb1 : cAp U b ≤ 1 := by unfold cAp; nlinarith [norm_nonneg (U b b)]
  have h1 : cAp U b * cU U a b ≤ 1 := by
    unfold cU
    refine sl_frac (sq_nonneg _) ?_
    unfold cAp
    linarith [(sl_unitary_pair hU ha).1]
  have h2 : cAp U b * cU U b c ≤ 1 := by
    unfold cU
    rw [mul_comm (cAp U b) (cAp U c)]
    refine sl_frac (sq_nonneg _) ?_
    unfold cAp
    linarith [(sl_unitary_pair hU hc.symm).2]
  nlinarith

end Bridge

section StrongLinks

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- §41.2.3: at a regular mark, `𝖤|γ|² ≥ 1/(2ϖ)` and
`𝖤|Re(γ v)|² ≥ |v|²/(4ϖ)`, with `s = 1 + 2iβG`, `Λ|G| ≥ B₀ ≥ 20π`. -/
theorem strong_lower_moments {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {B₀ : ℝ}
    (hB₀ : 20 * Real.pi ≤ B₀) {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) {G : ℂ}
    (hreg : B₀ ≤ Λ * ‖G‖) (hG : β * ‖G‖ ^ 2 < G.im) :
    1 / (2 * closeAperture (1 + 2 * Complex.I * β * G)) ≤
        ∫ y, ‖closeGamma (1 + 2 * Complex.I * β * G) (closePhase β y)‖ ^ 2
          ∂(shiftLaw χ Λ β.toNNReal) ∧
      ∀ v : F × F, (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) / (4 * closeAperture (1 + 2 * Complex.I * β * G)) ≤
        ∫ y, ‖(cmul (closeGamma (1 + 2 * Complex.I * β * G) (closePhase β y)) v).1‖ ^ 2
          ∂(shiftLaw χ Λ β.toNNReal) := by
  set s : ℂ := 1 + 2 * Complex.I * β * G with hs
  have hϖpos : 0 < closeAperture s := by
    rw [hs, sl_aperture]; have := sub_pos.2 hG; positivity
  have hs1 : ‖s‖ < 1 := by
    have h := hϖpos
    rw [closeAperture] at h
    nlinarith [norm_nonneg s]
  have hT := (sl_cauchy_tail hβ (half_pos hΛ)).1
  have hloss := sl_loss hβ hΛ hB₀ hreg hG hT
  rw [← hs] at hloss
  set T := (ProbabilityTheory.cauchyMeasure 0 β.toNNReal).real {y | Λ / 2 < |y|}
  set M := 25 / (81 * β ^ 2 * ‖G‖ ^ 2)
  have hM0 : 0 ≤ M := by positivity
  have hT0 : 0 ≤ T := measureReal_nonneg
  have htail := fun y (hy : Λ / 2 < |y|) => sl_gamma_tail hβ hΛ hB₀ hreg hG hy
  constructor
  · have h1 := sl_law_ge hχ hβ hΛ (f := fun y => ‖closeGamma s (closePhase β y)‖ ^ 2)
      (sl_gamma_integrable hs1 hβ (g := fun w => ‖w‖ ^ 2) (by fun_prop))
      (fun y => sq_nonneg _) (M := M) htail
    rw [cauchy_gamma_sq hβ hs1] at h1
    have : 1 / (2 * closeAperture s) ≤ 1 / closeAperture s - M * T := by
      have e : 1 / closeAperture s = 1 / (2 * closeAperture s) + 1 / (2 * closeAperture s) := by
        field_simp; ring
      have : 1 / (4 * closeAperture s) ≤ 1 / (2 * closeAperture s) := by
        gcongr; norm_num
      linarith
    linarith
  · intro v
    set V := ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2
    have hV : 0 ≤ V := by positivity
    have h1 := sl_law_ge hχ hβ hΛ (f := fun y => ‖(cmul (closeGamma s (closePhase β y)) v).1‖ ^ 2)
      (sl_gamma_integrable hs1 hβ (g := fun w => ‖(cmul w v).1‖ ^ 2) (by unfold cmul; fun_prop))
      (fun y => sq_nonneg _) (M := M * V) (fun y hy =>
        (sl_cmul_sq_le _ v).trans (mul_le_mul_of_nonneg_right (htail y hy) hV))
    rw [sl_cauchy_cmul_sq hβ hs1] at h1
    have : V / (4 * closeAperture s) ≤ V / (2 * closeAperture s) - M * V * T := by
      have e : V / (2 * closeAperture s) =
          V / (4 * closeAperture s) + V * (1 / (4 * closeAperture s)) := by
        field_simp; ring
      have : M * V * T ≤ V * (1 / (4 * closeAperture s)) := by
        rw [mul_comm M V, mul_assoc]
        exact mul_le_mul_of_nonneg_left hloss hV
      linarith
    linarith

/-- (41.20) ⇒ (41.21) in scalar form: if `Λ|G| ≥ B₀` or
`(1/R − 1) Λ Im G ≥ H`, there is a set of shifts with `R/4 ≤ |U| ≤ 5R` and probability
`≥ ϖ/(100πR)`; `B₀ ≥ 20π`, `H ≥ 7B₀`, `32β|G|² ≤ Im G`, `ϖ ≤ 3R`, `0 < R ≤ 1`. -/
theorem strong_link {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {B₀ H : ℝ} (hB₀ : 20 * Real.pi ≤ B₀)
    (hH : 7 * B₀ ≤ H) {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) {G : ℂ}
    (hG : 32 * β * ‖G‖ ^ 2 ≤ G.im) {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hϖ : closeAperture (1 + 2 * Complex.I * β * G) ≤ 3 * R)
    (hlink : B₀ ≤ Λ * ‖G‖ ∨ H ≤ (1 / R - 1) * Λ * G.im) :
    ∃ I : Set ℝ, MeasurableSet I ∧
      (∀ y ∈ I, R / 4 ≤ ‖closeU (1 + 2 * Complex.I * β * G) (closePhase β y)‖ ∧
        ‖closeU (1 + 2 * Complex.I * β * G) (closePhase β y)‖ ≤ 5 * R) ∧
      closeAperture (1 + 2 * Complex.I * β * G) / (100 * Real.pi * R) ≤
        (shiftLaw χ Λ β.toNNReal).real I := by
  have hπ := Real.pi_gt_three
  have hπ0 := Real.pi_pos
  -- `G ≠ 0`, `η > 0` and `ϖ = 4βη ≤ 1/8`
  have hGpos : 0 < ‖G‖ := by
    by_contra h0
    have hG0 : G = 0 := norm_eq_zero.1 (le_antisymm (not_lt.1 h0) (norm_nonneg _))
    rcases hlink with h | h
    · rw [hG0, norm_zero, mul_zero] at h; linarith
    · rw [hG0, Complex.zero_im, mul_zero] at h; linarith
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ, n = ‖G‖ ^ 2 := ⟨_, rfl⟩
  have hn2 : n = G.re ^ 2 + G.im ^ 2 := by
    rw [hn_def, Complex.sq_norm, Complex.normSq_apply]; ring
  have hnpos : 0 < n := by rw [hn_def]; positivity
  have hn0 : n ≠ 0 := hnpos.ne'
  have hGn : 32 * β * n ≤ G.im := by rw [hn_def]; exact hG
  have hGi : 0 < G.im := by nlinarith
  have hImle : G.im ≤ ‖G‖ := Complex.im_le_norm G
  have hG' : β * ‖G‖ ^ 2 < G.im := by rw [← hn_def]; nlinarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = G.im - β * n := ⟨_, rfl⟩
  have hηlo : 31 / 32 * G.im ≤ η := by rw [hη]; nlinarith
  have hηpos : 0 < η := by linarith
  have hηle : η ≤ G.im := by rw [hη]; nlinarith
  have hϖη : closeAperture (1 + 2 * Complex.I * β * G) = 4 * β * η := by
    rw [sl_aperture, ← hn_def, hη]
  have hβG : 32 * β * ‖G‖ ≤ 1 := by
    have h1 : 32 * β * ‖G‖ * ‖G‖ ≤ 1 * ‖G‖ := by nlinarith
    exact le_of_mul_le_mul_right h1 hGpos
  have hϖ8 : 4 * β * η ≤ 1 / 8 := by nlinarith
  -- the line `y = a + b t` and the angle `θ₀`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -G.re / n := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = η / n := ⟨_, rfl⟩
  have hbpos : 0 < b := by rw [hb]; positivity
  have hnb : n * b = η := by rw [hb]; field_simp
  have hna : n * a = -G.re := by rw [ha]; field_simp
  have hK : n * (a ^ 2 + β ^ 2 + b ^ 2) = 1 - 2 * β * η := by
    rw [ha, hb, hη]
    field_simp
    rw [hn2]
    ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = n * (a ^ 2 + β ^ 2 - b ^ 2) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * n * a * b := ⟨_, rfl⟩
  obtain ⟨ω₀, hω₀⟩ : ∃ ω₀ : ℂ, ω₀ = ⟨-P, -Q⟩ := ⟨_, rfl⟩
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = ‖ω₀‖ := ⟨_, rfl⟩
  have hρsq : ρ ^ 2 = 1 - 4 * β * η := by
    rw [hρ_def, Complex.sq_norm, Complex.normSq_apply, hω₀]
    have e : P ^ 2 + Q ^ 2 = (n * (a ^ 2 + β ^ 2 + b ^ 2)) ^ 2 - 4 * β ^ 2 * (n * b) ^ 2 := by
      rw [hP, hQ]; ring
    rw [hK, hnb] at e
    linear_combination e
  have hρ0 : 0 ≤ ρ := hρ_def ▸ norm_nonneg _
  have hρ1 : ρ ≤ 1 := by nlinarith
  have hρh : 1 / 2 ≤ ρ := by nlinarith
  have hρpos : 0 < ρ := by linarith
  have hρR : 1 - ρ ≤ 3 * R := by
    have : 1 - ρ ≤ 4 * β * η := by nlinarith
    rw [← hϖη] at this
    linarith
  have hω0 : ω₀ ≠ 0 := norm_pos_iff.1 (hρ_def ▸ hρpos)
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, θ₀ = Complex.arg ω₀ := ⟨_, rfl⟩
  have hc : Real.cos θ₀ = -P / ρ := by rw [hθ₀, Complex.cos_arg hω0, hρ_def, hω₀]
  have hs : Real.sin θ₀ = -Q / ρ := by rw [hθ₀, Complex.sin_arg, hρ_def, hω₀]
  have hθ1 : -(Real.pi / 2) < θ₀ / 2 := by rw [hθ₀]; linarith [Complex.neg_pi_lt_arg ω₀]
  have hθ2 : θ₀ / 2 ≤ Real.pi / 2 := by rw [hθ₀]; linarith [Complex.arg_le_pi ω₀]
  -- `|U|²` in the coordinates `y = a + b t`
  have hUD : ∀ y : ℝ, ‖closeU (1 + 2 * Complex.I * β * G) (closePhase β y)‖ ^ 2 *
      ((y - a) ^ 2 + b ^ 2) = 4 * n * b ^ 2 * (y ^ 2 + β ^ 2) := by
    intro y
    have h1 := sl_U_norm hβ hG' y
    have h2 := sl_one_add_sq β G y
    have h3 := sl_w_sq β y
    rw [← hn_def, ← hη] at h1 h2
    set u := ‖closeU (1 + 2 * Complex.I * β * G) (closePhase β y)‖
    set X := ‖1 + G * (y + β * Complex.I)‖
    set m := ‖(y : ℂ) + β * Complex.I‖
    have hX : X ^ 2 = n * ((y - a) ^ 2 + b ^ 2) := by
      have : n * y + G.re = n * (y - a) := by rw [mul_sub, hna]; ring
      rw [this, ← hnb] at h2
      have h4 : n * (X ^ 2 - n * ((y - a) ^ 2 + b ^ 2)) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 h4 with h | h
      · exact absurd h hn0
      · linarith
    have e1 : u ^ 2 * X ^ 2 = 4 * η ^ 2 * m ^ 2 := by
      rw [← mul_pow, h1]; ring
    rw [hX, h3, ← hnb] at e1
    have e2 : n * (u ^ 2 * ((y - a) ^ 2 + b ^ 2) - 4 * n * b ^ 2 * (y ^ 2 + β ^ 2)) = 0 := by
      linear_combination e1
    rcases mul_eq_zero.1 e2 with h | h
    · exact absurd h hn0
    · linarith
  have hUt : ∀ y : ℝ, ‖closeU (1 + 2 * Complex.I * β * G) (closePhase β y)‖ ^ 2 *
      (1 + ((y - a) / b) ^ 2) = 4 * n * (y ^ 2 + β ^ 2) := by
    intro y
    have h := hUD y
    have hb2 : b ^ 2 ≠ 0 := by positivity
    have hD' : (y - a) ^ 2 + b ^ 2 = b ^ 2 * (1 + ((y - a) / b) ^ 2) := by field_simp; ring
    rw [hD'] at h
    have e3 : b ^ 2 * (‖closeU (1 + 2 * Complex.I * β * G) (closePhase β y)‖ ^ 2 *
        (1 + ((y - a) / b) ^ 2) - 4 * n * (y ^ 2 + β ^ 2)) = 0 := by
      linear_combination h
    rcases mul_eq_zero.1 e3 with h' | h'
    · exact absurd h' hb2
    · linarith
  -- `|U|²` in the angle `ψ = arctan((y − a)/b)`
  have hU : ∀ y : ℝ, ‖closeU (1 + 2 * Complex.I * β * G) (closePhase β y)‖ ^ 2 =
      (1 - ρ) ^ 2 + 4 * ρ * Real.sin (Real.arctan ((y - a) / b) - θ₀ / 2) ^ 2 := by
    intro y
    rw [← sl_trig hρpos hc hs]
    have hu := hUt y
    set u := ‖closeU (1 + 2 * Complex.I * β * G) (closePhase β y)‖
    have hKρ : 1 + ρ ^ 2 = 2 * n * (a ^ 2 + β ^ 2 + b ^ 2) := by rw [hρsq]; linarith [hK]
    set t := (y - a) / b with ht
    have hy : y = a + b * t := by rw [ht]; field_simp; ring
    have hu' : u ^ 2 * (1 + t ^ 2) = 4 * n * ((a + b * t) ^ 2 + β ^ 2) := by rw [← hy]; exact hu
    have hq : 0 < 1 + t ^ 2 := by positivity
    rw [hKρ, hP, hQ]
    field_simp
    linear_combination hu'
  -- the arc
  obtain ⟨ψ₁, ψ₂, h1, h2, h12, harc⟩ := sl_arc hθ1 hθ2 hR0 hR1
  have hψ1 : ψ₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hψ2 : ψ₂ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hψ12 : ψ₁ ≤ ψ₂ := by linarith
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : ℝ, y₁ = a + b * Real.tan ψ₁ := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y₂ : ℝ, y₂ = a + b * Real.tan ψ₂ := ⟨_, rfl⟩
  have htan : Real.tan ψ₁ ≤ Real.tan ψ₂ := Real.strictMonoOn_tan.monotoneOn hψ1 hψ2 hψ12
  have hy12 : y₁ ≤ y₂ := by
    have := mul_le_mul_of_nonneg_left htan hbpos.le
    rw [hy₁, hy₂]; linarith
  have e1 : (y₁ - a) / b = Real.tan ψ₁ := by rw [hy₁]; field_simp; ring
  have e2 : (y₂ - a) / b = Real.tan ψ₂ := by rw [hy₂]; field_simp; ring
  have hat1 : Real.arctan ((y₁ - a) / b) = ψ₁ := by rw [e1, Real.arctan_tan hψ1.1 hψ1.2]
  have hat2 : Real.arctan ((y₂ - a) / b) = ψ₂ := by rw [e2, Real.arctan_tan hψ2.1 hψ2.2]
  have hang : ∀ y ∈ Set.Icc y₁ y₂,
      ψ₁ ≤ Real.arctan ((y - a) / b) ∧ Real.arctan ((y - a) / b) ≤ ψ₂ := by
    intro y hy
    constructor
    · rw [← hat1]
      exact Real.arctan_mono (div_le_div_of_nonneg_right (by linarith [hy.1]) hbpos.le)
    · rw [← hat2]
      exact Real.arctan_mono (div_le_div_of_nonneg_right (by linarith [hy.2]) hbpos.le)
  have hUb : ∀ y ∈ Set.Icc y₁ y₂,
      R / 4 ≤ ‖closeU (1 + 2 * Complex.I * β * G) (closePhase β y)‖ ∧
        ‖closeU (1 + 2 * Complex.I * β * G) (closePhase β y)‖ ≤ 5 * R := by
    intro y hy
    obtain ⟨ha1, ha2⟩ := hang y hy
    obtain ⟨hx1, hx2⟩ := harc _ ha1 ha2
    exact sl_U_bounds hR0 (norm_nonneg _) (hU y) hρh hρ1 hρR hx1 hx2 hR1
  -- the arc lies in `|y| ≤ Λ/2`
  have hyΛ : ∀ y ∈ Set.Icc y₁ y₂, |y| ≤ Λ / 2 := by
    intro y hy
    obtain ⟨-, hu2⟩ := hUb y hy
    by_cases hreg : B₀ ≤ Λ * ‖G‖
    · obtain ⟨ha1, ha2⟩ := hang y hy
      have habs : |Real.arctan ((y - a) / b)| ≤ Real.pi / 2 - R / 4 := by
        rw [abs_le]; constructor <;> linarith
      have hΛn : 400 * Real.pi ^ 2 ≤ n * Λ ^ 2 := by
        have h20 : 20 * Real.pi ≤ Λ * ‖G‖ := hB₀.trans hreg
        have : (20 * Real.pi) ^ 2 ≤ (Λ * ‖G‖) ^ 2 := by gcongr
        rw [hn_def]; linarith [show (Λ * ‖G‖) ^ 2 = ‖G‖ ^ 2 * Λ ^ 2 by ring]
      exact sl_y_reg hR0 hnpos (norm_nonneg _) hu2 (hUt y) habs hΛn hΛ
    · obtain ⟨hHR, hRg⟩ := sl_sec hR0 hΛ hGi (norm_nonneg G) (hlink.resolve_left hreg)
        (not_le.1 hreg) hH (lt_of_lt_of_le (by positivity) hB₀)
      have h1 := sl_U_norm hβ hG' y
      rw [← hn_def, ← hη] at h1
      have hX : ‖1 + G * (y + β * Complex.I)‖ ≤ 1 + ‖G‖ * ‖(y : ℂ) + β * Complex.I‖ := by
        calc ‖1 + G * (y + β * Complex.I)‖ ≤ ‖(1 : ℂ)‖ + ‖G * (y + β * Complex.I)‖ :=
              norm_add_le _ _
          _ = 1 + ‖G‖ * ‖(y : ℂ) + β * Complex.I‖ := by rw [norm_one, norm_mul]
      exact sl_y_sec hR0 hGi (sl_ten_le hB₀ hH) hu2 (norm_nonneg _) h1 hX (norm_nonneg _)
        (sl_abs_le_w β y) hηlo hRg hHR
  -- the probability of the arc
  refine ⟨Set.Icc y₁ y₂, measurableSet_Icc, hUb, ?_⟩
  have hlaw := sl_law_ge hχ hβ hΛ (f := (Set.Icc y₁ y₂).indicator 1)
    (by exact (integrable_const (1 : ℝ)).indicator measurableSet_Icc)
    (fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y) (M := 0) (fun y hy => by
      rw [Set.indicator_of_notMem]
      intro hyI
      linarith [hyΛ y hyI])
  rw [integral_indicator_one measurableSet_Icc, integral_indicator_one measurableSet_Icc,
    zero_mul, sub_zero] at hlaw
  refine le_trans ?_ hlaw
  rw [sl_cauchy_Icc hβ hy12]
  have hpt : ∀ y ∈ Set.Icc y₁ y₂, 4 * n * b ^ 2 / (25 * R ^ 2) * (1 / ((y - a) ^ 2 + b ^ 2)) ≤
      1 / ((y - 0) ^ 2 + β ^ 2) := by
    intro y hy
    have h25 : ‖closeU (1 + 2 * Complex.I * β * G) (closePhase β y)‖ ^ 2 ≤ 25 * R ^ 2 := by
      have h5 := (hUb y hy).2
      have h0 := norm_nonneg (closeU (1 + 2 * Complex.I * β * G) (closePhase β y))
      calc _ ≤ (5 * R) ^ 2 := by gcongr
        _ = 25 * R ^ 2 := by ring
    rw [sub_zero]
    exact sl_density hR0 (by positivity) (by positivity) (hUD y) h25
  have hint : ∫ y in y₁..y₂, 4 * n * b ^ 2 / (25 * R ^ 2) * (1 / ((y - a) ^ 2 + b ^ 2)) ≤
      ∫ y in y₁..y₂, 1 / ((y - 0) ^ 2 + β ^ 2) := by
    refine intervalIntegral.integral_mono_on hy12 ?_ ?_ hpt
    · exact (continuous_const.mul (continuous_const.div (by fun_prop)
        (fun y => by positivity))).intervalIntegrable _ _
    · exact (continuous_const.div (by fun_prop) (fun y => by positivity)).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, sl_lorentz a hbpos, hat1, hat2, h12] at hint
  rw [hϖη, ← hnb]
  calc 4 * β * (n * b) / (100 * Real.pi * R) ≤
        β / Real.pi * (4 * n * b ^ 2 / (25 * R ^ 2) * (3 * R / 4 / b)) := sl_mass hβ hnpos hbpos hR0
    _ ≤ _ := by gcongr

/-- The bridge of §41.2.3 at an admissible physical state: for an active copy `b`
at the mark `j`, `Ŝ_bb = 1 + 2iβ(σ G_jj)`, `32β|σ G_jj|² ≤ Im(σ G_jj)`, and
`ϖ_b (1 + û_ab + û_bc) ≤ 3` for `a, c ≠ b`. -/
theorem strong_link_bridge {N : ℕ} [NeZero N] {ncp : ℕ} {c₀ : ℝ} {v σ' : Site N → ℝ}
    {σ τ E Astar : ℝ} {A : Finset (Site N × Fin ncp)} (hA : PhysAdm c₀ v σ' σ τ E Astar A)
    (y : Site N × Fin ncp → ℝ) {j : Site N} {k : Fin ncp} (hj : σ' j ≠ 0) (hk : (j, k) ∉ A) :
    let S := physCopyState (torusHam N v) σ' τ A y E
    let Sh := copyMatrix τ A S
    let g : ℂ := (σ : ℂ) * markG S (physAbsorb σ' τ A) j
    Sh (j, some k) (j, some k) = 1 + 2 * Complex.I * ((copyBeta τ ncp : ℝ) : ℂ) * g ∧
      32 * copyBeta τ ncp * ‖g‖ ^ 2 ≤ g.im ∧
      ∀ a c : CopyIdx (Site N) ncp, a ≠ (j, some k) → c ≠ (j, some k) →
        cAp Sh (j, some k) * (1 + cU Sh a (j, some k) + cU Sh (j, some k) c) ≤ 3 := by
  intro S Sh g
  have hσ := hA.sigma_pos
  have hτ0 := hA.tau_pos
  have hτ1 := hA.tau_lt
  have hncp := hA.ncp_pos
  have hσj : σ' j = σ := (hA.marks j).resolve_left hj
  have hβ0 : 0 ≤ copyBeta τ ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hT : ∀ x, τ ≤ copyT τ A x := fun x =>
    le_add_of_nonneg_right (mul_nonneg hβ0 (Nat.cast_nonneg _))
  have ha0 : ∀ x, 0 ≤ physAbsorb σ' τ A x := fun x => by
    unfold physAbsorb
    rcases hA.marks x with h | h <;> rw [h]
    · simp
    · exact mul_nonneg hσ.le (by linarith [hT x])
  have hS : S ∈ unitaryGroup (Site N) ℂ :=
    scatMatrix_mem_unitaryGroup (physHam_symm v σ' A y) ha0 E (hA.inv A y)
  have hSh : Sh ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hS
  have ht : 0 < copyT τ A j := lt_of_lt_of_le hτ0 (hT j)
  have haj : physAbsorb σ' τ A j = σ * copyT τ A j := by simp only [physAbsorb, hσj]
  have hp : copyP τ A j * copyT τ A j = copyBeta τ ncp := by
    unfold copyP; field_simp
  have hp32 : 32 * copyBeta τ ncp ≤ copyT τ A j := by
    rw [← hp]; nlinarith [hA.small_p j]
  have hajne : ((physAbsorb σ' τ A j : ℝ) : ℂ) ≠ 0 := by
    rw [haj]; exact_mod_cast (mul_pos hσ ht).ne'
  have hSjj : S j j = 1 + 2 * Complex.I * ((physAbsorb σ' τ A j : ℝ) : ℂ) *
      markG S (physAbsorb σ' τ A) j := by
    unfold markG
    rw [Matrix.sub_apply, Matrix.one_apply_eq]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · change copyMatrix τ A S (j, some k) (j, some k) = _
    rw [copyMatrix_self hτ0 hτ1.le hncp hk S]
    change _ = 1 + 2 * Complex.I * ((copyBeta τ ncp : ℝ) : ℂ) *
      ((σ : ℂ) * markG S (physAbsorb σ' τ A) j)
    unfold markG
    rw [haj, ← hp]
    have htc : ((copyT τ A j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hσc : ((σ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    push_cast
    field_simp
  · have hn := entry_norm_bound_of_unitary hS j j
    rw [hSjj, haj] at hn
    change 32 * copyBeta τ ncp * ‖(σ : ℂ) * markG S (physAbsorb σ' τ A) j‖ ^ 2 ≤
      ((σ : ℂ) * markG S (physAbsorb σ' τ A) j).im
    generalize markG S (physAbsorb σ' τ A) j = G at hn ⊢
    have h2 : ‖1 + 2 * Complex.I * (((σ * copyT τ A j : ℝ)) : ℂ) * G‖ ^ 2 ≤ 1 := by
      have := norm_nonneg (1 + 2 * Complex.I * (((σ * copyT τ A j : ℝ)) : ℂ) * G)
      nlinarith
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat] at h2
    have h3 : σ * copyT τ A j * (G.re ^ 2 + G.im ^ 2) ≤ G.im := by
      have hst : 0 < σ * copyT τ A j := mul_pos hσ ht
      nlinarith
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero]
    have hG2 : 0 ≤ G.re ^ 2 + G.im ^ 2 := by positivity
    have h4 : 32 * copyBeta τ ncp * (σ * (G.re ^ 2 + G.im ^ 2)) ≤
        copyT τ A j * (σ * (G.re ^ 2 + G.im ^ 2)) :=
      mul_le_mul_of_nonneg_right hp32 (by positivity)
    nlinarith
  · intro a c ha hc
    exact sl_cAp_three hSh ha hc

end StrongLinks

end Anderson2D.Variation
