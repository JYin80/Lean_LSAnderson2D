module

public import Anderson2D.Scatter.Angular
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The deleted arc and sums of shifts, §38.2.5

The bound (38.25) on the closure mean of a root with `Im G ≥ b |G|²` under the truncated
Cauchy law, and the tail and second moment (38.26) of sums of independent truncated shifts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

open Anderson2D.Transmission

section Cutoff

variable {χ : ℝ → ℝ}

/-- A cutoff is even: `χ(|y|) = χ(y)`. -/
private theorem dArc_chi_abs (hχ : IsShiftCutoff χ) (y : ℝ) : χ |y| = χ y := by
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, hχ.1]

/-- A cutoff vanishes on `|y| ≥ 1`. -/
private theorem dArc_chi_eq_zero (hχ : IsShiftCutoff χ) {y : ℝ} (hy : 1 ≤ |y|) : χ y = 0 := by
  rcases hy.lt_or_eq with hy | hy
  · exact hχ.2.2.2.2 y hy
  obtain ⟨K, hK⟩ := hχ.2.1
  by_contra hne
  have hpos : 0 < |χ y| := abs_pos.2 hne
  set ε := |χ y| / (2 * ((K : ℝ) + 1)) with hε_def
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hε : 0 < ε := by positivity
  have h1 : χ (y * (1 + ε)) = 0 := by
    apply hχ.2.2.2.2
    rw [abs_mul, ← hy, abs_of_pos (by linarith)]
    linarith
  have h2 := hK.dist_le_mul y (y * (1 + ε))
  rw [h1, Real.dist_eq, Real.dist_eq, sub_zero,
    show y - y * (1 + ε) = -(y * ε) by ring, abs_neg, abs_mul, ← hy, abs_of_pos hε, one_mul] at h2
  have h3 : (K : ℝ) * ε < |χ y| := by
    rw [hε_def, mul_div_assoc']
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- A cutoff takes values in `[0, 1]`. -/
private theorem dArc_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
  rw [← dArc_chi_abs hχ y]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have ha : |y| ∈ Set.Ici (0 : ℝ) := abs_nonneg y
  have h2 : |y| + 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; positivity
  constructor
  · have := hχ.2.2.1 ha h2 (by linarith)
    rw [dArc_chi_eq_zero hχ (by rw [abs_of_nonneg h2]; linarith [abs_nonneg y])] at this
    exact this
  · have := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at this

/-- A cutoff is measurable. -/
private theorem dArc_chi_measurable (hχ : IsShiftCutoff χ) : Measurable χ := by
  obtain ⟨K, hK⟩ := hχ.2.1
  exact hK.continuous.measurable

/-- The weight `χ(y/A)` is measurable. -/
private theorem dArc_chiA_measurable (hχ : IsShiftCutoff χ) (A : ℝ) :
    Measurable fun y : ℝ => χ (y / A) :=
  (dArc_chi_measurable hχ).comp (measurable_id.div_const A)

/-- `χ(y/A) = 1` for `|y| ≤ A/2`. -/
private theorem dArc_chi_one (hχ : IsShiftCutoff χ) {A y : ℝ} (hA : 0 < A) (hy : |y| ≤ A / 2) :
    χ (y / A) = 1 := by
  apply hχ.2.2.2.1
  rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
  linarith

/-- `χ(y/A) = 0` for `|y| > A`. -/
private theorem dArc_chi_zero (hχ : IsShiftCutoff χ) {A y : ℝ} (hA : 0 < A) (hy : A < |y|) :
    χ (y / A) = 0 := by
  apply hχ.2.2.2.2
  rw [abs_div, abs_of_pos hA, lt_div_iff₀ hA]
  linarith

end Cutoff

section Cauchy

/-- Integrals under the Cauchy law of positive scale against its density. -/
private theorem dArc_cauchy_integral {b : NNReal} (hb : b ≠ 0) (f : ℝ → ℝ) :
    ∫ y, f y ∂(cauchyMeasure 0 b) = ∫ y, cauchyPDFReal 0 b y * f y := by
  rw [cauchyMeasure_of_scale_ne_zero 0 hb,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  ext y
  rw [cauchyPDF, ENNReal.toReal_ofReal (cauchyPDF_pos 0 hb y).le, smul_eq_mul]

/-- The Cauchy mass of `[-T, T]` is `(2/π) arctan(T/b)`. -/
private theorem dArc_cauchy_core {b : NNReal} (hb : b ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    ∫ y, Set.indicator {y : ℝ | |y| ≤ T} (fun _ => (1 : ℝ)) y ∂(cauchyMeasure 0 b) =
      2 / Real.pi * Real.arctan (T / b) := by
  have hb0 : (0 : ℝ) < b := by positivity
  rw [dArc_cauchy_integral hb]
  have hset : {y : ℝ | |y| ≤ T} = Set.Icc (-T) T := by
    ext y
    simp [abs_le]
  have hfun : (fun y => cauchyPDFReal 0 b y * Set.indicator {y : ℝ | |y| ≤ T}
      (fun _ => (1 : ℝ)) y) = Set.indicator (Set.Icc (-T) T) (cauchyPDFReal 0 b) := by
    ext y
    rw [hset]
    by_cases h : y ∈ Set.Icc (-T) T <;> simp [h]
  rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => Real.arctan (y / b) / Real.pi)]
  · simp only [neg_div, Real.arctan_neg]
    ring
  · intro y _
    have h1 := ((Real.hasDerivAt_arctan (y / b)).comp y
      ((hasDerivAt_id y).div_const (b : ℝ))).div_const Real.pi
    refine h1.congr_deriv ?_
    rw [cauchyPDFReal_def, sub_zero]
    field_simp
    ring
  · exact (integrable_cauchyPDFReal 0).intervalIntegrable

/-- The Cauchy tail: `Pr(|y| > T) ≤ (2/π) b/T`. -/
private theorem dArc_cauchy_tail (b : NNReal) {T : ℝ} (hT : 0 < T) :
    ∫ y, Set.indicator {y : ℝ | T < |y|} (fun _ => (1 : ℝ)) y ∂(cauchyMeasure 0 b) ≤
      2 / Real.pi * (b / T) := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, integral_dirac]
    simp [not_lt.2 hT.le]
  have hfun : Set.indicator {y : ℝ | T < |y|} (fun _ => (1 : ℝ)) =
      fun y => 1 - Set.indicator {y : ℝ | |y| ≤ T} (fun _ => (1 : ℝ)) y := by
    ext y
    by_cases h : T < |y|
    · simp [h, not_le.2 h]
    · simp [h, not_lt.1 h]
  have hmeas : MeasurableSet {y : ℝ | |y| ≤ T} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [hfun, integral_sub (integrable_const _) ((integrable_const _).indicator hmeas),
    dArc_cauchy_core hb hT.le, integral_const, probReal_univ, one_smul]
  have hb0 : (0 : ℝ) < b := by positivity
  have hinv := Real.arctan_inv_of_pos (div_pos hT hb0)
  rw [inv_div] at hinv
  have hle := Real.arctan_le_self (div_pos hb0 hT).le
  have hπ := Real.pi_pos
  have : 1 - 2 / Real.pi * Real.arctan (T / b) = 2 / Real.pi * Real.arctan (b / T) := by
    rw [hinv]
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- `∫ y² 1_{|y| ≤ h} dCauchy(0, b) ≤ 2hb/π`. -/
private theorem dArc_cauchy_trunc_sq (b : NNReal) {h : ℝ} (hh : 0 < h) :
    ∫ y, Set.indicator (Set.Icc (-h) h) (fun y => y) y ^ 2 ∂(cauchyMeasure 0 b) ≤
      2 * h * b / Real.pi := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, integral_dirac]
    simp
  have hb0 : (0 : ℝ) < b := by positivity
  rw [dArc_cauchy_integral hb]
  have hbound : ∀ y, cauchyPDFReal 0 b y * Set.indicator (Set.Icc (-h) h) (fun y => y) y ^ 2 ≤
      Set.indicator (Set.Icc (-h) h) (fun _ => (b : ℝ) / Real.pi) y := by
    intro y
    by_cases hy : y ∈ Set.Icc (-h) h
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, cauchyPDFReal_def, sub_zero]
      have hpos : 0 < y ^ 2 + (b : ℝ) ^ 2 := by positivity
      have key : y ^ 2 * (y ^ 2 + (b : ℝ) ^ 2)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hpos]
        nlinarith [sq_nonneg (b : ℝ)]
      calc Real.pi⁻¹ * (b : ℝ) * (y ^ 2 + (b : ℝ) ^ 2)⁻¹ * y ^ 2
          = (b : ℝ) / Real.pi * (y ^ 2 * (y ^ 2 + (b : ℝ) ^ 2)⁻¹) := by ring
        _ ≤ (b : ℝ) / Real.pi * 1 :=
          mul_le_mul_of_nonneg_left key (div_nonneg hb0.le Real.pi_pos.le)
        _ = (b : ℝ) / Real.pi := mul_one _
    · simp [Set.indicator_of_notMem hy]
  calc ∫ y, cauchyPDFReal 0 b y * Set.indicator (Set.Icc (-h) h) (fun y => y) y ^ 2
      ≤ ∫ y, Set.indicator (Set.Icc (-h) h) (fun _ => (b : ℝ) / Real.pi) y := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) ?_ (ae_of_all _ hbound)
        · exact mul_nonneg (cauchyPDF_pos 0 hb y).le (sq_nonneg _)
        · exact (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
    _ = 2 * h * b / Real.pi := by
        rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
          smul_eq_mul]
        ring

end Cauchy

section Law

variable {χ : ℝ → ℝ}

/-- The weight `χ(y/A)` is integrable under the Cauchy law. -/
private theorem dArc_chi_integrable (hχ : IsShiftCutoff χ) (A : ℝ) (b : NNReal) :
    Integrable (fun y => χ (y / A)) (cauchyMeasure 0 b) :=
  Integrable.of_bound (dArc_chiA_measurable hχ A).aestronglyMeasurable 1
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (dArc_chi_mem hχ _).1]
      exact (dArc_chi_mem hχ _).2)

/-- Integrals under the law (37.3): `∫ f dν = Z⁻¹ ∫ χ(y/A) f(y) dCauchy(0, b)`. -/
private theorem dArc_shiftLaw_integral (hχ : IsShiftCutoff χ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : ℝ) (b : NNReal) (f : ℝ → E) :
    ∫ y, f y ∂(shiftLaw χ A b) =
      (angular_Z χ A b)⁻¹ • ∫ y, χ (y / A) • f y ∂(cauchyMeasure 0 b) := by
  have hm : Measurable fun y : ℝ => ENNReal.ofReal (χ (y / A)) :=
    ENNReal.measurable_ofReal.comp (dArc_chiA_measurable hχ A)
  have hZ : 0 ≤ angular_Z χ A b := integral_nonneg fun y => (dArc_chi_mem hχ _).1
  unfold shiftLaw
  simp only
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (dArc_chi_integrable hχ A b)
      (ae_of_all _ fun y => (dArc_chi_mem hχ _).1), ENNReal.toReal_inv]
  change (ENNReal.ofReal (angular_Z χ A b)).toReal⁻¹ • _ = _
  rw [ENNReal.toReal_ofReal hZ]
  congr 1
  congr 1
  ext y
  rw [ENNReal.toReal_ofReal (dArc_chi_mem hχ _).1]

/-- The law (37.3) is a probability measure once `Z > 0`. -/
private theorem dArc_isProb (hχ : IsShiftCutoff χ) {A : ℝ} {b : NNReal}
    (hZ : 0 < angular_Z χ A b) : IsProbabilityMeasure (shiftLaw χ A b) := by
  constructor
  unfold shiftLaw
  simp only
  rw [smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (dArc_chi_integrable hχ A b)
      (ae_of_all _ fun y => (dArc_chi_mem hχ _).1), smul_eq_mul]
  change (ENNReal.ofReal (angular_Z χ A b))⁻¹ * ENNReal.ofReal (angular_Z χ A b) = 1
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hZ).ne' ENNReal.ofReal_ne_top

/-- The law (37.3) gives no mass to `|y| > A`. -/
private theorem dArc_shiftLaw_support (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) (b : NNReal) :
    shiftLaw χ A b {y | A < |y|} = 0 := by
  have hs : MeasurableSet {y : ℝ | A < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  unfold shiftLaw
  simp only
  rw [smul_apply, withDensity_apply _ hs, smul_eq_mul]
  have h0 : ∫⁻ y in {y | A < |y|}, ENNReal.ofReal (χ (y / A)) ∂cauchyMeasure 0 b = 0 := by
    rw [setLIntegral_congr_fun hs (g := fun _ => 0)
      (fun y hy => by simp only; rw [dArc_chi_zero hχ hA hy, ENNReal.ofReal_zero])]
    simp
  rw [h0, mul_zero]

/-- `Z ≥ 1 - (2/π)(2b/A)`. -/
private theorem dArc_Z_ge (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) (b : NNReal) :
    1 - 2 / Real.pi * (2 * b / A) ≤ angular_Z χ A b := by
  have hmeas : MeasurableSet {y : ℝ | A / 2 < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have htail := dArc_cauchy_tail b (half_pos hA)
  rw [show (b : ℝ) / (A / 2) = 2 * b / A by field_simp] at htail
  have hle : ∀ y, 1 - Set.indicator {y : ℝ | A / 2 < |y|} (fun _ => (1 : ℝ)) y ≤ χ (y / A) := by
    intro y
    by_cases hy : A / 2 < |y|
    · rw [Set.indicator_of_mem (show y ∈ {y : ℝ | A / 2 < |y|} from hy), sub_self]
      exact (dArc_chi_mem hχ _).1
    · rw [Set.indicator_of_notMem (show y ∉ {y : ℝ | A / 2 < |y|} from hy), sub_zero,
        dArc_chi_one hχ hA (not_lt.1 hy)]
  have hint : Integrable (Set.indicator {y : ℝ | A / 2 < |y|} (fun _ => (1 : ℝ)))
      (cauchyMeasure 0 b) := (integrable_const _).indicator hmeas
  calc 1 - 2 / Real.pi * (2 * b / A)
      ≤ 1 - ∫ y, Set.indicator {y : ℝ | A / 2 < |y|} (fun _ => (1 : ℝ)) y
          ∂(cauchyMeasure 0 b) := by linarith
    _ = ∫ y, (1 - Set.indicator {y : ℝ | A / 2 < |y|} (fun _ => (1 : ℝ)) y)
          ∂(cauchyMeasure 0 b) := by
        rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul]
    _ ≤ angular_Z χ A b :=
        integral_mono ((integrable_const _).sub hint) (dArc_chi_integrable hχ A b) hle

/-- `Z ≥ 1/4` when `b ≤ A`. -/
private theorem dArc_Z_quarter (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) {b : NNReal}
    (hbA : (b : ℝ) ≤ A) : 1 / 4 ≤ angular_Z χ A b := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [angular_Z, cauchyMeasure_zero_scale, integral_dirac, zero_div,
      hχ.2.2.2.1 0 (by norm_num)]
    norm_num
  have hb0 : (0 : ℝ) < b := by positivity
  have hmeas : MeasurableSet {y : ℝ | |y| ≤ A / 2} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hle : ∀ y, Set.indicator {y : ℝ | |y| ≤ A / 2} (fun _ => (1 : ℝ)) y ≤ χ (y / A) := by
    intro y
    by_cases hy : |y| ≤ A / 2
    · rw [Set.indicator_of_mem (show y ∈ {y : ℝ | |y| ≤ A / 2} from hy), dArc_chi_one hχ hA hy]
    · rw [Set.indicator_of_notMem (show y ∉ {y : ℝ | |y| ≤ A / 2} from hy)]
      exact (dArc_chi_mem hχ _).1
  have hcore := dArc_cauchy_core hb (half_pos hA).le
  have hmono : Real.arctan 2⁻¹ ≤ Real.arctan (A / 2 / b) := by
    rw [Real.arctan_le_arctan_iff, le_div_iff₀ hb0]
    linarith
  have h8 : Real.pi / 8 ≤ Real.arctan 2⁻¹ := by
    have h := Real.two_mul_arctan_inv_2_sub_arctan_inv_7
    have h7 : 0 ≤ Real.arctan 7⁻¹ := Real.arctan_nonneg.2 (by norm_num)
    linarith
  have hπ := Real.pi_pos
  calc (1 : ℝ) / 4 = 2 / Real.pi * (Real.pi / 8) := by field_simp; ring
    _ ≤ 2 / Real.pi * Real.arctan (A / 2 / b) :=
        mul_le_mul_of_nonneg_left (h8.trans hmono) (by positivity)
    _ = ∫ y, Set.indicator {y : ℝ | |y| ≤ A / 2} (fun _ => (1 : ℝ)) y ∂(cauchyMeasure 0 b) :=
        hcore.symm
    _ ≤ angular_Z χ A b :=
        integral_mono ((integrable_const _).indicator hmeas) (dArc_chi_integrable hχ A b) hle

end Law

section Single

variable {χ : ℝ → ℝ}

/-- The truncation `y 1_{|y| ≤ h}` is bounded by `h`. -/
private theorem dArc_trunc_abs {h : ℝ} (hh : 0 ≤ h) (y : ℝ) :
    |Set.indicator (Set.Icc (-h) h) (fun y => y) y| ≤ h := by
  by_cases hy : y ∈ Set.Icc (-h) h
  · rw [Set.indicator_of_mem hy, abs_le]
    exact hy
  · rw [Set.indicator_of_notMem hy, abs_zero]
    exact hh

/-- The truncation `y 1_{|y| ≤ h}` is measurable. -/
private theorem dArc_trunc_measurable (h : ℝ) :
    Measurable (Set.indicator (Set.Icc (-h) h) (fun y : ℝ => y)) :=
  measurable_id.indicator measurableSet_Icc

/-- The truncation `y 1_{|y| ≤ h}` is odd. -/
private theorem dArc_trunc_neg (h y : ℝ) :
    Set.indicator (Set.Icc (-h) h) (fun y : ℝ => y) (-y) =
      -Set.indicator (Set.Icc (-h) h) (fun y : ℝ => y) y := by
  have hiff : -y ∈ Set.Icc (-h) h ↔ y ∈ Set.Icc (-h) h := by
    simp only [Set.mem_Icc]
    constructor <;> intro hy <;> constructor <;> linarith [hy.1, hy.2]
  by_cases hy : y ∈ Set.Icc (-h) h
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hiff.2 hy)]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h' => hy (hiff.1 h')), neg_zero]

/-- One tail of the law (37.3): `ν_b(|y| > h) ≤ 4b/h` when `b ≤ A`. -/
private theorem dArc_law_tail (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) {b : NNReal}
    (hbA : (b : ℝ) ≤ A) {h : ℝ} (hh : 0 < h) :
    (shiftLaw χ A b).real {y | h < |y|} ≤ 4 * b / h := by
  have hmeas : MeasurableSet {y : ℝ | h < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hZ := dArc_Z_quarter hχ hA hbA
  have hZpos : 0 < angular_Z χ A b := by linarith
  have hZinv : (angular_Z χ A b)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ hZpos (by norm_num)]
    linarith
  rw [← integral_indicator_one hmeas, dArc_shiftLaw_integral hχ, smul_eq_mul]
  have hint : Integrable (Set.indicator {y : ℝ | h < |y|} (fun _ => (1 : ℝ)))
      (cauchyMeasure 0 b) := (integrable_const _).indicator hmeas
  have hind : ∀ y, 0 ≤ Set.indicator {y : ℝ | h < |y|} (1 : ℝ → ℝ) y :=
    fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y
  have h1 : ∫ y, χ (y / A) • Set.indicator {y : ℝ | h < |y|} (1 : ℝ → ℝ) y ∂cauchyMeasure 0 b ≤
      ∫ y, Set.indicator {y : ℝ | h < |y|} (fun _ => (1 : ℝ)) y ∂cauchyMeasure 0 b := by
    refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) hint (ae_of_all _ fun y => ?_)
    · exact smul_nonneg (dArc_chi_mem hχ _).1 (hind y)
    · change χ (y / A) * Set.indicator {y : ℝ | h < |y|} (1 : ℝ → ℝ) y ≤
        Set.indicator {y : ℝ | h < |y|} (1 : ℝ → ℝ) y
      exact mul_le_of_le_one_left (hind y) (dArc_chi_mem hχ _).2
  have hn : 0 ≤ ∫ y, χ (y / A) • Set.indicator {y : ℝ | h < |y|} (1 : ℝ → ℝ) y
      ∂cauchyMeasure 0 b :=
    integral_nonneg fun y => smul_nonneg (dArc_chi_mem hχ _).1 (hind y)
  have h2 := dArc_cauchy_tail b hh
  have hπ := Real.two_le_pi
  have h3 : 2 / Real.pi * (b / h) ≤ b / h := by
    have : 2 / Real.pi ≤ 1 := by rw [div_le_one (by linarith)]; exact hπ
    exact mul_le_of_le_one_left (by positivity) this
  calc (angular_Z χ A b)⁻¹ * ∫ y, χ (y / A) • Set.indicator {y : ℝ | h < |y|} (1 : ℝ → ℝ) y
        ∂cauchyMeasure 0 b
      ≤ 4 * (b / h) := mul_le_mul hZinv (h1.trans (h2.trans h3)) hn (by norm_num)
    _ = 4 * b / h := by ring

/-- The truncated second moment of the law (37.3): `𝖤 y² 1_{|y| ≤ h} ≤ 4hb` when `b ≤ A`. -/
private theorem dArc_law_trunc_sq (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) {b : NNReal}
    (hbA : (b : ℝ) ≤ A) {h : ℝ} (hh : 0 < h) :
    ∫ y, Set.indicator (Set.Icc (-h) h) (fun y => y) y ^ 2 ∂(shiftLaw χ A b) ≤ 4 * h * b := by
  have hZ := dArc_Z_quarter hχ hA hbA
  have hZpos : 0 < angular_Z χ A b := by linarith
  have hZinv : (angular_Z χ A b)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ hZpos (by norm_num)]
    linarith
  rw [dArc_shiftLaw_integral hχ, smul_eq_mul]
  have hint : Integrable (fun y => Set.indicator (Set.Icc (-h) h) (fun y : ℝ => y) y ^ 2)
      (cauchyMeasure 0 b) :=
    Integrable.of_bound ((dArc_trunc_measurable h).pow_const 2).aestronglyMeasurable (h ^ 2)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (dArc_trunc_abs hh.le y) 2)
  have h1 : ∫ y, χ (y / A) • Set.indicator (Set.Icc (-h) h) (fun y : ℝ => y) y ^ 2
      ∂cauchyMeasure 0 b ≤
      ∫ y, Set.indicator (Set.Icc (-h) h) (fun y : ℝ => y) y ^ 2 ∂cauchyMeasure 0 b := by
    refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) hint (ae_of_all _ fun y => ?_)
    · exact smul_nonneg (dArc_chi_mem hχ _).1 (sq_nonneg _)
    · change χ (y / A) * Set.indicator (Set.Icc (-h) h) (fun y : ℝ => y) y ^ 2 ≤
        Set.indicator (Set.Icc (-h) h) (fun y : ℝ => y) y ^ 2
      exact mul_le_of_le_one_left (sq_nonneg _) (dArc_chi_mem hχ _).2
  have hn : 0 ≤ ∫ y, χ (y / A) • Set.indicator (Set.Icc (-h) h) (fun y : ℝ => y) y ^ 2
      ∂cauchyMeasure 0 b :=
    integral_nonneg fun y => smul_nonneg (dArc_chi_mem hχ _).1 (sq_nonneg _)
  have h2 := dArc_cauchy_trunc_sq b hh
  have hπ := Real.two_le_pi
  have h3 : 2 * h * b / Real.pi ≤ h * b := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hh.le b.coe_nonneg]
  calc (angular_Z χ A b)⁻¹ * ∫ y, χ (y / A) • Set.indicator (Set.Icc (-h) h) (fun y : ℝ => y) y ^ 2
        ∂cauchyMeasure 0 b
      ≤ 4 * (h * b) := mul_le_mul hZinv (h1.trans (h2.trans h3)) hn (by norm_num)
    _ = 4 * h * b := by ring

/-- The truncation has mean zero under the law (37.3), which is symmetric. -/
private theorem dArc_law_trunc_mean (hχ : IsShiftCutoff χ) (A : ℝ) (b : NNReal) (h : ℝ) :
    ∫ y, Set.indicator (Set.Icc (-h) h) (fun y => y) y ∂(shiftLaw χ A b) = 0 := by
  rw [dArc_shiftLaw_integral hχ]
  suffices hs : ∫ y, χ (y / A) • Set.indicator (Set.Icc (-h) h) (fun y : ℝ => y) y
      ∂cauchyMeasure 0 b = 0 by
    rw [hs, smul_zero]
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, integral_dirac]
    simp
  rw [dArc_cauchy_integral hb]
  set F := fun y => cauchyPDFReal 0 b y *
    (χ (y / A) • Set.indicator (Set.Icc (-h) h) (fun y : ℝ => y) y) with hF
  have hodd : ∀ y, F (-y) = -F y := by
    intro y
    simp only [hF, cauchyPDFReal_def, smul_eq_mul, neg_div, hχ.1, dArc_trunc_neg]
    ring
  have h := integral_neg_eq_self F volume
  simp only [hodd, integral_neg] at h
  change ∫ y, F y = 0
  linarith

end Single

section Product

/-- For independent coordinates and a bounded measurable `g` of mean zero under each law,
`𝖤(Σ_{k ∈ S} g(y_k))² = Σ_{k ∈ S} 𝖤 g(y_k)²`. -/
private theorem dArc_pi_sq {n : ℕ} (ν : Fin n → Measure ℝ) [∀ k, IsProbabilityMeasure (ν k)]
    {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M)
    (h0 : ∀ k, ∫ y, g y ∂(ν k) = 0) (S : Finset (Fin n)) :
    ∫ y, (∑ k ∈ S, g (y k)) ^ 2 ∂(Measure.pi ν) = ∑ k ∈ S, ∫ y, g y ^ 2 ∂(ν k) := by
  have hint : ∀ k l, Integrable (fun y : Fin n → ℝ => g (y k) * g (y l)) (Measure.pi ν) := by
    intro k l
    refine Integrable.of_bound ((hg.comp (measurable_pi_apply k)).mul
      (hg.comp (measurable_pi_apply l))).aestronglyMeasurable (M * M) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM _) (hM _) (abs_nonneg _) ((abs_nonneg _).trans (hM 0))
  have hind := iIndepFun_pi (μ := ν) (X := fun _ => g) (fun _ => hg.aemeasurable)
  have hmean : ∀ k, ∫ y, g (y k) ∂(Measure.pi ν) = 0 := fun k => by
    rw [integral_comp_eval (μ := ν) (f := g) hg.aestronglyMeasurable]
    exact h0 k
  have hpair : ∀ k l, ∫ y, g (y k) * g (y l) ∂(Measure.pi ν) =
      if k = l then ∫ y, g y ^ 2 ∂(ν k) else 0 := by
    intro k l
    split_ifs with hkl
    · subst hkl
      have : (fun y : Fin n → ℝ => g (y k) * g (y k)) = fun y => (fun x => g x ^ 2) (y k) := by
        ext y
        ring
      rw [this]
      exact integral_comp_eval (μ := ν) ((hg.pow_const 2).aestronglyMeasurable)
    · rw [(hind.indepFun hkl).integral_fun_mul_eq_mul_integral
        (hg.comp (measurable_pi_apply k)).aestronglyMeasurable
        (hg.comp (measurable_pi_apply l)).aestronglyMeasurable]
      change (∫ y, g (y k) ∂(Measure.pi ν)) * ∫ y, g (y l) ∂(Measure.pi ν) = 0
      rw [hmean k, zero_mul]
  calc ∫ y, (∑ k ∈ S, g (y k)) ^ 2 ∂(Measure.pi ν)
      = ∫ y, ∑ k ∈ S, ∑ l ∈ S, g (y k) * g (y l) ∂(Measure.pi ν) := by
        congr 1
        ext y
        rw [sq, Finset.sum_mul_sum]
    _ = ∑ k ∈ S, ∑ l ∈ S, ∫ y, g (y k) * g (y l) ∂(Measure.pi ν) := by
        rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ fun l _ => hint k l]
    _ = ∑ k ∈ S, ∫ y, g y ^ 2 ∂(ν k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [hpair]
        rw [Finset.sum_ite_eq S k]
        simp [hk]

end Product

section Arc

/-- `|1 - z| ≤ 2b/|y|` for `z = (y + ib)/(y - ib)`. -/
private theorem dArc_one_sub_phase {b : ℝ} (hb : 0 < b) {y : ℝ} (hy : y ≠ 0) :
    ‖1 - closePhase b y‖ ≤ 2 * b / |y| := by
  have hne : (y : ℂ) - b * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have heq : 1 - closePhase b y = -(2 * b * Complex.I) / ((y : ℂ) - b * Complex.I) := by
    rw [closePhase, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
    ring
  have hre : |y| ≤ ‖(y : ℂ) - b * Complex.I‖ := by
    have := Complex.abs_re_le_norm ((y : ℂ) - b * Complex.I)
    simpa using this
  have hypos : 0 < |y| := abs_pos.2 hy
  rw [heq, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hb, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_left (by positivity) hypos hre

/-- On the deleted arc `|y| > A/2`, with `s = 1 + 2ibG`, `|s| ≤ 1` and `A|G| ≥ 8`:
`|1 - sz| ≥ (3/2) b|G|`, so `|γ| ≤ 2/(3b|G|)`. -/
private theorem dArc_gamma_arc {b A : ℝ} {G : ℂ} (hb : 0 < b) (hA : 0 < A)
    (hs1 : ‖1 + 2 * Complex.I * b * G‖ ≤ 1) (hAG : 8 ≤ A * ‖G‖) {y : ℝ} (hy : A / 2 < |y|) :
    ‖closeGamma (1 + 2 * Complex.I * b * G) (closePhase b y)‖ ≤ 2 / (3 * b * ‖G‖) := by
  set s : ℂ := 1 + 2 * Complex.I * b * G with hs_def
  set z : ℂ := closePhase b y with hz_def
  have hGpos : 0 < ‖G‖ := by
    by_contra h
    have h0 : ‖G‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0, mul_zero] at hAG
    norm_num at hAG
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
    linarith
  have hypos : 0 < |y| := abs_pos.2 hy0
  have hz1 : ‖z‖ = 1 := norm_closePhase hb y
  have h1s : ‖1 - s‖ = 2 * b * ‖G‖ := by
    rw [hs_def, show (1 : ℂ) - (1 + 2 * Complex.I * b * G) = -(2 * b * Complex.I * G) by ring,
      norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hb, Complex.norm_ofNat]
    ring
  have h1z : ‖1 - z‖ ≤ b * ‖G‖ / 2 := by
    refine (dArc_one_sub_phase hb hy0).trans ?_
    rw [div_le_div_iff₀ hypos (by norm_num)]
    nlinarith [mul_pos hb hGpos]
  have hsz : ‖s * (1 - z)‖ ≤ b * ‖G‖ / 2 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans h1z
  have hden : 3 / 2 * (b * ‖G‖) ≤ ‖1 - s * z‖ := by
    have := norm_sub_le (1 - s * z) (s * (1 - z))
    rw [show 1 - s * z - s * (1 - z) = 1 - s by ring, h1s] at this
    linarith
  have hdpos : 0 < ‖1 - s * z‖ := lt_of_lt_of_le (by positivity) hden
  rw [closeGamma, norm_div, hz1, div_le_div_iff₀ hdpos (by positivity)]
  linarith

end Arc

/-- (38.25) in the form used by §41.2: for a root with `Im G ≥ b |G|²`,
`|μ| ≤ C min(1, 1/(A_* |G|))` with `s = 1 + 2ibG`. -/
theorem deleted_arc {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ b A : ℝ, 0 < b → 0 < A → b / A ≤ c₀ →
      ∀ G : ℂ, b * ‖G‖ ^ 2 ≤ G.im →
        ‖closeMean (shiftLaw χ A b.toNNReal) b (1 + 2 * Complex.I * b * G)‖ ≤
          C * min 1 (1 / (A * ‖G‖)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hmom⟩ := angular_moments hχ
  refine ⟨min c₁ (1 / 4), max (8 * C₁) 3, lt_min hc₁ (by norm_num),
    lt_max_of_lt_right (by norm_num), ?_⟩
  intro b A hb hA hbA G hG
  have hCpos : 0 ≤ max (8 * C₁) 3 := le_max_of_le_right (by norm_num)
  have hmin0 : 0 ≤ min 1 (1 / (A * ‖G‖)) := le_min zero_le_one (by positivity)
  have hsq : ‖1 + 2 * Complex.I * b * G‖ ^ 2 = 1 - 4 * b * (G.im - b * ‖G‖ ^ 2) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hs1 : ‖1 + 2 * Complex.I * b * G‖ ≤ 1 := by
    have h2 : ‖1 + 2 * Complex.I * b * G‖ ^ 2 ≤ 1 := by
      rw [hsq]
      nlinarith
    nlinarith [norm_nonneg (1 + 2 * Complex.I * b * G)]
  by_cases hs_eq : ‖1 + 2 * Complex.I * b * G‖ = 1
  · simp only [closeMean, hs_eq, ↓reduceIte, norm_zero]
    positivity
  have hs : ‖1 + 2 * Complex.I * b * G‖ < 1 := lt_of_le_of_ne hs1 hs_eq
  have hG0 : G ≠ 0 := by
    rintro rfl
    apply hs_eq
    simp
  have hGpos : 0 < ‖G‖ := norm_pos_iff.2 hG0
  have hAGpos : 0 < A * ‖G‖ := mul_pos hA hGpos
  by_cases hAG : A * ‖G‖ < 8
  · have hμ := (hmom b A hb hA (hbA.trans (min_le_left _ _)) _ hs).2.1
    have hmin : 1 / 8 ≤ min 1 (1 / (A * ‖G‖)) :=
      le_min (by norm_num) (one_div_le_one_div_of_le hAGpos hAG.le)
    calc _ ≤ C₁ := hμ
      _ = 8 * C₁ * (1 / 8) := by ring
      _ ≤ max (8 * C₁) 3 * min 1 (1 / (A * ‖G‖)) :=
        mul_le_mul (le_max_left _ _) hmin (by norm_num) hCpos
  replace hAG := not_lt.1 hAG
  have hmin : min 1 (1 / (A * ‖G‖)) = 1 / (A * ‖G‖) :=
    min_eq_right (by rw [div_le_one hAGpos]; linarith)
  rw [hmin]
  set s : ℂ := 1 + 2 * Complex.I * b * G with hs_def
  have hbn : ((b.toNNReal : NNReal) : ℝ) = b := Real.coe_toNNReal _ hb.le
  have hπ := Real.two_le_pi
  have hw : b / A ≤ 1 / 4 := hbA.trans (min_le_right _ _)
  have hZ : 1 / 2 ≤ angular_Z χ A b.toNNReal := by
    have h := dArc_Z_ge hχ hA b.toNNReal
    rw [hbn] at h
    have h2 : 2 / Real.pi * (2 * b / A) ≤ 2 * b / A := by
      have : 2 / Real.pi ≤ 1 := by rw [div_le_one (by linarith)]; exact hπ
      exact mul_le_of_le_one_left (by positivity) this
    have h3 : 2 * b / A ≤ 1 / 2 := by
      rw [mul_div_assoc]
      linarith
    linarith
  have hZpos : 0 < angular_Z χ A b.toNNReal := by linarith
  have hcau : ∫ y, closeGamma s (closePhase b y) ∂(cauchyMeasure 0 b.toNNReal) = 0 := by
    have h := closeMean_cauchy hb hs
    simpa only [closeMean, hs_eq, ↓reduceIte] using h
  have hγmeas : Measurable fun y => closeGamma s (closePhase b y) := by
    unfold closeGamma closePhase
    fun_prop
  have hγbound : ∀ y, ‖closeGamma s (closePhase b y)‖ ≤ 1 / (1 - ‖s‖) := by
    intro y
    have hz1 : ‖closePhase b y‖ = 1 := norm_closePhase hb y
    have hden : 1 - ‖s‖ ≤ ‖1 - s * closePhase b y‖ := by
      have := norm_sub_norm_le (1 : ℂ) (s * closePhase b y)
      rw [norm_one, norm_mul, hz1, mul_one] at this
      exact this
    rw [closeGamma, norm_div, hz1]
    exact one_div_le_one_div_of_le (by linarith) hden
  have hγint : Integrable (fun y => closeGamma s (closePhase b y)) (cauchyMeasure 0 b.toNNReal) :=
    Integrable.of_bound hγmeas.aestronglyMeasurable _ (ae_of_all _ hγbound)
  have hχγint : Integrable (fun y => χ (y / A) • closeGamma s (closePhase b y))
      (cauchyMeasure 0 b.toNNReal) := by
    refine Integrable.of_bound ((dArc_chiA_measurable hχ A).smul hγmeas).aestronglyMeasurable
      (1 / (1 - ‖s‖)) (ae_of_all _ fun y => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (dArc_chi_mem hχ _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (dArc_chi_mem hχ _).2).trans (hγbound y)
  have hmeas : MeasurableSet {y : ℝ | A / 2 < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hpt : ∀ y, ‖(χ (y / A) - 1) • closeGamma s (closePhase b y)‖ ≤
      Set.indicator {y : ℝ | A / 2 < |y|} (fun _ => 2 / (3 * b * ‖G‖)) y := by
    intro y
    by_cases hy : A / 2 < |y|
    · rw [Set.indicator_of_mem (show y ∈ {y : ℝ | A / 2 < |y|} from hy), norm_smul,
        Real.norm_eq_abs]
      have hc : |χ (y / A) - 1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [(dArc_chi_mem hχ (y / A)).1, (dArc_chi_mem hχ (y / A)).2]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans
        (dArc_gamma_arc hb hA hs1 hAG hy)
    · rw [Set.indicator_of_notMem (show y ∉ {y : ℝ | A / 2 < |y|} from hy),
        dArc_chi_one hχ hA (not_lt.1 hy), sub_self, zero_smul, norm_zero]
  have hdiff : ∫ y, χ (y / A) • closeGamma s (closePhase b y) ∂(cauchyMeasure 0 b.toNNReal) =
      ∫ y, (χ (y / A) - 1) • closeGamma s (closePhase b y) ∂(cauchyMeasure 0 b.toNNReal) := by
    have : (fun y => (χ (y / A) - 1) • closeGamma s (closePhase b y)) =
        fun y => χ (y / A) • closeGamma s (closePhase b y) - closeGamma s (closePhase b y) := by
      ext y
      rw [sub_smul, one_smul]
    rw [this, integral_sub hχγint hγint, hcau, sub_zero]
  have htail : (cauchyMeasure 0 b.toNNReal).real {y : ℝ | A / 2 < |y|} ≤
      2 / Real.pi * (b / (A / 2)) := by
    have h := dArc_cauchy_tail b.toNNReal (half_pos hA)
    rwa [integral_indicator_const _ hmeas, smul_eq_mul, mul_one, hbn] at h
  have hbound : ‖∫ y, (χ (y / A) - 1) • closeGamma s (closePhase b y)
      ∂(cauchyMeasure 0 b.toNNReal)‖ ≤ 2 / (3 * b * ‖G‖) * (2 / Real.pi * (b / (A / 2))) := by
    refine (norm_integral_le_of_norm_le ((integrable_const _).indicator hmeas)
      (ae_of_all _ hpt)).trans ?_
    rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left htail (by positivity)
  have hZinv : (angular_Z χ A b.toNNReal)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hZpos (by norm_num)]
    linarith
  have hfin : 2 * (2 / (3 * b * ‖G‖) * (2 / Real.pi * (b / (A / 2)))) ≤ 3 * (1 / (A * ‖G‖)) := by
    have heq : 2 * (2 / (3 * b * ‖G‖) * (2 / Real.pi * (b / (A / 2)))) =
        16 / (3 * Real.pi) * (1 / (A * ‖G‖)) := by
      field_simp
      ring
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  simp only [closeMean, hs_eq, ↓reduceIte]
  rw [dArc_shiftLaw_integral hχ, hdiff, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hZpos]
  calc (angular_Z χ A b.toNNReal)⁻¹ * ‖∫ y, (χ (y / A) - 1) • closeGamma s (closePhase b y)
        ∂(cauchyMeasure 0 b.toNNReal)‖
      ≤ 2 * (2 / (3 * b * ‖G‖) * (2 / Real.pi * (b / (A / 2)))) :=
        mul_le_mul hZinv hbound (norm_nonneg _) (by norm_num)
    _ ≤ 3 * (1 / (A * ‖G‖)) := hfin
    _ ≤ max (8 * C₁) 3 * (1 / (A * ‖G‖)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- (38.26): for independent shifts with laws `ν_{b_k}`, `Σ b_k ≤ σ ≤ A`, the sum `d`
over any subset has `Pr(|d| > h) ≤ C min(1, σ/h)` and `E d² ≤ C σ A`. -/
theorem shift_sum_tail {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (b : Fin n → NNReal) (σ A h : ℝ), 0 < A →
      (∑ k, (b k : ℝ)) ≤ σ → σ ≤ A → 0 < h → ∀ S : Finset (Fin n),
        (Measure.pi fun k => shiftLaw χ A (b k)).real {y | h < |∑ k ∈ S, y k|} ≤
            C * min 1 (σ / h) ∧
          ∫ y, (∑ k ∈ S, y k) ^ 2 ∂(Measure.pi fun k => shiftLaw χ A (b k)) ≤ C * σ * A := by
  refine ⟨8, by norm_num, fun n b σ A h hA hsum hσA hh S => ?_⟩
  set ν : Fin n → Measure ℝ := fun k => shiftLaw χ A (b k) with hν
  have hbA : ∀ k, (b k : ℝ) ≤ A := fun k =>
    (Finset.single_le_sum (fun j _ => (b j).coe_nonneg) (Finset.mem_univ k)).trans
      (hsum.trans hσA)
  have hprob : ∀ k, IsProbabilityMeasure (ν k) := fun k =>
    dArc_isProb hχ (by linarith [dArc_Z_quarter hχ hA (hbA k)])
  have hSsum : ∑ k ∈ S, (b k : ℝ) ≤ σ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun k _ _ => (b k).coe_nonneg)).trans hsum
  have hσ0 : 0 ≤ σ := (Finset.sum_nonneg fun k _ => (b k).coe_nonneg).trans hsum
  have hsq : ∀ t : ℝ, 0 < t → ∫ y, (∑ k ∈ S, Set.indicator (Set.Icc (-t) t) (fun y => y) (y k)) ^ 2
      ∂(Measure.pi ν) ≤ 4 * t * σ := by
    intro t ht
    rw [dArc_pi_sq ν (dArc_trunc_measurable t) (dArc_trunc_abs ht.le)
      (fun k => dArc_law_trunc_mean hχ A (b k) t) S]
    calc ∑ k ∈ S, ∫ y, Set.indicator (Set.Icc (-t) t) (fun y => y) y ^ 2 ∂(ν k)
        ≤ ∑ k ∈ S, 4 * t * (b k : ℝ) :=
          Finset.sum_le_sum fun k _ => dArc_law_trunc_sq hχ hA (hbA k) ht
      _ = 4 * t * ∑ k ∈ S, (b k : ℝ) := by rw [Finset.mul_sum]
      _ ≤ 4 * t * σ := mul_le_mul_of_nonneg_left hSsum (by positivity)
  constructor
  · have hsub : {y : Fin n → ℝ | h < |∑ k ∈ S, y k|} ⊆
        (⋃ k ∈ S, (fun y : Fin n → ℝ => y k) ⁻¹' {x : ℝ | h < |x|}) ∪
          {y | h ^ 2 ≤ (∑ k ∈ S, Set.indicator (Set.Icc (-h) h) (fun y => y) (y k)) ^ 2} := by
      intro y hy
      by_cases hall : ∀ k ∈ S, |y k| ≤ h
      · right
        have heq : ∑ k ∈ S, Set.indicator (Set.Icc (-h) h) (fun y => y) (y k) = ∑ k ∈ S, y k :=
          Finset.sum_congr rfl fun k hk => Set.indicator_of_mem (abs_le.1 (hall k hk)) _
        simp only [Set.mem_ofPred_eq] at hy ⊢
        rw [heq, ← sq_abs (∑ k ∈ S, y k)]
        exact pow_le_pow_left₀ hh.le hy.le 2
      · left
        simp only [not_forall, not_le] at hall
        obtain ⟨k, hk, hlt⟩ := hall
        exact Set.mem_iUnion₂.2 ⟨k, hk, hlt⟩
    have hU : (Measure.pi ν).real (⋃ k ∈ S, (fun y : Fin n → ℝ => y k) ⁻¹' {x : ℝ | h < |x|}) ≤
        4 * σ / h := by
      refine (measureReal_biUnion_finset_le S _).trans ?_
      calc ∑ k ∈ S, (Measure.pi ν).real ((fun y : Fin n → ℝ => y k) ⁻¹' {x : ℝ | h < |x|})
          = ∑ k ∈ S, (ν k).real {x : ℝ | h < |x|} :=
            Finset.sum_congr rfl fun k _ => (measurePreserving_eval ν k).measureReal_preimage
              (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet
        _ ≤ ∑ k ∈ S, 4 * (b k : ℝ) / h :=
            Finset.sum_le_sum fun k _ => dArc_law_tail hχ hA (hbA k) hh
        _ = 4 * (∑ k ∈ S, (b k : ℝ)) / h := by rw [Finset.mul_sum, Finset.sum_div]
        _ ≤ 4 * σ / h := by gcongr
    have hDmeas : Measurable fun y : Fin n → ℝ =>
        (∑ k ∈ S, Set.indicator (Set.Icc (-h) h) (fun y => y) (y k)) ^ 2 :=
      (Finset.measurable_sum S fun k _ =>
        (dArc_trunc_measurable h).comp (measurable_pi_apply k)).pow_const 2
    have hDint : Integrable (fun y : Fin n → ℝ =>
        (∑ k ∈ S, Set.indicator (Set.Icc (-h) h) (fun y => y) (y k)) ^ 2) (Measure.pi ν) := by
      refine Integrable.of_bound hDmeas.aestronglyMeasurable ((S.card * h) ^ 2)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ S, |Set.indicator (Set.Icc (-h) h) (fun y => y) (y k)| ≤ ∑ _k ∈ S, h :=
            Finset.sum_le_sum fun k _ => dArc_trunc_abs hh.le _
        _ = S.card * h := by rw [Finset.sum_const, nsmul_eq_mul]
    have hM : (Measure.pi ν).real
        {y | h ^ 2 ≤ (∑ k ∈ S, Set.indicator (Set.Icc (-h) h) (fun y => y) (y k)) ^ 2} ≤
          4 * σ / h := by
      have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y => sq_nonneg _) hDint (h ^ 2)
      have h4 := hsq h hh
      rw [le_div_iff₀ hh]
      have h2 : h ^ 2 * (Measure.pi ν).real
          {y | h ^ 2 ≤ (∑ k ∈ S, Set.indicator (Set.Icc (-h) h) (fun y => y) (y k)) ^ 2} ≤
            h * (4 * σ) := by nlinarith
      nlinarith
    have hP1 : (Measure.pi ν).real {y : Fin n → ℝ | h < |∑ k ∈ S, y k|} ≤ 1 := measureReal_le_one
    have htot := (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hU hM))
    rcases le_total (σ / h) 1 with hσh | hσh
    · rw [min_eq_right hσh]
      calc _ ≤ 4 * σ / h + 4 * σ / h := htot
        _ = 8 * (σ / h) := by ring
    · rw [min_eq_left hσh]
      linarith
  · have hae : ∀ᵐ y ∂(Measure.pi ν), ∑ k ∈ S, y k =
        ∑ k ∈ S, Set.indicator (Set.Icc (-A) A) (fun y => y) (y k) := by
      have hk : ∀ k, ∀ᵐ y ∂(Measure.pi ν), |y k| ≤ A := by
        intro k
        rw [ae_iff]
        have h0 := (measurePreserving_eval ν k).measure_preimage (s := {x : ℝ | A < |x|})
          (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet
        simp only [not_le]
        rw [show {a : Fin n → ℝ | A < |a k|} = Function.eval k ⁻¹' {x : ℝ | A < |x|} from rfl, h0]
        exact dArc_shiftLaw_support hχ hA (b k)
      filter_upwards [ae_all_iff.2 hk] with y hy
      exact Finset.sum_congr rfl fun k _ =>
        (Set.indicator_of_mem (show y k ∈ Set.Icc (-A) A from abs_le.1 (hy k)) (fun y => y)).symm
    rw [integral_congr_ae (hae.mono fun y hy => congrArg (· ^ 2) hy)]
    calc _ ≤ 4 * A * σ := hsq A hA
      _ ≤ 8 * σ * A := by nlinarith

end Anderson2D.Boundary
