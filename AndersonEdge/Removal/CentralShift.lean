module

public import Anderson2D.Scatter.Angular
public import Anderson2D.Scatter.Copies
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The class of central shift laws

The law of the sum of the real shifts of one contact (§44.3, §47.1) and the class of laws, given by
the properties (47.2) [eq:P52], from which the comparison law in the density `F_c` is taken.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission

/-- The law of the sum of `r` independent shifts of scale `b` with cutoff `A` (§44.3). -/
def partialShift (χ : ℝ → ℝ) (A b : ℝ) (r : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin r => shiftLaw χ A b.toNNReal).map fun y => ∑ k, y k

/-- The law of the total real shift of one contact of strength `σ`: `n` ordinary pieces of scale
`σ(1 - τ)/n` and the residual piece of scale `στ` (§44.3). -/
def totalShift (χ : ℝ → ℝ) (A σ τ : ℝ) (n : ℕ) : Measure ℝ :=
  (Measure.pi fun k : Option (Fin n) => shiftLaw χ A
    (k.elim (σ * τ) fun _ => σ * copyBeta τ n).toNNReal).map fun y => ∑ k, y k

/-- The total shift restricted to `[-R, R]` and normalized. -/
def cutShift (χ : ℝ → ℝ) (A σ τ : ℝ) (n : ℕ) (R : ℝ) : Measure ℝ :=
  (totalShift χ A σ τ n)[|Set.Icc (-R) R]

/-- The class of central shift laws of total scale `σ`, cutoff `A`, range `R` and constant `C`:
symmetric probability laws on `[-R, R]` with the bounds (47.2) [eq:P52]. -/
structure IsCentralShift (C A σ R : ℝ) (ν : Measure ℝ) : Prop where
  /-- The total mass is one. -/
  prob : IsProbabilityMeasure ν
  /-- The support lies in `[-R, R]`. -/
  support : ∀ᵐ y ∂ν, |y| ≤ R
  /-- The law is symmetric. -/
  symm : ν.map (fun y => -y) = ν
  /-- The tail bound. -/
  tail : ∀ x : ℝ, 0 < x → ν.real {y | x < |y|} ≤ C * min 1 (σ / x)
  /-- The second moment. -/
  second : ∫ y, y ^ 2 ∂ν ≤ C * σ * A
  /-- The first absolute moment. -/
  first : ∫ y, |y| ∂ν ≤ C * σ * (1 + Real.log (A / σ))

variable {χ : ℝ → ℝ}

/-! ### The cutoff and the Cauchy law -/

/-- The set outside `[-x, x]` is measurable. -/
private lemma cshift_measurableSet_outer (x : ℝ) : MeasurableSet {y : ℝ | x < |y|} :=
  measurableSet_lt measurable_const measurable_norm

/-- The cutoff of §44.3 takes values in `[0, 1]`. -/
private lemma cshift_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
  have habs : χ |y| = χ y := by
    rcases abs_choice y with h | h <;> rw [h]
    exact hχ.1 y
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.self_mem_Ici
  have ha : |y| ∈ Set.Ici (0 : ℝ) := abs_nonneg y
  have h2 : |y| + 2 ∈ Set.Ici (0 : ℝ) := by
    rw [Set.mem_Ici]; positivity
  rw [← habs]
  constructor
  · have h := hχ.2.2.1 ha h2 (by linarith)
    rwa [hχ.2.2.2.2 (|y| + 2) (by rw [abs_of_nonneg h2]; linarith [abs_nonneg y])] at h
  · have h := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at h

/-- The weight `χ(y/A)` is measurable. -/
private lemma cshift_weight_measurable (hχ : IsShiftCutoff χ) (A : ℝ) :
    Measurable fun y : ℝ => ENNReal.ofReal (χ (y / A)) := by
  obtain ⟨K, hK⟩ := hχ.2.1
  exact ENNReal.measurable_ofReal.comp
    (hK.continuous.measurable.comp (measurable_id.div_const A))

/-- The push-forward of a density that factors through the map. -/
private lemma cshift_map_withDensity {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} (μ : Measure α) {f : α → β} {g : β → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) : (μ.withDensity fun x => g (f x)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hg hf]

/-- The centred Cauchy law is symmetric. -/
private lemma cshift_cauchy_neg (b : ℝ≥0) :
    (cauchyMeasure 0 b).map Neg.neg = cauchyMeasure 0 b := by
  by_cases hb : b = 0
  · subst hb
    rw [cauchyMeasure_zero_scale, Measure.map_dirac' measurable_neg, neg_zero]
  · rw [cauchyMeasure_of_scale_ne_zero 0 hb]
    have h : cauchyPDF 0 b = fun x => cauchyPDF 0 b (-x) := by
      funext x
      simp [cauchyPDF, cauchyPDFReal]
    conv_lhs => rw [h]
    rw [cshift_map_withDensity volume measurable_neg (measurable_cauchyPDF 0 b),
      (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]

/-- The second moment of the Cauchy law of scale `b` on `[-x, x]` is at most `2bx/π`. -/
private lemma cshift_cauchy_sq (b : ℝ≥0) (x : ℝ) :
    ∫⁻ y in Set.Icc (-x) x, ENNReal.ofReal (y ^ 2) ∂(cauchyMeasure 0 b)
      ≤ ENNReal.ofReal (2 * b * x / Real.pi) := by
  by_cases hb : b = 0
  · subst hb
    rw [cauchyMeasure_zero_scale]
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_dirac' 0 (by fun_prop)]
    simp
  · rw [cauchyMeasure_of_scale_ne_zero 0 hb, setLIntegral_withDensity_eq_setLIntegral_mul _
      (measurable_cauchyPDF 0 b) (by fun_prop) measurableSet_Icc]
    calc _ ≤ ∫⁻ _ in Set.Icc (-x) x, ENNReal.ofReal (b / Real.pi) := by
          refine lintegral_mono fun y => ?_
          rw [Pi.mul_apply, cauchyPDF_def, ← ENNReal.ofReal_mul (cauchyPDF_pos 0 hb y).le]
          apply ENNReal.ofReal_le_ofReal
          have hb' : (0 : ℝ) < b := by positivity
          have hd : 0 < y ^ 2 + (b : ℝ) ^ 2 := by positivity
          have h1 : y ^ 2 / (y ^ 2 + (b : ℝ) ^ 2) ≤ 1 := (div_le_one hd).2 (by nlinarith)
          rw [cauchyPDFReal_def, sub_zero]
          calc Real.pi⁻¹ * b * (y ^ 2 + (b : ℝ) ^ 2)⁻¹ * y ^ 2
              = (b / Real.pi) * (y ^ 2 / (y ^ 2 + (b : ℝ) ^ 2)) := by ring
            _ ≤ (b / Real.pi) * 1 := by gcongr
            _ = b / Real.pi := mul_one _
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

/-- The two-sided tail of the Cauchy law of scale `b` beyond `x` is at most `2b/(πx)`. -/
private lemma cshift_cauchy_tail (b : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    cauchyMeasure 0 b {y | x < |y|} ≤ ENNReal.ofReal (2 * b / (Real.pi * x)) := by
  have hIoi : cauchyMeasure 0 b (Set.Ioi x) ≤ ENNReal.ofReal (b / (Real.pi * x)) := by
    by_cases hb : b = 0
    · subst hb
      rw [cauchyMeasure_zero_scale, Measure.dirac_apply' _ measurableSet_Ioi,
        Set.indicator_of_notMem (by simpa using hx.le)]
      exact zero_le
    · rw [cauchyMeasure_of_scale_ne_zero 0 hb, withDensity_apply _ measurableSet_Ioi]
      have hint : IntegrableOn (fun y : ℝ => (b / Real.pi) * y ^ (-2 : ℝ)) (Set.Ioi x) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) hx).const_mul _
      have hval : ∫ y in Set.Ioi x, (b / Real.pi) * y ^ (-2 : ℝ) = b / (Real.pi * x) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hx,
          show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
        field_simp
      rw [← hval, ofReal_integral_eq_lintegral_ofReal hint]
      · refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
        have hy0 : 0 < y := hx.trans hy
        rw [cauchyPDF_def]
        apply ENNReal.ofReal_le_ofReal
        rw [cauchyPDFReal_def, sub_zero, Real.rpow_neg hy0.le, Real.rpow_two]
        have h1 : (y ^ 2 + (b : ℝ) ^ 2)⁻¹ ≤ (y ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
        calc Real.pi⁻¹ * b * (y ^ 2 + (b : ℝ) ^ 2)⁻¹
            ≤ Real.pi⁻¹ * b * (y ^ 2)⁻¹ := by gcongr
          _ = (b / Real.pi) * (y ^ 2)⁻¹ := by ring
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_)
        have hy0 : 0 < y := hx.trans hy
        change (0 : ℝ) ≤ (b / Real.pi) * y ^ (-2 : ℝ)
        have := Real.rpow_nonneg hy0.le (-2)
        positivity
  have hIio : cauchyMeasure 0 b (Set.Iio (-x)) = cauchyMeasure 0 b (Set.Ioi x) := by
    conv_rhs => rw [← cshift_cauchy_neg b]
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext y
    simp
  have hsub : {y : ℝ | x < |y|} = Set.Iio (-x) ∪ Set.Ioi x := by
    ext y
    simp [lt_abs, lt_neg, or_comm]
  rw [hsub]
  refine (measure_union_le _ _).trans ?_
  rw [hIio]
  refine (add_le_add hIoi hIoi).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-! ### One piece -/

/-- The mass of the weighted Cauchy law lies in `[1 - 1/π, 1]` when `b ≤ A/4`. -/
private lemma cshift_mass (hχ : IsShiftCutoff χ) {A b : ℝ} (hA : 0 < A) (hb : 0 ≤ b)
    (hbA : b ≤ A / 4) :
    ENNReal.ofReal (1 - 1 / Real.pi) ≤
        (cauchyMeasure 0 b.toNNReal).withDensity (fun y => ENNReal.ofReal (χ (y / A))) Set.univ ∧
      (cauchyMeasure 0 b.toNNReal).withDensity (fun y => ENNReal.ofReal (χ (y / A))) Set.univ
        ≤ 1 := by
  have hπ := Real.pi_pos
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  constructor
  · have hS : MeasurableSet {y : ℝ | |y| ≤ A / 2} :=
      measurableSet_le measurable_norm measurable_const
    have h1 : cauchyMeasure 0 b.toNNReal {y | |y| ≤ A / 2}
        ≤ ∫⁻ y, ENNReal.ofReal (χ (y / A)) ∂(cauchyMeasure 0 b.toNNReal) := by
      rw [← lintegral_indicator_one hS]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ {y : ℝ | |y| ≤ A / 2}
      · have : χ (y / A) = 1 := by
          apply hχ.2.2.2.1
          have hy' : |y| ≤ A / 2 := hy
          rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
          linarith
        rw [Set.indicator_of_mem hy]
        simp [this]
      · rw [Set.indicator_of_notMem hy]
        exact zero_le
    refine le_trans ?_ h1
    have h2 : cauchyMeasure 0 b.toNNReal {y | |y| ≤ A / 2}ᶜ ≤ ENNReal.ofReal (1 / Real.pi) := by
      have hc : {y : ℝ | |y| ≤ A / 2}ᶜ = {y | A / 2 < |y|} := by
        ext y
        simp
      rw [hc]
      refine (cshift_cauchy_tail _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.coe_toNNReal b hb, div_le_div_iff₀ (by positivity) hπ]
      nlinarith
    rw [prob_compl_eq_one_sub hS] at h2
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    exact tsub_le_iff_tsub_le.1 h2
  · calc _ ≤ ∫⁻ _, 1 ∂(cauchyMeasure 0 b.toNNReal) :=
          lintegral_mono fun y => ENNReal.ofReal_le_one.2 (cshift_chi_mem hχ _).2
      _ = 1 := by simp

/-- One piece of scale `b ≤ A/4` has a probability law. -/
private lemma cshift_piece_prob (hχ : IsShiftCutoff χ) {A b : ℝ} (hA : 0 < A) (hb : 0 ≤ b)
    (hbA : b ≤ A / 4) : IsProbabilityMeasure (shiftLaw χ A b.toNNReal) := by
  obtain ⟨h1, h2⟩ := cshift_mass hχ hA hb hbA
  have hπ : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have h0 : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - 1 / Real.pi) := by
    rw [ENNReal.ofReal_pos, sub_pos, div_lt_one (by positivity)]
    exact hπ
  refine ⟨?_⟩
  unfold shiftLaw
  simp only
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (h0.trans_le h1).ne' (h2.trans_lt ENNReal.one_lt_top).ne

/-- One piece is dominated by the Cauchy law with factor `π/(π - 1)`. -/
private lemma cshift_piece_le (hχ : IsShiftCutoff χ) {A b : ℝ} (hA : 0 < A) (hb : 0 ≤ b)
    (hbA : b ≤ A / 4) :
    shiftLaw χ A b.toNNReal ≤
      ENNReal.ofReal (Real.pi / (Real.pi - 1)) • cauchyMeasure 0 b.toNNReal := by
  obtain ⟨h1, -⟩ := cshift_mass hχ hA hb hbA
  have hπ : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have h0 : 0 < 1 - 1 / Real.pi := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact hπ
  have hinv : ENNReal.ofReal (Real.pi / (Real.pi - 1)) = (ENNReal.ofReal (1 - 1 / Real.pi))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos h0]
    congr 1
    have : Real.pi - 1 ≠ 0 := by linarith
    field_simp
  refine Measure.le_iff.2 fun s hs => ?_
  unfold shiftLaw
  simp only
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hinv]
  refine mul_le_mul' (ENNReal.inv_le_inv.2 h1) ?_
  rw [withDensity_apply _ hs]
  calc _ ≤ ∫⁻ _ in s, 1 ∂(cauchyMeasure 0 b.toNNReal) :=
        lintegral_mono fun y => ENNReal.ofReal_le_one.2 (cshift_chi_mem hχ _).2
    _ = _ := setLIntegral_one s

/-- One piece is supported in `[-A, A]`. -/
private lemma cshift_piece_bounded (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) (b : ℝ≥0) :
    ∀ᵐ y ∂(shiftLaw χ A b), |y| ≤ A := by
  unfold shiftLaw
  simp only
  refine Measure.ae_smul_measure ?_ _
  rw [ae_withDensity_iff (cshift_weight_measurable hχ A)]
  refine ae_of_all _ fun y hy => ?_
  by_contra h
  rw [not_le] at h
  have : χ (y / A) = 0 := by
    apply hχ.2.2.2.2
    rw [abs_div, abs_of_pos hA, one_lt_div hA]
    exact h
  exact hy (by simp [this])

/-- One piece has a symmetric law. -/
private lemma cshift_piece_neg (hχ : IsShiftCutoff χ) (A : ℝ) (b : ℝ≥0) :
    (shiftLaw χ A b).map Neg.neg = shiftLaw χ A b := by
  have hw : (fun y => ENNReal.ofReal (χ (y / A))) =
      fun y => ENNReal.ofReal (χ (-y / A)) := by
    funext y
    rw [neg_div, hχ.1]
  have hmap : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))).map Neg.neg
      = (cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A)) := by
    conv_lhs => rw [hw]
    rw [cshift_map_withDensity (g := fun y => ENNReal.ofReal (χ (y / A))) _ measurable_neg
      (cshift_weight_measurable hχ A), cshift_cauchy_neg]
  unfold shiftLaw
  simp only
  rw [Measure.map_smul _ measurable_neg.aemeasurable, hmap]

/-- The tail of one piece: at most `0.934 b/x`. -/
private lemma cshift_piece_tail (hχ : IsShiftCutoff χ) {A b x : ℝ} (hA : 0 < A) (hb : 0 ≤ b)
    (hbA : b ≤ A / 4) (hx : 0 < x) :
    (shiftLaw χ A b.toNNReal).real {y | x < |y|} ≤ 0.934 * b / x := by
  have hπ := Real.pi_gt_d4
  have hπ1 : 0 < Real.pi - 1 := by linarith
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc shiftLaw χ A b.toNNReal {y | x < |y|}
      ≤ ENNReal.ofReal (Real.pi / (Real.pi - 1)) * cauchyMeasure 0 b.toNNReal {y | x < |y|} := by
        have := cshift_piece_le hχ hA hb hbA {y | x < |y|}
        rwa [smul_apply, smul_eq_mul] at this
    _ ≤ ENNReal.ofReal (Real.pi / (Real.pi - 1)) *
          ENNReal.ofReal (2 * b.toNNReal / (Real.pi * x)) := by
        gcongr
        exact cshift_cauchy_tail _ hx
    _ ≤ ENNReal.ofReal (0.934 * b / x) := by
        rw [← ENNReal.ofReal_mul (div_nonneg Real.pi_pos.le hπ1.le), Real.coe_toNNReal b hb]
        apply ENNReal.ofReal_le_ofReal
        have hπ0 := Real.pi_pos
        rw [show Real.pi / (Real.pi - 1) * (2 * b / (Real.pi * x)) = 2 / (Real.pi - 1) * b / x by
          field_simp]
        gcongr
        rw [div_le_iff₀ hπ1]
        linarith

/-- The truncated second moment of one piece: at most `0.934 b x`. -/
private lemma cshift_piece_sq (hχ : IsShiftCutoff χ) {A b x : ℝ} (hA : 0 < A) (hb : 0 ≤ b)
    (hbA : b ≤ A / 4) (hx : 0 ≤ x) :
    ∫ y, (Set.indicator (Set.Icc (-x) x) id y) ^ 2 ∂(shiftLaw χ A b.toNNReal) ≤
      0.934 * b * x := by
  have hπ := Real.pi_gt_d4
  have hπ1 : 0 < Real.pi - 1 := by linarith
  have hsq : (fun y : ℝ => (Set.indicator (Set.Icc (-x) x) id y) ^ 2) =
      Set.indicator (Set.Icc (-x) x) fun y => y ^ 2 := by
    funext y
    by_cases h : y ∈ Set.Icc (-x) x
    · simp [h]
    · simp [h]
  rw [hsq, integral_indicator measurableSet_Icc,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => sq_nonneg y) (by fun_prop)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ∫⁻ y in Set.Icc (-x) x, ENNReal.ofReal (y ^ 2) ∂(shiftLaw χ A b.toNNReal)
      ≤ ∫⁻ y in Set.Icc (-x) x, ENNReal.ofReal (y ^ 2)
          ∂(ENNReal.ofReal (Real.pi / (Real.pi - 1)) • cauchyMeasure 0 b.toNNReal) :=
        lintegral_mono' (Measure.restrict_mono le_rfl (cshift_piece_le hχ hA hb hbA)) le_rfl
    _ = ENNReal.ofReal (Real.pi / (Real.pi - 1)) *
          ∫⁻ y in Set.Icc (-x) x, ENNReal.ofReal (y ^ 2) ∂(cauchyMeasure 0 b.toNNReal) := by
        rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    _ ≤ ENNReal.ofReal (Real.pi / (Real.pi - 1)) *
          ENNReal.ofReal (2 * b.toNNReal * x / Real.pi) := by
        gcongr
        exact cshift_cauchy_sq _ _
    _ ≤ ENNReal.ofReal (0.934 * b * x) := by
        rw [← ENNReal.ofReal_mul (div_nonneg Real.pi_pos.le hπ1.le), Real.coe_toNNReal b hb]
        apply ENNReal.ofReal_le_ofReal
        have hπ0 := Real.pi_pos
        rw [show Real.pi / (Real.pi - 1) * (2 * b * x / Real.pi) = 2 / (Real.pi - 1) * b * x by
          field_simp]
        gcongr
        rw [div_le_iff₀ hπ1]
        linarith

/-- The truncation of one piece at `x` has mean zero. -/
private lemma cshift_piece_mean (hχ : IsShiftCutoff χ) (A : ℝ) (b : ℝ≥0) (x : ℝ) :
    ∫ y, Set.indicator (Set.Icc (-x) x) id y ∂(shiftLaw χ A b) = 0 := by
  have hodd : ∀ y : ℝ, Set.indicator (Set.Icc (-x) x) id (-y) =
      -Set.indicator (Set.Icc (-x) x) id y := by
    intro y
    have h : -y ∈ Set.Icc (-x) x ↔ y ∈ Set.Icc (-x) x := by
      simp only [Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    by_cases hy : y ∈ Set.Icc (-x) x
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (h.2 hy)]
      rfl
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt h.1 hy), neg_zero]
  have hm : Measurable (Set.indicator (Set.Icc (-x) x) (id : ℝ → ℝ)) :=
    measurable_id.indicator measurableSet_Icc
  have h : ∫ y, Set.indicator (Set.Icc (-x) x) id y ∂(shiftLaw χ A b) =
      ∫ y, Set.indicator (Set.Icc (-x) x) id (-y) ∂(shiftLaw χ A b) := by
    conv_lhs => rw [← cshift_piece_neg hχ A b]
    exact integral_map measurable_neg.aemeasurable hm.aestronglyMeasurable
  simp_rw [hodd, integral_neg] at h
  linarith

/-- The exponential moment bound `cosh t ≤ 1 + 0.545 t²` on `[-1, 1]`. -/
private lemma cshift_cosh_le {t : ℝ} (ht : |t| ≤ 1) : Real.cosh t ≤ 1 + 0.545 * t ^ 2 := by
  have h1 := Real.exp_bound ht (n := 6) (by norm_num)
  have h2 := Real.exp_bound (x := -t) (by rwa [abs_neg]) (n := 6) (by norm_num)
  rw [abs_neg] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1 h2
  norm_num at h1 h2
  have h3 := (abs_le.1 h1).2
  have h4 := (abs_le.1 h2).2
  have ht2 : t ^ 2 ≤ 1 := by
    have := abs_le.1 ht
    nlinarith
  have h6 : |t| ^ 6 = t ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
  have h7 : t ^ 4 ≤ t ^ 2 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 ht2)]
  have h8 : t ^ 6 ≤ t ^ 2 := by nlinarith [mul_nonneg (sq_nonneg (t ^ 2)) (sub_nonneg.2 ht2)]
  rw [Real.cosh_eq]
  rw [h6] at h3 h4
  nlinarith [sq_nonneg t]

/-- The exponential moment of one piece at `±1/A`: at most `1 + 0.51 b/A`. -/
private lemma cshift_piece_exp (hχ : IsShiftCutoff χ) {A b : ℝ} (hA : 0 < A) (hb : 0 ≤ b)
    (hbA : b ≤ A / 4) {s : ℝ} (hs : |s| = 1) :
    Integrable (fun y => Real.exp (s * y / A)) (shiftLaw χ A b.toNNReal) ∧
      ∫ y, Real.exp (s * y / A) ∂(shiftLaw χ A b.toNNReal) ≤ 1 + 0.51 * b / A := by
  have := cshift_piece_prob hχ hA hb hbA
  set ν := shiftLaw χ A b.toNNReal with hν
  have hbd : ∀ᵐ y ∂ν, |y| ≤ A := cshift_piece_bounded hχ hA _
  have harg : ∀ y : ℝ, |y| ≤ A → |s * y / A| ≤ 1 := by
    intro y hy
    rw [abs_div, abs_mul, hs, one_mul, abs_of_pos hA, div_le_one hA]
    exact hy
  have hint : ∀ c : ℝ, |c| = 1 → Integrable (fun y => Real.exp (c * y / A)) ν := by
    intro c hc
    refine Integrable.of_bound (by fun_prop) (Real.exp 1) (hbd.mono fun y hy => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_div, abs_mul, hc, one_mul, abs_of_pos hA, div_le_one hA]
    exact hy
  refine ⟨hint s hs, ?_⟩
  have hsym : ∫ y, Real.exp (s * y / A) ∂ν = ∫ y, Real.exp (-s * y / A) ∂ν := by
    conv_lhs => rw [hν, ← cshift_piece_neg hχ A b.toNNReal, ← hν]
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change Real.exp (s * -y / A) = Real.exp (-s * y / A)
    rw [mul_neg, neg_mul]
  have hcosh : ∫ y, Real.exp (s * y / A) ∂ν = ∫ y, Real.cosh (s * y / A) ∂ν := by
    have h2 : ∫ y, Real.cosh (s * y / A) ∂ν =
        (∫ y, Real.exp (s * y / A) ∂ν + ∫ y, Real.exp (-s * y / A) ∂ν) / 2 := by
      rw [← integral_add (hint s hs) (hint (-s) (by rw [abs_neg, hs])), ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change Real.cosh (s * y / A) = (Real.exp (s * y / A) + Real.exp (-s * y / A)) / 2
      rw [Real.cosh_eq, neg_mul, neg_div]
    rw [h2, ← hsym]
    ring
  have hT : Integrable (fun y => (Set.indicator (Set.Icc (-A) A) id y) ^ 2) ν := by
    refine Integrable.of_bound
      ((measurable_id.indicator measurableSet_Icc).pow_const 2).aestronglyMeasurable (A ^ 2)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    by_cases h : y ∈ Set.Icc (-A) A
    · rw [Set.indicator_of_mem h]
      exact abs_le.2 h
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact hA.le
  have hcint : Integrable (fun y => Real.cosh (s * y / A)) ν := by
    refine Integrable.of_bound (by fun_prop) 2 (hbd.mono fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
    have h1 : (s * y / A) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (harg y hy)
    exact (cshift_cosh_le (harg y hy)).trans (by linarith)
  have hle : ∫ y, Real.cosh (s * y / A) ∂ν ≤
      ∫ y, (1 + 0.545 / A ^ 2 * (Set.indicator (Set.Icc (-A) A) id y) ^ 2) ∂ν := by
    refine integral_mono_ae hcint ((integrable_const 1).add (hT.const_mul _))
      (hbd.mono fun y hy => ?_)
    have hmem : y ∈ Set.Icc (-A) A := abs_le.1 hy
    have hs2 : s ^ 2 = 1 := by
      rw [← sq_abs, hs, one_pow]
    refine (cshift_cosh_le (harg y hy)).trans_eq ?_
    change 1 + 0.545 * (s * y / A) ^ 2 =
      1 + 0.545 / A ^ 2 * (Set.indicator (Set.Icc (-A) A) id y) ^ 2
    rw [Set.indicator_of_mem hmem, id_eq, div_pow, mul_pow, hs2]
    ring
  rw [hcosh]
  refine hle.trans ?_
  rw [integral_add (integrable_const 1) (hT.const_mul _), integral_const_mul]
  have h2 := cshift_piece_sq hχ hA hb hbA hA.le
  rw [← hν] at h2
  rw [integral_const, probReal_univ, one_smul]
  have h3 : 0.545 / A ^ 2 * ∫ y, (Set.indicator (Set.Icc (-A) A) id y) ^ 2 ∂ν ≤
      0.545 / A ^ 2 * (0.934 * b * A) := by gcongr
  have h4 : 0.545 / A ^ 2 * (0.934 * b * A) ≤ 0.51 * b / A := by
    rw [show 0.545 / A ^ 2 * (0.934 * b * A) = (0.545 * 0.934) * b / A by
      field_simp]
    gcongr
    norm_num
  linarith

/-! ### Independent sums -/

section Sum

variable {ι : Type*} [Fintype ι] {A σ : ℝ} {b : ι → ℝ}

/-- Each scale of a family of total at most `σ` is at most `A/4`. -/
private lemma cshift_scale_le (hA : 4 * σ ≤ A) (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i ≤ σ)
    (i : ι) : b i ≤ A / 4 := by
  have := Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)
  linarith

/-- The second moment of the sum of the truncations at `x`: at most `0.934 (∑ b) x`. -/
private lemma cshift_sum_sq (hχ : IsShiftCutoff χ) (hA0 : 0 < A) (hb : ∀ i, 0 ≤ b i)
    (hbA : ∀ i, b i ≤ A / 4) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun y : ι → ℝ => (∑ i, Set.indicator (Set.Icc (-x) x) id (y i)) ^ 2)
        (Measure.pi fun i => shiftLaw χ A (b i).toNNReal) ∧
      ∫ y, (∑ i, Set.indicator (Set.Icc (-x) x) id (y i)) ^ 2
          ∂(Measure.pi fun i => shiftLaw χ A (b i).toNNReal) ≤ 0.934 * (∑ i, b i) * x := by
  have hprob : ∀ i, IsProbabilityMeasure (shiftLaw χ A (b i).toNNReal) := fun i =>
    cshift_piece_prob hχ hA0 (hb i) (hbA i)
  set T : ℝ → ℝ := Set.indicator (Set.Icc (-x) x) id with hTdef
  have hTm : Measurable T := measurable_id.indicator measurableSet_Icc
  have hTb : ∀ t, ‖T t‖ ≤ x := by
    intro t
    rw [Real.norm_eq_abs, hTdef]
    by_cases h : t ∈ Set.Icc (-x) x
    · rw [Set.indicator_of_mem h]
      exact abs_le.2 h
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact hx
  have hmem : ∀ i, MemLp T 2 (shiftLaw χ A (b i).toNNReal) := fun i =>
    MemLp.of_bound hTm.aestronglyMeasurable x (ae_of_all _ hTb)
  set P := Measure.pi fun i => shiftLaw χ A (b i).toNNReal with hP
  have hcoord : ∀ i, Integrable (fun y : ι → ℝ => T (y i)) P := fun i =>
    Integrable.of_bound (hTm.comp (measurable_pi_apply i)).aestronglyMeasurable x
      (ae_of_all _ fun y => hTb (y i))
  have hmean : ∫ y, (∑ i, T (y i)) ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ => hcoord i]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := (measurePreserving_eval (fun i => shiftLaw χ A (b i).toNNReal) i).map_eq
    rw [← hP] at h
    calc ∫ y, T (y i) ∂P = ∫ t, T t ∂(P.map (Function.eval i)) :=
          (integral_map (measurable_pi_apply i).aemeasurable hTm.aestronglyMeasurable).symm
      _ = 0 := by
          rw [h]
          exact cshift_piece_mean hχ A _ x
  have hW : Measurable fun y : ι → ℝ => ∑ i, T (y i) := by fun_prop
  refine ⟨?_, ?_⟩
  · refine Integrable.of_bound (hW.pow_const 2).aestronglyMeasurable
      (((Fintype.card ι : ℝ) * x) ^ 2) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (hTb (y i) : |T (y i)| ≤ x)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · have hfun : (∑ i, fun ω : ι → ℝ => T (ω i)) = fun y => ∑ i, T (y i) := by
      funext y
      rw [Finset.sum_apply]
    have hvar := variance_sum_pi (μ := fun i => shiftLaw χ A (b i).toNNReal)
      (X := fun _ => T) hmem
    rw [hfun, ← hP, variance_of_integral_eq_zero hW.aemeasurable hmean] at hvar
    rw [hvar]
    calc ∑ i, Var[T; shiftLaw χ A (b i).toNNReal] ≤ ∑ i, 0.934 * b i * x := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [variance_of_integral_eq_zero hTm.aemeasurable (cshift_piece_mean hχ A _ x)]
          exact cshift_piece_sq hχ hA0 (hb i) (hbA i) hx
      _ = 0.934 * (∑ i, b i) * x := by
          rw [Finset.mul_sum, Finset.sum_mul]

/-- Almost surely every piece of the family lies in `[-A, A]`. -/
private lemma cshift_sum_coord_bounded (hχ : IsShiftCutoff χ) (hA0 : 0 < A) (hb : ∀ i, 0 ≤ b i)
    (hbA : ∀ i, b i ≤ A / 4) :
    ∀ᵐ y ∂(Measure.pi fun i => shiftLaw χ A (b i).toNNReal), ∀ i, |y i| ≤ A := by
  have hprob : ∀ i, IsProbabilityMeasure (shiftLaw χ A (b i).toNNReal) := fun i =>
    cshift_piece_prob hχ hA0 (hb i) (hbA i)
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun i => shiftLaw χ A (b i).toNNReal) i).quasiMeasurePreserving.ae
    (cshift_piece_bounded hχ hA0 _)

/-- The tail of the sum: at most `2σ/x`. -/
private lemma cshift_sum_tail (hχ : IsShiftCutoff χ) (hA0 : 0 < A) (hA : 4 * σ ≤ A)
    (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i ≤ σ) {x : ℝ} (hx : 0 < x) :
    (Measure.pi fun i => shiftLaw χ A (b i).toNNReal).real {y | x < |∑ i, y i|} ≤
      2 * σ / x := by
  have hbA := cshift_scale_le hA hb hs
  have hprob : ∀ i, IsProbabilityMeasure (shiftLaw χ A (b i).toNNReal) := fun i =>
    cshift_piece_prob hχ hA0 (hb i) (hbA i)
  set P := Measure.pi fun i => shiftLaw χ A (b i).toNNReal with hP
  set W : (ι → ℝ) → ℝ := fun y => ∑ i, Set.indicator (Set.Icc (-x) x) id (y i) with hWdef
  obtain ⟨hWint, hWsq⟩ := cshift_sum_sq hχ hA0 hb hbA hx.le
  rw [← hP] at hWint hWsq
  have hsub : {y : ι → ℝ | x < |∑ i, y i|} ⊆
      (⋃ i ∈ Finset.univ, {y : ι → ℝ | x < |y i|}) ∪ {y | x ^ 2 ≤ (W y) ^ 2} := by
    intro y hy
    by_cases h : ∃ i, x < |y i|
    · left
      obtain ⟨i, hi⟩ := h
      exact Set.mem_biUnion (Finset.mem_univ i) hi
    · right
      have hW : W y = ∑ i, y i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : |y i| ≤ x := le_of_not_gt fun hc => h ⟨i, hc⟩
        rw [Set.indicator_of_mem (abs_le.1 hi : y i ∈ Set.Icc (-x) x)]
        rfl
      have hy' : x < |W y| := by
        rw [hW]; exact hy
      change x ^ 2 ≤ (W y) ^ 2
      rw [← sq_abs (W y)]
      exact pow_le_pow_left₀ hx.le hy'.le 2
  have h1 : P.real (⋃ i ∈ Finset.univ, {y : ι → ℝ | x < |y i|}) ≤ 0.934 * σ / x := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hi : ∀ i, P.real {y : ι → ℝ | x < |y i|} ≤ 0.934 * b i / x := by
      intro i
      have hev := measurePreserving_eval (fun i => shiftLaw χ A (b i).toNNReal) i
      have h := hev.measureReal_preimage (cshift_measurableSet_outer x).nullMeasurableSet
      rw [← hP] at h
      exact h.trans_le (cshift_piece_tail hχ hA0 (hb i) (hbA i) hx)
    refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
    rw [← Finset.sum_div, ← Finset.mul_sum]
    gcongr
  have h2 : P.real {y | x ^ 2 ≤ (W y) ^ 2} ≤ 0.934 * σ / x := by
    have h := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun y => (W y) ^ 2)
      (ae_of_all _ fun y => sq_nonneg _) hWint (x ^ 2)
    have h' : x ^ 2 * P.real {y | x ^ 2 ≤ (W y) ^ 2} ≤ 0.934 * σ * x := by
      refine h.trans (hWsq.trans ?_)
      gcongr
    rw [le_div_iff₀ hx]
    refine le_of_mul_le_mul_left ?_ hx
    linarith
  have hσ : 0 ≤ σ := le_trans (Finset.sum_nonneg fun i _ => hb i) hs
  calc P.real {y | x < |∑ i, y i|}
      ≤ P.real ((⋃ i ∈ Finset.univ, {y : ι → ℝ | x < |y i|}) ∪ {y | x ^ 2 ≤ (W y) ^ 2}) :=
        measureReal_mono hsub
    _ ≤ 0.934 * σ / x + 0.934 * σ / x := (measureReal_union_le _ _).trans (add_le_add h1 h2)
    _ ≤ 2 * σ / x := by
        rw [← add_div]
        gcongr
        linarith

/-- The first absolute moment, by integrating the tail: at most `2σ(1 + log(A/σ))`. -/
private lemma cshift_first (Q : Measure ℝ) [IsProbabilityMeasure Q] {A σ : ℝ} (hσ : 0 < σ)
    (hA : σ ≤ A) (htail : ∀ t, 0 < t → Q.real {y | t < |y|} ≤ 2 * σ / t)
    (hfar : ∀ t, 0 < t → Q.real {y | t < |y|} ≤ σ * A / t ^ 2) :
    ∫ y, |y| ∂Q ≤ 2 * σ * (1 + Real.log (A / σ)) := by
  have hA0 : 0 < A := hσ.trans_le hA
  have hlog : 0 ≤ Real.log (A / σ) := Real.log_nonneg ((one_le_div hσ).2 hA)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => abs_nonneg y)
    measurable_norm.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [lintegral_eq_lintegral_meas_lt Q (ae_of_all _ fun y => abs_nonneg y)
    measurable_norm.aemeasurable]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 σ ∪ Set.Ioc σ A ∪ Set.Ioi A := by
    rw [Set.Ioc_union_Ioc_eq_Ioc hσ.le hA, Set.Ioc_union_Ioi_eq_Ioi hA0.le]
  have hof : ∀ t : ℝ, Q {y | t < |y|} = ENNReal.ofReal (Q.real {y | t < |y|}) := fun t => by
    rw [ofReal_measureReal]
  have h1 : ∫⁻ t in Set.Ioc 0 σ, Q {y | t < |y|} ≤ ENNReal.ofReal σ := by
    calc _ ≤ ∫⁻ _ in Set.Ioc 0 σ, 1 := lintegral_mono fun t => prob_le_one
      _ = _ := by rw [setLIntegral_one, Real.volume_Ioc, sub_zero]
  have h2 : ∫⁻ t in Set.Ioc σ A, Q {y | t < |y|} ≤
      ENNReal.ofReal (2 * σ * Real.log (A / σ)) := by
    have hint : IntegrableOn (fun t : ℝ => 2 * σ * t⁻¹) (Set.Ioc σ A) := by
      refine IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self
      refine ContinuousOn.integrableOn_Icc ?_
      refine continuousOn_const.mul (continuousOn_inv₀.mono fun t ht => ?_)
      exact (hσ.trans_le ht.1).ne'
    have hval : ∫ t in Set.Ioc σ A, 2 * σ * t⁻¹ = 2 * σ * Real.log (A / σ) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hA, integral_inv_of_pos hσ hA0]
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint]
    · refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
      have ht0 : 0 < t := hσ.trans ht.1
      rw [hof]
      refine ENNReal.ofReal_le_ofReal ((htail t ht0).trans_eq ?_)
      rw [div_eq_mul_inv]
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
      have ht0 : 0 < t := hσ.trans ht.1
      change (0 : ℝ) ≤ 2 * σ * t⁻¹
      positivity
  have h3 : ∫⁻ t in Set.Ioi A, Q {y | t < |y|} ≤ ENNReal.ofReal σ := by
    have hint : IntegrableOn (fun t : ℝ => σ * A * t ^ (-2 : ℝ)) (Set.Ioi A) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hA0).const_mul _
    have hval : ∫ t in Set.Ioi A, σ * A * t ^ (-2 : ℝ) = σ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hA0,
        show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      field_simp
    conv_rhs => rw [← hval]
    rw [ofReal_integral_eq_lintegral_ofReal hint]
    · refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := hA0.trans ht
      rw [hof]
      refine ENNReal.ofReal_le_ofReal ((hfar t ht0).trans_eq ?_)
      rw [Real.rpow_neg ht0.le, Real.rpow_two, div_eq_mul_inv]
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
      have ht0 : 0 < t := hA0.trans ht
      change (0 : ℝ) ≤ σ * A * t ^ (-2 : ℝ)
      have := Real.rpow_nonneg ht0.le (-2)
      positivity
  rw [hsplit]
  refine (lintegral_union_le _ _ _).trans ?_
  refine (add_le_add (lintegral_union_le _ _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  rw [← ENNReal.ofReal_add hσ.le (by positivity),
    ← ENNReal.ofReal_add (by positivity) hσ.le]
  apply ENNReal.ofReal_le_ofReal
  linarith

/-- The sum of independent pieces of total scale at most `σ` is in the class, with constant `2`. -/
private lemma cshift_sum (hχ : IsShiftCutoff χ) (hσ : 0 < σ) (hA : 4 * σ ≤ A)
    (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i ≤ σ) :
    IsCentralShift 2 A σ (Fintype.card ι * A)
      ((Measure.pi fun i => shiftLaw χ A (b i).toNNReal).map fun y => ∑ k, y k) := by
  have hA0 : 0 < A := by linarith
  have hbA := cshift_scale_le hA hb hs
  have hprob : ∀ i, IsProbabilityMeasure (shiftLaw χ A (b i).toNNReal) := fun i =>
    cshift_piece_prob hχ hA0 (hb i) (hbA i)
  have hae := cshift_sum_coord_bounded hχ hA0 hb hbA
  have hsm : Measurable fun y : ι → ℝ => ∑ k, y k := by fun_prop
  set P := Measure.pi fun i => shiftLaw χ A (b i).toNNReal with hP
  set Q := P.map fun y => ∑ k, y k with hQ
  have hQp : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hsm.aemeasurable).2 inferInstance
  have hbound : ∀ᵐ y ∂P, |∑ i, y i| ≤ Fintype.card ι * A := by
    refine hae.mono fun y hy => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hy i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsupp : ∀ᵐ y ∂Q, |y| ≤ Fintype.card ι * A := by
    have hm : MeasurableSet {y : ℝ | |y| ≤ Fintype.card ι * A} :=
      measurableSet_le measurable_norm measurable_const
    rw [hQ, ae_map_iff hsm.aemeasurable hm]
    exact hbound
  have hsymm : Q.map (fun y => -y) = Q := by
    have hneg : P.map (fun y i => -(y i)) = P := by
      have h := Measure.pi_map_pi (μ := fun i => shiftLaw χ A (b i).toNNReal)
        (f := fun _ t => -t) (fun _ => measurable_neg.aemeasurable)
      rw [← hP] at h
      rw [h, hP]
      congr 1
      funext i
      exact cshift_piece_neg hχ A _
    have hcomp : (fun y : ℝ => -y) ∘ (fun y : ι → ℝ => ∑ k, y k) =
        (fun y => ∑ k, y k) ∘ fun y i => -(y i) := by
      funext y
      simp only [Function.comp_apply, Finset.sum_neg_distrib]
    rw [hQ, Measure.map_map measurable_neg hsm, hcomp,
      ← Measure.map_map hsm (by fun_prop), hneg]
  have htail : ∀ x, 0 < x → Q.real {y | x < |y|} ≤ 2 * σ / x := by
    intro x hx
    rw [hQ, map_measureReal_apply hsm (cshift_measurableSet_outer _)]
    exact cshift_sum_tail hχ hA0 hA hb hs hx
  have hsq : ∫ y, y ^ 2 ∂Q ≤ σ * A := by
    obtain ⟨-, h⟩ := cshift_sum_sq hχ hA0 hb hbA hA0.le
    rw [← hP] at h
    have heq : ∫ y, y ^ 2 ∂Q =
        ∫ y, (∑ i, Set.indicator (Set.Icc (-A) A) id (y i)) ^ 2 ∂P := by
      rw [hQ, integral_map hsm.aemeasurable (by fun_prop)]
      refine integral_congr_ae (hae.mono fun y hy => ?_)
      change (∑ k, y k) ^ 2 = (∑ i, Set.indicator (Set.Icc (-A) A) id (y i)) ^ 2
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (abs_le.1 (hy i) : y i ∈ Set.Icc (-A) A)]
      rfl
    rw [heq]
    refine h.trans ?_
    have h0 : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => hb i
    have : 0.934 * (∑ i, b i) ≤ σ := by linarith
    exact mul_le_mul_of_nonneg_right this hA0.le
  have hsqint : Integrable (fun y : ℝ => y ^ 2) Q := by
    refine Integrable.of_bound (by fun_prop) ((Fintype.card ι * A) ^ 2) (hsupp.mono fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hfar : ∀ x, 0 < x → Q.real {y | x < |y|} ≤ σ * A / x ^ 2 := by
    intro x hx
    have h := mul_meas_ge_le_integral_of_nonneg (μ := Q) (f := fun y => y ^ 2)
      (ae_of_all _ fun y => sq_nonneg _) hsqint (x ^ 2)
    have hsub : {y : ℝ | x < |y|} ⊆ {y | x ^ 2 ≤ y ^ 2} := by
      intro y hy
      change x ^ 2 ≤ y ^ 2
      rw [← sq_abs y]
      exact pow_le_pow_left₀ hx.le (le_of_lt hy) 2
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg x)).trans (h.trans hsq)
  have hlog : 0 ≤ Real.log (A / σ) := Real.log_nonneg ((one_le_div hσ).2 (by linarith))
  refine ⟨hQp, hsupp, hsymm, fun x hx => ?_, ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), le_min_iff, mul_one, ← mul_div_assoc]
    exact ⟨measureReal_le_one.trans (by norm_num), htail x hx⟩
  · refine hsq.trans ?_
    have : 0 ≤ σ * A := by positivity
    linarith
  · exact cshift_first Q hσ (by linarith) htail hfar

end Sum

/-- The constant of the class can be raised from `2` to `3`. -/
private lemma cshift_mono {A σ R : ℝ} {ν : Measure ℝ} (h : IsCentralShift 2 A σ R ν) :
    IsCentralShift 3 A σ R ν := by
  refine ⟨h.prob, h.support, h.symm, fun x hx => ?_, ?_, ?_⟩
  · have h' := h.tail x hx
    have : 0 ≤ min 1 (σ / x) := by
      have := (measureReal_nonneg (μ := ν) (s := {y | x < |y|})).trans h'
      linarith
    linarith
  · have h' := h.second
    have : 0 ≤ 2 * σ * A := (integral_nonneg fun y => sq_nonneg y).trans h'
    linarith
  · have h' := h.first
    have : 0 ≤ 2 * σ * (1 + Real.log (A / σ)) := (integral_nonneg fun y => abs_nonneg y).trans h'
    linarith

/-- The pieces of one contact: the scales are nonnegative and have total at most `σ`. -/
private lemma cshift_total_scales {σ τ : ℝ} {n : ℕ} (hσ : 0 < σ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hn : 1 ≤ n) :
    (∀ k : Option (Fin n), 0 ≤ k.elim (σ * τ) fun _ => σ * copyBeta τ n) ∧
      ∑ k : Option (Fin n), (k.elim (σ * τ) fun _ => σ * copyBeta τ n) ≤ σ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro k
    cases k with
    | none =>
      change 0 ≤ σ * τ
      positivity
    | some j =>
      change 0 ≤ σ * copyBeta τ n
      unfold copyBeta
      exact mul_nonneg hσ.le (div_nonneg (by linarith) hn0.le)
  · rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, copyBeta]
    refine le_of_eq ?_
    field_simp
    ring

/-- The total shift belongs to the class with constant `2` and range `(n + 1)A`. -/
private lemma cshift_total (hχ : IsShiftCutoff χ) {A σ τ : ℝ} {n : ℕ} (hσ : 0 < σ)
    (hA : 4 * σ ≤ A) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n) :
    IsCentralShift 2 A σ (Fintype.card (Option (Fin n)) * A) (totalShift χ A σ τ n) := by
  obtain ⟨h0, hs⟩ := cshift_total_scales hσ hτ hτ1 hn
  exact cshift_sum hχ hσ hA h0 hs

/-- (47.2) [eq:P52] for a partial sum of ordinary shifts of total scale at most `σ`. -/
theorem partialShift_isCentralShift (hχ : IsShiftCutoff χ) {A b σ : ℝ} {r : ℕ} (hb : 0 < b)
    (hσ : 0 < σ) (hA : 4 * σ ≤ A) (hr : r * b ≤ σ) :
    IsCentralShift 3 A σ (r * A) (partialShift χ A b r) := by
  have h := cshift_sum (ι := Fin r) (b := fun _ => b) hχ hσ hA (fun _ => hb.le)
    (by simpa using hr)
  rw [Fintype.card_fin] at h
  exact cshift_mono h

/-- The mass of the total shift outside `[-R, R]` (§47.1), at every number `n ≥ 1` of ordinary
pieces. -/
theorem totalShift_tail (hχ : IsShiftCutoff χ) {A σ τ R : ℝ} {n : ℕ} (hσ : 0 < σ)
    (hA : 4 * σ ≤ A) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n) (hR : 0 ≤ R) :
    (totalShift χ A σ τ n).real {y | R < |y|} ≤ 2 * Real.exp (-(R / A) + 0.51 * σ / A) := by
  have hA0 : 0 < A := by linarith
  obtain ⟨h0, hs⟩ := cshift_total_scales hσ hτ hτ1 hn
  set b : Option (Fin n) → ℝ := fun k => k.elim (σ * τ) fun _ => σ * copyBeta τ n with hbdef
  have hbA := cshift_scale_le hA h0 hs
  have hprob : ∀ i, IsProbabilityMeasure (shiftLaw χ A (b i).toNNReal) := fun i =>
    cshift_piece_prob hχ hA0 (h0 i) (hbA i)
  set P := Measure.pi fun i => shiftLaw χ A (b i).toNNReal with hP
  have hsm : Measurable fun y : Option (Fin n) → ℝ => ∑ k, y k := by fun_prop
  have htot : totalShift χ A σ τ n = P.map fun y => ∑ k, y k := rfl
  rw [htot, map_measureReal_apply hsm (cshift_measurableSet_outer _)]
  have hkey : ∀ s : ℝ, |s| = 1 →
      P.real {y | R < s * ∑ k, y k} ≤ Real.exp (-(R / A) + 0.51 * σ / A) := by
    intro s hs1
    have hprod : (fun y : Option (Fin n) → ℝ => Real.exp (s * (∑ k, y k) / A)) =
        fun y => ∏ k, Real.exp (s * y k / A) := by
      funext y
      rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_div]
    have hint : Integrable (fun y : Option (Fin n) → ℝ => Real.exp (s * (∑ k, y k) / A)) P := by
      rw [hprod]
      exact Integrable.fintype_prod_dep fun i => (cshift_piece_exp hχ hA0 (h0 i) (hbA i) hs1).1
    have hmom : ∫ y, Real.exp (s * (∑ k, y k) / A) ∂P ≤ Real.exp (0.51 * σ / A) := by
      rw [hprod, hP,
        integral_fintype_prod_eq_prod fun (_ : Option (Fin n)) (t : ℝ) => Real.exp (s * t / A)]
      calc ∏ i, ∫ t, Real.exp (s * t / A) ∂(shiftLaw χ A (b i).toNNReal)
          ≤ ∏ i, Real.exp (0.51 * b i / A) := by
            refine Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun t => (Real.exp_pos _).le)
              fun i _ => ?_
            refine (cshift_piece_exp hχ hA0 (h0 i) (hbA i) hs1).2.trans ?_
            have := Real.add_one_le_exp (0.51 * b i / A)
            linarith
        _ = Real.exp (0.51 * (∑ i, b i) / A) := by
            rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_div]
        _ ≤ Real.exp (0.51 * σ / A) := by
            rw [Real.exp_le_exp]
            gcongr
    have hsub : {y : Option (Fin n) → ℝ | R < s * ∑ k, y k} ⊆
        {y | Real.exp (R / A) ≤ Real.exp (s * (∑ k, y k) / A)} := by
      intro y hy
      change Real.exp (R / A) ≤ Real.exp (s * (∑ k, y k) / A)
      rw [Real.exp_le_exp]
      exact div_le_div_of_nonneg_right (le_of_lt hy) hA0.le
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (f := fun y => Real.exp (s * (∑ k, y k) / A)) (ae_of_all _ fun y => (Real.exp_pos _).le)
      hint (Real.exp (R / A))
    have h1 : Real.exp (R / A) * P.real {y | R < s * ∑ k, y k} ≤ Real.exp (0.51 * σ / A) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
        (hmk.trans hmom)
    rw [Real.exp_add, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h1
  have hsub : (fun y : Option (Fin n) → ℝ => ∑ k, y k) ⁻¹' {y | R < |y|} ⊆
      {y | R < 1 * ∑ k, y k} ∪ {y | R < -1 * ∑ k, y k} := by
    intro y hy
    have hy' : R < |∑ k, y k| := hy
    rcases lt_abs.1 hy' with h | h
    · left
      change R < 1 * ∑ k, y k
      rwa [one_mul]
    · right
      change R < -1 * ∑ k, y k
      rwa [neg_one_mul]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (hkey 1 abs_one) (hkey (-1) (by rw [abs_neg, abs_one]))

/-- The restricted total shift keeps at least two thirds of the mass when `R ≥ 4A`. -/
private lemma cshift_kept (hχ : IsShiftCutoff χ) {A σ τ R : ℝ} {n : ℕ} (hσ : 0 < σ)
    (hA : 4 * σ ≤ A) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n) (hR : 4 * A ≤ R) :
    2 / 3 ≤ (totalShift χ A σ τ n).real (Set.Icc (-R) R) := by
  have hA0 : 0 < A := by linarith
  have := (cshift_total hχ hσ hA hτ hτ1 hn).prob
  have hc : (Set.Icc (-R) R)ᶜ = {y : ℝ | R < |y|} := by
    ext y
    rw [Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le, Set.mem_ofPred_eq]
  have h := totalShift_tail hχ hσ hA hτ hτ1 hn (show 0 ≤ R by linarith)
  rw [← hc, probReal_compl_eq_one_sub measurableSet_Icc] at h
  have h1 : -(R / A) + 0.51 * σ / A ≤ -3 := by
    rw [← neg_div, ← add_div, div_le_iff₀ hA0]
    linarith
  have h2 : Real.exp (-3) ≤ 1 / 6 := by
    have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h3
    norm_num at h3
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have h4 := (Real.exp_le_exp.2 h1).trans h2
  linarith

/-- The restricted total shift belongs to the class, with constant `3`, at every number `n ≥ 1` of
ordinary pieces and every residual fraction. -/
theorem cutShift_isCentralShift (hχ : IsShiftCutoff χ) {A σ τ R : ℝ} {n : ℕ} (hσ : 0 < σ)
    (hA : 4 * σ ≤ A) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n) (hR : 4 * A ≤ R) :
    IsCentralShift 3 A σ R (cutShift χ A σ τ n R) := by
  have hQ := cshift_total hχ hσ hA hτ hτ1 hn
  have hmass := cshift_kept hχ hσ hA hτ hτ1 hn hR
  unfold cutShift
  set Q := totalShift χ A σ τ n with hQdef
  have := hQ.prob
  set K := Set.Icc (-R) R with hK
  have hKm : MeasurableSet K := measurableSet_Icc
  set p := Q.real K with hp
  have hp0 : 0 < p := by linarith
  have hQK : Q K ≠ 0 := by
    intro h
    rw [hp, measureReal_def, h] at hp0
    simp at hp0
  have hpinv : p⁻¹ ≤ 3 / 2 := by
    rw [inv_le_iff_one_le_mul₀ hp0]
    linarith
  have hpinv0 : 0 ≤ p⁻¹ := inv_nonneg.2 hp0.le
  have hint : ∀ f : ℝ → ℝ, ∫ y, f y ∂(Q[|K]) = p⁻¹ * ∫ y in K, f y ∂Q := fun f => by
    unfold ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, hp, measureReal_def]
  have hsqint : Integrable (fun y : ℝ => y ^ 2) Q := by
    refine Integrable.of_bound (by fun_prop) ((Fintype.card (Option (Fin n)) * A) ^ 2)
      (hQ.support.mono fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have habsint : Integrable (fun y : ℝ => |y|) Q := by
    refine Integrable.of_bound measurable_norm.aestronglyMeasurable
      (Fintype.card (Option (Fin n)) * A) (hQ.support.mono fun y hy => ?_)
    rwa [Real.norm_eq_abs, abs_abs]
  have hred : ∀ X c : ℝ, 0 ≤ c → X ≤ 2 * c → p⁻¹ * X ≤ 3 * c := by
    intro X c hc hX
    calc p⁻¹ * X ≤ p⁻¹ * (2 * c) := mul_le_mul_of_nonneg_left hX hpinv0
      _ ≤ 3 / 2 * (2 * c) := mul_le_mul_of_nonneg_right hpinv (by linarith)
      _ = 3 * c := by ring
  refine ⟨cond_isProbabilityMeasure hQK, ?_, ?_, fun x hx => ?_, ?_, ?_⟩
  · refine (ae_cond_mem hKm).mono fun y hy => ?_
    exact abs_le.2 hy
  · have hpre : (fun y : ℝ => -y) ⁻¹' K = K := by
      ext y
      simp only [hK, Set.mem_preimage, Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hres : (Q.restrict K).map (fun y => -y) = Q.restrict K := by
      conv_rhs => rw [← hQ.symm]
      rw [Measure.restrict_map measurable_neg hKm, hpre]
    unfold ProbabilityTheory.cond
    rw [Measure.map_smul _ measurable_neg.aemeasurable, hres]
  · have hmeas : (Q[|K]).real {y | x < |y|} ≤ p⁻¹ * Q.real {y | x < |y|} := by
      rw [measureReal_def, cond_apply hKm, ENNReal.toReal_mul, ENNReal.toReal_inv]
      refine mul_le_mul_of_nonneg_left ?_ hpinv0
      exact measureReal_mono Set.inter_subset_right
    have h' := hQ.tail x hx
    have h0 : 0 ≤ min 1 (σ / x) := by
      have := (measureReal_nonneg (μ := Q) (s := {y | x < |y|})).trans h'
      linarith
    exact hmeas.trans (hred _ _ h0 h')
  · rw [hint]
    have h' := hQ.second
    have h0 : 0 ≤ 2 * σ * A := (integral_nonneg fun y => sq_nonneg y).trans h'
    rw [mul_assoc]
    refine hred _ _ (by linarith) ?_
    refine (setIntegral_le_integral hsqint (ae_of_all _ fun y => sq_nonneg y)).trans ?_
    linarith
  · rw [hint]
    have h' := hQ.first
    have h0 : 0 ≤ 2 * σ * (1 + Real.log (A / σ)) :=
      (integral_nonneg fun y => abs_nonneg y).trans h'
    rw [mul_assoc]
    refine hred _ _ (by linarith) ?_
    refine (setIntegral_le_integral habsint (ae_of_all _ fun y => abs_nonneg y)).trans ?_
    linarith

/-- The coupling of §59.2: the total shift and the restricted total shift differ exactly with the
mass of the total shift outside `[-R, R]`. -/
theorem exists_cutShift_coupling (hχ : IsShiftCutoff χ) {A σ τ R : ℝ} {n : ℕ} (hσ : 0 < σ)
    (hA : 4 * σ ≤ A) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n) (hR : 4 * A ≤ R) :
    ∃ κ : Measure (ℝ × ℝ), κ.map Prod.fst = totalShift χ A σ τ n ∧
      κ.map Prod.snd = cutShift χ A σ τ n R ∧
      κ.real {z | z.1 ≠ z.2} = (totalShift χ A σ τ n).real {y | R < |y|} := by
  have hQ := (cshift_total hχ hσ hA hτ hτ1 hn).prob
  have hmass := cshift_kept hχ hσ hA hτ hτ1 hn hR
  unfold cutShift
  set Q := totalShift χ A σ τ n with hQdef
  set K := Set.Icc (-R) R with hK
  have hKm : MeasurableSet K := measurableSet_Icc
  have hQK : Q K ≠ 0 := by
    intro h
    rw [measureReal_def, h] at hmass
    norm_num at hmass
  have := cond_isProbabilityMeasure (μ := Q) hQK
  have hcond : Q.restrict K = Q K • Q[|K] := by
    unfold ProbabilityTheory.cond
    rw [smul_smul, ENNReal.mul_inv_cancel hQK (measure_ne_top _ _), one_smul]
  have hdiag : Measurable fun x : ℝ => (x, x) := by fun_prop
  refine ⟨(Q.restrict K).map (fun x => (x, x)) + (Q.restrict Kᶜ).prod (Q[|K]), ?_, ?_, ?_⟩
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hdiag,
      Measure.map_fst_prod, measure_univ, one_smul]
    change (Q.restrict K).map id + Q.restrict Kᶜ = Q
    rw [Measure.map_id, Measure.restrict_add_restrict_compl hKm]
  · rw [Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hdiag,
      Measure.map_snd_prod, Measure.restrict_apply_univ]
    change (Q.restrict K).map id + Q Kᶜ • Q[|K] = Q[|K]
    rw [Measure.map_id, hcond, ← add_smul, measure_add_measure_compl hKm, measure_univ, one_smul]
  · have hD : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    have h1 : (Q.restrict K).map (fun x => (x, x)) {z : ℝ × ℝ | z.1 ≠ z.2} = 0 := by
      have he : (fun x : ℝ => (x, x)) ⁻¹' {z : ℝ × ℝ | z.1 ≠ z.2} = ∅ := by
        ext x
        simp
      rw [Measure.map_apply hdiag hD, he, measure_empty]
    have h2 : (Q.restrict Kᶜ).prod (Q[|K]) {z : ℝ × ℝ | z.1 ≠ z.2} = Q Kᶜ := by
      have hae : ∀ᵐ z ∂((Q.restrict Kᶜ).prod (Q[|K])), z.1 ≠ z.2 := by
        have ha : ∀ᵐ z ∂((Q.restrict Kᶜ).prod (Q[|K])), z.1 ∈ Kᶜ :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hKm.compl)
        have hb : ∀ᵐ z ∂((Q.restrict Kᶜ).prod (Q[|K])), z.2 ∈ K :=
          Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem hKm)
        filter_upwards [ha, hb] with z hz1 hz2 hc
        exact hz1 (hc ▸ hz2)
      rw [(ae_mem_iff_measure_eq hD.nullMeasurableSet).1 hae, ← Set.univ_prod_univ,
        Measure.prod_prod,
        Measure.restrict_apply_univ, measure_univ, mul_one]
    have hc : Kᶜ = {y : ℝ | R < |y|} := by
      ext y
      rw [hK, Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le, Set.mem_ofPred_eq]
    rw [measureReal_def, add_apply, h1, h2, zero_add, hc, measureReal_def]

/-- The shift law of scale `σb` and cutoff `A` is the image under `y ↦ σy` of the law of scale `b`
and cutoff `A/σ`. -/
theorem shiftLaw_map_mul (χ : ℝ → ℝ) (hχ : Measurable χ) {A σ b : ℝ} (hσ : 0 < σ) (hb : 0 ≤ b) :
    (shiftLaw χ (A / σ) b.toNNReal).map (fun y => σ * y) = shiftLaw χ A (σ * b).toNNReal := by
  have hm : Measurable fun y : ℝ => σ * y := measurable_const_mul σ
  have hw : Measurable fun z : ℝ => ENNReal.ofReal (χ (z / A)) :=
    ENNReal.measurable_ofReal.comp (hχ.comp (measurable_id.div_const A))
  have hcauchy : (cauchyMeasure 0 b.toNNReal).map (fun y => σ * y) =
      cauchyMeasure 0 (σ * b).toNNReal := by
    by_cases h : b = 0
    · subst h
      rw [mul_zero, Real.toNNReal_zero, cauchyMeasure_zero_scale, Measure.map_dirac' hm, mul_zero]
    · have hb0 : 0 < b := lt_of_le_of_ne hb (Ne.symm h)
      have h1 : b.toNNReal ≠ 0 := by simpa using hb0
      have h2 : (σ * b).toNNReal ≠ 0 := by simpa using mul_pos hσ hb0
      rw [cauchyMeasure_of_scale_ne_zero 0 h1, cauchyMeasure_of_scale_ne_zero 0 h2]
      have hg : Measurable fun z : ℝ => cauchyPDF 0 b.toNNReal (z / σ) :=
        (measurable_cauchyPDF _ _).comp (measurable_id.div_const σ)
      have hd : cauchyPDF 0 b.toNNReal = fun y => cauchyPDF 0 b.toNNReal (σ * y / σ) := by
        funext y
        rw [mul_div_cancel_left₀ y hσ.ne']
      conv_lhs => rw [hd]
      rw [cshift_map_withDensity (g := fun z => cauchyPDF 0 b.toNNReal (z / σ)) _ hm hg,
        Real.map_volume_mul_left hσ.ne', withDensity_smul_measure, ← withDensity_smul _ hg]
      congr 1
      funext z
      rw [Pi.smul_apply, smul_eq_mul, cauchyPDF_def, cauchyPDF_def,
        ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (inv_pos.2 hσ)]
      congr 1
      rw [cauchyPDFReal_def, cauchyPDFReal_def, Real.coe_toNNReal b hb,
        Real.coe_toNNReal _ (mul_nonneg hσ.le hb), sub_zero, sub_zero]
      have h3 : 0 < z ^ 2 + (σ * b) ^ 2 := by
        have := mul_pos hσ hb0
        positivity
      have h4 : (z / σ) ^ 2 + b ^ 2 = (z ^ 2 + (σ * b) ^ 2) / σ ^ 2 := by
        field_simp
      rw [h4, inv_div]
      field_simp
  have hweight : (fun y : ℝ => ENNReal.ofReal (χ (y / (A / σ)))) =
      fun y => ENNReal.ofReal (χ (σ * y / A)) := by
    funext y
    rw [div_div_eq_mul_div, mul_comm y σ]
  have hmap : ((cauchyMeasure 0 b.toNNReal).withDensity
        fun y => ENNReal.ofReal (χ (y / (A / σ)))).map (fun y => σ * y)
      = (cauchyMeasure 0 (σ * b).toNNReal).withDensity fun y => ENNReal.ofReal (χ (y / A)) := by
    rw [hweight, cshift_map_withDensity (g := fun z => ENNReal.ofReal (χ (z / A))) _ hm hw,
      hcauchy]
  have huniv : (cauchyMeasure 0 b.toNNReal).withDensity
        (fun y => ENNReal.ofReal (χ (y / (A / σ)))) Set.univ
      = (cauchyMeasure 0 (σ * b).toNNReal).withDensity
        (fun y => ENNReal.ofReal (χ (y / A))) Set.univ := by
    rw [← hmap, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
  unfold shiftLaw
  simp only
  rw [Measure.map_smul _ hm.aemeasurable, hmap, huniv]

end AndersonEdge
