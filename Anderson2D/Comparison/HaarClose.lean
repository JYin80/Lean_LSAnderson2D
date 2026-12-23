module

public import Anderson2D.Comparison.Pass
public import Anderson2D.Comparison.DataDrift
public import Anderson2D.Scatter.Haar
public import Anderson2D.Scatter.Trace
public import Anderson2D.Scatter.Physical
public import Anderson2D.Scatter.Copies

/-!
# The Haar terminal closure of the comparison, §46.1

The total-variation cost of deleting the cutoff of (37.3) from the closing pieces, the Haar mean
zero of the update coefficient and the nonpositive mean energy drift of Haar closures, the
closure of the last piece of a root, and the terminal-completion cost of the passes, also for
selected expectations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

/-- The full Cauchy laws `C_b` of scale `b` at `0`. -/
def pieceCauchy : ℝ → Measure ℝ := fun b => cauchyMeasure 0 b.toNNReal

/-- The total strength `σ(τ + kβ)` of the pieces closed at a root of strength `a > 0` by the
terminal closure, and `0` if `a ≤ 0`. -/
def closeMass (M τ : ℝ) (n : ℕ) (a : ℝ) : ℝ :=
  if 0 < a then markProb M * (τ + (1 - τ) / n * passOpen τ n (a / markProb M)) else 0

variable {N : ℕ} [NeZero N]

/-! ### Total variation of the truncated Cauchy laws -/

section TotalVariation

/-- A shift cutoff of (37.3) takes values in `[0, 1]`. -/
private theorem hc_chi_mem {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (y : ℝ) :
    0 ≤ χ y ∧ χ y ≤ 1 := by
  have hz : ∀ y, 1 < |y| → χ y = 0 := hχ.2.2.2.2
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
    rw [hz _ (by rw [abs_of_nonneg (by simp only [Set.mem_Ici] at h2; exact h2)]; linarith
      [abs_nonneg y])] at this
    exact this
  · have := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at this

/-- A shift cutoff is measurable. -/
private theorem hc_chi_meas {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) : Measurable χ := by
  obtain ⟨K, hK⟩ := hχ.2.1
  exact hK.continuous.measurable

/-- The Cauchy law centred at `0` charges every interval `[-t, t]` with `t > 0`. -/
private theorem hc_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) (b : ℝ≥0) :
    cauchyMeasure 0 b (Set.Icc (-t) t) ≠ 0 := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_of_mem (show (0 : ℝ) ∈ Set.Icc (-t) t from ⟨by linarith, ht.le⟩)]
    simp
  · rw [cauchyMeasure_of_scale_ne_zero 0 hb, Ne, withDensity_apply_eq_zero'
      (measurable_cauchyPDF 0 b).aemeasurable]
    have : {x : ℝ | cauchyPDF 0 b x ≠ 0} ∩ Set.Icc (-t) t = Set.Icc (-t) t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _
      rw [cauchyPDF_def, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact cauchyPDF_pos 0 hb x
    rw [this, Real.volume_Icc]
    simp [ht]

/-- The law `ν_b` of (37.3) with cutoff `A > 0` is a probability measure. -/
private theorem hc_shiftLaw_prob {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A)
    (b : ℝ≥0) : IsProbabilityMeasure (shiftLaw χ A b) := by
  have hne : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      0 := by
    intro h0
    have h1 := measure_mono_null (Set.subset_univ (Set.Icc (-(A / 2)) (A / 2))) h0
    rw [withDensity_apply _ measurableSet_Icc,
      setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
        simp only
        rw [hχ.2.2.2.1 (y / A) (by
          rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
          have := abs_le.2 ⟨hy.1, hy.2⟩
          linarith), ENNReal.ofReal_one])] at h1
    simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at h1
    exact hc_cauchy_Icc_ne (by linarith) b h1
  have hnt : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hc_chi_mem hχ _).2
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne hnt

/-- The Cauchy law of scale `b` gives mass at least `1 - 2b/(πt)` to `[-t, t]`. -/
private theorem hc_cauchy_tail (b : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    1 - (cauchyMeasure 0 b).real (Set.Icc (-t) t) ≤ 2 * b / (Real.pi * t) := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, measureReal_def, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_of_mem (show (0 : ℝ) ∈ Set.Icc (-t) t from ⟨by linarith, ht.le⟩)]
    simp
  have hbR : (0 : ℝ) < b := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hb)
  have hreal : (cauchyMeasure 0 b).real (Set.Icc (-t) t) =
      2 / Real.pi * Real.arctan (t / b) := by
    rw [measureReal_def, cauchyMeasure_of_scale_ne_zero 0 hb,
      withDensity_apply _ measurableSet_Icc]
    have hpdf : (fun x => cauchyPDF 0 b x) = fun x => ENNReal.ofReal (cauchyPDFReal 0 b x) :=
      funext fun x => cauchyPDF_def 0 b x
    rw [hpdf, ← ofReal_integral_eq_lintegral_ofReal (integrable_cauchyPDFReal 0).integrableOn
      (ae_of_all _ fun x => by
        rw [cauchyPDFReal_def]; positivity)]
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ => by
        rw [cauchyPDFReal_def]; positivity),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    simp_rw [cauchyPDFReal_def', sub_zero]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) hbR.ne']
    have h1 := integral_inv_one_add_sq (a := -t / b) (b := t / b)
    rw [smul_eq_mul, h1, neg_div, Real.arctan_neg]
    push_cast [NNReal.coe_inv]
    field_simp
    ring
  rw [hreal]
  have hx : 0 < t / b := div_pos ht hbR
  have hinv : Real.arctan (b / t) = Real.pi / 2 - Real.arctan (t / b) := by
    rw [← Real.arctan_inv_of_pos hx, inv_div]
  have hle : Real.arctan (b / t) ≤ b / t := Real.arctan_le_self (div_pos hbR ht).le
  have hpi := Real.pi_pos
  have e : 1 - 2 / Real.pi * Real.arctan (t / b) = 2 / Real.pi * Real.arctan (b / t) := by
    rw [hinv]
    field_simp
  rw [e]
  calc 2 / Real.pi * Real.arctan (↑b / t) ≤ 2 / Real.pi * (b / t) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * b / (Real.pi * t) := by field_simp

/-- Deleting the cutoff of (37.3) from a piece of strength `b` costs at most
`3Kb/A` against a function bounded by `K`. -/
theorem shiftLaw_tv {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A) (b : ℝ≥0)
    {F : ℝ → ℝ} (hF : Measurable F) {K : ℝ} (hK : ∀ y, |F y| ≤ K) :
    |(∫ y, F y ∂shiftLaw χ A b) - ∫ y, F y ∂cauchyMeasure 0 b| ≤ 3 * K * b / A := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  set C := cauchyMeasure 0 b with hC
  set g : ℝ → ℝ := fun y => χ (y / A) with hg
  have hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => hc_chi_mem hχ (y / A)
  have hgm : Measurable g := (hc_chi_meas hχ).comp (measurable_id.div_const A)
  have hint : ∀ f : ℝ → ℝ, Measurable f → ∀ c : ℝ, (∀ y, |f y| ≤ c) → Integrable f C :=
    fun f hf c hc => (integrable_const c).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hc y)
  have hgi : Integrable g C := hint g hgm 1 fun y => by
    rw [abs_of_nonneg (hg01 y).1]; exact (hg01 y).2
  set z := ∫ y, g y ∂C with hz
  -- the normalization
  have hZ : ((C.withDensity fun y => ENNReal.ofReal (g y)) Set.univ) = ENNReal.ofReal z := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun y => (hg01 y).1)]
  -- `z` is at least the mass of `[-A/2, A/2]`
  have hzI : C.real (Set.Icc (-(A / 2)) (A / 2)) ≤ z := by
    rw [hz, ← integral_indicator_one measurableSet_Icc]
    refine integral_mono (hint _ (measurable_const.indicator measurableSet_Icc) 1 fun y => by
      by_cases hy : y ∈ Set.Icc (-(A / 2)) (A / 2) <;> simp [hy]) hgi fun y => ?_
    by_cases hy : y ∈ Set.Icc (-(A / 2)) (A / 2)
    · rw [Set.indicator_of_mem hy]
      simp only [Pi.one_apply, hg]
      rw [hχ.2.2.2.1 (y / A) (by
        rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
        have := abs_le.2 ⟨hy.1, hy.2⟩
        linarith)]
    · rw [Set.indicator_of_notMem hy]
      exact (hg01 y).1
  have hzpos : 0 < z := by
    refine lt_of_lt_of_le ?_ hzI
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hc_cauchy_Icc_ne (by linarith) b) (measure_ne_top _ _)
  have hz1 : z ≤ 1 := by
    have := integral_mono hgi (integrable_const (1 : ℝ)) fun y => (hg01 y).2
    simpa [hz] using this
  -- the integral against `ν_b`
  have hν : ∫ y, F y ∂shiftLaw χ A b = z⁻¹ * ∫ y, g y * F y ∂C := by
    unfold shiftLaw
    simp only
    rw [hZ, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hzpos.le,
      smul_eq_mul]
    congr 1
    have hd : (fun y => ENNReal.ofReal (g y)) = fun y => ((g y).toNNReal : ℝ≥0∞) := rfl
    rw [show (fun y => ENNReal.ofReal (χ (y / A))) = fun y => ENNReal.ofReal (g y) from rfl, hd,
      integral_withDensity_eq_integral_smul (hgm.real_toNNReal)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hg01 y).1]
  have hFi := hint F hF K hK
  have hgFi : Integrable (fun y => g y * F y) C := hint _ (hgm.mul hF) K fun y => by
    rw [abs_mul, abs_of_nonneg (hg01 y).1]
    nlinarith [hg01 y, hK y, abs_nonneg (F y)]
  have hdiff : (∫ y, F y ∂shiftLaw χ A b) - ∫ y, F y ∂C =
      ∫ y, (z⁻¹ * g y - 1) * F y ∂C := by
    rw [hν, ← integral_const_mul, ← integral_sub (hgFi.const_mul _) hFi]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    ring
  have hw : ∀ y, |z⁻¹ * g y - 1| ≤ (z⁻¹ - 1) * g y + (1 - g y) := fun y => by
    have h1 : 0 ≤ (z⁻¹ - 1) * g y :=
      mul_nonneg (by rw [sub_nonneg]; exact one_le_inv_iff₀.2 ⟨hzpos, hz1⟩) (hg01 y).1
    have h2 : 0 ≤ 1 - g y := by linarith [(hg01 y).2]
    rw [abs_le]
    constructor <;> nlinarith
  have hbound : |∫ y, (z⁻¹ * g y - 1) * F y ∂C| ≤ K * (2 * (1 - z)) := by
    calc |∫ y, (z⁻¹ * g y - 1) * F y ∂C| ≤ ∫ y, |(z⁻¹ * g y - 1) * F y| ∂C :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, K * ((z⁻¹ - 1) * g y + (1 - g y)) ∂C := by
          refine integral_mono ((hint (fun y => (z⁻¹ * g y - 1) * F y) (by fun_prop)
            (K * (z⁻¹ + 1)) fun y => ?_).abs) ?_ fun y => ?_
          · rw [abs_mul]
            have := hw y
            have h3 : (z⁻¹ - 1) * g y + (1 - g y) ≤ z⁻¹ + 1 := by
              nlinarith [hg01 y, inv_pos.2 hzpos]
            have h4 := hK y
            calc |z⁻¹ * g y - 1| * |F y| ≤ (z⁻¹ + 1) * K :=
                  mul_le_mul (this.trans h3) h4 (abs_nonneg _) (by positivity)
              _ = K * (z⁻¹ + 1) := by ring
          · exact ((hgi.const_mul (z⁻¹ - 1)).add ((integrable_const 1).sub hgi)).const_mul K
          · simp only
            rw [abs_mul, mul_comm]
            exact mul_le_mul (hK y) (hw y) (abs_nonneg _) hK0
      _ = K * (2 * (1 - z)) := by
          have h1g : Integrable (fun y => 1 - g y) C := (integrable_const 1).sub hgi
          rw [integral_const_mul, integral_add (hgi.const_mul _) h1g,
            integral_sub (integrable_const 1) hgi, integral_const_mul]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
          rw [← hz]
          field_simp
          ring
  have htail := hc_cauchy_tail b (t := A / 2) (by linarith)
  have hpi : 8 / Real.pi ≤ 3 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  have hb0 : (0 : ℝ) ≤ b := b.coe_nonneg
  rw [hdiff]
  refine hbound.trans ?_
  have h1z : 1 - z ≤ 2 * b / (Real.pi * (A / 2)) := by linarith
  have : 2 * b / (Real.pi * (A / 2)) = (8 / Real.pi) * b / A / 2 := by
    field_simp
    ring
  rw [this] at h1z
  have h8 : (8 / Real.pi) * b / A ≤ 3 * b / A :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi hb0) hA.le
  calc K * (2 * (1 - z)) ≤ K * (3 * b / A) := by
        refine mul_le_mul_of_nonneg_left ?_ hK0
        linarith
    _ = 3 * K * b / A := by ring

/-- Total variation at most `ε` between two probability measures, tested against bounded
measurable functions. -/
def haar_tv {α : Type*} [MeasurableSpace α] (μ ν : Measure α) (ε : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ ∀ F : α → ℝ, Measurable F → ∀ K : ℝ,
    (∀ y, |F y| ≤ K) → |(∫ y, F y ∂μ) - ∫ y, F y ∂ν| ≤ K * ε

/-- A probability measure is at distance `0` from itself. -/
private theorem haar_tv_refl {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : haar_tv μ μ 0 :=
  ⟨inferInstance, inferInstance, fun F _ K _ => by simp⟩

/-- Images under a measurable map. -/
private theorem haar_tv_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} {ε : ℝ} (h : haar_tv μ ν ε) {f : α → β} (hf : Measurable f) :
    haar_tv (μ.map f) (ν.map f) ε := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨inferInstance, inferInstance, fun F hF K hK => ?_⟩
  rw [integral_map hf.aemeasurable hF.aestronglyMeasurable,
    integral_map hf.aemeasurable hF.aestronglyMeasurable]
  exact h3 (F ∘ f) (hF.comp hf) K fun y => hK (f y)

/-- Products: the distances add. -/
private theorem haar_tv_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ ν₁ : Measure α} {μ₂ ν₂ : Measure β} {ε₁ ε₂ : ℝ} (h₁ : haar_tv μ₁ ν₁ ε₁)
    (h₂ : haar_tv μ₂ ν₂ ε₂) : haar_tv (μ₁.prod μ₂) (ν₁.prod ν₂) (ε₁ + ε₂) := by
  obtain ⟨p1, q1, h1⟩ := h₁
  obtain ⟨p2, q2, h2⟩ := h₂
  refine ⟨inferInstance, inferInstance, fun F hF K hK => ?_⟩
  have hint : ∀ (ρ : Measure (α × β)) [IsFiniteMeasure ρ], Integrable F ρ := fun ρ _ =>
    (integrable_const K).mono' hF.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hK y)
  have e1 : |(∫ y, F y ∂μ₁.prod μ₂) - ∫ y, F y ∂μ₁.prod ν₂| ≤ K * ε₂ := by
    rw [integral_prod _ (hint _), integral_prod _ (hint _),
      ← integral_sub (hint (μ₁.prod μ₂)).integral_prod_left
        (hint (μ₁.prod ν₂)).integral_prod_left]
    have := norm_integral_le_of_norm_le_const (μ := μ₁)
      (f := fun x => (∫ y, F (x, y) ∂μ₂) - ∫ y, F (x, y) ∂ν₂) (C := K * ε₂)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact h2 (fun y => F (x, y)) (hF.comp measurable_prodMk_left) K fun y => hK _)
    simpa [Real.norm_eq_abs] using this
  have e2 : |(∫ y, F y ∂μ₁.prod ν₂) - ∫ y, F y ∂ν₁.prod ν₂| ≤ K * ε₁ := by
    rw [integral_prod_symm _ (hint _), integral_prod_symm _ (hint _),
      ← integral_sub (hint (μ₁.prod ν₂)).integral_prod_right
        (hint (ν₁.prod ν₂)).integral_prod_right]
    have := norm_integral_le_of_norm_le_const (μ := ν₂)
      (f := fun y => (∫ x, F (x, y) ∂μ₁) - ∫ x, F (x, y) ∂ν₁) (C := K * ε₁)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        exact h1 (fun x => F (x, y)) (hF.comp measurable_prodMk_right) K fun x => hK _)
    simpa [Real.norm_eq_abs] using this
  calc |(∫ y, F y ∂μ₁.prod μ₂) - ∫ y, F y ∂ν₁.prod ν₂| ≤
        |(∫ y, F y ∂μ₁.prod μ₂) - ∫ y, F y ∂μ₁.prod ν₂| +
          |(∫ y, F y ∂μ₁.prod ν₂) - ∫ y, F y ∂ν₁.prod ν₂| := abs_sub_le _ _ _
    _ ≤ K * ε₂ + K * ε₁ := add_le_add e1 e2
    _ = K * (ε₁ + ε₂) := by ring

/-- Finite products indexed by `Fin n`: the distances add. -/
private theorem haar_tv_pi_fin {α : Type*} [MeasurableSpace α] :
    ∀ (n : ℕ) (μ ν : Fin n → Measure α) (ε : Fin n → ℝ), (∀ i, haar_tv (μ i) (ν i) (ε i)) →
      haar_tv (Measure.pi μ) (Measure.pi ν) (∑ i, ε i)
  | 0, μ, ν, ε, _ => by
    rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
    simpa using haar_tv_refl (Measure.dirac (isEmptyElim : Fin 0 → α))
  | n + 1, μ, ν, ε, h => by
    have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (h i).1
    have : ∀ i, IsProbabilityMeasure (ν i) := fun i => (h i).2.1
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove ν 0).symm.map_eq, Fin.sum_univ_succ]
    refine haar_tv_map (haar_tv_prod (h 0) ?_) (MeasurableEquiv.measurable _)
    have := haar_tv_pi_fin n (fun j => μ (Fin.succAbove 0 j)) (fun j => ν (Fin.succAbove 0 j))
      (fun j => ε (Fin.succAbove 0 j)) fun j => h _
    simpa [Fin.succAbove_zero] using this

/-- Finite products: the distances add. -/
private theorem haar_tv_pi {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ ν : ι → Measure α)
    (ε : ι → ℝ) (h : ∀ i, haar_tv (μ i) (ν i) (ε i)) :
    haar_tv (Measure.pi μ) (Measure.pi ν) (∑ i, ε i) := by
  classical
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (h i).1
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => (h i).2.1
  let e := (Fintype.equivFin ι).symm
  rw [← Measure.pi_map_piCongrLeft e μ, ← Measure.pi_map_piCongrLeft e ν, ← Equiv.sum_comp e ε]
  exact haar_tv_map (haar_tv_pi_fin _ _ _ _ fun i => h (e i)) (MeasurableEquiv.measurable _)

/-- `shiftLaw_tv` in the form of `haar_tv`. -/
private theorem haar_tv_shiftLaw {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A)
    (b : ℝ≥0) : haar_tv (shiftLaw χ A b) (cauchyMeasure 0 b) (3 * b / A) :=
  ⟨hc_shiftLaw_prob hχ hA b, inferInstance, fun F hF K hK => by
    have := shiftLaw_tv hχ hA b hF hK
    calc _ ≤ 3 * K * b / A := this
      _ = K * (3 * b / A) := by ring⟩

end TotalVariation

/-! ### Cutoff deletion and Haar closures -/

/-- The update coefficient `ζ/(1 - wζ)` has Haar mean zero for `|w| < 1`, and a decoupled copy
(`|w| = 1`) has mean coefficient `0` (§46.1.1). -/
theorem closeMean_haar {β : ℝ} (hβ : 0 < β) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    closeMean (cauchyMeasure 0 β.toNNReal) β w = 0 := by
  rcases hw.lt_or_eq with h | h
  · exact closeMean_cauchy hβ h
  · simp [closeMean, h]

/-- A Haar closure does not raise the data energy in mean (§37.2.3 with `μ = 0`). -/
theorem haar_drift {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Matrix ι ι ℂ}
    (hs : s ∈ unitaryGroup ι ℂ) (hsym : sᵀ = s) (x : ι → ℝ) (a : ι) {β : ℝ} (hβ : 0 < β) :
    ∫ y, dataEnergy (redheffer s a (closePhase β y)) x ∂cauchyMeasure 0 β.toNNReal ≤
      dataEnergy s x := by
  have h := trace_drift_le hs hsym (fun i => x i - x a) a (by simp) hβ
    (cauchyMeasure 0 β.toNNReal)
  rw [closeMean_haar hβ (entry_norm_bound_of_unitary hs a a)] at h
  simp only [dataEnergy_sub_const, norm_zero, mul_zero, zero_mul] at h
  linarith

/-! ### Chains of Haar closures -/

section Chains

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The phase `(y + iβ)/(y - iβ)` is injective in `y` for `β > 0`. -/
private theorem hc_closePhase_inj {β : ℝ} (hβ : 0 < β) : Function.Injective (closePhase β) := by
  have hne : ∀ y : ℝ, ((y : ℂ) - β * Complex.I) ≠ 0 := fun y h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  intro y y' h
  unfold closePhase at h
  rw [div_eq_div_iff (hne y) (hne y')] at h
  have h2 := congrArg Complex.im h
  simp only [mul_im, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, sub_im, zero_sub, mul_neg, add_im, zero_add, sub_re, sub_zero] at h2
  have h3 : β * (y - y') = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · linarith

/-- The phase `(y + iβ)/(y - iβ)` is measurable in `y`. -/
private theorem hc_closePhase_meas (β : ℝ) : Measurable (closePhase β) := by
  unfold closePhase
  fun_prop

/-- For `β > 0` and any `c`, almost surely under `C_β` the feedback `1 - ζ c` is nonzero. -/
private theorem hc_ae_feedback {β : ℝ} (hβ : 0 < β) (c : ℂ) :
    ∀ᵐ u ∂cauchyMeasure 0 β.toNNReal, 1 - closePhase β u * c ≠ 0 := by
  rw [ae_iff]
  by_cases hex : ∃ u₀, ¬(1 - closePhase β u₀ * c ≠ 0)
  · obtain ⟨u₀, hu₀⟩ := hex
    have hsub : {u | ¬(1 - closePhase β u * c ≠ 0)} ⊆ {u₀} := fun u hu => by
      simp only [Set.mem_ofPred_eq, not_not] at hu hu₀
      have hc0 : c ≠ 0 := fun h => by simp [h] at hu
      exact hc_closePhase_inj hβ (mul_right_cancel₀ hc0 (by linear_combination hu₀ - hu))
    refine measure_mono_null hsub ?_
    have hb : β.toNNReal ≠ 0 := by simpa using hβ
    rw [cauchyMeasure_of_scale_ne_zero 0 hb, withDensity_apply _ (measurableSet_singleton u₀)]
    simp
  · have : {u | ¬(1 - closePhase β u * c ≠ 0)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun u hu => hex ⟨u, hu⟩
    rw [this, measure_empty]

/-- The energy of real data under a unitary matrix is at most `Σ_{ij} (x_i - x_j)²`. -/
private theorem hc_dataEnergy_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (x : ι → ℝ) :
    dataEnergy S x ≤ ∑ i, ∑ j, (x i - x j) ^ 2 := by
  unfold dataEnergy
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h := entry_norm_bound_of_unitary hS i j
  have h1 : ‖S i j‖ ^ 2 ≤ 1 := by
    have := norm_nonneg (S i j)
    nlinarith
  nlinarith [sq_nonneg (x i - x j)]

omit [DecidableEq ι] in
/-- The data energy is nonnegative. -/
private theorem hc_dataEnergy_nonneg (S : Matrix ι ι ℂ) (x : ι → ℝ) : 0 ≤ dataEnergy S x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

omit [DecidableEq ι] in
/-- The data energy is measurable in a matrix with measurable entries. -/
private theorem hc_dataEnergy_meas {α : Type*} [MeasurableSpace α] {S : α → Matrix ι ι ℂ}
    (hS : ∀ i j, Measurable fun w => S w i j) (x : ι → ℝ) :
    Measurable fun w => dataEnergy (S w) x := by
  unfold dataEnergy
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (((hS i j).norm).pow_const 2).mul measurable_const

omit [Fintype ι] in
/-- The Redheffer step of a measurable matrix with a measurable phase has measurable
entries. -/
private theorem hc_redheffer_meas {α : Type*} [MeasurableSpace α] {S : α → Matrix ι ι ℂ}
    (hS : ∀ i j, Measurable fun w => S w i j) (a : ι) {z : α → ℂ} (hz : Measurable z) (i j : ι) :
    Measurable fun w => redheffer (S w) a (z w) i j := by
  have hp : Measurable fun w => portTrans (z w) := by
    unfold portTrans
    exact Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (Complex.continuous_normSq.measurable.comp hz)))
  simp only [redheffer]
  split_ifs
  · exact ((hS a a).sub (Complex.continuous_conj.measurable.comp hz)).div
      (measurable_const.sub (hz.mul (hS a a)))
  · exact (hp.mul (hS a j)).div (measurable_const.sub (hz.mul (hS a a)))
  · exact (hp.mul (hS i a)).div (measurable_const.sub (hz.mul (hS a a)))
  · exact (hS i j).add (((hz.mul (hS i a)).mul (hS a j)).div
      (measurable_const.sub (hz.mul (hS a a))))

end Chains

/-! ### The closure of the last piece of a root -/

section LastPiece

variable {N : ℕ} [NeZero N]

/-- The entries `S_{uv} = δ_{uv} + 2i √a_u G_{uv} √a_v` of the scattering matrix. -/
private theorem hc_scat_apply (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ)
    (u v : Site N) :
    scatMatrix H a E 0 u v = (if u = v then 1 else 0) +
      2 * Complex.I * (((Real.sqrt (a u) : ℝ) : ℂ) * (scatArg H a E 0)⁻¹ u v *
        ((Real.sqrt (a v) : ℝ) : ℂ)) := by
  simp only [scatMatrix, scatResolvent_eq, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.one_apply, smul_eq_mul]

omit [NeZero N] in
/-- Shifting the potential at `c` by `y` and removing the strength `a_c` adds
`(y + i a_c) e_c e_cᵀ` to the argument. -/
private theorem hc_scatArg_close (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ)
    (c : Site N) (y : ℝ) :
    scatArg (H + Matrix.diagonal (Pi.single c y)) (Function.update a c 0) E 0 =
      scatArg H a E 0 + ((y : ℂ) + (a c : ℂ) * Complex.I) • Matrix.single c c (1 : ℂ) := by
  ext u v
  simp only [scatArg, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
  rcases eq_or_ne u v with rfl | huv
  · rcases eq_or_ne u c with rfl | huc
    · simp
      ring
    · simp [huc, Ne.symm huc]
  · have : ¬(c = u ∧ c = v) := fun h => huv (h.1.symm.trans h.2)
    simp [huv, this]

end LastPiece

/-- The physical closure of the last piece of a root `c` (strength `a_c`, shift `y`): off the
entry `(c, c)` the new matrix is the Redheffer step at `c` with phase `(y + i a_c)/(y - i a_c)`,
and the entry `(c, c)` is `1` (the rank-one identity (37.4) with no remaining
strength). -/
theorem closeLast_scat {N : ℕ} [NeZero N] (H : Matrix (Site N) (Site N) ℝ) (hH : Hᵀ = H)
    (a : Site N → ℝ) (ha : ∀ x, 0 ≤ a x) (E : ℝ) (c : Site N) (hac : 0 < a c) (y : ℝ)
    (hinv : IsUnit (scatArg H a E 0).det)
    (hd : 1 - closePhase (a c) y * scatMatrix H a E 0 c c ≠ 0) :
    IsUnit (scatArg (H + Matrix.diagonal (Pi.single c y)) (Function.update a c 0) E 0).det ∧
      (∀ u v, ¬(u = c ∧ v = c) →
        scatMatrix (H + Matrix.diagonal (Pi.single c y)) (Function.update a c 0) E 0 u v =
          redheffer (scatMatrix H a E 0) c (closePhase (a c) y) u v) ∧
      scatMatrix (H + Matrix.diagonal (Pi.single c y)) (Function.update a c 0) E 0 c c = 1 := by
  set Ar := scatArg H a E 0 with hAr
  set G := Ar⁻¹ with hGdef
  set P : Matrix (Site N) (Site N) ℂ := Matrix.single c c 1 with hP
  set α : ℂ := (y : ℂ) + (a c : ℂ) * Complex.I with hα
  set w : ℂ := (y : ℂ) - (a c : ℂ) * Complex.I with hw
  have hw0 : w ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp [hw] at this
    linarith
  set r : ℂ := ((Real.sqrt (a c) : ℝ) : ℂ) with hr
  have hrr : r * r = (a c : ℂ) := by
    rw [hr, ← Complex.ofReal_mul, Real.mul_self_sqrt hac.le]
  have hAG : Ar * G = 1 := Matrix.mul_nonsing_inv _ hinv
  set d : ℂ := 1 + α * G c c with hd_def
  have hScc : scatMatrix H a E 0 c c = 1 + 2 * Complex.I * (r * r) * G c c := by
    rw [hc_scat_apply]
    simp only [ite_true, hGdef, hAr, hr]
    ring
  have hζ : closePhase (a c) y = α / w := rfl
  have hfeed : 1 - closePhase (a c) y * scatMatrix H a E 0 c c =
      -2 * Complex.I * (a c : ℂ) * d / w := by
    rw [hζ, hScc, hrr, eq_div_iff hw0, hd_def]
    field_simp
    rw [hα, hw]
    ring
  have hd0 : d ≠ 0 := fun h0 => hd (by rw [hfeed, h0]; simp)
  -- the inverse after the closure
  set G' : Matrix (Site N) (Site N) ℂ := G - (α / d) • (G * P * G) with hG'
  have hPGP : P * G * P = G c c • P := by
    rw [hP, Matrix.single_mul_mul_single, Matrix.smul_single, smul_eq_mul, one_mul, mul_one]
  have hmul : (Ar + α • P) * G' = 1 := by
    have h1 : (Ar + α • P) * G' = Ar * G - (α / d) • (Ar * G * P * G) + α • (P * G) -
        (α / d * α) • (P * G * P * G) := by
      simp only [hG', Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, Matrix.mul_assoc, smul_add]
      abel
    have hcoef : α - α / d - α / d * α * G c c = 0 := by
      field_simp
      rw [hd_def]
      ring
    rw [h1, hAG, Matrix.one_mul, hPGP, Matrix.smul_mul, smul_smul]
    have : (1 : Matrix (Site N) (Site N) ℂ) - (α / d) • (P * G) + α • (P * G) -
        (α / d * α * G c c) • (P * G) =
        1 + (α - α / d - α / d * α * G c c) • (P * G) := by
      simp only [sub_smul]
      abel
    rw [this, hcoef, zero_smul, add_zero]
  have hArg := hc_scatArg_close H a E c y
  have hunit : IsUnit (scatArg (H + Matrix.diagonal (Pi.single c y))
      (Function.update a c 0) E 0).det := by
    rw [hArg]
    exact Matrix.isUnit_det_of_right_inverse hmul
  have hinv' : (scatArg (H + Matrix.diagonal (Pi.single c y)) (Function.update a c 0) E 0)⁻¹ =
      G' := by
    rw [hArg]
    exact Matrix.inv_eq_right_inv hmul
  have hG'apply : ∀ u v, G' u v = G u v - α / d * (G u c * G c v) := by
    intro u v
    simp [hG', hP, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, ite_mul]
  have hS' : ∀ u v, scatMatrix (H + Matrix.diagonal (Pi.single c y)) (Function.update a c 0)
      E 0 u v = (if u = v then 1 else 0) + 2 * Complex.I *
        (((Real.sqrt (Function.update a c 0 u) : ℝ) : ℂ) * (G u v - α / d * (G u c * G c v)) *
          ((Real.sqrt (Function.update a c 0 v) : ℝ) : ℂ)) := by
    intro u v
    rw [hc_scat_apply, hinv', hG'apply]
  have hport : portTrans (closePhase (a c) y) = 0 := by
    have hn := norm_closePhase hac y
    unfold portTrans
    rw [Complex.normSq_eq_norm_sq, hn]
    simp
  have hgam : closeGamma (scatMatrix H a E 0 c c) (closePhase (a c) y) =
      α / (-2 * Complex.I * (a c : ℂ) * d) := by
    have hac' : (a c : ℂ) ≠ 0 := by exact_mod_cast hac.ne'
    have h2 : 1 - scatMatrix H a E 0 c c * closePhase (a c) y =
        -2 * Complex.I * (a c : ℂ) * d / w := by rw [← hfeed]; ring
    rw [closeGamma, h2, hζ]
    field_simp
  refine ⟨hunit, fun u v huv => ?_, ?_⟩
  · by_cases hu : u = c
    · subst hu
      have hv : v ≠ u := fun h => huv ⟨rfl, h⟩
      rw [hS']
      simp [redheffer, hport, hv, Ne.symm hv]
    · by_cases hv : v = c
      · subst hv
        rw [hS']
        simp [redheffer, hport, hu]
      · rw [hS', Function.update_of_ne hu, Function.update_of_ne hv, redheffer_offLabel _ _ _ hu hv,
          hgam, hc_scat_apply H a E u v, hc_scat_apply H a E u c, hc_scat_apply H a E c v]
        simp only [hu, Ne.symm hv, ite_false, zero_add, ← hAr, ← hGdef, ← hr]
        have hac' : (a c : ℂ) ≠ 0 := by exact_mod_cast hac.ne'
        have hr0 : r ≠ 0 := by
          rw [hr]; exact_mod_cast (Real.sqrt_pos.2 hac).ne'
        rw [← hrr]
        field_simp
        ring
  · rw [hS', Function.update_self]
    simp

/-! ### The terminal-completion cost -/

section Terminal

/-- The closed strength is nonnegative. -/
private theorem hc_closeMass_nonneg (M : ℝ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (n : ℕ)
    (a : ℝ) : 0 ≤ closeMass M τ n a := by
  have hσ : 0 < markProb M := Real.exp_pos _
  unfold closeMass
  split_ifs
  · exact mul_nonneg hσ.le (add_nonneg hτ0.le
      (mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  · exact le_rfl

/-- The closed strength is measurable in the strength. -/
private theorem hc_closeMass_meas (M τ : ℝ) (n : ℕ) : Measurable (closeMass M τ n) := by
  unfold closeMass passOpen
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  refine measurable_const.mul (measurable_const.add (measurable_const.mul ?_))
  exact measurable_from_nat.comp (Measurable.nat_floor (by fun_prop))

/-- `passOpen` recovers the number `n - a` of open copies at the status with `a` closed
copies. -/
private theorem hc_passOpen_grid {τ : ℝ} (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) {a : ℕ}
    (ha : a ≤ n) : passOpen τ n (τ + (1 - τ) / n * ((n : ℝ) - a)) = n - a := by
  unfold passOpen
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < 1 - τ := by linarith
  have e : (τ + (1 - τ) / n * ((n : ℝ) - a) - τ) * n / (1 - τ) = ((n - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub ha]
    field_simp
    ring
  rw [e, Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

/-- Deleting the cutoffs in the closure of one cell: the `k` open copies of strength `σβ` and the
residual piece of strength `στ` cost `3(kσβ + στ)/A`. -/
private theorem hc_closeKernel_tv {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A : ℝ} (hA : 0 < A)
    {σ τ : ℝ} {n : ℕ} (hb0 : 0 ≤ copyStrengths σ τ n 0) (hb1 : 0 ≤ copyStrengths σ τ n n)
    (p : ℝ × ℝ) :
    haar_tv (closeKernel (pieceTrunc χ A) σ τ n p) (closeKernel pieceCauchy σ τ n p)
      (3 * (passOpen τ n p.1 * copyStrengths σ τ n 0 + copyStrengths σ τ n n) / A) := by
  have h := haar_tv_map (haar_tv_prod (haar_tv_pi_fin (passOpen τ n p.1) _ _ _ fun _ =>
      haar_tv_shiftLaw hχ hA (copyStrengths σ τ n 0).toNNReal)
    (haar_tv_shiftLaw hχ hA (copyStrengths σ τ n n).toNNReal))
    (f := fun y : (Fin (passOpen τ n p.1) → ℝ) × ℝ => ((0 : ℝ), p.2 + (∑ k, y.1 k) + y.2))
    (by fun_prop)
  rw [Real.coe_toNNReal _ hb0, Real.coe_toNNReal _ hb1, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  have e : 3 * (passOpen τ n p.1 * copyStrengths σ τ n 0 + copyStrengths σ τ n n) / A =
      passOpen τ n p.1 * (3 * copyStrengths σ τ n 0 / A) + 3 * copyStrengths σ τ n n / A := by
    ring
  rw [e]
  exact h

/-- Deleting the cutoffs in the terminal closure of `B` at one sample. -/
private theorem hc_closeSample_tv {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (B : Finset (Site N))
    (w : Sample N) :
    haar_tv (closeSample (pieceTrunc χ (shiftCut M)) M τ n B w) (closeSample pieceCauchy M τ n B w)
      (∑ c, if c ∈ B then 3 * closeMass M τ n (w.2 c) / shiftCut M else 0) := by
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM _
  have hσ : 0 < markProb M := Real.exp_pos _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb0 : 0 ≤ copyStrengths (markProb M) τ n 0 := by
    unfold copyStrengths
    rw [ite_eq_left (by omega)]
    exact div_nonneg (mul_nonneg hσ.le (by linarith)) hn'.le
  have hb1 : 0 ≤ copyStrengths (markProb M) τ n n := by
    unfold copyStrengths
    rw [ite_eq_right (lt_irrefl n)]
    exact mul_nonneg hσ.le hτ0.le
  unfold closeSample
  refine haar_tv_map (haar_tv_pi _ _ _ fun c => ?_) (by fun_prop)
  by_cases h : c ∈ B ∧ 0 < w.2 c
  · simp only [ite_eq_left h, ite_eq_left h.1]
    convert hc_closeKernel_tv hχ hA hb0 hb1 (w.2 c / markProb M, 0) using 1
    rw [closeMass, ite_eq_left h.2]
    unfold copyStrengths
    rw [ite_eq_left (by omega : 0 < n), ite_eq_right (lt_irrefl n)]
    ring
  · simp only [ite_eq_right h]
    convert haar_tv_refl (Measure.dirac (w.2 c / markProb M, (0 : ℝ))) using 1
    split_ifs with hc
    · rw [closeMass, ite_eq_right (fun hp => h ⟨hc, hp⟩)]
      simp
    · rfl

end Terminal

/-- The terminal closure with truncated shifts against the Haar closure, at one sample: if the
Haar closure of `B` does not raise `F` in mean at `w`, the actual closure raises it by at most
`3K Σ_{c ∈ B} (closed strength at c)/A_*` (§46.1.1, (37.3)). -/
theorem terminal_cost_pointwise {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (B : Finset (Site N))
    {F : Sample N → ℝ} (hFm : Measurable F) {K : ℝ} (hFb : ∀ w, |F w| ≤ K) (w : Sample N)
    (hH : ∫ v, F v ∂closeSample pieceCauchy M τ n B w ≤ F w) :
    ∫ v, F v ∂closeSample (pieceTrunc χ (shiftCut M)) M τ n B w ≤
      F w + 3 * K * (∑ c ∈ B, closeMass M τ n (w.2 c)) / shiftCut M := by
  obtain ⟨-, -, h⟩ := hc_closeSample_tv hχ hM hτ0 hτ1 hn B w
  have h1 := (abs_le.1 (h F hFm K hFb)).2
  have hsum : K * (∑ c, if c ∈ B then 3 * closeMass M τ n (w.2 c) / shiftCut M else 0) =
      3 * K * (∑ c ∈ B, closeMass M τ n (w.2 c)) / shiftCut M := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  linarith

section Expectation

/-- A product of measurable families of finite measures is measurable. -/
private theorem hc_measurable_pi {β : Type*} [MeasurableSpace β] {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (κ : ∀ i, β → Measure (α i))
    [∀ i b, IsFiniteMeasure (κ i b)] (hκ : ∀ i, Measurable (κ i)) :
    Measurable fun b => Measure.pi fun i => κ i b := by
  refine Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe (hs i (Set.mem_univ _))).comp (hκ i)
  · have : (Set.univ : Set (∀ i, α i)) = Set.pi Set.univ fun _ => Set.univ := by simp
    simp_rw [this, Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe MeasurableSet.univ).comp (hκ i)

/-- A measurable family of probability measures, pushed forward by a jointly measurable map,
is measurable. -/
private theorem hc_measurable_map_kernel {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (η : α → Measure β) (hη : Measurable η)
    [hp : ∀ a, IsProbabilityMeasure (η a)] {g : α × β → γ} (hg : Measurable g) :
    Measurable fun a => (η a).map fun b => g (a, b) := by
  let κ : Kernel α β := ⟨η, hη⟩
  have : IsMarkovKernel κ := ⟨hp⟩
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have : ∀ a, ((η a).map fun b => g (a, b)) S = κ a (Prod.mk a ⁻¹' (g ⁻¹' S)) := fun a => by
    have hm : Measurable fun b => g (a, b) := hg.comp measurable_prodMk_left
    rw [Measure.map_apply hm hS]; rfl
  simp_rw [this]
  exact Kernel.measurable_kernel_prodMk_left (hg hS)

/-- A family `a ↦ ρ.map (g (a, ·))` of image measures is measurable. -/
private theorem hc_measurable_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ρ : Measure β) [SFinite ρ] {g : α × β → γ} (hg : Measurable g) :
    Measurable fun a => ρ.map fun b => g (a, b) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have : ∀ a, (ρ.map fun b => g (a, b)) S = ρ (Prod.mk a ⁻¹' (g ⁻¹' S)) := fun a => by
    have hm : Measurable fun b => g (a, b) := hg.comp measurable_prodMk_left
    rw [Measure.map_apply hm hS]; rfl
  simp_rw [this]
  exact measurable_measure_prodMk_left (hg hS)

/-- The closure kernel is measurable in the status. -/
private theorem hc_closeKernel_meas (piece : ℝ → Measure ℝ) [∀ b, SigmaFinite (piece b)]
    (σ τ : ℝ) (n : ℕ) : Measurable (closeKernel piece σ τ n) := by
  let F : ℝ × ℕ → Measure (ℝ × ℝ) := fun q =>
    ((Measure.pi fun _ : Fin q.2 => piece (copyStrengths σ τ n 0)).prod
      (piece (copyStrengths σ τ n n))).map fun y => ((0 : ℝ), q.1 + (∑ k, y.1 k) + y.2)
  have hF : Measurable F := by
    refine measurable_from_prod_countable_left fun k => ?_
    exact hc_measurable_map ((Measure.pi fun _ : Fin k => piece (copyStrengths σ τ n 0)).prod
      (piece (copyStrengths σ τ n n))) (g := fun q : ℝ × ((Fin k → ℝ) × ℝ) =>
      ((0 : ℝ), q.1 + (∑ i, q.2.1 i) + q.2.2)) (by fun_prop)
  have hO : Measurable fun t : ℝ => passOpen τ n t := by
    unfold passOpen
    exact Measurable.nat_floor (by fun_prop)
  have : closeKernel piece σ τ n = F ∘ fun p => (p.2, passOpen τ n p.1) := by
    funext p
    rfl
  rw [this]
  exact hF.comp (measurable_snd.prodMk (hO.comp measurable_fst))

/-- The closure kernel with probability piece laws is a probability kernel. -/
private theorem hc_closeKernel_prob (piece : ℝ → Measure ℝ)
    [∀ b, IsProbabilityMeasure (piece b)] (σ τ : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    IsProbabilityMeasure (closeKernel piece σ τ n p) := by
  unfold closeKernel
  infer_instance

/-- The terminal closure of `B` is measurable in the sample. -/
private theorem hc_closeSample_meas (piece : ℝ → Measure ℝ)
    [∀ b, IsProbabilityMeasure (piece b)] (M τ : ℝ) (n : ℕ) (B : Finset (Site N)) :
    Measurable (closeSample piece M τ n B) := by
  have hk : ∀ c (w : Sample N), IsProbabilityMeasure (if c ∈ B ∧ 0 < w.2 c then
      closeKernel piece (markProb M) τ n (w.2 c / markProb M, 0)
      else Measure.dirac (w.2 c / markProb M, (0 : ℝ))) := fun c w => by
    split_ifs
    · exact hc_closeKernel_prob piece _ _ _ _
    · infer_instance
  have hkm : ∀ c, Measurable fun w : Sample N => if c ∈ B ∧ 0 < w.2 c then
      closeKernel piece (markProb M) τ n (w.2 c / markProb M, 0)
      else Measure.dirac (w.2 c / markProb M, (0 : ℝ)) := fun c => by
    have hw : Measurable fun w : Sample N => (w.2 c / markProb M, (0 : ℝ)) := by fun_prop
    refine Measurable.ite ?_ ((hc_closeKernel_meas piece _ _ _).comp hw)
      (Measure.measurable_dirac.comp hw)
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const
      ((measurable_pi_apply c).comp measurable_snd))
  have : ∀ c (w : Sample N), IsFiniteMeasure (if c ∈ B ∧ 0 < w.2 c then
      closeKernel piece (markProb M) τ n (w.2 c / markProb M, 0)
      else Measure.dirac (w.2 c / markProb M, (0 : ℝ))) := fun c w => by
    have := hk c w
    infer_instance
  have hη := hc_measurable_pi _ hkm
  unfold closeSample
  exact hc_measurable_map_kernel _ hη
    (g := fun q : Sample N × (Site N → ℝ × ℝ) =>
      (fun c => q.1.1 c + (q.2 c).2, fun c => markProb M * (q.2 c).1)) (by fun_prop)

/-- The cell-with-status law is a probability measure when the cell law and the status law
are. -/
private theorem hc_cellStateLaw_prob {Lc : ℕ} (μ : Measure (Bool × CellCoord Lc))
    [IsProbabilityMeasure μ] (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (cellStateLaw μ ν) := by
  have ht : MeasurableSet {p : Bool × CellCoord Lc | p.1 = true} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hf : MeasurableSet {p : Bool × CellCoord Lc | p.1 = false} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hd : Disjoint {p : Bool × CellCoord Lc | p.1 = true} {p | p.1 = false} :=
    Set.disjoint_left.2 fun p h1 h2 => by simp_all
  have hu : {p : Bool × CellCoord Lc | p.1 = true} ∪ {p | p.1 = false} = Set.univ := by
    ext p; cases p.1 <;> simp
  refine ⟨?_⟩
  rw [cellStateLaw, add_apply, ← Set.univ_prod_univ, Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, mul_one, Measure.restrict_apply_univ]
  rw [← measure_union hd hf, hu, measure_univ]

/-- The mean closed strength of a clock status: on the grid of relative strengths the closed
strength is `σ t`, of mean `σ(τ + (1 - τ)e^{-u})`. -/
private theorem hc_clock_closeMass {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 ≤ u)
    (hnn : ∀ᵐ p ∂clockStatus χ (shiftCut M) (markProb M) τ n u, 0 ≤ p.1) :
    ∫⁻ p, ENNReal.ofReal (closeMass M τ n (markProb M * p.1))
        ∂clockStatus χ (shiftCut M) (markProb M) τ n u =
      ENNReal.ofReal (markProb M * (τ + (1 - τ) * Real.exp (-u))) := by
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM _
  have hσ : 0 < markProb M := Real.exp_pos _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hν : ∀ k, IsProbabilityMeasure (copyLaw χ (shiftCut M) (markProb M) τ n k) := fun k =>
    hc_shiftLaw_prob hχ hA _
  have hR : ∀ A : Finset (Fin n), IsProbabilityMeasure
      (stateLaw (fun k : Fin n => copyLaw χ (shiftCut M) (markProb M) τ n k) A) := fun A => by
    unfold stateLaw
    have : ∀ a : Fin n, IsProbabilityMeasure (if a ∈ A then
        copyLaw χ (shiftCut M) (markProb M) τ n a else Measure.dirac (0 : ℝ)) := fun a => by
      split_ifs <;> infer_instance
    infer_instance
  obtain ⟨hP, hmean⟩ := clockStatus_mean hχ hA hσ hτ0.le hτ1 hn hu
  have hgrid : ∀ A : Finset (Fin n),
      closeMass M τ n (markProb M * (τ + (1 - τ) / n * ((n : ℝ) - A.card))) =
        markProb M * (τ + (1 - τ) / n * ((n : ℝ) - A.card)) := by
    intro A
    have hcard : A.card ≤ n := by simpa using Finset.card_le_univ A
    have hc' : (A.card : ℝ) ≤ n := by exact_mod_cast hcard
    have ht : 0 < τ + (1 - τ) / n * ((n : ℝ) - A.card) :=
      add_pos_of_pos_of_nonneg hτ0 (mul_nonneg (div_nonneg (by linarith) hn'.le) (by linarith))
    unfold closeMass
    rw [ite_eq_left (mul_pos hσ ht), mul_div_cancel_left₀ _ hσ.ne',
      hc_passOpen_grid hτ1 hn hcard, Nat.cast_sub hcard]
  have heq : ∫⁻ p, ENNReal.ofReal (closeMass M τ n (markProb M * p.1))
        ∂clockStatus χ (shiftCut M) (markProb M) τ n u =
      ∫⁻ p, ENNReal.ofReal (markProb M * p.1) ∂clockStatus χ (shiftCut M) (markProb M) τ n u := by
    unfold clockStatus
    rw [lintegral_finsetSum_measure, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hg : Measurable fun y : Fin n → ℝ =>
        (τ + (1 - τ) / n * ((n : ℝ) - A.card), ∑ k, y k) := by fun_prop
    rw [lintegral_smul_measure, lintegral_smul_measure,
      lintegral_map (f := fun p : ℝ × ℝ => ENNReal.ofReal (closeMass M τ n (markProb M * p.1)))
        (ENNReal.measurable_ofReal.comp ((hc_closeMass_meas M τ n).comp
        (measurable_const.mul measurable_fst))) hg,
      lintegral_map (f := fun p : ℝ × ℝ => ENNReal.ofReal (markProb M * p.1)) (by fun_prop) hg]
    simp only [hgrid]
  have hint :
      Integrable (fun p : ℝ × ℝ => p.1) (clockStatus χ (shiftCut M) (markProb M) τ n u) := by
    unfold clockStatus
    refine integrable_finsetSum_measure.2 fun A _ =>
      Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).2 (integrable_const _)
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
    (hnn.mono fun p hp => mul_nonneg hσ.le hp), integral_const_mul, hmean]

end Expectation

/-- The mean closed strength at a cell of `B` under the stage law is at most
`σ(τ + e^{-s})`. -/
private theorem hc_stage_closeMass {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M))
    [IsProbabilityMeasure (stdCellLaw χ M D₁ D₂ Db cc)] (c₀ : Site N) {τ T : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (A B : Finset (Site N))
    {s : ℝ} (hs : 0 ≤ s) (c : Site N) (hcB : c ∈ B) (hcA : c ∉ A) :
    ∫⁻ w, ENNReal.ofReal (closeMass M τ n (w.2 c)) ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s ≤
      ENNReal.ofReal (markProb M * (τ + Real.exp (-s))) := by
  have hσ : 0 < markProb M := Real.exp_pos _
  have hst : ∀ c, IsProbabilityMeasure (stageStatus χ M τ T n A B s c) := fun c =>
    (stageStatus_prob hχ hM hτ0.le hτ1 hn hT A B hs c).1
  have hcl : ∀ c', IsProbabilityMeasure
      (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (stageStatus χ M τ T n A B s c')) := fun c' =>
    hc_cellStateLaw_prob _ _
  have hstc : stageStatus χ M τ T n A B s c =
      clockStatus χ (shiftCut M) (markProb M) τ n (T + s) := by
    simp [stageStatus, hcA, hcB]
  have hm0 : closeMass M τ n 0 = 0 := by simp [closeMass]
  set φ : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (closeMass M τ n (markProb M * p.1)) with hφ
  have hφm : Measurable φ := ENNReal.measurable_ofReal.comp
    ((hc_closeMass_meas M τ n).comp (measurable_const.mul measurable_fst))
  have hX : ∫⁻ p, φ p ∂stageStatus χ M τ T n A B s c ≤
      ENNReal.ofReal (markProb M * (τ + Real.exp (-s))) := by
    have hnn := (stageStatus_prob hχ hM hτ0.le hτ1 hn hT A B hs c).2
    rw [hstc] at hnn ⊢
    rw [hc_clock_closeMass hχ hM hτ0 hτ1 hn (by linarith) hnn]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hσ.le)
    have h1 : Real.exp (-(T + s)) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
    have h2 : 0 ≤ Real.exp (-(T + s)) := (Real.exp_pos _).le
    nlinarith
  have hEm := exposedMap_measurable N (cellSide M) (candPeriod M) c₀ (markProb M)
  unfold stageLaw stdExposed exposedLaw
  rw [lintegral_map (f := fun w : Sample N => ENNReal.ofReal (closeMass M τ n (w.2 c)))
    (ENNReal.measurable_ofReal.comp ((hc_closeMass_meas M τ n).comp
    ((measurable_pi_apply c).comp measurable_snd))) hEm]
  by_cases hc : c ∈ candSet N (candPeriod M) c₀
  · set i : candSet N (candPeriod M) c₀ := ⟨c, hc⟩ with hi
    have hpt : ∀ x, ENNReal.ofReal (closeMass M τ n
        ((exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M) x).2 c)) ≤ φ (x.1 i).2 := by
      intro x
      simp only [exposedMap, dite_eq_left hc, hφ]
      split_ifs
      · exact le_rfl
      · rw [hm0, ENNReal.ofReal_zero]
        exact zero_le
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_prod (fun x : (candSet N (candPeriod M) c₀ → (Bool × CellCoord (cellSide M)) ×
      (ℝ × ℝ)) × (Site N → ℝ) => φ (x.1 i).2) (hφm.comp (measurable_snd.comp
      ((measurable_pi_apply i).comp measurable_fst))).aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [← lintegral_map (f := fun q : (Bool × CellCoord (cellSide M)) × (ℝ × ℝ) => φ q.2)
      (hφm.comp measurable_snd) (measurable_pi_apply i), (measurePreserving_eval _ i).map_eq]
    refine le_trans ?_ hX
    unfold cellStateLaw
    rw [lintegral_add_measure,
      lintegral_prod (fun q : (Bool × CellCoord (cellSide M)) × (ℝ × ℝ) => φ q.2)
        (hφm.comp measurable_snd).aemeasurable,
      lintegral_prod (fun q : (Bool × CellCoord (cellSide M)) × (ℝ × ℝ) => φ q.2)
        (hφm.comp measurable_snd).aemeasurable]
    have hφ0 : φ (0, 0) = 0 := by simp [hφ, hm0]
    simp only [lintegral_const, lintegral_dirac, hφ0, zero_mul, add_zero,
      Measure.restrict_apply_univ]
    calc _ ≤ (∫⁻ p, φ p ∂stageStatus χ M τ T n A B s c) * 1 :=
          mul_le_mul_of_nonneg_left prob_le_one (zero_le)
      _ = _ := by rw [mul_one]
  · have h0 : ∀ x, ENNReal.ofReal (closeMass M τ n
        ((exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M) x).2 c)) = 0 := by
      intro x
      simp [exposedMap, dite_eq_right hc, hm0]
    simp only [h0, lintegral_zero]
    exact zero_le

/-- The terminal-completion cost after a pass of length `s` on `B`, also for selected
expectations: with a selection `g ∈ [0, 1]` measurable in the pre-closure sample and the Haar
drift of `F` nonpositive almost surely, the actual closure costs at most
`3K|B|σ(τ + e^{-s})/A_*` (§46.1.1, §46.1.5). -/
theorem terminal_cost {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M) (D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) [IsProbabilityMeasure (stdCellLaw χ M D₁ D₂ Db cc)]
    (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T)
    (A B : Finset (Site N)) (hAB : Disjoint A B) {s : ℝ} (hs : 0 ≤ s) {F : Sample N → ℝ}
    (hFm : Measurable F) {K : ℝ} (hFb : ∀ w, |F w| ≤ K)
    (hH : ∀ᵐ w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s,
      ∫ v, F v ∂closeSample pieceCauchy M τ n B w ≤ F w)
    {g : Sample N → ℝ} (hgm : Measurable g) (hg0 : ∀ w, 0 ≤ g w) (hg1 : ∀ w, g w ≤ 1) :
    ∫ w, g w * (∫ v, F v ∂closeSample (pieceTrunc χ (shiftCut M)) M τ n B w)
        ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s ≤
      ∫ w, g w * F w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s +
        3 * K * B.card * markProb M * (τ + Real.exp (-s)) / shiftCut M := by
  classical
  have hA : 0 < shiftCut M := Real.rpow_pos_of_pos hM _
  have hσ : 0 < markProb M := Real.exp_pos _
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hFb (fun _ => 0, fun _ => 0))
  have hst : ∀ c, IsProbabilityMeasure (stageStatus χ M τ T n A B s c) := fun c =>
    (stageStatus_prob hχ hM hτ0.le hτ1 hn hT A B hs c).1
  have hP : IsProbabilityMeasure (stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s) :=
    exposedLaw_isProbability _ _ _ _ _ _ _ _ hst
  have hpt : ∀ b, IsProbabilityMeasure (pieceTrunc χ (shiftCut M) b) := fun b =>
    hc_shiftLaw_prob hχ hA _
  have hcs : ∀ w, IsProbabilityMeasure (closeSample (pieceTrunc χ (shiftCut M)) M τ n B w) :=
    fun w => (hc_closeSample_tv hχ hM hτ0 hτ1 hn B w).1
  have hcm := hc_closeSample_meas (pieceTrunc χ (shiftCut M)) M τ n B
  set I : Sample N → ℝ := fun w => ∫ v, F v ∂closeSample (pieceTrunc χ (shiftCut M)) M τ n B w
    with hI
  have hIm : Measurable I :=
    (hFm.stronglyMeasurable.integral_kernel
      (κ := (⟨_, hcm⟩ : Kernel (Sample N) (Sample N)))).measurable
  have hIb : ∀ w, |I w| ≤ K := fun w => by
    have := norm_integral_le_of_norm_le_const
      (μ := closeSample (pieceTrunc χ (shiftCut M)) M τ n B w) (C := K)
      (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hFb v)
    simpa [Real.norm_eq_abs] using this
  set R : Sample N → ℝ := fun w => 3 * K / shiftCut M * ∑ c ∈ B, closeMass M τ n (w.2 c)
    with hR
  have hRle : ∀ᵐ w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s,
      g w * I w - g w * F w ≤ R w := by
    filter_upwards [hH] with w hw
    have h1 := terminal_cost_pointwise hχ hM hτ0 hτ1 hn B hFm hFb w hw
    have hRw : 3 * K * (∑ c ∈ B, closeMass M τ n (w.2 c)) / shiftCut M = R w := by
      simp only [hR]
      ring
    have hR0 : 0 ≤ R w := mul_nonneg (div_nonneg (by linarith) hA.le)
      (Finset.sum_nonneg fun c _ => hc_closeMass_nonneg M hτ0 hτ1 n _)
    calc g w * I w - g w * F w = g w * (I w - F w) := by ring
      _ ≤ g w * R w := mul_le_mul_of_nonneg_left (by linarith) (hg0 w)
      _ ≤ 1 * R w := mul_le_mul_of_nonneg_right (hg1 w) hR0
      _ = R w := one_mul _
  have hbd : ∀ {f : Sample N → ℝ}, Measurable f → (∀ w, |f w| ≤ K) →
      Integrable (fun w => g w * f w) (stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s) :=
    fun {f} hf hfb => Integrable.of_bound (hgm.mul hf).aestronglyMeasurable K
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 w)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hg1 w)).trans (hfb w))
  have hgI := hbd hIm hIb
  have hgF := hbd hFm hFb
  have hmc : ∀ c, Measurable fun w : Sample N => ENNReal.ofReal (closeMass M τ n (w.2 c)) :=
    fun c => ENNReal.measurable_ofReal.comp ((hc_closeMass_meas M τ n).comp
      ((measurable_pi_apply c).comp measurable_snd))
  have hlin : ∫⁻ w, ENNReal.ofReal (g w * I w - g w * F w)
      ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s ≤
      ENNReal.ofReal (3 * K * B.card * markProb M * (τ + Real.exp (-s)) / shiftCut M) := by
    have hc3 : 0 ≤ 3 * K / shiftCut M := div_nonneg (by linarith) hA.le
    calc _ ≤ ∫⁻ w, ENNReal.ofReal (R w) ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s :=
          lintegral_mono_ae (hRle.mono fun w hw => ENNReal.ofReal_le_ofReal hw)
      _ = ENNReal.ofReal (3 * K / shiftCut M) * ∑ c ∈ B, ∫⁻ w, ENNReal.ofReal
            (closeMass M τ n (w.2 c)) ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s := by
          simp only [hR]
          simp_rw [ENNReal.ofReal_mul hc3, ENNReal.ofReal_sum_of_nonneg fun c _ =>
            hc_closeMass_nonneg M hτ0 hτ1 n _]
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun c _ => hmc c),
            lintegral_finsetSum _ fun c _ => hmc c]
      _ ≤ ENNReal.ofReal (3 * K / shiftCut M) *
            ∑ c ∈ B, ENNReal.ofReal (markProb M * (τ + Real.exp (-s))) := by
          gcongr with c hc
          exact hc_stage_closeMass hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hs c hc
            (fun hcA => Finset.disjoint_left.1 hAB hcA hc)
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hc3]
          congr 1
          ring
  have hC : 0 ≤ 3 * K * B.card * markProb M * (τ + Real.exp (-s)) / shiftCut M := by
    have := (Real.exp_pos (-s)).le
    positivity
  have hD : ∫ w, (g w * I w - g w * F w) ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s ≤
      3 * K * B.card * markProb M * (τ + Real.exp (-s)) / shiftCut M := by
    have e := integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hgI.sub hgF)
    simp only [Pi.sub_apply] at e
    rw [e]
    have := ENNReal.toReal_le_of_le_ofReal hC hlin
    have h0 : 0 ≤ (∫⁻ w, ENNReal.ofReal (-(g w * I w - g w * F w))
        ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s).toReal := ENNReal.toReal_nonneg
    linarith
  rw [integral_sub hgI hgF] at hD
  linarith

/-! ### The Haar closure of the roots of `B` -/

section ClosureSteps

/-- Entrywise domination of the energy terms gives domination of the energy. -/
private theorem hc_dataEnergy_mono {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ} (x : ι → ℝ)
    (h : ∀ u v, ‖A u v‖ ^ 2 * (x u - x v) ^ 2 ≤ ‖B u v‖ ^ 2 * (x u - x v) ^ 2) :
    dataEnergy A x ≤ dataEnergy B x :=
  Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h u v

/-- One Haar closure does not raise the energy in mean, in lower-integral form. -/
private theorem hc_haar_lintegral {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Matrix ι ι ℂ}
    (hs : s ∈ unitaryGroup ι ℂ) (hsym : sᵀ = s) (x : ι → ℝ) (a : ι) {β : ℝ} (hβ : 0 < β) :
    ∫⁻ y, ENNReal.ofReal (dataEnergy (redheffer s a (closePhase β y)) x)
        ∂cauchyMeasure 0 β.toNNReal ≤ ENNReal.ofReal (dataEnergy s x) := by
  have hfm : Measurable fun u => dataEnergy (redheffer s a (closePhase β u)) x :=
    hc_dataEnergy_meas (hc_redheffer_meas (S := fun _ => s) (fun _ _ => measurable_const) a
      (hc_closePhase_meas β)) x
  have hfi : Integrable (fun u => dataEnergy (redheffer s a (closePhase β u)) x)
      (cauchyMeasure 0 β.toNNReal) := by
    refine (integrable_const (∑ i, ∑ j, (x i - x j) ^ 2)).mono' hfm.aestronglyMeasurable ?_
    filter_upwards [hc_ae_feedback hβ (s a a)] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hc_dataEnergy_nonneg _ _)]
    exact hc_dataEnergy_le (redheffer_mem_unitaryGroup' hs a (norm_closePhase hβ u).le hu) x
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun u => hc_dataEnergy_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal (haar_drift hs hsym x a hβ)

/-- The row of a closed ordinary copy of the copy matrix is the unit row. -/
private theorem hc_copyMatrix_closed_row {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}
    (τ : ℝ) {A : Finset (ι × Fin ncp)} {i : ι} {k : Fin ncp} (h : (i, k) ∈ A)
    (S : Matrix ι ι ℂ) (w : CopyIdx ι ncp) :
    copyMatrix τ A S (i, some k) w = if (i, some k) = w then 1 else 0 := by
  have hJ : ∀ x, copyIso τ A (i, some k) x = 0 := fun x => by
    unfold copyIso
    split_ifs with hx
    · subst hx
      simp [h]
    · rfl
  simp [copyMatrix, Matrix.mul_apply, hJ, Matrix.one_apply]

/-- The column of a closed ordinary copy of the copy matrix is the unit column. -/
private theorem hc_copyMatrix_closed_col {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}
    (τ : ℝ) {A : Finset (ι × Fin ncp)} {i : ι} {k : Fin ncp} (h : (i, k) ∈ A)
    (S : Matrix ι ι ℂ) (w : CopyIdx ι ncp) :
    copyMatrix τ A S w (i, some k) = if w = (i, some k) then 1 else 0 := by
  have hJ : ∀ x, copyIso τ A (i, some k) x = 0 := fun x => by
    unfold copyIso
    split_ifs with hx
    · subst hx
      simp [h]
    · rfl
  simp [copyMatrix, Matrix.mul_apply, hJ, Matrix.one_apply]

variable {N : ℕ} [NeZero N]

/-- The torus Hamiltonian is symmetric. -/
private theorem hc_torusHam_transpose (v : Site N → ℝ) : (torusHam N v)ᵀ = torusHam N v := by
  have hop : ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
    ext x y
    have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
      constructor <;> rintro rfl <;> abel
    have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
      constructor <;> rintro rfl <;> abel
    simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
    ring_nf
  simp only [torusHam, Matrix.transpose_add, hop, Matrix.diagonal_transpose]

/-- Shifting the potential at `c` adds a diagonal entry to the torus Hamiltonian. -/
private theorem hc_torusHam_single (v : Site N → ℝ) (c : Site N) (y : ℝ) :
    torusHam N (v + (Pi.single c y : Site N → ℝ)) =
      torusHam N v + Matrix.diagonal (Pi.single c y) := by
  rw [torusHam, torusHam, add_assoc, Matrix.diagonal_add]
  rfl

/-- The closure of the last piece of strength `a_c` at a root, with a Haar shift: almost surely
the new argument is invertible, and the energy does not rise in mean. -/
private theorem hc_step_full (v s : Site N → ℝ) (hs : ∀ x, 0 ≤ s x) (E : ℝ)
    (hinv : IsUnit (scatArg (torusHam N v) s E 0).det) (c : Site N) (hc : 0 < s c)
    (f : Site N → ℝ) :
    (∀ᵐ y ∂cauchyMeasure 0 (s c).toNNReal,
      IsUnit (scatArg (torusHam N (v + (Pi.single c y : Site N → ℝ)))
        (Function.update s c 0) E 0).det) ∧
      ∫⁻ y, ENNReal.ofReal (dataEnergy (scatMatrix (torusHam N (v + (Pi.single c y : Site N → ℝ)))
          (Function.update s c 0) E 0) f) ∂cauchyMeasure 0 (s c).toNNReal ≤
        ENNReal.ofReal (dataEnergy (scatMatrix (torusHam N v) s E 0) f) := by
  have hH := hc_torusHam_transpose v
  have hS := scatMatrix_mem_unitaryGroup hH hs E hinv
  have hsym := scatMatrix_transpose hH s E 0
  have key : ∀ᵐ y ∂cauchyMeasure 0 (s c).toNNReal, IsUnit (scatArg (torusHam N
      (v + (Pi.single c y : Site N → ℝ))) (Function.update s c 0) E 0).det ∧
      dataEnergy (scatMatrix (torusHam N (v + (Pi.single c y : Site N → ℝ)))
          (Function.update s c 0) E 0) f =
        dataEnergy (redheffer (scatMatrix (torusHam N v) s E 0) c (closePhase (s c) y)) f := by
    filter_upwards [hc_ae_feedback hc (scatMatrix (torusHam N v) s E 0 c c)] with y hy
    obtain ⟨h1, h2, -⟩ := closeLast_scat (torusHam N v) hH s hs E c hc y hinv hy
    rw [hc_torusHam_single]
    refine ⟨h1, ?_⟩
    unfold dataEnergy
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    by_cases huw : u = c ∧ w = c
    · rw [huw.1, huw.2]
      simp
    · rw [h2 u w huw]
  refine ⟨key.mono fun y hy => hy.1, ?_⟩
  calc _ = ∫⁻ y, ENNReal.ofReal (dataEnergy (redheffer (scatMatrix (torusHam N v) s E 0) c
          (closePhase (s c) y)) f) ∂cauchyMeasure 0 (s c).toNNReal :=
        lintegral_congr_ae (key.mono fun y hy => by rw [hy.2])
    _ ≤ _ := hc_haar_lintegral hS hsym f c hc

/-- The closure of a piece of strength `b < a_c` at a root, with a Haar shift (the rank-one
identity (37.4) on one ordinary copy): almost surely the new argument is invertible, and the
energy does not rise in mean. -/
private theorem hc_step_part (v s : Site N → ℝ) (hs : ∀ x, 0 ≤ s x) (E : ℝ)
    (hinv : IsUnit (scatArg (torusHam N v) s E 0).det) (c : Site N) {b : ℝ} (hb : 0 < b)
    (hbc : b < s c) (f : Site N → ℝ) :
    (∀ᵐ y ∂cauchyMeasure 0 b.toNNReal,
      IsUnit (scatArg (torusHam N (v + (Pi.single c y : Site N → ℝ)))
        (Function.update s c (s c - b)) E 0).det) ∧
      ∫⁻ y, ENNReal.ofReal (dataEnergy (scatMatrix (torusHam N (v + (Pi.single c y : Site N → ℝ)))
          (Function.update s c (s c - b)) E 0) f) ∂cauchyMeasure 0 b.toNNReal ≤
        ENNReal.ofReal (dataEnergy (scatMatrix (torusHam N v) s E 0) f) := by
  classical
  have hr0 : 0 < s c := hb.trans hbc
  set τ' : ℝ := 1 - b / s c with hτ'
  have hbr : b / s c < 1 := (div_lt_one hr0).2 hbc
  have hbr0 : 0 < b / s c := div_pos hb hr0
  have hτ0 : 0 < τ' := by rw [hτ']; linarith
  have hτ1 : τ' < 1 := by rw [hτ']; linarith
  set A₀ : Finset (Site N × Fin 1) := Finset.univ.filter fun p => p.1 ≠ c with hA₀
  set σ' : Site N → ℝ := fun x => if x = c then s c else s x / τ' with hσ'
  set ycp : ℝ → Site N × Fin 1 → ℝ := fun y p => if p.1 = c then y / s c else 0 with hycp
  have hnot : ((c, (0 : Fin 1)) : Site N × Fin 1) ∉ A₀ := by simp [hA₀]
  have hopen : ∀ x, openCount A₀ x = if x = c then 1 else 0 := fun x => by
    unfold openCount
    by_cases hx : x = c <;> simp [hx, hA₀]
  have hopen' : ∀ x, openCount (insert (c, (0 : Fin 1)) A₀) x = 0 := fun x => by
    unfold openCount
    by_cases hx : x = c
    · subst hx
      simp [hA₀, Subsingleton.elim _ (0 : Fin 1)]
    · simp [hx, hA₀]
  have hbeta : copyBeta τ' 1 = b / s c := by simp [copyBeta, hτ']
  have hdiag0 : ∀ y, (fun x => ∑ k : Fin 1, if (x, k) ∈ A₀ then σ' x * ycp y (x, k) else 0) =
      0 := fun y => by
    funext x
    by_cases hx : x = c <;> simp [hx, hA₀, hycp]
  have hdiag1 : ∀ y, (fun x => ∑ k : Fin 1, if (x, k) ∈ insert (c, (0 : Fin 1)) A₀ then
      σ' x * ycp y (x, k) else 0) = (Pi.single c y : Site N → ℝ) := fun y => by
    funext x
    by_cases hx : x = c
    · subst hx
      simp [hA₀, hycp, hσ', Subsingleton.elim _ (0 : Fin 1)]
      field_simp
    · simp [hx, hA₀, hycp]
  have hHam : ∀ y, physHam (torusHam N v) σ' A₀ (ycp y) = torusHam N v := fun y => by
    rw [physHam, hdiag0]
    exact add_eq_left.2 (Matrix.diagonal_eq_zero.2 rfl)
  have hHam' : ∀ y, physHam (torusHam N v) σ' (insert (c, (0 : Fin 1)) A₀) (ycp y) =
      torusHam N (v + (Pi.single c y : Site N → ℝ)) := fun y => by
    rw [physHam, hdiag1, hc_torusHam_single]
  have hAbs : physAbsorb σ' τ' A₀ = s := by
    funext x
    simp only [physAbsorb, copyT, hopen, hbeta, hσ']
    by_cases hx : x = c
    · subst hx
      simp only [ite_true, Nat.cast_one, mul_one]
      rw [hτ']
      field_simp
      ring
    · simp only [hx, ite_false, Nat.cast_zero, mul_zero, add_zero]
      field_simp
  have hAbs' : physAbsorb σ' τ' (insert (c, (0 : Fin 1)) A₀) = Function.update s c (s c - b) := by
    funext x
    simp only [physAbsorb, copyT, hopen', Nat.cast_zero, mul_zero, add_zero, hσ']
    by_cases hx : x = c
    · subst hx
      simp only [ite_true, Function.update_self]
      rw [hτ']
      field_simp
    · simp only [hx, ite_false, Function.update_of_ne hx]
      field_simp
  have hphase : ∀ y, closePhase (copyBeta τ' 1) (ycp y (c, 0)) = closePhase b y := fun y => by
    have hr' : (s c : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    simp only [closePhase, hbeta, hycp, ite_true]
    push_cast
    have hden : (y : ℂ) - b * Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith
    rw [div_eq_div_iff (fun h => hden (by
      have : ((y : ℂ) / s c - b / s c * Complex.I) * s c = 0 := by rw [h, zero_mul]
      rw [← this]; field_simp)) hden]
    field_simp
  have hH := hc_torusHam_transpose v
  set S := scatMatrix (torusHam N v) s E 0 with hSdef
  have hS : S ∈ unitaryGroup (Site N) ℂ := scatMatrix_mem_unitaryGroup hH hs E hinv
  have hsym : Sᵀ = S := scatMatrix_transpose hH s E 0
  set Sc := copyMatrix τ' A₀ S with hSc
  have hSc_u : Sc ∈ unitaryGroup (CopyIdx (Site N) 1) ℂ :=
    copyMatrix_mem_unitaryGroup hτ0 hτ1.le one_pos A₀ hS
  have hSc_s : Scᵀ = Sc := copyMatrix_transpose τ' A₀ hsym
  have hself := copyMatrix_self hτ0 hτ1.le one_pos hnot S
  have hphys : ∀ y, physCopyState (torusHam N v) σ' τ' A₀ (ycp y) E = S := fun y => by
    unfold physCopyState
    rw [hHam, hAbs]
  have hnew : ∀ y, physCopyState (torusHam N v) σ' τ' (insert (c, (0 : Fin 1)) A₀) (ycp y) E =
      scatMatrix (torusHam N (v + (Pi.single c y : Site N → ℝ))) (Function.update s c (s c - b))
        E 0 := fun y => by
    unfold physCopyState
    rw [hHam', hAbs']
  have hσc : 0 < σ' c := by simp [hσ', hr0]
  have hmem : ((c, (0 : Fin 1)) : Site N × Fin 1) ∈ insert (c, (0 : Fin 1)) A₀ :=
    Finset.mem_insert_self _ _
  have key : ∀ᵐ y ∂cauchyMeasure 0 b.toNNReal, IsUnit (scatArg (torusHam N
      (v + (Pi.single c y : Site N → ℝ))) (Function.update s c (s c - b)) E 0).det ∧
      dataEnergy (scatMatrix (torusHam N (v + (Pi.single c y : Site N → ℝ)))
        (Function.update s c (s c - b)) E 0) f ≤
        dataEnergy (redheffer Sc (c, some 0) (closePhase b y)) (fun p => f p.1) := by
    filter_upwards [hc_ae_feedback hb (Sc (c, some 0) (c, some 0))] with y hy
    have hinv' : IsUnit (scatArg (physHam (torusHam N v) σ' A₀ (ycp y))
        (physAbsorb σ' τ' A₀) E 0).det := by
      rw [hHam, hAbs]; exact hinv
    have hd : 1 - closePhase (copyBeta τ' 1) (ycp y (c, 0)) *
        (1 + (copyP τ' A₀ c : ℂ) * (physCopyState (torusHam N v) σ' τ' A₀ (ycp y) E - 1) c c) ≠
          0 := by
      rw [hphase, hphys, ← hself]
      exact hy
    obtain ⟨h1, h2⟩ := physCopyState_insert hτ0 hτ1 one_pos hσc hnot (ycp y) E hinv' hd
    rw [hHam', hAbs'] at h1
    refine ⟨h1, ?_⟩
    rw [← hnew, ← dataEnergy_copyMatrix hτ0 hτ1.le one_pos (insert (c, (0 : Fin 1)) A₀)]
    refine hc_dataEnergy_mono _ fun u w => ?_
    by_cases hu : u = (c, some 0)
    · have h0 : ‖copyMatrix τ' (insert (c, (0 : Fin 1)) A₀)
          (physCopyState (torusHam N v) σ' τ' (insert (c, (0 : Fin 1)) A₀) (ycp y) E) u w‖ ^ 2 *
          (f u.1 - f w.1) ^ 2 = 0 := by
        rw [hu, hc_copyMatrix_closed_row τ' hmem]
        split_ifs with h
        · rw [← h]; simp
        · simp
      rw [h0]
      positivity
    by_cases hw : w = (c, some 0)
    · have h0 : ‖copyMatrix τ' (insert (c, (0 : Fin 1)) A₀)
          (physCopyState (torusHam N v) σ' τ' (insert (c, (0 : Fin 1)) A₀) (ycp y) E) u w‖ ^ 2 *
          (f u.1 - f w.1) ^ 2 = 0 := by
        rw [hw, hc_copyMatrix_closed_col τ' hmem]
        split_ifs with h
        · rw [h]; simp
        · simp
      rw [h0]
      positivity
    rw [h2, hphys, hphase, ← hself,
      copyMatrix_close hτ0 hτ1 one_pos hnot S (closePhase b y) hu hw]
  refine ⟨key.mono fun y hy => hy.1, ?_⟩
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (dataEnergy (redheffer Sc (c, some 0) (closePhase b y))
          (fun p => f p.1)) ∂cauchyMeasure 0 b.toNNReal :=
        lintegral_mono_ae (key.mono fun y hy => ENNReal.ofReal_le_ofReal hy.2)
    _ ≤ ENNReal.ofReal (dataEnergy Sc (fun p => f p.1)) := hc_haar_lintegral hSc_u hSc_s _ _ hb
    _ = _ := by rw [hSc, dataEnergy_copyMatrix hτ0 hτ1.le one_pos]

/-- The closure of all pieces of a root `c` of strength `a_c = kb₀ + b₁` (`k` ordinary pieces of
strength `b₀` and the residual piece of strength `b₁`) with independent Haar shifts: for a
measurable `Φ` of the total shift bounded by the energy after the closure whenever the argument
is invertible there, the mean of `Φ` is at most the energy before. -/
private theorem hc_block (E : ℝ) (f : Site N → ℝ) (c : Site N) {b₀ b₁ : ℝ} (hb₀ : 0 < b₀)
    (hb₁ : 0 < b₁) : ∀ (k : ℕ) (v s : Site N → ℝ), (∀ x, 0 ≤ s x) →
    IsUnit (scatArg (torusHam N v) s E 0).det → s c = k * b₀ + b₁ →
    ∀ Φ : ℝ → ℝ≥0∞, Measurable Φ →
    (∀ Y, IsUnit (scatArg (torusHam N (v + (Pi.single c Y : Site N → ℝ)))
        (Function.update s c 0) E 0).det →
      Φ Y ≤ ENNReal.ofReal (dataEnergy (scatMatrix (torusHam N (v + (Pi.single c Y : Site N → ℝ)))
        (Function.update s c 0) E 0) f)) →
    ∫⁻ y, Φ ((∑ i, y.1 i) + y.2) ∂((Measure.pi fun _ : Fin k => cauchyMeasure 0 b₀.toNNReal).prod
        (cauchyMeasure 0 b₁.toNNReal)) ≤
      ENNReal.ofReal (dataEnergy (scatMatrix (torusHam N v) s E 0) f)
  | 0, v, s, hs, hinv, hsc, Φ, hΦ, hbd => by
    have hsc' : s c = b₁ := by simpa using hsc
    rw [Measure.pi_of_empty, lintegral_prod (fun y : (Fin 0 → ℝ) × ℝ => Φ ((∑ i, y.1 i) + y.2))
      (hΦ.comp (by fun_prop)).aemeasurable, lintegral_dirac]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    obtain ⟨h1, h2⟩ := hc_step_full v s hs E hinv c (hsc' ▸ hb₁) f
    rw [hsc'] at h1 h2
    exact (lintegral_mono_ae (h1.mono fun Y hY => hbd Y hY)).trans h2
  | k + 1, v, s, hs, hinv, hsc, Φ, hΦ, hbd => by
    have hbc : b₀ < s c := by
      rw [hsc]; push_cast
      have : 0 ≤ (k : ℝ) * b₀ := mul_nonneg (Nat.cast_nonneg _) hb₀.le
      nlinarith
    set Z := cauchyMeasure 0 b₁.toNNReal
    set C := cauchyMeasure 0 b₀.toNNReal
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hF : Measurable fun y : (Fin (k + 1) → ℝ) × ℝ => Φ ((∑ i, y.1 i) + y.2) :=
      hΦ.comp (by fun_prop)
    have hI : Measurable fun y1 : Fin (k + 1) → ℝ => ∫⁻ y2, Φ ((∑ i, y1 i) + y2) ∂Z :=
      hF.lintegral_prod_right'
    have hG : Measurable fun q : ℝ × (ℝ × ((Fin k → ℝ) × ℝ)) =>
        Φ (q.1 + ((∑ i, q.2.2.1 i) + q.2.2.2)) := hΦ.comp (by fun_prop)
    have hLHS : ∫⁻ y, Φ ((∑ i, y.1 i) + y.2)
        ∂((Measure.pi fun _ : Fin (k + 1) => C).prod Z) =
        ∫⁻ y0, ∫⁻ y, Φ (y0 + ((∑ i, y.1 i) + y.2))
          ∂((Measure.pi fun _ : Fin k => C).prod Z) ∂C := by
      rw [lintegral_prod _ hF.aemeasurable,
        ← (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => C) 0).symm.map_eq,
        lintegral_map hI e.symm.measurable,
        lintegral_prod (fun q : ℝ × (Fin k → ℝ) => ∫⁻ y2, Φ ((∑ i, e.symm q i) + y2) ∂Z)
          (hI.comp e.symm.measurable).aemeasurable]
      refine lintegral_congr fun y0 => ?_
      rw [lintegral_prod (fun y : (Fin k → ℝ) × ℝ => Φ (y0 + ((∑ i, y.1 i) + y.2)))
        ((hΦ.comp (by fun_prop :
        Measurable fun y : (Fin k → ℝ) × ℝ => y0 + ((∑ i, y.1 i) + y.2)))).aemeasurable]
      refine lintegral_congr fun y' => lintegral_congr fun y2 => ?_
      congr 1
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_zero', Fin.sum_cons]
      ring
    rw [hLHS]
    obtain ⟨h1, h2⟩ := hc_step_part v s hs E hinv c hb₀ hbc f
    refine (lintegral_mono_ae (h1.mono fun y0 hy0 => ?_)).trans h2
    have hs₁ : ∀ x, 0 ≤ Function.update s c (s c - b₀) x := fun x => by
      by_cases hx : x = c
      · subst hx; simp only [Function.update_self]; linarith
      · rw [Function.update_of_ne hx]; exact hs x
    refine hc_block E f c hb₀ hb₁ k (v + (Pi.single c y0 : Site N → ℝ))
      (Function.update s c (s c - b₀)) hs₁ hy0
      (by simp only [Function.update_self, hsc]; push_cast; ring)
      (fun Y => Φ (y0 + Y)) (hΦ.comp (measurable_const.add measurable_id)) fun Y hY => ?_
    have hv : v + (Pi.single c y0 : Site N → ℝ) + (Pi.single c Y : Site N → ℝ) =
        v + (Pi.single c (y0 + Y) : Site N → ℝ) := by
      rw [add_assoc, ← Pi.single_add]
    rw [hv, Function.update_idem] at hY ⊢
    exact hbd (y0 + Y) hY

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem hc_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem hc_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (hc_meas_det hA).inv.mul (hc_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- The energy of data `f` under the scattering matrix of a sample with extra strengths `P`. -/
def haar_energy (E : ℝ) (P f : Site N → ℝ) (w : Sample N) : ℝ≥0∞ :=
  ENNReal.ofReal (dataEnergy (scatMatrix (torusHam N w.1) (w.2 + P) E 0) f)

/-- The energy of a sample is measurable. -/
private theorem hc_energy_meas (E : ℝ) (P f : Site N → ℝ) :
    Measurable fun w : Sample N => dataEnergy (scatMatrix (torusHam N w.1) (w.2 + P) E 0) f := by
  refine hc_dataEnergy_meas (fun u v => ?_) f
  simp_rw [hc_scat_apply]
  have hA : ∀ k l, Measurable fun w : Sample N => scatArg (torusHam N w.1) (w.2 + P) E 0 k l := by
    intro k l
    simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply]
    split_ifs <;> fun_prop
  have hG := hc_meas_inv hA u v
  have hsq : ∀ x, Measurable fun w : Sample N => (((Real.sqrt ((w.2 + P) x)) : ℝ) : ℂ) :=
    fun x => Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (by fun_prop))
  exact measurable_const.add (measurable_const.mul (((hsq u).mul hG).mul (hsq v)))

/-- The sample after the closure statuses `u`: shifts added to the potential, strengths
`σ t`. -/
def haar_map (σ : ℝ) (w : Sample N) (u : Site N → ℝ × ℝ) : Sample N :=
  (fun c => w.1 c + (u c).2, fun c => σ * (u c).1)

/-- The closure kernels at the roots of `B` listed in `L`, Dirac elsewhere. -/
def haar_ker (M τ : ℝ) (n : ℕ) (B : Finset (Site N)) (L : List (Site N)) (w : Sample N) :
    Site N → Measure (ℝ × ℝ) := fun c =>
  if c ∈ L ∧ c ∈ B ∧ 0 < w.2 c then closeKernel pieceCauchy (markProb M) τ n (w.2 c / markProb M, 0)
  else Measure.dirac (w.2 c / markProb M, 0)

/-- A product law is the law of one coordinate drawn afresh and written into an independent
product in which that coordinate has any probability law. -/
private theorem hc_pi_update' {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (a : ι) (ν : Measure α)
    [IsProbabilityMeasure ν] :
    ((μ a).prod (Measure.pi (Function.update μ a ν))).map
      (fun p => Function.update p.2 a p.1) = Measure.pi μ := by
  have : ∀ i, IsProbabilityMeasure (Function.update μ a ν i) := fun i => by
    by_cases hi : i = a
    · subst hi; simp only [Function.update_self]; infer_instance
    · rw [Function.update_of_ne hi]; infer_instance
  have hm : Measurable fun p : α × (ι → α) => Function.update p.2 a p.1 :=
    measurable_update'.comp measurable_swap
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : α × (ι → α) => Function.update p.2 a p.1) ⁻¹' Set.univ.pi s =
      s a ×ˢ Set.univ.pi (Function.update s a Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h a, fun i => ?_⟩
      by_cases hi : i = a
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = a
      · subst hi; simpa using h1
      · simpa [Function.update_of_ne hi] using h2 i
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ
      (fun i => Function.update μ a ν i (Function.update s a Set.univ i)) (Finset.mem_univ a),
    ← Finset.mul_prod_erase Finset.univ (fun i => μ i (s i)) (Finset.mem_univ a)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  simp only [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- A property of one coordinate holding almost surely holds almost surely under the product. -/
private theorem hc_pi_ae_eval {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) {p : α → Prop} (h : ∀ᵐ x ∂μ i, p x) :
    ∀ᵐ u ∂Measure.pi μ, p (u i) :=
  ae_of_ae_map (measurable_pi_apply i).aemeasurable
    (by rw [(measurePreserving_eval μ i).map_eq]; exact h)

/-- Almost surely under a Dirac law the value is the atom. -/
private theorem hc_ae_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) : ∀ᵐ x ∂Measure.dirac a, x = a := by
  rw [ae_dirac_eq]
  exact Filter.eventually_pure.2 rfl

/-- The Haar closure of the roots of `B` listed in `L` does not raise the energy in mean, at a
sample with nonnegative strengths and invertible argument whose roots to close have strengths on
the grid `σ(τ + (1 - τ)(n - a)/n)` of the pieces. -/
private theorem hc_sites {M τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n)
    (B : Finset (Site N)) (E : ℝ) {P : Site N → ℝ} (hP0 : ∀ x, 0 ≤ P x)
    (hPB : ∀ c ∈ B, P c = 0) (f : Site N → ℝ) :
    ∀ (L : List (Site N)), L.Nodup → ∀ w : Sample N, (∀ x, 0 ≤ w.2 x) →
    IsUnit (scatArg (torusHam N w.1) (w.2 + P) E 0).det →
    (∀ c ∈ L, c ∈ B → 0 < w.2 c → ∃ a : ℕ, a ≤ n ∧
      w.2 c = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))) →
    ∫⁻ u, haar_energy E P f (haar_map (markProb M) w u) ∂Measure.pi (haar_ker M τ n B L w) ≤
      haar_energy E P f w
  | [], _, w, _, _, _ => by
    have hσ : 0 < markProb M := Real.exp_pos _
    have hk : ∀ c, haar_ker M τ n B [] w c = Measure.dirac (w.2 c / markProb M, 0) := fun c => by
      simp [haar_ker]
    have : ∀ c, IsProbabilityMeasure (haar_ker M τ n B [] w c) := fun c => by
      rw [hk]; infer_instance
    have hae : ∀ᵐ u ∂Measure.pi (haar_ker M τ n B [] w),
        u = fun c => (w.2 c / markProb M, (0 : ℝ)) := by
      have h1 : ∀ c, ∀ᵐ u ∂Measure.pi (haar_ker M τ n B [] w),
          u c = (w.2 c / markProb M, (0 : ℝ)) := fun c =>
        hc_pi_ae_eval (haar_ker M τ n B [] w) c (p := fun x => x = (w.2 c / markProb M, (0 : ℝ)))
          (by rw [hk]; exact hc_ae_dirac _)
      filter_upwards [ae_all_iff.2 h1] with u hu
      exact funext hu
    have hmap : haar_map (markProb M) w (fun c => (w.2 c / markProb M, (0 : ℝ))) = w := by
      refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
      · simp [haar_map]
      · simp only [haar_map]
        field_simp
    rw [lintegral_congr_ae (g := fun _ => haar_energy E P f (haar_map (markProb M) w
      (fun c => (w.2 c / markProb M, (0 : ℝ))))) (hae.mono fun u hu => by rw [hu]),
      lintegral_const, measure_univ, mul_one, hmap]
  | a :: L, hL, w, hw, hinv, hgrid => by
    have hσ : 0 < markProb M := Real.exp_pos _
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨haL, hL'⟩ := List.nodup_cons.1 hL
    have hpc : ∀ b, IsProbabilityMeasure (pieceCauchy b) := fun b => by
      unfold pieceCauchy; infer_instance
    have hkp : ∀ (L' : List (Site N)) (w' : Sample N) c,
        IsProbabilityMeasure (haar_ker M τ n B L' w' c) := fun L' w' c => by
      unfold haar_ker
      split_ifs
      · exact hc_closeKernel_prob pieceCauchy _ _ _ _
      · infer_instance
    have hFm : ∀ w' : Sample N, Measurable fun u : Site N → ℝ × ℝ =>
        haar_energy E P f (haar_map (markProb M) w' u) := fun w' =>
      ENNReal.measurable_ofReal.comp ((hc_energy_meas E P f).comp (by unfold haar_map; fun_prop))
    by_cases hact : a ∈ B ∧ 0 < w.2 a
    swap
    · have hker : haar_ker M τ n B (a :: L) w = haar_ker M τ n B L w := by
        funext c
        unfold haar_ker
        by_cases hc : c = a
        · subst hc
          simp [hact, haL]
        · simp [List.mem_cons, hc]
      rw [hker]
      exact hc_sites hτ0 hτ1 hn B E hP0 hPB f L hL' w hw hinv
        fun c hc => hgrid c (List.mem_cons_of_mem a hc)
    obtain ⟨haB, hapos⟩ := hact
    obtain ⟨a', ha'n, ha'eq⟩ := hgrid a List.mem_cons_self haB hapos
    set κ := haar_ker M τ n B (a :: L) w with hκ
    have hκa : κ a = closeKernel pieceCauchy (markProb M) τ n (w.2 a / markProb M, 0) := by
      simp [κ, haar_ker, haB, hapos]
    have hupd : Measurable fun p : (ℝ × ℝ) × (Site N → ℝ × ℝ) => Function.update p.2 a p.1 :=
      measurable_update'.comp measurable_swap
    have hF2 : Measurable fun p : (ℝ × ℝ) × (Site N → ℝ × ℝ) =>
        haar_energy E P f (haar_map (markProb M) w (Function.update p.2 a p.1)) := (hFm w).comp hupd
    set κ'' := Function.update κ a (Measure.dirac ((0 : ℝ), (0 : ℝ))) with hκ''
    have : ∀ c, IsProbabilityMeasure (κ'' c) := fun c => by
      by_cases hc : c = a
      · subst hc; simp only [κ'', Function.update_self]; infer_instance
      · simp only [κ'', Function.update_of_ne hc]; exact hkp _ _ _
    set Ψ : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ u', haar_energy E P f
      (haar_map (markProb M) w (Function.update u' a q)) ∂Measure.pi κ'' with hΨ
    have hΨm : Measurable Ψ := hF2.lintegral_prod_right'
    rw [← hc_pi_update' κ a (Measure.dirac ((0 : ℝ), (0 : ℝ))), lintegral_map (hFm w) hupd,
      lintegral_prod _ hF2.aemeasurable, hκa]
    change ∫⁻ q, Ψ q ∂closeKernel pieceCauchy (markProb M) τ n (w.2 a / markProb M, 0) ≤ _
    unfold closeKernel
    rw [lintegral_map hΨm (by fun_prop)]
    -- the block of pieces at `a`
    have hb0 : 0 < copyStrengths (markProb M) τ n 0 := by
      unfold copyStrengths
      rw [ite_eq_left (by omega)]
      exact div_pos (mul_pos hσ (by linarith)) hn'
    have hb1 : 0 < copyStrengths (markProb M) τ n n := by
      unfold copyStrengths
      rw [ite_eq_right (lt_irrefl n)]
      exact mul_pos hσ hτ0
    have hPa : P a = 0 := hPB a haB
    have hk : passOpen τ n (w.2 a / markProb M) = n - a' := by
      rw [ha'eq, mul_div_cancel_left₀ _ hσ.ne', hc_passOpen_grid hτ1 hn ha'n]
    have hsa : (w.2 + P) a = ((passOpen τ n (w.2 a / markProb M) : ℕ) : ℝ) *
        copyStrengths (markProb M) τ n 0 + copyStrengths (markProb M) τ n n := by
      rw [Pi.add_apply, hPa, add_zero, hk, Nat.cast_sub ha'n]
      unfold copyStrengths
      rw [ite_eq_left (by omega), ite_eq_right (lt_irrefl n), ha'eq]
      field_simp
      ring
    have hs : ∀ x, 0 ≤ (w.2 + P) x := fun x => add_nonneg (hw x) (hP0 x)
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) (hc_block E f a hb0 hb1
      (passOpen τ n (w.2 a / markProb M)) w.1 (w.2 + P) hs hinv hsa (fun Y => Ψ ((0 : ℝ), Y))
      (hΨm.comp (measurable_const.prodMk measurable_id)) fun Y hY => ?_)
    · simp only [zero_add]
    -- the remaining roots, by induction
    set w'' : Sample N := (w.1 + (Pi.single a Y : Site N → ℝ), Function.update w.2 a 0) with hw''
    have hupdP : Function.update (w.2 + P) a 0 = w''.2 + P := by
      funext x
      by_cases hx : x = a
      · subst hx; simp [hw'', hPa]
      · simp [hw'', Function.update_of_ne hx]
    have hker : κ'' = haar_ker M τ n B L w'' := by
      funext c
      by_cases hc : c = a
      · subst hc
        simp [κ'', haar_ker, haL, hw'']
      · simp only [κ'', Function.update_of_ne hc, κ, haar_ker, List.mem_cons, hc, false_or, hw'']
    have hae : ∀ᵐ u' ∂Measure.pi (haar_ker M τ n B L w''), u' a = ((0 : ℝ), (0 : ℝ)) := by
      have hka : haar_ker M τ n B L w'' a = Measure.dirac ((0 : ℝ), (0 : ℝ)) := by
        simp [haar_ker, haL, hw'']
      have := hkp L w''
      exact hc_pi_ae_eval (haar_ker M τ n B L w'') a (p := fun x => x = ((0 : ℝ), (0 : ℝ)))
        (by rw [hka]; exact hc_ae_dirac _)
    have hΨY : Ψ ((0 : ℝ), Y) = ∫⁻ u', haar_energy E P f (haar_map (markProb M) w'' u')
        ∂Measure.pi (haar_ker M τ n B L w'') := by
      rw [hΨ, hker]
      dsimp only
      apply lintegral_congr_ae
      filter_upwards [hae] with u' hu'
      congr 1
      refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
      · by_cases hc : c = a
        · subst hc; simp [haar_map, hw'', hu']
        · simp [haar_map, hw'', Pi.single_apply, hc]
      · by_cases hc : c = a
        · subst hc; simp [haar_map, hu']
        · simp [haar_map, Function.update_of_ne hc]
    rw [hΨY]
    have hw''0 : ∀ x, 0 ≤ w''.2 x := fun x => by
      by_cases hx : x = a
      · subst hx; simp [hw'']
      · simp [hw'', Function.update_of_ne hx, hw x]
    rw [hupdP] at hY ⊢
    exact hc_sites hτ0 hτ1 hn B E hP0 hPB f L hL' w'' hw''0 hY fun c hc hcB hcpos => by
      have hca : c ≠ a := fun h => haL (h ▸ hc)
      have hw2 : w''.2 c = w.2 c := by simp [hw'', Function.update_of_ne hca]
      rw [hw2] at hcpos ⊢
      exact hgrid c (List.mem_cons_of_mem a hc) hcB hcpos

end ClosureSteps

/-! ### Absolute continuity of the stage law -/

section StageLaw

variable {X : Type*} [MeasurableSpace X] {L Lc P : ℕ} [NeZero L] {c₀ : Site L}

/-- Absolute continuity of products indexed by `Fin n`, coordinatewise. -/
private theorem hc_pi_ac_fin {α : Type*} [MeasurableSpace α] : ∀ (n : ℕ)
    (μ ν : Fin n → Measure α), (∀ i, SigmaFinite (μ i)) → (∀ i, SigmaFinite (ν i)) →
    (∀ i, μ i ≪ ν i) → Measure.pi μ ≪ Measure.pi ν
  | 0, μ, ν, _, _, _ => by rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | n + 1, μ, ν, hμ, hν, h => by
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove ν 0).symm.map_eq]
    exact ((h 0).prod (hc_pi_ac_fin n _ _ (fun i => hμ _) (fun i => hν _) fun i => h _)).map
      (MeasurableEquiv.measurable _)

/-- Absolute continuity of finite products, coordinatewise. -/
private theorem hc_pi_ac {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ ν : ι → Measure α}
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≪ ν i) :
    Measure.pi μ ≪ Measure.pi ν := by
  classical
  let e := (Fintype.equivFin ι).symm
  rw [← Measure.pi_map_piCongrLeft e μ, ← Measure.pi_map_piCongrLeft e ν]
  exact (hc_pi_ac_fin _ _ _ (fun i => inferInstance) (fun i => inferInstance)
    fun i => h (e i)).map (MeasurableEquiv.measurable _)

/-- The restriction of a branch law `δ_b ⊗ m` to the branch `b'`. -/
private theorem hc_restrict_mk (m : Measure X) (b b' : Bool) :
    (m.map (Prod.mk b)).restrict {p : Bool × X | p.1 = b'} =
      if b = b' then m.map (Prod.mk b) else 0 := by
  have hs : MeasurableSet {p : Bool × X | p.1 = b'} :=
    measurableSet_eq_fun measurable_fst measurable_const
  rw [Measure.restrict_map measurable_prodMk_left hs]
  by_cases h : b = b'
  · subst h
    have : Prod.mk b ⁻¹' {p : Bool × X | p.1 = b} = Set.univ := by ext; simp
    rw [this, Measure.restrict_univ]; simp
  · have : Prod.mk b ⁻¹' {p : Bool × X | p.1 = b'} = ∅ := by ext; simp [h]
    rw [this, Measure.restrict_empty, Measure.map_zero]; simp [h]

/-- The law of a cell with its status, for a cell law with branch subdensities `m₁, m₂`. -/
private theorem hc_cellState_eq (m₁ m₂ : Measure (CellCoord Lc)) (st : Measure (ℝ × ℝ)) :
    cellStateLaw (m₁.map (Prod.mk true) + m₂.map (Prod.mk false)) st =
      (m₁.map (Prod.mk true)).prod st + (m₂.map (Prod.mk false)).prod (Measure.dirac (0, 0)) := by
  rw [cellStateLaw, Measure.restrict_add, Measure.restrict_add, hc_restrict_mk, hc_restrict_mk,
    hc_restrict_mk, hc_restrict_mk]
  simp

/-- `(δ_b ⊗ X) ⊗ G` rearranged is `(δ_b ⊗ G) ⊗ X`. -/
private theorem hc_mk_prod_swap {Y : Type*} [MeasurableSpace Y] (X' : Measure Y) [SFinite X']
    (G : Measure (CellCoord Lc)) [SFinite G] (b : Bool) :
    ((X'.map (Prod.mk b)).prod G).map (fun p => ((p.1.1, p.2), p.1.2)) =
      (G.map (Prod.mk b)).prod X' := by
  have e1 : (X'.map (Prod.mk b)).prod G = (X'.prod G).map (Prod.map (Prod.mk b) id) := by
    conv_lhs => rw [← Measure.map_id (μ := G)]
    exact Measure.map_prod_map _ _ measurable_prodMk_left measurable_id
  have e2 : (G.map (Prod.mk b)).prod X' = (G.prod X').map (Prod.map (Prod.mk b) id) := by
    conv_lhs => rw [← Measure.map_id (μ := X')]
    exact Measure.map_prod_map _ _ measurable_prodMk_left measurable_id
  have hm : Measurable fun p : (Bool × Y) × CellCoord Lc => ((p.1.1, p.2), p.1.2) := by fun_prop
  rw [e1, e2, ← Measure.prod_swap, Measure.map_map hm (by fun_prop),
    Measure.map_map (by fun_prop) measurable_swap]
  rfl

/-- The dominating cell law is the image of (branch and status) ⊗ `G`. -/
private theorem hc_Kc_eq (G : Measure (CellCoord Lc)) [SFinite G] (st : Measure (ℝ × ℝ))
    [SFinite st] :
    (G.map (Prod.mk true)).prod st + (G.map (Prod.mk false)).prod (Measure.dirac (0, 0)) =
      ((st.map (Prod.mk true) + (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false)).prod
        G).map (fun p => ((p.1.1, p.2), p.1.2)) := by
  rw [Measure.add_prod, Measure.map_add _ _ (by fun_prop), hc_mk_prod_swap, hc_mk_prod_swap]

/-- The exposed placement of cells assembled from (branch, status) data `ξ` and Gaussian cell
coordinates `Y` is the selected potential plus the used shifts, with the strengths of `ξ`. -/
private theorem hc_exposedMap_rep (σ : ℝ) (ξ : candSet L P c₀ → Bool × (ℝ × ℝ))
    (Y : candSet L P c₀ → CellCoord Lc) (W : Site L → ℝ) :
    exposedMap L Lc P c₀ σ (fun c => (((ξ c).1, Y c), (ξ c).2), W) =
      (specAvg_sel L Lc P c₀ (Y, W) + specAvg_shift L Lc P c₀ ξ,
        specAvg_strength L P c₀ σ ξ) := by
  refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
  · simp only [exposedMap, specAvg_sel, specAvg_shift, Pi.add_apply]
    by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = z
    · rw [dite_eq_left hz, dite_eq_left hz, dite_eq_left hz]
    · rw [dite_eq_right hz, dite_eq_right hz, dite_eq_right hz, add_zero]
  · simp only [exposedMap, specAvg_strength]

/-- The selection map is measurable. -/
private theorem hc_sel_meas : Measurable (specAvg_sel L Lc P c₀) := by
  refine Measurable.of_eval fun z => ?_
  simp only [specAvg_sel]
  by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
      (slotPlane Lc p.2) = z
  · simp only [dite_eq_left hz]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · simp only [dite_eq_right hz]
    exact (measurable_pi_apply z).comp measurable_snd

/-- The shift map is measurable. -/
private theorem hc_shift_meas : Measurable (specAvg_shift L Lc P c₀) := by
  refine Measurable.of_eval fun z => ?_
  simp only [specAvg_shift]
  by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
      (slotPlane Lc p.2) = z
  · simp only [dite_eq_left hz]
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact (MeasurableSet.const _).inter (measurableSet_eq_fun (by fun_prop) measurable_const)
  · simp only [dite_eq_right hz]
    exact measurable_const

/-- The strength map is measurable. -/
private theorem hc_strength_meas (σ : ℝ) : Measurable (specAvg_strength L P c₀ σ) := by
  refine Measurable.of_eval fun z => ?_
  simp only [specAvg_strength]
  by_cases hz : z ∈ candSet L P c₀
  · simp only [dite_eq_left hz]
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) (by fun_prop)
      measurable_const
  · simp only [dite_eq_right hz]
    exact measurable_const

/-- Independent Gaussian cell coordinates and streets, read off by the selection map, give
independent Gaussian coordinates at the sites: distinct sites read distinct coordinates. -/
private theorem hc_sel_map (g : Measure ℝ) [IsProbabilityMeasure g] :
    ((Measure.pi fun _ : candSet L P c₀ => Measure.pi fun _ : CellSlot Lc => g).prod
        (Measure.pi fun _ : Site L => g)).map (specAvg_sel L Lc P c₀) =
      Measure.pi fun _ : Site L => g := by
  classical
  refine (Measure.pi_eq (μ := fun _ : Site L => g) fun s hs => ?_).symm
  rw [Measure.map_apply hc_sel_meas (MeasurableSet.univ_pi hs)]
  -- the sets read by each cell coordinate and each street value
  set S : candSet L P c₀ → CellSlot Lc → Set ℝ := fun c t =>
    {r | ∀ z (h : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
      (slotPlane Lc p.2) = z), h.choose = (c, t) → r ∈ s z} with hS
  set S' : Site L → Set ℝ := fun z =>
    {r | (¬∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
      (slotPlane Lc p.2) = z) → r ∈ s z} with hS'
  have hpre : specAvg_sel L Lc P c₀ ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun c => Set.univ.pi fun t => S c t) ×ˢ Set.univ.pi S' := by
    ext ⟨Y, W⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, hS, hS',
      Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨fun c t z hz hch => ?_, fun z hz => ?_⟩
      · have := h z
        simp only [specAvg_sel, dite_eq_left hz, hch] at this
        exact this
      · have := h z
        simp only [specAvg_sel, dite_eq_right hz] at this
        exact this
    · rintro ⟨h1, h2⟩ z
      by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
          (slotPlane Lc p.2) = z
      · simp only [specAvg_sel, dite_eq_left hz]
        exact h1 hz.choose.1 hz.choose.2 z hz rfl
      · simp only [specAvg_sel, dite_eq_right hz]
        exact h2 z hz
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp only [Measure.pi_pi]
  -- the street factor
  have hst : ∀ z, g (S' z) = if (∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
      (slotPlane Lc p.2) = z) then 1 else g (s z) := by
    intro z
    by_cases hz : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = z
    · rw [ite_eq_left hz]
      have : S' z = Set.univ := by
        ext r
        simp only [hS', Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro h
        exact absurd hz h
      rw [this, measure_univ]
    · rw [ite_eq_right hz]
      have : S' z = s z := by
        ext r
        simp only [hS', Set.mem_ofPred_eq]
        exact ⟨fun h => h hz, fun h _ => h⟩
      rw [this]
  -- the cell factor
  have hcell : ∀ c t, g (S c t) =
      if (∃ h : (∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = cellEmb L (c : Site L) (slotPlane Lc t)), h.choose = (c, t)) then
        g (s (cellEmb L (c : Site L) (slotPlane Lc t))) else 1 := by
    intro c t
    have key : ∀ z (h : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = z), h.choose = (c, t) → z = cellEmb L (c : Site L) (slotPlane Lc t) :=
      fun z h hch => by rw [← h.choose_spec, hch]
    by_cases hc : ∃ h : (∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = cellEmb L (c : Site L) (slotPlane Lc t)), h.choose = (c, t)
    · rw [ite_eq_left hc]
      congr 1
      ext r
      simp only [hS, Set.mem_ofPred_eq]
      constructor
      · intro h
        obtain ⟨h0, hch⟩ := hc
        exact h _ h0 hch
      · intro hr z h hch
        have := key z h hch
        subst this
        exact hr
    · rw [ite_eq_right hc]
      have : S c t = Set.univ := by
        ext r
        simp only [hS, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro z h hch
        have := key z h hch
        subst this
        exact absurd ⟨h, hch⟩ hc
      rw [this, measure_univ]
  simp only [hst, hcell]
  rw [← Fintype.prod_prod_type (f := fun p : candSet L P c₀ × CellSlot Lc =>
    if (∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
        (slotPlane Lc q.2) = cellEmb L (p.1 : Site L) (slotPlane Lc p.2)), h.choose = p) then
      g (s (cellEmb L (p.1 : Site L) (slotPlane Lc p.2))) else 1)]
  have hreindex : (∏ p : candSet L P c₀ × CellSlot Lc,
      if (∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
        (slotPlane Lc q.2) = cellEmb L (p.1 : Site L) (slotPlane Lc p.2)), h.choose = p) then
        g (s (cellEmb L (p.1 : Site L) (slotPlane Lc p.2))) else 1) =
      ∏ z : Site L, if (∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
        (slotPlane Lc p.2) = z) then g (s z) else 1 := by
    refine Finset.prod_bij_ne_one (fun p _ _ => cellEmb L (p.1 : Site L) (slotPlane Lc p.2))
      (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ _ hp₁ p₂ _ hp₂ heq
      have h₁ : ∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
          (slotPlane Lc q.2) = cellEmb L (p₁.1 : Site L) (slotPlane Lc p₁.2)), h.choose = p₁ := by
        by_contra hn; exact hp₁ (ite_eq_right hn)
      have h₂ : ∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
          (slotPlane Lc q.2) = cellEmb L (p₂.1 : Site L) (slotPlane Lc p₂.2)), h.choose = p₂ := by
        by_contra hn; exact hp₂ (ite_eq_right hn)
      obtain ⟨e₁, hc₁⟩ := h₁
      obtain ⟨e₂, hc₂⟩ := h₂
      rw [← hc₁, ← hc₂]
      congr 1
      rw [heq]
    · intro z _ hz
      have hz' : ∃ p : candSet L P c₀ × CellSlot Lc, cellEmb L (p.1 : Site L)
          (slotPlane Lc p.2) = z := by by_contra hn; exact hz (ite_eq_right hn)
      refine ⟨hz'.choose, Finset.mem_univ _, ?_, hz'.choose_spec⟩
      have hc : ∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
          (slotPlane Lc q.2) = cellEmb L (hz'.choose.1 : Site L) (slotPlane Lc hz'.choose.2)),
          h.choose = hz'.choose := by
        rw [hz'.choose_spec]; exact ⟨hz', rfl⟩
      rw [ite_eq_left hc, hz'.choose_spec]
      rw [ite_eq_left hz'] at hz
      exact hz
    · intro p _ hp
      have hc : ∃ h : (∃ q : candSet L P c₀ × CellSlot Lc, cellEmb L (q.1 : Site L)
          (slotPlane Lc q.2) = cellEmb L (p.1 : Site L) (slotPlane Lc p.2)), h.choose = p := by
        by_contra hn; exact hp (ite_eq_right hn)
      rw [ite_eq_left hc, ite_eq_left hc.1]
  rw [hreindex, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun z _ => ?_
  split_ifs <;> simp

/-- The cell law with its status, for branch subdensities absolutely continuous with respect to
`G`, is absolutely continuous with respect to (branch and status) ⊗ `G`. -/
private theorem hc_cellState_ac {m₁ m₂ G : Measure (CellCoord Lc)} [SFinite G]
    (h₁ : m₁ ≪ G) (h₂ : m₂ ≪ G) (st : Measure (ℝ × ℝ)) [SFinite st] :
    cellStateLaw (m₁.map (Prod.mk true) + m₂.map (Prod.mk false)) st ≪
      ((st.map (Prod.mk true) + (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false)).prod
        G).map (fun p => ((p.1.1, p.2), p.1.2)) := by
  rw [hc_cellState_eq, ← hc_Kc_eq]
  exact Measure.AbsolutelyContinuous.add_left
    (((h₁.map measurable_prodMk_left).prod Measure.AbsolutelyContinuous.rfl).add_right _)
    (((h₂.map measurable_prodMk_left).prod Measure.AbsolutelyContinuous.rfl).add_right' _)

/-- A translate of an absolutely continuous law is absolutely continuous. -/
private theorem hc_translate_ac {ν : Measure (Site L → ℝ)} (hν : ν ≪ volume) (a : Site L → ℝ) :
    ν.map (fun v => v + a) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.map_apply (measurable_add_const a) hs]
  refine hν ?_
  rw [measure_preimage_add_right]
  exact h0

end StageLaw

/-- The stage law is absolutely continuous with respect to the image of (branch and status data)
⊗ (independent Gaussian cell coordinates and streets) under (selected potential plus used shifts,
strengths). -/
private theorem hc_stage_ac {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ}
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hτ0 : 0 < τ) (hT : 0 ≤ T) (A B : Finset (Site N))
    {s : ℝ} (hs : 0 ≤ s) :
    stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s ≪
      ((Measure.pi fun c : candSet N (candPeriod M) c₀ =>
          (stageStatus χ M τ T n A B s c).map (Prod.mk true) +
            (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false)).prod
        ((Measure.pi fun _ : candSet N (candPeriod M) c₀ =>
          Measure.pi fun _ : CellSlot (cellSide M) => gaussianReal 0 (Real.toNNReal M⁻¹)).prod
          (Measure.pi fun _ : Site N => gaussianReal 0 (Real.toNNReal M⁻¹)))).map
        (fun p => (specAvg_sel N (cellSide M) (candPeriod M) c₀ p.2 +
          specAvg_shift N (cellSide M) (candPeriod M) c₀ p.1,
          specAvg_strength N (candPeriod M) c₀ (markProb M) p.1)) := by
  have hst : ∀ c, IsProbabilityMeasure (stageStatus χ M τ T n A B s c) := fun c =>
    (stageStatus_prob hχ hM hτ0.le hτ1 hn hT A B hs c).1
  set g := gaussianReal 0 (Real.toNNReal M⁻¹) with hg
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by simpa using inv_pos.2 hM
  set G := Measure.pi fun _ : CellSlot (cellSide M) => g with hG
  set m₁ := (volume : Measure (CellCoord (cellSide M))).withDensity (fun y => ENNReal.ofReal
    (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)) with hm₁
  set m₂ := (volume : Measure (CellCoord (cellSide M))).withDensity (fun y => ENNReal.ofReal
    (gaussDens M y - markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y)) with hm₂
  have hcell : stdCellLaw χ M D₁ D₂ Db cc = m₁.map (Prod.mk true) + m₂.map (Prod.mk false) := by
    simp only [stdCellLaw, cellLaw, Measure.dirac_prod, hm₁, hm₂]
  have hvolG : (volume : Measure (CellCoord (cellSide M))) ≪ G := by
    rw [volume_pi]
    exact hc_pi_ac fun _ => gaussianReal_absolutelyContinuous' 0 hv
  have h₁ : m₁ ≪ G := (withDensity_absolutelyContinuous _ _).trans hvolG
  have h₂ : m₂ ≪ G := (withDensity_absolutelyContinuous _ _).trans hvolG
  set D : candSet N (candPeriod M) c₀ → Measure (Bool × (ℝ × ℝ)) := fun c =>
    (stageStatus χ M τ T n A B s c).map (Prod.mk true) +
      (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false) with hD
  have hDfin : ∀ c, IsFiniteMeasure (D c) := fun c => by
    simp only [hD]; infer_instance
  set ζ : (Bool × (ℝ × ℝ)) × CellCoord (cellSide M) →
      (Bool × CellCoord (cellSide M)) × (ℝ × ℝ) := fun p => ((p.1.1, p.2), p.1.2) with hζ
  have hζm : Measurable ζ := by fun_prop
  have hKfin : ∀ c, SigmaFinite (((D c).prod G).map ζ) := fun c => by
    have : IsFiniteMeasure (((D c).prod G).map ζ) := inferInstance
    infer_instance
  have hκfin : ∀ c : candSet N (candPeriod M) c₀, SigmaFinite
      (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (stageStatus χ M τ T n A B s c)) := fun c => by
    have : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
      unfold stdCellLaw cellLaw
      infer_instance
    unfold cellStateLaw
    infer_instance
  have hκK : ∀ c : candSet N (candPeriod M) c₀,
      cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (stageStatus χ M τ T n A B s c) ≪
        ((D c).prod G).map ζ := fun c => by
    rw [hcell]
    exact hc_cellState_ac h₁ h₂ _
  have heq : (Measure.pi fun c => ((D c).prod G).map ζ) =
      ((Measure.pi D).prod (Measure.pi fun _ : candSet N (candPeriod M) c₀ => G)).map
        fun q c => (((q.1 c).1, q.2 c), (q.1 c).2) := by
    rw [← Measure.pi_map_pi (fun c => hζm.aemeasurable),
      ← (measurePreserving_arrowProdEquivProdArrow _ _ _ D (fun _ => G)).symm.map_eq,
      Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
    rfl
  have hpi : (Measure.pi fun c : candSet N (candPeriod M) c₀ =>
      cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (stageStatus χ M τ T n A B s c)) ≪
      ((Measure.pi D).prod (Measure.pi fun _ : candSet N (candPeriod M) c₀ => G)).map
        fun q c => (((q.1 c).1, q.2 c), (q.1 c).2) := heq ▸ hc_pi_ac hκK
  have hR : Measurable fun q : (candSet N (candPeriod M) c₀ → Bool × (ℝ × ℝ)) ×
      (candSet N (candPeriod M) c₀ → CellCoord (cellSide M)) =>
        fun c => (((q.1 c).1, q.2 c), (q.1 c).2) := by
    fun_prop
  set Gs := Measure.pi fun _ : Site N => g with hGs
  have hE := exposedMap_measurable N (cellSide M) (candPeriod M) c₀ (markProb M)
  calc stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s =
      ((Measure.pi fun c : candSet N (candPeriod M) c₀ =>
          cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (stageStatus χ M τ T n A B s c)).prod Gs).map
        (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M)) := rfl
    _ ≪ ((((Measure.pi D).prod (Measure.pi fun _ : candSet N (candPeriod M) c₀ => G)).map
          fun q c => (((q.1 c).1, q.2 c), (q.1 c).2)).prod Gs).map
          (exposedMap N (cellSide M) (candPeriod M) c₀ (markProb M)) :=
        (hpi.prod Measure.AbsolutelyContinuous.rfl).map hE
    _ = _ := by
        have e1 : (((Measure.pi D).prod (Measure.pi fun _ : candSet N (candPeriod M) c₀ => G)).map
            fun q c => (((q.1 c).1, q.2 c), (q.1 c).2)).prod Gs =
            (((Measure.pi D).prod (Measure.pi fun _ : candSet N (candPeriod M) c₀ => G)).prod
              Gs).map (Prod.map (fun q c => (((q.1 c).1, q.2 c), (q.1 c).2)) id) := by
          conv_lhs => rw [← Measure.map_id (μ := Gs)]
          exact Measure.map_prod_map _ _ hR measurable_id
        rw [e1, ← (measurePreserving_prodAssoc (Measure.pi D)
          (Measure.pi fun _ : candSet N (candPeriod M) c₀ => G) Gs).symm.map_eq,
          Measure.map_map (hR.prodMap measurable_id) (MeasurableEquiv.measurable _),
          Measure.map_map hE ((hR.prodMap measurable_id).comp (MeasurableEquiv.measurable _))]
        congr 1
        funext p
        exact hc_exposedMap_rep (markProb M) p.1 p.2.1 p.2.2

/-- The clipped probed energy `min(V, Σ_{u,v} |S_uv|² (f(u) - f(v))²)` of §46.1.1 [step:KC2] is
measurable in the sample. -/
theorem haar_probedEnergy_measurable (E γ : ℝ) (i j : Site N) (f : Site N → ℝ) :
    Measurable fun v : Sample N => min ((N : ℝ) ^ 2) (dataEnergy (probedScat N E γ i j v) f) :=
  measurable_const.min (hc_energy_meas E (probeVec i j γ) f)

/-- Almost surely under the stage law the strengths are nonnegative, a positive strength lies on
the grid `σ(τ + (1 - τ)(n - a)/n)`, and the argument with extra strengths `P` is
invertible. -/
private theorem hc_stage_good {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (A B : Finset (Site N)) {s : ℝ}
    (hs : 0 ≤ s) (E : ℝ) (P : Site N → ℝ) :
    ∀ᵐ w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s, (∀ x, 0 ≤ w.2 x) ∧
      (∀ c, 0 < w.2 c → ∃ a : ℕ, a ≤ n ∧
        w.2 c = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))) ∧
      IsUnit (scatArg (torusHam N w.1) (w.2 + P) E 0).det := by
  classical
  have hσ : 0 < markProb M := Real.exp_pos _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by simpa using inv_pos.2 hM
  set g := gaussianReal 0 (Real.toNNReal M⁻¹) with hg
  -- the grid of relative strengths
  set Gr : Set ℝ := {t | t = 0 ∨ ∃ a : ℕ, a ≤ n ∧ t = τ + (1 - τ) / n * ((n : ℝ) - a)} with hGr
  have hGrfin : Gr.Finite := by
    refine (Finset.finite_toSet (insert (0 : ℝ) ((Finset.range (n + 1)).image
      fun a : ℕ => τ + (1 - τ) / n * ((n : ℝ) - a)))).subset ?_
    rintro t (h | ⟨a, ha, rfl⟩)
    · simp [h]
    · simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_range, Set.mem_insert_iff,
        Set.mem_image, Set.mem_Iio]
      exact Or.inr ⟨a, by omega, rfl⟩
  have hGrm : MeasurableSet Gr := hGrfin.measurableSet
  have hGr0 : ∀ t ∈ Gr, 0 ≤ t := by
    rintro t (h | ⟨a, ha, rfl⟩)
    · rw [h]
    · have : (a : ℝ) ≤ n := by exact_mod_cast ha
      exact add_nonneg hτ0.le (mul_nonneg (div_nonneg (by linarith) hn'.le) (by linarith))
  -- the statuses lie on the grid
  have hS : MeasurableSet {p : ℝ × ℝ | ¬ p.1 ∈ Gr} := (hGrm.preimage measurable_fst).compl
  have hclock : ∀ u, ∀ᵐ p ∂clockStatus χ (shiftCut M) (markProb M) τ n u, p.1 ∈ Gr := fun u => by
    rw [ae_iff]
    unfold clockStatus
    rw [_root_.sum_apply]
    refine Finset.sum_eq_zero fun A' _ => ?_
    rw [smul_apply, Measure.map_apply (by fun_prop) hS, smul_eq_mul]
    have hA' : A'.card ≤ n := by simpa using Finset.card_le_univ A'
    have hpre : (fun y : Fin n → ℝ => (τ + (1 - τ) / n * ((n : ℝ) - A'.card), ∑ k, y k)) ⁻¹'
        {p : ℝ × ℝ | ¬ p.1 ∈ Gr} = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_not]
      exact Or.inr ⟨A'.card, hA', rfl⟩
    rw [hpre, measure_empty, mul_zero]
  have hcomp : ∀ᵐ p ∂completeStatus χ (shiftCut M) (markProb M) τ n, p.1 ∈ Gr := by
    rw [ae_iff]
    unfold completeStatus
    rw [Measure.map_apply (by fun_prop) hS]
    have hpre : (fun y : Fin (n + 1) → ℝ => ((0 : ℝ), ∑ k, y k)) ⁻¹'
        {p : ℝ × ℝ | ¬ p.1 ∈ Gr} = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_not]
      exact Or.inl rfl
    rw [hpre, measure_empty]
  have hstat : ∀ c, ∀ᵐ p ∂stageStatus χ M τ T n A B s c, p.1 ∈ Gr := fun c => by
    unfold stageStatus
    split_ifs
    · exact hclock T
    · exact hclock (T + s)
    · exact hcomp
  set D : candSet N (candPeriod M) c₀ → Measure (Bool × (ℝ × ℝ)) := fun c =>
    (stageStatus χ M τ T n A B s c).map (Prod.mk true) +
      (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (Prod.mk false) with hD
  have hst : ∀ c, IsProbabilityMeasure (stageStatus χ M τ T n A B s c) := fun c =>
    (stageStatus_prob hχ hM hτ0.le hτ1 hn hT A B hs c).1
  have hDfin : ∀ c, IsFiniteMeasure (D c) := fun c => by
    simp only [hD]; infer_instance
  have hset : MeasurableSet {x : Bool × (ℝ × ℝ) | x.2.1 ∈ Gr} :=
    hGrm.preimage (measurable_fst.comp measurable_snd)
  have hDc : ∀ c, ∀ᵐ x ∂D c, x.2.1 ∈ Gr := fun c => by
    rw [ae_add_measure_iff]
    constructor
    · rw [ae_map_iff measurable_prodMk_left.aemeasurable hset]
      exact hstat c
    · rw [ae_map_iff measurable_prodMk_left.aemeasurable hset]
      exact (hc_ae_dirac _).mono fun x hx => by rw [hx]; exact Or.inl rfl
  have hd : ∀ᵐ d ∂Measure.pi D, ∀ c, (d c).2.1 ∈ Gr :=
    ae_all_iff.2 fun c => (Measure.quasiMeasurePreserving_eval D c).ae (hDc c)
  -- the good set is measurable
  have hA : ∀ k l, Measurable fun w : Sample N =>
      scatArg (torusHam N w.1) (w.2 + P) E 0 k l := by
    intro k l
    simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply]
    split_ifs <;> fun_prop
  have hTfin : ∀ c : Site N, MeasurableSet {w : Sample N | 0 < w.2 c → ∃ a : ℕ, a ≤ n ∧
      w.2 c = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))} := fun c => by
    have hT : MeasurableSet {r : ℝ | ∃ a : ℕ, a ≤ n ∧
        r = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))} := by
      refine Set.Finite.measurableSet ((Finset.finite_toSet ((Finset.range (n + 1)).image
        fun a : ℕ => markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a)))).subset ?_)
      rintro r ⟨a, ha, rfl⟩
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
      exact ⟨a, by omega, rfl⟩
    have hm : Measurable fun w : Sample N => w.2 c := (measurable_pi_apply c).comp measurable_snd
    have : {w : Sample N | 0 < w.2 c → ∃ a : ℕ, a ≤ n ∧
        w.2 c = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))} =
        {w : Sample N | 0 < w.2 c}ᶜ ∪ (fun w : Sample N => w.2 c) ⁻¹'
          {r : ℝ | ∃ a : ℕ, a ≤ n ∧ r = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage]
      tauto
    rw [this]
    exact (measurableSet_lt measurable_const hm).compl.union (hm hT)
  have hQm : MeasurableSet {w : Sample N | (∀ x, 0 ≤ w.2 x) ∧
      (∀ c, 0 < w.2 c → ∃ a : ℕ, a ≤ n ∧
        w.2 c = markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a))) ∧
      IsUnit (scatArg (torusHam N w.1) (w.2 + P) E 0).det} := by
    rw [Set.ofPred_and, Set.ofPred_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun x =>
        measurableSet_le measurable_const ((measurable_pi_apply x).comp measurable_snd)
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter hTfin
    · simp only [isUnit_iff_ne_zero]
      exact hc_meas_det hA (measurableSet_singleton 0).compl
  -- transfer through the representation
  have hac := hc_stage_ac hχ hM D₁ D₂ Db cc c₀ hτ1 hn hτ0 hT A B hs
  have hΛ : Measurable fun p : (candSet N (candPeriod M) c₀ → Bool × (ℝ × ℝ)) ×
      ((candSet N (candPeriod M) c₀ → CellCoord (cellSide M)) × (Site N → ℝ)) =>
      (specAvg_sel N (cellSide M) (candPeriod M) c₀ p.2 +
        specAvg_shift N (cellSide M) (candPeriod M) c₀ p.1,
        specAvg_strength N (candPeriod M) c₀ (markProb M) p.1) :=
    ((hc_sel_meas.comp measurable_snd).add (hc_shift_meas.comp measurable_fst)).prodMk
      ((hc_strength_meas _).comp measurable_fst)
  refine Filter.Eventually.filter_mono hac.ae_le ?_
  rw [ae_map_iff hΛ.aemeasurable hQm]
  refine (Measure.ae_prod_iff_ae_ae (hΛ hQm)).2 ?_
  filter_upwards [hd] with d hd
  -- the strengths of the branch and status data
  have hstr0 : ∀ x, 0 ≤ specAvg_strength N (candPeriod M) c₀ (markProb M) d x := fun x => by
    simp only [specAvg_strength]
    split_ifs with h1 h2
    · exact mul_nonneg hσ.le (hGr0 _ (hd _))
    · exact le_rfl
    · exact le_rfl
  have hstrg : ∀ c, 0 < specAvg_strength N (candPeriod M) c₀ (markProb M) d c →
      ∃ a : ℕ, a ≤ n ∧ specAvg_strength N (candPeriod M) c₀ (markProb M) d c =
        markProb M * (τ + (1 - τ) / n * ((n : ℝ) - a)) := fun c hc => by
    simp only [specAvg_strength] at hc ⊢
    split_ifs at hc ⊢ with h1 h2
    · rcases hd ⟨c, h1⟩ with h | ⟨a, ha, he⟩
      · rw [h, mul_zero] at hc
        exact absurd hc (lt_irrefl 0)
      · exact ⟨a, ha, by rw [he]⟩
    · exact absurd hc (lt_irrefl 0)
    · exact absurd hc (lt_irrefl 0)
  -- the argument is invertible for almost every Gaussian potential
  have hsel := hc_sel_map (L := N) (Lc := cellSide M) (P := candPeriod M) (c₀ := c₀) g
  have hgv : (Measure.pi fun _ : Site N => g) ≪ volume := by
    rw [volume_pi]
    exact hc_pi_ac fun _ => gaussianReal_absolutelyContinuous 0 hv
  have hac2 : ((((Measure.pi fun _ : candSet N (candPeriod M) c₀ =>
      Measure.pi fun _ : CellSlot (cellSide M) => g).prod
        (Measure.pi fun _ : Site N => g)).map (specAvg_sel N (cellSide M) (candPeriod M) c₀)).map
      fun v => v + specAvg_shift N (cellSide M) (candPeriod M) c₀ d) ≪ volume := by
    rw [hsel]
    exact hc_translate_ac hgv _
  have hU := scatArg_ae_isUnit ((hopping N).map Complex.re)
    (specAvg_strength N (candPeriod M) c₀ (markProb M) d + P) E hac2
  have hU' := ae_of_ae_map hc_sel_meas.aemeasurable
    (ae_of_ae_map (measurable_add_const _).aemeasurable hU)
  filter_upwards [hU'] with q hq
  exact ⟨hstr0, fun c hc => hstrg c hc, hq⟩

/-- The Haar drift hypothesis of `terminal_cost` for the energy `min(V, dataEnergy)` of the
probed matrix with real data of diameter at most one, probes off `B` (§46.1.1). -/
theorem terminal_haar_energy {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M : ℝ} (hM : 0 < M)
    (D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M)) (c₀ : Site N) {τ T : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) {n : ℕ} (hn : 1 ≤ n) (hT : 0 ≤ T) (A B : Finset (Site N))
    (hAB : Disjoint A B) {s : ℝ} (hs : 0 ≤ s) (E γ : ℝ) (hγ : 0 ≤ γ) (i j : Site N)
    (hi : i ∉ B) (hj : j ∉ B) (f : Site N → ℝ) (hf : ∀ u v, |f u - f v| ≤ 1) :
    ∀ᵐ w ∂stageLaw χ M D₁ D₂ Db cc N c₀ τ T n A B s,
      ∫ v, min ((N : ℝ) ^ 2) (dataEnergy (probedScat N E γ i j v) f)
          ∂closeSample pieceCauchy M τ n B w ≤
        min ((N : ℝ) ^ 2) (dataEnergy (probedScat N E γ i j w) f) := by
  set P := probeVec i j γ with hP
  have hP0 : ∀ x, 0 ≤ P x := fun x => by
    simp only [hP, probeVec]
    split_ifs <;> linarith
  have hPB : ∀ c ∈ B, P c = 0 := fun c hc => by
    have h1 : c ≠ i := fun h => hi (h ▸ hc)
    have h2 : c ≠ j := fun h => hj (h ▸ hc)
    simp [hP, probeVec, h1, h2]
  filter_upwards [hc_stage_good hχ hM D₁ D₂ Db cc c₀ hτ0 hτ1 hn hT A B hs E P]
    with w ⟨hw0, hgrid, hinv⟩
  have hpc : ∀ b, IsProbabilityMeasure (pieceCauchy b) := fun b => by
    unfold pieceCauchy; infer_instance
  have hkp : ∀ c, IsProbabilityMeasure (haar_ker M τ n B B.toList w c) := fun c => by
    unfold haar_ker
    split_ifs
    · exact hc_closeKernel_prob pieceCauchy _ _ _ _
    · infer_instance
  have hmap : Measurable (haar_map (markProb M) w) := by unfold haar_map; fun_prop
  have hcs : closeSample pieceCauchy M τ n B w =
      (Measure.pi (haar_ker M τ n B B.toList w)).map (haar_map (markProb M) w) := by
    unfold closeSample haar_map
    congr 2
    funext c
    simp [haar_ker, Finset.mem_toList]
  have hprob : IsProbabilityMeasure (closeSample pieceCauchy M τ n B w) := by
    rw [hcs]
    exact ⟨by rw [Measure.map_apply hmap MeasurableSet.univ]; simp⟩
  have hV : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have hDm := hc_energy_meas E P f
  have hmin : Measurable fun v : Sample N =>
      min ((N : ℝ) ^ 2) (dataEnergy (probedScat N E γ i j v) f) := measurable_const.min hDm
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun v => le_min hV (hc_dataEnergy_nonneg _ _)) hmin.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (le_min hV (hc_dataEnergy_nonneg _ _)) ?_
  rw [ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · calc _ ≤ ∫⁻ _, ENNReal.ofReal ((N : ℝ) ^ 2) ∂closeSample pieceCauchy M τ n B w :=
          lintegral_mono fun v => ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  · calc _ ≤ ∫⁻ v, haar_energy E P f v ∂closeSample pieceCauchy M τ n B w :=
          lintegral_mono fun v => ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ∫⁻ u, haar_energy E P f (haar_map (markProb M) w u)
          ∂Measure.pi (haar_ker M τ n B B.toList w) := by
          have hEm : Measurable (haar_energy E P f) := ENNReal.measurable_ofReal.comp hDm
          rw [hcs, lintegral_map hEm hmap]
      _ ≤ haar_energy E P f w := hc_sites hτ0 hτ1 hn B E hP0 hPB f B.toList (Finset.nodup_toList B)
          w hw0 hinv fun c _ _ hcpos => hgrid c hcpos
      _ = _ := rfl

end Anderson2D.Comparison
