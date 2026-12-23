module

public import Anderson2D.Growth.Schedule
public import Anderson2D.Growth.Noise
public import Mathlib.Probability.CondVar

/-!
# The entries on a surviving patch

(32.6) [growth:local].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Probe Anderson2D.TwoGauss
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace Anderson2D.Growth

/-! ### A stopped exponential inequality -/

section Tail

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- The conditional exponential moment of a small centred variable with conditional second moment
at most `v`. -/
private theorem local_mgf [IsProbabilityMeasure μ] (hm : m ≤ m0) {D : Ω → ℝ} {b v : ℝ}
    (hD : AEStronglyMeasurable D μ) (hDb : ∀ᵐ ω ∂μ, |D ω| ≤ 2 * b) (h0 : μ[D | m] =ᵐ[μ] 0)
    (hv0 : 0 ≤ v) (hv : ∀ᵐ ω ∂μ, μ[fun ω => D ω ^ 2 | m] ω ≤ v) {t : ℝ}
    (ht : |t| * (2 * b) < 1) :
    Integrable (fun ω => Real.exp (t * D ω)) μ ∧
      μ[fun ω => Real.exp (t * D ω) | m] ≤ᵐ[μ]
        fun _ => Real.exp (t ^ 2 * (2 * v) / (2 * (1 - 2 * |t| * b))) := by
  have hsm : ∀ᵐ ω ∂μ, |t * D ω| ≤ 1 := hDb.mono fun ω hω => by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hω (abs_nonneg t)).trans ht.le
  have hDi : Integrable D μ := Integrable.of_bound hD (2 * b) (by simpa using hDb)
  have hD2 : Integrable (fun ω => D ω ^ 2) μ :=
    Integrable.of_bound (hD.pow 2) ((2 * b) ^ 2) (hDb.mono fun ω hω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have hE : Integrable (fun ω => Real.exp (t * D ω)) μ :=
    Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable (hD.const_mul t))
      (Real.exp 1) (hsm.mono fun ω hω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans hω))
  refine ⟨hE, ?_⟩
  set W : Ω → ℝ := ((fun _ => (1 : ℝ)) + t • D) + t ^ 2 • (fun ω => D ω ^ 2) with hW
  have hWi1 : Integrable ((fun _ => (1 : ℝ)) + t • D) μ := (integrable_const 1).add (hDi.smul t)
  have hWi : Integrable W μ := hWi1.add (hD2.smul (t ^ 2))
  have hle : (fun ω => Real.exp (t * D ω)) ≤ᵐ[μ] W := hsm.mono fun ω hω => by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hω)).2
    simp only [hW, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have h1 := condExp_mono (m := m) hE hWi hle
  have h2 := condExp_add hWi1 (hD2.smul (t ^ 2)) m
  have h3 := condExp_add (integrable_const (1 : ℝ)) (hDi.smul t) m
  have h4 := condExp_smul (μ := μ) t D m
  have h5 := condExp_smul (μ := μ) (t ^ 2) (fun ω => D ω ^ 2) m
  filter_upwards [h1, h2, h3, h4, h5, h0, hv] with ω h1 h2 h3 h4 h5 h0 hv
  refine h1.trans ?_
  rw [h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h0,
    condExp_const hm]
  simp only [Pi.zero_apply, smul_eq_mul, mul_zero, add_zero]
  have hden : 0 < 1 - 2 * |t| * b := by linarith
  have hb0 : 0 ≤ |t| * b := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ω', hω'⟩ := hDb.exists
    have : 0 ≤ 2 * b := (abs_nonneg _).trans hω'
    nlinarith [abs_nonneg t]
  have hk : t ^ 2 * v ≤ t ^ 2 * (2 * v) / (2 * (1 - 2 * |t| * b)) := by
    rw [le_div_iff₀ (by linarith)]
    have h6 : 0 ≤ t ^ 2 * v := mul_nonneg (sq_nonneg _) hv0
    nlinarith
  have h7 : 1 + t ^ 2 * μ[fun ω => D ω ^ 2 | m] ω ≤ 1 + t ^ 2 * v := by
    have := mul_le_mul_of_nonneg_left hv (sq_nonneg t)
    linarith
  calc 1 + t ^ 2 * μ[fun ω => D ω ^ 2 | m] ω ≤ t ^ 2 * v + 1 := by linarith
    _ ≤ Real.exp (t ^ 2 * v) := Real.add_one_le_exp _
    _ ≤ _ := Real.exp_le_exp.2 hk

/-- A maximal inequality for an adapted sequence with small increments while the past events `A_i`
hold, with conditional means at most `a_i` and conditional second moments at most `v_i`. -/
private theorem local_tail [IsProbabilityMeasure μ] (𝓕 : Filtration ℕ m0) (X : ℕ → Ω → ℝ)
    (A : ℕ → Set Ω) (a v : ℕ → ℝ) (b : ℝ) (K : ℕ) (hX : Adapted 𝓕 X)
    (hA : ∀ j, MeasurableSet[𝓕 j] (A j)) (hb : 0 ≤ b) (hv0 : ∀ j, 0 ≤ v j)
    (hbd : ∀ j, ∀ ω ∈ A j, |X (j + 1) ω - X j ω| ≤ b)
    (hmean : ∀ j, ∀ᵐ ω ∂μ, ω ∈ A j →
      |μ[(A j).indicator (fun ω => X (j + 1) ω - X j ω) | 𝓕 j] ω| ≤ a j)
    (hvar : ∀ j, ∀ᵐ ω ∂μ, ω ∈ A j →
      μ[(A j).indicator (fun ω => (X (j + 1) ω - X j ω) ^ 2) | 𝓕 j] ω ≤ v j)
    {x : ℝ} (hx : 0 ≤ x) :
    μ.real {ω | ∃ j ≤ K, (∀ i < j, ω ∈ A i) ∧
        (∑ i ∈ Finset.range j, a i) + x ≤ |X j ω - X 0 ω|} ≤
      2 * Real.exp (-x ^ 2 / (2 * ((∑ j ∈ Finset.range K, 2 * v j) + 2 * b * x))) := by
  set W : ℕ → Ω → ℝ := fun j => (A j).indicator (fun ω => X (j + 1) ω - X j ω) with hWdef
  have hWm : ∀ j, Measurable[𝓕 (j + 1)] (W j) := fun j => by
    have h1 : Measurable[𝓕 (j + 1)] (X j) := (hX j).mono (𝓕.mono (Nat.le_succ j)) le_rfl
    have h2 : MeasurableSet[𝓕 (j + 1)] (A j) := 𝓕.mono (Nat.le_succ j) _ (hA j)
    exact Measurable.indicator (m := 𝓕 (j + 1)) ((hX (j + 1)).sub h1) h2
  have hWm0 : ∀ j, Measurable (W j) := fun j => (hWm j).mono (𝓕.le _) le_rfl
  have hWb : ∀ j ω, |W j ω| ≤ b := fun j ω => by
    by_cases hω : ω ∈ A j
    · rw [hWdef]
      simp only [Set.indicator_of_mem hω]
      exact hbd j ω hω
    · rw [hWdef]
      simp only [Set.indicator_of_notMem hω, abs_zero]
      exact hb
  have hWi : ∀ j, Integrable (W j) μ := fun j =>
    Integrable.of_bound (hWm0 j).aestronglyMeasurable b (ae_of_all _ fun ω => hWb j ω)
  have hW2 : ∀ j, MemLp (W j) 2 μ := fun j =>
    MemLp.of_bound (hWm0 j).aestronglyMeasurable b (ae_of_all _ fun ω => hWb j ω)
  set e : ℕ → Ω → ℝ := fun j => μ[W j | 𝓕 j] with hedef
  have heb : ∀ j, ∀ᵐ ω ∂μ, |e j ω| ≤ b := fun j =>
    ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ (hWb j))
  have hem : ∀ j, StronglyMeasurable[𝓕 j] (e j) := fun j => stronglyMeasurable_condExp
  set Y : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range j, (W i ω - e i ω) with hYdef
  have hYs : ∀ j ω, Y (j + 1) ω - Y j ω = W j ω - e j ω := fun j ω => by
    simp only [hYdef, Finset.sum_range_succ]
    ring
  have hY : Adapted 𝓕 Y := fun j => by
    refine Finset.measurable_sum (m := 𝓕 j) _ fun i hi => ?_
    have hij : i + 1 ≤ j := Finset.mem_range.1 hi
    exact ((hWm i).mono (𝓕.mono hij) le_rfl).sub
      ((hem i).measurable.mono (𝓕.mono (by omega)) le_rfl)
  have hcv : ∀ j, ∀ᵐ ω ∂μ, μ[fun ω => (W j ω - e j ω) ^ 2 | 𝓕 j] ω ≤ v j := fun j => by
    have h1 := condVar_ae_le_condExp_sq (𝓕.le j) (hW2 j)
    have e2 : W j ^ 2 = (A j).indicator (fun ω => (X (j + 1) ω - X j ω) ^ 2) := by
      funext ω
      by_cases hω : ω ∈ A j
      · simp [hWdef, Set.indicator_of_mem hω]
      · simp [hWdef, Set.indicator_of_notMem hω]
    have hi2 : Integrable (W j ^ 2) μ := (hW2 j).integrable_sq
    have h2 := condExp_indicator (m := 𝓕 j) hi2 (hA j)
    have e3 : (A j).indicator (W j ^ 2) = W j ^ 2 := by
      rw [e2, Set.indicator_indicator, Set.inter_self]
    rw [e3] at h2
    filter_upwards [h1, h2, hvar j] with ω h1 h2 h3
    refine h1.trans ?_
    by_cases hω : ω ∈ A j
    · have := h3 hω
      rwa [← e2] at this
    · rw [h2, Set.indicator_of_notMem hω]
      exact hv0 j
  have hc0 : ∀ j, μ[fun ω => W j ω - e j ω | 𝓕 j] =ᵐ[μ] 0 := fun j => by
    have h1 := condExp_sub (hWi j) (integrable_condExp (m := 𝓕 j) (f := W j) (μ := μ)) (𝓕 j)
    have h2 : μ[e j | 𝓕 j] = e j :=
      condExp_of_stronglyMeasurable (𝓕.le j) (hem j) integrable_condExp
    refine h1.trans (ae_of_all _ fun ω => ?_)
    rw [Pi.sub_apply, h2]
    simp [hedef]
  have hmg : ∀ j, ∀ t : ℝ, |t| * (2 * b) < 1 → _ := fun j t ht =>
    local_mgf (μ := μ) (𝓕.le j) (D := fun ω => W j ω - e j ω) (b := b) (v := v j)
      ((hWm0 j).aestronglyMeasurable.sub ((hem j).mono (𝓕.le j)).aestronglyMeasurable)
      ((heb j).mono fun ω hω => by
        have h1 := hWb j ω
        have h2 := abs_sub (W j ω) (e j ω)
        linarith) (hc0 j) (hv0 j) (hcv j) ht
  have hF := freedman_maximal (P := μ) 𝓕 Y (fun j => 2 * v j) b K hY (fun ω => by simp [hYdef]) hb
    (fun j => by have := hv0 j; positivity)
    (fun j _ t ht => by
      simp only [hYs]
      exact (hmg j t ht).1)
    (fun j _ t ht => by
      simp only [hYs]
      exact (hmg j t ht).2) x hx
  refine le_trans ?_ hF
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hall : ∀ᵐ ω ∂μ, ∀ j, ω ∈ A j → |e j ω| ≤ a j := ae_all_iff.2 hmean
  filter_upwards [hall] with ω hω
  rintro ⟨j, hj, hAj, hle⟩
  refine ⟨j, hj, ?_⟩
  have h1 : Y j ω = X j ω - X 0 ω - ∑ i ∈ Finset.range j, e i ω := by
    simp only [hYdef, Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_range_sub (fun i => X i ω)]
    exact Finset.sum_congr rfl fun i hi => by
      simp [hWdef, Set.indicator_of_mem (hAj i (Finset.mem_range.1 hi))]
  have h2 : |∑ i ∈ Finset.range j, e i ω| ≤ ∑ i ∈ Finset.range j, a i :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi => hω i (hAj i (Finset.mem_range.1 hi)))
  rw [h1]
  have h3 := abs_sub_abs_le_abs_sub (X j ω - X 0 ω) (∑ i ∈ Finset.range j, e i ω)
  linarith

/-- Conditional mean and second moment of a real part `L f` on a past event `A`, from the
conditional mean and variance of the complex variable `f` there. -/
private theorem local_second [IsProbabilityMeasure μ] (hm : m ≤ m0) {f : Ω → ℂ} {A : Set Ω}
    (hf : Measurable f) (hA : MeasurableSet[m] A) (hfb : ∀ ω ∈ A, ‖f ω‖ ≤ 1) (L : ℂ →L[ℝ] ℝ)
    (hL : ‖L‖ ≤ 1) {a w : Ω → ℝ}
    (h : ∀ᵐ ω ∂μ, ω ∈ A → ‖μ[A.indicator f | m] ω‖ ≤ a ω ∧
      μ[A.indicator (fun ω => ‖f ω - μ[A.indicator f | m] ω‖ ^ 2) | m] ω ≤ w ω) :
    ∀ᵐ ω ∂μ, ω ∈ A → |μ[A.indicator (fun ω => L (f ω)) | m] ω| ≤ a ω ∧
      μ[A.indicator (fun ω => L (f ω) ^ 2) | m] ω ≤ 2 * w ω + 2 * a ω ^ 2 := by
  have hA0 : MeasurableSet A := hm _ hA
  have hfb' : ∀ ω, ‖A.indicator f ω‖ ≤ 1 := fun ω => by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      exact hfb ω hω
    · rw [Set.indicator_of_notMem hω, norm_zero]
      exact zero_le_one
  have hfi : Integrable (A.indicator f) μ :=
    Integrable.of_bound (hf.indicator hA0).aestronglyMeasurable 1 (ae_of_all _ hfb')
  set c := μ[A.indicator f | m] with hc
  have hcm : StronglyMeasurable[m] c := stronglyMeasurable_condExp
  have hcm0 : StronglyMeasurable c := hcm.mono hm
  have hLn : ∀ (L' : ℂ →L[ℝ] ℝ), ‖L'‖ ≤ 1 → ∀ w : ℂ, |L' w| ≤ ‖w‖ := fun L' hL' w => by
    rw [← Real.norm_eq_abs]
    exact (L'.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) hL')
  have hmL : ∀ L' : ℂ →L[ℝ] ℝ,
      ∀ᵐ ω ∂μ, L' (c ω) = μ[A.indicator (fun ω => L' (f ω)) | m] ω := fun L' => by
    have h := L'.comp_condExp_comm (m := m) hfi
    have e : ⇑L' ∘ A.indicator f = A.indicator (fun ω => L' (f ω)) := by
      funext ω
      by_cases hω : ω ∈ A
      · simp [Set.indicator_of_mem hω]
      · simp [Set.indicator_of_notMem hω]
    rw [e] at h
    exact h
  have hLb : ∀ L' : ℂ →L[ℝ] ℝ, ‖L'‖ ≤ 1 → ∀ᵐ ω ∂μ, |L' (c ω)| ≤ 1 := fun L' hL' => by
    have h1 : ∀ᵐ ω ∂μ, |A.indicator (fun ω => L' (f ω)) ω| ≤ 1 := ae_of_all _ fun ω => by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        exact (hLn L' hL' _).trans (hfb ω hω)
      · rw [Set.indicator_of_notMem hω, abs_zero]
        exact zero_le_one
    filter_upwards [hmL L', ae_bdd_abs_condExp_of_ae_bdd_abs (m := m) h1] with ω h2 h3
    rw [h2]
    exact h3
  have hreN : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa using Complex.abs_re_le_norm z
  have himN : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa using Complex.abs_im_le_norm z
  have hcb : ∀ᵐ ω ∂μ, ‖c ω‖ ≤ 2 := by
    filter_upwards [hLb Complex.reCLM hreN, hLb Complex.imCLM himN] with ω h1 h2
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1' : |(c ω).re| ≤ 1 := h1
    have h2' : |(c ω).im| ≤ 1 := h2
    linarith
  set U : Ω → ℝ := A.indicator (fun ω => ‖f ω - c ω‖ ^ 2) with hU
  have hUm : Measurable U := ((hf.sub hcm0.measurable).norm.pow_const 2).indicator hA0
  have hUi : Integrable U μ := by
    refine Integrable.of_bound hUm.aestronglyMeasurable 9 (hcb.mono fun ω hω => ?_)
    by_cases h' : ω ∈ A
    · rw [hU, Set.indicator_of_mem h', Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : ‖f ω - c ω‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith [hfb ω h'])
      nlinarith [norm_nonneg (f ω - c ω)]
    · rw [hU, Set.indicator_of_notMem h', norm_zero]
      norm_num
  have hC2m : StronglyMeasurable[m] fun ω => ‖c ω‖ ^ 2 := hcm.norm.pow 2
  have hC2i : Integrable (fun ω => ‖c ω‖ ^ 2) μ :=
    Integrable.of_bound (hC2m.mono hm).aestronglyMeasurable 4 (hcb.mono fun ω hω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (c ω)])
  set S : Ω → ℝ := A.indicator (fun ω => L (f ω) ^ 2) with hS
  have hSi : Integrable S μ := by
    refine Integrable.of_bound
      (((L.measurable.comp hf).pow_const 2).indicator hA0).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    by_cases h' : ω ∈ A
    · rw [hS, Set.indicator_of_mem h', Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have h1 := (hLn L hL (f ω)).trans (hfb ω h')
      nlinarith [abs_nonneg (L (f ω))]
    · rw [hS, Set.indicator_of_notMem h', norm_zero]
      norm_num
  have hle : S ≤ᵐ[μ] (2 : ℝ) • U + (2 : ℝ) • fun ω => ‖c ω‖ ^ 2 := ae_of_all _ fun ω => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h' : ω ∈ A
    · rw [hS, hU, Set.indicator_of_mem h', Set.indicator_of_mem h', ← sq_abs]
      have h1 := hLn L hL (f ω)
      have h2 : ‖f ω‖ ≤ ‖f ω - c ω‖ + ‖c ω‖ := by
        have := norm_add_le (f ω - c ω) (c ω)
        rwa [sub_add_cancel] at this
      have h3 := pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2
      nlinarith [sq_nonneg (‖f ω - c ω‖ - ‖c ω‖)]
    · rw [hS, hU, Set.indicator_of_notMem h', Set.indicator_of_notMem h']
      positivity
  have h1 := condExp_mono (m := m) hSi ((hUi.smul (2 : ℝ)).add (hC2i.smul (2 : ℝ))) hle
  have h2 := condExp_add (hUi.smul (2 : ℝ)) (hC2i.smul (2 : ℝ)) m
  have h3 := condExp_smul (μ := μ) (2 : ℝ) U m
  have h4 := condExp_smul (μ := μ) (2 : ℝ) (fun ω => ‖c ω‖ ^ 2) m
  have h5 : μ[fun ω => ‖c ω‖ ^ 2 | m] = fun ω => ‖c ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable hm hC2m hC2i
  filter_upwards [h, hmL L, h1, h2, h3, h4] with ω h hmL h1 h2 h3 h4 hω
  obtain ⟨g1, g2⟩ := h hω
  refine ⟨?_, ?_⟩
  · rw [← hmL]
    exact (hLn L hL _).trans g1
  · refine h1.trans ?_
    rw [h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5]
    simp only [smul_eq_mul]
    have := pow_le_pow_left₀ (norm_nonneg _) g1 2
    linarith

/-- `ρ - 2ρ² ≤ log (1 + ρ) ≤ ρ` and `|log (1 + ρ)| ≤ 2|ρ|` for `|ρ| ≤ 1/2`. -/
private theorem local_log_near {u v : ℝ} (hu : 0 < u) (h : |v - u| ≤ 1 / 2 * u) :
    0 < v ∧ Real.log v - Real.log u ≤ u⁻¹ * (v - u) ∧
      u⁻¹ * (v - u) - 2 * (u⁻¹ ^ 2 * (v - u) ^ 2) ≤ Real.log v - Real.log u ∧
      |Real.log v - Real.log u| ≤ 2 * (u⁻¹ * |v - u|) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hv : 0 < v := by linarith
  have hui : 0 < u⁻¹ := inv_pos.2 hu
  set ρ := u⁻¹ * (v - u) with hρ
  have hvu : v / u = 1 + ρ := by rw [hρ]; field_simp; ring
  have hρb : |ρ| ≤ 1 / 2 := by
    rw [hρ, abs_mul, abs_of_pos hui]
    calc u⁻¹ * |v - u| ≤ u⁻¹ * (1 / 2 * u) := mul_le_mul_of_nonneg_left h hui.le
      _ = 1 / 2 := by field_simp
  obtain ⟨hρ1, hρ2⟩ := abs_le.1 hρb
  have hpos : 0 < 1 + ρ := by linarith
  have e : Real.log v - Real.log u = Real.log (1 + ρ) := by
    rw [← hvu, Real.log_div hv.ne' hu.ne']
  have hup : Real.log (1 + ρ) ≤ ρ := by linarith [Real.log_le_sub_one_of_pos hpos]
  have hlo : ρ - 2 * ρ ^ 2 ≤ Real.log (1 + ρ) := by
    have h3 := Real.one_sub_inv_le_log_of_pos hpos
    refine le_trans ?_ h3
    have h4 : 1 - (1 + ρ)⁻¹ = ρ / (1 + ρ) := by field_simp; ring
    rw [h4, le_div_iff₀ hpos]
    nlinarith [sq_nonneg ρ]
  have e2 : u⁻¹ ^ 2 * (v - u) ^ 2 = ρ ^ 2 := by rw [hρ]; ring
  have e3 : u⁻¹ * |v - u| = |ρ| := by rw [hρ, abs_mul, abs_of_pos hui]
  rw [e, e2, e3]
  refine ⟨hv, hup, hlo, abs_le.2 ⟨?_, ?_⟩⟩
  · have h5 : ρ ^ 2 ≤ 1 / 2 * |ρ| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ρ]
    linarith [neg_abs_le ρ]
  · linarith [le_abs_self ρ, abs_nonneg ρ]

/-- Conditional mean and second moment of an increment of `log u` on a past event `A` where `u > 0`
and the relative increment is small. -/
private theorem local_logStep [IsProbabilityMeasure μ] (hm : m ≤ m0) {u v : Ω → ℝ} {A : Set Ω}
    (hu : Measurable[m] u) (hv : Measurable v) (hA : MeasurableSet[m] A)
    (hu0 : ∀ ω ∈ A, 0 < u ω) (hb : ∀ ω ∈ A, |v ω - u ω| ≤ 1 / 2 * u ω)
    (hb1 : ∀ ω ∈ A, |v ω - u ω| ≤ 1) {κ κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂)
    (h : ∀ᵐ ω ∂μ, ω ∈ A → |μ[A.indicator (fun ω => v ω - u ω) | m] ω| ≤ κ * u ω ∧
      μ[A.indicator (fun ω => (v ω - u ω) ^ 2) | m] ω ≤ κ₂ * u ω ^ 2) :
    ∀ᵐ ω ∂μ, ω ∈ A →
      |μ[A.indicator (fun ω => Real.log (v ω) - Real.log (u ω)) | m] ω| ≤ κ + 2 * κ₂ ∧
      μ[A.indicator (fun ω => (Real.log (v ω) - Real.log (u ω)) ^ 2) | m] ω ≤ 4 * κ₂ := by
  have hA0 : MeasurableSet A := hm _ hA
  have hu' : Measurable u := hu.mono hm le_rfl
  have hint : ∀ f : Ω → ℝ, Measurable f → (∀ ω ∈ A, |f ω| ≤ 1) → Integrable (A.indicator f) μ :=
    fun f hf hfb => Integrable.of_bound (hf.indicator hA0).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]
          exact hfb ω hω
        · rw [Set.indicator_of_notMem hω, norm_zero]
          exact zero_le_one)
  have hρ : ∀ ω ∈ A, (u ω)⁻¹ * |v ω - u ω| ≤ 1 / 2 := fun ω hω => by
    have h0 := hu0 ω hω
    calc (u ω)⁻¹ * |v ω - u ω| ≤ (u ω)⁻¹ * (1 / 2 * u ω) :=
          mul_le_mul_of_nonneg_left (hb ω hω) (inv_pos.2 h0).le
      _ = 1 / 2 := by field_simp
  set c : Ω → ℝ := fun ω => (u ω)⁻¹ with hc
  have hcm : StronglyMeasurable[m] c := (Measurable.inv (m := m) hu).stronglyMeasurable
  set R : Ω → ℝ := A.indicator (fun ω => c ω * (v ω - u ω)) with hR
  set Q : Ω → ℝ := A.indicator (fun ω => c ω ^ 2 * (v ω - u ω) ^ 2) with hQ
  set X : Ω → ℝ := A.indicator (fun ω => Real.log (v ω) - Real.log (u ω)) with hX
  set X2 : Ω → ℝ := A.indicator (fun ω => (Real.log (v ω) - Real.log (u ω)) ^ 2) with hX2
  have hlogm : Measurable fun ω => Real.log (v ω) - Real.log (u ω) :=
    (Real.measurable_log.comp hv).sub (Real.measurable_log.comp hu')
  have hcm' : Measurable c := hu'.inv
  have habsρ : ∀ ω ∈ A, |c ω * (v ω - u ω)| ≤ 1 / 2 := fun ω hω => by
    rw [abs_mul, abs_of_pos (inv_pos.2 (hu0 ω hω))]
    exact hρ ω hω
  have hRi : Integrable R μ := hint _ (hcm'.mul (hv.sub hu')) fun ω hω =>
    (habsρ ω hω).trans (by norm_num)
  have hQi : Integrable Q μ :=
    hint _ ((hcm'.pow_const 2).mul ((hv.sub hu').pow_const 2)) fun ω hω => by
      have h1 := habsρ ω hω
      rw [← mul_pow, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (h1.trans (by norm_num))
  have hlogb : ∀ ω ∈ A, |Real.log (v ω) - Real.log (u ω)| ≤ 1 := fun ω hω => by
    have h1 := (local_log_near (hu0 ω hω) (hb ω hω)).2.2.2
    linarith [hρ ω hω]
  have hXi : Integrable X μ := hint _ hlogm hlogb
  have hX2i : Integrable X2 μ := hint _ (hlogm.pow_const 2) fun ω hω => by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hlogb ω hω)
  have hpull : ∀ k : ℕ, ∀ᵐ ω ∂μ,
      μ[A.indicator (fun ω => c ω ^ k * (v ω - u ω) ^ k) | m] ω =
        c ω ^ k * μ[A.indicator (fun ω => (v ω - u ω) ^ k) | m] ω := by
    intro k
    have hi1 : Integrable (A.indicator (fun ω => (v ω - u ω) ^ k)) μ :=
      hint _ ((hv.sub hu').pow_const k) fun ω hω => by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hb1 ω hω)
    have hi2 : Integrable (A.indicator (fun ω => c ω ^ k * (v ω - u ω) ^ k)) μ :=
      hint _ ((hcm'.pow_const k).mul ((hv.sub hu').pow_const k)) fun ω hω => by
        rw [← mul_pow, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) ((habsρ ω hω).trans (by norm_num))
    have e : A.indicator (fun ω => c ω ^ k * (v ω - u ω) ^ k) =
        (fun ω => c ω ^ k) * A.indicator (fun ω => (v ω - u ω) ^ k) := by
      funext ω
      by_cases hω : ω ∈ A
      · simp [Set.indicator_of_mem hω]
      · simp [Set.indicator_of_notMem hω]
    rw [e] at hi2 ⊢
    exact condExp_mul_of_stronglyMeasurable_left (hcm.pow k) hi2 hi1
  have hub : X ≤ᵐ[μ] R := ae_of_all _ fun ω => by
    by_cases hω : ω ∈ A
    · rw [hX, hR, Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      exact (local_log_near (hu0 ω hω) (hb ω hω)).2.1
    · rw [hX, hR, Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  have hlb : R - (2 : ℝ) • Q ≤ᵐ[μ] X := ae_of_all _ fun ω => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hω : ω ∈ A
    · rw [hX, hR, hQ, Set.indicator_of_mem hω, Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      exact (local_log_near (hu0 ω hω) (hb ω hω)).2.2.1
    · rw [hX, hR, hQ, Set.indicator_of_notMem hω, Set.indicator_of_notMem hω,
        Set.indicator_of_notMem hω]
      norm_num
  have hsq : X2 ≤ᵐ[μ] (4 : ℝ) • Q := ae_of_all _ fun ω => by
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hω : ω ∈ A
    · rw [hX2, hQ, Set.indicator_of_mem hω, Set.indicator_of_mem hω, ← sq_abs]
      have h1 := (local_log_near (hu0 ω hω) (hb ω hω)).2.2.2
      refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq ?_
      rw [mul_pow, mul_pow, sq_abs, hc]
      ring
    · rw [hX2, hQ, Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
  have k1 := condExp_mono (m := m) hXi hRi hub
  have k2 := condExp_mono (m := m) (hRi.sub (hQi.smul (2 : ℝ))) hXi hlb
  have k3 := condExp_mono (m := m) hX2i (hQi.smul (4 : ℝ)) hsq
  have k4 := condExp_sub hRi (hQi.smul (2 : ℝ)) m
  have k5 := condExp_smul (μ := μ) (2 : ℝ) Q m
  have k6 := condExp_smul (μ := μ) (4 : ℝ) Q m
  have p1 := hpull 1
  have p2 := hpull 2
  simp only [pow_one] at p1
  filter_upwards [h, k1, k2, k3, k4, k5, k6, p1, p2] with ω h k1 k2 k3 k4 k5 k6 p1 p2 hω
  obtain ⟨g1, g2⟩ := h hω
  have h0 := hu0 ω hω
  have hc0 : 0 < c ω := inv_pos.2 h0
  have hcu : c ω * u ω = 1 := inv_mul_cancel₀ h0.ne'
  have eR : |μ[R | m] ω| ≤ κ := by
    rw [p1, abs_mul, abs_of_pos hc0]
    calc _ ≤ c ω * (κ * u ω) := mul_le_mul_of_nonneg_left g1 hc0.le
      _ = κ * (c ω * u ω) := by ring
      _ = κ := by rw [hcu, mul_one]
  have eQ : μ[Q | m] ω ≤ κ₂ := by
    rw [p2]
    calc _ ≤ c ω ^ 2 * (κ₂ * u ω ^ 2) := mul_le_mul_of_nonneg_left g2 (sq_nonneg _)
      _ = κ₂ * (c ω * u ω) ^ 2 := by ring
      _ = κ₂ := by rw [hcu]; ring
  rw [k4, Pi.sub_apply, k5, Pi.smul_apply, smul_eq_mul] at k2
  rw [k6, Pi.smul_apply, smul_eq_mul] at k3
  obtain ⟨r1, r2⟩ := abs_le.1 eR
  refine ⟨abs_le.2 ⟨by linarith, ?_⟩, by linarith⟩
  linarith

end Tail

/-! ### One step of the entries -/

section State

variable {l : ℕ} [NeZero l]

/-- `(e_x)ᵀ G e_z = G_xz`. -/
private theorem local_single (G : Matrix (Site l) (Site l) ℂ) (x z : Site l) :
    (Pi.single x 1 : Site l → ℂ) ⬝ᵥ (G *ᵥ Pi.single z 1) = G x z := by
  rw [single_one_dotProduct, mulVec_single_one, col_apply]

/-- `F(e_x) ≤ J₀ y_x²`. -/
private theorem local_Fq_le (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hs : d.Gᵀ = d.G) (x : Site l) : Fq d (Pi.single x 1) ≤ d.J 0 * d.y x ^ 2 := by
  have h1 : Fq d (Pi.single x 1) = ∑ b, d.m * d.β * (‖d.G x b‖ ^ 2) ^ 2 := by
    simp only [Fq, fourthC, Rmat, ← mulVec_mulVec, mulVec_diagonal, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), RespData.mass, RespData.h]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hya := hy a
    have h4 : Real.sqrt (d.β * d.y a) ^ 4 = (d.β * d.y a) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    have e : (d.G *ᵥ Pi.single x 1) a = d.G x a := by
      rw [mulVec_single_one, col_apply]
      conv_lhs => rw [← hs]
      rfl
    rw [mul_pow, h4, e]
    field_simp
  have hx := hy x
  have h2 : ∀ b, d.m * d.β * (‖d.G x b‖ ^ 2) ^ 2 =
      d.mass b * d.rho x b ^ (2 * 0) * d.D x b ^ 2 * d.y x ^ 2 := fun b => by
    have hb := hy b
    have e : ‖d.C x b‖ ^ 2 = d.β ^ 2 * d.y x * d.y b * ‖d.G x b‖ ^ 2 := by
      simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hβ, mul_pow, Real.sq_sqrt hx.le,
        Real.sq_sqrt hb.le]
      ring
    rw [RespData.D, e, RespData.mass, RespData.mass, RespData.h]
    simp only [mul_zero, pow_zero, mul_one]
    field_simp
  rw [h1, Finset.sum_congr rfl fun b _ => h2 b, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
    (Set.finite_range _).bddAbove x

/-- At a guarded state: `ν` is the diagonal of `G`, `y > 0`, `R(e_x) = y_x` and
`F(e_x) ≤ J y_x²`. -/
private theorem local_state {n : ℕ} {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ q J Ac KV KI V : ℝ} {k : ℕ} (hγ : 0 < γ) (g : GridNodes n) (i : ℕ) {Z : Site l → ℝ}
    (hg : Z ∈ respGuardSet' H0 E γ q J Ac KV KI V k g i) (x : Site l) :
    let d := stateData' H0 E γ (Z, gridTime g i)
    d.ν x = d.G x x ∧ 0 < d.y x ∧ d.y x = (d.G x x).im ∧ 1 / d.y x ≤ V ∧
      Rq d (Pi.single x 1) = d.y x ∧ 0 ≤ Fq d (Pi.single x 1) ∧
      Fq d (Pi.single x 1) ≤ J * d.y x ^ 2 := by
  intro d
  obtain ⟨hdom, hG, hcap⟩ := hg
  obtain ⟨hm, hβ, hν, hGe, -⟩ := dynGenR_state H0 E γ Z (gridTime g i) hH hγ hdom
  obtain ⟨hHh, hHr⟩ := dynGenR_ham H0 hH Z
  have hsym : d.Gᵀ = d.G := dynGenR_G_symm hHh hHr d hν hGe
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hdiag : d.ν x = d.G x x := by
    change (stateData' H0 E γ (Z, gridTime g i)).ν x = (stateData' H0 E γ (Z, gridTime g i)).G x x
    rw [hGe]
    exact hν.2.1 x
  have hyx : d.y x = (d.G x x).im := by rw [← hdiag]; rfl
  refine ⟨hdiag, hy x, hyx, ?_, ?_, ?_, ?_⟩
  · have h1 := hcap x
    linarith [norm_nonneg (d.ν x)]
  · rw [dynGenR_ward_state hH hγ hdom, dynGenR_srcR_eq]
    have hstar : star (Pi.single x 1 : Site l → ℂ) = Pi.single x 1 :=
      dynGenR_star_real fun a => by
        by_cases h : a = x
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
    rw [hstar, local_single, hyx]
    change γ * (1 / γ * _) = _
    rw [← mul_assoc, mul_one_div_cancel hγ.ne', one_mul]
  · refine Finset.sum_nonneg fun a _ => div_nonneg (pow_nonneg (norm_nonneg _) _) ?_
    exact mul_nonneg (div_pos hβ hm).le (sq_nonneg _)
  · exact (local_Fq_le d hm hβ hy hsym x).trans
      (mul_le_mul_of_nonneg_right hG.2.1 (sq_nonneg _))

/-- The mean value bound on a product ball. -/
private theorem local_lip (F : (Site l → ℝ) × ℝ → ℂ) (Z : Site l → ℝ) (s ρ K : ℝ)
    (hF : ∀ (Z' : Site l → ℝ) (s' : ℝ), ‖Z' - Z‖ ≤ ρ → |s' - s| ≤ ρ →
      ContDiffAt ℝ 3 F (Z', s') ∧ ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i F (Z', s')‖ ≤ K)
    (Z' : Site l → ℝ) (s' : ℝ) (h1 : ‖Z' - Z‖ ≤ ρ) (h2 : |s' - s| ≤ ρ) :
    ‖F (Z', s') - F (Z, s)‖ ≤ K * max ‖Z' - Z‖ |s' - s| := by
  have hr : 0 ≤ ρ := (norm_nonneg _).trans h1
  have hmem : ∀ p ∈ Metric.closedBall (Z, s) ρ, ‖p.1 - Z‖ ≤ ρ ∧ |p.2 - s| ≤ ρ := fun p hp => by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def] at hp
    exact ⟨le_of_max_le_left hp, by simpa [Real.norm_eq_abs] using le_of_max_le_right hp⟩
  have hin : ∀ (Z'' : Site l → ℝ) (s'' : ℝ), ‖Z'' - Z‖ ≤ ρ → |s'' - s| ≤ ρ →
      (Z'', s'') ∈ Metric.closedBall (Z, s) ρ := fun Z'' s'' h1 h2 => by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs]
    exact max_le h1 h2
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
    (s := Metric.closedBall (Z, s) ρ)
    (fun p hp => ((hF p.1 p.2 (hmem p hp).1 (hmem p hp).2).1).differentiableAt (by simp))
    (fun p hp => by
      rw [← norm_iteratedFDeriv_one]
      exact (hF p.1 p.2 (hmem p hp).1 (hmem p hp).2).2 1 (by simp))
    (convex_closedBall _ _) (hin Z s (by simp [hr]) (by simp [hr])) (hin Z' s' h1 h2)
  rw [Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs] at h
  exact h

end State

/-- Sizes of one step: the move and the time step are below `η = N_g^{-(A_F+17)}`, which lies in
the ball of the derivative bounds and beats every fixed power of the volume. -/
private theorem local_sizes {Ng AF V Δ v x c a₀ a₂ C C' γ : ℝ} (hNg : 1 ≤ Ng) (hV : 1 ≤ V)
    (hVN : V ≤ Ng) (hc : 0 < c) (hcN : 1 / c ≤ Ng) (hCN : 64 * max C 1 ≤ Ng)
    (hAF0 : max a₀ 0 ≤ AF) (hAF2 : max a₂ 0 ≤ AF) (hAFC : max C' 0 ≤ AF)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγV : 1 / γ ≤ V) (hΔ0 : 0 ≤ Δ)
    (hΔM : Δ ≤ Ng ^ (-(2 * AF + 36))) (hv0 : 0 ≤ v) (hvΔ : v ≤ γ * Δ) (hx : 1 ≤ x)
    (hxN : x ^ 2 ≤ Ng) :
    ∃ η : ℝ, 0 ≤ η ∧ Δ ≤ η ∧ √v * x ≤ η ∧ η ≤ c * V ^ (-a₀) ∧ C * V ^ a₂ * η ≤ γ / 64 ∧
      C * V ^ a₂ * η * V ≤ γ / 64 ∧ v ^ (3 / 2 : ℝ) * V ^ C' ≤ γ * Δ := by
  have hN0 : 0 < Ng := by linarith
  have hV0 : 0 < V := by linarith
  have hAFn : 0 ≤ AF := (le_max_right _ _).trans hAF0
  have hvΔ' : v ≤ Δ := hvΔ.trans (mul_le_of_le_one_left hΔ0 hγ1)
  have hη0 : 0 < Ng ^ (-(AF + 17)) := Real.rpow_pos_of_pos hN0 _
  have hpow : ∀ a : ℝ, max a 0 ≤ AF → V ^ a ≤ Ng ^ AF := fun a ha =>
    (Real.rpow_le_rpow_of_exponent_le hV (le_max_left a 0)).trans
      ((Real.rpow_le_rpow hV0.le hVN (le_max_right _ _)).trans
        (Real.rpow_le_rpow_of_exponent_le hNg ha))
  have hsv : √v * x ≤ Ng ^ (-(AF + 17)) := by
    have hsq : (√v * x) ^ 2 ≤ (Ng ^ (-(AF + 17))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hv0]
      calc v * x ^ 2 ≤ Δ * Ng := mul_le_mul hvΔ' hxN (sq_nonneg _) hΔ0
        _ ≤ Ng ^ (-(2 * AF + 36)) * Ng := mul_le_mul_of_nonneg_right hΔM hN0.le
        _ = Ng ^ (-(2 * AF + 36) + 1) := by rw [Real.rpow_add hN0, Real.rpow_one]
        _ ≤ Ng ^ (-(AF + 17) + -(AF + 17)) :=
            Real.rpow_le_rpow_of_exponent_le hNg (by linarith)
        _ = _ := by rw [Real.rpow_add hN0]; ring
    exact (pow_le_pow_iff_left₀ (by positivity) hη0.le two_ne_zero).1 hsq
  have hinv : Ng ^ AF * Ng ^ (-(AF + 17)) = Ng ^ (-17 : ℝ) := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have h17 : Ng ^ (-17 : ℝ) ≤ Ng⁻¹ * Ng⁻¹ * Ng⁻¹ := by
    calc Ng ^ (-17 : ℝ) ≤ Ng ^ (-1 + -1 + -1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNg (by norm_num)
      _ = _ := by rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_neg_one]
  have hNi : 0 < Ng⁻¹ := inv_pos.2 hN0
  have hNi1 : Ng⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNg
  have hγN : Ng⁻¹ ≤ γ := by
    have h1 : 1 / γ ≤ Ng := hγV.trans hVN
    rw [one_div] at h1
    exact (inv_le_comm₀ hγ0 hN0).1 h1
  have hCi : max C 1 * Ng⁻¹ ≤ 1 / 64 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hN0]
    linarith
  have hVi : V * Ng⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hN0]
    exact hVN
  have hC1 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hmain : C * V ^ a₂ * Ng ^ (-(AF + 17)) ≤ max C 1 * (Ng⁻¹ * Ng⁻¹ * Ng⁻¹) := by
    calc C * V ^ a₂ * Ng ^ (-(AF + 17)) ≤ max C 1 * Ng ^ AF * Ng ^ (-(AF + 17)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) (hpow a₂ hAF2)
            (Real.rpow_nonneg hV0.le _) hC1.le) hη0.le
      _ = max C 1 * Ng ^ (-17 : ℝ) := by rw [mul_assoc, hinv]
      _ ≤ _ := mul_le_mul_of_nonneg_left h17 hC1.le
  have hstrong : max C 1 * (Ng⁻¹ * Ng⁻¹ * Ng⁻¹) * V ≤ γ / 64 := by
    calc max C 1 * (Ng⁻¹ * Ng⁻¹ * Ng⁻¹) * V = (max C 1 * Ng⁻¹) * (V * Ng⁻¹) * Ng⁻¹ := by ring
      _ ≤ 1 / 64 * 1 * γ := by gcongr
      _ = γ / 64 := by ring
  refine ⟨Ng ^ (-(AF + 17)), hη0.le, ?_, hsv, ?_, ?_, ?_, ?_⟩
  · exact hΔM.trans (Real.rpow_le_rpow_of_exponent_le hNg (by linarith))
  · have h1 : (Ng ^ AF)⁻¹ ≤ V ^ (-a₀) := by
      rw [Real.rpow_neg hV0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hV0 _) (hpow a₀ hAF0)
    have hcinv : Ng⁻¹ ≤ c := by
      rw [one_div] at hcN
      exact (inv_le_comm₀ hc hN0).1 hcN
    calc Ng ^ (-(AF + 17)) ≤ Ng ^ (-1 + -AF) :=
          Real.rpow_le_rpow_of_exponent_le hNg (by linarith)
      _ = Ng⁻¹ * (Ng ^ AF)⁻¹ := by
          rw [Real.rpow_add hN0, Real.rpow_neg_one, Real.rpow_neg hN0.le]
      _ ≤ _ := mul_le_mul hcinv h1 (by positivity) hc.le
  · refine hmain.trans (le_trans ?_ hstrong)
    exact le_mul_of_one_le_right (by positivity) hV
  · exact (mul_le_mul_of_nonneg_right hmain hV0.le).trans hstrong
  · have h32 : v ^ (3 / 2 : ℝ) = v * √v := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
      rcases hv0.eq_or_lt with h | h
      · subst h
        rw [Real.zero_rpow (by norm_num), zero_mul]
      · rw [Real.rpow_add h, Real.rpow_one]
    have hs0 : 0 ≤ √v := Real.sqrt_nonneg _
    have h1 : √v ≤ Ng ^ (-(AF + 17)) := (le_mul_of_one_le_right hs0 hx).trans hsv
    have h2 : √v * V ^ C' ≤ 1 := by
      calc √v * V ^ C' ≤ Ng ^ (-(AF + 17)) * Ng ^ AF :=
            mul_le_mul h1 (hpow C' hAFC) (Real.rpow_nonneg hV0.le _) hη0.le
        _ = Ng ^ (-17 : ℝ) := by rw [mul_comm, hinv]
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNg (by norm_num)
    calc v ^ (3 / 2 : ℝ) * V ^ C' = v * (√v * V ^ C') := by rw [h32]; ring
      _ ≤ v * 1 := mul_le_mul_of_nonneg_left h2 hv0
      _ ≤ γ * Δ := by linarith

section Step

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The run is alive and inside the guard at relative node `j`. -/
def local_act (r : Run l n Ωs) (j : ℕ) : Set (GridSpace (Site l) n Ωs) :=
  {ω | (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)}

/-- `Im G_xx` at relative node `j`. -/
def local_im (r : Run l n Ωs) (x : Site l) (j : ℕ) (ω : GridSpace (Site l) n Ωs) : ℝ :=
  ((r.dat ω j).G x x).im

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- After the last node neither the state nor the clock moves. -/
private theorem local_dat_end (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hk : ¬ r.k₀ + j < n) : r.dat ω (j + 1) = r.dat ω j := by
  have h1 : r.t (j + 1) = r.t j := by
    unfold Run.t gridTime
    congr 1
    ext
    simp only
    omega
  have h2 : (r.st ω (j + 1)).2 = (r.st ω j).2 := by
    have hd : drawAt ω (r.k₀ + j) = 0 := dite_eq_right hk
    change (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1)).2 = _
    rw [frozenSeq]
    simp only
    rw [hd]
    split_ifs <;> simp [Run.st]
  unfold Run.dat
  rw [h1, h2]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step moves the potential by at most `√v x`. -/
private theorem local_st_le (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hx : 0 ≤ r.x) :
    ‖(r.st ω (j + 1)).2 - (r.st ω j).2‖ ≤ √(r.g.stepVarN r.γ (r.k₀ + j)) * r.x := by
  have h0 : 0 ≤ √(r.g.stepVarN r.γ (r.k₀ + j)) * r.x := mul_nonneg (Real.sqrt_nonneg _) hx
  change ‖(frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1)).2 - _‖ ≤ _
  rw [frozenSeq]
  simp only
  split_ifs with hc
  · have e : ∀ a b : Site l → ℝ, a + b - a = b := fun a b => by abel
    change ‖(r.st ω j).2 + _ - (r.st ω j).2‖ ≤ _
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg hx).2 fun y => hc.2.2 y) (Real.sqrt_nonneg _)
  · change ‖(r.st ω j).2 - (r.st ω j).2‖ ≤ _
    rw [sub_self, norm_zero]
    exact h0

omit [∀ k, MeasurableSpace (Ωs k)] [NeZero l] in
/-- The step variance lies between `0` and `γ` times the time step. -/
private theorem local_stepVar (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) {k : ℕ} (hk : k < n) :
    0 ≤ g.stepVarN γ k ∧ g.stepVarN γ k ≤ γ * (gridTime g (k + 1) - gridTime g k) := by
  have e1 : gridTime g (k + 1) = g.time (⟨k, hk⟩ : Fin n).succ := by
    unfold gridTime
    congr 1
    ext
    simp only [Fin.val_succ]
    omega
  have e0 : gridTime g k = g.time (⟨k, hk⟩ : Fin n).castSucc := by
    unfold gridTime
    congr 1
    ext
    simp only [Fin.val_castSucc]
    omega
  have e : g.stepVarN γ k = remVar γ (gridTime g k) - remVar γ (gridTime g (k + 1)) := by
    rw [e0, e1]
    simp [GridNodes.stepVarN, hk, GridNodes.stepVar]
  have hs := chain_time_nonneg g k
  have hd := (i9_step g hk).1.le
  have h1 : Real.exp (-gridTime g (k + 1)) ≤ Real.exp (-gridTime g k) :=
    Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-gridTime g k) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 : Real.exp (-gridTime g (k + 1)) =
      Real.exp (-gridTime g k) * Real.exp (-(gridTime g (k + 1) - gridTime g k)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 := Real.add_one_le_exp (-(gridTime g (k + 1) - gridTime g k))
  have h0 := Real.exp_pos (-gridTime g k)
  rw [e]
  unfold remVar
  rw [← mul_sub]
  refine ⟨mul_nonneg hγ.le (by linarith), mul_le_mul_of_nonneg_left ?_ hγ.le⟩
  rw [h3]
  nlinarith

/-- One step of the entries of `G` along a run: the entries are adapted, the increments are small
in the guard, and (32.5) [growth:noise] for `v = e_x`, `v' = e_z` bounds their conditional means
and second moments. The constant `B` depends on the parameters only. -/
private theorem local_step (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (aH : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ),
      RunHyps r gp aH Ng N0 AF 0 →
      (∀ j x z, Measurable[gridPast (r.k₀ + j)] fun ω => (r.dat ω j).G x z) ∧
      (∀ j, MeasurableSet[gridPast (r.k₀ + j)] (local_act r j)) ∧
      (∀ j, ∀ ω ∈ local_act r j, ∀ x, 0 < local_im r x j ω ∧ (r.dat ω j).y x = local_im r x j ω) ∧
      (∀ j, ∀ ω ∈ local_act r j, ∀ x z,
        ‖(r.dat ω (j + 1)).G x z - (r.dat ω j).G x z‖ ≤ r.γ / 64 ∧
        ‖(r.dat ω (j + 1)).G x z - (r.dat ω j).G x z‖ ≤ r.γ / 64 * local_im r x j ω) ∧
      ∀ j x z, ∀ L : ℂ →L[ℝ] ℝ, ‖L‖ ≤ 1 → ∀ᵐ ω ∂(gridMeasure P), ω ∈ local_act r j →
        |(gridMeasure P)[(local_act r j).indicator
            (fun ω => L ((r.dat ω (j + 1)).G x z - (r.dat ω j).G x z)) |
              gridPast (r.k₀ + j)] ω| ≤
          B * √r.γ * √(local_im r x j ω * local_im r z j ω) * (r.t (j + 1) - r.t j) ∧
        (gridMeasure P)[(local_act r j).indicator
            (fun ω => L ((r.dat ω (j + 1)).G x z - (r.dat ω j).G x z) ^ 2) |
              gridPast (r.k₀ + j)] ω ≤
          B * r.γ * (local_im r x j ω * local_im r z j ω) * (r.t (j + 1) - r.t j) := by
  obtain ⟨Cs, C', hCs, AF1, HN⟩ := growth_noise gp hgp aH 0
  obtain ⟨c, hc, a₀, a₂, C, HG⟩ := stateG_jointDeriv_le' gp.q hgp.2.1 aH
  have hJ0 : 0 < gp.J := by linarith [hgp.2.2.1]
  set B : ℝ := 2 * (Cs * gp.J + 1) + 2 * (Cs + 1) ^ 2 with hB
  have hCJ : 0 < Cs * gp.J := mul_pos hCs hJ0
  have hB1 : Cs + 1 ≤ B := by nlinarith
  refine ⟨B, by linarith, max (max AF1 (max a₀ 0)) (max (max a₂ 0) (max C' 0)), fun AF hAF => ?_⟩
  obtain ⟨N1, HN⟩ := HN AF (((le_max_left _ _).trans (le_max_left _ _)).trans hAF)
  refine ⟨max N1 (max (1 / c) (64 * max C 1)), ?_⟩
  intro l _ n Ωs _ P _ r Ng hRH
  have hRH' := hRH
  obtain ⟨hgpr, hBO, hz, hBase, hGS, hE, hgn⟩ := hRH'
  have hRN : RunHyps r gp aH Ng N1 AF 0 := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hGS
    exact ⟨hgpr, hBO, hz, hBase, ⟨h1, h2, h3, (le_max_left _ _).trans h4, h5⟩, hE, hgn⟩
  obtain ⟨hγ0, hγ1, hγV, hN0, hVNg, hmesh, hx1, htrunc, hxNg⟩ := hGS
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    nlinarith
  have hNg1 : 1 ≤ Ng := hl1.trans hVNg
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  -- adaptedness
  have hadp := fun j => run_adapted gp aH 0 l n Ωs r Ng _ AF (fun _ _ => (1 : ℂ)) j hRH
    measurable_const
  have hM : ∀ j x z, Measurable[gridPast (r.k₀ + j)] fun ω => (r.dat ω j).G x z := by
    intro j x z
    have hGm := (rootField_smooth' (l := l) r.E r.γ hγ0).2.2
    have hθ : Measurable[gridPast (r.k₀ + j)] fun ω =>
        ((⟨r.H0 ω, hBO.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}),
          ((r.st ω j).2, r.t j)) := by
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
      exact (hBO.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk.prodMk
        ((hadp j).1.prodMk measurable_const)
    have h1 := hGm.comp hθ
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
    exact h1.eval_matrix
  have hAm : ∀ j, MeasurableSet[gridPast (r.k₀ + j)] (local_act r j) := fun j => (hadp j).2.1
  -- the state in the guard
  have hst : ∀ j, ∀ ω ∈ local_act r j, ∀ x, (r.dat ω j).y x = local_im r x j ω ∧
      0 < local_im r x j ω ∧ 1 / local_im r x j ω ≤ (l : ℝ) ^ 2 ∧
      Rq (r.dat ω j) (Pi.single x 1) = local_im r x j ω ∧
      0 ≤ Fq (r.dat ω j) (Pi.single x 1) ∧
      Fq (r.dat ω j) (Pi.single x 1) ≤ gp.J * local_im r x j ω ^ 2 := by
    intro j ω hω x
    have hg := hω.2
    unfold Run.guard at hg
    rw [hgpr] at hg
    obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ := local_state (hBO.2 ω) hγ0 r.g (r.k₀ + j) hg x
    have e : (r.dat ω j).y x = local_im r x j ω := h3
    exact ⟨e, e ▸ h2, e ▸ h4, h5.trans e, h6, e ▸ h7⟩
  -- the sizes of one step
  have hsz : ∀ j, r.k₀ + j < n → _ := fun j hk =>
    local_sizes (Ng := Ng) (AF := AF) (V := (l : ℝ) ^ 2) (Δ := r.t (j + 1) - r.t j)
      (v := r.g.stepVarN r.γ (r.k₀ + j)) (x := r.x) (c := c) (a₀ := a₀) (a₂ := a₂) (C := C)
      (C' := C') (γ := r.γ) hNg1 hl1 hVNg hc
      (((le_max_left _ _).trans (le_max_right _ _)).trans hN0)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hN0)
      (((le_max_right _ _).trans (le_max_left _ _)).trans hAF)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hAF)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hAF) hγ0 hγ1 hγV
      (sub_nonneg.2 (i9_step r.g hk).1.le) ((i9_step r.g hk).2.trans hmesh)
      (local_stepVar r.g hγ0 hk).1 (local_stepVar r.g hγ0 hk).2 hx1 hxNg
  have hinc : ∀ j, ∀ ω ∈ local_act r j, ∀ x z,
      ‖(r.dat ω (j + 1)).G x z - (r.dat ω j).G x z‖ ≤ r.γ / 64 ∧
      ‖(r.dat ω (j + 1)).G x z - (r.dat ω j).G x z‖ ≤ r.γ / 64 * local_im r x j ω := by
    intro j ω hω x z
    obtain ⟨-, hy0, hyV, -⟩ := hst j ω hω x
    by_cases hk : r.k₀ + j < n
    swap
    · rw [local_dat_end r ω j hk, sub_self, norm_zero]
      exact ⟨by positivity, by positivity⟩
    obtain ⟨η, hη0, hΔη, hvη, hηb, hs1, hs2, -⟩ := hsz j hk
    have hg := hω.2
    unfold Run.guard at hg
    rw [hgpr] at hg
    obtain ⟨-, -, hν, hGe, -⟩ := dynGenR_state (r.H0 ω) r.E r.γ ((r.st ω j).2) (r.t j)
      (hBO.2 ω) hγ0 hg.1
    have hroot : IsGappedRoot (respHam' (r.H0 ω) ((r.st ω j).2)) r.E (remVar r.γ (r.t j)) gp.q
        (rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) :=
      ⟨hν, hgp.1.le, hgp.2.1, hg.2.1.1⟩
    have hZ : ‖(r.st ω (j + 1)).2 - (r.st ω j).2‖ ≤ η :=
      (local_st_le r ω j (by linarith)).trans hvη
    have hd0 : 0 ≤ r.t (j + 1) - r.t j := sub_nonneg.2 (i9_step r.g hk).1.le
    have ht : |r.t (j + 1) - r.t j| ≤ η := by
      rw [abs_of_nonneg hd0]
      exact hΔη
    have h := local_lip (fun p => stateG' (r.H0 ω) r.E r.γ p x z) ((r.st ω j).2) (r.t j)
      (c * ((l : ℝ) ^ 2) ^ (-a₀)) (C * ((l : ℝ) ^ 2) ^ a₂)
      (fun Z' s' h1 h2 => HG l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (r.t j) ((r.st ω j).2) _
        (hBase ω) hE hγ0 hγ1 hl1 hγV le_rfl (chain_time_nonneg _ _)
        ((i9_time_le_end r.g _).trans hgn) hroot hg.2.2 Z' s' h1 h2 x z)
      ((r.st ω (j + 1)).2) (r.t (j + 1)) (hZ.trans hηb) (ht.trans hηb)
    have hK0 : 0 ≤ C * ((l : ℝ) ^ 2) ^ a₂ := by
      have h1 := (HG l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (r.t j) ((r.st ω j).2) _
        (hBase ω) hE hγ0 hγ1 hl1 hγV le_rfl (chain_time_nonneg _ _)
        ((i9_time_le_end r.g _).trans hgn) hroot hg.2.2 ((r.st ω j).2) (r.t j)
        (by rw [sub_self, norm_zero]; exact hη0.trans hηb)
        (by rw [sub_self, abs_zero]; exact hη0.trans hηb) x z).2 1 (by simp)
      exact (norm_nonneg _).trans h1
    have h' : ‖(r.dat ω (j + 1)).G x z - (r.dat ω j).G x z‖ ≤ C * ((l : ℝ) ^ 2) ^ a₂ * η :=
      h.trans (mul_le_mul_of_nonneg_left (max_le hZ ht) hK0)
    refine ⟨h'.trans hs1, h'.trans ?_⟩
    have h3 : 1 ≤ (l : ℝ) ^ 2 * local_im r x j ω := (div_le_iff₀ hy0).1 hyV
    calc C * ((l : ℝ) ^ 2) ^ a₂ * η ≤
          C * ((l : ℝ) ^ 2) ^ a₂ * η * ((l : ℝ) ^ 2 * local_im r x j ω) :=
          le_mul_of_one_le_right (mul_nonneg hK0 hη0) h3
      _ = C * ((l : ℝ) ^ 2) ^ a₂ * η * (l : ℝ) ^ 2 * local_im r x j ω := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs2 hy0.le
  have hdt : ∀ j, 0 ≤ r.t (j + 1) - r.t j ∧ r.t (j + 1) - r.t j ≤ 1 ∧
      r.g.stepVarN r.γ (r.k₀ + j) ^ (3 / 2 : ℝ) * ((l : ℝ) ^ 2) ^ C' ≤
        r.γ * (r.t (j + 1) - r.t j) := by
    intro j
    by_cases hk : r.k₀ + j < n
    · obtain ⟨η, -, -, -, -, -, -, hrem⟩ := hsz j hk
      exact ⟨sub_nonneg.2 (i9_step r.g hk).1.le, ((i9_step r.g hk).2.trans hmesh).trans
        (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by
          have : 0 ≤ AF := (((le_max_right a₀ 0).trans (le_max_right _ _)).trans
            (le_max_left _ _)).trans hAF
          linarith)), hrem⟩
    · have h1 : r.t (j + 1) = r.t j := by
        unfold Run.t gridTime
        congr 1
        ext
        simp only
        omega
      rw [h1, sub_self, show r.g.stepVarN r.γ (r.k₀ + j) = 0 by simp [GridNodes.stepVarN, hk],
        Real.zero_rpow (by norm_num)]
      simp
  refine ⟨hM, hAm, fun j ω hω x => ⟨(hst j ω hω x).2.1, (hst j ω hω x).1⟩, hinc, ?_⟩
  intro j x z L hL
  obtain ⟨hd0, hd1, hrem⟩ := hdt j
  have hsn : ∀ a : Site l, ∑ y, ‖(Pi.single a 1 : Site l → ℂ) y‖ ^ 2 ≤ 1 := fun a => by
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp
  have hsr : ∀ a y : Site l, ((Pi.single a 1 : Site l → ℂ) y).im = 0 := fun a y => by
    by_cases h : y = a
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hgn := HN l n Ωs P r Ng (fun _ => Pi.single x 1) (fun _ => Pi.single z 1) j hRN
    measurable_const measurable_const (fun _ y => ⟨hsr x y, hsr z y⟩) fun _ => ⟨hsn x, hsn z⟩
  simp only [local_single] at hgn
  have h := local_second (μ := gridMeasure P) (gridPast_le (r.k₀ + j))
    (f := fun ω => (r.dat ω (j + 1)).G x z - (r.dat ω j).G x z) (A := local_act r j)
    (((hM (j + 1) x z).mono (gridPast_le _) le_rfl).sub ((hM j x z).mono (gridPast_le _) le_rfl))
    (hAm j) (fun ω hω => (hinc j ω hω x z).1.trans (by linarith)) L hL hgn
  filter_upwards [h] with ω h hω
  obtain ⟨h1, h2⟩ := h hω
  obtain ⟨-, hx0, -, hRx, hFx0, hFx⟩ := hst j ω hω x
  obtain ⟨-, hz0, -, hRz, hFz0, hFz⟩ := hst j ω hω z
  rw [hRx, hRz] at h1 h2
  set yx := local_im r x j ω
  set yz := local_im r z j ω
  set dt := r.t (j + 1) - r.t j
  set rem := r.g.stepVarN r.γ (r.k₀ + j) ^ (3 / 2 : ℝ) * ((l : ℝ) ^ 2) ^ C'
  have hyy : 0 < yx * yz := mul_pos hx0 hz0
  have hs0 : 0 ≤ √(yx * yz) := Real.sqrt_nonneg _
  have hsγ : r.γ ≤ √r.γ := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsγ0 : 0 ≤ √r.γ := Real.sqrt_nonneg _
  have hFF : √(Fq (r.dat ω j) (Pi.single x 1) * Fq (r.dat ω j) (Pi.single z 1)) ≤
      gp.J * (yx * yz) := by
    rw [Real.sqrt_le_left (by positivity)]
    calc _ ≤ gp.J * yx ^ 2 * (gp.J * yz ^ 2) := mul_le_mul hFx hFz hFz0 (by positivity)
      _ = _ := by ring
  have ha : Cs * √r.γ * √(yx * yz) * dt + rem * √(yx * yz) ≤
      (Cs + 1) * √r.γ * √(yx * yz) * dt := by
    have h3 : rem * √(yx * yz) ≤ √r.γ * dt * √(yx * yz) :=
      mul_le_mul_of_nonneg_right (hrem.trans (mul_le_mul_of_nonneg_right hsγ hd0)) hs0
    linarith
  have hw : Cs * r.γ * √(Fq (r.dat ω j) (Pi.single x 1) * Fq (r.dat ω j) (Pi.single z 1)) * dt +
      rem * (yx * yz) ≤ (Cs * gp.J + 1) * r.γ * (yx * yz) * dt := by
    have h3 : rem * (yx * yz) ≤ r.γ * dt * (yx * yz) := mul_le_mul_of_nonneg_right hrem hyy.le
    have h4 : Cs * r.γ * √(Fq (r.dat ω j) (Pi.single x 1) * Fq (r.dat ω j) (Pi.single z 1)) * dt ≤
        Cs * r.γ * (gp.J * (yx * yz)) * dt := by gcongr
    linarith
  have ha0 : 0 ≤ Cs * √r.γ * √(yx * yz) * dt + rem * √(yx * yz) := (abs_nonneg _).trans h1
  refine ⟨h1.trans (ha.trans ?_), h2.trans ?_⟩
  · gcongr
  · have h5 := pow_le_pow_left₀ ha0 ha 2
    have h6 : ((Cs + 1) * √r.γ * √(yx * yz) * dt) ^ 2 =
        (Cs + 1) ^ 2 * r.γ * (yx * yz) * dt * dt := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hγ0.le, Real.sq_sqrt hyy.le]
      ring
    have h7 : (Cs + 1) ^ 2 * r.γ * (yx * yz) * dt * dt ≤ (Cs + 1) ^ 2 * r.γ * (yx * yz) * dt :=
      mul_le_of_le_one_right (by positivity) hd1
    rw [hB]
    linarith

end Step

/-! ### The entries on one leg -/

/-- The exponent of the maximal inequality when the bracket is at most `cγx²`. -/
private theorem local_expo {γ c S x : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hS0 : 0 < S)
    (hS : S ≤ c * γ * x ^ 2) {B : ℝ} (hB : 2 * c ≤ B) :
    Real.exp (-x ^ 2 / (2 * S)) ≤ Real.exp (-(1 / (B * γ))) := by
  refine Real.exp_le_exp.2 ?_
  rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (mul_pos (by linarith) hγ) (by linarith)]
  have h1 : 2 * c * γ * x ^ 2 ≤ B * γ * x ^ 2 := by gcongr
  linarith

section Leg

/-- `Σ_{i<j} κ (t_{i+1} - t_i) = κ (t_j - t_0)`. -/
private theorem local_sum_dt (t : ℕ → ℝ) (κ : ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range j, κ * (t (i + 1) - t i) = κ * (t j - t 0) := by
  rw [← Finset.mul_sum, Finset.sum_range_sub]

/-- The logarithm of `y` and the entries of `G` on one leg of length at most `v ≤ K`: a maximal
inequality at threshold `B√v` for `log y_x`, and at threshold `BY√v` for `G_xz` as long as
`y_x, y_z ≤ Y`, each with failure probability `O(e^{-K/B})`. The constant `B` depends on the
parameters only. -/
private theorem local_leg (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (aH : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (je : ℕ) (v : ℝ), RunHyps r gp aH Ng N0 AF 0 → 1 ≤ v → v ≤ 1 / r.γ → r.t je - r.t 0 ≤ v →
      (∀ j, ∀ ω ∈ local_act r j, ∀ x, 0 < local_im r x j ω ∧ (r.dat ω j).y x = local_im r x j ω) ∧
      (∀ x, (gridMeasure P).real {ω | ∃ j ≤ je, (∀ i < j, ω ∈ local_act r i) ∧
        B * √v ≤ |Real.log (local_im r x j ω) - Real.log (local_im r x 0 ω)|} ≤
          2 * Real.exp (-(1 / (B * r.γ)))) ∧
      ∀ x z, ∀ Y : ℝ, 1 ≤ Y → (gridMeasure P).real {ω | ∃ j ≤ je,
        (∀ i < j, ω ∈ local_act r i ∧ local_im r x i ω ≤ Y ∧ local_im r z i ω ≤ Y) ∧
        B * (Y * √v) ≤ ‖(r.dat ω j).G x z - (r.dat ω 0).G x z‖} ≤
          4 * Real.exp (-(1 / (B * r.γ))) := by
  obtain ⟨B, hB, AF0, HS⟩ := local_step gp hgp aH
  refine ⟨18 * B, by linarith, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, HS⟩ := HS AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ r Ng je v hRH hv1 hvK hlen
  obtain ⟨hM, hAm, hpos, hinc, hstep⟩ := HS l n Ωs P r Ng hRH
  obtain ⟨-, -, -, -, hGS, -, -⟩ := hRH
  have hγ0 : 0 < r.γ := hGS.1
  have hγ1 : r.γ ≤ 1 := hGS.2.1
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hB0 : 0 < B := by linarith
  have hv0 : 0 < v := by linarith
  have hsv1 : 1 ≤ √v := Real.one_le_sqrt.2 hv1
  have hsv : √v ≤ v := by
    have := Real.mul_self_sqrt hv0.le
    nlinarith
  have hγv : r.γ * v ≤ 1 := by
    rw [le_div_iff₀ hγ0] at hvK
    linarith
  have hsγ0 : 0 ≤ √r.γ := Real.sqrt_nonneg _
  have hsγ : r.γ ≤ √r.γ := Real.le_sqrt_of_sq_le (by nlinarith)
  have hdrift : √r.γ * v ≤ √v := by
    have h1 : √r.γ * √v ≤ 1 := by
      rw [← Real.sqrt_mul hγ0.le]
      exact Real.sqrt_le_one.2 hγv
    calc √r.γ * v = √r.γ * √v * √v := by rw [mul_assoc, Real.mul_self_sqrt hv0.le]
      _ ≤ 1 * √v := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = √v := one_mul _
  have htm : Monotone r.t := fun a b hab => chain_time_mono r.g (Nat.add_le_add_left hab _)
  have hd0 : ∀ j, 0 ≤ r.t (j + 1) - r.t j := fun j => sub_nonneg.2 (htm (Nat.le_succ j))
  have htj : ∀ j ≤ je, r.t j - r.t 0 ≤ v := fun j hj => by linarith [htm hj]
  let 𝓕 : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace (Site l) n Ωs)) :=
    { seq := fun j => gridPast (r.k₀ + j)
      mono' := fun _ _ hij => gridPast_mono (by omega)
      le' := fun j => gridPast_le (r.k₀ + j) }
  have hIm : ∀ j x, Measurable[gridPast (r.k₀ + j)] (local_im r x j) := fun j x =>
    Complex.measurable_im.comp (hM j x x)
  have himN : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa using Complex.abs_im_le_norm z
  have hreN : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa using Complex.abs_re_le_norm z
  refine ⟨hpos, fun x => ?_, fun x z Y hY => ?_⟩
  · -- the logarithm of `y`
    have hdiff : ∀ j ω, local_im r x (j + 1) ω - local_im r x j ω =
        Complex.imCLM ((r.dat ω (j + 1)).G x x - (r.dat ω j).G x x) := fun j ω => by
      rw [Complex.imCLM_apply, Complex.sub_im]
      rfl
    have hsmall : ∀ j, ∀ ω ∈ local_act r j,
        |local_im r x (j + 1) ω - local_im r x j ω| ≤ r.γ / 64 ∧
        |local_im r x (j + 1) ω - local_im r x j ω| ≤
          r.γ / 64 * local_im r x j ω := fun j ω hω => by
      rw [hdiff]
      have h1 : |Complex.imCLM ((r.dat ω (j + 1)).G x x - (r.dat ω j).G x x)| ≤
          ‖(r.dat ω (j + 1)).G x x - (r.dat ω j).G x x‖ := by
        rw [Complex.imCLM_apply]
        exact Complex.abs_im_le_norm _
      exact ⟨h1.trans (hinc j ω hω x x).1, h1.trans (hinc j ω hω x x).2⟩
    have hhalf : ∀ j, ∀ ω ∈ local_act r j,
        |local_im r x (j + 1) ω - local_im r x j ω| ≤ 1 / 2 * local_im r x j ω := fun j ω hω =>
      (hsmall j ω hω).2.trans
        (mul_le_mul_of_nonneg_right (by linarith) (hpos j ω hω x).1.le)
    have hlog : ∀ j, _ := fun j =>
      local_logStep (μ := gridMeasure P) (gridPast_le (r.k₀ + j)) (hIm j x)
        ((hIm (j + 1) x).mono (gridPast_le _) le_rfl) (hAm j) (fun ω hω => (hpos j ω hω x).1)
        (hhalf j) (fun ω hω => (hsmall j ω hω).1.trans (by linarith))
        (κ := B * √r.γ * (r.t (j + 1) - r.t j)) (κ₂ := B * r.γ * (r.t (j + 1) - r.t j))
        (mul_nonneg (by positivity) (hd0 j)) (by
          filter_upwards [hstep j x x Complex.imCLM himN] with ω h hω
          obtain ⟨h1, h2⟩ := h hω
          have h0 := (hpos j ω hω x).1
          simp only [hdiff]
          rw [Real.sqrt_mul_self h0.le] at h1
          exact ⟨h1.trans_eq (by ring), h2.trans_eq (by ring)⟩)
    have hT := local_tail (μ := gridMeasure P) 𝓕 (fun j ω => Real.log (local_im r x j ω))
      (local_act r) (fun j => 3 * B * √r.γ * (r.t (j + 1) - r.t j))
      (fun j => 4 * B * r.γ * (r.t (j + 1) - r.t j)) (r.γ / 32) je
      (fun j => Real.measurable_log.comp (hIm j x)) hAm (by positivity)
      (fun j => mul_nonneg (by positivity) (hd0 j))
      (fun j ω hω => by
        have h0 := (hpos j ω hω x).1
        have h1 := (local_log_near h0 (hhalf j ω hω)).2.2.2
        have h2 : (local_im r x j ω)⁻¹ * |local_im r x (j + 1) ω - local_im r x j ω| ≤
            r.γ / 64 := by
          calc _ ≤ (local_im r x j ω)⁻¹ * (r.γ / 64 * local_im r x j ω) :=
                mul_le_mul_of_nonneg_left (hsmall j ω hω).2 (inv_pos.2 h0).le
            _ = r.γ / 64 := by field_simp
        linarith)
      (fun j => by
        filter_upwards [hlog j] with ω h hω
        refine (h hω).1.trans ?_
        have : B * r.γ * (r.t (j + 1) - r.t j) ≤ B * √r.γ * (r.t (j + 1) - r.t j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsγ hB0.le) (hd0 j)
        linarith)
      (fun j => by
        filter_upwards [hlog j] with ω h hω
        exact (h hω).2.trans_eq (by ring)) (x := √v) (Real.sqrt_nonneg _)
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hT.trans ?_)
    · rintro ω ⟨j, hj, hA, hle⟩
      refine ⟨j, hj, hA, le_trans ?_ hle⟩
      rw [local_sum_dt r.t]
      have h1 : 3 * B * √r.γ * (r.t j - r.t 0) ≤ 3 * B * √r.γ * v :=
        mul_le_mul_of_nonneg_left (htj j hj) (by positivity)
      have h2 : 3 * B * (√r.γ * v) ≤ 3 * B * √v :=
        mul_le_mul_of_nonneg_left hdrift (by positivity)
      nlinarith
    · refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      have e : ∑ j ∈ Finset.range je, 2 * (4 * B * r.γ * (r.t (j + 1) - r.t j)) =
          8 * B * r.γ * (r.t je - r.t 0) := by
        rw [← local_sum_dt r.t]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      have h0 : 0 ≤ r.t je - r.t 0 := sub_nonneg.2 (htm (Nat.zero_le _))
      refine local_expo hγ0 (c := 9 * B) (by positivity) ?_ ?_ (by linarith)
      · have : 0 ≤ 8 * B * r.γ * (r.t je - r.t 0) := by positivity
        have : 0 < 2 * (r.γ / 32) * √v := by positivity
        linarith
      · rw [Real.sq_sqrt hv0.le]
        have h1 : 8 * B * r.γ * (r.t je - r.t 0) ≤ 8 * B * r.γ * v :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
        have h2 : r.γ * √v ≤ r.γ * v := mul_le_mul_of_nonneg_left hsv hγ0.le
        have h3 : r.γ * v ≤ B * (r.γ * v) := le_mul_of_one_le_left (by positivity) hB
        have h4 : 0 ≤ r.γ * √v := by positivity
        linarith
  · -- the entries
    have hY0 : 0 < Y := by linarith
    set A' : ℕ → Set (GridSpace (Site l) n Ωs) := fun j =>
      ({ω | local_im r x j ω ≤ Y} ∩ {ω | local_im r z j ω ≤ Y}) ∩ local_act r j with hA'
    have hSm : ∀ j, MeasurableSet[gridPast (r.k₀ + j)]
        ({ω | local_im r x j ω ≤ Y} ∩ {ω | local_im r z j ω ≤ Y}) := fun j =>
      MeasurableSet.inter (m := gridPast (r.k₀ + j)) (hIm j x measurableSet_Iic)
        (hIm j z measurableSet_Iic)
    have hA'm : ∀ j, MeasurableSet[gridPast (r.k₀ + j)] (A' j) := fun j =>
      MeasurableSet.inter (m := gridPast (r.k₀ + j)) (hSm j) (hAm j)
    have hL : ∀ L : ℂ →L[ℝ] ℝ, ‖L‖ ≤ 1 → (gridMeasure P).real {ω | ∃ j ≤ je,
        (∀ i < j, ω ∈ A' i) ∧ (B + 1) * (Y * √v) ≤
          |L ((r.dat ω j).G x z) - L ((r.dat ω 0).G x z)|} ≤
          2 * Real.exp (-(1 / (18 * B * r.γ))) := by
      intro L hLn
      have hLle : ∀ w : ℂ, |L w| ≤ ‖w‖ := fun w => by
        rw [← Real.norm_eq_abs]
        exact (L.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) hLn)
      have hsm : ∀ j, ∀ ω ∈ local_act r j,
          |L ((r.dat ω (j + 1)).G x z - (r.dat ω j).G x z)| ≤ r.γ / 64 := fun j ω hω =>
        (hLle _).trans (hinc j ω hω x z).1
      have hDm : ∀ j, Measurable fun ω => L ((r.dat ω (j + 1)).G x z - (r.dat ω j).G x z) :=
        fun j => L.measurable.comp (((hM (j + 1) x z).mono (gridPast_le _) le_rfl).sub
          ((hM j x z).mono (gridPast_le _) le_rfl))
      have hcut : ∀ j (f : GridSpace (Site l) n Ωs → ℝ), Measurable f →
          (∀ ω ∈ local_act r j, |f ω| ≤ 1) → ∀ᵐ ω ∂(gridMeasure P), ω ∈ A' j →
            (gridMeasure P)[(A' j).indicator f | gridPast (r.k₀ + j)] ω =
              (gridMeasure P)[(local_act r j).indicator f | gridPast (r.k₀ + j)] ω := by
        intro j f hf hfb
        have hi : Integrable ((local_act r j).indicator f) (gridMeasure P) :=
          Integrable.of_bound (hf.indicator (gridPast_le _ _ (hAm j))).aestronglyMeasurable 1
            (ae_of_all _ fun ω => by
              by_cases hω : ω ∈ local_act r j
              · rw [Set.indicator_of_mem hω]
                exact hfb ω hω
              · rw [Set.indicator_of_notMem hω, norm_zero]
                exact zero_le_one)
        have h := condExp_indicator (m := gridPast (r.k₀ + j)) hi (hSm j)
        rw [Set.indicator_indicator] at h
        filter_upwards [h] with ω h hω
        change (gridMeasure P)[(_ ∩ local_act r j).indicator f | gridPast (r.k₀ + j)] ω = _
        rw [h, Set.indicator_of_mem hω.1]
      have hT := local_tail (μ := gridMeasure P) 𝓕 (fun j ω => L ((r.dat ω j).G x z)) A'
        (fun j => B * √r.γ * Y * (r.t (j + 1) - r.t j))
        (fun j => B * r.γ * Y ^ 2 * (r.t (j + 1) - r.t j)) (r.γ / 64) je
        (fun j => L.measurable.comp (hM j x z)) hA'm (by positivity)
        (fun j => mul_nonneg (by positivity) (hd0 j))
        (fun j ω hω => by rw [← map_sub]; exact hsm j ω hω.2)
        (fun j => by
          filter_upwards [hstep j x z L hLn, hcut j _ (hDm j) fun ω hω =>
            (hsm j ω hω).trans (by linarith)] with ω h1 h2 hω
          simp only [← map_sub]
          rw [h2 hω]
          refine (h1 hω.2).1.trans ?_
          have hyy : √(local_im r x j ω * local_im r z j ω) ≤ Y := by
            rw [Real.sqrt_le_left hY0.le, sq]
            exact mul_le_mul hω.1.1 hω.1.2 (hpos j ω hω.2 z).1.le hY0.le
          have := hd0 j
          gcongr)
        (fun j => by
          filter_upwards [hstep j x z L hLn, hcut j _ ((hDm j).pow_const 2) fun ω hω => by
            rw [abs_pow]
            exact pow_le_one₀ (abs_nonneg _) ((hsm j ω hω).trans (by linarith))] with ω h1 h2 hω
          simp only [← map_sub]
          rw [h2 hω]
          refine (h1 hω.2).2.trans ?_
          have hyy : local_im r x j ω * local_im r z j ω ≤ Y ^ 2 := by
            rw [sq]
            exact mul_le_mul hω.1.1 hω.1.2 (hpos j ω hω.2 z).1.le hY0.le
          have := hd0 j
          gcongr) (x := Y * √v) (by positivity)
      refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hT.trans ?_)
      · rintro ω ⟨j, hj, hA, hle⟩
        refine ⟨j, hj, hA, le_trans ?_ hle⟩
        rw [local_sum_dt r.t]
        have h1 : B * √r.γ * Y * (r.t j - r.t 0) ≤ B * √r.γ * Y * v :=
          mul_le_mul_of_nonneg_left (htj j hj) (by positivity)
        have h2 : B * Y * (√r.γ * v) ≤ B * Y * √v :=
          mul_le_mul_of_nonneg_left hdrift (by positivity)
        linarith
      · refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        have e : ∑ j ∈ Finset.range je, 2 * (B * r.γ * Y ^ 2 * (r.t (j + 1) - r.t j)) =
            2 * B * r.γ * Y ^ 2 * (r.t je - r.t 0) := by
          rw [← local_sum_dt r.t]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [e]
        have h0 : 0 ≤ r.t je - r.t 0 := sub_nonneg.2 (htm (Nat.zero_le _))
        refine local_expo hγ0 (c := 3 * B) (by positivity) ?_ ?_ (by linarith)
        · have : 0 ≤ 2 * B * r.γ * Y ^ 2 * (r.t je - r.t 0) := by positivity
          have : 0 < 2 * (r.γ / 64) * (Y * √v) := by positivity
          linarith
        · rw [mul_pow, Real.sq_sqrt hv0.le]
          have h1 : 2 * B * r.γ * Y ^ 2 * (r.t je - r.t 0) ≤ 2 * B * r.γ * Y ^ 2 * v :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
          have h2 : Y * √v ≤ Y ^ 2 * v :=
            mul_le_mul (by nlinarith) hsv (Real.sqrt_nonneg _) (by positivity)
          have h3 : r.γ * (Y * √v) ≤ r.γ * (Y ^ 2 * v) := mul_le_mul_of_nonneg_left h2 hγ0.le
          have h4 : r.γ * (Y ^ 2 * v) ≤ B * (r.γ * (Y ^ 2 * v)) :=
            le_mul_of_one_le_left (by positivity) hB
          have h5 : 0 ≤ r.γ * (Y * √v) := by positivity
          linarith
    have hsub : {ω | ∃ j ≤ je,
        (∀ i < j, ω ∈ local_act r i ∧ local_im r x i ω ≤ Y ∧ local_im r z i ω ≤ Y) ∧
        18 * B * (Y * √v) ≤ ‖(r.dat ω j).G x z - (r.dat ω 0).G x z‖} ⊆
        {ω | ∃ j ≤ je, (∀ i < j, ω ∈ A' i) ∧ (B + 1) * (Y * √v) ≤
          |Complex.reCLM ((r.dat ω j).G x z) - Complex.reCLM ((r.dat ω 0).G x z)|} ∪
        {ω | ∃ j ≤ je, (∀ i < j, ω ∈ A' i) ∧ (B + 1) * (Y * √v) ≤
          |Complex.imCLM ((r.dat ω j).G x z) - Complex.imCLM ((r.dat ω 0).G x z)|} := by
      rintro ω ⟨j, hj, hA, hle⟩
      have hA2 : ∀ i < j, ω ∈ A' i := fun i hi => ⟨⟨(hA i hi).2.1, (hA i hi).2.2⟩, (hA i hi).1⟩
      have h1 := Complex.norm_le_abs_re_add_abs_im ((r.dat ω j).G x z - (r.dat ω 0).G x z)
      rw [Complex.sub_re, Complex.sub_im] at h1
      have hYv : 0 < Y * √v := by positivity
      by_cases hre : (B + 1) * (Y * √v) ≤
          |Complex.reCLM ((r.dat ω j).G x z) - Complex.reCLM ((r.dat ω 0).G x z)|
      · exact Or.inl ⟨j, hj, hA2, hre⟩
      · refine Or.inr ⟨j, hj, hA2, ?_⟩
        rw [Complex.reCLM_apply, Complex.reCLM_apply] at hre
        rw [Complex.imCLM_apply, Complex.imCLM_apply]
        nlinarith [mul_pos hB0 hYv]
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans ?_)
    linarith [hL _ hreN, hL _ himN]

end Leg

/-! ### The legs before `T_ℓ^-` -/

/-- A quantity followed over successive legs: increments at most `BW_h` on leg `h`, jumps at most
`1`, and `W_h ≤ (3/4)W_{h+1}`. The jump bound may use the bound before the jump. -/
private theorem local_chain {ell : ℕ} {u : ℕ → ℕ → ℝ} {je : ℕ → ℕ} {W : ℕ → ℝ} {c B : ℝ}
    (hB : 1 ≤ B) (hW1 : ∀ h < ell, 1 ≤ W h) (hW : ∀ h, h + 1 < ell → W h ≤ 3 / 4 * W (h + 1))
    (h0 : u 0 0 ≤ c) (hleg : ∀ h < ell, ∀ j ≤ je h, u h j ≤ u h 0 + B * W h)
    (hjump : ∀ h, h + 1 < ell → u h (je h) ≤ c + 4 * (B + 1) * W h →
      u (h + 1) 0 ≤ u h (je h) + 1) :
    ∀ h < ell, ∀ j ≤ je h, u h j ≤ c + 4 * (B + 1) * W h := by
  intro h
  induction h with
  | zero =>
    intro hl j hj
    have h1 := hleg 0 hl j hj
    have h2 := hW1 0 hl
    nlinarith
  | succ h ih =>
    intro hl j hj
    have h1 := hleg (h + 1) hl j hj
    have h2 := ih (by omega) (je h) le_rfl
    have h3 := hjump h hl h2
    have h4 := hW1 (h + 1) hl
    have h5 := mul_le_mul_of_nonneg_left (hW h hl) (by linarith : 0 ≤ 4 * (B + 1))
    linarith

/-- The columns of `G` on `F` move by at most the jump bound. -/
private theorem local_column {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ}
    {F : Finset (Site l)} {t : ℝ} (ht : 0 ≤ t) (h : OpNormLe (M * projOn F) t) (x : Site l)
    {z : Site l} (hz : z ∈ F) : ‖M x z‖ ≤ t := by
  have h1 := h (Pi.single z 1)
  have h2 : ∑ a, ‖(Pi.single z 1 : Site l → ℂ) a‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single z (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp
  have h3 : ((M * projOn F) *ᵥ Pi.single z 1) x = M x z := by
    rw [mulVec_single_one, col_apply, projOn, mul_diagonal, ite_eq_left hz, mul_one]
  rw [h2, mul_one] at h1
  have h4 := (Finset.single_le_sum (f := fun a => ‖((M * projOn F) *ᵥ Pi.single z 1) a‖ ^ 2)
    (fun a _ => sq_nonneg _) (Finset.mem_univ x)).trans h1
  simp only [h3] at h4
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht two_ne_zero).1 h4

/-- The constant of (32.6) [growth:local] from the constant `B` of one leg. -/
def local_const (pr : GrowPar) (B Cbar : ℝ) : ℝ :=
  1 + pr.Cent * (2 + |Cbar|) + 2 * (pr.Cy + 4 * (B + 1))

/-- (32.6) [growth:local] at one point: the bounds on every leg, the jumps (32.4) [growth:jump] at
the returns and the start give the entries along the surviving set. -/
private theorem local_fact {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {pr : GrowPar} (hpr : pr.OK) {R : LegRun l n Ωs}
    {ω : GridSpace (Site l) n Ωs} {T : ℕ → ℝ} {Lam : ℝ} {sc : ℕ → Schedule}
    {Gs : ℕ → ℕ → Spatial.CellGrid l} {ell : ℕ} {F : Finset (Site l)} {B Cbar : ℝ} (hB : 1 ≤ B)
    (hL1 : 1 ≤ Lam) (hell : 1 ≤ ell) (hT1 : 1 ≤ T 1)
    (hTd : ∀ h, 1 ≤ h → h < ell → 2 * T h ≤ T (h + 1)) (hT0 : T 0 ≤ Cbar * Lam)
    (hbig : ∀ j, 1 ≤ j → j < ell →
      (pr.Cy + 4 * (B + 1)) * (1 + √(T j)) + 1 ≤ Real.exp (T j) / 10)
    (hgood : GrowthGood pr R ω T Lam sc Gs ell) (hsurv : Survives R ω T ell F)
    (hpos : ∀ h < ell, ∀ j, ω ∈ local_act (R.leg h) j → ∀ x, 0 < local_im (R.leg h) x j ω ∧
      ((R.leg h).dat ω j).y x = local_im (R.leg h) x j ω)
    (hlog : ∀ h < ell, ∀ x, ∀ j ≤ R.ret (h + 1) - R.ret h,
      (∀ i < j, ω ∈ local_act (R.leg h) i) →
      |Real.log (local_im (R.leg h) x j ω) - Real.log (local_im (R.leg h) x 0 ω)| ≤
        B * √(T (h + 1)))
    (hent : ∀ h < ell, ∀ x z, ∀ j ≤ R.ret (h + 1) - R.ret h,
      (∀ i < j, ω ∈ local_act (R.leg h) i ∧
        local_im (R.leg h) x i ω ≤ Real.exp ((pr.Cy + 4 * (B + 1)) * (1 + √(T (h + 1)))) ∧
        local_im (R.leg h) z i ω ≤ Real.exp ((pr.Cy + 4 * (B + 1)) * (1 + √(T (h + 1))))) →
      ‖((R.leg h).dat ω j).G x z - ((R.leg h).dat ω 0).G x z‖ ≤
        B * (Real.exp ((pr.Cy + 4 * (B + 1)) * (1 + √(T (h + 1)))) * √(T (h + 1)))) :
    LocalFact (local_const pr B Cbar) Lam R ω T ell F := by
  obtain ⟨-, -, -, -, -, -, -, -, hCent, -, hCy, -, -⟩ := hpr
  obtain ⟨hLG, -, hJ, hY0, -⟩ := hgood
  set je : ℕ → ℕ := fun h => R.ret (h + 1) - R.ret h with hje
  set C := pr.Cy + 4 * (B + 1) with hC
  have hC0 : 0 < C := by linarith
  have hact : ∀ h < ell, ∀ j ≤ je h, ω ∈ local_act (R.leg h) j := fun h hh j hj =>
    ⟨(hLG h hh j hj).1, (hLG h hh j hj).2.1⟩
  have hTge : ∀ h < ell, 1 ≤ T (h + 1) := by
    intro h
    induction h with
    | zero => exact fun _ => hT1
    | succ h ih =>
      intro hh
      have := ih (by omega)
      have := hTd (h + 1) (by omega) hh
      linarith
  have hs1 : ∀ h < ell, 1 ≤ √(T (h + 1)) := fun h hh => Real.one_le_sqrt.2 (hTge h hh)
  have hsd : ∀ h, h + 1 < ell → √(T (h + 1)) ≤ 3 / 4 * √(T (h + 1 + 1)) := fun h hh => by
    have h1 := hTd (h + 1) (by omega) hh
    have h2 := hTge h (by omega)
    have h3 := hTge (h + 1) hh
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  -- the jump of the columns
  have hcol : ∀ h, h + 1 < ell → ∀ x, ∀ z ∈ F,
      ‖((R.leg (h + 1)).dat ω 0).G x z - ((R.leg h).dat ω (je h)).G x z‖ ≤
        Real.exp (-(Real.exp (T (h + 1)) / 10)) := by
    intro h hh x z hz
    have h1 := hJ (h + 1) (by omega) hh F fun a b u hab hu => by
      refine le_trans (Real.exp_le_exp.2 ?_) (hsurv (h + 1) (by omega) hh a b u hab hu)
      have := hTge h (by omega)
      linarith
    have h2 := local_column (Real.exp_pos _).le h1 x hz
    have e : gOut R ω (h + 1) = (R.leg (h + 1)).dat ω 0 := by
      simp [gOut, LegRun.datAt]
    have e' : gIn R ω (h + 1) = (R.leg h).dat ω (je h) := by
      simp [gIn, LegRun.datAt, hje]
    rw [e, e'] at h2
    exact h2
  -- the logarithms
  have hlogF : ∀ x ∈ F, ∀ h < ell, ∀ j ≤ je h,
      |Real.log (local_im (R.leg h) x j ω)| ≤ pr.Cy + 4 * (B + 1) * √(T (h + 1)) := by
    intro x hx
    refine local_chain (u := fun h j => |Real.log (local_im (R.leg h) x j ω)|) (je := je)
      (W := fun h => √(T (h + 1))) hB hs1 hsd ?_ (fun h hh j hj => ?_) fun h hh hb => ?_
    · have h1 := hY0 x
      have e : (gOut R ω 0).y x = local_im (R.leg 0) x 0 ω := by
        have := (hpos 0 (by omega) 0 (hact 0 (by omega) 0 (Nat.zero_le _)) x).2
        rw [← this]
        simp [gOut, LegRun.datAt]
      rw [e] at h1
      exact h1
    · have h1 := hlog h hh x j hj fun i hi => hact h hh i (by omega)
      have h2 := abs_sub_abs_le_abs_sub (Real.log (local_im (R.leg h) x j ω))
        (Real.log (local_im (R.leg h) x 0 ω))
      linarith
    · set yo := local_im (R.leg h) x (je h) ω with hyo
      set yn := local_im (R.leg (h + 1)) x 0 ω with hyn
      have hyo0 : 0 < yo := (hpos h (by omega) (je h) (hact h (by omega) _ le_rfl) x).1
      have hdy : |yn - yo| ≤ Real.exp (-(Real.exp (T (h + 1)) / 10)) := by
        refine le_trans ?_ (hcol h hh x x hx)
        have := Complex.abs_im_le_norm
          (((R.leg (h + 1)).dat ω 0).G x x - ((R.leg h).dat ω (je h)).G x x)
        rwa [Complex.sub_im] at this
      have hs := hs1 h (by omega)
      have hlow : Real.exp (-(C * (1 + √(T (h + 1))))) ≤ yo := by
        rw [← Real.exp_log hyo0]
        refine Real.exp_le_exp.2 ?_
        have h1 := (abs_le.1 hb).1
        have h2 : pr.Cy ≤ pr.Cy * (1 + √(T (h + 1))) :=
          le_mul_of_one_le_right (by linarith) (by linarith)
        have h3 : C * (1 + √(T (h + 1))) =
            pr.Cy * (1 + √(T (h + 1))) + 4 * (B + 1) * (1 + √(T (h + 1))) := by rw [hC]; ring
        nlinarith
      have hhalf : |yn - yo| ≤ 1 / 2 * yo := by
        refine hdy.trans ?_
        have h1 := hbig (h + 1) (by omega) hh
        calc Real.exp (-(Real.exp (T (h + 1)) / 10)) ≤
              Real.exp (-1 + -(C * (1 + √(T (h + 1))))) := Real.exp_le_exp.2 (by linarith)
          _ = Real.exp (-1) * Real.exp (-(C * (1 + √(T (h + 1))))) := Real.exp_add _ _
          _ ≤ 1 / 2 * yo := by
              refine mul_le_mul ?_ hlow (Real.exp_pos _).le (by norm_num)
              rw [Real.exp_neg, one_div]
              exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
      have h2 := (local_log_near hyo0 hhalf).2.2.2
      have h3 : yo⁻¹ * |yn - yo| ≤ 1 / 2 := by
        calc _ ≤ yo⁻¹ * (1 / 2 * yo) := mul_le_mul_of_nonneg_left hhalf (inv_pos.2 hyo0).le
          _ = 1 / 2 := by field_simp
      have h4 := abs_sub_abs_le_abs_sub (Real.log yn) (Real.log yo)
      linarith
  have hlogC : ∀ x ∈ F, ∀ h < ell, ∀ j ≤ je h,
      |Real.log (local_im (R.leg h) x j ω)| ≤ C * (1 + √(T (h + 1))) := fun x hx h hh j hj => by
    refine (hlogF x hx h hh j hj).trans ?_
    have h1 : 0 ≤ pr.Cy * √(T (h + 1)) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    rw [hC]
    linarith
  -- the entries
  set E := Real.exp (pr.Cent * (2 + |Cbar|) * Lam) with hE
  have hstart : ∀ x z, 2 ≤ E ∧ ‖((R.leg 0).dat ω 0).G x z‖ ≤ E := fun x z => by
    have h1 := (hLG 0 (by omega) 0 (Nat.zero_le _)).2.2 x x z
    have h2 : pr.Cent * (1 + T 0 + Lam) + pr.CX * (√((R.leg 0).t 0 - (R.leg 0).t 0) +
        ((R.leg 0).t 0 - (R.leg 0).t 0) * √(R.leg 0).γ) ≤ pr.Cent * (2 + |Cbar|) * Lam := by
      rw [sub_self, Real.sqrt_zero, zero_mul, add_zero, mul_zero, add_zero, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have := mul_le_mul_of_nonneg_right (le_abs_self Cbar) (by linarith : 0 ≤ Lam)
      linarith
    have h3 := h1.trans (Real.exp_le_exp.2 h2)
    exact ⟨(le_max_left _ _).trans h3, ((le_max_right _ _).trans (le_max_right _ _)).trans h3⟩
  have hentF : ∀ x ∈ F, ∀ z ∈ F, ∀ h < ell, ∀ j ≤ je h,
      ‖((R.leg h).dat ω j).G x z‖ ≤
        E + 4 * (B + 1) * (Real.exp (C * (1 + √(T (h + 1)))) * √(T (h + 1))) := by
    intro x hx z hz
    refine local_chain (u := fun h j => ‖((R.leg h).dat ω j).G x z‖) (je := je)
      (W := fun h => Real.exp (C * (1 + √(T (h + 1)))) * √(T (h + 1))) hB (fun h hh => ?_)
      (fun h hh => ?_) (hstart x z).2 (fun h hh j hj => ?_) fun h hh _ => ?_
    · have h1 : 1 ≤ Real.exp (C * (1 + √(T (h + 1)))) := Real.one_le_exp (by positivity)
      nlinarith [hs1 h hh]
    · have h1 := hsd h hh
      have h2 : √(T (h + 1)) ≤ √(T (h + 1 + 1)) := by
        linarith [Real.sqrt_nonneg (T (h + 1 + 1))]
      calc Real.exp (C * (1 + √(T (h + 1)))) * √(T (h + 1)) ≤
            Real.exp (C * (1 + √(T (h + 1 + 1)))) * (3 / 4 * √(T (h + 1 + 1))) := by gcongr
        _ = _ := by ring
    · have hyb : ∀ a ∈ F, ∀ i < j, local_im (R.leg h) a i ω ≤ Real.exp (C * (1 + √(T (h + 1)))) :=
        fun a ha i hi => by
          have h0 := (hpos h hh i (hact h hh i (by omega)) a).1
          rw [← Real.exp_log h0]
          exact Real.exp_le_exp.2 ((le_abs_self _).trans (hlogC a ha h hh i (by omega)))
      have h1 := hent h hh x z j hj fun i hi =>
        ⟨hact h hh i (by omega), hyb x hx i hi, hyb z hz i hi⟩
      have h2 := norm_sub_norm_le (((R.leg h).dat ω j).G x z) (((R.leg h).dat ω 0).G x z)
      linarith
    · have h1 := hcol h hh x z hz
      have h2 := norm_sub_norm_le (((R.leg (h + 1)).dat ω 0).G x z)
        (((R.leg h).dat ω (je h)).G x z)
      have h3 : Real.exp (-(Real.exp (T (h + 1)) / 10)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by linarith [Real.exp_pos (T (h + 1))])
      linarith
  intro h hh j hj1 hj2 x hx
  have hjj : j - R.ret h ≤ je h := Nat.sub_le_sub_right hj2 _
  have hs := hs1 h hh
  have hCc : 0 ≤ pr.Cent * (2 + |Cbar|) := by positivity
  refine ⟨?_, fun z hz => ?_⟩
  · change |Real.log (((R.leg h).dat ω (j - R.ret h)).y x)| ≤ _
    rw [(hpos h hh _ (hact h hh _ hjj) x).2]
    refine (hlogC x hx h hh _ hjj).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    rw [local_const, ← hC]
    linarith
  · change Real.log (2 + ‖((R.leg h).dat ω (j - R.ret h)).G x z‖) ≤ _
    have h1 := hentF x hx z hz h hh _ hjj
    have h2 := (hstart x z).1
    set Y := Real.exp (C * (1 + √(T (h + 1)))) with hY
    have hY1 : 1 ≤ Y := Real.one_le_exp (by positivity)
    have hw : 1 + 4 * (B + 1) * √(T (h + 1)) ≤ Real.exp (4 * (B + 1) * √(T (h + 1))) := by
      linarith [Real.add_one_le_exp (4 * (B + 1) * √(T (h + 1)))]
    have h3 : 2 + ‖((R.leg h).dat ω (j - R.ret h)).G x z‖ ≤
        Real.exp Lam * E * (Y * Real.exp (4 * (B + 1) * √(T (h + 1)))) := by
      have hw0 : 0 ≤ 4 * (B + 1) * √(T (h + 1)) := by positivity
      have h2e : 2 ≤ Real.exp Lam := by linarith [Real.add_one_le_exp Lam]
      calc 2 + ‖((R.leg h).dat ω (j - R.ret h)).G x z‖
          ≤ 2 * E + 4 * (B + 1) * √(T (h + 1)) * Y := by linarith
        _ ≤ 2 * E * (Y * (1 + 4 * (B + 1) * √(T (h + 1)))) := by
            have h4 : 0 ≤ 4 * (B + 1) * √(T (h + 1)) * Y := mul_nonneg hw0 (by linarith)
            nlinarith
        _ ≤ _ := by gcongr
    refine (Real.log_le_log (by positivity) h3).trans ?_
    rw [hE, hY, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.log_exp, local_const, ← hC]
    have h5 : C ≤ C * Lam := le_mul_of_one_le_right hC0.le hL1
    have h6 : 0 ≤ pr.Cent * (2 + |Cbar|) * √(T (h + 1)) := mul_nonneg hCc (by linarith)
    have h7 : 4 * (B + 1) * √(T (h + 1)) ≤ C * √(T (h + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith

/-- The union over the legs, the sites and the pairs of sites. -/
private theorem local_union {V D e L : ℝ} (hV : 1 ≤ V) (hD : 0 < D) (hL : L ≤ 1 + Real.log V)
    (he0 : 0 ≤ e) (he : e ≤ Real.exp (-((D + 5) * (1 + Real.log V)))) :
    L * (V * (2 * e) + V ^ 2 * (4 * e)) ≤ V ^ (-D) := by
  have hV0 : 0 < V := by linarith
  have hlog : 0 ≤ Real.log V := Real.log_nonneg hV
  have hLV : L ≤ V := by linarith [Real.log_le_sub_one_of_pos hV0]
  have h1 : V * (2 * e) + V ^ 2 * (4 * e) ≤ 6 * V ^ 2 * e := by
    have : V * e ≤ V ^ 2 * e := mul_le_mul_of_nonneg_right (by nlinarith) he0
    linarith
  have h6 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
  calc L * (V * (2 * e) + V ^ 2 * (4 * e)) ≤ V * (6 * V ^ 2 * e) := by gcongr
    _ = 6 * V ^ 3 * e := by ring
    _ ≤ Real.exp 5 * Real.exp (Real.log V * 3) *
          Real.exp (-((D + 5) * (1 + Real.log V))) := by
        have h3 : V ^ 3 = Real.exp (Real.log V * 3) := by
          rw [Real.exp_mul, Real.exp_log hV0]
          norm_cast
        rw [← h3]
        gcongr
    _ = Real.exp (5 + Real.log V * 3 + -((D + 5) * (1 + Real.log V))) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (Real.log V * -D) := Real.exp_le_exp.2 (by nlinarith)
    _ = V ^ (-D) := by rw [Real.rpow_def_of_pos hV0]

/-- The times of a schedule before `T_ℓ` are large once `ε` is small. -/
private theorem local_large {C Rs Cbar ε cvol K p M C1 : ℝ} {T : ℕ → ℝ} {ell : ℕ} (hC : 0 ≤ C)
    (hC1 : 2 ≤ C1) (hRs : 2 ≤ Rs) (hM : 1 ≤ Real.log M)
    (hε : ε = 2 / ((40 * C + 20) * (|Cbar| + 1)))
    (h : GrowthSched C1 Rs Cbar ε cvol K p M T ell) :
    ∀ j, 1 ≤ j → j ≤ ell → C * (1 + √(T j)) + 1 ≤ Real.exp (T j) / 10 := by
  have hle := sched_log_le hC1 hRs hM h
  obtain ⟨h3, -, hT2, hr, -, hS2, -⟩ := h
  have ha := abs_nonneg Cbar
  have hT2l := hle 2 (by norm_num) (by omega)
  have h1 := hr 2 (by norm_num) (by omega)
  have h2 := (hS2 2 le_rfl (by omega)).2
  have h4 : 2 * T 2 ≤ ε * T 2 ^ 2 := by nlinarith
  have hT2p : 0 < T 2 := by linarith
  have h5 : 2 ≤ ε * T 2 := by nlinarith
  have hden : 0 < (40 * C + 20) * (|Cbar| + 1) := by positivity
  have h6 : (40 * C + 20) * (|Cbar| + 1) ≤ T 2 := by
    rw [hε, div_mul_eq_mul_div, le_div_iff₀ hden] at h5
    linarith
  have h7 : T 2 ≤ (|Cbar| + 1) * Real.log M :=
    hT2.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cbar]) (by linarith))
  have h8 : 40 * C + 20 ≤ Real.log M := by
    have h9 : (|Cbar| + 1) * (40 * C + 20) ≤ (|Cbar| + 1) * Real.log M := by linarith
    exact le_of_mul_le_mul_left h9 (by linarith)
  intro j hj hjl
  have h9 : 40 * C + 20 ≤ T j := h8.trans (hle j hj hjl)
  have h10 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ T j by linarith)
  have h11 : √(T j) ≤ T j := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h12 : C * (1 + √(T j)) ≤ C * (2 * T j) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  nlinarith

/-- (32.6): entries along a surviving patch. -/
theorem growth_local (pr : GrowPar) (hpr : pr.OK) (C1 Rs Cbar A : ℝ) (hC1 : 2 ≤ C1)
    (hRs : 2 ≤ Rs) (hA : 0 ≤ A) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ D : ℝ, 0 < D → ∃ ε cvol : ℝ, 0 < ε ∧ 0 < cvol ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng M : ℝ) (T : ℕ → ℝ) (sc : ℕ → Schedule) (Gs : ℕ → ℕ → Spatial.CellGrid l) (ell : ℕ)
      (F : GridSpace (Site l) n Ωs → Finset (Site l)) (w : GridSpace (Site l) n Ωs → Site l → ℝ),
      GrowthRun pr C1 Rs Cbar ε cvol AF N0 D R Ng M T sc ell → WarmMeas R F w →
      gridMeasure P {ω | GrowthGood pr R ω T (Real.log M) sc Gs ell ∧ ((F ω).card : ℝ) ≤ M ^ A ∧
        Survives R ω T ell (F ω) ∧ ¬ LocalFact C0 (Real.log M) R ω T ell (F ω)} ≤
        ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) := by
  classical
  have hgp : 0 < pr.gp.q ∧ pr.gp.q < 1 ∧ 1 ≤ pr.gp.J ∧ 1 ≤ pr.gp.Ac := by
    obtain ⟨h1, h2, h3, -⟩ := hpr
    exact ⟨by rw [h1]; norm_num, by rw [h1]; norm_num, h2, h3⟩
  have hCent : 1 ≤ pr.Cent := hpr.2.2.2.2.2.2.2.2.1
  have hCy : 1 ≤ pr.Cy := hpr.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨B, hB, AF1, HL⟩ := local_leg pr.gp hgp pr.aH
  have hB0 : 0 < B := by linarith
  set C := pr.Cy + 4 * (B + 1) with hC
  have hC0 : 0 < C := by linarith
  refine ⟨local_const pr B Cbar, ?_, fun D hD => ?_⟩
  · have : 0 ≤ pr.Cent * (2 + |Cbar|) := by positivity
    rw [local_const]
    linarith
  refine ⟨2 / ((40 * C + 20) * (|Cbar| + 1)), 1 / (B * (D + 5)), by positivity, by positivity,
    max AF1 D, fun AF hAF => ?_⟩
  obtain ⟨N0, HL⟩ := HL AF ((le_max_left _ _).trans hAF)
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ R Ng M T sc Gs ell F w hrun _
  obtain ⟨⟨hOK, hRH, hTt, hretn, -, hMR⟩, hsch⟩ := hrun
  obtain ⟨hmono, hk0, hsame, -⟩ := hOK
  have hL1 : 1 ≤ Real.log M := hMR.1
  have hlarge := local_large hC0.le hC1 hRs hL1 rfl hsch
  have hle := sched_log_le hC1 hRs hL1 hsch
  have hγ0 : 0 < (R.leg 0).γ := (hRH 0).2.2.2.2.1.1
  obtain ⟨hell3, hT1, hT2, hr, -, -, hTK, hTp, hpK⟩ := hsch
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hret : Monotone R.ret := hmono.monotone
  have hTm : Monotone T := fun a b hab => by
    rw [hTt a, hTt b]
    exact chain_time_mono _ (hret hab)
  have hT0 : ∀ j, 0 ≤ T j := fun j => by rw [hTt j]; exact chain_time_nonneg _ _
  have hTd : ∀ h, 1 ≤ h → h < ell → 2 * T h ≤ T (h + 1) := fun h h1 h2 =>
    (mul_le_mul_of_nonneg_right hRs (hT0 h)).trans (hr h h1 h2)
  have hTell : ∀ j, 1 ≤ j → j ≤ ell → (j : ℝ) ≤ T j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; push_cast; nlinarith
    | succ j hj ih =>
      intro hjl
      have h1 := ih (by omega)
      have h2 := hTd j hj (by omega)
      have h3 : (1 : ℝ) ≤ j := by exact_mod_cast hj
      push_cast
      linarith
  -- the leg estimates
  have hje : ∀ h, R.ret h + (R.ret (h + 1) - R.ret h) = R.ret (h + 1) := fun h =>
    Nat.add_sub_cancel' (hret (Nat.le_succ h))
  have hRH0 : ∀ h, RunHyps (R.leg h) pr.gp pr.aH Ng N0 AF 0 := fun h => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hRH h
    have hDA : D ≤ AF := (le_max_right _ _).trans hAF
    exact ⟨a1, a2, a3, a4, chain_sizes a5 a5.2.2.2.1 (by linarith) 0 (by linarith), a6, a7⟩
  have hleg := fun (h : ℕ) (hh : h < ell) =>
    HL l n Ωs P (R.leg h) Ng (R.ret (h + 1) - R.ret h) (T (h + 1)) (hRH0 h)
      (hL1.trans (hle (h + 1) (by omega) hh))
      (by rw [(hsame h).2.1]; exact (hTm (by omega : h + 1 ≤ ell)).trans hTK)
      (by
        have e1 : (R.leg h).t (R.ret (h + 1) - R.ret h) = T (h + 1) := by
          rw [Run.t, hk0, (hsame h).2.2.2.1, hje, hTt]
        have e0 : (R.leg h).t 0 = T h := by
          rw [Run.t, hk0, (hsame h).2.2.2.1, add_zero, hTt]
        rw [e1, e0]
        linarith [hT0 h])
  set e := Real.exp (-(1 / (B * (R.leg 0).γ))) with he
  set Y : ℕ → ℝ := fun h => Real.exp (C * (1 + √(T (h + 1)))) with hY
  -- the exceptional events
  set Ba : ℕ → Site l → Set (GridSpace (Site l) n Ωs) := fun h x =>
    {ω | ∃ j ≤ R.ret (h + 1) - R.ret h, (∀ i < j, ω ∈ local_act (R.leg h) i) ∧
      B * √(T (h + 1)) ≤ |Real.log (local_im (R.leg h) x j ω) -
        Real.log (local_im (R.leg h) x 0 ω)|} with hBa
  set Bb : ℕ → Site l × Site l → Set (GridSpace (Site l) n Ωs) := fun h q =>
    {ω | ∃ j ≤ R.ret (h + 1) - R.ret h, (∀ i < j, ω ∈ local_act (R.leg h) i ∧
      local_im (R.leg h) q.1 i ω ≤ Y h ∧ local_im (R.leg h) q.2 i ω ≤ Y h) ∧
      B * (Y h * √(T (h + 1))) ≤
        ‖((R.leg h).dat ω j).G q.1 q.2 - ((R.leg h).dat ω 0).G q.1 q.2‖} with hBb
  have hsub : {ω | GrowthGood pr R ω T (Real.log M) sc Gs ell ∧ ((F ω).card : ℝ) ≤ M ^ A ∧
      Survives R ω T ell (F ω) ∧ ¬ LocalFact (local_const pr B Cbar) (Real.log M) R ω T ell (F ω)} ⊆
      ⋃ h ∈ Finset.range ell,
        ((⋃ x ∈ Finset.univ, Ba h x) ∪ ⋃ q ∈ Finset.univ, Bb h q) := by
    rintro ω ⟨hgood, -, hsurv, hnot⟩
    by_contra hout
    simp only [Set.mem_iUnion, Finset.mem_range, Finset.mem_univ, Set.mem_union, exists_prop,
      true_and, not_exists, not_and, not_or] at hout
    refine hnot (local_fact hpr hB hL1 (by omega) ?_ hTd ?_ (fun j hj hjl => hlarge j hj hjl.le)
      hgood hsurv (fun h hh j hω x => (hleg h hh).1 j ω hω x) (fun h hh x j hj hA => ?_)
      fun h hh x z j hj hA => ?_)
    · exact hL1.trans (hle 1 le_rfl (by omega))
    · exact (hTm (by omega : 0 ≤ 2)).trans hT2
    · by_contra hcon
      exact (hout h hh).1 x ⟨j, hj, hA, (not_le.1 hcon).le⟩
    · by_contra hcon
      exact (hout h hh).2 (x, z) ⟨j, hj, hA, (not_le.1 hcon).le⟩
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp [Fintype.card_prod, ZMod.card, sq]
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  have hreal : (gridMeasure P).real {ω | GrowthGood pr R ω T (Real.log M) sc Gs ell ∧
      ((F ω).card : ℝ) ≤ M ^ A ∧ Survives R ω T ell (F ω) ∧
      ¬ LocalFact (local_const pr B Cbar) (Real.log M) R ω T ell (F ω)} ≤
      ell * ((l : ℝ) ^ 2 * (2 * e) + ((l : ℝ) ^ 2) ^ 2 * (4 * e)) := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => (l : ℝ) ^ 2 * (2 * e) + ((l : ℝ) ^ 2) ^ 2 * (4 * e))
      fun h hh => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    obtain ⟨-, ha, hb⟩ := hleg h (Finset.mem_range.1 hh)
    rw [(hsame h).2.1] at ha hb
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · refine (measureReal_biUnion_finset_le _ _).trans
        ((Finset.sum_le_sum fun x _ => ha x).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    · refine (measureReal_biUnion_finset_le _ _).trans
        ((Finset.sum_le_sum fun q _ => hb q.1 q.2 (Y h) (Real.one_le_exp (by positivity))).trans_eq
          ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul,
        hcard, sq ((l : ℝ) ^ 2)]
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal (hreal.trans (local_union hV1 hD ?_ (Real.exp_pos _).le ?_))
  · have h1 := hTell ell (by omega) le_rfl
    have h2 : 0 ≤ pVol l := by
      have := hT0 ell
      linarith
    change (ell : ℝ) ≤ pVol l
    linarith
  · refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h1 : pVol l * (B * (D + 5)) ≤ 1 / (R.leg 0).γ := by
      have h2 : 1 / (B * (D + 5)) * (1 / (R.leg 0).γ) = 1 / (R.leg 0).γ / (B * (D + 5)) := by
        ring
      rw [h2, le_div_iff₀ (by positivity)] at hpK
      exact hpK
    change (D + 5) * pVol l ≤ _
    have h3 : 1 / (B * (R.leg 0).γ) = 1 / (R.leg 0).γ / B := by
      rw [div_div, mul_comm]
    rw [h3, le_div_iff₀ hB0]
    linarith

end Anderson2D.Growth
