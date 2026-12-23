module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Exponential moments and a maximal Freedman inequality

The exponential moment of a linear-plus-centered-quadratic function of a standard Gaussian
vector, and the two-sided maximal inequality for an adapted sequence whose increments have
conditional exponential moments of sub-gamma type: the discrete replacements of the continuous
martingale bounds of §6.1.2 on the grid.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace Anderson2D.Grid

/-- If `W` is a bounded nonnegative function measurable for `m` and the conditional expectation of
`f` given `m` is at most `κ`, then `E[W f] ≤ κ E[W]`. -/
private theorem freedman_integral_mul_le_of_condExp_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {W f : Ω → ℝ}
    {R κ : ℝ} (hWm : StronglyMeasurable[m] W) (hW0 : ∀ ω, 0 ≤ W ω) (hWR : ∀ ω, W ω ≤ R)
    (hf : Integrable f P) (hκ : P[f | m] ≤ᵐ[P] fun _ => κ) :
    Integrable (fun ω => W ω * f ω) P ∧ ∫ ω, W ω * f ω ∂P ≤ κ * ∫ ω, W ω ∂P := by
  have hWb : ∀ᵐ ω ∂P, ‖W ω‖ ≤ R := ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (hW0 ω)]; exact hWR ω
  have hWint : Integrable W P := Integrable.of_bound (hWm.mono hm).aestronglyMeasurable R hWb
  have hprod : Integrable (fun ω => W ω * f ω) P :=
    hf.bdd_mul (hWm.mono hm).aestronglyMeasurable hWb
  refine ⟨hprod, ?_⟩
  have h1 : P[W * f | m] =ᵐ[P] W * P[f | m] :=
    condExp_mul_of_stronglyMeasurable_left hWm hprod hf
  have h2 : ∫ ω, W ω * f ω ∂P = ∫ ω, (W * P[f | m]) ω ∂P := by
    have := integral_condExp hm (f := W * f) (μ := P)
    rw [integral_congr_ae h1] at this
    simpa using this.symm
  have hcint : Integrable (fun ω => W ω * P[f | m] ω) P :=
    (integrable_condExp (m := m) (f := f)).bdd_mul (hWm.mono hm).aestronglyMeasurable hWb
  rw [h2]
  calc ∫ ω, (W * P[f | m]) ω ∂P ≤ ∫ ω, κ * W ω ∂P := by
        refine integral_mono_ae hcint (hWint.const_mul κ) ?_
        filter_upwards [hκ] with ω hω
        simp only [Pi.mul_apply]
        nlinarith [hW0 ω]
    _ = κ * ∫ ω, W ω ∂P := integral_const_mul _ _


/-- A nonnegative adapted process that starts with mean at most `1` and does not increase in mean
on events of the past on which it is below `lam` stays below `lam` up to time `K`, except with
probability at most `1/lam`. -/
private theorem freedman_maximal_of_stepwise {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (K : ℕ) (hM : Adapted 𝓕 M)
    (hM1 : ∫⁻ ω, ENNReal.ofReal (M 0 ω) ∂P ≤ 1) {lam : ℝ}
    (hstep : ∀ n < K, ∀ A : Set Ω, MeasurableSet[𝓕 n] A → A ⊆ {ω | M n ω < lam} →
      ∫⁻ ω in A, ENNReal.ofReal (M (n + 1) ω) ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (M n ω) ∂P) :
    ENNReal.ofReal lam * P {ω | ∃ j ≤ K, lam ≤ M j ω} ≤ 1 := by
  have hMmeas : ∀ n, Measurable (M n) := fun n => (hM n).mono (𝓕.le n) le_rfl
  have hBm : ∀ n, MeasurableSet[𝓕 n] {ω | ∀ j < n, M j ω < lam} := by
    intro n
    have : {ω | ∀ j < n, M j ω < lam} = ⋂ j ∈ Finset.range n, {ω | M j ω < lam} := by
      ext ω; simp
    rw [this]
    refine Finset.measurableSet_biInter _ fun j hj => ?_
    have hj' : j ≤ n := (Finset.mem_range.1 hj).le
    exact 𝓕.mono hj' _ ((hM j) measurableSet_Iio)
  have hBm' : ∀ n, MeasurableSet {ω | ∀ j < n, M j ω < lam} := fun n => 𝓕.le n _ (hBm n)
  have hDm : ∀ n, MeasurableSet {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω} := fun n =>
    (hBm' n).inter (measurableSet_le measurable_const (hMmeas n))
  have hsplit : ∀ n, {ω | ∃ j < n + 1, lam ≤ M j ω} = {ω | ∃ j < n, lam ≤ M j ω}
      ∪ {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω} := by
    intro n
    ext ω
    constructor
    · rintro ⟨j, hj, hl⟩
      by_cases h : ∃ j < n, lam ≤ M j ω
      · exact Or.inl h
      · right
        refine ⟨fun i hi => not_le.1 fun hle => h ⟨i, hi, hle⟩, ?_⟩
        have : j = n := by
          by_contra hne
          exact h ⟨j, by omega, hl⟩
        exact this ▸ hl
    · rintro (⟨j, hj, hl⟩ | ⟨_, hl⟩)
      · exact ⟨j, by omega, hl⟩
      · exact ⟨n, by omega, hl⟩
  have hdisj : ∀ n, Disjoint {ω | ∃ j < n, lam ≤ M j ω}
      {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω} := by
    intro n
    rw [Set.disjoint_left]
    rintro ω ⟨j, hj, hl⟩ ⟨h, _⟩
    exact absurd (h j hj) (not_lt.2 hl)
  have hMarkov : ∀ n, ENNReal.ofReal lam * P {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω}
      ≤ ∫⁻ ω in {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω}, ENNReal.ofReal (M n ω) ∂P := by
    intro n
    calc _ = ∫⁻ ω in {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω}, ENNReal.ofReal lam ∂P := by
          rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' (hDm n) fun ω hω => ENNReal.ofReal_le_ofReal hω.2
  -- invariant
  have key : ∀ n ≤ K, ∫⁻ ω in {ω | ∀ j < n, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P
      + ENNReal.ofReal lam * P {ω | ∃ j < n, lam ≤ M j ω} ≤ 1 := by
    intro n
    induction n with
    | zero => intro _; simpa using hM1
    | succ n ih =>
      intro hn
      have ih' := ih (Nat.le_of_succ_le hn)
      have hB'eq : {ω | ∀ j < n + 1, M j ω < lam}
          = {ω | ∀ j < n, M j ω < lam} ∩ {ω | M n ω < lam} := by
        ext ω
        constructor
        · intro h; exact ⟨fun j hj => h j (by omega), h n (by omega)⟩
        · rintro ⟨h1, h2⟩ j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          exacts [h1 j hj, h2]
      have hBeq : {ω | ∀ j < n, M j ω < lam} = {ω | ∀ j < n + 1, M j ω < lam}
          ∪ {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω} := by
        ext ω
        constructor
        · intro h
          by_cases h2 : M n ω < lam
          · left; rw [hB'eq]; exact ⟨h, h2⟩
          · exact Or.inr ⟨h, not_lt.1 h2⟩
        · rintro (h | ⟨h, _⟩)
          · rw [hB'eq] at h; exact h.1
          · exact h
      have hdisj' : Disjoint {ω | ∀ j < n + 1, M j ω < lam}
          {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω} := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        exact absurd h2.2 (not_le.2 (h1 n (Nat.lt_succ_self n)))
      have h1 : ∫⁻ ω in {ω | ∀ j < n + 1, M j ω < lam}, ENNReal.ofReal (M (n + 1) ω) ∂P
          ≤ ∫⁻ ω in {ω | ∀ j < n + 1, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P := by
        refine hstep n (Nat.lt_of_succ_le hn) _ ?_ ?_
        · rw [hB'eq]
          exact (hBm n).inter ((hM n) measurableSet_Iio)
        · intro ω hω; exact hω n (Nat.lt_succ_self n)
      have h2 : ∫⁻ ω in {ω | ∀ j < n, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P
          = ∫⁻ ω in {ω | ∀ j < n + 1, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P
            + ∫⁻ ω in {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω}, ENNReal.ofReal (M n ω) ∂P := by
        conv_lhs => rw [hBeq]
        rw [lintegral_union (hDm n) hdisj']
      have h4 := measure_union (μ := P) (hdisj n) (hDm n)
      rw [← hsplit n] at h4
      calc ∫⁻ ω in {ω | ∀ j < n + 1, M j ω < lam}, ENNReal.ofReal (M (n + 1) ω) ∂P
            + ENNReal.ofReal lam * P {ω | ∃ j < n + 1, lam ≤ M j ω}
          ≤ ∫⁻ ω in {ω | ∀ j < n + 1, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P
            + (ENNReal.ofReal lam * P {ω | ∃ j < n, lam ≤ M j ω}
              + ∫⁻ ω in {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω}, ENNReal.ofReal (M n ω) ∂P) := by
            rw [h4, mul_add]
            gcongr
            exact hMarkov n
        _ = ∫⁻ ω in {ω | ∀ j < n, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P
            + ENNReal.ofReal lam * P {ω | ∃ j < n, lam ≤ M j ω} := by
            rw [h2]; ring
        _ ≤ 1 := ih'
  -- the last step
  have hset : {ω | ∃ j ≤ K, lam ≤ M j ω} = {ω | ∃ j < K + 1, lam ≤ M j ω} := by
    ext ω; simp only [Nat.lt_succ_iff]
  have h4 := measure_union (μ := P) (hdisj K) (hDm K)
  rw [← hsplit K] at h4
  have h5 : ∫⁻ ω in {ω | (∀ j < K, M j ω < lam) ∧ lam ≤ M K ω}, ENNReal.ofReal (M K ω) ∂P
      ≤ ∫⁻ ω in {ω | ∀ j < K, M j ω < lam}, ENNReal.ofReal (M K ω) ∂P :=
    lintegral_mono_set fun ω hω => hω.1
  calc ENNReal.ofReal lam * P {ω | ∃ j ≤ K, lam ≤ M j ω}
      = ENNReal.ofReal lam * P {ω | ∃ j < K, lam ≤ M j ω}
        + ENNReal.ofReal lam * P {ω | (∀ j < K, M j ω < lam) ∧ lam ≤ M K ω} := by
        rw [hset, h4, mul_add]
    _ ≤ ENNReal.ofReal lam * P {ω | ∃ j < K, lam ≤ M j ω}
        + ∫⁻ ω in {ω | ∀ j < K, M j ω < lam}, ENNReal.ofReal (M K ω) ∂P := by
        gcongr; exact (hMarkov K).trans h5
    _ ≤ 1 := by rw [add_comm]; exact key K le_rfl


/-- One-sided maximal bound for an adapted sequence whose increments have conditional exponential
moments of sub-gamma type, for a fixed positive `t` with `2 t b < 1`. -/
private theorem freedman_one_sided {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (𝓕 : Filtration ℕ mΩ) (Y : ℕ → Ω → ℝ) (c : ℕ → ℝ) (b : ℝ)
    (K : ℕ) (hY : Adapted 𝓕 Y) (hY0 : ∀ ω, Y 0 ω = 0) (hc : ∀ j, 0 ≤ c j)
    (hint : ∀ j < K, ∀ t : ℝ, |t| * (2 * b) < 1 →
      Integrable (fun ω => Real.exp (t * (Y (j + 1) ω - Y j ω))) P)
    (hmgf : ∀ j < K, ∀ t : ℝ, |t| * (2 * b) < 1 →
      P[fun ω => Real.exp (t * (Y (j + 1) ω - Y j ω)) | 𝓕 j] ≤ᵐ[P]
        fun _ => Real.exp (t ^ 2 * c j / (2 * (1 - 2 * |t| * b))))
    (x : ℝ) {t : ℝ} (ht0 : 0 < t) (ht : |t| * (2 * b) < 1) :
    P.real {ω | ∃ j ≤ K, x ≤ Y j ω} ≤
      Real.exp (-(t * x) + t ^ 2 * (∑ j ∈ Finset.range K, c j) / (2 * (1 - 2 * |t| * b))) := by
  set a : ℝ := t ^ 2 / (2 * (1 - 2 * |t| * b)) with ha_def
  have hden : 0 < 1 - 2 * |t| * b := by nlinarith
  have ha : 0 ≤ a := by positivity
  set C : ℝ := ∑ j ∈ Finset.range K, c j with hC
  set M : ℕ → Ω → ℝ := fun n ω => Real.exp (t * Y n ω - a * ∑ i ∈ Finset.range n, c i) with hM_def
  set lam : ℝ := Real.exp (t * x - a * C) with hlam
  have hMad : Adapted 𝓕 M := fun n => by
    refine Real.measurable_exp.comp ?_
    exact ((hY n).const_mul t).sub_const _
  have hstep : ∀ n < K, ∀ A : Set Ω, MeasurableSet[𝓕 n] A → A ⊆ {ω | M n ω < lam} →
      ∫⁻ ω in A, ENNReal.ofReal (M (n + 1) ω) ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (M n ω) ∂P := by
    intro n hn A hA hAlam
    set W : Ω → ℝ := A.indicator (M n) with hW
    have hWm : StronglyMeasurable[𝓕 n] W := (Measurable.indicator (hMad n) hA).stronglyMeasurable
    have hW0 : ∀ ω, 0 ≤ W ω := fun ω => by
      by_cases h : ω ∈ A
      · simp only [hW, Set.indicator_of_mem h]; exact (Real.exp_pos _).le
      · simp [hW, Set.indicator_of_notMem h]
    have hWR : ∀ ω, W ω ≤ lam := fun ω => by
      by_cases h : ω ∈ A
      · simp only [hW, Set.indicator_of_mem h]; exact (hAlam h).le
      · simp only [hW, Set.indicator_of_notMem h]; exact (Real.exp_pos _).le
    have hκ : P[fun ω => Real.exp (t * (Y (n + 1) ω - Y n ω)) | 𝓕 n] ≤ᵐ[P]
        fun _ => Real.exp (a * c n) := by
      have := hmgf n hn t ht
      have e : t ^ 2 * c n / (2 * (1 - 2 * |t| * b)) = a * c n := by
        rw [ha_def]; ring
      rwa [e] at this
    obtain ⟨hprod, hle⟩ :=
      freedman_integral_mul_le_of_condExp_le (𝓕.le n) hWm hW0 hWR (hint n hn t ht) hκ
    have hG1 : A.indicator (M (n + 1)) = fun ω => Real.exp (-(a * c n)) *
        (W ω * Real.exp (t * (Y (n + 1) ω - Y n ω))) := by
      funext ω
      by_cases h : ω ∈ A
      · simp only [hW, Set.indicator_of_mem h, hM_def, Finset.sum_range_succ]
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      · simp [hW, Set.indicator_of_notMem h]
    have hG1int : Integrable (A.indicator (M (n + 1))) P := by
      rw [hG1]; exact hprod.const_mul _
    have hWint : Integrable W P := Integrable.of_bound (hWm.mono (𝓕.le n)).aestronglyMeasurable
      lam (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hW0 ω)]; exact hWR ω)
    have hAm : MeasurableSet A := 𝓕.le n _ hA
    have e1 : ∀ m : ℕ, ∫⁻ ω in A, ENNReal.ofReal (M m ω) ∂P
        = ∫⁻ ω, ENNReal.ofReal (A.indicator (M m) ω) ∂P := by
      intro m
      rw [← lintegral_indicator hAm]
      congr 1; ext ω
      by_cases h : ω ∈ A <;> simp [Set.indicator, h]
    rw [e1, e1, ← ofReal_integral_eq_lintegral_ofReal hG1int
      (ae_of_all _ fun ω => by
        by_cases h : ω ∈ A
        · simp only [Set.indicator_of_mem h]; exact (Real.exp_pos _).le
        · simp [Set.indicator_of_notMem h]),
      ← ofReal_integral_eq_lintegral_ofReal hWint (ae_of_all _ hW0)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hG1, integral_const_mul]
    calc Real.exp (-(a * c n)) * ∫ ω, W ω * Real.exp (t * (Y (n + 1) ω - Y n ω)) ∂P
        ≤ Real.exp (-(a * c n)) * (Real.exp (a * c n) * ∫ ω, W ω ∂P) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = ∫ ω, W ω ∂P := by
          rw [← mul_assoc, ← Real.exp_add]; simp
  have hM1 : ∫⁻ ω, ENNReal.ofReal (M 0 ω) ∂P ≤ 1 := by
    simp [hM_def, hY0]
  have hmax := freedman_maximal_of_stepwise (P := P) K hMad hM1 hstep
  set S' : Set Ω := {ω | ∃ j ≤ K, lam ≤ M j ω} with hS'
  have hsub : {ω | ∃ j ≤ K, x ≤ Y j ω} ⊆ S' := by
    rintro ω ⟨j, hj, hx⟩
    refine ⟨j, hj, Real.exp_le_exp.2 ?_⟩
    have hsum : ∑ i ∈ Finset.range j, c i ≤ C :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun i _ _ => hc i
    nlinarith [mul_le_mul_of_nonneg_left hx ht0.le, mul_le_mul_of_nonneg_left hsum ha]
  have hlam_pos : 0 < lam := Real.exp_pos _
  have h1 : lam * (P S').toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hmax
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam_pos.le, ENNReal.toReal_one] at this
  have h2 : P.real {ω | ∃ j ≤ K, x ≤ Y j ω} ≤ (P S').toReal :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
  have h3 : (P S').toReal ≤ 1 / lam := by
    rw [le_div_iff₀ hlam_pos]; linarith
  refine h2.trans (h3.trans (le_of_eq ?_))
  rw [hlam, one_div, ← Real.exp_neg]
  congr 1
  rw [hC, ha_def]; ring

/-- The one-sided Bernstein bound with the optimal choice of `t`. -/
private theorem freedman_one_sided_opt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (𝓕 : Filtration ℕ mΩ) (Y : ℕ → Ω → ℝ) (c : ℕ → ℝ) (b : ℝ)
    (K : ℕ) (hY : Adapted 𝓕 Y) (hY0 : ∀ ω, Y 0 ω = 0) (hb : 0 ≤ b) (hc : ∀ j, 0 ≤ c j)
    (hint : ∀ j < K, ∀ t : ℝ, |t| * (2 * b) < 1 →
      Integrable (fun ω => Real.exp (t * (Y (j + 1) ω - Y j ω))) P)
    (hmgf : ∀ j < K, ∀ t : ℝ, |t| * (2 * b) < 1 →
      P[fun ω => Real.exp (t * (Y (j + 1) ω - Y j ω)) | 𝓕 j] ≤ᵐ[P]
        fun _ => Real.exp (t ^ 2 * c j / (2 * (1 - 2 * |t| * b))))
    (x : ℝ) (hx : 0 ≤ x) :
    P.real {ω | ∃ j ≤ K, x ≤ Y j ω} ≤
      Real.exp (-x ^ 2 / (2 * ((∑ j ∈ Finset.range K, c j) + 2 * b * x))) := by
  set C : ℝ := ∑ j ∈ Finset.range K, c j with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => hc j
  have hone : P.real {ω | ∃ j ≤ K, x ≤ Y j ω} ≤ 1 := measureReal_le_one
  rcases hx.eq_or_lt with rfl | hxpos
  · simp
  have hD0 : 0 ≤ C + 2 * b * x := by positivity
  rcases hD0.eq_or_lt with hD | hD
  · rw [← hD]; simp
  rcases hC0.eq_or_lt with hC' | hC'
  · -- `C = 0`, so `b > 0`
    have hbpos : 0 < b := by
      rcases hb.eq_or_lt with rfl | h
      · rw [← hC'] at hD; simp at hD
      · exact h
    have ht0 : (0 : ℝ) < 1 / (4 * b) := by positivity
    have ht : |1 / (4 * b)| * (2 * b) < 1 := by
      rw [abs_of_pos ht0]; field_simp; norm_num
    refine (freedman_one_sided 𝓕 Y c b K hY hY0 hc hint hmgf x ht0 ht).trans (le_of_eq ?_)
    rw [← hC, ← hC']
    congr 1
    rw [abs_of_pos ht0]
    field_simp
    ring
  · set D : ℝ := C + 2 * b * x with hDdef
    have ht0 : 0 < x / D := by positivity
    have hlt : 2 * b * x < D := by rw [hDdef]; linarith
    have ht : |x / D| * (2 * b) < 1 := by
      rw [abs_of_pos ht0, div_mul_eq_mul_div, div_lt_one hD]; nlinarith
    refine (freedman_one_sided 𝓕 Y c b K hY hY0 hc hint hmgf x ht0 ht).trans (le_of_eq ?_)
    congr 1
    rw [abs_of_pos ht0]
    have hCD : 1 - 2 * (x / D) * b = C / D := by
      rw [hDdef]; field_simp; ring
    rw [hCD]
    rw [← hC]
    field_simp
    ring


/-- Maximal two-sided Freedman inequality: an adapted sequence starting at `0` whose increments
have conditional exponential moments `≤ exp(t²c_j/(2(1 − 2|t|b)))` for `2|t|b < 1` satisfies
`P(max_{j ≤ K} |Y_j| ≥ x) ≤ 2 exp(−x²/(2(∑ c_j + 2bx)))`. -/
theorem freedman_maximal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (𝓕 : Filtration ℕ mΩ) (Y : ℕ → Ω → ℝ) (c : ℕ → ℝ) (b : ℝ)
    (K : ℕ) (hY : Adapted 𝓕 Y) (hY0 : ∀ ω, Y 0 ω = 0) (hb : 0 ≤ b) (hc : ∀ j, 0 ≤ c j)
    (hint : ∀ j < K, ∀ t : ℝ, |t| * (2 * b) < 1 →
      Integrable (fun ω => Real.exp (t * (Y (j + 1) ω - Y j ω))) P)
    (hmgf : ∀ j < K, ∀ t : ℝ, |t| * (2 * b) < 1 →
      P[fun ω => Real.exp (t * (Y (j + 1) ω - Y j ω)) | 𝓕 j] ≤ᵐ[P]
        fun _ => Real.exp (t ^ 2 * c j / (2 * (1 - 2 * |t| * b))))
    (x : ℝ) (hx : 0 ≤ x) :
    P.real {ω | ∃ j ≤ K, x ≤ |Y j ω|} ≤
      2 * Real.exp (-x ^ 2 / (2 * ((∑ j ∈ Finset.range K, c j) + 2 * b * x))) := by
  have hpos := freedman_one_sided_opt 𝓕 Y c b K hY hY0 hb hc hint hmgf x hx
  have hneg := freedman_one_sided_opt 𝓕 (fun j ω => -Y j ω) c b K (fun j => (hY j).neg)
    (fun ω => by simp [hY0]) hb hc
    (fun j hj t ht => by
      have := hint j hj (-t) (by rwa [abs_neg])
      convert this using 3 with ω
      ring)
    (fun j hj t ht => by
      have := hmgf j hj (-t) (by rwa [abs_neg])
      rw [abs_neg] at this
      convert this using 4 with ω
      · ring
      · ring)
    x hx
  have hsub : {ω | ∃ j ≤ K, x ≤ |Y j ω|} ⊆ {ω | ∃ j ≤ K, x ≤ Y j ω}
      ∪ {ω | ∃ j ≤ K, x ≤ -Y j ω} := by
    rintro ω ⟨j, hj, hxj⟩
    rcases le_abs'.1 hxj with h | h
    · exact Or.inr ⟨j, hj, by linarith⟩
    · exact Or.inl ⟨j, hj, h⟩
  calc P.real {ω | ∃ j ≤ K, x ≤ |Y j ω|}
      ≤ P.real ({ω | ∃ j ≤ K, x ≤ Y j ω} ∪ {ω | ∃ j ≤ K, x ≤ -Y j ω}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | ∃ j ≤ K, x ≤ Y j ω} + P.real {ω | ∃ j ≤ K, x ≤ -Y j ω} :=
        measureReal_union_le _ _
    _ ≤ _ := by linarith

end Anderson2D.Grid
