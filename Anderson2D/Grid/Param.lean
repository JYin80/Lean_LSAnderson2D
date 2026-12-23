module

public import Anderson2D.Grid.Frozen
public import Anderson2D.Grid.Restart
public import Anderson2D.Grid.Azuma

/-!
# The parametric frozen path and events at a restart

The frozen process written as a deterministic function of its start and of the draws after the
start node, and the probability of an event of the past intersected with an event of the data
and the next draws, as an integral of the Gaussian measure of the section.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D.Grid

/-- `C³` near `Z` with derivatives of orders `1, 2, 3` at most `K` on the ball of radius `r`
(the derivative hypotheses of the grid adapter). -/
def DerivCap {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℝ) (Z : ι → ℝ) (r K : ℝ) : Prop :=
  ∀ Z' ∈ Metric.closedBall Z r, ContDiffAt ℝ 3 F Z' ∧
    ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i F Z'‖ ≤ K

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The standard Gaussian law on `ℝ^ι` is a probability measure. -/
private theorem param_stdGauss_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

omit [Fintype ι] in
/-- The draw of any step is measurable on the sample space. -/
private theorem param_measurable_drawAt (j : ℕ) :
    Measurable (fun ω : GridSpace ι n Ωs => drawAt ω j) := by
  by_cases h : j < n
  · simp only [drawAt, dite_eq_left h]
    exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The conditional form at a restart (H-R2, Target 4): for `Y` measurable for the past at `k`
and a measurable set `S` of (data, next `r` draws), on every past event `A`,
`P(A ∩ {(Y, draws) ∈ S}) = ∫_A γ^{⊗r}(S_Y) dP`. -/
theorem param_condEvent (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (k r : ℕ)
    (hkr : k + r ≤ n) {β : Type*} [MeasurableSpace β] (Y : GridSpace ι n Ωs → β)
    (hY : Measurable[gridPast k] Y) (S : Set (β × (Fin r → ι → ℝ))) (hS : MeasurableSet S)
    (A : Set (GridSpace ι n Ωs)) (hA : MeasurableSet[gridPast k] A) :
    gridMeasure P (A ∩ {ω | (Y ω, fun i : Fin r => drawAt ω (k + i)) ∈ S}) =
      ∫⁻ ω in A, (Measure.pi fun _ : Fin r => stdGauss ι) {w | (Y ω, w) ∈ S} ∂gridMeasure P := by
  have : IsProbabilityMeasure (stdGauss ι) := param_stdGauss_prob
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hYm : Measurable Y := hY.mono (gridPast_le k) le_rfl
  have hGm : Measurable fun ω : GridSpace ι n Ωs => fun i : Fin r => drawAt ω (k + i) :=
    Measurable.of_eval fun i => param_measurable_drawAt (k + i)
  set E : Set (GridSpace ι n Ωs) := {ω | (Y ω, fun i : Fin r => drawAt ω (k + i)) ∈ S} with hE
  have hEm : MeasurableSet E := (hYm.prodMk hGm) hS
  have hfun : (fun ω => S.indicator (1 : β × (Fin r → ι → ℝ) → ℝ)
      (Y ω, fun i : Fin r => drawAt ω (k + i))) = E.indicator 1 := rfl
  have hint : Integrable (fun ω => S.indicator (1 : β × (Fin r → ι → ℝ) → ℝ)
      (Y ω, fun i : Fin r => drawAt ω (k + i))) (gridMeasure P) := by
    rw [hfun]
    exact (integrable_const (1 : ℝ)).indicator hEm
  have h := grid_restart P k r hkr Y hY
    (fun y w => S.indicator (1 : β × (Fin r → ι → ℝ) → ℝ) (y, w))
    (measurable_one.indicator hS) hint
  have hsec : ∀ ω, ∫ w, S.indicator (1 : β × (Fin r → ι → ℝ) → ℝ) (Y ω, w)
        ∂(Measure.pi fun _ : Fin r => stdGauss ι) =
      ((Measure.pi fun _ : Fin r => stdGauss ι) {w | (Y ω, w) ∈ S}).toReal :=
    fun ω => integral_indicator_one (measurable_prodMk_left hS)
  have hmeas : Measurable fun ω =>
      (Measure.pi fun _ : Fin r => stdGauss ι) {w | (Y ω, w) ∈ S} :=
    (measurable_measure_prodMk_left hS).comp hYm
  have key : (gridMeasure P (A ∩ E)).toReal =
      (∫⁻ ω in A, (Measure.pi fun _ : Fin r => stdGauss ι) {w | (Y ω, w) ∈ S}
        ∂gridMeasure P).toReal := by
    have h2 : ∫ ω in A, E.indicator (1 : GridSpace ι n Ωs → ℝ) ω ∂gridMeasure P =
        (gridMeasure P (A ∩ E)).toReal := by
      rw [integral_indicator_one hEm, measureReal_restrict_apply hEm, Set.inter_comm,
        measureReal_def]
    rw [← integral_toReal hmeas.aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _), ← h2,
      ← hfun, ← setIntegral_condExp (gridPast_le k) hint hA]
    refine integral_congr_ae (ae_restrict_of_ae (h.mono fun ω hω => ?_))
    exact hω.trans (hsec ω)
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ?_).1 key
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  exact (lintegral_mono fun _ => prob_le_one).trans (by rw [lintegral_one, measure_univ])

end Anderson2D.Grid
