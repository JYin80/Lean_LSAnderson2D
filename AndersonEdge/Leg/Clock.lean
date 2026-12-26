module

public import Anderson2D.Flow.StopRun
public import AndersonEdge.Returns.Elapsed

/-!
# The clock of one interval

The change of variables (15.4) [eq:dictionary] on a grid: the time `s_b = s + X`, `X = −log(uγ)`,
of the normalization at the size `u`, the nodes before the start of the interval, the step
variances and the truncation of the increments.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace AndersonEdge

/-- At a node index `k ≤ n` the node time is the `k`-th time of the grid. -/
private theorem clock_gridTime {n : ℕ} (g : GridNodes n) {k : ℕ} (h : k ≤ n) :
    gridTime g k = g.time ⟨k, Nat.lt_succ_of_le h⟩ := by
  simp only [gridTime, min_eq_left h]

/-- (15.4) [eq:dictionary]: the width at the variance `1/u` and the time `s + X` is `γe^{−s}`. -/
private theorem clock_remVar {u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ) (s : ℝ) :
    remVar (1 / u) (s + edgeLog u γ) = remVar γ s := by
  rw [← (edgeLog_width hu hγ s).2, remVar]
  ring

/-- (15.4) [eq:dictionary]: the step variances at the size `u` after the added nodes are those of
the evolution at the variance `γ`. -/
theorem clock_stepVar {n₀ n₁ : ℕ} (g₁ : GridNodes n₁) (g : GridNodes (n₀ + n₁)) {u γ : ℝ}
    (hu : 0 < u) (hγ : 0 < γ)
    (hg : ∀ j ≤ n₁, gridTime g (n₀ + j) = edgeLog u γ + gridTime g₁ j) (j : ℕ) :
    g.stepVarN (1 / u) (n₀ + j) = g₁.stepVarN γ j := by
  unfold GridNodes.stepVarN
  by_cases hj : j < n₁
  · have h' : n₀ + j < n₀ + n₁ := by omega
    rw [dite_eq_left h', dite_eq_left hj]
    have h1 := hg j hj.le
    have h2 := hg (j + 1) hj
    rw [clock_gridTime g h'.le, clock_gridTime g₁ hj.le] at h1
    rw [clock_gridTime g (show n₀ + (j + 1) ≤ n₀ + n₁ by omega), clock_gridTime g₁ hj] at h2
    have e1 : g.time (⟨n₀ + j, h'⟩ : Fin (n₀ + n₁)).castSucc =
        g₁.time (⟨j, hj⟩ : Fin n₁).castSucc + edgeLog u γ := h1.trans (add_comm _ _)
    have e2 : g.time (⟨n₀ + j, h'⟩ : Fin (n₀ + n₁)).succ =
        g₁.time (⟨j, hj⟩ : Fin n₁).succ + edgeLog u γ := h2.trans (add_comm _ _)
    unfold GridNodes.stepVar
    rw [e1, e2, clock_remVar hu hγ, clock_remVar hu hγ]
  · rw [dite_eq_right (by omega), dite_eq_right hj]

/-- The event of one large increment at a step from `k₀` on is measurable for the future of
`k₀`. -/
private theorem clock_large_measurable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] (k₀ : ℕ) (x : ℝ) :
    MeasurableSet[gridFuture k₀]
      {ω : GridSpace (Site l) n Ωs | ∃ k, k₀ ≤ k ∧ k < n ∧ ∃ y, x < |drawAt ω k y|} := by
  have hset : {ω : GridSpace (Site l) n Ωs | ∃ k, k₀ ≤ k ∧ k < n ∧ ∃ y, x < |drawAt ω k y|} =
      ⋃ j : Fin n, ⋃ (_ : k₀ ≤ (j : ℕ)), ⋃ y : Site l,
        {ω : GridSpace (Site l) n Ωs | x < |ω.2.1 j y|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨k, hk, hkn, y, hy⟩
      exact ⟨⟨k, hkn⟩, hk, y, by simpa only [drawAt, dite_eq_left hkn] using hy⟩
    · rintro ⟨j, hj, y, hy⟩
      exact ⟨j, hj, j.isLt, y, by simpa only [drawAt, dite_eq_left j.isLt, Fin.eta] using hy⟩
  rw [hset]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj =>
    MeasurableSet.iUnion fun y => ?_
  have hm : Measurable[gridFuture k₀] (fun ω : GridSpace (Site l) n Ωs => ω.2.1 j) := by
    refine measurable_iff_comap_le.2 (le_sup_of_le_left (le_sup_of_le_right ?_))
    exact le_iSup₂ (f := fun (i : Fin n) (_ : k₀ ≤ (i : ℕ)) =>
      MeasurableSpace.comap (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) inferInstance) j hj
  exact hm (measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_pi_apply y)) :
      MeasurableSet {v : Site l → ℝ | x < |v y|})

/-- The truncation of the increments of all sites and of all steps after `k₀` fails with
conditional probability at most `e^{−Dp}`, for `p ≤ 1 + log L²`. -/
theorem clock_truncation {D : ℝ} (hD : 0 < D) : ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
    (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (γ Ng x AF p : ℝ) (k₀ : ℕ)
    (A : Set (GridSpace (Site l) n Ωs)), GridSizes l γ g Ng x N0 AF D → p ≤ pVol l →
    MeasurableSet[gridPast k₀] A →
    gridMeasure P (A ∩ {ω | ∃ k, k₀ ≤ k ∧ k < n ∧ ∃ y, x < |drawAt ω k y|}) ≤
      ENNReal.ofReal (Real.exp (-(D * p))) * gridMeasure P A := by
  refine ⟨Real.exp D, ?_⟩
  intro l _ n Ωs _ P _ g γ Ng x AF p k₀ A hS hp hA
  obtain ⟨-, -, -, hN0, hl, -, hx1, hcap, -⟩ := hS
  have hx0 : 0 ≤ x := by linarith
  rw [(Indep_iff _ _ _).1 (gridFuture_indep (ι := Site l) P k₀) A _ hA
    (clock_large_measurable k₀ x), mul_comm]
  gcongr
  have hsub : {ω : GridSpace (Site l) n Ωs | ∃ k, k₀ ≤ k ∧ k < n ∧ ∃ y, x < |drawAt ω k y|} ⊆
      (truncEvent (ι := Site l) (Ωs := Ωs) x)ᶜ := by
    rintro ω ⟨k, -, hkn, y, hy⟩ hT
    simp only [drawAt, dite_eq_left hkn] at hy
    exact absurd (hT ⟨k, hkn⟩ y) (not_le.2 hy)
  refine (measure_mono hsub).trans
    ((truncEvent_compl_le_exp P hx0).trans (ENNReal.ofReal_le_ofReal ?_))
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, Nat.cast_zero, mul_zero, zero_mul, zero_mul]
    positivity
  have hN1 : 1 ≤ Ng := (Real.one_le_exp hD.le).trans hN0
  have hlogN : D ≤ Real.log Ng := (Real.le_log_iff_exp_le (by linarith)).2 hN0
  have hl0 : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
    positivity
  have hlogV : Real.log ((l : ℝ) ^ 2) ≤ Real.log Ng := Real.log_le_log hl0 hl
  have hp' : p ≤ 1 + Real.log Ng := by
    unfold pVol at hp
    linarith
  have hM : (1 : ℝ) ≤ 2 * n * Fintype.card (Site l) := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ Fintype.card (Site l) := by
      exact_mod_cast Fintype.card_pos (α := Site l)
    have h3 := one_le_mul_of_one_le_of_one_le h1 h2
    nlinarith
  have hsq : 2 * Real.log (2 * n * Fintype.card (Site l)) +
      2 * (max (D + 2) (AF + 4) + 2) * Real.log Ng ≤ x ^ 2 :=
    (Real.sqrt_le_left hx0).1 hcap
  have h4 : (D + 4) * Real.log Ng ≤ (max (D + 2) (AF + 4) + 2) * Real.log Ng :=
    mul_le_mul_of_nonneg_right (by linarith [le_max_left (D + 2) (AF + 4)]) (by linarith)
  have h5 : D * p ≤ D * (1 + Real.log Ng) := mul_le_mul_of_nonneg_left hp' hD.le
  rw [← Real.exp_log (show (0 : ℝ) < 2 * n * Fintype.card (Site l) by linarith),
    ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

end AndersonEdge
