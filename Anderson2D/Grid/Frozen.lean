module

public import Anderson2D.Grid.Law
public import Anderson2D.Grid.Trunc

/-!
# The frozen process

The process started at a node that applies each Gaussian step only while it is alive, inside
the guard and with every draw coordinate at most the truncation cap, and otherwise freezes: it
is defined at every sample, adapted, moves by at most `√v_k · x` per step, and equals the native
process on the truncation event until it first leaves the guard.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Classical

noncomputable section

namespace Anderson2D.Grid

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The frozen process from node `k₀`: state (alive, value). A step is applied only while
alive, inside the guard, and with all draw coordinates `≤ x`; otherwise it freezes. -/
def frozenSeq (g : GridNodes n) (γ : ℝ) (guard : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) : ℕ → Bool × (ι → ℝ)
  | 0 => (true, z₀ ω)
  | m + 1 =>
    let st := frozenSeq g γ guard x k₀ z₀ ω m
    if st.1 = true ∧ st.2 ∈ guard (k₀ + m) ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
      (true, st.2 + Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m))
    else (false, st.2)

/-- The active event `A_m`: alive and inside the guard at node `k₀ + m`. -/
def frozenActive (g : GridNodes n) (γ : ℝ) (guard : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (m : ℕ) (ω : GridSpace ι n Ωs) : Prop :=
  (frozenSeq g γ guard x k₀ z₀ ω m).1 = true ∧
    (frozenSeq g γ guard x k₀ z₀ ω m).2 ∈ guard (k₀ + m)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the frozen process. -/
private theorem frozen_succ (g : GridNodes n) (γ : ℝ) (guard : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ) :
    frozenSeq g γ guard x k₀ z₀ ω (m + 1) =
      if (frozenSeq g γ guard x k₀ z₀ ω m).1 = true ∧
          (frozenSeq g γ guard x k₀ z₀ ω m).2 ∈ guard (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
        (true, (frozenSeq g γ guard x k₀ z₀ ω m).2 +
          Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m))
      else (false, (frozenSeq g γ guard x k₀ z₀ ω m).2) :=
  rfl

omit [Fintype ι] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem frozen_measurable_drawAt (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace ι n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The frozen process is adapted and the active events are predictable. -/
theorem frozenSeq_adapted (g : GridNodes n) (γ : ℝ) (guard : ℕ → Set (ι → ℝ))
    (hguard : ∀ k, MeasurableSet (guard k)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (hz₀ : Measurable[gridPast k₀] z₀) (m : ℕ) :
    Measurable[gridPast (k₀ + m)] (fun ω => (frozenSeq g γ guard x k₀ z₀ ω m).2) ∧
    MeasurableSet[gridPast (k₀ + m)] {ω | frozenActive g γ guard x k₀ z₀ m ω} := by
  have key : Measurable[gridPast (k₀ + m)] (fun ω => (frozenSeq g γ guard x k₀ z₀ ω m).2) ∧
      MeasurableSet[gridPast (k₀ + m)]
        {ω | (frozenSeq g γ guard x k₀ z₀ ω m).1 = true} := by
    induction m with
    | zero => exact ⟨hz₀, @MeasurableSet.const _ (gridPast (k₀ + 0)) (true = true)⟩
    | succ m ih =>
      have hle : gridPast (ι := ι) (n := n) (Ωs := Ωs) (k₀ + m) ≤ gridPast (k₀ + (m + 1)) :=
        gridPast_mono (Nat.le_succ _)
      let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + (m + 1))
      have hZ : Measurable (fun ω => (frozenSeq g γ guard x k₀ z₀ ω m).2) :=
        ih.1.mono hle le_rfl
      have hdraw : Measurable (fun ω : GridSpace ι n Ωs => drawAt ω (k₀ + m)) :=
        frozen_measurable_drawAt (k₀ + m)
      have hbox : MeasurableSet
          {ω : GridSpace ι n Ωs | ∀ y, |drawAt ω (k₀ + m) y| ≤ x} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun y =>
          measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
            measurable_const
      have hstep : MeasurableSet
          {ω : GridSpace ι n Ωs | (frozenSeq g γ guard x k₀ z₀ ω m).1 = true ∧
            (frozenSeq g γ guard x k₀ z₀ ω m).2 ∈ guard (k₀ + m) ∧
            ∀ y, |drawAt ω (k₀ + m) y| ≤ x} :=
        (hle _ ih.2).inter ((hZ (hguard _)).inter hbox)
      have hval : (fun ω => (frozenSeq g γ guard x k₀ z₀ ω (m + 1)).2) = fun ω =>
          if (frozenSeq g γ guard x k₀ z₀ ω m).1 = true ∧
              (frozenSeq g γ guard x k₀ z₀ ω m).2 ∈ guard (k₀ + m) ∧
              ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
            (frozenSeq g γ guard x k₀ z₀ ω m).2 +
              Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m)
          else (frozenSeq g γ guard x k₀ z₀ ω m).2 := by
        funext ω
        rw [frozen_succ]
        split_ifs <;> rfl
      have halive : {ω | (frozenSeq g γ guard x k₀ z₀ ω (m + 1)).1 = true} =
          {ω : GridSpace ι n Ωs | (frozenSeq g γ guard x k₀ z₀ ω m).1 = true ∧
            (frozenSeq g γ guard x k₀ z₀ ω m).2 ∈ guard (k₀ + m) ∧
            ∀ y, |drawAt ω (k₀ + m) y| ≤ x} := by
        ext ω
        change (frozenSeq g γ guard x k₀ z₀ ω (m + 1)).1 = true ↔ _
        rw [frozen_succ]
        split_ifs with h
        · exact iff_of_true rfl h
        · exact iff_of_false id h
      refine ⟨?_, halive ▸ hstep⟩
      rw [hval]
      exact Measurable.ite hstep
        (hZ.add (hdraw.const_smul (Real.sqrt (g.stepVarN γ (k₀ + m))))) hZ
  exact ⟨key.1, key.2.inter (key.1 (hguard _))⟩

/-- Every step of the frozen process is at most `√v_k · x` in sup norm, at every sample. -/
theorem frozenSeq_step_le (g : GridNodes n) (γ : ℝ) (guard : ℕ → Set (ι → ℝ)) {x : ℝ}
    (hx : 0 ≤ x) (k₀ : ℕ) (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ) :
    ‖(frozenSeq g γ guard x k₀ z₀ ω (m + 1)).2 - (frozenSeq g γ guard x k₀ z₀ ω m).2‖ ≤
      Real.sqrt (g.stepVarN γ (k₀ + m)) * x := by
  rw [frozen_succ]
  split_ifs with h
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx).2 fun y => ?_)
      (Real.sqrt_nonneg _)
    rw [Real.norm_eq_abs]
    exact h.2.2 y
  · rw [sub_self, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hx

omit [Fintype ι] [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the native diagonal: `X_{k+1} = X_k + √v_k g_k` at every `k`. -/
private theorem frozen_gridX_succ (g : GridNodes n) (γ : ℝ) (k : ℕ) (ω : GridSpace ι n Ωs)
    (y : ι) :
    gridX g γ (k + 1) ω y =
      gridX g γ k ω y + Real.sqrt (g.stepVarN γ k) * drawAt ω k y := by
  have hsplit : ∀ j : Fin n,
      (if (j : ℕ) < k + 1 then Real.sqrt (g.stepVar γ j) * ω.2.1 j y else 0) =
        (if (j : ℕ) < k then Real.sqrt (g.stepVar γ j) * ω.2.1 j y else 0) +
          (if (j : ℕ) = k then Real.sqrt (g.stepVar γ j) * ω.2.1 j y else 0) := by
    intro j
    rcases lt_trichotomy (j : ℕ) k with h | h | h
    · rw [ite_eq_left (Nat.lt_succ_of_lt h), ite_eq_left h, ite_eq_right h.ne, add_zero]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h, zero_add]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h.ne', add_zero]
  simp only [gridX, hsplit, Finset.sum_add_distrib]
  congr 1
  by_cases hk : k < n
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · simp [GridNodes.stepVarN, drawAt, hk]
    · intro j _ hj
      exact ite_eq_right fun h => hj (Fin.ext h)
    · simp
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)]
    simp [drawAt, hk]

/-- On `𝒯` and before the first guard exit, the frozen process is the native one. -/
theorem frozenSeq_eq_native (g : GridNodes n) (γ : ℝ) (guard : ℕ → Set (ι → ℝ)) {x : ℝ}
    (hx : 0 ≤ x) (k₀ : ℕ) (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs)
    (hω : ω ∈ truncEvent x) (m : ℕ)
    (hin : ∀ j < m, (frozenSeq g γ guard x k₀ z₀ ω j).2 ∈ guard (k₀ + j)) :
    (frozenSeq g γ guard x k₀ z₀ ω m).2 =
      z₀ ω + (fun y => gridX g γ (k₀ + m) ω y - gridX g γ k₀ ω y) := by
  have key : ∀ j ≤ m, (frozenSeq g γ guard x k₀ z₀ ω j).1 = true ∧
      (frozenSeq g γ guard x k₀ z₀ ω j).2 =
        z₀ ω + (fun y => gridX g γ (k₀ + j) ω y - gridX g γ k₀ ω y) := by
    intro j
    induction j with
    | zero =>
      refine fun _ => ⟨rfl, funext fun y => ?_⟩
      change z₀ ω y = z₀ ω y + (gridX g γ k₀ ω y - gridX g γ k₀ ω y)
      rw [sub_self, add_zero]
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hj)
      have hbox : ∀ y, |drawAt ω (k₀ + j) y| ≤ x := fun y => by
        unfold drawAt
        split_ifs
        · exact hω _ y
        · rw [Pi.zero_apply, abs_zero]
          exact hx
      rw [frozen_succ, ite_eq_left ⟨h1, hin j hj, hbox⟩]
      refine ⟨rfl, funext fun y => ?_⟩
      change (frozenSeq g γ guard x k₀ z₀ ω j).2 y +
          Real.sqrt (g.stepVarN γ (k₀ + j)) * drawAt ω (k₀ + j) y =
        z₀ ω y + (gridX g γ (k₀ + j + 1) ω y - gridX g γ k₀ ω y)
      rw [h2, frozen_gridX_succ, Pi.add_apply]
      ring
  exact (key m le_rfl).2

end Anderson2D.Grid
