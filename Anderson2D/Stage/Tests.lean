module

public import Anderson2D.Stage.ProcessJoin

/-!
# The reached events of Proposition 8

The reached history at the start of each stage as the running intersection of the start event and
the stage passes, the rejection events, causal test families, and the measurability of the reached
events for the past at the joins.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The reached history at the start of stage `j`: the start event, then every stage pass. -/
def stageReached {Ω : Type*} (Start : Set Ω) (Pass : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => Start
  | j + 1 => stageReached Start Pass j ∩ Pass j

/-- The tests of stage `j` reject a reached history. -/
def stageRej {Ω : Type*} (Start : Set Ω) (Pass : ℕ → Set Ω) (j : ℕ) : Set Ω :=
  stageReached Start Pass j \ Pass j

section Tests

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The running intersection is measurable for the past at the joins. -/
theorem stageReached_measurable {Start : Set (GridSpace (Site l) n Ωs)}
    {Pass : ℕ → Set (GridSpace (Site l) n Ωs)} (k : ℕ → ℕ) (hk : Monotone k)
    (hS : MeasurableSet[gridPast (k 0)] Start)
    (hP : ∀ j, MeasurableSet[gridPast (k (j + 1))] (Pass j)) (j : ℕ) :
    MeasurableSet[gridPast (k j)] (stageReached Start Pass j) := by
  induction j with
  | zero => exact hS
  | succ j ih =>
    exact (gridPast_mono (hk (Nat.le_succ j)) _ ih).inter (hP j)

end Tests

end Anderson2D.Stage
