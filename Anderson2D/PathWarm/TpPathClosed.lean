module

public import Anderson2D.PathWarm.TpPath
public import Anderson2D.PathWarm.TwWarmClosed
public import Anderson2D.Source.Run
public import Anderson2D.Source.StageEst
public import Anderson2D.Source.PairJoin

/-!
# Proposition 18

Proposition 18 [tp:path] without hypotheses.
-/

@[expose] public section

open Anderson2D Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

/-- The path form of the source run on the ordinary history of Proposition 16 [tw:warm]. -/
theorem path_prop_closed (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (Cc : ℝ) (hCc : 0 < Cc) :
    PathPropStmt κ Cc :=
  path_prop κ hκ Cc (tw_warm κ hκ Cc) (source_run source_pair stage_estimate)

/-- Proposition 18 [tp:path]. -/
theorem tp_path (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) : TpPathStmt κ :=
  tp_path' κ hκ (fun Cc _ => tw_warm κ hκ Cc) (source_run source_pair stage_estimate)

end Anderson2D.PathWarm
