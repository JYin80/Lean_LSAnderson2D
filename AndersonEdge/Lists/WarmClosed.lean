module

public import AndersonEdge.Lists.EdgeLists
public import AndersonEdge.Stage.BorelJoin
public import AndersonEdge.Stage.ConjActive
public import AndersonEdge.Stage.ConjPassive
public import AndersonEdge.Stage.Displacement
public import AndersonEdge.Stage.FixedShift
public import AndersonEdge.Stage.Fourth
public import AndersonEdge.Stage.Pair
public import AndersonEdge.Stage.PassDiag
public import AndersonEdge.Stage.Restart
public import AndersonEdge.Stage.RowExp
public import AndersonEdge.Stage.RowLines
public import AndersonEdge.Stage.ScalarForm
public import AndersonEdge.Stage.SmoothLine
public import AndersonEdge.Stage.Terminal

/-!
# Proposition 19 at the edge

The eleven units of the warm stage hold over every frame, so Proposition 19 [pr:warm], its form with
the restricted squares and its form with the lists of §20 hold without further hypotheses.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- The eleven units of the warm stage of §17 and §18 hold over every frame. -/
theorem edgeUnits_holds : Units :=
  { u2a := passDiag_holds'
    u2b := fixedShift_holds
    u3a := displacement_holds
    u3b := rowExp_holds
    u3c1 := conjActive_holds
    u3c2 := conjPassive_holds
    u3d := restart_holds
    u4a := fourth_holds
    u4b1 := pairTests_holds
    u4b2 := terminal_holds
    u4c := borelJoin_holds }

/-- Proposition 19 [pr:warm] at the edge with the bounded active mixed norm of (20.3) [eq:L2]. -/
theorem edgeLate_holds : EdgeLateStmt :=
  edgeLate_of_units edgeUnits_holds edgeLines_scalar edgeLines_smooth edgeLines_row

/-- Proposition 19 [pr:warm] with the restricted squares before (18.4) [eq:W17]. -/
theorem edgeSets_holds : EdgeSetsStmt :=
  edgeSets_of_warm edgeLate_holds edge_drift

/-- Proposition 19 [pr:warm] with the outputs (20.5) [eq:L6] of the lists. -/
theorem edgeLists_holds : EdgeListsStmt :=
  edgeLists_of_sets edgeSets_holds edge_dir

end AndersonEdge
