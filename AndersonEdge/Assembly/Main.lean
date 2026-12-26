module

public import AndersonEdge.Assembly.GrowthGate
public import AndersonEdge.Assembly.LastLeg
public import AndersonEdge.Assembly.ListGate
public import AndersonEdge.Assembly.PathExists
public import AndersonEdge.Assembly.Removal
public import AndersonEdge.Restoration.Return
public import AndersonEdge.Assembly.SiteGate

/-!
# Proposition 15

§43 [sec:joint]: (L) [eq:lower] from the path, the gates, the removal and the last leg.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- **Proposition 15 [pr:lower]**, (L) [eq:lower]. -/
theorem lower_holds : LowerStmt :=
  lower_of_gates path_exists change_gate restore_gate (list_gate node_removal) growth_gate site_gate
    node_removal last_leg

end AndersonEdge
