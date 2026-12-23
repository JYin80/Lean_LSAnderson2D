module

public import Anderson2D.Stage.PropAssembly
public import Anderson2D.Stage.PassDiagCap
public import Anderson2D.Stage.FixedShift
public import Anderson2D.Stage.Displacement
public import Anderson2D.Stage.RowExp
public import Anderson2D.Stage.ConjActive
public import Anderson2D.Stage.ConjPassive
public import Anderson2D.Stage.Restart
public import Anderson2D.Stage.Fourth
public import Anderson2D.Stage.PairTests
public import Anderson2D.Stage.Terminal
public import Anderson2D.Stage.BorelJoin

/-!
# Proposition 8

Proposition 8 [wa:prop] over per-join cells, from the eleven step units.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-- The eleven step units of §14, at every frame. -/
theorem prop_units : Asm.Units where
  u2a := passDiag_holds'
  u2b := fixedShift_holds
  u3a := displacement_holds
  u3b := rowExp_holds
  u3c1 := conjActive_holds
  u3c2 := conjPassive_holds
  u3d := restart_holds
  u4a := fourth_holds
  u4b1 := pairTests_holds
  u4b2 := terminal_holds
  u4c := borelJoin_holds

/-- Proposition 8 [wa:prop] over per-join cells, for every energy exponent and all positive gap
constants. -/
theorem prop_stage (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    StageProp'' aE cg Cg :=
  stage_prop_of_units aE cg Cg haE hcg hCg prop_units

end Anderson2D.Stage
