module

public import Anderson2D.Stage.PropClosed
public import Anderson2D.PathWarm.TwWarm
public import Anderson2D.PathWarm.TwScalar
public import Anderson2D.PathWarm.TwSmooth
public import Anderson2D.PathWarm.TwRow

/-!
# Proposition 16

Proposition 16 [tw:warm] over per-join cells on the transition window.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

/-- Proposition 16 [tw:warm] over per-join cells, for every bulk margin `κ` and every cell
constant `C_c`. -/
theorem tw_warm (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (Cc : ℝ) : TwWarmStmtP κ Cc :=
  tw_warm_of_units Stage.prop_units twLines_scalar twLines_smooth twLines_row κ hκ Cc

end Anderson2D.PathWarm
