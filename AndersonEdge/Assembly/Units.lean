module

public import AndersonEdge.Assembly.Joins
public import AndersonEdge.Assembly.PathRows

/-!
# The units of failure

The sums of the failure events of one step of the schedule against the units of `node_of_claims`
and `joint_union`.
-/

@[expose] public section

open MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The unit at the power `A₀ + 1` is the part `e^{−T}` of the unit at `A₀`. -/
theorem failUnit_succ (A₀ : ℝ) (H : HostPar) :
    failUnit (A₀ + 1) H = ENNReal.ofReal (Real.exp (-((A₀ + 6) * H.T))) ∧
      failUnit (A₀ + 1) H = ENNReal.ofReal (Real.exp (-H.T)) * failUnit A₀ H := by
  unfold failUnit
  constructor
  · rw [show A₀ + 1 + 5 = A₀ + 6 by ring]
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf

end AndersonEdge
