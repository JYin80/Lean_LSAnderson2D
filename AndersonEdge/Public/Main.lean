module

public import AndersonEdge.Assembly.BandOfEdge
public import AndersonEdge.Assembly.EdgeOfScales
public import AndersonEdge.Assembly.Main
public import AndersonEdge.Assembly.MarkedDecay
public import AndersonEdge.Final.Grow
public import AndersonEdge.Final.Last
public import AndersonEdge.Global.Main
public import AndersonEdge.Public.Scales
public import AndersonEdge.Radius.Main
public import AndersonEdge.Scaling.Main

/-!
# The main theorems without premises

Propositions 15 [pr:lower] and 16 [pr:upper] and the two last periodic tests are proved, so the
statements of §2 and §74 hold without them.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- The first bound of (68.8) [disp:lower:7], from Proposition 15 [pr:lower]. -/
theorem smallRadiusBound : SmallRadiusBound :=
  smallRadiusBound_of_across (acrossBounds_of_lower lower_holds)

/-- **Theorem 1 [th:scales].** -/
theorem scales_holds : ScalesTarget := scales_of lower_holds upper_stmt lastTest growTest

/-- **Theorem 3 [th:density].** -/
theorem density_unconditional : DensityTarget := density_holds lastTest growTest

/-- **Corollary 4 [th:edge].** -/
theorem edge_holds : EdgeTarget := edgeTarget_of_scalesTarget scales_holds

/-- **Corollary 5 [cor:band].** -/
theorem band_holds : BandTarget :=
  bandTarget_of_edgeTarget edge_holds Anderson2D.bulkTheorem_holds

/-- **Corollary 9 [cor:global].** -/
theorem global_holds : GlobalTarget :=
  global_of (commonUpper_of upper_stmt growTest) (boundedUpper_of lastTest)

/-- **Theorem 33 [pow:main]** with Corollary 35 [flow:main]. -/
theorem width_unconditional : WidthTarget := widthTarget_holds smallRadiusBound

/-- **Theorem 34 [up:thm].** -/
theorem core_unconditional : CoreTarget := coreTarget_holds smallRadiusBound

end AndersonEdge
