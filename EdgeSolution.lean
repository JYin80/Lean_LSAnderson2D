module

public import AndersonEdge.Decay.Theorem
public import AndersonEdge.Dense.Main
public import AndersonEdge.High.Lattice
public import AndersonEdge.Plane.Rare
public import AndersonEdge.Public.Final
public import AndersonEdge.Public.Main
public import AndersonEdge.Tube.Main

public section

/-!
# Proofs of the statements of `EdgeChallenge.lean`

Each theorem below has the same name and the same statement as its counterpart in
`EdgeChallenge.lean`, and is proved by the theorem of the library `AndersonEdge` named in its proof. The
definitions that occur in the statements are those of `AndersonEdge/MainDefs.lean`.
-/

section
namespace AndersonEdge

/-- Theorem 1 [th:scales]: the scales of the radius through the edge (`ScalesTarget`). -/
theorem thm1 : ScalesTarget :=
  scales_holds

/-- Theorem 2 [th:law]: the limiting law of the radius (`LawTarget`). -/
theorem thm2 : LawTarget :=
  law_holds

/-- Theorem 3 [th:density]: the density of states (`DensityTarget`). -/
theorem thm3 : DensityTarget :=
  density_unconditional

/-- Corollary 4 [th:edge]: inward band edges (`EdgeTarget`). -/
theorem cor4 : EdgeTarget :=
  edge_holds

/-- Corollary 5 [cor:band]: uniform scale on the closed free band (`BandTarget`). -/
theorem cor5 : BandTarget :=
  band_holds

/-- Theorem 6 [main:rare]: rare states in arbitrary windows (`RareTarget`). -/
theorem thm6 : RareTarget :=
  rare_holds

/-- Theorem 7 [main:lattice]: fixed and increasing exterior energies (`LatticeTarget`). -/
theorem thm7 : LatticeTarget :=
  lattice_holds

/-- Theorem 8 [main:decay]: exponential decay (`DecayTarget`). -/
theorem thm8 : DecayTarget :=
  decay_holds

/-- Corollary 9 [cor:global]: a bound for all energies (`GlobalTarget`). -/
theorem cor9 : GlobalTarget :=
  global_holds

/-- Theorem 31 [tube:thm]: windows between the two edges (`TubeTarget`). -/
theorem thm31 : TubeTarget :=
  tube_holds

/-- Theorem 33 [pow:main] and Corollary 35 [flow:main]: counts up to the free edge (`WidthTarget`). -/
theorem thm33_cor35 : WidthTarget :=
  width_unconditional

/-- Theorem 34 [up:thm]: fixed windows and small radii (`CoreTarget`). -/
theorem thm34 : CoreTarget :=
  core_unconditional

/-- Proposition 37 [up:dense]: transmission at the scattering width (`DenseTarget`). -/
theorem prop37 : DenseTarget :=
  denseAbsorption

end AndersonEdge
end
