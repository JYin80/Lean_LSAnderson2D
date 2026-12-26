module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The side of the comparison at time zero

The number of tiles on the side `W(κ) = 100 ⌈e^{κ^{0.91}}/100⌉` of §§64 and 66.2.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- The number of tiles on the side `W(κ) = 100 ⌈e^{κ^{0.91}}/100⌉` (§§64, 66.2). -/
def recTiles (κ : ℝ) : ℕ := ⌈Real.exp (κ ^ (91 / 100 : ℝ)) / 100⌉₊

/-- The side `W(κ)` is positive. -/
instance recTiles_neZero (κ : ℝ) : NeZero (recTiles κ) :=
  ⟨(Nat.ceil_pos.2 (div_pos (Real.exp_pos _) (by norm_num))).ne'⟩

end AndersonEdge
