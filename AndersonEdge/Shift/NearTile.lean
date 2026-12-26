module

public import AndersonEdge.Removal.Start

/-!
# The tile at bounded shifted energy

The fixed constants of §§60–65 and the properties of the tile of §60 at one level.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- The mesh of §64 has at least one site per unit. -/
instance meshInv_neZero (A k : ℝ) : NeZero (meshInv A k) :=
  ⟨(Nat.ceil_pos.2 (Real.exp_pos (A * k))).ne'⟩

/-- The fixed constants of §§60–65. -/
structure NearPar where
  /-- The exponent of the mesh, `log(1/h_k) = A k`. -/
  A : ℝ
  /-- The exponent of the largest side. -/
  C : ℝ
  /-- The exponent of the residual fraction, `τ = e^{-C_* k}`. -/
  Cs : ℝ
  /-- The exponent of the additive errors of the incident average and of the screen. -/
  D : ℝ
  /-- The factor `ξ` in the incident average. -/
  ξ : ℝ
  /-- The loss in the screen. -/
  η : ℝ
  /-- The accuracy of the central map. -/
  a₀ : ℝ
  /-- The power of the chart. -/
  Bch : ℝ
  /-- The power in the size of the central map. -/
  CΘ : ℝ
  /-- The cutoff of the shifts, `A_* = k^{-C₀}`. -/
  C₀ : ℝ

namespace NearPar

/-- The ranges of the constants. -/
structure Valid (c : NearPar) : Prop where
  /-- The mesh exponent is positive. -/
  A_pos : 0 < c.A
  /-- The side exponent is at least one. -/
  C_ge : 1 ≤ c.C
  /-- The exponent of the residual fraction is positive. -/
  Cs_pos : 0 < c.Cs
  /-- The error exponent is positive. -/
  D_pos : 0 < c.D
  /-- The factor `ξ` is positive. -/
  ξ_pos : 0 < c.ξ
  /-- The loss is positive and at most one half. -/
  η_mem : 0 < c.η ∧ c.η ≤ 1 / 2
  /-- The accuracy is larger than one. -/
  a₀_gt : 1 < c.a₀
  /-- The chart power is positive. -/
  Bch_pos : 0 < c.Bch
  /-- The central shifts are at most `k^{-10}`. -/
  C₀_ge : 13 ≤ c.C₀

/-- The parameters of the tile law at the level `k` and the shifted energy `u`. -/
def scale (c : NearPar) (k u : ℝ) : TileScale := nearTile c.A k u c.a₀ c.Bch c.CΘ c.C₀

/-- `A_* = k^{-C₀}`. -/
def cut (c : NearPar) (k : ℝ) : ℝ := k ^ (-c.C₀)

/-- The tile `t` has the properties of §§60–61 at the level `k`. -/
def Good (c : NearPar) (χ : ℝ → ℝ) (k u : ℝ) (t : Tile 100 (meshInv c.A k)) : Prop :=
  IsGoodTile χ (c.scale k u) (c.cut k) k c.C c.Cs c.D c.ξ 1 (k ^ (9 / 10 : ℝ)) c.η t

end NearPar

end AndersonEdge
