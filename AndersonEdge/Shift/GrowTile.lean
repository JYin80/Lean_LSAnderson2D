module

public import AndersonEdge.Shift.GrowPar
public import AndersonEdge.Shift.GrowIncident
public import AndersonEdge.Shift.GrowScreen

/-!
# The late tile at growing shifted energy

The tile of §66.1 at full variance, at every mesh `a` with `2πu ≤ log(1/a) ≤ A u + 1`, with its
incident average and its screen.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission

/-- The late tile of §66.1, at full variance, with its incident average and its screen: the premises
on the tile in the clock of §66.3. -/
theorem grow_tile_exists {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A C Cs D ξ η a₀ : ℝ)
    (hA : 2 * Real.pi + 1 ≤ A) (hC : 1 ≤ C) (hCs : 0 < Cs) (hD : 0 < D) (hξ : 0 < ξ) (hη : 0 < η)
    (hη' : η ≤ 1 / 4) (ha₀ : 1 < a₀) :
    ∃ Bch CΘ C₀ u₀ : ℝ, 0 < Bch ∧ 13 ≤ C₀ ∧
      let c : GrowPar := ⟨A, C, Cs, D, ξ, η, a₀, Bch, CΘ, C₀⟩
      ∀ (a u : ℝ) [NeZero ⌈1 / a⌉₊], u₀ ≤ u → c.Mesh a u →
        ∃ t : Tile 100 ⌈1 / a⌉₊, c.Good χ a u t := by
  obtain ⟨c, hc, HP⟩ := grow_pins_exist A hA
  obtain ⟨D₂, a₂, HI⟩ := grow_incident hχ A c D hA hc hD
  obtain ⟨D₁, a₁, HS⟩ := grow_screen A C D η a₀ c hA hD hη
  set D' := max D₁ D₂
  set a' := max (max a₁ a₂) 2
  obtain ⟨B₁, hB₁, HP⟩ := HP a₀ a' ha₀ (lt_max_of_lt_right (by norm_num))
  obtain ⟨Cm, hCm, HP⟩ := HP B₁ le_rfl
  obtain ⟨W₁, HI⟩ := HI D' a' (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _)) ξ η a₀
    B₁ Cm Cm hξ (by linarith)
  obtain ⟨W₂, HS⟩ := HS D' a' (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _)) B₁ Cm Cm
  set W := max Cm (max W₁ W₂)
  obtain ⟨u₀, HP⟩ := HP Cm Cm W le_rfl le_rfl (le_max_left _ _) η D' hη hη'
  obtain ⟨u₁, HI⟩ := HI W ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨u₂, HS⟩ := HS W ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨B₁, Cm, Cm, max u₀ (max u₁ u₂), hB₁, hCm, ?_⟩
  intro c' a u _ hu hm
  simp only [max_le_iff] at hu
  obtain ⟨ha, h1, h2⟩ := hm
  obtain ⟨p, hp⟩ := HP a u hu.1 ha h1 h2
  exact ⟨p.toTile, hp.law.tile, hξ, fun τ hτ hτ1 n hn =>
    HI a u hu.2.1 ha h1 h2 p hp τ ((Real.exp_pos _).trans_le hτ) hτ1 n hn,
    fun ν hν m _ hm => HS a u hu.2.2 ha h1 h2 p hp ν hν m hm⟩

end AndersonEdge
