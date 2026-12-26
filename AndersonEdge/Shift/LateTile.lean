module

public import AndersonEdge.MainDefs
public import AndersonEdge.Removal.TileLaw

/-!
# A second alternative in a tile law

The mixed laws (63.2) [disp:localize:2], (64.2) [disp:recursion:2] and (66.4) [disp:growing:4]
replace the second alternative of a tile law; the pure law with the same densities has probability
zero for it. The error of the localization (63.3) [disp:localize:3], and the centres of the tiles
on the torus of units.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The tile law with a second alternative of input density `L₁` and completed density `Lc`. -/
def Tile.withLate {b q : ℕ} (t : Tile b q) (L₁ Lc : TileField (b * q) → ℝ≥0∞) : Tile b q :=
  { t with lateIn := L₁, lateOut := Lc }

/-- The parameters with a second alternative of probability `p'`, strength `σ'`, density bound `Λ'`
and with core radius `rc`. -/
def TileScale.withLate (s : TileScale) (p' σ' Λ' : ℝ) (rc : ℕ) : TileScale :=
  { s with p' := p', σ' := σ', Λ' := Λ', rc := rc }

/-- The parameters of the pure law that belongs to a mixed law: the second alternative has
probability zero, and everything else is kept (§63.1 [ss:localize:1]). -/
def TileScale.pure (s : TileScale) : TileScale := { s with p' := 0 }

/-- The error `e^{-Dκ} + ρ⁴/N₋² + δ ρ⁴` of (63.3) [disp:localize:3], with `N₋` the smaller side. -/
def locError (D κ ρ δ : ℝ) (N₀ N : ℕ) : ℝ :=
  Real.exp (-(D * κ)) + ρ ^ 4 / (min N₀ N : ℕ) ^ 2 + δ * ρ ^ 4

/-- The centre of a tile on the torus of units, of side `b m`. -/
def unitCentre (b m : ℕ) (c : Site m) : Site (b * m) :=
  ((c.1.val * b + b / 2 : ℕ), (c.2.val * b + b / 2 : ℕ))

/-- The chart integer `n₀` of §44.2 does not read the probability of the second alternative. -/
private theorem lateTile_chartN_pure (s : TileScale) : s.pure.chartN = s.chartN := by
  simp only [TileScale.chartN, TileScale.chartK, TileScale.pure]

/-- The fine regime of §44.2 does not read the probability of the second alternative. -/
private theorem lateTile_isFine_pure (s : TileScale) : s.pure.IsFine ↔ s.IsFine := by
  simp only [TileScale.IsFine, TileScale.chartN, TileScale.chartK, TileScale.pure]

/-- The exterior condition (29.9) [eq:P34] does not read the probability of the second
alternative. -/
private theorem lateTile_exteriorOK_pure {b q : ℕ} [NeZero b] [NeZero q] (t : Tile b q)
    (s : TileScale) (ℓ : t.Lab) (x : TileField (b * q)) :
    t.ExteriorOK s.pure ℓ x ↔ t.ExteriorOK s ℓ x := by
  unfold Tile.ExteriorOK squareSchur squarePencil
  rw [lateTile_chartN_pure]
  simp only [TileScale.pure]

/-- The pure law that belongs to a mixed law is a tile law. -/
theorem Tile.IsTileLaw.pure {b q : ℕ} [NeZero b] [NeZero q] {t : Tile b q} {s : TileScale}
    (h : t.IsTileLaw s) : t.IsTileLaw s.pure :=
  { h with
    late_nonneg := ⟨le_rfl, h.late_nonneg.2⟩
    small := by
      have h1 := h.small
      have h2 := mul_nonneg h.late_nonneg.1 h.dens_nonneg.2
      change s.p * s.Λ + 0 * s.Λ' ≤ 1 / 2
      linarith
    chart_core := by
      rw [lateTile_chartN_pure]
      exact h.chart_core
    literal := fun hf => h.literal (mt (lateTile_isFine_pure s).2 hf)
    moves := fun hf => by
      rw [lateTile_chartN_pure]
      exact h.moves ((lateTile_isFine_pure s).1 hf)
    exterior := fun hf => by
      have e : {w : t.Lab × TileField (b * q) | ¬ t.ExteriorOK s.pure w.1 w.2} =
          {w | ¬ t.ExteriorOK s w.1 w.2} := by
        ext w
        simp only [Set.mem_ofPred_eq, lateTile_exteriorOK_pure]
      rw [e]
      exact h.exterior ((lateTile_isFine_pure s).1 hf) }

end AndersonEdge
