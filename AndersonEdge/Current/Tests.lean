module

public import Anderson2D.Native.Energy

/-!
# The tests at the absorbing point (§52.1, §53.2)

The tests with the upper masses of the cells in place of the norm of the whole field, and the
state of §52.1 as the state `ctSt` of the bulk paper with `Y = 1`, `γ = 1/u` at the time
`s = t + X`.
-/

@[expose] public section

open Matrix Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native Anderson2D.Spatial

noncomputable section

namespace AndersonEdge.Current

/-- The tests at a state: the gap of (A) [eq:gap], positivity of `y`, the upper masses of the
cells, the fourth moments and the weighted cell bounds of (B) [eq:regular]. -/
def EdgeTests {L : ℕ} [NeZero L] (d : RespData L) (q env C₀ Cn : ℝ) (n : ℕ)
    (G : CellGrid L) : Prop :=
  OpNormLe (analyticQ d.G d.β) q ∧ (∀ a, 0 < d.y a ∧ ‖d.ν a‖ + 1 / d.y a ≤ env) ∧
    (∀ I, ∑ a ∈ cellSet G I, d.mass a ≤ C₀ ^ 2) ∧
    d.J 0 + d.J (2 * n) ≤ Cn ∧ CellWeighted d n Cn G

variable {L : ℕ} [NeZero L]

/-- The good event of §52.5: the start event and the tests at every node of `[i, t_f]`. -/
def edgeGood (Y E δ γ : ℝ) {n : ℕ} (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
    (A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)) (q env C₀ Cn : ℝ) (o : ℕ)
    (Gr : ℕ → CellGrid L) : Set (GridSpace (Site L) n fun _ => Site L → ℝ) :=
  A ∩ {ω | ∀ k : ℕ, (k₁ : ℕ) ≤ k → k ≤ n →
    EdgeTests (ctNode Y E δ γ g k₀ k₁ Φ ω k) q env C₀ Cn o (Gr k)}

end AndersonEdge.Current
