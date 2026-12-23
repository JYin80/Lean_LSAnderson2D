module

public import Anderson2D.MainDefs
public import Anderson2D.Comparison.Fractional
public import Anderson2D.Native.NativeOut
public import Anderson2D.Profiles.SmallEnergy
public import Anderson2D.Statement.Bulk

/-!
# The fractional clause of Theorem 1 from Proposition 19

Proposition 23 at `κ` from Proposition 19 at `κ`, and the fractional clause (2.6) of
Theorem 1 on every bulk interval.
-/

@[expose] public section

open Anderson2D.Comparison Anderson2D.Native Anderson2D.Variation

noncomputable section

namespace Anderson2D

/-- Proposition 23 [intro:thm] at `κ` from Proposition 19 [prop:sharp] at `κ`, on
`|v| ≤ 4 − κ/2`. -/
theorem fractional_of_sharp (κ : ℝ) (hκ : 0 < κ) (hκ4 : κ < 4) (hS : SharpEntryHyp κ) :
    ∃ c C C₀ M₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < C₀ ∧ 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ v : ℝ,
      |v| ≤ 4 - κ / 2 → ∀ (l : ℕ) [NeZero l] (x y : Site l), greenBound M v c C C₀ x y :=
  fractional_of_native small_energy_split κ hκ hκ4
    (fun C₀ C c => ctNativeOut_of_sharp κ C₀ C c ⟨hκ, hκ4⟩ hS)

/-- The fractional clause (2.6) [bulk:fractional] of Theorem 1 from Proposition 19 at every
`κ ∈ (0, 4)`. -/
theorem fractionalTarget_of_sharp (h19 : ∀ κ : ℝ, 0 < κ → κ < 4 → SharpEntryHyp κ) :
    FractionalTarget := by
  intro κ hκ hκ4
  obtain ⟨c, C, C₀, M₀, hc, hC, hC₀, hM₀, h⟩ := fractional_of_sharp κ hκ hκ4 (h19 κ hκ hκ4)
  refine ⟨c, C, C₀, M₀, hc, hC, hC₀, hM₀, fun M hM v hv l _ x y => h M hM v ?_ l x y⟩
  obtain ⟨h1, h2⟩ := hv
  rw [abs_le]
  constructor <;> linarith

/-- Theorem 1 from the four targets, the fractional one coming from Proposition 19 at every
`κ ∈ (0, 4)`. -/
example (h19 : ∀ κ : ℝ, 0 < κ → κ < 4 → SharpEntryHyp κ) (h₂ : TorusVariationTarget)
    (h₃ : TorusCountTarget) (h₄ : PlaneTarget) : BulkTheorem :=
  bulkTheorem_of_targets (fractionalTarget_of_sharp h19) h₂ h₃ h₄

/-- `fractional_of_sharp` at `κ = 1` under `SharpEntryHyp 1`, read at the energy `0` and the
pair `(0, 0)`, `(3, 2)` of the side-seven torus, at distance `3`. -/
example (hS : SharpEntryHyp 1) :
    ∃ c C C₀ M₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < C₀ ∧ 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      torusDist ((0, 0) : Site 7) (3, 2) = 3 ∧ greenBound M 0 c C C₀ ((0, 0) : Site 7) (3, 2) := by
  obtain ⟨c, C, C₀, M₀, hc, hC, hC₀, hM₀, h⟩ := fractional_of_sharp 1 one_pos (by norm_num) hS
  exact ⟨c, C, C₀, M₀, hc, hC, hC₀, hM₀, fun M hM =>
    ⟨by decide, h M hM 0 (by norm_num) 7 (0, 0) (3, 2)⟩⟩

end Anderson2D
