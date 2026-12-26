module

public import AndersonEdge.Join.Premise
public import AndersonEdge.Period.Contract

/-!
# The outputs of the growing range

The periodic test of §66.3 [ss:growing:3] with the size of its period, and what follows from it: the
premise of §67 [unified-test] and (66.1) [disp:growing:1] at both edges.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- The periodic test of §66.3 [ss:growing:3] with the size of its period: the scaled side `N` has
`|log N - C_N v| ≤ K`. The constants precede the energy and the mesh. -/
def GrowPeriod : Prop :=
  ∃ CN K v₀ : ℝ, 1 ≤ CN ∧ 0 ≤ K ∧ ∀ v lam : ℝ, v₀ ≤ v → 0 < lam →
    2 * Real.pi * v ≤ Real.log (1 / lam) → ∃ (m : ℕ) (_ : NeZero m),
      |Real.log (m * lam) - CN * v| ≤ K ∧ PeriodTest lam v (1 / 16) 40 m

/-- The premise of §67 [unified-test] at growing shifted energy. -/
theorem growTest_of_period (h : GrowPeriod) : GrowTest := by
  obtain ⟨CN, K, v₀, hCN, hK, H⟩ := h
  refine ⟨CN, K, max v₀ 0, by linarith, hK, fun v lam hv hlam hl => ?_⟩
  obtain ⟨hv0, hv1⟩ := max_le_iff.1 hv
  obtain ⟨m, hm, h1, h2⟩ := H v lam hv0 hlam hl
  have := abs_le.1 h1
  exact ⟨m, hm, by nlinarith, by linarith, h2⟩

end AndersonEdge
