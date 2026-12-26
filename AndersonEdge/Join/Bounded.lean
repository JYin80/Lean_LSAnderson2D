module

public import AndersonEdge.Join.Premise
public import AndersonEdge.Join.Window

/-!
# The upper tail on bounded strips

(67.1) [eq:commonblock], (67.2) [eq:commonupper], the spectral statement and the upper quantile on a
bounded strip, with bounded `T` and a bounded common side, from the periodic test of
§65.5 [ss:last-scale:5].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- **The bounds of §67 [unified-test] on bounded strips.** `C` and `c` do not depend on the strip;
then `U`; then the common side `N` and the threshold in `λ`; the quantile `D₀` of a relative
intensity `ε` comes after `ε` and is uniform in `λ`, the sign, the Borel set in the strip and the
space. The relative tail has no condition on the side of the torus. -/
def BoundedUpperStmt : Prop :=
  ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ U : ℝ, 0 ≤ U → ∃ N lam₀ : ℝ, 0 < N ∧ 0 < lam₀ ∧ lam₀ ≤ 1 / 4 ∧
    (∀ lam sg : ℝ, 0 < lam → lam ≤ lam₀ → IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J →
      J ⊆ Set.Icc (-U) U → PlaneLocalized (invDisorder lam) (branchSet sg lam J) ∧
        ∀ X : Space, X.SideGE (10 * N / lam) → CommonBounds C c lam (2 + U) N sg J X) ∧
    ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℝ, 12 * N ≤ D₀ ∧ ∀ lam sg : ℝ, 0 < lam → lam ≤ lam₀ →
      IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J → J ⊆ Set.Icc (-U) U → 0 < volume J →
        ∀ X : Space, ∀ D : ℝ, D₀ ≤ D →
          X.IntensityTail (invDisorder lam) (branchSet sg lam J) (fun _ r => D < lam * r) ε

/-- §67 [unified-test], "Bounded strips", from the periodic test of §65.5 [ss:last-scale:5]. -/
theorem boundedUpper_of (h : LastTest) : BoundedUpperStmt := by
  obtain ⟨C, c, r₀, hC, hc, hr₀, HO⟩ := window_outputs
  refine ⟨C, c, hC, hc, fun U hU => ?_⟩
  obtain ⟨N, lam₀, hN, h0, h1, HW⟩ := bounded_window h (C := C) (by linarith) hU r₀
  have hN0 : 0 < N := hr₀.trans_le hN
  refine ⟨N, lam₀, hN0, h0, h1, fun lam sg hlam hl hsg J hJ hJU => ?_, fun ε hε => ?_⟩
  · obtain ⟨o1, o2, _⟩ := HO sg lam (2 + U) N hsg J (HW lam J hlam hl hJ hJU) hN
    exact ⟨o1, o2⟩
  · obtain ⟨D₀, hD₀, HD⟩ := tail_bounded C (2 + U) hN0 hε
    refine ⟨D₀, hD₀, fun lam sg hlam hl hsg J hJ hJU hv X D hD => ?_⟩
    refine ((HO sg lam (2 + U) N hsg J (HW lam J hlam hl hJ hJU) hN).2.2 hv X D
      (hD₀.trans hD)).mono ?_ ((measurableSet_branchSet_iff hsg hlam J).2 hJ)
      (fun r => MeasurableSet.const _) (fun _ _ _ h => h) (HD D hD)
    unfold invDisorder
    positivity

end AndersonEdge
