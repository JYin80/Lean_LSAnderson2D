module

public import AndersonEdge.Global.Main
public import AndersonEdge.Assembly.MarkedDecay
public import AndersonEdge.Final.Grow
public import AndersonEdge.Final.Last

/-!
# Points at which the hypotheses of Corollary 9 hold

Corollary 9 [cor:global] with both premises, (67.1) [eq:commonblock] on the growing strip and on
bounded strips, supplied by proved statements: the decay at all energies on the torus of side `2001`
at distance `1000` and on the plane at distance `5`, and the whole statement.
-/

@[expose] public section

-- every declaration of this file is a private helper of the examples
set_option linter.privateModule false

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Inst

/-! ### The decay on the whole axis -/

/-- The bound at some `λ ≤ 1/4`, on the torus and on the plane. -/
example : ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧ lam ≤ 1 / 4 ∧
    ∫⁻ ω, torusVar (invDisorder lam) Set.univ (0 : Site 2001) (1000, 0) ω ∂noiseLaw 2001 ≤
      ENNReal.ofReal (C * Real.exp (-1 * Real.exp (-C * invDisorder lam) *
        torusDist (0 : Site 2001) (1000, 0))) ∧
    ∫⁻ ω, (planeKernel (invDisorder lam) ω (5, 0) (0, 0)).variation Set.univ ∂planeLaw ≤
      ENNReal.ofReal (C * Real.exp (-1 * Real.exp (-C * invDisorder lam) *
        planeDist (0, 0) (5, 0))) := by
  obtain ⟨C, lam, hC, hl, hl', H⟩ :=
    var_univ (commonUpper_of upper_stmt growTest) (boundedUpper_of lastTest)
  exact ⟨C, lam, hC, hl, hl', H lam hl le_rfl (.torus 2001 (by norm_num)) 0 (1000, 0),
    H lam hl le_rfl .plane (0, 0) (5, 0)⟩

/-! ### The whole statement -/

/-- Corollary 9 [cor:global] with no premise left. -/
example : GlobalTarget :=
  global_of (commonUpper_of upper_stmt growTest) (boundedUpper_of lastTest)

end AndersonEdge.Inst
