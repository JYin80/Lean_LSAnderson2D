module

public import AndersonEdge.Assembly.Endpoints
public import AndersonEdge.Removal.Masked

/-!
# The gates of the upper bound

(59.5) [eq:C37] in the form that the passage to (P) [eq:upper] reads, and this passage.
-/

@[expose] public section

open MeasureTheory
open Anderson2D.Transmission Anderson2D.Sampling

noncomputable section

namespace AndersonEdge

/-- **(59.5) [eq:C37] for the Gaussian field**, §§59.1, 59.2: for every power `B₀` there are `C_N`
and thresholds such that, at every distance `0 ≤ d ≤ d₀` to the edge and at the size
`K = edgeScale M (4 − d)`, there is an even side `N` between `e^{C_NK}` and `2e^{C_NK}` on which the
scattering entry between two probes of strength `N^{−2}` at distance at least `N/20` has half moment
at most `CN^{−B₀−1}`. The side of §44.1 is `N = P_*⌈e^{C_NK}/P_*⌉` with the even pitch `P_*`; only
its parity and its two bounds are kept. -/
def MarkedDecay : Prop :=
  ∀ B₀ : ℝ, 1 ≤ B₀ → ∃ C CN d₀ M₀ : ℝ, 0 < C ∧ 1 ≤ CN ∧ 0 < d₀ ∧ 1 ≤ M₀ ∧ ∀ M d : ℝ, M₀ ≤ M →
    0 ≤ d → d ≤ d₀ → ∃ (N : ℕ) (_ : NeZero N), Even N ∧
      Real.exp (CN * edgeScale M (4 - d)) ≤ N ∧
      (N : ℝ) ≤ 2 * Real.exp (CN * edgeScale M (4 - d)) ∧
      ∀ i j : Site N, (N : ℝ) / 20 ≤ torusDist i j →
        ∫ g, ‖scatMatrix (torusHam N fun x => g x / √M) (probeStr ((N : ℝ) ^ (-2 : ℝ)) {i, j})
          (4 - d) 0 i j‖ ^ (1 / 2 : ℝ) ∂noiseLaw N ≤ C * (N : ℝ) ^ (-(B₀ + 1))

/-- **§59.3 [sub:gaussian-3]**: the removal of the probes, the negative edge on the even side, the
two cuts and the interpolation give (P) [eq:upper] from the marked decay. -/
def UpperStep : Prop := MarkedDecay → UpperStmt

/-- (P) [eq:upper] from the two gates. -/
theorem upper_of_gates (h : UpperStep) (h' : MarkedDecay) : UpperStmt := h h'

end AndersonEdge
