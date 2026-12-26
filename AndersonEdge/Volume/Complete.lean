module

public import AndersonEdge.Volume.Distance
public import AndersonEdge.Scaling.Complete
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Completeness in the bounded-Lipschitz distance

"Completeness gives the limit", §69.5 [ss:limit:5]: a sequence of finite measures on a complete
separable metric space that is Cauchy in the bounded-Lipschitz distance has a limit, with the rate
of the sequence.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Completeness, §69.5 [ss:limit:5].** A Cauchy sequence of finite measures in the
bounded-Lipschitz distance has a limit, and the limit keeps the rate. -/
theorem blDist_complete {μ : ℕ → Measure X} [∀ n, IsFiniteMeasure (μ n)] {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (h : ∀ n k, n ≤ k → blDist (μ n) (μ k) ≤ ε n) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ∀ n, blDist (μ n) ν ≤ ε n := by
  have key : ∀ n k, n ≤ k → ∀ G : X → ℝ, IsBLTest G →
      |∫ x, G x ∂μ n - ∫ x, G x ∂μ k| ≤ ε n :=
    fun n k hnk => (blDist_le_iff (μ n) (μ k)).1 (h n k hnk)
  obtain ⟨ν, hν, -⟩ := finite_complete
      (μ := fun n => (⟨μ n, inferInstance⟩ : FiniteMeasure X)) fun δ hδ => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hε.eventually_le_const hδ)
    refine ⟨N, fun i hi j hj G hG => ?_⟩
    rcases le_total i j with hij | hij
    · exact (key i j hij G hG).trans (hN i hi)
    · rw [abs_sub_comm]
      exact (key j i hij G hG).trans (hN j hj)
  refine ⟨ν, inferInstance, fun n => (blDist_le_iff (μ n) (ν : Measure X)).2 fun G hG => ?_⟩
  exact finite_rate hν (μ n) ((eventually_ge_atTop n).mono fun j hj G hG => key n j hj G hG) hG

end AndersonEdge
