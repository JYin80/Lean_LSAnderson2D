module

public import Anderson2D.Comparison.MaskLaw
public import Anderson2D.Scatter.Copies
public import Anderson2D.Scatter.Trace

/-!
# The drift of the block energy under one closure, (46.11)

Closing a copy outside a set `R` with a fresh phase raises the block energy `A_R` in mean by at
most `2|μ_a| Σ_{i ∈ R} |s_{ia}|²` (§46.2, (46.11) [eq:SD4]).
-/

@[expose] public section

open MeasureTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Comparison

open Anderson2D.Transmission

/-- (46.11): closing a copy `a ∉ R` with a phase drawn from `ν` raises
`A_R(z)` in mean by at most `2 |μ_a| ‖g‖²`, `g = S_{R a}`, `μ_a` the mean update coefficient. -/
theorem annulus_drift {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Matrix ι ι ℂ}
    (hs : s ∈ unitaryGroup ι ℂ) (hsym : sᵀ = s) (R : Finset ι) (a : ι) (ha : a ∉ R) {β : ℝ}
    (hβ : 0 < β) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∫ y, blockEnergy (redheffer s a (closePhase β y)) R ∂ν - blockEnergy s R ≤
      2 * ‖closeMean ν β (s a a)‖ * ∑ i ∈ R, ‖s i a‖ ^ 2 := by
  have h := trace_drift_le hs hsym (fun x => if x ∈ R then (1 : ℝ) else 0) a (by simp [ha]) hβ ν
  have hsum : ∑ i, (if i ∈ R then (1 : ℝ) else 0) ^ 2 * ‖s i a‖ ^ 2 =
      ∑ i ∈ R, ‖s i a‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ R)]
    have h1 : ∑ i ∈ Finset.univ.filter (· ∈ R),
        (if i ∈ R then (1 : ℝ) else 0) ^ 2 * ‖s i a‖ ^ 2 = ∑ i ∈ R, ‖s i a‖ ^ 2 := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun i hi => by simp [hi]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ R),
        (if i ∈ R then (1 : ℝ) else 0) ^ 2 * ‖s i a‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp [(Finset.mem_filter.1 hi).2]
    rw [h1, h2, add_zero]
  unfold blockEnergy
  rw [integral_div]
  rw [hsum] at h
  linarith

end Anderson2D.Comparison
