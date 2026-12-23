module

public import Anderson2D.MainDefs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Deterministic scale and clock checks
The auxiliary return construction uses different physical and scaled variances.
These identities are algebraic. They make no claim about a stopped evolution.
-/

@[expose] public section

namespace Anderson2D

/-- The logarithm is truncated before adding one. -/
theorem one_le_height (M v : ℝ) : 1 ≤ height M v :=
  le_add_of_nonneg_right (le_max_right _ _)

/-- Uniform lower bound on the denominator gives the global upper bound on K. -/
theorem scale_bounds {M : ℝ} (hM : 0 < M) (v : ℝ) :
    0 < scale M v ∧ scale M v ≤ M := by
  have h := one_le_height M v
  exact ⟨div_pos hM (lt_of_lt_of_le zero_lt_one h), div_le_self hM.le h⟩

/-- Exact formula at the saddle energy. -/
theorem scale_zero {M : ℝ} (hM : 1 ≤ M) :
    scale M 0 = M / (1 + Real.log M) := by
  simp [scale, height, max_eq_left (Real.log_nonneg hM)]

/-- In a cyclic factor wrap around in either direction. -/
theorem torusDist_self {l : ℕ} [NeZero l] (x : Site l) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

end Anderson2D
