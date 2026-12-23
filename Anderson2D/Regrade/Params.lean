module

public import Anderson2D.Stage.AsmStmts

/-!
# The parameters of the estimates in two bases

The mass `𝔪 = (M⁻¹ + η_f)⁻¹` and the base `D = M^{10⁻⁴}` of §24.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Regrade

/-- `𝔪 = (M⁻¹ + η_f)⁻¹`. -/
def massM (M η : ℝ) : ℝ := (M⁻¹ + η)⁻¹

/-- The base `D = M^{10⁻⁴}` of §24. -/
def baseD (M : ℝ) : ℝ := M ^ (1e-4 : ℝ)

/-- `1/𝔪 = M⁻¹ + η_f`. -/
theorem inv_massM (M η : ℝ) : 1 / massM M η = M⁻¹ + η := by
  simp [massM]

/-- `M/2 ≤ 𝔪 ≤ M` for `0 ≤ η_f ≤ M⁻¹`. -/
theorem massM_bounds {M η : ℝ} (hM : 1 ≤ M) (h0 : 0 ≤ η) (h1 : η ≤ M⁻¹) :
    M / 2 ≤ massM M η ∧ massM M η ≤ M := by
  have hM0 : 0 < M := by linarith
  have hi : 0 < M⁻¹ := inv_pos.2 hM0
  constructor
  · rw [massM, div_eq_mul_inv, ← inv_inv M, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    rw [inv_inv]; linarith
  · rw [massM]
    calc (M⁻¹ + η)⁻¹ ≤ (M⁻¹)⁻¹ := inv_anti₀ hi (by linarith)
      _ = M := inv_inv M

/-- The base premises of a frame at `𝔟 = D`, `A_b = 10⁴`; `𝔪 = 𝔟^{A_b}` at `η_f = 0`. -/
theorem base_frame {M η : ℝ} (hM : 1 ≤ M) (h0 : 0 ≤ η) (h1 : η ≤ M⁻¹) :
    0 < baseD M ∧ baseD M ≤ 2 * massM M η ∧ massM M η ≤ baseD M ^ (1e4 : ℝ) := by
  obtain ⟨h2, h3⟩ := massM_bounds hM h0 h1
  have hM0 : 0 < M := by linarith
  refine ⟨Real.rpow_pos_of_pos hM0 _, ?_, ?_⟩
  · have : baseD M ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
    rw [Real.rpow_one] at this; linarith
  · rw [baseD, ← Real.rpow_mul hM0.le]
    norm_num
    exact h3

end Anderson2D.Regrade
