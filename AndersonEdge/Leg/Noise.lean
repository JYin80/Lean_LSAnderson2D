module

public import Anderson2D.Flow.LocalDrift
public import Anderson2D.Flow.BaseGenerator
public import Anderson2D.Spatial.StoppedRunSteps
public import Anderson2D.Stage.ConjActiveDil

/-!
# The equation of the resolvent, the noise and the local gain on the drift

§14.2 [sub:local-2]: the exact equations (14.2) [eq:F21], the covariance bounds (14.3) [eq:F22] and
the drift bounds (14.5) [eq:F24].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The third equation of (14.2) [eq:F21]: `B = 𝐄(D_ξ C D_ξ − D_Z C D_Z)`, with `ξ = Z − w` and
`D_x` the diagonal matrix of `x`. -/
theorem drift_matrix (d : RespData l) (hdet : IsUnit (1 - d.Qd).det) :
    (∀ j, d.ξ j = d.Zdir j - d.u j) ∧
      d.B = ∑ j, (diagonal (d.ξ j) * d.C * diagonal (d.ξ j) -
        diagonal (d.Zdir j) * d.C * diagonal (d.Zdir j)) := by
  have hS : d.S = 1 + d.S * d.Qd := by
    have h : d.S * (1 - d.Qd) = 1 := Matrix.nonsing_inv_mul _ hdet
    rw [Matrix.mul_sub, Matrix.mul_one] at h
    exact sub_eq_iff_eq_add.mp h
  have hξ : ∀ j, d.ξ j = d.Zdir j - d.u j := fun j => by
    unfold RespData.ξ RespData.u
    rw [sub_neg_eq_add]
    conv_lhs => rw [hS]
    rw [add_mulVec, one_mulVec]
  refine ⟨hξ, ?_⟩
  unfold RespData.B
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hξ j, Pi.sub_def, ← diagonal_sub]
  noncomm_ring

/-- (14.3) [eq:F22] with explicit constants: the covariances of `ξ` and `w` tested with a complex
field, and the pointwise covariance of `w`. -/
theorem noise_covariance {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {E q J : ℝ}
    (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (hq : 0 ≤ q ∧ q < 1)
    (hQ : OpNormLe (analyticQ d.G d.β) q) (hJ : d.J 0 ≤ J) :
    (∀ h : Site l → ℂ, (∑ j, ‖∑ a, (d.mass a : ℂ) * h a * d.ξ j a‖ ^ 2) +
        ∑ j, ‖∑ a, (d.mass a : ℂ) * h a * d.u j a‖ ^ 2 ≤
      2 / (1 - q) ^ 2 / d.m * ∑ a, d.mass a * ‖h a‖ ^ 2) ∧
      ∀ a, ∑ j, ‖d.u j a‖ ^ 2 ≤ J / (1 - q) ^ 2 / d.m := by
  obtain ⟨h1, h2, h3, -⟩ := resp_white hH.1 hH.2 d hm hβ hν hG hq hQ
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have hmass : ∀ a, 0 ≤ d.mass a := fun a =>
    mul_nonneg (div_nonneg hβ.le hm.le) (sq_nonneg _)
  refine ⟨fun h => ?_, fun a => ?_⟩
  · have hX : 0 ≤ ∑ a, d.mass a * ‖h a‖ ^ 2 :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hmass a) (sq_nonneg _)
    have hq2 : q ^ 2 ≤ 1 := by nlinarith [hq.1, hq.2]
    have e : 2 / (1 - q) ^ 2 / d.m * (∑ a, d.mass a * ‖h a‖ ^ 2) =
        (∑ a, d.mass a * ‖h a‖ ^ 2) / (d.m * (1 - q) ^ 2) +
          (∑ a, d.mass a * ‖h a‖ ^ 2) / (d.m * (1 - q) ^ 2) := by
      field_simp
      ring
    rw [e]
    refine (add_le_add (h1 h) (h2 h)).trans (add_le_add le_rfl ?_)
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hX hq2) (by positivity)
  · have hJ0 : ∑ b, d.mass b * d.D a b ^ 2 ≤ J := by
      refine le_trans ?_ hJ
      unfold RespData.J
      refine le_trans (le_of_eq ?_) (le_ciSup (Set.finite_range _).bddAbove a)
      exact Finset.sum_congr rfl fun b _ => by rw [Nat.mul_zero, pow_zero, mul_one]
    have e : J / (1 - q) ^ 2 / d.m = J / (d.m * (1 - q) ^ 2) := by rw [div_div, mul_comm]
    rw [e]
    exact (h3 a).trans (div_le_div_of_nonneg_right hJ0 (by positivity))

end AndersonEdge
