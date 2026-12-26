module

public import AndersonEdge.Lower.Levels
public import Anderson2D.TwoGauss.Bordered

/-!
# The weighted labels of a candidate

The weights of §38.1 [sub:growth-1] on the nominal boxes of a candidate, and the centered
compression `Z − g[w]` of `Z = XᵗGX`. A label is a box, so the weights and the scalar do not depend
on the site of the label.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.TwoGauss

noncomputable section

namespace AndersonEdge

/-- The centered matrix `Z̃ = Z − g[w]` of §38.2 [sub:growth-2], `Z = W^{1/2}CW^{1/2}`. -/
def cenA {N : ℕ} (w : Fin N → ℝ) (C : Matrix (Fin N) (Fin N) ℂ) (g : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  weightA w C - rdiag fun j => g * w j

/-- The weights and the scalar of §38.1 [sub:growth-1]: `∑w_j ≤ u^{1.1}`, `log n = O(H₀ + log u)`,
and either `max w_j ≤ u^{C₁}e^{−L}` (the fine mesh) or `g = 0` (the literal case). -/
structure LabelFam (C₁ u : ℝ) {N : ℕ} (w : Fin N → ℝ) (g : ℝ) : Prop where
  /-- The weights are positive, because of the floor. -/
  pos : ∀ j, 0 < w j
  /-- The total weight. -/
  total : ∑ j, w j ≤ u ^ (1.1 : ℝ)
  /-- The number of labels. -/
  count : Real.log N ≤ C₁ * (Real.log u + Lower.sizeCut u)
  /-- The scalar is polynomial. -/
  scalar : |g| ≤ u ^ C₁
  /-- The fine case and the literal case. -/
  case : (∀ j, w j ≤ u ^ C₁ * Real.exp (-Lower.listCost u)) ∨ g = 0

/-- `‖g[w]‖ ≤ 1/32` and `‖g[w]‖_HS ≤ 1`, before (38.7) [eq:L33]. -/
theorem labelFam_small (C₁ : ℝ) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∀ (N : ℕ) (w : Fin N → ℝ)
    (g : ℝ), LabelFam C₁ u w g → (∀ j, |g| * w j ≤ 1 / 32) ∧ g ^ 2 * ∑ j, w j ^ 2 ≤ 1 := by
  have hε : (0 : ℝ) < Lower.fineExp := by norm_num [Lower.fineExp]
  obtain ⟨u₁, h₁⟩ := Lower.log_pow_absorb (C := 3 * |C₁| + 4) (η := 1) (g := 2 * Lower.fineExp) 1
    one_pos (by linarith)
  refine ⟨max (Real.exp 1) u₁, (Real.one_le_exp zero_le_one).trans (le_max_left _ _),
    fun u hu N w g h => ?_⟩
  obtain ⟨hue, k₁⟩ := max_le_iff.1 hu
  have hu0 : 0 < u := (Real.exp_pos 1).trans_le hue
  have hΛ : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hue
  have a₁ : (3 * |C₁| + 4) * Real.log u ≤ Lower.listCost u := by
    have := h₁ u k₁ 0 (2 * Lower.fineExp) (by linarith)
    simpa only [Lower.listCost, pow_one, Real.rpow_zero, mul_one, one_mul] using this
  have hCΛ : C₁ * Real.log u ≤ |C₁| * Real.log u :=
    mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith)
  have hCΛ' : 0 ≤ |C₁| * Real.log u := by positivity
  have hpow : ∀ a : ℝ, u ^ a = Real.exp (a * Real.log u) := fun a => by
    rw [Real.rpow_def_of_pos hu0, mul_comm]
  rcases h.case with hw | hg
  · have hS := h.scalar
    have hT := h.total
    have b₁ : ∀ j, |g| * w j ≤ Real.exp (2 * C₁ * Real.log u - Lower.listCost u) := fun j => by
      calc |g| * w j ≤ u ^ C₁ * (u ^ C₁ * Real.exp (-Lower.listCost u)) :=
            mul_le_mul hS (hw j) (h.pos j).le (Real.rpow_nonneg hu0.le _)
        _ = Real.exp (2 * C₁ * Real.log u - Lower.listCost u) := by
            rw [hpow, ← Real.exp_add, ← Real.exp_add]
            ring_nf
    constructor
    · intro j
      refine (b₁ j).trans ?_
      have h32 : (32 : ℝ) ≤ Real.exp 4 := by
        have h2 : (2.5 : ℝ) ≤ Real.exp 1 :=
          le_trans (by norm_num) (Real.quadratic_le_exp_of_nonneg zero_le_one)
        calc (32 : ℝ) ≤ 2.5 ^ 4 := by norm_num
          _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
          _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
      calc Real.exp (2 * C₁ * Real.log u - Lower.listCost u) ≤ Real.exp (-4) :=
            Real.exp_le_exp.2 (by linarith)
        _ = (Real.exp 4)⁻¹ := Real.exp_neg 4
        _ ≤ 1 / 32 := by rw [one_div]; exact inv_anti₀ (by norm_num) h32
    · calc g ^ 2 * ∑ j, w j ^ 2 = ∑ j, |g| * w j * (|g| * w j) := by
            rw [Finset.mul_sum, ← sq_abs g]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j, Real.exp (2 * C₁ * Real.log u - Lower.listCost u) * (|g| * w j) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (b₁ j) (mul_nonneg (abs_nonneg g) (h.pos j).le)
        _ = Real.exp (2 * C₁ * Real.log u - Lower.listCost u) * (|g| * ∑ j, w j) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ Real.exp (2 * C₁ * Real.log u - Lower.listCost u) * (u ^ C₁ * u ^ (1.1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hS hT
              (Finset.sum_nonneg fun j _ => (h.pos j).le) (Real.rpow_nonneg hu0.le _))
              (Real.exp_pos _).le
        _ = Real.exp ((3 * C₁ + 1.1) * Real.log u - Lower.listCost u) := by
            rw [hpow, hpow, ← Real.exp_add, ← Real.exp_add]
            ring_nf
        _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  · subst hg
    norm_num

end AndersonEdge
