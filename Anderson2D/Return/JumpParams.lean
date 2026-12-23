module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Parameter inequalities of the common jump

Eventual inequalities in `M` for powers and logarithms, and the exponent rows of §15.1 and of
Lemma 10 [co:source]: for all large `M` the smallness conditions of the continuation, the
bound of the installed field and the comparison with `ξ = M^{−b_j}` hold.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace Anderson2D.CommonJump

/-- Eventually `A ≤ M^e` for `e > 0`. -/
theorem ev_rpow_ge {e : ℝ} (he : 0 < e) (A : ℝ) : ∀ᶠ M : ℝ in atTop, A ≤ M ^ e :=
  (tendsto_rpow_atTop he).eventually_ge_atTop A

/-- Eventually `log M ≤ M^e` for `e > 0`. -/
theorem ev_log_le {e : ℝ} (he : 0 < e) : ∀ᶠ M : ℝ in atTop, Real.log M ≤ M ^ e := by
  filter_upwards [(isLittleO_log_rpow_atTop he).bound one_pos, eventually_ge_atTop (1 : ℝ)]
    with M hM hM1
  rw [Real.norm_of_nonneg (Real.log_nonneg hM1),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) e), one_mul] at hM
  exact hM

/-- Eventually `A (1 + log M) M^{-e} ≤ 1` for `e > 0`. -/
theorem ev_small {e : ℝ} (he : 0 < e) (A : ℝ) :
    ∀ᶠ M : ℝ in atTop, A * (1 + Real.log M) * M ^ (-e) ≤ 1 := by
  have he2 : 0 < e / 2 := by linarith
  filter_upwards [ev_log_le he2, ev_rpow_ge he2 (2 * |A| + 1), eventually_ge_atTop (1 : ℝ)]
    with M hlog hbig hM1
  have hM0 : 0 < M := by linarith
  set y := M ^ (e / 2) with hy
  have hypos : 0 < y := Real.rpow_pos_of_pos hM0 _
  have hsq : M ^ e = y ^ 2 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
  rw [Real.rpow_neg hM0.le, hsq, ← div_eq_mul_inv, div_le_one (by positivity)]
  have h1 : 0 ≤ 1 + Real.log M := by have := Real.log_nonneg hM1; linarith
  calc A * (1 + Real.log M) ≤ |A| * (1 + Real.log M) :=
        mul_le_mul_of_nonneg_right (le_abs_self A) h1
    _ ≤ |A| * (2 * y) := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg A]) (abs_nonneg A)
    _ ≤ y * y := by nlinarith [abs_nonneg A]
    _ = y ^ 2 := by ring

/-- The exponents of §15.1 and Lemma 10 [co:source] (`κ_w = 10⁻⁷/32`, `b_c = .0002/32`,
`b_j = .0001/32`, `b_s = .00009/32`, `d = 10⁻¹⁰`) with `δ = M^{-b_c}`, `t_* = δ M^{50κ_w}`,
`ρ = M^{5κ_w}`, `K_Q = A₀(1 + log M)`: for all large `M` the smallness hypotheses of
`continuation` hold, `4ρ(δ + t_*) ≤ M^{-b_s}`, `t_* ≤ ζ = M^{-3b_s/4}`, and
`δ M^{65κ_w}`, `δ M^{90κ_w + 4d}` are at most `ξ = M^{-b_j}`. -/
theorem jump_eventually {C₀ A₀ : ℝ} (hC₀ : 0 < C₀) (hA₀ : 0 < A₀) :
    ∀ᶠ M : ℝ in atTop,
      C₀ * (A₀ * (1 + Real.log M)) * M ^ (5 / 320000000 : ℝ) *
          (M ^ (-(1 / 160000) : ℝ) + M ^ (-(1 / 160000) : ℝ) * M ^ (50 / 320000000 : ℝ)) ≤ 1 ∧
      C₀ * (A₀ * (1 + Real.log M)) * M ^ (5 / 320000000 : ℝ) * M ^ (-(1 / 160000) : ℝ) ≤
          M ^ (-(1 / 160000) : ℝ) * M ^ (50 / 320000000 : ℝ) ∧
      4 * M ^ (5 / 320000000 : ℝ) *
          (M ^ (-(1 / 160000) : ℝ) + M ^ (-(1 / 160000) : ℝ) * M ^ (50 / 320000000 : ℝ)) ≤
        M ^ (-(9 / 3200000) : ℝ) ∧
      M ^ (-(1 / 160000) : ℝ) * M ^ (50 / 320000000 : ℝ) ≤ M ^ (-(3 / 4 * (9 / 3200000)) : ℝ) ∧
      M ^ (-(1 / 160000) : ℝ) * M ^ (65 / 320000000 : ℝ) ≤ M ^ (-(1 / 320000) : ℝ) ∧
      M ^ (-(1 / 160000) : ℝ) * M ^ (90 / 320000000 + 4 / 10 ^ 10 : ℝ) ≤
        M ^ (-(1 / 320000) : ℝ) := by
  filter_upwards [ev_small (e := 1 / 160000 - 55 / 320000000) (by norm_num) (2 * C₀ * A₀),
    ev_small (e := 45 / 320000000) (by norm_num) (C₀ * A₀),
    ev_small (e := 1 / 160000 - 55 / 320000000 - 9 / 3200000) (by norm_num) 8,
    eventually_ge_atTop (1 : ℝ)] with M h1 h2 h3 hM1
  have hM0 : 0 < M := by linarith
  have hlog : 0 ≤ Real.log M := Real.log_nonneg hM1
  have radd : ∀ a b : ℝ, M ^ a * M ^ b = M ^ (a + b) := fun a b => (Real.rpow_add hM0 a b).symm
  have mono : ∀ a b : ℝ, a ≤ b → M ^ a ≤ M ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hM1 h
  have pos : ∀ a : ℝ, 0 < M ^ a := fun a => Real.rpow_pos_of_pos hM0 a
  have ht : M ^ (-(1 / 160000) : ℝ) * M ^ (50 / 320000000 : ℝ) =
      M ^ (-(1 / 160000) + 50 / 320000000 : ℝ) := radd _ _
  have hδt : M ^ (-(1 / 160000) : ℝ) + M ^ (-(1 / 160000) : ℝ) * M ^ (50 / 320000000 : ℝ) ≤
      2 * M ^ (-(1 / 160000) + 50 / 320000000 : ℝ) := by
    rw [ht]; have := mono (-(1 / 160000)) (-(1 / 160000) + 50 / 320000000) (by norm_num)
    linarith
  have hρδt : M ^ (5 / 320000000 : ℝ) * (2 * M ^ (-(1 / 160000) + 50 / 320000000 : ℝ)) =
      2 * M ^ (-(1 / 160000 - 55 / 320000000) : ℝ) := by
    rw [mul_left_comm, radd]; norm_num
  have hKQ : 0 ≤ C₀ * (A₀ * (1 + Real.log M)) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc C₀ * (A₀ * (1 + Real.log M)) * M ^ (5 / 320000000 : ℝ) *
          (M ^ (-(1 / 160000) : ℝ) + M ^ (-(1 / 160000) : ℝ) * M ^ (50 / 320000000 : ℝ))
        ≤ C₀ * (A₀ * (1 + Real.log M)) *
            (M ^ (5 / 320000000 : ℝ) * (2 * M ^ (-(1 / 160000) + 50 / 320000000 : ℝ))) := by
          rw [mul_assoc]; gcongr
      _ = 2 * C₀ * A₀ * (1 + Real.log M) * M ^ (-(1 / 160000 - 55 / 320000000) : ℝ) := by
          rw [hρδt]; ring
      _ ≤ 1 := h1
  · rw [ht, mul_assoc, radd]
    have hq : (-(1 / 160000) + 50 / 320000000 : ℝ) =
        (5 / 320000000 + -(1 / 160000)) + 45 / 320000000 := by norm_num
    rw [hq, ← radd (5 / 320000000 + -(1 / 160000))]
    have h2' : C₀ * A₀ * (1 + Real.log M) ≤ M ^ (45 / 320000000 : ℝ) := by
      have := h2; rw [Real.rpow_neg hM0.le, ← div_eq_mul_inv,
        div_le_one (pos _)] at this; exact this
    calc C₀ * (A₀ * (1 + Real.log M)) * M ^ (5 / 320000000 + -(1 / 160000) : ℝ)
        = (C₀ * A₀ * (1 + Real.log M)) * M ^ (5 / 320000000 + -(1 / 160000) : ℝ) := by ring
      _ ≤ M ^ (45 / 320000000 : ℝ) * M ^ (5 / 320000000 + -(1 / 160000) : ℝ) := by
          gcongr
      _ = _ := by ring
  · calc 4 * M ^ (5 / 320000000 : ℝ) *
          (M ^ (-(1 / 160000) : ℝ) + M ^ (-(1 / 160000) : ℝ) * M ^ (50 / 320000000 : ℝ))
        ≤ 4 * (M ^ (5 / 320000000 : ℝ) * (2 * M ^ (-(1 / 160000) + 50 / 320000000 : ℝ))) := by
          rw [mul_assoc]; gcongr
      _ = 8 * M ^ (-(1 / 160000 - 55 / 320000000) : ℝ) := by rw [hρδt]; ring
      _ = 8 * (1 + 0) * M ^ (-(1 / 160000 - 55 / 320000000 - 9 / 3200000) : ℝ) *
            M ^ (-(9 / 3200000) : ℝ) := by
          rw [mul_assoc _ (M ^ _), radd]; norm_num
      _ ≤ 8 * (1 + Real.log M) * M ^ (-(1 / 160000 - 55 / 320000000 - 9 / 3200000) : ℝ) *
            M ^ (-(9 / 3200000) : ℝ) := by
          gcongr
      _ ≤ 1 * M ^ (-(9 / 3200000) : ℝ) := by gcongr
      _ = _ := one_mul _
  · rw [ht]; exact mono _ _ (by norm_num)
  · rw [radd]; exact mono _ _ (by norm_num)
  · rw [radd]; exact mono _ _ (by norm_num)

end Anderson2D.CommonJump
