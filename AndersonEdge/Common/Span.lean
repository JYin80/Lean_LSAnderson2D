module

public import Anderson2D.Source.Defs
public import Anderson2D.WarmEnd.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Anderson2D.Unif.DynGenR

/-!
# The span of a list

§25.4 [sub:common-path-4]: the retained span of a list of columns, its eigenvalues, and its change
at a return.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.RLists Anderson2D.Stage

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {q r : ℕ}

/-- The two bounds of §25.4 [sub:common-path-4] on the span of `S₀D`: `D_a ≥ lo |v|²` and
`B_a ≤ H D_a` for `a = S₀Dv`, where `D_a = ‖RGa‖²` and `B_a = ‖RGa‖²_{4,c}`. -/
def SpanAt (d : RespData l) (S₀ : Matrix (Site l) (Fin q) ℝ) (D : Matrix (Fin q) (Fin r) ℝ)
    (lo H : ℝ) : Prop :=
  ∀ v : Fin r → ℝ, lo * ∑ j, v j ^ 2 ≤ Rq d (colVec (S₀ * D) v) ∧
    Real.sqrt (Fq d (colVec (S₀ * D) v)) ≤ H * Rq d (colVec (S₀ * D) v)

/-- The retained span of the list `S₀`, §25.4 [sub:common-path-4]: at least `c₂q/log(2 + q)`
orthonormal directions in the coefficients with the bounds `SpanAt`. -/
def SpanOK (d : RespData l) (S₀ : Matrix (Site l) (Fin q) ℝ) (c₂ lo H : ℝ) : Prop :=
  ∃ (r : ℕ) (D : Matrix (Fin q) (Fin r) ℝ), c₂ * (q / Real.log (2 + q)) ≤ r ∧ Dᵀ * D = 1 ∧
    SpanAt d S₀ D lo H

/-- `(x + y)⁴ ≤ 1.331x⁴ + 1331y⁴`, the inequality for the fourth norm at a return of
§25.4 [sub:common-path-4]. -/
private theorem span_pow_four {x y z : ℝ} (hz : 0 ≤ z) (h : z ≤ x + y) :
    z ^ 4 ≤ 1.331 * x ^ 4 + 1331 * y ^ 4 := by
  have h1 : z ^ 2 ≤ 1.1 * x ^ 2 + 11 * y ^ 2 := by
    nlinarith [mul_self_le_mul_self hz h, sq_nonneg (x - 10 * y)]
  nlinarith [mul_self_le_mul_self (sq_nonneg z) h1, sq_nonneg (1.1 * x ^ 2 - 10 * (11 * y ^ 2))]

/-- `‖v‖⁴_{4,c}` as the sum of the fourth powers of `|v_a|/c_a^{1/4}`, for the norm of
§25.4 [sub:common-path-4]. -/
private theorem span_fourth {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    fourthC c v = ∑ a, ‖v a / ((c a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4 := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : (c a ^ (1 / 4 : ℝ)) ^ 4 = c a := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (hc a).le (by norm_num : (4 : ℕ) ≠ 0)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hc a).le _), div_pow, h1]

/-- The jump at a return, §25.4 [sub:common-path-4]: if on the columns of the list the return
changes `‖RGa‖²` by at most `ε|a|²` and the fourth norm by at most `ε|a|`, and `ε` is small against
`lo`, then the bound `B_a ≤ .41HD_a` becomes `B_a ≤ HD_a/2` and `lo` loses the factor `1 − α`. The
two premises are the conclusions of the remote step. -/
theorem span_jump {d d' : RespData l} {S₀ : Matrix (Site l) (Fin q) ℝ}
    {D : Matrix (Fin q) (Fin r) ℝ} {lo H ε K α : ℝ} (hlo : 0 < lo) (hH : 1 ≤ H) (hε : 0 ≤ ε)
    (hα : 0 < α ∧ α ≤ 1 / 100) (hc : ∀ x, 0 < d.mass x ∧ 0 < d'.mass x)
    (hK : ∀ v : Fin r → ℝ, l2sq (colVec (S₀ * D) v) ≤ K * ∑ j, v j ^ 2)
    (h1 : ∀ v, |l2sq ((Rmat d' * d'.G) *ᵥ colVec (S₀ * D) v) -
      l2sq ((Rmat d * d.G) *ᵥ colVec (S₀ * D) v)| ≤ ε * l2sq (colVec (S₀ * D) v))
    (h2 : ∀ v, (∑ a, ‖((Rmat d' * d'.G) *ᵥ colVec (S₀ * D) v) a /
          ((d'.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) - ((Rmat d * d.G) *ᵥ colVec (S₀ * D) v) a /
          ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4) ≤ ε ^ 4 * l2sq (colVec (S₀ * D) v) ^ 2)
    (h3 : ε * K ≤ α * lo) (h4 : 2000 * (ε ^ 2 * K) ≤ lo) (h : SpanAt d S₀ D lo (0.41 * H)) :
    SpanAt d' S₀ D ((1 - α) * lo) (H / 2) := by
  intro v
  obtain ⟨hlow, hhigh⟩ := h v
  have hdiff := h1 v
  have h4th := h2 v
  have hKv := hK v
  simp only [Rq, Fq] at hlow hhigh ⊢
  rw [span_fourth (fun a => (hc a).1)] at hhigh
  rw [span_fourth (fun a => (hc a).2)]
  set a := colVec (S₀ * D) v
  set X := (Rmat d * d.G) *ᵥ a
  set X' := (Rmat d' * d'.G) *ᵥ a
  set n := ∑ j, v j ^ 2
  have hn : 0 ≤ n := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha : 0 ≤ l2sq a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hDa : 0 ≤ l2sq X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hεa : ε * l2sq a ≤ α * l2sq X :=
    calc ε * l2sq a ≤ ε * (K * n) := mul_le_mul_of_nonneg_left hKv hε
      _ = ε * K * n := by ring
      _ ≤ α * lo * n := mul_le_mul_of_nonneg_right h3 hn
      _ = α * (lo * n) := by ring
      _ ≤ α * l2sq X := mul_le_mul_of_nonneg_left hlow hα.1.le
  have hD' : (1 - α) * l2sq X ≤ l2sq X' := by linarith [(abs_le.1 hdiff).1]
  have hsmall : ε ^ 2 * l2sq a ≤ l2sq X / 2000 := by
    have h5 : ε ^ 2 * l2sq a ≤ ε ^ 2 * K * n := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hKv (sq_nonneg _)
    have h6 : 2000 * (ε ^ 2 * K) * n ≤ lo * n := mul_le_mul_of_nonneg_right h4 hn
    linarith
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ hD'
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlow (by linarith [hα.2])
  · rw [Real.sqrt_le_iff] at hhigh ⊢
    obtain ⟨-, hF⟩ := hhigh
    have hsum : ∑ x, ‖X' x / ((d'.mass x ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4 ≤
        1.331 * (∑ x, ‖X x / ((d.mass x ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4) +
          1331 * ∑ x, ‖X' x / ((d'.mass x ^ (1 / 4 : ℝ) : ℝ) : ℂ) -
            X x / ((d.mass x ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ =>
        span_pow_four (norm_nonneg _) (norm_le_norm_add_norm_sub' _ _)
    have hΔ : ε ^ 4 * l2sq a ^ 2 ≤ (l2sq X / 2000) ^ 2 := by
      have h5 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg ε) ha) hsmall 2
      calc ε ^ 4 * l2sq a ^ 2 = (ε ^ 2 * l2sq a) ^ 2 := by ring
        _ ≤ _ := h5
    have hH0 : 0 ≤ H := by linarith
    refine ⟨mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _), ?_⟩
    have h99 : 0.99 * l2sq X ≤ l2sq X' :=
      le_trans (mul_le_mul_of_nonneg_right (by norm_num; linarith [hα.2]) hDa) hD'
    have h7 : H / 2 * (0.99 * l2sq X) ≤ H / 2 * l2sq X' :=
      mul_le_mul_of_nonneg_left h99 (by linarith)
    have h8 := pow_le_pow_left₀ (mul_nonneg (by linarith) (mul_nonneg (by norm_num) hDa)) h7 2
    have h9 : l2sq X ^ 2 ≤ H ^ 2 * l2sq X ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hH)
    nlinarith

/-- The number of units and the loss, §25.4 [sub:common-path-4]: if every unit and every jump costs
the factor `1 − α` with `α ≤ η/10`, `α ≤ 1/100`, then the fraction `e^{−ηt}` of `lo` is left after
`N ≤ 2t` of them. -/
theorem span_loss {α η t : ℝ} {N : ℕ} (hα : 0 < α ∧ α ≤ 1 / 100) (hη : 10 * α ≤ η)
    (hN : (N : ℝ) ≤ 2 * t) : Real.exp (-(η * t)) ≤ (1 - α) ^ N := by
  have h1 : 0 < 1 - α := by linarith [hα.2]
  have h2 : Real.exp (-(2 * α)) ≤ 1 - α := by
    rw [← Real.le_log_iff_exp_le h1]
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h1)
    have h3 : (1 - α)⁻¹ ≤ 1 + 2 * α := by
      rw [inv_le_iff_one_le_mul₀ h1]
      nlinarith [hα.1, hα.2]
    linarith
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h2 N)
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  have ht : 0 ≤ t := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h4 : (N : ℝ) * α ≤ 2 * t * α := mul_le_mul_of_nonneg_right hN hα.1.le
  have h5 : t * (10 * α) ≤ t * η := mul_le_mul_of_nonneg_left hη ht
  have h6 : 0 ≤ t * α := mul_nonneg ht hα.1.le
  nlinarith

end AndersonEdge
