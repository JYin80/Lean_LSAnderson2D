module

public import Anderson2D.Unif.Uniform

/-!
# One step of a run carries the pre-return bounds

From a node in its guard to the next node (§6.1.3, the continuity at the stop of a leg, §18.2
[re:uniform]): the entry cap, the moments `J₀ + J_{2n}`, the weighted cell bounds at order `n`
and the source bounds through order `m₀` pass to the next state with a factor two, once the
mesh exponent `A_F` is large in terms of `n` and `m₀`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Probe

noncomputable section

namespace Anderson2D.Unif

/-! ### Scalar and weighted-norm tools -/

section Tools

variable {l : ℕ} [NeZero l]

/-- `e^x ≤ 1 + 2x` for `0 ≤ x ≤ 1/2`. -/
private theorem stepCarry_exp_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    simp
  · have h2 := Real.exp_bound_div_one_sub_of_interval' h (by linarith)
    have h3 : 1 / (1 - x) ≤ 1 + 2 * x := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith

/-- The torus has `L²` sites. -/
private theorem stepCarry_card : (Finset.univ : Finset (Site l)).card = l ^ 2 := by
  rw [Finset.card_univ, Fintype.card_prod, ZMod.card, sq]

/-- A sum over the sites of terms at most `B ≥ 0` is at most `UB` when `L² ≤ U`. -/
private theorem stepCarry_sum_le {U B : ℝ} (hl : (l : ℝ) ^ 2 ≤ U) (hB : 0 ≤ B)
    (f : Site l → ℝ) (hf : ∀ a, f a ≤ B) : ∑ a, f a ≤ U * B := by
  calc ∑ a, f a ≤ ∑ _a : Site l, B := Finset.sum_le_sum fun a _ => hf a
    _ = (l : ℝ) ^ 2 * B := by
        rw [Finset.sum_const, stepCarry_card, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ U * B := mul_le_mul_of_nonneg_right hl hB

/-- The fourth power of `‖u‖_{4,c}` is `∑ c⁻¹|u|⁴`, for positive weights `c`. -/
private theorem stepCarry_w4_pow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (u : Site l → ℂ) :
    wNorm 4 c u ^ 4 = ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 := by
  have e : ∀ a, c a ^ (1 - (4 : ℝ) / 2) * ‖u a‖ ^ (4 : ℝ) = (c a)⁻¹ * ‖u a‖ ^ 4 := fun a => by
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hS : 0 ≤ ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (inv_nonneg.2 (hc a).le) (by positivity)
  unfold wNorm
  simp only [e]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

/-- `‖u‖_{p,c} ≥ 0` for positive weights `c`. -/
private theorem stepCarry_w_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (u : Site l → ℂ) : 0 ≤ wNorm p c u :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The fourth power of `‖x‖_{4/3,c}` is the cube of `∑ c^{1/3}|x|^{4/3}`. -/
private theorem stepCarry_w43_pow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x : Site l → ℂ) :
    wNorm (4 / 3) c x ^ 4 = (∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ)) ^ 3 := by
  have hS : 0 ≤ ∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  unfold wNorm
  rw [show (1 - (4 / 3 : ℝ) / 2) = 1 / 3 by norm_num, show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num,
    ← Real.rpow_natCast, ← Real.rpow_mul hS, ← Real.rpow_natCast]
  norm_num

/-- `(x^{1/3})³ = x` for `x ≥ 0`. -/
private theorem stepCarry_cbrt_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

/-- `(r^{4/3})³ = r⁴` for `r ≥ 0`. -/
private theorem stepCarry_p43_cube {r : ℝ} (hr : 0 ≤ r) : (r ^ (4 / 3 : ℝ)) ^ 3 = r ^ 4 := by
  rw [← Real.rpow_mul_natCast hr, ← Real.rpow_natCast]
  norm_num

/-- Comparison of `‖·‖_{4,c}` under a change of weights: `c ≤ λ⁴c′` gives
`‖u‖_{4,c′} ≤ λ‖u‖_{4,c}`. -/
private theorem stepCarry_w4_mass {c c' : Site l → ℝ} (hc : ∀ a, 0 < c a) (hc' : ∀ a, 0 < c' a)
    {k : ℝ} (hk : 0 ≤ k) (h : ∀ a, c a ≤ k ^ 4 * c' a) (u : Site l → ℂ) :
    wNorm 4 c' u ≤ k * wNorm 4 c u := by
  refine le_of_pow_le_pow_left₀ four_ne_zero (mul_nonneg hk (stepCarry_w_nonneg 4 hc u)) ?_
  rw [mul_pow, stepCarry_w4_pow hc', stepCarry_w4_pow hc, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hi : (c' a)⁻¹ ≤ k ^ 4 * (c a)⁻¹ := by
    have h1 := hc a
    have h2 := hc' a
    calc (c' a)⁻¹ = (c' a)⁻¹ * c a * (c a)⁻¹ := by field_simp
      _ ≤ (c' a)⁻¹ * (k ^ 4 * c' a) * (c a)⁻¹ := by gcongr; exact h a
      _ = k ^ 4 * (c a)⁻¹ := by field_simp
  calc (c' a)⁻¹ * ‖u a‖ ^ 4 ≤ k ^ 4 * (c a)⁻¹ * ‖u a‖ ^ 4 := by gcongr
    _ = k ^ 4 * ((c a)⁻¹ * ‖u a‖ ^ 4) := by ring

/-- Comparison of `‖·‖_{4/3,c}` under a change of weights: `c ≤ λ⁴c′` gives
`‖x‖_{4/3,c} ≤ λ‖x‖_{4/3,c′}`. -/
private theorem stepCarry_w43_mass {c c' : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (hc' : ∀ a, 0 < c' a) {k : ℝ} (hk : 0 ≤ k) (h : ∀ a, c a ≤ k ^ 4 * c' a) (x : Site l → ℂ) :
    wNorm (4 / 3) c x ≤ k * wNorm (4 / 3) c' x := by
  refine le_of_pow_le_pow_left₀ four_ne_zero
    (mul_nonneg hk (stepCarry_w_nonneg (4 / 3) hc' x)) ?_
  rw [mul_pow, stepCarry_w43_pow hc', stepCarry_w43_pow hc]
  have hk4 : 0 ≤ k ^ 4 := by positivity
  set q := (k ^ 4) ^ (1 / 3 : ℝ) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hk4 _
  have hsum : ∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) ≤
      q * ∑ a, c' a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 : c a ^ (1 / 3 : ℝ) ≤ q * c' a ^ (1 / 3 : ℝ) := by
      rw [hq, ← Real.mul_rpow hk4 (hc' a).le]
      exact Real.rpow_le_rpow (hc a).le (h a) (by norm_num)
    calc c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ)
        ≤ q * c' a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg _) _)
      _ = q * (c' a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ)) := by ring
  have hS0 : 0 ≤ ∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  calc (∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ)) ^ 3
      ≤ (q * ∑ a, c' a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hS0 hsum 3
    _ = q ^ 3 * (∑ a, c' a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ)) ^ 3 := by ring
    _ = k ^ 4 * (∑ a, c' a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ)) ^ 3 := by
        rw [hq, stepCarry_cbrt_cube hk4]

/-- A coordinate of `x` is at most `‖x‖_{4/3,c}/μ` when `0 < μ ≤ min(1, c)`. -/
private theorem stepCarry_coord_le {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hμ : ∀ a, μ ≤ c a) (x : Site l → ℂ) (b : Site l) :
    ‖x b‖ ≤ wNorm (4 / 3) c x / μ := by
  rw [le_div_iff₀ hμ0]
  refine le_of_pow_le_pow_left₀ four_ne_zero (stepCarry_w_nonneg (4 / 3) hc x) ?_
  rw [stepCarry_w43_pow hc]
  have hterm : c b * ‖x b‖ ^ 4 = (c b ^ (1 / 3 : ℝ) * ‖x b‖ ^ (4 / 3 : ℝ)) ^ 3 := by
    rw [mul_pow, stepCarry_cbrt_cube (hc b).le, stepCarry_p43_cube (norm_nonneg _)]
  have hle : c b ^ (1 / 3 : ℝ) * ‖x b‖ ^ (4 / 3 : ℝ) ≤
      ∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) :=
    Finset.single_le_sum (f := fun a => c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ))
      (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Finset.mem_univ b)
  have h3 := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (hc b).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)) hle 3
  have hμ4 : μ ^ 4 ≤ μ := by
    calc μ ^ 4 = μ * μ ^ 3 := by ring
      _ ≤ μ * 1 := by gcongr; exact pow_le_one₀ hμ0.le hμ1
      _ = μ := mul_one μ
  have hx4 : 0 ≤ ‖x b‖ ^ 4 := by positivity
  calc (‖x b‖ * μ) ^ 4 = μ ^ 4 * ‖x b‖ ^ 4 := by ring
    _ ≤ c b * ‖x b‖ ^ 4 := mul_le_mul_of_nonneg_right (hμ4.trans (hμ b)) hx4
    _ ≤ _ := hterm ▸ h3

/-- A crude bound: `‖u‖_{4,c} ≤ (U/μ)B` when `|u| ≤ B`, `0 < μ ≤ min(1, c)`, `L² ≤ U`,
`1 ≤ U`. -/
private theorem stepCarry_w4_crude {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {μ U B : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hμ : ∀ a, μ ≤ c a) (hU : 1 ≤ U) (hl : (l : ℝ) ^ 2 ≤ U)
    (hB : 0 ≤ B) (u : Site l → ℂ) (hu : ∀ a, ‖u a‖ ≤ B) : wNorm 4 c u ≤ U / μ * B := by
  have hUμ : 1 ≤ U / μ := by rw [le_div_iff₀ hμ0]; linarith
  refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_
  rw [stepCarry_w4_pow hc]
  have hterm : ∀ a, (c a)⁻¹ * ‖u a‖ ^ 4 ≤ μ⁻¹ * B ^ 4 := fun a => by
    have h1 : (c a)⁻¹ ≤ μ⁻¹ := inv_anti₀ hμ0 (hμ a)
    have h2 : ‖u a‖ ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (hu a) 4
    exact mul_le_mul h1 h2 (by positivity) (inv_nonneg.2 hμ0.le)
  have hs := stepCarry_sum_le hl (by positivity) _ hterm
  have hUμ4 : U / μ ≤ (U / μ) ^ 4 := by
    calc U / μ = U / μ * 1 := (mul_one _).symm
      _ ≤ U / μ * (U / μ) ^ 3 := by gcongr; exact one_le_pow₀ hUμ
      _ = (U / μ) ^ 4 := by ring
  calc ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 ≤ U * (μ⁻¹ * B ^ 4) := hs
    _ = U / μ * B ^ 4 := by ring
    _ ≤ (U / μ) ^ 4 * B ^ 4 := by gcongr
    _ = (U / μ * B) ^ 4 := by ring

/-- `‖u‖₂ ≤ α‖w‖₂ + UB` when `|u_a| ≤ α|w_a| + B`, `L² ≤ U`, `1 ≤ U`. -/
private theorem stepCarry_l2_comb {u w : Site l → ℂ} {α B U : ℝ} (hα : 0 ≤ α) (hB : 0 ≤ B)
    (hl : (l : ℝ) ^ 2 ≤ U) (hU : 1 ≤ U) (h : ∀ a, ‖u a‖ ≤ α * ‖w a‖ + B) :
    Real.sqrt (l2sq u) ≤ α * Real.sqrt (l2sq w) + U * B := by
  set X := Real.sqrt (l2sq w) with hX
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hw0 : 0 ≤ l2sq w := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hXsq : X ^ 2 = ∑ a, ‖w a‖ ^ 2 := Real.sq_sqrt hw0
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hlU : (l : ℝ) ≤ U := by
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · rw [h0]; push_cast; linarith
    · have : (1 : ℝ) ≤ l := by exact_mod_cast h0
      nlinarith
  have hsum1 : ∑ a : Site l, ‖w a‖ ≤ X * l := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => ‖w a‖) (fun _ => (1 : ℝ))
    have hone : Real.sqrt (∑ _a : Site l, (1 : ℝ) ^ 2) = l := by
      rw [Finset.sum_const, stepCarry_card, nsmul_eq_mul]
      push_cast
      rw [one_pow, mul_one, Real.sqrt_sq hl0]
    simp only [mul_one] at hcs
    rw [hone] at hcs
    exact hcs
  have hsq : ∑ a, ‖u a‖ ^ 2 ≤ (α * X + l * B) ^ 2 := by
    calc ∑ a, ‖u a‖ ^ 2 ≤ ∑ a, (α * ‖w a‖ + B) ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h a) 2
      _ = α ^ 2 * (∑ a, ‖w a‖ ^ 2) + 2 * α * B * (∑ a, ‖w a‖) + ∑ _a : Site l, B ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ α ^ 2 * X ^ 2 + 2 * α * B * (X * l) + l ^ 2 * B ^ 2 := by
          rw [hXsq, Finset.sum_const, stepCarry_card, nsmul_eq_mul]
          push_cast
          have := mul_le_mul_of_nonneg_left hsum1 (by positivity : 0 ≤ 2 * α * B)
          linarith
      _ = (α * X + l * B) ^ 2 := by ring
  rw [Real.sqrt_le_left (by positivity)]
  refine hsq.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  have := mul_le_mul_of_nonneg_right hlU hB
  linarith

/-- `|ζ*Xξ| ≤ U²B_ζB_XB_ξ` from entrywise bounds, when `L² ≤ U`. -/
private theorem stepCarry_dot_le {U Bz BX Bx : ℝ} (hl : (l : ℝ) ^ 2 ≤ U) (hz : 0 ≤ Bz)
    (hX : 0 ≤ BX) (hx : 0 ≤ Bx) (ζ ξ : Site l → ℂ) (X : Matrix (Site l) (Site l) ℂ)
    (h1 : ∀ a, ‖ζ a‖ ≤ Bz) (h2 : ∀ a b, ‖X a b‖ ≤ BX) (h3 : ∀ b, ‖ξ b‖ ≤ Bx) :
    ‖star ζ ⬝ᵥ (X *ᵥ ξ)‖ ≤ U * (Bz * (U * (BX * Bx))) := by
  have hU0 : 0 ≤ U := le_trans (by positivity) hl
  have hrow : ∀ a, ‖(X *ᵥ ξ) a‖ ≤ U * (BX * Bx) := fun a => by
    refine (norm_sum_le _ _).trans ?_
    refine stepCarry_sum_le hl (by positivity) _ fun b => ?_
    rw [norm_mul]
    exact mul_le_mul (h2 a b) (h3 b) (norm_nonneg _) hX
  refine (norm_sum_le _ _).trans ?_
  refine stepCarry_sum_le hl (by positivity) _ fun a => ?_
  rw [norm_mul, Pi.star_apply, norm_star]
  exact mul_le_mul (h1 a) (hrow a) (norm_nonneg _) hz

/-- `|(Xξ)_a| ≤ U B_X B_ξ` from entrywise bounds, when `L² ≤ U`. -/
private theorem stepCarry_row_le {U BX Bx : ℝ} (hl : (l : ℝ) ^ 2 ≤ U) (hX : 0 ≤ BX)
    (ξ : Site l → ℂ) (X : Matrix (Site l) (Site l) ℂ) (h2 : ∀ a b, ‖X a b‖ ≤ BX)
    (h3 : ∀ b, ‖ξ b‖ ≤ Bx) (a : Site l) : ‖(X *ᵥ ξ) a‖ ≤ U * (BX * Bx) := by
  refine (norm_sum_le _ _).trans ?_
  have hx : 0 ≤ Bx := (norm_nonneg _).trans (h3 a)
  refine stepCarry_sum_le hl (by positivity) _ fun b => ?_
  rw [norm_mul]
  exact mul_le_mul (h2 a b) (h3 b) (norm_nonneg _) hX

end Tools

/-! ### `Im G ⪰ 0` at a positive root -/

section ImG

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- `H₀ + diag Z` is real symmetric for a real symmetric `H₀`. -/
private theorem stepCarry_realSym {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : RealSym (respHam' H0 Z) := by
  refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- `Im(u*Pu) = −β ∑ Im ν_a |u_a|²` for the pencil `P = H − E − β diag ν` of a real symmetric
`H`. -/
private theorem stepCarry_pencil_im {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H)
    (E β : ℝ) (ν u : Site l → ℂ) :
    (star u ⬝ᵥ (fieldPencil H E β ν *ᵥ u)).im = -∑ a, β * (ν a).im * ‖u a‖ ^ 2 := by
  set A := H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hAdef
  have hA : A.IsHermitian :=
    hH.1.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  set D : Matrix (Site l) (Site l) ℂ := diagonal (fun z => (β : ℂ) * ν z) with hD
  have hK : fieldPencil H E β ν = A - D := by
    rw [fieldPencil, ← diagonal_smul]
    rfl
  have hAim : (star u ⬝ᵥ (A *ᵥ u)).im = 0 :=
    Complex.conj_eq_iff_im.mp (hA.star_dotProduct_mulVec_comm u u)
  have hDv : star u ⬝ᵥ (D *ᵥ u) = ∑ a, (β : ℂ) * ν a * ((‖u a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hD, mulVec_diagonal, dotProduct, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have hDim : (star u ⬝ᵥ (D *ᵥ u)).im = ∑ a, β * (ν a).im * ‖u a‖ ^ 2 := by
    rw [hDv, Complex.im_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hK, sub_mulVec, dotProduct_sub, Complex.sub_im, hAim, hDim, zero_sub]

/-- At a positive root the form of `Im G` is nonnegative: `Im ξ*Gξ ≥ 0` for
`G = (H − E − β diag ν)⁻¹`, `H` real symmetric, `β ≥ 0`. -/
private theorem stepCarry_imG {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {E β : ℝ}
    (hβ : 0 ≤ β) {ν : Site l → ℂ} (hν : IsPositiveRoot H E β ν) (ξ : Site l → ℂ) :
    0 ≤ (star ξ ⬝ᵥ ((fieldPencil H E β ν)⁻¹ *ᵥ ξ)).im := by
  set P := fieldPencil H E β ν with hP
  have hPG : P * P⁻¹ = 1 := mul_nonsing_inv _ hν.1
  set u := P⁻¹ *ᵥ ξ with hu
  have hw : ξ = P *ᵥ u := by rw [hu, mulVec_mulVec, hPG, one_mulVec]
  have e : star ξ ⬝ᵥ u = star (star u ⬝ᵥ (P *ᵥ u)) := by
    rw [hw, star_dotProduct]
  rw [e, Complex.star_def, Complex.conj_im, stepCarry_pencil_im hH, neg_neg]
  exact Finset.sum_nonneg fun a _ =>
    mul_nonneg (mul_nonneg hβ (hν.2.2 a).le) (sq_nonneg _)

end ImG

/-! ### Two nearby node states

The comparison of two node states at distance `η`, with the a priori bounds at the first one in
terms of `U = eL²`. -/

section Close

variable {l : ℕ} [NeZero l]

/-- Two node states `d`, `d′` at distance `η`, with the a priori bounds at `d` in terms of
`U = eL²`: the same `𝔪 ∈ [1, U]`, `β ∈ [U⁻², 1]`, `β′ = βe^{−Δ}` with `0 ≤ Δ ≤ η`,
`|log y′ − log y| ≤ η`, `|ν′ − ν| ≤ 2η` and `|G′ − G| ≤ 2η` entrywise, the caps
`|ν| + 1/y ≤ U` and `|G| ≤ U` at `d`, `Im G ⪰ 0` at `d`, and `ηU ≤ 1/1000`. -/
structure StepCarry_Close (d d' : RespData l) (U η : ℝ) : Prop where
  /-- `U ≥ 2`. -/
  two_le : 2 ≤ U
  /-- `L² ≤ U`. -/
  sq_le : (l : ℝ) ^ 2 ≤ U
  /-- `𝔪 ≥ 1`. -/
  one_le_m : 1 ≤ d.m
  /-- `𝔪 ≤ U`. -/
  m_le : d.m ≤ U
  /-- The same `𝔪` at both states. -/
  m_eq : d'.m = d.m
  /-- `β > 0`. -/
  β_pos : 0 < d.β
  /-- `β ≤ 1`. -/
  β_le : d.β ≤ 1
  /-- `β ≥ U⁻²`. -/
  β_ge : 1 ≤ U ^ 2 * d.β
  /-- `β′ = βe^{−Δ}` with `0 ≤ Δ ≤ η`. -/
  step : ∃ Δ : ℝ, 0 ≤ Δ ∧ Δ ≤ η ∧ d'.β = d.β * Real.exp (-Δ)
  /-- `y > 0` at `d`. -/
  y_pos : ∀ a, 0 < d.y a
  /-- `y > 0` at `d′`. -/
  y_pos' : ∀ a, 0 < d'.y a
  /-- `|log y′ − log y| ≤ η`. -/
  log_y : ∀ a, |Real.log (d'.y a) - Real.log (d.y a)| ≤ η
  /-- `|ν′ − ν| ≤ 2η`. -/
  ν_close : ∀ a, ‖d'.ν a - d.ν a‖ ≤ 2 * η
  /-- `|G′ − G| ≤ 2η` entrywise. -/
  G_close : ∀ a b, ‖d'.G a b - d.G a b‖ ≤ 2 * η
  /-- The field cap `|ν| + 1/y ≤ U` at `d`. -/
  cap_ν : ∀ a, ‖d.ν a‖ + 1 / d.y a ≤ U
  /-- The resolvent cap `|G| ≤ U` at `d`. -/
  cap_G : ∀ a b, ‖d.G a b‖ ≤ U
  /-- `Im G ⪰ 0` at `d`. -/
  im_nonneg : ∀ ξ : Site l → ℂ, 0 ≤ (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im
  /-- `η ≥ 0`. -/
  η_nonneg : 0 ≤ η
  /-- `ηU ≤ 1/1000`. -/
  η_small : η * U ≤ 1 / 1000

variable {d d' : RespData l} {U η : ℝ}

/-- `1 ≤ U` and `η ≤ 1/2000`. -/
private theorem stepCarry_Uη (hs : StepCarry_Close d d' U η) : 1 ≤ U ∧ η ≤ 1 / 2000 := by
  have h2 := hs.two_le
  have h0 := hs.η_nonneg
  refine ⟨by linarith, ?_⟩
  nlinarith [hs.η_small]

/-- The ratio of `y`: `y′ ≤ e^η y` and `y ≤ e^η y′`. -/
private theorem stepCarry_y (hs : StepCarry_Close d d' U η) (a : Site l) :
    d'.y a ≤ Real.exp η * d.y a ∧ d.y a ≤ Real.exp η * d'.y a := by
  have h := abs_le.1 (hs.log_y a)
  have hy := hs.y_pos a
  have hy' := hs.y_pos' a
  constructor
  · calc d'.y a = Real.exp (Real.log (d'.y a)) := (Real.exp_log hy').symm
      _ ≤ Real.exp (η + Real.log (d.y a)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp η * d.y a := by rw [Real.exp_add, Real.exp_log hy]
  · calc d.y a = Real.exp (Real.log (d.y a)) := (Real.exp_log hy).symm
      _ ≤ Real.exp (η + Real.log (d'.y a)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp η * d'.y a := by rw [Real.exp_add, Real.exp_log hy']

/-- At `d`: `y ≤ U` and `1 ≤ Uy`. -/
private theorem stepCarry_yU (hs : StepCarry_Close d d' U η) (a : Site l) :
    d.y a ≤ U ∧ 1 ≤ U * d.y a := by
  have hy := hs.y_pos a
  have hc := hs.cap_ν a
  have h1 : d.y a ≤ ‖d.ν a‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have h2 : 0 ≤ 1 / d.y a := by positivity
  refine ⟨by linarith, ?_⟩
  have h3 : 1 / d.y a ≤ U := by linarith [norm_nonneg (d.ν a)]
  rw [div_le_iff₀ hy] at h3
  linarith

/-- `h = β/𝔪`: `U⁻³ ≤ h ≤ 1`, `h′ ≤ h ≤ e^η h′`, `h′ > 0`. -/
private theorem stepCarry_h (hs : StepCarry_Close d d' U η) :
    0 < d.h ∧ d.h ≤ 1 ∧ 1 ≤ U ^ 3 * d.h ∧ 0 < d'.h ∧ d'.h ≤ d.h ∧
      d.h ≤ Real.exp η * d'.h := by
  obtain ⟨Δ, hΔ0, hΔ, hβ'⟩ := hs.step
  have hm := hs.one_le_m
  have hm0 : 0 < d.m := by linarith
  have hβ := hs.β_pos
  have hU1 := (stepCarry_Uη hs).1
  have hh : d.h = d.β / d.m := rfl
  have hh' : d'.h = d.h * Real.exp (-Δ) := by
    change d'.β / d'.m = d.β / d.m * Real.exp (-Δ)
    rw [hβ', hs.m_eq]
    ring
  have hh0 : 0 < d.h := div_pos hβ hm0
  have he1 : Real.exp (-Δ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he0 : 0 < Real.exp (-Δ) := Real.exp_pos _
  refine ⟨hh0, ?_, ?_, by rw [hh']; positivity, ?_, ?_⟩
  · rw [hh, div_le_one hm0]
    linarith [hs.β_le]
  · rw [hh, mul_div_assoc', le_div_iff₀ hm0, one_mul]
    have := hs.β_ge
    have := hs.m_le
    nlinarith
  · rw [hh']
    exact mul_le_of_le_one_right hh0.le he1
  · rw [hh', mul_left_comm, ← Real.exp_add]
    have : 1 ≤ Real.exp (η + -Δ) := Real.one_le_exp (by linarith)
    nlinarith

/-- The masses `c = hy²`: positive at both states, `c ≥ U⁻⁵`, `c′ ≥ U⁻⁵/2`, and
`c ≤ (21/20)⁴c′`. -/
private theorem stepCarry_mass (hs : StepCarry_Close d d' U η) (a : Site l) :
    0 < d.mass a ∧ 0 < d'.mass a ∧ 1 ≤ U ^ 5 * d.mass a ∧ 1 ≤ 2 * U ^ 5 * d'.mass a ∧
      d.mass a ≤ (21 / 20) ^ 4 * d'.mass a := by
  obtain ⟨hh0, -, hh3, hh0', -, hhe⟩ := stepCarry_h hs
  obtain ⟨-, hyU⟩ := stepCarry_yU hs a
  obtain ⟨-, hye⟩ := stepCarry_y hs a
  obtain ⟨hU1, hη⟩ := stepCarry_Uη hs
  have hy := hs.y_pos a
  have hy' := hs.y_pos' a
  have hη0 := hs.η_nonneg
  have hc : d.mass a = d.h * d.y a ^ 2 := rfl
  have hc' : d'.mass a = d'.h * d'.y a ^ 2 := rfl
  have he : Real.exp η ^ 3 ≤ (21 / 20) ^ 4 := by
    rw [← Real.exp_natCast_mul]
    refine (stepCarry_exp_le (by positivity) (by push_cast; linarith)).trans ?_
    push_cast
    linarith
  have hratio : d.mass a ≤ (21 / 20) ^ 4 * d'.mass a := by
    rw [hc, hc']
    have h1 : d.y a ^ 2 ≤ (Real.exp η * d'.y a) ^ 2 := pow_le_pow_left₀ hy.le hye 2
    calc d.h * d.y a ^ 2 ≤ (Real.exp η * d'.h) * (Real.exp η * d'.y a) ^ 2 :=
          mul_le_mul hhe h1 (by positivity) (by positivity)
      _ = Real.exp η ^ 3 * (d'.h * d'.y a ^ 2) := by ring
      _ ≤ (21 / 20) ^ 4 * (d'.h * d'.y a ^ 2) := by gcongr
  have hc0 : 0 < d.mass a := by rw [hc]; positivity
  have hU5 : 1 ≤ U ^ 5 * d.mass a := by
    rw [hc]
    have h2 : 1 ≤ (U * d.y a) ^ 2 := one_le_pow₀ hyU
    nlinarith [mul_le_mul hh3 h2 zero_le_one (by positivity)]
  refine ⟨hc0, by rw [hc']; positivity, hU5, ?_, hratio⟩
  have hU0 : 0 ≤ U ^ 5 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hratio hU0]

/-- `|G′| ≤ 2U` entrywise. -/
private theorem stepCarry_G' (hs : StepCarry_Close d d' U η) (a b : Site l) :
    ‖d'.G a b‖ ≤ 2 * U := by
  have h1 := norm_le_norm_add_norm_sub' (d'.G a b) (d.G a b)
  have := hs.G_close a b
  have := hs.cap_G a b
  obtain ⟨hU1, hη⟩ := stepCarry_Uη hs
  linarith

/-- The multipliers `R = √(βy)`: `R ≤ U` and `(1 − η)R ≤ R′ ≤ (1 + η)R`. -/
private theorem stepCarry_R (hs : StepCarry_Close d d' U η) (a : Site l) :
    Real.sqrt (d.β * d.y a) ≤ U ∧
      (1 - η) * Real.sqrt (d.β * d.y a) ≤ Real.sqrt (d'.β * d'.y a) ∧
      Real.sqrt (d'.β * d'.y a) ≤ (1 + η) * Real.sqrt (d.β * d.y a) := by
  obtain ⟨Δ, hΔ0, hΔ, hβ'⟩ := hs.step
  obtain ⟨hU1, hη⟩ := stepCarry_Uη hs
  obtain ⟨hyU, -⟩ := stepCarry_yU hs a
  obtain ⟨hye', hye⟩ := stepCarry_y hs a
  have hy := hs.y_pos a
  have hy' := hs.y_pos' a
  have hβ := hs.β_pos
  have hη0 := hs.η_nonneg
  have hby : 0 ≤ d.β * d.y a := by positivity
  have hsq : ∀ x : ℝ, 0 ≤ x → Real.sqrt (x ^ 2 * (d.β * d.y a)) = x * Real.sqrt (d.β * d.y a) :=
    fun x hx => by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hx]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sqrt_le_left (by linarith)]
    nlinarith [hs.β_le]
  · rw [← hsq (1 - η) (by linarith)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
    have h2 : (1 - η) ^ 2 ≤ Real.exp (-η) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have h3 : Real.exp (-η) ≤ Real.exp (-Δ) := Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (-η) * d.y a ≤ d'.y a := by
      have := mul_le_mul_of_nonneg_left hye (Real.exp_pos (-η)).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    rw [hβ']
    calc (1 - η) ^ 2 * (d.β * d.y a) ≤ Real.exp (-η) ^ 2 * (d.β * d.y a) :=
          mul_le_mul_of_nonneg_right h2 hby
      _ = d.β * Real.exp (-η) * (Real.exp (-η) * d.y a) := by ring
      _ ≤ d.β * Real.exp (-Δ) * d'.y a := by gcongr
  · rw [← hsq (1 + η) (by linarith)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : Real.exp η ≤ (1 + η) ^ 2 := by
      have := stepCarry_exp_le hη0 (by linarith)
      nlinarith
    have h3 : Real.exp (-Δ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [hβ']
    calc d.β * Real.exp (-Δ) * d'.y a ≤ d.β * 1 * (Real.exp η * d.y a) := by
          gcongr
      _ = Real.exp η * (d.β * d.y a) := by ring
      _ ≤ (1 + η) ^ 2 * (d.β * d.y a) := mul_le_mul_of_nonneg_right h1 hby

/-- The entry cap passes to the next state with an extra `log 2`. -/
private theorem stepCarry_cap (hs : StepCarry_Close d d' U η) {t : ℝ} (h : LogCapLe d t) :
    LogCapLe d' (t + Real.log 2) := by
  obtain ⟨hU1, hη⟩ := stepCarry_Uη hs
  have hη0 := hs.η_nonneg
  have h2 : 2 ≤ Real.exp t := (le_max_left _ _).trans (h (0, 0) (0, 0) (0, 0))
  have he : Real.exp (t + Real.log 2) = 2 * Real.exp t := by
    rw [Real.exp_add, Real.exp_log two_pos]
    ring
  have hexp := stepCarry_exp_le hη0 (by linarith)
  intro x x' z
  rw [he]
  have hxz := h x x' z
  have hA : ‖d.ν x‖ + 1 / d.y x ≤ Real.exp t :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hxz)
  have hB : ‖d.G x' z‖ ≤ Real.exp t := (le_max_right _ _).trans ((le_max_right _ _).trans hxz)
  have hνc : ‖d'.ν x‖ ≤ ‖d.ν x‖ + 2 * η :=
    (norm_le_norm_add_norm_sub' (d'.ν x) (d.ν x)).trans (by linarith [hs.ν_close x])
  have hGc : ‖d'.G x' z‖ ≤ ‖d.G x' z‖ + 2 * η :=
    (norm_le_norm_add_norm_sub' (d'.G x' z) (d.G x' z)).trans (by linarith [hs.G_close x' z])
  have hy := hs.y_pos x
  have hy' := hs.y_pos' x
  have hyc : 1 / d'.y x ≤ (1 + 2 * η) * (1 / d.y x) := by
    rw [mul_one_div, div_le_div_iff₀ hy' hy, one_mul]
    exact (stepCarry_y hs x).2.trans (mul_le_mul_of_nonneg_right hexp hy'.le)
  have hn := norm_nonneg (d.ν x)
  have hiy : 0 ≤ 1 / d.y x := by positivity
  refine max_le (by linarith) (max_le ?_ ?_)
  · nlinarith
  · linarith

/-- `y + 1/y ≥ 2` for `y > 0`. -/
private theorem stepCarry_two_le {y : ℝ} (hy : 0 < y) : 2 ≤ y + 1 / y := by
  have e : y + 1 / y - 2 = (y - 1) ^ 2 / y := by
    field_simp
    ring
  have : 0 ≤ (y - 1) ^ 2 / y := by positivity
  linarith

/-- The sum cap `Z` passes to the next state as `2Z`. -/
private theorem stepCarry_sumCap (hs : StepCarry_Close d d' U η) (Z : ℝ)
    (h : ∀ x x' z, ‖d.ν x‖ + 1 / d.y x + ‖d.G x' z‖ ≤ Z) :
    ∀ x x' z, ‖d'.ν x‖ + 1 / d'.y x + ‖d'.G x' z‖ ≤ 2 * Z := by
  obtain ⟨hU1, hη⟩ := stepCarry_Uη hs
  have hη0 := hs.η_nonneg
  have hexp := stepCarry_exp_le hη0 (by linarith)
  intro x x' z
  have hxz := h x x' z
  have hy := hs.y_pos x
  have hy' := hs.y_pos' x
  have hZ2 : 2 ≤ Z := by
    have h1 : d.y x ≤ ‖d.ν x‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
    linarith [stepCarry_two_le hy, norm_nonneg (d.G x' z)]
  have hνc : ‖d'.ν x‖ ≤ ‖d.ν x‖ + 2 * η :=
    (norm_le_norm_add_norm_sub' (d'.ν x) (d.ν x)).trans (by linarith [hs.ν_close x])
  have hGc : ‖d'.G x' z‖ ≤ ‖d.G x' z‖ + 2 * η :=
    (norm_le_norm_add_norm_sub' (d'.G x' z) (d.G x' z)).trans (by linarith [hs.G_close x' z])
  have hyc : 1 / d'.y x ≤ (1 + 2 * η) * (1 / d.y x) := by
    rw [mul_one_div, div_le_div_iff₀ hy' hy, one_mul]
    exact (stepCarry_y hs x).2.trans (mul_le_mul_of_nonneg_right hexp hy'.le)
  have hn := norm_nonneg (d.ν x)
  have hg := norm_nonneg (d.G x' z)
  have hiy : 0 ≤ 1 / d.y x := by positivity
  nlinarith

/-- The summand of `J_k`: `c_b ρ_ab^{2k} D_ab² = dist(a, b)^{2k} h^{k+1} 𝔪² |G_ab|⁴/y_a²`. -/
private theorem stepCarry_term (e : RespData l) (hm : 0 < e.m) (hβ : 0 < e.β) {a b : Site l}
    (ha : 0 < e.y a) (hb : 0 < e.y b) (k : ℕ) :
    e.mass b * e.rho a b ^ (2 * k) * e.D a b ^ 2 =
      (torusDist a b : ℝ) ^ (2 * k) * e.h ^ (k + 1) * e.m ^ 2 * ‖e.G a b‖ ^ 4 / e.y a ^ 2 := by
  have hh : 0 < e.h := div_pos hβ hm
  have hβh : e.β = e.h * e.m := by
    rw [RespData.h]
    field_simp
  have hC : ‖e.C a b‖ ^ 2 = e.β ^ 2 * e.y a * e.y b * ‖e.G a b‖ ^ 2 := by
    simp only [RespData.C, Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    ring
  have hρ : e.rho a b ^ (2 * k) = (torusDist a b : ℝ) ^ (2 * k) * e.h ^ k := by
    rw [RespData.rho, mul_pow, pow_mul (Real.sqrt e.h), Real.sq_sqrt hh.le]
  rw [hρ, RespData.D, hC]
  simp only [RespData.mass]
  rw [hβh]
  field_simp
  ring

/-- `(g + e)⁴ ≤ g⁴ + 15eU³` for `0 ≤ g ≤ U`, `0 ≤ e ≤ 1 ≤ U`. -/
private theorem stepCarry_pow4 {g e U : ℝ} (hg : 0 ≤ g) (hgU : g ≤ U) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hU : 1 ≤ U) : (g + e) ^ 4 ≤ g ^ 4 + 15 * e * U ^ 3 := by
  have heU : e ≤ U := he1.trans hU
  have h1 : g ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ hg hgU 3
  have h2 : g ^ 2 * e ≤ U ^ 2 * U := mul_le_mul (pow_le_pow_left₀ hg hgU 2) heU he (by positivity)
  have h3 : g * e ^ 2 ≤ U * U ^ 2 := mul_le_mul hgU (pow_le_pow_left₀ he heU 2) (by positivity)
    (by positivity)
  have h4 : e ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ he heU 3
  have e1 : (g + e) ^ 4 = g ^ 4 + e * (4 * g ^ 3 + 6 * (g ^ 2 * e) + 4 * (g * e ^ 2) + e ^ 3) := by
    ring
  rw [e1]
  have : 4 * g ^ 3 + 6 * (g ^ 2 * e) + 4 * (g * e ^ 2) + e ^ 3 ≤ 15 * U ^ 3 := by nlinarith
  nlinarith

/-- A sum over the sites of terms `f ≤ K(g + E)` is at most `K(∑g + UE)`. -/
private theorem stepCarry_sum_add (hl : (l : ℝ) ^ 2 ≤ U) {K E : ℝ} (hK : 0 ≤ K) (hE : 0 ≤ E)
    (f g : Site l → ℝ) (h : ∀ b, f b ≤ K * (g b + E)) : ∑ b, f b ≤ K * ((∑ b, g b) + U * E) := by
  calc ∑ b, f b ≤ ∑ b, K * (g b + E) := Finset.sum_le_sum fun b _ => h b
    _ = K * ((∑ b, g b) + (l : ℝ) ^ 2 * E) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, stepCarry_card,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ K * ((∑ b, g b) + U * E) := by gcongr

/-- The moments at the next state: `J′_k ≤ e^{2η}(J_k + 30ηU^{k+8})`. -/
private theorem stepCarry_J (hs : StepCarry_Close d d' U η) (k : ℕ) :
    d'.J k ≤ Real.exp (2 * η) * (d.J k + 30 * η * U ^ (k + 8)) := by
  obtain ⟨hU1, hη⟩ := stepCarry_Uη hs
  have hη0 := hs.η_nonneg
  obtain ⟨hh0, hh1, -, hh0', hhh, -⟩ := stepCarry_h hs
  have hm1 := hs.one_le_m
  have hm0 : 0 < d.m := by linarith
  have hm0' : 0 < d'.m := by rw [hs.m_eq]; exact hm0
  have hβ' : 0 < d'.β := by
    obtain ⟨Δ, -, -, h⟩ := hs.step
    rw [h]
    exact mul_pos hs.β_pos (Real.exp_pos _)
  have he2 : Real.exp (2 * η) = Real.exp η ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  refine ciSup_le fun a => ?_
  have hya := hs.y_pos a
  have hya' := hs.y_pos' a
  have hiy : 1 / d'.y a ^ 2 ≤ Real.exp (2 * η) * (1 / d.y a ^ 2) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, he2, ← mul_pow]
    exact pow_le_pow_left₀ hya.le (stepCarry_y hs a).2 2
  have hiyU : 1 / d.y a ^ 2 ≤ U ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := (stepCarry_yU hs a).2
    nlinarith
  have hterm : ∀ b, d'.mass b * d'.rho a b ^ (2 * k) * d'.D a b ^ 2 ≤ Real.exp (2 * η) *
      (d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2 + 30 * η * U ^ (k + 7)) := fun b => by
    rw [stepCarry_term d' hm0' hβ' hya' (hs.y_pos' b), stepCarry_term d hm0 hs.β_pos hya
      (hs.y_pos b), hs.m_eq]
    set X := (torusDist a b : ℝ) ^ (2 * k) with hX
    have hX0 : 0 ≤ X := by positivity
    have hXU : X ≤ U ^ k := by
      rw [hX, pow_mul]
      have h1 : (torusDist a b : ℝ) ^ 2 ≤ (l : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Return.rootCorrect_torus_le a b) 2
      exact pow_le_pow_left₀ (by positivity) (h1.trans hs.sq_le) k
    have hhk : d'.h ^ (k + 1) ≤ d.h ^ (k + 1) := pow_le_pow_left₀ hh0'.le hhh _
    have hhk1 : d.h ^ (k + 1) ≤ 1 := pow_le_one₀ hh0.le hh1
    have hm2 : d.m ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hm0.le hs.m_le 2
    have hG4 : ‖d'.G a b‖ ^ 4 ≤ ‖d.G a b‖ ^ 4 + 30 * η * U ^ 3 := by
      have h1 : ‖d'.G a b‖ ≤ ‖d.G a b‖ + 2 * η :=
        (norm_le_norm_add_norm_sub' (d'.G a b) (d.G a b)).trans (by linarith [hs.G_close a b])
      have h2 := stepCarry_pow4 (norm_nonneg (d.G a b)) (hs.cap_G a b) (by positivity : 0 ≤ 2 * η)
        (by linarith) hU1
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 4
      linarith
    set A := X * d.h ^ (k + 1) * d.m ^ 2 with hA
    have hA0 : 0 ≤ A := by positivity
    have hAU : A ≤ U ^ k * U ^ 2 := by
      calc A ≤ U ^ k * 1 * U ^ 2 := by rw [hA]; gcongr
        _ = U ^ k * U ^ 2 := by ring
    have hA' : X * d'.h ^ (k + 1) * d.m ^ 2 ≤ A := by rw [hA]; gcongr
    have hE : A * (30 * η * U ^ 3) * (1 / d.y a ^ 2) ≤ 30 * η * U ^ (k + 7) := by
      calc A * (30 * η * U ^ 3) * (1 / d.y a ^ 2) ≤ U ^ k * U ^ 2 * (30 * η * U ^ 3) * U ^ 2 := by
            gcongr
        _ = 30 * η * U ^ (k + 7) := by ring
    have hiy0 : 0 ≤ 1 / d'.y a ^ 2 := by positivity
    calc X * d'.h ^ (k + 1) * d.m ^ 2 * ‖d'.G a b‖ ^ 4 / d'.y a ^ 2
        = (X * d'.h ^ (k + 1) * d.m ^ 2) * ‖d'.G a b‖ ^ 4 * (1 / d'.y a ^ 2) := by ring
      _ ≤ A * (‖d.G a b‖ ^ 4 + 30 * η * U ^ 3) * (Real.exp (2 * η) * (1 / d.y a ^ 2)) := by
          gcongr
      _ = Real.exp (2 * η) * (A * ‖d.G a b‖ ^ 4 / d.y a ^ 2 +
            A * (30 * η * U ^ 3) * (1 / d.y a ^ 2)) := by ring
      _ ≤ Real.exp (2 * η) * (A * ‖d.G a b‖ ^ 4 / d.y a ^ 2 + 30 * η * U ^ (k + 7)) := by gcongr
  have hs1 := stepCarry_sum_add hs.sq_le (Real.exp_pos _).le (by positivity) _ _ hterm
  have hle : ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2 ≤ d.J k :=
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2)
      (Finite.bddAbove_range _) a
  calc _ ≤ _ := hs1
    _ ≤ Real.exp (2 * η) * (d.J k + U * (30 * η * U ^ (k + 7))) := by gcongr
    _ = Real.exp (2 * η) * (d.J k + 30 * η * U ^ (k + 8)) := by ring

/-- `J₀ + J_{2n} ≤ H_n` passes to the next state as `2H_n` (`H_n ≥ 1`). -/
private theorem stepCarry_moments (hs : StepCarry_Close d d' U η) (n : ℕ)
    (hsm : η * U ^ (2 * n + 8) ≤ 1 / 1000) (Hn : ℝ) (h1 : 1 ≤ Hn)
    (h : d.J 0 + d.J (2 * n) ≤ Hn) : d'.J 0 + d'.J (2 * n) ≤ 2 * Hn := by
  obtain ⟨hU1, hη⟩ := stepCarry_Uη hs
  have hη0 := hs.η_nonneg
  have hJ0 := stepCarry_J hs 0
  have hJn := stepCarry_J hs (2 * n)
  have hU8 : U ^ (0 + 8) ≤ U ^ (2 * n + 8) := pow_le_pow_right₀ hU1 (by omega)
  have he : Real.exp (2 * η) ≤ 1 + 4 * η := by
    have := stepCarry_exp_le (x := 2 * η) (by positivity) (by linarith)
    linarith
  have hep : 0 < Real.exp (2 * η) := Real.exp_pos _
  have hsum : d'.J 0 + d'.J (2 * n) ≤ Real.exp (2 * η) * (Hn + 60 * (η * U ^ (2 * n + 8))) := by
    have := mul_le_mul_of_nonneg_left hU8 (by positivity : 0 ≤ 30 * η)
    nlinarith
  have h2 : Hn + 60 * (η * U ^ (2 * n + 8)) ≤ Hn + 60 / 1000 := by linarith
  calc d'.J 0 + d'.J (2 * n) ≤ Real.exp (2 * η) * (Hn + 60 / 1000) :=
        hsum.trans (mul_le_mul_of_nonneg_left h2 hep.le)
    _ ≤ (1 + 4 * η) * (Hn + 60 / 1000) := mul_le_mul_of_nonneg_right he (by linarith)
    _ ≤ 2 * Hn := by nlinarith

/-- `C_ab = R_a G_ab R_b` with `R = √(βy)`. -/
private theorem stepCarry_C_eq (e : RespData l) (hβ : 0 ≤ e.β) (a b : Site l) :
    e.C a b = ((Real.sqrt (e.β * e.y a) : ℝ) : ℂ) * e.G a b *
      ((Real.sqrt (e.β * e.y b) : ℝ) : ℂ) := by
  have h : Real.sqrt (e.β * e.y a) * Real.sqrt (e.β * e.y b) =
      e.β * (Real.sqrt (e.y a) * Real.sqrt (e.y b)) := by
    rw [Real.sqrt_mul hβ, Real.sqrt_mul hβ]
    calc Real.sqrt e.β * Real.sqrt (e.y a) * (Real.sqrt e.β * Real.sqrt (e.y b)) =
        (Real.sqrt e.β * Real.sqrt e.β) * (Real.sqrt (e.y a) * Real.sqrt (e.y b)) := by ring
      _ = e.β * (Real.sqrt (e.y a) * Real.sqrt (e.y b)) := by rw [Real.mul_self_sqrt hβ]
  have hc : ((Real.sqrt (e.β * e.y a) : ℝ) : ℂ) * ((Real.sqrt (e.β * e.y b) : ℝ) : ℂ) =
      (e.β : ℂ) * (Real.sqrt (e.y a) : ℂ) * (Real.sqrt (e.y b) : ℂ) := by
    rw [← Complex.ofReal_mul, h]
    push_cast
    ring
  simp only [RespData.C, Matrix.of_apply]
  linear_combination (-(e.G a b)) * hc

/-- `|C′_ab − C_ab| ≤ 10ηU³`. -/
private theorem stepCarry_C_close (hs : StepCarry_Close d d' U η) (a b : Site l) :
    ‖d'.C a b - d.C a b‖ ≤ 10 * η * U ^ 3 := by
  obtain ⟨hU1, hη⟩ := stepCarry_Uη hs
  have hη0 := hs.η_nonneg
  have hβ' : 0 ≤ d'.β := by
    obtain ⟨Δ, -, -, h⟩ := hs.step
    rw [h]
    exact mul_nonneg hs.β_pos.le (Real.exp_pos _).le
  rw [stepCarry_C_eq d hs.β_pos.le a b, stepCarry_C_eq d' hβ' a b]
  obtain ⟨hRa, hRa1, hRa2⟩ := stepCarry_R hs a
  obtain ⟨hRb, hRb1, hRb2⟩ := stepCarry_R hs b
  set ra := Real.sqrt (d.β * d.y a) with hra
  set rb := Real.sqrt (d.β * d.y b) with hrb
  set ra' := Real.sqrt (d'.β * d'.y a) with hra'
  set rb' := Real.sqrt (d'.β * d'.y b) with hrb'
  have hra0 : 0 ≤ ra := Real.sqrt_nonneg _
  have hrb0 : 0 ≤ rb := Real.sqrt_nonneg _
  have hrb'0 : 0 ≤ rb' := Real.sqrt_nonneg _
  have e : (ra' : ℂ) * d'.G a b * (rb' : ℂ) - (ra : ℂ) * d.G a b * (rb : ℂ) =
      ((ra' - ra : ℝ) : ℂ) * d'.G a b * (rb' : ℂ) + (ra : ℂ) * (d'.G a b - d.G a b) * (rb' : ℂ) +
        (ra : ℂ) * d.G a b * ((rb' - rb : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e]
  have hda : |ra' - ra| ≤ η * U := by
    rw [abs_le]
    constructor <;> nlinarith
  have hdb : |rb' - rb| ≤ η * U := by
    rw [abs_le]
    constructor <;> nlinarith
  have hrb2 : rb' ≤ 2 * U := by nlinarith
  have hG' := stepCarry_G' hs a b
  have hG := hs.cap_G a b
  have hGc := hs.G_close a b
  have t1 : ‖((ra' - ra : ℝ) : ℂ) * d'.G a b * (rb' : ℂ)‖ ≤ η * U * (2 * U) * (2 * U) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hrb'0]
    gcongr
  have t2 : ‖(ra : ℂ) * (d'.G a b - d.G a b) * (rb' : ℂ)‖ ≤ U * (2 * η) * (2 * U) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hra0,
      Real.norm_of_nonneg hrb'0]
    gcongr
  have t3 : ‖(ra : ℂ) * d.G a b * ((rb' - rb : ℝ) : ℂ)‖ ≤ U * U * (η * U) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hra0,
      Real.norm_eq_abs]
    gcongr
  have h3 : ‖((ra' - ra : ℝ) : ℂ) * d'.G a b * (rb' : ℂ) +
      (ra : ℂ) * (d'.G a b - d.G a b) * (rb' : ℂ) + (ra : ℂ) * d.G a b * ((rb' - rb : ℝ) : ℂ)‖ ≤
      ‖((ra' - ra : ℝ) : ℂ) * d'.G a b * (rb' : ℂ)‖ +
      ‖(ra : ℂ) * (d'.G a b - d.G a b) * (rb' : ℂ)‖ +
      ‖(ra : ℂ) * d.G a b * ((rb' - rb : ℝ) : ℂ)‖ := norm_add₃_le
  have hU3 : 0 ≤ η * U ^ 3 := by positivity
  nlinarith

/-- `ρ_{xB}` decreases along the step, is nonnegative, and is at most `U`. -/
private theorem stepCarry_rhoSet (hs : StepCarry_Close d d' U η) (B : Finset (Site l))
    (x : Site l) : 0 ≤ Probe.rhoSet d' B x ∧ Probe.rhoSet d' B x ≤ Probe.rhoSet d B x ∧
      Probe.rhoSet d B x ≤ U := by
  obtain ⟨hU1, -⟩ := stepCarry_Uη hs
  obtain ⟨hh0, hh1, -, hh0', hhh, -⟩ := stepCarry_h hs
  have hs1 : Real.sqrt d'.h ≤ Real.sqrt d.h := Real.sqrt_le_sqrt hhh
  have hs2 : Real.sqrt d.h ≤ 1 := Real.sqrt_le_one.mpr hh1
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hlU : (l : ℝ) ≤ U := by nlinarith [hs.sq_le]
  have hle : ∀ b, d'.rho x b ≤ d.rho x b := fun b =>
    mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg _)
  have h0 : ∀ b, 0 ≤ d'.rho x b := fun b => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hU : ∀ b, d.rho x b ≤ U := fun b => by
    calc d.rho x b = (torusDist x b : ℝ) * Real.sqrt d.h := rfl
      _ ≤ l * 1 := mul_le_mul (Return.rootCorrect_torus_le x b) hs2 (Real.sqrt_nonneg _)
          (Nat.cast_nonneg _)
      _ ≤ U := by linarith
  unfold Probe.rhoSet
  split_ifs with hne
  · obtain ⟨b, hb, he⟩ := Finset.exists_mem_eq_inf' hne (d.rho x)
    refine ⟨Finset.le_inf' _ _ fun b _ => h0 b, ?_, ?_⟩
    · rw [he]
      exact (Finset.inf'_le _ hb).trans (hle b)
    · rw [he]
      exact hU b
  · exact ⟨le_rfl, le_rfl, by linarith⟩

/-- The cell bounds at order `n` with constant `A_n ≥ 1` pass to the next state with `2A_n`. -/
private theorem stepCarry_cells (hs : StepCarry_Close d d' U η) (n : ℕ)
    (hsm : η * U ^ (2 * n + 15) ≤ 1 / 1000) (cg : Spatial.CellGrid l) (An : ℝ) (h1 : 1 ≤ An)
    (h : CellWeighted d n An cg) : CellWeighted d' n (2 * An) cg := by
  obtain ⟨hU1, hη⟩ := stepCarry_Uη hs
  have hη0 := hs.η_nonneg
  have hc : ∀ a, 0 < d.mass a := fun a => (stepCarry_mass hs a).1
  have hc' : ∀ a, 0 < d'.mass a := fun a => (stepCarry_mass hs a).2.1
  have hratio : ∀ a, d.mass a ≤ (21 / 20) ^ 4 * d'.mass a := fun a =>
    (stepCarry_mass hs a).2.2.2.2
  have hU5 : 1 ≤ 2 * U ^ 5 := by nlinarith [one_le_pow₀ (n := 5) hU1]
  set μ := 1 / (2 * U ^ 5) with hμ
  have hμ0 : 0 < μ := by positivity
  have hμ1 : μ ≤ 1 := by rw [hμ, div_le_one (by positivity)]; exact hU5
  have hμc : ∀ a, μ ≤ d'.mass a := fun a => by
    rw [hμ, div_le_iff₀ (by positivity)]
    have := (stepCarry_mass hs a).2.2.2.1
    linarith
  intro S' hS' I x
  set v := Probe.restrictTo (Probe.cellSet cg I) x with hv
  obtain ⟨S, hS, hSS⟩ : ∃ S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      ∀ a b, ‖S' a b - S a b‖ ≤ 10 * η * U ^ 3 := by
    rcases hS' with h' | h'
    · exact ⟨d.C, Or.inl rfl, fun a b => by rw [h']; exact stepCarry_C_close hs a b⟩
    · refine ⟨d.Cᴴ, Or.inr rfl, fun a b => ?_⟩
      rw [Set.mem_singleton_iff.1 h', conjTranspose_apply, conjTranspose_apply, ← star_sub,
        norm_star]
      exact stepCarry_C_close hs b a
  have hyp := h S hS I x
  set W' := wNorm (4 / 3) d'.mass v with hW'
  have hW0 : 0 ≤ W' := stepCarry_w_nonneg _ hc' v
  have hvb : ∀ b, ‖v b‖ ≤ W' / μ := stepCarry_coord_le hc' hμ0 hμ1 hμc v
  set B := (1 + U) ^ n * (U * (10 * η * U ^ 3 * (W' / μ))) with hB
  have hB0 : 0 ≤ B := by positivity
  have hpt : ∀ y, ‖(((1 + Probe.rhoSet d' (Probe.cellSet cg I) y) ^ n : ℝ) : ℂ) * (S' *ᵥ v) y‖ ≤
      1 * ‖(((1 + Probe.rhoSet d (Probe.cellSet cg I) y) ^ n : ℝ) : ℂ) * (S *ᵥ v) y‖ +
        1 * ‖(fun _ => (B : ℂ)) y‖ := by
    intro y
    obtain ⟨r0, r1, r2⟩ := stepCarry_rhoSet hs (Probe.cellSet cg I) y
    have hw0' : 0 ≤ (1 + Probe.rhoSet d' (Probe.cellSet cg I) y) ^ n := by positivity
    have hw0 : 0 ≤ (1 + Probe.rhoSet d (Probe.cellSet cg I) y) ^ n := by
      have : 0 ≤ Probe.rhoSet d (Probe.cellSet cg I) y := r0.trans r1
      positivity
    have hww : (1 + Probe.rhoSet d' (Probe.cellSet cg I) y) ^ n ≤
        (1 + Probe.rhoSet d (Probe.cellSet cg I) y) ^ n := pow_le_pow_left₀ (by linarith)
          (by linarith) n
    have hwU : (1 + Probe.rhoSet d (Probe.cellSet cg I) y) ^ n ≤ (1 + U) ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith) n
    have hdiff : ‖(S' *ᵥ v) y - (S *ᵥ v) y‖ ≤ U * (10 * η * U ^ 3 * (W' / μ)) := by
      rw [← Pi.sub_apply, ← sub_mulVec]
      exact stepCarry_row_le hs.sq_le (by positivity) v (S' - S) (fun a b => hSS a b) hvb y
    have htri : ‖(S' *ᵥ v) y‖ ≤ ‖(S *ᵥ v) y‖ + ‖(S' *ᵥ v) y - (S *ᵥ v) y‖ :=
      norm_le_norm_add_norm_sub' _ _
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hw0',
      Real.norm_of_nonneg hw0, Complex.norm_real, Real.norm_of_nonneg hB0, one_mul, one_mul]
    have hS0 := norm_nonneg ((S *ᵥ v) y)
    have hD0 := norm_nonneg ((S' *ᵥ v) y - (S *ᵥ v) y)
    calc (1 + Probe.rhoSet d' (Probe.cellSet cg I) y) ^ n * ‖(S' *ᵥ v) y‖
        ≤ (1 + Probe.rhoSet d (Probe.cellSet cg I) y) ^ n *
            (‖(S *ᵥ v) y‖ + ‖(S' *ᵥ v) y - (S *ᵥ v) y‖) :=
          mul_le_mul hww htri (norm_nonneg _) hw0
      _ ≤ (1 + Probe.rhoSet d (Probe.cellSet cg I) y) ^ n * ‖(S *ᵥ v) y‖ +
            (1 + U) ^ n * (U * (10 * η * U ^ 3 * (W' / μ))) := by
          rw [mul_add]
          gcongr
  have hcomb := Probe.detect_wNorm_comb d'.mass hc' _ _ (fun _ => (B : ℂ)) 1 1 zero_le_one
    zero_le_one hpt
  have h4 := stepCarry_w4_mass hc hc' (by norm_num) hratio
    (fun y => (((1 + Probe.rhoSet d (Probe.cellSet cg I) y) ^ n : ℝ) : ℂ) * (S *ᵥ v) y)
  have h43 := stepCarry_w43_mass hc hc' (by norm_num) hratio v
  have hconst : wNorm 4 d'.mass (fun _ => (B : ℂ)) ≤ U / μ * B :=
    stepCarry_w4_crude hc' hμ0 hμ1 hμc hU1 hs.sq_le hB0 _ fun _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg hB0]
  have hUn : (1 + U) ^ n ≤ U ^ (2 * n) := by
    rw [pow_mul]
    have := hs.two_le
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) n
  have hcr : U / μ * B ≤ 40 / 1000 * W' := by
    have e : U / μ * B = 40 * ((1 + U) ^ n * (η * U ^ 15)) * W' := by
      rw [hB, hμ]
      field_simp
      ring
    have h2 : (1 + U) ^ n * (η * U ^ 15) ≤ 1 / 1000 := by
      calc (1 + U) ^ n * (η * U ^ 15) ≤ U ^ (2 * n) * (η * U ^ 15) := by gcongr
        _ = η * U ^ (2 * n + 15) := by ring
        _ ≤ 1 / 1000 := hsm
    rw [e]
    have : 0 ≤ (1 + U) ^ n * (η * U ^ 15) := by positivity
    nlinarith
  have hA0 : 0 ≤ An := by linarith
  have hw4 := mul_le_mul_of_nonneg_left hyp (by norm_num : (0 : ℝ) ≤ 21 / 20)
  have h43' := mul_le_mul_of_nonneg_left h43 (by positivity : (0 : ℝ) ≤ 21 / 20 * An)
  calc _ ≤ 1 * wNorm 4 d'.mass
        (fun y => (((1 + Probe.rhoSet d (Probe.cellSet cg I) y) ^ n : ℝ) : ℂ) * (S *ᵥ v) y) +
        1 * wNorm 4 d'.mass (fun _ => (B : ℂ)) := hcomb
    _ ≤ 21 / 20 * (An * wNorm (4 / 3) d.mass v) + U / μ * B := by linarith
    _ ≤ 21 / 20 * An * (21 / 20 * W') + 40 / 1000 * W' := by nlinarith
    _ ≤ 2 * An * W' := by nlinarith

/-- The entries of `∂^j A`: `(∂^j A)_ab = (w_a − w_b)^j A_ab`. -/
private theorem stepCarry_derIter (w : Site l → ℝ) (j : ℕ) (A : Matrix (Site l) (Site l) ℂ)
    (a b : Site l) : derIter w j A a b = ((w a - w b : ℝ) : ℂ) ^ j * A a b := by
  induction j with
  | zero => simp [derIter]
  | succ j ih =>
    rw [derIter, Function.iterate_succ_apply']
    change der w (derIter w j A) a b = _
    simp only [der, diagR, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

/-- `∂^j` of a scaled weight: `∂_{κw}^j A = κ^j ∂_w^j A`. -/
private theorem stepCarry_derIter_smul (w : Site l → ℝ) (κ : ℝ) (j : ℕ)
    (A : Matrix (Site l) (Site l) ℂ) :
    derIter (fun x => κ * w x) j A = ((κ ^ j : ℝ) : ℂ) • derIter w j A := by
  ext a b
  rw [stepCarry_derIter, Matrix.smul_apply, stepCarry_derIter, smul_eq_mul]
  push_cast
  rw [← mul_sub, mul_pow]
  ring

/-- The entries of `∂^j A′ − ∂^j A`. -/
private theorem stepCarry_derIter_diff (w : Site l → ℝ) (j : ℕ)
    (A A' : Matrix (Site l) (Site l) ℂ) (a b : Site l) :
    ‖(derIter w j A' - derIter w j A) a b‖ = |w a - w b| ^ j * ‖A' a b - A a b‖ := by
  rw [Matrix.sub_apply, stepCarry_derIter, stepCarry_derIter, ← mul_sub, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs]

/-- `(R₀X)ξ` at `a` is `√(βy_a)(Xξ)_a`. -/
private theorem stepCarry_Rmat_apply (e : RespData l) (X : Matrix (Site l) (Site l) ℂ)
    (ξ : Site l → ℂ) (a : Site l) :
    ((Rmat e * X) *ᵥ ξ) a = ((Real.sqrt (e.β * e.y a) : ℝ) : ℂ) * (X *ᵥ ξ) a := by
  rw [← mulVec_mulVec, Rmat, mulVec_diagonal]

/-- The chord coordinates scale with `√h`: `w′ = (√h′/√h) w`. -/
private theorem stepCarry_chord_scale (e e' : RespData l) (hh : 0 < e.h) (hh' : 0 < e'.h)
    (i : Fin 4) :
    (chord (ellOf e') i : Site l → ℝ) =
      fun x => Real.sqrt e'.h / Real.sqrt e.h * chord (ellOf e) i x := by
  funext x
  unfold chord ellOf
  have h1 := Real.sqrt_pos.2 hh
  have h2 := Real.sqrt_pos.2 hh'
  have hπ := Real.pi_pos
  field_simp

/-- The chord coordinates are at most `U` when `h ≤ 1` and `L ≤ U`. -/
private theorem stepCarry_chord_le (e : RespData l) (hh0 : 0 < e.h) (hh1 : e.h ≤ 1)
    (hlU : (l : ℝ) ≤ U) (i : Fin 4) (x : Site l) : |chord (ellOf e) i x| ≤ U := by
  have hv : |![Real.cos (2 * Real.pi * (x.1.val : ℝ) / l),
      Real.sin (2 * Real.pi * (x.1.val : ℝ) / l),
      Real.cos (2 * Real.pi * (x.2.val : ℝ) / l), Real.sin (2 * Real.pi * (x.2.val : ℝ) / l)] i|
      ≤ 1 := by
    fin_cases i <;> simp [Real.abs_cos_le_one, Real.abs_sin_le_one]
  have hs0 := Real.sqrt_pos.2 hh0
  have hs1 : Real.sqrt e.h ≤ 1 := Real.sqrt_le_one.mpr hh1
  have hπ := Real.pi_gt_three
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hc : |(l : ℝ) / (2 * Real.pi * ellOf e)| ≤ U := by
    rw [ellOf, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ 1 / Real.sqrt e.h := by rw [le_div_iff₀ hs0]; linarith
    have hU0 : 0 ≤ U := hl0.trans hlU
    nlinarith [mul_le_mul_of_nonneg_left h1 hU0]
  rw [chord, abs_mul]
  calc _ ≤ U * 1 := mul_le_mul hc hv (abs_nonneg _) ((abs_nonneg _).trans hc)
    _ = U := mul_one U

/-- Under `Im G ⪰ 0` and `Ureg ≥ 1`: `‖ξ‖₂² ≤ U‖ξ‖²_𝓑` and `|ξ_a| ≤ U‖ξ‖_𝓑`. -/
private theorem stepCarry_xi (hs : StepCarry_Close d d' U η) {reg : ℝ} (hreg : 1 ≤ U * reg)
    (ξ : Site l → ℂ) : 0 ≤ bNormSq d reg ξ ∧ l2sq ξ ≤ U * bNormSq d reg ξ ∧
      ∀ a, ‖ξ a‖ ≤ U * bNorm d reg ξ := by
  obtain ⟨hU1, -⟩ := stepCarry_Uη hs
  have hIm := hs.im_nonneg ξ
  have hl0 : 0 ≤ l2sq ξ := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hreg0 : 0 ≤ reg := by
    by_contra hc
    push Not at hc
    nlinarith
  have hb0 : 0 ≤ bNormSq d reg ξ := by
    unfold bNormSq
    positivity
  have hl2 : l2sq ξ ≤ U * bNormSq d reg ξ := by
    unfold bNormSq
    nlinarith
  refine ⟨hb0, hl2, fun a => ?_⟩
  have ha : ‖ξ a‖ ^ 2 ≤ l2sq ξ :=
    Finset.single_le_sum (f := fun b => ‖ξ b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have hbn : bNorm d reg ξ ^ 2 = bNormSq d reg ξ := Real.sq_sqrt hb0
  have hbn0 : 0 ≤ bNorm d reg ξ := Real.sqrt_nonneg _
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, hbn]
  calc ‖ξ a‖ ^ 2 ≤ U * bNormSq d reg ξ := ha.trans hl2
    _ ≤ U ^ 2 * bNormSq d reg ξ := by
        gcongr
        nlinarith

/-- The norm `‖ξ‖_𝓑` at `d` is at most `9/8` times the norm at `d′`. -/
private theorem stepCarry_bNorm (hs : StepCarry_Close d d' U η) (hsm : η * U ^ 5 ≤ 1 / 1000)
    {reg : ℝ} (hreg : 1 ≤ U * reg) (ξ : Site l → ℂ) :
    bNorm d reg ξ ≤ 9 / 8 * bNorm d' reg ξ := by
  obtain ⟨hU1, -⟩ := stepCarry_Uη hs
  have hη0 := hs.η_nonneg
  obtain ⟨hb0, -, hξ⟩ := stepCarry_xi hs hreg ξ
  set b := bNorm d reg ξ with hb
  have hbn0 : 0 ≤ b := Real.sqrt_nonneg _
  have hbsq : b ^ 2 = bNormSq d reg ξ := Real.sq_sqrt hb0
  have hdot := stepCarry_dot_le (Bz := U * b) (BX := 2 * η) (Bx := U * b) hs.sq_le
    (by positivity) (by positivity) (by positivity) ξ ξ (d'.G - d.G) hξ
    (fun a b => by rw [Matrix.sub_apply]; exact hs.G_close a b) hξ
  have hdiff : bNormSq d' reg ξ = bNormSq d reg ξ + (star ξ ⬝ᵥ ((d'.G - d.G) *ᵥ ξ)).im := by
    unfold bNormSq
    rw [sub_mulVec, dotProduct_sub, Complex.sub_im]
    ring
  have him : -(‖star ξ ⬝ᵥ ((d'.G - d.G) *ᵥ ξ)‖) ≤ (star ξ ⬝ᵥ ((d'.G - d.G) *ᵥ ξ)).im := by
    have := Complex.abs_im_le_norm (star ξ ⬝ᵥ ((d'.G - d.G) *ᵥ ξ))
    linarith [neg_abs_le (star ξ ⬝ᵥ ((d'.G - d.G) *ᵥ ξ)).im]
  have hsm4 : η * U ^ 4 ≤ 1 / 1000 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 (by omega)) hη0).trans hsm
  have hlow : 64 / 81 * bNormSq d reg ξ ≤ bNormSq d' reg ξ := by
    have e : U * (U * b * (U * (2 * η * (U * b)))) = 2 * (η * U ^ 4) * b ^ 2 := by ring
    rw [e, hbsq] at hdot
    have : 2 * (η * U ^ 4) * bNormSq d reg ξ ≤ 2 / 1000 * bNormSq d reg ξ := by
      gcongr
      linarith
    nlinarith
  have hle : bNormSq d reg ξ ≤ (9 / 8) ^ 2 * bNormSq d' reg ξ := by nlinarith
  calc b = Real.sqrt (bNormSq d reg ξ) := rfl
    _ ≤ Real.sqrt ((9 / 8) ^ 2 * bNormSq d' reg ξ) := Real.sqrt_le_sqrt hle
    _ = 9 / 8 * Real.sqrt (bNormSq d' reg ξ) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    _ = 9 / 8 * bNorm d' reg ξ := rfl

/-- `|w_a − w_b|^j ≤ (2U)^j` for the chord coordinates at `d`. -/
private theorem stepCarry_wdiff (hs : StepCarry_Close d d' U η) (i : Fin 4) (j : ℕ) (a b : Site l) :
    |chord (ellOf d) i a - chord (ellOf d) i b| ^ j ≤ (2 * U) ^ j := by
  obtain ⟨hh0, hh1, -⟩ := stepCarry_h hs
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hlU : (l : ℝ) ≤ U := by nlinarith [hs.sq_le]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ j
  have h1 := stepCarry_chord_le d hh0 hh1 hlU i a
  have h2 := stepCarry_chord_le d hh0 hh1 hlU i b
  calc |chord (ellOf d) i a - chord (ellOf d) i b|
      ≤ |chord (ellOf d) i a| + |chord (ellOf d) i b| := abs_sub _ _
    _ ≤ 2 * U := by linarith

/-- The entries of the output vector of (10.8) at `d′` against those at `d`:
`|(R₀′∂′^jA′ξ)_a| ≤ (1 + η)|(R₀∂^jAξ)_a| + E₀` with `E₀ = 4ηU³(2U)^j‖ξ‖_𝓑`. -/
private theorem stepCarry_srcPt (hs : StepCarry_Close d d' U η) {reg : ℝ} (hreg : 1 ≤ U * reg)
    (i : Fin 4) (j : ℕ) {A A' : Matrix (Site l) (Site l) ℂ}
    (hAA : ∀ a b, ‖A' a b - A a b‖ ≤ 2 * η) (ξ : Site l → ℂ) (a : Site l) :
    ‖((Rmat d' * derIter (chord (ellOf d') i) j A') *ᵥ ξ) a‖ ≤
      (1 + η) * ‖((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ ξ) a‖ +
        2 * U * (U * ((2 * U) ^ j * (2 * η) * (U * bNorm d reg ξ))) := by
  obtain ⟨hU1, hη⟩ := stepCarry_Uη hs
  have hη0 := hs.η_nonneg
  obtain ⟨hh0, -, -, hh0', hhh, -⟩ := stepCarry_h hs
  obtain ⟨-, -, hξ⟩ := stepCarry_xi hs hreg ξ
  have hb0 : 0 ≤ bNorm d reg ξ := Real.sqrt_nonneg _
  set κ := Real.sqrt d'.h / Real.sqrt d.h with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκ, div_le_one (Real.sqrt_pos.2 hh0)]
    exact Real.sqrt_le_sqrt hhh
  have hw' := stepCarry_chord_scale d d' hh0 hh0' i
  have hXX : ∀ a b, ‖(derIter (chord (ellOf d) i) j A' - derIter (chord (ellOf d) i) j A) a b‖ ≤
      (2 * U) ^ j * (2 * η) := fun a b => by
    rw [stepCarry_derIter_diff]
    exact mul_le_mul (stepCarry_wdiff hs i j a b) (hAA a b) (norm_nonneg _) (by positivity)
  obtain ⟨hRa, -, hRa2⟩ := stepCarry_R hs a
  have hr'0 : 0 ≤ Real.sqrt (d'.β * d'.y a) := Real.sqrt_nonneg _
  have hr0 : 0 ≤ Real.sqrt (d.β * d.y a) := Real.sqrt_nonneg _
  have hr'2 : Real.sqrt (d'.β * d'.y a) ≤ 2 * U := by
    have h1 : (1 + η) * Real.sqrt (d.β * d.y a) ≤ 2 * U :=
      mul_le_mul (by linarith : 1 + η ≤ 2) hRa hr0 (by norm_num)
    linarith
  have hrow := stepCarry_row_le hs.sq_le (by positivity) ξ _ hXX hξ a
  rw [sub_mulVec, Pi.sub_apply] at hrow
  set T := (derIter (chord (ellOf d) i) j A *ᵥ ξ) a with hT
  set T' := (derIter (chord (ellOf d) i) j A' *ᵥ ξ) a with hT'
  have hM' : ((Rmat d' * derIter (chord (ellOf d') i) j A') *ᵥ ξ) a =
      ((Real.sqrt (d'.β * d'.y a) : ℝ) : ℂ) * (((κ ^ j : ℝ) : ℂ) * T') := by
    rw [stepCarry_Rmat_apply, hw', stepCarry_derIter_smul, smul_mulVec, Pi.smul_apply,
      smul_eq_mul]
  have hM : ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ ξ) a =
      ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * T := stepCarry_Rmat_apply _ _ _ _
  rw [hM', hM, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hr'0, Real.norm_of_nonneg hr0,
    Real.norm_of_nonneg (pow_nonneg hκ0 j)]
  have hκj : κ ^ j ≤ 1 := pow_le_one₀ hκ0 hκ1
  have htri : ‖T'‖ ≤ ‖T‖ + ‖T' - T‖ := norm_le_norm_add_norm_sub' _ _
  have hT0 := norm_nonneg T'
  calc Real.sqrt (d'.β * d'.y a) * (κ ^ j * ‖T'‖)
      ≤ Real.sqrt (d'.β * d'.y a) * ‖T'‖ := by
        gcongr
        exact mul_le_of_le_one_left hT0 hκj
    _ ≤ Real.sqrt (d'.β * d'.y a) * ‖T‖ + Real.sqrt (d'.β * d'.y a) * ‖T' - T‖ := by
        rw [← mul_add]
        gcongr
    _ ≤ (1 + η) * Real.sqrt (d.β * d.y a) * ‖T‖ +
          2 * U * (U * ((2 * U) ^ j * (2 * η) * (U * bNorm d reg ξ))) := by
        gcongr
    _ = (1 + η) * (Real.sqrt (d.β * d.y a) * ‖T‖) +
          2 * U * (U * ((2 * U) ^ j * (2 * η) * (U * bNorm d reg ξ))) := by ring

/-- The scalar step of the output line: from `L′ ≤ (1 + η)L + UE₀`,
`W′ ≤ (1 + η)(21/20)W + C`, `C ≤ U′E₀`, `L + W ≤ S b`, `(U + U′)E₀ ≤ 0.012b`, `b ≤ (9/8)b′`,
one gets `L′ + W′ ≤ 2S b′`. -/
private theorem stepCarry_srcNum {L L' W W' C E₀ U U' η S b b' : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2000) (hS : 1 ≤ S) (hb : 0 ≤ b)
    (hL' : L' ≤ (1 + η) * L + U * E₀) (hW' : W' ≤ (1 + η) * (21 / 20 * W) + C)
    (hC : C ≤ U' * E₀) (hLW : L + W ≤ S * b) (hcr : (U + U') * E₀ ≤ 12 / 1000 * b)
    (hbb : b ≤ 9 / 8 * b') : L' + W' ≤ 2 * S * b' := by
  have h1 : L' + W' ≤ (1 + η) * (21 / 20) * (L + W) + 12 / 1000 * b := by nlinarith
  have h2 : (1 + η) * (21 / 20) * (L + W) ≤ (1 + η) * (21 / 20) * (S * b) :=
    mul_le_mul_of_nonneg_left hLW (by positivity)
  have h3 : 12 / 1000 * b ≤ 12 / 1000 * (S * b) := by nlinarith
  have h4 : ((1 + η) * (21 / 20) + 12 / 1000) * (S * b) ≤ 2 * (8 / 9) * (S * b) := by
    have : 0 ≤ S * b := by positivity
    nlinarith
  have h5 : S * b ≤ S * (9 / 8 * b') := mul_le_mul_of_nonneg_left hbb (by linarith)
  nlinarith

/-- The output line of the source bounds (10.8) at order `j ≤ m₀` passes to the next state with
a factor two (`S_j ≥ 1`). -/
private theorem stepCarry_srcOut (hs : StepCarry_Close d d' U η) {m₀ : ℕ}
    (hsm : η * U ^ (2 * m₀ + 9) ≤ 1 / 1000) {reg : ℝ} (hreg : 1 ≤ U * reg) (i : Fin 4) {j : ℕ}
    (hj : j ≤ m₀) {A A' : Matrix (Site l) (Site l) ℂ} (hAA : ∀ a b, ‖A' a b - A a b‖ ≤ 2 * η)
    (ξ : Site l → ℂ) {Sj : ℝ} (hSj : 1 ≤ Sj)
    (h : Real.sqrt (l2sq ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ ξ)) +
      wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ ξ) ≤ Sj * bNorm d reg ξ) :
    Real.sqrt (l2sq ((Rmat d' * derIter (chord (ellOf d') i) j A') *ᵥ ξ)) +
      wNorm 4 d'.mass ((Rmat d' * derIter (chord (ellOf d') i) j A') *ᵥ ξ) ≤
        2 * Sj * bNorm d' reg ξ := by
  obtain ⟨hU1, hη⟩ := stepCarry_Uη hs
  have hU2 := hs.two_le
  have hη0 := hs.η_nonneg
  have hc : ∀ a, 0 < d.mass a := fun a => (stepCarry_mass hs a).1
  have hc' : ∀ a, 0 < d'.mass a := fun a => (stepCarry_mass hs a).2.1
  have hratio : ∀ a, d.mass a ≤ (21 / 20) ^ 4 * d'.mass a := fun a =>
    (stepCarry_mass hs a).2.2.2.2
  have hU5 : 1 ≤ 2 * U ^ 5 := by nlinarith [one_le_pow₀ (n := 5) hU1]
  set μ := 1 / (2 * U ^ 5) with hμ
  have hμ0 : 0 < μ := by positivity
  have hμ1 : μ ≤ 1 := by rw [hμ, div_le_one (by positivity)]; exact hU5
  have hμc : ∀ a, μ ≤ d'.mass a := fun a => by
    rw [hμ, div_le_iff₀ (by positivity)]
    have := (stepCarry_mass hs a).2.2.2.1
    linarith
  have hsm5 : η * U ^ 5 ≤ 1 / 1000 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 (by omega)) hη0).trans hsm
  have hbb := stepCarry_bNorm hs hsm5 hreg ξ
  set b := bNorm d reg ξ with hb
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  set E₀ := 2 * U * (U * ((2 * U) ^ j * (2 * η) * (U * b))) with hE₀
  have hE0 : 0 ≤ E₀ := by positivity
  set M' := (Rmat d' * derIter (chord (ellOf d') i) j A') *ᵥ ξ with hM'
  set M := (Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ ξ with hM
  have hpt : ∀ a, ‖M' a‖ ≤ (1 + η) * ‖M a‖ + E₀ := stepCarry_srcPt hs hreg i j hAA ξ
  have hl2 := stepCarry_l2_comb (by linarith) hE0 hs.sq_le hU1 hpt
  have hw4 := Probe.detect_wNorm_comb d'.mass hc' M' M (fun _ => (E₀ : ℂ)) (1 + η) 1
    (by linarith) zero_le_one fun a => by
      have e : ‖(fun _ : Site l => (E₀ : ℂ)) a‖ = E₀ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hE0]
      rw [e, one_mul]
      exact hpt a
  have hm4 := stepCarry_w4_mass hc hc' (by norm_num) hratio M
  have hconst : wNorm 4 d'.mass (fun _ => (E₀ : ℂ)) ≤ U / μ * E₀ :=
    stepCarry_w4_crude hc' hμ0 hμ1 hμc hU1 hs.sq_le hE0 _ fun _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg hE0]
  have hjU : (2 * U) ^ j ≤ U ^ (2 * m₀) := by
    calc (2 * U) ^ j ≤ (U ^ 2) ^ j := pow_le_pow_left₀ (by linarith) (by nlinarith) j
      _ = U ^ (2 * j) := by rw [← pow_mul, mul_comm]
      _ ≤ U ^ (2 * m₀) := pow_le_pow_right₀ hU1 (by omega)
  have hcr : (U + U / μ) * E₀ ≤ 12 / 1000 * b := by
    have e : (U + U / μ) * E₀ = (4 * (U ^ 4 + 2 * U ^ 9) * η * (2 * U) ^ j) * b := by
      rw [hE₀, hμ]
      field_simp
      ring
    have h1 : U ^ 4 ≤ U ^ 9 := pow_le_pow_right₀ hU1 (by omega)
    have h2 : 4 * (U ^ 4 + 2 * U ^ 9) * η * (2 * U) ^ j ≤ 12 * (η * U ^ (2 * m₀ + 9)) := by
      calc 4 * (U ^ 4 + 2 * U ^ 9) * η * (2 * U) ^ j ≤ 4 * (3 * U ^ 9) * η * U ^ (2 * m₀) := by
            gcongr
            linarith
        _ = 12 * (η * U ^ (2 * m₀ + 9)) := by ring
    rw [e]
    have h3 : 4 * (U ^ 4 + 2 * U ^ 9) * η * (2 * U) ^ j ≤ 12 / 1000 := by linarith
    exact mul_le_mul_of_nonneg_right h3 hb0
  have hW' : wNorm 4 d'.mass M' ≤ (1 + η) * (21 / 20 * wNorm 4 d.mass M) +
      wNorm 4 d'.mass (fun _ => (E₀ : ℂ)) := by
    have := mul_le_mul_of_nonneg_left hm4 (by linarith : (0 : ℝ) ≤ 1 + η)
    linarith
  exact stepCarry_srcNum (Real.sqrt_nonneg _) (stepCarry_w_nonneg 4 hc M) hη0 hη hSj hb0
    hl2 hW' hconst h hcr hbb

/-- The pairing line of the source bounds (10.8) at order `1 ≤ j ≤ m₀` passes to the next state
with a factor two (`S_j ≥ 1`). -/
private theorem stepCarry_srcPair (hs : StepCarry_Close d d' U η) {m₀ : ℕ}
    (hsm : η * U ^ (2 * m₀ + 9) ≤ 1 / 1000) {reg : ℝ} (hreg : 1 ≤ U * reg) (i : Fin 4) {j : ℕ}
    (hj : j ≤ m₀) (ξ ζ : Site l → ℂ) {Sj : ℝ} (hSj : 1 ≤ Sj)
    (h : ‖star ζ ⬝ᵥ (derIter (chord (ellOf d) i) j d.G *ᵥ ξ)‖ ≤
      Sj * bNorm d reg ξ * bNorm d reg ζ) :
    ‖star ζ ⬝ᵥ (derIter (chord (ellOf d') i) j d'.G *ᵥ ξ)‖ ≤
      2 * Sj * bNorm d' reg ξ * bNorm d' reg ζ := by
  obtain ⟨hU1, hη⟩ := stepCarry_Uη hs
  have hU2 := hs.two_le
  have hη0 := hs.η_nonneg
  obtain ⟨hh0, -, -, hh0', hhh, -⟩ := stepCarry_h hs
  have hsm5 : η * U ^ 5 ≤ 1 / 1000 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 (by omega)) hη0).trans hsm
  have hbx := stepCarry_bNorm hs hsm5 hreg ξ
  have hbz := stepCarry_bNorm hs hsm5 hreg ζ
  obtain ⟨-, -, hξ⟩ := stepCarry_xi hs hreg ξ
  obtain ⟨-, -, hζ⟩ := stepCarry_xi hs hreg ζ
  set bx := bNorm d reg ξ with hbxd
  set bz := bNorm d reg ζ with hbzd
  have hbx0 : 0 ≤ bx := Real.sqrt_nonneg _
  have hbz0 : 0 ≤ bz := Real.sqrt_nonneg _
  have hbx'0 : 0 ≤ bNorm d' reg ξ := Real.sqrt_nonneg _
  have hbz'0 : 0 ≤ bNorm d' reg ζ := Real.sqrt_nonneg _
  set κ := Real.sqrt d'.h / Real.sqrt d.h with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκ, div_le_one (Real.sqrt_pos.2 hh0)]
    exact Real.sqrt_le_sqrt hhh
  have hw' := stepCarry_chord_scale d d' hh0 hh0' i
  set X := derIter (chord (ellOf d) i) j d.G with hX
  set X' := derIter (chord (ellOf d) i) j d'.G with hX'
  have hXX : ∀ a b, ‖(X' - X) a b‖ ≤ (2 * U) ^ j * (2 * η) := fun a b => by
    rw [hX, hX', stepCarry_derIter_diff]
    exact mul_le_mul (stepCarry_wdiff hs i j a b) (hs.G_close a b) (norm_nonneg _)
      (by positivity)
  have hdot := stepCarry_dot_le (Bz := U * bz) (BX := (2 * U) ^ j * (2 * η)) (Bx := U * bx)
    hs.sq_le (by positivity) (by positivity) (by positivity) ζ ξ (X' - X) hζ hXX hξ
  have he : star ζ ⬝ᵥ (derIter (chord (ellOf d') i) j d'.G *ᵥ ξ) =
      ((κ ^ j : ℝ) : ℂ) * (star ζ ⬝ᵥ (X *ᵥ ξ) + star ζ ⬝ᵥ ((X' - X) *ᵥ ξ)) := by
    rw [hw', stepCarry_derIter_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, ← hX',
      ← dotProduct_add, ← add_mulVec, add_sub_cancel]
  have hjU : (2 * U) ^ j ≤ U ^ (2 * m₀) := by
    calc (2 * U) ^ j ≤ (U ^ 2) ^ j := pow_le_pow_left₀ (by linarith) (by nlinarith) j
      _ = U ^ (2 * j) := by rw [← pow_mul, mul_comm]
      _ ≤ U ^ (2 * m₀) := pow_le_pow_right₀ hU1 (by omega)
  have hcr : U * (U * bz * (U * ((2 * U) ^ j * (2 * η) * (U * bx)))) ≤
      2 / 1000 * (bx * bz) := by
    have e : U * (U * bz * (U * ((2 * U) ^ j * (2 * η) * (U * bx)))) =
        (2 * (η * U ^ 4 * (2 * U) ^ j)) * (bx * bz) := by ring
    have h1 : η * U ^ 4 * (2 * U) ^ j ≤ 1 / 1000 := by
      calc η * U ^ 4 * (2 * U) ^ j ≤ η * U ^ 9 * U ^ (2 * m₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 (by norm_num)) hη0) hjU
              (by positivity) (by positivity)
        _ = η * U ^ (2 * m₀ + 9) := by ring
        _ ≤ 1 / 1000 := hsm
    rw [e]
    have : 0 ≤ bx * bz := by positivity
    nlinarith
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hκ0 j)]
  have hκj : κ ^ j ≤ 1 := pow_le_one₀ hκ0 hκ1
  have hsum : ‖star ζ ⬝ᵥ (X *ᵥ ξ) + star ζ ⬝ᵥ ((X' - X) *ᵥ ξ)‖ ≤ (Sj + 2 / 1000) * (bx * bz) := by
    refine (norm_add_le _ _).trans ?_
    nlinarith
  have hs0 := norm_nonneg (star ζ ⬝ᵥ (X *ᵥ ξ) + star ζ ⬝ᵥ ((X' - X) *ᵥ ξ))
  have hprod : bx * bz ≤ 9 / 8 * bNorm d' reg ξ * (9 / 8 * bNorm d' reg ζ) :=
    mul_le_mul hbx hbz hbz0 (by positivity)
  calc κ ^ j * ‖star ζ ⬝ᵥ (X *ᵥ ξ) + star ζ ⬝ᵥ ((X' - X) *ᵥ ξ)‖
      ≤ (Sj + 2 / 1000) * (bx * bz) := (mul_le_of_le_one_left hs0 hκj).trans hsum
    _ ≤ (Sj + 2 / 1000) * (9 / 8 * bNorm d' reg ξ * (9 / 8 * bNorm d' reg ζ)) := by
        gcongr
    _ ≤ 2 * Sj * bNorm d' reg ξ * bNorm d' reg ζ := by
        have : 0 ≤ bNorm d' reg ξ * bNorm d' reg ζ := by positivity
        nlinarith

/-- The source bounds (10.8) through order `m₀` with constants `S_j ≥ 1` and regularizer
`reg ≥ 1/U` pass to the next state with `2S_j`. -/
private theorem stepCarry_sources (hs : StepCarry_Close d d' U η) (m₀ : ℕ)
    (hsm : η * U ^ (2 * m₀ + 9) ≤ 1 / 1000) (V : Set (Site l → ℂ)) (reg : ℝ) (S : ℕ → ℝ)
    (hreg : 1 ≤ U * reg) (hS : ∀ i ≤ m₀, 1 ≤ S i) (h : SourceBoundOn d V reg m₀ S) :
    SourceBoundOn d' V reg m₀ (fun i => 2 * S i) := by
  intro i ξ hξ
  obtain ⟨ha, hb⟩ := h i ξ hξ
  refine ⟨fun j hj A' hA' => ?_, fun j hj1 hj ζ hζ => ?_⟩
  · obtain ⟨A, hA, hAA⟩ : ∃ A ∈ ({d.G, d.Gᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
        ∀ a b, ‖A' a b - A a b‖ ≤ 2 * η := by
      rcases hA' with h' | h'
      · exact ⟨d.G, Or.inl rfl, fun a b => by rw [h']; exact hs.G_close a b⟩
      · refine ⟨d.Gᴴ, Or.inr rfl, fun a b => ?_⟩
        rw [Set.mem_singleton_iff.1 h', conjTranspose_apply, conjTranspose_apply, ← star_sub,
          norm_star]
        exact hs.G_close b a
    exact stepCarry_srcOut hs hsm hreg i hj hAA ξ (hS j hj) (ha j hj A hA)
  · exact stepCarry_srcPair hs hsm hreg i hj ξ ζ (hS j hj) (hb j hj1 hj ζ hζ)

end Close

/-! ### The step of the frozen process -/

section Step

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The radius `cV^{−a₀}` is at least `N_g^{−(A_F+17)}` once `1/c ≤ N_g`, `1 ≤ V ≤ N_g` and
`a₀⁺ ≤ A_F + 16`. -/
private theorem stepCarry_radius {Ng V c a₀ AF : ℝ} (hc : 0 < c) (hcN : 1 / c ≤ Ng)
    (hV1 : 1 ≤ V) (hVN : V ≤ Ng) (ha : max a₀ 0 ≤ AF + 16) :
    Ng ^ (-(AF + 17)) ≤ c * V ^ (-a₀) := by
  set A0 := max a₀ 0 with hA0def
  have hA0 : 0 ≤ A0 := le_max_right _ _
  have ha0 : a₀ ≤ A0 := le_max_left _ _
  have hNg1 : 1 ≤ Ng := hV1.trans hVN
  have hNg0 : 0 < Ng := by linarith
  have hV0 : 0 < V := by linarith
  have h1 : Ng ^ (-(A0 + 1)) = Ng ^ (-A0) * Ng⁻¹ := by
    rw [neg_add, Real.rpow_add hNg0, Real.rpow_neg_one]
  have h2 : Ng ^ (-A0) ≤ V ^ (-A0) := Real.rpow_le_rpow_of_nonpos hV0 hVN (by linarith)
  have h3 : V ^ (-A0) ≤ V ^ (-a₀) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have h4 : Ng⁻¹ ≤ c := by
    rw [div_le_iff₀ hc] at hcN
    rw [inv_le_iff_one_le_mul₀ hNg0]
    linarith
  have hr : Ng ^ (-(A0 + 1)) ≤ c * V ^ (-a₀) := by
    calc Ng ^ (-(A0 + 1)) = Ng ^ (-A0) * Ng⁻¹ := h1
      _ ≤ V ^ (-a₀) * c := mul_le_mul (h2.trans h3) h4 (by positivity) (by positivity)
      _ = c * V ^ (-a₀) := mul_comm _ _
  exact (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)).trans hr

omit [NeZero l] in
/-- On a mesh `N_g^{−(2A_F+36)}` with `v ≤ Δ` and `x² ≤ N_g`, both the time step `Δ` and the
step `√v x` in the potential are at most `N_g^{−(A_F+17)}`. -/
private theorem stepCarry_small {Ng AF Δ v x : ℝ} (hN : 1 ≤ Ng) (hAF : 0 ≤ AF)
    (hΔ : Δ ≤ Ng ^ (-(2 * AF + 36))) (hv0 : 0 ≤ v) (hv : v ≤ Δ) (hx0 : 0 ≤ x)
    (hxN : x ^ 2 ≤ Ng) : Δ ≤ Ng ^ (-(AF + 17)) ∧ Real.sqrt v * x ≤ Ng ^ (-(AF + 17)) := by
  have hNg0 : 0 < Ng := by linarith
  refine ⟨hΔ.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith)), ?_⟩
  have hε0 : 0 ≤ Ng ^ (-(AF + 17)) := Real.rpow_nonneg hNg0.le _
  refine (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) hx0) hε0 two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hv0]
  have h1 : v * x ^ 2 ≤ Ng ^ (-(2 * AF + 36)) * Ng :=
    mul_le_mul (hv.trans hΔ) hxN (sq_nonneg _) (Real.rpow_nonneg hNg0.le _)
  have h2 : Ng ^ (-(2 * AF + 36)) * Ng = Ng ^ (-(2 * AF + 35)) := by
    rw [show -(2 * AF + 35) = -(2 * AF + 36) + 1 by ring, Real.rpow_add hNg0, Real.rpow_one]
  have h3 : (Ng ^ (-(AF + 17))) ^ 2 = Ng ^ (-(2 * AF + 34)) := by
    rw [sq, ← Real.rpow_add hNg0]
    ring_nf
  rw [h3]
  exact (h1.trans h2.le).trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))

/-- The mean value bound from a joint cap: inside the product ball,
`|F(Z′, s′) − F(Z, s)| ≤ K max(‖Z′ − Z‖, |s′ − s|)`. -/
private theorem stepCarry_lip {F : (Site l → ℝ) × ℝ → ℝ} {Z Z' : Site l → ℝ}
    {s s' ρ K ε : ℝ} (h : JointCap F Z s ρ K) (hε : ε ≤ ρ) (hZ : ‖Z' - Z‖ ≤ ε)
    (hs : |s' - s| ≤ ε) : |F (Z', s') - F (Z, s)| ≤ K * ε := by
  have hmem : ∀ p : (Site l → ℝ) × ℝ, p ∈ Metric.closedBall (Z, s) ρ →
      ‖p.1 - Z‖ ≤ ρ ∧ |p.2 - s| ≤ ρ := by
    intro p hp
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, Real.dist_eq] at hp
    exact hp
  have hdiff : ∀ p ∈ Metric.closedBall (Z, s) ρ, DifferentiableAt ℝ F p := by
    intro p hp
    obtain ⟨h1, h2⟩ := hmem p hp
    have := (h p.1 p.2 h1 h2).1
    rw [Prod.mk.eta] at this
    exact this.differentiableAt (by norm_num)
  have hbd : ∀ p ∈ Metric.closedBall (Z, s) ρ, ‖fderiv ℝ F p‖ ≤ K := by
    intro p hp
    obtain ⟨h1, h2⟩ := hmem p hp
    have := (h p.1 p.2 h1 h2).2 1 (by simp)
    rw [Prod.mk.eta, norm_iteratedFDeriv_one] at this
    exact this
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hs.trans hε)
  have hx : (Z, s) ∈ Metric.closedBall (Z, s) ρ := Metric.mem_closedBall_self hρ0
  have hy : (Z', s') ∈ Metric.closedBall (Z, s) ρ := by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, Real.dist_eq]
    exact ⟨hZ.trans hε, hs.trans hε⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hbd _ hx)
  have key := (convex_closedBall (Z, s) ρ).norm_image_sub_le_of_norm_fderiv_le hdiff hbd hx hy
  rw [Real.norm_eq_abs] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ hK0)
  rw [Prod.mk_sub_mk, Prod.norm_mk, max_le_iff, Real.norm_eq_abs]
  exact ⟨hZ, hs⟩

omit [NeZero l] in
/-- The smallness of the step: with `K ≤ N_g^{a₂⁺+1}` (`C ≤ N_g`, `1 ≤ V ≤ N_g`),
`U ≤ 3N_g`, `A_F ≥ a₀⁺ + a₂⁺ + P + 20` and `1000·3^P ≤ N_g`,
`max(CV^{a₂}, 1) N_g^{−(A_F+17)} U^P ≤ 1/1000`. -/
private theorem stepCarry_smallness {Ng V U C a₀ a₂ AF : ℝ} {P : ℕ} (hN : 1 ≤ Ng)
    (hCN : C ≤ Ng) (hV1 : 1 ≤ V) (hVN : V ≤ Ng) (hU0 : 0 ≤ U) (hU : U ≤ 3 * Ng)
    (hAF : max a₀ 0 + max a₂ 0 + (P : ℝ) + 20 ≤ AF) (h3 : 1000 * 3 ^ P ≤ Ng) :
    max (C * V ^ a₂) 1 * Ng ^ (-(AF + 17)) * U ^ P ≤ 1 / 1000 := by
  set A2 := max a₂ 0 with hA2def
  have hA2 : 0 ≤ A2 := le_max_right _ _
  have ha2 : a₂ ≤ A2 := le_max_left _ _
  have hA1 : 0 ≤ max a₀ 0 := le_max_right _ _
  have hNg0 : 0 < Ng := by linarith
  have hV0 : 0 < V := by linarith
  have hK : max (C * V ^ a₂) 1 ≤ Ng ^ (A2 + 1) := by
    refine max_le ?_ (Real.one_le_rpow hN (by linarith))
    rcases le_or_gt C 0 with hC0 | hC0
    · have : C * V ^ a₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 (Real.rpow_nonneg hV0.le _)
      exact this.trans (Real.rpow_nonneg hNg0.le _)
    · have hVa : V ^ a₂ ≤ Ng ^ A2 :=
        (Real.rpow_le_rpow_of_exponent_le hV1 ha2).trans (Real.rpow_le_rpow hV0.le hVN hA2)
      calc C * V ^ a₂ ≤ Ng * Ng ^ A2 := mul_le_mul hCN hVa (by positivity) hNg0.le
        _ = Ng ^ (A2 + 1) := by rw [Real.rpow_add hNg0, Real.rpow_one, mul_comm]
  have hUP : U ^ P ≤ 3 ^ P * Ng ^ (P : ℝ) := by
    rw [Real.rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ hU0 hU P
  have hexp : Ng ^ (A2 + 1) * Ng ^ (-(AF + 17)) * Ng ^ (P : ℝ) ≤ Ng ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hNg0, ← Real.rpow_add hNg0]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hε0 : 0 ≤ Ng ^ (-(AF + 17)) := Real.rpow_nonneg hNg0.le _
  have h3P : (0 : ℝ) < 3 ^ P := by positivity
  calc max (C * V ^ a₂) 1 * Ng ^ (-(AF + 17)) * U ^ P
      ≤ Ng ^ (A2 + 1) * Ng ^ (-(AF + 17)) * (3 ^ P * Ng ^ (P : ℝ)) := by gcongr
    _ = 3 ^ P * (Ng ^ (A2 + 1) * Ng ^ (-(AF + 17)) * Ng ^ (P : ℝ)) := by ring
    _ ≤ 3 ^ P * Ng ^ (-1 : ℝ) := by gcongr
    _ ≤ 1 / 1000 := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ hNg0 (by norm_num)]
        linarith

end Step




/-- One step of a run from a node in its guard carries the bounds of the pre-return state
(10.7) and the source bounds (10.8) with a factor two: under an entry cap `e^t` with
`t ≤ p = 1 + log L²` at the node, the cap `2e^t`, the sum cap `2Z`, `J₀ + J_{2n} ≤ 2H_n`,
the cell bounds at order `n` with `2A_n` and the source bounds with `2S` (regularizer at least
`e^{−p}`) hold at the next node. -/
theorem uniform_stepCarry (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) (n m₀ : ℕ) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (nn : ℕ)
      (Ωs : Fin (nn + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (r : Run l nn Ωs)
      (Ng N0' D : ℝ) (ω : GridSpace (Site l) nn Ωs) (j : ℕ),
      N0 ≤ Ng → GridSizes l r.γ r.g Ng r.x N0' AF D → |r.E| ≤ 4 → r.gp.q = q →
      BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2) → gridTime r.g nn ≤ pVol l →
      (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) →
      ∀ t : ℝ, t ≤ pVol l → LogCapLe (r.dat ω j) t →
      LogCapLe (r.dat ω (j + 1)) (t + Real.log 2) ∧
      (∀ Z : ℝ, (∀ x x' z, ‖(r.dat ω j).ν x‖ + 1 / (r.dat ω j).y x + ‖(r.dat ω j).G x' z‖ ≤ Z) →
        ∀ x x' z, ‖(r.dat ω (j + 1)).ν x‖ + 1 / (r.dat ω (j + 1)).y x +
          ‖(r.dat ω (j + 1)).G x' z‖ ≤ 2 * Z) ∧
      (∀ Hn : ℝ, 1 ≤ Hn → (r.dat ω j).J 0 + (r.dat ω j).J (2 * n) ≤ Hn →
        (r.dat ω (j + 1)).J 0 + (r.dat ω (j + 1)).J (2 * n) ≤ 2 * Hn) ∧
      (∀ (cg : Spatial.CellGrid l) (An : ℝ), 1 ≤ An → CellWeighted (r.dat ω j) n An cg →
        CellWeighted (r.dat ω (j + 1)) n (2 * An) cg) ∧
      ∀ (V : Set (Site l → ℂ)) (reg : ℝ) (S : ℕ → ℝ), Real.exp (-pVol l) ≤ reg →
        (∀ i ≤ m₀, 1 ≤ S i) → SourceBoundOn (r.dat ω j) V reg m₀ S →
        SourceBoundOn (r.dat ω (j + 1)) V reg m₀ (fun i => 2 * S i) := by
  obtain ⟨c₁, hc₁, a₀₁, a₂₁, C₁, hDS⟩ := derivCaps_state' q hq aH
  set P : ℕ := 2 * n + 2 * m₀ + 20 with hP
  refine ⟨max a₀₁ 0 + max a₂₁ 0 + (P : ℝ) + 20, fun AF hAF => ?_⟩
  have hA1 : 0 ≤ max a₀₁ 0 := le_max_right _ _
  have hA2 : 0 ≤ max a₂₁ 0 := le_max_right _ _
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  refine ⟨max (max 1 (1 / c₁)) (max C₁ (1000 * 3 ^ P)), ?_⟩
  intro l _ nn Ωs _ r Ng N0' D ω j hN hsz hE hq' hB hT hZ t ht hcap
  obtain ⟨hγ, hγ1, hγV, -, hlN, hmesh, hx1, -, hxN⟩ := hsz
  have hN1 : 1 ≤ Ng := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hc₁N : 1 / c₁ ≤ Ng := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hCN : C₁ ≤ Ng := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have h3N : 1000 * 3 ^ P ≤ Ng := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hNg0 : 0 < Ng := by linarith
  have hAF0 : 0 ≤ AF := by linarith
  -- the step of the frozen process
  have hΔ0 : 0 ≤ r.t (j + 1) - r.t j :=
    sub_nonneg.2 (chain_time_mono r.g (Nat.le_succ (r.k₀ + j)))
  have hΔ : r.t (j + 1) - r.t j ≤ Ng ^ (-(2 * AF + 36)) :=
    (Spatial.empiricalStep_step_le_mesh r.g (r.k₀ + j)).trans hmesh
  obtain ⟨hv0, hv⟩ := Spatial.empiricalStep_stepVar_le r.g hγ.le (r.k₀ + j)
  have hvΔ : r.g.stepVarN r.γ (r.k₀ + j) ≤ r.t (j + 1) - r.t j :=
    hv.trans (mul_le_of_le_one_left hΔ0 hγ1)
  obtain ⟨hΔε, hvε⟩ := stepCarry_small hN1 hAF0 hΔ hv0 hvΔ (by linarith) hxN
  have hZε : ‖(r.st ω (j + 1)).2 - (r.st ω j).2‖ ≤ Ng ^ (-(AF + 17)) :=
    (frozenSeq_step_le r.g r.γ (r.guard ω) (by linarith) r.k₀ r.z₀ ω j).trans hvε
  have hsε : |r.t (j + 1) - r.t j| ≤ Ng ^ (-(AF + 17)) := by
    rw [abs_of_nonneg hΔ0]
    exact hΔε
  -- the caps at node `j`
  obtain ⟨hdom, hRG, hcapV⟩ := hZ
  have hs0 : 0 ≤ r.t j := chain_time_nonneg _ _
  have hsV : r.t j ≤ 1 + Real.log ((l : ℝ) ^ 2) := (i9_time_le_end r.g _).trans hT
  have hcp : CappedPt (r.H0 ω) r.E r.γ q ((l : ℝ) ^ 2) (r.st ω j).2 (r.t j) := by
    rw [← hq']
    exact ⟨hdom, hRG.1, hcapV⟩
  have hr₁ := stepCarry_radius hc₁ hc₁N hV1 hlN (a₀ := a₀₁) (AF := AF) (by linarith)
  have hcaps := fun a b => hDS l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (r.t j) (r.st ω j).2 hB hE hγ
    hγ1 hV1 hγV le_rfl hs0 hsV hcp a b
  set η := max (C₁ * ((l : ℝ) ^ 2) ^ a₂₁) 1 * Ng ^ (-(AF + 17)) with hη
  have hε0 : 0 ≤ Ng ^ (-(AF + 17)) := Real.rpow_nonneg hNg0.le _
  have hη0 : 0 ≤ η := mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hε0
  have hlip : ∀ F : (Site l → ℝ) × ℝ → ℝ, JointCap F (r.st ω j).2 (r.t j)
      (c₁ * ((l : ℝ) ^ 2) ^ (-a₀₁)) (C₁ * ((l : ℝ) ^ 2) ^ a₂₁) →
      |F ((r.st ω (j + 1)).2, r.t (j + 1)) - F ((r.st ω j).2, r.t j)| ≤ η := fun F hF =>
    (stepCarry_lip hF hr₁ hZε hsε).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hε0)
  have hεη : r.t (j + 1) - r.t j ≤ η :=
    hΔε.trans (le_mul_of_one_le_left hε0 (le_max_right _ _))
  -- `U = eL²`
  set U := Real.exp (pVol l) with hUdef
  have hUe : U = Real.exp 1 * (l : ℝ) ^ 2 := by
    rw [hUdef, pVol, Real.exp_add, Real.exp_log (by positivity)]
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hU2 : 2 ≤ U := by
    rw [hUe]
    calc (2 : ℝ) = 2 * 1 := by norm_num
      _ ≤ Real.exp 1 * (l : ℝ) ^ 2 := mul_le_mul he2 hV1 zero_le_one (by positivity)
  have hlU : (l : ℝ) ^ 2 ≤ U := by
    rw [hUe]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hU3 : U ≤ 3 * Ng := by
    rw [hUe]
    exact mul_le_mul he3 hlN (by positivity) (by norm_num)
  have hsmall : η * U ^ P ≤ 1 / 1000 :=
    stepCarry_smallness hN1 hCN hV1 hlN (by linarith) hU3 hAF h3N
  have hU1 : 1 ≤ U := by linarith
  have hsmk : ∀ k, k ≤ P → η * U ^ k ≤ 1 / 1000 := fun k hk =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 hk) hη0).trans hsmall
  have hηU : η * U ≤ 1 / 1000 := by
    have := hsmk 1 (by omega)
    rwa [pow_one] at this
  have htU : Real.exp t ≤ U := Real.exp_le_exp.2 ht
  -- the positive root and `Im G ⪰ 0` at node `j`
  have hpos : IsPositiveRoot (respHam' (r.H0 ω) (r.st ω j).2) r.E (remVar r.γ (r.t j))
      (rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) := by
    have e : rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j) = hdom.choose := by
      unfold rootField'
      exact dite_eq_left_of_eq_true (eq_true hdom)
    rw [e]
    exact hdom.choose_spec.choose_spec.1
  have hβpos : 0 < remVar r.γ (r.t j) := by
    unfold remVar
    positivity
  have hIm : ∀ ξ : Site l → ℂ, 0 ≤ (star ξ ⬝ᵥ ((r.dat ω j).G *ᵥ ξ)).im := fun ξ =>
    stepCarry_imG (stepCarry_realSym hB.1 _) hβpos.le hpos ξ
  have hy0 : ∀ a, 0 < (r.dat ω j).y a := fun a => i9_y_pos hB.1 hγ hdom a
  have hcapν : ∀ a, ‖(r.dat ω j).ν a‖ + 1 / (r.dat ω j).y a ≤ U := fun a =>
    ((le_max_left _ _).trans ((le_max_right _ _).trans (hcap a a a))).trans htU
  have hcapG : ∀ a b, ‖(r.dat ω j).G a b‖ ≤ U := fun a b =>
    ((le_max_right _ _).trans ((le_max_right _ _).trans (hcap a a b))).trans htU
  -- the closeness of the two nodes
  have hlogy : ∀ a, |Real.log ((r.dat ω (j + 1)).y a) - Real.log ((r.dat ω j).y a)| ≤ η :=
    fun a => hlip _ (hcaps a a).1
  have hre : ∀ a, |((r.dat ω (j + 1)).ν a).re - ((r.dat ω j).ν a).re| ≤ η :=
    fun a => hlip _ (hcaps a a).2.1
  have him : ∀ a, |((r.dat ω (j + 1)).ν a).im - ((r.dat ω j).ν a).im| ≤ η :=
    fun a => hlip _ (hcaps a a).2.2.1
  have hgre : ∀ a b, |(gPr (r.dat ω (j + 1)) a b).re - (gPr (r.dat ω j) a b).re| ≤ η :=
    fun a b => hlip _ (hcaps a b).2.2.2.2.2.1
  have hgim : ∀ a b, |(gPr (r.dat ω (j + 1)) a b).im - (gPr (r.dat ω j) a b).im| ≤ η :=
    fun a b => hlip _ (hcaps a b).2.2.2.2.2.2
  have hν : ∀ a, ‖(r.dat ω (j + 1)).ν a - (r.dat ω j).ν a‖ ≤ 2 * η := fun a => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im]
    linarith [hre a, him a]
  have hm1 : 1 ≤ (r.dat ω j).m := by
    change 1 ≤ 1 / r.γ
    rw [le_div_iff₀ hγ]
    linarith
  have hG : ∀ a b, ‖(r.dat ω (j + 1)).G a b - (r.dat ω j).G a b‖ ≤ 2 * η := fun a b => by
    have e : gPr (r.dat ω (j + 1)) a b - gPr (r.dat ω j) a b =
        ((r.dat ω j).m : ℂ) * ((r.dat ω (j + 1)).G a b - (r.dat ω j).G a b) := by
      simp only [gPr, Matrix.smul_apply, smul_eq_mul]
      rw [show (r.dat ω (j + 1)).m = (r.dat ω j).m from rfl, ← mul_sub]
    have h1 : ‖gPr (r.dat ω (j + 1)) a b - gPr (r.dat ω j) a b‖ ≤ 2 * η := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im]
      linarith [hgre a b, hgim a b]
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
    have h2 := norm_nonneg ((r.dat ω (j + 1)).G a b - (r.dat ω j).G a b)
    exact (le_mul_of_one_le_left h2 hm1).trans h1
  have hy1 : ∀ a, 0 < (r.dat ω (j + 1)).y a := fun a => by
    have h1 : 1 / (r.dat ω j).y a ≤ U := by
      linarith [hcapν a, norm_nonneg ((r.dat ω j).ν a)]
    rw [div_le_iff₀ (hy0 a)] at h1
    have h2 := (abs_le.1 (him a)).1
    have h3 : η * U < (r.dat ω j).y a * U := by linarith
    have h4 : η < ((r.dat ω j).ν a).im := lt_of_mul_lt_mul_right h3 (by linarith)
    change 0 < ((r.dat ω (j + 1)).ν a).im
    linarith
  have hβeq : (r.dat ω (j + 1)).β =
      (r.dat ω j).β * Real.exp (-(r.t (j + 1) - r.t j)) := by
    change r.γ * Real.exp (-r.t (j + 1)) = r.γ * Real.exp (-r.t j) *
      Real.exp (-(r.t (j + 1) - r.t j))
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hβ1 : (r.dat ω j).β ≤ 1 := by
    change r.γ * Real.exp (-r.t j) ≤ 1
    have : Real.exp (-r.t j) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc r.γ * Real.exp (-r.t j) ≤ 1 * 1 := mul_le_mul hγ1 this (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have hβU : 1 ≤ U ^ 2 * (r.dat ω j).β := by
    change 1 ≤ U ^ 2 * (r.γ * Real.exp (-r.t j))
    have hγl : 1 ≤ r.γ * (l : ℝ) ^ 2 := by
      rw [div_le_iff₀ hγ] at hγV
      linarith
    have hUe' : 1 ≤ U * Real.exp (-r.t j) := by
      rw [hUdef, ← Real.exp_add]
      exact Real.one_le_exp (by rw [pVol]; linarith)
    have hγU : 1 ≤ U * r.γ := by
      calc (1 : ℝ) ≤ r.γ * (l : ℝ) ^ 2 := hγl
        _ ≤ r.γ * U := mul_le_mul_of_nonneg_left hlU hγ.le
        _ = U * r.γ := mul_comm _ _
    have : U ^ 2 * (r.γ * Real.exp (-r.t j)) = (U * r.γ) * (U * Real.exp (-r.t j)) := by ring
    rw [this]
    exact one_le_mul_of_one_le_of_one_le hγU hUe'
  have hcl : StepCarry_Close (r.dat ω j) (r.dat ω (j + 1)) U η :=
    { two_le := hU2
      sq_le := hlU
      one_le_m := hm1
      m_le := by
        change 1 / r.γ ≤ U
        linarith
      m_eq := rfl
      β_pos := hβpos
      β_le := hβ1
      β_ge := hβU
      step := ⟨r.t (j + 1) - r.t j, hΔ0, hεη, hβeq⟩
      y_pos := hy0
      y_pos' := hy1
      log_y := hlogy
      ν_close := hν
      G_close := hG
      cap_ν := hcapν
      cap_G := hcapG
      im_nonneg := hIm
      η_nonneg := hη0
      η_small := hηU }
  refine ⟨stepCarry_cap hcl hcap, fun Z hZ => stepCarry_sumCap hcl Z hZ,
    fun Hn h1 h => stepCarry_moments hcl n (hsmk _ (by omega)) Hn h1 h,
    fun cg An h1 h => stepCarry_cells hcl n (hsmk _ (by omega)) cg An h1 h,
    fun V reg S hreg hS h => stepCarry_sources hcl m₀ (hsmk _ (by omega)) V reg S ?_ hS h⟩
  calc (1 : ℝ) = U * Real.exp (-pVol l) := by
        rw [hUdef, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ ≤ U * reg := mul_le_mul_of_nonneg_left hreg (by linarith)

end Anderson2D.Unif
