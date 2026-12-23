module

public import Anderson2D.Stage.UnitFrame

/-!
# The active conjugation at one state

The column and fourth-norm bounds (14.15) [wa:active] of §14.6 at one state: the row test (14.11)
[wa:high] bounds the columns of `WCW⁻¹` at a larger rate, the minimum mass gives crude fourth
norms there, (14.7) [wa:scalar] gives a saving at rate zero, and the two are interpolated.
The weight may be frozen at an earlier time of the same stage.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- `T = WCW⁻¹` for `W = exp φ` (§14.6). -/
def conjActiveCol_T (d : RespData l) (φ : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) * d.C *
    diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))

/-! ### Norms on counting vectors -/

private theorem col_wNorm_nonneg {p : ℝ} {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    (u : Site l → ℂ) : 0 ≤ wNorm p c u :=
  Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
    mul_nonneg (Real.rpow_nonneg (hc x).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

private theorem col_wNorm_two (c : Site l → ℝ) (u : Site l → ℂ) :
    wNorm 2 c u = Real.sqrt (∑ a, ‖u a‖ ^ 2) := by
  unfold wNorm
  rw [Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  norm_num

private theorem col_wNorm_four (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (u : Site l → ℂ) :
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

/-- `‖u‖_{4,c} ≤ B` from `Σ c⁻¹|u|⁴ ≤ B⁴`. -/
private theorem col_wNorm_four_le {c : Site l → ℝ} (hc : ∀ x, 0 < c x) {u : Site l → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 ≤ B ^ 4) : wNorm 4 c u ≤ B :=
  le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hB (by rw [col_wNorm_four c hc]; exact h)

private theorem col_wNorm_add {c : Site l → ℝ} (hc : ∀ x, 0 < c x) (u v : Site l → ℂ) :
    wNorm 4 c (u + v) ≤ wNorm 4 c u + wNorm 4 c v := by
  have e : ∀ u : Site l → ℂ, wNorm 4 c u =
      (∑ x, (c x ^ (-(1 / 4) : ℝ) * ‖u x‖) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := fun u => by
    unfold wNorm
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (hc x).le _) (norm_nonneg _), ← Real.rpow_mul (hc x).le]
    norm_num
  rw [e, e, e]
  refine le_trans ?_ (Real.Lp_add_le_of_nonneg (p := 4) Finset.univ (by norm_num)
    (f := fun x => c x ^ (-(1 / 4) : ℝ) * ‖u x‖) (g := fun x => c x ^ (-(1 / 4) : ℝ) * ‖v x‖)
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hc x).le _) (norm_nonneg _))
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hc x).le _) (norm_nonneg _)))
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (mul_nonneg
    (Real.rpow_nonneg (hc x).le _) (norm_nonneg _)) _) (Finset.sum_le_sum fun x _ => ?_)
    (by norm_num)
  have h0 := Real.rpow_nonneg (hc x).le (-(1 / 4) : ℝ)
  refine Real.rpow_le_rpow (mul_nonneg h0 (norm_nonneg _)) ?_ (by norm_num)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h0

/-- `‖u‖_{4,c} ≤ (c₁⁻¹)^{1/4}‖u‖₂` for `c ≥ c₁`. -/
private theorem col_wNorm_crude {c : Site l → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁) (hc : ∀ x, c₁ ≤ c x)
    (u : Site l → ℂ) :
    wNorm 4 c u ≤ c₁⁻¹ ^ (1 / 4 : ℝ) * Real.sqrt (∑ a, ‖u a‖ ^ 2) := by
  have hc0 : ∀ x, 0 < c x := fun x => hc₁.trans_le (hc x)
  have hS : 0 ≤ ∑ a, ‖u a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine col_wNorm_four_le hc0 (by positivity) ?_
  have e1 : (c₁⁻¹ ^ (1 / 4 : ℝ)) ^ 4 = c₁⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 hc₁.le)]
    norm_num
  have e2 : Real.sqrt (∑ a, ‖u a‖ ^ 2) ^ 4 = (∑ a, ‖u a‖ ^ 2) * ∑ a, ‖u a‖ ^ 2 := by
    rw [show Real.sqrt (∑ a, ‖u a‖ ^ 2) ^ 4 = (Real.sqrt (∑ a, ‖u a‖ ^ 2) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hS, sq]
  rw [mul_pow, e1, e2, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : ‖u a‖ ^ 2 ≤ ∑ a, ‖u a‖ ^ 2 :=
    Finset.single_le_sum (f := fun a => ‖u a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have h2 : (c a)⁻¹ ≤ c₁⁻¹ := inv_anti₀ hc₁ (hc a)
  calc (c a)⁻¹ * ‖u a‖ ^ 4 = (c a)⁻¹ * ‖u a‖ ^ 2 * ‖u a‖ ^ 2 := by ring
    _ ≤ c₁⁻¹ * (∑ a, ‖u a‖ ^ 2) * ‖u a‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact mul_le_mul h2 h1 (sq_nonneg _) (inv_nonneg.2 hc₁.le)

/-- `‖Mu‖₂² ≤ (Σ_{ab}|M_ab|²)‖u‖₂²`. -/
private theorem col_hs (M : Matrix (Site l) (Site l) ℂ) (u : Site l → ℂ) :
    ∑ a, ‖(M *ᵥ u) a‖ ^ 2 ≤ (∑ a, ∑ b, ‖M a b‖ ^ 2) * ∑ b, ‖u b‖ ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq
    (Finset.sum_congr rfl fun b _ => norm_mul _ _)) 2).trans ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-! ### The Ward structure in the form used here -/

/-- `|C_xz|² = Kc_x𝒫_xz` in both orientations. -/
private theorem col_C_sq (d : RespData l) (hd : RootState d) (x z : Site l) :
    ‖d.C x z‖ ^ 2 = d.m * d.mass x * d.P x z ∧ ‖d.C z x‖ ^ 2 = d.m * d.mass x * d.P x z := by
  obtain ⟨-, -, hrev, -, hc, -, -⟩ := field_markov d hd
  have hm := hd.2.1
  have key : ∀ x z, ‖d.C x z‖ ^ 2 = d.m * d.mass x * d.P x z := fun x z => by
    have h1 := (hc x).ne'
    have h2 := (hc z).ne'
    simp only [RespData.P, RespData.D]
    field_simp
  refine ⟨key x z, ?_⟩
  rw [key z x, mul_assoc, ← hrev x z, ← mul_assoc]

/-- `C` is invertible at a positive solution. -/
private theorem col_C_isUnit (d : RespData l) (hd : RootState d) : IsUnit d.C.det := by
  obtain ⟨hβ, -, H, E, -, hν, hG⟩ := hd
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have e : d.C = diagonal (fun a => (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ)) * d.G *
      diagonal (fun a => (Real.sqrt (d.y a) : ℂ)) := by
    ext a b
    rw [mul_diagonal, diagonal_mul]
    rfl
  have hs : ∀ a, (Real.sqrt (d.y a) : ℂ) ≠ 0 := fun a =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy a)).ne'
  have hGu : IsUnit d.G.det := by
    rw [hG]
    exact isUnit_nonsing_inv_det _ hν.1
  rw [e, det_mul, det_mul, det_diagonal, det_diagonal]
  refine (IsUnit.mul ?_ hGu).mul ?_
  · exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ =>
      mul_ne_zero (Complex.ofReal_ne_zero.2 hβ.ne') (hs a))
  · exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => hs a)

/-- `‖C‖ ≤ 1` at a positive solution. -/
theorem conjActiveCol_contract (d : RespData l) (hd : RootState d) : OpNormLe d.C 1 := by
  obtain ⟨-, -, -, -, -, -, h⟩ := field_markov d hd
  have h1 := h 1 le_rfl
  have e : passiveC d.C 1 = d.C := by
    simp [passiveC, Matrix.nonsing_inv_nonsing_inv d.C (col_C_isUnit d hd)]
  rwa [e, div_one] at h1

private theorem col_mulVec_single (M : Matrix (Site l) (Site l) ℂ) (x : Site l) :
    M *ᵥ Pi.single x 1 = fun z => M z x := by
  rw [mulVec_single_one]
  rfl

private theorem col_single_sq (x : Site l) :
    ∑ a, ‖(Pi.single x (1 : ℂ) : Site l → ℂ) a‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- `Kc_x ≤ 1`. -/
private theorem col_mass_le (d : RespData l) (hd : RootState d) (x : Site l) :
    d.m * d.mass x ≤ 1 := by
  have h := conjActiveCol_contract d hd (Pi.single x 1)
  rw [col_mulVec_single, col_single_sq] at h
  simp only [fun z => (col_C_sq d hd x z).2, ← Finset.mul_sum, (field_markov d hd).2.1 x] at h
  linarith

/-! ### Conjugated columns -/

private theorem col_T_apply (d : RespData l) (φ : Site l → ℝ) (z x : Site l) :
    conjActiveCol_T d φ z x = ((Real.exp (φ z - φ x) : ℝ) : ℂ) * d.C z x := by
  rw [conjActiveCol_T, mul_diagonal, diagonal_mul, sub_eq_add_neg, Real.exp_add]
  push_cast
  ring

/-- The squared column norm of `T = WCW⁻¹` is `Kc_x Σ_z e^{2(φ_z − φ_x)}𝒫_xz`. -/
theorem conjActiveCol_colSq (d : RespData l) (hd : RootState d) (φ : Site l → ℝ) (x : Site l) :
    ∑ z, ‖conjActiveCol_T d φ z x‖ ^ 2 =
      d.m * d.mass x * ∑ z, Real.exp (2 * (φ z - φ x)) * d.P x z := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [col_T_apply, norm_mul, mul_pow, (col_C_sq d hd x z).2, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← Real.exp_natCast_mul]
  push_cast
  ring

/-- `T` at the weight `θφ` as a two-sided power conjugation. -/
private theorem col_T_wPow (d : RespData l) (φ : Site l → ℝ) (θ : ℝ) :
    conjActiveCol_T d (fun x => θ * φ x) =
      wPow (fun x => Real.exp (φ x)) θ * d.C * wPow (fun x => Real.exp (φ x)) (-θ) := by
  unfold conjActiveCol_T wPow
  congr 2
  · congr 1
    funext x
    rw [← Real.exp_mul, mul_comm]
  · funext x
    rw [← Real.exp_mul]
    congr 2
    ring

/-- The column of `T` at the weight `θφ` as a moving weight on the column of `C`. -/
private theorem col_T_col (d : RespData l) (φ : Site l → ℝ) (θ : ℝ) (x : Site l) :
    (fun z => conjActiveCol_T d (fun x => θ * φ x) z x) =
      wPow (fun z => Real.exp (φ z - φ x)) θ *ᵥ fun z => d.C z x := by
  funext z
  rw [col_T_apply, wPow, mulVec_diagonal, ← Real.exp_mul]
  congr 3
  ring

/-! ### Interpolation from a larger rate -/

/-- (14.15) [wa:active] at one state with explicit constants: if the row test holds at the weight
`φ` with constant `M`, the masses are at least `c₁` and `J₀ ≤ εK`, then for `0 ≤ θ ≤ 1` the matrix
`T` at the weight `θφ` has columns at most `M^{θ/2}√(Kc_x)`, and its fourth norms interpolate
between (14.7) [wa:scalar] at rate zero and the crude bounds at the rate of `φ`. -/
theorem conjActiveCol_core (d : RespData l) (hd : RootState d) (φ : Site l → ℝ) (θ M c₁ ε : ℝ)
    (hθ : 0 ≤ θ ∧ θ ≤ 1) (hM : 0 ≤ M) (hc₁ : 0 < c₁) (hc : ∀ x, c₁ ≤ d.mass x) (hε : 0 ≤ ε)
    (hJ : d.J 0 ≤ ε * d.m)
    (hrow : ∀ x, ∑ z, Real.exp (2 * |φ z - φ x|) * d.P x z ≤ M) :
    let T := conjActiveCol_T d (fun x => θ * φ x)
    (∀ x, ∑ z, ‖T z x‖ ^ 2 ≤ M ^ θ * (d.m * d.mass x)) ∧
    (∀ v : Site l → ℂ, wNorm 4 d.mass (T *ᵥ v) ≤
      ((2 * ε ^ (1 / 3 : ℝ) * d.m) ^ (1 / 4 : ℝ)) ^ (1 - θ) *
        (c₁⁻¹ ^ (1 / 4 : ℝ) * (l * Real.sqrt M)) ^ θ * Real.sqrt (∑ x, ‖v x‖ ^ 2)) ∧
    ∀ x, wNorm 4 d.mass (fun z => T z x) ≤
      ((ε * d.m) ^ (1 / 4 : ℝ)) ^ (1 - θ) * (c₁⁻¹ ^ (1 / 4 : ℝ) * Real.sqrt M) ^ θ *
        Real.sqrt (d.m * d.mass x) := by
  intro T
  obtain ⟨hP0, hP1, -, -, hmass, -, -⟩ := field_markov d hd
  have hm := hd.2.1
  have hθ1 : 0 ≤ 1 - θ := by linarith [hθ.2]
  have hKc : ∀ x, 0 < d.m * d.mass x := fun x => mul_pos hm (hmass x)
  have hw : ∀ x z, 0 < Real.exp (φ z - φ x) := fun x z => Real.exp_pos _
  have hJ0 : ∀ x, ∑ b, d.mass b * d.D x b ^ 2 ≤ ε * d.m := fun x => by
    refine le_trans ?_ hJ
    unfold RespData.J
    have h := le_ciSup (Set.finite_range fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) *
      d.D a b ^ 2).bddAbove x
    simpa using h
  -- the columns at the full weight
  have hcol1 : ∀ x, ∑ z, ‖conjActiveCol_T d φ z x‖ ^ 2 ≤ M * (d.m * d.mass x) := fun x => by
    rw [conjActiveCol_colSq d hd, mul_comm M]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hrow x)) (hKc x).le
    refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (hP0 x z)
    exact Real.exp_le_exp.2 (by linarith [le_abs_self (φ z - φ x)])
  have hcol0 : ∀ x, ∑ z, ‖d.C z x‖ ^ 2 = d.m * d.mass x := fun x => by
    simp only [fun z => (col_C_sq d hd x z).2, ← Finset.mul_sum, hP1 x, mul_one]
  have hone : ∀ x, wPow (fun z => Real.exp (φ z - φ x)) 1 *ᵥ (fun z => d.C z x) =
      fun z => conjActiveCol_T d φ z x := fun x => by
    rw [← col_T_col]
    simp
  refine ⟨fun x => ?_, fun v => ?_, fun x => ?_⟩
  · have h := pcNorm_weight d.mass (fun z => Real.exp (φ z - φ x)) hmass (hw x) 2 θ (by norm_num)
      hθ (fun z => d.C z x)
    rw [← col_T_col, hone x] at h
    change wNorm 2 d.mass _ ≤ wNorm 2 d.mass _ ^ (1 - θ) * wNorm 2 d.mass _ ^ θ at h
    rw [col_wNorm_two, col_wNorm_two, col_wNorm_two, hcol0 x] at h
    have h2 : Real.sqrt (∑ z, ‖conjActiveCol_T d φ z x‖ ^ 2) ≤
        Real.sqrt M * Real.sqrt (d.m * d.mass x) := by
      rw [← Real.sqrt_mul hM]
      exact Real.sqrt_le_sqrt (hcol1 x)
    have hs := Real.sqrt_pos.2 (hKc x)
    have h3 : Real.sqrt (∑ z, ‖T z x‖ ^ 2) ≤ Real.sqrt M ^ θ * Real.sqrt (d.m * d.mass x) := by
      refine h.trans ?_
      calc Real.sqrt (d.m * d.mass x) ^ (1 - θ) *
            Real.sqrt (∑ z, ‖conjActiveCol_T d φ z x‖ ^ 2) ^ θ
          ≤ Real.sqrt (d.m * d.mass x) ^ (1 - θ) *
            (Real.sqrt M * Real.sqrt (d.m * d.mass x)) ^ θ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.rpow_le_rpow (Real.sqrt_nonneg _) h2 hθ.1
        _ = Real.sqrt M ^ θ *
            (Real.sqrt (d.m * d.mass x) ^ (1 - θ) * Real.sqrt (d.m * d.mass x) ^ θ) := by
            rw [Real.mul_rpow (Real.sqrt_nonneg _) hs.le]
            ring
        _ = _ := by rw [← Real.rpow_add hs, sub_add_cancel, Real.rpow_one]
    have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
      Real.sq_sqrt (hKc x).le] at h4
    refine h4.trans (le_of_eq ?_)
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _), mul_comm, Real.rpow_mul
      (Real.sqrt_nonneg _), Real.rpow_natCast, Real.sq_sqrt hM]
  · -- the operator bounds at the two ends
    have h0 : ∀ u : Site l → ℂ, pcNorm 4 d.mass (d.C *ᵥ u) ≤
        (2 * ε ^ (1 / 3 : ℝ) * d.m) ^ (1 / 4 : ℝ) * pcNorm 2 d.mass u := fun u => by
      obtain ⟨_, _, hs⟩ := wa_scalar
      have h1 := (hs l d hd).1 u
      have hJn : 0 ≤ d.J 0 / d.m := by
        refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_) hm.le
        have := (hmass b).le
        simp only [mul_zero, pow_zero, mul_one]
        positivity
      have h2 : (d.J 0 / d.m) ^ (1 / 3 : ℝ) ≤ ε ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hJn ((div_le_iff₀ hm).2 hJ) (by norm_num)
      have hB : 0 ≤ 2 * ε ^ (1 / 3 : ℝ) * d.m := by positivity
      have hu := col_wNorm_nonneg (p := 2) hmass u
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (mul_nonneg (by positivity) hu) ?_
      have e : ((2 * ε ^ (1 / 3 : ℝ) * d.m) ^ (1 / 4 : ℝ)) ^ 4 = 2 * ε ^ (1 / 3 : ℝ) * d.m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB]
        norm_num
      rw [mul_pow, e]
      refine h1.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu 4)
      nlinarith
    have h1 : ∀ u : Site l → ℂ, pcNorm 4 d.mass ((wPow (fun x => Real.exp (φ x)) 1 * d.C *
        wPow (fun x => Real.exp (φ x)) (-1)) *ᵥ u) ≤
        c₁⁻¹ ^ (1 / 4 : ℝ) * (l * Real.sqrt M) * pcNorm 2 d.mass u := fun u => by
      rw [← col_T_wPow]
      simp only [one_mul]
      change wNorm 4 d.mass _ ≤ _ * wNorm 2 d.mass _
      rw [col_wNorm_two, mul_assoc]
      refine (col_wNorm_crude hc₁ hc _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hcs : ∑ a, ‖(conjActiveCol_T d φ *ᵥ u) a‖ ^ 2 ≤
          (∑ a, ∑ b, ‖conjActiveCol_T d φ a b‖ ^ 2) * ∑ b, ‖u b‖ ^ 2 := col_hs _ _
      have hcard : (∑ a : Site l, ∑ b, ‖conjActiveCol_T d φ a b‖ ^ 2) ≤ (l : ℝ) ^ 2 * M := by
        rw [Finset.sum_comm]
        calc ∑ b, ∑ a, ‖conjActiveCol_T d φ a b‖ ^ 2 ≤ ∑ _b : Site l, M :=
              Finset.sum_le_sum fun b _ => (hcol1 b).trans
                (mul_le_of_le_one_right hM (col_mass_le d hd b))
          _ = (l : ℝ) ^ 2 * M := by
              simp [Finset.sum_const, Fintype.card_prod, ZMod.card, sq]
      have hu2 : 0 ≤ ∑ b, ‖u b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc Real.sqrt (∑ a, ‖(conjActiveCol_T d φ *ᵥ u) a‖ ^ 2)
          ≤ Real.sqrt ((l : ℝ) ^ 2 * M * ∑ b, ‖u b‖ ^ 2) :=
            Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_right hcard hu2))
        _ = l * Real.sqrt M * Real.sqrt (∑ b, ‖u b‖ ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq (Nat.cast_nonneg l)]
    have h := pcOp_conj d.mass (fun x => Real.exp (φ x)) hmass (fun x => Real.exp_pos _) d.C 2 4 θ
      _ _ (by norm_num) (by norm_num) hθ (by positivity) (by positivity) h0 h1 v
    rw [← col_T_wPow] at h
    change wNorm 4 d.mass _ ≤ _ * wNorm 2 d.mass _ at h
    rwa [col_wNorm_two] at h
  · have h := pcNorm_weight d.mass (fun z => Real.exp (φ z - φ x)) hmass (hw x) 4 θ (by norm_num)
      hθ (fun z => d.C z x)
    rw [← col_T_col, hone x] at h
    change wNorm 4 d.mass _ ≤ wNorm 4 d.mass _ ^ (1 - θ) * wNorm 4 d.mass _ ^ θ at h
    have hs := Real.sqrt_pos.2 (hKc x)
    have hεm : 0 ≤ ε * d.m := by positivity
    have h0 : wNorm 4 d.mass (fun z => d.C z x) ≤
        (ε * d.m) ^ (1 / 4 : ℝ) * Real.sqrt (d.m * d.mass x) := by
      refine col_wNorm_four_le hmass (by positivity) ?_
      have e : ((ε * d.m) ^ (1 / 4 : ℝ)) ^ 4 = ε * d.m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hεm]
        norm_num
      have e2 : Real.sqrt (d.m * d.mass x) ^ 4 = (d.m * d.mass x) ^ 2 := by
        rw [show Real.sqrt (d.m * d.mass x) ^ 4 = (Real.sqrt (d.m * d.mass x) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (hKc x).le]
      rw [mul_pow, e, e2]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hJ0 x) (sq_nonneg _))
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [show ‖d.C z x‖ ^ 4 = (‖d.C z x‖ ^ 2) ^ 2 by ring, (col_C_sq d hd x z).2, RespData.P]
      have := (hmass z).ne'
      field_simp
    have h1 : wNorm 4 d.mass (fun z => conjActiveCol_T d φ z x) ≤
        c₁⁻¹ ^ (1 / 4 : ℝ) * Real.sqrt M * Real.sqrt (d.m * d.mass x) := by
      refine (col_wNorm_crude hc₁ hc _).trans ?_
      rw [mul_assoc, ← Real.sqrt_mul hM]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hcol1 x)) (by positivity)
    refine h.trans ?_
    calc _ ≤ ((ε * d.m) ^ (1 / 4 : ℝ) * Real.sqrt (d.m * d.mass x)) ^ (1 - θ) *
          (c₁⁻¹ ^ (1 / 4 : ℝ) * Real.sqrt M * Real.sqrt (d.m * d.mass x)) ^ θ := by
          refine mul_le_mul (Real.rpow_le_rpow (col_wNorm_nonneg hmass _) h0 hθ1)
            (Real.rpow_le_rpow (col_wNorm_nonneg hmass _) h1 hθ.1)
            (Real.rpow_nonneg (col_wNorm_nonneg hmass _) _) (by positivity)
      _ = ((ε * d.m) ^ (1 / 4 : ℝ)) ^ (1 - θ) * (c₁⁻¹ ^ (1 / 4 : ℝ) * Real.sqrt M) ^ θ *
          (Real.sqrt (d.m * d.mass x) ^ (1 - θ) * Real.sqrt (d.m * d.mass x) ^ θ) := by
          rw [Real.mul_rpow (by positivity) hs.le, Real.mul_rpow (by positivity) hs.le]
          ring
      _ = _ := by rw [← Real.rpow_add hs, sub_add_cancel, Real.rpow_one]

/-! ### The active rate -/

/-- The fraction `θ₀ = 10⁻¹⁵/(A_b(B₀ + 18))` of the larger rate at which (14.15) [wa:active] is
interpolated. -/
def conjActiveCol_th (Ab B₀ : ℝ) : ℝ := 1e-15 / (Ab * (B₀ + 18))

/-- The active rate `a_ac = min(1/2, θ₀τδ^b/(e(1 + τ)))` of §14.6. -/
def conjActiveCol_aac (Ab B₀ τ b δ : ℝ) : ℝ :=
  min (1 / 2) (conjActiveCol_th Ab B₀ / (1 + τ) * (τ * δ ^ b) / Real.exp 1)

/-- `0 < θ₀ ≤ 10⁻¹⁵` and `θ₀A_b(B₀ + 18) = 10⁻¹⁵`. -/
private theorem col_th {Ab B₀ : ℝ} (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) :
    0 < conjActiveCol_th Ab B₀ ∧ conjActiveCol_th Ab B₀ ≤ 1e-15 ∧
      conjActiveCol_th Ab B₀ * (Ab * (B₀ + 18)) = 1e-15 := by
  have h : 1 ≤ Ab * (B₀ + 18) := by nlinarith
  have h0 : 0 < Ab * (B₀ + 18) := by linarith
  refine ⟨by unfold conjActiveCol_th; positivity, ?_, div_mul_cancel₀ _ h0.ne'⟩
  exact div_le_self (by norm_num) h

/-- `0 < a_ac ≤ 1/2`. -/
theorem conjActiveCol_aac_pos {Ab B₀ τ b δ : ℝ} (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hτ : 0 < τ)
    (hδ : 0 < δ) : 0 < conjActiveCol_aac Ab B₀ τ b δ ∧ conjActiveCol_aac Ab B₀ τ b δ ≤ 1 / 2 := by
  obtain ⟨h, -, -⟩ := col_th hAb hB₀
  refine ⟨lt_min (by norm_num) ?_, min_le_left _ _⟩
  have := Real.rpow_pos_of_pos hδ b
  positivity

/-- The scalar bound behind (14.15) [wa:active]: the interpolated operator constant is at most
`K^{1/4}𝔟^{−d/1000}/2` for large `𝔪`. -/
private theorem col_scalar (Ab B₀ τ : ℝ) (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hτ : 0 < τ) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 K L : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 1 ≤ K → 1 ≤ L →
      L ≤ 𝔪 ^ (B₀ + 1) →
      1 ≤ 𝔟 ∧ 2 ≤ 𝔟 ^ (49 * dExp / 50000) ∧
      ((2 * (𝔟 ^ (-(dExp / 12))) ^ (1 / 3 : ℝ) * K) ^ (1 / 4 : ℝ)) ^
          (1 - conjActiveCol_th Ab B₀ / (1 + τ)) *
        ((𝔪 ^ (-(64 : ℝ)))⁻¹ ^ (1 / 4 : ℝ) * (L * Real.sqrt (Real.exp (2 * τ) + 1))) ^
          (conjActiveCol_th Ab B₀ / (1 + τ)) ≤
        1 / 2 * (K ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 1000))) := by
  obtain ⟨ht0, ht1, ht2⟩ := col_th hAb hB₀
  have hE : 0 < Real.exp (2 * τ) := Real.exp_pos _
  refine ⟨max (Real.exp (2 * τ) + 1) (Real.exp (Ab * 1e16)),
    le_trans (by linarith) (le_max_left _ _), ?_⟩
  intro 𝔪 𝔟 K L h𝔪 h𝔟 h𝔪𝔟 hK hL hL2
  have hM : Real.exp (2 * τ) + 1 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have hm2 : Real.exp (Ab * 1e16) ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have hm0 : 0 < 𝔪 := (Real.exp_pos _).trans_le hm2
  set θ := conjActiveCol_th Ab B₀ / (1 + τ) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθt : θ ≤ conjActiveCol_th Ab B₀ := div_le_self ht0.le (by linarith)
  obtain ⟨β, rfl⟩ : ∃ β, Real.exp β = 𝔟 := ⟨_, Real.exp_log h𝔟⟩
  obtain ⟨μ, rfl⟩ : ∃ μ, Real.exp μ = 𝔪 := ⟨_, Real.exp_log hm0⟩
  obtain ⟨κ, rfl⟩ : ∃ κ, Real.exp κ = K := ⟨_, Real.exp_log (by linarith)⟩
  have hκ : 0 ≤ κ := by rwa [Real.one_le_exp_iff] at hK
  rw [← Real.exp_mul] at h𝔪𝔟 hL2
  rw [Real.exp_le_exp] at h𝔪𝔟
  rw [Real.exp_le_exp] at hm2
  have hβ : 1e16 ≤ β := by
    have : Ab * 1e16 ≤ Ab * β := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsq : Real.sqrt (Real.exp (2 * τ) + 1) ≤ Real.exp μ := by
    refine (Real.sqrt_le_sqrt hM).trans ?_
    rw [Real.sqrt_le_left (Real.exp_pos _).le]
    nlinarith [Real.exp_pos μ]
  have h12 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, ← h2]; norm_num
  refine ⟨Real.one_le_exp (by linarith), ?_, ?_⟩
  · rw [← Real.exp_mul]
    calc (2 : ℝ) = Real.exp (Real.log 2) := h2
      _ ≤ _ := Real.exp_le_exp.2 (by rw [dExp]; linarith)
  · have e1 : (Real.exp μ ^ (-(64 : ℝ)))⁻¹ ^ (1 / 4 : ℝ) = Real.exp (16 * μ) := by
      rw [← Real.exp_mul, ← Real.exp_neg, ← Real.exp_mul]
      congr 1; ring
    have e2 : ((2 * (Real.exp β ^ (-(dExp / 12))) ^ (1 / 3 : ℝ) * Real.exp κ) ^ (1 / 4 : ℝ)) ^
        (1 - θ) = Real.exp ((Real.log 2 - dExp / 36 * β + κ) / 4 * (1 - θ)) := by
      conv_lhs => rw [h2]
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_mul,
        ← Real.exp_mul]
      congr 1; ring
    have h3 : (Real.exp (16 * μ) * (L * Real.sqrt (Real.exp (2 * τ) + 1))) ^ θ ≤
        Real.exp ((B₀ + 18) * μ * θ) := by
      rw [Real.exp_mul ((B₀ + 18) * μ) θ]
      refine Real.rpow_le_rpow (by positivity) ?_ hθ0.le
      calc Real.exp (16 * μ) * (L * Real.sqrt (Real.exp (2 * τ) + 1))
          ≤ Real.exp (16 * μ) * (Real.exp (μ * (B₀ + 1)) * Real.exp μ) := by gcongr
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e1, e2, ← Real.exp_mul, ← Real.exp_mul, h12, ← Real.exp_add, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have h4 : (B₀ + 18) * μ * θ ≤ 1e-15 * β := by
      calc (B₀ + 18) * μ * θ ≤ (B₀ + 18) * (β * Ab) * conjActiveCol_th Ab B₀ := by gcongr
        _ = conjActiveCol_th Ab B₀ * (Ab * (B₀ + 18)) * β := by ring
        _ = _ := by rw [ht2]
    have h5 : θ ≤ 1e-15 := hθt.trans ht1
    have h6 : θ * β ≤ 1e-15 * β := mul_le_mul_of_nonneg_right h5 (by linarith)
    have h7 : 0 ≤ κ * θ := by positivity
    have h8 : 0 ≤ Real.log 2 * θ := by positivity
    rw [dExp]
    nlinarith

/-- The facts about one state that the active conjugation bounds use: a positive solution with
`K ≥ 1`, `J₀ ≤ K𝔟^{−d/12}`, minimum mass at least `𝔪^{−64}` and side at most `𝔪^{B₀+1}`. -/
def ConjActiveCol_State (d : RespData l) (𝔪 𝔟 B₀ : ℝ) : Prop :=
  RootState d ∧ 1 ≤ d.m ∧ d.J 0 ≤ d.m * 𝔟 ^ (-(dExp / 12)) ∧
    (∀ x, 𝔪 ^ (-(64 : ℝ)) ≤ d.mass x) ∧ (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)

/-- The bounds (14.15) [wa:active] for one matrix and the masses `c`: squared columns at most
`aKc_x`, `‖T‖_{2→4,c} ≤ t` and `‖Te_x‖_{4,c} ≤ t√(Kc_x)`. -/
def ConjActiveCol_Bound (c : Site l → ℝ) (K a t : ℝ) (T : Matrix (Site l) (Site l) ℂ) : Prop :=
  (∀ x, ∑ z, ‖T z x‖ ^ 2 ≤ a * (K * c x)) ∧
    (∀ v : Site l → ℂ, wNorm 4 c (T *ᵥ v) ≤ t * Real.sqrt (∑ x, ‖v x‖ ^ 2)) ∧
    ∀ x, wNorm 4 c (fun z => T z x) ≤ t * Real.sqrt (K * c x)

/-- (14.15) [wa:active] at one state for every weight `φ` with
`|φ_x − φ_z| ≤ e a_ac(ζr_xz)^b`: under the second row test (14.11) [wa:high], the squared columns
of `T = e^φCe^{−φ}` are at most `2Kc_x` and both fourth norms at most `K^{1/4}𝔟^{−d/1000}/2`. The
factor `e` admits a weight frozen up to two time units earlier. -/
theorem conjActiveCol_state (Ab B₀ τ b δ : ℝ) (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hτ : 0 < τ)
    (hb : 0 < b) (hδ : 0 < δ) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (d : RespData l) (ζ R : ℝ), ConjActiveCol_State d 𝔪 𝔟 B₀ → 0 < ζ →
    0 < R → (∀ x, ∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z ≤ 1) →
    ∀ φ : Site l → ℝ, (∀ x z, |φ x - φ z| ≤
      Real.exp 1 * conjActiveCol_aac Ab B₀ τ b δ * (ζ * rDist d R x z) ^ b) →
    ConjActiveCol_Bound d.mass d.m 2 (1 / 2 * (d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 1000))))
      (conjActiveCol_T d φ) := by
  obtain ⟨𝔪₀, h𝔪₀, hsc⟩ := col_scalar Ab B₀ τ hAb hB₀ hτ
  refine ⟨𝔪₀, h𝔪₀, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔪𝔟 l _ d ζ R ⟨hd, hK, hJ, hc, hl⟩ hζ hR hrow φ hφ
  obtain ⟨hP0, hP1, -, -, hmass, -, -⟩ := field_markov d hd
  obtain ⟨ht0, ht1, -⟩ := col_th hAb hB₀
  have hm0 : 0 < 𝔪 := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  obtain ⟨h𝔟1, -, hS⟩ := hsc 𝔪 𝔟 d.m l h𝔪 h𝔟 h𝔪𝔟 hK hl1 hl
  set θ := conjActiveCol_th Ab B₀ / (1 + τ) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθt : θ ≤ conjActiveCol_th Ab B₀ := div_le_self ht0.le (by linarith)
  have hθ1 : θ ≤ 1 := hθt.trans (ht1.trans (by norm_num))
  set M := Real.exp (2 * τ) + 1 with hM
  have hM1 : 1 ≤ M := by linarith [Real.exp_pos (2 * τ)]
  have hr : ∀ x z, 0 ≤ rDist d R x z := fun x z => by
    unfold rDist RespData.rho; positivity
  have hφ1 : (fun x => θ * (θ⁻¹ * φ x)) = φ := funext fun x => by
    rw [← mul_assoc, mul_inv_cancel₀ hθ0.ne', one_mul]
  -- the row test at the larger rate
  have hexp : ∀ x z, Real.exp (2 * |θ⁻¹ * φ z - θ⁻¹ * φ x|) ≤
      Real.exp (2 * τ) + rowWt δ ζ b τ (rDist d R x z) ^ 2 := fun x z => by
    set u := δ * ζ * rDist d R x z with hu
    have hu0 : 0 ≤ u := by have := hr x z; positivity
    have h1 : |θ⁻¹ * φ z - θ⁻¹ * φ x| ≤ τ * u ^ b := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hθ0), abs_sub_comm, inv_mul_le_iff₀ hθ0]
      refine (hφ x z).trans ?_
      have h2 : Real.exp 1 * conjActiveCol_aac Ab B₀ τ b δ ≤ θ * (τ * δ ^ b) := by
        rw [← le_div_iff₀' (Real.exp_pos 1)]
        exact min_le_right _ _
      have h3 : u ^ b = δ ^ b * (ζ * rDist d R x z) ^ b := by
        rw [hu, mul_assoc, Real.mul_rpow hδ.le (mul_nonneg hζ.le (hr x z))]
      rw [h3]
      calc _ ≤ θ * (τ * δ ^ b) * (ζ * rDist d R x z) ^ b :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (mul_nonneg hζ.le (hr x z)) _)
        _ = _ := by ring
    have hw : rowWt δ ζ b τ (rDist d R x z) ^ 2 = u ^ 800 * Real.exp (2 * (τ * u ^ b)) := by
      rw [rowWt, rowH, ← hu, mul_pow, ← pow_mul, ← Real.exp_mul, ← Real.exp_natCast_mul]
      congr 2
      push_cast
      ring
    rcases le_total u 1 with h | h
    · have h4 : u ^ b ≤ 1 := Real.rpow_le_one hu0 h hb.le
      have : Real.exp (2 * |θ⁻¹ * φ z - θ⁻¹ * φ x|) ≤ Real.exp (2 * τ) :=
        Real.exp_le_exp.2 (by nlinarith)
      have := sq_nonneg (rowWt δ ζ b τ (rDist d R x z))
      linarith
    · have h4 : (1 : ℝ) ≤ u ^ 800 := one_le_pow₀ h
      have h5 := Real.exp_pos (2 * (τ * u ^ b))
      have h6 : Real.exp (2 * |θ⁻¹ * φ z - θ⁻¹ * φ x|) ≤ Real.exp (2 * (τ * u ^ b)) :=
        Real.exp_le_exp.2 (by linarith)
      rw [hw]
      have := Real.exp_pos (2 * τ)
      nlinarith
  have hrowM : ∀ x, ∑ z, Real.exp (2 * |θ⁻¹ * φ z - θ⁻¹ * φ x|) * d.P x z ≤ M := fun x => by
    calc _ ≤ ∑ z, (Real.exp (2 * τ) * d.P x z +
            rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z) :=
          Finset.sum_le_sum fun z _ => by
            rw [← add_mul]
            exact mul_le_mul_of_nonneg_right (hexp x z) (hP0 x z)
      _ ≤ M := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hP1 x]
          linarith [hrow x]
  set ε := 𝔟 ^ (-(dExp / 12)) with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos h𝔟 _
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔟1 (by rw [dExp]; norm_num)
  have hc₁ : 0 < 𝔪 ^ (-(64 : ℝ)) := Real.rpow_pos_of_pos hm0 _
  have h := conjActiveCol_core d hd (fun x => θ⁻¹ * φ x) θ M (𝔪 ^ (-(64 : ℝ))) ε ⟨hθ0.le, hθ1⟩
    (by linarith) hc₁ hc hε0.le (by rw [mul_comm]; exact hJ) hrowM
  simp only [hφ1] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x => (h1 x).trans ?_, fun v => (h2 v).trans ?_, fun x => (h3 x).trans ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith) (hmass x).le)
    have hM2 : M ≤ Real.exp (2 * τ + 2) := by
      rw [Real.exp_add]
      have := Real.add_one_le_exp (2 : ℝ)
      have := Real.one_le_exp (show 0 ≤ 2 * τ by linarith)
      nlinarith
    have h4 : (2 * τ + 2) * θ ≤ 1 / 2 := by
      have : (2 * τ + 2) * θ = 2 * conjActiveCol_th Ab B₀ := by
        rw [hθ]; field_simp; ring
      rw [this]; linarith [ht1.trans (show (1e-15 : ℝ) ≤ 1 / 4 by norm_num)]
    calc M ^ θ ≤ Real.exp (2 * τ + 2) ^ θ := Real.rpow_le_rpow (by linarith) hM2 hθ0.le
      _ = Real.exp ((2 * τ + 2) * θ) := (Real.exp_mul _ _).symm
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 h4
      _ ≤ 2 := by
          have h5 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_natCast_mul]; norm_num
          have := Real.exp_one_lt_d9
          have := Real.exp_pos (1 / 2 : ℝ)
          nlinarith
  · exact mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg _)
  · refine mul_le_mul_of_nonneg_right (le_trans ?_ hS) (Real.sqrt_nonneg _)
    have hs0 := Real.sqrt_nonneg M
    have hε3 : ε ≤ 2 * ε ^ (1 / 3 : ℝ) := by
      have h4 : ε ^ (1 : ℝ) ≤ ε ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
      rw [Real.rpow_one] at h4
      linarith
    have hK0 : 0 ≤ d.m := by linarith
    gcongr
    exact le_mul_of_one_le_left hs0 hl1

/-! ### The weights of §14.6 -/

/-- The exponent `σa'ζ^b(F/(ℓR))^b` of the weight `W` of §14.6. -/
def conjActiveCol_phi (d : RespData l) (a ζ b R σ : ℝ) (F : Site l → ℝ) (x : Site l) : ℝ :=
  σ * (a * ζ ^ b) * (F x * Real.sqrt d.h / R) ^ b

/-- The conjugation of §14.6, with the weight of a state `d₀` and the matrix `C` of a state `d`. -/
theorem conjActiveCol_conjW (d₀ d : RespData l) (a ζ b R σ : ℝ) (F : Site l → ℝ) :
    conjW d₀ a ζ b R σ F * d.C * conjW d₀ a ζ b R (-σ) F =
      conjActiveCol_T d (conjActiveCol_phi d₀ a ζ b R σ F) := by
  unfold conjW expWeight conjActiveCol_T conjActiveCol_phi
  congr 2
  funext x
  congr 2
  ring

/-- The exponent is linear in the rate: rate `a'` is the fraction `a'/a` of rate `a`. -/
theorem conjActiveCol_phi_rate (d : RespData l) {a : ℝ} (ha : 0 < a) (a' ζ b R σ : ℝ)
    (F : Site l → ℝ) :
    conjActiveCol_phi d a' ζ b R σ F = fun x => a' / a * conjActiveCol_phi d a ζ b R σ F x := by
  funext x
  unfold conjActiveCol_phi
  field_simp

/-- `|u^b − v^b| ≤ |u − v|^b` for `u, v ≥ 0` and `0 ≤ b ≤ 1`. -/
private theorem col_rpow_sub {u v b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    |u ^ b - v ^ b| ≤ |u - v| ^ b := by
  have key : ∀ {u v : ℝ}, 0 ≤ v → v ≤ u → u ^ b - v ^ b ≤ |u - v| ^ b := fun {u v} hv h => by
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    have := Real.rpow_add_le_add_rpow hv (sub_nonneg.2 h) hb hb1
    rw [add_sub_cancel] at this
    linarith
  rcases le_total v u with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hv h hb))]
    exact key hv h
  · rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hu h hb))]
    exact key hu h

/-- The Lipschitz bound on a weight frozen at the state `d₀` in the distances of the state `d`: if
`ζ₀/(ℓ₀R₀) ≤ eζ/(ℓR)` and `0 ≤ a' ≤ a`, then `|φ_x − φ_z| ≤ ea(ζr_xz)^b` in both signs. -/
theorem conjActiveCol_phi_lip (d₀ d : RespData l) {a a' ζ₀ ζ b R₀ R σ : ℝ} {F : Site l → ℝ}
    (hF : LipOne F) (ha' : 0 ≤ a') (haa : a' ≤ a) (hζ₀ : 0 < ζ₀) (hζ : 0 < ζ) (hR₀ : 0 < R₀)
    (hR : 0 < R) (hb : 0 < b) (hb1 : b ≤ 1) (hσ : σ = 1 ∨ σ = -1)
    (hcmp : ζ₀ * Real.sqrt d₀.h / R₀ ≤ Real.exp 1 * (ζ * Real.sqrt d.h / R)) (x z : Site l) :
    |conjActiveCol_phi d₀ a' ζ₀ b R₀ σ F x - conjActiveCol_phi d₀ a' ζ₀ b R₀ σ F z| ≤
      Real.exp 1 * a * (ζ * rDist d R x z) ^ b := by
  have hs0 := Real.sqrt_nonneg d₀.h
  have hs := Real.sqrt_nonneg d.h
  set D : ℝ := (torusDist x z : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have habs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have hFx := hF.1 x
  have hFz := hF.1 z
  have e : conjActiveCol_phi d₀ a' ζ₀ b R₀ σ F x - conjActiveCol_phi d₀ a' ζ₀ b R₀ σ F z =
      σ * (a' * ζ₀ ^ b) * ((F x * Real.sqrt d₀.h / R₀) ^ b - (F z * Real.sqrt d₀.h / R₀) ^ b) := by
    unfold conjActiveCol_phi; ring
  have hζb : 0 ≤ ζ₀ ^ b := Real.rpow_nonneg hζ₀.le _
  rw [e, abs_mul, abs_mul, habs, one_mul, abs_of_nonneg (mul_nonneg ha' hζb)]
  have h1 := col_rpow_sub (b := b) (show 0 ≤ F x * Real.sqrt d₀.h / R₀ by positivity)
    (show 0 ≤ F z * Real.sqrt d₀.h / R₀ by positivity) hb.le hb1
  have h2 : |F x * Real.sqrt d₀.h / R₀ - F z * Real.sqrt d₀.h / R₀| ≤
      D * (Real.sqrt d₀.h / R₀) := by
    rw [show F x * Real.sqrt d₀.h / R₀ - F z * Real.sqrt d₀.h / R₀ =
      (F x - F z) * (Real.sqrt d₀.h / R₀) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ Real.sqrt d₀.h / R₀ by positivity)]
    exact mul_le_mul_of_nonneg_right (hF.2 x z) (by positivity)
  have h3 : ζ₀ ^ b * (D * (Real.sqrt d₀.h / R₀)) ^ b ≤
      Real.exp 1 * (ζ * rDist d R x z) ^ b := by
    rw [← Real.mul_rpow hζ₀.le (by positivity)]
    calc (ζ₀ * (D * (Real.sqrt d₀.h / R₀))) ^ b
        ≤ (Real.exp 1 * (ζ * rDist d R x z)) ^ b := by
          refine Real.rpow_le_rpow (by positivity) ?_ hb.le
          have h4 := mul_le_mul_of_nonneg_left hcmp hD0
          unfold rDist RespData.rho
          rw [← hD]
          calc _ = D * (ζ₀ * Real.sqrt d₀.h / R₀) := by ring
            _ ≤ _ := h4
            _ = _ := by ring
      _ = Real.exp 1 ^ b * (ζ * rDist d R x z) ^ b := by
          refine Real.mul_rpow (Real.exp_pos 1).le ?_
          unfold rDist RespData.rho; positivity
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ?_ _)
          · calc Real.exp 1 ^ b ≤ Real.exp 1 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (by norm_num)) hb1
              _ = _ := Real.rpow_one _
          · unfold rDist RespData.rho; positivity
  have hrb : 0 ≤ (ζ * rDist d R x z) ^ b := by
    refine Real.rpow_nonneg ?_ _
    unfold rDist RespData.rho; positivity
  calc a' * ζ₀ ^ b * |(F x * Real.sqrt d₀.h / R₀) ^ b - (F z * Real.sqrt d₀.h / R₀) ^ b|
      ≤ a' * ζ₀ ^ b * (D * (Real.sqrt d₀.h / R₀)) ^ b := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (mul_nonneg ha' hζb)
        exact Real.rpow_le_rpow (abs_nonneg _) h2 hb.le
    _ = a' * (ζ₀ ^ b * (D * (Real.sqrt d₀.h / R₀)) ^ b) := by ring
    _ ≤ a * (Real.exp 1 * (ζ * rDist d R x z) ^ b) :=
        mul_le_mul haa h3 (by positivity) (ha'.trans haa)
    _ = _ := by ring

/-- The ramp of §14.5 and the length factor of (14.1) [wa:caps] between two times `i ≤ s` of one
stage: `ζ` increases at logarithmic rate at most `1/16`, `R` decreases at rate at most `1/4`. -/
theorem conjActiveCol_ramp {ζm 𝔟 s₀ s₁ i s : ℝ} (hζm : 0 < ζm) (h𝔟 : 0 < 𝔟) (his : i ≤ s) :
    0 < zetaRamp ζm s₁ i ∧ zetaRamp ζm s₁ i ≤ zetaRamp ζm s₁ s ∧
      zetaRamp ζm s₁ s ≤ Real.exp ((s - i) / 16) * zetaRamp ζm s₁ i ∧
      1 ≤ capLen 𝔟 s₀ s ∧ capLen 𝔟 s₀ s ≤ capLen 𝔟 s₀ i ∧
      capLen 𝔟 s₀ i ≤ Real.exp ((s - i) / 4) * capLen 𝔟 s₀ s := by
  have h1 : 1 ≤ Real.exp ((s - i) / 16) := Real.one_le_exp (by linarith)
  have h2 : 1 ≤ Real.exp ((s - i) / 4) := Real.one_le_exp (by linarith)
  have hb := Real.rpow_nonneg h𝔟.le dExp
  unfold zetaRamp capLen
  refine ⟨lt_min one_pos (by positivity), ?_, ?_, le_max_left _ _, ?_, ?_⟩
  · refine min_le_min le_rfl (mul_le_mul_of_nonneg_left ?_ hζm.le)
    exact Real.exp_le_exp.2 (by linarith)
  · rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
    refine min_le_min (by linarith) (le_of_eq ?_)
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  · refine max_le_max le_rfl (mul_le_mul_of_nonneg_left ?_ hb)
    exact Real.exp_le_exp.2 (by linarith)
  · rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
    refine max_le_max (by linarith) (le_of_eq ?_)
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring

/-- The square root of `h` between two times of one stage, `h_s = h_ie^{−(s−i)}`. -/
private theorem col_sqrt_h {hi hs i s : ℝ} (h : hs = hi * Real.exp (-(s - i))) :
    Real.sqrt hs = Real.sqrt hi * Real.exp (-((s - i) / 2)) := by
  rw [h, Real.sqrt_mul' _ (Real.exp_pos _).le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
  congr 2; ring

/-- The weight frozen at time `i` against the rate at time `s ∈ [i, i + 2]` of the same stage:
`ζ_i/(ℓ_iR_i) ≤ eζ_s/(ℓ_sR_s)`, the comparison of `conjActiveCol_phi_lip` (§14.6). -/
theorem conjActiveCol_frozen (di ds : RespData l) {ζm 𝔟 s₀ s₁ i s : ℝ} (hζm : 0 < ζm)
    (h𝔟 : 0 < 𝔟) (his : i ≤ s) (hsi : s ≤ i + 2) (hh : ds.h = di.h * Real.exp (-(s - i))) :
    zetaRamp ζm s₁ i * Real.sqrt di.h / capLen 𝔟 s₀ i ≤
      Real.exp 1 * (zetaRamp ζm s₁ s * Real.sqrt ds.h / capLen 𝔟 s₀ s) := by
  obtain ⟨h1, h2, -, h4, h5, -⟩ := conjActiveCol_ramp (s₀ := s₀) (s₁ := s₁) hζm h𝔟 his
  have hq := Real.sqrt_nonneg di.h
  have h6 : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-((s - i) / 2)) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  rw [col_sqrt_h hh]
  calc zetaRamp ζm s₁ i * Real.sqrt di.h / capLen 𝔟 s₀ i
      ≤ zetaRamp ζm s₁ s * Real.sqrt di.h / capLen 𝔟 s₀ s := by
        gcongr
        exact mul_nonneg (h1.le.trans h2) hq
    _ ≤ zetaRamp ζm s₁ s * Real.sqrt di.h / capLen 𝔟 s₀ s *
          (Real.exp 1 * Real.exp (-((s - i) / 2))) :=
        le_mul_of_one_le_right (div_nonneg (mul_nonneg (h1.le.trans h2) hq) (by linarith)) h6
    _ = _ := by ring

/-- The moving weight of §14.6: at time `s ≥ i` of the same stage the exponent is a fraction
`ϑ ≤ e^{−3b(s−i)/16}` of the exponent frozen at `i`. -/
theorem conjActiveCol_moving (di ds : RespData l) {ζm 𝔟 s₀ s₁ i s a b σ : ℝ} {F : Site l → ℝ}
    (hF : LipOne F) (hhi : 0 < di.h) (hζm : 0 < ζm) (h𝔟 : 0 < 𝔟) (hb : 0 < b) (his : i ≤ s)
    (hh : ds.h = di.h * Real.exp (-(s - i))) :
    ∃ ϑ : ℝ, 0 ≤ ϑ ∧ ϑ ≤ Real.exp (-(3 * b * (s - i) / 16)) ∧
      conjActiveCol_phi ds a (zetaRamp ζm s₁ s) b (capLen 𝔟 s₀ s) σ F =
        fun x => ϑ * conjActiveCol_phi di a (zetaRamp ζm s₁ i) b (capLen 𝔟 s₀ i) σ F x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := conjActiveCol_ramp (s₀ := s₀) (s₁ := s₁) hζm h𝔟 his
  set ζi := zetaRamp ζm s₁ i
  set ζs := zetaRamp ζm s₁ s
  set Ri := capLen 𝔟 s₀ i
  set Rs := capLen 𝔟 s₀ s
  have hζs : 0 < ζs := h1.trans_le h2
  have hRs : 0 < Rs := by linarith
  have hRi : 0 < Ri := by linarith
  have hq := Real.sqrt_pos.2 hhi
  set u : ℝ := ζs / ζi * (Ri / Rs) * Real.exp (-((s - i) / 2)) with hu
  have hu0 : 0 < u := by positivity
  refine ⟨u ^ b, Real.rpow_nonneg hu0.le _, ?_, ?_⟩
  · have h7 : u ≤ Real.exp (-(3 * (s - i) / 16)) := by
      have h8 : ζs / ζi ≤ Real.exp ((s - i) / 16) := (div_le_iff₀ h1).2 h3
      have h9 : Ri / Rs ≤ Real.exp ((s - i) / 4) := (div_le_iff₀ hRs).2 h6
      calc u ≤ Real.exp ((s - i) / 16) * Real.exp ((s - i) / 4) * Real.exp (-((s - i) / 2)) := by
            rw [hu]; gcongr
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc u ^ b ≤ Real.exp (-(3 * (s - i) / 16)) ^ b := Real.rpow_le_rpow hu0.le h7 hb.le
      _ = _ := by rw [← Real.exp_mul]; congr 1; ring
  · funext x
    have hFx := hF.1 x
    unfold conjActiveCol_phi
    have e1 : ∀ {ζ R q : ℝ}, 0 < ζ → 0 < R → 0 ≤ q →
        ζ ^ b * (F x * q / R) ^ b = (ζ * (F x * q / R)) ^ b := fun hζ hR hq =>
      (Real.mul_rpow hζ.le (by positivity)).symm
    calc σ * (a * ζs ^ b) * (F x * Real.sqrt ds.h / Rs) ^ b
        = σ * a * (ζs ^ b * (F x * Real.sqrt ds.h / Rs) ^ b) := by ring
      _ = σ * a * (u * (ζi * (F x * Real.sqrt di.h / Ri))) ^ b := by
          rw [e1 hζs hRs (Real.sqrt_nonneg _), col_sqrt_h hh]
          congr 2
          rw [hu]
          field_simp
      _ = u ^ b * (σ * (a * ζi ^ b) * (F x * Real.sqrt di.h / Ri) ^ b) := by
          rw [Real.mul_rpow hu0.le (by positivity), ← e1 h1 hRi hq.le]
          ring

/-! ### The line (14.15) from the two bounds -/

/-- The unit line `ActiveConjLine` from the bounds (14.15) [wa:active] at every rate `a' ≤ a` and
the Hilbert cap `L₁` at the rate `a` only: the cap at the smaller rates is the three-lines bound,
since imaginary powers are isometries. -/
theorem conjActiveCol_line (d : RespData l) (hd : RootState d) (Fam : Set (Site l → ℝ))
    {𝔟 a ζ b R Ccol L₁ : ℝ} (h𝔟 : 0 < 𝔟) (h𝔟2 : 2 ≤ 𝔟 ^ (49 * dExp / 50000)) (ha : 0 < a)
    (hC : 2 ≤ Ccol) (hL : 1 ≤ L₁)
    (hB : ∀ a' : ℝ, 0 ≤ a' → a' ≤ a → ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ConjActiveCol_Bound d.mass d.m 4 (d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 1000)))
        (conjActiveCol_T d (conjActiveCol_phi d a' ζ b R σ F)))
    (hop : ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      OpNormLe (conjActiveCol_T d (conjActiveCol_phi d a ζ b R σ F)) L₁) :
    ActiveConjLine d Fam 𝔟 a ζ b R Ccol L₁ := by
  intro a' ha' haa F hF σ hσ
  rw [conjActiveCol_conjW]
  obtain ⟨h1, h2, h3⟩ := hB a' ha' haa F hF σ hσ
  have hm := hd.2.1
  have hmass := (field_markov d hd).2.2.2.2.1
  refine ⟨?_, fun x => ?_, _, _, ?_, h2, h3⟩
  · have hθ : 0 ≤ a' / a ∧ a' / a ≤ 1 := ⟨div_nonneg ha' ha.le, (div_le_one ha).2 haa⟩
    have h := threeLines_conj d.C (fun x => Real.exp (conjActiveCol_phi d a ζ b R σ F x)) (a' / a)
      1 L₁ (fun x => Real.exp_pos _) hθ zero_le_one (by linarith) (conjActiveCol_contract d hd)
      (by
        have h4 := hop F hF σ hσ
        have e := col_T_wPow d (conjActiveCol_phi d a ζ b R σ F) 1
        simp only [one_mul] at e
        rw [e] at h4
        exact h4)
    rw [conjActiveCol_phi_rate d ha, col_T_wPow]
    rw [Real.one_rpow, one_mul] at h
    have h5 : L₁ ^ (a' / a) ≤ L₁ := by
      calc L₁ ^ (a' / a) ≤ L₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hθ.2
        _ = L₁ := Real.rpow_one _
    intro v
    refine (h v).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact pow_le_pow_left₀ (by positivity) h5 2
  · have hKc : 0 ≤ d.m * d.mass x := (mul_pos hm (hmass x)).le
    calc _ ≤ Real.sqrt (2 ^ 2 * (d.m * d.mass x)) :=
          Real.sqrt_le_sqrt ((h1 x).trans (le_of_eq (by norm_num)))
      _ = 2 * Real.sqrt (d.m * d.mass x) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)
  · have hK : 0 ≤ d.m ^ (1 / 4 : ℝ) := Real.rpow_nonneg hm.le _
    have e : 𝔟 ^ (-(dExp / 50000)) = 𝔟 ^ (49 * dExp / 50000) * 𝔟 ^ (-(dExp / 1000)) := by
      rw [← Real.rpow_add h𝔟]
      congr 1; ring
    rw [e]
    have h4 := Real.rpow_nonneg h𝔟.le (-(dExp / 1000))
    nlinarith [mul_nonneg hK h4, mul_le_mul_of_nonneg_right h𝔟2 (mul_nonneg hK h4)]

/-! ### The next state -/

/-- The bounds (14.15) [wa:active] under a change of the masses, `c ≤ Ac'` with `A ≥ 1`. -/
theorem conjActiveCol_bound_mass {c c' : Site l → ℝ} {K a t A : ℝ}
    {T : Matrix (Site l) (Site l) ℂ} (hc : ∀ x, 0 < c x) (hc' : ∀ x, 0 < c' x) (hK : 0 ≤ K)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hA : 1 ≤ A) (hcc : ∀ x, c x ≤ A * c' x)
    (h : ConjActiveCol_Bound c K a t T) : ConjActiveCol_Bound c' K (A * a) (A * t) T := by
  obtain ⟨h1, h2, h3⟩ := h
  have hA0 : 0 < A := by linarith
  have hq : 1 ≤ A ^ (1 / 4 : ℝ) := Real.one_le_rpow hA (by norm_num)
  have hq4 : (A ^ (1 / 4 : ℝ)) ^ 4 = A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]; norm_num
  set q := A ^ (1 / 4 : ℝ) with hqdef
  have hn : ∀ u : Site l → ℂ, wNorm 4 c' u ≤ q * wNorm 4 c u := fun u => by
    refine col_wNorm_four_le hc' (mul_nonneg (by linarith) (col_wNorm_nonneg hc u)) ?_
    rw [mul_pow, hq4, col_wNorm_four c hc, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← div_eq_mul_inv, inv_le_comm₀ (hc' x) (div_pos hA0 (hc x)), inv_div, div_le_iff₀ hA0,
      mul_comm]
    exact hcc x
  have hqA : q ^ 2 * q ≤ A := by rw [← hq4]; nlinarith [pow_pos (by linarith : 0 < q) 3]
  have hq1 : q ≤ A := by nlinarith
  refine ⟨fun x => (h1 x).trans ?_, fun v => ?_, fun x => ?_⟩
  · calc a * (K * c x) ≤ a * (K * (A * c' x)) := by gcongr; exact hcc x
      _ = _ := by ring
  · refine (hn _).trans ?_
    calc q * wNorm 4 c (T *ᵥ v) ≤ q * (t * Real.sqrt (∑ x, ‖v x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (h2 v) (by linarith)
      _ = q * (t * Real.sqrt (∑ x, ‖v x‖ ^ 2)) := rfl
      _ ≤ A * (t * Real.sqrt (∑ x, ‖v x‖ ^ 2)) := by gcongr
      _ = _ := by ring
  · refine (hn _).trans ?_
    have h4 : Real.sqrt (K * c x) ≤ q ^ 2 * Real.sqrt (K * c' x) := by
      rw [← Real.sqrt_sq (show 0 ≤ q ^ 2 by positivity), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      calc K * c x ≤ K * (A * c' x) := mul_le_mul_of_nonneg_left (hcc x) hK
        _ = (q ^ 2) ^ 2 * (K * c' x) := by rw [← pow_mul, hq4]; ring
    calc q * wNorm 4 c (fun z => T z x) ≤ q * (t * (q ^ 2 * Real.sqrt (K * c' x))) :=
          mul_le_mul_of_nonneg_left ((h3 x).trans (mul_le_mul_of_nonneg_left h4 ht)) (by linarith)
      _ = q ^ 2 * q * (t * Real.sqrt (K * c' x)) := by ring
      _ ≤ A * (t * Real.sqrt (K * c' x)) := by gcongr
      _ = _ := by ring

/-- Two states of one stage close to each other: equal `K`, inverse resolvents that differ by a
diagonal `f` with `|f| ≤ ηβy`, and ratios of `√(βy)` and of the masses within `η` of one. -/
def ConjActiveCol_Near (d d' : RespData l) (η : ℝ) : Prop :=
  d'.m = d.m ∧ ∃ f : Site l → ℂ, d'.G⁻¹ = d.G⁻¹ + diagonal f ∧
    ∀ x, ‖f x‖ ≤ η * (d.β * d.y x) ∧
      |Real.sqrt (d'.β * d'.y x) / Real.sqrt (d.β * d.y x) - 1| ≤ η ∧
      d.mass x ≤ (1 + η) * d'.mass x

private theorem col_norm_eq (u : Site l → ℂ) :
    scalar_norm u = Real.sqrt (∑ a, ‖u a‖ ^ 2) := by
  rw [scalar_norm, EuclideanSpace.norm_eq]

private theorem col_norm_sub (u v : Site l → ℂ) :
    scalar_norm (u - v) ≤ scalar_norm u + scalar_norm v := by
  unfold scalar_norm
  exact norm_sub_le _ _

private theorem col_norm_nonneg (u : Site l → ℂ) : 0 ≤ scalar_norm u := norm_nonneg _

private theorem col_norm_mono {u v : Site l → ℂ} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ a, ‖u a‖ ≤ q * ‖v a‖) : scalar_norm u ≤ q * scalar_norm v := by
  rw [col_norm_eq, col_norm_eq]
  refine Real.sqrt_le_left (mul_nonneg hq (Real.sqrt_nonneg _)) |>.2 ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h a) 2

private theorem col_norm_op {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (u : Site l → ℂ) : scalar_norm (M *ᵥ u) ≤ t * scalar_norm u := by
  rw [col_norm_eq, col_norm_eq]
  refine Real.sqrt_le_left (mul_nonneg ht (Real.sqrt_nonneg _)) |>.2 ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact h u

private theorem col_wNorm_mono {c : Site l → ℝ} (hc : ∀ x, 0 < c x) {u v : Site l → ℂ} {q : ℝ}
    (hq : 0 ≤ q) (h : ∀ a, ‖u a‖ ≤ q * ‖v a‖) : wNorm 4 c u ≤ q * wNorm 4 c v := by
  refine col_wNorm_four_le hc (mul_nonneg hq (col_wNorm_nonneg hc v)) ?_
  rw [mul_pow, col_wNorm_four c hc, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc (c x)⁻¹ * ‖u x‖ ^ 4 ≤ (c x)⁻¹ * (q * ‖v x‖) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h x) 4)
          (inv_nonneg.2 (hc x).le)
    _ = _ := by ring

/-- `C = R G R` with `R = diag √(βy)`. -/
private theorem col_C_eq (d : RespData l) (hβ : 0 ≤ d.β) :
    d.C = diagonal (fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ)) * d.G *
      diagonal (fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ)) := by
  ext a b
  have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  rw [mul_diagonal, diagonal_mul, Real.sqrt_mul hβ, Real.sqrt_mul hβ]
  simp only [RespData.C, of_apply]
  push_cast
  linear_combination (-(Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ)) * hsq

/-- (14.15) [wa:active] at the next state: if `T` satisfies the bounds with constants `2, t` and
`‖T‖ ≤ L` at the state `d`, and `d'` is `η`-close to `d` with exponents `η`-close, then the
conjugated matrix at `d'` satisfies them with the constants `4, 2t`. -/
theorem conjActiveCol_next (d d' : RespData l) (hd : RootState d) (hd' : RootState d')
    {η L t : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1 / 100) (hL : 0 ≤ L) (hLη : L * η ≤ 1 / 10)
    (ht : 0 ≤ t) (hN : ConjActiveCol_Near d d' η) (φ φ' : Site l → ℝ)
    (hφ : ∀ x, |φ' x - φ x| ≤ η) (hop : OpNormLe (conjActiveCol_T d φ) L)
    (hB : ConjActiveCol_Bound d.mass d.m 2 t (conjActiveCol_T d φ)) :
    ConjActiveCol_Bound d'.mass d'.m 4 (2 * t) (conjActiveCol_T d' φ') := by
  obtain ⟨hKK, f, hG, hf⟩ := hN
  obtain ⟨hB1, hB2, hB3⟩ := hB
  have hm := hd.2.1
  have hmass := (field_markov d hd).2.2.2.2.1
  have hmass' := (field_markov d' hd').2.2.2.2.1
  obtain ⟨-, -, H, E, -, hν, hGd⟩ := id hd
  obtain ⟨-, -, H', E', -, hν', hGd'⟩ := id hd'
  have hy : ∀ x, 0 < d.β * d.y x := fun x => mul_pos hd.1 (hν.2.2 x)
  have hGu : IsUnit d.G.det := by rw [hGd]; exact isUnit_nonsing_inv_det _ hν.1
  have hGu' : IsUnit d'.G.det := by rw [hGd']; exact isUnit_nonsing_inv_det _ hν'.1
  set r : Site l → ℝ := fun x => Real.sqrt (d.β * d.y x) with hr
  set r' : Site l → ℝ := fun x => Real.sqrt (d'.β * d'.y x) with hr'
  have hr0 : ∀ x, 0 < r x := fun x => Real.sqrt_pos.2 (hy x)
  have hr2 : ∀ x, r x * r x = d.β * d.y x := fun x => Real.mul_self_sqrt (hy x).le
  set T := conjActiveCol_T d φ with hT
  set e : Site l → ℂ := fun x => f x / ((d.β * d.y x : ℝ) : ℂ) with he
  have he1 : ∀ x, ‖e x‖ ≤ η := fun x => by
    rw [he]
    simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hy x)]
    exact (div_le_iff₀ (hy x)).2 (hf x).1
  set Z : Matrix (Site l) (Site l) ℂ := diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) *
    (diagonal (fun x => ((r x : ℝ) : ℂ)) * d'.G * diagonal (fun x => ((r x : ℝ) : ℂ))) *
    diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ)) with hZdef
  -- the resolvent identity
  have hres : d'.G = d.G - d.G * diagonal f * d'.G := by
    have h1 : (d.G⁻¹ + diagonal f) * d'.G = 1 := by rw [← hG]; exact nonsing_inv_mul _ hGu'
    have h2 : d.G * ((d.G⁻¹ + diagonal f) * d'.G) = d.G := by rw [h1, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.mul_add, mul_nonsing_inv _ hGu, Matrix.add_mul,
      Matrix.one_mul] at h2
    exact eq_sub_of_add_eq h2
  have hZ : Z = T - T * diagonal e * Z := by
    have hmid : diagonal (fun x => ((r x : ℝ) : ℂ)) *
        (diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ)) * (diagonal e *
          (diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) *
            diagonal (fun x => ((r x : ℝ) : ℂ))))) = diagonal f := by
      simp only [diagonal_mul_diagonal]
      congr 1
      funext x
      have h1 : ((Real.exp (-φ x) : ℝ) : ℂ) * ((Real.exp (φ x) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
      have h2 : ((r x : ℝ) : ℂ) * ((r x : ℝ) : ℂ) = ((d.β * d.y x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hr2]
      have h3 : ((d.β * d.y x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy x).ne'
      calc _ = (((Real.exp (-φ x) : ℝ) : ℂ) * ((Real.exp (φ x) : ℝ) : ℂ)) *
            (((r x : ℝ) : ℂ) * ((r x : ℝ) : ℂ)) * e x := by ring
        _ = f x := by rw [h1, h2, one_mul, he]; exact mul_div_cancel₀ _ h3
    have hTZ : T * diagonal e * Z = diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) *
        (diagonal (fun x => ((r x : ℝ) : ℂ)) * (d.G * diagonal f * d'.G) *
          diagonal (fun x => ((r x : ℝ) : ℂ))) *
        diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ)) := by
      rw [← hmid, hT, conjActiveCol_T, col_C_eq d hd.1.le]
      simp only [hZdef, hr, Matrix.mul_assoc]
    rw [hTZ, hT, conjActiveCol_T, col_C_eq d hd.1.le, ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← Matrix.sub_mul, ← Matrix.mul_sub, ← hres]
  -- the two diagonal factors
  set u : Site l → ℝ := fun x => r' x / r x * Real.exp (φ' x - φ x) with hu
  set v : Site l → ℝ := fun x => r' x / r x * Real.exp (φ x - φ' x) with hv
  have hexp : ∀ w : ℝ, |w| ≤ η → Real.exp w ≤ 51 / 50 := fun w hw => by
    have h1 : w ≤ 1 / 100 := (le_abs_self w).trans (hw.trans hη1)
    have h2 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 100) (by norm_num) (by norm_num)
    exact (Real.exp_le_exp.2 h1).trans (h2.trans (by norm_num))
  have hrr : ∀ x, 0 ≤ r' x / r x ∧ r' x / r x ≤ 101 / 100 := fun x => by
    have h1 := (abs_le.1 (hf x).2.1).2
    exact ⟨div_nonneg (Real.sqrt_nonneg _) (hr0 x).le, by
      change r' x / r x - 1 ≤ η at h1
      linarith⟩
  have huv : ∀ w : ℝ, |w| ≤ η → ∀ x, 0 ≤ r' x / r x * Real.exp w ∧
      r' x / r x * Real.exp w ≤ 21 / 20 := fun w hw x => by
    refine ⟨mul_nonneg (hrr x).1 (Real.exp_pos _).le, ?_⟩
    calc _ ≤ (101 / 100 : ℝ) * (51 / 50) :=
          mul_le_mul (hrr x).2 (hexp w hw) (Real.exp_pos _).le (by norm_num)
      _ ≤ _ := by norm_num
  have hu1 : ∀ x, 0 ≤ u x ∧ u x ≤ 21 / 20 := fun x => huv _ (hφ x) x
  have hv1 : ∀ x, 0 ≤ v x ∧ v x ≤ 21 / 20 := fun x =>
    huv _ (by rw [abs_sub_comm]; exact hφ x) x
  have hT' : ∀ z x, conjActiveCol_T d' φ' z x = ((u z : ℝ) : ℂ) * Z z x * ((v x : ℝ) : ℂ) :=
    fun z x => by
      have h1 : ∀ x, ((r x : ℝ) : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hr0 x).ne'
      have h2 : Real.exp (φ' z - φ z) * Real.exp (φ z) = Real.exp (φ' z) := by
        rw [← Real.exp_add, sub_add_cancel]
      have h3 : Real.exp (-φ x) * Real.exp (φ x - φ' x) = Real.exp (-φ' x) := by
        rw [← Real.exp_add]; congr 1; ring
      have h4 := h1 z
      have h5 := h1 x
      rw [conjActiveCol_T, col_C_eq d' hd'.1.le]
      simp only [hZdef, mul_diagonal, diagonal_mul, hu, hv]
      rw [← h2, ← h3]
      push_cast
      field_simp
      simp only [hr']
      ring
  -- the Hilbert bounds on `Z`
  have hEn : ∀ w : Site l → ℂ, scalar_norm (diagonal e *ᵥ w) ≤ η * scalar_norm w := fun w =>
    col_norm_mono hη fun a => by
      rw [mulVec_diagonal, norm_mul]
      exact mul_le_mul_of_nonneg_right (he1 a) (norm_nonneg _)
  have hZv : ∀ w : Site l → ℂ, Z *ᵥ w = T *ᵥ w - T *ᵥ (diagonal e *ᵥ (Z *ᵥ w)) := fun w => by
    conv_lhs => rw [hZ]
    rw [sub_mulVec, mulVec_mulVec, mulVec_mulVec]
  have hself : ∀ (w : Site l → ℂ) (B : ℝ), scalar_norm (T *ᵥ w) ≤ B →
      scalar_norm (Z *ᵥ w) ≤ 10 / 9 * B := fun w B hw => by
    have h1 := col_norm_sub (T *ᵥ w) (T *ᵥ (diagonal e *ᵥ (Z *ᵥ w)))
    rw [← hZv w] at h1
    have h2 := (col_norm_op hL hop (diagonal e *ᵥ (Z *ᵥ w))).trans
      (mul_le_mul_of_nonneg_left (hEn (Z *ᵥ w)) hL)
    have h3 := mul_le_mul_of_nonneg_right hLη (col_norm_nonneg (Z *ᵥ w))
    nlinarith
  -- the bounds at the masses of `d`
  have hmain : ConjActiveCol_Bound d.mass d.m (31 / 10) (5 / 4 * t) (conjActiveCol_T d' φ') := by
    refine ⟨fun x => ?_, fun w => ?_, fun x => ?_⟩
    · have hKc : 0 ≤ d.m * d.mass x := (mul_pos hm (hmass x)).le
      have h1 : scalar_norm (T *ᵥ Pi.single x 1) ≤ Real.sqrt (2 * (d.m * d.mass x)) := by
        rw [col_norm_eq, col_mulVec_single]
        exact Real.sqrt_le_sqrt (hB1 x)
      have h2 := hself _ _ h1
      rw [col_norm_eq, col_mulVec_single] at h2
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
        Real.sq_sqrt (by positivity)] at h3
      have h4 : ∀ z, ‖conjActiveCol_T d' φ' z x‖ ^ 2 ≤ (21 / 20) ^ 4 * ‖Z z x‖ ^ 2 := fun z => by
        rw [hT', norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (hu1 z).1, abs_of_nonneg (hv1 x).1]
        have h5 : u z * ‖Z z x‖ * v x ≤ 21 / 20 * ‖Z z x‖ * (21 / 20) := by
          have := hu1 z
          have := hv1 x
          have := norm_nonneg (Z z x)
          gcongr <;> linarith
        calc _ ≤ (21 / 20 * ‖Z z x‖ * (21 / 20)) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (mul_nonneg (hu1 z).1 (norm_nonneg _)) (hv1 x).1) h5 2
          _ = _ := by ring
      calc _ ≤ ∑ z, (21 / 20 : ℝ) ^ 4 * ‖Z z x‖ ^ 2 := Finset.sum_le_sum fun z _ => h4 z
        _ = (21 / 20 : ℝ) ^ 4 * ∑ z, ‖Z z x‖ ^ 2 := by rw [Finset.mul_sum]
        _ ≤ (21 / 20 : ℝ) ^ 4 * ((10 / 9) ^ 2 * (2 * (d.m * d.mass x))) :=
            mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ ≤ _ := by nlinarith
    · set w' : Site l → ℂ := fun x => ((v x : ℝ) : ℂ) * w x with hw'
      have h1 : ∀ z, (conjActiveCol_T d' φ' *ᵥ w) z = ((u z : ℝ) : ℂ) * (Z *ᵥ w') z := fun z => by
        simp only [mulVec, dotProduct, hT', hw', Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      have h2 : wNorm 4 d.mass (conjActiveCol_T d' φ' *ᵥ w) ≤
          21 / 20 * wNorm 4 d.mass (Z *ᵥ w') := col_wNorm_mono hmass (by norm_num) fun z => by
        rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hu1 z).1]
        exact mul_le_mul_of_nonneg_right (hu1 z).2 (norm_nonneg _)
      have h3 : scalar_norm w' ≤ 21 / 20 * scalar_norm w := col_norm_mono (by norm_num) fun z => by
        rw [hw', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv1 z).1]
        exact mul_le_mul_of_nonneg_right (hv1 z).2 (norm_nonneg _)
      have h4 : Z *ᵥ w' = T *ᵥ (w' - diagonal e *ᵥ (Z *ᵥ w')) := by
        rw [mulVec_sub, ← hZv]
      have h5 := hself w' _ (col_norm_op hL hop w')
      have h6 := (col_norm_sub w' (diagonal e *ᵥ (Z *ᵥ w'))).trans
        (add_le_add le_rfl (hEn (Z *ᵥ w')))
      have hw0 := col_norm_nonneg w'
      have h7 : scalar_norm (w' - diagonal e *ᵥ (Z *ᵥ w')) ≤ 10 / 9 * scalar_norm w' := by
        have h8 := mul_le_mul_of_nonneg_left h5 hη
        have h9 := mul_le_mul_of_nonneg_right hLη hw0
        nlinarith
      have h8 := hB2 (w' - diagonal e *ᵥ (Z *ᵥ w'))
      rw [← col_norm_eq, ← h4] at h8
      rw [← col_norm_eq]
      calc _ ≤ 21 / 20 * (t * (10 / 9 * (21 / 20 * scalar_norm w))) := by
            refine h2.trans (mul_le_mul_of_nonneg_left (h8.trans ?_) (by norm_num))
            refine mul_le_mul_of_nonneg_left (h7.trans ?_) ht
            exact mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ ≤ _ := by nlinarith [mul_nonneg ht (col_norm_nonneg w)]
    · have hKc : 0 ≤ d.m * d.mass x := (mul_pos hm (hmass x)).le
      have hs := Real.sqrt_nonneg (d.m * d.mass x)
      have h1 : scalar_norm (T *ᵥ Pi.single x 1) ≤ 2 * Real.sqrt (d.m * d.mass x) := by
        rw [col_norm_eq, col_mulVec_single]
        refine (Real.sqrt_le_sqrt ((hB1 x).trans (show _ ≤ 2 ^ 2 * (d.m * d.mass x) by
          linarith))).trans (le_of_eq ?_)
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have h2 := hself _ _ h1
      have h3 := hB2 (diagonal e *ᵥ (Z *ᵥ Pi.single x 1))
      rw [← col_norm_eq] at h3
      have h4 : wNorm 4 d.mass (Z *ᵥ Pi.single x 1) ≤
          t * Real.sqrt (d.m * d.mass x) + t * (η * (10 / 9 * (2 *
            Real.sqrt (d.m * d.mass x)))) := by
        have h5 := col_wNorm_add hmass (T *ᵥ Pi.single x 1)
          (-(T *ᵥ (diagonal e *ᵥ (Z *ᵥ Pi.single x 1))))
        rw [← sub_eq_add_neg, ← hZv] at h5
        have h6 : wNorm 4 d.mass (-(T *ᵥ (diagonal e *ᵥ (Z *ᵥ Pi.single x 1)))) =
            wNorm 4 d.mass (T *ᵥ (diagonal e *ᵥ (Z *ᵥ Pi.single x 1))) := by
          simp only [wNorm, Pi.neg_apply, norm_neg]
        rw [h6] at h5
        have h7 := hB3 x
        rw [← col_mulVec_single] at h7
        refine h5.trans (add_le_add h7 (h3.trans (mul_le_mul_of_nonneg_left ?_ ht)))
        exact (hEn _).trans (mul_le_mul_of_nonneg_left h2 hη)
      have h5 : wNorm 4 d.mass (fun z => conjActiveCol_T d' φ' z x) ≤
          (21 / 20) ^ 2 * wNorm 4 d.mass (Z *ᵥ Pi.single x 1) :=
        col_wNorm_mono hmass (by norm_num) fun z => by
          rw [hT', norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (hu1 z).1, abs_of_nonneg (hv1 x).1, col_mulVec_single]
          have h6 := norm_nonneg (Z z x)
          calc u z * ‖Z z x‖ * v x ≤ 21 / 20 * ‖Z z x‖ * (21 / 20) := by
                have := hu1 z
                have := hv1 x
                gcongr <;> linarith
            _ = _ := by ring
      have h6 := mul_nonneg ht hs
      have h7 : η * (t * Real.sqrt (d.m * d.mass x)) ≤
          1 / 100 * (t * Real.sqrt (d.m * d.mass x)) := mul_le_mul_of_nonneg_right hη1 h6
      nlinarith
  have h := conjActiveCol_bound_mass (A := 101 / 100) hmass hmass' hm.le (by norm_num)
    (by positivity) (by norm_num) (fun x => (hf x).2.2.trans
      (mul_le_mul_of_nonneg_right (by linarith) (hmass' x).le)) hmain
  rw [hKK]
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x => (h1 x).trans ?_, fun w => (h2 w).trans ?_, fun x => (h3 x).trans ?_⟩
  · refine mul_le_mul_of_nonneg_right (by norm_num) (mul_pos hm (hmass' x)).le
  · exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-! ### The line at a state of the stage -/

/-- `h = β/K` between two times of one frame: `h_s = h_ie^{−(s−i)}` at equal `𝔪, Y`. -/
theorem conjActiveCol_h {di ds : RespData l} {𝔪 Y i s : ℝ} (hmi : di.m = 1 / (1 / 𝔪 * Y))
    (hms : ds.m = 1 / (1 / 𝔪 * Y)) (hβi : di.β = Y ^ 2 * remVar (1 / 𝔪) i)
    (hβs : ds.β = Y ^ 2 * remVar (1 / 𝔪) s) : ds.h = di.h * Real.exp (-(s - i)) := by
  unfold RespData.h
  rw [hmi, hms, hβi, hβs, remVar, remVar, show -s = -i + -(s - i) by ring, Real.exp_add]
  ring

/-- The state facts `ConjActiveCol_State` from the frame bounds `c₀ ≤ Y ≤ C₀(2 + log 𝔪)`,
`l ≤ 𝔪^{B₀+1}`, `s ≤ 60 log 𝔪` and the ordinary bounds (14.2) [wa:ordinary] with `Δ ≤ 1/2`. -/
theorem conjActiveCol_env (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ (𝔪 𝔟 B₀ s : ℝ) (m : ℂ), 𝔪₀ ≤ 𝔪 → c₀ ≤ m.im →
    m.im ≤ C₀ * (2 + Real.log 𝔪) → s ≤ 60 * Real.log 𝔪 →
    ∀ (l : ℕ) [NeZero l] (d d₀ : RespData l) (cr s' Λ A B CP C Δ : ℝ), (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    RootState d → d.m = 1 / (1 / 𝔪 * m.im) → d.β = m.im ^ 2 * remVar (1 / 𝔪) s →
    Ordinary d d₀ cr s' m 𝔟 Λ A B CP C Δ → Δ ≤ 1 / 2 → ConjActiveCol_State d 𝔪 𝔟 B₀ := by
  refine ⟨max 1 (max (4 / c₀ ^ 3) (16 * C₀ ^ 2)), le_max_left _ _, ?_⟩
  intro 𝔪 𝔟 B₀ s m h𝔪 hY hY2 hs l _ d d₀ cr s' Λ A B CP C Δ hl hd hdm hdβ hO hΔ
  have h1 : 1 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h2 : 4 / c₀ ^ 3 ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h3 : 16 * C₀ ^ 2 ≤ 𝔪 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔪)
  have h0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := hc₀.trans_le hY
  have hK : d.m = 𝔪 / m.im := by rw [hdm]; field_simp
  refine ⟨hd, ?_, hO.2.2.2.2.2.1.trans hO.2.2.2.2.2.2.1, fun x => ?_, hl⟩
  · rw [hK, one_le_div hY0]
    refine hY2.trans ?_
    have hq : 4 * C₀ ≤ Real.sqrt 𝔪 := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
    have hq1 : 1 ≤ Real.sqrt 𝔪 := Real.one_le_sqrt.2 h1
    have hq2 : Real.sqrt 𝔪 * Real.sqrt 𝔪 = 𝔪 := Real.mul_self_sqrt h0.le
    have hlog : Real.log 𝔪 ≤ 2 * Real.sqrt 𝔪 := by
      have h5 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h0)
      rw [Real.log_sqrt h0.le] at h5
      linarith
    calc C₀ * (2 + Real.log 𝔪) ≤ C₀ * (4 * Real.sqrt 𝔪) :=
          mul_le_mul_of_nonneg_left (by linarith) hC₀.le
      _ = 4 * C₀ * Real.sqrt 𝔪 := by ring
      _ ≤ Real.sqrt 𝔪 * Real.sqrt 𝔪 := mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)
      _ = 𝔪 := hq2
  · have hy : 1 / 2 ≤ d.y x := by
      have h4 : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY0.ne']
      have h5 := (Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))).trans (hO.1 x)
      rw [Complex.sub_im, h4] at h5
      have h6 := (abs_le.1 h5).1
      change _ ≤ (d.ν x).im
      linarith
    have he : 𝔪 ^ (-(60 : ℝ)) ≤ Real.exp (-s) := by
      rw [Real.rpow_def_of_pos h0]
      exact Real.exp_le_exp.2 (by linarith)
    have hmassx : d.mass x = m.im ^ 3 * Real.exp (-s) * d.y x ^ 2 * 𝔪 ^ (-(2 : ℝ)) := by
      rw [RespData.mass, RespData.h, hK, hdβ, remVar, Real.rpow_neg h0.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have h4 : 𝔪 ^ (-(64 : ℝ)) = 𝔪 ^ (-(2 : ℝ)) * 𝔪 ^ (-(60 : ℝ)) * 𝔪 ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add h0, ← Real.rpow_add h0]; norm_num
    have h5 : 𝔪 ^ (-(2 : ℝ)) ≤ c₀ ^ 3 * (1 / 4) := by
      rw [Real.rpow_neg h0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h6 : 4 / c₀ ^ 3 ≤ 𝔪 ^ 2 := h2.trans (by nlinarith)
      have h7 : 0 < c₀ ^ 3 := by positivity
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      refine le_trans (le_of_eq ?_) h6
      field_simp
    rw [hmassx, h4]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h0.le _)
    calc 𝔪 ^ (-(2 : ℝ)) * 𝔪 ^ (-(60 : ℝ)) ≤ c₀ ^ 3 * (1 / 4) * Real.exp (-s) := by gcongr
      _ = c₀ ^ 3 * Real.exp (-s) * (1 / 2) ^ 2 := by ring
      _ ≤ m.im ^ 3 * Real.exp (-s) * d.y x ^ 2 := by gcongr

/-- (14.15) [wa:active] at a state of a stage for the weight of another state `d₀` whose rate is
at most `e` times the rate at `d` (`conjActiveCol_frozen`): the bounds with constants
`2, K^{1/4}𝔟^{−d/1000}/2` at every rate `a' ≤ a_ac`, in both signs. -/
theorem conjActiveCol_weight (Ab B₀ τ b δ : ℝ) (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hτ : 0 < τ)
    (hb : 0 < b) (hb1 : b ≤ 1) (hδ : 0 < δ) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (d₀ d : RespData l) (ζ₀ R₀ ζ R : ℝ), ConjActiveCol_State d 𝔪 𝔟 B₀ →
    0 < ζ₀ → 0 < R₀ → 0 < ζ → 0 < R →
    ζ₀ * Real.sqrt d₀.h / R₀ ≤ Real.exp 1 * (ζ * Real.sqrt d.h / R) →
    (∀ x, ∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z ≤ 1) →
    ∀ a' : ℝ, 0 ≤ a' → a' ≤ conjActiveCol_aac Ab B₀ τ b δ → ∀ F : Site l → ℝ, LipOne F →
    ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    ConjActiveCol_Bound d.mass d.m 2 (1 / 2 * (d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 1000))))
      (conjActiveCol_T d (conjActiveCol_phi d₀ a' ζ₀ b R₀ σ F)) := by
  obtain ⟨𝔪₀, h1, h⟩ := conjActiveCol_state Ab B₀ τ b δ hAb hB₀ hτ hb hδ
  refine ⟨𝔪₀, h1, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔪𝔟 l _ d₀ d ζ₀ R₀ ζ R hS hζ₀ hR₀ hζ hR hcmp hrow a' ha' haa F hF σ hσ
  exact h 𝔪 𝔟 h𝔪 h𝔟 h𝔪𝔟 l d ζ R hS hζ hR hrow _
    (conjActiveCol_phi_lip d₀ d hF ha' haa hζ₀ hζ hR₀ hR hb hb1 hσ hcmp)

end Anderson2D.Stage
