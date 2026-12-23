module

public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Return.TransferSquares

/-!
# The passive conjugation at one state

The deterministic part of the second half of §14.6 of Proposition 8 [wa:prop]: the conjugated
passive matrices `ωWC_ωW⁻¹` on bounded width ranges and between the widths of the grid, the column
bound from the row test of §14.5, the two rates (14.16) [wa:tworates], the fourth norms
(14.17) [wa:pass4], the tail of the width range, and the passive line at a state from the caps on
the width grid.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-! ### Norms, weights and resolvents -/

section Aux

open scoped Matrix.Norms.L2Operator

open Complex (I)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The conjugated passive matrix `W(r)C_ωW(−r)`, `W(r) = diag(e^{rφ})`, `C_ω = (L − iω)⁻¹`. -/
def conjPassiveCol_T (L : Matrix κ κ ℝ) (φ : κ → ℝ) (r w : ℝ) : Matrix κ κ ℂ :=
  Wz φ (r : ℂ) * Cw L w * Wz φ (-(r : ℂ))

omit [DecidableEq κ] in
private theorem cp_sum_sq (x : κ → ℂ) : ∑ a, ‖x a‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]

/-- An operator norm bound gives the bound of `ℓ²` sums. -/
theorem conjPassiveCol_opLe_of_norm {M : Matrix κ κ ℂ} {t : ℝ} (h : ‖M‖ ≤ t) : OpLe M t := by
  intro x
  rw [cp_sum_sq, cp_sum_sq]
  have h1 : ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ := by
    rw [← toEuclideanCLM_toLp, cstar_norm_def]
    exact ContinuousLinearMap.le_opNorm _ _
  have h0 : 0 ≤ ‖M‖ := norm_nonneg _
  calc ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 ≤ (‖M‖ * ‖WithLp.toLp 2 x‖) ^ 2 := by gcongr
    _ ≤ (t * ‖WithLp.toLp 2 x‖) ^ 2 := by gcongr
    _ = t ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := by ring

/-- The bound of `ℓ²` sums gives an operator norm bound. -/
theorem conjPassiveCol_norm_of_opLe {M : Matrix κ κ ℂ} {t : ℝ} (ht : 0 ≤ t) (h : OpLe M t) :
    ‖M‖ ≤ t := by
  rw [cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ ht fun x => ?_
  have hx := h (WithLp.ofLp x)
  rw [cp_sum_sq, cp_sum_sq] at hx
  have e : toEuclideanCLM (n := κ) (𝕜 := ℂ) M x = WithLp.toLp 2 (M *ᵥ WithLp.ofLp x) := rfl
  rw [e]
  have hx' : ‖WithLp.toLp 2 (M *ᵥ WithLp.ofLp x)‖ ^ 2 ≤ (t * ‖x‖) ^ 2 := by
    simpa [mul_pow] using hx
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hx'

omit [DecidableEq κ] in
/-- The bound of `ℓ²` sums is monotone. -/
theorem conjPassiveCol_opLe_mono {M : Matrix κ κ ℂ} {s t : ℝ} (h : OpLe M s) (hs : 0 ≤ s)
    (hst : s ≤ t) : OpLe M t := fun x => (h x).trans (by gcongr)

private theorem cp_norm_one : ‖(1 : Matrix κ κ ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp

private theorem cp_Wz_neg_mul (φ : κ → ℝ) (z : ℂ) : Wz φ (-z) * Wz φ z = 1 := by
  simp only [Wz, diagonal_mul_diagonal, ← Complex.exp_add]
  simp

/-- `W(z)XYW(−z) = (W(z)XW(−z))(W(z)YW(−z))`. -/
theorem conjPassiveCol_conj_mul (φ : κ → ℝ) (z : ℂ) (X Y : Matrix κ κ ℂ) :
    Wz φ z * (X * Y) * Wz φ (-z) = Wz φ z * X * Wz φ (-z) * (Wz φ z * Y * Wz φ (-z)) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Wz φ (-z)) (Wz φ z), cp_Wz_neg_mul, Matrix.one_mul]

/-- The entries of a conjugated matrix, `e^{r(φ_y − φ_x)}M_yx`. -/
theorem conjPassiveCol_conj_norm (φ : κ → ℝ) (r : ℝ) (M : Matrix κ κ ℂ) (y x : κ) :
    ‖(Wz φ (r : ℂ) * M * Wz φ (-(r : ℂ))) y x‖ = Real.exp (r * (φ y - φ x)) * ‖M y x‖ := by
  have h1 : ((r : ℂ) * (φ y : ℂ)) = ((r * φ y : ℝ) : ℂ) := by push_cast; ring
  have h2 : (-(r : ℂ) * (φ x : ℂ)) = ((-(r * φ x) : ℝ) : ℂ) := by push_cast; ring
  rw [Wz, Wz, mul_diagonal, diagonal_mul, norm_mul, norm_mul, h1, h2, Complex.norm_exp_ofReal,
    Complex.norm_exp_ofReal, show r * (φ y - φ x) = r * φ y + -(r * φ x) by ring, Real.exp_add]
  ring

omit [Fintype κ] in
/-- `W(sr)` is the power `s` of the positive weight `e^{rφ}`. -/
theorem conjPassiveCol_Dg (φ : κ → ℝ) (r s : ℝ) :
    Dg (fun x => Real.exp (r * φ x)) s = Wz φ ((s * r : ℝ) : ℂ) := by
  unfold Dg Wz
  congr 1
  funext x
  rw [← Real.exp_mul]
  push_cast
  ring_nf

/-- The complexification `L ↦ L.map ofReal`. -/
local notation "Lc" L => Matrix.map L (fun r : ℝ => (r : ℂ))

/-- `‖(L − it)y‖² = ‖Ly‖² + t²‖y‖²` for real symmetric `L`. -/
private theorem cp_res_norm {L : Matrix κ κ ℝ} (hL : L.IsSymm) (t : ℝ) (y : κ → ℂ) :
    ∑ a, ‖(((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) *ᵥ y) a‖ ^ 2 =
      (∑ a, ‖((Lc L) *ᵥ y) a‖ ^ 2) + t ^ 2 * ∑ a, ‖y a‖ ^ 2 := by
  have hH : (Lc L).IsHermitian := by
    ext i j
    simp [conjTranspose_apply, hL.apply i j]
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  rw [cp_sum_sq, cp_sum_sq, cp_sum_sq]
  set Y : EuclideanSpace ℂ κ := WithLp.toLp 2 y
  set AY : EuclideanSpace ℂ κ := WithLp.toLp 2 ((Lc L) *ᵥ y)
  have hAY : toEuclideanLin (Lc L) Y = AY := rfl
  have e : WithLp.toLp 2 (((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) *ᵥ y) =
      AY - (I * t) • Y := by
    rw [sub_mulVec, smul_mulVec, one_mulVec]
    rfl
  rw [e, @norm_sub_sq ℂ, inner_smul_right, norm_smul]
  have hreal : (inner ℂ AY Y).im = 0 := by
    have h1 : inner ℂ AY Y = inner ℂ Y AY := by rw [← hAY]; exact hS Y Y
    have h2 : (starRingEnd ℂ) (inner ℂ AY Y) = inner ℂ AY Y := by
      rw [inner_conj_symm, h1]
    exact Complex.conj_eq_iff_im.1 h2
  have hre : RCLike.re (I * (t : ℂ) * inner ℂ AY Y) = 0 := by
    simp [hreal]
  rw [hre]
  simp only [mul_zero, sub_zero, Complex.norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, one_mul, add_right_inj]
  rw [mul_pow, sq_abs]

private theorem cp_isUnit {L : Matrix κ κ ℝ} (hL : L.IsSymm) {t : ℝ} (ht : t ≠ 0) :
    IsUnit ((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have h0 : ((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) *ᵥ (u - v) = 0 := by
    rw [mulVec_sub, huv, sub_self]
  have h1 := cp_res_norm hL t (u - v)
  rw [h0] at h1
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero] at h1
  have h2 : ∑ a, ‖(u - v) a‖ ^ 2 = 0 := by
    have hp : 0 < t ^ 2 := by positivity
    have hA : 0 ≤ ∑ a, ‖((Lc L) *ᵥ (u - v)) a‖ ^ 2 := by positivity
    have hB : 0 ≤ ∑ a, ‖(u - v) a‖ ^ 2 := by positivity
    nlinarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h2
  funext a
  have := h2 a (Finset.mem_univ a)
  simpa [sub_eq_zero] using this

/-- `(L − it)C_t = 1` for `t ≠ 0`. -/
theorem conjPassiveCol_res_mul {L : Matrix κ κ ℝ} (hL : L.IsSymm) {t : ℝ} (ht : t ≠ 0) :
    ((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) * Cw L t = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (cp_isUnit hL ht))

/-- `C_t(L − it) = 1` for `t ≠ 0`. -/
theorem conjPassiveCol_mul_res {L : Matrix κ κ ℝ} (hL : L.IsSymm) {t : ℝ} (ht : t ≠ 0) :
    Cw L t * ((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (cp_isUnit hL ht))

/-- The resolvent identity `C_s = C_t + i(s − t)C_sC_t`. -/
theorem conjPassiveCol_resolvent {L : Matrix κ κ ℝ} (hL : L.IsSymm) {s t : ℝ} (hs : s ≠ 0)
    (ht : t ≠ 0) : Cw L s = Cw L t + (I * ((s - t : ℝ) : ℂ)) • (Cw L s * Cw L t) := by
  have hd : ((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) - ((Lc L) - (I * s) • (1 : Matrix κ κ ℂ)) =
      (I * ((s - t : ℝ) : ℂ)) • (1 : Matrix κ κ ℂ) := by
    rw [sub_sub_sub_cancel_left, ← sub_smul]
    congr 1
    push_cast
    ring
  have h : Cw L s - Cw L t = (I * ((s - t : ℝ) : ℂ)) • (Cw L s * Cw L t) := by
    calc Cw L s - Cw L t
        = Cw L s * ((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) * Cw L t -
            Cw L s * ((Lc L) - (I * s) • (1 : Matrix κ κ ℂ)) * Cw L t := by
          rw [mul_assoc, conjPassiveCol_res_mul hL ht, mul_one, conjPassiveCol_mul_res hL hs,
            one_mul]
      _ = Cw L s * (((Lc L) - (I * t) • (1 : Matrix κ κ ℂ)) -
            ((Lc L) - (I * s) • (1 : Matrix κ κ ℂ))) * Cw L t := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]
      _ = _ := by
          rw [hd, mul_smul_comm, mul_one, smul_mul_assoc]
  rw [← h, add_sub_cancel]

/-- The resolvent identity in the other order, `C_s = C_t + i(s − t)C_tC_s`. -/
theorem conjPassiveCol_resolvent' {L : Matrix κ κ ℝ} (hL : L.IsSymm) {s t : ℝ} (hs : s ≠ 0)
    (ht : t ≠ 0) : Cw L s = Cw L t + (I * ((s - t : ℝ) : ℂ)) • (Cw L t * Cw L s) := by
  have h := conjPassiveCol_resolvent hL ht hs
  have e : ((t - s : ℝ) : ℂ) = -((s - t : ℝ) : ℂ) := by push_cast; ring
  rw [e, mul_neg, neg_smul] at h
  have h' := congrArg (fun M => M + (I * ((s - t : ℝ) : ℂ)) • (Cw L t * Cw L s)) h
  beta_reduce at h'
  rw [neg_add_cancel_right] at h'
  exact h'.symm

/-- `T_s = T_t + i(s − t)T_sT_t` for the conjugated matrices. -/
theorem conjPassiveCol_T_resolvent {L : Matrix κ κ ℝ} (hL : L.IsSymm) (φ : κ → ℝ) (r : ℝ)
    {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    conjPassiveCol_T L φ r s = conjPassiveCol_T L φ r t +
      (I * ((s - t : ℝ) : ℂ)) • (conjPassiveCol_T L φ r s * conjPassiveCol_T L φ r t) := by
  unfold conjPassiveCol_T
  rw [← conjPassiveCol_conj_mul, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul,
    ← Matrix.mul_add, ← conjPassiveCol_resolvent hL hs ht]

/-- `T_s = T_t + i(s − t)T_tT_s` for the conjugated matrices. -/
theorem conjPassiveCol_T_resolvent' {L : Matrix κ κ ℝ} (hL : L.IsSymm) (φ : κ → ℝ) (r : ℝ)
    {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    conjPassiveCol_T L φ r s = conjPassiveCol_T L φ r t +
      (I * ((s - t : ℝ) : ℂ)) • (conjPassiveCol_T L φ r t * conjPassiveCol_T L φ r s) := by
  unfold conjPassiveCol_T
  rw [← conjPassiveCol_conj_mul, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul,
    ← Matrix.mul_add, ← conjPassiveCol_resolvent' hL hs ht]

/-- `C_t` is complex symmetric. -/
theorem conjPassiveCol_Cw_symm {L : Matrix κ κ ℝ} (hL : L.IsSymm) (t : ℝ) :
    (Cw L t)ᵀ = Cw L t := by
  unfold Cw
  rw [transpose_nonsing_inv, transpose_sub, transpose_smul, transpose_one]
  congr 2
  ext i j
  simp [hL.apply i j]

/-- The rows of `T(r)` are the columns of `T(−r)`. -/
theorem conjPassiveCol_T_row {L : Matrix κ κ ℝ} (hL : L.IsSymm) (φ : κ → ℝ) (r w : ℝ) (x y : κ) :
    ‖conjPassiveCol_T L φ r w x y‖ = ‖conjPassiveCol_T L φ (-r) w y x‖ := by
  unfold conjPassiveCol_T
  rw [conjPassiveCol_conj_norm, conjPassiveCol_conj_norm,
    show Cw L w x y = Cw L w y x from congrFun (congrFun (conjPassiveCol_Cw_symm hL w).symm x) y]
  congr 2
  ring

/-- `‖ωC_ω‖ ≤ 1` for `ω > 0`: the unweighted cap of §14.6. -/
theorem conjPassiveCol_contract {L : Matrix κ κ ℝ} (hL : L.IsSymm) (φ : κ → ℝ) {w : ℝ}
    (hw : 0 < w) : OpLe (w • conjPassiveCol_T L φ 0 w) 1 := by
  have e : conjPassiveCol_T L φ 0 w = Cw L w := by
    simp [conjPassiveCol_T, Wz]
  rw [e]
  intro x
  have h := cp_res_norm hL w (Cw L w *ᵥ x)
  rw [mulVec_mulVec, conjPassiveCol_res_mul hL hw.ne', one_mulVec] at h
  have h1 : 0 ≤ ∑ a, ‖((Lc L) *ᵥ (Cw L w *ᵥ x)) a‖ ^ 2 := by positivity
  have h2 : ∑ a, ‖((w • Cw L w) *ᵥ x) a‖ ^ 2 = w ^ 2 * ∑ a, ‖(Cw L w *ᵥ x) a‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mulVec, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [h2]
  linarith

/-- `‖1 + i(w − 1)T_w‖ ≤ 1 + L₂` when `‖wT_w‖ ≤ L₂`, `w ≥ 1`. -/
private theorem cp_one_add {T : Matrix κ κ ℂ} {w L₂ : ℝ} (hw : 1 ≤ w) (hL₂ : 0 ≤ L₂)
    (h : OpLe (w • T) L₂) : OpLe (1 + (I * ((w - 1 : ℝ) : ℂ)) • T) (1 + L₂) := by
  have hw0 : 0 < w := by linarith
  have h1 := conjPassiveCol_norm_of_opLe hL₂ h
  apply conjPassiveCol_opLe_of_norm
  refine (norm_add_le _ _).trans (add_le_add cp_norm_one ?_)
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw0] at h1
  exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans h1

/-- The tail of the width range (§14.6): if the conjugated `C⁻¹ = L − i` has norm at most `P`, then
`‖ωT_ω‖ ≤ 2` for `ω ≥ 2P + 2`. -/
theorem conjPassiveCol_tail {L : Matrix κ κ ℝ} (hL : L.IsSymm) (φ : κ → ℝ) (r : ℝ) {P w : ℝ}
    (hP : 0 ≤ P)
    (h : OpLe (Wz φ (r : ℂ) * ((Lc L) - (I * (1 : ℝ)) • (1 : Matrix κ κ ℂ)) * Wz φ (-(r : ℂ))) P)
    (hw : 2 * P + 2 ≤ w) : OpLe (w • conjPassiveCol_T L φ r w) 2 := by
  have hw0 : 0 < w := by linarith
  set A := Wz φ (r : ℂ) * ((Lc L) - (I * (1 : ℝ)) • (1 : Matrix κ κ ℂ)) * Wz φ (-(r : ℂ)) with hA
  set T := conjPassiveCol_T L φ r w with hT
  have hWW : Wz φ (r : ℂ) * Wz φ (-(r : ℂ)) = 1 := by
    have := cp_Wz_neg_mul φ (-(r : ℂ))
    rwa [neg_neg] at this
  have e1 : A * T - (I * ((w - 1 : ℝ) : ℂ)) • T = 1 := by
    have e2 : ((Lc L) - (I * (1 : ℝ)) • (1 : Matrix κ κ ℂ)) * Cw L w =
        1 + (I * ((w - 1 : ℝ) : ℂ)) • Cw L w := by
      have h3 := conjPassiveCol_res_mul hL hw0.ne'
      have h4 : ((Lc L) - (I * (1 : ℝ)) • (1 : Matrix κ κ ℂ)) =
          ((Lc L) - (I * (w : ℂ)) • (1 : Matrix κ κ ℂ)) +
            (I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix κ κ ℂ) := by
        rw [sub_add, ← sub_smul]
        congr 2
        push_cast
        ring
      rw [h4, Matrix.add_mul, h3, smul_mul_assoc, Matrix.one_mul]
    rw [hA, hT, conjPassiveCol_T, ← conjPassiveCol_conj_mul, e2, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hWW, Matrix.mul_smul, Matrix.smul_mul, add_sub_cancel_right]
  have hAn := conjPassiveCol_norm_of_opLe hP h
  have e3 : (I * ((w - 1 : ℝ) : ℂ)) • T = A * T - 1 := by
    rw [← e1]
    abel
  have h5 : (w - 1) * ‖T‖ ≤ P * ‖T‖ + 1 := by
    calc (w - 1) * ‖T‖ = ‖(I * ((w - 1 : ℝ) : ℂ)) • T‖ := by
          rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith)]
      _ ≤ ‖A * T‖ + ‖(1 : Matrix κ κ ℂ)‖ := by
          rw [e3]
          exact norm_sub_le _ _
      _ ≤ P * ‖T‖ + 1 := add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))) cp_norm_one
  apply conjPassiveCol_opLe_of_norm
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw0]
  nlinarith [norm_nonneg T]

omit [DecidableEq κ] in
/-- The Schur test with equal row and column bounds. -/
theorem conjPassiveCol_schur {M : Matrix κ κ ℂ} {P : ℝ} (hrow : ∀ a, ∑ b, ‖M a b‖ ≤ P)
    (hcol : ∀ b, ∑ a, ‖M a b‖ ≤ P) : OpLe M P := by
  intro x
  have h1 : ∀ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ P * ∑ b, ‖M a b‖ * ‖x b‖ ^ 2 := fun a => by
    have h2 : ‖(M *ᵥ x) a‖ ≤ ∑ b, Real.sqrt ‖M a b‖ * (Real.sqrt ‖M a b‖ * ‖x b‖) := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
      rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => Real.sqrt ‖M a b‖)
      (fun b => Real.sqrt ‖M a b‖ * ‖x b‖)
    simp only [mul_pow, Real.sq_sqrt (norm_nonneg _)] at h3
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (h3.trans ?_)
    exact mul_le_mul_of_nonneg_right (hrow a)
      (Finset.sum_nonneg fun b _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨a₀⟩⟩
  · simp
  have hP : 0 ≤ P := (Finset.sum_nonneg fun b _ => norm_nonneg _).trans (hrow a₀)
  calc ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ ∑ a, P * ∑ b, ‖M a b‖ * ‖x b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = P * ∑ b, (∑ a, ‖M a b‖) * ‖x b‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ P * ∑ b, P * ‖x b‖ ^ 2 := by
        gcongr with b _
        exact hcol b
    _ = P ^ 2 * ∑ a, ‖x a‖ ^ 2 := by rw [← Finset.mul_sum]; ring

end Aux

/-! ### Bounded width ranges and the two rates -/

section Rates

/-- (8.18) [eq-B11-11-417] for the conjugated passive matrices: from the cap `L'` at the width `a`
and the rates `±A`, the cap `2` at every width in `[a, Λ₀a]` and every rate up to `c(L', Λ₀)A`. -/
theorem conjPassiveCol_width (L' Λ0 : ℝ) (hL' : 1 ≤ L') (hΛ0 : 1 ≤ Λ0) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (L : Matrix κ κ ℝ)
      (φ : κ → ℝ) (A a lam r : ℝ), L.IsSymm → 0 < A → 0 < a → a ≤ lam → lam ≤ Λ0 * a →
      OpLe (a • conjPassiveCol_T L φ A a) L' → OpLe (a • conjPassiveCol_T L φ (-A) a) L' →
      |r| ≤ c * A → OpLe (lam • conjPassiveCol_T L φ r lam) 2 := by
  obtain ⟨c, hc, h⟩ := warm_widthRatio L' Λ0 hL' hΛ0
  refine ⟨min c 1, lt_min hc one_pos, min_le_right _ _, ?_⟩
  intro κ _ _ L φ A a lam r hL hA ha hal hlu hp hm hr
  have h1 := h κ L φ A a lam (r : ℂ) hL hA ha hal hlu
    (by simpa only [conjPassiveCol_T, Matrix.mul_smul, Matrix.smul_mul] using hp)
    (by simpa only [conjPassiveCol_T, Matrix.mul_smul, Matrix.smul_mul, Complex.ofReal_neg,
      neg_neg] using hm)
    (by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hA.le))
  simpa only [conjPassiveCol_T, Matrix.mul_smul, Matrix.smul_mul] using h1

/-- (14.16) [wa:tworates]: from the cap `L₂` at the rate `r` and the width `λ`, the cap `L₂` at the
rate `10r` and the width `1 ≤ t' ≤ λ`, the crude columns at the rate `10r` and the passive diagonal
`p_{t',x} ≤ C_pass`, the columns of `WC_λW⁻¹` are at most `C_*t'^{−.45}√(Kc_x)`, with
`Kc_x = Im C_xx`. -/
theorem conjPassiveCol_rates (L₂ Cp : ℝ) (hL₂ : 1 ≤ L₂) (hCp : 1 ≤ Cp) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (L : Matrix κ κ ℝ)
      (φ : κ → ℝ) (r t' lam : ℝ), L.IsSymm → 1 ≤ t' → t' ≤ lam →
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → OpLe (lam • conjPassiveCol_T L φ (σ * r) lam) L₂ ∧
        OpLe (t' • conjPassiveCol_T L φ (σ * (10 * r)) t') L₂ ∧
        ∀ x, ∑ z, ‖conjPassiveCol_T L φ (σ * (10 * r)) 1 z x‖ ^ 2 ≤
          2 ^ 2 * (Cw L 1 x x).im) →
      (∀ x, (Cw L t' x x).im ≤ Cp * (Cw L 1 x x).im) →
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ x, ∑ z, ‖conjPassiveCol_T L φ (σ * r) lam z x‖ ^ 2 ≤
        (C * t' ^ (-(0.45 : ℝ))) ^ 2 * (Cw L 1 x x).im := by
  obtain ⟨C, hC, h⟩ := warm_columnGain L₂ 2 Cp hL₂ (by norm_num) hCp
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro κ _ _ L φ r t' lam hL ht' htl hyp hdiag σ hσ x
  have hC1 : 0 < max 1 C := lt_of_lt_of_le one_pos (le_max_left _ _)
  have ht0 : 0 < t' := by linarith
  set w : κ → ℝ := fun x => Real.exp (r * φ x) with hw
  have hD : ∀ (s : ℝ) (M : Matrix κ κ ℂ), Dg w s * M * Dg w (-s) =
      Wz φ ((s * r : ℝ) : ℂ) * M * Wz φ (-((s * r : ℝ) : ℂ)) := fun s M => by
    rw [hw, conjPassiveCol_Dg, conjPassiveCol_Dg]
    congr 2
    push_cast
    ring
  have hDT : ∀ s v : ℝ, Dg w s * Cw L v * Dg w (-s) = conjPassiveCol_T L φ (s * r) v :=
    fun s v => hD s _
  have hDT' : ∀ s v : ℝ, Dg w s * (v • Cw L v) * Dg w (-s) =
      v • conjPassiveCol_T L φ (s * r) v := fun s v => by
    rw [Matrix.mul_smul, Matrix.smul_mul, hDT]
  have h10 : ∀ s : ℝ, 10 * s * r = s * (10 * r) := fun s => by ring
  have hI : 0 ≤ (Cw L 1 x x).im := by
    have h1 := (hyp σ hσ).2.2 x
    have h2 : 0 ≤ ∑ z, ‖conjPassiveCol_T L φ (σ * (10 * r)) 1 z x‖ ^ 2 := by positivity
    linarith
  have h1 := h κ L w t' lam hL (fun x => Real.exp_pos _) ht' htl ?_ hdiag σ
    (by simpa using hσ) x
  · simp only [hDT] at h1
    have h2 : Real.sqrt (∑ z, ‖conjPassiveCol_T L φ (σ * r) lam z x‖ ^ 2) ≤
        max 1 C * t' ^ (-(0.45 : ℝ)) * Real.sqrt (Cw L 1 x x).im := by
      refine h1.trans ?_
      gcongr
      exact le_max_right _ _
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rwa [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hI] at h3
  · intro σ' hσ'
    obtain ⟨a1, a2, a3⟩ := hyp σ' (by simpa using hσ')
    refine ⟨by rw [hDT']; exact a1, by rw [hDT', h10]; exact a2, fun y => ?_⟩
    simp only [hDT, h10]
    have hy : 0 ≤ (Cw L 1 y y).im := by
      have h1 := a3 y
      have h2 : 0 ≤ ∑ z, ‖conjPassiveCol_T L φ (σ' * (10 * r)) 1 z y‖ ^ 2 := by positivity
      linarith
    refine (Real.sqrt_le_sqrt (a3 y)).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

end Rates

/-! ### The conjugated matrices at a state -/

section State

variable {l : ℕ} [NeZero l]

/-- The exponent `(F/(ℓ_sR))^b` of the conjugation of §14.6. -/
def conjPassiveCol_phi (d : RespData l) (b R : ℝ) (F : Site l → ℝ) : Site l → ℝ :=
  fun x => (F x * Real.sqrt d.h / R) ^ b

/-- The conjugation of §14.6 is `W(σa'ζ^b)` for the exponent `(F/(ℓ_sR))^b`. -/
theorem conjPassiveCol_conjW (d : RespData l) (a ζ b R σ : ℝ) (F : Site l → ℝ) :
    conjW d a ζ b R σ F = Wz (conjPassiveCol_phi d b R F) ((σ * (a * ζ ^ b) : ℝ) : ℂ) := by
  unfold conjW expWeight Wz conjPassiveCol_phi
  congr 1
  funext x
  push_cast
  rfl

/-- The conjugation of §14.6 with the opposite sign is `W(−σa'ζ^b)`. -/
theorem conjPassiveCol_conjW_neg (d : RespData l) (a ζ b R σ : ℝ) (F : Site l → ℝ) :
    conjW d a ζ b R (-σ) F = Wz (conjPassiveCol_phi d b R F) (-((σ * (a * ζ ^ b) : ℝ) : ℂ)) := by
  rw [conjPassiveCol_conjW]
  congr 1
  push_cast
  ring

/-- `C = R(H − E − βν)⁻¹R` has the inverse with entries `(H − E − βν)_xz/(β√(y_xy_z))`. -/
theorem conjPassiveCol_Cinv (d : RespData l) {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    d.C * d.C⁻¹ = 1 ∧ d.C⁻¹ * d.C = 1 ∧ ∀ x z, d.C⁻¹ x z =
      ((d.β * Real.sqrt (d.y x) * Real.sqrt (d.y z) : ℝ) : ℂ)⁻¹ * fieldPencil H E d.β d.ν x z := by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hs : ∀ a, (Real.sqrt (d.y a) : ℂ) ≠ 0 := fun a => by
    exact_mod_cast (Real.sqrt_pos.2 (hy a)).ne'
  have hβ' : (d.β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  set A := fieldPencil H E d.β d.ν with hA
  set X : Matrix (Site l) (Site l) ℂ := of fun x z =>
    ((d.β * Real.sqrt (d.y x) * Real.sqrt (d.y z) : ℝ) : ℂ)⁻¹ * A x z with hX
  have hXC : X * d.C = 1 := by
    have hAG : A * d.G = 1 := by rw [hG]; exact mul_nonsing_inv _ hν.1
    ext x z
    have e : (X * d.C) x z = (Real.sqrt (d.y x) : ℂ)⁻¹ * (Real.sqrt (d.y z) : ℂ) *
        (A * d.G) x z := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [hX, RespData.C, of_apply]
      have := hs w
      have := hs x
      push_cast
      field_simp
    rw [e, hAG]
    by_cases h : x = z
    · subst h
      simp [hs x]
    · simp [h]
  have hinv : d.C⁻¹ = X := Matrix.inv_eq_left_inv hXC
  refine ⟨?_, by rw [hinv]; exact hXC, fun x z => by rw [hinv, hX, of_apply]⟩
  rw [hinv]
  exact mul_eq_one_comm.1 hXC

/-- At a positive solution `C⁻¹ = L − i` for the real symmetric `L = Re C⁻¹`. -/
theorem conjPassiveCol_lap (d : RespData l) (hd : RootState d) :
    (realL d).IsSymm ∧
      d.C⁻¹ = (realL d).map (fun r => (r : ℂ)) - (Complex.I * (1 : ℝ)) • (1 : Matrix _ _ ℂ) := by
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  obtain ⟨-, -, hC⟩ := conjPassiveCol_Cinv d hβ hν hG
  have hHs : ∀ x z, H z x = H x z := fun x z => by
    have h1 := hH.1.apply x z
    rw [← h1, Complex.star_def, Complex.conj_eq_iff_im.2 (hH.2 z x)]
  have hP : ∀ x z, fieldPencil H E d.β d.ν z x = fieldPencil H E d.β d.ν x z := fun x z => by
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, hHs x z]
    by_cases h : x = z
    · subst h
      rfl
    · simp [h, Ne.symm h]
  refine ⟨Matrix.IsSymm.ext fun x z => ?_, ?_⟩
  · simp only [realL, of_apply, hC, hP z x]
    congr 3
    push_cast
    ring
  · ext x z
    simp only [Matrix.sub_apply, Matrix.map_apply, realL, of_apply, Matrix.smul_apply, smul_eq_mul]
    have hy : 0 < d.y x := hν.2.2 x
    refine Complex.ext ?_ ?_
    · by_cases h : x = z
      · subst h
        simp
      · simp [h]
    · by_cases h : x = z
      · subst h
        rw [hC, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
        have e : (fieldPencil H E d.β d.ν x x).im = -(d.β * d.y x) := by
          simp [fieldPencil, hH.2 x x, RespData.y]
        rw [e, mul_assoc, Real.mul_self_sqrt hy.le]
        have : d.β * d.y x ≠ 0 := by positivity
        simp
        field_simp
      · rw [hC, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
        have e : (fieldPencil H E d.β d.ν x z).im = 0 := by
          simp [fieldPencil, hH.2 x z, h]
        rw [e]
        simp [h]

/-- At a positive solution `C_ω = (L − iω)⁻¹` for `L = Re C⁻¹`, and `C = C₁`. -/
theorem conjPassiveCol_passive (d : RespData l) (hd : RootState d) :
    (∀ w : ℝ, passiveC d.C w = Cw (realL d) w) ∧ d.C = Cw (realL d) 1 := by
  obtain ⟨hL, hinv⟩ := conjPassiveCol_lap d hd
  have h1 : ∀ w : ℝ, passiveC d.C w = Cw (realL d) w := fun w => by
    unfold passiveC Cw
    rw [hinv, sub_sub, ← add_smul]
    congr 3
    push_cast
    ring
  refine ⟨h1, ?_⟩
  obtain ⟨hβ, -, H, E, -, hν, hG⟩ := hd
  obtain ⟨h2, h3, -⟩ := conjPassiveCol_Cinv d hβ hν hG
  rw [← h1 1]
  unfold passiveC
  rw [sub_self, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
  exact (Matrix.inv_eq_left_inv h2).symm

/-- The conjugated passive matrix of §14.6 at a positive solution. -/
theorem conjPassiveCol_T_eq (d : RespData l) (hd : RootState d) (a ζ b R σ w : ℝ)
    (F : Site l → ℝ) :
    conjW d a ζ b R σ F * passiveC d.C w * conjW d a ζ b R (-σ) F =
      conjPassiveCol_T (realL d) (conjPassiveCol_phi d b R F) (σ * (a * ζ ^ b)) w := by
  rw [conjPassiveCol_conjW, conjPassiveCol_conjW_neg, (conjPassiveCol_passive d hd).1]
  rfl

/-- The diagonal of `Im C` and the columns of `C` at a positive solution: `Im C_xx = Kc_x`. -/
theorem conjPassiveCol_im_diag (d : RespData l) (hd : RootState d) (x : Site l) :
    (Cw (realL d) 1 x x).im = d.m * d.mass x ∧ 0 < d.m * d.mass x ∧
      ∀ z, ‖d.C z x‖ ^ 2 = d.m * d.mass x * d.P x z := by
  have hsym := (conjPassiveCol_lap d hd).1
  have hC := (conjPassiveCol_passive d hd).2
  obtain ⟨-, -, -, -, hmass, -⟩ := field_markov d hd
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  have hKc : ∀ a, 0 < d.m * d.mass a := fun a => mul_pos hm (hmass a)
  refine ⟨?_, hKc x, fun z => ?_⟩
  · rw [← hC]
    have hGa : d.G x x = d.ν x := by rw [hG]; exact (hν.2.1 x).symm
    have hy : 0 < d.y x := hν.2.2 x
    have e : d.C x x = ((d.β * d.y x : ℝ) : ℂ) * d.ν x := by
      simp only [RespData.C, of_apply, hGa]
      have hsq : (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hy.le]
      push_cast
      linear_combination (d.β : ℂ) * d.ν x * hsq
    rw [e, Complex.im_ofReal_mul]
    change d.β * d.y x * d.y x = _
    simp only [RespData.mass, RespData.h]
    field_simp
  · have hs : d.C z x = d.C x z := by
      rw [hC]
      exact congrFun (congrFun (conjPassiveCol_Cw_symm hsym 1) x) z
    rw [hs, RespData.P, RespData.D]
    have := (hmass z).ne'
    have := (hmass x).ne'
    have := hm.ne'
    field_simp

/-! ### The column constant from the row test -/

omit [NeZero l] in
/-- `|u^b − v^b| ≤ |u − v|^b` for `u, v ≥ 0` and `0 < b ≤ 1`. -/
private theorem cp_rpow_sub {u v b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 < b) (hb1 : b ≤ 1) :
    |u ^ b - v ^ b| ≤ |u - v| ^ b := by
  wlog h : v ≤ u generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact this hv hu (le_of_not_ge h)
  have h1 : u ^ b ≤ v ^ b + (u - v) ^ b := by
    have := Real.rpow_add_le_add_rpow hv (sub_nonneg.2 h) hb.le hb1
    rwa [add_sub_cancel] at this
  rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hv h hb.le)), abs_of_nonneg (sub_nonneg.2 h)]
  linarith

/-- The exponent of the conjugation of §14.6 for a 1-Lipschitz `F ≥ 0` changes by at most
`r_xz^b`. -/
theorem conjPassiveCol_phi_lip (d : RespData l) {b R : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hR : 0 < R)
    {F : Site l → ℝ} (hF : LipOne F) (x z : Site l) :
    |conjPassiveCol_phi d b R F x - conjPassiveCol_phi d b R F z| ≤ rDist d R x z ^ b := by
  have hs := Real.sqrt_nonneg d.h
  refine (cp_rpow_sub (div_nonneg (mul_nonneg (hF.1 x) hs) hR.le)
    (div_nonneg (mul_nonneg (hF.1 z) hs) hR.le) hb hb1).trans ?_
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hb.le
  rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_nonneg hs, abs_of_pos hR, rDist, RespData.rho]
  gcongr
  exact hF.2 x z

/-- The constant `A₀ = 2` of the crude column bound of §14.6, from the normalized row test of
§14.5 at ratio one: `‖WCW⁻¹e_x‖ ≤ 2√(Kc_x)` for every rate up to `τδ^bζ^b/(2(1 + τ))`. -/
theorem conjPassiveCol_row (d : RespData l) (hd : RootState d) {δ ζ b τ R r : ℝ} (hδ : 0 < δ)
    (hζ : 0 < ζ) (hb : 0 < b) (hb1 : b ≤ 1) (hτ : 0 < τ) (hR : 0 < R)
    (hrow : ∀ x, ∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z ≤ 1)
    {F : Site l → ℝ} (hF : LipOne F)
    (hr : |r| ≤ τ * δ ^ b / (2 * (1 + τ)) * ζ ^ b) (x : Site l) :
    ∑ z, ‖conjPassiveCol_T (realL d) (conjPassiveCol_phi d b R F) r 1 z x‖ ^ 2 ≤
      2 ^ 2 * (d.m * d.mass x) := by
  obtain ⟨hP0, hP1, -⟩ := field_markov d hd
  obtain ⟨-, hK, hcol⟩ := conjPassiveCol_im_diag d hd x
  have hC := (conjPassiveCol_passive d hd).2
  set q : ℝ := 1 / (2 * (1 + τ)) with hq
  have hq0 : 0 < q := by positivity
  have hρ : ∀ z, 0 ≤ rDist d R x z := fun z =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hR.le
  set s : Site l → ℝ := fun z => (δ * ζ * rDist d R x z) ^ b with hs
  have hs0 : ∀ z, 0 ≤ s z := fun z =>
    Real.rpow_nonneg (mul_nonneg (mul_nonneg hδ.le hζ.le) (hρ z)) _
  -- the entries
  have hent : ∀ z, ‖conjPassiveCol_T (realL d) (conjPassiveCol_phi d b R F) r 1 z x‖ ^ 2 ≤
      d.m * d.mass x * (d.P x z * Real.exp (2 * τ * s z * q)) := fun z => by
    unfold conjPassiveCol_T
    rw [conjPassiveCol_conj_norm, ← hC, mul_pow, hcol z, ← Real.exp_natCast_mul]
    have h1 : r * (conjPassiveCol_phi d b R F z - conjPassiveCol_phi d b R F x) ≤
        |r| * rDist d R x z ^ b := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (conjPassiveCol_phi_lip d hb hb1 hR hF x z) (abs_nonneg _)
    have h2 : |r| * rDist d R x z ^ b ≤ τ * s z * q := by
      calc |r| * rDist d R x z ^ b ≤ τ * δ ^ b / (2 * (1 + τ)) * ζ ^ b * rDist d R x z ^ b :=
            mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (hρ z) _)
        _ = τ * s z * q := by
            rw [hs, hq]
            simp only
            rw [Real.mul_rpow (mul_nonneg hδ.le hζ.le) (hρ z), Real.mul_rpow hδ.le hζ.le]
            ring
    have h3 : Real.exp (((2 : ℕ) : ℝ) *
        (r * (conjPassiveCol_phi d b R F z - conjPassiveCol_phi d b R F x))) ≤
        Real.exp (2 * τ * s z * q) := by
      apply Real.exp_le_exp.2
      push_cast
      linarith
    calc _ ≤ Real.exp (2 * τ * s z * q) * (d.m * d.mass x * d.P x z) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg hK.le (hP0 x z))
      _ = _ := by ring
  -- the exponential moment of the row
  have hmom : ∑ z, d.P x z * Real.exp (2 * τ * s z) ≤ Real.exp (2 * τ) + 1 := by
    have h1 : ∀ z, d.P x z * Real.exp (2 * τ * s z) ≤ d.P x z * Real.exp (2 * τ) +
        rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z := fun z => by
      have hu : 0 ≤ δ * ζ * rDist d R x z := mul_nonneg (mul_nonneg hδ.le hζ.le) (hρ z)
      have hw : rowWt δ ζ b τ (rDist d R x z) ^ 2 =
          ((δ * ζ * rDist d R x z) ^ (400 : ℕ)) ^ 2 * Real.exp (2 * τ * s z) := by
        unfold rowWt rowH
        rw [mul_pow, ← Real.exp_mul, ← Real.exp_natCast_mul]
        congr 2
        push_cast
        ring
      rcases le_total (δ * ζ * rDist d R x z) 1 with h | h
      · have h2 : s z ≤ 1 := Real.rpow_le_one hu h hb.le
        have h3 : Real.exp (2 * τ * s z) ≤ Real.exp (2 * τ) := by
          apply Real.exp_le_exp.2
          nlinarith
        have := mul_le_mul_of_nonneg_left h3 (hP0 x z)
        have h4 : 0 ≤ rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z :=
          mul_nonneg (sq_nonneg _) (hP0 x z)
        linarith
      · have h2 : 1 ≤ ((δ * ζ * rDist d R x z) ^ (400 : ℕ)) ^ 2 :=
          one_le_pow₀ (one_le_pow₀ h)
        have h3 : Real.exp (2 * τ * s z) ≤ rowWt δ ζ b τ (rDist d R x z) ^ 2 := by
          rw [hw]
          exact le_mul_of_one_le_left (Real.exp_pos _).le h2
        have := mul_le_mul_of_nonneg_right h3 (hP0 x z)
        have h4 : 0 ≤ d.P x z * Real.exp (2 * τ) := mul_nonneg (hP0 x z) (Real.exp_pos _).le
        linarith
    calc _ ≤ ∑ z, (d.P x z * Real.exp (2 * τ) + rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z) :=
          Finset.sum_le_sum fun z _ => h1 z
      _ ≤ Real.exp (2 * τ) + 1 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hP1 x, one_mul]
          linarith [hrow x]
  -- Hölder's inequality for the probability `𝒫_x`
  have hJ : (∑ z, d.P x z * Real.exp (2 * τ * s z * q)) ^ (1 / q) ≤ Real.exp (2 * τ) + 1 := by
    have hq1 : 1 ≤ 1 / q := by
      rw [hq, one_div_one_div]
      linarith
    have h := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun z => d.P x z)
      (fun z => Real.exp (2 * τ * s z * q)) (fun z _ => hP0 x z) (hP1 x)
      (fun z _ => (Real.exp_pos _).le) hq1
    refine h.trans (le_trans (le_of_eq ?_) hmom)
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Real.exp_mul]
    congr 2
    field_simp
  have hS0 : 0 ≤ ∑ z, d.P x z * Real.exp (2 * τ * s z * q) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hP0 x z) (Real.exp_pos _).le
  have hS : ∑ z, d.P x z * Real.exp (2 * τ * s z * q) ≤ 2 ^ 2 := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) hJ hq0.le
    rw [← Real.rpow_mul hS0, one_div_mul_cancel hq0.ne', Real.rpow_one] at h1
    have h2 : Real.exp (2 * τ) + 1 ≤ Real.exp (2 * τ + 1) := by
      have h3 : 1 ≤ Real.exp (2 * τ) := Real.one_le_exp (by positivity)
      have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_add]
      nlinarith
    have h3 : (Real.exp (2 * τ) + 1) ^ q ≤ Real.exp 1 := by
      refine (Real.rpow_le_rpow (by positivity) h2 hq0.le).trans ?_
      rw [← Real.exp_mul]
      apply Real.exp_le_exp.2
      rw [hq, mul_one_div, div_le_one (by positivity)]
      linarith
    have h4 := Real.exp_one_lt_three
    linarith
  calc _ ≤ ∑ z, d.m * d.mass x * (d.P x z * Real.exp (2 * τ * s z * q)) :=
        Finset.sum_le_sum fun z _ => hent z
    _ = d.m * d.mass x * ∑ z, d.P x z * Real.exp (2 * τ * s z * q) := by rw [Finset.mul_sum]
    _ ≤ d.m * d.mass x * 2 ^ 2 := mul_le_mul_of_nonneg_left hS hK.le
    _ = _ := by ring

/-! ### The fourth norms (14.17) [wa:pass4] -/

/-- `x ↦ 𝔟^e` passes every constant: for `A` and `e > 0` there is `𝔟₀ ≥ 1` with `A ≤ 𝔟^e` for
`𝔟 ≥ 𝔟₀`. -/
theorem conjPassiveCol_large (A e : ℝ) (he : 0 < e) :
    ∃ 𝔟₀ : ℝ, 1 ≤ 𝔟₀ ∧ ∀ 𝔟 : ℝ, 𝔟₀ ≤ 𝔟 → A ≤ 𝔟 ^ e := by
  refine ⟨max 1 (max A 0 ^ (1 / e)), le_max_left _ _, fun 𝔟 h𝔟 => ?_⟩
  have hA : 0 ≤ max A 0 := le_max_right _ _
  calc A ≤ max A 0 := le_max_left _ _
    _ = (max A 0 ^ (1 / e)) ^ e := by
        rw [← Real.rpow_mul hA, one_div_mul_cancel he.ne', Real.rpow_one]
    _ ≤ 𝔟 ^ e := Real.rpow_le_rpow (Real.rpow_nonneg hA _) ((le_max_right _ _).trans h𝔟) he.le

/-- The first range of (14.17) [wa:pass4]: `T_ω = T(1 + i(ω − 1)T_ω)` carries the `2 → 4,c` bound
of `T = T₁` to every width with the factor `1 + L₂`. -/
theorem conjPassiveCol_four_near {L : Matrix (Site l) (Site l) ℝ} (hL : L.IsSymm)
    (φ : Site l → ℝ) {c : Site l → ℝ} {r w t₁ L₂ : ℝ} (hw : 1 ≤ w) (hL₂ : 0 ≤ L₂) (ht₁ : 0 ≤ t₁)
    (hcap : OpLe (w • conjPassiveCol_T L φ r w) L₂)
    (h1 : ∀ v : Site l → ℂ, wNorm 4 c (conjPassiveCol_T L φ r 1 *ᵥ v) ≤
      t₁ * Real.sqrt (∑ x, ‖v x‖ ^ 2)) (v : Site l → ℂ) :
    wNorm 4 c (conjPassiveCol_T L φ r w *ᵥ v) ≤
      t₁ * (1 + L₂) * Real.sqrt (∑ x, ‖v x‖ ^ 2) := by
  set T := conjPassiveCol_T L φ r w with hT
  have e : T = conjPassiveCol_T L φ r 1 *
      (1 + (Complex.I * ((w - 1 : ℝ) : ℂ)) • T) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    exact conjPassiveCol_T_resolvent' hL φ r (by linarith) one_ne_zero
  have h2 := cp_one_add hw hL₂ hcap v
  rw [e, ← mulVec_mulVec]
  refine (h1 _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ht₁
  refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]

/-- The second range of (14.17) [wa:pass4]: rows at most `B√c_x` and the norm `s` interpolate to
the `2 → 4,c` norm `√(Bs)`. -/
theorem conjPassiveCol_four_interp {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    {M : Matrix (Site l) (Site l) ℂ} {B s : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hrow : ∀ x, ∑ z, ‖M x z‖ ^ 2 ≤ B ^ 2 * c x) (hM : OpLe M s) (v : Site l → ℂ) :
    wNorm 4 c (M *ᵥ v) ≤ Real.sqrt (B * s) * Real.sqrt (∑ x, ‖v x‖ ^ 2) := by
  set V := ∑ x, ‖v x‖ ^ 2 with hV
  have hV0 : 0 ≤ V := by positivity
  have h1 : ∀ x, ‖(M *ᵥ v) x‖ ^ 2 ≤ B ^ 2 * c x * V := fun x => by
    have h2 : ‖(M *ᵥ v) x‖ ≤ ∑ z, ‖M x z‖ * ‖v z‖ :=
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ => norm_mul _ _))
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right (hrow x) hV0))
  have h4 : wNorm 4 c (M *ᵥ v) ^ 4 ≤ (Real.sqrt (B * s) * Real.sqrt V) ^ 4 := by
    rw [Return.transferSquares_w4_pow c hc]
    calc ∑ a, ‖(M *ᵥ v) a‖ ^ 4 / c a ≤ ∑ a, B ^ 2 * V * ‖(M *ᵥ v) a‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [div_le_iff₀ (hc a)]
          calc ‖(M *ᵥ v) a‖ ^ 4 = ‖(M *ᵥ v) a‖ ^ 2 * ‖(M *ᵥ v) a‖ ^ 2 := by ring
            _ ≤ B ^ 2 * c a * V * ‖(M *ᵥ v) a‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (h1 a) (sq_nonneg _)
            _ = _ := by ring
      _ = B ^ 2 * V * ∑ a, ‖(M *ᵥ v) a‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ B ^ 2 * V * (s ^ 2 * V) := mul_le_mul_of_nonneg_left (hM v) (by positivity)
      _ = (Real.sqrt (B * s) * Real.sqrt V) ^ 4 := by
          rw [mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul,
            Real.sq_sqrt (mul_nonneg hB hs), Real.sq_sqrt hV0]
          ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4

/-- The second bound of (14.17) [wa:pass4]: `T_ωe_x = Te_x + i(ω − 1)T_ωTe_x`. -/
theorem conjPassiveCol_four_col {L : Matrix (Site l) (Site l) ℝ} (hL : L.IsSymm)
    (φ : Site l → ℝ) {c : Site l → ℝ} (hc : ∀ x, 0 < c x) {r w X t₂ A₀ : ℝ} (hw : 1 ≤ w)
    (hX : 0 ≤ X) (hA₀ : 0 ≤ A₀)
    (h1 : ∀ v : Site l → ℂ, wNorm 4 c (conjPassiveCol_T L φ r w *ᵥ v) ≤
      X * Real.sqrt (∑ x, ‖v x‖ ^ 2)) (x : Site l) {k : ℝ}
    (h2 : ∑ z, ‖conjPassiveCol_T L φ r 1 z x‖ ^ 2 ≤ A₀ ^ 2 * k)
    (h3 : wNorm 4 c (fun z => conjPassiveCol_T L φ r 1 z x) ≤ t₂ * Real.sqrt k) :
    wNorm 4 c (fun z => conjPassiveCol_T L φ r w z x) ≤
      (t₂ + (w - 1) * X * A₀) * Real.sqrt k := by
  set T := conjPassiveCol_T L φ r w with hT
  set T₁ := conjPassiveCol_T L φ r 1 with hT₁
  have e : (fun z => T z x) = (fun z => T₁ z x) +
      (Complex.I * ((w - 1 : ℝ) : ℂ)) • (T *ᵥ fun z => T₁ z x) := by
    have h := conjPassiveCol_T_resolvent hL φ r (s := w) (t := 1) (by linarith) one_ne_zero
    funext z
    have h' := congrFun (congrFun h z) x
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply] at h'
    simp only [Pi.add_apply, Pi.smul_apply, mulVec, dotProduct]
    exact h'
  rw [e]
  refine (Return.transferSquares_w4_add c hc _ _).trans ?_
  rw [Return.transferSquares_w4_smul c hc, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith), add_mul]
  refine add_le_add h3 ?_
  have h4 : Real.sqrt (∑ z, ‖T₁ z x‖ ^ 2) ≤ A₀ * Real.sqrt k := by
    refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hA₀]
  calc (w - 1) * wNorm 4 c (T *ᵥ fun z => T₁ z x) ≤ (w - 1) * (X * (A₀ * Real.sqrt k)) := by
        refine mul_le_mul_of_nonneg_left ((h1 _).trans ?_) (by linarith)
        exact mul_le_mul_of_nonneg_left h4 hX
    _ = _ := by ring

/-- (14.17) [wa:pass4] at a state, with the constant one: for `𝔟 ≥ 𝔟₀(L₂, C_pass)`, from the cap
`L₂` at the width `ω` and the rate `r`, the columns of `WCW⁻¹` at the rates `r` and `10r`, the
fourth norms (14.15) [wa:active] of `WCW⁻¹`, the passive diagonal and, for `ω > 𝔟^θ`, the cap `L₂`
at the rate `10r` and one width `t'` with `𝔟^θ/2 ≤ t' ≤ ω`. -/
theorem conjPassiveCol_pass4 (L₂ Cp : ℝ) (hL₂ : 1 ≤ L₂) (hCp : 1 ≤ Cp) :
    ∃ 𝔟₀ : ℝ, 1 ≤ 𝔟₀ ∧ ∀ 𝔟 : ℝ, 𝔟₀ ≤ 𝔟 → ∀ (l : ℕ) [NeZero l] (d : RespData l), RootState d →
      ∀ (φ : Site l → ℝ) (r w : ℝ), 1 ≤ w → PassiveDiagLine d Cp →
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → OpLe (w • conjPassiveCol_T (realL d) φ (σ * r) w) L₂ ∧
        ∀ x, ∑ z, ‖conjPassiveCol_T (realL d) φ (σ * r) 1 z x‖ ^ 2 ≤ 2 ^ 2 * (d.m * d.mass x) ∧
          ∑ z, ‖conjPassiveCol_T (realL d) φ (σ * (10 * r)) 1 z x‖ ^ 2 ≤
            2 ^ 2 * (d.m * d.mass x)) →
      (∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) ∧
        (∀ v : Site l → ℂ, wNorm 4 d.mass (conjPassiveCol_T (realL d) φ r 1 *ᵥ v) ≤
          t₁ * Real.sqrt (∑ x, ‖v x‖ ^ 2)) ∧
        ∀ x, wNorm 4 d.mass (fun z => conjPassiveCol_T (realL d) φ r 1 z x) ≤
          t₂ * Real.sqrt (d.m * d.mass x)) →
      (𝔟 ^ (1e-16 : ℝ) < w → ∃ t' : ℝ, 1 ≤ t' ∧ 𝔟 ^ (1e-16 : ℝ) / 2 ≤ t' ∧ t' ≤ w ∧
        ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
          OpLe (t' • conjPassiveCol_T (realL d) φ (σ * (10 * r)) t') L₂) →
      (∀ v : Site l → ℂ, wNorm 4 d.mass (conjPassiveCol_T (realL d) φ r w *ᵥ v) ≤
        d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 10 ^ 8)) / Real.sqrt w *
          Real.sqrt (∑ x, ‖v x‖ ^ 2)) ∧
      ∀ x, wNorm 4 d.mass (fun z => conjPassiveCol_T (realL d) φ r w z x) ≤
        d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 10 ^ 8)) * Real.sqrt (w * d.m * d.mass x) := by
  obtain ⟨C, hC1, hrates⟩ := conjPassiveCol_rates L₂ Cp hL₂ hCp
  obtain ⟨𝔟₁, h𝔟₁, hb1⟩ := conjPassiveCol_large (3 * (1 + L₂)) 1.9e-15 (by norm_num)
  obtain ⟨𝔟₂, -, hb2⟩ := conjPassiveCol_large (3 * (2 * Real.sqrt (C * L₂))) 2.1e-17
    (by norm_num)
  refine ⟨max 𝔟₁ 𝔟₂, h𝔟₁.trans (le_max_left _ _), ?_⟩
  intro 𝔟 h𝔟 l _ d hd φ r w hw hdiag hcap hact hfar
  have h1 := hb1 𝔟 ((le_max_left _ _).trans h𝔟)
  have h2 := hb2 𝔟 ((le_max_right _ _).trans h𝔟)
  have hb : 1 ≤ 𝔟 := h𝔟₁.trans ((le_max_left _ _).trans h𝔟)
  have hb0 : 0 < 𝔟 := by linarith
  have hw0 : 0 < w := by linarith
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.2 hw0
  obtain ⟨t₁, t₂, hsum, ha1, ha2⟩ := hact
  have hsym := (conjPassiveCol_lap d hd).1
  obtain ⟨-, -, -, -, hmass, -⟩ := field_markov d hd
  have hm : 0 < d.m := hd.2.1
  have hI := fun x => conjPassiveCol_im_diag d hd x
  have hL₂0 : 0 ≤ L₂ := by linarith
  set K4 := d.m ^ (1 / 4 : ℝ) with hK4
  have hK40 : 0 < K4 := Real.rpow_pos_of_pos hm _
  -- the two bounds of (14.15) are nonnegative
  obtain ⟨x₀⟩ : Nonempty (Site l) := inferInstance
  have ht₁ : 0 ≤ t₁ := by
    have h := (Return.transferSquares_w4_nonneg d.mass hmass _).trans
      (ha1 (Pi.single x₀ 1))
    have e : ∑ x, ‖(Pi.single x₀ 1 : Site l → ℂ) x‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single x₀]
      · simp
      · intro y _ hy
        simp [hy]
      · simp
    rwa [e, Real.sqrt_one, mul_one] at h
  have ht₂ : 0 ≤ t₂ := by
    have h := (Return.transferSquares_w4_nonneg d.mass hmass _).trans (ha2 x₀)
    exact nonneg_of_mul_nonneg_left h (Real.sqrt_pos.2 (hI x₀).2.1)
  have hd1 : dExp / 50000 = 2e-15 := by norm_num [dExp]
  have hd2 : dExp / 10 ^ 8 = 1e-18 := by norm_num [dExp]
  rw [hd1] at hsum
  rw [hd2]
  set Y := K4 * 𝔟 ^ (-(1e-18 : ℝ)) with hY
  have hY0 : 0 < Y := mul_pos hK40 (Real.rpow_pos_of_pos hb0 _)
  -- the first bound with a third of the constant
  have hfirst : ∀ v : Site l → ℂ, wNorm 4 d.mass (conjPassiveCol_T (realL d) φ r w *ᵥ v) ≤
      Y / 3 / Real.sqrt w * Real.sqrt (∑ x, ‖v x‖ ^ 2) := by
    have hcap1 : OpLe (w • conjPassiveCol_T (realL d) φ r w) L₂ := by
      have := (hcap 1 (Or.inl rfl)).1
      rwa [one_mul] at this
    rcases le_or_gt w (𝔟 ^ (1e-16 : ℝ)) with hwθ | hwθ
    · intro v
      refine (conjPassiveCol_four_near hsym φ hw hL₂0 ht₁ hcap1 ha1 v).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [le_div_iff₀ hsw]
      have hsw2 : Real.sqrt w ≤ 𝔟 ^ (5e-17 : ℝ) := by
        refine (Real.sqrt_le_sqrt hwθ).trans (le_of_eq ?_)
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hb0.le]
        norm_num
      have h3 : t₁ ≤ K4 * 𝔟 ^ (-(2e-15 : ℝ)) := by linarith
      have h4 : 𝔟 ^ (1.9e-15 : ℝ) * (𝔟 ^ (-(2e-15 : ℝ)) * 𝔟 ^ (5e-17 : ℝ)) ≤
          𝔟 ^ (-(1e-18 : ℝ)) := by
        rw [← Real.rpow_add hb0, ← Real.rpow_add hb0]
        exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
      have hp1 : 0 ≤ 𝔟 ^ (-(2e-15 : ℝ)) * 𝔟 ^ (5e-17 : ℝ) := by positivity
      calc t₁ * (1 + L₂) * Real.sqrt w
          ≤ K4 * 𝔟 ^ (-(2e-15 : ℝ)) * (1 + L₂) * 𝔟 ^ (5e-17 : ℝ) := by gcongr
        _ = K4 / 3 * (3 * (1 + L₂) * (𝔟 ^ (-(2e-15 : ℝ)) * 𝔟 ^ (5e-17 : ℝ))) := by ring
        _ ≤ K4 / 3 * (𝔟 ^ (1.9e-15 : ℝ) * (𝔟 ^ (-(2e-15 : ℝ)) * 𝔟 ^ (5e-17 : ℝ))) := by gcongr
        _ ≤ K4 / 3 * 𝔟 ^ (-(1e-18 : ℝ)) := by gcongr
        _ = Y / 3 := by rw [hY]; ring
    · obtain ⟨t', ht'1, ht'θ, ht'w, hcap'⟩ := hfar hwθ
      have ht'0 : 0 < t' := by linarith
      have hcol := hrates (Site l) (realL d) φ r t' w hsym ht'1 ht'w
        (fun σ hσ => ⟨(hcap σ hσ).1, hcap' σ hσ, fun x => by
          rw [(hI x).1]
          exact ((hcap σ hσ).2 x).2⟩)
        (fun x => by
          rw [(hI x).1]
          have h3 := hdiag t' ht'1 x
          rw [div_le_iff₀ (hI x).2.1] at h3
          refine le_trans (le_of_eq ?_) h3
          rw [passiveN, (conjPassiveCol_passive d hd).1]
          simp only [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul]
          rw [Complex.star_def, Complex.sub_conj]
          field_simp
          simp) (-1) (Or.inr rfl)
      set B := C * t' ^ (-(0.45 : ℝ)) * Real.sqrt d.m with hB
      have hB0 : 0 ≤ B := by positivity
      have hrow : ∀ x, ∑ z, ‖conjPassiveCol_T (realL d) φ r w x z‖ ^ 2 ≤ B ^ 2 * d.mass x := by
        intro x
        have h3 := hcol x
        rw [(hI x).1] at h3
        have e : ∀ z, ‖conjPassiveCol_T (realL d) φ r w x z‖ =
            ‖conjPassiveCol_T (realL d) φ (-1 * r) w z x‖ := fun z => by
          rw [conjPassiveCol_T_row hsym, neg_one_mul]
        simp only [e]
        refine h3.trans (le_of_eq ?_)
        rw [hB, mul_pow _ (Real.sqrt d.m), Real.sq_sqrt hm.le]
        ring
      have hop : OpLe (conjPassiveCol_T (realL d) φ r w) (L₂ / w) := by
        intro v
        have h3 := hcap1 v
        have e : ∑ a, ‖((w • conjPassiveCol_T (realL d) φ r w) *ᵥ v) a‖ ^ 2 =
            w ^ 2 * ∑ a, ‖(conjPassiveCol_T (realL d) φ r w *ᵥ v) a‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [smul_mulVec, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        rw [e] at h3
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      intro v
      refine (conjPassiveCol_four_interp hmass hB0 (by positivity) hrow hop v).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [le_div_iff₀ hsw, ← Real.sqrt_mul (by positivity)]
      have e1 : B * (L₂ / w) * w = C * L₂ * (t' ^ (-(0.45 : ℝ)) * Real.sqrt d.m) := by
        rw [hB]
        field_simp
      have e2 : Real.sqrt (t' ^ (-(0.45 : ℝ)) * Real.sqrt d.m) = t' ^ (-(0.225 : ℝ)) * K4 := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          Real.sqrt_eq_rpow, ← Real.rpow_mul ht'0.le, ← Real.rpow_mul hm.le, hK4]
        norm_num
      rw [e1, Real.sqrt_mul (by positivity), e2]
      have h3 : t' ^ (-(0.225 : ℝ)) ≤ 2 * 𝔟 ^ (-(2.25e-17 : ℝ)) := by
        have hθ0 : 0 < 𝔟 ^ (1e-16 : ℝ) / 2 := by positivity
        refine (Real.rpow_le_rpow_of_nonpos hθ0 ht'θ (by norm_num)).trans ?_
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hb0.le,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
        have h5 : (2 : ℝ) ^ (0.225 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (0.225 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one _
        have e3 : (1e-16 : ℝ) * -(0.225 : ℝ) = -(2.25e-17 : ℝ) := by norm_num
        rw [e3]
        gcongr
      have h4 : 𝔟 ^ (2.1e-17 : ℝ) * 𝔟 ^ (-(2.25e-17 : ℝ)) ≤ 𝔟 ^ (-(1e-18 : ℝ)) := by
        rw [← Real.rpow_add hb0]
        exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
      calc Real.sqrt (C * L₂) * (t' ^ (-(0.225 : ℝ)) * K4)
          ≤ Real.sqrt (C * L₂) * (2 * 𝔟 ^ (-(2.25e-17 : ℝ)) * K4) := by gcongr
        _ = K4 / 3 * (3 * (2 * Real.sqrt (C * L₂)) * 𝔟 ^ (-(2.25e-17 : ℝ))) := by ring
        _ ≤ K4 / 3 * (𝔟 ^ (2.1e-17 : ℝ) * 𝔟 ^ (-(2.25e-17 : ℝ))) := by gcongr
        _ ≤ K4 / 3 * 𝔟 ^ (-(1e-18 : ℝ)) := by gcongr
        _ = Y / 3 := by rw [hY]; ring
  refine ⟨fun v => (hfirst v).trans ?_, fun x => ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    gcongr
    linarith
  · have hk := (hI x).2.1
    have h3 := conjPassiveCol_four_col hsym φ hmass hw
      (X := Y / 3 / Real.sqrt w) (A₀ := 2) (t₂ := t₂) (r := r) (by positivity) (by norm_num)
      hfirst x (by
        have := ((hcap 1 (Or.inl rfl)).2 x).1
        rwa [one_mul] at this) (ha2 x)
    refine h3.trans ?_
    rw [mul_assoc w, Real.sqrt_mul hw0.le, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h4 : t₂ ≤ Y / 3 * Real.sqrt w := by
      have h5 : t₂ ≤ K4 * 𝔟 ^ (-(2e-15 : ℝ)) := by linarith
      have h6 : 𝔟 ^ (1.9e-15 : ℝ) * 𝔟 ^ (-(2e-15 : ℝ)) ≤ 𝔟 ^ (-(1e-18 : ℝ)) := by
        rw [← Real.rpow_add hb0]
        exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
      have h7 : (3 : ℝ) ≤ 𝔟 ^ (1.9e-15 : ℝ) := by linarith
      have h8 : 1 ≤ Real.sqrt w := Real.one_le_sqrt.2 hw
      have hp : 0 ≤ 𝔟 ^ (-(2e-15 : ℝ)) := by positivity
      calc t₂ ≤ K4 * 𝔟 ^ (-(2e-15 : ℝ)) := h5
        _ = K4 / 3 * (3 * 𝔟 ^ (-(2e-15 : ℝ))) := by ring
        _ ≤ K4 / 3 * (𝔟 ^ (1.9e-15 : ℝ) * 𝔟 ^ (-(2e-15 : ℝ))) := by gcongr
        _ ≤ K4 / 3 * 𝔟 ^ (-(1e-18 : ℝ)) := by gcongr
        _ = Y / 3 := by rw [hY]; ring
        _ ≤ Y / 3 * Real.sqrt w := le_mul_of_one_le_right (by positivity) h8
    have h5 : (w - 1) * (Y / 3 / Real.sqrt w) * 2 ≤ 2 / 3 * Y * Real.sqrt w := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hsw]
      have h6 : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw0.le
      nlinarith
    linarith

/-! ### The conjugated inverse -/

/-- One row of the conjugated `C⁻¹`. -/
private theorem cp_inv_row (d : RespData l) {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    (hβ : 0 < d.β) (hm : 0 < d.m) (hH : RealSym H) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) {S Ch R b : ℝ}
    (hS : ∀ x, ∑ z ∈ Finset.univ.erase x, ‖H x z‖ ≤ S)
    (hrange : ∀ x z, x ≠ z → H x z ≠ 0 → d.rho x z ≤ Ch) (hR : 1 ≤ R)
    (hb : 0 < b) (hb1 : b ≤ 1) (hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) {F : Site l → ℝ}
    (hF : LipOne F) (r : ℝ) (x : Site l) :
    ∑ z, ‖(Wz (conjPassiveCol_phi d b R F) (r : ℂ) * d.C⁻¹ *
        Wz (conjPassiveCol_phi d b R F) (-(r : ℂ))) x z‖ ≤
      (2 * S * Real.exp (|r| * Ch ^ b) + 4 + 8 * S / Real.sqrt d.β) / d.β := by
  have hd : RootState d := ⟨hβ, hm, H, E, hH, hν, hG⟩
  obtain ⟨-, -, hC⟩ := conjPassiveCol_Cinv d hβ hν hG
  have hy0 : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun z _ => norm_nonneg _).trans (hS x)
  have hsβ : 0 < Real.sqrt d.β := Real.sqrt_pos.2 hβ
  set φ := conjPassiveCol_phi d b R F with hφ
  have hρ0 : ∀ z, 0 ≤ d.rho x z := fun z =>
    mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hent : ∀ z, ‖d.C⁻¹ x z‖ = (d.β * Real.sqrt (d.y x) * Real.sqrt (d.y z))⁻¹ *
      ‖fieldPencil H E d.β d.ν x z‖ := fun z => by
    rw [hC, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  -- the entries of `G`
  have hGe : ∀ z, ‖d.G z x‖ ≤ 2 / Real.sqrt d.β := fun z => by
    have h1 := (conjPassiveCol_im_diag d hd x).2.2 z
    obtain ⟨hP0, hP1, -⟩ := field_markov d hd
    have h2 : d.P x z ≤ 1 := by
      rw [← hP1 x]
      exact Finset.single_le_sum (fun z _ => hP0 x z) (Finset.mem_univ z)
    have h3 : ‖d.C z x‖ ^ 2 = d.β ^ 2 * d.y z * d.y x * ‖d.G z x‖ ^ 2 := by
      simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hy0 _).le]
      ring
    have h4 : d.m * d.mass x = d.β * d.y x ^ 2 := by
      simp only [RespData.mass, RespData.h]
      field_simp
    have h5 : ‖d.C z x‖ ^ 2 ≤ d.β * d.y x ^ 2 := by
      rw [h1, h4]
      exact mul_le_of_le_one_right (by positivity) h2
    rw [h3] at h5
    have h6 : d.β * d.y z * ‖d.G z x‖ ^ 2 ≤ d.y x := by
      have : 0 < d.β * d.y x := mul_pos hβ (hy0 x)
      refine le_of_mul_le_mul_left ?_ this
      calc d.β * d.y x * (d.β * d.y z * ‖d.G z x‖ ^ 2) =
          d.β ^ 2 * d.y z * d.y x * ‖d.G z x‖ ^ 2 := by ring
        _ ≤ _ := h5
        _ = _ := by ring
    have h7 : d.β * ‖d.G z x‖ ^ 2 ≤ 4 := by
      have h8 := (hy z).1
      have h9 := (hy x).2
      have h10 : 0 ≤ d.β * ‖d.G z x‖ ^ 2 := by positivity
      nlinarith
    rw [le_div_iff₀ hsβ]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [mul_pow, Real.sq_sqrt hβ.le]
    linarith
  -- the diagonal entry of the pencil
  have hdiag : ‖fieldPencil H E d.β d.ν x x‖ ≤ 2 * (1 + S * (2 / Real.sqrt d.β)) := by
    have hAG : fieldPencil H E d.β d.ν * d.G = 1 := by rw [hG]; exact mul_nonsing_inv _ hν.1
    have h1 := congrFun (congrFun hAG x) x
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), Matrix.one_apply_eq] at h1
    have h2 : ‖∑ z ∈ Finset.univ.erase x, fieldPencil H E d.β d.ν x z * d.G z x‖ ≤
        S * (2 / Real.sqrt d.β) := by
      calc _ ≤ ∑ z ∈ Finset.univ.erase x, ‖H x z‖ * (2 / Real.sqrt d.β) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
            have hzx : x ≠ z := (Finset.ne_of_mem_erase hz).symm
            have e : fieldPencil H E d.β d.ν x z = H x z := by simp [fieldPencil, hzx]
            rw [e, norm_mul]
            exact mul_le_mul_of_nonneg_left (hGe z) (norm_nonneg _)
        _ ≤ _ := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (hS x) (by positivity)
    have h3 : 1 / 2 ≤ ‖d.G x x‖ := by
      have hGa : d.G x x = d.ν x := by rw [hG]; exact (hν.2.1 x).symm
      rw [hGa]
      exact (hy x).1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have h4 : ‖fieldPencil H E d.β d.ν x x‖ * ‖d.G x x‖ ≤ 1 + S * (2 / Real.sqrt d.β) := by
      rw [← norm_mul, eq_sub_of_add_eq h1]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      linarith
    have h5 := norm_nonneg (fieldPencil H E d.β d.ν x x)
    nlinarith
  have hss : ∀ z, 1 / 2 ≤ Real.sqrt (d.y x) * Real.sqrt (d.y z) := fun z => by
    rw [← Real.sqrt_mul (hy0 x).le]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := (hy x).1
    have h2 := (hy z).1
    nlinarith
  have hinv : ∀ z, (d.β * Real.sqrt (d.y x) * Real.sqrt (d.y z))⁻¹ ≤ 2 / d.β := fun z => by
    rw [mul_assoc, inv_le_comm₀ (mul_pos hβ (by have := hss z; linarith)) (by positivity),
      inv_div]
    have := mul_le_mul_of_nonneg_left (hss z) hβ.le
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hD : ‖(Wz φ (r : ℂ) * d.C⁻¹ * Wz φ (-(r : ℂ))) x x‖ ≤
      2 / d.β * (2 * (1 + S * (2 / Real.sqrt d.β))) := by
    rw [conjPassiveCol_conj_norm, sub_self, mul_zero, Real.exp_zero, one_mul, hent]
    exact mul_le_mul (hinv x) hdiag (norm_nonneg _) (by positivity)
  have hO : ∑ z ∈ Finset.univ.erase x, ‖(Wz φ (r : ℂ) * d.C⁻¹ * Wz φ (-(r : ℂ))) x z‖ ≤
      Real.exp (|r| * Ch ^ b) * (2 / d.β) * S := by
    calc _ ≤ ∑ z ∈ Finset.univ.erase x, Real.exp (|r| * Ch ^ b) * (2 / d.β) * ‖H x z‖ := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hzx : x ≠ z := (Finset.ne_of_mem_erase hz).symm
          have e : fieldPencil H E d.β d.ν x z = H x z := by simp [fieldPencil, hzx]
          rw [conjPassiveCol_conj_norm, hent, e, ← mul_assoc]
          by_cases h0 : H x z = 0
          · simp [h0]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine mul_le_mul ?_ (hinv z) (by positivity) (Real.exp_pos _).le
          apply Real.exp_le_exp.2
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine (conjPassiveCol_phi_lip d hb hb1 (by linarith) hF x z).trans ?_
          refine Real.rpow_le_rpow (div_nonneg (hρ0 z) (by linarith)) ?_ hb.le
          exact (div_le_self (hρ0 z) hR).trans (hrange x z hzx h0)
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hS x) (by positivity)
  refine (add_le_add hD hO).trans (le_of_eq ?_)
  field_simp
  ring

/-- The conjugated `C⁻¹` has polynomial norm (§14.6): if the off-diagonal rows of `H` have sums at
most `S` and range `ρ_xz ≤ C_h`, and `1/2 ≤ y ≤ 2`, then
`‖WC⁻¹W⁻¹‖ ≤ (2Se^{|r|C_h^b} + 4 + 8S/√β)/β` at every rate `r` and length factor `R ≥ 1`. -/
theorem conjPassiveCol_inv (d : RespData l) {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    (hβ : 0 < d.β) (hm : 0 < d.m) (hH : RealSym H) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) {S Ch R b : ℝ}
    (hS : ∀ x, ∑ z ∈ Finset.univ.erase x, ‖H x z‖ ≤ S)
    (hrange : ∀ x z, x ≠ z → H x z ≠ 0 → d.rho x z ≤ Ch) (hR : 1 ≤ R)
    (hb : 0 < b) (hb1 : b ≤ 1) (hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) {F : Site l → ℝ}
    (hF : LipOne F) (r : ℝ) :
    OpLe (Wz (conjPassiveCol_phi d b R F) (r : ℂ) * d.C⁻¹ *
        Wz (conjPassiveCol_phi d b R F) (-(r : ℂ)))
      ((2 * S * Real.exp (|r| * Ch ^ b) + 4 + 8 * S / Real.sqrt d.β) / d.β) := by
  have hd : RootState d := ⟨hβ, hm, H, E, hH, hν, hG⟩
  refine conjPassiveCol_schur
    (fun x => cp_inv_row d hβ hm hH hν hG hS hrange hR hb hb1 hy hF r x) fun x => ?_
  have h := cp_inv_row d hβ hm hH hν hG hS hrange hR hb hb1 hy hF (-r) x
  rw [abs_neg] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) h
  have hs : d.C⁻¹ z x = d.C⁻¹ x z := by
    obtain ⟨h1, h2⟩ := conjPassiveCol_lap d hd
    rw [h2]
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, h1.apply x z]
    by_cases h : x = z
    · subst h
      rfl
    · simp [h, Ne.symm h]
  rw [conjPassiveCol_conj_norm, conjPassiveCol_conj_norm, hs]
  congr 2
  ring

end State

end Anderson2D.Stage
