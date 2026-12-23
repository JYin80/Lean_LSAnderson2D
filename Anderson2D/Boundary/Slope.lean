module

public import Anderson2D.Boundary.Tests
public import Anderson2D.Boundary.PolyNorm
public import Anderson2D.Boundary.NullSet

/-!
# One failing test costs little weight, §38.1.3

The weight of the corners on which one test fails, against the total corner weight, at the
slope `η = θ ϑ² h⁴`: the combination of (38.9)–(38.14).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

open Anderson2D.Transmission Anderson2D.Transmission.Resonant

/-! ### Euclidean norms of complex vectors -/

section Vec

variable {ι : Type*} [Fintype ι]

/-- The Euclidean norm `‖v‖` of a complex vector. -/
def slope_Norm (v : ι → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖

private theorem slope_norm_sq (v : ι → ℂ) : slope_Norm v ^ 2 = vecSq v := by
  unfold slope_Norm vecSq
  rw [EuclideanSpace.norm_sq_eq]

private theorem slope_norm_nonneg (v : ι → ℂ) : 0 ≤ slope_Norm v := norm_nonneg _

private theorem slope_vecSq_nonneg (v : ι → ℂ) : 0 ≤ vecSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem slope_norm_add (v w : ι → ℂ) :
    slope_Norm (v + w) ≤ slope_Norm v + slope_Norm w := by
  unfold slope_Norm
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

private theorem slope_norm_sub (v w : ι → ℂ) :
    slope_Norm (v - w) ≤ slope_Norm v + slope_Norm w := by
  unfold slope_Norm
  rw [WithLp.toLp_sub]
  exact norm_sub_le _ _

private theorem slope_norm_smul (c : ℂ) (v : ι → ℂ) : slope_Norm (c • v) = ‖c‖ * slope_Norm v := by
  unfold slope_Norm
  rw [WithLp.toLp_smul, norm_smul]

private theorem slope_vecSq_smul (c : ℂ) (v : ι → ℂ) : vecSq (c • v) = ‖c‖ ^ 2 * vecSq v := by
  rw [← slope_norm_sq, ← slope_norm_sq, slope_norm_smul, mul_pow]

private theorem slope_norm_star (v : ι → ℂ) : slope_Norm (star v) = slope_Norm v := by
  have h1 := slope_norm_sq (star v)
  have h2 := slope_norm_sq v
  have h3 : vecSq (star v) = vecSq v := by
    unfold vecSq
    exact Finset.sum_congr rfl fun i _ => by simp
  rw [h3, ← h2] at h1
  exact (pow_left_inj₀ (slope_norm_nonneg _) (slope_norm_nonneg _) two_ne_zero).mp h1

private theorem slope_vecSq_eq_zero {v : ι → ℂ} (h : vecSq v = 0) : v = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖v i‖).mp h
  funext i
  have h2 := h1 i (Finset.mem_univ i)
  simpa using h2

/-- Cauchy–Schwarz for the bilinear dot product. -/
private theorem slope_dot_le (v w : ι → ℂ) : ‖v ⬝ᵥ w‖ ≤ slope_Norm v * slope_Norm w := by
  have h1 : ‖v ⬝ᵥ w‖ ≤ ∑ i, ‖v i‖ * ‖w i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖w i‖)
  have hv : ∑ i, ‖v i‖ ^ 2 = slope_Norm v ^ 2 := (slope_norm_sq v).symm
  have hw : ∑ i, ‖w i‖ ^ 2 = slope_Norm w ^ 2 := (slope_norm_sq w).symm
  rw [hv, hw, ← mul_pow] at h2
  have h0 : 0 ≤ ∑ i, ‖v i‖ * ‖w i‖ := Finset.sum_nonneg fun i _ => by positivity
  have h3 : ∑ i, ‖v i‖ * ‖w i‖ ≤ slope_Norm v * slope_Norm w :=
    (pow_le_pow_iff_left₀ h0 (mul_nonneg (slope_norm_nonneg _) (slope_norm_nonneg _))
      two_ne_zero).mp h2
  exact h1.trans h3

private theorem slope_resOpLe_norm {A : Matrix ι ι ℂ} {t : ℝ} (ht : 0 ≤ t) (hA : resOpLe A t)
    (v : ι → ℂ) : slope_Norm (A *ᵥ v) ≤ t * slope_Norm v := by
  have h := hA v
  have e1 : ∑ i, ‖(A *ᵥ v) i‖ ^ 2 = slope_Norm (A *ᵥ v) ^ 2 := (slope_norm_sq _).symm
  have e2 : ∑ i, ‖v i‖ ^ 2 = slope_Norm v ^ 2 := (slope_norm_sq _).symm
  rw [e1, e2, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (slope_norm_nonneg _) (mul_nonneg ht (slope_norm_nonneg _))
    two_ne_zero).mp h

private theorem slope_resOpLe_of_norm {A : Matrix ι ι ℂ} {t : ℝ}
    (h : ∀ v, slope_Norm (A *ᵥ v) ≤ t * slope_Norm v) : resOpLe A t := by
  intro v
  have e1 : ∑ i, ‖(A *ᵥ v) i‖ ^ 2 = slope_Norm (A *ᵥ v) ^ 2 := (slope_norm_sq _).symm
  have e2 : ∑ i, ‖v i‖ ^ 2 = slope_Norm v ^ 2 := (slope_norm_sq _).symm
  rw [e1, e2, ← mul_pow]
  exact pow_le_pow_left₀ (slope_norm_nonneg _) (h v) 2

/-- `‖x + y‖² ≤ 2‖x‖² + 2‖y‖²`. -/
private theorem slope_vecSq_add_le (v w : ι → ℂ) : vecSq (v + w) ≤ 2 * vecSq v + 2 * vecSq w := by
  rw [← slope_norm_sq, ← slope_norm_sq, ← slope_norm_sq]
  have h := slope_norm_add v w
  have h0 := slope_norm_nonneg (v + w)
  nlinarith [sq_nonneg (slope_Norm v - slope_Norm w), slope_norm_nonneg v, slope_norm_nonneg w]

end Vec

/-! ### The inverse on the complement of one direction -/

section Deflate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `P X P + n nᵀ` with `P = 1 - n nᵀ`: the compression of `X` to the complement of `n`,
extended by the identity on `n`. -/
def slope_Defl (X : Matrix ι ι ℂ) (n : ι → ℂ) : Matrix ι ι ℂ :=
  (1 - vecMulVec n n) * X * (1 - vecMulVec n n) + vecMulVec n n

/-- The inverse of `X` on the complement of `n`, extended by zero:
`(P X P + n nᵀ)⁻¹ - n nᵀ`. -/
def slope_InvPerp (X : Matrix ι ι ℂ) (n : ι → ℂ) : Matrix ι ι ℂ :=
  (slope_Defl X n)⁻¹ - vecMulVec n n

omit [DecidableEq ι] in
private theorem slope_vecMulVec_mulVec (u w y : ι → ℂ) :
    vecMulVec u w *ᵥ y = (w ⬝ᵥ y) • u := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

private theorem slope_proj_mulVec (n y : ι → ℂ) :
    (1 - vecMulVec n n) *ᵥ y = y - (n ⬝ᵥ y) • n := by
  rw [sub_mulVec, one_mulVec, slope_vecMulVec_mulVec]

omit [DecidableEq ι] in
/-- `x ⬝ (A y) = (A x) ⬝ y` for a symmetric `A`. -/
private theorem slope_dot_sym {A : Matrix ι ι ℂ} (hA : Aᵀ = A) (x y : ι → ℂ) :
    x ⬝ᵥ (A *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

omit [DecidableEq ι] in
private theorem slope_mat_ext {A B : Matrix ι ι ℂ} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B := by
  classical
  exact Matrix.ext_of_mulVec_single fun _ => h _

private theorem slope_Defl_mulVec (X : Matrix ι ι ℂ) (n y : ι → ℂ) :
    slope_Defl X n *ᵥ y =
      (X *ᵥ (y - (n ⬝ᵥ y) • n) - (n ⬝ᵥ (X *ᵥ (y - (n ⬝ᵥ y) • n))) • n) + (n ⬝ᵥ y) • n := by
  rw [slope_Defl, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, slope_proj_mulVec,
    slope_proj_mulVec, slope_vecMulVec_mulVec]

private theorem slope_Defl_transpose {X : Matrix ι ι ℂ} (hX : Xᵀ = X) (n : ι → ℂ) :
    (slope_Defl X n)ᵀ = slope_Defl X n := by
  simp only [slope_Defl, transpose_add, transpose_mul, transpose_sub, transpose_one,
    transpose_vecMulVec, hX, Matrix.mul_assoc]

private theorem slope_Defl_mulVec_n (X : Matrix ι ι ℂ) {n : ι → ℂ} (hnn : n ⬝ᵥ n = 1) :
    slope_Defl X n *ᵥ n = n := by
  rw [slope_Defl_mulVec, hnn, one_smul, sub_self, mulVec_zero, dotProduct_zero, zero_smul,
    sub_zero, zero_add]

/-- The inverse on the complement of `n`: it kills `n`, is symmetric, maps into the
complement of `n`, and inverts the compression of `X` there. -/
private theorem slope_InvPerp_spec {X : Matrix ι ι ℂ} (hX : Xᵀ = X) {n : ι → ℂ}
    (hnn : n ⬝ᵥ n = 1) (hB : IsUnit (slope_Defl X n).det) :
    slope_InvPerp X n *ᵥ n = 0 ∧ (slope_InvPerp X n)ᵀ = slope_InvPerp X n ∧
      (∀ y, n ⬝ᵥ (slope_InvPerp X n *ᵥ y) = 0) ∧
      ∀ y, X *ᵥ (slope_InvPerp X n *ᵥ y) - (n ⬝ᵥ (X *ᵥ (slope_InvPerp X n *ᵥ y))) • n =
        y - (n ⬝ᵥ y) • n := by
  set B := slope_Defl X n with hBdef
  have hBn : B *ᵥ n = n := slope_Defl_mulVec_n X hnn
  have hBs : Bᵀ = B := slope_Defl_transpose hX n
  have hBin : B⁻¹ *ᵥ n = n := by
    conv_lhs => rw [← hBn]
    rw [mulVec_mulVec, nonsing_inv_mul B hB, one_mulVec]
  have hBis : B⁻¹ᵀ = B⁻¹ := by rw [transpose_nonsing_inv, hBs]
  have hG : ∀ y, slope_InvPerp X n *ᵥ y = B⁻¹ *ᵥ y - (n ⬝ᵥ y) • n := by
    intro y
    rw [slope_InvPerp, sub_mulVec, slope_vecMulVec_mulVec]
  have hnG : ∀ y, n ⬝ᵥ (slope_InvPerp X n *ᵥ y) = 0 := by
    intro y
    rw [hG, dotProduct_sub, dotProduct_smul, hnn, slope_dot_sym hBis, hBin, smul_eq_mul,
      mul_one, sub_self]
  refine ⟨?_, ?_, hnG, ?_⟩
  · rw [hG, hBin, hnn, one_smul, sub_self]
  · rw [slope_InvPerp, transpose_sub, hBis, transpose_vecMulVec]
  · intro y
    have h1 : B *ᵥ (slope_InvPerp X n *ᵥ y) = y - (n ⬝ᵥ y) • n := by
      rw [hG, mulVec_sub, mulVec_mulVec, mul_nonsing_inv B hB, one_mulVec, mulVec_smul, hBn]
    rw [hBdef, slope_Defl_mulVec, hnG, zero_smul, sub_zero, add_zero] at h1
    exact h1

omit [DecidableEq ι] in
/-- The Schur inverse along `n`, (38.9) [eq:I9]: with `G` the inverse of `X` on the
complement of `n`, `v = G X n - n` and `σ = nᵀ X n - (X n)ᵀ G (X n)`, one has `X v = -σ n`. -/
private theorem slope_schur_v {X G : Matrix ι ι ℂ} {n : ι → ℂ} (hX : Xᵀ = X)
    (hP : ∀ y, X *ᵥ (G *ᵥ y) - (n ⬝ᵥ (X *ᵥ (G *ᵥ y))) • n = y - (n ⬝ᵥ y) • n) :
    X *ᵥ (G *ᵥ (X *ᵥ n) - n) =
      (-(n ⬝ᵥ (X *ᵥ n) - (X *ᵥ n) ⬝ᵥ (G *ᵥ (X *ᵥ n)))) • n := by
  have h := hP (X *ᵥ n)
  have hs : n ⬝ᵥ (X *ᵥ (G *ᵥ (X *ᵥ n))) = (X *ᵥ n) ⬝ᵥ (G *ᵥ (X *ᵥ n)) :=
    slope_dot_sym hX _ _
  rw [mulVec_sub]
  funext i
  have hi := congrFun h i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  rw [hs] at hi
  linear_combination hi

/-- The Schur inverse along `n`, (38.9) [eq:I9]: for `σ ≠ 0`, `X` is invertible and
`X⁻¹ y = G y + σ⁻¹ (vᵀ y) v`. -/
private theorem slope_schur_inv {X G : Matrix ι ι ℂ} {n : ι → ℂ} (hX : Xᵀ = X) (hGs : Gᵀ = G)
    (hP : ∀ y, X *ᵥ (G *ᵥ y) - (n ⬝ᵥ (X *ᵥ (G *ᵥ y))) • n = y - (n ⬝ᵥ y) • n)
    (hσ : n ⬝ᵥ (X *ᵥ n) - (X *ᵥ n) ⬝ᵥ (G *ᵥ (X *ᵥ n)) ≠ 0) :
    IsUnit X.det ∧ ∀ y, X⁻¹ *ᵥ y = G *ᵥ y +
      ((n ⬝ᵥ (X *ᵥ n) - (X *ᵥ n) ⬝ᵥ (G *ᵥ (X *ᵥ n)))⁻¹ *
        ((G *ᵥ (X *ᵥ n) - n) ⬝ᵥ y)) • (G *ᵥ (X *ᵥ n) - n) := by
  set σ := n ⬝ᵥ (X *ᵥ n) - (X *ᵥ n) ⬝ᵥ (G *ᵥ (X *ᵥ n)) with hσdef
  set v := G *ᵥ (X *ᵥ n) - n with hvdef
  have hXv : X *ᵥ v = (-σ) • n := slope_schur_v hX hP
  have hsol : ∀ y, X *ᵥ (G *ᵥ y + (σ⁻¹ * (v ⬝ᵥ y)) • v) = y := by
    intro y
    have h := hP y
    have hvy : v ⬝ᵥ y = n ⬝ᵥ (X *ᵥ (G *ᵥ y)) - n ⬝ᵥ y := by
      rw [hvdef, sub_dotProduct, ← slope_dot_sym hGs, slope_dot_sym hX]
    rw [mulVec_add, mulVec_smul, hXv, smul_smul]
    funext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hvy]
    field_simp
    linear_combination hi
  set Y := G + σ⁻¹ • vecMulVec v v with hY
  have hYv : ∀ y, Y *ᵥ y = G *ᵥ y + (σ⁻¹ * (v ⬝ᵥ y)) • v := by
    intro y
    rw [hY, add_mulVec, smul_mulVec, slope_vecMulVec_mulVec, smul_smul]
  have hXY : X * Y = 1 := slope_mat_ext fun y => by
    rw [← mulVec_mulVec, hYv, hsol, one_mulVec]
  refine ⟨isUnit_det_of_right_inverse hXY, fun y => ?_⟩
  rw [inv_eq_right_inv hXY, hYv]

/-- An invertible `X` has `σ ≠ 0` in the Schur inverse along `n`. -/
private theorem slope_schur_ne {X G : Matrix ι ι ℂ} {n : ι → ℂ} (hX : Xᵀ = X)
    (hnG : ∀ y, n ⬝ᵥ (G *ᵥ y) = 0) (hnn : n ⬝ᵥ n = 1)
    (hP : ∀ y, X *ᵥ (G *ᵥ y) - (n ⬝ᵥ (X *ᵥ (G *ᵥ y))) • n = y - (n ⬝ᵥ y) • n)
    (hu : IsUnit X.det) : n ⬝ᵥ (X *ᵥ n) - (X *ᵥ n) ⬝ᵥ (G *ᵥ (X *ᵥ n)) ≠ 0 := by
  intro h0
  have hXv := slope_schur_v hX hP
  rw [h0, neg_zero, zero_smul] at hXv
  have hv : G *ᵥ (X *ᵥ n) - n ≠ 0 := by
    intro hv
    have h1 := congrArg (fun w => n ⬝ᵥ w) hv
    simp only [dotProduct_sub, hnG, hnn, dotProduct_zero] at h1
    norm_num at h1
  exact (isUnit_iff_ne_zero.mp hu) (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv, hXv⟩)

omit [DecidableEq ι] in
/-- `v* X v = σ` for a real unit vector `n`. -/
private theorem slope_schur_form {X G : Matrix ι ι ℂ} {n : ι → ℂ} (hX : Xᵀ = X)
    (hnG : ∀ y, n ⬝ᵥ (G *ᵥ y) = 0) (hnn : n ⬝ᵥ n = 1) (hn : star n = n)
    (hP : ∀ y, X *ᵥ (G *ᵥ y) - (n ⬝ᵥ (X *ᵥ (G *ᵥ y))) • n = y - (n ⬝ᵥ y) • n) :
    star (G *ᵥ (X *ᵥ n) - n) ⬝ᵥ (X *ᵥ (G *ᵥ (X *ᵥ n) - n)) =
      n ⬝ᵥ (X *ᵥ n) - (X *ᵥ n) ⬝ᵥ (G *ᵥ (X *ᵥ n)) := by
  rw [slope_schur_v hX hP, dotProduct_smul]
  have h1 : star (G *ᵥ (X *ᵥ n) - n) ⬝ᵥ n = -1 := by
    rw [star_dotProduct, hn, dotProduct_sub, hnG, hnn]
    simp
  rw [h1, smul_eq_mul]
  ring

/-- A matrix with absorption on the range of `P` that differs from an invertible matrix by
`P D P` is invertible, §38.1.2 [step:I2]. -/
private theorem slope_unit_transfer {X Y P D : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c)
    (hY : ∀ v, c * vecSq (P *ᵥ v) ≤ -(star v ⬝ᵥ (Y *ᵥ v)).im) (hX : IsUnit X.det)
    (hd : Y - X = P * D * P) : IsUnit Y.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hYv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := hY v
  rw [hYv, dotProduct_zero, Complex.zero_im, neg_zero] at h1
  have h2 : vecSq (P *ᵥ v) = 0 :=
    le_antisymm (by nlinarith [slope_vecSq_nonneg (P *ᵥ v)]) (slope_vecSq_nonneg _)
  have hPv := slope_vecSq_eq_zero h2
  have hXv : X *ᵥ v = 0 := by
    have h3 : (Y - X) *ᵥ v = Y *ᵥ v - X *ᵥ v := sub_mulVec _ _ _
    rw [hd, ← mulVec_mulVec, ← mulVec_mulVec, hPv, mulVec_zero, mulVec_zero, hYv,
      zero_sub] at h3
    exact neg_eq_zero.mp h3.symm
  exact (isUnit_iff_ne_zero.mp hX) (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hXv⟩)

/-- The absorption of `X` on `Π` passes to `P X P + n nᵀ` when `Π n = 0`. -/
private theorem slope_Defl_absorbs {X Pi : Matrix ι ι ℂ} {n : ι → ℂ} {c : ℝ}
    (hn : star n = n) (hPin : Pi *ᵥ n = 0)
    (hX : ∀ v, c * vecSq (Pi *ᵥ v) ≤ -(star v ⬝ᵥ (X *ᵥ v)).im) (v : ι → ℂ) :
    c * vecSq (Pi *ᵥ v) ≤ -(star v ⬝ᵥ (slope_Defl X n *ᵥ v)).im := by
  set w := v - (n ⬝ᵥ v) • n with hw
  have hPw : Pi *ᵥ w = Pi *ᵥ v := by
    rw [hw, mulVec_sub, mulVec_smul, hPin, smul_zero, sub_zero]
  have hsn : star v ⬝ᵥ n = star (n ⬝ᵥ v) := by
    rw [star_dotProduct, hn]
  have hsw : star w = star v - star (n ⬝ᵥ v) • n := by
    rw [hw, star_sub, star_smul, hn]
  have e1 : star v ⬝ᵥ (slope_Defl X n *ᵥ v) =
      star w ⬝ᵥ (X *ᵥ w) + (n ⬝ᵥ v) * star (n ⬝ᵥ v) := by
    rw [slope_Defl_mulVec, ← hw, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      hsn, hsw, sub_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have e2 : ((n ⬝ᵥ v) * star (n ⬝ᵥ v)).im = 0 := by
    rw [Complex.star_def, Complex.mul_conj]
    simp
  rw [e1, Complex.add_im, e2, add_zero, ← hPw]
  exact hX w

end Deflate

/-! ### Null sets along a line, §38.1.2 [step:I2] -/

section Null

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The polynomial `det(A + X E)` evaluates to `det(A + x E)`. -/
private theorem slope_eval_det (A E : Matrix ι ι ℂ) (x : ℂ) :
    (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C).det.eval x =
      (A + x • E).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

/-- If `det(A + z E) ≠ 0` at one complex `z`, then `A + s E` is singular for only finitely
many real `s`. -/
private theorem slope_shift_finite (A E : Matrix ι ι ℂ) {z : ℂ} (hz : (A + z • E).det ≠ 0) :
    {s : ℝ | (A + (s : ℂ) • E).det = 0}.Finite := by
  set p := (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C).det
    with hpdef
  have hp : p ≠ 0 := by
    intro h0
    apply hz
    rw [← slope_eval_det, ← hpdef, h0, Polynomial.eval_zero]
  have hroot : {w : ℂ | p.IsRoot w}.Finite := Polynomial.finite_setOfPred_isRoot hp
  refine (hroot.preimage (f := fun s : ℝ => (s : ℂ)) ?_).subset ?_
  · intro s _ t _ h
    exact Complex.ofReal_injective h
  · intro s hs
    simp only [Set.mem_ofPred_eq] at hs
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Polynomial.IsRoot.def, hpdef]
    rw [slope_eval_det]
    exact hs

/-- A continuous family of complex matrices on `ℝ^κ` that moves by `s E` along a fixed
direction `w`, with `A + z E` invertible at one complex `z` everywhere, is invertible at
Lebesgue-almost every point. -/
private theorem slope_ae_of_line {κ : Type*} [Fintype κ]
    (A : (κ → ℝ) → Matrix ι ι ℂ) (hA : Continuous A) (w : κ → ℝ) (E : Matrix ι ι ℂ)
    (hw : ∀ (ω : κ → ℝ) (s : ℝ), A (ω + s • w) = A ω + (s : ℂ) • E)
    (hz : ∀ ω, ∃ z : ℂ, (A ω + z • E).det ≠ 0) :
    ∀ᵐ ω : κ → ℝ, IsUnit (A ω).det := by
  set f : (κ → ℝ) → ℂ := fun ω => (A ω).det with hf_def
  have hf : Continuous f := hA.matrix_det
  set Z : Set (κ → ℝ) := {ω | f ω = 0} with hZ_def
  set S : Set ((κ → ℝ) × ℝ) := {p | f (p.1 + p.2 • w) = 0} with hS_def
  have hS : MeasurableSet S :=
    (isClosed_eq (hf.comp (continuous_fst.add (continuous_snd.smul continuous_const)))
      continuous_const).measurableSet
  have hfibre : ∀ ω : κ → ℝ, (Prod.mk ω ⁻¹' S).Finite := by
    intro ω
    obtain ⟨z, hz'⟩ := hz ω
    refine (slope_shift_finite (A ω) E hz').subset ?_
    intro s hs
    simp only [Set.mem_preimage, hS_def, Set.mem_ofPred_eq, hf_def, hw] at hs
    exact hs
  have hprod1 : (volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) S = 0 := by
    simp [Measure.prod_apply hS, Measure.restrict_apply' measurableSet_Icc,
      measure_mono_null Set.inter_subset_left ((hfibre _).measure_zero _)]
  have hprod2 : (volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) S = volume Z := by
    rw [Measure.prod_apply_symm hS]
    have : ∀ s : ℝ, volume ((fun ω : κ → ℝ => (ω, s)) ⁻¹' S) = volume Z := fun s =>
      measure_preimage_add_right volume (s • w) Z
    simp [this]
  have hZ : volume Z = 0 := by rw [← hprod2, hprod1]
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) hZ
  simp only [Set.mem_ofPred_eq, isUnit_iff_ne_zero, not_not] at hω
  exact hω

end Null

/-! ### Hermitian forms -/

section Herm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `v* v = ‖v‖²`. -/
private theorem slope_star_dot_self (v : ι → ℂ) : star v ⬝ᵥ v = (vecSq v : ℂ) := by
  simp only [dotProduct, vecSq, Pi.star_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Complex.star_def, Complex.conj_mul']
    push_cast
    ring

omit [DecidableEq ι] in
/-- The quadratic form of a Hermitian matrix is real. -/
private theorem slope_im_herm {A : Matrix ι ι ℂ} (hA : Aᴴ = A) (v : ι → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
  have h : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
    rw [← star_dotProduct_star, star_star, star_mulVec, hA, ← dotProduct_mulVec]
  have h2 := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at h2
  linarith

omit [DecidableEq ι] in
/-- For a Hermitian idempotent `P`: `v* P v = ‖P v‖²`. -/
private theorem slope_star_proj {P : Matrix ι ι ℂ} (hPh : Pᴴ = P) (hPP : P * P = P)
    (v : ι → ℂ) : star v ⬝ᵥ (P *ᵥ v) = (vecSq (P *ᵥ v) : ℂ) := by
  rw [← slope_star_dot_self, star_mulVec, ← dotProduct_mulVec, hPh, mulVec_mulVec, hPP]

omit [DecidableEq ι] in
/-- A Hermitian idempotent has norm at most one. -/
private theorem slope_proj_resOpLe {P : Matrix ι ι ℂ} (hPh : Pᴴ = P) (hPP : P * P = P) :
    resOpLe P 1 := by
  refine slope_resOpLe_of_norm fun v => ?_
  have h1 := slope_star_proj hPh hPP v
  have h2 := slope_dot_le (star v) (P *ᵥ v)
  rw [h1, slope_norm_star, Complex.norm_real, Real.norm_of_nonneg (slope_vecSq_nonneg _),
    ← slope_norm_sq] at h2
  have h0 := slope_norm_nonneg (P *ᵥ v)
  have h3 := slope_norm_nonneg v
  rw [one_mul]
  rcases h0.eq_or_lt with h | h
  · rw [← h]; exact h3
  · nlinarith

end Herm

/-! ### The tested triple, §38.1.1 [step:I1] -/

variable {m : ℕ}

/-- The unit normal `n_ν` of the triple `ν`, extended by zero. -/
def slope_Normal (ν : Fin 4) : LayerIdx m → ℂ :=
  Sum.elim 0 fun c => if c.1 = ν then ((layerNormal c.2 : ℝ) : ℂ) else 0

private theorem slope_layerNormal_sq (a : Fin 3) : layerNormal a ^ 2 = 1 / 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 3 ≠ 0 := by positivity
  fin_cases a <;> simp [layerNormal] <;> field_simp <;> linarith

private theorem slope_layerNormal_ne (a : Fin 3) : layerNormal a ≠ 0 := by
  intro h
  have := slope_layerNormal_sq a
  rw [h] at this
  norm_num at this

private theorem slope_r_sq_le (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) (a : Fin 3) :
    fr.r ν j a ^ 2 ≤ 1 := by
  have h := fr.orthonormal ν j j
  simp only [↓reduceIte, dotProduct] at h
  rw [sq, ← h]
  exact Finset.single_le_sum (fun i _ => mul_self_nonneg (fr.r ν j i)) (Finset.mem_univ a)

private theorem slope_star_normal (ν : Fin 4) :
    star (slope_Normal (m := m) ν) = slope_Normal ν := by
  funext p
  rcases p with i | ⟨μ, a⟩ <;> simp [slope_Normal]
  split_ifs <;> simp

private theorem slope_star_testVec (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) :
    star (testVec (m := m) fr ν j) = testVec fr ν j := by
  funext p
  rcases p with i | ⟨μ, a⟩ <;> simp [testVec]
  split_ifs <;> simp

private theorem slope_nn (μ μ' : Fin 4) :
    slope_Normal (m := m) μ ⬝ᵥ slope_Normal μ' = if μ = μ' then 1 else 0 := by
  have h := slope_layerNormal_sq
  by_cases hμ : μ = μ'
  · subst hμ
    simp only [↓reduceIte, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, slope_Normal,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single μ (fun b _ hb => by simp [hb]) (by simp)]
    simp only [↓reduceIte, Fin.sum_univ_three]
    have e : ∀ a : Fin 3, ((layerNormal a : ℝ) : ℂ) * (layerNormal a : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
      intro a
      rw [← h a]
      push_cast
      ring
    rw [e, e, e]
    push_cast
    ring
  · simp only [hμ, ↓reduceIte]
    simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, slope_Normal]
    intro b
    exact absurd b.symm hμ

private theorem slope_nr (fr : LayerFrame) (μ ν : Fin 4) (l : Fin 2) :
    slope_Normal (m := m) μ ⬝ᵥ testVec fr ν l = 0 := by
  have h := fr.perp ν l
  simp only [dotProduct, Fin.sum_univ_three] at h
  by_cases hμ : μ = ν
  · subst hμ
    simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, slope_Normal, testVec]
    rw [Fin.sum_univ_three]
    have h' : ((fr.r μ l 0 * layerNormal 0 + fr.r μ l 1 * layerNormal 1 +
        fr.r μ l 2 * layerNormal 2 : ℝ) : ℂ) = 0 := by
      rw [h]; simp
    push_cast at h'
    linear_combination h'
  · simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, slope_Normal, testVec]
    intro b
    exact absurd b.symm hμ

private theorem slope_rr (fr : LayerFrame) (ν ν' : Fin 4) (l l' : Fin 2) :
    testVec (m := m) fr ν l ⬝ᵥ testVec fr ν' l' = if ν = ν' ∧ l = l' then 1 else 0 := by
  have h := fr.orthonormal ν l l'
  simp only [dotProduct, Fin.sum_univ_three] at h
  by_cases hν : ν = ν'
  · subst hν
    by_cases hl : l = l'
    · subst hl
      simp only [↓reduceIte] at h
      simp [dotProduct, testVec, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three]
      exact_mod_cast h
    · simp only [hl, ↓reduceIte] at h
      simp [dotProduct, testVec, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three,
        hl]
      exact_mod_cast h
  · simp [dotProduct, testVec, Fintype.sum_sum_type, Fintype.sum_prod_type, hν]
    intro h'
    exact absurd h'.symm hν

private theorem slope_normal_basis (fr : LayerFrame) (μ : Fin 4) (p : LayerIdx m) :
    slope_Normal μ p = ((layerBasis fr p (Sum.inr μ) : ℝ) : ℂ) := by
  rcases p with i | ⟨ν, a⟩
  · simp [slope_Normal, layerBasis]
  · simp only [slope_Normal, layerBasis, Sum.elim_inr]
    split_ifs <;> simp

/-- `Π = 1 - Σ_ν n_ν n_νᵀ`, §38.1.1 [step:I1]. -/
private theorem slope_layerProj_eq (fr : LayerFrame) :
    layerProj (m := m) fr = 1 - ∑ μ : Fin 4, vecMulVec (slope_Normal μ) (slope_Normal μ) := by
  ext p q
  have h := congrFun (congrFun (layerBasis_orthogonal (m := m) fr).2 p) q
  rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
  simp only [Matrix.transpose_apply] at h
  have h' := congrArg (fun r : ℝ => (r : ℂ)) h
  simp only [Complex.ofReal_add] at h'
  rw [Matrix.sub_apply, Matrix.sum_apply]
  simp only [vecMulVec_apply, slope_normal_basis fr, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [eq_sub_iff_add_eq]
  unfold layerProj
  rw [h', Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

private theorem slope_proj_mulVec_eq (fr : LayerFrame) (y : LayerIdx m → ℂ) :
    layerProj fr *ᵥ y = y - ∑ μ : Fin 4, (slope_Normal μ ⬝ᵥ y) • slope_Normal μ := by
  rw [slope_layerProj_eq, sub_mulVec, one_mulVec, sum_mulVec]
  simp only [slope_vecMulVec_mulVec]

private theorem slope_proj_normal (fr : LayerFrame) (ν : Fin 4) :
    layerProj (m := m) fr *ᵥ slope_Normal ν = 0 := by
  rw [slope_proj_mulVec_eq]
  simp [slope_nn]

private theorem slope_proj_testVec (fr : LayerFrame) (ν : Fin 4) (l : Fin 2) :
    layerProj (m := m) fr *ᵥ testVec fr ν l = testVec fr ν l := by
  rw [slope_proj_mulVec_eq]
  simp [slope_nr]

private theorem slope_proj_transpose (fr : LayerFrame) :
    (layerProj (m := m) fr)ᵀ = layerProj fr := by
  ext p q
  simp only [transpose_apply, layerProj]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem slope_proj_conj (fr : LayerFrame) : (layerProj (m := m) fr)ᴴ = layerProj fr := by
  ext p q
  simp only [conjTranspose_apply, layerProj, Complex.star_def, Complex.conj_ofReal]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem slope_dot_proj (fr : LayerFrame) (x y : LayerIdx m → ℂ) :
    x ⬝ᵥ (layerProj fr *ᵥ y) = (layerProj fr *ᵥ x) ⬝ᵥ y :=
  slope_dot_sym (slope_proj_transpose fr) x y

private theorem slope_proj_idem (fr : LayerFrame) :
    layerProj (m := m) fr * layerProj fr = layerProj fr := by
  refine slope_mat_ext fun y => ?_
  rw [← mulVec_mulVec]
  conv_lhs => rw [slope_proj_mulVec_eq fr (layerProj fr *ᵥ y)]
  have h : ∀ μ, slope_Normal μ ⬝ᵥ (layerProj fr *ᵥ y) = 0 := by
    intro μ
    rw [slope_dot_proj, slope_proj_normal, zero_dotProduct]
  simp [h]

private theorem slope_single_normal (μ : Fin 4) :
    (singleProj : Matrix (LayerIdx m) (LayerIdx m) ℂ) *ᵥ slope_Normal μ = 0 := by
  funext p
  rcases p with i | c <;> simp [singleProj, slope_Normal, mulVec_diagonal]

private theorem slope_normal_single (μ : Fin 4) (y : LayerIdx m → ℂ) :
    slope_Normal μ ⬝ᵥ ((singleProj : Matrix (LayerIdx m) (LayerIdx m) ℂ) *ᵥ y) = 0 := by
  simp [dotProduct, singleProj, slope_Normal, mulVec_diagonal, Fintype.sum_sum_type]

private theorem slope_proj_single (fr : LayerFrame) :
    layerProj (m := m) fr * singleProj = singleProj := by
  refine slope_mat_ext fun y => ?_
  rw [← mulVec_mulVec, slope_proj_mulVec_eq]
  simp [slope_normal_single]

private theorem slope_single_proj (fr : LayerFrame) :
    singleProj * layerProj (m := m) fr = singleProj := by
  refine slope_mat_ext fun y => ?_
  rw [← mulVec_mulVec, slope_proj_mulVec_eq, mulVec_sub, mulVec_sum]
  simp [mulVec_smul, slope_single_normal]

private theorem slope_single_conj :
    (singleProj : Matrix (LayerIdx m) (LayerIdx m) ℂ)ᴴ = singleProj := by
  rw [singleProj, diagonal_conjTranspose]
  congr 1
  funext p
  rcases p with i | c <;> simp

private theorem slope_single_idem :
    (singleProj : Matrix (LayerIdx m) (LayerIdx m) ℂ) * singleProj = singleProj := by
  rw [singleProj, diagonal_mul_diagonal]
  congr 1
  funext p
  rcases p with i | c <;> simp

private theorem slope_plane_conj (fr : LayerFrame) : (planeProj (m := m) fr)ᴴ = planeProj fr := by
  rw [planeProj, conjTranspose_sub, slope_proj_conj, slope_single_conj]

private theorem slope_plane_idem (fr : LayerFrame) :
    planeProj (m := m) fr * planeProj fr = planeProj fr := by
  rw [planeProj, sub_mul, mul_sub, mul_sub, slope_proj_idem, slope_proj_single, slope_single_proj,
    slope_single_idem]
  abel

private theorem slope_plane_transpose (fr : LayerFrame) :
    (planeProj (m := m) fr)ᵀ = planeProj fr := by
  rw [planeProj, transpose_sub, slope_proj_transpose, singleProj, diagonal_transpose]

private theorem slope_plane_normal (fr : LayerFrame) (ν : Fin 4) :
    planeProj (m := m) fr *ᵥ slope_Normal ν = 0 := by
  rw [planeProj, sub_mulVec, slope_proj_normal, slope_single_normal, sub_zero]

/-- A real diagonal matrix is Hermitian. -/
private theorem slope_diag_conj (c : LayerIdx m → ℝ) :
    (Matrix.diagonal fun p => ((c p : ℝ) : ℂ))ᴴ = Matrix.diagonal fun p => ((c p : ℝ) : ℂ) := by
  rw [diagonal_conjTranspose]
  congr 1
  funext p
  simp

/-- The absorption of `H - iΠ`: `-Im x*(H - iΠ)x ≥ ‖Π x‖²` for passive `T`, §38.1.2 [step:I2]. -/
private theorem slope_absorb_ham (fr : LayerFrame) {T : Matrix (LayerIdx m) (LayerIdx m) ℂ}
    (hP : IsPassive T) (u : Fin 4 × Fin 3 → ℝ) (y : LayerIdx m → ℂ) :
    1 * vecSq (layerProj fr *ᵥ y) ≤
      -(star y ⬝ᵥ ((cornerHam T fr u - Complex.I • layerProj fr) *ᵥ y)).im := by
  have hD := slope_im_herm (slope_diag_conj (cornerDiag fr u)) y
  have hPi := slope_star_proj (slope_proj_conj fr) (slope_proj_idem fr) y
  have hT := hP y
  simp only [cornerHam, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_smul, smul_eq_mul, Complex.sub_im, Complex.add_im, hPi, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at hD ⊢
  linarith

/-- The absorption of `H - iΠ₀ - iηQ`: `-Im x*(H - iΠ₀ - iηQ)x ≥ η ‖Π x‖²` for passive `T`
and `η ≤ 1`, §38.1.3 [step:I3]. -/
private theorem slope_absorb_act (fr : LayerFrame) {T : Matrix (LayerIdx m) (LayerIdx m) ℂ}
    (hP : IsPassive T) (u : Fin 4 × Fin 3 → ℝ) {η : ℝ} (hη1 : η ≤ 1) (y : LayerIdx m → ℂ) :
    η * vecSq (layerProj fr *ᵥ y) ≤ -(star y ⬝ᵥ ((cornerHam T fr u - Complex.I • singleProj -
      (Complex.I * η) • planeProj fr) *ᵥ y)).im := by
  have hD := slope_im_herm (slope_diag_conj (cornerDiag fr u)) y
  have hPi := slope_star_proj (slope_proj_conj fr) (slope_proj_idem fr) y
  have hS := slope_star_proj slope_single_conj slope_single_idem y
  have hT := hP y
  have h0 := slope_vecSq_nonneg ((singleProj : Matrix (LayerIdx m) (LayerIdx m) ℂ) *ᵥ y)
  simp only [cornerHam, planeProj, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.sub_im, Complex.add_im, hPi, hS,
    Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re] at hD ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 hη1) h0]

/-! ### The tested line: the shift `s` and one plane coordinate `t_j` of the triple `ν` -/

/-- The corner coordinates with `s` at `(ν, 0)` and `τ` at `(ν, j + 1)`, the others as in `x`. -/
def slope_Line (x : Fin 4 × Fin 3 → ℝ) (ν : Fin 4) (j : Fin 2) (s τ : ℝ) :
    Fin 4 × Fin 3 → ℝ :=
  Function.update (Function.update x (ν, j.succ) τ) (ν, 0) s

/-- The indicator of the triple `ν` on the boundary coordinates. -/
def slope_One (ν : Fin 4) : LayerIdx m → ℝ := Sum.elim 0 fun c => if c.1 = ν then 1 else 0

/-- The diagonal `r_j/n` of `D_j` on the triple `ν`. -/
def slope_Dj (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) : LayerIdx m → ℝ :=
  Sum.elim 0 fun c => if c.1 = ν then fr.r ν j c.2 / layerNormal c.2 else 0

/-- `H - iΠ` at the corner coordinates `u`. -/
def slope_Ham (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (u : Fin 4 × Fin 3 → ℝ) : Matrix (LayerIdx m) (LayerIdx m) ℂ :=
  cornerHam T fr u - Complex.I • layerProj fr

/-- `n bᵀ + b nᵀ` for the normal `n` and the test vector `b = r_j` of the triple `ν`. -/
def slope_Cross (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) : Matrix (LayerIdx m) (LayerIdx m) ℂ :=
  vecMulVec (slope_Normal ν) (testVec fr ν j) + vecMulVec (testVec fr ν j) (slope_Normal ν)

/-- The frozen matrix `H̃` of §38.1.3 on the tested line: `H - iΠ` at `s = t_j = 0`, plus
`s n nᵀ + t_j (n bᵀ + b nᵀ)`. -/
def slope_Frozen (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (x : Fin 4 × Fin 3 → ℝ) (ν : Fin 4) (j : Fin 2) (s τ : ℝ) :
    Matrix (LayerIdx m) (LayerIdx m) ℂ :=
  slope_Ham T fr (slope_Line x ν j 0 0) + (s : ℂ) • vecMulVec (slope_Normal ν) (slope_Normal ν) +
    (τ : ℂ) • slope_Cross fr ν j

/-- The frozen plane-to-plane variation: `s I_ν + t_j D_j - s n nᵀ - t_j (n bᵀ + b nᵀ)`. -/
def slope_K (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) (s τ : ℝ) :
    Matrix (LayerIdx m) (LayerIdx m) ℂ :=
  Matrix.diagonal (fun p => ((s * slope_One ν p + τ * slope_Dj fr ν j p : ℝ) : ℂ)) -
    (s : ℂ) • vecMulVec (slope_Normal ν) (slope_Normal ν) - (τ : ℂ) • slope_Cross fr ν j

private theorem slope_cornerDiag_line (fr : LayerFrame) (x : Fin 4 × Fin 3 → ℝ) (ν : Fin 4)
    (j : Fin 2) (s τ : ℝ) (p : LayerIdx m) :
    cornerDiag fr (slope_Line x ν j s τ) p =
      cornerDiag fr (slope_Line x ν j 0 0) p + (s * slope_One ν p + τ * slope_Dj fr ν j p) := by
  rcases p with i | ⟨μ, a⟩
  · simp [cornerDiag, slope_One, slope_Dj]
  · by_cases hμ : μ = ν
    · subst hμ
      fin_cases j <;> simp [cornerDiag, slope_Line, slope_One, slope_Dj, Function.update_apply] <;>
        ring
    · simp [cornerDiag, slope_Line, slope_One, slope_Dj, Function.update_apply, hμ]

private theorem slope_cornerHam_line (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (x : Fin 4 × Fin 3 → ℝ) (ν : Fin 4) (j : Fin 2) (s τ : ℝ) :
    cornerHam T fr (slope_Line x ν j s τ) = cornerHam T fr (slope_Line x ν j 0 0) +
      Matrix.diagonal (fun p => ((s * slope_One ν p + τ * slope_Dj fr ν j p : ℝ) : ℂ)) := by
  simp only [cornerHam, add_assoc, diagonal_add]
  congr 2
  funext p
  rw [slope_cornerDiag_line]
  push_cast
  ring

/-- `H - iΠ = H̃ + K` on the tested line. -/
private theorem slope_ham_line (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (x : Fin 4 × Fin 3 → ℝ) (ν : Fin 4) (j : Fin 2) (s τ : ℝ) :
    slope_Ham T fr (slope_Line x ν j s τ) = slope_Frozen T fr x ν j s τ + slope_K fr ν j s τ := by
  rw [slope_Ham, slope_cornerHam_line, slope_Frozen, slope_K, slope_Ham]
  abel

private theorem slope_diag_normal (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) (s τ : ℝ)
    (μ : Fin 4) :
    Matrix.diagonal (fun p : LayerIdx m => ((s * slope_One ν p + τ * slope_Dj fr ν j p : ℝ) : ℂ)) *ᵥ
      slope_Normal μ =
        if μ = ν then (s : ℂ) • slope_Normal ν + (τ : ℂ) • testVec fr ν j else 0 := by
  funext p
  rcases p with i | ⟨μ', a⟩
  · simp [mulVec_diagonal, slope_Normal, testVec]
    split_ifs <;> simp
  · have hn := slope_layerNormal_ne a
    by_cases h1 : μ = ν
    · subst h1
      by_cases h2 : μ' = μ
      · subst h2
        simp [mulVec_diagonal, slope_Normal, testVec, slope_One, slope_Dj]
        have hn' : ((layerNormal a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
        field_simp
      · simp [mulVec_diagonal, slope_Normal, testVec, slope_One, slope_Dj, h2]
    · by_cases h2 : μ' = μ
      · subst h2
        simp [mulVec_diagonal, slope_Normal, slope_One, slope_Dj, h1]
      · simp [mulVec_diagonal, slope_Normal, h1, h2]

private theorem slope_rn (fr : LayerFrame) (μ ν : Fin 4) (l : Fin 2) :
    testVec (m := m) fr ν l ⬝ᵥ slope_Normal μ = 0 := by
  rw [dotProduct_comm, slope_nr]

private theorem slope_cross_normal (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) (μ : Fin 4) :
    slope_Cross (m := m) fr ν j *ᵥ slope_Normal μ = if μ = ν then testVec fr ν j else 0 := by
  rw [slope_Cross, add_mulVec, slope_vecMulVec_mulVec, slope_vecMulVec_mulVec, slope_rn, slope_nn]
  by_cases h : μ = ν
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem slope_K_normal (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) (s τ : ℝ) (μ : Fin 4) :
    slope_K (m := m) fr ν j s τ *ᵥ slope_Normal μ = 0 := by
  rw [slope_K, sub_mulVec, sub_mulVec, slope_diag_normal, smul_mulVec, smul_mulVec,
    slope_vecMulVec_mulVec, slope_cross_normal, slope_nn]
  by_cases h : μ = ν
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem slope_cross_transpose (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) :
    (slope_Cross (m := m) fr ν j)ᵀ = slope_Cross fr ν j := by
  rw [slope_Cross, transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm]

private theorem slope_cross_conj (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) :
    (slope_Cross (m := m) fr ν j)ᴴ = slope_Cross fr ν j := by
  rw [slope_Cross, conjTranspose_add, conjTranspose_vecMulVec, conjTranspose_vecMulVec,
    slope_star_normal, slope_star_testVec, add_comm]

private theorem slope_N_conj (ν : Fin 4) :
    (vecMulVec (slope_Normal (m := m) ν) (slope_Normal (m := m) ν))ᴴ =
      vecMulVec (slope_Normal (m := m) ν) (slope_Normal (m := m) ν) := by
  rw [conjTranspose_vecMulVec, slope_star_normal]

private theorem slope_K_transpose (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) (s τ : ℝ) :
    (slope_K (m := m) fr ν j s τ)ᵀ = slope_K fr ν j s τ := by
  rw [slope_K, transpose_sub, transpose_sub, diagonal_transpose, transpose_smul, transpose_smul,
    transpose_vecMulVec, slope_cross_transpose]

private theorem slope_K_conj (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) (s τ : ℝ) :
    (slope_K (m := m) fr ν j s τ)ᴴ = slope_K fr ν j s τ := by
  rw [slope_K, conjTranspose_sub, conjTranspose_sub, slope_diag_conj, conjTranspose_smul,
    conjTranspose_smul, slope_N_conj, slope_cross_conj]
  simp [Complex.conj_ofReal]

/-- A symmetric matrix that kills every `n_μ` is supported on `Π`. -/
private theorem slope_supp {A : Matrix (LayerIdx m) (LayerIdx m) ℂ} (fr : LayerFrame)
    (hA : Aᵀ = A) (hn : ∀ μ, A *ᵥ slope_Normal μ = 0) : layerProj fr * A * layerProj fr = A := by
  refine slope_mat_ext fun y => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, slope_proj_mulVec_eq fr y, mulVec_sub, mulVec_sum]
  simp only [mulVec_smul, hn, smul_zero, Finset.sum_const_zero, sub_zero]
  rw [slope_proj_mulVec_eq]
  have h : ∀ μ, slope_Normal μ ⬝ᵥ (A *ᵥ y) = 0 := by
    intro μ
    rw [slope_dot_sym hA, hn, zero_dotProduct]
  simp [h]

private theorem slope_K_supp (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) (s τ : ℝ) :
    layerProj fr * slope_K (m := m) fr ν j s τ * layerProj fr = slope_K fr ν j s τ :=
  slope_supp fr (slope_K_transpose fr ν j s τ) (slope_K_normal fr ν j s τ)

private theorem slope_normal_vecSq (ν : Fin 4) : vecSq (slope_Normal (m := m) ν) = 1 := by
  have h := slope_star_dot_self (slope_Normal (m := m) ν)
  rw [slope_star_normal, slope_nn] at h
  simp only [↓reduceIte] at h
  exact_mod_cast h.symm

private theorem slope_testVec_vecSq (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) :
    vecSq (testVec (m := m) fr ν j) = 1 := by
  have h := slope_star_dot_self (testVec (m := m) fr ν j)
  rw [slope_star_testVec, slope_rr] at h
  simp only [and_self, ↓reduceIte] at h
  exact_mod_cast h.symm

private theorem slope_normal_norm (ν : Fin 4) : slope_Norm (slope_Normal (m := m) ν) = 1 := by
  have h := slope_norm_sq (slope_Normal (m := m) ν)
  rw [slope_normal_vecSq] at h
  nlinarith [slope_norm_nonneg (slope_Normal (m := m) ν)]

private theorem slope_testVec_norm (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) :
    slope_Norm (testVec (m := m) fr ν j) = 1 := by
  have h := slope_norm_sq (testVec (m := m) fr ν j)
  rw [slope_testVec_vecSq] at h
  nlinarith [slope_norm_nonneg (testVec (m := m) fr ν j)]

/-- `‖u wᵀ y‖ ≤ ‖u‖ ‖w‖ ‖y‖`. -/
private theorem slope_vecMulVec_norm (u w y : LayerIdx m → ℂ) :
    slope_Norm (vecMulVec u w *ᵥ y) ≤ slope_Norm u * slope_Norm w * slope_Norm y := by
  rw [slope_vecMulVec_mulVec, slope_norm_smul]
  have := slope_dot_le w y
  have := slope_norm_nonneg u
  nlinarith

/-- The norm of `K`: `‖K‖ ≤ 2|s| + 4|t_j|`. -/
private theorem slope_K_norm (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) (s τ : ℝ) :
    resOpLe (slope_K (m := m) fr ν j s τ) (2 * |s| + 4 * |τ|) := by
  refine slope_resOpLe_of_norm fun y => ?_
  have hD : slope_Norm (Matrix.diagonal (fun p : LayerIdx m =>
      ((s * slope_One ν p + τ * slope_Dj fr ν j p : ℝ) : ℂ)) *ᵥ y) ≤
      (|s| + 2 * |τ|) * slope_Norm y := by
    have hc : ∀ p : LayerIdx m, ‖(((s * slope_One ν p + τ * slope_Dj fr ν j p : ℝ) : ℂ))‖ ≤
        |s| + 2 * |τ| := by
      intro p
      rw [Complex.norm_real, Real.norm_eq_abs]
      rcases p with i | ⟨μ, a⟩
      · simp [slope_One, slope_Dj]; positivity
      · simp only [slope_One, slope_Dj, Sum.elim_inr]
        split_ifs
        · have hr := slope_r_sq_le fr ν j a
          have hn := slope_layerNormal_sq a
          have hq : |fr.r ν j a / layerNormal a| ≤ 2 := by
            rw [abs_le]
            have hn0 := slope_layerNormal_ne a
            have h3 : (fr.r ν j a / layerNormal a) ^ 2 ≤ 4 := by
              rw [div_pow, hn, div_le_iff₀ (by norm_num)]
              linarith
            constructor <;> nlinarith [sq_nonneg (fr.r ν j a / layerNormal a + 2),
              sq_nonneg (fr.r ν j a / layerNormal a - 2)]
          calc |s * 1 + τ * (fr.r ν j a / layerNormal a)|
              ≤ |s * 1| + |τ * (fr.r ν j a / layerNormal a)| := abs_add_le _ _
            _ = |s| + |τ| * |fr.r ν j a / layerNormal a| := by rw [mul_one, abs_mul]
            _ ≤ |s| + |τ| * 2 := by gcongr
            _ = |s| + 2 * |τ| := by ring
        · simp; positivity
    have hsq : vecSq (Matrix.diagonal (fun p : LayerIdx m =>
        ((s * slope_One ν p + τ * slope_Dj fr ν j p : ℝ) : ℂ)) *ᵥ y) ≤
        (|s| + 2 * |τ|) ^ 2 * vecSq y := by
      unfold vecSq
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [mulVec_diagonal, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc p) 2) (sq_nonneg _)
    rw [← slope_norm_sq, ← slope_norm_sq, ← mul_pow] at hsq
    exact (pow_le_pow_iff_left₀ (slope_norm_nonneg _)
      (mul_nonneg (by positivity) (slope_norm_nonneg _)) two_ne_zero).mp hsq
  have hN := slope_vecMulVec_norm (slope_Normal (m := m) ν) (slope_Normal ν) y
  have hC1 := slope_vecMulVec_norm (slope_Normal (m := m) ν) (testVec fr ν j) y
  have hC2 := slope_vecMulVec_norm (testVec (m := m) fr ν j) (slope_Normal ν) y
  rw [slope_normal_norm] at hN hC1 hC2
  rw [slope_testVec_norm] at hC1 hC2
  rw [slope_K, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, slope_Cross, add_mulVec]
  refine (slope_norm_sub _ _).trans ?_
  refine (add_le_add (slope_norm_sub _ _) le_rfl).trans ?_
  rw [slope_norm_smul, slope_norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have h3 := slope_norm_add (vecMulVec (slope_Normal (m := m) ν) (testVec fr ν j) *ᵥ y)
    (vecMulVec (testVec (m := m) fr ν j) (slope_Normal ν) *ᵥ y)
  have hy := slope_norm_nonneg y
  have hs := abs_nonneg s
  have hτ := abs_nonneg τ
  nlinarith [mul_le_mul_of_nonneg_left hN hs,
    mul_le_mul_of_nonneg_left (h3.trans (add_le_add hC1 hC2)) hτ]

/-! ### The frozen line, (38.9) [eq:I9] and (38.10) [eq:I10] -/

section Line

variable {ι : Type*} [Fintype ι]

/-- The frozen weight `W = ‖(s - e) a + β d‖² / |s - e|²` of (38.9) [eq:I9]. -/
def slope_W (a d : ι → ℂ) (β e : ℂ) (s : ℝ) : ℝ :=
  vecSq (((s : ℂ) - e) • a + β • d) / ‖(s : ℂ) - e‖ ^ 2

/-- `d(t_j) = d₀ + t_j g`. -/
def slope_D (d0 g : ι → ℂ) (τ : ℝ) : ι → ℂ := d0 + (τ : ℂ) • g

/-- `e(t_j) = e₀ + 2 t_j bᵀd₀ + t_j² bᵀg`. -/
def slope_E (b d0 g : ι → ℂ) (e0 : ℂ) (τ : ℝ) : ℂ :=
  e0 + 2 * (τ : ℂ) * (b ⬝ᵥ d0) + (τ : ℂ) ^ 2 * (b ⬝ᵥ g)

/-- `β(t_j) = β₀ + t_j β₁`. -/
def slope_Beta (β0 β1 : ℂ) (τ : ℝ) : ℂ := β0 + (τ : ℂ) * β1

private theorem slope_W_nonneg (a d : ι → ℂ) (β e : ℂ) (s : ℝ) : 0 ≤ slope_W a d β e s :=
  div_nonneg (slope_vecSq_nonneg _) (sq_nonneg _)

variable [DecidableEq ι]

/-- The Schur form of the frozen matrix along the tested line, (38.9) [eq:I9] and
(38.10) [eq:I10]: `‖Π H̃⁻¹ k‖² = W` for every `s`, `H̃` is invertible exactly when
`s ≠ e(t_j)`, and `Im e ≥ ‖d‖²` when `H̃` absorbs `‖Π x‖²`. -/
private theorem slope_frozen {M G Pi : Matrix ι ι ℂ} {n b k a d0 g : ι → ℂ} {β0 β1 e0 : ℂ}
    (hM : Mᵀ = M) (hGs : Gᵀ = G) (hGn : G *ᵥ n = 0) (hnG : ∀ y, n ⬝ᵥ (G *ᵥ y) = 0)
    (hP : ∀ y, M *ᵥ (G *ᵥ y) - (n ⬝ᵥ (M *ᵥ (G *ᵥ y))) • n = y - (n ⬝ᵥ y) • n)
    (hnn : n ⬝ᵥ n = 1) (hbn : b ⬝ᵥ n = 0) (hn : star n = n)
    (hPis : Piᵀ = Pi) (hPin : Pi *ᵥ n = 0) (hPib : Pi *ᵥ b = b)
    (ha : a = Pi *ᵥ (G *ᵥ k)) (hd0 : d0 = Pi *ᵥ (G *ᵥ (M *ᵥ n))) (hg : g = Pi *ᵥ (G *ᵥ b))
    (hβ0 : β0 = (G *ᵥ (M *ᵥ n)) ⬝ᵥ k - n ⬝ᵥ k) (hβ1 : β1 = b ⬝ᵥ a)
    (he0 : e0 = (M *ᵥ n) ⬝ᵥ (G *ᵥ (M *ᵥ n)) - n ⬝ᵥ (M *ᵥ n)) (s τ : ℝ) :
    vecSq (Pi *ᵥ ((M + (s : ℂ) • vecMulVec n n + (τ : ℂ) • (vecMulVec n b + vecMulVec b n))⁻¹ *ᵥ
        k)) = slope_W a (slope_D d0 g τ) (slope_Beta β0 β1 τ) (slope_E b d0 g e0 τ) s ∧
      (IsUnit (M + (s : ℂ) • vecMulVec n n + (τ : ℂ) • (vecMulVec n b + vecMulVec b n)).det ↔
        (s : ℂ) - slope_E b d0 g e0 τ ≠ 0) ∧
      ((∀ y, vecSq (Pi *ᵥ y) ≤ -(star y ⬝ᵥ ((M + (s : ℂ) • vecMulVec n n +
        (τ : ℂ) • (vecMulVec n b + vecMulVec b n)) *ᵥ y)).im) →
        vecSq (slope_D d0 g τ) ≤ (slope_E b d0 g e0 τ).im) := by
  set X := M + (s : ℂ) • vecMulVec n n + (τ : ℂ) • (vecMulVec n b + vecMulVec b n) with hXdef
  have hnb : n ⬝ᵥ b = 0 := by rw [dotProduct_comm, hbn]
  have hXs : Xᵀ = X := by
    rw [hXdef, transpose_add, transpose_add, transpose_smul, transpose_smul, transpose_add,
      transpose_vecMulVec, transpose_vecMulVec, transpose_vecMulVec, hM, add_comm (vecMulVec b n)]
  have hXy : ∀ y, X *ᵥ y = M *ᵥ y + (s : ℂ) • ((n ⬝ᵥ y) • n) +
      (τ : ℂ) • ((b ⬝ᵥ y) • n + (n ⬝ᵥ y) • b) := by
    intro y
    rw [hXdef, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, add_mulVec,
      slope_vecMulVec_mulVec, slope_vecMulVec_mulVec, slope_vecMulVec_mulVec]
  have hXP : ∀ y, X *ᵥ (G *ᵥ y) - (n ⬝ᵥ (X *ᵥ (G *ᵥ y))) • n = y - (n ⬝ᵥ y) • n := by
    intro y
    have h1 := hP y
    rw [hXy, hnG]
    simp only [dotProduct_add, dotProduct_smul, hnn, smul_eq_mul, mul_zero, mul_one, add_zero]
    linear_combination (norm := module) h1
  have hXn : X *ᵥ n = M *ᵥ n + (s : ℂ) • n + (τ : ℂ) • b := by
    rw [hXy, hnn, hbn, one_smul, zero_smul, zero_add, one_smul]
  have hbPi : ∀ z, b ⬝ᵥ (Pi *ᵥ z) = b ⬝ᵥ z := by
    intro z
    rw [slope_dot_sym hPis, hPib]
  -- `σ = s - e(t_j)`
  have hσ : n ⬝ᵥ (X *ᵥ n) - (X *ᵥ n) ⬝ᵥ (G *ᵥ (X *ᵥ n)) = (s : ℂ) - slope_E b d0 g e0 τ := by
    have h1 : G *ᵥ (X *ᵥ n) = G *ᵥ (M *ᵥ n) + (τ : ℂ) • (G *ᵥ b) := by
      rw [hXn, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, hGn, smul_zero, add_zero]
    have h2 : (M *ᵥ n) ⬝ᵥ (G *ᵥ b) = b ⬝ᵥ (G *ᵥ (M *ᵥ n)) := by
      rw [slope_dot_sym hGs, dotProduct_comm]
    rw [h1, hXn]
    simp only [slope_E, hd0, hg, he0, hbPi, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, hnG, hnn, hnb, h2, smul_eq_mul]
    ring
  have hv : Pi *ᵥ (G *ᵥ (X *ᵥ n) - n) = slope_D d0 g τ := by
    rw [hXn]
    simp only [mulVec_sub, mulVec_add, mulVec_smul, hGn, smul_zero, add_zero, hPin, sub_zero,
      slope_D, hd0, hg]
  have hvk : (G *ᵥ (X *ᵥ n) - n) ⬝ᵥ k = slope_Beta β0 β1 τ := by
    have h1 : (G *ᵥ b) ⬝ᵥ k = b ⬝ᵥ (Pi *ᵥ (G *ᵥ k)) := by
      rw [hbPi, ← slope_dot_sym hGs]
    rw [hXn, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, hGn, smul_zero, add_zero,
      sub_dotProduct, add_dotProduct, smul_dotProduct, h1, slope_Beta, hβ0, hβ1, ha, smul_eq_mul]
    ring
  have hunit : IsUnit X.det ↔ (s : ℂ) - slope_E b d0 g e0 τ ≠ 0 := by
    constructor
    · intro hu
      rw [← hσ]
      exact slope_schur_ne hXs hnG hnn hXP hu
    · intro hne
      rw [← hσ] at hne
      exact (slope_schur_inv hXs hGs hXP hne).1
  refine ⟨?_, hunit, ?_⟩
  · by_cases hne : (s : ℂ) - slope_E b d0 g e0 τ = 0
    · have hX0 : X⁻¹ = 0 := nonsing_inv_apply_not_isUnit X fun hu => hunit.mp hu hne
      rw [hX0, zero_mulVec, mulVec_zero, slope_W, hne, norm_zero]
      simp [vecSq]
    · have hne' := hne
      rw [← hσ] at hne'
      obtain ⟨-, hinv⟩ := slope_schur_inv hXs hGs hXP hne'
      rw [hinv k, mulVec_add, mulVec_smul, hv, hvk, hσ, ← ha, slope_W]
      have hU : a + ((((s : ℂ) - slope_E b d0 g e0 τ))⁻¹ * slope_Beta β0 β1 τ) • slope_D d0 g τ =
          (((s : ℂ) - slope_E b d0 g e0 τ))⁻¹ • (((s : ℂ) - slope_E b d0 g e0 τ) • a +
            slope_Beta β0 β1 τ • slope_D d0 g τ) := by
        rw [smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul, smul_smul]
      rw [hU, slope_vecSq_smul, norm_inv, inv_pow, inv_mul_eq_div]
  · intro habs
    have h1 := habs (G *ᵥ (X *ᵥ n) - n)
    rw [slope_schur_form hXs hnG hnn hn hXP, hσ, hv] at h1
    simpa using h1

end Line

/-! ### Polynomial lines: sup against average, (38.4) [eq:I4] and (38.5) [eq:I5] -/

section Poly

variable {ι : Type} [Fintype ι]

/-- `c₀ + x c₁ + x² c₂`. -/
def slope_Quad (c0 c1 c2 : ι → ℂ) (x : ℝ) : ι → ℂ := c0 + (x : ℂ) • c1 + ((x : ℂ) ^ 2) • c2

omit [Fintype ι] in
private theorem slope_polyVec_quad (c0 c1 c2 : ι → ℂ) (x : ℝ) :
    polyVec (n := 1) (D := 2) (fun α => ![c0, c1, c2] (α 0)) (fun _ => x) =
      slope_Quad c0 c1 c2 x := by
  rw [polyVec, ← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp, Fin.sum_univ_three]
  simp [slope_Quad, Equiv.funUnique, add_assoc]

private theorem slope_vecSq_cont {X : Type*} [TopologicalSpace X] {f : X → ι → ℂ}
    (hf : Continuous f) :
    Continuous fun x => vecSq (f x) := by
  unfold vecSq
  fun_prop

omit [Fintype ι] in
private theorem slope_quad_cont (c0 c1 c2 : ι → ℂ) : Continuous (slope_Quad c0 c1 c2) := by
  unfold slope_Quad
  fun_prop

private theorem slope_ofReal_integral_le (f : ℝ → ℝ) (s : Set ℝ) (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ y in s, f y) ≤ ∫⁻ y in s, ENNReal.ofReal (f y) := by
  by_cases hi : IntegrableOn f s
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

/-- The sup of `‖c₀ + x c₁ + x² c₂‖²` over `[-h, h]` against its integral, from (38.5)
[eq:I5] at `e = i h`. -/
private theorem slope_quad_sup : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (c0 c1 c2 : ι → ℂ)
    (h : ℝ), 0 < h → ∀ x ∈ Set.Icc (-h) h,
      ENNReal.ofReal (vecSq (slope_Quad c0 c1 c2 x)) ≤
        ENNReal.ofReal (C / h) *
          ∫⁻ y in Set.Icc (-h) h, ENNReal.ofReal (vecSq (slope_Quad c0 c1 c2 y)) := by
  obtain ⟨C, hC, H⟩ := poly_ratio_sup 2
  refine ⟨2 * C, by positivity, fun ι _ c0 c1 c2 h hh x hx => ?_⟩
  set e : ℂ := (h : ℂ) * Complex.I with he
  have hei : e.im = h := by simp [he]
  have hnorm : ∀ y : ℝ, ‖(y : ℂ) - e‖ ^ 2 = y ^ 2 + h ^ 2 := by
    intro y
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [he]
    ring
  have h1 := H ι (fun α => ![c0, c1, c2] (α 0)) e h h (-h) h hh hei.ge hh (by linarith) x hx
  simp only [slope_polyVec_quad, min_self, hnorm] at h1
  set Q := fun y => vecSq (slope_Quad c0 c1 c2 y) with hQ
  have hQc : Continuous Q := slope_vecSq_cont (slope_quad_cont c0 c1 c2)
  have hQn : ∀ y, 0 ≤ Q y := fun y => slope_vecSq_nonneg _
  have hint : ∫ y in Set.Icc (-h) h, Q y / (y ^ 2 + h ^ 2) ≤
      ∫ y in Set.Icc (-h) h, Q y / h ^ 2 := by
    refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) ?_ (ae_of_all _ fun y => ?_)
    · exact div_nonneg (hQn y) (by positivity)
    · exact (hQc.div_const _).integrableOn_Icc
    · exact div_le_div_of_nonneg_left (hQn y) (by positivity) (by nlinarith [sq_nonneg y])
  rw [integral_div] at hint
  have hI0 : 0 ≤ ∫ y in Set.Icc (-h) h, Q y := integral_nonneg hQn
  have hx2 : x ^ 2 ≤ h ^ 2 := by
    nlinarith [hx.1, hx.2]
  have key : Q x ≤ 2 * C / h * ∫ y in Set.Icc (-h) h, Q y := by
    have hpos : 0 < x ^ 2 + h ^ 2 := by positivity
    rw [div_le_iff₀ hpos] at h1
    have h2 : C / h * (∫ y in Set.Icc (-h) h, Q y / (y ^ 2 + h ^ 2)) ≤
        C / h * ((∫ y in Set.Icc (-h) h, Q y) / h ^ 2) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    have h3 : C / h * ((∫ y in Set.Icc (-h) h, Q y) / h ^ 2) * (x ^ 2 + h ^ 2) ≤
        C / h * ((∫ y in Set.Icc (-h) h, Q y) / h ^ 2) * (2 * h ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : C / h * ((∫ y in Set.Icc (-h) h, Q y) / h ^ 2) * (2 * h ^ 2) =
        2 * C / h * ∫ y in Set.Icc (-h) h, Q y := by
      field_simp
    nlinarith
  calc ENNReal.ofReal (Q x) ≤ ENNReal.ofReal (2 * C / h * ∫ y in Set.Icc (-h) h, Q y) :=
        ENNReal.ofReal_le_ofReal key
    _ = ENNReal.ofReal (2 * C / h) * ENNReal.ofReal (∫ y in Set.Icc (-h) h, Q y) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := mul_le_mul' le_rfl (slope_ofReal_integral_le Q _ hQn)

/-- The frozen ratio `W` of (38.9) [eq:I9] as a ratio of a linear polynomial in `s`. -/
private theorem slope_W_eq (a d : ι → ℂ) (β e : ℂ) (s : ℝ) :
    slope_W a d β e s = vecSq (slope_Quad (β • d - e • a) a 0 s) / ‖(s : ℂ) - e‖ ^ 2 := by
  rw [slope_W, slope_Quad]
  congr 2
  rw [smul_zero, add_zero, sub_smul]
  abel

/-- (38.5) [eq:I5] for the frozen ratio: `sup_s W ≤ C/α · ∫ W ds` when `α ≤ Im e`, `α ≤ h`. -/
private theorem slope_ratio_sup : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (a d : ι → ℂ)
    (β e : ℂ) (α h : ℝ), 0 < α → α ≤ e.im → α ≤ h → ∀ s ∈ Set.Icc (-h) h,
      ENNReal.ofReal (slope_W a d β e s) ≤
        ENNReal.ofReal (C / α) * ∫⁻ y in Set.Icc (-h) h, ENNReal.ofReal (slope_W a d β e y) := by
  obtain ⟨C, hC, H⟩ := poly_ratio_sup 2
  refine ⟨C, hC, fun ι _ a d β e α h hα hαe hαh s hs => ?_⟩
  have hh : 0 < h := hα.trans_le hαh
  have h1 := H ι (fun α => ![β • d - e • a, a, 0] (α 0)) e α h (-h) h hα hαe hh (by linarith) s hs
  simp only [slope_polyVec_quad, min_eq_right hαh] at h1
  simp only [slope_W_eq]
  calc ENNReal.ofReal (vecSq (slope_Quad (β • d - e • a) a 0 s) / ‖(s : ℂ) - e‖ ^ 2) ≤
      ENNReal.ofReal (C / α * ∫ y in Set.Icc (-h) h,
        vecSq (slope_Quad (β • d - e • a) a 0 y) / ‖(y : ℂ) - e‖ ^ 2) := ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (C / α) * ENNReal.ofReal (∫ y in Set.Icc (-h) h,
        vecSq (slope_Quad (β • d - e • a) a 0 y) / ‖(y : ℂ) - e‖ ^ 2) :=
      ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := mul_le_mul' le_rfl (slope_ofReal_integral_le _ _ fun y =>
        div_nonneg (slope_vecSq_nonneg _) (sq_nonneg _))

/-- `∫_{-h}^{h} y / ((s - x)² + y²) ds ≤ π`. -/
private theorem slope_lorentz (x y h : ℝ) (hy : 0 < y) :
    ∫⁻ s in Set.Icc (-h) h, ENNReal.ofReal (y / ((s - x) ^ 2 + y ^ 2)) ≤
      ENNReal.ofReal Real.pi := by
  set f := fun s : ℝ => y / ((s - x) ^ 2 + y ^ 2) with hf
  have hfc : Continuous f :=
    continuous_const.div (by fun_prop) fun s => by positivity
  have hfn : ∀ s, 0 ≤ f s := fun s => by simp only [hf]; positivity
  rcases le_or_gt (-h) h with hh | hh
  · rw [← ofReal_integral_eq_lintegral_ofReal hfc.integrableOn_Icc (ae_of_all _ hfn)]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh]
    have hderiv : ∀ s ∈ Set.uIcc (-h) h,
        HasDerivAt (fun s => Real.arctan ((s - x) / y)) (f s) s := by
      intro s _
      have h1 := (Real.hasDerivAt_arctan ((s - x) / y)).comp s
        (((hasDerivAt_id s).sub_const x).div_const y)
      have hfs : f s = 1 / (1 + ((s - x) / y) ^ 2) * (1 / y) := by
        simp only [hf]
        field_simp
        ring
      rw [hfs]
      exact h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hfc.intervalIntegrable _ _)]
    linarith [Real.arctan_lt_pi_div_two ((h - x) / y),
      Real.neg_pi_div_two_lt_arctan ((-h - x) / y)]
  · rw [Set.Icc_eq_empty (not_le.mpr hh), Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le

omit [Fintype ι] in
private theorem slope_quad_swap (p q : Fin 3 → ι → ℂ) (s τ : ℝ) :
    slope_Quad (slope_Quad (p 0) (p 1) (p 2) τ) (slope_Quad (q 0) (q 1) (q 2) τ) 0 s =
      slope_Quad (p 0 + (s : ℂ) • q 0) (p 1 + (s : ℂ) • q 1) (p 2 + (s : ℂ) • q 2) τ := by
  funext i
  simp only [slope_Quad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  ring

/-- (38.4) [eq:I4] on the square `[-h, h]²` for `U(s, t) = P₀(t) + s P₁(t)`, `P₀`, `P₁`
quadratic in `t`. -/
private theorem slope_quad_sup2 : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι]
    (p q : Fin 3 → ι → ℂ) (h : ℝ), 0 < h → ∀ s ∈ Set.Icc (-h) h, ∀ τ ∈ Set.Icc (-h) h,
      ENNReal.ofReal (vecSq (slope_Quad (slope_Quad (p 0) (p 1) (p 2) τ)
          (slope_Quad (q 0) (q 1) (q 2) τ) 0 s)) ≤
        ENNReal.ofReal (C / h ^ 2) * ∫⁻ τ' in Set.Icc (-h) h, ∫⁻ s' in Set.Icc (-h) h,
          ENNReal.ofReal (vecSq (slope_Quad (slope_Quad (p 0) (p 1) (p 2) τ')
            (slope_Quad (q 0) (q 1) (q 2) τ') 0 s')) := by
  obtain ⟨C, hC, H⟩ := slope_quad_sup
  refine ⟨C * C, by positivity, fun ι _ p q h hh s hs τ hτ => ?_⟩
  set U := fun s' τ' : ℝ => slope_Quad (slope_Quad (p 0) (p 1) (p 2) τ')
    (slope_Quad (q 0) (q 1) (q 2) τ') 0 s' with hU
  change ENNReal.ofReal (vecSq (U s τ)) ≤ ENNReal.ofReal (C * C / h ^ 2) *
    ∫⁻ τ' in Set.Icc (-h) h, ∫⁻ s' in Set.Icc (-h) h, ENNReal.ofReal (vecSq (U s' τ'))
  have h1 := H ι (slope_Quad (p 0) (p 1) (p 2) τ) (slope_Quad (q 0) (q 1) (q 2) τ) 0 h hh s hs
  have h2 : ∀ s', ENNReal.ofReal (vecSq (U s' τ)) ≤ ENNReal.ofReal (C / h) *
      ∫⁻ τ' in Set.Icc (-h) h, ENNReal.ofReal (vecSq (U s' τ')) := by
    intro s'
    have := H ι (p 0 + (s' : ℂ) • q 0) (p 1 + (s' : ℂ) • q 1) (p 2 + (s' : ℂ) • q 2) h hh τ hτ
    simpa only [hU, slope_quad_swap] using this
  have hUc : Continuous fun z : ℝ × ℝ => ENNReal.ofReal (vecSq (U z.1 z.2)) := by
    refine ENNReal.continuous_ofReal.comp (slope_vecSq_cont ?_)
    simp only [hU, slope_Quad]
    fun_prop
  calc ENNReal.ofReal (vecSq (U s τ)) ≤ ENNReal.ofReal (C / h) *
        ∫⁻ s' in Set.Icc (-h) h, ENNReal.ofReal (vecSq (U s' τ)) := h1
    _ ≤ ENNReal.ofReal (C / h) * ∫⁻ s' in Set.Icc (-h) h, ENNReal.ofReal (C / h) *
        ∫⁻ τ' in Set.Icc (-h) h, ENNReal.ofReal (vecSq (U s' τ')) :=
      mul_le_mul' le_rfl (lintegral_mono fun s' => h2 s')
    _ = ENNReal.ofReal (C / h) * (ENNReal.ofReal (C / h) * ∫⁻ s' in Set.Icc (-h) h,
        ∫⁻ τ' in Set.Icc (-h) h, ENNReal.ofReal (vecSq (U s' τ'))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (C * C / h ^ 2) * ∫⁻ τ' in Set.Icc (-h) h, ∫⁻ s' in Set.Icc (-h) h,
        ENNReal.ofReal (vecSq (U s' τ')) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        lintegral_lintegral_swap hUc.measurable.aemeasurable]
      congr 2
      field_simp

/-- `W ≤ 2‖a‖² + 2|β|² ‖d‖²/|s - e|²`. -/
private theorem slope_W_split (a d : ι → ℂ) (β e : ℂ) (s : ℝ) :
    slope_W a d β e s ≤ 2 * vecSq a + 2 * ‖β‖ ^ 2 * (vecSq d / ‖(s : ℂ) - e‖ ^ 2) := by
  rw [slope_W]
  by_cases hσ : (s : ℂ) - e = 0
  · rw [hσ, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, mul_zero,
      add_zero]
    exact mul_nonneg zero_le_two (slope_vecSq_nonneg _)
  · have hpos : 0 < ‖(s : ℂ) - e‖ ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    have h1 := slope_vecSq_add_le (((s : ℂ) - e) • a) (β • d)
    rw [slope_vecSq_smul, slope_vecSq_smul] at h1
    have : 2 * ‖β‖ ^ 2 * (vecSq d / ‖(s : ℂ) - e‖ ^ 2) * ‖(s : ℂ) - e‖ ^ 2 =
        2 * ‖β‖ ^ 2 * vecSq d := by field_simp
    nlinarith

/-- Where `s = e`, the absorption `‖d‖² ≤ Im e` forces `d = 0`: `‖U‖² = |s - e|² W`. -/
private theorem slope_U_eq (a d : ι → ℂ) (β e : ℂ) (s : ℝ) (hde : vecSq d ≤ e.im) :
    vecSq (((s : ℂ) - e) • a + β • d) = ‖(s : ℂ) - e‖ ^ 2 * slope_W a d β e s := by
  rw [slope_W]
  by_cases hσ : (s : ℂ) - e = 0
  · have he : e = s := (sub_eq_zero.mp hσ).symm
    rw [he, Complex.ofReal_im] at hde
    have hd : d = 0 := by
      have h0 := le_antisymm hde (slope_vecSq_nonneg d)
      exact slope_vecSq_eq_zero h0
    rw [hσ, hd]
    simp [vecSq]
  · have hpos : 0 < ‖(s : ℂ) - e‖ ^ 2 := by positivity
    field_simp

/-- `∫_{-h}^{h} ‖d‖²/|s - e|² ds ≤ π` when `‖d‖² ≤ Im e`. -/
private theorem slope_lorentz_d (d : ι → ℂ) (e : ℂ) (h : ℝ) (hde : vecSq d ≤ e.im) :
    ∫⁻ s in Set.Icc (-h) h, ENNReal.ofReal (vecSq d / ‖(s : ℂ) - e‖ ^ 2) ≤
      ENNReal.ofReal Real.pi := by
  rcases (slope_vecSq_nonneg d).eq_or_lt with h0 | h0
  · simp only [← h0, zero_div, ENNReal.ofReal_zero, lintegral_const, zero_mul]
    exact bot_le
  · have hy : 0 < e.im := h0.trans_le hde
    refine le_trans (lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_)
      (slope_lorentz e.re e.im h hy)
    have hn : ‖(s : ℂ) - e‖ ^ 2 = (s - e.re) ^ 2 + e.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    rw [hn]
    exact div_le_div_of_nonneg_right hde (by positivity)

private theorem slope_norm_le_of_vecSq {v : ι → ℂ} {r : ℝ} (hr : 0 ≤ r) (h : vecSq v ≤ r ^ 2) :
    slope_Norm v ≤ r := by
  rw [← slope_norm_sq] at h
  exact (pow_le_pow_iff_left₀ (slope_norm_nonneg v) hr two_ne_zero).mp h

private theorem slope_U_quad (a d0 g b : ι → ℂ) (β0 e0 : ℂ) (s τ : ℝ) :
    ((s : ℂ) - slope_E b d0 g e0 τ) • a + slope_Beta β0 (b ⬝ᵥ a) τ • slope_D d0 g τ =
      slope_Quad (slope_Quad (β0 • d0 - e0 • a) ((b ⬝ᵥ a) • d0 + β0 • g - (2 * (b ⬝ᵥ d0)) • a)
        ((b ⬝ᵥ a) • g - (b ⬝ᵥ g) • a) τ) (slope_Quad a 0 0 τ) 0 s := by
  funext i
  simp only [slope_Quad, slope_E, slope_Beta, slope_D, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply]
  ring

private theorem slope_e_sub (b d0 g : ι → ℂ) (e0 : ℂ) (τ τ' : ℝ) :
    slope_E b d0 g e0 τ - slope_E b d0 g e0 τ' =
      ((τ : ℂ) - τ') * (2 * (b ⬝ᵥ slope_D d0 g τ') + ((τ : ℂ) - τ') * (b ⬝ᵥ g)) := by
  simp only [slope_E, slope_D, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

private theorem slope_real_sub_norm {h x y : ℝ} (hx : x ∈ Set.Icc (-h) h)
    (hy : y ∈ Set.Icc (-h) h) : ‖((x : ℂ) - y)‖ ≤ 2 * h := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private theorem slope_e_osc {b d0 g : ι → ℂ} {e0 : ℂ} {h τ τs : ℝ} (hb : slope_Norm b = 1)
    (hg : slope_Norm g ≤ 1) (hd : slope_Norm (slope_D d0 g τs) ≤ h) (hτ : τ ∈ Set.Icc (-h) h)
    (hτs : τs ∈ Set.Icc (-h) h) :
    ‖slope_E b d0 g e0 τ - slope_E b d0 g e0 τs‖ ≤ 8 * h ^ 2 := by
  rw [slope_e_sub]
  have h0 : 0 ≤ h := by linarith [hτ.1, hτ.2]
  have h1 := slope_real_sub_norm hτ hτs
  have h2 : ‖b ⬝ᵥ slope_D d0 g τs‖ ≤ h :=
    (slope_dot_le _ _).trans (by rw [hb, one_mul]; exact hd)
  have h3 : ‖b ⬝ᵥ g‖ ≤ 1 := (slope_dot_le _ _).trans (by rw [hb, one_mul]; exact hg)
  have h4 : ‖2 * (b ⬝ᵥ slope_D d0 g τs) + ((τ : ℂ) - τs) * (b ⬝ᵥ g)‖ ≤ 4 * h := by
    have n1 := norm_add_le (2 * (b ⬝ᵥ slope_D d0 g τs)) (((τ : ℂ) - τs) * (b ⬝ᵥ g))
    rw [norm_mul, norm_mul, Complex.norm_ofNat] at n1
    nlinarith [norm_nonneg ((τ : ℂ) - τs), norm_nonneg (b ⬝ᵥ g)]
  rw [norm_mul]
  nlinarith [norm_nonneg ((τ : ℂ) - τs),
    norm_nonneg (2 * (b ⬝ᵥ slope_D d0 g τs) + ((τ : ℂ) - τs) * (b ⬝ᵥ g))]

/-- (38.13) [eq:I13] and (38.14) [eq:I14] on one line: when the slope `‖ΠGb‖` is above
`c_* = 1/1000` and `‖d(t₀)‖ ≤ h/2000` at some `t₀`, each `t_j`-slice of `W` has mass
`≤ C h⁻² ∫∫ W` over `[-h, h]²`. -/
private theorem slope_flat_line : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (a d0 g b : ι → ℂ)
    (β0 e0 : ℂ) (h τs : ℝ), 0 < h → h ≤ 1 → vecSq b = 1 → vecSq g ≤ 1 →
    (1 / 1000 : ℝ) ^ 2 ≤ vecSq g → (∀ τ, vecSq (slope_D d0 g τ) ≤ (slope_E b d0 g e0 τ).im) →
    τs ∈ Set.Icc (-h) h → vecSq (slope_D d0 g τs) ≤ (h / 2000) ^ 2 → ∀ τ ∈ Set.Icc (-h) h,
      ∫⁻ s in Set.Icc (-h) h, ENNReal.ofReal (slope_W a (slope_D d0 g τ)
          (slope_Beta β0 (b ⬝ᵥ a) τ) (slope_E b d0 g e0 τ) s) ≤
        ENNReal.ofReal (C / h ^ 2) * ∫⁻ τ' in Set.Icc (-h) h, ∫⁻ s in Set.Icc (-h) h,
          ENNReal.ofReal (slope_W a (slope_D d0 g τ') (slope_Beta β0 (b ⬝ᵥ a) τ')
            (slope_E b d0 g e0 τ') s) := by
  obtain ⟨C₂, hC₂, H⟩ := slope_quad_sup2
  refine ⟨10 ^ 13 * C₂, by positivity, fun ι _ a d0 g b β0 e0 h τs hh h1 hb hg1 hg0 hIm hτs
    hds τ hτ => ?_⟩
  set E := fun τ' : ℝ => slope_E b d0 g e0 τ' with hE
  set β := fun τ' : ℝ => slope_Beta β0 (b ⬝ᵥ a) τ' with hβ
  set d := fun τ' : ℝ => slope_D d0 g τ' with hd
  set W := fun (s τ' : ℝ) => slope_W a (d τ') (β τ') (E τ') s with hW
  set σ := fun (s τ' : ℝ) => (s : ℂ) - E τ' with hσ
  set U := fun (s τ' : ℝ) => σ s τ' • a + β τ' • d τ' with hU
  change ∫⁻ s in Set.Icc (-h) h, ENNReal.ofReal (W s τ) ≤ ENNReal.ofReal (10 ^ 13 * C₂ / h ^ 2) *
    ∫⁻ τ' in Set.Icc (-h) h, ∫⁻ s in Set.Icc (-h) h, ENNReal.ofReal (W s τ')
  set LW := ∫⁻ τ' in Set.Icc (-h) h, ∫⁻ s in Set.Icc (-h) h, ENNReal.ofReal (W s τ') with hLW
  set LU := ∫⁻ τ' in Set.Icc (-h) h, ∫⁻ s in Set.Icc (-h) h, ENNReal.ofReal (vecSq (U s τ'))
    with hLU
  have hWn : ∀ s τ', 0 ≤ W s τ' := fun s τ' => slope_W_nonneg _ _ _ _ _
  have hWU : ∀ s τ', vecSq (U s τ') = ‖σ s τ'‖ ^ 2 * W s τ' :=
    fun s τ' => slope_U_eq _ _ _ _ _ (hIm τ')
  have hsup : ∀ s ∈ Set.Icc (-h) h, ∀ τ' ∈ Set.Icc (-h) h,
      ENNReal.ofReal (vecSq (U s τ')) ≤ ENNReal.ofReal (C₂ / h ^ 2) * LU := by
    intro s hs τ' hτ'
    have := H ι ![β0 • d0 - e0 • a, (b ⬝ᵥ a) • d0 + β0 • g - (2 * (b ⬝ᵥ d0)) • a,
      (b ⬝ᵥ a) • g - (b ⬝ᵥ g) • a] ![a, 0, 0] h hh s hs τ' hτ'
    have hq : ∀ s' τ'', U s' τ'' = slope_Quad (slope_Quad (β0 • d0 - e0 • a)
        ((b ⬝ᵥ a) • d0 + β0 • g - (2 * (b ⬝ᵥ d0)) • a) ((b ⬝ᵥ a) • g - (b ⬝ᵥ g) • a) τ'')
        (slope_Quad a 0 0 τ'') 0 s' := fun s' τ'' => slope_U_quad _ _ _ _ _ _ _ _
    simp only [hLU, hq]
    exact this
  by_cases hLWt : LW = ⊤
  · rw [hLWt, ENNReal.mul_top (by simp; positivity)]
    exact le_top
  set w := LW.toReal with hw
  have hLWw : LW = ENNReal.ofReal w := (ENNReal.ofReal_toReal hLWt).symm
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  have hbn : slope_Norm b = 1 := by
    have h2 := slope_norm_sq b
    rw [hb] at h2
    nlinarith [slope_norm_nonneg b]
  have hgn : slope_Norm g ≤ 1 := slope_norm_le_of_vecSq zero_le_one (by rw [one_pow]; exact hg1)
  have hgn0 : 1 / 1000 ≤ slope_Norm g := by
    rw [← slope_norm_sq] at hg0
    exact (pow_le_pow_iff_left₀ (by norm_num) (slope_norm_nonneg g) two_ne_zero).mp hg0
  have hdsn : slope_Norm (d τs) ≤ h / 2000 := slope_norm_le_of_vecSq (by positivity) hds
  have hosc : ∀ τ' ∈ Set.Icc (-h) h, ‖E τ' - E τs‖ ≤ 8 * h := fun τ' hτ' =>
    (slope_e_osc hbn hgn (hdsn.trans (by linarith)) hτ' hτs).trans (by nlinarith)
  have hσd : ∀ s ∈ Set.Icc (-h) h, ∀ τ' ∈ Set.Icc (-h) h, ∀ s' ∈ Set.Icc (-h) h,
      ∀ τ'' ∈ Set.Icc (-h) h, ‖σ s τ'‖ ≤ ‖σ s' τ''‖ + 18 * h := by
    intro s hs τ' hτ' s' hs' τ'' hτ''
    have e1 : σ s τ' = σ s' τ'' + ((s : ℂ) - s') - (E τ' - E τs) + (E τ'' - E τs) := by
      simp only [hσ]
      ring
    rw [e1]
    have n1 := norm_add_le (σ s' τ'' + ((s : ℂ) - s') - (E τ' - E τs)) (E τ'' - E τs)
    have n2 := norm_sub_le (σ s' τ'' + ((s : ℂ) - s')) (E τ' - E τs)
    have n3 := norm_add_le (σ s' τ'') ((s : ℂ) - s')
    linarith [slope_real_sub_norm hs hs', hosc τ' hτ', hosc τ'' hτ'']
  have hLUb : ∀ c : ℝ, 0 ≤ c → (∀ s ∈ Set.Icc (-h) h, ∀ τ' ∈ Set.Icc (-h) h,
      ‖σ s τ'‖ ^ 2 ≤ c) → LU ≤ ENNReal.ofReal (c * w) := by
    intro c hc hσc
    rw [ENNReal.ofReal_mul hc, ← hLWw, hLW, hLU, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun τ' hτ' => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun s' hs' => ?_
    rw [← ENNReal.ofReal_mul hc, hWU]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hσc s' hs' τ' hτ') (hWn _ _))
  have hvol : volume (Set.Icc (-h) h) = ENNReal.ofReal (2 * h) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  by_cases hA : ∀ s ∈ Set.Icc (-h) h, ∀ τ' ∈ Set.Icc (-h) h, h ≤ ‖σ s τ'‖
  · have hpt : ∀ s ∈ Set.Icc (-h) h, W s τ ≤ 361 * C₂ / h ^ 2 * w := by
      intro s hs
      have hσp : h ≤ ‖σ s τ‖ := hA s hs τ hτ
      have hσp0 : 0 < ‖σ s τ‖ := hh.trans_le hσp
      have hL := hLUb (361 * ‖σ s τ‖ ^ 2) (by positivity) fun s' hs' τ' hτ' => by
        have h2 := hσd s' hs' τ' hτ' s hs τ hτ
        nlinarith [norm_nonneg (σ s' τ')]
      have h3 := (hsup s hs τ hτ).trans (mul_le_mul' le_rfl hL)
      rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
        hWU] at h3
      have h4 : W s τ * ‖σ s τ‖ ^ 2 ≤ (361 * C₂ / h ^ 2 * w) * ‖σ s τ‖ ^ 2 := by
        have e2 : C₂ / h ^ 2 * (361 * ‖σ s τ‖ ^ 2 * w) =
            (361 * C₂ / h ^ 2 * w) * ‖σ s τ‖ ^ 2 := by ring
        linarith
      exact le_of_mul_le_mul_right h4 (by positivity)
    calc ∫⁻ s in Set.Icc (-h) h, ENNReal.ofReal (W s τ) ≤
        ∫⁻ s in Set.Icc (-h) h, ENNReal.ofReal (361 * C₂ / h ^ 2 * w) :=
          setLIntegral_mono' measurableSet_Icc fun s hs => ENNReal.ofReal_le_ofReal (hpt s hs)
      _ = ENNReal.ofReal (361 * C₂ / h ^ 2 * w * (2 * h)) := by
          rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (10 ^ 13 * C₂ / h ^ 2) * LW := by
          rw [hLWw, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have e2 : 361 * C₂ / h ^ 2 * w * (2 * h) = (C₂ / h ^ 2 * w) * (722 * h) := by ring
          have e3 : 10 ^ 13 * C₂ / h ^ 2 * w = (C₂ / h ^ 2 * w) * 10 ^ 13 := by ring
          rw [e2, e3]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  · push Not at hA
    obtain ⟨s₀, hs₀, τ₀, hτ₀, hlt⟩ := hA
    have hσb : ∀ s ∈ Set.Icc (-h) h, ∀ τ' ∈ Set.Icc (-h) h, ‖σ s τ'‖ ≤ 19 * h :=
      fun s hs τ' hτ' => by linarith [hσd s hs τ' hτ' s₀ hs₀ τ₀ hτ₀]
    have hL := hLUb (361 * h ^ 2) (by positivity) fun s hs τ' hτ' => by
      have h2 := hσb s hs τ' hτ'
      nlinarith [norm_nonneg (σ s τ')]
    set A := 361 * C₂ * w with hAdef
    have hA0 : 0 ≤ A := by positivity
    have hUA : ∀ s ∈ Set.Icc (-h) h, ∀ τ' ∈ Set.Icc (-h) h, vecSq (U s τ') ≤ A := by
      intro s hs τ' hτ'
      have h3 := (hsup s hs τ' hτ').trans (mul_le_mul' le_rfl hL)
      rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
      calc vecSq (U s τ') ≤ C₂ / h ^ 2 * (361 * h ^ 2 * w) := h3
        _ = A := by rw [hAdef]; field_simp
    set R := Real.sqrt A with hRdef
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    have hRA : R ^ 2 = A := Real.sq_sqrt hA0
    have hUR : ∀ s ∈ Set.Icc (-h) h, ∀ τ' ∈ Set.Icc (-h) h, slope_Norm (U s τ') ≤ R :=
      fun s hs τ' hτ' => slope_norm_le_of_vecSq hR0 (by rw [hRA]; exact hUA s hs τ' hτ')
    have hhI : h ∈ Set.Icc (-h) h := ⟨by linarith, le_rfl⟩
    have hhI' : -h ∈ Set.Icc (-h) h := ⟨le_rfl, by linarith⟩
    have h0I : (0 : ℝ) ∈ Set.Icc (-h) h := ⟨by linarith, by linarith⟩
    have ha : slope_Norm a ≤ R / h := by
      have e1 : U h τ - U (-h) τ = ((2 * h : ℝ) : ℂ) • a := by
        simp only [hU, hσ]
        push_cast
        module
      have h2 := slope_norm_sub (U h τ) (U (-h) τ)
      rw [e1, slope_norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)] at h2
      rw [le_div_iff₀ hh]
      linarith [hUR h hhI τ hτ, hUR (-h) hhI' τ hτ]
    have hβd : ∀ τ' ∈ Set.Icc (-h) h, ‖β τ'‖ * slope_Norm (d τ') ≤ 20 * R := by
      intro τ' hτ'
      have e1 : β τ' • d τ' = U 0 τ' - σ 0 τ' • a := by
        simp only [hU]
        abel
      have h2 := slope_norm_sub (U 0 τ') (σ 0 τ' • a)
      rw [← e1, slope_norm_smul, slope_norm_smul] at h2
      have h4 : ‖σ 0 τ'‖ * slope_Norm a ≤ 19 * R := by
        calc ‖σ 0 τ'‖ * slope_Norm a ≤ 19 * h * (R / h) :=
              mul_le_mul (hσb 0 h0I τ' hτ') ha (slope_norm_nonneg _) (by positivity)
          _ = 19 * R := by field_simp
      linarith [hUR 0 h0I τ' hτ']
    obtain ⟨τe, hτe, hτe'⟩ : ∃ τe ∈ Set.Icc (-h) h, h ≤ |τe - τs| := by
      rcases le_or_gt τs 0 with h0 | h0
      · exact ⟨h, hhI, by rw [abs_of_nonneg (by linarith)]; linarith⟩
      · exact ⟨-h, hhI', by rw [abs_of_neg (by linarith [hτs.2])]; linarith⟩
    have hde : h / 2000 ≤ slope_Norm (d τe) := by
      have e1 : d τe - d τs = ((τe - τs : ℝ) : ℂ) • g := by
        simp only [hd, slope_D]
        push_cast
        module
      have h2 := slope_norm_sub (d τe) (d τs)
      rw [e1, slope_norm_smul, Complex.norm_real, Real.norm_eq_abs] at h2
      have h3 : h * (1 / 1000) ≤ |τe - τs| * slope_Norm g :=
        mul_le_mul hτe' hgn0 (by norm_num) (abs_nonneg _)
      linarith
    have hβe : ‖β τe‖ ≤ 40000 * R / h := by
      have h2 := hβd τe hτe
      rw [le_div_iff₀ hh]
      nlinarith [norm_nonneg (β τe)]
    have hRh : R ≤ R / h := by
      rw [le_div_iff₀ hh]
      nlinarith
    have hβτ : ‖β τ‖ ≤ 40002 * R / h := by
      have e1 : β τ = β τe + ((τ : ℂ) - τe) * (b ⬝ᵥ a) := by
        simp only [hβ, slope_Beta]
        ring
      have h2 : ‖b ⬝ᵥ a‖ ≤ R / h := (slope_dot_le b a).trans (by rw [hbn, one_mul]; exact ha)
      have h3 := slope_real_sub_norm hτ hτe
      have h4 := norm_add_le (β τe) (((τ : ℂ) - τe) * (b ⬝ᵥ a))
      rw [norm_mul] at h4
      have h5 : ‖((τ : ℂ) - τe)‖ * ‖b ⬝ᵥ a‖ ≤ 2 * h * (R / h) :=
        mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
      have h6 : 2 * h * (R / h) = 2 * R := by field_simp
      have h7 : 40002 * R / h = 40000 * R / h + 2 * (R / h) := by ring
      rw [e1]
      linarith
    have hsplit : ∀ s, ENNReal.ofReal (W s τ) ≤ ENNReal.ofReal (2 * vecSq a) +
        ENNReal.ofReal (2 * ‖β τ‖ ^ 2) *
          ENNReal.ofReal (vecSq (d τ) / ‖(s : ℂ) - E τ‖ ^ 2) := by
      intro s
      have hv := slope_vecSq_nonneg a
      have hv' := div_nonneg (slope_vecSq_nonneg (d τ)) (sq_nonneg ‖(s : ℂ) - E τ‖)
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (slope_W_split _ _ _ _ _)
    have hreal : 2 * vecSq a * (2 * h) + 2 * ‖β τ‖ ^ 2 * Real.pi ≤ 10 ^ 13 * C₂ / h ^ 2 * w := by
      have hX : vecSq a ≤ A / h ^ 2 := by
        rw [← slope_norm_sq, ← hRA, ← div_pow]
        exact pow_le_pow_left₀ (slope_norm_nonneg a) ha 2
      have hB : ‖β τ‖ ^ 2 ≤ 40002 ^ 2 * (A / h ^ 2) := by
        have := pow_le_pow_left₀ (norm_nonneg _) hβτ 2
        rw [div_pow, mul_pow, hRA] at this
        linarith [show 40002 ^ 2 * A / h ^ 2 = 40002 ^ 2 * (A / h ^ 2) by ring]
      have hAh : 0 ≤ A / h ^ 2 := by positivity
      have hpi := Real.pi_le_four
      have e1 : 10 ^ 13 * C₂ / h ^ 2 * w = (10 ^ 13 / 361) * (A / h ^ 2) := by
        rw [hAdef]; ring
      rw [e1]
      have h2 : 2 * vecSq a * (2 * h) ≤ 4 * (A / h ^ 2) := by
        nlinarith [slope_vecSq_nonneg a]
      have h3 : 2 * ‖β τ‖ ^ 2 * Real.pi ≤ 8 * (40002 ^ 2 * (A / h ^ 2)) := by
        nlinarith [sq_nonneg ‖β τ‖, Real.pi_pos]
      nlinarith
    calc ∫⁻ s in Set.Icc (-h) h, ENNReal.ofReal (W s τ) ≤
        ∫⁻ s in Set.Icc (-h) h, (ENNReal.ofReal (2 * vecSq a) + ENNReal.ofReal (2 * ‖β τ‖ ^ 2) *
          ENNReal.ofReal (vecSq (d τ) / ‖(s : ℂ) - E τ‖ ^ 2)) := lintegral_mono hsplit
      _ = ENNReal.ofReal (2 * vecSq a) * ENNReal.ofReal (2 * h) +
          ENNReal.ofReal (2 * ‖β τ‖ ^ 2) * ∫⁻ s in Set.Icc (-h) h,
            ENNReal.ofReal (vecSq (d τ) / ‖(s : ℂ) - E τ‖ ^ 2) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, hvol,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (2 * vecSq a) * ENNReal.ofReal (2 * h) +
          ENNReal.ofReal (2 * ‖β τ‖ ^ 2) * ENNReal.ofReal Real.pi := by
          gcongr
          exact slope_lorentz_d _ _ _ (hIm τ)
      _ = ENNReal.ofReal (2 * vecSq a * (2 * h) + 2 * ‖β τ‖ ^ 2 * Real.pi) := by
          have hv := slope_vecSq_nonneg a
          have hpi := Real.pi_pos
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (10 ^ 13 * C₂ / h ^ 2) * LW := by
          rw [hLWw, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal hreal

end Poly

/-! ### Perturbations of the deflated inverse, (38.12) [eq:I12] -/

section Pert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem slope_Defl_add (X Y : Matrix ι ι ℂ) (n : ι → ℂ) :
    slope_Defl (X + Y) n = slope_Defl X n + (1 - vecMulVec n n) * Y * (1 - vecMulVec n n) := by
  simp only [slope_Defl, mul_add, add_mul]
  abel

private theorem slope_defl_conj_of {Y : Matrix ι ι ℂ} {n : ι → ℂ} (hY : Yᵀ = Y)
    (hYn : Y *ᵥ n = 0) : (1 - vecMulVec n n) * Y * (1 - vecMulVec n n) = Y := by
  refine slope_mat_ext fun y => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, slope_proj_mulVec n y, mulVec_sub, mulVec_smul, hYn,
    smul_zero, sub_zero, slope_proj_mulVec, slope_dot_sym hY, hYn, zero_dotProduct, zero_smul,
    sub_zero]

omit [DecidableEq ι] in
private theorem slope_N_left {Y : Matrix ι ι ℂ} {n : ι → ℂ} (hY : Yᵀ = Y) (hYn : Y *ᵥ n = 0) :
    vecMulVec n n * Y = 0 := by
  refine slope_mat_ext fun y => ?_
  rw [← mulVec_mulVec, slope_vecMulVec_mulVec, slope_dot_sym hY, hYn, zero_dotProduct, zero_smul,
    zero_mulVec]

omit [DecidableEq ι] in
private theorem slope_N_right {Y : Matrix ι ι ℂ} {n : ι → ℂ} (hYn : Y *ᵥ n = 0) :
    Y * vecMulVec n n = 0 := by
  refine slope_mat_ext fun y => ?_
  rw [← mulVec_mulVec, slope_vecMulVec_mulVec, mulVec_smul, hYn, smul_zero, zero_mulVec]

private theorem slope_inv_sub {A A' : Matrix ι ι ℂ} (hA : IsUnit A.det) (hA' : IsUnit A'.det) :
    A⁻¹ - A'⁻¹ = A⁻¹ * (A' - A) * A'⁻¹ := by
  rw [mul_sub, sub_mul, nonsing_inv_mul A hA, one_mul, mul_assoc, mul_nonsing_inv A' hA', mul_one]

/-- `G - G' = G D G'` when the deflated matrices differ by `D` with `D n = 0`. -/
private theorem slope_invPerp_sub {X X' D : Matrix ι ι ℂ} {n : ι → ℂ}
    (hB : IsUnit (slope_Defl X n).det) (hB' : IsUnit (slope_Defl X' n).det)
    (hD : slope_Defl X' n = slope_Defl X n + D) (hDs : Dᵀ = D) (hDn : D *ᵥ n = 0) :
    slope_InvPerp X n - slope_InvPerp X' n = slope_InvPerp X n * D * slope_InvPerp X' n := by
  have h1 : slope_InvPerp X n - slope_InvPerp X' n = (slope_Defl X n)⁻¹ - (slope_Defl X' n)⁻¹ := by
    simp only [slope_InvPerp]
    abel
  have hND := slope_N_left hDs hDn
  have hDN := slope_N_right hDn
  have h2 : slope_Defl X' n - slope_Defl X n = D := by rw [hD]; abel
  rw [h1, slope_inv_sub hB hB', h2]
  simp only [slope_InvPerp]
  rw [sub_mul _ (vecMulVec n n) D, hND, sub_zero, mul_sub (_ * D) _ (vecMulVec n n),
    Matrix.mul_assoc _ D (vecMulVec n n), hDN, mul_zero, sub_zero]

omit [DecidableEq ι] in
private theorem slope_proj_left {Pi Δ : Matrix ι ι ℂ} (hPiP : Pi * Pi = Pi)
    (hΔP : Pi * Δ * Pi = Δ) : Pi * Δ = Δ := by
  conv_lhs => rw [← hΔP]
  rw [← mul_assoc, ← mul_assoc, hPiP, hΔP]

omit [DecidableEq ι] in
private theorem slope_proj_right {Pi Δ : Matrix ι ι ℂ} (hPiP : Pi * Pi = Pi)
    (hΔP : Pi * Δ * Pi = Δ) : Δ * Pi = Δ := by
  conv_lhs => rw [← hΔP]
  rw [mul_assoc, hPiP, hΔP]

/-- One failing point in the small-slope case of §38.1.3 [step:I3], (38.12) [eq:I12]: with
`‖ΠGb‖ ≤ 1/1000` and the actual test matrix `H̃ + Δ'`, `‖Q d'‖ ≤ 10 ‖d‖` and
`|s - e'| ≤ 100 η ‖d‖²`. -/
private theorem slope_fail_point {M Hf Δ Pi : Matrix ι ι ℂ} {n b : ι → ℂ} {η : ℝ}
    (hnn : n ⬝ᵥ n = 1) (hn : star n = n) (hbn : b ⬝ᵥ n = 0) (hb1 : slope_Norm b = 1)
    (hPis : Piᵀ = Pi) (hPiP : Pi * Pi = Pi) (hPih : Piᴴ = Pi) (hPin : Pi *ᵥ n = 0)
    (hPib : Pi *ᵥ b = b) (hM : Mᵀ = M) (hB : IsUnit (slope_Defl M n).det) (hHf : Hfᵀ = Hf)
    (hHfd : slope_Defl Hf n = slope_Defl M n) (hΔs : Δᵀ = Δ) (hΔn : Δ *ᵥ n = 0)
    (hΔP : Pi * Δ * Pi = Δ) (hΔ7 : resOpLe Δ 7) (hη : 0 < η) (hη1 : η ≤ 1)
    (hXabs : ∀ v, η * vecSq (Pi *ᵥ v) ≤ -(star v ⬝ᵥ ((Hf + Δ) *ᵥ v)).im)
    (hg : slope_Norm (Pi *ᵥ (slope_InvPerp M n *ᵥ b)) ≤ 1 / 1000)
    (hfail : 1 / 40 ≤ η * (b ⬝ᵥ ((Hf + Δ)⁻¹ *ᵥ b)).im) :
    IsUnit (slope_Defl (Hf + Δ) n).det ∧
      slope_Norm (Pi *ᵥ (slope_InvPerp (Hf + Δ) n *ᵥ ((Hf + Δ) *ᵥ n) - n)) ≤
        10 * slope_Norm (Pi *ᵥ (slope_InvPerp M n *ᵥ (Hf *ᵥ n) - n)) ∧
      ‖n ⬝ᵥ ((Hf + Δ) *ᵥ n) - ((Hf + Δ) *ᵥ n) ⬝ᵥ
          (slope_InvPerp (Hf + Δ) n *ᵥ ((Hf + Δ) *ᵥ n))‖ ≤
        100 * η * slope_Norm (Pi *ᵥ (slope_InvPerp M n *ᵥ (Hf *ᵥ n) - n)) ^ 2 := by
  set X := Hf + Δ with hXdef
  set G := slope_InvPerp M n with hGdef
  set G' := slope_InvPerp X n with hG'def
  have hnb : n ⬝ᵥ b = 0 := by rw [dotProduct_comm, hbn]
  have hXs : Xᵀ = X := by rw [hXdef, transpose_add, hHf, hΔs]
  have hB'eq : slope_Defl X n = slope_Defl M n + Δ := by
    rw [hXdef, slope_Defl_add, hHfd, slope_defl_conj_of hΔs hΔn]
  have hB'abs := slope_Defl_absorbs hn hPin hXabs
  have hB' : IsUnit (slope_Defl X n).det :=
    slope_unit_transfer hη hB'abs hB (by rw [hB'eq, add_sub_cancel_left, hΔP])
  obtain ⟨hGn, hGs, hnG, hGP⟩ := slope_InvPerp_spec hM hnn hB
  obtain ⟨hG'n, hG's, hnG', hG'P⟩ := slope_InvPerp_spec hXs hnn hB'
  have hGG' : G - G' = G * Δ * G' := slope_invPerp_sub hB hB' hB'eq hΔs hΔn
  have hPiΔ := slope_proj_left hPiP hΔP
  have hΔPi := slope_proj_right hPiP hΔP
  have hXu : IsUnit X.det := by
    by_contra hcon
    rw [nonsing_inv_apply_not_isUnit X hcon, zero_mulVec, dotProduct_zero, Complex.zero_im,
      mul_zero] at hfail
    norm_num at hfail
  set σ' := n ⬝ᵥ (X *ᵥ n) - (X *ᵥ n) ⬝ᵥ (G' *ᵥ (X *ᵥ n)) with hσ'def
  set v' := G' *ᵥ (X *ᵥ n) - n with hv'def
  set d' := Pi *ᵥ v' with hd'def
  set d := Pi *ᵥ (G *ᵥ (Hf *ᵥ n) - n) with hddef
  have hσ0 : σ' ≠ 0 := slope_schur_ne hXs hnG' hnn hG'P hXu
  obtain ⟨-, hinv⟩ := slope_schur_inv hXs hG's hG'P hσ0
  -- `‖Π G' b‖ ≤ 1/η`
  have hPG'b : slope_Norm (Pi *ᵥ (G' *ᵥ b)) ≤ 1 / η := by
    have h1 := proj_inv_le hη hPiP hPih hB' hB'abs
    have e1 : Pi *ᵥ (G' *ᵥ b) = (Pi * (slope_Defl X n)⁻¹ * Pi) *ᵥ b := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hPib, hG'def, slope_InvPerp, sub_mulVec,
        slope_vecMulVec_mulVec, hnb, zero_smul, sub_zero]
    rw [e1]
    calc _ ≤ 1 / η * slope_Norm b := slope_resOpLe_norm (by positivity) h1 b
      _ = 1 / η := by rw [hb1, mul_one]
  have hPGb0 := slope_norm_nonneg (Pi *ᵥ (G *ᵥ b))
  -- `η |bᵀ G' b| ≤ 8/1000`
  have hbG'b : η * ‖b ⬝ᵥ (G' *ᵥ b)‖ ≤ 8 / 1000 := by
    have e1 : b ⬝ᵥ (G' *ᵥ b) = b ⬝ᵥ (Pi *ᵥ (G *ᵥ b)) -
        (Pi *ᵥ (G *ᵥ b)) ⬝ᵥ (Δ *ᵥ (Pi *ᵥ (G' *ᵥ b))) := by
      have hG' : G' = G - G * Δ * G' := by rw [← hGG']; abel
      have e2 : b ⬝ᵥ (G *ᵥ b) = b ⬝ᵥ (Pi *ᵥ (G *ᵥ b)) := by
        rw [slope_dot_sym hPis, hPib]
      have e3 : b ⬝ᵥ ((G * Δ * G') *ᵥ b) =
          (Pi *ᵥ (G *ᵥ b)) ⬝ᵥ (Δ *ᵥ (Pi *ᵥ (G' *ᵥ b))) := by
        have e5 : Δ *ᵥ (G' *ᵥ b) = Pi *ᵥ (Δ *ᵥ (Pi *ᵥ (G' *ᵥ b))) := by
          conv_rhs => rw [mulVec_mulVec, mulVec_mulVec, hΔP]
        rw [← mulVec_mulVec, ← mulVec_mulVec, slope_dot_sym hGs, e5, slope_dot_sym hPis]
      conv_lhs => rw [hG']
      rw [sub_mulVec, dotProduct_sub, e2, e3]
    rw [e1]
    have n1 := norm_sub_le (b ⬝ᵥ (Pi *ᵥ (G *ᵥ b)))
      ((Pi *ᵥ (G *ᵥ b)) ⬝ᵥ (Δ *ᵥ (Pi *ᵥ (G' *ᵥ b))))
    have n2 : ‖b ⬝ᵥ (Pi *ᵥ (G *ᵥ b))‖ ≤ 1 / 1000 :=
      (slope_dot_le _ _).trans (by rw [hb1, one_mul]; exact hg)
    have n3 : ‖(Pi *ᵥ (G *ᵥ b)) ⬝ᵥ (Δ *ᵥ (Pi *ᵥ (G' *ᵥ b)))‖ ≤ 1 / 1000 * (7 * (1 / η)) := by
      refine (slope_dot_le _ _).trans (mul_le_mul hg ?_ (slope_norm_nonneg _) (by norm_num))
      exact (slope_resOpLe_norm (by norm_num) hΔ7 _).trans
        (mul_le_mul_of_nonneg_left hPG'b (by norm_num))
    have e4 : η * (1 / 1000 + 1 / 1000 * (7 * (1 / η))) = η / 1000 + 7 / 1000 := by
      field_simp
    have h5 : η * ‖b ⬝ᵥ (Pi *ᵥ (G *ᵥ b)) - (Pi *ᵥ (G *ᵥ b)) ⬝ᵥ (Δ *ᵥ (Pi *ᵥ (G' *ᵥ b)))‖ ≤
        η * (1 / 1000 + 1 / 1000 * (7 * (1 / η))) :=
      mul_le_mul_of_nonneg_left (n1.trans (add_le_add n2 n3)) hη.le
    linarith
  -- Schur expansion of the test
  have hvb : v' ⬝ᵥ b = b ⬝ᵥ d' := by
    rw [dotProduct_comm b d', hd'def, ← slope_dot_sym hPis, hPib]
  have hbv : b ⬝ᵥ v' = b ⬝ᵥ d' := by rw [dotProduct_comm, hvb]
  have e2 : b ⬝ᵥ (X⁻¹ *ᵥ b) = b ⬝ᵥ (G' *ᵥ b) + σ'⁻¹ * (b ⬝ᵥ d') * (b ⬝ᵥ d') := by
    rw [hinv b, dotProduct_add, dotProduct_smul, smul_eq_mul, hvb, hbv]
  set Y := ‖b ⬝ᵥ d'‖ with hYdef
  set S := ‖σ'‖ with hSdef
  have hS0 : 0 < S := norm_pos_iff.mpr hσ0
  have hIm : (b ⬝ᵥ (X⁻¹ *ᵥ b)).im ≤ ‖b ⬝ᵥ (G' *ᵥ b)‖ + Y ^ 2 / S := by
    rw [e2, Complex.add_im]
    have h1 := Complex.im_le_norm (b ⬝ᵥ (G' *ᵥ b))
    have h2 := Complex.im_le_norm (σ'⁻¹ * (b ⬝ᵥ d') * (b ⬝ᵥ d'))
    rw [norm_mul, norm_mul, norm_inv] at h2
    have e3 : S⁻¹ * Y * Y = Y ^ 2 / S := by ring
    linarith
  have hSY : S ≤ 60 * η * Y ^ 2 := by
    have h1 : 1 / 40 ≤ η * ‖b ⬝ᵥ (G' *ᵥ b)‖ + η * (Y ^ 2 / S) := by
      have := mul_le_mul_of_nonneg_left hIm hη.le
      linarith
    have h2 : 17 / 1000 ≤ η * (Y ^ 2 / S) := by linarith
    rw [mul_div_assoc', le_div_iff₀ hS0] at h2
    nlinarith
  -- absorption of the actual matrix
  have habs : η * vecSq d' ≤ S := by
    have h1 := hXabs v'
    rw [slope_schur_form hXs hnG' hnn hn hG'P] at h1
    exact h1.trans ((neg_le_abs _).trans (Complex.abs_im_le_norm σ'))
  -- `bᵀ d'` against `‖d‖` and `‖d'‖`
  have hXn : X *ᵥ n = Hf *ᵥ n := by rw [hXdef, add_mulVec, hΔn, add_zero]
  have hvv : (G *ᵥ (Hf *ᵥ n) - n) - v' = G *ᵥ (Δ *ᵥ d') := by
    have e3 : (G *ᵥ (Hf *ᵥ n) - n) - v' = (G - G') *ᵥ (Hf *ᵥ n) := by
      rw [hv'def, hXn, sub_mulVec]
      abel
    have e4 : G' *ᵥ (Hf *ᵥ n) = v' + n := by
      rw [hv'def, hXn]
      abel
    rw [e3, hGG', ← mulVec_mulVec, ← mulVec_mulVec, e4, mulVec_add, hΔn, add_zero, hd'def,
      mulVec_mulVec v' Δ Pi, hΔPi]
  have hbd' : Y ≤ slope_Norm d + 7 / 1000 * slope_Norm d' := by
    have e3 : b ⬝ᵥ d' = b ⬝ᵥ d - (Pi *ᵥ (G *ᵥ b)) ⬝ᵥ (Δ *ᵥ d') := by
      rw [← hbv]
      have e5 : v' = (G *ᵥ (Hf *ᵥ n) - n) - G *ᵥ (Δ *ᵥ d') := by rw [← hvv]; abel
      have e6 : b ⬝ᵥ (G *ᵥ (Δ *ᵥ d')) = (Pi *ᵥ (G *ᵥ b)) ⬝ᵥ (Δ *ᵥ d') := by
        have e8 : Δ *ᵥ d' = Pi *ᵥ (Δ *ᵥ d') := by rw [mulVec_mulVec d' Pi Δ, hPiΔ]
        conv_lhs => rw [slope_dot_sym hGs, e8, slope_dot_sym hPis]
      have e7 : b ⬝ᵥ (G *ᵥ (Hf *ᵥ n) - n) = b ⬝ᵥ d := by
        rw [hddef, slope_dot_sym hPis, hPib]
      conv_lhs => rw [e5]
      rw [dotProduct_sub, e6, e7]
    rw [hYdef, e3]
    have n1 := norm_sub_le (b ⬝ᵥ d) ((Pi *ᵥ (G *ᵥ b)) ⬝ᵥ (Δ *ᵥ d'))
    have n2 : ‖b ⬝ᵥ d‖ ≤ slope_Norm d := (slope_dot_le _ _).trans (by rw [hb1, one_mul])
    have n3 : ‖(Pi *ᵥ (G *ᵥ b)) ⬝ᵥ (Δ *ᵥ d')‖ ≤ 1 / 1000 * (7 * slope_Norm d') :=
      (slope_dot_le _ _).trans (mul_le_mul hg (slope_resOpLe_norm (by norm_num) hΔ7 _)
        (slope_norm_nonneg _) (by norm_num))
    linarith
  -- the real inequalities
  have hD0 := slope_norm_nonneg d
  have hD'0 := slope_norm_nonneg d'
  have hY0 : 0 ≤ Y := norm_nonneg _
  have hD'sq : vecSq d' = slope_Norm d' ^ 2 := (slope_norm_sq d').symm
  have h1 : slope_Norm d' ^ 2 ≤ 60 * Y ^ 2 := by
    have := habs.trans hSY
    rw [hD'sq] at this
    nlinarith
  have h2 : slope_Norm d' ≤ 10 * slope_Norm d := by
    by_contra hc
    push Not at hc
    have h3 : Y < 107 / 1000 * slope_Norm d' := by linarith
    nlinarith
  refine ⟨hB', h2, ?_⟩
  have h4 : Y ≤ 107 / 100 * slope_Norm d := by linarith
  calc S ≤ 60 * η * Y ^ 2 := hSY
    _ ≤ 60 * η * (107 / 100 * slope_Norm d) ^ 2 := by gcongr
    _ ≤ 100 * η * slope_Norm d ^ 2 := by nlinarith [sq_nonneg (slope_Norm d)]

/-- Two failing points on one `s`-line, small-slope case of §38.1.3 [step:I3]: a shift `δ` of
`s` moves `s - e'` by `δ (1 + d₂'ᵀ F d₁')`, so `|δ| ≤ 400 η ‖d‖²`. -/
private theorem slope_fail_pair {X₁ X₂ E Pi : Matrix ι ι ℂ} {n : ι → ℂ} {δ η D : ℝ}
    (hnn : n ⬝ᵥ n = 1) (hn : star n = n) (hX₂ : X₂ᵀ = X₂) (hX : X₁ = X₂ + (δ : ℂ) • E)
    (hE : Eᵀ = E) (hEn : E *ᵥ n = n) (hE1 : resOpLe E 1) (hPis : Piᵀ = Pi) (hPin : Pi *ᵥ n = 0)
    (hPF : Pi * (E - vecMulVec n n) * Pi = E - vecMulVec n n)
    (hB₁ : IsUnit (slope_Defl X₁ n).det) (hB₂ : IsUnit (slope_Defl X₂ n).det)
    (hd₁ : slope_Norm (Pi *ᵥ (slope_InvPerp X₁ n *ᵥ (X₁ *ᵥ n) - n)) ≤ 10 * D)
    (hd₂ : slope_Norm (Pi *ᵥ (slope_InvPerp X₂ n *ᵥ (X₂ *ᵥ n) - n)) ≤ 10 * D)
    (hσ₁ : ‖n ⬝ᵥ (X₁ *ᵥ n) - (X₁ *ᵥ n) ⬝ᵥ (slope_InvPerp X₁ n *ᵥ (X₁ *ᵥ n))‖ ≤ 100 * η * D ^ 2)
    (hσ₂ : ‖n ⬝ᵥ (X₂ *ᵥ n) - (X₂ *ᵥ n) ⬝ᵥ (slope_InvPerp X₂ n *ᵥ (X₂ *ᵥ n))‖ ≤ 100 * η * D ^ 2)
    (hD : 400 * D ^ 2 ≤ 1) (hD0 : 0 ≤ D) : |δ| ≤ 400 * η * D ^ 2 := by
  set N := vecMulVec n n with hN
  set F := E - N with hF
  have hFeq : (1 - N) * E * (1 - N) = F := by
    refine slope_mat_ext fun y => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hN, slope_proj_mulVec n y, mulVec_sub, mulVec_smul, hEn,
      slope_proj_mulVec, hF, sub_mulVec, slope_vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
      slope_dot_sym hE, hEn, hnn, smul_eq_mul, mul_one, sub_self, zero_smul, sub_zero]
  have hFs : Fᵀ = F := by rw [hF, transpose_sub, hE, hN, transpose_vecMulVec]
  have hFn : F *ᵥ n = 0 := by
    rw [hF, sub_mulVec, hEn, hN, slope_vecMulVec_mulVec, hnn, one_smul, sub_self]
  have hX₁s : X₁ᵀ = X₁ := by rw [hX, transpose_add, transpose_smul, hX₂, hE]
  have hdefl : slope_Defl X₁ n = slope_Defl X₂ n + (δ : ℂ) • F := by
    rw [hX, slope_Defl_add, Matrix.mul_smul, Matrix.smul_mul, hFeq]
  obtain ⟨hG₁n, hG₁s, hnG₁, -⟩ := slope_InvPerp_spec hX₁s hnn hB₁
  obtain ⟨hG₂n, hG₂s, hnG₂, -⟩ := slope_InvPerp_spec hX₂ hnn hB₂
  set G₁ := slope_InvPerp X₁ n with hG₁
  set G₂ := slope_InvPerp X₂ n with hG₂
  have hGd : G₂ - G₁ = G₂ * ((δ : ℂ) • F) * G₁ :=
    slope_invPerp_sub hB₂ hB₁ hdefl (by rw [transpose_smul, hFs])
      (by rw [smul_mulVec, hFn, smul_zero])
  set p := X₂ *ᵥ n with hp
  have hp1 : X₁ *ᵥ n = p + (δ : ℂ) • n := by rw [hX, add_mulVec, smul_mulVec, hEn]
  have hG₁p : G₁ *ᵥ (X₁ *ᵥ n) = G₁ *ᵥ p := by
    rw [hp1, mulVec_add, mulVec_smul, hG₁n, smul_zero, add_zero]
  set d₁ := Pi *ᵥ (G₁ *ᵥ (X₁ *ᵥ n) - n) with hd₁def
  set d₂ := Pi *ᵥ (G₂ *ᵥ p - n) with hd₂def
  have hPd₁ : Pi *ᵥ (G₁ *ᵥ p) = d₁ := by rw [hd₁def, hG₁p, mulVec_sub, hPin, sub_zero]
  have hPd₂ : Pi *ᵥ (G₂ *ᵥ p) = d₂ := by rw [hd₂def, mulVec_sub, hPin, sub_zero]
  set w := d₂ ⬝ᵥ (F *ᵥ d₁) with hw
  have key : (n ⬝ᵥ (X₁ *ᵥ n) - (X₁ *ᵥ n) ⬝ᵥ (G₁ *ᵥ (X₁ *ᵥ n))) -
      (n ⬝ᵥ (X₂ *ᵥ n) - (X₂ *ᵥ n) ⬝ᵥ (G₂ *ᵥ (X₂ *ᵥ n))) = (δ : ℂ) * (1 + w) := by
    have e1 : p ⬝ᵥ ((G₂ - G₁) *ᵥ p) = (δ : ℂ) * w := by
      rw [hGd, ← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_smul, dotProduct_smul,
        slope_dot_sym hG₂s, ← hPF, ← mulVec_mulVec, ← mulVec_mulVec, slope_dot_sym hPis, hPd₂,
        hPd₁, smul_eq_mul]
    have e2 : p ⬝ᵥ ((G₂ - G₁) *ᵥ p) = p ⬝ᵥ (G₂ *ᵥ p) - p ⬝ᵥ (G₁ *ᵥ p) := by
      rw [sub_mulVec, dotProduct_sub]
    rw [hG₁p, hp1, ← hp, add_dotProduct, smul_dotProduct, hnG₁, dotProduct_add, dotProduct_smul,
      hnn, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, mul_one]
    linear_combination -(e1.symm.trans e2)
  have hn1 : slope_Norm n = 1 := by
    have h1 := slope_star_dot_self n
    rw [hn, hnn] at h1
    have h3 : vecSq n = 1 := by exact_mod_cast h1.symm
    have h2 := slope_norm_sq n
    rw [h3] at h2
    nlinarith [slope_norm_nonneg n]
  have hFnorm : ∀ y, slope_Norm (F *ᵥ y) ≤ 2 * slope_Norm y := by
    intro y
    rw [hF, sub_mulVec]
    have h1 := slope_norm_sub (E *ᵥ y) (N *ᵥ y)
    have h2 := slope_resOpLe_norm zero_le_one hE1 y
    have h3 : slope_Norm (N *ᵥ y) ≤ slope_Norm y := by
      rw [hN, slope_vecMulVec_mulVec, slope_norm_smul]
      have := slope_dot_le n y
      rw [hn1] at this ⊢
      linarith
    linarith
  have hwb : ‖w‖ ≤ 1 / 2 := by
    have h1 := slope_dot_le d₂ (F *ᵥ d₁)
    have h2 := hFnorm d₁
    have h3 : slope_Norm d₂ * slope_Norm (F *ᵥ d₁) ≤ 10 * D * (2 * (10 * D)) :=
      mul_le_mul hd₂ (h2.trans (by linarith)) (slope_norm_nonneg _) (by positivity)
    rw [hw]
    nlinarith
  have hn1w : 1 / 2 ≤ ‖1 + w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-w)
    simp only [norm_neg, norm_one, sub_neg_eq_add] at this
    linarith
  have hk := congrArg norm key
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hk
  have h1 := norm_sub_le (n ⬝ᵥ (X₁ *ᵥ n) - (X₁ *ᵥ n) ⬝ᵥ (G₁ *ᵥ (X₁ *ᵥ n)))
    (n ⬝ᵥ (X₂ *ᵥ n) - (X₂ *ᵥ n) ⬝ᵥ (G₂ *ᵥ (X₂ *ᵥ n)))
  rw [hk] at h1
  have h2 : |δ| * (1 / 2) ≤ |δ| * ‖1 + w‖ := mul_le_mul_of_nonneg_left hn1w (abs_nonneg _)
  linarith

end Pert

/-! ### The frozen and the actual matrices on the tested line, §38.1.3 [step:I3] -/

section Tested

private theorem slope_defl_N {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℂ}
    (hnn : n ⬝ᵥ n = 1) (c : ℂ) :
    (1 - vecMulVec n n) * (c • vecMulVec n n) * (1 - vecMulVec n n) = 0 := by
  refine slope_mat_ext fun y => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, slope_proj_mulVec n y, smul_mulVec,
    slope_vecMulVec_mulVec, dotProduct_sub, dotProduct_smul, hnn, smul_eq_mul, mul_one, sub_self,
    zero_smul, smul_zero, mulVec_zero, zero_mulVec]

private theorem slope_defl_cross {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℂ}
    (hnn : n ⬝ᵥ n = 1) (b : ι → ℂ) (c : ℂ) :
    (1 - vecMulVec n n) * (c • (vecMulVec n b + vecMulVec b n)) * (1 - vecMulVec n n) = 0 := by
  refine slope_mat_ext fun y => ?_
  have hw : n ⬝ᵥ (y - (n ⬝ᵥ y) • n) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, hnn, smul_eq_mul, mul_one, sub_self]
  rw [← mulVec_mulVec, ← mulVec_mulVec, slope_proj_mulVec n y, smul_mulVec, add_mulVec,
    slope_vecMulVec_mulVec, slope_vecMulVec_mulVec, hw, zero_smul, add_zero, smul_smul,
    mulVec_smul, slope_proj_mulVec, hnn, one_smul, sub_self, smul_zero, zero_mulVec]

private theorem slope_diag_resOpLe {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) : resOpLe (Matrix.diagonal f) 1 := by
  intro u
  rw [one_pow, one_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hf i))

private theorem slope_resOpLe_mono {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} {t t' : ℝ}
    (ht : 0 ≤ t) (htt : t ≤ t') (hA : resOpLe A t) : resOpLe A t' :=
  slope_resOpLe_of_norm fun v => (slope_resOpLe_norm ht hA v).trans
    (mul_le_mul_of_nonneg_right htt (slope_norm_nonneg v))

private theorem slope_ham_transpose {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hT : Tᵀ = T)
    (fr : LayerFrame) (u : Fin 4 × Fin 3 → ℝ) : (slope_Ham T fr u)ᵀ = slope_Ham T fr u := by
  rw [slope_Ham, cornerHam, transpose_sub, transpose_add, hT, diagonal_transpose, transpose_smul,
    slope_proj_transpose]

private theorem slope_nn_self (ν : Fin 4) : slope_Normal (m := m) ν ⬝ᵥ slope_Normal ν = 1 := by
  simp [slope_nn]

private theorem slope_frozen_transpose {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hT : Tᵀ = T)
    (fr : LayerFrame) (x : Fin 4 × Fin 3 → ℝ) (ν : Fin 4) (j : Fin 2) (s τ : ℝ) :
    (slope_Frozen T fr x ν j s τ)ᵀ = slope_Frozen T fr x ν j s τ := by
  rw [slope_Frozen, transpose_add, transpose_add, transpose_smul, transpose_smul,
    transpose_vecMulVec, slope_cross_transpose, slope_ham_transpose hT]

private theorem slope_frozen_defl (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (x : Fin 4 × Fin 3 → ℝ) (ν : Fin 4) (j : Fin 2) (s τ : ℝ) :
    slope_Defl (slope_Frozen T fr x ν j s τ) (slope_Normal ν) =
      slope_Defl (slope_Ham T fr (slope_Line x ν j 0 0)) (slope_Normal ν) := by
  rw [slope_Frozen, slope_Defl_add, slope_Defl_add, slope_defl_N (slope_nn_self ν), slope_Cross,
    slope_defl_cross (slope_nn_self ν), add_zero, add_zero]

/-- The actual test matrix `H - iΠ₀ - iηQ` is `H̃ + Δ'` with `Δ' = K + i(1 - η)Q`. -/
private theorem slope_act_eq (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (x : Fin 4 × Fin 3 → ℝ) (ν : Fin 4) (j : Fin 2) (s τ η : ℝ) :
    cornerHam T fr (slope_Line x ν j s τ) - Complex.I • singleProj -
        (Complex.I * η) • planeProj fr =
      slope_Frozen T fr x ν j s τ +
        (slope_K fr ν j s τ + (Complex.I * (1 - η)) • planeProj fr) := by
  have h := slope_ham_line T fr x ν j s τ
  rw [slope_Ham] at h
  rw [eq_sub_iff_add_eq.mpr h.symm, planeProj]
  module

private theorem slope_act_transpose (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) (s τ η : ℝ) :
    (slope_K (m := m) fr ν j s τ + (Complex.I * (1 - η)) • planeProj fr)ᵀ =
      slope_K fr ν j s τ + (Complex.I * (1 - η)) • planeProj fr := by
  rw [transpose_add, transpose_smul, slope_K_transpose, slope_plane_transpose]

private theorem slope_act_normal (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) (s τ η : ℝ)
    (μ : Fin 4) :
    (slope_K (m := m) fr ν j s τ + (Complex.I * (1 - η)) • planeProj fr) *ᵥ slope_Normal μ = 0 := by
  rw [add_mulVec, slope_K_normal, smul_mulVec, slope_plane_normal, smul_zero, add_zero]

private theorem slope_act_norm (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) {s τ η h : ℝ}
    (hh : h ≤ 1) (hs : s ∈ Set.Icc (-h) h) (hτ : τ ∈ Set.Icc (-h) h) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) :
    resOpLe (slope_K (m := m) fr ν j s τ + (Complex.I * (1 - η)) • planeProj fr) 7 := by
  refine slope_resOpLe_of_norm fun y => ?_
  have hK := slope_resOpLe_norm (by positivity) (slope_K_norm (m := m) fr ν j s τ) y
  have hQ := slope_resOpLe_norm zero_le_one
    (slope_proj_resOpLe (slope_plane_conj (m := m) fr) (slope_plane_idem fr)) y
  have hs' : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hτ' : |τ| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hc : ‖Complex.I * ((1 - η : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith
  have hy := slope_norm_nonneg y
  rw [add_mulVec, smul_mulVec]
  refine (slope_norm_add _ _).trans ?_
  rw [slope_norm_smul]
  have e1 : (Complex.I * (1 - (η : ℂ))) = Complex.I * ((1 - η : ℝ) : ℂ) := by push_cast; ring
  rw [e1]
  have h1 : ‖Complex.I * ((1 - η : ℝ) : ℂ)‖ * slope_Norm (planeProj fr *ᵥ y) ≤
      1 * (1 * slope_Norm y) :=
    mul_le_mul hc hQ (slope_norm_nonneg _) zero_le_one
  have h2 : (2 * |s| + 4 * |τ|) * slope_Norm y ≤ 6 * slope_Norm y :=
    mul_le_mul_of_nonneg_right (by linarith) hy
  linarith

/-- The shift matrix `I_ν` of the slot `s` of the triple `ν`. -/
def slope_Shift (ν : Fin 4) : Matrix (LayerIdx m) (LayerIdx m) ℂ :=
  Matrix.diagonal fun p => ((slope_One ν p : ℝ) : ℂ)

private theorem slope_shift_transpose (ν : Fin 4) : (slope_Shift (m := m) ν)ᵀ = slope_Shift ν := by
  rw [slope_Shift, diagonal_transpose]

private theorem slope_shift_normal (ν μ : Fin 4) :
    slope_Shift (m := m) ν *ᵥ slope_Normal μ = if μ = ν then slope_Normal ν else 0 := by
  funext p
  rcases p with i | ⟨μ', a⟩
  · simp [slope_Shift, mulVec_diagonal, slope_Normal]
    split_ifs <;> simp
  · by_cases h1 : μ = ν
    · subst h1
      by_cases h2 : μ' = μ
      · subst h2
        simp [slope_Shift, mulVec_diagonal, slope_Normal, slope_One]
      · simp [slope_Shift, mulVec_diagonal, slope_Normal, slope_One, h2]
    · by_cases h2 : μ' = μ
      · subst h2
        simp [slope_Shift, mulVec_diagonal, slope_Normal, slope_One, h1]
      · simp [slope_Shift, mulVec_diagonal, slope_Normal, h1, h2]

private theorem slope_shift_norm (ν : Fin 4) : resOpLe (slope_Shift (m := m) ν) 1 := by
  refine slope_diag_resOpLe _ fun p => ?_
  rcases p with i | ⟨μ, a⟩
  · simp [slope_One]
  · simp only [slope_One, Sum.elim_inr]
    split_ifs <;> simp

private theorem slope_act_shift (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (x : Fin 4 × Fin 3 → ℝ) (ν : Fin 4) (j : Fin 2) (s₁ s₂ τ η : ℝ) :
    cornerHam T fr (slope_Line x ν j s₁ τ) - Complex.I • singleProj -
        (Complex.I * η) • planeProj fr =
      (cornerHam T fr (slope_Line x ν j s₂ τ) - Complex.I • singleProj -
        (Complex.I * η) • planeProj fr) + ((s₁ - s₂ : ℝ) : ℂ) • slope_Shift ν := by
  rw [slope_cornerHam_line, slope_cornerHam_line (s := s₂)]
  have h : Matrix.diagonal (fun p => ((s₁ * slope_One ν p + τ * slope_Dj fr ν j p : ℝ) : ℂ)) =
      Matrix.diagonal (fun p => ((s₂ * slope_One ν p + τ * slope_Dj fr ν j p : ℝ) : ℂ)) +
        ((s₁ - s₂ : ℝ) : ℂ) • slope_Shift (m := m) ν := by
    rw [slope_Shift, ← diagonal_smul, diagonal_add]
    congr 1
    funext p
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [h]
  abel

private theorem slope_shift_supp (fr : LayerFrame) (ν : Fin 4) :
    layerProj fr * (slope_Shift (m := m) ν - vecMulVec (slope_Normal ν) (slope_Normal ν)) *
      layerProj fr = slope_Shift ν - vecMulVec (slope_Normal ν) (slope_Normal ν) := by
  refine slope_supp fr ?_ fun μ => ?_
  · rw [transpose_sub, slope_shift_transpose, transpose_vecMulVec]
  · rw [sub_mulVec, slope_shift_normal, slope_vecMulVec_mulVec, slope_nn]
    by_cases h : μ = ν
    · subst h
      simp
    · simp [h, Ne.symm h]

/-- The comparison (38.2) [eq:I2] of `ρ₀` with the frozen weight on `[-h, h]²`, factor `7²`. -/
private theorem slope_compare {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hP : IsPassive T)
    (fr : LayerFrame) (x : Fin 4 × Fin 3 → ℝ) (ν : Fin 4) (j : Fin 2) (k : LayerIdx m → ℂ)
    {h s τ : ℝ} (hh : h ≤ 1) (hs : s ∈ Set.Icc (-h) h) (hτ : τ ∈ Set.Icc (-h) h) :
    cornerWeight T fr k (slope_Line x ν j s τ) ≤
        49 * vecSq (layerProj fr *ᵥ ((slope_Frozen T fr x ν j s τ)⁻¹ *ᵥ k)) ∧
      vecSq (layerProj fr *ᵥ ((slope_Frozen T fr x ν j s τ)⁻¹ *ᵥ k)) ≤
        49 * cornerWeight T fr k (slope_Line x ν j s τ) := by
  set A₂ := slope_Ham T fr (slope_Line x ν j s τ) with hA₂
  set A₁ := slope_Frozen T fr x ν j s τ with hA₁
  have hw : cornerWeight T fr k (slope_Line x ν j s τ) = vecSq (layerProj fr *ᵥ (A₂⁻¹ *ᵥ k)) :=
    rfl
  rw [hw]
  have habs₂ : AbsorbsOn A₂ (layerProj fr) 1 := slope_absorb_ham fr hP _
  have habs₁ : AbsorbsOn A₁ (layerProj fr) 1 := by
    intro y
    have h1 := slope_absorb_ham fr hP (slope_Line x ν j s τ) y
    have h2 := slope_im_herm (slope_K_conj fr ν j s τ) y
    have e1 : A₂ = A₁ + slope_K fr ν j s τ := slope_ham_line T fr x ν j s τ
    change 1 * vecSq (layerProj fr *ᵥ y) ≤ -(star y ⬝ᵥ (A₂ *ᵥ y)).im at h1
    rw [e1, add_mulVec, dotProduct_add, Complex.add_im, h2, add_zero] at h1
    exact h1
  have hs' : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hτ' : |τ| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hK : resOpLe (slope_K fr ν j s τ) 6 :=
    slope_resOpLe_mono (by positivity) (by linarith) (slope_K_norm (m := m) fr ν j s τ)
  have hdiff : A₂ - A₁ = layerProj fr * slope_K fr ν j s τ * layerProj fr := by
    rw [hA₂, slope_ham_line, add_sub_cancel_left, slope_K_supp]
  by_cases h₁ : IsUnit A₁.det
  · have h₂ : IsUnit A₂.det := slope_unit_transfer one_pos habs₂ h₁ hdiff
    have := weight_compare (by norm_num) (slope_proj_idem fr) (slope_proj_conj fr) h₁ h₂ habs₁
      habs₂ hdiff hK k
    norm_num at this
    simpa only [mulVec_mulVec] using this
  · have h₂ : ¬IsUnit A₂.det := by
      intro h₂
      refine h₁ (slope_unit_transfer (D := -slope_K fr ν j s τ) one_pos habs₁ h₂ ?_)
      rw [← neg_sub, hdiff, Matrix.mul_neg, Matrix.neg_mul]
    rw [nonsing_inv_apply_not_isUnit _ h₁, nonsing_inv_apply_not_isUnit _ h₂]
    simp [vecSq]

/-- The small-slope case of §38.1.3 [step:I3], (38.12) [eq:I12]: on an `s`-line with
`‖ΠGb‖ ≤ 1/1000` and `400 ‖d‖² ≤ 1`, two failing points are within `400 η ‖d‖²`. -/
private theorem slope_small_line {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hT : Tᵀ = T)
    (hP : IsPassive T) (fr : LayerFrame) (x : Fin 4 × Fin 3 → ℝ) (ν : Fin 4) (j : Fin 2)
    {h η τ s₁ s₂ D : ℝ} (hh : h ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) (hτ : τ ∈ Set.Icc (-h) h)
    (hs₁ : s₁ ∈ Set.Icc (-h) h) (hs₂ : s₂ ∈ Set.Icc (-h) h)
    (hB : IsUnit (slope_Defl (slope_Ham T fr (slope_Line x ν j 0 0)) (slope_Normal ν)).det)
    (hg : slope_Norm (layerProj fr *ᵥ (slope_InvPerp (slope_Ham T fr (slope_Line x ν j 0 0))
      (slope_Normal ν) *ᵥ testVec fr ν j)) ≤ 1 / 1000)
    (hD : ∀ s, slope_Norm (layerProj fr *ᵥ (slope_InvPerp (slope_Ham T fr (slope_Line x ν j 0 0))
      (slope_Normal ν) *ᵥ (slope_Frozen T fr x ν j s τ *ᵥ slope_Normal ν) - slope_Normal ν)) = D)
    (hD1 : 400 * D ^ 2 ≤ 1) (hf₁ : TestFails T fr (slope_Line x ν j s₁ τ) η ν j)
    (hf₂ : TestFails T fr (slope_Line x ν j s₂ τ) η ν j) :
    |s₁ - s₂| ≤ 400 * η * D ^ 2 := by
  set M := slope_Ham T fr (slope_Line x ν j 0 0) with hMdef
  set n := slope_Normal (m := m) ν with hndef
  set b := testVec (m := m) fr ν j with hbdef
  set Pi := layerProj (m := m) fr with hPidef
  have hnn : n ⬝ᵥ n = 1 := slope_nn_self ν
  have hn : star n = n := slope_star_normal ν
  have hbn : b ⬝ᵥ n = 0 := slope_rn fr ν ν j
  have hb1 : slope_Norm b = 1 := slope_testVec_norm fr ν j
  have hPis : Piᵀ = Pi := slope_proj_transpose fr
  have hPiP : Pi * Pi = Pi := slope_proj_idem fr
  have hPih : Piᴴ = Pi := slope_proj_conj fr
  have hPin : Pi *ᵥ n = 0 := slope_proj_normal fr ν
  have hPib : Pi *ᵥ b = b := slope_proj_testVec fr ν j
  have hM : Mᵀ = M := slope_ham_transpose hT fr _
  have hpoint : ∀ s ∈ Set.Icc (-h) h, TestFails T fr (slope_Line x ν j s τ) η ν j →
      IsUnit (slope_Defl (slope_Frozen T fr x ν j s τ +
          (slope_K fr ν j s τ + (Complex.I * (1 - η)) • planeProj fr)) n).det ∧
        slope_Norm (Pi *ᵥ (slope_InvPerp (slope_Frozen T fr x ν j s τ +
          (slope_K fr ν j s τ + (Complex.I * (1 - η)) • planeProj fr)) n *ᵥ
          ((slope_Frozen T fr x ν j s τ + (slope_K fr ν j s τ +
            (Complex.I * (1 - η)) • planeProj fr)) *ᵥ n) - n)) ≤ 10 * D ∧
        ‖n ⬝ᵥ ((slope_Frozen T fr x ν j s τ + (slope_K fr ν j s τ +
            (Complex.I * (1 - η)) • planeProj fr)) *ᵥ n) -
          ((slope_Frozen T fr x ν j s τ + (slope_K fr ν j s τ +
            (Complex.I * (1 - η)) • planeProj fr)) *ᵥ n) ⬝ᵥ
          (slope_InvPerp (slope_Frozen T fr x ν j s τ + (slope_K fr ν j s τ +
            (Complex.I * (1 - η)) • planeProj fr)) n *ᵥ
            ((slope_Frozen T fr x ν j s τ + (slope_K fr ν j s τ +
              (Complex.I * (1 - η)) • planeProj fr)) *ᵥ n))‖ ≤ 100 * η * D ^ 2 := by
    intro s hs hf
    have hact := slope_act_eq T fr x ν j s τ η
    have hXabs : ∀ v, η * vecSq (Pi *ᵥ v) ≤ -(star v ⬝ᵥ ((slope_Frozen T fr x ν j s τ +
        (slope_K fr ν j s τ + (Complex.I * (1 - η)) • planeProj fr)) *ᵥ v)).im := by
      intro v
      rw [← hact]
      exact slope_absorb_act fr hP _ hη1 v
    have hfail : 1 / 40 ≤ η * (b ⬝ᵥ ((slope_Frozen T fr x ν j s τ +
        (slope_K fr ν j s τ + (Complex.I * (1 - η)) • planeProj fr))⁻¹ *ᵥ b)).im := by
      rw [← hact]
      exact hf
    have := slope_fail_point hnn hn hbn hb1 hPis hPiP hPih hPin hPib hM hB
      (slope_frozen_transpose hT fr x ν j s τ) (slope_frozen_defl T fr x ν j s τ)
      (slope_act_transpose fr ν j s τ η) (slope_act_normal fr ν j s τ η ν)
      (slope_supp fr (slope_act_transpose fr ν j s τ η) (slope_act_normal fr ν j s τ η))
      (slope_act_norm fr ν j hh hs hτ hη.le hη1) hη hη1 hXabs hg hfail
    rw [hD s] at this
    exact this
  obtain ⟨hB₁, hd₁, hσ₁⟩ := hpoint s₁ hs₁ hf₁
  obtain ⟨hB₂, hd₂, hσ₂⟩ := hpoint s₂ hs₂ hf₂
  have hX : slope_Frozen T fr x ν j s₁ τ + (slope_K fr ν j s₁ τ +
      (Complex.I * (1 - η)) • planeProj fr) = (slope_Frozen T fr x ν j s₂ τ +
        (slope_K fr ν j s₂ τ + (Complex.I * (1 - η)) • planeProj fr)) +
        ((s₁ - s₂ : ℝ) : ℂ) • slope_Shift ν := by
    rw [← slope_act_eq, ← slope_act_eq]
    exact slope_act_shift T fr x ν j s₁ s₂ τ η
  have hX₂ : (slope_Frozen T fr x ν j s₂ τ + (slope_K fr ν j s₂ τ +
      (Complex.I * (1 - η)) • planeProj fr))ᵀ = slope_Frozen T fr x ν j s₂ τ +
        (slope_K fr ν j s₂ τ + (Complex.I * (1 - η)) • planeProj fr) := by
    rw [transpose_add, slope_frozen_transpose hT, slope_act_transpose]
  have hEn : slope_Shift ν *ᵥ n = n := by
    rw [hndef, slope_shift_normal]
    simp
  have hD0 : 0 ≤ D := by rw [← hD 0]; exact slope_norm_nonneg _
  exact slope_fail_pair hnn hn hX₂ hX (slope_shift_transpose ν) hEn (slope_shift_norm ν) hPis
    hPin (slope_shift_supp fr ν) hB₁ hB₂ hd₁ hd₂ hσ₁ hσ₂ hD1 hD0

end Tested

/-! ### One context: the combination of (38.11)–(38.14) on `[-h, h]²` -/

section Context

private theorem slope_slice_le (S : Set ℝ) (f : ℝ → ℝ≥0∞) (c : ℝ≥0∞) (h : ℝ)
    (hf : ∀ s ∈ Set.Icc (-h) h ∩ S, f s ≤ c) :
    ∫⁻ s in Set.Icc (-h) h, S.indicator f s ≤ c * volume (Set.Icc (-h) h ∩ S) := by
  rw [← lintegral_indicator measurableSet_Icc, Set.indicator_indicator]
  refine (lintegral_mono fun s => ?_).trans (lintegral_indicator_const_le _ c)
  by_cases hs : s ∈ Set.Icc (-h) h ∩ S
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
    exact hf s hs
  · rw [Set.indicator_of_notMem hs]
    exact bot_le

private theorem slope_vol_le (S : Set ℝ) {L : ℝ} (hS : ∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ L) :
    volume S ≤ ENNReal.ofReal L :=
  (Real.volume_le_diam S).trans (Metric.ediam_le_of_forall_dist_le fun x hx y hy => by
    rw [Real.dist_eq]
    exact hS x hx y hy)

/-- §38.1.3 [step:I3] on one context `x` of the nine other corner coordinates: when the
deflated frozen matrix is invertible, the weight on `[-h, h]²` of the failing points is at most
`C (θ + ϑ)` times the weight, at `η = θ ϑ² h⁴`. -/
private theorem slope_context : ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (ϑ θ : ℝ), 0 < ϑ → ϑ ≤ 1 / 2000 →
    0 < θ → θ ≤ 1 → ∀ (fr : LayerFrame) (h : ℝ), 0 < h → h ≤ 1 →
    ∀ T : Matrix (LayerIdx m) (LayerIdx m) ℂ, Tᵀ = T → IsPassive T →
    ∀ (k : LayerIdx m → ℂ) (ν : Fin 4) (j : Fin 2) (x : Fin 4 × Fin 3 → ℝ),
    IsUnit (slope_Defl (slope_Ham T fr (slope_Line x ν j 0 0)) (slope_Normal ν)).det →
    ∫⁻ τ in Set.Icc (-h) h, ∫⁻ s in Set.Icc (-h) h,
        {s | TestFails T fr (slope_Line x ν j s τ) (θ * ϑ ^ 2 * h ^ 4) ν j}.indicator
          (fun s => ENNReal.ofReal (cornerWeight T fr k (slope_Line x ν j s τ))) s ≤
      ENNReal.ofReal (C * (θ + ϑ)) * ∫⁻ τ in Set.Icc (-h) h, ∫⁻ s in Set.Icc (-h) h,
        ENNReal.ofReal (cornerWeight T fr k (slope_Line x ν j s τ)) := by
  obtain ⟨C₁, hC₁, H₁⟩ := slope_ratio_sup
  obtain ⟨C₃, hC₃, H₃⟩ := slope_flat_line
  refine ⟨49 ^ 2 * 480 * C₁ + 49 ^ 2 * 2000 * C₃, by positivity, ?_⟩
  intro m ϑ θ hϑ hϑ0 hθ hθ1 fr h hh hh1 T hT hP k ν j x hB
  -- parameters
  set η := θ * ϑ ^ 2 * h ^ 4 with hηdef
  set δ2 := ϑ ^ 2 * h ^ 4 with hδ2def
  have hδ2 : 0 < δ2 := by positivity
  have hη : 0 < η := by positivity
  have hηδ : η = θ * δ2 := by rw [hηdef, hδ2def]; ring
  have hϑ1 : ϑ ≤ 1 := by linarith
  have hh4 : h ^ 4 ≤ h := by
    have : h ^ 4 = h * h ^ 3 := by ring
    rw [this]
    exact mul_le_of_le_one_right hh.le (pow_le_one₀ hh.le hh1)
  have hδ2h : δ2 ≤ h := by
    calc δ2 ≤ 1 * h := by
          rw [hδ2def]
          exact mul_le_mul (pow_le_one₀ hϑ.le hϑ1) hh4 (by positivity) zero_le_one
      _ = h := one_mul h
  have hδ2ϑ : δ2 ≤ ϑ ^ 2 := by
    rw [hδ2def]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hh.le hh1)
  have hηδ2 : η ≤ δ2 := by rw [hηδ]; exact mul_le_of_le_one_left hδ2.le hθ1
  have hη1 : η ≤ 1 := by nlinarith
  have hηθ : η ≤ θ := by
    rw [hηδ]
    exact mul_le_of_le_one_right hθ.le (by nlinarith)
  -- the frozen line data
  set M := slope_Ham T fr (slope_Line x ν j 0 0) with hMdef
  set n := slope_Normal (m := m) ν with hndef
  set b := testVec (m := m) fr ν j with hbdef
  set Pi := layerProj (m := m) fr with hPidef
  set G := slope_InvPerp M n with hGdef
  have hnn : n ⬝ᵥ n = 1 := slope_nn_self ν
  have hn : star n = n := slope_star_normal ν
  have hbn : b ⬝ᵥ n = 0 := slope_rn fr ν ν j
  have hPis : Piᵀ = Pi := slope_proj_transpose fr
  have hPin : Pi *ᵥ n = 0 := slope_proj_normal fr ν
  have hPib : Pi *ᵥ b = b := slope_proj_testVec fr ν j
  have hM : Mᵀ = M := slope_ham_transpose hT fr _
  obtain ⟨hGn, hGs, hnG, hGP⟩ := slope_InvPerp_spec hM hnn hB
  set a := Pi *ᵥ (G *ᵥ k) with ha
  set d0 := Pi *ᵥ (G *ᵥ (M *ᵥ n)) with hd0
  set g := Pi *ᵥ (G *ᵥ b) with hg
  set β0 := (G *ᵥ (M *ᵥ n)) ⬝ᵥ k - n ⬝ᵥ k with hβ0
  set e0 := (M *ᵥ n) ⬝ᵥ (G *ᵥ (M *ᵥ n)) - n ⬝ᵥ (M *ᵥ n) with he0
  have hfrozen := fun s τ => slope_frozen (k := k) hM hGs hGn hnG hGP hnn hbn hn hPis hPin hPib
    ha hd0 hg hβ0 rfl he0 s τ
  have hFeq : ∀ s τ, slope_Frozen T fr x ν j s τ =
      M + (s : ℂ) • vecMulVec n n + (τ : ℂ) • (vecMulVec n b + vecMulVec b n) := fun s τ => rfl
  set W := fun s τ : ℝ => slope_W a (slope_D d0 g τ) (slope_Beta β0 (b ⬝ᵥ a) τ)
    (slope_E b d0 g e0 τ) s with hW
  have hrep : ∀ s τ, vecSq (Pi *ᵥ ((slope_Frozen T fr x ν j s τ)⁻¹ *ᵥ k)) = W s τ := by
    intro s τ
    rw [hFeq]
    exact (hfrozen s τ).1
  have hIm : ∀ τ, vecSq (slope_D d0 g τ) ≤ (slope_E b d0 g e0 τ).im := by
    intro τ
    refine (hfrozen 0 τ).2.2 fun y => ?_
    have h1 := slope_absorb_ham fr hP (slope_Line x ν j 0 τ) y
    have h2 := slope_im_herm (slope_K_conj fr ν j 0 τ) y
    have e1 := slope_ham_line T fr x ν j 0 τ
    rw [slope_Ham] at e1
    rw [e1, add_mulVec, dotProduct_add, Complex.add_im, h2, add_zero, one_mul] at h1
    exact h1
  have hg1 : vecSq g ≤ 1 := by
    have hMabs : ∀ v, 1 * vecSq (Pi *ᵥ v) ≤ -(star v ⬝ᵥ (M *ᵥ v)).im :=
      fun v => slope_absorb_ham fr hP _ v
    have hBabs := slope_Defl_absorbs hn hPin hMabs
    have h1 := proj_inv_le one_pos (slope_proj_idem fr) (slope_proj_conj fr) hB hBabs
    have e1 : g = (Pi * (slope_Defl M n)⁻¹ * Pi) *ᵥ b := by
      have hnb : n ⬝ᵥ b = 0 := by rw [dotProduct_comm, hbn]
      rw [hg, ← mulVec_mulVec, ← mulVec_mulVec, hPib, hGdef, slope_InvPerp, sub_mulVec,
        slope_vecMulVec_mulVec, hnb, zero_smul, sub_zero]
    have h2 := slope_resOpLe_norm (by norm_num) h1 b
    rw [← e1, slope_testVec_norm, div_one, mul_one] at h2
    rw [← slope_norm_sq]
    nlinarith [slope_norm_nonneg g]
  have hdeq : ∀ s τ, Pi *ᵥ (G *ᵥ (slope_Frozen T fr x ν j s τ *ᵥ n) - n) = slope_D d0 g τ := by
    intro s τ
    rw [hFeq, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, slope_vecMulVec_mulVec, hnn,
      one_smul]
    have e1 : (vecMulVec n b + vecMulVec b n) *ᵥ n = b := by
      rw [add_mulVec, slope_vecMulVec_mulVec, slope_vecMulVec_mulVec, hbn, hnn, zero_smul,
        one_smul, zero_add]
    rw [e1, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, hGn, smul_zero, add_zero,
      mulVec_sub, mulVec_add, mulVec_smul, hPin, sub_zero, slope_D]
  -- weights
  set φ := fun s τ : ℝ => ENNReal.ofReal (cornerWeight T fr k (slope_Line x ν j s τ)) with hφ
  set ψ := fun s τ : ℝ => ENNReal.ofReal (W s τ) with hψ
  have hcomp : ∀ s ∈ Set.Icc (-h) h, ∀ τ ∈ Set.Icc (-h) h,
      φ s τ ≤ ENNReal.ofReal 49 * ψ s τ ∧ ψ s τ ≤ ENNReal.ofReal 49 * φ s τ := by
    intro s hs τ hτ
    obtain ⟨h1, h2⟩ := slope_compare hP fr x ν j k hh1 hs hτ
    rw [hrep] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [hφ, hψ, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal h1
    · rw [hφ, hψ, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal h2
  set LΦ := ∫⁻ τ in Set.Icc (-h) h, ∫⁻ s in Set.Icc (-h) h, φ s τ with hLΦ
  set I := fun τ => ∫⁻ s in Set.Icc (-h) h, φ s τ with hI
  have hIψ : ∀ τ ∈ Set.Icc (-h) h, ∫⁻ s in Set.Icc (-h) h, ψ s τ ≤ ENNReal.ofReal 49 * I τ := by
    intro τ hτ
    rw [hI, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Icc fun s hs => (hcomp s hs τ hτ).2
  have hLΨ : ∫⁻ τ in Set.Icc (-h) h, ∫⁻ s in Set.Icc (-h) h, ψ s τ ≤ ENNReal.ofReal 49 * LΦ := by
    rw [hLΦ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Icc fun τ hτ => hIψ τ hτ
  set F := fun τ : ℝ => {s | TestFails T fr (slope_Line x ν j s τ) η ν j} with hF
  change ∫⁻ τ in Set.Icc (-h) h, ∫⁻ s in Set.Icc (-h) h, (F τ).indicator (fun s => φ s τ) s ≤
    ENNReal.ofReal ((49 ^ 2 * 480 * C₁ + 49 ^ 2 * 2000 * C₃) * (θ + ϑ)) * LΦ
  -- the bound by the slice length
  have hslice : ∀ τ ∈ Set.Icc (-h) h, ∀ α L : ℝ, 0 < α → α ≤ (slope_E b d0 g e0 τ).im → α ≤ h →
      volume (Set.Icc (-h) h ∩ F τ) ≤ ENNReal.ofReal L → 0 ≤ L →
      ∫⁻ s in Set.Icc (-h) h, (F τ).indicator (fun s => φ s τ) s ≤
        ENNReal.ofReal (49 * (C₁ / α) * 49 * L) * I τ := by
    intro τ hτ α L hα hαe hαh hvol hL
    have hsup : ∀ s ∈ Set.Icc (-h) h, ψ s τ ≤ ENNReal.ofReal (C₁ / α) *
        ∫⁻ s' in Set.Icc (-h) h, ψ s' τ :=
      fun s hs => H₁ _ a (slope_D d0 g τ) (slope_Beta β0 (b ⬝ᵥ a) τ) (slope_E b d0 g e0 τ) α h hα
        hαe hαh s hs
    refine (slope_slice_le (F τ) (fun s => φ s τ)
      (ENNReal.ofReal 49 * (ENNReal.ofReal (C₁ / α) * (ENNReal.ofReal 49 * I τ))) h
      fun s hs => ?_).trans ?_
    · exact (hcomp s hs.1 τ hτ).1.trans (mul_le_mul' le_rfl ((hsup s hs.1).trans
        (mul_le_mul' le_rfl (hIψ τ hτ))))
    · calc ENNReal.ofReal 49 * (ENNReal.ofReal (C₁ / α) * (ENNReal.ofReal 49 * I τ)) *
            volume (Set.Icc (-h) h ∩ F τ) ≤
          ENNReal.ofReal 49 * (ENNReal.ofReal (C₁ / α) * (ENNReal.ofReal 49 * I τ)) *
            ENNReal.ofReal L := mul_le_mul' le_rfl hvol
        _ = ENNReal.ofReal (49 * (C₁ / α) * 49 * L) * I τ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity)]
          ring
  have hsmall : ∀ τ ∈ Set.Icc (-h) h, (vecSq g ≤ (1 / 1000) ^ 2 ∨ δ2 ≤ vecSq (slope_D d0 g τ)) →
      ∫⁻ s in Set.Icc (-h) h, (F τ).indicator (fun s => φ s τ) s ≤
        ENNReal.ofReal (49 ^ 2 * 480 * C₁ * θ) * I τ := by
    intro τ hτ hcase
    by_cases hR1 : δ2 ≤ vecSq (slope_D d0 g τ)
    · have hvol : volume (Set.Icc (-h) h ∩ F τ) ≤ ENNReal.ofReal (120 * Real.pi * η) :=
        (measure_mono Set.inter_subset_right).trans
          (test_slice_length fr T hT hP (Function.update x (ν, j.succ) τ) hη hη1 ν j)
      refine (hslice τ hτ δ2 _ hδ2 (hR1.trans (hIm τ)) hδ2h hvol (by positivity)).trans ?_
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      rw [hηδ]
      have e1 : 49 * (C₁ / δ2) * 49 * (120 * Real.pi * (θ * δ2)) =
          49 ^ 2 * (120 * Real.pi) * C₁ * θ := by field_simp
      rw [e1]
      have := Real.pi_le_four
      have h1 : 120 * Real.pi ≤ 480 := by linarith
      have h2 : 0 ≤ C₁ * θ := by positivity
      nlinarith
    · push Not at hR1
      have hgs : vecSq g ≤ (1 / 1000) ^ 2 := hcase.resolve_right (not_le.mpr hR1)
      have hgn : slope_Norm g ≤ 1 / 1000 := slope_norm_le_of_vecSq (by norm_num) hgs
      set D := slope_Norm (slope_D d0 g τ) with hD
      have hD2 : D ^ 2 = vecSq (slope_D d0 g τ) := slope_norm_sq _
      have hD1 : 400 * D ^ 2 ≤ 1 := by
        rw [hD2]
        nlinarith [hδ2ϑ]
      have hdiam : ∀ s₁ ∈ Set.Icc (-h) h ∩ F τ, ∀ s₂ ∈ Set.Icc (-h) h ∩ F τ,
          |s₁ - s₂| ≤ 400 * η * D ^ 2 := fun s₁ hs₁ s₂ hs₂ =>
        slope_small_line hT hP fr x ν j hh1 hη hη1 hτ hs₁.1 hs₂.1 hB hgn
          (fun s => by rw [hdeq]) hD1 hs₁.2 hs₂.2
      have hvol := slope_vol_le _ hdiam
      rcases (slope_vecSq_nonneg (slope_D d0 g τ)).eq_or_lt with h0 | h0
      · rw [← hD2] at h0
        have hD0 : D = 0 := by nlinarith [slope_norm_nonneg (slope_D d0 g τ)]
        rw [hD0] at hvol
        have hvol0 : volume (Set.Icc (-h) h ∩ F τ) = 0 :=
          le_antisymm (hvol.trans (by simp)) bot_le
        refine (slope_slice_le (F τ) (fun s => φ s τ) ⊤ h fun s _ => le_top).trans ?_
        rw [hvol0, mul_zero]
        exact bot_le
      · refine (hslice τ hτ (vecSq (slope_D d0 g τ)) _ h0 (hIm τ) (hR1.le.trans hδ2h) hvol
          (by positivity)).trans ?_
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        rw [hD2]
        have e1 : 49 * (C₁ / vecSq (slope_D d0 g τ)) * 49 * (400 * η * vecSq (slope_D d0 g τ)) =
            49 ^ 2 * 400 * C₁ * η := by field_simp
        rw [e1]
        have h2 : 0 ≤ C₁ := hC₁.le
        nlinarith
  -- the two slope cases
  by_cases hslope : vecSq g ≤ (1 / 1000) ^ 2
  · calc ∫⁻ τ in Set.Icc (-h) h, ∫⁻ s in Set.Icc (-h) h, (F τ).indicator (fun s => φ s τ) s ≤
          ∫⁻ τ in Set.Icc (-h) h, ENNReal.ofReal (49 ^ 2 * 480 * C₁ * θ) * I τ :=
        setLIntegral_mono' measurableSet_Icc fun τ hτ => hsmall τ hτ (Or.inl hslope)
      _ = ENNReal.ofReal (49 ^ 2 * 480 * C₁ * θ) * LΦ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        nlinarith [mul_pos hC₃ hϑ]
  · push Not at hslope
    set S := {τ : ℝ | vecSq (slope_D d0 g τ) < δ2} with hS
    have hSm : MeasurableSet S := by
      refine measurableSet_lt ?_ measurable_const
      exact (slope_vecSq_cont (continuous_const.add
        (Complex.continuous_ofReal.smul continuous_const))).measurable
    set J := fun τ => ∫⁻ s in Set.Icc (-h) h, (F τ).indicator (fun s => φ s τ) s with hJ
    have hsplit := lintegral_add_compl (μ := volume.restrict (Set.Icc (-h) h)) J hSm
    rw [Measure.restrict_restrict hSm, Measure.restrict_restrict hSm.compl] at hsplit
    change ∫⁻ τ in Set.Icc (-h) h, J τ ≤ _
    rw [← hsplit]
    have hA : ∫⁻ τ in Sᶜ ∩ Set.Icc (-h) h, J τ ≤ ENNReal.ofReal (49 ^ 2 * 480 * C₁ * θ) * LΦ := by
      calc ∫⁻ τ in Sᶜ ∩ Set.Icc (-h) h, J τ ≤
            ∫⁻ τ in Sᶜ ∩ Set.Icc (-h) h, ENNReal.ofReal (49 ^ 2 * 480 * C₁ * θ) * I τ :=
          setLIntegral_mono' (hSm.compl.inter measurableSet_Icc) fun τ hτ =>
            hsmall τ hτ.2 (Or.inr (not_lt.mp hτ.1))
        _ ≤ ∫⁻ τ in Set.Icc (-h) h, ENNReal.ofReal (49 ^ 2 * 480 * C₁ * θ) * I τ :=
          lintegral_mono_set Set.inter_subset_right
        _ = ENNReal.ofReal (49 ^ 2 * 480 * C₁ * θ) * LΦ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hB' : ∫⁻ τ in S ∩ Set.Icc (-h) h, J τ ≤ ENNReal.ofReal (49 ^ 2 * 2000 * C₃ * ϑ) * LΦ := by
      rcases (S ∩ Set.Icc (-h) h).eq_empty_or_nonempty with he | ⟨τs, hτs, hτsI⟩
      · rw [he, Measure.restrict_empty, lintegral_zero_measure]
        exact bot_le
      have hds : vecSq (slope_D d0 g τs) ≤ (h / 2000) ^ 2 := by
        have h1 : δ2 ≤ (h / 2000) ^ 2 := by
          rw [hδ2def]
          have h2 : h ^ 4 ≤ h ^ 2 := pow_le_pow_of_le_one hh.le hh1 (by norm_num)
          have h3 : ϑ ^ 2 ≤ (1 / 2000) ^ 2 := pow_le_pow_left₀ hϑ.le hϑ0 2
          calc ϑ ^ 2 * h ^ 4 ≤ (1 / 2000) ^ 2 * h ^ 2 :=
                mul_le_mul h3 h2 (by positivity) (by positivity)
            _ = (h / 2000) ^ 2 := by ring
        exact (le_of_lt hτs).trans h1
      have hb1 : vecSq b = 1 := slope_testVec_vecSq fr ν j
      have hflat : ∀ τ ∈ Set.Icc (-h) h, J τ ≤ ENNReal.ofReal (49 * (C₃ / h ^ 2) * 49) * LΦ := by
        intro τ hτ
        have h1 := H₃ _ a d0 g b β0 e0 h τs hh hh1 hb1 hg1 hslope.le hIm hτsI hds τ hτ
        calc J τ ≤ I τ := lintegral_mono fun s => Set.indicator_le_self _ _ s
          _ ≤ ENNReal.ofReal 49 * ∫⁻ s in Set.Icc (-h) h, ψ s τ := by
            rw [hI, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact setLIntegral_mono' measurableSet_Icc fun s hs => (hcomp s hs τ hτ).1
          _ ≤ ENNReal.ofReal 49 * (ENNReal.ofReal (C₃ / h ^ 2) *
              ∫⁻ τ' in Set.Icc (-h) h, ∫⁻ s in Set.Icc (-h) h, ψ s τ') :=
            mul_le_mul' le_rfl h1
          _ ≤ ENNReal.ofReal 49 * (ENNReal.ofReal (C₃ / h ^ 2) * (ENNReal.ofReal 49 * LΦ)) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl hLΨ)
          _ = ENNReal.ofReal (49 * (C₃ / h ^ 2) * 49) * LΦ := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
            ring
      have hvol : volume (S ∩ Set.Icc (-h) h) ≤ ENNReal.ofReal (2000 * (ϑ * h ^ 2)) := by
        refine slope_vol_le _ fun τ₁ hτ₁ τ₂ hτ₂ => ?_
        have hgn0 : 1 / 1000 ≤ slope_Norm g := by
          rw [← slope_norm_sq] at hslope
          exact (pow_le_pow_iff_left₀ (by norm_num) (slope_norm_nonneg g) two_ne_zero).mp
            hslope.le
        have hδ : ∀ τ' ∈ S, slope_Norm (slope_D d0 g τ') ≤ ϑ * h ^ 2 := by
          intro τ' hτ'
          refine slope_norm_le_of_vecSq (by positivity) ?_
          have : (ϑ * h ^ 2) ^ 2 = δ2 := by rw [hδ2def]; ring
          rw [this]
          exact le_of_lt hτ'
        have e1 : slope_D d0 g τ₁ - slope_D d0 g τ₂ = ((τ₁ - τ₂ : ℝ) : ℂ) • g := by
          simp only [slope_D]
          push_cast
          module
        have h1 := slope_norm_sub (slope_D d0 g τ₁) (slope_D d0 g τ₂)
        rw [e1, slope_norm_smul, Complex.norm_real, Real.norm_eq_abs] at h1
        have h2 : |τ₁ - τ₂| * (1 / 1000) ≤ |τ₁ - τ₂| * slope_Norm g :=
          mul_le_mul_of_nonneg_left hgn0 (abs_nonneg _)
        linarith [hδ τ₁ hτ₁.1, hδ τ₂ hτ₂.1]
      calc ∫⁻ τ in S ∩ Set.Icc (-h) h, J τ ≤
            ∫⁻ τ in S ∩ Set.Icc (-h) h, ENNReal.ofReal (49 * (C₃ / h ^ 2) * 49) * LΦ :=
          setLIntegral_mono' (hSm.inter measurableSet_Icc) fun τ hτ => hflat τ hτ.2
        _ = ENNReal.ofReal (49 * (C₃ / h ^ 2) * 49) * LΦ * volume (S ∩ Set.Icc (-h) h) :=
          setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (49 * (C₃ / h ^ 2) * 49) * LΦ * ENNReal.ofReal (2000 * (ϑ * h ^ 2)) :=
          mul_le_mul' le_rfl hvol
        _ = ENNReal.ofReal (49 ^ 2 * 2000 * C₃ * ϑ) * LΦ := by
          rw [mul_comm _ (ENNReal.ofReal _), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
    calc (∫⁻ τ in S ∩ Set.Icc (-h) h, J τ) + ∫⁻ τ in Sᶜ ∩ Set.Icc (-h) h, J τ ≤
          ENNReal.ofReal (49 ^ 2 * 2000 * C₃ * ϑ) * LΦ +
            ENNReal.ofReal (49 ^ 2 * 480 * C₁ * θ) * LΦ := add_le_add hB' hA
      _ = ENNReal.ofReal ((49 ^ 2 * 480 * C₁ + 49 ^ 2 * 2000 * C₃) * (θ + ϑ) -
            (49 ^ 2 * 480 * C₁ * ϑ + 49 ^ 2 * 2000 * C₃ * θ)) * LΦ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring
      _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have : 0 ≤ 49 ^ 2 * 480 * C₁ * ϑ + 49 ^ 2 * 2000 * C₃ * θ := by positivity
        linarith

end Context

/-! ### Measurability and the null set of contexts, §38.1.2 [step:I2] -/

section Meas

private theorem slope_meas_inv {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι] {A : X → Matrix ι ι ℂ}
    (hA : Continuous A) {Φ : Matrix ι ι ℂ → ℝ} (hΦ : Continuous Φ) :
    Measurable fun x => Φ (A x)⁻¹ := by
  classical
  set U := {x | (A x).det ≠ 0} with hUdef
  have hU : IsOpen U := isOpen_ne_fun hA.matrix_det continuous_const
  have e : (fun x => Φ (A x)⁻¹) = U.piecewise (fun x => Φ (A x)⁻¹) (fun _ => Φ 0) := by
    funext x
    by_cases hx : x ∈ U
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      have : ¬ IsUnit (A x).det := by
        rw [isUnit_iff_ne_zero]
        exact hx
      rw [nonsing_inv_apply_not_isUnit _ this]
  rw [e]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hU.measurableSet
  have h1 : ContinuousOn (fun x => (A x).det⁻¹ • (A x).adjugate) U :=
    (hA.matrix_det.continuousOn.inv₀ fun x hx => hx).smul hA.matrix_adjugate.continuousOn
  refine hΦ.comp_continuousOn (h1.congr fun x _ => ?_)
  rw [Matrix.inv_def, Ring.inverse_eq_inv']

private theorem slope_cornerHam_cont (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame) :
    Continuous fun u => cornerHam T fr u := by
  unfold cornerHam
  refine continuous_const.add (Continuous.matrix_diagonal (continuous_pi fun p => ?_))
  refine Complex.continuous_ofReal.comp ?_
  rcases p with i | ⟨μ, a⟩
  · simp only [cornerDiag, Sum.elim_inl]
    exact continuous_const
  · simp only [cornerDiag, Sum.elim_inr]
    fun_prop

private theorem slope_weight_meas (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (k : LayerIdx m → ℂ) : Measurable fun u => cornerWeight T fr k u := by
  have h1 : Continuous fun u => cornerHam T fr u - Complex.I • layerProj fr :=
    (slope_cornerHam_cont T fr).sub continuous_const
  have h2 : Continuous fun R : Matrix (LayerIdx m) (LayerIdx m) ℂ =>
      vecSq (layerProj fr *ᵥ (R *ᵥ k)) :=
    slope_vecSq_cont (continuous_const.matrix_mulVec (continuous_id.matrix_mulVec continuous_const))
  exact slope_meas_inv h1 h2

private theorem slope_fails_meas (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (η : ℝ) (ν : Fin 4) (j : Fin 2) : MeasurableSet {u | TestFails T fr u η ν j} := by
  have h1 : Continuous fun u => cornerHam T fr u - Complex.I • singleProj -
      (Complex.I * η) • planeProj fr :=
    ((slope_cornerHam_cont T fr).sub continuous_const).sub continuous_const
  have h2 : Continuous fun R : Matrix (LayerIdx m) (LayerIdx m) ℂ =>
      η * (testVec fr ν j ⬝ᵥ (R *ᵥ testVec fr ν j)).im :=
    continuous_const.mul (Complex.continuous_im.comp
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)))
  exact measurableSet_le measurable_const (slope_meas_inv h1 h2)

private theorem slope_line_cont (ν : Fin 4) (j : Fin 2) :
    Continuous fun x : Fin 4 × Fin 3 → ℝ => slope_Line x ν j 0 0 :=
  (continuous_id.update _ continuous_const).update _ continuous_const

private theorem slope_good_cont (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (ν : Fin 4) (j : Fin 2) :
    Continuous fun x => slope_Defl (slope_Ham T fr (slope_Line x ν j 0 0)) (slope_Normal ν) := by
  unfold slope_Defl slope_Ham
  have h := ((slope_cornerHam_cont T fr).comp (slope_line_cont ν j)).sub
    (continuous_const (y := Complex.I • layerProj (m := m) fr))
  exact ((continuous_const.matrix_mul h).matrix_mul continuous_const).add continuous_const

private theorem slope_good_meas (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (ν : Fin 4) (j : Fin 2) : MeasurableSet
      {x | IsUnit (slope_Defl (slope_Ham T fr (slope_Line x ν j 0 0)) (slope_Normal ν)).det} := by
  simp_rw [isUnit_iff_ne_zero]
  exact (isClosed_eq (slope_good_cont T fr ν j).matrix_det continuous_const).isOpen_compl
    |>.measurableSet

/-- The direction of the slots `s_μ`, `μ ≠ ν`, of the three other triples. -/
def slope_Dir (ν : Fin 4) : Fin 4 × Fin 3 → ℝ := fun i => if i.1 ≠ ν ∧ i.2 = 0 then 1 else 0

/-- The shift `Σ_{μ ≠ ν} I_μ` of the slots `s_μ` of the three other triples. -/
def slope_Others (ν : Fin 4) : Matrix (LayerIdx m) (LayerIdx m) ℂ :=
  Matrix.diagonal fun p => Sum.elim 0 (fun c => if c.1 = ν then 0 else 1) p

private theorem slope_others_normal (ν μ : Fin 4) :
    slope_Others (m := m) ν *ᵥ slope_Normal μ = if μ = ν then 0 else slope_Normal μ := by
  funext p
  rcases p with i | ⟨μ', a⟩
  · simp [slope_Others, mulVec_diagonal, slope_Normal]
    split_ifs <;> simp
  · by_cases h1 : μ = ν
    · subst h1
      by_cases h2 : μ' = μ
      · subst h2
        simp [slope_Others, mulVec_diagonal, slope_Normal]
      · simp [slope_Others, mulVec_diagonal, slope_Normal, h2]
    · by_cases h2 : μ' = μ
      · subst h2
        simp [slope_Others, mulVec_diagonal, slope_Normal, h1]
      · simp [slope_Others, mulVec_diagonal, slope_Normal, h1, h2]

private theorem slope_others_transpose (ν : Fin 4) :
    (slope_Others (m := m) ν)ᵀ = slope_Others ν := by
  rw [slope_Others, diagonal_transpose]

private theorem slope_others_conj (ν : Fin 4) : (slope_Others (m := m) ν)ᴴ = slope_Others ν := by
  rw [slope_Others, diagonal_conjTranspose]
  congr 1
  funext p
  rcases p with i | ⟨μ, a⟩
  · simp
  · simp only [Pi.star_apply, Sum.elim_inr]
    split_ifs <;> simp

private theorem slope_others_idem (ν : Fin 4) :
    slope_Others (m := m) ν * slope_Others ν = slope_Others ν := by
  rw [slope_Others, diagonal_mul_diagonal]
  congr 1
  funext p
  rcases p with i | ⟨μ, a⟩
  · simp
  · simp only [Sum.elim_inr]
    split_ifs <;> simp

private theorem slope_cornerDiag_shift (fr : LayerFrame) (ω : Fin 4 × Fin 3 → ℝ) (ν : Fin 4)
    (j : Fin 2) (s : ℝ) (p : LayerIdx m) :
    cornerDiag fr (slope_Line (ω + s • slope_Dir ν) ν j 0 0) p =
      cornerDiag fr (slope_Line ω ν j 0 0) p +
        s * Sum.elim (0 : Fin m → ℝ) (fun c => if c.1 = ν then (0 : ℝ) else 1) p := by
  rcases p with i | ⟨μ, a⟩
  · simp [cornerDiag]
  · by_cases hμ : μ = ν
    · subst hμ
      fin_cases j <;> simp [cornerDiag, slope_Line, Function.update_apply, slope_Dir]
    · simp [cornerDiag, slope_Line, Function.update_apply, hμ, slope_Dir]
      ring

/-- The deflated frozen matrix is invertible at almost every context, §38.1.2 [step:I2]: along
the slots `s_μ` of the three other triples it moves by `s Σ_{μ ≠ ν} I_μ`, and at the complex
shift `-i` it absorbs on `Π` and on those triples. -/
private theorem slope_ae_good {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hP : IsPassive T)
    (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) :
    ∀ᵐ x : Fin 4 × Fin 3 → ℝ,
      IsUnit (slope_Defl (slope_Ham T fr (slope_Line x ν j 0 0)) (slope_Normal ν)).det := by
  set n := slope_Normal (m := m) ν with hndef
  set E := slope_Others (m := m) ν with hE
  have hEn : E *ᵥ n = 0 := by rw [hE, hndef, slope_others_normal]; simp
  refine slope_ae_of_line _ (slope_good_cont T fr ν j)
    (slope_Dir ν) E (fun ω s => ?_) (fun ω => ?_)
  · have hH : slope_Ham T fr (slope_Line (ω + s • slope_Dir ν)
        ν j 0 0) = slope_Ham T fr (slope_Line ω ν j 0 0) + (s : ℂ) • E := by
      simp only [slope_Ham, cornerHam, hE, slope_Others]
      rw [← diagonal_smul]
      have : (Matrix.diagonal fun p => ((cornerDiag fr (slope_Line
          (ω + s • slope_Dir ν) ν j 0 0) p : ℝ) : ℂ)) =
          (Matrix.diagonal fun p => ((cornerDiag fr (slope_Line ω ν j 0 0) p : ℝ) : ℂ)) +
            Matrix.diagonal ((s : ℂ) • fun p => Sum.elim (0 : Fin m → ℂ)
              (fun c => if c.1 = ν then (0 : ℂ) else 1) p) := by
        rw [diagonal_add]
        congr 1
        funext p
        rw [slope_cornerDiag_shift]
        rcases p with i | ⟨μ, a⟩
        · simp
        · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> ring
      rw [this]
      abel
    rw [hH, slope_Defl_add, Matrix.mul_smul, Matrix.smul_mul,
      slope_defl_conj_of (slope_others_transpose ν) hEn]
  · refine ⟨-Complex.I, fun h0 => ?_⟩
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    set B := slope_Defl (slope_Ham T fr (slope_Line ω ν j 0 0)) n with hB
    have hBabs : ∀ y, 1 * vecSq (layerProj fr *ᵥ y) ≤ -(star y ⬝ᵥ (B *ᵥ y)).im :=
      slope_Defl_absorbs (slope_star_normal ν) (slope_proj_normal fr ν)
        fun y => slope_absorb_ham fr hP _ y
    have hEv : star v ⬝ᵥ (E *ᵥ v) = (vecSq (E *ᵥ v) : ℂ) :=
      slope_star_proj (slope_others_conj (m := m) ν) (slope_others_idem ν) v
    have h1 : star v ⬝ᵥ ((B + (-Complex.I) • E) *ᵥ v) = 0 := by rw [hAv, dotProduct_zero]
    rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, hEv, smul_eq_mul] at h1
    have h2 := congrArg Complex.im h1
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at h2
    have h3 := hBabs v
    have h4 := slope_vecSq_nonneg (layerProj fr *ᵥ v)
    have h5 := slope_vecSq_nonneg (E *ᵥ v)
    have hPv : layerProj fr *ᵥ v = 0 := slope_vecSq_eq_zero (by nlinarith)
    have hEv0 : E *ᵥ v = 0 := slope_vecSq_eq_zero (by nlinarith)
    have hother : ∀ μ, μ ≠ ν → slope_Normal μ ⬝ᵥ v = 0 := by
      intro μ hμ
      have e1 : slope_Normal μ ⬝ᵥ (E *ᵥ v) = (E *ᵥ slope_Normal μ) ⬝ᵥ v :=
        slope_dot_sym (slope_others_transpose ν) _ _
      rw [hEv0, dotProduct_zero, hE, slope_others_normal] at e1
      simp only [hμ, ite_false] at e1
      exact e1.symm
    have hvn : v = (n ⬝ᵥ v) • n := by
      have e1 := slope_proj_mulVec_eq fr v
      rw [hPv, Finset.sum_eq_single ν (fun μ _ hμ => by rw [hother μ hμ, zero_smul])
        (fun h => absurd (Finset.mem_univ ν) h)] at e1
      exact (sub_eq_zero.mp e1.symm)
    have hBv : B *ᵥ v = (n ⬝ᵥ v) • n := by
      conv_lhs => rw [hvn]
      rw [mulVec_smul, hB, slope_Defl_mulVec_n _ (slope_nn_self ν)]
    rw [add_mulVec, smul_mulVec, hEv0, smul_zero, add_zero, hBv] at hAv
    exact hv (hvn.trans hAv)

end Meas

/-! ### Integration over the other corners -/

section Assembly

private theorem slope_line_ne (ν : Fin 4) (j : Fin 2) :
    ((ν, j.succ) : Fin 4 × Fin 3) ≠ (ν, 0) := by
  simp [Fin.succ_ne_zero]

private theorem slope_line_line (x : Fin 4 × Fin 3 → ℝ) (ν : Fin 4) (j : Fin 2) (s τ : ℝ) :
    slope_Line (slope_Line x ν j s τ) ν j 0 0 = slope_Line x ν j 0 0 := by
  funext i
  by_cases h1 : i = (ν, 0)
  · subst h1
    simp [slope_Line]
  · by_cases h2 : i = (ν, j.succ)
    · subst h2
      simp [slope_Line, slope_line_ne ν j]
    · simp [slope_Line, h1, h2]

private theorem slope_line_box {x : Fin 4 × Fin 3 → ℝ} {ν : Fin 4} {j : Fin 2} {h s τ : ℝ}
    (hh : 0 ≤ h) : slope_Line x ν j s τ ∈ cornerBox h ↔
      s ∈ Set.Icc (-h) h ∧ τ ∈ Set.Icc (-h) h ∧ slope_Line x ν j 0 0 ∈ cornerBox h := by
  have hne := slope_line_ne ν j
  have h0 : (0 : ℝ) ∈ Set.Icc (-h) h := ⟨by linarith, hh⟩
  simp only [cornerBox, Set.mem_univ_pi]
  constructor
  · intro H
    refine ⟨?_, ?_, fun i => ?_⟩
    · simpa [slope_Line] using H (ν, 0)
    · simpa [slope_Line, hne] using H (ν, j.succ)
    · by_cases h1 : i = (ν, 0)
      · subst h1
        simpa [slope_Line] using h0
      · by_cases h2 : i = (ν, j.succ)
        · subst h2
          simpa [slope_Line, hne] using h0
        · simpa [slope_Line, Function.update_apply, h1, h2] using H i
  · rintro ⟨hs, hτ, H⟩ i
    by_cases h1 : i = (ν, 0)
    · subst h1
      simpa [slope_Line] using hs
    · by_cases h2 : i = (ν, j.succ)
      · subst h2
        simpa [slope_Line, hne] using hτ
      · simpa [slope_Line, Function.update_apply, h1, h2] using H i

private theorem slope_line_lintegral_mem (g : (Fin 4 × Fin 3 → ℝ) → ℝ≥0∞)
    (x : Fin 4 × Fin 3 → ℝ) (ν : Fin 4) (j : Fin 2) {h : ℝ} (hh : 0 ≤ h)
    (hx : slope_Line x ν j 0 0 ∈ cornerBox h) :
    ∫⁻ τ, ∫⁻ s, (cornerBox h).indicator g (slope_Line x ν j s τ) =
      ∫⁻ τ in Set.Icc (-h) h, ∫⁻ s in Set.Icc (-h) h, g (slope_Line x ν j s τ) := by
  rw [← lintegral_indicator measurableSet_Icc]
  congr 1
  funext τ
  by_cases hτ : τ ∈ Set.Icc (-h) h
  · rw [Set.indicator_of_mem hτ, ← lintegral_indicator measurableSet_Icc]
    congr 1
    funext s
    by_cases hs : s ∈ Set.Icc (-h) h
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem ((slope_line_box hh).mpr ⟨hs, hτ, hx⟩)]
    · rw [Set.indicator_of_notMem hs,
        Set.indicator_of_notMem fun hm => hs ((slope_line_box hh).mp hm).1]
  · rw [Set.indicator_of_notMem hτ]
    have h0 : ∀ s, (cornerBox h).indicator g (slope_Line x ν j s τ) = 0 :=
      fun s => Set.indicator_of_notMem (fun hm => hτ ((slope_line_box hh).mp hm).2.1) _
    simp only [h0, lintegral_zero]

private theorem slope_line_lintegral_not (g : (Fin 4 × Fin 3 → ℝ) → ℝ≥0∞)
    (x : Fin 4 × Fin 3 → ℝ) (ν : Fin 4) (j : Fin 2) {h : ℝ} (hh : 0 ≤ h)
    (hx : slope_Line x ν j 0 0 ∉ cornerBox h) :
    ∫⁻ τ, ∫⁻ s, (cornerBox h).indicator g (slope_Line x ν j s τ) = 0 := by
  have h0 : ∀ s τ, (cornerBox h).indicator g (slope_Line x ν j s τ) = 0 :=
    fun s τ => Set.indicator_of_notMem (fun hm => hx ((slope_line_box hh).mp hm).2.2) _
  simp only [h0, lintegral_zero]

/-- The end of §38.1.3, the combination of (38.11)–(38.14): for
one test, with `η = θ ϑ² h⁴` and `ϑ` below an absolute threshold,
`E[ρ₀ 1_{E_b}] ≤ C(θ + ϑ) E ρ₀` over the corners. -/
theorem test_weight_bound :
    ∃ C ϑ₀ : ℝ, 0 < C ∧ 0 < ϑ₀ ∧ ∀ ϑ θ : ℝ, 0 < ϑ → ϑ ≤ ϑ₀ → 0 < θ → θ ≤ 1 →
      ∀ (m : ℕ) (fr : LayerFrame) (h : ℝ), 0 < h → h ≤ 1 →
      ∀ T : Matrix (LayerIdx m) (LayerIdx m) ℂ, Tᵀ = T → IsPassive T →
      ∀ (k : LayerIdx m → ℂ) (ν : Fin 4) (j : Fin 2),
        ∫⁻ u in cornerBox h ∩ {u | TestFails T fr u (θ * ϑ ^ 2 * h ^ 4) ν j},
            ENNReal.ofReal (cornerWeight T fr k u) ≤
          ENNReal.ofReal (C * (θ + ϑ)) *
            ∫⁻ u in cornerBox h, ENNReal.ofReal (cornerWeight T fr k u) := by
  obtain ⟨C, hC, H⟩ := slope_context
  refine ⟨C, 1 / 2000, hC, by norm_num, ?_⟩
  intro ϑ θ hϑ hϑ0 hθ hθ1 m fr h hh hh1 T hT hP k ν j
  set η := θ * ϑ ^ 2 * h ^ 4 with hη
  set ρ : (Fin 4 × Fin 3 → ℝ) → ℝ≥0∞ := fun u => ENNReal.ofReal (cornerWeight T fr k u) with hρ
  set Fs := {u | TestFails T fr u η ν j} with hFs
  set good := {x : Fin 4 × Fin 3 → ℝ |
    IsUnit (slope_Defl (slope_Ham T fr (slope_Line x ν j 0 0)) (slope_Normal ν)).det} with hgood
  have hρm : Measurable ρ := ENNReal.measurable_ofReal.comp (slope_weight_meas T fr k)
  have hFm : MeasurableSet Fs := slope_fails_meas T fr η ν j
  have hgm : MeasurableSet good := slope_good_meas T fr ν j
  have hbm : MeasurableSet (cornerBox h) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hae : ∀ᵐ u : Fin 4 × Fin 3 → ℝ, u ∈ good := slope_ae_good hP fr ν j
  set c := ENNReal.ofReal (C * (θ + ϑ)) with hc
  set f₁ := (cornerBox h).indicator ((Fs ∩ good).indicator ρ) with hf₁
  set f₂ := fun u => c * (cornerBox h).indicator ρ u with hf₂
  have hf₁m : Measurable f₁ := (hρm.indicator (hFm.inter hgm)).indicator hbm
  have hf₂m : Measurable f₂ := (hρm.indicator hbm).const_mul _
  have e1 : ∫⁻ u in cornerBox h ∩ Fs, ρ u = ∫⁻ u, f₁ u := by
    rw [← lintegral_indicator (hbm.inter hFm)]
    refine lintegral_congr_ae (hae.mono fun u hu => ?_)
    classical
    simp only [hf₁, Set.indicator_apply, Set.mem_inter_iff, hu, and_true]
    split_ifs <;> tauto
  have e2 : c * ∫⁻ u in cornerBox h, ρ u = ∫⁻ u, f₂ u := by
    rw [← lintegral_indicator hbm, ← lintegral_const_mul _ (hρm.indicator hbm)]
  change ∫⁻ u in cornerBox h ∩ Fs, ρ u ≤ c * ∫⁻ u in cornerBox h, ρ u
  rw [e1, e2]
  set S : Finset (Fin 4 × Fin 3) := insert (ν, j.succ) {(ν, 0)} with hS
  have hi : (ν, j.succ) ∉ ({(ν, 0)} : Finset (Fin 4 × Fin 3)) := by
    simp [Fin.succ_ne_zero]
  have hmarg : ∀ f : (Fin 4 × Fin 3 → ℝ) → ℝ≥0∞, Measurable f → ∀ x,
      (∫⋯∫⁻_S, f ∂fun _ => volume) x = ∫⁻ τ, ∫⁻ s, f (slope_Line x ν j s τ) := by
    intro f hf x
    rw [hS, lmarginal_insert _ hf hi]
    congr 1
    funext τ
    rw [lmarginal_singleton]
    rfl
  have key : ∀ x, (∫⋯∫⁻_S, f₁ ∂fun _ => volume) x ≤ (∫⋯∫⁻_S, f₂ ∂fun _ => volume) x := by
    intro x
    rw [hmarg f₁ hf₁m, hmarg f₂ hf₂m]
    have e3 : ∫⁻ τ, ∫⁻ s, f₂ (slope_Line x ν j s τ) =
        c * ∫⁻ τ, ∫⁻ s, (cornerBox h).indicator ρ (slope_Line x ν j s τ) := by
      simp only [hf₂]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      funext τ
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [e3]
    by_cases hx : slope_Line x ν j 0 0 ∈ cornerBox h
    · rw [slope_line_lintegral_mem _ x ν j hh.le hx, slope_line_lintegral_mem _ x ν j hh.le hx]
      have hgl : ∀ s τ, slope_Line x ν j s τ ∈ good ↔ x ∈ good := by
        intro s τ
        simp only [hgood, Set.mem_ofPred_eq, slope_line_line]
      by_cases hg : x ∈ good
      · have e4 : ∀ s τ, (Fs ∩ good).indicator ρ (slope_Line x ν j s τ) =
            {s | TestFails T fr (slope_Line x ν j s τ) η ν j}.indicator
              (fun s => ENNReal.ofReal (cornerWeight T fr k (slope_Line x ν j s τ))) s := by
          intro s τ
          classical
          simp only [Set.indicator_apply, Set.mem_inter_iff, hgl, hg, and_true, hFs,
            Set.mem_ofPred_eq, hρ]
        simp_rw [e4]
        exact H m ϑ θ hϑ hϑ0 hθ hθ1 fr h hh hh1 T hT hP k ν j x hg
      · have e4 : ∀ s τ, (Fs ∩ good).indicator ρ (slope_Line x ν j s τ) = 0 := by
          intro s τ
          exact Set.indicator_of_notMem (fun hm : slope_Line x ν j s τ ∈ Fs ∩ good =>
            hg ((hgl s τ).mp hm.2)) _
        simp_rw [e4]
        simp
    · rw [slope_line_lintegral_not _ x ν j hh.le hx, slope_line_lintegral_not _ x ν j hh.le hx]
      simp
  have hdisj : Disjoint (Finset.univ \ S) S := Finset.sdiff_disjoint
  have hunion : Finset.univ \ S ∪ S = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ S)
  calc ∫⁻ u, f₁ u = (∫⋯∫⁻_Finset.univ, f₁ ∂fun _ => volume) 0 := by
        rw [volume_pi]
        exact lintegral_eq_lmarginal_univ 0
    _ = (∫⋯∫⁻_(Finset.univ \ S), (∫⋯∫⁻_S, f₁ ∂fun _ => volume) ∂fun _ => volume) 0 := by
        rw [← lmarginal_union _ f₁ hf₁m hdisj, hunion]
    _ ≤ (∫⋯∫⁻_(Finset.univ \ S), (∫⋯∫⁻_S, f₂ ∂fun _ => volume) ∂fun _ => volume) 0 :=
        lmarginal_mono key 0
    _ = ∫⁻ u, f₂ u := by
        rw [← lmarginal_union _ f₂ hf₂m hdisj, hunion, volume_pi]
        exact (lintegral_eq_lmarginal_univ 0).symm

end Assembly

end Anderson2D.Boundary
