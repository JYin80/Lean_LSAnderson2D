module

public import AndersonEdge.Incident.Minors
public import AndersonEdge.Pins.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Rank-one changes of the compression

The inverse with rank-one terms at real columns and its compression: the changes of the
coefficients, the bounds from dissipation, the determinants, and (50.2) [eq:P71]; §§48.2, 50.1
[sub:fractional-2], [sub:propagation-1].
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge.Pins

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-! ### Forms and norms -/

/-- The form of a vector with itself is the square of its Euclidean norm. -/
private theorem resp_norm_sq {n : Type*} [Fintype n] (x : n → ℂ) :
    star x ⬝ᵥ x = ((‖WithLp.toLp 2 x‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Complex.conj_mul']

/-- The Cauchy-Schwarz inequality for the form. -/
private theorem resp_dot_le {n : Type*} [Fintype n] (x y : n → ℂ) :
    ‖star x ⬝ᵥ y‖ ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  rwa [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h

/-- A bound on the images bounds the operator norm. -/
private theorem resp_opNorm_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : n → ℂ, ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ c * ‖WithLp.toLp 2 x‖) : ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have h1 := h x.ofLp
  rw [WithLp.toLp_ofLp] at h1
  simpa [Matrix.toLpLin_apply] using h1

/-- The norm of an image. -/
private theorem resp_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (x : n → ℂ) :
    ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ := by
  simpa using M.l2_opNorm_mulVec (WithLp.toLp 2 x)

/-- The identity matrix has norm at most one. -/
private theorem resp_norm_one {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp

/-- The form of the imaginary part of a matrix is the imaginary part of its form. -/
private theorem resp_form_im {n : Type*} [Fintype n] (X : Matrix n n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ (((2 * Complex.I)⁻¹ • (X - Xᴴ)) *ᵥ v) = ((star v ⬝ᵥ (X *ᵥ v)).im : ℂ) := by
  have h : star v ⬝ᵥ (Xᴴ *ᵥ v) = star (star v ⬝ᵥ (X *ᵥ v)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Matrix.star_dotProduct]
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, h, Complex.star_def,
    Complex.sub_conj, smul_eq_mul]
  push_cast
  field_simp

/-- The form of the shift of a matrix by an imaginary multiple. -/
private theorem resp_shift_re {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (a : ℝ)
    (v : n → ℂ) :
    (star v ⬝ᵥ ((1 - ((a : ℂ) * Complex.I) • X) *ᵥ v)).re =
      ‖WithLp.toLp 2 v‖ ^ 2 + a * (star v ⬝ᵥ (X *ᵥ v)).im := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    resp_norm_sq, Complex.sub_re, Complex.ofReal_re, smul_eq_mul]
  simp [Complex.mul_re, Complex.mul_im]

/-! ### Determinants and eigenvalues -/

/-- A root of the characteristic polynomial has an eigenvector. -/
private theorem resp_root {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) {μ : ℂ}
    (hμ : μ ∈ K.charpoly.roots) : ∃ v : n → ℂ, v ≠ 0 ∧ K *ᵥ v = μ • v := by
  have h : (Matrix.scalar n μ - K).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact (Polynomial.mem_roots'.1 hμ).2
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at h0
  rw [← h0]
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

/-- The modulus of the determinant is the product of the moduli of the eigenvalues. -/
private theorem resp_norm_det {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) :
    ‖K.det‖ = (K.charpoly.roots.map fun μ => ‖μ‖).prod := by
  rw [Matrix.det_eq_prod_roots_charpoly]
  exact map_multiset_prod (normHom : ℂ →*₀ ℝ) _

/-- If the real part of the form dominates the square norm, the determinant has modulus at
least one. -/
private theorem resp_one_le_det {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ)
    (hK : ∀ v : n → ℂ, ‖WithLp.toLp 2 v‖ ^ 2 ≤ (star v ⬝ᵥ (K *ᵥ v)).re) : 1 ≤ ‖K.det‖ := by
  rw [resp_norm_det]
  refine Multiset.one_le_prod fun x hx => ?_
  obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨v, hv, h⟩ := resp_root K hμ
  have h1 := hK v
  rw [h, dotProduct_smul, resp_norm_sq, smul_eq_mul, Complex.re_mul_ofReal] at h1
  have h2 : 0 < ‖WithLp.toLp 2 v‖ ^ 2 := by
    have : WithLp.toLp 2 v ≠ 0 := by simpa using hv
    positivity
  have h3 : 1 ≤ μ.re := le_of_mul_le_mul_right (by rwa [one_mul]) h2
  exact h3.trans (Complex.re_le_norm μ)

/-- The modulus of the determinant is at most the norm to the power of the size. -/
private theorem resp_det_le {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) :
    ‖K.det‖ ≤ ‖K‖ ^ Fintype.card n := by
  have hcard : K.charpoly.roots.card = Fintype.card n := by
    rw [← (IsAlgClosed.splits K.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim]
  have hroot : ∀ μ ∈ K.charpoly.roots, ‖μ‖ ≤ ‖K‖ := by
    intro μ hμ
    obtain ⟨v, hv, h⟩ := resp_root K hμ
    have h1 := resp_mulVec_le K v
    rw [h, WithLp.toLp_smul, norm_smul] at h1
    have h2 : 0 < ‖WithLp.toLp 2 v‖ := by
      have : WithLp.toLp 2 v ≠ 0 := by simpa using hv
      positivity
    exact le_of_mul_le_mul_right h1 h2
  rw [resp_norm_det, ← hcard]
  refine (Multiset.prod_map_le_prod_map₀ (fun μ => ‖μ‖) (fun _ => ‖K‖)
    (fun μ _ => norm_nonneg μ) hroot).trans (le_of_eq ?_)
  rw [Multiset.map_const', Multiset.prod_replicate]

/-- A matrix which does not decrease lengths has norm at most the modulus of its
determinant. -/
private theorem resp_norm_le_det {n : Type*} [Fintype n] [DecidableEq n] (T : Matrix n n ℂ)
    (hT : ∀ v : n → ℂ, ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 (T *ᵥ v)‖) : ‖T‖ ≤ ‖T.det‖ := by
  have hH : (Tᴴ * T).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self T
  have hone : ∀ k, 1 ≤ hH.eigenvalues k := by
    intro k
    set e : n → ℂ := (hH.eigenvectorBasis k).ofLp with he
    have hnorm : ‖WithLp.toLp 2 e‖ = 1 := by
      rw [he, WithLp.toLp_ofLp]
      exact hH.eigenvectorBasis.orthonormal.1 k
    have hform : star (T *ᵥ e) ⬝ᵥ (T *ᵥ e) = star e ⬝ᵥ ((Tᴴ * T) *ᵥ e) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [resp_norm_sq, hH.mulVec_eigenvectorBasis k, ← he, dotProduct_smul, resp_norm_sq,
      hnorm] at hform
    have h1 : ‖WithLp.toLp 2 (T *ᵥ e)‖ ^ 2 = hH.eigenvalues k := by
      have h2 := congrArg Complex.re hform
      rw [Complex.ofReal_re, Complex.smul_re, Complex.ofReal_re, one_pow, smul_eq_mul,
        mul_one] at h2
      exact h2
    rw [← h1]
    have h3 := hT e
    rw [hnorm] at h3
    exact one_le_pow₀ h3
  have hprod : ∏ k, hH.eigenvalues k = ‖T.det‖ ^ 2 := by
    have h1 := hH.det_eq_prod_eigenvalues
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul'] at h1
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_prod, Complex.ofReal_pow]
    exact h1.symm
  have hle : ∀ k, hH.eigenvalues k ≤ ‖T.det‖ ^ 2 := by
    intro k
    rw [← hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    refine le_mul_of_one_le_right (zero_le_one.trans (hone k)) ?_
    exact Finset.one_le_prod₀ fun j _ => hone j
  have hHn : ‖Tᴴ * T‖ ≤ ‖T.det‖ ^ 2 := by
    have h1 := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] at h1
    have h2 := congrArg norm h1
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal] at h2
    rw [h2]
    refine (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2 fun k => ?_
    rw [Function.comp_apply, RCLike.norm_ofReal, abs_of_nonneg (zero_le_one.trans (hone k))]
    exact hle k
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← sq] at hHn
  exact le_of_sq_le_sq hHn (norm_nonneg _)

/-- The determinant is affine along a rank-one change. -/
private theorem resp_det_rank_one {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (c r : n → ℂ) (s : ℂ) :
    (M + s • vecMulVec c r).det = (1 - s) * M.det + s * (M + vecMulVec c r).det := by
  let N : ℂ → Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ := fun t =>
    Matrix.fromBlocks M (-t • replicateCol Unit c) (replicateRow Unit r) 1
  have hN : ∀ t, (N t).det = (M + t • vecMulVec c r).det := fun t => by
    simp only [N, Matrix.det_fromBlocks_one₂₂, Matrix.smul_mul, ← Matrix.vecMulVec_eq]
    rw [neg_smul, sub_neg_eq_add]
  have hcol : ∀ t, N t = (N 0).updateCol (Sum.inr ())
      ((fun i => N 0 i (Sum.inr ())) + t • Sum.elim (-c) 0) := by
    intro t
    ext i j
    rcases j with j | j <;> rcases i with i | i <;> simp [N]
  have haff : ∀ t, (N t).det = (N 0).det +
      t * ((N 0).updateCol (Sum.inr ()) (Sum.elim (-c) 0)).det := fun t => by
    conv_lhs => rw [hcol t]
    rw [Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
  have h0 : M.det = (N 0).det := by rw [hN 0, zero_smul, add_zero]
  have h1 : (M + vecMulVec c r).det = (N 1).det := by rw [hN 1, one_smul]
  rw [← hN s, h0, h1, haff s, haff 1]
  ring

/-- The entries of the adjugate are affine along a rank-one change. -/
private theorem resp_adj_rank_one {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (c r : n → ℂ) (s : ℂ) :
    (M + s • vecMulVec c r).adjugate =
      (1 - s) • M.adjugate + s • (M + vecMulVec c r).adjugate := by
  ext i j
  have hrow : ∀ t : ℂ, (M + t • vecMulVec c r).updateRow j (Pi.single i 1) =
      M.updateRow j (Pi.single i 1) + t • vecMulVec (Function.update c j 0) r := by
    intro t
    ext k l
    by_cases hk : k = j
    · subst hk
      simp [vecMulVec_apply]
    · simp [hk, vecMulVec_apply]
  have h1 := hrow 1
  rw [one_smul, one_smul] at h1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  rw [hrow s, h1]
  exact resp_det_rank_one _ _ _ _

/-! ### The pencil -/

omit [Fintype V] [DecidableEq V] in
/-- One coefficient of the pencil is a rank-one change. -/
private theorem resp_arrA_update (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ) (i : ι)
    (s : ℂ) : arrA A J (Function.update z i s) = arrA A J (Function.update z i 0) +
      s • vecMulVec (fun x => (J x i : ℂ)) fun x => (J x i : ℂ) := by
  have hu : ∀ j, Function.update z i s j =
      Function.update z i 0 j + if j = i then s else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  ext x y
  simp only [arrA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply (N := (colC J)ᵀ), Matrix.mul_diagonal, Matrix.transpose_apply,
    vecMulVec_apply]
  rw [add_assoc]
  refine congrArg (A x y + ·) ?_
  simp only [hu, mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, colC, Matrix.map_apply]
  ring

omit [DecidableEq V] in
/-- The imaginary part of the form of the pencil. -/
private theorem resp_pencil_im (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ) (w : V → ℂ) :
    (star w ⬝ᵥ (arrA A J z *ᵥ w)).im = (star w ⬝ᵥ (A *ᵥ w)).im +
      ∑ j, (z j).im * ‖((colC J)ᵀ *ᵥ w) j‖ ^ 2 := by
  have hC : (colC J)ᵀᴴ = colC J := by
    ext i j
    simp [colC]
  have h1 : star w ᵥ* colC J = star ((colC J)ᵀ *ᵥ w) := by
    rw [Matrix.star_mulVec, hC]
  have h2 : star w ⬝ᵥ ((colC J * diagonal z * (colC J)ᵀ) *ᵥ w) =
      ∑ j, z j * ((‖((colC J)ᵀ *ᵥ w) j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, h1, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, Complex.conj_mul']
    norm_cast
  rw [arrA, Matrix.add_mulVec, dotProduct_add, h2, Complex.add_im, Complex.im_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  exact Complex.im_mul_ofReal _ _

/-- The dissipation of the pencil is at least the height. -/
private theorem resp_pencil_lower {ε : ℝ} {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ j, (z j).im ≤ 0) (w : V → ℂ) :
    ε * ‖WithLp.toLp 2 w‖ ^ 2 ≤ -(star w ⬝ᵥ (arrA A J z *ᵥ w)).im := by
  have h0 := h.height.dotProduct_mulVec_nonneg w
  have e : (2 * Complex.I)⁻¹ • (Aᴴ - A) = -((2 * Complex.I)⁻¹ • (A - Aᴴ)) := by
    rw [← smul_neg, neg_sub]
  rw [e, Matrix.sub_mulVec, Matrix.neg_mulVec, dotProduct_sub, dotProduct_neg, resp_form_im,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, resp_norm_sq] at h0
  have h1 := (Complex.nonneg_iff.1 h0).1
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, smul_eq_mul,
    Complex.re_ofReal_mul] at h1
  have h2 : ∑ j, (z j).im * ‖((colC J)ᵀ *ᵥ w) j‖ ^ 2 ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hz j) (sq_nonneg _)
  rw [resp_pencil_im]
  linarith

/-- With a positive height and passive coefficients the pencil is invertible, with the inverse
bounded by the reciprocal height. -/
theorem arr_isUnit {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A) (J : Matrix V ι ℝ)
    {z : ι → ℂ} (hz : ∀ j, (z j).im ≤ 0) :
    IsUnit (arrA A J z).det ∧ ‖arrG A J z‖ ≤ ε⁻¹ := by
  have hdet : (arrA A J z).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 := resp_pencil_lower h J hz v
    rw [hv0, dotProduct_zero, Complex.zero_im, neg_zero] at h1
    have h2 : 0 < ‖WithLp.toLp 2 v‖ ^ 2 := by
      have : WithLp.toLp 2 v ≠ 0 := by simpa using hv
      positivity
    exact absurd h1 (not_le.2 (mul_pos hε h2))
  have hu : IsUnit (arrA A J z).det := isUnit_iff_ne_zero.2 hdet
  refine ⟨hu, resp_opNorm_le _ (inv_nonneg.2 hε.le) fun x => ?_⟩
  set w := arrG A J z *ᵥ x with hw
  have hx : arrA A J z *ᵥ w = x := by
    rw [hw, arrG, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have h1 := resp_pencil_lower h J hz w
  rw [hx] at h1
  have h2 : ε * ‖WithLp.toLp 2 w‖ ^ 2 ≤ ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 x‖ :=
    h1.trans ((neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (resp_dot_le w x)))
  rw [inv_mul_eq_div, le_div_iff₀ hε]
  rcases (norm_nonneg (WithLp.toLp 2 w)).eq_or_lt with h3 | h3
  · rw [← h3, zero_mul]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by linarith [h2]) h3

/-- The imaginary part identity of the compression, as an inequality. -/
private theorem resp_Y_form {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ j, (z j).im ≤ 0) (v : ι → ℂ) :
    ε * ‖WithLp.toLp 2 (arrG A J z *ᵥ (colC J *ᵥ v))‖ ^ 2 +
        ∑ j, -(z j).im * ‖(arrY A J z *ᵥ v) j‖ ^ 2 ≤
      (star v ⬝ᵥ (arrY A J z *ᵥ v)).im := by
  have hu := (arr_isUnit hε h J hz).1
  set w := arrG A J z *ᵥ (colC J *ᵥ v) with hw
  have hM : arrA A J z *ᵥ w = colC J *ᵥ v := by
    rw [hw, arrG, Matrix.mulVec_mulVec (colC J *ᵥ v), Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mulVec]
  have hY : arrY A J z *ᵥ v = (colC J)ᵀ *ᵥ w := by
    rw [hw, arrY, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hC : (colC J)ᴴ = (colC J)ᵀ := by
    ext i j
    simp [colC]
  have h1 : star v ⬝ᵥ (arrY A J z *ᵥ v) = star (star w ⬝ᵥ (arrA A J z *ᵥ w)) := by
    rw [hY, Matrix.dotProduct_mulVec, ← hC, ← Matrix.star_mulVec, ← hM, Matrix.star_dotProduct]
  have h2 : (star v ⬝ᵥ (arrY A J z *ᵥ v)).im = -(star w ⬝ᵥ (arrA A J z *ᵥ w)).im := by
    rw [h1, Complex.star_def, Complex.conj_im]
  rw [h2, hY, resp_pencil_im]
  have h3 := resp_pencil_lower h J (z := 0) (fun _ => by simp) w
  rw [resp_pencil_im] at h3
  simp only [Pi.zero_apply, Complex.zero_im, zero_mul, Finset.sum_const_zero, add_zero] at h3
  simp only [neg_mul, Finset.sum_neg_distrib]
  linarith

/-- The compression is passive. -/
private theorem resp_Y_im {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ j, (z j).im ≤ 0) (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ (arrY A J z *ᵥ v)).im := by
  refine le_trans (add_nonneg (mul_nonneg hε.le (sq_nonneg _)) ?_) (resp_Y_form hε h J hz v)
  exact Finset.sum_nonneg fun j _ => mul_nonneg (neg_nonneg.2 (hz j)) (sq_nonneg _)

/-! ### Blocks of the compression -/

omit [DecidableEq ι] in
/-- A sum over the extension by zero is a sum over the subset. -/
private theorem resp_sum_extend (Q : Finset ι) (x : Q → ℂ) (f : ι → ℂ → ℂ) (hf : ∀ j, f j 0 = 0) :
    ∑ j, f j (Function.extend Subtype.val x 0 j) = ∑ k : Q, f k (x k) := by
  have h1 : ∑ j, f j (Function.extend Subtype.val x 0 j) =
      ∑ j ∈ Q, f j (Function.extend Subtype.val x 0 j) := by
    refine (Finset.sum_subset (Finset.subset_univ Q) fun j _ hj => ?_).symm
    rw [Function.extend_apply' _ _ _ (by
      rintro ⟨k, hk⟩
      exact hj (hk ▸ k.property))]
    exact hf j
  rw [h1, ← Finset.sum_coe_sort Q]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Subtype.val_injective.extend_apply]

omit [DecidableEq ι] in
/-- A block applied to a vector, through the extension by zero. -/
private theorem resp_blk_mulVec (Y : Matrix ι ι ℂ) (P Q : Finset ι) (x : Q → ℂ) :
    blkOn Y P Q *ᵥ x = fun j : P => (Y *ᵥ Function.extend Subtype.val x 0) j := by
  funext j
  exact (resp_sum_extend Q x (fun k a => Y j k * a) fun _ => mul_zero _).symm

/-- Dissipation at the coefficients in `P` bounds the block from `Q` to `P`. -/
private theorem resp_blk_form {ε β : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ j, (z j).im ≤ 0) {P : Finset ι}
    (hP : ∀ j ∈ P, (z j).im ≤ -β) (Q : Finset ι) (x : Q → ℂ) :
    β * ‖WithLp.toLp 2 (blkOn (arrY A J z) P Q *ᵥ x)‖ ^ 2 ≤
      (star x ⬝ᵥ (blkOn (arrY A J z) Q Q *ᵥ x)).im := by
  set v : ι → ℂ := Function.extend Subtype.val x 0 with hv
  have h1 : β * ‖WithLp.toLp 2 (blkOn (arrY A J z) P Q *ᵥ x)‖ ^ 2 ≤
      ∑ j, -(z j).im * ‖(arrY A J z *ᵥ v) j‖ ^ 2 := by
    rw [resp_blk_mulVec, EuclideanSpace.norm_sq_eq, Finset.mul_sum, ← hv]
    rw [Finset.sum_coe_sort P fun j => β * ‖(arrY A J z *ᵥ v) j‖ ^ 2]
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P) fun j _ _ => ?_)
    · exact mul_le_mul_of_nonneg_right (le_neg.1 (hP j hj)) (sq_nonneg _)
    · exact mul_nonneg (neg_nonneg.2 (hz j)) (sq_nonneg _)
  have h2 : star v ⬝ᵥ (arrY A J z *ᵥ v) = star x ⬝ᵥ (blkOn (arrY A J z) Q Q *ᵥ x) := by
    rw [resp_blk_mulVec, ← hv]
    exact resp_sum_extend Q x (fun j a => star a * (arrY A J z *ᵥ v) j) fun _ => by simp
  have h3 := resp_Y_form hε h J hz v
  rw [h2] at h3
  have h4 : 0 ≤ ε * ‖WithLp.toLp 2 (arrG A J z *ᵥ (colC J *ᵥ v))‖ ^ 2 :=
    mul_nonneg hε.le (sq_nonneg _)
  linarith

/-- The imaginary part identity, §48.2 [sub:fractional-2]: dissipation at the coefficients in `P`
bounds the block there and the cross blocks. -/
theorem arr_blocks {ε β : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ j, (z j).im ≤ 0) (hβ : 0 < β) {P : Finset ι}
    (hP : ∀ j ∈ P, (z j).im ≤ -β) (Q : Finset ι) :
    ‖blkOn (arrY A J z) P P‖ ≤ β⁻¹ ∧
      ‖blkOn (arrY A J z) P Q‖ ^ 2 ≤ β⁻¹ * ‖blkOn (arrY A J z) Q Q‖ := by
  have hform : ∀ (R : Finset ι) (x : R → ℂ),
      β * ‖WithLp.toLp 2 (blkOn (arrY A J z) P R *ᵥ x)‖ ^ 2 ≤
        ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 (blkOn (arrY A J z) R R *ᵥ x)‖ := fun R x =>
    (resp_blk_form hε h J hz hP R x).trans
      ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (resp_dot_le _ _)))
  constructor
  · refine resp_opNorm_le _ (inv_nonneg.2 hβ.le) fun x => ?_
    have h1 := hform P x
    rw [inv_mul_eq_div, le_div_iff₀ hβ]
    rcases (norm_nonneg (WithLp.toLp 2 (blkOn (arrY A J z) P P *ᵥ x))).eq_or_lt with h2 | h2
    · rw [← h2, zero_mul]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by linarith [h1]) h2
  · set b := β⁻¹ * ‖blkOn (arrY A J z) Q Q‖ with hb
    have hb0 : 0 ≤ b := mul_nonneg (inv_nonneg.2 hβ.le) (norm_nonneg _)
    have h1 : ‖blkOn (arrY A J z) P Q‖ ≤ Real.sqrt b := by
      refine resp_opNorm_le _ (Real.sqrt_nonneg _) fun x => ?_
      have h2 := (hform Q x).trans
        (mul_le_mul_of_nonneg_left (resp_mulVec_le (blkOn (arrY A J z) Q Q) x) (norm_nonneg _))
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      rw [mul_pow, Real.sq_sqrt hb0, hb, mul_assoc, inv_mul_eq_div, le_div_iff₀ hβ]
      nlinarith [h2]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (Real.sq_sqrt hb0)

/-! ### Changes of the coefficients -/

/-- The change of the coefficients: the inverse identity for the compression and for the readings,
and the determinant. -/
theorem arr_update {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A) (J : Matrix V ι ℝ)
    {z z' : ι → ℂ} (hz : ∀ j, (z j).im ≤ 0) (hz' : ∀ j, (z' j).im ≤ 0) (q : V → ℂ) :
    arrY A J z' = arrY A J z - arrY A J z * diagonal (z' - z) * arrY A J z' ∧
      arrR A J z' q = arrR A J z q - arrY A J z *ᵥ (diagonal (z' - z) *ᵥ arrR A J z' q) ∧
      arrD A J z' = arrD A J z * (1 + diagonal (z' - z) * arrY A J z).det := by
  have hu := (arr_isUnit hε h J hz).1
  have hu' := (arr_isUnit hε h J hz').1
  have hA : arrA A J z' = arrA A J z + colC J * diagonal (z' - z) * (colC J)ᵀ := by
    have hd : diagonal (z' - z) = diagonal z' - diagonal z := (Matrix.diagonal_sub z' z).symm
    rw [arrA, arrA, hd, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have key : arrG A J z' = arrG A J z -
      arrG A J z * (colC J * diagonal (z' - z) * (colC J)ᵀ) * arrG A J z' := by
    have e : colC J * diagonal (z' - z) * (colC J)ᵀ = arrA A J z' - arrA A J z := by
      rw [hA]
      abel
    rw [e, arrG, arrG, Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu', Matrix.mul_one]
    abel
  have hR : ∀ w, arrR A J w q = (colC J)ᵀ *ᵥ (arrG A J w *ᵥ q) := fun w => by
    funext j
    simp [arrR, arrV, Matrix.mulVec, dotProduct, colC]
  refine ⟨?_, ?_, ?_⟩
  · unfold arrY
    conv_lhs => rw [key]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  · rw [hR, hR]
    conv_lhs => rw [key]
    unfold arrY
    simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · have hf : arrA A J z' = arrA A J z *
        (1 + arrG A J z * colC J * (diagonal (z' - z) * (colC J)ᵀ)) := by
      rw [hA, Matrix.mul_add, Matrix.mul_one, arrG, Matrix.mul_assoc (arrA A J z)⁻¹,
        Matrix.mul_nonsing_inv_cancel_left _ _ hu, Matrix.mul_assoc]
    unfold arrD
    rw [hf, Matrix.det_mul, Matrix.det_one_add_mul_comm]
    unfold arrY
    simp only [Matrix.mul_assoc]

/-- The determinant and the bordered determinants are multiaffine in the coefficients. -/
theorem arr_multiAffine (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (q : V → ℂ) (g : V → ℝ) :
    MultiAffine (arrD A J) ∧ (MultiAffine fun z => arrB A J z q g) ∧
      ∀ z, arrD A J z ≠ 0 → arrB A J z q g = arrD A J z * arrV A J z q g := by
  refine ⟨fun z i s => ?_, fun z i s => ?_, fun z hz => ?_⟩
  · unfold arrD
    rw [resp_arrA_update A J z i s, resp_arrA_update A J z i 1, one_smul]
    exact resp_det_rank_one _ _ _ _
  · simp only [arrB]
    rw [resp_arrA_update A J z i s, resp_arrA_update A J z i 1, one_smul, resp_adj_rank_one,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
  · unfold arrD at hz
    rw [arrB, arrD, arrV, arrG, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, mul_inv_cancel_left₀ hz]

/-- Additional damping does not decrease the determinant. -/
theorem arr_det_damp {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ j, (z j).im ≤ 0) {c : ι → ℝ} (hc : ∀ j, 0 ≤ c j) :
    ‖arrD A J z‖ ≤ ‖arrD A J fun j => z j - (c j : ℂ) * Complex.I‖ := by
  set z' : ι → ℂ := fun j => z j - (c j : ℂ) * Complex.I with hz'def
  have hz' : ∀ j, (z' j).im ≤ 0 := fun j => by
    have h1 := hz j
    have h2 := hc j
    simp only [hz'def, Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re]
    linarith
  have h3 := (arr_update hε h J hz hz' 0).2.2
  set S : Matrix ι ι ℂ := diagonal fun j => ((Real.sqrt (c j) : ℝ) : ℂ) with hS
  have hd : diagonal (z' - z) = S * ((-Complex.I) • S) := by
    rw [hS, ← Matrix.diagonal_smul, Matrix.diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun j => ?_)
    have h1 : ((Real.sqrt (c j) : ℝ) : ℂ) * ((Real.sqrt (c j) : ℝ) : ℂ) = (c j : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hc j)]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz'def]
    linear_combination Complex.I * h1
  have h4 : (1 + diagonal (z' - z) * arrY A J z).det =
      (1 - (((1 : ℝ) : ℂ) * Complex.I) • (S * arrY A J z * S)).det := by
    rw [hd, Matrix.mul_assoc, Matrix.det_one_add_mul_comm, Matrix.smul_mul, Matrix.smul_mul,
      neg_smul, ← sub_eq_add_neg, Complex.ofReal_one, one_mul]
  have hSh : Sᴴ = S := by
    rw [hS, Matrix.diagonal_conjTranspose]
    exact congrArg diagonal (funext fun j => Complex.conj_ofReal _)
  have h5 : 1 ≤ ‖(1 + diagonal (z' - z) * arrY A J z).det‖ := by
    rw [h4]
    refine resp_one_le_det _ fun v => ?_
    have h6 : star v ⬝ᵥ ((S * arrY A J z * S) *ᵥ v) =
        star (S *ᵥ v) ⬝ᵥ (arrY A J z *ᵥ (S *ᵥ v)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, hSh]
    rw [resp_shift_re, h6, one_mul]
    exact le_add_of_nonneg_right (resp_Y_im hε h J hz _)
  rw [h3, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) h5

/-! ### Passive matrices -/

/-- (50.2) [eq:P71] and the determinant bounds of §48.2 [sub:fractional-2] for a passive matrix. -/
theorem det_passive {Y : Matrix ι ι ℂ} (hY : ((2 * Complex.I)⁻¹ • (Y - Yᴴ)).PosSemidef) {a : ℝ}
    (ha : 0 ≤ a) {δ : ℝ} {Δ : ι → ℂ} (hΔ : ∀ j, ‖Δ j‖ ≤ δ) :
    1 ≤ ‖(1 - (((a : ℂ) * Complex.I) • Y)).det‖ ∧
      a * ‖Y‖ - 1 ≤ ‖(1 - (((a : ℂ) * Complex.I) • Y)).det‖ ∧
      ‖(1 + diagonal Δ * Y).det‖ ≤ (1 + δ * ‖Y‖) ^ Fintype.card ι := by
  have hY' : ∀ u : ι → ℂ, 0 ≤ (star u ⬝ᵥ (Y *ᵥ u)).im := fun u => by
    have h1 := hY.dotProduct_mulVec_nonneg u
    rw [resp_form_im] at h1
    exact Complex.zero_le_real.1 h1
  set T : Matrix ι ι ℂ := 1 - (((a : ℂ) * Complex.I) • Y) with hT
  have hre : ∀ v : ι → ℂ, ‖WithLp.toLp 2 v‖ ^ 2 ≤ (star v ⬝ᵥ (T *ᵥ v)).re := fun v => by
    rw [hT, resp_shift_re]
    exact le_add_of_nonneg_right (mul_nonneg ha (hY' v))
  have hlow : ∀ v : ι → ℂ, ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 (T *ᵥ v)‖ := fun v => by
    have h1 := (hre v).trans ((Complex.re_le_norm _).trans (resp_dot_le v (T *ᵥ v)))
    rcases (norm_nonneg (WithLp.toLp 2 v)).eq_or_lt with h2 | h2
    · rw [← h2]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_left (by rwa [← sq]) h2
  refine ⟨resp_one_le_det T hre, ?_, ?_⟩
  · have h1 := resp_norm_le_det T hlow
    have h2 : a * ‖Y‖ ≤ 1 + ‖T‖ := by
      have e : ((a : ℂ) * Complex.I) • Y = 1 - T := by
        rw [hT, sub_sub_cancel]
      have h3 : ‖((a : ℂ) * Complex.I) • Y‖ = a * ‖Y‖ := by
        rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
          abs_of_nonneg ha]
      rw [← h3, e]
      exact (norm_sub_le _ _).trans (add_le_add resp_norm_one le_rfl)
    linarith
  · rcases isEmpty_or_nonempty ι with h0 | ⟨⟨j⟩⟩
    · rw [Matrix.det_isEmpty, Fintype.card_eq_zero, pow_zero, norm_one]
    · have hδ : 0 ≤ δ := (norm_nonneg _).trans (hΔ j)
      refine (resp_det_le _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      refine (norm_add_le _ _).trans (add_le_add resp_norm_one ?_)
      refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg hδ).2 hΔ

end AndersonEdge.Pins
