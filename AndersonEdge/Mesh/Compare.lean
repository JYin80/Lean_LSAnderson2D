module

public import AndersonEdge.Mesh.FormGap
public import AndersonEdge.Mesh.HighFreq
public import AndersonEdge.Mesh.Inverse

/-!
# Comparison of the inverses on two meshes

(8.2) [disp:proxy:2] in operator and Hilbert–Schmidt norm, on the pieces.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N N' : ℕ} [NeZero N] [NeZero N']

/-- `𝓡_N - 𝓡_{N'}` on the pieces, (8.2) [disp:proxy:2]. -/
def meshDiff (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N') (h h' u : ℝ) (g : ι → ℝ) :
    Matrix ι ι ℂ :=
  meshLift S c (meshK h u (meshField S c g))⁻¹ -
    meshLift S c' (meshK h' u (meshField S c' g))⁻¹

/-- The event of (8.2) [disp:proxy:2]: both matrices are invertible, and the two norms of the
difference are at most `ε` and `δ`. -/
structure MeshClose (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N') (h h' u ε δ : ℝ)
    (g : ι → ℝ) : Prop where
  /-- The inverse on the first mesh exists. -/
  fst : IsUnit (meshK h u (meshField S c g)).det
  /-- The inverse on the second mesh exists. -/
  snd : IsUnit (meshK h' u (meshField S c' g)).det
  /-- The operator norm of the difference. -/
  op : opOn (meshDiff S c c' h h' u g) Finset.univ Finset.univ ≤ ε
  /-- The Hilbert–Schmidt norm of the difference. -/
  hs : hsOn (meshDiff S c c' h h' u g) Finset.univ Finset.univ ≤ δ

/-! ### Operator and Hilbert–Schmidt norms -/

section Norms

open scoped Matrix.Norms.L2Operator

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
/-- An isometry has norm at most one. -/
private lemma compare_iso_le (J : Matrix m n ℂ) (hJ : J.conjTranspose * J = 1) : ‖J‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self J
  rw [hJ] at h2
  nlinarith [norm_nonneg J]

/-- An isometry on both sides does not increase the operator norm. -/
private lemma compare_op_sandwich (J : Matrix m n ℂ) (hJ : J.conjTranspose * J = 1)
    (M : Matrix n n ℂ) : ‖J * M * J.conjTranspose‖ ≤ ‖M‖ := by
  have h1 := compare_iso_le J hJ
  have h2 : ‖J.conjTranspose‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  calc ‖J * M * J.conjTranspose‖ ≤ ‖J * M‖ * ‖J.conjTranspose‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖J * M‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ ‖J‖ * ‖M‖ := by rw [mul_one]; exact Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * ‖M‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖M‖ := one_mul _

omit [DecidableEq m] in
/-- The norm on all indices is the operator norm of the matrix. -/
private lemma compare_opOn_univ (G : Matrix m n ℂ) :
    opOn G Finset.univ Finset.univ = ‖G‖ := by
  classical
  have hsub : ∀ {m' n' : Type _} [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']
      {m n : Type _} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
      (G : Matrix m n ℂ) (e : m' ≃ m) (f : n' ≃ n), ‖G.submatrix e f‖ ≤ ‖G‖ := by
    intro m' n' _ _ _ _ m n _ _ _ _ G e f
    have h : G.submatrix e f =
        (1 : Matrix m m ℂ).submatrix e (Equiv.refl m) * G *
          (1 : Matrix n n ℂ).submatrix (Equiv.refl n) f := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
    have h1 : ‖(1 : Matrix m m ℂ).submatrix e (Equiv.refl m)‖ ≤ 1 := by
      refine compare_iso_le _ ?_
      rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, Matrix.submatrix_mul_equiv,
        Matrix.one_mul]
      exact Matrix.submatrix_id_id _
    have h2 : ‖(1 : Matrix n n ℂ).submatrix (Equiv.refl n) f‖ ≤ 1 := by
      refine compare_iso_le _ ?_
      rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, Matrix.submatrix_mul_equiv,
        Matrix.one_mul]
      exact Matrix.submatrix_one_equiv f
    rw [h]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) h2).trans ((Matrix.l2_opNorm_mul _ _).trans ?_)
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  let e : (Finset.univ : Finset m) ≃ m := Equiv.subtypeUnivEquiv Finset.mem_univ
  let f : (Finset.univ : Finset n) ≃ n := Equiv.subtypeUnivEquiv Finset.mem_univ
  have h : opOn G Finset.univ Finset.univ = ‖G.submatrix e f‖ := rfl
  rw [h]
  refine le_antisymm (hsub G e f) ?_
  have h1 := hsub (G.submatrix e f) e.symm f.symm
  rwa [Matrix.submatrix_submatrix, e.self_comp_symm, f.self_comp_symm,
    Matrix.submatrix_id_id] at h1

omit [DecidableEq m] [DecidableEq n] in
/-- The Hilbert–Schmidt norm is the Euclidean norm of the entries. -/
private lemma compare_hs_eq (G : Matrix m n ℂ) :
    hsOn G Finset.univ Finset.univ =
      ‖(WithLp.toLp 2 fun p : m × n => G p.1 p.2 : EuclideanSpace ℂ (m × n))‖ := by
  rw [EuclideanSpace.norm_eq, hsOn, Fintype.sum_prod_type]

omit [DecidableEq m] [DecidableEq n] in
/-- The triangle inequality for the Hilbert–Schmidt norm. -/
private lemma compare_hs_add (A B : Matrix m n ℂ) :
    hsOn (A + B) Finset.univ Finset.univ ≤
      hsOn A Finset.univ Finset.univ + hsOn B Finset.univ Finset.univ := by
  simp only [compare_hs_eq]
  exact norm_add_le (WithLp.toLp 2 fun p : m × n => A p.1 p.2 : EuclideanSpace ℂ (m × n))
    (WithLp.toLp 2 fun p : m × n => B p.1 p.2)

omit [DecidableEq m] [DecidableEq n] in
/-- The triangle inequality for a difference in the Hilbert–Schmidt norm. -/
private lemma compare_hs_sub (A B : Matrix m n ℂ) :
    hsOn (A - B) Finset.univ Finset.univ ≤
      hsOn A Finset.univ Finset.univ + hsOn B Finset.univ Finset.univ := by
  simp only [compare_hs_eq]
  exact norm_sub_le (WithLp.toLp 2 fun p : m × n => A p.1 p.2 : EuclideanSpace ℂ (m × n))
    (WithLp.toLp 2 fun p : m × n => B p.1 p.2)

omit [DecidableEq m] [DecidableEq n] in
/-- The squared Hilbert–Schmidt norm is the trace of `G* G`. -/
private lemma compare_hs_trace (G : Matrix m n ℂ) :
    ((∑ x, ∑ y, ‖G x y‖ ^ 2 : ℝ) : ℂ) = (G.conjTranspose * G).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  push_cast
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => (Complex.conj_mul' _).symm

omit [DecidableEq m] in
/-- An isometry on both sides keeps the Hilbert–Schmidt norm. -/
private lemma compare_hs_sandwich (J : Matrix m n ℂ) (hJ : J.conjTranspose * J = 1)
    (M : Matrix n n ℂ) :
    hsOn (J * M * J.conjTranspose) Finset.univ Finset.univ = hsOn M Finset.univ Finset.univ := by
  unfold hsOn
  congr 1
  apply Complex.ofReal_injective
  rw [compare_hs_trace, compare_hs_trace]
  have h : (J * M * J.conjTranspose).conjTranspose * (J * M * J.conjTranspose) =
      J * (M.conjTranspose * M) * J.conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J.conjTranspose J, hJ, Matrix.one_mul]
  rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hJ, Matrix.one_mul]

/-- The Hilbert–Schmidt norm of a diagonal matrix. -/
private lemma compare_hs_diag (d : m → ℂ) :
    hsOn (Matrix.diagonal d) Finset.univ Finset.univ = Real.sqrt (∑ i, ‖d i‖ ^ 2) := by
  unfold hsOn
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.diagonal_apply_ne _ hj.symm])
    (fun h => absurd (Finset.mem_univ i) h), Matrix.diagonal_apply_eq]

omit [DecidableEq m] in
/-- A bilinear bound gives a bound of the operator norm, §8.6 [ss:proxy:6]. -/
private lemma compare_op_le (G : Matrix m n ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ (f : n → ℂ) (g : m → ℂ), ‖∑ i, star (g i) * G.mulVec f i‖ ≤
      M * Real.sqrt (∑ i, ‖f i‖ ^ 2) * Real.sqrt (∑ i, ‖g i‖ ^ 2)) :
    opOn G Finset.univ Finset.univ ≤ M := by
  rw [compare_opOn_univ, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  set y : m → ℂ := G.mulVec x.ofLp with hy
  have h1 : ‖(Matrix.toEuclideanLin (𝕜 := ℂ) ≪≫ₗ LinearMap.toContinuousLinearMap) G x‖ =
      Real.sqrt (∑ i, ‖y i‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    rfl
  have h2 := h x.ofLp y
  have h3 : ∑ i, star (y i) * y i = ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' _
  have h0 : 0 ≤ ∑ i, ‖y i‖ ^ 2 := by positivity
  rw [← hy, h3, Complex.norm_real, Real.norm_of_nonneg h0] at h2
  rw [h1, EuclideanSpace.norm_eq x]
  set s := Real.sqrt (∑ i, ‖y i‖ ^ 2)
  have hs : s * s = ∑ i, ‖y i‖ ^ 2 := Real.mul_self_sqrt h0
  rw [← hs] at h2
  rcases (Real.sqrt_nonneg (∑ i, ‖y i‖ ^ 2)).eq_or_lt with h4 | h4
  · change s ≤ _
    rw [show s = 0 from h4.symm]
    positivity
  · exact le_of_mul_le_mul_right h2 h4

omit [DecidableEq m] in
/-- The operator norm is at most the Hilbert–Schmidt norm. -/
private lemma compare_op_le_hs (G : Matrix m n ℂ) :
    opOn G Finset.univ Finset.univ ≤ hsOn G Finset.univ Finset.univ := by
  refine compare_op_le G (Real.sqrt_nonneg _) fun f g => ?_
  have h1 : ∀ i, ‖G.mulVec f i‖ ^ 2 ≤ (∑ j, ‖G i j‖ ^ 2) * ∑ j, ‖f j‖ ^ 2 := by
    intro i
    have h2 : ‖G.mulVec f i‖ ≤ ∑ j, ‖G i j‖ * ‖f j‖ :=
      (norm_sum_le Finset.univ fun j => G i j * f j).trans_eq
        (Finset.sum_congr rfl fun j _ => norm_mul _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have h3 : ‖∑ i, star (g i) * G.mulVec f i‖ ≤ ∑ i, ‖g i‖ * ‖G.mulVec f i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star])
  refine h3.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [hsOn, ← Real.sqrt_mul (by positivity), Finset.sum_mul]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => h1 i)

/-- The spectral decomposition, written with an isometry. -/
private lemma compare_spectral {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    ∃ U : Matrix n n ℂ, U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧
      K = U * Matrix.diagonal (fun i => (hK.eigenvalues i : ℂ)) * U.conjTranspose := by
  refine ⟨hK.eigenvectorUnitary, Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _, ?_⟩
  have h := hK.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

/-- The Hilbert–Schmidt norm of a self-adjoint matrix of rank at most `d`, end of
§8.6 [ss:proxy:6]. -/
private lemma compare_rank_hs {M : Matrix n n ℂ} (hM : M.IsHermitian) {d : ℝ}
    (hd : (M.rank : ℝ) ≤ d) : hsOn M Finset.univ Finset.univ ≤ Real.sqrt d * ‖M‖ := by
  obtain ⟨U, h1, h2, h3⟩ := compare_spectral hM
  have h4 : ∀ i, ‖(hM.eigenvalues i : ℂ)‖ ≤ ‖M‖ := by
    intro i
    have h5 : Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) =
        U.conjTranspose * M * U.conjTranspose.conjTranspose := by
      rw [Matrix.conjTranspose_conjTranspose]
      conv_rhs => rw [h3]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one, ← Matrix.mul_assoc, h1,
        Matrix.one_mul]
    have h6 := compare_op_sandwich U.conjTranspose
      (by rw [Matrix.conjTranspose_conjTranspose, h2]) M
    rw [← h5, Matrix.l2_opNorm_diagonal] at h6
    exact (norm_le_pi_norm (fun i => (hM.eigenvalues i : ℂ)) i).trans h6
  have h7 : hsOn M Finset.univ Finset.univ =
      Real.sqrt (∑ i, ‖(hM.eigenvalues i : ℂ)‖ ^ 2) := by
    conv_lhs => rw [h3]
    rw [compare_hs_sandwich U h1, compare_hs_diag]
  have h8 : ∑ i, ‖(hM.eigenvalues i : ℂ)‖ ^ 2 ≤ M.rank * ‖M‖ ^ 2 := by
    rw [hM.rank_eq_card_non_zero_eigs, Fintype.card_subtype, ← nsmul_eq_mul, ← Finset.sum_const,
      Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact pow_le_pow_left₀ (norm_nonneg _) (h4 i) 2
    · rw [not_not.1 h]
      simp
  rw [h7]
  refine (Real.sqrt_le_sqrt (h8.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _)))).trans_eq ?_
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

omit [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n] in
/-- The rank of a difference. -/
private lemma compare_rank_sub [Finite m] [Finite n] (A B : Matrix m n ℂ) :
    (A - B).rank ≤ A.rank + B.rank := by
  have := Fintype.ofFinite n
  have h : LinearMap.range (A - B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec]
    exact Submodule.sub_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin]
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-! ### The cut of an inverse -/

omit [DecidableEq n] in
/-- The sum of the inverse squares of the eigenvalues above a level, end of §8.6 [ss:proxy:6]. -/
private lemma compare_tail {a : n → ℝ} {B T : ℝ} (hT : 1 ≤ T) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 ≤ t → ((Finset.univ.filter fun i => |a i| ≤ t).card : ℝ) ≤ B * (1 + t)) :
    ∑ i with T < |a i|, (|a i| ^ 2)⁻¹ ≤ 8 * B / T := by
  have hT0 : 0 < T := by linarith
  have key : ∀ k : ℕ, ∑ i with T < |a i| ∧ |a i| ≤ 2 ^ k * T, (|a i| ^ 2)⁻¹ ≤
      8 * B / T * (1 - (2 ^ k)⁻¹) := by
    intro k
    induction k with
    | zero =>
      rw [Finset.filter_false_of_mem fun i _ hi => by
        rw [pow_zero, one_mul] at hi; exact absurd hi.2 (not_le.2 hi.1)]
      simp
    | succ k ih =>
      have h2k : (0 : ℝ) < 2 ^ k := by positivity
      have hsplit : ∑ i with T < |a i| ∧ |a i| ≤ 2 ^ (k + 1) * T, (|a i| ^ 2)⁻¹ ≤
          (∑ i with T < |a i| ∧ |a i| ≤ 2 ^ k * T, (|a i| ^ 2)⁻¹) +
            ∑ i with |a i| ≤ 2 ^ (k + 1) * T, ((2 ^ k * T) ^ 2)⁻¹ := by
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h1 : T < |a i| ∧ |a i| ≤ 2 ^ k * T
        · have h2 : T < |a i| ∧ |a i| ≤ 2 ^ (k + 1) * T :=
            ⟨h1.1, h1.2.trans (by rw [pow_succ]; nlinarith)⟩
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h2.2]
          exact le_add_of_nonneg_right (by positivity)
        · rw [ite_eq_right h1, zero_add]
          by_cases h2 : T < |a i| ∧ |a i| ≤ 2 ^ (k + 1) * T
          · rw [ite_eq_left h2, ite_eq_left h2.2]
            have h3 : 2 ^ k * T < |a i| := not_le.1 fun h4 => h1 ⟨h2.1, h4⟩
            exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h3.le 2)
          · rw [ite_eq_right h2]
            split_ifs <;> positivity
      have h1 := h (2 ^ (k + 1) * T) (by positivity)
      have h2 : ∑ i with |a i| ≤ 2 ^ (k + 1) * T, ((2 ^ k * T) ^ 2)⁻¹ ≤
          8 * B / T * ((2 ^ k)⁻¹ - (2 ^ (k + 1))⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have h3 : 1 ≤ 2 ^ (k + 1) * T :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hT
        calc _ ≤ B * (2 * (2 ^ (k + 1) * T)) * ((2 ^ k * T) ^ 2)⁻¹ := by
              refine mul_le_mul_of_nonneg_right (h1.trans ?_) (by positivity)
              exact mul_le_mul_of_nonneg_left (by linarith) hB
          _ = 8 * B / T * ((2 ^ k)⁻¹ - (2 ^ (k + 1))⁻¹) := by
              rw [pow_succ]
              field_simp
              ring
      calc _ ≤ _ := hsplit.trans (add_le_add ih h2)
        _ = _ := by ring
  obtain ⟨M, hM⟩ := (Set.finite_range fun i => |a i|).bddAbove
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M (one_lt_two (α := ℝ))
  have h1 : (Finset.univ.filter fun i => T < |a i|) =
      Finset.univ.filter fun i => T < |a i| ∧ |a i| ≤ 2 ^ k * T := by
    refine Finset.filter_congr fun i _ => ⟨fun h2 => ⟨h2, ?_⟩, fun h2 => h2.1⟩
    exact (hM ⟨i, rfl⟩).trans (hk.le.trans (le_mul_of_one_le_right (by positivity) hT))
  rw [h1]
  refine (key k).trans (mul_le_of_le_one_right (by positivity) ?_)
  have : (0 : ℝ) < (2 ^ k)⁻¹ := by positivity
  linarith

/-- The inverse of a self-adjoint matrix is a matrix of small rank plus a small remainder, end of
§8.6 [ss:proxy:6]. -/
private lemma compare_cut {K : Matrix n n ℂ} (hK : K.IsHermitian) (J : Matrix m n ℂ)
    (hJ : J.conjTranspose * J = 1) (hdet : IsUnit K.det) {B T : ℝ} (hB : 0 ≤ B) (hT : 1 ≤ T)
    (h : ∀ t : ℝ, 0 ≤ t → (specCount hK t : ℝ) ≤ B * (1 + t)) :
    ∃ P Q : Matrix m m ℂ, J * K⁻¹ * J.conjTranspose = P + Q ∧ P.IsHermitian ∧
      (P.rank : ℝ) ≤ 2 * B * T ∧ ‖Q‖ ≤ T⁻¹ ∧
      hsOn Q Finset.univ Finset.univ ≤ Real.sqrt (8 * B / T) := by
  have hT0 : 0 < T := by linarith
  obtain ⟨U, h1, h2, h3⟩ := compare_spectral hK
  set a := hK.eigenvalues with ha
  have ha0 : ∀ i, (a i : ℂ) ≠ 0 := by
    intro i hi
    rw [hK.det_eq_prod_eigenvalues, isUnit_iff_ne_zero] at hdet
    exact hdet (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hcount : ∀ t : ℝ, 0 ≤ t →
      ((Finset.univ.filter fun i => |a i| ≤ t).card : ℝ) ≤ B * (1 + t) := by
    intro t ht
    refine le_trans ?_ (h t ht)
    exact_mod_cast Finset.card_le_card fun i hi => Finset.mem_filter.2
      ⟨Finset.mem_univ i, (le_abs_self _).trans (Finset.mem_filter.1 hi).2⟩
  have hinv : K⁻¹ = U * Matrix.diagonal (fun i => (a i : ℂ)⁻¹) * U.conjTranspose := by
    refine Matrix.inv_eq_right_inv ?_
    conv_lhs => rw [h3]
    calc _ = U * (Matrix.diagonal (fun i => (a i : ℂ)) * ((U.conjTranspose * U) *
          Matrix.diagonal (fun i => (a i : ℂ)⁻¹))) * U.conjTranspose := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [h1, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          simp only [mul_inv_cancel₀ (ha0 _), Matrix.diagonal_one, Matrix.mul_one, h2]
  set I := J * U with hI
  have hI1 : I.conjTranspose * I = 1 := by
    rw [hI, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc J.conjTranspose, hJ,
      Matrix.one_mul, h1]
  set p : n → ℂ := fun i => if |a i| ≤ T then (a i : ℂ)⁻¹ else 0 with hp
  set q : n → ℂ := fun i => if |a i| ≤ T then 0 else (a i : ℂ)⁻¹ with hq
  have hpq : (fun i => (a i : ℂ)⁻¹) = fun i => p i + q i := by
    funext i
    simp only [hp, hq]
    split_ifs <;> simp
  refine ⟨I * Matrix.diagonal p * I.conjTranspose, I * Matrix.diagonal q * I.conjTranspose,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hinv, hpq, ← Matrix.diagonal_add, ← Matrix.add_mul, ← Matrix.mul_add, hI,
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  · refine Matrix.isHermitian_mul_mul_conjTranspose _ ?_
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    funext i
    simp only [hp, Pi.star_apply]
    split_ifs
    · rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    · exact star_zero _
  · have h4 : (I * Matrix.diagonal p * I.conjTranspose).rank ≤
        (Finset.univ.filter fun i => |a i| ≤ T).card := by
      refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
      rw [Matrix.rank_diagonal, Fintype.card_subtype]
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp] at hi ⊢
      by_contra h5
      exact hi (ite_eq_right h5)
    have h5 := hcount T hT0.le
    calc _ ≤ ((Finset.univ.filter fun i => |a i| ≤ T).card : ℝ) := by exact_mod_cast h4
      _ ≤ B * (1 + T) := h5
      _ ≤ 2 * B * T := by nlinarith
  · refine (compare_op_sandwich I hI1 _).trans ?_
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    simp only [hq]
    split_ifs with h4
    · rw [norm_zero]; positivity
    · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact inv_anti₀ hT0 (not_le.1 h4).le
  · rw [compare_hs_sandwich I hI1, compare_hs_diag]
    refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) (compare_tail hT hB hcount))
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hq]
    by_cases h4 : |a i| ≤ T
    · rw [ite_eq_left h4, ite_eq_right (not_lt.2 h4)]
      simp
    · rw [ite_eq_right h4, ite_eq_left (not_le.1 h4), norm_inv, Complex.norm_real,
        Real.norm_eq_abs, inv_pow]

end Norms

/-! ### Functions on the pieces and functions on one mesh -/

section Lift

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] {N N' : ℕ} [NeZero N] [NeZero N']

/-- For `f` on the pieces the function `F = N J_N* f` on the mesh, §8.6 [ss:proxy:6]: its mass, the
operator `J_N M J_N*` and the pairing with `f`. -/
private lemma compare_load {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} (hS : IsPieces S)
    (hc : IsRefined N S c) (f : ι → ℂ) : ∃ F : Site N → ℂ, gridMass F ≤ ∑ i, ‖f i‖ ^ 2 ∧
      (∀ (M : Matrix (Site N) (Site N) ℂ) (i : ι), (meshLift S c M).mulVec f i =
        (Real.sqrt (pieceArea S i) : ℂ) * M.mulVec F (c i)) ∧
      ∀ φ : Site N → ℂ, ∑ i, star (f i) * ((Real.sqrt (pieceArea S i) : ℂ) * φ (c i)) =
        ((N : ℂ) ^ 2)⁻¹ * ∑ x, star (F x) * φ x := by
  classical
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hJ := meshIso_isometry hS hc
  set J := meshIso S c with hJdef
  have hJv : ∀ (v : Site N → ℂ) (i : ι),
      J.mulVec v i = (N : ℂ) * (Real.sqrt (pieceArea S i) : ℂ) * v (c i) := by
    intro v i
    simp only [hJdef, Matrix.mulVec, dotProduct, meshIso, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    push_cast
    ring
  refine ⟨(N : ℂ) • J.conjTranspose.mulVec f, ?_, fun M i => ?_, fun φ => ?_⟩
  · have h1 : ‖J.conjTranspose‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact compare_iso_le J hJ
    have h2 := Matrix.l2_opNorm_mulVec J.conjTranspose (WithLp.toLp 2 f)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h2
    have h3 : Real.sqrt (∑ x, ‖J.conjTranspose.mulVec f x‖ ^ 2) ≤
        Real.sqrt (∑ i, ‖f i‖ ^ 2) :=
      h2.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) h1)
    rw [Real.sqrt_le_sqrt_iff (by positivity)] at h3
    refine le_trans (le_of_eq ?_) h3
    simp only [gridMass, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_natCast, mul_pow]
    rw [← Finset.mul_sum, inv_mul_cancel_left₀ (pow_ne_zero 2 hNr)]
  · rw [meshLift, ← hJdef, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJv, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul]
    ring
  · have h1 : ∑ x, star (((N : ℂ) • J.conjTranspose.mulVec f) x) * φ x =
        (N : ℂ) * ∑ i, star (f i) * J.mulVec φ i := by
      have h2 := Matrix.dotProduct_mulVec (star f) J φ
      have h3 := Matrix.star_mulVec J.conjTranspose f
      rw [Matrix.conjTranspose_conjTranspose] at h3
      rw [← h3] at h2
      simp only [dotProduct, Pi.star_apply] at h2
      rw [h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_natCast, mul_assoc]
    rw [h1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hJv]
    field_simp

/-- The mass of a function on the mesh as a weighted sum over the pieces, §8.1 [ss:proxy:1]. -/
private lemma compare_mass {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} (hS : IsPieces S)
    (hc : IsRefined N S c) (φ : Site N → ℂ) :
    ∑ i, pieceArea S i * ‖φ (c i)‖ ^ 2 = gridMass φ := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have harea : ∀ x, ∑ i with c i = x, pieceArea S i = ((N : ℝ) ^ 2)⁻¹ := by
    intro x
    have h := congrFun (congrFun (meshIso_isometry hS hc) x) x
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have hterm : ∀ i, (meshIso S c).conjTranspose x i * meshIso S c i x =
        ((if c i = x then (N : ℝ) ^ 2 * pieceArea S i else 0 : ℝ) : ℂ) := by
      intro i
      rw [Matrix.conjTranspose_apply]
      simp only [meshIso, Matrix.of_apply]
      split_ifs
      · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_mul_mul_comm,
          Real.mul_self_sqrt (show 0 ≤ pieceArea S i from ENNReal.toReal_nonneg), sq]
      · simp
    simp only [hterm] at h
    rw [← Complex.ofReal_sum, ← Finset.sum_filter, ← Finset.mul_sum] at h
    exact eq_inv_of_mul_eq_one_right (by exact_mod_cast h)
  rw [gridMass, ← Finset.sum_fiberwise Finset.univ c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← harea x, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

/-- Schwarz's inequality on the pieces, §8.6 [ss:proxy:6]. -/
private lemma compare_schwarz (S : ι → Set (ℝ × ℝ)) (f ψ : ι → ℂ) :
    ‖∑ i, star (f i) * ((Real.sqrt (pieceArea S i) : ℂ) * ψ i)‖ ≤
      Real.sqrt (∑ i, ‖f i‖ ^ 2) * Real.sqrt (∑ i, pieceArea S i * ‖ψ i‖ ^ 2) := by
  have h1 : ‖∑ i, star (f i) * ((Real.sqrt (pieceArea S i) : ℂ) * ψ i)‖ ≤
      ∑ i, ‖f i‖ * (Real.sqrt (pieceArea S i) * ‖ψ i‖) := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_)
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ pieceArea S i from ENNReal.toReal_nonneg)]

omit [Fintype ι] in
/-- The mass is at most the squared `H¹` norm, §3.1 [ext:2.1]. -/
private lemma compare_mass_le (φ : Site N → ℂ) : gridMass φ ≤ sobSq 1 φ := by
  rw [← gridHat_parseval, sobSq]
  refine Finset.sum_le_sum fun k _ => le_mul_of_one_le_left (sq_nonneg _) ?_
  rw [Real.rpow_one, freqSq]
  linarith [sq_nonneg (k.1.valMinAbs : ℝ), sq_nonneg (k.2.valMinAbs : ℝ)]

omit [NeZero N'] in
/-- The first line of the comparison in §8.6 [ss:proxy:6], for one of the two inverses: the solution
is replaced by its low part, and the low part is moved to the other mesh. -/
private lemma compare_half {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {c' : ι → Site N'}
    (hS : IsPieces S) (hc : IsRefined N S c) {h u : ℝ} {V : Site N → ℝ} {Y' : Site N' → ℝ}
    {f f' : ι → ℂ} {F v₀ : Site N → ℂ} {v₁ : Site N' → ℂ} {P τ G : ℝ}
    (hF : ∀ i : ι, (meshLift S c (meshK h u V)⁻¹).mulVec f i =
      (Real.sqrt (pieceArea S i) : ℂ) * (meshK h u V)⁻¹.mulVec F (c i))
    (hP0 : 0 ≤ P) (hP : ∀ x, Real.exp (massField (N * h) V x) ≤ P)
    (hτ : Real.sqrt (sobSq 1 fun x => meshSol h u V F x - v₀ x) ≤ τ)
    (hG : Real.sqrt (∑ i, pieceArea S i * ‖(Real.exp (massField (N * h) V (c i)) : ℂ) * v₀ (c i) -
      (Real.exp (Y' (c' i)) : ℂ) * v₁ (c' i)‖ ^ 2) ≤ G) :
    ‖(∑ i, star (f' i) * (meshLift S c (meshK h u V)⁻¹).mulVec f i) -
        ∑ i, star (f' i) * ((Real.sqrt (pieceArea S i) : ℂ) *
          ((Real.exp (Y' (c' i)) : ℂ) * v₁ (c' i)))‖ ≤
      Real.sqrt (∑ i, ‖f' i‖ ^ 2) * (P * τ + G) := by
  set Y := massField (N * h) V
  set v := meshSol h u V F with hv
  have hsol : ∀ x, (meshK h u V)⁻¹.mulVec F x = (Real.exp (Y x) : ℂ) * v x := by
    intro x
    rw [hv, meshSol, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  have hsplit : (∑ i, star (f' i) * (meshLift S c (meshK h u V)⁻¹).mulVec f i) -
        ∑ i, star (f' i) * ((Real.sqrt (pieceArea S i) : ℂ) *
          ((Real.exp (Y' (c' i)) : ℂ) * v₁ (c' i))) =
      (∑ i, star (f' i) * ((Real.sqrt (pieceArea S i) : ℂ) *
          ((Real.exp (Y (c i)) : ℂ) * (v (c i) - v₀ (c i))))) +
        ∑ i, star (f' i) * ((Real.sqrt (pieceArea S i) : ℂ) *
          ((Real.exp (Y (c i)) : ℂ) * v₀ (c i) - (Real.exp (Y' (c' i)) : ℂ) * v₁ (c' i))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hF, hsol]
    ring
  have h1 : Real.sqrt (∑ i, pieceArea S i *
      ‖(Real.exp (Y (c i)) : ℂ) * (v (c i) - v₀ (c i))‖ ^ 2) ≤ P * τ := by
    rw [compare_mass hS hc fun x => (Real.exp (Y x) : ℂ) * (v x - v₀ x)]
    have h2 : gridMass (fun x => (Real.exp (Y x) : ℂ) * (v x - v₀ x)) ≤
        P ^ 2 * sobSq 1 (fun x => v x - v₀ x) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (compare_mass_le _) (sq_nonneg P))
      rw [gridMass, gridMass, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le (hP x) 2)
        (sq_nonneg _)
    refine (Real.sqrt_le_sqrt h2).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hP0]
    exact mul_le_mul_of_nonneg_left hτ hP0
  rw [hsplit, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ((compare_schwarz _ _ _).trans ?_)
    ((compare_schwarz _ _ _).trans ?_))
  · exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_left hG (Real.sqrt_nonneg _)

/-- The form is additive in both arguments, (8.3) [disp:proxy:3]. -/
private lemma compare_form_sub (h u : ℝ) (V : Site N → ℝ) (v v' w w' : Site N → ℂ) :
    meshForm h u V (fun x => v x - v' x) w = meshForm h u V v w - meshForm h u V v' w ∧
      meshForm h u V v (fun x => w x - w' x) = meshForm h u V v w - meshForm h u V v w' := by
  constructor
  · unfold meshForm
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_sub, star_sub, sub_mul]
  · have h1 : (fun y => (Real.exp (massField (N * h) V y) : ℂ) * (w y - w' y)) =
        (fun y => (Real.exp (massField (N * h) V y) : ℂ) * w y) -
          fun y => (Real.exp (massField (N * h) V y) : ℂ) * w' y := by
      funext y
      rw [Pi.sub_apply, mul_sub]
    unfold meshForm
    rw [h1, Matrix.mulVec_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.sub_apply, mul_sub]

end Lift

/-! ### The bounds `B` -/

/-- The bounds `B` of §8.6 [ss:proxy:6] increase with the constant and with the base. -/
private lemma compare_bd {C C₀ R u P q : ℝ} (hC : 0 < C) (hC₀ : C ≤ C₀) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (hq : 1 ≤ q) (h : R * (1 + |u|) * P ≤ q) : meshBd C R u P ≤ C₀ * q ^ C₀ := by
  have h0 : 0 ≤ R * (1 + |u|) * P := by positivity
  unfold meshBd
  exact mul_le_mul hC₀ ((Real.rpow_le_rpow h0 h hC.le).trans
    (Real.rpow_le_rpow_of_exponent_le hq hC₀)) (by positivity) (by linarith)

/-- `m^{-1/8}` with `m = ⌊n^{1/16}⌋` in terms of `n`, §8.4 [ss:proxy:4]. -/
private lemma compare_cut_rate {n : ℕ} (hn : 5 ≤ n) :
    (meshCut n : ℝ) ^ (-(1 / 8) : ℝ) ≤ 8 / 7 * (n : ℝ) ^ (-(1 / 128) : ℝ) := by
  obtain ⟨h1, -, -, h2⟩ := meshCut_spec hn
  have hm : (1 : ℝ) ≤ meshCut n := by exact_mod_cast h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 : (n : ℝ) ≤ (2 * meshCut n) ^ 16 := by
    have h4 : (n : ℝ) ≤ ((meshCut n : ℝ) + 1) ^ 16 := by exact_mod_cast h2.le
    exact h4.trans (pow_le_pow_left₀ (by positivity) (by linarith) 16)
  have h4 : (n : ℝ) ^ (1 / 128 : ℝ) ≤ (2 * meshCut n : ℝ) ^ (1 / 8 : ℝ) := by
    refine (Real.rpow_le_rpow hn0.le h3 (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have h5 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 8 / 7 := by
    have h6 := Real.rpow_le_rpow (by norm_num) (show (2 : ℝ) ≤ (8 / 7) ^ 8 by norm_num)
      (show (0 : ℝ) ≤ 1 / 8 by norm_num)
    rwa [← Real.rpow_natCast_mul (by norm_num), show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num,
      Real.rpow_one] at h6
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h4
  rw [Real.rpow_neg (by positivity), Real.rpow_neg hn0.le, ← div_eq_mul_inv,
    inv_le_comm₀ (by positivity) (by positivity), inv_div,
    div_le_iff₀ (by norm_num)]
  have h6 : 0 < (meshCut n : ℝ) ^ (1 / 8 : ℝ) := by positivity
  nlinarith

/-! ### The operator norm -/

/-- The operator bound of (8.2) [disp:proxy:2] for every sample at which both inverses exist,
§8.6 [ss:proxy:6]. -/
theorem meshDiff_op_le {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h h' : ℝ) (N N' : ℕ) [NeZero N] [NeZero N'], IsMeshPair A R h h' N N' → 5 ≤ min N N' →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N)
      (c' : ι → Site N'), IsPieces S → IsRefined N S c → IsRefined N' S c' →
    ∀ (u : ℝ) (g : ι → ℝ), IsUnit (meshK h u (meshField S c g)).det →
      IsUnit (meshK h' u (meshField S c' g)).det →
        opOn (meshDiff S c c' h h' u g) Finset.univ Finset.univ ≤
          meshBd C R u (meshPairP S c c' h h' g * meshInvP h u (meshField S c g) *
            meshInvP h' u (meshField S c' g)) * ((min N N' : ℕ) : ℝ) ^ (-(1 / 128) : ℝ) := by
  obtain ⟨C₁, hC₁, hone⟩ := meshSol_one_le hA
  obtain ⟨C₂, hC₂, hhigh⟩ := meshSol_high_le hA
  obtain ⟨C₃, hC₃, habs⟩ := meshForm_abs_le hA
  obtain ⟨C₄, hC₄, hform⟩ := meshForm_gap_le hA
  obtain ⟨C₅, hC₅, hgauge⟩ := gaugeTest_gap_le hA
  set C₀ := 1 + C₁ + C₂ + C₃ + C₄ + C₅ with hC₀
  have hC₀1 : 1 ≤ C₀ := by rw [hC₀]; linarith
  refine ⟨8 * C₀ ^ 2 + (2 * C₀ + 1), by positivity, ?_⟩
  intro R h h' N N' _ _ hM hn ι _ _ S c c' hS hc hc' u g hK hK'
  have hR : 1 ≤ R := by linarith [hM.fst.two_le]
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨m1, m2, -, -⟩ := meshCut_spec hn
  have mN : 2 * meshCut (min N N') < N := m2.trans_le (min_le_left _ _)
  have mN' : 2 * meshCut (min N N') < N' := m2.trans_le (min_le_right _ _)
  have hrate := compare_cut_rate hn
  obtain ⟨p1, p2, p3, -, -⟩ := meshPairP_spec S c c' h h' g
  set V := meshField S c g
  set V' := meshField S c' g
  set m := meshCut (min N N')
  set P₂ := meshPairP S c c' h h' g
  set I := meshInvP h u V with hI
  set I' := meshInvP h' u V' with hI'
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have hm0 : (0 : ℝ) < m := by linarith
  -- the random constants
  have hinv : ∀ {L : ℕ} [NeZero L] (t : ℝ) (W : Site L → ℝ), 1 ≤ meshP (L * t) W →
      meshP (L * t) W ≤ meshInvP t u W := by
    intro L _ t W hW
    unfold meshInvP
    exact le_mul_of_one_le_right (by linarith) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hI1 : 1 ≤ I := p1.trans (hinv h V p1)
  have hI1' : 1 ≤ I' := p2.trans (hinv h' V' p2)
  have hP1 : 1 ≤ P₂ := by linarith
  have hexp : ∀ {L : ℕ} [NeZero L] (t : ℝ) (W : Site L → ℝ) (x : Site L),
      Real.exp (massField (L * t) W x) ≤ meshP (L * t) W := by
    intro L _ t W x
    have h1 : massField (L * t) W x ≤ gridSup (massField (L * t) W) :=
      (le_abs_self _).trans (le_ciSup (f := fun x => |massField (L * t) W x|)
        (Set.finite_range _).bddAbove x)
    have h2 : 0 ≤ holderSemi (3 / 4) (massField (L * t) W) :=
      (holderNorm_bounds (α := 3 / 4) (by norm_num) (massField (L * t) W) 0 0).2.2.1
    have h3 := Real.sqrt_nonneg (sobSq (-(1 / 8)) fun x => ((meshZ (L * t) W x : ℝ) : ℂ))
    unfold meshP
    linarith [Real.exp_le_exp.2 h1]
  -- the common base `q` and the common bound `β`
  set q := R * (1 + |u|) * (P₂ * I * I') with hq
  have hU : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  have hRU : 1 ≤ R * (1 + |u|) := one_le_mul_of_one_le_of_one_le hR hU
  have hPI : 1 ≤ P₂ * I := one_le_mul_of_one_le_of_one_le hP1 hI1
  have hII : 1 ≤ I * I' := one_le_mul_of_one_le_of_one_le hI1 hI1'
  have hP2q : P₂ ≤ P₂ * I * I' := by rw [mul_assoc]; exact le_mul_of_one_le_right (by linarith) hII
  have hIq : I ≤ P₂ * I * I' :=
    (le_mul_of_one_le_left (by linarith) hP1).trans (le_mul_of_one_le_right (by linarith) hI1')
  have hIq' : I' ≤ P₂ * I * I' := le_mul_of_one_le_left (by linarith) hPI
  have hprod : 1 ≤ P₂ * I * I' := one_le_mul_of_one_le_of_one_le hPI hI1'
  have hq1 : 1 ≤ q := one_le_mul_of_one_le_of_one_le hRU hprod
  have hbase : ∀ {X : ℝ}, X ≤ P₂ * I * I' → R * (1 + |u|) * X ≤ q := fun hX =>
    mul_le_mul_of_nonneg_left hX (by linarith)
  have hbase0 : R * (1 + |(0 : ℝ)|) * P₂ ≤ q := by
    rw [abs_zero, add_zero, mul_one]
    exact mul_le_mul (le_mul_of_one_le_right hR0 hU) hP2q (by linarith) (by linarith)
  have hP2le : P₂ ≤ q := hP2q.trans (le_mul_of_one_le_left (by linarith) hRU)
  set β := C₀ * q ^ C₀ with hβ
  have hqC : 1 ≤ q ^ C₀ := Real.one_le_rpow hq1 (by linarith)
  have hβ1 : 1 ≤ β := one_le_mul_of_one_le_of_one_le hC₀1 hqC
  have hβ0 : 0 ≤ β := by linarith
  set s := Real.sqrt β with hs
  have hs1 : 1 ≤ s := by rw [hs, Real.one_le_sqrt]; exact hβ1
  have hss : s * s = β := Real.mul_self_sqrt hβ0
  have hsβ : s ≤ β := by nlinarith
  set μ := (m : ℝ) ^ (-(1 / 8) : ℝ) with hμ
  have hμ0 : 0 < μ := Real.rpow_pos_of_pos hm0 _
  have hμ3 : (m : ℝ) ^ (-(3 / 4) : ℝ) ≤ μ :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  have hμ2 : (m : ℝ) ^ (-(1 / 4) : ℝ) = μ ^ 2 := by
    rw [hμ, ← Real.rpow_mul_natCast hm0.le]
    norm_num
  have hbound : opOn (meshDiff S c c' h h' u g) Finset.univ Finset.univ ≤ 7 * q * β ^ 2 * μ := by
    refine compare_op_le _ (by positivity) fun f f' => ?_
    obtain ⟨F, hF, hFl, hFp⟩ := compare_load hS hc f
    obtain ⟨F', hF', hFl', hFp'⟩ := compare_load hS hc' f'
    set a := Real.sqrt (∑ i, ‖f i‖ ^ 2)
    set a' := Real.sqrt (∑ i, ‖f' i‖ ^ 2)
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have ha0' : 0 ≤ a' := Real.sqrt_nonneg _
    have ha : gridMass F ≤ a ^ 2 := by rwa [Real.sq_sqrt (by positivity)]
    have ha' : gridMass F' ≤ a' ^ 2 := by rwa [Real.sq_sqrt (by positivity)]
    -- the bounds for one solution
    have hsol : ∀ {L : ℕ} [NeZero L] (t : ℝ), IsMesh A R t L → ∀ (W : Site L → ℝ) (E : Site L → ℂ)
        (r : ℝ), IsUnit (meshK t u W).det → 1 ≤ meshP (L * t) W →
        meshInvP t u W ≤ P₂ * I * I' → 0 ≤ r → gridMass E ≤ r ^ 2 →
        Real.sqrt (sobSq 1 (meshSol t u W E)) ≤ s * r ∧
          Real.sqrt (sobSq 1 (lowPass m (meshSol t u W E))) ≤ s * r ∧
          Real.sqrt (sobSq 1 fun x => meshSol t u W E x - lowPass m (meshSol t u W E) x) ≤
            s * μ * r := by
      intro L _ t hL W E r hW hW1 hWq hr hE
      have hI0 : 0 ≤ meshInvP t u W := by linarith [hinv t W hW1]
      have hmass0 : 0 ≤ gridMass E := by unfold gridMass; positivity
      have h1 : sobSq 1 (meshSol t u W E) ≤ β * r ^ 2 :=
        (hone R t L hL u W hW E).trans (mul_le_mul (compare_bd hC₁ (by rw [hC₀]; linarith) hR0 hI0
          hq1 (hbase hWq)) hE hmass0 hβ0)
      have h2 := ((sobSq_lowPass m1 (meshSol t u W E)).1 1).trans h1
      have h3 := (hhigh R t L hL u W hW E).2 m m1
      have h4 : meshBd C₂ R u (meshInvP t u W) * (m : ℝ) ^ (-(1 / 4) : ℝ) * gridMass E ≤
          β * μ ^ 2 * r ^ 2 := by
        rw [hμ2]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (compare_bd hC₂ (by rw [hC₀]; linarith) hR0 hI0
          hq1 (hbase hWq)) (sq_nonneg _)) hE hmass0 (by positivity)
      have e1 : Real.sqrt (β * r ^ 2) = s * r := by
        rw [Real.sqrt_mul hβ0, Real.sqrt_sq hr]
      have e2 : Real.sqrt (β * μ ^ 2 * r ^ 2) = s * μ * r := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hβ0, Real.sqrt_sq hr,
          Real.sqrt_sq hμ0.le]
      exact ⟨(Real.sqrt_le_sqrt h1).trans_eq e1, (Real.sqrt_le_sqrt h2).trans_eq e1,
        (Real.sqrt_le_sqrt (h3.trans h4)).trans_eq e2⟩
    obtain ⟨v1, v2, v3⟩ := hsol h hM.fst V F a hK p1 hIq ha0 ha
    obtain ⟨w1, w2, w3⟩ := hsol h' hM.snd V' F' a' hK' p2 hIq' ha0' ha'
    have hvl := lowPass_eq_lowTest mN (meshSol h u V F)
    have hwl := lowPass_eq_lowTest mN' (meshSol h' u V' F')
    have hweak := (meshSol_weak hK F (lowTest N m fun k =>
      gridHat (meshSol h' u V' F') (lowSite N' k))).1
    have hweak' := (meshSol_weak hK' F' (lowTest N' m fun k =>
      gridHat (meshSol h u V F) (lowSite N k))).2
    set v := meshSol h u V F
    set w := meshSol h' u V' F'
    set b : ℤ × ℤ → ℂ := fun k => gridHat v (lowSite N k)
    set b' : ℤ × ℤ → ℂ := fun k => gridHat w (lowSite N' k)
    -- the low tests have the same norm on both meshes
    have hnorm : ∀ {L : ℕ} [NeZero L], 2 * m < L → ∀ d : ℤ × ℤ → ℂ,
        Real.sqrt (sobSq 1 (lowTest L m d)) = lowNorm m d := by
      intro L _ hL d
      rw [(lowTest_spec hL d).2.2]
      exact Real.sqrt_sq (Real.sqrt_nonneg _)
    have hb : lowNorm m b ≤ s * a := by rw [← hnorm mN, ← hvl]; exact v2
    have hb' : lowNorm m b' ≤ s * a' := by rw [← hnorm mN', ← hwl]; exact w2
    have hb0 : 0 ≤ lowNorm m b := Real.sqrt_nonneg _
    have hb0' : 0 ≤ lowNorm m b' := Real.sqrt_nonneg _
    rw [hvl] at v3
    rw [hwl] at w3
    -- the second bound of (8.9)
    have hgap : ∀ d : ℤ × ℤ → ℂ, ∀ r : ℝ, lowNorm m d ≤ s * r →
        meshBd C₅ R 0 P₂ * (m : ℝ) ^ (-(3 / 4) : ℝ) * lowNorm m d ≤ β * μ * (s * r) := by
      intro d r hr
      have h1 : meshBd C₅ R 0 P₂ ≤ β :=
        compare_bd hC₅ (by rw [hC₀]; linarith) hR0 (by linarith) hq1 hbase0
      exact mul_le_mul (mul_le_mul h1 hμ3 (by positivity) hβ0) hr (Real.sqrt_nonneg _)
        (by positivity)
    have g1 := (hgauge R h h' N N' hM hn S c c' hS hc hc' g b).trans (hgap b a hb)
    have g2 := (hgauge R h h' N N' hM hn S c c' hS hc hc' g b').trans (hgap b' a' hb')
    -- the first line for both inverses
    have l1 := compare_half (f' := f') hS hc (hFl _) (by linarith : 0 ≤ P₂)
      (fun x => (hexp h V x).trans (by linarith)) v3 g1
    have l2 := compare_half (c' := c) (Y' := massField (N * h) V) (v₁ := lowTest N m b')
      (f' := f) hS hc' (hFl' _) (by linarith : 0 ≤ P₂)
      (fun x => (hexp h' V' x).trans (by linarith)) w3
      (by simp only [fun i : ι => norm_sub_rev ((Real.exp (massField (N' * h') V' (c' i)) : ℂ) *
            lowTest N' m b' (c' i)) ((Real.exp (massField (N * h) V (c i)) : ℂ) *
              lowTest N m b' (c i))]
          exact g2)
    -- the second line: the weak equations
    have t1 := hFp' fun x => (Real.exp (massField (N' * h') V' x) : ℂ) * lowTest N' m b x
    rw [← hweak'] at t1
    have t2 := hFp fun x => (Real.exp (massField (N * h) V x) : ℂ) * lowTest N m b' x
    have t2' : star (∑ i, star (f i) * ((Real.sqrt (pieceArea S i) : ℂ) *
        ((Real.exp (massField (N * h) V (c i)) : ℂ) * lowTest N m b' (c i)))) =
          meshForm h u V (lowTest N m b') v := by
      rw [t2, hweak, star_mul', star_inv₀, star_pow, Complex.star_def, Complex.conj_natCast,
        ← Complex.star_def, star_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [star_mul', star_star, mul_comm]
    rw [t1] at l1
    -- the second inverse is self-adjoint
    have hsa : (meshLift S c' (meshK h' u V')⁻¹).IsHermitian :=
      Matrix.isHermitian_mul_mul_conjTranspose _ (meshK_isHermitian h' u V').inv
    have t3 : ∑ i, star (f' i) * (meshLift S c' (meshK h' u V')⁻¹).mulVec f i =
        star (∑ i, star (f i) * (meshLift S c' (meshK h' u V')⁻¹).mulVec f' i) := by
      have h1 := Matrix.dotProduct_mulVec (star f') (meshLift S c' (meshK h' u V')⁻¹) f
      have h2 := Matrix.star_mulVec (meshLift S c' (meshK h' u V')⁻¹) f'
      rw [hsa.eq] at h2
      rw [← h2] at h1
      rw [star_sum]
      refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [star_mul', star_star, mul_comm, Pi.star_apply]
    rw [← norm_star, star_sub, t2', ← t3] at l2
    -- the third line: the forms at the low tests
    have f0 : ∀ {L : ℕ} [NeZero L] (t : ℝ), IsMesh A R t L → ∀ (W : Site L → ℝ)
        (x y : Site L → ℂ) (X Z : ℝ), 1 ≤ meshP (L * t) W → meshP (L * t) W ≤ P₂ →
        Real.sqrt (sobSq 1 x) ≤ X → Real.sqrt (sobSq 1 y) ≤ Z →
          ‖meshForm t u W x y‖ ≤ β * X * Z := by
      intro L _ t hL W x y X Z hW hWP hX hZ
      have h1 : meshBd C₃ R u (meshP (L * t) W) ≤ β :=
        compare_bd hC₃ (by rw [hC₀]; linarith) hR0 (by linarith) hq1 (hbase (hWP.trans hP2q))
      have hX0 := (Real.sqrt_nonneg _).trans hX
      exact (habs R t L hL u W x y).trans (mul_le_mul (mul_le_mul h1 hX (Real.sqrt_nonneg _) hβ0)
        hZ (Real.sqrt_nonneg _) (by positivity))
    have f1 := f0 h' hM.snd V' _ (lowTest N' m b) _ (s * a) p2 (by linarith) w3
      (by rw [hnorm mN']; exact hb)
    have f2 := f0 h hM.fst V (lowTest N m b') _ (s * a') _ p1 (by linarith)
      (by rw [hnorm mN]; exact hb') v3
    rw [(compare_form_sub h' u V' w (lowTest N' m b') (lowTest N' m b) 0).1] at f1
    rw [(compare_form_sub h u V (lowTest N m b') 0 v (lowTest N m b)).2] at f2
    have f3 : ‖meshForm h u V (lowTest N m b') (lowTest N m b) -
        meshForm h' u V' (lowTest N' m b') (lowTest N' m b)‖ ≤ β * μ * (s * a') * (s * a) := by
      have h1 : meshBd C₄ R u P₂ ≤ β :=
        compare_bd hC₄ (by rw [hC₀]; linarith) hR0 (by linarith) hq1 (hbase hP2q)
      refine (hform R h h' N N' hM hn S c c' hS hc hc' u g b' b).trans ?_
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h1 hμ0.le) hb' hb0' (by positivity))
        hb hb0 (by positivity)
    -- the sum of the three lines
    have hD : ∑ i, star (f' i) * (meshDiff S c c' h h' u g).mulVec f i =
        (∑ i, star (f' i) * (meshLift S c (meshK h u V)⁻¹).mulVec f i) -
          ∑ i, star (f' i) * (meshLift S c' (meshK h' u V')⁻¹).mulVec f i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [meshDiff, Matrix.sub_mulVec, Pi.sub_apply, mul_sub]
    rw [hD]
    set z := ∑ i, star (f' i) * (meshLift S c (meshK h u V)⁻¹).mulVec f i
    set z' := ∑ i, star (f' i) * (meshLift S c' (meshK h' u V')⁻¹).mulVec f i
    set y₁ := meshForm h' u V' w (lowTest N' m b)
    set y₂ := meshForm h u V (lowTest N m b') v
    set y₃ := meshForm h' u V' (lowTest N' m b') (lowTest N' m b)
    set y₄ := meshForm h u V (lowTest N m b') (lowTest N m b)
    have htri : ‖z - z'‖ ≤ ‖z - y₁‖ + ‖z' - y₂‖ + ‖y₁ - y₃‖ + ‖y₂ - y₄‖ + ‖y₄ - y₃‖ := by
      have e : z - z' = (z - y₁) - (z' - y₂) + (y₁ - y₃) - (y₂ - y₄) - (y₄ - y₃) := by ring
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)) le_rfl)
    have haa : 0 ≤ μ * (a * a') := by positivity
    have k1 : a' * (P₂ * (s * μ * a) + β * μ * (s * a)) ≤ (q * β + β * β) * (μ * (a * a')) := by
      have h1 : P₂ * s ≤ q * β := mul_le_mul hP2le hsβ (by linarith) (by linarith)
      have h2 : β * s ≤ β * β := mul_le_mul_of_nonneg_left hsβ hβ0
      calc _ = (P₂ * s + β * s) * (μ * (a * a')) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add h1 h2) haa
    have k2 : a * (P₂ * (s * μ * a') + β * μ * (s * a')) ≤ (q * β + β * β) * (μ * (a * a')) := by
      have h1 : P₂ * s ≤ q * β := mul_le_mul hP2le hsβ (by linarith) (by linarith)
      have h2 : β * s ≤ β * β := mul_le_mul_of_nonneg_left hsβ hβ0
      calc _ = (P₂ * s + β * s) * (μ * (a * a')) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add h1 h2) haa
    have k3 : β * (s * μ * a') * (s * a) = β * β * (μ * (a * a')) := by
      nth_rewrite 3 [← hss]
      ring
    have k4 : β * (s * a') * (s * μ * a) = β * β * (μ * (a * a')) := by
      nth_rewrite 3 [← hss]
      ring
    have k5 : β * μ * (s * a') * (s * a) = β * β * (μ * (a * a')) := by
      nth_rewrite 3 [← hss]
      ring
    rw [k3] at f1
    rw [k4] at f2
    rw [k5] at f3
    have k6 : (2 * (q * β + β * β) + 3 * (β * β)) * (μ * (a * a')) ≤
        7 * q * β ^ 2 * (μ * (a * a')) := by
      refine mul_le_mul_of_nonneg_right ?_ haa
      have h1 : q * β ≤ q * β ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hβ0 hβ1) (by linarith)
      have h2 : β * β ≤ q * β ^ 2 := by
        rw [sq]
        exact le_mul_of_one_le_left (by positivity) hq1
      linarith
    calc _ ≤ _ := htri
      _ ≤ (2 * (q * β + β * β) + 3 * (β * β)) * (μ * (a * a')) := by linarith
      _ ≤ _ := k6
      _ = _ := by ring
  -- the normal form of the constant
  refine hbound.trans ?_
  have hn0 : 0 ≤ ((min N N' : ℕ) : ℝ) ^ (-(1 / 128) : ℝ) := by positivity
  have hpow : q * (q ^ C₀) ^ 2 = q ^ (2 * C₀ + 1) := by
    rw [Real.rpow_add (by linarith) (2 * C₀) 1, Real.rpow_one, mul_comm 2 C₀,
      Real.rpow_mul (by linarith), Real.rpow_two, mul_comm]
  have hle : 8 * q * β ^ 2 ≤ meshBd (8 * C₀ ^ 2 + (2 * C₀ + 1)) R u (P₂ * I * I') := by
    have h1 : 8 * q * β ^ 2 = 8 * C₀ ^ 2 * q ^ (2 * C₀ + 1) := by
      rw [← hpow, hβ]
      ring
    rw [h1]
    unfold meshBd
    rw [← hq]
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hq1
      (by linarith [sq_nonneg C₀])) (by positivity) (by positivity)
  calc _ ≤ 7 * q * β ^ 2 * (8 / 7 * ((min N N' : ℕ) : ℝ) ^ (-(1 / 128) : ℝ)) :=
        mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = 8 * q * β ^ 2 * ((min N N' : ℕ) : ℝ) ^ (-(1 / 128) : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hle hn0

open scoped Matrix.Norms.L2Operator in
/-- The passage from the operator norm to the Hilbert–Schmidt norm at the end of
§8.6 [ss:proxy:6]: `B` bounds the count and the norm of both inverses. -/
theorem inv_sub_hs_le : ∃ C : ℝ, 0 < C ∧ ∀ {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] [Fintype ι] [DecidableEq ι] {K : Matrix n n ℂ} {K' : Matrix n' n' ℂ}
    (hK : K.IsHermitian) (hK' : K'.IsHermitian) (J : Matrix ι n ℂ) (J' : Matrix ι n' ℂ) (B : ℝ),
    J.conjTranspose * J = 1 → J'.conjTranspose * J' = 1 → IsUnit K.det → IsUnit K'.det → 1 ≤ B →
    (∀ T : ℝ, 0 ≤ T → (specCount hK T : ℝ) ≤ B * (1 + T)) →
    (∀ T : ℝ, 0 ≤ T → (specCount hK' T : ℝ) ≤ B * (1 + T)) →
    opOn K⁻¹ Finset.univ Finset.univ ≤ B → opOn K'⁻¹ Finset.univ Finset.univ ≤ B →
      hsOn (J * K⁻¹ * J.conjTranspose - J' * K'⁻¹ * J'.conjTranspose) Finset.univ Finset.univ ≤
        C * B * Real.sqrt (opOn (J * K⁻¹ * J.conjTranspose - J' * K'⁻¹ * J'.conjTranspose)
          Finset.univ Finset.univ) := by
  refine ⟨16, by norm_num, ?_⟩
  intro n n' ι _ _ _ _ _ _ K K' hK hK' J J' B hJ hJ' hd hd' hB hc hc' ho ho'
  have hB0 : 0 ≤ B := by linarith
  rw [compare_opOn_univ] at ho ho' ⊢
  set X := J * K⁻¹ * J.conjTranspose with hX
  set X' := J' * K'⁻¹ * J'.conjTranspose with hX'
  set e := ‖X - X'‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  have he2 : e ≤ 2 * B := by
    have h1 := (compare_op_sandwich J hJ K⁻¹).trans ho
    have h2 := (compare_op_sandwich J' hJ' K'⁻¹).trans ho'
    linarith [norm_sub_le X X']
  -- the bound at a level `T`
  have key : ∀ T : ℝ, 1 ≤ T → hsOn (X - X') Finset.univ Finset.univ ≤
      Real.sqrt (4 * B * T) * (e + 2 * T⁻¹) + 2 * Real.sqrt (8 * B / T) := by
    intro T hT
    obtain ⟨P, Q, h1, h2, h3, h4, h5⟩ := compare_cut hK J hJ hd hB0 hT hc
    obtain ⟨P', Q', h1', h2', h3', h4', h5'⟩ := compare_cut hK' J' hJ' hd' hB0 hT hc'
    have h6 : X - X' = (P - P') + (Q - Q') := by rw [hX, hX', h1, h1']; abel
    have h7 : P - P' = (X - X') - (Q - Q') := by rw [h6]; abel
    have h8 : ‖P - P'‖ ≤ e + 2 * T⁻¹ := by
      rw [h7]
      linarith [norm_sub_le (X - X') (Q - Q'), norm_sub_le Q Q']
    have h9 : ((P - P').rank : ℝ) ≤ 4 * B * T := by
      have : ((P - P').rank : ℝ) ≤ P.rank + P'.rank := by exact_mod_cast compare_rank_sub P P'
      linarith
    have h10 := compare_rank_hs (h2.sub h2') h9
    have h11 := mul_le_mul_of_nonneg_left h8 (Real.sqrt_nonneg (4 * B * T))
    rw [h6]
    linarith [compare_hs_add (P - P') (Q - Q'), compare_hs_sub Q Q']
  have hsB : Real.sqrt B ≤ B := by
    rw [Real.sqrt_le_left hB0]
    nlinarith
  have hsB0 := Real.sqrt_nonneg B
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h8 : Real.sqrt 8 ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  set s := Real.sqrt e with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg e
  have hss : s * s = e := Real.mul_self_sqrt he0
  rcases he0.eq_or_lt with h0 | h0
  · have h1 : X - X' = 0 := norm_eq_zero.1 h0.symm
    have h2 : hsOn (X - X') Finset.univ Finset.univ = 0 := by
      rw [h1]
      simp [hsOn]
    rw [h2]
    positivity
  have hsp : 0 < s := Real.sqrt_pos.2 h0
  rcases le_total e 1 with h1 | h1
  · have h2 := key e⁻¹ ((one_le_inv₀ h0).2 h1)
    have h3 : Real.sqrt (4 * B * e⁻¹) = 2 * Real.sqrt B * s⁻¹ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), h4, Real.sqrt_inv]
    have h5 : Real.sqrt (8 * B / e⁻¹) = Real.sqrt 8 * Real.sqrt B * s := by
      rw [div_inv_eq_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    rw [h3, h5, inv_inv, ← hss] at h2
    have h6 : 2 * Real.sqrt B * s⁻¹ * (s * s + 2 * (s * s)) = 6 * Real.sqrt B * s := by
      field_simp
      ring
    rw [h6] at h2
    have h7 : Real.sqrt 8 * Real.sqrt B * s ≤ 3 * Real.sqrt B * s := by gcongr
    have h9 : Real.sqrt B * s ≤ B * s := by gcongr
    nlinarith
  · have h2 := key 1 le_rfl
    have h3 : Real.sqrt (4 * B * 1) = 2 * Real.sqrt B := by
      rw [mul_one, Real.sqrt_mul (by norm_num), h4]
    have h5 : Real.sqrt (8 * B / 1) = Real.sqrt 8 * Real.sqrt B := by
      rw [div_one, Real.sqrt_mul (by norm_num)]
    rw [h3, h5, inv_one, mul_one] at h2
    have h6 : s ≤ 3 / 2 * Real.sqrt B := by
      rw [hs, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hB0]
      linarith
    have h7 : 1 ≤ s := by rw [hs, Real.one_le_sqrt]; exact h1
    have h9 : Real.sqrt B * s ≤ 3 / 2 * B := by
      have := mul_le_mul_of_nonneg_left h6 hsB0
      nlinarith [Real.mul_self_sqrt hB0]
    have h10 : 2 * Real.sqrt B * (e + 2) ≤ 9 * B * s := by
      have h11 : Real.sqrt B * e ≤ 3 / 2 * B * s := by
        rw [← hss, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h9 hs0
      have h12 : Real.sqrt B * 2 ≤ 3 * B * s := by nlinarith
      nlinarith
    have h11 : 2 * (Real.sqrt 8 * Real.sqrt B) ≤ 6 * B * s := by
      have h12 : Real.sqrt 8 * Real.sqrt B ≤ 3 * B := by gcongr
      nlinarith
    nlinarith

/-! ### The exceptional set -/

/-- The Hilbert–Schmidt norm of the inverse is measurable in the sample, (8.11) [disp:proxy:11]. -/
private lemma compare_measurable {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N] (S : ι → Set (ℝ × ℝ))
    (c : ι → Site N) (h u : ℝ) : Measurable fun g : ι → ℝ =>
      hsOn (meshK h u (meshField S c g))⁻¹ Finset.univ Finset.univ := by
  have hV : ∀ x, Measurable fun g : ι → ℝ => meshField S c g x := by
    intro x
    unfold meshField
    fun_prop
  have hK : ∀ x y : Site N, Measurable fun g : ι → ℝ => meshK h u (meshField S c g) x y := by
    intro x y
    simp only [meshK, torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.diagonal_apply_eq]
      fun_prop
    · simp only [Matrix.diagonal_apply_ne _ hxy]
      fun_prop
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun a _ =>
    Finset.measurable_sum _ fun b _ => (matrix_inv_measurable hK a b).norm.pow_const 2)

/-- Markov's inequality for a power, in terms of real exponents of `R`, §8.6 [ss:proxy:6]. -/
private lemma compare_markov {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {X : Ω → ℝ}
    {R K a b : ℝ} (hR : 2 ≤ R) (hX : Measurable X)
    (h : ∫⁻ ω, ENNReal.ofReal (X ω ^ (1 / 2 : ℝ)) ∂ν ≤ ENNReal.ofReal (R ^ a))
    (hK : 2 * (a + b + 2) ≤ K) :
    ν {ω | R ^ K ≤ X ω} ≤ ENNReal.ofReal (R ^ (-b - 2)) := by
  have hR0 : 0 < R := by linarith
  have hm : Measurable fun ω => ENNReal.ofReal (X ω ^ (1 / 2 : ℝ)) :=
    ENNReal.measurable_ofReal.comp (hX.pow_const _)
  have h1 := mul_meas_ge_le_lintegral₀ (μ := ν) hm.aemeasurable (ENNReal.ofReal (R ^ (K / 2)))
  have hsub : {ω | R ^ K ≤ X ω} ⊆
      {ω | ENNReal.ofReal (R ^ (K / 2)) ≤ ENNReal.ofReal (X ω ^ (1 / 2 : ℝ))} := by
    intro ω hω
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) hω (by norm_num))
    rw [← Real.rpow_mul hR0.le]
    congr 1
    ring
  have hpos : 0 < R ^ (K / 2) := by positivity
  have h2 : ENNReal.ofReal (R ^ (K / 2)) * ν {ω | R ^ K ≤ X ω} ≤
      ENNReal.ofReal (R ^ (K / 2)) * ENNReal.ofReal (R ^ (-b - 2)) := by
    refine (mul_le_mul_right (measure_mono hsub) _).trans (h1.trans (h.trans ?_))
    rw [← ENNReal.ofReal_mul hpos.le, ← Real.rpow_add hR0]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top).1 h2

/-- The random constant of the two meshes is below a power of `R` outside a small set,
§8.6 [ss:proxy:6]. -/
private lemma compare_markov_sq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {X : Ω → ℝ}
    {R K a b : ℝ} (hR : 2 ≤ R) (hb : 0 < b)
    (h : eLpNorm X (ENNReal.ofReal 2) ν ≤ ENNReal.ofReal (R ^ a)) (hK : a + b + 2 ≤ K) :
    ν {ω | R ^ K ≤ X ω} ≤ ENNReal.ofReal (R ^ (-b - 2)) := by
  have hR0 : 0 < R := by linarith
  have h1 := mul_meas_ge_le_pow_eLpNorm' ν (p := ENNReal.ofReal 2) (by simp)
    ENNReal.ofReal_ne_top (f := X) (ENNReal.ofReal (R ^ K))
  rw [ENNReal.toReal_ofReal zero_le_two] at h1
  have hsub : {ω | R ^ K ≤ X ω} ⊆ {ω | ENNReal.ofReal (R ^ K) ≤ ‖X ω‖ₑ} := by
    intro ω hω
    change _ ≤ ‖X ω‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_trans hω (Real.le_norm_self _))
  have hpos : 0 < R ^ K := by positivity
  have hpos2 : 0 < (R ^ K) ^ (2 : ℝ) := by positivity
  have h2 : ENNReal.ofReal ((R ^ K) ^ (2 : ℝ)) * ν {ω | R ^ K ≤ X ω} ≤
      ENNReal.ofReal ((R ^ K) ^ (2 : ℝ)) * ENNReal.ofReal (R ^ (-b - 2)) := by
    rw [← ENNReal.ofReal_rpow_of_pos hpos]
    refine (mul_le_mul_right (measure_mono hsub) _).trans (h1.trans ?_)
    refine (ENNReal.rpow_le_rpow h zero_le_two).trans ?_
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos hpos,
      ← ENNReal.ofReal_mul hpos2.le, ← Real.rpow_mul hR0.le, ← Real.rpow_mul hR0.le,
      ← Real.rpow_add hR0]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hpos2).ne' ENNReal.ofReal_ne_top).1 h2

/-- A constant is absorbed in the power of `R`, since `R ≥ 2`, §8.6 [ss:proxy:6]. -/
private lemma compare_absorb {R C : ℝ} (hR : 2 ≤ R) (hC : 0 < C) : C ≤ R ^ C := by
  refine le_trans ?_ (Real.rpow_le_rpow (by norm_num) hR hC.le)
  rcases le_total 1 C with h | h
  · have h1 := one_add_mul_self_le_rpow_one_add (show (-1 : ℝ) ≤ 1 by norm_num) h
    rw [show (1 : ℝ) + 1 = 2 by norm_num, mul_one] at h1
    linarith
  · exact h.trans (Real.one_le_rpow (by norm_num) hC.le)

/-- (8.2) [disp:proxy:2]. The constant depends on `A` and `b` only: not on the ratio of the meshes,
on the pieces, on the tile law or on `u`. -/
theorem mesh_compare {A b : ℝ} (hA : 1 ≤ A) (hb : 0 < b) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h h' u : ℝ) (N N' : ℕ) [NeZero N] [NeZero N'], IsMeshPair A R h h' N N' →
    |u| ≤ A * (1 + Real.log R) ^ 2 →
    ∀ {ι θ : Type} [Fintype ι] [DecidableEq ι] [Fintype θ] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N)
      (c' : ι → Site N') (tile : ι → θ) (ν : Measure (ι → ℝ)), IsPieces S → IsRefined N S c →
    IsRefined N' S c' → IsTiling A R S tile → MeshTileLaw tile ν →
      ν {g | ¬MeshClose S c c' h h' u
        (C * R ^ C * ((min N N' : ℕ) : ℝ) ^ (-(1 / 128) : ℝ))
        (C * R ^ C * ((min N N' : ℕ) : ℝ) ^ (-(1 / 256) : ℝ)) g} ≤ ENNReal.ofReal (R ^ (-b)) := by
  obtain ⟨C₁, hC₁, hpair⟩ := meshPairP_moment (p := 2) hA le_rfl
  obtain ⟨C₂, hC₂, hinv⟩ := mesh_inverse_moment (q := 1 / 2) hA (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃, hcount⟩ := meshK_count_le hA
  obtain ⟨C₄, hC₄, hop⟩ := meshDiff_op_le hA
  obtain ⟨C₅, hC₅, hhs⟩ := inv_sub_hs_le
  have hA0 : 0 < A := by linarith
  -- the exponent of the good event and the exponents of the bounds on it
  set K := 2 * C₁ + 2 * (C₂ + 4 + (A + 3) + b + 2) with hK
  set E := 5 * K + A + 6 with hE
  set F := C₃ + C₃ * (A + 4 + K) + K with hF
  set C := (K + 2) + (C₄ + C₄ * E) + (C₅ + F + (C₄ + C₄ * E) / 2) with hC
  have hK0 : 0 < K := by positivity
  have hE0 : 0 < E := by positivity
  have hF0 : 0 < F := by positivity
  have hC₄E : 0 < C₄ + C₄ * E := by positivity
  have hC1 : 1 ≤ C := by rw [hC]; linarith
  refine ⟨C, by linarith, ?_⟩
  intro R h h' u N N' _ _ hM hu ι θ _ _ _ S c c' tile ν hS hc hc' hT hν
  have hR := hM.fst.two_le
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hmono : ∀ {x y : ℝ}, x ≤ y → R ^ x ≤ R ^ y := fun hxy =>
    Real.rpow_le_rpow_of_exponent_le hR1 hxy
  have hadd : ∀ x y : ℝ, R ^ x * R ^ y = R ^ (x + y) := fun x y => (Real.rpow_add hR0 x y).symm
  have hR2 : ∀ x : ℝ, 2 * R ^ x ≤ R ^ (x + 1) := by
    intro x
    rw [Real.rpow_add hR0, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left hR (by positivity)
  -- the parameter `u`
  have hU : 1 + |u| ≤ R ^ (A + 3) := by
    have h1 : 1 + Real.log R ≤ R := by linarith [Real.log_le_sub_one_of_pos hR0]
    have h2 : 0 ≤ 1 + Real.log R := by linarith [Real.log_nonneg hR1]
    have h3 : |u| ≤ A * R ^ 2 :=
      hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h1 2) hA0.le)
    have h4 : 1 ≤ A * R ^ 2 := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hR1)
    have h5 := compare_absorb hR hA0
    calc 1 + |u| ≤ 2 * (A * R ^ 2) := by linarith
      _ ≤ R * (R ^ A * R ^ 2) := by gcongr
      _ = R ^ (1 : ℝ) * (R ^ A * R ^ (2 : ℝ)) := by rw [Real.rpow_one, Real.rpow_two]
      _ = R ^ (A + 3) := by rw [hadd, hadd]; congr 1; ring
  have hU0 : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  -- the exceptional events
  have e1 := mesh_ae_isUnit hS hc hν hM.fst.pos u
  have e2 := mesh_ae_isUnit hS hc' hν hM.snd.pos u
  have hmom : ∀ {L : ℕ} [NeZero L] (t : ℝ) (d : ι → Site L), IsMesh A R t L → IsRefined L S d →
      ν {g | R ^ K ≤ hsOn (meshK t u (meshField S d g))⁻¹ Finset.univ Finset.univ} ≤
        ENNReal.ofReal (R ^ (-b - 2)) := by
    intro L _ t d hL hd
    refine compare_markov (a := C₂ + 4 + (A + 3)) hR (compare_measurable S d t u)
      ((hinv R t L hL S d tile ν hS hd hT hν u).trans (ENNReal.ofReal_le_ofReal ?_)) ?_
    · have h1 : (1 + |u|) ^ (1 / 2 : ℝ) ≤ R ^ (A + 3) :=
        (Real.rpow_le_self_of_one_le hU0 (by norm_num)).trans hU
      calc C₂ * R ^ 4 * (1 + |u|) ^ (1 / 2 : ℝ) ≤ R ^ C₂ * R ^ 4 * R ^ (A + 3) := by
            have := compare_absorb hR hC₂
            gcongr
        _ = R ^ C₂ * R ^ (4 : ℝ) * R ^ (A + 3) := by
            rw [← Real.rpow_natCast R 4]
            norm_num
        _ = _ := by rw [hadd, hadd]
    · rw [hK]
      linarith
  have e3 := hmom h c hM.fst hc
  have e4 := hmom h' c' hM.snd hc'
  have e5 : ν {g | 5 ≤ min N N' ∧ R ^ K ≤ meshPairP S c c' h h' g} ≤
      ENNReal.ofReal (R ^ (-b - 2)) := by
    by_cases hn : 5 ≤ min N N'
    · simp only [hn, true_and]
      refine compare_markov_sq (a := C₁ + C₁) hR hb
        ((hpair R h h' N N' hM hn S c c' tile ν hS hc hc' hT hν).trans
          (ENNReal.ofReal_le_ofReal ?_)) ?_
      · rw [← hadd]
        exact mul_le_mul_of_nonneg_right (compare_absorb hR hC₁) (by positivity)
      · rw [hK]
        linarith
    · simp [hn]
  -- the bounds outside the exceptional events
  have hgood : ∀ g : ι → ℝ, IsUnit (meshK h u (meshField S c g)).det →
      IsUnit (meshK h' u (meshField S c' g)).det →
      hsOn (meshK h u (meshField S c g))⁻¹ Finset.univ Finset.univ < R ^ K →
      hsOn (meshK h' u (meshField S c' g))⁻¹ Finset.univ Finset.univ < R ^ K →
      (5 ≤ min N N' → meshPairP S c c' h h' g < R ^ K) →
      MeshClose S c c' h h' u (C * R ^ C * ((min N N' : ℕ) : ℝ) ^ (-(1 / 128) : ℝ))
        (C * R ^ C * ((min N N' : ℕ) : ℝ) ^ (-(1 / 256) : ℝ)) g := by
    intro g hK₁ hK₂ hH hH' hP
    have hn1 : 1 ≤ min N N' :=
      le_min (Nat.pos_of_ne_zero (NeZero.ne N)) (Nat.pos_of_ne_zero (NeZero.ne N'))
    have hn0 : (0 : ℝ) < ((min N N' : ℕ) : ℝ) := by exact_mod_cast hn1
    have hn1' : (1 : ℝ) ≤ ((min N N' : ℕ) : ℝ) := by exact_mod_cast hn1
    have hn4' : ¬5 ≤ min N N' → ((min N N' : ℕ) : ℝ) ≤ 4 := fun hn => by
      exact_mod_cast (by omega : min N N' ≤ 4)
    set n : ℝ := ((min N N' : ℕ) : ℝ)
    have hfin : ∀ {x e : ℝ}, x ≤ C → R ^ x * n ^ e ≤ C * R ^ C * n ^ e := by
      intro x e hx
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (hmono hx).trans (le_mul_of_one_le_left (by positivity) hC1)
    by_cases hn : 5 ≤ min N N'
    · have hP' := (hP hn).le
      obtain ⟨p1, p2, p3, -, -⟩ := meshPairP_spec S c c' h h' g
      have o1 := hop R h h' N N' hM hn S c c' hS hc hc' u g hK₁ hK₂
      have hH0 : 0 ≤ hsOn (meshK h u (meshField S c g))⁻¹ Finset.univ Finset.univ :=
        Real.sqrt_nonneg _
      have hH0' : 0 ≤ hsOn (meshK h' u (meshField S c' g))⁻¹ Finset.univ Finset.univ :=
        Real.sqrt_nonneg _
      have hKK : 1 ≤ R ^ K := Real.one_le_rpow hR1 hK0.le
      have hI : ∀ {L : ℕ} [NeZero L] (t : ℝ) (V : Site L → ℝ), 1 ≤ meshP (L * t) V →
          meshP (L * t) V ≤ R ^ K → hsOn (meshK t u V)⁻¹ Finset.univ Finset.univ < R ^ K →
          0 ≤ meshInvP t u V ∧ meshInvP t u V ≤ R ^ (2 * K + 1) := by
        intro L _ t V h1 h2 h3
        have h4 : 0 ≤ hsOn (meshK t u V)⁻¹ Finset.univ Finset.univ := Real.sqrt_nonneg _
        unfold meshInvP
        refine ⟨by positivity, ?_⟩
        calc _ ≤ R ^ K * (2 * R ^ K) := mul_le_mul h2 (by linarith) (by linarith) (by linarith)
          _ ≤ R ^ K * R ^ (K + 1) := mul_le_mul_of_nonneg_left (hR2 K) (by linarith)
          _ = _ := by rw [hadd]; congr 1; ring
      obtain ⟨i1, i2⟩ := hI h (meshField S c g) p1 (by linarith) hH
      obtain ⟨i3, i4⟩ := hI h' (meshField S c' g) p2 (by linarith) hH'
      have o2 : opOn (meshDiff S c c' h h' u g) Finset.univ Finset.univ ≤
          R ^ (C₄ + C₄ * E) * n ^ (-(1 / 128) : ℝ) := by
        refine o1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have h1 : R * (1 + |u|) * (meshPairP S c c' h h' g * meshInvP h u (meshField S c g) *
            meshInvP h' u (meshField S c' g)) ≤ R ^ E := by
          have hP0 : 0 ≤ meshPairP S c c' h h' g := by linarith
          calc _ ≤ R * R ^ (A + 3) * (R ^ K * R ^ (2 * K + 1) * R ^ (2 * K + 1)) := by gcongr
            _ = R ^ (1 : ℝ) * R ^ (A + 3) * (R ^ K * R ^ (2 * K + 1) * R ^ (2 * K + 1)) := by
                rw [Real.rpow_one]
            _ = R ^ E := by
                rw [hadd, hadd, hadd, hadd, hE]
                congr 1
                ring
        have h0 : 0 ≤ R * (1 + |u|) * (meshPairP S c c' h h' g *
            meshInvP h u (meshField S c g) * meshInvP h' u (meshField S c' g)) := by
          have hP0 : 0 ≤ meshPairP S c c' h h' g := by linarith
          positivity
        unfold meshBd
        calc _ ≤ R ^ C₄ * (R ^ E) ^ C₄ := mul_le_mul (compare_absorb hR hC₄)
              (Real.rpow_le_rpow h0 h1 hC₄.le) (by positivity) (by positivity)
          _ = _ := by rw [← Real.rpow_mul hR0.le, hadd, mul_comm E]
      have hB : ∀ {L : ℕ} [NeZero L] (t : ℝ) (V : Site L → ℝ), IsMesh A R t L →
          1 ≤ meshP (L * t) V → meshP (L * t) V ≤ R ^ K → ∀ T : ℝ, 0 ≤ T →
          (specCount (meshK_isHermitian t u V) T : ℝ) ≤ R ^ F * (1 + T) := by
        intro L _ t V hL h1 h2 T hT'
        refine (hcount R t L hL u V T hT').trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
        have h3 : R * (1 + |u|) * meshP (L * t) V ≤ R ^ (A + 4 + K) := by
          calc _ ≤ R * R ^ (A + 3) * R ^ K := by gcongr
            _ = R ^ (1 : ℝ) * R ^ (A + 3) * R ^ K := by rw [Real.rpow_one]
            _ = _ := by rw [hadd, hadd]; congr 1; ring
        unfold meshBd
        calc _ ≤ R ^ C₃ * (R ^ (A + 4 + K)) ^ C₃ := mul_le_mul (compare_absorb hR hC₃)
              (Real.rpow_le_rpow (by positivity) h3 hC₃.le) (by positivity) (by positivity)
          _ = R ^ (C₃ + C₃ * (A + 4 + K)) := by
              rw [← Real.rpow_mul hR0.le, hadd, mul_comm (A + 4 + K)]
          _ ≤ R ^ F := hmono (by rw [hF]; linarith)
      have hKF : R ^ K ≤ R ^ F := hmono (by
        rw [hF]
        have : 0 < C₃ + C₃ * (A + 4 + K) := by positivity
        linarith)
      have o3 := hhs (meshK_isHermitian h u (meshField S c g))
        (meshK_isHermitian h' u (meshField S c' g)) (meshIso S c) (meshIso S c') (R ^ F)
        (meshIso_isometry hS hc) (meshIso_isometry hS hc') hK₁ hK₂
        (Real.one_le_rpow hR1 hF0.le) (hB h _ hM.fst p1 (by linarith))
        (hB h' _ hM.snd p2 (by linarith))
        (((compare_op_le_hs _).trans hH.le).trans hKF)
        (((compare_op_le_hs _).trans hH'.le).trans hKF)
      have o4 : hsOn (meshDiff S c c' h h' u g) Finset.univ Finset.univ ≤
          C₅ * R ^ F * Real.sqrt (opOn (meshDiff S c c' h h' u g) Finset.univ Finset.univ) := o3
      refine ⟨hK₁, hK₂, o2.trans (hfin (by rw [hC]; linarith)), o4.trans ?_⟩
      have h5 : Real.sqrt (R ^ (C₄ + C₄ * E) * n ^ (-(1 / 128) : ℝ)) =
          R ^ ((C₄ + C₄ * E) / 2) * n ^ (-(1 / 256) : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hR0.le, ← Real.rpow_mul hn0.le]
        congr 2 <;> ring
      calc _ ≤ R ^ C₅ * R ^ F * (R ^ ((C₄ + C₄ * E) / 2) * n ^ (-(1 / 256) : ℝ)) := by
            rw [← h5]
            exact mul_le_mul (mul_le_mul_of_nonneg_right (compare_absorb hR hC₅) (by positivity))
              (Real.sqrt_le_sqrt o2) (Real.sqrt_nonneg _) (by positivity)
        _ = R ^ (C₅ + F + (C₄ + C₄ * E) / 2) * n ^ (-(1 / 256) : ℝ) := by
            rw [← mul_assoc, hadd, hadd]
        _ ≤ _ := hfin (by rw [hC]; linarith)
    · have hn4 : n ≤ 4 := hn4' hn
      have h1 : hsOn (meshDiff S c c' h h' u g) Finset.univ Finset.univ ≤ 2 * R ^ K := by
        have h2 := compare_hs_sub (meshLift S c (meshK h u (meshField S c g))⁻¹)
          (meshLift S c' (meshK h' u (meshField S c' g))⁻¹)
        rw [(meshLift_norm hS hc _).2, (meshLift_norm hS hc' _).2] at h2
        exact h2.trans (by linarith)
      have h3 : ∀ e : ℝ, e ≤ 1 / 2 → 2 * R ^ K ≤ C * R ^ C * n ^ (-e) := by
        intro e he
        have h4 : (1 / 2 : ℝ) ≤ n ^ (-e) := by
          rw [Real.rpow_neg hn0.le, one_div]
          refine inv_anti₀ (by positivity) ?_
          calc n ^ e ≤ n ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1' he
            _ ≤ 4 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hn0.le hn4 (by norm_num)
            _ = 2 := by
                rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
                norm_num
        have h5 : 2 * (2 * R ^ K) ≤ R ^ (K + 2) := by
          have h6 := hR2 (K + 1)
          rw [show K + 1 + 1 = K + 2 by ring] at h6
          linarith [hR2 K]
        have h7 : 0 ≤ R ^ (K + 2) := by positivity
        refine le_trans ?_ (hfin (x := K + 2) (by rw [hC]; linarith))
        nlinarith
      exact ⟨hK₁, hK₂, (compare_op_le_hs _).trans (h1.trans (h3 _ (by norm_num))),
        h1.trans (h3 _ (by norm_num))⟩
  -- the probability
  set X₁ := {g : ι → ℝ | R ^ K ≤ hsOn (meshK h u (meshField S c g))⁻¹ Finset.univ Finset.univ}
  set X₂ := {g : ι → ℝ | R ^ K ≤ hsOn (meshK h' u (meshField S c' g))⁻¹ Finset.univ Finset.univ}
  set X₃ := {g : ι → ℝ | 5 ≤ min N N' ∧ R ^ K ≤ meshPairP S c c' h h' g}
  refine (measure_mono_ae (t := X₁ ∪ X₂ ∪ X₃) ?_).trans ?_
  · filter_upwards [e1, e2] with g g1 g2 hg
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    exact hg (hgood g g1 g2 (not_le.1 hcon.1.1) (not_le.1 hcon.1.2)
      fun hn => not_le.1 fun h5 => hcon.2 ⟨hn, h5⟩)
  · refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add e3 e4)) e5).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hR2 (-b - 2)
    have h2 := hR2 (-b - 2 + 1)
    rw [show -b - 2 + 1 + 1 = -b by ring] at h2
    have h3 : 0 < R ^ (-b - 2) := by positivity
    linarith

end AndersonEdge
