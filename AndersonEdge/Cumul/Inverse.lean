module

public import AndersonEdge.Cumul.Spectral
public import AndersonEdge.Heat.Spectral

/-!
# Counts of a matrix through its inverse

The comparison of counts in the change of mesh of §74 [pow:sec], for two invertible Hermitian
matrices whose inverses are close after both are extended by zero to a common space.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

variable {n n' ι : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι]
  [DecidableEq ι]

/-- The form of a Hermitian matrix in its eigenbasis, used for the counts of §74 [pow:sec]. -/
private theorem inverse_form {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ M.mulVec v).re =
      ∑ i, hM.eigenvalues i * ‖inner ℂ (hM.eigenvectorBasis i) (WithLp.toLp 2 v)‖ ^ 2 := by
  have h1 : star v ⬝ᵥ M.mulVec v =
      inner ℂ (WithLp.toLp 2 v) (Matrix.toEuclideanLin M (WithLp.toLp 2 v)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp
  have h2 : ∀ i, inner ℂ (hM.eigenvectorBasis i) (Matrix.toEuclideanLin M (WithLp.toLp 2 v)) =
      (hM.eigenvalues i : ℂ) * inner ℂ (hM.eigenvectorBasis i) (WithLp.toLp 2 v) := by
    intro i
    have h3 : Matrix.toEuclideanLin M (hM.eigenvectorBasis i) =
        (hM.eigenvalues i : ℂ) • hM.eigenvectorBasis i := by
      apply WithLp.ofLp_injective 2
      simpa using hM.mulVec_eigenvectorBasis i
    rw [← Matrix.isSymmetric_toEuclideanLin_iff.2 hM (hM.eigenvectorBasis i) (WithLp.toLp 2 v), h3,
      inner_smul_left, Complex.conj_ofReal]
  rw [h1, ← hM.eigenvectorBasis.sum_inner_mul_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2, ← inner_conj_symm (WithLp.toLp 2 v), mul_left_comm, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Weyl's inequality for the ordered eigenvalues, the min-max step of §74 [pow:sec]. -/
private theorem inverse_weyl {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {c : ℝ}
    (h : ∀ v : ι → ℂ, (star v ⬝ᵥ A.mulVec v).re ≤ (star v ⬝ᵥ B.mulVec v).re + c * ∑ x, ‖v x‖ ^ 2)
    (i : ι) : hA.eigenvalues i ≤ hB.eigenvalues i + c := by
  -- the position of an index in the decreasing order of the eigenvalues
  let p : ι → Fin (Fintype.card ι) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) : _ ≃ ι).symm
  have ha : ∀ j k, p j ≤ p k → hA.eigenvalues k ≤ hA.eigenvalues j := fun j k hjk =>
    hA.eigenvalues₀_antitone hjk
  have hb : ∀ j k, p j ≤ p k → hB.eigenvalues k ≤ hB.eigenvalues j := fun j k hjk =>
    hB.eigenvalues₀_antitone hjk
  -- a vector orthogonal to the eigenvectors of `B` before `i` and of `A` after `i`
  let T : EuclideanSpace ℂ ι →ₗ[ℂ] ({j // j ≠ i} → ℂ) := LinearMap.pi fun j =>
    if p j < p i then (innerₛₗ ℂ (hB.eigenvectorBasis j)) else innerₛₗ ℂ (hA.eigenvectorBasis j)
  have hT : T.ker ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [finrank_euclideanSpace, Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_subtype_lt (x := i) (by simp)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
  have hker : ∀ j, j ≠ i → (if p j < p i then inner ℂ (hB.eigenvectorBasis j) v
      else inner ℂ (hA.eigenvectorBasis j) v) = 0 := fun j hj => by
    have h1 := congrFun (LinearMap.mem_ker.1 hv) ⟨j, hj⟩
    simp only [T, LinearMap.pi_apply, Pi.zero_apply] at h1
    split_ifs at h1 ⊢ <;> simpa using h1
  have hAv : ∀ j, p i < p j → inner ℂ (hA.eigenvectorBasis j) v = 0 := fun j hj => by
    have h1 := hker j fun e => by rw [e] at hj; exact lt_irrefl _ hj
    rwa [ite_eq_right hj.not_gt] at h1
  have hBv : ∀ j, p j < p i → inner ℂ (hB.eigenvectorBasis j) v = 0 := fun j hj => by
    have h1 := hker j fun e => by rw [e] at hj; exact lt_irrefl _ hj
    rwa [ite_eq_left hj] at h1
  have h1 : hA.eigenvalues i * ‖v‖ ^ 2 ≤ (star v.ofLp ⬝ᵥ A.mulVec v.ofLp).re := by
    rw [inverse_form hA, ← hA.eigenvectorBasis.sum_sq_norm_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases le_or_gt (p j) (p i) with hj | hj
    · exact mul_le_mul_of_nonneg_right (ha _ _ hj) (sq_nonneg _)
    · simp [hAv j hj]
  have h2 : (star v.ofLp ⬝ᵥ B.mulVec v.ofLp).re ≤ hB.eigenvalues i * ‖v‖ ^ 2 := by
    rw [inverse_form hB, ← hB.eigenvectorBasis.sum_sq_norm_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases le_or_gt (p i) (p j) with hj | hj
    · exact mul_le_mul_of_nonneg_right (hb _ _ hj) (sq_nonneg _)
    · simp [hBv j hj]
  have h3 := h v.ofLp
  rw [← EuclideanSpace.norm_sq_eq] at h3
  have h4 : 0 < ‖v‖ ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ h4
  linarith

/-- The form of a matrix is at most its operator norm times the square norm, §74 [pow:sec]. -/
private theorem inverse_form_le (G : Matrix ι ι ℂ) (v : ι → ℂ) :
    |(star v ⬝ᵥ G.mulVec v).re| ≤ opOn G Finset.univ Finset.univ * ∑ x, ‖v x‖ ^ 2 := by
  let w : EuclideanSpace ℂ (Finset.univ : Finset ι) := WithLp.toLp 2 fun x => v x
  let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (G.submatrix (fun x : (Finset.univ : Finset ι) => (x : ι))
      fun y : (Finset.univ : Finset ι) => (y : ι)))
  have h1 : inner ℂ w (T w) = star v ⬝ᵥ G.mulVec v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [dotProduct, Matrix.mulVec]
    refine (Finset.sum_coe_sort Finset.univ fun x => star (v x) * ∑ y, G x y * v y).symm ▸
      Finset.sum_congr rfl fun x _ => ?_
    exact congrArg (star (v x) * ·)
      (Finset.sum_coe_sort Finset.univ fun y => G (x : ι) y * v y)
  have h2 : ‖w‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_coe_sort Finset.univ fun x => ‖v x‖ ^ 2
  have h3 : opOn G Finset.univ Finset.univ = ‖T‖ := by simp only [opOn, T]
  rw [← h1, ← h2, h3]
  calc |(inner ℂ w (T w)).re| ≤ ‖inner ℂ w (T w)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖w‖ * ‖T w‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖ * (‖T‖ * ‖w‖) := mul_le_mul_of_nonneg_left (T.le_opNorm w) (norm_nonneg _)
    _ = ‖T‖ * ‖w‖ ^ 2 := by ring

/-- The ordered eigenvalues of two Hermitian matrices at distance `δ` differ by at most `δ` at each
index, §74 [pow:sec]. -/
private theorem inverse_dist {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {δ : ℝ}
    (hAB : opOn (A - B) Finset.univ Finset.univ ≤ δ) (i : ι) :
    |hA.eigenvalues i - hB.eigenvalues i| ≤ δ := by
  have h : ∀ v : ι → ℂ, |(star v ⬝ᵥ A.mulVec v).re - (star v ⬝ᵥ B.mulVec v).re| ≤
      δ * ∑ x, ‖v x‖ ^ 2 := fun v => by
    rw [← Complex.sub_re, ← dotProduct_sub, ← Matrix.sub_mulVec]
    exact (inverse_form_le _ v).trans
      (mul_le_mul_of_nonneg_right hAB (Finset.sum_nonneg fun x _ => sq_nonneg _))
  have h1 := inverse_weyl hA hB (c := δ) (fun v => by linarith [(abs_le.1 (h v)).2]) i
  have h2 := inverse_weyl hB hA (c := δ) (fun v => by linarith [(abs_le.1 (h v)).1]) i
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The ordered eigenvalues of two matrices at distance `δ` in operator norm differ by at most `δ`:
the counts beyond a threshold, §74 [pow:sec]. -/
theorem specIn_close {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {δ : ℝ}
    (hAB : opOn (A - B) Finset.univ Finset.univ ≤ δ) (t : ℝ) :
    specIn hA (Set.Ici t) ≤ specIn hB (Set.Ici (t - δ)) ∧
      specIn hA (Set.Iic t) ≤ specIn hB (Set.Iic (t + δ)) := by
  classical
  unfold specIn
  constructor
  · refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ici] at hi ⊢
    linarith [(abs_le.1 (inverse_dist hA hB hAB i)).2]
  · refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Iic] at hi ⊢
    linarith [(abs_le.1 (inverse_dist hA hB hAB i)).1]

/-- An isometry does not change the count of a set that does not contain zero, §74 [pow:sec]. -/
theorem specIn_isometry {J : Matrix ι n ℂ} (hJ : J.conjTranspose * J = 1) {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (hJM : (J * M * J.conjTranspose).IsHermitian) {I : Set ℝ}
    (hI : (0 : ℝ) ∉ I) : specIn hJM I = specIn hM I := by
  classical
  have h := sum_eigen_isometry hJ hM hJM (G := fun x => if x ∈ I then (1 : ℝ) else 0)
    (ite_eq_right hI)
  rw [Finset.sum_boole, Finset.sum_boole] at h
  unfold specIn
  exact Nat.cast_injective h

/-- The eigenvalues of the inverse are the inverses of the eigenvalues, §74 [pow:sec]. -/
theorem specIn_inv {K : Matrix n n ℂ} (hK : K.IsHermitian) (hu : IsUnit K.det) (I : Set ℝ) :
    specIn hK.inv I = specIn hK {x | x⁻¹ ∈ I} ∧ ∀ i, hK.eigenvalues i ≠ 0 := by
  classical
  have h0 : ∀ i, (hK.eigenvalues i : ℂ) ≠ 0 := by
    intro i
    have h1 := hu.ne_zero
    rw [hK.det_eq_prod_eigenvalues] at h1
    exact Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_univ i)
  refine ⟨?_, fun i h => h0 i (by rw [h, Complex.ofReal_zero])⟩
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix n n ℂ, U = (hK.eigenvectorUnitary : Matrix n n ℂ) := ⟨_, rfl⟩
  have hU : U.conjTranspose * U = 1 := by
    rw [hUdef]
    exact Unitary.coe_star_mul_self _
  have hKU : K * U = U * Matrix.diagonal fun i => (hK.eigenvalues i : ℂ) := by
    ext x j
    have h := congrFun (hK.mulVec_eigenvectorBasis j) x
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [hUdef, Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [mul_comm]
    simpa [Matrix.mulVec, dotProduct, Complex.real_smul] using h
  have hDE : Matrix.diagonal (fun j => (hK.eigenvalues j : ℂ)) *
      Matrix.diagonal (fun j => (((hK.eigenvalues j)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg _ (funext fun j => ?_)
    rw [Complex.ofReal_inv]
    exact mul_inv_cancel₀ (h0 j)
  have hKiU : K⁻¹ * U = U * Matrix.diagonal fun j => (((hK.eigenvalues j)⁻¹ : ℝ) : ℂ) := by
    calc K⁻¹ * U
        = K⁻¹ * (U * Matrix.diagonal (fun j => (hK.eigenvalues j : ℂ)) *
            Matrix.diagonal fun j => (((hK.eigenvalues j)⁻¹ : ℝ) : ℂ)) := by
          rw [Matrix.mul_assoc U, hDE, Matrix.mul_one]
      _ = U * Matrix.diagonal fun j => (((hK.eigenvalues j)⁻¹ : ℝ) : ℂ) := by
          rw [← hKU, Matrix.mul_assoc K, ← Matrix.mul_assoc K⁻¹, Matrix.nonsing_inv_mul K hu,
            Matrix.one_mul]
  rw [(spec_frame hK.inv hU (d := fun j => (hK.eigenvalues j)⁻¹) hKiU I).1]
  unfold specIn
  simp only [Set.mem_ofPred_eq]

/-- The count on `[-a, v]` through the inverses: both thresholds move towards zero by `ε` and
neither reaches the zero extension, §74 [pow:sec]. -/
theorem count_inverse {K : Matrix n n ℂ} {K' : Matrix n' n' ℂ} (hK : K.IsHermitian)
    (hK' : K'.IsHermitian) (hu : IsUnit K.det) (hu' : IsUnit K'.det) {J : Matrix ι n ℂ}
    {J' : Matrix ι n' ℂ} (hJ : J.conjTranspose * J = 1) (hJ' : J'.conjTranspose * J' = 1)
    {ε a v : ℝ} (hop : opOn (J * K⁻¹ * J.conjTranspose - J' * K'⁻¹ * J'.conjTranspose)
      Finset.univ Finset.univ ≤ ε) (ha : 0 < a) (hv : 0 < v) (hε : 0 ≤ ε) (haε : a * ε < 1)
    (hvε : v * ε < 1) :
    specIn hK (Set.Icc (-a) v) ≤ specCount hK' (v / (1 - v * ε)) := by
  classical
  have hA : (J * K⁻¹ * J.conjTranspose).IsHermitian :=
    Matrix.isHermitian_mul_mul_conjTranspose J hK.inv
  have hB : (J' * K'⁻¹ * J'.conjTranspose).IsHermitian :=
    Matrix.isHermitian_mul_mul_conjTranspose J' hK'.inv
  have hd : 0 < 1 - v * ε := by linarith
  have hd' : 0 < 1 - a * ε := by linarith
  -- The two thresholds stay away from zero.
  have e1 : v⁻¹ - ε = (1 - v * ε) / v := by field_simp
  have e2 : -a⁻¹ + ε = -((1 - a * ε) / a) := by field_simp; ring
  have p1 : 0 < v⁻¹ - ε := by rw [e1]; positivity
  have p2 : -a⁻¹ + ε < 0 := by rw [e2]; exact neg_neg_of_pos (by positivity)
  have hv' : 0 < v⁻¹ := inv_pos.2 hv
  have ha' : 0 < a⁻¹ := inv_pos.2 ha
  -- The count of `K` through the inverse.
  have c1 : specIn hK (Set.Icc (-a) v) ≤
      specIn hK {x | x⁻¹ ∈ Set.Ici v⁻¹} + specIn hK {x | x⁻¹ ∈ Set.Iic (-a⁻¹)} := by
    unfold specIn
    rw [← Finset.card_union_add_card_inter]
    refine le_trans (Finset.card_le_card fun i hi => ?_) (Nat.le_add_right _ _)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc,
      Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_Iic] at hi ⊢
    rcases lt_or_gt_of_ne ((specIn_inv hK hu Set.univ).2 i) with h | h
    · right
      have h3 : -hK.eigenvalues i ≤ a := by linarith [hi.1]
      have h4 := inv_anti₀ (by linarith) h3
      rw [inv_neg] at h4
      linarith
    · exact Or.inl (inv_anti₀ h hi.2)
  have c2 : specIn hK {x | x⁻¹ ∈ Set.Ici v⁻¹} ≤ specIn hK' {x | x⁻¹ ∈ Set.Ici (v⁻¹ - ε)} := by
    rw [← (specIn_inv hK hu _).1, ← (specIn_inv hK' hu' _).1,
      ← specIn_isometry hJ hK.inv hA (by simpa using hv),
      ← specIn_isometry hJ' hK'.inv hB (by simpa using p1)]
    exact (specIn_close hA hB hop _).1
  have c3 : specIn hK {x | x⁻¹ ∈ Set.Iic (-a⁻¹)} ≤ specIn hK' {x | x⁻¹ ∈ Set.Iic (-a⁻¹ + ε)} := by
    rw [← (specIn_inv hK hu _).1, ← (specIn_inv hK' hu' _).1,
      ← specIn_isometry hJ hK.inv hA (by simpa using ha),
      ← specIn_isometry hJ' hK'.inv hB (by simpa using p2)]
    exact (specIn_close hA hB hop _).2
  refine c1.trans ((add_le_add c2 c3).trans ?_)
  unfold specIn specCount
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_Iic] at hi ⊢
    rcases hi with h | h
    · have h5 : 0 < hK'.eigenvalues i := inv_pos.1 (p1.trans_le h)
      rw [e1] at h
      have h6 := inv_anti₀ (by positivity) h
      rwa [inv_inv, inv_div] at h6
    · have h5 : hK'.eigenvalues i < 0 := inv_lt_zero.1 (h.trans_lt p2)
      exact h5.le.trans (div_nonneg hv.le hd.le)
  · rw [Finset.disjoint_filter]
    intro i _ h h'
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_Iic] at h h'
    linarith

end AndersonEdge
