module

public import AndersonEdge.Schur.Trace

/-!
# Spectral projections of a finite Hermitian matrix

The number of eigenvalues in a set and the diagonal entries of the spectral projection, which enter
the change of period in §74 [pow:sec]. Nothing here refers to the model.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

variable {m n ι : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype ι]
  [DecidableEq ι]

open Classical in
/-- The number of eigenvalues in `I`, with multiplicity, §74 [pow:sec]. -/
def specIn {K : Matrix m m ℂ} (hK : K.IsHermitian) (I : Set ℝ) : ℕ :=
  (Finset.univ.filter fun i => hK.eigenvalues i ∈ I).card

open Classical in
/-- The entry `P(x, x)` of the spectral projection `P = 1_I(K)`, §74 [pow:sec]. -/
def specMass {K : Matrix m m ℂ} (hK : K.IsHermitian) (I : Set ℝ) (x : m) : ℝ :=
  ∑ i with hK.eigenvalues i ∈ I, ‖hK.eigenvectorBasis i x‖ ^ 2

/-- The diagonal entry of `V 1_p V*` is the mass of the row of `V` on `p`. -/
private theorem spec_proj_apply (V : Matrix m m ℂ) (p : m → Prop) [DecidablePred p] (x : m) :
    (V * Matrix.diagonal (fun j => if p j then (1 : ℂ) else 0) * V.conjTranspose) x x =
      ((∑ j with p j, ‖V x j‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Finset.sum_filter, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  split_ifs
  · rw [mul_one, ← starRingEnd_apply, Complex.mul_conj', Complex.ofReal_pow]
  · rw [mul_zero, zero_mul, Complex.ofReal_zero]

/-- The trace of `V 1_p V*` for an isometry `V` is the number of indices in `p`. -/
private theorem spec_proj_trace {V : Matrix m m ℂ} (hV : V.conjTranspose * V = 1) (p : m → Prop)
    [DecidablePred p] :
    (V * Matrix.diagonal (fun j => if p j then (1 : ℂ) else 0) * V.conjTranspose).trace =
      ((Finset.univ.filter p).card : ℂ) := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.trace_diagonal,
    Finset.sum_boole]

/-- The columns of the eigenvector matrix are eigenvectors, in matrix form. -/
private theorem spec_mul_eigenvectorUnitary {K : Matrix m m ℂ} (hK : K.IsHermitian) :
    K * (hK.eigenvectorUnitary : Matrix m m ℂ) =
      (hK.eigenvectorUnitary : Matrix m m ℂ) *
        Matrix.diagonal fun i => (hK.eigenvalues i : ℂ) := by
  ext x j
  have h := congrFun (hK.mulVec_eigenvectorBasis j) x
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [Matrix.IsHermitian.eigenvectorUnitary_apply]
  rw [mul_comm]
  simpa [Matrix.mulVec, dotProduct, Complex.real_smul] using h

private theorem spec_eigenvectorUnitary_isometry {K : Matrix m m ℂ} (hK : K.IsHermitian) :
    (hK.eigenvectorUnitary : Matrix m m ℂ).conjTranspose *
      (hK.eigenvectorUnitary : Matrix m m ℂ) = 1 :=
  Unitary.coe_star_mul_self hK.eigenvectorUnitary

open Classical in
/-- The count and the entries of the projection can be read in any orthonormal frame of
eigenvectors, §74 [pow:sec]. -/
theorem spec_frame {K W : Matrix m m ℂ} (hK : K.IsHermitian) (hW : W.conjTranspose * W = 1)
    {d : m → ℝ} (hKW : K * W = W * Matrix.diagonal fun j => (d j : ℂ)) (I : Set ℝ) :
    specIn hK I = (Finset.univ.filter fun j => d j ∈ I).card ∧
      ∀ x, specMass hK I x = ∑ j with d j ∈ I, ‖W x j‖ ^ 2 := by
  set U : Matrix m m ℂ := (hK.eigenvectorUnitary : Matrix m m ℂ) with hUdef
  have hU : U.conjTranspose * U = 1 := spec_eigenvectorUnitary_isometry hK
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.1 hU
  have hW' : W * W.conjTranspose = 1 := mul_eq_one_comm.1 hW
  have hKU : K * U = U * Matrix.diagonal fun i => (hK.eigenvalues i : ℂ) :=
    spec_mul_eigenvectorUnitary hK
  have hWK : W.conjTranspose * K = Matrix.diagonal (fun j => (d j : ℂ)) * W.conjTranspose := by
    have h := congrArg Matrix.conjTranspose hKW
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
      hK.eq] at h
    have hd : star (fun j => (d j : ℂ)) = fun j => (d j : ℂ) :=
      funext fun j => Complex.conj_ofReal (d j)
    rwa [hd] at h
  set Q : Matrix m m ℂ := W.conjTranspose * U with hQdef
  have hQ : Matrix.diagonal (fun j => (d j : ℂ)) * Q =
      Q * Matrix.diagonal fun i => (hK.eigenvalues i : ℂ) := by
    rw [hQdef, ← Matrix.mul_assoc, ← hWK, Matrix.mul_assoc, hKU, Matrix.mul_assoc]
  have hQI : Matrix.diagonal (fun j => if d j ∈ I then (1 : ℂ) else 0) * Q =
      Q * Matrix.diagonal fun i => if hK.eigenvalues i ∈ I then (1 : ℂ) else 0 := by
    ext j i
    have h := congrFun (congrFun hQ j) i
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hq : Q j i = 0
    · simp [hq]
    · have hde : d j = hK.eigenvalues i := by
        rw [mul_comm (Q j i)] at h
        exact_mod_cast mul_right_cancel₀ hq h
      rw [hde, mul_comm]
  have hproj : W * Matrix.diagonal (fun j => if d j ∈ I then (1 : ℂ) else 0) * W.conjTranspose =
      U * Matrix.diagonal (fun i => if hK.eigenvalues i ∈ I then (1 : ℂ) else 0) *
        U.conjTranspose := by
    have hWQ : W * Q = U := by rw [hQdef, ← Matrix.mul_assoc, hW', Matrix.one_mul]
    have hQU : Q * U.conjTranspose = W.conjTranspose := by
      rw [hQdef, Matrix.mul_assoc, hU', Matrix.mul_one]
    rw [← hQU, ← Matrix.mul_assoc, Matrix.mul_assoc W, hQI, ← Matrix.mul_assoc W, hWQ]
  constructor
  · have h := (spec_proj_trace hW fun j => d j ∈ I).symm.trans
      ((congrArg Matrix.trace hproj).trans
        (spec_proj_trace hU fun i => hK.eigenvalues i ∈ I))
    exact (Nat.cast_injective h).symm
  · intro x
    have h := (spec_proj_apply W (fun j => d j ∈ I) x).symm.trans
      ((congrFun (congrFun hproj x) x).trans
        (spec_proj_apply U (fun i => hK.eigenvalues i ∈ I) x))
    rw [specMass]
    simpa only [hUdef, Matrix.IsHermitian.eigenvectorUnitary_apply] using
      (Complex.ofReal_injective h).symm

/-- The trace of the projection is the count, and an entry is between zero and one,
§74 [pow:sec]. -/
theorem specMass_sum {K : Matrix m m ℂ} (hK : K.IsHermitian) (I : Set ℝ) :
    ∑ x, specMass hK I x = specIn hK I ∧ ∀ x, 0 ≤ specMass hK I x ∧ specMass hK I x ≤ 1 := by
  classical
  refine ⟨?_, fun x => ⟨?_, ?_⟩⟩
  · unfold specMass specIn
    rw [Finset.sum_comm, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← EuclideanSpace.norm_sq_eq, hK.eigenvectorBasis.orthonormal.1 i, one_pow, Nat.cast_one]
  · exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · have hrow : ∑ i, ‖hK.eigenvectorBasis i x‖ ^ 2 = 1 := by
      have h := spec_proj_apply (hK.eigenvectorUnitary : Matrix m m ℂ) (fun _ => True) x
      simp only [ite_true, Matrix.diagonal_one, Matrix.mul_one, Finset.filter_true,
        Matrix.IsHermitian.eigenvectorUnitary_apply] at h
      rw [mul_eq_one_comm.1 (spec_eigenvectorUnitary_isometry hK), Matrix.one_apply_eq] at h
      exact_mod_cast h.symm
    unfold specMass
    rw [← hrow]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ => sq_nonneg _

/-- The count and the projection of a direct sum, §74 [pow:sec]. -/
theorem spec_block {K : ι → Matrix n n ℂ} (hK : ∀ i, (K i).IsHermitian) (I : Set ℝ) :
    specIn (Matrix.isHermitian_blockDiagonal_iff.2 hK) I = ∑ i, specIn (hK i) I ∧
      ∀ x i, specMass (Matrix.isHermitian_blockDiagonal_iff.2 hK) I (x, i) =
        specMass (hK i) I x := by
  classical
  set W : Matrix (n × ι) (n × ι) ℂ :=
    Matrix.blockDiagonal fun i => ((hK i).eigenvectorUnitary : Matrix n n ℂ) with hWdef
  have hW : W.conjTranspose * W = 1 := by
    rw [hWdef, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul,
      ← Matrix.blockDiagonal_one]
    exact congrArg Matrix.blockDiagonal
      (funext fun i => spec_eigenvectorUnitary_isometry (hK i))
  have hKW : Matrix.blockDiagonal K * W =
      W * Matrix.diagonal fun j : n × ι => ((hK j.2).eigenvalues j.1 : ℂ) := by
    rw [hWdef, ← Matrix.blockDiagonal_diagonal fun i a => ((hK i).eigenvalues a : ℂ),
      ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    exact congrArg Matrix.blockDiagonal
      (funext fun i => spec_mul_eigenvectorUnitary (hK i))
  obtain ⟨hcount, hmass⟩ := spec_frame (Matrix.isHermitian_blockDiagonal_iff.2 hK) hW
    (d := fun j : n × ι => (hK j.2).eigenvalues j.1) hKW I
  refine ⟨?_, fun x i => ?_⟩
  · rw [hcount, Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold specIn
    rw [Finset.card_filter]
  · rw [hmass, specMass, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type_right,
      Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp [hWdef, Matrix.blockDiagonal_apply]
    · intro j _ hj
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [hWdef, Matrix.blockDiagonal_apply, Ne.symm hj]
    · intro h
      exact absurd (Finset.mem_univ i) h

/-- The count through `v` is the number of deep eigenvalues plus the number in `[-a, v]`,
§74 [pow:sec]. -/
theorem specCount_split {K : Matrix m m ℂ} (hK : K.IsHermitian) (a v : ℝ) :
    specCount hK v = specIn hK (Set.Iic v) ∧ specIn hK (Set.Icc (-a) v) ≤ specCount hK v ∧
      specCount hK v ≤ specCount hK (-a) + specIn hK (Set.Icc (-a) v) := by
  classical
  unfold specCount specIn
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg Finset.card (Finset.filter_congr fun i _ => Set.mem_Iic.symm)
  · refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hi ⊢
    exact hi.2
  · refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc]
      at hi ⊢
    rcases le_total (hK.eigenvalues i) (-a) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hi⟩

end AndersonEdge
