module

public import Anderson2D.Growth.TraceCalc

/-!
# The functional `Φ` and the trace norm

§33.5 [sub:hybrid-5], before and after (33.4) [eq:L14]: `Φ(Z) = Tr(√(1 + Z*Z) − 1)` is at most the
trace norm of one summand and half the squared Hilbert–Schmidt norm of the other one.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.TwoGauss Anderson2D.Growth

noncomputable section

namespace AndersonEdge

variable {N : ℕ}

/-- The trace norm of a square matrix, the sum of its singular values, §33.5 [sub:hybrid-5]. -/
def trNorm (M : Matrix (Fin N) (Fin N) ℂ) : ℝ := ∑ i ∈ Finset.range N, sv M i

/-- The trace in an orthonormal basis. -/
private theorem trace_inner_basis (M : Matrix (Fin N) (Fin N) ℂ)
    (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    M.trace = ∑ i, inner ℂ (b i) (Matrix.toEuclideanLin M (b i)) := by
  rw [← LinearMap.trace_eq_sum_inner (Matrix.toEuclideanLin M) b,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]

/-- An orthonormal eigenbasis of `M*M`, ordered by the singular values of `M`. -/
private theorem exists_svBasis (M : Matrix (Fin N) (Fin N) ℂ) :
    ∃ b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)), ∀ i : Fin N,
      Matrix.toEuclideanLin (Mᴴ * M) (b i) = ((sv M i ^ 2 : ℝ) : ℂ) • b i := by
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N := finrank_euclideanSpace_fin
  have hS := (Matrix.toEuclideanLin M).isSymmetric_adjoint_comp_self
  refine ⟨hS.eigenvectorBasis hn, fun i => ?_⟩
  rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    hS.apply_eigenvectorBasis]
  unfold sv
  rw [(Matrix.toEuclideanLin M).sq_singularValues_fin hn]
  rfl

/-- On an eigenbasis of `M*M` the images under `M` are orthogonal, with norms the singular
values. -/
private theorem inner_apply_svBasis (M : Matrix (Fin N) (Fin N) ℂ)
    (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    (hb : ∀ i : Fin N,
      Matrix.toEuclideanLin (Mᴴ * M) (b i) = ((sv M i ^ 2 : ℝ) : ℂ) • b i) (i j : Fin N) :
    inner ℂ (Matrix.toEuclideanLin M (b i)) (Matrix.toEuclideanLin M (b j)) =
      if i = j then ((sv M j ^ 2 : ℝ) : ℂ) else 0 := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hb j, inner_smul_right, b.inner_eq_ite]
  split_ifs <;> simp

/-- The norm of `M bᵢ` on an eigenbasis of `M*M`. -/
private theorem norm_apply_svBasis (M : Matrix (Fin N) (Fin N) ℂ)
    (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    (hb : ∀ i : Fin N,
      Matrix.toEuclideanLin (Mᴴ * M) (b i) = ((sv M i ^ 2 : ℝ) : ℂ) • b i) (i : Fin N) :
    ‖Matrix.toEuclideanLin M (b i)‖ = sv M i := by
  have h := inner_apply_svBasis M b hb i i
  rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖Matrix.toEuclideanLin M (b i)‖ ^ 2 = sv M i ^ 2 :=
    Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h)
  exact (pow_left_inj₀ (norm_nonneg _) (LinearMap.singularValues_nonneg _ _) two_ne_zero).mp h'

/-- Trace duality: `Re tr(U*M)` is at most the trace norm of `M` for a contraction `U`. -/
private theorem re_trace_le_trNorm (U M : Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ x, ‖Matrix.toEuclideanLin U x‖ ≤ ‖x‖) : (Uᴴ * M).trace.re ≤ trNorm M := by
  obtain ⟨b, hb⟩ := exists_svBasis M
  unfold trNorm
  rw [trace_inner_basis _ b, Complex.re_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [norm_apply_svBasis M b hb]
  exact mul_le_of_le_one_left (LinearMap.singularValues_nonneg _ _)
    ((hU (b i)).trans_eq (b.norm_eq_one i))

/-- The trace duality is attained: some contraction `U` has `Re tr(U*M) = ‖M‖_tr`. -/
private theorem exists_trNorm_dual (M : Matrix (Fin N) (Fin N) ℂ) :
    ∃ U : Matrix (Fin N) (Fin N) ℂ,
      (∀ x, ‖Matrix.toEuclideanLin U x‖ ≤ ‖x‖) ∧ (Uᴴ * M).trace.re = trNorm M := by
  obtain ⟨b, hb⟩ := exists_svBasis M
  set w : Fin N → EuclideanSpace ℂ (Fin N) :=
    fun i => (((sv M i)⁻¹ : ℝ) : ℂ) • Matrix.toEuclideanLin M (b i) with hw
  set U : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.toEuclideanLin.symm (∑ i, (innerₛₗ ℂ (b i)).smulRight (w i)) with hUdef
  have hU : ∀ x, Matrix.toEuclideanLin U x = ∑ i, inner ℂ (b i) x • w i := by
    intro x
    rw [hUdef, LinearEquiv.apply_symm_apply, LinearMap.sum_apply]
    simp only [LinearMap.smulRight_apply, innerₛₗ_apply_apply]
  have horth : ∀ i j, i ≠ j → inner ℂ (w i) (w j) = 0 := by
    intro i j hij
    simp only [hw, inner_smul_left, inner_smul_right, inner_apply_svBasis M b hb, ite_eq_right hij,
      mul_zero]
  have hwnorm : ∀ i, ‖w i‖ ≤ 1 := by
    intro i
    have h0 : 0 ≤ sv M i := LinearMap.singularValues_nonneg _ _
    simp only [hw]
    rw [norm_smul, Complex.norm_real, norm_apply_svBasis M b hb,
      Real.norm_of_nonneg (inv_nonneg.mpr h0)]
    exact inv_mul_le_one
  refine ⟨U, fun x => ?_, ?_⟩
  · have hsq : ‖Matrix.toEuclideanLin U x‖ ^ 2 = ∑ i, ‖inner ℂ (b i) x • w i‖ ^ 2 := by
      have h : inner ℂ (Matrix.toEuclideanLin U x) (Matrix.toEuclideanLin U x) =
          ∑ i, inner ℂ (inner ℂ (b i) x • w i) (inner ℂ (b i) x • w i) := by
        rw [hU, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        refine Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)
        rw [inner_smul_left, inner_smul_right, horth i j (Ne.symm hji), mul_zero, mul_zero]
      simp only [inner_self_eq_norm_sq_to_K] at h
      exact_mod_cast h
    have hle : ‖Matrix.toEuclideanLin U x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hsq, ← b.sum_sq_norm_inner_right x]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_right (norm_nonneg _) (hwnorm i)) 2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hle
  · unfold trNorm
    rw [trace_inner_basis _ b, Complex.re_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hUb : Matrix.toEuclideanLin U (b i) = w i := by
      rw [hU, Finset.sum_eq_single i (fun j _ hji => ?_) (by simp), b.inner_eq_ite, ite_eq_left rfl,
        one_smul]
      rw [b.inner_eq_ite, ite_eq_right hji, zero_smul]
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hUb]
    simp only [hw]
    rw [inner_smul_left, inner_apply_svBasis M b hb, ite_eq_left rfl, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re, sq, ← mul_assoc]
    rcases eq_or_ne (sv M i) 0 with h | h
    · rw [h, mul_zero]
    · rw [inv_mul_cancel₀ h, one_mul]

/-- The adjoint of a contraction is a contraction. -/
private theorem contraction_conjTranspose (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ x, ‖Matrix.toEuclideanLin U x‖ ≤ ‖x‖) (x : EuclideanSpace ℂ (Fin N)) :
    ‖Matrix.toEuclideanLin Uᴴ x‖ ≤ ‖x‖ := by
  set y := Matrix.toEuclideanLin Uᴴ x with hy
  have h : ‖y‖ * ‖y‖ ≤ ‖x‖ * ‖y‖ := by
    have e : inner ℂ y y = inner ℂ x (Matrix.toEuclideanLin U y) := by
      conv_lhs => arg 2; rw [hy]
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    calc ‖y‖ * ‖y‖ = (inner ℂ y y).re := by
          rw [inner_self_eq_norm_sq_to_K, ← sq]
          norm_cast
      _ ≤ ‖x‖ * ‖Matrix.toEuclideanLin U y‖ := by
          rw [e]
          exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖x‖ * ‖y‖ := mul_le_mul_of_nonneg_left (hU y) (norm_nonneg _)
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right h h0

/-- The trace norm is a seminorm that bounds the sum of the absolute diagonal entries. -/
theorem trNorm_basic (A B : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ trNorm A ∧ trNorm (-A) = trNorm A ∧ trNorm (A + B) ≤ trNorm A + trNorm B ∧
      ∑ i, ‖A i i‖ ≤ trNorm A := by
  have hneg : ∀ M : Matrix (Fin N) (Fin N) ℂ, trNorm (-M) ≤ trNorm M := by
    intro M
    obtain ⟨U, hU, he⟩ := exists_trNorm_dual (-M)
    have h := re_trace_le_trNorm (-U) M fun x => by
      rw [map_neg, LinearMap.neg_apply, norm_neg]
      exact hU x
    rwa [conjTranspose_neg, Matrix.neg_mul, ← Matrix.mul_neg, he] at h
  refine ⟨Finset.sum_nonneg fun i _ => LinearMap.singularValues_nonneg _ _, ?_, ?_, ?_⟩
  · refine le_antisymm (hneg A) ?_
    simpa only [neg_neg] using hneg (-A)
  · obtain ⟨U, hU, he⟩ := exists_trNorm_dual (A + B)
    rw [← he, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    exact add_le_add (re_trace_le_trNorm U A hU) (re_trace_le_trNorm U B hU)
  · set d : Fin N → ℂ := fun i => A i i / (‖A i i‖ : ℂ) with hd
    have hd1 : ∀ i, ‖d i‖ ≤ 1 := by
      intro i
      simp only [hd]
      rw [norm_div, Complex.norm_real, norm_norm]
      exact div_self_le_one _
    have hU : ∀ x, ‖Matrix.toEuclideanLin (diagonal d) x‖ ≤ ‖x‖ := by
      intro x
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Matrix.toLpLin_apply, PiLp.toLp_apply, mulVec_diagonal, norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (hd1 i)) 2
    refine le_of_eq_of_le ?_ (re_trace_le_trNorm (diagonal d) A hU)
    rw [diagonal_conjTranspose, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : star (d i) * A i i = (‖A i i‖ : ℂ) := by
      simp only [hd]
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
        Complex.conj_mul', sq, mul_self_div_self]
    rw [diag_apply, diagonal_mul, Pi.star_apply, e, Complex.ofReal_re]

/-- The factorization into two Hilbert–Schmidt matrices of §33.5 [sub:hybrid-5]:
`‖AB‖_tr ≤ ‖A‖_HS‖B‖_HS`, for any inner index set. -/
theorem trNorm_mul {σ : Type} [Fintype σ] (A : Matrix (Fin N) σ ℂ) (B : Matrix σ (Fin N) ℂ) :
    trNorm (A * B) ≤ Real.sqrt (∑ i, ∑ z, ‖A i z‖ ^ 2) * Real.sqrt (∑ z, ∑ j, ‖B z j‖ ^ 2) := by
  obtain ⟨U, hU, he⟩ := exists_trNorm_dual (A * B)
  set C : Matrix σ (Fin N) ℂ := Aᴴ * U with hC
  have hCB : (Uᴴ * (A * B)).trace = (Cᴴ * B).trace := by
    rw [hC, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hCA : ∑ z, ∑ j, ‖C z j‖ ^ 2 ≤ ∑ i, ∑ z, ‖A i z‖ ^ 2 := by
    rw [Finset.sum_comm (f := fun i z => ‖A i z‖ ^ 2)]
    refine Finset.sum_le_sum fun z _ => ?_
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (contraction_conjTranspose U hU (WithLp.toLp 2 fun i => A i z)) 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) h
    have e : C z j = star ((Uᴴ * A) j z) := by
      rw [hC, ← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [e, norm_star, Matrix.toLpLin_apply, PiLp.toLp_apply]
    simp only [mulVec, dotProduct, Matrix.mul_apply]
  rw [← he, hCB]
  have htr : (Cᴴ * B).trace.re ≤ ∑ p : σ × Fin N, ‖C p.1 p.2‖ * ‖B p.1 p.2‖ := by
    rw [Fintype.sum_prod_type_right]
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun z _ => ?_
    refine (Complex.re_le_norm _).trans_eq ?_
    rw [norm_mul, norm_star]
  refine htr.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hCA) (Real.sqrt_nonneg _)

/-- The squared Hilbert–Schmidt norm is the sum of the squared singular values. -/
private theorem sum_sv_sq (B : Matrix (Fin N) (Fin N) ℂ) :
    ∑ i ∈ Finset.range N, sv B i ^ 2 = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  obtain ⟨b, hb⟩ := exists_svBasis B
  have h1 : (Bᴴ * B).trace = ((∑ i : Fin N, sv B i ^ 2 : ℝ) : ℂ) := by
    rw [trace_inner_basis _ b, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb, inner_smul_right, b.inner_eq_ite, ite_eq_left rfl, mul_one]
  have h2 : (Bᴴ * B).trace = ((∑ j, ∑ i, ‖B i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  rw [← Fin.sum_univ_eq_sum_range (fun i => sv B i ^ 2),
    Finset.sum_comm (f := fun i j => ‖B i j‖ ^ 2)]
  exact Complex.ofReal_injective (h1.symm.trans h2)

/-- `0 ≤ Φ(B) ≤ ½‖B‖²_HS`, §33.5 [sub:hybrid-5]. -/
theorem phi_hs (B : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ smoothTrace B ∧ smoothTrace B ≤ 1 / 2 * ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  unfold smoothTrace
  refine ⟨Finset.sum_nonneg fun i _ => ?_, ?_⟩
  · have : 1 ≤ √(1 + sv B i ^ 2) := Real.one_le_sqrt.mpr (by nlinarith)
    linarith
  · rw [← sum_sv_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h : √(1 + sv B i ^ 2) ^ 2 = 1 + sv B i ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (√(1 + sv B i ^ 2) - 1)]

open scoped Matrix.Norms.L2Operator in
/-- The bound after (33.4) [eq:L14]: `Φ(A + B) ≤ ‖A‖_tr + ½‖B‖²_HS`, by the Lipschitz bound of `Φ`
in the trace norm. -/
theorem phi_add (A B : Matrix (Fin N) (Fin N) ℂ) :
    smoothTrace (A + B) ≤ trNorm A + 1 / 2 * ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  have h0 : ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  have h := (smoothTrace_bounds (N' := N) B (A + B) 0 0 h0 h0).1
  rw [add_sub_cancel_right] at h
  have h' : smoothTrace (A + B) - smoothTrace B ≤ trNorm A := (le_abs_self _).trans h
  linarith [(phi_hs B).2]

end AndersonEdge
