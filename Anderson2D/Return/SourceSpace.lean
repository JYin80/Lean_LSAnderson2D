module

public import Anderson2D.Return.Continuation
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The source space of the common jump

The spectral restriction of `B'ᵀ 𝔥 B'` below a threshold, the trace bound for sources supported on
a list, the normalization of the changed output with a real normalizer, and Lemma 10 with the
output bound (15.18).
-/

@[expose] public section

open Matrix

noncomputable section

namespace Anderson2D.CommonJump

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Real symmetric matrices in an orthonormal eigenbasis -/

section Spectral

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ]

/-- `f(A) = Q diag(f(λ)) Qᵀ` for a real symmetric `A` with orthonormal eigenvectors `Q`. -/
private theorem ss_cfc_eq {A : Matrix α α ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix α α ℝ) *
      diagonal (fun i => f (hA.eigenvalues i)) * (hA.eigenvectorUnitary : Matrix α α ℝ)ᵀ := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rfl

/-- The eigenvector matrix of a real symmetric matrix is orthogonal. -/
private theorem ss_orth {A : Matrix α α ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix α α ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix α α ℝ) = 1 ∧
      (hA.eigenvectorUnitary : Matrix α α ℝ) * (hA.eigenvectorUnitary : Matrix α α ℝ)ᵀ = 1 := by
  have hU := (hA.eigenvectorUnitary).property
  constructor
  · have h := Unitary.star_mul_self_of_mem hU
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · have h := Unitary.mul_star_self_of_mem hU
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

/-- `A = Q diag(λ) Qᵀ` for a real symmetric `A`. -/
private theorem ss_eq {A : Matrix α α ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix α α ℝ) *
      diagonal hA.eigenvalues * (hA.eigenvectorUnitary : Matrix α α ℝ)ᵀ := by
  have h := ss_cfc_eq hA (fun t => t)
  rwa [cfc_id' ℝ A (show IsSelfAdjoint A from hA)] at h

/-- Products of matrices diagonal in the same orthonormal basis. -/
private theorem cj_mul {Q : Matrix α α ℝ} (hQ : Qᵀ * Q = 1) (d e : α → ℝ) :
    Q * diagonal d * Qᵀ * (Q * diagonal e * Qᵀ) = Q * diagonal (fun i => d i * e i) * Qᵀ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul, ← Matrix.mul_assoc (diagonal d),
    diagonal_mul_diagonal]

/-- A matrix diagonal in an orthonormal basis is symmetric. -/
private theorem cj_transpose (Q : Matrix α α ℝ) (d : α → ℝ) :
    (Q * diagonal d * Qᵀ)ᵀ = Q * diagonal d * Qᵀ := by
  rw [transpose_mul, transpose_mul, diagonal_transpose, transpose_transpose, Matrix.mul_assoc]

/-- The quadratic form of `Q diag(d) Qᵀ`. -/
private theorem cj_quad (Q : Matrix α α ℝ) (d : α → ℝ) (u : α → ℝ) :
    u ⬝ᵥ ((Q * diagonal d * Qᵀ) *ᵥ u) = ∑ i, d i * (Qᵀ *ᵥ u) i ^ 2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Parseval identity for an orthogonal `Q`. -/
private theorem cj_sum_sq {Q : Matrix α α ℝ} (hQ : Q * Qᵀ = 1) (u : α → ℝ) :
    ∑ i, (Qᵀ *ᵥ u) i ^ 2 = ∑ x, u x ^ 2 := by
  have h := cj_quad Q (fun _ => 1) u
  rw [diagonal_one, Matrix.mul_one, hQ, one_mulVec] at h
  simp only [one_mul] at h
  rw [← h]
  simp only [dotProduct, sq]

/-- An upper bound of `d` bounds the quadratic form of `Q diag(d) Qᵀ`. -/
private theorem cj_quad_le {Q : Matrix α α ℝ} (hQ : Q * Qᵀ = 1) {d : α → ℝ} {c : ℝ}
    (h : ∀ i, d i ≤ c) (u : α → ℝ) :
    u ⬝ᵥ ((Q * diagonal d * Qᵀ) *ᵥ u) ≤ c * ∑ x, u x ^ 2 := by
  rw [cj_quad, ← cj_sum_sq hQ u, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-- The eigenvectors of a real symmetric matrix have unit length. -/
private theorem ss_unit {A : Matrix α α ℝ} (hA : A.IsHermitian) (i : α) :
    ∑ x, (hA.eigenvectorBasis i) x ^ 2 = 1 := by
  rw [← one_pow 2, ← hA.eigenvectorBasis.orthonormal.1 i, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- A lower bound of the form of `A` is a lower bound of its eigenvalues. -/
private theorem ss_le_eig {A : Matrix α α ℝ} (hA : A.IsHermitian) {c : ℝ}
    (h : ∀ u : α → ℝ, c * ∑ x, u x ^ 2 ≤ u ⬝ᵥ (A *ᵥ u)) (i : α) : c ≤ hA.eigenvalues i := by
  have h1 := h (⇑(hA.eigenvectorBasis i))
  have h2 : (⇑(hA.eigenvectorBasis i) : α → ℝ) ⬝ᵥ ⇑(hA.eigenvectorBasis i) = 1 := by
    rw [← ss_unit hA i]
    simp only [dotProduct, sq]
  rwa [hA.mulVec_eigenvectorBasis i, dotProduct_smul, h2, ss_unit hA i,
    smul_eq_mul, mul_one, mul_one] at h1

/-- A real symmetric matrix in an orthonormal eigenbasis, with its functions and the lower bound
of its eigenvalues by its quadratic form. -/
private theorem ss_exists {A : Matrix α α ℝ} (hA : A.IsHermitian) :
    ∃ (Q : Matrix α α ℝ) (ev : α → ℝ), Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ A = Q * diagonal ev * Qᵀ ∧
      (∀ f : ℝ → ℝ, cfc f A = Q * diagonal (fun i => f (ev i)) * Qᵀ) ∧
      (∀ c : ℝ, (∀ u : α → ℝ, c * ∑ x, u x ^ 2 ≤ u ⬝ᵥ (A *ᵥ u)) → ∀ i, c ≤ ev i) :=
  ⟨_, _, (ss_orth hA).1, (ss_orth hA).2, ss_eq hA, ss_cfc_eq hA, fun _ h => ss_le_eig hA h⟩

/-- The trace of `Q diag(d) Qᵀ` is `Σ d`. -/
private theorem cj_trace {Q : Matrix α α ℝ} (hQ : Qᵀ * Q = 1) (d : α → ℝ) :
    (Q * diagonal d * Qᵀ).trace = ∑ i, d i := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul, trace_diagonal]

/-- `1 - Q diag(d) Qᵀ = Q diag(1 - d) Qᵀ`. -/
private theorem cj_one_sub {Q : Matrix α α ℝ} (hQ : Q * Qᵀ = 1) (d : α → ℝ) :
    1 - Q * diagonal d * Qᵀ = Q * diagonal (fun i => 1 - d i) * Qᵀ := by
  rw [← diagonal_sub, diagonal_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQ]

/-- The rank of `Q diag(d) Qᵀ` is the number of nonzero `d_i`. -/
private theorem cj_rank {Q : Matrix α α ℝ} (hQ1 : Qᵀ * Q = 1) (hQ2 : Q * Qᵀ = 1) (d : α → ℝ) :
    (Q * diagonal d * Qᵀ).rank = Fintype.card {i // d i ≠ 0} := by
  rw [rank_mul_eq_left_of_isUnit_det Qᵀ _ (isUnit_det_of_left_inverse hQ2),
    rank_mul_eq_right_of_isUnit_det Q _ (isUnit_det_of_left_inverse hQ1), rank_diagonal]

omit [DecidableEq α] in
/-- `Σ (M u)_x² = u · (Mᵀ M u)`. -/
private theorem ss_sum_sq_mulVec (M : Matrix β α ℝ) (u : α → ℝ) :
    ∑ x, (M *ᵥ u) x ^ 2 = u ⬝ᵥ ((Mᵀ * M) *ᵥ u) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, sq]

end Spectral

/-! ### Complex vectors and the operator norm -/

section Complex

open scoped Matrix.Norms.L2Operator

variable {β γ : Type*} [Fintype β] [Fintype γ]

/-- `Σ ‖(A v)_i‖² ≤ ‖A‖² Σ ‖v_j‖²` for the operator norm. -/
private theorem cx_sum_le [DecidableEq γ] (A : Matrix β γ ℂ) (v : γ → ℂ) :
    ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-- An operator norm bound from the quadratic bound `Σ ‖(A v)_i‖² ≤ c² Σ ‖v_j‖²`. -/
private theorem cx_opNorm_le [DecidableEq γ] {A : Matrix β γ ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : γ → ℂ, ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ c ^ 2 * ∑ j, ‖v j‖ ^ 2) : ‖A‖ ≤ c := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa using h (WithLp.ofLp x)

/-- `Σ ‖y_i‖² = Σ (Re y_i)² + Σ (Im y_i)²`. -/
private theorem cx_split (y : β → ℂ) :
    ∑ i, ‖y i‖ ^ 2 = (∑ i, (y i).re ^ 2) + ∑ i, (y i).im ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- A real quadratic bound `Σ (M u)_i² ≤ c Σ u_j²` holds for complex vectors. -/
private theorem cx_of_real {M : Matrix β γ ℝ} {c : ℝ}
    (h : ∀ u : γ → ℝ, ∑ i, (M *ᵥ u) i ^ 2 ≤ c * ∑ j, u j ^ 2) (v : γ → ℂ) :
    ∑ i, ‖(M.map Complex.ofReal *ᵥ v) i‖ ^ 2 ≤ c * ∑ j, ‖v j‖ ^ 2 := by
  have hre : ∀ i, (M.map Complex.ofReal *ᵥ v) i =
      ((M *ᵥ fun j => (v j).re) i : ℂ) + ((M *ᵥ fun j => (v j).im) i : ℂ) * Complex.I := by
    intro i
    simp only [mulVec, dotProduct, map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← Complex.re_add_im (v j)]
    ring
  rw [cx_split, cx_split]
  have h1 := h fun j => (v j).re
  have h2 := h fun j => (v j).im
  simp only [hre, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  linarith

/-- The triangle inequality for `√(Σ ‖v_i‖²)`. -/
private theorem cx_sqrt_add_le (a b : β → ℂ) :
    √(∑ i, ‖a i + b i‖ ^ 2) ≤ √(∑ i, ‖a i‖ ^ 2) + √(∑ i, ‖b i‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 a : EuclideanSpace ℂ β) (WithLp.toLp 2 b)
  rw [← WithLp.toLp_add] at h
  simpa [EuclideanSpace.norm_eq] using h

/-- `Σ ‖y_i‖² = y* y`. -/
private theorem cx_sum_eq_dot (y : β → ℂ) : ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) = star y ⬝ᵥ y := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.star_def, Complex.conj_mul']
  push_cast
  rfl

/-- `Σ ‖(V v)_i‖² = v* (V* V) v`. -/
private theorem cx_gram (V : Matrix β γ ℂ) (v : γ → ℂ) :
    ((∑ i, ‖(V *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ ((Vᴴ * V) *ᵥ v) := by
  rw [cx_sum_eq_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- A matrix with `V* V = 1` preserves `Σ ‖v_i‖²`. -/
private theorem cx_isometry [DecidableEq γ] {V : Matrix β γ ℂ} (hV : Vᴴ * V = 1) (v : γ → ℂ) :
    ∑ i, ‖(V *ᵥ v) i‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [cx_gram, hV, one_mulVec, ← cx_sum_eq_dot]

/-- The squared norm of row `x` of `A` is the squared norm of `A* e_x`. -/
private theorem cx_row [DecidableEq β] (A : Matrix β γ ℂ) (x : β) :
    ∑ j, ‖A x j‖ ^ 2 = ∑ j, ‖(Aᴴ *ᵥ Pi.single x 1) j‖ ^ 2 := by
  rw [mulVec_single_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [col_apply, conjTranspose_apply]

omit [Fintype β] [Fintype γ] in
/-- The adjoint of a real matrix is its transpose. -/
private theorem cx_conjTranspose_map (A : Matrix β γ ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j
  simp [conjTranspose_apply]

omit [Fintype β] in
/-- `ofReal` commutes with matrix products. -/
private theorem cx_map_mul {δ : Type*} (A : Matrix β γ ℝ) (B : Matrix γ δ ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- `Σ_x Σ_j ‖E_xj‖² ≤ |γ| ζ²` when `Σ ‖(E v)_x‖² ≤ ζ² Σ ‖v_j‖²`. -/
private theorem cx_hs_le {E : Matrix β γ ℂ} {ζ : ℝ}
    (hE : ∀ v : γ → ℂ, ∑ x, ‖(E *ᵥ v) x‖ ^ 2 ≤ ζ ^ 2 * ∑ j, ‖v j‖ ^ 2) :
    ∑ x, ∑ j, ‖E x j‖ ^ 2 ≤ Fintype.card γ * ζ ^ 2 := by
  classical
  rw [Finset.sum_comm]
  have h : ∀ j, ∑ x, ‖E x j‖ ^ 2 ≤ ζ ^ 2 := fun j => by
    have h1 := hE (Pi.single j 1)
    rw [mulVec_single_one] at h1
    have h2 : ∑ l, ‖(Pi.single j (1 : ℂ) : γ → ℂ) l‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
      simp
    simpa [col_apply, h2] using h1
  calc ∑ j, ∑ x, ‖E x j‖ ^ 2 ≤ ∑ _j : γ, ζ ^ 2 := Finset.sum_le_sum fun j _ => h j
    _ = Fintype.card γ * ζ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end Complex

/-! ### Elementary inequalities -/

/-- `(x⁴)^{1/4} = x` for `x ≥ 0`. -/
private theorem rpow_four {x : ℝ} (hx : 0 ≤ x) : (x ^ 4) ^ (1 / 4 : ℝ) = x := by
  rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast hx (by norm_num)

/-- Minkowski's inequality in a weighted `ℓ⁴`: for `a, b, t ≥ 0`,
`(Σ (a + b)⁴ t)^{1/4} ≤ (Σ a⁴ t)^{1/4} + (Σ b⁴ t)^{1/4}`. -/
private theorem mink_four {β : Type*} [Fintype β] (a b t : β → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hb : ∀ x, 0 ≤ b x) (ht : ∀ x, 0 ≤ t x) :
    (∑ x, (a x + b x) ^ 4 * t x) ^ (1 / 4 : ℝ) ≤
      (∑ x, a x ^ 4 * t x) ^ (1 / 4 : ℝ) + (∑ x, b x ^ 4 * t x) ^ (1 / 4 : ℝ) := by
  set s : β → ℝ := fun x => t x ^ (1 / 4 : ℝ) with hsdef
  have hs0 : ∀ x, 0 ≤ s x := fun x => Real.rpow_nonneg (ht x) _
  have hs4 : ∀ x, s x ^ 4 = t x := fun x => by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul (ht x)]
    norm_num
  have key : ∀ c : β → ℝ, ∑ x, c x ^ 4 * t x = ∑ x, (s x * c x) ^ (4 : ℝ) := by
    intro c
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, hs4]
    ring
  rw [key, key a, key b]
  have h := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := fun x => s x * a x)
    (g := fun x => s x * b x) (p := 4) (by norm_num)
    (fun x _ => mul_nonneg (hs0 x) (ha x)) (fun x _ => mul_nonneg (hs0 x) (hb x))
  simpa only [mul_add] using h

/-! ### The spectral restriction and the trace bound -/

/-- The spectral projection of a real symmetric matrix on `(-∞, τ]`, proof of Lemma 10
[co:source]. -/
def lowProj (τ : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  cfc (fun t : ℝ => if t ≤ τ then (1 : ℝ) else 0) A

/-- Proof of Lemma 10 [co:source]: the restriction `P` to the spectral space of
`A = B'ᵀ 𝔥 B'` up to `τ` is an orthogonal projection, costs `rank (1 - P) ≤ Tr A / τ`
dimensions, and `P A P ⪯ τ`. -/
theorem lowProj_spec {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {τ : ℝ} (hτ : 0 < τ) :
    (lowProj τ A).IsSymm ∧ lowProj τ A * lowProj τ A = lowProj τ A ∧
      τ * ((1 - lowProj τ A).rank : ℝ) ≤ A.trace ∧
      ∀ u : ι → ℝ, u ⬝ᵥ ((lowProj τ A * A * lowProj τ A) *ᵥ u) ≤ τ * ∑ x, u x ^ 2 := by
  obtain ⟨Q, ev, hQ1, hQ2, hAeq, hcfc, hlow⟩ := ss_exists hA.isHermitian
  have hev : ∀ i, 0 ≤ ev i := hlow 0 fun u => by
    simpa using hA.dotProduct_mulVec_nonneg u
  set f : ℝ → ℝ := fun t => if t ≤ τ then (1 : ℝ) else 0 with hf
  have hP : lowProj τ A = Q * diagonal (fun i => f (ev i)) * Qᵀ := hcfc f
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IsSymm, hP, cj_transpose]
  · have hff : (fun i => f (ev i) * f (ev i)) = fun i => f (ev i) := by
      funext i
      by_cases h : ev i ≤ τ <;> simp [hf, h]
    rw [hP, cj_mul hQ1, hff]
  · rw [hP, cj_one_sub hQ2, cj_rank hQ1 hQ2, hAeq, cj_trace hQ1, Fintype.card_subtype]
    have hfil : (Finset.univ.filter fun i => 1 - f (ev i) ≠ 0) =
        Finset.univ.filter fun i => τ < ev i := by
      refine Finset.filter_congr fun i _ => ?_
      by_cases h : ev i ≤ τ
      · simp [hf, h]
      · simp [hf, h]
        exact lt_of_not_ge h
    rw [hfil]
    have h1 := Finset.card_nsmul_le_sum (Finset.univ.filter fun i => τ < ev i) ev τ
      (fun i hi => (Finset.mem_filter.mp hi).2.le)
    rw [nsmul_eq_mul] at h1
    rw [mul_comm]
    refine h1.trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ => hev i
  · intro u
    have hPAP : lowProj τ A * A * lowProj τ A =
        Q * diagonal (fun i => f (ev i) * ev i * f (ev i)) * Qᵀ := by
      rw [hP, hAeq, cj_mul hQ1, cj_mul hQ1]
    rw [hPAP]
    refine cj_quad_le hQ2 (fun i => ?_) u
    by_cases h : ev i ≤ τ <;> simp [hf, h, hτ.le]

/-- Proof of Lemma 10 [co:source], trace bound: for `A ⪰ 0` and `S` supported on the rows
of `D` with `‖S‖ ≤ s`, `Tr(Sᵀ A S) ≤ s² Σ_{x ∈ D} A_xx`. -/
theorem trace_support_le {κ : Type*} [Fintype κ] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (S : Matrix ι κ ℝ) (D : Finset ι) (hS : ∀ x ∉ D, ∀ j, S x j = 0) {s : ℝ}
    (hSn : ∀ u : κ → ℝ, ∑ x, (S *ᵥ u) x ^ 2 ≤ s ^ 2 * ∑ j, u j ^ 2) :
    (Sᵀ * A * S).trace ≤ s ^ 2 * ∑ x ∈ D, A x x := by
  obtain ⟨Q, ev, hQ1, hQ2, hAeq, -, hlow⟩ := ss_exists hA.isHermitian
  have hev : ∀ i, 0 ≤ ev i := hlow 0 fun u => by
    simpa using hA.dotProduct_mulVec_nonneg u
  -- `A = Bᵀ B` with `B = diag(√λ) Qᵀ`
  set B : Matrix ι ι ℝ := diagonal (fun i => √(ev i)) * Qᵀ with hBdef
  have hB : A = Bᵀ * B := by
    have hd : diagonal ev = diagonal (fun i => √(ev i)) * diagonal (fun i => √(ev i)) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      rw [Real.mul_self_sqrt (hev i)]
    rw [hAeq, hBdef, transpose_mul, diagonal_transpose, transpose_transpose, hd]
    simp only [Matrix.mul_assoc]
  clear_value B
  -- `‖Sᵀ w‖² ≤ s² Σ_{x ∈ D} w_x²`
  have hT : ∀ w : ι → ℝ, ∑ j, (Sᵀ *ᵥ w) j ^ 2 ≤ s ^ 2 * ∑ x ∈ D, w x ^ 2 := by
    intro w
    set w' : ι → ℝ := fun x => if x ∈ D then w x else 0 with hw'def
    have hw' : Sᵀ *ᵥ w = Sᵀ *ᵥ w' := by
      funext j
      simp only [mulVec, dotProduct, transpose_apply, hw'def]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ D <;> simp [hx, hS x]
    have hsum' : ∑ x, w' x ^ 2 = ∑ x ∈ D, w x ^ 2 := by
      simp only [hw'def, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hw', ← hsum']
    set u := Sᵀ *ᵥ w' with hudef
    have h1 : ∑ j, u j ^ 2 = ∑ x, w' x * (S *ᵥ u) x := by
      have h : u ⬝ᵥ u = w' ⬝ᵥ (S *ᵥ u) := by
        conv_lhs => rw [hudef]
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
      simpa only [dotProduct, sq] using h
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w' (S *ᵥ u)
    have h3 := hSn u
    have hX : 0 ≤ ∑ j, u j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hW : 0 ≤ ∑ x, w' x ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [← h1] at h2
    rcases hX.eq_or_lt with h0 | hpos
    · rw [← h0]
      positivity
    · refine le_of_mul_le_mul_right ?_ hpos
      nlinarith
  have htr : (Sᵀ * A * S).trace = ∑ k, ∑ j, (Sᵀ *ᵥ fun x => B k x) j ^ 2 := by
    rw [hB, show Sᵀ * (Bᵀ * B) * S = (B * S)ᵀ * (B * S) by
      rw [transpose_mul]; simp only [Matrix.mul_assoc]]
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, mulVec, dotProduct, sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1 <;> exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hdiag : ∀ x, A x x = ∑ k, B k x ^ 2 := fun x => by
    rw [hB, Matrix.mul_apply]
    simp only [transpose_apply, sq]
  rw [htr]
  calc ∑ k, ∑ j, (Sᵀ *ᵥ fun x => B k x) j ^ 2 ≤ ∑ k, s ^ 2 * ∑ x ∈ D, B k x ^ 2 :=
        Finset.sum_le_sum fun k _ => hT _
    _ = s ^ 2 * ∑ x ∈ D, A x x := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [hdiag]

/-! ### The normalization of the changed output -/

/-- The quantity `F = Σ_x ‖U_{x·}‖⁴ / (k w_x)` of Lemma 10 [co:source], `w_x = K c_x`. -/
def fourth {κ : Type*} [Fintype κ] (U : Matrix ι κ ℂ) (w : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ x, (∑ j, ‖U x j‖ ^ 2) ^ 2 / (k * w x)

omit [DecidableEq ι] in
/-- `F ≥ 0` for positive weights. -/
private theorem fourth_nonneg {κ : Type*} [Fintype κ] (U : Matrix ι κ ℂ) {w : ι → ℝ}
    (hw : ∀ x, 0 ≤ w x) (k : ℕ) : 0 ≤ fourth U w k :=
  Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg k) (hw x))

/-- Proof of Lemma 10 [co:source], normalization: there is `C(C₁)` such that, if the Gram of
`U` is within `θ ≤ 1/4` of the identity, `‖E‖ ≤ ζ`, `‖E_{x·}‖² ≤ C₁ ζ² w_x`,
`|r - 1| ≤ ζ`, `C ζ ≤ 1/4`, and the Gram of `diag(r)(U + E)` has real entries, then
`V = diag(r)(U + E) N` has Gram `1` for some real `N` with `‖N‖ ≤ 1 + C(θ + ζ)`, and
`F⁺^{1/4} ≤ (1 + C(θ + ζ))(F^{1/4} + C ζ)` with weights `r⁴ w`. -/
theorem source_normalize (C₁ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (U E : Matrix ι κ ℂ) (r w : ι → ℝ) (k : ℕ) (θ ζ : ℝ),
      (∀ x, 0 < w x) → (∀ x, 0 < r x) → Fintype.card κ ≤ k → 0 ≤ θ → θ ≤ 1 / 4 →
      0 ≤ ζ → C * ζ ≤ 1 / 4 →
      (∀ v : κ → ℂ, |(∑ x, ‖(U *ᵥ v) x‖ ^ 2) - ∑ j, ‖v j‖ ^ 2| ≤ θ * ∑ j, ‖v j‖ ^ 2) →
      (∀ v : κ → ℂ, ∑ x, ‖(E *ᵥ v) x‖ ^ 2 ≤ ζ ^ 2 * ∑ j, ‖v j‖ ^ 2) →
      (∀ x, ∑ j, ‖E x j‖ ^ 2 ≤ C₁ * ζ ^ 2 * w x) →
      (∀ x, |r x - 1| ≤ ζ) →
      (∀ i j, (((diagonal (fun x => (r x : ℂ)) * (U + E))ᴴ *
        (diagonal (fun x => (r x : ℂ)) * (U + E))) i j).im = 0) →
      ∃ N : Matrix κ κ ℝ,
        (diagonal (fun x => (r x : ℂ)) * (U + E) * N.map Complex.ofReal)ᴴ *
            (diagonal (fun x => (r x : ℂ)) * (U + E) * N.map Complex.ofReal) = 1 ∧
        (∀ v : κ → ℝ, ∑ j, (N *ᵥ v) j ^ 2 ≤ (1 + C * (θ + ζ)) ^ 2 * ∑ j, v j ^ 2) ∧
        fourth (diagonal (fun x => (r x : ℂ)) * (U + E) * N.map Complex.ofReal)
            (fun x => r x ^ 4 * w x) k ^
            (1 / 4 : ℝ) ≤
          (1 + C * (θ + ζ)) * (fourth U w k ^ (1 / 4 : ℝ) + C * ζ) := by
  open scoped Matrix.Norms.L2Operator in
  set C₂ : ℝ := max C₁ 0 with hC₂def
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  have hC₂r : 0 ≤ C₂ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hC₂ _
  refine ⟨4 + C₂ ^ (1 / 4 : ℝ), by positivity, ?_⟩
  intro ι κ _ _ _ _ U E r w k θ ζ hw hr hk hθ0 hθ hζ0 hCζ hU hE hErow hr1 hre
  set C : ℝ := 4 + C₂ ^ (1 / 4 : ℝ) with hCdef
  have hζ16 : ζ ≤ 1 / 16 := by nlinarith
  set R : Matrix ι ι ℂ := diagonal (fun x => (r x : ℂ)) with hRdef
  set V₀ : Matrix ι κ ℂ := R * (U + E) with hV₀def
  set c : ℝ := 1 - θ - 2 * ζ with hcdef
  have hc58 : 5 / 8 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  -- the lower bound `‖V₀ v‖ ≥ c ‖v‖`
  have hlowA : ∀ v : κ → ℂ, c ^ 2 * ∑ j, ‖v j‖ ^ 2 ≤ ∑ x, ‖(V₀ *ᵥ v) x‖ ^ 2 := by
    intro v
    set a := √(∑ j, ‖v j‖ ^ 2) with hadef
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have ha2 : a ^ 2 = ∑ j, ‖v j‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hUv : (1 - θ) * a ≤ √(∑ x, ‖(U *ᵥ v) x‖ ^ 2) := by
      rw [← Real.sqrt_sq (by nlinarith : 0 ≤ (1 - θ) * a)]
      refine Real.sqrt_le_sqrt ?_
      have h1 := (abs_le.mp (hU v)).1
      rw [← ha2] at h1
      nlinarith [mul_nonneg (mul_nonneg hθ0 (by linarith : (0 : ℝ) ≤ 1 - θ)) (sq_nonneg a)]
    have hEv : √(∑ x, ‖(E *ᵥ v) x‖ ^ 2) ≤ ζ * a := by
      rw [← Real.sqrt_sq (mul_nonneg hζ0 ha0)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, ha2]
      exact hE v
    have hUE : (1 - θ - ζ) * a ≤ √(∑ x, ‖((U + E) *ᵥ v) x‖ ^ 2) := by
      have htri := cx_sqrt_add_le ((U + E) *ᵥ v) (-(E *ᵥ v))
      have h1 : ∀ x, ((U + E) *ᵥ v) x + (-(E *ᵥ v)) x = (U *ᵥ v) x := fun x => by
        simp [add_mulVec]
      have h2 : ∀ x, ‖(-(E *ᵥ v)) x‖ = ‖(E *ᵥ v) x‖ := fun x => by simp
      simp only [h1, h2] at htri
      linarith
    have hR : ∀ y : ι → ℂ, (1 - ζ) ^ 2 * ∑ x, ‖y x‖ ^ 2 ≤ ∑ x, ‖(R *ᵥ y) x‖ ^ 2 := by
      intro y
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hRdef, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr x).le,
        mul_pow]
      have h1 : 1 - ζ ≤ r x := by linarith [(abs_le.mp (hr1 x)).1]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h1 2) (sq_nonneg _)
    rw [hV₀def, ← mulVec_mulVec]
    refine le_trans ?_ (hR _)
    set Y := √(∑ x, ‖((U + E) *ᵥ v) x‖ ^ 2) with hYdef
    have hY2 : Y ^ 2 = ∑ x, ‖((U + E) *ᵥ v) x‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [← ha2, ← hY2]
    have h1 : c * a ≤ (1 - ζ) * Y := by
      nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ ζ * θ + ζ ^ 2) ha0,
        mul_le_mul_of_nonneg_left hUE (by linarith : (0 : ℝ) ≤ 1 - ζ)]
    have hca : 0 ≤ c * a := mul_nonneg hc0.le ha0
    calc c ^ 2 * a ^ 2 = (c * a) ^ 2 := by ring
      _ ≤ ((1 - ζ) * Y) ^ 2 := pow_le_pow_left₀ hca h1 2
      _ = (1 - ζ) ^ 2 * Y ^ 2 := by ring
  -- the Gram matrix is real
  set G : Matrix κ κ ℂ := V₀ᴴ * V₀ with hGdef
  set Gr : Matrix κ κ ℝ := G.map Complex.re with hGrdef
  have hGc : G = Gr.map Complex.ofReal := by
    ext i j
    apply Complex.ext <;> simp [hGrdef, hre i j]
  have hGH : Gᴴ = G := by rw [hGdef, conjTranspose_mul, conjTranspose_conjTranspose]
  have hGrH : Gr.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    rw [transpose_apply, hGrdef, map_apply, map_apply]
    conv_lhs => rw [← hGH]
    simp [conjTranspose_apply]
  have hquad : ∀ u : κ → ℝ, u ⬝ᵥ (Gr *ᵥ u) = ∑ x, ‖(V₀ *ᵥ fun j => (u j : ℂ)) x‖ ^ 2 := by
    intro u
    apply Complex.ofReal_injective
    rw [cx_gram, ← hGdef, hGc]
    simp [dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  obtain ⟨Q, μ, hQ1, hQ2, hGreq, -, hlowμ⟩ := ss_exists hGrH
  have hμ : ∀ i, c ^ 2 ≤ μ i := hlowμ (c ^ 2) fun u => by
    rw [hquad]
    have h := hlowA fun j => (u j : ℂ)
    simpa [Complex.norm_real, sq_abs] using h
  have hμ0 : ∀ i, 0 < μ i := fun i => lt_of_lt_of_le (by positivity) (hμ i)
  -- the normalizer `N = Gr^{-1/2}`
  set d : κ → ℝ := fun i => 1 / √(μ i) with hddef
  set N : Matrix κ κ ℝ := Q * diagonal d * Qᵀ with hNdef
  have hd2 : ∀ i, d i * d i = 1 / μ i := fun i => by
    rw [hddef, div_mul_div_comm, one_mul, Real.mul_self_sqrt (hμ0 i).le]
  have hNGN : Nᵀ * Gr * N = 1 := by
    rw [hNdef, cj_transpose, hGreq, cj_mul hQ1, cj_mul hQ1]
    have h1 : (fun i => d i * μ i * d i) = fun _ => (1 : ℝ) := by
      funext i
      rw [mul_comm (d i) (μ i), mul_assoc, hd2 i, mul_one_div_cancel (hμ0 i).ne']
    rw [h1, diagonal_one, Matrix.mul_one, hQ2]
  set nb : ℝ := 1 / c with hnbdef
  have hnb0 : 0 ≤ nb := by positivity
  have hNreal : ∀ v : κ → ℝ, ∑ j, (N *ᵥ v) j ^ 2 ≤ nb ^ 2 * ∑ j, v j ^ 2 := by
    intro v
    rw [ss_sum_sq_mulVec, hNdef, cj_transpose, cj_mul hQ1]
    refine cj_quad_le hQ2 (fun i => ?_) v
    rw [hd2, hnbdef, div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (hμ i)
  clear_value N
  have hnbC : nb ≤ 1 + C * (θ + ζ) := by
    have h1 : nb ≤ 1 + 4 * (θ + ζ) := by
      rw [hnbdef, div_le_iff₀ hc0]
      nlinarith [mul_nonneg hθ0 (by linarith : (0 : ℝ) ≤ 1 / 4 - θ),
        mul_nonneg hθ0 (by linarith : (0 : ℝ) ≤ 1 / 16 - ζ),
        mul_nonneg hζ0 (by linarith : (0 : ℝ) ≤ 1 / 16 - ζ)]
    have h2 : 4 * (θ + ζ) ≤ C * (θ + ζ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  refine ⟨N, ?_, ?_, ?_⟩
  · -- the new Gram is `1`
    calc (R * (U + E) * N.map Complex.ofReal)ᴴ * (R * (U + E) * N.map Complex.ofReal)
        = (N.map Complex.ofReal)ᴴ * G * N.map Complex.ofReal := by
          rw [conjTranspose_mul, hGdef, hV₀def]
          simp only [Matrix.mul_assoc]
      _ = (Nᵀ * Gr * N).map Complex.ofReal := by
          rw [hGc, cx_conjTranspose_map, cx_map_mul, cx_map_mul]
      _ = 1 := by rw [hNGN, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  · intro v
    refine (hNreal v).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ =>
      sq_nonneg _))
    exact pow_le_pow_left₀ hnb0 hnbC 2
  · -- the fourth-power bound
    have hNop : ‖N.map Complex.ofReal‖ ≤ nb :=
      cx_opNorm_le hnb0 fun v => cx_of_real hNreal v
    set a : ι → ℝ := fun x => √(∑ j, ‖U x j‖ ^ 2) with hadef
    set b : ι → ℝ := fun x => √(∑ j, ‖E x j‖ ^ 2) with hbdef
    have ha0 : ∀ x, 0 ≤ a x := fun x => Real.sqrt_nonneg _
    have hb0 : ∀ x, 0 ≤ b x := fun x => Real.sqrt_nonneg _
    have ha2 : ∀ x, a x ^ 2 = ∑ j, ‖U x j‖ ^ 2 := fun x =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hb2 : ∀ x, b x ^ 2 = ∑ j, ‖E x j‖ ^ 2 := fun x =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    set t : ι → ℝ := fun x => ((k : ℝ) * w x)⁻¹ with htdef
    have ht0 : ∀ x, 0 ≤ t x := fun x =>
      inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg k) (hw x).le)
    -- rows of the new output
    have hrow : ∀ x, ∑ j, ‖(R * (U + E) * N.map Complex.ofReal) x j‖ ^ 2 ≤
        nb ^ 2 * (r x ^ 2 * (a x + b x) ^ 2) := by
      intro x
      rw [cx_row, conjTranspose_mul, ← mulVec_mulVec]
      refine (cx_sum_le _ _).trans ?_
      rw [l2_opNorm_conjTranspose, ← cx_row]
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hNop 2) ?_
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      have h1 : ∀ j, (R * (U + E)) x j = (r x : ℂ) * (U x j + E x j) := fun j => by
        rw [hRdef, diagonal_mul, Matrix.add_apply]
      simp only [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr x).le, mul_pow,
        ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h2 := cx_sqrt_add_le (fun j => U x j) (fun j => E x j)
      have h3 : 0 ≤ ∑ j, ‖U x j + E x j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [← Real.sq_sqrt h3]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    -- the fourth power of the new output
    have hF : fourth (R * (U + E) * N.map Complex.ofReal) (fun x => r x ^ 4 * w x) k ≤
        nb ^ 4 * ∑ x, (a x + b x) ^ 4 * t x := by
      rw [fourth, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hr4 : r x ^ 4 ≠ 0 := pow_ne_zero _ (hr x).ne'
      have h0 : 0 ≤ ∑ j, ‖(R * (U + E) * N.map Complex.ofReal) x j‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc (∑ j, ‖(R * (U + E) * N.map Complex.ofReal) x j‖ ^ 2) ^ 2 /
            (k * (r x ^ 4 * w x))
          ≤ (nb ^ 2 * (r x ^ 2 * (a x + b x) ^ 2)) ^ 2 / (k * (r x ^ 4 * w x)) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 (hrow x) 2)
              (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (by positivity) (hw x).le))
        _ = r x ^ 4 * (nb ^ 4 * (a x + b x) ^ 4) / (r x ^ 4 * (k * w x)) := by ring_nf
        _ = nb ^ 4 * ((a x + b x) ^ 4 * t x) := by
            rw [mul_div_mul_left _ _ hr4, htdef, div_eq_mul_inv]
            ring
    have hFU : fourth U w k = ∑ x, a x ^ 4 * t x := by
      rw [fourth]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← ha2, htdef, div_eq_mul_inv]
      ring
    -- the fourth power of `E`
    have hFE : ∑ x, b x ^ 4 * t x ≤ C₂ * ζ ^ 4 := by
      have hrowE : ∀ x, b x ^ 2 ≤ C₂ * ζ ^ 2 * w x := fun x => by
        rw [hb2]
        refine (hErow x).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (sq_nonneg _)) (hw x).le
      have h1 : ∀ x, b x ^ 4 * t x ≤ C₂ * ζ ^ 2 / k * b x ^ 2 := fun x => by
        have hw0 : w x ≠ 0 := (hw x).ne'
        calc b x ^ 4 * t x = (b x ^ 2 * b x ^ 2) / (k * w x) := by
              rw [htdef, div_eq_mul_inv]; ring
          _ ≤ (b x ^ 2 * (C₂ * ζ ^ 2 * w x)) / (k * w x) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hrowE x) (sq_nonneg _))
                (mul_nonneg (Nat.cast_nonneg k) (hw x).le)
          _ = (b x ^ 2 * (C₂ * ζ ^ 2)) / k := by
              rw [← mul_assoc, mul_div_mul_right _ _ hw0]
          _ = C₂ * ζ ^ 2 / k * b x ^ 2 := by ring
      have hHS : ∑ x, b x ^ 2 ≤ Fintype.card κ * ζ ^ 2 := by
        simp only [hb2]
        exact cx_hs_le hE
      calc ∑ x, b x ^ 4 * t x ≤ ∑ x, C₂ * ζ ^ 2 / k * b x ^ 2 := Finset.sum_le_sum fun x _ => h1 x
        _ = C₂ * ζ ^ 2 / k * ∑ x, b x ^ 2 := by rw [Finset.mul_sum]
        _ ≤ C₂ * ζ ^ 2 / k * (Fintype.card κ * ζ ^ 2) :=
            mul_le_mul_of_nonneg_left hHS (div_nonneg (by positivity) (Nat.cast_nonneg k))
        _ ≤ C₂ * ζ ^ 4 := by
            rcases Nat.eq_zero_or_pos k with h0 | hpos
            · rw [h0, Nat.cast_zero, div_zero, zero_mul]
              positivity
            · have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hpos
              have hcard : (Fintype.card κ : ℝ) ≤ k := Nat.cast_le.mpr hk
              rw [div_mul_eq_mul_div, div_le_iff₀ hkR]
              have : 0 ≤ C₂ * ζ ^ 2 * ζ ^ 2 := by positivity
              nlinarith
    have hS0 : 0 ≤ ∑ x, (a x + b x) ^ 4 * t x :=
      Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (ht0 x)
    have hFE0 : 0 ≤ ∑ x, b x ^ 4 * t x :=
      Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (ht0 x)
    have hFEr : (∑ x, b x ^ 4 * t x) ^ (1 / 4 : ℝ) ≤ C * ζ := by
      calc (∑ x, b x ^ 4 * t x) ^ (1 / 4 : ℝ) ≤ (C₂ * ζ ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hFE0 hFE (by norm_num)
        _ = C₂ ^ (1 / 4 : ℝ) * ζ := by
            rw [Real.mul_rpow hC₂ (by positivity), rpow_four hζ0]
        _ ≤ C * ζ := mul_le_mul_of_nonneg_right (by linarith) hζ0
    have hnew0 : 0 ≤ fourth (R * (U + E) * N.map Complex.ofReal) (fun x => r x ^ 4 * w x) k :=
      fourth_nonneg _ (fun x => mul_nonneg (by positivity) (hw x).le) k
    calc fourth (R * (U + E) * N.map Complex.ofReal) (fun x => r x ^ 4 * w x) k ^ (1 / 4 : ℝ)
        ≤ (nb ^ 4 * ∑ x, (a x + b x) ^ 4 * t x) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hnew0 hF (by norm_num)
      _ = nb * (∑ x, (a x + b x) ^ 4 * t x) ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by positivity) hS0, rpow_four hnb0]
      _ ≤ nb * ((∑ x, a x ^ 4 * t x) ^ (1 / 4 : ℝ) + (∑ x, b x ^ 4 * t x) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mink_four a b t ha0 hb0 ht0) hnb0
      _ ≤ (1 + C * (θ + ζ)) * (fourth U w k ^ (1 / 4 : ℝ) + C * ζ) := by
          rw [← hFU]
          refine mul_le_mul hnbC (by linarith) ?_ (by linarith)
          exact add_nonneg (Real.rpow_nonneg (fourth_nonneg U (fun x => (hw x).le) k) _)
            (Real.rpow_nonneg hFE0 _)

/-! ### Lemma 10 -/

/-- Lemma 10 [co:source]: there is `C(C₇)` such that for `B' = R⁻¹ S` with
`Tr(B'ᵀ 𝔥 B') ≤ T₀`, Gram of `U = C B'` within `θ ≤ 1/4` of `1`, at most `k` columns, and a
threshold `τ`, there is a restriction `P` (orthonormal columns, codimension `≤ T₀/τ`), chosen
before the change, such that for every `F` with `‖F‖ ≤ ε` and every `r` with
`|r - 1| ≤ ε√τ` for which the Gram of `diag(r)(C + 𝔥^{1/2} F 𝔥^{1/2}) B'` has real entries
(`U⁺*U⁺ = Sᵀ (Im G⁺) S`), the new output `diag(r)(C + 𝔥^{1/2} F 𝔥^{1/2}) B' P N` has Gram `1`
for some real `N`, so that `S⁺ = S P N` is real, with `‖P N‖ ≤ 1 + C(θ + ε√τ)` and
(15.18) [co:sourceout] for `F⁺` with weights `r⁴ w`. -/
theorem source (C₇ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (L : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (w : ι → ℝ) (k : ℕ) (θ T₀ τ ε : ℝ),
      L.IsSymm → (∀ x, 0 < w x) → (∀ x, dpow 1.02 L x x ≤ C₇ * w x) → 0 < τ →
      (Bᵀ * dpow 1.02 L * B).trace ≤ T₀ → 0 ≤ θ → θ ≤ 1 / 4 → Fintype.card κ ≤ k →
      (∀ v : κ → ℂ, |(∑ x, ‖((resolvent L * B.map Complex.ofReal) *ᵥ v) x‖ ^ 2) - ∑ j, ‖v j‖ ^ 2| ≤
        θ * ∑ j, ‖v j‖ ^ 2) →
      0 ≤ ε → C * (ε * Real.sqrt τ) ≤ 1 / 4 →
      ∃ (m : ℕ) (P : Matrix κ (Fin m) ℝ), Pᵀ * P = 1 ∧ τ * (Fintype.card κ - m : ℝ) ≤ T₀ ∧
        ∀ (F : Matrix ι ι ℂ) (r : ι → ℝ),
          (∀ f : ι → ℂ, ∑ x, ‖(F *ᵥ f) x‖ ^ 2 ≤ ε ^ 2 * ∑ x, ‖f x‖ ^ 2) →
          (∀ x, 0 < r x) → (∀ x, |r x - 1| ≤ ε * Real.sqrt τ) →
          (∀ i j, (((diagonal (fun x => (r x : ℂ)) *
              (resolvent L +
                (dpow 0.51 L).map Complex.ofReal * F * (dpow 0.51 L).map Complex.ofReal) *
              B.map Complex.ofReal)ᴴ *
            (diagonal (fun x => (r x : ℂ)) *
              (resolvent L +
                (dpow 0.51 L).map Complex.ofReal * F * (dpow 0.51 L).map Complex.ofReal) *
              B.map Complex.ofReal)) i j).im = 0) →
          ∃ N : Matrix (Fin m) (Fin m) ℝ,
            let V := diagonal (fun x => (r x : ℂ)) *
              (resolvent L +
                (dpow 0.51 L).map Complex.ofReal * F * (dpow 0.51 L).map Complex.ofReal) *
              B.map Complex.ofReal * P.map Complex.ofReal * N.map Complex.ofReal
            Vᴴ * V = 1 ∧
            (∀ v : Fin m → ℝ, ∑ j, ((P * N) *ᵥ v) j ^ 2 ≤
              (1 + C * (θ + ε * Real.sqrt τ)) ^ 2 * ∑ j, v j ^ 2) ∧
            fourth V (fun x => r x ^ 4 * w x) k ^ (1 / 4 : ℝ) ≤
              (1 + C * (θ + ε * Real.sqrt τ)) *
                (fourth (resolvent L * B.map Complex.ofReal) w k ^ (1 / 4 : ℝ) +
                  C * (ε * Real.sqrt τ)) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨C, hC, hnorm⟩ := source_normalize C₇
  refine ⟨C, hC, ?_⟩
  intro ι κ _ _ _ _ L B w k θ T₀ τ ε hL hw h𝔥 hτ hT₀ hθ0 hθ hk hU hε0 hCε
  -- the powers `|C|^p` in an eigenbasis of `L`
  have hLH : L.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hL
  obtain ⟨QL, l, hQL1, hQL2, -, hcfcL, -⟩ := ss_exists hLH
  have hdp : ∀ p : ℝ, dpow p L = QL * diagonal (fun i => (1 + l i ^ 2) ^ (-p / 2)) * QLᵀ :=
    fun p => hcfcL _
  set H : Matrix ι ι ℝ := dpow 0.51 L with hHdef
  have hHt : Hᵀ = H := by rw [hHdef, hdp, cj_transpose]
  have hHH : H * H = dpow 1.02 L := by
    have h1 : (fun i => (1 + l i ^ 2) ^ (-(0.51 : ℝ) / 2) * (1 + l i ^ 2) ^ (-(0.51 : ℝ) / 2)) =
        fun i => (1 + l i ^ 2) ^ (-(1.02 : ℝ) / 2) := by
      funext i
      rw [← Real.rpow_add (by positivity)]
      norm_num
    rw [hHdef, hdp, hdp, cj_mul hQL1, h1]
  have hHn : ∀ u : ι → ℝ, ∑ x, (H *ᵥ u) x ^ 2 ≤ 1 * ∑ x, u x ^ 2 := by
    intro u
    rw [ss_sum_sq_mulVec, hHt, hHH, hdp]
    exact cj_quad_le hQL2 (fun i => Real.rpow_le_one_of_one_le_of_nonpos
      (by nlinarith [sq_nonneg (l i)]) (by norm_num)) u
  -- the matrix `A = B'ᵀ 𝔥 B'` and its spectral restriction
  set A : Matrix κ κ ℝ := Bᵀ * dpow 1.02 L * B with hAdef
  have hA_HB : (H * B)ᵀ * (H * B) = A := by
    rw [hAdef, transpose_mul, hHt, ← hHH]
    simp only [Matrix.mul_assoc]
  have hAH : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← hA_HB, transpose_mul,
      transpose_transpose]
  obtain ⟨Q, ev, hQ1, hQ2, hAeq, -, hlowA⟩ := ss_exists hAH
  have hev : ∀ i, 0 ≤ ev i := hlowA 0 fun u => by
    rw [← hA_HB, ← ss_sum_sq_mulVec, zero_mul]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  set m : ℕ := Fintype.card {i // ev i ≤ τ} with hmdef
  set e : {i // ev i ≤ τ} ≃ Fin m := Fintype.equivFin _ with hedef
  obtain ⟨J, hJdef⟩ : ∃ J : Matrix κ (Fin m) ℝ,
      J = of fun i l => if i = (e.symm l).val then 1 else 0 := ⟨_, rfl⟩
  have hJJ : Jᵀ * J = 1 := by
    ext l l'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [hJdef, transpose_apply, of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    by_cases h : l = l'
    · simp [h]
    · have h' : (e.symm l).val ≠ (e.symm l').val := fun h2 =>
        h (e.symm.injective (Subtype.val_injective h2))
      simp [h, h'.symm]
  have hJv : ∀ (v : Fin m → ℝ) (i : κ), ¬ ev i ≤ τ → (J *ᵥ v) i = 0 := by
    intro v i hi
    simp only [hJdef, mulVec, dotProduct, of_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    have : i ≠ (e.symm l).val := fun h => hi (h ▸ (e.symm l).property)
    simp [this]
  set P : Matrix κ (Fin m) ℝ := Q * J with hPdef
  have hPP : Pᵀ * P = 1 := by
    rw [hPdef, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ1, Matrix.one_mul, hJJ]
  have hPreal : ∀ u : Fin m → ℝ, ∑ j, (P *ᵥ u) j ^ 2 = ∑ j, u j ^ 2 := by
    intro u
    rw [ss_sum_sq_mulVec, hPP, one_mulVec]
    simp only [dotProduct, sq]
  have hHBP : ∀ v : Fin m → ℝ, ∑ x, ((H * B * P) *ᵥ v) x ^ 2 ≤ τ * ∑ j, v j ^ 2 := by
    intro v
    have h1 : (H * B * P)ᵀ * (H * B * P) = Jᵀ * diagonal ev * J := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (H * B)ᵀ, hA_HB, hAeq, hPdef,
        transpose_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qᵀ Q, hQ1, Matrix.one_mul, ← Matrix.mul_assoc Qᵀ Q, hQ1,
        Matrix.one_mul]
    rw [ss_sum_sq_mulVec, h1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, transpose_transpose]
    have h2 : ∑ i, (J *ᵥ v) i ^ 2 = ∑ j, v j ^ 2 := by
      rw [ss_sum_sq_mulVec, hJJ, one_mulVec]
      simp only [dotProduct, sq]
    rw [← h2, Finset.mul_sum]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : ev i ≤ τ
    · nlinarith [sq_nonneg ((J *ᵥ v) i)]
    · rw [hJv v i hi]
      simp
  have hm : m ≤ Fintype.card κ := Fintype.card_subtype_le _
  have hcod : τ * (Fintype.card κ - m : ℝ) ≤ T₀ := by
    have h1 : (Fintype.card κ - m : ℝ) = Fintype.card {i // ¬ ev i ≤ τ} := by
      rw [Fintype.card_subtype_compl, Nat.cast_sub hm]
    rw [h1, Fintype.card_subtype]
    have h2 := Finset.card_nsmul_le_sum (Finset.univ.filter fun i => ¬ ev i ≤ τ) ev τ
      (fun i hi => (not_le.mp (Finset.mem_filter.mp hi).2).le)
    rw [nsmul_eq_mul] at h2
    rw [mul_comm]
    refine h2.trans (le_trans ?_ hT₀)
    rw [hAeq, cj_trace hQ1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hev i
  refine ⟨m, P, hPP, hcod, ?_⟩
  intro F r hF hr hr1 hre
  set ζ : ℝ := ε * Real.sqrt τ with hζdef
  have hζ0 : 0 ≤ ζ := mul_nonneg hε0 (Real.sqrt_nonneg _)
  have hζ2 : ζ ^ 2 = ε ^ 2 * τ := by rw [hζdef, mul_pow, Real.sq_sqrt hτ.le]
  set Hc : Matrix ι ι ℂ := H.map Complex.ofReal with hHcdef
  set Bc : Matrix ι κ ℂ := B.map Complex.ofReal with hBcdef
  set Pc : Matrix κ (Fin m) ℂ := P.map Complex.ofReal with hPcdef
  set X : Matrix ι (Fin m) ℂ := (H * B * P).map Complex.ofReal with hXdef
  have hX : X = Hc * Bc * Pc := by rw [hXdef, cx_map_mul, cx_map_mul]
  set U₀ : Matrix ι κ ℂ := resolvent L * Bc with hU₀def
  set U' : Matrix ι (Fin m) ℂ := U₀ * Pc with hU'def
  set E' : Matrix ι (Fin m) ℂ := Hc * F * X with hE'def
  have hPc : Pcᴴ * Pc = 1 := by
    rw [hPcdef, cx_conjTranspose_map, ← cx_map_mul, hPP,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  -- the hypotheses of the normalization
  have hU' : ∀ v : Fin m → ℂ,
      |(∑ x, ‖(U' *ᵥ v) x‖ ^ 2) - ∑ j, ‖v j‖ ^ 2| ≤ θ * ∑ j, ‖v j‖ ^ 2 := by
    intro v
    rw [hU'def, ← mulVec_mulVec, ← cx_isometry hPc v]
    exact hU _
  have hXq : ∀ v : Fin m → ℂ, ∑ x, ‖(X *ᵥ v) x‖ ^ 2 ≤ τ * ∑ j, ‖v j‖ ^ 2 :=
    fun v => cx_of_real hHBP v
  have hE' : ∀ v : Fin m → ℂ, ∑ x, ‖(E' *ᵥ v) x‖ ^ 2 ≤ ζ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
    intro v
    rw [hE'def, ← mulVec_mulVec, ← mulVec_mulVec]
    calc ∑ x, ‖(Hc *ᵥ (F *ᵥ (X *ᵥ v))) x‖ ^ 2 ≤ 1 * ∑ x, ‖(F *ᵥ (X *ᵥ v)) x‖ ^ 2 :=
          cx_of_real hHn _
      _ ≤ 1 * (ε ^ 2 * ∑ x, ‖(X *ᵥ v) x‖ ^ 2) := by gcongr; exact hF _
      _ ≤ 1 * (ε ^ 2 * (τ * ∑ j, ‖v j‖ ^ 2)) := by gcongr; exact hXq v
      _ = ζ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by rw [hζ2]; ring
  have hErow : ∀ x, ∑ j, ‖E' x j‖ ^ 2 ≤ C₇ * ζ ^ 2 * w x := by
    intro x
    have hXn : ‖X‖ ≤ Real.sqrt τ :=
      cx_opNorm_le (Real.sqrt_nonneg _) fun v => by rw [Real.sq_sqrt hτ.le]; exact hXq v
    have hFn : ‖F‖ ≤ ε := cx_opNorm_le hε0 hF
    have hHc : ∑ j, ‖(Hcᴴ *ᵥ Pi.single x 1) j‖ ^ 2 = dpow 1.02 L x x := by
      rw [← cx_row, ← hHH, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : H j x = H x j := by
        conv_lhs => rw [← hHt]
        rfl
      rw [hHcdef, map_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, h1, sq]
    rw [cx_row, hE'def, conjTranspose_mul, conjTranspose_mul, ← mulVec_mulVec,
      ← mulVec_mulVec]
    calc ∑ j, ‖(Xᴴ *ᵥ (Fᴴ *ᵥ (Hcᴴ *ᵥ Pi.single x 1))) j‖ ^ 2
        ≤ ‖Xᴴ‖ ^ 2 * ∑ j, ‖(Fᴴ *ᵥ (Hcᴴ *ᵥ Pi.single x 1)) j‖ ^ 2 := cx_sum_le _ _
      _ ≤ ‖Xᴴ‖ ^ 2 * (‖Fᴴ‖ ^ 2 * ∑ j, ‖(Hcᴴ *ᵥ Pi.single x 1) j‖ ^ 2) := by
          gcongr
          exact cx_sum_le _ _
      _ ≤ τ * (ε ^ 2 * dpow 1.02 L x x) := by
          rw [l2_opNorm_conjTranspose, l2_opNorm_conjTranspose, hHc]
          have h0 : 0 ≤ dpow 1.02 L x x := by
            rw [← hHc]
            exact Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h1 : ‖X‖ ^ 2 ≤ τ := by
            rw [← Real.sq_sqrt hτ.le]
            exact pow_le_pow_left₀ (norm_nonneg _) hXn 2
          have h2 : ‖F‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hFn 2
          gcongr
      _ ≤ τ * (ε ^ 2 * (C₇ * w x)) := by gcongr; exact h𝔥 x
      _ = C₇ * ζ ^ 2 * w x := by rw [hζ2]; ring
  -- the new output before the normalization
  set V₀ : Matrix ι κ ℂ := diagonal (fun x => (r x : ℂ)) * (resolvent L + Hc * F * Hc) * Bc
    with hV₀def
  have hV₀P : diagonal (fun x => (r x : ℂ)) * (U' + E') = V₀ * Pc := by
    rw [hV₀def, hU'def, hE'def, hU₀def, hX]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hre' : ∀ i j, (((diagonal (fun x => (r x : ℂ)) * (U' + E'))ᴴ *
      (diagonal (fun x => (r x : ℂ)) * (U' + E'))) i j).im = 0 := by
    have hG : V₀ᴴ * V₀ = ((V₀ᴴ * V₀).map Complex.re).map Complex.ofReal := by
      ext i j
      apply Complex.ext <;> simp [hre i j]
    intro i j
    rw [hV₀P, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V₀ᴴ, hG, hPcdef,
      cx_conjTranspose_map, ← cx_map_mul, ← cx_map_mul, map_apply, Complex.ofReal_im]
  have hcard : Fintype.card (Fin m) ≤ k := by
    rw [Fintype.card_fin]
    exact hm.trans hk
  obtain ⟨N, hN1, hN2, hN3⟩ := hnorm U' E' r w k θ ζ hw hr hcard hθ0 hθ hζ0 hCε hU' hE' hErow
    hr1 hre'
  refine ⟨N, ?_⟩
  intro V
  have hV : V = diagonal (fun x => (r x : ℂ)) * (U' + E') * N.map Complex.ofReal := by
    rw [hV₀P]
  have hC0 : 0 ≤ 1 + C * (θ + ζ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hV]
    exact hN1
  · intro v
    rw [← mulVec_mulVec, hPreal]
    exact hN2 v
  · rw [hV]
    refine hN3.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC0)
    refine Real.rpow_le_rpow (fourth_nonneg _ (fun x => (hw x).le) k) ?_ (by norm_num)
    have hPn : ‖Pc‖ ≤ 1 := cx_opNorm_le zero_le_one fun v => by
      rw [cx_isometry hPc, one_pow, one_mul]
    refine Finset.sum_le_sum fun x _ => div_le_div_of_nonneg_right ?_
      (mul_nonneg (Nat.cast_nonneg k) (hw x).le)
    refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ 2
    rw [hU'def, cx_row, cx_row U₀, conjTranspose_mul, ← mulVec_mulVec]
    refine (cx_sum_le _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    calc ‖Pc‖ ^ 2 * ∑ j, ‖(U₀ᴴ *ᵥ Pi.single x 1) j‖ ^ 2
        ≤ 1 ^ 2 * ∑ j, ‖(U₀ᴴ *ᵥ Pi.single x 1) j‖ ^ 2 := by gcongr
      _ = _ := by rw [one_pow, one_mul]

end Anderson2D.CommonJump
