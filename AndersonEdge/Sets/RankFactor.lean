module

public import AndersonEdge.Sets.RankCount

/-!
# The factor form and the norm of the removed part (§18.4 [sec:compressions], §32.3)
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Evol Anderson2D.CommonJump Anderson2D.Stage
open Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

/-- A retained part of the spectrum of `S_I = V^{1/2}[a]V^{1/2}`: orthonormal eigenvectors `U₀`
with eigenvalues `λ₀` outside `[−t₀, t₀]` (§18.4 [sec:compressions]). -/
def RankRetained {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (V : Matrix ι ι ℝ) (a : ι → ℝ)
    (t₀ : ℝ) (U₀ : Matrix ι (Fin r) ℝ) (lam : Fin r → ℝ) : Prop :=
  U₀ᵀ * U₀ = 1 ∧ scaled V a * U₀ = U₀ * diagonal lam ∧ ∀ k, t₀ < |lam k|

/-- The factor `W = a V^{1/2}U₀|Λ₀|^{−1/2}`, `a` diagonal, of (32.3) [eq:L8]. -/
def retFactor {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (V : Matrix ι ι ℝ) (a : ι → ℝ)
    (U₀ : Matrix ι (Fin r) ℝ) (lam : Fin r → ℝ) : Matrix ι (Fin r) ℝ :=
  diagonal a * cfc Real.sqrt V * U₀ * diagonal fun k => (Real.sqrt |lam k|)⁻¹

/-! ### Functions of a real symmetric matrix -/

section LinAlg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every function is continuous on the finite spectrum of a matrix. -/
private theorem rankFactor_cont {𝕜 : Type*} [RCLike 𝕜] (A : Matrix ι ι 𝕜) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) :=
  (Matrix.finite_real_spectrum (A := A)).continuousOn f

/-- A function of a real matrix is symmetric. -/
private theorem rankFactor_symm (f : ℝ → ℝ) (M : Matrix ι ι ℝ) : (cfc f M)ᵀ = cfc f M := by
  have h : IsSelfAdjoint (cfc f M) := cfc_predicate f M
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact h.star_eq

/-- The spectrum of a positive semidefinite real matrix is nonnegative. -/
private theorem rankFactor_spec_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∀ t ∈ spectrum ℝ A, 0 ≤ t := fun t ht => by
  open scoped MatrixOrder in
  exact spectrum_nonneg_of_nonneg hA.nonneg ht

/-- The square root and the inverse square root on the range of a positive semidefinite `V`:
`V^{1/2}V^{1/2} = V`, `V V^{−1/2} = V^{1/2}`, and `P = V^{1/2}V^{−1/2}` is a symmetric idempotent
with `VP = V`. -/
private theorem rankFactor_metric {V : Matrix ι ι ℝ} (hV : V.PosSemidef) :
    let A := cfc Real.sqrt V
    let W := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V
    A * A = V ∧ V * W = A ∧ W * A = A * W ∧ (A * W) * (A * W) = A * W ∧ V * (A * W) = V := by
  intro A W
  have hs : IsSelfAdjoint V := hV.isHermitian
  have hsp := rankFactor_spec_nonneg hV
  have hc := rankFactor_cont V
  have hAA : A * A = V := by
    rw [← cfc_mul _ _ V (hc _) (hc _)]
    conv_rhs => rw [← cfc_id' ℝ V hs]
    exact cfc_congr fun t ht => Real.mul_self_sqrt (hsp t ht)
  have hAWA : A * W * A = A := by
    rw [← cfc_mul _ _ V (hc _) (hc _), ← cfc_mul _ _ V (hc _) (hc _)]
    exact cfc_congr fun t _ => mul_inv_mul_cancel _
  have hWA : W * A = A * W := (cfc_commute_cfc _ _ V).eq
  refine ⟨hAA, ?_, hWA, ?_, ?_⟩
  · rw [← hAA, Matrix.mul_assoc, ← hWA, ← Matrix.mul_assoc, hAWA]
  · rw [← Matrix.mul_assoc, hAWA]
  · rw [← hAA, ← hWA, Matrix.mul_assoc, ← Matrix.mul_assoc A W A, hAWA]

/-- If the kernel of `V` vanishes on the support of `a`, the projection `V^{1/2}V^{−1/2}` fixes
the diagonal matrix of `a` on both sides. -/
private theorem rankFactor_proj {V : Matrix ι ι ℝ} (hV : V.PosSemidef) {a : ι → ℝ}
    (hker : ∀ w : ι → ℝ, V *ᵥ w = 0 → ∀ x, a x ≠ 0 → w x = 0) :
    diagonal a * (cfc Real.sqrt V * cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V) = diagonal a ∧
      cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V * cfc Real.sqrt V * diagonal a = diagonal a := by
  obtain ⟨-, -, -, -, hVP⟩ := rankFactor_metric hV
  set A := cfc Real.sqrt V with hA
  set W := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V with hW
  have haP : diagonal a * (A * W) = diagonal a := by
    ext x z
    rw [diagonal_mul]
    have h1 := hker ((1 - A * W) *ᵥ Pi.single z 1) (by
      rw [mulVec_mulVec, Matrix.mul_sub, hVP, Matrix.mul_one, sub_self, zero_mulVec]) x
    rw [mulVec_single_one, col_apply, Matrix.sub_apply, Matrix.one_apply] at h1
    by_cases hg : a x = 0
    · by_cases hxz : x = z
      · subst hxz; simp [hg]
      · simp [hg, diagonal_apply_ne _ hxz]
    · have h2 := h1 hg
      by_cases hxz : x = z
      · subst hxz
        rw [ite_eq_left rfl] at h2
        rw [diagonal_apply_eq, show (A * W) x x = 1 by linarith, mul_one]
      · rw [ite_eq_right hxz] at h2
        rw [diagonal_apply_ne _ hxz, show (A * W) x z = 0 by linarith, mul_zero]
  refine ⟨haP, ?_⟩
  have := congrArg transpose haP
  rwa [transpose_mul, transpose_mul, diagonal_transpose, hA, hW, rankFactor_symm,
    rankFactor_symm] at this

omit [Fintype ι] [DecidableEq ι] in
/-- `R sgn(Λ)Rᵗ = MΛ^{−1}Mᵗ` for `R = M|Λ|^{−1/2}`. -/
private theorem rankFactor_sandwich {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℝ)
    (lam : κ → ℝ) (h : ∀ k, lam k ≠ 0) :
    (M * diagonal fun k => (Real.sqrt |lam k|)⁻¹) *
        diagonal (fun k => SignType.sign (lam k) : κ → ℝ) *
        (M * diagonal fun k => (Real.sqrt |lam k|)⁻¹)ᵀ =
      M * diagonal (fun k => (lam k)⁻¹) * Mᵀ := by
  have e : (diagonal fun k => (Real.sqrt |lam k|)⁻¹) *
      diagonal (fun k => SignType.sign (lam k) : κ → ℝ) *
      (diagonal fun k => (Real.sqrt |lam k|)⁻¹) = diagonal fun k => (lam k)⁻¹ := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext k
    have h1 : Real.sqrt |lam k| * Real.sqrt |lam k| = |lam k| :=
      Real.mul_self_sqrt (abs_nonneg _)
    have h2 : Real.sqrt |lam k| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 (h k))).ne'
    have h3 := self_mul_sign (lam k)
    have h4 := h k
    field_simp
    rw [sq, h1]
    exact (mul_comm _ _).trans h3
  rw [transpose_mul, diagonal_transpose, ← e]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- The squared norm of `Mv` as a quadratic form. -/
private theorem rankFactor_normSq {κ : Type*} [Fintype κ] (M : Matrix κ ι ℝ) (v : ι → ℝ) :
    ∑ x, (M *ᵥ v) x ^ 2 = v ⬝ᵥ ((Mᵀ * M) *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

/-- `‖V^{1/2}w‖² = w·Vw`. -/
private theorem rankFactor_normSq_sqrt {V : Matrix ι ι ℝ} (hV : V.PosSemidef) (w : ι → ℝ) :
    ∑ x, (cfc Real.sqrt V *ᵥ w) x ^ 2 = w ⬝ᵥ (V *ᵥ w) := by
  rw [rankFactor_normSq, rankFactor_symm, (rankFactor_metric hV).1]

/-- The diagonal of a function of a real matrix is monotone in the function. -/
private theorem rankFactor_diag_mono (A : Matrix ι ι ℝ) {f g : ℝ → ℝ}
    (h : ∀ t ∈ spectrum ℝ A, f t ≤ g t) (x : ι) : cfc f A x x ≤ cfc g A x x := by
  have h1 : (cfc g A - cfc f A).PosSemidef := by
    open scoped MatrixOrder in
    exact Matrix.le_iff.1 (cfc_mono h (rankFactor_cont A f) (rankFactor_cont A g))
  have h2 := h1.diag_nonneg (i := x)
  rw [Matrix.sub_apply] at h2
  linarith

/-- A nonnegative function of a real matrix is positive semidefinite. -/
private theorem rankFactor_cfc_psd (A : Matrix ι ι ℝ) {f : ℝ → ℝ}
    (h : ∀ t ∈ spectrum ℝ A, 0 ≤ f t) : (cfc f A).PosSemidef := by
  open scoped MatrixOrder in
  have h1 : (cfc f A - cfc (fun _ : ℝ => (0 : ℝ)) A).PosSemidef :=
    Matrix.le_iff.1 (cfc_mono h (rankFactor_cont A _) (rankFactor_cont A f))
  rwa [cfc_const_zero, sub_zero] at h1

omit [Fintype ι] [DecidableEq ι] in
/-- The entries of a positive semidefinite matrix are bounded by its diagonal. -/
private theorem rankFactor_entry [Finite ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x z : ι) :
    M x z ^ 2 ≤ M x x * M z z := by
  classical
  cases nonempty_fintype ι
  have hAA := (rankFactor_metric hM).1
  have hAt : (cfc Real.sqrt M)ᵀ = cfc Real.sqrt M := rankFactor_symm _ _
  set A := cfc Real.sqrt M
  have hA : ∀ i j, A j i = A i j := fun i j => by
    have := congrFun (congrFun hAt i) j
    rwa [transpose_apply] at this
  have h : ∀ i j, M i j = ∑ k, A i k * A j k := fun i j => by
    rw [← hAA, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hA j k]
  rw [h x z, h x x, h z z]
  simp only [← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- A row of squares of `f(A)` is the diagonal entry of `f(A)²`. -/
private theorem rankFactor_row (A : Matrix ι ι ℝ) (f : ℝ → ℝ) (x : ι) :
    ∑ z, cfc f A x z ^ 2 = cfc (fun t => f t * f t) A x x := by
  rw [cfc_mul f f A (rankFactor_cont A f) (rankFactor_cont A f), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h := congrFun (congrFun (rankFactor_symm f A) x) z
  rw [transpose_apply] at h
  rw [h, sq]

/-! ### The compression inequality -/

/-- Real functional calculus commutes with the inclusion of real into complex matrices. -/
private theorem rankFactor_map_cfc {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).map Complex.ofReal = cfc f (A.map Complex.ofReal) := by
  have hc : Continuous (Complex.ofRealAm.mapMatrix (m := ι)) :=
    Continuous.matrix_map continuous_id Complex.continuous_ofReal
  let φ : Matrix ι ι ℝ →⋆ₐ[ℝ] Matrix ι ι ℂ :=
    { Complex.ofRealAm.mapMatrix (m := ι) with
      map_star' := fun M => by
        ext a b
        simp [Matrix.star_apply] }
  have hAc : IsSelfAdjoint (φ A) := (show IsSelfAdjoint A from hA).map φ
  exact StarAlgHom.map_cfc φ f A (rankFactor_cont A f) hc hA hAc

/-- `X f(X*X) = f(XX*) X`. -/
private theorem rankFactor_intertwine (X : Matrix ι ι ℂ) (f : ℝ → ℝ) :
    X * cfc f (Xᴴ * X) = cfc f (X * Xᴴ) * X := by
  classical
  have h1 : IsSelfAdjoint (Xᴴ * X) := isHermitian_conjTranspose_mul_self X
  have h2 : IsSelfAdjoint (X * Xᴴ) := isHermitian_mul_conjTranspose_self X
  set s : Finset ℝ := (Matrix.finite_real_spectrum (A := Xᴴ * X)).toFinset ∪
    (Matrix.finite_real_spectrum (A := X * Xᴴ)).toFinset with hs
  set q : Polynomial ℝ := Lagrange.interpolate s id f with hq
  have hqe : ∀ t ∈ s, q.eval t = f t := fun t ht =>
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have e1 : cfc f (Xᴴ * X) = Polynomial.aeval (Xᴴ * X) q := by
    rw [← cfc_polynomial q (Xᴴ * X) h1]
    exact cfc_congr fun t ht => (hqe t (by simp [hs, ht])).symm
  have e2 : cfc f (X * Xᴴ) = Polynomial.aeval (X * Xᴴ) q := by
    rw [← cfc_polynomial q (X * Xᴴ) h2]
    exact cfc_congr fun t ht => (hqe t (by simp [hs, ht])).symm
  rw [e1, e2]
  have hpow : ∀ n : ℕ, X * (Xᴴ * X) ^ n = (X * Xᴴ) ^ n * X := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, pow_succ]
      simp only [Matrix.mul_assoc]
  induction q using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hr]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
      Matrix.mul_smul, Matrix.smul_mul, hpow]

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator in
/-- The compression inequality of §18.4 [sec:compressions] at the power `1 + s`, `0 ≤ s ≤ 1`:
`(PAP)^{1+s} ⪯ PA^{1+s}P` for a positive semidefinite `A` and an orthogonal projection `P`. -/
private theorem rankFactor_compress {A P : Matrix ι ι ℂ} (hA : A.PosSemidef) (hP : Pᴴ = P)
    (hPP : P * P = P) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (P * cfc (fun t : ℝ => t ^ (1 + s)) A * P -
      cfc (fun t : ℝ => t ^ (1 + s)) (P * A * P)).PosSemidef := by
  have hAs : IsSelfAdjoint A := hA.isHermitian
  have hsp : ∀ {M : Matrix ι ι ℂ}, M.PosSemidef → ∀ t ∈ spectrum ℝ M, 0 ≤ t :=
    fun hM t ht => spectrum_nonneg_of_nonneg hM.nonneg ht
  set R := cfc Real.sqrt A with hR
  have hRs : Rᴴ = R := (cfc_predicate (R := ℝ) (p := IsSelfAdjoint) Real.sqrt A)
  have hRR : R * R = A := by
    rw [hR, ← cfc_mul _ _ A (rankFactor_cont A _) (rankFactor_cont A _)]
    conv_rhs => rw [← cfc_id' ℝ A hAs]
    exact cfc_congr fun t ht => Real.mul_self_sqrt (hsp hA t ht)
  set X := R * P with hX
  have hXh : Xᴴ = P * R := by rw [hX, conjTranspose_mul, hRs, hP]
  have hXX : Xᴴ * X = P * A * P := by
    rw [hXh, hX, ← hRR]
    simp only [Matrix.mul_assoc]
  have hle : X * Xᴴ ≤ A := by
    rw [Matrix.le_iff]
    have e : A - X * Xᴴ = ((1 - P) * R)ᴴ * ((1 - P) * R) := by
      have h1 : (1 - P) * (1 - P) = 1 - P := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hPP]
        simp
      rw [hXh, conjTranspose_mul, hRs, conjTranspose_sub, conjTranspose_one, hP,
        Matrix.mul_assoc R (1 - P), ← Matrix.mul_assoc (1 - P), h1, hX, ← hRR, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc R P, ← Matrix.mul_assoc P P, hPP]
    rw [e]
    exact posSemidef_conjTranspose_mul_self _
  have hW : (X * Xᴴ).PosSemidef := posSemidef_self_mul_conjTranspose X
  have hmono : cfc (fun t : ℝ => t ^ s) (X * Xᴴ) ≤ cfc (fun t : ℝ => t ^ s) A := by
    have h := CFC.rpow_le_rpow (p := s) ⟨hs0, hs1⟩ hle
    rwa [CFC.rpow_eq_cfc_real hW.nonneg, CFC.rpow_eq_cfc_real hA.nonneg] at h
  have hpow : ∀ {M : Matrix ι ι ℂ}, M.PosSemidef →
      cfc (fun t : ℝ => t ^ (1 + s)) M = M * cfc (fun t : ℝ => t ^ s) M := fun {M} hM => by
    have hMs : IsSelfAdjoint M := hM.isHermitian
    conv_rhs => rw [← cfc_id' ℝ M hMs]
    rw [cfc_id' ℝ M hMs]
    conv_rhs => enter [1]; rw [← cfc_id' ℝ M hMs]
    rw [← cfc_mul _ _ M (rankFactor_cont M _) (rankFactor_cont M _)]
    exact cfc_congr fun t ht => Real.rpow_one_add' (hsp hM t ht) (by linarith)
  have e1 : cfc (fun t : ℝ => t ^ (1 + s)) (P * A * P) =
      Xᴴ * cfc (fun t : ℝ => t ^ s) (X * Xᴴ) * X := by
    rw [← hXX, hpow (posSemidef_conjTranspose_mul_self X), Matrix.mul_assoc,
      rankFactor_intertwine, ← Matrix.mul_assoc]
  have hcomm : R * cfc (fun t : ℝ => t ^ s) A * R = A * cfc (fun t : ℝ => t ^ s) A := by
    rw [hR, (cfc_commute_cfc Real.sqrt (fun t : ℝ => t ^ s) A).eq, Matrix.mul_assoc, ← hR, hRR]
    have := (cfc_commute_cfc (fun t : ℝ => t) (fun t : ℝ => t ^ s) A).eq
    rw [cfc_id' ℝ A hAs] at this
    exact this.symm
  have e2 : P * cfc (fun t : ℝ => t ^ (1 + s)) A * P =
      Xᴴ * cfc (fun t : ℝ => t ^ s) A * X := by
    rw [hpow hA, ← hcomm, hXh, hX]
    simp only [Matrix.mul_assoc]
  rw [e1, e2, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.le_iff.1 hmono).conjTranspose_mul_mul_same X

omit [Fintype ι] [DecidableEq ι] in
/-- The complexification of a positive semidefinite real matrix is positive semidefinite. -/
private theorem rankFactor_psd_map [Finite ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (open scoped ComplexOrder in (A.map Complex.ofReal).PosSemidef) := by
  classical
  cases nonempty_fintype ι
  open scoped ComplexOrder MatrixOrder in
  have hAs : IsSelfAdjoint A := hA.isHermitian
  set R := cfc Real.sqrt A with hR
  have hRs : R.IsHermitian := cfc_predicate (R := ℝ) (p := IsSelfAdjoint) Real.sqrt A
  have hRR : R * R = A := (rankFactor_metric hA).1
  have e : A.map Complex.ofReal = (R.map Complex.ofReal)ᴴ * R.map Complex.ofReal := by
    ext a b
    have := congrFun (congrFun hRR a) b
    rw [Matrix.map_apply, ← this, Matrix.mul_apply, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, Complex.ofReal_mul,
      Complex.star_def, Complex.conj_ofReal, ← hRs.apply a c]
    simp
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

/-- The compression inequality for real matrices, on the diagonal. -/
private theorem rankFactor_compress_diag {A P : Matrix ι ι ℝ} (hA : A.PosSemidef) (hP : Pᵀ = P)
    (hPP : P * P = P) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : ι) :
    cfc (fun t : ℝ => t ^ (1 + s)) (P * A * P) x x ≤
      (P * cfc (fun t : ℝ => t ^ (1 + s)) A * P) x x := by
  have hmul : ∀ M N : Matrix ι ι ℝ,
      (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  have hPc : (P.map Complex.ofReal)ᴴ = P.map Complex.ofReal := by
    ext a b
    have := congrFun (congrFun hP a) b
    rw [transpose_apply] at this
    rw [conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, this, Complex.star_def,
      Complex.conj_ofReal]
  have hB : (P * A * P).IsHermitian := by
    have := hA.isHermitian
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this ⊢
    rw [transpose_mul, transpose_mul, hP, this, Matrix.mul_assoc]
  have h := rankFactor_compress (rankFactor_psd_map hA) hPc (by rw [← hmul, hPP]) hs0 hs1
  rw [← hmul, ← hmul, ← rankFactor_map_cfc hA.isHermitian, ← rankFactor_map_cfc hB, ← hmul,
    ← hmul] at h
  open scoped ComplexOrder in
  have h1 := h.diag_nonneg (i := x)
  rw [Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply, ← Complex.ofReal_sub] at h1
  exact sub_nonneg.1 (Complex.zero_le_real.1 h1)

end LinAlg

/-! ### The cell block and the passive inverses -/

section Cell

variable {l : ℕ} [NeZero l]

/-- The cell block is the compression by the coordinate projection of the cell. -/
private theorem rankFactor_block {κc : Type*} (cell : Site l → κc) (i : κc) :
    ∃ P : Matrix (Site l) (Site l) ℝ, Pᵀ = P ∧ P * P = P ∧
      (∀ X, cellBlock cell i X = P * X * P) ∧
      (∀ (X : Matrix (Site l) (Site l) ℝ) x,
        (P * X * P) x x = X x x ∨ (P * X * P) x x = 0) ∧
      ∀ v : Site l → ℝ, (P *ᵥ v) ⬝ᵥ (P *ᵥ v) ≤ v ⬝ᵥ v := by
  classical
  have hent : ∀ (X : Matrix (Site l) (Site l) ℝ) x z,
      (diagonal (fun x => if cell x = i then (1 : ℝ) else 0) * X *
        diagonal (fun x => if cell x = i then (1 : ℝ) else 0)) x z =
      if cell x = i ∧ cell z = i then X x z else 0 := fun X x z => by
    rw [mul_diagonal, diagonal_mul]
    by_cases h1 : cell x = i <;> by_cases h2 : cell z = i <;> simp [h1, h2]
  refine ⟨diagonal fun x => if cell x = i then 1 else 0, diagonal_transpose _, ?_, fun X => ?_,
    fun X x => ?_, fun v => ?_⟩
  · rw [diagonal_mul_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  · ext x z
    rw [hent]
    simp [cellBlock]
  · rw [hent]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · refine Finset.sum_le_sum fun x _ => ?_
    rw [mulVec_diagonal]
    split_ifs
    · simp
    · simpa using mul_self_nonneg (v x)

/-- `|C|^p` is positive semidefinite. -/
private theorem rankFactor_dpow_psd (L : Matrix (Site l) (Site l) ℝ) (p : ℝ) :
    (dpow p L).PosSemidef :=
  rankFactor_cfc_psd L fun _ _ => by positivity

/-- The cell block of `|C|^{.98}` is positive semidefinite and at most `1`. -/
private theorem rankFactor_block_bounds {κc : Type*} (cell : Site l → κc) (i : κc)
    (L : Matrix (Site l) (Site l) ℝ) (hL : L.IsSymm) :
    (cellBlock cell i (dpow 0.98 L)).PosSemidef ∧
      ∀ t ∈ spectrum ℝ (cellBlock cell i (dpow 0.98 L)), 0 ≤ t ∧ t ≤ 1 := by
  obtain ⟨P, hP, -, hb, -, hPv⟩ := rankFactor_block cell i
  have hD := rankFactor_dpow_psd L 0.98
  have hPc : Pᴴ = P := by rw [conjTranspose_eq_transpose_of_trivial, hP]
  have hB : (cellBlock cell i (dpow 0.98 L)).PosSemidef := by
    have h := hD.mul_mul_conjTranspose_same P
    rwa [hPc, ← hb] at h
  have hLs : IsSelfAdjoint L := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact hL
  have hD1 : ∀ w : Site l → ℝ, w ⬝ᵥ (dpow 0.98 L *ᵥ w) ≤ w ⬝ᵥ w := fun w => by
    have h : (cfc (fun _ : ℝ => (1 : ℝ)) L - dpow 0.98 L).PosSemidef := by
      open scoped MatrixOrder in
      exact Matrix.le_iff.1 (cfc_mono (fun t _ => Real.rpow_le_one_of_one_le_of_nonpos
        (by nlinarith [sq_nonneg t]) (by norm_num)) (rankFactor_cont L _) (rankFactor_cont L _))
    rw [cfc_const_one ℝ L hLs] at h
    have h1 := h.dotProduct_mulVec_nonneg w
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at h1
    exact sub_nonneg.1 h1
  have h1B : (1 - cellBlock cell i (dpow 0.98 L)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_one.sub hB.isHermitian)
      fun w => ?_
    have e : w ⬝ᵥ (cellBlock cell i (dpow 0.98 L) *ᵥ w) =
        (P *ᵥ w) ⬝ᵥ (dpow 0.98 L *ᵥ (P *ᵥ w)) := by
      rw [hb, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hP]
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, e]
    exact sub_nonneg.2 ((hD1 _).trans (hPv w))
  refine ⟨hB, fun t ht => ⟨rankFactor_spec_nonneg hB t ht, ?_⟩⟩
  open scoped MatrixOrder in
  exact (le_algebraMap_iff_spectrum_le (r := (1 : ℝ)) hB.isHermitian.isSelfAdjoint).1
    (by rw [map_one]; exact Matrix.le_iff.2 h1B) t ht

/-- `Z_I = 𝔇_I^{3/4}` is at most `1`. -/
private theorem rankFactor_cellZ_le {κc : Type*} (d : RespData l) (hL : (realL d).IsSymm)
    (cell : Site l → κc) (i : κc) (v : Site l → ℝ) :
    v ⬝ᵥ (cellZ d cell i *ᵥ v) ≤ v ⬝ᵥ v := by
  obtain ⟨hB, hsp⟩ := rankFactor_block_bounds cell i (realL d) hL
  have h : (1 - cellZ d cell i).PosSemidef := by
    open scoped MatrixOrder in
    exact Matrix.le_iff.1 (cfc_le_one (fun t : ℝ => t ^ (3 / 4 : ℝ))
      (cellBlock cell i (dpow 0.98 (realL d)))
      fun t ht => Real.rpow_le_one (hsp t ht).1 (hsp t ht).2 (by norm_num))
  have h1 := h.dotProduct_mulVec_nonneg v
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at h1
  exact sub_nonneg.1 h1

/-- `N_ω = ω(L² + ω²)⁻¹` as a real matrix, for `C⁻¹ = L − i` and `ω > 0`. -/
private theorem rankFactor_passive (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) {w : ℝ} (hw : 0 < w) :
    passiveN d.C w = (passive w (realL d)).map Complex.ofReal := by
  have hA : (realL d).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hL
  set L := realL d with hLd
  have hAs : IsSelfAdjoint L := hA
  set R := cfc (fun t : ℝ => (t ^ 2 + w ^ 2)⁻¹) L with hR
  have hp : passive w L = w • R := by
    rw [passive, hR, ← cfc_smul w _ L (rankFactor_cont L _)]
    exact cfc_congr fun t _ => by simp [div_eq_mul_inv]
  have hcomm : L * R = R * L := by
    have := (cfc_commute_cfc (fun t : ℝ => t) (fun t : ℝ => (t ^ 2 + w ^ 2)⁻¹) L).eq
    rwa [cfc_id' ℝ L hAs] at this
  have hinv : L * L * R + (w ^ 2) • R = 1 := by
    have e1 : L * L = cfc (fun t : ℝ => t * t) L := by
      rw [cfc_mul _ _ L (rankFactor_cont L _) (rankFactor_cont L _), cfc_id' ℝ L hAs]
    rw [e1, hR, ← cfc_mul _ _ L (rankFactor_cont L _) (rankFactor_cont L _),
      ← cfc_smul (w ^ 2) _ L (rankFactor_cont L _),
      ← cfc_add _ _ _ (rankFactor_cont L _) (rankFactor_cont L _), ← cfc_one ℝ L hAs]
    refine cfc_congr fun t _ => ?_
    have : t ^ 2 + w ^ 2 ≠ 0 := by positivity
    simp only [smul_eq_mul, Pi.one_apply]
    field_simp
  have hmul : ∀ M N : Matrix (Site l) (Site l) ℝ,
      (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  have hherm : ∀ {M : Matrix (Site l) (Site l) ℝ}, M.IsHermitian →
      (M.map Complex.ofReal)ᴴ = M.map Complex.ofReal := fun {M} hM => by
    ext a b
    have := hM.apply a b
    rw [star_trivial] at this
    rw [conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, this, Complex.star_def,
      Complex.conj_ofReal]
  have hRh : R.IsHermitian := cfc_predicate (R := ℝ) (p := IsSelfAdjoint) _ L
  have hcC : L.map Complex.ofReal * R.map Complex.ofReal =
      R.map Complex.ofReal * L.map Complex.ofReal := by rw [← hmul, ← hmul, hcomm]
  have hiC : L.map Complex.ofReal * L.map Complex.ofReal * R.map Complex.ofReal +
      ((w : ℂ) ^ 2) • R.map Complex.ofReal = 1 := by
    have := congrArg (fun M : Matrix (Site l) (Site l) ℝ => M.map Complex.ofReal) hinv
    rw [← hmul, ← hmul]
    ext a b
    have := congrFun (congrFun this a) b
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hC : passiveC d.C w = L.map Complex.ofReal * R.map Complex.ofReal +
      (Complex.I * w) • R.map Complex.ofReal := by
    rw [passiveC, hroot]
    refine Matrix.inv_eq_right_inv ?_
    have e : L.map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) -
        (Complex.I * ((w - 1 : ℝ) : ℂ)) • 1 = L.map Complex.ofReal - (Complex.I * w) • 1 := by
      rw [sub_sub, ← add_smul]
      congr 2
      push_cast
      ring
    rw [e]
    refine Eq.trans ?_ hiC
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      smul_sub, smul_smul,
      Matrix.mul_assoc]
    have hI : Complex.I * (w : ℂ) * (Complex.I * w) = -((w : ℂ) ^ 2) := by
      linear_combination (w : ℂ) ^ 2 * Complex.I_mul_I
    rw [hI, neg_smul]
    abel
  rw [passiveN, hC, hp, conjTranspose_add, conjTranspose_mul, conjTranspose_smul, hherm hA,
    hherm hRh, ← hcC, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal,
    add_sub_add_left_eq_sub, ← sub_smul, smul_smul]
  ext a b
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.ofReal_mul]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring

end Cell

/-! ### The statements of §18.4 and §32.3 -/

/-- The factor form in (32.3) [eq:L8]: for a positive semidefinite `V` whose kernel vanishes on the
support of `a` and every retained part, `V^{−1/2}U₀Λ₀U₀ᵗV^{−1/2} = W sgn(Λ₀)Wᵗ`. The whole removed
part `T_I` of the spectral rule is of this form. -/
theorem rankFactor_split {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℝ}
    (hV : V.PosSemidef) {a : ι → ℝ} (hker : ∀ w : ι → ℝ, V *ᵥ w = 0 → ∀ x, a x ≠ 0 → w x = 0)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (∀ (r : ℕ) (U₀ : Matrix ι (Fin r) ℝ) (lam : Fin r → ℝ), RankRetained V a t₀ U₀ lam →
      install V (U₀ * diagonal lam * U₀ᵀ) =
        retFactor V a U₀ lam * diagonal (fun k => SignType.sign (lam k) : Fin r → ℝ) *
          (retFactor V a U₀ lam)ᵀ) ∧
    ∃ (r : ℕ) (U₀ : Matrix ι (Fin r) ℝ) (lam : Fin r → ℝ), RankRetained V a t₀ U₀ lam ∧
      rest V t₀ a = install V (U₀ * diagonal lam * U₀ᵀ) := by
  obtain ⟨-, -, hWA, -, -⟩ := rankFactor_metric hV
  obtain ⟨haP, hPa⟩ := rankFactor_proj hV hker
  set A := cfc Real.sqrt V with hA
  set W := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V with hW
  have hAt : Aᵀ = A := rankFactor_symm _ _
  have hWt : Wᵀ = W := rankFactor_symm _ _
  refine ⟨fun r U₀ lam h => ?_, ?_⟩
  · obtain ⟨-, hSU, hlam⟩ := h
    have hne : ∀ k, lam k ≠ 0 := fun k h0 => by
      have := hlam k
      rw [h0, abs_zero] at this
      linarith
    have h1 : W * U₀ * diagonal lam = diagonal a * A * U₀ := by
      rw [Matrix.mul_assoc, ← hSU, scaled, ← hA]
      simp only [← Matrix.mul_assoc]
      rw [hPa]
    have h2 : W * U₀ = diagonal a * A * U₀ * diagonal fun k => (lam k)⁻¹ := by
      rw [← h1, Matrix.mul_assoc (W * U₀), diagonal_mul_diagonal]
      simp [hne]
    have h3 : U₀ᵀ * W = (diagonal a * A * U₀ * diagonal fun k => (lam k)⁻¹)ᵀ := by
      rw [← h2, transpose_mul, hWt]
    have h4 : W * (U₀ * diagonal lam * U₀ᵀ) * W = W * U₀ * diagonal lam * (U₀ᵀ * W) := by
      simp only [Matrix.mul_assoc]
    rw [retFactor, ← hA, rankFactor_sandwich _ _ hne, install, ← hW, h4, h1, h3,
      transpose_mul (diagonal a * A * U₀), diagonal_transpose]
    simp only [Matrix.mul_assoc]
  · have hAh : A.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact hAt
    have hS : (scaled V a).IsHermitian := by
      have := isHermitian_mul_mul_conjTranspose A (isHermitian_diagonal a)
      rwa [hAh.eq] at this
    set U : Matrix ι ι ℝ := (hS.eigenvectorUnitary : Matrix ι ι ℝ) with hU
    have hstar : star U = Uᵀ := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    have hU1 : Uᵀ * U = 1 := by
      rw [← hstar]
      exact Unitary.coe_star_mul_self hS.eigenvectorUnitary
    have hcfc : ∀ g : ℝ → ℝ, cfc g (scaled V a) = U * diagonal (g ∘ hS.eigenvalues) * Uᵀ := by
      intro g
      rw [hS.cfc_eq g, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← hstar]
      rfl
    have hSU : scaled V a * U = U * diagonal hS.eigenvalues := by
      have h := hcfc id
      rw [cfc_id ℝ (scaled V a) hS.isSelfAdjoint] at h
      conv_lhs => rw [h]
      rw [Matrix.mul_assoc, hU1, Matrix.mul_one, Function.id_comp]
    obtain ⟨e⟩ : Nonempty (Fin (Fintype.card {k // t₀ < |hS.eigenvalues k|}) ≃
        {k // t₀ < |hS.eigenvalues k|}) := ⟨(Fintype.equivFin _).symm⟩
    obtain ⟨f, hf⟩ : ∃ f : Fin (Fintype.card {k // t₀ < |hS.eigenvalues k|}) → ι,
        f = fun j => (e j).val := ⟨_, rfl⟩
    have hfi : Function.Injective f := by
      rw [hf]
      exact Subtype.val_injective.comp e.injective
    refine ⟨_, U.submatrix id f, hS.eigenvalues ∘ f, ⟨?_, ?_, fun j => ?_⟩, ?_⟩
    · rw [transpose_submatrix, ← submatrix_mul _ _ _ id _ Function.bijective_id, hU1,
        submatrix_one f hfi]
    · ext x j
      have h := congrFun (congrFun hSU x) (f j)
      rw [mul_diagonal] at h
      rw [mul_diagonal]
      exact h
    · rw [hf]
      exact (e j).property
    · have haa : diagonal a = W * scaled V a * W := by
        have h : W * scaled V a * W = W * A * diagonal a * (A * W) := by
          simp only [scaled, ← hA, Matrix.mul_assoc]
        rw [h, hPa, haP]
      have hdiff : scaled V a - phi V t₀ a =
          U.submatrix id f * diagonal (hS.eigenvalues ∘ f) * (U.submatrix id f)ᵀ := by
        have h1 : scaled V a - phi V t₀ a =
            cfc (fun t : ℝ => t - if |t| ≤ t₀ then t else 0) (scaled V a) := by
          rw [cfc_sub (fun t : ℝ => t) _ (scaled V a) (rankFactor_cont _ _) (rankFactor_cont _ _),
            cfc_id' ℝ (scaled V a) hS.isSelfAdjoint]
          rfl
        have h2 : ∀ t : ℝ, (t - if |t| ≤ t₀ then t else 0) = if t₀ < |t| then t else 0 :=
          fun t => by
          by_cases h : |t| ≤ t₀
          · rw [ite_eq_left h, ite_eq_right (not_lt.2 h), sub_self]
          · rw [ite_eq_right h, ite_eq_left (not_le.1 h), sub_zero]
        rw [h1, hcfc]
        ext x z
        have hsum : ∀ g : ι → ℝ, ∑ j, g (f j) =
            ∑ k, if t₀ < |hS.eigenvalues k| then g k else 0 := fun g => by
          rw [hf, ← Finset.sum_filter, Finset.sum_subtype (p := fun k => t₀ < |hS.eigenvalues k|)
            (Finset.univ.filter _) (fun k => by simp) g]
          exact Equiv.sum_comp e fun k => g k.val
        have hR : (U.submatrix id f * diagonal (hS.eigenvalues ∘ f) *
            (U.submatrix id f)ᵀ) x z = ∑ j, U x (f j) * hS.eigenvalues (f j) * U z (f j) := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun j _ => by
            rw [mul_diagonal, transpose_apply, submatrix_apply, submatrix_apply]
            rfl
        rw [hR, hsum fun k => U x k * hS.eigenvalues k * U z k, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_diagonal, transpose_apply, Function.comp_apply, h2]
        split_ifs
        · rfl
        · ring
      rw [rest, install, install, ← hW, ← hdiff, Matrix.mul_sub, Matrix.sub_mul, ← haa]

/-- The bound `‖W‖²_{2→1} ≤ ‖V‖‖a‖²/t₀` of (32.3) [eq:L8] for every retained part. -/
theorem rankFactor_one {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℝ}
    (hV : V.PosSemidef) {Λ₀ : ℝ} (hΛ : ∀ v : ι → ℝ, v ⬝ᵥ (V *ᵥ v) ≤ Λ₀ * (v ⬝ᵥ v)) {a : ι → ℝ}
    {t₀ : ℝ} (ht₀ : 0 < t₀) {r : ℕ} {U₀ : Matrix ι (Fin r) ℝ} {lam : Fin r → ℝ}
    (h : RankRetained V a t₀ U₀ lam) (v : Fin r → ℝ) :
    (∑ x, |(retFactor V a U₀ lam *ᵥ v) x|) ^ 2 ≤ Λ₀ * (∑ x, a x ^ 2) / t₀ * ∑ k, v k ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  obtain ⟨x₀⟩ := hι
  have hΛ0 : 0 ≤ Λ₀ := by
    have h1 := hΛ (Pi.single x₀ 1)
    have h2 := hV.dotProduct_mulVec_nonneg (Pi.single x₀ 1)
    rw [star_trivial] at h2
    have h3 : (Pi.single x₀ (1 : ℝ) : ι → ℝ) ⬝ᵥ Pi.single x₀ 1 = 1 := by simp
    rw [h3, mul_one] at h1
    exact h2.trans h1
  obtain ⟨hU, -, hlam⟩ := h
  set w : Fin r → ℝ := fun k => (Real.sqrt |lam k|)⁻¹ * v k with hw
  set y : ι → ℝ := U₀ *ᵥ w with hy
  have hWv : retFactor V a U₀ lam *ᵥ v = fun x => a x * (cfc Real.sqrt V *ᵥ y) x := by
    have h1 : (diagonal fun k => (Real.sqrt |lam k|)⁻¹) *ᵥ v = w := by
      funext k
      rw [mulVec_diagonal]
    funext x
    rw [retFactor, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h1, mulVec_diagonal]
  have hyy : y ⬝ᵥ y = w ⬝ᵥ w := by
    rw [hy, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU, one_mulVec]
  have hww : w ⬝ᵥ w ≤ (∑ k, v k ^ 2) / t₀ := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : 0 < |lam k| := ht₀.trans (hlam k)
    have h2 : w k * w k = v k ^ 2 / |lam k| := by
      have h3 : Real.sqrt |lam k| * Real.sqrt |lam k| = |lam k| :=
        Real.mul_self_sqrt h1.le
      simp only [hw]
      rw [div_eq_inv_mul]
      conv_rhs => rw [← h3, mul_inv]
      ring
    rw [h2]
    exact div_le_div_of_nonneg_left (sq_nonneg _) ht₀ (hlam k).le
  have hAy : ∑ x, (cfc Real.sqrt V *ᵥ y) x ^ 2 ≤ Λ₀ * ((∑ k, v k ^ 2) / t₀) := by
    rw [rankFactor_normSq_sqrt hV]
    refine (hΛ y).trans (mul_le_mul_of_nonneg_left ?_ hΛ0)
    rw [hyy]
    exact hww
  rw [hWv]
  have hCS : (∑ x, |a x * (cfc Real.sqrt V *ᵥ y) x|) ^ 2 ≤
      (∑ x, a x ^ 2) * ∑ x, (cfc Real.sqrt V *ᵥ y) x ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => |a x|)
      (fun x => |(cfc Real.sqrt V *ᵥ y) x|)
    simpa only [← abs_mul, sq_abs] using h
  refine hCS.trans ((mul_le_mul_of_nonneg_left hAy
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_)
  ring

/-- The diagonal estimate of §18.4 [sec:compressions] at the power `1.2`:
`((𝔇_I)^{1.2})_{xx} ≤ CKc_x` for the block `𝔇_I` of `|C|^{.98}` on a cell, since `.98·1.2 > 1`. -/
theorem rankFactor_dyad (CP : ℝ) (hCP : 0 < CP) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (d : RespData l) (κc : Type) (cell : Site l → κc) (i : κc) (K β : ℝ),
    0 < K → 0 < β → RankCopy d K β CP → ∀ x,
      cfc (fun t : ℝ => t ^ (1.2 : ℝ)) (cellBlock cell i (dpow 0.98 (realL d))) x x ≤
        C * (K * d.mass x) := by
  have hq : (2 : ℝ) ^ (1 - (1.176 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hC0 : 0 < 2 ^ ((1.176 : ℝ) + 1) / (1 - 2 ^ (1 - (1.176 : ℝ))) * CP :=
    mul_pos (div_pos (by positivity) (by linarith)) hCP
  refine ⟨_, hC0, ?_⟩
  intro l _ d κc cell i K β hK hβ hd x
  obtain ⟨hm, hb, hy, hroot, hL, hN⟩ := hd
  have hA : (realL d).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hL
  have hmass : 0 < d.mass x := by
    refine mul_pos (div_pos (hb.symm ▸ hβ) (hm.symm ▸ hK)) (pow_pos ?_ 2)
    linarith [(hy x).1]
  obtain ⟨P, hP, hPP, hbl, hd, -⟩ := rankFactor_block cell i
  have h1 := rankFactor_compress_diag (rankFactor_dpow_psd (realL d) 0.98) hP hPP (s := 0.2)
    (by norm_num) (by norm_num) x
  rw [show (1 : ℝ) + 0.2 = 1.2 by norm_num] at h1
  have e : cfc (fun t : ℝ => t ^ (1.2 : ℝ)) (dpow 0.98 (realL d)) = dpow 1.176 (realL d) := by
    rw [dpow, dpow, ← cfc_comp' (fun t : ℝ => t ^ (1.2 : ℝ))
      (fun t : ℝ => (1 + t ^ 2) ^ (-(0.98 : ℝ) / 2)) (realL d)
      ((Matrix.finite_real_spectrum.image _).continuousOn _) (rankFactor_cont _ _)
      (show IsSelfAdjoint (realL d) from hA)]
    refine cfc_congr fun t _ => ?_
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have h2 : dpow 1.176 (realL d) x x ≤
      2 ^ ((1.176 : ℝ) + 1) / (1 - 2 ^ (1 - (1.176 : ℝ))) * CP * (K * d.mass x) := by
    refine diag_le (w := fun x => K * d.mass x) (by norm_num) (by norm_num) hL (fun k x => ?_) x
    have h := hN (2 ^ k) (one_le_pow₀ (by norm_num)) x
    have hmass' : 0 < d.mass x := by
      refine mul_pos (div_pos (hb.symm ▸ hβ) (hm.symm ▸ hK)) (pow_pos ?_ 2)
      linarith [(hy x).1]
    rw [rankFactor_passive d hroot hL (by positivity : (0 : ℝ) < 2 ^ k), Matrix.map_apply,
      Complex.ofReal_re, div_le_iff₀ (mul_pos hK hmass')] at h
    exact h
  have h0 := mul_nonneg hC0.le (mul_pos hK hmass).le
  rw [hbl]
  refine h1.trans ?_
  rw [e]
  rcases hd (dpow 1.176 (realL d)) x with h | h <;> rw [h]
  exacts [h2, h0]

/-- The split of the common metric at the level `δ` in each copy (§18.4 [sec:compressions]):
`V_I = V^h + V^l` with entries of `V^h` at most `Cδ^{−.45}` and rows of `V^l` with second norm at
most `Cδ^{.15}/√β`. -/
theorem rankFactor_level (CP : ℝ) (n₀ : ℕ) (hCP : 0 < CP) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (τ κc : Type) [Fintype τ], Fintype.card τ ≤ n₀ →
    ∀ (ds : τ → RespData l) (cell : Site l → κc) (i : κc) (K β : ℝ), 0 < K → 0 < β →
    (∀ t, RankCopy (ds t) K β CP) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ Vh Vl : Matrix (Site l) (Site l) ℝ, copyMetric ds cell i β = Vh + Vl ∧
      (∀ x z, |Vh x z| ≤ C * δ ^ (-(0.45 : ℝ))) ∧
      ∀ x, ∑ z, Vl x z ^ 2 ≤ (C * δ ^ (0.15 : ℝ)) ^ 2 / β := by
  obtain ⟨Cd, hCd, hdy⟩ := rankFactor_dyad CP hCP
  refine ⟨2 * n₀ * (Cd + 1) + 1, by positivity, ?_⟩
  intro l _ τ κc _ hτ ds cell i K β hK hβ hds δ hδ _
  have hn : (Fintype.card τ : ℝ) ≤ n₀ := by exact_mod_cast hτ
  have hn0 : (0 : ℝ) ≤ Fintype.card τ := Nat.cast_nonneg _
  obtain ⟨B, hB⟩ : ∃ B : τ → Matrix (Site l) (Site l) ℝ,
      B = fun t => cellBlock cell i (dpow 0.98 (realL (ds t))) := ⟨_, rfl⟩
  have hBb : ∀ t, (B t).PosSemidef ∧ ∀ s ∈ spectrum ℝ (B t), 0 ≤ s ∧ s ≤ 1 := fun t => by
    rw [hB]
    exact rankFactor_block_bounds cell i _ (hds t).2.2.2.2.1
  obtain ⟨fh, hfh⟩ : ∃ f : ℝ → ℝ, f = fun s => if δ < s then s ^ (3 / 4 : ℝ) else 0 := ⟨_, rfl⟩
  obtain ⟨fl, hfl⟩ : ∃ f : ℝ → ℝ, f = fun s => if δ < s then 0 else s ^ (3 / 4 : ℝ) := ⟨_, rfl⟩
  have hZ : ∀ t, cellZ (ds t) cell i = cfc fh (B t) + cfc fl (B t) := fun t => by
    rw [hB, cellZ, ← cfc_add _ _ _ (rankFactor_cont _ _) (rankFactor_cont _ _)]
    refine cfc_congr fun s _ => ?_
    simp only [hfh, hfl]
    split_ifs <;> simp
  have hy : ∀ t x, 1 / 2 ≤ (ds t).y x ∧ (ds t).y x ≤ 2 := fun t x => (hds t).2.2.1 x
  have hy0 : ∀ t x, 0 < (ds t).y x := fun t x => by linarith [(hy t x).1]
  set r : τ → Site l → ℝ := fun t x => Real.sqrt (β * (ds t).y x) with hr
  have hr0 : ∀ t x, 0 < r t x := fun t x => Real.sqrt_pos.2 (mul_pos hβ (hy0 t x))
  have hr2 : ∀ t x, r t x ^ 2 = β * (ds t).y x := fun t x =>
    Real.sq_sqrt (mul_pos hβ (hy0 t x)).le
  have hV : copyMetric ds cell i β =
      cellMetric r (fun t => cfc fh (B t)) + cellMetric r (fun t => cfc fl (B t)) := by
    ext x z
    rw [Matrix.add_apply, copyMetric, cellMetric, cellMetric, cellMetric, of_apply, of_apply,
      of_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hZ t, Matrix.add_apply, add_div]
  have hdiag : ∀ t x, cfc (fun s : ℝ => s ^ (1.2 : ℝ)) (B t) x x ≤ Cd * (β * (ds t).y x ^ 2) :=
    fun t x => by
    have h := hdy l (ds t) κc cell i K β hK hβ (hds t) x
    have e : K * (ds t).mass x = β * (ds t).y x ^ 2 := by
      rw [RespData.mass, RespData.h, (hds t).1, (hds t).2.1]
      field_simp
    rw [e] at h
    rw [hB]
    exact h
  have hsc : ∀ (t : τ) (c : ℝ) (x : Site l),
      cfc (fun s : ℝ => c * s ^ (1.2 : ℝ)) (B t) x x =
        c * cfc (fun s : ℝ => s ^ (1.2 : ℝ)) (B t) x x := fun t c x => by
    rw [cfc_const_mul c _ (B t) (rankFactor_cont _ _), Matrix.smul_apply, smul_eq_mul]
  have hδh : 0 ≤ δ ^ (-(0.45 : ℝ)) := Real.rpow_nonneg hδ.le _
  have hδl : 0 ≤ δ ^ (0.3 : ℝ) := Real.rpow_nonneg hδ.le _
  have hZh : ∀ t x, cfc fh (B t) x x ≤ δ ^ (-(0.45 : ℝ)) * (Cd * (β * (ds t).y x ^ 2)) :=
    fun t x => by
    refine (rankFactor_diag_mono (B t) (g := fun s => δ ^ (-(0.45 : ℝ)) * s ^ (1.2 : ℝ))
      (fun s hs => ?_) x).trans ?_
    · have hs0 := ((hBb t).2 s hs).1
      rw [hfh]
      dsimp only
      split_ifs with h
      · have hs1 : 0 < s := hδ.trans h
        have e : s ^ (1.2 : ℝ) = s ^ (3 / 4 : ℝ) * s ^ (0.45 : ℝ) := by
          rw [← Real.rpow_add hs1]
          norm_num
        have h2 : δ ^ (0.45 : ℝ) ≤ s ^ (0.45 : ℝ) := Real.rpow_le_rpow hδ.le h.le (by norm_num)
        have h3 : 0 < δ ^ (0.45 : ℝ) := Real.rpow_pos_of_pos hδ _
        have h4 : 0 ≤ s ^ (3 / 4 : ℝ) := Real.rpow_nonneg hs0 _
        rw [Real.rpow_neg hδ.le, e, inv_mul_eq_div, le_div_iff₀ h3]
        exact mul_le_mul_of_nonneg_left h2 h4
      · exact mul_nonneg hδh (Real.rpow_nonneg hs0 _)
    · rw [hsc]
      exact mul_le_mul_of_nonneg_left (hdiag t x) hδh
  have hZl : ∀ t x, ∑ z, cfc fl (B t) x z ^ 2 ≤ δ ^ (0.3 : ℝ) * (Cd * (β * (ds t).y x ^ 2)) :=
    fun t x => by
    rw [rankFactor_row]
    refine (rankFactor_diag_mono (B t) (g := fun s => δ ^ (0.3 : ℝ) * s ^ (1.2 : ℝ))
      (fun s hs => ?_) x).trans ?_
    · have hs0 := ((hBb t).2 s hs).1
      rw [hfl]
      dsimp only
      split_ifs with h
      · rw [mul_zero]
        exact mul_nonneg hδl (Real.rpow_nonneg hs0 _)
      · have e : s ^ (3 / 4 : ℝ) * s ^ (3 / 4 : ℝ) = s ^ (1.2 : ℝ) * s ^ (0.3 : ℝ) := by
          rw [← Real.rpow_add' hs0 (by norm_num), ← Real.rpow_add' hs0 (by norm_num)]
          norm_num
        rw [e, mul_comm (δ ^ (0.3 : ℝ))]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs0 (not_lt.1 h) (by norm_num))
          (Real.rpow_nonneg hs0 _)
    · rw [hsc]
      exact mul_le_mul_of_nonneg_left (hdiag t x) hδl
  have hZhp : ∀ t, (cfc fh (B t)).PosSemidef := fun t => by
    refine rankFactor_cfc_psd _ fun s hs => ?_
    rw [hfh]
    dsimp only
    split_ifs
    · exact Real.rpow_nonneg ((hBb t).2 s hs).1 _
    · exact le_rfl
  refine ⟨_, _, hV, fun x z => ?_, fun x => ?_⟩
  · have hterm : ∀ t, |cfc fh (B t) x z / (r t x * r t z)| ≤ 2 * Cd * δ ^ (-(0.45 : ℝ)) := by
      intro t
      obtain ⟨c, hc⟩ : ∃ c : ℝ, c = δ ^ (-(0.45 : ℝ)) * Cd := ⟨_, rfl⟩
      have hc0 : 0 ≤ c := by
        rw [hc]
        exact mul_nonneg hδh hCd.le
      have h1 : |cfc fh (B t) x z| ≤ c * (β * (ds t).y x * (ds t).y z) := by
        refine abs_le_of_sq_le_sq ?_ (mul_nonneg hc0
          (mul_pos (mul_pos hβ (hy0 t x)) (hy0 t z)).le)
        refine (rankFactor_entry (hZhp t) x z).trans ?_
        refine (mul_le_mul (hZh t x) (hZh t z) (hZhp t).diag_nonneg
          (mul_nonneg hδh (mul_nonneg hCd.le (mul_pos hβ (pow_pos (hy0 t x) 2)).le))).trans_eq ?_
        rw [hc]
        ring
      have h2 : β * (ds t).y x * (ds t).y z ≤ 2 * (r t x * r t z) := by
        have h3 : r t x * r t z ≤ 2 * β := by
          have h4 : ∀ x, r t x ^ 2 ≤ 2 * β := fun x => by
            rw [hr2]
            have := mul_le_mul_of_nonneg_left (hy t x).2 hβ.le
            linarith
          nlinarith [sq_nonneg (r t x - r t z), h4 x, h4 z]
        have h5 : β * (β * (ds t).y x * (ds t).y z) = (r t x * r t z) ^ 2 := by
          rw [mul_pow, hr2, hr2]
          ring
        have h6 : (r t x * r t z) ^ 2 ≤ β * (2 * (r t x * r t z)) := by
          have := mul_le_mul_of_nonneg_left h3 (mul_pos (hr0 t x) (hr0 t z)).le
          nlinarith
        rw [← h5] at h6
        exact le_of_mul_le_mul_left h6 hβ
      rw [abs_div, abs_of_pos (mul_pos (hr0 t x) (hr0 t z)),
        div_le_iff₀ (mul_pos (hr0 t x) (hr0 t z))]
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 hc0).trans_eq ?_)
      rw [hc]
      ring
    rw [cellMetric, of_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => hterm t).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : (Fintype.card τ : ℝ) * (2 * Cd) ≤ 2 * n₀ * (Cd + 1) + 1 := by
      have := mul_le_mul_of_nonneg_right hn (by positivity : (0 : ℝ) ≤ 2 * Cd)
      have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hδh
    linarith
  · have hterm : ∀ t, ∑ z, (cfc fl (B t) x z / (r t x * r t z)) ^ 2 ≤
        4 * Cd * δ ^ (0.3 : ℝ) / β := by
      intro t
      have h1 : ∀ z, (cfc fl (B t) x z / (r t x * r t z)) ^ 2 ≤
          2 / (β * r t x ^ 2) * cfc fl (B t) x z ^ 2 := fun z => by
        have h2 : β / 2 ≤ r t z ^ 2 := by
          rw [hr2]
          have := mul_le_mul_of_nonneg_left (hy t z).1 hβ.le
          linarith
        have h3 : 0 < r t x ^ 2 := pow_pos (hr0 t x) 2
        rw [div_pow, mul_pow, div_mul_eq_mul_div, div_le_div_iff₀
          (mul_pos h3 (pow_pos (hr0 t z) 2)) (mul_pos hβ h3)]
        have h4 := mul_le_mul_of_nonneg_left h2
          (mul_nonneg h3.le (sq_nonneg (cfc fl (B t) x z)))
        nlinarith
      refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (hZl t x)
        (div_nonneg two_pos.le (mul_pos hβ (pow_pos (hr0 t x) 2)).le)).trans ?_
      have h5 : 2 / (β * r t x ^ 2) * (δ ^ (0.3 : ℝ) * (Cd * (β * (ds t).y x ^ 2))) =
          2 * (Cd * δ ^ (0.3 : ℝ)) * (ds t).y x / β := by
        rw [hr2]
        have := (hy0 t x).ne'
        have := hβ.ne'
        field_simp
      rw [h5]
      refine div_le_div_of_nonneg_right ?_ hβ.le
      have := mul_le_mul_of_nonneg_left (hy t x).2 (mul_nonneg hCd.le hδl)
      linarith
    have h6 : ∀ z, cellMetric r (fun t => cfc fl (B t)) x z ^ 2 ≤
        Fintype.card τ * ∑ t, (cfc fl (B t) x z / (r t x * r t z)) ^ 2 := fun z => by
      rw [cellMetric, of_apply]
      exact sq_sum_le_card_mul_sum_sq
    refine (Finset.sum_le_sum fun z _ => h6 z).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hterm t) hn0).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have e : (δ ^ (0.15 : ℝ)) ^ 2 = δ ^ (0.3 : ℝ) := by
      rw [← Real.rpow_mul_natCast hδ.le]
      norm_num
    rw [mul_pow, e]
    have h7 : (Fintype.card τ : ℝ) * (Fintype.card τ * (4 * Cd)) ≤
        (2 * n₀ * (Cd + 1) + 1) ^ 2 := by
      have h8 : (Fintype.card τ : ℝ) * Fintype.card τ ≤ (n₀ : ℝ) * n₀ :=
        mul_le_mul hn hn hn0 (Nat.cast_nonneg _)
      have h9 := mul_le_mul_of_nonneg_right h8 (by positivity : (0 : ℝ) ≤ 4 * Cd)
      have h10 : (n₀ : ℝ) * n₀ * (4 * Cd) ≤ (2 * n₀ * (Cd + 1)) ^ 2 := by
        have : 4 * Cd ≤ 4 * (Cd + 1) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (n₀ : ℝ) * n₀)
        nlinarith
      have h11 : (0 : ℝ) ≤ 2 * n₀ * (Cd + 1) := by positivity
      nlinarith
    have h12 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h7 hδl) hβ.le
    refine le_trans (le_of_eq ?_) h12
    ring

/-- The first two bounds of (17.2) [eq:W2] in the form of (32.3) [eq:L8], for every retained part at
a threshold between `t_c/4` and `t_c` and up to `n₀` copies: for `𝒜 = ‖a‖²/β ≤ u²`,
`‖W‖²_{2→1} ≤ C𝔟^{b_c}𝒜`, `‖T‖_{∞→1} ≤ C𝔟^{b_c}𝒜` and `‖T‖ ≤ βu^{15}`. -/
theorem rankFactor_norm (CP Ab : ℝ) (n₀ : ℕ) (hCP : 0 < CP) (hAb : 1 ≤ Ab) :
    ∃ C u₀ : ℝ, 0 < C ∧ ∀ u 𝔟 : ℝ, u₀ ≤ u → 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (τ κc : Type) [Fintype τ], 0 < Fintype.card τ → Fintype.card τ ≤ n₀ →
    ∀ (ds : τ → RespData l) (cell : Site l → κc) (i : κc) (K β t₀ : ℝ) (a : Site l → ℝ),
    0 < K → 0 < β → (∀ t, RankCopy (ds t) K β CP) → (∀ x, cell x ≠ i → a x = 0) →
    (∑ x, a x ^ 2) / β ≤ u ^ 2 → 𝔟 ^ (-bcExp) / 4 ≤ t₀ → t₀ ≤ 𝔟 ^ (-bcExp) →
    ∀ (r : ℕ) (U₀ : Matrix (Site l) (Fin r) ℝ) (lam : Fin r → ℝ),
    let V := copyMetric ds cell i β
    RankRetained V a t₀ U₀ lam →
      let 𝒜 := (∑ x, a x ^ 2) / β
      let T := install V (U₀ * diagonal lam * U₀ᵀ)
      (∀ v : Fin r → ℝ, (∑ x, |(retFactor V a U₀ lam *ᵥ v) x|) ^ 2 ≤
        C * 𝔟 ^ bcExp * 𝒜 * ∑ k, v k ^ 2) ∧
      (∀ v : Site l → ℝ, (∀ x, |v x| ≤ 1) → ∑ x, |(T *ᵥ v) x| ≤ C * 𝔟 ^ bcExp * 𝒜) ∧
      SymOpLe T (β * u ^ 15) := by
  obtain ⟨Cl, hCl, hlev⟩ := rankFactor_level CP n₀ hCP
  refine ⟨8 * n₀ + 1, max 2 (max ((8 * Cl) ^ 4) (512 * n₀ * Cl ^ 2)), by positivity, ?_⟩
  intro u 𝔟 hu h𝔟 h𝔟2 hub l _ τ κc _ hτ0 hτ ds cell i K β t₀ a hK hβ hds hsupp h𝒜 ht1 ht2
    r U₀ lam V h 𝒜 T
  have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
  have hu4 : (8 * Cl) ^ 4 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hu5 : 512 * n₀ * Cl ^ 2 ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hu0 : 0 < u := by linarith
  have hn : (Fintype.card τ : ℝ) ≤ n₀ := by exact_mod_cast hτ
  have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  -- the scale `q = 𝔟^{b_c}`
  have h𝔟1 : 1 < 𝔟 := by
    by_contra hc
    have := Real.rpow_le_one h𝔟.le (not_lt.1 hc) (by linarith : (0 : ℝ) ≤ Ab)
    linarith
  have hbc : 0 ≤ bcExp := by norm_num [bcExp]
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 𝔟 ^ bcExp := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := hq ▸ Real.one_le_rpow h𝔟1.le hbc
  have hq0 : 0 < q := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt u := ⟨_, rfl⟩
  have hs2 : s ^ 2 = u := by rw [hs, Real.sq_sqrt hu0.le]
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 hu0
  have hs1 : 1 ≤ s := by nlinarith
  have hqs : q ^ 2 ≤ s := by
    have h1 : 𝔟 ≤ u ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    have h2 : q ^ 2 ≤ u ^ (1 / 2 : ℝ) := by
      rw [hq, ← Real.rpow_mul_natCast h𝔟.le]
      refine (Real.rpow_le_rpow h𝔟.le h1 (by positivity)).trans ?_
      rw [← Real.rpow_mul hu0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [bcExp])
    rwa [← Real.sqrt_eq_rpow, ← hs] at h2
  have ht0 : 0 < t₀ := lt_of_lt_of_le
    (div_pos (Real.rpow_pos_of_pos h𝔟 _) (by norm_num)) ht1
  have ht4 : 1 / t₀ ≤ 4 * q := by
    have h1 : 1 ≤ 4 * q * t₀ := by
      have h2 : q * 𝔟 ^ (-bcExp) = 1 := by
        rw [hq, ← Real.rpow_add h𝔟, add_neg_cancel, Real.rpow_zero]
      have h3 := mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ 4 * q)
      have h4 : 4 * q * (𝔟 ^ (-bcExp) / 4) = 1 := by rw [← h2]; ring
      linarith
    rw [div_le_iff₀ ht0]
    exact h1
  -- the metric
  obtain ⟨hVp, hVker, -⟩ := rankCount_kernel hτ0 ds cell i hK hβ hds a
  have hker : ∀ w : Site l → ℝ, V *ᵥ w = 0 → ∀ x, a x ≠ 0 → w x = 0 := fun w hw x hx =>
    hVker w hw x (by
      by_contra h
      exact hx (hsupp x h))
  have hy : ∀ t x, 1 / 2 ≤ (ds t).y x ∧ (ds t).y x ≤ 2 := fun t x => (hds t).2.2.1 x
  have hΛ : ∀ v : Site l → ℝ, v ⬝ᵥ (V *ᵥ v) ≤ 2 * n₀ / β * (v ⬝ᵥ v) := fun v => by
    have hr0 : ∀ t x, 0 < Real.sqrt (β * (ds t).y x) := fun t x =>
      Real.sqrt_pos.2 (mul_pos hβ (by linarith [(hy t x).1]))
    have hform : v ⬝ᵥ (V *ᵥ v) =
        ∑ t, (fun x => v x / Real.sqrt (β * (ds t).y x)) ⬝ᵥ
          (cellZ (ds t) cell i *ᵥ fun x => v x / Real.sqrt (β * (ds t).y x)) := by
      simp only [V, dotProduct, mulVec, copyMetric, cellMetric, of_apply, Finset.mul_sum,
        Finset.sum_mul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
      have := (hr0 t x).ne'
      have := (hr0 t z).ne'
      field_simp
    have hone : ∀ t, (fun x => v x / Real.sqrt (β * (ds t).y x)) ⬝ᵥ
        (cellZ (ds t) cell i *ᵥ fun x => v x / Real.sqrt (β * (ds t).y x)) ≤
          2 / β * (v ⬝ᵥ v) := fun t => by
      refine (rankFactor_cellZ_le (ds t) (hds t).2.2.2.2.1 cell i _).trans ?_
      rw [dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h1 := (hr0 t x).ne'
      have h2 : Real.sqrt (β * (ds t).y x) ^ 2 = β * (ds t).y x :=
        Real.sq_sqrt (mul_pos hβ (by linarith [(hy t x).1])).le
      have h3 : v x / Real.sqrt (β * (ds t).y x) * (v x / Real.sqrt (β * (ds t).y x)) =
          v x * v x / (β * (ds t).y x) := by
        rw [div_mul_div_comm, ← sq (Real.sqrt _), h2]
      rw [h3, div_mul_eq_mul_div]
      refine (div_le_div_of_nonneg_left (mul_self_nonneg _) (half_pos hβ) ?_).trans_eq ?_
      · have := mul_le_mul_of_nonneg_left (hy t x).1 hβ.le
        linarith
      · field_simp
    rw [hform]
    refine (Finset.sum_le_sum fun t _ => hone t).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h2 := mul_le_mul_of_nonneg_right hn (mul_nonneg (div_pos two_pos hβ).le h1)
    refine h2.trans_eq ?_
    ring
  have h𝒜0 : 0 ≤ 𝒜 := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hβ.le
  have haa : ∑ x, a x ^ 2 = β * 𝒜 := (mul_div_cancel₀ _ hβ.ne').symm
  have haa0 : 0 ≤ ∑ x, a x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have haau : ∑ x, a x ^ 2 ≤ β * u ^ 2 := by
    rw [haa]
    exact mul_le_mul_of_nonneg_left h𝒜 hβ.le
  -- the factor `W`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 8 * n₀ * q * 𝒜 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    positivity
  have hMC : M ≤ (8 * n₀ + 1) * 𝔟 ^ bcExp * 𝒜 := by
    rw [hM, ← hq]
    have h1 := mul_nonneg hq0.le h𝒜0
    linarith
  have hone : ∀ v : Fin r → ℝ, (∑ x, |(retFactor V a U₀ lam *ᵥ v) x|) ^ 2 ≤
      M * ∑ k, v k ^ 2 := fun v => by
    refine (rankFactor_one hVp hΛ ht0 h v).trans
      (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have e : 2 * n₀ / β * (∑ x, a x ^ 2) / t₀ = 2 * n₀ * 𝒜 * (1 / t₀) := by
      rw [haa]
      field_simp
    rw [e, hM]
    refine (mul_le_mul_of_nonneg_left ht4 (by positivity)).trans_eq ?_
    ring
  -- the removed part
  have hsplit := (rankFactor_split hVp hker ht0).1 r U₀ lam h
  obtain ⟨hU, hSU, hlam⟩ := h
  have hne : ∀ k, lam k ≠ 0 := fun k h0 => by
    have := hlam k
    rw [h0, abs_zero] at this
    linarith
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Site l) (Site l) ℝ, A = cfc Real.sqrt V := ⟨_, rfl⟩
  have hAt : Aᵀ = A := hA ▸ rankFactor_symm _ _
  have hAA : A * A = V := hA ▸ (rankFactor_metric hVp).1
  obtain ⟨Wp, hWp⟩ : ∃ Wp : Matrix (Site l) (Fin r) ℝ, Wp = A * U₀ := ⟨_, rfl⟩
  have hT : T = diagonal a * Wp * diagonal (fun k => (lam k)⁻¹) * (Wpᵀ * diagonal a) := by
    change install V (U₀ * diagonal lam * U₀ᵀ) = _
    rw [hsplit, retFactor, ← hA, rankFactor_sandwich _ _ hne,
      transpose_mul (diagonal a * A), transpose_mul (diagonal a), diagonal_transpose, hAt, hWp,
      transpose_mul, hAt]
    simp only [Matrix.mul_assoc]
  have hTs : T.IsSymm := by
    change (install V (U₀ * diagonal lam * U₀ᵀ))ᵀ = install V (U₀ * diagonal lam * U₀ᵀ)
    rw [hsplit]
    simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  -- the second norm of `Wp z`
  have hWpz : ∀ z : Fin r → ℝ, ∑ x, (Wp *ᵥ z) x ^ 2 ≤ 2 * n₀ / β * ∑ k, z k ^ 2 := fun z => by
    have e : (U₀ *ᵥ z) ⬝ᵥ (U₀ *ᵥ z) = ∑ k, z k ^ 2 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU, one_mulVec]
      exact Finset.sum_congr rfl fun k _ => (sq _).symm
    rw [hWp, ← mulVec_mulVec, hA, rankFactor_normSq_sqrt hVp, ← e]
    exact hΛ _
  -- the largest row of `Wp`
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image Finset.univ (fun x => ∑ k, Wp x k ^ 2)
    Finset.univ_nonempty
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = Real.sqrt (∑ k, Wp x₀ k ^ 2) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := hb ▸ Real.sqrt_nonneg _
  have hb2 : b ^ 2 = ∑ k, Wp x₀ k ^ 2 := by
    rw [hb, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hrow : ∀ x, ∑ k, Wp x k ^ 2 ≤ b ^ 2 := fun x => hb2 ▸ hx₀ x (Finset.mem_univ x)
  have hrowz : ∀ (x : Site l) (z : Fin r → ℝ), (Wp *ᵥ z) x ^ 2 ≤ b ^ 2 * ∑ k, z k ^ 2 :=
    fun x z => (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_right (hrow x) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- the split level `δ = u^{−10}`
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = s ^ (-20 : ℝ) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ Real.rpow_pos_of_pos hs0 _
  have hδ1 : δ ≤ 1 := hδ ▸ Real.rpow_le_one_of_one_le_of_nonpos hs1 (by norm_num)
  have hδh : δ ^ (-(0.45 : ℝ)) = s ^ 9 := by
    rw [hδ, ← Real.rpow_mul hs0.le, ← Real.rpow_natCast s 9]
    norm_num
  have hδl : δ ^ (0.15 : ℝ) = (s ^ 3)⁻¹ := by
    rw [hδ, ← Real.rpow_mul hs0.le, ← Real.rpow_natCast s 3, ← Real.rpow_neg hs0.le]
    norm_num
  obtain ⟨Vh, Vl, hV, hVh, hVl⟩ :=
    hlev l τ κc hτ ds cell i K β hK hβ hds δ hδ0 hδ1
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Real.sqrt (2 * n₀) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ Real.sqrt_nonneg _
  have hN2 : N ^ 2 = 2 * n₀ := by rw [hN, Real.sq_sqrt (by positivity)]
  have hmain : ∀ (z : Fin r → ℝ) (x : Site l), |(V *ᵥ fun y => a y * (Wp *ᵥ z) y) x| ≤
      Cl * (s ^ 11 * N + b / s) * Real.sqrt (∑ k, z k ^ 2) := fun z x => by
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = Real.sqrt (∑ k, z k ^ 2) := ⟨_, rfl⟩
    have hζ0 : 0 ≤ ζ := hζ ▸ Real.sqrt_nonneg _
    have hζ2 : ∑ k, z k ^ 2 = ζ ^ 2 := by
      rw [hζ, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [← hζ]
    obtain ⟨w, hw⟩ : ∃ w : Site l → ℝ, w = Wp *ᵥ z := ⟨_, rfl⟩
    rw [← hw]
    have hh : ∑ y, |a y * w y| ≤ u * N * ζ := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hu0.le hN0) hζ0)
      have h1 : (∑ y, |a y * w y|) ^ 2 ≤ (∑ y, a y ^ 2) * ∑ y, w y ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => |a y|) (fun y => |w y|)
        simpa only [← abs_mul, sq_abs] using h
      have h2 : ∑ y, w y ^ 2 ≤ 2 * n₀ / β * ζ ^ 2 := by
        rw [hw, ← hζ2]
        exact hWpz z
      refine h1.trans ((mul_le_mul haau h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity)).trans_eq ?_)
      rw [mul_pow, mul_pow, hN2]
      field_simp
    have h1 : |∑ y, Vh x y * (a y * w y)| ≤ Cl * s ^ 9 * (u * N * ζ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hh
        (by positivity : 0 ≤ Cl * s ^ 9))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [← hδh]
      exact hVh x y
    have h2 : |∑ y, Vl x y * (a y * w y)| ≤ Cl * (s ^ 3)⁻¹ * u * b * ζ := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      have h3 : ∑ y, (a y * w y) ^ 2 ≤ β * u ^ 2 * (b ^ 2 * ζ ^ 2) := by
        have h4 : ∑ y, (a y * w y) ^ 2 ≤ ∑ y, a y ^ 2 * (b ^ 2 * ζ ^ 2) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [hw, ← hζ2]
          exact hrowz y z
        rw [← Finset.sum_mul] at h4
        exact h4.trans (mul_le_mul_of_nonneg_right haau (by positivity))
      have h5 : ∑ y, Vl x y ^ 2 ≤ (Cl * (s ^ 3)⁻¹) ^ 2 / β := by
        rw [← hδl]
        exact hVl x
      refine (mul_le_mul h5 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity)).trans_eq ?_
      field_simp
    have h3 : (V *ᵥ fun y => a y * w y) x =
        (∑ y, Vh x y * (a y * w y)) + ∑ y, Vl x y * (a y * w y) := by
      rw [← Finset.sum_add_distrib, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : V x y = Vh x y + Vl x y := by
        change copyMetric ds cell i β x y = _
        rw [hV, Matrix.add_apply]
      rw [this, add_mul]
    rw [h3]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [← hs2]
    field_simp
  -- the bound of the largest row
  have hbb : b ≤ 8 * q * Cl * N * s ^ 11 := by
    rcases hb0.eq_or_lt with hb00 | hbpos
    · rw [← hb00]
      positivity
    obtain ⟨z, hz⟩ : ∃ z : Fin r → ℝ, z = fun k => Wp x₀ k / lam k := ⟨_, rfl⟩
    have hWpl : Wp * diagonal lam = V * (diagonal a * Wp) := by
      rw [hWp, Matrix.mul_assoc, ← hSU, scaled, ← hA, ← hAA]
      simp only [Matrix.mul_assoc]
    have h1 : (V *ᵥ fun y => a y * (Wp *ᵥ z) y) x₀ = b ^ 2 := by
      have e : (fun y => a y * (Wp *ᵥ z) y) = diagonal a *ᵥ (Wp *ᵥ z) := by
        funext y
        rw [mulVec_diagonal]
      rw [e, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← hWpl, hb2, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_diagonal, hz]
      have := hne k
      field_simp
    have h2 : Real.sqrt (∑ k, z k ^ 2) ≤ 4 * q * b := by
      refine (Real.sqrt_le_left (by positivity)).2 ?_
      have h3 : ∀ k, z k ^ 2 ≤ (4 * q) ^ 2 * Wp x₀ k ^ 2 := fun k => by
        have h4 : |(lam k)⁻¹| ≤ 4 * q := by
          rw [abs_inv, ← one_div]
          exact (one_div_le_one_div_of_le ht0 (hlam k).le).trans ht4
        have h5 : (lam k)⁻¹ ^ 2 ≤ (4 * q) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h4 2
        rw [hz]
        dsimp only
        rw [div_eq_inv_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
      refine (Finset.sum_le_sum fun k _ => h3 k).trans_eq ?_
      rw [← Finset.mul_sum, ← hb2]
      ring
    have h3 := (le_abs_self _).trans (hmain z x₀)
    rw [h1] at h3
    have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h5 : b ≤ Cl * (s ^ 11 * N + b / s) * (4 * q) := by
      refine le_of_mul_le_mul_right ?_ hbpos
      calc b * b = b ^ 2 := by ring
        _ ≤ Cl * (s ^ 11 * N + b / s) * (4 * q * b) := h4
        _ = Cl * (s ^ 11 * N + b / s) * (4 * q) * b := by ring
    have h6 : 8 * Cl * q ≤ s := by
      have h7 : (8 * Cl) ^ 2 ≤ s := by
        refine le_of_sq_le_sq ?_ hs0.le
        rw [hs2, ← pow_mul]
        exact hu4
      refine le_of_sq_le_sq ?_ hs0.le
      calc (8 * Cl * q) ^ 2 = (8 * Cl) ^ 2 * q ^ 2 := by ring
        _ ≤ s * s := mul_le_mul h7 hqs (sq_nonneg _) hs0.le
        _ = s ^ 2 := by ring
    have h8 : Cl * (b / s) * (4 * q) ≤ b / 2 := by
      have e : Cl * (b / s) * (4 * q) = 8 * Cl * q * (b / (2 * s)) := by ring
      rw [e]
      refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans_eq ?_
      field_simp
    have e : Cl * (s ^ 11 * N + b / s) * (4 * q) =
        4 * q * Cl * N * s ^ 11 + Cl * (b / s) * (4 * q) := by ring
    rw [e] at h5
    linarith
  refine ⟨fun v => (hone v).trans (mul_le_mul_of_nonneg_right hMC
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)), fun v hv => le_trans ?_ hMC, hTs, fun v => ?_⟩
  -- the bound from `∞` to `1`
  · obtain ⟨R, hR⟩ : ∃ R : Matrix (Site l) (Fin r) ℝ, R = retFactor V a U₀ lam := ⟨_, rfl⟩
    rw [← hR] at hone
    obtain ⟨y, hy'⟩ : ∃ y : Fin r → ℝ, y = Rᵀ *ᵥ v := ⟨_, rfl⟩
    have hy0 : 0 ≤ ∑ k, y k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hyy : ∑ k, y k ^ 2 ≤ M := by
      have h1 : ∑ k, y k ^ 2 ≤ ∑ x, |(R *ᵥ y) x| := by
        have e : ∑ k, y k ^ 2 = v ⬝ᵥ (R *ᵥ y) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, ← hy']
          exact Finset.sum_congr rfl fun k _ => sq _
        rw [e]
        refine Finset.sum_le_sum fun x _ => (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hv x)
      have h2 := (pow_le_pow_left₀ hy0 h1 2).trans (hone y)
      rcases hy0.eq_or_lt with h | h
      · rw [← h]
        exact hM0
      · refine le_of_mul_le_mul_right ?_ h
        rwa [sq] at h2
    obtain ⟨w, hw⟩ : ∃ w : Fin r → ℝ,
        w = fun k => (SignType.sign (lam k) : ℝ) * y k := ⟨_, rfl⟩
    have hTv : T *ᵥ v = R *ᵥ w := by
      have e : (diagonal (fun k => SignType.sign (lam k) : Fin r → ℝ)) *ᵥ y = w := by
        funext k
        rw [mulVec_diagonal, hw]
      change install V (U₀ * diagonal lam * U₀ᵀ) *ᵥ v = _
      rw [hsplit, ← hR, ← mulVec_mulVec, ← mulVec_mulVec, ← hy', e]
    have hww : ∑ k, w k ^ 2 ≤ ∑ k, y k ^ 2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hw]
      dsimp only
      rw [mul_pow]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      rcases SignType.trichotomy (SignType.sign (lam k)) with h | h | h <;> simp [h]
    rw [hTv]
    refine le_of_sq_le_sq ?_ hM0
    refine (hone w).trans ?_
    rw [sq M]
    exact mul_le_mul_of_nonneg_left (hww.trans hyy) hM0
  -- the operator norm
  · obtain ⟨c, hc⟩ : ∃ c : Site l → ℝ, c = fun x => a x * v x := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : Fin r → ℝ, z = fun k => (lam k)⁻¹ * (Wpᵀ *ᵥ c) k := ⟨_, rfl⟩
    have hv0 : 0 ≤ ∑ x, v x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hTv : T *ᵥ v = fun x => a x * (Wp *ᵥ z) x := by
      have e1 : (Wpᵀ * diagonal a) *ᵥ v = Wpᵀ *ᵥ c := by
        have : diagonal a *ᵥ v = c := by
          funext x
          rw [mulVec_diagonal, hc]
        rw [← mulVec_mulVec, this]
      have e2 : diagonal (fun k => (lam k)⁻¹) *ᵥ (Wpᵀ *ᵥ c) = z := by
        funext k
        rw [mulVec_diagonal, hz]
      funext x
      rw [hT, ← mulVec_mulVec, e1, ← mulVec_mulVec, e2, ← mulVec_mulVec, mulVec_diagonal]
    -- `‖Wpᵗc‖ ≤ b‖c‖₁`
    have hWc : ∑ k, (Wpᵀ *ᵥ c) k ^ 2 ≤ b ^ 2 * (∑ x, |c x|) ^ 2 := by
      obtain ⟨p, hp⟩ : ∃ p : Fin r → ℝ, p = Wpᵀ *ᵥ c := ⟨_, rfl⟩
      rw [← hp]
      have hp0 : 0 ≤ ∑ k, p k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 : ∑ k, p k ^ 2 ≤ (∑ x, |c x|) * (b * Real.sqrt (∑ k, p k ^ 2)) := by
        have e : ∑ k, p k ^ 2 = c ⬝ᵥ (Wp *ᵥ p) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, ← hp]
          exact Finset.sum_congr rfl fun k _ => sq _
        conv_lhs => rw [e]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun x _ => (le_abs_self _).trans ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine abs_le_of_sq_le_sq ?_ (mul_nonneg hb0 (Real.sqrt_nonneg _))
        rw [mul_pow, Real.sq_sqrt hp0]
        exact hrowz x p
      rcases hp0.eq_or_lt with h | h
      · rw [← h]
        positivity
      · have h2 := pow_le_pow_left₀ hp0 h1 2
        rw [mul_pow, mul_pow, Real.sq_sqrt hp0] at h2
        refine le_of_mul_le_mul_right ?_ h
        rw [← sq]
        refine h2.trans_eq ?_
        ring
    have hcc : (∑ x, |c x|) ^ 2 ≤ (∑ x, a x ^ 2) * ∑ x, v x ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => |a x|) (fun x => |v x|)
      rw [hc]
      simpa only [← abs_mul, sq_abs] using h
    have hzz : ∑ k, z k ^ 2 ≤ (4 * q) ^ 2 * (b ^ 2 * ((∑ x, a x ^ 2) * ∑ x, v x ^ 2)) := by
      have h3 : ∀ k, z k ^ 2 ≤ (4 * q) ^ 2 * (Wpᵀ *ᵥ c) k ^ 2 := fun k => by
        have h4 : |(lam k)⁻¹| ≤ 4 * q := by
          rw [abs_inv, ← one_div]
          exact (one_div_le_one_div_of_le ht0 (hlam k).le).trans ht4
        have h5 : (lam k)⁻¹ ^ 2 ≤ (4 * q) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h4 2
        rw [hz]
        dsimp only
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
      refine (Finset.sum_le_sum fun k _ => h3 k).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hWc.trans (mul_le_mul_of_nonneg_left hcc (sq_nonneg _))) (sq_nonneg _)
    have hTvv : ∑ x, (T *ᵥ v) x ^ 2 ≤
        (b ^ 2 * (4 * q) * ∑ x, a x ^ 2) ^ 2 * ∑ x, v x ^ 2 := by
      rw [hTv]
      have h1 : ∑ x, (a x * (Wp *ᵥ z) x) ^ 2 ≤ (∑ x, a x ^ 2) * (b ^ 2 * ∑ k, z k ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (hrowz x z) (sq_nonneg _)
      refine h1.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hzz (sq_nonneg _)) haa0).trans_eq ?_)
      ring
    refine hTvv.trans (mul_le_mul_of_nonneg_right ?_ hv0)
    refine pow_le_pow_left₀ (mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) haa0) ?_ 2
    have h1 : b ^ 2 ≤ 64 * q ^ 2 * Cl ^ 2 * (2 * n₀) * s ^ 22 := by
      refine (pow_le_pow_left₀ hb0 hbb 2).trans_eq ?_
      rw [← hN2]
      ring
    have h2 : 512 * n₀ * Cl ^ 2 * q ^ 3 ≤ s ^ 4 := by
      have h3 : q ^ 3 ≤ s ^ 2 := by
        have h4 : q ^ 3 ≤ q ^ 4 := pow_le_pow_right₀ hq1 (by norm_num)
        have h5 := pow_le_pow_left₀ (sq_nonneg q) hqs 2
        rw [← pow_mul] at h5
        exact h4.trans h5
      have h6 : 512 * n₀ * Cl ^ 2 ≤ s ^ 2 := hs2.symm ▸ hu5
      refine (mul_le_mul h6 h3 (by positivity) (sq_nonneg _)).trans_eq ?_
      ring
    calc b ^ 2 * (4 * q) * ∑ x, a x ^ 2
        ≤ (64 * q ^ 2 * Cl ^ 2 * (2 * n₀) * s ^ 22) * (4 * q) * (β * u ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) haau haa0 (by positivity)
      _ = β * s ^ 26 * (512 * n₀ * Cl ^ 2 * q ^ 3) := by
          rw [← hs2]
          ring
      _ ≤ β * s ^ 26 * s ^ 4 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = β * u ^ 15 := by
          rw [← hs2]
          ring

end AndersonEdge
