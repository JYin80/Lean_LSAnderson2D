module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Singular values of complex matrices

The singular values `s_{i+1}(M)` of a complex matrix (zero-indexed), the real diagonal `diag v`,
and the inequalities of §31 that need them: the top singular value is the operator norm,
Weyl's additive inequality, the shift under a perturbation of bounded rank, and compression.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.TwoGauss

/-- The singular values `s_{i+1}(M)` of a complex matrix, zero-indexed and decreasing. -/
def sv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℂ) (i : ℕ) : ℝ :=
  (Matrix.toEuclideanLin M).singularValues i

/-- The real diagonal matrix `diag v` as a complex matrix. -/
def rdiag {n : Type*} [DecidableEq n] (v : n → ℝ) : Matrix n n ℂ :=
  diagonal fun i => (v i : ℂ)

section MinMax

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- In the eigenbasis of `T*T`, `‖T v‖² = ∑ₗ s_{l+1}(T)² |cₗ|²`, with `cₗ` the coordinates of
`v`. -/
theorem singularValues_norm_sq_apply (T : E →ₗ[ℂ] F) (v : E) :
    ‖T v‖ ^ 2 = ∑ l : Fin (finrank ℂ E), T.singularValues l ^ 2 *
      ‖(T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).repr v l‖ ^ 2 := by
  set hS := T.isSymmetric_adjoint_comp_self
  set b := hS.eigenvectorBasis rfl
  have h1 : ‖T v‖ ^ 2 = RCLike.re (inner ℂ ((LinearMap.adjoint T ∘ₗ T) v) v) := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
  rw [h1, ← b.repr.inner_map_map, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hS.eigenvectorBasis_apply_self_apply, T.sq_singularValues_fin rfl, ← smul_eq_mul,
    inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]

omit [FiniteDimensional ℂ E] in
/-- The norm of `v` in the coordinates of an orthonormal basis. -/
private theorem norm_sq_eq_sum_repr {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E) (v : E) :
    ‖v‖ ^ 2 = ∑ l, ‖b.repr v l‖ ^ 2 := by
  rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]

/-- The subspace of vectors whose coordinates in a basis vanish on the indices `l` with `p l`
has codimension at most the number of such indices. -/
private theorem finrank_coord_ker {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E)
    (p : ℕ → Prop) [DecidablePred p] :
    ∃ W : Submodule ℂ E, (∀ v ∈ W, ∀ l : Fin n, p l → b.repr v l = 0) ∧
      finrank ℂ E ≤ finrank ℂ W + Fintype.card {l : Fin n // p l} := by
  let L : E →ₗ[ℂ] ({l : Fin n // p l} → ℂ) :=
    { toFun := fun v l => b.repr v l
      map_add' := fun v w => by ext l; simp
      map_smul' := fun c v => by ext l; simp }
  refine ⟨LinearMap.ker L, fun v hv l hl => ?_, ?_⟩
  · exact congrFun (LinearMap.mem_ker.mp hv) ⟨l, hl⟩
  · have h := L.finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_le (LinearMap.range L)
    rw [finrank_fintype_fun_eq_card] at h2
    omega

/-- Courant–Fischer, upper half: for every `k` there is a subspace of codimension at most `k`
on which `‖T v‖ ≤ s_{k+1}(T) ‖v‖`. -/
theorem singularValues_exists_le (T : E →ₗ[ℂ] F) (k : ℕ) :
    ∃ W : Submodule ℂ E, finrank ℂ E ≤ finrank ℂ W + k ∧
      ∀ v ∈ W, ‖T v‖ ≤ T.singularValues k * ‖v‖ := by
  obtain ⟨W, hW, hdim⟩ :=
    finrank_coord_ker (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl) (fun l => l < k)
  have hcard : Fintype.card {l : Fin (finrank ℂ E) // (l : ℕ) < k} ≤ k := by
    simpa using Fintype.card_le_of_injective
      (fun l : {l : Fin (finrank ℂ E) // (l : ℕ) < k} => (⟨l.val, l.property⟩ : Fin k))
      (fun a c h => Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h)))
  refine ⟨W, by omega, fun v hv => ?_⟩
  have hs := T.singularValues_nonneg k
  have hsq : ‖T v‖ ^ 2 ≤ (T.singularValues k * ‖v‖) ^ 2 := by
    rw [singularValues_norm_sq_apply, mul_pow,
      norm_sq_eq_sum_repr (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl), Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hl : (l : ℕ) < k
    · simp [hW v hv l hl]
    · have h1 := T.singularValues_antitone (not_lt.mp hl)
      have h2 := T.singularValues_nonneg l
      gcongr
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Courant–Fischer, lower half: if `k < dim E`, every subspace of codimension at most `k`
contains a nonzero `v` with `s_{k+1}(T) ‖v‖ ≤ ‖T v‖`. -/
theorem singularValues_exists_ge (T : E →ₗ[ℂ] F) {k : ℕ} (hk : k < finrank ℂ E)
    (W : Submodule ℂ E) (hW : finrank ℂ E ≤ finrank ℂ W + k) :
    ∃ v ∈ W, v ≠ 0 ∧ T.singularValues k * ‖v‖ ≤ ‖T v‖ := by
  obtain ⟨V, hV, hdim⟩ :=
    finrank_coord_ker (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl) (fun l => k < l)
  have hcard : Fintype.card {l : Fin (finrank ℂ E) // k < (l : ℕ)} + (k + 1) ≤
      finrank ℂ E := by
    have := Fintype.card_le_of_injective
      (fun l : {l : Fin (finrank ℂ E) // k < (l : ℕ)} =>
        (⟨l.val - (k + 1), by omega⟩ : Fin (finrank ℂ E - (k + 1))))
      (fun a c h => Subtype.ext (Fin.ext (by
        have := congrArg Fin.val h
        simp only at this
        omega)))
    simp only [Fintype.card_fin] at this
    omega
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W V
  have hsup := Submodule.finrank_le (W ⊔ V)
  have hne : W ⊓ V ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨v, (Submodule.mem_inf.mp hv).1, hv0, ?_⟩
  have hvV := (Submodule.mem_inf.mp hv).2
  have hs := T.singularValues_nonneg k
  have hsq : (T.singularValues k * ‖v‖) ^ 2 ≤ ‖T v‖ ^ 2 := by
    rw [singularValues_norm_sq_apply, mul_pow,
      norm_sq_eq_sum_repr (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl), Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hl : k < (l : ℕ)
    · simp [hV v hvV l hl]
    · have h1 := T.singularValues_antitone (not_lt.mp hl)
      gcongr
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq

end MinMax

section MatrixFacts

private theorem toEuclideanLin_mul {p m n : ℕ} (A : Matrix (Fin p) (Fin m) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  rw [toEuclideanLin_eq_toLin_orthonormal, toEuclideanLin_eq_toLin_orthonormal,
    toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_mul _ (EuclideanSpace.basisFun _ ℂ).toBasis]

private theorem norm_toEuclideanLin_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanLin A x‖ ≤ ‖A‖ * ‖x‖ :=
  (toEuclideanLin (n := Fin n) (m := Fin m) (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap A
    |>.le_opNorm x

end MatrixFacts

/-- The top singular value is the operator norm. -/
theorem sv_zero_eq_norm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    sv M 0 = ‖M‖ := by
  unfold sv
  apply le_antisymm
  · by_cases hk : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) ≤ 0
    · rw [LinearMap.singularValues_of_finrank_le _ hk]
      exact norm_nonneg _
    · obtain ⟨v, -, hv0, hle⟩ :=
        singularValues_exists_ge (Matrix.toEuclideanLin M) (k := 0) (by omega) ⊤
          (by simp)
      refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hv0)
      exact hle.trans (norm_toEuclideanLin_le M v)
  · obtain ⟨W, hW, hle⟩ := singularValues_exists_le (Matrix.toEuclideanLin M) 0
    have hWtop : W = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le W) (by omega))
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _
      ((Matrix.toEuclideanLin M).singularValues_nonneg 0) fun x => ?_
    exact hle x (hWtop ▸ Submodule.mem_top)

/-- Weyl's additive inequality `s_{i+j+1}(X + Y) ≤ s_{i+1}(X) + s_{j+1}(Y)`. -/
theorem sv_add_le {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℂ) (i j : ℕ) :
    sv (X + Y) (i + j) ≤ sv X i + sv Y j := by
  unfold sv
  by_cases hk : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) ≤ i + j
  · rw [LinearMap.singularValues_of_finrank_le _ hk]
    exact add_nonneg (LinearMap.singularValues_nonneg _ _) (LinearMap.singularValues_nonneg _ _)
  push Not at hk
  obtain ⟨W₁, hW₁, h₁⟩ := singularValues_exists_le (Matrix.toEuclideanLin X) i
  obtain ⟨W₂, hW₂, h₂⟩ := singularValues_exists_le (Matrix.toEuclideanLin Y) j
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have hsup := Submodule.finrank_le (W₁ ⊔ W₂)
  obtain ⟨v, hv, hv0, hle⟩ :=
    singularValues_exists_ge (Matrix.toEuclideanLin (X + Y)) hk (W₁ ⊓ W₂) (by omega)
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hv0)
  calc (Matrix.toEuclideanLin (X + Y)).singularValues (i + j) * ‖v‖
      ≤ ‖Matrix.toEuclideanLin (X + Y) v‖ := hle
    _ = ‖Matrix.toEuclideanLin X v + Matrix.toEuclideanLin Y v‖ := by
      rw [map_add, LinearMap.add_apply]
    _ ≤ ‖Matrix.toEuclideanLin X v‖ + ‖Matrix.toEuclideanLin Y v‖ := norm_add_le _ _
    _ ≤ (Matrix.toEuclideanLin X).singularValues i * ‖v‖ +
        (Matrix.toEuclideanLin Y).singularValues j * ‖v‖ :=
      add_le_add (h₁ v (Submodule.mem_inf.mp hv).1) (h₂ v (Submodule.mem_inf.mp hv).2)
    _ = _ := by ring

/-- A perturbation of rank at most `r` moves singular values by at most `r` places. -/
theorem sv_add_rank_le {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℂ) (i r : ℕ)
    (hY : Y.rank ≤ r) :
    sv X (i + r) ≤ sv (X - Y) i := by
  have h := sv_add_le (X - Y) Y i r
  rw [sub_add_cancel] at h
  have h0 : sv Y r = 0 := by
    unfold sv
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
    rwa [Matrix.rank_eq_finrank_range_toLin Y (EuclideanSpace.basisFun (Fin m) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℂ).toBasis] at hY
  linarith

/-- Compression: `s_i(P M Q) ≤ ‖P‖ ‖Q‖ s_i(M)`. -/
theorem sv_mul_mul_le {p m n q : ℕ} (P : Matrix (Fin p) (Fin m) ℂ)
    (M : Matrix (Fin m) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin q) ℂ) (i : ℕ) :
    sv (P * M * Q) i ≤ ‖P‖ * ‖Q‖ * sv M i := by
  unfold sv
  have hsM := (Matrix.toEuclideanLin M).singularValues_nonneg i
  by_cases hk : Module.finrank ℂ (EuclideanSpace ℂ (Fin q)) ≤ i
  · rw [LinearMap.singularValues_of_finrank_le _ hk]
    positivity
  push Not at hk
  rw [toEuclideanLin_mul, toEuclideanLin_mul]
  obtain ⟨W, hW, hle⟩ := singularValues_exists_le (Matrix.toEuclideanLin M) i
  have hW' : Module.finrank ℂ (EuclideanSpace ℂ (Fin q)) ≤
      Module.finrank ℂ (W.comap (Matrix.toEuclideanLin Q)) + i := by
    have hker : W.comap (Matrix.toEuclideanLin Q) =
        LinearMap.ker (W.mkQ ∘ₗ Matrix.toEuclideanLin Q) := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    have h₁ := (W.mkQ ∘ₗ Matrix.toEuclideanLin Q).finrank_range_add_finrank_ker
    have h₂ := Submodule.finrank_le (LinearMap.range (W.mkQ ∘ₗ Matrix.toEuclideanLin Q))
    have h₃ := Submodule.finrank_quotient_add_finrank W
    rw [hker]
    omega
  obtain ⟨v, hv, hv0, hge⟩ := singularValues_exists_ge
    ((Matrix.toEuclideanLin P ∘ₗ Matrix.toEuclideanLin M) ∘ₗ Matrix.toEuclideanLin Q) hk _ hW'
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hv0)
  calc _ ≤ ‖Matrix.toEuclideanLin P (Matrix.toEuclideanLin M (Matrix.toEuclideanLin Q v))‖ :=
        hge
    _ ≤ ‖P‖ * ‖Matrix.toEuclideanLin M (Matrix.toEuclideanLin Q v)‖ :=
        norm_toEuclideanLin_le P _
    _ ≤ ‖P‖ * ((Matrix.toEuclideanLin M).singularValues i * ‖Matrix.toEuclideanLin Q v‖) := by
        gcongr
        exact hle _ hv
    _ ≤ ‖P‖ * ((Matrix.toEuclideanLin M).singularValues i * (‖Q‖ * ‖v‖)) := by
        gcongr
        exact norm_toEuclideanLin_le Q v
    _ = _ := by ring

end Anderson2D.TwoGauss
