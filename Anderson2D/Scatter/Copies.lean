module

public import Anderson2D.Scatter.Matrix
public import Anderson2D.Transmission.Redheffer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Copies and the closure step, §37.2.1

The splitting of each contact into copies with fixed labels, the isometry and the copy matrix,
the scalar closure (37.4) as a restriction of the Redheffer transform at `|z| = 1`, and the
bounds on the open fraction of the copies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Transmission

section Copies

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}

/-- Copy labels: a site with its residual copy (`none`) or an ordinary copy. -/
abbrev CopyIdx (ι : Type*) (ncp : ℕ) := ι × Option (Fin ncp)

/-- `β = (1 − τ)/n_cp`. -/
def copyBeta (τ : ℝ) (ncp : ℕ) : ℝ := (1 - τ) / ncp

/-- `n_i`: the ordinary copies at `i` outside the closed set `A`. -/
def openCount (A : Finset (ι × Fin ncp)) (i : ι) : ℕ :=
  (Finset.univ.filter fun k : Fin ncp => (i, k) ∉ A).card

/-- `t_i = τ + β n_i`. -/
def copyT (τ : ℝ) (A : Finset (ι × Fin ncp)) (i : ι) : ℝ := τ + copyBeta τ ncp * openCount A i

/-- `p_i = β/t_i`. -/
def copyP (τ : ℝ) (A : Finset (ι × Fin ncp)) (i : ι) : ℝ := copyBeta τ ncp / copyT τ A i

/-- `ω_i = n_i p_i`. -/
def copyOmega (τ : ℝ) (A : Finset (ι × Fin ncp)) (i : ι) : ℝ := openCount A i * copyP τ A i

/-- The isometry `J`: `√p_i` on open ordinary copies, `√(τ/t_i)` on the residual, `0` on
closed copies (Section 37.2.1). -/
def copyIso (τ : ℝ) (A : Finset (ι × Fin ncp)) : Matrix (CopyIdx ι ncp) ι ℝ :=
  fun c i => if c.1 = i then
    c.2.elim (Real.sqrt (τ / copyT τ A i))
      (fun k => if (i, k) ∈ A then 0 else Real.sqrt (copyP τ A i)) else 0

/-- The copy matrix `Ŝ = I + J B J*` (Section 37.2.1). -/
def copyMatrix (τ : ℝ) (A : Finset (ι × Fin ncp)) (S : Matrix ι ι ℂ) :
    Matrix (CopyIdx ι ncp) (CopyIdx ι ncp) ℂ :=
  1 + (copyIso τ A).map (fun t => (t : ℂ)) * (S - 1) * ((copyIso τ A).map (fun t => (t : ℂ)))ᵀ

omit [Fintype ι] in
/-- `β ≥ 0` for `τ ≤ 1`. -/
private theorem copyBeta_nonneg {τ : ℝ} (hτ1 : τ ≤ 1) (ncp : ℕ) : 0 ≤ copyBeta τ ncp :=
  div_nonneg (by linarith) (Nat.cast_nonneg _)

omit [Fintype ι] in
/-- `t_i ≥ τ` for `τ ≤ 1`. -/
private theorem le_copyT {τ : ℝ} (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp)) (i : ι) :
    τ ≤ copyT τ A i :=
  le_add_of_nonneg_right (mul_nonneg (copyBeta_nonneg hτ1 ncp) (Nat.cast_nonneg _))

omit [Fintype ι] in
/-- `t_i > 0`. -/
private theorem copyT_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp))
    (i : ι) : 0 < copyT τ A i :=
  lt_of_lt_of_le hτ0 (le_copyT hτ1 A i)

omit [Fintype ι] in
/-- `p_i ≥ 0`. -/
private theorem copyP_nonneg {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp))
    (i : ι) : 0 ≤ copyP τ A i :=
  div_nonneg (copyBeta_nonneg hτ1 ncp) (copyT_pos hτ0 hτ1 A i).le

omit [Fintype ι] in
/-- The entry of `J` outside the column of the site of the row vanishes. -/
private theorem copyIso_of_ne {τ : ℝ} {A : Finset (ι × Fin ncp)} {c : CopyIdx ι ncp} {i : ι}
    (h : c.1 ≠ i) : copyIso τ A c i = 0 := by
  simp [copyIso, h]

omit [Fintype ι] in
/-- The entry of `J` on the residual copy at `i`. -/
private theorem copyIso_none (τ : ℝ) (A : Finset (ι × Fin ncp)) (i : ι) :
    copyIso τ A (i, none) i = Real.sqrt (τ / copyT τ A i) := by
  simp [copyIso]

omit [Fintype ι] in
/-- The entry of `J` on an ordinary copy at `i`. -/
private theorem copyIso_some (τ : ℝ) (A : Finset (ι × Fin ncp)) (i : ι) (k : Fin ncp) :
    copyIso τ A (i, some k) i = if (i, k) ∈ A then 0 else Real.sqrt (copyP τ A i) := by
  simp [copyIso]

omit [Fintype ι] in
/-- The squares of the entries of `J` in one column sum to `1`: `τ/t_i + n_i p_i = 1`. -/
private theorem copyIso_sq_sum {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp))
    (i : ι) : ∑ o : Option (Fin ncp), (copyIso τ A (i, o) i) ^ 2 = 1 := by
  have ht := copyT_pos hτ0 hτ1 A i
  have hp := copyP_nonneg hτ0 hτ1 A i
  rw [Fintype.sum_option]
  simp only [copyIso_none, copyIso_some]
  have h1 : ∀ k : Fin ncp, ((if (i, k) ∈ A then (0 : ℝ) else Real.sqrt (copyP τ A i)) ^ 2) =
      if (i, k) ∉ A then copyP τ A i else 0 := by
    intro k
    by_cases hk : (i, k) ∈ A <;> simp [hk, Real.sq_sqrt hp]
  simp only [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Real.sq_sqrt (div_nonneg hτ0.le ht.le)]
  have hn : (((Finset.univ.filter fun k : Fin ncp => (i, k) ∉ A).card : ℕ) : ℝ) =
      openCount A i := rfl
  rw [hn]
  unfold copyP
  have hT : copyT τ A i = τ + copyBeta τ ncp * openCount A i := rfl
  field_simp
  rw [hT]
  ring

/-- `J*J = I`. -/
theorem copyIso_isometry {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hncp : 0 < ncp)
    (A : Finset (ι × Fin ncp)) : (copyIso τ A)ᵀ * copyIso τ A = 1 := by
  have _ := hncp
  ext i i'
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Fintype.sum_prod_type]
  by_cases h : i = i'
  · subst h
    rw [Finset.sum_eq_single i]
    · rw [Matrix.one_apply_eq, ← copyIso_sq_sum hτ0 hτ1 A i]
      simp [sq]
    · intro j _ hj
      refine Finset.sum_eq_zero fun o _ => ?_
      rw [copyIso_of_ne (c := (j, o)) hj, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [Matrix.one_apply_ne h]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun o _ => ?_
    by_cases hj : j = i
    · rw [copyIso_of_ne (c := (j, o)) (i := i') (by rw [hj]; exact h), mul_zero]
    · rw [copyIso_of_ne (c := (j, o)) hj, zero_mul]

/-- The entry of the copy matrix: `Ŝ_{cc'} = δ_{cc'} + J_c B_{c.1 c'.1} J_{c'}`, as `J` has one
nonzero entry in each row. -/
private theorem copyMatrix_apply (τ : ℝ) (A : Finset (ι × Fin ncp)) (S : Matrix ι ι ℂ)
    (c c' : CopyIdx ι ncp) :
    copyMatrix τ A S c c' = (1 : Matrix (CopyIdx ι ncp) (CopyIdx ι ncp) ℂ) c c' +
      (copyIso τ A c c.1 : ℂ) * (S - 1) c.1 c'.1 * (copyIso τ A c' c'.1 : ℂ) := by
  unfold copyMatrix
  rw [Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  have h1 : ∀ j, ∑ i, (copyIso τ A c i : ℂ) * (S - 1) i j =
      (copyIso τ A c c.1 : ℂ) * (S - 1) c.1 j := by
    intro j
    rw [Finset.sum_eq_single c.1]
    · intro i _ hi
      rw [copyIso_of_ne (Ne.symm hi)]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [Finset.sum_eq_single c'.1]
  · intro j _ hj
    rw [copyIso_of_ne (Ne.symm hj)]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- For labels at different sites, `Ŝ_{cc'} = J_c S_{c.1 c'.1} J_{c'}`. -/
private theorem copyMatrix_apply_of_ne (τ : ℝ) (A : Finset (ι × Fin ncp)) (S : Matrix ι ι ℂ)
    {c c' : CopyIdx ι ncp} (h : c.1 ≠ c'.1) :
    copyMatrix τ A S c c' = (copyIso τ A c c.1 : ℂ) * S c.1 c'.1 * (copyIso τ A c' c'.1 : ℂ) := by
  have hc : c ≠ c' := fun e => h (by rw [e])
  rw [copyMatrix_apply, Matrix.one_apply_ne hc, Matrix.sub_apply, Matrix.one_apply_ne h,
    sub_zero, zero_add]

/-- The copy matrix of a unitary matrix is unitary (Section 37.2.1). -/
theorem copyMatrix_mem_unitaryGroup {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hncp : 0 < ncp)
    (A : Finset (ι × Fin ncp)) {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) :
    copyMatrix τ A S ∈ unitaryGroup (CopyIdx ι ncp) ℂ := by
  have hJ := copyIso_isometry hτ0 hτ1 hncp A
  set J : Matrix (CopyIdx ι ncp) ι ℂ := (copyIso τ A).map (fun t => (t : ℂ)) with hJdef
  have hJJ : Jᵀ * J = 1 := by
    ext i i'
    have h := congrFun (congrFun hJ i) i'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h ⊢
    have h2 := congrArg (fun r : ℝ => (r : ℂ)) h
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero] at h2
    simpa [hJdef] using h2
  have hJr : Jᴴ = Jᵀ := by
    ext i c
    simp [Matrix.conjTranspose_apply, hJdef]
  have hJT : (Jᵀ)ᴴ = J := by
    ext c i
    simp [Matrix.conjTranspose_apply, hJdef]
  have hconj : ∀ B : Matrix ι ι ℂ, (J * B * Jᵀ)ᴴ = J * Bᴴ * Jᵀ := by
    intro B
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hJr, hJT, Matrix.mul_assoc]
  have hcore : ∀ X Y : Matrix ι ι ℂ, J * X * Jᵀ * (J * Y * Jᵀ) = J * (X * Y) * Jᵀ := by
    intro X Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jᵀ J (Y * Jᵀ), hJJ, Matrix.one_mul]
  have hB : (S - 1) + (S - 1)ᴴ + (S - 1)ᴴ * (S - 1) = 0 := by
    have h : Sᴴ * S = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact mem_unitaryGroup_iff'.mp hS
    have e : (S - 1) + (S - 1)ᴴ + (S - 1)ᴴ * (S - 1) = Sᴴ * S - 1 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
      noncomm_ring
    rw [e, h, sub_self]
  rw [mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  unfold copyMatrix
  have hsum : J * (S - 1) * Jᵀ + (J * (S - 1)ᴴ * Jᵀ + J * ((S - 1)ᴴ * (S - 1)) * Jᵀ) = 0 := by
    have h0 : J * ((S - 1) + (S - 1)ᴴ + (S - 1)ᴴ * (S - 1)) * Jᵀ = 0 := by
      rw [hB]; simp
    rw [← h0]
    simp only [Matrix.mul_add, Matrix.add_mul, add_assoc]
  rw [← hJdef, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hconj, add_mul, mul_add,
    mul_add, one_mul, mul_one, hcore, add_assoc, one_mul, hsum, add_zero]

/-- The copy matrix of a symmetric matrix is symmetric. -/
theorem copyMatrix_transpose (τ : ℝ) (A : Finset (ι × Fin ncp)) {S : Matrix ι ι ℂ}
    (hS : Sᵀ = S) : (copyMatrix τ A S)ᵀ = copyMatrix τ A S := by
  unfold copyMatrix
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_sub, Matrix.transpose_one, hS, Matrix.mul_assoc]

/-- `‖a s b‖^2 = a^2 ‖s‖^2 b^2` for real `a`, `b`. -/
private theorem norm_sq_real_mul (a b : ℝ) (s : ℂ) :
    ‖(a : ℂ) * s * (b : ℂ)‖ ^ 2 = a ^ 2 * ‖s‖ ^ 2 * b ^ 2 := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  rw [mul_pow, mul_pow, sq_abs, sq_abs]

/-- Copy-level energy of data constant on copies equals the aggregate energy. -/
theorem dataEnergy_copyMatrix {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hncp : 0 < ncp)
    (A : Finset (ι × Fin ncp)) (S : Matrix ι ι ℂ) (x : ι → ℝ) :
    dataEnergy (copyMatrix τ A S) (fun c => x c.1) = dataEnergy S x := by
  have _ := hncp
  have hpt : ∀ c c' : CopyIdx ι ncp, ‖copyMatrix τ A S c c'‖ ^ 2 * (x c.1 - x c'.1) ^ 2 =
      (copyIso τ A c c.1) ^ 2 * (copyIso τ A c' c'.1) ^ 2 *
        (‖S c.1 c'.1‖ ^ 2 * (x c.1 - x c'.1) ^ 2) := by
    intro c c'
    by_cases h : c.1 = c'.1
    · rw [h, sub_self]; ring
    · rw [copyMatrix_apply_of_ne τ A S h, norm_sq_real_mul]
      ring
  unfold dataEnergy
  simp only [hpt, Fintype.sum_prod_type]
  have h1 : ∀ (i : ι) (o : Option (Fin ncp)) (j : ι),
      ∑ o' : Option (Fin ncp), (copyIso τ A (i, o) i) ^ 2 * (copyIso τ A (j, o') j) ^ 2 *
        (‖S i j‖ ^ 2 * (x i - x j) ^ 2) =
      (copyIso τ A (i, o) i) ^ 2 * (‖S i j‖ ^ 2 * (x i - x j) ^ 2) := by
    intro i o j
    have : ∀ o' : Option (Fin ncp), (copyIso τ A (i, o) i) ^ 2 * (copyIso τ A (j, o') j) ^ 2 *
        (‖S i j‖ ^ 2 * (x i - x j) ^ 2) =
        ((copyIso τ A (i, o) i) ^ 2 * (‖S i j‖ ^ 2 * (x i - x j) ^ 2)) *
          (copyIso τ A (j, o') j) ^ 2 := fun o' => by ring
    simp only [this]
    rw [← Finset.mul_sum, copyIso_sq_sum hτ0 hτ1 A j, mul_one]
  simp only [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) rfl
  rw [← Finset.sum_mul, copyIso_sq_sum hτ0 hτ1 A i, one_mul]

/-- `b = Ŝ_{aa} = 1 + p_i B_{ii}` for an open ordinary copy `a` at `i`. -/
theorem copyMatrix_self {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hncp : 0 < ncp)
    {A : Finset (ι × Fin ncp)} {i : ι} {k : Fin ncp} (ha : (i, k) ∉ A) (S : Matrix ι ι ℂ) :
    copyMatrix τ A S (i, some k) (i, some k) = 1 + (copyP τ A i : ℂ) * (S - 1) i i := by
  have _ := hncp
  rw [copyMatrix_apply]
  simp only [Matrix.one_apply_eq, copyIso_some, ha, ite_false]
  have hp := copyP_nonneg hτ0 hτ1 A i
  have h : ((Real.sqrt (copyP τ A i) : ℝ) : ℂ) * (S - 1) i i *
      ((Real.sqrt (copyP τ A i) : ℝ) : ℂ) = (copyP τ A i : ℂ) * (S - 1) i i := by
    have h2 : ((Real.sqrt (copyP τ A i) : ℝ) : ℂ) * ((Real.sqrt (copyP τ A i) : ℝ) : ℂ) =
        (copyP τ A i : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp]
    linear_combination ((S - 1) i i) * h2
  exact congrArg (1 + ·) h

/-- The row energy of an open copy: `d̂_a = p_i d_i` for data constant on copies. -/
theorem copy_rowEnergy {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hncp : 0 < ncp)
    {A : Finset (ι × Fin ncp)} {i : ι} {k : Fin ncp} (ha : (i, k) ∉ A) (S : Matrix ι ι ℂ)
    (x : ι → ℝ) :
    ∑ c, ‖copyMatrix τ A S (i, some k) c‖ ^ 2 * (x c.1 - x i) ^ 2 =
      copyP τ A i * ∑ j, ‖(S - 1) i j‖ ^ 2 * (x j - x i) ^ 2 := by
  have _ := hncp
  have hp := copyP_nonneg hτ0 hτ1 A i
  have hwa : (copyIso τ A (i, some k) i) ^ 2 = copyP τ A i := by
    rw [copyIso_some]
    simp [ha, Real.sq_sqrt hp]
  have hpt : ∀ c : CopyIdx ι ncp, ‖copyMatrix τ A S (i, some k) c‖ ^ 2 * (x c.1 - x i) ^ 2 =
      copyP τ A i * ((copyIso τ A c c.1) ^ 2 * (‖(S - 1) i c.1‖ ^ 2 * (x c.1 - x i) ^ 2)) := by
    intro c
    by_cases h : c.1 = i
    · rw [h, sub_self]; ring
    · have hne : (i, some k).1 ≠ c.1 := fun e => h e.symm
      have hS1 : (S - 1) i c.1 = S i c.1 := by
        rw [Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm h), sub_zero]
      rw [copyMatrix_apply_of_ne τ A S hne, norm_sq_real_mul, hS1]
      dsimp only
      rw [hwa]
      ring
  simp only [hpt, ← Finset.mul_sum, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, copyIso_sq_sum hτ0 hτ1 A j, one_mul]

omit [Fintype ι] in
/-- Closing a copy at another site leaves the open count unchanged. -/
private theorem openCount_insert_of_ne {A : Finset (ι × Fin ncp)} {i j : ι} (k₀ : Fin ncp)
    (h : j ≠ i) : openCount (insert (i, k₀) A) j = openCount A j := by
  unfold openCount
  congr 1
  ext k
  simp [h]

omit [Fintype ι] in
/-- Closing an open copy at `i` lowers the open count at `i` by one. -/
private theorem openCount_insert_self {A : Finset (ι × Fin ncp)} {i : ι} {k₀ : Fin ncp}
    (ha : (i, k₀) ∉ A) : openCount (insert (i, k₀) A) i + 1 = openCount A i := by
  unfold openCount
  have h : (Finset.univ.filter fun k : Fin ncp => (i, k) ∉ insert (i, k₀) A) =
      (Finset.univ.filter fun k : Fin ncp => (i, k) ∉ A).erase k₀ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
      Prod.mk.injEq, true_and]
    tauto
  rw [h]
  exact Finset.card_erase_add_one (by simpa using ha)

omit [Fintype ι] in
/-- `J'_c E_{c.1} = J_c` for every label `c` other than the copy `(i, k₀)`, where `J'` is the
isometry of `insert (i, k₀) A` and `E_k = √(1 − p_i 1_{k=i})` is the factor of (37.4). -/
private theorem copyIso_close {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {A : Finset (ι × Fin ncp)}
    {i : ι} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A) {c : CopyIdx ι ncp} (hc : c ≠ (i, some k₀)) :
    copyIso τ (insert (i, k₀) A) c c.1 *
        (if c.1 = i then Real.sqrt (1 - copyP τ A i) else 1) = copyIso τ A c c.1 := by
  obtain ⟨j, o⟩ := c
  dsimp only
  by_cases hj : j = i
  · subst hj
    have hcount := openCount_insert_self ha
    have hT' : copyT τ (insert (j, k₀) A) j = copyT τ A j - copyBeta τ ncp := by
      unfold copyT
      have h : (openCount A j : ℝ) = (openCount (insert (j, k₀) A) j : ℝ) + 1 := by
        exact_mod_cast hcount.symm
      rw [h]
      ring
    have hβ := copyBeta_nonneg hτ1 ncp
    have ht := copyT_pos hτ0 hτ1 A j
    have ht' := copyT_pos hτ0 hτ1 (insert (j, k₀) A) j
    have hP' : 1 - copyP τ A j = copyT τ (insert (j, k₀) A) j / copyT τ A j := by
      rw [hT']
      unfold copyP
      field_simp
    have e1 : (if j = j then Real.sqrt (1 - copyP τ A j) else 1) =
        Real.sqrt (1 - copyP τ A j) := by simp
    rw [e1, hP']
    cases o with
    | none =>
      rw [copyIso_none, copyIso_none, ← Real.sqrt_mul (div_nonneg hτ0.le ht'.le)]
      congr 1
      field_simp
    | some k =>
      by_cases hk : k = k₀
      · subst hk
        exact absurd rfl hc
      · have hmem : (j, k) ∈ insert (j, k₀) A ↔ (j, k) ∈ A := by simp [hk]
        rw [copyIso_some, copyIso_some]
        by_cases hA : (j, k) ∈ A
        · simp [hA, hmem.2 hA]
        · have hA' : (j, k) ∉ insert (j, k₀) A := fun h => hA (hmem.1 h)
          simp only [hA, hA', ite_false]
          rw [← Real.sqrt_mul (copyP_nonneg hτ0 hτ1 _ _)]
          congr 1
          unfold copyP
          field_simp
  · have hcnt := openCount_insert_of_ne (A := A) k₀ hj
    have hT : copyT τ (insert (i, k₀) A) j = copyT τ A j := by
      unfold copyT
      rw [hcnt]
    have hP : copyP τ (insert (i, k₀) A) j = copyP τ A j := by
      unfold copyP
      rw [hT]
    have e2 : (if j = i then Real.sqrt (1 - copyP τ A i) else 1) = 1 := by simp [hj]
    rw [e2, mul_one]
    simp [copyIso, hT, hP, hj]

end Copies

section Closure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `z = (y + iβ)/(y − iβ)` (Section 37.2.1). -/
def closePhase (β y : ℝ) : ℂ := (y + β * Complex.I) / (y - β * Complex.I)

/-- `γ = z/(1 − bz)`. -/
def closeGamma (b z : ℂ) : ℂ := z / (1 - b * z)

/-- The aperture `ϖ = 1 − |b|^2` (Section 37.2.2). -/
def closeAperture (b : ℂ) : ℝ := 1 - ‖b‖ ^ 2

/-- `μ = 𝖤_a γ` over the fresh shift `y ~ ν`, and `0` for a decoupled copy. -/
def closeMean (ν : Measure ℝ) (β : ℝ) (b : ℂ) : ℂ :=
  if ‖b‖ = 1 then 0 else ∫ y, closeGamma b (closePhase β y) ∂ν

/-- The aggregate update `B'_{kl} = E_k E_l (B_{kl} + p γ B_{ki} B_{il})` of (37.4),
`E_k = √(1 − p 1_{k=i})`. -/
def closeAggregate (S : Matrix ι ι ℂ) (p : ℝ) (i : ι) (γ : ℂ) : Matrix ι ι ℂ :=
  fun k l => ((if k = i then Real.sqrt (1 - p) else 1 : ℝ) : ℂ) *
    ((if l = i then Real.sqrt (1 - p) else 1 : ℝ) : ℂ) *
    ((S - 1) k l + (p : ℂ) * γ * (S - 1) k i * (S - 1) i l)

/-- `|z| = 1`. -/
theorem norm_closePhase {β : ℝ} (hβ : 0 < β) (y : ℝ) : ‖closePhase β y‖ = 1 := by
  have hne : ((y : ℂ) - β * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  rw [closePhase, norm_div]
  rw [div_eq_one_iff_eq (norm_ne_zero_iff.mpr hne)]
  rw [← Complex.norm_conj]
  congr 1
  apply Complex.ext <;> simp

omit [Fintype ι] in
/-- The survivor block of the Redheffer transform is the first line of (37.4). -/
theorem redheffer_offLabel (S : Matrix ι ι ℂ) (a : ι) (z : ℂ) {k l : ι} (hk : k ≠ a)
    (hl : l ≠ a) :
    redheffer S a z k l = S k l + closeGamma (S a a) z * S k a * S a l := by
  simp only [redheffer, hk, hl, ite_false, closeGamma]
  ring_nf

/-- The entry `(b, c)`, `b, c ≠ j`, of `S(z)* S(z)` in (46.9): with `r = S_jj`, `sb = S_jb`,
`sc = S_jc`, the entry is `δ_bc` when the column sums of the unitary `S` are inserted. -/
private theorem closed_alg_xx (z r sb sc t δ : ℂ) (hd : 1 - z * r ≠ 0)
    (ht : t * t = 1 - z * conj z) (htc : conj t = t) :
    conj (t * sb / (1 - z * r)) * (t * sc / (1 - z * r)) +
      (δ - conj sb * sc + (z * sc / (1 - z * r)) * (-(conj sb * r)) +
        conj (z * sb / (1 - z * r)) * (-(conj r * sc)) +
        conj (z * sb / (1 - z * r)) * (z * sc / (1 - z * r)) * (1 - conj r * r)) = δ := by
  have hd' : 1 - conj z * conj r ≠ 0 := by
    have := (map_ne_zero (starRingEnd ℂ)).mpr hd
    simpa using this
  simp only [map_div₀, map_mul, map_sub, map_one, htc]
  field_simp
  linear_combination (conj sb * sc) * ht

/-- The entry `(b, j)`, `b ≠ j`, of `S(z)* S(z)` in (46.9) vanishes. -/
private theorem closed_alg_xj (z r sb t : ℂ) (hd : 1 - z * r ≠ 0) (htc : conj t = t) :
    conj (t * sb / (1 - z * r)) * ((r - conj z) / (1 - z * r)) +
      ((t / (1 - z * r)) * (-(conj sb * r)) +
        conj (z * sb / (1 - z * r)) * (t / (1 - z * r)) * (1 - conj r * r)) = 0 := by
  have hd' : 1 - conj z * conj r ≠ 0 := by
    have := (map_ne_zero (starRingEnd ℂ)).mpr hd
    simpa using this
  simp only [map_div₀, map_mul, map_sub, map_one, htc]
  field_simp
  ring

/-- The entry `(j, c)`, `c ≠ j`, of `S(z)* S(z)` in (46.9) vanishes. -/
private theorem closed_alg_jx (z r sc t : ℂ) (hd : 1 - z * r ≠ 0) (htc : conj t = t) :
    conj ((r - conj z) / (1 - z * r)) * (t * sc / (1 - z * r)) +
      (conj (t / (1 - z * r)) * (-(conj r * sc)) +
        conj (t / (1 - z * r)) * (z * sc / (1 - z * r)) * (1 - conj r * r)) = 0 := by
  have hd' : 1 - conj z * conj r ≠ 0 := by
    have := (map_ne_zero (starRingEnd ℂ)).mpr hd
    simpa using this
  simp only [map_div₀, map_mul, map_sub, map_one, htc, Complex.conj_conj]
  field_simp
  ring

/-- The entry `(j, j)` of `S(z)* S(z)` in (46.9) equals `1`. -/
private theorem closed_alg_jj (z r t : ℂ) (hd : 1 - z * r ≠ 0) (ht : t * t = 1 - z * conj z)
    (htc : conj t = t) :
    conj ((r - conj z) / (1 - z * r)) * ((r - conj z) / (1 - z * r)) +
      conj (t / (1 - z * r)) * (t / (1 - z * r)) * (1 - conj r * r) = 1 := by
  have hd' : 1 - conj z * conj r ≠ 0 := by
    have := (map_ne_zero (starRingEnd ℂ)).mpr hd
    simpa using this
  have hd'' : 1 - conj r * conj z ≠ 0 := by rwa [mul_comm]
  simp only [map_div₀, map_mul, map_sub, map_one, htc, Complex.conj_conj]
  field_simp
  linear_combination (1 - conj r * r) * ht

/-- `portTrans z`, the transmission of the two-port of (46.9), is real. -/
private theorem closed_conj_portTrans (z : ℂ) : conj (portTrans z) = portTrans z :=
  Complex.conj_ofReal _

/-- `portTrans z` squares to `1 - |z|²` on the closed disk. -/
private theorem closed_portTrans_mul_self {z : ℂ} (hz : ‖z‖ ≤ 1) :
    portTrans z * portTrans z = 1 - z * conj z := by
  have h0 : 0 ≤ 1 - Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  rw [portTrans, ← Complex.ofReal_mul, Real.mul_self_sqrt h0, Complex.mul_conj]
  push_cast; ring

/-- Orthonormality of the columns of a unitary matrix, with the row `j` removed. -/
private theorem closed_sum_erase_conj_mul {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ)
    (j b c : ι) :
    ∑ a ∈ Finset.univ.erase j, conj (S a b) * S a c =
      (if b = c then 1 else 0) - conj (S j b) * S j c := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.mp hS) b) c
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
  simp only [Matrix.star_apply, Complex.star_def, Matrix.one_apply] at h
  linear_combination h

/-- (46.9) on the closed disk: unitary whenever `1 − z S_jj ≠ 0`. -/
theorem redheffer_mem_unitaryGroup' {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (j : ι)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hd : 1 - z * S j j ≠ 0) : redheffer S j z ∈ unitaryGroup ι ℂ := by
  have ht := closed_portTrans_mul_self hz
  have htc := closed_conj_portTrans z
  have hjj : redheffer S j z j j = (S j j - conj z) / (1 - z * S j j) := by simp [redheffer]
  have hjb : ∀ b, b ≠ j → redheffer S j z j b = portTrans z * S j b / (1 - z * S j j) := by
    intro b hb; simp [redheffer, hb]
  have hbj : ∀ a, a ≠ j → redheffer S j z a j = portTrans z * S a j / (1 - z * S j j) := by
    intro a ha; simp [redheffer, ha]
  have hab : ∀ a b, a ≠ j → b ≠ j →
      redheffer S j z a b = S a b + z * S a j * S j b / (1 - z * S j j) := by
    intro a b ha hb; simp [redheffer, ha, hb]
  have hE : ∑ a ∈ Finset.univ.erase j, conj (S a j) * S a j = 1 - conj (S j j) * S j j := by
    simpa using closed_sum_erase_conj_mul hS j j j
  rw [mem_unitaryGroup_iff']
  ext b c
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [Matrix.star_apply, Complex.star_def, Matrix.one_apply]
  by_cases hb : b = j <;> by_cases hc : c = j
  · rw [hb, hc]
    have hsum : ∑ a ∈ Finset.univ.erase j, conj (redheffer S j z a j) * redheffer S j z a j =
        conj (portTrans z / (1 - z * S j j)) * (portTrans z / (1 - z * S j j)) *
          (1 - conj (S j j) * S j j) := by
      rw [← hE, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hbj a (Finset.mem_erase.mp ha).1]
      simp only [map_div₀, map_mul]
      ring
    rw [hsum, hjj]
    simpa using closed_alg_jj z (S j j) (portTrans z) hd ht htc
  · rw [hb]
    have hjc : ¬ j = c := fun h => hc h.symm
    have h1 := closed_sum_erase_conj_mul hS j j c
    simp only [hjc, ↓reduceIte, zero_sub] at h1
    have hsum : ∑ a ∈ Finset.univ.erase j, conj (redheffer S j z a j) * redheffer S j z a c =
        conj (portTrans z / (1 - z * S j j)) *
            (∑ a ∈ Finset.univ.erase j, conj (S a j) * S a c) +
          conj (portTrans z / (1 - z * S j j)) * (z * S j c / (1 - z * S j j)) *
            (∑ a ∈ Finset.univ.erase j, conj (S a j) * S a j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := (Finset.mem_erase.mp ha).1
      rw [hbj a ha', hab a c ha' hc]
      simp only [map_div₀, map_mul]
      ring
    rw [hsum, h1, hE, hjj, hjb c hc]
    simp only [hjc, ↓reduceIte]
    exact closed_alg_jx z (S j j) (S j c) (portTrans z) hd htc
  · rw [hc]
    have h1 := closed_sum_erase_conj_mul hS j b j
    simp only [hb, ↓reduceIte, zero_sub] at h1
    have hsum : ∑ a ∈ Finset.univ.erase j, conj (redheffer S j z a b) * redheffer S j z a j =
        portTrans z / (1 - z * S j j) *
            (∑ a ∈ Finset.univ.erase j, conj (S a b) * S a j) +
          conj (z * S j b / (1 - z * S j j)) * (portTrans z / (1 - z * S j j)) *
            (∑ a ∈ Finset.univ.erase j, conj (S a j) * S a j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := (Finset.mem_erase.mp ha).1
      rw [hbj a ha', hab a b ha' hb]
      simp only [map_div₀, map_mul, map_add]
      ring
    rw [hsum, h1, hE, hjj, hjb b hb]
    simp only [hb, ↓reduceIte]
    exact closed_alg_xj z (S j j) (S j b) (portTrans z) hd htc
  · have hA := closed_sum_erase_conj_mul hS j b c
    have hB := closed_sum_erase_conj_mul hS j b j
    have hC := closed_sum_erase_conj_mul hS j j c
    simp only [hb, ↓reduceIte, zero_sub] at hB
    have hjc : ¬ j = c := fun h => hc h.symm
    simp only [hjc, ↓reduceIte, zero_sub] at hC
    have hsum : ∑ a ∈ Finset.univ.erase j, conj (redheffer S j z a b) * redheffer S j z a c =
        (∑ a ∈ Finset.univ.erase j, conj (S a b) * S a c) +
          z * S j c / (1 - z * S j j) *
            (∑ a ∈ Finset.univ.erase j, conj (S a b) * S a j) +
          conj (z * S j b / (1 - z * S j j)) *
            (∑ a ∈ Finset.univ.erase j, conj (S a j) * S a c) +
          conj (z * S j b / (1 - z * S j j)) * (z * S j c / (1 - z * S j j)) *
            (∑ a ∈ Finset.univ.erase j, conj (S a j) * S a j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := (Finset.mem_erase.mp ha).1
      rw [hab a b ha' hb, hab a c ha' hc]
      simp only [map_div₀, map_mul, map_add]
      ring
    rw [hsum, hA, hB, hC, hE, hjb b hb, hjb c hc]
    exact closed_alg_xx z (S j j) (S j b) (S j c) (portTrans z) _ hd ht htc

/-- (37.4): closing the open copy `(i, k₀)` with phase `z` is the Redheffer step on
the copy matrix, and the copy matrix of the updated aggregate matrix off the label. -/
theorem copyMatrix_close {ncp : ℕ} {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (ι × Fin ncp)} {i : ι} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A) (S : Matrix ι ι ℂ)
    (z : ℂ) {c c' : CopyIdx ι ncp} (hc : c ≠ (i, some k₀)) (hc' : c' ≠ (i, some k₀)) :
    copyMatrix τ (insert (i, k₀) A)
        (1 + closeAggregate S (copyP τ A i) i
          (closeGamma (copyMatrix τ A S (i, some k₀) (i, some k₀)) z)) c c' =
      redheffer (copyMatrix τ A S) (i, some k₀) z c c' := by
  have _ := hncp
  have hτ1' : τ ≤ 1 := hτ1.le
  have hp := copyP_nonneg hτ0 hτ1' A i
  rw [redheffer_offLabel _ _ z hc hc']
  generalize closeGamma (copyMatrix τ A S (i, some k₀) (i, some k₀)) z = γ
  rw [copyMatrix_apply τ (insert (i, k₀) A) (1 + closeAggregate S (copyP τ A i) i γ) c c',
    copyMatrix_apply τ A S c c', copyMatrix_apply τ A S c (i, some k₀),
    copyMatrix_apply τ A S (i, some k₀) c', Matrix.one_apply_ne hc, Matrix.one_apply_ne hc'.symm,
    add_sub_cancel_left]
  have hwa : ((copyIso τ A (i, some k₀) i : ℝ) : ℂ) * ((copyIso τ A (i, some k₀) i : ℝ) : ℂ) =
      (copyP τ A i : ℂ) := by
    rw [copyIso_some]
    simp only [ha, ite_false]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp]
  have h1 := congrArg (fun r : ℝ => (r : ℂ)) (copyIso_close hτ0 hτ1' ha hc)
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) (copyIso_close hτ0 hτ1' ha hc')
  simp only [Complex.ofReal_mul] at h1 h2
  rw [← h1, ← h2]
  simp only [closeAggregate]
  generalize ((copyIso τ (insert (i, k₀) A) c c.1 : ℝ) : ℂ) = wc
  generalize ((copyIso τ (insert (i, k₀) A) c' c'.1 : ℝ) : ℂ) = wc'
  generalize ((if c.1 = i then Real.sqrt (1 - copyP τ A i) else 1 : ℝ) : ℂ) = Ec
  generalize ((if c'.1 = i then Real.sqrt (1 - copyP τ A i) else 1 : ℝ) : ℂ) = Ec'
  linear_combination (-(wc * Ec * wc' * Ec' * γ * (S - 1) c.1 i * (S - 1) i c'.1)) * hwa

end Closure

section Survivors

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}

omit [Fintype ι] in
/-- `p_i ≤ 1/(n_cp τ)` (Section 37.2.2). -/
theorem copyP_le {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hncp : 0 < ncp)
    (A : Finset (ι × Fin ncp)) (i : ι) : copyP τ A i ≤ 1 / (ncp * τ) := by
  have hn : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 ≤ copyBeta τ ncp := div_nonneg (by linarith) hn.le
  have ht : τ ≤ copyT τ A i := by
    unfold copyT; nlinarith [(Nat.cast_nonneg (openCount A i) : (0 : ℝ) ≤ _)]
  unfold copyP
  calc copyBeta τ ncp / copyT τ A i ≤ copyBeta τ ncp / τ :=
        div_le_div_of_nonneg_left hβ hτ0 ht
    _ = (1 - τ) / (ncp * τ) := by unfold copyBeta; field_simp
    _ ≤ 1 / (ncp * τ) := by gcongr; linarith

omit [Fintype ι] in
/-- On the count event, `1 − ω_i ≤ 4e^{−T}` when `τ ≤ e^{−2T}` and `T ≥ 1`
(Section 37.2.2). -/
theorem copyOmega_ge {τ T : ℝ} (hτ0 : 0 < τ) (hτT : τ ≤ Real.exp (-(2 * T))) (hT : 1 ≤ T)
    (hncp : 0 < ncp) (A : Finset (ι × Fin ncp)) (i : ι)
    (hcount : (ncp : ℝ) * Real.exp (-T) / 2 ≤ openCount A i) :
    1 - copyOmega τ A i ≤ 4 * Real.exp (-T) := by
  have hn : (0 : ℝ) < ncp := by exact_mod_cast hncp
  set e := Real.exp (-T) with he
  have he0 : 0 < e := Real.exp_pos _
  have he2 : Real.exp (-(2 * T)) = e ^ 2 := by
    rw [he, sq, ← Real.exp_add]; ring_nf
  have hτh : τ ≤ 1 / 2 := by
    have h1 : Real.exp (-(2 * T)) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
    have h3 : (2 : ℝ) + 1 ≤ Real.exp 2 := Real.add_one_le_exp 2
    nlinarith [Real.exp_pos (-2)]
  set k := (openCount A i : ℝ) with hk
  have hX : (1 - τ) * e / 2 ≤ (1 - τ) / ncp * k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn]
    nlinarith
  have ht : copyT τ A i = τ + (1 - τ) / ncp * k := rfl
  have htpos : 0 < copyT τ A i := by
    rw [ht]; nlinarith
  have h1 : 1 - copyOmega τ A i = τ / copyT τ A i := by
    unfold copyOmega copyP
    rw [eq_div_iff htpos.ne', sub_mul, one_mul]
    rw [mul_assoc, div_mul_cancel₀ _ htpos.ne', ht]
    unfold copyBeta; ring
  rw [h1, div_le_iff₀ htpos, ht]
  nlinarith

end Survivors

end Anderson2D.Transmission
