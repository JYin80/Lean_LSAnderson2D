module

public import Anderson2D.Stage.ProcessE

/-!
# Per-join cells and the hypotheses (iii)–(iv)

The norm bound (iii) and the range condition (iv) for per-join correction families, the
subdivision cells with `CellGeom` at the scale of every join, and a correction family that
satisfies (i)–(iv).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Linear algebra of the installation -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every function is continuous on the finite spectrum of a real matrix. -/
private theorem cj_cont (A : Matrix ι ι ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  A.finite_real_spectrum.continuousOn f

/-- `h(A) = f(A)g(A)` for `h = fg`. -/
private theorem cj_cfc_mul (f g h : ℝ → ℝ) (hfg : ∀ t, h t = f t * g t)
    (A : Matrix ι ι ℝ) : cfc h A = cfc f A * cfc g A := by
  rw [show h = fun t => f t * g t from funext hfg]
  exact cfc_mul f g A (cj_cont A f) (cj_cont A g)

/-- A function of a real matrix is symmetric. -/
private theorem cj_cfc_symm (f : ℝ → ℝ) (A : Matrix ι ι ℝ) : (cfc f A)ᵀ = cfc f A := by
  have h : IsSelfAdjoint (cfc f A) := cfc_predicate f A
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact h.star_eq

omit [Fintype ι] [DecidableEq ι] in
/-- A real symmetric matrix is Hermitian. -/
private theorem cj_herm {A : Matrix ι ι ℝ} (hA : Aᵀ = A) : A.IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial]
  exact hA

/-- `f(A) = U diag(f(λ)) Uᵀ` in the orthonormal eigenbasis of a real symmetric `A`. -/
private theorem cj_cfc_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun k => f (hA.eigenvalues k)) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rfl

/-- The quadratic form of `f(A)` in the eigen-coordinates. -/
private theorem cj_cfc_quad {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (u : ι → ℝ) :
    u ⬝ᵥ (cfc f A *ᵥ u) = ∑ k, f (hA.eigenvalues k) *
      ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ u) k ^ 2 := by
  rw [cj_cfc_eq hA f, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Parseval identity in the orthonormal eigenbasis. -/
private theorem cj_parseval {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (u : ι → ℝ) :
    ∑ k, ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ u) k ^ 2 = ∑ x, u x ^ 2 := by
  have h := cj_cfc_quad hA (fun _ => 1) u
  rw [cfc_const_one ℝ A (show IsSelfAdjoint A from hA)] at h
  simp only [one_mulVec, one_mul] at h
  rw [← h]
  simp only [dotProduct, sq]

/-- A lower bound of `f` on the eigenvalues is a lower bound of the form of `f(A)`. -/
private theorem cj_le_cfc_quad {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ} {c : ℝ}
    (h : ∀ k, c ≤ f (hA.eigenvalues k)) (u : ι → ℝ) :
    c * ∑ x, u x ^ 2 ≤ u ⬝ᵥ (cfc f A *ᵥ u) := by
  rw [cj_cfc_quad hA, ← cj_parseval hA u, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h k) (sq_nonneg _)

/-- The eigenvectors have unit length. -/
private theorem cj_basis_sq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ι) :
    ∑ x, (hA.eigenvectorBasis k) x ^ 2 = 1 := by
  rw [← one_pow 2, ← hA.eigenvectorBasis.orthonormal.1 k, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

omit [DecidableEq ι] in
/-- A symmetric matrix moves across the dot product. -/
private theorem cj_dot_move {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (u v : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

omit [DecidableEq ι] in
/-- `Σ_x (Mw)_x² = wᵀMᵀMw`. -/
private theorem cj_sumsq (M : Matrix ι ι ℝ) (w : ι → ℝ) :
    ∑ x, (M *ᵥ w) x ^ 2 = w ⬝ᵥ ((Mᵀ * M) *ᵥ w) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

/-- The eigen-coordinate `k` of `v` is the pairing with the eigenvector `k`. -/
private theorem cj_coord {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (v : ι → ℝ) (k : ι) :
    ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ v) k = ⇑(hA.eigenvectorBasis k) ⬝ᵥ v := rfl

/-- If `PA = A` and `A ⪰ aP*P` with `a > 0`, every eigenvector of `A` either has eigenvalue `0`
and is killed by `P`, or has eigenvalue `≥ a` and is fixed by `P`. -/
private theorem cj_eig_dich {A P : Matrix ι ι ℝ} (hA : A.IsHermitian) (hPA : P * A = A)
    {a : ℝ} (ha : 0 < a) (hlow : ∀ u : ι → ℝ, a * ∑ x, (P *ᵥ u) x ^ 2 ≤ u ⬝ᵥ (A *ᵥ u))
    (k : ι) :
    (hA.eigenvalues k = 0 ∧ P *ᵥ ⇑(hA.eigenvectorBasis k) = 0) ∨
      (a ≤ hA.eigenvalues k ∧ P *ᵥ ⇑(hA.eigenvectorBasis k) = ⇑(hA.eigenvectorBasis k)) := by
  have hAe := hA.mulVec_eigenvectorBasis k
  have hs := cj_basis_sq hA k
  set e : ι → ℝ := ⇑(hA.eigenvectorBasis k) with he
  have hee : e ⬝ᵥ e = 1 := by rw [← hs]; simp only [dotProduct, sq]
  have hq : e ⬝ᵥ (A *ᵥ e) = hA.eigenvalues k := by
    rw [hAe, dotProduct_smul, hee, smul_eq_mul, mul_one]
  by_cases hμ : hA.eigenvalues k = 0
  · left
    refine ⟨hμ, ?_⟩
    have h1 := hlow e
    rw [hq, hμ] at h1
    have h2 : ∑ x, (P *ᵥ e) x ^ 2 = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun x _ => sq_nonneg _)
      by_contra hc
      push Not at hc
      nlinarith
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg ((P *ᵥ e) x))).1 h2
    funext x
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (h3 x (Finset.mem_univ x))
  · right
    have hPe : P *ᵥ e = e := by
      have h1 : P *ᵥ (A *ᵥ e) = A *ᵥ e := by rw [mulVec_mulVec, hPA]
      rw [hAe, mulVec_smul] at h1
      exact smul_right_injective (ι → ℝ) hμ h1
    refine ⟨?_, hPe⟩
    have h1 := hlow e
    rw [hq, hPe, hs, mul_one] at h1
    exact h1

/-- The eigen-coordinates of `Pw` for a symmetric `P`. -/
private theorem cj_coord_proj {A P : Matrix ι ι ℝ} (hA : A.IsHermitian) (hP : Pᵀ = P) (k : ι)
    (w : ι → ℝ) :
    ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ (P *ᵥ w)) k =
      (P *ᵥ ⇑(hA.eigenvectorBasis k)) ⬝ᵥ w := by
  rw [cj_coord, cj_dot_move hP]

/-- Lower bound of `f(A)` for `A` as in `cj_eig_dich`: `f(A) ⪰ cP*P` when `f ≥ c ≥ 0` on
`[a, ∞)` and `f(0) ≥ 0`. -/
private theorem cj_blk_lower {A P : Matrix ι ι ℝ} (hA : A.IsHermitian) (hP : Pᵀ = P)
    (hPA : P * A = A) {a : ℝ} (ha : 0 < a)
    (hlow : ∀ u : ι → ℝ, a * ∑ x, (P *ᵥ u) x ^ 2 ≤ u ⬝ᵥ (A *ᵥ u))
    {f : ℝ → ℝ} {c : ℝ} (hf0 : 0 ≤ f 0) (hf : ∀ t, a ≤ t → c ≤ f t)
    (w : ι → ℝ) : c * ∑ x, (P *ᵥ w) x ^ 2 ≤ w ⬝ᵥ (cfc f A *ᵥ w) := by
  rw [cj_cfc_quad hA, ← cj_parseval hA (P *ᵥ w), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [cj_coord_proj hA hP, cj_coord]
  rcases cj_eig_dich hA hPA ha hlow k with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h1, zero_dotProduct, h0]
    have := mul_nonneg hf0 (sq_nonneg (⇑(hA.eigenvectorBasis k) ⬝ᵥ w))
    simpa using this
  · rw [h1]
    exact mul_le_mul_of_nonneg_right (hf _ h0) (sq_nonneg _)

/-- Upper bound of `‖f(A)v‖` for `A` as in `cj_eig_dich`: `‖f(A)v‖² ≤ C‖Pv‖²` when `f(0) = 0`
and `f² ≤ C` on `[a, ∞)`. -/
private theorem cj_blk_upper {A P : Matrix ι ι ℝ} (hA : A.IsHermitian) (hP : Pᵀ = P)
    (hPA : P * A = A) {a : ℝ} (ha : 0 < a)
    (hlow : ∀ u : ι → ℝ, a * ∑ x, (P *ᵥ u) x ^ 2 ≤ u ⬝ᵥ (A *ᵥ u))
    {f : ℝ → ℝ} {C : ℝ} (hf0 : f 0 = 0) (hf : ∀ t, a ≤ t → f t ^ 2 ≤ C) (v : ι → ℝ) :
    ∑ x, (cfc f A *ᵥ v) x ^ 2 ≤ C * ∑ x, (P *ᵥ v) x ^ 2 := by
  rw [cj_sumsq, cj_cfc_symm, ← cj_cfc_mul f f (fun t => f t ^ 2) (fun t => sq (f t)),
    cj_cfc_quad hA, ← cj_parseval hA (P *ᵥ v), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [cj_coord_proj hA hP, cj_coord]
  rcases cj_eig_dich hA hPA ha hlow k with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h1, zero_dotProduct, h0, hf0]
    simp
  · rw [h1]
    exact mul_le_mul_of_nonneg_right (hf _ h0) (sq_nonneg _)

end General

/-! ### Cells -/

section Cells

variable {κ : Type*}

open Classical in
/-- `(π_iM)_xz = 1_{x ∈ i}M_xz`. -/
private theorem cj_proj_mul_apply (cell : Site l → κ) (i : κ)
    (M : Matrix (Site l) (Site l) ℝ) (x z : Site l) :
    (cellProj cell i * M) x z = if cell x = i then M x z else 0 := by
  simp [cellProj, diagonal_mul]

open Classical in
/-- `(Mπ_i)_xz = M_xz1_{z ∈ i}`. -/
private theorem cj_mul_proj_apply (cell : Site l → κ) (i : κ)
    (M : Matrix (Site l) (Site l) ℝ) (x z : Site l) :
    (M * cellProj cell i) x z = if cell z = i then M x z else 0 := by
  simp [cellProj, mul_diagonal]

open Classical in
/-- `(π_iv)_x = 1_{x ∈ i}v_x`. -/
private theorem cj_proj_mulVec_apply (cell : Site l → κ) (i : κ) (v : Site l → ℝ)
    (x : Site l) : (cellProj cell i *ᵥ v) x = if cell x = i then v x else 0 := by
  simp [cellProj, mulVec_diagonal]

/-- `π_i` is idempotent. -/
private theorem cj_proj_idem (cell : Site l → κ) (i : κ) :
    cellProj cell i * cellProj cell i = cellProj cell i := by
  classical
  ext x z
  rw [cj_proj_mul_apply]
  split_ifs with h
  · rfl
  · simp [cellProj, diagonal_apply, h]

omit [NeZero l] in
/-- `π_i` is symmetric. -/
private theorem cj_proj_symm (cell : Site l → κ) (i : κ) :
    (cellProj cell i)ᵀ = cellProj cell i := by
  unfold cellProj
  exact diagonal_transpose _

open Classical in
/-- The projections of the cells that contain a site sum to the identity. -/
private theorem cj_proj_sum (cell : Site l → κ) :
    ∑ i ∈ Finset.univ.image cell, cellProj cell i = 1 := by
  ext x z
  rw [Matrix.sum_apply]
  by_cases hxz : x = z
  · subst hxz
    have hx : cell x ∈ Finset.univ.image cell := Finset.mem_image_of_mem cell (Finset.mem_univ x)
    simp only [cellProj, diagonal_apply_eq, Matrix.one_apply_eq]
    rw [Finset.sum_ite_eq]
    simp [hx]
  · simp [cellProj, diagonal_apply_ne _ hxz, Matrix.one_apply_ne hxz]

/-- `cellBlock` is the compression `π_iXπ_i`. -/
private theorem cj_cellBlock_eq (cell : Site l → κ) (i : κ)
    (X : Matrix (Site l) (Site l) ℝ) :
    cellBlock cell i X = cellProj cell i * X * cellProj cell i := by
  classical
  ext x z
  rw [cj_mul_proj_apply, cj_proj_mul_apply]
  unfold cellBlock
  by_cases hx : cell x = i <;> by_cases hz : cell z = i <;> simp [hx, hz]

/-- The compression `π_iXπ_i` is supported on the block of the cell `i`. -/
private theorem cj_cellBlock_blk (cell : Site l → κ) (i : κ)
    (X : Matrix (Site l) (Site l) ℝ) :
    cellProj cell i * cellBlock cell i X = cellBlock cell i X ∧
      cellBlock cell i X * cellProj cell i = cellBlock cell i X := by
  rw [cj_cellBlock_eq]
  constructor
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cj_proj_idem]
  · rw [Matrix.mul_assoc, cj_proj_idem]

/-- A function with `f(0) = 0` of a matrix supported on the block of the cell `i` is supported on
that block. -/
private theorem cj_blk_cfc (cell : Site l → κ) (i : κ) {f : ℝ → ℝ} (hf : f 0 = 0)
    {X : Matrix (Site l) (Site l) ℝ} (hl : cellProj cell i * X = X)
    (hr : X * cellProj cell i = X) :
    cellProj cell i * cfc f X = cfc f X ∧ cfc f X * cellProj cell i = cfc f X := by
  by_cases hX : IsSelfAdjoint X
  · have hdiv : ∀ t : ℝ, f t = t * (f t / t) := fun t => by
      by_cases ht : t = 0
      · simp [ht, hf]
      · field_simp
    have hdiv' : ∀ t : ℝ, f t = f t / t * t := fun t => by rw [mul_comm]; exact hdiv t
    have e1 : cfc f X = X * cfc (fun t => f t / t) X := by
      rw [cj_cfc_mul (fun t => t) (fun t => f t / t) f hdiv, cfc_id' ℝ X hX]
    have e2 : cfc f X = cfc (fun t => f t / t) X * X := by
      rw [cj_cfc_mul (fun t => f t / t) (fun t => t) f hdiv', cfc_id' ℝ X hX]
    constructor
    · rw [e1, ← Matrix.mul_assoc, hl]
    · rw [e2, Matrix.mul_assoc, hr]
  · rw [cfc_apply_of_not_predicate X hX]
    simp

/-- Vectors supported on the cells: the squared norm of their sum over the cells is the sum of
their squared norms. -/
private theorem cj_sumsq_cells (cell : Site l → κ) [DecidableEq κ]
    (a : κ → Site l → ℝ) (ha : ∀ i x, cell x ≠ i → a i x = 0) :
    ∑ x, (∑ i ∈ Finset.univ.image cell, a i) x ^ 2 =
      ∑ i ∈ Finset.univ.image cell, ∑ x, a i x ^ 2 := by
  rw [Finset.sum_comm (s := Finset.univ.image cell)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : cell x ∈ Finset.univ.image cell := Finset.mem_image_of_mem cell (Finset.mem_univ x)
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (cell x) hx
      (fun j _ hj => ha j x (Ne.symm hj)),
    Finset.sum_eq_single_of_mem (cell x) hx
      (fun j _ hj => by rw [ha j x (Ne.symm hj)]; ring)]

/-- `‖π_iv‖ ≤ ‖v‖`. -/
private theorem cj_proj_sumsq_le (cell : Site l → κ) (i : κ) (v : Site l → ℝ) :
    ∑ x, (cellProj cell i *ᵥ v) x ^ 2 ≤ ∑ x, v x ^ 2 := by
  classical
  refine Finset.sum_le_sum fun x _ => ?_
  rw [cj_proj_mulVec_apply]
  split_ifs
  · rfl
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg _

end Cells

/-- A real operator bound holds for the complexified matrix. -/
private theorem cj_opNormLe_of_real {M : Matrix (Site l) (Site l) ℝ} {t : ℝ}
    (h : ∀ v : Site l → ℝ, ∑ x, (M *ᵥ v) x ^ 2 ≤ t ^ 2 * ∑ x, v x ^ 2) :
    OpNormLe (M.map Complex.ofReal) t := by
  intro z
  have hre : ∀ x, ((M.map Complex.ofReal) *ᵥ z) x =
      (((M *ᵥ fun y => (z y).re) x : ℝ) : ℂ) +
        (((M *ᵥ fun y => (z y).im) x : ℝ) : ℂ) * Complex.I := by
    intro x
    simp only [mulVec, dotProduct, Matrix.map_apply]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    conv_lhs => rw [← Complex.re_add_im (z y)]
    ring
  have hn : ∀ (a b : ℝ), ‖((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  have hz : ∀ y, ‖z y‖ ^ 2 = (z y).re ^ 2 + (z y).im ^ 2 := by
    intro y
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [hre, hn, hz, Finset.sum_add_distrib, mul_add]
  exact add_le_add (h _) (h _)

/-- `‖L‖ ≤ C_J‖G⁻¹‖/β` for `L = Re C⁻¹`, `C = β[√y]G[√y]`, when `C_J⁻¹ ≤ y ≤ C_J`. -/
private theorem cj_realL_le (d : RespData l) {CJ B : ℝ} (hβ : 0 < d.β) (hCJ : 0 < CJ)
    (hy : ∀ x, CJ⁻¹ ≤ d.y x ∧ d.y x ≤ CJ) (hG : OpNormLe d.G⁻¹ B) (u : Site l → ℝ) :
    ∑ x, (realL d *ᵥ u) x ^ 2 ≤ (CJ * B / d.β) ^ 2 * ∑ x, u x ^ 2 := by
  have hyp : ∀ x, 0 < d.y x := fun x => lt_of_lt_of_le (inv_pos.2 hCJ) (hy x).1
  set σ : Site l → ℂ := fun x => ((Real.sqrt (d.y x) : ℝ) : ℂ) with hσ
  have hσ0 : ∀ x, σ x ≠ 0 := fun x => by
    simp only [hσ, ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.2 (hyp x)).ne'
  have hβc : (d.β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hdinv : ∀ v : Site l → ℂ, (∀ x, v x ≠ 0) →
      (diagonal v)⁻¹ = diagonal (fun x => (v x)⁻¹) := fun v hv => by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal]
    ext x z
    by_cases hxz : x = z
    · subst hxz; simp [inv_mul_cancel₀ (hv x)]
    · simp [hxz]
  have hC : d.C = diagonal (fun x => (d.β : ℂ) * σ x) * d.G * diagonal σ := by
    ext a b
    simp [RespData.C, diagonal_mul, mul_diagonal, hσ]
  have hCi : d.C⁻¹ = diagonal (fun x => (σ x)⁻¹) * d.G⁻¹ *
      diagonal (fun x => ((d.β : ℂ) * σ x)⁻¹) := by
    rw [hC, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hdinv σ hσ0,
      hdinv _ (fun x => mul_ne_zero hβc (hσ0 x)), Matrix.mul_assoc]
  set w : Site l → ℂ := fun z => ((d.β : ℂ) * σ z)⁻¹ * (u z : ℂ) with hw
  have hLx : ∀ x, (realL d *ᵥ u) x = ((σ x)⁻¹ * (d.G⁻¹ *ᵥ w) x).re := fun x => by
    have e : ∀ z, (d.C⁻¹ x z).re * u z = ((d.C⁻¹ x z) * (u z : ℂ)).re := fun z => by
      simp [Complex.mul_re]
    simp only [realL, mulVec, dotProduct, of_apply, e]
    rw [← Complex.re_sum, hCi]
    congr 1
    simp only [mul_diagonal, diagonal_mul, hw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  have hσn' : ∀ x, ‖σ x‖ ^ 2 = d.y x := fun x => by
    rw [hσ]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (hyp x).le
  have hσn : ∀ x, ‖(σ x)⁻¹‖ ^ 2 = (d.y x)⁻¹ := fun x => by rw [norm_inv, inv_pow, hσn']
  have hwn : ∀ z, ‖w z‖ ^ 2 = (d.β ^ 2)⁻¹ * (d.y z)⁻¹ * u z ^ 2 := fun z => by
    simp only [hw, norm_mul, norm_inv, mul_pow, inv_pow, hσn', Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    ring
  have h1 : ∀ x, (realL d *ᵥ u) x ^ 2 ≤ CJ * ‖(d.G⁻¹ *ᵥ w) x‖ ^ 2 := fun x => by
    rw [hLx x]
    have hre : ((σ x)⁻¹ * (d.G⁻¹ *ᵥ w) x).re ^ 2 ≤ ‖(σ x)⁻¹ * (d.G⁻¹ *ᵥ w) x‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    refine hre.trans ?_
    rw [norm_mul, mul_pow, hσn x]
    have hyx : (d.y x)⁻¹ ≤ CJ := by
      rw [inv_le_comm₀ (hyp x) hCJ]; exact (hy x).1
    exact mul_le_mul_of_nonneg_right hyx (sq_nonneg _)
  have h2 := hG w
  have h3 : ∑ z, ‖w z‖ ^ 2 ≤ (d.β ^ 2)⁻¹ * CJ * ∑ z, u z ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [hwn z]
    have hyz : (d.y z)⁻¹ ≤ CJ := by
      rw [inv_le_comm₀ (hyp z) hCJ]; exact (hy z).1
    have : 0 ≤ (d.β ^ 2)⁻¹ := by positivity
    nlinarith [sq_nonneg (u z), mul_le_mul_of_nonneg_left hyz this]
  calc ∑ x, (realL d *ᵥ u) x ^ 2 ≤ ∑ x, CJ * ‖(d.G⁻¹ *ᵥ w) x‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = CJ * ∑ x, ‖(d.G⁻¹ *ᵥ w) x‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ CJ * (B ^ 2 * ((d.β ^ 2)⁻¹ * CJ * ∑ z, u z ^ 2)) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
    _ = (CJ * B / d.β) ^ 2 * ∑ x, u x ^ 2 := by
        field_simp

/-- `2^{.3675} ≤ 1.3`. -/
private theorem cj_two_rpow : (2 : ℝ) ^ (0.3675 : ℝ) ≤ 1.3 := by
  have h1 : (2 : ℝ) ^ (0.3675 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) * ((8 : ℕ) : ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ ((3 : ℝ) * ((8 : ℕ) : ℝ)⁻¹) =
      ((2 : ℝ) ^ (3 : ℕ)) ^ (((8 : ℕ) : ℝ)⁻¹) := by
    rw [Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : ((2 : ℝ) ^ (3 : ℕ)) ^ (((8 : ℕ) : ℝ)⁻¹) ≤
      ((1.3 : ℝ) ^ (8 : ℕ)) ^ (((8 : ℕ) : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  rw [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at h3
  linarith

/-- The constant of the norm clause of (15.2) [co:rank]:
`δβC_J(1 + X²)^{.3675} ≤ 1.3C_J^{1.735}𝔟^{.735d}δβ^{.265}` for
`X = C_J𝔟^d/β`, written with `λ = ((1 + X²)^{−.49})^{3/4}/(βC_J)`. -/
private theorem cj_const {β CJ 𝔟 δ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hCJ : 1 ≤ CJ)
    (h𝔟 : 1 ≤ 𝔟) (hδ : 0 < δ) :
    δ / (((1 + (CJ * 𝔟 ^ dExp / β) ^ 2) ^ (-(0.98 : ℝ) / 2)) ^ (3 / 4 : ℝ) / (β * CJ)) ≤
      1.3 * CJ ^ (1.735 : ℝ) * 𝔟 ^ (0.735 * dExp) * δ * β ^ (0.265 : ℝ) := by
  have hCJ0 : 0 < CJ := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hbd : 1 ≤ 𝔟 ^ dExp := Real.one_le_rpow h𝔟 (by norm_num [dExp])
  set X := CJ * 𝔟 ^ dExp / β with hX
  have hX1 : 1 ≤ X := by
    rw [hX, le_div_iff₀ hβ0]
    nlinarith
  have hX0 : 0 < X := by linarith
  have e1 : ((1 + X ^ 2) ^ (-(0.98 : ℝ) / 2)) ^ (3 / 4 : ℝ) = ((1 + X ^ 2) ^ (0.3675 : ℝ))⁻¹ := by
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
    norm_num
  have e2 : (1 + X ^ 2) ^ (0.3675 : ℝ) ≤ (2 : ℝ) ^ (0.3675 : ℝ) * X ^ (0.735 : ℝ) := by
    have h1 : (1 + X ^ 2) ^ (0.3675 : ℝ) ≤ (2 * X ^ 2) ^ (0.3675 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
    have e : (X ^ 2) ^ (0.3675 : ℝ) = X ^ (0.735 : ℝ) := by
      rw [← Real.rpow_natCast X 2, ← Real.rpow_mul hX0.le]
      norm_num
    rw [Real.mul_rpow (by norm_num) (by positivity), e] at h1
    exact h1
  have e3 : X ^ (0.735 : ℝ) = CJ ^ (0.735 : ℝ) * 𝔟 ^ (0.735 * dExp) / β ^ (0.735 : ℝ) := by
    rw [hX, Real.div_rpow (by positivity) hβ0.le, Real.mul_rpow hCJ0.le (by positivity),
      ← Real.rpow_mul h𝔟0.le, mul_comm dExp]
  have e4 : CJ ^ (1.735 : ℝ) = CJ * CJ ^ (0.735 : ℝ) := by
    rw [show (1.735 : ℝ) = 1 + 0.735 by norm_num, Real.rpow_add hCJ0, Real.rpow_one]
  have e5 : β ^ (0.265 : ℝ) = β / β ^ (0.735 : ℝ) := by
    rw [show (0.265 : ℝ) = 1 - 0.735 by norm_num, Real.rpow_sub hβ0, Real.rpow_one]
  have hp : 0 < (1 + X ^ 2) ^ (0.3675 : ℝ) := by positivity
  have hb735 : 0 < β ^ (0.735 : ℝ) := by positivity
  rw [e1, e4, e5]
  have lhs : δ / (((1 + X ^ 2) ^ (0.3675 : ℝ))⁻¹ / (β * CJ)) =
      δ * β * CJ * (1 + X ^ 2) ^ (0.3675 : ℝ) := by
    field_simp
  rw [lhs]
  have h2 := cj_two_rpow
  have hXp : 0 ≤ X ^ (0.735 : ℝ) := by positivity
  calc δ * β * CJ * (1 + X ^ 2) ^ (0.3675 : ℝ)
      ≤ δ * β * CJ * ((2 : ℝ) ^ (0.3675 : ℝ) * X ^ (0.735 : ℝ)) := by gcongr
    _ ≤ δ * β * CJ * (1.3 * X ^ (0.735 : ℝ)) := by gcongr
    _ = 1.3 * (CJ * CJ ^ (0.735 : ℝ)) * 𝔟 ^ (0.735 * dExp) * δ * (β / β ^ (0.735 : ℝ)) := by
        rw [e3]
        field_simp

/-- (iii) from `AllowedAt'`, at states where `L = Re C⁻¹` is symmetric. -/
theorem stageCorrE'_normLe {Ω κ : Type*} (c : StageCorr' l Ω κ) (Pre : Ω → ℕ → RespData l)
    (𝔟 CJ : ℝ) (N : ℕ) (h𝔟 : 1 ≤ 𝔟) (hCJ : 1 ≤ CJ)
    (hβ : ∀ j ω, j ≤ N → 0 < (Pre ω j).β ∧ (Pre ω j).β ≤ 1)
    (hL : ∀ j ω, j ≤ N → (realL (Pre ω j)).IsSymm)
    (hA : ∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (Pre ω j)) :
    CorrNormLe Pre (stageCorrE' c) 𝔟 CJ N := by
  classical
  intro j ω hj hy hG
  obtain ⟨hβ0, hβ1⟩ := hβ j ω hj
  have hAl := hA j ω hj
  have hLs := hL j ω hj
  set d := Pre ω j with hd
  set cell := c.cell j with hcell
  set δ := 𝔟 ^ (-bcExp) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos (by linarith) _
  have hCJ0 : 0 < CJ := by linarith
  have hyp : ∀ x, 0 < d.y x := fun x => lt_of_lt_of_le (inv_pos.2 hCJ0) (hy x).1
  set X := CJ * 𝔟 ^ dExp / d.β with hX
  -- `‖L‖ ≤ X` and the eigenvalues of `L`
  have hLn : ∀ u, ∑ x, (realL d *ᵥ u) x ^ 2 ≤ X ^ 2 * ∑ x, u x ^ 2 :=
    cj_realL_le d hβ0 hCJ0 hy hG
  have hLh : (realL d).IsHermitian := cj_herm hLs
  have hev : ∀ k, hLh.eigenvalues k ^ 2 ≤ X ^ 2 := fun k => by
    have h1 := hLn ⇑(hLh.eigenvectorBasis k)
    rw [hLh.mulVec_eigenvectorBasis k] at h1
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, cj_basis_sq hLh k,
      mul_one] at h1
    exact h1
  -- the lower bound of `dpow .98 L`
  set a := (1 + X ^ 2) ^ (-(0.98 : ℝ) / 2) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hDd : ∀ u, a * ∑ x, u x ^ 2 ≤ u ⬝ᵥ (dpow 0.98 (realL d) *ᵥ u) :=
    cj_le_cfc_quad hLh (f := fun t : ℝ => (1 + t ^ 2) ^ (-(0.98 : ℝ) / 2))
      (fun k => Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hev k]) (by norm_num))
  have hDdt : (dpow 0.98 (realL d))ᵀ = dpow 0.98 (realL d) := cj_cfc_symm _ _
  -- the scale `λ` of the metric blocks
  set lam := a ^ (3 / 4 : ℝ) / (d.β * CJ) with hlam
  have hlam0 : 0 < lam := by positivity
  set g : ℝ → ℝ := fun t => (Real.sqrt t)⁻¹ with hg
  -- one cell
  have hcellb : ∀ i (v : Site l → ℝ),
      ∑ x, (install (cellBlock cell i (c.V j ω i))
        ((1 / 2 : ℝ) • (c.Φ j ω i + (c.Φ j ω i)ᵀ)) *ᵥ v) x ^ 2 ≤
          (δ / lam) ^ 2 * ∑ x, (cellProj cell i *ᵥ v) x ^ 2 ∧
      ∀ x, cell x ≠ i → (install (cellBlock cell i (c.V j ω i))
        ((1 / 2 : ℝ) • (c.Φ j ω i + (c.Φ j ω i)ᵀ)) *ᵥ v) x = 0 := by
    intro i v
    obtain ⟨⟨hΦt, hΦn⟩, -, hown⟩ := hAl i
    set P := cellProj cell i with hP
    have hPt : Pᵀ = P := cj_proj_symm cell i
    -- the block of `dpow`
    set B := cellBlock cell i (dpow 0.98 (realL d)) with hB
    have hBe : B = P * dpow 0.98 (realL d) * P := cj_cellBlock_eq cell i _
    have hBt : Bᵀ = B := by
      rw [hBe, Matrix.transpose_mul, Matrix.transpose_mul, hPt, hDdt, Matrix.mul_assoc]
    have hBh : B.IsHermitian := cj_herm hBt
    have hPB : P * B = B := (cj_cellBlock_blk cell i _).1
    have hBlow : ∀ u, a * ∑ x, (P *ᵥ u) x ^ 2 ≤ u ⬝ᵥ (B *ᵥ u) := fun u => by
      rw [hBe, ← mulVec_mulVec, ← mulVec_mulVec, cj_dot_move hPt]
      exact hDd (P *ᵥ u)
    -- the copy `Z_i`
    set Z := cellZ d cell i with hZ
    have hZlow : ∀ w, a ^ (3 / 4 : ℝ) * ∑ x, (P *ᵥ w) x ^ 2 ≤ w ⬝ᵥ (Z *ᵥ w) :=
      cj_blk_lower hBh hPt hPB ha0 hBlow (f := fun t : ℝ => t ^ (3 / 4 : ℝ))
        (by simp) (fun t ht => Real.rpow_le_rpow ha0.le ht (by norm_num))
    have hZt : Zᵀ = Z := cj_cfc_symm _ _
    -- the metric block `W_i`
    set W := cellBlock cell i (c.V j ω i) with hW
    set Dm : Matrix (Site l) (Site l) ℝ :=
      diagonal (fun x => (Real.sqrt (d.β * d.y x))⁻¹) with hDm
    have hDmt : Dmᵀ = Dm := diagonal_transpose _
    have hM : cellMetric (fun _ : Unit => fun x => Real.sqrt (d.β * d.y x)) (fun _ => Z) =
        Dm * Z * Dm := by
      ext x z
      simp only [cellMetric, of_apply, Finset.univ_unique, Finset.sum_singleton, hDm,
        diagonal_mul, mul_diagonal]
      field_simp
    have hown' : (W - Dm * Z * Dm).PosSemidef := by
      unfold OwnCopyLe at hown
      rw [hM] at hown
      exact hown
    have hWq : ∀ u, (Dm *ᵥ u) ⬝ᵥ (Z *ᵥ (Dm *ᵥ u)) ≤ u ⬝ᵥ (W *ᵥ u) := fun u => by
      have h := hown'.dotProduct_mulVec_nonneg u
      rw [star_trivial, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec,
        cj_dot_move hDmt] at h
      linarith
    have hWh : W.IsHermitian := by
      have h1 := hown'.isHermitian
      have h2 : (Dm * Z * Dm).IsHermitian := by
        apply cj_herm
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hDmt, hZt, Matrix.mul_assoc]
      simpa using h1.add h2
    have hPW : P * W = W := (cj_cellBlock_blk cell i _).1
    have hWlow : ∀ u, lam * ∑ x, (P *ᵥ u) x ^ 2 ≤ u ⬝ᵥ (W *ᵥ u) := fun u => by
      refine le_trans ?_ ((hZlow (Dm *ᵥ u)).trans (hWq u))
      have hterm : ∀ x, (P *ᵥ u) x ^ 2 ≤ (d.β * CJ) * (P *ᵥ (Dm *ᵥ u)) x ^ 2 := fun x => by
        rw [cj_proj_mulVec_apply, cj_proj_mulVec_apply]
        split_ifs
        · have hy0 := hyp x
          have hy0' := hy0.ne'
          have hβ0' := hβ0.ne'
          rw [hDm, mulVec_diagonal, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
          rw [show d.β * CJ * ((d.β * d.y x)⁻¹ * u x ^ 2) = (CJ / d.y x) * u x ^ 2 by
            field_simp]
          have : 1 ≤ CJ / d.y x := by rw [le_div_iff₀ hy0]; linarith [(hy x).2]
          nlinarith [sq_nonneg (u x)]
        · simp
      calc lam * ∑ x, (P *ᵥ u) x ^ 2 ≤ lam * ∑ x, (d.β * CJ) * (P *ᵥ (Dm *ᵥ u)) x ^ 2 := by
            gcongr with x
            exact hterm x
        _ = a ^ (3 / 4 : ℝ) * ∑ x, (P *ᵥ (Dm *ᵥ u)) x ^ 2 := by
            have hβ0' := hβ0.ne'
            have hCJ0' := hCJ0.ne'
            rw [← Finset.mul_sum, hlam]
            field_simp
    -- `W_i^{−1/2}`
    set G := cfc g W with hGd
    have hGup : ∀ v, ∑ x, (G *ᵥ v) x ^ 2 ≤ lam⁻¹ * ∑ x, (P *ᵥ v) x ^ 2 :=
      cj_blk_upper hWh hPt hPW hlam0 hWlow (f := g) (by simp [hg]) (fun t ht => by
        have ht0 : 0 < t := lt_of_lt_of_le hlam0 ht
        simp only [hg, inv_pow, Real.sq_sqrt ht0.le]
        exact inv_anti₀ hlam0 ht)
    have hPG : P * G = G :=
      (cj_blk_cfc cell i (f := g) (by simp [hg]) hPW (cj_cellBlock_blk cell i _).2).1
    have hΨ : (1 / 2 : ℝ) • (c.Φ j ω i + (c.Φ j ω i)ᵀ) = c.Φ j ω i := by
      have h : (c.Φ j ω i)ᵀ = c.Φ j ω i := hΦt
      rw [h, ← two_smul ℝ (c.Φ j ω i), smul_smul]
      norm_num
    have hE : ∀ v, install W ((1 / 2 : ℝ) • (c.Φ j ω i + (c.Φ j ω i)ᵀ)) *ᵥ v =
        G *ᵥ (c.Φ j ω i *ᵥ (G *ᵥ v)) := fun v => by
      rw [hΨ]
      simp only [install, mulVec_mulVec, Matrix.mul_assoc]
      rfl
    refine ⟨?_, fun x hx => ?_⟩
    · rw [hE]
      calc ∑ x, (G *ᵥ (c.Φ j ω i *ᵥ (G *ᵥ v))) x ^ 2
          ≤ lam⁻¹ * ∑ x, (P *ᵥ (c.Φ j ω i *ᵥ (G *ᵥ v))) x ^ 2 := hGup _
        _ ≤ lam⁻¹ * ∑ x, (c.Φ j ω i *ᵥ (G *ᵥ v)) x ^ 2 :=
            mul_le_mul_of_nonneg_left (cj_proj_sumsq_le cell i _) (by positivity)
        _ ≤ lam⁻¹ * (δ ^ 2 * ∑ x, (G *ᵥ v) x ^ 2) :=
            mul_le_mul_of_nonneg_left (hΦn _) (by positivity)
        _ ≤ lam⁻¹ * (δ ^ 2 * (lam⁻¹ * ∑ x, (P *ᵥ v) x ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hGup v) (by positivity))
              (by positivity)
        _ = (δ / lam) ^ 2 * ∑ x, (P *ᵥ v) x ^ 2 := by
            field_simp
    · rw [hE, ← hPG, ← mulVec_mulVec, cj_proj_mulVec_apply]
      simp [hx]
  -- the sum over the cells
  have hreal : ∀ v : Site l → ℝ, ∑ x, (stageCorrE' c j ω *ᵥ v) x ^ 2 ≤
      (δ / lam) ^ 2 * ∑ x, v x ^ 2 := by
    intro v
    have e1 : stageCorrE' c j ω *ᵥ v = ∑ i ∈ Finset.univ.image cell,
        install (cellBlock cell i (c.V j ω i)) ((1 / 2 : ℝ) • (c.Φ j ω i + (c.Φ j ω i)ᵀ)) *ᵥ v := by
      unfold stageCorrE'
      rw [sum_mulVec]
    have e2 : v = ∑ i ∈ Finset.univ.image cell, cellProj cell i *ᵥ v := by
      rw [← sum_mulVec, cj_proj_sum, one_mulVec]
    rw [e1, cj_sumsq_cells cell _ (fun i x hx => (hcellb i v).2 x hx)]
    conv_rhs => rw [e2, cj_sumsq_cells cell _ (fun i x hx => by
      rw [cj_proj_mulVec_apply]; simp [hx])]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hcellb i v).1
  -- the constant
  have hK : δ / lam ≤ 1.3 * CJ ^ (1.735 : ℝ) * 𝔟 ^ (0.735 * dExp) * δ * d.β ^ (0.265 : ℝ) :=
    cj_const hβ0 hβ1 hCJ h𝔟 hδ0
  refine cj_opNormLe_of_real fun v => (hreal v).trans ?_
  have h0 : 0 ≤ δ / lam := by positivity
  gcongr

/-- (iv) from the diameter half of `CellGeom` at every join. -/
theorem stageCorrE'_range {Ω κ : Type*} (c : StageCorr' l Ω κ) (Pre : Ω → ℕ → RespData l)
    (Cc : ℝ) (N : ℕ) (hG : ∀ j ω, j ≤ N → CellGeom (Pre ω j) (c.cell j) Cc) :
    CorrRange Pre (stageCorrE' c) Cc N := by
  classical
  intro j ω hj x z hxz
  have hGj := hG j ω hj
  unfold CellGeom at hGj
  refine hGj.1 x z ?_
  by_contra hne
  apply hxz
  unfold stageCorrE'
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hb := cj_cellBlock_blk (c.cell j) i (c.V j ω i)
  have hG' := cj_blk_cfc (c.cell j) i (f := fun t : ℝ => (Real.sqrt t)⁻¹) (by simp) hb.1 hb.2
  set P := cellProj (c.cell j) i
  set G := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (cellBlock (c.cell j) i (c.V j ω i))
  set Ψ := (1 / 2 : ℝ) • (c.Φ j ω i + (c.Φ j ω i)ᵀ)
  have e : install (cellBlock (c.cell j) i (c.V j ω i)) Ψ = P * (G * Ψ * G) * P := by
    calc install (cellBlock (c.cell j) i (c.V j ω i)) Ψ = G * Ψ * G := rfl
      _ = (P * G) * Ψ * (G * P) := by rw [hG'.1, hG'.2]
      _ = P * (G * Ψ * G) * P := by simp only [Matrix.mul_assoc]
  rw [e, cj_mul_proj_apply, cj_proj_mul_apply]
  split_ifs with h1 h2
  · exact absurd (h2.trans h1.symm) hne
  · rfl
  · rfl

/-! ### Per-join §17 cells with `CellGeom` at every join -/

/-- The §17 subdivision with `p` parts per axis: the product of `p` nearly equal arcs. -/
def arcCell (l : ℕ) [NeZero l] (p : ℕ) : Site l → ℕ × ℕ :=
  fun x => (x.1.val * p / l, x.2.val * p / l)

/-- Two points of one of the `p` arcs of a cyclic factor are at cyclic distance `< l/p`. -/
private theorem cj_arc_diam {p : ℕ} (a b : ZMod l) (h : a.val * p / l = b.val * p / l) :
    ((cyclicDist a b : ℕ) : ℝ) * p < l := by
  have key : ∀ a b : ZMod l, b.val ≤ a.val → a.val * p / l = b.val * p / l →
      ((cyclicDist a b : ℕ) : ℝ) * p < l := by
    intro a b hba h
    have hd : cyclicDist a b ≤ a.val - b.val := by
      unfold cyclicDist
      rw [ZMod.val_sub hba]
      exact min_le_left _ _
    have hA := Nat.div_add_mod (a.val * p) l
    have hAl := Nat.mod_lt (a.val * p) (NeZero.pos l)
    have hB := Nat.div_mul_le_self (b.val * p) l
    rw [h] at hA
    have hm : b.val * p ≤ a.val * p := Nat.mul_le_mul_right p hba
    have h3 : (a.val - b.val) * p < l := by
      rw [Nat.sub_mul]
      generalize a.val * p = A at *
      generalize b.val * p = B at *
      generalize B / l = q at *
      rw [Nat.mul_comm] at hB
      omega
    calc ((cyclicDist a b : ℕ) : ℝ) * p ≤ ((a.val - b.val : ℕ) : ℝ) * p := by
          gcongr
      _ < l := by exact_mod_cast h3
  rcases le_total b.val a.val with hba | hab
  · exact key a b hba h
  · have := key b a hab h.symm
    rwa [cyclicDist, min_comm] at this

/-- The part index of a point of the cyclic arc of radius `T` about `c` is the residue mod `p`
of an integer between `⌊(c − T)p/l⌋` and `⌊(c + T)p/l⌋`. -/
private theorem cj_arc_mem {p : ℕ} (hp : 0 < p) (c a : ZMod l) (T : ℕ)
    (h : cyclicDist c a ≤ T) :
    a.val * p / l ∈ (Finset.Icc (((c.val : ℤ) - T) * p / l) (((c.val : ℤ) + T) * p / l)).image
      (fun m : ℤ => (m % p).toNat) := by
  obtain ⟨n, hn1, hn2, hna⟩ : ∃ n : ℤ, (c.val : ℤ) - T ≤ n ∧ n ≤ c.val + T ∧
      ((n : ZMod l) = a) := by
    unfold cyclicDist at h
    rcases min_le_iff.1 h with h1 | h1
    · refine ⟨c.val - (c - a).val, by omega, by omega, ?_⟩
      push_cast
      simp [ZMod.natCast_val, ZMod.cast_id]
    · refine ⟨c.val + (a - c).val, by omega, by omega, ?_⟩
      push_cast
      simp [ZMod.natCast_val, ZMod.cast_id]
  have hav : (a.val : ℤ) = n % l := by
    rw [← hna, ZMod.val_intCast]
  have hl : (0 : ℤ) < l := by exact_mod_cast NeZero.pos l
  have hp' : (0 : ℤ) ≤ p := by positivity
  rw [Finset.mem_image]
  refine ⟨n * p / l, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · exact Int.ediv_le_ediv hl (mul_le_mul_of_nonneg_right hn1 hp')
  · exact Int.ediv_le_ediv hl (mul_le_mul_of_nonneg_right hn2 hp')
  · have e : n = n % l + l * (n / l) := by rw [Int.emod_def]; ring
    have e2 : n * p / l = (n % l) * p / l + (n / l) * p := by
      conv_lhs => rw [e]
      rw [add_mul, show (l : ℤ) * (n / l) * p = ((n / l) * p) * l by ring,
        Int.add_mul_ediv_right _ _ hl.ne']
    rw [e2, ← hav, Int.add_mul_emod_self_right]
    have h0 : (0 : ℤ) ≤ (a.val : ℤ) * p / l := Int.ediv_nonneg (by positivity) hl.le
    have h1 : (a.val : ℤ) * p / l < p := by
      rw [Int.ediv_lt_iff_lt_mul hl]
      have : (a.val : ℤ) < l := by exact_mod_cast ZMod.val_lt a
      nlinarith
    rw [Int.emod_eq_of_lt h0 h1]
    have : ((a.val : ℤ) * p / l) = ((a.val * p / l : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.toNat_natCast]

/-- The number of part indices met by a cyclic arc of radius `T` is at most `2Tp/l + 2`. -/
private theorem cj_arc_card {p : ℕ} (c : ZMod l) (T : ℕ) :
    ((((Finset.Icc (((c.val : ℤ) - T) * p / l) (((c.val : ℤ) + T) * p / l)).image
      (fun m : ℤ => (m % p).toNat)).card : ℕ) : ℝ) ≤ 2 * T * p / l + 2 := by
  refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
  rw [Int.card_Icc]
  have hl : (0 : ℤ) < l := by exact_mod_cast NeZero.pos l
  have hlR : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  set A := ((c.val : ℤ) + T) * p with hA
  set B := ((c.val : ℤ) - T) * p with hB
  have h1 : l * (A / l) ≤ A := Int.mul_ediv_self_le hl.ne'
  have h2 : B < l * (B / l) + l := Int.lt_mul_ediv_self_add hl
  have hAB : B ≤ A := by
    rw [hA, hB]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h3 : B / l ≤ A / l := Int.ediv_le_ediv hl hAB
  have hnn : 0 ≤ A / l + 1 - B / l := by omega
  rw [show (((A / l + 1 - B / l).toNat : ℕ) : ℝ) = (((A / l + 1 - B / l).toNat : ℤ) : ℝ) from
    (Int.cast_natCast _).symm, Int.toNat_of_nonneg hnn]
  have h4 : (l : ℤ) * (A / l - B / l) < 2 * T * p + l := by
    have : A - B = 2 * T * p := by rw [hA, hB]; ring
    nlinarith
  have h5 : (l : ℝ) * (((A / l : ℤ) : ℝ) - ((B / l : ℤ) : ℝ)) < 2 * T * p + l := by
    exact_mod_cast h4
  rw [div_add' _ _ _ hlR.ne', le_div_iff₀ hlR]
  push_cast
  nlinarith

/-- `CellGeom` with `C_c = 36` for the subdivision into `⌈l/ℓ⌉` arcs per axis at the scale
`ℓ = h^{−1/2}` of `d`, `12 ≤ ℓ ≤ l`. -/
theorem arcCell_geom (d : RespData l) (hℓ : 12 ≤ 1 / Real.sqrt d.h)
    (hℓl : 1 / Real.sqrt d.h ≤ l) : CellGeom d (arcCell l ⌈(l : ℝ) * Real.sqrt d.h⌉₊) 36 := by
  set s := Real.sqrt d.h with hs_def
  set p := ⌈(l : ℝ) * s⌉₊ with hp_def
  have hs0 : 0 < s := by
    rcases (Real.sqrt_nonneg d.h).lt_or_eq with h | h
    · exact h
    · have h0 : s = 0 := by rw [hs_def]; exact h.symm
      rw [h0] at hℓ
      norm_num at hℓ
  have hl0 : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have hls : 1 ≤ (l : ℝ) * s := by
    rw [div_le_iff₀ hs0] at hℓl
    linarith
  have hp1 : (l : ℝ) * s ≤ p := Nat.le_ceil _
  have hp2 : (p : ℝ) < l * s + 1 := Nat.ceil_lt_add_one (by positivity)
  have hp0 : 0 < p := by exact_mod_cast (show (0 : ℝ) < p by linarith)
  unfold CellGeom
  refine ⟨fun x z hxz => ?_, fun x₀ t ht => ?_⟩
  · simp only [arcCell, Prod.mk.injEq] at hxz
    have key : ∀ k : ℕ, (k : ℝ) * p < l → (k : ℝ) ≤ 36 / s := fun k hk => by
      rw [le_div_iff₀ hs0]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : (k : ℝ) * (l * s) < l := lt_of_le_of_lt (by gcongr) hk
      have h2 : (k : ℝ) * s < 1 := by
        by_contra hc
        push Not at hc
        nlinarith
      nlinarith
    unfold torusDist
    push_cast
    exact max_le (key _ (cj_arc_diam x.1 z.1 hxz.1)) (key _ (cj_arc_diam x.2 z.2 hxz.2))
  · set T := ⌊t / s⌋₊ with hT_def
    set A₁ := (Finset.Icc (((x₀.1.val : ℤ) - T) * p / l) (((x₀.1.val : ℤ) + T) * p / l)).image
      (fun m : ℤ => (m % p).toNat)
    set A₂ := (Finset.Icc (((x₀.2.val : ℤ) - T) * p / l) (((x₀.2.val : ℤ) + T) * p / l)).image
      (fun m : ℤ => (m % p).toNat)
    have hsub : (Finset.univ.filter fun z => (torusDist x₀ z : ℝ) ≤ t / s).image
        (arcCell l p) ⊆ A₁ ×ˢ A₂ := by
      intro q hq
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hq
      have hzT : torusDist x₀ z ≤ T := Nat.le_floor (Finset.mem_filter.1 hz).2
      unfold torusDist at hzT
      exact Finset.mem_product.2 ⟨cj_arc_mem hp0 x₀.1 z.1 T (le_of_max_le_left hzT),
        cj_arc_mem hp0 x₀.2 z.2 T (le_of_max_le_right hzT)⟩
    have hc1 := cj_arc_card (p := p) x₀.1 T
    have hc2 := cj_arc_card (p := p) x₀.2 T
    have hTs : (T : ℝ) * s ≤ t := by
      have := Nat.floor_le (div_nonneg ht hs0.le)
      rw [← hT_def, le_div_iff₀ hs0] at this
      exact this
    have hb : 2 * (T : ℝ) * p / l + 2 ≤ 4 * t + 2 := by
      have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
      have h1 : 2 * (T : ℝ) * p ≤ 4 * t * l := by nlinarith
      have h2 : 2 * (T : ℝ) * p / l ≤ 4 * t := by rw [div_le_iff₀ hl0]; linarith
      linarith
    have hcard : (((Finset.univ.filter fun z => (torusDist x₀ z : ℝ) ≤ t / s).image
        (arcCell l p)).card : ℝ) ≤ (A₁.card : ℝ) * A₂.card := by
      have := Finset.card_le_card hsub
      rw [Finset.card_product] at this
      exact_mod_cast this
    have hA₁ : (A₁.card : ℝ) ≤ 4 * t + 2 := hc1.trans hb
    have hA₂ : (A₂.card : ℝ) ≤ 4 * t + 2 := hc2.trans hb
    calc _ ≤ (A₁.card : ℝ) * A₂.card := by convert hcard
      _ ≤ (4 * t + 2) * (4 * t + 2) :=
          mul_le_mul hA₁ hA₂ (Nat.cast_nonneg _) (by linarith)
      _ ≤ 36 * (1 + t) ^ 2 := by nlinarith

end Anderson2D.Stage
