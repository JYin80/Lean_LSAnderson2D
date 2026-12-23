module

public import Anderson2D.Return.JumpDom
public import Anderson2D.Return.CommonJumpCut
public import Anderson2D.Return.Continuation
public import Anderson2D.Return.CompressedPowers

/-!
# Legs of a jump at a join

The installed correction over the cells, the legs `J_* = R⁻¹V^{−1/2}`, (15.9) [co:legs], and
the hypotheses of the continuation of a jump as one bundle.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The installed correction `ℰ = Σ_i V_i^{−1/2}Φ_iV_i^{−1/2}` of (15.1) [co:metric] over the
cells that contain a site (no `Fintype` on the cell type). -/
def cellEtot {κ : Type*} (cell : Site l → κ) (V Φ : κ → Matrix (Site l) (Site l) ℝ) :
    Matrix (Site l) (Site l) ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.image cell, install (cellBlock cell i (V i)) (Φ i)

/-- The legs `J_* = R⁻¹V^{−1/2}` of (15.9) [co:legs], `V = ⊕_i V_i`. -/
def cellLegs {κ : Type*} (d : RespData l) (cell : Site l → κ)
    (V : κ → Matrix (Site l) (Site l) ℝ) :
    Matrix (Site l) (Site l) ℝ := by
  classical
  exact diagonal (jumpRinv d) *
    ∑ i ∈ Finset.univ.image cell, cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (cellBlock cell i (V i))

/-! ### Real symmetric matrices -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every function is continuous on the finite spectrum of a real matrix. -/
private theorem jumpLegs_cont (A : Matrix ι ι ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  A.finite_real_spectrum.continuousOn f

/-- `h(A) = f(A)g(A)` for `h = fg`. -/
private theorem jumpLegs_cfc_mul (f g h : ℝ → ℝ) (hfg : ∀ t, h t = f t * g t)
    (A : Matrix ι ι ℝ) : cfc h A = cfc f A * cfc g A := by
  rw [show h = fun t => f t * g t from funext hfg]
  exact cfc_mul f g A (jumpLegs_cont A f) (jumpLegs_cont A g)

/-- A function of a real matrix is symmetric. -/
private theorem jumpLegs_cfc_symm (f : ℝ → ℝ) (A : Matrix ι ι ℝ) : (cfc f A)ᵀ = cfc f A := by
  have h : IsSelfAdjoint (cfc f A) := cfc_predicate f A
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact h.star_eq

omit [Fintype ι] [DecidableEq ι] in
/-- A real symmetric matrix is Hermitian. -/
private theorem jumpLegs_herm {A : Matrix ι ι ℝ} (hA : Aᵀ = A) : A.IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial]
  exact hA

/-- `f(A) = U diag(f(λ)) Uᵀ` in the orthonormal eigenbasis of a real symmetric `A`. -/
private theorem jumpLegs_cfc_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun k => f (hA.eigenvalues k)) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rfl

/-- Functions that agree on the eigenvalues give the same function of the matrix. -/
private theorem jumpLegs_cfc_congr {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ k, f (hA.eigenvalues k) = g (hA.eigenvalues k)) : cfc f A = cfc g A := by
  rw [jumpLegs_cfc_eq hA f, jumpLegs_cfc_eq hA g]
  simp only [h]

/-- The eigenvector matrix is orthogonal: `UUᵀ = 1`. -/
private theorem jumpLegs_Ut {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
  have h := (hA.eigenvectorUnitary).prop
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- The quadratic form of `f(A)` in the eigen-coordinates. -/
private theorem jumpLegs_cfc_quad {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (u : ι → ℝ) :
    u ⬝ᵥ (cfc f A *ᵥ u) = ∑ k, f (hA.eigenvalues k) *
      ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ u) k ^ 2 := by
  rw [jumpLegs_cfc_eq hA f, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `uᵀf(A)u ≥ 0` when `f ≥ 0` on the eigenvalues. -/
private theorem jumpLegs_cfc_quad_nonneg {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (h : ∀ k, 0 ≤ f (hA.eigenvalues k)) (u : ι → ℝ) : 0 ≤ u ⬝ᵥ (cfc f A *ᵥ u) := by
  rw [jumpLegs_cfc_quad hA]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (h k) (sq_nonneg _)

/-- `uᵀf(A)u > 0` for `u ≠ 0` when `f > 0` on the eigenvalues. -/
private theorem jumpLegs_cfc_quad_pos {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (h : ∀ k, 0 < f (hA.eigenvalues k)) {u : ι → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ (cfc f A *ᵥ u) := by
  rw [jumpLegs_cfc_quad hA]
  have hne : (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ u ≠ 0 := by
    intro h0
    apply hu
    rw [← one_mulVec u, ← jumpLegs_Ut hA, ← mulVec_mulVec, h0, mulVec_zero]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hk' : ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ u) k ≠ 0 := hk
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun j _ => mul_nonneg (h j).le (sq_nonneg _)) (Finset.mem_univ k))
  exact mul_pos (h k) (by positivity)

omit [DecidableEq ι] in
/-- The form of a symmetric matrix is symmetric. -/
private theorem jumpLegs_dot_symm {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (u v : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

omit [DecidableEq ι] in
/-- A symmetric matrix moves across the dot product. -/
private theorem jumpLegs_dot_move {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (u v : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

omit [DecidableEq ι] in
/-- `Σ_x (Mw)_x² = wᵀMᵀMw`. -/
private theorem jumpLegs_sumsq (M : Matrix ι ι ℝ) (w : ι → ℝ) :
    ∑ x, (M *ᵥ w) x ^ 2 = w ⬝ᵥ ((Mᵀ * M) *ᵥ w) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

omit [DecidableEq ι] in
/-- The form of a sum of matrices is the sum of the forms. -/
private theorem jumpLegs_quad_sum {κ : Type*} (s : Finset κ) (A : κ → Matrix ι ι ℝ)
    (u : ι → ℝ) : u ⬝ᵥ ((∑ i ∈ s, A i) *ᵥ u) = ∑ i ∈ s, u ⬝ᵥ (A i *ᵥ u) := by
  rw [sum_mulVec, dotProduct_sum]

omit [DecidableEq ι] in
/-- A matrix with a positive definite form has trivial kernel: `AM = 0` forces `M = 0`. -/
private theorem jumpLegs_eq_zero_of_mul {A M : Matrix ι ι ℝ}
    (hA : ∀ u : ι → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (A *ᵥ u)) (h : A * M = 0) : M = 0 := by
  ext x z
  by_contra hne
  have hc : (fun y => M y z) ≠ 0 := fun h0 => hne (by simpa using congrFun h0 x)
  have hAc : A *ᵥ (fun y => M y z) = 0 := by
    funext y
    have := congrFun (congrFun h y) z
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  have := hA _ hc
  rw [hAc, dotProduct_zero] at this
  exact lt_irrefl _ this

omit [DecidableEq ι] in
/-- The variational bound `2s⟨u, y⟩ ≤ ⟨y, By⟩ + s²⟨u, z⟩` for a positive semidefinite symmetric
`B` and `Bz = u`. -/
private theorem jumpLegs_var {B : Matrix ι ι ℝ} (hB : Bᵀ = B)
    (hpsd : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ (B *ᵥ v)) {u z : ι → ℝ} (hz : B *ᵥ z = u) (y : ι → ℝ)
    (s : ℝ) : 2 * s * (u ⬝ᵥ y) ≤ y ⬝ᵥ (B *ᵥ y) + s ^ 2 * (u ⬝ᵥ z) := by
  have h := hpsd (y - s • z)
  have h1 : z ⬝ᵥ (B *ᵥ y) = u ⬝ᵥ y := by rw [jumpLegs_dot_symm hB, hz, dotProduct_comm]
  have h2 : y ⬝ᵥ (B *ᵥ z) = u ⬝ᵥ y := by rw [hz, dotProduct_comm]
  have h3 : z ⬝ᵥ (B *ᵥ z) = u ⬝ᵥ z := by rw [hz, dotProduct_comm]
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, h1, h2, h3] at h
  nlinarith [h]

end General

/-! ### Cells -/

section Cells

variable {κ : Type*}

open Classical in
/-- `(π_iM)_xz = 1_{x ∈ i}M_xz`. -/
private theorem jumpLegs_proj_mul_apply (cell : Site l → κ) (i : κ)
    (M : Matrix (Site l) (Site l) ℝ) (x z : Site l) :
    (cellProj cell i * M) x z = if cell x = i then M x z else 0 := by
  simp [cellProj, diagonal_mul]

open Classical in
/-- `(Mπ_i)_xz = M_xz1_{z ∈ i}`. -/
private theorem jumpLegs_mul_proj_apply (cell : Site l → κ) (i : κ)
    (M : Matrix (Site l) (Site l) ℝ) (x z : Site l) :
    (M * cellProj cell i) x z = if cell z = i then M x z else 0 := by
  simp [cellProj, mul_diagonal]

open Classical in
/-- `(π_iv)_x = 1_{x ∈ i}v_x`. -/
private theorem jumpLegs_proj_mulVec_apply (cell : Site l → κ) (i : κ) (v : Site l → ℝ)
    (x : Site l) : (cellProj cell i *ᵥ v) x = if cell x = i then v x else 0 := by
  simp [cellProj, mulVec_diagonal]

/-- `π_i` is idempotent. -/
private theorem jumpLegs_proj_idem (cell : Site l → κ) (i : κ) :
    cellProj cell i * cellProj cell i = cellProj cell i := by
  classical
  ext x z
  rw [jumpLegs_proj_mul_apply]
  split_ifs with h
  · rfl
  · simp [cellProj, diagonal_apply, h]

/-- The projections of two different cells are orthogonal. -/
private theorem jumpLegs_proj_orth (cell : Site l → κ) {i j : κ} (hij : i ≠ j) :
    cellProj cell i * cellProj cell j = 0 := by
  classical
  ext x z
  rw [jumpLegs_proj_mul_apply]
  split_ifs with h
  · have : cell x ≠ j := fun h' => hij (h.symm.trans h')
    simp [cellProj, diagonal_apply, this]
  · rfl

omit [NeZero l] in
/-- `π_i` is symmetric. -/
private theorem jumpLegs_proj_symm (cell : Site l → κ) (i : κ) :
    (cellProj cell i)ᵀ = cellProj cell i := by
  unfold cellProj
  exact diagonal_transpose _

/-- `π_i` is diagonal, so it commutes with a diagonal matrix. -/
private theorem jumpLegs_proj_diag (cell : Site l → κ) (i : κ) (r : Site l → ℝ) :
    cellProj cell i * diagonal r = diagonal r * cellProj cell i := by
  unfold cellProj
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext x
  ring

open Classical in
/-- The projections of the cells that contain a site sum to the identity. -/
private theorem jumpLegs_proj_sum (cell : Site l → κ) :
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

omit [NeZero l] in
/-- The projection of a cell that contains no site is zero. -/
private theorem jumpLegs_proj_zero (cell : Site l → κ) {i : κ} (hi : ∀ x, cell x ≠ i) :
    cellProj cell i = 0 := by
  classical
  ext x z
  by_cases hxz : x = z
  · subst hxz
    simp [cellProj, hi x]
  · simp [cellProj, diagonal_apply_ne _ hxz]

/-- `cellBlock` is the compression `π_iXπ_i`. -/
private theorem jumpLegs_cellBlock_eq (cell : Site l → κ) (i : κ)
    (X : Matrix (Site l) (Site l) ℝ) :
    cellBlock cell i X = cellProj cell i * X * cellProj cell i := by
  classical
  ext x z
  rw [jumpLegs_mul_proj_apply, jumpLegs_proj_mul_apply]
  unfold cellBlock
  by_cases hx : cell x = i <;> by_cases hz : cell z = i <;> simp [hx, hz]

/-- The compression `π_iXπ_i` is supported on the block of the cell `i`. -/
private theorem jumpLegs_cellBlock_blk (cell : Site l → κ) (i : κ)
    (X : Matrix (Site l) (Site l) ℝ) :
    cellProj cell i * cellBlock cell i X = cellBlock cell i X ∧
      cellBlock cell i X * cellProj cell i = cellBlock cell i X := by
  rw [jumpLegs_cellBlock_eq]
  constructor
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, jumpLegs_proj_idem]
  · rw [Matrix.mul_assoc, jumpLegs_proj_idem]

/-- A function with `f(0) = 0` of a matrix supported on the block of the cell `i` is supported on
that block. -/
private theorem jumpLegs_blk_cfc (cell : Site l → κ) (i : κ) {f : ℝ → ℝ} (hf : f 0 = 0)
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
      rw [jumpLegs_cfc_mul (fun t => t) (fun t => f t / t) f hdiv, cfc_id' ℝ X hX]
    have e2 : cfc f X = cfc (fun t => f t / t) X * X := by
      rw [jumpLegs_cfc_mul (fun t => f t / t) (fun t => t) f hdiv', cfc_id' ℝ X hX]
    constructor
    · rw [e1, ← Matrix.mul_assoc, hl]
    · rw [e2, Matrix.mul_assoc, hr]
  · rw [cfc_apply_of_not_predicate X hX]
    simp

/-- Products of matrices supported on two different cells vanish. -/
private theorem jumpLegs_blk_orth (cell : Site l → κ) {i j : κ} (hij : i ≠ j)
    {A B : Matrix (Site l) (Site l) ℝ} (hA : A * cellProj cell i = A)
    (hB : cellProj cell j * B = B) : A * B = 0 := by
  calc A * B = (A * cellProj cell i) * (cellProj cell j * B) := by rw [hA, hB]
    _ = A * (cellProj cell i * cellProj cell j) * B := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [jumpLegs_proj_orth cell hij, Matrix.mul_zero, Matrix.zero_mul]

/-- The product of two block-diagonal sums is the sum of the blockwise products. -/
private theorem jumpLegs_sum_mul_sum (cell : Site l → κ) (s : Finset κ)
    (A B : κ → Matrix (Site l) (Site l) ℝ) (hA : ∀ i, A i * cellProj cell i = A i)
    (hB : ∀ i, cellProj cell i * B i = B i) :
    (∑ i ∈ s, A i) * (∑ j ∈ s, B j) = ∑ i ∈ s, A i * B i := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi]
  intro j _ hji
  exact jumpLegs_blk_orth cell (Ne.symm hji) (hA i) (hB j)

/-- A block-diagonal sum times a matrix supported on the block of `i` keeps only the block `i`. -/
private theorem jumpLegs_sum_mul_single (cell : Site l → κ) (s : Finset κ)
    (A : κ → Matrix (Site l) (Site l) ℝ) {i : κ} (hi : i ∈ s)
    (hA : ∀ j, A j * cellProj cell j = A j) {B : Matrix (Site l) (Site l) ℝ}
    (hB : cellProj cell i * B = B) : (∑ j ∈ s, A j) * B = A i * B := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
  intro j _ hji
  exact jumpLegs_blk_orth cell hji (hA j) hB

/-- Vectors supported on the cells are orthogonal: the squared norm of their sum over the cells
is the sum of their squared norms. -/
private theorem jumpLegs_sumsq_cells (cell : Site l → κ) [DecidableEq κ]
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

end Cells

/-- (15.9) [co:legs]: under (15.8) with constant `ρ` and the installation (15.1) [co:metric] in a
metric dominating the own copy, `R⁻¹ℰR⁻¹ = J_*ΦJ_*ᵀ` with `Φ = Σ_iΦ_i` symmetric of norm `≤ δ`,
`J_*J_*ᵀ ⪯ ρ𝔇⁻¹`, and `J_{*,i}J_{*,i}ᵀ ⪯ Z_i⁻¹` on each cell. -/
theorem jump_legs (d : RespData l) (κ : Type) (cell : Site l → κ)
    (V Φ : κ → Matrix (Site l) (Site l) ℝ) (ρ δ : ℝ) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hroot : d.C⁻¹ =
      (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (hρ : 1 ≤ ρ) (hδ : 0 ≤ δ)
    (hdom : LoewnerLe (dpow 0.98 (realL d)) (ρ • cellZsum d cell))
    (hcell : ∀ i, SymOpLe (Φ i) δ ∧ cellBlock cell i (Φ i) = Φ i ∧
      OwnCopyLe (cellBlock cell i (V i)) (cellZ d cell i) (fun x => Real.sqrt (d.β * d.y x))) :
    let J := cellLegs d cell V
    let Φs : Matrix (Site l) (Site l) ℝ := (by classical exact ∑ i ∈ Finset.univ.image cell, Φ i)
    jumpPhi d (cellEtot cell V Φ) = J * Φs * Jᵀ ∧ Φs.IsSymm ∧
      (∀ u : Site l → ℝ, ∑ x, (Φs *ᵥ u) x ^ 2 ≤ δ ^ 2 * ∑ x, u x ^ 2) ∧
      (∀ u : Site l → ℝ, ∑ x, (Jᵀ *ᵥ u) x ^ 2 ≤ ρ * (u ⬝ᵥ (dpow (-0.98) (realL d) *ᵥ u))) ∧
      ∀ i, ∀ u : Site l → ℝ, ∑ x, ((J * cellProj cell i)ᵀ *ᵥ u) x ^ 2 ≤
        u ⬝ᵥ (cfc (fun t : ℝ => t⁻¹) (cellZ d cell i) *ᵥ u) := by
  classical
  intro J Φs
  -- notation
  set I : Finset κ := Finset.univ.image cell with hI
  set P : κ → Matrix (Site l) (Site l) ℝ := cellProj cell with hP
  set D : Matrix (Site l) (Site l) ℝ := diagonal (jumpRinv d) with hD
  set g : ℝ → ℝ := fun t => (Real.sqrt t)⁻¹ with hg
  set Vb : κ → Matrix (Site l) (Site l) ℝ := fun i => cellBlock cell i (V i) with hVb
  set W : κ → Matrix (Site l) (Site l) ℝ := fun i => cfc g (Vb i) with hW
  set Wt : Matrix (Site l) (Site l) ℝ := ∑ i ∈ I, W i with hWt
  set Dd : Matrix (Site l) (Site l) ℝ := dpow 0.98 (realL d) with hDd
  set Di : Matrix (Site l) (Site l) ℝ := dpow (-0.98) (realL d) with hDi
  set Z : κ → Matrix (Site l) (Site l) ℝ := cellZ d cell with hZ
  set Zp : κ → Matrix (Site l) (Site l) ℝ := fun i => cfc (fun t : ℝ => t⁻¹) (Z i) with hZp
  have hJ : J = D * Wt := rfl
  have hΦs : Φs = ∑ i ∈ I, Φ i := rfl
  have hρ0 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hr0 : ∀ x, 0 < jumpRinv d x := fun x =>
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hβ (hy x)))
  have hDt : Dᵀ = D := diagonal_transpose _
  have hPi : ∀ i, P i * P i = P i := jumpLegs_proj_idem cell
  have hPt : ∀ i, (P i)ᵀ = P i := jumpLegs_proj_symm cell
  have hPsum : ∑ i ∈ I, P i = 1 := jumpLegs_proj_sum cell
  -- block supports
  have hVbl : ∀ i, P i * Vb i = Vb i ∧ Vb i * P i = Vb i := fun i =>
    jumpLegs_cellBlock_blk cell i (V i)
  have hWbl : ∀ i, P i * W i = W i ∧ W i * P i = W i := fun i =>
    jumpLegs_blk_cfc cell i (by simp [g]) (hVbl i).1 (hVbl i).2
  have hΦbl : ∀ i, P i * Φ i = Φ i ∧ Φ i * P i = Φ i := fun i => by
    rw [← (hcell i).2.1]
    exact jumpLegs_cellBlock_blk cell i (Φ i)
  have hWsym : ∀ i, (W i)ᵀ = W i := fun i => jumpLegs_cfc_symm _ _
  have hΦsym : ∀ i, (Φ i)ᵀ = Φ i := fun i => (hcell i).1.1
  have hWtt : Wtᵀ = Wt := by
    rw [hWt, transpose_sum]
    exact Finset.sum_congr rfl fun i _ => hWsym i
  -- (1) the factorization
  have c1 : jumpPhi d (cellEtot cell V Φ) = J * Φs * Jᵀ := by
    have hE : cellEtot cell V Φ = ∑ i ∈ I, W i * Φ i * W i := rfl
    have h1 : Wt * Φs = ∑ i ∈ I, W i * Φ i :=
      jumpLegs_sum_mul_sum cell I W Φ (fun i => (hWbl i).2) (fun i => (hΦbl i).1)
    have h2 : (∑ i ∈ I, W i * Φ i) * Wt = ∑ i ∈ I, W i * Φ i * W i :=
      jumpLegs_sum_mul_sum cell I _ W (fun i => by rw [Matrix.mul_assoc, (hΦbl i).2])
        (fun i => (hWbl i).1)
    change D * cellEtot cell V Φ * D = J * Φs * Jᵀ
    rw [hE, hJ, Matrix.transpose_mul, hWtt, hDt, ← h2, ← h1]
    simp only [Matrix.mul_assoc]
  -- (2) symmetry of `Φ`
  have c2 : Φs.IsSymm := by
    change Φsᵀ = Φs
    rw [hΦs, transpose_sum]
    exact Finset.sum_congr rfl fun i _ => hΦsym i
  -- (3) the norm of `Φ`
  have hblkvec : ∀ i (v : Site l → ℝ) x, cell x ≠ i → (P i *ᵥ v) x = 0 := fun i v x hx => by
    rw [hP, jumpLegs_proj_mulVec_apply]
    simp [hx]
  have c3 : ∀ u : Site l → ℝ, ∑ x, (Φs *ᵥ u) x ^ 2 ≤ δ ^ 2 * ∑ x, u x ^ 2 := by
    intro u
    have e1 : Φs *ᵥ u = ∑ i ∈ I, Φ i *ᵥ (P i *ᵥ u) := by
      rw [hΦs, sum_mulVec]
      exact Finset.sum_congr rfl fun i _ => by rw [mulVec_mulVec, (hΦbl i).2]
    have e2 : u = ∑ i ∈ I, P i *ᵥ u := by rw [← sum_mulVec, hPsum, one_mulVec]
    have ha : ∀ i x, cell x ≠ i → (Φ i *ᵥ (P i *ᵥ u)) x = 0 := fun i x hx => by
      rw [← (hΦbl i).1, ← mulVec_mulVec]
      exact hblkvec i _ x hx
    rw [e1, jumpLegs_sumsq_cells cell _ ha]
    conv_rhs => rw [e2, jumpLegs_sumsq_cells cell _ (fun i x hx => hblkvec i u x hx)]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hcell i).1.2 _
  -- the compressed powers `𝔇`, `𝔇⁻¹`
  have hLs : (realL d)ᵀ = realL d := hL
  have hLh : (realL d).IsHermitian := jumpLegs_herm hLs
  have hpow : ∀ t : ℝ, 0 < (1 + t ^ 2) ^ (-(0.98 : ℝ) / 2) := fun t =>
    Real.rpow_pos_of_pos (by positivity) _
  have hDdpos : ∀ u : Site l → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (Dd *ᵥ u) := fun u hu =>
    jumpLegs_cfc_quad_pos (f := fun t : ℝ => (1 + t ^ 2) ^ (-(0.98 : ℝ) / 2)) hLh
      (fun k => hpow _) hu
  have hDdpsd : ∀ u : Site l → ℝ, 0 ≤ u ⬝ᵥ (Dd *ᵥ u) := fun u =>
    jumpLegs_cfc_quad_nonneg (f := fun t : ℝ => (1 + t ^ 2) ^ (-(0.98 : ℝ) / 2)) hLh
      (fun k => (hpow _).le) u
  have hDdt : Ddᵀ = Dd := jumpLegs_cfc_symm _ _
  have hDDi : Dd * Di = 1 := by
    have hLsa : IsSelfAdjoint (realL d) := hLh
    rw [hDd, hDi, dpow, dpow, ← jumpLegs_cfc_mul _ _ (fun _ => (1 : ℝ)) (fun t => by
      rw [← Real.rpow_add (by positivity)]; norm_num)]
    exact cfc_const_one ℝ (realL d) hLsa
  have hdom' : ∀ y : Site l → ℝ, y ⬝ᵥ (Dd *ᵥ y) ≤ ρ * (y ⬝ᵥ ((∑ i ∈ I, Z i) *ᵥ y)) :=
    fun y => by
      have := hdom y
      rwa [smul_mulVec, dotProduct_smul, smul_eq_mul] at this
  -- the cell copies `Z_i`
  have hBpsd : ∀ i, (cellBlock cell i Dd).PosSemidef := fun i => by
    have hBt : (cellBlock cell i Dd)ᵀ = cellBlock cell i Dd := by
      rw [jumpLegs_cellBlock_eq, Matrix.transpose_mul, Matrix.transpose_mul, jumpLegs_proj_symm,
        hDdt, Matrix.mul_assoc]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (jumpLegs_herm hBt) fun v => ?_
    rw [star_trivial, jumpLegs_cellBlock_eq, ← mulVec_mulVec, ← mulVec_mulVec,
      jumpLegs_dot_move (jumpLegs_proj_symm cell i)]
    exact hDdpsd _
  have hZpsd : ∀ i (v : Site l → ℝ), 0 ≤ v ⬝ᵥ (Z i *ᵥ v) := fun i v =>
    jumpLegs_cfc_quad_nonneg (hBpsd i).isHermitian
      (fun k => Real.rpow_nonneg ((hBpsd i).eigenvalues_nonneg k) _) v
  have hZt : ∀ i, (Z i)ᵀ = Z i := fun i => jumpLegs_cfc_symm _ _
  have hZbl : ∀ i, P i * Z i = Z i ∧ Z i * P i = Z i := fun i =>
    jumpLegs_blk_cfc cell i (f := fun t : ℝ => t ^ (3 / 4 : ℝ)) (Real.zero_rpow (by norm_num))
      (jumpLegs_cellBlock_blk cell i Dd).1 (jumpLegs_cellBlock_blk cell i Dd).2
  have hZpbl : ∀ i, P i * Zp i = Zp i ∧ Zp i * P i = Zp i := fun i =>
    jumpLegs_blk_cfc cell i inv_zero (hZbl i).1 (hZbl i).2
  have hZZ : ∀ i, Z i * (Z i * Zp i) = Z i := fun i => by
    have hsa : IsSelfAdjoint (Z i) := cfc_predicate _ _
    calc Z i * (Z i * Zp i) = cfc (fun t : ℝ => t * (t * t⁻¹)) (Z i) := by
          rw [jumpLegs_cfc_mul (fun t : ℝ => t) (fun t : ℝ => t * t⁻¹) _ (fun _ => rfl),
            jumpLegs_cfc_mul (fun t : ℝ => t) (fun t : ℝ => t⁻¹) _ (fun _ => rfl),
            cfc_id' ℝ (Z i) hsa]
      _ = cfc (fun t : ℝ => t) (Z i) := by
          congr 1
          funext t
          by_cases ht : t = 0
          · simp [ht]
          · field_simp
      _ = Z i := cfc_id' ℝ (Z i) hsa
  have hZspos : ∀ y : Site l → ℝ, y ≠ 0 → 0 < y ⬝ᵥ ((∑ i ∈ I, Z i) *ᵥ y) := fun y hy0 => by
    have h1 := hDdpos y hy0
    have h2 := hdom' y
    by_contra hneg
    have hneg' := not_lt.mp hneg
    nlinarith
  have hZZp : ∀ i ∈ I, Z i * Zp i = P i := by
    have h0 : (∑ i ∈ I, Z i) * (1 - ∑ i ∈ I, Z i * Zp i) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, jumpLegs_sum_mul_sum cell I Z (fun i => Z i * Zp i)
        (fun i => (hZbl i).2) (fun i => by rw [← Matrix.mul_assoc, (hZbl i).1]),
        Finset.sum_congr rfl (fun i _ => hZZ i), sub_self]
    have hEZ : ∑ i ∈ I, Z i * Zp i = 1 := (sub_eq_zero.mp (jumpLegs_eq_zero_of_mul hZspos h0)).symm
    intro i hi
    have h := congrArg (· * P i) hEZ
    simp only [Matrix.one_mul] at h
    rw [← h, jumpLegs_sum_mul_single cell I _ hi
      (fun j => by rw [Matrix.mul_assoc, (hZpbl j).2]) (hPi i), Matrix.mul_assoc, (hZpbl i).2]
  -- the metric `V_i`
  have hM : ∀ i, cellMetric (fun _ : Unit => fun x => Real.sqrt (d.β * d.y x)) (fun _ => Z i) =
      D * Z i * D := fun i => by
    ext x z
    simp only [cellMetric, of_apply, Finset.univ_unique, Finset.sum_singleton, hD,
      diagonal_mul, mul_diagonal, jumpRinv]
    field_simp
  have hown : ∀ i, (Vb i - D * Z i * D).PosSemidef := fun i => by
    have h := (hcell i).2.2
    unfold OwnCopyLe at h
    rw [hM i] at h
    exact h
  have hVq : ∀ i (v : Site l → ℝ), (D *ᵥ v) ⬝ᵥ (Z i *ᵥ (D *ᵥ v)) ≤ v ⬝ᵥ (Vb i *ᵥ v) :=
    fun i v => by
      have h := (hown i).dotProduct_mulVec_nonneg v
      rw [star_trivial, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec,
        jumpLegs_dot_move hDt] at h
      linarith
  have hVherm : ∀ i, (Vb i).IsHermitian := fun i => by
    have h1 := (hown i).isHermitian
    have h2 : (D * Z i * D).IsHermitian := by
      apply jumpLegs_herm
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hDt, hZt i, Matrix.mul_assoc]
    simpa using h1.add h2
  have hVpsd : ∀ i, (Vb i).PosSemidef := fun i =>
    PosSemidef.of_dotProduct_mulVec_nonneg (hVherm i) fun v => by
      rw [star_trivial]
      exact le_trans (hZpsd i _) (hVq i v)
  have hVE : ∀ i, Vb i * (Vb i * (W i * W i)) = Vb i := fun i => by
    have hsa : IsSelfAdjoint (Vb i) := hVherm i
    calc Vb i * (Vb i * (W i * W i)) = cfc (fun t : ℝ => t * (t * (g t * g t))) (Vb i) := by
          rw [jumpLegs_cfc_mul (fun t : ℝ => t) (fun t : ℝ => t * (g t * g t)) _ (fun _ => rfl),
            jumpLegs_cfc_mul (fun t : ℝ => t) (fun t : ℝ => g t * g t) _ (fun _ => rfl),
            jumpLegs_cfc_mul g g _ (fun _ => rfl), cfc_id' ℝ (Vb i) hsa]
      _ = cfc (fun t : ℝ => t) (Vb i) := jumpLegs_cfc_congr (hVherm i) fun k => by
          have hk : 0 ≤ (hVherm i).eigenvalues k := (hVpsd i).eigenvalues_nonneg k
          rcases hk.lt_or_eq with hk | hk
          · simp only [g]
            rw [← mul_inv, Real.mul_self_sqrt hk.le, mul_inv_cancel₀ hk.ne', mul_one]
          · rw [← hk]
            simp
      _ = Vb i := cfc_id' ℝ (Vb i) hsa
  have hVspos : ∀ v : Site l → ℝ, v ≠ 0 → 0 < v ⬝ᵥ ((∑ i ∈ I, Vb i) *ᵥ v) := fun v hv => by
    have hDv : D *ᵥ v ≠ 0 := by
      intro h0
      apply hv
      funext x
      have := congrFun h0 x
      rw [hD, mulVec_diagonal] at this
      simpa [(hr0 x).ne'] using this
    have h1 := hZspos _ hDv
    rw [jumpLegs_quad_sum] at h1 ⊢
    exact lt_of_lt_of_le h1 (Finset.sum_le_sum fun i _ => hVq i v)
  have hWWbl : ∀ i, P i * (W i * W i) = W i * W i ∧ W i * W i * P i = W i * W i := fun i =>
    ⟨by rw [← Matrix.mul_assoc, (hWbl i).1], by rw [Matrix.mul_assoc, (hWbl i).2]⟩
  have hVW : ∀ i ∈ I, Vb i * (W i * W i) = P i := by
    have h0 : (∑ i ∈ I, Vb i) * (1 - ∑ i ∈ I, Vb i * (W i * W i)) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, jumpLegs_sum_mul_sum cell I Vb
        (fun i => Vb i * (W i * W i)) (fun i => (hVbl i).2)
        (fun i => by rw [← Matrix.mul_assoc, (hVbl i).1]),
        Finset.sum_congr rfl (fun i _ => hVE i), sub_self]
    have hE : ∑ i ∈ I, Vb i * (W i * W i) = 1 :=
      (sub_eq_zero.mp (jumpLegs_eq_zero_of_mul hVspos h0)).symm
    intro i hi
    have h := congrArg (· * P i) hE
    simp only [Matrix.one_mul] at h
    rw [← h, jumpLegs_sum_mul_single cell I _ hi
      (fun j => by rw [Matrix.mul_assoc, (hWWbl j).2]) (hPi i), Matrix.mul_assoc,
      (hWWbl i).2]
  -- (4) the legs
  have c4 : ∀ u : Site l → ℝ, ∑ x, (Jᵀ *ᵥ u) x ^ 2 ≤ ρ * (u ⬝ᵥ (Di *ᵥ u)) := by
    intro u
    have hJt : Jᵀ *ᵥ u = Wt *ᵥ (D *ᵥ u) := by
      rw [hJ, Matrix.transpose_mul, hDt, hWtt, ← mulVec_mulVec]
    have hWW : Wt * Wt = ∑ i ∈ I, W i * W i :=
      jumpLegs_sum_mul_sum cell I W W (fun i => (hWbl i).2) (fun i => (hWbl i).1)
    have hVv : (∑ i ∈ I, Vb i) *ᵥ ((∑ i ∈ I, W i * W i) *ᵥ (D *ᵥ u)) = D *ᵥ u := by
      rw [mulVec_mulVec, jumpLegs_sum_mul_sum cell I Vb (fun i => W i * W i)
        (fun i => (hVbl i).2) (fun i => (hWWbl i).1), Finset.sum_congr rfl hVW, hPsum,
        one_mulVec]
    set v₀ := (∑ i ∈ I, W i * W i) *ᵥ (D *ᵥ u) with hv₀
    have hlhs : ∑ x, (Jᵀ *ᵥ u) x ^ 2 = (D *ᵥ u) ⬝ᵥ v₀ := by
      rw [hJt, jumpLegs_sumsq, hWtt, hWW]
    have hwy : (D *ᵥ u) ⬝ᵥ v₀ = u ⬝ᵥ (D *ᵥ v₀) := by
      rw [dotProduct_comm, jumpLegs_dot_symm hDt]
    have hq : (D *ᵥ v₀) ⬝ᵥ ((∑ i ∈ I, Z i) *ᵥ (D *ᵥ v₀)) ≤ (D *ᵥ u) ⬝ᵥ v₀ := by
      have e : v₀ ⬝ᵥ ((∑ i ∈ I, Vb i) *ᵥ v₀) = (D *ᵥ u) ⬝ᵥ v₀ := by
        rw [hVv, dotProduct_comm]
      rw [← e, jumpLegs_quad_sum, jumpLegs_quad_sum]
      exact Finset.sum_le_sum fun i _ => hVq i v₀
    have hb := hdom' (D *ᵥ v₀)
    have hz : Dd *ᵥ (Di *ᵥ u) = u := by rw [mulVec_mulVec, hDDi, one_mulVec]
    have hv := jumpLegs_var hDdt hDdpsd hz (D *ᵥ v₀) ρ
    rw [hlhs]
    rw [hwy] at hq ⊢
    have hρq := mul_le_mul_of_nonneg_left hq hρ0.le
    have h5 : ρ * (u ⬝ᵥ (D *ᵥ v₀)) ≤ ρ * (ρ * (u ⬝ᵥ (Di *ᵥ u))) := by nlinarith
    exact le_of_mul_le_mul_left h5 hρ0
  -- (5) the legs on each cell
  have c5 : ∀ i, ∀ u : Site l → ℝ, ∑ x, ((J * P i)ᵀ *ᵥ u) x ^ 2 ≤ u ⬝ᵥ (Zp i *ᵥ u) := by
    intro i u
    by_cases hi : i ∈ I
    · have hJP : J * P i = D * W i := by
        rw [hJ, Matrix.mul_assoc, jumpLegs_sum_mul_single cell I W hi (fun j => (hWbl j).2)
          (hPi i), (hWbl i).2]
      have hlhs0 : (J * P i)ᵀ *ᵥ u = W i *ᵥ (P i *ᵥ (D *ᵥ u)) := by
        rw [hJP, Matrix.transpose_mul, hWsym i, hDt, ← mulVec_mulVec]
        conv_lhs => rw [← (hWbl i).2]
        rw [← mulVec_mulVec]
      have hwu : P i *ᵥ (D *ᵥ u) = D *ᵥ (P i *ᵥ u) := by
        rw [mulVec_mulVec, mulVec_mulVec, hP, jumpLegs_proj_diag]
      set w := P i *ᵥ (D *ᵥ u) with hw
      set u' := P i *ᵥ u with hu'
      have hVv : Vb i *ᵥ ((W i * W i) *ᵥ w) = w := by
        rw [mulVec_mulVec, hVW i hi, hw, mulVec_mulVec, hPi]
      set v₀ := (W i * W i) *ᵥ w with hv₀
      have hlhs : ∑ x, ((J * P i)ᵀ *ᵥ u) x ^ 2 = w ⬝ᵥ v₀ := by
        rw [hlhs0, jumpLegs_sumsq, hWsym i]
      have hwy : w ⬝ᵥ v₀ = u' ⬝ᵥ (D *ᵥ v₀) := by
        rw [hwu, dotProduct_comm, jumpLegs_dot_symm hDt]
      have hq : (D *ᵥ v₀) ⬝ᵥ (Z i *ᵥ (D *ᵥ v₀)) ≤ w ⬝ᵥ v₀ := by
        have := hVq i v₀
        rw [hVv] at this
        rwa [dotProduct_comm v₀ w] at this
      have hz : Z i *ᵥ (Zp i *ᵥ u') = u' := by
        rw [mulVec_mulVec, hZZp i hi, hu', mulVec_mulVec, hPi]
      have hv := jumpLegs_var (hZt i) (hZpsd i) hz (D *ᵥ v₀) 1
      have hrhs : u ⬝ᵥ (Zp i *ᵥ u) = u' ⬝ᵥ (Zp i *ᵥ u') := by
        have e : Zp i = P i * Zp i * P i := by rw [(hZpbl i).1, (hZpbl i).2]
        conv_lhs => rw [e]
        rw [← mulVec_mulVec, ← mulVec_mulVec, jumpLegs_dot_move (hPt i)]
      rw [hlhs, hrhs]
      rw [hwy] at hq ⊢
      linarith
    · have hP0 : P i = 0 := jumpLegs_proj_zero cell fun x hx =>
        hi (hx ▸ Finset.mem_image_of_mem cell (Finset.mem_univ x))
      have hZp0 : Zp i = 0 := by rw [← (hZpbl i).1, hP0, Matrix.zero_mul]
      rw [hP0, hZp0]
      simp
  exact ⟨c1, c2, c3, c4, c5⟩

/-- The hypotheses of `jumpState_spec` at constants `C₇, C₀`: the positive solution
(`β > 0`, `y > 0`, `C⁻¹ = L − i`, `L` symmetric), `R⁻¹ℰR⁻¹ = JΦJᵀ` with `Φ` symmetric of norm
`≤ δ`, `JJᵀ ⪯ ρ𝔇⁻¹`, `𝔥_xx ≤ C₇Kc_x`, `‖(Id − 𝒬)⁻¹‖_∞ ≤ K_Q`, and the two smallness conditions of
Proposition 9 [co:jump]. -/
def ContHyp (C₇ C₀ : ℝ) (d : RespData l) (ℰ J Φ : Matrix (Site l) (Site l) ℝ)
    (ρ δ t KQ : ℝ) : Prop :=
  0 < d.β ∧ (∀ x, 0 < d.y x) ∧ IsUnit d.C.det ∧
  d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) ∧
  (realL d).IsSymm ∧ Φ.IsSymm ∧ jumpPhi d ℰ = J * Φ * Jᵀ ∧
  1 ≤ ρ ∧ 0 ≤ δ ∧ 0 ≤ t ∧ 1 ≤ KQ ∧
  (∀ u : Site l → ℝ, ∑ x, (Jᵀ *ᵥ u) x ^ 2 ≤ ρ * (u ⬝ᵥ (dpow (-0.98) (realL d) *ᵥ u))) ∧
  (∀ u : Site l → ℝ, ∑ x, (Φ *ᵥ u) x ^ 2 ≤ δ ^ 2 * ∑ x, u x ^ 2) ∧
  (∀ x, dpow 1.02 (realL d) x x ≤ C₇ * jumpW d x) ∧
  (∀ (f : Site l → ℂ) (B : ℝ), (∀ x, ‖((1 - transfer (realL d) (jumpW d)) *ᵥ f) x‖ ≤ B) →
    ∀ x, ‖f x‖ ≤ KQ * B) ∧
  C₀ * KQ * ρ * (δ + t) ≤ 1 ∧ C₀ * KQ * ρ * δ ≤ t

end Anderson2D.Stage
