module

public import Anderson2D.Return.JumpDefs
public import Anderson2D.Stage.Caps
public import Anderson2D.Stage.Window
public import Anderson2D.Evol.Reference

/-!
# Cells and the dyadic domination at a join

The cell geometry, the dyadic sum `𝔇′`, the cell blocks, the off-diagonal decay of the
normalized blocks of `𝔇′` and the domination (15.8) [co:dom].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The cell geometry of §15.1 at the scale `ℓ = h^{−1/2}`: every cell has torus
diameter at most `C_c ℓ`, and at most `C_c(1 + t)²` cells meet every ball of radius `tℓ`. -/
def CellGeom {κ : Type*} (d : RespData l) (cell : Site l → κ) (Cc : ℝ) : Prop := by
  classical
  exact (∀ x z, cell x = cell z → (torusDist x z : ℝ) ≤ Cc / Real.sqrt d.h) ∧
    ∀ (x₀ : Site l) (t : ℝ), 0 ≤ t →
      (((Finset.univ.filter fun z => (torusDist x₀ z : ℝ) ≤ t / Real.sqrt d.h).image cell).card :
        ℝ) ≤ Cc * (1 + t) ^ 2

/-- The dyadic sum `𝔇' = Σ_k 2^{(2 − .98)k}(L² + 4^k)⁻¹` of (15.6) [co:dyad] at `p = .98`. -/
def dyadD (L : Matrix (Site l) (Site l) ℝ) : Matrix (Site l) (Site l) ℝ :=
  cfc (fun t : ℝ => ∑' k : ℕ, (2 : ℝ) ^ ((2 - 0.98 : ℝ) * (k : ℝ)) / (t ^ 2 + 4 ^ k)) L

/-- The scaled distance `r_ij` of two cells in the units of (14.1) [wa:caps]. -/
def cellR {κ : Type*} (d : RespData l) (R : ℝ) (cell : Site l → κ) (i j : κ) : ℝ :=
  sInf ((fun p : Site l × Site l => rDist d R p.1 p.2) '' {p | cell p.1 = i ∧ cell p.2 = j})

/-- The restriction `π_i^*π_i` to the cell `i`. -/
def cellProj {κ : Type*} (cell : Site l → κ) (i : κ) : Matrix (Site l) (Site l) ℝ := by
  classical
  exact diagonal fun x => if cell x = i then 1 else 0

/-- `Z_i^{−1/2}` on the block of the cell `i` (zero off the block). -/
def cellZisqrt {κ : Type*} (d : RespData l) (cell : Site l → κ) (i : κ) :
    Matrix (Site l) (Site l) ℝ :=
  cfc (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) (cellZ d cell i)

/-- `Z = ⊕_i Z_i` of §15.1, over the cells that contain a site. -/
def cellZsum {κ : Type*} (d : RespData l) (cell : Site l → κ) : Matrix (Site l) (Site l) ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.image cell, cellZ d cell i

/-! ### Linear algebra on a finite index set -/

section General

variable {ι : Type*} [Fintype ι]

/-- Cauchy–Schwarz for the dot product. -/
private theorem jumpDom_abs_dot_le (u w : ι → ℝ) :
    |u ⬝ᵥ w| ≤ Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, w x ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun x _ => sq_nonneg _)]
  apply Real.abs_le_sqrt
  simpa [dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w

/-- A bilinear bound gives the operator bound. -/
private theorem jumpDom_op_of_bil {M : Matrix ι ι ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ u v : ι → ℝ, |u ⬝ᵥ (M *ᵥ v)| ≤
      t * Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, v x ^ 2)) (v : ι → ℝ) :
    ∑ x, (M *ᵥ v) x ^ 2 ≤ t ^ 2 * ∑ x, v x ^ 2 := by
  have h1 := h (M *ᵥ v) v
  have hd : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = ∑ x, (M *ᵥ v) x ^ 2 := by
    simp [dotProduct, sq]
  rw [hd, abs_of_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _)] at h1
  set a := Real.sqrt (∑ x, (M *ᵥ v) x ^ 2)
  set b := Real.sqrt (∑ x, v x ^ 2)
  have ha : a ^ 2 = ∑ x, (M *ᵥ v) x ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have hb : b ^ 2 = ∑ x, v x ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  rw [← ha] at h1
  have hab : a ≤ t * b := by
    rcases ha0.lt_or_eq with hpos | hz
    · have : a * a ≤ (t * b) * a := by nlinarith
      exact le_of_mul_le_mul_right this hpos
    · rw [← hz]; positivity
  rw [← ha, ← hb]
  calc a ^ 2 ≤ (t * b) ^ 2 := pow_le_pow_left₀ ha0 hab 2
    _ = t ^ 2 * b ^ 2 := by ring

/-- The operator bound gives the bilinear bound. -/
private theorem jumpDom_bil_of_op {M : Matrix ι ι ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ v : ι → ℝ, ∑ x, (M *ᵥ v) x ^ 2 ≤ t ^ 2 * ∑ x, v x ^ 2) (u v : ι → ℝ) :
    |u ⬝ᵥ (M *ᵥ v)| ≤ t * Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, v x ^ 2) := by
  refine (jumpDom_abs_dot_le u (M *ᵥ v)).trans ?_
  have h2 : Real.sqrt (∑ x, (M *ᵥ v) x ^ 2) ≤ t * Real.sqrt (∑ x, v x ^ 2) := by
    rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg t)]
    exact Real.sqrt_le_sqrt (h v)
  calc Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, (M *ᵥ v) x ^ 2)
      ≤ Real.sqrt (∑ x, u x ^ 2) * (t * Real.sqrt (∑ x, v x ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- A real operator bound holds for the complexified matrix. -/
private theorem jumpDom_opLe_of_real {M : Matrix ι ι ℝ} {t : ℝ}
    (h : ∀ v : ι → ℝ, ∑ x, (M *ᵥ v) x ^ 2 ≤ t ^ 2 * ∑ x, v x ^ 2) :
    Anderson2D.Warm.OpLe (M.map (fun r => (r : ℂ))) t := by
  intro z
  have hre : ∀ x, ((M.map (fun r => (r : ℂ))) *ᵥ z) x =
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

/-- A complex operator bound restricts to real vectors. -/
private theorem jumpDom_real_of_opLe {M : Matrix ι ι ℝ} {t : ℝ}
    (h : Anderson2D.Warm.OpLe (M.map (fun r => (r : ℂ))) t) (v : ι → ℝ) :
    ∑ x, (M *ᵥ v) x ^ 2 ≤ t ^ 2 * ∑ x, v x ^ 2 := by
  have h1 := h (fun y => (v y : ℂ))
  have e1 : ∀ x, ((M.map (fun r => (r : ℂ))) *ᵥ fun y => (v y : ℂ)) x = (((M *ᵥ v) x : ℝ) : ℂ) := by
    intro x
    simp [mulVec, dotProduct]
  simp only [e1, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  exact h1

/-- Cauchy–Schwarz for a positive semidefinite symmetric form. -/
private theorem jumpDom_form_cs {A : Matrix ι ι ℝ} (hA : Aᵀ = A)
    (hpos : ∀ f : ι → ℝ, 0 ≤ f ⬝ᵥ (A *ᵥ f)) (u v : ι → ℝ) :
    (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) := by
  have hsym : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  have hq : ∀ x : ℝ, 0 ≤ (v ⬝ᵥ (A *ᵥ v)) * (x * x) + (2 * (u ⬝ᵥ (A *ᵥ v))) * x +
      (u ⬝ᵥ (A *ᵥ u)) := by
    intro x
    have := hpos (u + x • v)
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hsym] at this
    nlinarith [this]
  have := discrim_le_zero hq
  rw [discrim] at this
  nlinarith [this]

/-- The operator bound of the off-diagonal block matrix `[[0, M], [0, 0]]` is that of `M`. -/
private theorem jumpDom_block_iff (M : Matrix ι ι ℝ) (t : ℝ) :
    (∀ v : ι ⊕ ι → ℝ, ∑ x, ((fromBlocks 0 M 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *ᵥ v) x ^ 2 ≤
      t ^ 2 * ∑ x, v x ^ 2) ↔
      ∀ v : ι → ℝ, ∑ x, (M *ᵥ v) x ^ 2 ≤ t ^ 2 * ∑ x, v x ^ 2 := by
  have hT : ∀ v : ι ⊕ ι → ℝ, ∑ x, ((fromBlocks 0 M 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *ᵥ v) x ^ 2 =
      ∑ x, (M *ᵥ fun y => v (Sum.inr y)) x ^ 2 := by
    intro v
    rw [Fintype.sum_sum_type]
    simp [fromBlocks_mulVec, Sum.elim]
    rfl
  constructor
  · intro h v
    have h1 := h (Sum.elim 0 v)
    rw [hT, Fintype.sum_sum_type] at h1
    simpa using h1
  · intro h v
    rw [hT, Fintype.sum_sum_type]
    refine (h _).trans ?_
    have : 0 ≤ ∑ x, v (Sum.inl x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    nlinarith [sq_nonneg t]

variable [DecidableEq ι]

/-- The conjugated block matrix for the weight `a` on the first copy and `b⁻¹` on the second. -/
private theorem jumpDom_block_conj (M : Matrix ι ι ℝ) (a b : ι → ℝ) (hb : ∀ y, 0 < b y) (r : ℝ) :
    Anderson2D.Warm.Dg (Sum.elim a fun y => (b y)⁻¹) r *
        (fromBlocks 0 M 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).map (fun s => (s : ℂ)) *
        Anderson2D.Warm.Dg (Sum.elim a fun y => (b y)⁻¹) (-r) =
      (fromBlocks 0 (diagonal (fun x => a x ^ r) * M * diagonal (fun y => b y ^ r)) 0 0 :
        Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).map (fun s => (s : ℂ)) := by
  ext p q
  rcases p with x | x <;> rcases q with y | y
  · simp [Anderson2D.Warm.Dg, diagonal_mul, mul_diagonal]
  · have hy : (b y)⁻¹ ^ (-r) = b y ^ r := by
      rw [Real.rpow_neg (inv_nonneg.2 (hb y).le), Real.inv_rpow (hb y).le, inv_inv]
    simp [Anderson2D.Warm.Dg, diagonal_mul, mul_diagonal, hy]
  · simp [Anderson2D.Warm.Dg, diagonal_mul, mul_diagonal]
  · simp [Anderson2D.Warm.Dg, diagonal_mul, mul_diagonal]

/-- Two-weight interpolation: for positive `a, b` and `0 ≤ θ ≤ 1`,
`‖a^θMb^θ‖ ≤ ‖M‖^{1−θ}‖aMb‖^θ`. -/
private theorem jumpDom_interp (M : Matrix ι ι ℝ) (a b : ι → ℝ) (ha : ∀ x, 0 < a x)
    (hb : ∀ y, 0 < b y) (θ t₀ t₁ : ℝ) (hθ : 0 ≤ θ ∧ θ ≤ 1) (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁)
    (h₀ : ∀ v : ι → ℝ, ∑ x, (M *ᵥ v) x ^ 2 ≤ t₀ ^ 2 * ∑ x, v x ^ 2)
    (h₁ : ∀ v : ι → ℝ, ∑ x, ((diagonal a * M * diagonal b) *ᵥ v) x ^ 2 ≤
      t₁ ^ 2 * ∑ x, v x ^ 2) (v : ι → ℝ) :
    ∑ x, ((diagonal (fun x => a x ^ θ) * M * diagonal (fun y => b y ^ θ)) *ᵥ v) x ^ 2 ≤
      (t₀ ^ (1 - θ) * t₁ ^ θ) ^ 2 * ∑ x, v x ^ 2 := by
  set w : ι ⊕ ι → ℝ := Sum.elim a fun y => (b y)⁻¹
  have hw : ∀ p, 0 < w p := by
    rintro (x | y)
    · exact ha x
    · exact inv_pos.2 (hb y)
  have e1 := jumpDom_block_conj M a b hb 1
  have eθ := jumpDom_block_conj M a b hb θ
  simp only [Real.rpow_one] at e1
  have H0 : Anderson2D.Warm.OpLe
      ((fromBlocks 0 M 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).map (fun s => (s : ℂ))) t₀ := by
    apply jumpDom_opLe_of_real
    exact (jumpDom_block_iff M t₀).2 h₀
  have H1 : Anderson2D.Warm.OpLe (Anderson2D.Warm.Dg w 1 *
      (fromBlocks 0 M 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).map (fun s => (s : ℂ)) *
      Anderson2D.Warm.Dg w (-1)) t₁ := by
    rw [e1]
    apply jumpDom_opLe_of_real
    refine (jumpDom_block_iff _ t₁).2 ?_
    simpa using h₁
  have H := Anderson2D.Warm.threeLines_conj _ w θ t₀ t₁ hw hθ ht₀ ht₁ H0 H1
  rw [eθ] at H
  exact (jumpDom_block_iff _ _).1 (jumpDom_real_of_opLe H) v

end General

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `f(A) = U diag(f(λ)) Uᵀ` in the orthonormal eigenbasis of a real symmetric `A`. -/
private theorem jumpDom_cfc_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun k => f (hA.eigenvalues k)) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rfl

/-- The eigenvector matrix is orthogonal: `UᵀU = 1`. -/
private theorem jumpDom_tU {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  have h := (hA.eigenvectorUnitary).prop
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- The eigenvector matrix is orthogonal: `UUᵀ = 1`. -/
private theorem jumpDom_Ut {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
  have h := (hA.eigenvectorUnitary).prop
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- An orthogonal matrix preserves the sum of squares. -/
private theorem jumpDom_sumsq_orth {Q : Matrix ι ι ℝ} (hQ : Qᵀ * Q = 1) (v : ι → ℝ) :
    ∑ x, (Q *ᵥ v) x ^ 2 = ∑ x, v x ^ 2 := by
  have h1 : ∑ x, (Q *ᵥ v) x ^ 2 = (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by simp [dotProduct, sq]
  have h2 : ∑ x, v x ^ 2 = v ⬝ᵥ v := by simp [dotProduct, sq]
  rw [h1, h2, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec,
    dotProduct_comm]

/-- The bilinear form of `U diag(d) Uᵀ` in the coordinates `Uᵀu`, `Uᵀv`. -/
private theorem jumpDom_bil_diag (U : Matrix ι ι ℝ) (d : ι → ℝ) (u v : ι → ℝ) :
    u ⬝ᵥ ((U * diagonal d * Uᵀ) *ᵥ v) = ∑ k, d k * (Uᵀ *ᵥ u) k * (Uᵀ *ᵥ v) k := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The bilinear form of `f(A)` in the eigen-coordinates. -/
private theorem jumpDom_cfc_bil {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (u v : ι → ℝ) :
    u ⬝ᵥ (cfc f A *ᵥ v) = ∑ k, f (hA.eigenvalues k) *
      ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ u) k *
      ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ v) k := by
  rw [jumpDom_cfc_eq hA f, jumpDom_bil_diag]

/-- The quadratic form of `f(A)` in the eigen-coordinates. -/
private theorem jumpDom_cfc_quad {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (u : ι → ℝ) :
    u ⬝ᵥ (cfc f A *ᵥ u) = ∑ k, f (hA.eigenvalues k) *
      ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ u) k ^ 2 := by
  rw [jumpDom_cfc_bil hA f]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Comparison of the forms of `f(A)` and `g(A)` for `f ≤ c g` on the eigenvalues. -/
private theorem jumpDom_cfc_quad_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    {c : ℝ} (h : ∀ k, f (hA.eigenvalues k) ≤ c * g (hA.eigenvalues k)) (u : ι → ℝ) :
    u ⬝ᵥ (cfc f A *ᵥ u) ≤ c * (u ⬝ᵥ (cfc g A *ᵥ u)) := by
  rw [jumpDom_cfc_quad hA, jumpDom_cfc_quad hA, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h k) (sq_nonneg _)

omit [Fintype ι] [DecidableEq ι] in
/-- A real symmetric matrix is Hermitian. -/
private theorem jumpDom_herm {A : Matrix ι ι ℝ} (hA : A.IsSymm) : A.IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial]
  exact hA

/-- Continuity on the finite spectrum of a real matrix. -/
private theorem jumpDom_cont (A : Matrix ι ι ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  A.finite_real_spectrum.continuousOn f

/-- The resolvent identities `L·L(L² + μ²)⁻¹ + μ·μ(L² + μ²)⁻¹ = 1` and
`L·μ(L² + μ²)⁻¹ = μ·L(L² + μ²)⁻¹`. -/
private theorem jumpDom_res_real {L : Matrix ι ι ℝ} (hL : L.IsHermitian) {μ : ℝ} (hμ : 0 < μ) :
    L * cfc (fun t => t / (t ^ 2 + μ ^ 2)) L + μ • cfc (fun t => μ / (t ^ 2 + μ ^ 2)) L = 1 ∧
      L * cfc (fun t => μ / (t ^ 2 + μ ^ 2)) L = μ • cfc (fun t => t / (t ^ 2 + μ ^ 2)) L := by
  have hsa : IsSelfAdjoint L := hL
  have hmul : ∀ f : ℝ → ℝ, L * cfc f L = cfc (fun t => t * f t) L := fun f => by
    rw [cfc_mul _ _ L (jumpDom_cont L _) (jumpDom_cont L _), cfc_id' ℝ L hsa]
  constructor
  · rw [hmul, ← cfc_smul μ _ L (jumpDom_cont L _),
      ← cfc_add L _ _ (jumpDom_cont L _) (jumpDom_cont L _), ← cfc_const_one ℝ L]
    congr 1
    funext t
    have : 0 < t ^ 2 + μ ^ 2 := by positivity
    simp only [smul_eq_mul]
    field_simp
  · rw [hmul, ← cfc_smul μ _ L (jumpDom_cont L _)]
    congr 1
    funext t
    simp only [smul_eq_mul]
    ring

/-- `(L − iμ)⁻¹ = L(L² + μ²)⁻¹ + iμ(L² + μ²)⁻¹` for a real symmetric `L` and `μ > 0`. -/
private theorem jumpDom_res_inv {L : Matrix ι ι ℝ} (hL : L.IsHermitian) {μ : ℝ} (hμ : 0 < μ) :
    (L.map (fun r => (r : ℂ)) - (Complex.I * (μ : ℂ)) • (1 : Matrix ι ι ℂ))⁻¹ =
      (cfc (fun t => t / (t ^ 2 + μ ^ 2)) L).map (fun r => (r : ℂ)) +
        Complex.I • (cfc (fun t => μ / (t ^ 2 + μ ^ 2)) L).map (fun r => (r : ℂ)) := by
  obtain ⟨h1, h2⟩ := jumpDom_res_real hL hμ
  set X := cfc (fun t => t / (t ^ 2 + μ ^ 2)) L
  set Y := cfc (fun t => μ / (t ^ 2 + μ ^ 2)) L
  have hm : ∀ A B : Matrix ι ι ℝ, A.map (fun r => (r : ℂ)) * B.map (fun r => (r : ℂ)) =
      (A * B).map (fun r => (r : ℂ)) := fun A B =>
    (Matrix.map_mul (f := Complex.ofRealHom)).symm
  have hs : ∀ (c : ℝ) (A : Matrix ι ι ℝ), (c • A).map (fun r => (r : ℂ)) =
      (c : ℂ) • A.map (fun r => (r : ℂ)) := fun c A => by ext; simp
  have hLX : L.map (fun r => (r : ℂ)) * X.map (fun r => (r : ℂ)) =
      1 - (μ : ℂ) • Y.map (fun r => (r : ℂ)) := by
    rw [hm, eq_sub_of_add_eq h1]
    ext a b
    simp [Matrix.one_apply]
    split_ifs <;> simp
  have hLY : L.map (fun r => (r : ℂ)) * Y.map (fun r => (r : ℂ)) =
      (μ : ℂ) • X.map (fun r => (r : ℂ)) := by
    rw [hm, h2, hs]
  apply Matrix.inv_eq_right_inv
  rw [sub_mul, mul_add, mul_smul_comm, hLX, hLY, smul_mul_assoc, one_mul, smul_add,
    smul_smul, smul_smul]
  have hI : Complex.I * (μ : ℂ) * Complex.I = -(μ : ℂ) := by
    rw [mul_comm, ← mul_assoc, Complex.I_mul_I]; ring
  rw [hI]
  module

/-- The spectral decomposition `A = U diag(λ) Uᵀ`. -/
private theorem jumpDom_herm_decomp {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  have h := jumpDom_cfc_eq hA (fun t => t)
  have h1 : cfc (fun t : ℝ => t) A = A := cfc_id' ℝ A hA
  rw [h1] at h
  exact h

/-- `AU = U diag(λ)`. -/
private theorem jumpDom_mul_U {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A * (hA.eigenvectorUnitary : Matrix ι ι ℝ) =
      (hA.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal hA.eigenvalues := by
  calc A * (hA.eigenvectorUnitary : Matrix ι ι ℝ)
      = ((hA.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal hA.eigenvalues *
          (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ) * (hA.eigenvectorUnitary : Matrix ι ι ℝ) := by
        rw [← jumpDom_herm_decomp hA]
    _ = _ := by rw [Matrix.mul_assoc, jumpDom_tU hA, Matrix.mul_one]

omit [DecidableEq ι] in
/-- `f(A)` is symmetric for a real symmetric `A`. -/
private theorem jumpDom_cfc_transpose [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : (cfc f A)ᵀ = cfc f A := by
  rw [jumpDom_cfc_eq hA]
  simp [transpose_mul, Matrix.mul_assoc]

end Spectral

/-! ### Distances and cells -/

section Site

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private theorem jumpDom_cyclicDist_eq (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Adding an integer `k` moves the least-absolute-value representative by at most `|k|`. -/
private theorem jumpDom_valMinAbs_add_le (a : ZMod l) (k : ℤ) :
    (a + k).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs := by
  have h := ZMod.natAbs_min_of_le_div_two l (a + k).valMinAbs (a.valMinAbs + k)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  omega

/-- The triangle inequality for the cyclic distance. -/
private theorem jumpDom_cyclicDist_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [jumpDom_cyclicDist_eq, jumpDom_cyclicDist_eq, jumpDom_cyclicDist_eq]
  have h := jumpDom_valMinAbs_add_le (a - b) (b - c).valMinAbs
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

/-- The triangle inequality for the torus distance. -/
private theorem jumpDom_torusDist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := jumpDom_cyclicDist_triangle x.1 y.1 z.1
  have h2 := jumpDom_cyclicDist_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- The cyclic distance is symmetric. -/
private theorem jumpDom_cyclicDist_comm (a b : ZMod l) : cyclicDist a b = cyclicDist b a := by
  rw [jumpDom_cyclicDist_eq, jumpDom_cyclicDist_eq, ← neg_sub, ZMod.natAbs_valMinAbs_neg]

/-- The torus distance is symmetric. -/
private theorem jumpDom_torusDist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  rw [torusDist, torusDist, jumpDom_cyclicDist_comm x.1, jumpDom_cyclicDist_comm x.2]

/-- The scaled distance is nonnegative. -/
private theorem jumpDom_rDist_nonneg (d : RespData l) {R : ℝ} (hR : 0 < R) (x z : Site l) :
    0 ≤ rDist d R x z := by
  simp only [rDist, RespData.rho]
  positivity

/-- `r_ij ≥ 0`. -/
private theorem jumpDom_cellR_nonneg {κ : Type*} (d : RespData l) {R : ℝ} (hR : 0 < R)
    (cell : Site l → κ) (i j : κ) : 0 ≤ cellR d R cell i j := by
  apply Real.sInf_nonneg
  rintro _ ⟨p, -, rfl⟩
  exact jumpDom_rDist_nonneg d hR _ _

/-- `r_ij ≤ r_xz` for `x ∈ i` and `z ∈ j`. -/
private theorem jumpDom_cellR_le {κ : Type*} (d : RespData l) {R : ℝ} (hR : 0 < R)
    (cell : Site l → κ) {i j : κ} {x z : Site l} (hx : cell x = i) (hz : cell z = j) :
    cellR d R cell i j ≤ rDist d R x z := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨p, -, rfl⟩
    exact jumpDom_rDist_nonneg d hR _ _
  · exact ⟨(x, z), ⟨hx, hz⟩, rfl⟩

/-- `r_ij = r_ji`. -/
private theorem jumpDom_cellR_comm {κ : Type*} (d : RespData l) (R : ℝ) (cell : Site l → κ)
    (i j : κ) : cellR d R cell i j = cellR d R cell j i := by
  unfold cellR
  congr 1
  ext r
  constructor <;> rintro ⟨p, ⟨h1, h2⟩, rfl⟩ <;>
    exact ⟨(p.2, p.1), ⟨h2, h1⟩, by simp [rDist, RespData.rho, jumpDom_torusDist_comm]⟩

/-- Within one cell the scaled distance in the units `ℓR` is at most `C_c`. -/
private theorem jumpDom_cell_diam {κ : Type*} {d : RespData l} {cell : Site l → κ} {Cc R : ℝ}
    (hG : CellGeom d cell Cc) (hCc : 0 < Cc) (hR : 1 ≤ R) {x z : Site l}
    (hxz : cell x = cell z) : (torusDist x z : ℝ) * Real.sqrt d.h / R ≤ Cc := by
  have h1 := hG.1 x z hxz
  have hR0 : 0 < R := by linarith
  rcases (Real.sqrt_nonneg d.h).lt_or_eq with hs | hs
  · rw [le_div_iff₀ hs] at h1
    calc (torusDist x z : ℝ) * Real.sqrt d.h / R ≤ (torusDist x z : ℝ) * Real.sqrt d.h :=
          div_le_self (by positivity) hR
      _ ≤ Cc := h1
  · rw [← hs, mul_zero, zero_div]
    exact hCc.le

end Site

/-! ### The first endpoint: decay of the blocks of `μ²(L² + μ²)⁻¹` -/

section EndZero

/-- `C_μ = (L − iμ)⁻¹` under `C⁻¹ = L − i`. -/
private theorem jumpDom_passiveC {d : RespData l}
    (hCinv : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (μ : ℝ) : passiveC d.C μ =
      ((realL d).map (fun r => (r : ℂ)) -
        (Complex.I * (μ : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ := by
  rw [passiveC, hCinv, sub_sub, ← add_smul]
  congr 3
  push_cast
  ring

/-- For real `u, v`, the form of `μ²(L² + μ²)⁻¹` is the imaginary part of the form of `μC_μ`. -/
private theorem jumpDom_form_im {d : RespData l}
    (hCinv : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) {μ : ℝ} (hμ : 0 < μ) (u v : Site l → ℝ) :
    u ⬝ᵥ (cfc (fun t => μ ^ 2 / (t ^ 2 + μ ^ 2)) (realL d) *ᵥ v) =
      (∑ x, (u x : ℂ) * (((μ : ℂ) • passiveC d.C μ) *ᵥ fun z => (v z : ℂ)) x).im := by
  have hH := jumpDom_herm hL
  have hY : cfc (fun t => μ ^ 2 / (t ^ 2 + μ ^ 2)) (realL d) =
      μ • cfc (fun t => μ / (t ^ 2 + μ ^ 2)) (realL d) := by
    rw [← cfc_smul μ _ (realL d) (jumpDom_cont (realL d) _)]
    congr 1
    funext t
    simp only [smul_eq_mul]
    ring
  rw [hY, jumpDom_passiveC hCinv, jumpDom_res_inv hH hμ]
  simp only [dotProduct, mulVec, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  simp [Complex.mul_im, Complex.mul_re]

/-- Complex Cauchy–Schwarz with a real left factor. -/
private theorem jumpDom_abs_im_le (a : Site l → ℝ) (z : Site l → ℂ) :
    |(∑ x, (a x : ℂ) * z x).im| ≤
      Real.sqrt (∑ x, a x ^ 2) * Real.sqrt (∑ x, ‖z x‖ ^ 2) := by
  refine (Complex.abs_im_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans ?_
  have h := jumpDom_abs_dot_le (fun x => |a x|) (fun x => ‖z x‖)
  simp only [sq_abs] at h
  refine le_trans ?_ ((le_abs_self _).trans h)
  simp [dotProduct]

/-- A pointwise bound `|f_x| ≤ c|g_x|` gives `√(Σf²) ≤ c√(Σg²)`. -/
private theorem jumpDom_sqrt_sum_le {f g : Site l → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, f x ^ 2 ≤ c ^ 2 * g x ^ 2) :
    Real.sqrt (∑ x, f x ^ 2) ≤ c * Real.sqrt (∑ x, g x ^ 2) := by
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c), Finset.mul_sum]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => h x)

/-- The first endpoint at one width `μ ≥ 1`: for `u` on the cell `i` and `v` on the cell `j`,
`|⟨u, μ²(L² + μ²)⁻¹v⟩| ≤ Ce^{a_*C_c^b}e^{−a_*r_ij^b}‖u‖‖v‖`. -/
private theorem jumpDom_end0_mu {d : RespData l} {aS bS R C Cc : ℝ} {κ : Type*}
    {cell : Site l → κ} (hC : 0 < C) (haS : 0 < aS) (hbS : 0 < bS) (hR : 1 ≤ R) (hCc : 0 < Cc)
    (hCinv : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (hSF : SpatialFirst d distFam aS bS R C) (hG : CellGeom d cell Cc)
    {μ : ℝ} (hμ : 1 ≤ μ) (i j : κ) (u v : Site l → ℝ) (hu : ∀ x, cell x ≠ i → u x = 0)
    (hv : ∀ x, cell x ≠ j → v x = 0) :
    |u ⬝ᵥ (cfc (fun t => μ ^ 2 / (t ^ 2 + μ ^ 2)) (realL d) *ᵥ v)| ≤
      C * Real.exp (aS * Cc ^ bS) * Real.exp (-(aS * cellR d R cell i j ^ bS)) *
        Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, v x ^ 2) := by
  have hR0 : 0 < R := by linarith
  by_cases hj : ∃ x₀, cell x₀ = j
  swap
  · have hv0 : v = 0 := funext fun x => hv x fun h => hj ⟨x, h⟩
    subst hv0
    simp only [mulVec_zero, dotProduct_zero, abs_zero]
    positivity
  obtain ⟨x₀, hx₀⟩ := hj
  have hμ0 : 0 < μ := by linarith
  set F : Site l → ℝ := fun z => (torusDist x₀ z : ℝ) with hFdef
  have hW := hSF.2 μ hμ F ⟨x₀, rfl⟩ 1 (Or.inl rfl)
  set E : ℝ → Matrix (Site l) (Site l) ℂ := fun σ => expWeight d aS bS R σ F with hEdef
  set φ : Site l → ℝ := fun x => aS * (F x * Real.sqrt d.h / R) ^ bS with hφ
  have hEE : E (-1) * E 1 = 1 := by
    simp only [hEdef, expWeight, diagonal_mul_diagonal, ← Complex.ofReal_mul, ← Real.exp_add]
    rw [← diagonal_one]
    congr 1
    funext x
    simp
  set Wm := E 1 * ((μ : ℂ) • passiveC d.C μ) * E (-1) with hWm
  have hdec : (μ : ℂ) • passiveC d.C μ = E (-1) * Wm * E 1 := by
    rw [hWm, ← mul_assoc, ← mul_assoc, hEE, one_mul, mul_assoc, hEE, mul_one]
  set y : Site l → ℂ := E 1 *ᵥ fun z => (v z : ℂ) with hy
  have hsum : ∑ x, (u x : ℂ) * (((μ : ℂ) • passiveC d.C μ) *ᵥ fun z => (v z : ℂ)) x =
      ∑ x, ((u x * Real.exp (-1 * φ x) : ℝ) : ℂ) * (Wm *ᵥ y) x := by
    rw [hdec, ← mulVec_mulVec, ← mulVec_mulVec, ← hy]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show E (-1) = expWeight d aS bS R (-1) F from rfl, expWeight, mulVec_diagonal,
      Complex.ofReal_mul]
    have he : Real.exp (-1 * φ x) = Real.exp (-1 * aS * (F x * Real.sqrt d.h / R) ^ bS) := by
      congr 1
      simp only [hφ]
      ring
    rw [he]
    ring
  rw [jumpDom_form_im hCinv hL hμ0, hsum]
  refine (jumpDom_abs_im_le _ _).trans ?_
  -- the three factors
  have hr0 := jumpDom_cellR_nonneg d hR0 cell i j
  have hU : Real.sqrt (∑ x, (u x * Real.exp (-1 * φ x)) ^ 2) ≤
      Real.exp (-(aS * cellR d R cell i j ^ bS)) * Real.sqrt (∑ x, u x ^ 2) := by
    refine jumpDom_sqrt_sum_le (Real.exp_pos _).le fun x => ?_
    by_cases hx : cell x = i
    · have hle : cellR d R cell i j ≤ F x * Real.sqrt d.h / R := by
        have := jumpDom_cellR_le d hR0 cell hx hx₀
        simpa [rDist, RespData.rho, hFdef, jumpDom_torusDist_comm x₀ x] using this
      have hpow : aS * cellR d R cell i j ^ bS ≤ φ x :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr0 hle hbS.le) haS.le
      have he : Real.exp (-1 * φ x) ≤ Real.exp (-(aS * cellR d R cell i j ^ bS)) :=
        Real.exp_le_exp.2 (by linarith)
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le he 2)
        (sq_nonneg _)
    · rw [hu x hx]; simp
  have hV : Real.sqrt (∑ x, ‖y x‖ ^ 2) ≤
      Real.exp (aS * Cc ^ bS) * Real.sqrt (∑ x, v x ^ 2) := by
    have hy' : ∀ x, ‖y x‖ = |v x * Real.exp (1 * φ x)| := by
      intro x
      simp only [hy, hEdef, expWeight, mulVec_diagonal, hφ]
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
      ring_nf
    simp only [hy', sq_abs]
    refine jumpDom_sqrt_sum_le (Real.exp_pos _).le fun x => ?_
    by_cases hx : cell x = j
    · have hd := jumpDom_cell_diam hG hCc hR (hx₀.trans hx.symm)
      have hF0 : 0 ≤ F x * Real.sqrt d.h / R := by positivity
      have hpow : φ x ≤ aS * Cc ^ bS :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hF0 hd hbS.le) haS.le
      have he : Real.exp (1 * φ x) ≤ Real.exp (aS * Cc ^ bS) :=
        Real.exp_le_exp.2 (by linarith)
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le he 2)
        (sq_nonneg _)
    · rw [hv x hx]; simp
  have hWy : Real.sqrt (∑ x, ‖(Wm *ᵥ y) x‖ ^ 2) ≤ C * Real.sqrt (∑ x, ‖y x‖ ^ 2) := by
    rw [← Real.sqrt_sq hC.le, ← Real.sqrt_mul (sq_nonneg C)]
    exact Real.sqrt_le_sqrt (hW y)
  calc Real.sqrt (∑ x, (u x * Real.exp (-1 * φ x)) ^ 2) * Real.sqrt (∑ x, ‖(Wm *ᵥ y) x‖ ^ 2)
      ≤ (Real.exp (-(aS * cellR d R cell i j ^ bS)) * Real.sqrt (∑ x, u x ^ 2)) *
          (C * (Real.exp (aS * Cc ^ bS) * Real.sqrt (∑ x, v x ^ 2))) := by
        refine mul_le_mul hU (hWy.trans ?_) (Real.sqrt_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hV hC.le
    _ = _ := by ring

/-- The dyadic summand at `μ = 2^k`: `2^{1.02k}/(t² + 4^k) = 2^{−.98k}·μ²/(t² + μ²)`. -/
private theorem jumpDom_dyad_term (t : ℝ) (k : ℕ) :
    (2 : ℝ) ^ ((2 - 0.98 : ℝ) * (k : ℝ)) / (t ^ 2 + 4 ^ k) =
      ((2 : ℝ) ^ (-(0.98 : ℝ))) ^ k * (((2 : ℝ) ^ k) ^ 2 / (t ^ 2 + ((2 : ℝ) ^ k) ^ 2)) := by
  have h4 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2 : (2 : ℝ) ^ ((2 - 0.98 : ℝ) * (k : ℝ)) = ((2 : ℝ) ^ (-(0.98 : ℝ))) ^ k * 4 ^ k := by
    rw [Real.rpow_mul_natCast (by norm_num), ← mul_pow]
    congr 1
    rw [show (2 - 0.98 : ℝ) = 2 + (-(0.98 : ℝ)) by ring, Real.rpow_add two_pos]
    norm_num
    ring
  rw [h4, h2, mul_div_assoc]

/-- The form of `𝔇'` as the dyadic sum of the forms of `2^{−.98k}μ²(L² + μ²)⁻¹`, `μ = 2^k`. -/
private theorem jumpDom_dyad_bil {L : Matrix (Site l) (Site l) ℝ} (hL : L.IsHermitian)
    (u v : Site l → ℝ) :
    Summable (fun k : ℕ => ((2 : ℝ) ^ (-(0.98 : ℝ))) ^ k *
      (u ⬝ᵥ (cfc (fun t => ((2 : ℝ) ^ k) ^ 2 / (t ^ 2 + ((2 : ℝ) ^ k) ^ 2)) L *ᵥ v))) ∧
    u ⬝ᵥ (dyadD L *ᵥ v) = ∑' k : ℕ, ((2 : ℝ) ^ (-(0.98 : ℝ))) ^ k *
      (u ⬝ᵥ (cfc (fun t => ((2 : ℝ) ^ k) ^ 2 / (t ^ 2 + ((2 : ℝ) ^ k) ^ 2)) L *ᵥ v)) := by
  set U := (hL.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ)
  set lam := hL.eigenvalues
  have hterm : ∀ k : ℕ, ((2 : ℝ) ^ (-(0.98 : ℝ))) ^ k *
      (u ⬝ᵥ (cfc (fun t => ((2 : ℝ) ^ k) ^ 2 / (t ^ 2 + ((2 : ℝ) ^ k) ^ 2)) L *ᵥ v)) =
      ∑ m, (2 : ℝ) ^ ((2 - 0.98 : ℝ) * (k : ℝ)) / (lam m ^ 2 + 4 ^ k) *
        (Uᵀ *ᵥ u) m * (Uᵀ *ᵥ v) m := by
    intro k
    rw [jumpDom_cfc_bil hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [jumpDom_dyad_term]
    ring
  have hsum : ∀ m, Summable (fun k : ℕ => (2 : ℝ) ^ ((2 - 0.98 : ℝ) * (k : ℝ)) /
      (lam m ^ 2 + 4 ^ k) * (Uᵀ *ᵥ u) m * (Uᵀ *ᵥ v) m) := fun m =>
    (((dyad_scalar (p := 0.98) (by norm_num) (by norm_num) (lam m)).1.mul_right _).mul_right _)
  simp_rw [hterm]
  refine ⟨summable_sum fun m _ => hsum m, ?_⟩
  rw [dyadD, jumpDom_cfc_bil hL, Summable.tsum_finsetSum fun m _ => hsum m]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [tsum_mul_right, tsum_mul_right]

/-- The first endpoint: for `u` on the cell `i` and `v` on the cell `j`,
`|⟨u, 𝔇'v⟩| ≤ Ce^{a_*C_c^b}(1 − 2^{−.98})⁻¹e^{−a_*r_ij^b}‖u‖‖v‖`. -/
private theorem jumpDom_end0 {d : RespData l} {aS bS R C Cc : ℝ} {κ : Type*}
    {cell : Site l → κ} (hC : 0 < C) (haS : 0 < aS) (hbS : 0 < bS) (hR : 1 ≤ R) (hCc : 0 < Cc)
    (hCinv : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (hSF : SpatialFirst d distFam aS bS R C) (hG : CellGeom d cell Cc)
    (i j : κ) (u v : Site l → ℝ) (hu : ∀ x, cell x ≠ i → u x = 0)
    (hv : ∀ x, cell x ≠ j → v x = 0) :
    |u ⬝ᵥ (dyadD (realL d) *ᵥ v)| ≤
      C * Real.exp (aS * Cc ^ bS) / (1 - (2 : ℝ) ^ (-(0.98 : ℝ))) *
        Real.exp (-(aS * cellR d R cell i j ^ bS)) *
        Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, v x ^ 2) := by
  obtain ⟨hs, he⟩ := jumpDom_dyad_bil (jumpDom_herm hL) u v
  set s : ℝ := (2 : ℝ) ^ (-(0.98 : ℝ)) with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  set B := C * Real.exp (aS * Cc ^ bS) * Real.exp (-(aS * cellR d R cell i j ^ bS)) *
    Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, v x ^ 2) with hB
  have hk : ∀ k : ℕ, |s ^ k * (u ⬝ᵥ (cfc (fun t => ((2 : ℝ) ^ k) ^ 2 /
      (t ^ 2 + ((2 : ℝ) ^ k) ^ 2)) (realL d) *ᵥ v))| ≤ s ^ k * B := by
    intro k
    rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 k)]
    exact mul_le_mul_of_nonneg_left (jumpDom_end0_mu hC haS hbS hR hCc hCinv hL hSF hG
      (one_le_pow₀ one_le_two) i j u v hu hv) (pow_nonneg hs0 k)
  have hg : Summable (fun k : ℕ => s ^ k * B) :=
    (summable_geometric_of_lt_one hs0 hs1).mul_right B
  have htot : ∑' k : ℕ, s ^ k * B = B / (1 - s) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hs0 hs1]
    ring
  rw [he]
  have h1 : ∑' k : ℕ, s ^ k * (u ⬝ᵥ (cfc (fun t => ((2 : ℝ) ^ k) ^ 2 /
      (t ^ 2 + ((2 : ℝ) ^ k) ^ 2)) (realL d) *ᵥ v)) ≤ B / (1 - s) := by
    rw [← htot]
    exact hs.tsum_le_tsum (fun k => (le_abs_self _).trans (hk k)) hg
  have h2 : -(∑' k : ℕ, s ^ k * (u ⬝ᵥ (cfc (fun t => ((2 : ℝ) ^ k) ^ 2 /
      (t ^ 2 + ((2 : ℝ) ^ k) ^ 2)) (realL d) *ᵥ v))) ≤ B / (1 - s) := by
    rw [← htot, ← tsum_neg]
    exact hs.neg.tsum_le_tsum (fun k => (neg_le_abs _).trans (hk k)) hg
  have h3 : B / (1 - s) = C * Real.exp (aS * Cc ^ bS) / (1 - s) *
      Real.exp (-(aS * cellR d R cell i j ^ bS)) *
      Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, v x ^ 2) := by
    rw [hB]; ring
  rw [← h3]
  exact abs_le.2 ⟨by linarith, h1⟩

end EndZero

/-! ### The cell blocks of `𝔇` -/

section Cells

variable {κ : Type*}

open scoped Classical in
/-- `π_i v` is `v` on the cell `i` and `0` off it. -/
private theorem jumpDom_cellProj_mulVec (cell : Site l → κ) (i : κ) (v : Site l → ℝ)
    (x : Site l) : (cellProj cell i *ᵥ v) x = if cell x = i then v x else 0 := by
  classical
  simp only [cellProj, mulVec_diagonal]
  split_ifs <;> simp

omit [NeZero l] in
/-- `π_i` is symmetric. -/
private theorem jumpDom_cellProj_transpose (cell : Site l → κ) (i : κ) :
    (cellProj cell i)ᵀ = cellProj cell i := by
  classical
  simp [cellProj]

/-- The block of the cell `i` is `π_i X π_i`. -/
private theorem jumpDom_cellBlock_eq (cell : Site l → κ) (i : κ)
    (X : Matrix (Site l) (Site l) ℝ) :
    cellBlock cell i X = cellProj cell i * X * cellProj cell i := by
  classical
  ext x z
  simp only [cellBlock, cellProj, mul_diagonal, diagonal_mul, of_apply]
  split_ifs <;> simp_all

/-- `𝔇 = (1 + L²)^{−.49}` is symmetric. -/
private theorem jumpDom_dpow_transpose {L : Matrix (Site l) (Site l) ℝ} (hL : L.IsHermitian) :
    (dpow 0.98 L)ᵀ = dpow 0.98 L :=
  jumpDom_cfc_transpose hL _

/-- `𝔇'` is symmetric. -/
private theorem jumpDom_dyadD_transpose {L : Matrix (Site l) (Site l) ℝ} (hL : L.IsHermitian) :
    (dyadD L)ᵀ = dyadD L :=
  jumpDom_cfc_transpose hL _

/-- `𝔇` is positive definite. -/
private theorem jumpDom_dpow_pos {L : Matrix (Site l) (Site l) ℝ} (hL : L.IsHermitian)
    (f : Site l → ℝ) : 0 ≤ f ⬝ᵥ (dpow 0.98 L *ᵥ f) ∧ (f ⬝ᵥ (dpow 0.98 L *ᵥ f) = 0 → f = 0) := by
  have hq := jumpDom_cfc_quad hL (fun t : ℝ => (1 + t ^ 2) ^ (-0.98 / 2 : ℝ)) f
  have hpos : ∀ k, 0 < (1 + hL.eigenvalues k ^ 2) ^ (-0.98 / 2 : ℝ) := fun k => by positivity
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ (1 + hL.eigenvalues k ^ 2) ^ (-0.98 / 2 : ℝ) *
      ((hL.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ)ᵀ *ᵥ f) k ^ 2 :=
    fun k _ => mul_nonneg (hpos k).le (sq_nonneg _)
  have hd : f ⬝ᵥ (dpow 0.98 L *ᵥ f) = ∑ k, (1 + hL.eigenvalues k ^ 2) ^ (-0.98 / 2 : ℝ) *
      ((hL.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ)ᵀ *ᵥ f) k ^ 2 := hq
  refine ⟨hd ▸ Finset.sum_nonneg hnn, fun h0 => ?_⟩
  rw [hd, Finset.sum_eq_zero_iff_of_nonneg hnn] at h0
  have hc : ∀ k, ((hL.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ)ᵀ *ᵥ f) k = 0 := fun k => by
    have := h0 k (Finset.mem_univ _)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hpos k).ne'
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
  have hs := jumpDom_sumsq_orth (Q := (hL.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ)ᵀ)
    (by rw [transpose_transpose]; exact jumpDom_Ut hL) f
  simp only [hc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    at hs
  funext x
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (f x))).1 hs.symm x
    (Finset.mem_univ _)
  simpa using this

/-- The three forms: `0 ≤ ⟨u, 𝔇'u⟩ ≤ c₁⟨u, 𝔇u⟩` and `⟨u, 𝔇u⟩ ≤ 2^{1.98}⟨u, 𝔇'u⟩` (the scalar
comparison (15.6) [co:dyad] at `p = .98`). -/
private theorem jumpDom_forms {L : Matrix (Site l) (Site l) ℝ} (hL : L.IsHermitian)
    (u : Site l → ℝ) :
    0 ≤ u ⬝ᵥ (dyadD L *ᵥ u) ∧
    u ⬝ᵥ (dyadD L *ᵥ u) ≤ (1 / (1 - 2 ^ ((0.98 : ℝ) - 2)) + 1 / (1 - 2 ^ (-(0.98 : ℝ)))) *
      (u ⬝ᵥ (dpow 0.98 L *ᵥ u)) ∧
    u ⬝ᵥ (dpow 0.98 L *ᵥ u) ≤ 2 ^ ((0.98 : ℝ) + 1) * (u ⬝ᵥ (dyadD L *ᵥ u)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dyadD, jumpDom_cfc_quad hL]
    exact Finset.sum_nonneg fun k _ => mul_nonneg
      (tsum_nonneg fun n => by positivity) (sq_nonneg _)
  · rw [dyadD, dpow]
    exact jumpDom_cfc_quad_le hL (fun k =>
      (dyad_scalar (p := 0.98) (by norm_num) (by norm_num) (hL.eigenvalues k)).2.2) u
  · rw [dyadD, dpow]
    refine jumpDom_cfc_quad_le hL (fun k => ?_) u
    have h := (dyad_scalar (p := 0.98) (by norm_num) (by norm_num) (hL.eigenvalues k)).2.1
    have h2 : (2 : ℝ) ^ ((0.98 : ℝ) + 1) * 2 ^ (-((0.98 : ℝ) + 1)) = 1 := by
      rw [← Real.rpow_add two_pos]; simp
    calc (1 + hL.eigenvalues k ^ 2) ^ (-0.98 / 2 : ℝ)
        = 2 ^ ((0.98 : ℝ) + 1) * (2 ^ (-((0.98 : ℝ) + 1)) *
            (1 + hL.eigenvalues k ^ 2) ^ (-0.98 / 2 : ℝ)) := by rw [← mul_assoc, h2, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- The block `𝔇_i` is symmetric. -/
private theorem jumpDom_block_herm {L : Matrix (Site l) (Site l) ℝ} (hL : L.IsHermitian)
    (cell : Site l → κ) (i : κ) : (cellBlock cell i (dpow 0.98 L)).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial, jumpDom_cellBlock_eq, transpose_mul, transpose_mul,
    jumpDom_cellProj_transpose, jumpDom_dpow_transpose hL, Matrix.mul_assoc]

/-- The form of `𝔇_i` at `f` is the form of `𝔇` at `π_i f`. -/
private theorem jumpDom_block_quad (L : Matrix (Site l) (Site l) ℝ) (cell : Site l → κ) (i : κ)
    (f : Site l → ℝ) : f ⬝ᵥ (cellBlock cell i (dpow 0.98 L) *ᵥ f) =
      (cellProj cell i *ᵥ f) ⬝ᵥ (dpow 0.98 L *ᵥ (cellProj cell i *ᵥ f)) := by
  rw [jumpDom_cellBlock_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, jumpDom_cellProj_transpose]

section Eigen

variable {L : Matrix (Site l) (Site l) ℝ} (hL : L.IsHermitian) {cell : Site l → κ} {i : κ}
  (hP : (cellBlock cell i (dpow 0.98 L)).IsHermitian)
include hL

omit hL in
/-- `𝔇_i U = U diag(λ)` in the eigenbasis of `𝔇_i`. -/
private theorem jumpDom_block_mulU :
    cellBlock cell i (dpow 0.98 L) * (hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) =
      (hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) * diagonal hP.eigenvalues :=
  jumpDom_mul_U hP

/-- The eigenvalues of `𝔇_i` are nonnegative. -/
private theorem jumpDom_block_eig_nonneg (k : Site l) : 0 ≤ hP.eigenvalues k := by
  have hpsd : (cellBlock cell i (dpow 0.98 L)).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hP fun f => by
      rw [star_trivial, jumpDom_block_quad]
      exact (jumpDom_dpow_pos hL _).1
  exact hpsd.eigenvalues_nonneg k

omit hL in
/-- An eigenvector of `𝔇_i` with a positive eigenvalue vanishes off the cell `i`. -/
private theorem jumpDom_block_vec_off {k x : Site l} (hk : 0 < hP.eigenvalues k)
    (hx : cell x ≠ i) : (hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) x k = 0 := by
  have h := congrFun (congrFun (jumpDom_block_mulU hP) x) k
  rw [mul_diagonal, Matrix.mul_apply] at h
  have h0 : ∑ y, cellBlock cell i (dpow 0.98 L) x y *
      (hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) y k = 0 := by
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [cellBlock, hx]
  rw [h0] at h
  rcases mul_eq_zero.1 h.symm with h1 | h1
  · exact h1
  · exact absurd h1 hk.ne'

/-- An eigenvector of `𝔇_i` with eigenvalue `0` vanishes on the cell `i`, since `𝔇` is
positive definite. -/
private theorem jumpDom_block_vec_on {k x : Site l} (hk : hP.eigenvalues k ≤ 0)
    (hx : cell x = i) : (hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) x k = 0 := by
  have hk0 : hP.eigenvalues k = 0 := le_antisymm hk (jumpDom_block_eig_nonneg hL hP k)
  set col : Site l → ℝ := fun y => (hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) y k
  have hPc : cellBlock cell i (dpow 0.98 L) *ᵥ col = 0 := by
    funext y
    have h := congrFun (congrFun (jumpDom_block_mulU hP) y) k
    rw [mul_diagonal, hk0, mul_zero] at h
    rw [Pi.zero_apply, ← h, Matrix.mul_apply]
    rfl
  have hq := jumpDom_block_quad L cell i col
  rw [hPc, dotProduct_zero] at hq
  have hz := (jumpDom_dpow_pos hL _).2 hq.symm
  have := congrFun hz x
  rw [jumpDom_cellProj_mulVec] at this
  simpa [hx, col] using this

omit hL in
/-- A vector `u = Ug` with `g` supported on the positive eigenvalues lies on the cell `i`, has
`Σu² = Σg²` and `⟨u, 𝔇u⟩ = Σ_k λ_k g_k²`. -/
private theorem jumpDom_block_vec (g : Site l → ℝ) (hg : ∀ k, hP.eigenvalues k ≤ 0 → g k = 0) :
    (∀ x, cell x ≠ i → ((hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) *ᵥ g) x = 0) ∧
    ∑ x, ((hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) *ᵥ g) x ^ 2 = ∑ x, g x ^ 2 ∧
    ((hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) *ᵥ g) ⬝ᵥ
      (dpow 0.98 L *ᵥ ((hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) *ᵥ g)) =
      ∑ k, hP.eigenvalues k * g k ^ 2 := by
  have hsupp : ∀ x, cell x ≠ i →
      ((hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) *ᵥ g) x = 0 := by
    intro x hx
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge 0 (hP.eigenvalues k) with hk | hk
    · rw [jumpDom_block_vec_off hP hk hx, zero_mul]
    · rw [hg k hk, mul_zero]
  refine ⟨hsupp, jumpDom_sumsq_orth (jumpDom_tU hP) g, ?_⟩
  have hPi : cellProj cell i *ᵥ ((hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) *ᵥ g) =
      (hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) *ᵥ g := by
    funext x
    rw [jumpDom_cellProj_mulVec]
    split_ifs with hx
    · rfl
    · exact (hsupp x hx).symm
  have h1 := jumpDom_block_quad L cell i ((hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) *ᵥ g)
  rw [hPi] at h1
  rw [← h1]
  calc _ = ((hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) *ᵥ g) ⬝ᵥ
        (((hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) * diagonal hP.eigenvalues *
          (hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ)ᵀ) *ᵥ
        ((hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) *ᵥ g)) := by
        rw [← jumpDom_herm_decomp hP]
    _ = _ := ?_
  rw [jumpDom_bil_diag, mulVec_mulVec, jumpDom_tU hP, one_mulVec]
  exact Finset.sum_congr rfl fun k _ => by ring

open scoped Classical in
/-- `π_i f = U D₊ Uᵀ f` with `D₊` the projection on the positive eigenvalues of `𝔇_i`. -/
private theorem jumpDom_block_proj (f : Site l → ℝ) :
    cellProj cell i *ᵥ f = (hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) *ᵥ
      fun k => if 0 < hP.eigenvalues k then
        ((hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ)ᵀ *ᵥ f) k else 0 := by
  conv_lhs => rw [← one_mulVec (cellProj cell i *ᵥ f), ← jumpDom_Ut hP, ← mulVec_mulVec]
  congr 1
  have hgy := jumpDom_cellProj_mulVec cell i f
  generalize cellProj cell i *ᵥ f = g at hgy ⊢
  funext k
  simp only [mulVec, dotProduct, transpose_apply]
  split_ifs with hk
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [hgy y]
    split_ifs with hy
    · rfl
    · rw [jumpDom_block_vec_off hP hk hy, zero_mul, zero_mul]
  · refine Finset.sum_eq_zero fun y _ => ?_
    rw [hgy y]
    split_ifs with hy
    · rw [jumpDom_block_vec_on hL hP (not_lt.1 hk) hy, zero_mul]
    · rw [mul_zero]

end Eigen

end Cells

/-! ### Assembly of the block decay -/

section Assembly

variable {κ : Type*}

/-- `⟨e, D_p UᵀXV D_q c⟩ = ⟨U D_p e, X V D_q c⟩`. -/
private theorem jumpDom_dot_conj (U V X : Matrix (Site l) (Site l) ℝ) (p q : Site l → ℝ)
    (e c : Site l → ℝ) :
    e ⬝ᵥ ((diagonal p * (Uᵀ * X * V) * diagonal q) *ᵥ c) =
      (U *ᵥ (diagonal p *ᵥ e)) ⬝ᵥ (X *ᵥ (V *ᵥ (diagonal q *ᵥ c))) := by
  simp only [← mulVec_mulVec]
  rw [dotProduct_mulVec, ← mulVec_transpose, diagonal_transpose, dotProduct_mulVec,
    vecMul_transpose]

/-- `Z_i^{−1/2} = U diag((λ^{3/4})^{−1/2}) Uᵀ` in the eigenbasis of `𝔇_i`. -/
private theorem jumpDom_Zisqrt_eq (d : RespData l) (cell : Site l → κ) (i : κ)
    (hP : (cellBlock cell i (dpow 0.98 (realL d))).IsHermitian) :
    cellZisqrt d cell i = (hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) *
      diagonal (fun k => (hP.eigenvalues k ^ (3 / 4 : ℝ)) ^ (-(1 / 2) : ℝ)) *
      (hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ)ᵀ := by
  have h := cfc_comp (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) (fun t : ℝ => t ^ (3 / 4 : ℝ))
    (cellBlock cell i (dpow 0.98 (realL d))) hP
    (((cellBlock cell i (dpow 0.98 (realL d))).finite_real_spectrum.image _).continuousOn _)
    (jumpDom_cont _ _)
  exact h.symm.trans (jumpDom_cfc_eq hP _)

/-- `Z_i = U diag(λ^{3/4}) Uᵀ` in the eigenbasis of `𝔇_i`. -/
private theorem jumpDom_Z_eq (d : RespData l) (cell : Site l → κ) (i : κ)
    (hP : (cellBlock cell i (dpow 0.98 (realL d))).IsHermitian) :
    cellZ d cell i = (hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) *
      diagonal (fun k => hP.eigenvalues k ^ (3 / 4 : ℝ)) *
      (hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ)ᵀ :=
  jumpDom_cfc_eq hP _

open scoped Classical in
/-- At `t ≥ 0`: `(t^{3/4})^{−1/2} = a(t)^{3/4}·1_{t>0}` with `a(t) = t^{−1/2}` for `t > 0` and
`a(0) = 1`. -/
private theorem jumpDom_phi_eq {t : ℝ} (ht : 0 ≤ t) :
    (t ^ (3 / 4 : ℝ)) ^ (-(1 / 2) : ℝ) =
      (if 0 < t then t ^ (-(1 / 2) : ℝ) else 1) ^ (3 / 4 : ℝ) * (if 0 < t then 1 else 0) := by
  split_ifs with h
  · rw [mul_one, ← Real.rpow_mul ht, ← Real.rpow_mul ht]
    norm_num
  · have h0 : t = 0 := le_antisymm (not_lt.1 h) ht
    rw [h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), mul_zero]

/-- The core of the block decay at fixed cells `i, j`. -/
private theorem jumpDom_blockDecay_core {d : RespData l} {aS bS R C Cc : ℝ}
    {cell : Site l → κ} (hC : 0 < C) (haS : 0 < aS) (hbS : 0 < bS) (hR : 1 ≤ R) (hCc : 0 < Cc)
    (hCinv : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (hSF : SpatialFirst d distFam aS bS R C) (hG : CellGeom d cell Cc)
    (i j : κ) (v : Site l → ℝ) :
    ∑ x, ((cellZisqrt d cell i * dyadD (realL d) * cellZisqrt d cell j) *ᵥ v) x ^ 2 ≤
      ((C * Real.exp (aS * Cc ^ bS) / (1 - (2 : ℝ) ^ (-(0.98 : ℝ))) *
          Real.exp (-(aS * cellR d R cell i j ^ bS))) ^ (1 - 3 / 4 : ℝ) *
        (1 / (1 - 2 ^ ((0.98 : ℝ) - 2)) + 1 / (1 - 2 ^ (-(0.98 : ℝ)))) ^ (3 / 4 : ℝ)) ^ 2 *
        ∑ x, v x ^ 2 := by
  classical
  have hH := jumpDom_herm hL
  have hPi := jumpDom_block_herm hH cell i
  have hPj := jumpDom_block_herm hH cell j
  set c₁ : ℝ := 1 / (1 - 2 ^ ((0.98 : ℝ) - 2)) + 1 / (1 - 2 ^ (-(0.98 : ℝ))) with hc₁def
  have hlt1 : (2 : ℝ) ^ ((0.98 : ℝ) - 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hlt2 : (2 : ℝ) ^ (-(0.98 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hc₁ : 0 < c₁ := by
    have h1 : 0 < 1 - (2 : ℝ) ^ ((0.98 : ℝ) - 2) := by linarith
    have h2 : 0 < 1 - (2 : ℝ) ^ (-(0.98 : ℝ)) := by linarith
    positivity
  set t₀ : ℝ := C * Real.exp (aS * Cc ^ bS) / (1 - (2 : ℝ) ^ (-(0.98 : ℝ))) *
    Real.exp (-(aS * cellR d R cell i j ^ bS)) with ht₀def
  have ht₀ : 0 ≤ t₀ := by
    have : 0 < 1 - (2 : ℝ) ^ (-(0.98 : ℝ)) := by linarith
    positivity
  set Ui := (hPi.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) with hUi
  set Uj := (hPj.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) with hUj
  set li := hPi.eigenvalues with hli
  set lj := hPj.eigenvalues with hlj
  set pi : Site l → ℝ := fun k => if 0 < li k then 1 else 0 with hpi
  set pj : Site l → ℝ := fun k => if 0 < lj k then 1 else 0 with hpj
  set a : Site l → ℝ := fun k => if 0 < li k then li k ^ (-(1 / 2) : ℝ) else 1 with ha
  set b : Site l → ℝ := fun k => if 0 < lj k then lj k ^ (-(1 / 2) : ℝ) else 1 with hb
  have ha0 : ∀ k, 0 < a k := fun k => by
    simp only [ha]; split_ifs with h
    · exact Real.rpow_pos_of_pos h _
    · exact one_pos
  have hb0 : ∀ k, 0 < b k := fun k => by
    simp only [hb]; split_ifs with h
    · exact Real.rpow_pos_of_pos h _
    · exact one_pos
  set M := diagonal pi * (Uiᵀ * dyadD (realL d) * Uj) * diagonal pj with hM
  -- the representation of the product
  have hrep : cellZisqrt d cell i * dyadD (realL d) * cellZisqrt d cell j =
      Ui * (diagonal (fun k => a k ^ (3 / 4 : ℝ)) * M * diagonal (fun k => b k ^ (3 / 4 : ℝ))) *
        Ujᵀ := by
    rw [jumpDom_Zisqrt_eq d cell i hPi, jumpDom_Zisqrt_eq d cell j hPj]
    have hφi : diagonal (fun k => (hPi.eigenvalues k ^ (3 / 4 : ℝ)) ^ (-(1 / 2) : ℝ)) =
        diagonal (fun k => a k ^ (3 / 4 : ℝ)) * diagonal pi := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext k
      exact jumpDom_phi_eq (jumpDom_block_eig_nonneg hH hPi k)
    have hφj : diagonal (fun k => (hPj.eigenvalues k ^ (3 / 4 : ℝ)) ^ (-(1 / 2) : ℝ)) =
        diagonal pj * diagonal (fun k => b k ^ (3 / 4 : ℝ)) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext k
      rw [mul_comm]
      exact jumpDom_phi_eq (jumpDom_block_eig_nonneg hH hPj k)
    rw [hφi, hφj, hM]
    simp only [Matrix.mul_assoc]
    rfl
  -- the first endpoint
  have h₀ : ∀ w : Site l → ℝ, ∑ x, (M *ᵥ w) x ^ 2 ≤ t₀ ^ 2 * ∑ x, w x ^ 2 := by
    refine jumpDom_op_of_bil ht₀ fun e c => ?_
    rw [hM, jumpDom_dot_conj]
    have hgi : ∀ k, li k ≤ 0 → (diagonal pi *ᵥ e) k = 0 := fun k hk => by
      simp [mulVec_diagonal, hpi, not_lt.2 hk]
    have hgj : ∀ k, lj k ≤ 0 → (diagonal pj *ᵥ c) k = 0 := fun k hk => by
      simp [mulVec_diagonal, hpj, not_lt.2 hk]
    obtain ⟨hsi, hni, -⟩ := jumpDom_block_vec hPi _ hgi
    obtain ⟨hsj, hnj, -⟩ := jumpDom_block_vec hPj _ hgj
    have hle : ∀ (p : Site l → ℝ) (w : Site l → ℝ), (∀ k, p k = 0 ∨ p k = 1) →
        Real.sqrt (∑ x, (diagonal p *ᵥ w) x ^ 2) ≤ Real.sqrt (∑ x, w x ^ 2) := by
      intro p w hp
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
      rw [mulVec_diagonal]
      rcases hp x with h | h <;> simp [h, sq_nonneg]
    have hpi01 : ∀ k, pi k = 0 ∨ pi k = 1 := fun k => by
      simp only [hpi]; split_ifs <;> simp
    have hpj01 : ∀ k, pj k = 0 ∨ pj k = 1 := fun k => by
      simp only [hpj]; split_ifs <;> simp
    refine (jumpDom_end0 hC haS hbS hR hCc hCinv hL hSF hG i j _ _ hsi hsj).trans ?_
    rw [hni, hnj]
    have := hle pi e hpi01
    have := hle pj c hpj01
    have h0 : 0 ≤ t₀ := ht₀
    rw [ht₀def] at h0 ⊢
    gcongr
  -- the second endpoint
  have h₁ : ∀ w : Site l → ℝ, ∑ x, ((diagonal a * M * diagonal b) *ᵥ w) x ^ 2 ≤
      c₁ ^ 2 * ∑ x, w x ^ 2 := by
    refine jumpDom_op_of_bil hc₁.le fun e c => ?_
    have hM' : diagonal a * M * diagonal b = diagonal (fun k => a k * pi k) *
        (Uiᵀ * dyadD (realL d) * Uj) * diagonal (fun k => pj k * b k) := by
      rw [hM, ← diagonal_mul_diagonal, ← diagonal_mul_diagonal]
      simp only [Matrix.mul_assoc]
    rw [hM', jumpDom_dot_conj]
    have hgi : ∀ k, li k ≤ 0 → (diagonal (fun k => a k * pi k) *ᵥ e) k = 0 := fun k hk => by
      simp [mulVec_diagonal, hpi, not_lt.2 hk]
    have hgj : ∀ k, lj k ≤ 0 → (diagonal (fun k => pj k * b k) *ᵥ c) k = 0 := fun k hk => by
      simp [mulVec_diagonal, hpj, not_lt.2 hk]
    obtain ⟨-, -, hqi⟩ := jumpDom_block_vec hPi _ hgi
    obtain ⟨-, -, hqj⟩ := jumpDom_block_vec hPj _ hgj
    -- the 𝔇-forms of the two vectors are at most `‖e‖²`, `‖c‖²`
    have hform : ∀ (lam p q : Site l → ℝ) (w : Site l → ℝ), (∀ k, 0 ≤ lam k) →
        (∀ k, p k = if 0 < lam k then 1 else 0) →
        (∀ k, q k = if 0 < lam k then lam k ^ (-(1 / 2) : ℝ) else 1) →
        ∑ k, lam k * (diagonal (fun k => q k * p k) *ᵥ w) k ^ 2 ≤ ∑ x, w x ^ 2 := by
      intro lam p q w hlam hp hq
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mulVec_diagonal, hp k, hq k]
      split_ifs with h
      · have h2 : (lam k ^ (-(1 / 2) : ℝ)) ^ 2 = (lam k)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hlam k)]
          norm_num
          exact Real.rpow_neg_one _
        rw [mul_one, mul_pow, h2, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
      · simp [sq_nonneg]
    have hei := hform li pi a e (jumpDom_block_eig_nonneg hH hPi) (fun k => rfl) (fun k => rfl)
    have hec : ∑ k, lj k * (diagonal (fun k => pj k * b k) *ᵥ c) k ^ 2 ≤ ∑ x, c x ^ 2 := by
      have := hform lj pj b c (jumpDom_block_eig_nonneg hH hPj) (fun k => rfl) (fun k => rfl)
      simpa only [mul_comm (pj _)] using this
    set u := Ui *ᵥ (diagonal (fun k => a k * pi k) *ᵥ e)
    set w := Uj *ᵥ (diagonal (fun k => pj k * b k) *ᵥ c)
    have hcs := jumpDom_form_cs (jumpDom_dyadD_transpose hH) (fun f => (jumpDom_forms hH f).1) u w
    have hu1 := (jumpDom_forms hH u).2.1
    have hw1 := (jumpDom_forms hH w).2.1
    have hu0 := (jumpDom_forms hH u).1
    have hw0 := (jumpDom_forms hH w).1
    rw [← hc₁def] at hu1 hw1
    rw [hqi] at hu1
    rw [hqj] at hw1
    have hE : 0 ≤ ∑ x, e x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hC' : 0 ≤ ∑ x, c x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hbound : (u ⬝ᵥ (dyadD (realL d) *ᵥ w)) ^ 2 ≤
        (c₁ * Real.sqrt (∑ x, e x ^ 2) * Real.sqrt (∑ x, c x ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hE, Real.sq_sqrt hC']
      refine hcs.trans ?_
      calc (u ⬝ᵥ (dyadD (realL d) *ᵥ u)) * (w ⬝ᵥ (dyadD (realL d) *ᵥ w))
          ≤ (c₁ * ∑ x, e x ^ 2) * (c₁ * ∑ x, c x ^ 2) := by
            apply mul_le_mul _ _ hw0 (by positivity)
            · exact hu1.trans (mul_le_mul_of_nonneg_left hei hc₁.le)
            · exact hw1.trans (mul_le_mul_of_nonneg_left hec hc₁.le)
        _ = c₁ ^ 2 * (∑ x, e x ^ 2) * (∑ x, c x ^ 2) := by ring
    exact abs_le_of_sq_le_sq' hbound (by positivity) |> fun h => abs_le.2 h
  have hint := jumpDom_interp M a b ha0 hb0 (3 / 4) t₀ c₁ ⟨by norm_num, by norm_num⟩ ht₀ hc₁.le
    h₀ h₁
  rw [hrep, ← mulVec_mulVec, ← mulVec_mulVec, jumpDom_sumsq_orth (jumpDom_tU hPi)]
  refine (hint _).trans ?_
  rw [jumpDom_sumsq_orth (by rw [transpose_transpose]; exact jumpDom_Ut hPj)]

/-- `(U D₁ Uᵀ)(U D₂ Uᵀ) = U D₁D₂ Uᵀ` for an orthogonal `U`. -/
private theorem jumpDom_conj_mul {U : Matrix (Site l) (Site l) ℝ} (hU : Uᵀ * U = 1)
    (p q : Site l → ℝ) :
    (U * diagonal p * Uᵀ) * (U * diagonal q * Uᵀ) = U * diagonal (fun k => p k * q k) * Uᵀ := by
  rw [← diagonal_mul_diagonal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]

/-- `(U D Uᵀ)ᵀ = U D Uᵀ`. -/
private theorem jumpDom_conj_transpose (U : Matrix (Site l) (Site l) ℝ) (p : Site l → ℝ) :
    (U * diagonal p * Uᵀ)ᵀ = U * diagonal p * Uᵀ := by
  simp [transpose_mul, Matrix.mul_assoc]

/-- `π_if = Z_i^{−1/2}(Hf)` and `‖Hf‖² = ⟨f, Z_if⟩` for `H = U diag(λ^{3/8}) Uᵀ`, the square root
of `Z_i`. -/
private theorem jumpDom_proj_factor (d : RespData l) (cell : Site l → κ) (i : κ)
    (hH : (realL d).IsHermitian) (hP : (cellBlock cell i (dpow 0.98 (realL d))).IsHermitian)
    (f : Site l → ℝ) :
    cellProj cell i *ᵥ f = cellZisqrt d cell i *ᵥ
      (((hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) *
        diagonal (fun k => hP.eigenvalues k ^ (3 / 8 : ℝ)) *
        (hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ)ᵀ) *ᵥ f) ∧
    ∑ x, ((((hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) *
        diagonal (fun k => hP.eigenvalues k ^ (3 / 8 : ℝ)) *
        (hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ)ᵀ) *ᵥ f) x ^ 2) =
      f ⬝ᵥ (cellZ d cell i *ᵥ f) := by
  classical
  have hnn := jumpDom_block_eig_nonneg hH hP
  constructor
  · rw [jumpDom_block_proj hH hP, jumpDom_Zisqrt_eq d cell i hP, mulVec_mulVec,
      jumpDom_conj_mul (jumpDom_tU hP)]
    have hd : (fun k => if 0 < hP.eigenvalues k then
        ((hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ)ᵀ *ᵥ f) k else 0) =
        diagonal (fun k => (hP.eigenvalues k ^ (3 / 4 : ℝ)) ^ (-(1 / 2) : ℝ) *
          hP.eigenvalues k ^ (3 / 8 : ℝ)) *ᵥ
          ((hP.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ)ᵀ *ᵥ f) := by
      funext k
      rw [mulVec_diagonal]
      split_ifs with h
      · rw [← Real.rpow_mul (hnn k), ← Real.rpow_add h]
        norm_num
      · have h0 : hP.eigenvalues k = 0 := le_antisymm (not_lt.1 h) (hnn k)
        rw [h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), zero_mul, zero_mul]
    rw [hd, mulVec_mulVec, mulVec_mulVec]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, jumpDom_sumsq_orth (jumpDom_tU hP),
      jumpDom_Z_eq d cell i hP, jumpDom_bil_diag]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mulVec_diagonal, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hnn k)]
    norm_num
    ring

/-- `⟨Sa, y⟩ = ⟨a, Sy⟩` for a symmetric `S`. -/
private theorem jumpDom_dot_symm {S : Matrix (Site l) (Site l) ℝ} (hS : Sᵀ = S)
    (a y : Site l → ℝ) : (S *ᵥ a) ⬝ᵥ y = a ⬝ᵥ (S *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hS, dotProduct_comm]

/-- One pair of cells: `⟨π_if, 𝔇'π_jf⟩ ≤ t‖H_if‖‖H_jf‖` from the block bound `t`. -/
private theorem jumpDom_pair (d : RespData l) (cell : Site l → κ) (i j : κ)
    (hH : (realL d).IsHermitian) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ v : Site l → ℝ, ∑ x, ((cellZisqrt d cell i * dyadD (realL d) * cellZisqrt d cell j) *ᵥ
      v) x ^ 2 ≤ t ^ 2 * ∑ x, v x ^ 2) (f : Site l → ℝ) :
    (cellProj cell i *ᵥ f) ⬝ᵥ (dyadD (realL d) *ᵥ (cellProj cell j *ᵥ f)) ≤
      t * Real.sqrt (f ⬝ᵥ (cellZ d cell i *ᵥ f)) * Real.sqrt (f ⬝ᵥ (cellZ d cell j *ᵥ f)) := by
  have hPi := jumpDom_block_herm hH cell i
  have hPj := jumpDom_block_herm hH cell j
  obtain ⟨hfi, hni⟩ := jumpDom_proj_factor d cell i hH hPi f
  obtain ⟨hfj, hnj⟩ := jumpDom_proj_factor d cell j hH hPj f
  have hS : (cellZisqrt d cell i)ᵀ = cellZisqrt d cell i := by
    rw [jumpDom_Zisqrt_eq d cell i hPi, jumpDom_conj_transpose]
  rw [hfi, hfj, ← hni, ← hnj, jumpDom_dot_symm hS, mulVec_mulVec, mulVec_mulVec]
  exact (le_abs_self _).trans (jumpDom_bil_of_op ht hT _ _)

end Assembly

/-! ### Packing and the Schur sums -/

section Packing

variable {κ : Type*}

/-- `Σ_{n<N} (n + 1)^{−2} ≤ 2`, by `(n + 1)^{−2} ≤ 2((n + 1)^{−1} − (n + 2)^{−1})`. -/
private theorem jumpDom_sum_inv_sq (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 := by
  have h : ∀ N : ℕ, ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hN : (0 : ℝ) ≤ N := N.cast_nonneg
      have key : 1 / ((N : ℝ) + 1) ^ 2 ≤ 2 / ((N : ℝ) + 1) - 2 / (((N + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      push_cast at key ⊢
      linarith
  exact (h N).trans (by linarith [show (0 : ℝ) ≤ 2 / ((N : ℝ) + 1) by positivity])

/-- The stretched exponential beats every polynomial:
`Σ_n (n + 2)²e^{−cn^b}` converges for `c, b > 0`. -/
private theorem jumpDom_summable_stretched {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    Summable (fun n : ℕ => ((n : ℝ) + 2) ^ 2 * Real.exp (-(c * (n : ℝ) ^ b))) := by
  rw [← summable_nat_add_iff 1]
  set k : ℕ := ⌈4 / b⌉₊ with hk
  have hkb : (4 : ℝ) ≤ b * k := by
    have h := Nat.le_ceil (4 / b)
    rw [← hk, div_le_iff₀ hb] at h
    linarith
  have hM : Summable (fun n : ℕ => 9 * (k.factorial : ℝ) / c ^ k * (1 / ((n : ℝ) + 1) ^ 2)) :=
    Summable.mul_left _ (summable_of_sum_range_le (fun n => by positivity) jumpDom_sum_inv_sq)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hM
  push_cast
  set y : ℝ := (n : ℝ) + 1 with hy
  have hy1 : 1 ≤ y := by rw [hy]; linarith [n.cast_nonneg (α := ℝ)]
  have hy0 : 0 < y := by linarith
  have hyb : 0 < y ^ b := Real.rpow_pos_of_pos hy0 b
  have hyk : y ^ 4 ≤ (y ^ b) ^ k := by
    rw [← Real.rpow_mul_natCast hy0.le, ← Real.rpow_natCast y 4]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by exact_mod_cast hkb)
  have hexp := Real.pow_div_factorial_le_exp (c * y ^ b) (by positivity) k
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h1 : Real.exp (-(c * y ^ b)) ≤ k.factorial / (c ^ k * y ^ 4) := by
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    refine le_trans ?_ hexp
    rw [mul_pow]
    gcongr
  have h2 : (y + 2) ^ 2 ≤ 9 * y ^ 2 := by nlinarith
  calc (y + 2) ^ 2 * Real.exp (-(c * y ^ b))
      ≤ 9 * y ^ 2 * (k.factorial / (c ^ k * y ^ 4)) :=
        mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
    _ = 9 * (k.factorial : ℝ) / c ^ k * (1 / y ^ 2) := by
        field_simp

/-- Packing: under `CellGeom` and `h > 0`, at most `C_c(1 + C_c)²(n + 2)²R²` cells `j` have
`r_ij < n + 1`. -/
private theorem jumpDom_count [DecidableEq κ] {d : RespData l} {cell : Site l → κ} {Cc R : ℝ}
    (hG : CellGeom d cell Cc) (hCc : 0 < Cc) (hR : 1 ≤ R) (hh : 0 < d.h) (x₀ : Site l)
    (n : ℕ) :
    (((Finset.univ.image cell).filter
      (fun j => cellR d R cell (cell x₀) j < (n : ℝ) + 1)).card : ℝ) ≤
        Cc * (1 + Cc) ^ 2 * ((n : ℝ) + 2) ^ 2 * R ^ 2 := by
  classical
  have hR0 : 0 < R := by linarith
  have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  set t : ℝ := Cc + ((n : ℝ) + 1) * R with ht
  have ht0 : 0 ≤ t := by positivity
  have hsub : (Finset.univ.image cell).filter
      (fun j => cellR d R cell (cell x₀) j < (n : ℝ) + 1) ⊆
      (Finset.univ.filter fun z => (torusDist x₀ z : ℝ) ≤ t / Real.sqrt d.h).image cell := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_image] at hj
    obtain ⟨⟨z₀, -, hz₀⟩, hlt⟩ := hj
    have hne : ((fun p : Site l × Site l => rDist d R p.1 p.2) ''
        {p | cell p.1 = cell x₀ ∧ cell p.2 = j}).Nonempty := ⟨_, ⟨(x₀, z₀), ⟨rfl, hz₀⟩, rfl⟩⟩
    obtain ⟨r, ⟨p, ⟨hp1, hp2⟩, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne hlt
    rw [Finset.mem_image]
    refine ⟨p.2, ?_, hp2⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : (torusDist x₀ p.1 : ℝ) ≤ Cc / Real.sqrt d.h := hG.1 x₀ p.1 hp1.symm
    have h2 : (torusDist p.1 p.2 : ℝ) * Real.sqrt d.h / R < (n : ℝ) + 1 := hr
    rw [div_lt_iff₀ hR0] at h2
    have h3 : (torusDist p.1 p.2 : ℝ) ≤ ((n : ℝ) + 1) * R / Real.sqrt d.h := by
      rw [le_div_iff₀ hs]; linarith
    have h4 : (torusDist x₀ p.2 : ℝ) ≤ torusDist x₀ p.1 + torusDist p.1 p.2 := by
      exact_mod_cast jumpDom_torusDist_triangle x₀ p.1 p.2
    calc (torusDist x₀ p.2 : ℝ) ≤ Cc / Real.sqrt d.h + ((n : ℝ) + 1) * R / Real.sqrt d.h := by
          linarith
      _ = t / Real.sqrt d.h := by rw [ht]; ring
  have hcard := hG.2 x₀ t ht0
  have hmono : (1 + t) ^ 2 ≤ (1 + Cc) ^ 2 * ((n : ℝ) + 2) ^ 2 * R ^ 2 := by
    have hle : 1 + t ≤ (1 + Cc) * ((n : ℝ) + 2) * R := by
      rw [ht]
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      have h1 : 0 ≤ Cc * (((n : ℝ) + 2) * R - 1) := mul_nonneg hCc.le (by nlinarith)
      nlinarith
    calc (1 + t) ^ 2 ≤ ((1 + Cc) * ((n : ℝ) + 2) * R) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
      _ = _ := by ring
  calc (((Finset.univ.image cell).filter
        (fun j => cellR d R cell (cell x₀) j < (n : ℝ) + 1)).card : ℝ)
      ≤ (((Finset.univ.filter fun z => (torusDist x₀ z : ℝ) ≤ t / Real.sqrt d.h).image
          cell).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ Cc * (1 + t) ^ 2 := by convert hcard
    _ ≤ Cc * ((1 + Cc) ^ 2 * ((n : ℝ) + 2) ^ 2 * R ^ 2) := mul_le_mul_of_nonneg_left hmono hCc.le
    _ = _ := by ring

/-- The Schur row sum: `Σ_j e^{−a_*r_ij^b/4} ≤ C_c(1 + C_c)²R²Σ_n(n + 2)²e^{−a_*n^b/4}`. -/
private theorem jumpDom_rowsum [DecidableEq κ] {d : RespData l} {cell : Site l → κ}
    {aS bS Cc R : ℝ} (haS : 0 < aS) (hbS : 0 < bS) (hG : CellGeom d cell Cc) (hCc : 0 < Cc)
    (hR : 1 ≤ R) (hh : 0 < d.h) (x₀ : Site l) :
    ∑ j ∈ Finset.univ.image cell, Real.exp (-(aS * cellR d R cell (cell x₀) j ^ bS / 4)) ≤
      Cc * (1 + Cc) ^ 2 * R ^ 2 *
        ∑' n : ℕ, ((n : ℝ) + 2) ^ 2 * Real.exp (-(aS / 4 * (n : ℝ) ^ bS)) := by
  have hR0 : 0 < R := by linarith
  set I := Finset.univ.image cell
  set r : κ → ℝ := fun j => cellR d R cell (cell x₀) j with hr
  have hr0 : ∀ j, 0 ≤ r j := fun j => jumpDom_cellR_nonneg d hR0 cell _ _
  set nj : κ → ℕ := fun j => ⌊r j⌋₊ with hnj
  set g : ℕ → ℝ := fun n => Real.exp (-(aS / 4 * (n : ℝ) ^ bS)) with hg
  set N : ℕ := I.sup nj + 1
  have hmaps : ∀ j ∈ I, nj j ∈ Finset.range N := fun j hj =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hj))
  have step1 : ∑ j ∈ I, Real.exp (-(aS * r j ^ bS / 4)) ≤ ∑ j ∈ I, g (nj j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [hg]
    apply Real.exp_le_exp.2
    have hfl : ((nj j : ℕ) : ℝ) ≤ r j := Nat.floor_le (hr0 j)
    have := Real.rpow_le_rpow (Nat.cast_nonneg _) hfl hbS.le
    nlinarith
  have step2 : ∑ j ∈ I, g (nj j) =
      ∑ n ∈ Finset.range N, ((I.filter fun j => nj j = n).card : ℝ) * g n := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.sum_const,
      nsmul_eq_mul]
  have step3 : ∀ n, ((I.filter fun j => nj j = n).card : ℝ) ≤
      Cc * (1 + Cc) ^ 2 * ((n : ℝ) + 2) ^ 2 * R ^ 2 := by
    intro n
    refine le_trans ?_ (jumpDom_count hG hCc hR hh x₀ n)
    exact_mod_cast Finset.card_le_card fun j hj => by
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      rw [← hj.2]
      exact_mod_cast Nat.lt_floor_add_one (r j)
  have hsum := jumpDom_summable_stretched (c := aS / 4) (by positivity) hbS
  calc ∑ j ∈ I, Real.exp (-(aS * r j ^ bS / 4)) ≤ ∑ j ∈ I, g (nj j) := step1
    _ = ∑ n ∈ Finset.range N, ((I.filter fun j => nj j = n).card : ℝ) * g n := step2
    _ ≤ ∑ n ∈ Finset.range N, Cc * (1 + Cc) ^ 2 * ((n : ℝ) + 2) ^ 2 * R ^ 2 * g n :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (step3 n) (Real.exp_pos _).le
    _ = Cc * (1 + Cc) ^ 2 * R ^ 2 * ∑ n ∈ Finset.range N, ((n : ℝ) + 2) ^ 2 * g n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hsum.sum_le_tsum _ (fun n _ => by positivity)

end Packing

/-! ### The off-diagonal decay of the blocks -/

/-- Block decay of `𝔇'`: `‖Z_i^{−1/2}𝔇'_{ij}Z_j^{−1/2}‖ ≤ C_b e^{−a_*r_ij^b/4}`
under the first line of (14.3) for distances from sites and the cell geometry. -/
theorem jump_blockDecay (C aS bS Cc : ℝ) (hC : 0 < C) (haS : 0 < aS) (hbS : 0 < bS)
    (hb1 : bS < 1) (hCc : 0 < Cc) :
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (R : ℝ) (κ : Type)
      (cell : Site l → κ), 1 ≤ R → 0 < d.β → (∀ x, 0 < d.y x) →
      d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) →
      (realL d).IsSymm → SpatialFirst d distFam aS bS R C → CellGeom d cell Cc →
      ∀ i j, ∀ v : Site l → ℝ,
        ∑ x, ((cellZisqrt d cell i * dyadD (realL d) * cellZisqrt d cell j) *ᵥ v) x ^ 2 ≤
          (Cb * Real.exp (-(aS * cellR d R cell i j ^ bS / 4))) ^ 2 * ∑ x, v x ^ 2 := by
  have hlt1 : (2 : ℝ) ^ ((0.98 : ℝ) - 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hlt2 : (2 : ℝ) ^ (-(0.98 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have h1 : 0 < 1 - (2 : ℝ) ^ ((0.98 : ℝ) - 2) := by linarith
  have h2 : 0 < 1 - (2 : ℝ) ^ (-(0.98 : ℝ)) := by linarith
  have hK₀ : 0 < C * Real.exp (aS * Cc ^ bS) / (1 - (2 : ℝ) ^ (-(0.98 : ℝ))) := by positivity
  have hc₁ : (0 : ℝ) < 1 / (1 - (2 : ℝ) ^ ((0.98 : ℝ) - 2)) + 1 / (1 - (2 : ℝ) ^ (-(0.98 : ℝ))) :=
    by positivity
  refine ⟨(C * Real.exp (aS * Cc ^ bS) / (1 - (2 : ℝ) ^ (-(0.98 : ℝ)))) ^ (1 / 4 : ℝ) *
    (1 / (1 - (2 : ℝ) ^ ((0.98 : ℝ) - 2)) + 1 / (1 - (2 : ℝ) ^ (-(0.98 : ℝ)))) ^ (3 / 4 : ℝ),
    by positivity, ?_⟩
  intro l _ d R κ cell hR _ _ hCinv hL hSF hG i j v
  refine (jumpDom_blockDecay_core hC haS hbS hR hCc hCinv hL hSF hG i j v).trans (le_of_eq ?_)
  congr 2
  rw [show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num, Real.mul_rpow hK₀.le (Real.exp_pos _).le,
    ← Real.exp_mul]
  ring_nf

/-- (15.8) [co:dom] with the length factor: `𝔇 ⪯ C_d R² Z` (the paper's `M^{5κ_w}` is
`C_d R² ≤ 𝔟^{2d}C_d`). -/
theorem jump_dom (C aS bS Cc : ℝ) (hC : 0 < C) (haS : 0 < aS) (hbS : 0 < bS) (hb1 : bS < 1)
    (hCc : 0 < Cc) :
    ∃ Cd : ℝ, 1 ≤ Cd ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (R : ℝ) (κ : Type)
      (cell : Site l → κ), 1 ≤ R → 0 < d.m → 0 < d.β → (∀ x, 0 < d.y x) →
      d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) →
      (realL d).IsSymm → SpatialFirst d distFam aS bS R C → CellGeom d cell Cc →
      LoewnerLe (dpow 0.98 (realL d)) ((Cd * R ^ 2) • cellZsum d cell) := by
  obtain ⟨Cb, hCb, HB⟩ := jump_blockDecay C aS bS Cc hC haS hbS hb1 hCc
  set S := ∑' n : ℕ, ((n : ℝ) + 2) ^ 2 * Real.exp (-(aS / 4 * (n : ℝ) ^ bS)) with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  set K := (2 : ℝ) ^ ((0.98 : ℝ) + 1) * (Cb * (Cc * (1 + Cc) ^ 2 * S)) with hK
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  intro l _ d R κ cell hR hm hβ hy hCinv hL hSF hG f
  classical
  have hh : 0 < d.h := div_pos hβ hm
  have hH := jumpDom_herm hL
  have hR0 : 0 < R := by linarith
  set I := Finset.univ.image cell with hI
  set α : κ → ℝ := fun i => Real.sqrt (f ⬝ᵥ (cellZ d cell i *ᵥ f)) with hα
  set Kij : κ → κ → ℝ := fun i j => Cb * Real.exp (-(aS * cellR d R cell i j ^ bS / 4)) with hKij
  set ρ : ℝ := Cb * (Cc * (1 + Cc) ^ 2 * R ^ 2 * S) with hρ
  -- the forms `⟨f, Z_if⟩` are nonnegative
  have hZnn : ∀ i, 0 ≤ f ⬝ᵥ (cellZ d cell i *ᵥ f) := fun i => by
    rw [← (jumpDom_proj_factor d cell i hH (jumpDom_block_herm hH cell i) f).2]
    exact Finset.sum_nonneg fun x _ => sq_nonneg _
  have hα2 : ∀ i, α i ^ 2 = f ⬝ᵥ (cellZ d cell i *ᵥ f) := fun i => Real.sq_sqrt (hZnn i)
  have hα0 : ∀ i, 0 ≤ α i := fun i => Real.sqrt_nonneg _
  -- `f = Σ_i π_if`
  have hdec : f = ∑ i ∈ I, cellProj cell i *ᵥ f := by
    funext x
    rw [Finset.sum_apply]
    simp_rw [jumpDom_cellProj_mulVec]
    rw [Finset.sum_ite_eq I (cell x) (fun _ => f x)]
    simp [hI]
  have hq : f ⬝ᵥ (dyadD (realL d) *ᵥ f) = ∑ i ∈ I, ∑ j ∈ I,
      (cellProj cell i *ᵥ f) ⬝ᵥ (dyadD (realL d) *ᵥ (cellProj cell j *ᵥ f)) := by
    conv_lhs => rw [hdec]
    rw [mulVec_sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_sum]
  -- one pair
  have hpair : ∀ i j, (cellProj cell i *ᵥ f) ⬝ᵥ (dyadD (realL d) *ᵥ (cellProj cell j *ᵥ f)) ≤
      Kij i j * α i * α j := fun i j =>
    jumpDom_pair d cell i j hH (by positivity)
      (HB l d R κ cell hR hβ hy hCinv hL hSF hG i j) f
  -- the row sums
  have hrow : ∀ i ∈ I, ∑ j ∈ I, Kij i j ≤ ρ := by
    intro i hi
    obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.1 hi
    rw [← Finset.mul_sum, hρ]
    refine mul_le_mul_of_nonneg_left ?_ hCb.le
    have := jumpDom_rowsum haS hbS hG hCc hR hh x₀
    calc _ ≤ _ := this
      _ = Cc * (1 + Cc) ^ 2 * R ^ 2 * S := rfl
  have hsymm : ∀ i j, Kij i j = Kij j i := fun i j => by
    simp only [hKij, jumpDom_cellR_comm d R cell i j]
  have hK0 : ∀ i j, 0 ≤ Kij i j := fun i j => by positivity
  -- the Schur test
  have hschur : ∑ i ∈ I, ∑ j ∈ I, Kij i j * α i * α j ≤ ρ * ∑ i ∈ I, α i ^ 2 := by
    have h1 : ∀ i j, Kij i j * α i * α j ≤ Kij i j * α i ^ 2 / 2 + Kij i j * α j ^ 2 / 2 := by
      intro i j
      have := mul_nonneg (hK0 i j) (sq_nonneg (α i - α j))
      nlinarith [this]
    have h2 : ∑ i ∈ I, ∑ j ∈ I, Kij i j * α i ^ 2 ≤ ρ * ∑ i ∈ I, α i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Finset.sum_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _) |>.trans_eq (mul_comm _ _)
    have h3 : ∑ i ∈ I, ∑ j ∈ I, Kij i j * α j ^ 2 ≤ ρ * ∑ i ∈ I, α i ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [hsymm _ _]
      exact h2
    calc ∑ i ∈ I, ∑ j ∈ I, Kij i j * α i * α j
        ≤ ∑ i ∈ I, ∑ j ∈ I, (Kij i j * α i ^ 2 / 2 + Kij i j * α j ^ 2 / 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
      _ = (∑ i ∈ I, ∑ j ∈ I, Kij i j * α i ^ 2) / 2 +
          (∑ i ∈ I, ∑ j ∈ I, Kij i j * α j ^ 2) / 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ ρ * ∑ i ∈ I, α i ^ 2 := by linarith
  -- `Σ_i α_i² = ⟨f, Zf⟩`
  have hZ : ∑ i ∈ I, α i ^ 2 = f ⬝ᵥ (cellZsum d cell *ᵥ f) := by
    simp only [hα2]
    rw [cellZsum, sum_mulVec, dotProduct_sum]
  have hZ0 : 0 ≤ f ⬝ᵥ (cellZsum d cell *ᵥ f) := hZ ▸ Finset.sum_nonneg fun i _ => sq_nonneg _
  -- conclusion
  have hmain : f ⬝ᵥ (dyadD (realL d) *ᵥ f) ≤ ρ * f ⬝ᵥ (cellZsum d cell *ᵥ f) := by
    rw [hq, ← hZ]
    exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j).trans hschur
  have h98 := (jumpDom_forms hH f).2.2
  have hKρ : (2 : ℝ) ^ ((0.98 : ℝ) + 1) * ρ = K * R ^ 2 := by
    rw [hρ, hK]; ring
  have hKle : K ≤ max 1 K := le_max_right _ _
  change f ⬝ᵥ (dpow 0.98 (realL d) *ᵥ f) ≤ f ⬝ᵥ (((max 1 K * R ^ 2) • cellZsum d cell) *ᵥ f)
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  calc f ⬝ᵥ (dpow 0.98 (realL d) *ᵥ f)
      ≤ (2 : ℝ) ^ ((0.98 : ℝ) + 1) * (f ⬝ᵥ (dyadD (realL d) *ᵥ f)) := h98
    _ ≤ (2 : ℝ) ^ ((0.98 : ℝ) + 1) * (ρ * f ⬝ᵥ (cellZsum d cell *ᵥ f)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = K * R ^ 2 * f ⬝ᵥ (cellZsum d cell *ᵥ f) := by rw [← hKρ]; ring
    _ ≤ max 1 K * R ^ 2 * f ⬝ᵥ (cellZsum d cell *ᵥ f) := by
        gcongr

end Anderson2D.Stage
