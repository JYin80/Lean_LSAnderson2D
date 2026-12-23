module

public import Anderson2D.Return.JumpLegs
public import Anderson2D.Return.JumpDefsSigned
public import Anderson2D.Evol.PassiveTools
public import Anderson2D.Evol.Reference
public import Anderson2D.Stage.Interp

/-!
# The block bound and the conjugated passive resolvent of a jump

The block norm over cells, (15.15) [co:block] for the four blocks in the doubled space,
and (15.16) [co:conj] at error `C_eρ¹⁶R⁴(δ + t)`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The block bound `‖M‖_𝔅 ≤ s` of §15.2: the row and the column sums over cells of
the Euclidean block norms times `e^{a_*r_ij^b/8}` are at most `s`. -/
def BlockLe {κ : Type*} (d : RespData l) (R aS bS : ℝ) (cell : Site l → κ)
    (M : Matrix (Site l) (Site l) ℂ) (s : ℝ) : Prop := by
  classical
  exact (∀ i, ∑ j ∈ Finset.univ.image cell, Real.exp (aS * cellR d R cell i j ^ bS / 8) *
      opNorm ((cellProj cell i).map Complex.ofReal * M * (cellProj cell j).map Complex.ofReal) ≤
        s) ∧
    ∀ j, ∑ i ∈ Finset.univ.image cell, Real.exp (aS * cellR d R cell i j ^ bS / 8) *
      opNorm ((cellProj cell i).map Complex.ofReal * M * (cellProj cell j).map Complex.ofReal) ≤ s

/-! ### Real symmetric matrices and their complexifications -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every function is continuous on the finite spectrum of a real matrix. -/
private theorem jumpBlock_cont (A : Matrix ι ι ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  A.finite_real_spectrum.continuousOn f

/-- `h(A) = f(A)g(A)` for `h = fg`. -/
private theorem jumpBlock_cfc_mul (f g h : ℝ → ℝ) (hfg : ∀ t, h t = f t * g t)
    (A : Matrix ι ι ℝ) : cfc h A = cfc f A * cfc g A := by
  rw [show h = fun t => f t * g t from funext hfg]
  exact cfc_mul f g A (jumpBlock_cont A f) (jumpBlock_cont A g)

/-- A function of a real matrix is symmetric. -/
private theorem jumpBlock_cfc_symm (f : ℝ → ℝ) (A : Matrix ι ι ℝ) : (cfc f A)ᵀ = cfc f A := by
  have h : IsSelfAdjoint (cfc f A) := cfc_predicate f A
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact h.star_eq

omit [Fintype ι] [DecidableEq ι] in
/-- A real symmetric matrix is Hermitian. -/
private theorem jumpBlock_herm {A : Matrix ι ι ℝ} (hA : Aᵀ = A) : A.IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial]
  exact hA

/-- `f(A) = U diag(f(λ)) Uᵀ` in the orthonormal eigenbasis of a real symmetric `A`. -/
private theorem jumpBlock_cfc_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun k => f (hA.eigenvalues k)) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rfl

/-- The eigenvector matrix is orthogonal: `UᵀU = 1`. -/
private theorem jumpBlock_tU {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  have h := (hA.eigenvectorUnitary).prop
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- The eigenvector matrix is orthogonal: `UUᵀ = 1`. -/
private theorem jumpBlock_Ut {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
  have h := (hA.eigenvectorUnitary).prop
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- An orthogonal matrix preserves the sum of squares. -/
private theorem jumpBlock_sumsq_orth {Q : Matrix ι ι ℝ} (hQ : Qᵀ * Q = 1) (v : ι → ℝ) :
    ∑ x, (Q *ᵥ v) x ^ 2 = ∑ x, v x ^ 2 := by
  have h1 : ∑ x, (Q *ᵥ v) x ^ 2 = (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by simp [dotProduct, sq]
  have h2 : ∑ x, v x ^ 2 = v ⬝ᵥ v := by simp [dotProduct, sq]
  rw [h1, h2, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec,
    dotProduct_comm]

/-- The eigen-coordinates preserve the sum of squares. -/
private theorem jumpBlock_sumsq_coord {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (v : ι → ℝ) :
    ∑ k, ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ v) k ^ 2 = ∑ x, v x ^ 2 :=
  jumpBlock_sumsq_orth (by simpa using jumpBlock_Ut hA) v

/-- `f(A)v = U(f(λ) ⊙ Uᵀv)`. -/
private theorem jumpBlock_cfc_mulVec {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (v : ι → ℝ) : cfc f A *ᵥ v = (hA.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ
      fun k => f (hA.eigenvalues k) * ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ v) k := by
  rw [jumpBlock_cfc_eq hA f, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  funext k
  simp [mulVec_diagonal]

/-- The quadratic form of `f(A)` in the eigen-coordinates. -/
private theorem jumpBlock_cfc_quad {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (u : ι → ℝ) :
    u ⬝ᵥ (cfc f A *ᵥ u) = ∑ k, f (hA.eigenvalues k) *
      ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ u) k ^ 2 := by
  rw [jumpBlock_cfc_eq hA f, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The sum of squares of `f(A)v` in the eigen-coordinates. -/
private theorem jumpBlock_cfc_sumsq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (v : ι → ℝ) : ∑ x, (cfc f A *ᵥ v) x ^ 2 = ∑ k, f (hA.eigenvalues k) ^ 2 *
      ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ v) k ^ 2 := by
  rw [jumpBlock_cfc_mulVec hA f, jumpBlock_sumsq_orth (jumpBlock_tU hA)]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `uᵀf(A)u > 0` for `u ≠ 0` when `f > 0` on the eigenvalues. -/
private theorem jumpBlock_cfc_quad_pos {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (h : ∀ k, 0 < f (hA.eigenvalues k)) {u : ι → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ (cfc f A *ᵥ u) := by
  rw [jumpBlock_cfc_quad hA]
  have hne : (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ u ≠ 0 := by
    intro h0
    apply hu
    rw [← one_mulVec u, ← jumpBlock_Ut hA, ← mulVec_mulVec, h0, mulVec_zero]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hk' : ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ u) k ≠ 0 := hk
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun j _ => mul_nonneg (h j).le (sq_nonneg _)) (Finset.mem_univ k))
  exact mul_pos (h k) (by positivity)

/-- A function of a real matrix with positive values on the eigenvalues is positive definite. -/
private theorem jumpBlock_cfc_posDef {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (h : ∀ k, 0 < f (hA.eigenvalues k)) : (cfc f A).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (jumpBlock_herm (jumpBlock_cfc_symm f A)) ?_
  intro u hu
  simpa using jumpBlock_cfc_quad_pos hA h hu

/-- The eigenvalues of a real symmetric matrix with nonnegative form are nonnegative. -/
private theorem jumpBlock_eig_nonneg {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (h : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ (A *ᵥ u)) (k : ι) : 0 ≤ hA.eigenvalues k := by
  set U := (hA.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  have hA' : cfc (fun t : ℝ => t) A = A := cfc_id' ℝ A hA
  have hq := jumpBlock_cfc_quad hA (fun t => t) (U *ᵥ Pi.single k 1)
  have hc : Uᵀ *ᵥ (U *ᵥ Pi.single k (1 : ℝ)) = Pi.single k 1 := by
    rw [mulVec_mulVec, hU, jumpBlock_tU hA, one_mulVec]
  rw [hA', ← hU, hc] at hq
  have hs : ∑ j, hA.eigenvalues j * (Pi.single k (1 : ℝ) : ι → ℝ) j ^ 2 = hA.eigenvalues k := by
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
    simp
  rw [hs] at hq
  rw [← hq]
  exact h _

omit [DecidableEq ι] in
/-- The complexification is multiplicative. -/
private theorem jumpBlock_map_mul (A B : Matrix ι ι ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-! #### Complex vectors through real and imaginary parts -/

omit [DecidableEq ι] in
/-- `Σ|z|² = Σ(Re z)² + Σ(Im z)²`. -/
private theorem jumpBlock_normsq (z : ι → ℂ) :
    ∑ x, ‖z x‖ ^ 2 = (∑ x, (z x).re ^ 2) + ∑ x, (z x).im ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

omit [DecidableEq ι] in
/-- The coordinates of `(F + iG)z` for real `F, G`: real part `Fa − Gb`, imaginary part
`Ga + Fb`, with `a = Re z`, `b = Im z`. -/
private theorem jumpBlock_split_apply (F G : Matrix ι ι ℝ) (z : ι → ℂ) (x : ι) :
    ((F.map Complex.ofReal + Complex.I • G.map Complex.ofReal) *ᵥ z) x =
      (((F *ᵥ fun y => (z y).re) x - (G *ᵥ fun y => (z y).im) x : ℝ) : ℂ) +
        Complex.I * (((G *ᵥ fun y => (z y).re) x + (F *ᵥ fun y => (z y).im) x : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [mulVec, dotProduct, Complex.re_sum, Complex.mul_re, ← Finset.sum_sub_distrib]
  · simp [mulVec, dotProduct, Complex.im_sum, Complex.mul_im, ← Finset.sum_add_distrib,
      mul_comm]

omit [DecidableEq ι] in
/-- `Σ|(F + iG)z|² = Σ(Fa − Gb)² + Σ(Ga + Fb)²`. -/
private theorem jumpBlock_split (F G : Matrix ι ι ℝ) (z : ι → ℂ) :
    ∑ x, ‖((F.map Complex.ofReal + Complex.I • G.map Complex.ofReal) *ᵥ z) x‖ ^ 2 =
      (∑ x, ((F *ᵥ fun y => (z y).re) x - (G *ᵥ fun y => (z y).im) x) ^ 2) +
        ∑ x, ((G *ᵥ fun y => (z y).re) x + (F *ᵥ fun y => (z y).im) x) ^ 2 := by
  rw [jumpBlock_normsq]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_ <;>
    rw [jumpBlock_split_apply] <;> simp

omit [DecidableEq ι] in
/-- `Σ|Mz|² = Σ(Ma)² + Σ(Mb)²` for a real matrix `M`. -/
private theorem jumpBlock_real_split (M : Matrix ι ι ℝ) (z : ι → ℂ) :
    ∑ x, ‖(M.map Complex.ofReal *ᵥ z) x‖ ^ 2 =
      (∑ x, (M *ᵥ fun y => (z y).re) x ^ 2) + ∑ x, (M *ᵥ fun y => (z y).im) x ^ 2 := by
  have h := jumpBlock_split M 0 z
  simp only [Matrix.map_zero _ Complex.ofReal_zero, smul_zero, add_zero, zero_mulVec,
    Pi.zero_apply, sub_zero, zero_add] at h
  exact h

omit [DecidableEq ι] in
/-- A real bound `Σ(Mv)² ≤ c²Σv²` holds for complex vectors. -/
private theorem jumpBlock_real_op (M : Matrix ι ι ℝ) {c : ℝ}
    (h : ∀ v : ι → ℝ, ∑ x, (M *ᵥ v) x ^ 2 ≤ c ^ 2 * ∑ x, v x ^ 2) (z : ι → ℂ) :
    ∑ x, ‖(M.map Complex.ofReal *ᵥ z) x‖ ^ 2 ≤ c ^ 2 * ∑ x, ‖z x‖ ^ 2 := by
  rw [jumpBlock_real_split, jumpBlock_normsq, mul_add]
  exact add_le_add (h _) (h _)

omit [DecidableEq ι] in
/-- A real comparison `Σ(Pv)² ≤ Σ(Qv)²` holds for complex vectors. -/
private theorem jumpBlock_real_cmp (P Q : Matrix ι ι ℝ)
    (h : ∀ v : ι → ℝ, ∑ x, (P *ᵥ v) x ^ 2 ≤ ∑ x, (Q *ᵥ v) x ^ 2) (z : ι → ℂ) :
    ∑ x, ‖(P.map Complex.ofReal *ᵥ z) x‖ ^ 2 ≤ ∑ x, ‖(Q.map Complex.ofReal *ᵥ z) x‖ ^ 2 := by
  rw [jumpBlock_real_split, jumpBlock_real_split]
  exact add_le_add (h _) (h _)

/-- The spectral bound: `‖f(A) + ig(A)‖ ≤ c` when `f² + g² ≤ c²` on the eigenvalues. -/
private theorem jumpBlock_spec_op {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ) {c : ℝ}
    (h : ∀ k, f (hA.eigenvalues k) ^ 2 + g (hA.eigenvalues k) ^ 2 ≤ c ^ 2) (z : ι → ℂ) :
    ∑ x, ‖(((cfc f A).map Complex.ofReal + Complex.I • (cfc g A).map Complex.ofReal) *ᵥ z) x‖ ^ 2
      ≤ c ^ 2 * ∑ x, ‖z x‖ ^ 2 := by
  set U := (hA.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  set a : ι → ℝ := fun y => (z y).re
  set b : ι → ℝ := fun y => (z y).im
  set α := Uᵀ *ᵥ a
  set β := Uᵀ *ᵥ b
  set fk : ι → ℝ := fun k => f (hA.eigenvalues k)
  set gk : ι → ℝ := fun k => g (hA.eigenvalues k)
  have e1 : cfc f A *ᵥ a - cfc g A *ᵥ b = U *ᵥ fun k => fk k * α k - gk k * β k := by
    rw [jumpBlock_cfc_mulVec hA f, jumpBlock_cfc_mulVec hA g, ← mulVec_sub]
    rfl
  have e2 : cfc g A *ᵥ a + cfc f A *ᵥ b = U *ᵥ fun k => gk k * α k + fk k * β k := by
    rw [jumpBlock_cfc_mulVec hA f, jumpBlock_cfc_mulVec hA g, ← mulVec_add]
    rfl
  have hU1 : Uᵀ * U = 1 := jumpBlock_tU hA
  rw [jumpBlock_split]
  have s1 : ∑ x, ((cfc f A *ᵥ a) x - (cfc g A *ᵥ b) x) ^ 2 =
      ∑ k, (fk k * α k - gk k * β k) ^ 2 := by
    have := jumpBlock_sumsq_orth hU1 (fun k => fk k * α k - gk k * β k)
    rw [← e1] at this
    simpa only [Pi.sub_apply] using this
  have s2 : ∑ x, ((cfc g A *ᵥ a) x + (cfc f A *ᵥ b) x) ^ 2 =
      ∑ k, (gk k * α k + fk k * β k) ^ 2 := by
    have := jumpBlock_sumsq_orth hU1 (fun k => gk k * α k + fk k * β k)
    rw [← e2] at this
    simpa only [Pi.add_apply] using this
  rw [s1, s2, ← Finset.sum_add_distrib, jumpBlock_normsq, ← jumpBlock_sumsq_coord hA a,
    ← jumpBlock_sumsq_coord hA b, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk := h k
  have : (fk k * α k - gk k * β k) ^ 2 + (gk k * α k + fk k * β k) ^ 2 =
      (fk k ^ 2 + gk k ^ 2) * (α k ^ 2 + β k ^ 2) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hk (by positivity)

end General

/-! ### Operator norms on the torus -/

section Norms

open scoped Matrix.Norms.L2Operator

/-- A diagonal matrix with entries of modulus at most `c` has operator norm at most `c`. -/
private theorem jumpBlock_norm_diag {g : Site l → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖g x‖ ≤ c) : ‖(diagonal g : Matrix (Site l) (Site l) ℂ)‖ ≤ c := by
  rw [l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hc).2 h

/-- A real bound `Σ(Mv)² ≤ c²Σv²` bounds the operator norm of the complexification. -/
private theorem jumpBlock_norm_real {M : Matrix (Site l) (Site l) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : Site l → ℝ, ∑ x, (M *ᵥ v) x ^ 2 ≤ c ^ 2 * ∑ x, v x ^ 2) :
    ‖M.map Complex.ofReal‖ ≤ c :=
  lateSmoothSteps_norm_le hc (jumpBlock_real_op M h)

omit [NeZero l] in
/-- The conjugate transpose of a complexified real matrix is the complexified transpose. -/
private theorem jumpBlock_conjT_real (M : Matrix (Site l) (Site l) ℝ) :
    (M.map Complex.ofReal)ᴴ = Mᵀ.map Complex.ofReal := by
  ext x z
  simp [conjTranspose_apply]

/-- The leg comparison on the left: `PPᵀ ⪯ Q²` gives `‖PᵀY‖ ≤ ‖QY‖`. -/
private theorem jumpBlock_leg_left {P Q : Matrix (Site l) (Site l) ℝ}
    (h : ∀ u : Site l → ℝ, ∑ x, (Pᵀ *ᵥ u) x ^ 2 ≤ ∑ x, (Q *ᵥ u) x ^ 2)
    (Y : Matrix (Site l) (Site l) ℂ) :
    ‖Pᵀ.map Complex.ofReal * Y‖ ≤ ‖Q.map Complex.ofReal * Y‖ := by
  refine lateSmoothSteps_norm_le (norm_nonneg _) fun v => ?_
  rw [← mulVec_mulVec]
  refine (jumpBlock_real_cmp Pᵀ Q h (Y *ᵥ v)).trans ?_
  rw [mulVec_mulVec]
  exact lateSmoothSteps_sum_le _ v

/-- The leg comparison on the right: `PPᵀ ⪯ Q²` with `Q` symmetric gives `‖YP‖ ≤ ‖YQ‖`. -/
private theorem jumpBlock_leg_right {P Q : Matrix (Site l) (Site l) ℝ} (hQ : Qᵀ = Q)
    (h : ∀ u : Site l → ℝ, ∑ x, (Pᵀ *ᵥ u) x ^ 2 ≤ ∑ x, (Q *ᵥ u) x ^ 2)
    (Y : Matrix (Site l) (Site l) ℂ) :
    ‖Y * P.map Complex.ofReal‖ ≤ ‖Y * Q.map Complex.ofReal‖ := by
  rw [← l2_opNorm_conjTranspose (Y * P.map Complex.ofReal),
    ← l2_opNorm_conjTranspose (Y * Q.map Complex.ofReal), conjTranspose_mul, conjTranspose_mul,
    jumpBlock_conjT_real, jumpBlock_conjT_real, hQ]
  exact jumpBlock_leg_left h Yᴴ

end Norms

/-! ### Distances and cells -/

section Site

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private theorem jumpBlock_cyclicDist_eq (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Adding an integer `k` moves the least-absolute-value representative by at most `|k|`. -/
private theorem jumpBlock_valMinAbs_add_le (a : ZMod l) (k : ℤ) :
    (a + k).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs := by
  have h := ZMod.natAbs_min_of_le_div_two l (a + k).valMinAbs (a.valMinAbs + k)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  omega

/-- The triangle inequality for the cyclic distance. -/
private theorem jumpBlock_cyclicDist_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [jumpBlock_cyclicDist_eq, jumpBlock_cyclicDist_eq, jumpBlock_cyclicDist_eq]
  have h := jumpBlock_valMinAbs_add_le (a - b) (b - c).valMinAbs
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

/-- The triangle inequality for the torus distance. -/
private theorem jumpBlock_torusDist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := jumpBlock_cyclicDist_triangle x.1 y.1 z.1
  have h2 := jumpBlock_cyclicDist_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- The cyclic distance is symmetric. -/
private theorem jumpBlock_cyclicDist_comm (a b : ZMod l) : cyclicDist a b = cyclicDist b a := by
  rw [jumpBlock_cyclicDist_eq, jumpBlock_cyclicDist_eq, ← neg_sub, ZMod.natAbs_valMinAbs_neg]

/-- The torus distance is symmetric. -/
private theorem jumpBlock_torusDist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  rw [torusDist, torusDist, jumpBlock_cyclicDist_comm x.1, jumpBlock_cyclicDist_comm x.2]

omit [NeZero l] in
/-- The torus distance of a site to itself is zero. -/
private theorem jumpBlock_torusDist_self (x : Site l) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- The scaled distance is nonnegative. -/
private theorem jumpBlock_rDist_nonneg (d : RespData l) {R : ℝ} (hR : 0 < R) (x z : Site l) :
    0 ≤ rDist d R x z := by
  simp only [rDist, RespData.rho]
  positivity

/-- The scaled distance is symmetric. -/
private theorem jumpBlock_rDist_comm (d : RespData l) (R : ℝ) (x z : Site l) :
    rDist d R x z = rDist d R z x := by
  simp only [rDist, RespData.rho, jumpBlock_torusDist_comm x z]

/-- The triangle inequality for the scaled distance. -/
private theorem jumpBlock_rDist_triangle (d : RespData l) {R : ℝ} (hR : 0 < R) (x y z : Site l) :
    rDist d R x z ≤ rDist d R x y + rDist d R y z := by
  simp only [rDist, RespData.rho]
  rw [← add_div, ← add_mul]
  gcongr
  exact_mod_cast jumpBlock_torusDist_triangle x y z

/-- `r_ij ≥ 0`. -/
private theorem jumpBlock_cellR_nonneg {κ : Type*} (d : RespData l) {R : ℝ} (hR : 0 < R)
    (cell : Site l → κ) (i j : κ) : 0 ≤ cellR d R cell i j := by
  apply Real.sInf_nonneg
  rintro _ ⟨p, -, rfl⟩
  exact jumpBlock_rDist_nonneg d hR _ _

/-- `r_ij ≤ r_xz` for `x ∈ i` and `z ∈ j`. -/
private theorem jumpBlock_cellR_le {κ : Type*} (d : RespData l) {R : ℝ} (hR : 0 < R)
    (cell : Site l → κ) {i j : κ} {x z : Site l} (hx : cell x = i) (hz : cell z = j) :
    cellR d R cell i j ≤ rDist d R x z := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨p, -, rfl⟩
    exact jumpBlock_rDist_nonneg d hR _ _
  · exact ⟨(x, z), ⟨hx, hz⟩, rfl⟩

/-- `r_ij = r_ji`. -/
private theorem jumpBlock_cellR_comm {κ : Type*} (d : RespData l) (R : ℝ) (cell : Site l → κ)
    (i j : κ) : cellR d R cell i j = cellR d R cell j i := by
  unfold cellR
  congr 1
  ext r
  constructor <;> rintro ⟨p, ⟨h1, h2⟩, rfl⟩ <;>
    exact ⟨(p.2, p.1), ⟨h2, h1⟩, jumpBlock_rDist_comm d R _ _⟩

/-- The distance of two cells that contain sites is attained by a pair of sites. -/
private theorem jumpBlock_cellR_attain {κ : Type*} (d : RespData l) (R : ℝ) (cell : Site l → κ)
    {x₀ z₀ : Site l} : ∃ x z, cell x = cell x₀ ∧ cell z = cell z₀ ∧
      rDist d R x z = cellR d R cell (cell x₀) (cell z₀) := by
  set S := (fun p : Site l × Site l => rDist d R p.1 p.2) ''
    {p | cell p.1 = cell x₀ ∧ cell p.2 = cell z₀} with hS
  have hne : S.Nonempty := ⟨_, ⟨(x₀, z₀), ⟨rfl, rfl⟩, rfl⟩⟩
  have hfin : S.Finite := (Set.toFinite _).image _
  obtain ⟨p, ⟨h1, h2⟩, hp⟩ := hne.csInf_mem hfin
  exact ⟨p.1, p.2, h1, h2, hp⟩

/-- A cell that contains a site is at distance zero from itself. -/
private theorem jumpBlock_cellR_self {κ : Type*} (d : RespData l) {R : ℝ} (hR : 0 < R)
    (cell : Site l → κ) (x : Site l) : cellR d R cell (cell x) (cell x) = 0 := by
  refine le_antisymm ?_ (jumpBlock_cellR_nonneg d hR cell _ _)
  refine (jumpBlock_cellR_le d hR cell rfl rfl (x := x) (z := x)).trans (le_of_eq ?_)
  simp [rDist, RespData.rho, jumpBlock_torusDist_self]

/-- Within one cell the scaled distance in the units `ℓR` is at most `C_c`. -/
private theorem jumpBlock_cell_diam {κ : Type*} {d : RespData l} {cell : Site l → κ} {Cc R : ℝ}
    (hG : CellGeom d cell Cc) (hCc : 0 < Cc) (hR : 1 ≤ R) {x z : Site l}
    (hxz : cell x = cell z) : rDist d R x z ≤ Cc := by
  have h1 := hG.1 x z hxz
  have hR0 : 0 < R := by linarith
  simp only [rDist, RespData.rho]
  rcases (Real.sqrt_nonneg d.h).lt_or_eq with hs | hs
  · rw [le_div_iff₀ hs] at h1
    calc (torusDist x z : ℝ) * Real.sqrt d.h / R ≤ (torusDist x z : ℝ) * Real.sqrt d.h :=
          div_le_self (by positivity) hR
      _ ≤ Cc := h1
  · rw [← hs, mul_zero, zero_div]
    exact hCc.le

/-- The triangle inequality for cells: `r_ik ≤ r_ij + C_c + r_jk`. -/
private theorem jumpBlock_cellR_tri {κ : Type*} {d : RespData l} {cell : Site l → κ} {Cc R : ℝ}
    (hG : CellGeom d cell Cc) (hCc : 0 < Cc) (hR : 1 ≤ R) (x y z : Site l) :
    cellR d R cell (cell x) (cell z) ≤
      cellR d R cell (cell x) (cell y) + Cc + cellR d R cell (cell y) (cell z) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨x₁, y₁, hx₁, hy₁, e₁⟩ := jumpBlock_cellR_attain d R cell (x₀ := x) (z₀ := y)
  obtain ⟨y₂, z₂, hy₂, hz₂, e₂⟩ := jumpBlock_cellR_attain d R cell (x₀ := y) (z₀ := z)
  have h1 := jumpBlock_cellR_le d hR0 cell hx₁ hz₂
  have h2 := jumpBlock_rDist_triangle d hR0 x₁ y₁ z₂
  have h3 := jumpBlock_rDist_triangle d hR0 y₁ y₂ z₂
  have h4 := jumpBlock_cell_diam hG hCc hR (hy₁.trans hy₂.symm)
  linarith

/-- Two sites of two cells are at scaled distance at most `r_ij + 2C_c`. -/
private theorem jumpBlock_rDist_cells {κ : Type*} {d : RespData l} {cell : Site l → κ}
    {Cc R : ℝ} (hG : CellGeom d cell Cc) (hCc : 0 < Cc) (hR : 1 ≤ R) (x z : Site l) :
    rDist d R x z ≤ cellR d R cell (cell x) (cell z) + 2 * Cc := by
  have hR0 : 0 < R := by linarith
  obtain ⟨x₁, z₁, hx₁, hz₁, e₁⟩ := jumpBlock_cellR_attain d R cell (x₀ := x) (z₀ := z)
  have h1 := jumpBlock_rDist_triangle d hR0 x x₁ z
  have h2 := jumpBlock_rDist_triangle d hR0 x₁ z₁ z
  have h3 := jumpBlock_cell_diam hG hCc hR hx₁.symm
  have h4 := jumpBlock_cell_diam hG hCc hR hz₁
  linarith

end Site

/-! ### Packing of the cells -/

section Packing

variable {κ : Type*}

/-- `Σ_{n<N} (n + 1)^{−2} ≤ 2`, by `(n + 1)^{−2} ≤ 2((n + 1)^{−1} − (n + 2)^{−1})`. -/
private theorem jumpBlock_sum_inv_sq (N : ℕ) :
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
private theorem jumpBlock_summable_stretched {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    Summable (fun n : ℕ => ((n : ℝ) + 2) ^ 2 * Real.exp (-(c * (n : ℝ) ^ b))) := by
  rw [← summable_nat_add_iff 1]
  set k : ℕ := ⌈4 / b⌉₊ with hk
  have hkb : (4 : ℝ) ≤ b * k := by
    have h := Nat.le_ceil (4 / b)
    rw [← hk, div_le_iff₀ hb] at h
    linarith
  have hM : Summable (fun n : ℕ => 9 * (k.factorial : ℝ) / c ^ k * (1 / ((n : ℝ) + 1) ^ 2)) :=
    Summable.mul_left _ (summable_of_sum_range_le (fun n => by positivity) jumpBlock_sum_inv_sq)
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
private theorem jumpBlock_count [DecidableEq κ] {d : RespData l} {cell : Site l → κ} {Cc R : ℝ}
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
      exact_mod_cast jumpBlock_torusDist_triangle x₀ p.1 p.2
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

/-- The Schur row sum: `Σ_j e^{−cr_ij^b} ≤ C_c(1 + C_c)²R²Σ_n(n + 2)²e^{−cn^b}`. -/
private theorem jumpBlock_rowsum [DecidableEq κ] {d : RespData l} {cell : Site l → κ}
    {c bS Cc R : ℝ} (hc : 0 < c) (hbS : 0 < bS) (hG : CellGeom d cell Cc) (hCc : 0 < Cc)
    (hR : 1 ≤ R) (hh : 0 < d.h) (x₀ : Site l) :
    ∑ j ∈ Finset.univ.image cell, Real.exp (-(c * cellR d R cell (cell x₀) j ^ bS)) ≤
      Cc * (1 + Cc) ^ 2 * R ^ 2 *
        ∑' n : ℕ, ((n : ℝ) + 2) ^ 2 * Real.exp (-(c * (n : ℝ) ^ bS)) := by
  have hR0 : 0 < R := by linarith
  set I := Finset.univ.image cell
  set r : κ → ℝ := fun j => cellR d R cell (cell x₀) j with hr
  have hr0 : ∀ j, 0 ≤ r j := fun j => jumpBlock_cellR_nonneg d hR0 cell _ _
  set nj : κ → ℕ := fun j => ⌊r j⌋₊ with hnj
  set g : ℕ → ℝ := fun n => Real.exp (-(c * (n : ℝ) ^ bS)) with hg
  set N : ℕ := I.sup nj + 1
  have hmaps : ∀ j ∈ I, nj j ∈ Finset.range N := fun j hj =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hj))
  have step1 : ∑ j ∈ I, Real.exp (-(c * r j ^ bS)) ≤ ∑ j ∈ I, g (nj j) := by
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
    refine le_trans ?_ (jumpBlock_count hG hCc hR hh x₀ n)
    exact_mod_cast Finset.card_le_card fun j hj => by
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      rw [← hj.2]
      exact_mod_cast Nat.lt_floor_add_one (r j)
  have hsum := jumpBlock_summable_stretched hc hbS
  calc ∑ j ∈ I, Real.exp (-(c * r j ^ bS)) ≤ ∑ j ∈ I, g (nj j) := step1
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

/-! ### Cell projections -/

section Proj

variable {κ : Type*}

open Classical in
/-- `(π_iM)_xz = 1_{x ∈ i}M_xz`. -/
private theorem jumpBlock_proj_mul_apply (cell : Site l → κ) (i : κ)
    (M : Matrix (Site l) (Site l) ℝ) (x z : Site l) :
    (cellProj cell i * M) x z = if cell x = i then M x z else 0 := by
  simp [cellProj, diagonal_mul]

open Classical in
/-- `(Mπ_i)_xz = M_xz1_{z ∈ i}`. -/
private theorem jumpBlock_mul_proj_apply (cell : Site l → κ) (i : κ)
    (M : Matrix (Site l) (Site l) ℝ) (x z : Site l) :
    (M * cellProj cell i) x z = if cell z = i then M x z else 0 := by
  simp [cellProj, mul_diagonal]

/-- `cellBlock` is the compression `π_iXπ_i`. -/
private theorem jumpBlock_cellBlock_eq (cell : Site l → κ) (i : κ)
    (X : Matrix (Site l) (Site l) ℝ) :
    cellBlock cell i X = cellProj cell i * X * cellProj cell i := by
  classical
  ext x z
  rw [jumpBlock_mul_proj_apply, jumpBlock_proj_mul_apply]
  unfold cellBlock
  by_cases hx : cell x = i <;> by_cases hz : cell z = i <;> simp [hx, hz]

omit [NeZero l] in
/-- `π_i` is symmetric. -/
private theorem jumpBlock_proj_symm (cell : Site l → κ) (i : κ) :
    (cellProj cell i)ᵀ = cellProj cell i := by
  unfold cellProj
  exact diagonal_transpose _

omit [NeZero l] in
open Classical in
/-- The complexified projection is the diagonal of the indicator. -/
private theorem jumpBlock_projC (cell : Site l → κ) (i : κ) :
    (cellProj cell i).map Complex.ofReal = diagonal fun x => if cell x = i then (1 : ℂ) else 0 := by
  unfold cellProj
  rw [diagonal_map (by simp)]
  congr 1
  funext x
  split_ifs <;> simp

open Classical in
/-- `(π_iMπ_j)_xz = 1_{x ∈ i}M_xz1_{z ∈ j}` for complex `M`. -/
private theorem jumpBlock_blk_apply (cell : Site l → κ) (i j : κ)
    (M : Matrix (Site l) (Site l) ℂ) (x z : Site l) :
    ((cellProj cell i).map Complex.ofReal * M * (cellProj cell j).map Complex.ofReal) x z =
      if cell x = i ∧ cell z = j then M x z else 0 := by
  rw [jumpBlock_projC, jumpBlock_projC, mul_diagonal, diagonal_mul]
  by_cases hx : cell x = i <;> by_cases hz : cell z = j <;> simp [hx, hz]

/-- The complexified projection is idempotent. -/
private theorem jumpBlock_projC_idem (cell : Site l → κ) (i : κ) :
    (cellProj cell i).map Complex.ofReal * (cellProj cell i).map Complex.ofReal =
      (cellProj cell i).map Complex.ofReal := by
  classical
  rw [jumpBlock_projC, diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp

open Classical in
/-- The complexified projections of the cells that contain a site sum to the identity. -/
private theorem jumpBlock_projC_sum (cell : Site l → κ) :
    ∑ i ∈ Finset.univ.image cell, (cellProj cell i).map Complex.ofReal = 1 := by
  ext x z
  rw [Matrix.sum_apply]
  simp only [jumpBlock_projC]
  by_cases hxz : x = z
  · subst hxz
    have hx : cell x ∈ Finset.univ.image cell := Finset.mem_image_of_mem cell (Finset.mem_univ x)
    simp only [diagonal_apply_eq, Matrix.one_apply_eq]
    rw [Finset.sum_eq_single_of_mem (cell x) hx (fun j _ hj => by simp [Ne.symm hj])]
    simp
  · simp [diagonal_apply_ne _ hxz, Matrix.one_apply_ne hxz]

omit [NeZero l] in
/-- The complexified projection of a cell that contains no site is zero. -/
private theorem jumpBlock_projC_zero (cell : Site l → κ) {i : κ} (hi : ∀ x, cell x ≠ i) :
    (cellProj cell i).map Complex.ofReal = 0 := by
  classical
  rw [jumpBlock_projC]
  simp [hi]

/-- The complexified projection commutes with a diagonal matrix. -/
private theorem jumpBlock_projC_diag (cell : Site l → κ) (i : κ) (g : Site l → ℂ) :
    (cellProj cell i).map Complex.ofReal * diagonal g =
      diagonal g * (cellProj cell i).map Complex.ofReal := by
  classical
  rw [jumpBlock_projC, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext x
  ring

section NormProj

open scoped Matrix.Norms.L2Operator

/-- The complexified projection has norm at most one. -/
private theorem jumpBlock_projC_norm (cell : Site l → κ) (i : κ) :
    ‖(cellProj cell i).map Complex.ofReal‖ ≤ 1 := by
  classical
  rw [jumpBlock_projC]
  refine jumpBlock_norm_diag zero_le_one fun x => ?_
  split_ifs <;> simp

end NormProj

open Classical in
/-- A product splits over the cells: `π_i(MN)π_k = Σ_j (π_iMπ_j)(π_jNπ_k)`. -/
private theorem jumpBlock_blk_mul (cell : Site l → κ) (i k : κ)
    (M N : Matrix (Site l) (Site l) ℂ) :
    (cellProj cell i).map Complex.ofReal * (M * N) * (cellProj cell k).map Complex.ofReal =
      ∑ j ∈ Finset.univ.image cell,
        ((cellProj cell i).map Complex.ofReal * M * (cellProj cell j).map Complex.ofReal) *
          ((cellProj cell j).map Complex.ofReal * N * (cellProj cell k).map Complex.ofReal) := by
  have h1 : M * N = ∑ j ∈ Finset.univ.image cell,
      M * (cellProj cell j).map Complex.ofReal * (cellProj cell j).map Complex.ofReal * N := by
    conv_lhs => rw [← Matrix.mul_one M, ← jumpBlock_projC_sum cell]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((cellProj cell j).map Complex.ofReal)
      ((cellProj cell j).map Complex.ofReal) N, jumpBlock_projC_idem]
  rw [h1, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_assoc]

end Proj

/-! ### The block norm as a number -/

/-- The block norm `‖M‖_𝔅` of §15.2 as a number: the largest row or column sum, over the cells
that contain a site, of the Euclidean block norms times `e^{a_*r_ij^b/8}`. -/
def jumpBlock_blockNorm {κ : Type*} (d : RespData l) (R aS bS : ℝ) (cell : Site l → κ)
    (M : Matrix (Site l) (Site l) ℂ) : ℝ := by
  classical
  exact (Finset.univ.image cell).sup' (Finset.univ_nonempty.image cell) fun i =>
    max (∑ j ∈ Finset.univ.image cell, Real.exp (aS * cellR d R cell i j ^ bS / 8) *
        opNorm ((cellProj cell i).map Complex.ofReal * M * (cellProj cell j).map Complex.ofReal))
      (∑ j ∈ Finset.univ.image cell, Real.exp (aS * cellR d R cell j i ^ bS / 8) *
        opNorm ((cellProj cell j).map Complex.ofReal * M * (cellProj cell i).map Complex.ofReal))

section BlockNorm

open scoped Matrix.Norms.L2Operator

variable {κ : Type*}

open Classical in
/-- A row sum of a cell that contains a site is at most the block norm. -/
private theorem jumpBlock_row_le (d : RespData l) (R aS bS : ℝ) (cell : Site l → κ)
    (M : Matrix (Site l) (Site l) ℂ) {i : κ} (hi : i ∈ Finset.univ.image cell) :
    ∑ j ∈ Finset.univ.image cell, Real.exp (aS * cellR d R cell i j ^ bS / 8) *
      ‖(cellProj cell i).map Complex.ofReal * M * (cellProj cell j).map Complex.ofReal‖ ≤
      jumpBlock_blockNorm d R aS bS cell M := by
  unfold jumpBlock_blockNorm
  refine le_trans ?_ (Finset.le_sup' _ hi)
  simp only [lateSmoothSteps_opNorm_eq]
  exact le_max_left _ _

open Classical in
/-- A column sum of a cell that contains a site is at most the block norm. -/
private theorem jumpBlock_col_le (d : RespData l) (R aS bS : ℝ) (cell : Site l → κ)
    (M : Matrix (Site l) (Site l) ℂ) {j : κ} (hj : j ∈ Finset.univ.image cell) :
    ∑ i ∈ Finset.univ.image cell, Real.exp (aS * cellR d R cell i j ^ bS / 8) *
      ‖(cellProj cell i).map Complex.ofReal * M * (cellProj cell j).map Complex.ofReal‖ ≤
      jumpBlock_blockNorm d R aS bS cell M := by
  unfold jumpBlock_blockNorm
  refine le_trans ?_ (Finset.le_sup' _ hj)
  simp only [lateSmoothSteps_opNorm_eq]
  exact le_max_right _ _

open Classical in
/-- The block norm is at most `s` when all row and column sums of the cells that contain a site
are. -/
private theorem jumpBlock_norm_le_of (d : RespData l) (R aS bS : ℝ) (cell : Site l → κ)
    (M : Matrix (Site l) (Site l) ℂ) {s : ℝ}
    (hrow : ∀ i ∈ Finset.univ.image cell, ∑ j ∈ Finset.univ.image cell,
      Real.exp (aS * cellR d R cell i j ^ bS / 8) *
        ‖(cellProj cell i).map Complex.ofReal * M * (cellProj cell j).map Complex.ofReal‖ ≤ s)
    (hcol : ∀ j ∈ Finset.univ.image cell, ∑ i ∈ Finset.univ.image cell,
      Real.exp (aS * cellR d R cell i j ^ bS / 8) *
        ‖(cellProj cell i).map Complex.ofReal * M * (cellProj cell j).map Complex.ofReal‖ ≤ s) :
    jumpBlock_blockNorm d R aS bS cell M ≤ s := by
  unfold jumpBlock_blockNorm
  refine Finset.sup'_le _ _ fun i hi => ?_
  simp only [lateSmoothSteps_opNorm_eq]
  exact max_le (hrow i hi) (hcol i hi)

/-- The bound `‖M‖_𝔅 ≤ s` bounds the block norm. -/
private theorem jumpBlock_norm_of_blockLe {d : RespData l} {R aS bS : ℝ} {cell : Site l → κ}
    {M : Matrix (Site l) (Site l) ℂ} {s : ℝ} (h : BlockLe d R aS bS cell M s) :
    jumpBlock_blockNorm d R aS bS cell M ≤ s := by
  classical
  obtain ⟨h1, h2⟩ := h
  refine jumpBlock_norm_le_of d R aS bS cell M (fun i _ => ?_) (fun j _ => ?_)
  · simpa only [lateSmoothSteps_opNorm_eq] using h1 i
  · simpa only [lateSmoothSteps_opNorm_eq] using h2 j

/-- The block norm is nonnegative. -/
private theorem jumpBlock_norm_nonneg (d : RespData l) (R aS bS : ℝ) (cell : Site l → κ)
    (M : Matrix (Site l) (Site l) ℂ) : 0 ≤ jumpBlock_blockNorm d R aS bS cell M := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
  refine le_trans ?_ (jumpBlock_row_le d R aS bS cell M
    (Finset.mem_image_of_mem cell (Finset.mem_univ x)))
  exact Finset.sum_nonneg fun j _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

/-- The block norm is subadditive. -/
private theorem jumpBlock_norm_add (d : RespData l) (R aS bS : ℝ) (cell : Site l → κ)
    (M N : Matrix (Site l) (Site l) ℂ) :
    jumpBlock_blockNorm d R aS bS cell (M + N) ≤
      jumpBlock_blockNorm d R aS bS cell M + jumpBlock_blockNorm d R aS bS cell N := by
  classical
  have hb : ∀ i j, ‖(cellProj cell i).map Complex.ofReal * (M + N) *
      (cellProj cell j).map Complex.ofReal‖ ≤
      ‖(cellProj cell i).map Complex.ofReal * M * (cellProj cell j).map Complex.ofReal‖ +
        ‖(cellProj cell i).map Complex.ofReal * N * (cellProj cell j).map Complex.ofReal‖ :=
    fun i j => by rw [Matrix.mul_add, Matrix.add_mul]; exact norm_add_le _ _
  refine jumpBlock_norm_le_of d R aS bS cell _ (fun i hi => ?_) (fun j hj => ?_)
  · refine le_trans ?_ (add_le_add (jumpBlock_row_le d R aS bS cell M hi)
      (jumpBlock_row_le d R aS bS cell N hi))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hb i j) (Real.exp_pos _).le
  · refine le_trans ?_ (add_le_add (jumpBlock_col_le d R aS bS cell M hj)
      (jumpBlock_col_le d R aS bS cell N hj))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hb i j) (Real.exp_pos _).le

/-- The block norm scales with the modulus. -/
private theorem jumpBlock_norm_smul (d : RespData l) (R aS bS : ℝ) (cell : Site l → κ)
    (c : ℂ) (M : Matrix (Site l) (Site l) ℂ) :
    jumpBlock_blockNorm d R aS bS cell (c • M) ≤ ‖c‖ * jumpBlock_blockNorm d R aS bS cell M := by
  classical
  have hb : ∀ i j, ‖(cellProj cell i).map Complex.ofReal * (c • M) *
      (cellProj cell j).map Complex.ofReal‖ ≤
      ‖c‖ * ‖(cellProj cell i).map Complex.ofReal * M * (cellProj cell j).map Complex.ofReal‖ :=
    fun i j => by rw [Matrix.mul_smul, Matrix.smul_mul]; exact norm_smul_le _ _
  refine jumpBlock_norm_le_of d R aS bS cell _ (fun i hi => ?_) (fun j hj => ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (jumpBlock_row_le d R aS bS cell M hi)
      (norm_nonneg c))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hb i j) (Real.exp_pos _).le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (jumpBlock_col_le d R aS bS cell M hj)
      (norm_nonneg c))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hb i j) (Real.exp_pos _).le

/-- The block norm of a difference. -/
private theorem jumpBlock_norm_sub (d : RespData l) (R aS bS : ℝ) (cell : Site l → κ)
    (M N : Matrix (Site l) (Site l) ℂ) :
    jumpBlock_blockNorm d R aS bS cell (M - N) ≤
      jumpBlock_blockNorm d R aS bS cell M + jumpBlock_blockNorm d R aS bS cell N := by
  have h := jumpBlock_norm_smul d R aS bS cell (-1) N
  rw [neg_one_smul, norm_neg, norm_one, one_mul] at h
  rw [sub_eq_add_neg]
  exact (jumpBlock_norm_add d R aS bS cell M (-N)).trans (by linarith)

/-- The weights are submultiplicative up to `e^{a_*C_c^b/8}`:
`e^{a_*r_ik^b/8} ≤ e^{a_*C_c^b/8}e^{a_*r_ij^b/8}e^{a_*r_jk^b/8}`. -/
private theorem jumpBlock_weight_tri {d : RespData l} {cell : Site l → κ} {Cc R aS bS : ℝ}
    (hG : CellGeom d cell Cc) (hCc : 0 < Cc) (hR : 1 ≤ R) (haS : 0 ≤ aS) (hbS : 0 < bS)
    (hb1 : bS ≤ 1) (x y z : Site l) :
    Real.exp (aS * cellR d R cell (cell x) (cell z) ^ bS / 8) ≤
      Real.exp (aS * Cc ^ bS / 8) * Real.exp (aS * cellR d R cell (cell x) (cell y) ^ bS / 8) *
        Real.exp (aS * cellR d R cell (cell y) (cell z) ^ bS / 8) := by
  have hR0 : 0 < R := by linarith
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  set a := cellR d R cell (cell x) (cell y)
  set b := cellR d R cell (cell y) (cell z)
  have ha := jumpBlock_cellR_nonneg d hR0 cell (cell x) (cell y)
  have hb := jumpBlock_cellR_nonneg d hR0 cell (cell y) (cell z)
  have h1 := jumpBlock_cellR_tri hG hCc hR x y z
  have h2 : cellR d R cell (cell x) (cell z) ^ bS ≤ (a + Cc + b) ^ bS :=
    Real.rpow_le_rpow (jumpBlock_cellR_nonneg d hR0 cell _ _) h1 hbS.le
  have h3 : (a + Cc + b) ^ bS ≤ (a + Cc) ^ bS + b ^ bS :=
    Real.rpow_add_le_add_rpow (by positivity) hb hbS.le hb1
  have h4 : (a + Cc) ^ bS ≤ a ^ bS + Cc ^ bS :=
    Real.rpow_add_le_add_rpow ha hCc.le hbS.le hb1
  have h5 : cellR d R cell (cell x) (cell z) ^ bS ≤ Cc ^ bS + a ^ bS + b ^ bS := by linarith
  have := mul_le_mul_of_nonneg_left h5 haS
  linarith

open Classical in
/-- The block norm is submultiplicative up to `e^{a_*C_c^b/8}`. -/
private theorem jumpBlock_norm_mul {d : RespData l} {cell : Site l → κ} {Cc R aS bS : ℝ}
    (hG : CellGeom d cell Cc) (hCc : 0 < Cc) (hR : 1 ≤ R) (haS : 0 ≤ aS) (hbS : 0 < bS)
    (hb1 : bS ≤ 1) (M N : Matrix (Site l) (Site l) ℂ) :
    jumpBlock_blockNorm d R aS bS cell (M * N) ≤
      Real.exp (aS * Cc ^ bS / 8) * jumpBlock_blockNorm d R aS bS cell M *
        jumpBlock_blockNorm d R aS bS cell N := by
  set I := Finset.univ.image cell with hI
  set E := Real.exp (aS * Cc ^ bS / 8) with hE
  set w : κ → κ → ℝ := fun i j => Real.exp (aS * cellR d R cell i j ^ bS / 8) with hw
  set m : κ → κ → ℝ := fun i j =>
    ‖(cellProj cell i).map Complex.ofReal * M * (cellProj cell j).map Complex.ofReal‖ with hm
  set n : κ → κ → ℝ := fun i j =>
    ‖(cellProj cell i).map Complex.ofReal * N * (cellProj cell j).map Complex.ofReal‖ with hn
  have hBM := jumpBlock_norm_nonneg d R aS bS cell M
  have hBN := jumpBlock_norm_nonneg d R aS bS cell N
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => (Real.exp_pos _).le
  have hm0 : ∀ i j, 0 ≤ m i j := fun i j => norm_nonneg _
  have hn0 : ∀ i j, 0 ≤ n i j := fun i j => norm_nonneg _
  have hwt : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, w i k ≤ E * w i j * w j k := by
    intro i hi j hj k hk
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hk
    exact jumpBlock_weight_tri hG hCc hR haS hbS hb1 x y z
  have hblk : ∀ i k, ‖(cellProj cell i).map Complex.ofReal * (M * N) *
      (cellProj cell k).map Complex.ofReal‖ ≤ ∑ j ∈ I, m i j * n j k := by
    intro i k
    rw [jumpBlock_blk_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact l2_opNorm_mul _ _
  have hrowN : ∀ j ∈ I, ∑ k ∈ I, w j k * n j k ≤ jumpBlock_blockNorm d R aS bS cell N :=
    fun j hj => jumpBlock_row_le d R aS bS cell N hj
  have hcolM : ∀ j ∈ I, ∑ i ∈ I, w i j * m i j ≤ jumpBlock_blockNorm d R aS bS cell M :=
    fun j hj => jumpBlock_col_le d R aS bS cell M hj
  refine jumpBlock_norm_le_of d R aS bS cell _ (fun i hi => ?_) (fun k hk => ?_)
  · calc ∑ k ∈ I, w i k * ‖(cellProj cell i).map Complex.ofReal * (M * N) *
          (cellProj cell k).map Complex.ofReal‖
        ≤ ∑ k ∈ I, ∑ j ∈ I, E * (w i j * m i j) * (w j k * n j k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          refine (mul_le_mul_of_nonneg_left (hblk i k) (hw0 i k)).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          have := hwt i hi j hj k hk
          have h2 : 0 ≤ m i j * n j k := mul_nonneg (hm0 i j) (hn0 j k)
          calc w i k * (m i j * n j k) ≤ (E * w i j * w j k) * (m i j * n j k) :=
                mul_le_mul_of_nonneg_right this h2
            _ = _ := by ring
      _ = E * ∑ j ∈ I, w i j * m i j * ∑ k ∈ I, w j k * n j k := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ E * ∑ j ∈ I, w i j * m i j * jumpBlock_blockNorm d R aS bS cell N := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) hE0
          exact mul_le_mul_of_nonneg_left (hrowN j hj) (mul_nonneg (hw0 i j) (hm0 i j))
      _ ≤ E * jumpBlock_blockNorm d R aS bS cell M * jumpBlock_blockNorm d R aS bS cell N := by
          rw [← Finset.sum_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hE0
          exact mul_le_mul_of_nonneg_right (jumpBlock_row_le d R aS bS cell M hi) hBN
  · calc ∑ i ∈ I, w i k * ‖(cellProj cell i).map Complex.ofReal * (M * N) *
          (cellProj cell k).map Complex.ofReal‖
        ≤ ∑ i ∈ I, ∑ j ∈ I, E * (w i j * m i j) * (w j k * n j k) := by
          refine Finset.sum_le_sum fun i hi => ?_
          refine (mul_le_mul_of_nonneg_left (hblk i k) (hw0 i k)).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          have := hwt i hi j hj k hk
          have h2 : 0 ≤ m i j * n j k := mul_nonneg (hm0 i j) (hn0 j k)
          calc w i k * (m i j * n j k) ≤ (E * w i j * w j k) * (m i j * n j k) :=
                mul_le_mul_of_nonneg_right this h2
            _ = _ := by ring
      _ = E * ∑ j ∈ I, (∑ i ∈ I, w i j * m i j) * (w j k * n j k) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ E * ∑ j ∈ I, jumpBlock_blockNorm d R aS bS cell M * (w j k * n j k) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) hE0
          exact mul_le_mul_of_nonneg_right (hcolM j hj) (mul_nonneg (hw0 j k) (hn0 j k))
      _ ≤ E * jumpBlock_blockNorm d R aS bS cell M * jumpBlock_blockNorm d R aS bS cell N := by
          rw [← Finset.mul_sum, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hE0
          exact mul_le_mul_of_nonneg_left (jumpBlock_col_le d R aS bS cell N hk) hBM

open Classical in
/-- A matrix that does not connect different cells has block norm at most its operator norm. -/
private theorem jumpBlock_norm_diagblk (d : RespData l) {R aS bS : ℝ} (hR : 0 < R)
    (hbS : 0 < bS) (cell : Site l → κ) {M : Matrix (Site l) (Site l) ℂ}
    (hM : ∀ x z, cell x ≠ cell z → M x z = 0) {s : ℝ} (hs : ‖M‖ ≤ s) :
    jumpBlock_blockNorm d R aS bS cell M ≤ s := by
  set I := Finset.univ.image cell with hI
  have hoff : ∀ i j, i ≠ j →
      (cellProj cell i).map Complex.ofReal * M * (cellProj cell j).map Complex.ofReal = 0 := by
    intro i j hij
    ext x z
    rw [jumpBlock_blk_apply]
    split_ifs with h
    · exact hM x z (fun e => hij (h.1.symm.trans (e.trans h.2)))
    · rfl
  have hdiag : ∀ i, ‖(cellProj cell i).map Complex.ofReal * M *
      (cellProj cell i).map Complex.ofReal‖ ≤ s := fun i =>
    calc _ ≤ ‖(cellProj cell i).map Complex.ofReal * M‖ *
          ‖(cellProj cell i).map Complex.ofReal‖ := l2_opNorm_mul _ _
      _ ≤ (1 * ‖M‖) * 1 := by
          gcongr
          · exact (l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (jumpBlock_projC_norm cell i) (norm_nonneg _))
          · exact jumpBlock_projC_norm cell i
      _ ≤ s := by linarith
  have hw1 : ∀ i ∈ I, Real.exp (aS * cellR d R cell i i ^ bS / 8) = 1 := by
    intro i hi
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
    rw [jumpBlock_cellR_self d hR cell x, Real.zero_rpow hbS.ne']
    simp
  refine jumpBlock_norm_le_of d R aS bS cell M (fun i hi => ?_) (fun j hj => ?_)
  · rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by rw [hoff i j (Ne.symm hj)]; simp),
      hw1 i hi, one_mul]
    exact hdiag i
  · rw [Finset.sum_eq_single_of_mem j hj (fun i _ hi => by rw [hoff i j hi]; simp),
      hw1 j hj, one_mul]
    exact hdiag j

end BlockNorm

/-! ### The block Schur test and the weights -/

section Schur

open scoped Matrix.Norms.L2Operator

variable {κ : Type*}

open Classical in
/-- The block Schur test: the row and column sums of the block norms over the cells bound the
operator norm. -/
private theorem jumpBlock_schur (cell : Site l → κ) (Y : Matrix (Site l) (Site l) ℂ) {s : ℝ}
    (hs : 0 ≤ s)
    (hrow : ∀ i ∈ Finset.univ.image cell, ∑ j ∈ Finset.univ.image cell,
      ‖(cellProj cell i).map Complex.ofReal * Y * (cellProj cell j).map Complex.ofReal‖ ≤ s)
    (hcol : ∀ j ∈ Finset.univ.image cell, ∑ i ∈ Finset.univ.image cell,
      ‖(cellProj cell i).map Complex.ofReal * Y * (cellProj cell j).map Complex.ofReal‖ ≤ s) :
    ‖Y‖ ≤ s := by
  set I := Finset.univ.image cell with hI
  set P : κ → Matrix (Site l) (Site l) ℂ := fun i => (cellProj cell i).map Complex.ofReal with hP
  set m : κ → κ → ℝ := fun i j => ‖P i * Y * P j‖ with hm
  have hm0 : ∀ i j, 0 ≤ m i j := fun i j => norm_nonneg _
  set N : (Site l → ℂ) → ℝ := fun w => ∑ x, ‖w x‖ ^ 2 with hN
  have hN0 : ∀ w, 0 ≤ N w := fun w => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hPv : ∀ i (w : Site l → ℂ) x, (P i *ᵥ w) x = if cell x = i then w x else 0 := by
    intro i w x
    simp only [hP, jumpBlock_projC, mulVec_diagonal]
    split_ifs <;> simp
  -- the partition of the sites into the cells
  have hpart : ∀ w, N w = ∑ i ∈ I, N (P i *ᵥ w) := by
    intro w
    simp only [hN, hPv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : cell x ∈ I := Finset.mem_image_of_mem cell (Finset.mem_univ x)
    rw [Finset.sum_eq_single_of_mem (cell x) hx (fun j _ hj => by simp [Ne.symm hj])]
    simp
  -- the Euclidean norm
  have hE : ∀ w, Real.sqrt (N w) = ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Site l))‖ := by
    intro w
    rw [EuclideanSpace.norm_eq]
  have hA : ∀ (A : Matrix (Site l) (Site l) ℂ) w,
      Real.sqrt (N (A *ᵥ w)) ≤ ‖A‖ * Real.sqrt (N w) := by
    intro A w
    rw [← Real.sqrt_sq (norm_nonneg A), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (lateSmoothSteps_sum_le A w)
  refine lateSmoothSteps_norm_le hs fun v => ?_
  -- the decomposition `π_iYv = Σ_j (π_iYπ_j)(π_jv)`
  have hdec : ∀ i, P i *ᵥ (Y *ᵥ v) = ∑ j ∈ I, (P i * Y * P j) *ᵥ (P j *ᵥ v) := by
    intro i
    have h1 : Y = ∑ j ∈ I, Y * P j * P j := by
      conv_lhs => rw [← Matrix.mul_one Y, ← jumpBlock_projC_sum cell]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_assoc, hP, jumpBlock_projC_idem]
    conv_lhs => rw [h1]
    rw [Matrix.sum_mulVec, mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hrowi : ∀ i,
      Real.sqrt (N (P i *ᵥ (Y *ᵥ v))) ≤ ∑ j ∈ I, m i j * Real.sqrt (N (P j *ᵥ v)) := by
    intro i
    rw [hdec, hE, WithLp.toLp_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← hE]
    exact hA _ _
  set n : κ → ℝ := fun j => Real.sqrt (N (P j *ᵥ v)) with hn
  have hn0 : ∀ j, 0 ≤ n j := fun j => Real.sqrt_nonneg _
  have hn2 : ∀ j, n j ^ 2 = N (P j *ᵥ v) := fun j => Real.sq_sqrt (hN0 _)
  have hsqi : ∀ i ∈ I, N (P i *ᵥ (Y *ᵥ v)) ≤ s * ∑ j ∈ I, m i j * n j ^ 2 := by
    intro i hi
    have h1 : N (P i *ᵥ (Y *ᵥ v)) ≤ (∑ j ∈ I, m i j * n j) ^ 2 := by
      rw [← Real.sq_sqrt (hN0 _)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hrowi i) 2
    have h2 : (∑ j ∈ I, m i j * n j) ^ 2 ≤ (∑ j ∈ I, m i j) * ∑ j ∈ I, m i j * n j ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul I (fun j _ => hm0 i j)
        (fun j _ => mul_nonneg (hm0 i j) (sq_nonneg _)) (fun j _ => le_of_eq (by ring))
    refine h1.trans (h2.trans (mul_le_mul_of_nonneg_right (hrow i hi) ?_))
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hm0 i j) (sq_nonneg _)
  calc ∑ a, ‖(Y *ᵥ v) a‖ ^ 2 = N (Y *ᵥ v) := rfl
    _ = ∑ i ∈ I, N (P i *ᵥ (Y *ᵥ v)) := hpart _
    _ ≤ ∑ i ∈ I, s * ∑ j ∈ I, m i j * n j ^ 2 := Finset.sum_le_sum hsqi
    _ = s * ∑ j ∈ I, (∑ i ∈ I, m i j) * n j ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
    _ ≤ s * ∑ j ∈ I, s * n j ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) hs
        exact mul_le_mul_of_nonneg_right (hcol j hj) (sq_nonneg _)
    _ = s ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
        rw [← Finset.mul_sum, ← mul_assoc, ← sq]
        congr 1
        rw [show (∑ a, ‖v a‖ ^ 2) = N v from rfl, hpart v]
        exact Finset.sum_congr rfl fun j _ => hn2 j

/-- `|a^b − c^b| ≤ |a − c|^b` for `a, c ≥ 0` and `0 < b ≤ 1`. -/
private theorem jumpBlock_rpow_sub {a c b : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 < b)
    (hb1 : b ≤ 1) : |a ^ b - c ^ b| ≤ |a - c| ^ b := by
  wlog hac : c ≤ a generalizing a c
  · rw [abs_sub_comm, abs_sub_comm a c]
    exact this hc ha (le_of_not_ge hac)
  have h1 : a ^ b ≤ c ^ b + (a - c) ^ b := by
    have := Real.rpow_add_le_add_rpow hc (sub_nonneg.2 hac) hb.le hb1
    rwa [add_sub_cancel] at this
  have h2 : c ^ b ≤ a ^ b := Real.rpow_le_rpow hc hac hb.le
  rw [abs_of_nonneg (sub_nonneg.2 h2), abs_of_nonneg (sub_nonneg.2 hac)]
  linarith

open Classical in
/-- The conjugation by `W = expWeight` in the block norm: for `0 ≤ q ≤ a_*/8`, every sign and
every nonnegative `1`-Lipschitz `F`, `‖WMW⁻¹‖ ≤ e^{q(2C_c)^b}‖M‖_𝔅`. -/
private theorem jumpBlock_weighted {d : RespData l} {cell : Site l → κ} {Cc R aS bS : ℝ}
    (hG : CellGeom d cell Cc) (hCc : 0 < Cc) (hR : 1 ≤ R) (hbS : 0 < bS) (hb1 : bS ≤ 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ aS / 8) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {F : Site l → ℝ}
    (hF : LipOne F) (M : Matrix (Site l) (Site l) ℂ) :
    ‖expWeight d q bS R σ F * M * expWeight d q bS R (-σ) F‖ ≤
      Real.exp (q * (2 * Cc) ^ bS) * jumpBlock_blockNorm d R aS bS cell M := by
  set I := Finset.univ.image cell with hI
  set P : κ → Matrix (Site l) (Site l) ℂ := fun i => (cellProj cell i).map Complex.ofReal with hP
  set E := Real.exp (q * (2 * Cc) ^ bS) with hE
  have hR0 : 0 < R := by linarith
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  set f : Site l → ℝ := fun x => F x * Real.sqrt d.h / R with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => by have := hF.1 x; simp only [hf]; positivity
  have hfl : ∀ x z, |f x - f z| ≤ rDist d R x z := by
    intro x z
    simp only [hf, rDist, RespData.rho]
    rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos hR0,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
    exact hF.2 x z
  set ω : ℝ → Site l → ℝ := fun τ x => Real.exp (τ * q * f x ^ bS) with hω
  have hW : ∀ τ, expWeight d q bS R τ F = diagonal fun x => ((ω τ x : ℝ) : ℂ) := fun τ => rfl
  -- the weight ratio between two sites
  have hratio : ∀ x z,
      ω σ x * ω (-σ) z ≤ E * Real.exp (q * cellR d R cell (cell x) (cell z) ^ bS) := by
    intro x z
    simp only [hω, hE]
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h1 : σ * q * f x ^ bS + -σ * q * f z ^ bS ≤ q * |f x ^ bS - f z ^ bS| := by
      rcases hσ with rfl | rfl
      · have := le_abs_self (f x ^ bS - f z ^ bS)
        nlinarith
      · have := neg_abs_le (f x ^ bS - f z ^ bS)
        nlinarith
    have h2 : |f x ^ bS - f z ^ bS| ≤ rDist d R x z ^ bS :=
      (jumpBlock_rpow_sub (hf0 x) (hf0 z) hbS hb1).trans
        (Real.rpow_le_rpow (abs_nonneg _) (hfl x z) hbS.le)
    have h3 : rDist d R x z ^ bS ≤ (cellR d R cell (cell x) (cell z) + 2 * Cc) ^ bS :=
      Real.rpow_le_rpow (jumpBlock_rDist_nonneg d hR0 x z) (jumpBlock_rDist_cells hG hCc hR x z)
        hbS.le
    have h4 : (cellR d R cell (cell x) (cell z) + 2 * Cc) ^ bS ≤
        cellR d R cell (cell x) (cell z) ^ bS + (2 * Cc) ^ bS :=
      Real.rpow_add_le_add_rpow (jumpBlock_cellR_nonneg d hR0 cell _ _) (by positivity) hbS.le hb1
    have := mul_le_mul_of_nonneg_left (h2.trans (h3.trans h4)) hq0
    nlinarith
  -- the block of `WMW⁻¹`
  have hblk : ∀ i ∈ I, ∀ j ∈ I, ‖P i * (expWeight d q bS R σ F * M * expWeight d q bS R (-σ) F) *
      P j‖ ≤ E * (Real.exp (aS * cellR d R cell i j ^ bS / 8) * ‖P i * M * P j‖) := by
    intro i hi j hj
    obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨z₀, -, rfl⟩ := Finset.mem_image.1 hj
    have hne1 : (Finset.univ.filter fun x => cell x = cell x₀).Nonempty := ⟨x₀, by simp⟩
    have hne2 : (Finset.univ.filter fun z => cell z = cell z₀).Nonempty := ⟨z₀, by simp⟩
    obtain ⟨xm, hxm, hxmax⟩ := Finset.exists_max_image _ (ω σ) hne1
    obtain ⟨zm, hzm, hzmax⟩ := Finset.exists_max_image _ (ω (-σ)) hne2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxm hzm hxmax hzmax
    have e : P (cell x₀) * (expWeight d q bS R σ F * M * expWeight d q bS R (-σ) F) *
        P (cell z₀) = (expWeight d q bS R σ F * P (cell x₀)) * (P (cell x₀) * M * P (cell z₀)) *
          (P (cell z₀) * expWeight d q bS R (-σ) F) := by
      rw [hW, hW]
      simp only [hP, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((cellProj cell (cell x₀)).map Complex.ofReal)
          ((cellProj cell (cell x₀)).map Complex.ofReal), jumpBlock_projC_idem,
        ← Matrix.mul_assoc ((cellProj cell (cell z₀)).map Complex.ofReal)
          ((cellProj cell (cell z₀)).map Complex.ofReal), jumpBlock_projC_idem]
      simp only [← Matrix.mul_assoc]
      rw [jumpBlock_projC_diag cell (cell x₀)]
      simp only [Matrix.mul_assoc]
      rw [jumpBlock_projC_diag cell (cell z₀)]
    have hn1 : ‖expWeight d q bS R σ F * P (cell x₀)‖ ≤ ω σ xm := by
      simp only [hW, hP]
      rw [jumpBlock_projC, diagonal_mul_diagonal]
      refine jumpBlock_norm_diag (Real.exp_pos _).le fun x => ?_
      split_ifs with h
      · rw [mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hxmax x h
      · simp only [mul_zero, norm_zero]
        exact (Real.exp_pos _).le
    have hn2 : ‖P (cell z₀) * expWeight d q bS R (-σ) F‖ ≤ ω (-σ) zm := by
      simp only [hW, hP]
      rw [jumpBlock_projC, diagonal_mul_diagonal]
      refine jumpBlock_norm_diag (Real.exp_pos _).le fun x => ?_
      split_ifs with h
      · rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hzmax x h
      · simp only [zero_mul, norm_zero]
        exact (Real.exp_pos _).le
    have hq' : Real.exp (q * cellR d R cell (cell x₀) (cell z₀) ^ bS) ≤
        Real.exp (aS * cellR d R cell (cell x₀) (cell z₀) ^ bS / 8) := by
      rw [Real.exp_le_exp]
      have := Real.rpow_nonneg (jumpBlock_cellR_nonneg d hR0 cell (cell x₀) (cell z₀)) bS
      nlinarith
    have hr := hratio xm zm
    rw [hxm, hzm] at hr
    rw [e]
    calc _ ≤ ‖expWeight d q bS R σ F * P (cell x₀)‖ * ‖P (cell x₀) * M * P (cell z₀)‖ *
          ‖P (cell z₀) * expWeight d q bS R (-σ) F‖ :=
          (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
            (norm_nonneg _))
      _ ≤ ω σ xm * ‖P (cell x₀) * M * P (cell z₀)‖ * ω (-σ) zm := by
          gcongr
      _ = (ω σ xm * ω (-σ) zm) * ‖P (cell x₀) * M * P (cell z₀)‖ := by ring
      _ ≤ (E * Real.exp (aS * cellR d R cell (cell x₀) (cell z₀) ^ bS / 8)) *
          ‖P (cell x₀) * M * P (cell z₀)‖ :=
          mul_le_mul_of_nonneg_right (hr.trans (mul_le_mul_of_nonneg_left hq' hE0))
            (norm_nonneg _)
      _ = _ := by ring
  refine jumpBlock_schur cell _ (mul_nonneg hE0 (jumpBlock_norm_nonneg d R aS bS cell M))
    (fun i hi => ?_) (fun j hj => ?_)
  · refine (Finset.sum_le_sum fun j hj => hblk i hi j hj).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (jumpBlock_row_le d R aS bS cell M hi) hE0
  · refine (Finset.sum_le_sum fun i hi => hblk i hi j hj).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (jumpBlock_col_le d R aS bS cell M hj) hE0

end Schur

/-! ### The passive resolvent and the powers of `𝔇` -/

section Resolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The resolvent identities `L·L(L² + μ²)⁻¹ + μ·μ(L² + μ²)⁻¹ = 1` and
`L·μ(L² + μ²)⁻¹ = μ·L(L² + μ²)⁻¹`. -/
private theorem jumpBlock_res_real {L : Matrix ι ι ℝ} (hL : L.IsHermitian) {μ : ℝ} (hμ : 0 < μ) :
    L * cfc (fun t => t / (t ^ 2 + μ ^ 2)) L + μ • cfc (fun t => μ / (t ^ 2 + μ ^ 2)) L = 1 ∧
      L * cfc (fun t => μ / (t ^ 2 + μ ^ 2)) L = μ • cfc (fun t => t / (t ^ 2 + μ ^ 2)) L := by
  have hsa : IsSelfAdjoint L := hL
  have hmul : ∀ f : ℝ → ℝ, L * cfc f L = cfc (fun t => t * f t) L := fun f => by
    rw [cfc_mul _ _ L (jumpBlock_cont L _) (jumpBlock_cont L _), cfc_id' ℝ L hsa]
  constructor
  · rw [hmul, ← cfc_smul μ _ L (jumpBlock_cont L _),
      ← cfc_add L _ _ (jumpBlock_cont L _) (jumpBlock_cont L _), ← cfc_const_one ℝ L]
    congr 1
    funext t
    have : 0 < t ^ 2 + μ ^ 2 := by positivity
    simp only [smul_eq_mul]
    field_simp
  · rw [hmul, ← cfc_smul μ _ L (jumpBlock_cont L _)]
    congr 1
    funext t
    simp only [smul_eq_mul]
    ring

/-- `(L − iμ)⁻¹ = L(L² + μ²)⁻¹ + iμ(L² + μ²)⁻¹` for a real symmetric `L` and `μ > 0`. -/
private theorem jumpBlock_res_inv {L : Matrix ι ι ℝ} (hL : L.IsHermitian) {μ : ℝ} (hμ : 0 < μ) :
    (L.map Complex.ofReal - (Complex.I * (μ : ℂ)) • (1 : Matrix ι ι ℂ))⁻¹ =
      (cfc (fun t => t / (t ^ 2 + μ ^ 2)) L).map Complex.ofReal +
        Complex.I • (cfc (fun t => μ / (t ^ 2 + μ ^ 2)) L).map Complex.ofReal := by
  obtain ⟨h1, h2⟩ := jumpBlock_res_real hL hμ
  set X := cfc (fun t => t / (t ^ 2 + μ ^ 2)) L
  set Y := cfc (fun t => μ / (t ^ 2 + μ ^ 2)) L
  have hs : ∀ (c : ℝ) (A : Matrix ι ι ℝ), (c • A).map Complex.ofReal =
      (c : ℂ) • A.map Complex.ofReal := fun c A => by ext; simp
  have hLX : L.map Complex.ofReal * X.map Complex.ofReal =
      1 - (μ : ℂ) • Y.map Complex.ofReal := by
    rw [← jumpBlock_map_mul, eq_sub_of_add_eq h1]
    ext a b
    simp [Matrix.one_apply]
    split_ifs <;> simp
  have hLY : L.map Complex.ofReal * Y.map Complex.ofReal =
      (μ : ℂ) • X.map Complex.ofReal := by
    rw [← jumpBlock_map_mul, h2, hs]
  apply Matrix.inv_eq_right_inv
  rw [sub_mul, mul_add, mul_smul_comm, hLX, hLY, smul_mul_assoc, one_mul, smul_add,
    smul_smul, smul_smul]
  have hI : Complex.I * (μ : ℂ) * Complex.I = -(μ : ℂ) := by
    rw [mul_comm, ← mul_assoc, Complex.I_mul_I]; ring
  rw [hI]
  module

omit [DecidableEq ι] in
/-- `(A + iB)B'` for real `A, B, B'`. -/
private theorem jumpBlock_pair_mul (A B B' : Matrix ι ι ℝ) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal) * B'.map Complex.ofReal =
      (A * B').map Complex.ofReal + Complex.I • (B * B').map Complex.ofReal := by
  rw [Matrix.add_mul, Matrix.smul_mul, jumpBlock_map_mul, jumpBlock_map_mul]

omit [DecidableEq ι] in
/-- `B'(A + iB)` for real `A, B, B'`. -/
private theorem jumpBlock_mul_pair (A B B' : Matrix ι ι ℝ) :
    B'.map Complex.ofReal * (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal) =
      (B' * A).map Complex.ofReal + Complex.I • (B' * B).map Complex.ofReal := by
  rw [Matrix.mul_add, Matrix.mul_smul, jumpBlock_map_mul, jumpBlock_map_mul]

omit [DecidableEq ι] in
/-- `Σ_x (Mw)_x² = wᵀMᵀMw`. -/
private theorem jumpBlock_sumsq (M : Matrix ι ι ℝ) (w : ι → ℝ) :
    ∑ x, (M *ᵥ w) x ^ 2 = w ⬝ᵥ ((Mᵀ * M) *ᵥ w) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

/-- `dpow (−0.49) L · dpow 0.49 L = 1`. -/
private theorem jumpBlock_dpow_inv {L : Matrix ι ι ℝ} (hL : L.IsHermitian) :
    dpow (-0.49) L * dpow 0.49 L = 1 := by
  unfold dpow
  rw [← jumpBlock_cfc_mul _ _ (fun _ => (1 : ℝ)) (fun t => ?_), cfc_const_one ℝ L]
  have hu : 0 < 1 + t ^ 2 := by positivity
  rw [← Real.rpow_add hu]
  norm_num

/-- `dpow 0.49 L · dpow 0.49 L = dpow 0.98 L`. -/
private theorem jumpBlock_dpow_sq (L : Matrix ι ι ℝ) :
    dpow 0.49 L * dpow 0.49 L = dpow 0.98 L := by
  unfold dpow
  rw [← jumpBlock_cfc_mul _ _ (fun t => (1 + t ^ 2) ^ (-(0.98 : ℝ) / 2)) (fun t => ?_)]
  have hu : 0 < 1 + t ^ 2 := by positivity
  rw [← Real.rpow_add hu]
  norm_num

/-- The form of `dpow p L` is nonnegative. -/
private theorem jumpBlock_dpow_nonneg {L : Matrix ι ι ℝ} (hL : L.IsHermitian) (p : ℝ)
    (v : ι → ℝ) : 0 ≤ v ⬝ᵥ (dpow p L *ᵥ v) := by
  unfold dpow
  rw [jumpBlock_cfc_quad hL]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (sq_nonneg _)

end Resolvent

/-! ### The scalar inequalities of the spectral bounds -/

/-- `ω(1 + t²)^{.49} ≤ t² + ω²` for `ω ≥ 1`. -/
private theorem jumpBlock_scalar_one {w : ℝ} (hw : 1 ≤ w) (t : ℝ) :
    w * (1 + t ^ 2) ^ (0.49 : ℝ) ≤ t ^ 2 + w ^ 2 := by
  have hu : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have h1 : (1 + t ^ 2) ^ (0.49 : ℝ) ≤ Real.sqrt (1 + t ^ 2) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + t ^ 2 by positivity)
  have h3 := Real.sqrt_nonneg (1 + t ^ 2)
  nlinarith [sq_nonneg (w - Real.sqrt (1 + t ^ 2))]

/-- `(1 + t²)^{.98} ≤ t² + ω²` for `ω ≥ 1`. -/
private theorem jumpBlock_scalar_two {w : ℝ} (hw : 1 ≤ w) (t : ℝ) :
    (1 + t ^ 2) ^ (0.98 : ℝ) ≤ t ^ 2 + w ^ 2 := by
  have hu : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have h1 : (1 + t ^ 2) ^ (0.98 : ℝ) ≤ (1 + t ^ 2) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
  rw [Real.rpow_one] at h1
  nlinarith

/-- `((1 + t²)^{.245})² = (1 + t²)^{.49}`. -/
private theorem jumpBlock_d_sq (t : ℝ) :
    ((1 + t ^ 2) ^ (-(-0.49 : ℝ) / 2)) ^ 2 = (1 + t ^ 2) ^ (0.49 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

section PassiveNorms

open scoped Matrix.Norms.L2Operator

/-- `C_μ = (L − iμ)⁻¹` under `C⁻¹ = L − i`. -/
private theorem jumpBlock_passiveC {d : RespData l}
    (hCinv : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (μ : ℝ) : passiveC d.C μ =
      ((realL d).map Complex.ofReal -
        (Complex.I * (μ : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ := by
  rw [passiveC, hCinv, sub_sub, ← add_smul]
  congr 3
  push_cast
  ring

/-- `C_ω = L(L² + ω²)⁻¹ + iω(L² + ω²)⁻¹`. -/
private theorem jumpBlock_passiveC_eq {d : RespData l}
    (hCinv : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) {w : ℝ} (hw : 0 < w) :
    passiveC d.C w = (cfc (fun t => t / (t ^ 2 + w ^ 2)) (realL d)).map Complex.ofReal +
      Complex.I • (cfc (fun t => w / (t ^ 2 + w ^ 2)) (realL d)).map Complex.ofReal := by
  rw [jumpBlock_passiveC hCinv, jumpBlock_res_inv (jumpBlock_herm hL) hw]

/-- `‖C_ω𝔇^{−1/2}‖ ≤ ω^{−1/2}` and `‖𝔇^{−1/2}C_ω‖ ≤ ω^{−1/2}` for `ω ≥ 1`. -/
private theorem jumpBlock_spec_one {d : RespData l}
    (hCinv : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) {w : ℝ} (hw : 1 ≤ w) :
    ‖passiveC d.C w * (dpow (-0.49) (realL d)).map Complex.ofReal‖ ≤ (Real.sqrt w)⁻¹ ∧
      ‖(dpow (-0.49) (realL d)).map Complex.ofReal * passiveC d.C w‖ ≤ (Real.sqrt w)⁻¹ := by
  have hw0 : 0 < w := by linarith
  have hH := jumpBlock_herm hL
  set dd : ℝ → ℝ := fun t => (1 + t ^ 2) ^ (-(-0.49 : ℝ) / 2) with hdd
  have hpt : ∀ t : ℝ, (t / (t ^ 2 + w ^ 2) * dd t) ^ 2 + (w / (t ^ 2 + w ^ 2) * dd t) ^ 2 ≤
      ((Real.sqrt w)⁻¹) ^ 2 := by
    intro t
    have hp : 0 < t ^ 2 + w ^ 2 := by positivity
    have e : (t / (t ^ 2 + w ^ 2) * dd t) ^ 2 + (w / (t ^ 2 + w ^ 2) * dd t) ^ 2 =
        (1 + t ^ 2) ^ (0.49 : ℝ) / (t ^ 2 + w ^ 2) := by
      have hd2 : dd t ^ 2 = (1 + t ^ 2) ^ (0.49 : ℝ) := jumpBlock_d_sq t
      rw [← hd2]
      field_simp
    rw [e, inv_pow, Real.sq_sqrt hw0.le, div_le_iff₀ hp]
    have := jumpBlock_scalar_one hw t
    rw [inv_mul_eq_div, le_div_iff₀ hw0]
    linarith
  have hdp : dpow (-0.49) (realL d) = cfc dd (realL d) := rfl
  constructor
  · rw [jumpBlock_passiveC_eq hCinv hL hw0, hdp, jumpBlock_pair_mul,
      ← jumpBlock_cfc_mul _ _ (fun t => t / (t ^ 2 + w ^ 2) * dd t) (fun _ => rfl),
      ← jumpBlock_cfc_mul _ _ (fun t => w / (t ^ 2 + w ^ 2) * dd t) (fun _ => rfl)]
    exact lateSmoothSteps_norm_le (by positivity) (jumpBlock_spec_op hH _ _ fun k => hpt _)
  · rw [jumpBlock_passiveC_eq hCinv hL hw0, hdp, jumpBlock_mul_pair,
      ← jumpBlock_cfc_mul _ _ (fun t => t / (t ^ 2 + w ^ 2) * dd t) (fun t => by ring),
      ← jumpBlock_cfc_mul _ _ (fun t => w / (t ^ 2 + w ^ 2) * dd t) (fun t => by ring)]
    exact lateSmoothSteps_norm_le (by positivity) (jumpBlock_spec_op hH _ _ fun k => hpt _)

/-- `‖𝔇^{−1/2}C_ω𝔇^{−1/2}‖ ≤ 1` for `ω ≥ 1`. -/
private theorem jumpBlock_spec_two {d : RespData l}
    (hCinv : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) {w : ℝ} (hw : 1 ≤ w) :
    ‖(dpow (-0.49) (realL d)).map Complex.ofReal * passiveC d.C w *
      (dpow (-0.49) (realL d)).map Complex.ofReal‖ ≤ 1 := by
  have hw0 : 0 < w := by linarith
  have hH := jumpBlock_herm hL
  set dd : ℝ → ℝ := fun t => (1 + t ^ 2) ^ (-(-0.49 : ℝ) / 2) with hdd
  have hpt : ∀ t : ℝ, (dd t * (t / (t ^ 2 + w ^ 2)) * dd t) ^ 2 +
      (dd t * (w / (t ^ 2 + w ^ 2)) * dd t) ^ 2 ≤ 1 ^ 2 := by
    intro t
    have hp : 0 < t ^ 2 + w ^ 2 := by positivity
    have h4 : (dd t) ^ 4 = (1 + t ^ 2) ^ (0.98 : ℝ) := by
      rw [show (dd t) ^ 4 = ((dd t) ^ 2) ^ 2 by ring, jumpBlock_d_sq, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have e : (dd t * (t / (t ^ 2 + w ^ 2)) * dd t) ^ 2 +
        (dd t * (w / (t ^ 2 + w ^ 2)) * dd t) ^ 2 = (1 + t ^ 2) ^ (0.98 : ℝ) / (t ^ 2 + w ^ 2) := by
      rw [← h4]
      field_simp
    rw [e, one_pow, div_le_one hp]
    exact jumpBlock_scalar_two hw t
  have hdp : dpow (-0.49) (realL d) = cfc dd (realL d) := rfl
  rw [jumpBlock_passiveC_eq hCinv hL hw0, hdp, jumpBlock_mul_pair, jumpBlock_pair_mul,
    ← jumpBlock_cfc_mul _ _ (fun t => dd t * (t / (t ^ 2 + w ^ 2))) (fun _ => rfl),
    ← jumpBlock_cfc_mul _ _ (fun t => dd t * (w / (t ^ 2 + w ^ 2))) (fun _ => rfl),
    ← jumpBlock_cfc_mul _ _ (fun t => dd t * (t / (t ^ 2 + w ^ 2)) * dd t) (fun _ => rfl),
    ← jumpBlock_cfc_mul _ _ (fun t => dd t * (w / (t ^ 2 + w ^ 2)) * dd t) (fun _ => rfl)]
  exact lateSmoothSteps_norm_le zero_le_one (jumpBlock_spec_op hH _ _ fun k => hpt _)

end PassiveNorms

/-! ### The cell factors of the interpolation -/

/-- The scalar comparison behind the cell factors: for `t ≥ 0` and `g(t) = t^{−1/2}` (`1` at
`t = 0`), `t g(t)² ≤ 1` and `(t^{3/4})⁻¹ ≤ (g(t)^{3/4})²`. -/
private theorem jumpBlock_g_scalar {t : ℝ} (ht : 0 ≤ t) :
    t * (if t ≤ 0 then (1 : ℝ) else t ^ (-(1 / 2 : ℝ))) ^ 2 ≤ 1 ∧
      (t ^ (3 / 4 : ℝ))⁻¹ ≤
        ((if t ≤ 0 then (1 : ℝ) else t ^ (-(1 / 2 : ℝ))) ^ (3 / 4 : ℝ)) ^ 2 := by
  split_ifs with h
  · have : t = 0 := le_antisymm h ht
    subst this
    simp
  · push Not at h
    constructor
    · rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
      rw [show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
        mul_inv_cancel₀ h.ne']
    · rw [← Real.rpow_mul ht, ← Real.rpow_natCast, ← Real.rpow_mul ht, ← Real.rpow_neg ht]
      norm_num

/-- The cell factor of the cell `i`: a positive definite `A` with `‖𝔇^{1/2}π_iA‖ ≤ 1` and
`Z_i⁺ ⪯ (A^{3/4})²`, so that the interpolation at `θ = 3/4` reaches `Z_i^{1/2}`. -/
private theorem jumpBlock_cellA {d : RespData l} (hL : (realL d).IsSymm) {κ : Type*}
    (cell : Site l → κ) (i : κ) :
    ∃ A : Matrix (Site l) (Site l) ℝ, A.PosDef ∧
      (∀ v : Site l → ℝ, ∑ x, ((dpow 0.49 (realL d) * cellProj cell i * A) *ᵥ v) x ^ 2 ≤
        ∑ x, v x ^ 2) ∧
      ∀ u : Site l → ℝ, u ⬝ᵥ (cfc (fun t : ℝ => t⁻¹) (cellZ d cell i) *ᵥ u) ≤
        ∑ x, (cfc (fun t : ℝ => t ^ (3 / 4 : ℝ)) A *ᵥ u) x ^ 2 := by
  set L := realL d with hLdef
  set D := dpow 0.98 L with hD
  set Di := cellBlock cell i D with hDidef
  have hLH := jumpBlock_herm hL
  have hDsymm : Dᵀ = D := jumpBlock_cfc_symm _ _
  have hPs := jumpBlock_proj_symm cell i
  have hDi : Diᵀ = Di := by
    rw [hDidef, jumpBlock_cellBlock_eq, transpose_mul, transpose_mul, hPs, hDsymm,
      Matrix.mul_assoc]
  have hH := jumpBlock_herm hDi
  set U := (hH.eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) with hU
  set lam := hH.eigenvalues with hlam
  -- the form of `𝔇_i` is the form of `𝔇` at `π_iu`
  have hform : ∀ u : Site l → ℝ, u ⬝ᵥ (Di *ᵥ u) = (cellProj cell i *ᵥ u) ⬝ᵥ
      (D *ᵥ (cellProj cell i *ᵥ u)) := by
    intro u
    rw [hDidef, jumpBlock_cellBlock_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u,
      ← mulVec_transpose, hPs]
  have hpsd : ∀ u : Site l → ℝ, 0 ≤ u ⬝ᵥ (Di *ᵥ u) := fun u => by
    rw [hform]; exact jumpBlock_dpow_nonneg hLH _ _
  have hlam0 : ∀ k, 0 ≤ lam k := jumpBlock_eig_nonneg hH hpsd
  set g : ℝ → ℝ := fun t => if t ≤ 0 then 1 else t ^ (-(1 / 2 : ℝ)) with hg
  have hgpos : ∀ t, 0 < g t := fun t => by
    simp only [hg]
    split_ifs with h
    · exact one_pos
    · exact Real.rpow_pos_of_pos (lt_of_not_ge h) _
  set A := cfc g Di with hA
  refine ⟨A, jumpBlock_cfc_posDef hH (fun k => hgpos _), fun v => ?_, fun u => ?_⟩
  · -- `Σ(𝔇^{1/2}π_iAv)² = ⟨Av, 𝔇_iAv⟩ = Σ λg(λ)²α² ≤ Σα²`
    have hS : (dpow 0.49 L)ᵀ * dpow 0.49 L = D := by
      rw [show (dpow 0.49 L)ᵀ = dpow 0.49 L from jumpBlock_cfc_symm _ _]
      exact jumpBlock_dpow_sq L
    have e1 : ∑ x, ((dpow 0.49 L * cellProj cell i * A) *ᵥ v) x ^ 2 =
        (A *ᵥ v) ⬝ᵥ (Di *ᵥ (A *ᵥ v)) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, jumpBlock_sumsq, hS, hform]
      simp only [mulVec_mulVec]
    have hDi_cfc : Di = cfc (fun t : ℝ => t) Di := (cfc_id' ℝ Di hH).symm
    have e2 : Uᵀ *ᵥ (A *ᵥ v) = fun k => g (lam k) * (Uᵀ *ᵥ v) k := by
      rw [hA, jumpBlock_cfc_mulVec hH, mulVec_mulVec, jumpBlock_tU hH, one_mulVec]
    rw [e1]
    conv_lhs => rw [hDi_cfc]
    rw [jumpBlock_cfc_quad hH, ← hU, ← hlam, e2, ← jumpBlock_sumsq_coord hH v]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := (jumpBlock_g_scalar (hlam0 k)).1
    have e3 : lam k * (g (lam k) * (Uᵀ *ᵥ v) k) ^ 2 =
        (lam k * g (lam k) ^ 2) * (Uᵀ *ᵥ v) k ^ 2 := by ring
    rw [e3]
    calc (lam k * g (lam k) ^ 2) * (Uᵀ *ᵥ v) k ^ 2 ≤ 1 * (Uᵀ *ᵥ v) k ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = _ := one_mul _
  · -- `⟨u, Z_i⁺u⟩ = Σ(λ^{3/4})⁻¹α² ≤ Σ(g(λ)^{3/4})²α² = Σ(A^{3/4}u)²`
    have eZ : cfc (fun t : ℝ => t⁻¹) (cellZ d cell i) =
        cfc (fun t : ℝ => (t ^ (3 / 4 : ℝ))⁻¹) Di := by
      unfold cellZ
      exact (cfc_comp (fun t : ℝ => t⁻¹) (fun t : ℝ => t ^ (3 / 4 : ℝ)) Di
        (hg := ((Di.finite_real_spectrum).image _).continuousOn _)
        (hf := jumpBlock_cont _ _)).symm
    have eQ : cfc (fun t : ℝ => t ^ (3 / 4 : ℝ)) A = cfc (fun t : ℝ => g t ^ (3 / 4 : ℝ)) Di :=
      (cfc_comp (fun t : ℝ => t ^ (3 / 4 : ℝ)) g Di
        (hg := ((Di.finite_real_spectrum).image _).continuousOn _)
        (hf := jumpBlock_cont _ _)).symm
    rw [eZ, eQ, jumpBlock_cfc_quad hH, jumpBlock_cfc_sumsq hH]
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_right (jumpBlock_g_scalar (hlam0 k)).2 (sq_nonneg _)

/-! ### The incoming block bound -/

section EndZero

open scoped Matrix.Norms.L2Operator

/-- The incoming block bound: `‖π_iωC_ωπ_j‖ ≤ Ce^{a_*C_c^b}e^{−a_*r_ij^b}`, from the first line
of (14.3) for the distance to a site of the cell `j`. -/
private theorem jumpBlock_end0 {d : RespData l} {aS bS R C Cc : ℝ} {κ : Type*}
    {cell : Site l → κ} (hC : 0 < C) (haS : 0 ≤ aS) (hbS : 0 < bS) (hR : 1 ≤ R) (hCc : 0 < Cc)
    (hSF : SpatialFirst d distFam aS bS R C) (hG : CellGeom d cell Cc) {w : ℝ} (hw : 1 ≤ w)
    (i j : κ) :
    ‖(cellProj cell i).map Complex.ofReal * ((w : ℂ) • passiveC d.C w) *
      (cellProj cell j).map Complex.ofReal‖ ≤
      C * Real.exp (aS * Cc ^ bS) * Real.exp (-(aS * cellR d R cell i j ^ bS)) := by
  classical
  have hR0 : 0 < R := by linarith
  by_cases hj : ∃ x₀, cell x₀ = j
  swap
  · push Not at hj
    rw [jumpBlock_projC_zero cell hj, Matrix.mul_zero, norm_zero]
    positivity
  obtain ⟨x₀, rfl⟩ := hj
  set F : Site l → ℝ := fun z => (torusDist x₀ z : ℝ) with hF
  have hFm : F ∈ (distFam : Set (Site l → ℝ)) := ⟨x₀, rfl⟩
  have hop := hSF.2 w hw F hFm 1 (Or.inl rfl)
  set Wp := expWeight d aS bS R 1 F with hWp
  set Wm := expWeight d aS bS R (-1) F with hWm
  set X := (w : ℂ) • passiveC d.C w with hX
  set Pi := (cellProj cell i).map Complex.ofReal with hPi
  set Pj := (cellProj cell (cell x₀)).map Complex.ofReal with hPj
  have hs : ∀ x, F x * Real.sqrt d.h / R = rDist d R x₀ x := fun x => by
    simp [hF, rDist, RespData.rho]
  have hmp : Wm * Wp = 1 := by
    rw [hWm, hWp, expWeight, expWeight, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have e : Pi * X * Pj = (Pi * Wm) * (Wp * X * Wm) * (Wp * Pj) := by
    calc Pi * X * Pj = Pi * (Wm * Wp) * X * (Wm * Wp) * Pj := by
          rw [hmp, Matrix.mul_one, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have h1 : ‖Pi * Wm‖ ≤ Real.exp (-(aS * cellR d R cell i (cell x₀) ^ bS)) := by
    rw [hPi, jumpBlock_projC, hWm, expWeight, diagonal_mul_diagonal]
    refine jumpBlock_norm_diag (Real.exp_pos _).le fun x => ?_
    split_ifs with hx
    · rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp,
        hs x]
      have hle : cellR d R cell i (cell x₀) ≤ rDist d R x₀ x := by
        rw [jumpBlock_rDist_comm]
        exact jumpBlock_cellR_le d hR0 cell hx rfl
      have := Real.rpow_le_rpow (jumpBlock_cellR_nonneg d hR0 cell _ _) hle hbS.le
      nlinarith
    · simp only [zero_mul, norm_zero]
      exact (Real.exp_pos _).le
  have h2 : ‖Wp * Pj‖ ≤ Real.exp (aS * Cc ^ bS) := by
    rw [hPj, jumpBlock_projC, hWp, expWeight, diagonal_mul_diagonal]
    refine jumpBlock_norm_diag (Real.exp_pos _).le fun x => ?_
    split_ifs with hx
    · rw [mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp,
        hs x]
      have hle : rDist d R x₀ x ≤ Cc := jumpBlock_cell_diam hG hCc hR hx.symm
      have := Real.rpow_le_rpow (jumpBlock_rDist_nonneg d hR0 _ _) hle hbS.le
      nlinarith
    · simp only [mul_zero, norm_zero]
      exact (Real.exp_pos _).le
  have h3 : ‖Wp * X * Wm‖ ≤ C := lateSmoothSteps_norm_le hC.le hop
  rw [e]
  calc ‖Pi * Wm * (Wp * X * Wm) * (Wp * Pj)‖
      ≤ ‖Pi * Wm‖ * ‖Wp * X * Wm‖ * ‖Wp * Pj‖ :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ Real.exp (-(aS * cellR d R cell i (cell x₀) ^ bS)) * C * Real.exp (aS * Cc ^ bS) := by
        gcongr
    _ = _ := by ring

end EndZero

/-! ### The four blocks of one pair of cells -/

section Blocks

open scoped Matrix.Norms.L2Operator

/-- `cfc(t ↦ t^θ)(1) = 1`. -/
private theorem jumpBlock_cfc_one_pow (θ : ℝ) :
    cfc (fun t : ℝ => t ^ θ) (1 : Matrix (Site l) (Site l) ℝ) = 1 := by
  simp

/-- The interpolated bounds at `θ = 3/4` for one pair of cells: from `‖π_iωC_ωπ_j‖ ≤ K` and the
cell factors `A_i, A_j`, the blocks `√ωπ_iC_ωπ_jA_j^{3/4}`, `√ωA_i^{3/4}π_iC_ωπ_j` and
`A_i^{3/4}π_iC_ωπ_jA_j^{3/4}` have norm at most `K^{1/4}`. -/
private theorem jumpBlock_interp {d : RespData l} {κ : Type*} {cell : Site l → κ}
    (hCinv : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) {w : ℝ} (hw : 1 ≤ w) {i j : κ}
    {Ai Aj : Matrix (Site l) (Site l) ℝ} (hAi : Ai.PosDef) (hAj : Aj.PosDef)
    (hGi : ∀ v : Site l → ℝ, ∑ x, ((dpow 0.49 (realL d) * cellProj cell i * Ai) *ᵥ v) x ^ 2 ≤
      ∑ x, v x ^ 2)
    (hGj : ∀ v : Site l → ℝ, ∑ x, ((dpow 0.49 (realL d) * cellProj cell j * Aj) *ᵥ v) x ^ 2 ≤
      ∑ x, v x ^ 2) {K : ℝ} (hK : 0 ≤ K)
    (h0 : ‖(cellProj cell i).map Complex.ofReal * ((w : ℂ) • passiveC d.C w) *
      (cellProj cell j).map Complex.ofReal‖ ≤ K) :
    ‖((Real.sqrt w : ℝ) : ℂ) • ((cellProj cell i).map Complex.ofReal * passiveC d.C w *
        (cellProj cell j).map Complex.ofReal) *
        (cfc (fun t : ℝ => t ^ (3 / 4 : ℝ)) Aj).map Complex.ofReal‖ ≤ K ^ (1 / 4 : ℝ) ∧
      ‖(cfc (fun t : ℝ => t ^ (3 / 4 : ℝ)) Ai).map Complex.ofReal *
        (((Real.sqrt w : ℝ) : ℂ) • ((cellProj cell i).map Complex.ofReal * passiveC d.C w *
          (cellProj cell j).map Complex.ofReal))‖ ≤ K ^ (1 / 4 : ℝ) ∧
      ‖(cfc (fun t : ℝ => t ^ (3 / 4 : ℝ)) Ai).map Complex.ofReal *
        ((cellProj cell i).map Complex.ofReal * passiveC d.C w *
          (cellProj cell j).map Complex.ofReal) *
        (cfc (fun t : ℝ => t ^ (3 / 4 : ℝ)) Aj).map Complex.ofReal‖ ≤ K ^ (1 / 4 : ℝ) := by
  have hw0 : 0 < w := by linarith
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.2 hw0
  have hLH := jumpBlock_herm hL
  set L := realL d with hLdef
  set Pi := (cellProj cell i).map Complex.ofReal with hPi
  set Pj := (cellProj cell j).map Complex.ofReal with hPj
  set Cw := passiveC d.C w with hCw
  set X := Pi * Cw * Pj with hX
  set Dm := (dpow (-0.49) L).map Complex.ofReal with hDm
  set Gi := dpow 0.49 L * cellProj cell i * Ai with hGidef
  set Gj := dpow 0.49 L * cellProj cell j * Aj with hGjdef
  have hAis : Aiᵀ = Ai := hAi.1
  have hAjs : Ajᵀ = Aj := hAj.1
  -- the factor norms
  have nGi : ‖Gi.map Complex.ofReal‖ ≤ 1 :=
    jumpBlock_norm_real zero_le_one fun v => by rw [one_pow, one_mul]; exact hGi v
  have nGj : ‖Gj.map Complex.ofReal‖ ≤ 1 :=
    jumpBlock_norm_real zero_le_one fun v => by rw [one_pow, one_mul]; exact hGj v
  have nGit : ‖Giᵀ.map Complex.ofReal‖ ≤ 1 := by
    rw [← jumpBlock_conjT_real, l2_opNorm_conjTranspose]; exact nGi
  have hinv : dpow (-0.49) L * dpow 0.49 L = 1 := jumpBlock_dpow_inv hLH
  have hinv' : dpow 0.49 L * dpow (-0.49) L = 1 := mul_eq_one_comm.1 hinv
  -- the factorizations through `𝔇^{∓1/2}`
  have fj : Pj * Aj.map Complex.ofReal = Dm * Gj.map Complex.ofReal := by
    rw [hPj, hDm, hGjdef, ← jumpBlock_map_mul, ← jumpBlock_map_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have fi : Ai.map Complex.ofReal * Pi = Giᵀ.map Complex.ofReal * Dm := by
    rw [hPi, hDm, hGidef, ← jumpBlock_map_mul, ← jumpBlock_map_mul, transpose_mul, transpose_mul,
      hAis, jumpBlock_proj_symm, show (dpow 0.49 L)ᵀ = dpow 0.49 L from jumpBlock_cfc_symm _ _,
      Matrix.mul_assoc, Matrix.mul_assoc, hinv', Matrix.mul_one]
  obtain ⟨s1, s2⟩ := jumpBlock_spec_one hCinv hL hw
  have s3 := jumpBlock_spec_two hCinv hL hw
  have nPi : ‖Pi‖ ≤ 1 := jumpBlock_projC_norm cell i
  have nPj : ‖Pj‖ ≤ 1 := jumpBlock_projC_norm cell j
  -- the endpoints
  have hX0 : ‖X‖ ≤ K / w := by
    rw [le_div_iff₀ hw0]
    have e : Pi * ((w : ℂ) • Cw) * Pj = (w : ℂ) • X := by
      rw [hX, Matrix.mul_smul, Matrix.smul_mul]
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg hw0.le] at h0
    linarith
  have hKw : K / w ≤ K := div_le_self hK hw
  have hsX : ‖((Real.sqrt w : ℝ) : ℂ) • X‖ ≤ K := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hsw.le]
    have : Real.sqrt w * (K / w) ≤ K := by
      rw [mul_div_assoc', div_le_iff₀ hw0]
      have h1 : Real.sqrt w ≤ w := by
        rw [Real.sqrt_le_left hw0.le]; nlinarith
      nlinarith
    exact (mul_le_mul_of_nonneg_left hX0 hsw.le).trans this
  have hX0' : ‖X‖ ≤ K := hX0.trans hKw
  have e1 : ‖X * Aj.map Complex.ofReal‖ ≤ (Real.sqrt w)⁻¹ := by
    have e : X * Aj.map Complex.ofReal = Pi * (Cw * Dm) * Gj.map Complex.ofReal := by
      rw [hX, Matrix.mul_assoc, fj]; simp only [Matrix.mul_assoc]
    rw [e]
    calc _ ≤ ‖Pi‖ * ‖Cw * Dm‖ * ‖Gj.map Complex.ofReal‖ :=
          (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
            (norm_nonneg _))
      _ ≤ 1 * (Real.sqrt w)⁻¹ * 1 := by gcongr
      _ = _ := by ring
  have e2 : ‖Ai.map Complex.ofReal * X‖ ≤ (Real.sqrt w)⁻¹ := by
    have e : Ai.map Complex.ofReal * X = Giᵀ.map Complex.ofReal * (Dm * Cw) * Pj := by
      rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, fi]; simp only [Matrix.mul_assoc]
    rw [e]
    calc _ ≤ ‖Giᵀ.map Complex.ofReal‖ * ‖Dm * Cw‖ * ‖Pj‖ :=
          (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
            (norm_nonneg _))
      _ ≤ 1 * (Real.sqrt w)⁻¹ * 1 := by gcongr
      _ = _ := by ring
  have e3 : ‖Ai.map Complex.ofReal * X * Aj.map Complex.ofReal‖ ≤ 1 := by
    have e : Ai.map Complex.ofReal * X * Aj.map Complex.ofReal =
        Giᵀ.map Complex.ofReal * (Dm * Cw * Dm) * Gj.map Complex.ofReal := by
      rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, fi, Matrix.mul_assoc _ Pj, fj]
      simp only [Matrix.mul_assoc]
    rw [e]
    calc _ ≤ ‖Giᵀ.map Complex.ofReal‖ * ‖Dm * Cw * Dm‖ * ‖Gj.map Complex.ofReal‖ :=
          (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
            (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  have hsX1 : ‖((Real.sqrt w : ℝ) : ℂ) • X * Aj.map Complex.ofReal‖ ≤ 1 := by
    rw [Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hsw.le]
    calc Real.sqrt w * ‖X * Aj.map Complex.ofReal‖ ≤ Real.sqrt w * (Real.sqrt w)⁻¹ :=
          mul_le_mul_of_nonneg_left e1 hsw.le
      _ = 1 := mul_inv_cancel₀ hsw.ne'
  have hsX2 : ‖Ai.map Complex.ofReal * (((Real.sqrt w : ℝ) : ℂ) • X)‖ ≤ 1 := by
    rw [Matrix.mul_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hsw.le]
    calc Real.sqrt w * ‖Ai.map Complex.ofReal * X‖ ≤ Real.sqrt w * (Real.sqrt w)⁻¹ :=
          mul_le_mul_of_nonneg_left e2 hsw.le
      _ = 1 := mul_inv_cancel₀ hsw.ne'
  have hθ : (0 : ℝ) ≤ 3 / 4 ∧ (3 / 4 : ℝ) ≤ 1 := by norm_num
  have hpow : ∀ M : ℝ, 0 ≤ M → M ^ (1 - 3 / 4 : ℝ) * (1 : ℝ) ^ (3 / 4 : ℝ) = M ^ (1 / 4 : ℝ) :=
    fun M _ => by rw [Real.one_rpow, mul_one]; norm_num
  have hm1 : (1 : Matrix (Site l) (Site l) ℝ).map Complex.ofReal = 1 :=
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  have hsX1' : ‖(1 : Matrix (Site l) (Site l) ℝ).map Complex.ofReal *
      (((Real.sqrt w : ℝ) : ℂ) • X) * Aj.map Complex.ofReal‖ ≤ 1 := by
    rw [hm1, Matrix.one_mul]; exact hsX1
  have hsX2' : ‖Ai.map Complex.ofReal * (((Real.sqrt w : ℝ) : ℂ) • X) *
      (1 : Matrix (Site l) (Site l) ℝ).map Complex.ofReal‖ ≤ 1 := by
    rw [hm1, Matrix.mul_one]; exact hsX2
  have hop1 := hOp_twoSided 1 Aj PosDef.one hAj (((Real.sqrt w : ℝ) : ℂ) • X) (3 / 4) K 1 hθ hK
    zero_le_one ((lateSmoothSteps_opNormLe_iff hK).2 hsX)
    ((lateSmoothSteps_opNormLe_iff zero_le_one).2 hsX1')
  have hop2 := hOp_twoSided Ai 1 hAi PosDef.one (((Real.sqrt w : ℝ) : ℂ) • X) (3 / 4) K 1 hθ hK
    zero_le_one ((lateSmoothSteps_opNormLe_iff hK).2 hsX)
    ((lateSmoothSteps_opNormLe_iff zero_le_one).2 hsX2')
  have hop3 := hOp_twoSided Ai Aj hAi hAj X (3 / 4) K 1 hθ hK zero_le_one
    ((lateSmoothSteps_opNormLe_iff hK).2 hX0') ((lateSmoothSteps_opNormLe_iff zero_le_one).2 e3)
  rw [jumpBlock_cfc_one_pow, hm1, Matrix.one_mul, hpow K hK] at hop1
  rw [jumpBlock_cfc_one_pow, hm1, Matrix.mul_one, hpow K hK] at hop2
  rw [hpow K hK] at hop3
  have hK4 : 0 ≤ K ^ (1 / 4 : ℝ) := Real.rpow_nonneg hK _
  exact ⟨lateSmoothSteps_norm_le hK4 hop1, lateSmoothSteps_norm_le hK4 hop2,
    lateSmoothSteps_norm_le hK4 hop3⟩

end Blocks

/-! ### The block bound -/

section Assemble

open scoped Matrix.Norms.L2Operator

/-- Blocks with `‖π_iMπ_j‖ ≤ Ke^{−a_*r_ij^b/4}` give
`‖M‖_𝔅 ≤ KC_c(1 + C_c)²R²Σ_n(n + 2)²e^{−a_*n^b/8}`. -/
private theorem jumpBlock_blockLe_of_decay {d : RespData l} {κ : Type*} {cell : Site l → κ}
    {aS bS Cc R K : ℝ} (haS : 0 < aS) (hbS : 0 < bS) (hG : CellGeom d cell Cc) (hCc : 0 < Cc)
    (hR : 1 ≤ R) (hh : 0 < d.h) (hK : 0 ≤ K) (M : Matrix (Site l) (Site l) ℂ)
    (hM : ∀ i j, ‖(cellProj cell i).map Complex.ofReal * M * (cellProj cell j).map Complex.ofReal‖
      ≤ K * Real.exp (-(aS * cellR d R cell i j ^ bS / 4))) :
    BlockLe d R aS bS cell M (K * (Cc * (1 + Cc) ^ 2 * R ^ 2 *
      ∑' n : ℕ, ((n : ℝ) + 2) ^ 2 * Real.exp (-(aS / 8 * (n : ℝ) ^ bS)))) := by
  classical
  have hS : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 2) ^ 2 * Real.exp (-(aS / 8 * (n : ℝ) ^ bS)) :=
    tsum_nonneg fun n => by positivity
  have hRHS : 0 ≤ K * (Cc * (1 + Cc) ^ 2 * R ^ 2 *
      ∑' n : ℕ, ((n : ℝ) + 2) ^ 2 * Real.exp (-(aS / 8 * (n : ℝ) ^ bS))) := by positivity
  have key : ∀ i j, Real.exp (aS * cellR d R cell i j ^ bS / 8) *
      ‖(cellProj cell i).map Complex.ofReal * M * (cellProj cell j).map Complex.ofReal‖ ≤
      K * Real.exp (-(aS / 8 * cellR d R cell i j ^ bS)) := by
    intro i j
    calc _ ≤ Real.exp (aS * cellR d R cell i j ^ bS / 8) *
          (K * Real.exp (-(aS * cellR d R cell i j ^ bS / 4))) :=
          mul_le_mul_of_nonneg_left (hM i j) (Real.exp_pos _).le
      _ = K * Real.exp (-(aS / 8 * cellR d R cell i j ^ bS)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
  simp only [BlockLe, lateSmoothSteps_opNorm_eq]
  constructor
  · intro i
    by_cases hi : ∃ x₀, cell x₀ = i
    · obtain ⟨x₀, rfl⟩ := hi
      calc _ ≤ ∑ j ∈ Finset.univ.image cell,
            K * Real.exp (-(aS / 8 * cellR d R cell (cell x₀) j ^ bS)) :=
            Finset.sum_le_sum fun j _ => key _ _
        _ = K * ∑ j ∈ Finset.univ.image cell,
            Real.exp (-(aS / 8 * cellR d R cell (cell x₀) j ^ bS)) := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (jumpBlock_rowsum (by positivity) hbS hG hCc hR hh x₀) hK
    · push Not at hi
      rw [jumpBlock_projC_zero cell hi]
      simpa using hRHS
  · intro j
    by_cases hj : ∃ z₀, cell z₀ = j
    · obtain ⟨z₀, rfl⟩ := hj
      calc _ ≤ ∑ i ∈ Finset.univ.image cell,
            K * Real.exp (-(aS / 8 * cellR d R cell (cell z₀) i ^ bS)) :=
            Finset.sum_le_sum fun i _ => by
              rw [jumpBlock_cellR_comm d R cell (cell z₀) i]; exact key _ _
        _ = K * ∑ i ∈ Finset.univ.image cell,
            Real.exp (-(aS / 8 * cellR d R cell (cell z₀) i ^ bS)) := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (jumpBlock_rowsum (by positivity) hbS hG hCc hR hh z₀) hK
    · push Not at hj
      rw [jumpBlock_projC_zero cell hj]
      simpa using hRHS

/-- `BlockLe` is monotone in the bound. -/
private theorem jumpBlock_blockLe_mono {d : RespData l} {κ : Type*} {cell : Site l → κ}
    {R aS bS : ℝ} {M : Matrix (Site l) (Site l) ℂ} {s s' : ℝ} (h : BlockLe d R aS bS cell M s)
    (hs : s ≤ s') : BlockLe d R aS bS cell M s' :=
  ⟨fun i => (h.1 i).trans hs, fun j => (h.2 j).trans hs⟩

/-- `Jπ_j = π_jJπ_j` for a block diagonal `J`. -/
private theorem jumpBlock_leg_blk {κ : Type*} {cell : Site l → κ} {J : Matrix (Site l) (Site l) ℝ}
    (hJ : ∀ x z, cell x ≠ cell z → J x z = 0) (j : κ) :
    J * cellProj cell j = cellProj cell j * (J * cellProj cell j) := by
  classical
  ext x z
  rw [jumpBlock_proj_mul_apply, jumpBlock_mul_proj_apply]
  by_cases hz : cell z = j
  · by_cases hx : cell x = j
    · simp [hx, hz]
    · simp only [hz, ite_true, hx, ite_false]
      exact hJ x z (by rw [hz]; exact hx)
  · simp [hz]

/-- `π_iJᵀ = (Jπ_i)ᵀπ_i` for a block diagonal `J`. -/
private theorem jumpBlock_leg_blkT {κ : Type*} {cell : Site l → κ}
    {J : Matrix (Site l) (Site l) ℝ} (hJ : ∀ x z, cell x ≠ cell z → J x z = 0) (i : κ) :
    cellProj cell i * Jᵀ = (J * cellProj cell i)ᵀ * cellProj cell i := by
  have h := congrArg Matrix.transpose (jumpBlock_leg_blk hJ i)
  rw [transpose_mul, transpose_mul, jumpBlock_proj_symm] at h
  rw [← h]

/-- The four blocks of one pair of cells: each of `π_i√ωC_ωJ_*π_j`, `π_iωC_ωπ_j`,
`π_i√ωJ_*ᵀC_ωπ_j` and `π_iJ_*ᵀC_ωJ_*π_j` has norm at most
`(K₀ + K₀^{1/4})e^{−a_*r_ij^b/4}` with `K₀ = Ce^{a_*C_c^b}`. -/
private theorem jumpBlock_pair {d : RespData l} {aS bS R C Cc K0 : ℝ} {κ : Type*}
    {cell : Site l → κ} {J : Matrix (Site l) (Site l) ℝ} (hC : 0 < C) (haS : 0 ≤ aS)
    (hbS : 0 < bS) (hR : 1 ≤ R) (hCc : 0 < Cc) (hK0 : K0 = C * Real.exp (aS * Cc ^ bS))
    (hCinv : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (hSF : SpatialFirst d distFam aS bS R C) (hG : CellGeom d cell Cc)
    (hJ : ∀ x z, cell x ≠ cell z → J x z = 0)
    (hleg : ∀ i, ∀ u : Site l → ℝ, ∑ x, ((J * cellProj cell i)ᵀ *ᵥ u) x ^ 2 ≤
      u ⬝ᵥ (cfc (fun t : ℝ => t⁻¹) (cellZ d cell i) *ᵥ u)) {w : ℝ} (hw : 1 ≤ w) (i j : κ) :
    ‖(cellProj cell i).map Complex.ofReal *
        (((Real.sqrt w : ℝ) : ℂ) • (passiveC d.C w * J.map Complex.ofReal)) *
        (cellProj cell j).map Complex.ofReal‖ ≤
        (K0 + K0 ^ (1 / 4 : ℝ)) * Real.exp (-(aS * cellR d R cell i j ^ bS / 4)) ∧
      ‖(cellProj cell i).map Complex.ofReal * ((w : ℂ) • passiveC d.C w) *
        (cellProj cell j).map Complex.ofReal‖ ≤
        (K0 + K0 ^ (1 / 4 : ℝ)) * Real.exp (-(aS * cellR d R cell i j ^ bS / 4)) ∧
      ‖(cellProj cell i).map Complex.ofReal *
        (((Real.sqrt w : ℝ) : ℂ) • (Jᵀ.map Complex.ofReal * passiveC d.C w)) *
        (cellProj cell j).map Complex.ofReal‖ ≤
        (K0 + K0 ^ (1 / 4 : ℝ)) * Real.exp (-(aS * cellR d R cell i j ^ bS / 4)) ∧
      ‖(cellProj cell i).map Complex.ofReal *
        (Jᵀ.map Complex.ofReal * passiveC d.C w * J.map Complex.ofReal) *
        (cellProj cell j).map Complex.ofReal‖ ≤
        (K0 + K0 ^ (1 / 4 : ℝ)) * Real.exp (-(aS * cellR d R cell i j ^ bS / 4)) := by
  have hR0 : 0 < R := by linarith
  set r := cellR d R cell i j with hr
  have hr0 : 0 ≤ r := jumpBlock_cellR_nonneg d hR0 cell i j
  have hx : 0 ≤ aS * r ^ bS := mul_nonneg haS (Real.rpow_nonneg hr0 _)
  have hK00 : 0 ≤ K0 := by rw [hK0]; positivity
  set K := K0 * Real.exp (-(aS * r ^ bS)) with hK
  have hK1 : 0 ≤ K := by positivity
  have h0 : ‖(cellProj cell i).map Complex.ofReal * ((w : ℂ) • passiveC d.C w) *
      (cellProj cell j).map Complex.ofReal‖ ≤ K := by
    rw [hK, hK0]; exact jumpBlock_end0 hC haS hbS hR hCc hSF hG hw i j
  have hB1 : K ≤ (K0 + K0 ^ (1 / 4 : ℝ)) * Real.exp (-(aS * r ^ bS / 4)) := by
    have : Real.exp (-(aS * r ^ bS)) ≤ Real.exp (-(aS * r ^ bS / 4)) :=
      Real.exp_le_exp.2 (by linarith)
    have h4 : 0 ≤ K0 ^ (1 / 4 : ℝ) := Real.rpow_nonneg hK00 _
    calc K ≤ K0 * Real.exp (-(aS * r ^ bS / 4)) := mul_le_mul_of_nonneg_left this hK00
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hB2 : K ^ (1 / 4 : ℝ) ≤ (K0 + K0 ^ (1 / 4 : ℝ)) * Real.exp (-(aS * r ^ bS / 4)) := by
    have e : K ^ (1 / 4 : ℝ) = K0 ^ (1 / 4 : ℝ) * Real.exp (-(aS * r ^ bS / 4)) := by
      rw [hK, Real.mul_rpow hK00 (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  obtain ⟨Ai, hAi, hGi, hZi⟩ := jumpBlock_cellA hL cell i
  obtain ⟨Aj, hAj, hGj, hZj⟩ := jumpBlock_cellA hL cell j
  obtain ⟨n1, n2, n3⟩ := jumpBlock_interp hCinv hL hw hAi hAj hGi hGj hK1 h0
  set Qi := cfc (fun t : ℝ => t ^ (3 / 4 : ℝ)) Ai with hQi
  set Qj := cfc (fun t : ℝ => t ^ (3 / 4 : ℝ)) Aj with hQj
  have hQis : Qiᵀ = Qi := jumpBlock_cfc_symm _ _
  have hQjs : Qjᵀ = Qj := jumpBlock_cfc_symm _ _
  have hli : ∀ u : Site l → ℝ, ∑ x, ((J * cellProj cell i)ᵀ *ᵥ u) x ^ 2 ≤ ∑ x, (Qi *ᵥ u) x ^ 2 :=
    fun u => (hleg i u).trans (hZi u)
  have hlj : ∀ u : Site l → ℝ, ∑ x, ((J * cellProj cell j)ᵀ *ᵥ u) x ^ 2 ≤ ∑ x, (Qj *ᵥ u) x ^ 2 :=
    fun u => (hleg j u).trans (hZj u)
  set Pi := (cellProj cell i).map Complex.ofReal with hPi
  set Pj := (cellProj cell j).map Complex.ofReal with hPj
  set Cw := passiveC d.C w with hCw
  set sw : ℂ := ((Real.sqrt w : ℝ) : ℂ) with hsw
  -- the legs through the cells
  have eR : J.map Complex.ofReal * Pj = Pj * (J * cellProj cell j).map Complex.ofReal := by
    rw [hPj, ← jumpBlock_map_mul, ← jumpBlock_map_mul, ← jumpBlock_leg_blk hJ j]
  have eL : Pi * Jᵀ.map Complex.ofReal = (J * cellProj cell i)ᵀ.map Complex.ofReal * Pi := by
    rw [hPi, ← jumpBlock_map_mul, ← jumpBlock_map_mul, jumpBlock_leg_blkT hJ i]
  refine ⟨?_, h0.trans hB1, ?_, ?_⟩
  · have e : Pi * (sw • (Cw * J.map Complex.ofReal)) * Pj =
        sw • (Pi * Cw * Pj) * (J * cellProj cell j).map Complex.ofReal := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc Pi,
        Matrix.mul_assoc Cw, eR]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact ((jumpBlock_leg_right hQjs hlj _).trans n1).trans hB2
  · have e : Pi * (sw • (Jᵀ.map Complex.ofReal * Cw)) * Pj =
        (J * cellProj cell i)ᵀ.map Complex.ofReal * (sw • (Pi * Cw * Pj)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc Pi, eL]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact ((jumpBlock_leg_left hli _).trans n2).trans hB2
  · have e : Pi * (Jᵀ.map Complex.ofReal * Cw * J.map Complex.ofReal) * Pj =
        (J * cellProj cell i)ᵀ.map Complex.ofReal *
          (Pi * Cw * Pj * (J * cellProj cell j).map Complex.ofReal) := by
      rw [Matrix.mul_assoc _ _ Pj, Matrix.mul_assoc _ (J.map Complex.ofReal) Pj, eR,
        ← Matrix.mul_assoc Pi, ← Matrix.mul_assoc Pi, eL]
      simp only [Matrix.mul_assoc]
    rw [e]
    refine ((jumpBlock_leg_left hli _).trans ?_).trans hB2
    rw [← Matrix.mul_assoc]
    refine (jumpBlock_leg_right hQjs hlj _).trans ?_
    simpa only [Matrix.mul_assoc] using n3

end Assemble

/-- (15.15) [co:block]: the four blocks of `√ω U_ω` and `S_ω^inv` in the doubled space of
`𝒥_ω = (J_*, √ω Id)`, namely `√ωC_ωJ_*`, `ωC_ω`, `√ωJ_*ᵀC_ω` and `J_*ᵀC_ωJ_*`, have
`‖·‖_𝔅 ≤ C_eρR²` at every `ω ≥ 1`, for legs that are block diagonal with
`J_{*,i}J_{*,i}ᵀ ⪯ Z_i⁻¹`. -/
theorem jump_block (C aS bS Cc : ℝ) (hC : 0 < C) (haS : 0 < aS) (hbS : 0 < bS) (hb1 : bS < 1)
    (hCc : 0 < Cc) :
    ∃ Ce : ℝ, 0 < Ce ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (R ρ : ℝ) (κ : Type)
      (cell : Site l → κ) (J : Matrix (Site l) (Site l) ℝ), 1 ≤ R → 1 ≤ ρ → 0 < d.β → 0 < d.m →
      (∀ x, 0 < d.y x) →
      d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) →
      (realL d).IsSymm → SpatialFirst d distFam aS bS R C → CellGeom d cell Cc →
      (∀ x z, cell x ≠ cell z → J x z = 0) →
      (∀ u : Site l → ℝ, ∑ x, (Jᵀ *ᵥ u) x ^ 2 ≤ ρ * (u ⬝ᵥ (dpow (-0.98) (realL d) *ᵥ u))) →
      (∀ i, ∀ u : Site l → ℝ, ∑ x, ((J * cellProj cell i)ᵀ *ᵥ u) x ^ 2 ≤
        u ⬝ᵥ (cfc (fun t : ℝ => t⁻¹) (cellZ d cell i) *ᵥ u)) →
      ∀ w : ℝ, 1 ≤ w →
        BlockLe d R aS bS cell (((Real.sqrt w : ℝ) : ℂ) • (passiveC d.C w * J.map Complex.ofReal))
          (Ce * ρ * R ^ 2) ∧
        BlockLe d R aS bS cell ((w : ℂ) • passiveC d.C w) (Ce * ρ * R ^ 2) ∧
        BlockLe d R aS bS cell (((Real.sqrt w : ℝ) : ℂ) • (Jᵀ.map Complex.ofReal * passiveC d.C w))
          (Ce * ρ * R ^ 2) ∧
        BlockLe d R aS bS cell (Jᵀ.map Complex.ofReal * passiveC d.C w * J.map Complex.ofReal)
          (Ce * ρ * R ^ 2) := by
  have _ := hb1
  set K0 := C * Real.exp (aS * Cc ^ bS) with hK0
  set S := ∑' n : ℕ, ((n : ℝ) + 2) ^ 2 * Real.exp (-(aS / 8 * (n : ℝ) ^ bS)) with hSdef
  have hS : 0 ≤ S := tsum_nonneg fun n => by positivity
  have hK00 : 0 ≤ K0 := by positivity
  set B := K0 + K0 ^ (1 / 4 : ℝ) with hB
  have hB0 : 0 ≤ B := add_nonneg hK00 (Real.rpow_nonneg hK00 _)
  refine ⟨B * (Cc * (1 + Cc) ^ 2 * S) + 1, by positivity, ?_⟩
  intro l _ d R ρ κ cell J hR hρ hβ hm _ hCinv hL hSF hG hJ _ hleg w hw
  have hh : 0 < d.h := div_pos hβ hm
  have hfin : B * (Cc * (1 + Cc) ^ 2 * R ^ 2 * S) ≤
      (B * (Cc * (1 + Cc) ^ 2 * S) + 1) * ρ * R ^ 2 := by
    have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
    have h1 : 0 ≤ B * (Cc * (1 + Cc) ^ 2 * S) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hρ (mul_nonneg h1 hR2)]
  have hp := fun i j => jumpBlock_pair (J := J) hC haS.le hbS hR hCc hK0 hCinv hL hSF hG hJ hleg hw
    (i := i) (j := j)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    refine jumpBlock_blockLe_mono (jumpBlock_blockLe_of_decay haS hbS hG hCc hR hh hB0 _
      fun i j => ?_) hfin
  · exact (hp i j).1
  · exact (hp i j).2.1
  · exact (hp i j).2.2.1
  · exact (hp i j).2.2.2

/-! ### The continued passive resolvent -/

section Conj

open scoped Matrix.Norms.L2Operator

/-- The absorption identity: for a Hermitian `H` and a diagonal `D`,
`−Im⟨v, (H − D)v⟩ = Σ_z Im D_z|v_z|²`. -/
private theorem jumpBlock_absorb (H : Matrix (Site l) (Site l) ℂ) (hH : H.IsHermitian)
    (D : Site l → ℂ) (v : Site l → ℂ) :
    -(star v ⬝ᵥ ((H - diagonal D) *ᵥ v)).im = ∑ z, (D z).im * ‖v z‖ ^ 2 := by
  have h0 : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := hH.im_star_dotProduct_mulVec_self v
  rw [sub_mulVec, dotProduct_sub, Complex.sub_im, h0, zero_sub, neg_neg, dotProduct,
    Complex.im_sum]
  simp_rw [mulVec_diagonal]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Pi.star_apply, mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

/-- A Hermitian matrix minus a diagonal with positive imaginary parts is invertible. -/
private theorem jumpBlock_isUnit (H : Matrix (Site l) (Site l) ℂ) (hH : H.IsHermitian)
    (D : Site l → ℂ) (hD : ∀ z, 0 < (D z).im) : IsUnit (H - diagonal D).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hs := jumpBlock_absorb H hH D v
  rw [hMv, dotProduct_zero, Complex.zero_im, neg_zero] at hs
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
    mul_nonneg (hD z).le (sq_nonneg ‖v z‖)).mp hs.symm
  apply hv
  funext z
  have := hz z (Finset.mem_univ z)
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (hD z).ne'
  · simpa using h

omit [NeZero l] in
/-- The complexification of a real symmetric matrix is Hermitian. -/
private theorem jumpBlock_herm_map {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A) :
    (A.map Complex.ofReal).IsHermitian := by
  unfold IsHermitian
  rw [jumpBlock_conjT_real, hA]

/-- The pencil at width `ω` as a Hermitian part minus a diagonal:
`P − i(ω − 1)r² = (L + M) − diag(u + i + i(ω − 1)(1 + Im u))`. -/
private theorem jumpBlock_pw_eq (L M : Matrix (Site l) (Site l) ℝ) (u : Site l → ℂ) (w : ℝ) :
    CommonJump.pencil L 1 M u - (Complex.I * ((w - 1 : ℝ) : ℂ)) •
      diagonal (fun x => ((1 + (u x).im : ℝ) : ℂ)) =
      (L + M).map Complex.ofReal - diagonal (fun x => u x + Complex.I +
        Complex.I * ((w - 1 : ℝ) : ℂ) * ((1 + (u x).im : ℝ) : ℂ)) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [CommonJump.pencil]
    ring
  · simp [CommonJump.pencil, h]

/-- The pencil at width `ω` is `(L − iω) + (M − diag D)` with `D = u + i(ω − 1)Im u`. -/
private theorem jumpBlock_pw_split (L M : Matrix (Site l) (Site l) ℝ) (u : Site l → ℂ) (w : ℝ) :
    CommonJump.pencil L 1 M u - (Complex.I * ((w - 1 : ℝ) : ℂ)) •
      diagonal (fun x => ((1 + (u x).im : ℝ) : ℂ)) =
      (L.map Complex.ofReal - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)) +
        (M.map Complex.ofReal -
          diagonal (fun x => u x + Complex.I * (((w - 1) * (u x).im : ℝ) : ℂ))) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [CommonJump.pencil]
    ring
  · simp [CommonJump.pencil, h]

/-- The pencil at width `ω ≥ 1` is invertible when `1 + Im u > 0`. -/
private theorem jumpBlock_pw_isUnit {L M : Matrix (Site l) (Site l) ℝ} (hL : Lᵀ = L) (hM : Mᵀ = M)
    {u : Site l → ℂ} (hu : ∀ x, 0 < 1 + (u x).im) {w : ℝ} (hw : 0 < w) :
    IsUnit (CommonJump.pencil L 1 M u - (Complex.I * ((w - 1 : ℝ) : ℂ)) •
      diagonal (fun x => ((1 + (u x).im : ℝ) : ℂ))).det := by
  rw [jumpBlock_pw_eq]
  refine jumpBlock_isUnit _ (jumpBlock_herm_map (by rw [transpose_add, hL, hM])) _ fun x => ?_
  have h1 := mul_pos hw (hu x)
  simp
  nlinarith

/-- `L − iω` is invertible for `ω > 0`. -/
private theorem jumpBlock_aw_isUnit {L : Matrix (Site l) (Site l) ℝ} (hL : Lᵀ = L) {w : ℝ}
    (hw : 0 < w) :
    IsUnit (L.map Complex.ofReal - (Complex.I * (w : ℂ)) •
      (1 : Matrix (Site l) (Site l) ℂ)).det := by
  have e : (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
      diagonal fun _ => Complex.I * (w : ℂ) := by
    ext x z
    by_cases h : x = z
    · subst h; simp
    · simp [h]
  rw [e]
  exact jumpBlock_isUnit _ (jumpBlock_herm_map hL) _ fun _ => by simpa using hw

/-- The passive resolvent of `C⁺ = rP⁻¹r` with `r = diag √a`: `C⁺_ω = r(P − i(ω − 1)r²)⁻¹r`. -/
private theorem jumpBlock_passive_plus {P : Matrix (Site l) (Site l) ℂ} {a : Site l → ℝ}
    (ha : ∀ x, 0 < a x) (hP : IsUnit P.det) (w : ℝ)
    (hPw : IsUnit (P - (Complex.I * ((w - 1 : ℝ) : ℂ)) •
      diagonal (fun x => ((a x : ℝ) : ℂ))).det) :
    passiveC (diagonal (fun x => ((Real.sqrt (a x) : ℝ) : ℂ)) * P⁻¹ *
        diagonal (fun x => ((Real.sqrt (a x) : ℝ) : ℂ))) w =
      diagonal (fun x => ((Real.sqrt (a x) : ℝ) : ℂ)) *
        (P - (Complex.I * ((w - 1 : ℝ) : ℂ)) • diagonal (fun x => ((a x : ℝ) : ℂ)))⁻¹ *
        diagonal (fun x => ((Real.sqrt (a x) : ℝ) : ℂ)) := by
  set r := diagonal (fun x => ((Real.sqrt (a x) : ℝ) : ℂ)) with hr
  set r' := diagonal (fun x => (((Real.sqrt (a x))⁻¹ : ℝ) : ℂ)) with hr'
  set c : ℂ := Complex.I * ((w - 1 : ℝ) : ℂ) with hc
  set Pw := P - c • diagonal (fun x => ((a x : ℝ) : ℂ)) with hPwdef
  have hs : ∀ x, Real.sqrt (a x) ≠ 0 := fun x => (Real.sqrt_pos.2 (ha x)).ne'
  have h1 : r * r' = 1 := by
    rw [hr, hr', diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hs x), Complex.ofReal_one]
  have h2 : r' * r = 1 := by
    rw [hr, hr', diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hs x), Complex.ofReal_one]
  have h3 : r' * diagonal (fun x => ((a x : ℝ) : ℂ)) * r' = 1 := by
    rw [hr', diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    have h := Real.mul_self_sqrt (ha x).le
    have := hs x
    field_simp
    linarith
  have hPinv : P⁻¹ * P = 1 := nonsing_inv_mul P hP
  have hPwinv : Pw * Pw⁻¹ = 1 := mul_nonsing_inv Pw hPw
  have hCinv : (r * P⁻¹ * r)⁻¹ = r' * P * r' := by
    apply Matrix.inv_eq_right_inv
    calc r * P⁻¹ * r * (r' * P * r') = r * (P⁻¹ * ((r * r') * P)) * r' := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.one_mul, hPinv, Matrix.mul_one, h1]
  have e : r' * P * r' - c • (1 : Matrix (Site l) (Site l) ℂ) = r' * Pw * r' := by
    rw [hPwdef, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, h3]
  rw [passiveC, hCinv, e]
  apply Matrix.inv_eq_right_inv
  calc r' * Pw * r' * (r * Pw⁻¹ * r) = r' * (Pw * ((r' * r) * Pw⁻¹)) * r := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h2, Matrix.one_mul, hPwinv, Matrix.mul_one, h2]

/-- The resolvent identity `(A + E)⁻¹ = A⁻¹ − A⁻¹E(A + E)⁻¹`. -/
private theorem jumpBlock_res_id {A E : Matrix (Site l) (Site l) ℂ} (hA : IsUnit A.det)
    (hAE : IsUnit (A + E).det) : (A + E)⁻¹ = A⁻¹ - A⁻¹ * E * (A + E)⁻¹ := by
  have h1 : A⁻¹ * A = 1 := nonsing_inv_mul A hA
  have h2 : (A + E) * (A + E)⁻¹ = 1 := mul_nonsing_inv _ hAE
  calc (A + E)⁻¹ = A⁻¹ * A * (A + E)⁻¹ := by rw [h1, Matrix.one_mul]
    _ = A⁻¹ * ((A + E) * (A + E)⁻¹) - A⁻¹ * E * (A + E)⁻¹ := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        abel
    _ = _ := by rw [h2, Matrix.mul_one]

/-- The pencil of (15.10) [co:wood] depends on `(J, Φ)` only through `JΦJᵀ`. -/
private theorem jumpBlock_pencil_eq (L J Φ : Matrix (Site l) (Site l) ℝ) (v : Site l → ℂ) :
    CommonJump.pencil L J Φ v = CommonJump.pencil L 1 (J * Φ * Jᵀ) v := by
  simp [CommonJump.pencil]

/-- The diagonal map depends on `(J, Φ)` only through `JΦJᵀ`. -/
private theorem jumpBlock_fieldMap_eq (L J Φ : Matrix (Site l) (Site l) ℝ) (w : Site l → ℝ)
    (v : Site l → ℂ) : fieldMap L J Φ w v = fieldMap L 1 (J * Φ * Jᵀ) w v := by
  unfold CommonJump.fieldMap
  rw [jumpBlock_pencil_eq L J Φ v]

/-- The continued state at a unique fixed point `u` in the `t`-ball: `C⁺ = rP⁻¹r` with
`r = diag √(1 + Im u)` and `P` the pencil of (15.10) [co:wood]. -/
private theorem jumpBlock_state {d : RespData l} {ℰ : Matrix (Site l) (Site l) ℝ} {t : ℝ}
    (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x) {u : Site l → ℂ} (hu : ∀ x, ‖u x‖ ≤ t)
    (hfix : fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) u = u)
    (huniq : ∀ v : Site l → ℂ, (∀ x, ‖v x‖ ≤ t) →
      fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) v = v → v = u) :
    (jumpState d ℰ t).C =
      diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) *
        (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ *
        diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) := by
  classical
  have hok : JumpOk d ℰ t := ⟨u, ⟨hu, hfix⟩, fun v hv => huniq v hv.1 hv.2⟩
  have hch : hok.exists.choose = u := hok.unique hok.exists.choose_spec ⟨hu, hfix⟩
  have hjs : jumpState d ℰ t =
      ⟨d.m, d.β, (diagonal (jumpRinv d)).map Complex.ofReal *
        (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ *
        (diagonal (jumpRinv d)).map Complex.ofReal,
        fun x => d.ν x + (d.y x : ℂ) * u x⟩ := by
    rw [jumpState, dite_eq_left_of_eq_true (eq_true hok)]
    simp only [hch]
  rw [hjs]
  have hy' : ∀ (G' : Matrix (Site l) (Site l) ℂ) (a : Site l),
      ({ m := d.m, β := d.β, G := G', ν := fun x => d.ν x + (d.y x : ℂ) * u x } :
        RespData l).y a = d.y a * (1 + (u a).im) := fun G' a => by
    change (d.ν a + (d.y a : ℂ) * u a).im = _
    simp [RespData.y]
    ring
  rw [Matrix.diagonal_map (by simp)]
  ext a b
  simp only [RespData.C, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hy', hy']
  have hβs := Real.sqrt_pos.2 hβ
  have ha := Real.sqrt_pos.2 (hy a)
  have hb := Real.sqrt_pos.2 (hy b)
  have hβ' : ((d.β : ℝ) : ℂ) = ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  simp only [jumpRinv, Real.sqrt_mul hβ.le, Real.sqrt_mul (hy a).le, Real.sqrt_mul (hy b).le, hβ']
  have h1 : ((Real.sqrt d.β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβs.ne'
  have h2 : ((Real.sqrt (d.y a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have h3 : ((Real.sqrt (d.y b) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  push_cast
  field_simp

/-- The scalar fixed point: `a, c ≤ s + kδc + kta` with `k(δ + t) ≤ 1/2` give `a, c ≤ 2s`. -/
private theorem jumpBlock_fix {a c s k δ t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hδ : 0 ≤ δ) (ht : 0 ≤ t) (hsmall : k * (δ + t) ≤ 1 / 2)
    (h1 : a ≤ s + k * δ * c + k * t * a) (h2 : c ≤ s + k * δ * c + k * t * a) :
    a ≤ 2 * s ∧ c ≤ 2 * s := by
  rcases le_total a c with h | h
  · have h3 : c ≤ s + k * (δ + t) * c := by
      nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hk ht)]
    have h4 : c ≤ 2 * s := by nlinarith [mul_le_mul_of_nonneg_right hsmall hc]
    exact ⟨by linarith, h4⟩
  · have h3 : a ≤ s + k * (δ + t) * a := by
      nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hk hδ)]
    have h4 : a ≤ 2 * s := by nlinarith [mul_le_mul_of_nonneg_right hsmall ha]
    exact ⟨h4, by linarith⟩

/-- `|√(1 + y) − 1| ≤ t` and `√(1 + y) ≤ 2` for `|y| ≤ t ≤ 1`. -/
private theorem jumpBlock_sqrt_bd {y t : ℝ} (hy : 0 < 1 + y) (hyt : |y| ≤ t) (ht1 : t ≤ 1) :
    |Real.sqrt (1 + y) - 1| ≤ t ∧ Real.sqrt (1 + y) ≤ 2 := by
  have hs0 := Real.sqrt_nonneg (1 + y)
  have hs2 := Real.sq_sqrt hy.le
  obtain ⟨hy1, hy2⟩ := abs_le.1 hyt
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · nlinarith [sq_nonneg (Real.sqrt (1 + y) - 1)]
  · nlinarith [sq_nonneg (Real.sqrt (1 + y) - 1)]
  · nlinarith

end Conj

/-! ### Block diagonal factors -/

section BlockDiag

open scoped Matrix.Norms.L2Operator

variable {κ : Type*}

/-- The real projection `π_i` is idempotent. -/
private theorem jumpBlock_proj_idem (cell : Site l → κ) (i : κ) :
    cellProj cell i * cellProj cell i = cellProj cell i := by
  classical
  unfold cellProj
  rw [diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp

/-- A function with `f(0) = 0` of the block `π_iXπ_i` is supported on that block. -/
private theorem jumpBlock_blk_cfc (cell : Site l → κ) (i : κ) {f : ℝ → ℝ} (hf : f 0 = 0)
    (X : Matrix (Site l) (Site l) ℝ) :
    cellProj cell i * cfc f (cellBlock cell i X) = cfc f (cellBlock cell i X) ∧
      cfc f (cellBlock cell i X) * cellProj cell i = cfc f (cellBlock cell i X) := by
  set B := cellBlock cell i X with hB
  have hl : cellProj cell i * B = B := by
    rw [hB, jumpBlock_cellBlock_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, jumpBlock_proj_idem]
  have hr : B * cellProj cell i = B := by
    rw [hB, jumpBlock_cellBlock_eq, Matrix.mul_assoc, jumpBlock_proj_idem]
  by_cases hX : IsSelfAdjoint B
  · have hdiv : ∀ t : ℝ, f t = t * (f t / t) := fun t => by
      by_cases ht : t = 0
      · simp [ht, hf]
      · field_simp
    have hdiv' : ∀ t : ℝ, f t = f t / t * t := fun t => by rw [mul_comm]; exact hdiv t
    have e1 : cfc f B = B * cfc (fun t => f t / t) B := by
      rw [jumpBlock_cfc_mul (fun t => t) (fun t => f t / t) f hdiv, cfc_id' ℝ B hX]
    have e2 : cfc f B = cfc (fun t => f t / t) B * B := by
      rw [jumpBlock_cfc_mul (fun t => f t / t) (fun t => t) f hdiv', cfc_id' ℝ B hX]
    constructor
    · rw [e1, ← Matrix.mul_assoc, hl]
    · rw [e2, Matrix.mul_assoc, hr]
  · rw [cfc_apply_of_not_predicate B hX]
    simp

/-- A matrix with `π_iA = A = Aπ_i` vanishes off the block of the cell `i`. -/
private theorem jumpBlock_blk_zero (cell : Site l → κ) {i : κ} {A : Matrix (Site l) (Site l) ℝ}
    (hl : cellProj cell i * A = A) (hr : A * cellProj cell i = A) {x z : Site l}
    (hxz : cell x ≠ cell z) : A x z = 0 := by
  classical
  by_cases hx : cell x = i
  · have h := congrFun (congrFun hr x) z
    rw [jumpBlock_mul_proj_apply] at h
    rw [← h, ite_eq_right]
    rw [← hx]
    exact fun h' => hxz h'.symm
  · have h := congrFun (congrFun hl x) z
    rw [jumpBlock_proj_mul_apply, ite_eq_right hx] at h
    exact h.symm

/-- The legs `J_* = R⁻¹V^{−1/2}` of (15.9) [co:legs] are block diagonal. -/
private theorem jumpBlock_cellLegs_blk (d : RespData l) (cell : Site l → κ)
    (V : κ → Matrix (Site l) (Site l) ℝ) (x z : Site l) (hxz : cell x ≠ cell z) :
    cellLegs d cell V x z = 0 := by
  classical
  unfold cellLegs
  rw [diagonal_mul, Matrix.sum_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
  obtain ⟨hl, hr⟩ := jumpBlock_blk_cfc cell i (f := fun t : ℝ => (Real.sqrt t)⁻¹) (by simp) (V i)
  exact jumpBlock_blk_zero cell hl hr hxz

/-- `Φ = Σ_iΦ_i` with `Φ_i` on the block of the cell `i` is block diagonal. -/
private theorem jumpBlock_phi_blk [DecidableEq κ] (cell : Site l → κ)
    (Φ : κ → Matrix (Site l) (Site l) ℝ) (hΦ : ∀ i, cellBlock cell i (Φ i) = Φ i) (x z : Site l)
    (hxz : cell x ≠ cell z) : (∑ i ∈ Finset.univ.image cell, Φ i) x z = 0 := by
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← hΦ i]
  classical
  unfold cellBlock
  rw [of_apply, ite_eq_right]
  rintro ⟨h1, h2⟩
  exact hxz (h1.trans h2.symm)

/-- A diagonal with entries of modulus `≤ c` has block norm `≤ c`. -/
private theorem jumpBlock_bn_diag (d : RespData l) {R aS bS : ℝ} (hR : 0 < R) (hbS : 0 < bS)
    (cell : Site l → κ) {g : Site l → ℂ} {c : ℝ} (hc : 0 ≤ c) (hg : ∀ x, ‖g x‖ ≤ c) :
    jumpBlock_blockNorm d R aS bS cell (diagonal g) ≤ c :=
  jumpBlock_norm_diagblk d hR hbS cell (fun x z hxz => diagonal_apply_ne _
    (fun h => hxz (by rw [h]))) (jumpBlock_norm_diag hc hg)

/-- A product of three: `‖XYZ‖_𝔅 ≤ E²‖X‖_𝔅‖Y‖_𝔅‖Z‖_𝔅` with `E = e^{a_*C_c^b/8}`. -/
private theorem jumpBlock_norm_mul3 {d : RespData l} {cell : Site l → κ} {Cc R aS bS : ℝ}
    (hG : CellGeom d cell Cc) (hCc : 0 < Cc) (hR : 1 ≤ R) (haS : 0 ≤ aS) (hbS : 0 < bS)
    (hb1 : bS ≤ 1) (X Y Z : Matrix (Site l) (Site l) ℂ) :
    jumpBlock_blockNorm d R aS bS cell (X * Y * Z) ≤
      Real.exp (aS * Cc ^ bS / 8) ^ 2 * jumpBlock_blockNorm d R aS bS cell X *
        jumpBlock_blockNorm d R aS bS cell Y * jumpBlock_blockNorm d R aS bS cell Z := by
  have h1 := jumpBlock_norm_mul hG hCc hR haS hbS hb1 (X * Y) Z
  have h2 := jumpBlock_norm_mul hG hCc hR haS hbS hb1 X Y
  have hE := (Real.exp_pos (aS * Cc ^ bS / 8)).le
  have hZ := jumpBlock_norm_nonneg d R aS bS cell Z
  calc _ ≤ _ := h1
    _ ≤ Real.exp (aS * Cc ^ bS / 8) * (Real.exp (aS * Cc ^ bS / 8) *
          jumpBlock_blockNorm d R aS bS cell X * jumpBlock_blockNorm d R aS bS cell Y) *
          jumpBlock_blockNorm d R aS bS cell Z := by gcongr
    _ = _ := by ring

end BlockDiag

/-- The final count: `4E²st + 2Est + 2E²s²(δ + t) ≤ 8E²s²(δ + t)` for `E, s ≥ 1`. -/
private theorem jumpBlock_final_arith {E s δ t X : ℝ} (hE : 1 ≤ E) (hs : 1 ≤ s) (hδ : 0 ≤ δ)
    (ht : 0 ≤ t)
    (hX : X ≤ E ^ 2 * t * (2 * s) * 2 + E * (2 * s) * t +
      (E ^ 2 * s * δ * (2 * s) + E ^ 2 * s * t * (2 * s))) :
    X ≤ 8 * E ^ 2 * s ^ 2 * (δ + t) := by
  have h1 : E ≤ E ^ 2 := by nlinarith
  have h2 : s ≤ s ^ 2 := by nlinarith
  have h3 : E * s * t ≤ E ^ 2 * s ^ 2 * t := by
    have := mul_le_mul h1 h2 (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_right this ht
  have h4 : E ^ 2 * s * t ≤ E ^ 2 * s ^ 2 * t := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ E ^ 2)
    exact mul_le_mul_of_nonneg_right this ht
  have h5 : 0 ≤ E ^ 2 * s ^ 2 * δ := by positivity
  nlinarith

/-- (15.16) [co:conj]: for `0 ≤ q ≤ a_*/16`, every sign and every nonnegative `1`-Lipschitz `F`,
`‖Wω(C⁺_ω − C_ω)W⁻¹‖ ≤ C_eρ¹⁶R⁴(δ + t)` (the paper's `δM^{80κ_w}` at `ρ = M^{5κ_w}`,
`R² ≤ M^{2d}`). -/
theorem jump_conj (C₇ C aS bS Cc : ℝ) (hC : 0 < C) (haS : 0 < aS) (hbS : 0 < bS) (hb1 : bS < 1)
    (hCc : 0 < Cc) :
    ∃ Ce : ℝ, 0 < Ce ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (R : ℝ) (κ : Type)
      (cell : Site l → κ) (V Φ : κ → Matrix (Site l) (Site l) ℝ) (ρ δ t KQ : ℝ),
      1 ≤ R → ContHyp C₇ Ce d (cellEtot cell V Φ) (cellLegs d cell V)
        (by classical exact ∑ i ∈ Finset.univ.image cell, Φ i) ρ δ t KQ →
      (∀ x, d.ν x = d.G x x) → (∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C) → 0 < d.m →
      SpatialFirst d distFam aS bS R C → CellGeom d cell Cc → Ce * ρ * R ^ 2 * (δ + t) ≤ 1 →
      (∀ i, SymOpLe (Φ i) δ ∧ cellBlock cell i (Φ i) = Φ i ∧
        OwnCopyLe (cellBlock cell i (V i)) (cellZ d cell i) (fun x => Real.sqrt (d.β * d.y x))) →
      ∀ q : ℝ, 0 ≤ q → q ≤ aS / 16 → ∀ w : ℝ, 1 ≤ w → ∀ F : Site l → ℝ, LipOne F →
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        OpNormLe (expWeight d q bS R σ F *
          ((w : ℂ) • (passiveC (jumpState d (cellEtot cell V Φ) t).C w - passiveC d.C w)) *
          expWeight d q bS R (-σ) F) (Ce * ρ ^ 16 * R ^ 4 * (δ + t)) := by
  obtain ⟨C₀, hC₀, Hc⟩ := CommonJump.continuation C₇
  obtain ⟨Cb, hCb, HB⟩ := jump_block C aS bS Cc hC haS hbS hb1 hCc
  obtain ⟨Cd, hCd, HD⟩ := jump_dom C aS bS Cc hC haS hbS hb1 hCc
  set E := Real.exp (aS * Cc ^ bS / 8) with hE
  set E' := Real.exp (aS / 16 * (2 * Cc) ^ bS) with hE'
  set C1 := max Cb 1 with hC1
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE'1 : 1 ≤ E' := Real.one_le_exp (by positivity)
  have hC11 : 1 ≤ C1 := le_max_right _ _
  refine ⟨C₀ + 1 + 2 * E ^ 2 * C1 + 8 * E' * E ^ 2 * C1 ^ 2, by positivity, ?_⟩
  intro l _ d R κ cell V Φ ρ δ t KQ hR hcont _ _ hm hSF hG hsmall hcell q hq0 hq w hw F hF σ hσ
  classical
  set Ce := C₀ + 1 + 2 * E ^ 2 * C1 + 8 * E' * E ^ 2 * C1 ^ 2 with hCe
  obtain ⟨hβ, hy, -, hroot, hL, hΦs, hΦJ, hρ, hδ, ht, hKQ, hJρ, hΦ, h𝔥, hQ, hc1, hc2⟩ := hcont
  set L := realL d with hLdef
  set J := cellLegs d cell V with hJdef
  set Φs : Matrix (Site l) (Site l) ℝ := ∑ i ∈ Finset.univ.image cell, Φ i with hΦsdef
  set ℰ := cellEtot cell V Φ with hℰ
  have hR0 : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have hh : 0 < d.h := div_pos hβ hm
  have hb1' : bS ≤ 1 := hb1.le
  -- the scalar conditions
  have hp1 : 0 ≤ 2 * E ^ 2 * C1 := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg E)) (by linarith)
  have hp2 : 0 ≤ 8 * E' * E ^ 2 * C1 ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg E)) (sq_nonneg C1)
  have hCeC0 : C₀ ≤ Ce := by rw [hCe]; linarith
  have hCe1 : 1 ≤ Ce := by rw [hCe]; linarith
  have hCe2 : 2 * E ^ 2 * C1 ≤ Ce := by rw [hCe]; linarith
  have hCe3 : 8 * E' * E ^ 2 * C1 ^ 2 ≤ Ce := by rw [hCe]; linarith
  have hρR : 1 ≤ ρ * R ^ 2 := one_le_mul_of_one_le_of_one_le hρ (one_le_pow₀ hR)
  have hdt0 : 0 ≤ δ + t := add_nonneg hδ ht
  have hdt1 : δ + t ≤ 1 := by
    have h1 : 1 ≤ Ce * ρ * R ^ 2 := by
      rw [mul_assoc]; exact one_le_mul_of_one_le_of_one_le hCe1 hρR
    nlinarith
  have ht1 : t ≤ 1 := by linarith
  have hc1' : C₀ * KQ * ρ * (δ + t) ≤ 1 := le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCeC0 (by linarith)) (by linarith))
    hdt0) hc1
  have hc2' : C₀ * KQ * ρ * δ ≤ t := le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCeC0 (by linarith)) (by linarith))
    hδ) hc2
  -- the continued state
  have hwW : ∀ x, 0 < jumpW d x := fun x => by
    have := hy x
    simp only [jumpW]
    positivity
  obtain ⟨u, hu, hpos, hfix, huniq, hPunit, -⟩ :=
    Hc L J Φs (jumpW d) ρ δ t KQ hL hΦs hwW hρ hδ ht hKQ hJρ hΦ h𝔥 hQ hc1' hc2'
  have hM : jumpPhi d ℰ = J * Φs * Jᵀ := hΦJ
  have hfix1 : fieldMap L 1 (jumpPhi d ℰ) (jumpW d) u = u := by
    rw [hM, ← jumpBlock_fieldMap_eq]; exact hfix
  have huniq1 : ∀ v : Site l → ℂ, (∀ x, ‖v x‖ ≤ t) →
      fieldMap L 1 (jumpPhi d ℰ) (jumpW d) v = v → v = u := fun v hv h =>
    huniq v hv (by rw [jumpBlock_fieldMap_eq, ← hM]; exact h)
  have hstate := jumpBlock_state hβ hy hu hfix1 huniq1
  set P := CommonJump.pencil L 1 (jumpPhi d ℰ) u with hPdef
  have hP : IsUnit P.det := by rw [hPdef, hM, ← jumpBlock_pencil_eq]; exact hPunit
  have hMs : (jumpPhi d ℰ)ᵀ = jumpPhi d ℰ := by
    rw [hM, transpose_mul, transpose_mul, transpose_transpose, hΦs.eq, Matrix.mul_assoc]
  have hPw := jumpBlock_pw_isUnit hL.eq hMs hpos hw0
  set Pw := P - (Complex.I * ((w - 1 : ℝ) : ℂ)) •
    diagonal (fun x => ((1 + (u x).im : ℝ) : ℂ)) with hPwdef
  set r := diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) with hr
  have hplus : passiveC (jumpState d ℰ t).C w = r * Pw⁻¹ * r := by
    rw [hstate]
    exact jumpBlock_passive_plus (a := fun x => 1 + (u x).im) hpos hP w hPw
  -- the resolvent identity
  set Aw := L.map Complex.ofReal - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)
    with hAwdef
  set D : Site l → ℂ := fun x => u x + Complex.I * (((w - 1) * (u x).im : ℝ) : ℂ) with hD
  set Ew := (jumpPhi d ℰ).map Complex.ofReal - diagonal D with hEwdef
  have hsplit : Pw = Aw + Ew := jumpBlock_pw_split L _ u w
  have hAw : IsUnit Aw.det := jumpBlock_aw_isUnit hL.eq hw0
  set Cw := passiveC d.C w with hCwdef
  have hCw : Cw = Aw⁻¹ := jumpBlock_passiveC hroot w
  set Lr := Pw⁻¹ with hLr
  have hres : Lr = Cw - Cw * Ew * Lr := by
    rw [hCw, hLr, hsplit]
    exact jumpBlock_res_id hAw (hsplit ▸ hPw)
  -- the four blocks of (15.15) [co:block]
  have hJblk : ∀ x z, cell x ≠ cell z → J x z = 0 := jumpBlock_cellLegs_blk d cell V
  have hdom := HD l d R κ cell hR hm hβ hy hroot hL hSF hG
  have hCdR : 1 ≤ Cd * R ^ 2 := one_le_mul_of_one_le_of_one_le hCd (one_le_pow₀ hR)
  have hlegs := jump_legs d κ cell V Φ (Cd * R ^ 2) δ hβ hy hroot hL hCdR hδ hdom hcell
  have hleg : ∀ i, ∀ u : Site l → ℝ, ∑ x, ((J * cellProj cell i)ᵀ *ᵥ u) x ^ 2 ≤
      u ⬝ᵥ (cfc (fun t : ℝ => t⁻¹) (cellZ d cell i) *ᵥ u) := hlegs.2.2.2.2
  obtain ⟨b1, b2, b3, b4⟩ :=
    HB l d R ρ κ cell J hR hρ hβ hm hy hroot hL hSF hG hJblk hJρ hleg w hw
  set N := jumpBlock_blockNorm d R aS bS cell with hN
  set s0 := C1 * ρ * R ^ 2 with hs0
  have hs01 : 1 ≤ s0 := by
    rw [hs0, mul_assoc]; exact one_le_mul_of_one_le_of_one_le hC11 hρR
  have hCbs : Cb * ρ * R ^ 2 ≤ s0 := by
    rw [hs0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith)) (sq_nonneg R)
  set sc : ℂ := ((Real.sqrt w : ℝ) : ℂ) with hsc
  set wc : ℂ := (w : ℂ) with hwc
  set Jc := J.map Complex.ofReal with hJc
  set JTc := Jᵀ.map Complex.ofReal with hJTc
  set Φc := Φs.map Complex.ofReal with hΦc
  set B1 := sc • (Cw * Jc) with hB1
  set B2 := wc • Cw with hB2
  set B3 := sc • (JTc * Cw) with hB3
  set B4 := JTc * Cw * Jc with hB4
  have n1 : N B1 ≤ s0 := (jumpBlock_norm_of_blockLe b1).trans hCbs
  have n2 : N B2 ≤ s0 := (jumpBlock_norm_of_blockLe b2).trans hCbs
  have n3 : N B3 ≤ s0 := (jumpBlock_norm_of_blockLe b3).trans hCbs
  have n4 : N B4 ≤ s0 := (jumpBlock_norm_of_blockLe b4).trans hCbs
  have nΦ : N Φc ≤ δ := by
    refine jumpBlock_norm_diagblk d hR0 hbS cell (fun x z hxz => ?_) (jumpBlock_norm_real hδ hΦ)
    rw [hΦc, Matrix.map_apply,
      show Φs x z = 0 from jumpBlock_phi_blk cell Φ (fun i => (hcell i).2.1) x z hxz,
      Complex.ofReal_zero]
  -- the diagonal `D/ω`
  set Dw := diagonal (fun x => D x / wc) with hDw
  have hDbd : ∀ x, ‖D x / wc‖ ≤ t := by
    intro x
    have him : |(u x).im| ≤ t := (Complex.abs_im_le_norm _).trans (hu x)
    have eD : D x = u x + Complex.I * (((w - 1) * (u x).im : ℝ) : ℂ) := rfl
    rw [norm_div, hwc, Complex.norm_real, Real.norm_of_nonneg hw0.le, div_le_iff₀ hw0, eD]
    calc ‖u x + Complex.I * (((w - 1) * (u x).im : ℝ) : ℂ)‖
        ≤ ‖u x‖ + ‖Complex.I * (((w - 1) * (u x).im : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖u x‖ + (w - 1) * |(u x).im| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ w - 1)]
      _ ≤ t + (w - 1) * t := add_le_add (hu x) (mul_le_mul_of_nonneg_left him (by linarith))
      _ = t * w := by ring
  have nD : N Dw ≤ t := jumpBlock_bn_diag d hR0 hbS cell ht hDbd
  -- the fixed point `a = ωL₁`, `c = √ωJ_*ᵀL₁`
  set a := wc • Lr with ha
  set c := sc • (JTc * Lr) with hc
  have hsw : sc * sc = wc := by
    rw [hsc, hwc, ← Complex.ofReal_mul, Real.mul_self_sqrt hw0.le]
  have hwc0 : wc ≠ 0 := by rw [hwc]; exact_mod_cast hw0.ne'
  have hDD : diagonal D = wc • Dw := by
    rw [hDw]
    ext x z
    by_cases h : x = z
    · subst h
      simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      field_simp
    · simp [h]
  have hEw : Ew = Jc * Φc * JTc - wc • Dw := by
    rw [hEwdef, hM, jumpBlock_map_mul, jumpBlock_map_mul, hDD]
  have ea : a = B2 - B1 * Φc * c + B2 * Dw * a := by
    conv_lhs => rw [ha, hres, hEw]
    rw [hB1, hB2, hc, ha]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
      smul_smul, Matrix.mul_assoc]
    rw [hsw]
    abel
  have ec : c = B3 - B4 * Φc * c + B3 * Dw * a := by
    conv_lhs => rw [hc, hres, hEw]
    rw [hB3, hB4, hc, ha]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
      smul_smul, Matrix.mul_assoc]
    rw [mul_comm wc sc]
    abel
  -- the block norms of `a` and `c`
  have hN0 : ∀ X, 0 ≤ N X := fun X => jumpBlock_norm_nonneg d R aS bS cell X
  have key3 : ∀ (X Y Z : Matrix (Site l) (Site l) ℂ) (x y : ℝ), N X ≤ x → N Y ≤ y →
      N (X * Y * Z) ≤ E ^ 2 * x * y * N Z := fun X Y Z x y hx hy =>
    (jumpBlock_norm_mul3 hG hCc hR haS.le hbS hb1' X Y Z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hx (sq_nonneg E)) hy
        (hN0 Y) (mul_nonneg (sq_nonneg E) ((hN0 X).trans hx))) (hN0 Z))
  have t1 : N (B1 * Φc * c) ≤ E ^ 2 * s0 * δ * N c := key3 _ _ _ _ _ n1 nΦ
  have t2 : N (B2 * Dw * a) ≤ E ^ 2 * s0 * t * N a := key3 _ _ _ _ _ n2 nD
  have t3 : N (B4 * Φc * c) ≤ E ^ 2 * s0 * δ * N c := key3 _ _ _ _ _ n4 nΦ
  have t4 : N (B3 * Dw * a) ≤ E ^ 2 * s0 * t * N a := key3 _ _ _ _ _ n3 nD
  have h1 : N a ≤ s0 + E ^ 2 * s0 * δ * N c + E ^ 2 * s0 * t * N a :=
    calc N a = N (B2 - B1 * Φc * c + B2 * Dw * a) := congrArg N ea
      _ ≤ N (B2 - B1 * Φc * c) + N (B2 * Dw * a) := jumpBlock_norm_add d R aS bS cell _ _
      _ ≤ N B2 + N (B1 * Φc * c) + N (B2 * Dw * a) :=
          add_le_add_left (jumpBlock_norm_sub d R aS bS cell _ _) _
      _ ≤ _ := add_le_add (add_le_add n2 t1) t2
  have h2 : N c ≤ s0 + E ^ 2 * s0 * δ * N c + E ^ 2 * s0 * t * N a :=
    calc N c = N (B3 - B4 * Φc * c + B3 * Dw * a) := congrArg N ec
      _ ≤ N (B3 - B4 * Φc * c) + N (B3 * Dw * a) := jumpBlock_norm_add d R aS bS cell _ _
      _ ≤ N B3 + N (B4 * Φc * c) + N (B3 * Dw * a) :=
          add_le_add_left (jumpBlock_norm_sub d R aS bS cell _ _) _
      _ ≤ _ := add_le_add (add_le_add n3 t3) t4
  have hk0 : 0 ≤ E ^ 2 * s0 := mul_nonneg (sq_nonneg E) (by linarith)
  have hsmall' : E ^ 2 * s0 * (δ + t) ≤ 1 / 2 := by
    have e1 : 2 * (E ^ 2 * s0 * (δ + t)) = 2 * E ^ 2 * C1 * (ρ * R ^ 2 * (δ + t)) := by
      rw [hs0]; ring
    have e2 : 0 ≤ ρ * R ^ 2 * (δ + t) := mul_nonneg (by linarith) hdt0
    have e3 := mul_le_mul_of_nonneg_right hCe2 e2
    have e4 : Ce * (ρ * R ^ 2 * (δ + t)) = Ce * ρ * R ^ 2 * (δ + t) := by ring
    linarith
  obtain ⟨haN, hcN⟩ := jumpBlock_fix (hN0 a) (hN0 c) hk0 hδ ht hsmall' h1 h2
  -- the factors `r − 1` and `r`
  have hrm : r - 1 = diagonal (fun x => ((Real.sqrt (1 + (u x).im) - 1 : ℝ) : ℂ)) := by
    rw [hr]
    ext x z
    by_cases h : x = z
    · subst h
      simp
    · simp [h]
  have hsq := fun x => jumpBlock_sqrt_bd (hpos x) ((Complex.abs_im_le_norm _).trans (hu x)) ht1
  have nrm : N (r - 1) ≤ t := by
    rw [hrm]
    exact jumpBlock_bn_diag d hR0 hbS cell ht fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact (hsq x).1
  have nr : N r ≤ 2 := jumpBlock_bn_diag d hR0 hbS cell (by norm_num) fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact (hsq x).2
  -- `ω(C⁺_ω − C_ω) = (r − 1)ar + a(r − 1) + (a − ωC_ω)`
  have eX : wc • (passiveC (jumpState d ℰ t).C w - Cw) =
      (r - 1) * a * r + a * (r - 1) + (a - B2) := by
    rw [hplus, ha, hB2]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have eY : a - B2 = B2 * Dw * a - B1 * Φc * c := by
    conv_lhs => rw [ea]
    abel
  have nX : N (wc • (passiveC (jumpState d ℰ t).C w - Cw)) ≤ 8 * E ^ 2 * s0 ^ 2 * (δ + t) := by
    rw [eX]
    refine jumpBlock_final_arith hE1 hs01 hδ ht ?_
    have u1 : N ((r - 1) * a * r) ≤ E ^ 2 * t * (2 * s0) * 2 :=
      (key3 _ _ _ _ _ nrm haN).trans (mul_le_mul_of_nonneg_left nr
        (mul_nonneg (mul_nonneg (sq_nonneg E) ht) (by linarith)))
    have u2 : N (a * (r - 1)) ≤ E * (2 * s0) * t :=
      (jumpBlock_norm_mul hG hCc hR haS.le hbS hb1' a (r - 1)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left haN (by linarith)) nrm (hN0 _)
          (mul_nonneg (by linarith) (by linarith)))
    have u3 : N (a - B2) ≤ E ^ 2 * s0 * δ * (2 * s0) + E ^ 2 * s0 * t * (2 * s0) := by
      rw [eY]
      refine (jumpBlock_norm_sub d R aS bS cell _ _).trans ?_
      have v1 := t2.trans (mul_le_mul_of_nonneg_left haN (mul_nonneg hk0 ht))
      have v2 := t1.trans (mul_le_mul_of_nonneg_left hcN (mul_nonneg hk0 hδ))
      linarith
    calc N ((r - 1) * a * r + a * (r - 1) + (a - B2))
        ≤ N ((r - 1) * a * r + a * (r - 1)) + N (a - B2) := jumpBlock_norm_add d R aS bS cell _ _
      _ ≤ N ((r - 1) * a * r) + N (a * (r - 1)) + N (a - B2) :=
          add_le_add_left (jumpBlock_norm_add d R aS bS cell _ _) _
      _ ≤ _ := add_le_add (add_le_add u1 u2) u3
  -- the weights
  have hq8 : q ≤ aS / 8 := by linarith
  have hW := jumpBlock_weighted (aS := aS) hG hCc hR hbS hb1' hq0 hq8 hσ hF
    (wc • (passiveC (jumpState d ℰ t).C w - Cw))
  have hEq : Real.exp (q * (2 * Cc) ^ bS) ≤ E' :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hq (by positivity))
  have hfin0 : 0 ≤ Ce * ρ ^ 16 * R ^ 4 * (δ + t) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)) hdt0
  refine (lateSmoothSteps_opNormLe_iff hfin0).2 ?_
  have hρ16 : ρ ^ 2 ≤ ρ ^ 16 := pow_le_pow_right₀ hρ (by norm_num)
  calc _ ≤ Real.exp (q * (2 * Cc) ^ bS) * N (wc • (passiveC (jumpState d ℰ t).C w - Cw)) := hW
    _ ≤ E' * (8 * E ^ 2 * s0 ^ 2 * (δ + t)) :=
        mul_le_mul hEq nX (hN0 _) (by linarith)
    _ = (8 * E' * E ^ 2 * C1 ^ 2) * (ρ ^ 2 * R ^ 4 * (δ + t)) := by rw [hs0]; ring
    _ ≤ Ce * (ρ ^ 16 * R ^ 4 * (δ + t)) :=
        mul_le_mul hCe3 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ16
          (by positivity)) hdt0) (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hdt0)
          (by linarith)
    _ = _ := by ring

end Anderson2D.Stage
