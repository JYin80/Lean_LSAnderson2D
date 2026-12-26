module

public import AndersonEdge.Cuts.Schur
public import AndersonEdge.Cuts.Sign
public import Anderson2D.Spectral.Simple
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The crossing formula

The change of variables of §4.5 [ext:3.5] from the common shift `t` on a set `D` to the energy, as
an equality with a mark, and the tail of the eigenvectors at the roots before (4.14) [fmm:root]. The
first form has a shift along a positive profile, before (5.1) [pt:schur]; the profile `1` is the
formula of §4.5.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `K = κ (E - H)` for a matrix `H`, §4.5 [ext:3.5]. -/
def crossK (H : Matrix n n ℂ) (κ E : ℝ) : Matrix n n ℂ :=
  (κ : ℂ) • ((E : ℂ) • (1 : Matrix n n ℂ) - H)

/-- The family `H(t) = H - κ⁻¹ t P_D`, §4.5 [ext:3.5]. -/
def crossH (H : Matrix n n ℂ) (D : Finset n) (κ t : ℝ) : Matrix n n ℂ :=
  H - Matrix.diagonal fun x => if x ∈ D then ((κ⁻¹ * t : ℝ) : ℂ) else 0

/-- The solution of `K φ = 0` off `D` with the values `v` on `D`, §4.5 [ext:3.5]. -/
def crossVec (K : Matrix n n ℂ) (D : Finset n) (v : D → ℂ) (x : n) : ℂ :=
  if h : x ∈ D then v ⟨x, h⟩ else
    -(((compress K Dᶜ)⁻¹ * K.submatrix (fun a : (Dᶜ : Finset n) => (a : n))
      fun b : D => (b : n)).mulVec v) ⟨x, Finset.mem_compl.2 h⟩

/-- The norm of a vector on a finite set. -/
def vecOn {m : Type*} (ψ : m → ℂ) (X : Finset m) : ℝ := Real.sqrt (∑ x ∈ X, ‖ψ x‖ ^ 2)

/-- The family is self-adjoint, and so is `K`. -/
theorem crossH_isHermitian {n : Type*} [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (D : Finset n) (κ t : ℝ) :
    (crossH H D κ t).IsHermitian ∧ (crossK H κ t).IsHermitian := by
  have hd : ∀ d : n → ℝ, (Matrix.diagonal fun x => (d x : ℂ)).IsHermitian := fun d =>
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _)
  constructor
  · have h := hH.sub (hd fun x => if x ∈ D then κ⁻¹ * t else 0)
    simp only [apply_ite (fun a : ℝ => (a : ℂ)), Complex.ofReal_zero] at h
    exact h
  · refine Matrix.IsHermitian.ext fun x y => ?_
    have h1 := hH.apply x y
    simp only [crossK, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_mul', star_sub, h1,
      Matrix.one_apply, eq_comm (a := y)]
    split_ifs <;> simp

/-! ### The equations on `D` and off `D` -/

/-- The rows `f` of `K ψ`, split into the columns in `D` and those outside `D`. -/
private theorem crossing_split {α : Type*} (K : Matrix n n ℂ) (D : Finset n) (ψ : n → ℂ)
    (f : α → n) (x : α) :
    K.mulVec ψ (f x) = (K.submatrix f fun y : D => (y : n)).mulVec (fun y : D => ψ y) x +
      (K.submatrix f fun y : (Dᶜ : Finset n) => (y : n)).mulVec
        (fun y : (Dᶜ : Finset n) => ψ y) x := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [Finset.sum_coe_sort D fun z => K (f x) z * ψ z,
    Finset.sum_coe_sort Dᶜ fun z => K (f x) z * ψ z, Finset.sum_add_sum_compl]

/-- The function `crossVec` on `D` and off `D`. -/
private theorem crossing_blocks (K : Matrix n n ℂ) (D : Finset n) (v : D → ℂ) :
    (fun y : D => crossVec K D v y) = v ∧ (fun y : (Dᶜ : Finset n) => crossVec K D v y) =
      -((compress K Dᶜ)⁻¹ * K.submatrix (fun a : (Dᶜ : Finset n) => (a : n))
        fun b : D => (b : n)).mulVec v := by
  constructor
  · funext y
    simp [crossVec]
  · funext y
    simp [crossVec, Finset.mem_compl.1 y.property]

/-- `K φ` for `φ = crossVec K D v`: the Schur complement on `D`, and zero off `D`. -/
private theorem crossing_rows {K : Matrix n n ℂ} {D : Finset n}
    (hF : IsUnit (compress K Dᶜ).det) (v : D → ℂ) :
    (∀ x : D, K.mulVec (crossVec K D v) x = (schurOn K D).mulVec v x) ∧
      ∀ x ∉ D, K.mulVec (crossVec K D v) x = 0 := by
  obtain ⟨h1, h2⟩ := crossing_blocks K D v
  constructor
  · intro x
    rw [crossing_split K D _ (fun x : D => (x : n)) x, h1, h2, schurOn, Matrix.sub_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    simp [compress, sub_eq_add_neg]
  · intro x hx
    rw [crossing_split K D _ (fun x : (Dᶜ : Finset n) => (x : n)) ⟨x, Finset.mem_compl.2 hx⟩, h1,
      h2, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    have h3 := Matrix.mul_nonsing_inv_cancel_left (compress K Dᶜ)
      (K.submatrix (fun a : (Dᶜ : Finset n) => (a : n)) fun b : D => (b : n)) hF
    rw [show K.submatrix (fun a : (Dᶜ : Finset n) => (a : n)) (fun b : (Dᶜ : Finset n) => (b : n)) =
      compress K Dᶜ from rfl, h3]
    simp

/-- A vector that solves the equation off `D` is given by its values on `D`. -/
private theorem crossing_unique {K : Matrix n n ℂ} {D : Finset n}
    (hF : IsUnit (compress K Dᶜ).det) {ψ : n → ℂ} (h : ∀ x ∉ D, K.mulVec ψ x = 0) :
    crossVec K D (fun x => ψ x) = ψ := by
  have h1 : (compress K Dᶜ).mulVec (fun y : (Dᶜ : Finset n) => ψ y) =
      -(K.submatrix (fun a : (Dᶜ : Finset n) => (a : n)) fun b : D => (b : n)).mulVec
        fun y : D => ψ y := by
    funext x
    have := h x (Finset.mem_compl.1 x.property)
    rw [crossing_split K D _ (fun x : (Dᶜ : Finset n) => (x : n)) x] at this
    exact eq_neg_of_add_eq_zero_right this
  have h2 := congrArg ((compress K Dᶜ)⁻¹).mulVec h1
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hF, Matrix.one_mulVec, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec] at h2
  obtain ⟨h3, h4⟩ := crossing_blocks K D fun x => ψ x
  funext x
  by_cases hx : x ∈ D
  · exact congrFun h3 ⟨x, hx⟩
  · exact (congrFun h4 ⟨x, Finset.mem_compl.2 hx⟩).trans
      (congrFun h2 ⟨x, Finset.mem_compl.2 hx⟩).symm

/-- An eigenvector of the Schur complement at `-t` is the restriction of a null vector of `K + t`
on `D`, §4.5 [ext:3.5]. -/
theorem crossVec_null {K : Matrix n n ℂ} {D : Finset n} (hF : IsUnit (compress K Dᶜ).det) {t : ℝ}
    {v : D → ℂ} (hv : (schurOn K D).mulVec v = ((-t : ℝ) : ℂ) • v) :
    (addOn K D t).mulVec (crossVec K D v) = 0 := by
  obtain ⟨h1, h2⟩ := crossing_rows hF v
  funext x
  rw [addOn, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Pi.zero_apply]
  by_cases hx : x ∈ D
  · rw [h1 ⟨x, hx⟩, hv, ite_eq_left hx, congrFun (crossing_blocks K D v).1 ⟨x, hx⟩]
    simp
  · rw [h2 x hx, ite_eq_right hx, zero_mul, add_zero]

/-- The torus operator is self-adjoint. -/
theorem torusH_isHermitian {l : ℕ} [NeZero l] (sg lam : ℝ) (V : Site l → ℝ) :
    (torusH sg lam V).IsHermitian := by
  refine Matrix.IsHermitian.add ?_ (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_)
  · have h : (hopping l).IsHermitian := Anderson2D.hopping_isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, h.eq]
    simp
  · funext x
    simp

/-- The mass `Σ_{x ∈ D} a_x |ψ_x|²` weighted by the profile `a`, §5.1 [ext:4.1]. -/
def profMass {n : Type*} (a : n → ℝ) (D : Finset n) (ψ : n → ℂ) : ℝ := ∑ x ∈ D, a x * ‖ψ x‖ ^ 2

/-- The marks of a state in (5.1) [pt:schur]: homogeneous of degree two, and zero for a state that
vanishes on `D`. Examples: the mass on a subset of `D`, and the squared overlap with a vector
supported in `D`, as in (73.10) [tube:schur]. -/
structure StateMark {n : Type*} (D : Finset n) (m : (n → ℂ) → ℝ≥0∞) : Prop where
  /-- Homogeneity of degree two. -/
  smul : ∀ (c : ℂ) (ψ : n → ℂ), m (c • ψ) = ENNReal.ofReal (‖c‖ ^ 2) * m ψ
  /-- A state without mass on `D` has mark zero. -/
  null : ∀ ψ : n → ℂ, (∀ x ∈ D, ψ x = 0) → m ψ = 0

/-- The family `H(t) = H - κ⁻¹ t a` on `D`, for a profile `a`, §5.1 [ext:4.1]. -/
def crossHW (H : Matrix n n ℂ) (D : Finset n) (a : n → ℝ) (κ t : ℝ) : Matrix n n ℂ :=
  H - Matrix.diagonal fun x => if x ∈ D then ((κ⁻¹ * t * a x : ℝ) : ℂ) else 0

/-- The Schur complement on `D` in the coordinates of the profile, `a^{-1/2} S a^{-1/2}`, §5.1
[ext:4.1]. -/
def schurW (K : Matrix n n ℂ) (D : Finset n) (a : n → ℝ) : Matrix D D ℂ :=
  Matrix.of fun x y => (((Real.sqrt (a x) * Real.sqrt (a y))⁻¹ : ℝ) : ℂ) * schurOn K D x y

/-- The solution of `K φ = 0` off `D` with the values `a^{-1/2} v` on `D`, §5.1 [ext:4.1]. -/
def crossVecW (K : Matrix n n ℂ) (D : Finset n) (a : n → ℝ) (v : D → ℂ) : n → ℂ :=
  crossVec K D fun x => (((Real.sqrt (a x))⁻¹ : ℝ) : ℂ) * v x

/-- The family along a profile is self-adjoint. -/
theorem crossHW_isHermitian {n : Type*} [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (D : Finset n) (a : n → ℝ) (κ t : ℝ) : (crossHW H D a κ t).IsHermitian := by
  have h := hH.sub (Matrix.isHermitian_diagonal_of_self_adjoint
    (fun x => (((if x ∈ D then κ⁻¹ * t * a x else 0 : ℝ)) : ℂ))
    (funext fun x => Complex.conj_ofReal _))
  simp only [apply_ite (fun a : ℝ => (a : ℂ)), Complex.ofReal_zero] at h
  exact h

/-- The Schur complement in the coordinates of the profile is self-adjoint. -/
theorem schurW_isHermitian {K : Matrix n n ℂ} (hK : K.IsHermitian) (D : Finset n) (a : n → ℝ) :
    (schurW K D a).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  simp only [schurW, Matrix.of_apply, star_mul', (schurOn_isHermitian hK D).apply x y]
  rw [mul_comm (Real.sqrt (a y))]
  simp

/-- The matrix `a^{-1/2} S a^{-1/2}` acts as `S` on `a^{-1/2} v`. -/
private theorem crossing_schurW (K : Matrix n n ℂ) (D : Finset n) (a : n → ℝ) (v : D → ℂ) (x : D) :
    (schurW K D a).mulVec v x = (((Real.sqrt (a x))⁻¹ : ℝ) : ℂ) *
      (schurOn K D).mulVec (fun x => (((Real.sqrt (a x))⁻¹ : ℝ) : ℂ) * v x) x := by
  simp only [Matrix.mulVec, dotProduct, schurW, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  push_cast
  rw [mul_inv]
  ring

/-- An eigenvector at `-t` of the Schur complement in the coordinates of the profile extends to a
null vector of `K + t a` on `D`, whose weighted mass on `D` is the norm of the eigenvector, §5.1
[ext:4.1]. -/
theorem crossVecW_null {K : Matrix n n ℂ} {D : Finset n} {a : n → ℝ} (ha : ∀ x ∈ D, 0 < a x)
    (hF : IsUnit (compress K Dᶜ).det) {t : ℝ} {v : D → ℂ}
    (hv : (schurW K D a).mulVec v = ((-t : ℝ) : ℂ) • v) :
    (K + Matrix.diagonal fun x => if x ∈ D then ((t * a x : ℝ) : ℂ) else 0).mulVec
        (crossVecW K D a v) = 0 ∧
      profMass a D (crossVecW K D a v) = ∑ x, ‖v x‖ ^ 2 := by
  have hs : ∀ x : D, (Real.sqrt (a x) : ℂ) ≠ 0 := fun x => by
    exact_mod_cast (Real.sqrt_pos.2 (ha x x.property)).ne'
  have hq : ∀ x : D, (Real.sqrt (a x) : ℂ) * Real.sqrt (a x) = a x := fun x => by
    exact_mod_cast Real.mul_self_sqrt (ha x x.property).le
  obtain ⟨h1, h2⟩ := crossing_rows hF fun x : D => (((Real.sqrt (a x))⁻¹ : ℝ) : ℂ) * v x
  have h3 := (crossing_blocks K D fun x : D => (((Real.sqrt (a x))⁻¹ : ℝ) : ℂ) * v x).1
  constructor
  · funext x
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Pi.zero_apply, crossVecW]
    by_cases hx : x ∈ D
    · have h4 := congrFun hv ⟨x, hx⟩
      rw [crossing_schurW] at h4
      rw [h1 ⟨x, hx⟩, ite_eq_left hx, congrFun h3 ⟨x, hx⟩]
      have h5 := hs ⟨x, hx⟩
      have h6 := hq ⟨x, hx⟩
      simp only [Pi.smul_apply, smul_eq_mul] at h4 h5 h6 ⊢
      push_cast at h4 ⊢
      rw [inv_mul_eq_iff_eq_mul₀ h5] at h4
      rw [h4, ← h6]
      field_simp
      ring
    · rw [h2 x hx, ite_eq_right hx, zero_mul, add_zero]
  · rw [profMass, ← Finset.sum_coe_sort D]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h4 := ha x x.property
    rw [crossVecW, congrFun h3 x, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt h4.le, mul_inv_cancel_left₀ h4.ne']

/-- A null vector of `K + t a` gives an eigenvector of the Schur complement at `-t`. -/
private theorem crossing_converse {K : Matrix n n ℂ} {D : Finset n} {a : n → ℝ}
    (ha : ∀ x ∈ D, 0 < a x) (hF : IsUnit (compress K Dᶜ).det) {t : ℝ} {ψ : n → ℂ}
    (h : (K + Matrix.diagonal fun x => if x ∈ D then ((t * a x : ℝ) : ℂ) else 0).mulVec ψ = 0) :
    (schurW K D a).mulVec (fun x => (Real.sqrt (a x) : ℂ) * ψ x) =
      ((-t : ℝ) : ℂ) • fun x : D => (Real.sqrt (a x) : ℂ) * ψ x := by
  have hK : ∀ x, K.mulVec ψ x = -((if x ∈ D then ((t * a x : ℝ) : ℂ) else 0) * ψ x) := fun x => by
    have := congrFun h x
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Pi.zero_apply] at this
    exact eq_neg_of_add_eq_zero_left this
  have h1 := crossing_unique hF (ψ := ψ) fun x hx => by rw [hK, ite_eq_right hx, zero_mul, neg_zero]
  funext x
  have hs : (Real.sqrt (a x) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (ha x x.property)).ne'
  have hq : (Real.sqrt (a x) : ℂ) * Real.sqrt (a x) = a x := by
    exact_mod_cast Real.mul_self_sqrt (ha x x.property).le
  have h2 : (fun y : D => (((Real.sqrt (a y))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (a y) : ℂ) * ψ y)) =
      fun y : D => ψ y := by
    funext y
    have : (Real.sqrt (a y) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (ha y y.property)).ne'
    push_cast
    exact inv_mul_cancel_left₀ this _
  rw [crossing_schurW, h2, ← (crossing_rows hF _).1 x, h1, hK, ite_eq_left x.property]
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [inv_mul_eq_iff_eq_mul₀ hs, ← hq]
  ring

/-! ### Eigenvalues of a self-adjoint matrix -/

/-- The coefficients of `M v` in the eigenbasis of `M`. -/
private theorem crossing_coef {M : Matrix n n ℂ} (hM : M.IsHermitian) (v : n → ℂ) (i : n) :
    inner ℂ (hM.eigenvectorBasis i) (WithLp.toLp 2 (M.mulVec v)) =
      (hM.eigenvalues i : ℂ) * inner ℂ (hM.eigenvectorBasis i) (WithLp.toLp 2 v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change M.mulVec v ⬝ᵥ star ⇑(hM.eigenvectorBasis i) =
    (hM.eigenvalues i : ℂ) * (v ⬝ᵥ star ⇑(hM.eigenvectorBasis i))
  have h : Matrix.vecMul (star ⇑(hM.eigenvectorBasis i)) M =
      star (M.mulVec ⇑(hM.eigenvectorBasis i)) := by
    rw [Matrix.star_mulVec, hM.eq]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, h, hM.mulVec_eigenvectorBasis,
    star_smul, star_trivial, smul_dotProduct, Complex.real_smul, dotProduct_comm]

/-- The form of a self-adjoint matrix in its eigenbasis. -/
private theorem crossing_form {M : Matrix n n ℂ} (hM : M.IsHermitian) (v : n → ℂ) :
    (star v ⬝ᵥ M.mulVec v).re =
      ∑ i, hM.eigenvalues i * ‖inner ℂ (hM.eigenvectorBasis i) (WithLp.toLp 2 v)‖ ^ 2 := by
  have h1 : star v ⬝ᵥ M.mulVec v = inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 (M.mulVec v)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [h1, ← hM.eigenvectorBasis.sum_inner_mul_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [crossing_coef, ← inner_conj_symm (WithLp.toLp 2 v), mul_left_comm, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- An eigenvalue is one of the listed eigenvalues. -/
private theorem crossing_exists {M : Matrix n n ℂ} (hM : M.IsHermitian) {v : n → ℂ} (hv : v ≠ 0)
    {μ : ℝ} (h : M.mulVec v = (μ : ℂ) • v) : ∃ i, hM.eigenvalues i = μ := by
  by_contra! hne
  refine hv ((WithLp.toLp_eq_zero 2).1 (norm_eq_zero.1 (sq_eq_zero_iff.1 ?_)))
  rw [← hM.eigenvectorBasis.sum_sq_norm_inner_right]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 := crossing_coef hM v i
  rw [h, WithLp.toLp_smul, inner_smul_right] at h1
  have h2 : ((μ : ℂ) - hM.eigenvalues i) *
      inner ℂ (hM.eigenvectorBasis i) (WithLp.toLp 2 v) = 0 := by rw [sub_mul, h1, sub_self]
  rw [(mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (by exact_mod_cast (hne i).symm)), norm_zero,
    zero_pow two_ne_zero]

/-- At a simple eigenvalue every eigenvector is a multiple of the one in the basis. -/
private theorem crossing_multiple {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (hinj : Function.Injective hM.eigenvalues) {v : n → ℂ} {i : n}
    (h : M.mulVec v = (hM.eigenvalues i : ℂ) • v) : ∃ c : ℂ, v = c • ⇑(hM.eigenvectorBasis i) := by
  refine ⟨inner ℂ (hM.eigenvectorBasis i) (WithLp.toLp 2 v), ?_⟩
  have h0 := hM.eigenvectorBasis.sum_repr (WithLp.toLp 2 v)
  rw [Finset.sum_eq_single i] at h0
  · rw [hM.eigenvectorBasis.repr_apply_apply] at h0
    exact (congrArg WithLp.ofLp h0).symm
  · intro j _ hj
    have h1 := crossing_coef hM v j
    rw [h, WithLp.toLp_smul, inner_smul_right] at h1
    have h2 : ((hM.eigenvalues i : ℂ) - hM.eigenvalues j) *
        inner ℂ (hM.eigenvectorBasis j) (WithLp.toLp 2 v) = 0 := by rw [sub_mul, h1, sub_self]
    rw [hM.eigenvectorBasis.repr_apply_apply, (mul_eq_zero.1 h2).resolve_left
      (sub_ne_zero.2 (by exact_mod_cast fun e => hj (hinj e).symm)), zero_smul]
  · simp

/-- The vectors of the eigenbasis are unit vectors. -/
private theorem crossing_unit {M : Matrix n n ℂ} (hM : M.IsHermitian) (i : n) :
    ∑ x, ‖hM.eigenvectorBasis i x‖ ^ 2 = 1 := by
  rw [← EuclideanSpace.norm_sq_eq, hM.eigenvectorBasis.orthonormal.1 i, one_pow]

/-- The ordered eigenvalues are monotone in the form, with a shift. -/
private theorem crossing_weyl {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {c : ℝ}
    (h : ∀ v : n → ℂ, (star v ⬝ᵥ A.mulVec v).re ≤ (star v ⬝ᵥ B.mulVec v).re + c * ∑ x, ‖v x‖ ^ 2)
    (i : n) : hA.eigenvalues i ≤ hB.eigenvalues i + c := by
  let σ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) : _ ≃ n).symm
  have ha : ∀ j k, σ j ≤ σ k → hA.eigenvalues k ≤ hA.eigenvalues j := fun j k hjk =>
    hA.eigenvalues₀_antitone hjk
  have hb : ∀ j k, σ j ≤ σ k → hB.eigenvalues k ≤ hB.eigenvalues j := fun j k hjk =>
    hB.eigenvalues₀_antitone hjk
  let f : EuclideanSpace ℂ n →ₗ[ℂ] ({j // j ≠ i} → ℂ) := LinearMap.pi fun j =>
    if σ j < σ i then (innerₛₗ ℂ (hB.eigenvectorBasis j)) else innerₛₗ ℂ (hA.eigenvectorBasis j)
  have hf : f.ker ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [finrank_euclideanSpace, Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_subtype_lt (x := i) (by simp)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
  have hv' : ∀ j, j ≠ i → (if σ j < σ i then inner ℂ (hB.eigenvectorBasis j) v
      else inner ℂ (hA.eigenvectorBasis j) v) = 0 := fun j hj => by
    have := congrFun (LinearMap.mem_ker.1 hv) ⟨j, hj⟩
    simp only [f, LinearMap.pi_apply, Pi.zero_apply] at this
    split_ifs at this ⊢ <;> simpa using this
  have hA1 : ∀ j, σ i < σ j → inner ℂ (hA.eigenvectorBasis j) v = 0 := fun j hj => by
    simpa [hj.not_gt] using hv' j fun e => by simp [e] at hj
  have hB1 : ∀ j, σ j < σ i → inner ℂ (hB.eigenvectorBasis j) v = 0 := fun j hj => by
    simpa [hj] using hv' j fun e => by simp [e] at hj
  have h1 : hA.eigenvalues i * ‖v‖ ^ 2 ≤ (star ⇑v ⬝ᵥ A.mulVec ⇑v).re := by
    rw [crossing_form hA, ← hA.eigenvectorBasis.sum_sq_norm_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases le_or_gt (σ j) (σ i) with hj | hj
    · exact mul_le_mul_of_nonneg_right (ha _ _ hj) (sq_nonneg _)
    · rw [hA1 j hj]
      simp
  have h2 : (star ⇑v ⬝ᵥ B.mulVec ⇑v).re ≤ hB.eigenvalues i * ‖v‖ ^ 2 := by
    rw [crossing_form hB, ← hB.eigenvectorBasis.sum_sq_norm_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases le_or_gt (σ i) (σ j) with hj | hj
    · exact mul_le_mul_of_nonneg_right (hb _ _ hj) (sq_nonneg _)
    · rw [hB1 j hj]
      simp
  have h3 := h ⇑v
  rw [← EuclideanSpace.norm_sq_eq] at h3
  have h4 : 0 < ‖v‖ ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ h4
  linarith

/-- The adjugate of `e - M` at an eigenvalue `e` is a multiple of the projection. -/
private theorem crossing_adjugate {M : Matrix n n ℂ} (hM : M.IsHermitian) (i : n) :
    ((hM.eigenvalues i : ℂ) • (1 : Matrix n n ℂ) - M).adjugate =
      (∏ j ∈ Finset.univ.erase i, ((hM.eigenvalues i : ℂ) - hM.eigenvalues j)) •
        Matrix.vecMulVec ⇑(hM.eigenvectorBasis i) (star ⇑(hM.eigenvectorBasis i)) := by
  set U : Matrix n n ℂ := (hM.eigenvectorUnitary : Matrix n n ℂ) with hU
  have h1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have h2 : U * star U = 1 := Unitary.coe_mul_star_self _
  have h3 : (hM.eigenvalues i : ℂ) • (1 : Matrix n n ℂ) - M =
      U * Matrix.diagonal (fun j => (hM.eigenvalues i : ℂ) - hM.eigenvalues j) * star U := by
    have hs : M = U * Matrix.diagonal (fun j => (hM.eigenvalues j : ℂ)) * star U :=
      hM.spectral_theorem
    rw [← Matrix.diagonal_sub, ← Matrix.smul_one_eq_diagonal, Matrix.mul_sub, Matrix.sub_mul, ← hs,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h2]
  have h4 : U.adjugate = U.det • star U := by
    calc U.adjugate = U.adjugate * (U * star U) := by rw [h2, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have h5 : (star U).adjugate = (star U).det • U := by
    calc (star U).adjugate = (star U).adjugate * (star U * U) := by rw [h1, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have h6 : U.det * (star U).det = 1 := by rw [← Matrix.det_mul, h2, Matrix.det_one]
  rw [h3, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, h4, h5,
    Matrix.adjugate_diagonal, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, h6,
    one_smul, ← Matrix.mul_assoc]
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    change hM.eigenvectorBasis i x * _ * star (hM.eigenvectorBasis i y) = _
    rw [Pi.star_apply]
    ring
  · intro k _ hk
    rw [Matrix.mul_diagonal, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk.symm, Finset.mem_univ i⟩)
      (sub_self _), mul_zero, zero_mul]
  · simp

/-! ### The branches of the family -/

omit [Fintype n] in
/-- The increment of the family. -/
private theorem crossing_increment (H : Matrix n n ℂ) (D : Finset n) (a : n → ℝ) (κ t s : ℝ) :
    crossHW H D a κ t = crossHW H D a κ s -
      ((t - s : ℝ) : ℂ) • Matrix.diagonal fun x => if x ∈ D then ((κ⁻¹ * a x : ℝ) : ℂ) else 0 := by
  ext x y
  simp only [crossHW, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- The form of the family. -/
private theorem crossing_form_shift (H : Matrix n n ℂ) (D : Finset n) (a : n → ℝ) (κ t s : ℝ)
    (v : n → ℂ) : (star v ⬝ᵥ (crossHW H D a κ t).mulVec v).re =
      (star v ⬝ᵥ (crossHW H D a κ s).mulVec v).re - (t - s) * (κ⁻¹ * profMass a D v) := by
  have h : star v ⬝ᵥ (Matrix.diagonal fun x =>
      if x ∈ D then ((κ⁻¹ * a x : ℝ) : ℂ) else 0).mulVec v = ((κ⁻¹ * profMass a D v : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter, profMass, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, mul_left_comm, Complex.star_def, Complex.conj_mul']
    push_cast
    ring
  rw [crossing_increment H D a κ t s, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, h, smul_eq_mul, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]

/-- Every branch is nonincreasing and continuous. -/
private theorem crossing_branch {H : Matrix n n ℂ} (hH : H.IsHermitian) (D : Finset n) {a : n → ℝ}
    (ha : ∀ x ∈ D, 0 < a x) {κ : ℝ} (hκ : 0 < κ) (i : n) :
    Antitone (fun t => (crossHW_isHermitian hH D a κ t).eigenvalues i) ∧
      Continuous fun t => (crossHW_isHermitian hH D a κ t).eigenvalues i := by
  have hq : ∀ v : n → ℂ, 0 ≤ profMass a D v := fun v =>
    Finset.sum_nonneg fun x hx => mul_nonneg (ha x hx).le (sq_nonneg _)
  have hq' : ∀ v : n → ℂ, profMass a D v ≤ (∑ x ∈ D, a x) * ∑ x, ‖v x‖ ^ 2 := fun v => by
    rw [profMass, Finset.sum_mul]
    exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun z _ => sq_nonneg ‖v z‖) (Finset.mem_univ x)) (ha x hx).le
  have h1 : Antitone fun t => (crossHW_isHermitian hH D a κ t).eigenvalues i := by
    intro s t hst
    have := crossing_weyl (crossHW_isHermitian hH D a κ t) (crossHW_isHermitian hH D a κ s)
      (c := 0) (fun v => ?_) i
    · simpa using this
    · rw [crossing_form_shift H D a κ t s v, zero_mul, add_zero, sub_le_self_iff]
      exact mul_nonneg (sub_nonneg.2 hst) (mul_nonneg (inv_nonneg.2 hκ.le) (hq v))
  have h2 : ∀ s t, s ≤ t → (crossHW_isHermitian hH D a κ s).eigenvalues i ≤
      (crossHW_isHermitian hH D a κ t).eigenvalues i + κ⁻¹ * (∑ x ∈ D, a x) * (t - s) := by
    intro s t hst
    refine crossing_weyl _ _ (fun v => ?_) i
    rw [crossing_form_shift H D a κ t s v]
    have := mul_le_mul_of_nonneg_left (hq' v)
      (mul_nonneg (sub_nonneg.2 hst) (inv_nonneg.2 hκ.le))
    linarith
  refine ⟨h1, (LipschitzWith.of_dist_le' (K := κ⁻¹ * ∑ x ∈ D, a x) fun s t => ?_).continuous⟩
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total s t with hst | hst
  · rw [abs_of_nonneg (sub_nonneg.2 (h1 hst)), abs_of_nonpos (sub_nonpos.2 hst)]
    linarith [h2 s t hst]
  · rw [abs_of_nonpos (sub_nonpos.2 (h1 hst)), abs_of_nonneg (sub_nonneg.2 hst)]
    linarith [h2 t s hst]

/-- The adjugate along a branch is continuous. -/
private theorem crossing_adjugate_continuous {H : Matrix n n ℂ} (hH : H.IsHermitian) (D : Finset n)
    {a : n → ℝ} (ha : ∀ x ∈ D, 0 < a x) {κ : ℝ} (hκ : 0 < κ) (i : n) :
    Continuous fun t => (((crossHW_isHermitian hH D a κ t).eigenvalues i : ℂ) •
      (1 : Matrix n n ℂ) - crossHW H D a κ t).adjugate := by
  refine Continuous.matrix_adjugate (Continuous.sub (Continuous.smul
    (Complex.continuous_ofReal.comp (crossing_branch hH D ha hκ i).2) continuous_const) ?_)
  refine continuous_const.sub (Continuous.matrix_diagonal (continuous_pi fun x => ?_))
  split_ifs
  · fun_prop
  · fun_prop

/-- At a shift with simple spectrum a branch has derivative `-κ⁻¹ ⟨ψ, a ψ⟩`, §4.5 [ext:3.5]. -/
private theorem crossing_deriv {H : Matrix n n ℂ} (hH : H.IsHermitian) (D : Finset n)
    {a : n → ℝ} (ha : ∀ x ∈ D, 0 < a x) {κ : ℝ} (hκ : 0 < κ) (i : n) {t₀ : ℝ}
    (hs : Function.Injective (crossHW_isHermitian hH D a κ t₀).eigenvalues) :
    HasDerivAt (fun t => (crossHW_isHermitian hH D a κ t).eigenvalues i)
      (-(κ⁻¹ * profMass a D ⇑((crossHW_isHermitian hH D a κ t₀).eigenvectorBasis i))) t₀ := by
  set e : ℝ → ℝ := fun t => (crossHW_isHermitian hH D a κ t).eigenvalues i with he
  set u : n → ℂ := ⇑((crossHW_isHermitian hH D a κ t₀).eigenvectorBasis i) with hu
  set R : ℝ → Matrix n n ℂ := fun t =>
    ((e t : ℂ) • (1 : Matrix n n ℂ) - crossHW H D a κ t).adjugate with hR
  set B : Matrix n n ℂ := Matrix.diagonal fun x => if x ∈ D then ((κ⁻¹ * a x : ℝ) : ℂ) else 0
    with hB
  have hRc : Continuous R := crossing_adjugate_continuous hH D ha hκ i
  set z : ℝ → ℂ := fun t => star u ⬝ᵥ (R t).mulVec u with hz
  set w : ℝ → ℂ := fun t => star u ⬝ᵥ B.mulVec ((R t).mulVec u) with hw
  have hzc : Continuous z :=
    Continuous.dotProduct continuous_const (hRc.matrix_mulVec continuous_const)
  have hwc : Continuous w := Continuous.dotProduct continuous_const
    (continuous_const.matrix_mulVec (hRc.matrix_mulVec continuous_const))
  have huu : star u ⬝ᵥ u = 1 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    exact_mod_cast crossing_unit (crossHW_isHermitian hH D a κ t₀) i
  set d : ℂ := ∏ j ∈ Finset.univ.erase i,
    ((e t₀ : ℂ) - (crossHW_isHermitian hH D a κ t₀).eigenvalues j) with hd
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 (by
    exact_mod_cast fun h => Finset.ne_of_mem_erase hj (hs h).symm)
  have hRu : (R t₀).mulVec u = d • u := by
    have : R t₀ = d • Matrix.vecMulVec u (star u) :=
      crossing_adjugate (crossHW_isHermitian hH D a κ t₀) i
    rw [this, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, huu]
    simp
  have hz0 : z t₀ = d := by
    simp only [hz, hRu, dotProduct_smul, huu, smul_eq_mul, mul_one]
  have hw0 : w t₀ = d * ((κ⁻¹ * profMass a D u : ℝ) : ℂ) := by
    simp only [hw, hRu, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [hB, dotProduct, Matrix.mulVec_diagonal, ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter, profMass, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, mul_left_comm, Complex.star_def, Complex.conj_mul']
    push_cast
    ring
  have key : ∀ t, ((e t - e t₀ : ℝ) : ℂ) * z t = -((t - t₀ : ℝ) : ℂ) * w t := by
    intro t
    have h1 : (crossHW H D a κ t).mulVec ((R t).mulVec u) = (e t : ℂ) • (R t).mulVec u := by
      have : ((e t : ℂ) • (1 : Matrix n n ℂ) - crossHW H D a κ t) * R t = 0 := by
        rw [hR, Matrix.mul_adjugate, Matrix.exists_mulVec_eq_zero_iff.1, zero_smul]
        refine ⟨⇑((crossHW_isHermitian hH D a κ t).eigenvectorBasis i), fun h0 => ?_, ?_⟩
        · have := crossing_unit (crossHW_isHermitian hH D a κ t) i
          simp [h0] at this
        · rw [Matrix.sub_mulVec, Matrix.IsHermitian.mulVec_eigenvectorBasis, Matrix.smul_mulVec,
            Matrix.one_mulVec]
          funext x
          simp [he]
      have h2 := congrArg (fun M => Matrix.mulVec M u) this
      simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.zero_mulVec] at h2
      exact (sub_eq_zero.1 h2).symm
    have h3 : star u ⬝ᵥ (crossHW H D a κ t₀).mulVec ((R t).mulVec u) = (e t₀ : ℂ) * z t := by
      have h4 : Matrix.vecMul (star u) (crossHW H D a κ t₀) = (e t₀ : ℂ) • star u := by
        have h5 : (crossHW H D a κ t₀).mulVec u = (e t₀ : ℂ) • u := by
          rw [hu, Matrix.IsHermitian.mulVec_eigenvectorBasis]
          funext x
          simp [he]
        have h6 := congrArg star h5
        rw [Matrix.star_mulVec, (crossHW_isHermitian hH D a κ t₀).eq, star_smul] at h6
        simpa using h6
      rw [Matrix.dotProduct_mulVec, h4, smul_dotProduct, smul_eq_mul]
    have h7 := congrArg (fun v => star u ⬝ᵥ v) h1
    simp only [dotProduct_smul, smul_eq_mul] at h7
    rw [crossing_increment H D a κ t t₀, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, h3,
      dotProduct_smul, smul_eq_mul] at h7
    have h8 : (e t₀ : ℂ) * z t - ((t - t₀ : ℝ) : ℂ) * w t = (e t : ℂ) * z t := h7
    push_cast at h8 ⊢
    linear_combination -h8
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Filter.Tendsto (fun t => (-(w t / z t)).re) (nhdsWithin t₀ {t₀}ᶜ)
      (nhds (-(κ⁻¹ * profMass a D u))) := by
    have h1 : ContinuousAt (fun t => (-(w t / z t)).re) t₀ :=
      Complex.continuous_re.continuousAt.comp
        (hwc.continuousAt.div hzc.continuousAt (by rwa [hz0])).neg
    have h2 : (-(w t₀ / z t₀)).re = -(κ⁻¹ * profMass a D u) := by
      rw [hw0, hz0, mul_div_cancel_left₀ _ hd0, Complex.neg_re, Complex.ofReal_re]
    rw [← h2]
    exact h1.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hne : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, z t ≠ 0 :=
    (hzc.continuousAt.eventually_ne (by rwa [hz0])).filter_mono nhdsWithin_le_nhds
  filter_upwards [hne, self_mem_nhdsWithin] with t ht htt
  have htt' : ((t - t₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 htt
  have h1 : -(w t / z t) = ((slope e t₀ t : ℝ) : ℂ) := by
    rw [slope_def_field, Complex.ofReal_div, eq_div_iff htt', ← neg_div, div_mul_eq_mul_div,
      div_eq_iff ht]
    linear_combination -key t
  rw [h1, Complex.ofReal_re]

/-- The weighted mass and the mark along a branch agree with measurable functions of the shift
where the spectrum is simple. -/
private theorem crossing_measurable {H : Matrix n n ℂ} (hH : H.IsHermitian) (D : Finset n)
    {a : n → ℝ} (ha : ∀ x ∈ D, 0 < a x) {κ : ℝ} (hκ : 0 < κ) {m : ℝ → ℝ → (n → ℂ) → ℝ≥0∞}
    (hm : Measurable fun p : ℝ × ℝ × (n → ℂ) => m p.1 p.2.1 p.2.2)
    (hD : ∀ t e, StateMark D (m t e)) (i : n) :
    ∃ (q : ℝ → ℝ) (g : ℝ → ℝ≥0∞), Measurable q ∧ Measurable g ∧
      ∀ t, Function.Injective (crossHW_isHermitian hH D a κ t).eigenvalues →
        q t = profMass a D ⇑((crossHW_isHermitian hH D a κ t).eigenvectorBasis i) ∧
        g t = m t ((crossHW_isHermitian hH D a κ t).eigenvalues i)
          ⇑((crossHW_isHermitian hH D a κ t).eigenvectorBasis i) := by
  set e : n → ℝ → ℝ := fun j t => (crossHW_isHermitian hH D a κ t).eigenvalues j with he
  set d : ℝ → ℂ := fun t => ∏ j ∈ Finset.univ.erase i, ((e i t : ℂ) - e j t) with hd
  have hec : ∀ j, Continuous (e j) := fun j => (crossing_branch hH D ha hκ j).2
  have hdc : Continuous d := continuous_finsetProd _ fun j _ =>
    (Complex.continuous_ofReal.comp (hec i)).sub (Complex.continuous_ofReal.comp (hec j))
  set P : ℝ → n → n → ℂ := fun t x y => (d t)⁻¹ *
    ((e i t : ℂ) • (1 : Matrix n n ℂ) - crossHW H D a κ t).adjugate x y with hP
  have hPm : ∀ x y, Measurable fun t => P t x y := fun x y =>
    hdc.measurable.inv.mul
      ((crossing_adjugate_continuous hH D ha hκ i).matrix_elem x y).measurable
  refine ⟨fun t => ∑ x ∈ D, a x * (P t x x).re, fun t => ∑ x, m t (e i t) fun y => P t y x,
    ?_, ?_, fun t ht => ?_⟩
  · exact Finset.measurable_sum _ fun x _ =>
      (Complex.measurable_re.comp (hPm x x)).const_mul (a x)
  · exact Finset.measurable_sum _ fun x _ => hm.comp (measurable_id.prodMk
      ((hec i).measurable.prodMk (Measurable.of_eval fun y => hPm y x)))
  set u : n → ℂ := ⇑((crossHW_isHermitian hH D a κ t).eigenvectorBasis i) with hu
  have hPu : ∀ x y, P t x y = u x * star (u y) := by
    intro x y
    have hd0 : d t ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 (by
      exact_mod_cast fun h => Finset.ne_of_mem_erase hj (ht h).symm)
    have h1 := congrFun (congrFun (crossing_adjugate (crossHW_isHermitian hH D a κ t) i) x) y
    simp only [hP]
    rw [h1, Matrix.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hd0, Matrix.vecMulVec_apply,
      Pi.star_apply]
  constructor
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [hPu, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  · have h1 : ∀ x, m t (e i t) (fun y => P t y x) =
        ENNReal.ofReal (‖u x‖ ^ 2) * m t (e i t) u := by
      intro x
      rw [← norm_star (u x), ← (hD t (e i t)).smul]
      congr 1
      funext y
      rw [hPu, Pi.smul_apply, smul_eq_mul, mul_comm]
    simp only [h1]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
      crossing_unit (crossHW_isHermitian hH D a κ t) i, ENNReal.ofReal_one, one_mul]

/-! ### The roots at a fixed energy -/

/-- `K + t a` on `D` annihilates `ψ` if and only if `ψ` solves the equation of `H(t)` at the
energy `E`. -/
private theorem crossing_link (H : Matrix n n ℂ) (D : Finset n) (a : n → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (E t : ℝ) (ψ : n → ℂ) :
    (crossK H κ E + Matrix.diagonal fun x =>
        if x ∈ D then ((t * a x : ℝ) : ℂ) else 0).mulVec ψ = 0 ↔
      (crossHW H D a κ t).mulVec ψ = (E : ℂ) • ψ := by
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have h : (crossK H κ E + Matrix.diagonal fun x =>
      if x ∈ D then ((t * a x : ℝ) : ℂ) else 0) =
        (κ : ℂ) • ((E : ℂ) • (1 : Matrix n n ℂ) - crossHW H D a κ t) := by
    ext x y
    simp only [crossK, crossHW, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> field_simp <;> ring
  rw [h, Matrix.smul_mulVec, smul_eq_zero_iff_right hκ', Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero, eq_comm]

omit [Fintype n] [DecidableEq n] in
/-- The weighted mass has degree two, is nonnegative, and is zero only for a vector that vanishes
on `D`. -/
private theorem crossing_mass {D : Finset n} {a : n → ℝ} (ha : ∀ x ∈ D, 0 < a x) (ψ : n → ℂ) :
    (∀ c : ℂ, profMass a D (c • ψ) = ‖c‖ ^ 2 * profMass a D ψ) ∧ 0 ≤ profMass a D ψ ∧
      (profMass a D ψ = 0 → ∀ x ∈ D, ψ x = 0) := by
  have h : ∀ x ∈ D, 0 ≤ a x * ‖ψ x‖ ^ 2 := fun x hx => mul_nonneg (ha x hx).le (sq_nonneg _)
  refine ⟨fun c => ?_, Finset.sum_nonneg h, fun h0 x hx => ?_⟩
  · simp only [profMass, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  · have h1 := (Finset.sum_eq_zero_iff_of_nonneg h).1 h0 x hx
    simpa [(ha x hx).ne'] using h1

/-- The sum over the eigenvalues of the Schur complement at an energy `E` is the sum over the
branches that pass through `E`, §4.5 [ext:3.5]. -/
private theorem crossing_roots {H : Matrix n n ℂ} (hH : H.IsHermitian) (D : Finset n) {a : n → ℝ}
    (ha : ∀ x ∈ D, 0 < a x) {κ : ℝ} (hκ : 0 < κ) {E : ℝ}
    (hF : IsUnit (compress (crossK H κ E) Dᶜ).det) {A : n → Set ℝ}
    (hA : ∀ i t, t ∈ A i ↔ Function.Injective (crossHW_isHermitian hH D a κ t).eigenvalues ∧
      0 < profMass a D ⇑((crossHW_isHermitian hH D a κ t).eigenvectorBasis i))
    (hinj : ∀ i, Set.InjOn (fun t => (crossHW_isHermitian hH D a κ t).eigenvalues i) (A i))
    (hE : ∀ t i, (crossHW_isHermitian hH D a κ t).eigenvalues i = E →
      Function.Injective (crossHW_isHermitian hH D a κ t).eigenvalues)
    {f : ℝ → (n → ℂ) → ℝ≥0∞} (hf : ∀ (t : ℝ) (c : ℂ) (ψ : n → ℂ),
      f t (c • ψ) = ENNReal.ofReal (‖c‖ ^ 2) * f t ψ)
    {W : n → ℝ → ℝ≥0∞} (hW : ∀ i, ∀ t ∈ A i,
      (crossHW_isHermitian hH D a κ t).eigenvalues i = E → W i E = ENNReal.ofReal
        (profMass a D ⇑((crossHW_isHermitian hH D a κ t).eigenvectorBasis i))⁻¹ *
          f t ⇑((crossHW_isHermitian hH D a κ t).eigenvectorBasis i)) :
    ∑ i : D, f (-(schurW_isHermitian (crossH_isHermitian hH D κ E).2 D a).eigenvalues i)
        (crossVecW (crossK H κ E) D a
          ⇑((schurW_isHermitian (crossH_isHermitian hH D κ E).2 D a).eigenvectorBasis i)) =
      ∑ i, ((fun t => (crossHW_isHermitian hH D a κ t).eigenvalues i) '' A i).indicator
        (W i) E := by
  set hS := schurW_isHermitian (crossH_isHermitian hH D κ E).2 D a
  have hroot : ∀ j : D, ∃ (i : n) (c : ℂ), -hS.eigenvalues j ∈ A i ∧
      (crossHW_isHermitian hH D a κ (-hS.eigenvalues j)).eigenvalues i = E ∧
      crossVecW (crossK H κ E) D a ⇑(hS.eigenvectorBasis j) =
        c • ⇑((crossHW_isHermitian hH D a κ (-hS.eigenvalues j)).eigenvectorBasis i) ∧
      c ≠ 0 ∧ f (-hS.eigenvalues j) (crossVecW (crossK H κ E) D a ⇑(hS.eigenvectorBasis j)) =
        W i E := by
    intro j
    have hv : (schurW (crossK H κ E) D a).mulVec ⇑(hS.eigenvectorBasis j) =
        ((-(-hS.eigenvalues j) : ℝ) : ℂ) • ⇑(hS.eigenvectorBasis j) := by
      rw [neg_neg, hS.mulVec_eigenvectorBasis]
      exact funext fun x => Complex.real_smul
    obtain ⟨h1, h2⟩ := crossVecW_null ha hF hv
    rw [crossing_unit hS j] at h2
    rw [crossing_link H D a hκ] at h1
    set φ := crossVecW (crossK H κ E) D a ⇑(hS.eigenvectorBasis j)
    set t := -hS.eigenvalues j
    have h0 : φ ≠ 0 := fun h => by
      rw [h] at h2
      simp [profMass] at h2
    obtain ⟨i, hi⟩ := crossing_exists (crossHW_isHermitian hH D a κ t) h0 h1
    have hsimple := hE t i hi
    obtain ⟨c, hc⟩ := crossing_multiple (crossHW_isHermitian hH D a κ t) hsimple
      (i := i) (by rw [hi]; exact h1)
    obtain ⟨h3, h4, -⟩ :=
      crossing_mass ha ⇑((crossHW_isHermitian hH D a κ t).eigenvectorBasis i)
    have h5 := h3 c
    rw [← hc, h2] at h5
    have h6 : 0 < profMass a D ⇑((crossHW_isHermitian hH D a κ t).eigenvectorBasis i) :=
      h4.lt_of_ne fun h => by rw [← h, mul_zero] at h5; exact one_ne_zero h5
    have hmem : t ∈ A i := (hA i t).2 ⟨hsimple, h6⟩
    refine ⟨i, c, hmem, hi, hc, fun h => h0 (by rw [hc, h, zero_smul]), ?_⟩
    rw [hW i t hmem hi, hc, hf, eq_inv_of_mul_eq_one_left h5.symm]
  choose I c hIA hIE hIc hc0 hIW using hroot
  refine Fintype.sum_of_injective I (fun j k hjk => ?_) _ _ (fun i hi => ?_) fun j => ?_
  · by_contra hne
    have ht : -hS.eigenvalues j = -hS.eigenvalues k :=
      hinj (I k) (hjk ▸ hIA j) (hIA k) ((hjk ▸ hIE j).trans (hIE k).symm)
    have h1 := hIc j
    rw [ht, hjk] at h1
    have h2 : ∀ x : D, c k * hS.eigenvectorBasis j x = c j * hS.eigenvectorBasis k x := by
      intro x
      have hs : (((Real.sqrt (a x))⁻¹ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (inv_pos.2 (Real.sqrt_pos.2 (ha x x.property))).ne'
      have h3 : ∀ v : D → ℂ, crossVecW (crossK H κ E) D a v x =
          (((Real.sqrt (a x))⁻¹ : ℝ) : ℂ) * v x := fun v =>
        congrFun (crossing_blocks (crossK H κ E) D _).1 x
      have h4 := congrFun h1 x
      have h5 := congrFun (hIc k) x
      rw [h3, Pi.smul_apply, smul_eq_mul] at h4 h5
      refine mul_left_cancel₀ hs ?_
      linear_combination c k * h4 - c j * h5
    have h6 : c k • hS.eigenvectorBasis j = c j • hS.eigenvectorBasis k := by
      ext x
      exact h2 x
    have h7 := congrArg (fun v => inner ℂ (hS.eigenvectorBasis j) v) h6
    simp only [inner_smul_right] at h7
    rw [hS.eigenvectorBasis.orthonormal.2 hne, inner_self_eq_norm_sq_to_K,
      hS.eigenvectorBasis.orthonormal.1 j] at h7
    exact hc0 k (by simpa using h7)
  · refine Set.indicator_of_notMem ?_ _
    rintro ⟨t, ht, hte⟩
    obtain ⟨hsimple, hq⟩ := (hA i t).1 ht
    refine hi ?_
    set ψ := ⇑((crossHW_isHermitian hH D a κ t).eigenvectorBasis i) with hψ
    have h1 : (crossHW H D a κ t).mulVec ψ = (E : ℂ) • ψ := by
      rw [hψ, Matrix.IsHermitian.mulVec_eigenvectorBasis, ← hte]
      exact funext fun x => Complex.real_smul
    have h2 := crossing_converse ha hF ((crossing_link H D a hκ E t ψ).2 h1)
    have h3 : (fun x : D => (Real.sqrt (a x) : ℂ) * ψ x) ≠ 0 := by
      intro h0
      refine hq.ne' (Finset.sum_eq_zero fun x hx => ?_)
      have h4 := congrFun h0 ⟨x, hx⟩
      have h5 : (Real.sqrt (a x) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (ha x hx)).ne'
      rw [(mul_eq_zero.1 h4).resolve_left h5]
      simp
    obtain ⟨j, hj⟩ := crossing_exists hS h3 h2
    have h6 : -hS.eigenvalues j = t := by rw [hj, neg_neg]
    refine ⟨j, hsimple ?_⟩
    have h7 := hIE j
    rw [h6] at h7
    exact h7.trans hte.symm
  · have h1 : E ∈ (fun t => (crossHW_isHermitian hH D a κ t).eigenvalues (I j)) '' A (I j) :=
      ⟨_, hIA j, hIE j⟩
    rw [hIW j, Set.indicator_of_mem h1]

/-- The change of variables before (5.1) [pt:schur] for a positive profile `a` on `D`, a density `ρ`
of the shift and a mark `m` of the shift, the energy and the eigenvector. -/
theorem crossing_weighted {H : Matrix n n ℂ} (hH : H.IsHermitian) (D : Finset n) {a : n → ℝ}
    (ha : ∀ x ∈ D, 0 < a x) {κ : ℝ} (hκ : 0 < κ)
    (hs : {t : ℝ | ¬Function.Injective (crossHW_isHermitian hH D a κ t).eigenvalues}.Finite)
    {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) {m : ℝ → ℝ → (n → ℂ) → ℝ≥0∞}
    (hm : Measurable fun p : ℝ × ℝ × (n → ℂ) => m p.1 p.2.1 p.2.2)
    (hD : ∀ t e, StateMark D (m t e)) {J : Set ℝ} (hJ : MeasurableSet J) :
    ∫⁻ t, ρ t * ∑ i, J.indicator
        (fun e => m t e ⇑((crossHW_isHermitian hH D a κ t).eigenvectorBasis i))
        ((crossHW_isHermitian hH D a κ t).eigenvalues i) =
      ENNReal.ofReal κ * ∫⁻ E in J, ∑ i : D,
        ρ (-(schurW_isHermitian (crossH_isHermitian hH D κ E).2 D a).eigenvalues i) *
          m (-(schurW_isHermitian (crossH_isHermitian hH D κ E).2 D a).eigenvalues i) E
            (crossVecW (crossK H κ E) D a
              ⇑((schurW_isHermitian (crossH_isHermitian hH D κ E).2 D a).eigenvectorBasis i)) := by
  set Z : Set ℝ :=
    {t : ℝ | ¬Function.Injective (crossHW_isHermitian hH D a κ t).eigenvalues} with hZ
  set e : n → ℝ → ℝ := fun i t => (crossHW_isHermitian hH D a κ t).eigenvalues i with he
  have hbr := fun i => crossing_branch hH D ha hκ i
  choose q g hqm hgm hqg using fun i => crossing_measurable hH D ha hκ hm hD i
  set A : n → Set ℝ := fun i => Zᶜ ∩ {t | 0 < q i t} with hAdef
  have hZs : ∀ t, t ∉ Z → Function.Injective (crossHW_isHermitian hH D a κ t).eigenvalues :=
    fun t ht => not_not.1 ht
  have hA : ∀ i t, t ∈ A i ↔ Function.Injective (crossHW_isHermitian hH D a κ t).eigenvalues ∧
      0 < profMass a D ⇑((crossHW_isHermitian hH D a κ t).eigenvectorBasis i) := fun i t => by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hZs t h1, (hqg i t (hZs t h1)).1 ▸ h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨not_not.2 h1, by rw [Set.mem_ofPred_eq, (hqg i t h1).1]; exact h2⟩
  have hAm : ∀ i, MeasurableSet (A i) := fun i =>
    hs.measurableSet.compl.inter (measurableSet_lt measurable_const (hqm i))
  have hder : ∀ i, ∀ t ∈ A i, HasDerivAt (e i) (-(κ⁻¹ * q i t)) t := fun i t ht => by
    rw [(hqg i t (hZs t ht.1)).1]
    exact crossing_deriv hH D ha hκ i (hZs t ht.1)
  have hlt : ∀ i, ∀ s ∈ A i, ∀ t, s < t → e i s ≠ e i t := by
    intro i s hs' t hst h
    have h1 : ∀ r ∈ Set.Icc s t, e i r = e i s := fun r hr =>
      le_antisymm ((hbr i).1 hr.1) (h.le.trans ((hbr i).1 hr.2))
    have h2 : HasDerivWithinAt (e i) 0 (Set.Icc s t) s :=
      (hasDerivWithinAt_const s _ (e i s)).congr h1 rfl
    have h3 := (uniqueDiffOn_Icc hst s (Set.left_mem_Icc.2 hst.le)).eq_deriv _
      (hder i s hs').hasDerivWithinAt h2
    have h4 : 0 < κ⁻¹ * q i s := mul_pos (inv_pos.2 hκ) hs'.2
    linarith
  have hinj : ∀ i, Set.InjOn (e i) (A i) := fun i s hs' t ht h => by
    rcases lt_trichotomy s t with hst | hst | hst
    · exact absurd h (hlt i s hs' t hst)
    · exact hst
    · exact absurd h.symm (hlt i t ht s hst)
  have hW : ∀ i, ∃ W : ℝ → ℝ≥0∞, Measurable W ∧
      ∀ t ∈ A i, W (e i t) = ρ t * (ENNReal.ofReal (q i t)⁻¹ * g i t) := by
    intro i
    obtain ⟨W, hWm, hWe⟩ := ((hbr i).2.continuousOn.measurableEmbedding (hAm i)
      (hinj i)).exists_measurable_extend
        (g := fun t : A i => ρ t * (ENNReal.ofReal (q i t)⁻¹ * g i t))
        ((hρ.mul ((hqm i).inv.ennreal_ofReal.mul (hgm i))).comp measurable_subtypeVal)
        fun _ => ⟨0⟩
    exact ⟨W, hWm, fun t ht => congrFun hWe ⟨t, ht⟩⟩
  choose W hWm hWe using hW
  have hem : ∀ i, Measurable (e i) := fun i => (hbr i).2.measurable
  have hleft : ∫⁻ t, ρ t * ∑ i, J.indicator
      (fun e => m t e ⇑((crossHW_isHermitian hH D a κ t).eigenvectorBasis i)) (e i t) =
        ∑ i, ∫⁻ t in A i, ENNReal.ofReal (q i t) * J.indicator (W i) (e i t) := by
    have h1 : ∀ᵐ t, ρ t * ∑ i, J.indicator
        (fun e => m t e ⇑((crossHW_isHermitian hH D a κ t).eigenvectorBasis i)) (e i t) =
          ∑ i, (A i).indicator
            (fun t => ENNReal.ofReal (q i t) * J.indicator (W i) (e i t)) t := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hs.measure_zero volume)] with t ht
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨h2, h3⟩ := hqg i t (hZs t ht)
      by_cases hAt : t ∈ A i
      · rw [Set.indicator_of_mem hAt]
        by_cases hJt : e i t ∈ J
        · have h4 : ENNReal.ofReal (q i t) * ENNReal.ofReal (q i t)⁻¹ = 1 := by
            rw [← ENNReal.ofReal_mul hAt.2.le, mul_inv_cancel₀ (ne_of_gt hAt.2), ENNReal.ofReal_one]
          rw [Set.indicator_of_mem hJt, Set.indicator_of_mem hJt, hWe i t hAt, ← h3,
            mul_left_comm, ← mul_assoc (ENNReal.ofReal (q i t)), h4, one_mul]
        · rw [Set.indicator_of_notMem hJt, Set.indicator_of_notMem hJt, mul_zero, mul_zero]
      · have h4 : profMass a D ⇑((crossHW_isHermitian hH D a κ t).eigenvectorBasis i) = 0 := by
          obtain ⟨-, h5, -⟩ :=
            crossing_mass ha ⇑((crossHW_isHermitian hH D a κ t).eigenvectorBasis i)
          refine le_antisymm (not_lt.1 fun h6 => hAt ((hA i t).2 ⟨hZs t ht, h6⟩)) h5
        have h5 := (hD t (e i t)).null _ ((crossing_mass ha _).2.2 h4)
        rw [Set.indicator_of_notMem hAt]
        by_cases hJt : e i t ∈ J
        · rw [Set.indicator_of_mem hJt, h5, mul_zero]
        · rw [Set.indicator_of_notMem hJt, mul_zero]
    rw [lintegral_congr_ae h1, lintegral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => lintegral_indicator (hAm i) _
    · exact fun i _ => ((hqm i).ennreal_ofReal.mul
        (((hWm i).indicator hJ).comp (hem i))).indicator (hAm i)
  have hnull : ∀ᵐ E : ℝ, IsUnit (compress (crossK H κ E) Dᶜ).det ∧
      ∀ t i, e i t = E → Function.Injective (crossHW_isHermitian hH D a κ t).eigenvalues := by
    have h1 : (Set.range (compress_isHermitian hH Dᶜ).eigenvalues).Finite := Set.finite_range _
    have h2 : (⋃ t ∈ Z, Set.range fun i => e i t).Finite :=
      hs.biUnion fun t _ => Set.finite_range _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h1.measure_zero volume),
      measure_eq_zero_iff_ae_notMem.1 (h2.measure_zero volume)] with E hE1 hE2
    constructor
    · rw [isUnit_iff_ne_zero]
      intro h0
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      refine hE1 (crossing_exists (compress_isHermitian hH Dᶜ) hv0 ?_)
      have h3 : compress (crossK H κ E) Dᶜ = (κ : ℂ) •
          ((E : ℂ) • (1 : Matrix (Dᶜ : Finset n) (Dᶜ : Finset n) ℂ) - compress H Dᶜ) := by
        ext x y
        by_cases hxy : x = y
        · subst hxy
          simp [compress, crossK]
        · have hxy' : (x : n) ≠ y := fun h => hxy (Subtype.ext h)
          simp [compress, crossK, Matrix.one_apply_ne hxy, Matrix.one_apply_ne hxy']
      have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
      rw [h3, Matrix.smul_mulVec, smul_eq_zero_iff_right hκ', Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
      exact hv.symm
    · intro t i hti
      by_contra hns
      exact hE2 (Set.mem_biUnion (show t ∈ Z from hns) ⟨i, hti⟩)
  have himage : ∀ i, MeasurableSet (e i '' A i) := fun i =>
    (hAm i).image_of_continuousOn_injOn (hbr i).2.continuousOn (hinj i)
  have hright : ∫⁻ E in J, ∑ i : D,
      ρ (-(schurW_isHermitian (crossH_isHermitian hH D κ E).2 D a).eigenvalues i) *
        m (-(schurW_isHermitian (crossH_isHermitian hH D κ E).2 D a).eigenvalues i) E
          (crossVecW (crossK H κ E) D a
            ⇑((schurW_isHermitian (crossH_isHermitian hH D κ E).2 D a).eigenvectorBasis i)) =
      ∑ i, ∫⁻ t in A i, ENNReal.ofReal (κ⁻¹ * q i t) * J.indicator (W i) (e i t) := by
    have h1 : ∀ᵐ E : ℝ, ∑ i : D,
        ρ (-(schurW_isHermitian (crossH_isHermitian hH D κ E).2 D a).eigenvalues i) *
          m (-(schurW_isHermitian (crossH_isHermitian hH D κ E).2 D a).eigenvalues i) E
            (crossVecW (crossK H κ E) D a
              ⇑((schurW_isHermitian (crossH_isHermitian hH D κ E).2 D a).eigenvectorBasis i)) =
        ∑ i, (e i '' A i).indicator (W i) E := by
      filter_upwards [hnull] with E hE
      refine crossing_roots hH D ha hκ hE.1 hA hinj hE.2 (f := fun t ψ => ρ t * m t E ψ)
        (fun t c ψ => by rw [(hD t E).smul, mul_left_comm]) fun i t ht hte => ?_
      obtain ⟨h2, h3⟩ := hqg i t (hZs t ht.1)
      have h4 := hWe i t ht
      rw [h2, h3] at h4
      rw [← hte, mul_left_comm]
      exact h4
    rw [lintegral_congr_ae (ae_restrict_of_ae h1), lintegral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← lintegral_indicator hJ, Set.indicator_indicator, Set.inter_comm,
        ← Set.indicator_indicator, lintegral_indicator (himage i),
        lintegral_image_eq_lintegral_abs_deriv_mul (hAm i)
          (fun t ht => (hder i t ht).hasDerivWithinAt) (hinj i)]
      refine setLIntegral_congr_fun (hAm i) fun t ht => ?_
      have h2 : 0 ≤ κ⁻¹ * q i t := mul_nonneg (inv_pos.2 hκ).le ht.2.le
      simp only [abs_neg, abs_of_nonneg h2]
    · exact fun i _ => (hWm i).indicator (himage i)
  refine hleft.trans ?_
  rw [hright, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (hAm i) fun t _ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hκ.le, mul_inv_cancel_left₀ hκ.ne']

/-! ### Simple spectrum along the family -/

/-- A sign does not change the simplicity of the spectrum. -/
private theorem crossing_sign {M M' : Matrix n n ℂ} (hM : M.IsHermitian) (hM' : M'.IsHermitian)
    {sg : ℝ} (hsg : IsEdgeSign sg) (h : M' = (sg : ℂ) • M)
    (hinj : Function.Injective hM.eigenvalues) : Function.Injective hM'.eigenvalues := by
  have hsq : (sg : ℂ) * sg = 1 := by rcases hsg with rfl | rfl <;> simp
  have h1 : ∀ i, M.mulVec ⇑(hM'.eigenvectorBasis i) =
      ((sg * hM'.eigenvalues i : ℝ) : ℂ) • ⇑(hM'.eigenvectorBasis i) := by
    intro i
    have h2 : M = (sg : ℂ) • M' := by rw [h, smul_smul, hsq, one_smul]
    rw [h2, Matrix.smul_mulVec, hM'.mulVec_eigenvectorBasis]
    funext x
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  have h0 : ∀ i, ⇑(hM'.eigenvectorBasis i) ≠ 0 := fun i h0 => by
    have := crossing_unit hM' i
    simp [h0] at this
  intro i j hij
  by_contra hne
  obtain ⟨k, hk⟩ := crossing_exists hM (h0 i) (h1 i)
  obtain ⟨c, hc⟩ := crossing_multiple hM hinj (i := k) (by rw [hk]; exact h1 i)
  obtain ⟨d, hd⟩ := crossing_multiple hM hinj (i := k) (by rw [hk, hij]; exact h1 j)
  have hc' : hM'.eigenvectorBasis i = c • hM.eigenvectorBasis k := WithLp.ofLp_injective 2 hc
  have hd' : hM'.eigenvectorBasis j = d • hM.eigenvectorBasis k := WithLp.ofLp_injective 2 hd
  have h2 : inner ℂ (hM'.eigenvectorBasis i) (hM'.eigenvectorBasis j) = 0 :=
    hM'.eigenvectorBasis.orthonormal.2 hne
  rw [hc', hd', inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
    hM.eigenvectorBasis.orthonormal.1 k] at h2
  have h3 : c = 0 ∨ d = 0 := by simpa using h2
  rcases h3 with h3 | h3
  · exact h0 i (by rw [hc, h3, zero_smul])
  · exact h0 j (by rw [hd, h3, zero_smul])

/-- The family along a profile is the torus operator at a sample moved along a line. -/
private theorem crossing_line {l : ℕ} [NeZero l] (sg : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (V : Site l → ℝ) (D : Finset (Site l)) (a : Site l → ℝ) (κ t : ℝ) :
    crossHW (torusH sg lam V) D a κ t =
      torusH sg lam fun x => V x - t * if x ∈ D then lam⁻¹ * (κ⁻¹ * a x) else 0 := by
  have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  ext x y
  simp only [crossHW, torusH, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.diagonal_apply]
  split_ifs
  · push_cast
    linear_combination (t * (κ : ℂ)⁻¹ * a x) * mul_inv_cancel₀ hl
  all_goals
    push_cast
    ring

/-- The torus operator of either sign has simple spectrum where the discriminant does not
vanish. -/
private theorem crossing_disc {l : ℕ} [NeZero l] {sg lam : ℝ} (hsg : IsEdgeSign sg)
    (hlam : 0 < lam) (W : Site l → ℝ)
    (h : MvPolynomial.eval (fun x => sg * W x)
      (Anderson2D.simple_discriminant l (invDisorder lam)) ≠ 0) :
    Function.Injective (torusH_isHermitian sg lam W).eigenvalues := by
  have h1 := (Anderson2D.simple_discriminant_eval_ne_zero_iff _ _).1 h
  refine crossing_sign _ (torusH_isHermitian sg lam W) hsg ?_ h1
  have h2 := hamiltonian_invDisorder hlam fun x => sg * W x
  rw [bridge_hamiltonian] at h2
  rw [h2, torusH, smul_add]
  congr 1
  ext x y
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  rcases hsg with rfl | rfl <;> split_ifs <;> push_cast <;> ring

/-- For almost every sample the spectrum of the family along any profile is simple except at
finitely many shifts, §5.1 [ext:4.1]. -/
theorem crossing_weighted_simple {l : ℕ} [NeZero l] {sg lam : ℝ} (hsg : IsEdgeSign sg)
    (hlam : 0 < lam) (D : Finset (Site l)) (a : Site l → ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ V ∂noiseLaw l, {t : ℝ | ¬Function.Injective
      (crossHW_isHermitian (torusH_isHermitian sg lam V) D a κ t).eigenvalues}.Finite := by
  set p := Anderson2D.simple_discriminant l (invDisorder lam) with hp
  have hM : 0 < invDisorder lam := by
    unfold invDisorder
    positivity
  have h1 : ∀ᵐ ω ∂noiseLaw l, MvPolynomial.eval ω p ≠ 0 :=
    Anderson2D.mvPolynomial_ae_eval_ne_zero (Anderson2D.simple_discriminant_ne_zero hM)
  filter_upwards [(noiseLaw_sign (l := l) hsg).quasiMeasurePreserving.ae h1] with V hV
  set b : Site l → ℝ := fun x => if x ∈ D then lam⁻¹ * (κ⁻¹ * a x) else 0 with hb
  set r : Polynomial ℝ := MvPolynomial.aeval
    (fun x => Polynomial.C (sg * V x) - Polynomial.X * Polynomial.C (sg * b x)) p with hr
  have hev : ∀ t, Polynomial.eval t r =
      MvPolynomial.eval (fun x => sg * (V x - t * b x)) p := by
    intro t
    rw [← Polynomial.coe_aeval_eq_eval, hr, MvPolynomial.comp_aeval_apply,
      ← MvPolynomial.coe_aeval_eq_eval]
    have : ∀ x, Polynomial.aeval t
        (Polynomial.C (sg * V x) - Polynomial.X * Polynomial.C (sg * b x)) =
          sg * (V x - t * b x) := fun x => by
      simp
      ring
    simp only [this]
    rfl
  have hr0 : r ≠ 0 := by
    intro h0
    have := hev 0
    rw [h0, Polynomial.eval_zero] at this
    exact hV (by simpa using this.symm)
  refine (Polynomial.finite_setOfPred_isRoot hr0).subset fun t ht => ?_
  by_contra hroot
  refine ht ?_
  have h2 : MvPolynomial.eval (fun x => sg * (V x - t * b x)) p ≠ 0 := by
    rw [← hev]
    exact hroot
  have h3 := crossing_disc hsg hlam (fun x => V x - t * b x) h2
  have h4 : crossHW (torusH sg lam V) D a κ t = torusH sg lam fun x => V x - t * b x :=
    crossing_line sg hlam V D a κ t
  convert h3 using 2

/-! ### The profile `1` -/

/-- The eigenvalues and the eigenbasis depend on the matrix only. -/
private theorem crossing_congr {M M' : Matrix n n ℂ} (h : M = M') (hM : M.IsHermitian)
    (hM' : M'.IsHermitian) (i : n) : hM.eigenvalues i = hM'.eigenvalues i ∧
      hM.eigenvectorBasis i = hM'.eigenvectorBasis i := by
  subst h
  exact ⟨rfl, rfl⟩

/-- For the profile `1` the family, the Schur complement and the extension are those of the common
shift. -/
private theorem crossing_one (D : Finset n) :
    (∀ (H : Matrix n n ℂ) (κ t : ℝ), crossHW H D (fun _ => 1) κ t = crossH H D κ t) ∧
      (∀ K : Matrix n n ℂ, schurW K D (fun _ => 1) = schurOn K D) ∧
      ∀ (K : Matrix n n ℂ) (v : D → ℂ), crossVecW K D (fun _ => 1) v = crossVec K D v := by
  refine ⟨fun H κ t => ?_, fun K => ?_, fun K v => ?_⟩
  · simp [crossHW, crossH]
  · ext x y
    simp [schurW]
  · simp [crossVecW]

/-- The crossing formula of §4.5 [ext:3.5], with a density `ρ` of the shift and a mark `Φ` of the
shift, the energy and the eigenvector normalized on `D`. The hypothesis on the spectrum holds for
almost every residual field, `crossing_ae_simple`. -/
theorem crossing_formula {H : Matrix n n ℂ} (hH : H.IsHermitian) (D : Finset n) {κ : ℝ}
    (hκ : 0 < κ)
    (hs : {t : ℝ | ¬Function.Injective (crossH_isHermitian hH D κ t).1.eigenvalues}.Finite)
    {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) {Φ : ℝ → ℝ → (n → ℂ) → ℝ≥0∞}
    (hΦ : Measurable fun p : ℝ × ℝ × (n → ℂ) => Φ p.1 p.2.1 p.2.2)
    (hph : ∀ (t e : ℝ) (ψ : n → ℂ) (c : ℂ), ‖c‖ = 1 → Φ t e (c • ψ) = Φ t e ψ) {J : Set ℝ}
    (hJ : MeasurableSet J) :
    ∫⁻ t, ρ t * ∑ i, J.indicator (fun e => ENNReal.ofReal
        (vecOn (⇑((crossH_isHermitian hH D κ t).1.eigenvectorBasis i)) D ^ 2) *
          Φ t e (((vecOn (⇑((crossH_isHermitian hH D κ t).1.eigenvectorBasis i)) D)⁻¹ : ℂ) •
            ⇑((crossH_isHermitian hH D κ t).1.eigenvectorBasis i)))
        ((crossH_isHermitian hH D κ t).1.eigenvalues i) =
      ENNReal.ofReal κ * ∫⁻ E in J, ∑ i : D,
        ρ (-(schurOn_isHermitian (crossH_isHermitian hH D κ E).2 D).eigenvalues i) *
          Φ (-(schurOn_isHermitian (crossH_isHermitian hH D κ E).2 D).eigenvalues i) E
            (crossVec (crossK H κ E) D
              ⇑((schurOn_isHermitian (crossH_isHermitian hH D κ E).2 D).eigenvectorBasis i)) := by
  obtain ⟨hone, hone', hone''⟩ := crossing_one D
  have hv : ∀ (c : ℂ) (ψ : n → ℂ), vecOn (c • ψ) D = ‖c‖ * vecOn ψ D := by
    intro c ψ
    simp only [vecOn, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hvm : Measurable fun ψ : n → ℂ => vecOn ψ D := by
    unfold vecOn
    fun_prop
  have e1 := fun t i => crossing_congr (hone H κ t) (crossHW_isHermitian hH D (fun _ => 1) κ t)
    (crossH_isHermitian hH D κ t).1 i
  have e2 := fun E i => crossing_congr (hone' (crossK H κ E))
    (schurW_isHermitian (crossH_isHermitian hH D κ E).2 D fun _ => 1)
    (schurOn_isHermitian (crossH_isHermitian hH D κ E).2 D) i
  have h := crossing_weighted hH D (a := fun _ => 1) (fun _ _ => one_pos) hκ
    (hs.subset fun t ht hi => ht fun i j hij => hi (by rw [← (e1 t i).1, ← (e1 t j).1, hij]))
    hρ (m := fun t e ψ => ENNReal.ofReal (vecOn ψ D ^ 2) *
      Φ t e (((vecOn ψ D)⁻¹ : ℂ) • ψ))
    (by
      refine Measurable.mul (by fun_prop) (hΦ.comp (f := fun p : ℝ × ℝ × (n → ℂ) =>
        (p.1, p.2.1, ((vecOn p.2.2 D : ℂ)⁻¹) • p.2.2)) ?_)
      fun_prop)
    (fun t e => by
      constructor
      · intro c ψ
        simp only [hv]
        rcases eq_or_ne c 0 with rfl | hc
        · simp
        have hc' := norm_pos_iff.2 hc
        rw [mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
        congr 2
        rw [← hph t e (((vecOn ψ D)⁻¹ : ℂ) • ψ) (c / ‖c‖) (by
          rw [norm_div, Complex.norm_real, norm_norm, div_self hc'.ne'])]
        congr 1
        rw [smul_smul, smul_smul]
        congr 1
        push_cast
        rw [mul_inv]
        ring
      · intro ψ hψ
        have : vecOn ψ D = 0 := by
          rw [vecOn, Finset.sum_eq_zero fun x hx => by simp [hψ x hx], Real.sqrt_zero]
        simp [this]) hJ
  simp only [(e1 _ _).1, (e1 _ _).2, (e2 _ _).1, (e2 _ _).2, hone''] at h
  refine h.trans ?_
  congr 1
  refine lintegral_congr fun E => Finset.sum_congr rfl fun i _ => ?_
  have h1 : vecOn (crossVec (crossK H κ E) D
      ⇑((schurOn_isHermitian (crossH_isHermitian hH D κ E).2 D).eigenvectorBasis i)) D = 1 := by
    have h2 := (crossing_blocks (crossK H κ E) D
      ⇑((schurOn_isHermitian (crossH_isHermitian hH D κ E).2 D).eigenvectorBasis i)).1
    rw [vecOn, ← Finset.sum_coe_sort D, Finset.sum_congr rfl fun x _ => by rw [congrFun h2 x],
      crossing_unit, Real.sqrt_one]
  rw [h1]
  simp

/-- For almost every sample the spectrum of the family is simple except at finitely many `t`,
§4.5 [ext:3.5]. -/
theorem crossing_ae_simple {l : ℕ} [NeZero l] {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam)
    (D : Finset (Site l)) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ V ∂noiseLaw l, {t : ℝ | ¬Function.Injective
      (crossH_isHermitian (torusH_isHermitian sg lam V) D κ t).1.eigenvalues}.Finite := by
  filter_upwards [crossing_weighted_simple hsg hlam D (fun _ => 1) hκ] with V hV
  refine hV.subset fun t ht hi => ht fun i j hij => hi ?_
  have h := fun i => (crossing_congr ((crossing_one D).1 (torusH sg lam V) κ t)
    (crossHW_isHermitian (torusH_isHermitian sg lam V) D (fun _ => 1) κ t)
    (crossH_isHermitian (torusH_isHermitian sg lam V) D κ t).1 i).1
  rw [h i, h j, hij]

/-! ### The tail of the eigenvectors at the roots -/

/-- The bound on `Σ β_j²` before (4.14) [fmm:root], for a set `Y` outside `D` and any shift `t'` at
which `K + t'` is invertible. The dimension does not enter. -/
theorem crossVec_tail {K : Matrix n n ℂ} (hK : K.IsHermitian) {D Y : Finset n}
    (hF : IsUnit (compress K Dᶜ).det) (hY : Disjoint Y D) {t' : ℝ}
    (ht' : IsUnit (addOn K D t').det) {T : ℝ} (hT : 0 ≤ T) :
    ∑ i with |(schurOn_isHermitian hK D).eigenvalues i| ≤ T,
        vecOn (crossVec K D ⇑((schurOn_isHermitian hK D).eigenvectorBasis i)) Y ^ 2 ≤
      (T + |t'|) ^ 2 * hsOn (addOn K D t')⁻¹ Y D ^ 2 := by
  set hS := schurOn_isHermitian hK D
  set R := (addOn K D t')⁻¹ with hR
  have h1 : ∀ i y, crossVec K D ⇑(hS.eigenvectorBasis i) y =
      ((t' + hS.eigenvalues i : ℝ) : ℂ) * ∑ x : D, R y x * hS.eigenvectorBasis i x := by
    intro i y
    set φ := crossVec K D ⇑(hS.eigenvectorBasis i) with hφ
    have h2 : (addOn K D (-hS.eigenvalues i)).mulVec φ = 0 := by
      refine crossVec_null hF ?_
      rw [neg_neg, hS.mulVec_eigenvectorBasis]
      exact funext fun x => Complex.real_smul
    have h3 : (addOn K D t').mulVec φ = fun x =>
        ((t' + hS.eigenvalues i : ℝ) : ℂ) * if x ∈ D then φ x else 0 := by
      funext x
      have h4 := congrFun h2 x
      rw [addOn, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal] at h4 ⊢
      rw [Pi.zero_apply] at h4
      split_ifs at h4 ⊢ with hx
      · push_cast at h4 ⊢
        linear_combination h4
      · linear_combination h4
    have h5 : φ = R.mulVec ((addOn K D t').mulVec φ) := by
      rw [Matrix.mulVec_mulVec, hR, Matrix.nonsing_inv_mul _ ht', Matrix.one_mulVec]
    have h6 := congrFun h5 y
    rw [h3] at h6
    rw [h6, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => show
        R y x * (((t' + hS.eigenvalues i : ℝ) : ℂ) * if x ∈ D then φ x else 0) =
          if x ∈ D then ((t' + hS.eigenvalues i : ℝ) : ℂ) * (R y x * φ x) else 0 by
            split_ifs <;> ring,
      Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_coe_sort D]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show φ x = hS.eigenvectorBasis i x from congrFun (crossing_blocks K D _).1 x]
  have h2 : ∀ y, ∑ i, ‖∑ x : D, R y x * hS.eigenvectorBasis i x‖ ^ 2 = ∑ x ∈ D, ‖R y x‖ ^ 2 := by
    intro y
    have h3 := hS.eigenvectorBasis.sum_sq_norm_inner_right
      (WithLp.toLp 2 fun x : D => star (R y x))
    rw [EuclideanSpace.norm_sq_eq] at h3
    simp only [norm_star] at h3
    rw [← Finset.sum_coe_sort D, ← h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← norm_star, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_sum]
    congr 2
    exact Finset.sum_congr rfl fun x _ => by simp
  have h3 : ∀ i, vecOn (crossVec K D ⇑(hS.eigenvectorBasis i)) Y ^ 2 =
      (t' + hS.eigenvalues i) ^ 2 * ∑ y ∈ Y, ‖∑ x : D, R y x * hS.eigenvectorBasis i x‖ ^ 2 := by
    intro i
    rw [vecOn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h4 : hsOn R Y D ^ 2 =
      ∑ i, ∑ y ∈ Y, ‖∑ x : D, R y x * hS.eigenvectorBasis i x‖ ^ 2 := by
    rw [hsOn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Finset.sum_comm (s := Finset.univ)]
    exact Finset.sum_congr rfl fun y _ => (h2 y).symm
  rw [h4, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun i _ _ => by positivity)
  rw [h3]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← sq_abs (t' + _)]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans ?_) 2
  linarith [(Finset.mem_filter.1 hi).2]

end AndersonEdge
