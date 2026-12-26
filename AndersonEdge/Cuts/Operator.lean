module

public import AndersonEdge.Form.LocalForm
public import AndersonEdge.Schur.Count
public import AndersonEdge.Schur.ShiftMoment
public import Anderson2D.Model.Finite

/-!
# The torus operator at an exterior energy and the weight of a compression

The matrix `K = κ (E - H)` of §4 [ext:3] on a torus, for both signs of the hopping, its
compressions, and the weight `W(D)` of §4.1 [ext:3.1].
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- The range of the parameters in §4 [ext:3]: `h = λ√s ≤ 1`, `s ≥ 1`, and a kinetic coefficient
`κ` between `h⁻²` and `L²`. The first value is the one of §10.2 [ss:two-cuts:2]. -/
structure IsScale (lam s κ : ℝ) : Prop where
  /-- The disorder is positive. -/
  lam_pos : 0 < lam
  /-- The disorder is at most one. -/
  lam_le : lam ≤ 1
  /-- The shifted energy is at least one. -/
  one_le : 1 ≤ s
  /-- The mesh is at most one. -/
  h_le : lam * Real.sqrt s ≤ 1
  /-- The kinetic coefficient is at least `h⁻²`. -/
  le_kappa : 1 ≤ κ * (lam * Real.sqrt s) ^ 2
  /-- The kinetic coefficient is at most `L²`. -/
  kappa_le : κ ≤ (formLen (lam * Real.sqrt s) : ℝ) ^ 2

/-- `L = ⌈1/h⌉` with `h = λ√s`, §4 [ext:3]. -/
abbrev scaleLen (lam s : ℝ) : ℕ := formLen (lam * Real.sqrt s)

/-- The compression of a matrix to a finite set, §4 [ext:3]. -/
def compress {n : Type*} (K : Matrix n n ℂ) (D : Finset n) : Matrix D D ℂ :=
  K.submatrix (fun x => (x : n)) fun x => (x : n)

/-- A matrix on a finite set, extended by zero, §4.4 [ext:3.4]. -/
def extendOn {n : Type*} [DecidableEq n] {D : Finset n} (M : Matrix D D ℂ) : Matrix n n ℂ :=
  Matrix.of fun x y => if h : x ∈ D ∧ y ∈ D then M ⟨x, h.1⟩ ⟨y, h.2⟩ else 0

/-- The operator norm `‖P_X G P_Y‖`, §4 [ext:3]. -/
def opOn {n k : Type*} [DecidableEq k] (G : Matrix n k ℂ) (X : Finset n) (Y : Finset k) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (G.submatrix (fun x : X => (x : n)) fun y : Y => (y : k)))‖

/-- The weight `W` of §4.1 [ext:3.1] of a self-adjoint matrix: one plus the negative part of the
lowest eigenvalue plus the least constant of linear growth of the count. -/
def opWeight {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ} (hK : K.IsHermitian) : ℝ :=
  1 + (⨆ i, max (-hK.eigenvalues i) 0) + ⨆ T : Set.Ici (0 : ℝ), (specCount hK T : ℝ) / (1 + T)

/-! ### Eigenvalues through the quadratic form -/

/-- The eigenvectors of a self-adjoint matrix are orthonormal. -/
private theorem operator_ortho {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (i j : n) :
    ∑ x, star (hK.eigenvectorBasis i x) * hK.eigenvectorBasis j x = if i = j then 1 else 0 := by
  rw [← orthonormal_iff_ite.1 hK.eigenvectorBasis.orthonormal i j,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- The form of a self-adjoint matrix and the square norm in its eigenbasis. -/
private theorem operator_expand {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (v : n → ℂ) :
    (∑ x, ∑ y, star (v x) * K x y * v y).re =
        ∑ i, hK.eigenvalues i * ‖∑ x, star (hK.eigenvectorBasis i x) * v x‖ ^ 2 ∧
      ∑ x, ‖v x‖ ^ 2 = ∑ i, ‖∑ x, star (hK.eigenvectorBasis i x) * v x‖ ^ 2 := by
  have hc : ∀ i, ∑ x, star (hK.eigenvectorBasis i x) * v x =
      inner ℂ (hK.eigenvectorBasis i) (WithLp.toLp 2 v) := by
    intro i
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  simp only [hc]
  constructor
  · have h1 : ∑ x, ∑ y, star (v x) * K x y * v y =
        inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 (K.mulVec v)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun x _ => ?_
      change _ = K.mulVec v x * star (v x)
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring
    have h2 : ∀ i, inner ℂ (hK.eigenvectorBasis i) (WithLp.toLp 2 (K.mulVec v)) =
        (hK.eigenvalues i : ℂ) * inner ℂ (hK.eigenvectorBasis i) (WithLp.toLp 2 v) := by
      intro i
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      change K.mulVec v ⬝ᵥ star ⇑(hK.eigenvectorBasis i) =
        (hK.eigenvalues i : ℂ) * (v ⬝ᵥ star ⇑(hK.eigenvectorBasis i))
      have h3 : Matrix.vecMul (star ⇑(hK.eigenvectorBasis i)) K =
          star (K.mulVec ⇑(hK.eigenvectorBasis i)) := by
        rw [Matrix.star_mulVec, hK.eq]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, h3, hK.mulVec_eigenvectorBasis,
        star_smul, star_trivial, smul_dotProduct, Complex.real_smul, dotProduct_comm]
    rw [h1, ← hK.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 v)
      (WithLp.toLp 2 (K.mulVec v)), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2, ← inner_conj_symm (WithLp.toLp 2 v), mul_left_comm, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [hK.eigenvectorBasis.sum_sq_norm_inner_right, EuclideanSpace.norm_sq_eq]

/-- A lower bound of the eigenvalues bounds the form from below. -/
private theorem operator_form_ge {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) {c : ℝ} (h : ∀ i, c ≤ hK.eigenvalues i) (v : n → ℂ) :
    c * ∑ x, ‖v x‖ ^ 2 ≤ (∑ x, ∑ y, star (v x) * K x y * v y).re := by
  obtain ⟨h1, h2⟩ := operator_expand hK v
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-- Every eigenvalue is a value of the form on a unit vector. -/
private theorem operator_eigen {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (j : n) :
    ∃ v : n → ℂ, (∑ x, ∑ y, star (v x) * K x y * v y).re = hK.eigenvalues j ∧
      ∑ x, ‖v x‖ ^ 2 = 1 := by
  refine ⟨⇑(hK.eigenvectorBasis j), ?_, ?_⟩
  · rw [(operator_expand hK _).1]
    simp only [operator_ortho hK]
    simp [apply_ite (fun z : ℂ => ‖z‖ ^ 2)]
  · rw [(operator_expand hK _).2]
    simp only [operator_ortho hK]
    simp [apply_ite (fun z : ℂ => ‖z‖ ^ 2)]

/-- Min-max: an isometry that raises the form by at most `ε` keeps the count at `T + ε` and the
bottom of the spectrum up to `ε`. -/
private theorem operator_compare {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {K : Matrix m m ℂ} {K' : Matrix n n ℂ} (hK : K.IsHermitian)
    (hK' : K'.IsHermitian) (f : (m → ℂ) →ₗ[ℂ] (n → ℂ)) {ε : ℝ}
    (hf : ∀ v, ∑ y, ‖f v y‖ ^ 2 = ∑ x, ‖v x‖ ^ 2)
    (hq : ∀ v, (∑ x, ∑ y, star (f v x) * K' x y * f v y).re ≤
      (∑ x, ∑ y, star (v x) * K x y * v y).re + ε * ∑ x, ‖v x‖ ^ 2) :
    (∀ T, specCount hK T ≤ specCount hK' (T + ε)) ∧
      ∀ c, (∀ i, c ≤ hK'.eigenvalues i) → ∀ j, c - ε ≤ hK.eigenvalues j := by
  refine ⟨fun T => ?_, fun c hc j => ?_⟩
  swap
  · obtain ⟨v, h1, h2⟩ := operator_eigen hK j
    have h3 := operator_form_ge hK' hc (f v)
    have h4 := hq v
    rw [hf, h2] at h3
    rw [h1, h2] at h4
    linarith
  set F : Finset m := Finset.univ.filter fun i => hK.eigenvalues i ≤ T with hF
  set F' : Finset n := Finset.univ.filter fun i => hK'.eigenvalues i ≤ T + ε with hF'
  change F.card ≤ F'.card
  let S : (F → ℂ) →ₗ[ℂ] (m → ℂ) :=
    Fintype.linearCombination ℂ fun j : F => ⇑(hK.eigenvectorBasis j)
  let C : (n → ℂ) →ₗ[ℂ] (F' → ℂ) :=
    LinearMap.pi fun i => ∑ y, star (hK'.eigenvectorBasis i y) • LinearMap.proj y
  have hC : ∀ w i, C w i = ∑ y, star (hK'.eigenvectorBasis i y) * w y := by
    intro w i
    simp [C]
  suffices h : Function.Injective (C ∘ₗ f ∘ₗ S) by
    simpa using LinearMap.finrank_le_finrank_of_injective h
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hcoef : ∀ i, ∑ x, star (hK.eigenvectorBasis i x) * S a x =
      if h : i ∈ F then a ⟨i, h⟩ else 0 := by
    intro i
    have h1 : ∀ j : F, ∑ x, star (hK.eigenvectorBasis i x) * (a j * hK.eigenvectorBasis j x) =
        a j * if i = (j : m) then 1 else 0 := by
      intro j
      rw [← operator_ortho hK i j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [S, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [h1, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨i, h⟩ : F)]
      · simp
      · exact fun b _ hb => ite_eq_right fun e => hb (Subtype.ext e.symm)
      · simp
    · exact Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h (by
        rw [e]
        exact j.property)
  have h0 : ∀ i ∈ F', ∑ y, star (hK'.eigenvectorBasis i y) * f (S a) y = 0 := by
    intro i hi
    have := congrFun ha ⟨i, hi⟩
    simpa [hC] using this
  obtain ⟨e1, e2⟩ := operator_expand hK (S a)
  obtain ⟨e3, e4⟩ := operator_expand hK' (f (S a))
  have h1 : (∑ x, ∑ y, star (S a x) * K x y * S a y).re ≤ T * ∑ x, ‖S a x‖ ^ 2 := by
    rw [e1, e2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcoef]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right (by simpa [F] using h) (sq_nonneg _)
    · simp
  have h2 : ∑ i, (hK'.eigenvalues i - (T + ε)) *
      ‖∑ y, star (hK'.eigenvectorBasis i y) * f (S a) y‖ ^ 2 ≤ 0 := by
    have h3 := hq (S a)
    rw [e3] at h3
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← e4, hf]
    linarith
  have h4 : ∀ i, ‖∑ y, star (hK'.eigenvectorBasis i y) * f (S a) y‖ ^ 2 = 0 := by
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ (hK'.eigenvalues j - (T + ε)) *
        ‖∑ y, star (hK'.eigenvectorBasis j y) * f (S a) y‖ ^ 2 := by
      intro j _
      by_cases hj : j ∈ F'
      · rw [h0 j hj]
        simp
      · have : T + ε < hK'.eigenvalues j := by simpa [F'] using hj
        exact mul_nonneg (by linarith) (sq_nonneg _)
    intro i
    by_cases hi : i ∈ F'
    · rw [h0 i hi]
      simp
    · have hlt : T + ε < hK'.eigenvalues i := by simpa [F'] using hi
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
        (le_antisymm h2 (Finset.sum_nonneg hnn)) i (Finset.mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by linarith)
      · exact h
  have h5 : ∑ x, ‖S a x‖ ^ 2 = 0 := by
    rw [← hf, e4]
    exact Finset.sum_eq_zero fun i _ => h4 i
  have h6 : S a = 0 := by
    funext x
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h5 x (Finset.mem_univ _)
    simpa using this
  funext j
  have := hcoef j
  simp [h6, j.property] at this
  exact this.symm

/-! ### The two suprema of the weight -/

/-- Each ratio of the count to `1 + T` is at most the size of the matrix. -/
private theorem operator_ratio_le {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (T : Set.Ici (0 : ℝ)) :
    (specCount hK T : ℝ) / (1 + T) ≤ Fintype.card n := by
  have hT : (0 : ℝ) ≤ T := T.property
  refine (div_le_self (Nat.cast_nonneg _) (by linarith)).trans ?_
  exact_mod_cast Finset.card_filter_le _ _

/-- The ratios of the count to `1 + T` have a nonnegative supremum. -/
private theorem operator_ratio_nonneg {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) : 0 ≤ ⨆ T : Set.Ici (0 : ℝ), (specCount hK T : ℝ) / (1 + T) :=
  Real.iSup_nonneg fun T => by
    have hT : (0 : ℝ) ≤ T := T.property
    positivity

/-- The supremum of the ratios is a constant of linear growth of the count. -/
private theorem operator_count_le {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) {T : ℝ} (hT : 0 ≤ T) :
    (specCount hK T : ℝ) ≤
      (⨆ T : Set.Ici (0 : ℝ), (specCount hK T : ℝ) / (1 + T)) * (1 + T) := by
  have hb : BddAbove (Set.range fun T : Set.Ici (0 : ℝ) => (specCount hK T : ℝ) / (1 + T)) :=
    ⟨Fintype.card n, Set.forall_mem_range.2 (operator_ratio_le hK)⟩
  have := le_ciSup hb ⟨T, hT⟩
  rwa [div_le_iff₀ (by linarith)] at this

/-- The negative part of the lowest eigenvalue bounds every eigenvalue from below. -/
private theorem operator_neg_le {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (i : n) : -hK.eigenvalues i ≤ ⨆ i, max (-hK.eigenvalues i) 0 :=
  (le_max_left _ _).trans
    (le_ciSup (Finite.bddAbove_range fun i => max (-hK.eigenvalues i) 0) i)

/-- The weight under an isometry that raises the form by at most `ε`. -/
private theorem operator_weight_le {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {K : Matrix m m ℂ} {K' : Matrix n n ℂ} (hK : K.IsHermitian)
    (hK' : K'.IsHermitian) (f : (m → ℂ) →ₗ[ℂ] (n → ℂ)) {ε : ℝ}
    (hf : ∀ v, ∑ y, ‖f v y‖ ^ 2 = ∑ x, ‖v x‖ ^ 2)
    (hq : ∀ v, (∑ x, ∑ y, star (f v x) * K' x y * f v y).re ≤
      (∑ x, ∑ y, star (v x) * K x y * v y).re + ε * ∑ x, ‖v x‖ ^ 2) (hε : 0 ≤ ε) :
    opWeight hK ≤ 1 + ((⨆ i, max (-hK'.eigenvalues i) 0) + ε) +
      (1 + ε) * ⨆ T : Set.Ici (0 : ℝ), (specCount hK' T : ℝ) / (1 + T) := by
  obtain ⟨hcount, hbot⟩ := operator_compare hK hK' f hf hq
  have hβ : 0 ≤ ⨆ i, max (-hK'.eigenvalues i) 0 := Real.iSup_nonneg fun _ => le_max_right _ _
  have hS := operator_ratio_nonneg hK'
  unfold opWeight
  refine add_le_add (add_le_add le_rfl (Real.iSup_le (fun j => max_le ?_ (by linarith))
    (by linarith))) (Real.iSup_le (fun T => ?_) (mul_nonneg (by linarith) hS))
  · have := hbot (-(⨆ i, max (-hK'.eigenvalues i) 0))
      (fun i => by linarith [operator_neg_le hK' i]) j
    linarith
  · have hT : (0 : ℝ) ≤ T := T.property
    rw [div_le_iff₀ (by linarith)]
    have h1 : (specCount hK T : ℝ) ≤ specCount hK' (T + ε) := by exact_mod_cast hcount T
    have h2 := operator_count_le hK' (T := T + ε) (by linarith)
    have h3 : 0 ≤ (⨆ T : Set.Ici (0 : ℝ), (specCount hK' T : ℝ) / (1 + T)) * (ε * T) :=
      mul_nonneg hS (mul_nonneg hε hT)
    linarith

/-! ### Perturbation and extension by zero -/

/-- Two forms differ by at most the sum of the norms of the entries of the difference. -/
private theorem operator_form_sub {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (v : n → ℂ) :
    (∑ x, ∑ y, star (v x) * A x y * v y).re ≤ (∑ x, ∑ y, star (v x) * B x y * v y).re +
      (∑ x, ∑ y, ‖A x y - B x y‖) * ∑ x, ‖v x‖ ^ 2 := by
  have h1 : ∀ x y, ‖v x‖ * ‖v y‖ ≤ ∑ z, ‖v z‖ ^ 2 := by
    intro x y
    have hx := Finset.single_le_sum (fun z _ => sq_nonneg ‖v z‖) (Finset.mem_univ x)
    have hy := Finset.single_le_sum (fun z _ => sq_nonneg ‖v z‖) (Finset.mem_univ y)
    nlinarith [two_mul_le_add_sq ‖v x‖ ‖v y‖]
  generalize ∑ z, ‖v z‖ ^ 2 = N at h1 ⊢
  rw [← sub_le_iff_le_add', ← Complex.sub_re, Finset.sum_mul]
  simp only [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)))
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_star]
  have := mul_le_mul_of_nonneg_left (h1 x y) (norm_nonneg (A x y - B x y))
  linarith

/-- Extension by zero keeps the square norm, and reads the form on the image. -/
private theorem operator_extend {m n : Type*} [Fintype m] [Fintype n] {e : m → n}
    (he : Function.Injective e) (A : Matrix n n ℂ) (v : m → ℂ) :
    ∑ x, ‖Function.extend e v 0 x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 ∧
      ∑ x, ∑ y, star (Function.extend e v 0 x) * A x y * Function.extend e v 0 y =
        ∑ x, ∑ y, star (v x) * A (e x) (e y) * v y := by
  have h0 : ∀ x ∉ Set.range e, Function.extend e v 0 x = 0 := fun x hx =>
    Function.extend_apply' _ _ _ hx
  constructor
  · refine (Fintype.sum_of_injective e he _ _ (fun x hx => ?_) fun x => ?_).symm
    · rw [h0 x hx, norm_zero, zero_pow two_ne_zero]
    · rw [he.extend_apply]
  · refine (Fintype.sum_of_injective e he _ _ (fun x hx => ?_) fun x => ?_).symm
    · exact Finset.sum_eq_zero fun y _ => by rw [h0 x hx, star_zero, zero_mul, zero_mul]
    · refine Fintype.sum_of_injective e he _ _ (fun y hy => ?_) fun y => ?_
      · rw [h0 y hy, mul_zero]
      · rw [he.extend_apply, he.extend_apply]

variable {l : ℕ} [NeZero l]

/-- `H = sg A + λ V` on the torus, §4 [ext:3]. The value `sg = -1` is the operator `-H` at the
lower edge, up to the sign of the Gaussian variables. -/
def torusH (sg lam : ℝ) (V : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  (sg : ℂ) • hopping l + Matrix.diagonal fun x => ((lam * V x : ℝ) : ℂ)

/-- `K = κ (E - H)` on the torus, §4 [ext:3]. -/
def torusK (sg lam κ E : ℝ) (V : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  (κ : ℂ) • ((E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - torusH sg lam V)

/-- The closed ball of radius `r` in the max distance of the torus. -/
def tball (x : Site l) (r : ℕ) : Finset (Site l) := Finset.univ.filter fun z => torusDist z x ≤ r

/-- The site of the torus at position `p` in the square of `m × m` sites with corner `z`. -/
def squareSite {m : ℕ} (z : Site l) (p : Fin m × Fin m) : Site l :=
  (z.1 + ((p.1 : ℕ) : ZMod l), z.2 + ((p.2 : ℕ) : ZMod l))

/-- The potential minus its mean over `B`, §4.2 [ext:3.2]. -/
def centreOn (B : Finset (Site l)) (V : Site l → ℝ) (x : Site l) : ℝ :=
  V x - (∑ y ∈ B, V y) / B.card

/-- The matrix `K` on the torus is self-adjoint. -/
theorem torusK_isHermitian (sg lam κ E : ℝ) (V : Site l → ℝ) :
    (torusK sg lam κ E V).IsHermitian := by
  have h1 : (hopping l).IsHermitian := Anderson2D.hopping_isHermitian
  have h2 : (torusH sg lam V).IsHermitian := by
    refine Matrix.IsHermitian.add ?_ (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_)
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, h1.eq]
      simp
    · funext x
      simp
  have h3 : ((E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  rw [torusK, Matrix.IsHermitian, Matrix.conjTranspose_smul, (h3.sub h2).eq]
  simp

/-- A compression of a self-adjoint matrix is self-adjoint. -/
theorem compress_isHermitian {n : Type*} {K : Matrix n n ℂ} (hK : K.IsHermitian) (D : Finset n) :
    (compress K D).IsHermitian := by
  exact hK.submatrix _

/-- `W(D)` of §4.1 [ext:3.1] for the compression of `K` to a set of sites of the torus. -/
def boxWeight (sg lam κ E : ℝ) (D : Finset (Site l)) (V : Site l → ℝ) : ℝ :=
  opWeight (compress_isHermitian (torusK_isHermitian sg lam κ E V) D)

/-- The weight of the compression to `D` with the mean over `D` removed, §4.2 [ext:3.2]. -/
def barWeight (sg lam κ E : ℝ) (D : Finset (Site l)) (V : Site l → ℝ) : ℝ :=
  boxWeight sg lam κ E D (centreOn D V)

/-- `K_D ≥ g`, (D1) of §4.1 [ext:3.1]. -/
def HasGap (sg lam κ E g : ℝ) (D : Finset (Site l)) (V : Site l → ℝ) : Prop :=
  ∀ i, g ≤ (compress_isHermitian (torusK_isHermitian sg lam κ E V) D).eigenvalues i

/-- The two bounds contained in the weight of §4.1 [ext:3.1], and its minimality. -/
theorem opWeight_spec {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) :
    1 ≤ opWeight hK ∧ (∀ T : ℝ, 0 ≤ T → (specCount hK T : ℝ) ≤ opWeight hK * (1 + T)) ∧
      (∀ i, 1 - opWeight hK ≤ hK.eigenvalues i) ∧
      ∀ A B : ℝ, 0 ≤ B → (∀ T : ℝ, 0 ≤ T → (specCount hK T : ℝ) ≤ A * (1 + T)) →
        (∀ i, -B ≤ hK.eigenvalues i) → opWeight hK ≤ 1 + A + B := by
  have hβ : 0 ≤ ⨆ i, max (-hK.eigenvalues i) 0 := Real.iSup_nonneg fun _ => le_max_right _ _
  have hS := operator_ratio_nonneg hK
  refine ⟨by unfold opWeight; linarith, fun T hT => ?_, fun i => ?_, fun A B hB hc hb => ?_⟩
  · refine (operator_count_le hK hT).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    unfold opWeight
    linarith
  · have := operator_neg_le hK i
    unfold opWeight
    linarith
  · have hA : 0 ≤ A := by
      have := hc 0 le_rfl
      linarith [Nat.cast_nonneg (α := ℝ) (specCount hK 0)]
    have h1 : (⨆ i, max (-hK.eigenvalues i) 0) ≤ B :=
      Real.iSup_le (fun i => max_le (by linarith [hb i]) hB) hB
    have h2 : (⨆ T : Set.Ici (0 : ℝ), (specCount hK T : ℝ) / (1 + T)) ≤ A := by
      refine Real.iSup_le (fun T => ?_) hA
      have hT : (0 : ℝ) ≤ T := T.property
      rw [div_le_iff₀ (by linarith)]
      exact hc T hT
    unfold opWeight
    linarith

/-- A shift by `t` multiplies the weight by at most `1 + |t|`, §4.2 [ext:3.2]. -/
theorem opWeight_shift_le {n : Type*} [Fintype n] [DecidableEq n] {K K' : Matrix n n ℂ}
    (hK : K.IsHermitian) (hK' : K'.IsHermitian) {t : ℝ} (h : K' = K + (t : ℂ) • 1) :
    opWeight hK' ≤ (1 + |t|) * opWeight hK := by
  have hform : ∀ v : n → ℂ, (∑ x, ∑ y, star (v x) * K' x y * v y).re =
      (∑ x, ∑ y, star (v x) * K x y * v y).re + t * ∑ x, ‖v x‖ ^ 2 := by
    intro v
    have h1 : ∀ x, ∑ y, star (v x) * K' x y * v y =
        (∑ y, star (v x) * K x y * v y) + (t : ℂ) * ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      have e : ∀ y, star (v x) * K' x y * v y = star (v x) * K x y * v y +
          if x = y then (t : ℂ) * (star (v x) * v y) else 0 := by
        intro y
        rw [h, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_add_distrib, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_univ x), Complex.ofReal_pow, ← Complex.conj_mul']
      rfl
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Complex.ofReal_sum, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  have h1 := operator_weight_le hK' hK LinearMap.id (ε := |t|) (fun _ => rfl) (fun v => by
    rw [LinearMap.id_apply, hform]
    have := mul_le_mul_of_nonneg_right (neg_le_abs t)
      (Finset.sum_nonneg (s := Finset.univ) fun x _ => sq_nonneg ‖v x‖)
    linarith) (abs_nonneg t)
  have hβ : 0 ≤ ⨆ i, max (-hK.eigenvalues i) 0 := Real.iSup_nonneg fun _ => le_max_right _ _
  have h2 := mul_nonneg (abs_nonneg t) hβ
  have e : opWeight hK = 1 + (⨆ i, max (-hK.eigenvalues i) 0) +
      ⨆ T : Set.Ici (0 : ℝ), (specCount hK T : ℝ) / (1 + T) := rfl
  rw [e]
  linarith

/-- The weight of a compression is monotone in the set, §4.1 [ext:3.1]. -/
theorem opWeight_compress_le {n : Type*} [DecidableEq n] {K : Matrix n n ℂ} (hK : K.IsHermitian)
    {D D' : Finset n} (hD : D ⊆ D') :
    opWeight (compress_isHermitian hK D) ≤ opWeight (compress_isHermitian hK D') := by
  let e : D → D' := fun x => ⟨x, hD x.property⟩
  have he : Function.Injective e := fun a b hab =>
    Subtype.ext (congrArg (fun x : D' => (x : n)) hab)
  have h := operator_weight_le (compress_isHermitian hK D) (compress_isHermitian hK D')
    (Function.ExtendByZero.linearMap ℂ ℂ e) (ε := 0)
    (fun v => (operator_extend he (compress K D') v).1) (fun v => by
      rw [zero_mul, add_zero]
      exact le_of_eq (congrArg Complex.re (operator_extend he (compress K D') v).2)) le_rfl
  simp only [add_zero, one_mul] at h
  exact h

/-- The weight depends continuously on the matrix, so `W(D)` is measurable. -/
theorem opWeight_continuous {n X : Type*} [Fintype n] [DecidableEq n] [TopologicalSpace X]
    {K : X → Matrix n n ℂ} (hK : ∀ x, (K x).IsHermitian) (hc : Continuous K) :
    Continuous fun x => opWeight (hK x) := by
  have key : ∀ a b, opWeight (hK a) ≤
      opWeight (hK b) + (∑ i, ∑ j, ‖K b i j - K a i j‖) * (1 + Fintype.card n) := by
    intro a b
    have hδ : 0 ≤ ∑ i, ∑ j, ‖K b i j - K a i j‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h1 := operator_weight_le (hK a) (hK b) LinearMap.id (fun _ => rfl)
      (fun v => operator_form_sub (K b) (K a) v) hδ
    have h2 : (⨆ T : Set.Ici (0 : ℝ), (specCount (hK b) T : ℝ) / (1 + T)) ≤ Fintype.card n :=
      Real.iSup_le (operator_ratio_le (hK b)) (Nat.cast_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left h2 hδ
    have e : opWeight (hK b) = 1 + (⨆ i, max (-(hK b).eigenvalues i) 0) +
        ⨆ T : Set.Ici (0 : ℝ), (specCount (hK b) T : ℝ) / (1 + T) := rfl
    rw [e]
    linarith
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  set ε : X → ℝ := fun x => ∑ i, ∑ j, ‖K x i j - K x₀ i j‖ with hε
  have hε0 : Filter.Tendsto ε (nhds x₀) (nhds 0) := by
    have hcont : Continuous ε := continuous_finsetSum _ fun i _ => continuous_finsetSum _
      fun j _ => ((hc.matrix_elem i j).sub continuous_const).norm
    simpa [ε] using hcont.tendsto x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_)
    (by simpa using hε0.mul_const (1 + (Fintype.card n : ℝ)))
  have h1 := key x x₀
  have h2 := key x₀ x
  have e : ∑ i, ∑ j, ‖K x₀ i j - K x i j‖ = ε x :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => norm_sub_rev _ _
  rw [e] at h1
  change _ ≤ _ + ε x * _ at h2
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  constructor <;> linarith

/-! ### Embedded squares -/

omit [NeZero l] in
/-- Naturals below the side are distinct residues. -/
private theorem operator_cast {a b : ℕ} (ha : a < l) (hb : b < l) :
    (a : ZMod l) = (b : ZMod l) ↔ a = b :=
  ⟨fun h => by
    simpa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val h,
    fun h => by rw [h]⟩

omit [NeZero l] in
/-- A square of side at most `l` embeds in the torus. -/
private theorem operator_embed {m : ℕ} (hm : m ≤ l) (z : Site l) :
    Function.Injective (squareSite (m := m) z) := by
  intro p q h
  simp only [squareSite, Prod.mk.injEq, add_right_inj] at h
  have h1 := (operator_cast (l := l) (by omega) (by omega)).1 h.1
  have h2 := (operator_cast (l := l) (by omega) (by omega)).1 h.2
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- The hopping on a square of side at most `l - 1`: the four steps inside the square. -/
private theorem operator_step {m : ℕ} (hm : m + 1 ≤ l) (z : Site l) (p q : Fin m × Fin m) :
    hopping l (squareSite z p) (squareSite z q) =
      (if (q.1 : ℕ) = p.1 + 1 ∧ (q.2 : ℕ) = p.2 then 1 else 0) +
      (if (q.1 : ℕ) + 1 = p.1 ∧ (q.2 : ℕ) = p.2 then 1 else 0) +
      (if (q.1 : ℕ) = p.1 ∧ (q.2 : ℕ) = p.2 + 1 then 1 else 0) +
      (if (q.1 : ℕ) = p.1 ∧ (q.2 : ℕ) + 1 = p.2 then 1 else 0) := by
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  have hq1 := q.1.isLt
  have hq2 := q.2.isLt
  have c : ∀ a b : ℕ, a < m + 1 → b < m + 1 → ((a : ZMod l) = (b : ZMod l) ↔ a = b) :=
    fun a b ha hb => operator_cast (by omega) (by omega)
  have e1 : squareSite z q = squareSite z p + (1, 0) ↔
      (q.1 : ℕ) = p.1 + 1 ∧ (q.2 : ℕ) = p.2 := by
    simp only [squareSite, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, add_assoc,
      add_right_inj]
    rw [← Nat.cast_add_one, c _ _ (by omega) (by omega), c _ _ (by omega) (by omega)]
  have e2 : squareSite z q = squareSite z p - (1, 0) ↔
      (q.1 : ℕ) + 1 = p.1 ∧ (q.2 : ℕ) = p.2 := by
    rw [eq_sub_iff_add_eq]
    simp only [squareSite, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, add_assoc,
      add_right_inj]
    rw [← Nat.cast_add_one, c _ _ (by omega) (by omega), c _ _ (by omega) (by omega)]
  have e3 : squareSite z q = squareSite z p + (0, 1) ↔
      (q.1 : ℕ) = p.1 ∧ (q.2 : ℕ) = p.2 + 1 := by
    simp only [squareSite, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, add_assoc,
      add_right_inj]
    rw [← Nat.cast_add_one, c _ _ (by omega) (by omega), c _ _ (by omega) (by omega)]
  have e4 : squareSite z q = squareSite z p - (0, 1) ↔
      (q.1 : ℕ) = p.1 ∧ (q.2 : ℕ) + 1 = p.2 := by
    rw [eq_sub_iff_add_eq]
    simp only [squareSite, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, add_assoc,
      add_right_inj]
    rw [← Nat.cast_add_one, c _ _ (by omega) (by omega), c _ _ (by omega) (by omega)]
  simp only [hopping, Matrix.of_apply, e1, e2, e3, e4]

/-- On an embedded square the alternating sign restores the ordinary hopping, §4 [ext:3], for every
side of the torus: the entries of `K` are those of the local operator. -/
theorem torusK_square {sg : ℝ} (hsg : IsEdgeSign sg) (lam κ E : ℝ) (V : Site l → ℝ) (z : Site l)
    {m : ℕ} (hm : m + 1 ≤ l) (p q : Fin m × Fin m) :
    torusK sg lam κ E V (squareSite z p) (squareSite z q) =
      stagger sg ((p.1 : ℕ), (p.2 : ℕ)) * stagger sg ((q.1 : ℕ), (q.2 : ℕ)) *
        dirOp κ (dirPot lam κ E (0, 0) m (torusPull z V)) p q := by
  have hV : torusPull z V (0 + ((p.1 : ℕ) : ℤ), 0 + ((p.2 : ℕ) : ℤ)) = V (squareSite z p) := by
    simp [torusPull, squareSite]
  by_cases hpq : p = q
  · subst hpq
    have h0 : hopping l (squareSite z p) (squareSite z p) = 0 := by
      rw [operator_step hm]
      simp
    have hς : stagger sg ((p.1 : ℕ), (p.2 : ℕ)) * stagger sg ((p.1 : ℕ), (p.2 : ℕ)) = 1 := by
      unfold stagger
      split_ifs <;> simp
    rw [hς, one_mul]
    simp only [torusK, torusH, dirOp, dirKin, dirPot, hV, h0, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
      Matrix.of_apply, smul_eq_mul, ite_true]
    push_cast
    ring
  · have hne : squareSite z p ≠ squareSite z q := fun h =>
      hpq (operator_embed (by omega) z h)
    have hA : hopping l (squareSite z p) (squareSite z q) =
        if (p.1 = q.1 ∧ ((p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2)) ∨
          (p.2 = q.2 ∧ ((p.1 : ℕ) + 1 = q.1 ∨ (q.1 : ℕ) + 1 = p.1)) then 1 else 0 := by
      rw [operator_step hm]
      simp only [Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | simp
    have hL : torusK sg lam κ E V (squareSite z p) (squareSite z q) =
        -((κ : ℂ) * (sg : ℂ) * hopping l (squareSite z p) (squareSite z q)) := by
      simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.one_apply_ne hne, Matrix.diagonal_apply_ne _ hne, smul_eq_mul]
      ring
    have hR : dirOp κ (dirPot lam κ E (0, 0) m (torusPull z V)) p q =
        (κ : ℂ) * if (p.1 = q.1 ∧ ((p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2)) ∨
          (p.2 = q.2 ∧ ((p.1 : ℕ) + 1 = q.1 ∨ (q.1 : ℕ) + 1 = p.1)) then -1 else 0 := by
      simp only [dirOp, dirKin, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hpq,
        Matrix.of_apply, ite_eq_right hpq, smul_eq_mul, add_zero]
    rw [hL, hR, hA]
    split_ifs with hnb
    · have hς : stagger sg ((p.1 : ℕ), (p.2 : ℕ)) * stagger sg ((q.1 : ℕ), (q.2 : ℕ)) = sg := by
        unfold stagger
        rcases hsg with rfl | rfl
        · norm_num
        · have : Odd (((p.1 : ℕ) : ℤ) + ((p.2 : ℕ) : ℤ)) ↔
              ¬Odd (((q.1 : ℕ) : ℤ) + ((q.2 : ℕ) : ℤ)) := by
            rw [Int.odd_iff, Int.odd_iff]
            simp only [Fin.ext_iff] at hnb
            omega
          by_cases h : Odd (((q.1 : ℕ) : ℤ) + ((q.2 : ℕ) : ℤ)) <;> simp [this, h]
      rw [hς]
      ring
    · ring

omit [NeZero l] in
/-- A residue offset by at most `r` from `a` is within distance `r`. -/
private theorem operator_near (a : ZMod l) {r k : ℕ} (hk : k < 2 * r + 1) :
    cyclicDist (a - (r : ZMod l) + (k : ZMod l)) a ≤ r := by
  unfold cyclicDist
  rcases le_total r k with h | h
  · refine min_le_of_left_le ?_
    rw [show a - (r : ZMod l) + (k : ZMod l) - a = ((k - r : ℕ) : ZMod l) by
        rw [Nat.cast_sub h]; ring,
      ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  · refine min_le_of_right_le ?_
    rw [show a - (a - (r : ZMod l) + (k : ZMod l)) = ((r - k : ℕ) : ZMod l) by
        rw [Nat.cast_sub h]; ring,
      ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)

/-- A residue within distance `r` of `a` is an offset of `a - r` by at most `2r`. -/
private theorem operator_coord {a b : ZMod l} {r : ℕ} (h : cyclicDist b a ≤ r) :
    ∃ k < 2 * r + 1, a - (r : ZMod l) + (k : ZMod l) = b := by
  rcases min_le_iff.1 h with h | h
  · refine ⟨r + (b - a).val, by omega, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    ring
  · refine ⟨r - (a - b).val, by omega, ?_⟩
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    ring

/-- The weight and the gap on a ball of the torus are those of the local operator on a square of
the plane, for both signs, §4 [ext:3]. -/
theorem boxWeight_ball {sg : ℝ} (hsg : IsEdgeSign sg) (lam κ E : ℝ) (V : Site l → ℝ) (z : Site l)
    {r : ℕ} (hr : 2 * r + 2 ≤ l) :
    let hS := dirOp_isHermitian κ (dirPot lam κ E (0, 0) (2 * r + 1)
      (torusPull (z.1 - (r : ZMod l), z.2 - (r : ZMod l)) V))
    boxWeight sg lam κ E (tball z r) V = opWeight hS ∧
      ∀ g : ℝ, HasGap sg lam κ E g (tball z r) V ↔ ∀ i, g ≤ hS.eigenvalues i := by
  intro hS
  set z' : Site l := (z.1 - (r : ZMod l), z.2 - (r : ZMod l)) with hz'
  have hmem : ∀ p : Fin (2 * r + 1) × Fin (2 * r + 1), squareSite z' p ∈ tball z r := by
    intro p
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      max_le (operator_near z.1 p.1.isLt) (operator_near z.2 p.2.isLt)⟩
  let e : Fin (2 * r + 1) × Fin (2 * r + 1) → tball z r := fun p => ⟨squareSite z' p, hmem p⟩
  have hinj : Function.Injective e := fun p q h =>
    operator_embed (by omega) z' (congrArg Subtype.val h)
  have hsurj : Function.Surjective e := by
    rintro ⟨w, hw⟩
    have hw' : torusDist w z ≤ r := by simpa [tball] using hw
    obtain ⟨k1, hk1, e1⟩ := operator_coord (a := z.1) (b := w.1) ((le_max_left _ _).trans hw')
    obtain ⟨k2, hk2, e2⟩ := operator_coord (a := z.2) (b := w.2) ((le_max_right _ _).trans hw')
    exact ⟨(⟨k1, hk1⟩, ⟨k2, hk2⟩), Subtype.ext (Prod.ext e1 e2)⟩
  set ς : Fin (2 * r + 1) × Fin (2 * r + 1) → ℂ :=
    fun p => stagger sg ((p.1 : ℕ), (p.2 : ℕ)) with hςdef
  have hς : ∀ p, ς p = 1 ∨ ς p = -1 := by
    intro p
    simp only [ς, stagger]
    split_ifs <;> simp
  have hK := compress_isHermitian (torusK_isHermitian sg lam κ E V) (tball z r)
  have hentry : ∀ p q, compress (torusK sg lam κ E V) (tball z r) (e p) (e q) =
      ς p * ς q * dirOp κ (dirPot lam κ E (0, 0) (2 * r + 1) (torusPull z' V)) p q :=
    fun p q => torusK_square hsg lam κ E V z' (by omega) p q
  let f : (Fin (2 * r + 1) × Fin (2 * r + 1) → ℂ) →ₗ[ℂ] (tball z r → ℂ) :=
    Function.ExtendByZero.linearMap ℂ ℂ e ∘ₗ LinearMap.pi fun p => ς p • LinearMap.proj p
  have hfv : ∀ v, f v = Function.extend e (fun p => ς p * v p) 0 := fun _ => rfl
  have hfn : ∀ v, ∑ x, ‖f v x‖ ^ 2 = ∑ p, ‖v p‖ ^ 2 := by
    intro v
    rw [hfv, (operator_extend hinj (compress (torusK sg lam κ E V) (tball z r)) _).1]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases hς p with h | h <;> simp [h]
  have hfq : ∀ v, ∑ x, ∑ y, star (f v x) * compress (torusK sg lam κ E V) (tball z r) x y * f v y =
      ∑ p, ∑ q, star (v p) *
        dirOp κ (dirPot lam κ E (0, 0) (2 * r + 1) (torusPull z' V)) p q * v q := by
    intro v
    rw [hfv, (operator_extend hinj (compress (torusK sg lam κ E V) (tball z r)) _).2]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hentry]
    rcases hς p with h1 | h1 <;> rcases hς q with h2 | h2 <;> simp [h1, h2]
  let gm : (tball z r → ℂ) →ₗ[ℂ] (Fin (2 * r + 1) × Fin (2 * r + 1) → ℂ) :=
    LinearMap.pi fun p => ς p • LinearMap.proj (e p)
  have hfg : ∀ u, f (gm u) = u := by
    intro u
    funext x
    obtain ⟨p, rfl⟩ := hsurj x
    rw [hfv, hinj.extend_apply]
    change ς p * (ς p * u (e p)) = u (e p)
    rcases hς p with h | h <;> simp [h]
  have hgn : ∀ u, ∑ p, ‖gm u p‖ ^ 2 = ∑ x, ‖u x‖ ^ 2 := fun u => by rw [← hfn, hfg]
  have hgq : ∀ u, ∑ p, ∑ q, star (gm u p) *
        dirOp κ (dirPot lam κ E (0, 0) (2 * r + 1) (torusPull z' V)) p q * gm u q =
      ∑ x, ∑ y, star (u x) * compress (torusK sg lam κ E V) (tball z r) x y * u y :=
    fun u => by rw [← hfq, hfg]
  have q1 : ∀ v, (∑ x, ∑ y, star (f v x) * compress (torusK sg lam κ E V) (tball z r) x y *
        f v y).re ≤ (∑ p, ∑ q, star (v p) *
          dirOp κ (dirPot lam κ E (0, 0) (2 * r + 1) (torusPull z' V)) p q * v q).re +
        0 * ∑ p, ‖v p‖ ^ 2 := fun v => by rw [hfq, zero_mul, add_zero]
  have q2 : ∀ u, (∑ p, ∑ q, star (gm u p) *
        dirOp κ (dirPot lam κ E (0, 0) (2 * r + 1) (torusPull z' V)) p q * gm u q).re ≤
      (∑ x, ∑ y, star (u x) * compress (torusK sg lam κ E V) (tball z r) x y * u y).re +
        0 * ∑ x, ‖u x‖ ^ 2 := fun u => by rw [hgq, zero_mul, add_zero]
  have h1 := operator_weight_le hS hK f hfn q1 le_rfl
  have h2 := operator_weight_le hK hS gm hgn q2 le_rfl
  have c1 := (operator_compare hS hK f hfn q1).2
  have c2 := (operator_compare hK hS gm hgn q2).2
  simp only [add_zero, one_mul] at h1 h2
  refine ⟨le_antisymm h2 h1, fun g => ⟨fun h i => ?_, fun h i => ?_⟩⟩
  · simpa using c1 g h i
  · simpa using c2 g h i

end AndersonEdge
