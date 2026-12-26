module

public import AndersonEdge.Cuts.Operator

/-!
# Decay and singular values of a gapped inverse

Exponential conjugation, §4.4 [ext:3.4], and the summable singular values of a compression with a
gap, §4.6 [ext:3.6]. All statements hold sample by sample.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- The rate of the exponential conjugation at a gap `g`, §4.4 [ext:3.4]. -/
def conjRate (g : ℝ) : ℝ := min 1 (Real.sqrt g / 4)

/-! ### Spectral facts for self-adjoint matrices -/

/-- The coefficients of `K w` in the eigenbasis of `K`. -/
private theorem conjugate_coeff {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (w : EuclideanSpace ℂ n) (i : n) :
    inner ℂ (hK.eigenvectorBasis i) (Matrix.toEuclideanLin K w) =
      (hK.eigenvalues i : ℂ) * inner ℂ (hK.eigenvectorBasis i) w := by
  have hs : (Matrix.toEuclideanLin K).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 hK
  have he : Matrix.toEuclideanLin K (hK.eigenvectorBasis i) =
      (hK.eigenvalues i : ℂ) • hK.eigenvectorBasis i := by
    ext x
    have := congrFun (hK.mulVec_eigenvectorBasis i) x
    simpa [Matrix.ofLp_toLpLin] using this
  rw [← hs, he, inner_smul_left, Complex.conj_ofReal]

/-- A lower bound of the eigenvalues bounds the form from below. -/
private theorem conjugate_form_ge {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) {c : ℝ} (h : ∀ i, c ≤ hK.eigenvalues i) (v : n → ℂ) :
    c * ∑ x, ‖v x‖ ^ 2 ≤ (∑ x, ∑ y, star (v x) * K x y * v y).re := by
  set w : EuclideanSpace ℂ n := WithLp.toLp 2 v with hw
  have h1 : ∑ x, ∑ y, star (v x) * K x y * v y = inner ℂ w (Matrix.toEuclideanLin K w) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hw, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, Finset.sum_mul, starRingEnd_apply]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∑ x, ‖v x‖ ^ 2 = ∑ i, ‖inner ℂ (hK.eigenvectorBasis i) w‖ ^ 2 := by
    rw [hK.eigenvectorBasis.sum_sq_norm_inner_right, EuclideanSpace.norm_sq_eq]
  rw [h1, ← hK.eigenvectorBasis.sum_inner_mul_inner w, Complex.re_sum, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [conjugate_coeff, ← inner_conj_symm w, mul_left_comm, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-- A self-adjoint matrix with positive eigenvalues is invertible. -/
private theorem conjugate_isUnit {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (h : ∀ i, 0 < hK.eigenvalues i) : IsUnit K.det := by
  rw [isUnit_iff_ne_zero, hK.det_eq_prod_eigenvalues, Finset.prod_ne_zero_iff]
  exact fun i _ => Complex.ofReal_ne_zero.2 (h i).ne'

/-- The form of the inverse of a positive matrix, in its eigenbasis. -/
private theorem conjugate_inv_form {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (h : ∀ i, 0 < hK.eigenvalues i) (a b : EuclideanSpace ℂ n) :
    ‖inner ℂ a (Matrix.toEuclideanLin K⁻¹ b)‖ ≤
      ∑ i, (‖inner ℂ (hK.eigenvectorBasis i) a‖ ^ 2 +
        ‖inner ℂ (hK.eigenvectorBasis i) b‖ ^ 2) / 2 * (hK.eigenvalues i)⁻¹ := by
  have hb : Matrix.toEuclideanLin K (Matrix.toEuclideanLin K⁻¹ b) = b := by
    ext x
    simp [Matrix.ofLp_toLpLin, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (conjugate_isUnit hK h)]
  rw [← hK.eigenvectorBasis.sum_inner_mul_inner a]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hc := conjugate_coeff hK (Matrix.toEuclideanLin K⁻¹ b) i
  rw [hb] at hc
  have hi := h i
  have e : inner ℂ (hK.eigenvectorBasis i) (Matrix.toEuclideanLin K⁻¹ b) =
      (((hK.eigenvalues i)⁻¹ : ℝ) : ℂ) * inner ℂ (hK.eigenvectorBasis i) b := by
    rw [hc, Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hi.ne')]
  rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hi.le),
    norm_inner_symm a]
  have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖inner ℂ (hK.eigenvectorBasis i) a‖
    ‖inner ℂ (hK.eigenvectorBasis i) b‖) (inv_nonneg.2 hi.le)
  linarith

/-! ### Norms of blocks -/

/-- A bound of the block norm from the sums of squares. -/
private theorem conjugate_opOn_le {n k : Type*} [DecidableEq k] (G : Matrix n k ℂ) (X : Finset n)
    (Y : Finset k) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : k → ℂ, ∑ x ∈ X, ‖∑ y ∈ Y, G x y * v y‖ ^ 2 ≤ c ^ 2 * ∑ y ∈ Y, ‖v y‖ ^ 2) :
    opOn G X Y ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun w => ?_
  have hv : ∀ y : Y, Function.extend Subtype.val w.ofLp 0 (y : k) = w.ofLp y := fun y =>
    Subtype.val_injective.extend_apply _ _ _
  have h' := h (Function.extend Subtype.val w.ofLp 0)
  have e1 : ∀ x, ∑ y ∈ Y, G x y * Function.extend Subtype.val w.ofLp 0 y =
      ∑ y : Y, G x y * w.ofLp y := by
    intro x
    rw [← Finset.sum_coe_sort Y]
    exact Finset.sum_congr rfl fun y _ => by rw [hv]
  have e2 : ∑ y ∈ Y, ‖Function.extend Subtype.val w.ofLp 0 y‖ ^ 2 = ∑ y : Y, ‖w.ofLp y‖ ^ 2 := by
    rw [← Finset.sum_coe_sort Y]
    exact Finset.sum_congr rfl fun y _ => by rw [hv]
  simp only [e1, e2] at h'
  rw [← Finset.sum_coe_sort X] at h'
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact h'

/-- The block norm bounds the sums of squares. -/
private theorem conjugate_sum_le_opOn {n k : Type*} [DecidableEq k] (G : Matrix n k ℂ)
    (X : Finset n) (Y : Finset k) (v : k → ℂ) :
    ∑ x ∈ X, ‖∑ y ∈ Y, G x y * v y‖ ^ 2 ≤ opOn G X Y ^ 2 * ∑ y ∈ Y, ‖v y‖ ^ 2 := by
  have h := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (G.submatrix (fun x : X => (x : n)) fun y : Y => (y : k)))).le_opNorm
      (WithLp.toLp 2 fun y : Y => v y)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  have e1 : ∀ x, ∑ y ∈ Y, G x y * v y = ∑ y : Y, G x y * v y := fun x =>
    (Finset.sum_coe_sort Y fun y => G x y * v y).symm
  have e2 : ∑ y ∈ Y, ‖v y‖ ^ 2 = ∑ y : Y, ‖v y‖ ^ 2 :=
    (Finset.sum_coe_sort Y fun y => ‖v y‖ ^ 2).symm
  simp only [e1, e2]
  rw [← Finset.sum_coe_sort X]
  exact h2

/-- A sum over the part of a set inside `D` of a function vanishing outside `D`. -/
private theorem conjugate_sum_subtype {n M : Type*} [AddCommMonoid M] [DecidableEq n]
    (D s : Finset n) (f : n → M) (h : ∀ x ∉ D, f x = 0) :
    ∑ x ∈ s.subtype (· ∈ D), f x = ∑ x ∈ s, f x := by
  rw [Finset.sum_subtype_eq_sum_filter]
  exact Finset.sum_filter_of_ne fun x _ hx => by_contra fun hD => hx (h x hD)

/-- The block norm of a matrix extended by zero is at most that of its block. -/
private theorem conjugate_opOn_extend {n : Type*} [DecidableEq n] {D : Finset n}
    (N : Matrix D D ℂ) (X Y : Finset n) :
    opOn (extendOn N) X Y ≤ opOn N (X.subtype (· ∈ D)) (Y.subtype (· ∈ D)) := by
  refine conjugate_opOn_le _ _ _ (norm_nonneg _) fun v => ?_
  have hrow : ∀ x : D, ∑ y ∈ Y, extendOn N x y * v y =
      ∑ y ∈ Y.subtype (· ∈ D), N x y * v y := by
    intro x
    rw [← conjugate_sum_subtype D Y (fun y => extendOn N x y * v y)
      (fun y hy => by simp [extendOn, hy])]
    exact Finset.sum_congr rfl fun y _ => by simp [extendOn]
  rw [← conjugate_sum_subtype D X _ (fun x hx => by simp [extendOn, hx])]
  simp only [hrow]
  refine (conjugate_sum_le_opOn N _ _ fun y : D => v y).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [Finset.sum_subtype_eq_sum_filter (fun y => ‖v y‖ ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _

/-- The Hilbert–Schmidt norm of a block of a matrix extended by zero. -/
private theorem conjugate_hsOn_extend {n : Type*} [DecidableEq n] {D : Finset n}
    (N : Matrix D D ℂ) (X Y : Finset n) :
    hsOn (extendOn N) X Y = hsOn N (X.subtype (· ∈ D)) (Y.subtype (· ∈ D)) := by
  unfold hsOn
  congr 1
  rw [← conjugate_sum_subtype D X _ (fun x hx => by simp [extendOn, hx])]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← conjugate_sum_subtype D Y _ (fun y hy => by simp [extendOn, hy])]
  exact Finset.sum_congr rfl fun y _ => by simp [extendOn]

/-! ### Distances and steps on the torus -/

/-- The cyclic distance through the representative of least absolute value. -/
private theorem conjugate_cyclic_eq {l : ℕ} [NeZero l] (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The triangle inequality for the torus distance. -/
private theorem conjugate_dist_tri {l : ℕ} [NeZero l] (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h (a b c : ZMod l) : cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
    simp only [conjugate_cyclic_eq]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- The torus distance is symmetric. -/
private theorem conjugate_dist_comm {l : ℕ} (x y : Site l) : torusDist x y = torusDist y x := by
  unfold torusDist cyclicDist
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

/-- The torus distance of a site to itself. -/
private theorem conjugate_dist_self {l : ℕ} (x : Site l) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- A step has length at most one. -/
private theorem conjugate_hop_dist {l : ℕ} [NeZero l] {x y : Site l} (h : hopping l x y ≠ 0) :
    torusDist x y ≤ 1 := by
  have h1 : (1 : ZMod l).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have h0 (a : ZMod l) : cyclicDist a a ≤ 1 := by simp [cyclicDist]
  have hp (a : ZMod l) : cyclicDist a (a + 1) ≤ 1 :=
    (min_le_right _ _).trans (by rwa [add_sub_cancel_left])
  have hm (a : ZMod l) : cyclicDist a (a - 1) ≤ 1 :=
    (min_le_left _ _).trans (by rwa [sub_sub_cancel])
  have : y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1) := by
    by_contra hc
    simp only [not_or] at hc
    exact h (by simp [hopping, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2])
  rcases this with rfl | rfl | rfl | rfl <;> refine max_le ?_ ?_ <;> simp [h0, hp, hm]

/-- Each row of the hopping matrix has absolute sum at most four. -/
private theorem conjugate_hop_row {l : ℕ} [NeZero l] (x : Site l) :
    ∑ y, ‖hopping l x y‖ ≤ 4 := by
  have h (a : Site l) : ∑ y, ‖(if y = a then (1 : ℂ) else 0)‖ = 1 := by
    simp [apply_ite]
  refine (Finset.sum_le_sum (g := fun y => ‖(if y = x + (1, 0) then (1 : ℂ) else 0)‖ +
    ‖(if y = x - (1, 0) then (1 : ℂ) else 0)‖ + ‖(if y = x + (0, 1) then (1 : ℂ) else 0)‖ +
    ‖(if y = x - (0, 1) then (1 : ℂ) else 0)‖) fun y _ => ?_).trans ?_
  · exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  · simp only [Finset.sum_add_distrib, h]
    norm_num

/-! ### Exponential conjugation -/

/-- `1 ≤ cosh t`. -/
private theorem conjugate_one_le_cosh (t : ℝ) : 1 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]

/-- `cosh t - 1 ≤ t²` on `[-1, 1]`. -/
private theorem conjugate_cosh {t : ℝ} (ht : |t| ≤ 1) : Real.cosh t - 1 ≤ t ^ 2 := by
  have h1 : t ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) ht
  have h2 := Real.abs_exp_sub_one_le (x := t ^ 2 / 2)
    (by rw [abs_of_nonneg (by positivity)]; linarith)
  rw [abs_of_nonneg (show 0 ≤ t ^ 2 / 2 by positivity)] at h2
  have h3 := (le_abs_self _).trans h2
  have h4 := Real.cosh_le_exp_half_sq t
  linarith

/-- The form of a self-adjoint matrix conjugated by `e^φ` loses at most the Schur bound of its
Hermitian change. -/
private theorem conjugate_weighted {n : Type*} [Fintype n] {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (φ : n → ℝ) (w : n → ℂ) {g δ : ℝ}
    (hform : g * ∑ x, ‖w x‖ ^ 2 ≤ (∑ x, ∑ y, star (w x) * M x y * w y).re)
    (hrow : ∀ x, ∑ y, ‖M x y‖ * (Real.cosh (φ x - φ y) - 1) ≤ δ) :
    (g - δ) * ∑ x, ‖w x‖ ^ 2 ≤
      (∑ x, ∑ y, star (w x) * M x y * w y * (Real.exp (φ y - φ x) : ℂ)).re := by
  set t : n → n → ℝ := fun x y => (star (w x) * M x y * w y).re with ht
  set a : n → n → ℝ := fun x y => ‖M x y‖ * (Real.cosh (φ x - φ y) - 1) with ha
  have htsym : ∀ x y, t y x = t x y := by
    intro x y
    have e : star (w y) * M y x * w x = star (star (w x) * M x y * w y) := by
      rw [star_mul', star_mul', star_star, hM.apply y x]
      ring
    simp only [ht, e]
    exact Complex.conj_re _
  have ha0 : ∀ x y, 0 ≤ a x y := fun x y =>
    mul_nonneg (norm_nonneg _) (sub_nonneg.2 (conjugate_one_le_cosh _))
  have hasym : ∀ x y, a y x = a x y := by
    intro x y
    simp only [ha]
    rw [show φ y - φ x = -(φ x - φ y) by ring, Real.cosh_neg, ← hM.apply y x, norm_star]
  have hre : (∑ x, ∑ y, star (w x) * M x y * w y * (Real.exp (φ y - φ x) : ℂ)).re =
      ∑ x, ∑ y, t x y * Real.exp (φ y - φ x) := by
    simp only [Complex.re_sum, ht, Complex.re_mul_ofReal]
  have hswap : ∑ x, ∑ y, t x y * Real.exp (φ y - φ x) =
      ∑ x, ∑ y, t x y * Real.exp (φ x - φ y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [htsym]
  have hcosh : ∑ x, ∑ y, t x y * Real.exp (φ y - φ x) =
      (∑ x, ∑ y, t x y) + ∑ x, ∑ y, t x y * (Real.cosh (φ x - φ y) - 1) := by
    have h2 : ∑ x, ∑ y, t x y * Real.cosh (φ x - φ y) =
        ((∑ x, ∑ y, t x y * Real.exp (φ x - φ y)) +
          ∑ x, ∑ y, t x y * Real.exp (φ y - φ x)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Real.cosh_eq, neg_sub]
      ring
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [h2, ← hswap]
    ring
  have ht0 : (∑ x, ∑ y, t x y) = (∑ x, ∑ y, star (w x) * M x y * w y).re := by
    simp only [Complex.re_sum, ht]
  have hlow : -(∑ x, ∑ y, (‖w x‖ ^ 2 + ‖w y‖ ^ 2) / 2 * a x y) ≤
      ∑ x, ∑ y, t x y * (Real.cosh (φ x - φ y) - 1) := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have h1 : |t x y| ≤ ‖w x‖ * ‖M x y‖ * ‖w y‖ := by
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, norm_star]
    have h2 := two_mul_le_add_sq ‖w x‖ ‖w y‖
    have h3 : |t x y| ≤ (‖w x‖ ^ 2 + ‖w y‖ ^ 2) / 2 * ‖M x y‖ := by
      refine h1.trans ?_
      nlinarith [norm_nonneg (M x y)]
    have h4 : 0 ≤ Real.cosh (φ x - φ y) - 1 := sub_nonneg.2 (conjugate_one_le_cosh _)
    have h5 := mul_le_mul_of_nonneg_right ((neg_le_neg h3).trans (neg_abs_le _)) h4
    simp only [ha]
    linarith
  have hS1 : ∑ x, ∑ y, ‖w x‖ ^ 2 * a x y ≤ δ * ∑ x, ‖w x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hrow x) (sq_nonneg _)
  have hS2 : ∑ x, ∑ y, ‖w y‖ ^ 2 * a x y = ∑ x, ∑ y, ‖w x‖ ^ 2 * a x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hasym]
  have hhalf : ∑ x, ∑ y, (‖w x‖ ^ 2 + ‖w y‖ ^ 2) / 2 * a x y =
      ((∑ x, ∑ y, ‖w x‖ ^ 2 * a x y) + ∑ x, ∑ y, ‖w y‖ ^ 2 * a x y) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hre, hcosh, ht0, sub_mul]
  rw [hhalf, hS2] at hlow
  linarith

/-- Decay of a block of the inverse of a gapped compression, for sets inside `D`. -/
private theorem conjugate_block {sg lam s κ E g : ℝ} (hsg : IsEdgeSign sg)
    (hs : IsScale lam s κ) (hg : 0 < g) {l : ℕ} [NeZero l] {V : Site l → ℝ}
    {D : Finset (Site l)} (hD : HasGap sg lam κ E g D V) {X Y : Finset D} {m : ℕ}
    (hm : ∀ x ∈ X, ∀ y ∈ Y, m ≤ torusDist (x : Site l) y) :
    opOn (compress (torusK sg lam κ E V) D)⁻¹ X Y ≤
      2 / g * Real.exp (-(conjRate g * m / scaleLen lam s)) := by
  set M := compress (torusK sg lam κ E V) D with hMdef
  have hM : M.IsHermitian := compress_isHermitian (torusK_isHermitian sg lam κ E V) D
  have hgap : ∀ i, g ≤ hM.eigenvalues i := hD
  have hunit : IsUnit M.det := conjugate_isUnit hM fun i => hg.trans_le (hgap i)
  have hκ : 0 < κ := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (sq_nonneg (lam * Real.sqrt s))
    linarith [hs.le_kappa]
  set L : ℝ := (scaleLen lam s : ℝ) with hLdef
  have hκL : κ ≤ L ^ 2 := hs.kappa_le
  have hL : 1 ≤ L := by
    have : scaleLen lam s ≠ 0 := by
      intro h0
      rw [hLdef, h0, Nat.cast_zero] at hκL
      linarith
    rw [hLdef]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hL0 : 0 < L := one_pos.trans_le hL
  set ν := conjRate g with hνdef
  have hν0 : 0 < ν := lt_min one_pos (div_pos (Real.sqrt_pos.2 hg) (by norm_num))
  have hν1 : ν ≤ 1 := min_le_left _ _
  have hνg : ν ^ 2 ≤ g / 16 := by
    refine (pow_le_pow_left₀ hν0.le (min_le_right _ _) 2).trans (le_of_eq ?_)
    rw [div_pow, Real.sq_sqrt hg.le]
    norm_num
  have hνL : ν / L ≤ 1 := by
    rw [div_le_one hL0]
    linarith
  refine conjugate_opOn_le _ X Y (by positivity) fun v => ?_
  set b : D → ℂ := fun y => if y ∈ Y then v y else 0 with hbdef
  set u : D → ℂ := M⁻¹.mulVec b with hudef
  have hMu : M.mulVec u = b := by
    rw [hudef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hXu : ∀ x, ∑ y ∈ Y, M⁻¹ x y * v y = u x := by
    intro x
    simp only [hudef, hbdef, Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter]
  have hYb : ∑ y ∈ Y, ‖v y‖ ^ 2 = ∑ y, ‖b y‖ ^ 2 := by
    simp only [hbdef, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, zero_pow two_ne_zero,
      Finset.sum_ite_mem, Finset.univ_inter]
  simp only [hXu, hYb]
  set f : D → ℕ := fun z => Finset.fold min m (fun x : D => torusDist (z : Site l) x) X with hfdef
  set φ : D → ℝ := fun z => ν * f z / L with hφdef
  set w : D → ℂ := fun z => (Real.exp (-φ z) : ℂ) * u z with hwdef
  have hfX : ∀ x ∈ X, f x = 0 := fun x hx => Nat.le_zero.1
    ((Finset.fold_min_le _).2 (Or.inr ⟨x, hx, (conjugate_dist_self _).le⟩))
  have hfY : ∀ y ∈ Y, f y = m := fun y hy => le_antisymm
    ((Finset.fold_min_le _).2 (Or.inl le_rfl))
    ((Finset.le_fold_min _).2 ⟨le_rfl, fun x hx => by
      rw [conjugate_dist_comm]
      exact hm x hx y hy⟩)
  have hlip : ∀ z z' : D, f z ≤ f z' + torusDist (z : Site l) z' := by
    intro z z'
    rcases (Finset.fold_min_le (f z')).1 le_rfl with h | ⟨x, hx, h⟩
    · exact ((Finset.fold_min_le _).2 (Or.inl le_rfl)).trans (h.trans (Nat.le_add_right _ _))
    · have h1 : f z ≤ torusDist (z : Site l) x :=
        (Finset.fold_min_le _).2 (Or.inr ⟨x, hx, le_rfl⟩)
      have h2 := conjugate_dist_tri (z : Site l) z' x
      omega
  have hrow : ∀ x : D, ∑ y, ‖M x y‖ * (Real.cosh (φ x - φ y) - 1) ≤ g / 4 := by
    intro x
    have hterm : ∀ y : D, ‖M x y‖ * (Real.cosh (φ x - φ y) - 1) ≤
        κ * (ν / L) ^ 2 * ‖hopping l (x : Site l) y‖ := by
      intro y
      by_cases hxy : x = y
      · subst hxy
        rw [sub_self, Real.cosh_zero, sub_self, mul_zero]
        positivity
      have hne : (x : Site l) ≠ y := fun h => hxy (Subtype.ext h)
      have hsn : ‖(sg : ℂ)‖ = 1 := by
        rcases hsg with h | h <;> simp [h]
      have hMxy : ‖M x y‖ = κ * ‖hopping l (x : Site l) y‖ := by
        have e : M x y = -((κ : ℂ) * ((sg : ℂ) * hopping l (x : Site l) y)) := by
          simp only [hMdef, compress, Matrix.submatrix_apply, torusK, torusH, Matrix.smul_apply,
            Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_ne hne,
            Matrix.diagonal_apply_ne _ hne, smul_eq_mul]
          ring
        rw [e, norm_neg, norm_mul, norm_mul, hsn, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hκ.le]
      by_cases h0 : hopping l (x : Site l) y = 0
      · rw [hMxy, h0, norm_zero]
        simp
      have hd := conjugate_hop_dist h0
      have h1 := hlip x y
      have h2 := hlip y x
      rw [conjugate_dist_comm (y : Site l)] at h2
      have h1' : (f x : ℝ) ≤ f y + 1 := by exact_mod_cast h1.trans (by omega)
      have h2' : (f y : ℝ) ≤ f x + 1 := by exact_mod_cast h2.trans (by omega)
      have habs : |φ x - φ y| ≤ ν / L := by
        have e : φ x - φ y = ν / L * ((f x : ℝ) - f y) := by
          simp only [hφdef]
          ring
        rw [e, abs_mul, abs_of_nonneg (div_nonneg hν0.le hL0.le)]
        refine mul_le_of_le_one_right (div_nonneg hν0.le hL0.le) ?_
        rw [abs_le]
        constructor <;> linarith
      have hc : Real.cosh (φ x - φ y) - 1 ≤ (ν / L) ^ 2 := by
        refine (conjugate_cosh (habs.trans hνL)).trans ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [hMxy, mul_right_comm κ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hκ.le) (norm_nonneg _)
    refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
    rw [← Finset.mul_sum]
    have hsum : ∑ y : D, ‖hopping l (x : Site l) y‖ ≤ 4 := by
      rw [Finset.sum_coe_sort D fun y => ‖hopping l (x : Site l) y‖]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
        fun _ _ _ => norm_nonneg _).trans (conjugate_hop_row _)
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
    have h1 : κ * (ν / L) ^ 2 ≤ ν ^ 2 := by
      refine (mul_le_mul_of_nonneg_right hκL (sq_nonneg _)).trans (le_of_eq ?_)
      field_simp
    linarith
  have hw := conjugate_weighted hM φ w (conjugate_form_ge hM hgap w) hrow
  set e := Real.exp (-(ν * m / L)) with hedef
  have hsource : ∑ x, ∑ y, star (w x) * M x y * w y * (Real.exp (φ y - φ x) : ℂ) =
      (e : ℂ) * ∑ x, star (w x) * b x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hy : ∀ y, star (w x) * M x y * w y * (Real.exp (φ y - φ x) : ℂ) =
        star (w x) * (Real.exp (-φ x) : ℂ) * (M x y * u y) := by
      intro y
      have hexp : (Real.exp (-φ y) : ℂ) * (Real.exp (φ y - φ x) : ℂ) =
          (Real.exp (-φ x) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        congr 2
        ring
      rw [← hexp]
      simp only [hwdef]
      ring
    rw [Finset.sum_congr rfl fun y _ => hy y, ← Finset.mul_sum,
      show ∑ y, M x y * u y = b x from congrFun hMu x]
    by_cases hx : x ∈ Y
    · have : (Real.exp (-φ x) : ℂ) = (e : ℂ) := by
        simp only [hedef, hφdef, hfY x hx]
      rw [this]
      ring
    · simp [hbdef, hx]
  have hcs : (∑ x, star (w x) * b x).re ≤
      Real.sqrt (∑ x, ‖w x‖ ^ 2) * Real.sqrt (∑ x, ‖b x‖ ^ 2) := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    simp only [norm_mul, norm_star]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  rw [hsource, Complex.re_ofReal_mul] at hw
  have hW0 : 0 ≤ ∑ x, ‖w x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ ∑ x, ‖b x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he0 : 0 < e := Real.exp_pos _
  have hWB : Real.sqrt (∑ x, ‖w x‖ ^ 2) ≤ 2 / g * e * Real.sqrt (∑ x, ‖b x‖ ^ 2) := by
    have h1 := hw.trans (mul_le_mul_of_nonneg_left hcs he0.le)
    set W := Real.sqrt (∑ x, ‖w x‖ ^ 2) with hWdef
    set B := Real.sqrt (∑ x, ‖b x‖ ^ 2) with hBdef
    have hW2 : W ^ 2 = ∑ x, ‖w x‖ ^ 2 := Real.sq_sqrt hW0
    have hWn : 0 ≤ W := Real.sqrt_nonneg _
    have hBn : 0 ≤ B := Real.sqrt_nonneg _
    rw [← hW2] at h1
    rcases hWn.eq_or_lt with h | h
    · rw [← h]
      positivity
    have h2 : (g - g / 4) * W ≤ e * B := le_of_mul_le_mul_right (by nlinarith) h
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hg]
    nlinarith [mul_nonneg he0.le hBn]
  have hXw : ∑ x ∈ X, ‖u x‖ ^ 2 ≤ ∑ x, ‖w x‖ ^ 2 := by
    have : ∑ x ∈ X, ‖u x‖ ^ 2 = ∑ x ∈ X, ‖w x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [hwdef, hφdef, hfX x hx]
    rw [this]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) fun _ _ _ => sq_nonneg _
  refine hXw.trans ?_
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hWB 2
  rwa [mul_pow, Real.sq_sqrt hW0, Real.sq_sqrt hB0] at this

/-- Exponential conjugation, §4.4 [ext:3.4]: decay of the inverse of a gapped compression between
any two sets. -/
theorem gapInv_opOn_le {sg lam s κ E g : ℝ} (hsg : IsEdgeSign sg) (hs : IsScale lam s κ)
    (hg : 0 < g) {l : ℕ} [NeZero l] {V : Site l → ℝ} {D : Finset (Site l)}
    (hD : HasGap sg lam κ E g D V) {X Y : Finset (Site l)} {m : ℕ}
    (hm : ∀ x ∈ X, ∀ y ∈ Y, m ≤ torusDist x y) :
    opOn (extendOn (compress (torusK sg lam κ E V) D)⁻¹) X Y ≤
      2 / g * Real.exp (-(conjRate g * m / scaleLen lam s)) := by
  refine (conjugate_opOn_extend _ X Y).trans (conjugate_block hsg hs hg hD fun x hx y hy => ?_)
  exact hm _ (Finset.mem_subtype.1 hx) _ (Finset.mem_subtype.1 hy)

/-! ### Singular values -/

/-- The `3/2`-power sum of the singular values of a gapped inverse, §4.6 [ext:3.6]. -/
theorem gapInv_rpow_sum_le {g : ℝ} (hg : 0 < g) : ∃ C : ℝ, 0 < C ∧
    ∀ {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ} (hK : K.IsHermitian),
      (∀ i, g ≤ hK.eigenvalues i) →
        ∑ i, hK.eigenvalues i ^ (-(3 / 2) : ℝ) ≤ C * opWeight hK := by
  refine ⟨g ^ (-(3 / 2) : ℝ) + 3 * g ^ (-(1 / 2) : ℝ), by positivity, ?_⟩
  intro n _ _ K hK h
  obtain ⟨hW1, hWc, -, -⟩ := opWeight_spec hK
  set W := opWeight hK
  have h52 : (-(5 / 2) : ℝ) < -1 := by norm_num
  have h32 : (-(3 / 2) : ℝ) < -1 := by norm_num
  have i52 := integrableOn_Ioi_rpow_of_lt h52 hg
  have i32 := integrableOn_Ioi_rpow_of_lt h32 hg
  set F : n → ℝ → ℝ := fun i =>
    (Set.Ioi (hK.eigenvalues i)).indicator fun t => t ^ (-(5 / 2) : ℝ) with hF
  have hFi : ∀ i, IntegrableOn (F i) (Set.Ioi g) := fun i => i52.indicator measurableSet_Ioi
  have hterm : ∀ i, hK.eigenvalues i ^ (-(3 / 2) : ℝ) = 3 / 2 * ∫ t in Set.Ioi g, F i t := by
    intro i
    have hi : 0 < hK.eigenvalues i := hg.trans_le (h i)
    rw [hF, setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right (h i),
      integral_Ioi_rpow_of_lt h52 hi, show (-(5 / 2) : ℝ) + 1 = -(3 / 2) by norm_num]
    ring
  have hpt : ∀ t ∈ Set.Ioi g, ∑ i, F i t ≤ W * (t ^ (-(5 / 2) : ℝ) + t ^ (-(3 / 2) : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := hg.trans ht
    have h1 : ∑ i, F i t =
        ((Finset.univ.filter fun i => hK.eigenvalues i < t).card : ℝ) * t ^ (-(5 / 2) : ℝ) := by
      simp only [hF, Set.indicator_apply, Set.mem_Ioi]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 : ((Finset.univ.filter fun i => hK.eigenvalues i < t).card : ℝ) ≤ W * (1 + t) := by
      refine le_trans ?_ (hWc t ht0.le)
      exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => le_of_lt hi)
    have h3 : t ^ (-(3 / 2) : ℝ) = t * t ^ (-(5 / 2) : ℝ) := by
      conv_rhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht0]
      norm_num
    rw [h1, h3]
    refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht0.le _)).trans (le_of_eq ?_)
    ring
  have isum : IntegrableOn (fun t : ℝ => W * (t ^ (-(5 / 2) : ℝ) + t ^ (-(3 / 2) : ℝ)))
      (Set.Ioi g) := (i52.add i32).const_mul W
  have hmono := setIntegral_mono_on (integrable_finsetSum _ fun i _ => hFi i) isum
    measurableSet_Ioi hpt
  rw [integral_finsetSum _ fun i _ => hFi i, integral_const_mul, integral_add i52 i32,
    integral_Ioi_rpow_of_lt h52 hg, integral_Ioi_rpow_of_lt h32 hg,
    show (-(5 / 2) : ℝ) + 1 = -(3 / 2) by norm_num,
    show (-(3 / 2) : ℝ) + 1 = -(1 / 2) by norm_num] at hmono
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hmono (by norm_num)).trans (le_of_eq ?_)
  ring

/-- The inner product with a vector extended by zero reads the other vector on the set. -/
private theorem conjugate_inner_extend {n : Type*} [Fintype n] (Z : Finset n)
    (a : EuclideanSpace ℂ Z) (c : EuclideanSpace ℂ n) :
    inner ℂ (WithLp.toLp 2 (Function.extend Subtype.val a.ofLp 0) : EuclideanSpace ℂ n) c =
      inner ℂ a (WithLp.toLp 2 fun z : Z => c.ofLp z) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine (Fintype.sum_of_injective (Subtype.val : Z → n) Subtype.val_injective _ _
    (fun x hx => ?_) fun x => ?_).symm
  · simp [Function.extend_apply' _ _ _ hx]
  · simp

/-- `Σ s_k² ≤ ‖·‖^{1/2} Σ s_k^{3/2}` for a block of the inverse, §4.6 [ext:3.6]. -/
theorem inv_hsOn_sq_le {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (hpos : ∀ i, 0 < hK.eigenvalues i) (X Y : Finset n) :
    hsOn K⁻¹ X Y ^ 2 ≤
      Real.sqrt (opOn K⁻¹ X Y) * ∑ i, hK.eigenvalues i ^ (-(3 / 2) : ℝ) := by
  set B : Matrix X Y ℂ := K⁻¹.submatrix (fun x : X => (x : n)) fun y : Y => (y : n) with hB
  set T := Matrix.toEuclideanLin B with hT
  have hH := Matrix.isHermitian_conjTranspose_mul_self B
  set v : Y → EuclideanSpace ℂ Y := fun k => hH.eigenvectorBasis k with hv
  set σ : Y → ℝ := fun k => ‖T (v k)‖ with hσ
  have hv1 : ∀ k, ‖v k‖ = 1 := fun k => hH.eigenvectorBasis.orthonormal.1 k
  have hvv : ∀ j k, inner ℂ (v j) (v k) = if j = k then 1 else 0 :=
    orthonormal_iff_ite.1 hH.eigenvectorBasis.orthonormal
  have hTT : ∀ j k, inner ℂ (T (v j)) (T (v k)) =
      (hH.eigenvalues k : ℂ) * inner ℂ (v j) (v k) := by
    intro j k
    have h1 : LinearMap.adjoint T (T (v k)) = (hH.eigenvalues k : ℂ) • v k := by
      rw [hT, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      ext x
      have := congrFun (hH.mulVec_eigenvectorBasis k) x
      simpa [hv, Matrix.ofLp_toLpLin, Matrix.mulVec_mulVec] using this
    rw [← LinearMap.adjoint_inner_right, h1, inner_smul_right]
  have hσ2 : ∀ k, σ k ^ 2 = hH.eigenvalues k := by
    intro k
    have h1 : (‖T (v k)‖ : ℂ) ^ 2 = (hH.eigenvalues k : ℂ) := by
      refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (T (v k))).symm.trans ?_
      rw [hTT, hvv, ite_eq_left rfl, mul_one]
    exact_mod_cast h1
  have hfro : ∑ k, σ k ^ 2 = ∑ y, ∑ x, ‖B x y‖ ^ 2 := by
    have h2 : ((∑ k, hH.eigenvalues k : ℝ) : ℂ) = ((∑ y, ∑ x, ‖B x y‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine hH.trace_eq_sum_eigenvalues.symm.trans ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => Complex.conj_mul' _
    rw [Finset.sum_congr rfl fun k _ => hσ2 k]
    exact_mod_cast h2
  have hσρ : ∀ k, σ k ≤ opOn K⁻¹ X Y := by
    intro k
    have := (LinearMap.toContinuousLinearMap T).le_opNorm (v k)
    rw [hv1, mul_one] at this
    exact this
  have hsq : ∀ k, σ k ^ 2 ≤ Real.sqrt (opOn K⁻¹ X Y) * σ k ^ (3 / 2 : ℝ) := by
    intro k
    have h0 : 0 ≤ σ k := norm_nonneg _
    have e : σ k ^ 2 = Real.sqrt (σ k) * σ k ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add' h0 (by norm_num)]
      norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hσρ k)) (Real.rpow_nonneg h0 _)
  have hmain : ∑ k, σ k ^ (3 / 2 : ℝ) ≤ ∑ i, hK.eigenvalues i ^ (-(3 / 2) : ℝ) := by
    set U : Y → EuclideanSpace ℂ n := fun k =>
      WithLp.toLp 2 (Function.extend Subtype.val ((σ k : ℂ)⁻¹ • T (v k)).ofLp 0) with hU
    set W : Y → EuclideanSpace ℂ n := fun k =>
      WithLp.toLp 2 (Function.extend Subtype.val (v k).ofLp 0) with hW
    set I : Finset Y := Finset.univ.filter fun k => 0 < σ k with hI
    have hIpos : ∀ k : I, 0 < σ k := fun k => (Finset.mem_filter.1 k.property).2
    have hres : ∀ k : I, (WithLp.toLp 2 fun x : X => (U k).ofLp x) = (σ k : ℂ)⁻¹ • T (v k) := by
      intro k
      ext x
      simp only [hU]
      exact Subtype.val_injective.extend_apply _ _ _
    have hUo : Orthonormal ℂ fun k : I => U k := by
      rw [orthonormal_iff_ite]
      intro j k
      have e : inner ℂ (U j) (U k) =
          inner ℂ ((σ j : ℂ)⁻¹ • T (v j)) (WithLp.toLp 2 fun x : X => (U k).ofLp x) :=
        conjugate_inner_extend X _ _
      rw [e, hres, inner_smul_left, inner_smul_right, hTT, hvv]
      by_cases hjk : j = k
      · subst hjk
        have h0 : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hIpos j).ne'
        rw [ite_eq_left rfl, ite_eq_left rfl, map_inv₀, Complex.conj_ofReal, ← hσ2,
          Complex.ofReal_pow]
        field_simp
      · rw [ite_eq_right hjk, ite_eq_right fun h => hjk (Subtype.ext h)]
        simp
    have hWo : Orthonormal ℂ fun k : I => W k := by
      rw [orthonormal_iff_ite]
      intro j k
      have e : inner ℂ (W j) (W k) = inner ℂ (v j) (WithLp.toLp 2 fun y : Y => (W k).ofLp y) :=
        conjugate_inner_extend Y _ _
      have e' : (WithLp.toLp 2 fun y : Y => (W k).ofLp y) = v k := by
        ext y
        simp only [hW]
        exact Subtype.val_injective.extend_apply _ _ _
      rw [e, e', hvv]
      simp only [Subtype.coe_inj]
    have hKW : ∀ k, (WithLp.toLp 2 fun x : X => (Matrix.toEuclideanLin K⁻¹ (W k)).ofLp x) =
        T (v k) := by
      intro k
      ext x
      simp only [hW, hT, hB, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply]
      refine (Fintype.sum_of_injective (Subtype.val : Y → n) Subtype.val_injective _ _
        (fun y hy => ?_) fun y => ?_).symm
      · simp [Function.extend_apply' _ _ _ hy]
      · simp
    have hσform : ∀ k : I, σ k = ‖inner ℂ (U k) (Matrix.toEuclideanLin K⁻¹ (W k))‖ := by
      intro k
      have e : inner ℂ (U k) (Matrix.toEuclideanLin K⁻¹ (W k)) =
          inner ℂ ((σ k : ℂ)⁻¹ • T (v k))
            (WithLp.toLp 2 fun x : X => (Matrix.toEuclideanLin K⁻¹ (W k)).ofLp x) :=
        conjugate_inner_extend X _ _
      have h0 : (σ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hIpos k).ne'
      have e' : inner ℂ (U k) (Matrix.toEuclideanLin K⁻¹ (W k)) = (σ k : ℂ) := by
        rw [e, hKW, inner_smul_left, hTT, hvv, ite_eq_left rfl, mul_one, map_inv₀,
          Complex.conj_ofReal, ← hσ2, Complex.ofReal_pow]
        field_simp
      rw [e', Complex.norm_real, Real.norm_of_nonneg (hIpos k).le]
    set p : n → I → ℝ := fun i k => (‖inner ℂ (hK.eigenvectorBasis i) (U k)‖ ^ 2 +
      ‖inner ℂ (hK.eigenvectorBasis i) (W k)‖ ^ 2) / 2 with hp
    have hrow : ∀ k : I, σ k ^ (3 / 2 : ℝ) ≤
        ∑ i, p i k * hK.eigenvalues i ^ (-(3 / 2) : ℝ) := by
      intro k
      have hsum1 : ∑ i, p i k = 1 := by
        simp only [hp]
        rw [← Finset.sum_div, Finset.sum_add_distrib, hK.eigenvectorBasis.sum_sq_norm_inner_right,
          hK.eigenvectorBasis.sum_sq_norm_inner_right, hUo.1 k, hWo.1 k]
        norm_num
      have h1 : σ k ≤ ∑ i, p i k * (hK.eigenvalues i)⁻¹ := by
        rw [hσform k]
        exact conjugate_inv_form hK hpos _ _
      refine (Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)).trans ?_
      refine (Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun i => p i k)
        (fun i => (hK.eigenvalues i)⁻¹) (fun i _ => by positivity) hsum1
        (fun i _ => inv_nonneg.2 (hpos i).le) (by norm_num)).trans_eq ?_
      exact Finset.sum_congr rfl fun i _ => by
        rw [Real.inv_rpow (hpos i).le, ← Real.rpow_neg (hpos i).le]
    have hcol : ∀ i, ∑ k, p i k ≤ 1 := by
      intro i
      have a := hUo.sum_inner_products_le (s := Finset.univ) (hK.eigenvectorBasis i)
      have b := hWo.sum_inner_products_le (s := Finset.univ) (hK.eigenvectorBasis i)
      rw [hK.eigenvectorBasis.orthonormal.1 i] at a b
      simp only [norm_inner_symm _ (hK.eigenvectorBasis i)] at a b
      simp only [hp]
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      linarith
    have hzero : ∑ k, σ k ^ (3 / 2 : ℝ) = ∑ k : I, σ k ^ (3 / 2 : ℝ) := by
      rw [Finset.sum_coe_sort I fun k => σ k ^ (3 / 2 : ℝ)]
      refine (Finset.sum_filter_of_ne fun k _ hk => ?_).symm
      refine lt_of_le_of_ne (norm_nonneg _) fun h0 => hk ?_
      have : σ k = 0 := h0.symm
      rw [this, Real.zero_rpow (by norm_num)]
    rw [hzero]
    refine (Finset.sum_le_sum fun k _ => hrow k).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (hpos i).le _) (hcol i)
  have hs2 : hsOn K⁻¹ X Y ^ 2 = ∑ k, σ k ^ 2 := by
    rw [hsOn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _), hfro, Finset.sum_comm (s := Finset.univ),
      ← Finset.sum_coe_sort X]
    exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort Y fun y => ‖K⁻¹ x y‖ ^ 2).symm
  rw [hs2]
  refine (Finset.sum_le_sum fun k _ => hsq k).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hmain (Real.sqrt_nonneg _)

/-- The Hilbert–Schmidt norm of a block of a gapped inverse, §4.6 [ext:3.6]. It bounds the direct
term and the first factor in the proof of (4.15) [fmm:short]. -/
theorem gapInv_hsOn_le {g : ℝ} (hg : 0 < g) : ∃ C : ℝ, 0 < C ∧ ∀ sg lam s κ E : ℝ,
    IsEdgeSign sg → IsScale lam s κ → ∀ (l : ℕ) [NeZero l] (V : Site l → ℝ)
    (D : Finset (Site l)), HasGap sg lam κ E g D V → ∀ (X Y : Finset (Site l)) (m : ℕ),
      (∀ x ∈ X, ∀ y ∈ Y, m ≤ torusDist x y) →
        hsOn (extendOn (compress (torusK sg lam κ E V) D)⁻¹) X Y ^ 2 ≤
          C * boxWeight sg lam κ E D V *
            Real.exp (-(conjRate g * m / (2 * scaleLen lam s))) := by
  obtain ⟨C, hC, h⟩ := gapInv_rpow_sum_le hg
  refine ⟨Real.sqrt (2 / g) * C, mul_pos (Real.sqrt_pos.2 (div_pos two_pos hg)) hC, ?_⟩
  intro sg lam s κ E hsg hs l _ V D hD X Y m hm
  have hM := compress_isHermitian (torusK_isHermitian sg lam κ E V) D
  have hsum : ∑ i, hM.eigenvalues i ^ (-(3 / 2) : ℝ) ≤ C * boxWeight sg lam κ E D V := h hM hD
  have hop := conjugate_block hsg hs hg hD (X := X.subtype (· ∈ D)) (Y := Y.subtype (· ∈ D))
    (m := m) fun x hx y hy => hm _ (Finset.mem_subtype.1 hx) _ (Finset.mem_subtype.1 hy)
  rw [conjugate_hsOn_extend]
  refine (inv_hsOn_sq_le hM (fun i => hg.trans_le (hD i)) _ _).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt hop) hsum
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hg.le.trans (hD i)) _)
    (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (div_pos two_pos hg).le, ← Real.exp_half,
    show -(conjRate g * m / (scaleLen lam s : ℝ)) / 2 =
      -(conjRate g * m / (2 * (scaleLen lam s : ℝ))) by ring]
  ring

end AndersonEdge
