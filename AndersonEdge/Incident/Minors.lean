module

public import AndersonEdge.Exposure.Image
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# Principal minors on the pin cube

A passive complex symmetric matrix with real shifts at finitely many pins: the response to one pin,
the principal minors of the pin response, and the bounds (47.7) [eq:P57], (47.8) [eq:P58].
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

noncomputable section

namespace AndersonEdge.Incident

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- A complex symmetric matrix `A` with `k k^* + a e_o e_oᵀ ⪯ -Im A` (§47). -/
structure IsPassive (A : Matrix V V ℂ) (o : V) (k : V → ℂ) (a : ℝ) : Prop where
  /-- The matrix is symmetric. -/
  symm : Aᵀ = A
  /-- The absorption at the centre is nonnegative. -/
  nonneg : 0 ≤ a
  /-- The source and the absorption at the centre are dominated by the dissipation. -/
  passive : ((2 * Complex.I)⁻¹ • (Aᴴ - A) - vecMulVec k (star k) -
    (a : ℂ) • Matrix.single o o 1).PosSemidef

/-- The matrix with the real shifts `δ θ_j` at the pins. -/
def pinned (A : Matrix V V ℂ) (pos : ι → V) (δ : ℝ) (θ : ι → ℝ) : Matrix V V ℂ :=
  A + Matrix.diagonal fun v => ∑ j, if pos j = v then ((δ * θ j : ℝ) : ℂ) else 0

/-- `G`, the inverse with the shifts at the pins. -/
def pinG (A : Matrix V V ℂ) (pos : ι → V) (δ : ℝ) (θ : ι → ℝ) : Matrix V V ℂ :=
  (pinned A pos δ θ)⁻¹

/-- `Y = δ Jᵀ G J` (§47.2). -/
def pinY (A : Matrix V V ℂ) (pos : ι → V) (δ : ℝ) (θ : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (δ : ℂ) * pinG A pos δ θ (pos i) (pos j)

/-- `U = δ Jᵀ G b` (§47.2). -/
def pinU (A : Matrix V V ℂ) (pos : ι → V) (o : V) (δ : ℝ) (θ : ι → ℝ) (i : ι) : ℂ :=
  (δ : ℂ) * pinG A pos δ θ (pos i) o

/-- `g = δ G_oo` (§47.2). -/
def pinResp (A : Matrix V V ℂ) (pos : ι → V) (o : V) (δ : ℝ) (θ : ι → ℝ) : ℂ :=
  (δ : ℂ) * pinG A pos δ θ o o

/-- `t = 2i √a bᵀ G k` (§47). -/
def pinT (A : Matrix V V ℂ) (pos : ι → V) (o : V) (k : V → ℂ) (a δ : ℝ) (θ : ι → ℝ) : ℂ :=
  2 * Complex.I * (Real.sqrt a : ℂ) * ∑ v, pinG A pos δ θ o v * k v

/-- `M₀ = Y - U rᵀ`, `r = Jᵀ G k / (bᵀ G k)` (§47.3). -/
def pinM (A : Matrix V V ℂ) (pos : ι → V) (o : V) (k : V → ℂ) (δ : ℝ) (θ : ι → ℝ) :
    Matrix ι ι ℂ :=
  pinY A pos δ θ - vecMulVec (pinU A pos o δ θ) fun i =>
    (∑ v, pinG A pos δ θ (pos i) v * k v) / ∑ v, pinG A pos δ θ o v * k v

/-- The principal minor on a finite set of pins. -/
def minor (Y : Matrix ι ι ℂ) (I : Finset ι) : ℂ :=
  (Y.submatrix (Subtype.val : I → ι) Subtype.val).det

/-- `L^*`: the largest modulus of the principal minors inside `I`, including one (§47.3). -/
def minorMax (Y : Matrix ι ι ℂ) (I : Finset ι) : ℝ :=
  I.powerset.sup' ⟨∅, Finset.empty_mem_powerset I⟩ fun K => ‖minor Y K‖

/-! ### Algebra of the shifted matrix -/

omit [Fintype V] [DecidableEq ι] in
/-- Real shifts do not change the anti-Hermitian part. -/
private theorem minors_pinned_skew (A : Matrix V V ℂ) (pos : ι → V) (δ : ℝ) (θ : ι → ℝ) :
    (pinned A pos δ θ)ᴴ - pinned A pos δ θ = Aᴴ - A := by
  have hd : (Matrix.diagonal fun v => ∑ j, if pos j = v then ((δ * θ j : ℝ) : ℂ) else 0)ᴴ =
      Matrix.diagonal fun v => ∑ j, if pos j = v then ((δ * θ j : ℝ) : ℂ) else 0 := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext v
    simp only [Pi.star_apply, star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact Complex.conj_ofReal _
    · exact star_zero _
  rw [pinned, Matrix.conjTranspose_add, hd]
  abel

omit [Fintype V] [DecidableEq ι] in
/-- The shifted matrix is symmetric. -/
private theorem minors_pinned_symm {A : Matrix V V ℂ} (hA : Aᵀ = A) (pos : ι → V) (δ : ℝ)
    (θ : ι → ℝ) : (pinned A pos δ θ)ᵀ = pinned A pos δ θ := by
  rw [pinned, Matrix.transpose_add, hA, Matrix.diagonal_transpose]

omit [DecidableEq ι] in
/-- The inverse is symmetric. -/
private theorem minors_pinG_symm {A : Matrix V V ℂ} (hA : Aᵀ = A) (pos : ι → V) (δ : ℝ)
    (θ : ι → ℝ) (v w : V) : pinG A pos δ θ v w = pinG A pos δ θ w v := by
  have h : (pinG A pos δ θ)ᵀ = pinG A pos δ θ := by
    rw [pinG, Matrix.transpose_nonsing_inv, minors_pinned_symm hA]
  exact (congrFun (congrFun h w) v)

omit [DecidableEq ι] in
/-- The dissipation dominates the source and the absorption at the centre. -/
private theorem minors_im_bound {A : Matrix V V ℂ} {o : V} {k : V → ℂ} {a : ℝ}
    (h : IsPassive A o k a) (pos : ι → V) (δ : ℝ) (θ : ι → ℝ) :
    ‖∑ v, pinG A pos δ θ o v * k v‖ ^ 2 + a * ‖pinG A pos δ θ o o‖ ^ 2 ≤
      (pinG A pos δ θ o o).im := by
  by_cases hu : IsUnit (pinned A pos δ θ).det
  swap
  · simp [pinG, Matrix.nonsing_inv_apply_not_isUnit _ hu]
  have hG : pinG A pos δ θ * pinned A pos δ θ = 1 := Matrix.nonsing_inv_mul _ hu
  have hp := h.passive
  rw [← minors_pinned_skew A pos δ θ] at hp
  generalize pinG A pos δ θ = G at hG ⊢
  generalize pinned A pos δ θ = A' at hG hp
  have hp := hp.dotProduct_mulVec_nonneg (star (G o))
  have hrow : G o ᵥ* A' = Pi.single o 1 := by
    funext j
    have := congrFun (congrFun hG o) j
    rw [Matrix.mul_apply] at this
    rw [Matrix.vecMul, dotProduct, this, Matrix.one_apply, Pi.single_apply]
    simp [eq_comm]
  have h1 : G o ⬝ᵥ (A'ᴴ *ᵥ star (G o)) = G o o := by
    rw [Matrix.mulVec_conjTranspose, star_star, hrow]
    simp
  have h2 : G o ⬝ᵥ (A' *ᵥ star (G o)) = star (G o o) := by
    rw [Matrix.dotProduct_mulVec, hrow]
    simp
  have h3 : G o ⬝ᵥ (vecMulVec k (star k) *ᵥ star (G o)) =
      (G o ⬝ᵥ k) * star (G o ⬝ᵥ k) := by
    rw [Matrix.vecMulVec_mulVec, dotProduct_smul, star_dotProduct_star]
    simp
  have h4 : G o ⬝ᵥ (Matrix.single o o (1 : ℂ) *ᵥ star (G o)) = G o o * star (G o o) := by
    rw [Matrix.single_mulVec, one_mul]
    exact dotProduct_single _ _ _
  rw [star_star, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_sub, h1, h2, h3, h4] at hp
  have hre := (Complex.le_def.1 hp).1
  have e1 : (2 * Complex.I)⁻¹ • (G o o - star (G o o)) = (((G o o).im : ℝ) : ℂ) := by
    have : G o o - star (G o o) = (2 * Complex.I) * ((G o o).im : ℂ) := by
      have := Complex.sub_conj (G o o)
      rw [Complex.star_def, this]
      push_cast
      ring
    rw [this, smul_eq_mul, inv_mul_cancel_left₀ (by simp)]
  have e2 : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e1, e2, e2, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    Complex.ofReal_re, Complex.zero_re] at hre
  change ‖G o ⬝ᵥ k‖ ^ 2 + _ ≤ _
  linarith

/-- `|t| ≤ 1` and `Im G_oo ≥ a |G_oo|²` for a passive matrix, for every value of the shifts (§47).
-/
theorem pinT_le_one {A : Matrix V V ℂ} {o : V} {k : V → ℂ} {a : ℝ} (h : IsPassive A o k a)
    (pos : ι → V) (δ : ℝ) (θ : ι → ℝ) : ‖pinT A pos o k a δ θ‖ ≤ 1 ∧
      a * ‖pinG A pos δ θ o o‖ ^ 2 ≤ (pinG A pos δ θ o o).im := by
  have hb := minors_im_bound h pos δ θ
  have hy := Complex.abs_im_le_norm (pinG A pos δ θ o o)
  have ha := h.nonneg
  refine ⟨?_, by nlinarith [sq_nonneg ‖∑ v, pinG A pos δ θ o v * k v‖]⟩
  have ht : ‖pinT A pos o k a δ θ‖ ^ 2 = 4 * a * ‖∑ v, pinG A pos δ θ o v * k v‖ ^ 2 := by
    rw [pinT, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, mul_pow, mul_pow,
      mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg a), Real.sq_sqrt ha]
    norm_num
  generalize ‖∑ v, pinG A pos δ θ o v * k v‖ ^ 2 = s at *
  generalize (pinG A pos δ θ o o).im = y at *
  generalize ‖pinG A pos δ θ o o‖ = g at *
  have hyg : y ^ 2 ≤ g ^ 2 := by
    rw [← sq_abs y]
    gcongr
  have h1 : a * s ≤ a * (y - a * y ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ ha
    nlinarith [mul_le_mul_of_nonneg_left hyg ha]
  have : ‖pinT A pos o k a δ θ‖ ^ 2 ≤ 1 := by
    rw [ht]
    nlinarith [sq_nonneg (2 * a * y - 1)]
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 this

/-- The change of one pin, §47.3 [sub:incident-3]: with `D = 1 + v Y_ii ≠ 0` the response at the
shift `θ_i + v` is given by a rank-one formula. -/
theorem pin_update {A : Matrix V V ℂ} {o : V} {k : V → ℂ} {a : ℝ} (h : IsPassive A o k a)
    {pos : ι → V} (hpos : Function.Injective pos) (δ : ℝ) (θ : ι → ℝ) (i : ι) (v : ℝ)
    (hu : IsUnit (pinned A pos δ θ).det) (hD : 1 + (v : ℂ) * pinY A pos δ θ i i ≠ 0) :
    let θ' := Function.update θ i (θ i + v)
    let D := 1 + (v : ℂ) * pinY A pos δ θ i i
    IsUnit (pinned A pos δ θ').det ∧
      (∀ j l, pinY A pos δ θ' j l =
        pinY A pos δ θ j l - v * pinY A pos δ θ j i * pinY A pos δ θ i l / D) ∧
      (∀ j, pinU A pos o δ θ' j =
        pinU A pos o δ θ j - v * pinY A pos δ θ j i * pinU A pos o δ θ i / D) ∧
      pinResp A pos o δ θ' = pinResp A pos o δ θ - v * pinU A pos o δ θ i ^ 2 / D ∧
      (∑ v, pinG A pos δ θ o v * k v ≠ 0 →
        pinT A pos o k a δ θ' * D = pinT A pos o k a δ θ * (1 + v * pinM A pos o k δ θ i i)) := by
  intro θ' D
  have hD' : D ≠ 0 := hD
  have hDd : D = 1 + v * (δ * pinG A pos δ θ (pos i) (pos i)) := rfl
  clear_value D
  have hA' : pinned A pos δ θ' = pinned A pos δ θ +
      ((δ * v : ℝ) : ℂ) • Matrix.single (pos i) (pos i) 1 := by
    rw [pinned, pinned, add_assoc]
    congr 1
    ext x y
    by_cases hxy : x = y
    · subst hxy
      rw [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        Matrix.single_apply]
      by_cases hx : pos i = x
      · subst hx
        simp only [hpos.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true, θ',
          Function.update_self, and_self, smul_eq_mul, mul_one]
        push_cast
        ring
      · rw [ite_eq_right (fun h => hx h.1), smul_zero, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · subst hj
          simp [hx]
        · simp [θ', Function.update_of_ne hj]
    · rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ hxy,
        Matrix.smul_apply, Matrix.single_apply, ite_eq_right]
      · simp
      · rintro ⟨rfl, rfl⟩
        exact hxy rfl
  have hG : pinned A pos δ θ * pinG A pos δ θ = 1 := Matrix.mul_nonsing_inv _ hu
  have hsym := minors_pinG_symm h.symm pos δ θ
  set G := pinG A pos δ θ with hGdef
  set p := pos i with hp
  set c : ℂ := ((δ * v : ℝ) : ℂ) / D with hc
  have hcD : ((δ * v : ℝ) : ℂ) = c * D := by rw [hc, div_mul_cancel₀ _ hD']
  have hinv : pinned A pos δ θ' * (G - c • vecMulVec (fun x => G x p) (G p)) = 1 := by
    have hcol : pinned A pos δ θ *ᵥ (fun x => G x p) = Pi.single p 1 := by
      funext x
      have := congrFun (congrFun hG x) p
      rw [Matrix.mul_apply] at this
      rw [Matrix.mulVec, dotProduct, this, Matrix.one_apply, Pi.single_apply]
    rw [hA', Matrix.add_mul, Matrix.mul_sub, hG, Matrix.mul_smul, Matrix.mul_vecMulVec, hcol]
    ext x y
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.smul_mul, Matrix.smul_apply]
    by_cases hx : x = p
    · subst hx
      rw [Matrix.single_mul_apply_same, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.single_eq_same]
      simp only [smul_eq_mul]
      have : c * D = c + c * v * δ * G p p := by rw [hDd]; ring
      have h2 : ((δ * v : ℝ) : ℂ) = v * δ := by push_cast; ring
      linear_combination G p y * hcD + G p y * this - (c * G p p * G p y) * h2
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hx, Pi.single_eq_of_ne hx]
      simp
  have hG' : pinG A pos δ θ' = G - c • vecMulVec (fun x => G x p) (G p) :=
    Matrix.inv_eq_right_inv hinv
  have hent : ∀ x y, pinG A pos δ θ' x y = G x y - c * (G x p * G p y) := fun x y => by
    rw [hG', Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have hc' : c = δ * v / D := by rw [hc]; push_cast; ring
  refine ⟨Matrix.isUnit_det_of_right_inverse hinv, fun j l => ?_, fun j => ?_, ?_, fun hS => ?_⟩
  · simp only [pinY, Matrix.of_apply, hent, ← hGdef, ← hp, hc']
    ring
  · simp only [pinU, pinY, Matrix.of_apply, hent, ← hGdef, ← hp, hc']
    ring
  · simp only [pinResp, pinU, hent, ← hGdef, ← hp, hc']
    rw [hsym o p]
    ring
  · have hsum : ∑ x, pinG A pos δ θ' o x * k x =
        (∑ x, G o x * k x) - c * (G o p * ∑ x, G p x * k x) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hent]
      ring
    have hM : pinM A pos o k δ θ i i = δ * G p p -
        δ * G p o * ((∑ x, G p x * k x) / ∑ x, G o x * k x) := by
      simp only [pinM, pinY, pinU, Matrix.sub_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
        ← hGdef, ← hp]
    rw [pinT, pinT, hsum, hM, ← hGdef, hsym o p, hc']
    generalize ∑ x, G p x * k x = T at *
    generalize ∑ x, G o x * k x = S at *
    field_simp
    rw [hDd]
    ring

/-! ### Families of determinants that are affine in every shift -/

/-- A family of functions of the shifts indexed by finite sets of pins. The member at `K` does not
depend on the shifts in `K`; it is affine in every other shift `i`, and the coefficient is the
member at `insert i K`. -/
structure Minors_Family (T : Finset ι → (ι → ℝ) → ℂ) : Prop where
  /-- The members are continuous. -/
  cont : ∀ K, Continuous (T K)
  /-- The members are affine in the shifts outside the index. -/
  affine : ∀ K i, i ∉ K → ∀ (θ : ι → ℝ) (x : ℝ), T K (Function.update θ i x) =
    T K θ + ((x - θ i : ℝ) : ℂ) * T (insert i K) θ
  /-- The members do not depend on the shifts in the index. -/
  const : ∀ K i, i ∈ K → ∀ (θ : ι → ℝ) (x : ℝ), T K (Function.update θ i x) = T K θ

/-- The matrix `N` with the multiple `θ_j` of the row `R_v` added to the row `v = pos j`, where the
rows of the pins in `K` are replaced by the rows of `R`. -/
def minors_mat (N : Matrix V V ℂ) (R : V → V → ℂ) (pos : ι → V) (K : Finset ι) (θ : ι → ℝ) :
    Matrix V V ℂ :=
  Matrix.of fun v w => if v ∈ K.image pos then R v w else
    N v w + (∑ j, if pos j = v then (θ j : ℂ) else 0) * R v w

omit [Fintype V] in
/-- The sum over the pins at the position of the pin `i` has one term. -/
private theorem minors_sum_pos {pos : ι → V} (hpos : Function.Injective pos) (i : ι) (f : ι → ℂ) :
    (∑ j, if pos j = pos i then f j else 0) = f i := by
  simp [hpos.eq_iff]

/-- The determinants of the matrices `minors_mat` form a family that is affine in every shift. -/
private theorem minors_mat_family (N : Matrix V V ℂ) (R : V → V → ℂ) {pos : ι → V}
    (hpos : Function.Injective pos) :
    Minors_Family fun K θ => (minors_mat N R pos K θ).det := by
  refine ⟨fun K => ?_, fun K i hi θ x => ?_, fun K i hi θ x => ?_⟩
  · refine Continuous.matrix_det (continuous_matrix fun v w => ?_)
    simp only [minors_mat, Matrix.of_apply]
    split_ifs
    · fun_prop
    · refine continuous_const.add (Continuous.mul ?_ continuous_const)
      refine continuous_finsetSum _ fun j _ => ?_
      split_ifs <;> fun_prop
  · have hpi : pos i ∉ K.image pos := by simpa [hpos.eq_iff] using hi
    have h1 : minors_mat N R pos K (Function.update θ i x) =
        (minors_mat N R pos K θ).updateRow (pos i)
          (minors_mat N R pos K θ (pos i) + ((x - θ i : ℝ) : ℂ) • R (pos i)) := by
      ext v w
      by_cases hv : v = pos i
      · subst hv
        simp only [Matrix.updateRow_self, minors_mat, Matrix.of_apply, hpi, ite_false, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, minors_sum_pos hpos, Function.update_self]
        push_cast
        ring
      · rw [Matrix.updateRow_ne hv]
        simp only [minors_mat, Matrix.of_apply]
        have : (∑ j, if pos j = v then ((Function.update θ i x j : ℝ) : ℂ) else 0) =
            ∑ j, if pos j = v then (θ j : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = i
          · subst hj
            simp [Ne.symm hv]
          · rw [Function.update_of_ne hj]
        rw [this]
    have h2 : minors_mat N R pos (insert i K) θ =
        (minors_mat N R pos K θ).updateRow (pos i) (R (pos i)) := by
      ext v w
      by_cases hv : v = pos i
      · subst hv
        simp [minors_mat]
      · rw [Matrix.updateRow_ne hv]
        simp [minors_mat, hv]
    simp only [h1, h2]
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  · have : minors_mat N R pos K (Function.update θ i x) = minors_mat N R pos K θ := by
      ext v w
      simp only [minors_mat, Matrix.of_apply]
      by_cases hv : v ∈ K.image pos
      · simp only [hv, ite_true]
      · simp only [hv, ite_false]
        congr 2
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · subst hj
          have : pos j ≠ v := fun h => hv (h ▸ Finset.mem_image_of_mem pos hi)
          simp [this]
        · rw [Function.update_of_ne hj]
    simp only [this]

/-- The quotient of two members of the family is a minor on the pins. -/
private theorem minors_mat_ratio (N : Matrix V V ℂ) (R : V → V → ℂ) {pos : ι → V}
    (hpos : Function.Injective pos) (θ : ι → ℝ) (X : ι → V → ℂ)
    (hX : ∀ i, X i ᵥ* minors_mat N R pos ∅ θ = R (pos i)) (K : Finset ι) :
    (minors_mat N R pos K θ).det = (minors_mat N R pos ∅ θ).det *
      (Matrix.of fun i j : K => X i (pos j)).det := by
  set Z : Matrix V V ℂ := Matrix.of fun v w =>
    if v ∈ K.image pos then ∑ i ∈ K, if pos i = v then X i w else 0 else (1 : Matrix V V ℂ) v w
    with hZ
  have hZi : ∀ i ∈ K, Z (pos i) = X i := fun i hi => by
    funext w
    simp only [hZ, Matrix.of_apply, Finset.mem_image_of_mem pos hi, ite_true, hpos.eq_iff]
    rw [Finset.sum_ite_eq' K i, ite_eq_left hi]
  have hZn : ∀ v ∉ K.image pos, Z v = (1 : Matrix V V ℂ) v := fun v hv => by
    funext w
    simp only [hZ, Matrix.of_apply, hv, ite_false]
  have hmul : Z * minors_mat N R pos ∅ θ = minors_mat N R pos K θ := by
    ext v w
    by_cases hv : v ∈ K.image pos
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      have := congrFun (hX i) w
      rw [Matrix.mul_apply, hZi i hi]
      rw [Matrix.vecMul, dotProduct] at this
      rw [this]
      simp only [minors_mat, Matrix.of_apply, hv, ite_true]
    · rw [Matrix.mul_apply, hZn v hv, ← Matrix.mul_apply, Matrix.one_mul]
      simp only [minors_mat, Matrix.of_apply, hv, ite_false, Finset.image_empty,
        Finset.notMem_empty]
  have hdet : Z.det = (Matrix.of fun i j : K => X i (pos j)).det := by
    rw [Matrix.twoBlockTriangular_det Z (fun v => v ∈ K.image pos)]
    · have h1 : (Z.toSquareBlockProp fun v => ¬ v ∈ K.image pos) = 1 := by
        ext v w
        rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, hZn _ v.2, Matrix.one_apply,
          Matrix.one_apply]
        simp [Subtype.ext_iff]
      rw [h1, Matrix.det_one, mul_one]
      let e : K ≃ {v // v ∈ K.image pos} := Equiv.ofBijective
        (fun i => ⟨pos i, Finset.mem_image_of_mem pos i.2⟩)
        ⟨fun i j h => Subtype.ext (hpos (congrArg Subtype.val h)), fun v => by
          obtain ⟨i, hi, h⟩ := Finset.mem_image.1 v.2
          exact ⟨⟨i, hi⟩, Subtype.ext h⟩⟩
      have h2 := (Matrix.det_submatrix_equiv_self e
        (Z.toSquareBlockProp fun v => v ∈ K.image pos)).symm
      have h3 : (Z.toSquareBlockProp fun v => v ∈ K.image pos).submatrix e e =
          Matrix.of fun i j : K => X i (pos j) := by
        ext i j
        change Z (pos i) (pos j) = X i (pos j)
        rw [hZi i i.2]
      rw [h3] at h2
      convert h2
    · intro v hv w hw
      rw [hZn v hv, Matrix.one_apply_ne]
      rintro rfl
      exact hv hw
  rw [← hmul, Matrix.det_mul, hdet, mul_comm]

/-- The determinants for the response: at the empty set, the determinant of the shifted matrix. -/
def minors_P (A : Matrix V V ℂ) (pos : ι → V) (δ : ℝ) (K : Finset ι) (θ : ι → ℝ) : ℂ :=
  (minors_mat A (fun v w => if v = w then (δ : ℂ) else 0) pos K θ).det

/-- The determinants for the transmission: at the empty set, the determinant of the shifted matrix
with the column of the centre replaced by the source. -/
def minors_Q (A : Matrix V V ℂ) (pos : ι → V) (o : V) (k : V → ℂ) (δ : ℝ) (K : Finset ι)
    (θ : ι → ℝ) : ℂ :=
  (minors_mat (A.updateCol o k)
    (fun v w => if w = o then 0 else if v = w then (δ : ℂ) else 0) pos K θ).det

omit [Fintype V] [DecidableEq ι] in
/-- The matrix of the response family at the empty set. -/
private theorem minors_mat_pinned (A : Matrix V V ℂ) (pos : ι → V) (δ : ℝ) (θ : ι → ℝ) :
    minors_mat A (fun v w => if v = w then (δ : ℂ) else 0) pos ∅ θ = pinned A pos δ θ := by
  ext v w
  simp only [minors_mat, Matrix.of_apply, Finset.image_empty, Finset.notMem_empty, ite_false,
    pinned, Matrix.add_apply]
  by_cases h : v = w
  · subst h
    rw [ite_eq_left rfl, Matrix.diagonal_apply_eq, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · push_cast
      ring
    · ring
  · rw [ite_eq_right h, Matrix.diagonal_apply_ne _ h, mul_zero]

omit [Fintype V] [DecidableEq ι] in
/-- The matrix of the transmission family at the empty set. -/
private theorem minors_mat_source (A : Matrix V V ℂ) (pos : ι → V) (o : V) (k : V → ℂ) (δ : ℝ)
    (θ : ι → ℝ) :
    minors_mat (A.updateCol o k) (fun v w => if w = o then 0 else if v = w then (δ : ℂ) else 0)
      pos ∅ θ = (pinned A pos δ θ).updateCol o k := by
  ext v w
  rw [← minors_mat_pinned]
  simp only [minors_mat, Matrix.of_apply, Finset.image_empty, Finset.notMem_empty, ite_false,
    Matrix.updateCol_apply]
  by_cases h : w = o
  · simp [h]
  · simp [h]

/-- The members of the response family are the principal minors of `Y`. -/
private theorem minors_P_eq (A : Matrix V V ℂ) {pos : ι → V} (hpos : Function.Injective pos)
    (δ : ℝ) (θ : ι → ℝ) (hu : IsUnit (pinned A pos δ θ).det) (K : Finset ι) :
    minors_P A pos δ K θ = minors_P A pos δ ∅ θ * minor (pinY A pos δ θ) K := by
  refine minors_mat_ratio A _ hpos θ (fun i => (δ : ℂ) • pinG A pos δ θ (pos i)) (fun i => ?_) K
  rw [minors_mat_pinned, Matrix.smul_vecMul]
  funext w
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ hu) (pos i)) w
  rw [Matrix.mul_apply] at h
  rw [Pi.smul_apply, Matrix.vecMul, dotProduct, pinG, h, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

omit [DecidableEq ι] in
/-- The transmission is the quotient of the two determinants, also at a singular matrix. -/
private theorem minors_T_eq (A : Matrix V V ℂ) (pos : ι → V) (o : V) (k : V → ℂ) (δ : ℝ)
    (θ : ι → ℝ) : ∑ v, pinG A pos δ θ o v * k v =
      minors_Q A pos o k δ ∅ θ / minors_P A pos δ ∅ θ := by
  rw [minors_Q, minors_P, minors_mat_source, minors_mat_pinned, ← Matrix.cramer_apply,
    Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct, pinG, Matrix.inv_def,
    Ring.inverse_eq_inv', div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- The members of the transmission family are the principal minors of `M₀`. -/
private theorem minors_Q_eq {A : Matrix V V ℂ} (hA : Aᵀ = A) {pos : ι → V}
    (hpos : Function.Injective pos) (o : V) (k : V → ℂ) (δ : ℝ) (θ : ι → ℝ)
    (hu : IsUnit (pinned A pos δ θ).det) (hS : ∑ v, pinG A pos δ θ o v * k v ≠ 0) (K : Finset ι) :
    minors_Q A pos o k δ K θ = minors_Q A pos o k δ ∅ θ * minor (pinM A pos o k δ θ) K := by
  have hsym := minors_pinG_symm hA pos δ θ
  have hG : pinG A pos δ θ * pinned A pos δ θ = 1 := Matrix.nonsing_inv_mul _ hu
  have hent : ∀ v w, ∑ x, pinG A pos δ θ v x * pinned A pos δ θ x w =
      if v = w then 1 else 0 := fun v w => by
    rw [← Matrix.mul_apply, hG, Matrix.one_apply]
  have key := minors_mat_ratio (A.updateCol o k)
    (fun v w => if w = o then 0 else if v = w then (δ : ℂ) else 0) hpos θ
    (fun i v => (δ : ℂ) * (pinG A pos δ θ (pos i) v -
      (∑ x, pinG A pos δ θ (pos i) x * k x) / (∑ x, pinG A pos δ θ o x * k x) *
        pinG A pos δ θ o v)) (fun i => ?_) K
  · rw [minors_Q, key]
    congr 1
    rw [minor, ← Matrix.det_transpose]
    congr 1
    ext j l
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply, pinM, pinY, pinU,
      Matrix.sub_apply, Matrix.vecMulVec_apply]
    rw [hsym (pos l) (pos j), hsym o (pos j)]
    ring
  · rw [minors_mat_source]
    funext w
    have hexp : ∀ f : V → ℂ, ∑ x, (δ : ℂ) * (pinG A pos δ θ (pos i) x -
        (∑ x, pinG A pos δ θ (pos i) x * k x) / (∑ x, pinG A pos δ θ o x * k x) *
          pinG A pos δ θ o x) * f x = δ * ((∑ x, pinG A pos δ θ (pos i) x * f x) -
        (∑ x, pinG A pos δ θ (pos i) x * k x) / (∑ x, pinG A pos δ θ o x * k x) *
          ∑ x, pinG A pos δ θ o x * f x) := fun f => by
      rw [Finset.mul_sum _ _ (_ / _), ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [Matrix.vecMul, dotProduct, hexp]
    by_cases hw : w = o
    · subst hw
      simp only [Matrix.updateCol_self, ite_true]
      rw [div_mul_cancel₀ _ hS, sub_self, mul_zero]
    · simp only [Matrix.updateCol_ne hw, hent, hw, Ne.symm hw, ite_false, mul_zero, sub_zero]
      split_ifs <;> simp

/-! ### One coordinate of the cube -/

/-- The uniform law on `[-1, 1]` is a probability law. -/
private theorem minors_jitter_prob : IsProbabilityMeasure jitter := ⟨by
  rw [jitter, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

attribute [local instance] minors_jitter_prob

/-- The integral of the squared modulus of an affine function over an interval. -/
private theorem minors_quad (α β : ℂ) (x₀ : ℝ) {p q : ℝ} (hpq : p ≤ q) :
    ∫⁻ x in Set.Icc p q, ‖α + ((x - x₀ : ℝ) : ℂ) * β‖ₑ ^ 2 = ENNReal.ofReal
      ((‖α‖ ^ 2 * (q - x₀) + (α * star β).re * (q - x₀) ^ 2 + ‖β‖ ^ 2 * (q - x₀) ^ 3 / 3) -
        (‖α‖ ^ 2 * (p - x₀) + (α * star β).re * (p - x₀) ^ 2 + ‖β‖ ^ 2 * (p - x₀) ^ 3 / 3)) := by
  have hsq : ∀ x : ℝ, ‖α + ((x - x₀ : ℝ) : ℂ) * β‖ ^ 2 =
      ‖α‖ ^ 2 + 2 * (α * star β).re * (x - x₀) + ‖β‖ ^ 2 * (x - x₀) ^ 2 := fun x => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hcont : Continuous fun x : ℝ => ‖α + ((x - x₀ : ℝ) : ℂ) * β‖ ^ 2 := by fun_prop
  have h1 : ∀ x : ℝ, ‖α + ((x - x₀ : ℝ) : ℂ) * β‖ₑ ^ 2 =
      ENNReal.ofReal (‖α + ((x - x₀ : ℝ) : ℂ) * β‖ ^ 2) := fun x => by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc)
    (Filter.Eventually.of_forall fun x => by positivity), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hpq]
  congr 1
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => ‖α‖ ^ 2 * (x - x₀) + (α * star β).re * (x - x₀) ^ 2 +
      ‖β‖ ^ 2 * (x - x₀) ^ 3 / 3) (fun x _ => ?_) (hcont.intervalIntegrable _ _)
  rw [hsq]
  have h := (hasDerivAt_id x).sub_const x₀
  have h2 := ((h.const_mul (‖α‖ ^ 2)).add ((h.pow 2).const_mul (α * star β).re)).add
    (((h.pow 3).const_mul (‖β‖ ^ 2)).div_const 3)
  refine h2.congr_deriv ?_
  simp only [id]
  push_cast
  ring

/-- The second moment of an affine function on `[-1, 1]` controls its coefficient. -/
private theorem minors_second (q ρ : ℂ) (x₀ : ℝ) :
    ‖q‖ₑ ^ 2 ≤ 3 * ∫⁻ x, ‖ρ + ((x - x₀ : ℝ) : ℂ) * q‖ₑ ^ 2 ∂jitter := by
  have h0 : ∀ x : ℝ, ρ + ((x - x₀ : ℝ) : ℂ) * q = (ρ - x₀ * q) + ((x - 0 : ℝ) : ℂ) * q :=
    fun x => by push_cast; ring
  simp_rw [h0]
  rw [jitter, lintegral_smul_measure, minors_quad _ _ _ (by norm_num), smul_eq_mul,
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by rw [ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg ‖ρ - x₀ * q‖]

/-- The supremum of an affine function on a small interval is controlled by the integral of its
square on each half. -/
private theorem minors_sup (α β : ℂ) (x₀ : ℝ) {h p : ℝ} (hh : 0 < h) (hp : p = x₀ ∨ p = x₀ - h) :
    ENNReal.ofReal ((‖α‖ + h * ‖β‖) ^ 2 * h / 28) ≤
      ∫⁻ x in Set.Icc p (p + h), ‖α + ((x - x₀ : ℝ) : ℂ) * β‖ₑ ^ 2 := by
  rw [minors_quad _ _ _ (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb : |(α * star β).re| ≤ ‖α‖ * ‖β‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_star]
  have hb' := abs_le.1 hb
  have key : ∀ b : ℝ, -(‖α‖ * ‖β‖) ≤ b →
      (‖α‖ + h * ‖β‖) ^ 2 / 28 ≤ ‖α‖ ^ 2 + b * h + ‖β‖ ^ 2 * h ^ 2 / 3 := fun b hb => by
    have : -(‖α‖ * ‖β‖) * h ≤ b * h := mul_le_mul_of_nonneg_right hb hh.le
    nlinarith [sq_nonneg (9 * ‖α‖ - 5 * (h * ‖β‖))]
  rcases hp with rfl | rfl
  · have := mul_le_mul_of_nonneg_right (key _ hb'.1) hh.le
    calc _ = (‖α‖ + h * ‖β‖) ^ 2 / 28 * h := by ring
      _ ≤ _ := this
      _ = _ := by ring
  · have := mul_le_mul_of_nonneg_right (key (-(α * star β).re) (by linarith [hb'.2])) hh.le
    calc _ = (‖α‖ + h * ‖β‖) ^ 2 / 28 * h := by ring
      _ ≤ _ := this
      _ = _ := by ring

/-- The moment of order `-(1 - 1/B)` of the modulus on `[-1, 1]`. -/
private theorem minors_abs_moment {B : ℝ} (hB : 1 < B) :
    ∫⁻ u in Set.Icc (-1 : ℝ) 1, ‖u‖ₑ ^ (-(1 - 1 / B)) = ENNReal.ofReal (2 * B) := by
  have hB0 : 0 < B := by linarith
  have hpos : ∫⁻ u in Set.Ioc (0 : ℝ) 1, ‖u‖ₑ ^ (-(1 - 1 / B)) = ENNReal.ofReal B := by
    have h1 : ∫⁻ u in Set.Ioc (0 : ℝ) 1, ‖u‖ₑ ^ (-(1 - 1 / B)) =
        ∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (u ^ (-(1 - 1 / B))) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      rw [← ofReal_norm, Real.norm_of_nonneg hu.1.le, ENNReal.ofReal_rpow_of_pos hu.1]
    have hlt : -1 < -(1 - 1 / B) := by
      have : 0 < 1 / B := by positivity
      linarith
    have hint := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hlt
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hint)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun u hu =>
        Real.rpow_nonneg hu.1.le _)), ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl hlt)]
    congr 1
    have h2 : -(1 - 1 / B) + 1 = 1 / B := by ring
    rw [h2, Real.one_rpow, Real.zero_rpow (by positivity)]
    field_simp
    ring
  have hneg : ∫⁻ u in Set.Ico (-1 : ℝ) 0, ‖u‖ₑ ^ (-(1 - 1 / B)) = ENNReal.ofReal B := by
    rw [← hpos]
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc
      (f := fun u : ℝ => ‖u‖ₑ ^ (-(1 - 1 / B))) (by fun_prop)
    rw [← this]
    simp
  have hset : Set.Icc (-1 : ℝ) 1 = Set.Ico (-1) 0 ∪ ({0} ∪ Set.Ioc 0 1) := by
    rw [Set.singleton_union, Set.insert_left_Ioc zero_le_one,
      Set.Ico_union_Icc_eq_Icc (by norm_num) zero_le_one]
  refine le_antisymm ?_ ?_
  · rw [hset]
    refine (lintegral_union_le _ _ _).trans ?_
    refine (add_le_add le_rfl (lintegral_union_le _ _ _)).trans ?_
    rw [hneg, hpos, two_mul, ENNReal.ofReal_add hB0.le hB0.le]
    simp
  · rw [two_mul, ENNReal.ofReal_add hB0.le hB0.le]
    nth_rw 1 [← hneg]
    rw [← hpos, ← lintegral_union measurableSet_Ioc]
    · refine lintegral_mono_set (Set.union_subset ?_ ?_)
      · exact fun x hx => ⟨hx.1, hx.2.le.trans zero_le_one⟩
      · exact fun x hx => ⟨by linarith [hx.1], hx.2⟩
    · exact Set.disjoint_left.2 fun x hx hy => absurd hx.2 (not_lt.2 hy.1.le)

/-- The moment of order `-(1 - 1/B)` of an affine function on `[-1, 1]`. -/
private theorem minors_neg_moment {B : ℝ} (hB : 2 ≤ B) (q ρ : ℂ) (x₀ : ℝ) :
    ∫⁻ x, ‖ρ + ((x - x₀ : ℝ) : ℂ) * q‖ₑ ^ (-(1 - 1 / B)) ∂jitter ≤
      ENNReal.ofReal (2 * B) * ‖q‖ₑ ^ (-(1 - 1 / B)) := by
  have hs : 0 < 1 - 1 / B := by
    have : 1 / B ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hB
    linarith
  by_cases hq : q = 0
  · subst hq
    rw [eNorm_zero, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top]
    · exact le_top
    · simpa using by linarith
  set s := 1 - 1 / B with hsdef
  set w : ℝ := x₀ - (ρ / q).re with hw
  have hpt : ∀ x : ℝ, ‖ρ + ((x - x₀ : ℝ) : ℂ) * q‖ₑ ^ (-s) ≤
      ‖q‖ₑ ^ (-s) * (1 + (Set.Icc (-1 : ℝ) 1).indicator (fun u => ‖u‖ₑ ^ (-s)) (x - w)) := by
    intro x
    have h1 : ‖q‖ₑ * ‖x - w‖ₑ ≤ ‖ρ + ((x - x₀ : ℝ) : ℂ) * q‖ₑ := by
      have : ρ + ((x - x₀ : ℝ) : ℂ) * q = q * (ρ / q + ((x - x₀ : ℝ) : ℂ)) := by
        field_simp
      rw [this, eNorm_mul]
      refine mul_le_mul_right ?_ _
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
      rw [Complex.add_re, Complex.ofReal_re, hw, Real.norm_eq_abs]
      congr 1
      ring
    have h2 : ‖ρ + ((x - x₀ : ℝ) : ℂ) * q‖ₑ ^ (-s) ≤ ‖q‖ₑ ^ (-s) * ‖x - w‖ₑ ^ (-s) := by
      rw [← ENNReal.mul_rpow_of_ne_top eNorm_ne_top eNorm_ne_top, ENNReal.rpow_neg,
        ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h1 hs.le)
    refine h2.trans (mul_le_mul_right ?_ _)
    by_cases hx : x - w ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      exact le_add_self
    · rw [Set.indicator_of_notMem hx, add_zero, ENNReal.rpow_neg]
      refine ENNReal.inv_le_one.2 (ENNReal.one_le_rpow ?_ hs)
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.one_le_ofReal]
      by_contra hcon
      exact hx (abs_le.1 (not_le.1 hcon).le)
  have hmeas : Measurable fun x : ℝ =>
      (Set.Icc (-1 : ℝ) 1).indicator (fun u => ‖u‖ₑ ^ (-s)) (x - w) :=
    (Measurable.indicator (by fun_prop) measurableSet_Icc).comp (by fun_prop)
  have hqtop : ‖q‖ₑ ^ (-s) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (by simpa using hq) eNorm_ne_top
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ hqtop, mul_comm]
  refine mul_le_mul_left ?_ _
  rw [lintegral_add_left measurable_const, lintegral_one, measure_univ, jitter,
    lintegral_smul_measure, smul_eq_mul]
  have h3 : ∫⁻ x in Set.Icc (-1 : ℝ) 1,
      (Set.Icc (-1 : ℝ) 1).indicator (fun u => ‖u‖ₑ ^ (-s)) (x - w) ≤ ENNReal.ofReal (2 * B) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_sub_right_eq_self (fun u : ℝ =>
      (Set.Icc (-1 : ℝ) 1).indicator (fun u => ‖u‖ₑ ^ (-s)) u) w,
      lintegral_indicator measurableSet_Icc, minors_abs_moment (by linarith)]
  refine (add_le_add le_rfl (mul_le_mul_right h3 _)).trans ?_
  rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by norm_num) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Integration over several coordinates -/

omit [Fintype ι] in
/-- A constant factor in front of a partial integral. -/
private theorem minors_lmarginal_const_mul (S : Finset ι) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (f : (ι → ℝ) → ℝ≥0∞) (θ : ι → ℝ) :
    lmarginal (fun _ => jitter) S (fun θ' => c * f θ') θ =
      c * lmarginal (fun _ => jitter) S f θ := by
  rw [lmarginal, lmarginal, lintegral_const_mul' _ _ hc]

omit [Fintype ι] in
/-- The partial integral of a constant. -/
private theorem minors_lmarginal_const (S : Finset ι) (c : ℝ≥0∞) (θ : ι → ℝ) :
    lmarginal (fun _ => jitter) S (fun _ => c) θ = c := by
  rw [lmarginal, lintegral_const, measure_univ, mul_one]

/-- The negative moment of a member of the family over several coordinates. -/
private theorem minors_fam_moment {T : Finset ι → (ι → ℝ) → ℂ} (hT : Minors_Family T) {B : ℝ}
    (hB : 2 ≤ B) (S : Finset ι) : ∀ K, Disjoint K S → ∀ θ : ι → ℝ,
      lmarginal (fun _ => jitter) S (fun θ' => ‖T K θ'‖ₑ ^ (-(1 - 1 / B))) θ ≤
        ENNReal.ofReal (2 * B) ^ S.card * ‖T (K ∪ S) θ‖ₑ ^ (-(1 - 1 / B)) := by
  induction S using Finset.induction_on with
  | empty => intro K _ θ; simp
  | insert i S hi ih =>
    intro K hK θ
    rw [Finset.disjoint_insert_right] at hK
    have hm : Measurable fun θ' => ‖T K θ'‖ₑ ^ (-(1 - 1 / B)) :=
      (hT.cont K).measurable.eNorm.pow_const _
    rw [lmarginal_insert' _ hm hi]
    have h1 : (fun θ' : ι → ℝ => ∫⁻ x, ‖T K (Function.update θ' i x)‖ₑ ^ (-(1 - 1 / B)) ∂jitter) ≤
        fun θ' => ENNReal.ofReal (2 * B) * ‖T (insert i K) θ'‖ₑ ^ (-(1 - 1 / B)) := fun θ' => by
      simp only [hT.affine K i hK.1 θ']
      exact minors_neg_moment hB _ _ _
    refine (lmarginal_mono h1 θ).trans ?_
    rw [minors_lmarginal_const_mul _ ENNReal.ofReal_ne_top, Finset.card_insert_of_notMem hi,
      pow_succ', mul_assoc]
    refine mul_le_mul_right ?_ _
    have := ih (insert i K) (Finset.disjoint_insert_left.2 ⟨hi, hK.2⟩) θ
    rwa [Finset.insert_union, ← Finset.union_insert] at this

/-- The second moment of a member of the family over several coordinates. -/
private theorem minors_fam_second {T : Finset ι → (ι → ℝ) → ℂ} (hT : Minors_Family T)
    (S : Finset ι) : ∀ K, Disjoint K S → ∀ θ : ι → ℝ, ‖T (K ∪ S) θ‖ₑ ^ 2 ≤
      3 ^ S.card * lmarginal (fun _ => jitter) S (fun θ' => ‖T K θ'‖ₑ ^ 2) θ := by
  induction S using Finset.induction_on with
  | empty => intro K _ θ; simp
  | insert i S hi ih =>
    intro K hK θ
    rw [Finset.disjoint_insert_right] at hK
    have hm : Measurable fun θ' => ‖T K θ'‖ₑ ^ 2 := (hT.cont K).measurable.eNorm.pow_const _
    rw [lmarginal_insert' _ hm hi]
    have h1 : (fun θ' => ‖T (insert i K) θ'‖ₑ ^ 2) ≤
        fun θ' : ι → ℝ => 3 * ∫⁻ x, ‖T K (Function.update θ' i x)‖ₑ ^ 2 ∂jitter := fun θ' => by
      simp only [hT.affine K i hK.1 θ']
      exact minors_second _ _ _
    have := ih (insert i K) (Finset.disjoint_insert_left.2 ⟨hi, hK.2⟩) θ
    rw [Finset.insert_union, ← Finset.union_insert] at this
    refine this.trans ?_
    rw [Finset.card_insert_of_notMem hi, pow_succ, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← minors_lmarginal_const_mul _ (by norm_num)]
    exact lmarginal_mono h1 θ

/-- A member of the family that is not zero at one point is not zero almost everywhere. -/
private theorem minors_fam_ae {T : Finset ι → (ι → ℝ) → ℂ} (hT : Minors_Family T) (S : Finset ι)
    (K : Finset ι) : Disjoint K S → ∀ θ : ι → ℝ, T K θ ≠ 0 →
      lmarginal (fun _ => jitter) S ({θ' | T K θ' = 0}.indicator 1) θ = 0 := by
  have hm : Measurable ({θ' | T K θ' = 0}.indicator (1 : (ι → ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_eq_fun (hT.cont K).measurable measurable_const)
  induction S using Finset.induction_on with
  | empty => intro _ θ h; simp [h]
  | insert i S hi ih =>
    intro hK θ h
    rw [Finset.disjoint_insert_right] at hK
    rw [lmarginal_insert _ hm hi]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have hsub : {x : ℝ | T K (Function.update θ i x) = 0}.Subsingleton := by
      intro x hx y hy
      simp only [Set.mem_ofPred_eq, hT.affine K i hK.1 θ] at hx hy
      have hq : T (insert i K) θ ≠ 0 := fun h0 => h (by simpa [h0] using hx)
      have : ((x - θ i : ℝ) : ℂ) = ((y - θ i : ℝ) : ℂ) :=
        mul_right_cancel₀ hq (by linear_combination hx - hy)
      have := Complex.ofReal_injective this
      linarith
    have hnull : jitter {x : ℝ | T K (Function.update θ i x) = 0} = 0 := by
      rw [jitter, smul_apply]
      rw [Measure.restrict_apply₀' measurableSet_Icc.nullMeasurableSet,
        (hsub.anti Set.inter_subset_left).measure_zero]
      simp
    filter_upwards [compl_mem_ae_iff.2 hnull] with x hx
    exact ih hK.2 _ hx

omit [Fintype ι] in
/-- A member of the family after a change of several shifts by at most `2`. -/
private theorem minors_fam_bound {T : Finset ι → (ι → ℝ) → ℂ} (hT : Minors_Family T) (θ : ι → ℝ)
    {M : ℝ} (S : Finset ι) : ∀ K, Disjoint K S → (∀ J ⊆ K ∪ S, ‖T J θ‖ ≤ M) → ∀ θ' : ι → ℝ,
      (∀ j ∉ S, θ' j = θ j) → (∀ j ∈ S, |θ' j - θ j| ≤ 2) → ‖T K θ'‖ ≤ 3 ^ S.card * M := by
  induction S using Finset.induction_on with
  | empty =>
    intro K _ hM θ' h1 _
    have : θ' = θ := funext fun j => h1 j (Finset.notMem_empty j)
    simpa [this] using hM K (by simp)
  | insert i S hi ih =>
    intro K hK hM θ' h1 h2
    rw [Finset.disjoint_insert_right] at hK
    set θ'' := Function.update θ' i (θ i) with hθ''
    have e : θ' = Function.update θ'' i (θ' i) := by simp [hθ'']
    have h1' : ∀ j ∉ S, θ'' j = θ j := fun j hj => by
      by_cases hji : j = i
      · subst hji; simp [hθ'']
      · rw [hθ'', Function.update_of_ne hji]
        exact h1 j (by simp [hji, hj])
    have h2' : ∀ j ∈ S, |θ'' j - θ j| ≤ 2 := fun j hj => by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [hθ'', Function.update_of_ne hji]
      exact h2 j (Finset.mem_insert_of_mem hj)
    have a1 := ih K hK.2 (fun J hJ => hM J (hJ.trans
      (Finset.union_subset_union_right (Finset.subset_insert i S)))) θ'' h1' h2'
    have a2 := ih (insert i K) (Finset.disjoint_insert_left.2 ⟨hi, hK.2⟩) (fun J hJ => hM J (by
      rwa [Finset.insert_union, ← Finset.union_insert] at hJ)) θ'' h1' h2'
    have hv := h2 i (Finset.mem_insert_self i S)
    rw [e, hT.affine K i hK.1, Finset.card_insert_of_notMem hi, pow_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, h1' i hi]
    have := mul_le_mul hv a2 (norm_nonneg _) zero_le_two
    linarith

omit [Fintype ι] in
/-- A member of the family does not depend on the shifts in its index. -/
private theorem minors_fam_const {T : Finset ι → (ι → ℝ) → ℂ} (hT : Minors_Family T)
    {K : Finset ι} (S : Finset ι) (hS : S ⊆ K) : ∀ θ θ' : ι → ℝ, (∀ j ∉ S, θ' j = θ j) →
      T K θ' = T K θ := by
  induction S using Finset.induction_on with
  | empty => intro θ θ' h; rw [show θ' = θ from funext fun j => h j (Finset.notMem_empty j)]
  | insert i S _ ih =>
    intro θ θ' h
    rw [← hT.const K i (hS (Finset.mem_insert_self i S)) θ' (θ i)]
    refine ih ((Finset.subset_insert i S).trans hS) θ _ fun j hj => ?_
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji]
      exact h j (by simp [hji, hj])

omit [Fintype ι] in
/-- The largest principal minor is one of the principal minors. -/
private theorem minors_max_mem (Y : Matrix ι ι ℂ) (I : Finset ι) :
    ∃ K ⊆ I, minorMax Y I = ‖minor Y K‖ := by
  obtain ⟨K, hK, h⟩ := Finset.exists_mem_eq_sup' (s := I.powerset)
    ⟨∅, Finset.empty_mem_powerset I⟩ fun K => ‖minor Y K‖
  exact ⟨K, Finset.mem_powerset.1 hK, h⟩

omit [Fintype ι] in
/-- Every principal minor is at most the largest one. -/
private theorem minors_le_max (Y : Matrix ι ι ℂ) {I K : Finset ι} (hK : K ⊆ I) :
    ‖minor Y K‖ ≤ minorMax Y I :=
  Finset.le_sup' (fun K => ‖minor Y K‖) (Finset.mem_powerset.2 hK)

omit [Fintype ι] in
/-- The empty principal minor is one. -/
private theorem minors_empty (Y : Matrix ι ι ℂ) : minor Y ∅ = 1 := by
  rw [minor, Matrix.det_isEmpty]

omit [Fintype ι] in
/-- The largest principal minor is at least one. -/
private theorem minors_one_le_max (Y : Matrix ι ι ℂ) (I : Finset ι) : 1 ≤ minorMax Y I := by
  have := minors_le_max Y (Finset.empty_subset I)
  rwa [minors_empty, norm_one] at this

/-- The response family is affine in every shift. -/
private theorem minors_P_family (A : Matrix V V ℂ) {pos : ι → V} (hpos : Function.Injective pos)
    (δ : ℝ) : Minors_Family (minors_P A pos δ) :=
  minors_mat_family _ _ hpos

/-- The transmission family is affine in every shift. -/
private theorem minors_Q_family (A : Matrix V V ℂ) {pos : ι → V} (hpos : Function.Injective pos)
    (o : V) (k : V → ℂ) (δ : ℝ) : Minors_Family (minors_Q A pos o k δ) :=
  minors_mat_family _ _ hpos

omit [DecidableEq ι] in
/-- The determinant of the shifted matrix. -/
private theorem minors_P_empty (A : Matrix V V ℂ) (pos : ι → V) (δ : ℝ) (θ : ι → ℝ) :
    minors_P A pos δ ∅ θ = (pinned A pos δ θ).det := by
  rw [minors_P, minors_mat_pinned]

/-- The moment of the largest principal minor over the coordinates in `I`. -/
private theorem minors_moment_aux (A : Matrix V V ℂ) {pos : ι → V} (δ : ℝ) {B : ℝ}
    (hpos : Function.Injective pos) (hB : 2 ≤ B) (I : Finset ι) (θ : ι → ℝ) :
    lmarginal (fun _ => jitter) I
        (fun θ' => ENNReal.ofReal (minorMax (pinY A pos δ θ') I ^ (1 - 1 / B))) θ ≤
      ENNReal.ofReal ((3 * B) ^ I.card) := by
  have hs : 0 < 1 - 1 / B := by
    have : 1 / B ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hB
    linarith
  have hT := minors_P_family A hpos δ
  set T := minors_P A pos δ with hTdef
  set s := 1 - 1 / B with hsdef
  set F : Finset ι → (ι → ℝ) → ℝ≥0∞ := fun K θ' =>
    if K = ∅ then 1 else ‖T K θ'‖ₑ ^ s * ‖T ∅ θ'‖ₑ ^ (-s) with hF
  have hFm : ∀ K, Measurable (F K) := fun K => by
    simp only [hF]
    split_ifs
    · exact measurable_const
    · exact ((hT.cont K).measurable.eNorm.pow_const _).mul
        ((hT.cont ∅).measurable.eNorm.pow_const _)
  have hpt : (fun θ' => ENNReal.ofReal (minorMax (pinY A pos δ θ') I ^ s)) ≤
      fun θ' => ∑ K ∈ I.powerset, F K θ' := fun θ' => by
    obtain ⟨K, hK, h⟩ := minors_max_mem (pinY A pos δ θ') I
    refine le_trans ?_ (Finset.single_le_sum (f := fun K => F K θ') (fun _ _ => zero_le)
      (Finset.mem_powerset.2 hK))
    simp only [h, hF]
    split_ifs with hK0
    · subst hK0
      rw [minors_empty, norm_one, Real.one_rpow, ENNReal.ofReal_one]
    · rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs.le, ofReal_norm]
      by_cases hu : IsUnit (pinned A pos δ θ').det
      · have h0 : T ∅ θ' ≠ 0 := by
          rw [hTdef, minors_P_empty]
          exact hu.ne_zero
        rw [hTdef, minors_P_eq A hpos δ θ' hu K, ← hTdef, eNorm_mul,
          ENNReal.mul_rpow_of_nonneg _ _ hs.le, mul_right_comm, ← ENNReal.rpow_add _ _
            (by simpa using h0) eNorm_ne_top, add_neg_cancel, ENNReal.rpow_zero, one_mul]
      · have : minor (pinY A pos δ θ') K = 0 := by
          have hne : Nonempty K := (Finset.ne_empty_iff_nonempty.1 hK0).to_subtype
          have hY : pinY A pos δ θ' = 0 := by
            ext i j
            simp [pinY, pinG, Matrix.nonsing_inv_apply_not_isUnit _ hu]
          rw [minor, hY]
          exact Matrix.det_zero
        rw [this, eNorm_zero, ENNReal.zero_rpow_of_pos hs]
        exact zero_le
  have hone : ∀ K ⊆ I, lmarginal (fun _ => jitter) I (F K) θ ≤
      ENNReal.ofReal (2 * B) ^ K.card := by
    intro K hK
    have hin : lmarginal (fun _ => jitter) K (F K) ≤
        fun _ => ENNReal.ofReal (2 * B) ^ K.card := fun θ' => by
      by_cases hK0 : K = ∅
      · subst hK0
        simp [hF]
      · have e : lmarginal (fun _ => jitter) K (F K) θ' = lmarginal (fun _ => jitter) K
            (fun θ'' => ‖T K θ'‖ₑ ^ s * ‖T ∅ θ''‖ₑ ^ (-s)) θ' := by
          rw [lmarginal, lmarginal]
          refine lintegral_congr fun y => ?_
          simp only [hF, hK0, ite_false]
          rw [minors_fam_const hT K subset_rfl θ' (Function.updateFinset θ' K y) fun j hj => by
            simp [Function.updateFinset, hj]]
        rw [e, minors_lmarginal_const_mul _ (ENNReal.rpow_ne_top_of_nonneg hs.le eNorm_ne_top)]
        have := minors_fam_moment hT hB K ∅ (Finset.disjoint_empty_left K) θ'
        rw [Finset.empty_union] at this
        refine (mul_le_mul_right this _).trans ?_
        rw [mul_left_comm, ENNReal.rpow_neg]
        exact mul_le_of_le_one_right' (ENNReal.mul_inv_le_one _)
    have hu : I \ K ∪ K = I := Finset.sdiff_union_of_subset hK
    rw [← hu, lmarginal_union _ _ (hFm K) Finset.sdiff_disjoint]
    exact (lmarginal_mono hin θ).trans (minors_lmarginal_const _ _ _).le
  refine (lmarginal_mono hpt θ).trans ?_
  have hsum : lmarginal (fun _ => jitter) I (fun θ' => ∑ K ∈ I.powerset, F K θ') θ =
      ∑ K ∈ I.powerset, lmarginal (fun _ => jitter) I (F K) θ := by
    simp only [lmarginal]
    exact lintegral_finsetSum _ fun K _ => (hFm K).comp measurable_updateFinset
  rw [hsum]
  refine (Finset.sum_le_sum fun K hK => hone K (Finset.mem_powerset.1 hK)).trans ?_
  have := Finset.sum_pow_mul_eq_add_pow (ENNReal.ofReal (2 * B)) 1 I
  simp only [one_pow, mul_one] at this
  rw [this, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one,
    ← ENNReal.ofReal_pow (by linarith)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith) _)

/-- Almost every point of `[-1, 1]^J` has all coordinates in `[-1, 1]`. -/
private theorem minors_ae_cube (J : Type*) [Fintype J] :
    ∀ᵐ y ∂(Measure.pi fun _ : J => jitter), ∀ j, |y j| ≤ 1 := by
  refine Filter.eventually_all.2 fun j => ?_
  have h : ∀ᵐ x ∂jitter, |x| ≤ 1 := by
    rw [jitter]
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact abs_le.2 hx
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : J => jitter) (i := j)).eventually h

omit [DecidableEq ι] in
/-- The transmission as a quotient of the two determinants. -/
private theorem minors_pinT_eq (A : Matrix V V ℂ) (pos : ι → V) (o : V) (k : V → ℂ) (a δ : ℝ)
    (θ : ι → ℝ) : pinT A pos o k a δ θ = 2 * Complex.I * (Real.sqrt a : ℂ) *
      (minors_Q A pos o k δ ∅ θ / minors_P A pos δ ∅ θ) := by
  rw [pinT, minors_T_eq]

/-- The lower bound for the partial integral of the transmission. -/
private theorem minors_lower_aux {A : Matrix V V ℂ} {o : V} {k : V → ℂ} {a : ℝ} {pos : ι → V}
    (δ : ℝ) (h : IsPassive A o k a) (hpos : Function.Injective pos) (I : Finset ι) (θ : ι → ℝ)
    (hθ : ∀ j, |θ j| ≤ 1) (ht : pinT A pos o k a δ θ ≠ 0) :
    ENNReal.ofReal (‖pinT A pos o k a δ θ‖ ^ 2 * ‖minor (pinM A pos o k δ θ) I‖ ^ 2) ≤
      ENNReal.ofReal (27 ^ I.card * minorMax (pinY A pos δ θ) I ^ 2) *
        lmarginal (fun _ => jitter) I
          (fun θ' => ENNReal.ofReal (‖pinT A pos o k a δ θ'‖ ^ 2)) θ := by
  have hP := minors_P_family A hpos δ
  have hQ := minors_Q_family A hpos o k δ
  have hp : minors_P A pos δ ∅ θ ≠ 0 := fun h0 => ht (by rw [minors_pinT_eq, h0]; simp)
  have hu : IsUnit (pinned A pos δ θ).det := by
    rw [← minors_P_empty]
    exact hp.isUnit
  have hS : ∑ v, pinG A pos δ θ o v * k v ≠ 0 := fun h0 => ht (by rw [pinT, h0, mul_zero])
  set L := minorMax (pinY A pos δ θ) I with hL
  have hL1 : 1 ≤ L := minors_one_le_max _ _
  set d : ℂ := 2 * Complex.I * (Real.sqrt a : ℂ) / minors_P A pos δ ∅ θ with hd
  have hdQ : d * minors_Q A pos o k δ I θ =
      pinT A pos o k a δ θ * minor (pinM A pos o k δ θ) I := by
    rw [minors_Q_eq h.symm hpos o k δ θ hu hS, minors_pinT_eq, hd]
    ring
  have hbd : ∀ θ' : ι → ℝ, (∀ j ∉ I, θ' j = θ j) → (∀ j ∈ I, |θ' j| ≤ 1) →
      minors_P A pos δ ∅ θ' ≠ 0 →
      ‖d * minors_Q A pos o k δ ∅ θ'‖ ≤ 3 ^ I.card * L * ‖pinT A pos o k a δ θ'‖ := by
    intro θ' h1 h2 h3
    have hb := minors_fam_bound hP θ (M := ‖minors_P A pos δ ∅ θ‖ * L) I ∅
      (Finset.disjoint_empty_left I) (fun J hJ => by
        rw [minors_P_eq A hpos δ θ hu J, norm_mul]
        exact mul_le_mul_of_nonneg_left (minors_le_max _ (by simpa using hJ)) (norm_nonneg _))
      θ' h1 (fun j hj => by
        have := abs_sub (θ' j) (θ j)
        linarith [h2 j hj, hθ j])
    have e : d * minors_Q A pos o k δ ∅ θ' =
        pinT A pos o k a δ θ' * (minors_P A pos δ ∅ θ' / minors_P A pos δ ∅ θ) := by
      rw [minors_pinT_eq, hd]
      field_simp
    rw [e, norm_mul, mul_comm, norm_div]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_le_iff₀ (norm_pos_iff.2 hp)]
    linarith
  have hsec := minors_fam_second hQ I ∅ (Finset.disjoint_empty_left I) θ
  rw [Finset.empty_union] at hsec
  have hint : ‖d‖ₑ ^ 2 * lmarginal (fun _ => jitter) I
      (fun θ' => ‖minors_Q A pos o k δ ∅ θ'‖ₑ ^ 2) θ ≤
      ENNReal.ofReal ((3 ^ I.card * L) ^ 2) * lmarginal (fun _ => jitter) I
        (fun θ' => ENNReal.ofReal (‖pinT A pos o k a δ θ'‖ ^ 2)) θ := by
    rw [← minors_lmarginal_const_mul _ (by finiteness),
      ← minors_lmarginal_const_mul _ ENNReal.ofReal_ne_top, lmarginal, lmarginal]
    refine lintegral_mono_ae ?_
    have hz := minors_fam_ae hP I ∅ (Finset.disjoint_empty_left I) θ hp
    have hm : Measurable ({θ' | minors_P A pos δ ∅ θ' = 0}.indicator (1 : (ι → ℝ) → ℝ≥0∞)) :=
      measurable_one.indicator (measurableSet_eq_fun (hP.cont ∅).measurable measurable_const)
    replace hz := (lintegral_eq_zero_iff (hm.comp measurable_updateFinset)).1 hz
    filter_upwards [hz, minors_ae_cube I] with y hy hy1
    have h3 : minors_P A pos δ ∅ (Function.updateFinset θ I y) ≠ 0 := fun h0 => by
      simp [Set.indicator, h0] at hy
    have := hbd (Function.updateFinset θ I y) (fun j hj => by simp [Function.updateFinset, hj])
      (fun j hj => by simpa [Function.updateFinset, hj] using hy1 ⟨j, hj⟩) h3
    rw [← mul_pow, ← eNorm_mul, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) this 2)
  have h27 : ENNReal.ofReal (27 ^ I.card * L ^ 2) =
      3 ^ I.card * ENNReal.ofReal ((3 ^ I.card * L) ^ 2) := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by rw [ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (27 : ℝ) = 3 * 3 ^ 2 by norm_num, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]
    ring
  rw [← mul_pow, ← norm_mul, ← hdQ, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, eNorm_mul,
    mul_pow, h27, mul_assoc]
  refine (mul_le_mul_right hsec _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_right hint _

/-! ### The exceptional set -/

/-- On one line, the mass of the quotient of two affine functions near a point of the interval. -/
private theorem minors_line (α β y : ℂ) {x₀ K : ℝ} (hx₀ : |x₀| ≤ 1) (hK : 40 ≤ K) {S : Set ℝ}
    (hS : ∀ x ∈ S, |x - x₀| ≤ 10 / (K * (1 + ‖y‖))) :
    ∫⁻ x in S, ‖(α + ((x - x₀ : ℝ) : ℂ) * β) / (1 + ((x - x₀ : ℝ) : ℂ) * y)‖ₑ ^ 2 ∂jitter ≤
      ENNReal.ofReal (7000 / K) *
        ∫⁻ x, ‖(α + ((x - x₀ : ℝ) : ℂ) * β) / (1 + ((x - x₀ : ℝ) : ℂ) * y)‖ₑ ^ 2 ∂jitter := by
  set L := 1 + ‖y‖ with hL
  have hL1 : 1 ≤ L := by linarith [norm_nonneg y]
  have hL0 : 0 < L := by linarith
  have hK0 : 0 < K := by linarith
  set h := 1 / (4 * L) with hh
  have hhpos : 0 < h := by positivity
  have hh1 : h ≤ 1 := by
    rw [hh, div_le_one (by positivity)]
    linarith
  have hhy : h * ‖y‖ ≤ 1 / 4 := by
    rw [hh, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set ϱ := 10 / (K * L) with hϱ
  have hϱpos : 0 < ϱ := by positivity
  have hϱh : ϱ ≤ h := by
    rw [hϱ, hh, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set M := (‖α‖ + h * ‖β‖) ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have hD : ∀ x : ℝ, |x - x₀| ≤ h → 3 / 4 ≤ ‖1 + ((x - x₀ : ℝ) : ℂ) * y‖ ∧
      ‖1 + ((x - x₀ : ℝ) : ℂ) * y‖ ≤ 5 / 4 := fun x hx => by
    have h1 : ‖((x - x₀ : ℝ) : ℂ) * y‖ ≤ 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hx (norm_nonneg y)).trans hhy
    have h2 := norm_add_le (1 : ℂ) (((x - x₀ : ℝ) : ℂ) * y)
    have h3 := norm_sub_le_norm_add (1 : ℂ) (((x - x₀ : ℝ) : ℂ) * y)
    rw [norm_one] at h2 h3
    constructor <;> linarith
  have hup : ∫⁻ x in S, ‖(α + ((x - x₀ : ℝ) : ℂ) * β) / (1 + ((x - x₀ : ℝ) : ℂ) * y)‖ₑ ^ 2
      ∂jitter ≤ ENNReal.ofReal (16 / 9 * M * ϱ) := by
    have hsub : S ⊆ Set.Icc (x₀ - ϱ) (x₀ + ϱ) := fun x hx => by
      have := abs_le.1 (hS x hx)
      constructor <;> linarith [this.1, this.2]
    refine (lintegral_mono_set hsub).trans ?_
    refine (setLIntegral_mono (g := fun _ => ENNReal.ofReal (16 / 9 * M)) measurable_const
      fun x hx => ?_).trans ?_
    · have hx' : |x - x₀| ≤ ϱ := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx'' := hx'.trans hϱh
      obtain ⟨h1, -⟩ := hD x hx''
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_div]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : ‖α + ((x - x₀ : ℝ) : ℂ) * β‖ ≤ ‖α‖ + h * ‖β‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        linarith [mul_le_mul_of_nonneg_right hx'' (norm_nonneg β)]
      rw [div_pow, div_le_iff₀ (by positivity)]
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have h4 : (9 : ℝ) / 16 ≤ ‖1 + ((x - x₀ : ℝ) : ℂ) * y‖ ^ 2 := by nlinarith
      nlinarith
    · rw [setLIntegral_const, ENNReal.ofReal_mul (p := 16 / 9 * M) (by positivity)]
      refine mul_le_mul_right ?_ _
      rw [jitter, smul_apply, smul_eq_mul]
      refine (mul_le_mul_right (Measure.restrict_apply_le _ _) _).trans ?_
      rw [Real.volume_Icc, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlow : ENNReal.ofReal (8 / 25 * (M * h / 28)) ≤
      ∫⁻ x, ‖(α + ((x - x₀ : ℝ) : ℂ) * β) / (1 + ((x - x₀ : ℝ) : ℂ) * y)‖ₑ ^ 2 ∂jitter := by
    obtain ⟨p, hp, hp1, hp2⟩ : ∃ p, (p = x₀ ∨ p = x₀ - h) ∧ -1 ≤ p ∧ p + h ≤ 1 := by
      have := abs_le.1 hx₀
      rcases le_total x₀ 0 with h0 | h0
      · exact ⟨x₀, Or.inl rfl, this.1, by linarith⟩
      · exact ⟨x₀ - h, Or.inr rfl, by linarith, by linarith [this.2]⟩
    have hsup := minors_sup α β x₀ hhpos hp
    rw [jitter, lintegral_smul_measure, smul_eq_mul]
    have hsub : Set.Icc p (p + h) ⊆ Set.Icc (-1 : ℝ) 1 := Set.Icc_subset_Icc hp1 hp2
    refine le_trans ?_ (mul_le_mul_right (lintegral_mono_set hsub) _)
    have hpt : ENNReal.ofReal (16 / 25) *
        ∫⁻ x in Set.Icc p (p + h), ‖α + ((x - x₀ : ℝ) : ℂ) * β‖ₑ ^ 2 ≤
        ∫⁻ x in Set.Icc p (p + h),
          ‖(α + ((x - x₀ : ℝ) : ℂ) * β) / (1 + ((x - x₀ : ℝ) : ℂ) * y)‖ₑ ^ 2 := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
      have hx' : |x - x₀| ≤ h := by
        rcases hp with rfl | rfl
        · exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
        · exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      obtain ⟨h1, h2⟩ := hD x hx'
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by norm_num), norm_div]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_pow, le_div_iff₀ (by positivity)]
      have h4 : ‖1 + ((x - x₀ : ℝ) : ℂ) * y‖ ^ 2 ≤ 25 / 16 := by nlinarith
      nlinarith [sq_nonneg ‖α + ((x - x₀ : ℝ) : ℂ) * β‖]
    refine le_trans ?_ (mul_le_mul_right ((mul_le_mul_right hsup _).trans hpt) _)
    rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hM]
    ring
  refine hup.trans (le_trans ?_ (mul_le_mul_right hlow _))
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : 16 / 9 * M * ϱ = 160 / 9 * (M / (K * L)) := by rw [hϱ]; ring
  have e2 : 7000 / K * (8 / 25 * (M * h / 28)) = 20 * (M / (K * L)) := by
    rw [hh]
    field_simp
    ring
  rw [e1, e2]
  have : 0 ≤ M / (K * L) := by positivity
  linarith

/-- The distance of two offending points of an entry of `Y` on one line. -/
private theorem minors_sep_entry {K v d y w a b : ℝ} (hK : 40 ≤ K) (hv0 : 0 ≤ v) (hv : v ≤ 2)
    (hd : 0 < d) (hy : 0 ≤ y) (ha : 0 ≤ a) (hd1 : d ≤ 1 + v * y) (hd2 : 1 - v * y ≤ d)
    (h1 : K * ((1 + y) * a) < w) (h2 : K * ((1 + y / d) * b) < w / d ^ 2)
    (h3 : v * w / d ≤ a + b) : v ≤ 10 / (K * (1 + y)) := by
  have hw' : 0 < d ^ 2 := by positivity
  have hy1 : 0 < 1 + y := by linarith
  have hdy : 0 < d + y := by linarith
  have h2' : K * ((d + y) * (d * b)) < w := by
    rw [lt_div_iff₀ hw'] at h2
    calc K * ((d + y) * (d * b)) = K * ((1 + y / d) * b) * d ^ 2 := by field_simp
      _ < w := h2
  have hlow : 1 + y ≤ 3 * (d + y) := by nlinarith
  have h3' : v * w ≤ (a + b) * d := (div_le_iff₀ hd).1 h3
  have hw : 0 < w := lt_of_le_of_lt (by positivity) h1
  have h4 : v * (K * (1 + y)) * (d + y) * w ≤ ((d + y) * d + (1 + y)) * w := by
    have e : 0 ≤ K * (1 + y) * (d + y) := by positivity
    have s1 := mul_le_mul_of_nonneg_left h3' e
    have s2 := mul_le_mul_of_nonneg_right h1.le (mul_pos hdy hd).le
    have s3 := mul_le_mul_of_nonneg_right h2'.le hy1.le
    linarith
  have h5 := le_of_mul_le_mul_right h4 hw
  have h6 : v * (K * (1 + y)) * (d + y) ≤ (d + 3) * (d + y) := by linarith
  have h7 := le_of_mul_le_mul_right h6 hdy
  rw [le_div_iff₀ (by positivity)]
  have h8 : 40 * (v * (1 + y)) ≤ K * (v * (1 + y)) :=
    mul_le_mul_of_nonneg_right hK (by positivity)
  linarith

/-- The distance of two offending points of an entry of `U` on one line. -/
private theorem minors_sep_col {K v d y w q g g' : ℝ} (hK : 40 ≤ K) (hv0 : 0 ≤ v)
    (hd : 0 < d) (hy : 0 ≤ y) (hq : 0 < q) (hd1 : d ≤ 1 + v * y) (h1 : K * q * (1 + y) < w)
    (hg : g ≤ q) (hg' : g' ≤ q) (h3 : v * w / d ≤ g + g') : v ≤ 10 / (K * (1 + y)) := by
  have hy1 : 0 < 1 + y := by linarith
  have h3' : v * w ≤ (g + g') * d := (div_le_iff₀ hd).1 h3
  have s1 := mul_le_mul_of_nonneg_left h1.le hv0
  have s2 : (g + g') * d ≤ (q + q) * d := by gcongr
  have h4 : v * (K * (1 + y)) * q ≤ (2 * d) * q := by linarith
  have h5 := le_of_mul_le_mul_right h4 hq
  rw [le_div_iff₀ (by positivity)]
  have h8 : 40 * (v * (1 + y)) ≤ K * (v * (1 + y)) :=
    mul_le_mul_of_nonneg_right hK (by positivity)
  linarith

/-- The mass of a set on whose lines in one direction the points are close to each other. -/
private theorem minors_set_mass {A : Matrix V V ℂ} {o : V} {k : V → ℂ} {a : ℝ} {pos : ι → V}
    {δ K : ℝ} (hpos : Function.Injective pos) (hK : 40 ≤ K) {E : Set (ι → ℝ)}
    (hEm : MeasurableSet E) (i : ι) (h1 : ∀ θ ∈ E, |θ i| ≤ 1 ∧ pinT A pos o k a δ θ ≠ 0)
    (h2 : ∀ θ ∈ E, ∀ x : ℝ, Function.update θ i x ∈ E →
      |x - θ i| ≤ 10 / (K * (1 + ‖pinY A pos δ θ i i‖)))
    (htm : Measurable fun θ => pinT A pos o k a δ θ) :
    ∫⁻ θ in E, ‖pinT A pos o k a δ θ‖ₑ ^ 2 ∂cubeLaw ι ≤
      ENNReal.ofReal (7000 / K) * ∫⁻ θ, ‖pinT A pos o k a δ θ‖ₑ ^ 2 ∂cubeLaw ι := by
  have hP := minors_P_family A hpos δ
  have hQ := minors_Q_family A hpos o k δ
  have hτ : Measurable fun θ => ‖pinT A pos o k a δ θ‖ₑ ^ 2 := htm.eNorm.pow_const _
  rw [← lintegral_indicator hEm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_le_of_lmarginal_le {i} (hτ.indicator hEm) (hτ.const_mul _) ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  intro θ
  simp only
  by_cases hex : ∃ x₀, Function.update θ i x₀ ∈ E
  swap
  · refine le_trans (le_of_eq ?_) zero_le
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    exact Set.indicator_of_notMem (fun hx => hex ⟨x, hx⟩) _
  obtain ⟨x₀, hx₀⟩ := hex
  set θ₀ := Function.update θ i x₀ with hθ₀
  have hup : ∀ x, Function.update θ i x = Function.update θ₀ i x := fun x => by simp [hθ₀]
  have hθi : θ₀ i = x₀ := by simp [hθ₀]
  obtain ⟨hc, ht⟩ := h1 _ hx₀
  have hp : minors_P A pos δ ∅ θ₀ ≠ 0 := fun h0 => ht (by rw [minors_pinT_eq, h0]; simp)
  have hu : IsUnit (pinned A pos δ θ₀).det := by
    rw [← minors_P_empty]
    exact hp.isUnit
  set c : ℂ := 2 * Complex.I * (Real.sqrt a : ℂ) with hcdef
  have hline : ∀ x : ℝ, pinT A pos o k a δ (Function.update θ₀ i x) =
      (c * minors_Q A pos o k δ ∅ θ₀ / minors_P A pos δ ∅ θ₀ + ((x - x₀ : ℝ) : ℂ) *
        (c * minors_Q A pos o k δ {i} θ₀ / minors_P A pos δ ∅ θ₀)) /
        (1 + ((x - x₀ : ℝ) : ℂ) * pinY A pos δ θ₀ i i) := fun x => by
    have hY : minors_P A pos δ {i} θ₀ = minors_P A pos δ ∅ θ₀ * pinY A pos δ θ₀ i i := by
      rw [minors_P_eq A hpos δ θ₀ hu {i}]
      congr 1
      rw [minor, Matrix.det_unique]
      rfl
    rw [minors_pinT_eq, hP.affine ∅ i (Finset.notMem_empty i), hQ.affine ∅ i
      (Finset.notMem_empty i), hθi, insert_empty_eq, hY, ← hcdef]
    generalize minors_P A pos δ ∅ θ₀ = p at *
    have e : p + ((x - x₀ : ℝ) : ℂ) * (p * pinY A pos δ θ₀ i i) =
        p * (1 + ((x - x₀ : ℝ) : ℂ) * pinY A pos δ θ₀ i i) := by ring
    rw [e, mul_div_assoc c, mul_div_assoc c, mul_left_comm _ c, ← mul_add,
      mul_div_assoc c, ← mul_div_assoc _ _ p, ← add_div, div_div]
  set S : Set ℝ := {x | Function.update θ₀ i x ∈ E} with hS
  have hSm : MeasurableSet S := measurable_update θ₀ hEm
  have hSd : ∀ x ∈ S, |x - x₀| ≤ 10 / (K * (1 + ‖pinY A pos δ θ₀ i i‖)) := fun x hx => by
    have := h2 _ hx₀ x hx
    rwa [hθi] at this
  have hl := minors_line (c * minors_Q A pos o k δ ∅ θ₀ / minors_P A pos δ ∅ θ₀)
    (c * minors_Q A pos o k δ {i} θ₀ / minors_P A pos δ ∅ θ₀) (pinY A pos δ θ₀ i i)
    (hθi ▸ hc) hK hSd
  simp only [← hline] at hl
  rw [← lintegral_indicator hSm] at hl
  simp only [hup]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact hl

/-- The mass of the set where the transmission is small compared with its partial integral. -/
private theorem minors_low_mass (A : Matrix V V ℂ) {pos : ι → V} (hpos : Function.Injective pos)
    (δ : ℝ) {B κ : ℝ} (hB : 2 ≤ B) (hκ : 0 ≤ κ) (I : Finset ι) {τ : (ι → ℝ) → ℝ≥0∞}
    (hτ : Measurable τ) (hτ1 : ∀ θ, τ θ ≤ 1)
    (hX : Measurable fun θ => ENNReal.ofReal (minorMax (pinY A pos δ θ) I ^ (1 - 1 / B))) :
    MeasurableSet {θ | τ θ < lmarginal (fun _ => jitter) I τ θ *
      (ENNReal.ofReal κ * ENNReal.ofReal (minorMax (pinY A pos δ θ) I ^ (1 - 1 / B)))} ∧
    ∫⁻ θ in {θ | τ θ < lmarginal (fun _ => jitter) I τ θ *
      (ENNReal.ofReal κ * ENNReal.ofReal (minorMax (pinY A pos δ θ) I ^ (1 - 1 / B)))}, τ θ
        ∂cubeLaw ι ≤ ENNReal.ofReal (κ * (3 * B) ^ I.card) * ∫⁻ θ, τ θ ∂cubeLaw ι := by
  have hΦ : Measurable (lmarginal (fun _ => jitter) I τ) := hτ.lmarginal _
  have hE : MeasurableSet {θ | τ θ < lmarginal (fun _ => jitter) I τ θ *
      (ENNReal.ofReal κ * ENNReal.ofReal (minorMax (pinY A pos δ θ) I ^ (1 - 1 / B)))} :=
    measurableSet_lt hτ (hΦ.mul (hX.const_mul (ENNReal.ofReal κ)))
  refine ⟨hE, ?_⟩
  rw [← lintegral_indicator hE, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_le_of_lmarginal_le I (hτ.indicator hE) (hτ.const_mul _) ?_
  have h1 : Set.indicator {θ | τ θ < lmarginal (fun _ => jitter) I τ θ *
      (ENNReal.ofReal κ * ENNReal.ofReal (minorMax (pinY A pos δ θ) I ^ (1 - 1 / B)))} τ ≤
      fun θ => lmarginal (fun _ => jitter) I τ θ *
        (ENNReal.ofReal κ * ENNReal.ofReal (minorMax (pinY A pos δ θ) I ^ (1 - 1 / B))) :=
    fun θ => by
      by_cases h : θ ∈ {θ | τ θ < lmarginal (fun _ => jitter) I τ θ *
        (ENNReal.ofReal κ * ENNReal.ofReal (minorMax (pinY A pos δ θ) I ^ (1 - 1 / B)))}
      · rw [Set.indicator_of_mem h]
        exact le_of_lt h
      · rw [Set.indicator_of_notMem h]
        exact zero_le
  refine (lmarginal_mono h1).trans fun θ => ?_
  have hfin : lmarginal (fun _ => jitter) I τ θ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    exact (lmarginal_mono (g := fun _ => 1) hτ1 θ).trans (minors_lmarginal_const _ _ _).le
  have h2 : lmarginal (fun _ => jitter) I (fun θ => lmarginal (fun _ => jitter) I τ θ *
      (ENNReal.ofReal κ * ENNReal.ofReal (minorMax (pinY A pos δ θ) I ^ (1 - 1 / B)))) θ =
      lmarginal (fun _ => jitter) I τ θ * (ENNReal.ofReal κ * lmarginal (fun _ => jitter) I
        (fun θ => ENNReal.ofReal (minorMax (pinY A pos δ θ) I ^ (1 - 1 / B))) θ) := by
    rw [← minors_lmarginal_const_mul _ ENNReal.ofReal_ne_top,
      ← minors_lmarginal_const_mul _ hfin]
    rw [lmarginal, lmarginal]
    refine lintegral_congr fun y => ?_
    congr 1
    exact lmarginal_congr _ _ fun j hj => by simp [Function.updateFinset, hj]
  rw [h2, minors_lmarginal_const_mul _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hκ, mul_comm]
  exact mul_le_mul_left (mul_le_mul_right (minors_moment_aux A δ hpos hB I θ) _) _

/-- The probability that the largest principal minor is large. -/
private theorem minors_high_mass (A : Matrix V V ℂ) {pos : ι → V} (hpos : Function.Injective pos)
    (δ : ℝ) {B R : ℝ} (hB : 2 ≤ B) (hR : 0 < R) (I : Finset ι)
    (hX : Measurable fun θ => ENNReal.ofReal (minorMax (pinY A pos δ θ) I ^ (1 - 1 / B))) :
    cubeLaw ι {θ | R < minorMax (pinY A pos δ θ) I} ≤
      ENNReal.ofReal ((3 * B) ^ I.card / R ^ (1 - 1 / B)) := by
  have hs : 0 < 1 - 1 / B := by
    have : 1 / B ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hB
    linarith
  have hint : ∫⁻ θ, ENNReal.ofReal (minorMax (pinY A pos δ θ) I ^ (1 - 1 / B)) ∂cubeLaw ι ≤
      ENNReal.ofReal ((3 * B) ^ I.card) := by
    refine (lintegral_le_of_lmarginal_le (μ := fun _ : ι => jitter) I
      (g := fun _ => ENNReal.ofReal ((3 * B) ^ I.card)) hX measurable_const fun θ => ?_).trans ?_
    · rw [minors_lmarginal_const]
      exact minors_moment_aux A δ hpos hB I θ
    · rw [lintegral_const, measure_univ, mul_one]
  have hRs : 0 < R ^ (1 - 1 / B) := Real.rpow_pos_of_pos hR _
  have hsub : {θ | R < minorMax (pinY A pos δ θ) I} ⊆ {θ | ENNReal.ofReal (R ^ (1 - 1 / B)) ≤
      ENNReal.ofReal (minorMax (pinY A pos δ θ) I ^ (1 - 1 / B))} := fun θ hθ =>
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hR.le (le_of_lt hθ) hs.le)
  refine (measure_mono hsub).trans ?_
  rw [ENNReal.ofReal_div_of_pos hRs, ENNReal.le_div_iff_mul_le
    (Or.inl (by simpa using hRs)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (mul_meas_ge_le_lintegral₀ hX.aemeasurable _).trans hint

/-- The sum of `x^{|I|}` over the nonempty sets of pins. -/
private theorem minors_sum_card {x : ℝ} (hx : 0 ≤ x) (hn : Fintype.card ι * x ≤ 1) :
    ∑ I ∈ (Finset.univ : Finset ι).powerset.erase ∅, x ^ I.card ≤ 2 * (Fintype.card ι * x) := by
  have h1 := Finset.sum_pow_mul_eq_add_pow x 1 (Finset.univ : Finset ι)
  simp only [one_pow, mul_one] at h1
  have h2 := Finset.add_sum_erase _ (fun I : Finset ι => x ^ I.card)
    (Finset.empty_mem_powerset (Finset.univ : Finset ι))
  simp only [Finset.card_empty, pow_zero] at h2
  have h3 : (x + 1) ^ (Finset.univ : Finset ι).card ≤ Real.exp (Fintype.card ι * x) := by
    rw [Real.exp_natCast_mul, Finset.card_univ]
    exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) _
  have hnx : 0 ≤ Fintype.card ι * x := by positivity
  have h4 := Real.abs_exp_sub_one_le (x := Fintype.card ι * x) (by rwa [abs_of_nonneg hnx])
  rw [abs_of_nonneg hnx] at h4
  linarith [le_abs_self (Real.exp (Fintype.card ι * x) - 1)]

/-- The principal minors of a matrix with bounded entries. -/
private theorem minors_det_bound {Y : Matrix ι ι ℂ} {K : ℝ} (hK : 1 ≤ K)
    (hY : ∀ i j, ‖Y i j‖ ^ 2 ≤ K * ((1 + ‖Y i i‖) * (1 + ‖Y j j‖))) (I : Finset ι) :
    minorMax Y I ≤ (K * Fintype.card ι) ^ I.card * ∏ i ∈ I, (1 + ‖Y i i‖) := by
  obtain ⟨J, hJ, h⟩ := minors_max_mem Y I
  have hL : ∀ i, 1 ≤ 1 + ‖Y i i‖ := fun i => by linarith [norm_nonneg (Y i i)]
  have hent : ∀ i j, ‖Y i j‖ ≤ K * (Real.sqrt (1 + ‖Y i i‖) * Real.sqrt (1 + ‖Y j j‖)) := by
    intro i j
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [hL i]), Real.sq_sqrt (by linarith [hL j])]
    refine (hY i j).trans (mul_le_mul_of_nonneg_right (by nlinarith) ?_)
    have := hL i
    have := hL j
    positivity
  have hdet : ‖minor Y J‖ ≤ (J.card.factorial : ℝ) * (K ^ J.card * ∏ i ∈ J, (1 + ‖Y i i‖)) := by
    rw [minor, Matrix.det_apply]
    refine (norm_sum_le _ _).trans ?_
    have hσ : ∀ σ : Equiv.Perm J, ‖Equiv.Perm.sign σ •
        ∏ i, (Y.submatrix (Subtype.val : J → ι) Subtype.val) (σ i) i‖ ≤
        K ^ J.card * ∏ i ∈ J, (1 + ‖Y i i‖) := fun σ => by
      have h0 : ‖Equiv.Perm.sign σ •
        ∏ i, (Y.submatrix (Subtype.val : J → ι) Subtype.val) (σ i) i‖ =
          ∏ i : J, ‖Y (σ i) i‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, norm_prod]
      rw [h0]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hent (σ i) i).trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, Equiv.prod_comp σ (fun i : J => Real.sqrt (1 + ‖Y i i‖)),
        ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort J (fun i => 1 + ‖Y i i‖)]
      refine le_of_eq ?_
      congr 1
      exact Finset.prod_congr rfl fun i _ => Real.mul_self_sqrt (by linarith [hL i])
    refine (Finset.sum_le_sum fun σ _ => hσ σ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_coe, nsmul_eq_mul]
  have hcard : J.card ≤ Fintype.card ι := Finset.card_le_univ J
  have hfac : (J.card.factorial : ℝ) ≤ (Fintype.card ι : ℝ) ^ J.card := by
    exact_mod_cast (Nat.factorial_le_pow J.card).trans (Nat.pow_le_pow_left hcard _)
  have hprod : ∏ i ∈ J, (1 + ‖Y i i‖) ≤ ∏ i ∈ I, (1 + ‖Y i i‖) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hJ (fun i _ => by linarith [hL i])
      fun i _ _ => hL i
  have hJ0 : 0 ≤ ∏ i ∈ J, (1 + ‖Y i i‖) :=
    Finset.prod_nonneg fun i _ => by linarith [hL i]
  rw [h]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    have hI : I = ∅ := Finset.eq_empty_of_isEmpty I
    have hJ' : J = ∅ := Finset.eq_empty_of_isEmpty J
    subst hI hJ'
    simp [minors_empty]
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h0
  have hKn : 1 ≤ K * Fintype.card ι := by nlinarith
  calc ‖minor Y J‖ ≤ (J.card.factorial : ℝ) * (K ^ J.card * ∏ i ∈ J, (1 + ‖Y i i‖)) := hdet
    _ ≤ (Fintype.card ι : ℝ) ^ J.card * (K ^ J.card * ∏ i ∈ J, (1 + ‖Y i i‖)) := by gcongr
    _ = (K * Fintype.card ι) ^ J.card * ∏ i ∈ J, (1 + ‖Y i i‖) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hKn (Finset.card_le_card hJ)) hprod hJ0
        (by positivity)

omit [DecidableEq ι] in
/-- The entries of the inverse are measurable functions of the shifts. -/
private theorem minors_meas_G (A : Matrix V V ℂ) (pos : ι → V) (δ : ℝ) (v w : V) :
    Measurable fun θ : ι → ℝ => pinG A pos δ θ v w := by
  have hc : Continuous fun θ : ι → ℝ => pinned A pos δ θ := by
    refine continuous_const.add (Continuous.matrix_diagonal (continuous_pi fun v => ?_))
    refine continuous_finsetSum _ fun j _ => ?_
    split_ifs <;> fun_prop
  have h1 : Measurable fun θ : ι → ℝ => (pinned A pos δ θ).det := hc.matrix_det.measurable
  have h2 : Measurable fun θ : ι → ℝ => (pinned A pos δ θ).adjugate v w :=
    (hc.matrix_adjugate.matrix_elem v w).measurable
  simp only [pinG, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact h1.inv.mul h2

/-- The largest principal minor is a measurable function of the shifts. -/
private theorem minors_meas_max (A : Matrix V V ℂ) (pos : ι → V) (δ : ℝ) (I : Finset ι) :
    Measurable fun θ : ι → ℝ => minorMax (pinY A pos δ θ) I := by
  have h1 : ∀ K : Finset ι, Measurable fun θ : ι → ℝ => ‖minor (pinY A pos δ θ) K‖ := by
    intro K
    simp only [minor, Matrix.det_apply]
    refine Measurable.norm (Finset.measurable_fun_sum _ fun σ _ => Measurable.const_smul ?_ _)
    refine Finset.measurable_fun_prod _ fun i _ => ?_
    simp only [Matrix.submatrix_apply, pinY, Matrix.of_apply]
    exact (minors_meas_G A pos δ _ _).const_mul _
  have h2 := Finset.measurable_sup' (s := I.powerset) ⟨∅, Finset.empty_mem_powerset I⟩
    (f := fun K θ => ‖minor (pinY A pos δ θ) K‖) fun K _ => h1 K
  convert h2 using 1
  funext θ
  exact (Finset.sup'_apply (s := I.powerset) ⟨∅, Finset.empty_mem_powerset I⟩
    (fun K (θ : ι → ℝ) => ‖minor (pinY A pos δ θ) K‖) θ).symm

/-- The determinant after the change of one shift. -/
private theorem minors_det_update (A : Matrix V V ℂ) {pos : ι → V} (hpos : Function.Injective pos)
    (δ : ℝ) (θ : ι → ℝ) (hu : IsUnit (pinned A pos δ θ).det) (i : ι) (x : ℝ) :
    (pinned A pos δ (Function.update θ i x)).det =
      (pinned A pos δ θ).det * (1 + ((x - θ i : ℝ) : ℂ) * pinY A pos δ θ i i) := by
  have hY : minors_P A pos δ {i} θ = minors_P A pos δ ∅ θ * pinY A pos δ θ i i := by
    rw [minors_P_eq A hpos δ θ hu {i}]
    congr 1
    rw [minor, Matrix.det_unique]
    rfl
  rw [← minors_P_empty, ← minors_P_empty,
    (minors_P_family A hpos δ).affine ∅ i (Finset.notMem_empty i), insert_empty_eq, hY]
  ring

omit [DecidableEq ι] in
/-- The matrix is invertible where the transmission is not zero. -/
private theorem minors_unit_of_pinT {A : Matrix V V ℂ} {pos : ι → V} {o : V} {k : V → ℂ}
    {a δ : ℝ} {θ : ι → ℝ} (ht : pinT A pos o k a δ θ ≠ 0) : IsUnit (pinned A pos δ θ).det := by
  rw [← minors_P_empty]
  refine Ne.isUnit fun h0 => ht ?_
  rw [minors_pinT_eq, h0]
  simp

/-- The bounds on the denominator of the one-pin formula. -/
private theorem minors_den_bounds (v : ℝ) (y : ℂ) :
    ‖1 + (v : ℂ) * y‖ ≤ 1 + |v| * ‖y‖ ∧ 1 - |v| * ‖y‖ ≤ ‖1 + (v : ℂ) * y‖ := by
  have h2 := norm_add_le (1 : ℂ) ((v : ℂ) * y)
  have h3 := norm_sub_le_norm_add (1 : ℂ) ((v : ℂ) * y)
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2 h3
  exact ⟨h2, h3⟩

/-- Two offending points of an entry of `Y` on one line are close to each other. -/
private theorem minors_entry_close {A : Matrix V V ℂ} {o : V} {k : V → ℂ} {a : ℝ} {pos : ι → V}
    {δ K : ℝ} (h : IsPassive A o k a) (hpos : Function.Injective pos) (hK : 40 ≤ K) (i j : ι)
    {θ : ι → ℝ} {x : ℝ} (hθ : |θ i| ≤ 1) (hx : |x| ≤ 1)
    (ht : pinT A pos o k a δ θ ≠ 0) (ht' : pinT A pos o k a δ (Function.update θ i x) ≠ 0)
    (h1 : K * ((1 + ‖pinY A pos δ θ i i‖) * (1 + ‖pinY A pos δ θ j j‖)) <
      ‖pinY A pos δ θ i j‖ ^ 2)
    (h2 : K * ((1 + ‖pinY A pos δ (Function.update θ i x) i i‖) *
      (1 + ‖pinY A pos δ (Function.update θ i x) j j‖)) <
        ‖pinY A pos δ (Function.update θ i x) i j‖ ^ 2) :
    |x - θ i| ≤ 10 / (K * (1 + ‖pinY A pos δ θ i i‖)) := by
  have hu := minors_unit_of_pinT ht
  have hu' := minors_unit_of_pinT ht'
  rw [minors_det_update A hpos δ θ hu] at hu'
  have hD : 1 + ((x - θ i : ℝ) : ℂ) * pinY A pos δ θ i i ≠ 0 := right_ne_zero_of_mul hu'.ne_zero
  obtain ⟨-, hY, -⟩ := pin_update h hpos δ θ i (x - θ i) hu hD
  rw [add_sub_cancel] at hY
  have hsym : pinY A pos δ θ j i = pinY A pos δ θ i j := by
    simp only [pinY, Matrix.of_apply]
    rw [minors_pinG_symm h.symm pos δ θ]
  have hii := hY i i
  have hij := hY i j
  have hjj := hY j j
  rw [hsym] at hjj
  obtain ⟨hd1, hd2⟩ := minors_den_bounds (x - θ i) (pinY A pos δ θ i i)
  have hv : |x - θ i| ≤ 2 := by
    have := abs_sub x (θ i)
    linarith
  generalize pinY A pos δ (Function.update θ i x) = Y' at *
  generalize pinY A pos δ θ = Y at *
  generalize x - θ i = v at *
  set D : ℂ := 1 + (v : ℂ) * Y i i with hDdef
  have hd : 0 < ‖D‖ := norm_pos_iff.2 hD
  have e1 : Y' i i = Y i i / D := by
    rw [hii]
    field_simp
    rw [hDdef]
    ring
  have e2 : Y' i j = Y i j / D := by
    rw [hij]
    field_simp
    rw [hDdef]
    ring
  rw [e1, e2, norm_div, norm_div, div_pow] at h2
  refine minors_sep_entry (d := ‖D‖) hK (abs_nonneg v) hv hd (norm_nonneg _) (by positivity)
    hd1 hd2 h1 h2 ?_
  have e3 : (v : ℂ) * Y i j ^ 2 / D = Y j j - Y' j j := by
    rw [hjj]
    ring
  have e4 : |v| * ‖Y i j‖ ^ 2 / ‖D‖ = ‖Y j j - Y' j j‖ := by
    rw [← e3, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [e4]
  linarith [norm_sub_le (Y j j) (Y' j j)]

/-- Two offending points of an entry of `U` on one line are close to each other. -/
private theorem minors_col_close {A : Matrix V V ℂ} {o : V} {k : V → ℂ} {a : ℝ} {pos : ι → V}
    {δ K q : ℝ} (h : IsPassive A o k a) (hpos : Function.Injective pos) (hK : 40 ≤ K)
    (hq : 0 < q) (i : ι) {θ : ι → ℝ} {x : ℝ}
    (ht : pinT A pos o k a δ θ ≠ 0) (ht' : pinT A pos o k a δ (Function.update θ i x) ≠ 0)
    (hg : ‖pinResp A pos o δ θ‖ ≤ q) (hg' : ‖pinResp A pos o δ (Function.update θ i x)‖ ≤ q)
    (h1 : K * q * (1 + ‖pinY A pos δ θ i i‖) < ‖pinU A pos o δ θ i‖ ^ 2) :
    |x - θ i| ≤ 10 / (K * (1 + ‖pinY A pos δ θ i i‖)) := by
  have hu := minors_unit_of_pinT ht
  have hu' := minors_unit_of_pinT ht'
  rw [minors_det_update A hpos δ θ hu] at hu'
  have hD : 1 + ((x - θ i : ℝ) : ℂ) * pinY A pos δ θ i i ≠ 0 := right_ne_zero_of_mul hu'.ne_zero
  obtain ⟨-, -, -, hr, -⟩ := pin_update h hpos δ θ i (x - θ i) hu hD
  rw [add_sub_cancel] at hr
  obtain ⟨hd1, -⟩ := minors_den_bounds (x - θ i) (pinY A pos δ θ i i)
  refine minors_sep_col (d := ‖1 + ((x - θ i : ℝ) : ℂ) * pinY A pos δ θ i i‖) hK (abs_nonneg _)
    (norm_pos_iff.2 hD) (norm_nonneg _) hq hd1 h1 hg hg' ?_
  have e3 : ((x - θ i : ℝ) : ℂ) * pinU A pos o δ θ i ^ 2 /
      (1 + ((x - θ i : ℝ) : ℂ) * pinY A pos δ θ i i) =
      pinResp A pos o δ θ - pinResp A pos o δ (Function.update θ i x) := by
    rw [hr]
    ring
  have e4 : |x - θ i| * ‖pinU A pos o δ θ i‖ ^ 2 /
      ‖1 + ((x - θ i : ℝ) : ℂ) * pinY A pos δ θ i i‖ =
      ‖pinResp A pos o δ θ - pinResp A pos o δ (Function.update θ i x)‖ := by
    rw [← e3, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [e4]
  exact norm_sub_le _ _

/-- The bound (47.8) [eq:P58] at one point from the two bounds on the largest principal minor. -/
private theorem minors_good {A : Matrix V V ℂ} {o : V} {k : V → ℂ} {a : ℝ} {pos : ι → V}
    {δ B K : ℝ} (h : IsPassive A o k a) (hpos : Function.Injective pos) (hB : 2 ≤ B)
    (hK : 1 ≤ K) (I : Finset ι) {θ : ι → ℝ} (hθ : ∀ j, |θ j| ≤ 1)
    (ht : pinT A pos o k a δ θ ≠ 0)
    (hY : ∀ i j, ‖pinY A pos δ θ i j‖ ^ 2 ≤
      K * ((1 + ‖pinY A pos δ θ i i‖) * (1 + ‖pinY A pos δ θ j j‖)))
    (hlow : lmarginal (fun _ => jitter) I (fun θ => ‖pinT A pos o k a δ θ‖ₑ ^ 2) θ *
      (ENNReal.ofReal (K ^ I.card)⁻¹ *
        ENNReal.ofReal (minorMax (pinY A pos δ θ) I ^ (1 - 1 / B))) ≤
          ‖pinT A pos o k a δ θ‖ₑ ^ 2)
    (hhigh : minorMax (pinY A pos δ θ) I ≤ (K ^ I.card) ^ B) :
    ‖minor (pinM A pos o k δ θ) I‖ ≤ (100 * K ^ 2 * (Fintype.card ι + 1)) ^ I.card *
      ∏ i ∈ I, Real.sqrt (1 + ‖pinY A pos δ θ i i‖) := by
  have hB0 : 0 < B := by linarith
  have hK0 : 0 < K := by linarith
  have hle : ∀ θ, ENNReal.ofReal (‖pinT A pos o k a δ θ‖ ^ 2) = ‖pinT A pos o k a δ θ‖ₑ ^ 2 :=
    fun θ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hlb := minors_lower_aux δ h hpos I θ hθ ht
  simp only [hle] at hlb
  have hdet := minors_det_bound hK hY I
  have hL1 : 1 ≤ minorMax (pinY A pos δ θ) I := minors_one_le_max _ _
  set L := minorMax (pinY A pos δ θ) I with hLdef
  set m := I.card with hm
  set M := ‖minor (pinM A pos o k δ θ) I‖ with hMdef
  have hM0 : 0 ≤ M := norm_nonneg _
  have htp : 0 < ‖pinT A pos o k a δ θ‖ ^ 2 := by
    have := norm_pos_iff.2 ht
    positivity
  have hL0 : 0 < L := by linarith
  have hLs : 0 < L ^ (1 - 1 / B) := Real.rpow_pos_of_pos hL0 _
  have hKm : 0 < K ^ m := by positivity
  have h1 : ‖pinT A pos o k a δ θ‖ ^ 2 * M ^ 2 * ((K ^ m)⁻¹ * L ^ (1 - 1 / B)) ≤
      27 ^ m * L ^ 2 * ‖pinT A pos o k a δ θ‖ ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (p := 27 ^ m * L ^ 2) (by positivity), hle,
      ENNReal.ofReal_mul (p := (K ^ m)⁻¹) (by positivity)]
    refine (mul_le_mul_left hlb _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right hlow _
  have h2 : M ^ 2 * ((K ^ m)⁻¹ * L ^ (1 - 1 / B)) ≤ 27 ^ m * L ^ 2 :=
    le_of_mul_le_mul_right (by linarith) htp
  have h3 : L ^ (1 / B) ≤ K ^ m := by
    have := Real.rpow_le_rpow hL0.le hhigh (by positivity : 0 ≤ 1 / B)
    rwa [← Real.rpow_mul hKm.le, mul_one_div_cancel hB0.ne', Real.rpow_one] at this
  have h4 : L = L ^ (1 - 1 / B) * L ^ (1 / B) := by
    rw [← Real.rpow_add hL0, sub_add_cancel, Real.rpow_one]
  have h5 : 27 ^ m * L ^ 2 ≤ 27 ^ m * L * K ^ m * L ^ (1 - 1 / B) := by
    have e : 27 ^ m * L ^ 2 = 27 ^ m * L * L ^ (1 - 1 / B) * L ^ (1 / B) := by
      rw [mul_assoc (27 ^ m * L), ← h4]
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 27 ^ m * L * L ^ (1 - 1 / B))
    linarith
  have h6 : M ^ 2 * (K ^ m)⁻¹ ≤ 27 ^ m * L * K ^ m :=
    le_of_mul_le_mul_right (by linarith) hLs
  have h7 : M ^ 2 ≤ 27 ^ m * L * K ^ m * K ^ m := by
    rwa [← div_eq_mul_inv, div_le_iff₀ hKm] at h6
  have hsq0 : ∀ i, 0 ≤ 1 + ‖pinY A pos δ θ i i‖ := fun i => by positivity
  have hprod : (∏ i ∈ I, Real.sqrt (1 + ‖pinY A pos δ θ i i‖)) ^ 2 =
      ∏ i ∈ I, (1 + ‖pinY A pos δ θ i i‖) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (hsq0 i)
  have hP0 : 0 ≤ ∏ i ∈ I, (1 + ‖pinY A pos δ θ i i‖) := Finset.prod_nonneg fun i _ => hsq0 i
  refine (sq_le_sq₀ hM0 (by positivity)).1 ?_
  rw [mul_pow, hprod]
  have h8 : M ^ 2 ≤ (27 * (K * Fintype.card ι) * K * K) ^ m *
      ∏ i ∈ I, (1 + ‖pinY A pos δ θ i i‖) := by
    refine h7.trans ?_
    calc 27 ^ m * L * K ^ m * K ^ m ≤ 27 ^ m * ((K * Fintype.card ι) ^ m *
          ∏ i ∈ I, (1 + ‖pinY A pos δ θ i i‖)) * K ^ m * K ^ m := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, mul_pow]; ring
  refine h8.trans (mul_le_mul_of_nonneg_right ?_ hP0)
  rw [← pow_mul, mul_comm m 2, pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  have hn : (0 : ℝ) ≤ Fintype.card ι := by positivity
  generalize (Fintype.card ι : ℝ) = n at *
  have hK3 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have e1 : 27 * (K * n) * K * K = 27 * n * K ^ 3 := by ring
  have e2 : (100 * K ^ 2 * (n + 1)) ^ 2 = 10000 * (n + 1) ^ 2 * K ^ 4 := by ring
  rw [e1, e2]
  refine mul_le_mul ?_ hK3 (by positivity) (by positivity)
  nlinarith

/-- The constants of the exceptional set. -/
private theorem minors_numbers {n B η X : ℝ} (hn : 1 ≤ n) (hB : 4 ≤ B) (hη0 : 0 < η)
    (hη : η < 1 / 2) (hX : X = 100 * n * B / η) :
    40 ≤ X ^ 4 ∧ n * (3 * B / X ^ 4) ≤ 1 ∧ n * (3 * B / (X ^ 4) ^ (B - 1)) ≤ 1 ∧
      (n ^ 2 + n) * (7000 / X ^ 4) + 2 * (n * (3 * B / X ^ 4)) ≤ η ∧
      2 * (n * (3 * B / (X ^ 4) ^ (B - 1))) ≤ Real.exp (-B) := by
  have hXη : X * η = 100 * (n * B) := by
    rw [hX]
    field_simp
  have hnB : 4 * n ≤ n * B := by nlinarith
  have hX1 : 800 ≤ X := by nlinarith
  have hX0 : 0 < X := by linarith
  have hX2 : 640000 ≤ X ^ 2 := by nlinarith
  have hX4 : X ^ 2 * 640000 ≤ X ^ 4 := by nlinarith
  have hX4' : X * 640000 ≤ X ^ 4 := by nlinarith
  have hXp : 0 < X ^ 4 := by positivity
  have hnX : 400 * n ≤ X * η := by linarith
  have hnX2 : (400 * n) ^ 2 ≤ (X * η) ^ 2 := by gcongr
  have hηX : X * η ≤ X := by nlinarith
  have hexp : (X ^ 4) ^ (B - 1) = X ^ (4 * (B - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    norm_num
  have hbig : X * Real.exp B ≤ (X ^ 4) ^ (B - 1) := by
    have hXe : Real.exp 1 ≤ X := by
      have := (abs_le.1 (Real.abs_exp_sub_one_le (x := 1) (by simp))).2
      rw [abs_one] at this
      linarith
    calc X * Real.exp B ≤ X * X ^ B := by
          refine mul_le_mul_of_nonneg_left ?_ hX0.le
          calc Real.exp B = Real.exp 1 ^ B := by rw [← Real.exp_mul, one_mul]
            _ ≤ X ^ B := Real.rpow_le_rpow (Real.exp_pos 1).le hXe (by linarith)
      _ = X ^ (1 + B) := by rw [Real.rpow_add hX0, Real.rpow_one]
      _ ≤ X ^ (4 * (B - 1)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = _ := hexp.symm
  have hZ : 0 < (X ^ 4) ^ (B - 1) := Real.rpow_pos_of_pos hXp _
  have hlast : 2 * (n * (3 * B / (X ^ 4) ^ (B - 1))) ≤ Real.exp (-B) := by
    have e : 2 * (n * (3 * B / (X ^ 4) ^ (B - 1))) = 6 * (n * B) / (X ^ 4) ^ (B - 1) := by ring
    rw [e, div_le_iff₀ hZ, Real.exp_neg]
    have h1 : 6 * (n * B) ≤ X := by linarith
    calc 6 * (n * B) ≤ X := h1
      _ = (Real.exp B)⁻¹ * (X * Real.exp B) := by
          rw [mul_comm X, inv_mul_cancel_left₀ (Real.exp_pos B).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hbig (by positivity)
  refine ⟨by linarith, ?_, ?_, ?_, hlast⟩
  · rw [mul_div_assoc', div_le_one hXp]
    linarith
  · have : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h0 : 0 ≤ n * (3 * B / (X ^ 4) ^ (B - 1)) := by positivity
    linarith
  · have e : (n ^ 2 + n) * (7000 / X ^ 4) + 2 * (n * (3 * B / X ^ 4)) =
        (7000 * (n ^ 2 + n) + 6 * (n * B)) / X ^ 4 := by ring
    rw [e, div_le_iff₀ hXp]
    have h1 : n ≤ n ^ 2 := by nlinarith
    have h2 : 14000 * n ^ 2 ≤ X ^ 2 * η := by
      have : (X * η) ^ 2 ≤ X ^ 2 * η * (1 / 2) := by
        have : 0 ≤ X ^ 2 * η := by positivity
        nlinarith
      nlinarith
    have h3 : X ^ 2 * η * 640000 ≤ η * X ^ 4 := by nlinarith
    have h4 : X * η * 640000 ≤ η * X ^ 4 := by nlinarith
    linarith

/-- The exceptional set of the entry bounds and of (47.8) [eq:P58]. -/
private theorem minors_bad [Nonempty ι] {A : Matrix V V ℂ} {o : V} {k : V → ℂ} {a : ℝ}
    {pos : ι → V} {δ B η q₀ K : ℝ} (h : IsPassive A o k a) (hpos : Function.Injective pos)
    (hB : 4 ≤ B) (hη0 : 0 < η) (hη : η < 1 / 2) (hq : 0 < q₀)
    (hKdef : K = (100 * Fintype.card ι * B / η) ^ 4) :
    ∃ Bad : Set (ι → ℝ), MeasurableSet Bad ∧
      ∫⁻ θ in Bad, ‖pinT A pos o k a δ θ‖ₑ ^ 2 ∂cubeLaw ι ≤
        ENNReal.ofReal η * ∫⁻ θ, ‖pinT A pos o k a δ θ‖ₑ ^ 2 ∂cubeLaw ι +
          ENNReal.ofReal (Real.exp (-B)) ∧
      ∀ θ ∉ Bad, (∀ i j, ‖pinY A pos δ θ i j‖ ^ 2 ≤
          K * ((1 + ‖pinY A pos δ θ i i‖) * (1 + ‖pinY A pos δ θ j j‖))) ∧
        (‖pinResp A pos o δ θ‖ ≤ q₀ → ∀ i, ‖pinU A pos o δ θ i‖ ^ 2 ≤
          K * q₀ * (1 + ‖pinY A pos δ θ i i‖)) ∧
        ∀ I : Finset ι, ‖minor (pinM A pos o k δ θ) I‖ ≤
          (100 * K ^ 2 * (Fintype.card ι + 1)) ^ I.card *
            ∏ i ∈ I, Real.sqrt (1 + ‖pinY A pos δ θ i i‖) := by
  have hB0 : 0 < B := by linarith
  have hB2 : 2 ≤ B := by linarith
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨hK40, hx1, hz1, hrel, habs⟩ := minors_numbers hn1 hB hη0 hη rfl
  rw [← hKdef] at hK40 hx1 hz1 hrel habs
  have hK0 : 0 < K := by linarith
  have hGm := minors_meas_G A pos δ
  have hYm : ∀ i j, Measurable fun θ : ι → ℝ => pinY A pos δ θ i j := fun i j => by
    simp only [pinY, Matrix.of_apply]
    exact (hGm _ _).const_mul _
  have hUm : ∀ i, Measurable fun θ : ι → ℝ => pinU A pos o δ θ i := fun i =>
    (hGm _ _).const_mul _
  have hgm : Measurable fun θ : ι → ℝ => pinResp A pos o δ θ := (hGm _ _).const_mul _
  have htm : Measurable fun θ : ι → ℝ => pinT A pos o k a δ θ :=
    (Finset.measurable_fun_sum _ fun v _ => (hGm o v).mul_const _).const_mul _
  set τ : (ι → ℝ) → ℝ≥0∞ := fun θ => ‖pinT A pos o k a δ θ‖ₑ ^ 2 with hτdef
  have hτm : Measurable τ := htm.eNorm.pow_const _
  have hτ1 : ∀ θ, τ θ ≤ 1 := fun θ => by
    refine pow_le_one₀ zero_le ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (pinT_le_one h pos δ θ).1
  have hXm : ∀ I : Finset ι, Measurable fun θ : ι → ℝ =>
      ENNReal.ofReal (minorMax (pinY A pos δ θ) I ^ (1 - 1 / B)) := fun I =>
    ((minors_meas_max A pos δ I).pow_const _).ennreal_ofReal
  have hcube : MeasurableSet {θ : ι → ℝ | ∀ j, |θ j| ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le (by fun_prop) measurable_const
  have htne : MeasurableSet {θ : ι → ℝ | pinT A pos o k a δ θ ≠ 0} :=
    (measurableSet_eq_fun htm measurable_const).compl
  set ν : Measure (ι → ℝ) := (cubeLaw ι).withDensity τ with hν
  have hνS : ∀ S, MeasurableSet S → ν S = ∫⁻ θ in S, τ θ ∂cubeLaw ι := fun S hS =>
    withDensity_apply _ hS
  set Ω : Set (ι → ℝ) := {θ | ∀ j, |θ j| ≤ 1} ∩ {θ | pinT A pos o k a δ θ ≠ 0} with hΩ
  have hΩm : MeasurableSet Ω := hcube.inter htne
  set E : ι × ι → Set (ι → ℝ) := fun ij => Ω ∩
    {θ | K * ((1 + ‖pinY A pos δ θ ij.1 ij.1‖) * (1 + ‖pinY A pos δ θ ij.2 ij.2‖)) <
      ‖pinY A pos δ θ ij.1 ij.2‖ ^ 2} with hE
  have hEm : ∀ ij, MeasurableSet (E ij) := fun ij => hΩm.inter (measurableSet_lt
    ((((hYm _ _).norm.const_add _).mul ((hYm _ _).norm.const_add _)).const_mul _)
    ((hYm _ _).norm.pow_const _))
  set F : ι → Set (ι → ℝ) := fun i => Ω ∩ ({θ | ‖pinResp A pos o δ θ‖ ≤ q₀} ∩
    {θ | K * q₀ * (1 + ‖pinY A pos δ θ i i‖) < ‖pinU A pos o δ θ i‖ ^ 2}) with hF
  have hFm : ∀ i, MeasurableSet (F i) := fun i => hΩm.inter
    ((measurableSet_le hgm.norm measurable_const).inter (measurableSet_lt
      (((hYm _ _).norm.const_add _).const_mul _) ((hUm _).norm.pow_const _)))
  set G : Finset ι → Set (ι → ℝ) := fun I => {θ | τ θ < lmarginal (fun _ => jitter) I τ θ *
    (ENNReal.ofReal (K ^ I.card)⁻¹ *
      ENNReal.ofReal (minorMax (pinY A pos δ θ) I ^ (1 - 1 / B)))} with hG
  set H : Finset ι → Set (ι → ℝ) := fun I =>
    {θ | (K ^ I.card) ^ B < minorMax (pinY A pos δ θ) I} with hH
  have hHm : ∀ I, MeasurableSet (H I) := fun I =>
    measurableSet_lt measurable_const (minors_meas_max A pos δ I)
  set P : Finset (Finset ι) := (Finset.univ : Finset ι).powerset.erase ∅ with hP
  have hmΩ : ν Ωᶜ = 0 := by
    rw [hνS _ hΩm.compl]
    rw [← lintegral_indicator hΩm.compl]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [minors_ae_cube ι] with θ hθ
    by_cases ht : pinT A pos o k a δ θ = 0
    · simp [Set.indicator, hτdef, ht]
    · exact Set.indicator_of_notMem (fun hc : θ ∈ Ωᶜ => hc ⟨hθ, ht⟩) _
  have hmE : ∀ ij, ν (E ij) ≤ ENNReal.ofReal (7000 / K) * ν Set.univ := fun ij => by
    rw [hνS _ (hEm ij), hνS _ MeasurableSet.univ, Measure.restrict_univ]
    refine minors_set_mass hpos hK40 (hEm ij) ij.1 (fun θ hθ => ⟨hθ.1.1 _, hθ.1.2⟩)
      (fun θ hθ x hx => ?_) htm
    have hx1 : |x| ≤ 1 := by simpa using hx.1.1 ij.1
    exact minors_entry_close h hpos hK40 ij.1 ij.2 (hθ.1.1 _) hx1 hθ.1.2 hx.1.2 hθ.2 hx.2
  have hmF : ∀ i, ν (F i) ≤ ENNReal.ofReal (7000 / K) * ν Set.univ := fun i => by
    rw [hνS _ (hFm i), hνS _ MeasurableSet.univ, Measure.restrict_univ]
    refine minors_set_mass hpos hK40 (hFm i) i (fun θ hθ => ⟨hθ.1.1 _, hθ.1.2⟩)
      (fun θ hθ x hx => ?_) htm
    exact minors_col_close h hpos hK40 hq i hθ.1.2 hx.1.2 hθ.2.1 hx.2.1 hθ.2.2
  have hmG : ∀ I, MeasurableSet (G I) ∧
      ν (G I) ≤ ENNReal.ofReal ((3 * B / K) ^ I.card) * ν Set.univ := fun I => by
    obtain ⟨h1, h2⟩ := minors_low_mass A hpos δ (κ := (K ^ I.card)⁻¹) hB2 (by positivity) I hτm
      hτ1 (hXm I)
    refine ⟨h1, ?_⟩
    rw [hνS _ h1, hνS _ MeasurableSet.univ, Measure.restrict_univ,
      show (3 * B / K) ^ I.card = (K ^ I.card)⁻¹ * (3 * B) ^ I.card by rw [div_pow]; ring]
    exact h2
  have hmH : ∀ I, ν (H I) ≤ ENNReal.ofReal ((3 * B / K ^ (B - 1)) ^ I.card) := fun I => by
    rw [hνS _ (hHm I)]
    refine (setLIntegral_mono measurable_const fun θ _ => hτ1 θ).trans ?_
    rw [setLIntegral_const, one_mul]
    refine (minors_high_mass A hpos δ hB2 (by positivity) I (hXm I)).trans (le_of_eq ?_)
    have e : ((K ^ I.card) ^ B) ^ (1 - 1 / B) = (K ^ (B - 1)) ^ I.card := by
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hK0.le, ← Real.rpow_mul hK0.le]
      congr 1
      field_simp
    rw [e, div_pow]
  refine ⟨Ωᶜ ∪ (⋃ ij, E ij) ∪ (⋃ i, F i) ∪ ⋃ I ∈ P, (G I ∪ H I), ?_, ?_, ?_⟩
  · exact ((hΩm.compl.union (MeasurableSet.iUnion hEm)).union (MeasurableSet.iUnion hFm)).union
      (Finset.measurableSet_biUnion _ fun I _ => (hmG I).1.union (hHm I))
  · have hmeas : MeasurableSet (Ωᶜ ∪ (⋃ ij, E ij) ∪ (⋃ i, F i) ∪ ⋃ I ∈ P, (G I ∪ H I)) :=
      ((hΩm.compl.union (MeasurableSet.iUnion hEm)).union (MeasurableSet.iUnion hFm)).union
        (Finset.measurableSet_biUnion _ fun I _ => (hmG I).1.union (hHm I))
    have huniv : ∫⁻ θ, τ θ ∂cubeLaw ι = ν Set.univ := by
      rw [hνS _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← hνS _ hmeas, huniv]
    set W := ν Set.univ with hW
    have hsE : ν (⋃ ij, E ij) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) ^ 2 * (7000 / K)) * W := by
      refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun ij _ => hmE ij).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity), ← mul_assoc, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_natCast, sq]
      push_cast
      exact le_rfl
    have hsF : ν (⋃ i, F i) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * (7000 / K)) * W := by
      refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ => hmF i).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
        ← mul_assoc, ENNReal.ofReal_natCast]
    have hsum : ∀ x : ℝ, 0 ≤ x → Fintype.card ι * x ≤ 1 →
        ∑ I ∈ P, ENNReal.ofReal (x ^ I.card) ≤ ENNReal.ofReal (2 * (Fintype.card ι * x)) :=
      fun x hx hx1 => by
        rw [← ENNReal.ofReal_sum_of_nonneg fun I _ => by positivity]
        exact ENNReal.ofReal_le_ofReal (minors_sum_card hx hx1)
    have hsGH : ν (⋃ I ∈ P, (G I ∪ H I)) ≤
        ENNReal.ofReal (2 * (Fintype.card ι * (3 * B / K))) * W +
          ENNReal.ofReal (Real.exp (-B)) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun I _ => (measure_union_le _ _).trans
        (add_le_add (hmG I).2 (hmH I))).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      refine add_le_add (mul_le_mul_left (hsum _ (by positivity) hx1) _) ?_
      exact (hsum _ (by positivity) hz1).trans (ENNReal.ofReal_le_ofReal habs)
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add hmΩ.le hsE)) hsF)) hsGH).trans ?_)
    rw [zero_add, ← add_assoc, ← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    linarith
  · intro θ hθ
    simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists, Set.mem_compl_iff,
      not_not] at hθ
    obtain ⟨⟨⟨hθΩ, hθE⟩, hθF⟩, hθG⟩ := hθ
    have hY : ∀ i j, ‖pinY A pos δ θ i j‖ ^ 2 ≤
        K * ((1 + ‖pinY A pos δ θ i i‖) * (1 + ‖pinY A pos δ θ j j‖)) := fun i j =>
      not_lt.1 fun hc => hθE (i, j) ⟨hθΩ, hc⟩
    refine ⟨hY, fun hg i => not_lt.1 fun hc => hθF i ⟨hθΩ, hg, hc⟩, fun I => ?_⟩
    by_cases hI : I = ∅
    · subst hI
      simp [minors_empty]
    · have hIP : I ∈ P := Finset.mem_erase.2 ⟨hI, Finset.mem_powerset.2 (Finset.subset_univ I)⟩
      obtain ⟨h1, h2⟩ := hθG I hIP
      exact minors_good h hpos hB2 (by linarith) I hθΩ.1 hθΩ.2 hY (not_lt.1 h1) (not_lt.1 h2)

/-- The entry bounds of §47.3 [sub:incident-3] and (47.8) [eq:P58], outside a set of small mass of
the measure `|t|² dθ`. Here `K = (C n B/η)⁴`, `P₁ = C K² (n + 1)` and `L_i = 1 + |Y_ii|`. -/
theorem pin_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ (V ι : Type) [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (A : Matrix V V ℂ) (o : V) (k : V → ℂ) (a : ℝ) (pos : ι → V)
    (δ B η q₀ : ℝ), IsPassive A o k a → Function.Injective pos → 0 < δ → 4 ≤ B → 0 < η →
    η < 1 / 2 → 0 < q₀ →
    let K := (C * Fintype.card ι * B / η) ^ 4
    let P₁ := C * K ^ 2 * (Fintype.card ι + 1)
    let Y := pinY A pos δ
    ∃ Bad : Set (ι → ℝ), MeasurableSet Bad ∧
      ∫ θ in Bad, ‖pinT A pos o k a δ θ‖ ^ 2 ∂cubeLaw ι ≤
        η * ∫ θ, ‖pinT A pos o k a δ θ‖ ^ 2 ∂cubeLaw ι + Real.exp (-B) ∧
      ∀ θ ∉ Bad, (∀ i j, ‖Y θ i j‖ ^ 2 ≤ K * ((1 + ‖Y θ i i‖) * (1 + ‖Y θ j j‖))) ∧
        (‖pinResp A pos o δ θ‖ ≤ q₀ → ∀ i, ‖pinU A pos o δ θ i‖ ^ 2 ≤
          K * q₀ * (1 + ‖Y θ i i‖)) ∧
        ∀ I : Finset ι, ‖minor (pinM A pos o k δ θ) I‖ ≤
          P₁ ^ I.card * ∏ i ∈ I, Real.sqrt (1 + ‖Y θ i i‖) := by
  refine ⟨100, by norm_num, ?_⟩
  intro V ι _ _ _ _ _ A o k a pos δ B η q₀ h hpos _ hB hη0 hη hq K P₁ Y
  obtain ⟨Bad, hm, hmass, hgood⟩ := minors_bad (δ := δ) h hpos hB hη0 hη hq
    (rfl : K = (100 * Fintype.card ι * B / η) ^ 4)
  refine ⟨Bad, hm, ?_, hgood⟩
  have htm : Measurable fun θ : ι → ℝ => pinT A pos o k a δ θ :=
    (Finset.measurable_fun_sum _ fun v _ =>
      (minors_meas_G A pos δ o v).mul_const _).const_mul _
  have hconv : ∀ μ : Measure (ι → ℝ), ∫ θ, ‖pinT A pos o k a δ θ‖ ^ 2 ∂μ =
      (∫⁻ θ, ‖pinT A pos o k a δ θ‖ₑ ^ 2 ∂μ).toReal := fun μ => by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun θ => by positivity)
      (htm.norm.pow_const 2).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun θ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hfin : ∫⁻ θ, ‖pinT A pos o k a δ θ‖ₑ ^ 2 ∂cubeLaw ι ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    refine (lintegral_mono (g := fun _ => 1) fun θ => ?_).trans (by simp)
    refine pow_le_one₀ zero_le ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (pinT_le_one h pos δ θ).1
  rw [hconv, hconv]
  have h1 := ENNReal.toReal_mono (by finiteness) hmass
  rwa [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hη0.le, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1

end AndersonEdge.Incident
