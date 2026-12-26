module

public import AndersonEdge.Cuts.Operator

/-!
# Cut identities and the local bilinear estimate

The cutoff identities (4.9) [fmm:cuts] for a general inner operator, which gives also
(10.7) [disp:two-cuts:7], the bilinear estimate (4.10) [fmm:bilinear] with a source, and the bound
(4.11) [fmm:pieces] of one summand. All statements hold sample by sample.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- The commutator `[K, φ] = K φ - φ K`, §4.4 [ext:3.4]. -/
def cutComm {n : Type*} (K : Matrix n n ℂ) (φ : n → ℝ) : Matrix n n ℂ :=
  Matrix.of fun x y => K x y * ((φ y - φ x : ℝ) : ℂ)

/-- A cutoff with values in `[0, 1]` and increments at most `Λ / L` along the edges of the torus,
§4.4 [ext:3.4]. -/
def IsCut {l : ℕ} [NeZero l] (L : ℕ) (Λ : ℝ) (φ : Site l → ℝ) : Prop :=
  (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ ∀ x y, hopping l x y ≠ 0 → |φ x - φ y| ≤ Λ / L

/-! ### The two identities -/

/-- The commutator with the multiplication operator of `φ`, §4.4 [ext:3.4]. -/
private theorem commutator_eq {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ)
    (φ : n → ℝ) : cutComm K φ = K * Matrix.diagonal (fun x => (φ x : ℂ)) -
      Matrix.diagonal (fun x => (φ x : ℂ)) * K := by
  ext x y
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [cutComm, Matrix.of_apply]
  push_cast
  ring

/-- A matrix on `D` extended by zero acts on the restriction to `D`. -/
private theorem commutator_extend_mulVec {n : Type*} [Fintype n] [DecidableEq n] {D : Finset n}
    (M : Matrix D D ℂ) (v : n → ℂ) (a : n) :
    (extendOn M).mulVec v a =
      if h : a ∈ D then M.mulVec (fun c : D => v c) ⟨a, h⟩ else 0 := by
  split_ifs with h
  · simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ D), ← Finset.sum_coe_sort D]
    · refine Finset.sum_congr rfl fun c _ => ?_
      simp [extendOn, h, c.property]
    · intro c _ hc
      simp [extendOn, hc]
  · refine Finset.sum_eq_zero fun c _ => ?_
    simp [extendOn, h]

/-- `K_D φ = K φ` on `D`, inverted: the step before (4.9) [fmm:cuts]. -/
private theorem commutator_inner {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    {D : Finset n} {M : Matrix D D ℂ} (hM : IsUnit M.det) {φ : n → ℝ} (hφ : ∀ x ∉ D, φ x = 0)
    (hMK : ∀ x y : D, φ y ≠ 0 → M x y = K x y) :
    extendOn M⁻¹ * K * Matrix.diagonal (fun x => (φ x : ℂ)) =
      Matrix.diagonal (fun x => (φ x : ℂ)) := by
  ext a b
  rw [Matrix.mul_diagonal]
  by_cases hb : φ b = 0
  · by_cases hab : a = b
    · subst hab
      simp [hb]
    · simp [hb, hab]
  · have hbD : b ∈ D := by_contra fun h => hb (hφ b h)
    have h1 : (extendOn M⁻¹ * K) a b = (extendOn M⁻¹).mulVec (fun c => K c b) a := rfl
    rw [h1, commutator_extend_mulVec]
    split_ifs with ha
    · have h2 : (fun c : D => K c b) = fun c => M c ⟨b, hbD⟩ := by
        funext c
        exact (hMK c ⟨b, hbD⟩ hb).symm
      have h3 : M⁻¹.mulVec (fun c => M c ⟨b, hbD⟩) ⟨a, ha⟩ = (M⁻¹ * M) ⟨a, ha⟩ ⟨b, hbD⟩ := rfl
      rw [h2, h3, Matrix.nonsing_inv_mul M hM]
      by_cases hab : a = b
      · subst hab
        simp
      · rw [Matrix.one_apply_ne (fun e => hab (congrArg Subtype.val e)),
          Matrix.diagonal_apply_ne _ hab, zero_mul]
    · have hab : a ≠ b := fun e => ha (e ▸ hbD)
      rw [Matrix.diagonal_apply_ne _ hab, zero_mul]

/-- The first cut of (4.9) [fmm:cuts] with its direct term, for any invertible matrix `M` on `D`
that has the entries of `K` in the columns where `φ ≠ 0`. -/
theorem cut_first {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ} {D : Finset n}
    {M : Matrix D D ℂ} (hK : IsUnit K.det) (hM : IsUnit M.det) {φ : n → ℝ}
    (hφ : ∀ x ∉ D, φ x = 0) (hMK : ∀ x y : D, φ y ≠ 0 → M x y = K x y) (x y : n) :
    (φ x : ℂ) * K⁻¹ x y =
      extendOn M⁻¹ x y * φ y + (extendOn M⁻¹ * cutComm K φ * K⁻¹) x y := by
  have h1 := commutator_inner (K := K) hM hφ hMK
  have h2 : extendOn M⁻¹ * cutComm K φ * K⁻¹ =
      Matrix.diagonal (fun x => (φ x : ℂ)) * K⁻¹ -
        extendOn M⁻¹ * Matrix.diagonal (fun x => (φ x : ℂ)) := by
    rw [commutator_eq, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc (extendOn M⁻¹) K, h1,
      ← Matrix.mul_assoc (extendOn M⁻¹) _ K, Matrix.mul_nonsing_inv_cancel_right _ _ hK]
  rw [h2, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- (4.9) [fmm:cuts] and (10.7) [disp:two-cuts:7]. `K'` is any matrix with the entries of `K` in the
rows and columns where `ψ ≠ 0`. -/
theorem cut_two {n : Type*} [Fintype n] [DecidableEq n] {K K' : Matrix n n ℂ} {D : Finset n}
    {M : Matrix D D ℂ} (hK : IsUnit K.det) (hK' : IsUnit K'.det) (hM : IsUnit M.det)
    {φ ψ : n → ℝ} (hφ : ∀ x ∉ D, φ x = 0) (hMK : ∀ x y : D, φ y ≠ 0 → M x y = K x y)
    (hψ : ∀ x y, ψ x ≠ 0 ∨ ψ y ≠ 0 → K' x y = K x y)
    (hφψ : ∀ x y, K x y ≠ 0 → φ x ≠ φ y → ψ y = 0) {x y : n} (hx : φ x = 1) (hy : φ y = 0)
    (hy' : ψ y = 1) :
    K⁻¹ x y = -(extendOn M⁻¹ * cutComm K φ * K⁻¹ * cutComm K ψ * K'⁻¹) x y := by
  have h1 : K⁻¹ x y = (extendOn M⁻¹ * cutComm K φ * K⁻¹) x y := by
    have := cut_first hK hM hφ hMK x y
    rwa [hx, hy, Complex.ofReal_one, one_mul, Complex.ofReal_zero, mul_zero, zero_add] at this
  set Ψ : Matrix n n ℂ := Matrix.diagonal fun x => (ψ x : ℂ) with hΨ
  have hΨK : Ψ * K = Ψ * K' := by
    ext a b
    rw [hΨ, Matrix.diagonal_mul, Matrix.diagonal_mul]
    by_cases ha : ψ a = 0
    · simp [ha]
    · rw [hψ a b (Or.inl ha)]
  have hCΨ : cutComm K φ * Ψ = 0 := by
    ext a b
    rw [hΨ, Matrix.mul_diagonal]
    simp only [cutComm, Matrix.of_apply, Matrix.zero_apply]
    by_cases hK0 : K a b = 0
    · simp [hK0]
    by_cases hab : φ a = φ b
    · simp [hab]
    simp [hφψ a b hK0 hab]
  have hR : K⁻¹ * Ψ = Ψ * K'⁻¹ - K⁻¹ * cutComm K ψ * K'⁻¹ := by
    have e1 : K⁻¹ * (K * Ψ) * K'⁻¹ = Ψ * K'⁻¹ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul K hK, Matrix.one_mul]
    have e2 : K⁻¹ * (Ψ * K) * K'⁻¹ = K⁻¹ * Ψ := by
      rw [hΨK, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hK']
    rw [commutator_eq K ψ, ← hΨ, Matrix.mul_sub, Matrix.sub_mul, e1, e2, sub_sub_cancel]
  have h2 : extendOn M⁻¹ * cutComm K φ * K⁻¹ * Ψ =
      -(extendOn M⁻¹ * cutComm K φ * K⁻¹ * cutComm K ψ * K'⁻¹) := by
    rw [Matrix.mul_assoc _ K⁻¹, hR, Matrix.mul_sub, ← Matrix.mul_assoc _ Ψ,
      Matrix.mul_assoc (extendOn M⁻¹) (cutComm K φ) Ψ, hCΨ, Matrix.mul_zero, Matrix.zero_mul,
      zero_sub]
    simp only [Matrix.mul_assoc]
  have h3 : (extendOn M⁻¹ * cutComm K φ * K⁻¹ * Ψ) x y =
      (extendOn M⁻¹ * cutComm K φ * K⁻¹) x y := by
    rw [hΨ, Matrix.mul_diagonal, hy', Complex.ofReal_one, mul_one]
  rw [h1, ← h3, h2, Matrix.neg_apply]

/-! ### Distances, cutoffs and entries on the torus -/

/-- A residue difference equal to one unit, or zero, has cyclic distance at most one. -/
private theorem commutator_unit_step {l : ℕ} [NeZero l] {a b : ZMod l}
    (h : b - a = 1 ∨ a - b = 1 ∨ b = a) : cyclicDist a b ≤ 1 := by
  have h1 : (1 : ZMod l).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  unfold cyclicDist
  rcases h with h | h | h
  · exact min_le_of_right_le (h ▸ h1)
  · exact min_le_of_left_le (h ▸ h1)
  · simp [h]

/-- A step of the hopping has length at most one. -/
private theorem commutator_step {l : ℕ} [NeZero l] {x y : Site l} (h : hopping l x y ≠ 0) :
    torusDist x y ≤ 1 := by
  have h2 : y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1) := by
    by_contra hc
    simp only [not_or] at hc
    exact h (by simp [hopping, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2])
  rcases h2 with rfl | rfl | rfl | rfl <;>
    exact max_le (commutator_unit_step (by simp)) (commutator_unit_step (by simp))

/-- The triangle inequality for the torus distance. -/
private theorem commutator_tri {l : ℕ} [NeZero l] (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have c : ∀ a b : ZMod l, cyclicDist a b = (a - b).valMinAbs.natAbs := by
    intro a b
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have h : ∀ a b d : ZMod l, cyclicDist a d ≤ cyclicDist a b + cyclicDist b d := by
    intro a b d
    simp only [c]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- The torus distance is symmetric. -/
private theorem commutator_symm {l : ℕ} (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- Neighbouring sites have distances to `c` that differ by at most one. -/
private theorem commutator_dist_step {l : ℕ} [NeZero l] {x y : Site l} (h : hopping l x y ≠ 0)
    (c : Site l) : |(torusDist x c : ℝ) - torusDist y c| ≤ 1 := by
  have h1 := commutator_step h
  have a1 := commutator_tri x y c
  have a2 := commutator_tri y x c
  rw [commutator_symm y x] at a2
  have b1 : (torusDist x c : ℝ) ≤ 1 + torusDist y c := by exact_mod_cast a1.trans (by omega)
  have b2 : (torusDist y c : ℝ) ≤ 1 + torusDist x c := by exact_mod_cast a2.trans (by omega)
  rw [abs_le]
  constructor <;> linarith

/-- A truncated linear function of the distance is a cutoff. -/
private theorem commutator_ramp {l : ℕ} [NeZero l] {L : ℕ} {Λ : ℝ} (c : Site l) (a : ℝ) {w : ℝ}
    (hw : 0 < w) (hwL : 1 / w ≤ Λ / L) :
    IsCut L Λ (fun z => max 0 (min 1 ((a - torusDist z c) / w))) := by
  refine ⟨fun z => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun x y h => ?_⟩
  have hd := commutator_dist_step h c
  have key : |(a - torusDist x c) / w - (a - torusDist y c) / w| ≤ 1 / w := by
    rw [← sub_div, abs_div, abs_of_pos hw, sub_sub_sub_cancel_left, abs_sub_comm]
    exact div_le_div_of_nonneg_right hd hw.le
  refine (abs_max_sub_max_le_max _ _ _ _).trans (le_trans (max_le ?_ ?_) hwL)
  · rw [sub_self, abs_zero]
    positivity
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ key)
    rw [sub_self, abs_zero]
    positivity

/-- A step of the hopping has total weight at most four from any site. -/
private theorem commutator_row {l : ℕ} [NeZero l] (x : Site l) : ∑ y, ‖hopping l x y‖ ≤ 4 := by
  have h (a : Site l) : ∑ y, ‖(if y = a then (1 : ℂ) else 0)‖ = 1 := by
    simp [apply_ite]
  calc _ ≤ ∑ y, (‖(if y = x + (1, 0) then (1 : ℂ) else 0)‖ +
        ‖(if y = x - (1, 0) then (1 : ℂ) else 0)‖ + ‖(if y = x + (0, 1) then (1 : ℂ) else 0)‖ +
        ‖(if y = x - (0, 1) then (1 : ℂ) else 0)‖) := by
        refine Finset.sum_le_sum fun y _ => ?_
        simp only [hopping, Matrix.of_apply]
        exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ = 4 := by
      simp only [Finset.sum_add_distrib, h]
      norm_num

/-- Off the diagonal the entries of `K` are `κ` times the hopping, in modulus. -/
private theorem commutator_entry {l : ℕ} [NeZero l] {sg : ℝ} (hsg : IsEdgeSign sg) (lam E : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) (V : Site l → ℝ) {x y : Site l} (h : x ≠ y) :
    ‖torusK sg lam κ E V x y‖ = κ * ‖hopping l x y‖ := by
  have hs : ‖(sg : ℂ)‖ = 1 := by
    rcases hsg with rfl | rfl <;> simp
  have e : torusK sg lam κ E V x y = -((κ : ℂ) * (sg : ℂ) * hopping l x y) := by
    simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul]
    ring
  rw [e, norm_neg, norm_mul, norm_mul, hs, Complex.norm_real, Real.norm_of_nonneg hκ, mul_one]

/-- A row of `K` depends on the potential only through its value at the row. -/
private theorem commutator_entry_congr {l : ℕ} [NeZero l] (sg lam κ E : ℝ) {V V' : Site l → ℝ}
    {x y : Site l} (h : x = y → V x = V' x) :
    torusK sg lam κ E V x y = torusK sg lam κ E V' x y := by
  by_cases hxy : x = y
  · subst hxy
    simp [torusK, torusH, h rfl]
  · simp [torusK, torusH, hxy]

/-! ### Norms of blocks -/

/-- The norm on a ball as a sum over the ball. -/
private theorem commutator_block {l : ℕ} [NeZero l] (v : Site l → ℂ) (i : Site l) (R : ℕ) :
    torusBlock v i R = Real.sqrt (∑ z ∈ tball i R, ‖v z‖ ^ 2) := by
  rw [torusBlock, tball, Finset.sum_filter]

/-- The norm on a ball is nonnegative. -/
private theorem commutator_block_nonneg {l : ℕ} [NeZero l] (v : Site l → ℂ) (i : Site l) (R : ℕ) :
    0 ≤ torusBlock v i R :=
  Real.sqrt_nonneg _

/-- A vector vanishing on the ball has norm zero there. -/
private theorem commutator_block_zero {l : ℕ} [NeZero l] {v : Site l → ℂ} {i : Site l} {R : ℕ}
    (h : ∀ x ∈ tball i R, v x = 0) : torusBlock v i R = 0 := by
  rw [commutator_block, Finset.sum_eq_zero fun x hx => by rw [h x hx]; simp, Real.sqrt_zero]

/-- The operator norm of a block bounds the action on vectors supported in its columns. -/
private theorem commutator_op {n m : Type*} [Fintype m] [DecidableEq m] (G : Matrix n m ℂ)
    (X : Finset n) (Y : Finset m) {v : m → ℂ} (hv : ∀ y ∉ Y, v y = 0) :
    Real.sqrt (∑ x ∈ X, ‖G.mulVec v x‖ ^ 2) ≤
      opOn G X Y * Real.sqrt (∑ y ∈ Y, ‖v y‖ ^ 2) := by
  set A : Matrix X Y ℂ := G.submatrix (fun x : X => (x : n)) fun y : Y => (y : m) with hA
  have h := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).le_opNorm
    (WithLp.toLp 2 fun y : Y => v y)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  have e : ∀ x : X, (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
      (WithLp.toLp 2 fun y : Y => v y)).ofLp x = G.mulVec v x := by
    intro x
    change A.mulVec (fun y : Y => v y) x = G.mulVec v x
    simp only [Matrix.mulVec, dotProduct, hA, Matrix.submatrix_apply]
    rw [Finset.sum_coe_sort Y fun y => G x y * v y]
    exact Finset.sum_subset (Finset.subset_univ Y) fun y _ hy => by rw [hv y hy, mul_zero]
  simp only [e] at h
  rw [Finset.sum_coe_sort X fun x => ‖G.mulVec v x‖ ^ 2,
    Finset.sum_coe_sort Y fun y => ‖v y‖ ^ 2] at h
  exact h

open scoped Matrix.Norms.L2Operator in
/-- For a self-adjoint matrix the operator norm of a block does not see the order of the sets. -/
private theorem commutator_op_symm {n : Type*} [DecidableEq n] {G : Matrix n n ℂ}
    (hG : G.IsHermitian) (X Y : Finset n) : opOn G X Y = opOn G Y X := by
  have h := Matrix.l2_opNorm_conjTranspose
    (G.submatrix (fun x : X => (x : n)) fun y : Y => (y : n))
  rw [Matrix.conjTranspose_submatrix, hG.eq] at h
  exact h.symm

/-- A self-adjoint matrix moves to the other factor of the pairing. -/
private theorem commutator_adjoint {n : Type*} [Fintype n] {G : Matrix n n ℂ} (hG : G.IsHermitian)
    (t z : n → ℂ) : star t ⬝ᵥ G.mulVec z = star (G.mulVec t) ⬝ᵥ z := by
  rw [Matrix.star_mulVec, hG.eq, ← Matrix.dotProduct_mulVec]

/-- The pairing of the truncation of `v` to `S` with `v` is the square norm on `S`. -/
private theorem commutator_trunc {n : Type*} [Fintype n] [DecidableEq n] (S : Finset n)
    (v : n → ℂ) : star (fun x => if x ∈ S then v x else 0) ⬝ᵥ v =
      ((∑ x ∈ S, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]
  push_cast
  rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by simp [hx]]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [ite_eq_left hx]
  exact Complex.conj_mul' _

/-- A square bounded by a linear term is bounded by its coefficient. -/
private theorem commutator_sq_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ^ 2 ≤ c * x) :
    x ≤ c := by
  rcases hx.eq_or_lt with rfl | hx'
  · exact hc
  · rw [pow_two] at h
    exact le_of_mul_le_mul_right h hx'

/-! ### Forms -/

/-- A lower bound of the eigenvalues bounds the form from below. -/
private theorem commutator_form_ge {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) {c : ℝ} (h : ∀ i, c ≤ hA.eigenvalues i) (v : m → ℂ) :
    c * ∑ x, ‖v x‖ ^ 2 ≤ (star v ⬝ᵥ A.mulVec v).re := by
  set U : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ) with hUdef
  have hU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hs : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
  set z : m → ℂ := (star U).mulVec v with hz
  have hz' : star z = Matrix.vecMul (star v) U := by
    rw [hz, Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, star_star]
  have h1 : star v ⬝ᵥ A.mulVec v =
      star z ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)).mulVec z := by
    conv_lhs => rw [hs]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hz', ← hz]
  have h2 : star z ⬝ᵥ z = star v ⬝ᵥ v := by
    rw [hz', hz, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have h3 : ∀ w : m → ℂ, (star w ⬝ᵥ w).re = ∑ x, ‖w x‖ ^ 2 := by
    intro w
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, ← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have h4 : (star z ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)).mulVec z).re =
      ∑ x, hA.eigenvalues x * ‖z x‖ ^ 2 := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : star (z x) * (((hA.eigenvalues x : ℝ) : ℂ) * z x) =
        ((hA.eigenvalues x * ‖z x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul', starRingEnd_apply]
      ring
    rw [Pi.star_apply, Matrix.mulVec_diagonal]
    exact (congrArg Complex.re this).trans (Complex.ofReal_re _)
  rw [h1, h4, ← h3 v, ← h2, h3, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)

/-- A vector vanishing outside `D` reads the form of the compression. -/
private theorem commutator_compress {n : Type*} [Fintype n] (K : Matrix n n ℂ) {D : Finset n}
    {z : n → ℂ} (hz : ∀ x ∉ D, z x = 0) :
    star z ⬝ᵥ K.mulVec z =
      star (fun x : D => z x) ⬝ᵥ (compress K D).mulVec (fun x : D => z x) := by
  simp only [dotProduct, Matrix.mulVec, compress, Matrix.submatrix_apply, Pi.star_apply]
  rw [Finset.sum_coe_sort D fun x => star (z x) * ∑ y : D, K x y * z y,
    ← Finset.sum_subset (Finset.subset_univ D) fun x _ hx => by simp [hz x hx]]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_coe_sort D fun y => K x y * z y,
    ← Finset.sum_subset (Finset.subset_univ D) fun y _ hy => by simp [hz y hy]]

/-- Cauchy–Schwarz for a self-adjoint form that is nonnegative on the span of two vectors. -/
private theorem commutator_cs {m : Type*} [Fintype m] {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (u v : m → ℂ) (h : ∀ c : ℂ, 0 ≤ (star (c • u + v) ⬝ᵥ A.mulVec (c • u + v)).re)
    (hu : 0 ≤ (star u ⬝ᵥ A.mulVec u).re) :
    ‖star u ⬝ᵥ A.mulVec v‖ ≤ Real.sqrt (star u ⬝ᵥ A.mulVec u).re *
      Real.sqrt (star v ⬝ᵥ A.mulVec v).re := by
  set β := star u ⬝ᵥ A.mulVec v with hβ
  set qu := (star u ⬝ᵥ A.mulVec u).re with hqu
  set qv := (star v ⬝ᵥ A.mulVec v).re with hqv
  have hvu : star v ⬝ᵥ A.mulVec u = star β := by
    rw [hβ, Matrix.star_dotProduct, Matrix.star_mulVec, hA.eq, ← Matrix.dotProduct_mulVec]
  have hqv0 : 0 ≤ qv := by simpa [hqv] using h 0
  have hn : star β * β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact Complex.conj_mul' β
  have key : ∀ t : ℝ, 0 ≤ (‖β‖ ^ 2 * qu) * (t * t) + (2 * ‖β‖ ^ 2) * t + qv := by
    intro t
    have e : star (((t : ℂ) * β) • u + v) ⬝ᵥ A.mulVec (((t : ℂ) * β) • u + v) =
        ((t * t * ‖β‖ ^ 2 : ℝ) : ℂ) * (star u ⬝ᵥ A.mulVec u) +
          ((2 * t * ‖β‖ ^ 2 : ℝ) : ℂ) + star v ⬝ᵥ A.mulVec v := by
      have hst : star ((t : ℂ) * β) = (t : ℂ) * star β := by
        rw [star_mul', show star (t : ℂ) = (t : ℂ) from Complex.conj_ofReal t]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul, add_dotProduct,
        dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, hvu, ← hβ, hst]
      simp only [smul_eq_mul]
      push_cast [Complex.ofReal_pow] at hn ⊢
      linear_combination ((t : ℂ) * (t : ℂ) * (star u ⬝ᵥ A.mulVec u) + 2 * (t : ℂ)) * hn
    have h1 := h ((t : ℂ) * β)
    rw [e, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re,
      ← hqu, ← hqv] at h1
    linarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  have h2 : ‖β‖ ^ 2 ≤ qu * qv := by
    rcases (sq_nonneg ‖β‖).eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg hu hqv0
    · refine le_of_mul_le_mul_left ?_ h0
      nlinarith
  rw [← Real.sqrt_mul hu]
  exact Real.le_sqrt_of_sq_le h2

/-- (4.5) [fmm:ims] for one cutoff vector: the form of `K + W` at `w h` in terms of the norms of
`h` and `K h` on the ball of radius `5 L`. -/
private theorem commutator_weight {l : ℕ} [NeZero l] {sg lam κ E : ℝ} (hsg : IsEdgeSign sg)
    {V : Site l → ℝ} {L : ℕ} (hL : 1 ≤ L) (hκ : 0 ≤ κ) (hκL : κ ≤ (L : ℝ) ^ 2) (i : Site l)
    {w : Site l → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) {S : ℝ}
    (hwS : ∀ x y, hopping l x y ≠ 0 → |w x - w y| ≤ S / L)
    (hwi : ∀ x, w x ≠ 0 → torusDist x i ≤ 3 * L) {W : ℝ} (hW : 0 ≤ W) (h : Site l → ℂ) :
    (∑ x, star ((w x : ℂ) * h x) *
          (torusK sg lam κ E V).mulVec (fun y => (w y : ℂ) * h y) x).re +
        W * ∑ x, ‖(w x : ℂ) * h x‖ ^ 2 ≤
      (W + 2 * S ^ 2) * torusBlock h i (5 * L) ^ 2 +
        torusBlock h i (5 * L) * torusBlock ((torusK sg lam κ E V).mulVec h) i (5 * L) := by
  have hK := torusK_isHermitian sg lam κ E V
  set K := torusK sg lam κ E V with hKdef
  set B := tball i (5 * L) with hB
  have hmem : ∀ x, x ∈ B ↔ torusDist x i ≤ 5 * L := fun x => by simp [hB, tball]
  have hsq : torusBlock h i (5 * L) ^ 2 = ∑ x ∈ B, ‖h x‖ ^ 2 := by
    rw [commutator_block, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hwB : ∀ x, w x ≠ 0 → x ∈ B := fun x hx => (hmem x).2 ((hwi x hx).trans (by omega))
  have hwn : ∀ x, ‖(w x : ℂ)‖ = w x := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hw0 x)]
  have hmain : (∑ x, ((w x ^ 2 : ℝ) : ℂ) * star (h x) * K.mulVec h x).re ≤
      torusBlock h i (5 * L) * torusBlock (K.mulVec h) i (5 * L) := by
    have h1 : ∀ x, (((w x ^ 2 : ℝ) : ℂ) * star (h x) * K.mulVec h x).re ≤
        if x ∈ B then ‖h x‖ * ‖K.mulVec h x‖ else 0 := by
      intro x
      have hn : ‖((w x ^ 2 : ℝ) : ℂ) * star (h x) * K.mulVec h x‖ =
          w x ^ 2 * (‖h x‖ * ‖K.mulVec h x‖) := by
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _), mul_assoc]
      refine (Complex.re_le_norm _).trans (hn.le.trans ?_)
      by_cases hx : w x = 0
      · rw [hx, zero_pow two_ne_zero, zero_mul]
        split_ifs <;> positivity
      · rw [ite_eq_left (hwB x hx)]
        refine mul_le_of_le_one_left (by positivity) ?_
        exact pow_le_one₀ (hw0 x) (hw1 x)
    rw [Complex.re_sum]
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, commutator_block, commutator_block]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  set Δ : Site l → Site l → ℝ := fun x y => (w x - w y) ^ 2 * ‖K x y‖ with hΔ
  have hΔ0 : ∀ x y, 0 ≤ Δ x y := fun x y => mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have hsym : ∀ x y, Δ y x = Δ x y := by
    intro x y
    have e : ‖K y x‖ = ‖K x y‖ := by rw [← hK.apply x y, norm_star]
    simp only [hΔ, e]
    rw [sub_sq_comm]
  have hzero : ∀ x y, hopping l x y = 0 → Δ x y = 0 := by
    intro x y h0
    by_cases hxy : x = y
    · simp [hΔ, hxy]
    · simp only [hΔ, hKdef, commutator_entry hsg lam E hκ V hxy, h0, norm_zero, mul_zero]
  have hle : ∀ x y, Δ x y ≤ S ^ 2 * ‖hopping l x y‖ := by
    intro x y
    by_cases h0 : hopping l x y = 0
    · rw [hzero x y h0, h0, norm_zero, mul_zero]
    by_cases hxy : x = y
    · simp only [hΔ, hxy, sub_self, zero_pow two_ne_zero, zero_mul]
      positivity
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have h1 : (w x - w y) ^ 2 ≤ (S / L) ^ 2 := by
      have := hwS x y h0
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have h2 : (S / L) ^ 2 * κ ≤ S ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hκL (sq_nonneg _)).trans (le_of_eq ?_)
      rw [div_pow, div_mul_cancel₀]
      positivity
    have h3 : Δ x y = (w x - w y) ^ 2 * κ * ‖hopping l x y‖ := by
      simp only [hΔ, hKdef, commutator_entry hsg lam E hκ V hxy, mul_assoc]
    rw [h3]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right h1 hκ).trans h2) (norm_nonneg _)
  have hrow : ∀ x, ∑ y, Δ x y ≤ if x ∈ B then 4 * S ^ 2 else 0 := by
    intro x
    split_ifs with hx
    · refine (Finset.sum_le_sum fun y _ => hle x y).trans ?_
      rw [← Finset.mul_sum, mul_comm 4]
      exact mul_le_mul_of_nonneg_left (commutator_row x) (sq_nonneg _)
    · refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
      by_cases h0 : hopping l x y = 0
      · exact hzero x y h0
      have hd := commutator_step h0
      have htri := commutator_tri x y i
      have hx' : ¬torusDist x i ≤ 5 * L := fun c => hx ((hmem x).2 c)
      have e1 : w x = 0 := by
        by_contra c
        exact hx (hwB x c)
      have e2 : w y = 0 := by
        by_contra c
        have := hwi y c
        omega
      simp only [hΔ, e1, e2, sub_self, zero_pow two_ne_zero, zero_mul]
  have herr : |∑ x, ∑ y, (w x - w y) ^ 2 * (K x y * star (h x) * h y).re| ≤
      4 * S ^ 2 * torusBlock h i (5 * L) ^ 2 := by
    have hterm : ∀ x y, |(w x - w y) ^ 2 * (K x y * star (h x) * h y).re| ≤
        Δ x y * ‖h x‖ ^ 2 / 2 + Δ x y * ‖h y‖ ^ 2 / 2 := by
      intro x y
      have h5 : |(K x y * star (h x) * h y).re| ≤ ‖K x y‖ * (‖h x‖ * ‖h y‖) := by
        refine (Complex.abs_re_le_norm _).trans_eq ?_
        rw [norm_mul, norm_mul, norm_star, mul_assoc]
      have h6 : ‖h x‖ * ‖h y‖ ≤ (‖h x‖ ^ 2 + ‖h y‖ ^ 2) / 2 := by
        linarith [two_mul_le_add_sq ‖h x‖ ‖h y‖]
      have h7 := mul_le_mul_of_nonneg_left
        (h5.trans (mul_le_mul_of_nonneg_left h6 (norm_nonneg _))) (sq_nonneg (w x - w y))
      rw [abs_mul, abs_of_nonneg (sq_nonneg (w x - w y))]
      refine h7.trans (le_of_eq ?_)
      simp only [hΔ]
      ring
    have hswap : ∑ x, ∑ y, Δ x y * ‖h y‖ ^ 2 / 2 = ∑ x, ∑ y, Δ x y * ‖h x‖ ^ 2 / 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hsym]
    calc |∑ x, ∑ y, (w x - w y) ^ 2 * (K x y * star (h x) * h y).re|
        ≤ ∑ x, ∑ y, (Δ x y * ‖h x‖ ^ 2 / 2 + Δ x y * ‖h y‖ ^ 2 / 2) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => hterm x y))
      _ = ∑ x, (∑ y, Δ x y) * ‖h x‖ ^ 2 := by
          simp only [Finset.sum_add_distrib]
          rw [hswap, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ x, (if x ∈ B then 4 * S ^ 2 else 0) * ‖h x‖ ^ 2 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hrow x) (sq_nonneg _)
      _ = 4 * S ^ 2 * torusBlock h i (5 * L) ^ 2 := by
          rw [hsq, Finset.mul_sum]
          simp only [ite_mul, zero_mul]
          rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hmass : ∑ x, ‖(w x : ℂ) * h x‖ ^ 2 ≤ torusBlock h i (5 * L) ^ 2 := by
    have h1 : ∀ x, ‖(w x : ℂ) * h x‖ ^ 2 ≤ if x ∈ B then ‖h x‖ ^ 2 else 0 := by
      intro x
      rw [norm_mul, hwn]
      by_cases hx : w x = 0
      · rw [hx, zero_mul, zero_pow two_ne_zero]
        split_ifs <;> positivity
      · rw [ite_eq_left (hwB x hx)]
        exact pow_le_pow_left₀ (mul_nonneg (hw0 x) (norm_nonneg _))
          (mul_le_of_le_one_left (norm_nonneg _) (hw1 x)) 2
    rw [hsq]
    refine (Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [localization_identity hK w h]
  have h1 := (abs_le.1 herr).1
  have h2 := mul_le_mul_of_nonneg_left hmass hW
  linarith

/-! ### The bilinear estimate -/

/-- (4.10) [fmm:bilinear] with a source: `f` is `K`-harmonic in the ball of radius `5L` about `i`,
`g` is arbitrary, and the source `K g` enters through its norm there. -/
theorem cut_bilinear {Λ : ℝ} (hΛ : 1 ≤ Λ) : ∃ C : ℝ, 0 < C ∧ ∀ sg lam s κ E : ℝ, IsEdgeSign sg →
    IsScale lam s κ → ∀ (l : ℕ) [NeZero l], 20 * scaleLen lam s + 2 ≤ l → ∀ (V : Site l → ℝ)
    (i : Site l) (φ θ : Site l → ℝ), IsCut (scaleLen lam s) Λ φ → IsCut (scaleLen lam s) Λ θ →
      (∀ x, θ x ≠ 0 → torusDist x i < scaleLen lam s) → ∀ f g : Site l → ℂ,
      (∀ x ∈ tball i (5 * scaleLen lam s), (torusK sg lam κ E V).mulVec f x = 0) →
        ‖∑ x, star ((θ x : ℂ) * f x) * (cutComm (torusK sg lam κ E V) φ).mulVec g x‖ ≤
          C * boxWeight sg lam κ E (tball i (10 * scaleLen lam s)) V *
            torusBlock f i (5 * scaleLen lam s) * (torusBlock g i (5 * scaleLen lam s) +
              torusBlock ((torusK sg lam κ E V).mulVec g) i (5 * scaleLen lam s)) := by
  refine ⟨18 * Λ ^ 2, by positivity, ?_⟩
  intro sg lam s κ E hsg hsc l _ _ V i φ θ hφ hθ hθi f g hf
  set L := scaleLen lam s with hLdef
  have hh : 0 < lam * Real.sqrt s :=
    mul_pos hsc.lam_pos (Real.sqrt_pos.2 (by linarith [hsc.one_le]))
  have hL : 1 ≤ L := Nat.ceil_pos.2 (by positivity)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hκ : 0 < κ := pos_of_mul_pos_left (lt_of_lt_of_le one_pos hsc.le_kappa) (sq_nonneg _)
  have hκL : κ ≤ (L : ℝ) ^ 2 := hsc.kappa_le
  have hK := torusK_isHermitian sg lam κ E V
  set K := torusK sg lam κ E V with hKdef
  set D := tball i (10 * L) with hD
  set W := boxWeight sg lam κ E D V with hWdef
  have hW1 : 1 ≤ W := (opWeight_spec _).1
  have hWe : ∀ j, 1 - W ≤ (compress_isHermitian hK D).eigenvalues j :=
    (opWeight_spec (compress_isHermitian hK D)).2.2.1
  set α : Site l → ℝ := fun z => max 0 (min 1 (((3 : ℝ) * L - torusDist z i) / L)) with hαdef
  have hα : IsCut L 1 α := commutator_ramp i _ hL0 le_rfl
  set A : Matrix (Site l) (Site l) ℂ := K + (W : ℂ) • 1 with hAdef
  have hA : A.IsHermitian := by
    refine hK.add ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    rw [show star (W : ℂ) = (W : ℂ) from Complex.conj_ofReal W]
  have hAv : ∀ v x, A.mulVec v x = K.mulVec v x + (W : ℂ) * v x := by
    intro v x
    rw [hAdef, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  have hq : ∀ z : Site l → ℂ, (star z ⬝ᵥ A.mulVec z).re =
      (star z ⬝ᵥ K.mulVec z).re + W * ∑ x, ‖z x‖ ^ 2 := by
    intro z
    have e : star z ⬝ᵥ A.mulVec z =
        star z ⬝ᵥ K.mulVec z + (W : ℂ) * ((∑ x, ‖z x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, hAv, mul_add, Finset.sum_add_distrib]
      congr 1
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.star_apply, ← Complex.conj_mul', starRingEnd_apply]
      ring
    rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hpos : ∀ z : Site l → ℂ, (∀ x ∉ D, z x = 0) → 0 ≤ (star z ⬝ᵥ A.mulVec z).re := by
    intro z hz
    have h1 := commutator_form_ge (compress_isHermitian hK D) hWe (fun x : D => z x)
    rw [← commutator_compress K hz, Finset.sum_coe_sort D fun x => ‖z x‖ ^ 2] at h1
    have h2 : ∑ x ∈ D, ‖z x‖ ^ 2 = ∑ x, ‖z x‖ ^ 2 :=
      Finset.sum_subset (Finset.subset_univ D) fun x _ hx => by simp [hz x hx]
    rw [h2] at h1
    have h3 : 0 ≤ ∑ x, ‖z x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hq]
    linarith
  set Mc : ℝ := W + 8 * Λ ^ 2 with hMc
  have hMc0 : 0 ≤ Mc := by positivity
  have hcut : ∀ w : Site l → ℝ, (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 1) →
      (∀ x y, hopping l x y ≠ 0 → |w x - w y| ≤ 2 * Λ / L) →
      (∀ x, w x ≠ 0 → torusDist x i ≤ 3 * L) → ∀ h : Site l → ℂ,
      (∀ x ∉ D, (w x : ℂ) * h x = 0) ∧
      (star (fun x => (w x : ℂ) * h x) ⬝ᵥ A.mulVec (fun x => (w x : ℂ) * h x)).re ≤
        Mc * (torusBlock h i (5 * L) + torusBlock (K.mulVec h) i (5 * L)) ^ 2 := by
    intro w hw0 hw1 hwS hwi h
    refine ⟨fun x hx => ?_, ?_⟩
    · have : w x = 0 := by
        by_contra c
        exact hx (by
          have := hwi x c
          simp only [hD, tball, Finset.mem_filter, Finset.mem_univ, true_and]
          omega)
      rw [this, Complex.ofReal_zero, zero_mul]
    have h1 := commutator_weight (lam := lam) (E := E) (V := V) hsg hL hκ.le hκL i hw0 hw1
      (S := 2 * Λ) hwS hwi (W := W) (by linarith) h
    rw [← hKdef] at h1
    have h2 : (star (fun x => (w x : ℂ) * h x) ⬝ᵥ K.mulVec (fun x => (w x : ℂ) * h x)).re =
        (∑ x, star ((w x : ℂ) * h x) * K.mulVec (fun y => (w y : ℂ) * h y) x).re := rfl
    rw [hq, h2]
    refine h1.trans ?_
    have ha := commutator_block_nonneg h i (5 * L)
    have hb := commutator_block_nonneg (K.mulVec h) i (5 * L)
    have e : W + 2 * (2 * Λ) ^ 2 = Mc := by
      rw [hMc]
      ring
    rw [e]
    have h1M : 1 ≤ Mc := by nlinarith
    have hab := mul_nonneg ha hb
    nlinarith [mul_le_mul_of_nonneg_right h1M hab, mul_nonneg hMc0 hab,
      mul_nonneg hMc0 (sq_nonneg (torusBlock (K.mulVec h) i (5 * L)))]
  have hpair : ∀ u v : Site l → ℂ, (∀ x ∉ D, u x = 0) → (∀ x ∉ D, v x = 0) →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (star u ⬝ᵥ A.mulVec u).re ≤ Mc * a ^ 2 →
      (star v ⬝ᵥ A.mulVec v).re ≤ Mc * b ^ 2 → ‖star u ⬝ᵥ A.mulVec v‖ ≤ Mc * a * b := by
    intro u v hu hv a b ha hb hua hvb
    have h1 := commutator_cs hA u v
      (fun c => hpos _ fun x hx => by
        rw [Pi.add_apply, Pi.smul_apply, hu x hx, hv x hx, smul_zero, add_zero])
      (hpos u hu)
    have h2 : ∀ c : ℝ, 0 ≤ c → Real.sqrt (Mc * c ^ 2) = Real.sqrt Mc * c := fun c hc => by
      rw [Real.sqrt_mul hMc0, Real.sqrt_sq hc]
    refine h1.trans ((mul_le_mul ((Real.sqrt_le_sqrt hua).trans_eq (h2 a ha))
      ((Real.sqrt_le_sqrt hvb).trans_eq (h2 b hb)) (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) ha)).trans_eq ?_)
    calc Real.sqrt Mc * a * (Real.sqrt Mc * b) = Real.sqrt Mc * Real.sqrt Mc * a * b := by ring
      _ = Mc * a * b := by rw [Real.mul_self_sqrt hMc0]
  have hstep : ∀ x y, θ x ≠ 0 → K x y ≠ 0 → α y = 1 := by
    intro x y hx hxy
    have hd : torusDist y i ≤ 2 * L := by
      have h1 : torusDist x y ≤ 1 := by
        by_cases h : x = y
        · subst h
          simp [torusDist, cyclicDist]
        · refine commutator_step fun h0 => hxy ?_
          have := commutator_entry hsg lam E hκ.le V h
          rw [← hKdef, h0, norm_zero, mul_zero] at this
          exact norm_eq_zero.1 this
      have h2 := commutator_tri y x i
      rw [commutator_symm y x] at h2
      have h3 := hθi x hx
      omega
    have : (1 : ℝ) ≤ ((3 : ℝ) * L - torusDist y i) / L := by
      rw [le_div_iff₀ hL0]
      have : (torusDist y i : ℝ) ≤ 2 * L := by exact_mod_cast hd
      linarith
    simp only [hαdef]
    rw [min_eq_left this, max_eq_right zero_le_one]
  have hθ3 : ∀ x, θ x ≠ 0 → torusDist x i ≤ 3 * L := fun x hx => by
    have := hθi x hx
    omega
  have hα3 : ∀ x, α x ≠ 0 → torusDist x i ≤ 3 * L := by
    intro x hx
    by_contra c
    apply hx
    have h1 : (3 : ℝ) * L ≤ torusDist x i := by
      exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_le c))
    have h2 : ((3 : ℝ) * L - torusDist x i) / L ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hL0.le
    simp only [hαdef]
    exact max_eq_left ((min_le_right _ _).trans h2)
  have hΛL : (0 : ℝ) ≤ Λ / L := div_nonneg (by linarith) hL0.le
  have h2ΛL : 2 * Λ / (L : ℝ) = Λ / L + Λ / L := by ring
  have h1ΛL : 1 / (L : ℝ) ≤ Λ / L := div_le_div_of_nonneg_right hΛ hL0.le
  have hprod : ∀ a b : Site l → ℝ, (∀ x, 0 ≤ a x ∧ a x ≤ 1) → (∀ x, 0 ≤ b x ∧ b x ≤ 1) →
      (∀ x y, hopping l x y ≠ 0 → |a x - a y| ≤ Λ / L) →
      (∀ x y, hopping l x y ≠ 0 → |b x - b y| ≤ Λ / L) →
      ∀ x y, hopping l x y ≠ 0 → |a x * b x - a y * b y| ≤ 2 * Λ / L := by
    intro a b ha hb hda hdb x y hxy
    have e : a x * b x - a y * b y = (a x - a y) * b x + a y * (b x - b y) := by ring
    rw [e, h2ΛL]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (hb x).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb x).2).trans (hda x y hxy)
    · rw [abs_mul, abs_of_nonneg (ha y).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ha y).2).trans (hdb x y hxy)
  have hαL : ∀ x y, hopping l x y ≠ 0 → |α x - α y| ≤ Λ / L := fun x y h =>
    (hα.2 x y h).trans h1ΛL
  have hsingle : ∀ x y, hopping l x y ≠ 0 → ∀ a : Site l → ℝ,
      (∀ x y, hopping l x y ≠ 0 → |a x - a y| ≤ Λ / L) → |a x - a y| ≤ 2 * Λ / L := by
    intro x y h a ha
    rw [h2ΛL]
    exact (ha x y h).trans (le_add_of_nonneg_left hΛL)
  have q1 := hcut θ (fun x => (hθ.1 x).1) (fun x => (hθ.1 x).2)
    (fun x y h => hsingle x y h θ hθ.2) hθ3 f
  have q2 := hcut (fun x => φ x * θ x) (fun x => mul_nonneg (hφ.1 x).1 (hθ.1 x).1)
    (fun x => (mul_le_of_le_one_left (hθ.1 x).1 (hφ.1 x).2).trans (hθ.1 x).2)
    (hprod φ θ hφ.1 hθ.1 hφ.2 hθ.2) (fun x hx => hθ3 x (right_ne_zero_of_mul hx)) f
  have q3 := hcut (fun x => φ x * α x) (fun x => mul_nonneg (hφ.1 x).1 (hα.1 x).1)
    (fun x => (mul_le_of_le_one_left (hα.1 x).1 (hφ.1 x).2).trans (hα.1 x).2)
    (hprod φ α hφ.1 hα.1 hφ.2 hαL) (fun x hx => hα3 x (right_ne_zero_of_mul hx)) g
  have q4 := hcut α (fun x => (hα.1 x).1) (fun x => (hα.1 x).2)
    (fun x y h => hsingle x y h α hαL) hα3 g
  have hf0 : torusBlock (K.mulVec f) i (5 * L) = 0 := commutator_block_zero hf
  have ha := commutator_block_nonneg f i (5 * L)
  have hb : 0 ≤ torusBlock g i (5 * L) + torusBlock (K.mulVec g) i (5 * L) :=
    add_nonneg (commutator_block_nonneg _ _ _) (commutator_block_nonneg _ _ _)
  rw [hf0, add_zero] at q1 q2
  have p1 := hpair _ _ q1.1 q3.1 _ _ ha hb q1.2 q3.2
  have p2 := hpair _ _ q2.1 q4.1 _ _ ha hb q2.2 q4.2
  have hsplit : ∑ x, star ((θ x : ℂ) * f x) * (cutComm K φ).mulVec g x =
      star (fun x => (θ x : ℂ) * f x) ⬝ᵥ A.mulVec (fun x => ((φ x * α x : ℝ) : ℂ) * g x) -
        star (fun x => ((φ x * θ x : ℝ) : ℂ) * f x) ⬝ᵥ
          A.mulVec (fun x => (α x : ℂ) * g x) := by
    simp only [dotProduct, ← Finset.sum_sub_distrib, Pi.star_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : θ x = 0
    · simp [hx]
    have hC : (cutComm K φ).mulVec g x =
        K.mulVec (fun y => (φ y : ℂ) * g y) x - (φ x : ℂ) * K.mulVec g x := by
      simp only [Matrix.mulVec, dotProduct, cutComm, Matrix.of_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      push_cast
      ring
    have e1 : K.mulVec (fun y => ((φ y * α y : ℝ) : ℂ) * g y) x =
        K.mulVec (fun y => (φ y : ℂ) * g y) x := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : K x y = 0
      · simp [hxy]
      · simp [hstep x y hx hxy]
    have e2 : K.mulVec (fun y => (α y : ℂ) * g y) x = K.mulVec g x := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : K x y = 0
      · simp [hxy]
      · simp [hstep x y hx hxy]
    have hstar : star (((φ x * θ x : ℝ) : ℂ) * f x) = (φ x : ℂ) * star ((θ x : ℂ) * f x) := by
      rw [Complex.ofReal_mul, mul_assoc, star_mul',
        show star (φ x : ℂ) = (φ x : ℂ) from Complex.conj_ofReal _]
    rw [hC, hAv, hAv, e1, e2, hstar]
    push_cast
    ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ((add_le_add p1 p2).trans ?_)
  have h1 : 2 * Mc ≤ 18 * Λ ^ 2 * W := by
    have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
    nlinarith [mul_le_mul_of_nonneg_right hΛ2 (show 0 ≤ W by linarith),
      mul_le_mul_of_nonneg_left hW1 (show 0 ≤ Λ ^ 2 by positivity)]
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg ha hb)
  linarith

/-! ### One summand of the double cut -/

/-- (4.11) [fmm:pieces]: one summand of the double cut. The middle factor is an operator norm, and
only the last factor is a Hilbert–Schmidt norm. -/
theorem cut_piece {Λ : ℝ} (hΛ : 1 ≤ Λ) : ∃ C : ℝ, 0 < C ∧ ∀ sg lam s κ E : ℝ, IsEdgeSign sg →
    IsScale lam s κ → ∀ (l : ℕ) [NeZero l], 20 * scaleLen lam s + 2 ≤ l →
    ∀ (V V' : Site l → ℝ) (D : Finset (Site l)) (M : Matrix D D ℂ) (i j : Site l)
      (φ ψ θ θ' : Site l → ℝ) (X Y : Finset (Site l)),
      IsUnit (torusK sg lam κ E V).det → IsUnit (torusK sg lam κ E V').det → IsUnit M.det →
      M.IsHermitian → tball i (10 * scaleLen lam s) ⊆ D →
      (∀ x y : D, (x : Site l) ∈ tball i (5 * scaleLen lam s) →
        M x y = torusK sg lam κ E V x y) →
      (∀ x ∈ tball j (5 * scaleLen lam s), V' x = V x) →
      Disjoint (tball i (5 * scaleLen lam s)) (tball j (5 * scaleLen lam s)) →
      Disjoint X (tball i (5 * scaleLen lam s)) → Disjoint Y (tball j (5 * scaleLen lam s)) →
      IsCut (scaleLen lam s) Λ φ → IsCut (scaleLen lam s) Λ ψ → IsCut (scaleLen lam s) Λ θ →
      IsCut (scaleLen lam s) Λ θ' → (∀ x, θ x ≠ 0 → torusDist x i < scaleLen lam s) →
      (∀ x, θ' x ≠ 0 → torusDist x j < scaleLen lam s) →
        hsOn (extendOn M⁻¹ * (Matrix.diagonal fun x => (θ x : ℂ)) *
            cutComm (torusK sg lam κ E V) φ * (torusK sg lam κ E V)⁻¹ *
            (Matrix.diagonal fun x => (θ' x : ℂ)) * cutComm (torusK sg lam κ E V) ψ *
            (torusK sg lam κ E V')⁻¹) X Y ≤
          C * boxWeight sg lam κ E (tball i (10 * scaleLen lam s)) V *
            boxWeight sg lam κ E (tball j (10 * scaleLen lam s)) V *
            opOn (extendOn M⁻¹) (tball i (5 * scaleLen lam s)) X *
            opOn (torusK sg lam κ E V)⁻¹ (tball i (5 * scaleLen lam s))
              (tball j (5 * scaleLen lam s)) *
            hsOn (torusK sg lam κ E V')⁻¹ (tball j (5 * scaleLen lam s)) Y := by
  obtain ⟨Cb, hCb, hb⟩ := cut_bilinear hΛ
  refine ⟨Cb ^ 2, by positivity, ?_⟩
  intro sg lam s κ E hsg hsc l _ hl V V' D M i j φ ψ θ θ' X Y hu hu' hM hMh hDi hMK hV hij hXi
    hYj hφ hψ hθ hθ' hθi hθj
  set L := scaleLen lam s with hLdef
  have hK := torusK_isHermitian sg lam κ E V
  set K := torusK sg lam κ E V with hKdef
  set K' := torusK sg lam κ E V' with hK'def
  have hR : K⁻¹.IsHermitian := hK.inv
  have hN : (extendOn M⁻¹).IsHermitian := by
    have h1 := hMh.inv
    ext x y
    rw [Matrix.conjTranspose_apply]
    by_cases h : x ∈ D ∧ y ∈ D
    · simp only [extendOn, Matrix.of_apply, dite_eq_left h, dite_eq_left h.symm]
      exact h1.apply _ _
    · simp only [extendOn, Matrix.of_apply, dite_eq_right h,
        dite_eq_right (fun c => h (And.symm c)), star_zero]
  set Wi := boxWeight sg lam κ E (tball i (10 * L)) V with hWi
  set Wj := boxWeight sg lam κ E (tball j (10 * L)) V with hWj
  have hWi0 : 0 ≤ Wi := zero_le_one.trans (opWeight_spec _).1
  have hWj0 : 0 ≤ Wj := zero_le_one.trans (opWeight_spec _).1
  set F := opOn (extendOn M⁻¹) (tball i (5 * L)) X with hF
  set Mij := opOn K⁻¹ (tball i (5 * L)) (tball j (5 * L)) with hMij
  have hF0 : 0 ≤ F := norm_nonneg _
  have hMij0 : 0 ≤ Mij := norm_nonneg _
  set B : ℝ := Cb ^ 2 * Wi * Wj * F * Mij with hB
  have hB0 : 0 ≤ B := by positivity
  set G := extendOn M⁻¹ * (Matrix.diagonal fun x => (θ x : ℂ)) * cutComm K φ * K⁻¹ *
    (Matrix.diagonal fun x => (θ' x : ℂ)) * cutComm K ψ * K'⁻¹ with hG
  have hcol : ∀ y ∈ Y, ∑ x ∈ X, ‖G x y‖ ^ 2 ≤
      B ^ 2 * torusBlock (K'⁻¹.mulVec (Pi.single y 1)) j (5 * L) ^ 2 := by
    intro y hy
    set h := K'⁻¹.mulVec (Pi.single y 1) with hhdef
    set z := (Matrix.diagonal fun x => (θ' x : ℂ)).mulVec ((cutComm K ψ).mulVec h) with hz
    set u := K⁻¹.mulVec z with hudef
    have hKh : ∀ x ∈ tball j (5 * L), K.mulVec h x = 0 := by
      intro x hx
      have h1 : K'.mulVec h = Pi.single y 1 := by
        rw [hhdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K' hu', Matrix.one_mulVec]
      have h2 : K.mulVec h x = K'.mulVec h x := by
        refine Finset.sum_congr rfl fun w _ => ?_
        have e : K x w = K' x w := by
          rw [hKdef, hK'def]
          exact commutator_entry_congr sg lam κ E fun _ => (hV x hx).symm
        change K x w * h w = K' x w * h w
        rw [e]
      rw [h2, h1, Pi.single_eq_of_ne]
      rintro rfl
      exact Finset.disjoint_left.1 hYj hy hx
    have hKu : K.mulVec u = z := by
      rw [hudef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hu, Matrix.one_mulVec]
    have hzi : ∀ x ∈ tball i (5 * L), z x = 0 := by
      intro x hx
      have : θ' x = 0 := by
        by_contra c
        have h1 := hθj x c
        refine Finset.disjoint_left.1 hij hx ?_
        simp only [tball, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hz, Matrix.mulVec_diagonal, this, Complex.ofReal_zero, zero_mul]
    have hstep1 : torusBlock u i (5 * L) ≤ Cb * Wj * Mij * torusBlock h j (5 * L) := by
      set t : Site l → ℂ := fun x => if x ∈ tball i (5 * L) then u x else 0 with ht
      have hKRt : K.mulVec (K⁻¹.mulVec t) = t := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hu, Matrix.one_mulVec]
      have hf : ∀ x ∈ tball j (5 * L), K.mulVec (K⁻¹.mulVec t) x = 0 := by
        intro x hx
        rw [hKRt, ht]
        exact ite_eq_right fun c => Finset.disjoint_left.1 hij c hx
      have h1 := hb sg lam s κ E hsg hsc l hl V j ψ θ' hψ hθ' hθj (K⁻¹.mulVec t) h hf
      rw [← hKdef, ← hLdef, ← hWj, commutator_block_zero hKh, add_zero] at h1
      have h2 : star t ⬝ᵥ u =
          ∑ x, star ((θ' x : ℂ) * K⁻¹.mulVec t x) * (cutComm K ψ).mulVec h x := by
        rw [hudef, commutator_adjoint hR]
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hz, Matrix.mulVec_diagonal, star_mul',
          show star (θ' x : ℂ) = (θ' x : ℂ) from Complex.conj_ofReal _]
        ring
      have h3 : ‖star t ⬝ᵥ u‖ = torusBlock u i (5 * L) ^ 2 := by
        rw [ht, commutator_trunc, commutator_block,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have h4 : torusBlock (K⁻¹.mulVec t) j (5 * L) ≤ Mij * torusBlock u i (5 * L) := by
        have h5 := commutator_op K⁻¹ (tball j (5 * L)) (tball i (5 * L)) (v := t)
          (fun x hx => ite_eq_right hx)
        have h6 : ∑ x ∈ tball i (5 * L), ‖t x‖ ^ 2 = ∑ x ∈ tball i (5 * L), ‖u x‖ ^ 2 :=
          Finset.sum_congr rfl fun x hx => by rw [ht]; simp only [ite_eq_left hx]
        rw [h6, commutator_op_symm hR, ← hMij] at h5
        rwa [commutator_block, commutator_block]
      refine commutator_sq_le (commutator_block_nonneg _ _ _)
        (mul_nonneg (mul_nonneg (mul_nonneg hCb.le hWj0) hMij0)
          (commutator_block_nonneg _ _ _)) ?_
      rw [← h3, h2]
      refine h1.trans ?_
      have h7 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h4 (mul_nonneg hCb.le hWj0))
        (commutator_block_nonneg h j (5 * L))
      linarith
    set S : ℝ := ∑ x ∈ X, ‖G x y‖ ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    set c := (Matrix.diagonal fun x => (θ x : ℂ)).mulVec ((cutComm K φ).mulVec u) with hc
    have hGy : ∀ x, G x y = (extendOn M⁻¹).mulVec c x := by
      intro x
      have e : G.mulVec (Pi.single y 1) = (extendOn M⁻¹).mulVec c := by
        simp only [hG, hc, hudef, hz, hhdef, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [← e, Matrix.mulVec_single_one]
      rfl
    set w0 : Site l → ℂ := fun x => if x ∈ X then G x y else 0 with hw0
    have hKN : ∀ x ∈ tball i (5 * L), K.mulVec ((extendOn M⁻¹).mulVec w0) x = 0 := by
      intro x hx
      have hxD : x ∈ D := by
        refine hDi ?_
        simp only [tball, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        omega
      have h1 : K.mulVec ((extendOn M⁻¹).mulVec w0) x =
          M.mulVec (M⁻¹.mulVec fun a : D => w0 a) ⟨x, hxD⟩ := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.sum_subset (Finset.subset_univ D), ← Finset.sum_coe_sort D]
        · refine Finset.sum_congr rfl fun a _ => ?_
          have e2 := commutator_extend_mulVec M⁻¹ w0 a
          rw [dite_eq_left a.property] at e2
          simp only [Matrix.mulVec, dotProduct] at e2
          rw [hMK ⟨x, hxD⟩ a hx, e2]
        · intro a _ ha
          have e2 := commutator_extend_mulVec M⁻¹ w0 a
          rw [dite_eq_right ha] at e2
          simp only [Matrix.mulVec, dotProduct] at e2
          rw [e2, mul_zero]
      rw [h1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
      exact ite_eq_right fun c' => Finset.disjoint_left.1 hXi c' hx
    have hf0 : torusBlock (K.mulVec u) i (5 * L) = 0 := by
      rw [hKu]
      exact commutator_block_zero hzi
    have h1 := hb sg lam s κ E hsg hsc l hl V i φ θ hφ hθ hθi ((extendOn M⁻¹).mulVec w0) u hKN
    rw [← hKdef, ← hLdef, ← hWi, hf0, add_zero] at h1
    have h2 : star w0 ⬝ᵥ (extendOn M⁻¹).mulVec c =
        ∑ x, star ((θ x : ℂ) * (extendOn M⁻¹).mulVec w0 x) * (cutComm K φ).mulVec u x := by
      rw [commutator_adjoint hN]
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hc, Matrix.mulVec_diagonal, star_mul',
        show star (θ x : ℂ) = (θ x : ℂ) from Complex.conj_ofReal _]
      ring
    have h3 : ‖star w0 ⬝ᵥ (extendOn M⁻¹).mulVec c‖ = S := by
      have e : (extendOn M⁻¹).mulVec c = fun x => G x y := funext fun x => (hGy x).symm
      rw [e, hw0, commutator_trunc X fun x => G x y, Complex.norm_real, Real.norm_of_nonneg hS0]
    have h4 : torusBlock ((extendOn M⁻¹).mulVec w0) i (5 * L) ≤ F * Real.sqrt S := by
      have h5 := commutator_op (extendOn M⁻¹) (tball i (5 * L)) X (v := w0)
        (fun x hx => ite_eq_right hx)
      have h6 : ∑ x ∈ X, ‖w0 x‖ ^ 2 = S :=
        Finset.sum_congr rfl fun x hx => by rw [hw0]; simp only [ite_eq_left hx]
      rw [h6, ← hF] at h5
      rwa [commutator_block]
    have h8 : Real.sqrt S ≤ Cb * Wi * F * torusBlock u i (5 * L) := by
      refine commutator_sq_le (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg hCb.le hWi0) hF0)
          (commutator_block_nonneg _ _ _)) ?_
      have h10 : S ≤ Cb * Wi * torusBlock ((extendOn M⁻¹).mulVec w0) i (5 * L) *
          torusBlock u i (5 * L) := by
        rw [← h3, h2]
        exact h1
      have h7 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h4 (mul_nonneg hCb.le hWi0))
        (commutator_block_nonneg u i (5 * L))
      rw [Real.sq_sqrt hS0]
      linarith
    have h9 : Real.sqrt S ≤ B * torusBlock h j (5 * L) := by
      refine h8.trans ((mul_le_mul_of_nonneg_left hstep1
        (mul_nonneg (mul_nonneg hCb.le hWi0) hF0)).trans_eq ?_)
      rw [hB]
      ring
    have h10 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h9 2
    rwa [Real.sq_sqrt hS0, mul_pow] at h10
  have hsum : ∑ x ∈ X, ∑ y ∈ Y, ‖G x y‖ ^ 2 ≤
      B ^ 2 * ∑ x ∈ tball j (5 * L), ∑ y ∈ Y, ‖K'⁻¹ x y‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_comm (s := tball j (5 * L)), Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => (hcol y hy).trans_eq ?_
    rw [commutator_block, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mulVec_single_one]
    rfl
  have e : Cb ^ 2 * Wi * Wj * F * Mij * hsOn K'⁻¹ (tball j (5 * L)) Y =
      Real.sqrt (B ^ 2 * ∑ x ∈ tball j (5 * L), ∑ y ∈ Y, ‖K'⁻¹ x y‖ ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB0]
    rfl
  rw [e]
  exact Real.sqrt_le_sqrt hsum

end AndersonEdge
