module

public import AndersonEdge.Cuts.BlockDecay

/-!
# The resolvent at short distance

(4.15) [fmm:short]: no power of `s` in front of the block moments at distances up to `40 r L`, for
long tori by one cut and for short tori by the gap of the whole torus.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

section Helpers

variable {l : ℕ} [NeZero l]

/-! ### Distances and balls -/

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem short_symm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality for the torus distance. -/
private theorem short_tri (x y z : Site l) :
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

/-- The torus distance is at most half the side. -/
private theorem short_half (x y : Site l) : 2 * torusDist x y ≤ l := by
  have h : ∀ a b : ZMod l, 2 * cyclicDist a b ≤ l := by
    intro a b
    have h1 := ZMod.val_lt (a - b)
    rw [cyclicDist, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h0
    · simp
    · omega
  have h1 := h x.1 y.1
  have h2 := h x.2 y.2
  simp only [torusDist]
  omega

/-- Membership in a ball. -/
private theorem short_mem {x z : Site l} {r : ℕ} : z ∈ tball x r ↔ torusDist z x ≤ r := by
  simp [tball]

/-- Sites of two balls of radius `10 L` are at distance at least `d - 20 L`. -/
private theorem short_far {x y : Site l} {L : ℕ} : ∀ u ∈ tball x (10 * L), ∀ v ∈ tball y (10 * L),
    torusDist x y - 20 * L ≤ torusDist u v := by
  intro u hu v hv
  rw [short_mem] at hu hv
  have h1 := short_tri x u y
  have h2 := short_tri u v y
  rw [short_symm x u] at h1
  omega

/-- The signs of the parameters of §4 [ext:3]. -/
private theorem short_scale {lam s κ : ℝ} (hS : IsScale lam s κ) :
    0 < κ ∧ 1 ≤ scaleLen lam s := by
  have hs0 : 0 < s := by linarith [hS.one_le]
  have hh : 0 < lam * Real.sqrt s := mul_pos hS.lam_pos (Real.sqrt_pos.2 hs0)
  refine ⟨?_, Nat.one_le_ceil_iff.2 (by positivity)⟩
  by_contra hc
  linarith [hS.le_kappa, mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc)
    (sq_nonneg (lam * Real.sqrt s))]

/-! ### Norms of blocks -/

/-- The Hilbert–Schmidt norm is nonnegative. -/
private theorem short_hs_nonneg {n k : Type*} (G : Matrix n k ℂ) (X : Finset n)
    (Y : Finset k) : 0 ≤ hsOn G X Y := Real.sqrt_nonneg _

/-- The Hilbert–Schmidt norm of a block is monotone in the entries. -/
private theorem short_hs_entry {n k : Type*} {G G' : Matrix n k ℂ} {X : Finset n} {Y : Finset k}
    (h : ∀ x ∈ X, ∀ y ∈ Y, ‖G x y‖ ≤ ‖G' x y‖) : hsOn G X Y ≤ hsOn G' X Y :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
    pow_le_pow_left₀ (norm_nonneg _) (h x hx y hy) 2)

/-- The Hilbert–Schmidt norm of a block is monotone in the rows. -/
private theorem short_hs_mono {n k : Type*} (G : Matrix n k ℂ) {X X' : Finset n} (Y : Finset k)
    (hX : X ⊆ X') : hsOn G X Y ≤ hsOn G X' Y :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hX
    fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The Hilbert–Schmidt norm of a block as a Euclidean norm. -/
private theorem short_hs_eq {n k : Type*} (G : Matrix n k ℂ) (X : Finset n) (Y : Finset k) :
    hsOn G X Y = ‖WithLp.toLp 2 fun p : X × Y => G p.1 p.2‖ := by
  rw [EuclideanSpace.norm_eq, hsOn]
  congr 1
  rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort X]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort Y fun y => ‖G x y‖ ^ 2).symm

/-- The triangle inequality for the Hilbert–Schmidt norm of a block. -/
private theorem short_hs_add {n k : Type*} (A B : Matrix n k ℂ) (X : Finset n) (Y : Finset k) :
    hsOn (A + B) X Y ≤ hsOn A X Y + hsOn B X Y := by
  simp only [short_hs_eq]
  exact norm_add_le (WithLp.toLp 2 fun p : X × Y => A p.1 p.2)
    (WithLp.toLp 2 fun p : X × Y => B p.1 p.2)

/-- The triangle inequality for a finite sum of blocks. -/
private theorem short_hs_sum {n k ι : Type*} (s : Finset ι) (G : ι → Matrix n k ℂ)
    (X : Finset n) (Y : Finset k) : hsOn (∑ c ∈ s, G c) X Y ≤ ∑ c ∈ s, hsOn (G c) X Y :=
  Finset.le_sum_of_subadditive (fun A : Matrix n k ℂ => hsOn A X Y) (by simp [hsOn])
    (fun A B => short_hs_add A B X Y) s G

/-- The Hilbert–Schmidt norm of a block bounds the action on vectors supported in its columns. -/
private theorem short_mulVec {n m : Type*} [Fintype m] (G : Matrix n m ℂ) (X : Finset n)
    (Y : Finset m) {v : m → ℂ} (hv : ∀ y ∉ Y, v y = 0) :
    Real.sqrt (∑ x ∈ X, ‖G.mulVec v x‖ ^ 2) ≤
      hsOn G X Y * Real.sqrt (∑ y ∈ Y, ‖v y‖ ^ 2) := by
  rw [hsOn, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
  have h0 : G.mulVec v x = ∑ y ∈ Y, G x y * v y :=
    (Finset.sum_subset (Finset.subset_univ Y) fun y _ hy => by rw [hv y hy, mul_zero]).symm
  have h1 : ‖G.mulVec v x‖ ≤ ∑ y ∈ Y, ‖G x y‖ * ‖v y‖ := by
    rw [h0]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => norm_mul_le _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq Y _ _)

/-- The norm on a ball as a sum over the ball. -/
private theorem short_block (v : Site l → ℂ) (i : Site l) (R : ℕ) :
    torusBlock v i R = Real.sqrt (∑ z ∈ tball i R, ‖v z‖ ^ 2) := by
  rw [torusBlock, tball, Finset.sum_filter]

/-- A square bounded by a linear term is bounded by its coefficient. -/
private theorem short_sq_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ^ 2 ≤ c * x) :
    x ≤ c := by
  rcases hx.eq_or_lt with rfl | hx'
  · exact hc
  · rw [pow_two] at h
    exact le_of_mul_le_mul_right h hx'

/-! ### One active centre -/

/-- A column of the inverse on `D`, extended by zero, solves `K f = 0` in `D` away from its
source. -/
private theorem short_column {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    {D : Finset n} (hM : IsUnit (compress K D).det) {w x : n} (hw : w ∈ D) (h : w ≠ x) :
    K.mulVec (fun z => extendOn (compress K D)⁻¹ z x) w = 0 := by
  by_cases hx : x ∈ D
  · have h1 : K.mulVec (fun z => extendOn (compress K D)⁻¹ z x) w =
        (compress K D * (compress K D)⁻¹) ⟨w, hw⟩ ⟨x, hx⟩ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [← Finset.sum_subset (Finset.subset_univ D), ← Finset.sum_coe_sort D]
      · refine Finset.sum_congr rfl fun a _ => ?_
        simp [extendOn, compress, hx]
      · intro a _ ha
        simp [extendOn, ha]
    rw [h1, Matrix.mul_nonsing_inv _ hM, Matrix.one_apply_ne fun e => h (Subtype.ext_iff.1 e)]
  · exact Finset.sum_eq_zero fun z _ => by simp [extendOn, hx]

/-- The inverse of a compression, extended by zero, is self-adjoint. -/
private theorem short_extend_herm {n : Type*} [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (D : Finset n) : (extendOn (compress K D)⁻¹).IsHermitian := by
  have h1 := (compress_isHermitian hK D).inv
  ext x y
  rw [Matrix.conjTranspose_apply]
  by_cases h : x ∈ D ∧ y ∈ D
  · simp only [extendOn, Matrix.of_apply, dite_eq_left h, dite_eq_left h.symm]
    exact h1.apply _ _
  · simp only [extendOn, Matrix.of_apply, dite_eq_right h,
      dite_eq_right (fun c => h (And.symm c)), star_zero]

/-- One error term of the first cut, §4.6 [ext:3.6]: the source enters with norm one for each unit
vector on `Y`, and the sum of squares is over the rows. -/
private theorem short_piece {Λ : ℝ} (hΛ : 1 ≤ Λ) : ∃ C : ℝ, 0 < C ∧ ∀ sg lam s κ E : ℝ,
    IsEdgeSign sg → IsScale lam s κ → ∀ (l : ℕ) [NeZero l], 20 * scaleLen lam s + 2 ≤ l →
    ∀ (V : Site l → ℝ) (D : Finset (Site l)) (i : Site l) (φ θ : Site l → ℝ)
      (X Y : Finset (Site l)), IsUnit (torusK sg lam κ E V).det →
      IsUnit (compress (torusK sg lam κ E V) D).det → tball i (5 * scaleLen lam s) ⊆ D →
      Disjoint X (tball i (5 * scaleLen lam s)) → IsCut (scaleLen lam s) Λ φ →
      IsCut (scaleLen lam s) Λ θ → (∀ x, θ x ≠ 0 → torusDist x i < scaleLen lam s) →
        hsOn (extendOn (compress (torusK sg lam κ E V) D)⁻¹ *
            (Matrix.diagonal fun x => (θ x : ℂ)) * cutComm (torusK sg lam κ E V) φ *
            (torusK sg lam κ E V)⁻¹) X Y ≤
          C * boxWeight sg lam κ E (tball i (10 * scaleLen lam s)) V *
            hsOn (extendOn (compress (torusK sg lam κ E V) D)⁻¹)
              (tball i (5 * scaleLen lam s)) X *
            (1 + hsOn (torusK sg lam κ E V)⁻¹ (tball i (5 * scaleLen lam s)) Y) := by
  obtain ⟨C, hC, hb⟩ := cut_bilinear hΛ
  refine ⟨C, hC, ?_⟩
  intro sg lam s κ E hsg hS l _ hl V D i φ θ X Y hu hM hD hX hφ hθ hθi
  set L := scaleLen lam s with hL
  have hK := torusK_isHermitian sg lam κ E V
  set K := torusK sg lam κ E V with hKdef
  set N := extendOn (compress K D)⁻¹ with hN
  have hNh : N.IsHermitian := short_extend_herm hK D
  set W := boxWeight sg lam κ E (tball i (10 * L)) V with hW
  have hW0 : 0 ≤ W := zero_le_one.trans (opWeight_spec _).1
  set Z := hsOn K⁻¹ (tball i (5 * L)) Y with hZ
  have hZ0 : 0 ≤ Z := short_hs_nonneg _ _ _
  set G := N * (Matrix.diagonal fun x => (θ x : ℂ)) * cutComm K φ * K⁻¹ with hG
  have hrow : ∀ x ∈ X, ∑ y ∈ Y, ‖G x y‖ ^ 2 ≤
      (C * W * (1 + Z)) ^ 2 * ∑ z ∈ tball i (5 * L), ‖N z x‖ ^ 2 := by
    intro x hx
    set S : ℝ := ∑ y ∈ Y, ‖G x y‖ ^ 2 with hSdef
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    set v : Site l → ℂ := fun y => if y ∈ Y then star (G x y) else 0 with hv
    have hvY : ∑ y ∈ Y, ‖v y‖ ^ 2 = S :=
      Finset.sum_congr rfl fun y hy => by rw [hv]; simp only [ite_eq_left hy, norm_star]
    set f : Site l → ℂ := fun z => N z x with hf
    set u := K⁻¹.mulVec v with hudef
    have hKu : K.mulVec u = v := by
      rw [hudef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hu, Matrix.one_mulVec]
    have hKf : ∀ w ∈ tball i (5 * L), K.mulVec f w = 0 := fun w hw =>
      short_column hM (hD hw) fun e => Finset.disjoint_left.1 hX hx (e ▸ hw)
    have h1 := hb sg lam s κ E hsg hS l hl V i φ θ hφ hθ hθi f u hKf
    rw [← hKdef, ← hL, ← hW, hKu] at h1
    have h2 : ∑ z, star ((θ z : ℂ) * f z) * (cutComm K φ).mulVec u z = (S : ℂ) := by
      have e1 : G.mulVec v x = (S : ℂ) := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.sum_subset (Finset.subset_univ Y) fun y _ hy => by simp [hv, hy], hSdef]
        push_cast
        refine Finset.sum_congr rfl fun y hy => ?_
        simp only [hv, ite_eq_left hy]
        exact Complex.mul_conj' _
      have e2 : G.mulVec v = N.mulVec ((Matrix.diagonal fun x => (θ x : ℂ)).mulVec
          ((cutComm K φ).mulVec u)) := by
        simp only [hG, hudef, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [← e1, e2]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.mulVec_diagonal, star_mul',
        show star (θ z : ℂ) = (θ z : ℂ) from Complex.conj_ofReal _, hf, hNh.apply x z]
      ring
    rw [h2, Complex.norm_real, Real.norm_of_nonneg hS0] at h1
    have h3 : torusBlock v i (5 * L) ≤ Real.sqrt S := by
      rw [short_block]
      refine Real.sqrt_le_sqrt ?_
      have e : ∑ y, ‖v y‖ ^ 2 = ∑ y ∈ Y, ‖v y‖ ^ 2 :=
        (Finset.sum_subset (Finset.subset_univ Y) fun y _ hy => by simp [hv, hy]).symm
      rw [← hvY, ← e]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have h4 : torusBlock u i (5 * L) ≤ Z * Real.sqrt S := by
      have := short_mulVec K⁻¹ (tball i (5 * L)) Y (v := v) fun y hy => ite_eq_right hy
      rwa [hvY, ← short_block] at this
    have hF0 : 0 ≤ torusBlock f i (5 * L) := Real.sqrt_nonneg _
    have h5 : Real.sqrt S ≤ C * W * torusBlock f i (5 * L) * (1 + Z) := by
      refine short_sq_le (Real.sqrt_nonneg _) (by positivity) ?_
      rw [Real.sq_sqrt hS0]
      refine h1.trans ?_
      have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 h3)
        (by positivity : 0 ≤ C * W * torusBlock f i (5 * L))
      linarith
    have h7 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
    rw [Real.sq_sqrt hS0] at h7
    refine h7.trans_eq ?_
    rw [short_block, mul_right_comm, mul_pow _ (Real.sqrt _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have e : C * W * hsOn N (tball i (5 * L)) X * (1 + Z) =
      Real.sqrt ((C * W * (1 + Z)) ^ 2 * ∑ x ∈ X, ∑ z ∈ tball i (5 * L), ‖N z x‖ ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hsOn, Finset.sum_comm]
    ring
  rw [e]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hrow

/-! ### The commutator over the active centres -/

/-- The squares of the hats over the active centres reproduce the commutator, §4.4 [ext:3.4]. -/
private theorem short_hats {L : ℕ} {θ : Site l → Site l → ℝ}
    (hθ : ∀ c x, θ c x ≠ 0 → torusDist x c < L) (h1 : ∀ x, ∑ c ∈ hatNodes l L, θ c x ^ 2 = 1)
    (sg lam κ E : ℝ) (V φ : Site l → ℝ) :
    ∑ c ∈ cutNodes L φ, (Matrix.diagonal fun x => ((θ c x ^ 2 : ℝ) : ℂ)) *
      cutComm (torusK sg lam κ E V) φ = cutComm (torusK sg lam κ E V) φ := by
  classical
  ext x y
  rw [Matrix.sum_apply]
  simp only [Matrix.diagonal_mul]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  by_cases h : cutComm (torusK sg lam κ E V) φ x y = 0
  · rw [h, mul_zero]
  · have hφ : φ x ≠ φ y := fun e => h (by simp [cutComm, e])
    have hK : torusK sg lam κ E V x y ≠ 0 := fun e => h (by simp [cutComm, e])
    have hxy : x ≠ y := fun e => hφ (by rw [e])
    have hh : hopping l x y ≠ 0 := fun h0 => hK (by simp [torusK, torusH, h0, hxy])
    have h2 : ∑ c ∈ cutNodes L φ, θ c x ^ 2 = 1 := by
      rw [← h1 x]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hc' => ?_
      by_contra h0
      exact hc' (Finset.mem_filter.2 ⟨hc, x, y, hh, hφ, hθ c x fun e => h0 (by rw [e]; ring)⟩)
    rw [h2, Complex.ofReal_one, one_mul]

/-- A gapped compression is invertible. -/
private theorem short_unit {sg lam κ E g : ℝ} (hg : 0 < g) {D : Finset (Site l)} {V : Site l → ℝ}
    (h : HasGap sg lam κ E g D V) : IsUnit (compress (torusK sg lam κ E V) D).det := by
  rw [isUnit_iff_ne_zero,
    (compress_isHermitian (torusK_isHermitian sg lam κ E V) D).det_eq_prod_eigenvalues]
  exact Finset.prod_ne_zero_iff.2 fun i _ =>
    Complex.ofReal_ne_zero.2 (hg.trans_le (h i)).ne'

end Helpers

/-- The Hilbert–Schmidt norm of a block of a gapped inverse with one power of the weight,
§4.6 [ext:3.6]. -/
private theorem short_gap {g : ℝ} (hg : 0 < g) : ∃ C : ℝ, 0 < C ∧ ∀ sg lam s κ E : ℝ,
    IsEdgeSign sg → IsScale lam s κ → ∀ (l : ℕ) [NeZero l] (V : Site l → ℝ)
    (D : Finset (Site l)), HasGap sg lam κ E g D V → ∀ (X Y : Finset (Site l)) (m : ℕ),
      (∀ x ∈ X, ∀ y ∈ Y, m ≤ torusDist x y) →
        hsOn (extendOn (compress (torusK sg lam κ E V) D)⁻¹) X Y ≤
          C * boxWeight sg lam κ E D V * Real.exp (-(conjRate g / 4 * (m / scaleLen lam s))) := by
  obtain ⟨C, hC, h⟩ := gapInv_hsOn_le hg
  refine ⟨C + 1, by positivity, ?_⟩
  intro sg lam s κ E hsg hS l _ V D hD X Y m hm
  have hW1 : 1 ≤ boxWeight sg lam κ E D V := (opWeight_spec _).1
  refine (sq_le_sq₀ (short_hs_nonneg _ _ _) (by positivity)).1
    ((h sg lam s κ E hsg hS l V D hD X Y m hm).trans ?_)
  generalize boxWeight sg lam κ E D V = W at hW1
  rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]
  have e : -(conjRate g * m / (2 * (scaleLen lam s : ℝ))) =
      ((2 : ℕ) : ℝ) * -(conjRate g / 4 * (m / scaleLen lam s)) := by
    push_cast
    ring
  rw [e]
  gcongr
  · nlinarith
  · nlinarith

/-- The exponential of `d - 20 L` against that of `d`. -/
private theorem short_exp {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1) {d L : ℕ} (hL : 1 ≤ L) :
    Real.exp (-(a / 4 * (((d - 20 * L : ℕ) : ℝ) / L))) ≤
      Real.exp 5 * Real.exp (-(a / 4) * d / L) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 : (d : ℝ) ≤ ((d - 20 * L : ℕ) : ℝ) + 20 * L := by
    exact_mod_cast (by omega : d ≤ d - 20 * L + 20 * L)
  have h2 : (d : ℝ) / L ≤ ((d - 20 * L : ℕ) : ℝ) / L + 20 := by
    rw [div_add' _ _ _ hL0.ne']
    gcongr
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ a / 4)
  have e : -(a / 4) * (d : ℝ) / L = -(a / 4 * (d / L)) := by ring
  rw [e]
  linarith

/-- One cut with its direct term on the gap event, §4.6 [ext:3.6]: the source of the
inhomogeneous case of (4.10) [fmm:bilinear] gives the summand `1`. -/
theorem first_cut_le {g : ℝ} (hg : 0 < g) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ sg lam s κ E : ℝ,
    IsEdgeSign sg → IsScale lam s κ → ∀ (l : ℕ) [NeZero l] (r : ℕ), 64 ≤ r →
    12 * r * scaleLen lam s + 2 ≤ l → ∀ (V : Site l → ℝ) (x y : Site l),
      IsUnit (torusK sg lam κ E V).det →
      HasGap sg lam κ E g (tball x (6 * r * scaleLen lam s)) V →
        hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * scaleLen lam s))
            (tball y (10 * scaleLen lam s)) ≤
          C * boxWeight sg lam κ E (tball x (6 * r * scaleLen lam s)) V ^ 2 *
            (Real.exp (-c * torusDist x y / scaleLen lam s) + Real.exp (-c * r) *
              ∑ i ∈ cutNodes (scaleLen lam s)
                  (radCut x (2 * r * scaleLen lam s) (r * scaleLen lam s)),
                (1 + hsOn (torusK sg lam κ E V)⁻¹ (tball i (10 * scaleLen lam s))
                  (tball y (10 * scaleLen lam s)))) := by
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨C₁, hC₁, hgap⟩ := short_gap hg
  obtain ⟨C₂, hC₂, hpc⟩ := short_piece hπ
  obtain ⟨C₃, hC₃, hnod⟩ := cutNodes_radCut
  have ha0 : 0 < conjRate g := lt_min one_pos (by positivity)
  have ha1 : conjRate g ≤ 1 := min_le_left _ _
  refine ⟨conjRate g / 4, C₁ * Real.exp 5 + C₂ * C₁, by positivity, by positivity, ?_⟩
  intro sg lam s κ E hsg hS l _ r hr hl V x y hu hG
  obtain ⟨hκ, hL⟩ := short_scale hS
  have hgap' := hgap sg lam s κ E hsg hS l V _ hG
  have hpc' := hpc sg lam s κ E hsg hS l
  have hM := short_unit hg hG
  have hrL : 64 * scaleLen lam s ≤ r * scaleLen lam s := Nat.mul_le_mul_right _ hr
  have e2 : 2 * r * scaleLen lam s = 2 * (r * scaleLen lam s) := by ring
  have e6 : 6 * r * scaleLen lam s = 6 * (r * scaleLen lam s) := by ring
  have e12 : 12 * r * scaleLen lam s = 12 * (r * scaleLen lam s) := by ring
  rw [e2]
  rw [e12] at hl
  rw [e6] at hG hgap' hM ⊢
  have hW : ∀ i, tball i (10 * scaleLen lam s) ⊆ tball x (6 * (r * scaleLen lam s)) →
      boxWeight sg lam κ E (tball i (10 * scaleLen lam s)) V ≤
        boxWeight sg lam κ E (tball x (6 * (r * scaleLen lam s))) V := fun i hi =>
    opWeight_compress_le (torusK_isHermitian sg lam κ E V) hi
  have hW1 : 1 ≤ boxWeight sg lam κ E (tball x (6 * (r * scaleLen lam s))) V := (opWeight_spec _).1
  have hWi : ∀ i, 0 ≤ boxWeight sg lam κ E (tball i (10 * scaleLen lam s)) V := fun i =>
    zero_le_one.trans (opWeight_spec _).1
  have hexp := fun d : ℕ => short_exp (d := d) ha0.le ha1 hL
  generalize boxWeight sg lam κ E (tball x (6 * (r * scaleLen lam s))) V = W at hW hW1 hgap' ⊢
  obtain ⟨-, hnφ⟩ := hnod l (scaleLen lam s) (2 * (r * scaleLen lam s)) (r * scaleLen lam s) x
    hL (by omega) (by omega)
  have hrat : ((r * scaleLen lam s : ℕ) : ℝ) / scaleLen lam s = r := by
    have : (scaleLen lam s : ℝ) ≠ 0 := by exact_mod_cast (by omega : scaleLen lam s ≠ 0)
    push_cast
    field_simp
  have hcut : IsCut (scaleLen lam s) Real.pi
      (radCut x (2 * (r * scaleLen lam s)) (r * scaleLen lam s)) := by
    refine (radCut_isCut hL ?_ x _).1
    have h1 : (scaleLen lam s : ℝ) ≤ ((r * scaleLen lam s : ℕ) : ℝ) := by
      exact_mod_cast (by omega : scaleLen lam s ≤ r * scaleLen lam s)
    exact h1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hπ)
  have hφ1 : ∀ z ∈ tball x (10 * scaleLen lam s),
      radCut x (2 * (r * scaleLen lam s)) (r * scaleLen lam s) z = 1 := by
    intro z hz
    rw [short_mem] at hz
    have h1 : (torusDist z x : ℝ) ≤ ((2 * (r * scaleLen lam s) : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    have h2 : (0 : ℝ) < ((r * scaleLen lam s : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have h3 : 1 ≤ (((2 * (r * scaleLen lam s) : ℕ) : ℝ) + ((r * scaleLen lam s : ℕ) : ℝ) -
        torusDist z x) / ((r * scaleLen lam s : ℕ) : ℝ) := by
      rw [le_div_iff₀ h2]
      linarith
    rw [radCut, min_eq_left h3, max_eq_right zero_le_one]
  have hφD : ∀ z ∉ tball x (6 * (r * scaleLen lam s)),
      radCut x (2 * (r * scaleLen lam s)) (r * scaleLen lam s) z = 0 := by
    intro z hz
    rw [short_mem] at hz
    have h1 : ((2 * (r * scaleLen lam s) : ℕ) : ℝ) + ((r * scaleLen lam s : ℕ) : ℝ) ≤
        torusDist z x := by exact_mod_cast (by omega)
    exact max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))
  set φ := radCut x (2 * (r * scaleLen lam s)) (r * scaleLen lam s) with hφdef
  obtain ⟨θ, hθ01, hθs, hθ1, hθL⟩ := torusHats (l := l) hL (by omega)
  have hsq : ∀ c, IsCut (scaleLen lam s) Real.pi fun z => θ c z ^ 2 := fun c =>
    ⟨fun z => ⟨sq_nonneg _, pow_le_one₀ (hθ01 c z).1 (hθ01 c z).2⟩,
      fun a b hab => (hθL a b hab).2 c⟩
  have hsupp : ∀ c z, θ c z ^ 2 ≠ 0 → torusDist z c < scaleLen lam s := fun c z h =>
    hθs c z fun e => h (by rw [e]; ring)
  have hhat := short_hats hθs hθ1 sg lam κ E V φ
  -- the direct term
  have hdir := (hgap' (tball x (10 * scaleLen lam s)) (tball y (10 * scaleLen lam s)) _
    short_far).trans (mul_le_mul_of_nonneg_left (hexp (torusDist x y)) (by positivity))
  -- the error terms
  have herr : ∀ i ∈ cutNodes (scaleLen lam s) φ,
      hsOn (extendOn (compress (torusK sg lam κ E V) (tball x (6 * (r * scaleLen lam s))))⁻¹ *
        (Matrix.diagonal fun z => ((θ i z ^ 2 : ℝ) : ℂ)) * cutComm (torusK sg lam κ E V) φ *
        (torusK sg lam κ E V)⁻¹) (tball x (10 * scaleLen lam s)) (tball y (10 * scaleLen lam s)) ≤
      C₂ * C₁ * W ^ 2 * Real.exp (-(conjRate g / 4) * r) *
        (1 + hsOn (torusK sg lam κ E V)⁻¹ (tball i (10 * scaleLen lam s))
          (tball y (10 * scaleLen lam s))) := by
    intro i hi
    have h1 := hnφ i hi
    have h10 : tball i (10 * scaleLen lam s) ⊆ tball x (6 * (r * scaleLen lam s)) := by
      intro z hz
      rw [short_mem] at hz ⊢
      have := short_tri z i x
      omega
    have h5 : tball i (5 * scaleLen lam s) ⊆ tball i (10 * scaleLen lam s) := by
      intro z hz
      rw [short_mem] at hz ⊢
      omega
    have hdist : ∀ u ∈ tball i (5 * scaleLen lam s), ∀ v ∈ tball x (10 * scaleLen lam s),
        r * scaleLen lam s ≤ torusDist u v := by
      intro u hu v hv
      rw [short_mem] at hu hv
      have h2 := short_tri i u x
      have h3 := short_tri u v x
      rw [short_symm i u] at h2
      omega
    have hdisj : Disjoint (tball x (10 * scaleLen lam s)) (tball i (5 * scaleLen lam s)) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      have h2 := hdist z hz' z hz
      have h3 : torusDist z z = 0 := by simp [torusDist, cyclicDist]
      omega
    have h2 := hpc' (by omega) V _ i φ (fun z => θ i z ^ 2) (tball x (10 * scaleLen lam s))
      (tball y (10 * scaleLen lam s)) hu hM (h5.trans h10) hdisj hcut (hsq i) (hsupp i)
    have h3 := hgap' (tball i (5 * scaleLen lam s)) (tball x (10 * scaleLen lam s))
      (r * scaleLen lam s) hdist
    rw [hrat, ← neg_mul] at h3
    have h4 := short_hs_mono (torusK sg lam κ E V)⁻¹ (tball y (10 * scaleLen lam s)) h5
    have h6 := short_hs_nonneg (torusK sg lam κ E V)⁻¹ (tball i (5 * scaleLen lam s))
      (tball y (10 * scaleLen lam s))
    have h7 := short_hs_nonneg (extendOn (compress (torusK sg lam κ E V)
      (tball x (6 * (r * scaleLen lam s))))⁻¹) (tball i (5 * scaleLen lam s))
      (tball x (10 * scaleLen lam s))
    refine h2.trans ?_
    calc _ ≤ C₂ * W * (C₁ * W * Real.exp (-(conjRate g / 4) * r)) *
          (1 + hsOn (torusK sg lam κ E V)⁻¹ (tball i (10 * scaleLen lam s))
            (tball y (10 * scaleLen lam s))) := by
          have h8 := hW i h10
          have h9 := hWi i
          gcongr
      _ = _ := by ring
  have hmain : hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * scaleLen lam s))
      (tball y (10 * scaleLen lam s)) ≤
      hsOn (extendOn (compress (torusK sg lam κ E V) (tball x (6 * (r * scaleLen lam s))))⁻¹)
        (tball x (10 * scaleLen lam s)) (tball y (10 * scaleLen lam s)) +
      ∑ i ∈ cutNodes (scaleLen lam s) φ,
        hsOn (extendOn (compress (torusK sg lam κ E V) (tball x (6 * (r * scaleLen lam s))))⁻¹ *
          (Matrix.diagonal fun z => ((θ i z ^ 2 : ℝ) : ℂ)) * cutComm (torusK sg lam κ E V) φ *
          (torusK sg lam κ E V)⁻¹) (tball x (10 * scaleLen lam s))
            (tball y (10 * scaleLen lam s)) := by
    set K := torusK sg lam κ E V with hK
    set N := extendOn (compress K (tball x (6 * (r * scaleLen lam s))))⁻¹ with hN
    have hsum : ∑ i ∈ cutNodes (scaleLen lam s) φ,
        N * (Matrix.diagonal fun z => ((θ i z ^ 2 : ℝ) : ℂ)) * cutComm K φ * K⁻¹ =
          N * cutComm K φ * K⁻¹ := by
      conv_rhs => rw [← hhat]
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
    have h1 : hsOn K⁻¹ (tball x (10 * scaleLen lam s)) (tball y (10 * scaleLen lam s)) ≤
        hsOn (N * (Matrix.diagonal fun z => (φ z : ℂ)) + N * cutComm K φ * K⁻¹)
          (tball x (10 * scaleLen lam s)) (tball y (10 * scaleLen lam s)) := by
      refine short_hs_entry fun a ha b _ => le_of_eq ?_
      have h2 := cut_first hu hM hφD (fun _ _ _ => rfl) a b
      rw [hφ1 a ha, Complex.ofReal_one, one_mul] at h2
      rw [h2, Matrix.add_apply, Matrix.mul_diagonal]
    refine h1.trans ((short_hs_add _ _ _ _).trans (add_le_add ?_ ?_))
    · refine short_hs_entry fun a _ b _ => ?_
      rw [Matrix.mul_diagonal, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hcut.1 b).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (hcut.1 b).2
    · rw [← hsum]
      exact short_hs_sum _ _ _ _
  refine (hmain.trans (add_le_add hdir (Finset.sum_le_sum herr))).trans ?_
  rw [← Finset.mul_sum]
  have hS0 : 0 ≤ ∑ i ∈ cutNodes (scaleLen lam s) φ,
      (1 + hsOn (torusK sg lam κ E V)⁻¹ (tball i (10 * scaleLen lam s))
        (tball y (10 * scaleLen lam s))) :=
    Finset.sum_nonneg fun i _ => add_nonneg zero_le_one (short_hs_nonneg _ _ _)
  generalize ∑ i ∈ cutNodes (scaleLen lam s) φ,
    (1 + hsOn (torusK sg lam κ E V)⁻¹ (tball i (10 * scaleLen lam s))
      (tball y (10 * scaleLen lam s))) = S at hS0 ⊢
  have hWW : W ≤ W ^ 2 := le_self_pow₀ hW1 two_ne_zero
  have hq := Real.exp_pos (-(conjRate g / 4) * torusDist x y / scaleLen lam s)
  generalize Real.exp (-(conjRate g / 4) * torusDist x y / scaleLen lam s) = q at hq ⊢
  have hw := Real.exp_pos (-(conjRate g / 4) * r)
  generalize Real.exp (-(conjRate g / 4) * r) = w at hw ⊢
  have t1 : C₁ * W * (Real.exp 5 * q) ≤ C₁ * W ^ 2 * (Real.exp 5 * q) := by gcongr
  have t2 : 0 ≤ C₂ * C₁ * W ^ 2 * q := by positivity
  have t3 : 0 ≤ C₁ * Real.exp 5 * W ^ 2 * (w * S) := by positivity
  nlinarith

/-! ### Measurability and means -/

/-- The entries of `K` are measurable in the potential. -/
private theorem short_entry {l : ℕ} [NeZero l] (sg lam κ E : ℝ) (x y : Site l) :
    Measurable fun V : Site l → ℝ => torusK sg lam κ E V x y := by
  by_cases h : x = y
  · subst h
    simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_eq]
    fun_prop
  · simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ h]
    fun_prop

/-- The Hilbert–Schmidt norm of a block of the resolvent is measurable in the potential. -/
private theorem short_hs_measurable {l : ℕ} [NeZero l] (sg lam κ E : ℝ) (X Y : Finset (Site l)) :
    Measurable fun V : Site l → ℝ => hsOn (torusK sg lam κ E V)⁻¹ X Y :=
  (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
    (matrix_inv_measurable (short_entry sg lam κ E) x y).norm.pow_const 2).sqrt

/-- The weight is measurable in the potential. -/
private theorem short_box_measurable {l : ℕ} [NeZero l] (sg lam κ E : ℝ) (D : Finset (Site l)) :
    Measurable fun V : Site l → ℝ => boxWeight sg lam κ E D V := by
  refine (opWeight_continuous (fun V : Site l → ℝ => compress_isHermitian
    (torusK_isHermitian sg lam κ E V) D) ?_).measurable
  refine continuous_matrix fun x y => ?_
  simp only [compress, torusK, torusH, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.add_apply]
  by_cases h : (x : Site l) = y
  · rw [h]
    simp only [Matrix.diagonal_apply_eq]
    fun_prop
  · simp only [Matrix.diagonal_apply_ne _ h]
    fun_prop

section Means

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The mean of a multiple. -/
private theorem short_mean_mul {f : Ω → ℝ} {a c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal a) :
    ∫⁻ ω, ENNReal.ofReal (c * f ω) ∂μ ≤ ENNReal.ofReal (c * a) := by
  simp only [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr

/-- The mean of a sum of two terms. -/
private theorem short_mean_add {f g : Ω → ℝ} {a b : ℝ} (hf : Measurable f) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal a)
    (h' : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ ≤ ENNReal.ofReal b) :
    ∫⁻ ω, ENNReal.ofReal (f ω + g ω) ∂μ ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_add ha hb]
  refine (lintegral_mono fun ω => ENNReal.ofReal_add_le).trans ?_
  rw [lintegral_add_left hf.ennreal_ofReal]
  exact add_le_add h h'

/-- The mean of a sum of terms with a common bound. -/
private theorem short_mean_sum {ι : Type*} (S : Finset ι) {f : ι → Ω → ℝ} {a b : ℝ}
    (hf : ∀ i, Measurable (f i)) (hf0 : ∀ i ω, 0 ≤ f i ω) (ha : 0 ≤ a) (hS : (S.card : ℝ) ≤ b)
    (h : ∀ i ∈ S, ∫⁻ ω, ENNReal.ofReal (f i ω) ∂μ ≤ ENNReal.ofReal a) :
    ∫⁻ ω, ENNReal.ofReal (∑ i ∈ S, f i ω) ∂μ ≤ ENNReal.ofReal (b * a) := by
  simp only [ENNReal.ofReal_sum_of_nonneg fun i _ => hf0 i _]
  rw [lintegral_finsetSum _ fun i _ => (hf i).ennreal_ofReal]
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
  rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  gcongr

/-- An exceptional event, §4.6 [ext:3.6]: off `B` a pointwise bound, on `B` the second moment; the
Cauchy–Schwarz inequality is used with the weight `t`. -/
private theorem short_split {f G : Ω → ℝ} {B : Set Ω} {t b M N : ℝ} (hf : Measurable f)
    (ht : 0 < t) (hb : 0 ≤ b) (hM : 0 ≤ M) (hN : 0 ≤ N) (hG : ∀ ω, 0 ≤ G ω)
    (hgood : ∀ᵐ ω ∂μ, ω ∉ B → f ω ≤ G ω) (hB : μ B ≤ ENNReal.ofReal b)
    (hGN : ∫⁻ ω, ENNReal.ofReal (G ω) ∂μ ≤ ENNReal.ofReal N)
    (hfM : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ ≤ ENNReal.ofReal M) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal (N + (t * b + t⁻¹ * M)) := by
  obtain ⟨B', hBB, hB'm, hB'⟩ := exists_measurable_superset μ B
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (f ω) ≤
      ENNReal.ofReal ((t * B'.indicator 1 ω + t⁻¹ * f ω ^ 2) + G ω) := by
    refine hgood.mono fun ω h => ENNReal.ofReal_le_ofReal ?_
    have h2 : 0 ≤ t⁻¹ * f ω ^ 2 := by positivity
    by_cases hω : ω ∈ B'
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      have h3 : t * 1 + t⁻¹ * f ω ^ 2 - f ω = t⁻¹ * ((f ω - t / 2) ^ 2 + 3 / 4 * t ^ 2) := by
        field_simp
        ring
      have h4 : 0 ≤ t⁻¹ * ((f ω - t / 2) ^ 2 + 3 / 4 * t ^ 2) := by positivity
      linarith [hG ω]
    · rw [Set.indicator_of_notMem hω]
      linarith [h fun hc => hω (hBB hc)]
  refine (lintegral_mono_ae hpt).trans ?_
  have hi : Measurable (B'.indicator (1 : Ω → ℝ)) := measurable_one.indicator hB'm
  rw [add_comm N]
  refine short_mean_add ((hi.const_mul t).add ((hf.pow_const 2).const_mul _)) (by positivity) hN
    (short_mean_add (hi.const_mul t) (by positivity) (by positivity)
      (short_mean_mul ht.le ?_) (short_mean_mul (by positivity) hfM)) hGN
  have e : ∀ ω, ENNReal.ofReal (B'.indicator (1 : Ω → ℝ) ω) = B'.indicator 1 ω := fun ω => by
    by_cases hω : ω ∈ B' <;> simp [hω]
  simp only [e]
  rw [lintegral_indicator_one hB'm, hB']
  exact hB

end Means

/-! ### The two cases of (4.15) [fmm:short] -/

/-- The moment of a block from a bound on the gap event of a set `D`, §4.6 [ext:3.6]: on the
exceptional event the bound without decay at the exponent `1/8` is used. -/
private theorem short_moment {τ₀ : ℝ} (hτ : 0 < τ₀) : ∃ (b₀ : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ sg lam s κ E : ℝ, IsEdgeSign sg → IsScale lam s κ →
      shiftedEdge lam + τ₀ * (lam * Real.sqrt s) ^ 2 ≤ E → ∀ (l : ℕ) [NeZero l],
      b₀ * scaleLen lam s ≤ l → 500 * scaleLen lam s ≤ l → ∀ (x y : Site l) (ρ : ℕ),
      scaleLen lam s ≤ ρ → ∀ D ⊆ tball x ρ, ∀ (G : (Site l → ℝ) → ℝ) (N : ℝ), 0 ≤ N →
      (∀ V, 0 ≤ G V) → (∀ V, IsUnit (torusK sg lam κ E V).det → HasGap sg lam κ E (τ₀ / 4) D V →
        hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * scaleLen lam s))
          (tball y (10 * scaleLen lam s)) ^ (1 / 16 : ℝ) ≤ G V) →
      ∫⁻ V, ENNReal.ofReal (G V) ∂noiseLaw l ≤ ENNReal.ofReal N →
        ∫⁻ V, ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * scaleLen lam s))
            (tball y (10 * scaleLen lam s)) ^ (1 / 16 : ℝ)) ∂noiseLaw l ≤
          ENNReal.ofReal (N + C * (((ρ : ℝ) / scaleLen lam s) ^ 2 + 1) *
            (s * Real.exp (-c * s))) := by
  obtain ⟨b₀, c₁, C₁, hc₁, hC₁, hgap⟩ := dirGap_prob hτ
  obtain ⟨C₂, hC₂, hap⟩ := block_apriori (q := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨b₀, c₁ / 2, C₁ + C₂, by positivity, by positivity, ?_⟩
  intro sg lam s κ E hsg hS hE l _ hl hl' x y ρ hρ D hD G N hN hG hgood hGN
  obtain ⟨hκ, hL⟩ := short_scale hS
  have hs1 := hS.one_le
  have hE0 : shiftedEdge lam ≤ E + (1 - 1) * (lam * Real.sqrt s) ^ 2 := by
    have : 0 ≤ τ₀ * (lam * Real.sqrt s) ^ 2 := by positivity
    linarith
  have h1 := hgap sg lam s κ E hsg hS hE l hl x ρ hρ D hD
  have h2 := hap sg lam s κ E 1 hsg hS le_rfl hE0 l hl' x y
  rw [Real.one_rpow, mul_one] at h2
  have e : ∀ V : Site l → ℝ, hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * scaleLen lam s))
      (tball y (10 * scaleLen lam s)) ^ (1 / 8 : ℝ) =
      (hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * scaleLen lam s))
        (tball y (10 * scaleLen lam s)) ^ (1 / 16 : ℝ)) ^ 2 := fun V => by
    rw [← Real.rpow_mul_natCast (short_hs_nonneg _ _ _)]
    norm_num
  simp only [e] at h2
  refine (short_split (t := Real.exp (c₁ / 2 * s))
    ((short_hs_measurable sg lam κ E _ _).pow_const _) (Real.exp_pos _) (by positivity)
    (by positivity) hN hG (((torusK_ae_isUnit sg E hS.lam_pos.ne' hκ.ne').mono
      fun V hu hV => hgood V hu.1 (not_not.1 hV))) h1 hGN h2).trans
    (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_))
  generalize (ρ : ℝ) / scaleLen lam s = q
  have e1 : Real.exp (c₁ / 2 * s) * (C₁ * q ^ 2 * Real.exp (-c₁ * s)) =
      C₁ * q ^ 2 * Real.exp (-(c₁ / 2) * s) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [e1, ← Real.exp_neg, ← neg_mul]
  have hw := Real.exp_pos (-(c₁ / 2) * s)
  generalize Real.exp (-(c₁ / 2) * s) = w at hw ⊢
  have h3 : Real.sqrt s ≤ s := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  calc C₁ * q ^ 2 * w + w * (C₂ * Real.sqrt s) ≤ C₁ * q ^ 2 * (s * w) + w * (C₂ * s) := by
        gcongr
        exact le_mul_of_one_le_left hw.le hs1
    _ ≤ C₁ * q ^ 2 * (s * w) + w * (C₂ * s) + (C₂ * q ^ 2 + C₁) * (s * w) :=
        le_add_of_nonneg_right (by positivity)
    _ = (C₁ + C₂) * (q ^ 2 + 1) * (s * w) := by ring

/-- The choice of `s₀` after `A`, §4.6 [ext:3.6]: the exceptional event is smaller than any fixed
exponential of `r`. -/
private theorem short_absorb {b c A : ℝ} (hb : 0 < b) (hc : 0 < c) (hA : 0 < A) (R : ℕ) :
    ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → R ≤ cutRad A s ∧
      s * Real.exp (-c * s) ≤ Real.exp (-(b * cutRad A s)) := by
  have htu : Filter.Tendsto (fun s : ℝ => 2 + s) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ _ Filter.tendsto_id
  have e1 : ∀ᶠ s : ℝ in Filter.atTop, (R : ℝ) ≤ A * Real.log (2 + s) :=
    ((Real.tendsto_log_atTop.comp htu).const_mul_atTop hA).eventually_ge_atTop _
  have e2 : ∀ᶠ s : ℝ in Filter.atTop, Real.exp (2 * c + b) *
      ((2 + s) ^ (1 + b * A) * Real.exp (-c * (2 + s))) ≤ 1 := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 + b * A) c hc).comp
      htu).const_mul (Real.exp (2 * c + b))
    rw [mul_zero] at h
    exact h.eventually_le_const one_pos
  obtain ⟨s₁, hs₁⟩ := Filter.eventually_atTop.1 (e1.and e2)
  refine ⟨max 1 s₁, le_max_left _ _, fun s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hs₁ s ((le_max_right _ _).trans hs)
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  refine ⟨by exact_mod_cast h1.trans (Nat.le_ceil _), ?_⟩
  have hu0 : 0 < 2 + s := by linarith
  have hr : (cutRad A s : ℝ) ≤ A * Real.log (2 + s) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hA.le (Real.log_nonneg (by linarith)))).le
  have hr' : Real.exp (b * cutRad A s) ≤ Real.exp b * (2 + s) ^ (b * A) := by
    rw [Real.rpow_def_of_pos hu0, ← Real.exp_add]
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left hr hb.le).trans_eq ?_)
    ring
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ h2
  calc s * Real.exp (-c * s) * Real.exp (b * cutRad A s) ≤
        (2 + s) * Real.exp (-c * s) * (Real.exp b * (2 + s) ^ (b * A)) := by
        gcongr
        linarith
    _ = _ := by
        rw [Real.rpow_add hu0, Real.rpow_one, Real.exp_add,
          show -c * s = 2 * c + -c * (2 + s) by ring, Real.exp_add]
        ring

/-- One constant serves as the prefactor and as the power of `1 + r` in (4.15) [fmm:short]. -/
private theorem short_final {K r z : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z) :
    K * (1 + r) ^ 4 * z ≤ max 4 K * (1 + r) ^ (max 4 K) * z := by
  have h1 : (1 + r) ^ 4 ≤ (1 + r) ^ (max 4 K) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact le_max_left _ _)
  have h2 : 0 ≤ max 4 K := le_trans (by norm_num) (le_max_left _ _)
  gcongr
  exact le_max_right _ _

/-- The first cut at the exponent `1/16`, sample by sample: `x^p` is subadditive, and the products
of the weight with a block are split. -/
private theorem short_power {ι : Type*} (S : Finset ι) {X : ι → ℝ} {Z C W q w : ℝ} (hZ : 0 ≤ Z)
    (hX : ∀ i, 0 ≤ X i) (hC : 0 ≤ C) (hW : 1 ≤ W) (hq : 0 ≤ q) (hw : 0 ≤ w)
    (h : Z ≤ C * W ^ 2 * (q + w * ∑ i ∈ S, (1 + X i))) :
    Z ^ (1 / 16 : ℝ) ≤ C ^ (1 / 16 : ℝ) * (q ^ (1 / 16 : ℝ) * W +
      w ^ (1 / 16 : ℝ) * ∑ i ∈ S, (2 * W + X i ^ (1 / 8 : ℝ))) := by
  have hW0 : 0 ≤ W := by linarith
  have hS0 : ∀ i ∈ S, 0 ≤ 1 + X i := fun i _ => add_nonneg zero_le_one (hX i)
  have hS := Finset.sum_nonneg hS0
  have h1 : (q + w * ∑ i ∈ S, (1 + X i)) ^ (1 / 16 : ℝ) ≤ q ^ (1 / 16 : ℝ) +
      w ^ (1 / 16 : ℝ) * ∑ i ∈ S, (1 + X i ^ (1 / 16 : ℝ)) := by
    refine (Real.rpow_add_le_add_rpow hq (by positivity) (by norm_num) (by norm_num)).trans ?_
    rw [Real.mul_rpow hw hS]
    gcongr
    refine (Real.rpow_sum_le_sum_rpow S hS0 (by norm_num) (by norm_num)).trans
      (Finset.sum_le_sum fun i _ => ?_)
    refine (Real.rpow_add_le_add_rpow zero_le_one (hX i) (by norm_num) (by norm_num)).trans_eq ?_
    rw [Real.one_rpow]
  set v : ℝ := (W ^ 2) ^ (1 / 16 : ℝ) with hv
  have hv0 : 0 ≤ v := by positivity
  have hv2 : v ^ 2 ≤ W := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hW0, ← Real.rpow_mul hW0]
    simpa using Real.rpow_le_rpow_of_exponent_le hW
      (by norm_num : ((2 : ℕ) : ℝ) * (1 / 16) * ((2 : ℕ) : ℝ) ≤ 1)
  have hv1 : v ≤ W := by
    have h1v : 1 ≤ v := Real.one_le_rpow (one_le_pow₀ hW) (by norm_num)
    nlinarith
  have h2 : ∀ i, v * (1 + X i ^ (1 / 16 : ℝ)) ≤ 2 * W + X i ^ (1 / 8 : ℝ) := by
    intro i
    have e : X i ^ (1 / 8 : ℝ) = (X i ^ (1 / 16 : ℝ)) ^ 2 := by
      rw [← Real.rpow_mul_natCast (hX i)]
      norm_num
    rw [e]
    nlinarith [sq_nonneg (v - X i ^ (1 / 16 : ℝ)), sq_nonneg (v + X i ^ (1 / 16 : ℝ))]
  calc Z ^ (1 / 16 : ℝ) ≤ (C * W ^ 2 * (q + w * ∑ i ∈ S, (1 + X i))) ^ (1 / 16 : ℝ) :=
        Real.rpow_le_rpow hZ h (by norm_num)
    _ = C ^ (1 / 16 : ℝ) * v * (q + w * ∑ i ∈ S, (1 + X i)) ^ (1 / 16 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC (by positivity)]
    _ ≤ C ^ (1 / 16 : ℝ) * v * (q ^ (1 / 16 : ℝ) +
          w ^ (1 / 16 : ℝ) * ∑ i ∈ S, (1 + X i ^ (1 / 16 : ℝ))) := by gcongr
    _ = C ^ (1 / 16 : ℝ) * (q ^ (1 / 16 : ℝ) * v +
          w ^ (1 / 16 : ℝ) * ∑ i ∈ S, v * (1 + X i ^ (1 / 16 : ℝ))) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ _ := by
        gcongr with i _
        exact h2 i

/-- The powers of `r` and `s` for long tori, §4.6 [ext:3.6]: half of the decay in `r` absorbs the
power of `s`, the other half gives the decay in `D = d(x,y) / L ≤ 40 r`. -/
private theorem short_long_real {c₀ c₁ K₀ C₁ C₂ C₃ C₄ r s D p q : ℝ} (hc₀ : 0 < c₀) (hK₀ : 0 ≤ K₀)
    (hC₄ : 0 < C₄) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₁ : 0 < C₁) (hr : 1 ≤ r) (hD0 : 0 ≤ D)
    (hDr : D ≤ 40 * r) (hsr : s ≤ Real.exp (c₀ / 16 * r))
    (hbad : s * Real.exp (-c₁ * s) ≤ Real.exp (-(c₀ / 32 * r))) (hp : p = -(c₀ * D))
    (hq : q = -(c₀ / 1280 * D)) :
    K₀ * (Real.exp p ^ (1 / 16 : ℝ) * (C₄ * (6 * r) ^ 2) + Real.exp (-c₀ * r) ^ (1 / 16 : ℝ) *
        (8 * C₃ * r ^ 2 * (2 * (C₄ * (6 * r) ^ 2) + C₂ * Real.sqrt s))) +
      C₁ * ((6 * r) ^ 2 + 1) * (s * Real.exp (-c₁ * s)) ≤
      (K₀ * (36 * C₄ + 8 * C₃ * (72 * C₄ + C₂)) + 37 * C₁) * (1 + r) ^ 4 * Real.exp q := by
  subst hp hq
  rw [← Real.exp_mul, ← Real.exp_mul]
  set z : ℝ := Real.exp (-(c₀ / 1280 * D)) with hz
  set w : ℝ := Real.exp (-(c₀ / 32 * r)) with hw
  have hr0 : 0 < r := by linarith
  have hz0 : 0 < z := Real.exp_pos _
  have hw0 : 0 < w := Real.exp_pos _
  have hwz : w ≤ z := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have := mul_le_mul_of_nonneg_left hDr (by positivity : 0 ≤ c₀ / 1280)
    linarith
  have hqz : Real.exp (-(c₀ * D) * (1 / 16)) ≤ z := by
    refine Real.exp_le_exp.2 ?_
    have := mul_nonneg hc₀.le hD0
    linarith
  have hww : Real.exp (-c₀ * r * (1 / 16)) = w * w := by
    rw [hw, ← Real.exp_add]
    congr 1
    ring
  have hw1 : w ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hsw : Real.sqrt s * w ≤ 1 := by
    have h1 : Real.sqrt s ≤ Real.exp (c₀ / 32 * r) := by
      rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_natCast_mul]
      refine hsr.trans_eq ?_
      congr 1
      push_cast
      ring
    calc _ ≤ Real.exp (c₀ / 32 * r) * w := by gcongr
      _ = 1 := by rw [hw, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hww]
  have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have u4 : r ^ 2 * r ^ 2 ≤ (1 + r) ^ 4 := by
    calc r ^ 2 * r ^ 2 = r ^ 4 := by ring
      _ ≤ _ := by gcongr; linarith
  have u2 : r ^ 2 ≤ (1 + r) ^ 4 := le_trans (by nlinarith) u4
  have g1 : Real.exp (-(c₀ * D) * (1 / 16)) * (C₄ * (6 * r) ^ 2) ≤
      36 * C₄ * ((1 + r) ^ 4 * z) := by
    calc _ ≤ z * (C₄ * (6 * r) ^ 2) := by gcongr
      _ = 36 * C₄ * (r ^ 2 * z) := by ring
      _ ≤ _ := by gcongr
  have g2 : w * w * (8 * C₃ * r ^ 2 * (2 * (C₄ * (6 * r) ^ 2) + C₂ * Real.sqrt s)) ≤
      8 * C₃ * (72 * C₄ + C₂) * ((1 + r) ^ 4 * z) := by
    have h1 : w * (2 * (C₄ * (6 * r) ^ 2) + C₂ * Real.sqrt s) ≤ (72 * C₄ + C₂) * r ^ 2 := by
      calc _ = w * (72 * C₄ * r ^ 2) + C₂ * (Real.sqrt s * w) := by ring
        _ ≤ 1 * (72 * C₄ * r ^ 2) + C₂ * 1 := by gcongr
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hr2 hC₂.le]
    calc _ = w * (8 * C₃ * r ^ 2) * (w * (2 * (C₄ * (6 * r) ^ 2) + C₂ * Real.sqrt s)) := by ring
      _ ≤ z * (8 * C₃ * r ^ 2) * ((72 * C₄ + C₂) * r ^ 2) := by gcongr
      _ = 8 * C₃ * (72 * C₄ + C₂) * (r ^ 2 * r ^ 2 * z) := by ring
      _ ≤ _ := by gcongr
  have g3 : C₁ * ((6 * r) ^ 2 + 1) * (s * Real.exp (-c₁ * s)) ≤ 37 * C₁ * ((1 + r) ^ 4 * z) := by
    calc _ ≤ C₁ * ((6 * r) ^ 2 + 1) * z := by
          gcongr
          exact hbad.trans hwz
      _ ≤ C₁ * (37 * r ^ 2) * z := by
          gcongr
          linarith
      _ = 37 * C₁ * (r ^ 2 * z) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ K₀ * (36 * C₄ * ((1 + r) ^ 4 * z) +
        8 * C₃ * (72 * C₄ + C₂) * ((1 + r) ^ 4 * z)) + 37 * C₁ * ((1 + r) ^ 4 * z) := by gcongr
    _ = _ := by ring

/-- (4.15) [fmm:short] on tori of side at least `20 r L`. -/
theorem block_short_long {τ₀ : ℝ} (hτ : 0 < τ₀) : ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ A : ℝ, A₁ ≤ A →
    ∃ s₀ c C : ℝ, 1 ≤ s₀ ∧ 0 < c ∧ 0 < C ∧ ∀ sg lam s κ E : ℝ, IsEdgeSign sg →
      IsScale lam s κ → s₀ ≤ s → shiftedEdge lam + τ₀ * (lam * Real.sqrt s) ^ 2 ≤ E →
      ∀ (l : ℕ) [NeZero l], 20 * cutRad A s * scaleLen lam s ≤ l → ∀ x y : Site l,
      torusDist x y ≤ 40 * cutRad A s * scaleLen lam s →
        ∫⁻ V, ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * scaleLen lam s))
            (tball y (10 * scaleLen lam s)) ^ (1 / 16 : ℝ)) ∂noiseLaw l ≤
          ENNReal.ofReal (C * (1 + (cutRad A s : ℝ)) ^ C *
            Real.exp (-c * torusDist x y / scaleLen lam s)) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hcut⟩ := first_cut_le (g := τ₀ / 4) (by positivity)
  obtain ⟨b₀, c₁, C₁, hc₁, hC₁, hmom⟩ := short_moment hτ
  obtain ⟨Cw, hwt⟩ := dirWeight_moment
  obtain ⟨C₂, hC₂, hap⟩ := block_apriori (q := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃, hnod⟩ := cutNodes_radCut
  set C₄ : ℝ := max (Cw 1) 1 with hC₄
  have hC₄0 : 0 < C₄ := lt_max_of_lt_right one_pos
  refine ⟨16 / c₀, by positivity, fun A hA => ?_⟩
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hcA : 16 ≤ c₀ * A := by rwa [div_le_iff₀' hc₀] at hA
  obtain ⟨s₀, hs₀, habs⟩ := short_absorb (b := c₀ / 32) (by positivity) hc₁ hA0 (max b₀ 64)
  set K : ℝ := C₀ ^ (1 / 16 : ℝ) * (36 * C₄ + 8 * C₃ * (72 * C₄ + C₂)) + 37 * C₁ with hK
  refine ⟨s₀, c₀ / 1280, max 4 K, hs₀, by positivity, lt_max_of_lt_left (by norm_num), ?_⟩
  intro sg lam s κ E hsg hS hs hE l _ hl x y hd
  obtain ⟨hr, hbad⟩ := habs s hs
  have hs1 : 1 ≤ s := hS.one_le
  have hlog0 : 0 ≤ Real.log (2 + s) := Real.log_nonneg (by linarith)
  have hsr : s ≤ Real.exp (c₀ / 16 * cutRad A s) := by
    have h1 : Real.log (2 + s) ≤ c₀ / 16 * cutRad A s := by
      calc Real.log (2 + s) ≤ c₀ / 16 * A * Real.log (2 + s) :=
            le_mul_of_one_le_left hlog0 (by linarith)
        _ = c₀ / 16 * (A * Real.log (2 + s)) := by ring
        _ ≤ _ := by
            gcongr
            exact Nat.le_ceil _
    have h2 := Real.exp_le_exp.2 h1
    rw [Real.exp_log (by linarith)] at h2
    linarith
  generalize cutRad A s = r at hr hbad hsr hl hd ⊢
  obtain ⟨hκ, hL⟩ := short_scale hS
  have hE0 : shiftedEdge lam ≤ E + (1 - 1) * (lam * Real.sqrt s) ^ 2 := by
    have : 0 ≤ τ₀ * (lam * Real.sqrt s) ^ 2 := by positivity
    linarith
  have hr64 : 64 ≤ r := (le_max_right _ _).trans hr
  have hrL : 64 * scaleLen lam s ≤ r * scaleLen lam s := Nat.mul_le_mul_right _ hr64
  have hbL : b₀ * scaleLen lam s ≤ r * scaleLen lam s :=
    Nat.mul_le_mul_right _ ((le_max_left _ _).trans hr)
  have e2 : 2 * r * scaleLen lam s = 2 * (r * scaleLen lam s) := by ring
  have e6 : 6 * r * scaleLen lam s = 6 * (r * scaleLen lam s) := by ring
  have e12 : 12 * r * scaleLen lam s = 12 * (r * scaleLen lam s) := by ring
  have e20 : 20 * r * scaleLen lam s = 20 * (r * scaleLen lam s) := by ring
  have hL0 : (0 : ℝ) < scaleLen lam s := by exact_mod_cast hL
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hrat : ((6 * r * scaleLen lam s : ℕ) : ℝ) / scaleLen lam s = 6 * r := by
    push_cast
    field_simp
  obtain ⟨hcard, -⟩ := hnod l (scaleLen lam s) (2 * r * scaleLen lam s) (r * scaleLen lam s) x
    hL (by omega) (by omega)
  have hcard' : ((cutNodes (scaleLen lam s)
      (radCut x (2 * r * scaleLen lam s) (r * scaleLen lam s))).card : ℝ) ≤ 8 * C₃ * r ^ 2 := by
    refine hcard.trans ?_
    have t1 : (((2 * r * scaleLen lam s : ℕ) : ℝ) + ((r * scaleLen lam s : ℕ) : ℝ)) /
        scaleLen lam s = 3 * r := by
      push_cast
      field_simp
      ring
    have t2 : ((r * scaleLen lam s : ℕ) : ℝ) / scaleLen lam s = r := by
      push_cast
      field_simp
    rw [t1, t2, mul_assoc]
    calc C₃ * ((1 + 3 * r) * (1 + r)) ≤ C₃ * (8 * r ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hC₃.le
      _ = _ := by ring
  set S := cutNodes (scaleLen lam s) (radCut x (2 * r * scaleLen lam s) (r * scaleLen lam s))
    with hSdef
  -- the mean of the weight
  have hWm : ∫⁻ V, ENNReal.ofReal (boxWeight sg lam κ E (tball x (6 * r * scaleLen lam s)) V)
      ∂noiseLaw l ≤ ENNReal.ofReal (C₄ * (6 * r) ^ 2) := by
    have h := hwt sg lam s κ E 1 hsg hS le_rfl hE0 l (by omega) x (6 * r * scaleLen lam s)
      (by omega) _ (Finset.Subset.refl _) 1
    simp only [pow_one, mul_one] at h
    rw [hrat] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_max_left _ _
  have hXm : ∀ i ∈ S, ∫⁻ V, ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹
      (tball i (10 * scaleLen lam s)) (tball y (10 * scaleLen lam s)) ^ (1 / 8 : ℝ))
        ∂noiseLaw l ≤ ENNReal.ofReal (C₂ * Real.sqrt s) := by
    intro i _
    have h := hap sg lam s κ E 1 hsg hS le_rfl hE0 l (by omega) i y
    rwa [Real.one_rpow, mul_one] at h
  have hWmeas := short_box_measurable sg lam κ E (tball x (6 * r * scaleLen lam s))
  have hW1 : ∀ V : Site l → ℝ, 1 ≤ boxWeight sg lam κ E (tball x (6 * r * scaleLen lam s)) V :=
    fun V => (opWeight_spec _).1
  have hW0 := fun V : Site l → ℝ => zero_le_one.trans (hW1 V)
  have hXmeas := fun i : Site l => (short_hs_measurable sg lam κ E
    (tball i (10 * scaleLen lam s)) (tball y (10 * scaleLen lam s))).pow_const (1 / 8 : ℝ)
  have hX0 : ∀ (i : Site l) (V : Site l → ℝ), 0 ≤ hsOn (torusK sg lam κ E V)⁻¹
      (tball i (10 * scaleLen lam s)) (tball y (10 * scaleLen lam s)) :=
    fun _ _ => short_hs_nonneg _ _ _
  have hterm0 := fun (i : Site l) (V : Site l → ℝ) => add_nonneg
    (mul_nonneg zero_le_two (hW0 V)) (Real.rpow_nonneg (hX0 i V) (1 / 8))
  -- the mean of the bound on the gap event
  have hGm := short_mean_mul (c := C₀ ^ (1 / 16 : ℝ)) (by positivity)
    (short_mean_add (hWmeas.const_mul
        (Real.exp (-c₀ * torusDist x y / scaleLen lam s) ^ (1 / 16 : ℝ)))
      (by positivity) (by positivity) (short_mean_mul (by positivity) hWm)
      (short_mean_mul (c := Real.exp (-c₀ * r) ^ (1 / 16 : ℝ)) (by positivity)
        (short_mean_sum S (fun i => (hWmeas.const_mul 2).add (hXmeas i)) hterm0
          (by positivity) hcard' fun i hi => short_mean_add (hWmeas.const_mul 2) (by positivity)
            (by positivity) (short_mean_mul zero_le_two hWm) (hXm i hi))))
  refine (hmom sg lam s κ E hsg hS hE l (by omega) (by omega) x y (6 * r * scaleLen lam s)
    (by omega) _ (Finset.Subset.refl _) _ _ (by positivity) (fun V => ?_) (fun V hu hV => ?_)
    hGm).trans (ENNReal.ofReal_le_ofReal ?_)
  · have h1 := hW0 V
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ S) => hterm0 i V
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) h1)
      (mul_nonneg (by positivity) h2))
  · exact short_power S (hX0 x V) (fun i => hX0 i V) hC₀.le (hW1 V) (Real.exp_pos _).le
      (Real.exp_pos _).le (hcut sg lam s κ E hsg hS l r hr64 (by omega) V x y hu hV)
  -- the powers of `r` and `s`
  rw [hrat]
  have hDr : (torusDist x y : ℝ) / scaleLen lam s ≤ 40 * r := by
    rw [div_le_iff₀ hL0]
    exact_mod_cast hd
  exact (short_long_real hc₀ (by positivity) hC₄0 hC₂ hC₃ hC₁ hr1 (by positivity) hDr hsr hbad
    (by ring) (by ring)).trans
      (short_final (K := K) (Nat.cast_nonneg r) (Real.exp_pos _).le)

/-- The compression to the whole torus is the operator itself. -/
private theorem short_univ {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) :
    extendOn (compress K Finset.univ)⁻¹ = K⁻¹ := by
  let e : (Finset.univ : Finset n) ≃ n := Equiv.subtypeUnivEquiv fun x => Finset.mem_univ x
  have h : (compress K Finset.univ)⁻¹ = K⁻¹.submatrix e e := Matrix.inv_submatrix_equiv K e e
  ext x y
  rw [h]
  simp [extendOn, e]

/-- (4.15) [fmm:short] on tori of side between a constant times `L` and `20 r L`. -/
theorem block_short_short {τ₀ : ℝ} (hτ : 0 < τ₀) : ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ A : ℝ, A₁ ≤ A →
    ∃ (Cg : ℕ) (s₀ c C : ℝ), 500 ≤ Cg ∧ 1 ≤ s₀ ∧ 0 < c ∧ 0 < C ∧ ∀ sg lam s κ E : ℝ,
      IsEdgeSign sg → IsScale lam s κ → s₀ ≤ s →
      shiftedEdge lam + τ₀ * (lam * Real.sqrt s) ^ 2 ≤ E → ∀ (l : ℕ) [NeZero l],
      Cg * scaleLen lam s ≤ l → l < 20 * cutRad A s * scaleLen lam s → ∀ x y : Site l,
        ∫⁻ V, ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * scaleLen lam s))
            (tball y (10 * scaleLen lam s)) ^ (1 / 16 : ℝ)) ∂noiseLaw l ≤
          ENNReal.ofReal (C * (1 + (cutRad A s : ℝ)) ^ C *
            Real.exp (-c * torusDist x y / scaleLen lam s)) := by
  obtain ⟨C₀, hC₀, hgap⟩ := short_gap (g := τ₀ / 4) (by positivity)
  obtain ⟨b₀, c₁, C₁, hc₁, hC₁, hmom⟩ := short_moment hτ
  obtain ⟨Cw, hwt⟩ := dirWeight_moment
  set C₄ : ℝ := max (Cw 1) 1 with hC₄
  have hC₄0 : 0 < C₄ := lt_max_of_lt_right one_pos
  set a : ℝ := conjRate (τ₀ / 4) with ha
  have ha0 : 0 < a := lt_min one_pos (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  refine ⟨1, one_pos, fun A hA => ?_⟩
  have hA0 : 0 < A := one_pos.trans_le hA
  obtain ⟨s₀, hs₀, habs⟩ := short_absorb (b := 10 * a / 64) (by positivity) hc₁ hA0 1
  set K : ℝ := (C₀ * Real.exp 5) ^ (1 / 16 : ℝ) * (100 * C₄) + 101 * C₁ with hK
  refine ⟨max 500 b₀, s₀, a / 64, max 4 K, le_max_left _ _, hs₀, by positivity,
    lt_max_of_lt_left (by norm_num), ?_⟩
  intro sg lam s κ E hsg hS hs hE l _ hl hl' x y
  obtain ⟨hr, hbad⟩ := habs s hs
  have hs1 : 1 ≤ s := hS.one_le
  generalize cutRad A s = r at hr hbad hl' ⊢
  obtain ⟨hκ, hL⟩ := short_scale hS
  have hE0 : shiftedEdge lam ≤ E + (1 - 1) * (lam * Real.sqrt s) ^ 2 := by
    have : 0 ≤ τ₀ * (lam * Real.sqrt s) ^ 2 := by positivity
    linarith
  have hL0 : (0 : ℝ) < scaleLen lam s := by exact_mod_cast hL
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h500 : 500 * scaleLen lam s ≤ l := (Nat.mul_le_mul_right _ (le_max_left _ _)).trans hl
  have hb₀ : b₀ * scaleLen lam s ≤ l := (Nat.mul_le_mul_right _ (le_max_right _ _)).trans hl
  have hrL : scaleLen lam s ≤ r * scaleLen lam s := Nat.le_mul_of_pos_left _ hr
  have e10 : 10 * r * scaleLen lam s = 10 * (r * scaleLen lam s) := by ring
  have e20 : 20 * r * scaleLen lam s = 20 * (r * scaleLen lam s) := by ring
  have hrat : ((10 * r * scaleLen lam s : ℕ) : ℝ) / scaleLen lam s = 10 * r := by
    push_cast
    field_simp
  have hhalf : ∀ u v : Site l, torusDist u v ≤ 10 * r * scaleLen lam s := fun u v => by
    have := short_half u v
    omega
  have huniv : (Finset.univ : Finset (Site l)) ⊆ tball x (10 * r * scaleLen lam s) :=
    fun z _ => short_mem.2 (hhalf z x)
  have hWm : ∫⁻ V, ENNReal.ofReal (boxWeight sg lam κ E Finset.univ V)
      ∂noiseLaw l ≤ ENNReal.ofReal (C₄ * (10 * r) ^ 2) := by
    have h := hwt sg lam s κ E 1 hsg hS le_rfl hE0 l (by omega) x (10 * r * scaleLen lam s)
      (by omega) _ huniv 1
    simp only [pow_one, mul_one] at h
    rw [hrat] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_max_left _ _
  have hW1 : ∀ V : Site l → ℝ, 1 ≤ boxWeight sg lam κ E Finset.univ V :=
    fun V => (opWeight_spec _).1
  set z : ℝ := Real.exp (-(a / 64) * torusDist x y / scaleLen lam s) with hz
  have hz0 : 0 < z := Real.exp_pos _
  have hGm := short_mean_mul (c := (C₀ * Real.exp 5) ^ (1 / 16 : ℝ) * z) (by positivity) hWm
  refine (hmom sg lam s κ E hsg hS hE l hb₀ h500 x y (10 * r * scaleLen lam s)
    (by omega) _ huniv _ _ (by positivity) (fun V => ?_) (fun V _ hV => ?_)
    hGm).trans (ENNReal.ofReal_le_ofReal ?_)
  · have h1 := zero_le_one.trans (hW1 V)
    positivity
  · have h1 := (hgap sg lam s κ E hsg hS l V _ hV _ _ _ short_far).trans
      (mul_le_mul_of_nonneg_left (short_exp (d := torusDist x y) ha0.le ha1 hL)
        (mul_nonneg hC₀.le (zero_le_one.trans (hW1 V))))
    rw [short_univ] at h1
    have h2 := hW1 V
    generalize boxWeight sg lam κ E Finset.univ V = W at h1 h2 ⊢
    have h3 : W ^ (1 / 16 : ℝ) ≤ W := by
      simpa using Real.rpow_le_rpow_of_exponent_le h2 (by norm_num : (1 / 16 : ℝ) ≤ 1)
    have h4 : Real.exp (-(a / 4) * torusDist x y / scaleLen lam s) ^ (1 / 16 : ℝ) = z := by
      rw [← Real.exp_mul, hz]
      congr 1
      ring
    calc _ ≤ (C₀ * Real.exp 5 * Real.exp (-(a / 4) * torusDist x y / scaleLen lam s) * W) ^
          (1 / 16 : ℝ) := by
          refine Real.rpow_le_rpow (short_hs_nonneg _ _ _) (h1.trans_eq ?_) (by norm_num)
          ring
      _ = (C₀ * Real.exp 5) ^ (1 / 16 : ℝ) * z * W ^ (1 / 16 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), h4]
      _ ≤ _ := by gcongr
  rw [hrat]
  refine le_trans ?_ (short_final (K := K) (Nat.cast_nonneg r) hz0.le)
  have hDr : (torusDist x y : ℝ) / scaleLen lam s ≤ 10 * r := by
    rw [div_le_iff₀ hL0]
    exact_mod_cast hhalf x y
  have hwz : s * Real.exp (-c₁ * s) ≤ z := by
    refine hbad.trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left hDr (by positivity : 0 ≤ a / 64)
    rw [show -(a / 64) * (torusDist x y : ℝ) / scaleLen lam s =
      -(a / 64 * (torusDist x y / scaleLen lam s)) by ring]
    linarith
  have u2 : (r : ℝ) ^ 2 ≤ (1 + r) ^ 4 := by nlinarith [sq_nonneg (r : ℝ), sq_nonneg ((r : ℝ) ^ 2)]
  calc _ ≤ (C₀ * Real.exp 5) ^ (1 / 16 : ℝ) * z * (C₄ * (10 * r) ^ 2) +
        C₁ * (101 * r ^ 2) * z := by
        gcongr
        nlinarith
    _ = K * r ^ 2 * z := by rw [hK]; ring
    _ ≤ _ := by gcongr

end AndersonEdge
