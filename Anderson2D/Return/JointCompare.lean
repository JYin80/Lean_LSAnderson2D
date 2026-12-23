module

public import Anderson2D.Return.Witness
public import Anderson2D.Return.JointSteps

/-!
# Comparison with a net point

Off-block decay of the witness vector, the two inequalities of (18.12) [re:compare] and the transfer
of the small imaginary form to a nearby source, (18.13) [re:smallball].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return
open scoped NNReal

noncomputable section

namespace Anderson2D.Return

open Anderson2D.Host

variable {L : ℕ} [NeZero L]

/-! ### The torus distance -/

/-- The triangle inequality for the torus distance. -/
private lemma jointCompare_dist_triangle (x y z : Site L) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have hcyc : ∀ a b : ZMod L, cyclicDist a b = (a - b).valMinAbs.natAbs := by
    intro a b
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have htri : ∀ a b c : ZMod L, cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
    intro a b c
    rw [hcyc, hcyc, hcyc]
    have h := ZMod.natAbs_min_of_le_div_two L (a - c).valMinAbs
      ((a - b).valMinAbs + (b - c).valMinAbs)
      (by push_cast [ZMod.coe_valMinAbs]; ring) (ZMod.natAbs_valMinAbs_le _)
    omega
  have h1 := htri x.1 y.1 z.1
  have h2 := htri x.2 y.2 z.2
  simp only [torusDist]
  omega

/-! ### Norms -/

private lemma jointCompare_l2_nonneg (f : Site L → ℂ) : 0 ≤ resolvent_l2 f := Real.sqrt_nonneg _

private lemma jointCompare_l2_sq (f : Site L → ℂ) : resolvent_l2 f ^ 2 = ∑ x, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma jointCompare_l2_add (f g : Site L → ℂ) :
    resolvent_l2 (f + g) ≤ resolvent_l2 f + resolvent_l2 g := by
  have h : ∀ f : Site L → ℂ,
      resolvent_l2 f = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (Site L))‖ := by
    intro f
    rw [EuclideanSpace.norm_eq]
    rfl
  simp only [h]
  exact norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℂ (Site L)) (WithLp.toLp 2 g)

private lemma jointCompare_l2_neg (f : Site L → ℂ) : resolvent_l2 (-f) = resolvent_l2 f := by
  simp [resolvent_l2]

private lemma jointCompare_norm_le_l2 (f : Site L → ℂ) (x : Site L) : ‖f x‖ ≤ resolvent_l2 f := by
  refine le_of_sq_le_sq ?_ (jointCompare_l2_nonneg _)
  rw [jointCompare_l2_sq]
  exact Finset.single_le_sum (f := fun y => ‖f y‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ x)

/-- Pointwise domination gives domination of the norms. -/
private lemma jointCompare_l2_le {f g : Site L → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖f x‖ ≤ c * ‖g x‖) : resolvent_l2 f ≤ c * resolvent_l2 g := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (jointCompare_l2_nonneg _))
  rw [mul_pow, jointCompare_l2_sq, jointCompare_l2_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h x) 2

private lemma jointCompare_l2_le_const {f : Site L → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖f x‖ ≤ c) : resolvent_l2 f ≤ √(Fintype.card (Site L) : ℝ) * c := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hc)
  rw [mul_pow, jointCompare_l2_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ x, ‖f x‖ ^ 2 ≤ ∑ _x : Site L, c ^ 2 :=
        Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma jointCompare_blk_sq (S : Finset (Site L)) (f : Site L → ℂ) :
    witness_blk S f ^ 2 = ∑ z ∈ S, ‖f z‖ ^ 2 := by
  rw [witness_blk, jointCompare_l2_sq]
  have : ∀ x, ‖witness_mask S f x‖ ^ 2 = if x ∈ S then ‖f x‖ ^ 2 else 0 := by
    intro x
    unfold witness_mask
    split_ifs <;> simp
  simp_rw [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

private lemma jointCompare_blk_eq (S : Finset (Site L)) (f : Site L → ℂ) :
    √(∑ z ∈ S, ‖f z‖ ^ 2) = witness_blk S f := by
  rw [← jointCompare_blk_sq]
  exact Real.sqrt_sq (jointCompare_l2_nonneg _)

private lemma jointCompare_blk_add (S : Finset (Site L)) (f g : Site L → ℂ) :
    witness_blk S (f + g) ≤ witness_blk S f + witness_blk S g := by
  have : witness_mask S (f + g) = witness_mask S f + witness_mask S g := by
    funext z
    simp only [witness_mask, Pi.add_apply]
    split_ifs <;> simp
  rw [witness_blk, this]
  exact jointCompare_l2_add _ _

/-- The block `K_{A S}` maps a vector `f` supported in `S` with norm at most `c ‖f‖` when
`|A|` times the row bound `r` is at most `c²`. -/
private lemma jointCompare_blk_mulVec {K : Matrix (Site L) (Site L) ℂ} {A S : Finset (Site L)}
    {f : Site L → ℂ} (hf : ∀ y ∉ S, f y = 0) {r c : ℝ}
    (hr : ∀ z ∈ A, ∑ y ∈ S, ‖K z y‖ ^ 2 ≤ r) (hc : 0 ≤ c) (h : (A.card : ℝ) * r ≤ c ^ 2) :
    witness_blk A (K *ᵥ f) ≤ c * resolvent_l2 f := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (jointCompare_l2_nonneg _))
  have hz : ∀ z ∈ A, ‖(K *ᵥ f) z‖ ^ 2 ≤ r * resolvent_l2 f ^ 2 := by
    intro z hz
    have h1 : (K *ᵥ f) z = ∑ y ∈ S, K z y * f y := by
      simp only [mulVec, dotProduct]
      exact (Finset.sum_subset (Finset.subset_univ S) fun y _ hy => by
        rw [hf y hy, mul_zero]).symm
    have h2 : ‖∑ y ∈ S, K z y * f y‖ ^ 2 ≤
        (∑ y ∈ S, ‖K z y‖ ^ 2) * ∑ y ∈ S, ‖f y‖ ^ 2 := by
      have h3 : ‖∑ y ∈ S, K z y * f y‖ ≤ ∑ y ∈ S, ‖K z y‖ * ‖f y‖ :=
        (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
      exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have h4 : ∑ y ∈ S, ‖f y‖ ^ 2 ≤ resolvent_l2 f ^ 2 := by
      rw [jointCompare_l2_sq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => sq_nonneg _
    rw [h1]
    exact h2.trans (mul_le_mul (hr z hz) h4 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hr z hz)))
  rw [jointCompare_blk_sq, mul_pow]
  calc ∑ z ∈ A, ‖(K *ᵥ f) z‖ ^ 2 ≤ ∑ _z ∈ A, r * resolvent_l2 f ^ 2 := Finset.sum_le_sum hz
    _ = (A.card * r) * resolvent_l2 f ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ c ^ 2 * resolvent_l2 f ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- `|⟨f, g⟩| ≤ ‖f‖ ‖g‖_S` for `f` supported in `S`. -/
private lemma jointCompare_dot_le {S : Finset (Site L)} {f : Site L → ℂ} (hf : ∀ z ∉ S, f z = 0)
    (g : Site L → ℂ) : ‖star f ⬝ᵥ g‖ ≤ resolvent_l2 f * witness_blk S g := by
  have h1 : star f ⬝ᵥ g = star f ⬝ᵥ witness_mask S g := by
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ S
    · simp [witness_mask, hz]
    · simp [witness_mask, hz, hf z hz]
  rw [h1, witness_blk]
  refine (norm_sum_le _ _).trans ?_
  simp only [Pi.star_apply, norm_mul, norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private lemma jointCompare_dot_le_l2 (f g : Site L → ℂ) :
    ‖star f ⬝ᵥ g‖ ≤ resolvent_l2 f * resolvent_l2 g := by
  have h := jointCompare_dot_le (S := Finset.univ) (f := f)
    (fun z hz => absurd (Finset.mem_univ z) hz) g
  have e : witness_mask Finset.univ g = g := by
    funext z
    simp [witness_mask]
  rwa [witness_blk, e] at h

/-! ### The Ward identity -/

/-- `Im ⟨(H − β[ν]) v, v⟩ = β ∑ Im ν_x |v_x|²` for Hermitian `H`. -/
private lemma jointCompare_ward {H : Matrix (Site L) (Site L) ℂ} (hH : H.IsHermitian) (β : ℝ)
    (ν v : Site L → ℂ) :
    (star (fieldPencil H 0 β ν *ᵥ v) ⬝ᵥ v).im = β * ∑ x, (ν x).im * ‖v x‖ ^ 2 := by
  have hgx : ∀ x, (fieldPencil H 0 β ν *ᵥ v) x = (H *ᵥ v) x - (β : ℂ) * (ν x * v x) := by
    intro x
    simp [fieldPencil, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal]
  have h0 : (∑ x, star (v x) * (H *ᵥ v) x).im = 0 := by
    have := hH.im_star_dotProduct_mulVec_self v
    simpa [dotProduct] using this
  have h1 : ∀ x, star (v x) * (fieldPencil H 0 β ν *ᵥ v) x =
      star (v x) * (H *ᵥ v) x - ((β * ‖v x‖ ^ 2 : ℝ) : ℂ) * ν x := by
    intro x
    have h2 : star (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [hgx x]
    push_cast at h2 ⊢
    linear_combination (-(β : ℂ) * ν x) * h2
  have h2 : star (fieldPencil H 0 β ν *ᵥ v) ⬝ᵥ v =
      star (∑ x, star (v x) * (fieldPencil H 0 β ν *ᵥ v) x) := by
    simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [h2, show ∀ w : ℂ, (star w).im = -w.im from fun w => Complex.conj_im w]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Complex.sub_im, h0, zero_sub, neg_neg, Complex.im_sum,
    Finset.mul_sum]
  simp only [Complex.im_ofReal_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Coercivity of the pencil: `β y₀ ‖v‖ ≤ ‖(H − β[ν]) v‖` when `Im ν ≥ y₀`. -/
private lemma jointCompare_coercive {H : Matrix (Site L) (Site L) ℂ} (hH : H.IsHermitian)
    {β y₀ : ℝ} (hβ : 0 < β) {ν : Site L → ℂ} (hν : ∀ x, y₀ ≤ (ν x).im) (v : Site L → ℂ) :
    β * y₀ * resolvent_l2 v ≤ resolvent_l2 (fieldPencil H 0 β ν *ᵥ v) := by
  have h1 : β * y₀ * resolvent_l2 v ^ 2 ≤ (star (fieldPencil H 0 β ν *ᵥ v) ⬝ᵥ v).im := by
    rw [jointCompare_ward hH, jointCompare_l2_sq, mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (hν x) (sq_nonneg _)) hβ.le
  have h2 := (Complex.im_le_norm _).trans
    (jointCompare_dot_le_l2 (fieldPencil H 0 β ν *ᵥ v) v)
  rcases (jointCompare_l2_nonneg v).lt_or_eq with h | h
  · refine le_of_mul_le_mul_right ?_ h
    calc β * y₀ * resolvent_l2 v * resolvent_l2 v = β * y₀ * resolvent_l2 v ^ 2 := by ring
      _ ≤ _ := h1.trans h2
  · rw [← h, mul_zero]
    exact jointCompare_l2_nonneg _

private lemma jointCompare_unit {H : Matrix (Site L) (Site L) ℂ} (hH : H.IsHermitian)
    {β y₀ : ℝ} (hβ : 0 < β) (hy₀ : 0 < y₀) {ν : Site L → ℂ} (hν : ∀ x, y₀ ≤ (ν x).im) :
    IsUnit (fieldPencil H 0 β ν).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨f, hf, hAf⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := jointCompare_coercive hH hβ hν f
  rw [hAf] at h1
  have hz : resolvent_l2 (0 : Site L → ℂ) = 0 := by simp [resolvent_l2]
  rw [hz] at h1
  have h2 : resolvent_l2 f ≤ 0 := by
    by_contra h
    exact absurd h1 (not_le.2 (mul_pos (mul_pos hβ hy₀) (not_le.1 h)))
  exact hf (funext fun x => norm_le_zero_iff.1 ((jointCompare_norm_le_l2 f x).trans h2))

/-- The resolvent of a real symmetric matrix is symmetric. -/
private lemma jointCompare_symm {H : Matrix (Site L) (Site L) ℂ} (hH : RealSym H) (β : ℝ)
    (ν : Site L → ℂ) (x y : Site L) :
    (fieldPencil H 0 β ν)⁻¹ x y = (fieldPencil H 0 β ν)⁻¹ y x := by
  have hT : (fieldPencil H 0 β ν)ᵀ = fieldPencil H 0 β ν := by
    have hHT : Hᵀ = H := by
      ext a b
      have h2 : star (H b a) = H b a := Complex.conj_eq_iff_im.2 (hH.2 b a)
      rw [transpose_apply, ← h2]
      exact hH.1.apply a b
    simp [fieldPencil, Matrix.transpose_sub, Matrix.transpose_smul, hHT]
  have h := congrFun (congrFun (Matrix.transpose_nonsing_inv (fieldPencil H 0 β ν)) x) y
  rw [hT] at h
  exact h.symm

/-- The row of the resolvent: `β y₀ ∑_y |G_zy|² ≤ |G_zz|` when `Im ν ≥ y₀`. -/
private lemma jointCompare_row {H : Matrix (Site L) (Site L) ℂ} (hH : RealSym H) {β y₀ : ℝ}
    (hβ : 0 < β) {ν : Site L → ℂ} (hν : ∀ x, y₀ ≤ (ν x).im)
    (hdet : IsUnit (fieldPencil H 0 β ν).det) (z : Site L) :
    β * y₀ * ∑ y, ‖(fieldPencil H 0 β ν)⁻¹ z y‖ ^ 2 ≤ ‖(fieldPencil H 0 β ν)⁻¹ z z‖ := by
  set G := (fieldPencil H 0 β ν)⁻¹ with hG
  have hv : fieldPencil H 0 β ν *ᵥ (G *ᵥ Pi.single z 1) = Pi.single z 1 := by
    rw [Matrix.mulVec_mulVec, hG, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hcol : ∀ y, (G *ᵥ Pi.single z 1) y = G z y := by
    intro y
    rw [Matrix.mulVec_single_one]
    exact jointCompare_symm hH β ν y z
  have h1 := jointCompare_ward hH.1 β ν (G *ᵥ Pi.single z 1)
  rw [hv] at h1
  have h2 : star (Pi.single z (1 : ℂ) : Site L → ℂ) ⬝ᵥ (G *ᵥ Pi.single z 1) = G z z := by
    have h3 : star (Pi.single z (1 : ℂ) : Site L → ℂ) = Pi.single z 1 := by
      funext y
      by_cases hy : y = z
      · subst hy
        simp
      · simp [hy]
    rw [h3, single_one_dotProduct, hcol]
  rw [h2] at h1
  simp only [hcol] at h1
  refine le_trans ?_ (Complex.im_le_norm _)
  rw [h1, mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (hν y) (sq_nonneg _)) hβ.le

private lemma jointCompare_root_sq {β : ℝ} (hβ : 0 ≤ β) {ν : Site L → ℂ}
    (hν : ∀ z, 0 ≤ (ν z).im) (f : Site L → ℂ) :
    resolvent_l2 (witness_root β ν f) ^ 2 = β * ∑ z, (ν z).im * ‖f z‖ ^ 2 := by
  rw [jointCompare_l2_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [witness_root, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [mul_pow, sq_abs, Real.sq_sqrt (mul_nonneg hβ (hν z))]
  ring

/-! ### Scale arithmetic -/

/-- Monomials in `ρ ≥ 1` with `ρ^{10} ≥ 2`: `c ρ^m ≤ ρ^n` when `c ≤ 2^k` and `m + 10 k ≤ n`. -/
private lemma jointCompare_big {ρ : ℝ} (hρ : 1 ≤ ρ) (h2 : 2 ≤ ρ ^ 10) (k m n : ℕ) (c : ℝ)
    (hc : c ≤ 2 ^ k) (h : m + 10 * k ≤ n) : c * ρ ^ m ≤ ρ ^ n := by
  have hρ0 : 0 ≤ ρ := by linarith
  have h1 : (2 : ℝ) ^ k ≤ (ρ ^ 10) ^ k := pow_le_pow_left₀ (by norm_num) h2 k
  have h3 : ρ ^ (m + 10 * k) = ρ ^ m * (ρ ^ 10) ^ k := by rw [pow_add, pow_mul]
  calc c * ρ ^ m ≤ 2 ^ k * ρ ^ m := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (ρ ^ 10) ^ k * ρ ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ρ ^ (m + 10 * k) := by rw [h3]; ring
    _ ≤ ρ ^ n := pow_le_pow_right₀ hρ h

/-- The Combes–Thomas row at rate `e^{−3T/2}` for range and off-diagonal row sums at most
`e^{T/8}`. -/
private lemma jointCompare_CT {T β R₀ S₀ ρ : ℝ} (hρ : 0 < ρ)
    (hβ : 1 ≤ β * (Real.exp T * ρ ^ 2)) (h4 : 4 * ρ ^ 22 ≤ Real.exp (T / 4)) (hT : 60 ≤ T)
    (hR : R₀ ≤ Real.exp (T / 8)) (hS0 : 0 ≤ S₀) (hS : S₀ ≤ Real.exp (T / 8)) :
    S₀ * (Real.exp (Real.exp (-(3 * T / 2)) * R₀) - 1) ≤ β * (ρ ^ 20)⁻¹ / 2 := by
  have hx : Real.exp (-(3 * T / 2)) * Real.exp (T / 8) = Real.exp (-(11 * T / 8)) := by
    rw [← Real.exp_add]
    ring_nf
  have hx1 : Real.exp (-(11 * T / 8)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have h1 : Real.exp (Real.exp (-(3 * T / 2)) * R₀) - 1 ≤ 2 * Real.exp (-(11 * T / 8)) := by
    have h2 : Real.exp (Real.exp (-(3 * T / 2)) * R₀) ≤
        Real.exp (Real.exp (-(11 * T / 8))) := by
      rw [Real.exp_le_exp, ← hx]
      exact mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le
    have h3 := Real.abs_exp_sub_one_le (x := Real.exp (-(11 * T / 8)))
      (by rw [abs_of_pos (Real.exp_pos _)]; exact hx1)
    rw [abs_of_pos (Real.exp_pos _)] at h3
    have h4 := (le_abs_self _).trans h3
    linarith
  have h5 : S₀ * (Real.exp (Real.exp (-(3 * T / 2)) * R₀) - 1) ≤
      2 * Real.exp (-(5 * T / 4)) := by
    refine (mul_le_mul_of_nonneg_left h1 hS0).trans ?_
    refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  have h6 : Real.exp (-(5 * T / 4)) * Real.exp T * Real.exp (T / 4) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    ring_nf
  have h7 : 4 * ρ ^ 20 * Real.exp (-(5 * T / 4)) ≤ β := by
    have h8 : 4 * ρ ^ 22 * (Real.exp (-(5 * T / 4)) * Real.exp T) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq (by rw [mul_comm]; exact h6)
    have h9 : 4 * ρ ^ 20 * Real.exp (-(5 * T / 4)) * (Real.exp T * ρ ^ 2) ≤
        β * (Real.exp T * ρ ^ 2) := le_trans (le_of_eq_of_le (by ring) h8) hβ
    exact le_of_mul_le_mul_right h9 (by positivity)
  refine h5.trans ?_
  rw [le_div_iff₀ two_pos, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

/-- The exponent comparison for the decay to a far block. -/
private lemma jointCompare_far_exponent {T a : ℝ} (hT : 60 ≤ T) (ha : a ≤ T / 200000) :
    Real.exp T / 2 + (2 + T + 26 / 5 * a - Real.exp (17 * T / 2) / 2 + Real.exp (3 * T / 2)) ≤
      -Real.exp (7 * T) := by
  have h1 : Real.exp (17 * T / 2) = Real.exp (7 * T) * Real.exp (3 * T / 2) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : 12 ≤ Real.exp (3 * T / 2) := by
    linarith [Real.add_one_le_exp (3 * T / 2)]
  have h3 : Real.exp T ≤ Real.exp (7 * T) := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (3 * T / 2) ≤ Real.exp (7 * T) := Real.exp_le_exp.2 (by linarith)
  have h5 : T ≤ Real.exp (7 * T) := by linarith [Real.add_one_le_exp (7 * T)]
  have h6 : 12 * Real.exp (7 * T) ≤ Real.exp (17 * T / 2) := by
    rw [h1, mul_comm 12]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  linarith

/-- The exponent comparison for the tail of the diagonal shift. -/
private lemma jointCompare_tail_exponent {T a : ℝ} (hT : 60 ≤ T) (ha : a ≤ T) :
    Real.exp T / 2 + (a + -Real.exp (7 * T)) ≤ -Real.exp (6 * T) := by
  have h1 : Real.exp (7 * T) = Real.exp (6 * T) * Real.exp T := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : 3 ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
  have h3 : Real.exp T ≤ Real.exp (6 * T) := Real.exp_le_exp.2 (by linarith)
  have h4 : T ≤ Real.exp (6 * T) := by linarith [Real.add_one_le_exp (6 * T)]
  have h5 : 3 * Real.exp (6 * T) ≤ Real.exp (7 * T) := by
    rw [h1, mul_comm 3]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  linarith

/-! ### Decay to a far block -/

private lemma jointCompare_four_le : (4 : ℝ) ≤ Real.exp 2 := by
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  nlinarith

/-- `√V ≤ e^{e^T/2}` when `log V ≤ e^T`, `V` the number of sites. -/
private lemma jointCompare_sqrt_card {T : ℝ}
    (hV : Real.log (Fintype.card (Site L)) ≤ Real.exp T) :
    √(Fintype.card (Site L) : ℝ) ≤ Real.exp (Real.exp T / 2) := by
  have hV0 : (0 : ℝ) < Fintype.card (Site L) := by exact_mod_cast Fintype.card_pos
  have h1 : (Fintype.card (Site L) : ℝ) ≤ Real.exp (Real.exp T) :=
    (Real.log_le_iff_le_exp hV0).1 hV
  exact (Real.sqrt_le_sqrt h1).trans_eq (Real.exp_half _).symm

/-- `u = G g` with `g` supported on `S` is at most `e^{−e^{7T}}` on a block `B` at distance at
least `e^{10T}/2 − e^{3T}` from `S`; here `e^a` is the entry bound `Z`. -/
private lemma jointCompare_decay {H : Matrix (Site L) (Site L) ℂ} (hH : RealSym H)
    {β T a R₀ S₀ : ℝ} {ν : Site L → ℂ} (hT : 60 ≤ T) (ha : a ≤ T / 200000)
    (hR : RangeLe H R₀) (hS : JointOffRowSumLe H S₀) (hR0 : R₀ ≤ Real.exp (T / 8))
    (hS0 : S₀ ≤ Real.exp (T / 8)) (hβ : 0 < β)
    (hβe : 1 ≤ β * (Real.exp T * Real.exp (a / 20) ^ 2))
    (hν : ∀ y, (Real.exp (a / 20) ^ 20)⁻¹ ≤ (ν y).im)
    {S B : Finset (Site L)} (hSc : (S.card : ℝ) ≤ 2 * Real.exp (a / 20) ^ 2)
    {g : Site L → ℂ} (hgS : ∀ z ∉ S, g z = 0) (hgn : resolvent_l2 g ≤ Real.exp (a / 20) ^ 80)
    (hfar : ∀ z ∈ B, ∀ y ∈ S,
      Real.exp (10 * T) / 2 - Real.exp (3 * T) ≤ (torusDist z y : ℝ))
    (hV : Real.log (Fintype.card (Site L)) ≤ Real.exp T) :
    witness_blk B (green H β ν *ᵥ g) ≤ Real.exp (-Real.exp (7 * T)) := by
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = Real.exp (a / 20) := ⟨_, rfl⟩
  have hρpow : ∀ n : ℕ, ρ ^ n = Real.exp (n * (a / 20)) := fun n => by
    rw [hρdef, Real.exp_natCast_mul]
  have hρ0 : 0 < ρ := by
    rw [hρdef]
    exact Real.exp_pos _
  rw [← hρdef] at hβe hν hSc hgn
  have hZ0 : (0 : ℝ) < ρ ^ 20 := pow_pos hρ0 20
  have hS₀ : 0 ≤ S₀ := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hS 0)
  have h4ρ : 4 * ρ ^ 22 ≤ Real.exp (T / 4) := by
    rw [hρpow]
    refine (mul_le_mul_of_nonneg_right jointCompare_four_le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    push_cast
    linarith
  have hCT := jointCompare_CT hρ0 hβe h4ρ hT hR0 hS₀ hS0
  have hloc : ∀ z y, ‖green H β ν z y‖ ≤
      2 / (β * (ρ ^ 20)⁻¹) * Real.exp (-Real.exp (-(3 * T / 2)) * (torusDist z y : ℝ)) :=
    (joint_localize (σ := Real.exp (-(3 * T / 2))) hH hR hS hβ (inv_pos.2 hZ0) hν
      (Real.exp_pos _).le hCT).2
  obtain ⟨E, hE⟩ : ∃ E : ℝ,
      E = Real.exp (-Real.exp (17 * T / 2) / 2 + Real.exp (3 * T / 2)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hE]
    exact Real.exp_pos _
  have hβi : 1 ≤ β * (Real.exp T * ρ ^ 2) := hβe
  have hpt : ∀ z ∈ B, ‖(green H β ν *ᵥ g) z‖ ≤ 4 * Real.exp T * ρ ^ 104 * E := by
    intro z hz
    have h1 : (green H β ν *ᵥ g) z = ∑ y ∈ S, green H β ν z y * g y := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).symm
      rw [hgS y hy, mul_zero]
    have h2 : ∀ y ∈ S, ‖green H β ν z y * g y‖ ≤ (2 * Real.exp T * ρ ^ 22 * E) * ρ ^ 80 := by
      intro y hy
      rw [norm_mul]
      refine mul_le_mul ?_ ((jointCompare_norm_le_l2 g y).trans hgn) (norm_nonneg _)
        (by positivity)
      refine (hloc z y).trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
      · rw [div_le_iff₀ (mul_pos hβ (inv_pos.2 hZ0))]
        calc (2 : ℝ) ≤ 2 * (β * (Real.exp T * ρ ^ 2)) := by linarith
          _ = 2 * Real.exp T * ρ ^ 22 * (β * (ρ ^ 20)⁻¹) := by field_simp
      · rw [hE, Real.exp_le_exp]
        have h3 := mul_le_mul_of_nonneg_left (hfar z hz y hy) (Real.exp_pos (-(3 * T / 2))).le
        have e1 : Real.exp (-(3 * T / 2)) * Real.exp (10 * T) = Real.exp (17 * T / 2) := by
          rw [← Real.exp_add]
          ring_nf
        have e2 : Real.exp (-(3 * T / 2)) * Real.exp (3 * T) = Real.exp (3 * T / 2) := by
          rw [← Real.exp_add]
          ring_nf
        rw [mul_sub, mul_div_assoc', e1, e2] at h3
        rw [neg_mul]
        linarith
    rw [h1]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (S.card : ℝ) * ((2 * Real.exp T * ρ ^ 22 * E) * ρ ^ 80)
        ≤ (2 * ρ ^ 2) * ((2 * Real.exp T * ρ ^ 22 * E) * ρ ^ 80) :=
          mul_le_mul_of_nonneg_right hSc (by positivity)
      _ = 4 * Real.exp T * ρ ^ 104 * E := by ring
  have hVs := jointCompare_sqrt_card (L := L) hV
  have hpt0 : 0 ≤ 4 * Real.exp T * ρ ^ 104 * E := by positivity
  have h1 : witness_blk B (green H β ν *ᵥ g) ≤
      √(Fintype.card (Site L) : ℝ) * (4 * Real.exp T * ρ ^ 104 * E) := by
    refine jointCompare_l2_le_const hpt0 fun y => ?_
    unfold witness_mask
    split_ifs with h
    · exact hpt y h
    · rw [norm_zero]
      exact hpt0
  have h5 : 4 * Real.exp T * ρ ^ 104 * E ≤
      Real.exp (2 + T + 26 / 5 * a - Real.exp (17 * T / 2) / 2 + Real.exp (3 * T / 2)) := by
    have h6 : Real.exp T * ρ ^ 104 * E = Real.exp (T + 26 / 5 * a +
        (-Real.exp (17 * T / 2) / 2 + Real.exp (3 * T / 2))) := by
      rw [hρpow, hE, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have h7 : 4 * Real.exp T * ρ ^ 104 * E = 4 * (Real.exp T * ρ ^ 104 * E) := by ring
    rw [h7, h6]
    refine (mul_le_mul_of_nonneg_right jointCompare_four_le (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  refine h1.trans ((mul_le_mul hVs h5 hpt0 (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp]
  exact jointCompare_far_exponent hT ha

/-! ### The maps of the comparison state -/

/-- The block `G_{B·}` of a resolvent with `Im ν ≥ 1/Z` and diagonal at most `Z = ρ^{20}`. -/
private lemma jointCompare_blk_all {H : Matrix (Site L) (Site L) ℂ} (hH : RealSym H)
    {β s ρ : ℝ} {ν : Site L → ℂ} (hβ : 0 < β) (hs : 0 < s) (hρ : 0 < ρ)
    (hβi : 1 ≤ β * (s ^ 2 * ρ ^ 2)) (hν : ∀ x, (ρ ^ 20)⁻¹ ≤ (ν x).im)
    (hdet : IsUnit (fieldPencil H 0 β ν).det)
    (hdiag : ∀ z, ‖(fieldPencil H 0 β ν)⁻¹ z z‖ ≤ ρ ^ 20)
    {B : Finset (Site L)} (hB : (B.card : ℝ) ≤ ρ ^ 2) (f : Site L → ℂ) :
    witness_blk B ((fieldPencil H 0 β ν)⁻¹ *ᵥ f) ≤ s * ρ ^ 22 * resolvent_l2 f := by
  set G := (fieldPencil H 0 β ν)⁻¹ with hG
  have hrow : ∀ z, ∑ y, ‖G z y‖ ^ 2 ≤ ρ ^ 40 * (s ^ 2 * ρ ^ 2) := by
    intro z
    have h1 : β * (ρ ^ 20)⁻¹ * ∑ y, ‖G z y‖ ^ 2 ≤ ρ ^ 20 := by
      have h := jointCompare_row hH hβ hν hdet z
      rw [← hG] at h
      exact h.trans (hdiag z)
    calc ∑ y, ‖G z y‖ ^ 2 ≤ (β * (s ^ 2 * ρ ^ 2)) * ∑ y, ‖G z y‖ ^ 2 :=
          le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hβi
      _ = (ρ ^ 20 * (s ^ 2 * ρ ^ 2)) * (β * (ρ ^ 20)⁻¹ * ∑ y, ‖G z y‖ ^ 2) := by
          field_simp
      _ ≤ (ρ ^ 20 * (s ^ 2 * ρ ^ 2)) * ρ ^ 20 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ρ ^ 40 * (s ^ 2 * ρ ^ 2) := by ring
  refine jointCompare_blk_mulVec (S := Finset.univ)
    (fun y hy => absurd (Finset.mem_univ y) hy) (r := ρ ^ 40 * (s ^ 2 * ρ ^ 2))
    (fun z _ => hrow z) (by positivity) ?_
  calc (B.card : ℝ) * (ρ ^ 40 * (s ^ 2 * ρ ^ 2))
      ≤ ρ ^ 2 * (ρ ^ 40 * (s ^ 2 * ρ ^ 2)) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = (s * ρ ^ 22) ^ 2 := by ring

/-- The compression of a matrix with entries at most `ρ^{20}` to two sets of at most `2ρ²`
sites. -/
private lemma jointCompare_blk_supp {G : Matrix (Site L) (Site L) ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hent : ∀ x z, ‖G x z‖ ≤ ρ ^ 20) {S S' : Finset (Site L)} {f : Site L → ℂ}
    (hS : (S.card : ℝ) ≤ 2 * ρ ^ 2) (hS' : (S'.card : ℝ) ≤ 2 * ρ ^ 2)
    (hf : ∀ z ∉ S', f z = 0) : witness_blk S (G *ᵥ f) ≤ 2 * ρ ^ 22 * resolvent_l2 f := by
  have hr : ∀ z ∈ S, ∑ y ∈ S', ‖G z y‖ ^ 2 ≤ (2 * ρ ^ 2) * (ρ ^ 20) ^ 2 := by
    intro z _
    calc ∑ y ∈ S', ‖G z y‖ ^ 2 ≤ ∑ _y ∈ S', (ρ ^ 20) ^ 2 :=
          Finset.sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hent z y) 2
      _ = S'.card * (ρ ^ 20) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * ρ ^ 2) * (ρ ^ 20) ^ 2 := mul_le_mul_of_nonneg_right hS' (by positivity)
  refine jointCompare_blk_mulVec hf hr (by positivity) ?_
  calc (S.card : ℝ) * ((2 * ρ ^ 2) * (ρ ^ 20) ^ 2)
      ≤ (2 * ρ ^ 2) * ((2 * ρ ^ 2) * (ρ ^ 20) ^ 2) :=
        mul_le_mul_of_nonneg_right hS (by positivity)
    _ = (2 * ρ ^ 22) ^ 2 := by ring

/-- `‖B v‖² = Im ⟨v, G v⟩` for the vector `B v = (√(β Im ν) G v)`. -/
private lemma jointCompare_form_sq {H : Matrix (Site L) (Site L) ℂ} (hH : H.IsHermitian) {β : ℝ}
    (hβ : 0 ≤ β) {ν : Site L → ℂ} (hν : ∀ z, 0 ≤ (ν z).im)
    (hdet : IsUnit (fieldPencil H 0 β ν).det) (v : Site L → ℂ) :
    resolvent_l2 (witness_root β ν ((fieldPencil H 0 β ν)⁻¹ *ᵥ v)) ^ 2 =
      jointImForm (fieldPencil H 0 β ν)⁻¹ v := by
  have h := jointCompare_ward hH β ν ((fieldPencil H 0 β ν)⁻¹ *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at h
  rw [jointCompare_root_sq hβ hν, ← h]
  rfl

private lemma jointCompare_form_add (β : ℝ) (ν : Site L → ℂ) (G : Matrix (Site L) (Site L) ℂ)
    (v w : Site L → ℂ) :
    resolvent_l2 (witness_root β ν (G *ᵥ (v + w))) ≤
      resolvent_l2 (witness_root β ν (G *ᵥ v)) + resolvent_l2 (witness_root β ν (G *ᵥ w)) := by
  have h : witness_root β ν (G *ᵥ (v + w)) =
      witness_root β ν (G *ᵥ v) + witness_root β ν (G *ᵥ w) := by
    rw [Matrix.mulVec_add]
    funext z
    simp [witness_root, mul_add]
  rw [h]
  exact jointCompare_l2_add _ _

private lemma jointCompare_form_sub (β : ℝ) (ν : Site L → ℂ) (G : Matrix (Site L) (Site L) ℂ)
    (v w : Site L → ℂ) :
    resolvent_l2 (witness_root β ν (G *ᵥ (v - w))) ≤
      resolvent_l2 (witness_root β ν (G *ᵥ v)) + resolvent_l2 (witness_root β ν (G *ᵥ w)) := by
  have h : witness_root β ν (G *ᵥ -w) = -witness_root β ν (G *ᵥ w) := by
    rw [Matrix.mulVec_neg]
    funext z
    simp [witness_root]
  rw [sub_eq_add_neg]
  refine (jointCompare_form_add β ν G v (-w)).trans_eq ?_
  rw [h, jointCompare_l2_neg]

/-- `‖B v‖ ≤ e^{T/2} Z^{0.55} ‖v‖`, with `s = e^{T/2}` and `ρ^{20} = Z`. -/
private lemma jointCompare_form_gen {H : Matrix (Site L) (Site L) ℂ} (hH : H.IsHermitian)
    {β s ρ : ℝ} {ν : Site L → ℂ} (hβ : 0 < β) (hs : 0 < s) (hρ : 0 < ρ)
    (hβi : 1 ≤ β * (s ^ 2 * ρ ^ 2)) (hν : ∀ x, (ρ ^ 20)⁻¹ ≤ (ν x).im)
    (hν0 : ∀ z, 0 ≤ (ν z).im) (hdet : IsUnit (fieldPencil H 0 β ν).det) (v : Site L → ℂ) :
    resolvent_l2 (witness_root β ν ((fieldPencil H 0 β ν)⁻¹ *ᵥ v)) ≤
      s * ρ ^ 11 * resolvent_l2 v := by
  have h1 : β * (ρ ^ 20)⁻¹ * resolvent_l2 ((fieldPencil H 0 β ν)⁻¹ *ᵥ v) ≤
      resolvent_l2 v := by
    have h := jointCompare_coercive hH hβ hν ((fieldPencil H 0 β ν)⁻¹ *ᵥ v)
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at h
  have h2 : resolvent_l2 ((fieldPencil H 0 β ν)⁻¹ *ᵥ v) ≤
      s ^ 2 * ρ ^ 22 * resolvent_l2 v := by
    calc resolvent_l2 ((fieldPencil H 0 β ν)⁻¹ *ᵥ v)
        ≤ (β * (s ^ 2 * ρ ^ 2)) * resolvent_l2 ((fieldPencil H 0 β ν)⁻¹ *ᵥ v) :=
          le_mul_of_one_le_left (jointCompare_l2_nonneg _) hβi
      _ = (s ^ 2 * ρ ^ 22) *
          (β * (ρ ^ 20)⁻¹ * resolvent_l2 ((fieldPencil H 0 β ν)⁻¹ *ᵥ v)) := by field_simp
      _ ≤ (s ^ 2 * ρ ^ 22) * resolvent_l2 v := mul_le_mul_of_nonneg_left h1 (by positivity)
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (jointCompare_l2_nonneg _))
  rw [jointCompare_form_sq hH hβ.le hν0 hdet]
  calc jointImForm (fieldPencil H 0 β ν)⁻¹ v
      ≤ ‖star v ⬝ᵥ ((fieldPencil H 0 β ν)⁻¹ *ᵥ v)‖ := Complex.im_le_norm _
    _ ≤ resolvent_l2 v * resolvent_l2 ((fieldPencil H 0 β ν)⁻¹ *ᵥ v) :=
        jointCompare_dot_le_l2 _ _
    _ ≤ resolvent_l2 v * (s ^ 2 * ρ ^ 22 * resolvent_l2 v) :=
        mul_le_mul_of_nonneg_left h2 (jointCompare_l2_nonneg _)
    _ = (s * ρ ^ 11 * resolvent_l2 v) ^ 2 := by ring

/-- `‖B v‖ ≤ Z ‖v‖` for `v` supported on at most `2ρ²` sites. -/
private lemma jointCompare_form_supp {H : Matrix (Site L) (Site L) ℂ} (hH : H.IsHermitian)
    {β ρ : ℝ} {ν : Site L → ℂ} (hβ : 0 ≤ β) (hρ : 1 ≤ ρ) (h10 : 2 ≤ ρ ^ 10)
    (hν0 : ∀ z, 0 ≤ (ν z).im) (hdet : IsUnit (fieldPencil H 0 β ν).det)
    (hent : ∀ x z, ‖(fieldPencil H 0 β ν)⁻¹ x z‖ ≤ ρ ^ 20) {S : Finset (Site L)}
    {v : Site L → ℂ} (hS : (S.card : ℝ) ≤ 2 * ρ ^ 2) (hv : ∀ z ∉ S, v z = 0) :
    resolvent_l2 (witness_root β ν ((fieldPencil H 0 β ν)⁻¹ *ᵥ v)) ≤
      ρ ^ 20 * resolvent_l2 v := by
  have hρ0 : 0 < ρ := by linarith
  have hZ0 : (0 : ℝ) < ρ ^ 20 := pow_pos hρ0 20
  refine le_of_sq_le_sq ?_ (mul_nonneg hZ0.le (jointCompare_l2_nonneg _))
  rw [jointCompare_form_sq hH hβ hν0 hdet]
  have h1 : 2 * ρ ^ 22 ≤ (ρ ^ 20) ^ 2 := by
    rw [← pow_mul]
    exact jointCompare_big hρ h10 1 22 40 2 (by norm_num) (by norm_num)
  calc jointImForm (fieldPencil H 0 β ν)⁻¹ v
      ≤ ‖star v ⬝ᵥ ((fieldPencil H 0 β ν)⁻¹ *ᵥ v)‖ := Complex.im_le_norm _
    _ ≤ resolvent_l2 v * witness_blk S ((fieldPencil H 0 β ν)⁻¹ *ᵥ v) :=
        jointCompare_dot_le hv _
    _ ≤ resolvent_l2 v * (2 * ρ ^ 22 * resolvent_l2 v) :=
        mul_le_mul_of_nonneg_left (jointCompare_blk_supp hρ0 hent hS hS hv)
          (jointCompare_l2_nonneg _)
    _ ≤ resolvent_l2 v * ((ρ ^ 20) ^ 2 * resolvent_l2 v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (jointCompare_l2_nonneg _))
          (jointCompare_l2_nonneg _)
    _ = (ρ ^ 20 * resolvent_l2 v) ^ 2 := by ring

/-! ### The witness vector -/

/-- `‖u‖ ≤ e^{T/2} Z^{0.55} ‖√(β Im ν) u‖`. -/
private lemma jointCompare_l2_of_root {β s ρ : ℝ} {ν : Site L → ℂ} (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (hρ : 0 < ρ) (hβi : 1 ≤ β * (s ^ 2 * ρ ^ 2)) (hν : ∀ x, (ρ ^ 20)⁻¹ ≤ (ν x).im)
    (hν0 : ∀ z, 0 ≤ (ν z).im) (u : Site L → ℂ) :
    resolvent_l2 u ≤ s * ρ ^ 11 * resolvent_l2 (witness_root β ν u) := by
  have h1 : β * (ρ ^ 20)⁻¹ * resolvent_l2 u ^ 2 ≤ resolvent_l2 (witness_root β ν u) ^ 2 := by
    rw [jointCompare_root_sq hβ hν0, jointCompare_l2_sq, mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (hν y) (sq_nonneg _)) hβ
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hs (pow_nonneg hρ.le _))
    (jointCompare_l2_nonneg _))
  calc resolvent_l2 u ^ 2 ≤ (β * (s ^ 2 * ρ ^ 2)) * resolvent_l2 u ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hβi
    _ = (s ^ 2 * ρ ^ 22) * (β * (ρ ^ 20)⁻¹ * resolvent_l2 u ^ 2) := by field_simp
    _ ≤ (s ^ 2 * ρ ^ 22) * resolvent_l2 (witness_root β ν u) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (s * ρ ^ 11 * resolvent_l2 (witness_root β ν u)) ^ 2 := by ring

/-- `‖√(β Im ν') u‖ ≤ Z ‖√(β Im ν) u‖` when `Im ν' ≤ Z` and `Im ν ≥ 1/Z`. -/
private lemma jointCompare_root_le {β Z : ℝ} {ν ν' : Site L → ℂ} (hβ : 0 ≤ β) (hZ : 0 < Z)
    (hν : ∀ x, Z⁻¹ ≤ (ν x).im) (hν' : ∀ x, ‖ν' x‖ ≤ Z) (u : Site L → ℂ) :
    resolvent_l2 (witness_root β ν' u) ≤ Z * resolvent_l2 (witness_root β ν u) := by
  refine jointCompare_l2_le hZ.le fun y => ?_
  have h2 : (ν' y).im ≤ Z ^ 2 * (ν y).im := by
    have h3 : (ν' y).im ≤ Z := (Complex.im_le_norm _).trans (hν' y)
    have h4 : 1 ≤ Z * (ν y).im := by
      have := mul_le_mul_of_nonneg_left (hν y) hZ.le
      rwa [mul_inv_cancel₀ hZ.ne'] at this
    calc (ν' y).im ≤ Z * 1 := by rwa [mul_one]
      _ ≤ Z * (Z * (ν y).im) := mul_le_mul_of_nonneg_left h4 hZ.le
      _ = Z ^ 2 * (ν y).im := by ring
  have h5 : √(β * (ν' y).im) ≤ Z * √(β * (ν y).im) := by
    have h6 : √(Z ^ 2 * (β * (ν y).im)) = Z * √(β * (ν y).im) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hZ.le]
    rw [← h6]
    exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left h2 hβ).trans_eq (by ring))
  simp only [witness_root, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)

/-- `‖Δ u‖ ≤ ρ³` when `|u| ≤ 1` on `F`, `|F| ≤ ρ²` and `‖Δ‖ ≤ ρ²`. -/
private lemma jointCompare_delta {Δ : Matrix (Site L) (Site L) ℂ} {F : Finset (Site L)} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hΔF : ∀ x z, x ∉ F ∨ z ∉ F → Δ x z = 0) (hΔn : OpNormLe Δ (ρ ^ 2))
    (hFc : (F.card : ℝ) ≤ ρ ^ 2) {u : Site L → ℂ} (hu : ∀ z ∈ F, ‖u z‖ ≤ 1) :
    resolvent_l2 (Δ *ᵥ u) ≤ ρ ^ 3 := by
  have h1 : Δ *ᵥ u = Δ *ᵥ witness_mask F u := by
    funext z
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hyF : y ∈ F
    · simp [witness_mask, hyF]
    · simp [witness_mask, hyF, hΔF z y (Or.inr hyF)]
  have h2 : resolvent_l2 (Δ *ᵥ witness_mask F u) ≤ ρ ^ 2 * witness_blk F u := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (jointCompare_l2_nonneg _))
    rw [witness_blk, mul_pow, jointCompare_l2_sq, jointCompare_l2_sq]
    exact hΔn _
  have h3 : witness_blk F u ≤ ρ := by
    refine le_of_sq_le_sq ?_ hρ
    rw [jointCompare_blk_sq]
    calc ∑ z ∈ F, ‖u z‖ ^ 2 ≤ ∑ _z ∈ F, (1 : ℝ) :=
          Finset.sum_le_sum fun z hz => pow_le_one₀ (norm_nonneg _) (hu z hz)
      _ = F.card := by simp
      _ ≤ ρ ^ 2 := hFc
  rw [h1]
  exact h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring))

/-- (18.12) [re:compare], (18.13) [re:smallball]: off-block decay, the two
inequalities of (18.12) and the transfer to a net point, with `βe^T ≤ 1` and
`β ≥ e^{−T}Z^{−1/10}` in place of `β = K⁻¹e^{−T}`. -/
theorem joint_compare' {ι' : Type*} [Fintype ι'] {τ α T : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2) (hα : 0 < α) (hα' : α ≤ τ / 10 ^ 5)
    (hT : max (30 / τ) (2 / α) ≤ T)
    {H Ha : Matrix (Site L) (Site L) ℂ} (d da : RespData L) {δX : Site L → ℝ}
    (hg : JointGood' d H (Real.exp (α * T)) T) (hga : JointGood' da Ha (Real.exp (α * T)) T)
    (hβa : da.β = d.β) (hβT : d.β * Real.exp T ≤ 1)
    (hβZ : Real.exp (-T) * (Real.exp (α * T) ^ (1 / 10 : ℝ))⁻¹ ≤ d.β)
    (A : ι' → Finset (Site L)) (i : ι') (F : Finset (Site L)) (Δ : Matrix (Site L) (Site L) ℂ)
    (hHa : Ha = H + diagonal fun x => (δX x : ℂ)) (hδX : ∀ x, (∀ j, x ∉ A j) → δX x = 0)
    (hδXb : ∀ x, |δX x| ≤ Real.exp (α * T) * Real.exp (-(τ * T / 2)))
    (hsep : ∀ j j', j ≠ j' → ∀ x ∈ A j, ∀ z ∈ A j', Real.exp (10 * T) / 2 ≤ (torusDist x z : ℝ))
    (hΔ : RealSym Δ) (hΔF : ∀ x z, x ∉ F ∨ z ∉ F → Δ x z = 0)
    (hΔn : OpNormLe Δ (Real.exp (α * T) ^ (1 / 10 : ℝ)))
    (hF : F.Nonempty) (hFA : F ⊆ A i) (hFc : (F.card : ℝ) ≤ Real.exp (α * T) ^ (1 / 10 : ℝ))
    (hAc : ((A i).card : ℝ) ≤ Real.exp (α * T) ^ (1 / 10 : ℝ))
    (hV : Real.log (Fintype.card (Site L)) ≤ Real.exp T)
    {isNorm : Bool} {x : Site L} {χ : Site L → ℂ}
    (hw : JointWitness (gB d Δ) F (A i) (Real.exp (α * T)) τ T isNorm x χ) :
    let Gb := gB d Δ
    let Ga := da.G
    let u := jointWitnessVec Gb F χ
    let ξ := jointSource Δ u χ (jointWitnessMax Gb F χ) isNorm
    (∀ j, j ≠ i → Real.sqrt (∑ z ∈ A j, ‖u z‖ ^ 2) ≤ Real.exp (-Real.exp (7 * T))) ∧
    Real.sqrt (∑ z ∈ A i, ‖u z - (Ga *ᵥ ξ) z‖ ^ 2) ≤
      Real.exp (α * T) ^ 14 * Real.exp (-(τ * T / 2)) ∧
    Real.sqrt (jointImForm Ga (ξ + jointBlockMul (A i) (Ga *ᵥ ξ) δX)) ≤
      Real.exp (α * T) ^ 20 * Real.exp (-(τ * T)) ∧
    ∀ ξ' : Site L → ℂ, (∀ z ∉ insert x F, ξ' z = 0) →
      Real.sqrt (∑ z, ‖ξ z - ξ' z‖ ^ 2) ≤ Real.exp (-(τ * T)) →
      Real.sqrt (jointImForm Ga (ξ' + jointBlockMul (A i) (Ga *ᵥ ξ') δX)) ≤
        Real.exp (-(3 * τ * T / 4)) := by
  intro Gb Ga u ξ
  -- the scales `T ≥ 60`, `ρ = Z^{1/20}`, `s = e^{T/2}`
  have hT60 : 60 ≤ T := by
    have h : 60 ≤ 30 / τ := by
      rw [le_div_iff₀ hτ]
      linarith
    exact h.trans ((le_max_left _ _).trans hT)
  have hτT : 30 ≤ τ * T := by
    have := (le_max_left _ _).trans hT
    rw [div_le_iff₀ hτ] at this
    linarith
  have hαT : 2 ≤ α * T := by
    have := (le_max_right _ _).trans hT
    rw [div_le_iff₀ hα] at this
    linarith
  have hαT' : α * T ≤ τ * T / 10 ^ 5 := by
    have := mul_le_mul_of_nonneg_right hα' (show 0 ≤ T by linarith)
    rwa [div_mul_eq_mul_div] at this
  have hαT'' : α * T ≤ T / 200000 := by
    have := mul_le_mul_of_nonneg_right hτ' (show 0 ≤ T by linarith)
    linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = Real.exp (α * T / 20) := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.exp (T / 2) := ⟨_, rfl⟩
  have hρpow : ∀ n : ℕ, ρ ^ n = Real.exp (n * (α * T / 20)) := fun n => by
    rw [hρdef, Real.exp_natCast_mul]
  have hρ0 : 0 < ρ := by
    rw [hρdef]
    exact Real.exp_pos _
  have hs0 : 0 < s := by
    rw [hsdef]
    exact Real.exp_pos _
  have hρ1 : 1 ≤ ρ := by
    rw [hρdef]
    exact Real.one_le_exp (by linarith)
  have hρ10 : 2 ≤ ρ ^ 10 := by
    have h1 : Real.exp 1 ≤ ρ ^ 10 := by
      rw [hρpow, Real.exp_le_exp]
      push_cast
      linarith
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have big := jointCompare_big hρ1 hρ10
  have hZ : Real.exp (α * T) = ρ ^ 20 := by
    rw [hρpow]
    congr 1
    push_cast
    ring
  have hκ : Real.exp (α * T) ^ (1 / 10 : ℝ) = ρ ^ 2 := by
    rw [← Real.exp_mul, hρpow]
    congr 1
    push_cast
    ring
  have hs2 : Real.exp T = s ^ 2 := by
    rw [hsdef, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hZ0 : (0 : ℝ) < ρ ^ 20 := pow_pos hρ0 20
  rw [hκ] at hβZ hΔn hFc hAc
  rw [hZ] at hg hga hδXb hw
  rw [hZ]
  have hβ : 0 < d.β := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (inv_pos.2 (pow_pos hρ0 2))) hβZ
  have hβs : d.β * s ^ 2 ≤ 1 := by rwa [hs2] at hβT
  have hβe : 1 ≤ d.β * (Real.exp T * ρ ^ 2) := by
    rwa [Real.exp_neg, ← mul_inv, inv_le_iff_one_le_mul₀ (by positivity)] at hβZ
  have hβi : 1 ≤ d.β * (s ^ 2 * ρ ^ 2) := by rwa [hs2] at hβe
  -- the two states
  obtain ⟨hH, hroot, hG, hent, hy, R₀, S₀, hR, hS, hR0, hS0⟩ := hg
  obtain ⟨hHas, hroota, hGa, henta, hya, -⟩ := hga
  rw [hβa] at hroota hGa
  have hGdef : d.G = (fieldPencil H 0 d.β d.ν)⁻¹ := hG
  have hGadef : da.G = (fieldPencil Ha 0 d.β da.ν)⁻¹ := hGa
  have hdet : IsUnit (fieldPencil H 0 d.β d.ν).det := hroot.1
  have hdeta : IsUnit (fieldPencil Ha 0 d.β da.ν).det := hroota.1
  have hGP : d.G * fieldPencil H 0 d.β d.ν = 1 := by
    rw [hGdef]
    exact Matrix.nonsing_inv_mul _ hdet
  have hPaGa : fieldPencil Ha 0 d.β da.ν * da.G = 1 := by
    rw [hGadef]
    exact Matrix.mul_nonsing_inv _ hdeta
  have hGaPa : da.G * fieldPencil Ha 0 d.β da.ν = 1 := by
    rw [hGadef]
    exact Matrix.nonsing_inv_mul _ hdeta
  have hν : ∀ y, ‖d.ν y‖ ≤ ρ ^ 20 := fun y => by
    rw [hroot.2.1 y, ← hGdef]
    exact hent y y
  have hνa : ∀ y, ‖da.ν y‖ ≤ ρ ^ 20 := fun y => by
    rw [hroota.2.1 y, ← hGadef]
    exact henta y y
  have hν0 : ∀ z, 0 ≤ (d.ν z).im := fun z => (hroot.2.2 z).le
  have hνa0 : ∀ z, 0 ≤ (da.ν z).im := fun z => (hroota.2.2 z).le
  -- the pencil with the change `Δ`
  have hHΔ : (H + Δ).IsHermitian := hH.1.add hΔ.1
  have hpencil : fieldPencil (H + Δ) 0 d.β d.ν = fieldPencil H 0 d.β d.ν + Δ := by
    unfold fieldPencil
    abel
  have hdetb : IsUnit (fieldPencil (H + Δ) 0 d.β d.ν).det :=
    jointCompare_unit hHΔ hβ (inv_pos.2 hZ0) hy
  have hGb : Gb = (fieldPencil (H + Δ) 0 d.β d.ν)⁻¹ := by
    change (d.G⁻¹ + Δ)⁻¹ = _
    rw [hpencil, hGdef, Matrix.nonsing_inv_nonsing_inv _ hdet]
  -- the witness
  obtain ⟨⟨z₀, hz₀F, hz₀⟩, hχ, hχ1, -, ha, hainv, hrow, -, hAu⟩ := hw
  set a := jointWitnessMax (gB d Δ) F χ with hadef
  have hu : u = ((a⁻¹ : ℝ) : ℂ) • (Gb *ᵥ χ) := rfl
  have hAu' : witness_blk (A i) u ≤ ρ ^ 140 := by
    rw [← jointCompare_blk_eq, show ρ ^ 140 = (ρ ^ 20) ^ 7 by rw [← pow_mul]]
    exact hAu
  have huF : ∀ z ∈ F, ‖u z‖ ≤ 1 := by
    intro z hz
    have h1 : ‖(Gb *ᵥ χ) z‖ ≤ a := by
      have := Finset.le_sup (f := fun z => ‖(gB d Δ *ᵥ χ) z‖₊) hz
      rw [hadef]
      unfold jointWitnessMax
      exact_mod_cast this
    rw [hu, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 ha), inv_mul_le_iff₀ ha, mul_one]
    exact h1
  have hPbu : fieldPencil (H + Δ) 0 d.β d.ν *ᵥ u = ((a⁻¹ : ℝ) : ℂ) • χ := by
    rw [hu, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hGb, Matrix.mul_nonsing_inv _ hdetb,
      Matrix.one_mulVec]
  have hPu : fieldPencil H 0 d.β d.ν *ᵥ u = ((a⁻¹ : ℝ) : ℂ) • χ - Δ *ᵥ u := by
    rw [← hPbu, hpencil, Matrix.add_mulVec, add_sub_cancel_right]
  have hξ : ξ = -(Δ *ᵥ u) + if isNorm then 0 else ((a⁻¹ : ℝ) : ℂ) • χ := rfl
  obtain ⟨e, he⟩ : ∃ e : Site L → ℂ, e = if isNorm then ((a⁻¹ : ℝ) : ℂ) • χ else 0 :=
    ⟨_, rfl⟩
  have hPuξ : fieldPencil H 0 d.β d.ν *ᵥ u = ξ + e := by
    rw [hPu, hξ, he]
    split_ifs <;> abel
  -- supports
  have hΔs : ∀ z ∉ F, (Δ *ᵥ u) z = 0 := fun z hz => by
    simp [mulVec, dotProduct, hΔF z _ (Or.inl hz)]
  have hF' : ((insert x F).card : ℝ) ≤ 2 * ρ ^ 2 := by
    have h1 : ((insert x F).card : ℝ) ≤ F.card + 1 := by
      exact_mod_cast Finset.card_insert_le x F
    have h2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ1
    linarith
  have hAc' : ((A i).card : ℝ) ≤ 2 * ρ ^ 2 := by
    have h2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ1
    linarith
  have hξs : ∀ z ∉ insert x F, ξ z = 0 := by
    intro z hz
    have hzF : z ∉ F := fun h => hz (Finset.mem_insert_of_mem h)
    rw [hξ, Pi.add_apply, Pi.neg_apply, hΔs z hzF, neg_zero, zero_add]
    split_ifs
    · rfl
    · rw [Pi.smul_apply, hχ z hz, smul_zero]
  have hes : ∀ z ∉ insert x F, e z = 0 := by
    intro z hz
    rw [he]
    split_ifs
    · rw [Pi.smul_apply, hχ z hz, smul_zero]
    · rfl
  -- the sizes `ε = e^{−τT}`, `η = e^{−τT/2}`
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Real.exp (-(τ * T)) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = Real.exp (-(τ * T / 2)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact Real.exp_pos _
  have hη0 : 0 < η := by
    rw [hη]
    exact Real.exp_pos _
  have hη1 : η ≤ 1 := by
    rw [hη, Real.exp_le_one_iff]
    linarith
  have hηη : η * η = ε := by
    rw [hη, hε, ← Real.exp_add]
    ring_nf
  have hεη : ε ≤ η := by
    rw [← hηη]
    exact mul_le_of_le_one_left hη0.le hη1
  -- the Ward identity for `u`
  have hward_u : d.β * ∑ y, (d.ν y).im * ‖u y‖ ^ 2 = jointImForm Gb χ * (a⁻¹) ^ 2 := by
    rw [← jointCompare_ward hHΔ, hPbu]
    have h1 : star (((a⁻¹ : ℝ) : ℂ) • χ) = ((a⁻¹ : ℝ) : ℂ) • star χ := by
      rw [star_smul]
      congr 1
      exact Complex.conj_ofReal _
    rw [h1, hu, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.im_ofReal_mul]
    unfold jointImForm
    ring
  have hI0 : 0 ≤ jointImForm Gb χ := by
    have h1 : 0 ≤ jointImForm Gb χ * (a⁻¹) ^ 2 := by
      rw [← hward_u, ← jointCompare_root_sq hβ.le hν0]
      positivity
    exact nonneg_of_mul_nonneg_left h1 (pow_pos (inv_pos.2 ha) 2)
  have hqb : resolvent_l2 (witness_root d.β d.ν u) ≤ ρ ^ 120 * ε := by
    have hq : resolvent_l2 (witness_root d.β d.ν u) = √(jointImForm Gb χ) / a := by
      rw [← sq_eq_sq₀ (jointCompare_l2_nonneg _) (div_nonneg (Real.sqrt_nonneg _) ha.le),
        div_pow, Real.sq_sqrt hI0, jointCompare_root_sq hβ.le hν0, hward_u]
      field_simp
    rw [hq, hε]
    refine le_trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right ?_) ha.le)
      (hrow.trans_eq (by rw [← pow_mul]))
    split_ifs <;> norm_num
  have heb : resolvent_l2 e ≤ ρ ^ 120 * ε := by
    cases hN : isNorm with
    | false =>
      rw [he, hN]
      have h0 : resolvent_l2 (0 : Site L → ℂ) = 0 := by simp [resolvent_l2]
      simp only [Bool.false_eq_true, ite_false, h0]
      positivity
    | true =>
      have h1 : resolvent_l2 e ≤ a⁻¹ * resolvent_l2 χ := by
        refine jointCompare_l2_le (inv_pos.2 ha).le fun y => ?_
        rw [he, hN]
        simp only [ite_true, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 ha), le_refl]
      have h2 : resolvent_l2 χ = 1 := by rw [resolvent_l2, hχ1, Real.sqrt_one]
      rw [h2, mul_one] at h1
      refine h1.trans ?_
      rw [hε, inv_eq_one_div]
      refine le_trans (div_le_div_of_nonneg_right ?_ ha.le)
        (hrow.trans_eq (by rw [← pow_mul]))
      rw [hN, ite_eq_left rfl]
      exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hul : resolvent_l2 u ≤ s * ρ ^ 131 * ε :=
    (jointCompare_l2_of_root hβ.le hs0.le hρ0 hβi hy hν0 u).trans
      ((mul_le_mul_of_nonneg_left hqb (by positivity)).trans_eq (by ring))
  have hΔu : resolvent_l2 (Δ *ᵥ u) ≤ ρ ^ 3 := jointCompare_delta hρ0.le hΔF hΔn hFc huF
  -- the source of `u = G (P u)`
  obtain ⟨g, hgdef⟩ : ∃ g, g = fieldPencil H 0 d.β d.ν *ᵥ u := ⟨_, rfl⟩
  have huG : u = d.G *ᵥ g := by rw [hgdef, Matrix.mulVec_mulVec, hGP, Matrix.one_mulVec]
  have hg0 : ∀ z ∉ insert x F, g z = 0 := by
    intro z hz
    rw [hgdef, hPuξ, Pi.add_apply, hξs z hz, hes z hz, add_zero]
  have hgn : resolvent_l2 g ≤ ρ ^ 80 := by
    have h1 : resolvent_l2 (((a⁻¹ : ℝ) : ℂ) • χ) ≤ a⁻¹ * resolvent_l2 χ := by
      refine jointCompare_l2_le (inv_pos.2 ha).le fun y => ?_
      simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 ha), le_refl]
    have h2 : resolvent_l2 χ = 1 := by rw [resolvent_l2, hχ1, Real.sqrt_one]
    rw [h2, mul_one] at h1
    have h3 : a⁻¹ ≤ ρ ^ 60 := hainv.trans_eq (by rw [← pow_mul])
    have h4 : resolvent_l2 g ≤ resolvent_l2 (((a⁻¹ : ℝ) : ℂ) • χ) + resolvent_l2 (Δ *ᵥ u) := by
      rw [hgdef, hPu, sub_eq_add_neg]
      refine (jointCompare_l2_add _ _).trans_eq ?_
      rw [jointCompare_l2_neg]
    have h5 : ρ ^ 3 ≤ ρ ^ 60 := pow_le_pow_right₀ hρ1 (by norm_num)
    have h6 := big 1 60 80 2 (by norm_num) (by norm_num)
    linarith
  -- decay from the source to the far blocks
  have hfar : ∀ j, j ≠ i → ∀ z ∈ A j, ∀ y ∈ insert x F,
      Real.exp (10 * T) / 2 - Real.exp (3 * T) ≤ (torusDist z y : ℝ) := by
    intro j hj z hz y hyF
    rcases Finset.mem_insert.1 hyF with h | h
    · rw [h]
      have h1 := hsep j i hj z hz z₀ (hFA hz₀F)
      have h2 : (torusDist z z₀ : ℝ) ≤ torusDist z x + torusDist x z₀ := by
        exact_mod_cast jointCompare_dist_triangle z x z₀
      linarith
    · have h1 := hsep j i hj z hz y (hFA h)
      linarith [Real.exp_pos (3 * T)]
  have hfarblk : ∀ j, j ≠ i → witness_blk (A j) u ≤ Real.exp (-Real.exp (7 * T)) := by
    intro j hj
    have h := jointCompare_decay (a := α * T) (S := insert x F) (B := A j) (g := g) hH hT60
      hαT'' hR hS hR0 hS0 hβ (by rw [← hρdef]; exact hβe)
      (by rw [← hρdef]; exact hy) (by rw [← hρdef]; exact hF') hg0 (by rw [← hρdef]; exact hgn)
      (hfar j hj) hV
    rwa [← hG, ← huG] at h
  -- the tail of the diagonal shift
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.exp (-Real.exp (6 * T)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact Real.exp_pos _
  have hsmall : s * ρ ^ 100 * t ≤ ε := by
    rw [hsdef, hρpow, ht, hε, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h1 : τ * T ≤ T / 2 := by
      have := mul_le_mul_of_nonneg_right hτ' (show 0 ≤ T by linarith)
      linarith
    have h2 : 2 * T ≤ Real.exp (6 * T) := by linarith [Real.add_one_le_exp (6 * T)]
    push_cast
    linarith
  have hsmall' : ∀ k : ℕ, k ≤ 100 → s * ρ ^ k * t ≤ ε := fun k hk =>
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1 hk) hs0.le)
      ht0.le).trans hsmall
  obtain ⟨f4, hf4⟩ : ∃ f4 : Site L → ℂ,
      f4 = fun y => if y ∈ A i then 0 else u y * (δX y : ℂ) := ⟨_, rfl⟩
  have hf4n : resolvent_l2 f4 ≤ t := by
    have h1 : resolvent_l2 f4 ≤
        √(Fintype.card (Site L) : ℝ) * (ρ ^ 20 * Real.exp (-Real.exp (7 * T))) := by
      refine jointCompare_l2_le_const (by positivity) fun y => ?_
      rw [hf4]
      simp only
      split_ifs with h
      · rw [norm_zero]
        positivity
      · by_cases hex : ∃ j, y ∈ A j
        · obtain ⟨j, hj⟩ := hex
          have hji : j ≠ i := fun h' => h (h' ▸ hj)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
          refine mul_le_mul ((hδXb y).trans ?_) ?_ (norm_nonneg _) (by positivity)
          · rw [← hη]
            exact mul_le_of_le_one_right hZ0.le hη1
          · refine le_trans ?_ (hfarblk j hji)
            refine le_of_sq_le_sq ?_ (jointCompare_l2_nonneg _)
            rw [jointCompare_blk_sq]
            exact Finset.single_le_sum (f := fun y => ‖u y‖ ^ 2) (fun _ _ => sq_nonneg _) hj
        · rw [hδX y (not_exists.1 hex), Complex.ofReal_zero, mul_zero, norm_zero]
          positivity
    have h2 : ρ ^ 20 * Real.exp (-Real.exp (7 * T)) =
        Real.exp (α * T + -Real.exp (7 * T)) := by
      rw [← hZ, ← Real.exp_add]
    rw [h2] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right (jointCompare_sqrt_card hV)
      (Real.exp_pos _).le).trans ?_)
    rw [ht, ← Real.exp_add, Real.exp_le_exp]
    exact jointCompare_tail_exponent hT60 (hαT''.trans (by linarith))
  -- the maps of the comparison state
  have hGaA : ∀ f, witness_blk (A i) (da.G *ᵥ f) ≤ s * ρ ^ 22 * resolvent_l2 f := by
    intro f
    rw [hGadef]
    exact jointCompare_blk_all hHas hβ hs0 hρ0 hβi hya hdeta
      (fun z => by rw [← hGadef]; exact henta z z) hAc f
  have hGaS : ∀ (S S' : Finset (Site L)) (f : Site L → ℂ), (S.card : ℝ) ≤ 2 * ρ ^ 2 →
      (S'.card : ℝ) ≤ 2 * ρ ^ 2 → (∀ z ∉ S', f z = 0) →
      witness_blk S (da.G *ᵥ f) ≤ 2 * ρ ^ 22 * resolvent_l2 f :=
    fun S S' f hSc hS'c hf => jointCompare_blk_supp hρ0 henta hSc hS'c hf
  -- the seminorm `‖B_a v‖`
  obtain ⟨N, hN⟩ : ∃ N : (Site L → ℂ) → ℝ,
      N = fun v => resolvent_l2 (witness_root d.β da.ν (da.G *ᵥ v)) := ⟨_, rfl⟩
  have hNsqrt : ∀ v, √(jointImForm da.G v) = N v := by
    intro v
    simp only [hN]
    rw [hGadef, ← jointCompare_form_sq hHas.1 hβ.le hνa0 hdeta]
    exact Real.sqrt_sq (jointCompare_l2_nonneg _)
  have hNadd : ∀ v w, N (v + w) ≤ N v + N w := fun v w => by
    simp only [hN]
    exact jointCompare_form_add _ _ _ _ _
  have hNsub : ∀ v w, N (v - w) ≤ N v + N w := fun v w => by
    simp only [hN]
    exact jointCompare_form_sub _ _ _ _ _
  have hNgen : ∀ v, N v ≤ s * ρ ^ 11 * resolvent_l2 v := by
    intro v
    simp only [hN]
    rw [hGadef]
    exact jointCompare_form_gen hHas.1 hβ hs0 hρ0 hβi hya hνa0 hdeta v
  have hNsupp : ∀ (S : Finset (Site L)) (v : Site L → ℂ), (S.card : ℝ) ≤ 2 * ρ ^ 2 →
      (∀ z ∉ S, v z = 0) → N v ≤ ρ ^ 20 * resolvent_l2 v := by
    intro S v hSc hv
    simp only [hN]
    rw [hGadef]
    exact jointCompare_form_supp hHas.1 hβ.le hρ1 hρ10 hνa0 hdeta
      (fun y z => by rw [← hGadef]; exact henta y z) hSc hv
  -- the block shift
  have hmuls : ∀ w : Site L → ℂ, ∀ z ∉ A i, jointBlockMul (A i) w δX z = 0 := by
    intro w z hz
    simp [jointBlockMul, hz]
  have hmul : ∀ w : Site L → ℂ,
      resolvent_l2 (jointBlockMul (A i) w δX) ≤ ρ ^ 20 * η * witness_blk (A i) w := by
    intro w
    refine jointCompare_l2_le (mul_nonneg hZ0.le hη0.le) fun y => ?_
    unfold jointBlockMul witness_mask
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm, hη]
      exact mul_le_mul_of_nonneg_right (hδXb y) (norm_nonneg _)
    · simp
  -- the difference of the inverse pencils
  obtain ⟨f2, hf2⟩ : ∃ f2 : Site L → ℂ,
      f2 = fun y => (d.β : ℂ) * (d.ν y - da.ν y) * u y := ⟨_, rfl⟩
  have hPau : fieldPencil Ha 0 d.β da.ν *ᵥ u =
      ξ + e + f2 + jointBlockMul (A i) u δX + f4 := by
    funext y
    have h1 := congrFun hPuξ y
    have h2 : (fieldPencil Ha 0 d.β da.ν *ᵥ u) y =
        (fieldPencil H 0 d.β d.ν *ᵥ u) y + f2 y + u y * (δX y : ℂ) := by
      have h3 : fieldPencil Ha 0 d.β da.ν = fieldPencil H 0 d.β d.ν +
          diagonal (fun z => (δX z : ℂ) + (d.β : ℂ) * (d.ν z - da.ν z)) := by
        rw [hHa]
        ext b c
        by_cases hbc : b = c
        · subst hbc
          simp [fieldPencil]
          ring
        · simp [fieldPencil, diagonal_apply_ne _ hbc]
      rw [h3, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, hf2]
      ring
    rw [h2, h1]
    simp only [Pi.add_apply, jointBlockMul, hf4]
    split_ifs <;> ring
  have hGaPau : da.G *ᵥ (fieldPencil Ha 0 d.β da.ν *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, hGaPa, Matrix.one_mulVec]
  have hdiff : u - da.G *ᵥ ξ = da.G *ᵥ e + da.G *ᵥ f2 +
      da.G *ᵥ jointBlockMul (A i) u δX + da.G *ᵥ f4 := by
    calc u - da.G *ᵥ ξ = da.G *ᵥ (fieldPencil Ha 0 d.β da.ν *ᵥ u) - da.G *ᵥ ξ := by
          rw [hGaPau]
      _ = _ := by
          rw [hPau]
          simp only [Matrix.mulVec_add]
          abel
  have hf2n : resolvent_l2 f2 ≤ 2 * d.β * s * ρ ^ 151 * ε := by
    have h1 : resolvent_l2 f2 ≤ 2 * d.β * ρ ^ 20 * resolvent_l2 u := by
      refine jointCompare_l2_le (by positivity) fun y => ?_
      rw [hf2]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h2 : ‖d.ν y - da.ν y‖ ≤ 2 * ρ ^ 20 := by
        linarith [norm_sub_le (d.ν y) (da.ν y), hν y, hνa y]
      exact (mul_le_mul_of_nonneg_left h2 hβ.le).trans_eq (by ring)
    exact h1.trans ((mul_le_mul_of_nonneg_left hul (by positivity)).trans_eq (by ring))
  have hβs' : ∀ n : ℕ, (s * ρ ^ n) * (2 * d.β * s * ρ ^ 151 * ε) ≤ 2 * ρ ^ (n + 151) * ε := by
    intro n
    have h1 : (s * ρ ^ n) * (2 * d.β * s * ρ ^ 151 * ε) =
        (d.β * s ^ 2) * (2 * ρ ^ (n + 151) * ε) := by ring
    rw [h1]
    exact mul_le_of_le_one_left (by positivity) hβs
  -- the first inequality of (18.12)
  have hblk : witness_blk (A i) (u - da.G *ᵥ ξ) ≤ ρ ^ 220 * η := by
    have t1 : witness_blk (A i) (da.G *ᵥ e) ≤ 2 * ρ ^ 142 * ε :=
      (hGaS (A i) (insert x F) e hAc' hF' hes).trans
        ((mul_le_mul_of_nonneg_left heb (by positivity)).trans_eq (by ring))
    have t2 : witness_blk (A i) (da.G *ᵥ f2) ≤ 2 * ρ ^ 173 * ε :=
      (hGaA f2).trans ((mul_le_mul_of_nonneg_left hf2n (by positivity)).trans (hβs' 22))
    have t3 : witness_blk (A i) (da.G *ᵥ jointBlockMul (A i) u δX) ≤ 2 * ρ ^ 182 * η := by
      have h1 : resolvent_l2 (jointBlockMul (A i) u δX) ≤ ρ ^ 160 * η :=
        (hmul u).trans ((mul_le_mul_of_nonneg_left hAu'
          (mul_nonneg hZ0.le hη0.le)).trans_eq (by ring))
      exact (hGaS (A i) (A i) _ hAc' hAc' (hmuls u)).trans
        ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))
    have t4 : witness_blk (A i) (da.G *ᵥ f4) ≤ ε :=
      (hGaA f4).trans ((mul_le_mul_of_nonneg_left hf4n (by positivity)).trans
        (hsmall' 22 (by norm_num)))
    have h5 : witness_blk (A i) (u - da.G *ᵥ ξ) ≤
        2 * ρ ^ 142 * ε + 2 * ρ ^ 173 * ε + 2 * ρ ^ 182 * η + ε := by
      rw [hdiff]
      refine (jointCompare_blk_add _ _ _).trans (add_le_add ?_ t4)
      refine (jointCompare_blk_add _ _ _).trans (add_le_add ?_ t3)
      exact (jointCompare_blk_add _ _ _).trans (add_le_add t1 t2)
    have h6 : 2 * ρ ^ 142 * ε ≤ 2 * ρ ^ 182 * η :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1 (by norm_num))
        zero_le_two) hεη hε0.le (by positivity)
    have h7 : 2 * ρ ^ 173 * ε ≤ 2 * ρ ^ 182 * η :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1 (by norm_num))
        zero_le_two) hεη hε0.le (by positivity)
    have h8 : ε ≤ ρ ^ 182 * η :=
      hεη.trans (le_mul_of_one_le_left hη0.le (one_le_pow₀ hρ1))
    have h9 : 7 * ρ ^ 182 ≤ ρ ^ 220 := big 3 182 220 7 (by norm_num) (by norm_num)
    have h10 := mul_le_mul_of_nonneg_right h9 hη0.le
    linarith
  -- the second inequality of (18.12)
  have hNPu : N (fieldPencil Ha 0 d.β da.ν *ᵥ u) ≤ ρ ^ 140 * ε := by
    have h1 : resolvent_l2 (witness_root d.β da.ν u) ≤
        ρ ^ 20 * resolvent_l2 (witness_root d.β d.ν u) :=
      jointCompare_root_le hβ.le hZ0 hy hνa u
    simp only [hN, hGaPau]
    exact h1.trans ((mul_le_mul_of_nonneg_left hqb hZ0.le).trans_eq (by ring))
  have hN2 : N (ξ + jointBlockMul (A i) (da.G *ᵥ ξ) δX) ≤ ρ ^ 300 * ε := by
    have hform : ξ + jointBlockMul (A i) (da.G *ᵥ ξ) δX =
        fieldPencil Ha 0 d.β da.ν *ᵥ u - e - f2 -
          jointBlockMul (A i) (u - da.G *ᵥ ξ) δX - f4 := by
      rw [hPau]
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, jointBlockMul]
      split_ifs <;> ring
    have n1 : N e ≤ ρ ^ 140 * ε :=
      (hNsupp (insert x F) e hF' hes).trans
        ((mul_le_mul_of_nonneg_left heb hZ0.le).trans_eq (by ring))
    have n2 : N f2 ≤ 2 * ρ ^ 162 * ε :=
      (hNgen f2).trans ((mul_le_mul_of_nonneg_left hf2n (by positivity)).trans (hβs' 11))
    have n3 : N (jointBlockMul (A i) (u - da.G *ᵥ ξ) δX) ≤ ρ ^ 260 * ε := by
      have h1 : resolvent_l2 (jointBlockMul (A i) (u - da.G *ᵥ ξ) δX) ≤ ρ ^ 240 * ε := by
        refine (hmul _).trans ((mul_le_mul_of_nonneg_left hblk
          (mul_nonneg hZ0.le hη0.le)).trans_eq ?_)
        rw [← hηη]
        ring
      exact (hNsupp (A i) _ hAc' (hmuls _)).trans
        ((mul_le_mul_of_nonneg_left h1 hZ0.le).trans_eq (by ring))
    have n4 : N f4 ≤ ε :=
      (hNgen f4).trans ((mul_le_mul_of_nonneg_left hf4n (by positivity)).trans
        (hsmall' 11 (by norm_num)))
    have h5 : ρ ^ 140 * ε ≤ ρ ^ 260 * ε :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ1 (by norm_num)) hε0.le
    have h6 : 2 * ρ ^ 162 * ε ≤ 2 * ρ ^ 260 * ε :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1 (by norm_num)) zero_le_two) hε0.le
    have h7 : ε ≤ ρ ^ 260 * ε := le_mul_of_one_le_left hε0.le (one_le_pow₀ hρ1)
    have h8 : 6 * ρ ^ 260 ≤ ρ ^ 300 := big 3 260 300 6 (by norm_num) (by norm_num)
    have h9 := mul_le_mul_of_nonneg_right h8 hε0.le
    rw [hform]
    linarith [hNsub (fieldPencil Ha 0 d.β da.ν *ᵥ u - e - f2 -
        jointBlockMul (A i) (u - da.G *ᵥ ξ) δX) f4,
      hNsub (fieldPencil Ha 0 d.β da.ν *ᵥ u - e - f2)
        (jointBlockMul (A i) (u - da.G *ᵥ ξ) δX),
      hNsub (fieldPencil Ha 0 d.β da.ν *ᵥ u - e) f2,
      hNsub (fieldPencil Ha 0 d.β da.ν *ᵥ u) e]
  refine ⟨fun j hj => ?_, ?_, ?_, fun ξ' hξ's hξ'n => ?_⟩
  · rw [jointCompare_blk_eq]
    exact hfarblk j hj
  · have h1 : √(∑ z ∈ A i, ‖u z - (Ga *ᵥ ξ) z‖ ^ 2) =
        witness_blk (A i) (u - da.G *ᵥ ξ) := jointCompare_blk_eq (A i) (u - da.G *ᵥ ξ)
    rw [h1, ← hη, ← pow_mul]
    exact hblk.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ1 (by norm_num)) hη0.le)
  · rw [hNsqrt, ← hε, ← pow_mul]
    exact hN2.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ1 (by norm_num)) hε0.le)
  -- the transfer (18.13)
  · obtain ⟨h, hh⟩ : ∃ h, h = ξ' - ξ := ⟨_, rfl⟩
    have hhs : ∀ z ∉ insert x F, h z = 0 := by
      intro z hz
      rw [hh, Pi.sub_apply, hξ's z hz, hξs z hz, sub_zero]
    have hhn : resolvent_l2 h ≤ ε := by
      have h1 : resolvent_l2 h = resolvent_l2 (ξ - ξ') := by
        rw [hh, ← jointCompare_l2_neg, neg_sub]
      rw [h1, hε]
      exact hξ'n
    have hsplit : ξ' + jointBlockMul (A i) (da.G *ᵥ ξ') δX =
        (ξ + jointBlockMul (A i) (da.G *ᵥ ξ) δX) + h +
          jointBlockMul (A i) (da.G *ᵥ h) δX := by
      have e1 : ξ' = ξ + h := by
        rw [hh]
        abel
      rw [e1, Matrix.mulVec_add]
      funext y
      simp only [jointBlockMul, Pi.add_apply]
      split_ifs <;> ring
    have m1 : N h ≤ ρ ^ 20 * ε :=
      (hNsupp (insert x F) h hF' hhs).trans (mul_le_mul_of_nonneg_left hhn hZ0.le)
    have m2 : N (jointBlockMul (A i) (da.G *ᵥ h) δX) ≤ 2 * ρ ^ 62 * ε := by
      have h1 : witness_blk (A i) (da.G *ᵥ h) ≤ 2 * ρ ^ 22 * ε :=
        (hGaS (A i) (insert x F) h hAc' hF' hhs).trans
          (mul_le_mul_of_nonneg_left hhn (by positivity))
      have h2 : resolvent_l2 (jointBlockMul (A i) (da.G *ᵥ h) δX) ≤ 2 * ρ ^ 42 * ε := by
        refine (hmul _).trans ((mul_le_mul_of_nonneg_left h1
          (mul_nonneg hZ0.le hη0.le)).trans ?_)
        have h3 : ρ ^ 20 * η * (2 * ρ ^ 22 * ε) = η * (2 * ρ ^ 42 * ε) := by ring
        rw [h3]
        exact mul_le_of_le_one_left (by positivity) hη1
      exact (hNsupp (A i) _ hAc' (hmuls _)).trans
        ((mul_le_mul_of_nonneg_left h2 hZ0.le).trans_eq (by ring))
    have m3 : N (ξ' + jointBlockMul (A i) (da.G *ᵥ ξ') δX) ≤ ρ ^ 400 * ε := by
      have h1 : ρ ^ 20 * ε ≤ ρ ^ 300 * ε :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ1 (by norm_num)) hε0.le
      have h2 : 2 * ρ ^ 62 * ε ≤ 2 * ρ ^ 300 * ε :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1 (by norm_num)) zero_le_two) hε0.le
      have h3 : 4 * ρ ^ 300 ≤ ρ ^ 400 := big 2 300 400 4 (by norm_num) (by norm_num)
      have h4 := mul_le_mul_of_nonneg_right h3 hε0.le
      rw [hsplit]
      linarith [hNadd ((ξ + jointBlockMul (A i) (da.G *ᵥ ξ) δX) + h)
          (jointBlockMul (A i) (da.G *ᵥ h) δX),
        hNadd (ξ + jointBlockMul (A i) (da.G *ᵥ ξ) δX) h]
    rw [hNsqrt]
    refine m3.trans ?_
    rw [hρpow, hε, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    linarith

end Anderson2D.Return
