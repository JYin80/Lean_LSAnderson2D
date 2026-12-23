module

public import Anderson2D.Return.JointSteps
public import Anderson2D.Grid.Law
public import Anderson2D.Host.Resolvent
public import Anderson2D.Ward

/-!
# Combes–Thomas decay with a free rate, (18.7)

For a real symmetric `H` of finite range `R₀` and off-diagonal absolute row sums at most `S₀`,
and a field with `Im ν ≥ y₀`, the Green function decays at any rate `σ` with
`S₀(e^{σR₀} − 1) ≤ βy₀/2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Host Anderson2D.Grid
open scoped ENNReal NNReal Classical

noncomputable section

namespace Anderson2D.Return

variable {L : ℕ} [NeZero L]

/-! ### The torus distance -/

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private lemma localize_cyclicDist_eq (x y : ZMod L) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Adding an integer `k` moves the least-absolute-value representative by at most `|k|`. -/
private lemma localize_valMinAbs_add_le (a : ZMod L) (k : ℤ) :
    (a + k).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs := by
  have h := ZMod.natAbs_min_of_le_div_two L (a + k).valMinAbs (a.valMinAbs + k)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  omega

/-- The cyclic distance is symmetric. -/
private lemma localize_cyclicDist_comm (a b : ZMod L) : cyclicDist a b = cyclicDist b a := by
  rw [localize_cyclicDist_eq, localize_cyclicDist_eq, ← neg_sub, ZMod.natAbs_valMinAbs_neg]

/-- The triangle inequality for the cyclic distance. -/
private lemma localize_cyclicDist_triangle (a b c : ZMod L) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [localize_cyclicDist_eq, localize_cyclicDist_eq, localize_cyclicDist_eq]
  have h := localize_valMinAbs_add_le (a - b) (b - c).valMinAbs
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

/-- The cyclic distance of a point to itself vanishes. -/
private lemma localize_cyclicDist_self (a : ZMod L) : cyclicDist a a = 0 := by
  rw [localize_cyclicDist_eq, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero]

/-- The torus distance is symmetric. -/
private lemma localize_torusDist_comm (x y : Site L) : torusDist x y = torusDist y x := by
  rw [torusDist, torusDist, localize_cyclicDist_comm x.1, localize_cyclicDist_comm x.2]

/-- The torus distance of a site to itself vanishes. -/
private lemma localize_torusDist_self (x : Site L) : torusDist x x = 0 := by
  simp [torusDist, localize_cyclicDist_self]

/-- The triangle inequality for the torus distance. -/
private lemma localize_torusDist_triangle (x y z : Site L) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := localize_cyclicDist_triangle x.1 y.1 z.1
  have h2 := localize_cyclicDist_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- The distance to a fixed site changes by at most the distance between the two sites. -/
private lemma localize_dist_lipschitz (x y z : Site L) :
    |(torusDist x z : ℝ) - torusDist y z| ≤ torusDist x y := by
  have h1 := localize_torusDist_triangle x y z
  have h2 := localize_torusDist_triangle y x z
  rw [localize_torusDist_comm y x] at h2
  have h1' : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by exact_mod_cast h1
  have h2' : (torusDist y z : ℝ) ≤ torusDist x y + torusDist x z := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- `|e^t − 1| ≤ e^{s} − 1` for `|t| ≤ s`. -/
private lemma localize_abs_exp_sub_one_le {t s : ℝ} (h : |t| ≤ s) :
    |Real.exp t - 1| ≤ Real.exp s - 1 := by
  have hs : Real.exp |t| ≤ Real.exp s := Real.exp_le_exp.2 h
  rcases le_total 0 t with ht | ht
  · have h0 : 0 ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    rw [abs_of_nonneg h0]
    rw [abs_of_nonneg ht] at hs
    linarith
  · have h0 : Real.exp t - 1 ≤ 0 := by linarith [Real.exp_le_one_iff.2 ht]
    rw [abs_of_nonpos h0]
    rw [abs_of_nonpos ht] at hs
    have h1 := Real.add_one_le_exp (-t)
    have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_le_one_iff.2 ht
    nlinarith [Real.exp_pos t, Real.exp_pos (-t)]

/-! ### The Euclidean norm -/

/-- The Euclidean norm is the norm of `EuclideanSpace`. -/
private lemma localize_l2_eq (f : Site L → ℂ) :
    resolvent_l2 f = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (Site L))‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

/-- The Euclidean norm is nonnegative. -/
private lemma localize_l2_nonneg (f : Site L → ℂ) : 0 ≤ resolvent_l2 f := Real.sqrt_nonneg _

/-- The square of the Euclidean norm is the sum of squares. -/
private lemma localize_l2_sq (f : Site L → ℂ) : resolvent_l2 f ^ 2 = ∑ x, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Each value is bounded by the Euclidean norm. -/
private lemma localize_norm_le_l2 (f : Site L → ℂ) (x : Site L) : ‖f x‖ ≤ resolvent_l2 f := by
  refine (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).2 ?_
  exact Finset.single_le_sum (f := fun y => ‖f y‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ x)

/-- The Euclidean norm vanishes only at `0`. -/
private lemma localize_eq_zero_of_l2 {f : Site L → ℂ} (h : resolvent_l2 f ≤ 0) : f = 0 :=
  funext fun x => norm_le_zero_iff.1 ((localize_norm_le_l2 f x).trans h)

/-- The triangle inequality for the Euclidean norm. -/
private lemma localize_l2_add (f g : Site L → ℂ) :
    resolvent_l2 (f + g) ≤ resolvent_l2 f + resolvent_l2 g := by
  simp only [localize_l2_eq]
  exact norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℂ (Site L)) (WithLp.toLp 2 g)

/-- The Euclidean norm of the negative. -/
private lemma localize_l2_neg (f : Site L → ℂ) : resolvent_l2 (-f) = resolvent_l2 f := by
  simp [resolvent_l2]

/-- The Cauchy–Schwarz inequality `|⟨f, g⟩| ≤ ‖f‖‖g‖`. -/
private lemma localize_cs (f g : Site L → ℂ) :
    ‖∑ x, star (f x) * g x‖ ≤ resolvent_l2 f * resolvent_l2 g := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-! ### Coercivity of the pencil and the Schur test -/

/-- For Hermitian `H`, `β > 0` and `Im u ≥ y₀`, the pencil `H − β[u]` satisfies
`‖(H − β[u]) f‖ ≥ β y₀ ‖f‖`. -/
private lemma localize_coercive {H : Matrix (Site L) (Site L) ℂ} (hH : H.IsHermitian) {β y₀ : ℝ}
    (hβ : 0 < β) {u : Site L → ℂ} (hu : ∀ x, y₀ ≤ (u x).im) (f : Site L → ℂ) :
    β * y₀ * resolvent_l2 f ≤ resolvent_l2 (fieldPencil H 0 β u *ᵥ f) := by
  set g := fieldPencil H 0 β u *ᵥ f with hg
  have hgx : ∀ x, g x = (H *ᵥ f) x - (β : ℂ) * (u x * f x) := by
    intro x
    simp [hg, fieldPencil, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal]
  have hs : (∑ x, star (f x) * g x).im = -(β * ∑ x, (u x).im * ‖f x‖ ^ 2) := by
    have h0 : (∑ x, star (f x) * (H *ᵥ f) x).im = 0 := by
      have := hH.im_star_dotProduct_mulVec_self f
      simpa [dotProduct] using this
    have h1 : ∀ x, star (f x) * g x =
        star (f x) * (H *ᵥ f) x - ((β * ‖f x‖ ^ 2 : ℝ) : ℂ) * u x := by
      intro x
      have h2 : star (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
        push_cast
        rfl
      rw [hgx x]
      push_cast at h2 ⊢
      linear_combination (-(β : ℂ) * u x) * h2
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Complex.sub_im, h0, zero_sub, Complex.im_sum, Finset.mul_sum]
    simp only [Complex.im_ofReal_mul, neg_inj]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hlow : β * y₀ * resolvent_l2 f ^ 2 ≤ ‖∑ x, star (f x) * g x‖ := by
    have h1 : -(∑ x, star (f x) * g x).im ≤ ‖∑ x, star (f x) * g x‖ :=
      (neg_le_abs _).trans (Complex.abs_im_le_norm _)
    rw [hs, neg_neg, Finset.mul_sum] at h1
    refine le_trans ?_ h1
    rw [localize_l2_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h := mul_nonneg hβ.le (mul_nonneg (sub_nonneg.2 (hu x)) (sq_nonneg ‖f x‖))
    linarith
  have hup := localize_cs f g
  by_cases hN : resolvent_l2 f = 0
  · rw [hN, mul_zero]
    exact localize_l2_nonneg _
  · have hpos : 0 < resolvent_l2 f := lt_of_le_of_ne (localize_l2_nonneg f) (Ne.symm hN)
    refine le_of_mul_le_mul_left ?_ hpos
    calc resolvent_l2 f * (β * y₀ * resolvent_l2 f) = β * y₀ * resolvent_l2 f ^ 2 := by ring
      _ ≤ _ := hlow.trans hup

/-- The Schur test: if `‖E_xy‖ ≤ c W_xy` and the row and column sums of `W` are at most `Z`,
then `‖E f‖ ≤ c Z ‖f‖`. -/
private lemma localize_schur {E : Matrix (Site L) (Site L) ℂ} {W : Site L → Site L → ℝ} {c Z : ℝ}
    (hc : 0 ≤ c) (hZ : 0 ≤ Z) (hW : ∀ x y, 0 ≤ W x y) (hE : ∀ x y, ‖E x y‖ ≤ c * W x y)
    (hrow : ∀ x, ∑ y, W x y ≤ Z) (hcol : ∀ y, ∑ x, W x y ≤ Z) (f : Site L → ℂ) :
    resolvent_l2 (E *ᵥ f) ≤ c * Z * resolvent_l2 f := by
  have step1 : ∀ x, ‖(E *ᵥ f) x‖ ≤ c * ∑ y, W x y * ‖f y‖ := by
    intro x
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul]
    nlinarith [hE x y, norm_nonneg (f y)]
  have step2 : ∀ x, (∑ y, W x y * ‖f y‖) ^ 2 ≤ Z * ∑ y, W x y * ‖f y‖ ^ 2 := by
    intro x
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Site L))
      (r := fun y => W x y * ‖f y‖) (f := fun y => W x y)
      (g := fun y => W x y * ‖f y‖ ^ 2) (fun y _ => hW x y)
      (fun y _ => mul_nonneg (hW x y) (sq_nonneg _)) (fun y _ => le_of_eq (by ring))
    exact h.trans (mul_le_mul_of_nonneg_right (hrow x)
      (Finset.sum_nonneg fun y _ => mul_nonneg (hW x y) (sq_nonneg _)))
  have step3 : ∑ x, ‖(E *ᵥ f) x‖ ^ 2 ≤ (c * Z) ^ 2 * ∑ y, ‖f y‖ ^ 2 := by
    calc ∑ x, ‖(E *ᵥ f) x‖ ^ 2
        ≤ ∑ x, (c ^ 2 * Z) * ∑ y, W x y * ‖f y‖ ^ 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (step1 x) 2
          calc ‖(E *ᵥ f) x‖ ^ 2 ≤ (c * ∑ y, W x y * ‖f y‖) ^ 2 := h1
            _ = c ^ 2 * (∑ y, W x y * ‖f y‖) ^ 2 := by ring
            _ ≤ c ^ 2 * (Z * ∑ y, W x y * ‖f y‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (step2 x) (sq_nonneg c)
            _ = _ := by ring
      _ = (c ^ 2 * Z) * ∑ y, ‖f y‖ ^ 2 * ∑ x, W x y := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ (c ^ 2 * Z) * ∑ y, ‖f y‖ ^ 2 * Z := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_)
            (mul_nonneg (sq_nonneg c) hZ)
          exact mul_le_mul_of_nonneg_left (hcol y) (sq_nonneg _)
      _ = (c * Z) ^ 2 * ∑ y, ‖f y‖ ^ 2 := by rw [← Finset.sum_mul]; ring
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (mul_nonneg hc hZ) (localize_l2_nonneg f), ?_⟩
  rw [mul_pow, localize_l2_sq]
  exact step3

/-! ### The statements -/

/-- Off-diagonal absolute row sums at most `S`. -/
def JointOffRowSumLe (H : Matrix (Site L) (Site L) ℂ) (S : ℝ) : Prop :=
  ∀ x, ∑ z ∈ Finset.univ.erase x, ‖H x z‖ ≤ S

/-- (18.7) with a free rate `σ`: if `S₀(e^{σR₀} − 1) ≤ βy₀/2`, the pencil is
invertible and `|G_xz| ≤ (2/(βy₀)) e^{−σ d(x,z)}`. -/
theorem joint_localize {H : Matrix (Site L) (Site L) ℂ} {β y₀ R₀ S₀ σ : ℝ}
    {ν : Site L → ℂ} (hH : RealSym H) (hR : RangeLe H R₀) (hS : JointOffRowSumLe H S₀)
    (hβ : 0 < β) (hy₀ : 0 < y₀) (hν : ∀ x, y₀ ≤ (ν x).im) (hσ : 0 ≤ σ)
    (hCT : S₀ * (Real.exp (σ * R₀) - 1) ≤ β * y₀ / 2) :
    IsUnit (fieldPencil H 0 β ν).det ∧
      ∀ x z, ‖green H β ν x z‖ ≤ 2 / (β * y₀) * Real.exp (-σ * (torusDist x z : ℝ)) := by
  have hby : 0 < β * y₀ := mul_pos hβ hy₀
  have hS0 : 0 ≤ S₀ := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hS 0)
  -- invertibility
  have hdet : IsUnit (fieldPencil H 0 β ν).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨f, hf, hAf⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 := localize_coercive hH.1 hβ hν f
    rw [hAf] at h1
    have hz : resolvent_l2 (0 : Site L → ℂ) = 0 := by simp [resolvent_l2]
    rw [hz] at h1
    exact hf (localize_eq_zero_of_l2 (by nlinarith [localize_l2_nonneg f]))
  refine ⟨hdet, fun x z => ?_⟩
  set A := fieldPencil H 0 β ν with hA
  set φ : Site L → ℝ := fun y => (torusDist y z : ℝ) with hφ
  set vt : Site L → ℂ := fun y => ((Real.exp (σ * φ y) : ℝ) : ℂ) * green H β ν y z with hvt
  set E : Matrix (Site L) (Site L) ℂ :=
    of fun a b => H a b * ((Real.exp (σ * (φ a - φ b)) - 1 : ℝ) : ℂ) with hE
  set e : Site L → ℂ := fun y => if y = z then 1 else 0 with he
  -- the conjugated equation `A vt + E vt = e`
  have hAE : ∀ a b, A a b + E a b = A a b * ((Real.exp (σ * (φ a - φ b)) : ℝ) : ℂ) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp [hE]
    · have h1 : A a b = H a b := by simp [hA, fieldPencil, diagonal_apply_ne _ hab]
      simp only [hE, of_apply, h1]
      push_cast
      ring
  have hAG : A * green H β ν = 1 := Matrix.mul_nonsing_inv _ hdet
  have hconj : A *ᵥ vt + E *ᵥ vt = e := by
    funext a
    rw [← Matrix.add_mulVec]
    have h1 : ((A + E) *ᵥ vt) a = ((Real.exp (σ * φ a) : ℝ) : ℂ) * (A * green H β ν) a z := by
      simp only [mulVec, dotProduct, Matrix.add_apply, hAE, hvt, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h2 : ((Real.exp (σ * (φ a - φ b)) : ℝ) : ℂ) * ((Real.exp (σ * φ b) : ℝ) : ℂ) =
          ((Real.exp (σ * φ a) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        congr 2
        ring
      linear_combination (A a b * green H β ν b z) * h2
    rw [h1, hAG, Matrix.one_apply]
    by_cases haz : a = z
    · subst haz
      simp [he, hφ, localize_torusDist_self]
    · simp [he, haz]
  -- the weight of the off-diagonal part and the entries of `E`
  set c : ℝ := max (Real.exp (σ * R₀) - 1) 0 with hc
  set W : Site L → Site L → ℝ := fun a b => if a = b then 0 else ‖H a b‖ with hW
  have hW0 : ∀ a b, 0 ≤ W a b := fun a b => by
    simp only [hW]
    split_ifs <;> simp
  have hEbd : ∀ a b, ‖E a b‖ ≤ c * W a b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp [hE, hW]
    · have hWab : W a b = ‖H a b‖ := by simp [hW, hab]
      rw [hWab]
      by_cases h0 : H a b = 0
      · simp [hE, h0]
      · have hd : (torusDist a b : ℝ) ≤ R₀ := by
          by_contra hlt
          exact h0 (hR a b (not_le.1 hlt))
        have hlip := localize_dist_lipschitz a b z
        have ht : |σ * (φ a - φ b)| ≤ σ * R₀ := by
          rw [abs_mul, abs_of_nonneg hσ]
          exact mul_le_mul_of_nonneg_left (hlip.trans hd) hσ
        have hexp := localize_abs_exp_sub_one_le ht
        simp only [hE, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hexp.trans (le_max_left _ _)) (norm_nonneg _)
  have hrow : ∀ a, ∑ b, W a b ≤ S₀ := by
    intro a
    have h1 : ∑ b, W a b = ∑ b ∈ Finset.univ.erase a, W a b :=
      (Finset.sum_erase _ (by simp [hW])).symm
    rw [h1]
    refine (le_of_eq (Finset.sum_congr rfl fun b hb => ?_)).trans (hS a)
    simp [hW, (Finset.ne_of_mem_erase hb).symm]
  have hcol : ∀ b, ∑ a, W a b ≤ S₀ := by
    intro b
    have hsym : ∀ a, W a b = W b a := by
      intro a
      by_cases hab : a = b
      · subst hab
        rfl
      · simp only [hW, hab, Ne.symm hab, ite_false]
        rw [← hH.1.apply a b, norm_star]
    simp_rw [hsym]
    exact hrow b
  have hcS : c * S₀ ≤ β * y₀ / 2 := by
    rcases le_total 0 (Real.exp (σ * R₀) - 1) with h | h
    · rw [hc, max_eq_left h, mul_comm]
      exact hCT
    · rw [hc, max_eq_right h, zero_mul]
      positivity
  have hEn : resolvent_l2 (E *ᵥ vt) ≤ β * y₀ / 2 * resolvent_l2 vt := by
    refine (localize_schur (le_max_right _ _) hS0 hW0 hEbd hrow hcol vt).trans ?_
    exact mul_le_mul_of_nonneg_right hcS (localize_l2_nonneg _)
  have he1 : resolvent_l2 e = 1 := by
    have : ∑ y, ‖e y‖ ^ 2 = 1 := by
      have h1 : ∀ y, ‖e y‖ ^ 2 = if y = z then (1 : ℝ) else 0 := by
        intro y
        by_cases hy : y = z <;> simp [he, hy]
      simp [h1]
    rw [resolvent_l2, this, Real.sqrt_one]
  have hN : resolvent_l2 vt ≤ 2 / (β * y₀) := by
    have h1 := localize_coercive hH.1 hβ hν vt
    have h2 : A *ᵥ vt = e + -(E *ᵥ vt) := by
      rw [← hconj]
      abel
    have h3 := localize_l2_add e (-(E *ᵥ vt))
    rw [← h2, localize_l2_neg, he1] at h3
    rw [le_div_iff₀ hby]
    nlinarith [localize_l2_nonneg vt]
  -- the entry
  have hentry := (localize_norm_le_l2 vt x).trans hN
  have hnorm : ‖vt x‖ = Real.exp (σ * φ x) * ‖green H β ν x z‖ := by
    simp only [hvt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [hnorm] at hentry
  have hexp : Real.exp (-σ * (torusDist x z : ℝ)) = (Real.exp (σ * φ x))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    simp [hφ]
  rw [hexp, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith

end Anderson2D.Return
