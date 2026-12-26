module

public import AndersonEdge.Warm.EdgeDefs

/-!
# The form bound of the potential and the conjugated pencil (§18.2)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

/-! ### The torus and the form of `4 − A` -/

/-- The action of the hopping matrix. -/
private theorem potForm_hop {l : ℕ} [NeZero l] (f : Site l → ℂ) (x : Site l) :
    (hopping l *ᵥ f) x = f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)) := by
  simp [hopping, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

/-- A sum over the torus is invariant under translation. -/
private theorem potForm_shift {l : ℕ} [NeZero l] (F : Site l → ℝ) (e : Site l) :
    ∑ x, F (x + e) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight e) F

/-- A backward step in a sum over the torus becomes a forward step. -/
private theorem potForm_back {l : ℕ} [NeZero l] (F : Site l → Site l → ℝ) (e : Site l) :
    ∑ x, F x (x - e) = ∑ x, F (x + e) x := by
  simpa using (potForm_shift (fun x => F x (x - e)) e).symm

/-- The two forward neighbours are at torus distance at most `1`. -/
private theorem potForm_step {l : ℕ} [NeZero l] (x : Site l) :
    torusDist x (x + (1, 0)) ≤ 1 ∧ torusDist x (x + (0, 1)) ≤ 1 := by
  have h0 : ∀ a : ZMod l, cyclicDist a (a + 0) = 0 := fun a => by simp [cyclicDist]
  have h1 : ∀ a : ZMod l, cyclicDist a (a + 1) ≤ 1 := fun a => by
    refine (min_le_right _ _).trans ?_
    rw [add_sub_cancel_left, ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  exact ⟨max_le (h1 _) ((h0 _).le.trans zero_le_one), max_le ((h0 _).le.trans zero_le_one) (h1 _)⟩

/-- The torus distance to a fixed site is Lipschitz for the torus distance. -/
private theorem potForm_lip {l : ℕ} [NeZero l] (y u v : Site l) :
    |(torusDist u y : ℝ) - torusDist v y| ≤ torusDist u v := by
  have hc : ∀ a b : ZMod l, cyclicDist a b = (a - b).valMinAbs.natAbs := fun a b => by
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have htri : ∀ a b c : ZMod l, cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := fun a b c => by
    rw [hc, hc, hc, show a - c = (a - b) + (b - c) by ring]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
  have hcomm : ∀ a b : Site l, torusDist a b = torusDist b a := fun a b => by
    simp only [torusDist, cyclicDist, min_comm]
  have htri' : ∀ a b c : Site l, torusDist a c ≤ torusDist a b + torusDist b c := fun a b c => by
    have h1 := htri a.1 b.1 c.1
    have h2 := htri a.2 b.2 c.2
    simp only [torusDist]
    omega
  have h1 : (torusDist u y : ℝ) ≤ torusDist u v + torusDist v y := by exact_mod_cast htri' u v y
  have h2 : (torusDist v y : ℝ) ≤ torusDist u v + torusDist u y := by
    rw [hcomm u v]
    exact_mod_cast htri' v u y
  rw [abs_le]
  constructor <;> linarith

/-- The sum of the squared differences along one direction. -/
private theorem potForm_dir {l : ℕ} [NeZero l] (f : Site l → ℂ) (e : Site l) :
    ∑ x, ‖f (x + e) - f x‖ ^ 2 =
      2 * (∑ x, ‖f x‖ ^ 2) - 2 * ∑ x, (star (f x) * f (x + e)).re := by
  have h : ∀ a b : ℂ, ‖b - a‖ ^ 2 = ‖b‖ ^ 2 + ‖a‖ ^ 2 - 2 * (star a * b).re := fun a b => by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    potForm_shift (fun x => ‖f x‖ ^ 2) e]
  ring

/-- The form of `4 − A` is the sum of the squared differences over the bonds. -/
private theorem potForm_form {l : ℕ} [NeZero l] (f : Site l → ℂ) :
    (star f ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *ᵥ f)).re =
      (∑ x, ‖f (x + (1, 0)) - f x‖ ^ 2) + ∑ x, ‖f (x + (0, 1)) - f x‖ ^ 2 := by
  have hx : ∀ x : Site l, (star (f x) *
      ((((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *ᵥ f) x)).re =
      4 * ‖f x‖ ^ 2 - (star (f x) * f (x + (1, 0))).re - (star (f x) * f (x - (1, 0))).re -
        (star (f x) * f (x + (0, 1))).re - (star (f x) * f (x - (0, 1))).re := fun x => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, potForm_hop]
    simp only [smul_eq_mul, Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
      Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hb : ∀ e : Site l, ∑ x, (star (f x) * f (x - e)).re = ∑ x, (star (f x) * f (x + e)).re := by
    intro e
    rw [potForm_back (fun x y => (star (f x) * f y).re) e]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [potForm_dir, potForm_dir, dotProduct, Complex.re_sum]
  simp only [Pi.star_apply, hx, Finset.sum_sub_distrib, ← Finset.mul_sum, hb]
  ring

/-! ### The form bound of the potential -/

/-- The summation by parts of §18.2: if `Z = (4 − A + κ)X` with `|X| ≤ δ`, `|∇X| ≤ δ√κ` and
`δ ≤ 1/8`, then `|∑ Z|f|²| ≤ ¼⟨f, (4 − A)f⟩ + κ‖f‖²`. -/
theorem potForm_of_smoothed {l : ℕ} [NeZero l] {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 8)
    (X Z : Site l → ℝ)
    (hZ : (fun x => (Z x : ℂ)) = (((4 + κ : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      hopping l) *ᵥ fun x => (X x : ℂ))
    (hX : ∀ x, |X x| ≤ δ) (hD : ∀ x y, torusDist x y ≤ 1 → |X x - X y| ≤ δ * Real.sqrt κ) :
    PotForm κ Z := by
  intro f
  have hZx : ∀ x, Z x = (4 + κ) * X x -
      (X (x + (1, 0)) + X (x - (1, 0)) + X (x + (0, 1)) + X (x - (0, 1))) := fun x => by
    have h := congrFun hZ x
    rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, potForm_hop,
      smul_eq_mul] at h
    exact_mod_cast h
  have he : ∀ e : Site l, ∑ x, (X x - X (x + e)) * (‖f x‖ ^ 2 - ‖f (x + e)‖ ^ 2) =
      2 * (∑ x, X x * ‖f x‖ ^ 2) - (∑ x, X (x + e) * ‖f x‖ ^ 2) - ∑ x, X (x - e) * ‖f x‖ ^ 2 := by
    intro e
    have hb : ∑ x, X (x - e) * ‖f x‖ ^ 2 = ∑ x, X x * ‖f (x + e)‖ ^ 2 := by
      simpa using potForm_back (fun x y => X y * ‖f x‖ ^ 2) e
    have hs : ∑ x, X (x + e) * ‖f (x + e)‖ ^ 2 = ∑ x, X x * ‖f x‖ ^ 2 :=
      potForm_shift (fun x => X x * ‖f x‖ ^ 2) e
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, hb, hs]
    ring
  have hparts : ∑ x, Z x * ‖f x‖ ^ 2 = κ * (∑ x, X x * ‖f x‖ ^ 2) +
      (∑ x, (X x - X (x + (1, 0))) * (‖f x‖ ^ 2 - ‖f (x + (1, 0))‖ ^ 2)) +
      ∑ x, (X x - X (x + (0, 1))) * (‖f x‖ ^ 2 - ‖f (x + (0, 1))‖ ^ 2) := by
    have h : ∑ x, Z x * ‖f x‖ ^ 2 = (4 + κ) * (∑ x, X x * ‖f x‖ ^ 2) -
        ((∑ x, X (x + (1, 0)) * ‖f x‖ ^ 2) + (∑ x, X (x - (1, 0)) * ‖f x‖ ^ 2) +
          (∑ x, X (x + (0, 1)) * ‖f x‖ ^ 2) + ∑ x, X (x - (0, 1)) * ‖f x‖ ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hZx]; ring
    rw [h, he, he]
    ring
  have hN : 0 ≤ ∑ x, ‖f x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpot : |∑ x, X x * ‖f x‖ ^ 2| ≤ (∑ x, ‖f x‖ ^ 2) / 8 := by
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖)]
    have := mul_le_mul_of_nonneg_right ((hX x).trans hδ') (sq_nonneg ‖f x‖)
    linarith
  have hbond : ∀ e : Site l, (∀ x, torusDist x (x + e) ≤ 1) →
      |∑ x, (X x - X (x + e)) * (‖f x‖ ^ 2 - ‖f (x + e)‖ ^ 2)| ≤
        (∑ x, ‖f (x + e) - f x‖ ^ 2) / 4 + κ * (∑ x, ‖f x‖ ^ 2) / 16 := by
    intro e hstep
    have hpt : ∀ x, |(X x - X (x + e)) * (‖f x‖ ^ 2 - ‖f (x + e)‖ ^ 2)| ≤
        ‖f (x + e) - f x‖ ^ 2 / 4 + κ * (‖f x‖ ^ 2 + ‖f (x + e)‖ ^ 2) / 32 := by
      intro x
      have h1 : |X x - X (x + e)| ≤ Real.sqrt κ / 8 := by
        refine (hD _ _ (hstep x)).trans ?_
        have := mul_le_mul_of_nonneg_right hδ' (Real.sqrt_nonneg κ)
        linarith
      have h2 : |‖f x‖ ^ 2 - ‖f (x + e)‖ ^ 2| ≤
          ‖f (x + e) - f x‖ * (‖f x‖ + ‖f (x + e)‖) := by
        have hs : 0 ≤ ‖f x‖ + ‖f (x + e)‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
        rw [sq_sub_sq, abs_mul, abs_of_nonneg hs, mul_comm, norm_sub_rev]
        exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) hs
      rw [abs_mul]
      refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans ?_
      have hk : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
      generalize Real.sqrt κ = s at hk ⊢
      rw [← hk]
      nlinarith [sq_nonneg (‖f (x + e) - f x‖ / 2 - s * (‖f x‖ + ‖f (x + e)‖) / 8),
        mul_nonneg (sq_nonneg s) (sq_nonneg (‖f x‖ - ‖f (x + e)‖))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun x _ => hpt x).trans (le_of_eq ?_))
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum,
      Finset.sum_add_distrib, potForm_shift (fun x => ‖f x‖ ^ 2) e]
    ring
  have h1 := hbond (1, 0) fun x => (potForm_step x).1
  have h2 := hbond (0, 1) fun x => (potForm_step x).2
  rw [potForm_form, hparts]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_of_pos hκ]
  have h3 := mul_le_mul_of_nonneg_left hpot hκ.le
  have h4 := mul_nonneg hκ.le hN
  linarith

/-! ### The conjugated pencil -/

/-- The conjugated pencil applied to a field. -/
private theorem potForm_apply {l : ℕ} [NeZero l] (Z : Site l → ℝ) (E : ℝ) (ζ : Site l → ℂ)
    (φ : Site l → ℝ) (z : Site l → ℂ) (x : Site l) :
    ((diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) * fieldPencil (respHam Z) E 1 ζ *
      diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))) *ᵥ z) x =
      ((Real.exp (φ x - φ (x + (1, 0))) : ℝ) : ℂ) * z (x + (1, 0)) +
      ((Real.exp (φ x - φ (x - (1, 0))) : ℝ) : ℂ) * z (x - (1, 0)) +
      ((Real.exp (φ x - φ (x + (0, 1))) : ℝ) : ℂ) * z (x + (0, 1)) +
      ((Real.exp (φ x - φ (x - (0, 1))) : ℝ) : ℂ) * z (x - (0, 1)) +
      ((Z x : ℂ) - (E : ℂ) - ζ x) * z x := by
  have he : ∀ y : Site l, ((Real.exp (φ x) : ℝ) : ℂ) * ((Real.exp (-φ y) : ℝ) : ℂ) =
      ((Real.exp (φ x - φ y) : ℝ) : ℂ) := fun y => by
    rw [← Complex.ofReal_mul, ← Real.exp_add, ← sub_eq_add_neg]
  have h1 : ((Real.exp (φ x) : ℝ) : ℂ) * ((Real.exp (-φ x) : ℝ) : ℂ) = 1 := by
    rw [he, sub_self, Real.exp_zero, Complex.ofReal_one]
  have hw : diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ)) *ᵥ z =
      fun y => ((Real.exp (-φ y) : ℝ) : ℂ) * z y := funext fun y => mulVec_diagonal _ _ _
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal, hw]
  simp only [fieldPencil, respHam, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, mulVec_diagonal, potForm_hop, smul_eq_mul, Complex.ofReal_one,
    one_mul]
  simp only [← he]
  linear_combination (((Z x : ℂ) - (E : ℂ) - ζ x) * z x) * h1

/-- The real part of the conjugated equation: only `cosh` of the increments enters. -/
private theorem potForm_re {l : ℕ} [NeZero l] {Z : Site l → ℝ} {E : ℝ} {ζ : Site l → ℂ}
    {φ : Site l → ℝ} {z g : Site l → ℂ}
    (hg : (diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) * fieldPencil (respHam Z) E 1 ζ *
      diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))) *ᵥ z = g) :
    ∑ x, (star (z x) * g x).re =
      (∑ x, 2 * Real.cosh (φ x - φ (x + (1, 0))) * (star (z x) * z (x + (1, 0))).re) +
      (∑ x, 2 * Real.cosh (φ x - φ (x + (0, 1))) * (star (z x) * z (x + (0, 1))).re) +
      ∑ x, (Z x - E - (ζ x).re) * ‖z x‖ ^ 2 := by
  have hr : ∀ (r : ℝ) (a w : ℂ), (star a * ((r : ℂ) * w)).re = r * (star a * w).re :=
    fun r a w => by rw [mul_left_comm, Complex.re_ofReal_mul]
  have hV : ∀ c a : ℂ, (star a * (c * a)).re = c.re * ‖a‖ ^ 2 := fun c a => by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hx : ∀ x, (star (z x) * g x).re =
      Real.exp (φ x - φ (x + (1, 0))) * (star (z x) * z (x + (1, 0))).re +
      Real.exp (φ x - φ (x - (1, 0))) * (star (z x) * z (x - (1, 0))).re +
      Real.exp (φ x - φ (x + (0, 1))) * (star (z x) * z (x + (0, 1))).re +
      Real.exp (φ x - φ (x - (0, 1))) * (star (z x) * z (x - (0, 1))).re +
      (Z x - E - (ζ x).re) * ‖z x‖ ^ 2 := fun x => by
    rw [← hg, potForm_apply]
    simp only [mul_add, Complex.add_re, hr, hV, Complex.sub_re, Complex.ofReal_re]
  have hb : ∀ e : Site l, ∑ x, Real.exp (φ x - φ (x - e)) * (star (z x) * z (x - e)).re =
      ∑ x, Real.exp (-(φ x - φ (x + e))) * (star (z x) * z (x + e)).re := fun e => by
    rw [potForm_back (fun x y => Real.exp (φ x - φ y) * (star (z x) * z y).re) e]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [neg_sub]
    congr 1
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hc : ∀ e : Site l, ∑ x, 2 * Real.cosh (φ x - φ (x + e)) * (star (z x) * z (x + e)).re =
      (∑ x, Real.exp (φ x - φ (x + e)) * (star (z x) * z (x + e)).re) +
      ∑ x, Real.exp (-(φ x - φ (x + e))) * (star (z x) * z (x + e)).re := fun e => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [Real.cosh_eq]; ring
  simp only [hx, Finset.sum_add_distrib, hb, hc]
  ring

/-- The imaginary part of the conjugated equation: only `sinh` of the increments enters. -/
private theorem potForm_im {l : ℕ} [NeZero l] {Z : Site l → ℝ} {E : ℝ} {ζ : Site l → ℂ}
    {φ : Site l → ℝ} {z g : Site l → ℂ}
    (hg : (diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) * fieldPencil (respHam Z) E 1 ζ *
      diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))) *ᵥ z = g) :
    ∑ x, (star (z x) * g x).im =
      (∑ x, 2 * Real.sinh (φ x - φ (x + (1, 0))) * (star (z x) * z (x + (1, 0))).im) +
      (∑ x, 2 * Real.sinh (φ x - φ (x + (0, 1))) * (star (z x) * z (x + (0, 1))).im) -
      ∑ x, (ζ x).im * ‖z x‖ ^ 2 := by
  have hr : ∀ (r : ℝ) (a w : ℂ), (star a * ((r : ℂ) * w)).im = r * (star a * w).im :=
    fun r a w => by rw [mul_left_comm, Complex.im_ofReal_mul]
  have hV : ∀ c a : ℂ, (star a * (c * a)).im = c.im * ‖a‖ ^ 2 := fun c a => by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hx : ∀ x, (star (z x) * g x).im =
      Real.exp (φ x - φ (x + (1, 0))) * (star (z x) * z (x + (1, 0))).im +
      Real.exp (φ x - φ (x - (1, 0))) * (star (z x) * z (x - (1, 0))).im +
      Real.exp (φ x - φ (x + (0, 1))) * (star (z x) * z (x + (0, 1))).im +
      Real.exp (φ x - φ (x - (0, 1))) * (star (z x) * z (x - (0, 1))).im -
      (ζ x).im * ‖z x‖ ^ 2 := fun x => by
    rw [← hg, potForm_apply]
    simp only [mul_add, Complex.add_im, hr, hV, Complex.sub_im, Complex.ofReal_im]
    ring
  have hb : ∀ e : Site l, ∑ x, Real.exp (φ x - φ (x - e)) * (star (z x) * z (x - e)).im =
      -∑ x, Real.exp (-(φ x - φ (x + e))) * (star (z x) * z (x + e)).im := fun e => by
    rw [potForm_back (fun x y => Real.exp (φ x - φ y) * (star (z x) * z y).im) e,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [neg_sub, ← mul_neg]
    congr 1
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hs : ∀ e : Site l, ∑ x, 2 * Real.sinh (φ x - φ (x + e)) * (star (z x) * z (x + e)).im =
      (∑ x, Real.exp (φ x - φ (x + e)) * (star (z x) * z (x + e)).im) -
      ∑ x, Real.exp (-(φ x - φ (x + e))) * (star (z x) * z (x + e)).im := fun e => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [Real.sinh_eq]; ring
  simp only [hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, hb, hs]
  ring

/-- `cosh t − 1 ≤ q²` for `|t| ≤ q ≤ 1`. -/
private theorem potForm_cosh {q t : ℝ} (ht : |t| ≤ q) (hq : q ≤ 1) : Real.cosh t - 1 ≤ q ^ 2 := by
  have h1 : t ^ 2 ≤ q ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have h0 : q ^ 2 ≤ 1 := pow_le_one₀ ((abs_nonneg _).trans ht) hq
  have h2 : |t ^ 2 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have h3 := (le_abs_self _).trans (Real.abs_exp_sub_one_le h2)
  rw [abs_of_nonneg (show 0 ≤ t ^ 2 / 2 by positivity)] at h3
  linarith [Real.cosh_le_exp_half_sq t]

/-- `|sinh t| ≤ 2q` for `|t| ≤ q ≤ 1`. -/
private theorem potForm_sinh {q t : ℝ} (ht : |t| ≤ q) (hq : q ≤ 1) : |Real.sinh t| ≤ 2 * q := by
  have h1 := Real.abs_exp_sub_one_le (ht.trans hq)
  have h2 := Real.abs_exp_sub_one_le (x := -t) (by rw [abs_neg]; exact ht.trans hq)
  rw [abs_neg] at h2
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  rw [abs_le, Real.sinh_eq]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- `uv ≤ tu² + v²/(4t)` for `t > 0`. -/
private theorem potForm_amgm {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    u * v ≤ t * u ^ 2 + v ^ 2 / (4 * t) := by
  have h : t * u ^ 2 + v ^ 2 / (4 * t) - u * v = (2 * t * u - v) ^ 2 / (4 * t) := by
    field_simp
    ring
  have : 0 ≤ (2 * t * u - v) ^ 2 / (4 * t) := by positivity
  linarith

/-- The real part of the conjugated equation bounds the form of `4 − A` on the solution. -/
private theorem potForm_grad {l : ℕ} [NeZero l] {κ E q : ℝ} (hE : 4 - κ ≤ E) {Z : Site l → ℝ}
    (hZ : PotForm κ Z) {ζ : Site l → ℂ} (hζ : ∀ x, |(ζ x).re| ≤ κ) {φ : Site l → ℝ} (hq : q ≤ 1)
    (h1 : ∀ x, |φ x - φ (x + (1, 0))| ≤ q) (h2 : ∀ x, |φ x - φ (x + (0, 1))| ≤ q)
    {z g : Site l → ℂ}
    (hg : (diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) * fieldPencil (respHam Z) E 1 ζ *
      diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))) *ᵥ z = g) :
    (∑ x, ‖z (x + (1, 0)) - z x‖ ^ 2) + (∑ x, ‖z (x + (0, 1)) - z x‖ ^ 2) ≤
      4 * κ * (∑ x, ‖z x‖ ^ 2) + 16 / 3 * q ^ 2 * (∑ x, ‖z x‖ ^ 2) -
        4 / 3 * ∑ x, (star (z x) * g x).re := by
  have hc : ∀ e : Site l, (∀ x, |φ x - φ (x + e)| ≤ q) →
      ∑ x, 2 * Real.cosh (φ x - φ (x + e)) * (star (z x) * z (x + e)).re ≤
        2 * (∑ x, (star (z x) * z (x + e)).re) + 2 * q ^ 2 * ∑ x, ‖z x‖ ^ 2 := by
    intro e he
    have hpt : ∀ x, 2 * Real.cosh (φ x - φ (x + e)) * (star (z x) * z (x + e)).re ≤
        2 * (star (z x) * z (x + e)).re + q ^ 2 * (‖z x‖ ^ 2 + ‖z (x + e)‖ ^ 2) := by
      intro x
      have hp : |(star (z x) * z (x + e)).re| ≤ (‖z x‖ ^ 2 + ‖z (x + e)‖ ^ 2) / 2 := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_star]
        nlinarith [sq_nonneg (‖z x‖ - ‖z (x + e)‖)]
      have h0 : 0 ≤ Real.cosh (φ x - φ (x + e)) - 1 := by
        rw [Real.cosh_eq]
        linarith [Real.add_one_le_exp (φ x - φ (x + e)),
          Real.add_one_le_exp (-(φ x - φ (x + e)))]
      have h3 := mul_le_mul (potForm_cosh (he x) hq) hp (abs_nonneg _) (sq_nonneg q)
      have h4 := mul_le_mul_of_nonneg_left (le_abs_self (star (z x) * z (x + e)).re) h0
      linarith
    refine (Finset.sum_le_sum fun x _ => hpt x).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      potForm_shift (fun x => ‖z x‖ ^ 2) e]
    ring
  have hV : ∑ x, (Z x - E - (ζ x).re) * ‖z x‖ ^ 2 ≤
      ((∑ x, ‖z (x + (1, 0)) - z x‖ ^ 2) + ∑ x, ‖z (x + (0, 1)) - z x‖ ^ 2) / 4 +
        κ * (∑ x, ‖z x‖ ^ 2) - (4 - κ) * (∑ x, ‖z x‖ ^ 2) + κ * ∑ x, ‖z x‖ ^ 2 := by
    have h3 := (le_abs_self _).trans (hZ z)
    rw [potForm_form] at h3
    have h4 : ∑ x, (Z x - E - (ζ x).re) * ‖z x‖ ^ 2 ≤
        ∑ x, (Z x * ‖z x‖ ^ 2 - (4 - κ) * ‖z x‖ ^ 2 + κ * ‖z x‖ ^ 2) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h5 := (abs_le.1 (hζ x)).1
      have h6 := mul_le_mul_of_nonneg_right
        (show Z x - E - (ζ x).re ≤ Z x - (4 - κ) + κ by linarith) (sq_nonneg ‖z x‖)
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h4
    linarith
  rw [potForm_re hg]
  have h5 := hc (1, 0) h1
  have h6 := hc (0, 1) h2
  have h7 := potForm_dir z (1, 0)
  have h8 := potForm_dir z (0, 1)
  linarith

/-- The conjugated pencil of §18.2: with `Im ζ ≥ a`, `a ≤ κ`, and a weight `φ` of slope `q ≤ 1` per
bond, `q√κ ≤ ca`, the pencil conjugated by `e^φ` satisfies `a‖z‖ ≤ C‖g‖`. -/
theorem edgeConj_inverse : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (l : ℕ) [NeZero l] (κ a q E : ℝ), 0 < κ →
    0 < a → a ≤ κ → 0 ≤ q → q ≤ 1 → q * Real.sqrt κ ≤ c * a → 4 - κ ≤ E → E ≤ 4 →
    ∀ Z : Site l → ℝ, PotForm κ Z → ∀ ζ : Site l → ℂ,
    (∀ x, |(ζ x).re| ≤ κ) → (∀ x, a ≤ (ζ x).im) → ∀ φ : Site l → ℝ,
    (∀ x y, |φ x - φ y| ≤ q * torusDist x y) → ∀ z g : Site l → ℂ,
    (diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) * fieldPencil (respHam Z) E 1 ζ *
      diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))) *ᵥ z = g →
      a ^ 2 * ∑ x, ‖z x‖ ^ 2 ≤ C * ∑ x, ‖g x‖ ^ 2 := by
  refine ⟨1 / 32, 8, by norm_num, by norm_num, ?_⟩
  intro l _ κ a q E hκ ha haκ hq0 hq1 hqa hE _ Z hZ ζ hζre hζim φ hφ z g hg
  have hφ1 : ∀ x, |φ x - φ (x + (1, 0))| ≤ q := fun x =>
    (hφ _ _).trans (mul_le_of_le_one_right hq0 (by exact_mod_cast (potForm_step x).1))
  have hφ2 : ∀ x, |φ x - φ (x + (0, 1))| ≤ q := fun x =>
    (hφ _ _).trans (mul_le_of_le_one_right hq0 (by exact_mod_cast (potForm_step x).2))
  have hD := potForm_grad hE hZ hζre hq1 hφ1 hφ2 hg
  have hN : 0 ≤ ∑ x, ‖z x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG : 0 ≤ ∑ x, ‖g x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hre : -(∑ x, (star (z x) * g x).re) ≤
      κ * (∑ x, ‖z x‖ ^ 2) + (∑ x, ‖g x‖ ^ 2) / (4 * κ) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul, norm_star]
    exact potForm_amgm hκ _ _
  have hima : -(∑ x, (star (z x) * g x).im) ≤
      a / 4 * (∑ x, ‖z x‖ ^ 2) + (∑ x, ‖g x‖ ^ 2) / a := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    refine (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_star]
    refine (potForm_amgm (show 0 < a / 4 by positivity) _ _).trans_eq ?_
    rw [show 4 * (a / 4) = a by ring]
  have hS : ∀ e : Site l, (∀ x, |φ x - φ (x + e)| ≤ q) →
      ∑ x, 2 * Real.sinh (φ x - φ (x + e)) * (star (z x) * z (x + e)).im ≤
        a / 8 * (∑ x, ‖z x‖ ^ 2) + 32 * q ^ 2 / a * ∑ x, ‖z (x + e) - z x‖ ^ 2 := by
    intro e he
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hp : |(star (z x) * z (x + e)).im| ≤ ‖z x‖ * ‖z (x + e) - z x‖ := by
      have h0 : (star (z x) * z (x + e)).im = (star (z x) * (z (x + e) - z x)).im := by
        simp only [Complex.star_def, mul_sub, Complex.sub_im, Complex.mul_im, Complex.conj_re,
          Complex.conj_im]
        ring
      rw [h0]
      refine (Complex.abs_im_le_norm _).trans_eq ?_
      rw [norm_mul, norm_star]
    have h1 := potForm_sinh (he x) hq1
    calc 2 * Real.sinh (φ x - φ (x + e)) * (star (z x) * z (x + e)).im
        ≤ |2 * Real.sinh (φ x - φ (x + e)) * (star (z x) * z (x + e)).im| := le_abs_self _
      _ = 2 * |Real.sinh (φ x - φ (x + e))| * |(star (z x) * z (x + e)).im| := by
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ 2 * (2 * q) * (‖z x‖ * ‖z (x + e) - z x‖) := by gcongr
      _ = ‖z x‖ * (4 * q * ‖z (x + e) - z x‖) := by ring
      _ ≤ a / 8 * ‖z x‖ ^ 2 + (4 * q * ‖z (x + e) - z x‖) ^ 2 / (4 * (a / 8)) :=
          potForm_amgm (by positivity) _ _
      _ = a / 8 * ‖z x‖ ^ 2 + 32 * q ^ 2 / a * ‖z (x + e) - z x‖ ^ 2 := by
          field_simp
          ring
  have him := potForm_im hg
  have hζ : a * ∑ x, ‖z x‖ ^ 2 ≤ ∑ x, (ζ x).im * ‖z x‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hζim x) (sq_nonneg _)
  have h5 := hS (1, 0) hφ1
  have h6 := hS (0, 1) hφ2
  generalize ∑ x, ‖z x‖ ^ 2 = N at *
  generalize ∑ x, ‖g x‖ ^ 2 = G at *
  generalize ∑ x, ‖z (x + (1, 0)) - z x‖ ^ 2 = D1 at *
  generalize ∑ x, ‖z (x + (0, 1)) - z x‖ ^ 2 = D2 at *
  have h1 : a ^ 2 * N ≤ 2 * G + 64 * q ^ 2 * (D1 + D2) := by
    have h2 : a / 2 * N ≤ 32 * q ^ 2 / a * (D1 + D2) + G / a := by linarith
    calc a ^ 2 * N = 2 * a * (a / 2 * N) := by ring
      _ ≤ 2 * a * (32 * q ^ 2 / a * (D1 + D2) + G / a) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * G + 64 * q ^ 2 * (D1 + D2) := by
          field_simp
          ring
  have hqκ : q ^ 2 * κ ≤ a ^ 2 / 1024 := by
    have h := pow_le_pow_left₀ (mul_nonneg hq0 (Real.sqrt_nonneg _)) hqa 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hκ.le] at h
    linarith
  have hq2 : q ^ 2 ≤ a / 1024 := by
    refine le_of_mul_le_mul_right ?_ hκ
    have := mul_le_mul_of_nonneg_left haκ ha.le
    nlinarith
  have hq4 : q ^ 2 * q ^ 2 ≤ a ^ 2 / 1048576 := by
    have := mul_le_mul hq2 hq2 (sq_nonneg q) (by positivity)
    linarith
  have hqd : q ^ 2 / κ ≤ 1 / 1024 := by
    rw [div_le_iff₀ hκ]
    linarith
  have hD' : D1 + D2 ≤ 16 / 3 * κ * N + 16 / 3 * q ^ 2 * N + G / (3 * κ) := by
    have : G / (3 * κ) = 4 / 3 * (G / (4 * κ)) := by
      field_simp
    linarith
  have h4 : q ^ 2 * (D1 + D2) ≤ 16 / 3 * (q ^ 2 * κ) * N + 16 / 3 * (q ^ 2 * q ^ 2) * N +
      q ^ 2 / κ * G / 3 := by
    refine (mul_le_mul_of_nonneg_left hD' (sq_nonneg q)).trans_eq ?_
    field_simp
  have h7 := mul_le_mul_of_nonneg_right hqκ hN
  have h8 := mul_le_mul_of_nonneg_right hq4 hN
  have h9 := mul_le_mul_of_nonneg_right hqd hG
  have h10 := mul_nonneg (sq_nonneg a) hN
  linarith

/-- The decay of the resolvent of §18.2 from the conjugated pencil: the pencil is invertible and
`|G(x, y)| ≤ (C/a)e^{−q|x−y|}` for every `q ≤ 1` with `q√κ ≤ ca`. -/
theorem edgeConj_kernel : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (l : ℕ) [NeZero l] (κ a q E : ℝ), 0 < κ →
    0 < a → a ≤ κ → 0 ≤ q → q ≤ 1 → q * Real.sqrt κ ≤ c * a → 4 - κ ≤ E → E ≤ 4 →
    ∀ Z : Site l → ℝ, PotForm κ Z → ∀ ζ : Site l → ℂ,
    (∀ x, |(ζ x).re| ≤ κ) → (∀ x, a ≤ (ζ x).im) →
      IsUnit (fieldPencil (respHam Z) E 1 ζ).det ∧ ∀ x y : Site l,
        ‖(fieldPencil (respHam Z) E 1 ζ)⁻¹ x y‖ ≤ C / a * Real.exp (-(q * torusDist x y)) := by
  obtain ⟨c, C, hc, hC, h⟩ := edgeConj_inverse
  refine ⟨c, C + 1, hc, by linarith, ?_⟩
  intro l _ κ a q E hκ ha haκ hq0 hq1 hqa hE hE' Z hZ ζ hζre hζim
  have hunit : IsUnit (fieldPencil (respHam Z) E 1 ζ).det := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h1 := h l κ a 0 E hκ ha haκ le_rfl zero_le_one (by rw [zero_mul]; positivity) hE hE' Z
      hZ ζ hζre hζim (fun _ => 0) (fun x y => by simp) v 0
      (by simp only [neg_zero, Real.exp_zero, Complex.ofReal_one, diagonal_one, one_mul, mul_one,
        hv])
    have hz : ∑ x : Site l, ‖(0 : Site l → ℂ) x‖ ^ 2 = 0 := by simp
    rw [hz, mul_zero] at h1
    refine hv0 (funext fun x => ?_)
    have h2 : ‖v x‖ ^ 2 ≤ ∑ x, ‖v x‖ ^ 2 :=
      Finset.single_le_sum (f := fun x => ‖v x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    have h3 : a ^ 2 * ‖v x‖ ^ 2 ≤ a ^ 2 * 0 := by
      rw [mul_zero]
      exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg a)).trans h1
    have h4 := le_of_mul_le_mul_left h3 (pow_pos ha 2)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h4 (sq_nonneg _)))
  refine ⟨hunit, fun x y => ?_⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Site l → ℝ, φ = fun w => q * (torusDist w y : ℝ) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Site l → ℂ, z = fun w =>
      ((Real.exp (φ w) : ℝ) : ℂ) * (fieldPencil (respHam Z) E 1 ζ)⁻¹ w y := ⟨_, rfl⟩
  have hφy : φ y = 0 := by simp [hφ, torusDist, cyclicDist]
  have hlip : ∀ u v, |φ u - φ v| ≤ q * torusDist u v := fun u v => by
    simp only [hφ]
    rw [← mul_sub, abs_mul, abs_of_nonneg hq0]
    exact mul_le_mul_of_nonneg_left (potForm_lip y u v) hq0
  have hw : diagonal (fun w => ((Real.exp (-φ w) : ℝ) : ℂ)) *ᵥ z =
      fun w => (fieldPencil (respHam Z) E 1 ζ)⁻¹ w y := funext fun w => by
    rw [mulVec_diagonal, hz]
    simp only
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  have hPw : fieldPencil (respHam Z) E 1 ζ *ᵥ (fun w => (fieldPencil (respHam Z) E 1 ζ)⁻¹ w y) =
      fun w => (1 : Matrix (Site l) (Site l) ℂ) w y := funext fun w => by
    rw [← mul_nonsing_inv _ hunit]
    rfl
  have hg : (diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) * fieldPencil (respHam Z) E 1 ζ *
      diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))) *ᵥ z = Pi.single y 1 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hw, hPw]
    funext w
    rw [mulVec_diagonal]
    by_cases hwy : w = y
    · subst hwy
      simp [hφy]
    · simp [hwy]
  have h1 := h l κ a q E hκ ha haκ hq0 hq1 hqa hE hE' Z hZ ζ hζre hζim φ hlip z _ hg
  have hone : ∑ w : Site l, ‖(Pi.single y 1 : Site l → ℂ) w‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single y (fun w _ hw => by simp [hw]) (by simp)]
    simp
  rw [hone, mul_one] at h1
  have h2 : ‖z x‖ ^ 2 ≤ ∑ w, ‖z w‖ ^ 2 :=
    Finset.single_le_sum (f := fun w => ‖z w‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  have h3 : (a * ‖z x‖) ^ 2 ≤ (C + 1) ^ 2 := by
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg a)).trans (h1.trans ?_)
    nlinarith
  have h4 : a * ‖z x‖ ≤ C + 1 :=
    (pow_le_pow_iff_left₀ (by positivity) (by linarith) two_ne_zero).1 h3
  have h5 : ‖z x‖ = Real.exp (q * torusDist x y) *
      ‖(fieldPencil (respHam Z) E 1 ζ)⁻¹ x y‖ := by
    rw [hz]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hφ]
  rw [h5] at h4
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), le_div_iff₀ ha]
  linarith

end AndersonEdge
