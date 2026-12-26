module

public import AndersonEdge.Form.LocalForm
public import AndersonEdge.Period.Test

/-!
# From a torus to the plane and to another torus

The centered, zero-extended lift of §69.4 [ss:limit:4] in both directions, for both signs of the
bonds: norms on balls and the equation in a ball are kept. No seam occurs, since for the lower edge
all bonds are reversed and the alternating sign removes the reversal on every ball that does not
wrap around the torus.
-/

@[expose] public section

open Matrix

noncomputable section

namespace AndersonEdge

/-- The function on the torus with values `σ(y) ψ(y)` at `a + y`, `y` the representative of least
absolute value and `σ` the alternating sign of the lower edge: the inverse of `torusLift`,
§69.4 [ss:limit:4]. -/
def torusDrop {l : ℕ} (sg : ℝ) (a : Site l) (ψ : Plane → ℂ) (x : Site l) : ℂ :=
  stagger sg ((x.1 - a.1).valMinAbs, (x.2 - a.2).valMinAbs) *
    ψ ((x.1 - a.1).valMinAbs, (x.2 - a.2).valMinAbs)

/-- The restriction of a function on the plane to the ball of radius `r` about the origin. -/
def planeCut (r : ℕ) (ψ : Plane → ℂ) (y : Plane) : ℂ := if planeDist y 0 ≤ r then ψ y else 0

/-- The equation `(K - u) ψ = 0` at all sites at distance less than `r` from the origin, for the
scaled operator `K = h⁻² (B_h - A) - ω / h` on the plane, §69.4 [ss:limit:4]. -/
def LocalEq (h : ℝ) (ω : Plane → ℝ) (u : ℝ) (r : ℕ) (ψ : Plane → ℂ) : Prop :=
  ∀ x, planeDist x 0 < r →
    (shiftedEdge h : ℂ) * ψ x - planeApply (invDisorder h) ω ψ x = ((h ^ 2 * u : ℝ) : ℂ) * ψ x

variable {l : ℕ} [NeZero l]

/-! ### The alternating sign -/

/-- The alternating sign squares to one. -/
private theorem transplant_sq (sg : ℝ) (y : Plane) : stagger sg y * stagger sg y = 1 := by
  unfold stagger; split_ifs <;> norm_num

/-- The alternating sign has modulus one. -/
private theorem transplant_norm (sg : ℝ) (y : Plane) : ‖stagger sg y‖ = 1 := by
  unfold stagger; split_ifs <;> simp

/-- A step of odd length multiplies the alternating sign by the sign of the bonds. -/
private theorem transplant_step {sg : ℝ} (hsg : IsEdgeSign sg) (y e : Plane)
    (he : Odd (e.1 + e.2)) : stagger sg (y + e) = (sg : ℂ) * stagger sg y := by
  rcases hsg with rfl | rfl
  · have h1 : (1 : ℝ) ≠ -1 := by norm_num
    simp [stagger, h1]
  · have h1 : Odd ((y + e).1 + (y + e).2) ↔ ¬ Odd (y.1 + y.2) := by
      rw [Prod.fst_add, Prod.snd_add, add_add_add_comm, Int.odd_add]
      simp [← Int.not_odd_iff_even, he]
    by_cases hy : Odd (y.1 + y.2)
    · rw [stagger, stagger, ite_eq_right (fun h => h1.1 h.2 hy), ite_eq_left ⟨rfl, hy⟩]
      norm_num
    · rw [stagger, stagger, ite_eq_left ⟨rfl, h1.2 hy⟩, ite_eq_right (fun h => hy h.2)]
      norm_num

/-! ### The window of representatives -/

/-- On the window of one period the representative of least absolute value is the point itself. -/
private theorem transplant_rep {y : Plane}
    (h : (-(l : ℤ) < 2 * y.1 ∧ 2 * y.1 ≤ l) ∧ -(l : ℤ) < 2 * y.2 ∧ 2 * y.2 ≤ l) :
    (((y.1 : ZMod l)).valMinAbs, ((y.2 : ZMod l)).valMinAbs) = y :=
  Prod.ext ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩)
    ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩)

/-- The representatives of a site lie in the window. -/
private theorem transplant_window (x a : Site l) :
    (-(l : ℤ) < 2 * (x.1 - a.1).valMinAbs ∧ 2 * (x.1 - a.1).valMinAbs ≤ l) ∧
      -(l : ℤ) < 2 * (x.2 - a.2).valMinAbs ∧ 2 * (x.2 - a.2).valMinAbs ≤ l := by
  have h1 := ZMod.valMinAbs_mem_Ioc (x.1 - a.1)
  have h2 := ZMod.valMinAbs_mem_Ioc (x.2 - a.2)
  rw [Set.mem_Ioc] at h1 h2
  omega

omit [NeZero l] in
/-- The centre moved by the representatives of a site is that site. -/
private theorem transplant_site (x a : Site l) :
    a + ((((x.1 - a.1).valMinAbs : ℤ) : ZMod l), (((x.2 - a.2).valMinAbs : ℤ) : ZMod l)) = x := by
  rw [ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
  exact Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)

/-- The representatives of `a + y`, for `y` in the window, are `y`. -/
private theorem transplant_back (a : Site l) {y : Plane}
    (h : (-(l : ℤ) < 2 * y.1 ∧ 2 * y.1 ≤ l) ∧ -(l : ℤ) < 2 * y.2 ∧ 2 * y.2 ≤ l) :
    (((a + ((y.1 : ZMod l), (y.2 : ZMod l))).1 - a.1).valMinAbs,
      ((a + ((y.1 : ZMod l), (y.2 : ZMod l))).2 - a.2).valMinAbs) = y := by
  rw [Prod.fst_add, Prod.snd_add, add_sub_cancel_left, add_sub_cancel_left]
  exact transplant_rep h

/-- A ball that does not wrap around the torus lies in the window. -/
private theorem transplant_ball {l r : ℕ} (hr : 2 * r + 1 ≤ l) {y : Plane}
    (hy : planeDist y 0 ≤ r) :
    (-(l : ℤ) < 2 * y.1 ∧ 2 * y.1 ≤ l) ∧ -(l : ℤ) < 2 * y.2 ∧ 2 * y.2 ≤ l := by
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at hy
  omega

/-- The distance of the representatives from the origin is the distance on the torus. -/
private theorem transplant_dist (x a : Site l) :
    planeDist ((x.1 - a.1).valMinAbs, (x.2 - a.2).valMinAbs) 0 = torusDist x a := by
  have hc : ∀ b c : ZMod l, cyclicDist b c = (b - c).valMinAbs.natAbs := fun b c => by
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub b c, ZMod.neg_val]
    split_ifs with h <;> simp [h]
  simp only [planeDist, torusDist, hc, Prod.fst_zero, Prod.snd_zero, sub_zero]

/-- The lift at a point of the window. -/
private theorem transplant_lift (sg : ℝ) (a : Site l) (f : Site l → ℂ) {y : Plane}
    (h : (-(l : ℤ) < 2 * y.1 ∧ 2 * y.1 ≤ l) ∧ -(l : ℤ) < 2 * y.2 ∧ 2 * y.2 ≤ l) :
    torusLift sg a f y = stagger sg y * f (a + ((y.1 : ZMod l), (y.2 : ZMod l))) :=
  ite_eq_left h

/-- The lift at the representatives of a site. -/
private theorem transplant_lift_rep (sg : ℝ) (a : Site l) (f : Site l → ℂ) (x : Site l) :
    torusLift sg a f ((x.1 - a.1).valMinAbs, (x.2 - a.2).valMinAbs) =
      stagger sg ((x.1 - a.1).valMinAbs, (x.2 - a.2).valMinAbs) * f x := by
  rw [transplant_lift sg a f (transplant_window x a), transplant_site]

/-! ### The two operators at one site -/

/-- The four neighbours of a site of the torus, with multiplicity. -/
private theorem transplant_hop (f : Site l → ℂ) (x : Site l) :
    (hopping l *ᵥ f) x = f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)) := by
  simp [Matrix.mulVec, dotProduct, hopping, add_mul, Finset.sum_add_distrib, ite_mul]

/-- The scaled matrix at one site. -/
private theorem transplant_scaled (sg h : ℝ) (V : Site l → ℝ) (f : Site l → ℂ) (x : Site l) :
    (scaledK sg h 0 V *ᵥ f) x = (invDisorder h : ℂ) * ((shiftedEdge h : ℂ) * f x -
      (sg : ℂ) * (f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1))) -
      ((h * V x : ℝ) : ℂ) * f x) := by
  simp only [scaledK, torusK, torusH, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_diagonal,
    transplant_hop, smul_eq_mul, mul_zero, sub_zero]
  ring

/-- The square root of `h⁻²`. -/
private theorem transplant_sqrt {h : ℝ} (hh : 0 < h) : Real.sqrt (invDisorder h) = h⁻¹ := by
  rw [invDisorder, Real.sqrt_inv, Real.sqrt_sq hh.le]

/-- At a site inside a ball that does not wrap around the torus, the equation of the lift is the
equation on the torus, §69.4 [ss:limit:4]. -/
private theorem transplant_point {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (a : Site l)
    {r : ℕ} (hr : 2 * r + 1 ≤ l) {V : Site l → ℝ} {ω : Plane → ℝ}
    (hV : ∀ y, planeDist y 0 < r → torusPull a V y = ω y) (u : ℝ) (f : Site l → ℂ) {y : Plane}
    (hy : planeDist y 0 < r) :
    (shiftedEdge h : ℂ) * torusLift sg a f y -
        planeApply (invDisorder h) ω (torusLift sg a f) y =
          ((h ^ 2 * u : ℝ) : ℂ) * torusLift sg a f y ↔
      (scaledK sg h 0 V *ᵥ f) (a + ((y.1 : ZMod l), (y.2 : ZMod l))) =
        (u : ℂ) * f (a + ((y.1 : ZMod l), (y.2 : ZMod l))) := by
  set x : Site l := a + ((y.1 : ZMod l), (y.2 : ZMod l)) with hx
  have h0 : torusLift sg a f y = stagger sg y * f x :=
    transplant_lift sg a f (transplant_ball hr hy.le)
  have hn : ∀ (e : Plane) (t : Site l), Odd (e.1 + e.2) → planeDist (y + e) 0 ≤ r →
      ((e.1 : ZMod l), (e.2 : ZMod l)) = t →
        torusLift sg a f (y + e) = (sg : ℂ) * stagger sg y * f (x + t) := by
    intro e t he hd ht
    have hs : a + ((((y + e).1 : ℤ) : ZMod l), (((y + e).2 : ℤ) : ZMod l)) = x + t := by
      rw [← ht, hx, add_assoc]
      exact congrArg (a + ·) (Prod.ext (Int.cast_add _ _) (Int.cast_add _ _))
    rw [transplant_lift sg a f (transplant_ball hr hd), transplant_step hsg y e he, hs]
  have hd : planeDist (y + (1, 0)) 0 ≤ r ∧ planeDist (y - (1, 0)) 0 ≤ r ∧
      planeDist (y + (0, 1)) 0 ≤ r ∧ planeDist (y - (0, 1)) 0 ≤ r := by
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, add_zero] at hy ⊢
    omega
  have h1 : torusLift sg a f (y + (1, 0)) = (sg : ℂ) * stagger sg y * f (x + (1, 0)) :=
    hn (1, 0) (1, 0) (by decide) hd.1 (Prod.ext Int.cast_one Int.cast_zero)
  have h2 : torusLift sg a f (y - (1, 0)) = (sg : ℂ) * stagger sg y * f (x - (1, 0)) := by
    rw [sub_eq_add_neg y, sub_eq_add_neg x]
    refine hn _ _ (by decide) ?_ (Prod.ext (by simp) (by simp))
    rw [← sub_eq_add_neg]; exact hd.2.1
  have h3 : torusLift sg a f (y + (0, 1)) = (sg : ℂ) * stagger sg y * f (x + (0, 1)) :=
    hn (0, 1) (0, 1) (by decide) hd.2.2.1 (Prod.ext Int.cast_zero Int.cast_one)
  have h4 : torusLift sg a f (y - (0, 1)) = (sg : ℂ) * stagger sg y * f (x - (0, 1)) := by
    rw [sub_eq_add_neg y, sub_eq_add_neg x]
    refine hn _ _ (by decide) ?_ (Prod.ext (by simp) (by simp))
    rw [← sub_eq_add_neg]; exact hd.2.2.2
  have hω : ω y = V x := by
    rw [← hV y hy, hx]
    simp only [torusPull, Prod.add_def]
  have hsg2 : (sg : ℂ) ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have key : (shiftedEdge h : ℂ) * torusLift sg a f y -
      planeApply (invDisorder h) ω (torusLift sg a f) y -
        ((h ^ 2 * u : ℝ) : ℂ) * torusLift sg a f y =
      stagger sg y * (h : ℂ) ^ 2 * ((scaledK sg h 0 V *ᵥ f) x - (u : ℂ) * f x) := by
    rw [transplant_scaled, planeApply, h0, h1, h2, h3, h4, hω, transplant_sqrt hh, invDisorder]
    push_cast
    field_simp
    ring
  have hs : stagger sg y * (h : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul_eq_one (transplant_sq sg y)) (pow_ne_zero 2 hh0)
  rw [← sub_eq_zero, key, mul_eq_zero, sub_eq_zero]
  exact or_iff_right hs

/-! ### The lift and its inverse -/

/-- The lift inverts the restriction for functions supported in a ball that does not wrap around
the torus. -/
theorem torusLift_drop (sg : ℝ) (a : Site l) {r : ℕ} (hr : 2 * r + 1 ≤ l) {ψ : Plane → ℂ}
    (hψ : ∀ y, r < planeDist y 0 → ψ y = 0) : torusLift sg a (torusDrop sg a ψ) = ψ := by
  funext y
  by_cases h : (-(l : ℤ) < 2 * y.1 ∧ 2 * y.1 ≤ l) ∧ -(l : ℤ) < 2 * y.2 ∧ 2 * y.2 ≤ l
  · rw [transplant_lift sg a _ h, torusDrop, transplant_back a h, ← mul_assoc, transplant_sq,
      one_mul]
  · rw [torusLift, ite_eq_right h, hψ y]
    by_contra hc
    exact h (transplant_ball hr (not_lt.1 hc))

/-- The lift is square summable and keeps the mass at every distance from the centre. -/
theorem torusLift_sum (sg : ℝ) (a : Site l) (f : Site l → ℂ) :
    Memℓp (torusLift sg a f) 2 ∧ ∀ G : ℕ → ℝ, ∑' y, G (planeDist y 0) * ‖torusLift sg a f y‖ ^ 2 =
      ∑ x, G (torusDist x a) * ‖f x‖ ^ 2 := by
  set e : Site l → Plane := fun x => ((x.1 - a.1).valMinAbs, (x.2 - a.2).valMinAbs) with he
  have hinj : Function.Injective e := fun x x' hxx => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxx
    exact Prod.ext (sub_left_inj.1 (ZMod.injective_valMinAbs h1))
      (sub_left_inj.1 (ZMod.injective_valMinAbs h2))
  have hsupp : ∀ y, torusLift sg a f y ≠ 0 → y ∈ Set.range e := fun y hy => by
    by_cases h : (-(l : ℤ) < 2 * y.1 ∧ 2 * y.1 ≤ l) ∧ -(l : ℤ) < 2 * y.2 ∧ 2 * y.2 ≤ l
    · exact ⟨a + ((y.1 : ZMod l), (y.2 : ZMod l)), transplant_back a h⟩
    · exact (hy (ite_eq_right h)).elim
  refine ⟨?_, fun G => ?_⟩
  · refine memℓp_gen (summable_of_hasFiniteSupport
      ((Set.finite_range e).subset fun y hy => hsupp y fun h0 => hy ?_))
    simp [h0]
  · rw [← hinj.tsum_eq (f := fun y => G (planeDist y 0) * ‖torusLift sg a f y‖ ^ 2), tsum_fintype]
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp only [he]
      rw [transplant_dist, transplant_lift_rep, norm_mul, transplant_norm, one_mul]
    · intro y hy
      exact hsupp y fun h0 => hy (by simp [h0])

/-! ### The equation -/

/-- The equation in a ball that does not wrap around the torus is the equation of the lift, for
both signs of the bonds: "Hopping agrees in this region", §69.4 [ss:limit:4]. -/
theorem torusLift_eq {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (a : Site l) {r : ℕ}
    (hr : 2 * r + 1 ≤ l) {V : Site l → ℝ} {ω : Plane → ℝ}
    (hV : ∀ y, planeDist y 0 < r → torusPull a V y = ω y) (u : ℝ) (f : Site l → ℂ) :
    (∀ x, torusDist x a < r → (scaledK sg h 0 V *ᵥ f) x = (u : ℂ) * f x) ↔
      LocalEq h ω u r (torusLift sg a f) := by
  constructor
  · intro H y hy
    refine (transplant_point hsg hh a hr hV u f hy).2 (H _ ?_)
    rw [← transplant_dist, transplant_back a (transplant_ball hr hy.le)]
    exact hy
  · intro H x hx
    rw [← transplant_dist] at hx
    have h1 := (transplant_point hsg hh a hr hV u f hx).1 (H _ hx)
    rwa [transplant_site] at h1

/-- The equation inside radius `r` does not see the values beyond `r`. -/
theorem localEq_cut (h : ℝ) (ω : Plane → ℝ) (u : ℝ) (r : ℕ) (ψ : Plane → ℂ) :
    LocalEq h ω u r (planeCut r ψ) ↔ LocalEq h ω u r ψ := by
  refine forall₂_congr fun x hx => ?_
  have hc : ∀ y, planeDist y 0 ≤ r → planeCut r ψ y = ψ y := fun y hy => ite_eq_left hy
  have hd : planeDist (x + (1, 0)) 0 ≤ r ∧ planeDist (x - (1, 0)) 0 ≤ r ∧
      planeDist (x + (0, 1)) 0 ≤ r ∧ planeDist (x - (0, 1)) 0 ≤ r := by
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, add_zero] at hx ⊢
    omega
  have hp : planeApply (invDisorder h) ω (planeCut r ψ) x =
      planeApply (invDisorder h) ω ψ x := by
    rw [planeApply, planeApply, hc _ hd.1, hc _ hd.2.1, hc _ hd.2.2.1, hc _ hd.2.2.2, hc x hx.le]
  rw [hp, hc x hx.le]

/-! ### States -/

/-- The states of `H` with the field `sg V` on the branch of sign `sg` are the unit eigenvectors of
the scaled matrix with the field `V`, in the coordinate `u`, §69.1 [ss:limit:1]. -/
theorem torusState_iff {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (V : Site l → ℝ) (u : ℝ)
    (f : Site l → ℂ) : TorusState (invDisorder h) (sg • V) (branchEnergy sg h u) f ↔
      scaledK sg h 0 V *ᵥ f = (u : ℂ) • f ∧ ∑ x, ‖f x‖ ^ 2 = 1 := by
  refine and_congr_left' ?_
  rw [funext_iff, funext_iff]
  refine forall_congr' fun x => ?_
  have hsg2 : (sg : ℂ) ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hsg0 : (sg : ℂ) ≠ 0 := fun h0 => by simp [h0] at hsg2
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have key : (hamiltonian (invDisorder h) (sg • V) *ᵥ f) x -
      (((branchEnergy sg h u : ℝ) : ℂ) • f) x =
      -(sg : ℂ) * (h : ℂ) ^ 2 * ((scaledK sg h 0 V *ᵥ f) x - ((u : ℂ) • f) x) := by
    rw [transplant_scaled, hamiltonian, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
      transplant_hop, transplant_sqrt hh, invDisorder, branchEnergy]
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    linear_combination
      (-(f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)))) * hsg2
  rw [← sub_eq_zero, key, mul_eq_zero, sub_eq_zero]
  exact or_iff_right (mul_ne_zero (neg_ne_zero.2 hsg0) (pow_ne_zero 2 hh0))

end AndersonEdge
