module

public import AndersonEdge.Across.Cutoff
public import AndersonEdge.Across.Events
public import AndersonEdge.Action.Lattice
public import AndersonEdge.Plane.States

/-!
# The mass on a small square

(68.7) [disp:lower:6]: a function that solves the eigenvalue equation on the box of a good host has
little mass on the unit square about the centre. The field on the host is the field of the plane
read periodically, and the constant on the square of scaled radius `14` may be changed first.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The field on the host square of side `n` about the origin, read from a field of the plane,
§68.4 [ss:lower:4]. -/
def hostField (n : ℕ) (ω : Plane → ℝ) (z : Site n) : ℝ := ω (states_rep z)

/-- The field with the common variable of the set `D`, in units of its standard deviation, moved by
`s`, as in (5.12) [pt:marked-density]. -/
def shiftMid {n : ℕ} (D : Finset (Site n)) (s : ℝ) (U : Site n → ℝ) (y : Site n) : ℝ :=
  U y + if y ∈ D then s / √(D.card : ℝ) else 0

/-- The square `D` of scaled radius `14` about the centre of the host, §68.4 [ss:lower:4]. -/
def midBall (lam : ℝ) (n : ℕ) [NeZero n] : Finset (Site n) := tball 0 ⌊14 / lam⌋₊

/-- The radius in sites of the unit square `X`, §68.4 [ss:lower:4]. -/
def unitRadius (lam : ℝ) : ℕ := ⌊1 / (2 * lam)⌋₊

/-! ### Distances and representatives about the centre -/

section Centre

variable {n : ℕ} [NeZero n]

/-- The periodic distance to the origin is the modulus of the least representative. -/
private theorem square_cyclic_zero (a : ZMod n) : cyclicDist a 0 = a.valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, sub_zero, zero_sub, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The representative of a site has the same distance to the origin. -/
private theorem square_dist_rep (x : Site n) : planeDist (states_rep x) 0 = torusDist x 0 := by
  simp only [planeDist, torusDist, states_rep, Prod.fst_zero, Prod.snd_zero, sub_zero,
    square_cyclic_zero]

/-- The triangle inequality for the distance to the origin, through the site `y`. -/
private theorem square_dist_tri (x y : Site n) :
    torusDist x 0 ≤ torusDist x y + torusDist y 0 := by
  have h : ∀ a b : ZMod n, cyclicDist a 0 ≤ cyclicDist a b + cyclicDist b 0 := by
    intro a b
    have e : cyclicDist a b = cyclicDist (a - b) 0 := by
      simp only [cyclicDist, sub_zero, zero_sub, neg_sub]
    have h1 := ZMod.natAbs_valMinAbs_add_le (a - b) b
    rw [sub_add_cancel] at h1
    rw [e]
    simp only [square_cyclic_zero]
    exact h1.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1
  have h2 := h x.2 y.2
  simp only [torusDist, Prod.fst_zero, Prod.snd_zero]
  omega

/-- Two sites joined by the hopping of (2.2) [eq:model] are at distance at most one, in both
orders. -/
private theorem square_step_dist {x y : Site n} (h : hopping n x y ≠ 0) :
    torusDist x y ≤ 1 ∧ torusDist y x ≤ 1 := by
  have hy : y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1) := by
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨c1, c2, c3, c4⟩ := hc
    exact h (by simp [hopping, c1, c2, c3, c4])
  have h1 : (1 : ZMod n).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have h2 : torusDist x y ≤ 1 := by
    have p : ∀ a : ZMod n, cyclicDist a (a + 1) ≤ 1 := fun a =>
      (min_le_right _ _).trans (by rwa [add_sub_cancel_left])
    have m : ∀ a : ZMod n, cyclicDist a (a - 1) ≤ 1 := fun a =>
      (min_le_left _ _).trans (by rwa [sub_sub_cancel])
    have z : ∀ a : ZMod n, cyclicDist a a ≤ 1 := fun a => by simp [cyclicDist]
    rcases hy with rfl | rfl | rfl | rfl <;> refine max_le ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero,
        p, m, z]
  have h3 : torusDist y x = torusDist x y := by
    simp only [torusDist, cyclicDist, min_comm]
  exact ⟨h2, h3 ▸ h2⟩

/-- A step that stays within half of the side is a step of the least representative. -/
private theorem square_rep_step (a : ZMod n) (d : ℤ) (h : 2 * (a.valMinAbs + d).natAbs < n) :
    (a + (d : ZMod n)).valMinAbs = a.valMinAbs + d := by
  refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, by constructor <;> omega⟩
  rw [Int.cast_add, ZMod.coe_valMinAbs]

/-- Near the centre the representatives of the four neighbours are the neighbours of the
representative. -/
private theorem square_rep_nbr (x : Site n) (hx : 2 * (torusDist x 0 + 1) < n) :
    states_rep (x + (1, 0)) = states_rep x + (1, 0) ∧
      states_rep (x - (1, 0)) = states_rep x - (1, 0) ∧
      states_rep (x + (0, 1)) = states_rep x + (0, 1) ∧
      states_rep (x - (0, 1)) = states_rep x - (0, 1) := by
  have h1 : x.1.valMinAbs.natAbs ≤ torusDist x 0 := by
    rw [← square_cyclic_zero]
    exact le_max_left _ _
  have h2 : x.2.valMinAbs.natAbs ≤ torusDist x 0 := by
    rw [← square_cyclic_zero]
    exact le_max_right _ _
  have key : ∀ a : ZMod n, a.valMinAbs.natAbs ≤ torusDist x 0 →
      (a + 1).valMinAbs = a.valMinAbs + 1 ∧ (a - 1).valMinAbs = a.valMinAbs - 1 := by
    intro a ha
    have p := square_rep_step a 1 (by omega)
    have m := square_rep_step a (-1) (by omega)
    rw [Int.cast_one] at p
    rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg, ← sub_eq_add_neg] at m
    exact ⟨p, m⟩
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
    simp only [states_rep, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero,
      sub_zero, (key _ h1).1, (key _ h1).2, (key _ h2).1, (key _ h2).2]

/-- Membership in the box of radius `r` of the plane. -/
private theorem square_mem_cbox {r : ℕ} {y : Plane} : y ∈ cbox r ↔ planeDist y 0 ≤ r := by
  simp only [cbox, square, Finset.mem_product, Finset.mem_Ico, planeDist, Prod.fst_zero,
    Prod.snd_zero, sub_zero, max_le_iff]
  omega

/-- The box of radius `r` of the plane is the ball of radius `r` of the torus if `2r < n`. -/
private theorem square_sum_cbox {r : ℕ} (hr : 2 * r < n) (F : Plane → ℝ) :
    ∑ y ∈ cbox r, F y = ∑ x ∈ tball (0 : Site n) r, F (states_rep x) := by
  have hball : ∀ x : Site n, x ∈ tball (0 : Site n) r ↔ planeDist (states_rep x) 0 ≤ r := by
    intro x
    simp only [tball, Finset.mem_filter, Finset.mem_univ, true_and, square_dist_rep]
  have hrep : ∀ y ∈ cbox r, states_rep (((y.1 : ZMod n), (y.2 : ZMod n)) : Site n) = y := by
    intro y hy
    have h := square_mem_cbox.1 hy
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff] at h
    exact Prod.ext ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩)
      ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩)
  refine Finset.sum_nbij' (fun y => (((y.1 : ZMod n), (y.2 : ZMod n)) : Site n)) states_rep
    (fun y hy => ?_) (fun x hx => ?_) (fun y hy => hrep y hy) (fun x _ => ?_) fun y hy => ?_
  · rw [hball, hrep y hy]
    exact square_mem_cbox.1 hy
  · exact square_mem_cbox.2 ((hball x).1 hx)
  · exact Prod.ext (ZMod.coe_valMinAbs _) (ZMod.coe_valMinAbs _)
  · rw [hrep y hy]

/-- The number of sites of the ball of radius `r` if `2r < n`. -/
private theorem square_card_ball {r : ℕ} (hr : 2 * r < n) :
    ((tball (0 : Site n) r).card : ℝ) = (2 * (r : ℝ) + 1) ^ 2 := by
  have h := square_sum_cbox hr fun _ => 1
  have h2 : (cbox r).card = (2 * r + 1) ^ 2 := by
    simp only [cbox, square, Finset.card_product, Int.card_Ico]
    rw [show (-(r : ℤ) + ((2 * r + 1 : ℕ) : ℤ) - -(r : ℤ)).toNat = 2 * r + 1 by omega]
    ring
  rw [Finset.sum_const, Finset.sum_const, h2, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    mul_one] at h
  rw [← h]
  push_cast
  ring

/-! ### The rows of `K` near the centre -/

/-- The row of the hopping is the sum over the four steps. -/
private theorem square_four_sum (g : Site n → ℂ) (x : Site n) :
    ∑ y, hopping n x y * g y =
      g (x + (1, 0)) + g (x - (1, 0)) + g (x + (0, 1)) + g (x - (0, 1)) := by
  simp only [hopping, of_apply, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The rows of `K` near the centre for the solution multiplied by the signs `sg^{y₁+y₂}`, which
turn the hopping of sign `sg` into the hopping of sign one, §68.4 [ss:lower:4]. -/
private theorem square_row {sg lam u v : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam)
    (ω : Plane → ℝ) (ψ : Plane → ℂ) (V : Site n → ℝ) (x : Site n)
    (hx : 2 * (torusDist x 0 + 1) < n)
    (heq : planeApply (invDisorder lam) (fun z => sg * ω z) ψ (states_rep x) =
      ((branchEnergy sg lam u : ℝ) : ℂ) * ψ (states_rep x)) :
    (scaledK 1 lam v V *ᵥ fun z : Site n =>
        (sg : ℂ) ^ ((states_rep z).1 + (states_rep z).2) * ψ (states_rep z)) x =
      ((u - v + (ω (states_rep x) - V x) / lam : ℝ) : ℂ) *
        ((sg : ℂ) ^ ((states_rep x).1 + (states_rep x).2) * ψ (states_rep x)) := by
  set f : Site n → ℂ := fun z =>
    (sg : ℂ) ^ ((states_rep z).1 + (states_rep z).2) * ψ (states_rep z) with hf
  obtain ⟨r1, r2, r3, r4⟩ := square_rep_nbr x hx
  set p := states_rep x with hp
  have hsC : (sg : ℂ) * sg = 1 := by
    have hs : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
    exact_mod_cast hs
  have hs0 : (sg : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hsC
  have hsi : (sg : ℂ)⁻¹ = sg := inv_eq_of_mul_eq_one_right hsC
  have hup : ∀ k : ℤ, (sg : ℂ) ^ (k + 1) = sg ^ k * sg := fun k => zpow_add_one₀ hs0 k
  have hdown : ∀ k : ℤ, (sg : ℂ) ^ (k - 1) = sg ^ k * sg := fun k => by
    rw [zpow_sub_one₀ hs0, hsi]
  have e1 : (sg : ℂ) ^ ((p + (1, 0)).1 + (p + (1, 0)).2) = sg ^ (p.1 + p.2) * sg := by
    rw [← hup, Prod.fst_add, Prod.snd_add, add_zero, add_right_comm]
  have e2 : (sg : ℂ) ^ ((p - (1, 0)).1 + (p - (1, 0)).2) = sg ^ (p.1 + p.2) * sg := by
    rw [← hdown, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_add_eq_add_sub]
  have e3 : (sg : ℂ) ^ ((p + (0, 1)).1 + (p + (0, 1)).2) = sg ^ (p.1 + p.2) * sg := by
    rw [← hup, Prod.fst_add, Prod.snd_add, add_zero, add_assoc]
  have e4 : (sg : ℂ) ^ ((p - (0, 1)).1 + (p - (0, 1)).2) = sg ^ (p.1 + p.2) * sg := by
    rw [← hdown, Prod.fst_sub, Prod.snd_sub, sub_zero, add_sub_assoc]
  have hsum : ∑ y, hopping n x y * f y = (sg : ℂ) ^ (p.1 + p.2) * sg *
      (ψ (p + (1, 0)) + ψ (p - (1, 0)) + ψ (p + (0, 1)) + ψ (p - (0, 1))) := by
    rw [square_four_sum]
    simp only [hf, r1, r2, r3, r4, e1, e2, e3, e4]
    ring
  have hN : ψ (p + (1, 0)) + ψ (p - (1, 0)) + ψ (p + (0, 1)) + ψ (p - (0, 1)) =
      (sg : ℂ) * ((shiftedEdge lam - lam ^ 2 * u - lam * ω p : ℝ) : ℂ) * ψ p := by
    have hroot : √(invDisorder lam) = lam⁻¹ := by
      rw [invDisorder, Real.sqrt_inv, Real.sqrt_sq hlam.le]
    have h := heq
    rw [planeApply, hroot, branchEnergy, div_inv_eq_mul] at h
    push_cast at h ⊢
    linear_combination h
  have hfx : f x = (sg : ℂ) ^ (p.1 + p.2) * ψ p := rfl
  have h5 : (hopping n *ᵥ f) x = ∑ y, hopping n x y * f y := rfl
  have key : (sg : ℂ) ^ (p.1 + p.2) * sg *
      (sg * ((shiftedEdge lam - lam ^ 2 * u - lam * ω p : ℝ) : ℂ) * ψ p) =
      ((shiftedEdge lam - lam ^ 2 * u - lam * ω p : ℝ) : ℂ) * ((sg : ℂ) ^ (p.1 + p.2) * ψ p) := by
    linear_combination
      (sg : ℂ) ^ (p.1 + p.2) * ((shiftedEdge lam - lam ^ 2 * u - lam * ω p : ℝ) : ℂ) * ψ p * hsC
  simp only [scaledK, torusK, torusH, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    smul_eq_mul, Complex.ofReal_one, one_smul]
  rw [h5, hsum, hN, key, hfx, invDisorder]
  have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  push_cast
  field_simp
  ring

end Centre

/-- **(68.7) [disp:lower:6].** The function `ψ` solves the eigenvalue equation at the parameter `u`
on the box of the host of side `n`, with mass at most one there; the parameter differs from the test
parameter `v` by at most `e^{-1.1T}`, and the field is good after a change of the common variable of
`D` by at most `δ = e^{-2T}`. Both signs of the hopping are allowed. -/
theorem small_square : ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T lam v u sg s : ℝ, T₀ ≤ T → 0 < lam →
    lam ≤ 1 / 20 → IsEdgeSign sg → |u - v| ≤ Real.exp (-(1.1 * T)) → |s| ≤ Real.exp (-(2 * T)) →
    ∀ (n : ℕ) [NeZero n], Real.exp (4 * T) ≤ lam * n → ∀ (ω : Plane → ℝ) (ψ : Plane → ℂ),
    (∀ y, 2 * planeDist y 0 < n → planeApply (invDisorder lam) (fun x => sg * ω x) ψ y =
      ((branchEnergy sg lam u : ℝ) : ℂ) * ψ y) →
    (∀ F : Finset Plane, (∀ y ∈ F, 2 * planeDist y 0 < n) → ∑ y ∈ F, ‖ψ y‖ ^ 2 ≤ 1) →
    FineGood lam v T (shiftMid (midBall lam n) s (hostField n ω)) →
      ∑ y ∈ cbox (unitRadius lam), ‖ψ y‖ ^ 2 ≤ Real.exp (-(0.8 * T)) := by
  obtain ⟨C, hC, hcut⟩ := cutoff_comm_le
  refine ⟨max 40 (24 * C), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro T lam v u sg s hT hlam hlam20 hsg huv hs n _ hn ω ψ heq hmass hgood
  have hT40 : 40 ≤ T := (le_max_left _ _).trans hT
  have hTC : 24 * C ≤ T := (le_max_right _ _).trans hT
  -- the sizes of the host and of the radii
  have hln : 161 ≤ lam * n := by
    have := Real.add_one_le_exp (4 * T)
    linarith
  have hnR : (100 : ℝ) ≤ n := by
    have h1 : lam * n ≤ 1 / 20 * n := by gcongr
    linarith
  have hnN : 100 ≤ n := by exact_mod_cast hnR
  set r0 := unitRadius lam with hr0
  set r1 := ⌈1 / lam⌉₊ with hr1
  set r2 := ⌊14 / lam⌋₊ with hr2
  have hr0l : lam * r0 ≤ 1 / 2 := by
    have h1 : (r0 : ℝ) ≤ 1 / (2 * lam) := Nat.floor_le (by positivity)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hr08 : (r0 : ℝ) ≤ n / 8 := by
    refine le_of_mul_le_mul_left ?_ hlam
    linarith
  have hr1n : (r1 : ℝ) + 2 ≤ n / 40 := by
    have h1 : (r1 : ℝ) < 1 / lam + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : lam * r1 < lam * (1 / lam + 1) := mul_lt_mul_of_pos_left h1 hlam
    rw [mul_add, mul_one_div_cancel hlam.ne', mul_one] at h2
    refine le_of_mul_le_mul_left ?_ hlam
    linarith
  have hr2n : 2 * r2 < n := by
    have h1 : (r2 : ℝ) ≤ 14 / lam := Nat.floor_le (by positivity)
    rw [le_div_iff₀ hlam] at h1
    have h2 : (2 * r2 : ℝ) < n := by
      refine lt_of_mul_lt_mul_left ?_ hlam.le
      linarith
    exact_mod_cast h2
  have hr0n : 2 * r0 < n := by
    have h1 : (2 * r0 : ℝ) < n := by linarith
    exact_mod_cast h1
  have hD1 : 1 ≤ lam * √((midBall lam n).card : ℝ) := by
    have h1 : ((midBall lam n).card : ℝ) = (2 * (r2 : ℝ) + 1) ^ 2 := square_card_ball hr2n
    rw [h1, Real.sqrt_sq (by positivity)]
    have h2 : 14 / lam < r2 + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hlam] at h2
    have h3 : (0 : ℝ) ≤ lam * r2 := by positivity
    linarith
  -- the two events and their constants
  set V := shiftMid (midBall lam n) s (hostField n ω) with hVdef
  obtain ⟨hSB, hWG⟩ := hgood
  set ζ := Real.exp (-T) with hζ
  set B := Real.exp (0.53 * T) with hB
  set W := Real.exp (0.01 * T) with hW
  have hζ0 : 0 < ζ := Real.exp_pos _
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  have hB1 : 1 ≤ B := Real.one_le_exp (by linarith)
  have hW1 : 1 ≤ W := Real.one_le_exp (by linarith)
  have hζB : ζ * B = Real.exp (-(0.47 * T)) := by
    rw [hζ, hB, ← Real.exp_add]
    ring_nf
  have hζ3 : 3 * ζ ≤ 1 := by
    have h1 : ζ * Real.exp T = 1 := by rw [hζ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 := Real.add_one_le_exp T
    have h3 : ζ * 3 ≤ ζ * Real.exp T := mul_le_mul_of_nonneg_left (by linarith) hζ0.le
    linarith
  -- the solution on the torus, its restriction to the unit square, and the adjoint vector
  set f : Site n → ℂ := fun z =>
    (sg : ℂ) ^ ((states_rep z).1 + (states_rep z).2) * ψ (states_rep z) with hf
  have hfn : ∀ x, ‖f x‖ = ‖ψ (states_rep x)‖ := by
    intro x
    have h1 : ‖(sg : ℂ)‖ = 1 := by rcases hsg with rfl | rfl <;> simp
    simp only [hf, norm_mul, norm_zpow, h1, _root_.one_zpow, one_mul]
  set X := tball (0 : Site n) r0 with hX
  set P := tball (0 : Site n) (2 * n / 5) with hP
  set w : Site n → ℂ := fun x => if x ∈ X then f x else 0 with hw
  set K := scaledK 1 lam v V with hK
  have hKH : K.IsHermitian := torusK_isHermitian _ _ _ _ _
  set A := K - ((ζ : ℂ) * Complex.I) • (1 : Matrix (Site n) (Site n) ℂ) with hA
  set A' := K + ((ζ : ℂ) * Complex.I) • (1 : Matrix (Site n) (Site n) ℂ) with hA'
  have hAH : Aᴴ = A' := by
    rw [hA, hA', conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hKH.eq, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_smul,
      sub_neg_eq_add]
  have hAu : IsUnit A.det := (squareBound_iff hζ0 hB0 V).1
  have hAu' : IsUnit A'.det := by
    rw [← hAH, det_conjTranspose]
    exact hAu.star
  set g := A'⁻¹ *ᵥ w with hg
  have hA'g : A' *ᵥ g = w := by rw [hg, mulVec_mulVec, mul_nonsing_inv _ hAu', one_mulVec]
  clear_value g
  set h := A⁻¹ *ᵥ g with hh
  have hAh : A *ᵥ h = g := by rw [hh, mulVec_mulVec, mul_nonsing_inv _ hAu, one_mulVec]
  clear_value h
  have hAapp : ∀ (z : Site n → ℂ) x, (A *ᵥ z) x = (K *ᵥ z) x - (ζ * Complex.I) * z x := by
    intro z x
    rw [hA, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hA'app : ∀ (z : Site n → ℂ) x, (A' *ᵥ z) x = (K *ᵥ z) x + (ζ * Complex.I) * z x := by
    intro z x
    rw [hA', add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hadj : ∀ z : Site n → ℂ, star g ⬝ᵥ (A *ᵥ z) = star w ⬝ᵥ z := by
    intro z
    rw [dotProduct_mulVec, ← hA'g, star_mulVec, ← hAH, conjTranspose_conjTranspose]
  -- the norms of `w` and of `g`
  set a := √(∑ x, ‖w x‖ ^ 2) with ha
  set G := √(∑ x, ‖g x‖ ^ 2) with hG
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = ∑ x, ‖w x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hG2 : G ^ 2 = ∑ x, ‖g x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hwX : ∑ x, ‖w x‖ ^ 2 = ∑ x ∈ X, ‖f x‖ ^ 2 := by
    simp only [hw, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, zero_pow two_ne_zero,
      Finset.sum_ite_mem, Finset.univ_inter]
  have hGB : G ≤ B * a := by
    have h1 : G ^ 2 = (star w ⬝ᵥ h).re := by
      rw [← hadj h, hAh, hG2, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have h2 : (star w ⬝ᵥ h).re ≤ ∑ x ∈ X, ‖w x‖ * ‖h x‖ := by
      have e : (star w ⬝ᵥ h).re = ∑ x ∈ X, (star (w x) * h x).re := by
        rw [dotProduct, Complex.re_sum]
        refine (Finset.sum_subset (Finset.subset_univ X) fun x _ hx => ?_).symm
        have e0 : w x = 0 := ite_eq_right hx
        rw [Pi.star_apply, e0, star_zero, zero_mul, Complex.zero_re]
      rw [e]
      refine Finset.sum_le_sum fun x _ => (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_star]
    have h3 : √(∑ x ∈ X, ‖w x‖ ^ 2) ≤ a :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => by positivity)
    have h4 : √(∑ x ∈ X, ‖h x‖ ^ 2) ≤ B * G := by
      refine Real.sqrt_le_iff.2 ⟨mul_nonneg hB0 hG0, ?_⟩
      have h5 := hSB 0 r0 (by linarith) h
      have h6 : ∑ x, ‖(K *ᵥ h) x - (ζ * Complex.I) * h x‖ ^ 2 = G ^ 2 := by
        rw [hG2]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hAapp, hAh]
      rw [h6, ← mul_pow] at h5
      exact h5
    have h7 : G ^ 2 ≤ a * (B * G) := by
      rw [h1]
      refine h2.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
      exact mul_le_mul h3 h4 (Real.sqrt_nonneg _) ha0
    rcases eq_or_lt_of_le hG0 with h8 | h8
    · rw [← h8]
      exact mul_nonneg hB0 ha0
    · refine le_of_mul_le_mul_right ?_ h8
      linarith
  have hKg : √(∑ x, ‖(K *ᵥ g) x‖ ^ 2) ≤ 2 * a := by
    have h1 : ∀ x, (K *ᵥ g) x = w x - (ζ * Complex.I) * g x := by
      intro x
      have h := congrFun hA'g x
      rw [hA'app] at h
      linear_combination h
    have h2 : ∑ x, ‖(K *ᵥ g) x‖ ^ 2 ≤ 2 * a ^ 2 + 2 * (ζ * G) ^ 2 := by
      rw [ha2, mul_pow, hG2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [h1]
      have h3 := norm_sub_le (w x) ((ζ * Complex.I) * g x)
      have h4 : ‖(ζ : ℂ) * Complex.I * g x‖ = ζ * ‖g x‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hζ0.le]
      rw [h4] at h3
      have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      nlinarith [sq_nonneg (‖w x‖ - ζ * ‖g x‖)]
    refine Real.sqrt_le_iff.2 ⟨by linarith, h2.trans ?_⟩
    have h6 : ζ * G ≤ a := by
      have h7 : ζ * G ≤ ζ * (B * a) := mul_le_mul_of_nonneg_left hGB hζ0.le
      have h8 : ζ * B ≤ 1 := by
        rw [hζB]
        exact Real.exp_le_one_iff.2 (by linarith)
      have h9 := mul_le_mul_of_nonneg_right h8 ha0
      linarith
    have h10 : (ζ * G) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (mul_nonneg hζ0.le hG0) h6 2
    linarith
  -- the rows of `K` on the solution
  have hP5 : ∀ x ∈ P, 5 * torusDist x 0 ≤ 2 * n := by
    intro x hx
    have h1 : torusDist x 0 ≤ 2 * n / 5 := (Finset.mem_filter.1 hx).2
    omega
  set c : Site n → ℝ := fun x => u - v -
    (if x ∈ midBall lam n then s / √((midBall lam n).card : ℝ) else 0) / lam with hc
  have hrow : ∀ x ∈ P, (K *ᵥ f) x = (c x : ℂ) * f x := by
    intro x hx
    have h5 := hP5 x hx
    have hx2 : 2 * (torusDist x 0 + 1) < n := by omega
    have hbox : 2 * planeDist (states_rep x) 0 < n := by
      rw [square_dist_rep]
      omega
    have e : u - v + (ω (states_rep x) - V x) / lam = c x := by
      simp only [hc, hVdef, shiftMid, hostField]
      ring
    have h6 := square_row (v := v) hsg hlam ω ψ V x hx2 (heq _ hbox)
    rw [e] at h6
    exact h6
  have hcb : ∀ x, |c x| ≤ 2 * ζ := by
    intro x
    have h1 : |u - v| ≤ ζ := huv.trans (Real.exp_le_exp.2 (by linarith))
    have h2 : |s| ≤ ζ := hs.trans (Real.exp_le_exp.2 (by linarith))
    have h3 : |(if x ∈ midBall lam n then s / √((midBall lam n).card : ℝ) else 0) / lam| ≤
        |s| := by
      split_ifs
      · have h4 : 0 < √((midBall lam n).card : ℝ) :=
          pos_of_mul_pos_right (lt_of_lt_of_le one_pos hD1) hlam.le
        rw [abs_div, abs_div, abs_of_pos h4, abs_of_pos hlam, div_div]
        exact div_le_self (abs_nonneg _) (by rwa [mul_comm])
      · rw [zero_div, abs_zero]
        exact abs_nonneg _
    have h5 := abs_sub (u - v)
      ((if x ∈ midBall lam n then s / √((midBall lam n).card : ℝ) else 0) / lam)
    simp only [hc]
    linarith
  -- the masses on the set `P`
  have h2n : 2 * (2 * n / 5) < n := by omega
  have hfP : ∑ x ∈ P, ‖f x‖ ^ 2 ≤ 1 := by
    have h1 := square_sum_cbox h2n fun y => ‖ψ y‖ ^ 2
    simp only [hfn]
    rw [hP, ← h1]
    refine hmass _ fun y hy => ?_
    have h2 := square_mem_cbox.1 hy
    omega
  have hvf : vecOn f P ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow]; exact hfP⟩
  have hvKf : vecOn (K *ᵥ f) P ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    rw [one_pow]
    refine le_trans (Finset.sum_le_sum fun x hx => ?_) hfP
    rw [hrow x hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) ((hcb x).trans (by linarith))) 2
  -- the cutoff
  set χ : Site n → ℝ := fun x =>
    max 0 (min 1 ((3 * (n : ℝ) / 8 - torusDist x 0) / (n / 4))) with hχ
  have hn4 : (0 : ℝ) < n / 4 := by linarith
  have hχ01 : ∀ x, |χ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hχzero : ∀ x, 3 * (n : ℝ) / 8 ≤ torusDist x 0 → χ x = 0 := fun x hx =>
    max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hn4.le))
  have hχone : ∀ x ∈ X, χ x = 1 := by
    intro x hx
    have h1 : torusDist x 0 ≤ r0 := (Finset.mem_filter.1 hx).2
    have h2 : (torusDist x 0 : ℝ) ≤ n / 8 := le_trans (by exact_mod_cast h1) hr08
    have h3 : 1 ≤ (3 * (n : ℝ) / 8 - torusDist x 0) / (n / 4) := by
      rw [one_le_div hn4]
      linarith
    simp only [hχ, min_eq_left h3, max_eq_right zero_le_one]
  have hχP : ∀ x, χ x ≠ 0 → x ∈ P := by
    intro x hx
    have h1 : (torusDist x 0 : ℝ) < 3 * n / 8 := lt_of_not_ge fun h => hx (hχzero x h)
    have h2 : (8 * torusDist x 0 : ℝ) < 3 * n := by linarith
    have h3 : 8 * torusDist x 0 < 3 * n := by exact_mod_cast h2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
  have hdist : ∀ x y : Site n, hopping n x y ≠ 0 →
      (torusDist x 0 : ℝ) ≤ torusDist y 0 + 1 ∧ (torusDist y 0 : ℝ) ≤ torusDist x 0 + 1 := by
    intro x y hxy
    obtain ⟨h1, h2⟩ := square_step_dist hxy
    have h3 := square_dist_tri x y
    have h4 := square_dist_tri y x
    have h5 : torusDist x 0 ≤ torusDist y 0 + 1 := by omega
    have h6 : torusDist y 0 ≤ torusDist x 0 + 1 := by omega
    exact ⟨by exact_mod_cast h5, by exact_mod_cast h6⟩
  have hχstep : ∀ x y, hopping n x y ≠ 0 → |χ x - χ y| ≤ 4 / (lam * n) * lam := by
    intro x y hxy
    obtain ⟨h1, h2⟩ := hdist x y hxy
    have h3 : |χ x - χ y| ≤ |(3 * (n : ℝ) / 8 - torusDist x 0) / (n / 4) -
        (3 * (n : ℝ) / 8 - torusDist y 0) / (n / 4)| := by
      simp only [hχ, max_comm (0 : ℝ), min_comm (1 : ℝ)]
      refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
      rw [sub_self, abs_zero]
      exact max_le le_rfl (abs_nonneg _)
    refine h3.trans ?_
    have e : 4 / (lam * n) * lam = 1 / ((n : ℝ) / 4) := by
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
    rw [e, ← sub_div, abs_div, abs_of_pos hn4]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hn4.le <;> linarith
  -- the patches of the edges on which the cutoff varies
  have hr1W : r1 ≤ ⌊20 / lam⌋₊ := by
    refine Nat.le_floor ?_
    have h1 : (r1 : ℝ) < 1 / lam + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ 19 / lam := by
      rw [one_le_div hlam]
      linarith
    have e : 20 / lam = 1 / lam + 19 / lam := by ring
    linarith
  have hpatch : ∀ x y, hopping n x y ≠ 0 → χ x ≠ χ y → tball x r1 ⊆ P ∧
      FormGE (torusK 1 lam (invDisorder lam) (shiftedEdge lam - lam ^ 2 * v) V) W
        (tball x r1) := by
    intro x y hxy hne
    have h1 : (torusDist x 0 : ℝ) < 3 * n / 8 + 1 := by
      by_contra h
      push Not at h
      have h3 := (hdist x y hxy).1
      exact hne (by rw [hχzero x (by linarith), hχzero y (by linarith)])
    refine ⟨fun z hz => ?_, (hWG x).mono le_rfl fun z hz => ?_⟩
    · have h2 : torusDist z x ≤ r1 := (Finset.mem_filter.1 hz).2
      have h3 := square_dist_tri z x
      have h4 : torusDist z 0 ≤ r1 + torusDist x 0 := by omega
      have h4' : (torusDist z 0 : ℝ) ≤ r1 + torusDist x 0 := by exact_mod_cast h4
      have h5 : (5 * torusDist z 0 : ℝ) < 2 * n := by linarith
      have h6 : 5 * torusDist z 0 < 2 * n := by exact_mod_cast h5
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    · have h2 : torusDist z x ≤ r1 := (Finset.mem_filter.1 hz).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.trans hr1W⟩
  -- the cutoff lemma
  have hb0 : 0 ≤ 4 / (lam * n) := by positivity
  have hl : 4 * r1 + 2 ≤ n := by
    have h1 : (4 * r1 + 2 : ℝ) ≤ n := by linarith
    exact_mod_cast h1
  have hcomm : ‖∑ x, star (g x) * (cutComm K χ *ᵥ f) x‖ ≤
      C * (4 / (lam * n) / 1) * W * (vecOn g P + vecOn (K *ᵥ g) P) *
        (vecOn f P + vecOn (K *ᵥ f) P) :=
    hcut 1 lam 1 (4 / (lam * n)) W (shiftedEdge lam - lam ^ 2 * v) (Or.inl rfl) hlam
      (by linarith) le_rfl hb0 hW1 n hl V χ P hχstep hpatch f g
  have hcomm2 : ‖∑ x, star (g x) * (cutComm K χ *ᵥ f) x‖ ≤
      C * (4 / (lam * n)) * W * (3 * (B * a)) * 2 := by
    refine hcomm.trans ?_
    rw [div_one]
    have h1 : vecOn g P ≤ B * a :=
      le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => by positivity)) hGB
    have h2 : vecOn (K *ᵥ g) P ≤ 2 * a :=
      le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => by positivity)) hKg
    have h3 : a ≤ B * a := le_mul_of_one_le_left ha0 hB1
    have h4 : 0 ≤ C * (4 / (lam * n)) * W :=
      mul_nonneg (mul_nonneg hC.le hb0) (le_trans zero_le_one hW1)
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ h4) ?_
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg h4 (by linarith))
    · linarith
    · linarith
  -- the identity `‖w‖² = ⟨g, χ (K - iζ) f⟩ + ⟨g, [K, χ] f⟩`
  have hid : ∀ x, (A *ᵥ fun y => (χ y : ℂ) * f y) x =
      (χ x : ℂ) * (A *ᵥ f) x + (cutComm K χ *ᵥ f) x := by
    intro x
    have h1 : (cutComm K χ *ᵥ f) x =
        (K *ᵥ fun y => (χ y : ℂ) * f y) x - (χ x : ℂ) * (K *ᵥ f) x := by
      simp only [Matrix.mulVec, dotProduct, cutComm, of_apply]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      push_cast
      ring
    rw [hAapp, hAapp, h1]
    ring
  have hpair : star w ⬝ᵥ (fun y => (χ y : ℂ) * f y) = ((a ^ 2 : ℝ) : ℂ) := by
    rw [ha2, Complex.ofReal_sum, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply]
    by_cases hx : x ∈ X
    · have e : w x = f x := ite_eq_left hx
      rw [e, hχone x hx, Complex.ofReal_one, one_mul, Complex.star_def, Complex.conj_mul',
        Complex.ofReal_pow]
    · have e : w x = 0 := ite_eq_right hx
      rw [e, star_zero, zero_mul, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero]
  have hsplit : ((a ^ 2 : ℝ) : ℂ) = (∑ x, star (g x) * ((χ x : ℂ) * (A *ᵥ f) x)) +
      (∑ x, star (g x) * (cutComm K χ *ᵥ f) x) := by
    rw [← hpair, ← hadj, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, hid, mul_add]
  have hint : ‖∑ x, star (g x) * ((χ x : ℂ) * (A *ᵥ f) x)‖ ≤ 3 * ζ * G := by
    have h1 : ∀ x, ‖star (g x) * ((χ x : ℂ) * (A *ᵥ f) x)‖ ≤
        if x ∈ P then 3 * ζ * (‖g x‖ * ‖f x‖) else 0 := by
      intro x
      split_ifs with hx
      · have h2 : (A *ᵥ f) x = ((c x : ℂ) - ζ * Complex.I) * f x := by
          rw [hAapp, hrow x hx]
          ring
        have h3 : ‖(c x : ℂ) - ζ * Complex.I‖ ≤ 3 * ζ := by
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_of_nonneg hζ0.le]
          linarith [hcb x]
        rw [h2, norm_mul, norm_star, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h4 := mul_le_mul (hχ01 x) (mul_le_mul_of_nonneg_right h3 (norm_nonneg (f x)))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
        rw [one_mul] at h4
        refine (mul_le_mul_of_nonneg_left h4 (norm_nonneg (g x))).trans_eq ?_
        ring
      · have h0 : χ x = 0 := by_contra fun h => hx (hχP x h)
        rw [h0, Complex.ofReal_zero, zero_mul, mul_zero, norm_zero]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => h1 x).trans ?_)
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    have h5 : √(∑ x ∈ P, ‖g x‖ ^ 2) ≤ G :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => by positivity)
    exact (mul_le_mul h5 hvf (Real.sqrt_nonneg _) hG0).trans_eq (mul_one _)
  have hmain : a ^ 2 ≤ 3 * ζ * (B * a) + C * (4 / (lam * n)) * W * (3 * (B * a)) * 2 := by
    have h1 := congrArg norm hsplit
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg a)] at h1
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add (hint.trans ?_) hcomm2)
    exact mul_le_mul_of_nonneg_left hGB (by positivity)
  have hfinal : a ≤ 4 * Real.exp (-(0.47 * T)) := by
    have h1 : 4 / (lam * n) ≤ 4 * Real.exp (-(4 * T)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hn
    have h2 : 24 * C * Real.exp (-(4 * T)) * W * B ≤ Real.exp (-(0.47 * T)) := by
      have h3 : 24 * C ≤ Real.exp (2.99 * T) :=
        hTC.trans (le_trans (by linarith) (Real.add_one_le_exp _))
      have h4 : Real.exp (-(4 * T)) * W * B = Real.exp (-(3.46 * T)) := by
        rw [hW, hB, ← Real.exp_add, ← Real.exp_add]
        ring_nf
      have h5 : Real.exp (2.99 * T) * Real.exp (-(3.46 * T)) = Real.exp (-(0.47 * T)) := by
        rw [← Real.exp_add]
        ring_nf
      calc 24 * C * Real.exp (-(4 * T)) * W * B = 24 * C * Real.exp (-(3.46 * T)) := by
            rw [← h4]
            ring
        _ ≤ Real.exp (2.99 * T) * Real.exp (-(3.46 * T)) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = _ := h5
    have h6 : C * (4 / (lam * n)) * W * (3 * (B * a)) * 2 ≤
        Real.exp (-(0.47 * T)) * a := by
      have h7 : C * (4 / (lam * n)) ≤ C * (4 * Real.exp (-(4 * T))) :=
        mul_le_mul_of_nonneg_left h1 hC.le
      have h8 : 0 ≤ W * (B * a) := mul_nonneg (le_trans zero_le_one hW1) (mul_nonneg hB0 ha0)
      have h9 := mul_le_mul_of_nonneg_right h7 h8
      have h10 := mul_le_mul_of_nonneg_right h2 ha0
      linear_combination 6 * h9 + h10
    have h11 : a ^ 2 ≤ 4 * Real.exp (-(0.47 * T)) * a := by
      have e : 3 * ζ * (B * a) = 3 * Real.exp (-(0.47 * T)) * a := by
        rw [← hζB]
        ring
      linarith
    rcases eq_or_lt_of_le ha0 with h12 | h12
    · rw [← h12]
      positivity
    · refine le_of_mul_le_mul_right ?_ h12
      linarith
  -- the mass on the unit square
  have hsq : ∑ y ∈ cbox r0, ‖ψ y‖ ^ 2 = a ^ 2 := by
    rw [square_sum_cbox hr0n fun y => ‖ψ y‖ ^ 2, ha2, hwX]
    exact Finset.sum_congr rfl fun x _ => by rw [hfn]
  have h16 : (16 : ℝ) ≤ Real.exp (0.14 * T) := by
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (by linarith))
    have h1 : (5.6 : ℝ) ≤ 0.14 * T := by linarith
    have h2 := pow_le_pow_left₀ (by norm_num) h1 2
    linarith
  rw [hsq]
  refine (pow_le_pow_left₀ ha0 hfinal 2).trans ?_
  have h1 : (4 * Real.exp (-(0.47 * T))) ^ 2 = 16 * Real.exp (-(0.94 * T)) := by
    rw [mul_pow, ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  have h2 : Real.exp (0.14 * T) * Real.exp (-(0.94 * T)) = Real.exp (-(0.8 * T)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h1, ← h2]
  exact mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le

end AndersonEdge
