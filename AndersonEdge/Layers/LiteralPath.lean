module

public import AndersonEdge.Layers.FinePath

/-!
# Paths in the literal regime

Strides followed by nearest-neighbour steps in the square one row inside, and the last normal hop or
corner path, (50.4) [eq:P73]; §50.2 [sub:propagation-2].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Layers

open Readings Pins

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ### The torus -/

section Geometry

private theorem literalPath_cyc (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private theorem literalPath_cyc_int (u v : ℤ) :
    cyclicDist (u : ZMod N) (v : ZMod N) ≤ (u - v).natAbs := by
  rw [literalPath_cyc, ← Int.cast_sub]
  exact ZMod.natAbs_min_of_le_div_two N _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

private theorem literalPath_torus (x y : Site N) :
    torusDist x y = max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs := by
  rw [torusDist, literalPath_cyc, literalPath_cyc]

omit [NeZero N] in
private theorem literalPath_comm (h : ℝ) (x y : Site N) : sdist h x y = sdist h y x := by
  simp only [sdist, torusDist, cyclicDist, min_comm]

private theorem literalPath_tri {h : ℝ} (hh : 0 < h) (x y z : Site N) :
    sdist h x z ≤ sdist h x y + sdist h y z := by
  have key : ∀ a b c : ZMod N, (a - c).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := fun a b c => by
    have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
    rw [sub_add_sub_cancel] at h
    exact h.trans (Int.natAbs_add_le _ _)
  have h1 := key x.1 y.1 z.1
  have h2 := key x.2 y.2 z.2
  have h3 : torusDist x z ≤ torusDist x y + torusDist y z := by
    simp only [literalPath_torus]
    omega
  have h4 : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by exact_mod_cast h3
  simp only [sdist]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h4 hh.le

/-- The segment from the marked site to a site `x`, parametrized by the radius, with its points
rounded to sites. -/
private theorem literalPath_segment {h : ℝ} (hh : 0 < h) (x : Site N) : ∃ z : ℝ → Site N, z 0 = 0 ∧
    z (sdist h x 0) = x ∧ (∀ τ, 0 ≤ τ → sdist h (z τ) 0 ≤ τ + h) ∧
    ∀ τ τ', τ ≤ τ' → sdist h (z τ) (z τ') ≤ τ' - τ + h := by
  obtain ⟨m, hm⟩ : ∃ m, m = sdist h x 0 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = x.1.valMinAbs := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = x.2.valMinAbs := ⟨_, rfl⟩
  have hmu : m = h * (max u.natAbs v.natAbs : ℕ) := by
    rw [hm, sdist, literalPath_torus, hu, hv]
    simp
  have hm0 : 0 ≤ m := by rw [hmu]; positivity
  have abs_le_m : ∀ a : ℤ, a.natAbs ≤ max u.natAbs v.natAbs → h * |(a : ℝ)| ≤ m := fun a ha => by
    rw [hmu, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha) hh.le
  -- one coordinate
  have step : ∀ a : ℤ, h * |(a : ℝ)| ≤ m → ∀ τ τ' : ℝ, τ ≤ τ' →
      h * ((round (τ / m * a) - round (τ' / m * a)).natAbs : ℝ) ≤ τ' - τ + h := by
    intro a ha τ τ' hτ
    have h1 := abs_le.1 (abs_sub_round (τ / m * a))
    have h2 := abs_le.1 (abs_sub_round (τ' / m * a))
    have h3 : h * |τ / m * a - τ' / m * a| ≤ τ' - τ := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using hτ
      · have e : τ / m * a - τ' / m * a = (τ - τ') / m * a := by ring
        rw [e, abs_mul, abs_div, abs_of_pos h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hτ)]
        calc h * ((τ' - τ) / m * |(a : ℝ)|) = (τ' - τ) * (h * |(a : ℝ)|) / m := by ring
          _ ≤ (τ' - τ) * m / m := by
              have := sub_nonneg.2 hτ
              gcongr
          _ = _ := by field_simp
    have h4 : ((round (τ / m * a) - round (τ' / m * a)).natAbs : ℝ) ≤
        |τ / m * a - τ' / m * a| + 1 := by
      rw [← Int.cast_natCast (R := ℝ), ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub]
      have h5 := abs_le.1 (le_refl |τ / m * a - τ' / m * a|)
      exact abs_le.2 ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
    calc _ ≤ h * (|τ / m * a - τ' / m * a| + 1) := mul_le_mul_of_nonneg_left h4 hh.le
      _ ≤ _ := by linarith
  have hu' := abs_le_m u (le_max_left _ _)
  have hv' := abs_le_m v (le_max_right _ _)
  obtain ⟨z, hz⟩ : ∃ z : ℝ → Site N, z = fun τ =>
      (((round (τ / m * u) : ℤ) : ZMod N), ((round (τ / m * v) : ℤ) : ZMod N)) := ⟨_, rfl⟩
  have z0 : z 0 = 0 := by
    rw [hz]
    simp
  have far : ∀ τ τ', τ ≤ τ' → sdist h (z τ) (z τ') ≤ τ' - τ + h := fun τ τ' hτ => by
    rw [hz, sdist, torusDist, Nat.cast_max, mul_max_of_nonneg _ _ hh.le]
    exact max_le
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast literalPath_cyc_int _ _) hh.le).trans
        (step u hu' τ τ' hτ))
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast literalPath_cyc_int _ _) hh.le).trans
        (step v hv' τ τ' hτ))
  refine ⟨z, z0, ?_, fun τ hτ => ?_, far⟩
  · have key : ∀ a : ℤ, h * |(a : ℝ)| ≤ m → round (m / m * a) = a := fun a ha => by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0] at ha
        have h1 : |(a : ℝ)| ≤ 0 := by
          by_contra h2
          linarith [mul_pos hh (not_le.1 h2)]
        have h2 : (a : ℝ) = 0 := abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
        rw [h2, mul_zero, round_zero]
        exact_mod_cast h2.symm
      · rw [div_self h0.ne', one_mul, round_intCast]
    rw [← hm, hz]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [key u hu', hu, ZMod.coe_valMinAbs]
    · rw [key v hv', hv, ZMod.coe_valMinAbs]
  · have h1 := far 0 τ hτ
    rw [z0, sub_zero] at h1
    rwa [literalPath_comm]
omit [Fintype κ] [DecidableEq κ] in
/-- The radius of a site in its coordinates. -/
private theorem literalPath_rad_eq (p : Patch N κ) (x : Site N) :
    p.radOf x = p.h * (max x.1.valMinAbs.natAbs x.2.valMinAbs.natAbs : ℕ) := by
  rw [Patch.radOf, sdist, literalPath_torus]
  simp

omit [Fintype κ] [DecidableEq κ] in
/-- The radius of a site with given integer coordinates. -/
private theorem literalPath_rad_le {p : Patch N κ} (hh : 0 < p.h) (u v : ℤ) :
    p.radOf ((u : ZMod N), (v : ZMod N)) ≤ p.h * (max u.natAbs v.natAbs : ℕ) := by
  rw [Patch.radOf, sdist]
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  have h1 := literalPath_cyc_int (N := N) u 0
  have h2 := literalPath_cyc_int (N := N) v 0
  rw [Int.cast_zero, sub_zero] at h1 h2
  exact_mod_cast max_le_max h1 h2

/-- Neighbouring sites differ by a unit vector. -/
private theorem literalPath_hop {x y : Site N} (h : hopping N x y ≠ 0) : ∃ a b : ℤ,
    a.natAbs + b.natAbs = 1 ∧ y = x + ((a : ZMod N), (b : ZMod N)) := by
  by_contra h0
  push Not at h0
  have h1 : y ≠ x + (1, 0) := by simpa using h0 1 0 (by norm_num)
  have h2 : y ≠ x - (1, 0) := by simpa [sub_eq_add_neg] using h0 (-1) 0 (by norm_num)
  have h3 : y ≠ x + (0, 1) := by simpa using h0 0 1 (by norm_num)
  have h4 : y ≠ x - (0, 1) := by simpa [sub_eq_add_neg] using h0 0 (-1) (by norm_num)
  refine h ?_
  rw [hopping, Matrix.of_apply, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  norm_num

/-- Sites which differ by a unit vector are neighbours. -/
private theorem literalPath_hop_ne (x : Site N) {a b : ℤ} (h : a.natAbs + b.natAbs = 1) :
    hopping N x (x + ((a : ZMod N), (b : ZMod N))) ≠ 0 := by
  have key : ∀ y : Site N, (y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1)) →
      hopping N x y ≠ 0 := fun y hy => by
    rw [hopping, Matrix.of_apply]
    split_ifs <;> first | (exfalso; rcases hy with h | h | h | h <;> contradiction) | norm_num
  refine key _ ?_
  have h1 : (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by omega
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sub_eq_add_neg]

omit [NeZero N] in
/-- An integer of modulus below `N` which vanishes on the torus is zero. -/
private theorem literalPath_lift {a : ℤ} (h : (a : ZMod N) = 0) (ha : a.natAbs < N) : a = 0 :=
  Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    (by rw [Int.abs_eq_natAbs]; exact_mod_cast ha)

omit [Fintype κ] [DecidableEq κ] in
/-- A walk between two sites by neighbouring sites, first in one coordinate and then in the other:
the radius is at most that of one of the ends. -/
private theorem literalPath_line {p : Patch N κ} (hh : 0 < p.h) {x x' : Site N} {S : ℝ}
    (hS : 4 * S < p.h * N) (hx : p.radOf x ≤ S) (hx' : p.radOf x' ≤ S) :
    ∃ (m : ℕ) (w : ℕ → Site N), w 0 = x ∧ w m = x' ∧ m * p.h ≤ 2 * sdist p.h x x' ∧
      (∀ s < m, hopping N (w s) (w (s + 1)) ≠ 0) ∧ ∀ s, p.radOf (w s) ≤ S := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = x.1.valMinAbs := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = x.2.valMinAbs := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u' : ℤ, u' = x'.1.valMinAbs := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : ℤ, v' = x'.2.valMinAbs := ⟨_, rfl⟩
  have eu : (u : ZMod N) = x.1 := by rw [hu, ZMod.coe_valMinAbs]
  have ev : (v : ZMod N) = x.2 := by rw [hv, ZMod.coe_valMinAbs]
  have eu' : (u' : ZMod N) = x'.1 := by rw [hu', ZMod.coe_valMinAbs]
  have ev' : (v' : ZMod N) = x'.2 := by rw [hv', ZMod.coe_valMinAbs]
  rw [literalPath_rad_eq, ← hu, ← hv] at hx
  rw [literalPath_rad_eq, ← hu', ← hv'] at hx'
  have small : ∀ m : ℕ, p.h * m ≤ S → 4 * m < N := fun m hm => by
    have h1 : p.h * ((4 * m : ℕ) : ℝ) < p.h * N := by push_cast; linarith
    exact_mod_cast lt_of_mul_lt_mul_left h1 hh.le
  have s1 := small _ hx
  have s2 := small _ hx'
  have hdist : torusDist x x' = max (u - u').natAbs (v - v').natAbs := by
    rw [literalPath_torus]
    have e1 : (x.1 - x'.1).valMinAbs = u - u' :=
      (ZMod.valMinAbs_spec _ _).2 ⟨by push_cast; rw [eu, eu'], by constructor <;> omega⟩
    have e2 : (x.2 - x'.2).valMinAbs = v - v' :=
      (ZMod.valMinAbs_spec _ _).2 ⟨by push_cast; rw [ev, ev'], by constructor <;> omega⟩
    rw [e1, e2]
  -- the walk in one coordinate
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℤ → ℕ → ℤ, ∀ a b s, f a b s =
      if a ≤ b then min (a + s) b else max (a - s) b := ⟨_, fun _ _ _ => rfl⟩
  have f0 : ∀ a b, f a b 0 = a := fun a b => by
    rw [hf]
    split_ifs <;> omega
  have f1 : ∀ a b s, (a - b).natAbs ≤ s → f a b s = b := fun a b s h => by
    rw [hf]
    split_ifs <;> omega
  have f2 : ∀ a b s, (f a b s).natAbs ≤ max a.natAbs b.natAbs := fun a b s => by
    rw [hf]
    split_ifs <;> omega
  have f3 : ∀ a b s, s < (a - b).natAbs → (f a b (s + 1) - f a b s).natAbs = 1 := fun a b s h => by
    rw [hf, hf]
    split_ifs <;> omega
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Site N, ∀ s, w s =
      (((f u u' s : ℤ) : ZMod N), ((f v v' (s - (u - u').natAbs) : ℤ) : ZMod N)) :=
    ⟨_, fun _ => rfl⟩
  refine ⟨(u - u').natAbs + (v - v').natAbs, w, ?_, ?_, ?_, fun s hs => ?_, fun s => ?_⟩
  · rw [hw, f0, Nat.zero_sub, f0, eu, ev]
  · rw [hw, f1 _ _ _ (by omega), f1 _ _ _ (by omega), eu', ev']
  · rw [sdist, hdist]
    have h1 : (((u - u').natAbs + (v - v').natAbs : ℕ) : ℝ) ≤
        2 * (max (u - u').natAbs (v - v').natAbs : ℕ) := by
      exact_mod_cast (by omega : (u - u').natAbs + (v - v').natAbs ≤
        2 * max (u - u').natAbs (v - v').natAbs)
    have h2 := mul_le_mul_of_nonneg_right h1 hh.le
    linarith
  · obtain ⟨a, ha⟩ : ∃ a, a = f u u' (s + 1) - f u u' s := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = f v v' (s + 1 - (u - u').natAbs) - f v v' (s - (u - u').natAbs) :=
      ⟨_, rfl⟩
    have e : w (s + 1) = w s + ((a : ZMod N), (b : ZMod N)) := by
      rw [hw, hw, ha, hb]
      refine Prod.ext ?_ ?_ <;> (dsimp only [Prod.fst_add, Prod.snd_add]; push_cast; ring)
    rw [e]
    refine literalPath_hop_ne _ ?_
    rcases lt_or_ge s (u - u').natAbs with h | h
    · have e1 : b = 0 := by
        rw [hb, Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le h, sub_self]
      rw [ha, f3 _ _ _ h, e1]
      norm_num
    · have e1 : a = 0 := by rw [ha, f1 _ _ _ h, f1 _ _ _ (by omega), sub_self]
      rw [hb, Nat.sub_add_comm h, f3 _ _ _ (by omega), e1]
      norm_num
  · rw [hw]
    refine (literalPath_rad_le hh _ _).trans ?_
    have h1 : max (f u u' s).natAbs (f v v' (s - (u - u').natAbs)).natAbs ≤
        max (max u.natAbs v.natAbs) (max u'.natAbs v'.natAbs) :=
      max_le ((f2 _ _ _).trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
        ((f2 _ _ _).trans (max_le_max (le_max_right _ _) (le_max_right _ _)))
    have h2 : ((max (f u u' s).natAbs (f v v' (s - (u - u').natAbs)).natAbs : ℕ) : ℝ) ≤
        ((max (max u.natAbs v.natAbs) (max u'.natAbs v'.natAbs) : ℕ) : ℝ) := by exact_mod_cast h1
    refine (mul_le_mul_of_nonneg_left h2 hh.le).trans ?_
    rw [Nat.cast_max, mul_max_of_nonneg _ _ hh.le]
    exact max_le hx hx'

/-- Three neighbouring pairs do not form a triangle. -/
private theorem literalPath_triangle (hN : 3 < N) {x y z : Site N} (h1 : hopping N x y ≠ 0)
    (h2 : hopping N y z ≠ 0) : hopping N x z = 0 := by
  by_contra h3
  obtain ⟨a, b, h, rfl⟩ := literalPath_hop h1
  obtain ⟨a', b', h', rfl⟩ := literalPath_hop h2
  obtain ⟨a'', b'', h'', e⟩ := literalPath_hop h3
  rw [add_assoc] at e
  have e0 := add_left_cancel e
  have e1 := congrArg Prod.fst e0
  have e2 := congrArg Prod.snd e0
  dsimp only [Prod.fst_add, Prod.snd_add] at e1 e2
  have f1 : a + a' - a'' = 0 :=
    literalPath_lift (N := N) (by push_cast; rw [e1, sub_self]) (by omega)
  have f2 : b + b' - b'' = 0 :=
    literalPath_lift (N := N) (by push_cast; rw [e2, sub_self]) (by omega)
  omega

omit [Fintype κ] [DecidableEq κ] in
/-- The radius changes by at most one step between neighbours. -/
private theorem literalPath_hop_rad {p : Patch N κ} (hh : 0 < p.h) {x y : Site N}
    (h : hopping N x y ≠ 0) : p.radOf y ≤ p.radOf x + p.h := by
  obtain ⟨a, b, hab, rfl⟩ := literalPath_hop h
  have h1 := literalPath_tri hh (x + ((a : ZMod N), (b : ZMod N))) x 0
  have h2 : sdist p.h (x + ((a : ZMod N), (b : ZMod N))) x ≤ p.h * 1 := by
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    have h3 := literalPath_cyc_int (N := N) a 0
    have h4 := literalPath_cyc_int (N := N) b 0
    rw [literalPath_cyc, Int.cast_zero, sub_zero, sub_zero] at h3 h4
    rw [literalPath_torus]
    dsimp only [Prod.fst_add, Prod.snd_add]
    rw [add_sub_cancel_left, add_sub_cancel_left]
    exact_mod_cast (by omega : max (a : ZMod N).valMinAbs.natAbs (b : ZMod N).valMinAbs.natAbs ≤ 1)
  rw [Patch.radOf, Patch.radOf]
  linarith

omit [Fintype κ] [DecidableEq κ] in
/-- The site one row inside: a neighbour, or the inner diagonal neighbour of a corner. -/
private theorem literalPath_inner {p : Patch N κ} (hh : 0 < p.h) (hN : 3 < N) {x : Site N}
    (hx : 0 < p.radOf x) : ∃ x', p.radOf x' ≤ p.radOf x - p.h ∧ (hopping N x' x ≠ 0 ∨
      (hopping N x' x = 0 ∧ x' ≠ x ∧ ∃ i, hopping N x' i ≠ 0 ∧ hopping N i x ≠ 0)) := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = x.1.valMinAbs := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = x.2.valMinAbs := ⟨_, rfl⟩
  have eu : (u : ZMod N) = x.1 := by rw [hu, ZMod.coe_valMinAbs]
  have ev : (v : ZMod N) = x.2 := by rw [hv, ZMod.coe_valMinAbs]
  rw [literalPath_rad_eq, ← hu, ← hv] at hx ⊢
  obtain ⟨n, hn⟩ : ∃ n, n = max u.natAbs v.natAbs := ⟨_, rfl⟩
  rw [← hn] at hx ⊢
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hx
      exact absurd hx (lt_irrefl 0)
    · exact h
  have step : ∀ w : ℤ, w.natAbs ≤ n → ∃ a : ℤ, (w - a).natAbs ≤ n - 1 ∧ a.natAbs ≤ 1 ∧
      (w.natAbs = n → a.natAbs = 1) := fun w hw => by
    by_cases h : w.natAbs = n
    · by_cases h0 : 0 ≤ w
      · exact ⟨1, by omega, by omega, fun _ => by omega⟩
      · exact ⟨-1, by omega, by omega, fun _ => by omega⟩
    · exact ⟨0, by omega, by omega, fun h' => absurd h' h⟩
  obtain ⟨a, a1, a2, a3⟩ := step u (by omega)
  obtain ⟨b, b1, b2, b3⟩ := step v (by omega)
  obtain ⟨x', hx'⟩ : ∃ x' : Site N, x' = (((u - a : ℤ) : ZMod N), ((v - b : ℤ) : ZMod N)) :=
    ⟨_, rfl⟩
  have e : x = x' + ((a : ZMod N), (b : ZMod N)) := by
    rw [hx']
    refine Prod.ext ?_ ?_ <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> push_cast
    · rw [eu]
      ring
    · rw [ev]
      ring
  refine ⟨x', ?_, ?_⟩
  · rw [hx']
    refine (literalPath_rad_le hh _ _).trans ?_
    have h1 : ((max (u - a).natAbs (v - b).natAbs : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast max_le a1 b1
    rw [Nat.cast_pred hn0] at h1
    have := mul_le_mul_of_nonneg_left h1 hh.le
    linarith
  by_cases h : a.natAbs + b.natAbs = 1
  · left
    rw [e]
    exact literalPath_hop_ne _ h
  right
  have ha : a.natAbs = 1 := by omega
  have hb : b.natAbs = 1 := by omega
  refine ⟨?_, fun h0 => ?_, x' + ((a : ZMod N), ((0 : ℤ) : ZMod N)),
    literalPath_hop_ne _ (by simpa using ha), ?_⟩
  · by_contra h0
    obtain ⟨c, d, hcd, e'⟩ := literalPath_hop h0
    rw [e] at e'
    have e0 := add_left_cancel e'
    have e1 := congrArg Prod.fst e0
    have e2 := congrArg Prod.snd e0
    dsimp only at e1 e2
    have f1 : a - c = 0 := literalPath_lift (N := N) (by push_cast; rw [e1, sub_self]) (by omega)
    have f2 : b - d = 0 := literalPath_lift (N := N) (by push_cast; rw [e2, sub_self]) (by omega)
    omega
  · rw [e] at h0
    have e0 := congrArg Prod.fst (left_eq_add.1 h0)
    dsimp only [Prod.fst_zero] at e0
    have := literalPath_lift (N := N) e0 (by omega)
    omega
  · have e' : x = x' + ((a : ZMod N), ((0 : ℤ) : ZMod N)) + (((0 : ℤ) : ZMod N), (b : ZMod N)) := by
      rw [e, add_assoc]
      refine congrArg (x' + ·) (Prod.ext ?_ ?_) <;> simp
    rw [e']
    exact literalPath_hop_ne _ (by simpa using hb)

end Geometry

/-! ### The sites of the patch -/

omit [DecidableEq κ] in
/-- The patch in the literal regime: the cells are the sites `y l`, all sites of radius at most
`75 √r` are among them, and the mesh is at least `r^{-Cn}`. -/
private theorem literalPath_data {C Cg Cn r k : ℝ} {p : Patch N κ} (h : IsSquare C Cg Cn r k p)
    (hl : p.IsLiteral) (hr : 1 < r) : ∃ y : κ → Site N, (∀ l, p.cell l = {y l}) ∧
      Function.Injective y ∧ (∀ l x, p.e l x = if x = y l then (p.h ^ 2)⁻¹ else 0) ∧
      (∃ l, y l = 0 ∧ p.o = p.e l) ∧ (∀ x, p.radOf x ≤ 75 * Real.sqrt r → ∃ l, y l = x) ∧
      (∀ l m, p.AdjCell l m ↔ hopping N (y l) (y m) ≠ 0) ∧
      (∀ l R, l ∈ p.cellsIn R ↔ p.radOf (y l) ≤ R) ∧ r ^ (-Cn) ≤ p.h ∧ k ≤ C * r := by
  obtain ⟨y, hc, he, ho⟩ := hl.site
  have hyc : ∀ m, y m ∈ p.cell m := fun m => by rw [hc]; exact Finset.mem_singleton_self _
  refine ⟨y, hc, fun a b hab => ?_, he, ho, fun x hx => ?_, fun l m => ⟨?_, fun h => ?_⟩,
    fun l R => ?_, ?_⟩
  · by_contra h1
    exact Finset.disjoint_left.1 (h.patch.disj a b h1) (hyc a) (hab ▸ hyc b)
  · obtain ⟨m, -, hm⟩ := h.lower x hx
    rw [hc, Finset.mem_singleton] at hm
    exact ⟨m, hm.symm⟩
  · rintro ⟨x, hx, x', hx', h1⟩
    rw [hc, Finset.mem_singleton] at hx hx'
    rwa [hx, hx'] at h1
  · exact ⟨_, hyc l, _, hyc m, h⟩
  · classical
    rw [Patch.cellsIn, Finset.mem_filter, and_iff_right (Finset.mem_univ _), hc]
    simp
  · rcases h.regime with ⟨h1, h2⟩ | h1
    · rw [hl.scale] at h1
      have h3 : r ^ (-21 : ℝ) < r ^ (-20 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hr (by norm_num)
      linarith
    · exact h1.2

/-! ### The strides -/

/-- A walk from `0` to `d < R` with steps `min x (y D)` at the remaining depth `D`: the depth
decreases linearly or geometrically. -/
private theorem literalPath_walk {d R x y : ℝ} (hd : 0 ≤ d) (hR : d < R) (hx : 0 < x) (hy : 0 < y)
    (hy1 : y < 1) : ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ (∀ s, 0 ≤ τ s ∧ τ s ≤ d) ∧
    (∀ s, τ s ≤ τ (s + 1) ∧ τ (s + 1) - τ s ≤ min x ((R - τ s) * y)) ∧
    ∀ s : ℕ, R / x + Real.log (R / (R - d)) / y ≤ s → τ s = d := by
  obtain ⟨τ, h0, hs⟩ : ∃ τ : ℕ → ℝ, τ 0 = 0 ∧
      ∀ s, τ (s + 1) = min d (τ s + min x ((R - τ s) * y)) :=
    ⟨fun s => Nat.rec 0 (fun _ t => min d (t + min x ((R - t) * y))) s, rfl, fun s => rfl⟩
  have hle : ∀ s, τ s ≤ d := fun s => by
    cases s with
    | zero => rw [h0]; exact hd
    | succ s => rw [hs]; exact min_le_left _ _
  have hstep : ∀ s, 0 < min x ((R - τ s) * y) := fun s =>
    lt_min hx (mul_pos (by linarith [hle s]) hy)
  have hmono : ∀ s, τ s ≤ τ (s + 1) := fun s => by
    rw [hs]
    exact le_min (hle s) (by linarith [hstep s])
  have hnn : ∀ s, 0 ≤ τ s := fun s => by
    induction s with
    | zero => rw [h0]
    | succ s ih => exact ih.trans (hmono s)
  refine ⟨τ, h0, fun s => ⟨hnn s, hle s⟩, fun s => ⟨hmono s, ?_⟩, ?_⟩
  · rw [hs]
    linarith [min_le_right d (τ s + min x ((R - τ s) * y))]
  have hR0 : 0 < R := hd.trans_lt hR
  have count : ∀ s : ℕ, τ s = d ∨ (s : ℝ) ≤ τ s / x + Real.log (R / (R - τ s)) / y := by
    intro s
    induction s with
    | zero =>
      right
      rw [h0]
      simp [hR0.ne']
    | succ s ih =>
      rcases le_or_gt d (τ s + min x ((R - τ s) * y)) with h1 | h1
      · left
        rw [hs, min_eq_left h1]
      have e : τ (s + 1) = τ s + min x ((R - τ s) * y) := by rw [hs, min_eq_right h1.le]
      have h2 : (s : ℝ) ≤ τ s / x + Real.log (R / (R - τ s)) / y := by
        rcases ih with h3 | h3
        · linarith [hstep s]
        · exact h3
      right
      have hD : 0 < R - τ s := by linarith [hle s]
      have hD' : 0 < R - τ (s + 1) := by linarith [hle (s + 1)]
      have l1 : Real.log (R / (R - τ s)) = Real.log R - Real.log (R - τ s) :=
        Real.log_div hR0.ne' hD.ne'
      have l2 : Real.log (R / (R - τ (s + 1))) = Real.log R - Real.log (R - τ (s + 1)) :=
        Real.log_div hR0.ne' hD'.ne'
      push_cast
      rw [l1] at h2
      rw [l2]
      rcases min_cases x ((R - τ s) * y) with ⟨h3, -⟩ | ⟨h3, -⟩
      · have h4 : Real.log (R - τ (s + 1)) ≤ Real.log (R - τ s) :=
          Real.log_le_log hD' (by linarith [hmono s])
        have h5 : τ (s + 1) / x = τ s / x + 1 := by
          rw [e, h3]
          field_simp
        have h6 : (Real.log R - Real.log (R - τ s)) / y ≤
            (Real.log R - Real.log (R - τ (s + 1))) / y := by gcongr
        linarith
      · have h4 : R - τ (s + 1) = (R - τ s) * (1 - y) := by
          rw [e, h3]
          ring
        have h5 : Real.log (R - τ (s + 1)) ≤ Real.log (R - τ s) - y := by
          rw [h4, Real.log_mul hD.ne' (by linarith)]
          linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - y by linarith)]
        have h6 : (Real.log R - Real.log (R - τ s)) / y + 1 ≤
            (Real.log R - Real.log (R - τ (s + 1))) / y := by
          rw [div_add_one hy.ne']
          gcongr
          linarith
        have h7 : τ s / x ≤ τ (s + 1) / x := by
          have := hmono s
          gcongr
        linarith
  intro s hs'
  by_contra hne
  have h1 := (count s).resolve_left hne
  have h2 : τ s < d := lt_of_le_of_ne (hle s) hne
  have h3 : τ s / x < R / x := by
    gcongr
    linarith
  have h4 : Real.log (R / (R - τ s)) / y ≤ Real.log (R / (R - d)) / y := by
    have h5 : 0 < R - d := by linarith
    have h6 : 0 < R - τ s := by linarith
    gcongr
  linarith

/-! ### Large values of `r` -/

section Large

open Filter Topology Asymptotics

private theorem literalPath_rpow_lt {a b : ℝ} (h : a < b) :
    (fun r : ℝ => r ^ a) =o[atTop] fun r : ℝ => r ^ b := by
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr h0
    exact absurd h0 (Real.rpow_pos_of_pos hr b).ne'
  · refine (tendsto_rpow_neg_atTop (sub_pos.2 h)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← Real.rpow_sub hr, neg_sub]

private theorem literalPath_const_lt (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun _ : ℝ => a) =o[atTop] fun r : ℝ => r ^ b :=
  (isLittleO_const_left).2 (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hb)))

/-- A power times a function of lower order. -/
private theorem literalPath_mul_lt {f : ℝ → ℝ} {a b c : ℝ} (hc : a + b = c)
    (hf : f =o[atTop] fun r : ℝ => r ^ b) :
    (fun r : ℝ => r ^ a * f r) =o[atTop] fun r : ℝ => r ^ c := by
  refine ((isBigO_refl (fun r : ℝ => r ^ a) atTop).mul_isLittleO hf).congr' .rfl ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [← Real.rpow_add hr, hc]

/-- A bound from the lower order of the left side. -/
private theorem literalPath_bound {f : ℝ → ℝ} {b η : ℝ} (hη : 0 < η)
    (hf : f =o[atTop] fun r : ℝ => r ^ b) : ∀ᶠ r : ℝ in atTop, f r ≤ η * r ^ b := by
  filter_upwards [hf.bound hη, eventually_gt_atTop 0] with r h1 hr
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)] at h1
  exact (Real.le_norm_self _).trans h1
/-- The number of strides: `r^{0.65}` in the interior and `r^{0.11} log r` near a face, against
`r^{0.66}`. -/
private theorem literalPath_count (K₀ Cn : ℝ) : ∀ᶠ r : ℝ in atTop,
    140 * K₀ * r ^ (0.65 : ℝ) +
      2 * K₀ * (r ^ (0.11 : ℝ) * (Real.log 35 + (0.36 + Cn) * Real.log r)) + 1 ≤
        r ^ (0.66 : ℝ) := by
  have h1 : (fun r : ℝ => Real.log 35 + (0.36 + Cn) * Real.log r) =o[atTop]
      fun r : ℝ => r ^ (0.55 : ℝ) :=
    (literalPath_const_lt _ (by norm_num)).add
      ((isLittleO_log_rpow_atTop (by norm_num)).const_mul_left _)
  have h := literalPath_bound one_pos ((((literalPath_rpow_lt (a := 0.65) (b := 0.66)
    (by norm_num)).const_mul_left (140 * K₀)).add ((literalPath_mul_lt (a := 0.11) (c := 0.66)
      (by norm_num) h1).const_mul_left (2 * K₀))).add (literalPath_const_lt 1 (by norm_num)))
  filter_upwards [h] with r hr
  linarith

/-- The cost of the strides, `r^{0.78} log r` against `r^{0.9}`. -/
private theorem literalPath_total (W Cn K₀ : ℝ) {η : ℝ} (hK : 0 ≤ K₀) (hW : 0 ≤ W) (hCn : 0 ≤ Cn)
    (hη : 0 < η) : ∀ᶠ r : ℝ in atTop, r ^ (0.66 : ℝ) *
      fine_cost r W Cn (K₀ * r ^ (2 * 0.06 : ℝ)) (r ^ (W + 8 * Cn)) ≤ η * r ^ (0.9 : ℝ) := by
  have h1 : (fun r : ℝ => 8 * (Real.log 64 + W * Real.log r) +
      4 * (Real.log 5 + (W + 8 * Cn) * Real.log r)) =o[atTop] fun r : ℝ => r ^ (0.12 : ℝ) := by
    have lg := isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.12 by norm_num)
    exact (((literalPath_const_lt _ (by norm_num)).add (lg.const_mul_left W)).const_mul_left 8).add
      (((literalPath_const_lt _ (by norm_num)).add (lg.const_mul_left _)).const_mul_left 4)
  have h2 : (fun r : ℝ => 4 * (Real.log 5 + 8 * Cn * Real.log r) + 2 * W * Real.log r +
      Real.log 24) =o[atTop] fun r : ℝ => r ^ (0.24 : ℝ) := by
    have lg := isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.24 by norm_num)
    exact ((((literalPath_const_lt _ (by norm_num)).add (lg.const_mul_left _)).const_mul_left 4).add
      (lg.const_mul_left _)).add (literalPath_const_lt _ (by norm_num))
  have h3 := literalPath_bound hη (((literalPath_mul_lt (a := 0.78) (c := 0.9) (by norm_num)
    h1).const_mul_left K₀).add (literalPath_mul_lt (a := 0.66) (c := 0.9) (by norm_num) h2))
  filter_upwards [h3, eventually_ge_atTop 1] with r h r1
  have r0 : 0 < r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  refine le_trans ?_ h
  have l1 : ∀ c s : ℝ, 0 < c → Real.log (c * r ^ s) = Real.log c + s * Real.log r :=
    fun c s hc => by rw [Real.log_mul hc.ne' (rp s).ne', Real.log_rpow r0]
  have l2 : Real.log (1 + 4 * r ^ (-W) * r ^ (W + 8 * Cn)) ≤
      Real.log 5 + (W + 8 * Cn) * Real.log r := by
    rw [← l1 5 _ (by norm_num)]
    have w0 := rp (-W)
    have w1 : r ^ (-W) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos r1 (by linarith)
    have x1 : 1 ≤ r ^ (W + 8 * Cn) := Real.one_le_rpow r1 (by linarith)
    refine Real.log_le_log (by positivity) ?_
    have := mul_le_mul_of_nonneg_right w1 (zero_le_one.trans x1)
    linarith
  have e : r ^ (0.78 : ℝ) = r ^ (0.66 : ℝ) * r ^ (2 * 0.06 : ℝ) := by
    rw [← Real.rpow_add r0]
    norm_num
  rw [fine_cost, l1 64 W (by norm_num), l1 5 (8 * Cn) (by norm_num), e]
  have h4 : 0 ≤ r ^ (0.66 : ℝ) * (K₀ * r ^ (2 * 0.06 : ℝ)) := by
    have := rp 0.66
    have := rp (2 * 0.06)
    positivity
  have h5 := mul_le_mul_of_nonneg_left l2 h4
  linarith

/-- The cost of `r^s` steps, `s < 0.9`, with a further term `r^{0.6}`, against `r^{0.9}`. -/
private theorem literalPath_logs (A M B : ℝ) {s η : ℝ} (hs : s < 0.9) (hη : 0 < η) :
    ∀ᶠ r : ℝ in atTop, r ^ s * (A + M * Real.log r) + B * r ^ (0.6 : ℝ) ≤ η * r ^ (0.9 : ℝ) := by
  have h0 : 0 < 0.9 - s := by linarith
  exact literalPath_bound hη ((literalPath_mul_lt (a := s) (c := 0.9) (by ring)
    ((literalPath_const_lt A h0).add ((isLittleO_log_rpow_atTop h0).const_mul_left M))).add
      ((literalPath_rpow_lt (by norm_num)).const_mul_left B))

/-- A power against `exp (r^{0.05})`. -/
private theorem literalPath_power (s : ℝ) : ∀ᶠ r : ℝ in atTop,
    9 * (r ^ s) ^ 2 ≤ Real.exp (r ^ (0.05 : ℝ)) := by
  filter_upwards [literalPath_bound one_pos ((literalPath_const_lt (Real.log 9)
    (show (0 : ℝ) < 0.05 by norm_num)).add ((isLittleO_log_rpow_atTop
      (show (0 : ℝ) < 0.05 by norm_num)).const_mul_left (2 * s))), eventually_gt_atTop 0]
    with r h r0
  rw [one_mul] at h
  refine le_trans (le_of_eq ?_) (Real.exp_le_exp.2 h)
  rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos r0, ← Real.exp_natCast_mul]
  exact congrArg (9 * Real.exp ·) (by push_cast; ring)

end Large

/-! ### The path -/

/-- The strides for `h < r^{-0.25}`, up to the depth `2 K₀ h r^{0.14}` or to the pin `j`. The
constant of the spacing is one for every `K₀`. -/
private theorem literalPath_strides (C Cg Cn K₀ : ℝ) (hK : 1 ≤ K₀) :
    ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ]
    (p : Patch N κ) (R : ℝ) (j : κ), r₀ ≤ r → IsSquare C Cg Cn r k p → p.IsLiteral →
    60 * Real.sqrt r ≤ R → R ≤ 70 * Real.sqrt r → p.h ≤ r ^ (-0.25 : ℝ) → j ∈ p.cellsIn (R - p.h) →
    ∃ (n : ℕ) (pin : ℕ → κ) (b : ℕ → ℝ), StrideChain 1 K₀ 0.08 r R p n pin b ∧
      (n : ℝ) ≤ r ^ (0.66 : ℝ) ∧ 0 ∈ p.cell (pin 0) ∧ pin n ∈ p.cellsIn (R - p.h) ∧
      ∀ x ∈ p.cell (pin n), ∀ y ∈ p.cell j, sdist p.h x y ≤ 2 * K₀ * p.h * r ^ (0.14 : ℝ) := by
  obtain ⟨r₁, L⟩ := Filter.eventually_atTop.1 ((literalPath_count K₀ Cn).and
    (((tendsto_rpow_atTop (show (0 : ℝ) < 0.01 by norm_num)).eventually_ge_atTop 2).and
      ((tendsto_rpow_atTop (show (0 : ℝ) < 0.07 by norm_num)).eventually_ge_atTop (2 * K₀))))
  refine ⟨max r₁ 2, ?_⟩
  intro r k N _ κ _ _ p R j hr hsq hl hR hR' hhr hj
  obtain ⟨g1, r2⟩ := max_le_iff.1 hr
  obtain ⟨Lc, L2, LK⟩ := L r g1
  have r0 : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have ra : ∀ s t : ℝ, r ^ s * r ^ t = r ^ (s + t) := fun s t => (Real.rpow_add r0 s t).symm
  have mono : ∀ {s t : ℝ}, s ≤ t → r ^ s ≤ r ^ t := fun h =>
    Real.rpow_le_rpow_of_exponent_le r1 h
  have hs1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.2 r1
  have hh := hsq.patch.mesh_pos
  obtain ⟨y, hc, -, -, -, inside, -, rad, hmesh, -⟩ := literalPath_data hsq hl (by linarith)
  have hK0 : 0 < K₀ := by linarith
  have r14 : 1 ≤ r ^ (0.14 : ℝ) := Real.one_le_rpow r1 (by norm_num)
  -- the last depth
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * K₀ * p.h * r ^ (0.14 : ℝ) := ⟨_, rfl⟩
  have hD2 : 2 * p.h ≤ D := by
    rw [hD]
    have h1 : p.h ≤ K₀ * p.h := le_mul_of_one_le_left hh.le hK
    have h2 : K₀ * p.h ≤ K₀ * p.h * r ^ (0.14 : ℝ) := le_mul_of_one_le_right (by positivity) r14
    linarith
  have hD1 : D ≤ 1 := by
    calc D ≤ r ^ (0.07 : ℝ) * r ^ (-0.25 : ℝ) * r ^ (0.14 : ℝ) := by
          rw [hD]
          have := rp 0.14
          have := rp 0.07
          gcongr
      _ = r ^ (-0.04 : ℝ) := by rw [ra, ra]; norm_num
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos r1 (by norm_num)
  have hD0 : 0 < D := by linarith
  -- the segment
  have hjR := (rad j _).1 hj
  obtain ⟨e, he⟩ : ∃ e, e = p.radOf (y j) := ⟨_, rfl⟩
  rw [← he] at hjR
  have he0 : 0 ≤ e := by
    rw [he, Patch.radOf, sdist]
    positivity
  obtain ⟨d, hd⟩ : ∃ d, d = min e (R - D) := ⟨_, rfl⟩
  have hde : d ≤ e := hd ▸ min_le_left _ _
  have hdR : d ≤ R - D := hd ▸ min_le_right _ _
  have hd0 : 0 ≤ d := hd ▸ le_min he0 (by linarith)
  obtain ⟨z, z0, zd, zr, zz⟩ := literalPath_segment hh (y j)
  replace zd : z e = y j := he ▸ zd
  have hcell : ∀ τ : ℝ, ∃ l, 0 ≤ τ → τ ≤ d → y l = z τ := fun τ => by
    by_cases h : 0 ≤ τ ∧ τ ≤ d
    · have h1 : p.radOf (z τ) ≤ τ + p.h := zr τ h.1
      obtain ⟨l, hl⟩ := inside (z τ) (by linarith [h.2])
      exact ⟨l, fun _ _ => hl⟩
    · exact ⟨j, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c hc' using hcell
  -- the walk
  obtain ⟨q, hq⟩ : ∃ q, q = (2 * K₀)⁻¹ := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ by positivity
  have hqK : K₀ * q = 1 / 2 := by rw [hq]; field_simp
  have hq1 : q ≤ 1 / 2 := by nlinarith
  obtain ⟨τ, t0, tr, ts, te⟩ := literalPath_walk hd0 (show d < R by linarith)
    (mul_pos hq0 (rp (-0.15))) (mul_pos hq0 (rp (-0.11)))
    (by
      have : r ^ (-0.11 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos r1 (by norm_num)
      nlinarith [rp (-0.11)])
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun s =>
    q * min (r ^ (-0.10 : ℝ)) ((R - τ s) * r ^ (-0.06 : ℝ)) := ⟨_, rfl⟩
  have depth : ∀ s, D ≤ R - τ s := fun s => by linarith [(tr s).2]
  -- the bounds of `b`
  have b_low : ∀ s, p.h * r ^ (0.08 : ℝ) ≤ b s := fun s => by
    have h1 : 2 * K₀ * p.h * r ^ (0.08 : ℝ) ≤
        min (r ^ (-0.10 : ℝ)) ((R - τ s) * r ^ (-0.06 : ℝ)) := by
      refine le_min ?_ ?_
      · calc _ ≤ r ^ (0.07 : ℝ) * r ^ (-0.25 : ℝ) * r ^ (0.08 : ℝ) := by
              have := rp 0.08
              have := rp 0.07
              gcongr
          _ = _ := by rw [ra, ra]; norm_num
      · calc _ = D * r ^ (-0.06 : ℝ) := by
              rw [hD, mul_assoc _ (r ^ (0.14 : ℝ)), ra]
              norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right (depth s) (rp _).le
    calc p.h * r ^ (0.08 : ℝ) = q * (2 * K₀ * p.h * r ^ (0.08 : ℝ)) := by
          rw [show q * (2 * K₀ * p.h * r ^ (0.08 : ℝ)) = 2 * (K₀ * q) * (p.h * r ^ (0.08 : ℝ)) by
            ring, hqK]
          ring
      _ ≤ _ := by
          rw [hb]
          exact mul_le_mul_of_nonneg_left h1 hq0.le
  have hb0 : ∀ s, 0 < b s := fun s => (mul_pos hh (rp _)).trans_le (b_low s)
  have b_step : ∀ s, τ (s + 1) - τ s ≤ b s * r ^ (-0.05 : ℝ) := fun s => by
    refine (ts s).2.trans (le_of_eq ?_)
    have e1 : r ^ (-0.15 : ℝ) = r ^ (-0.10 : ℝ) * r ^ (-0.05 : ℝ) := by rw [ra]; norm_num
    have e2 : r ^ (-0.11 : ℝ) = r ^ (-0.06 : ℝ) * r ^ (-0.05 : ℝ) := by rw [ra]; norm_num
    have e3 : (R - τ s) * (q * r ^ (-0.11 : ℝ)) = q * ((R - τ s) * r ^ (-0.11 : ℝ)) := by ring
    rw [hb, e3, ← mul_min_of_nonneg _ _ hq0.le, e1, e2, ← mul_assoc (R - τ s),
      ← min_mul_of_nonneg _ _ (rp (-0.05)).le, mul_assoc]
  have b_room : ∀ s, K₀ * (b s * r ^ (0.06 : ℝ)) ≤ (R - τ s) / 2 := fun s => by
    calc _ ≤ K₀ * (q * ((R - τ s) * r ^ (-0.06 : ℝ)) * r ^ (0.06 : ℝ)) := by
          have h1 := min_le_right (r ^ (-0.10 : ℝ)) ((R - τ s) * r ^ (-0.06 : ℝ))
          have h2 := rp 0.06
          rw [hb]
          dsimp only
          gcongr
      _ = K₀ * q * (R - τ s) * (r ^ (-0.06 : ℝ) * r ^ (0.06 : ℝ)) := by ring
      _ = _ := by
          rw [hqK, ra, neg_add_cancel, Real.rpow_zero]
          ring
  have hcz : ∀ s, y (c (τ s)) = z (τ s) := fun s => hc' _ (tr s).1 (tr s).2
  have hrad : ∀ s, p.radOf (z (τ s)) ≤ τ s + p.h := fun s => zr _ (tr s).1
  have hhb : ∀ s, p.h ≤ b s * r ^ (-0.05 : ℝ) := fun s => by
    calc p.h ≤ p.h * r ^ (0.03 : ℝ) :=
          le_mul_of_one_le_right hh.le (Real.one_le_rpow r1 (by norm_num))
      _ = p.h * r ^ (0.08 : ℝ) * r ^ (-0.05 : ℝ) := by rw [mul_assoc, ra]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (b_low s) (rp _).le
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊r ^ (0.66 : ℝ)⌋₊ := ⟨_, rfl⟩
  have hn1 : r ^ (0.66 : ℝ) - 1 ≤ n := by
    rw [hn]
    linarith [Nat.lt_floor_add_one (r ^ (0.66 : ℝ))]
  have hR5 : R ≤ 70 * r ^ (0.5 : ℝ) := by
    rw [show (0.5 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact hR'
  have hnd : τ n = d := by
    refine te n (le_trans ?_ hn1)
    have h1 : R / (q * r ^ (-0.15 : ℝ)) ≤ 140 * K₀ * r ^ (0.65 : ℝ) := by
      rw [div_le_iff₀ (mul_pos hq0 (rp _))]
      calc R ≤ 70 * r ^ (0.5 : ℝ) := hR5
        _ = 140 * (K₀ * q) * (r ^ (0.65 : ℝ) * r ^ (-0.15 : ℝ)) := by
            rw [hqK, ra]
            norm_num
        _ = _ := by ring
    have h2 : Real.log (R / (R - d)) ≤ Real.log 35 + (0.36 + Cn) * Real.log r := by
      rw [← Real.log_rpow r0, ← Real.log_mul (by norm_num) (rp _).ne']
      have h3 : 0 < R - d := by linarith
      refine Real.log_le_log (div_pos (by linarith) h3) ?_
      rw [div_le_iff₀ h3]
      calc R ≤ 70 * r ^ (0.5 : ℝ) := hR5
        _ = 35 * r ^ (0.36 + Cn) * (2 * 1 * r ^ (-Cn) * r ^ (0.14 : ℝ)) := by
            rw [show 35 * r ^ (0.36 + Cn) * (2 * 1 * r ^ (-Cn) * r ^ (0.14 : ℝ)) =
              70 * (r ^ (0.36 + Cn) * r ^ (-Cn) * r ^ (0.14 : ℝ)) by ring, ra, ra]
            exact congrArg (fun s => 70 * r ^ s) (by ring)
        _ ≤ 35 * r ^ (0.36 + Cn) * D := by
            rw [hD]
            have := rp (0.36 + Cn)
            have := rp (-Cn)
            have := rp 0.14
            gcongr
        _ ≤ _ := by
            have := rp (0.36 + Cn)
            gcongr
            linarith
    have h3 : Real.log (R / (R - d)) / (q * r ^ (-0.11 : ℝ)) ≤
        2 * K₀ * (r ^ (0.11 : ℝ) * (Real.log 35 + (0.36 + Cn) * Real.log r)) := by
      rw [div_le_iff₀ (mul_pos hq0 (rp _))]
      calc _ ≤ _ := h2
        _ = 2 * (K₀ * q) * (r ^ (0.11 : ℝ) * r ^ (-0.11 : ℝ)) *
            (Real.log 35 + (0.36 + Cn) * Real.log r) := by
            rw [hqK, ra, add_neg_cancel, Real.rpow_zero]
            ring
        _ = _ := by ring
    linarith
  have hyn : y (c (τ n)) = z d := by rw [hcz n, hnd]
  refine ⟨n, fun s => c (τ s), b, ⟨fun s _ => ⟨?_, ?_⟩, fun s _ x hx x' hx' => ?_,
    fun s _ x x' hx' hxx => ?_, fun s _ => ?_⟩, ?_, ?_, ?_, fun x hx x' hx' => ?_⟩
  · -- the spacing
    rw [one_mul, hl.scale]
    exact b_low s
  · -- the radius of the square
    calc b s * r ^ (0.06 : ℝ) ≤ 1 / 2 * r ^ (-0.10 : ℝ) * r ^ (0.06 : ℝ) := by
          have h1 := min_le_left (r ^ (-0.10 : ℝ)) ((R - τ s) * r ^ (-0.06 : ℝ))
          have h2 := rp 0.06
          rw [hb]
          dsimp only
          have h3 : 0 ≤ min (r ^ (-0.10 : ℝ)) ((R - τ s) * r ^ (-0.06 : ℝ)) :=
            le_min (rp _).le (mul_nonneg (by linarith [depth s]) (rp _).le)
          gcongr
      _ = 1 / 2 * r ^ (-0.04 : ℝ) := by rw [mul_assoc, ra]; norm_num
      _ ≤ 1 * r ^ (-0.03 : ℝ) := by
          have := rp (-0.04)
          gcongr
          · norm_num
          · norm_num
      _ = _ := one_mul _
  · -- the length
    rw [hc, Finset.mem_singleton] at hx hx'
    rw [hx, hx', hcz, hcz]
    have h3 := zz _ _ (ts s).1
    have h6 : 2 * (b s * r ^ (-0.05 : ℝ)) ≤ b s * r ^ (-0.04 : ℝ) := by
      have e : r ^ (-0.04 : ℝ) = r ^ (0.01 : ℝ) * r ^ (-0.05 : ℝ) := by rw [ra]; norm_num
      rw [e]
      have := mul_pos (hb0 s) (rp (-0.05))
      nlinarith
    linarith [b_step s, hhb s]
  · -- the room
    rw [hc, Finset.mem_singleton] at hx'
    rw [hx', hcz] at hxx
    have h1 : p.radOf x ≤ sdist p.h x (z (τ s)) + p.radOf (z (τ s)) := literalPath_tri hh _ _ _
    have h2 : p.radOf x ≤ R := by linarith [b_room s, depth s, hrad s]
    obtain ⟨l, rfl⟩ := inside x (by linarith)
    exact ⟨l, (rad l R).2 h2, by rw [hc]; exact Finset.mem_singleton_self _⟩
  · rw [rad, hcz]
    linarith [depth s, hrad s]
  · rw [hn]
    exact Nat.floor_le (rp _).le
  · rw [hc, hcz, t0, z0]
    exact Finset.mem_singleton_self _
  · rw [rad, hyn]
    rcases min_choice e (R - D) with h | h <;> rw [← hd] at h
    · rw [h, zd, ← he]
      exact hjR
    · have h1 : p.radOf (z d) ≤ d + p.h := zr d hd0
      linarith
  · rw [hc, Finset.mem_singleton] at hx hx'
    rw [hx, hx', hyn, ← hD]
    rcases min_choice e (R - D) with h | h <;> rw [← hd] at h
    · rw [h, zd]
      have h1 : sdist p.h (y j) (y j) = 0 := by
        rw [sdist, literalPath_torus]
        simp
      rw [h1]
      exact hD0.le
    · have h1 := zz d e hde
      rw [zd] at h1
      linarith

/-- The path with the constant one in the spacing of the strides, for every constant `K₀` of the
room. -/
private theorem literalPath_exists (C Cg Cn K₀ : ℝ) (hK : 1 ≤ K₀) :
    ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ]
    (p : Patch N κ) (R : ℝ) (j : κ), r₀ ≤ r → IsSquare C Cg Cn r k p → p.IsLiteral →
    60 * Real.sqrt r ≤ R → R ≤ 70 * Real.sqrt r → j ∈ p.cellsIn (R - p.h) →
    ∃ (n m : ℕ) (pin : ℕ → κ) (b : ℕ → ℝ), StrideChain 1 K₀ 0.08 r R p n pin b ∧
      (n : ℝ) ≤ r ^ (0.66 : ℝ) ∧ (m : ℝ) ≤ r ^ (0.76 : ℝ) ∧ 0 ∈ p.cell (pin 0) ∧
      pin (n + m) = j ∧ (∀ s, n ≤ s → s < n + m → p.AdjCell (pin s) (pin (s + 1))) ∧
      ∀ s, n ≤ s → s ≤ n + m → pin s ∈ p.cellsIn (R - p.h) := by
  obtain ⟨r₁, H⟩ := literalPath_strides C Cg Cn K₀ hK
  obtain ⟨r₂, L⟩ := Filter.eventually_atTop.1
    ((literalPath_bound one_pos ((literalPath_rpow_lt (a := 0.75) (b := 0.76)
      (by norm_num)).const_mul_left 140)).and (literalPath_bound one_pos
        ((literalPath_rpow_lt (a := 0.14) (b := 0.76) (by norm_num)).const_mul_left (4 * K₀))))
  refine ⟨max r₁ (max r₂ 2), ?_⟩
  intro r k N _ κ _ _ p R j hr hsq hl hR hR' hj
  simp only [max_le_iff] at hr
  obtain ⟨g1, g2, r2⟩ := hr
  obtain ⟨L1, L2⟩ := L r g2
  rw [one_mul] at L1 L2
  have r0 : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have ra : ∀ s t : ℝ, r ^ s * r ^ t = r ^ (s + t) := fun s t => (Real.rpow_add r0 s t).symm
  have hs1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.2 r1
  have hh := hsq.patch.mesh_pos
  have hh1 : p.h ≤ 1 := hsq.patch.mesh_le.trans hsq.patch.scale_le
  obtain ⟨y, hc, hyinj, -, ⟨l₀, hl₀, -⟩, inside, adj, rad, -, -⟩ :=
    literalPath_data hsq hl (by linarith)
  have hjR := (rad j _).1 hj
  -- the strides, if any
  obtain ⟨n, pin, b, ch, hn, h0, hin, D, hD, hDm⟩ : ∃ (n : ℕ) (pin : ℕ → κ) (b : ℕ → ℝ),
      StrideChain 1 K₀ 0.08 r R p n pin b ∧ (n : ℝ) ≤ r ^ (0.66 : ℝ) ∧ 0 ∈ p.cell (pin 0) ∧
        pin n ∈ p.cellsIn (R - p.h) ∧ ∃ D, sdist p.h (y (pin n)) (y j) ≤ D ∧
          2 * D ≤ r ^ (0.76 : ℝ) * p.h := by
    rcases le_total p.h (r ^ (-0.25 : ℝ)) with h | h
    · obtain ⟨n, pin, b, ch, hn, h0, hin, hd⟩ := H r k N κ p R j g1 hsq hl hR hR' h hj
      refine ⟨n, pin, b, ch, hn, h0, hin, _, hd _ (by rw [hc]; exact Finset.mem_singleton_self _) _
        (by rw [hc]; exact Finset.mem_singleton_self _), ?_⟩
      have h1 := mul_le_mul_of_nonneg_right L2 hh.le
      linarith
    · have e0 : p.radOf (y l₀) = 0 := by
        rw [hl₀, Patch.radOf, sdist, literalPath_torus]
        simp
      refine ⟨0, fun _ => l₀, fun _ => 0, ⟨by simp, by simp, by simp, fun s _ => ?_⟩, ?_, ?_, ?_,
        70 * Real.sqrt r, ?_, ?_⟩
      · rw [rad, e0]
        linarith
      · rw [Nat.cast_zero]
        exact (rp _).le
      · rw [hc, hl₀]
        exact Finset.mem_singleton_self _
      · rw [rad, e0]
        linarith
      · rw [hl₀, literalPath_comm]
        have : p.radOf (y j) = sdist p.h (y j) 0 := by rw [Patch.radOf]
        linarith
      · calc 2 * (70 * Real.sqrt r) = 140 * r ^ (0.75 : ℝ) * r ^ (-0.25 : ℝ) := by
              rw [mul_assoc, ra, Real.sqrt_eq_rpow, show (0.75 + -0.25 : ℝ) = 1 / 2 by norm_num]
              ring
          _ ≤ _ := mul_le_mul L1 h (rp _).le (rp _).le
  -- the steps between neighbours
  obtain ⟨m, w, w0, wm, hm, hw, hwr⟩ := literalPath_line hh (S := R - p.h)
    (by linarith [hsq.room]) ((rad _ _).1 hin) hjR
  have hcell : ∀ s, ∃ l, y l = w s := fun s => inside _ (by linarith [hwr s])
  choose c hc' using hcell
  obtain ⟨pin', hp1, hp2⟩ : ∃ pin' : ℕ → κ, (∀ s ≤ n, pin' s = pin s) ∧
      ∀ s, n ≤ s → pin' s = c (s - n) := by
    refine ⟨fun s => if s ≤ n then pin s else c (s - n), fun s hs => ite_eq_left hs, fun s hs => ?_⟩
    dsimp only
    split_ifs with h
    · have : s = n := le_antisymm h hs
      subst this
      refine hyinj ?_
      rw [hc', Nat.sub_self, w0]
    · rfl
  refine ⟨n, m, pin', b, ⟨ch.space, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩, hn, ?_, ?_, ?_,
    fun s hs hs' => ?_, fun s hs _ => ?_⟩
  · rw [hp1 s hs.le, hp1 (s + 1) hs]
    exact ch.hop s hs
  · rw [hp1 s hs.le]
    exact ch.room s hs
  · rw [hp1 s hs]
    exact ch.mem s hs
  · exact le_of_mul_le_mul_right (by linarith) hh
  · rwa [hp1 0 (Nat.zero_le _)]
  · refine hyinj ?_
    rw [hp2 _ (Nat.le_add_right _ _), hc', Nat.add_sub_cancel_left, wm]
  · rw [hp2 s hs, hp2 (s + 1) (by omega), adj, hc', hc', Nat.sub_add_comm hs]
    exact hw _ (by omega)
  · rw [hp2 s hs, rad, hc']
    exact hwr _

/-! ### The collar of a stride -/

section Collar

open Matrix
open scoped Matrix.Norms.L2Operator

section Norms

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The part of a column in `P` is bounded by the block on `P`. -/
private theorem literalPath_column (Y : Matrix ι ι ℂ) {P : Finset ι} {j : ι} (hj : j ∈ P) :
    ∑ l ∈ P, ‖Y l j‖ ^ 2 ≤ ‖blkOn Y P P‖ ^ 2 := by
  have h1 := Matrix.l2_opNorm_mulVec (blkOn Y P P)
    (WithLp.toLp 2 (Pi.single (⟨j, hj⟩ : P) (1 : ℂ)))
  have h2 : ‖WithLp.toLp 2 (blkOn Y P P *ᵥ Pi.single ⟨j, hj⟩ 1)‖ ^ 2 = ∑ l ∈ P, ‖Y l j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Matrix.mulVec_single_one]
    exact Finset.sum_coe_sort P fun l => ‖Y l j‖ ^ 2
  rw [← h2]
  refine pow_le_pow_left₀ (norm_nonneg _) (h1.trans_eq ?_) 2
  rw [PiLp.toLp_single, PiLp.norm_single, norm_one, mul_one]

/-- An entry of the compression is a reading of the response to a column. -/
private theorem literalPath_entry (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ)
    (i j : ι) : arrY A J z i j = arrR A J z (fun x => (J x j : ℂ)) i := by
  rw [arrR, arrV, arrY, Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.transpose_apply, colC, Matrix.map_apply]
  rfl

omit [Fintype ι] in
/-- A smaller block has a smaller norm. -/
private theorem literalPath_blk_mono (Y : Matrix ι ι ℂ) {K P : Finset ι} (hK : K ⊆ P) :
    ‖blkOn Y K K‖ ≤ ‖blkOn Y P P‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  obtain ⟨u, hu⟩ : ∃ u : ι → ℂ, u = fun l => if h : l ∈ K then x ⟨l, h⟩ else 0 := ⟨_, rfl⟩
  have hux : ∀ l : K, u l = x l := fun l => by rw [hu]; simp
  have hu0 : ∀ l ∉ K, u l = 0 := fun l hl => by rw [hu]; simp [hl]
  have e1 : ‖WithLp.toLp 2 (fun l : P => u l)‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ l : P, ‖u l‖ ^ 2 = ∑ l ∈ P, ‖u l‖ ^ 2 := Finset.sum_coe_sort P fun l => ‖u l‖ ^ 2
      _ = ∑ l ∈ K, ‖u l‖ ^ 2 := (Finset.sum_subset hK fun l _ hl => by simp [hu0 l hl]).symm
      _ = ∑ l : K, ‖u l‖ ^ 2 := (Finset.sum_coe_sort K fun l => ‖u l‖ ^ 2).symm
      _ = _ := Finset.sum_congr rfl fun l _ => by rw [hux]
  have e2 : ∀ i : ι, ∑ l : K, Y i l * x l = ∑ l : P, Y i l * u l := fun i => by
    calc _ = ∑ l : K, Y i l * u l := Finset.sum_congr rfl fun l _ => by rw [hux]
      _ = ∑ l ∈ K, Y i l * u l := Finset.sum_coe_sort K fun l => Y i l * u l
      _ = ∑ l ∈ P, Y i l * u l := Finset.sum_subset hK fun l _ hl => by simp [hu0 l hl]
      _ = _ := (Finset.sum_coe_sort P fun l => Y i l * u l).symm
  have h1 := Matrix.l2_opNorm_mulVec (blkOn Y P P) (WithLp.toLp 2 fun l : P => u l)
  have h2 : ‖WithLp.toLp 2 (fun l : P => u l)‖ = ‖x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e1
  rw [h2] at h1
  refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) h1
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  calc _ = ∑ i ∈ K, ‖∑ l : P, Y i l * u l‖ ^ 2 := by
        rw [← Finset.sum_coe_sort K]
        exact Finset.sum_congr rfl fun i _ => by rw [← e2]; rfl
    _ ≤ ∑ i ∈ P, ‖∑ l : P, Y i l * u l‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hK fun _ _ _ => sq_nonneg _
    _ = _ := by
        rw [← Finset.sum_coe_sort P]
        rfl

end Norms

omit [NeZero N] in
private theorem literalPath_col_apply (p : Patch N κ) (l : κ) (x : Site N) :
    p.colsOf Finset.univ x l = p.h ^ 2 * p.e l x := by
  rw [Patch.colsOf, Matrix.of_apply, ite_eq_left (Finset.mem_univ l)]

/-- The bond energy inside a set is at most eight times the sum of the squares there. -/
private theorem literalPath_bond (Y : Set (Site N)) (v : Site N → ℂ) {F : Site N → ℝ}
    (h0 : ∀ x, 0 ≤ F x) (hF : ∀ x ∈ Y, ‖v x‖ ^ 2 ≤ F x) : bondOn Y v ≤ 8 * ∑ x, F x := by
  classical
  have key : ∀ d x, (if x ∈ Y ∧ x + d ∈ Y then ‖v (x + d) - v x‖ ^ 2 else 0) ≤
      2 * F (x + d) + 2 * F x := fun d x => by
    split_ifs with h
    · have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v (x + d)) (v x)) 2
      nlinarith [hF _ h.1, hF _ h.2, sq_nonneg (‖v (x + d)‖ - ‖v x‖)]
    · linarith [h0 x, h0 (x + d)]
  have shift : ∀ d, ∑ x, F (x + d) = ∑ x, F x := fun d => Equiv.sum_comp (Equiv.addRight d) F
  calc bondOn Y v ≤ ∑ x, ((2 * F (x + (1, 0)) + 2 * F x) + (2 * F (x + (0, 1)) + 2 * F x)) := by
        unfold bondOn
        refine Finset.sum_le_sum fun x _ => add_le_add ?_ ?_
        · convert key (1, 0) x
        · convert key (0, 1) x
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, shift]
        ring

/-- The response to a column of `P` on the sites of `P` in the literal regime, when the coefficients
in `P` have the damping `β`: every site is a reading, and no collar estimate is needed. -/
private theorem literalPath_collar {C Cg Cn r k ε β : ℝ} {p : Patch N κ}
    (hsq : IsSquare C Cg Cn r k p) (hl : p.IsLiteral) (hr : 1 < r) (hε : 0 < ε) (hβ : 0 < β)
    {A : Matrix (Site N) (Site N) ℂ} (hA : HasHeight ε A) {z : κ → ℂ} (hz : ∀ m, (z m).im ≤ 0)
    {P : Finset κ} (hP : ∀ m ∈ P, (z m).im ≤ -β) {j : κ} (hj : j ∈ P) {Y : Set (Site N)}
    (hY : Y ⊆ p.regionOf P) :
    let v : Site N → ℂ := Matrix.mulVec (arrG A (p.colsOf Finset.univ) z)
      fun x => ((p.h ^ 2 * p.e j x : ℝ) : ℂ)
    bondOn Y v + massOn p.h Y v ≤ 9 * β⁻¹ ^ 2 := by
  classical
  intro v
  have hh := hsq.patch.mesh_pos
  have hh1 : p.h ≤ 1 := hsq.patch.mesh_le.trans hsq.patch.scale_le
  obtain ⟨y, hc, hy, he, -, -, -, -, -, -⟩ := literalPath_data hsq hl hr
  -- the values are entries of the compression
  have hval : ∀ l, v (y l) = arrY A (p.colsOf Finset.univ) z l j := fun l => by
    have e1 : (fun x => ((p.colsOf Finset.univ x j : ℝ) : ℂ)) =
        fun x => ((p.h ^ 2 * p.e j x : ℝ) : ℂ) := funext fun x => by rw [literalPath_col_apply]
    have e2 : ∀ x, ((p.colsOf Finset.univ x l : ℝ) : ℂ) = if x = y l then 1 else 0 := fun x => by
      rw [literalPath_col_apply, he]
      split_ifs
      · rw [mul_inv_cancel₀ (pow_ne_zero 2 hh.ne'), Complex.ofReal_one]
      · rw [mul_zero, Complex.ofReal_zero]
    rw [literalPath_entry, arrR, arrV, e1, dotProduct]
    simp only [e2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, v]
  obtain ⟨F, hF⟩ : ∃ F : Site N → ℝ, ∀ x, F x = if x ∈ Y then ‖v x‖ ^ 2 else 0 := ⟨_, fun _ => rfl⟩
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    rw [hF]
    split_ifs
    exacts [sq_nonneg _, le_rfl]
  have hsum : ∑ x, F x ≤ β⁻¹ ^ 2 := by
    calc ∑ x, F x = ∑ x ∈ Finset.univ.filter (· ∈ Y), ‖v x‖ ^ 2 := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun x _ => hF x
      _ ≤ ∑ x ∈ P.image y, ‖v x‖ ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => sq_nonneg _
          obtain ⟨l, hl, hx⟩ := hY (Finset.mem_filter.1 hx).2
          rw [hc, Finset.mem_singleton] at hx
          exact Finset.mem_image.2 ⟨l, hl, hx.symm⟩
      _ = ∑ l ∈ P, ‖arrY A (p.colsOf Finset.univ) z l j‖ ^ 2 := by
          rw [Finset.sum_image hy.injOn]
          exact Finset.sum_congr rfl fun l _ => by rw [hval]
      _ ≤ _ := (literalPath_column _ hj).trans
          (pow_le_pow_left₀ (norm_nonneg _) (arr_blocks hε hA _ hz hβ hP P).1 2)
  have h1 := literalPath_bond Y v hF0 fun x hx => by rw [hF, ite_eq_left hx]
  have h2 : massOn p.h Y v ≤ 1 * ∑ x, F x := by
    have e : massOn p.h Y v = p.h ^ 2 * ∑ x, F x := by
      rw [massOn]
      refine congrArg (p.h ^ 2 * ·) (Finset.sum_congr rfl fun x _ => ?_)
      rw [hF]
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_one₀ hh.le hh1) (Finset.sum_nonneg fun x _ => hF0 x)
  linarith

end Collar

/-! ### One step between adjacent sites -/

/-- The constant of `hop_last` for a test with constants `R₀, c` and at most eight further pins,
where the compression is at most `Λ`: a power of `r` and the power `Λ^32`. -/
private theorem literalPath_cost {R₀ c W Cn : ℝ} (hR₀ : 1 ≤ R₀) (hc : 0 < c) (hW : 0 ≤ W)
    (hCn : 0 ≤ Cn) : ∃ A M : ℝ, ∀ (r Λ : ℝ) (l : ℕ), 1 ≤ r → 1 ≤ Λ → l ≤ 8 →
      1 ≤ Real.exp (A + M * Real.log r) * Λ ^ 32 *
        ((r ^ (-W)) ^ 2 * c ^ 2 / (24 * (1 + 4 * r ^ (-W) / layerA r W Cn) ^ 4) *
          ((16 * (3 + R₀ / r ^ (-W))) ^ (8 * l) * (1 + 4 * r ^ (-W) * Λ) ^ (4 * l))⁻¹) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 24 * 5 ^ 4 * (64 * R₀) ^ 64 * 5 ^ 32 / c ^ 2 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  refine ⟨Real.log B, 32 * Cn + 66 * W, fun r Λ l hr hΛ hl => ?_⟩
  have r0 : 0 < r := by linarith
  obtain ⟨P, hP⟩ : ∃ P, P = r ^ W := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = r ^ (8 * Cn) := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ Real.one_le_rpow hr hW
  have hQ1 : 1 ≤ Q := hQ ▸ Real.one_le_rpow hr (by linarith)
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  have ew : r ^ (-W) = P⁻¹ := by rw [hP, Real.rpow_neg r0.le]
  have ea : 4 * r ^ (-W) / layerA r W Cn = 4 * Q := by
    rw [layerA, ew, Real.rpow_neg r0.le (8 * Cn), ← hQ]
    field_simp
  have ee : Real.exp (Real.log B + (32 * Cn + 66 * W) * Real.log r) = B * (Q ^ 4 * P ^ 66) := by
    rw [Real.exp_add, Real.exp_log hB0, hQ, hP, ← Real.rpow_mul_natCast r0.le,
      ← Real.rpow_mul_natCast r0.le, ← Real.rpow_add r0, Real.rpow_def_of_pos r0]
    exact congrArg (B * Real.exp ·) (by push_cast; ring)
  rw [ea, ee, ew, div_inv_eq_mul]
  have hRP : 1 ≤ R₀ * P := by nlinarith
  have u1 : (16 * (3 + R₀ * P)) ^ (8 * l) ≤ (64 * R₀ * P) ^ 64 := by
    calc _ ≤ (64 * R₀ * P) ^ (8 * l) := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hPi : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP1
  have hPi0 : 0 < P⁻¹ := inv_pos.2 hP0
  have hx : 1 ≤ 1 + 4 * P⁻¹ * Λ := by
    have : 0 ≤ 4 * P⁻¹ * Λ := by positivity
    linarith
  have u2 : (1 + 4 * P⁻¹ * Λ) ^ (4 * l) ≤ (5 * Λ) ^ 32 := by
    calc _ ≤ (1 + 4 * P⁻¹ * Λ) ^ 32 := pow_le_pow_right₀ hx (by omega)
      _ ≤ _ := pow_le_pow_left₀ (by linarith) (by nlinarith) _
  have u3 : (1 + 4 * Q) ^ 4 ≤ (5 * Q) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have y1 : 0 < (16 * (3 + R₀ * P)) ^ (8 * l) := pow_pos (by linarith) _
  have y2 : 0 < (1 + 4 * P⁻¹ * Λ) ^ (4 * l) := pow_pos (by linarith) _
  have y3 : 0 < (1 + 4 * Q) ^ 4 := pow_pos (by linarith) _
  obtain ⟨U, hU⟩ : ∃ U, U = (16 * (3 + R₀ * P)) ^ (8 * l) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (1 + 4 * P⁻¹ * Λ) ^ (4 * l) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (1 + 4 * Q) ^ 4 := ⟨_, rfl⟩
  rw [← hU] at u1 y1 ⊢
  rw [← hT] at u2 y2 ⊢
  rw [← hX] at u3 y3 ⊢
  have e : B * (Q ^ 4 * P ^ 66) * Λ ^ 32 * (P⁻¹ ^ 2 * c ^ 2 / (24 * X) * (U * T)⁻¹) =
      (5 * Q) ^ 4 * (64 * R₀ * P) ^ 64 * (5 * Λ) ^ 32 / (X * U * T) := by
    rw [hB, mul_pow 5 Q, mul_pow (64 * R₀) P, mul_pow 5 Λ, show P ^ 66 = P ^ 64 * P ^ 2 by ring]
    generalize (64 * R₀) ^ 64 = a1
    generalize P ^ 64 = a2
    generalize Λ ^ 32 = a3
    field_simp
  rw [e, one_le_div (by positivity)]
  gcongr

/-- The mean square of a reading is the mean for the pin. -/
private theorem literalPath_pinMean (r W Cn : ℝ) (p : Patch N κ) (A : Matrix (Site N) (Site N) ℂ)
    (a b : κ → ℝ) (R : ℝ) (q : Site N → ℂ) (i : κ) :
    ∫⁻ t, ENNReal.ofReal (‖arrV A (p.colsOf Finset.univ) (dampAt t (layerA r W Cn) (p.cellsIn R)) q
      fun x => p.h ^ 2 * p.e i x‖ ^ 2) ∂boxLaw a b = pinMean r W Cn p A a b R q Set.univ i := by
  rw [pinMean, Set.indicator_univ]
  refine lintegral_congr fun t => ?_
  rw [arrR, show (fun x => p.colsOf Finset.univ x i) = fun x => p.h ^ 2 * p.e i x from
    funext fun x => literalPath_col_apply p i x]

section Step

open scoped Matrix.Norms.L2Operator

/-- One step of (50.4) [eq:P73] in the literal regime, from a site `l` to a neighbour `j` or along a
corner path, over the bases in `S`: `P` contains the further pins, and `Λ` bounds the block of the
compression on `P`. -/
private theorem literalPath_step {C Cg Cn : ℝ} (hC : 1 ≤ C) (hCg : 1 ≤ Cg) (hCn : 1 ≤ Cn) {W : ℝ}
    (hW : Cn + 2 ≤ W) : ∃ A M : ℝ, ∀ (r k : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ]
    [DecidableEq κ] (p : Patch N κ) (R Cs : ℝ) (Z : Matrix (Site N) (Site N) ℂ) (z₀ : ℂ)
    (a b : κ → ℝ) (q : Site N → ℂ) (P : Finset κ) (l j : κ) (S : Set (κ → ℝ)) (Λ : ℝ), 3 ≤ r →
    0 ≤ Cs → IsSquare C Cg Cn r k p → p.IsLiteral → p.IsExt Finset.univ z₀ Z → z₀.im ≤ 0 →
    ‖z₀‖ ≤ r ^ (-W) → PinBox (r ^ (-W)) a b → j ∈ p.cellsIn R → l ≠ j →
    (∀ x ∈ p.cell l, p.radOf x ≤ 72 * Real.sqrt r) →
    (p.AdjCell l j ∨ (¬ p.AdjCell l j ∧ ∃ i, p.AdjCell l i ∧ p.AdjCell i j)) →
    (∀ m, (p.AdjCell l m ∨ p.AdjCell j m ∨
      ∃ i, p.AdjCell l i ∧ p.AdjCell i j ∧ p.AdjCell i m) → m ∈ P) → 1 ≤ Λ →
    (∀ t ∈ Set.Icc a b, t ∈ S → ‖blkOn (arrY (p.matOf (Real.exp (-(Cs * k))) Z)
      (p.colsOf Finset.univ) (dampAt t (layerA r W Cn) (p.cellsIn R))) P P‖ ≤ Λ) →
    pinMean r W Cn p (p.matOf (Real.exp (-(Cs * k))) Z) a b R q S j ≤
      ENNReal.ofReal (Real.exp (A + M * Real.log r) * Λ ^ 32) *
        pinMean r W Cn p (p.matOf (Real.exp (-(Cs * k))) Z) a b R q Set.univ l := by
  obtain ⟨R₀, c, hR₀, hc, E⟩ := entry_literal C Cg Cn hC hCg hCn
  obtain ⟨A, M, H⟩ := literalPath_cost hR₀ hc (show 0 ≤ W by linarith) (show 0 ≤ Cn by linarith)
  refine ⟨A, M, ?_⟩
  intro r k N _ κ _ _ p R Cs Z z₀ a b q P l j S Λ r3 hCs hsq hl hZ hz₀ hz₀' hB hj hlj hrad hgeo hloc
    hΛ hblk
  have r0 : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have hh := hsq.patch.mesh_pos
  have hkr : k ≤ C * r := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := literalPath_data hsq hl (by linarith)
    exact h
  have hk0 : 0 ≤ k := r0.le.trans hsq.range.2.1
  obtain ⟨w, hw⟩ : ∃ w, w = r ^ (-W) := ⟨_, rfl⟩
  have w0 : 0 < w := hw ▸ rp _
  have w3 : 3 * w ≤ 1 := by
    have h1 : w ≤ r ^ (-1 : ℝ) := hw ▸ Real.rpow_le_rpow_of_exponent_le r1 (by linarith)
    have h2 : r ^ (-1 : ℝ) * r = 1 := by rw [Real.rpow_neg_one, inv_mul_cancel₀ r0.ne']
    nlinarith
  have ha0 : 0 < layerA r W Cn := mul_pos (rp _) (rp _)
  have haw : layerA r W Cn ≤ w := by
    rw [layerA, ← hw]
    exact mul_le_of_le_one_right w0.le
      (Real.rpow_le_one_of_one_le_of_nonpos r1 (by linarith))
  obtain ⟨K, -, hlK, hjK, hcard, hKloc, F⟩ := E r k N κ p Finset.univ l j (by linarith) hsq hl hkr
    (Finset.mem_univ _) (Finset.mem_univ _) hlj
    (hgeo.imp (fun h => ⟨h, fun _ _ => Finset.mem_univ _⟩) fun ⟨h, i, h1, h2⟩ =>
      ⟨h, i, Finset.mem_univ _, h1, h2, fun _ _ => Finset.mem_univ _⟩) hrad
  have hKP : K ⊆ P := fun m hm => hloc m (hKloc m hm)
  have hA := (ext_solves hsq.patch (Real.exp_pos (-(Cs * k))) hZ).1
  have hE : ∀ t ∈ Set.Icc a b, t ∈ S → EntryTest (p.matOf (Real.exp (-(Cs * k))) Z)
      (p.colsOf Finset.univ) (layerA r W Cn) R₀ c (p.cellsIn R) K (fun x => p.h ^ 2 * p.e l x) j t ∧
        ‖blkOn (arrY (p.matOf (Real.exp (-(Cs * k))) Z) (p.colsOf Finset.univ)
          (dampAt t (layerA r W Cn) (p.cellsIn R))) K K‖ ≤ Λ := by
    intro t ht hS
    refine ⟨?_, (literalPath_blk_mono _ hKP).trans (hblk t ht hS)⟩
    refine F z₀ Z _ (dampAt t (layerA r W Cn) (p.cellsIn R)) hZ (Real.exp_pos _)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hCs hk0))) hz₀
      (hz₀'.trans (by rw [← hw]; linarith)) fun m => ?_
    have h4 : |t m| ≤ 2 * w := abs_le.2 ⟨((hw ▸ hB.left m).1).trans (ht.1 m),
      (ht.2 m).trans (hw ▸ hB.right m).2⟩
    have h5 : ‖(if m ∈ p.cellsIn R then ((layerA r W Cn : ℝ) : ℂ) * Complex.I else 0)‖ ≤ w := by
      split_ifs
      · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
        exact haw
      · rw [norm_zero]
        exact w0.le
    refine ⟨?_, ?_⟩
    · unfold dampAt
      split_ifs <;> simp [ha0.le]
    · rw [dampAt]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
  have key := hop_last (mul_pos (Real.exp_pos _) (pow_pos hh 2)) ha0 hA (p.colsOf Finset.univ) hB
    (by linarith) hc.le (by linarith) (fun x => p.h ^ 2 * p.e l x) hj hjK q hE
  have cost := H r Λ K.card r1 hΛ hcard
  rw [literalPath_pinMean] at key
  refine le_trans ?_ (mul_le_mul_right key _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  exact le_mul_of_one_le_left zero_le (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal cost)

end Step

/-! ### The transmission -/

section Literal

open scoped Matrix.Norms.L2Operator

/-- The cost of `n ≤ X` hops. -/
private theorem literalPath_pow {n : ℕ} {X c Y : ℝ} (hn : (n : ℝ) ≤ X) (hX : X * c ≤ Y)
    (hY : 0 ≤ Y) : ENNReal.ofReal (Real.exp c) ^ n ≤ ENNReal.ofReal (Real.exp Y) := by
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rcases le_total 0 c with h | h
  · exact (mul_le_mul_of_nonneg_right hn h).trans hX
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h).trans hY

/-- (50.4) [eq:P73] at the sites one row inside a literal layer, without a condition on the
exterior. -/
theorem literal_interior : ∀ C Cg Cn : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W →
    ∀ Cs η : ℝ, 0 < Cs → 0 < η → ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ]
    [DecidableEq κ] (p : Patch N κ) (R : ℝ) (Z : Matrix (Site N) (Site N) ℂ) (z₀ : ℂ)
    (a b : κ → ℝ) (q : Site N → ℂ) (j : κ), r₀ ≤ r → IsSquare C Cg Cn r k p → p.IsLiteral →
    60 * Real.sqrt r ≤ R → R ≤ 70 * Real.sqrt r → p.IsExt Finset.univ z₀ Z → z₀.im ≤ 0 →
    ‖z₀‖ ≤ r ^ (-W) → PinBox (r ^ (-W)) a b → j ∈ p.cellsIn (R - p.h) →
    let A := p.matOf (Real.exp (-(Cs * k))) Z
    pinMean r W Cn p A a b R q Set.univ j ≤
      ENNReal.ofReal (Real.exp (η * r ^ (0.9 : ℝ))) * cenMean r W Cn p A a b R q := by
  intro C Cg Cn hC hCg hCn
  obtain ⟨K₀, hK₀, E⟩ := fine_stride C Cg Cn 3 0.05 0.06 hC hCg hCn le_rfl (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨Cn + 2, fun W hW Cs η hCs hη => ?_⟩
  obtain ⟨r₁, E⟩ := E W hW Cs hCs
  obtain ⟨r₂, G⟩ := literalPath_exists C Cg Cn K₀ hK₀
  obtain ⟨B, M, T⟩ := literalPath_step hC hCg hCn hW
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ → ℝ, ∀ r, c₂ r =
    B + (M + 32 * (W + 8 * Cn)) * Real.log r := ⟨_, fun _ => rfl⟩
  obtain ⟨r₃, L⟩ := Filter.eventually_atTop.1 (((literalPath_total W Cn K₀ (by linarith)
    (by linarith) (by linarith) (half_pos hη)).and (literalPath_logs B (M + 32 * (W + 8 * Cn)) 0
      (s := 0.76) (by norm_num) (half_pos hη))).and (literalPath_power (W + 8 * Cn)))
  refine ⟨max r₁ (max r₂ (max r₃ 3)), ?_⟩
  intro r k N _ κ _ _ p R Z z₀ a b q j hr hsq hl hR hR' hZ hz₀ hz₀' hB hj A
  simp only [max_le_iff] at hr
  obtain ⟨g1, g2, g3, r3⟩ := hr
  obtain ⟨⟨L1, L2⟩, L3⟩ := L r g3
  rw [zero_mul, add_zero, ← hc₂] at L2
  have r0 : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have hs1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.2 r1
  have hp := hsq.patch
  have hh := hp.mesh_pos
  have hh1 : p.h ≤ 1 := hp.mesh_le.trans hp.scale_le
  obtain ⟨y, hc, hy, -, ⟨l₀, hl₀, hol₀⟩, -, adj, rad, -, -⟩ := literalPath_data hsq hl (by linarith)
  have hN : 3 < N := by
    have h1 : p.h * N ≤ 1 * N := mul_le_mul_of_nonneg_right hh1 (Nat.cast_nonneg _)
    have h2 : ((3 : ℕ) : ℝ) < N := by
      push_cast
      linarith [hsq.room]
    exact_mod_cast h2
  obtain ⟨n, m, pin, d, ch, hn, hm, h0, hnj, hadj, hin⟩ := G r k N κ p R j g2 hsq hl hR hR' hj
  have ha0 : 0 < layerA r W Cn := mul_pos (rp _) (rp _)
  have hA : HasHeight (Real.exp (-(Cs * k)) * p.h ^ 2) A := (ext_solves hp (Real.exp_pos _) hZ).1
  have hε : 0 < Real.exp (-(Cs * k)) * p.h ^ 2 := mul_pos (Real.exp_pos _) (pow_pos hh 2)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = r ^ (W + 8 * Cn) := ⟨_, rfl⟩
  have hΛa : (layerA r W Cn)⁻¹ = Λ := by
    rw [hΛ, layerA, ← Real.rpow_add r0, ← Real.rpow_neg r0.le]
    exact congrArg (r ^ ·) (by ring)
  have hΛ1 : 1 ≤ Λ := hΛ ▸ Real.one_le_rpow r1 (by linarith)
  rw [← hΛ] at L1 L3
  -- the damping
  have him : ∀ (t : κ → ℝ) m, (dampAt t (layerA r W Cn) (p.cellsIn R) m).im ≤ 0 ∧
      (m ∈ p.cellsIn R → (dampAt t (layerA r W Cn) (p.cellsIn R) m).im ≤ -layerA r W Cn) :=
    fun t m => by
      refine ⟨?_, fun hm => by simp [dampAt, hm]⟩
      unfold dampAt
      split_ifs <;> simp [ha0.le]
  have hblk : ∀ t : κ → ℝ, ‖blkOn (arrY A (p.colsOf Finset.univ)
      (dampAt t (layerA r W Cn) (p.cellsIn R))) (p.cellsIn R) (p.cellsIn R)‖ ≤ Λ := fun t =>
    (arr_blocks hε hA _ (fun m => (him t m).1) ha0 (fun m => (him t m).2) (p.cellsIn R)).1.trans_eq
      hΛa
  -- the strides
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = fine_cost r W Cn (K₀ * r ^ (2 * 0.06 : ℝ)) Λ := ⟨_, rfl⟩
  have stride : ∀ s < n, pinMean r W Cn p A a b R q Set.univ (pin (s + 1)) ≤
      ENNReal.ofReal (Real.exp c₁) * pinMean r W Cn p A a b R q Set.univ (pin s) := by
    intro s hs
    have h1 := (ch.space s hs).1
    rw [one_mul] at h1
    have hd0 : 0 < d s :=
      (mul_pos (hh.trans_le hp.mesh_le) (rp _)).trans_le h1
    have h2 := E r k N κ p R Z z₀ a b q (p.cellsIn R) (d s) (pin s) (pin (s + 1)) (p.e (pin s))
      Set.univ Λ g1 hsq hZ hz₀ hz₀' hB (ch.mem (s + 1) hs) (by linarith) (ch.space s hs).2
      (hp.read (pin s)) (ch.hop s hs) (ch.room s hs) (by linarith) fun t _ _ =>
        ⟨hblk t, fun K _ => ?_⟩
    · rw [literalPath_pinMean, ← hc₁] at h2
      exact h2
    · refine le_trans (literalPath_collar hsq hl (by linarith) hε ha0 hA (fun m => ?_)
        (P := p.cellsIn R) (fun m hm => ?_) (ch.mem (s + 1) hs) ?_) (by rw [hΛa]; exact L3)
      · rw [Complex.sub_im]
        have := (him t m).1
        split_ifs
        · rw [Complex.I_im]
          linarith
        · rwa [Complex.zero_im, sub_zero]
      · rw [Complex.sub_im]
        have := (him t m).2 hm
        split_ifs
        · rw [Complex.I_im]
          linarith
        · rwa [Complex.zero_im, sub_zero]
      · rintro x ⟨x', hx', -, hxx⟩
        exact ch.room s hs x x' hx' hxx
  -- the steps
  have hE₂ : Real.exp (B + M * Real.log r) * Λ ^ 32 = Real.exp (c₂ r) := by
    rw [hc₂, hΛ, Real.rpow_def_of_pos r0, ← Real.exp_natCast_mul, ← Real.exp_add]
    exact congrArg Real.exp (by push_cast; ring)
  have step : ∀ s, n ≤ s → s < n + m → pinMean r W Cn p A a b R q Set.univ (pin (s + 1)) ≤
      ENNReal.ofReal (Real.exp (c₂ r)) * pinMean r W Cn p A a b R q Set.univ (pin s) := by
    intro s hs hs'
    have a1 := hadj s hs hs'
    have b1 := (rad _ _).1 (hin s hs hs'.le)
    have b2 := (rad _ _).1 (hin (s + 1) (by omega) hs')
    have a2 := (adj _ _).1 a1
    rw [← hE₂]
    refine T r k N κ p R Cs Z z₀ a b q (p.cellsIn R) (pin s) (pin (s + 1)) Set.univ Λ r3 hCs.le hsq
      hl hZ hz₀ hz₀' hB ((rad _ _).2 (by linarith)) (fun h => ?_) (fun x hx => ?_) (Or.inl a1)
      (fun i hi => ?_) hΛ1 fun t _ _ => hblk t
    · obtain ⟨u, v, huv, e⟩ := literalPath_hop a2
      rw [h] at e
      have e0 := left_eq_add.1 e
      have e1 := literalPath_lift (N := N) (congrArg Prod.fst e0) (by omega)
      have e2 := literalPath_lift (N := N) (congrArg Prod.snd e0) (by omega)
      omega
    · rw [hc, Finset.mem_singleton] at hx
      rw [hx]
      linarith
    · rw [rad]
      rcases hi with h | h | ⟨i', h1, h2, -⟩
      · linarith [literalPath_hop_rad hh ((adj _ _).1 h)]
      · linarith [literalPath_hop_rad hh ((adj _ _).1 h)]
      · exact absurd (literalPath_triangle hN ((adj _ _).1 h1) ((adj _ _).1 h2)) a2
  -- the chain
  have start : pinMean r W Cn p A a b R q Set.univ (pin 0) = cenMean r W Cn p A a b R q := by
    have e : pin 0 = l₀ := by
      rw [hc, Finset.mem_singleton] at h0
      exact hy (by rw [← h0, hl₀])
    rw [e, ← literalPath_pinMean, ← hol₀, cenMean]
  have chain₁ : ∀ s ≤ n, pinMean r W Cn p A a b R q Set.univ (pin s) ≤
      ENNReal.ofReal (Real.exp c₁) ^ s * cenMean r W Cn p A a b R q := by
    intro s
    induction s with
    | zero => exact fun _ => by rw [pow_zero, one_mul, start]
    | succ s ih =>
      intro hs
      refine (stride s hs).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_right (ih (by omega)) _
  have chain₂ : ∀ s ≤ m, pinMean r W Cn p A a b R q Set.univ (pin (n + s)) ≤
      ENNReal.ofReal (Real.exp (c₂ r)) ^ s *
        (ENNReal.ofReal (Real.exp c₁) ^ n * cenMean r W Cn p A a b R q) := by
    intro s
    induction s with
    | zero => exact fun _ => by rw [pow_zero, one_mul, add_zero]; exact chain₁ n le_rfl
    | succ s ih =>
      intro hs
      refine (step (n + s) (by omega) (by omega)).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_right (ih (by omega)) _
  have h1 := chain₂ m le_rfl
  rw [hnj] at h1
  refine h1.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  have hY : 0 ≤ η / 2 * r ^ (0.9 : ℝ) := mul_nonneg (by linarith) (rp _).le
  refine (mul_le_mul' (literalPath_pow hm L2 hY) (literalPath_pow hn (hc₁ ▸ L1) hY)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact congrArg (fun s => ENNReal.ofReal (Real.exp s)) (by ring)

/-- (50.4) [eq:P73] for every site of a literal layer, on the successful exteriors. -/
theorem literal_last : ∀ C Cg Cn : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W →
    ∀ Cs η : ℝ, 0 < Cs → 0 < η → ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ]
    [DecidableEq κ] (p : Patch N κ) (R : ℝ) (Z : Matrix (Site N) (Site N) ℂ) (z₀ : ℂ)
    (a b : κ → ℝ) (q : Site N → ℂ) (j : κ), r₀ ≤ r → IsSquare C Cg Cn r k p → p.IsLiteral →
    60 * Real.sqrt r ≤ R → R ≤ 70 * Real.sqrt r → p.IsExt Finset.univ z₀ Z → z₀.im ≤ 0 →
    ‖z₀‖ ≤ r ^ (-W) → PinBox (r ^ (-W)) a b → j ∈ p.cellsIn R →
    let A := p.matOf (Real.exp (-(Cs * k))) Z
    pinMean r W Cn p A a b R q (GoodExt r W Cn p A a b R) j ≤
      ENNReal.ofReal (Real.exp (η * r ^ (0.9 : ℝ))) * cenMean r W Cn p A a b R q := by
  intro C Cg Cn hC hCg hCn
  obtain ⟨W₀, I⟩ := literal_interior C Cg Cn hC hCg hCn
  refine ⟨max W₀ (Cn + 2), fun W hW Cs η hCs hη => ?_⟩
  obtain ⟨hW₀, hW⟩ := max_le_iff.1 hW
  obtain ⟨C', r₁, Q⟩ := array_success Cn W hCn (by linarith)
  obtain ⟨D, hD⟩ : ∃ D, D = max C' 0 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ le_max_right _ _
  obtain ⟨r₂, I⟩ := I W hW₀ Cs (η / 2) hCs (half_pos hη)
  obtain ⟨B, M, T⟩ := literalPath_step hC hCg hCn hW
  obtain ⟨r₃, L⟩ := Filter.eventually_atTop.1 (literalPath_logs B (M + 32 * D) 32 (s := 0)
    (by norm_num) (half_pos hη))
  refine ⟨max r₁ (max r₂ (max r₃ 3)), ?_⟩
  intro r k N _ κ _ _ p R Z z₀ a b q j hr hsq hl hR hR' hZ hz₀ hz₀' hB hj A
  simp only [max_le_iff] at hr
  obtain ⟨g1, g2, g3, r3⟩ := hr
  have r0 : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have hs1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.2 r1
  have hp := hsq.patch
  have hh := hp.mesh_pos
  have hh1 : p.h ≤ 1 := hp.mesh_le.trans hp.scale_le
  have hle : pinMean r W Cn p A a b R q (GoodExt r W Cn p A a b R) j ≤
      pinMean r W Cn p A a b R q Set.univ j := lintegral_mono fun t => by
    rw [Set.indicator_univ]
    exact Set.indicator_le_self _ _ _
  by_cases hjin : j ∈ p.cellsIn (R - p.h)
  · refine hle.trans ((I r k N κ p R Z z₀ a b q j g2 hsq hl hR hR' hZ hz₀ hz₀' hB hjin).trans
      (mul_le_mul_left ?_ _))
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := rp 0.9
    nlinarith
  obtain ⟨y, hc, hy, -, -, inside, adj, rad, -, -⟩ := literalPath_data hsq hl (by linarith)
  have hN : 3 < N := by
    have h1 : p.h * N ≤ 1 * N := mul_le_mul_of_nonneg_right hh1 (Nat.cast_nonneg _)
    have h2 : ((3 : ℕ) : ℝ) < N := by
      push_cast
      linarith [hsq.room]
    exact_mod_cast h2
  have hjR := (rad _ _).1 hj
  rw [rad, not_le] at hjin
  -- the inner site
  obtain ⟨x, hx, hgeo⟩ := literalPath_inner hh hN (x := y j) (by linarith)
  have hxR : p.radOf x ≤ R - p.h := by linarith
  obtain ⟨l, rfl⟩ := inside x (by linarith)
  have hlj : l ≠ j := fun h => by
    rw [h] at hx
    linarith
  have hstep : layerStep r p = 2 * p.h := by
    unfold layerStep
    split_ifs
    rfl
  have hlB : layerB r p = Real.exp (r ^ (0.6 : ℝ)) := by
    unfold layerB
    split_ifs
    rfl
  have hA : HasHeight (Real.exp (-(Cs * k)) * p.h ^ 2) A := (ext_solves hp (Real.exp_pos _) hZ).1
  have hΛ1 : 1 ≤ r ^ D * Real.exp (r ^ (0.6 : ℝ)) := by
    have h1 := Real.one_le_rpow r1 hD0
    have h2 := Real.one_le_exp (rp 0.6).le
    nlinarith
  have last := T r k N κ p R Cs Z z₀ a b q (p.cellsIn (R + layerStep r p)) l j
    (GoodExt r W Cn p A a b R) (r ^ D * Real.exp (r ^ (0.6 : ℝ))) r3 hCs.le hsq hl hZ hz₀ hz₀' hB hj
    hlj (fun x hx => by
      rw [hc, Finset.mem_singleton] at hx
      rw [hx]
      linarith)
    (by
      rcases hgeo with h | ⟨h, -, i, h1, h2⟩
      · exact Or.inl ((adj _ _).2 h)
      · obtain ⟨i, rfl⟩ := inside i (by linarith [literalPath_hop_rad hh h1])
        exact Or.inr ⟨fun h3 => (adj _ _).1 h3 h, i, (adj _ _).2 h1, (adj _ _).2 h2⟩)
    (fun m hm => by
      rw [rad, hstep]
      rcases hm with h | h | ⟨i, h1, -, h2⟩
      · linarith [literalPath_hop_rad hh ((adj _ _).1 h)]
      · linarith [literalPath_hop_rad hh ((adj _ _).1 h)]
      · linarith [literalPath_hop_rad hh ((adj _ _).1 h1),
          literalPath_hop_rad hh ((adj _ _).1 h2)])
    hΛ1 fun t ht hgood => by
      refine (Q r N κ p A _ R a b g1 hh (mul_pos (Real.exp_pos _) (pow_pos hh 2)) hA hB t ht
        hgood).trans ?_
      rw [hlB]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le r1 (hD ▸ le_max_left _ _)) (Real.exp_pos _).le
  have inner := I r k N κ p R Z z₀ a b q l g2 hsq hl hR hR' hZ hz₀ hz₀' hB ((rad _ _).2 hxR)
  refine last.trans ((mul_le_mul_right inner _).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have e : Real.exp (B + M * Real.log r) * (r ^ D * Real.exp (r ^ (0.6 : ℝ))) ^ 32 =
      Real.exp (r ^ (0 : ℝ) * (B + (M + 32 * D) * Real.log r) + 32 * r ^ (0.6 : ℝ)) := by
    rw [Real.rpow_def_of_pos r0 D, ← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add,
      Real.rpow_zero]
    exact congrArg Real.exp (by push_cast; ring)
  rw [e, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith [L r g3]

end Literal

end AndersonEdge.Layers
