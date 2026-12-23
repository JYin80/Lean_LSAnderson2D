module

public import Anderson2D.MainDefs
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Discrete maximal averages on the torus

Centered square averages over integer offsets with periodic evaluation, their maximal
function over all radii, and its weak `(1,1)` and strong `(p,p)` bounds with constants
independent of the side `l` (§6.1.1; used in §6.2.2).
-/

@[expose] public section

noncomputable section

namespace Anderson2D.Spatial

variable {l : ℕ} [NeZero l]

/-- Box sum `S_r g(x) = Σ_{o ∈ [−r, r]²} g(x + o)` over integer offsets with periodic evaluation,
counted with multiplicity when `2r + 1 > l` (§6.1.1). -/
def maximalBoxSum (g : Site l → ℝ) (r : ℕ) (x : Site l) : ℝ :=
  ∑ o ∈ Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r,
    g (x + ((o.1 : ZMod l), (o.2 : ZMod l)))

/-- Centered square average `A_r g(x) = S_r g(x) / (2r + 1)²` (§6.1.1). -/
def maximalBoxAvg (g : Site l → ℝ) (r : ℕ) (x : Site l) : ℝ :=
  maximalBoxSum g r x / (2 * (r : ℝ) + 1) ^ 2

/-- Centered maximal average `M g(x) = sup_{r ∈ ℕ} A_r g(x)` over all radii, including
radii at least half the side (§6.1.1). -/
def maximalFn (g : Site l → ℝ) (x : Site l) : ℝ :=
  ⨆ r : ℕ, maximalBoxAvg g r x

open Finset in
/-- The offset square `[−r, r]²` has `(2r + 1)²` points. -/
private lemma maximal_offsets_card (r : ℕ) :
    (Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r).card = (2 * r + 1) ^ 2 := by
  rw [card_product, Int.card_Icc]
  have : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  rw [this]; ring

omit [NeZero l] in
/-- A pointwise upper bound `C` bounds every box sum by `(2r + 1)² C`. -/
private lemma maximal_boxSum_le (g : Site l → ℝ) (C : ℝ) (hC : ∀ y, g y ≤ C) (r : ℕ)
    (x : Site l) : maximalBoxSum g r x ≤ (2 * (r : ℝ) + 1) ^ 2 * C := by
  unfold maximalBoxSum
  have h := Finset.sum_le_card_nsmul
    (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r)
    (fun o => g (x + ((o.1 : ZMod l), (o.2 : ZMod l)))) C (fun o _ => hC _)
  rw [maximal_offsets_card, nsmul_eq_mul] at h
  push_cast at h
  exact h

omit [NeZero l] in
/-- A pointwise upper bound `C` bounds every box average by `C`. -/
private lemma maximal_boxAvg_le (g : Site l → ℝ) (C : ℝ) (hC : ∀ y, g y ≤ C) (r : ℕ)
    (x : Site l) : maximalBoxAvg g r x ≤ C := by
  unfold maximalBoxAvg
  rw [div_le_iff₀ (by positivity)]
  linarith [maximal_boxSum_le g C hC r x]

omit [NeZero l] in
/-- The radius `0` average is the value itself. -/
private lemma maximal_boxAvg_zero (g : Site l → ℝ) (x : Site l) : maximalBoxAvg g 0 x = g x := by
  simp [maximalBoxAvg, maximalBoxSum, Prod.mk_zero_zero]

/-- The family of box averages at a site is bounded above. -/
private lemma maximal_bddAbove (g : Site l → ℝ) (x : Site l) :
    BddAbove (Set.range fun r : ℕ => maximalBoxAvg g r x) := by
  refine ⟨∑ y, |g y|, ?_⟩
  rintro _ ⟨r, rfl⟩
  exact maximal_boxAvg_le g _ (fun y =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun y => |g y|)
      (fun y _ => abs_nonneg _) (Finset.mem_univ y))) r x

/-- The maximal average of a nonnegative function is nonnegative (§6.1.1). -/
theorem maximal_nonneg (g : Site l → ℝ) (hg : ∀ y, 0 ≤ g y) (x : Site l) :
    0 ≤ maximalFn g x := by
  have h := le_ciSup (maximal_bddAbove g x) 0
  rw [maximal_boxAvg_zero] at h
  exact (hg x).trans h

/-- Every centered square average is at most the maximal average (§6.1.1). -/
theorem maximal_avg_le (g : Site l → ℝ) (r : ℕ) (x : Site l) :
    maximalBoxAvg g r x ≤ maximalFn g x :=
  le_ciSup (maximal_bddAbove g x) r

/-- The maximal average is at most any upper bound of the function (§6.1.1). -/
theorem maximal_le_bound (g : Site l → ℝ) (C : ℝ) (hC : ∀ y, g y ≤ C) (x : Site l) :
    maximalFn g x ≤ C :=
  ciSup_le fun r => maximal_boxAvg_le g C hC r x

/-- Sublinearity `M(g₁ + g₂) ≤ M g₁ + M g₂` (§6.1.1). -/
theorem maximal_add_le (g₁ g₂ : Site l → ℝ) (x : Site l) :
    maximalFn (g₁ + g₂) x ≤ maximalFn g₁ x + maximalFn g₂ x := by
  refine ciSup_le fun r => ?_
  have h : maximalBoxAvg (g₁ + g₂) r x = maximalBoxAvg g₁ r x + maximalBoxAvg g₂ r x := by
    simp only [maximalBoxAvg, maximalBoxSum, Pi.add_apply, Finset.sum_add_distrib, add_div]
  rw [h]
  exact add_le_add (maximal_avg_le g₁ r x) (maximal_avg_le g₂ r x)

omit [NeZero l] in
/-- Integer offsets cast coordinatewise to the torus add. -/
private lemma maximal_cast_add (o o' : ℤ × ℤ) :
    ((((o + o').1 : ℤ) : ZMod l), (((o + o').2 : ℤ) : ZMod l)) =
      ((o.1 : ZMod l), (o.2 : ZMod l)) + ((o'.1 : ZMod l), (o'.2 : ZMod l)) := by
  ext <;> simp

/-- Enclosure: a box of radius `r` around `x + v` lies in the centered box of radius `R` about
`x` when `‖v‖_∞ + r ≤ R`, so its sum is at most `(2R + 1)² M g(x)` (§6.2.2). -/
theorem maximal_enclose (g : Site l → ℝ) (hg : ∀ y, 0 ≤ g y) (x : Site l) (v : ℤ × ℤ)
    (r R : ℕ) (hR : max |v.1| |v.2| + (r : ℤ) ≤ (R : ℤ)) :
    maximalBoxSum g r (x + ((v.1 : ZMod l), (v.2 : ZMod l)))
      ≤ (2 * (R : ℝ) + 1) ^ 2 * maximalFn g x := by
  have h1 : maximalBoxSum g r (x + ((v.1 : ZMod l), (v.2 : ZMod l))) =
      ∑ w ∈ (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).image (fun o => v + o),
        g (x + ((w.1 : ZMod l), (w.2 : ZMod l))) := by
    rw [Finset.sum_image (fun a _ b _ h => add_left_cancel h)]
    unfold maximalBoxSum
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [maximal_cast_add, add_assoc]
  have h2 : ∑ w ∈ (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).image (fun o => v + o),
        g (x + ((w.1 : ZMod l), (w.2 : ZMod l))) ≤ maximalBoxSum g R x := by
    unfold maximalBoxSum
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hg _)
    intro w hw
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at hw ⊢
    obtain ⟨o, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩ := hw
    have a1 : |v.1| + (r : ℤ) ≤ R := le_trans (add_le_add_left (le_max_left _ _) _) hR
    have a2 : |v.2| + (r : ℤ) ≤ R := le_trans (add_le_add_left (le_max_right _ _) _) hR
    have b1 := abs_le.1 (show |v.1| ≤ (R : ℤ) - r by linarith)
    have b2 := abs_le.1 (show |v.2| ≤ (R : ℤ) - r by linarith)
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  have h3 : maximalBoxSum g R x = (2 * (R : ℝ) + 1) ^ 2 * maximalBoxAvg g R x := by
    unfold maximalBoxAvg
    field_simp
  rw [h1]
  calc _ ≤ maximalBoxSum g R x := h2
    _ = _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left (maximal_avg_le g R x) (by positivity)

/-- Ceiling difference: `max (⌈(b − v)/l⌉ − ⌈(a − v)/l⌉, 0) · l ≤ b − a + l − 1` for `a ≤ b`. -/
private lemma maximal_ceil_max (a b v l : ℤ) (hl : 0 < l) (hab : a ≤ b) :
    max (⌈((b : ℚ) - v) / (l : ℚ)⌉ - ⌈((a : ℚ) - v) / (l : ℚ)⌉) 0 * l ≤ b - a + l - 1 := by
  have hlq : (0 : ℚ) < l := by exact_mod_cast hl
  have h1 := Int.ceil_lt_add_one (((b : ℚ) - v) / l)
  have h2 := Int.le_ceil (((a : ℚ) - v) / l)
  rcases le_total (⌈((b : ℚ) - v) / (l : ℚ)⌉ - ⌈((a : ℚ) - v) / (l : ℚ)⌉) 0 with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]
    have h3 : ((⌈((b : ℚ) - v) / (l : ℚ)⌉ - ⌈((a : ℚ) - v) / (l : ℚ)⌉ : ℤ) : ℚ) * l
        < ((b - a + l : ℤ) : ℚ) := by
      push_cast
      calc ((⌈((b : ℚ) - v) / (l : ℚ)⌉ : ℚ) - ⌈((a : ℚ) - v) / (l : ℚ)⌉) * l
          < (((b : ℚ) - v) / l + 1 - ((a : ℚ) - v) / l) * l :=
            mul_lt_mul_of_pos_right (by linarith) hlq
        _ = b - a + l := by field_simp; ring
    have h4 : (⌈((b : ℚ) - v) / (l : ℚ)⌉ - ⌈((a : ℚ) - v) / (l : ℚ)⌉) * l < b - a + l := by
      exact_mod_cast h3
    linarith

open Finset in
/-- The number of integers of `[−r, r]` in a residue class modulo `l`, times `l`, is at most
`2r + l`. -/
private lemma maximal_fiber_card (a : ZMod l) (r : ℕ) :
    ((Icc (-(r : ℤ)) r).filter (fun k : ℤ => (k : ZMod l) = a)).card * l ≤ 2 * r + l := by
  have hl : (0 : ℤ) < l := by exact_mod_cast NeZero.pos l
  have hset : (Icc (-(r : ℤ)) r).filter (fun k : ℤ => (k : ZMod l) = a) =
      (Ico (-(r : ℤ)) (r + 1)).filter (fun k => k ≡ (a.val : ℤ) [ZMOD l]) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_Ico, Int.lt_add_one_iff]
    have : ((k : ZMod l) = a) ↔ k ≡ (a.val : ℤ) [ZMOD l] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp
    rw [this]
  rw [hset]
  have hcard := Int.Ico_filter_modEq_card (-(r : ℤ)) ((r : ℤ) + 1) hl (a.val : ℤ)
  have hd := maximal_ceil_max (-(r : ℤ)) ((r : ℤ) + 1) (a.val : ℤ) l hl (by omega)
  have key : (((Ico (-(r : ℤ)) (r + 1)).filter (fun k => k ≡ (a.val : ℤ) [ZMOD l])).card : ℤ)
      * l ≤ 2 * r + l := by
    rw [hcard]
    linarith
  exact_mod_cast key

omit [NeZero l] in
/-- The sites reached from `x` by integer offsets of `[−r, r]²` that land on `y`: the product of the
two coordinate fibres. -/
private lemma maximal_fiber_eq (x y : Site l) (r : ℕ) :
    ((Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).filter
        fun o : ℤ × ℤ => x + ((o.1 : ZMod l), (o.2 : ZMod l)) = y) =
      ((Finset.Icc (-(r : ℤ)) r).filter fun k : ℤ => (k : ZMod l) = y.1 - x.1) ×ˢ
        ((Finset.Icc (-(r : ℤ)) r).filter fun k : ℤ => (k : ZMod l) = y.2 - x.2) := by
  rw [← Finset.filter_product]
  refine Finset.filter_congr fun o _ => ?_
  rw [Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add]
  rw [eq_sub_iff_add_eq', eq_sub_iff_add_eq']

/-- Wrap-around: an average of side `2r + 1 ≥ l` is at most four times the full average
(§6.1.1). -/
theorem maximal_wrap (g : Site l → ℝ) (hg : ∀ y, 0 ≤ g y) (r : ℕ) (hr : l ≤ 2 * r + 1)
    (x : Site l) :
    maximalBoxAvg g r x ≤ 4 / (l : ℝ) ^ 2 * ∑ y, g y := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have hs : (0 : ℝ) < 2 * (r : ℝ) + 1 := by positivity
  set off : Finset (ℤ × ℤ) := Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r with hoff
  have hS : maximalBoxSum g r x = ∑ y, ((off.filter fun o : ℤ × ℤ =>
      x + ((o.1 : ZMod l), (o.2 : ZMod l)) = y).card : ℝ) * g y := by
    unfold maximalBoxSum
    rw [← Finset.sum_fiberwise_of_maps_to (s := off) (t := Finset.univ)
      (g := fun o : ℤ × ℤ => x + ((o.1 : ZMod l), (o.2 : ZMod l))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl (fun o ho => by rw [(Finset.mem_filter.1 ho).2])]
    simp
  have hmult : ∀ y : Site l, ((off.filter fun o : ℤ × ℤ =>
      x + ((o.1 : ZMod l), (o.2 : ZMod l)) = y).card : ℝ) ≤
        4 * (2 * (r : ℝ) + 1) ^ 2 / (l : ℝ) ^ 2 := by
    intro y
    rw [hoff, maximal_fiber_eq, Finset.card_product]
    have c1 := maximal_fiber_card (y.1 - x.1) r
    have c2 := maximal_fiber_card (y.2 - x.2) r
    set n1 := ((Finset.Icc (-(r : ℤ)) r).filter fun k : ℤ => (k : ZMod l) = y.1 - x.1).card
    set n2 := ((Finset.Icc (-(r : ℤ)) r).filter fun k : ℤ => (k : ZMod l) = y.2 - x.2).card
    have d1 : (n1 : ℝ) * l ≤ 2 * (2 * (r : ℝ) + 1) := by
      have : (n1 : ℝ) * l ≤ 2 * r + l := by exact_mod_cast c1
      have h' : (l : ℝ) ≤ 2 * r + 1 := by exact_mod_cast hr
      linarith
    have d2 : (n2 : ℝ) * l ≤ 2 * (2 * (r : ℝ) + 1) := by
      have : (n2 : ℝ) * l ≤ 2 * r + l := by exact_mod_cast c2
      have h' : (l : ℝ) ≤ 2 * r + 1 := by exact_mod_cast hr
      linarith
    rw [le_div_iff₀ (by positivity)]
    push_cast
    calc (n1 : ℝ) * n2 * (l : ℝ) ^ 2 = ((n1 : ℝ) * l) * ((n2 : ℝ) * l) := by ring
      _ ≤ (2 * (2 * (r : ℝ) + 1)) * (2 * (2 * (r : ℝ) + 1)) :=
          mul_le_mul d1 d2 (by positivity) (by positivity)
      _ = _ := by ring
  have hS' : maximalBoxSum g r x ≤ 4 * (2 * (r : ℝ) + 1) ^ 2 / (l : ℝ) ^ 2 * ∑ y, g y := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hmult y) (hg y)
  unfold maximalBoxAvg
  rw [div_le_iff₀ (by positivity)]
  calc maximalBoxSum g r x ≤ 4 * (2 * (r : ℝ) + 1) ^ 2 / (l : ℝ) ^ 2 * ∑ y, g y := hS'
    _ = _ := by field_simp

/-- The box of radius `r` about `x` as a set of sites: the image of the offset square `[−r, r]²`
under `o ↦ x + o`, without multiplicity (§6.1.1). -/
def maximal_box (x : Site l) (r : ℕ) : Finset (Site l) :=
  (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).image
    fun o => x + ((o.1 : ZMod l), (o.2 : ZMod l))

omit [NeZero l] in
/-- Membership in a box: some integer offset of `[−r, r]²` leads from `x` to `y`. -/
private lemma maximal_mem_box {x y : Site l} {r : ℕ} :
    y ∈ maximal_box x r ↔ ∃ o : ℤ × ℤ,
      ((-(r : ℤ) ≤ o.1 ∧ o.1 ≤ r) ∧ (-(r : ℤ) ≤ o.2 ∧ o.2 ≤ r)) ∧
        x + ((o.1 : ZMod l), (o.2 : ZMod l)) = y := by
  unfold maximal_box
  rw [Finset.mem_image]
  simp only [Finset.mem_product, Finset.mem_Icc]

omit [NeZero l] in
/-- The center belongs to its box. -/
private lemma maximal_self_mem_box (x : Site l) (r : ℕ) : x ∈ maximal_box x r := by
  refine maximal_mem_box.2 ⟨(0, 0), ?_, ?_⟩
  · simp
  · simp [Prod.mk_zero_zero]

omit [NeZero l] in
/-- A box of radius `r` has at most `(2r + 1)²` sites. -/
private lemma maximal_box_card_le (x : Site l) (r : ℕ) :
    (maximal_box x r).card ≤ (2 * r + 1) ^ 2 :=
  Finset.card_image_le.trans (maximal_offsets_card r).le

omit [NeZero l] in
/-- Two integers of `[−r, r]` that agree modulo `l > 2r` are equal. -/
private lemma maximal_int_inj {a b : ℤ} {r : ℕ} (h : 2 * r < l)
    (ha : -(r : ℤ) ≤ a ∧ a ≤ r) (hb : -(r : ℤ) ≤ b ∧ b ≤ r) (hab : (a : ZMod l) = b) : a = b := by
  have hd : (l : ℤ) ∣ a - b := by
    have : ((a - b : ℤ) : ZMod l) = 0 := by push_cast; rw [hab, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  have h0 : a - b = 0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  omega

omit [NeZero l] in
/-- When `2r < l` the box sum is the plain sum over the box. -/
private lemma maximal_boxSum_eq (g : Site l → ℝ) (x : Site l) (r : ℕ) (h : 2 * r < l) :
    maximalBoxSum g r x = ∑ y ∈ maximal_box x r, g y := by
  unfold maximal_box maximalBoxSum
  rw [Finset.sum_image]
  intro o ho o' ho' hoo
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc] at ho ho'
  have h1 := add_left_cancel hoo
  rw [Prod.ext_iff] at h1
  exact Prod.ext (maximal_int_inj h ho.1 ho'.1 h1.1) (maximal_int_inj h ho.2 ho'.2 h1.2)

omit [NeZero l] in
/-- Triple enclosure: two intersecting boxes with `r_a ≤ r_b` satisfy `B(a, r_a) ⊆ B(b, 3 r_b)`. -/
private lemma maximal_box_subset {a b : Site l} {ra rb : ℕ}
    (hne : (maximal_box a ra ∩ maximal_box b rb).Nonempty) (hr : ra ≤ rb) :
    maximal_box a ra ⊆ maximal_box b (3 * rb) := by
  obtain ⟨z, hz⟩ := hne
  rw [Finset.mem_inter] at hz
  obtain ⟨oa, hoa, hza⟩ := maximal_mem_box.1 hz.1
  obtain ⟨ob, hob, hzb⟩ := maximal_mem_box.1 hz.2
  intro w hw
  obtain ⟨p, hp, hpw⟩ := maximal_mem_box.1 hw
  refine maximal_mem_box.2 ⟨ob - oa + p, ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    push_cast
    omega
  · have e : ((((ob - oa + p).1 : ℤ) : ZMod l), (((ob - oa + p).2 : ℤ) : ZMod l)) =
        ((ob.1 : ZMod l), (ob.2 : ZMod l)) - ((oa.1 : ZMod l), (oa.2 : ZMod l)) +
          ((p.1 : ZMod l), (p.2 : ZMod l)) := by
      ext <;> simp
    rw [e, ← hpw]
    calc b + (((ob.1 : ZMod l), (ob.2 : ZMod l)) - ((oa.1 : ZMod l), (oa.2 : ZMod l)) +
          ((p.1 : ZMod l), (p.2 : ZMod l)))
        = (b + ((ob.1 : ZMod l), (ob.2 : ZMod l))) - ((oa.1 : ZMod l), (oa.2 : ZMod l)) +
          ((p.1 : ZMod l), (p.2 : ZMod l)) := by abel
      _ = a + ((p.1 : ZMod l), (p.2 : ZMod l)) := by
        rw [hzb, ← hza]; abel

/-- The Vitali step: for `t > 0` and `4 Σ g ≤ t l²` the weak bound holds with constant `9`. -/
private lemma maximal_weak_large (g : Site l → ℝ) (hg : ∀ y, 0 ≤ g y) (t : ℝ) (ht : 0 < t)
    (hlarge : 4 * ∑ y, g y ≤ t * (l : ℝ) ^ 2) :
    t * ((Finset.univ.filter fun x => t < maximalFn g x).card : ℝ) ≤ 9 * ∑ y, g y := by
  classical
  set E : Finset (Site l) := Finset.univ.filter fun x => t < maximalFn g x with hE
  have hl' : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have hex : ∀ x, ∃ r : ℕ, x ∈ E → t < maximalBoxAvg g r x := by
    intro x
    by_cases hx : x ∈ E
    · have h : t < ⨆ r : ℕ, maximalBoxAvg g r x := (Finset.mem_filter.1 hx).2
      obtain ⟨r, hr⟩ := exists_lt_of_lt_ciSup h
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose rad hrad using hex
  have hsmall : ∀ x ∈ E, 2 * rad x + 1 < l := by
    intro x hx
    by_contra hcon
    have h1 := maximal_wrap g hg (rad x) (not_lt.1 hcon) x
    have h2 := hrad x hx
    have h3 : 4 / (l : ℝ) ^ 2 * ∑ y, g y ≤ t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact hlarge
    linarith
  have hτ : (1 : ℝ) < 1 + 1 / ((l : ℝ) + 1) := by
    have : (0 : ℝ) < 1 / ((l : ℝ) + 1) := by positivity
    linarith
  obtain ⟨u, huE, hudisj, hucov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun x => (maximal_box x (rad x) : Set (Site l))) (E : Set (Site l)) (fun x => (rad x : ℝ))
    (1 + 1 / ((l : ℝ) + 1)) hτ (fun a _ => Nat.cast_nonneg _) (l : ℝ)
    (fun a ha => by
      have := hsmall a ha
      exact_mod_cast (by omega : rad a ≤ l))
    (fun a _ => ⟨a, maximal_self_mem_box a (rad a)⟩)
  have hufin : u.Finite := Set.toFinite u
  set U : Finset (Site l) := hufin.toFinset with hU
  have hmemU : ∀ b, b ∈ U ↔ b ∈ u := fun b => hufin.mem_toFinset
  have hrle : ∀ a ∈ E, ∃ b ∈ u,
      (maximal_box a (rad a) ∩ maximal_box b (rad b)).Nonempty ∧ rad a ≤ rad b := by
    intro a ha
    obtain ⟨b, hb, hne, hδ⟩ := hucov a ha
    refine ⟨b, hb, ?_, ?_⟩
    · obtain ⟨z, hz1, hz2⟩ := hne
      exact ⟨z, Finset.mem_inter.2 ⟨hz1, hz2⟩⟩
    · have hbl := hsmall b (huE hb)
      have hb' : (rad b : ℝ) ≤ l := by exact_mod_cast (by omega : rad b ≤ l)
      have hlt : (rad a : ℝ) < rad b + 1 := by
        have h1 : (rad b : ℝ) / ((l : ℝ) + 1) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        calc (rad a : ℝ) ≤ (1 + 1 / ((l : ℝ) + 1)) * rad b := hδ
          _ = rad b + rad b / ((l : ℝ) + 1) := by ring
          _ < rad b + 1 := by linarith
      have : rad a < rad b + 1 := by exact_mod_cast hlt
      omega
  have hcover : E ⊆ U.biUnion fun b => maximal_box b (3 * rad b) := by
    intro a ha
    obtain ⟨b, hb, hne, hle⟩ := hrle a ha
    rw [Finset.mem_biUnion]
    exact ⟨b, (hmemU b).2 hb, maximal_box_subset hne hle (maximal_self_mem_box a (rad a))⟩
  have hcardE : E.card ≤ ∑ b ∈ U, (2 * (3 * rad b) + 1) ^ 2 :=
    calc E.card ≤ (U.biUnion fun b => maximal_box b (3 * rad b)).card := Finset.card_le_card hcover
      _ ≤ ∑ b ∈ U, (maximal_box b (3 * rad b)).card := Finset.card_biUnion_le
      _ ≤ ∑ b ∈ U, (2 * (3 * rad b) + 1) ^ 2 :=
        Finset.sum_le_sum fun b _ => maximal_box_card_le b (3 * rad b)
  have hcardR : (E.card : ℝ) ≤ 9 * ∑ b ∈ U, (2 * (rad b : ℝ) + 1) ^ 2 := by
    have h1 : (E.card : ℝ) ≤ ∑ b ∈ U, (((2 * (3 * rad b) + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hcardE
    refine h1.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have : (0 : ℝ) ≤ rad b := Nat.cast_nonneg _
    push_cast
    nlinarith
  have hwit : ∀ b ∈ U, t * (2 * (rad b : ℝ) + 1) ^ 2 ≤ maximalBoxSum g (rad b) b := by
    intro b hb
    have h := hrad b (huE ((hmemU b).1 hb))
    unfold maximalBoxAvg at h
    rw [lt_div_iff₀ (by positivity)] at h
    exact h.le
  have hdisj : (U : Set (Site l)).PairwiseDisjoint fun b => maximal_box b (rad b) := by
    intro b hb b' hb' hne
    rw [Function.onFun, ← Finset.disjoint_coe]
    exact hudisj ((hmemU b).1 hb) ((hmemU b').1 hb') hne
  have hsum : ∑ b ∈ U, maximalBoxSum g (rad b) b ≤ ∑ y, g y := by
    have e : ∀ b ∈ U, maximalBoxSum g (rad b) b = ∑ y ∈ maximal_box b (rad b), g y := fun b hb =>
      maximal_boxSum_eq g b (rad b) (by have := hsmall b (huE ((hmemU b).1 hb)); omega)
    rw [Finset.sum_congr rfl e, ← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hg y)
  calc t * (E.card : ℝ) ≤ t * (9 * ∑ b ∈ U, (2 * (rad b : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hcardR ht.le
    _ = 9 * ∑ b ∈ U, t * (2 * (rad b : ℝ) + 1) ^ 2 := by rw [← Finset.mul_sum]; ring
    _ ≤ 9 * ∑ b ∈ U, maximalBoxSum g (rad b) b := by
        gcongr with b hb
        exact hwit b hb
    _ ≤ 9 * ∑ y, g y := by linarith

/-- Weak `(1,1)` bound `t · #{M g > t} ≤ 9 Σ g` with a constant independent of `l`
(§6.1.1). -/
theorem maximal_weak (g : Site l → ℝ) (hg : ∀ y, 0 ≤ g y) (t : ℝ) :
    t * ((Finset.univ.filter fun x => t < maximalFn g x).card : ℝ) ≤ 9 * ∑ y, g y := by
  have hS : 0 ≤ ∑ y, g y := Finset.sum_nonneg fun y _ => hg y
  by_cases ht : t ≤ 0
  · have : t * ((Finset.univ.filter fun x => t < maximalFn g x).card : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ht (Nat.cast_nonneg _)
    linarith
  replace ht := not_le.1 ht
  by_cases hsmall : t * (l : ℝ) ^ 2 < 4 * ∑ y, g y
  · have hc : ((Finset.univ.filter fun x => t < maximalFn g x).card : ℝ) ≤ (l : ℝ) ^ 2 := by
      have h := Finset.card_le_univ (Finset.univ.filter fun x => t < maximalFn g x)
      rw [Fintype.card_prod, ZMod.card] at h
      have h' : ((Finset.univ.filter fun x => t < maximalFn g x).card : ℝ) ≤ (l : ℝ) * l := by
        exact_mod_cast h
      linarith [sq (l : ℝ)]
    nlinarith
  · exact maximal_weak_large g hg t ht (not_lt.1 hsmall)

/-- Truncated weak bound `t · #{M g > t} ≤ 18 Σ_{g > t/2} g` (§6.1.1). -/
theorem maximal_weak_trunc (g : Site l → ℝ) (hg : ∀ y, 0 ≤ g y) (t : ℝ) :
    t * ((Finset.univ.filter fun x => t < maximalFn g x).card : ℝ)
      ≤ 18 * ∑ y ∈ Finset.univ.filter (fun y => t / 2 < g y), g y := by
  have hS : 0 ≤ ∑ y ∈ Finset.univ.filter (fun y => t / 2 < g y), g y :=
    Finset.sum_nonneg fun y _ => hg y
  by_cases ht : t ≤ 0
  · have : t * ((Finset.univ.filter fun x => t < maximalFn g x).card : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ht (Nat.cast_nonneg _)
    linarith
  replace ht := not_le.1 ht
  set g₁ : Site l → ℝ := fun y => if t / 2 < g y then g y else 0 with hg₁
  set g₂ : Site l → ℝ := fun y => if t / 2 < g y then 0 else g y with hg₂
  have hsplit : g = g₁ + g₂ := by
    funext y
    simp only [hg₁, hg₂, Pi.add_apply]
    split_ifs <;> simp
  have hg₁nn : ∀ y, 0 ≤ g₁ y := fun y => by
    simp only [hg₁]; split_ifs <;> [exact hg y; exact le_rfl]
  have hg₂le : ∀ y, g₂ y ≤ t / 2 := fun y => by
    simp only [hg₂]; split_ifs with h
    · linarith
    · exact not_lt.1 h
  have hM₂ : ∀ x, maximalFn g₂ x ≤ t / 2 := fun x => maximal_le_bound g₂ (t / 2) hg₂le x
  have hsub : (Finset.univ.filter fun x => t < maximalFn g x) ⊆
      Finset.univ.filter fun x => t / 2 < maximalFn g₁ x := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := maximal_add_le g₁ g₂ x
    rw [← hsplit] at h
    have := hM₂ x
    linarith [hx.2]
  have hw := maximal_weak g₁ hg₁nn (t / 2)
  have hsum : ∑ y, g₁ y = ∑ y ∈ Finset.univ.filter (fun y => t / 2 < g y), g y := by
    rw [Finset.sum_filter]
  have hcard := Finset.card_le_card hsub
  have hcard' : ((Finset.univ.filter fun x => t < maximalFn g x).card : ℝ) ≤
      ((Finset.univ.filter fun x => t / 2 < maximalFn g₁ x).card : ℝ) := by exact_mod_cast hcard
  rw [hsum] at hw
  nlinarith

open MeasureTheory in
/-- Layer-cake step: if `t · #{M > t} ≤ 18 Σ_{2g > t} g` for every `t > 0`, then
`Σ M^p ≤ 18 · 2^{p−1} · p/(p − 1) · Σ g^p` for `p > 1`. -/
private lemma maximal_layer {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (M g : α → ℝ) (hM : ∀ x, 0 ≤ M x) (hg : ∀ x, 0 ≤ g x)
    {p : ℝ} (hp : 1 < p)
    (hweak : ∀ t : ℝ, 0 < t → t * (Finset.univ.filter fun x => t < M x).card ≤
      18 * ∑ x ∈ Finset.univ.filter (fun x => t < 2 * g x), g x) :
    ∑ x, M x ^ p ≤ 18 * 2 ^ (p - 1) * (p / (p - 1)) * ∑ x, g x ^ p := by
  set μ : Measure α := Measure.count with hμ
  set ν : Measure α := μ.withDensity (fun x => ENNReal.ofReal (g x)) with hν
  have hμx : ∀ x : α, μ {x} = 1 := fun x => Measure.count_singleton x
  have hνx : ∀ x : α, ν {x} = ENNReal.ofReal (g x) := fun x => by
    rw [hν, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton, hμx, mul_one]
  have hMnn : 0 ≤ᵐ[μ] M := ae_of_all _ fun x => hM x
  have hfnn : 0 ≤ᵐ[ν] (fun x => 2 * g x) := ae_of_all _ fun x => by
    have := hg x; simp only [Pi.zero_apply]; linarith
  have hmeasM : AEMeasurable M μ := (Measurable.of_discrete (f := M)).aemeasurable
  have hmeasf : AEMeasurable (fun x => 2 * g x) ν :=
    (Measurable.of_discrete (f := fun x => 2 * g x)).aemeasurable
  have h1 := lintegral_rpow_eq_lintegral_meas_lt_mul μ hMnn hmeasM (by linarith : 0 < p)
  have h2 := lintegral_rpow_eq_lintegral_meas_lt_mul ν hfnn hmeasf (by linarith : 0 < p - 1)
  rw [lintegral_fintype] at h1 h2
  simp only [hμx, hνx, mul_one] at h1 h2
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), μ {a | t < M a} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal 18 * (ν {a | t < 2 * g a} * ENNReal.ofReal (t ^ (p - 1 - 1))) := by
    intro t ht
    have ht : 0 < t := ht
    have hsetM : {a | t < M a} = ((Finset.univ.filter fun x => t < M x : Finset α) : Set α) := by
      ext a; simp
    have hsetg : {a | t < 2 * g a} =
        ((Finset.univ.filter fun x => t < 2 * g x : Finset α) : Set α) := by
      ext a; simp
    rw [hsetM, hsetg, Measure.count_apply_finset, hν, withDensity_apply _ (Finset.measurableSet _),
      lintegral_finset]
    simp only [hμx, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hg x), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Finset.sum_nonneg fun x _ => hg x),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 18)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : t ^ (p - 1) = t * t ^ (p - 1 - 1) := by
      rw [← Real.rpow_one_add' ht.le (by linarith)]; ring_nf
    rw [e, ← mul_assoc, mul_comm ((Finset.univ.filter fun x => t < M x).card : ℝ) t]
    have := hweak t ht
    calc t * ((Finset.univ.filter fun x => t < M x).card : ℝ) * t ^ (p - 1 - 1)
        ≤ 18 * (∑ x ∈ Finset.univ.filter (fun x => t < 2 * g x), g x) * t ^ (p - 1 - 1) :=
          mul_le_mul_of_nonneg_right this (Real.rpow_nonneg ht.le _)
      _ = _ := by ring
  have hint := setLIntegral_mono' (μ := volume) measurableSet_Ioi hpt
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hint
  have hsum1 : ∑ x, ENNReal.ofReal (M x ^ p) = ENNReal.ofReal (∑ x, M x ^ p) :=
    (ENNReal.ofReal_sum_of_nonneg fun x _ => Real.rpow_nonneg (hM x) _).symm
  have hsum2 : ∑ x, ENNReal.ofReal ((2 * g x) ^ (p - 1)) * ENNReal.ofReal (g x) =
      ENNReal.ofReal (∑ x, g x * (2 * g x) ^ (p - 1)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hg x)
      (Real.rpow_nonneg (by linarith [hg x]) _)]
    exact Finset.sum_congr rfl fun x _ => by
      rw [mul_comm, ENNReal.ofReal_mul (hg x)]
  rw [hsum1] at h1
  rw [hsum2] at h2
  have key : ENNReal.ofReal (p - 1) * ENNReal.ofReal (∑ x, M x ^ p) ≤
      ENNReal.ofReal 18 * ENNReal.ofReal p * ENNReal.ofReal (∑ x, g x * (2 * g x) ^ (p - 1)) := by
    rw [h1, h2]
    calc ENNReal.ofReal (p - 1) * (ENNReal.ofReal p *
          ∫⁻ t in Set.Ioi 0, μ {a | t < M a} * ENNReal.ofReal (t ^ (p - 1)))
        ≤ ENNReal.ofReal (p - 1) * (ENNReal.ofReal p * (ENNReal.ofReal 18 *
          ∫⁻ t in Set.Ioi 0, ν {a | t < 2 * g a} * ENNReal.ofReal (t ^ (p - 1 - 1)))) := by
          gcongr
      _ = _ := by ring
  rw [← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ p - 1),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 18),
    ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 18 * p),
    ENNReal.ofReal_le_ofReal_iff (by
      have : 0 ≤ ∑ x, g x * (2 * g x) ^ (p - 1) :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hg x) (Real.rpow_nonneg (by linarith [hg x]) _)
      positivity)] at key
  have hterm : ∀ x, g x * (2 * g x) ^ (p - 1) = 2 ^ (p - 1) * g x ^ p := by
    intro x
    rcases (hg x).eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith)]; simp
    · rw [Real.mul_rpow (by norm_num) h.le, Real.rpow_sub_one h.ne']
      field_simp
  simp only [hterm, ← Finset.mul_sum] at key
  have e : 18 * 2 ^ (p - 1) * (p / (p - 1)) * ∑ x, g x ^ p =
      (18 * p * (2 ^ (p - 1) * ∑ x, g x ^ p)) / (p - 1) := by
    field_simp
  rw [e, le_div_iff₀ (by linarith)]
  linarith

/-- Strong `(p,p)` bound `Σ (M g)^p ≤ 9 · 2^p · p/(p − 1) · Σ g^p` for real `p > 1`, with a
constant independent of `l` (§6.1.1). -/
theorem maximal_strong (g : Site l → ℝ) (hg : ∀ y, 0 ≤ g y) (p : ℝ) (hp : 1 < p) :
    ∑ x, maximalFn g x ^ p ≤ 9 * 2 ^ p * (p / (p - 1)) * ∑ x, g x ^ p := by
  have h := maximal_layer (maximalFn g) g (maximal_nonneg g hg) hg hp (fun t _ => by
    have h := maximal_weak_trunc g hg t
    have hset : (Finset.univ.filter fun y => t / 2 < g y) =
        Finset.univ.filter fun y => t < 2 * g y := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro h <;> linarith
    rw [hset] at h
    exact h)
  have e : 18 * (2 : ℝ) ^ (p - 1) = 9 * 2 ^ p := by
    rw [Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
  rwa [e] at h

/-- The `L²` bound `Σ (M g)² ≤ 72 Σ g²` of §6.1.1, used in §6.2.2. -/
theorem maximal_l2 (g : Site l → ℝ) (hg : ∀ y, 0 ≤ g y) :
    ∑ x, maximalFn g x ^ 2 ≤ 72 * ∑ x, g x ^ 2 := by
  have h := maximal_strong g hg 2 (by norm_num)
  simp only [Real.rpow_two] at h
  norm_num at h
  exact h

end Anderson2D.Spatial
