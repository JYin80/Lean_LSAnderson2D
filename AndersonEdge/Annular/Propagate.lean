module

public import AndersonEdge.Annular.Cutoff
public import AndersonEdge.Annular.PointTest
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Propagation from an annulus

(21.2) [eq:W26] for one gauge and one field with the properties `NearFree`, §21.6
[sub:propagate-6].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Annular

/-- The cutoff of §21.6 [sub:propagate-6]: one through radius `r - 1` about `a`, zero beyond
`r + 1`. -/
def ringCut {N : ℕ} [NeZero N] (h : ℝ) (a : Site N) (r : ℝ) (x : Site N) : ℝ :=
  max 0 (min 1 ((r + 1 - h * torusDist a x) / 2))

/-- The collar of the cutoff with one more layer on each side (§21.6 [sub:propagate-6]). -/
def collar {N : ℕ} [NeZero N] (h : ℝ) (a : Site N) (r : ℝ) : Finset (Site N) :=
  Finset.univ.filter fun x => r - 1 - h ≤ h * torusDist a x ∧ h * torusDist a x ≤ r + 1 + h

/-! ### Distances and balls on the torus -/

section Torus

variable {N : ℕ} [NeZero N]

/-- The torus distance through the centred coordinates of the difference. -/
private lemma propagate_dist (a x : Site N) :
    torusDist a x = max (x.1 - a.1).valMinAbs.natAbs (x.2 - a.2).valMinAbs.natAbs := by
  have key : ∀ s t : ZMod N, cyclicDist s t = (t - s).valMinAbs.natAbs := by
    intro s t
    rw [← neg_sub s t, ZMod.natAbs_valMinAbs_neg, cyclicDist, ZMod.valMinAbs_natAbs_eq_min,
      ← neg_sub s t, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  rw [torusDist, key, key]

/-- The torus distance is symmetric. -/
private lemma propagate_symm (a x : Site N) : torusDist a x = torusDist x a := by
  rw [propagate_dist, propagate_dist, ← neg_sub a.1, ← neg_sub a.2, ZMod.natAbs_valMinAbs_neg,
    ZMod.natAbs_valMinAbs_neg]

/-- The torus distance satisfies the triangle inequality. -/
private lemma propagate_tri (a y x : Site N) : torusDist a x ≤ torusDist a y + torusDist y x := by
  have key : ∀ s t w : ZMod N, (w - s).valMinAbs.natAbs ≤
      (t - s).valMinAbs.natAbs + (w - t).valMinAbs.natAbs := fun s t w => by
    have h1 := (ZMod.natAbs_valMinAbs_add_le (t - s) (w - t)).trans (Int.natAbs_add_le _ _)
    rwa [show t - s + (w - t) = w - s by ring] at h1
  rw [propagate_dist, propagate_dist, propagate_dist]
  have h1 := key a.1 y.1 x.1
  have h2 := key a.2 y.2 x.2
  omega

/-- The scaled form of the triangle inequality. -/
private lemma propagate_tri_real {h : ℝ} (hh : 0 ≤ h) (a y x : Site N) :
    h * torusDist a x ≤ h * torusDist a y + h * torusDist y x := by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast propagate_tri a y x) hh

/-- A unit step changes the scaled torus distance by at most the mesh. -/
private lemma propagate_near {h : ℝ} (hh : 0 ≤ h) (a x e : Site N)
    (he : e = (1, 0) ∨ e = (0, 1)) : h * torusDist a (x + e) ≤ h * torusDist a x + h ∧
      h * torusDist a x ≤ h * torusDist a (x + e) + h := by
  have one : (1 : ZMod N).valMinAbs.natAbs ≤ 1 := by
    have h1 := ZMod.natAbs_min_of_le_div_two N _ 1 (ZMod.coe_valMinAbs ((1 : ℤ) : ZMod N))
      (ZMod.natAbs_valMinAbs_le _)
    simpa using h1
  have h1 : torusDist x (x + e) ≤ 1 := by
    rw [propagate_dist]
    rcases he with rfl | rfl <;> simpa using one
  have h2 : h * (torusDist x (x + e) : ℝ) ≤ h * 1 :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hh
  have h3 := propagate_tri_real hh a x (x + e)
  have h4 := propagate_tri_real hh a (x + e) x
  rw [propagate_symm (x + e) x] at h4
  constructor <;> linarith

/-- The scaled first centred coordinate is at most the scaled distance. -/
private lemma propagate_cen {h : ℝ} (hh : 0 ≤ h) (o x : Site N) :
    h * |((Packet.cen (x - o)).1 : ℝ)| ≤ h * torusDist o x := by
  have h1 : (Packet.cen (x - o)).1.natAbs ≤ torusDist o x := by
    rw [propagate_dist]
    exact le_max_left _ _
  refine mul_le_mul_of_nonneg_left ?_ hh
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h1

/-- The centred representative of an integer is not larger than the integer. -/
private lemma propagate_abs_cast (k : ℤ) : (k : ZMod N).valMinAbs.natAbs ≤ k.natAbs :=
  ZMod.natAbs_min_of_le_div_two N _ k (ZMod.coe_valMinAbs (k : ZMod N))
    (ZMod.natAbs_valMinAbs_le _)

/-- The mass of a ball from above. -/
private lemma propagate_ball_le (z : Site N) {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) :
    h ^ 2 * ((Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r).card : ℝ) ≤
      (2 * r + h) ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊r / h⌋₊ := ⟨_, rfl⟩
  have hnr : h * n ≤ r := by
    have h1 : (n : ℝ) ≤ r / h := hn ▸ Nat.floor_le (by positivity)
    rwa [le_div_iff₀' hh] at h1
  have hsub : (Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r) ⊆
      (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).image
        fun p => (z.1 + (p.1 : ZMod N), z.2 + (p.2 : ZMod N)) := by
    intro y hy
    have h1 : torusDist z y ≤ n := by
      rw [hn]
      exact Nat.le_floor ((le_div_iff₀' hh).mpr (Finset.mem_filter.mp hy).2)
    rw [propagate_dist] at h1
    refine Finset.mem_image.mpr ⟨((y.1 - z.1).valMinAbs, (y.2 - z.2).valMinAbs),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩, ?_⟩
    simp only [ZMod.coe_valMinAbs, add_sub_cancel]
  have h2 : (Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r).card ≤
      (2 * n + 1) * (2 * n + 1) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
    have h3 : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
    rw [Finset.card_product, Int.card_Icc, h3]
  have h3 : ((Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r).card : ℝ) ≤
      (2 * n + 1) * (2 * n + 1) := by exact_mod_cast h2
  calc _ ≤ h ^ 2 * ((2 * n + 1) * (2 * n + 1)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = (2 * (h * n) + h) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- The mass of a ball from below, also for a ball of one site. -/
private lemma propagate_ball_ge (z : Site N) {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r)
    (hN : r < h * N) :
    r ^ 2 ≤ h ^ 2 * ((Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r).card : ℝ) := by
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊r / h⌋₊ := ⟨_, rfl⟩
  have hnr : h * n ≤ r := by
    have h1 : (n : ℝ) ≤ r / h := hn ▸ Nat.floor_le (by positivity)
    rwa [le_div_iff₀' hh] at h1
  have hnr' : r ≤ h * (n + 1) := by
    have h1 : r / h < n + 1 := hn ▸ Nat.lt_floor_add_one _
    exact ((div_lt_iff₀' hh).mp h1).le
  have hnN : n < N := by
    have h1 : (n : ℝ) < N := lt_of_mul_lt_mul_left (hnr.trans_lt hN) hh.le
    exact_mod_cast h1
  have cast_inj : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1),
      (i : ZMod N) = j → i = j := by
    intro i hi j hj hij
    have h1 := congrArg ZMod.val hij
    rw [Finset.mem_range] at hi hj
    rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at h1
  have hcard : (n + 1) * (n + 1) ≤
      (Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r).card := by
    have h1 : (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).card = (n + 1) * (n + 1) := by
      rw [Finset.card_product, Finset.card_range]
    rw [← h1]
    refine Finset.card_le_card_of_injOn
      (fun p => (z.1 + (p.1 : ZMod N), z.2 + (p.2 : ZMod N))) ?_ ?_
    · intro p hp
      obtain ⟨h2, h3⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
      rw [Finset.mem_range] at h2 h3
      have h4 : torusDist z (z.1 + (p.1 : ZMod N), z.2 + (p.2 : ZMod N)) ≤ n := by
        rw [propagate_dist]
        simp only [add_sub_cancel_left]
        have h5 := propagate_abs_cast (N := N) p.1
        have h6 := propagate_abs_cast (N := N) p.2
        rw [Int.cast_natCast, Int.natAbs_natCast] at h5 h6
        omega
      have h5 : (torusDist z (z.1 + (p.1 : ZMod N), z.2 + (p.2 : ZMod N)) : ℝ) ≤ n := by
        exact_mod_cast h4
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mul_le_mul_of_nonneg_left h5 hh.le).trans hnr⟩)
    · intro p hp p' hp' he
      obtain ⟨h2, h3⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
      obtain ⟨h2', h3'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp')
      obtain ⟨e1, e2⟩ := Prod.mk.inj he
      exact Prod.ext (cast_inj _ h2 _ h2' (add_left_cancel e1))
        (cast_inj _ h3 _ h3' (add_left_cancel e2))
  have h1 : ((n : ℝ) + 1) * (n + 1) ≤
      ((Finset.univ.filter fun y : Site N => h * torusDist z y ≤ r).card : ℝ) := by
    exact_mod_cast hcard
  calc r ^ 2 ≤ (h * (n + 1)) ^ 2 := pow_le_pow_left₀ hr hnr' 2
    _ = h ^ 2 * ((n + 1) * (n + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- A sum over balls with centres in `A`, counted by the sites. -/
private lemma propagate_exchange (h t : ℝ) (A B : Finset (Site N)) (F : Site N → ℝ)
    (hAB : ∀ c ∈ A, ∀ x, h * torusDist c x ≤ t → x ∈ B) :
    ∑ c ∈ A, ∑ x with h * torusDist c x ≤ t, F x =
      ∑ x ∈ B, ((A.filter fun c => h * torusDist x c ≤ t).card : ℝ) * F x := by
  rw [Finset.sum_comm' (t' := B) (s' := fun x => A.filter fun c => h * torusDist x c ≤ t)]
  · exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_const, nsmul_eq_mul]
  · intro c x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, propagate_symm x c]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, hAB c h1 x h2⟩, fun h1 => h1.1⟩

/-- The balls of radius `t` with centres in `A` cover a site at most `(2t + h)²/h²` times. -/
private lemma propagate_cover_le {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (A B : Finset (Site N))
    {F : Site N → ℝ} (hF : ∀ x, 0 ≤ F x) (hAB : ∀ c ∈ A, ∀ x, h * torusDist c x ≤ t → x ∈ B) :
    h ^ 2 * ∑ c ∈ A, ∑ x with h * torusDist c x ≤ t, F x ≤ (2 * t + h) ^ 2 * ∑ x ∈ B, F x := by
  rw [propagate_exchange h t A B F hAB, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (propagate_ball_le x hh ht)) (hF x)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))

/-- The balls of radius `t` with centres in `A` cover a site of `B` at least `t²/h²` times, if they
are the balls of all centres within `t` of `B`. -/
private lemma propagate_cover_ge {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (htN : t < h * N)
    (A B : Finset (Site N)) {F : Site N → ℝ} (hF : ∀ x, 0 ≤ F x)
    (hBA : ∀ x ∈ B, ∀ c, h * torusDist x c ≤ t → c ∈ A) :
    t ^ 2 * ∑ x ∈ B, F x ≤ h ^ 2 * ∑ c ∈ A, ∑ x with h * torusDist c x ≤ t, F x := by
  rw [propagate_exchange h t A Finset.univ F fun _ _ x _ => Finset.mem_univ x]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ B) fun x _ _ => mul_nonneg (Nat.cast_nonneg _) (hF x)) (sq_nonneg h))
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have h1 : (A.filter fun c => h * torusDist x c ≤ t) =
      Finset.univ.filter fun c => h * torusDist x c ≤ t := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h2 => h2.2, fun h2 => ⟨hBA x hx c h2, h2⟩⟩
  rw [h1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (propagate_ball_ge x hh ht htN) (hF x)

/-- The box of §21.5 [sub:propagate-5] has mass of order one: it contains a ball of radius `1/64`
about a site at distance about `1/8` from `z`. -/
private lemma propagate_box {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 200) (hN : 8 ≤ h * N)
    (z : Site N) : (1 / 64 : ℝ) ^ 2 ≤ h ^ 2 * ((bumpBox h z).card : ℝ) := by
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊1 / 8 / h⌋₊ := ⟨_, rfl⟩
  have hn1 : h * n ≤ 1 / 8 := by
    have h1 : (n : ℝ) ≤ 1 / 8 / h := hn ▸ Nat.floor_le (by positivity)
    rwa [le_div_iff₀' hh] at h1
  have hn2 : 1 / 8 - h ≤ h * n := by
    have h1 : 1 / 8 / h < n + 1 := hn ▸ Nat.lt_floor_add_one _
    have h2 := (div_lt_iff₀' hh).mp h1
    linarith
  refine (propagate_ball_ge (z + ((n : ZMod N), 0)) hh (by norm_num) (by linarith)).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg h))
  refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
  have hx1 := (Finset.mem_filter.mp hx).2
  obtain ⟨j, hj⟩ : ∃ j, j = (x.1 - (z.1 + n)).valMinAbs := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = (x.2 - z.2).valMinAbs := ⟨_, rfl⟩
  have hd : torusDist (z + ((n : ZMod N), 0)) x = max j.natAbs l.natAbs := by
    rw [propagate_dist, hj, hl]
    simp only [Prod.fst_add, Prod.snd_add, add_zero]
  have habs : ∀ i : ℤ, i.natAbs ≤ max j.natAbs l.natAbs → |h * i| ≤ 1 / 64 := fun i hi => by
    have h1 : |(i : ℝ)| ≤ (max j.natAbs l.natAbs : ℕ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact Nat.cast_le.mpr hi
    rw [abs_mul, abs_of_pos hh]
    rw [hd] at hx1
    exact (mul_le_mul_of_nonneg_left h1 hh.le).trans hx1
  have hj1 := abs_le.mp (habs j (le_max_left _ _))
  have hl1 := habs l (le_max_right _ _)
  have hcen : (x.1 - z.1).valMinAbs = n + j := by
    have h1 : |h * (((n : ℤ) + j : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [mul_add, abs_lt]
      constructor <;> linarith [hj1.1, hj1.2, mul_nonneg hh.le (Nat.cast_nonneg (α := ℝ) n)]
    have h2 : |(((n : ℤ) + j : ℤ) : ℝ)| * 2 < N := by
      rw [abs_mul, abs_of_pos hh] at h1
      refine lt_of_mul_lt_mul_left (a := h) ?_ hh.le
      linarith
    have h3 : |((n : ℤ) + j) * 2| < (N : ℤ) := by
      rw [abs_mul, abs_two]
      exact_mod_cast h2
    obtain ⟨h4, h5⟩ := abs_lt.mp h3
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨?_, h4, h5.le⟩
    rw [Int.cast_add, Int.cast_natCast, hj, ZMod.coe_valMinAbs]
    ring
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  simp only [Packet.cen, Prod.fst_sub, Prod.snd_sub, hcen, ← hl]
  push_cast
  rw [mul_add]
  exact ⟨by linarith [hj1.1], by linarith [hj1.2], hl1.trans_lt (by norm_num)⟩

end Torus

/-! ### The cutoff -/

section Cutoff

variable {N : ℕ} [NeZero N]

/-- The cutoff takes values in `[0, 1]`. -/
private lemma propagate_cut_abs (h : ℝ) (a : Site N) (r : ℝ) (x : Site N) :
    0 ≤ ringCut h a r x ∧ ringCut h a r x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The cutoff is one through radius `r - 1`. -/
private lemma propagate_cut_one {h : ℝ} {a : Site N} {r : ℝ} {x : Site N}
    (hx : h * torusDist a x ≤ r - 1) : ringCut h a r x = 1 := by
  rw [ringCut, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The cutoff is zero from radius `r + 1` on. -/
private lemma propagate_cut_zero {h : ℝ} {a : Site N} {r : ℝ} {x : Site N}
    (hx : r + 1 ≤ h * torusDist a x) : ringCut h a r x = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

end Cutoff

/-- The differences of the cutoff are at most `h` and vanish off the collar
(§21.6 [sub:propagate-6]). -/
theorem ringCut_diff {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) (a : Site N) (r : ℝ) (x e : Site N)
    (he : e = (1, 0) ∨ e = (0, 1)) : |ringCut h a r (x + e) - ringCut h a r x| ≤ h ∧
      (ringCut h a r (x + e) ≠ ringCut h a r x → x ∈ collar h a r ∧ x + e ∈ collar h a r) := by
  obtain ⟨h1, h2⟩ := propagate_near hh.le a x e he
  constructor
  · obtain ⟨s, hs⟩ : ∃ s, s = h * (torusDist a x : ℝ) := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = h * (torusDist a (x + e) : ℝ) := ⟨_, rfl⟩
    rw [← hs, ← ht] at h1 h2
    have h3 := abs_max_sub_max_le_abs (min 1 ((r + 1 - t) / 2)) (min 1 ((r + 1 - s) / 2)) 0
    have h4 := abs_min_sub_min_le_max 1 ((r + 1 - t) / 2) 1 ((r + 1 - s) / 2)
    have h5 : |(r + 1 - t) / 2 - (r + 1 - s) / 2| ≤ h := by
      rw [abs_le]
      constructor <;> linarith
    rw [ringCut, ringCut, ← hs, ← ht, max_comm 0, max_comm 0]
    refine h3.trans (h4.trans (max_le ?_ h5))
    rw [sub_self, abs_zero]
    exact hh.le
  · intro hne
    have h3 : ¬(h * torusDist a x ≤ r - 1 ∧ h * torusDist a (x + e) ≤ r - 1) := fun h4 =>
      hne (by rw [propagate_cut_one h4.1, propagate_cut_one h4.2])
    have h4 : ¬(r + 1 ≤ h * torusDist a x ∧ r + 1 ≤ h * torusDist a (x + e)) := fun h5 =>
      hne (by rw [propagate_cut_zero h5.1, propagate_cut_zero h5.2])
    simp only [collar, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> by_contra h5 <;> rw [not_le] at h5
    · exact h3 ⟨by linarith, by linarith⟩
    · exact h4 ⟨by linarith, by linarith⟩
    · exact h3 ⟨by linarith, by linarith⟩
    · exact h4 ⟨by linarith, by linarith⟩

/-! ### The collar -/

section Collar

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `v = e^Y (e^{-Y} v)`. -/
private lemma propagate_regauge (Y : Site N → ℝ) (v : Site N → ℂ) (x : Site N) :
    (Real.exp (Y x) : ℂ) * unGauge Y v x = v x := by
  rw [unGauge, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul]

/-- `e^t ≤ 2` for `t ≤ 1/2`. -/
private lemma propagate_exp {t : ℝ} (ht : |t| ≤ 1 / 2) : Real.exp t ≤ 2 := by
  have h1 := (abs_le.mp (Real.abs_exp_sub_one_le (ht.trans (by norm_num)))).2
  linarith

/-- The squared norm on a ring is not negative. -/
private lemma propagate_ring_nonneg (h : ℝ) (a : Site N) (r₁ r₂ : ℝ) (f : Site N → ℂ) :
    0 ≤ ringSq h a r₁ r₂ f :=
  mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The squared norm on a ball is not negative. -/
private lemma propagate_ball_nonneg (h : ℝ) (a : Site N) (r : ℝ) (f : Site N → ℂ) :
    0 ≤ ballSq h a r f :=
  mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Collar

/-- The bound of `e^{-Y} v` and of its first differences on the collar by the data of (21.2)
[eq:W26], from (21.1) [eq:W25] on a cover (§21.6 [sub:propagate-6]). -/
theorem collar_le (K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (ε h m₀ m : ℝ)
    (Y Z q : Site N → ℝ), NearFree K ε h m₀ m Y Z q → ε ≤ 1 / 2 → ∀ (a : Site N) (r : ℝ)
    (v f : Site N → ℂ), 10 ≤ r → 8 * r ≤ h * N →
    (∀ x, r - 3 ≤ h * torusDist a x → h * torusDist a x ≤ r + 3 → annPen h 1 m₀ Z v x = f x) →
    h ^ 2 * (∑ x ∈ collar h a r, ‖unGauge Y v x‖ ^ 2) + bondSq (collar h a r) (unGauge Y v) ≤
      C * ringNorm h a r v f ^ 2 := by
  obtain ⟨C₀, hC₀, H⟩ := interior_gauge
  obtain ⟨M, hM⟩ : ∃ M, M = C₀ * max K 1 ^ (3 / 2 : ℝ) := ⟨_, rfl⟩
  refine ⟨3 + 160 * M ^ 2, by positivity, ?_⟩
  intro N _ ε h m₀ m Y Z q hF hε a r v f hr hrN hv
  have hh := hF.h_pos
  have hh' := hF.h_le
  obtain ⟨w, hw⟩ : ∃ w, w = unGauge Y v := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ringSq h a (r - 3) (r + 3) v := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ballSq h a (r + 4) f := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ propagate_ring_nonneg _ _ _ _ _
  have hP0 : 0 ≤ P := hP ▸ propagate_ball_nonneg _ _ _ _
  have hD : V + P ≤ ringNorm h a r v f ^ 2 := by
    rw [ringNorm, ← hV, ← hP, add_sq, Real.sq_sqrt hV0, Real.sq_sqrt hP0]
    have : 0 ≤ 2 * Real.sqrt V * Real.sqrt P := by positivity
    linarith
  -- the function itself
  have hmass : h ^ 2 * (∑ x ∈ collar h a r, ‖w x‖ ^ 2) ≤ 3 * V := by
    rw [hV, ringSq, mul_left_comm (3 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun x => 3 * ‖v x‖ ^ 2) fun x _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => by positivity)
    · have h1 : Real.exp (-Y x) ^ 2 ≤ 3 := by
        have h2 := abs_le.mp ((hF.sup x).trans hε)
        rw [← Real.exp_natCast_mul]
        exact (Real.exp_le_exp.mpr (by push_cast; linarith [h2.1])).trans Real.exp_one_lt_three.le
      rw [hw, unGauge, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    · have h1 := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [h1.1], by linarith [h1.2]⟩
  -- the first differences, from the balls of radius `1/2` and `1` about the sites near the collar
  obtain ⟨A, hA⟩ : ∃ A : Finset (Site N), A = Finset.univ.filter fun x =>
      r - 3 / 2 - h ≤ h * torusDist a x ∧ h * torusDist a x ≤ r + 3 / 2 + h := ⟨_, rfl⟩
  have hnear : ∀ c ∈ A, ∀ x, h * torusDist c x ≤ 1 →
      r - 3 ≤ h * torusDist a x ∧ h * torusDist a x ≤ r + 3 := by
    intro c hc x hx
    rw [hA] at hc
    have h1 := (Finset.mem_filter.mp hc).2
    have h2 := propagate_tri_real hh.le a c x
    have h3 := propagate_tri_real hh.le a x c
    rw [propagate_symm x c] at h3
    constructor <;> linarith [h1.1, h1.2]
  have hgrad : ∀ c ∈ A, ballGrad h c (1 / 2) w ≤
      M ^ 2 * (8 * ballSq h c 1 v + 1 / 2 * ballSq h c 1 f) := by
    intro c hc
    have h1 := (H N h (1 / 2) (max K 1) m₀ Y Z q v f c hh (by linarith) (by norm_num) hF.side
      (le_max_right _ _) (fun y => (hF.sup y).trans (by linarith))
      (fun b => (hF.grad b).trans (le_max_left _ _)) (fun b => (hF.pot b).trans (le_max_left _ _))
      hF.bond fun y hy => by
        obtain ⟨h2, h3⟩ := hnear c hc y (by linarith)
        exact hv y h2 h3).grad
    rw [← hM, ← hw, dataNorm, show (2 : ℝ) * (1 / 2) = 1 by norm_num, mul_pow] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg M))
    have h2 := Real.sq_sqrt (propagate_ball_nonneg h c 1 v)
    have h3 := Real.sq_sqrt (propagate_ball_nonneg h c 1 f)
    nlinarith [sq_nonneg (2 * Real.sqrt (ballSq h c 1 v) - 1 / 2 * Real.sqrt (ballSq h c 1 f))]
  obtain ⟨G, hG⟩ : ∃ G : Site N → ℝ, G = fun x =>
      ‖w (x + (1, 0)) - w x‖ ^ 2 + ‖w (x + (0, 1)) - w x‖ ^ 2 := ⟨_, rfl⟩
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    rw [hG]
    positivity
  have hbond : bondSq (collar h a r) w ≤ ∑ x ∈ collar h a r, G x := by
    rw [hG]
    refine Finset.sum_le_sum fun x _ => add_le_add ?_ ?_ <;> split_ifs <;>
      first | exact le_rfl | positivity
  have h1 := propagate_cover_ge hh (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith) A (collar h a r)
    hG0 fun x hx c hc => by
      have h1 := (Finset.mem_filter.mp hx).2
      have h2 := propagate_tri_real hh.le a c x
      have h3 := propagate_tri_real hh.le a x c
      rw [propagate_symm c x] at h2
      rw [hA]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [h1.1], by linarith [h1.2]⟩
  have h2 : ∑ c ∈ A, ∑ x with h * torusDist c x ≤ 1 / 2, G x ≤
      M ^ 2 * (8 * (∑ c ∈ A, ballSq h c 1 v) + 1 / 2 * ∑ c ∈ A, ballSq h c 1 f) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, hG]
    exact Finset.sum_le_sum hgrad
  have h5 : (2 * 1 + h) ^ 2 ≤ 5 :=
    (pow_le_pow_left₀ (by linarith) (show 2 * 1 + h ≤ 2 * 1 + 1 / 200 by linarith) 2).trans
      (by norm_num)
  have cover : ∀ (B : Finset (Site N)) (g : Site N → ℂ),
      (∀ c ∈ A, ∀ x, h * torusDist c x ≤ 1 → x ∈ B) →
      h ^ 2 * ∑ c ∈ A, ballSq h c 1 g ≤ 5 * (h ^ 2 * ∑ x ∈ B, ‖g x‖ ^ 2) := by
    intro B g hB
    have h3 := propagate_cover_le hh zero_le_one A B (F := fun x => h ^ 2 * ‖g x‖ ^ 2)
      (fun x => by positivity) hB
    simp only [ballSq, ← Finset.mul_sum] at h3 ⊢
    exact h3.trans (mul_le_mul_of_nonneg_right h5
      (mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have h3 := cover (Finset.univ.filter fun x => r - 3 ≤ h * torusDist a x ∧
    h * torusDist a x ≤ r + 3) v fun c hc x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnear c hc x hx⟩
  have h4 := cover (Finset.univ.filter fun x => h * torusDist a x ≤ r + 4) f fun c hc x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [(hnear c hc x hx).2]⟩
  rw [← ringSq, ← hV] at h3
  rw [← ballSq, ← hP] at h4
  have h6 : (1 / 2 : ℝ) ^ 2 * ∑ x ∈ collar h a r, G x ≤ M ^ 2 * (40 * (V + P)) := by
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg h)).trans ?_)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg M)
    linarith
  rw [← hw]
  have h7 := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 3 + 160 * M ^ 2)
  have h8 : 0 ≤ M ^ 2 := sq_nonneg M
  linarith

/-! ### The cut equation -/

section CutEquation

variable {N : ℕ} [NeZero N]

/-- The weight is positive for the parameters of `NearFree`. -/
private lemma propagate_pos {K ε h m₀ m : ℝ} {Y Z q : Site N → ℝ}
    (hF : NearFree K ε h m₀ m Y Z q) (k : Site N) : 0 < tiltW h 1 m k := by
  obtain ⟨A, hA, HA⟩ := countWeight_tilt
  have hR : 1 ≤ h * N := by linarith [hF.side]
  have hw := HA N h m hF.h_pos (hF.h_le.trans (by norm_num)) hR hF.m_ge hF.m_le
  exact (inv_pos.mpr (mul_pos hA (by linarith))).trans_le (hw.lower k)

/-- The dual norm of a sum. -/
private lemma propagate_dual_add {h m : ℝ} (hpos : ∀ k : Site N, 0 < tiltW h 1 m k) (c : ℂ)
    (φ : Site N → ℂ) {F : Site N → ℂ} {B : ℝ} (hB : dualNorm h m F ≤ B) (G : Site N → ℂ)
    (hG : ∀ x, G x = c * φ x + F x) :
    dualNorm h m G ≤ 2 * (‖c‖ * dualNorm h m φ + B) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right hB _) zero_le_two)
  have hhat : ∀ k, gridHat G k = c * gridHat φ k + gridHat F k := fun k => by
    simp only [gridHat, hG, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun x _ => ?_) rfl
    ring
  have h0 : ∀ g : Site N → ℂ, 0 ≤ wForm (h * N) (fun k => (tiltW h 1 m k)⁻¹) g := fun g =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (inv_pos.mpr (hpos k)).le (sq_nonneg _))
  have h1 : wForm (h * N) (fun k => (tiltW h 1 m k)⁻¹) G ≤
      2 * (‖c‖ ^ 2 * wForm (h * N) (fun k => (tiltW h 1 m k)⁻¹) φ +
        wForm (h * N) (fun k => (tiltW h 1 m k)⁻¹) F) := by
    have e : 2 * (‖c‖ ^ 2 * wForm (h * N) (fun k => (tiltW h 1 m k)⁻¹) φ +
        wForm (h * N) (fun k => (tiltW h 1 m k)⁻¹) F) = (h * N) ^ 2 * ∑ k, (tiltW h 1 m k)⁻¹ *
          (2 * (‖c‖ ^ 2 * ‖gridHat φ k‖ ^ 2 + ‖gridHat F k‖ ^ 2)) := by
      simp only [wForm, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, wForm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (hpos k)).le) (sq_nonneg _)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (c * gridHat φ k) (gridHat F k)) 2
    rw [norm_mul] at h2
    rw [hhat]
    nlinarith [sq_nonneg (‖c‖ * ‖gridHat φ k‖ - ‖gridHat F k‖)]
  have h2 : 0 ≤ dualNorm h m φ := Real.sqrt_nonneg _
  have h3 : 0 ≤ dualNorm h m F := Real.sqrt_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨by positivity, h1.trans ?_⟩
  rw [← Real.sq_sqrt (h0 φ), ← Real.sq_sqrt (h0 F), ← dualNorm, ← dualNorm]
  nlinarith [sq_nonneg (‖c‖ * dualNorm h m φ), sq_nonneg (dualNorm h m F),
    mul_nonneg (mul_nonneg (norm_nonneg c) h2) h3]

omit [NeZero N] in
/-- The commutator of the pencil with a cutoff: the potential of the bond expansion cancels
(§21.6 [sub:propagate-6]). -/
private lemma propagate_commute {h m₀ : ℝ} {Y Z q : Site N → ℝ} (hb : BondExp h m₀ Y Z q)
    (χ : Site N → ℝ) (v : Site N → ℂ) (x : Site N) :
    (Real.exp (Y x) : ℂ) * (annPen h 1 m₀ Z (fun y => (χ y : ℂ) * v y) x -
        (χ x : ℂ) * annPen h 1 m₀ Z v x) =
      annDiv h 1 (fun x => Real.exp (Y x + Y (x + (1, 0))))
          (fun x => Real.exp (Y x + Y (x + (0, 1)))) (fun y => (χ y : ℂ) * unGauge Y v y) x -
        (χ x : ℂ) * annDiv h 1 (fun x => Real.exp (Y x + Y (x + (1, 0))))
          (fun x => Real.exp (Y x + Y (x + (0, 1)))) (unGauge Y v) x := by
  have hc : ∀ g : Site N → ℂ, conjOp h 1 m₀ Y Z (unGauge Y g) x =
      (Real.exp (Y x) : ℂ) * annPen h 1 m₀ Z g x := fun g => by
    simp only [conjOp, propagate_regauge, annPen]
  have e : unGauge Y (fun y => (χ y : ℂ) * v y) = fun y => (χ y : ℂ) * unGauge Y v y :=
    funext fun y => by
      rw [unGauge, unGauge]
      ring
  have h1 := hc fun y => (χ y : ℂ) * v y
  have h2 := hc v
  rw [hb, e] at h1
  rw [hb] at h2
  linear_combination -h1 + (χ x : ℂ) * h2

/-- The tilted cut equation: the display of §21.6 [sub:propagate-6] with the weight `E_{τ,o}`, for
the pencil. -/
private lemma propagate_cut {h m₀ τ r : ℝ} (hh : 0 < h) (Z : Site N → ℝ) (a o z : Site N) (b : ℂ)
    (v f : Site N → ℂ) (hrN : 8 * r ≤ h * N) (hN : 4 ≤ N)
    (ho : h * torusDist a o ≤ r - 4)
    (hv : ∀ x, h * torusDist a x ≤ r + 4 → annPen h 1 m₀ Z v x = b * pointMass h z x + f x)
    (x : Site N) :
    annPen h (tiltZ N h τ) m₀ Z
        (fun y => (shiftPow (tiltZ N h τ) o y)⁻¹ * ((ringCut h a r y : ℂ) * v y)) x =
      (shiftPow (tiltZ N h τ) o z)⁻¹ * (ringCut h a r z : ℂ) * b * pointMass h z x +
        (shiftPow (tiltZ N h τ) o x)⁻¹ * (annPen h 1 m₀ Z (fun y => (ringCut h a r y : ℂ) * v y) x -
          (ringCut h a r x : ℂ) * annPen h 1 m₀ Z v x + (ringCut h a r x : ℂ) * f x) := by
  rw [tilt_shift (ζ := tiltZ N h τ) (Complex.exp_ne_zero _) hN o Z fun y hy => ?_]
  · have e1 : (ringCut h a r x : ℂ) * annPen h 1 m₀ Z v x =
        (ringCut h a r x : ℂ) * (b * pointMass h z x + f x) := by
      rcases le_or_gt (h * (torusDist a x : ℝ)) (r + 4) with h1 | h1
      · rw [hv x h1]
      · rw [propagate_cut_zero (by linarith), Complex.ofReal_zero, zero_mul, zero_mul]
    have e2 : (shiftPow (tiltZ N h τ) o z)⁻¹ * (ringCut h a r z : ℂ) * b * pointMass h z x =
        (shiftPow (tiltZ N h τ) o x)⁻¹ * (ringCut h a r x : ℂ) * b * pointMass h z x := by
      by_cases h1 : x = z
      · rw [h1]
      · rw [pointMass, ite_eq_right h1, mul_zero, mul_zero]
    rw [e2, e1]
    ring
  · have h1 : (N : ℝ) ≤ 4 * |((Packet.cen (y - o)).1 : ℝ)| := by exact_mod_cast hy
    have h2 := mul_le_mul_of_nonneg_left h1 hh.le
    have h3 := propagate_cen hh.le o y
    have h4 := propagate_tri_real hh.le o a y
    rw [propagate_symm o a] at h4
    rw [propagate_cut_zero (by linarith), Complex.ofReal_zero, zero_mul]

end CutEquation

/-- The weighted norm of a solution of the tilted cut equation: the source in the dual norm of a
point, and the remainder of §21.6 [sub:propagate-6] at the cost `√R e^{2r}`. -/
private lemma propagate_rest (K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (ε h m₀ m : ℝ)
    (Y Z q : Site N → ℝ), NearFree K ε h m₀ m Y Z q → ε ≤ 1 / 2 → ∀ τ : ℝ, τ = 1 ∨ τ = -1 →
    ∀ (a o z : Site N) (r : ℝ) (c : ℂ) (v f k : Site N → ℂ), 10 ≤ r → 8 * r ≤ h * N →
    h * torusDist a o ≤ r - 4 →
    (∀ x, r - 3 ≤ h * torusDist a x → h * torusDist a x ≤ r + 3 → annPen h 1 m₀ Z v x = f x) →
    (∀ x, annPen h (tiltZ N h τ) m₀ Z k x = c * pointMass h z x +
      (shiftPow (tiltZ N h τ) o x)⁻¹ * (annPen h 1 m₀ Z (fun y => (ringCut h a r y : ℂ) * v y) x -
        (ringCut h a r x : ℂ) * annPen h 1 m₀ Z v x + (ringCut h a r x : ℂ) * f x)) →
    Real.sqrt (wForm (h * N) (tiltW h 1 m) (unGauge Y k)) ≤
      C * (‖c‖ * dualNorm h m (pointMass h z) +
        Real.sqrt (h * N) * Real.exp (2 * r) * ringNorm h a r v f) := by
  obtain ⟨C₁, hC₁, H₁⟩ := collar_le K
  obtain ⟨C₂, hC₂, H₂⟩ := dual_commutator
  obtain ⟨C₃, hC₃, H₃⟩ := dual_mass
  refine ⟨8 + 8 * (2 * C₃ + C₂ * Real.sqrt C₁), by positivity, ?_⟩
  intro N _ ε h m₀ m Y Z q hF hε τ hτ a o z r c v f k hr hrN ho hv hk
  have hh := hF.h_pos
  have hh' := hF.h_le
  have hR : 1 ≤ h * N := by linarith
  have hh2 : h ≤ 1 / 2 := by linarith
  have hY : ∀ x, |Y x| ≤ 1 / 2 := fun x => (hF.sup x).trans hε
  have hpos := propagate_pos hF
  obtain ⟨D, hD⟩ : ∃ D, D = ringNorm h a r v f := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Real.sqrt (h * N) * Real.exp (2 * r) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD, ringNorm]
    positivity
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    positivity
  have hfD : Real.sqrt (ballSq h a (r + 4) f) ≤ D := by
    rw [hD, ringNorm]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hwidth : ∀ x, h * torusDist a x ≤ r + 1 + h →
      h * |((Packet.cen (x - o)).1 : ℝ)| ≤ 2 * r := fun x hx => by
    have h1 := propagate_cen hh.le o x
    have h2 := propagate_tri_real hh.le o a x
    rw [propagate_symm o a] at h2
    linarith
  -- the forcing
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : Site N → ℂ, F₁ = fun x =>
      (Real.exp (Y x) : ℂ) * ((ringCut h a r x : ℂ) * f x) := ⟨_, rfl⟩
  have h1 : dualNorm h m (fun x => (shiftPow (tiltZ N h τ) o x)⁻¹ * F₁ x) ≤
      C₃ * Q * (2 * D) := by
    refine (H₃ N h m (2 * r) τ o F₁ hh hh2 hR hF.m_ge hF.m_le hτ fun x hx => ?_).trans ?_
    · have h2 : r + 1 ≤ h * torusDist a x := by
        by_contra h3
        exact absurd (hwidth x (by linarith)) (not_le.mpr hx)
      rw [hF₁]
      simp only [propagate_cut_zero h2, Complex.ofReal_zero, zero_mul, mul_zero]
    · rw [hQ, ← mul_assoc C₃]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left hfD zero_le_two))
        (by positivity)
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq zero_le_two],
        ← Real.sqrt_mul (sq_nonneg 2)]
      refine Real.sqrt_le_sqrt ?_
      rw [ballSq, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with h2
      · obtain ⟨h3, h4⟩ := propagate_cut_abs h a r x
        rw [← mul_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [hF₁]
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg h3,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_mul (propagate_exp (hY x)) ?_ (by positivity) zero_le_two
        exact mul_le_of_le_one_left (norm_nonneg _) h4
      · rw [hF₁]
        simp only [propagate_cut_zero (show r + 1 ≤ h * (torusDist a x : ℝ) by linarith),
          Complex.ofReal_zero, zero_mul, mul_zero, norm_zero]
        norm_num
  -- the commutator
  have h2 := H₂ N h m (2 * r) τ o Y (ringCut h a r) (collar h a r) (unGauge Y v) hh hh2 hR hF.m_ge
    hF.m_le hτ (fun x => (hY x).trans (by norm_num)) (by linarith)
    (fun x hx => hwidth x (Finset.mem_filter.mp hx).2.2) (ringCut_diff hh a r)
  have h3 := Real.sqrt_le_sqrt (H₁ N ε h m₀ m Y Z q hF hε a r v f hr hrN hv)
  rw [Real.sqrt_mul hC₁.le, ← hD, Real.sqrt_sq hD0] at h3
  replace h2 := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have e3 : C₂ * Real.sqrt (h * N) * Real.exp (2 * r) * (Real.sqrt C₁ * D) =
      C₂ * Real.sqrt C₁ * (Q * D) := by
    rw [hQ]
    ring
  rw [e3] at h2
  -- the sum
  have h4 := propagate_dual_add hpos 1
    (fun x => (shiftPow (tiltZ N h τ) o x)⁻¹ * F₁ x) h2
    (fun x => (Real.exp (Y x) : ℂ) * ((shiftPow (tiltZ N h τ) o x)⁻¹ *
      (annPen h 1 m₀ Z (fun y => (ringCut h a r y : ℂ) * v y) x -
        (ringCut h a r x : ℂ) * annPen h 1 m₀ Z v x + (ringCut h a r x : ℂ) * f x))) fun x => by
      rw [hF₁]
      have h5 := propagate_commute hF.bond (ringCut h a r) v x
      linear_combination (shiftPow (tiltZ N h τ) o x)⁻¹ * h5
  rw [norm_one, one_mul] at h4
  have h5 := propagate_dual_add hpos ((Real.exp (Y z) : ℂ) * c) (pointMass h z) h4
    (conjOp h (tiltZ N h τ) m₀ Y Z (unGauge Y k)) fun x => by
      have e1 : (Real.exp (Y x) : ℂ) * pointMass h z x =
          (Real.exp (Y z) : ℂ) * pointMass h z x := by
        by_cases h6 : x = z
        · rw [h6]
        · rw [pointMass, ite_eq_right h6, mul_zero, mul_zero]
      have e2 : conjOp h (tiltZ N h τ) m₀ Y Z (unGauge Y k) x =
          (Real.exp (Y x) : ℂ) * annPen h (tiltZ N h τ) m₀ Z k x := by
        simp only [conjOp, propagate_regauge, annPen]
      rw [e2, hk x, mul_add]
      refine congrArg₂ _ ?_ rfl
      linear_combination c * e1
  have h6 := tilt_inverse hh hε hpos hF.close hτ (unGauge Y k)
  rw [← dualNorm] at h6
  have h7 : ‖(Real.exp (Y z) : ℂ) * c‖ ≤ 2 * ‖c‖ := by
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (propagate_exp (hY z)) (norm_nonneg _)
  have hd0 : 0 ≤ dualNorm h m (pointMass h z) := Real.sqrt_nonneg _
  have h8 := mul_le_mul_of_nonneg_right h7 hd0
  rw [← hD, ← hQ]
  have h9 : 0 ≤ Q * D := mul_nonneg hQ0 hD0
  have h10 : 0 ≤ ‖c‖ * dualNorm h m (pointMass h z) := mul_nonneg (norm_nonneg _) hd0
  have h11 : 0 ≤ (2 * C₃ + C₂ * Real.sqrt C₁) * (‖c‖ * dualNorm h m (pointMass h z)) := by
    positivity
  linarith

/-! ### The two halves of (21.2) -/

section Halves

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The modulus of the exponential weight and of its inverse. -/
private lemma propagate_weight {h τ ρ : ℝ} (hτ : τ = 1 ∨ τ = -1) (o x : Site N)
    (hx : |h * ((Packet.cen (x - o)).1 : ℝ)| ≤ ρ) :
    ‖shiftPow (tiltZ N h τ) o x‖ ≤ Real.exp ρ ∧
      ‖(shiftPow (tiltZ N h τ) o x)⁻¹‖ ≤ Real.exp ρ := by
  have h1 : ‖tiltZ N h τ‖ = Real.exp (-(τ * h)) := by
    rw [tiltZ, Complex.norm_exp]
    simp
  have h2 := abs_le.mp hx
  rw [norm_inv, shiftPow, norm_zpow, h1, ← Real.rpow_intCast, ← Real.exp_mul, ← Real.exp_neg]
  constructor <;> refine Real.exp_le_exp.mpr ?_ <;> rcases hτ with rfl | rfl <;>
    linarith [h2.1, h2.2]

omit [NeZero N] in
/-- The exponential weight is one at its centre. -/
private lemma propagate_weight_self (ζ : ℂ) (o : Site N) : shiftPow ζ o o = 1 := by
  simp [shiftPow, Packet.cen]

/-- The mean over the box of §21.5 [sub:propagate-5] is bounded by the fourth norm. -/
private lemma propagate_mean {h c X : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 200) (hN : 8 ≤ h * N)
    (hc : 0 ≤ c) (hX : 0 ≤ X) (z : Site N) (g : Site N → ℂ)
    (hg : h ^ 2 * ∑ x, ‖g x‖ ^ 4 ≤ c * X ^ 4) :
    ((bumpBox h z).card : ℝ)⁻¹ * ∑ x ∈ bumpBox h z, ‖g x‖ ≤ (1 + 4096 * c) * X := by
  have hcard := propagate_box hh hh' hN z
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((bumpBox h z).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ x ∈ bumpBox h z, ‖g x‖ := ⟨_, rfl⟩
  have hn0 : 0 < n := by
    by_contra h1
    rw [← hn] at hcard
    nlinarith [sq_nonneg h]
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 : S ^ 4 / n ^ 3 ≤ ∑ x, ‖g x‖ ^ 4 := by
    rw [hS, hn]
    exact (pow_sum_div_card_le_sum_pow (fun x _ => norm_nonneg (g x)) 3).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity)
  rw [← hn] at hcard
  rw [← hn, ← hS]
  obtain ⟨M, hM⟩ : ∃ M, M = n⁻¹ * S := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    positivity
  have h2 : S ^ 4 / n ^ 3 = n * M ^ 4 := by
    rw [hM]
    field_simp
  rw [h2] at h1
  have h3 := (mul_le_mul_of_nonneg_left h1 (sq_nonneg h)).trans hg
  have h4 := mul_le_mul_of_nonneg_right hcard (pow_nonneg hM0 4)
  have h5 : M ^ 4 ≤ 4096 * c * X ^ 4 := by linarith
  have h6 : 4096 * c ≤ (1 + 4096 * c) ^ 4 := by
    have h7 : 1 ≤ 1 + 4096 * c := by linarith
    exact le_trans (by linarith) (le_self_pow₀ h7 four_ne_zero)
  rw [← hM]
  refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) (h5.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right h6 (by positivity)

end Halves

/-- The first half of (21.2) [eq:W26]: the amplitude of a source inside costs `√R e^{2r}`
(§21.6 [sub:propagate-6]). -/
theorem source_le (K : ℝ) : ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < C ∧ ∀ (N : ℕ) [NeZero N]
    (h m₀ m : ℝ) (Y Z q : Site N → ℝ), NearFree K ε h m₀ m Y Z q → ∀ (a z : Site N) (r : ℝ)
    (b : ℂ) (v f : Site N → ℂ), 10 ≤ r → 8 * r ≤ h * N → h * torusDist a z ≤ r - 4 →
    (∀ x, h * torusDist a x ≤ r + 4 → annPen h 1 m₀ Z v x = b * pointMass h z x + f x) →
    ‖b‖ ≤ C * Real.sqrt (h * N) * Real.exp (2 * r) * ringNorm h a r v f := by
  obtain ⟨c, hc, Hc⟩ := point_test
  obtain ⟨ε, hε, hε', Hε⟩ := Hc K
  obtain ⟨C₁, hC₁, H₁⟩ := propagate_rest K
  obtain ⟨A, hA, HA⟩ := countWeight_tilt
  obtain ⟨C₄, hC₄, H₄⟩ := embed_four hA
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + 4096 * (16 * C₄) := ⟨_, rfl⟩
  have hL0 : 0 < L := by
    rw [hL]
    positivity
  refine ⟨ε, 4 * L * C₁ / c, hε, hε', by positivity, ?_⟩
  intro N _ h m₀ m Y Z q hF a z r b v f hr hrN hz hv
  have hh := hF.h_pos
  have hh' := hF.h_le
  have hR : 1 ≤ h * N := by linarith
  have hN4 : 4 ≤ N := by
    have h1 : (4 : ℝ) ≤ N := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
    exact_mod_cast h1
  have hcount := HA N h m hh (by linarith) hR hF.m_ge hF.m_le
  obtain ⟨D, hD⟩ : ∃ D, D = Real.sqrt (h * N) * Real.exp (2 * r) * ringNorm h a r v f := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD, ringNorm]
    positivity
  choose! g hg using fun (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) =>
    (tilt_solve hF hε' hτ (pointMass h z)).exists
  -- the remainder of the solution for the two slopes
  obtain ⟨k, hk⟩ : ∃ k : ℝ → Site N → ℂ, k = fun τ x =>
      (shiftPow (tiltZ N h τ) z x)⁻¹ * ((ringCut h a r x : ℂ) * v x) - b * g τ x := ⟨_, rfl⟩
  have hring : ∀ x, r - 3 ≤ h * torusDist a x → h * torusDist a x ≤ r + 3 →
      annPen h 1 m₀ Z v x = f x := fun x h1 h2 => by
    have h3 : x ≠ z := fun h3 => by
      rw [h3] at h1
      linarith
    rw [hv x (by linarith), pointMass, ite_eq_right h3, mul_zero, zero_add]
  have hX : ∀ τ : ℝ, τ = 1 ∨ τ = -1 →
      Real.sqrt (wForm (h * N) (tiltW h 1 m) (unGauge Y (k τ))) ≤ C₁ * D := by
    intro τ hτ
    have h1 := H₁ N ε h m₀ m Y Z q hF hε' τ hτ a z z r 0 v f (k τ) hr hrN hz hring fun x => by
      have h2 := propagate_cut (τ := τ) hh Z a z z b v f hrN hN4 hz hv x
      rw [propagate_weight_self, propagate_cut_one (by linarith), inv_one, Complex.ofReal_one,
        one_mul, one_mul] at h2
      have h3 : annPen h (tiltZ N h τ) m₀ Z (k τ) x =
          annPen h (tiltZ N h τ) m₀ Z (fun y => (shiftPow (tiltZ N h τ) z y)⁻¹ *
            ((ringCut h a r y : ℂ) * v y)) x - b * annPen h (tiltZ N h τ) m₀ Z (g τ) x := by
        rw [hk]
        simp only [annPen, annLap]
        ring
      rw [h3, h2, hg τ hτ]
      ring
    rwa [norm_zero, zero_mul, zero_add, ← hD] at h1
  have hmean : ∀ τ : ℝ, τ = 1 ∨ τ = -1 →
      ((bumpBox h z).card : ℝ)⁻¹ * ∑ x ∈ bumpBox h z, ‖k τ x‖ ≤ L * (C₁ * D) := by
    intro τ hτ
    rw [hL]
    refine propagate_mean hh hh' hF.side (by positivity) (by positivity) z (k τ) ?_
    have h1 := H₄ N h _ hh hR hcount (unGauge Y (k τ))
    have h2 : wForm (h * N) (tiltW h 1 m) (unGauge Y (k τ)) ≤ (C₁ * D) ^ 2 :=
      (Real.sqrt_le_left (by positivity)).mp (hX τ hτ)
    have h3 : 0 ≤ wForm (h * N) (tiltW h 1 m) (unGauge Y (k τ)) :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (propagate_pos hF j).le (sq_nonneg _))
    have h4 : h ^ 2 * ∑ x, ‖k τ x‖ ^ 4 ≤ 16 * (h ^ 2 * ∑ x, ‖unGauge Y (k τ) x‖ ^ 4) := by
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← propagate_regauge Y (k τ) x, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
        mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (pow_le_pow_left₀ (Real.exp_pos _).le
        (propagate_exp ((hF.sup x).trans hε')) 4).trans (by norm_num)
    have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h2 2) hC₄.le
    have h6 : ((C₁ * D) ^ 2) ^ 2 = (C₁ * D) ^ 4 := by ring
    rw [h6] at h5
    linarith
  -- the two left sides are equal
  have hdiff : ∀ x, b * colDiff h z g x =
      shiftPow (tiltZ N h (-1)) z x * k (-1) x - shiftPow (tiltZ N h 1) z x * k 1 x := by
    intro x
    have h1 : ∀ τ : ℝ, shiftPow (tiltZ N h τ) z x * k τ x =
        (ringCut h a r x : ℂ) * v x - b * (shiftPow (tiltZ N h τ) z x * g τ x) := fun τ => by
      have h2 : shiftPow (tiltZ N h τ) z x ≠ 0 := zpow_ne_zero _ (Complex.exp_ne_zero _)
      rw [hk]
      simp only []
      rw [mul_sub, mul_inv_cancel_left₀ h2]
      ring
    rw [h1, h1, colDiff]
    ring
  have hpoint : ∀ x ∈ bumpBox h z, ‖b * colDiff h z g x‖ ≤ 2 * ‖k (-1) x‖ + 2 * ‖k 1 x‖ := by
    intro x hx
    obtain ⟨h1, h2, -⟩ := (Finset.mem_filter.mp hx).2
    have h3 : |h * ((Packet.cen (x - z)).1 : ℝ)| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    have h4 : Real.exp (1 / 2) ≤ 2 := propagate_exp (by rw [abs_of_pos one_half_pos])
    rw [hdiff]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul] <;>
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    · exact (propagate_weight (Or.inr rfl) z x h3).1.trans h4
    · exact (propagate_weight (Or.inl rfl) z x h3).1.trans h4
  have hbox : ‖b‖ * ‖boxTest h z g‖ ≤ 4 * L * C₁ * D := by
    have h1 : b * boxTest h z g =
        (((bumpBox h z).card : ℝ)⁻¹ : ℂ) * ∑ x ∈ bumpBox h z, b * colDiff h z g x := by
      rw [boxTest, mul_left_comm, Finset.mul_sum]
    have h2 : ‖(((bumpBox h z).card : ℝ)⁻¹ : ℂ)‖ = ((bumpBox h z).card : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    rw [← norm_mul, h1, norm_mul, h2]
    have h3 := mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hpoint))
      (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (bumpBox h z).card))
    have h4 : ∑ x ∈ bumpBox h z, (2 * ‖k (-1) x‖ + 2 * ‖k 1 x‖) =
        2 * (∑ x ∈ bumpBox h z, ‖k (-1) x‖) + 2 * ∑ x ∈ bumpBox h z, ‖k 1 x‖ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [h4] at h3
    linarith [hmean 1 (Or.inl rfl), hmean (-1) (Or.inr rfl)]
  have h1 := (mul_le_mul_of_nonneg_left (Hε N h m₀ m Y Z q hF z g hg) (norm_nonneg b)).trans hbox
  have e : 4 * L * C₁ / c * Real.sqrt (h * N) * Real.exp (2 * r) * ringNorm h a r v f =
      4 * L * C₁ * D / c := by
    rw [hD]
    ring
  rw [e, le_div_iff₀ hc]
  exact h1

/-- The second half of (21.2) [eq:W26]: the value at the centre costs
`(1 + log(1/h)) √R e^{3r}` (§21.6 [sub:propagate-6]). -/
theorem value_le (K : ℝ) : ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < C ∧ ∀ (N : ℕ) [NeZero N]
    (h m₀ m : ℝ) (Y Z q : Site N → ℝ), NearFree K ε h m₀ m Y Z q → ∀ (a z : Site N) (r : ℝ)
    (b : ℂ) (v f : Site N → ℂ), 10 ≤ r → 8 * r ≤ h * N → 4 ≤ |h * torusDist a z - r| ∨ b = 0 →
    (∀ x, h * torusDist a x ≤ r + 4 → annPen h 1 m₀ Z v x = b * pointMass h z x + f x) →
    ‖v a‖ ≤ C * (1 + Real.log (1 / h)) * Real.sqrt (h * N) * Real.exp (3 * r) *
      ringNorm h a r v f := by
  obtain ⟨ε, Cs, hε, hε', hCs, Hs⟩ := source_le K
  obtain ⟨C₁, hC₁, H₁⟩ := propagate_rest K
  obtain ⟨Cp, hCp, Hp⟩ := dual_point
  refine ⟨ε, 2 * Cp * C₁ * (Cs * Cp + 1), hε, hε', by positivity, ?_⟩
  intro N _ h m₀ m Y Z q hF a z r b v f hr hrN hz hv
  have hh := hF.h_pos
  have hh' := hF.h_le
  have hR : 1 ≤ h * N := by linarith
  have hN4 : 4 ≤ N := by
    have h1 : (4 : ℝ) ≤ N := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
    exact_mod_cast h1
  have haa : h * (torusDist a a : ℝ) = 0 := by simp [propagate_dist]
  obtain ⟨T, hT⟩ : ∃ T, T = Real.sqrt (h * N) * Real.exp (3 * r) * ringNorm h a r v f := ⟨_, rfl⟩
  have hD0 : 0 ≤ ringNorm h a r v f := by
    rw [ringNorm]
    positivity
  have hT0 : 0 ≤ T := by
    rw [hT]
    positivity
  have hT2 : Real.sqrt (h * N) * Real.exp (2 * r) * ringNorm h a r v f ≤ T := by
    rw [hT]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) hD0
    exact Real.exp_le_exp.mpr (by linarith)
  -- the source that is left in the cut equation
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (shiftPow (tiltZ N h 1) a z)⁻¹ * (ringCut h a r z : ℂ) * b :=
    ⟨_, rfl⟩
  have hcT : ‖c‖ ≤ Cs * T := by
    have h0 : 0 ≤ Cs * T := by positivity
    rcases hz with h1 | h1
    · rcases le_abs.mp h1 with h2 | h2
      · rw [hc, propagate_cut_zero (by linarith), Complex.ofReal_zero, mul_zero, zero_mul,
          norm_zero]
        exact h0
      · have h3 : h * torusDist a z ≤ r - 4 := by linarith
        have h4 := Hs N h m₀ m Y Z q hF a z r b v f hr hrN h3 hv
        have h5 := (propagate_weight (N := N) (h := h) (ρ := r) (Or.inl rfl) a z (by
          rw [abs_mul, abs_of_pos hh]
          linarith [propagate_cen hh.le a z])).2
        rw [hc, propagate_cut_one (by linarith), Complex.ofReal_one, mul_one, norm_mul]
        refine (mul_le_mul h5 h4 (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
        have h6 : Real.exp (3 * r) = Real.exp r * Real.exp (2 * r) := by
          rw [← Real.exp_add]
          ring_nf
        rw [hT, h6]
        ring
    · rw [hc, h1, mul_zero, norm_zero]
      exact h0
  have hring : ∀ x, r - 3 ≤ h * torusDist a x → h * torusDist a x ≤ r + 3 →
      annPen h 1 m₀ Z v x = f x := fun x h1 h2 => by
    rw [hv x (by linarith)]
    rcases hz with h3 | h3
    · have h4 : x ≠ z := fun h4 => by
        rw [h4] at h1 h2
        rcases le_abs.mp h3 with h5 | h5 <;> linarith
      rw [pointMass, ite_eq_right h4, mul_zero, zero_add]
    · rw [h3, zero_mul, zero_add]
  obtain ⟨k, hk⟩ : ∃ k : Site N → ℂ, k = fun x =>
      (shiftPow (tiltZ N h 1) a x)⁻¹ * ((ringCut h a r x : ℂ) * v x) := ⟨_, rfl⟩
  have hX := H₁ N ε h m₀ m Y Z q hF hε' 1 (Or.inl rfl) a a z r c v f k hr hrN
    (by linarith) hring fun x => by
      rw [hk, hc]
      exact propagate_cut hh Z a a z b v f hrN hN4 (by linarith) hv x
  obtain ⟨hp1, hp2⟩ := Hp N h m hh (by linarith) hR hF.m_ge hF.m_le z
  have hp3 := (Hp N h m hh (by linarith) hR hF.m_ge hF.m_le a).2 (unGauge Y k)
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (1 + Real.log (1 / h)) := ⟨_, rfl⟩
  have hlog : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by
    rw [le_div_iff₀ hh]
    linarith)
  have hs2 : s ^ 2 = 1 + Real.log (1 / h) := by rw [hs, Real.sq_sqrt (by linarith)]
  have hs1 : 1 ≤ s := hs ▸ Real.one_le_sqrt.mpr (by linarith)
  rw [← hs] at hp1 hp3
  have hka : (Real.exp (Y a) : ℂ) * unGauge Y k a = v a := by
    rw [propagate_regauge, hk]
    simp only []
    rw [propagate_weight_self, propagate_cut_one (by linarith), inv_one, Complex.ofReal_one,
      one_mul, one_mul]
  have h1 : ‖v a‖ ≤ 2 * ‖unGauge Y k a‖ := by
    rw [← hka, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (propagate_exp ((hF.sup a).trans hε')) (norm_nonneg _)
  have h2 : ‖c‖ * dualNorm h m (pointMass h z) ≤ Cs * T * (Cp * s) :=
    mul_le_mul hcT hp1 (Real.sqrt_nonneg _) (by positivity)
  have h3 : Real.sqrt (wForm (h * N) (tiltW h 1 m) (unGauge Y k)) ≤
      C₁ * (Cs * T * (Cp * s) + T) :=
    hX.trans (mul_le_mul_of_nonneg_left (add_le_add h2 hT2) hC₁.le)
  have h4 := hp3.trans (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ Cp * s))
  have h5 : Cp * s * (C₁ * (Cs * T * (Cp * s) + T)) = Cp * C₁ * T * (Cs * Cp * s ^ 2 + s) := by
    ring
  have h6 : Cs * Cp * s ^ 2 + s ≤ (Cs * Cp + 1) * s ^ 2 := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ Cp * C₁ * T)
  have e : 2 * Cp * C₁ * (Cs * Cp + 1) * (1 + Real.log (1 / h)) * Real.sqrt (h * N) *
      Real.exp (3 * r) * ringNorm h a r v f = 2 * (Cp * C₁ * T * ((Cs * Cp + 1) * s ^ 2)) := by
    rw [hT, hs2]
    ring
  rw [e]
  linarith

end AndersonEdge.Annular
