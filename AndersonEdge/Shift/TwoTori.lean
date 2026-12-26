module

public import AndersonEdge.Removal.Masked
public import Anderson2D.Return.TransferSquares

/-!
# Squares about a source in two tori

The identification of a square about a source in a torus with a square about a source in another
torus, for sites and for tiles, and the comparison of the chords (§63.3 [ss:localize:3]).
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission

/-- The point of the torus of side `N` that has the same position relative to `o'` as `x` has
relative to `o` in the torus of side `n`; the coordinates of `x - o` are those of least absolute
value (`J_B` of §63.3 [ss:localize:3]). -/
def nearMap (n N : ℕ) (o : Site n) (o' : Site N) (x : Site n) : Site N :=
  (o'.1 + ((x - o).1.valMinAbs : ZMod N), o'.2 + ((x - o).2.valMinAbs : ZMod N))

/-- An integer of absolute value less than half the side is its own least representative. -/
private theorem twoTori_valMinAbs {n : ℕ} [NeZero n] {w : ℤ} {K : ℕ} (hw : w.natAbs ≤ K)
    (hn : 2 * K < n) : (w : ZMod n).valMinAbs = w :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩

/-- The torus distance in terms of the least representatives of the difference. -/
private theorem twoTori_dist {n : ℕ} [NeZero n] (x o : Site n) :
    torusDist x o = max (x - o).1.valMinAbs.natAbs (x - o).2.valMinAbs.natAbs :=
  congrArg₂ max (Anderson2D.Return.transferSquares_cyclicDist_eq x.1 o.1)
    (Anderson2D.Return.transferSquares_cyclicDist_eq x.2 o.2)

/-- The cyclic distance of two residues that differ by an integer is at most its absolute
value. -/
private theorem twoTori_cyc_le {n : ℕ} [NeZero n] {u v : ZMod n} {w : ℤ} {k : ℕ}
    (hw : u - v = (w : ZMod n)) (hk : w.natAbs ≤ k) : cyclicDist u v ≤ k := by
  unfold cyclicDist
  rcases Int.natAbs_eq w with h | h
  · have h1 : u - v = (w.natAbs : ZMod n) := by
      rw [hw]
      conv_lhs => rw [h]
      rw [Int.cast_natCast]
    refine (min_le_left _ _).trans ?_
    rw [h1, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans hk
  · have h1 : v - u = (w.natAbs : ZMod n) := by
      rw [← neg_sub u v, hw]
      conv_lhs => rw [h]
      rw [Int.cast_neg, neg_neg, Int.cast_natCast]
    refine (min_le_right _ _).trans ?_
    rw [h1, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans hk

section

variable {n N : ℕ} [NeZero n] [NeZero N]

/-- On a square that fits in the second torus the differences to the two sources have the same
least representatives. -/
private theorem twoTori_rep (o : Site n) (o' : Site N) {K : ℕ} (hN : 2 * K < N) {x : Site n}
    (hx : torusDist x o ≤ K) :
    (nearMap n N o o' x - o').1.valMinAbs = (x - o).1.valMinAbs ∧
      (nearMap n N o o' x - o').2.valMinAbs = (x - o).2.valMinAbs := by
  rw [twoTori_dist] at hx
  have h1 : (nearMap n N o o' x - o').1 = ((x - o).1.valMinAbs : ZMod N) :=
    add_sub_cancel_left _ _
  have h2 : (nearMap n N o o' x - o').2 = ((x - o).2.valMinAbs : ZMod N) :=
    add_sub_cancel_left _ _
  rw [h1, h2]
  exact ⟨twoTori_valMinAbs (le_trans (le_max_left _ _) hx) hN,
    twoTori_valMinAbs (le_trans (le_max_right _ _) hx) hN⟩

/-- On a square that fits in both tori the map keeps the distance to the source and has the inverse
of the same form, §63.3 [ss:localize:3]. -/
theorem nearMap_inv (o : Site n) (o' : Site N) {K : ℕ} (hn : 2 * K < n) (hN : 2 * K < N)
    {x : Site n} (hx : torusDist x o ≤ K) :
    torusDist (nearMap n N o o' x) o' = torusDist x o ∧
      nearMap N n o' o (nearMap n N o o' x) = x := by
  obtain ⟨h1, h2⟩ := twoTori_rep o o' hN hx
  refine ⟨by rw [twoTori_dist, twoTori_dist x, h1, h2], ?_⟩
  refine Prod.ext ?_ ?_
  · change o.1 + ((nearMap n N o o' x - o').1.valMinAbs : ZMod n) = x.1
    rw [h1, ZMod.coe_valMinAbs, Prod.fst_sub, add_sub_cancel]
  · change o.2 + ((nearMap n N o o' x - o').2.valMinAbs : ZMod n) = x.2
    rw [h2, ZMod.coe_valMinAbs, Prod.snd_sub, add_sub_cancel]

omit [NeZero N] in
/-- The map commutes with a step by a pair of integers of absolute value at most one. -/
private theorem twoTori_shift (o : Site n) (o' : Site N) {K : ℕ} (hn : 2 * (K + 1) < n)
    {x : Site n} (hx : torusDist x o ≤ K) (a b : ℤ) (ha : a.natAbs ≤ 1) (hb : b.natAbs ≤ 1) :
    nearMap n N o o' (x + ((a : ZMod n), (b : ZMod n))) =
      nearMap n N o o' x + ((a : ZMod N), (b : ZMod N)) := by
  rw [twoTori_dist] at hx
  have h1 : (x + ((a : ZMod n), (b : ZMod n)) - o).1 =
      (((x - o).1.valMinAbs + a : ℤ) : ZMod n) := by
    rw [Int.cast_add, ZMod.coe_valMinAbs]
    simp only [Prod.fst_sub, Prod.fst_add]
    ring
  have h2 : (x + ((a : ZMod n), (b : ZMod n)) - o).2 =
      (((x - o).2.valMinAbs + b : ℤ) : ZMod n) := by
    rw [Int.cast_add, ZMod.coe_valMinAbs]
    simp only [Prod.snd_sub, Prod.snd_add]
    ring
  have k1 : ((x - o).1.valMinAbs + a).natAbs ≤ K + 1 :=
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add (le_trans (le_max_left _ _) hx) ha)
  have k2 : ((x - o).2.valMinAbs + b).natAbs ≤ K + 1 :=
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add (le_trans (le_max_right _ _) hx) hb)
  refine Prod.ext ?_ ?_
  · simp only [nearMap, Prod.fst_add]
    rw [h1, twoTori_valMinAbs k1 hn, Int.cast_add, add_assoc]
  · simp only [nearMap, Prod.snd_add]
    rw [h2, twoTori_valMinAbs k2 hn, Int.cast_add, add_assoc]

/-- The map commutes with the steps, §63.3 [ss:localize:3]: the interior equations of the two tori
agree. -/
theorem nearMap_step (o : Site n) (o' : Site N) {K : ℕ} (hn : 2 * (K + 1) < n) {x e : Site n}
    {e' : Site N} (hx : torusDist x o ≤ K)
    (he : (e, e') ∈ ({((1, 0), (1, 0)), (-(1, 0), -(1, 0)), ((0, 1), (0, 1)),
      (-(0, 1), -(0, 1))} : Set (Site n × Site N))) :
    nearMap n N o o' (x + e) = nearMap n N o o' x + e' := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa using twoTori_shift o o' hn hx 1 0 (by decide) (by decide)
  · simpa using twoTori_shift o o' hn hx (-1) 0 (by decide) (by decide)
  · simpa using twoTori_shift o o' hn hx 0 1 (by decide) (by decide)
  · simpa using twoTori_shift o o' hn hx 0 (-1) (by decide) (by decide)

/-- The squared doubled chord of two points of a circle of length `n`, in terms of the least
representative of their difference. -/
private theorem twoTori_circle (a b : ZMod n) :
    (Real.cos (2 * Real.pi * (a.val : ℝ) / n) - Real.cos (2 * Real.pi * (b.val : ℝ) / n)) ^ 2 +
      (Real.sin (2 * Real.pi * (a.val : ℝ) / n) - Real.sin (2 * Real.pi * (b.val : ℝ) / n)) ^ 2 =
      4 * Real.sin (Real.pi * ((b - a).valMinAbs : ℝ) / n) ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hd : (n : ℤ) ∣ (b.val : ℤ) - a.val - (b - a).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [ZMod.coe_valMinAbs, ZMod.natCast_zmod_val]
    ring
  obtain ⟨k, hk⟩ := hd
  set w := (b - a).valMinAbs with hw
  have hkr : (b.val : ℝ) - a.val - w = n * k := by exact_mod_cast hk
  set α := 2 * Real.pi * (a.val : ℝ) / n with hα
  set β := 2 * Real.pi * (b.val : ℝ) / n with hβ
  set s := Real.pi * (w : ℝ) / n with hs
  have h1 : β - α = 2 * s + k * (2 * Real.pi) := by
    rw [hα, hβ, hs]
    field_simp
    linear_combination hkr
  have h2 : Real.cos (β - α) = 1 - 2 * Real.sin s ^ 2 := by
    rw [h1, Real.cos_add_int_mul_two_pi, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [Real.cos_sub] at h2
  linear_combination Real.sin_sq_add_cos_sq α + Real.sin_sq_add_cos_sq β - 2 * h2

/-- The squared doubled chord of the torus in terms of the least representatives. -/
private theorem twoTori_chord (o x : Site n) :
    chordSq n o x =
      4 * ((n : ℝ) / Real.pi) ^ 2 *
          Real.sin (Real.pi * ((x - o).1.valMinAbs : ℝ) / n) ^ 2 +
        4 * ((n : ℝ) / Real.pi) ^ 2 *
          Real.sin (Real.pi * ((x - o).2.valMinAbs : ℝ) / n) ^ 2 := by
  have h1 := twoTori_circle o.1 x.1
  have h2 := twoTori_circle o.2 x.2
  unfold chordSq
  simp only [Prod.fst_sub, Prod.snd_sub]
  linear_combination ((n : ℝ) / Real.pi) ^ 2 * h1 + ((n : ℝ) / Real.pi) ^ 2 * h2

/-- Taylor's formula for one coordinate of the squared doubled chord. -/
private theorem twoTori_taylor {m K M : ℕ} (hM : 0 < M) (hMm : M ≤ m) (hm : 2 * K < m) {w : ℤ}
    (hw : w.natAbs ≤ K) :
    0 ≤ 4 * (w : ℝ) ^ 2 -
        4 * ((m : ℝ) / Real.pi) ^ 2 * Real.sin (Real.pi * (w : ℝ) / m) ^ 2 ∧
      4 * (w : ℝ) ^ 2 - 4 * ((m : ℝ) / Real.pi) ^ 2 * Real.sin (Real.pi * (w : ℝ) / m) ^ 2 ≤
        4 * Real.pi ^ 2 / 3 * (K : ℝ) ^ 4 / (M : ℝ) ^ 2 := by
  have hpi := Real.pi_pos
  have hmpos : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le hM hMm
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMr : (M : ℝ) ≤ m := by exact_mod_cast hMm
  have hwK : |(w : ℝ)| ≤ K := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hw
  have hKm : 2 * (K : ℝ) ≤ m := by exact_mod_cast hm.le
  set t := Real.pi * |(w : ℝ)| / m with ht
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ≤ 2 := by
    have h : t ≤ Real.pi / 2 := by
      rw [ht, div_le_div_iff₀ hmpos two_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hpi.le
    linarith [Real.pi_le_four]
  have hsin : Real.sin (Real.pi * (w : ℝ) / m) ^ 2 = Real.sin t ^ 2 := by
    rcases abs_cases (w : ℝ) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [ht, h]
    · rw [ht, h, mul_neg, neg_div, Real.sin_neg, neg_sq]
  have hsq : 4 * (w : ℝ) ^ 2 = 4 * ((m : ℝ) / Real.pi) ^ 2 * t ^ 2 := by
    rw [ht, ← sq_abs (w : ℝ)]
    field_simp
  have hlow : 0 ≤ t - t ^ 3 / 6 := by
    have h : t ^ 2 ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h ht0]
  have hs1 : t - t ^ 3 / 6 ≤ Real.sin t := Real.sin_ge_sub_cube ht0
  have hs2 : Real.sin t ≤ t := Real.sin_le ht0
  have hA : Real.sin t ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (hlow.trans hs1) hs2 2
  have hB : t ^ 2 - t ^ 4 / 3 ≤ Real.sin t ^ 2 := by
    have h := pow_le_pow_left₀ hlow hs1 2
    nlinarith [sq_nonneg (t ^ 3)]
  have hc : 0 ≤ 4 * ((m : ℝ) / Real.pi) ^ 2 := by positivity
  rw [hsin, hsq, ← mul_sub]
  refine ⟨mul_nonneg hc (sub_nonneg.2 hA), ?_⟩
  calc 4 * ((m : ℝ) / Real.pi) ^ 2 * (t ^ 2 - Real.sin t ^ 2)
      ≤ 4 * ((m : ℝ) / Real.pi) ^ 2 * (t ^ 4 / 3) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
    _ = 4 * Real.pi ^ 2 / 3 * |(w : ℝ)| ^ 4 / (m : ℝ) ^ 2 := by
        rw [ht]
        field_simp
    _ ≤ 4 * Real.pi ^ 2 / 3 * (K : ℝ) ^ 4 / (M : ℝ) ^ 2 := by gcongr

/-- The chords of two tori differ by `O(K⁴/N₋²)` within `K` of the source, by Taylor's formula with
the common leading term `4 |i - j|²`, §63.3 [ss:localize:3]. -/
theorem chordSq_near (o : Site n) (o' : Site N) {K : ℕ} (hn : 2 * K < n) (hN : 2 * K < N)
    {x : Site n} (hx : torusDist x o ≤ K) :
    |chordSq n o x - chordSq N o' (nearMap n N o o' x)| ≤
      27 * (K : ℝ) ^ 4 / ((min n N : ℕ) : ℝ) ^ 2 := by
  obtain ⟨h1, h2⟩ := twoTori_rep o o' hN hx
  rw [twoTori_dist] at hx
  have w1 := le_trans (le_max_left _ _) hx
  have w2 := le_trans (le_max_right _ _) hx
  have hM : 0 < min n N := lt_min (Nat.pos_of_neZero n) (Nat.pos_of_neZero N)
  have a1 := twoTori_taylor hM (min_le_left n N) hn w1
  have a2 := twoTori_taylor hM (min_le_left n N) hn w2
  have b1 := twoTori_taylor hM (min_le_right n N) hN w1
  have b2 := twoTori_taylor hM (min_le_right n N) hN w2
  have hc : 8 * Real.pi ^ 2 / 3 * (K : ℝ) ^ 4 / ((min n N : ℕ) : ℝ) ^ 2 ≤
      27 * (K : ℝ) ^ 4 / ((min n N : ℕ) : ℝ) ^ 2 := by
    have h : Real.pi ^ 2 ≤ 3.15 ^ 2 :=
      pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    have h' : 8 * Real.pi ^ 2 / 3 ≤ 27 := by
      norm_num at h
      linarith
    gcongr
  have hsum : 8 * Real.pi ^ 2 / 3 * (K : ℝ) ^ 4 / ((min n N : ℕ) : ℝ) ^ 2 =
      4 * Real.pi ^ 2 / 3 * (K : ℝ) ^ 4 / ((min n N : ℕ) : ℝ) ^ 2 +
        4 * Real.pi ^ 2 / 3 * (K : ℝ) ^ 4 / ((min n N : ℕ) : ℝ) ^ 2 := by ring
  rw [twoTori_chord o x, twoTori_chord o' (nearMap n N o o' x), h1, h2, abs_sub_le_iff]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]

/-- A square of tiles has at most `(2k + 1)²` tiles, §63.3 [ss:localize:3]. -/
theorem tile_ball_card (o : Site n) (k : ℕ) :
    (Finset.univ.filter fun d : Site n => torusDist d o ≤ k).card ≤ (2 * k + 1) ^ 2 := by
  have hsub : (Finset.univ.filter fun d : Site n => torusDist d o ≤ k) ⊆
      (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).image
        fun v => (o.1 + (v.1 : ZMod n), o.2 + (v.2 : ZMod n)) := by
    intro d hd
    rw [Finset.mem_filter, twoTori_dist] at hd
    have h1 := le_trans (le_max_left _ _) hd.2
    have h2 := le_trans (le_max_right _ _) hd.2
    refine Finset.mem_image.2 ⟨((d - o).1.valMinAbs, (d - o).2.valMinAbs), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      dsimp only
      omega
    · refine Prod.ext ?_ ?_
      · dsimp only
        rw [ZMod.coe_valMinAbs, Prod.fst_sub, add_sub_cancel]
      · dsimp only
        rw [ZMod.coe_valMinAbs, Prod.snd_sub, add_sub_cancel]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_product, Int.card_Icc, sq]
  have h : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
  rw [h]

end

section Tiles

variable {b q m₀ m : ℕ} [NeZero b] [NeZero q] [NeZero m₀] [NeZero m]

/-- The tile and the position in it of the site coordinate at signed distance `v` from the
coordinate of the centre of the tile `c`. -/
private theorem twoTori_digit (c : ZMod m) (v : ℤ) (z : ZMod (b * m * q))
    (hz : z = ((c.val * (b * q) + b / 2 * q : ℕ) : ZMod (b * m * q)) + (v : ZMod (b * m * q))) :
    ((z.val / (b * q) : ℕ) : ZMod m) =
        c + (((((b / 2 * q : ℕ) : ℤ) + v) / ((b * q : ℕ) : ℤ) : ℤ) : ZMod m) ∧
      z.val % (b * q) = ((((b / 2 * q : ℕ) : ℤ) + v) % ((b * q : ℕ) : ℤ)).toNat := by
  have hp : 0 < b * q := Nat.mul_pos (Nat.pos_of_neZero b) (Nat.pos_of_neZero q)
  have hpz : (0 : ℤ) < ((b * q : ℕ) : ℤ) := by exact_mod_cast hp
  set a : ℤ := (((b / 2 * q : ℕ) : ℤ) + v) / ((b * q : ℕ) : ℤ) with ha
  set r : ℕ := ((((b / 2 * q : ℕ) : ℤ) + v) % ((b * q : ℕ) : ℤ)).toNat with hr
  have hr0 := Int.emod_nonneg (((b / 2 * q : ℕ) : ℤ) + v) hpz.ne'
  have hrp := Int.emod_lt_of_pos (((b / 2 * q : ℕ) : ℤ) + v) hpz
  have hrz : (r : ℤ) = (((b / 2 * q : ℕ) : ℤ) + v) % ((b * q : ℕ) : ℤ) := Int.toNat_of_nonneg hr0
  have hdec : ((b / 2 * q : ℕ) : ℤ) + v = a * ((b * q : ℕ) : ℤ) + r := by
    rw [hrz, ha]
    linear_combination
      -Int.mul_ediv_add_emod (((b / 2 * q : ℕ) : ℤ) + v) ((b * q : ℕ) : ℤ)
  have hrlt : r < b * q := by
    have h : (r : ℤ) < ((b * q : ℕ) : ℤ) := by
      rw [hrz]
      exact hrp
    exact_mod_cast h
  set t : ZMod m := c + (a : ZMod m) with ht
  have hmt : (m : ℤ) ∣ (c.val : ℤ) + a - t.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [ZMod.natCast_zmod_val]
    rw [ht]
    ring
  have hlt : t.val * (b * q) + r < b * m * q := by
    have h := Nat.mul_le_mul_right (b * q) (Nat.succ_le_of_lt (ZMod.val_lt t))
    rw [Nat.succ_mul] at h
    have e : b * m * q = m * (b * q) := by ring
    omega
  have hz' : z = ((t.val * (b * q) + r : ℕ) : ZMod (b * m * q)) := by
    have h : (((t.val * (b * q) + r : ℕ) : ℤ) : ZMod (b * m * q)) =
        (((c.val * (b * q) + b / 2 * q : ℕ) : ℤ) + v : ℤ) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      have e : ((c.val * (b * q) + b / 2 * q : ℕ) : ℤ) + v - ((t.val * (b * q) + r : ℕ) : ℤ) =
          ((c.val : ℤ) + a - t.val) * ((b * q : ℕ) : ℤ) := by
        rw [Nat.cast_add (c.val * (b * q)), Nat.cast_add (t.val * (b * q)), Nat.cast_mul c.val,
          Nat.cast_mul t.val]
        linear_combination hdec
      have e' : ((b * m * q : ℕ) : ℤ) = (m : ℤ) * ((b * q : ℕ) : ℤ) := by
        push_cast
        ring
      rw [e, e']
      exact mul_dvd_mul_right hmt _
    rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast] at h
    rw [hz, h]
  have hval : z.val = t.val * (b * q) + r := by rw [hz', ZMod.val_natCast_of_lt hlt]
  refine ⟨?_, ?_⟩
  · have h : z.val / (b * q) = t.val := by
      rw [hval, Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hrlt, Nat.zero_add]
    rw [h, ZMod.natCast_zmod_val]
  · rw [hval, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrlt]

/-- The number of tiles crossed from the centre of a tile to a site at signed distance `v`. -/
private theorem twoTori_quot (b q : ℕ) [NeZero b] [NeZero q] (v : ℤ) :
    ((((b / 2 * q : ℕ) : ℤ) + v) / ((b * q : ℕ) : ℤ)).natAbs * (b * q) + 1 ≤
      v.natAbs + b * q := by
  have hp : 0 < b * q := Nat.mul_pos (Nat.pos_of_neZero b) (Nat.pos_of_neZero q)
  have hpz : (0 : ℤ) < ((b * q : ℕ) : ℤ) := by exact_mod_cast hp
  have hh : 2 * (b / 2 * q) ≤ b * q := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right q (Nat.mul_div_le b 2)
  have hr0 := Int.emod_nonneg (((b / 2 * q : ℕ) : ℤ) + v) hpz.ne'
  have hrp := Int.emod_lt_of_pos (((b / 2 * q : ℕ) : ℤ) + v) hpz
  have hdec := Int.mul_ediv_add_emod (((b / 2 * q : ℕ) : ℤ) + v) ((b * q : ℕ) : ℤ)
  set a : ℤ := (((b / 2 * q : ℕ) : ℤ) + v) / ((b * q : ℕ) : ℤ) with ha
  set r : ℤ := (((b / 2 * q : ℕ) : ℤ) + v) % ((b * q : ℕ) : ℤ) with hr
  have key : (a.natAbs : ℤ) * ((b * q : ℕ) : ℤ) + 1 ≤ (v.natAbs : ℤ) + ((b * q : ℕ) : ℤ) := by
    have hhz : 2 * ((b / 2 * q : ℕ) : ℤ) ≤ ((b * q : ℕ) : ℤ) := by exact_mod_cast hh
    have hh0 : (0 : ℤ) ≤ ((b / 2 * q : ℕ) : ℤ) := Int.natCast_nonneg _
    have hv1 : v ≤ (v.natAbs : ℤ) := by omega
    have hv2 : -v ≤ (v.natAbs : ℤ) := by omega
    rcases Int.natAbs_eq a with h | h
    · have e : (a.natAbs : ℤ) * ((b * q : ℕ) : ℤ) = ((b * q : ℕ) : ℤ) * a := by
        rw [← h, mul_comm]
      omega
    · have e : (a.natAbs : ℤ) * ((b * q : ℕ) : ℤ) = -(((b * q : ℕ) : ℤ) * a) := by
        have h' : (a.natAbs : ℤ) = -a := by omega
        rw [h', neg_mul, mul_comm]
      omega
  exact_mod_cast key

/-- About the centres of two tiles the map of the sites is the map of the tiles, with the same
position inside a tile, §63.3 [ss:localize:3]. -/
theorem nearMap_tile (c₀ : Site m₀) (c : Site m) {K : ℕ} (hK₀ : 2 * K + 2 * (b * q) < b * m₀ * q)
    (hK : 2 * K + 2 * (b * q) < b * m * q) {x : Site (b * m₀ * q)}
    (hx : torusDist x (centreSite b q m₀ c₀) ≤ K) :
    let y := nearMap (b * m₀ * q) (b * m * q) (centreSite b q m₀ c₀) (centreSite b q m c) x
    tileOf b q m y = nearMap m₀ m c₀ c (tileOf b q m₀ x) ∧ tilePos b q m y = tilePos b q m₀ x ∧
      2 * (b * q) * torusDist (tileOf b q m₀ x) c₀ ≤ 2 * K + 2 * (b * q) := by
  intro y
  have hp : 0 < b * q := Nat.mul_pos (Nat.pos_of_neZero b) (Nat.pos_of_neZero q)
  rw [twoTori_dist] at hx
  set v1 := (x - centreSite b q m₀ c₀).1.valMinAbs with hv1
  set v2 := (x - centreSite b q m₀ c₀).2.valMinAbs with hv2
  have w1 : v1.natAbs ≤ K := le_trans (le_max_left _ _) hx
  have w2 : v2.natAbs ≤ K := le_trans (le_max_right _ _) hx
  have hx1 : x.1 = ((c₀.1.val * (b * q) + b / 2 * q : ℕ) : ZMod (b * m₀ * q)) +
      (v1 : ZMod (b * m₀ * q)) := by
    rw [hv1, ZMod.coe_valMinAbs, Prod.fst_sub]
    exact (add_sub_cancel _ _).symm
  have hx2 : x.2 = ((c₀.2.val * (b * q) + b / 2 * q : ℕ) : ZMod (b * m₀ * q)) +
      (v2 : ZMod (b * m₀ * q)) := by
    rw [hv2, ZMod.coe_valMinAbs, Prod.snd_sub]
    exact (add_sub_cancel _ _).symm
  have hy1 : y.1 = ((c.1.val * (b * q) + b / 2 * q : ℕ) : ZMod (b * m * q)) +
      (v1 : ZMod (b * m * q)) := rfl
  have hy2 : y.2 = ((c.2.val * (b * q) + b / 2 * q : ℕ) : ZMod (b * m * q)) +
      (v2 : ZMod (b * m * q)) := rfl
  obtain ⟨X1, P1⟩ := twoTori_digit c₀.1 v1 x.1 hx1
  obtain ⟨X2, P2⟩ := twoTori_digit c₀.2 v2 x.2 hx2
  obtain ⟨Y1, Q1⟩ := twoTori_digit c.1 v1 y.1 hy1
  obtain ⟨Y2, Q2⟩ := twoTori_digit c.2 v2 y.2 hy2
  have A1 := twoTori_quot b q v1
  have A2 := twoTori_quot b q v2
  set a1 : ℤ := (((b / 2 * q : ℕ) : ℤ) + v1) / ((b * q : ℕ) : ℤ) with ha1
  set a2 : ℤ := (((b / 2 * q : ℕ) : ℤ) + v2) / ((b * q : ℕ) : ℤ) with ha2
  have hfit : ∀ a : ℤ, ∀ v : ℤ, v.natAbs ≤ K → a.natAbs * (b * q) + 1 ≤ v.natAbs + b * q →
      2 * a.natAbs < m₀ := by
    intro a v hv h
    refine Nat.lt_of_mul_lt_mul_right (a := b * q) ?_
    have e : b * m₀ * q = m₀ * (b * q) := by ring
    rw [Nat.mul_assoc]
    omega
  have hd1 : (tileOf b q m₀ x - c₀).1 = (a1 : ZMod m₀) := by
    change ((x.1.val / (b * q) : ℕ) : ZMod m₀) - c₀.1 = _
    rw [X1, add_sub_cancel_left]
  have hd2 : (tileOf b q m₀ x - c₀).2 = (a2 : ZMod m₀) := by
    change ((x.2.val / (b * q) : ℕ) : ZMod m₀) - c₀.2 = _
    rw [X2, add_sub_cancel_left]
  refine ⟨?_, ?_, ?_⟩
  · refine Prod.ext ?_ ?_
    · change ((y.1.val / (b * q) : ℕ) : ZMod m) =
        c.1 + ((tileOf b q m₀ x - c₀).1.valMinAbs : ZMod m)
      rw [Y1, hd1, twoTori_valMinAbs le_rfl (hfit a1 v1 w1 A1)]
    · change ((y.2.val / (b * q) : ℕ) : ZMod m) =
        c.2 + ((tileOf b q m₀ x - c₀).2.valMinAbs : ZMod m)
      rw [Y2, hd2, twoTori_valMinAbs le_rfl (hfit a2 v2 w2 A2)]
  · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · change y.1.val % (b * q) = x.1.val % (b * q)
      rw [Q1, P1]
    · change y.2.val % (b * q) = x.2.val % (b * q)
      rw [Q2, P2]
  · rw [twoTori_dist, hd1, hd2, twoTori_valMinAbs le_rfl (hfit a1 v1 w1 A1),
      twoTori_valMinAbs le_rfl (hfit a2 v2 w2 A2)]
    have key : ∀ t : ℕ, t * (b * q) + 1 ≤ K + b * q → 2 * (b * q) * t ≤ 2 * K + 2 * (b * q) := by
      intro t ht
      have e : 2 * (b * q) * t = 2 * (t * (b * q)) := by ring
      omega
    rcases max_choice a1.natAbs a2.natAbs with h | h <;> rw [h]
    · exact key _ (by omega)
    · exact key _ (by omega)

/-- The tiles that meet the square annulus between `r` and `r'` units about the centre of `c`,
§63.3 [ss:localize:3]. -/
def ringTiles (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m] (c : Site m) (r r' : ℝ) :
    Set (Site m) :=
  {d | ∃ x : Site (b * m * q), tileOf b q m x = d ∧ r ≤ unitDist x (centreSite b q m c) ∧
    unitDist x (centreSite b q m c) ≤ r'}

/-- Two sites of one tile are at distance less than the side of a tile. -/
private theorem twoTori_same (x y : Site (b * m * q)) (h : tileOf b q m x = tileOf b q m y) :
    torusDist x y + 1 ≤ b * q := by
  have hp : 0 < b * q := Nat.mul_pos (Nat.pos_of_neZero b) (Nat.pos_of_neZero q)
  have hlt : ∀ z : ZMod (b * m * q), z.val / (b * q) < m := fun z => by
    rw [Nat.div_lt_iff_lt_mul hp]
    have e : m * (b * q) = b * m * q := by ring
    rw [e]
    exact ZMod.val_lt z
  have coord : ∀ z w : ZMod (b * m * q),
      ((z.val / (b * q) : ℕ) : ZMod m) = ((w.val / (b * q) : ℕ) : ZMod m) →
      cyclicDist z w ≤ b * q - 1 := by
    intro z w hzw
    have hd : z.val / (b * q) = w.val / (b * q) := by
      have h' := congrArg ZMod.val hzw
      rwa [ZMod.val_natCast_of_lt (hlt z), ZMod.val_natCast_of_lt (hlt w)] at h'
    refine twoTori_cyc_le (w := (z.val : ℤ) - w.val) ?_ ?_
    · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
    · have h1 := Nat.div_add_mod z.val (b * q)
      have h2 := Nat.div_add_mod w.val (b * q)
      rw [hd] at h1
      have h3 := Nat.mod_lt z.val hp
      have h4 := Nat.mod_lt w.val hp
      omega
  have c1 := coord x.1 y.1 (congrArg Prod.fst h)
  have c2 := coord x.2 y.2 (congrArg Prod.snd h)
  have hmax : torusDist x y ≤ b * q - 1 := max_le c1 c2
  omega

/-- The tile of a site within `T` of the centre of the tile `c` is within `(T + bq - 1) / (bq)`
tiles of `c`. -/
private theorem twoTori_reach (c : Site m) (x : Site (b * m * q)) :
    torusDist (tileOf b q m x) c * (b * q) + 1 ≤ torusDist x (centreSite b q m c) + b * q := by
  have hp : 0 < b * q := Nat.mul_pos (Nat.pos_of_neZero b) (Nat.pos_of_neZero q)
  have coord : ∀ (d : ZMod m) (z u : ZMod (b * m * q)),
      u = ((d.val * (b * q) + b / 2 * q : ℕ) : ZMod (b * m * q)) →
      cyclicDist ((z.val / (b * q) : ℕ) : ZMod m) d * (b * q) + 1 ≤
        (z - u).valMinAbs.natAbs + b * q := by
    intro d z u hu
    have hz : z = ((d.val * (b * q) + b / 2 * q : ℕ) : ZMod (b * m * q)) +
        ((z - u).valMinAbs : ZMod (b * m * q)) := by
      rw [ZMod.coe_valMinAbs, ← hu]
      exact (add_sub_cancel _ _).symm
    have hX := (twoTori_digit d _ z hz).1
    have hA := twoTori_quot b q (z - u).valMinAbs
    refine le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) 1) hA
    exact twoTori_cyc_le (by rw [hX, add_sub_cancel_left]) le_rfl
  have c1 := coord c.1 x.1 (centreSite b q m c).1 rfl
  have c2 := coord c.2 x.2 (centreSite b q m c).2 rfl
  rw [twoTori_dist x, Prod.fst_sub, Prod.snd_sub]
  rcases max_choice (cyclicDist (tileOf b q m x).1 c.1) (cyclicDist (tileOf b q m x).2 c.2)
    with h | h
  · unfold torusDist
    rw [h]
    exact le_trans c1 (Nat.add_le_add_right (le_max_left _ _) _)
  · unfold torusDist
    rw [h]
    exact le_trans c2 (Nat.add_le_add_right (le_max_right _ _) _)

/-- Annuli at distance at least `b` units meet disjoint sets of tiles, and an annulus of outer
radius `r'` meets at most `(2 r'/b + 3)²` tiles, §63.3 [ss:localize:3]. -/
theorem ringTiles_disjoint (c : Site m) {r₁ r₁' r₂ r₂' : ℝ} (h : r₁' + b ≤ r₂) (h₁ : 0 ≤ r₁') :
    Disjoint (ringTiles b q m c r₁ r₁') (ringTiles b q m c r₂ r₂') ∧
      ((ringTiles b q m c r₁ r₁').ncard : ℝ) ≤ (2 * r₁' / b + 3) ^ 2 := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_neZero b
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro d ⟨x, hxd, -, hx⟩ ⟨y, hyd, hy, -⟩
    have hs := twoTori_same y x (hyd.trans hxd.symm)
    have ht : torusDist y (centreSite b q m c) ≤
        torusDist y x + torusDist x (centreSite b q m c) :=
      Anderson2D.Return.transferSquares_torusDist_triangle y x (centreSite b q m c)
    have hn : torusDist y (centreSite b q m c) + 1 ≤ torusDist x (centreSite b q m c) + b * q := by
      omega
    have hr : (torusDist y (centreSite b q m c) : ℝ) + 1 ≤
        torusDist x (centreSite b q m c) + b * q := by exact_mod_cast hn
    unfold unitDist at hx hy
    rw [div_le_iff₀ hq] at hx
    rw [le_div_iff₀ hq] at hy
    have hm := mul_le_mul_of_nonneg_right h hq.le
    linarith
  · set k : ℕ := ⌊r₁' / b + 1⌋₊ with hk
    have hsub : ringTiles b q m c r₁ r₁' ⊆
        ↑(Finset.univ.filter fun d : Site m => torusDist d c ≤ k) := by
      rintro d ⟨x, hxd, -, hx⟩
      rw [Finset.coe_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hA := twoTori_reach c x
      rw [hxd] at hA
      have hr : (torusDist d c : ℝ) * (b * q) + 1 ≤
          torusDist x (centreSite b q m c) + b * q := by exact_mod_cast hA
      unfold unitDist at hx
      rw [div_le_iff₀ hq] at hx
      refine Nat.le_floor ?_
      rw [div_add_one hb.ne', le_div_iff₀ hb]
      refine le_of_mul_le_mul_right ?_ hq
      linear_combination hr + hx
    have hcard : (ringTiles b q m c r₁ r₁').ncard ≤ (2 * k + 1) ^ 2 := by
      refine le_trans (Set.ncard_le_ncard hsub (Finset.finite_toSet _)) ?_
      rw [Set.ncard_coe_finset]
      exact tile_ball_card c k
    have hkr : (k : ℝ) ≤ r₁' / b + 1 := Nat.floor_le (by positivity)
    have h2 : 2 * (k : ℝ) + 1 ≤ 2 * r₁' / b + 3 := by
      rw [mul_div_assoc]
      linarith
    calc ((ringTiles b q m c r₁ r₁').ncard : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by
          exact_mod_cast hcard
      _ ≤ (2 * r₁' / b + 3) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2

end Tiles

end AndersonEdge
