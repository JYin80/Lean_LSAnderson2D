module

public import AndersonEdge.Restart.Sampling

/-!
# The map between two grids of one torus

§23.1 [sub:warm-lift-1]: the fine grid and the primed grid are viewed in the same scaled torus of
side `S = hL = h'L'`. The map `x ↦ a(x)` is a product map, its fibers are rectangles with
`N_a = (h'/h)²(1 + O(h/h'))` sites, and the squares of the common partition are unions of fibers.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

variable {l l' : ℕ}

/-- The product map `a(x)` of §23.1 [sub:warm-lift-1] from its two coordinates. -/
def fibreSite (a₀ : ZMod l → ZMod l') (x : Site l) : Site l' := (a₀ x.1, a₀ x.2)

/-- The number `N_a` of fine sites above `a`, before (23.3) [eq:G42]. -/
def fibreCard [NeZero l] (a₀ : ZMod l → ZMod l') (b : Site l') : ℕ :=
  (Finset.univ.filter fun x : Site l => fibreSite a₀ x = b).card

/-- The map between the two grids of §23.1 [sub:warm-lift-1], with the relative tolerance `η` in the
fiber counts and the absolute tolerance `η` in the scaled distances. The identity on one grid is
the case of the direct mesh. -/
structure LiftMap [NeZero l] [NeZero l'] (h h' η : ℝ) (a₀ : ZMod l → ZMod l') : Prop where
  /-- The two meshes. -/
  mesh : 0 < h ∧ h ≤ h' ∧ h' ≤ 1
  /-- The common scaled side. -/
  side : h * l = h' * l'
  /-- The map is monotone along the circle. -/
  step : ∀ s, a₀ (s + 1) = a₀ s ∨ a₀ (s + 1) = a₀ s + 1
  /-- Every primed site has a fiber. -/
  onto : Function.Surjective a₀
  /-- The preimage of an arc of `p` primed sites has the scaled length `h'p` up to one fine step. -/
  arc : ∀ (b : ZMod l') (p : ℕ), p ≤ l' →
    |h * ((Finset.univ.filter fun s => (a₀ s - b).val < p).card : ℝ) - h' * p| ≤ h
  /-- The preimage of an arc is an arc: the map winds once around the circle. -/
  preimage : ∀ (b : ZMod l') (p : ℕ), p ≤ l' → ∃ a : ZMod l, ∀ s, (a₀ s - b).val < p ↔
    (s - a).val < (Finset.univ.filter fun t => (a₀ t - b).val < p).card
  /-- `|h²N_a − (h')²| ≤ η(h')²`. -/
  count : ∀ b, |h ^ 2 * (fibreCard a₀ b : ℝ) - h' ^ 2| ≤ η * h' ^ 2
  /-- The scaled distances agree up to `η`. -/
  dist : ∀ x y, |h' * (torusDist (fibreSite a₀ x) (fibreSite a₀ y) : ℝ) - h * torusDist x y| ≤ η

/-- The lift of a partition of the primed grid: each cell is the union of the fibers over a primed
cell, §23.3 [sub:warm-lift-3]. -/
def liftCells (a₀ : ZMod l → ZMod l') (cg' : CellGrid l') : CellGrid l :=
  ⟨cg'.k₁, cg'.k₂, fun s => cg'.cx (a₀ s), fun s => cg'.cy (a₀ s)⟩

/-- The common partition of §23.1 [sub:warm-lift-1] into squares of side `δ = h'p`: exact squares of
`p × p` primed sites, their lifts to the fine grid, and representatives `o` above the
representatives `o'`. Any choice of `o'` in the squares with distances at least `p/2` is allowed;
the sites nearest to the centers of the squares have distances at least `max(1, p − 1)`. -/
structure CellPair [NeZero l] [NeZero l'] (h h' δ : ℝ) (a₀ : ZMod l → ZMod l') (cg' : CellGrid l')
    (o : Site l → Site l) (o' : Site l' → Site l') (p : ℕ) : Prop where
  /-- `δ = h'p` with `p ≥ 1`. -/
  size : 1 ≤ p ∧ δ = h' * p
  /-- The primed cells have exactly `p²` sites. -/
  exact : cg'.Comparable 1 1 p
  /-- The primed partition with its representatives. -/
  coarse : CellSampling cg' o' p
  /-- The fine partition with its representatives. -/
  fine : CellSampling (liftCells a₀ cg') o (δ / h)
  /-- The representatives correspond. -/
  rep : ∀ x, fibreSite a₀ (o x) = o' (fibreSite a₀ x)
  /-- Distinct representatives of the primed grid have distance at least `p/2`. -/
  sep : ∀ a b, o' a = a → o' b = b → a ≠ b → (p : ℝ) / 2 ≤ torusDist a b

/-- The representative of `s − t` across the origin of the circle. -/
private lemma map_sub_val_of_lt {m : ℕ} [NeZero m] {s t : ZMod m} (h : s.val < t.val) :
    (s - t).val = m + s.val - t.val := by
  have ht := ZMod.val_lt t
  have e : s - t = ((m + s.val - t.val : ℕ) : ZMod m) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast_of_lt (by omega)]

/-- Membership in a cyclic arc of `n ≤ m` sites, in representatives. -/
private lemma map_mem_arc {m : ℕ} [NeZero m] (s a : ZMod m) {n : ℕ} (hn : n ≤ m) :
    (s - a).val < n ↔ a.val ≤ s.val ∧ s.val < a.val + n ∨ s.val + m < a.val + n := by
  have hs := ZMod.val_lt s
  have ha := ZMod.val_lt a
  rcases le_or_gt a.val s.val with h | h
  · rw [ZMod.val_sub h]
    omega
  · rw [map_sub_val_of_lt h]
    omega

/-- A cyclic arc of `n ≤ m` sites has `n` sites. -/
private lemma map_card_arc {m : ℕ} [NeZero m] (a : ZMod m) {n : ℕ} (hn : n ≤ m) :
    (Finset.univ.filter fun s => (s - a).val < n).card = n := by
  have e : (Finset.univ.filter fun s => (s - a).val < n) =
      (Finset.range n).image fun i : ℕ => a + (i : ZMod m) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · exact fun h => ⟨_, h, by rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩
    · rintro ⟨i, hi, rfl⟩
      rwa [add_sub_cancel_left, ZMod.val_natCast_of_lt (hi.trans_le hn)]
  rw [e, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  have hi' := (Finset.mem_range.1 (Finset.mem_coe.1 hi)).trans_le hn
  have hj' := (Finset.mem_range.1 (Finset.mem_coe.1 hj)).trans_le hn
  have := congrArg ZMod.val (add_left_cancel h)
  rwa [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] at this

/-- `N_a` is the product of the two fiber lengths. -/
private lemma map_fibreCard [NeZero l] (a₀ : ZMod l → ZMod l') (b : Site l') :
    fibreCard a₀ b = (Finset.univ.filter fun s => a₀ s = b.1).card *
      (Finset.univ.filter fun s => a₀ s = b.2).card := by
  have e : (Finset.univ.filter fun x : Site l => fibreSite a₀ x = b) =
      (Finset.univ.filter fun s => a₀ s = b.1) ×ˢ (Finset.univ.filter fun s => a₀ s = b.2) := by
    ext x
    simp [fibreSite, Prod.ext_iff]
  rw [fibreCard, e, Finset.card_product]

/-- The cell of a site in the lifted partition is the primed cell of its image. -/
private lemma map_cell (a₀ : ZMod l → ZMod l') (cg' : CellGrid l') (x : Site l) :
    (liftCells a₀ cg').cell x = cg'.cell (fibreSite a₀ x) := by
  simp only [CellGrid.cell, liftCells, fibreSite]

/-- `s ↦ ⌊s·l'/l⌋`, the map of §23.1 [sub:warm-lift-1] in one coordinate. -/
def map_floor (l l' : ℕ) (s : ZMod l) : ZMod l' := ((s.val * l' / l : ℕ) : ZMod l')

/-- The first fine site `⌈k·l/l'⌉` above the primed site `k`. -/
def map_ceil (l l' k : ℕ) : ℕ := (k * l + l' - 1) / l'

private lemma map_floor_val [NeZero l] [NeZero l'] (s : ZMod l) :
    (map_floor l l' s).val = s.val * l' / l := by
  refine ZMod.val_natCast_of_lt ?_
  rw [Nat.div_lt_iff_lt_mul (NeZero.pos l), mul_comm l']
  exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt s) (NeZero.pos l')

private lemma map_le_floor_iff [NeZero l] [NeZero l'] (v k : ℕ) :
    k ≤ v * l' / l ↔ map_ceil l l' k ≤ v := by
  have hl' := NeZero.pos l'
  have e : map_ceil l l' k ≤ v ↔ map_ceil l l' k < v + 1 := Nat.lt_succ_iff.symm
  rw [Nat.le_div_iff_mul_le (NeZero.pos l), e, map_ceil, Nat.div_lt_iff_lt_mul hl', add_mul,
    one_mul]
  omega

private lemma map_ceil_spec [NeZero l'] (k : ℕ) :
    k * l ≤ map_ceil l l' k * l' ∧ map_ceil l l' k * l' < k * l + l' := by
  have hl' := NeZero.pos l'
  have h1 := Nat.div_add_mod (k * l + l' - 1) l'
  have h2 := Nat.mod_lt (k * l + l' - 1) hl'
  rw [mul_comm l'] at h1
  unfold map_ceil
  omega

private lemma map_ceil_mono {k m : ℕ} (h : k ≤ m) : map_ceil l l' k ≤ map_ceil l l' m :=
  Nat.div_le_div_right
    (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) _)

private lemma map_ceil_add [NeZero l'] (k : ℕ) :
    map_ceil l l' (k + l') = map_ceil l l' k + l := by
  have hl' := NeZero.pos l'
  unfold map_ceil
  rw [show (k + l') * l + l' - 1 = k * l + l' - 1 + l * l' by
    rw [add_mul, mul_comm l' l]; omega, Nat.add_mul_div_right _ _ hl']

private lemma map_ceil_lt [NeZero l] [NeZero l'] (hll : l' ≤ l) {b : ℕ} (hb : b < l') :
    map_ceil l l' b < l := by
  have hl := NeZero.pos l
  have h1 : (b + 1) * l ≤ l' * l := Nat.mul_le_mul_right _ hb
  have h2 : map_ceil l l' b ≤ l - 1 := by
    refine (map_le_floor_iff _ _).1 ?_
    rw [Nat.le_div_iff_mul_le hl, Nat.sub_mul, one_mul, mul_comm l l']
    rw [add_mul, one_mul] at h1
    omega
  omega

/-- The preimage under `⌊s·l'/l⌋` of the arc of `p` primed sites at `b` is the arc of `n` fine
sites at `⌈b·l/l'⌉`, and `|n·l' − p·l| < l'`. -/
private lemma map_floor_arc [NeZero l] [NeZero l'] (hll : l' ≤ l) (b : ZMod l') {p : ℕ}
    (hp : p ≤ l') : ∃ (a : ZMod l) (n : ℕ), n ≤ l ∧
      (∀ s, (map_floor l l' s - b).val < p ↔ (s - a).val < n) ∧
      p * l < n * l' + l' ∧ n * l' < p * l + l' := by
  have hl := NeZero.pos l
  obtain ⟨c, hc⟩ : ∃ c, c = map_ceil l l' b.val := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = map_ceil l l' (b.val + p) := ⟨_, rfl⟩
  have hcd : c ≤ d := hc ▸ hd ▸ map_ceil_mono (Nat.le_add_right _ _)
  have hdl : d ≤ c + l := by
    rw [hc, hd, ← map_ceil_add]
    exact map_ceil_mono (Nat.add_le_add_left hp _)
  have hcl : c < l := hc ▸ map_ceil_lt hll (ZMod.val_lt b)
  have hnl : d - c ≤ l := by omega
  have hav : ((c : ℕ) : ZMod l).val = c := ZMod.val_natCast_of_lt hcl
  refine ⟨(c : ZMod l), d - c, hnl, fun s => ?_, ?_⟩
  · rw [map_mem_arc _ _ hp, map_mem_arc _ _ hnl, hav, map_floor_val, Nat.add_sub_cancel' hcd]
    have e1 : b.val ≤ s.val * l' / l ↔ c ≤ s.val := hc ▸ map_le_floor_iff _ _
    have e2 : s.val * l' / l < b.val + p ↔ s.val < d := by
      rw [← not_le, ← not_le, hd, map_le_floor_iff]
    have e3 : s.val * l' / l + l' < b.val + p ↔ s.val + l < d := by
      have e : (s.val + l) * l' / l = s.val * l' / l + l' := by
        rw [add_mul, mul_comm l l', Nat.add_mul_div_right _ _ hl]
      rw [← e, ← not_le, ← not_le, hd, map_le_floor_iff]
    rw [e1, e2, e3]
  · have s1 : (b.val + p) * l ≤ d * l' ∧ d * l' < (b.val + p) * l + l' :=
      hd ▸ map_ceil_spec _
    have s2 : b.val * l ≤ c * l' ∧ c * l' < b.val * l + l' := hc ▸ map_ceil_spec _
    have e : (d - c) * l' + c * l' = d * l' := by
      rw [← add_mul, Nat.sub_add_cancel hcd]
    rw [add_mul] at s1
    omega

/-- The count `|n·l' − p·l| < l'` as a bound `|hn − h'p| ≤ h` of scaled lengths. -/
private lemma map_arc_len [NeZero l'] {h h' : ℝ} (hh : 0 < h) (hs : h * l = h' * l') {n p : ℕ}
    (h1 : p * l < n * l' + l') (h2 : n * l' < p * l + l') : |h * n - h' * p| ≤ h := by
  have hl' : (0 : ℝ) < l' := by exact_mod_cast NeZero.pos l'
  have a : (p : ℝ) * l ≤ n * l' + l' := by exact_mod_cast h1.le
  have b : (n : ℝ) * l' ≤ p * l + l' := by exact_mod_cast h2.le
  have e : (l' : ℝ) * (h * n - h' * p) = h * (n * l' - p * l) := by
    linear_combination (p : ℝ) * hs
  have c := mul_le_mul_of_nonneg_left (show -(l' : ℝ) ≤ n * l' - p * l by linarith) hh.le
  have d := mul_le_mul_of_nonneg_left (show (n : ℝ) * l' - p * l ≤ l' by linarith) hh.le
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_left ?_ hl'
    rw [e]
    linarith
  · refine le_of_mul_le_mul_left ?_ hl'
    rw [e]
    linarith

/-- The periodic distance of two representatives in order. -/
private lemma map_cyc {m : ℕ} [NeZero m] {s t : ZMod m} (h : t.val ≤ s.val) :
    cyclicDist s t = min (s.val - t.val) (m - (s.val - t.val)) := by
  unfold cyclicDist
  rw [← neg_sub s t, ZMod.neg_val, ZMod.val_sub h]
  split_ifs with h0
  · have : s.val - t.val = 0 := by rw [← ZMod.val_sub h, h0, ZMod.val_zero]
    omega
  · rfl

/-- The scaled distances in one coordinate differ by at most `h'`. -/
private lemma map_floor_dist [NeZero l] [NeZero l'] {h h' : ℝ} (h0 : 0 < h')
    (hs : h * l = h' * l') (s t : ZMod l) :
    |h' * (cyclicDist (map_floor l l' s) (map_floor l l' t) : ℝ) - h * cyclicDist s t| ≤ h' := by
  have key : ∀ s t : ZMod l, t.val ≤ s.val →
      |h' * (cyclicDist (map_floor l l' s) (map_floor l l' t) : ℝ) - h * cyclicDist s t| ≤
        h' := fun s t hts => by
    have hl := NeZero.pos l
    have hlR : (0 : ℝ) < l := by exact_mod_cast hl
    have hq : (map_floor l l' t).val ≤ (map_floor l l' s).val := by
      rw [map_floor_val, map_floor_val]
      exact Nat.div_le_div_right (Nat.mul_le_mul_right _ hts)
    rw [map_cyc hq, map_cyc hts]
    have hqs := ZMod.val_lt (map_floor l l' s)
    have hsl := ZMod.val_lt s
    rw [map_floor_val, map_floor_val] at *
    obtain ⟨qs, eqs⟩ : ∃ q, q = s.val * l' / l := ⟨_, rfl⟩
    obtain ⟨qt, eqt⟩ : ∃ q, q = t.val * l' / l := ⟨_, rfl⟩
    have a1 : qs * l ≤ s.val * l' := eqs ▸ Nat.div_mul_le_self _ _
    have a2 : s.val * l' < qs * l + l := eqs ▸ Nat.lt_div_mul_add hl
    have b1 : qt * l ≤ t.val * l' := eqt ▸ Nat.div_mul_le_self _ _
    have b2 : t.val * l' < qt * l + l := eqt ▸ Nat.lt_div_mul_add hl
    rw [← eqs, ← eqt] at hq ⊢
    rw [← eqs] at hqs
    obtain ⟨D, hD⟩ : ∃ D, D = s.val - t.val := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E, E = qs - qt := ⟨_, rfl⟩
    have hDl : D ≤ l := by omega
    have hEl : E ≤ l' := by omega
    have eD : (D : ℝ) = (s.val : ℝ) - t.val := by rw [hD, Nat.cast_sub hts]
    have eE : (E : ℝ) = (qs : ℝ) - qt := by rw [hE, Nat.cast_sub hq]
    have a1' : (qs : ℝ) * l ≤ s.val * l' := by exact_mod_cast a1
    have a2' : (s.val : ℝ) * l' ≤ qs * l + l := by exact_mod_cast a2.le
    have b1' : (qt : ℝ) * l ≤ t.val * l' := by exact_mod_cast b1
    have b2' : (t.val : ℝ) * l' ≤ qt * l + l := by exact_mod_cast b2.le
    have hdiff : |(E : ℝ) * l - D * l'| ≤ l := by
      rw [eD, eE, abs_le]
      constructor <;> linarith
    have e1 : (l : ℝ) * (h' * E - h * D) = h' * (E * l - D * l') := by
      linear_combination -(D : ℝ) * hs
    have main : |h' * E - h * D| ≤ h' := by
      refine le_of_mul_le_mul_left ?_ hlR
      calc (l : ℝ) * |h' * E - h * D| = |(l : ℝ) * (h' * E - h * D)| := by
            rw [abs_mul, abs_of_pos hlR]
        _ = h' * |(E : ℝ) * l - D * l'| := by rw [e1, abs_mul, abs_of_pos h0]
        _ ≤ h' * l := mul_le_mul_of_nonneg_left hdiff h0.le
        _ = l * h' := mul_comm _ _
    have other : |h' * ((l' - E : ℕ) : ℝ) - h * ((l - D : ℕ) : ℝ)| ≤ h' := by
      have e2 : h' * ((l' - E : ℕ) : ℝ) - h * ((l - D : ℕ) : ℝ) = -(h' * E - h * D) := by
        rw [Nat.cast_sub hEl, Nat.cast_sub hDl]
        linear_combination -hs
      rw [e2, abs_neg]
      exact main
    rw [← hD, ← hE, Nat.cast_min, Nat.cast_min, mul_min_of_nonneg _ _ h0.le,
      mul_min_of_nonneg _ _ (show 0 ≤ h by
        have : 0 ≤ h * l := hs ▸ mul_nonneg h0.le (Nat.cast_nonneg _)
        exact nonneg_of_mul_nonneg_left this hlR)]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le main other)
  rcases le_total t.val s.val with hts | hts
  · exact key s t hts
  · have c : ∀ {m : ℕ} (x y : ZMod m), cyclicDist x y = cyclicDist y x := fun x y =>
      min_comm _ _
    rw [c (map_floor l l' s), c s]
    exact key t s hts

/-- The map of §23.1 [sub:warm-lift-1] exists for `L' ≤ L` and `hL = h'L'`, with the tolerance
`3h/h' + h'`; for `h ≤ u^{−B}h'` and `h' ≤ u^{−B}` this is `O(u^{−B})`. -/
theorem liftMap_exists {l l' : ℕ} [NeZero l] [NeZero l'] {h h' : ℝ} (hh : 0 < h) (hh' : h ≤ h')
    (h1 : h' ≤ 1) (hs : h * l = h' * l') :
    ∃ a₀ : ZMod l → ZMod l', LiftMap h h' (3 * h / h' + h') a₀ := by
  have hl := NeZero.pos l
  have hl' := NeZero.pos l'
  have h0 : 0 < h' := hh.trans_le hh'
  have hll : l' ≤ l := by
    have : h * (l' : ℝ) ≤ h * l := by
      rw [hs]
      exact mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg _)
    exact_mod_cast le_of_mul_le_mul_left this hh
  have key : ∀ (b : ZMod l') (p : ℕ), p ≤ l' → ∃ a : ZMod l,
      (∀ s, (map_floor l l' s - b).val < p ↔
        (s - a).val < (Finset.univ.filter fun t => (map_floor l l' t - b).val < p).card) ∧
      |h * ((Finset.univ.filter fun s => (map_floor l l' s - b).val < p).card : ℝ) - h' * p| ≤
        h := fun b p hp => by
    obtain ⟨a, n, hn, hiff, c1, c2⟩ := map_floor_arc hll b hp
    have e : (Finset.univ.filter fun s => (map_floor l l' s - b).val < p).card = n := by
      rw [Finset.filter_congr fun s _ => hiff s, map_card_arc a hn]
    rw [e]
    exact ⟨a, hiff, map_arc_len hh hs c1 c2⟩
  have fib : ∀ c : ZMod l',
      |h * ((Finset.univ.filter fun s => map_floor l l' s = c).card : ℝ) - h'| ≤ h := fun c => by
    obtain ⟨_, _, hb⟩ := key c 1 hl'
    have e : (Finset.univ.filter fun s => (map_floor l l' s - c).val < 1) =
        Finset.univ.filter fun s => map_floor l l' s = c :=
      Finset.filter_congr fun s _ => by rw [Nat.lt_one_iff, ZMod.val_eq_zero, sub_eq_zero]
    rwa [e, Nat.cast_one, mul_one] at hb
  refine ⟨map_floor l l', ⟨hh, hh', h1⟩, hs, fun s => ?_, fun b => ?_,
    fun b p hp => (key b p hp).choose_spec.2,
    fun b p hp => ⟨_, (key b p hp).choose_spec.1⟩, fun b => ?_, fun x y => ?_⟩
  · have hsv := ZMod.val_lt s
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hsv) with h2 | h2
    · right
      have e1 : s + 1 = 0 := by
        have : ((s.val + 1 : ℕ) : ZMod l) = 0 := by
          rw [show s.val + 1 = l from h2]
          exact ZMod.natCast_self l
        rwa [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at this
      have e2 : s.val * l' / l + 1 = l' := by
        have a : s.val * l' / l < l' := by
          rw [Nat.div_lt_iff_lt_mul hl, mul_comm l']
          exact Nat.mul_lt_mul_of_pos_right hsv hl'
        have b : l' - 1 ≤ s.val * l' / l := by
          rw [Nat.le_div_iff_mul_le hl, show s.val = l - 1 by omega, Nat.sub_mul, Nat.sub_mul,
            one_mul, one_mul, mul_comm l]
          omega
        omega
      have e3 := congrArg (fun n : ℕ => (n : ZMod l')) e2
      simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at e3
      rw [e1]
      unfold map_floor
      rw [ZMod.val_zero, Nat.zero_mul, Nat.zero_div, Nat.cast_zero]
      exact e3.symm
    · have e1 : (s + 1).val = s.val + 1 := by
        have : s + 1 = ((s.val + 1 : ℕ) : ZMod l) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [this, ZMod.val_natCast_of_lt h2]
      have a : s.val * l' / l ≤ (s.val + 1) * l' / l :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _))
      have b : (s.val + 1) * l' / l ≤ s.val * l' / l + 1 := by
        rw [← Nat.add_div_right _ hl]
        exact Nat.div_le_div_right (by rw [add_mul, one_mul]; omega)
      unfold map_floor
      rw [e1]
      rcases eq_or_lt_of_le a with c | c
      · exact Or.inl (by rw [← c])
      · right
        rw [show (s.val + 1) * l' / l = s.val * l' / l + 1 by omega, Nat.cast_add, Nat.cast_one]
  · have hc := map_ceil_lt hll (ZMod.val_lt b)
    refine ⟨(map_ceil l l' b.val : ZMod l), ZMod.val_injective _ ?_⟩
    rw [map_floor_val, ZMod.val_natCast_of_lt hc]
    refine le_antisymm ?_ ((map_le_floor_iff _ _).2 le_rfl)
    have := (map_ceil_spec (l := l) (l' := l') b.val).2
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hl, Nat.succ_mul]
    omega
  · rw [map_fibreCard]
    have f1 := abs_le.1 (fib b.1)
    have f2 := abs_le.1 (fib b.2)
    obtain ⟨x, hx⟩ : ∃ x : ℝ,
        x = h * ((Finset.univ.filter fun s => map_floor l l' s = b.1).card : ℝ) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ,
        y = h * ((Finset.univ.filter fun s => map_floor l l' s = b.2).card : ℝ) := ⟨_, rfl⟩
    rw [← hx] at f1
    rw [← hy] at f2
    have e1 : h ^ 2 * (((Finset.univ.filter fun s => map_floor l l' s = b.1).card *
        (Finset.univ.filter fun s => map_floor l l' s = b.2).card : ℕ) : ℝ) = x * y := by
      rw [hx, hy, Nat.cast_mul]
      ring
    have e2 : (3 * h / h' + h') * h' ^ 2 = 3 * h * h' + h' ^ 3 := by
      field_simp
    rw [e1, e2, abs_le]
    have hd : 0 ≤ h' - h := by linarith
    have hy0 : 0 ≤ y := by linarith [f2.1]
    have up : x * y ≤ (h' + h) * (h' + h) :=
      mul_le_mul (by linarith [f1.2]) (by linarith [f2.2]) hy0 (by linarith)
    have low : (h' - h) * (h' - h) ≤ x * y :=
      mul_le_mul (by linarith [f1.1]) (by linarith [f2.1]) hd (by linarith [f1.1])
    have sq : h * h ≤ h * h' := mul_le_mul_of_nonneg_left hh' hh.le
    have pos : 0 < h * h' := mul_pos hh h0
    have cube : 0 ≤ h' ^ 3 := pow_nonneg h0.le 3
    constructor <;> nlinarith [mul_self_nonneg h]
  · have c1 := map_floor_dist h0 hs x.1 y.1
    have c2 := map_floor_dist h0 hs x.2 y.2
    unfold torusDist fibreSite
    rw [Nat.cast_max, Nat.cast_max, mul_max_of_nonneg _ _ h0.le, mul_max_of_nonneg _ _ hh.le]
    refine (abs_max_sub_max_le_max _ _ _ _).trans ((max_le c1 c2).trans ?_)
    exact le_add_of_nonneg_left (div_nonneg (by linarith) h0.le)

/-- On the direct mesh the identity is a map of §23.1 [sub:warm-lift-1] with every tolerance. -/
theorem liftMap_refl {l : ℕ} [NeZero l] {h η : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hη : 0 ≤ η) :
    LiftMap (l := l) (l' := l) h h η id := by
  have card : ∀ (b : ZMod l) (p : ℕ), p ≤ l →
      (Finset.univ.filter fun s => (id s - b).val < p).card = p := fun b p hp =>
    map_card_arc b hp
  have site : ∀ x : Site l, fibreSite id x = x := fun x => by simp [fibreSite]
  refine ⟨⟨hh, le_rfl, h1⟩, rfl, fun s => Or.inr (by simp), Function.surjective_id,
    fun b p hp => ?_, fun b p hp => ⟨b, fun s => ?_⟩, fun b => ?_, fun x y => ?_⟩
  · rw [card b p hp, sub_self, abs_zero]
    exact hh.le
  · rw [card b p hp, id_eq]
  · have one : ∀ c : ZMod l, (Finset.univ.filter fun s => id s = c).card = 1 := fun c => by
      simp [Finset.filter_eq']
    rw [map_fibreCard, one, one, mul_one, Nat.cast_one, mul_one, sub_self, abs_zero]
    exact mul_nonneg hη (sq_nonneg _)
  · rw [site, site, sub_self, abs_zero]
    exact hη

/-- The preimage of a primed arc under a map of §23.1 [sub:warm-lift-1] is a fine arc whose scaled
length is that of the primed arc up to one fine step. -/
private lemma map_preimage [NeZero l] [NeZero l'] {h h' η : ℝ} {a₀ : ZMod l → ZMod l'}
    (ha : LiftMap h h' η a₀) (b : ZMod l') {p : ℕ} (hp : p ≤ l') :
    ∃ (a : ZMod l) (n : ℕ), n ≤ l ∧ (0 < p → 0 < n) ∧
      (∀ s, (a₀ s - b).val < p ↔ (s - a).val < n) ∧ |h * n - h' * p| ≤ h := by
  obtain ⟨a, hiff⟩ := ha.preimage b p hp
  refine ⟨a, _, (Finset.card_le_univ _).trans_eq (ZMod.card l), fun h0 => ?_, hiff,
    ha.arc b p hp⟩
  obtain ⟨t, ht⟩ := ha.onto b
  refine Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  rwa [ht, sub_self, ZMod.val_zero]

/-- The lifted arcs in one coordinate, §23.3 [sub:warm-lift-3]. -/
private lemma map_arcs_lift [NeZero l] [NeZero l'] {h h' η ℓ ℓ' κm κp : ℝ}
    {a₀ : ZMod l → ZMod l'} (ha : LiftMap h h' η a₀) (hl : h * ℓ = h' * ℓ') {k : ℕ}
    {cz : ZMod l' → Fin k} (hc : ArcComparable cz κm κp ℓ') :
    ArcComparable (fun s => cz (a₀ s)) (κm / 2) (2 * κp) ℓ := by
  intro i
  obtain ⟨b, m, hm0, hml, hmem, hlow, hup⟩ := hc i
  obtain ⟨a, n, hnl, hn0, hiff, hlen⟩ := map_preimage ha b hml
  have hh := ha.mesh.1
  have hh' := ha.mesh.2.1
  have h0 : 0 ≤ h' := hh.le.trans hh'
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0 hm0
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = h' * m / h := ⟨_, rfl⟩
  have hhX : h * X = h' * m := by rw [hX, mul_div_cancel₀ _ hh.ne']
  have mX : (m : ℝ) ≤ X := by
    refine le_of_mul_le_mul_left ?_ hh
    rw [hhX]
    exact mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg _)
  have close := abs_le.1 hlen
  have nlow : X - 1 ≤ n := by
    refine le_of_mul_le_mul_left ?_ hh
    rw [mul_sub, mul_one, hhX]
    linarith [close.1]
  have nup : (n : ℝ) ≤ X + 1 := by
    refine le_of_mul_le_mul_left ?_ hh
    rw [mul_add, mul_one, hhX]
    linarith [close.2]
  refine ⟨a, n, hn0 hm0, hnl, fun s => (hmem (a₀ s)).trans (hiff s), ?_, ?_⟩
  · rcases hlow with hlow | hlow
    · left
      have low : κm * ℓ ≤ X := by
        refine le_of_mul_le_mul_left ?_ hh
        rw [hhX, show h * (κm * ℓ) = h' * (κm * ℓ') by
          rw [mul_left_comm, hl, mul_left_comm]]
        exact mul_le_mul_of_nonneg_left hlow h0
      rw [div_mul_eq_mul_div]
      linarith
    · right
      have all : (Finset.univ.filter fun s => (s - a).val < n) = Finset.univ :=
        Finset.filter_true_of_mem fun s _ => (hiff s).1 (by rw [hlow]; exact ZMod.val_lt _)
      rw [← map_card_arc a hnl, all, Finset.card_univ, ZMod.card]
  · have up : X ≤ κp * ℓ := by
      refine le_of_mul_le_mul_left ?_ hh
      rw [hhX, show h * (κp * ℓ) = h' * (κp * ℓ') by rw [mul_left_comm, hl, mul_left_comm]]
      exact mul_le_mul_of_nonneg_left hup h0
    rw [mul_assoc]
    linarith

/-- The lift of a partition comparable to `ℓ'` is comparable to `ℓ` if `hℓ = h'ℓ'`: the diffusion
cells of §23.3 [sub:warm-lift-3]. -/
theorem liftCells_comparable {l l' : ℕ} [NeZero l] [NeZero l'] {h h' η ℓ ℓ' κm κp : ℝ}
    {a₀ : ZMod l → ZMod l'} (ha : LiftMap h h' η a₀) {cg' : CellGrid l'} (hκ : 0 < κm)
    (hℓ : 0 < ℓ') (hl : h * ℓ = h' * ℓ') (hc : cg'.Comparable κm κp ℓ') :
    (liftCells a₀ cg').Comparable (κm / 2) (2 * κp) ℓ :=
  ⟨map_arcs_lift ha hl hc.1, map_arcs_lift ha hl hc.2⟩

/-- Two different sites of the circle with representatives divisible by `p ∣ m` have distance at
least `p`. -/
private lemma map_sep {m p : ℕ} [NeZero m] (hm : p ∣ m) {s t : ZMod m} (hst : s ≠ t)
    (hs : p ∣ s.val) (ht : p ∣ t.val) : p ≤ cyclicDist s t := by
  have aux : ∀ s t : ZMod m, s ≠ t → p ∣ s.val → p ∣ t.val → p ≤ (s - t).val := by
    intro s t hst hs ht
    refine Nat.le_of_dvd (Nat.pos_of_ne_zero ?_) ?_
    · rw [Ne, ZMod.val_eq_zero, sub_eq_zero]
      exact hst
    · rcases le_or_gt t.val s.val with h | h
      · rw [ZMod.val_sub h]
        exact Nat.dvd_sub hs ht
      · rw [map_sub_val_of_lt h]
        exact Nat.dvd_sub (dvd_add hm hs) ht
  exact le_min (aux s t hst hs ht) (aux t s hst.symm ht hs)

/-- The common partition of §23.1 [sub:warm-lift-1] exists if `p` divides `L'`. -/
theorem cellPair_exists {l l' : ℕ} [NeZero l] [NeZero l'] {h h' η : ℝ} {a₀ : ZMod l → ZMod l'}
    (ha : LiftMap h h' η a₀) {p : ℕ} (hp : 1 ≤ p) (hd : p ∣ l') :
    ∃ (cg' : CellGrid l') (o : Site l → Site l) (o' : Site l' → Site l'),
      CellPair h h' (h' * p) a₀ cg' o o' p := by
  have hpl : p ≤ l' := Nat.le_of_dvd (NeZero.pos l') hd
  obtain ⟨k, hk⟩ := hd
  have hh := ha.mesh.1
  have hh' := ha.mesh.2.1
  have pR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have p0 : (0 : ℝ) < p := by linarith
  have hlt : ∀ t : ZMod l', t.val / p < k := fun t =>
    Nat.div_lt_of_lt_mul (hk ▸ ZMod.val_lt t)
  obtain ⟨cz, hcz⟩ : ∃ cz : ZMod l' → Fin k, ∀ t, (cz t).val = t.val / p :=
    ⟨fun t => ⟨t.val / p, hlt t⟩, fun _ => rfl⟩
  obtain ⟨cr, hcr⟩ : ∃ cr : ZMod l' → ZMod l',
      ∀ t, cr t = ((t.val / p * p : ℕ) : ZMod l') := ⟨_, fun _ => rfl⟩
  have crv : ∀ t : ZMod l', (cr t).val = t.val / p * p := fun t => by
    rw [hcr, ZMod.val_natCast_of_lt ((Nat.div_mul_le_self _ _).trans_lt (ZMod.val_lt t))]
  have czcr : ∀ t, cz (cr t) = cz t := fun t => by
    rw [Fin.ext_iff, hcz, hcz, crv, Nat.mul_div_cancel _ (by omega : 0 < p)]
  have crc : ∀ s t, cz s = cz t → cr s = cr t := fun s t e => by
    have := congrArg Fin.val e
    rw [hcz, hcz] at this
    rw [hcr, hcr, this]
  have harc : ∀ (i : Fin k) (t : ZMod l'),
      cz t = i ↔ (t - ((i.val * p : ℕ) : ZMod l')).val < p := fun i t => by
    have hi : i.val * p + p ≤ l' := by
      calc i.val * p + p = (i.val + 1) * p := by ring
        _ ≤ k * p := Nat.mul_le_mul_right _ i.isLt
        _ = l' := by rw [hk, mul_comm]
    have hv : ((i.val * p : ℕ) : ZMod l').val = i.val * p := ZMod.val_natCast_of_lt (by omega)
    have ht := ZMod.val_lt t
    rw [map_mem_arc _ _ hpl, hv, Fin.ext_iff, hcz]
    constructor
    · intro e
      left
      rw [← e]
      exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add (by omega)⟩
    · rintro (⟨e1, e2⟩ | e)
      · exact Nat.div_eq_of_lt_le e1 (by rw [add_mul, one_mul]; exact e2)
      · omega
  have exa : ∀ κm κp : ℝ, κm * p ≤ p → (p : ℝ) ≤ κp * p →
      (⟨k, k, cz, cz⟩ : CellGrid l').Comparable κm κp p := fun κm κp e1 e2 =>
    ⟨fun i => ⟨_, p, hp, hpl, harc i, Or.inl e1, e2⟩,
      fun i => ⟨_, p, hp, hpl, harc i, Or.inl e1, e2⟩⟩
  have coarse : CellSampling (⟨k, k, cz, cz⟩ : CellGrid l')
      (fun x => (cr x.1, cr x.2)) p := by
    refine ⟨⟨pR, by exact_mod_cast hpl⟩, exa _ _ ?_ ?_,
      fun x => Prod.ext (czcr x.1) (czcr x.2), fun x y e => ?_⟩
    · rw [sub_mul, one_mul, one_div_mul_cancel p0.ne']
      linarith
    · rw [add_mul, one_mul, one_div_mul_cancel p0.ne']
      linarith
    · exact Prod.ext (crc _ _ (congrArg Prod.fst e)) (crc _ _ (congrArg Prod.snd e))
  obtain ⟨up, hup⟩ : ∃ up : Site l' → Site l, ∀ b, fibreSite a₀ (up b) = b :=
    ⟨fun b => (Function.surjInv ha.onto b.1, Function.surjInv ha.onto b.2),
      fun b => Prod.ext (Function.surjInv_eq ha.onto b.1) (Function.surjInv_eq ha.onto b.2)⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = h' * p / h := ⟨_, rfl⟩
  have hhn : h * n = h' * p := by rw [hn, mul_div_cancel₀ _ hh.ne']
  have n1 : 1 ≤ n := by
    refine le_of_mul_le_mul_left ?_ hh
    rw [mul_one, hhn]
    exact hh'.trans (le_mul_of_one_le_right (hh.le.trans hh') pR)
  have nl : n ≤ l := by
    refine le_of_mul_le_mul_left ?_ hh
    rw [hhn, ha.side]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hpl) (hh.le.trans hh')
  have n0 : 0 < n := by linarith
  have farc : ArcComparable (fun s => cz (a₀ s)) (1 - 1 / n) (1 + 1 / n) n := fun i => by
    obtain ⟨a, m, hml, hm0, hiff, hlen⟩ := map_preimage ha ((i.val * p : ℕ) : ZMod l') hpl
    have close := abs_le.1 hlen
    refine ⟨a, m, hm0 hp, hml, fun s => (harc i (a₀ s)).trans (hiff s), Or.inl ?_, ?_⟩
    · rw [sub_mul, one_mul, one_div_mul_cancel n0.ne']
      refine le_of_mul_le_mul_left ?_ hh
      rw [mul_sub, mul_one, hhn]
      linarith [close.1]
    · rw [add_mul, one_mul, one_div_mul_cancel n0.ne']
      refine le_of_mul_le_mul_left ?_ hh
      rw [mul_add, mul_one, hhn]
      linarith [close.2]
  refine ⟨⟨k, k, cz, cz⟩, fun x => up (cr (fibreSite a₀ x).1, cr (fibreSite a₀ x).2),
    fun x => (cr x.1, cr x.2), ⟨hp, rfl⟩, exa 1 1 (one_mul _).le (one_mul _).ge, coarse, ?_,
    fun x => hup _, fun a b e1 e2 hab => ?_⟩
  · rw [← hn]
    refine ⟨⟨n1, nl⟩, ⟨farc, farc⟩, fun x => ?_, fun x y e => ?_⟩
    · rw [map_cell, map_cell, hup]
      exact coarse.rep_mem _
    · rw [map_cell, map_cell] at e
      exact congrArg up (coarse.rep_const _ _ e)
  · have dv : ∀ t : ZMod l', cr t = t → p ∣ t.val := fun t e => by
      have := congrArg ZMod.val e
      rw [crv] at this
      exact ⟨t.val / p, by rw [mul_comm]; exact this.symm⟩
    have pl : p ∣ l' := ⟨k, hk⟩
    have far : p ≤ torusDist a b := by
      unfold torusDist
      by_cases h1 : a.1 = b.1
      · have h2 : a.2 ≠ b.2 := fun h2 => hab (Prod.ext h1 h2)
        exact le_max_of_le_right (map_sep pl h2 (dv _ (congrArg Prod.snd e1))
          (dv _ (congrArg Prod.snd e2)))
      · exact le_max_of_le_left (map_sep pl h1 (dv _ (congrArg Prod.fst e1))
          (dv _ (congrArg Prod.fst e2)))
    have : (p : ℝ) ≤ torusDist a b := by exact_mod_cast far
    linarith

/-- The representatives of the two grids correspond one to one, §23.1 [sub:warm-lift-1]. -/
theorem cellPair_reps {l l' : ℕ} [NeZero l] [NeZero l'] {h h' δ : ℝ} {a₀ : ZMod l → ZMod l'}
    {cg' : CellGrid l'} {o : Site l → Site l} {o' : Site l' → Site l'} {p : ℕ}
    (hc : CellPair h h' δ a₀ cg' o o' p) (ho : Function.Surjective a₀) :
    Set.BijOn (fibreSite a₀) {x | o x = x} {b | o' b = b} := by
  refine ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun b hb => ?_⟩
  · simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [← hc.rep, hx]
  · simp only [Set.mem_ofPred_eq] at hx hy
    have : o x = o y := hc.fine.rep_const x y (by rw [map_cell, map_cell, e])
    rwa [hx, hy] at this
  · simp only [Set.mem_ofPred_eq] at hb
    obtain ⟨x, hx⟩ : ∃ x : Site l, fibreSite a₀ x = b := by
      obtain ⟨s, hs⟩ := ho b.1
      obtain ⟨t, ht⟩ := ho b.2
      exact ⟨(s, t), Prod.ext hs ht⟩
    refine ⟨o x, ?_, ?_⟩
    · exact hc.fine.rep_const _ _ (hc.fine.rep_mem x)
    · rw [hc.rep, hx, hb]

end AndersonEdge
