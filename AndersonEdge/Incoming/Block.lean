module

public import AndersonEdge.Removal.Start

/-!
# The periodic copy of a block of tiles

§§53.3, 53.4: the block of `a × a` tiles around a tile of
the reference torus, closed to a torus of `a × a` tiles. Its law is the tile law of the auxiliary
square.
-/

@[expose] public section

open MeasureTheory
open Anderson2D Anderson2D.Transmission

noncomputable section

namespace AndersonEdge.Incoming

/-- The central tile of a torus of `a × a` tiles. -/
def midTile (a : ℕ) : Site a := ((a / 2 : ℕ), (a / 2 : ℕ))

/-- The tile `j` of the block around the tile `c`; the central tile of the block is `c`. -/
def blockTile (m a : ℕ) (c : Site m) (j : Site a) : Site m :=
  (c.1 + (j.1.val : ℕ) - ((a / 2 : ℕ) : ZMod m), c.2 + (j.2.val : ℕ) - ((a / 2 : ℕ) : ZMod m))

/-- The site `x` of the block around the tile `c`. -/
def blockSite (P m a : ℕ) (c : Site m) (x : Site (P * a * 1)) : Site (P * m * 1) :=
  ((P * c.1.val + x.1.val : ℕ) - ((P * (a / 2) : ℕ) : ZMod (P * m * 1)),
    (P * c.2.val + x.2.val : ℕ) - ((P * (a / 2) : ℕ) : ZMod (P * m * 1)))

/-- The sample of a block, as a sample on the torus of `a × a` tiles. -/
def blockSample {Ω : Type*} (m a : ℕ) (c : Site m) (w : Site m → Ω) (j : Site a) : Ω :=
  w (blockTile m a c j)

/-! ### The tiles of a block -/

/-- A block of side at most the side of the torus does not overlap itself. -/
private theorem block_tile_injective {m a : ℕ} [NeZero m] [NeZero a] (ha : a ≤ m) (c : Site m) :
    Function.Injective (blockTile m a c) := by
  have key : ∀ u v : ZMod a, ((u.val : ℕ) : ZMod m) = (v.val : ℕ) → u = v := fun u v h => by
    have h' := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (ZMod.val_lt u) ha),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (ZMod.val_lt v) ha)] at h'
    exact ZMod.val_injective a h'
  intro j j' h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [blockTile, sub_left_inj, add_right_inj] at h1 h2
  exact Prod.ext (key _ _ h1) (key _ _ h2)

/-- The block of full side around `c + midTile m` is the translation of the torus by `c`. -/
private theorem block_tile_full {m : ℕ} [NeZero m] (c j : Site m) :
    blockTile m m (c + midTile m) j = j + c := by
  refine Prod.ext ?_ ?_
  · simp only [blockTile, midTile, Prod.fst_add, ZMod.natCast_zmod_val]
    ring
  · simp only [blockTile, midTile, Prod.snd_add, ZMod.natCast_zmod_val]
    ring

/-- The copy of a block has the law of the auxiliary square. -/
theorem block_law {m a : ℕ} [NeZero m] [NeZero a] (ha : a ≤ m) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Site m) :
    MeasurePreserving (blockSample m a c) (Measure.pi fun _ : Site m => μ)
      (Measure.pi fun _ : Site a => μ) := by
  have hinj := block_tile_injective ha c
  have hm : Measurable (blockSample (Ω := Ω) m a c) :=
    Measurable.of_eval fun j => measurable_pi_apply _
  refine ⟨hm, (Measure.pi_eq fun S hS => ?_).symm⟩
  rw [Measure.map_apply hm (.univ_pi hS)]
  have hpre : blockSample m a c ⁻¹' Set.univ.pi S =
      Set.univ.pi (Function.extend (blockTile m a c) S fun _ => Set.univ) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi, blockSample]
    constructor
    · intro h i
      by_cases hi : ∃ j, blockTile m a c j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [hinj.extend_apply]
        exact h j
      · rw [Function.extend_apply' _ _ _ hi]
        trivial
    · intro h j
      have := h (blockTile m a c j)
      rwa [hinj.extend_apply] at this
  rw [hpre, Measure.pi_pi]
  symm
  refine Fintype.prod_of_injective _ hinj _ _ (fun i hi => ?_) fun j => ?_
  · rw [Function.extend_apply' _ _ _ (by simpa using hi)]
    exact measure_univ
  · rw [hinj.extend_apply]

/-! ### The sites of a block, one coordinate

One coordinate of `blockSite` is read on the diagonal of the two tori. -/

/-- A coordinate lies in the column `k` of tiles iff its quotient by the pitch is `k`. -/
private theorem block_quot {P n : ℕ} [NeZero P] [NeZero n] (u : ZMod (P * n * 1)) (k : ZMod n) :
    ((u.val / (P * 1) : ℕ) : ZMod n) = k ↔ u.val / P = k.val := by
  have h : u.val / P < n := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt u) (mul_one _))
  rw [mul_one P]
  constructor
  · rintro rfl
    rw [ZMod.val_natCast_of_lt h]
  · intro h'
    rw [h', ZMod.natCast_zmod_val]

/-- The tile of a site in terms of the two quotients by the pitch. -/
private theorem block_tileOf_iff {P n : ℕ} [NeZero P] [NeZero n] (x : Site (P * n * 1))
    (c : Site n) : tileOf P 1 n x = c ↔ x.1.val / P = c.1.val ∧ x.2.val / P = c.2.val := by
  rw [Prod.ext_iff]
  exact and_congr (block_quot x.1 c.1) (block_quot x.2 c.2)

/-- The sites of the central tile in terms of the two quotients by the pitch. -/
private theorem block_mid_iff {P a : ℕ} [NeZero P] [NeZero a] (x : Site (P * a * 1)) :
    tileOf P 1 a x = midTile a ↔ x.1.val / P = a / 2 ∧ x.2.val / P = a / 2 := by
  have h : ((a / 2 : ℕ) : ZMod a).val = a / 2 :=
    ZMod.val_natCast_of_lt (Nat.div_lt_self (Nat.pos_of_neZero a) one_lt_two)
  rw [block_tileOf_iff]
  simp only [midTile, h]

/-- A coordinate of the central tile goes to the same offset in the tile `c`. -/
private theorem block_coord_eq {P m a : ℕ} (c : ZMod m) {u : ZMod (P * a * 1)}
    (hu : u.val / P = a / 2) :
    (blockSite P m a (c, c) (u, u)).1 = ((P * c.val + u.val % P : ℕ) : ZMod (P * m * 1)) := by
  have h := Nat.div_add_mod u.val P
  rw [hu] at h
  simp only [blockSite]
  rw [sub_eq_iff_eq_add, ← Nat.cast_add]
  exact congrArg _ (by omega)

/-- The value of the image of a coordinate of the central tile. -/
private theorem block_coord_val {P m a : ℕ} [NeZero P] [NeZero m] (c : ZMod m)
    {u : ZMod (P * a * 1)} (hu : u.val / P = a / 2) :
    (blockSite P m a (c, c) (u, u)).1.val = P * c.val + u.val % P := by
  rw [block_coord_eq c hu]
  refine ZMod.val_natCast_of_lt ?_
  have h1 : P * (c.val + 1) ≤ P * m := Nat.mul_le_mul_left P (ZMod.val_lt c)
  have h2 : u.val % P < P := Nat.mod_lt _ (Nat.pos_of_neZero P)
  rw [Nat.mul_add, mul_one] at h1
  omega

/-- The image of a coordinate of the central tile lies in the column of `c`. -/
private theorem block_coord_div {P m a : ℕ} [NeZero P] [NeZero m] (c : ZMod m)
    {u : ZMod (P * a * 1)} (hu : u.val / P = a / 2) :
    (blockSite P m a (c, c) (u, u)).1.val / P = c.val := by
  have hP := Nat.pos_of_neZero P
  rw [block_coord_val c hu, Nat.mul_add_div hP, Nat.div_eq_of_lt (Nat.mod_lt _ hP), add_zero]

/-- Every coordinate of the column of `c` comes from a coordinate of the central tile. -/
private theorem block_coord_surj {P m a : ℕ} [NeZero P] [NeZero m] [NeZero a] (c : ZMod m)
    {v : ZMod (P * m * 1)} (hv : v.val / P = c.val) :
    ∃ u : ZMod (P * a * 1), u.val / P = a / 2 ∧ (blockSite P m a (c, c) (u, u)).1 = v := by
  have hP := Nat.pos_of_neZero P
  have hr : v.val % P < P := Nat.mod_lt _ hP
  have hlt : P * (a / 2) + v.val % P < P * a * 1 := by
    have h1 : P * (a / 2 + 1) ≤ P * a :=
      Nat.mul_le_mul_left P (Nat.div_lt_self (Nat.pos_of_neZero a) one_lt_two)
    rw [Nat.mul_add, mul_one] at h1
    omega
  have hval : ((P * (a / 2) + v.val % P : ℕ) : ZMod (P * a * 1)).val = P * (a / 2) + v.val % P :=
    ZMod.val_natCast_of_lt hlt
  have hq : ((P * (a / 2) + v.val % P : ℕ) : ZMod (P * a * 1)).val / P = a / 2 := by
    rw [hval, Nat.mul_add_div hP, Nat.div_eq_of_lt hr, add_zero]
  refine ⟨_, hq, ?_⟩
  rw [block_coord_eq c hq, hval, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, ← hv, Nat.div_add_mod,
    ZMod.natCast_zmod_val]

/-- A block of side at most the side of the torus does not overlap itself, on the sites. -/
private theorem block_coord_injective {P m a : ℕ} [NeZero P] [NeZero a] (ha : a ≤ m) (c : ZMod m) :
    Function.Injective fun u : ZMod (P * a * 1) => (blockSite P m a (c, c) (u, u)).1 := by
  intro u v h
  have hlt : ∀ w : ZMod (P * a * 1), w.val < P * m * 1 := fun w =>
    lt_of_lt_of_le (ZMod.val_lt w) (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left P ha))
  simp only [blockSite] at h
  rw [sub_left_inj, Nat.cast_add, Nat.cast_add, add_right_inj] at h
  have h' := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (hlt u), ZMod.val_natCast_of_lt (hlt v)] at h'
  exact ZMod.val_injective _ h'

/-- The sum over a tile of the torus is the sum over the central tile of its block. -/
theorem block_tile_sum {P m a : ℕ} [NeZero P] [NeZero m] [NeZero a] (c : Site m)
    (f : Site (P * m * 1) → ℝ) :
    ∑ x with tileOf P 1 m x = c, f x =
      ∑ x with tileOf P 1 a x = midTile a, f (blockSite P m a c x) := by
  refine (Finset.sum_bij (fun x _ => blockSite P m a c x) (fun x hx => ?_) (fun x hx y hy h => ?_)
    (fun y hy => ?_) fun x _ => rfl).symm
  · have h := (block_mid_iff x).1 (Finset.mem_filter.1 hx).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (block_tileOf_iff _ _).2 ⟨block_coord_div c.1 h.1, block_coord_div c.2 h.2⟩⟩
  · have hx' := (block_mid_iff x).1 (Finset.mem_filter.1 hx).2
    have hy' := (block_mid_iff y).1 (Finset.mem_filter.1 hy).2
    have key : ∀ (d : ZMod m) (u v : ZMod (P * a * 1)), u.val / P = a / 2 → v.val / P = a / 2 →
        (blockSite P m a (d, d) (u, u)).1 = (blockSite P m a (d, d) (v, v)).1 → u = v :=
      fun d u v hu hv huv => by
      have h1 := congrArg ZMod.val huv
      rw [block_coord_val d hu, block_coord_val d hv] at h1
      have h2 := Nat.div_add_mod u.val P
      have h3 := Nat.div_add_mod v.val P
      rw [hu] at h2
      rw [hv] at h3
      exact ZMod.val_injective _ (by omega)
    exact Prod.ext (key c.1 _ _ hx'.1 hy'.1 (congrArg Prod.fst h :))
      (key c.2 _ _ hx'.2 hy'.2 (congrArg Prod.snd h :))
  · have h := (block_tileOf_iff y c).1 (Finset.mem_filter.1 hy).2
    obtain ⟨u, hu, hu'⟩ := block_coord_surj (a := a) c.1 h.1
    obtain ⟨v, hv, hv'⟩ := block_coord_surj (a := a) c.2 h.2
    exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, (block_mid_iff _).2 ⟨hu, hv⟩⟩,
      Prod.ext hu' hv'⟩

/-! ### Balls about the central tile -/

/-- Near the central tile, the block map commutes with integer displacements. -/
private theorem block_coord_add {P m a : ℕ} [NeZero P] [NeZero a] (h3 : 3 ≤ a)
    (c : ZMod m) {u : ZMod (P * a * 1)} (hu : u.val / P = a / 2) {δ : ℤ}
    (hδ : 8 * δ.natAbs ≤ P * a) :
    (blockSite P m a (c, c) (u + (δ : ZMod (P * a * 1)), u + (δ : ZMod (P * a * 1)))).1 =
      (blockSite P m a (c, c) (u, u)).1 + (δ : ZMod (P * m * 1)) := by
  have hP := Nat.pos_of_neZero P
  have hlow : δ.natAbs ≤ P * (a / 2) := by
    have h : P * a ≤ P * (8 * (a / 2)) := Nat.mul_le_mul_left P (by omega)
    rw [Nat.mul_left_comm] at h
    omega
  have hup : P * (a / 2) + P + δ.natAbs ≤ P * a := by
    have h : P * (8 * (a / 2) + 8 + a) ≤ P * (8 * a) := Nat.mul_le_mul_left P (by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm P 8 a] at h
    omega
  have hdiv := Nat.div_add_mod u.val P
  rw [hu] at hdiv
  have hr : u.val % P < P := Nat.mod_lt _ hP
  have hval : (((u + (δ : ZMod (P * a * 1))).val : ℕ) : ℤ) = (u.val : ℤ) + δ := by
    have h : u + (δ : ZMod (P * a * 1)) = (((u.val : ℤ) + δ : ℤ) : ZMod (P * a * 1)) := by
      rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    have h0 : (0 : ℤ) ≤ (u.val : ℤ) + δ := by omega
    have h1 : u.val + δ.natAbs < P * a * 1 := by omega
    have h2 : (u.val : ℤ) + δ < ((P * a * 1 : ℕ) : ℤ) :=
      lt_of_le_of_lt (show (u.val : ℤ) + δ ≤ ((u.val + δ.natAbs : ℕ) : ℤ) by omega)
        (Int.ofNat_lt.2 h1)
    rw [h, ZMod.val_intCast]
    exact Int.emod_eq_of_lt h0 h2
  have hcast : (((u + (δ : ZMod (P * a * 1))).val : ℕ) : ZMod (P * m * 1)) =
      (u.val : ZMod (P * m * 1)) + (δ : ZMod (P * m * 1)) := by
    have h := congrArg (fun z : ℤ => (z : ZMod (P * m * 1))) hval
    simp only [Int.cast_add, Int.cast_natCast] at h
    exact h
  simp only [blockSite]
  rw [Nat.cast_add, Nat.cast_add, hcast]
  ring

/-- A displacement by at most half the side has the cyclic distance of its size. -/
private theorem block_cyclic {L : ℕ} [NeZero L] (w : ZMod L) {δ : ℤ} (hδ : 2 * δ.natAbs ≤ L) :
    Anderson2D.cyclicDist w (w + (δ : ZMod L)) = δ.natAbs := by
  have key : ∀ d : ℕ, 2 * d ≤ L → min (-(d : ZMod L)).val (d : ZMod L).val = d := by
    intro d hd
    have hL := Nat.pos_of_neZero L
    have hdL : d < L := by omega
    rw [ZMod.neg_val, ZMod.val_natCast_of_lt hdL]
    split_ifs with h
    · have h' := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hdL, ZMod.val_zero] at h'
      omega
    · omega
  unfold Anderson2D.cyclicDist
  rw [sub_add_cancel_left, add_sub_cancel_left]
  obtain ⟨d, rfl | rfl⟩ := Int.eq_nat_or_neg δ
  · rw [Int.natAbs_natCast] at hδ ⊢
    rw [Int.cast_natCast]
    exact key d hδ
  · rw [Int.natAbs_neg, Int.natAbs_natCast] at hδ ⊢
    rw [Int.cast_neg, Int.cast_natCast, neg_neg, min_comm]
    exact key d hδ

/-- Every point of a cycle is a displacement by the cyclic distance. -/
private theorem block_displace {L : ℕ} [NeZero L] (w z : ZMod L) :
    ∃ δ : ℤ, δ.natAbs = Anderson2D.cyclicDist w z ∧ z = w + (δ : ZMod L) := by
  unfold Anderson2D.cyclicDist
  obtain h | h := le_total (w - z).val (z - w).val
  · refine ⟨-((w - z).val : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast, min_eq_left h], ?_⟩
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  · refine ⟨((z - w).val : ℤ), by rw [Int.natAbs_natCast, min_eq_right h], ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    ring

/-- Near the central tile, both cyclic distances of a displacement are its size. -/
private theorem block_coord_dist {P m a : ℕ} [NeZero P] [NeZero m] [NeZero a] (h3 : 3 ≤ a)
    (ha : a ≤ m) (c : ZMod m) {u : ZMod (P * a * 1)} (hu : u.val / P = a / 2) {δ : ℤ}
    (hδ : 8 * δ.natAbs ≤ P * a) :
    Anderson2D.cyclicDist (blockSite P m a (c, c) (u, u)).1
        (blockSite P m a (c, c) (u + (δ : ZMod (P * a * 1)), u + (δ : ZMod (P * a * 1)))).1 =
          δ.natAbs ∧
      Anderson2D.cyclicDist u (u + (δ : ZMod (P * a * 1))) = δ.natAbs := by
  have hPm : P * a ≤ P * m := Nat.mul_le_mul_left P ha
  refine ⟨?_, block_cyclic u (by omega)⟩
  rw [block_coord_add h3 c hu hδ]
  exact block_cyclic _ (by omega)

/-- The sum over a ball around a site of the central tile, with weights that depend on the
distance. -/
theorem block_ball_sum {P m a : ℕ} [NeZero P] [NeZero m] [NeZero a] (h3 : 3 ≤ a) (ha : a ≤ m)
    (c : Site m) {x : Site (P * a * 1)} (hx : tileOf P 1 a x = midTile a) {R : ℝ}
    (hR : 8 * R ≤ (P * a : ℕ)) (f : Site (P * m * 1) → ℝ) :
    ∑ y, (if (Anderson2D.torusDist (blockSite P m a c x) y : ℝ) ≤ R then
        (Anderson2D.torusDist (blockSite P m a c x) y : ℝ) ^ 2 * f y else 0) =
      ∑ y, if (Anderson2D.torusDist x y : ℝ) ≤ R then
        (Anderson2D.torusDist x y : ℝ) ^ 2 * f (blockSite P m a c y) else 0 := by
  have hx' := (block_mid_iff x).1 hx
  have hinj : Function.Injective (blockSite P m a c) := fun y y' h =>
    Prod.ext (block_coord_injective ha c.1 (congrArg Prod.fst h :))
      (block_coord_injective ha c.2 (congrArg Prod.snd h :))
  have hsmall : ∀ d : ℕ, (d : ℝ) ≤ R → 8 * d ≤ P * a := fun d hd => by
    have : (8 : ℝ) * d ≤ (P * a : ℕ) := by linarith
    exact_mod_cast this
  have hfst : ∀ {L : ℕ} (y z : Site L), (Anderson2D.torusDist y z : ℝ) ≤ R →
      (Anderson2D.cyclicDist y.1 z.1 : ℝ) ≤ R ∧ (Anderson2D.cyclicDist y.2 z.2 : ℝ) ≤ R :=
    fun y z h => ⟨le_trans (Nat.cast_le.2 (le_max_left _ _)) h,
      le_trans (Nat.cast_le.2 (le_max_right _ _)) h⟩
  have hnear : ∀ y, (Anderson2D.torusDist x y : ℝ) ≤ R →
      Anderson2D.torusDist (blockSite P m a c x) (blockSite P m a c y) =
        Anderson2D.torusDist x y := by
    intro y hy
    obtain ⟨δ, hδ, e1⟩ := block_displace x.1 y.1
    obtain ⟨ε, hε, e2⟩ := block_displace x.2 y.2
    have h1 := block_coord_dist h3 ha c.1 hx'.1 (hsmall δ.natAbs (hδ ▸ (hfst x y hy).1))
    have h2 := block_coord_dist h3 ha c.2 hx'.2 (hsmall ε.natAbs (hε ▸ (hfst x y hy).2))
    rw [← e1] at h1
    rw [← e2] at h2
    exact congrArg₂ max (h1.1.trans h1.2.symm) (h2.1.trans h2.2.symm)
  have hlift : ∀ z, (Anderson2D.torusDist (blockSite P m a c x) z : ℝ) ≤ R →
      ∃ y, blockSite P m a c y = z ∧ (Anderson2D.torusDist x y : ℝ) ≤ R := by
    intro z hz
    obtain ⟨δ, hδ, e1⟩ := block_displace (blockSite P m a c x).1 z.1
    obtain ⟨ε, hε, e2⟩ := block_displace (blockSite P m a c x).2 z.2
    have hδR : (δ.natAbs : ℝ) ≤ R := hδ ▸ (hfst _ z hz).1
    have hεR : (ε.natAbs : ℝ) ≤ R := hε ▸ (hfst _ z hz).2
    have h1 := block_coord_dist h3 ha c.1 hx'.1 (hsmall δ.natAbs hδR)
    have h2 := block_coord_dist h3 ha c.2 hx'.2 (hsmall ε.natAbs hεR)
    refine ⟨(x.1 + (δ : ZMod (P * a * 1)), x.2 + (ε : ZMod (P * a * 1))),
      Prod.ext ?_ ?_, ?_⟩
    · exact (block_coord_add h3 c.1 hx'.1 (hsmall δ.natAbs hδR)).trans e1.symm
    · exact (block_coord_add h3 c.2 hx'.2 (hsmall ε.natAbs hεR)).trans e2.symm
    · have h : Anderson2D.torusDist x
          (x.1 + (δ : ZMod (P * a * 1)), x.2 + (ε : ZMod (P * a * 1))) =
            max δ.natAbs ε.natAbs := congrArg₂ max h1.2 h2.2
      rw [h, Nat.cast_max]
      exact max_le hδR hεR
  refine (Fintype.sum_of_injective (blockSite P m a c) hinj _ _ (fun z hz => ?_) fun y => ?_).symm
  · refine ite_eq_right fun h => hz ?_
    obtain ⟨y, hy, -⟩ := hlift z h
    exact ⟨y, hy⟩
  · by_cases hy : (Anderson2D.torusDist x y : ℝ) ≤ R
    · rw [hnear y hy]
    · have hy' : ¬ (Anderson2D.torusDist (blockSite P m a c x) (blockSite P m a c y) : ℝ) ≤ R := by
        intro h
        obtain ⟨y', e, h'⟩ := hlift _ h
        exact hy (hinj e ▸ h')
      rw [ite_eq_right hy, ite_eq_right hy']

/-- The compression at the additional height `ξ` on a torus of tiles; at `ξ = 0` it is
`startSites`. -/
def heightSites (s : TileScale) {P : ℕ} [NeZero P] (t : Tile P 1) (m : ℕ) [NeZero m] (ξ : ℝ)
    (w : Site m → t.Sample) : Matrix (Site (P * m * 1)) (Site (P * m * 1)) ℂ :=
  scatMatrix (startHam s t m w) (atCentres P 1 m (startStr s w)) s.E ξ

/-! ### Translations of the torus of tiles -/

/-- The value of a coordinate after the translation by `d` tiles. -/
private theorem block_shift_val {P m : ℕ} [NeZero P] [NeZero m] (d : ZMod m)
    (u : ZMod (P * m * 1)) :
    (u + ((P * d.val : ℕ) : ZMod (P * m * 1))).val = (u.val + P * d.val) % (P * m * 1) := by
  have h : P * d.val < P * m * 1 :=
    lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt d) (Nat.pos_of_neZero P))
      (mul_one _).symm
  rw [ZMod.val_add, ZMod.val_natCast_of_lt h]

/-- The column of tiles of a coordinate moves by `d`. -/
private theorem block_shift_quot {P m : ℕ} [NeZero P] [NeZero m] (d : ZMod m)
    (u : ZMod (P * m * 1)) :
    (((u + ((P * d.val : ℕ) : ZMod (P * m * 1))).val / (P * 1) : ℕ) : ZMod m) =
      ((u.val / (P * 1) : ℕ) : ZMod m) + d := by
  have h : ∀ v : ℕ, (v + P * d.val) % (P * m * 1) / (P * 1) = (v / (P * 1) + d.val) % m :=
    fun v => by
      rw [mul_one (P * m), mul_one P, Nat.mod_mul_right_div_self,
        Nat.add_mul_div_left _ _ (Nat.pos_of_neZero P)]
  rw [block_shift_val, h, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]

/-- The position of a coordinate in its tile does not move. -/
private theorem block_shift_mod {P m : ℕ} [NeZero P] [NeZero m] (d : ZMod m)
    (u : ZMod (P * m * 1)) :
    (u + ((P * d.val : ℕ) : ZMod (P * m * 1))).val % (P * 1) = u.val % (P * 1) := by
  have h : ∀ v : ℕ, (v + P * d.val) % (P * m * 1) % (P * 1) = v % (P * 1) := fun v => by
    rw [Nat.mod_mod_of_dvd _ (mul_dvd_mul_right (dvd_mul_right P m) 1), mul_one,
      Nat.add_mul_mod_self_left]
  rw [block_shift_val, h]

/-- The torus Hamiltonian is covariant under translations. -/
private theorem block_torusHam_shift {L : ℕ} [NeZero L] (v : Site L) (V : Site L → ℝ) :
    Anderson2D.Sampling.torusHam L (fun z => V (z + v)) =
      (Anderson2D.Sampling.torusHam L V).submatrix (Equiv.addRight v) (Equiv.addRight v) := by
  ext x y
  have h1 : ∀ d : Site L, (y + v = x + v + d) = (y = x + d) := fun d => by
    rw [add_right_comm, add_left_inj]
  have h2 : ∀ d : Site L, (y + v = x + v - d) = (y = x - d) := fun d => by
    rw [add_sub_right_comm, add_left_inj]
  simp only [Anderson2D.Sampling.torusHam, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.map_apply, Matrix.diagonal_apply, Equiv.coe_addRight, Anderson2D.hopping,
    Matrix.of_apply, h1, h2, add_left_inj]

/-- The scattering matrix is covariant under a relabelling of the sites. -/
private theorem block_scat_shift {L : ℕ} [NeZero L] (e : Site L ≃ Site L)
    (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ) (E ξ : ℝ) (x y : Site L) :
    scatMatrix (H.submatrix e e) (fun z => a (e z)) E ξ x y = scatMatrix H a E ξ (e x) (e y) := by
  have hA : scatArg (H.submatrix e e) (fun z => a (e z)) E ξ = (scatArg H a E ξ).submatrix e e := by
    ext i j
    simp only [scatArg, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.map_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, e.injective.eq_iff]
  have hG : scatResolvent (H.submatrix e e) (fun z => a (e z)) E ξ =
      (scatResolvent H a E ξ).submatrix e e := by
    rw [scatResolvent_eq, scatResolvent_eq, hA, Matrix.inv_submatrix_equiv]
  simp only [scatMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, hG, Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]

/-- The laws of all tiles are the same: the translation of the samples by `c` preserves the law and
translates the compression by a map `e` of the sites that keeps the distances. -/
theorem tile_shift {P m : ℕ} [NeZero P] [NeZero m] (s : TileScale) (t : Tile P 1) (ν : Measure ℝ)
    (hp : IsProbabilityMeasure (t.law s ν)) (c : Site m) :
    MeasurePreserving (fun (w : Site m → t.Sample) j => w (j + c)) (startLaw s t ν m)
        (startLaw s t ν m) ∧
      ∃ e : Site (P * m * 1) ≃ Site (P * m * 1), (∀ x, tileOf P 1 m (e x) = tileOf P 1 m x + c) ∧
        (∀ x y, Anderson2D.torusDist (e x) (e y) = Anderson2D.torusDist x y) ∧
        ∀ (ξ : ℝ) (w : Site m → t.Sample) (x y : Site (P * m * 1)),
          heightSites s t m ξ (fun j => w (j + c)) x y = heightSites s t m ξ w (e x) (e y) := by
  have := hp
  set v : Site (P * m * 1) := (((P * c.1.val : ℕ) : ZMod (P * m * 1)),
    ((P * c.2.val : ℕ) : ZMod (P * m * 1))) with hv
  have htile : ∀ x, tileOf P 1 m (x + v) = tileOf P 1 m x + c := fun x =>
    Prod.ext (block_shift_quot c.1 x.1) (block_shift_quot c.2 x.2)
  have hpos : ∀ x, tilePos P 1 m (x + v) = tilePos P 1 m x := fun x => by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · simp only [tilePos, Fin.val_ofNat]
      exact block_shift_mod c.1 x.1
    · simp only [tilePos, Fin.val_ofNat]
      exact block_shift_mod c.2 x.2
  refine ⟨?_, Equiv.addRight v, htile, fun x y => ?_, fun ξ w x y => ?_⟩
  · have h := block_law (m := m) (a := m) le_rfl (t.law s ν) (c + midTile m)
    have e : blockSample (Ω := t.Sample) m m (c + midTile m) = fun w j => w (j + c) := by
      funext w j
      rw [blockSample, block_tile_full]
    rw [e] at h
    exact h
  · simp only [Equiv.coe_addRight, Anderson2D.torusDist, Anderson2D.cyclicDist, Prod.fst_add,
      Prod.snd_add, add_sub_add_right_eq_sub]
  · have hstr : ∀ d, startStr s (fun j => w (j + c)) d = startStr s w (d + c) := fun d => by
      simp only [startStr]
    have ha : atCentres P 1 m (startStr s fun j => w (j + c)) =
        fun z => atCentres P 1 m (startStr s w) (Equiv.addRight v z) := by
      funext z
      simp only [atCentres, Equiv.coe_addRight, hpos, htile, hstr]
    have hV : (gluePot P 1 m s.M fun d => (w (d + c)).2.2) =
        fun z => gluePot P 1 m s.M (fun d => (w d).2.2) (z + v) := by
      funext z
      simp only [gluePot, hpos, htile]
    have hH : startHam s t m (fun j => w (j + c)) =
        (startHam s t m w).submatrix (Equiv.addRight v) (Equiv.addRight v) := by
      unfold startHam
      rw [hV]
      exact block_torusHam_shift v _
    unfold heightSites
    rw [hH, ha]
    exact block_scat_shift (Equiv.addRight v) _ _ _ _ x y

end AndersonEdge.Incoming
