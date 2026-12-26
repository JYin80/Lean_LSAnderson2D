module

public import AndersonEdge.Screen.Basic

/-!
# The cells outside the cores and the cut

The partition of ring and gap into cells, the cut across the boundary of a set of tiles with its
pieces, §51.3 [sub:screen-3], and the cells and pins of the square of radius `75 √κ` about a centre.
The size `κ`, the number of units and the number of sites per unit are free: §51 has `κ = u` and one
site per unit, and §61 has `κ = k` and one hundred units.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Screen

open Readings Packet

/-- The geometry of a tile of `b` units with `q` sites per unit at the size `κ`, in the mesh `h`:
the pitch is about `100 √κ`, the core has radius about `8 √κ`, and the scale `ρ` of the cells is
`h` or `κ^{-20}`. -/
structure TileFrame (κ h ρ : ℝ) (b q rc : ℕ) : Prop where
  /-- The centre is in the middle of the tile. -/
  even : Even b
  /-- The mesh. -/
  mesh : 0 < h ∧ h ≤ 1
  /-- The pitch. -/
  pitch : 99 * Real.sqrt κ ≤ h * (b * q : ℕ) ∧ h * (b * q : ℕ) ≤ 102 * Real.sqrt κ
  /-- The radius of the core. -/
  core : 8 * Real.sqrt κ ≤ h * rc ∧ h * rc ≤ 8 * Real.sqrt κ + 2 * h
  /-- The scale of the cells. -/
  scale : ρ = h ∨ ρ = κ ^ (-20 : ℝ) ∧ h ≤ κ ^ (-21 : ℝ)

/-- The two nets of pins in the core of radius `rc`: all sites of the core at a mesh which is at
least a power of `κ`, or one pin in each cell of a partition of the core at the scale `κ^{-20}`,
away from the centre. The map `site` is the position of the core square in the tile. -/
def IsCoreNet (κ Cn h ρ : ℝ) {b q : ℕ} [NeZero b] [NeZero q] (rc : ℕ) {J : Type*}
    (pos : J → Fin (b * q) × Fin (b * q)) : Prop :=
  (ρ = h ∧ κ ^ (-Cn) ≤ h ∧ Set.range pos = tileSquare b q rc) ∨
    (ρ = κ ^ (-20 : ℝ) ∧ h ≤ κ ^ (-21 : ℝ) ∧ tileCtr b q ∉ Set.range pos ∧
      ∃ (M d : ℝ) (n : ℕ) (_ : NeZero n) (site : Site n → Fin (b * q) × Fin (b * q)),
        n = 2 * rc + 1 ∧ packH M d = h ∧
        (∀ z, (((site z).1 : ℕ) : ℤ) = (b / 2 * q : ℕ) + (cen z).1 ∧
          (((site z).2 : ℕ) : ℤ) = (b / 2 * q : ℕ) + (cen z).2) ∧
        IsCellNet M d ρ {z | site z ∈ Set.range pos})

/-! ### Distances on the cycle -/

/-- The cyclic distance in the coordinates which start at `A`. -/
private theorem grid_cyc {N : ℕ} [NeZero N] (A x y : ZMod N) :
    ((x - A).val ≤ (y - A).val ∧ cyclicDist x y =
        min ((y - A).val - (x - A).val) (N - ((y - A).val - (x - A).val))) ∨
      ((y - A).val ≤ (x - A).val ∧ cyclicDist x y =
        min ((x - A).val - (y - A).val) (N - ((x - A).val - (y - A).val))) := by
  have key : ∀ u v : ZMod N, u.val < v.val →
      (u - v).val = N - (v.val - u.val) ∧ (v - u).val = v.val - u.val := by
    intro u v h
    have hv := ZMod.val_lt v
    have e1 : v - u = ((v.val - u.val : ℕ) : ZMod N) := by rw [Nat.cast_sub h.le]; simp
    have e2 : u - v = ((N - (v.val - u.val) : ℕ) : ZMod N) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub h.le]; simp
    rw [e1, e2, ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)]
    exact ⟨rfl, rfl⟩
  have e1 : x - y = (x - A) - (y - A) := by ring
  have e2 : y - x = (y - A) - (x - A) := by ring
  unfold cyclicDist
  rw [e1, e2]
  rcases lt_trichotomy (x - A).val (y - A).val with h | h | h
  · obtain ⟨p, q⟩ := key _ _ h
    exact Or.inl ⟨h.le, by rw [p, q, min_comm]⟩
  · have : x - A = y - A := ZMod.val_injective N h
    exact Or.inl ⟨h.le, by rw [this]; simp⟩
  · obtain ⟨p, q⟩ := key _ _ h
    exact Or.inr ⟨h.le, by rw [p, q]⟩

/-- The cyclic distance in terms of the representatives. -/
private theorem grid_cyc0 {N : ℕ} [NeZero N] (x y : ZMod N) :
    (x.val ≤ y.val ∧ cyclicDist x y = min (y.val - x.val) (N - (y.val - x.val))) ∨
      (y.val ≤ x.val ∧ cyclicDist x y = min (x.val - y.val) (N - (x.val - y.val))) := by
  simpa using grid_cyc 0 x y

private theorem grid_cyc_comm {N : ℕ} (x y : ZMod N) : cyclicDist x y = cyclicDist y x :=
  min_comm _ _

private theorem grid_cyc_tri {N : ℕ} [NeZero N] (x y z : ZMod N) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hz := ZMod.val_lt z
  have h1 := grid_cyc0 x y
  have h2 := grid_cyc0 y z
  have h3 := grid_cyc0 x z
  omega

private theorem grid_dist_comm {N : ℕ} (x y : Site N) : torusDist x y = torusDist y x := by
  unfold torusDist
  rw [grid_cyc_comm x.1, grid_cyc_comm x.2]

private theorem grid_dist_tri {N : ℕ} [NeZero N] (x y z : Site N) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := grid_cyc_tri x.1 y.1 z.1
  have h2 := grid_cyc_tri x.2 y.2 z.2
  unfold torusDist
  omega

private theorem grid_dist_self {N : ℕ} (x : Site N) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

private theorem grid_dist_sub {N : ℕ} (x o : Site N) : torusDist (x - o) 0 = torusDist x o := by
  simp [torusDist, cyclicDist]

private theorem grid_dist_sub' {N : ℕ} (x y o : Site N) :
    torusDist (x - o) (y - o) = torusDist x y := by
  simp [torusDist, cyclicDist]

private theorem grid_dist_pos {N : ℕ} {x y : Site N} (h : x ≠ y) : 1 ≤ torusDist x y := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  apply h
  unfold torusDist cyclicDist at h0
  simp only [Nat.max_eq_zero_iff, Nat.min_eq_zero_iff, ZMod.val_eq_zero, sub_eq_zero] at h0
  exact Prod.ext (h0.1.elim id Eq.symm) (h0.2.elim id Eq.symm)

private theorem grid_dist_e1 {N : ℕ} [NeZero N] (x : Site N) :
    torusDist x (x + (1, 0)) ≤ 1 ∧ torusDist x (x + (0, 1)) ≤ 1 := by
  have h1 : ((1 : ZMod N)).val ≤ 1 := by
    have h := ZMod.val_natCast N 1
    rw [Nat.cast_one] at h
    rw [h]; exact Nat.mod_le _ _
  constructor <;> simp [torusDist, cyclicDist, h1]

private theorem grid_sd_tri {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h) (x y z : Site N) :
    sdist h x z ≤ sdist h x y + sdist h y z := by
  unfold sdist
  have : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by
    exact_mod_cast grid_dist_tri x y z
  nlinarith

private theorem grid_sd_comm {N : ℕ} (h : ℝ) (x y : Site N) : sdist h x y = sdist h y x := by
  unfold sdist; rw [grid_dist_comm]

private theorem grid_sd_self {N : ℕ} (h : ℝ) (x : Site N) : sdist h x x = 0 := by
  unfold sdist; rw [grid_dist_self]; simp

/-! ### Tiles -/

section Tiles

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- The value of a coordinate of a centre. -/
private theorem grid_ctr_val {N T H : ℕ} [NeZero N] (hN : N = m * T) (hT : T = 2 * H) (hH : 0 < H)
    (c : ZMod m) : ((c.val * T + H : ℕ) : ZMod N).val = c.val * T + H := by
  refine ZMod.val_cast_of_lt ?_
  have h := Nat.mul_le_mul_right T (Nat.succ_le_of_lt (ZMod.val_lt c))
  rw [Nat.succ_mul] at h
  omega

omit [NeZero m] in
private theorem grid_quot {N T : ℕ} [NeZero N] (hN : N = m * T) (hT : 0 < T) (x : ZMod N) :
    ((x.val / T : ℕ) : ZMod m).val = x.val / T := by
  refine ZMod.val_cast_of_lt ((Nat.div_lt_iff_lt_mul hT).2 ?_)
  rw [← hN]; exact ZMod.val_lt x

private theorem grid_quot_adj {N T : ℕ} [NeZero N] (hN : N = m * T) (hT : 0 < T) (x y : ZMod N)
    (h : cyclicDist x y ≤ T) :
    cyclicDist ((x.val / T : ℕ) : ZMod m) ((y.val / T : ℕ) : ZMod m) ≤ 1 := by
  have key : ∀ x y : ZMod N, x.val ≤ y.val →
      min (y.val - x.val) (N - (y.val - x.val)) ≤ T →
      cyclicDist ((x.val / T : ℕ) : ZMod m) ((y.val / T : ℕ) : ZMod m) ≤ 1 := by
    intro x y hle h
    have h1 := grid_cyc0 ((x.val / T : ℕ) : ZMod m) ((y.val / T : ℕ) : ZMod m)
    rw [grid_quot hN hT, grid_quot hN hT] at h1
    have hy := ZMod.val_lt y
    have ex := Nat.div_add_mod x.val T
    have ey := Nat.div_add_mod y.val T
    have mx := Nat.mod_lt x.val hT
    have my := Nat.mod_lt y.val hT
    have hm : y.val / T < m := (Nat.div_lt_iff_lt_mul hT).2 (by rw [← hN]; exact hy)
    have hd := Nat.div_le_div_right (c := T) hle
    generalize x.val / T = i at *
    generalize y.val / T = j at *
    have : j ≤ i + 1 ∨ m ≤ j - i + 1 := by
      by_contra hc
      push Not at hc
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_lt hc.1
      obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_lt hc.2
      have hv' : m = u + 4 + v := by omega
      have e1 : T * j = T * i + 2 * T + T * u := by rw [hu]; ring
      have e2 : m * T = 4 * T + T * u + T * v := by rw [hv']; ring
      omega
    omega
  rcases grid_cyc0 x y with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key x y h1 (h2 ▸ h)
  · rw [grid_cyc_comm]; exact key y x h1 (h2 ▸ h)

private theorem grid_quot_in {N T H : ℕ} [NeZero N] (hN : N = m * T) (hT : T = 2 * H)
    (hH : 0 < H) (x : ZMod N) :
    cyclicDist x (((((x.val / T : ℕ) : ZMod m).val * T + H : ℕ)) : ZMod N) ≤ H := by
  have h1 := grid_cyc0 x (((((x.val / T : ℕ) : ZMod m).val * T + H : ℕ)) : ZMod N)
  rw [grid_ctr_val hN hT hH, grid_quot hN (by omega)] at h1
  rw [grid_quot hN (by omega)]
  have ex := Nat.div_add_mod' x.val T
  have mx := Nat.mod_lt x.val (show 0 < T by omega)
  omega

private theorem grid_quot_out {N T H : ℕ} [NeZero N] (hN : N = m * T) (hT : T = 2 * H)
    (hH : 0 < H) (x : ZMod N) (c : ZMod m) (hc : ((x.val / T : ℕ) : ZMod m) ≠ c) :
    H ≤ cyclicDist x ((c.val * T + H : ℕ) : ZMod N) := by
  have h1 := grid_cyc0 x ((c.val * T + H : ℕ) : ZMod N)
  rw [grid_ctr_val hN hT hH] at h1
  have h0 : x.val / T ≠ c.val := fun h => hc (by rw [h]; simp)
  have ex := Nat.div_add_mod' x.val T
  have mx := Nat.mod_lt x.val (show 0 < T by omega)
  have hx := ZMod.val_lt x
  have h := Nat.mul_le_mul_right T (Nat.succ_le_of_lt (ZMod.val_lt c))
  rw [Nat.succ_mul, ← hN] at h
  rcases lt_or_gt_of_ne h0 with h2 | h2 <;> have h3 := Nat.mul_le_mul_right T h2 <;>
    rw [Nat.succ_mul] at h3 <;> omega

private theorem grid_ctr_far {N T H : ℕ} [NeZero N] (hN : N = m * T) (hT : T = 2 * H)
    (hH : 0 < H) {c c' : ZMod m} (hc : c ≠ c') :
    T ≤ cyclicDist ((c.val * T + H : ℕ) : ZMod N) ((c'.val * T + H : ℕ) : ZMod N) := by
  have h1 := grid_cyc0 ((c.val * T + H : ℕ) : ZMod N) ((c'.val * T + H : ℕ) : ZMod N)
  rw [grid_ctr_val hN hT hH, grid_ctr_val hN hT hH] at h1
  have h0 : c.val ≠ c'.val := fun h => hc (ZMod.val_injective m h)
  have h := Nat.mul_le_mul_right T (Nat.succ_le_of_lt (ZMod.val_lt c))
  have h' := Nat.mul_le_mul_right T (Nat.succ_le_of_lt (ZMod.val_lt c'))
  rw [Nat.succ_mul, ← hN] at h h'
  rcases lt_or_gt_of_ne h0 with h2 | h2 <;> have h3 := Nat.mul_le_mul_right T h2 <;>
    rw [Nat.succ_mul] at h3 <;> omega

omit [NeZero b] [NeZero q] [NeZero m] in
private theorem grid_side : b * m * q = m * (b * q) := by ring

/-- An even number of units gives an even pitch. -/
private theorem grid_half (hb : Even b) : b * q = 2 * (b / 2 * q) ∧ 0 < b / 2 * q := by
  obtain ⟨a, rfl⟩ := hb
  have h : a + a ≠ 0 := NeZero.ne _
  have h2 : (a + a) / 2 = a := by omega
  rw [h2]
  exact ⟨by ring, Nat.mul_pos (by omega) (NeZero.pos q)⟩

/-- Sites at distance at most one pitch lie in neighbouring tiles. -/
private theorem grid_tile_adj (x y : Site (b * m * q)) (h : torusDist x y ≤ b * q) :
    torusDist (tileOf b q m x) (tileOf b q m y) ≤ 1 := by
  have hT : 0 < b * q := NeZero.pos _
  exact max_le (grid_quot_adj grid_side hT _ _ ((le_max_left _ _).trans h))
    (grid_quot_adj grid_side hT _ _ ((le_max_right _ _).trans h))

/-- The sites of a tile are near its centre. -/
private theorem grid_tile_in (hb : Even b) (x : Site (b * m * q)) :
    torusDist x (centreSite b q m (tileOf b q m x)) ≤ b / 2 * q := by
  obtain ⟨h1, h2⟩ := grid_half (q := q) hb
  exact max_le (grid_quot_in grid_side h1 h2 _) (grid_quot_in grid_side h1 h2 _)

/-- The other sites are not. -/
private theorem grid_tile_out (hb : Even b) (x : Site (b * m * q)) {c : Site m}
    (hc : tileOf b q m x ≠ c) : b / 2 * q ≤ torusDist x (centreSite b q m c) := by
  obtain ⟨h1, h2⟩ := grid_half (q := q) hb
  by_cases h : (tileOf b q m x).1 = c.1
  · exact (grid_quot_out grid_side h1 h2 _ c.2 fun h' => hc (Prod.ext h h')).trans
      (le_max_right _ _)
  · exact (grid_quot_out grid_side h1 h2 _ c.1 h).trans (le_max_left _ _)

/-- The centre lies in its tile. -/
private theorem grid_tile_ctr (hb : Even b) (c : Site m) :
    tileOf b q m (centreSite b q m c) = c := by
  obtain ⟨h1, h2⟩ := grid_half (q := q) hb
  by_contra h
  have := grid_tile_out hb _ h
  rw [grid_dist_self] at this
  omega

/-- Two centres have distance at least one pitch. -/
private theorem grid_ctr_dist (hb : Even b) {c c' : Site m} (hc : c ≠ c') :
    b * q ≤ torusDist (centreSite b q m c) (centreSite b q m c') := by
  obtain ⟨h1, h2⟩ := grid_half (q := q) hb
  by_cases h : c.1 = c'.1
  · exact (grid_ctr_far grid_side h1 h2 fun h' => hc (Prod.ext h h')).trans (le_max_right _ _)
  · exact (grid_ctr_far grid_side h1 h2 h).trans (le_max_left _ _)

end Tiles

/-! ### Rectangles -/

/-- Rectangles in coordinates. -/
private theorem grid_box_mem {N : ℕ} [NeZero N] {A y : Site N} {m₁ m₂ : ℕ} (h₁ : m₁ ≤ N)
    (h₂ : m₂ ≤ N) : y ∈ latBox A m₁ m₂ ↔ (y.1 - A.1).val < m₁ ∧ (y.2 - A.2).val < m₂ := by
  unfold latBox
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    simp only [add_sub_cancel_left]
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)]
    exact ⟨hi, hj⟩
  · intro h
    exact ⟨_, _, h, by simp⟩

/-- The number of sites of a rectangle. -/
private theorem grid_box_card {N : ℕ} [NeZero N] (A : Site N) {m₁ m₂ : ℕ} (h₁ : m₁ ≤ N)
    (h₂ : m₂ ≤ N) : (latBox A m₁ m₂).card = m₁ * m₂ := by
  unfold latBox
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  rintro ⟨i, j⟩ hi ⟨i', j'⟩ hj h
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hi hj
  simp only [Prod.mk.injEq, add_right_inj] at h
  have e1 := congrArg ZMod.val h.1
  have e2 := congrArg ZMod.val h.2
  rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at e1 e2
  exact Prod.ext e1 e2

private theorem grid_box_move {N : ℕ} (A o : Site N) (m₁ m₂ : ℕ) :
    moveSet o (latBox A m₁ m₂) = latBox (A - o) m₁ m₂ := by
  classical
  unfold moveSet latBox
  rw [Finset.image_image]
  refine Finset.image_congr fun i _ => Prod.ext ?_ ?_ <;> simp <;> ring

private theorem grid_isBox_move {N : ℕ} {h ρ C : ℝ} {Q : Finset (Site N)} (o : Site N)
    (H : IsBox h ρ C Q) : IsBox h ρ C (moveSet o Q) := by
  obtain ⟨A, m₁, m₂, rfl, H⟩ := H
  exact ⟨A - o, m₁, m₂, grid_box_move A o m₁ m₂, H⟩

private theorem grid_mem_move {N : ℕ} {o y : Site N} {Q : Finset (Site N)} :
    y ∈ moveSet o Q ↔ y + o ∈ Q := by
  unfold moveSet
  rw [Finset.mem_image]
  exact ⟨fun ⟨x, hx, h⟩ => by rw [← h]; simpa using hx, fun h => ⟨_, h, by simp⟩⟩

/-- The distance of a site of an arc from the sites outside. -/
private theorem grid_arc {N : ℕ} [NeZero N] (A x y : ZMod N) {k : ℕ} (hx : (x - A).val < k)
    (hy : k ≤ (y - A).val) : min ((x - A).val + 1) (k - (x - A).val) ≤ cyclicDist x y := by
  have := grid_cyc A x y
  have := ZMod.val_lt (y - A)
  omega

/-- Two sites of an arc have distance less than its length. -/
private theorem grid_arc_in {N : ℕ} [NeZero N] (A x y : ZMod N) {k : ℕ} (hx : (x - A).val < k)
    (hy : (y - A).val < k) : cyclicDist x y < k := by
  have := grid_cyc A x y
  omega

/-- The diameter of a rectangle. -/
private theorem grid_box_diam {N : ℕ} [NeZero N] {h ρ C : ℝ} {Q : Finset (Site N)} (hh : 0 < h)
    (H : IsBox h ρ C Q) {x y : Site N} (hx : x ∈ Q) (hy : y ∈ Q) : sdist h x y ≤ C * ρ := by
  obtain ⟨A, m₁, m₂, rfl, -, -, h1, h2, -, h3, -, h4⟩ := H
  rw [grid_box_mem h1 h2] at hx hy
  have e1 := grid_arc_in _ _ _ hx.1 hy.1
  have e2 := grid_arc_in _ _ _ hx.2 hy.2
  unfold sdist
  rcases le_total (cyclicDist x.1 y.1) (cyclicDist x.2 y.2) with h5 | h5
  · have : (torusDist x y : ℝ) ≤ m₂ := by
      unfold torusDist; rw [max_eq_right h5]; exact_mod_cast e2.le
    nlinarith
  · have : (torusDist x y : ℝ) ≤ m₁ := by
      unfold torusDist; rw [max_eq_left h5]; exact_mod_cast e1.le
    nlinarith

/-- The number of sites of a square. -/
private theorem grid_ball_card {N : ℕ} [NeZero N] (o : Site N) (r : ℕ) (S : Finset (Site N))
    (hS : ∀ x ∈ S, torusDist x o ≤ r) : S.card ≤ (2 * r + 1) ^ 2 := by
  classical
  have h1 : S.card ≤ (Finset.range (2 * r + 1) ×ˢ Finset.range (2 * r + 1)).card := by
    let g : ℕ × ℕ → Site N := fun i => (o.1 - (r : ZMod N) + (i.1 : ZMod N),
      o.2 - (r : ZMod N) + (i.2 : ZMod N))
    have key : ∀ u v : ZMod N, cyclicDist u v ≤ r →
        ∃ i < 2 * r + 1, v - (r : ZMod N) + (i : ZMod N) = u := by
      intro u v h
      unfold cyclicDist at h
      rcases min_le_iff.1 h with h | h
      · refine ⟨r + (u - v).val, by omega, ?_⟩
        push_cast [ZMod.natCast_zmod_val]; ring
      · refine ⟨r - (v - u).val, by omega, ?_⟩
        rw [Nat.cast_sub h]
        push_cast [ZMod.natCast_zmod_val]; ring
    refine (Finset.card_le_card (t := (Finset.range (2 * r + 1) ×ˢ
      Finset.range (2 * r + 1)).image g) fun x hx => ?_).trans Finset.card_image_le
    have h := hS x hx
    obtain ⟨i, hi, e1⟩ := key x.1 o.1 ((le_max_left _ _).trans h)
    obtain ⟨j, hj, e2⟩ := key x.2 o.2 ((le_max_right _ _).trans h)
    exact Finset.mem_image.2 ⟨(i, j), by simp [hi, hj], Prod.ext e1 e2⟩
  rwa [Finset.card_product, Finset.card_range, ← sq] at h1

/-! ### The geometry of the tiles for a large size -/

/-- The consequences of `TileFrame` for a large size. -/
private theorem grid_frame {κ h ρ : ℝ} {b q rc : ℕ} (hκ : 10 ^ 6 ≤ κ)
    (hf : TileFrame κ h ρ b q rc) :
    1000 ≤ Real.sqrt κ ∧ Real.sqrt κ * Real.sqrt κ = κ ∧ 0 < h ∧ h ≤ 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧ h ≤ ρ ∧
      (ρ = h ∨ ρ = κ ^ (-20 : ℝ) ∧ κ * h ≤ ρ) := by
  have h0 : 0 < κ := by linarith [show (0 : ℝ) < 10 ^ 6 by norm_num]
  have h1 : 1 ≤ κ := le_trans (by norm_num) hκ
  have hh := hf.mesh.1
  refine ⟨Real.le_sqrt_of_sq_le (le_trans (by norm_num) hκ), Real.mul_self_sqrt h0.le, hh,
    hf.mesh.2, ?_⟩
  rcases hf.scale with h2 | ⟨h2, h3⟩
  · exact ⟨h2 ▸ hh, h2 ▸ hf.mesh.2, h2.ge, Or.inl h2⟩
  · have h4 : κ ^ (-20 : ℝ) = κ * κ ^ (-21 : ℝ) := by
      rw [← Real.rpow_one_add' h0.le (by norm_num)]; norm_num
    have h5 : κ * h ≤ ρ := by rw [h2, h4]; gcongr
    refine ⟨h2 ▸ by positivity, ?_, by nlinarith, Or.inr ⟨h2, h5⟩⟩
    rw [h2]; exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)

/-- Half a pitch. -/
private theorem grid_pitch {κ h ρ : ℝ} {b q rc : ℕ} [NeZero b] [NeZero q]
    (hf : TileFrame κ h ρ b q rc) :
    99 / 2 * Real.sqrt κ ≤ h * (b / 2 * q : ℕ) ∧ h * (b / 2 * q : ℕ) ≤ 51 * Real.sqrt κ ∧
      h * (b * q : ℕ) = 2 * (h * (b / 2 * q : ℕ)) := by
  have e : ((b * q : ℕ) : ℝ) = 2 * ((b / 2 * q : ℕ) : ℝ) := by
    exact_mod_cast (grid_half (q := q) hf.even).1
  have h1 := hf.pitch
  rw [e] at h1 ⊢
  exact ⟨by linarith, by linarith, by ring⟩

/-! ### The partition of an axis -/

/-- A partition of the numbers in `[a, e)` into intervals with lengths in `[s, 2s]`, none of which
has a point of `B` in its interior: `P x` is the first point and the length of the interval
of `x`. -/
def Grid_Axis (s : ℕ) (B : Set ℕ) (a e : ℕ) : Prop :=
  ∃ P : ℕ → ℕ × ℕ, ∀ x, a ≤ x → x < e →
    (a ≤ (P x).1 ∧ (P x).1 ≤ x ∧ x < (P x).1 + (P x).2 ∧ (P x).1 + (P x).2 ≤ e) ∧
      (s ≤ (P x).2 ∧ (P x).2 ≤ 2 * s) ∧
      (∀ y, (P x).1 ≤ y → y < (P x).1 + (P x).2 → P y = P x) ∧
      ∀ β ∈ B, (P x).1 + (P x).2 ≤ β ∨ β ≤ (P x).1

/-- One interval without points of `B` inside. -/
private theorem grid_axis_one {s : ℕ} {B : Set ℕ} {a e : ℕ} (hs : 1 ≤ s) (he : a + s ≤ e)
    (hB : ∀ β ∈ B, β ≤ a ∨ e ≤ β) : Grid_Axis s B a e := by
  set K := (e - a) / s with hK
  have hK1 : 1 ≤ K := (Nat.one_le_div_iff hs).2 (by omega)
  have eK := Nat.div_add_mod' (e - a) s
  have mK := Nat.mod_lt (e - a) hs
  rw [← hK] at eK
  obtain ⟨K', hK'⟩ := Nat.exists_eq_add_of_le' hK1
  have eK' : K * s = K' * s + s := by rw [hK']; ring
  let i : ℕ → ℕ := fun x => min ((x - a) / s) K'
  refine ⟨fun x => (a + i x * s, if i x = K' then e - (a + K' * s) else s), fun x h1 h2 => ?_⟩
  have ex := Nat.div_add_mod' (x - a) s
  have mx := Nat.mod_lt (x - a) hs
  have key : (i x = (x - a) / s ∧ i x < K') ∨ (i x = K' ∧ K' ≤ (x - a) / s) := by
    simp only [i]; omega
  have hb : (a ≤ a + i x * s ∧ a + i x * s ≤ x ∧
      x < a + i x * s + (if i x = K' then e - (a + K' * s) else s) ∧
      a + i x * s + (if i x = K' then e - (a + K' * s) else s) ≤ e) ∧
      (s ≤ (if i x = K' then e - (a + K' * s) else s) ∧
        (if i x = K' then e - (a + K' * s) else s) ≤ 2 * s) := by
    rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · have k3 := Nat.mul_le_mul_right s (Nat.succ_le_of_lt k2)
      rw [Nat.succ_mul] at k3
      rw [ite_eq_right (by omega)]
      rw [← k1] at ex
      omega
    · have k3 := Nat.mul_le_mul_right s k2
      rw [ite_eq_left k1, k1]
      omega
  refine ⟨hb.1, hb.2, fun y h3 h4 => ?_, fun β hβ => ?_⟩
  · have hi : i y = i x := by
      have ey := Nat.div_add_mod' (y - a) s
      have my := Nat.mod_lt (y - a) hs
      dsimp only at h3 h4
      have g1 : i x ≤ (y - a) / s := (Nat.le_div_iff_mul_le hs).2 (by omega)
      rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · rw [ite_eq_right (by omega)] at h4
        have g2 : (y - a) / s < i x + 1 := (Nat.div_lt_iff_lt_mul hs).2 (by
          rw [Nat.succ_mul]; omega)
        simp only [i] at *; omega
      · simp only [i] at *; omega
    dsimp only
    rw [hi]
  · dsimp only
    rcases hB β hβ with h | h
    · right; omega
    · left; omega

/-- Two neighbouring partitions. -/
private theorem grid_axis_add {s : ℕ} {B : Set ℕ} {a e f : ℕ} (h1 : Grid_Axis s B a e)
    (h2 : Grid_Axis s B e f) (hae : a ≤ e) (hef : e ≤ f) : Grid_Axis s B a f := by
  obtain ⟨P, hP⟩ := h1
  obtain ⟨P', hP'⟩ := h2
  refine ⟨fun x => if x < e then P x else P' x, fun x k1 k2 => ?_⟩
  by_cases hx : x < e
  · obtain ⟨p1, p2, p3, p4⟩ := hP x k1 hx
    simp only [ite_eq_left hx]
    refine ⟨by omega, p2, fun y k3 k4 => ?_, p4⟩
    rw [ite_eq_left (by omega)]; exact p3 y k3 k4
  · obtain ⟨p1, p2, p3, p4⟩ := hP' x (by omega) k2
    simp only [ite_eq_right hx]
    refine ⟨by omega, p2, fun y k3 k4 => ?_, p4⟩
    rw [ite_eq_right (by omega)]; exact p3 y k3 k4

/-- The partition of one tile, cut at the sides of the core and of a larger square. -/
private theorem grid_axis_tile {s rc r H : ℕ} (hs : 1 ≤ s) (h1 : s ≤ rc) (h2 : rc + s ≤ r)
    (h3 : r + s + 1 ≤ H) : Grid_Axis s {H - r, H - rc, H + rc + 1, H + r + 1} 0 (2 * H) := by
  have hB : ∀ a e : ℕ, (H - r ≤ a ∨ e ≤ H - r) → (H - rc ≤ a ∨ e ≤ H - rc) →
      (H + rc + 1 ≤ a ∨ e ≤ H + rc + 1) → (H + r + 1 ≤ a ∨ e ≤ H + r + 1) →
      ∀ β ∈ ({H - r, H - rc, H + rc + 1, H + r + 1} : Set ℕ), β ≤ a ∨ e ≤ β := by
    rintro a e k1 k2 k3 k4 β (rfl | rfl | rfl | rfl)
    exacts [k1, k2, k3, k4]
  have p1 := grid_axis_one (a := 0) (e := H - r) hs (by omega) (hB _ _ (by omega) (by omega)
    (by omega) (by omega))
  have p2 := grid_axis_one (a := H - r) (e := H - rc) hs (by omega) (hB _ _ (by omega) (by omega)
    (by omega) (by omega))
  have p3 := grid_axis_one (a := H - rc) (e := H + rc + 1) hs (by omega) (hB _ _ (by omega)
    (by omega) (by omega) (by omega))
  have p4 := grid_axis_one (a := H + rc + 1) (e := H + r + 1) hs (by omega) (hB _ _ (by omega)
    (by omega) (by omega) (by omega))
  have p5 := grid_axis_one (a := H + r + 1) (e := 2 * H) hs (by omega) (hB _ _ (by omega)
    (by omega) (by omega) (by omega))
  exact grid_axis_add (grid_axis_add (grid_axis_add (grid_axis_add p1 p2 (by omega) (by omega)) p3
    (by omega) (by omega)) p4 (by omega) (by omega)) p5 (by omega) (by omega)

private theorem grid_sub_val {N : ℕ} [NeZero N] (y A : ZMod N) :
    (A.val ≤ y.val ∧ (y - A).val = y.val - A.val) ∨
      (y.val < A.val ∧ (y - A).val = N - (A.val - y.val)) := by
  have hA := ZMod.val_lt A
  have hy := ZMod.val_lt y
  rcases lt_or_ge y.val A.val with h | h
  · refine Or.inr ⟨h, ?_⟩
    have e : y - A = ((N - (A.val - y.val) : ℕ) : ZMod N) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub h.le]; simp
    rw [e, ZMod.val_cast_of_lt (by omega)]
  · refine Or.inl ⟨h, ?_⟩
    have e : y - A = ((y.val - A.val : ℕ) : ZMod N) := by rw [Nat.cast_sub h]; simp
    rw [e, ZMod.val_cast_of_lt (by omega)]

/-- The partition of a cycle of `m` tiles into arcs. No arc crosses the boundary of a core or of a
square of radius `r` about a centre. -/
private theorem grid_axis {N T H m s rc r : ℕ} [NeZero N] [NeZero m] (hN : N = m * T)
    (hT : T = 2 * H) (hs : 1 ≤ s) (h1 : s ≤ rc) (h2 : rc + s ≤ r) (h3 : r + s + 1 ≤ H) :
    ∃ (A : ZMod N → ZMod N) (l : ZMod N → ℕ), ∀ x, (x - A x).val < l x ∧ s ≤ l x ∧
      l x ≤ 2 * s ∧ l x ≤ N ∧ (∀ y, (y - A x).val < l x → A y = A x ∧ l y = l x) ∧
      ∀ (c : ZMod m) (w : ℕ), w = rc ∨ w = r →
        (∀ y, (y - A x).val < l x → cyclicDist y ((c.val * T + H : ℕ) : ZMod N) ≤ w) ∨
          ∀ y, (y - A x).val < l x → w < cyclicDist y ((c.val * T + H : ℕ) : ZMod N) := by
  obtain ⟨P, hP⟩ := grid_axis_tile hs h1 h2 h3
  rw [← hT] at hP
  have hT0 : 0 < T := by omega
  refine ⟨fun x => ((x.val / T * T + (P (x.val % T)).1 : ℕ) : ZMod N), fun x => (P (x.val % T)).2,
    fun x => ?_⟩
  beta_reduce
  obtain ⟨⟨-, p2, p3, p4⟩, ⟨p5, p6⟩, p7, p8⟩ := hP (x.val % T) (Nat.zero_le _) (Nat.mod_lt _ hT0)
  set a := (P (x.val % T)).1 with ha
  set l := (P (x.val % T)).2 with hl
  set k := x.val / T with hk
  have ex : k * T + x.val % T = x.val := Nat.div_add_mod' _ _
  have hx := ZMod.val_lt x
  have hkm : k < m := (Nat.div_lt_iff_lt_mul hT0).2 (by rw [← hN]; exact hx)
  have hkT := Nat.mul_le_mul_right T (Nat.succ_le_of_lt hkm)
  rw [Nat.succ_mul, ← hN] at hkT
  have hA : ((k * T + a : ℕ) : ZMod N).val = k * T + a := ZMod.val_cast_of_lt (by omega)
  -- the sites of the arc
  have hy : ∀ y : ZMod N, (y - ((k * T + a : ℕ) : ZMod N)).val < l →
      y.val / T = k ∧ a ≤ y.val % T ∧ y.val % T < a + l ∧ k * T + y.val % T = y.val := by
    intro y h
    have h4 := grid_sub_val y ((k * T + a : ℕ) : ZMod N)
    rw [hA] at h4
    have hyN := ZMod.val_lt y
    have h5 : k * T + a ≤ y.val ∧ y.val < k * T + a + l := by omega
    have h6 : y.val / T = k := by
      refine le_antisymm (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hT0).2 ?_))
        ((Nat.le_div_iff_mul_le hT0).2 (by omega))
      rw [Nat.succ_mul]; omega
    have h7 : y.val / T * T + y.val % T = y.val := Nat.div_add_mod' _ _
    rw [h6] at h7
    exact ⟨h6, by omega, by omega, h7⟩
  refine ⟨?_, p5, p6, by omega, fun y h => ?_, fun c w hw => ?_⟩
  · have h4 := grid_sub_val x ((k * T + a : ℕ) : ZMod N)
    rw [hA] at h4
    omega
  · obtain ⟨g1, g2, g3, -⟩ := hy y h
    have := p7 _ g2 g3
    rw [this, g1]
    exact ⟨rfl, rfl⟩
  · have hc := Nat.mul_le_mul_right T (Nat.succ_le_of_lt (ZMod.val_lt c))
    rw [Nat.succ_mul, ← hN] at hc
    have hv := grid_ctr_val hN hT (by omega) c
    have hd : ∀ y : ZMod N, _ := fun y => grid_cyc0 y ((c.val * T + H : ℕ) : ZMod N)
    rw [hv] at hd
    by_cases hck : k = c.val
    · rw [← hck] at hd ⊢
      have q1 := p8 (H - w) (by rcases hw with rfl | rfl <;> simp)
      have q2 := p8 (H + w + 1) (by rcases hw with rfl | rfl <;> simp)
      rcases q1 with q1 | q1
      · right; intro y h
        have := hy y h; have := hd y; omega
      · rcases q2 with q2 | q2
        · left; intro y h
          have := hy y h; have := hd y; omega
        · right; intro y h
          have := hy y h; have := hd y; omega
    · right; intro y h
      have h5 := hy y h
      have h6 := hd y
      have h7 := Nat.mod_lt y.val hT0
      rcases lt_or_gt_of_ne hck with h8 | h8 <;> have h9 := Nat.mul_le_mul_right T h8 <;>
        rw [Nat.succ_mul] at h9 <;> omega

/-! ### The cells -/

/-- The middle part of a rectangle: it is contained in it, and its distance from the outside. -/
private theorem grid_mid {N : ℕ} [NeZero N] {A : Site N} {l₁ l₂ g : ℕ} (h₁ : l₁ ≤ N) (h₂ : l₂ ≤ N)
    {x : Site N} (hx : x ∈ latBox (A.1 + (g : ZMod N), A.2 + (g : ZMod N)) (l₁ - 2 * g)
      (l₂ - 2 * g)) :
    x ∈ latBox A l₁ l₂ ∧ ∀ y ∉ latBox A l₁ l₂, g + 1 ≤ torusDist x y := by
  rw [grid_box_mem (by omega) (by omega)] at hx
  have key : ∀ (u a : ZMod N) (l : ℕ), l ≤ N → (u - (a + (g : ZMod N))).val < l - 2 * g →
      (u - a).val < l - g ∧ g ≤ (u - a).val := by
    intro u a l hl h
    have e : u - a = ((g + (u - (a + (g : ZMod N))).val : ℕ) : ZMod N) := by
      push_cast [ZMod.natCast_zmod_val]; ring
    rw [e, ZMod.val_cast_of_lt (by omega)]
    omega
  have k1 := key _ _ _ h₁ hx.1
  have k2 := key _ _ _ h₂ hx.2
  refine ⟨(grid_box_mem h₁ h₂).2 ⟨by omega, by omega⟩, fun y hy => ?_⟩
  rw [grid_box_mem h₁ h₂, not_and_or, not_lt, not_lt] at hy
  unfold torusDist
  rcases hy with hy | hy
  · have := grid_arc A.1 x.1 y.1 (k := l₁) (by omega) hy
    omega
  · have := grid_arc A.2 x.2 y.2 (k := l₂) (by omega) hy
    omega

/-- A single site is a rectangle at the scale of the mesh. -/
private theorem grid_box_single {N : ℕ} [NeZero N] (x : Site N) {h C : ℝ} (hh : 0 < h)
    (hC : 1 ≤ C) : IsBox h h C {x} := by
  have h1 : h / C ≤ h := div_le_self hh.le hC
  have h2 : h ≤ C * h := le_mul_of_one_le_left hh.le hC
  exact ⟨x, 1, 1, by simp [latBox], le_rfl, le_rfl, NeZero.one_le, NeZero.one_le, by simpa,
    by simpa, by simpa, by simpa⟩

private theorem grid_single_margin {N : ℕ} {x y : Site N} {h : ℝ} (hh : 0 < h) (hxy : y ≠ x) :
    h / 16 ≤ sdist h x y := by
  have h1 : (1 : ℝ) ≤ torusDist x y := by exact_mod_cast grid_dist_pos hxy.symm
  unfold sdist
  nlinarith

/-- The sites outside the cores as cells. -/
private theorem grid_exists_literal {N rc : ℕ} [NeZero N] {C : Type} (ctr : C → Site N) {h L : ℝ}
    (hh : 0 < h) : ∃ (ι : Type) (_ : Fintype ι) (cell mid : ι → Finset (Site N)),
      IsGrid h h L rc ctr cell mid ∧ ∀ i, ∃ x, cell i = {x} := by
  classical
  let cell : {x : Site N // ∀ c, rc < torusDist x (ctr c)} → Finset (Site N) := fun i => {i.val}
  refine ⟨_, Fintype.ofFinite _, cell, cell, ⟨fun i => grid_box_single _ hh (by norm_num),
    fun i j hij => Finset.disjoint_singleton.2 fun e => hij (Subtype.ext e), fun x => ?_,
    fun i => subset_rfl, fun i => ⟨_, subset_rfl, grid_box_single _ hh (by norm_num)⟩,
    fun i x hx y hy => ?_, fun i c => ?_⟩, fun i => ⟨i.val, rfl⟩⟩
  · refine ⟨?_, fun h => ⟨⟨x, h⟩, Finset.mem_singleton_self _⟩⟩
    rintro ⟨i, hi⟩
    rw [Finset.mem_singleton.1 hi]; exact i.property
  · rw [Finset.mem_singleton.1 hx]
    exact grid_single_margin hh fun e => hy (Finset.mem_singleton.2 e)
  · rcases lt_or_ge (sdist h i.val (ctr c)) (20 * L) with k | k
    · left; intro x hx; rwa [Finset.mem_singleton.1 hx]
    · right; intro x hx; rwa [Finset.mem_singleton.1 hx]

/-- The cells at the scale `κ^{-20}`, as products of two arcs. -/
private theorem grid_exists_fine {κ h ρ : ℝ} {b q m rc : ℕ} [NeZero b] [NeZero q] [NeZero m]
    (hκ : 10 ^ 6 ≤ κ) (hf : TileFrame κ h ρ b q rc) (hρ : κ * h ≤ ρ) :
    ∃ (ι : Type) (_ : Fintype ι) (cell mid : ι → Finset (Site (b * m * q))),
      IsGrid h ρ (Real.sqrt κ) rc (centreSite b q m) cell mid := by
  classical
  obtain ⟨hL, hL2, hh, hh1, hρ0, hρ1, -, -⟩ := grid_frame hκ hf
  obtain ⟨hH1, hH2, -⟩ := grid_pitch hf
  obtain ⟨hT, hH0⟩ := grid_half (q := q) hf.even
  obtain ⟨hc1, hc2⟩ := hf.core
  set L := Real.sqrt κ
  set H := b / 2 * q
  -- the number of sites on a side of a cell
  set s := ⌈ρ / h⌉₊ with hs
  have s1 : ρ ≤ h * s := by
    have := Nat.le_ceil (ρ / h)
    rw [div_le_iff₀ hh] at this; linarith
  have s2 : h * s ≤ ρ + h := by
    have := (Nat.ceil_lt_add_one (div_pos hρ0 hh).le).le
    have := mul_le_mul_of_nonneg_left this hh.le
    rwa [mul_add, mul_div_cancel₀ _ hh.ne', mul_one] at this
  have s0 : 1 ≤ s := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos hρ0 hh)).ne'
  have hhρ : 10 ^ 6 * h ≤ ρ := (mul_le_mul_of_nonneg_right hκ hh.le).trans hρ
  -- the larger square
  set r := ⌈20 * L / h⌉₊ - 1 with hr
  have r0 : 0 < ⌈20 * L / h⌉₊ := Nat.ceil_pos.2 (by positivity)
  have r1 : ∀ n : ℕ, n ≤ r ↔ h * n < 20 * L := fun n => by
    have : n ≤ r ↔ n < ⌈20 * L / h⌉₊ := by omega
    rw [this, Nat.lt_ceil, lt_div_iff₀ hh, mul_comm]
  have r2 : 20 * L ≤ h * (r + 1) := by
    by_contra hc
    push Not at hc
    have := (r1 (r + 1)).2 (by push_cast; exact hc)
    omega
  have r3 := (r1 r).1 le_rfl
  have n1 : s ≤ rc := by
    have : h * s ≤ h * rc := by linarith
    exact_mod_cast le_of_mul_le_mul_left this hh
  have n2 : rc + s ≤ r := by
    have : h * (rc + s) ≤ h * r := by linarith
    exact_mod_cast le_of_mul_le_mul_left this hh
  have n3 : r + s + 1 ≤ H := by
    have : h * (r + s + 1) ≤ h * H := by linarith
    exact_mod_cast le_of_mul_le_mul_left this hh
  obtain ⟨A, l, hA⟩ := grid_axis (N := b * m * q) (m := m) grid_side hT s0 n1 n2 n3
  set g := s / 4 with hg
  let bx : Site (b * m * q) → Finset (Site (b * m * q)) := fun x =>
    latBox (A x.1, A x.2) (l x.1) (l x.2)
  have hbx : ∀ x y, y ∈ bx x ↔ (y.1 - A x.1).val < l x.1 ∧ (y.2 - A x.2).val < l x.2 :=
    fun x y => grid_box_mem (hA x.1).2.2.2.1 (hA x.2).2.2.2.1
  have hself : ∀ x, x ∈ bx x := fun x => (hbx x x).2 ⟨(hA x.1).1, (hA x.2).1⟩
  have heq : ∀ x y, y ∈ bx x → bx y = bx x := by
    intro x y hy
    rw [hbx] at hy
    obtain ⟨e1, e2⟩ := (hA x.1).2.2.2.2.1 _ hy.1
    obtain ⟨e3, e4⟩ := (hA x.2).2.2.2.2.1 _ hy.2
    simp only [bx, e1, e2, e3, e4]
  -- a cell is on one side of each square
  have hside : ∀ x (c : Site m) (w : ℕ), w = rc ∨ w = r →
      (∀ y ∈ bx x, torusDist y (centreSite b q m c) ≤ w) ∨
        ∀ y ∈ bx x, w < torusDist y (centreSite b q m c) := by
    intro x c w hw
    rcases (hA x.1).2.2.2.2.2 c.1 w hw with k1 | k1
    · rcases (hA x.2).2.2.2.2.2 c.2 w hw with k2 | k2
      · left; intro y hy
        rw [hbx] at hy
        exact max_le (k1 _ hy.1) (k2 _ hy.2)
      · right; intro y hy
        rw [hbx] at hy
        exact (k2 _ hy.2).trans_le (le_max_right _ _)
    · right; intro y hy
      rw [hbx] at hy
      exact (k1 _ hy.1).trans_le (le_max_left _ _)
  have hlen : ∀ x : ZMod (b * m * q), ρ ≤ h * l x ∧ h * l x ≤ 2 * (ρ + h) := fun x => by
    have a1 : (s : ℝ) ≤ l x := by exact_mod_cast (hA x).2.1
    have a2 : (l x : ℝ) ≤ 2 * s := by exact_mod_cast (hA x).2.2.1
    constructor <;> nlinarith
  have hlen' : ∀ x : ZMod (b * m * q), 1 ≤ l x - 2 * g ∧ ρ / 2 ≤ h * (l x - 2 * g : ℕ) ∧
      h * (l x - 2 * g : ℕ) ≤ 2 * (ρ + h) := fun x => by
    have a0 := (hA x).2.1
    have a1 : s ≤ 2 * (l x - 2 * g) := by omega
    have a2 : l x - 2 * g ≤ l x := Nat.sub_le _ _
    have a3 : (s : ℝ) ≤ 2 * (l x - 2 * g : ℕ) := by exact_mod_cast a1
    have a4 : ((l x - 2 * g : ℕ) : ℝ) ≤ l x := by exact_mod_cast a2
    have a5 := (hlen x).2
    refine ⟨by omega, ?_, ?_⟩ <;> nlinarith
  let ι := {Q : Finset (Site (b * m * q)) //
    ∃ x, (∀ c, rc < torusDist x (centreSite b q m c)) ∧ Q = bx x}
  have hpt : ∀ i : ι, ∃ x, (∀ c, rc < torusDist x (centreSite b q m c)) ∧ i.val = bx x :=
    fun i => i.property
  choose pt hpt1 hpt2 using hpt
  let mid : ι → Finset (Site (b * m * q)) := fun i =>
    latBox (A (pt i).1 + (g : ZMod _), A (pt i).2 + (g : ZMod _)) (l (pt i).1 - 2 * g)
      (l (pt i).2 - 2 * g)
  have hmid : ∀ i, ∀ x ∈ mid i, x ∈ i.val ∧ ∀ y ∉ i.val, g + 1 ≤ torusDist x y := by
    intro i x hx
    rw [hpt2 i]
    exact grid_mid (A := (A (pt i).1, A (pt i).2)) (hA _).2.2.2.1 (hA _).2.2.2.1 hx
  refine ⟨ι, Fintype.ofFinite _, fun i => i.val, mid, ⟨fun i => ?_, fun i j hij => ?_, fun x => ?_,
    fun i x hx => (hmid i x hx).1, fun i => ⟨mid i, subset_rfl, ?_⟩, fun i x hx y hy => ?_,
    fun i c => ?_⟩⟩
  · obtain ⟨a1, a2⟩ := hlen (pt i).1
    obtain ⟨a3, a4⟩ := hlen (pt i).2
    exact ⟨_, _, _, hpt2 i, s0.trans (hA _).2.1, s0.trans (hA _).2.1, (hA _).2.2.2.1,
      (hA _).2.2.2.1, by linarith, by linarith, by linarith, by linarith⟩
  · refine Finset.disjoint_left.2 fun y h1 h2 => hij (Subtype.ext ?_)
    rw [hpt2 i] at h1 ⊢
    rw [hpt2 j] at h2 ⊢
    rw [← heq _ _ h1, heq _ _ h2]
  · constructor
    · rintro ⟨i, hi⟩ c
      rcases hside (pt i) c rc (Or.inl rfl) with k | k
      · exact absurd (k _ (hself _)) (not_le.2 (hpt1 i c))
      · exact k x (hpt2 i ▸ hi)
    · exact fun hx => ⟨⟨bx x, x, hx, rfl⟩, hself x⟩
  · obtain ⟨a1, a2, a3⟩ := hlen' (pt i).1
    obtain ⟨a4, a5, a6⟩ := hlen' (pt i).2
    exact ⟨_, _, _, rfl, a1, a4, (Nat.sub_le _ _).trans (hA _).2.2.2.1,
      (Nat.sub_le _ _).trans (hA _).2.2.2.1, by linarith, by linarith, by linarith, by linarith⟩
  · have a1 : s ≤ 4 * torusDist x y := by have := (hmid i x hx).2 y hy; omega
    have a2 : (s : ℝ) ≤ 4 * torusDist x y := by exact_mod_cast a1
    unfold sdist
    nlinarith
  · rcases hside (pt i) c r (Or.inr rfl) with k | k
    · left; intro x hx
      exact (r1 _).1 (k x (hpt2 i ▸ hx))
    · right; intro x hx
      have : ((r + 1 : ℕ) : ℝ) ≤ torusDist x (centreSite b q m c) := by
        exact_mod_cast k x (hpt2 i ▸ hx)
      push_cast at this
      unfold sdist
      nlinarith

/-- The cells outside the cores, at the scale `κ^{-20}` or with the sites as cells. At the scale of
the mesh every cell is a single site. -/
theorem exists_grid : ∃ κ₀ : ℝ, ∀ (κ h ρ : ℝ) (b q m rc : ℕ) [NeZero b] [NeZero q] [NeZero m],
    κ₀ ≤ κ → TileFrame κ h ρ b q rc → 5 ≤ m →
    ∃ (ι : Type) (_ : Fintype ι) (cell mid : ι → Finset (Site (b * m * q))),
      IsGrid h ρ (Real.sqrt κ) rc (centreSite b q m) cell mid ∧
        (ρ = h → ∀ i, ∃ x, cell i = {x}) := by
  refine ⟨10 ^ 6, fun κ h ρ b q m rc _ _ _ hκ hf _ => ?_⟩
  obtain ⟨-, -, hh, -, -, -, -, h1 | ⟨-, h1⟩⟩ := grid_frame hκ hf
  · obtain ⟨ι, i, cell, mid, h2, h3⟩ := grid_exists_literal (rc := rc) (centreSite b q m)
      (L := Real.sqrt κ) hh
    exact ⟨ι, i, cell, mid, h1 ▸ h2, fun _ => h3⟩
  · obtain ⟨ι, i, cell, mid, h2⟩ := grid_exists_fine (m := m) hκ hf h1
    refine ⟨ι, i, cell, mid, h2, fun h3 => ?_⟩
    rw [h3] at h1
    have : (2 : ℝ) * h ≤ κ * h := by gcongr; exact le_trans (by norm_num) hκ
    linarith

/-! ### The cut -/

/-- The distance from a set of sites. -/
private theorem grid_set_dist {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h) {S : Set (Site N)}
    (hS : S.Nonempty) : ∃ d : Site N → ℝ, (∀ x, ∃ p ∈ S, d x = sdist h x p) ∧
      (∀ x, ∀ p ∈ S, d x ≤ sdist h x p) ∧ ∀ x y, |d x - d y| ≤ sdist h x y := by
  have hex : ∀ x : Site N, ∃ p ∈ S, ∀ p' ∈ S, sdist h x p ≤ sdist h x p' := fun x =>
    Set.exists_min_image S _ (Set.toFinite S) hS
  choose p hp hmin using hex
  refine ⟨fun x => sdist h x (p x), fun x => ⟨p x, hp x, rfl⟩, hmin, fun x y => ?_⟩
  have h1 := (hmin x _ (hp y)).trans (grid_sd_tri hh x y (p y))
  have h2 := (hmin y _ (hp x)).trans (grid_sd_tri hh y x (p x))
  rw [grid_sd_comm h y x] at h2
  rw [abs_le]
  constructor <;> linarith

private theorem grid_clamp (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  have h3 := abs_nonneg (a - b)
  rw [abs_le]
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

section Cut

variable {κ h ρ : ℝ} {b q m rc : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- One step changes a site by at most the mesh. -/
private theorem grid_sd_step {N : ℕ} {h : ℝ} (hh : 0 ≤ h) {x y : Site N}
    (hxy : torusDist x y ≤ 1) : sdist h x y ≤ h := by
  have : (torusDist x y : ℝ) ≤ 1 := by exact_mod_cast hxy
  exact mul_le_of_le_one_right hh this

/-- Sites at distance at most `99 √κ` lie in neighbouring tiles. -/
private theorem grid_near_tile (hf : TileFrame κ h ρ b q rc) {x y : Site (b * m * q)}
    (hxy : sdist h x y ≤ 99 * Real.sqrt κ) :
    torusDist (tileOf b q m x) (tileOf b q m y) ≤ 1 := by
  refine grid_tile_adj x y ?_
  have h1 := hxy.trans hf.pitch.1
  exact_mod_cast le_of_mul_le_mul_left h1 hf.mesh.1

/-- The weights of the bonds in one direction, divided among the tiles at distance `k`. -/
private theorem grid_assign (hκ : 10 ^ 6 ≤ κ) (hf : TileFrame κ h ρ b q rc) (c₀ : Site m) {k : ℕ}
    (χ : Site (b * m * q) → ℝ) {R : ℝ} (hR : R + h ≤ 3 * Real.sqrt κ)
    (hU : ∀ x, χ x ≠ 0 → ∃ p, k ≤ torusDist (tileOf b q m p) c₀ ∧ sdist h x p ≤ R)
    (hV : ∀ x, χ x ≠ 1 → ∃ p, torusDist (tileOf b q m p) c₀ < k ∧ sdist h x p ≤ R)
    (e : Site (b * m * q)) (he : ∀ x, torusDist x (x + e) ≤ 1) :
    ∃ β : Site m → Site (b * m * q) → ℝ, (∀ x, ∑ c, β c x = χ x - χ (x + e)) ∧
      (∀ c, torusDist c c₀ ≠ k → β c = 0) ∧
      ∀ c x, β c x = 0 ∨ β c x = χ x - χ (x + e) ∧ ∀ z, z = x ∨ z = x + e →
        45 * Real.sqrt κ ≤ sdist h z (centreSite b q m c) ∧
          sdist h z (centreSite b q m c) ≤ 54 * Real.sqrt κ := by
  classical
  obtain ⟨hL, -, hh, -, -, -, -, -⟩ := grid_frame hκ hf
  obtain ⟨hH1, hH2, -⟩ := grid_pitch hf
  have hex : ∀ x, ∃ c : Site m, χ x ≠ χ (x + e) → torusDist c c₀ = k ∧ ∀ z, z = x ∨ z = x + e →
      45 * Real.sqrt κ ≤ sdist h z (centreSite b q m c) ∧
        sdist h z (centreSite b q m c) ≤ 54 * Real.sqrt κ := by
    intro x
    by_cases hx : χ x = χ (x + e)
    · exact ⟨0, fun h => absurd hx h⟩
    have hs1 := grid_sd_step hh.le (he x)
    have hs2 : sdist h (x + e) x ≤ h := by rwa [grid_sd_comm]
    -- a site close to one end is close to both
    have hboth : ∀ y p, (y = x ∨ y = x + e) → sdist h y p ≤ R →
        ∀ z, z = x ∨ z = x + e → sdist h z p ≤ R + h := by
      rintro y p (rfl | rfl) hy z (rfl | rfl)
      · linarith
      · have := grid_sd_tri hh.le (y + e) y p; linarith
      · have := grid_sd_tri hh.le z (z + e) p; linarith
      · linarith
    obtain ⟨p, hp1, hp2⟩ : ∃ p, k ≤ torusDist (tileOf b q m p) c₀ ∧
        ∀ z, z = x ∨ z = x + e → sdist h z p ≤ R + h := by
      by_cases h0 : χ x = 0
      · obtain ⟨p, h1, h2⟩ := hU (x + e) fun h => hx (h0.trans h.symm)
        exact ⟨p, h1, hboth _ p (Or.inr rfl) h2⟩
      · obtain ⟨p, h1, h2⟩ := hU x h0
        exact ⟨p, h1, hboth _ p (Or.inl rfl) h2⟩
    obtain ⟨p', hq1, hq2⟩ : ∃ p, torusDist (tileOf b q m p) c₀ < k ∧
        ∀ z, z = x ∨ z = x + e → sdist h z p ≤ R + h := by
      by_cases h0 : χ x = 1
      · obtain ⟨p, h1, h2⟩ := hV (x + e) fun h => hx (h0.trans h.symm)
        exact ⟨p, h1, hboth _ p (Or.inr rfl) h2⟩
      · obtain ⟨p, h1, h2⟩ := hV x h0
        exact ⟨p, h1, hboth _ p (Or.inl rfl) h2⟩
    have hpp : sdist h p p' ≤ 99 * Real.sqrt κ := by
      have h1 := grid_sd_tri hh.le p x p'
      have h2 := hp2 x (Or.inl rfl)
      have h3 := hq2 x (Or.inl rfl)
      rw [grid_sd_comm] at h2
      linarith
    have hadj := grid_near_tile hf hpp
    have htri := grid_dist_tri (tileOf b q m p) (tileOf b q m p') c₀
    refine ⟨tileOf b q m p, fun _ => ⟨by omega, fun z hz => ?_⟩⟩
    set o := centreSite b q m (tileOf b q m p)
    have h1 : sdist h p o ≤ 51 * Real.sqrt κ := by
      refine le_trans ?_ hH2
      have : (torusDist p o : ℝ) ≤ (b / 2 * q : ℕ) := by exact_mod_cast grid_tile_in hf.even p
      exact mul_le_mul_of_nonneg_left this hh.le
    have h2 : 99 / 2 * Real.sqrt κ ≤ sdist h p' o := by
      refine hH1.trans ?_
      have : ((b / 2 * q : ℕ) : ℝ) ≤ torusDist p' o := by
        exact_mod_cast grid_tile_out hf.even p' fun h => by rw [h] at hq1; omega
      exact mul_le_mul_of_nonneg_left this hh.le
    have h3 := grid_sd_tri hh.le z p o
    have h4 := grid_sd_tri hh.le p' z o
    have h5 := hp2 z hz
    have h6 := hq2 z hz
    rw [grid_sd_comm] at h6
    constructor <;> linarith
  choose t ht using hex
  refine ⟨fun c x => if t x = c then χ x - χ (x + e) else 0, fun x => by simp, fun c hc => ?_,
    fun c x => ?_⟩
  · funext x
    by_cases h1 : t x = c
    · by_cases h2 : χ x = χ (x + e)
      · simp [h2]
      · exact absurd (h1 ▸ (ht x h2).1) hc
    · simp [h1]
  · by_cases h1 : t x = c
    · by_cases h2 : χ x = χ (x + e)
      · left; simp [h2]
      · right
        exact ⟨by simp [h1], h1 ▸ (ht x h2).2⟩
    · left; simp [h1]

/-- A function between zero and one which is zero away from the far tiles and one away from the near
tiles is a cut with pieces. -/
private theorem grid_cut_of (hκ : 10 ^ 6 ≤ κ) (hf : TileFrame κ h ρ b q rc) {ι : Type}
    (mid : ι → Finset (Site (b * m * q))) (c₀ : Site m) {k : ℕ}
    (χ : Site (b * m * q) → ℝ) {R : ℝ} (hR : R + h ≤ 3 * Real.sqrt κ)
    (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hU : ∀ x, χ x ≠ 0 → ∃ p, k ≤ torusDist (tileOf b q m p) c₀ ∧ sdist h x p ≤ R)
    (hV : ∀ x, χ x ≠ 1 → ∃ p, torusDist (tileOf b q m p) c₀ < k ∧ sdist h x p ≤ R)
    (hs : 8 * h ≤ ρ → ∀ x y, torusDist x y ≤ 1 → |χ x - χ y| ≤ 1000 * h / Real.sqrt κ)
    (hfl : 8 * h ≤ ρ → ∀ i, ∀ y ∈ mid i, ∀ x x', torusDist x x' ≤ 1 →
      sdist h x y ≤ ρ / 64 ∨ sdist h x' y ≤ ρ / 64 → χ x = χ x') :
    ∃ (χ : Site (b * m * q) → ℝ) (β₁ β₂ : Site m → Site (b * m * q) → ℝ),
      (∀ x, torusDist (tileOf b q m x) c₀ + 2 ≤ k → χ x = 0) ∧
      (∀ x, k + 1 ≤ torusDist (tileOf b q m x) c₀ → χ x = 1) ∧
      (∀ c, χ (centreSite b q m c) = if k ≤ torusDist c c₀ then 1 else 0) ∧
      (∀ x, (∑ c, β₁ c x) = χ x - χ (x + (1, 0)) ∧ (∑ c, β₂ c x) = χ x - χ (x + (0, 1))) ∧
      (∀ c, torusDist c c₀ ≠ k → β₁ c = 0 ∧ β₂ c = 0) ∧
      ∀ c, IsPiece h ρ (Real.sqrt κ) mid (centreSite b q m c) (β₁ c) (β₂ c) := by
  obtain ⟨hL, -, hh, -, -, -, -, -⟩ := grid_frame hκ hf
  obtain ⟨hH1, -, -⟩ := grid_pitch hf
  obtain ⟨β₁, a1, a2, a3⟩ := grid_assign hκ hf c₀ χ hR hU hV (1, 0) fun x => (grid_dist_e1 x).1
  obtain ⟨β₂, b1, b2, b3⟩ := grid_assign hκ hf c₀ χ hR hU hV (0, 1) fun x => (grid_dist_e1 x).2
  have hc : ∀ (c : Site m) p, sdist h (centreSite b q m c) p ≤ R → tileOf b q m p = c := by
    intro c p hp
    by_contra hne
    have h1 : ((b / 2 * q : ℕ) : ℝ) ≤ torusDist p (centreSite b q m c) := by
      exact_mod_cast grid_tile_out hf.even p hne
    have h2 := mul_le_mul_of_nonneg_left h1 hh.le
    rw [grid_sd_comm] at hp
    unfold sdist at hp
    linarith
  have hdiff : ∀ x y, |χ x - χ y| ≤ 1 := fun x y => by
    have h1 := h01 x
    have h2 := h01 y
    rw [abs_le]; constructor <;> linarith
  have hstep : ∀ (β : Site m → Site (b * m * q) → ℝ) (e : Site (b * m * q)) {B : ℝ}, 0 ≤ B →
      (∀ x, |χ x - χ (x + e)| ≤ B) → (∀ c x, β c x = 0 ∨ β c x = χ x - χ (x + e) ∧
        ∀ z, z = x ∨ z = x + e → 45 * Real.sqrt κ ≤ sdist h z (centreSite b q m c) ∧
          sdist h z (centreSite b q m c) ≤ 54 * Real.sqrt κ) → ∀ c x, |β c x| ≤ B := by
    intro β e B hB h1 h2 c x
    rcases h2 c x with h3 | h3
    · rw [h3, abs_zero]; exact hB
    · rw [h3.1]; exact h1 x
  have hB : 0 ≤ 1000 * h / Real.sqrt κ := by positivity
  refine ⟨χ, β₁, β₂, fun x hx => ?_, fun x hx => ?_, fun c => ?_, fun x => ⟨a1 x, b1 x⟩,
    fun c hc => ⟨a2 c hc, b2 c hc⟩, fun c => ⟨fun x => ⟨?_, ?_⟩, fun h8 x => ⟨?_, ?_⟩,
      fun x hx => ?_, fun x hx => ?_, fun h8 i y hy x hx => ?_, fun h8 i y hy x hx => ?_⟩⟩
  · by_contra h0
    obtain ⟨p, hp1, hp2⟩ := hU x h0
    have h1 := grid_near_tile hf (hp2.trans (by linarith : R ≤ 99 * Real.sqrt κ))
    have h2 := grid_dist_tri (tileOf b q m p) (tileOf b q m x) c₀
    rw [grid_dist_comm] at h1
    omega
  · by_contra h0
    obtain ⟨p, hp1, hp2⟩ := hV x h0
    have h1 := grid_near_tile hf (hp2.trans (by linarith : R ≤ 99 * Real.sqrt κ))
    have h2 := grid_dist_tri (tileOf b q m x) (tileOf b q m p) c₀
    omega
  · split_ifs with hk
    · by_contra h0
      obtain ⟨p, hp1, hp2⟩ := hV _ h0
      rw [hc c p hp2] at hp1
      omega
    · by_contra h0
      obtain ⟨p, hp1, hp2⟩ := hU _ h0
      rw [hc c p hp2] at hp1
      exact hk hp1
  · exact hstep β₁ _ zero_le_one (fun x => hdiff _ _) a3 c x
  · exact hstep β₂ _ zero_le_one (fun x => hdiff _ _) b3 c x
  · exact hstep β₁ _ hB (fun x => hs h8 _ _ (grid_dist_e1 x).1) a3 c x
  · exact hstep β₂ _ hB (fun x => hs h8 _ _ (grid_dist_e1 x).2) b3 c x
  · exact ((a3 c x).resolve_left hx).2
  · exact ((b3 c x).resolve_left hx).2
  · rcases a3 c x with h1 | h1
    · exact h1
    · rw [h1.1, hfl h8 i y hy _ _ (grid_dist_e1 x).1 hx, sub_self]
  · rcases b3 c x with h1 | h1
    · exact h1
    · rw [h1.1, hfl h8 i y hy _ _ (grid_dist_e1 x).2 hx, sub_self]

/-- The smooth function behind the cut: slope of order `h/√κ`, constant near the middle parts of the
cells, by one cutoff in each cell as in (49.4) [eq:P68]. -/
private theorem grid_smooth (hκ : 10 ^ 6 ≤ κ) (hf : TileFrame κ h ρ b q rc) (hρ : κ * h ≤ ρ)
    {ι : Type} [Finite ι] {cell mid : ι → Finset (Site (b * m * q))}
    (hG : IsGrid h ρ (Real.sqrt κ) rc (centreSite b q m) cell mid) (c₀ : Site m) {k : ℕ}
    (hk : 1 ≤ k) : ∃ χ : Site (b * m * q) → ℝ, (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, χ x ≠ 0 → ∃ p, k ≤ torusDist (tileOf b q m p) c₀ ∧
        sdist h x p ≤ Real.sqrt κ + 4 * ρ) ∧
      (∀ x, χ x ≠ 1 → ∃ p, torusDist (tileOf b q m p) c₀ < k ∧
        sdist h x p ≤ Real.sqrt κ + 4 * ρ) ∧
      (∀ x y, torusDist x y ≤ 1 → |χ x - χ y| ≤ 1000 * h / Real.sqrt κ) ∧
      ∀ i, ∀ y ∈ mid i, ∀ x x', torusDist x x' ≤ 1 →
        sdist h x y ≤ ρ / 64 ∨ sdist h x' y ≤ ρ / 64 → χ x = χ x' := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨hL, -, hh, -, hρ0, hρ1, -, -⟩ := grid_frame hκ hf
  have hhρ : 10 ^ 6 * h ≤ ρ := (mul_le_mul_of_nonneg_right hκ hh.le).trans hρ
  set L := Real.sqrt κ
  have hL0 : 0 < L := by linarith
  -- the distance from the near tiles
  have hVne : {x : Site (b * m * q) | torusDist (tileOf b q m x) c₀ < k}.Nonempty :=
    ⟨centreSite b q m c₀, by
      change torusDist (tileOf b q m (centreSite b q m c₀)) c₀ < k
      rw [grid_tile_ctr hf.even, grid_dist_self]; omega⟩
  obtain ⟨d, d1, d2, d3⟩ := grid_set_dist hh.le hVne
  have hd0 : ∀ x, 0 ≤ d x := fun x => by
    obtain ⟨p, -, hp⟩ := d1 x
    rw [hp]; exact mul_nonneg hh.le (Nat.cast_nonneg _)
  let ψ : Site (b * m * q) → ℝ := fun x => max 0 (min 1 (d x / L))
  have ψ1 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have ψ2 : ∀ x y, |ψ x - ψ y| ≤ sdist h x y / L := fun x y => by
    refine (grid_clamp _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hL0]
    gcongr; exact d3 x y
  have ψ3 : ∀ x, ψ x ≠ 0 → k ≤ torusDist (tileOf b q m x) c₀ := fun x hx => by
    by_contra hc
    refine hx ?_
    have h1 := d2 x x (not_le.1 hc)
    rw [grid_sd_self] at h1
    simp only [ψ]
    rw [le_antisymm h1 (hd0 x), zero_div, min_eq_right zero_le_one, max_self]
  have ψ4 : ∀ x, ψ x ≠ 1 → ∃ p, torusDist (tileOf b q m p) c₀ < k ∧ sdist h x p ≤ L := by
    intro x hx
    obtain ⟨p, hp1, hp2⟩ := d1 x
    refine ⟨p, hp1, ?_⟩
    by_contra hc
    refine hx ?_
    have h1 : 1 ≤ d x / L := by rw [le_div_iff₀ hL0, hp2]; linarith
    simp only [ψ]
    rw [min_eq_left h1, max_eq_right zero_le_one]
  -- the cutoffs in the cells
  have hne : ∀ i, (mid i).Nonempty := fun i => by
    obtain ⟨Q, hQ, A, m₁, m₂, rfl, h1, h2, h3, h4, -⟩ := hG.mid_box i
    exact ⟨A, hQ ((grid_box_mem h3 h4).2 (by simp only [sub_self, ZMod.val_zero]; omega))⟩
  have hD : ∀ i, ∃ d : Site (b * m * q) → ℝ, (∀ x, ∃ p ∈ mid i, d x = sdist h x p) ∧
      (∀ x, ∀ p ∈ mid i, d x ≤ sdist h x p) ∧ ∀ x y, |d x - d y| ≤ sdist h x y := fun i =>
    grid_set_dist (S := {x | x ∈ mid i}) hh.le (hne i)
  choose dM e1 e2 e3 using hD
  choose z hz using hne
  let θ : ι → Site (b * m * q) → ℝ := fun i x => max 0 (min 1 ((7 * ρ / 128 - dM i x) * (32 / ρ)))
  have θ1 : ∀ i x, 0 ≤ θ i x ∧ θ i x ≤ 1 := fun i x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have θ2 : ∀ i x y, torusDist x y ≤ 1 → |θ i x - θ i y| ≤ 32 * h / ρ := fun i x y hxy => by
    refine (grid_clamp _ _).trans ?_
    rw [← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < 32 / ρ),
      show 7 * ρ / 128 - dM i x - (7 * ρ / 128 - dM i y) = -(dM i x - dM i y) by ring, abs_neg]
    calc _ ≤ h * (32 / ρ) := by
          gcongr; exact (e3 i x y).trans (grid_sd_step hh.le hxy)
      _ = _ := by ring
  have θ3 : ∀ i x y, torusDist x y ≤ 1 → θ i x ≠ 0 → x ∈ cell i ∧ y ∈ cell i := by
    intro i x y hxy hx
    have h1 : dM i x < 7 * ρ / 128 := by
      by_contra hc
      refine hx ?_
      have : (7 * ρ / 128 - dM i x) * (32 / ρ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      simp only [θ]
      rw [min_eq_right (by linarith), max_eq_left this]
    obtain ⟨p, hp1, hp2⟩ := e1 i x
    have h2 := grid_sd_step hh.le hxy
    have h3 := grid_sd_tri hh.le p x y
    rw [hp2, grid_sd_comm] at h1
    constructor <;> by_contra hc <;> have := hG.margin i p hp1 _ hc <;> linarith
  have θ4 : ∀ i x, dM i x ≤ ρ / 64 + h → θ i x = 1 := by
    intro i x hx
    have : 1 ≤ (7 * ρ / 128 - dM i x) * (32 / ρ) := by
      rw [mul_div_assoc', le_div_iff₀ hρ0]; linarith
    simp only [θ]
    rw [min_eq_left this, max_eq_right zero_le_one]
  have hsum : ∀ i x, x ∈ cell i → ∑ j, θ j x * (ψ (z j) - ψ x) = θ i x * (ψ (z i) - ψ x) := by
    intro i x hx
    refine Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h
    by_contra hc
    have h1 := θ3 j x x (by rw [grid_dist_self]; exact Nat.zero_le _) (left_ne_zero_of_mul hc)
    exact Finset.disjoint_left.1 (hG.disj j i hj) h1.1 hx
  let χ : Site (b * m * q) → ℝ := fun x => ψ x + ∑ i, θ i x * (ψ (z i) - ψ x)
  -- the values at the two ends of a bond
  have hS : ∀ x y, torusDist x y ≤ 1 → ∃ (w : Site (b * m * q)) (t t' : ℝ),
      (0 ≤ t ∧ t ≤ 1) ∧ |t - t'| ≤ 32 * h / ρ ∧ sdist h x w ≤ 4 * ρ ∧
        sdist h w y ≤ 4 * ρ ∧ χ x = ψ x + t * (ψ w - ψ x) ∧ χ y = ψ y + t' * (ψ w - ψ y) := by
    intro x y hxy
    by_cases hi : ∃ i, θ i x ≠ 0 ∨ θ i y ≠ 0
    · obtain ⟨i, hi⟩ := hi
      have h1 : x ∈ cell i ∧ y ∈ cell i := by
        rcases hi with hi | hi
        · exact θ3 i x y hxy hi
        · exact (θ3 i y x (by rwa [grid_dist_comm]) hi).symm
      refine ⟨z i, θ i x, θ i y, θ1 i x, θ2 i x y hxy,
        grid_box_diam hh (hG.box i) h1.1 (hG.mid_sub i (hz i)),
        grid_box_diam hh (hG.box i) (hG.mid_sub i (hz i)) h1.2, ?_, ?_⟩
      · simp only [χ]; rw [hsum i x h1.1]
      · simp only [χ]; rw [hsum i y h1.2]
    · push Not at hi
      refine ⟨x, 0, 0, ⟨le_rfl, zero_le_one⟩, by rw [sub_self, abs_zero]; positivity,
        by rw [grid_sd_self]; linarith, (grid_sd_step hh.le hxy).trans (by linarith), ?_, ?_⟩
      · simp only [χ, (hi _).1, zero_mul, Finset.sum_const_zero]
      · simp only [χ, (hi _).2, zero_mul, Finset.sum_const_zero]
  have hself : ∀ x : Site (b * m * q), torusDist x x ≤ 1 := fun x => by
    rw [grid_dist_self]; exact Nat.zero_le _
  refine ⟨χ, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x y hxy => ?_,
    fun i y hy x x' hxx hx => ?_⟩
  · obtain ⟨w, t, -, ht, -, -, -, h1, -⟩ := hS x x (hself x)
    have h2 := ψ1 x
    have h3 := ψ1 w
    rw [h1]
    constructor <;> nlinarith
  · obtain ⟨w, t, -, ht, -, h4, -, h1, -⟩ := hS x x (hself x)
    by_cases h2 : ψ x = 0
    · refine ⟨w, ψ3 w fun h3 => hx ?_, by linarith⟩
      rw [h1, h2, h3]; ring
    · exact ⟨x, ψ3 x h2, by rw [grid_sd_self]; linarith⟩
  · obtain ⟨w, t, -, ht, -, h4, -, h1, -⟩ := hS x x (hself x)
    by_cases h2 : ψ x = 1
    · obtain ⟨p, hp1, hp2⟩ := ψ4 w fun h3 => hx (by rw [h1, h2, h3]; ring)
      exact ⟨p, hp1, by have := grid_sd_tri hh.le x w p; linarith⟩
    · obtain ⟨p, hp1, hp2⟩ := ψ4 x h2
      exact ⟨p, hp1, by linarith⟩
  · obtain ⟨w, t, t', ht, htt, -, h5, h1, h2⟩ := hS x y hxy
    have e : χ x - χ y = (1 - t) * (ψ x - ψ y) + (t - t') * (ψ w - ψ y) := by rw [h1, h2]; ring
    have h6 : |ψ x - ψ y| ≤ h / L := (ψ2 x y).trans (by gcongr; exact grid_sd_step hh.le hxy)
    have h7 : |ψ w - ψ y| ≤ 4 * ρ / L := (ψ2 w y).trans (by gcongr)
    calc |χ x - χ y| ≤ |1 - t| * |ψ x - ψ y| + |t - t'| * |ψ w - ψ y| := by
          rw [e, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * (h / L) + 32 * h / ρ * (4 * ρ / L) := by
          have : |1 - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
          gcongr
      _ = 129 * h / L := by field_simp; ring
      _ ≤ 1000 * h / L := by gcongr; norm_num
  · have h1 := grid_sd_step hh.le hxx
    have h1' : sdist h x' x ≤ h := by rwa [grid_sd_comm]
    have h2 : dM i x ≤ ρ / 64 + h ∧ dM i x' ≤ ρ / 64 + h := by
      have k1 := e2 i x y hy
      have k2 := e2 i x' y hy
      have k3 := grid_sd_tri hh.le x x' y
      have k4 := grid_sd_tri hh.le x' x y
      rcases hx with hx | hx <;> constructor <;> linarith
    have h3 : ∀ v, dM i v ≤ ρ / 64 + h → χ v = ψ (z i) := fun v hv => by
      have h4 := θ4 i v hv
      have h5 := (θ3 i v v (hself v) (by rw [h4]; exact one_ne_zero)).1
      simp only [χ]
      rw [hsum i v h5, h4]; ring
    rw [h3 x h2.1, h3 x' h2.2]

end Cut

/-- The cut between the tiles at distance at least `k` from the tile `c₀` and the others, §51.3
[sub:screen-3]: it is one at the far centres and zero at the near ones, constant on the tiles which
are not next to the boundary, and the changing bonds are divided among the tiles at distance
exactly `k`. -/
theorem exists_cut : ∃ κ₀ : ℝ, ∀ (κ h ρ : ℝ) (b q m rc : ℕ) [NeZero b] [NeZero q] [NeZero m],
    κ₀ ≤ κ → TileFrame κ h ρ b q rc → 5 ≤ m →
    ∀ (ι : Type) [Fintype ι] (cell mid : ι → Finset (Site (b * m * q))),
    IsGrid h ρ (Real.sqrt κ) rc (centreSite b q m) cell mid → ∀ (c₀ : Site m) (k : ℕ), 1 ≤ k →
    ∃ (χ : Site (b * m * q) → ℝ) (β₁ β₂ : Site m → Site (b * m * q) → ℝ),
      (∀ x, torusDist (tileOf b q m x) c₀ + 2 ≤ k → χ x = 0) ∧
      (∀ x, k + 1 ≤ torusDist (tileOf b q m x) c₀ → χ x = 1) ∧
      (∀ c, χ (centreSite b q m c) = if k ≤ torusDist c c₀ then 1 else 0) ∧
      (∀ x, (∑ c, β₁ c x) = χ x - χ (x + (1, 0)) ∧ (∑ c, β₂ c x) = χ x - χ (x + (0, 1))) ∧
      (∀ c, torusDist c c₀ ≠ k → β₁ c = 0 ∧ β₂ c = 0) ∧
      ∀ c, IsPiece h ρ (Real.sqrt κ) mid (centreSite b q m c) (β₁ c) (β₂ c) := by
  classical
  refine ⟨10 ^ 6, fun κ h ρ b q m rc _ _ _ hκ hf _ ι _ cell mid hG c₀ k hk => ?_⟩
  obtain ⟨hL, -, hh, hh1, hρ0, hρ1, -, h1 | ⟨-, h1⟩⟩ := grid_frame hκ hf
  · have h8 : ¬ 8 * h ≤ ρ := by rw [h1]; linarith
    refine grid_cut_of hκ hf mid c₀ (k := k) (R := 0)
      (fun x => if k ≤ torusDist (tileOf b q m x) c₀ then 1 else 0) (by linarith) (fun x => ?_)
      (fun x hx => ⟨x, ?_, (grid_sd_self h x).le⟩) (fun x hx => ⟨x, ?_, (grid_sd_self h x).le⟩)
      (fun h => absurd h h8) fun h => absurd h h8
    · split_ifs <;> norm_num
    · by_contra hc; exact hx (ite_eq_right hc)
    · by_contra hc; exact hx (ite_eq_left (not_lt.1 hc))
  · obtain ⟨χ, g1, g2, g3, g4, g5⟩ := grid_smooth hκ hf h1 hG c₀ hk
    exact grid_cut_of hκ hf mid c₀ χ (by linarith) g1 g2 g3 (fun _ => g4) fun _ => g5

/-! ### The number of cells -/

section Layout

variable {κ h ρ : ℝ} {b q m rc : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- The cells near a site, counted by their area. -/
private theorem grid_near_count (hκ : 10 ^ 6 ≤ κ) (hf : TileFrame κ h ρ b q rc) {ι : Type}
    [Fintype ι] {cell mid : ι → Finset (Site (b * m * q))}
    (hG : IsGrid h ρ (Real.sqrt κ) rc (centreSite b q m) cell mid) (o : Site (b * m * q)) :
    ((nearCells h (Real.sqrt κ) cell o).card : ℝ) * ρ ^ 2 ≤ 364816 * κ := by
  classical
  obtain ⟨hL, hL2, hh, hh1, hρ0, hρ1, -, -⟩ := grid_frame hκ hf
  set L := Real.sqrt κ
  set I := nearCells h L cell o with hI
  set r := ⌊(75 * L + 4 * ρ) / h⌋₊ with hr
  have hr1 : h * r ≤ 75 * L + 4 * ρ := by
    have := Nat.floor_le (show 0 ≤ (75 * L + 4 * ρ) / h by positivity)
    rw [le_div_iff₀ hh] at this; linarith
  have hball : ∀ x ∈ I.biUnion cell, torusDist x o ≤ r := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨-, y, hy, hyo⟩ := Finset.mem_filter.1 hi
    have h1 := grid_sd_tri hh.le x y o
    have h2 := grid_box_diam hh (hG.box i) hx hy
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hh]
    unfold sdist at h1 h2 hyo
    linarith
  have hcard := grid_ball_card o r _ hball
  rw [Finset.card_biUnion fun i _ j _ hij => hG.disj i j hij] at hcard
  have hcell : ∀ i, ρ ^ 2 / 16 ≤ h ^ 2 * (cell i).card := by
    intro i
    obtain ⟨A, m₁, m₂, e, -, -, h1, h2, h3, -, h4, -⟩ := hG.box i
    rw [e, grid_box_card A h1 h2]
    calc ρ ^ 2 / 16 = ρ / 4 * (ρ / 4) := by ring
      _ ≤ h * m₁ * (h * m₂) := by gcongr
      _ = _ := by push_cast; ring
  have h1 : (I.card : ℝ) * (ρ ^ 2 / 16) ≤ h ^ 2 * ∑ i ∈ I, ((cell i).card : ℝ) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun i _ => hcell i
  have h2 : ∑ i ∈ I, ((cell i).card : ℝ) ≤ (2 * r + 1) ^ 2 := by exact_mod_cast hcard
  have h3 : h ^ 2 * (2 * r + 1) ^ 2 ≤ (151 * L) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    linarith
  have h4 : h ^ 2 * ∑ i ∈ I, ((cell i).card : ℝ) ≤ h ^ 2 * (2 * r + 1) ^ 2 := by gcongr
  have h5 : (151 * L) ^ 2 = 22801 * κ := by rw [← hL2]; ring
  linarith

/-- The count at the scale `κ^{-20}`. -/
private theorem grid_fine_count (hκ : 10 ^ 6 ≤ κ) {n : ℝ}
    (hn : n * (κ ^ (-20 : ℝ)) ^ 2 ≤ 364816 * κ) : n ≤ κ ^ (42 : ℝ) := by
  have h0 : 0 < κ := by linarith [show (0 : ℝ) < 10 ^ 6 by norm_num]
  have e : κ ^ (42 : ℝ) * (κ ^ (-20 : ℝ)) ^ 2 = κ * κ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_add h0, ← sq,
      ← Real.rpow_natCast κ 2]
    norm_num
  refine le_of_mul_le_mul_right (a := (κ ^ (-20 : ℝ)) ^ 2) ?_ (by positivity)
  rw [e]
  refine hn.trans ?_
  gcongr
  exact le_trans (by norm_num) hκ

/-! ### The cells of the core -/

private theorem grid_cyc_vma {N : ℕ} [NeZero N] (x y : ZMod N) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, show y - x = -(x - y) by ring, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The coordinate of least absolute value of a small number. -/
private theorem grid_vma {N : ℕ} [NeZero N] {α : ℤ} (h : 2 * |α| < N) :
    ((α : ℤ) : ZMod N).valMinAbs = α := by
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩ <;> have := abs_le.1 (le_refl |α|) <;> omega

private theorem grid_cyc_int {N : ℕ} [NeZero N] {α : ℤ} (h : 2 * |α| < N) :
    (cyclicDist ((α : ℤ) : ZMod N) 0 : ℤ) = |α| := by
  rw [grid_cyc_vma, sub_zero, grid_vma h, Int.natCast_natAbs]

/-- The numbers of a tile: the radius of the core is less than half a pitch, and the torus is
larger than the core. -/
private theorem grid_room (hκ : 10 ^ 6 ≤ κ) (hf : TileFrame κ h ρ b q rc) :
    rc < b / 2 * q ∧ b * q = 2 * (b / 2 * q) ∧ b * q ≤ b * m * q := by
  obtain ⟨hL, -, hh, hh1, -, -, -, -⟩ := grid_frame hκ hf
  obtain ⟨hH1, -, -⟩ := grid_pitch hf
  refine ⟨?_, (grid_half hf.even).1, ?_⟩
  · have : h * rc < h * (b / 2 * q : ℕ) := by linarith [hf.core.2]
    exact_mod_cast lt_of_mul_lt_mul_left this hh.le
  · rw [grid_side (b := b) (m := m)]; exact Nat.le_mul_of_pos_left _ (NeZero.pos m)

omit [NeZero m] in
/-- The position of a site of the core of a tile relative to the centre. -/
private theorem grid_pos (c : Site m) {i : Fin (b * q) × Fin (b * q)}
    (hi : i ∈ tileSquare b q rc) :
    |(i.1 : ℤ) - (b / 2 * q : ℕ)| ≤ rc ∧ |(i.2 : ℤ) - (b / 2 * q : ℕ)| ≤ rc ∧
      siteOf b q m c i - centreSite b q m c =
        ((((i.1 : ℤ) - (b / 2 * q : ℕ) : ℤ) : ZMod (b * m * q)),
          (((i.2 : ℤ) - (b / 2 * q : ℕ) : ℤ) : ZMod (b * m * q))) := by
  have hlt : b / 2 * q < b * q :=
    Nat.mul_lt_mul_of_pos_right (Nat.div_lt_self (NeZero.pos b) one_lt_two) (NeZero.pos q)
  have hv : (Fin.ofNat (b * q) (b / 2 * q)).val = b / 2 * q := by
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt hlt]
  obtain ⟨h1, h2⟩ := hi
  simp only [tileCtr, hv] at h1 h2
  refine ⟨h1, h2, Prod.ext ?_ ?_⟩ <;> simp only [siteOf, centreSite, Prod.fst_sub, Prod.snd_sub] <;>
    generalize b / 2 = H <;> push_cast <;> ring

/-- Every offset of size at most the radius occurs in the core. -/
private theorem grid_offset (hT : b * q = 2 * (b / 2 * q)) (hrc : rc < b / 2 * q) {α β : ℤ}
    (hα : |α| ≤ rc) (hβ : |β| ≤ rc) : ∃ i ∈ tileSquare b q rc,
      (i.1 : ℤ) = (b / 2 * q : ℕ) + α ∧ (i.2 : ℤ) = (b / 2 * q : ℕ) + β := by
  have hv : (Fin.ofNat (b * q) (b / 2 * q)).val = b / 2 * q := by
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1 := abs_le.1 hα
  have h2 := abs_le.1 hβ
  have e1 : (((b / 2 * q : ℕ) + α).toNat : ℤ) = (b / 2 * q : ℕ) + α :=
    Int.toNat_of_nonneg (by omega)
  have e2 : (((b / 2 * q : ℕ) + β).toNat : ℤ) = (b / 2 * q : ℕ) + β :=
    Int.toNat_of_nonneg (by omega)
  refine ⟨(⟨((b / 2 * q : ℕ) + α).toNat, by omega⟩, ⟨((b / 2 * q : ℕ) + β).toNat, by omega⟩),
    ⟨?_, ?_⟩, e1, e2⟩
  · simp only [tileCtr, hv, e1, add_sub_cancel_left]; exact hα
  · simp only [tileCtr, hv, e2, add_sub_cancel_left]; exact hβ

/-- A site near `0` in coordinates. -/
private theorem grid_near_zero {N : ℕ} [NeZero N] {x : Site N} (hx : torusDist x 0 ≤ rc) :
    ∃ α β : ℤ, |α| ≤ rc ∧ |β| ≤ rc ∧ x = ((α : ZMod N), (β : ZMod N)) := by
  unfold torusDist at hx
  rw [grid_cyc_vma, grid_cyc_vma, max_le_iff, Prod.fst_zero, Prod.snd_zero, sub_zero,
    sub_zero] at hx
  refine ⟨x.1.valMinAbs, x.2.valMinAbs, by rw [Int.abs_eq_natAbs]; exact_mod_cast hx.1,
    by rw [Int.abs_eq_natAbs]; exact_mod_cast hx.2, Prod.ext ?_ ?_⟩ <;> simp

private theorem grid_dist_int {N : ℕ} [NeZero N] {α β : ℤ} (hN : 2 * rc < N) (hα : |α| ≤ rc)
    (hβ : |β| ≤ rc) : torusDist (((α : ZMod N), (β : ZMod N)) : Site N) 0 ≤ rc := by
  have h1 := grid_cyc_int (N := N) (α := α) (by omega)
  have h2 := grid_cyc_int (N := N) (α := β) (by omega)
  refine max_le ?_ ?_
  · change cyclicDist ((α : ℤ) : ZMod N) 0 ≤ rc
    omega
  · change cyclicDist ((β : ℤ) : ZMod N) 0 ≤ rc
    omega

/-- The core with single sites as cells. -/
private theorem grid_core_literal {Cn : ℝ} (hκ : 10 ^ 6 ≤ κ) (hf : TileFrame κ h ρ b q rc)
    {J : Type} [Fintype J] {pos : J → Fin (b * q) × Fin (b * q)} (hinj : Function.Injective pos)
    (hnet : ρ = h ∧ κ ^ (-Cn) ≤ h ∧ Set.range pos = tileSquare b q rc) (c : Site m) :
    ∃ K : J → Finset (Site (b * m * q)), (∀ j, IsBox h ρ 4 (K j)) ∧
      (∀ i j, i ≠ j → Disjoint (K i) (K j)) ∧
      (∀ j, siteOf b q m c (pos j) - centreSite b q m c ∈ K j ∧
        ∀ y ∉ K j, ρ / 16 ≤ sdist h (siteOf b q m c (pos j) - centreSite b q m c) y) ∧
      (∃ j, 0 ∈ K j ∧ ∀ y ∉ K j, ρ / 16 ≤ sdist h 0 y) ∧
      (∀ j, ∀ x ∈ K j, torusDist x 0 ≤ rc) ∧ (∀ x, torusDist x 0 ≤ rc → ∃ j, x ∈ K j) ∧
      ((ρ = κ ^ (-20 : ℝ) ∧ h ≤ κ ^ (-21 : ℝ) ∧
          ∀ j, ρ / 16 ≤ sdist h (siteOf b q m c (pos j) - centreSite b q m c) 0) ∨
        (ρ = h ∧ κ ^ (-Cn) ≤ h ∧
          (∀ j, K j = {siteOf b q m c (pos j) - centreSite b q m c}) ∧
          (2 * rc + 1) ^ 2 ≤ Fintype.card J)) := by
  obtain ⟨h1, h2, h3⟩ := hnet
  obtain ⟨-, -, hh, -, -, -, -, -⟩ := grid_frame hκ hf
  obtain ⟨g1, g2, g3⟩ := grid_room (m := m) hκ hf
  have hmem : ∀ j, pos j ∈ tileSquare b q rc := fun j => h3 ▸ Set.mem_range_self j
  have hP := fun j => grid_pos c (hmem j)
  have hex : ∀ α β : ℤ, |α| ≤ rc → |β| ≤ rc → ∃ j, ((pos j).1 : ℤ) = (b / 2 * q : ℕ) + α ∧
      ((pos j).2 : ℤ) = (b / 2 * q : ℕ) + β := fun α β hα hβ => by
    obtain ⟨i, hi, e1, e2⟩ := grid_offset (b := b) (q := q) g2 g1 hα hβ
    rw [← h3] at hi
    obtain ⟨j, rfl⟩ := hi
    exact ⟨j, e1, e2⟩
  have hsite : ∀ α β : ℤ, |α| ≤ rc → |β| ≤ rc → ∃ j,
      siteOf b q m c (pos j) - centreSite b q m c = ((α : ZMod _), (β : ZMod _)) :=
    fun α β hα hβ => by
      obtain ⟨j, e1, e2⟩ := hex α β hα hβ
      exact ⟨j, by rw [(hP j).2.2, e1, e2, add_sub_cancel_left, add_sub_cancel_left]⟩
  have hsingle : ∀ x y : Site (b * m * q), y ∉ ({x} : Finset (Site (b * m * q))) →
      ρ / 16 ≤ sdist h x y := fun x y hy => by
    rw [h1]; exact grid_single_margin hh fun e => hy (Finset.mem_singleton.2 e)
  refine ⟨fun j => {siteOf b q m c (pos j) - centreSite b q m c},
    fun j => by rw [h1]; exact grid_box_single _ hh (by norm_num), fun i j hij => ?_,
    fun j => ⟨Finset.mem_singleton_self _, hsingle _⟩, ?_, fun j x hx => ?_, fun x hx => ?_,
    Or.inr ⟨h1, h2, fun j => rfl, ?_⟩⟩
  · refine Finset.disjoint_singleton.2 fun e => hij (hinj ?_)
    obtain ⟨a1, a2, a3⟩ := hP i
    obtain ⟨b1, b2, b3⟩ := hP j
    rw [a3, b3, Prod.mk.injEq] at e
    have e1 := congrArg ZMod.valMinAbs e.1
    have e2 := congrArg ZMod.valMinAbs e.2
    rw [grid_vma (by omega), grid_vma (by omega)] at e1 e2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · obtain ⟨j, hj⟩ := hsite 0 0 (by simp) (by simp)
    have h0 : siteOf b q m c (pos j) - centreSite b q m c = 0 := by rw [hj]; simp
    exact ⟨j, Finset.mem_singleton.2 h0.symm, fun y hy => by
      have h4 := hsingle _ _ hy
      rwa [h0] at h4⟩
  · rw [Finset.mem_singleton.1 hx, (hP j).2.2]
    exact grid_dist_int (by omega) (hP j).1 (hP j).2.1
  · obtain ⟨α, β, hα, hβ, rfl⟩ := grid_near_zero hx
    obtain ⟨j, hj⟩ := hsite α β hα hβ
    exact ⟨j, Finset.mem_singleton.2 hj.symm⟩
  · have hex' : ∀ i : Fin (2 * rc + 1) × Fin (2 * rc + 1), ∃ j,
        ((pos j).1 : ℤ) = (b / 2 * q : ℕ) + ((i.1 : ℤ) - rc) ∧
          ((pos j).2 : ℤ) = (b / 2 * q : ℕ) + ((i.2 : ℤ) - rc) := fun i =>
      hex _ _ (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩)
    choose f hf using hex'
    have hfi : Function.Injective f := fun i j hij => by
      have e1 := hf i
      have e2 := hf j
      rw [hij] at e1
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have := Fintype.card_le_of_injective f hfi
    rwa [Fintype.card_prod, Fintype.card_fin, ← sq] at this

/-- The coordinates of least absolute value along an arc which does not pass half the cycle. -/
private theorem grid_vma_arc {n : ℕ} [NeZero n] {a w : ZMod n} {k : ℕ}
    (hk : 2 * (a.valMinAbs + k) ≤ n + 1) (hw : (w - a).val < k) :
    w.valMinAbs = a.valMinAbs + (w - a).val := by
  have h1 := a.valMinAbs_mem_Ioc.1
  refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, ?_, ?_⟩
  · push_cast [ZMod.natCast_zmod_val, ZMod.coe_valMinAbs]; ring
  · omega
  · omega

/-- The same arc on a larger cycle. -/
private theorem grid_vma_val {n N : ℕ} [NeZero n] [NeZero N] {a w : ZMod n} {k : ℕ}
    (hk : 2 * (a.valMinAbs + k) ≤ n + 1) (hkN : k ≤ N) (hw : (w - a).val < k) :
    ((w.valMinAbs : ZMod N) - (a.valMinAbs : ZMod N)).val = (w - a).val := by
  rw [grid_vma_arc hk hw]
  push_cast
  rw [add_sub_cancel_left, ZMod.val_cast_of_lt (by omega)]

/-- The first sites outside an arc. -/
private theorem grid_arc_ends {n : ℕ} [NeZero n] {a u : ZMod n} {k : ℕ} (hk : k < n)
    (hu : (u - a).val < k) : (k ≤ (a - 1 - a).val ∧ cyclicDist u (a - 1) ≤ (u - a).val + 1) ∧
      k ≤ (a + (k : ZMod n) - a).val ∧ cyclicDist u (a + (k : ZMod n)) ≤ k - (u - a).val := by
  have e1 : (a - 1 - a).val = n - 1 := by
    have : a - 1 - a = ((n - 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this, ZMod.val_cast_of_lt (by omega)]
  have e2 : (a + (k : ZMod n) - a).val = k := by
    rw [add_sub_cancel_left, ZMod.val_cast_of_lt hk]
  have h1 := grid_cyc a u (a - 1)
  have h2 := grid_cyc a u (a + (k : ZMod n))
  rw [e1] at h1 ⊢
  rw [e2] at h2 ⊢
  omega

/-- The core with the cells of the net. -/
private theorem grid_core_fine {Cn : ℝ} (hκ : 10 ^ 6 ≤ κ) (hf : TileFrame κ h ρ b q rc)
    {J : Type} [Fintype J] {pos : J → Fin (b * q) × Fin (b * q)} (hinj : Function.Injective pos)
    (hcore : ∀ j, pos j ∈ tileSquare b q rc)
    (hnet : ρ = κ ^ (-20 : ℝ) ∧ h ≤ κ ^ (-21 : ℝ) ∧ tileCtr b q ∉ Set.range pos ∧
      ∃ (M d : ℝ) (n : ℕ) (_ : NeZero n) (site : Site n → Fin (b * q) × Fin (b * q)),
        n = 2 * rc + 1 ∧ packH M d = h ∧
        (∀ z, (((site z).1 : ℕ) : ℤ) = (b / 2 * q : ℕ) + (cen z).1 ∧
          (((site z).2 : ℕ) : ℤ) = (b / 2 * q : ℕ) + (cen z).2) ∧
        IsCellNet M d ρ {z | site z ∈ Set.range pos}) (c : Site m) :
    ∃ K : J → Finset (Site (b * m * q)), (∀ j, IsBox h ρ 4 (K j)) ∧
      (∀ i j, i ≠ j → Disjoint (K i) (K j)) ∧
      (∀ j, siteOf b q m c (pos j) - centreSite b q m c ∈ K j ∧
        ∀ y ∉ K j, ρ / 16 ≤ sdist h (siteOf b q m c (pos j) - centreSite b q m c) y) ∧
      (∃ j, 0 ∈ K j ∧ ∀ y ∉ K j, ρ / 16 ≤ sdist h 0 y) ∧
      (∀ j, ∀ x ∈ K j, torusDist x 0 ≤ rc) ∧ (∀ x, torusDist x 0 ≤ rc → ∃ j, x ∈ K j) ∧
      ((ρ = κ ^ (-20 : ℝ) ∧ h ≤ κ ^ (-21 : ℝ) ∧
          ∀ j, ρ / 16 ≤ sdist h (siteOf b q m c (pos j) - centreSite b q m c) 0) ∨
        (ρ = h ∧ κ ^ (-Cn) ≤ h ∧
          (∀ j, K j = {siteOf b q m c (pos j) - centreSite b q m c}) ∧
          (2 * rc + 1) ^ 2 ≤ Fintype.card J)) := by
  obtain ⟨h1, h2, -, M, d, n, _, site, hn, hpack, hsite, -, hzero, B, a, m₁, m₂, -, hcov, hdisj, -,
    hsize, huniq, hmargin, hwrap⟩ := hnet
  rw [hpack] at hzero hsize hmargin
  obtain ⟨hL, -, hh, -, hρ0, hρ1, -, -⟩ := grid_frame hκ hf
  obtain ⟨g1, g2, g3⟩ := grid_room (m := m) hκ hf
  have hnN : n ≤ b * m * q := by omega
  -- the sides are shorter than the core
  have hlt : ∀ k : ℕ, h * k ≤ 2 * ρ → k < n := fun k hk => by
    have h3 : h * k < h * n := by
      rw [hn]; push_cast
      nlinarith [hf.core.1]
    exact_mod_cast lt_of_mul_lt_mul_left h3 hh.le
  have hpos : ∀ k : ℕ, ρ / 4 ≤ h * k → 1 ≤ k := fun k hk => by
    refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
    rw [h0, Nat.cast_zero, mul_zero] at hk; linarith
  have hcen : ∀ z : Site n, |(cen z).1| ≤ rc ∧ |(cen z).2| ≤ rc := fun z => by
    have e1 := z.1.natAbs_valMinAbs_le
    have e2 := z.2.natAbs_valMinAbs_le
    unfold cen
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    omega
  -- the core square in the torus
  let φ : Site n → Site (b * m * q) := fun z => (((cen z).1 : ZMod _), ((cen z).2 : ZMod _))
  have φinj : Function.Injective φ := fun z w hzw => by
    have e := Prod.mk.injEq _ _ _ _ ▸ hzw
    have e1 := congrArg ZMod.valMinAbs e.1
    have e2 := congrArg ZMod.valMinAbs e.2
    have a1 := hcen z
    have a2 := hcen w
    rw [grid_vma (by omega), grid_vma (by omega)] at e1 e2
    exact Prod.ext (ZMod.injective_valMinAbs e1) (ZMod.injective_valMinAbs e2)
  have φ0 : φ 0 = 0 := by simp [φ, cen]
  -- the site of each pin
  have hz : ∀ i ∈ tileSquare b q rc, ∃ z, site z = i ∧
      siteOf b q m c i - centreSite b q m c = φ z := by
    intro i hi
    obtain ⟨a1, a2, a3⟩ := grid_pos c hi
    let z : Site n := ((((i.1 : ℤ) - (b / 2 * q : ℕ) : ℤ) : ZMod n),
      (((i.2 : ℤ) - (b / 2 * q : ℕ) : ℤ) : ZMod n))
    have e1 : (cen z).1 = (i.1 : ℤ) - (b / 2 * q : ℕ) := grid_vma (by omega)
    have e2 : (cen z).2 = (i.2 : ℤ) - (b / 2 * q : ℕ) := grid_vma (by omega)
    obtain ⟨s1, s2⟩ := hsite z
    refine ⟨z, Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)), ?_⟩
    rw [a3]; simp only [φ, e1, e2]
  choose z hz1 hz2 using fun j => hz (pos j) (hcore j)
  have hzinj : ∀ w w' : Site n, site w = site w' → w = w' := fun w w' hw => by
    have s1 := hsite w
    have s2 := hsite w'
    rw [hw] at s1
    exact Prod.ext (ZMod.injective_valMinAbs (by unfold cen at s1 s2; omega))
      (ZMod.injective_valMinAbs (by unfold cen at s1 s2; omega))
  choose i hi using fun j => hcov (z j)
  have hmem : ∀ (l : Fin B) (y : Site n), y ∈ latBox (a l) (m₁ l) (m₂ l) ↔
      (y.1 - (a l).1).val < m₁ l ∧ (y.2 - (a l).2).val < m₂ l := fun l y =>
    grid_box_mem (hsize l).1 (hsize l).2.1
  have hmem' : ∀ (l : Fin B) (y : Site (b * m * q)), y ∈ latBox (φ (a l)) (m₁ l) (m₂ l) ↔
      (y.1 - (φ (a l)).1).val < m₁ l ∧ (y.2 - (φ (a l)).2).val < m₂ l := fun l y =>
    grid_box_mem ((hsize l).1.trans hnN) ((hsize l).2.1.trans hnN)
  -- every rectangle belongs to a pin
  have hsurj : ∀ l, ∃ j, i j = l := fun l => by
    obtain ⟨p, ⟨hp1, j, hj⟩, -⟩ := huniq l
    refine ⟨j, ?_⟩
    have hp : z j = p := hzinj _ _ ((hz1 j).trans hj)
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj _ _ hne) (hi j) (hp ▸ hp1)
  have hval : ∀ l w, w ∈ latBox (a l) (m₁ l) (m₂ l) →
      ((φ w).1 - (φ (a l)).1).val = (w.1 - (a l).1).val ∧
        ((φ w).2 - (φ (a l)).2).val = (w.2 - (a l).2).val := fun l w hw => by
    rw [hmem] at hw
    exact ⟨grid_vma_val (hwrap l).1 ((hsize l).1.trans hnN) hw.1,
      grid_vma_val (hwrap l).2 ((hsize l).2.1.trans hnN) hw.2⟩
  have hin : ∀ l w, w ∈ latBox (a l) (m₁ l) (m₂ l) → φ w ∈ latBox (φ (a l)) (m₁ l) (m₂ l) :=
    fun l w hw => by
      rw [hmem', (hval l w hw).1, (hval l w hw).2]; exact (hmem l w).1 hw
  have hout : ∀ l y, y ∈ latBox (φ (a l)) (m₁ l) (m₂ l) →
      ∃ w ∈ latBox (a l) (m₁ l) (m₂ l), y = φ w := by
    intro l y hy
    rw [hmem'] at hy
    have key : ∀ (α : ZMod n) (u : ZMod (b * m * q)) (k : ℕ), k ≤ n →
        2 * (α.valMinAbs + k) ≤ n + 1 → (u - (α.valMinAbs : ZMod _)).val < k →
        ∃ w : ZMod n, (w - α).val < k ∧ u = (w.valMinAbs : ZMod _) := by
      intro α u k hk h3 h4
      set t := (u - (α.valMinAbs : ZMod (b * m * q))).val with ht
      have e1 : (α + (t : ZMod n) - α).val = t := by
        rw [add_sub_cancel_left, ZMod.val_cast_of_lt (by omega)]
      refine ⟨α + (t : ZMod n), by rwa [e1], ?_⟩
      rw [grid_vma_arc h3 (by rwa [e1]), e1]
      push_cast
      rw [ht, ZMod.natCast_zmod_val]; ring
    obtain ⟨w₁, k1, k2⟩ := key _ _ _ (hsize l).1 (hwrap l).1 hy.1
    obtain ⟨w₂, k3, k4⟩ := key _ _ _ (hsize l).2.1 (hwrap l).2 hy.2
    exact ⟨(w₁, w₂), (hmem l _).2 ⟨k1, k3⟩, Prod.ext k2 k4⟩
  -- the margins
  have hmar : ∀ l p, p ∈ latBox (a l) (m₁ l) (m₂ l) →
      (p ∈ {z | site z ∈ Set.range pos} ∨ p = 0) →
      ∀ y ∉ latBox (φ (a l)) (m₁ l) (m₂ l), ρ / 16 ≤ sdist h (φ p) y := by
    intro l p hp hpq y hy
    have hm := hmargin l p hp hpq
    obtain ⟨v1, v2⟩ := hval l p hp
    have hp' := (hmem l p).1 hp
    obtain ⟨-, -, -, s1, -, s2⟩ := hsize l
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := grid_arc_ends (hlt _ s1) hp'.1
    obtain ⟨⟨c5, c6⟩, c7, c8⟩ := grid_arc_ends (hlt _ s2) hp'.2
    have hd1 : ∀ u, torusDist p (u, p.2) = cyclicDist p.1 u := fun u => by
      simp [torusDist, cyclicDist]
    have hd2 : ∀ u, torusDist p (p.1, u) = cyclicDist p.2 u := fun u => by
      simp [torusDist, cyclicDist]
    have b1 := hm ((a l).1 - 1, p.2) fun h => absurd ((hmem l _).1 h).1 (not_lt.2 c1)
    have b2 := hm ((a l).1 + (m₁ l : ZMod n), p.2) fun h =>
      absurd ((hmem l _).1 h).1 (not_lt.2 c3)
    have b3 := hm (p.1, (a l).2 - 1) fun h => absurd ((hmem l _).1 h).2 (not_lt.2 c5)
    have b4 := hm (p.1, (a l).2 + (m₂ l : ZMod n)) fun h =>
      absurd ((hmem l _).1 h).2 (not_lt.2 c7)
    rw [hd1] at b1 b2
    rw [hd2] at b3 b4
    have hfin : ∀ t : ℕ, ρ / 16 ≤ h * t → t ≤ torusDist (φ p) y → ρ / 16 ≤ sdist h (φ p) y :=
      fun t h3 h4 => h3.trans (by unfold sdist; gcongr)
    rw [hmem', not_and_or, not_lt, not_lt] at hy
    rcases hy with hy | hy
    · have h3 := grid_arc _ _ _ (v1 ▸ hp'.1) hy
      rw [v1] at h3
      have h4 : cyclicDist (φ p).1 y.1 ≤ torusDist (φ p) y := le_max_left _ _
      rcases min_le_iff.1 h3 with h5 | h5
      · exact hfin _ b1 (by omega)
      · exact hfin _ b2 (by omega)
    · have h3 := grid_arc _ _ _ (v2 ▸ hp'.2) hy
      rw [v2] at h3
      have h4 : cyclicDist (φ p).2 y.2 ≤ torusDist (φ p) y := le_max_right _ _
      rcases min_le_iff.1 h3 with h5 | h5
      · exact hfin _ b3 (by omega)
      · exact hfin _ b4 (by omega)
  have hdist : ∀ w : Site n, torusDist (φ w) 0 ≤ rc := fun w =>
    grid_dist_int (by omega) (hcen w).1 (hcen w).2
  refine ⟨fun j => latBox (φ (a (i j))) (m₁ (i j)) (m₂ (i j)), fun j => ?_, fun j j' hjj => ?_,
    fun j => ?_, ?_, fun j x hx => ?_, fun x hx => ?_, Or.inl ⟨h1, h2, fun j => ?_⟩⟩
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsize (i j)
    exact ⟨_, _, _, rfl, hpos _ s3, hpos _ s5, s1.trans hnN, s2.trans hnN, s3, by linarith, s5,
      by linarith⟩
  · refine Finset.disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨w, hw, rfl⟩ := hout _ _ hy
    obtain ⟨w', hw', e⟩ := hout _ _ hy'
    rw [← φinj e] at hw'
    have e1 : i j = i j' := by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj _ _ hne) hw hw'
    obtain ⟨p, -, hp⟩ := huniq (i j)
    have e2 := hp (z j) ⟨hi j, j, (hz1 j).symm⟩
    have e3 := hp (z j') ⟨e1 ▸ hi j', j', (hz1 j').symm⟩
    exact hjj (hinj (by rw [← hz1 j, ← hz1 j', e2, e3]))
  · rw [hz2 j]
    exact ⟨hin _ _ (hi j), hmar _ _ (hi j) (Or.inl ⟨j, (hz1 j).symm⟩)⟩
  · obtain ⟨l, hl⟩ := hcov 0
    obtain ⟨j, rfl⟩ := hsurj l
    have h3 := hin _ _ hl
    have h4 := hmar _ _ hl (Or.inr rfl)
    rw [φ0] at h3 h4
    exact ⟨j, h3, h4⟩
  · obtain ⟨w, -, rfl⟩ := hout _ _ hx
    exact hdist w
  · obtain ⟨α, β, hα, hβ, rfl⟩ := grid_near_zero hx
    let w : Site n := ((α : ZMod n), (β : ZMod n))
    have e1 : (cen w).1 = α := grid_vma (by omega)
    have e2 : (cen w).2 = β := grid_vma (by omega)
    obtain ⟨l, hl⟩ := hcov w
    obtain ⟨j, rfl⟩ := hsurj l
    refine ⟨j, ?_⟩
    have h3 := hin _ _ hl
    simp only [φ, e1, e2] at h3
    exact h3
  · rw [hz2 j]
    refine (hzero (z j) ⟨j, (hz1 j).symm⟩).trans ?_
    unfold sdist
    gcongr
    have k1 := hcen (z j)
    have k2 := grid_cyc_int (N := b * m * q) (α := (cen (z j)).1) (by omega)
    have k3 := grid_cyc_int (N := b * m * q) (α := (cen (z j)).2) (by omega)
    have k4 := grid_cyc_vma (z j).1 0
    have k5 := grid_cyc_vma (z j).2 0
    rw [sub_zero] at k4 k5
    rw [Int.abs_eq_natAbs] at k2 k3
    refine max_le_max ?_ ?_
    · change cyclicDist (z j).1 0 ≤ cyclicDist (((cen (z j)).1 : ℤ) : ZMod (b * m * q)) 0
      simp only [cen] at k2 ⊢; omega
    · change cyclicDist (z j).2 0 ≤ cyclicDist (((cen (z j)).2 : ℤ) : ZMod (b * m * q)) 0
      simp only [cen] at k3 ⊢; omega

end Layout

/-- The cells and pins of the square of radius `75 √κ` about the centre of the tile `c`, moved to
`0`: the pins of the tile with their cells, and any choice of one site in the middle part of each
cell of ring and gap. At the scale of the mesh the cells are single sites. -/
theorem tile_layout : ∀ Cn : ℝ, 7 ≤ Cn → ∃ κ₀ : ℝ, ∀ (κ h ρ : ℝ) (b q m rc : ℕ) [NeZero b]
    [NeZero q] [NeZero m], κ₀ ≤ κ → TileFrame κ h ρ b q rc → 5 ≤ m →
    ∀ (J : Type) [Fintype J] (pos : J → Fin (b * q) × Fin (b * q)), Function.Injective pos →
    (∀ j, pos j ∈ tileSquare b q rc) → (Fintype.card J : ℝ) ≤ κ ^ Cn →
    IsCoreNet κ Cn h ρ rc pos →
    ∀ (ι : Type) [Fintype ι] (cell mid : ι → Finset (Site (b * m * q))),
    IsGrid h ρ (Real.sqrt κ) rc (centreSite b q m) cell mid →
    (ρ = h → ∀ i, ∃ x, cell i = {x}) → ∀ c : Site m,
    let o := centreSite b q m c
    let I := nearCells h (Real.sqrt κ) cell o
    ∃ core : J → Finset (Site (b * m * q)), ∀ pos₂ : I → Site (b * m * q),
      (∀ i : I, pos₂ i ∈ mid i) →
      IsLayout κ (max Cn 42 + 1) h ρ
        (Sum.elim (fun j => moveSet o (core j)) fun i : I => moveSet o (cell i))
        (Sum.elim (fun j => siteOf b q m c (pos j) - o) fun i : I => pos₂ i - o) := by
  intro Cn _
  refine ⟨10 ^ 6, ?_⟩
  intro κ h ρ b q m rc _ _ _ hκ hf hm J _ pos hinj hcore hcardJ hnet ι _ cell mid hG hone c o I
  obtain ⟨hL, hL2, hh, hh1, hρ0, hρ1, hhρ, -⟩ := grid_frame hκ hf
  have hκ0 : 0 < κ := by linarith [show (0 : ℝ) < 10 ^ 6 by norm_num]
  have hκ1 : 1 ≤ κ := le_trans (by norm_num) hκ
  have hκ6 : (1000000 : ℝ) ≤ κ := le_trans (by norm_num) hκ
  obtain ⟨K, k1, k2, k3, ⟨j₀, k4⟩, k5, k6, k7⟩ : ∃ K : J → Finset (Site (b * m * q)), _ :=
    hnet.elim (fun h => grid_core_literal hκ hf hinj h c)
      fun h => grid_core_fine (Cn := Cn) hκ hf hinj hcore h c
  have hback : ∀ j, moveSet o (moveSet (-o) (K j)) = K j := fun j => by
    ext y; rw [grid_mem_move, grid_mem_move, add_neg_cancel_right]
  refine ⟨fun j => moveSet (-o) (K j), fun pos₂ h₂ => ?_⟩
  simp only [hback]
  set L := Real.sqrt κ with hLdef
  obtain ⟨hc1, hc2⟩ := hf.core
  have hsd : ∀ x, sdist h (x - o) 0 = sdist h x o := fun x => by
    unfold sdist; rw [grid_dist_sub]
  have hsd' : ∀ x, sdist h x 0 = sdist h (x + o) o := fun x => by
    rw [← hsd, add_sub_cancel_right]
  have hK : ∀ j, ∀ x ∈ K j, sdist h x 0 ≤ 8 * L + 2 * h := fun j x hx => by
    have : (torusDist x 0 : ℝ) ≤ rc := by exact_mod_cast k5 j x hx
    refine le_trans ?_ hc2
    exact mul_le_mul_of_nonneg_left this hh.le
  have hcell : ∀ i : ι, ∀ x ∈ cell i, rc < torusDist x o := fun i x hx =>
    (hG.cover x).1 ⟨i, hx⟩ c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (j | i)
    · exact k1 j
    · exact grid_isBox_move o (hG.box i)
  · have hcross : ∀ (j : J) (i : I), Disjoint (K j) (moveSet o (cell i)) := fun j i =>
      Finset.disjoint_left.2 fun y h1 h2 => by
        have h3 := k5 j y h1
        have h4 := hcell i _ (grid_mem_move.1 h2)
        rw [← grid_dist_sub, add_sub_cancel_right] at h4
        omega
    rintro (j | i) (j' | i') hne
    · exact k2 j j' fun h => hne (h ▸ rfl)
    · exact hcross j i'
    · exact (hcross j' i).symm
    · refine Finset.disjoint_left.2 fun y h1 h2 => ?_
      exact Finset.disjoint_left.1 (hG.disj i i' fun h => hne (congrArg _ (Subtype.ext h)))
        (grid_mem_move.1 h1) (grid_mem_move.1 h2)
  · rintro (j | i)
    · exact k3 j
    · simp only [Sum.elim_inr]
      refine ⟨grid_mem_move.2 ?_, fun y hy => ?_⟩
      · rw [sub_add_cancel]; exact hG.mid_sub _ (h₂ i)
      · rw [grid_mem_move] at hy
        have h1 := hG.margin i _ (h₂ i) _ hy
        have h2 : torusDist (pos₂ i - o) y = torusDist (pos₂ i) (y + o) := by
          rw [← grid_dist_sub' (pos₂ i) (y + o) o, add_sub_cancel_right]
        unfold sdist at h1 ⊢
        rwa [h2]
  · exact ⟨Sum.inl j₀, k4⟩
  · rintro (j | i)
    · left; intro x hx
      have := hK j x hx
      linarith
    · simp only [Sum.elim_inr]
      rcases hG.align i c with h1 | h1
      · left; intro x hx
        rw [hsd']; exact h1 _ (grid_mem_move.1 hx)
      · right; intro x hx
        rw [hsd']; exact h1 _ (grid_mem_move.1 hx)
  · intro x hx
    by_cases hy : ∃ i, x + o ∈ cell i
    · obtain ⟨i, hi⟩ := hy
      have hiI : i ∈ I := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, x + o, hi, ?_⟩
        rw [← hsd']; exact hx
      exact ⟨Sum.inr ⟨i, hiI⟩, grid_mem_move.2 hi⟩
    · rw [hG.cover] at hy
      push Not at hy
      obtain ⟨c', hc'⟩ := hy
      by_cases hcc : c' = c
      · rw [hcc, ← grid_dist_sub, add_sub_cancel_right] at hc'
        obtain ⟨j, hj⟩ := k6 x hc'
        exact ⟨Sum.inl j, hj⟩
      · exfalso
        have h1 : ((b * q : ℕ) : ℝ) ≤ torusDist o (centreSite b q m c') := by
          exact_mod_cast grid_ctr_dist hf.even (Ne.symm hcc)
        have h2 := mul_le_mul_of_nonneg_left h1 hh.le
        have h3 := grid_sd_tri hh.le o (x + o) (centreSite b q m c')
        have h4 : sdist h (x + o) (centreSite b q m c') ≤ h * rc := by
          unfold sdist; gcongr
        rw [hsd', grid_sd_comm] at hx
        have h5 := hf.pitch.1
        unfold sdist at h3 h4 hx
        linarith
  · rintro (j | i) x hx
    · have := hK j x hx
      linarith
    · have hx' := grid_mem_move.1 hx
      obtain ⟨-, y, hy, hyo⟩ := Finset.mem_filter.1 i.property
      have h1 := grid_sd_tri hh.le (x + o) y o
      have h2 := grid_box_diam hh (hG.box i) hx' hy
      rw [hsd']
      linarith
  · have h1 : ((5 * (b * q) : ℕ) : ℝ) ≤ (b * m * q : ℕ) := by
      rw [grid_side (b := b) (m := m)]
      exact_mod_cast Nat.mul_le_mul_right _ hm
    have h2 := mul_le_mul_of_nonneg_left h1 hh.le
    have h3 := hf.pitch.1
    push_cast at h2 h3 ⊢
    linarith
  · have hn := grid_near_count hκ hf hG o
    rw [Fintype.card_sum, Fintype.card_coe]
    push_cast
    have hpow : κ ^ (max Cn 42 + 1) = κ ^ (max Cn 42) * κ := by
      rw [Real.rpow_add hκ0, Real.rpow_one]
    have hp1 : κ ^ Cn ≤ κ ^ (max Cn 42) :=
      Real.rpow_le_rpow_of_exponent_le hκ1 (le_max_left _ _)
    have hp2 : κ ^ (42 : ℝ) ≤ κ ^ (max Cn 42) :=
      Real.rpow_le_rpow_of_exponent_le hκ1 (le_max_right _ _)
    have hp0 : 0 < κ ^ (max Cn 42) := Real.rpow_pos_of_pos hκ0 _
    rw [hpow]
    rcases k7 with ⟨h1, -, -⟩ | ⟨h1, -, -, h4⟩
    · rw [h1] at hn
      have h5 := grid_fine_count hκ hn
      nlinarith
    · rw [h1] at hn
      have h5 : ((2 * rc + 1 : ℝ)) ^ 2 ≤ Fintype.card J := by exact_mod_cast h4
      have h6 : (16 * L) ^ 2 ≤ (h * (2 * rc + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h7 : 256 * κ ≤ h ^ 2 * Fintype.card J := by
        calc 256 * κ = (16 * L) ^ 2 := by rw [← hL2]; ring
          _ ≤ h ^ 2 * (2 * rc + 1) ^ 2 := by rw [← mul_pow]; exact h6
          _ ≤ _ := by gcongr
      have h8 : ((I.card : ℝ)) ≤ 1426 * Fintype.card J := by
        refine le_of_mul_le_mul_right (a := h ^ 2) ?_ (by positivity)
        linarith
      nlinarith
  · rcases k7 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, -⟩
    · refine Or.inl ⟨h1, h2, ?_⟩
      rintro (j | i)
      · exact h3 j
      · simp only [Sum.elim_inr]
        have h4 : (rc : ℝ) ≤ torusDist (pos₂ i) o := by
          exact_mod_cast (hcell i _ (hG.mid_sub _ (h₂ i))).le
        have h5 := mul_le_mul_of_nonneg_left h4 hh.le
        rw [hsd]
        unfold sdist
        linarith
    · refine Or.inr ⟨h1, le_trans (Real.rpow_le_rpow_of_exponent_le hκ1 ?_) h2, ?_⟩
      · linarith [le_max_left Cn 42]
      · rintro (j | i)
        · exact h3 j
        · simp only [Sum.elim_inr]
          obtain ⟨x, hx⟩ := hone h1 i
          have h4 := hG.mid_sub _ (h₂ i)
          rw [hx, Finset.mem_singleton] at h4
          rw [hx, h4]
          simp [moveSet]

/-- The number of cells of ring and gap at the scale `κ^{-20}`. -/
theorem near_card : ∃ κ₀ : ℝ, ∀ (κ h : ℝ) (b q m rc : ℕ) [NeZero b] [NeZero q] [NeZero m],
    κ₀ ≤ κ → TileFrame κ h (κ ^ (-20 : ℝ)) b q rc → h ≤ κ ^ (-21 : ℝ) → 5 ≤ m →
    ∀ (ι : Type) [Fintype ι] (cell mid : ι → Finset (Site (b * m * q))),
    IsGrid h (κ ^ (-20 : ℝ)) (Real.sqrt κ) rc (centreSite b q m) cell mid →
    ∀ o : Site (b * m * q),
    ((nearCells h (Real.sqrt κ) cell o).card : ℝ) ≤ κ ^ (42 : ℝ) := by
  refine ⟨10 ^ 6, ?_⟩
  intro κ h b q m rc _ _ _ hκ hf _ _ ι _ cell mid hG o
  exact grid_fine_count hκ (grid_near_count hκ hf hG o)

end AndersonEdge.Screen
