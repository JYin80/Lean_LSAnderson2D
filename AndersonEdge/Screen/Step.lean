module

public import AndersonEdge.Screen.AuxChart
public import AndersonEdge.Screen.AuxShift
public import AndersonEdge.Screen.Current
public import AndersonEdge.Screen.Grid
public import AndersonEdge.Screen.Second
public import AndersonEdge.Screen.Transfer

/-!
# One tile

The estimate (51.4) [eq:P79]: the current through the piece of a cut assigned to one tile against
the mean power absorbed at the centre of this tile, §51.2 [sub:screen-2] and §51.3 [sub:screen-3],
for a tile with pins at a free size `κ`. The tiles of §51 and of §61 are two cases.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Screen

open Readings

/-- The setting of §51 [sec:screen]: an edge energy, the pitch and the number of tiles of §44.1, a
tile with pins, and a law of central shifts. -/
structure ScreenSetting (CN K₀ M E η a₀ Bch CΘ C₀ D' a' c' C₁ Cn W : ℝ) (P m : ℕ) [NeZero P]
    (p : PinTile P 1) (ν : Measure ℝ) : Prop where
  /-- The inverse variance. -/
  M_gt : 1 < M
  /-- The energies near the edge. -/
  energy : 7 / 2 ≤ E ∧ E ≤ 4
  /-- The size of `K`. -/
  size : K₀ ≤ edgeScale M E
  /-- The pitch. -/
  pitch : IsPitch M P
  /-- The number of tiles on a side. -/
  tiles : m = ⌈Real.exp (CN * edgeScale M E) / P⌉₊
  /-- The tile with pins. -/
  pinned : IsPinned (edgeTile M E η a₀ Bch CΘ C₀) D' a' c' C₁ Cn W p
  /-- The law of the central shift is a probability law. -/
  prob : IsProbabilityMeasure ν
  /-- It lives on `[-R, R]`. -/
  range : ∀ᵐ y ∂ν, |y| ≤ (edgeTile M E η a₀ Bch CΘ C₀).R

/-- The setting of the screen at a free size `κ`, §§51, 61: `log M` and `|4 - E| M` are at most
`Λ κ`, marks have mass and strength `e^{-c κ^{0.9}}`, the torus has at most `e^{C κ}` sites on a
side, the pins have accuracy `e^{-a' κ}` outside probability `e^{-D' κ}`, and `ρ` is the scale of
the cells in the mesh `√(κ/M)`. -/
structure TileSetting (κ₀ Λ C c D' a' Cn W κ ρ : ℝ) {b q : ℕ} [NeZero b] [NeZero q] (m : ℕ)
    (s : TileScale) (p : PinTile b q) (ν : Measure ℝ) : Prop where
  /-- The size. -/
  size : κ₀ ≤ κ
  /-- The inverse variance. -/
  scale : 1 < s.M ∧ κ ≤ s.M
  /-- The exponent of the mesh and the energy, on either side of four. -/
  energy : Real.log s.M ≤ Λ * κ ∧ |4 - s.E| * s.M ≤ Λ * κ
  /-- The mass and the strength of a mark. -/
  strength : s.p = Real.exp (-(c * κ ^ (9 / 10 : ℝ)))
  /-- The geometry. -/
  frame : TileFrame κ (Real.sqrt (κ / s.M)) ρ b q s.rc
  /-- The number of sites on a side. -/
  sites : ((b * m * q : ℕ) : ℝ) ≤ Real.exp (C * κ)
  /-- The tile with pins. -/
  pins : TilePins κ (Real.exp (-(a' * κ))) (Real.exp (-(D' * κ))) Cn W s p
  /-- The cells of the pins. -/
  net : IsCoreNet κ Cn (Real.sqrt (κ / s.M)) ρ s.rc p.pos
  /-- The law of the central shift is a probability law. -/
  prob : IsProbabilityMeasure ν
  /-- It lives on `[-R, R]`. -/
  range : ∀ᵐ y ∂ν, |y| ≤ s.R

/-- The regimes of the auxiliary pins in ring and gap: translations when `√M` is at most `κ^{Cs}`,
and charts of a precision `v` between `κ` and `κ²` in the fine regime of §44.2. -/
def AuxRegime (B Cs κ ρ M E : ℝ) : Prop :=
  Real.sqrt M ≤ κ ^ Cs ∨ ρ = κ ^ (-20 : ℝ) ∧ ∃ v : ℝ, κ ≤ v ∧ v ≤ κ ^ 2 ∧
    Real.log M ≤ 13 * v ∧ |4 - E| * M ≤ 2 * v ∧
    v ^ (1200000 * B) ≤ ⌊Real.sqrt M * v ^ (-(24 * B))⌋₊

/-- The probes of §51 for the tile `c`: strengths at most one, and none within the radius `80 √u` of
the centre of `c`; the source `x₀` is outside this radius too. -/
structure IsFarSource (h L : ℝ) {N : ℕ} [NeZero N] (o : Site N) (pr : Site N → ℝ) (x₀ : Site N) :
    Prop where
  /-- The strengths of the probes. -/
  size : ∀ x, 0 ≤ pr x ∧ pr x ≤ 1
  /-- The distance of the probes. -/
  probe : ∀ x, sdist h x o < 80 * L → pr x = 0
  /-- The distance of the source. -/
  source : 80 * L ≤ sdist h x₀ o

/-! ### Distances -/

section Distance

variable {N : ℕ} [NeZero N]

/-- The cyclic distance is the size of the centred representative of the difference. -/
private theorem step_cyc (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The triangle inequality on the torus. -/
private theorem step_tri (x y z : Site N) : torusDist x z ≤ torusDist x y + torusDist y z := by
  have h : ∀ a b c : ZMod N, cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := fun a b c => by
    rw [step_cyc, step_cyc, step_cyc, ← sub_add_sub_cancel a b c]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  unfold torusDist
  omega

omit [NeZero N] in
/-- The distance is symmetric. -/
private theorem step_comm (x y : Site N) : torusDist x y = torusDist y x := by
  simp [torusDist, cyclicDist, min_comm]

omit [NeZero N] in
/-- The distance of a site from itself. -/
private theorem step_self (x : Site N) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

omit [NeZero N] in
/-- The distance does not change under a translation. -/
private theorem step_sub (x o : Site N) : torusDist (x - o) 0 = torusDist x o := by
  simp [torusDist, cyclicDist]

omit [NeZero N] in
/-- The scaled distance does not change under a translation. -/
private theorem step_sd_sub (h : ℝ) (x o : Site N) : sdist h (x - o) 0 = sdist h x o := by
  unfold sdist
  rw [step_sub]

omit [NeZero N] in
/-- The scaled distance does not change under a translation. -/
private theorem step_sd_add (h : ℝ) (x o : Site N) : sdist h x 0 = sdist h (x + o) o := by
  rw [← step_sd_sub h (x + o) o, add_sub_cancel_right]

/-- The triangle inequality for the scaled distance. -/
private theorem step_sd_tri {h : ℝ} (hh : 0 ≤ h) (x y z : Site N) :
    sdist h x z ≤ sdist h x y + sdist h y z := by
  unfold sdist
  have : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by exact_mod_cast step_tri x y z
  nlinarith

omit [NeZero N] in
/-- The scaled distance is symmetric. -/
private theorem step_sd_comm (h : ℝ) (x y : Site N) : sdist h x y = sdist h y x := by
  unfold sdist
  rw [step_comm]

omit [NeZero N] in
/-- The scaled distance of a site from itself. -/
private theorem step_sd_self (h : ℝ) (x : Site N) : sdist h x x = 0 := by
  unfold sdist
  rw [step_self, Nat.cast_zero, mul_zero]

/-- The distance is at most the size of an integer representative of the difference. -/
private theorem step_cyc_le {x y : ZMod N} {z : ℤ} (h : x - y = (z : ZMod N)) :
    cyclicDist x y ≤ z.natAbs := by
  rw [step_cyc, h]
  exact ZMod.natAbs_min_of_le_div_two N _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

/-- Neighbours in the first direction. -/
private theorem step_next (x : Site N) :
    torusDist x (x + (1, 0)) ≤ 1 ∧ torusDist x (x + (0, 1)) ≤ 1 := by
  constructor <;> refine max_le ?_ ?_
  · exact step_cyc_le (x := x.1) (y := x.1 + 1) (z := -1) (by simp)
  · exact (step_cyc_le (x := x.2) (y := x.2 + 0) (z := 0) (by simp)).trans (by simp)
  · exact (step_cyc_le (x := x.1) (y := x.1 + 0) (z := 0) (by simp)).trans (by simp)
  · exact step_cyc_le (x := x.2) (y := x.2 + 1) (z := -1) (by simp)

end Distance

/-! ### Tiles -/

section Tiles

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- Two centres have distance at least one pitch. -/
private theorem step_ctr_dist {c c' : Site m} (hc : c ≠ c') :
    b * q ≤ torusDist (centreSite b q m c) (centreSite b q m c') := by
  have key : ∀ a a' : ZMod m, a ≠ a' → b * q ≤ cyclicDist
      ((a.val * (b * q) + b / 2 * q : ℕ) : ZMod (b * m * q))
      ((a'.val * (b * q) + b / 2 * q : ℕ) : ZMod (b * m * q)) := by
    intro a a' ha
    rw [step_cyc]
    set z := ((((a.val * (b * q) + b / 2 * q : ℕ) : ZMod (b * m * q)) -
      ((a'.val * (b * q) + b / 2 * q : ℕ) : ZMod (b * m * q)))).valMinAbs with hz
    have h1 : ((z - ((a.val : ℤ) - a'.val) * (b * q : ℕ) : ℤ) : ZMod (b * m * q)) = 0 := by
      rw [Int.cast_sub, hz, ZMod.coe_valMinAbs]
      push_cast
      ring
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
    have h2 : z = ((a.val : ℤ) - a'.val + m * k) * (b * q : ℕ) := by
      have : ((b * m * q : ℕ) : ℤ) = m * (b * q : ℕ) := by push_cast; ring
      rw [this] at hk
      linear_combination hk
    have h3 : (a.val : ℤ) - a'.val + m * k ≠ 0 := by
      intro h0
      refine ha (ZMod.val_injective m ?_)
      have g1 := ZMod.val_lt a
      have g2 := ZMod.val_lt a'
      have g3 : (a.val : ZMod m) = a'.val := by
        have := congrArg (Int.cast : ℤ → ZMod m) h0
        push_cast at this
        simpa [sub_eq_zero] using this
      have g4 := congrArg ZMod.val g3
      rwa [ZMod.val_natCast_of_lt g1, ZMod.val_natCast_of_lt g2] at g4
    rw [h2, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 h3)
  by_cases h : c.1 = c'.1
  · exact (key _ _ fun h' => hc (Prod.ext h h')).trans (le_max_right _ _)
  · exact (key _ _ h).trans (le_max_left _ _)

omit [NeZero b] [NeZero q] [NeZero m] in
/-- The site with position `i` in the tile `c`, in the two notations. -/
private theorem step_siteOf (c : Site m) (i : Fin (b * q) × Fin (b * q)) :
    siteOf b q m c i = masked_Site b q m c i := by
  unfold siteOf masked_Site
  rfl

/-- The tile of a site given by its position. -/
private theorem step_tileOf (c : Site m) (i : Fin (b * q) × Fin (b * q)) :
    tileOf b q m (siteOf b q m c i) = c := by
  rw [step_siteOf, masked_tileOf_site]

/-- The position of a site given by its position. -/
private theorem step_tilePos (c : Site m) (i : Fin (b * q) × Fin (b * q)) :
    tilePos b q m (siteOf b q m c i) = i := by
  rw [step_siteOf, masked_tilePos_site]

/-- A site of the tile `c` is the site with its position in that tile. -/
private theorem step_site_tile {c : Site m} {x : Site (b * m * q)} (h : tileOf b q m x = c) :
    siteOf b q m c (tilePos b q m x) = x := by
  rw [step_siteOf, ← h, masked_site_tile]

/-- The site of a position is given by the tile and the position. -/
private theorem step_site_iff {c : Site m} {i : Fin (b * q) × Fin (b * q)} {x : Site (b * m * q)} :
    siteOf b q m c i = x ↔ tileOf b q m x = c ∧ tilePos b q m x = i := by
  constructor
  · rintro rfl
    exact ⟨step_tileOf c i, step_tilePos c i⟩
  · rintro ⟨h1, h2⟩
    rw [← h2, step_site_tile h1]

/-- The core of a tile is near its centre. -/
private theorem step_core_dist (c : Site m) {i : Fin (b * q) × Fin (b * q)} {r : ℕ}
    (hi : i ∈ tileSquare b q r) :
    torusDist (siteOf b q m c i) (centreSite b q m c) ≤ r := by
  rw [masked_centre, step_siteOf]
  obtain ⟨h1, h2⟩ := hi
  refine max_le ((step_cyc_le (z := (i.1 : ℤ) - (tileCtr b q).1) ?_).trans ?_)
    ((step_cyc_le (z := (i.2 : ℤ) - (tileCtr b q).2) ?_).trans ?_)
  · unfold masked_Site
    push_cast
    ring
  · rw [Int.abs_eq_natAbs] at h1
    exact_mod_cast h1
  · unfold masked_Site
    push_cast
    ring
  · rw [Int.abs_eq_natAbs] at h2
    exact_mod_cast h2

/-- The centre of a tile has the position of the centre. -/
private theorem step_ctr_pos (c : Site m) : tileOf b q m (centreSite b q m c) = c ∧
    tilePos b q m (centreSite b q m c) = tileCtr b q := by
  rw [masked_centre]
  exact ⟨masked_tileOf_site c _, masked_tilePos_site c _⟩

/-- The strengths at a site which is no centre. -/
private theorem step_str_off {p : ℝ} {pr : Site (b * m * q) → ℝ} {z : Site m → Fin 3}
    {x : Site (b * m * q)} (h : ∀ c, x ≠ centreSite b q m c) :
    markStr b q p pr z x = pr x := by
  unfold markStr
  rw [masked_atCentres_off _ fun h' => h _ ((masked_centre_iff x).1 h'), zero_add]

/-- The strengths at a centre. -/
private theorem step_str_ctr (p : ℝ) (pr : Site (b * m * q) → ℝ) (z : Site m → Fin 3) (c : Site m) :
    markStr b q p pr z (centreSite b q m c) =
      (if z c = 1 then p else 0) + pr (centreSite b q m c) := by
  unfold markStr
  rw [masked_atCentres_centre]

/-- The strengths are between zero and two. -/
private theorem step_str_bound {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {pr : Site (b * m * q) → ℝ}
    (hpr : ∀ x, 0 ≤ pr x ∧ pr x ≤ 1) (z : Site m → Fin 3) (x : Site (b * m * q)) :
    0 ≤ markStr b q p pr z x ∧ markStr b q p pr z x ≤ 2 := by
  obtain ⟨h1, h2⟩ := hpr x
  by_cases h : ∃ c, x = centreSite b q m c
  · obtain ⟨c, rfl⟩ := h
    rw [step_str_ctr]
    split_ifs <;> constructor <;> linarith [hp.1, hp.2]
  · push Not at h
    rw [step_str_off h]
    constructor <;> linarith

/-- Another status of the tile `c` changes the strengths only at its centre. -/
private theorem step_str_update (p : ℝ) (pr : Site (b * m * q) → ℝ) (z : Site m → Fin 3)
    (c : Site m)
    (k : Fin 3) {x : Site (b * m * q)} (hx : x ≠ centreSite b q m c) :
    markStr b q p pr (Function.update z c k) x = markStr b q p pr z x := by
  by_cases h : ∃ c', x = centreSite b q m c'
  · obtain ⟨c', rfl⟩ := h
    have : c' ≠ c := fun h => hx (by rw [h])
    rw [step_str_ctr, step_str_ctr, Function.update_of_ne this]
  · push Not at h
    rw [step_str_off h, step_str_off h]

end Tiles

/-! ### The comparison of two potentials -/

section Perturb

open Matrix Chart Anderson2D.Transmission Anderson2D.Sampling

variable {N : ℕ} [NeZero N]

/-- The entries of `H - E` in a row or column where two potentials agree. -/
private theorem step_mat_congr {S : Set (Site N)} {E : ℝ} {v u : Site N → ℝ}
    (h : ∀ x ∈ S, v x = u x)
    {x y : Site N} (hxy : x ∈ S ∨ y ∈ S) : fieldMat E v x y = fieldMat E u x y := by
  unfold fieldMat torusHam
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply]
  rcases eq_or_ne x y with rfl | hne
  · rw [diagonal_apply_eq, diagonal_apply_eq, h x (hxy.elim id id)]
  · rw [diagonal_apply_ne _ hne, diagonal_apply_ne _ hne]

/-- The comparison (29.9) [eq:P34] on a set reads the potentials on this set only. -/
private theorem step_schur_congr {S : Set (Site N)} {ε E : ℝ} {v v' u u' : Site N → ℝ}
    (h : ∀ x ∈ S, v x = u x) (h' : ∀ x ∈ S, v' x = u' x)
    (H : SchurClose S ε (fieldMat E v) (fieldMat E v')) :
    SchurClose S ε (fieldMat E u) (fieldMat E u') := by
  have hb : ∀ {w w' : Site N → ℝ}, (∀ x ∈ S, w x = w' x) →
      blockOf (fieldMat E w) S = blockOf (fieldMat E w') S := fun hw => by
    ext x y
    exact step_mat_congr hw (Or.inl x.property)
  have hs : ∀ {w w' : Site N → ℝ}, (∀ x ∈ S, w x = w' x) →
      blockSchur (fieldMat E w) S = blockSchur (fieldMat E w') S := fun {w w'} hw => by
    have h1 : (fieldMat E w).submatrix (Subtype.val : ↥Sᶜ → Site N) (Subtype.val : S → Site N) =
        (fieldMat E w').submatrix Subtype.val Subtype.val := by
      ext x y
      exact step_mat_congr hw (Or.inr y.property)
    have h2 : (fieldMat E w).submatrix (Subtype.val : S → Site N) (Subtype.val : ↥Sᶜ → Site N) =
        (fieldMat E w').submatrix Subtype.val Subtype.val := by
      ext x y
      exact step_mat_congr hw (Or.inl x.property)
    unfold blockSchur
    rw [h1, h2, hb hw]
  obtain ⟨h1, h2, h3⟩ := H
  rw [hb h] at h1
  rw [hb h'] at h2
  rw [hs h, hs h'] at h3
  exact ⟨h1, h2, h3⟩

/-- The comparison is symmetric in the two matrices. -/
private theorem step_schur_symm {S : Set (Site N)} {ε : ℝ} {A A' : Matrix (Site N) (Site N) ℝ}
    (H : SchurClose S ε A A') : SchurClose S ε A' A := by
  classical
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨h2, h1, fun w => ?_⟩
  have e : (blockSchur A' S - blockSchur A S) *ᵥ w =
      -((blockSchur A S - blockSchur A' S) *ᵥ w) := by
    rw [← neg_mulVec, neg_sub]
  have hv : ∀ z : ↥Sᶜ → ℝ, vlen (-z) = vlen z := fun z => by simp [vlen]
  rw [e, hv]
  exact h3 w

/-- Sites at distance at least two are not neighbours. -/
private theorem step_mat_far {E : ℝ} {v : Site N → ℝ} {x y : Site N} (h : 2 ≤ torusDist x y) :
    x ≠ y ∧ fieldMat E v x y = 0 := by
  have hne : x ≠ y := by
    rintro rfl
    rw [step_self] at h
    omega
  have key : ∀ d : Site N, torusDist x (x + d) ≤ 1 → y ≠ x + d := by
    rintro d hd rfl
    omega
  have key' : ∀ d : Site N, torusDist y (y + d) ≤ 1 → y ≠ x - d := by
    rintro d hd rfl
    rw [sub_add_cancel, step_comm] at hd
    omega
  have h1 := key _ (step_next x).1
  have h2 := key _ (step_next x).2
  have h3 := key' _ (step_next y).1
  have h4 := key' _ (step_next y).2
  refine ⟨hne, ?_⟩
  simp [fieldMat, torusHam, Anderson2D.hopping, hne, h1, h2, h3, h4]

/-- An entry of a bounded matrix. -/
private theorem step_entry {A : Matrix (Site N) (Site N) ℂ} {R : ℝ} (h : OpLe A R) (x y : Site N) :
    ‖A x y‖ ≤ R := by
  classical
  have h1 := h (Pi.single y 1)
  have h2 : vlen (Pi.single y (1 : ℂ) : Site N → ℂ) = 1 := by
    unfold vlen
    rw [Finset.sum_eq_single y (fun z _ hz => by simp [Pi.single_eq_of_ne hz]) (by simp)]
    simp
  have h3 : ‖A x y‖ ≤ vlen (A *ᵥ Pi.single y 1) := by
    rw [mulVec_single_one]
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖A i y‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ x)
  rw [h2, mul_one] at h1
  exact h3.trans h1

/-- The root of the strength of the source. -/
private theorem step_root {t : ℝ} (h : t ≤ 2) : Real.sqrt t ≤ 3 / 2 :=
  Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩

/-- The bound of the source column on the event of the cap. -/
private theorem step_col_le {E R : ℝ} {v a : Site N → ℝ} (h : HasCap E R v a) {x₀ : Site N}
    (ha : a x₀ ≤ 2) (y : Site N) : ‖srcCol E v a x₀ y‖ ≤ 3 / 2 * R := by
  have h1 := step_entry h.2 y x₀
  unfold srcCol
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (step_root ha) h1 (norm_nonneg _) (by norm_num)

/-- The source columns of two potentials which agree outside `S`, at the sites outside `S`. -/
private theorem step_col_close {E R ε : ℝ} {v v' a : Site N → ℝ} {S : Set (Site N)} {x₀ : Site N}
    (hv : ∀ x ∉ S, v x = v' x) (ha : ∀ x ∈ S, a x = 0)
    (h : SchurClose S ε (fieldMat E v) (fieldMat E v')) (hR : HasCap E R v a)
    (hε : R * ε ≤ 1 / 2) (h₀ : x₀ ∉ S) (ha₀ : a x₀ ≤ 2) {y : Site N} (hy : y ∉ S) :
    ‖srcCol E v a x₀ y - srcCol E v' a x₀ y‖ ≤ 3 * R ^ 2 * ε := by
  have h1 := (schur_perturb hv ha h hR hε).2 y hy x₀ h₀
  unfold srcCol
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc _ ≤ 3 / 2 * (2 * R ^ 2 * ε) :=
        mul_le_mul (step_root ha₀) h1 (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-- The currents of two fields which are close at the ends of the bonds with a weight. -/
private theorem step_cur_close {β₁ β₂ : Site N → ℝ} (hβ : ∀ x, |β₁ x| ≤ 1 ∧ |β₂ x| ≤ 1)
    {v v' : Site N → ℂ}
    {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hδA : δ ≤ A) {G : Set (Site N)}
    (h₁ : ∀ x, β₁ x ≠ 0 → x ∈ G ∧ x + (1, 0) ∈ G) (h₂ : ∀ x, β₂ x ≠ 0 → x ∈ G ∧ x + (0, 1) ∈ G)
    (hv : ∀ x ∈ G, ‖v x‖ ≤ A) (hc : ∀ x ∈ G, ‖v x - v' x‖ ≤ δ) :
    |bondCur β₁ β₂ v - bondCur β₁ β₂ v'| ≤ 6 * (N : ℝ) ^ 2 * A * δ := by
  have key : ∀ x ∈ G, ∀ y ∈ G, |(star (v x) * v y).im - (star (v' x) * v' y).im| ≤ 3 * A * δ := by
    intro x hx y hy
    have e : (star (v x) * v y).im - (star (v' x) * v' y).im =
        (star (v x - v' x) * v y + star (v' x) * (v y - v' y)).im := by
      rw [← Complex.sub_im]
      congr 1
      rw [star_sub]
      ring
    have h' : ‖v' x‖ ≤ 2 * A := by
      have := norm_sub_norm_le (v' x) (v x)
      rw [norm_sub_rev] at this
      linarith [hv x hx, hc x hx]
    rw [e]
    refine (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_mul, norm_star, norm_star]
    have b1 := mul_le_mul (hc x hx) (hv y hy) (norm_nonneg _) hδ
    have b2 := mul_le_mul h' (hc y hy) (norm_nonneg _) (by linarith)
    linarith
  have one : ∀ (β s t : ℝ), |β| ≤ 1 → (β ≠ 0 → |s - t| ≤ 3 * A * δ) →
      |β * s - β * t| ≤ 3 * A * δ := by
    intro β s t h1 h2
    rw [← mul_sub, abs_mul]
    by_cases h0 : β = 0
    · rw [h0, abs_zero, zero_mul]
      positivity
    · exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (h2 h0)
  unfold bondCur
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (6 * A * δ)
    fun x _ => ?_).trans_eq ?_)
  · have b1 := one (β₁ x) _ _ (hβ x).1 fun h => key _ (h₁ x h).1 _ (h₁ x h).2
    have b2 := one (β₂ x) _ _ (hβ x).2 fun h => key _ (h₂ x h).1 _ (h₂ x h).2
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    ring

end Perturb

/-! ### Translations -/

section Move

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The sites of a translated set. -/
private theorem step_mem_move {o y : Site N} {Q : Finset (Site N)} :
    y ∈ moveSet o Q ↔ y + o ∈ Q := by
  unfold moveSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [sub_add_cancel]
  · exact fun h => ⟨_, h, add_sub_cancel_right _ _⟩

omit [NeZero N] in
/-- The distance of two translated sites. -/
private theorem step_sd_move (h : ℝ) (x y o : Site N) : sdist h (x + o) y = sdist h x (y - o) := by
  unfold sdist
  congr 2
  simp only [torusDist, cyclicDist, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  congr 2 <;> congr 1 <;> ring

omit [NeZero N] in
/-- A piece of a cut moved to the centre `0`. -/
private theorem step_piece_move {ι : Type*} {h ρ L : ℝ} {mid : ι → Finset (Site N)} {o : Site N}
    {β₁ β₂ : Site N → ℝ} (H : IsPiece h ρ L mid o β₁ β₂) :
    IsPiece h ρ L (fun i => moveSet o (mid i)) 0 (fun x => β₁ (x + o)) fun x => β₂ (x + o) where
  size x := H.size _
  slope h8 x := H.slope h8 _
  radius₁ x hx z hz := by
    rw [step_sd_add h z o]
    refine H.radius₁ _ hx _ (hz.imp (congrArg (· + o)) fun e => ?_)
    rw [e, add_right_comm]
  radius₂ x hx z hz := by
    rw [step_sd_add h z o]
    refine H.radius₂ _ hx _ (hz.imp (congrArg (· + o)) fun e => ?_)
    rw [e, add_right_comm]
  flat₁ h8 i y hy x hxy := by
    refine H.flat₁ h8 i _ (step_mem_move.1 hy) _ (hxy.imp (fun e => ?_) fun e => ?_)
    · rwa [step_sd_move, add_sub_cancel_right]
    · rwa [add_right_comm, step_sd_move, add_sub_cancel_right]
  flat₂ h8 i y hy x hxy := by
    refine H.flat₂ h8 i _ (step_mem_move.1 hy) _ (hxy.imp (fun e => ?_) fun e => ?_)
    · rwa [step_sd_move, add_sub_cancel_right]
    · rwa [add_right_comm, step_sd_move, add_sub_cancel_right]

omit [NeZero N] in
/-- The potential with literal shifts at translated sites. -/
private theorem step_shift_move {κ : Type*} [Fintype κ] (M : ℝ) (X : Site N → ℝ) (pos : κ → Site N)
    (o : Site N) (t : κ → ℝ) (x : Site N) :
    shiftPot M (fun y => X (y + o)) (fun j => pos j - o) t x = shiftPot M X pos t (x + o) := by
  unfold shiftPot
  simp only [sub_eq_iff_eq_add]

end Move

/-! ### The form guard -/

section Guard

open Packet

variable {N : ℕ} [NeZero N]

/-- The form guard on a set reads the potential on this set only, and weakens with the constant. -/
private theorem step_guard {C C' h : ℝ} {S S' : Set (Site N)} {V V' : Site N → ℝ} (hh : 0 ≤ h)
    (hC : C ≤ C')
    (hS : S' ⊆ S) (hV : ∀ x ∈ S', V x = V' x) (H : GuardOK C 1 h S V) : GuardOK C' 1 h S' V' := by
  have hsup : ∀ {f : Site N → ℝ}, SuppIn S' f → SuppIn S f := fun hf x hx =>
    hf x fun h' => hx (hS h')
  have hp : ∀ {f g : Site N → ℝ}, SuppIn S' f →
      (latPair h f fun x => V x * g x) = latPair h f fun x => V' x * g x := fun {f g} hf => by
    unfold latPair
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S'
    · dsimp only
      rw [hV x hx]
    · rw [hf x hx, zero_mul, zero_mul]
  have g0 : ∀ f : Site N → ℝ, 0 ≤ latGrad f := fun f =>
    Finset.sum_nonneg fun x _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have m0 : ∀ f : Site N → ℝ, 0 ≤ latMass h f := fun f =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  refine ⟨fun s h1 h2 a f hf => ?_, fun f hf => ?_, fun f g hf hg => ?_⟩
  · have h3 : SuppIn S' f := fun x hx => hf x fun h' => hx h'.1
    rw [← hp h3]
    refine (H.small s h1 h2 a f fun x hx => hf x fun h' => hx ⟨hS h'.1, h'.2⟩).trans ?_
    have h4 := div_nonneg (m0 f) (sq_nonneg s)
    have h5 := g0 f
    have h6 : 0 ≤ s := hh.trans h1
    gcongr
  · rw [← hp hf]
    have h1 := H.lower f (hsup hf)
    have h2 := mul_le_mul_of_nonneg_right hC (m0 f)
    linarith
  · rw [← hp hf]
    refine (H.upper f g (hsup hf) (hsup hg)).trans ?_
    gcongr

end Guard

/-! ### Measurability -/

section Meas

open Matrix Chart Anderson2D.Transmission Anderson2D.Sampling

variable {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α]

/-- The determinant of a measurable family of matrices is measurable. -/
private theorem step_meas_det {F : α → Matrix (Site N) (Site N) ℂ}
    (hF : ∀ x y, Measurable fun r => F r x y) : Measurable fun r => (F r).det := by
  simp only [det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun k _ => hF _ _)

/-- The entries of the inverse are the adjugate over the determinant. -/
private theorem step_meas_inv {F : α → Matrix (Site N) (Site N) ℂ}
    (hF : ∀ x y, Measurable fun r => F r x y) (i j : Site N) :
    Measurable fun r => (F r)⁻¹ i j := by
  have e : ∀ r, (F r)⁻¹ i j = ((F r).det)⁻¹ * ((F r).updateRow j (Pi.single i 1)).det := fun r => by
    rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  simp only [e]
  refine (step_meas_det hF).inv.mul (step_meas_det fun x y => ?_)
  simp only [updateRow_apply]
  split_ifs
  exacts [measurable_const, hF x y]

/-- The entries of the pencil with measurable potential and strengths. -/
private theorem step_meas_arg {E : ℝ} {V A : α → Site N → ℝ} (hV : Measurable V) (hA : Measurable A)
    (x y : Site N) : Measurable fun r => scatArg (torusHam N (V r)) (A r) E 0 x y := by
  have h1 : Measurable fun r => V r x := (measurable_pi_apply x).comp hV
  have h2 : Measurable fun r => A r x := (measurable_pi_apply x).comp hA
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.add_apply, smul_eq_mul, diagonal_apply]
  split_ifs <;> fun_prop

/-- The source column with measurable potential and strengths. -/
private theorem step_meas_col (E : ℝ) {V A : α → Site N → ℝ} (hV : Measurable V) (hA : Measurable A)
    (x₀ y : Site N) : Measurable fun r => srcCol E (V r) (A r) x₀ y := by
  have h2 : Measurable fun r => A r x₀ := (measurable_pi_apply x₀).comp hA
  simp only [srcCol, scatResolvent_eq]
  exact (Complex.measurable_ofReal.comp h2.sqrt).mul
    (step_meas_inv (step_meas_arg hV hA) y x₀)

/-- The current with measurable potential and strengths. -/
private theorem step_meas_cur (E : ℝ) {V A : α → Site N → ℝ} (hV : Measurable V) (hA : Measurable A)
    (x₀ : Site N) (β₁ β₂ : Site N → ℝ) :
    Measurable fun r => bondCur β₁ β₂ (srcCol E (V r) (A r) x₀) := by
  have h := step_meas_col E hV hA x₀
  have h' : ∀ y, Measurable fun r => star (srcCol E (V r) (A r) x₀ y) := fun y =>
    Complex.continuous_conj.measurable.comp (h y)
  unfold bondCur
  exact Finset.measurable_sum _ fun x _ =>
    ((Complex.measurable_im.comp ((h' x).mul (h _))).const_mul _).add
      ((Complex.measurable_im.comp ((h' x).mul (h _))).const_mul _)

/-- The event of the cap is measurable. -/
private theorem step_meas_cap (E R : ℝ) {V A : α → Site N → ℝ} (hV : Measurable V)
    (hA : Measurable A) :
    MeasurableSet {r | HasCap E R (V r) (A r)} := by
  have hc : IsClosed {B : Site N → Site N → ℂ | OpLe (Matrix.of B) R} := by
    simp only [OpLe, Set.ofPred_forall]
    refine isClosed_iInter fun v => isClosed_le ?_ continuous_const
    simp only [vlen, mulVec, dotProduct, of_apply]
    fun_prop
  have hB : Measurable fun r => (fun x y => scatResolvent (torusHam N (V r)) (A r) E 0 x y) := by
    refine Measurable.of_eval fun x => Measurable.of_eval fun y => ?_
    simp only [scatResolvent_eq]
    exact step_meas_inv (step_meas_arg hV hA) x y
  have hd : MeasurableSet {r | IsUnit (scatArg (torusHam N (V r)) (A r) E 0).det} := by
    simp only [isUnit_iff_ne_zero]
    exact (measurableSet_eq_fun (step_meas_det (step_meas_arg hV hA)) measurable_const).compl
  exact hd.inter (hB hc.measurableSet)

end Meas

/-! ### Laws of independent shifts -/

section Laws

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The uniform law on an interval is a probability law. -/
private theorem step_pin_prob {w : ℝ} (hw : 0 < w) : IsProbabilityMeasure (Pins.pinLaw (-w) w) := by
  refine ⟨?_⟩
  rw [Pins.pinLaw, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using hw) ENNReal.ofReal_ne_top

/-- The uniform law on a box is a probability law. -/
private theorem step_box_prob {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (Pins.boxLaw (fun _ : I => -w) fun _ => w) := by
  have := step_pin_prob hw
  unfold Pins.boxLaw
  infer_instance

/-- An integral over scaled uniform variables. -/
private theorem step_cube {w : ℝ} (hw : 0 < w) {g : (I → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g (fun i => w * y i) ∂cubeLaw I =
      ∫⁻ y, g y ∂Pins.boxLaw (fun _ : I => -w) fun _ => w := by
  rw [← cube_box hw, lintegral_map hg (by fun_prop)]

/-- Independent uniform shifts at a sum of two index sets. -/
private theorem step_box_sum {w : ℝ} (hw : 0 < w) {g : (J ⊕ I → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g t ∂Pins.boxLaw (fun _ => -w) (fun _ => w) =
      ∫⁻ x, ∫⁻ y, g (Sum.elim (fun j => w * x j) fun i => w * y i) ∂cubeLaw I ∂cubeLaw J := by
  have := step_pin_prob hw
  have p1 := step_box_prob (I := I) hw
  have p2 := step_box_prob (I := J) hw
  have m1 : Measurable fun z : (J → ℝ) × (I → ℝ) => (Sum.elim z.1 z.2 : J ⊕ I → ℝ) := by
    refine Measurable.of_eval fun k => ?_
    rcases k with k | k
    · exact (measurable_pi_apply k).comp measurable_fst
    · exact (measurable_pi_apply k).comp measurable_snd
  have h : ((Pins.boxLaw (fun _ : J => -w) fun _ => w).prod
      (Pins.boxLaw (fun _ : I => -w) fun _ => w)).map (fun z => (Sum.elim z.1 z.2 : J ⊕ I → ℝ)) =
      Pins.boxLaw (fun _ => -w) fun _ => w := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply m1 (MeasurableSet.univ_pi hs)]
    have e : (fun z : (J → ℝ) × (I → ℝ) => (Sum.elim z.1 z.2 : J ⊕ I → ℝ)) ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun j => s (Sum.inl j)) ×ˢ Set.univ.pi fun i => s (Sum.inr i) := by
      ext z
      simp [Set.mem_pi]
    rw [e, Measure.prod_prod, Pins.boxLaw, Pins.boxLaw, Measure.pi_pi, Measure.pi_pi,
      Fintype.prod_sum_type]
  rw [← h, lintegral_map hg m1, lintegral_prod (fun z => g (Sum.elim z.1 z.2))
      (hg.comp m1).aemeasurable]
  have h1 : ∀ x : J → ℝ, ∫⁻ y, g (Sum.elim x fun i => w * y i) ∂cubeLaw I =
      ∫⁻ y, g (Sum.elim x y) ∂Pins.boxLaw (fun _ : I => -w) fun _ => w := fun x =>
    step_cube hw (hg.comp (m1.comp measurable_prodMk_left))
  simp only [h1]
  exact (step_cube hw (g := fun x => ∫⁻ y, g (Sum.elim x y) ∂Pins.boxLaw (fun _ : I => -w)
    fun _ => w) (hg.comp m1).lintegral_prod_right').symm

open Classical in
/-- The shifts at the places in `O` and an independent copy of the others. -/
def step_comb (O : I → Prop) (w : ℝ) (y : I → ℝ) (t : J ⊕ I → ℝ) (i : I) : ℝ :=
  if O i then t (Sum.inr i) else w * y i

/-- Independent uniform shifts, with a separate copy at the places outside `O`. -/
private theorem step_comb_law (O : I → Prop) {w : ℝ} (hw : 0 < w) {g : (I → ℝ) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ y, g (fun i => w * y i) ∂cubeLaw I =
      ∫⁻ y, ∫⁻ t, g (step_comb O w y t)
        ∂Pins.boxLaw (fun _ : J ⊕ I => -w) (fun _ => w) ∂cubeLaw I := by
  classical
  have := step_pin_prob hw
  have p1 := step_box_prob (I := I) hw
  have p2 := step_box_prob (I := J ⊕ I) hw
  set f : (I → ℝ) × (J ⊕ I → ℝ) → I → ℝ := fun z i => if O i then z.2 (Sum.inr i) else z.1 i
    with hf
  have m1 : Measurable f := by
    refine Measurable.of_eval fun i => ?_
    simp only [hf]
    split_ifs <;> fun_prop
  have h : ((Pins.boxLaw (fun _ : I => -w) fun _ => w).prod
      (Pins.boxLaw (fun _ : J ⊕ I => -w) fun _ => w)).map f =
        Pins.boxLaw (fun _ => -w) fun _ => w := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply m1 (MeasurableSet.univ_pi hs)]
    have e : f ⁻¹' Set.univ.pi s = (Set.univ.pi fun i => if O i then Set.univ else s i) ×ˢ
        Set.univ.pi (Sum.elim (fun _ => Set.univ) fun i => if O i then s i else Set.univ) := by
      ext z
      simp only [hf, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
        Sum.forall, Sum.elim_inl, Sum.elim_inr, implies_true, true_and]
      rw [← forall_and]
      refine forall_congr' fun i => ?_
      by_cases hi : O i <;> simp [hi]
    rw [e, Measure.prod_prod, Pins.boxLaw, Pins.boxLaw, Measure.pi_pi, Measure.pi_pi,
      Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, measure_univ, Finset.prod_const_one, one_mul]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : O i <;> simp [hi]
  rw [step_cube hw hg, ← h, lintegral_map hg m1, lintegral_prod (fun z => g (f z))
      (hg.comp m1).aemeasurable]
  refine (step_cube hw (g := fun y => ∫⁻ t, g (f (y, t)) ∂Pins.boxLaw (fun _ : J ⊕ I => -w)
    fun _ => w) (hg.comp m1).lintegral_prod_right').symm.trans ?_
  rfl

/-- The Gaussian law on the torus is invariant under translations. -/
private theorem step_gauss_move {N : ℕ} [NeZero N] (o : Site N) :
    (Anderson2D.Grid.stdGauss (Site N)).map (fun X x => X (x + o)) =
      Anderson2D.Grid.stdGauss (Site N) := by
  unfold Anderson2D.Grid.stdGauss
  refine (Measure.pi_eq fun s hs => ?_).symm
  have m1 : Measurable fun (X : Site N → ℝ) x => X (x + o) := by fun_prop
  rw [Measure.map_apply m1 (MeasurableSet.univ_pi hs)]
  have e : (fun (X : Site N → ℝ) x => X (x + o)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun x => s (x - o) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h x
      simpa using h (x - o)
    · intro h x
      simpa using h (x + o)
  rw [e, Measure.pi_pi]
  exact Fintype.prod_equiv (Equiv.subRight o) _ _ fun x => rfl

end Laws

/-! ### Integrals over several experiments -/

section Fubini

variable {R Q Y U X : Type*} [MeasurableSpace R] [MeasurableSpace Q] [MeasurableSpace Y]
  [MeasurableSpace U] [MeasurableSpace X] {μ : Measure R} {β : Measure Q} {γ : Measure Y}
  {α : Measure U} {η : Measure X}

/-- An integral of a constant over a law of mass at most one. -/
private theorem step_const (h : μ Set.univ ≤ 1) (c : ℝ≥0∞) : ∫⁻ _, c ∂μ ≤ c := by
  rw [lintegral_const]
  exact mul_le_of_le_one_right' h

/-- The product of two laws of mass at most one. -/
private theorem step_mass (h₁ : μ Set.univ ≤ 1) (h₂ : β Set.univ ≤ 1) [SFinite β] :
    (μ.prod β) Set.univ ≤ 1 := by
  rw [← Set.univ_prod_univ, Measure.prod_prod]
  exact mul_le_one' h₁ h₂

/-- Two exceptional sets are taken out of an integral. -/
private theorem step_split (h1 : μ Set.univ ≤ 1) {G Ψ : R → ℝ≥0∞} (mΨ : Measurable Ψ) {D T : Set R}
    (mD : MeasurableSet D) (mT : MeasurableSet T) {B c₁ c₂ δ : ℝ≥0∞}
    (h : ∀ ω, G ω ≤ Ψ ω + (B * D.indicator 1 ω + (B * T.indicator 1 ω + δ))) (hD : μ D ≤ c₁)
    (hT : μ T ≤ c₂) : ∫⁻ ω, G ω ∂μ ≤ ∫⁻ ω, Ψ ω ∂μ + (B * c₁ + (B * c₂ + δ)) := by
  have m1 : Measurable (D.indicator (1 : R → ℝ≥0∞)) := measurable_one.indicator mD
  have m2 : Measurable (T.indicator (1 : R → ℝ≥0∞)) := measurable_one.indicator mT
  refine (lintegral_mono h).trans ?_
  rw [lintegral_add_left mΨ, lintegral_add_left (m1.const_mul _), lintegral_add_left
      (m2.const_mul _),
    lintegral_const_mul _ m1, lintegral_const_mul _ m2, lintegral_indicator_one mD,
    lintegral_indicator_one mT]
  gcongr
  exact step_const h1 _

/-- The mass of a set for a product law, from the masses of its sections. -/
private theorem step_prod_le [SFinite μ] [IsProbabilityMeasure γ] {C : Set (R × Y)}
    (hC : MeasurableSet C)
    {c : ℝ≥0∞} (h : ∀ y, μ {r | (r, y) ∈ C} ≤ c) : (μ.prod γ) C ≤ c := by
  rw [Measure.prod_apply_symm hC]
  refine (lintegral_mono fun y => h y).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The first experiment as one integral. -/
private theorem step_first_prod [SFinite μ] [SFinite β] [SFinite γ] {F : (R × Q) × Y → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ r, ∫⁻ y, ∫⁻ q, F ((r, q), y) ∂β ∂γ ∂μ = ∫⁻ z, F z ∂(μ.prod β).prod γ := by
  rw [lintegral_prod _ hF.aemeasurable, lintegral_prod _ (by fun_prop)]
  exact lintegral_congr fun r => lintegral_lintegral_swap (by fun_prop)

/-- A set of the last two variables of the first experiment. -/
private theorem step_first_sub [SFinite μ] [SFinite β] [SFinite γ]
    (h1 : μ Set.univ ≤ 1) {T : Set (Q × Y)}
    (hT : MeasurableSet T) : ((μ.prod β).prod γ) {ω | (ω.1.2, ω.2) ∈ T} ≤ (β.prod γ) T := by
  have mT' : MeasurableSet {ω : (R × Q) × Y | (ω.1.2, ω.2) ∈ T} := hT.preimage (by fun_prop)
  rw [← lintegral_indicator_one mT', ← step_first_prod (measurable_one.indicator mT')]
  refine (step_const h1 _).trans' (lintegral_mono fun r => le_of_eq ?_)
  rw [← lintegral_indicator_one hT, lintegral_prod_symm _
    (measurable_one.indicator hT).aemeasurable]
  exact lintegral_congr fun y => lintegral_congr fun q => rfl

/-- The second experiment as one integral. -/
private theorem step_second_prod [SFinite μ] [SFinite β] [SFinite γ] [SFinite α] [SFinite η]
    {F : (R × U × Q) × (X × Y) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r, ∫⁻ x, ∫⁻ y, ∫⁻ q, F ((r, x.1, q), (x.2, y)) ∂β ∂γ ∂α.prod η ∂μ =
      ∫⁻ z, F z ∂(μ.prod (α.prod β)).prod (η.prod γ) := by
  rw [lintegral_prod _ hF.aemeasurable, lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun r => ?_
  rw [lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun u => ?_
  have h1 : ∀ q : Q, ∫⁻ v, F ((r, u, q), v) ∂η.prod γ = ∫⁻ x, ∫⁻ y, F ((r, u, q), (x, y)) ∂γ ∂η :=
    fun q => lintegral_prod _ (by fun_prop)
  simp only [h1]
  refine (lintegral_congr fun x => lintegral_lintegral_swap (f := fun y q =>
    F ((r, u, q), (x, y))) (by fun_prop)).trans ?_
  exact lintegral_lintegral_swap (f := fun x q => ∫⁻ y, F ((r, u, q), (x, y)) ∂γ) (by fun_prop)

/-- A set of the last two variables of the second experiment. -/
private theorem step_prod_sub [IsProbabilityMeasure μ] [IsProbabilityMeasure α] [SFinite β]
    [IsProbabilityMeasure η] [SFinite γ] {T : Set (Q × Y)} (hT : MeasurableSet T) :
    ((μ.prod (α.prod β)).prod (η.prod γ)) {z | (z.1.2.2, z.2.2) ∈ T} = (β.prod γ) T := by
  have mT : Measurable (T.indicator (1 : Q × Y → ℝ≥0∞)) := measurable_one.indicator hT
  have m1 : MeasurableSet {z : (R × U × Q) × (X × Y) | (z.1.2.2, z.2.2) ∈ T} :=
    hT.preimage (by fun_prop)
  have e : ∀ z : (R × U × Q) × (X × Y), {z : (R × U × Q) × (X × Y) |
      (z.1.2.2, z.2.2) ∈ T}.indicator (1 : (R × U × Q) × (X × Y) → ℝ≥0∞) z =
        T.indicator (1 : Q × Y → ℝ≥0∞) (z.1.2.2, z.2.2) := fun z => rfl
  rw [← lintegral_indicator_one m1, lintegral_congr e, ← step_second_prod (F := fun z =>
    T.indicator (1 : Q × Y → ℝ≥0∞) (z.1.2.2, z.2.2)) (by fun_prop)]
  dsimp only
  rw [lintegral_const, measure_univ, mul_one, lintegral_const, measure_univ, mul_one,
    ← lintegral_indicator_one hT, lintegral_prod_symm _ mT.aemeasurable]

/-- The first experiment against the second one: a separate copy of some shifts, and a law of mass
one of the core. -/
private theorem step_copy {I J : Type*} [Fintype I] [Fintype J] [SFinite μ] [IsProbabilityMeasure α]
    [SFinite β] (O : I → Prop) {w : ℝ} (hw : 0 < w) {Ψ : (R × Q) × (I → ℝ) → ℝ≥0∞}
    (hΨ : Measurable Ψ) {H : R × U × Q → ℝ≥0∞} (hH : Measurable H)
    (h : ∀ r u q y, ∫⁻ t, Ψ ((r, q), step_comb O w y t)
      ∂Pins.boxLaw (fun _ : J ⊕ I => -w) (fun _ => w) ≤ H (r, u, q)) :
    ∫⁻ z, Ψ (z.1, fun i => w * z.2 i) ∂(μ.prod β).prod (cubeLaw I) ≤
      ∫⁻ z, H z ∂μ.prod (α.prod β) := by
  have hw' : Measurable fun z : (R × Q) × (I → ℝ) => (z.1, fun i => w * z.2 i) := by fun_prop
  have m1 : Measurable fun z : (R × Q) × (I → ℝ) => Ψ (z.1, fun i => w * z.2 i) := hΨ.comp hw'
  have h1 : ∀ r u q, ∫⁻ y, Ψ ((r, q), fun i => w * y i) ∂cubeLaw I ≤ H (r, u, q) := fun r u q => by
    rw [step_comb_law (J := J) O hw (g := fun y => Ψ ((r, q), y)) (by fun_prop)]
    refine (lintegral_mono fun y => h r u q y).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  rw [lintegral_prod _ m1.aemeasurable, lintegral_prod _ (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  refine lintegral_mono fun r => ?_
  rw [lintegral_prod _ (by fun_prop)]
  have h2 : ∀ c : ℝ≥0∞, c = ∫⁻ _, c ∂α := fun c => by rw [lintegral_const, measure_univ, mul_one]
  rw [h2 (∫⁻ q, ∫⁻ y, Ψ ((r, q), fun i => w * y i) ∂cubeLaw I ∂β)]
  exact lintegral_mono fun u => lintegral_mono fun q => h1 r u q

end Fubini

/-! ### Physical and literal shifts at fixed data -/

section Fields

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] {κ acc exc Cn W : ℝ} {s : TileScale}
  {p : PinTile b q} {J : Type} [Fintype J] {E w ε δ : ℝ} {mid : J → Finset (Site (b * m * q))}
  {S : PinSys (b * m * q) J}

/-- The shift at a site of the auxiliary pins is zero in the cores. -/
private theorem step_core_shift (hA : IsAux s.M E w ε δ mid S)
    (hm : ∀ i, ∀ x ∈ mid i, x ∉ coreOf b q m s.rc) (l : S.Lb) (t : J → ℝ)
    {x : Site (b * m * q)} (hx : x ∈ coreOf b q m s.rc) :
    (∑ j, if S.pos l j = x then t j else 0) = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right fun h => by
    subst h
    exact hm j _ (hA.pos_mem l j) hx

/-- The interiors of the auxiliary charts are outside the cores. -/
private theorem step_reg_strip (hA : IsAux s.M E w ε δ mid S)
    (hm : ∀ i, ∀ x ∈ mid i, x ∉ coreOf b q m s.rc) {l : S.Lb} {x : Site (b * m * q)}
    (hx : x ∈ S.reg l) : x ∉ coreOf b q m s.rc := by
  obtain ⟨j, hj⟩ := hA.reg_sub l x hx
  exact hm j x hj

/-- The field of the auxiliary pins outside the chart interiors, as a potential. -/
private theorem step_aux_off (hA : IsAux s.M E w ε δ mid S) (hM : 0 < s.M) (t : J → ℝ)
    (z : S.Lb × (Site (b * m * q) → ℝ)) {x : Site (b * m * q)} (hx : x ∉ S.reg z.1) :
    S.map t z x / Real.sqrt s.M =
      z.2 x / Real.sqrt s.M + ∑ j, if S.pos z.1 j = x then t j else 0 := by
  have h0 : Real.sqrt s.M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
  rw [hA.off t z x hx, add_div, mul_div_cancel_left₀ _ h0]

/-- The first experiment: the potentials with physical and with literal shifts agree outside the
chart interiors, and are close there. -/
private theorem step_first_close (hA : IsAux s.M E w ε δ mid S) (hM : 0 < s.M)
    (hm : ∀ i, ∀ x ∈ mid i, x ∉ coreOf b q m s.rc) (t : J → ℝ)
    (z : S.Lb × (Site (b * m * q) → ℝ)) (X : Site (b * m * q) → ℝ) :
    (∀ x ∉ S.reg z.1, splice (coreOf b q m s.rc)ᶜ (S.map t z) X x / Real.sqrt s.M =
      shiftPot s.M (splice (coreOf b q m s.rc)ᶜ z.2 X) (S.pos z.1) t x) ∧
    (SchurClose (S.reg z.1) ε (fieldMat E fun x => S.map t z x / Real.sqrt s.M)
        (fieldMat E (shiftPot s.M z.2 (S.pos z.1) t)) →
      SchurClose (S.reg z.1) ε
        (fieldMat E fun x => splice (coreOf b q m s.rc)ᶜ (S.map t z) X x / Real.sqrt s.M)
        (fieldMat E (shiftPot s.M (splice (coreOf b q m s.rc)ᶜ z.2 X) (S.pos z.1) t))) := by
  constructor
  · intro x hx
    unfold shiftPot splice
    by_cases h : x ∈ coreOf b q m s.rc
    · rw [ite_eq_right fun h' => h' h, ite_eq_right fun h' => h' h, step_core_shift hA hm _ _ h,
        add_zero]
    · rw [ite_eq_left (Set.mem_compl h), ite_eq_left (Set.mem_compl h), step_aux_off hA hM t z hx]
  · intro H
    refine step_schur_congr (fun x hx => ?_) (fun x hx => ?_) H
    · have h := step_reg_strip hA hm hx
      unfold splice
      rw [ite_eq_left (Set.mem_compl h)]
    · have h := step_reg_strip hA hm hx
      unfold shiftPot splice
      rw [ite_eq_left (Set.mem_compl h)]

/-- The shifts of the pins of the tile at a site. -/
private theorem step_pin_sum (c : Site m) (t : p.J → ℝ) (x : Site (b * m * q)) :
    (∑ j, if siteOf b q m c (p.pos j) = x then t j else 0) =
      if tileOf b q m x = c then ∑ j, (if p.pos j = tilePos b q m x then t j else 0) else 0 := by
  by_cases h : tileOf b q m x = c
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h' : p.pos j = tilePos b q m x
    · rw [ite_eq_left h', ite_eq_left (step_site_iff.2 ⟨h, h'.symm⟩)]
    · rw [ite_eq_right h', ite_eq_right fun e => h' (step_site_iff.1 e).2.symm]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => h (step_site_iff.1 h').1

open Classical in
/-- The base field of the second experiment in the tile. -/
private theorem step_base_in {c : Site m} {x : Site (b * m * q)} (h : tileOf b q m x = c) (r : ℕ)
    (w₀ : TileField (b * q)) (Y X : Site (b * m * q) → ℝ) :
    secondBase r c w₀ Y X x = if x ∈ coreOf b q m r then w₀ (tilePos b q m x) else Y x := by
  unfold secondBase putTile coreOver
  rw [ite_eq_left h, step_site_tile h]
  rfl

omit [NeZero m] in
open Classical in
/-- The base field of the second experiment outside the tile. -/
private theorem step_base_out {c : Site m} {x : Site (b * m * q)} (h : tileOf b q m x ≠ c) (r : ℕ)
    (w₀ : TileField (b * q)) (Y X : Site (b * m * q) → ℝ) :
    secondBase r c w₀ Y X x = if x ∈ coreOf b q m r then X x else Y x := by
  unfold secondBase putTile splice
  rw [ite_eq_right h]
  by_cases h' : x ∈ coreOf b q m r <;> simp [h']

/-- The second experiment: the potentials with physical and with literal shifts agree outside the
charts, and are close there when the two comparisons (29.9) [eq:P34] hold. -/
private theorem step_second_close (hP : TilePins κ acc exc Cn W s p)
    (hA : IsAux s.M s.E w ε δ mid S)
    (hm : ∀ i, ∀ x ∈ mid i, x ∉ coreOf b q m s.rc)
    (hfar : ∀ l, ∀ x ∈ S.reg l, ∀ y ∈ coreOf b q m s.rc, 2 ≤ torusDist x y) (c : Site m)
    (t₁ : p.J → ℝ) (t₂ : J → ℝ) (w₀ : p.Sk × TileField (b * q))
    (z : S.Lb × (Site (b * m * q) → ℝ)) (X : Site (b * m * q) → ℝ) :
    let phys := fun x => secondField p s.rc c t₁ w₀ (S.map t₂ z) X x / Real.sqrt s.M
    let lit := shiftPot s.M (secondBase s.rc c w₀.2 z.2 X)
      (Sum.elim (fun j => siteOf b q m c (p.pos j)) (S.pos z.1)) (Sum.elim t₁ t₂)
    (∀ x ∉ S.reg z.1 ∪ siteOf b q m c '' p.region, phys x = lit x) ∧
    (SchurClose (S.reg z.1) ε (fieldMat s.E fun x => S.map t₂ z x / Real.sqrt s.M)
        (fieldMat s.E (shiftPot s.M z.2 (S.pos z.1) t₂)) →
      p.PinsOK s acc t₁ (w₀.1, coreOver s.rc c w₀.2 (S.map t₂ z)) →
      SchurClose (S.reg z.1 ∪ siteOf b q m c '' p.region) (ε + acc) (fieldMat s.E phys)
        (fieldMat s.E lit)) := by
  classical
  intro phys lit
  have hM : 0 < s.M := hP.tile.M_pos
  have h0 : Real.sqrt s.M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
  have hlit : ∀ x, lit x = secondBase s.rc c w₀.2 z.2 X x / Real.sqrt s.M +
      ((if tileOf b q m x = c then ∑ j, (if p.pos j = tilePos b q m x then t₁ j else 0) else 0) +
        ∑ j, if S.pos z.1 j = x then t₂ j else 0) := fun x => by
    rw [← step_pin_sum]
    simp only [lit, shiftPot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rfl
  have hin : ∀ x, tileOf b q m x = c → phys x =
      p.pinMap t₁ (w₀.1, coreOver s.rc c w₀.2 (S.map t₂ z)) (tilePos b q m x) / Real.sqrt s.M :=
    fun x h => by
      simp only [phys, secondField, putTile, ite_eq_left h]
  have hoff : ∀ x, tileOf b q m x = c → tilePos b q m x ∉ p.region → phys x =
      (if x ∈ coreOf b q m s.rc then w₀.2 (tilePos b q m x) else S.map t₂ z x) / Real.sqrt s.M +
        ∑ j, if p.pos j = tilePos b q m x then t₁ j else 0 := fun x h h' => by
    rw [hin x h, hP.pin_off _ _ _ h', add_div, mul_div_cancel_left₀ _ h0]
    congr 2
    unfold coreOver
    dsimp only
    rw [step_site_tile h]
    rfl
  have hout : ∀ x, tileOf b q m x ≠ c → phys x =
      (if x ∈ coreOf b q m s.rc then X x else S.map t₂ z x) / Real.sqrt s.M := fun x h => by
    simp only [phys, secondField, putTile, ite_eq_right h, splice]
    by_cases h' : x ∈ coreOf b q m s.rc <;> simp [h']
  have hpos : ∀ x, x ∉ coreOf b q m s.rc →
      (∑ j, if p.pos j = tilePos b q m x then t₁ j else 0) = 0 := fun x hx =>
    Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hx (by
      have h1 := hP.pos_core j
      rw [h] at h1
      exact h1)
  -- the strip
  have hs : ∀ x, x ∉ coreOf b q m s.rc → phys x = S.map t₂ z x / Real.sqrt s.M ∧
      lit x = shiftPot s.M z.2 (S.pos z.1) t₂ x := fun x hx => by
    have h1 : tileOf b q m x = c → tilePos b q m x ∉ p.region := fun _ h =>
      hx (hP.region_core.1 h)
    rw [hlit, hpos x hx, ite_self, zero_add]
    by_cases h : tileOf b q m x = c
    · rw [hoff x h (h1 h), hpos x hx, add_zero, step_base_in h, ite_eq_right hx, ite_eq_right hx]
      exact ⟨rfl, rfl⟩
    · rw [hout x h, step_base_out h, ite_eq_right hx, ite_eq_right hx]
      exact ⟨rfl, rfl⟩
  refine ⟨fun x hx => ?_, fun H₁ H₂ => ?_⟩
  · rw [Set.mem_union, not_or] at hx
    obtain ⟨hx1, hx2⟩ := hx
    by_cases h : x ∈ coreOf b q m s.rc
    · rw [hlit, step_core_shift hA hm _ _ h, add_zero]
      by_cases hc : tileOf b q m x = c
      · rw [hoff x hc fun h' => hx2 ⟨_, h', step_site_tile hc⟩, step_base_in hc, ite_eq_left h,
          ite_eq_left h, ite_eq_left hc]
      · rw [hout x hc, step_base_out hc, ite_eq_left h, ite_eq_left h, ite_eq_right hc, add_zero]
    · rw [(hs x h).1, (hs x h).2, step_aux_off hA hM t₂ z hx1]
      rfl
  · refine schur_union (fun x hx y hy => ?_) ?_ ?_
    · obtain ⟨i, hi, rfl⟩ := hy
      have hy : siteOf b q m c i ∈ coreOf b q m s.rc := by
        change tilePos b q m (siteOf b q m c i) ∈ tileSquare b q s.rc
        rw [step_tilePos]
        exact hP.region_core.1 hi
      have h1 := hfar _ x hx _ hy
      have h2 : 2 ≤ torusDist (siteOf b q m c i) x := by rwa [step_comm]
      exact ⟨(step_mat_far (E := s.E) (v := phys) h1).1, (step_mat_far h1).2, (step_mat_far h2).2,
        (step_mat_far h1).2, (step_mat_far h2).2⟩
    · refine step_schur_congr (fun x hx => ?_) (fun x hx => ?_) H₁
      · exact (hs x (step_reg_strip hA hm hx)).1.symm
      · exact (hs x (step_reg_strip hA hm hx)).2.symm
    · refine pinsOK_torus hP.tile.room hP.region_core.1 H₂ c (fun i hi => ?_) fun i hi => ?_
      · rw [hin _ (step_tileOf c i), step_tilePos]
      · have hc : siteOf b q m c i ∈ coreOf b q m s.rc := by
          change tilePos b q m (siteOf b q m c i) ∈ tileSquare b q s.rc
          rw [step_tilePos]
          exact hP.region_core.1 hi
        rw [hlit, step_core_shift hA hm _ _ hc, add_zero, step_base_in (step_tileOf c i),
          ite_eq_left hc, ite_eq_left (step_tileOf c i), step_tilePos]
        have h1 : tileHop (b * q) i i = 0 := by simp [tileHop]
        have h2 : coreOver s.rc c w₀.2 (S.map t₂ z) i = w₀.2 i := by
          unfold coreOver
          rw [ite_eq_left (hP.region_core.1 hi)]
        simp only [PinTile.ideal, siteMat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, Matrix.one_apply_eq, h1, h2, smul_eq_mul]
        ring

end Fields

/-! ### The transfer at the centre of a tile -/

section Transfer

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- The cells of the square of radius `75 √κ` about the centre of the tile `c`: the cells `core` of
the core and the cells `cell` of ring and gap, moved to the centre `0`. -/
def step_cells {J I : Type} (c : Site m) (core : J → Finset (Site (b * m * q)))
    (cell : I → Finset (Site (b * m * q))) : J ⊕ I → Finset (Site (b * m * q)) :=
  Sum.elim (fun j => moveSet (centreSite b q m c) (core j))
    fun i => moveSet (centreSite b q m c) (cell i)

/-- The strengths vanish within the radius `80 √κ`, except at the centre. -/
private theorem step_str_near {h L ρ κ : ℝ} {rc : ℕ} (hf : TileFrame κ h ρ b q rc) (hL : 0 < L)
    (hLκ : L = Real.sqrt κ) {c : Site m} {pr : Site (b * m * q) → ℝ} {x₀ : Site (b * m * q)}
    (hs : IsFarSource h L (centreSite b q m c) pr x₀) (σ : ℝ) (z : Site m → Fin 3)
    {x : Site (b * m * q)} (hx : sdist h x (centreSite b q m c) < 80 * L)
    (hx0 : x ≠ centreSite b q m c) : markStr b q σ pr z x = 0 := by
  rw [step_str_off, hs.probe x hx]
  rintro c' rfl
  have hc : c' ≠ c := fun h => hx0 (by rw [h])
  have h1 := step_ctr_dist (b := b) (q := q) hc
  have h2 : h * (b * q : ℕ) ≤ sdist h (centreSite b q m c') (centreSite b q m c) := by
    unfold sdist
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hf.mesh.1.le
  have h3 := hf.pitch.1
  rw [← hLκ] at h3
  linarith

/-- The transfer of §51.3 [sub:screen-3] at the centre of a tile, for fixed statuses, labels and
fields and for a fixed copy `y` of the shifts in the gap. -/
private theorem step_transfer : ∀ Cg Cn : ℝ, 1 ≤ Cg → 7 ≤ Cn → ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W →
    ∀ C₃ D η : ℝ, 0 ≤ C₃ → 0 ≤ D → 0 < η → ∃ u₀ : ℝ, ∀ (κ ρ : ℝ) (b q m : ℕ) [NeZero b] [NeZero q]
    [NeZero m] (s : TileScale) (p : PinTile b q) (J : Type) [Fintype J]
    (core : p.J → Finset (Site (b * m * q))) (cell : J → Finset (Site (b * m * q)))
    (pos : J → Site (b * m * q)) (c : Site m), u₀ ≤ κ → κ ≤ s.M → Real.log s.M ≤ 2 * Cn * κ →
    let h := Real.sqrt (κ / s.M)
    TileFrame κ h ρ b q s.rc →
    let o := centreSite b q m c
    let posA := Sum.elim (fun j => siteOf b q m c (p.pos j)) pos
    IsLayout κ Cn h ρ (step_cells c core cell) (fun k => posA k - o) →
    (∀ j, p.pos j ∈ tileSquare b q s.rc) → ∀ (w₀ : TileField (b * q)) (Y X : Site (b * m * q) → ℝ),
    GuardOK Cg 1 h {x | ∃ k, x ∈ step_cells c core cell k}
      (guardV h κ (4 - s.E) fun x => secondBase s.rc c w₀ Y X (x + o)) →
    ∀ (pr : Site (b * m * q) → ℝ) (x₀ : Site (b * m * q)), IsFarSource h (Real.sqrt κ) o pr x₀ →
    0 < s.p → s.p ≤ 1 → 2 * s.p ≤ κ ^ (-W) → ∀ (ι : Type) (mid : ι → Finset (Site (b * m * q)))
    (β₁ β₂ : Site (b * m * q) → ℝ), IsPiece h ρ (Real.sqrt κ) mid o β₁ β₂ →
    (∀ i, ∃ k, pos i ∈ mid k) → ∀ (z : Site m → Fin 3) (y : J → ℝ),
    let O := fun i => IsOuter κ h (step_cells c core cell) (Sum.inr i)
    let μ := Pins.boxLaw (fun _ : p.J ⊕ J => -(κ ^ (-W))) fun _ => κ ^ (-W)
    let v₁ := fun t : p.J ⊕ J → ℝ =>
      shiftPot s.M (splice (coreOf b q m s.rc)ᶜ Y X) pos (step_comb O (κ ^ (-W)) y t)
    let v₂ := fun t => shiftPot s.M (secondBase s.rc c w₀ Y X) posA t
    let a₁ := markStr b q s.p pr z
    let a₂ := markStr b q s.p pr (Function.update z c 1)
    let R := Real.exp (C₃ * κ)
    ∫⁻ t, {t | HasCap s.E R (v₁ t) a₁}.indicator
        (fun t => ENNReal.ofReal |bondCur β₁ β₂ (srcCol s.E (v₁ t) a₁ x₀)|) t ∂μ ≤
      ENNReal.ofReal (Real.exp (η * κ ^ (0.9 : ℝ))) *
        (∫⁻ t, ENNReal.ofReal (‖srcCol s.E (v₂ t) a₂ x₀ o‖ ^ 2) ∂μ +
          ENNReal.ofReal s.p⁻¹ * μ {t | ¬ HasCap s.E R (v₂ t) a₂}) +
        ENNReal.ofReal (Real.exp (-(D * κ))) := by
  classical
  intro Cg Cn hCg hCn
  obtain ⟨W₀, H⟩ := ideal_transfer Cg Cn hCg hCn
  refine ⟨W₀, fun W hW C₃ D η hC₃ hD hη => ?_⟩
  obtain ⟨u₀, H⟩ := H W hW C₃ D η hC₃ hD hη
  refine ⟨max u₀ 16, ?_⟩
  intro κ ρ b q m _ _ _ s p J _ core cell pos c hκ hκM hlog h hf o posA hL hpos w₀ Y X hG pr x₀ hs
    hσ hσ1 hσW ι mid β₁ β₂ hβ hmid z y O μ v₁ v₂ a₁ a₂ R
  obtain ⟨hκ0, hκ1⟩ := max_le_iff.1 hκ
  have k0 : 0 < κ := by linarith
  have hM : 0 < s.M := by linarith
  have hh : 0 < h := hf.mesh.1
  have hh1 : h ≤ 1 := hf.mesh.2
  have L1 : 4 ≤ Real.sqrt κ := Real.le_sqrt_of_sq_le (by linarith)
  have L0 : 0 < Real.sqrt κ := by linarith
  have h0 : Real.sqrt s.M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
  -- the core is inside the radius `20 √κ`
  have hcore : ∀ i ∈ tileSquare b q s.rc, sdist h (siteOf b q m c i) o < 20 * Real.sqrt κ :=
    fun i hi => by
      have h1 : (torusDist (siteOf b q m c i) o : ℝ) ≤ s.rc := by
        exact_mod_cast step_core_dist c hi
      have h2 := mul_le_mul_of_nonneg_left h1 hh.le
      have h3 := hf.core.2
      unfold sdist
      linarith
  have hso : ∀ x, sdist h x 0 = sdist h (x + o) o := fun x => step_sd_add h x o
  have a0 : a₂ (0 + o) = s.p := by
    rw [zero_add]
    simp only [a₂, o]
    rw [step_str_ctr, Function.update_self, ite_eq_left rfl, hs.probe _ (by
      rw [step_sd_self]; positivity), add_zero]
  set X₁ : Site (b * m * q) → ℝ := fun x => splice (coreOf b q m s.rc)ᶜ Y X (x + o) +
    Real.sqrt s.M * ∑ i, (if pos i = x + o then (if O i then 0 else κ ^ (-W) * y i) else 0) with hX₁
  have key := H κ s.M s.E ρ (b * m * q) (p.J ⊕ J) (step_cells c core cell) (fun k => posA k - o) ι
    (fun i => moveSet o (mid i)) X₁ (fun x => secondBase s.rc c w₀ Y X (x + o))
    (fun x => a₁ (x + o)) (fun x => a₂ (x + o)) (fun x => β₁ (x + o)) (fun x => β₂ (x + o))
    (x₀ - o) hκ0 hκM hlog hL hG ?_ ?_ ?_ ?_ ?_ ?_ (step_piece_move hβ) ?_
  · have e₁ : ∀ t, shiftPot s.M X₁ (fun k => posA k - o)
        (outerPins κ (Real.sqrt (κ / s.M)) (step_cells c core cell) t) =
        fun x => v₁ t (x + o) := fun t => by
      funext x
      have h1 : ∀ j, (if posA (Sum.inl j) - o = x then
          outerPins κ (Real.sqrt (κ / s.M)) (step_cells c core cell) t (Sum.inl j) else 0) = 0 :=
              fun j => by
        refine ite_eq_right_iff.2 fun _ => ite_eq_right fun hO => ?_
        have h2 := hO _ (hL.pin (Sum.inl j)).1
        rw [step_sd_sub] at h2
        exact absurd (hcore _ (hpos j)) (not_lt.2 h2)
      have h2 : ∀ i, (if posA (Sum.inr i) - o = x then
          outerPins κ (Real.sqrt (κ / s.M)) (step_cells c core cell) t (Sum.inr i) else 0) =
          if pos i = x + o then (if O i then t (Sum.inr i) else 0) else 0 := fun i => by
        simp only [posA, Sum.elim_inr, sub_eq_iff_eq_add, outerPins, O]
        rfl
      simp only [shiftPot, v₁, Fintype.sum_sum_type, h1, h2, Finset.sum_const_zero, zero_add, hX₁]
      rw [add_div, mul_div_cancel_left₀ _ h0, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold step_comb
      split_ifs <;> simp
    have e₂ : ∀ t, shiftPot s.M (fun x => secondBase s.rc c w₀ Y X (x + o))
        (fun k => posA k - o) t =
        fun x => v₂ t (x + o) := fun t => funext fun x => step_shift_move _ _ _ _ _ _
    have c₁ := fun t => srcCol_shift s.E (v₁ t) a₁ x₀ o 0 β₁ β₂ (Real.exp (C₃ * κ))
    have c₂ := fun t => srcCol_shift s.E (v₂ t) a₂ x₀ o 0 β₁ β₂ (Real.exp (C₃ * κ))
    simp only [e₁, e₂, (c₁ _).2.1, (c₁ _).2.2, (c₂ _).1, (c₂ _).2.2, a0] at key
    rw [zero_add] at key
    exact key
  · intro x hx
    rw [hso] at hx
    have hxc : ∀ i ∈ tileSquare b q s.rc, siteOf b q m c i ≠ x + o := fun i hi e => by
      have h1 := hcore i hi
      rw [e] at h1
      linarith
    refine ⟨?_, ?_⟩
    · have h1 : ∑ i, (if pos i = x + o then (if O i then 0 else κ ^ (-W) * y i) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun e => ite_eq_left ?_
        rcases hL.align (Sum.inr i) with h2 | h2
        · have h3 := h2 _ (hL.pin (Sum.inr i)).1
          rw [step_sd_sub] at h3
          simp only [posA, Sum.elim_inr, e] at h3
          linarith
        · exact h2
      simp only [hX₁, h1, mul_zero, add_zero]
      by_cases hc : tileOf b q m (x + o) = c
      · have h2 : x + o ∉ coreOf b q m s.rc := fun h3 => hxc _ h3 (step_site_tile hc)
        rw [step_base_in hc, ite_eq_right h2]
        unfold splice
        rw [ite_eq_left (Set.mem_compl h2)]
      · rw [step_base_out hc]
        unfold splice
        by_cases h3 : x + o ∈ coreOf b q m s.rc <;> simp [h3]
    · refine (step_str_update _ _ _ _ _ fun e => ?_).symm
      rw [e, step_sd_self] at hx
      linarith
  · exact fun x => ⟨(step_str_bound ⟨hσ.le, hσ1⟩ hs.size _ _).1,
      step_str_bound ⟨hσ.le, hσ1⟩ hs.size _ _⟩
  · intro k x hx hx0
    refine step_str_near hf L0 rfl hs _ _ ?_ fun e => hx0 (add_eq_right.1 e)
    rw [← hso]
    have := hL.upper k x hx
    linarith
  · exact a0 ▸ hσ
  · exact a0 ▸ hσW
  · rw [step_sd_sub]
    exact hs.source
  · rintro (j | i) hO
    · have h2 := hO _ (hL.pin (Sum.inl j)).1
      rw [step_sd_sub] at h2
      exact absurd (hcore _ (hpos j)) (not_lt.2 h2)
    · obtain ⟨k, hk⟩ := hmid i
      refine ⟨k, step_mem_move.2 ?_⟩
      simpa [posA] using hk

end Transfer

/-! ### The two experiments at fixed data -/

section Points

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] {κ acc exc Cn W : ℝ} {s : TileScale}
  {p : PinTile b q} {J : Type} [Fintype J] {w ε δ h L R : ℝ} {mid : J → Finset (Site (b * m * q))}
  {S : PinSys (b * m * q) J} {c : Site m} {pr : Site (b * m * q) → ℝ} {x₀ : Site (b * m * q)}

/-- The strengths vanish in the chart interiors of the auxiliary pins. -/
private theorem step_reg_str (hA : IsAux s.M s.E w ε δ mid S)
    (hin : ∀ i, ∀ x ∈ mid i, x ∉ coreOf b q m s.rc ∧ sdist h x (centreSite b q m c) < 80 * L)
    (hs : IsFarSource h L (centreSite b q m c) pr x₀) (z : Site m → Fin 3) {l : S.Lb}
    {x : Site (b * m * q)} (hx : x ∈ S.reg l) :
    markStr b q s.p pr z x = 0 ∧ x ≠ x₀ ∧ x ≠ centreSite b q m c := by
  obtain ⟨j, hj⟩ := hA.reg_sub l x hx
  obtain ⟨h1, h2⟩ := hin j x hj
  have h3 : ∀ c', x ≠ centreSite b q m c' := fun c' e => h1 (by
    rw [e]
    change tilePos b q m (centreSite b q m c') ∈ tileSquare b q s.rc
    rw [(step_ctr_pos c').2]
    simp [tileSquare])
  refine ⟨?_, ?_, h3 c⟩
  · rw [step_str_off h3, hs.probe x h2]
  · rintro rfl
    exact absurd hs.source (not_le.2 h2)

/-- The first experiment: the currents for the physical and for the literal shifts. -/
private theorem step_first_point (hA : IsAux s.M s.E w ε δ mid S) (hM : 0 < s.M) (hε : 0 ≤ ε)
    (hin : ∀ i, ∀ x ∈ mid i, x ∉ coreOf b q m s.rc ∧ sdist h x (centreSite b q m c) < 80 * L)
    (hs : IsFarSource h L (centreSite b q m c) pr x₀) (hσ : 0 ≤ s.p ∧ s.p ≤ 1)
    {β₁ β₂ : Site (b * m * q) → ℝ} (hβ : ∀ x, |β₁ x| ≤ 1 ∧ |β₂ x| ≤ 1)
    (h₁ : ∀ l x, β₁ x ≠ 0 → x ∉ S.reg l ∧ x + (1, 0) ∉ S.reg l)
    (h₂ : ∀ l x, β₂ x ≠ 0 → x ∉ S.reg l ∧ x + (0, 1) ∉ S.reg l) (hR : 0 ≤ R)
    (hRε : R * ε ≤ 1 / 2) (z : Site m → Fin 3) (t : J → ℝ) (y : S.Lb × (Site (b * m * q) → ℝ))
    (X : Site (b * m * q) → ℝ)
    (hc : HasCap s.E R (shiftPot s.M (splice (coreOf b q m s.rc)ᶜ y.2 X) (S.pos y.1) t)
      (markStr b q s.p pr z))
    (hS : SchurClose (S.reg y.1) ε (fieldMat s.E fun x => S.map t y x / Real.sqrt s.M)
        (fieldMat s.E (shiftPot s.M y.2 (S.pos y.1) t))) :
    |bondCur β₁ β₂ (srcCol s.E
        (fun x => splice (coreOf b q m s.rc)ᶜ (S.map t y) X x / Real.sqrt s.M)
        (markStr b q s.p pr z) x₀)| ≤
      |bondCur β₁ β₂ (srcCol s.E (shiftPot s.M (splice (coreOf b q m s.rc)ᶜ y.2 X) (S.pos y.1) t)
        (markStr b q s.p pr z) x₀)| + 27 * ((b * m * q : ℕ) : ℝ) ^ 2 * R ^ 3 * ε := by
  obtain ⟨e₁, e₂⟩ := step_first_close hA hM (fun i x hx => (hin i x hx).1) t y X
  have ha : markStr b q s.p pr z x₀ ≤ 2 := (step_str_bound hσ hs.size z x₀).2
  have hz := fun {x} (hx : x ∈ S.reg y.1) => step_reg_str (z := z) hA hin hs hx
  have hcl : ∀ x ∈ (S.reg y.1)ᶜ,
      ‖srcCol s.E (shiftPot s.M (splice (coreOf b q m s.rc)ᶜ y.2 X) (S.pos y.1) t)
          (markStr b q s.p pr z) x₀ x -
        srcCol s.E (fun x => splice (coreOf b q m s.rc)ᶜ (S.map t y) X x / Real.sqrt s.M)
          (markStr b q s.p pr z) x₀ x‖ ≤ 3 * R ^ 2 * ε := fun x hx =>
    step_col_close (fun x hx => (e₁ x hx).symm) (fun x hx => (hz hx).1) (step_schur_symm (e₂ hS))
      hc hRε (fun h => (hz h).2.1 rfl) ha hx
  have key := step_cur_close (G := (S.reg y.1)ᶜ) hβ (A := 3 / 2 * R) (δ := 3 * R ^ 2 * ε)
    (by positivity) (by positivity) (by nlinarith) (fun x hx => h₁ y.1 x hx)
    (fun x hx => h₂ y.1 x hx) (fun x _ => step_col_le hc ha x) hcl
  have h3 := abs_sub_abs_le_abs_sub
    (bondCur β₁ β₂ (srcCol s.E
        (fun x => splice (coreOf b q m s.rc)ᶜ (S.map t y) X x / Real.sqrt s.M)
        (markStr b q s.p pr z) x₀))
    (bondCur β₁ β₂ (srcCol s.E (shiftPot s.M (splice (coreOf b q m s.rc)ᶜ y.2 X) (S.pos y.1) t)
        (markStr b q s.p pr z) x₀))
  rw [abs_sub_comm] at h3
  have e : 6 * ((b * m * q : ℕ) : ℝ) ^ 2 * (3 / 2 * R) * (3 * R ^ 2 * ε) =
      27 * ((b * m * q : ℕ) : ℝ) ^ 2 * R ^ 3 * ε := by ring
  linarith

/-- The bound of the column at a marked centre by the absorbed power. -/
private theorem step_ctr_le (hs : IsFarSource h L (centreSite b q m c) pr x₀) (hL : 0 < L)
    (hσ : 0 < s.p ∧ s.p ≤ 1) (v : Site (b * m * q) → ℝ) (z : Site m → Fin 3) (hz : z c = 1) :
    markStr b q s.p pr z (centreSite b q m c) = s.p ∧
      ‖srcCol s.E v (markStr b q s.p pr z) x₀ (centreSite b q m c)‖ ^ 2 ≤ s.p⁻¹ := by
  have h1 : markStr b q s.p pr z (centreSite b q m c) = s.p := by
    rw [step_str_ctr, ite_eq_left hz, hs.probe _ (by rw [step_sd_self]; positivity), add_zero]
  refine ⟨h1, ?_⟩
  have ha := fun x => (step_str_bound ⟨hσ.1.le, hσ.2⟩ hs.size z x).1
  have h2 := absorbed_le_one s.E v ha x₀
  have h3 := (Finset.single_le_sum (f := fun y => markStr b q s.p pr z y *
    ‖srcCol s.E v (markStr b q s.p pr z) x₀ y‖ ^ 2) (fun y _ => mul_nonneg (ha y) (sq_nonneg _))
    (Finset.mem_univ (centreSite b q m c))).trans h2
  rw [h1] at h3
  rwa [inv_eq_one_div, le_div_iff₀ hσ.1, mul_comm]

/-- The second experiment: the columns at the centre for the literal and for the physical
shifts. -/
private theorem step_second_point (hP : TilePins κ acc exc Cn W s p)
    (hA : IsAux s.M s.E w ε δ mid S)
    (hin : ∀ i, ∀ x ∈ mid i, x ∉ coreOf b q m s.rc ∧ sdist h x (centreSite b q m c) < 80 * L)
    (hfar : ∀ l, ∀ x ∈ S.reg l, ∀ y ∈ coreOf b q m s.rc, 2 ≤ torusDist x y)
    (hcore : ∀ i ∈ tileSquare b q s.rc,
      sdist h (siteOf b q m c i) (centreSite b q m c) < 80 * L)
    (hs : IsFarSource h L (centreSite b q m c) pr x₀) (hσ : 0 ≤ s.p ∧ s.p ≤ 1)
    (hRε : R * (ε + acc) ≤ 1 / 2) (z : Site m → Fin 3) (t₁ : p.J → ℝ) (t₂ : J → ℝ)
    (w₀ : p.Sk × TileField (b * q)) (y : S.Lb × (Site (b * m * q) → ℝ))
    (X : Site (b * m * q) → ℝ)
    (hc : HasCap s.E R (shiftPot s.M (secondBase s.rc c w₀.2 y.2 X)
      (Sum.elim (fun j => siteOf b q m c (p.pos j)) (S.pos y.1)) (Sum.elim t₁ t₂))
      (markStr b q s.p pr z))
    (hS : SchurClose (S.reg y.1) ε (fieldMat s.E fun x => S.map t₂ y x / Real.sqrt s.M)
        (fieldMat s.E (shiftPot s.M y.2 (S.pos y.1) t₂)))
    (hO : p.PinsOK s acc t₁ (w₀.1, coreOver s.rc c w₀.2 (S.map t₂ y))) :
    ‖srcCol s.E (shiftPot s.M (secondBase s.rc c w₀.2 y.2 X)
        (Sum.elim (fun j => siteOf b q m c (p.pos j)) (S.pos y.1)) (Sum.elim t₁ t₂))
        (markStr b q s.p pr z) x₀ (centreSite b q m c)‖ ^ 2 ≤
      2 * ‖srcCol s.E (fun x => secondField p s.rc c t₁ w₀ (S.map t₂ y) X x / Real.sqrt s.M)
        (markStr b q s.p pr z) x₀ (centreSite b q m c)‖ ^ 2 +
        2 * (3 * R ^ 2 * (ε + acc)) ^ 2 := by
  obtain ⟨e₁, e₂⟩ := step_second_close hP hA (fun i x hx => (hin i x hx).1) hfar c t₁ t₂ w₀ y X
  have ha : markStr b q s.p pr z x₀ ≤ 2 := (step_str_bound hσ hs.size z x₀).2
  have hz : ∀ x ∈ S.reg y.1 ∪ siteOf b q m c '' p.region, markStr b q s.p pr z x = 0 ∧ x ≠ x₀ ∧
      x ≠ centreSite b q m c := by
    rintro x (hx | ⟨i, hi, rfl⟩)
    · exact step_reg_str hA hin hs z hx
    · have h1 := hcore i (hP.region_core.1 hi)
      have h2 : ∀ c', siteOf b q m c i ≠ centreSite b q m c' := fun c' e => by
        have h3 : tilePos b q m (siteOf b q m c i) = tileCtr b q := by
          rw [e, (step_ctr_pos c').2]
        rw [step_tilePos] at h3
        exact hP.region_core.2 (h3 ▸ hi)
      refine ⟨by rw [step_str_off h2, hs.probe _ h1], fun e => ?_, h2 c⟩
      rw [e] at h1
      exact absurd hs.source (not_le.2 h1)
  have key := step_col_close (fun x hx => (e₁ x hx).symm) (fun x hx => (hz x hx).1)
    (step_schur_symm (e₂ hS hO)) hc hRε (fun h => (hz _ h).2.1 rfl) ha
    (y := centreSite b q m c) fun h => (hz _ h).2.2 rfl
  set u := srcCol s.E (shiftPot s.M (secondBase s.rc c w₀.2 y.2 X)
        (Sum.elim (fun j => siteOf b q m c (p.pos j)) (S.pos y.1)) (Sum.elim t₁ t₂))
        (markStr b q s.p pr z) x₀ (centreSite b q m c)
  set v := srcCol s.E (fun x => secondField p s.rc c t₁ w₀ (S.map t₂ y) X x / Real.sqrt s.M)
        (markStr b q s.p pr z) x₀ (centreSite b q m c)
  have h1 : ‖u‖ ≤ ‖v‖ + 3 * R ^ 2 * (ε + acc) := by
    have := norm_sub_norm_le u v
    linarith
  calc ‖u‖ ^ 2 ≤ (‖v‖ + 3 * R ^ 2 * (ε + acc)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := by nlinarith [sq_nonneg (‖v‖ - 3 * R ^ 2 * (ε + acc))]

end Points

/-! ### The two experiments as integrals -/

section Measurable

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- The field with literal shifts is measurable. -/
private theorem step_meas_shift {α κ : Type*} [MeasurableSpace α] [Fintype κ] {N : ℕ} [NeZero N]
    (M : ℝ)
    {X : α → Site N → ℝ} {pos : α → κ → Site N} {t : α → κ → ℝ} (hX : Measurable X)
    (hpos : ∀ j x, MeasurableSet {r | pos r j = x}) (ht : Measurable t) :
    Measurable fun r => shiftPot M (X r) (pos r) (t r) := by
  refine Measurable.of_eval fun x => ?_
  unfold shiftPot
  refine (((measurable_pi_apply x).comp hX).div_const _).add (Finset.measurable_sum _ fun j _ => ?_)
  exact Measurable.ite (hpos j x) ((measurable_pi_apply j).comp ht) measurable_const

/-- The modulus of a measurable function is measurable. -/
private theorem step_meas_abs {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    Measurable fun r => |f r| := continuous_abs.measurable.comp hf

/-- The potential of a measurable field is measurable. -/
private theorem step_meas_div {α : Type*} [MeasurableSpace α] {N : ℕ} (a : ℝ) {X : α → Site N → ℝ}
    (hX : Measurable X) : Measurable fun r x => X r x / a :=
  Measurable.of_eval fun x => ((measurable_pi_apply x).comp hX).div_const _

/-- The splice of two measurable fields. -/
private theorem step_meas_splice {α : Type*} [MeasurableSpace α] {N : ℕ} (A : Set (Site N))
    {Y X : α → Site N → ℝ} (hY : Measurable Y) (hX : Measurable X) :
    Measurable fun r => splice A (Y r) (X r) := by
  refine Measurable.of_eval fun x => ?_
  unfold splice
  split_ifs
  exacts [(measurable_pi_apply x).comp hY, (measurable_pi_apply x).comp hX]

omit [NeZero m] in
/-- The base field of the second experiment is measurable. -/
private theorem step_meas_base {α : Type*} [MeasurableSpace α] (r : ℕ) (c : Site m)
    {w : α → TileField (b * q)} {Y X : α → Site (b * m * q) → ℝ} (hw : Measurable w)
    (hY : Measurable Y) (hX : Measurable X) :
    Measurable fun a => secondBase r c (w a) (Y a) (X a) := by
  refine Measurable.of_eval fun x => ?_
  unfold secondBase putTile coreOver splice
  split_ifs
  exacts [(measurable_pi_apply _).comp hw, (measurable_pi_apply _).comp hY,
    (measurable_pi_apply _).comp hY, (measurable_pi_apply _).comp hX]

omit [NeZero m] in
/-- The tile field with a measurable strip is measurable. -/
private theorem step_meas_over {α : Type*} [MeasurableSpace α] (r : ℕ) (c : Site m)
    {w : α → TileField (b * q)} {Y : α → Site (b * m * q) → ℝ} (hw : Measurable w)
    (hY : Measurable Y) : Measurable fun a => coreOver r c (w a) (Y a) := by
  refine Measurable.of_eval fun x => ?_
  unfold coreOver
  split_ifs
  exacts [(measurable_pi_apply _).comp hw, (measurable_pi_apply _).comp hY]

/-- The strengths are measurable functions of the statuses. -/
private theorem step_meas_str {α : Type*} [MeasurableSpace α] (σ : ℝ) (pr : Site (b * m * q) → ℝ)
    {z : α → Site m → Fin 3} (hz : Measurable z) : Measurable fun a => markStr b q σ pr (z a) :=
  (measurable_of_finite fun z : Site m → Fin 3 => markStr b q σ pr z).comp hz

/-- The uniform variables of a cube are at most one. -/
private theorem step_cube_le (κ : Type) [Fintype κ] : ∀ᵐ t ∂cubeLaw κ, ∀ j, |t j| ≤ 1 := by
  refine ae_all_iff.2 fun j => ?_
  have h1 : ∀ᵐ x ∂jitter, |x| ≤ 1 := by
    unfold jitter
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact abs_le.2 hx
  have h2 : IsProbabilityMeasure jitter := ⟨by
    rw [jitter, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  exact (measurePreserving_eval (fun _ : κ => jitter) j).quasiMeasurePreserving.ae h1

end Measurable

section First

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] {s : TileScale} {p : PinTile b q}
  {ν : Measure ℝ} {J : Type} [Fintype J] {w ε δ h L : ℝ} {mid : J → Finset (Site (b * m * q))}
  {S : PinSys (b * m * q) J} {c : Site m} {pr : Site (b * m * q) → ℝ} {x₀ : Site (b * m * q)}

/-- The auxiliary base law has mass at most one. -/
private theorem step_base_mass (hA : IsAux s.M s.E w ε δ mid S) : S.base Set.univ ≤ 1 := by
  have := hA.prob
  have : IsProbabilityMeasure (Anderson2D.Grid.stdGauss (Site (b * m * q))) := by
    unfold Anderson2D.Grid.stdGauss
    infer_instance
  have h1 : S.base ≤ S.lab.prod (Anderson2D.Grid.stdGauss (Site (b * m * q))) := by
    refine Measure.le_iff.2 fun A hA' => ?_
    rw [PinSys.base, withDensity_apply _ hA']
    refine (lintegral_mono fun q => hA.dens_le q).trans ?_
    rw [lintegral_one, Measure.restrict_apply_univ]
  exact (h1 _).trans measure_univ.le

/-- The literal field of the first experiment. -/
def step_lit₁ (s : TileScale) (S : PinSys (b * m * q) J)
    (ω : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × (S.Lb × (Site (b * m * q) → ℝ))) ×
      (J → ℝ)) : Site (b * m * q) → ℝ :=
  shiftPot s.M (splice (coreOf b q m s.rc)ᶜ ω.1.2.2 ω.1.1.2) (S.pos ω.1.2.1) ω.2

/-- The literal field of the first experiment is measurable. -/
private theorem step_meas_lit₁ (hA : IsAux s.M s.E w ε δ mid S) :
    Measurable (step_lit₁ (b := b) (q := q) (m := m) s S) := by
  refine step_meas_shift s.M (step_meas_splice _ (by fun_prop) (by fun_prop)) (fun j x => ?_)
    (by fun_prop)
  exact (hA.meas_pos j x).preimage (f := fun ω : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
    (S.Lb × (Site (b * m * q) → ℝ))) × (J → ℝ) => ω.1.2.1) (by fun_prop)

/-- The probability that the cap fails in the first experiment, at fixed shifts. -/
private theorem step_first_cap (hP : p.toTile.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hr : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : IsAux s.M s.E w ε δ mid S) (hM : 0 < s.M)
    (hσ : 0 ≤ s.p ∧ s.p ≤ 1) (hpr : ∀ x, 0 ≤ pr x ∧ pr x ≤ 1) (C₃ κ : ℝ) (y : J → ℝ) :
    ((markField p.toTile s ν m).prod S.base) {r | ¬ HasCap s.E (Real.exp (C₃ * κ))
        (step_lit₁ s S (r, y)) (markStr b q s.p pr r.1.1)} ≤
      ENNReal.ofReal (4 * ((b * m * q : ℕ) : ℝ) ^ 2 * (Real.sqrt (Real.pi / 2) * Real.sqrt s.M) *
        (3 / 2) * Real.exp (-(C₃ * κ))) := by
  set f : ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × (S.Lb × (Site (b * m * q) → ℝ)) →
      ((Site m → Fin 3) × S.Lb) × (Site (b * m * q) → ℝ) :=
    fun r => ((r.1.1, r.2.1), splice (coreOf b q m s.rc)ᶜ r.2.2 r.1.2) with hf
  have mf : Measurable f := by
    refine Measurable.prodMk (by fun_prop) (step_meas_splice _ (by fun_prop) (by fun_prop))
  have key := torus_cap (E := s.E) (C := C₃) (u := κ) (Λ := 3 / 2) hM (by norm_num)
    (μ := ((markField p.toTile s ν m).prod S.base).map f)
    (fun θ x => ∑ j, if S.pos θ.2 j = x then y j else 0) (fun θ => markStr b q s.p pr θ.1)
    (fun x => Finset.measurable_sum _ fun j _ => Measurable.ite
      ((hA.meas_pos j x).preimage measurable_snd) measurable_const measurable_const)
    (fun x => (measurable_pi_apply x).comp (step_meas_str _ _ measurable_fst))
    (fun θ x => (step_str_bound hσ hpr θ.1 x).1) fun j => first_site hP hν hr hA j
  exact (Measure.le_map_apply mf.aemeasurable _).trans key

/-- The modulus of the current of the source column, cut at `B`. -/
def step_cur (s : TileScale) (pr : Site (b * m * q) → ℝ) (x₀ : Site (b * m * q))
    (β₁ β₂ : Site (b * m * q) → ℝ) (B : ℝ) (z : Site m → Fin 3) (v : Site (b * m * q) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (min B |bondCur β₁ β₂ (srcCol s.E v (markStr b q s.p pr z) x₀)|)

/-- The current as a function of statuses and potential is measurable. -/
private theorem step_meas_val {α : Type*} [MeasurableSpace α] (β₁ β₂ : Site (b * m * q) → ℝ) (B : ℝ)
    {z : α → Site m → Fin 3} {v : α → Site (b * m * q) → ℝ} (hz : Measurable z)
    (hv : Measurable v) : Measurable fun r => step_cur s pr x₀ β₁ β₂ B (z r) (v r) :=
  (measurable_const.min (step_meas_abs (step_meas_cur s.E hv (step_meas_str s.p pr hz) x₀ β₁
    β₂))).ennreal_ofReal

/-- The event of the cap in the first experiment, with uniform variables of size one. -/
def step_good₁ (s : TileScale) (S : PinSys (b * m * q) J) (pr : Site (b * m * q) → ℝ) (R w : ℝ) :
    Set ((((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × (S.Lb × (Site (b * m * q) → ℝ))) ×
      (J → ℝ)) :=
  {ω | HasCap s.E R (step_lit₁ s S (ω.1, fun j => w * ω.2 j)) (markStr b q s.p pr ω.1.1.1)}

/-- The event of the cap in the first experiment is measurable. -/
private theorem step_meas_good₁ (hA : IsAux s.M s.E w ε δ mid S) (pr : Site (b * m * q) → ℝ)
    (R : ℝ) :
    MeasurableSet (step_good₁ (b := b) (q := q) (m := m) s S pr R w) := by
  unfold step_good₁
  exact step_meas_cap s.E R ((step_meas_lit₁ hA).comp (by fun_prop))
    (step_meas_str s.p pr (by fun_prop))

/-- The labels, fields and uniform variables at which (29.9) [eq:P34] fails, in a measurable set of
the same mass. -/
def step_bad₁ (s : TileScale) (S : PinSys (b * m * q) J) (w ε : ℝ) :
    Set ((S.Lb × (Site (b * m * q) → ℝ)) × (J → ℝ)) :=
  toMeasurable (S.base.prod (cubeLaw J)) {r | ¬ SchurClose (S.reg r.1.1) ε
    (fieldMat s.E fun x => S.map (fun j => w * r.2 j) r.1 x / Real.sqrt s.M)
    (fieldMat s.E (shiftPot s.M r.1.2 (S.pos r.1.1) fun j => w * r.2 j))}

/-- Outside this set (29.9) [eq:P34] holds. -/
private theorem step_bad₁_not {r : (S.Lb × (Site (b * m * q) → ℝ)) × (J → ℝ)}
    (hr : r ∉ step_bad₁ s S w ε) :
    SchurClose (S.reg r.1.1) ε
      (fieldMat s.E fun x => S.map (fun j => w * r.2 j) r.1 x / Real.sqrt s.M)
      (fieldMat s.E (shiftPot s.M r.1.2 (S.pos r.1.1) fun j => w * r.2 j)) := by
  by_contra h
  exact hr (subset_toMeasurable _ _ h)

/-- The mass of this set. -/
private theorem step_bad₁_le (hA : IsAux s.M s.E w ε δ mid S) : MeasurableSet (step_bad₁ s S w ε) ∧
    (S.base.prod (cubeLaw J)) (step_bad₁ s S w ε) ≤ ENNReal.ofReal δ :=
  ⟨measurableSet_toMeasurable _ _, (measure_toMeasurable _).le.trans hA.schur⟩

/-- The probability that the cap fails in the first experiment. -/
private theorem step_good₁_le (hP : p.toTile.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hr : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : IsAux s.M s.E w ε δ mid S) (hM : 0 < s.M)
    (hσ : 0 ≤ s.p ∧ s.p ≤ 1) (hpr : ∀ x, 0 ≤ pr x ∧ pr x ≤ 1) (C₃ κ : ℝ) :
    (((markField p.toTile s ν m).prod S.base).prod (cubeLaw J))
        (step_good₁ s S pr (Real.exp (C₃ * κ)) w)ᶜ ≤
      ENNReal.ofReal (4 * ((b * m * q : ℕ) : ℝ) ^ 2 * (Real.sqrt (Real.pi / 2) * Real.sqrt s.M) *
        (3 / 2) * Real.exp (-(C₃ * κ))) := by
  have i1 := markField_prob (m := m) hP hν hr
  have i2 : IsFiniteMeasure S.base := ⟨(step_base_mass hA).trans_lt ENNReal.one_lt_top⟩
  exact step_prod_le (step_meas_good₁ hA pr _).compl fun y =>
    step_first_cap hP hν hr hA hM hσ hpr C₃ κ fun j => w * y j

/-- The first experiment at one point. -/
private theorem step_first_le (hA : IsAux s.M s.E w ε δ mid S) (hM : 0 < s.M) (hε : 0 ≤ ε)
    (hin : ∀ i, ∀ x ∈ mid i, x ∉ coreOf b q m s.rc ∧ sdist h x (centreSite b q m c) < 80 * L)
    (hs : IsFarSource h L (centreSite b q m c) pr x₀) (hσ : 0 ≤ s.p ∧ s.p ≤ 1)
    {β₁ β₂ : Site (b * m * q) → ℝ} (hβ : ∀ x, |β₁ x| ≤ 1 ∧ |β₂ x| ≤ 1)
    (h₁ : ∀ l x, β₁ x ≠ 0 → x ∉ S.reg l ∧ x + (1, 0) ∉ S.reg l)
    (h₂ : ∀ l x, β₂ x ≠ 0 → x ∉ S.reg l ∧ x + (0, 1) ∉ S.reg l) {R B : ℝ} (hR : 0 ≤ R)
    (hRε : R * ε ≤ 1 / 2) (ω : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (S.Lb × (Site (b * m * q) → ℝ))) × (J → ℝ)) :
    step_cur s pr x₀ β₁ β₂ B ω.1.1.1 (fun x => splice (coreOf b q m s.rc)ᶜ
        (S.map (fun j => w * ω.2 j) ω.1.2) ω.1.1.2 x / Real.sqrt s.M) ≤
      (step_good₁ s S pr R w).indicator (fun ω => step_cur s pr x₀ β₁ β₂ B ω.1.1.1
        (step_lit₁ s S (ω.1, fun j => w * ω.2 j))) ω +
      (ENNReal.ofReal B * (step_good₁ s S pr R w)ᶜ.indicator 1 ω +
        (ENNReal.ofReal B * {ω : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
          (S.Lb × (Site (b * m * q) → ℝ))) × (J → ℝ) |
            (ω.1.2, ω.2) ∈ step_bad₁ s S w ε}.indicator 1 ω +
          ENNReal.ofReal (27 * ((b * m * q : ℕ) : ℝ) ^ 2 * R ^ 3 * ε))) := by
  have hB : ∀ v, step_cur s pr x₀ β₁ β₂ B ω.1.1.1 v ≤ ENNReal.ofReal B := fun v =>
    ENNReal.ofReal_le_ofReal (min_le_left _ _)
  by_cases h1 : ω ∈ step_good₁ s S pr R w
  · by_cases h2 : ω ∈ {ω : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
          (S.Lb × (Site (b * m * q) → ℝ))) × (J → ℝ) | (ω.1.2, ω.2) ∈ step_bad₁ s S w ε}
    · rw [Set.indicator_of_mem h2, Pi.one_apply, mul_one]
      exact (hB _).trans ((le_self_add).trans ((le_add_self).trans le_add_self))
    · have h4 := step_first_point hA hM hε hin hs hσ hβ h₁ h₂ hR hRε ω.1.1.1
        (fun j => w * ω.2 j) ω.1.2 ω.1.1.2 h1 (step_bad₁_not (r := (ω.1.2, ω.2)) h2)
      rw [Set.indicator_of_mem h1]
      refine le_trans ?_ (add_le_add le_rfl ((le_add_self).trans le_add_self))
      unfold step_cur
      refine le_trans ?_ ENNReal.ofReal_add_le
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← min_add_add_right]
      exact min_le_min (le_add_of_nonneg_right (by positivity)) h4
  · rw [Set.indicator_of_mem (Set.mem_compl h1), Pi.one_apply, mul_one]
    exact (hB _).trans ((le_self_add).trans le_add_self)

/-- The first experiment, §51.2 [sub:screen-2]: passage to the literal shifts. -/
private theorem step_first_exp (hP : p.toTile.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hr : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : IsAux s.M s.E w ε δ mid S) (hM : 0 < s.M) (hε : 0 ≤ ε)
    (hin : ∀ i, ∀ x ∈ mid i, x ∉ coreOf b q m s.rc ∧ sdist h x (centreSite b q m c) < 80 * L)
    (hs : IsFarSource h L (centreSite b q m c) pr x₀) (hσ : 0 ≤ s.p ∧ s.p ≤ 1)
    {β₁ β₂ : Site (b * m * q) → ℝ} (hβ : ∀ x, |β₁ x| ≤ 1 ∧ |β₂ x| ≤ 1)
    (h₁ : ∀ l x, β₁ x ≠ 0 → x ∉ S.reg l ∧ x + (1, 0) ∉ S.reg l)
    (h₂ : ∀ l x, β₂ x ≠ 0 → x ∉ S.reg l ∧ x + (0, 1) ∉ S.reg l) {C₃ κ B : ℝ}
    (hRε : Real.exp (C₃ * κ) * ε ≤ 1 / 2) :
    ∫⁻ r, step_cur s pr x₀ β₁ β₂ B r.1 (fun x => r.2 x / Real.sqrt s.M) ∂markField p.toTile s ν m ≤
      2 * (∫⁻ ω, (step_good₁ s S pr (Real.exp (C₃ * κ)) w).indicator
          (fun ω => step_cur s pr x₀ β₁ β₂
          B ω.1.1.1 (step_lit₁ s S (ω.1, fun j => w * ω.2 j))) ω
            ∂((markField p.toTile s ν m).prod S.base).prod (cubeLaw J) +
        (ENNReal.ofReal B * ENNReal.ofReal (4 * ((b * m * q : ℕ) : ℝ) ^ 2 *
          (Real.sqrt (Real.pi / 2) * Real.sqrt s.M) * (3 / 2) * Real.exp (-(C₃ * κ))) +
          (ENNReal.ofReal B * ENNReal.ofReal δ +
            ENNReal.ofReal (27 * ((b * m * q : ℕ) : ℝ) ^ 2 * Real.exp (C₃ * κ) ^ 3 * ε)))) +
        ENNReal.ofReal B * ENNReal.ofReal δ := by
  have i1 := markField_prob (m := m) hP hν hr
  have i2 : IsFiniteMeasure S.base := ⟨(step_base_mass hA).trans_lt ENNReal.one_lt_top⟩
  have mF : Measurable fun r : (Site m → Fin 3) × (Site (b * m * q) → ℝ) =>
      step_cur s pr x₀ β₁ β₂ B r.1 fun x => r.2 x / Real.sqrt s.M :=
    step_meas_val β₁ β₂ B measurable_fst (by fun_prop)
  refine (first_lower hP hν hr hA mF (B := ENNReal.ofReal B) fun r =>
    ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
  gcongr
  -- the first experiment as one integral
  have m1 : Measurable fun ω : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (S.Lb × (Site (b * m * q) → ℝ))) × (J → ℝ) => S.map (fun j => w * ω.2 j) ω.1.2 :=
    hA.meas_map.comp ((by fun_prop : Measurable fun ω : (((Site m → Fin 3) ×
      (Site (b * m * q) → ℝ)) × (S.Lb × (Site (b * m * q) → ℝ))) × (J → ℝ) =>
        ((fun j => w * ω.2 j), ω.1.2)))
  have mG : Measurable fun ω : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (S.Lb × (Site (b * m * q) → ℝ))) × (J → ℝ) => step_cur s pr x₀ β₁ β₂ B ω.1.1.1 fun x =>
        splice (coreOf b q m s.rc)ᶜ (S.map (fun j => w * ω.2 j) ω.1.2) ω.1.1.2 x / Real.sqrt s.M :=
    step_meas_val β₁ β₂ B (by fun_prop)
      (step_meas_div _ (step_meas_splice _ m1 (by fun_prop)))
  refine (step_first_prod (μ := markField p.toTile s ν m) (β := S.base)
      (γ := cubeLaw J) mG).le.trans
    ?_
  have mD := step_meas_good₁ hA pr (Real.exp (C₃ * κ))
  have mΨ : Measurable ((step_good₁ s S pr (Real.exp (C₃ * κ)) w).indicator fun ω =>
      step_cur s pr x₀ β₁ β₂ B ω.1.1.1 (step_lit₁ s S (ω.1, fun j => w * ω.2 j))) :=
    (step_meas_val β₁ β₂ B (by fun_prop) ((step_meas_lit₁ hA).comp (by fun_prop))).indicator mD
  refine step_split ?_ mΨ mD.compl ((step_bad₁_le hA).1.preimage (by fun_prop))
    (step_first_le hA hM hε hin hs hσ hβ h₁ h₂ (Real.exp_pos _).le hRε)
    (step_good₁_le hP hν hr hA hM hσ hs.size C₃ κ)
    ((step_first_sub measure_univ.le (step_bad₁_le hA).1).trans (step_bad₁_le hA).2)
  exact step_mass (step_mass measure_univ.le (step_base_mass hA)) measure_univ.le

end First

/-! ### The second experiment -/

section Second

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] {κ acc exc Cn W : ℝ} {s : TileScale}
  {p : PinTile b q} {ν : Measure ℝ} {J : Type} [Fintype J] {w ε δ h L : ℝ}
  {mid : J → Finset (Site (b * m * q))} {S : PinSys (b * m * q) J} {c : Site m}
  {pr : Site (b * m * q) → ℝ} {x₀ : Site (b * m * q)}

/-- The literal field of the second experiment at the shifts `t`. -/
def step_lit₂ (s : TileScale) (p : PinTile b q) (S : PinSys (b * m * q) J) (c : Site m)
    (v : ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × (p.Sk × TileField (b * q)) ×
      (S.Lb × (Site (b * m * q) → ℝ))) (t : p.J ⊕ J → ℝ) : Site (b * m * q) → ℝ :=
  shiftPot s.M (secondBase s.rc c v.2.1.2 v.2.2.2 v.1.2)
    (Sum.elim (fun j => siteOf b q m c (p.pos j)) (S.pos v.2.2.1)) t

/-- The literal field of the second experiment is measurable. -/
private theorem step_meas_lit₂ (hA : IsAux s.M s.E w ε δ mid S) {α : Type*} [MeasurableSpace α]
    {v : α → ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × (p.Sk × TileField (b * q)) ×
      (S.Lb × (Site (b * m * q) → ℝ))} {t : α → p.J ⊕ J → ℝ} (hv : Measurable v)
    (ht : Measurable t) : Measurable fun r => step_lit₂ s p S c (v r) (t r) := by
  unfold step_lit₂
  refine step_meas_shift s.M (step_meas_base _ _ (by fun_prop) (by fun_prop) (by fun_prop)) ?_ ht
  rintro (j | j) x
  · exact MeasurableSet.const (siteOf b q m c (p.pos j) = x)
  · exact (hA.meas_pos j x).preimage (f := fun r => (v r).2.2.1) (by fun_prop)

/-- The scaled uniform variables of the two families of pins. -/
def step_shifts {I : Type*} (w : ℝ) (x : (I → ℝ) × (J → ℝ)) : I ⊕ J → ℝ :=
  Sum.elim (fun j => w * x.1 j) fun j => w * x.2 j

omit [Fintype J] in
/-- The scaled uniform variables are measurable. -/
private theorem step_meas_shifts {I : Type*} (w : ℝ) :
    Measurable (step_shifts (I := I) (J := J) w) := by
  refine Measurable.of_eval fun k => ?_
  rcases k with k | k <;> simp only [step_shifts, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- The strengths of the second experiment, with the mark at the tile `c`. -/
def step_str₂ (s : TileScale) (pr : Site (b * m * q) → ℝ) (c : Site m) (z : Site m → Fin 3) :
    Site (b * m * q) → ℝ := markStr b q s.p pr (Function.update z c 1)

/-- The event of the cap in the second experiment. -/
def step_good₂ (s : TileScale) (p : PinTile b q) (S : PinSys (b * m * q) J) (c : Site m)
    (pr : Site (b * m * q) → ℝ) (R w : ℝ) :
    Set ((((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × (p.Sk × TileField (b * q)) ×
      (S.Lb × (Site (b * m * q) → ℝ))) × ((p.J → ℝ) × (J → ℝ))) :=
  {ω | HasCap s.E R (step_lit₂ s p S c ω.1 (step_shifts w ω.2)) (step_str₂ s pr c ω.1.1.1)}

/-- The strengths of the second experiment are measurable functions of the statuses. -/
private theorem step_meas_str₂ {α : Type*} [MeasurableSpace α] (s : TileScale)
    (pr : Site (b * m * q) → ℝ)
    (c : Site m) {z : α → Site m → Fin 3} (hz : Measurable z) :
    Measurable fun a => step_str₂ s pr c (z a) :=
  (measurable_of_finite fun z : Site m → Fin 3 => step_str₂ (b := b) (q := q) s pr c z).comp hz

/-- The event of the cap in the second experiment is measurable. -/
private theorem step_meas_good₂ (hA : IsAux s.M s.E w ε δ mid S) (R : ℝ) :
    MeasurableSet (step_good₂ s p S c pr R w) := by
  unfold step_good₂
  exact step_meas_cap s.E R (step_meas_lit₂ hA (by fun_prop)
    ((step_meas_shifts w).comp measurable_snd)) (step_meas_str₂ s pr c (by fun_prop))

/-- The probability that the cap fails in the second experiment. -/
private theorem step_good₂_le (hP : TilePins κ acc exc Cn W s p) (hν : IsProbabilityMeasure ν)
    (hr : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : IsAux s.M s.E w ε δ mid S) (hM : 0 < s.M)
    (hσ : 0 ≤ s.p ∧ s.p ≤ 1) (hpr : ∀ x, 0 ≤ pr x ∧ pr x ≤ 1) (C₃ : ℝ) :
    (((markField p.toTile s ν m).prod (p.base.prod S.base)).prod
        ((cubeLaw p.J).prod (cubeLaw J))) (step_good₂ s p S c pr (Real.exp (C₃ * κ)) w)ᶜ ≤
      ENNReal.ofReal (4 * ((b * m * q : ℕ) : ℝ) ^ 2 * (Real.sqrt (Real.pi / 2) * Real.sqrt s.M) *
        (3 / 2 * Real.exp (κ ^ (0.85 : ℝ))) * Real.exp (-(C₃ * κ))) := by
  have i1 := markField_prob (m := m) hP.tile hν hr
  have i2 : IsFiniteMeasure S.base := ⟨(step_base_mass hA).trans_lt ENNReal.one_lt_top⟩
  have i3 : IsProbabilityMeasure p.base := ⟨hP.base_mass⟩
  refine step_prod_le (step_meas_good₂ hA _).compl fun y => ?_
  set f : ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × (p.Sk × TileField (b * q)) ×
      (S.Lb × (Site (b * m * q) → ℝ)) → ((Site m → Fin 3) × p.Sk × S.Lb) ×
        (Site (b * m * q) → ℝ) :=
    fun r => ((r.1.1, r.2.1.1, r.2.2.1), secondBase s.rc c r.2.1.2 r.2.2.2 r.1.2) with hf
  have mf : Measurable f := by
    refine Measurable.prodMk (by fun_prop) (step_meas_base _ _ (by fun_prop) (by fun_prop)
      (by fun_prop))
  have key := torus_cap (E := s.E) (C := C₃) (u := κ) (Λ := 3 / 2 * Real.exp (κ ^ (0.85 : ℝ))) hM
    (by positivity) (μ := ((markField p.toTile s ν m).prod (p.base.prod S.base)).map f)
    (fun θ x => ∑ j, if (Sum.elim (fun j => siteOf b q m c (p.pos j)) (S.pos θ.2.2)) j = x then
      step_shifts w y j else 0) (fun θ => step_str₂ s pr c θ.1)
    (fun x => Finset.measurable_sum _ fun j _ => Measurable.ite (by
      rcases j with j | j
      · exact MeasurableSet.const (siteOf b q m c (p.pos j) = x)
      · exact (hA.meas_pos j x).preimage (f := fun θ : (Site m → Fin 3) × p.Sk × S.Lb => θ.2.2)
          (by fun_prop)) measurable_const measurable_const)
    (fun x => (measurable_pi_apply x).comp (step_meas_str₂ s pr c measurable_fst))
    (fun θ x => (step_str_bound hσ hpr _ x).1) fun j => second_site hP hν hr hA c j
  exact (Measure.le_map_apply mf.aemeasurable _).trans key

/-- The configurations of the tile at which (29.9) [eq:P34] fails, in a measurable set of the same
mass. -/
def step_bad₂ (s : TileScale) (p : PinTile b q) (acc : ℝ) :
    Set ((p.Sk × TileField (b * q)) × (p.J → ℝ)) :=
  toMeasurable (p.base.prod (cubeLaw p.J))
    {w | ¬ p.PinsOK s acc (fun j => p.amp * w.2 j) w.1}

/-- The exceptional set of the tile in the second experiment. -/
def step_bad₃ (s : TileScale) (p : PinTile b q) (S : PinSys (b * m * q) J) (c : Site m)
    (acc w : ℝ) : Set ((((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × (p.Sk × TileField (b * q)) ×
      (S.Lb × (Site (b * m * q) → ℝ))) × ((p.J → ℝ) × (J → ℝ))) :=
  {ω | ((ω.1.2.1.1, coreOver s.rc c ω.1.2.1.2 (S.map (fun j => w * ω.2.2 j) ω.1.2.2)), ω.2.1) ∈
    step_bad₂ s p acc}

/-- The exceptional set of the tile has small mass in the second experiment. -/
private theorem step_bad₃_le (hP : TilePins κ acc exc Cn W s p) (hν : IsProbabilityMeasure ν)
    (hr : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : IsAux s.M s.E w ε δ mid S) (hw : 0 ≤ w) :
    MeasurableSet (step_bad₃ s p S c acc w) ∧
      (((markField p.toTile s ν m).prod (p.base.prod S.base)).prod
        ((cubeLaw p.J).prod (cubeLaw J))) (step_bad₃ s p S c acc w) ≤ 2 * ENNReal.ofReal exc := by
  have i1 := markField_prob (m := m) hP.tile hν hr
  have i2 : IsFiniteMeasure S.base := ⟨(step_base_mass hA).trans_lt ENNReal.one_lt_top⟩
  have i3 : IsProbabilityMeasure p.base := ⟨hP.base_mass⟩
  have mT : MeasurableSet (step_bad₂ s p acc) := measurableSet_toMeasurable _ _
  have m1 : Measurable fun ω : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ))) × ((p.J → ℝ) × (J → ℝ)) =>
        S.map (fun j => w * ω.2.2 j) ω.1.2.2 :=
    hA.meas_map.comp ((by fun_prop : Measurable fun ω : (((Site m → Fin 3) ×
      (Site (b * m * q) → ℝ)) × (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ))) ×
        ((p.J → ℝ) × (J → ℝ)) => ((fun j => w * ω.2.2 j), ω.1.2.2)))
  have mB : MeasurableSet (step_bad₃ s p S c acc w) := by
    refine mT.preimage (f := fun ω : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ))) × ((p.J → ℝ) × (J → ℝ)) =>
        ((ω.1.2.1.1, coreOver s.rc c ω.1.2.1.2 (S.map (fun j => w * ω.2.2 j) ω.1.2.2)), ω.2.1)) ?_
    exact Measurable.prodMk (Measurable.prodMk (by fun_prop)
      (step_meas_over _ _ (by fun_prop) m1)) (by fun_prop)
  refine ⟨mB, ?_⟩
  have mI : Measurable ((step_bad₂ s p acc).indicator
      (1 : (p.Sk × TileField (b * q)) × (p.J → ℝ) → ℝ≥0∞)) := measurable_one.indicator mT
  have h1 : ∀ᵐ y ∂cubeLaw J, ∀ x : p.J → ℝ,
      ((markField p.toTile s ν m).prod (p.base.prod S.base))
        {v | (v, (x, y)) ∈ step_bad₃ s p S c acc w} ≤
          2 * ∫⁻ u, (step_bad₂ s p acc).indicator 1 (u, x) ∂p.base := by
    filter_upwards [step_cube_le J] with y hy x
    have m2 : MeasurableSet {v | (v, (x, y)) ∈ step_bad₃ s p S c acc w} :=
      mB.preimage measurable_prodMk_right
    have m3 : MeasurableSet {v : (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ)) |
        ((v.1.1, coreOver s.rc c v.1.2 (S.map (fun j => w * y j) v.2)), x) ∈
          step_bad₂ s p acc} := by
      have m4 : Measurable fun v : (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ)) =>
          S.map (fun j => w * y j) v.2 := hA.meas_map.comp (measurable_const.prodMk measurable_snd)
      exact mT.preimage (Measurable.prodMk (Measurable.prodMk (by fun_prop)
        (step_meas_over _ _ (by fun_prop) m4)) measurable_const)
    have e : {v : ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × (p.Sk × TileField (b * q)) ×
        (S.Lb × (Site (b * m * q) → ℝ)) | (v, (x, y)) ∈ step_bad₃ s p S c acc w} =
        Set.univ ×ˢ {v : (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ)) |
          ((v.1.1, coreOver s.rc c v.1.2 (S.map (fun j => w * y j) v.2)), x) ∈
            step_bad₂ s p acc} := by
      ext v
      simp [step_bad₃]
    rw [e, Measure.prod_prod, measure_univ, one_mul, ← lintegral_indicator_one m3,
      lintegral_prod _ (measurable_one.indicator m3).aemeasurable]
    refine base_strip hP hA c (y := fun j => w * y j) (fun j => ?_)
      (f := fun u => (step_bad₂ s p acc).indicator 1 (u, x)) (by fun_prop)
    rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_of_le_one_right hw (hy j)
  rw [Measure.prod_apply_symm mB, lintegral_prod_symm _
    (measurable_measure_prodMk_right mB).aemeasurable]
  refine (lintegral_mono_ae (h1.mono fun y hy => lintegral_mono fun x => hy x)).trans ?_
  refine (step_const measure_univ.le _).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  gcongr
  refine le_trans (le_of_eq ?_) ((measure_toMeasurable _).le.trans hP.compare)
  rw [← step_bad₂, ← lintegral_indicator_one mT, lintegral_prod_symm _ mI.aemeasurable]

end Second

/-! ### The absorbed power of the second experiment -/

section Second

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] {κ acc exc Cn W : ℝ} {s : TileScale}
  {p : PinTile b q} {ν : Measure ℝ} {J : Type} [Fintype J] {w ε δ h L : ℝ}
  {mid : J → Finset (Site (b * m * q))} {S : PinSys (b * m * q) J} {c : Site m}
  {pr : Site (b * m * q) → ℝ} {x₀ : Site (b * m * q)}

/-- The square of the source column at the centre of the tile `c`, which is marked. -/
def step_sq (s : TileScale) (pr : Site (b * m * q) → ℝ) (x₀ : Site (b * m * q)) (c : Site m)
    (z : Site m → Fin 3) (v : Site (b * m * q) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖srcCol s.E v (step_str₂ s pr c z) x₀ (centreSite b q m c)‖ ^ 2)

/-- The square of the source column is measurable. -/
private theorem step_meas_sq {α : Type*} [MeasurableSpace α] {z : α → Site m → Fin 3}
    {v : α → Site (b * m * q) → ℝ} (hz : Measurable z) (hv : Measurable v) :
    Measurable fun r => step_sq s pr x₀ c (z r) (v r) :=
  ((step_meas_col s.E hv (step_meas_str₂ s pr c hz) x₀ _).norm.pow_const 2).ennreal_ofReal

/-- The physical field of the second experiment. -/
def step_phys₂ (s : TileScale) (p : PinTile b q) (S : PinSys (b * m * q) J) (c : Site m) (w : ℝ)
    (ω : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × (p.Sk × TileField (b * q)) ×
      (S.Lb × (Site (b * m * q) → ℝ))) × ((p.J → ℝ) × (J → ℝ))) : Site (b * m * q) → ℝ :=
  secondField p s.rc c (fun j => p.amp * ω.2.1 j) ω.1.2.1 (S.map (fun j => w * ω.2.2 j) ω.1.2.2)
    ω.1.1.2

/-- The physical field of the second experiment is measurable. -/
private theorem step_meas_phys₂ (hP : TilePins κ acc exc Cn W s p)
    (hA : IsAux s.M s.E w ε δ mid S) :
    Measurable (step_phys₂ s p S c w) := by
  have m1 : Measurable fun ω : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ))) × ((p.J → ℝ) × (J → ℝ)) =>
        S.map (fun j => w * ω.2.2 j) ω.1.2.2 :=
    hA.meas_map.comp ((by fun_prop : Measurable fun ω : (((Site m → Fin 3) ×
      (Site (b * m * q) → ℝ)) × (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ))) ×
        ((p.J → ℝ) × (J → ℝ)) => ((fun j => w * ω.2.2 j), ω.1.2.2)))
  have m2 : Measurable fun ω : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ))) × ((p.J → ℝ) × (J → ℝ)) =>
        p.pinMap (fun j => p.amp * ω.2.1 j)
          (ω.1.2.1.1, coreOver s.rc c ω.1.2.1.2 (S.map (fun j => w * ω.2.2 j) ω.1.2.2)) :=
    hP.meas_pin.comp (Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop)
      (step_meas_over _ _ (by fun_prop) m1)))
  have m3 := step_meas_splice (coreOf b q m s.rc)ᶜ m1 ((by fun_prop : Measurable fun ω :
    (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × (p.Sk × TileField (b * q)) ×
      (S.Lb × (Site (b * m * q) → ℝ))) × ((p.J → ℝ) × (J → ℝ)) => ω.1.1.2))
  refine Measurable.of_eval fun x => ?_
  unfold step_phys₂ secondField putTile
  split_ifs
  exacts [(measurable_pi_apply _).comp m2, (measurable_pi_apply _).comp m3]

/-- The physical fields of the second experiment against the absorbed power, §51.2 [sub:screen-2].
One factor `1/p` is the mass of the mark, the other one is the strength of the absorber. -/
private theorem step_phys_le (hP : TilePins κ acc exc Cn W s p) (hν : IsProbabilityMeasure ν)
    (hr : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : IsAux s.M s.E w ε δ mid S) (hw : 0 ≤ w)
    (hs : IsFarSource h L (centreSite b q m c) pr x₀) (hL : 0 < L) (hσ : 0 < s.p ∧ s.p ≤ 1) :
    ∫⁻ ω, step_sq s pr x₀ c ω.1.1.1 (fun x => step_phys₂ s p S c w ω x / Real.sqrt s.M)
        ∂((markField p.toTile s ν m).prod (p.base.prod S.base)).prod
          ((cubeLaw p.J).prod (cubeLaw J)) ≤
      2 * (ENNReal.ofReal s.p⁻¹ * (ENNReal.ofReal s.p⁻¹ *
        ∫⁻ r, ENNReal.ofReal (absorbed s pr x₀ r (centreSite b q m c))
          ∂markField p.toTile s ν m)) := by
  have i1 := markField_prob (m := m) hP.tile hν hr
  have i2 : IsFiniteMeasure S.base := ⟨(step_base_mass hA).trans_lt ENNReal.one_lt_top⟩
  have i3 : IsProbabilityMeasure p.base := ⟨hP.base_mass⟩
  have h0 : ENNReal.ofReal s.p ≠ 0 := by simpa using hσ.1
  have hinv : ENNReal.ofReal s.p⁻¹ * ENNReal.ofReal s.p = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hσ.1.le), inv_mul_cancel₀ hσ.1.ne', ENNReal.ofReal_one]
  set f : (Site m → Fin 3) × (Site (b * m * q) → ℝ) → ℝ≥0∞ := fun r => ENNReal.ofReal
    (‖srcCol s.E (fun x => r.2 x / Real.sqrt s.M) (markStr b q s.p pr r.1) x₀
      (centreSite b q m c)‖ ^ 2) with hf
  have mf : Measurable f := ((step_meas_col s.E (step_meas_div _ measurable_snd)
    (step_meas_str _ _ measurable_fst) x₀ _).norm.pow_const 2).ennreal_ofReal
  have key := second_upper hP hν hr hA hw c mf
  have mG := step_meas_sq (s := s) (pr := pr) (x₀ := x₀) (c := c)
    ((by fun_prop : Measurable fun ω : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ))) × ((p.J → ℝ) × (J → ℝ)) =>
        ω.1.1.1)) (step_meas_div (Real.sqrt s.M) (step_meas_phys₂ (c := c) (w := w) hP hA))
  have e : ∫⁻ ω, step_sq s pr x₀ c ω.1.1.1 (fun x => step_phys₂ s p S c w ω x / Real.sqrt s.M)
      ∂((markField p.toTile s ν m).prod (p.base.prod S.base)).prod
        ((cubeLaw p.J).prod (cubeLaw J)) =
      ∫⁻ r, ∫⁻ x, ∫⁻ y, ∫⁻ z, f (Function.update r.1 c 1,
        secondField p s.rc c (fun j => p.amp * x.2 j) x.1 (S.map (fun j => w * y j) z) r.2)
          ∂S.base ∂cubeLaw J ∂p.base.prod (cubeLaw p.J) ∂markField p.toTile s ν m :=
    (step_second_prod mG).symm
  have h1 : ∀ r : (Site m → Fin 3) × (Site (b * m * q) → ℝ), (if r.1 c = 1 then f r else 0) ≤
      ENNReal.ofReal s.p⁻¹ * ENNReal.ofReal (absorbed s pr x₀ r (centreSite b q m c)) := fun r => by
    split_ifs with hz
    · have h2 := (step_ctr_le hs hL hσ (fun x => r.2 x / Real.sqrt s.M) r.1 hz).1
      have h3 : absorbed s pr x₀ r (centreSite b q m c) = s.p *
          ‖srcCol s.E (fun x => r.2 x / Real.sqrt s.M) (markStr b q s.p pr r.1) x₀
            (centreSite b q m c)‖ ^ 2 := by
        unfold absorbed
        dsimp only
        rw [h2]
      rw [h3, ENNReal.ofReal_mul hσ.1.le, ← mul_assoc, hinv, one_mul]
    · exact zero_le
  rw [e]
  calc _ = ENNReal.ofReal s.p⁻¹ * (ENNReal.ofReal s.p * ∫⁻ r, ∫⁻ x, ∫⁻ y, ∫⁻ z,
        f (Function.update r.1 c 1,
        secondField p s.rc c (fun j => p.amp * x.2 j) x.1 (S.map (fun j => w * y j) z) r.2)
          ∂S.base ∂cubeLaw J ∂p.base.prod (cubeLaw p.J) ∂markField p.toTile s ν m) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal s.p⁻¹ * (2 * ∫⁻ r, (if r.1 c = 1 then f r else 0)
          ∂markField p.toTile s ν m) := by gcongr
    _ ≤ ENNReal.ofReal s.p⁻¹ * (2 * ∫⁻ r, ENNReal.ofReal s.p⁻¹ *
          ENNReal.ofReal (absorbed s pr x₀ r (centreSite b q m c)) ∂markField p.toTile s ν m) := by
        gcongr with r
        exact h1 r
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring

/-- The second experiment at one point. -/
private theorem step_second_le (hP : TilePins κ acc exc Cn W s p) (hA : IsAux s.M s.E w ε δ mid S)
    (hin : ∀ i, ∀ x ∈ mid i, x ∉ coreOf b q m s.rc ∧ sdist h x (centreSite b q m c) < 80 * L)
    (hfar : ∀ l, ∀ x ∈ S.reg l, ∀ y ∈ coreOf b q m s.rc, 2 ≤ torusDist x y)
    (hcore : ∀ i ∈ tileSquare b q s.rc,
      sdist h (siteOf b q m c i) (centreSite b q m c) < 80 * L)
    (hs : IsFarSource h L (centreSite b q m c) pr x₀) (hL : 0 < L) (hσ : 0 < s.p ∧ s.p ≤ 1)
    (hamp : p.amp = w) {R : ℝ} (hRε : R * (ε + acc) ≤ 1 / 2)
    (ω : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × (p.Sk × TileField (b * q)) ×
      (S.Lb × (Site (b * m * q) → ℝ))) × ((p.J → ℝ) × (J → ℝ))) :
    step_sq s pr x₀ c ω.1.1.1 (step_lit₂ s p S c ω.1 (step_shifts w ω.2)) ≤
      2 * step_sq s pr x₀ c ω.1.1.1 (fun x => step_phys₂ s p S c w ω x / Real.sqrt s.M) +
      (ENNReal.ofReal s.p⁻¹ * (step_good₂ s p S c pr R w)ᶜ.indicator 1 ω +
        (ENNReal.ofReal s.p⁻¹ * ({ω | (ω.1.2.2, ω.2.2) ∈ step_bad₁ s S w ε} ∪
          step_bad₃ s p S c acc w).indicator 1 ω +
          ENNReal.ofReal (2 * (3 * R ^ 2 * (ε + acc)) ^ 2))) := by
  have hB : ∀ v, step_sq s pr x₀ c ω.1.1.1 v ≤ ENNReal.ofReal s.p⁻¹ := fun v =>
    ENNReal.ofReal_le_ofReal (step_ctr_le hs hL hσ v _ (Function.update_self _ _ _)).2
  by_cases h1 : ω ∈ step_good₂ s p S c pr R w
  · by_cases h2 : ω ∈ {ω | (ω.1.2.2, ω.2.2) ∈ step_bad₁ s S w ε} ∪ step_bad₃ s p S c acc w
    · rw [Set.indicator_of_mem h2, Pi.one_apply, mul_one]
      exact (hB _).trans ((le_self_add).trans ((le_add_self).trans le_add_self))
    · rw [Set.mem_union, not_or] at h2
      have h3 : p.PinsOK s acc (fun j => w * ω.2.1 j)
          (ω.1.2.1.1, coreOver s.rc c ω.1.2.1.2 (S.map (fun j => w * ω.2.2 j) ω.1.2.2)) := by
        by_contra h
        rw [← hamp] at h
        refine h2.2 (subset_toMeasurable _ _ ?_)
        rw [← hamp]
        exact h
      have h4 := step_second_point hP hA hin hfar hcore hs ⟨hσ.1.le, hσ.2⟩ hRε
        (Function.update ω.1.1.1 c 1) (fun j => w * ω.2.1 j) (fun j => w * ω.2.2 j) ω.1.2.1
        ω.1.2.2 ω.1.1.2 h1 (step_bad₁_not (r := (ω.1.2.2, ω.2.2)) h2.1) h3
      refine le_trans ?_ (add_le_add le_rfl ((le_add_self).trans le_add_self))
      unfold step_sq step_phys₂
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, hamp,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal h4
  · rw [Set.indicator_of_mem (Set.mem_compl h1), Pi.one_apply, mul_one]
    exact (hB _).trans ((le_self_add).trans le_add_self)

/-- The second experiment, §51.2 [sub:screen-2]: from the literal shifts back to the absorbed
power. -/
private theorem step_second_exp (hP : TilePins κ acc exc Cn W s p) (hν : IsProbabilityMeasure ν)
    (hr : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : IsAux s.M s.E w ε δ mid S) (hw : 0 ≤ w) (hM : 0 < s.M)
    (hin : ∀ i, ∀ x ∈ mid i, x ∉ coreOf b q m s.rc ∧ sdist h x (centreSite b q m c) < 80 * L)
    (hfar : ∀ l, ∀ x ∈ S.reg l, ∀ y ∈ coreOf b q m s.rc, 2 ≤ torusDist x y)
    (hcore : ∀ i ∈ tileSquare b q s.rc,
      sdist h (siteOf b q m c i) (centreSite b q m c) < 80 * L)
    (hs : IsFarSource h L (centreSite b q m c) pr x₀) (hL : 0 < L) (hσ : 0 < s.p ∧ s.p ≤ 1)
    (hamp : p.amp = w) {C₃ : ℝ} (hRε : Real.exp (C₃ * κ) * (ε + acc) ≤ 1 / 2) :
    ∫⁻ ω, step_sq s pr x₀ c ω.1.1.1 (step_lit₂ s p S c ω.1 (step_shifts w ω.2))
        ∂((markField p.toTile s ν m).prod (p.base.prod S.base)).prod
          ((cubeLaw p.J).prod (cubeLaw J)) ≤
      2 * (2 * (ENNReal.ofReal s.p⁻¹ * (ENNReal.ofReal s.p⁻¹ * ∫⁻ r, ENNReal.ofReal
        (absorbed s pr x₀ r (centreSite b q m c)) ∂markField p.toTile s ν m))) +
      (ENNReal.ofReal s.p⁻¹ * ENNReal.ofReal (4 * ((b * m * q : ℕ) : ℝ) ^ 2 *
          (Real.sqrt (Real.pi / 2) * Real.sqrt s.M) * (3 / 2 * Real.exp (κ ^ (0.85 : ℝ))) *
            Real.exp (-(C₃ * κ))) +
        (ENNReal.ofReal s.p⁻¹ * (ENNReal.ofReal δ + 2 * ENNReal.ofReal exc) +
          ENNReal.ofReal (2 * (3 * Real.exp (C₃ * κ) ^ 2 * (ε + acc)) ^ 2))) := by
  have i1 := markField_prob (m := m) hP.tile hν hr
  have i2 : IsFiniteMeasure S.base := ⟨(step_base_mass hA).trans_lt ENNReal.one_lt_top⟩
  have i3 : IsProbabilityMeasure p.base := ⟨hP.base_mass⟩
  have i4 := hP.prior
  have mT := (step_bad₁_le hA).1
  have mT₁ : MeasurableSet {ω : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ))) × ((p.J → ℝ) × (J → ℝ)) |
        (ω.1.2.2, ω.2.2) ∈ step_bad₁ s S w ε} := mT.preimage (by fun_prop)
  have mΨ : Measurable fun ω : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ))) × ((p.J → ℝ) × (J → ℝ)) =>
        step_sq s pr x₀ c ω.1.1.1 fun x => step_phys₂ s p S c w ω x / Real.sqrt s.M :=
    step_meas_sq (by fun_prop) (step_meas_div _ (step_meas_phys₂ hP hA))
  have h3 := step_bad₃_le (c := c) hP hν hr hA hw
  refine (step_split (c₂ := ENNReal.ofReal δ + 2 * ENNReal.ofReal exc) ?_ (mΨ.const_mul 2)
      (step_meas_good₂ hA _).compl (mT₁.union h3.1)
    (step_second_le hP hA hin hfar hcore hs hL hσ hamp hRε)
    (step_good₂_le hP hν hr hA hM ⟨hσ.1.le, hσ.2⟩ hs.size C₃) ?_).trans ?_
  · exact step_mass (step_mass measure_univ.le (step_mass measure_univ.le (step_base_mass hA)))
      measure_univ.le
  · refine (measure_union_le _ _).trans (add_le_add ?_ h3.2)
    exact (step_prod_sub mT).le.trans (step_bad₁_le hA).2
  · gcongr
    rw [lintegral_const_mul _ mΨ]
    gcongr
    exact step_phys_le hP hν hr hA hw hs hL hσ

end Second

/-! ### The first experiment against the second one -/

section Combine

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] {κ acc exc Cn W : ℝ} {s : TileScale}
  {p : PinTile b q} {ν : Measure ℝ} {J : Type} [Fintype J] {w ε δ h L : ℝ}
  {mid : J → Finset (Site (b * m * q))} {S : PinSys (b * m * q) J} {c : Site m}
  {pr : Site (b * m * q) → ℝ} {x₀ : Site (b * m * q)}

/-- The law of the shifts of the two families of pins. -/
private theorem step_box_shifts {I : Type*} [Fintype I] (hw : 0 < w) {g : (I ⊕ J → ℝ) → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ t, g t ∂Pins.boxLaw (fun _ => -w) (fun _ => w) =
      ∫⁻ x, g (step_shifts w x) ∂(cubeLaw I).prod (cubeLaw J) := by
  rw [step_box_sum hw hg, lintegral_prod (fun x => g (step_shifts w x))
    (hg.comp (step_meas_shifts w)).aemeasurable]
  rfl

/-- The shifts of the two families of pins, with further variables. -/
private theorem step_shift_int {V I : Type*} [MeasurableSpace V] {μ : Measure V} [SFinite μ]
    [Fintype I]
    (hw : 0 < w) {F : V × (I ⊕ J → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, ∫⁻ t, F (v, t) ∂Pins.boxLaw (fun _ => -w) (fun _ => w) ∂μ =
      ∫⁻ ω, F (ω.1, step_shifts w ω.2) ∂μ.prod ((cubeLaw I).prod (cubeLaw J)) := by
  rw [lintegral_prod (fun ω : V × ((I → ℝ) × (J → ℝ)) => F (ω.1, step_shifts w ω.2))
    (hF.comp (measurable_fst.prodMk ((step_meas_shifts w).comp measurable_snd))).aemeasurable]
  exact lintegral_congr fun v => step_box_shifts hw (hF.comp measurable_prodMk_left)

/-- The mass of a set of shifts of the two families of pins, with further variables. -/
private theorem step_shift_set {V I : Type*} [MeasurableSpace V] {μ : Measure V} [SFinite μ]
    [Fintype I]
    (hw : 0 < w) {D : Set (V × (I ⊕ J → ℝ))} (hD : MeasurableSet D) :
    ∫⁻ v, Pins.boxLaw (fun _ => -w) (fun _ => w) {t | (v, t) ∈ D} ∂μ =
      (μ.prod ((cubeLaw I).prod (cubeLaw J))) {ω | (ω.1, step_shifts w ω.2) ∈ D} := by
  have mD : Measurable (D.indicator (1 : V × (I ⊕ J → ℝ) → ℝ≥0∞)) := measurable_one.indicator hD
  have mE : MeasurableSet {ω : V × ((I → ℝ) × (J → ℝ)) | (ω.1, step_shifts w ω.2) ∈ D} :=
    hD.preimage (measurable_fst.prodMk ((step_meas_shifts w).comp measurable_snd))
  rw [← lintegral_indicator_one mE]
  refine Eq.trans (lintegral_congr fun v => ?_) (step_shift_int hw mD)
  exact (lintegral_indicator_one (hD.preimage measurable_prodMk_left)).symm

/-- The form guard for the field of the second experiment before the shifts: an exceptional set of
labels and fields, whatever the cores of the other tiles are. -/
private theorem step_guard_le (hP : TilePins κ acc exc Cn W s p) (hA : IsAux s.M s.E w ε δ mid S)
    {A : Finset (Site (b * m * q))} {o : Site (b * m * q)} {C C' η d K : ℝ} (hh : 0 ≤ h)
    (hC : C ≤ C') (hK : Real.exp (κ ^ (0.85 : ℝ)) ≤ K)
    (hcell : ∀ x ∈ A, tileOf b q m (x + o) = c ∨ x + o ∉ coreOf b q m s.rc)
    (H : ∀ β : Measure (Site (b * m * q) → ℝ),
      β ≤ ENNReal.ofReal K • Anderson2D.Grid.stdGauss (Site (b * m * q)) →
        β {X | ¬ GuardOK C 1 h (A : Set (Site (b * m * q))) (guardV h κ d X)} ≤
          ENNReal.ofReal η) :
    ∃ G : Set ((p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ))), MeasurableSet G ∧
      (p.base.prod S.base) G ≤ ENNReal.ofReal η ∧ ∀ v ∉ G, ∀ X : Site (b * m * q) → ℝ,
        ∀ A' : Set (Site (b * m * q)), A' ⊆ A → GuardOK C' 1 h A'
          (guardV h κ d fun x => secondBase s.rc c v.1.2 v.2.2 X (x + o)) := by
  set f : (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ)) → Site (b * m * q) → ℝ :=
    fun v x => secondBase s.rc c v.1.2 v.2.2 v.2.2 (x + o) with hf
  have m1 : Measurable fun v : (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ)) =>
      secondBase s.rc c v.1.2 v.2.2 v.2.2 :=
    step_meas_base _ _ (by fun_prop) (by fun_prop) (by fun_prop)
  have m2 : Measurable fun (X : Site (b * m * q) → ℝ) x => X (x + o) := by fun_prop
  have mf : Measurable f := m2.comp m1
  have h1 : (p.base.prod S.base).map f ≤
      ENNReal.ofReal K • Anderson2D.Grid.stdGauss (Site (b * m * q)) := by
    have e : (p.base.prod S.base).map f = ((p.base.prod S.base).map fun v =>
        secondBase s.rc c v.1.2 v.2.2 v.2.2).map fun X x => X (x + o) := by
      rw [Measure.map_map m2 m1]
      rfl
    rw [e]
    refine (Measure.map_mono (base_field_le hP hA c) m2).trans ?_
    rw [Measure.map_smul _ m2.aemeasurable, step_gauss_move]
    exact Measure.le_iff.2 fun T _ => by
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hK) le_rfl
  refine ⟨toMeasurable (p.base.prod S.base) (f ⁻¹' {X | ¬ GuardOK C 1 h (A : Set _)
    (guardV h κ d X)}), measurableSet_toMeasurable _ _, ?_, fun v hv X A' hA' => ?_⟩
  · exact (measure_toMeasurable _).le.trans
      ((Measure.le_map_apply mf.aemeasurable _).trans (H _ h1))
  · have h2 : GuardOK C 1 h (A : Set _) (guardV h κ d (f v)) := by
      by_contra h3
      exact hv (subset_toMeasurable _ _ h3)
    refine step_guard hh hC hA' (fun x hx => ?_) h2
    unfold guardV
    congr 3
    simp only [hf]
    rcases hcell x (hA' hx) with h3 | h3
    · rw [step_base_in h3, step_base_in h3]
    · by_cases h4 : tileOf b q m (x + o) = c
      · rw [step_base_in h4, step_base_in h4]
      · rw [step_base_out h4, step_base_out h4, ite_eq_right h3, ite_eq_right h3]

/-- The first experiment against the second one, given the transfer at fixed statuses, labels and
fields outside an exceptional set. -/
private theorem step_combine (hP : TilePins κ acc exc Cn W s p) (hν : IsProbabilityMeasure ν)
    (hr : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : IsAux s.M s.E w ε δ mid S) (hw : 0 < w)
    {β₁ β₂ : Site (b * m * q) → ℝ} {B R : ℝ} {e₁ e₀ K : ℝ≥0∞} (O : J → Prop)
    {G : Set ((p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ)))} (mG : MeasurableSet G)
    (H : ∀ v : ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × (p.Sk × TileField (b * q)) ×
      (S.Lb × (Site (b * m * q) → ℝ)), v.2 ∉ G → ∀ y : J → ℝ,
      ∫⁻ t, {t | HasCap s.E R (step_lit₁ s S ((v.1, v.2.2), step_comb O w y t))
          (markStr b q s.p pr v.1.1)}.indicator (fun t => ENNReal.ofReal |bondCur β₁ β₂
            (srcCol s.E (step_lit₁ s S ((v.1, v.2.2), step_comb O w y t))
              (markStr b q s.p pr v.1.1) x₀)|) t
            ∂Pins.boxLaw (fun _ : p.J ⊕ J => -w) (fun _ => w) ≤
        e₁ * (∫⁻ t, step_sq s pr x₀ c v.1.1 (step_lit₂ s p S c v t)
            ∂Pins.boxLaw (fun _ : p.J ⊕ J => -w) (fun _ => w) +
          K * Pins.boxLaw (fun _ : p.J ⊕ J => -w) (fun _ => w)
            {t | ¬ HasCap s.E R (step_lit₂ s p S c v t) (step_str₂ s pr c v.1.1)}) + e₀) :
    ∫⁻ ω, (step_good₁ s S pr R w).indicator (fun ω => step_cur s pr x₀ β₁ β₂
        B ω.1.1.1 (step_lit₁ s S (ω.1, fun j => w * ω.2 j))) ω
          ∂((markField p.toTile s ν m).prod S.base).prod (cubeLaw J) ≤
      e₁ * (∫⁻ ω, step_sq s pr x₀ c ω.1.1.1 (step_lit₂ s p S c ω.1 (step_shifts w ω.2))
          ∂((markField p.toTile s ν m).prod (p.base.prod S.base)).prod
            ((cubeLaw p.J).prod (cubeLaw J)) +
        K * (((markField p.toTile s ν m).prod (p.base.prod S.base)).prod
            ((cubeLaw p.J).prod (cubeLaw J))) (step_good₂ s p S c pr R w)ᶜ) +
        (e₀ + ENNReal.ofReal B * (p.base.prod S.base) G) := by
  have i1 := markField_prob (m := m) hP.tile hν hr
  have i2 : IsFiniteMeasure S.base := ⟨(step_base_mass hA).trans_lt ENNReal.one_lt_top⟩
  have i3 : IsProbabilityMeasure p.base := ⟨hP.base_mass⟩
  have i4 := step_box_prob (I := p.J ⊕ J) hw
  -- the two integrands
  set Ψ : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × (S.Lb × (Site (b * m * q) → ℝ))) ×
      (J → ℝ) → ℝ≥0∞ := {ω | HasCap s.E R (step_lit₁ s S ω) (markStr b q s.p pr ω.1.1.1)}.indicator
    fun ω => step_cur s pr x₀ β₁ β₂ B ω.1.1.1 (step_lit₁ s S ω) with hΨ
  have mΨ : Measurable Ψ := (step_meas_val β₁ β₂ B (by fun_prop) (step_meas_lit₁ hA)).indicator
    (step_meas_cap s.E R (step_meas_lit₁ hA) (step_meas_str s.p pr (by fun_prop)))
  have msq : Measurable fun z : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ))) × (p.J ⊕ J → ℝ) =>
        step_sq s pr x₀ c z.1.1.1 (step_lit₂ s p S c z.1 z.2) :=
    step_meas_sq (by fun_prop) (step_meas_lit₂ hA measurable_fst measurable_snd)
  have mcap : MeasurableSet {z : (((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ))) × (p.J ⊕ J → ℝ) |
        ¬ HasCap s.E R (step_lit₂ s p S c z.1 z.2) (step_str₂ s pr c z.1.1.1)} :=
    (step_meas_cap s.E R (step_meas_lit₂ hA measurable_fst measurable_snd)
      (step_meas_str₂ s pr c (by fun_prop))).compl
  set μK := Pins.boxLaw (fun _ : p.J ⊕ J => -w) (fun _ => w) with hμK
  set H' : ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) × (p.Sk × TileField (b * q)) ×
      (S.Lb × (Site (b * m * q) → ℝ)) → ℝ≥0∞ := fun v =>
    e₁ * (∫⁻ t, step_sq s pr x₀ c v.1.1 (step_lit₂ s p S c v t) ∂μK +
      K * μK {t | ¬ HasCap s.E R (step_lit₂ s p S c v t) (step_str₂ s pr c v.1.1)}) + e₀ +
      ENNReal.ofReal B * G.indicator 1 v.2 with hH'
  have mI1 : Measurable fun v : ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ)) =>
        ∫⁻ t, step_sq s pr x₀ c v.1.1 (step_lit₂ s p S c v t) ∂μK := msq.lintegral_prod_right'
  have mI2 : Measurable fun v : ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ)) =>
        μK {t | ¬ HasCap s.E R (step_lit₂ s p S c v t) (step_str₂ s pr c v.1.1)} :=
    measurable_measure_prodMk_left mcap
  have mI3 : Measurable (G.indicator (1 : (p.Sk × TileField (b * q)) ×
      (S.Lb × (Site (b * m * q) → ℝ)) → ℝ≥0∞)) := measurable_one.indicator mG
  have mI4 : Measurable fun v : ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ)) =>
        G.indicator (1 : (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ)) → ℝ≥0∞) v.2 :=
    mI3.comp measurable_snd
  have mI5 : Measurable fun v : ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) ×
      (p.Sk × TileField (b * q)) × (S.Lb × (Site (b * m * q) → ℝ)) =>
        ∫⁻ t, step_sq s pr x₀ c v.1.1 (step_lit₂ s p S c v t) ∂μK +
          K * μK {t | ¬ HasCap s.E R (step_lit₂ s p S c v t) (step_str₂ s pr c v.1.1)} :=
    mI1.add (mI2.const_mul K)
  have mH' : Measurable H' :=
    ((mI5.const_mul e₁).add_const e₀).add
      (mI4.const_mul _)
  have key := step_copy (J := p.J) (μ := markField p.toTile s ν m) (α := p.base) (β := S.base) O hw
    mΨ mH' fun r u q' y => by
      by_cases hG : (u, q') ∈ G
      · have h1 : ∀ ω, Ψ ω ≤ ENNReal.ofReal B := fun ω =>
          (Set.indicator_le_self _ _ _).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
        refine (lintegral_mono fun t => h1 _).trans ((step_const measure_univ.le _).trans ?_)
        simp only [hH']
        rw [Set.indicator_of_mem hG, Pi.one_apply, mul_one]
        exact le_add_self
      · refine le_trans (lintegral_mono fun t => ?_) ((H (r, u, q') hG y).trans le_self_add)
        by_cases ht : HasCap s.E R (step_lit₁ s S ((r, q'), step_comb O w y t))
            (markStr b q s.p pr r.1)
        · have a1 : Ψ ((r, q'), step_comb O w y t) = step_cur s pr x₀ β₁ β₂ B r.1
              (step_lit₁ s S ((r, q'), step_comb O w y t)) := Set.indicator_of_mem ht _
          rw [a1, Set.indicator_of_mem (Set.mem_ofPred_eq.symm ▸ ht)]
          exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
        · have a1 : Ψ ((r, q'), step_comb O w y t) = 0 := Set.indicator_of_notMem ht _
          rw [a1]
          exact zero_le
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (key.trans ?_)
  · rfl
  simp only [hH']
  rw [lintegral_add_right _ (mI4.const_mul _), lintegral_add_right _
    measurable_const, lintegral_const_mul _ mI5, lintegral_add_left mI1,
    lintegral_const_mul _ mI2, add_assoc]
  have e1 := step_shift_int (μ := (markField p.toTile s ν m).prod (p.base.prod S.base)) hw msq
  have e2 := step_shift_set (μ := (markField p.toTile s ν m).prod (p.base.prod S.base)) hw mcap
  refine le_trans (add_le_add (mul_le_mul' le_rfl (add_le_add e1.le (mul_le_mul' le_rfl e2.le)))
    le_rfl) ?_
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · exact step_const (step_mass measure_univ.le (step_mass measure_univ.le (step_base_mass hA))) _
  · rw [lintegral_const_mul _ mI4, lintegral_prod _
      mI4.aemeasurable]
    gcongr
    exact (lintegral_mono fun r => (lintegral_indicator_one mG).le).trans
      (step_const measure_univ.le _)

end Combine

/-! ### The rows -/

/-- The errors of the two experiments and of the transfer. Here `q` is the exponent of the strength
of a mark, `z` the exponent of the base density, `n` the number of sites on a side. -/
private theorem step_rows {κ C Λ Cc D₁ C₃ a₁ D D' a' q z η n r : ℝ} (hκ : 6 ≤ κ) (hC : 0 ≤ C)
    (hΛ : 0 ≤ Λ)
    (hCc : 0 ≤ Cc) (hD₁ : 0 ≤ D₁) (hC₃ : C₃ = Cc + D₁ + 2 * C + Λ / 2 + 2) (hD : D = Cc + D₁ + 2)
    (ha₁ : a₁ = 3 * C₃ + 2 * C + D₁ + 2) (hD' : D ≤ D') (ha' : a₁ ≤ a')
    (hq : 0 ≤ q) (hz : 0 ≤ z) (hqz : η * q + q + z ≤ κ) (hq8 : 8 ≤ Real.exp (η * q)) (hn0 : 0 ≤ n)
    (hn : n ≤ Real.exp (C * κ)) (hr0 : 0 ≤ r) (hr : r ≤ Real.exp (Λ / 2 * κ)) {A : ℝ≥0∞} :
    2 * ((ENNReal.ofReal (Real.exp (η * q)) * ((2 * (2 * (ENNReal.ofReal (Real.exp (-q))⁻¹ *
        (ENNReal.ofReal (Real.exp (-q))⁻¹ * A))) +
      (ENNReal.ofReal (Real.exp (-q))⁻¹ * ENNReal.ofReal (4 * n ^ 2 *
          (Real.sqrt (Real.pi / 2) * r) * (3 / 2 * Real.exp z) * Real.exp (-(C₃ * κ))) +
        (ENNReal.ofReal (Real.exp (-q))⁻¹ * (ENNReal.ofReal (Real.exp (-(D * κ))) +
            2 * ENNReal.ofReal (Real.exp (-(D' * κ)))) +
          ENNReal.ofReal (2 * (3 * Real.exp (C₃ * κ) ^ 2 *
            (Real.exp (-(a₁ * κ)) + Real.exp (-(a' * κ)))) ^ 2)))) +
        ENNReal.ofReal (Real.exp (-q))⁻¹ * ENNReal.ofReal (4 * n ^ 2 *
          (Real.sqrt (Real.pi / 2) * r) * (3 / 2 * Real.exp z) * Real.exp (-(C₃ * κ)))) +
        (ENNReal.ofReal (Real.exp (-((D₁ + 2) * κ))) +
          ENNReal.ofReal (Real.exp (Cc * κ)) * ENNReal.ofReal (Real.exp (-(D * κ))))) +
      (ENNReal.ofReal (Real.exp (Cc * κ)) * ENNReal.ofReal (4 * n ^ 2 *
          (Real.sqrt (Real.pi / 2) * r) * (3 / 2) * Real.exp (-(C₃ * κ))) +
        (ENNReal.ofReal (Real.exp (Cc * κ)) * ENNReal.ofReal (Real.exp (-(D * κ))) +
          ENNReal.ofReal (27 * n ^ 2 * Real.exp (C₃ * κ) ^ 3 * Real.exp (-(a₁ * κ)))))) +
      ENNReal.ofReal (Real.exp (Cc * κ)) * ENNReal.ofReal (Real.exp (-(D * κ))) ≤
    ENNReal.ofReal (Real.exp ((2 + 2 * η) * q)) * A + ENNReal.ofReal (Real.exp (-(D₁ * κ))) := by
  rcases eq_or_ne A ⊤ with rfl | hA
  · have h1 : ENNReal.ofReal (Real.exp ((2 + 2 * η) * q)) ≠ 0 := by
      simpa using Real.exp_pos _
    rw [ENNReal.mul_top (a := ENNReal.ofReal (Real.exp ((2 + 2 * η) * q))) h1, top_add]
    exact le_top
  obtain ⟨a, ha0, rfl⟩ : ∃ a : ℝ, 0 ≤ a ∧ A = ENNReal.ofReal a :=
    ⟨A.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hA).symm⟩
  have k0 : 0 < κ := by linarith
  have hπ : Real.sqrt (Real.pi / 2) ≤ 4 / 3 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    linarith [Real.pi_lt_d2]
  have kC : 0 ≤ C * κ := by positivity
  have kΛ : 0 ≤ Λ * κ := by positivity
  have kc : 0 ≤ Cc * κ := by positivity
  have kD : 0 ≤ D₁ * κ := by positivity
  set y := Real.exp (-((D₁ + 1) * κ)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  -- the number of sites and the inverse root of the variance
  have hnr : 4 * n ^ 2 * (Real.sqrt (Real.pi / 2) * r) * (3 / 2) ≤
      8 * Real.exp ((2 * C + Λ / 2) * κ) := by
    have h1 : n ^ 2 ≤ Real.exp (C * κ) ^ 2 := pow_le_pow_left₀ hn0 hn 2
    have h2 : Real.sqrt (Real.pi / 2) * r ≤ 4 / 3 * Real.exp (Λ / 2 * κ) :=
      mul_le_mul hπ hr hr0 (by norm_num)
    calc _ ≤ 4 * Real.exp (C * κ) ^ 2 * (4 / 3 * Real.exp (Λ / 2 * κ)) * (3 / 2) := by gcongr
      _ = 8 * (Real.exp (C * κ) ^ 2 * Real.exp (Λ / 2 * κ)) := by ring
      _ = _ := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 2
        push_cast
        ring
  have ex : ∀ {u v : ℝ}, u ≤ v → Real.exp u ≤ Real.exp v := fun h => Real.exp_le_exp.2 h
  have r₁ : Real.exp (Cc * κ) * (4 * n ^ 2 * (Real.sqrt (Real.pi / 2) * r) * (3 / 2) *
      Real.exp (-(C₃ * κ))) ≤ 8 * y := by
    calc _ ≤ Real.exp (Cc * κ) * (8 * Real.exp ((2 * C + Λ / 2) * κ) * Real.exp (-(C₃ * κ))) := by
          gcongr
      _ = 8 * Real.exp (Cc * κ + ((2 * C + Λ / 2) * κ + -(C₃ * κ))) := by
          rw [Real.exp_add, Real.exp_add]
          ring
      _ ≤ _ := by
          gcongr
          refine ex ?_
          rw [hC₃]
          linarith
  have r₂ : Real.exp (η * q) * (Real.exp q * (4 * n ^ 2 * (Real.sqrt (Real.pi / 2) * r) *
      (3 / 2 * Real.exp z) * Real.exp (-(C₃ * κ)))) ≤ 8 * y := by
    calc _ = Real.exp (η * q) * Real.exp q * Real.exp z * Real.exp (-(C₃ * κ)) *
          (4 * n ^ 2 * (Real.sqrt (Real.pi / 2) * r) * (3 / 2)) := by ring
      _ ≤ Real.exp (η * q) * Real.exp q * Real.exp z * Real.exp (-(C₃ * κ)) *
          (8 * Real.exp ((2 * C + Λ / 2) * κ)) := by gcongr
      _ = 8 * Real.exp (η * q + q + z + -(C₃ * κ) + (2 * C + Λ / 2) * κ) := by
          simp only [Real.exp_add]
          ring
      _ ≤ _ := by
          gcongr
          refine ex ?_
          rw [hC₃]
          linarith
  have r₃ : Real.exp (Cc * κ) * Real.exp (-(D * κ)) ≤ y := by
    rw [← Real.exp_add]
    refine ex ?_
    rw [hD]
    linarith
  have r₄ : Real.exp (-((D₁ + 2) * κ)) ≤ y := ex (by linarith)
  have r₅ : Real.exp (η * q) * (Real.exp q * Real.exp (-(D * κ))) ≤ y := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine ex ?_
    rw [hD]
    linarith
  have r₆ : Real.exp (η * q) * (Real.exp q * Real.exp (-(D' * κ))) ≤ y := by
    refine le_trans ?_ r₅
    gcongr
  have r₇ : 27 * n ^ 2 * Real.exp (C₃ * κ) ^ 3 * Real.exp (-(a₁ * κ)) ≤ 27 * y := by
    calc _ ≤ 27 * Real.exp (C * κ) ^ 2 * Real.exp (C₃ * κ) ^ 3 * Real.exp (-(a₁ * κ)) := by gcongr
      _ = 27 * Real.exp (2 * (C * κ) + 3 * (C₃ * κ) + -(a₁ * κ)) := by
          rw [Real.exp_add, Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
          push_cast
          ring
      _ ≤ _ := by
          gcongr
          refine ex ?_
          rw [ha₁]
          linarith
  have hC₃0 : 0 ≤ C₃ := by linarith
  have k3 : 0 ≤ C₃ * κ := by positivity
  have r₈ : Real.exp (η * q) * (2 * (3 * Real.exp (C₃ * κ) ^ 2 *
      (Real.exp (-(a₁ * κ)) + Real.exp (-(a' * κ)))) ^ 2) ≤ 72 * y := by
    have h1 : Real.exp (-(a' * κ)) ≤ Real.exp (-(a₁ * κ)) := by gcongr
    calc _ ≤ Real.exp (η * q) * (2 * (3 * Real.exp (C₃ * κ) ^ 2 *
          (Real.exp (-(a₁ * κ)) + Real.exp (-(a₁ * κ)))) ^ 2) := by gcongr
      _ = 72 * (Real.exp (η * q) * (Real.exp (C₃ * κ) ^ 4 * Real.exp (-(a₁ * κ)) ^ 2)) := by ring
      _ = 72 * Real.exp (η * q + (4 * (C₃ * κ) + 2 * -(a₁ * κ))) := by
          rw [Real.exp_add, Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
          push_cast
          ring
      _ ≤ _ := by
          gcongr
          refine ex ?_
          rw [ha₁]
          linarith
  have r₉ : 300 * y ≤ Real.exp (-(D₁ * κ)) := by
    have h1 : Real.exp (-(D₁ * κ)) = Real.exp κ * y := by
      rw [hy, ← Real.exp_add]
      congr 1
      ring
    have h2 : (300 : ℝ) ≤ Real.exp κ := by
      calc (300 : ℝ) ≤ 2.7 ^ 6 := by norm_num
        _ ≤ Real.exp 1 ^ 6 := by
          gcongr
          linarith [Real.exp_one_gt_d9]
        _ = Real.exp 6 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ _ := ex hκ
    rw [h1]
    gcongr
  have r₀ : 8 * (Real.exp (η * q) * (Real.exp q * Real.exp q)) ≤ Real.exp ((2 + 2 * η) * q) := by
    calc _ ≤ Real.exp (η * q) * (Real.exp (η * q) * (Real.exp q * Real.exp q)) := by gcongr
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  have hinv : (Real.exp (-q))⁻¹ = Real.exp q := by rw [Real.exp_neg, inv_inv]
  rw [hinv]
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
  rw [e2]
  have hs0 : 0 ≤ Real.sqrt (Real.pi / 2) := Real.sqrt_nonneg _
  repeat first
    | rw [← ENNReal.ofReal_mul (by positivity)]
    | rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have r₀' := mul_le_mul_of_nonneg_right r₀ ha0
  linarith

/-! ### Thresholds -/

/-- Powers of the size below one, against the size. -/
private theorem step_pow_row (a : ℝ) {r : ℝ} (hr : r < 1) :
    ∀ᶠ κ : ℝ in Filter.atTop, a * κ ^ r ≤ κ / 4 := by
  have h1 := tendsto_rpow_neg_atTop (y := 1 - r) (by linarith)
  have h2 := (h1.const_mul a)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num),
    Filter.eventually_gt_atTop 0] with κ h3 h4
  have h5 : κ ^ r = κ ^ (-(1 - r)) * κ := by
    rw [← Real.rpow_add_one h4.ne']
    congr 1
    ring
  rw [h5, ← mul_assoc]
  nlinarith

/-- The thresholds of the size for the strength `e^{-c κ^{0.9}}` of a mark. -/
private theorem step_thresholds {c η : ℝ} (W : ℝ) (hc : 0 < c) (hη : 0 < η) :
    ∃ κ₀ : ℝ, ∀ κ : ℝ, κ₀ ≤ κ →
    η * (c * κ ^ (9 / 10 : ℝ)) + c * κ ^ (9 / 10 : ℝ) + κ ^ (0.85 : ℝ) ≤ κ ∧
      8 ≤ Real.exp (η * (c * κ ^ (9 / 10 : ℝ))) ∧
        2 * Real.exp (-(c * κ ^ (9 / 10 : ℝ))) ≤ κ ^ (-W) := by
  have h1 := step_pow_row ((η + 1) * c) (show (9 / 10 : ℝ) < 1 by norm_num)
  have h2 := step_pow_row 1 (show (0.85 : ℝ) < 1 by norm_num)
  have h3 := (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).const_mul_atTop
    (show 0 < η * c by positivity)
  have h4 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).bound
    (show 0 < c / (2 * (|W| + 1)) by positivity)
  have h5 := (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).const_mul_atTop
    (show 0 < c / 2 by positivity)
  obtain ⟨κ₀, H⟩ := Filter.eventually_atTop.1 (h1.and (h2.and ((h3.eventually_ge_atTop 8).and
    (h4.and ((h5.eventually_ge_atTop 1).and (Filter.eventually_ge_atTop 1))))))
  refine ⟨κ₀, fun κ hκ => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := H κ hκ
  have k0 : 0 < κ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [one_mul] at g2
    nlinarith
  · linarith [Real.add_one_le_exp (η * (c * κ ^ (9 / 10 : ℝ)))]
  · have g7 : 0 ≤ Real.log κ := Real.log_nonneg g6
    rw [Real.norm_of_nonneg g7, Real.norm_of_nonneg (by positivity)] at g4
    have g8 : W * Real.log κ ≤ c / 2 * κ ^ (9 / 10 : ℝ) := by
      calc W * Real.log κ ≤ (|W| + 1) * Real.log κ := by
            gcongr
            linarith [le_abs_self W]
        _ ≤ (|W| + 1) * (c / (2 * (|W| + 1)) * κ ^ (9 / 10 : ℝ)) := by gcongr
        _ = _ := by field_simp
    have g9 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [Real.rpow_def_of_pos k0 (-W)]
    calc 2 * Real.exp (-(c * κ ^ (9 / 10 : ℝ))) ≤
          Real.exp 1 * Real.exp (-(c * κ ^ (9 / 10 : ℝ))) := by gcongr
      _ = Real.exp (1 + -(c * κ ^ (9 / 10 : ℝ))) := by rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The layout for a larger exponent. -/
private theorem step_layout_mono {N : ℕ} [NeZero N] {I : Type*} [Fintype I] {κ Cn Cn' h ρ : ℝ}
    {cell : I → Finset (Site N)} {pos : I → Site N} (hκ : 1 ≤ κ) (hC : Cn ≤ Cn')
    (H : IsLayout κ Cn h ρ cell pos) : IsLayout κ Cn' h ρ cell pos :=
  { H with
    card := H.card.trans (Real.rpow_le_rpow_of_exponent_le hκ hC)
    regime := H.regime.imp_right fun h1 =>
      ⟨h1.1, (Real.rpow_le_rpow_of_exponent_le hκ (by linarith)).trans h1.2.1, h1.2.2⟩ }

/-- A rectangle is not empty. -/
private theorem step_box_ne {N : ℕ} {h b C : ℝ} {Q : Finset (Site N)} (H : IsBox h b C Q) :
    Q.Nonempty := by
  obtain ⟨a, m₁, m₂, rfl, h1, h2, -⟩ := H
  refine ⟨a, ?_⟩
  rw [Packet.latBox, Finset.mem_image]
  exact ⟨(0, 0), by simp; omega, by simp⟩

/-! ### One tile with given auxiliary pins -/

section Tile

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- A site of the core of radius `r` is near the centre of its tile. -/
private theorem step_core_near {r : ℕ} {x : Site (b * m * q)} (hx : x ∈ coreOf b q m r) :
    torusDist x (centreSite b q m (tileOf b q m x)) ≤ r := by
  have h := step_core_dist (tileOf b q m x) (i := tilePos b q m x) hx
  rwa [step_site_tile rfl] at h

/-- The middle parts of the cells of ring and gap are outside the cores and in the square of radius
`76 √κ`. -/
private theorem step_mid_in {κ Cn h ρ : ℝ} {rc : ℕ} {ι : Type}
    {cell mid : ι → Finset (Site (b * m * q))}
    (hG : IsGrid h ρ (Real.sqrt κ) rc (centreSite b q m) cell mid) (hκ : 0 < κ) {c : Site m}
    {J : Finset ι} {I : Type} [Fintype I] {core : I → Finset (Site (b * m * q))}
    {pos : I ⊕ J → Site (b * m * q)}
    (hL : IsLayout κ Cn h ρ (step_cells c core fun i : J => cell i) pos) (i : J)
    {x : Site (b * m * q)} (hx : x ∈ mid i) :
    x ∉ coreOf b q m rc ∧ sdist h x (centreSite b q m c) < 80 * Real.sqrt κ := by
  have h1 := hG.mid_sub i hx
  refine ⟨fun h2 => ?_, ?_⟩
  · exact absurd (step_core_near h2) (not_le.2 ((hG.cover x).1 ⟨i, h1⟩ _))
  · have h2 := hL.upper (Sum.inr i) (x - centreSite b q m c) (Finset.mem_image_of_mem _ h1)
    rw [step_sd_sub] at h2
    have h3 : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
    linarith

/-- The chart interiors are not next to the cores. -/
private theorem step_reg_far {κ h ρ : ℝ} {s : TileScale} {ι : Type}
    {cell mid : ι → Finset (Site (b * m * q))}
    (hG : IsGrid h ρ (Real.sqrt κ) s.rc (centreSite b q m) cell mid) {w ε δ : ℝ} {J : Finset ι}
    {S : PinSys (b * m * q) J} (hA : IsAux s.M s.E w ε δ (fun i : J => mid i) S)
    (hreg : 17 * h ≤ ρ ∨ ∀ l, S.reg l = ∅) (hh : 0 < h) (l : S.Lb) {x : Site (b * m * q)}
    (hx : x ∈ S.reg l) {y : Site (b * m * q)} (hy : y ∈ coreOf b q m s.rc) :
    2 ≤ torusDist x y := by
  rcases hreg with h1 | h1
  · obtain ⟨j, hj⟩ := hA.reg_sub l x hx
    have h2 : y ∉ cell j := fun h3 =>
      absurd (step_core_near hy) (not_le.2 ((hG.cover y).1 ⟨j, h3⟩ _))
    have h3 := hG.margin j x hj y h2
    unfold sdist at h3
    by_contra h4
    have h5 : (torusDist x y : ℝ) ≤ 1 := by exact_mod_cast (by omega : torusDist x y ≤ 1)
    nlinarith
  · rw [h1 l] at hx
    exact absurd hx (Set.notMem_empty x)

/-- The bonds of the piece of a cut have no end in a chart interior. -/
private theorem step_reg_flat {h ρ L : ℝ} {s : TileScale} {ι : Type}
    {mid : ι → Finset (Site (b * m * q))}
    {o : Site (b * m * q)} {β₁ β₂ : Site (b * m * q) → ℝ} (hβ : IsPiece h ρ L mid o β₁ β₂)
    {w ε δ : ℝ} {J : Finset ι} {S : PinSys (b * m * q) J}
    (hA : IsAux s.M s.E w ε δ (fun i : J => mid i) S)
    (hreg : 17 * h ≤ ρ ∨ ∀ l, S.reg l = ∅) (hh : 0 < h) (l : S.Lb) (x : Site (b * m * q)) :
    (β₁ x ≠ 0 → x ∉ S.reg l ∧ x + (1, 0) ∉ S.reg l) ∧
      (β₂ x ≠ 0 → x ∉ S.reg l ∧ x + (0, 1) ∉ S.reg l) := by
  rcases hreg with h1 | h1
  · have h2 : 8 * h ≤ ρ := by linarith
    have h3 : ∀ y : Site (b * m * q), sdist h y y ≤ ρ / 64 := fun y => by
      rw [step_sd_self]
      linarith
    refine ⟨fun hx => ⟨fun h4 => ?_, fun h4 => ?_⟩, fun hx => ⟨fun h4 => ?_, fun h4 => ?_⟩⟩ <;>
      obtain ⟨j, hj⟩ := hA.reg_sub l _ h4
    · exact hx (hβ.flat₁ h2 j _ hj x (Or.inl (h3 _)))
    · exact hx (hβ.flat₁ h2 j _ hj x (Or.inr (h3 _)))
    · exact hx (hβ.flat₂ h2 j _ hj x (Or.inl (h3 _)))
    · exact hx (hβ.flat₂ h2 j _ hj x (Or.inr (h3 _)))
  · simp [h1 l]

/-- The sites of the square of radius `76 √κ` are in the tile or outside the cores. -/
private theorem step_cell_in {κ h ρ : ℝ} {rc : ℕ} (hf : TileFrame κ h ρ b q rc)
    (hκ : 1 ≤ κ) {c : Site m}
    {x : Site (b * m * q)} (hx : sdist h x 0 ≤ 76 * Real.sqrt κ) :
    tileOf b q m (x + centreSite b q m c) = c ∨ x + centreSite b q m c ∉ coreOf b q m rc := by
  by_contra! hc
  obtain ⟨h1, h2⟩ := hc
  have h3 := step_core_near h2
  have h4 := step_ctr_dist (b := b) (q := q) h1
  set y := x + centreSite b q m c with hy
  have h5 := step_sd_tri hf.mesh.1.le (centreSite b q m (tileOf b q m y)) y (centreSite b q m c)
  rw [step_sd_comm h _ y, ← step_sd_add h x] at h5
  have h6 : h * (b * q : ℕ) ≤ sdist h (centreSite b q m (tileOf b q m y)) (centreSite b q m c) := by
    unfold sdist
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h4) hf.mesh.1.le
  have h7 : sdist h y (centreSite b q m (tileOf b q m y)) ≤ h * rc := by
    unfold sdist
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h3) hf.mesh.1.le
  have h8 := hf.pitch.1
  have h9 := hf.core.2
  have h10 := hf.mesh.2
  have h11 : 1 ≤ Real.sqrt κ := Real.one_le_sqrt.2 hκ
  linarith

end Tile

/-- (51.4) [eq:P79] for given auxiliary pins, when the chart interiors are empty or the scale of the
cells is larger than the mesh. -/
private theorem step_current : ∀ Λ C c D₁ Cc η' : ℝ, 0 < Λ → 0 < c → 0 < D₁ → 0 < Cc → 0 < η' →
    ∃ D a₁ : ℝ, 0 < D ∧ 0 < a₁ ∧ ∀ D' a' Cn : ℝ, D ≤ D' → a₁ ≤ a' → 7 ≤ Cn →
    ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∃ κ₀ : ℝ, ∀ (κ ρ : ℝ) (b q m : ℕ) [NeZero b] [NeZero q]
    [NeZero m] (s : TileScale) (p : PinTile b q) (ν : Measure ℝ),
    TileSetting κ₀ Λ C c D' a' Cn W κ ρ m s p ν → 5 ≤ m →
    let h := Real.sqrt (κ / s.M)
    ∀ (ι : Type) [Fintype ι] (cell mid : ι → Finset (Site (b * m * q))),
    IsGrid h ρ (Real.sqrt κ) s.rc (centreSite b q m) cell mid →
    (ρ = h → ∀ i, ∃ x, cell i = {x}) → ∀ c' : Site m,
    let o := centreSite b q m c'
    let J := nearCells h (Real.sqrt κ) cell o
    ∀ S : PinSys (b * m * q) J, IsAux s.M s.E (κ ^ (-W)) (Real.exp (-(a₁ * κ)))
      (Real.exp (-(D * κ))) (fun i : J => mid i) S →
    (17 * h ≤ ρ ∨ ∀ l, S.reg l = ∅) →
    ∀ (pr : Site (b * m * q) → ℝ) (x₀ : Site (b * m * q)),
    IsFarSource h (Real.sqrt κ) o pr x₀ → ∀ β₁ β₂ : Site (b * m * q) → ℝ,
    IsPiece h ρ (Real.sqrt κ) mid o β₁ β₂ →
    ∫⁻ r, ENNReal.ofReal (min (Real.exp (Cc * κ)) |bondCur β₁ β₂
        (srcCol s.E (fun x => r.2 x / Real.sqrt s.M) (markStr b q s.p pr r.1) x₀)|)
          ∂markField p.toTile s ν m ≤
      ENNReal.ofReal (Real.exp ((2 + η') * (c * κ ^ (9 / 10 : ℝ)))) *
        ∫⁻ r, ENNReal.ofReal (absorbed s pr x₀ r o) ∂markField p.toTile s ν m +
      ENNReal.ofReal (Real.exp (-(D₁ * κ))) := by
  intro Λ C c D₁ Cc η' hΛ hc hD₁ hCc hη'
  set Cp := max C 0 with hCp
  have hC0 : 0 ≤ Cp := le_max_right _ _
  set C₃ := Cc + D₁ + 2 * Cp + Λ / 2 + 2 with hC₃
  set D := Cc + D₁ + 2 with hD
  set a₁ := 3 * C₃ + 2 * Cp + D₁ + 2 with ha₁
  have hC₃0 : 0 < C₃ := by positivity
  have hD0 : 0 < D := by positivity
  have ha0 : 0 < a₁ := by positivity
  refine ⟨D, a₁, hD0, ha0, fun D' a' Cn hD' ha' hCn => ?_⟩
  -- the guard, the layout and the transfer
  set CA := max Λ (2 * Cp) + 1 with hCA
  have cA1 : Λ ≤ CA := by linarith [le_max_left Λ (2 * Cp)]
  have cA2 : 2 * Cp ≤ CA := by linarith [le_max_right Λ (2 * Cp)]
  have cA3 : 1 ≤ CA := by linarith [le_max_left Λ (2 * Cp)]
  obtain ⟨Cg, r₀, hCg, HG⟩ := guard_tail CA D (by linarith) hD0
  obtain ⟨K₁, HL⟩ := tile_layout Cn hCn
  set Ct := max (max Cn 42 + 1) (Λ / 2) with hCt
  have ct1 : max Cn 42 + 1 ≤ Ct := le_max_left _ _
  have ct2 : Λ / 2 ≤ Ct := le_max_right _ _
  have ct3 : 7 ≤ Ct := by linarith [le_max_right Cn 42]
  obtain ⟨W₀, HT⟩ := step_transfer (max Cg 1) Ct (le_max_right _ _) ct3
  refine ⟨W₀, fun W hW => ?_⟩
  obtain ⟨K₂, HT⟩ := HT W hW C₃ (D₁ + 2) (η' / 2 * c) hC₃0.le (by linarith) (by positivity)
  obtain ⟨K₃, HR⟩ := step_thresholds W hc (half_pos hη')
  refine ⟨max (max (max r₀ K₁) (max K₂ K₃)) 16, ?_⟩
  intro κ ρ b q m _ _ _ s p ν hS hm h ι _ cell mid hG hG1 c' o J S hA hreg pr x₀ hs β₁ β₂ hβ
  have hκ := hS.size
  simp only [max_le_iff] at hκ
  obtain ⟨⟨⟨k1, k2⟩, k3, k4⟩, k5⟩ := hκ
  have k0 : 0 < κ := by linarith
  obtain ⟨t1, t2, t3⟩ := HR κ k4
  have hP := hS.pins
  have hν := hS.prob
  have hf := hS.frame
  have hh : 0 < h := hf.mesh.1
  have hM : 0 < s.M := by linarith [hS.scale.1]
  have L0 : 0 < Real.sqrt κ := Real.sqrt_pos.2 k0
  have L4 : 4 ≤ Real.sqrt κ := Real.le_sqrt_of_sq_le (by linarith)
  have hq0 : 0 < c * κ ^ (9 / 10 : ℝ) := by positivity
  have hσ : 0 < s.p ∧ s.p ≤ 1 := by
    rw [hS.strength]
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩
  have hw : 0 < κ ^ (-W) := by positivity
  -- the layout
  have hne : ∀ i, (mid i).Nonempty := fun i => by
    obtain ⟨Q, hQ, hb⟩ := hG.mid_box i
    exact (step_box_ne hb).mono hQ
  choose pt hpt using hne
  obtain ⟨core, HL⟩ := HL κ h ρ b q m s.rc k2 hf hm p.J p.pos hP.pos_inj hP.pos_core hP.card_le
    hS.net ι cell mid hG hG1 c'
  have HL' : ∀ pos₂ : J → Site (b * m * q), (∀ i : J, pos₂ i ∈ mid i) →
      IsLayout κ Ct h ρ (step_cells c' core fun i : J => cell i)
        (Sum.elim (fun j => siteOf b q m c' (p.pos j) - o) fun i : J => pos₂ i - o) :=
    fun pos₂ hp => step_layout_mono (by linarith) ct1 (HL pos₂ hp)
  have hL₀ := HL' (fun i => pt i) fun i => hpt i
  have hin : ∀ i : J, ∀ x ∈ mid i, x ∉ coreOf b q m s.rc ∧
      sdist h x (centreSite b q m c') < 80 * Real.sqrt κ := fun i x hx =>
    step_mid_in hG k0 hL₀ i hx
  have hfar : ∀ l, ∀ x ∈ S.reg l, ∀ y ∈ coreOf b q m s.rc, 2 ≤ torusDist x y :=
    fun l x hx y hy => step_reg_far hG hA hreg hh l hx hy
  have hcore : ∀ i ∈ tileSquare b q s.rc,
      sdist h (siteOf b q m c' i) (centreSite b q m c') < 80 * Real.sqrt κ := fun i hi => by
    have g1 : (torusDist (siteOf b q m c' i) (centreSite b q m c') : ℝ) ≤ s.rc := by
      exact_mod_cast step_core_dist c' hi
    have g2 := mul_le_mul_of_nonneg_left g1 hh.le
    have g3 := hf.core.2
    have g4 := hf.mesh.2
    unfold sdist
    linarith
  have hflat := fun l x => step_reg_flat hβ hA hreg hh l x
  -- the smallness of the errors against the cap
  have hacc : Real.exp (-(a' * κ)) ≤ Real.exp (-(a₁ * κ)) := by gcongr
  have hRε : Real.exp (C₃ * κ) * (Real.exp (-(a₁ * κ)) + Real.exp (-(a' * κ))) ≤ 1 / 2 := by
    have g1 : Real.exp (C₃ * κ) * Real.exp (-(a₁ * κ)) ≤ 1 / 4 := by
      rw [← Real.exp_add]
      have g2 : C₃ * κ + -(a₁ * κ) ≤ -2 := by
        have g3 : 0 ≤ (2 * C₃ + 2 * Cp + D₁) * κ := by positivity
        rw [ha₁]
        linarith
      refine (Real.exp_le_exp.2 g2).trans ?_
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      calc (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith [Real.exp_one_gt_d9]
        _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
    have g2 := mul_le_mul_of_nonneg_left hacc (Real.exp_pos (C₃ * κ)).le
    linarith
  have hRε₁ : Real.exp (C₃ * κ) * Real.exp (-(a₁ * κ)) ≤ 1 / 2 := by
    refine le_trans ?_ hRε
    gcongr
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  -- the exceptional set of the guard
  set A : Finset (Site (b * m * q)) := Finset.univ.filter fun x =>
    sdist h x 0 ≤ 76 * Real.sqrt κ with hAdef
  have hsize : ((b * m * q : ℕ) : ℝ) ≤ Real.exp (Cp * κ) :=
    hS.sites.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) k0.le))
  have hAcard : (A.card : ℝ) ≤ Real.exp (CA * κ) := by
    have g1 : (A.card : ℝ) ≤ ((b * m * q : ℕ) : ℝ) ^ 2 := by
      have g2 := Finset.card_le_univ A
      rw [Fintype.card_prod, ZMod.card] at g2
      rw [sq]
      exact_mod_cast g2
    refine g1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hsize 2).trans ?_)
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith
  have hz : 0 ≤ κ ^ (0.85 : ℝ) := by positivity
  have hzκ : κ ^ (0.85 : ℝ) ≤ CA * κ := by
    have g1 : 0 ≤ η' / 2 * (c * κ ^ (9 / 10 : ℝ)) := by positivity
    nlinarith
  obtain ⟨G, mG, hG₁, hG₂⟩ := step_guard_le (c := c') (o := o) (A := A) (C := Cg) (C' := max Cg 1)
    (η := Real.exp (-(D * κ))) (d := 4 - s.E) (K := Real.exp (CA * κ)) (h := h) hP hA hh.le
    (le_max_left _ _) (Real.exp_le_exp.2 hzκ)
    (fun x hx => step_cell_in hf (by linarith) (Finset.mem_filter.1 hx).2) fun β hβ' => by
      have g1 := HG κ κ s.M (4 - s.E) k1 (by linarith) le_rfl hS.scale.2
        (hS.energy.1.trans (mul_le_mul_of_nonneg_right cA1 k0.le))
        (hS.energy.2.trans (mul_le_mul_of_nonneg_right cA1 k0.le)) (b * m * q) A β
        (by linarith [hL₀.room]) hAcard hβ'
      rwa [div_self k0.ne', Real.sqrt_one] at g1
  -- the transfer
  have hcomb := step_combine (c := c') (x₀ := x₀) (β₁ := β₁) (β₂ := β₂)
    (B := Real.exp (Cc * κ)) (R := Real.exp (C₃ * κ)) (pr := pr)
    (e₁ := ENNReal.ofReal (Real.exp (η' / 2 * (c * κ ^ (9 / 10 : ℝ)))))
    (e₀ := ENNReal.ofReal (Real.exp (-((D₁ + 2) * κ)))) (K := ENNReal.ofReal s.p⁻¹)
    hP hν hS.range hA
    hw (fun i => IsOuter κ h (step_cells c' core fun i : J => cell i) (Sum.inr i)) mG
    fun v hv y => by
      have hLv := HL' (S.pos v.2.2.1) (hA.pos_mem v.2.2.1)
      have e : (Sum.elim (fun j => siteOf b q m c' (p.pos j) - o)
          fun i : J => S.pos v.2.2.1 i - o) =
          fun k => Sum.elim (fun j => siteOf b q m c' (p.pos j)) (S.pos v.2.2.1) k - o := by
        funext k
        rcases k with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr]
      rw [e] at hLv
      have g1 := HT κ ρ b q m s p J core (fun i : J => cell i) (S.pos v.2.2.1) c' k3 hS.scale.2
        (hS.energy.1.trans (mul_le_mul_of_nonneg_right (by linarith) k0.le)) hf hLv hP.pos_core
        v.2.1.2 v.2.2.2 v.1.2 (hG₂ v.2 hv v.1.2 _ fun x hx => by
          obtain ⟨k, hk⟩ := hx
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hLv.upper k x hk⟩))
        pr x₀ hs hσ.1 hσ.2 (by rw [hS.strength]; exact t3) ι mid β₁ β₂ hβ
        (fun i => ⟨i, hA.pos_mem v.2.2.1 i⟩) v.1.1 y
      rw [show η' / 2 * c * κ ^ (0.9 : ℝ) = η' / 2 * (c * κ ^ (9 / 10 : ℝ)) by
        rw [show (0.9 : ℝ) = 9 / 10 by norm_num]; ring] at g1
      exact g1
  have hfirst := step_first_exp (B := Real.exp (Cc * κ)) (C₃ := C₃) (κ := κ) hP.tile
    hν hS.range hA hM
    (Real.exp_pos _).le hin hs ⟨hσ.1.le, hσ.2⟩ hβ.size (fun l x => (hflat l x).1)
    (fun l x => (hflat l x).2) hRε₁
  have hsecond := step_second_exp (C₃ := C₃) hP hν hS.range hA hw.le hM hin hfar hcore hs L0 hσ
      hP.amp_eq
    hRε
  have hcap := step_good₂_le (c := c') hP hν hS.range hA hM ⟨hσ.1.le, hσ.2⟩ hs.size C₃
  -- the sum
  have hM2 : Real.sqrt s.M ≤ Real.exp (Λ / 2 * κ) := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    rw [← Real.exp_log hM]
    refine Real.exp_le_exp.2 ?_
    have := hS.energy.1
    push_cast
    linarith
  have hrows := step_rows (κ := κ) (C := Cp) (Λ := Λ) (Cc := Cc) (D₁ := D₁) (D := D) (D' := D')
    (a' := a') (q := c * κ ^ (9 / 10 : ℝ)) (z := κ ^ (0.85 : ℝ)) (η := η' / 2)
        (by linarith) hC0 hΛ.le
    hCc.le hD₁.le hC₃ hD ha₁ hD' ha' hq0.le hz t1 t2 (Nat.cast_nonneg (b * m * q)) hsize
    (Real.sqrt_nonneg s.M) hM2 (A := ∫⁻ r, ENNReal.ofReal (absorbed s pr x₀ r o)
      ∂markField p.toTile s ν m)
  rw [show 2 + 2 * (η' / 2) = 2 + η' by ring] at hrows
  refine le_trans ?_ hrows
  refine hfirst.trans ?_
  rw [← hS.strength]
  refine add_le_add (mul_le_mul' le_rfl (add_le_add (hcomb.trans ?_) le_rfl)) le_rfl
  exact add_le_add (mul_le_mul' le_rfl (add_le_add hsecond (mul_le_mul' le_rfl hcap)))
    (add_le_add le_rfl (mul_le_mul' le_rfl hG₁))

/-- A site in the middle part of each cell of the square of radius `75 √κ`, and the number of
these cells. -/
private theorem step_points : ∀ Cn : ℝ, 7 ≤ Cn → ∃ κ₀ : ℝ, ∀ (κ h ρ : ℝ) (b q m rc : ℕ) [NeZero b]
    [NeZero q] [NeZero m], κ₀ ≤ κ → TileFrame κ h ρ b q rc → 5 ≤ m →
    ∀ (I : Type) [Fintype I] (pos : I → Fin (b * q) × Fin (b * q)), Function.Injective pos →
    (∀ j, pos j ∈ tileSquare b q rc) → (Fintype.card I : ℝ) ≤ κ ^ Cn →
    IsCoreNet κ Cn h ρ rc pos →
    ∀ (ι : Type) [Fintype ι] (cell mid : ι → Finset (Site (b * m * q))),
    IsGrid h ρ (Real.sqrt κ) rc (centreSite b q m) cell mid →
    (ρ = h → ∀ i, ∃ x, cell i = {x}) → ∀ c : Site m,
    let J := nearCells h (Real.sqrt κ) cell (centreSite b q m c)
    ∃ pt : J → Site (b * m * q), (∀ i : J, pt i ∈ mid i) ∧ Function.Injective pt ∧
      (J.card : ℝ) ≤ κ ^ (max Cn 42 + 1) := by
  intro Cn hCn
  obtain ⟨K, HL⟩ := tile_layout Cn hCn
  refine ⟨K, ?_⟩
  intro κ h ρ b q m rc _ _ _ hκ hf hm I _ pos hinj hcore hcard hnet ι _ cell mid hG hG1 c J
  have hne : ∀ i, (mid i).Nonempty := fun i => by
    obtain ⟨Q, hQ, hb⟩ := hG.mid_box i
    exact (step_box_ne hb).mono hQ
  choose pt hpt using hne
  refine ⟨fun i => pt i, fun i => hpt i, fun i j hij => ?_, ?_⟩
  · by_contra hne
    exact Finset.disjoint_left.1 (hG.disj i j fun h => hne (Subtype.ext h))
      (hG.mid_sub _ (hpt i)) (by rw [show pt i = pt j from hij]; exact hG.mid_sub _ (hpt j))
  · obtain ⟨core, hcore⟩ := HL κ h ρ b q m rc hκ hf hm I pos hinj hcore hcard hnet ι cell mid hG
      hG1 c
    refine le_trans ?_ (hcore (fun i => pt i) fun i => hpt i).card
    rw [Fintype.card_sum, Fintype.card_coe]
    push_cast
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-! ### One tile -/

/-- (51.4) [eq:P79] for given auxiliary pins in ring and gap. The order of the constants: `D₁`, the
threshold `Cc` of the current and `η'`, then the exceptional order `D` and the accuracy `a₁`, then
the tile, `W` and `κ₀`. -/
theorem current_of_aux : ∀ Λ C c D₁ Cc η' : ℝ, 0 < Λ → 0 < c → 0 < D₁ → 0 < Cc → 0 < η' →
    ∃ D a₁ : ℝ, 0 < D ∧ 0 < a₁ ∧ ∀ D' a' Cn : ℝ, D ≤ D' → a₁ ≤ a' → 7 ≤ Cn →
    ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∃ κ₀ : ℝ, ∀ (κ ρ : ℝ) (b q m : ℕ) [NeZero b] [NeZero q]
    [NeZero m] (s : TileScale) (p : PinTile b q) (ν : Measure ℝ),
    TileSetting κ₀ Λ C c D' a' Cn W κ ρ m s p ν → 5 ≤ m →
    let h := Real.sqrt (κ / s.M)
    ∀ (ι : Type) [Fintype ι] (cell mid : ι → Finset (Site (b * m * q))),
    IsGrid h ρ (Real.sqrt κ) s.rc (centreSite b q m) cell mid →
    (ρ = h → ∀ i, ∃ x, cell i = {x}) → ∀ c' : Site m,
    let o := centreSite b q m c'
    let J := nearCells h (Real.sqrt κ) cell o
    ∀ S : PinSys (b * m * q) J, IsAux s.M s.E (κ ^ (-W)) (Real.exp (-(a₁ * κ)))
      (Real.exp (-(D * κ))) (fun i : J => mid i) S →
    ∀ (pr : Site (b * m * q) → ℝ) (x₀ : Site (b * m * q)),
    IsFarSource h (Real.sqrt κ) o pr x₀ → ∀ β₁ β₂ : Site (b * m * q) → ℝ,
    IsPiece h ρ (Real.sqrt κ) mid o β₁ β₂ →
    ∫⁻ r, ENNReal.ofReal (min (Real.exp (Cc * κ)) |bondCur β₁ β₂
        (srcCol s.E (fun x => r.2 x / Real.sqrt s.M) (markStr b q s.p pr r.1) x₀)|)
          ∂markField p.toTile s ν m ≤
      ENNReal.ofReal (Real.exp ((2 + η') * (c * κ ^ (9 / 10 : ℝ)))) *
        ∫⁻ r, ENNReal.ofReal (absorbed s pr x₀ r o) ∂markField p.toTile s ν m +
      ENNReal.ofReal (Real.exp (-(D₁ * κ))) := by
  intro Λ C c D₁ Cc η' h1 h2 h3 h4 h5
  obtain ⟨D, a₁, hD, ha, H⟩ := step_current Λ C c D₁ Cc η' h1 h2 h3 h4 h5
  refine ⟨D, a₁, hD, ha, fun D' a' Cn hD' ha' hCn => ?_⟩
  obtain ⟨W₁, H⟩ := H D' a' Cn hD' ha' hCn
  have cn : 43 ≤ max Cn 42 + 1 := by linarith [le_max_right Cn 42]
  obtain ⟨W₂, HS⟩ := exists_aux_shift (max Cn 42 + 1) D (by linarith)
  refine ⟨max W₁ W₂, fun W hW => ?_⟩
  obtain ⟨K₁, H⟩ := H W ((le_max_left _ _).trans hW)
  obtain ⟨K₂, HS⟩ := HS W ((le_max_right _ _).trans hW)
  obtain ⟨K₃, HP⟩ := step_points Cn hCn
  refine ⟨max (max K₁ K₂) (max K₃ 17), ?_⟩
  intro κ ρ b q m _ _ _ s p ν hS hm h ι _ cell mid hG hG1 c' o J S hA pr x₀ hs β₁ β₂ hβ
  have hκ := hS.size
  simp only [max_le_iff] at hκ
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hκ
  have k0 : 0 < κ := by linarith
  have hh : 0 < h := hS.frame.mesh.1
  have hM : 0 < s.M := by linarith [hS.scale.1]
  have hS₁ : TileSetting K₁ Λ C c D' a' Cn W κ ρ m s p ν := { hS with size := k1 }
  have h20 : κ ^ (-20 : ℝ) = κ * κ ^ (-21 : ℝ) := by
    rw [← Real.rpow_one_add' k0.le (by norm_num)]
    norm_num
  have h21 : 0 < κ ^ (-21 : ℝ) := by positivity
  rcases hS.frame.scale with hρ | ⟨hρ, hh21⟩
  · -- all sites are pins: the shifts are translations, whatever the pins `S` are
    have hnet : κ ^ (-Cn) ≤ h := by
      rcases hS.net with h6 | h6
      · exact h6.2.1
      · exfalso
        have h7 : ρ ≤ κ ^ (-21 : ℝ) := hρ.trans_le h6.2.1
        rw [h6.1, h20] at h7
        nlinarith
    have hM2 : Real.sqrt s.M ≤ κ ^ (max Cn 42 + 1) := by
      have h6 : 0 < Real.sqrt s.M := Real.sqrt_pos.2 hM
      have h7 : h * Real.sqrt s.M = Real.sqrt κ := by
        change Real.sqrt (κ / s.M) * Real.sqrt s.M = _
        rw [Real.sqrt_div k0.le, div_mul_cancel₀ _ h6.ne']
      have h8 : κ ^ (-Cn) * Real.sqrt s.M ≤ Real.sqrt κ := by
        rw [← h7]
        gcongr
      have h9 : κ ^ Cn * κ ^ (-Cn) = 1 := by
        rw [← Real.rpow_add k0, add_neg_cancel, Real.rpow_zero]
      have h10 : Real.sqrt κ ≤ κ := Real.sqrt_le_iff.2 ⟨k0.le, by nlinarith⟩
      calc Real.sqrt s.M = κ ^ Cn * (κ ^ (-Cn) * Real.sqrt s.M) := by
            rw [← mul_assoc, h9, one_mul]
        _ ≤ κ ^ Cn * κ := by
            gcongr
            exact h8.trans h10
        _ = κ ^ (Cn + 1) := by rw [Real.rpow_add_one k0.ne']
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [le_max_left Cn 42])
    obtain ⟨pt, hpt, hinj, hcard⟩ := HP κ h ρ b q m s.rc k3 hS.frame hm p.J p.pos hS.pins.pos_inj
      hS.pins.pos_core hS.pins.card_le hS.net ι cell mid hG hG1 c'
    obtain ⟨S', hA', -, hr⟩ := HS κ s.M s.E k2 hS.scale.1.le hM2 (b * m * q) J
      (fun i : J => mid i) pt hpt hinj (by rwa [Fintype.card_coe])
    exact H κ ρ b q m s p ν hS₁ hm ι cell mid hG hG1 c' S' (hA' _ (Real.exp_pos _).le) (Or.inr hr)
      pr x₀ hs β₁ β₂ hβ
  · refine H κ ρ b q m s p ν hS₁ hm ι cell mid hG hG1 c' S hA (Or.inl ?_) pr x₀ hs β₁ β₂ hβ
    change 17 * h ≤ ρ
    rw [hρ, h20]
    nlinarith

/-- The auxiliary pins in ring and gap exist in every regime. -/
theorem step_aux_exists : ∀ D a₁ : ℝ, 0 < D → 0 < a₁ → ∃ B₁ : ℝ, ∀ B : ℝ, B₁ ≤ B →
    ∀ Cs Cn : ℝ, 7 ≤ Cn → ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∃ κ₀ : ℝ,
    ∀ (Λ C c D' a' W' κ ρ : ℝ) (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m] (s : TileScale)
    (p : PinTile b q) (ν : Measure ℝ),
    TileSetting κ₀ Λ C c D' a' Cn W' κ ρ m s p ν → AuxRegime B Cs κ ρ s.M s.E → 5 ≤ m →
    let h := Real.sqrt (κ / s.M)
    ∀ (ι : Type) [Fintype ι] (cell mid : ι → Finset (Site (b * m * q))),
    IsGrid h ρ (Real.sqrt κ) s.rc (centreSite b q m) cell mid →
    (ρ = h → ∀ i, ∃ x, cell i = {x}) → ∀ c' : Site m,
    let J := nearCells h (Real.sqrt κ) cell (centreSite b q m c')
    ∃ S : PinSys (b * m * q) J, IsAux s.M s.E (κ ^ (-W)) (Real.exp (-(a₁ * κ)))
      (Real.exp (-(D * κ))) (fun i : J => mid i) S := by
  intro D a₁ hD ha
  obtain ⟨B₁, hB4, HC⟩ := exists_aux_chart a₁ D ha hD
  refine ⟨B₁, fun B hB Cs Cn hCn => ?_⟩
  obtain ⟨W₁, HC⟩ := HC B hB
  set Ct : ℝ := max (max Cn 42 + 1) Cs with hCt
  have cs1 : max Cn 42 + 1 ≤ Ct := le_max_left _ _
  have cs2 : Cs ≤ Ct := le_max_right _ _
  have cs4 : 42 ≤ Ct := by linarith [le_max_right Cn 42]
  obtain ⟨W₂, HS⟩ := exists_aux_shift Ct D (by linarith)
  refine ⟨max W₁ W₂, fun W hW => ?_⟩
  obtain ⟨u₁, HC⟩ := HC W ((le_max_left _ _).trans hW)
  obtain ⟨u₂, HS⟩ := HS W ((le_max_right _ _).trans hW)
  obtain ⟨K₁, HN⟩ := near_card
  obtain ⟨K₂, HL⟩ := step_points Cn hCn
  refine ⟨max (max K₁ K₂) (max (max u₁ u₂) 32), ?_⟩
  intro Λ C c D' a' W' κ ρ b q m _ _ _ s p ν hS hreg hm5 h ι _ cell mid hG hG1 c' J
  have hκ := hS.size
  simp only [max_le_iff] at hκ
  obtain ⟨⟨k1, k2⟩, ⟨u1, u2⟩, u3⟩ := hκ
  have u0 : 0 < κ := by linarith
  have hM := hS.scale.1
  have hmesh : 0 < h := hS.frame.mesh.1
  obtain ⟨pt, hpt, hinj, hcard⟩ := HL κ h ρ b q m s.rc k2 hS.frame hm5 p.J p.pos hS.pins.pos_inj
    hS.pins.pos_core hS.pins.card_le hS.net ι cell mid hG hG1 c'
  replace hcard : (J.card : ℝ) ≤ κ ^ Ct :=
    hcard.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) cs1)
  rcases hreg with hr | ⟨hρ, v, hv1, hv2, hv3, hv4, hv5⟩
  · obtain ⟨S, hS, -⟩ := HS κ s.M s.E u2 hM.le
      (hr.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) cs2)) (b * m * q) J
      (fun i : J => mid i) pt hpt hinj (by rwa [Fintype.card_coe])
    exact ⟨S, hS _ (Real.exp_pos _).le⟩
  · subst hρ
    have hh : h ≤ κ ^ (-21 : ℝ) := by
      have hB0 : 4 ≤ B := hB4.trans hB
      have v1 : 1 ≤ v := by linarith
      have v0 : 0 < v := by linarith
      have h1 : v ^ (1200000 * B) ≤ Real.sqrt s.M * v ^ (-(24 * B)) :=
        hv5.trans (Nat.floor_le (by positivity))
      have h2 : κ ^ (22 : ℝ) ≤ Real.sqrt s.M := by
        calc κ ^ (22 : ℝ) ≤ v ^ (22 : ℝ) := Real.rpow_le_rpow u0.le hv1 (by norm_num)
          _ ≤ v ^ (1200000 * B) := Real.rpow_le_rpow_of_exponent_le v1 (by linarith)
          _ ≤ Real.sqrt s.M * v ^ (-(24 * B)) := h1
          _ ≤ Real.sqrt s.M := mul_le_of_le_one_right (Real.sqrt_nonneg _)
            (Real.rpow_le_one_of_one_le_of_nonpos v1 (by linarith))
      have h3 : 0 < κ ^ (22 : ℝ) := by positivity
      have h4 : Real.sqrt κ ≤ κ := Real.sqrt_le_iff.2 ⟨u0.le, by nlinarith⟩
      have h5 : κ ^ (-21 : ℝ) = κ / κ ^ (22 : ℝ) := by
        rw [show (-21 : ℝ) = 1 - 22 by norm_num, Real.rpow_sub u0, Real.rpow_one]
      change Real.sqrt (κ / s.M) ≤ _
      rw [Real.sqrt_div u0.le, h5]
      gcongr
    have hcard42 : (J.card : ℝ) ≤ κ ^ (42 : ℝ) :=
      HN κ h b q m s.rc k1 hS.frame hh hm5 ι cell mid hG _
    refine HC κ v s.M s.E u1 hv1 hv2 hS.scale.2 hv3 hv4 hv5 (b * m * q) J (fun i : J => mid i)
      (fun i => hG.mid_box i) ?_ (by rwa [Fintype.card_coe])
    intro i j hij x hx y hy
    have hy' : y ∉ cell i := Finset.disjoint_right.1
      (hG.disj i j fun h => hij (Subtype.ext h)) (hG.mid_sub _ hy)
    have h1 := hG.margin i x hx y hy'
    by_contra hlt
    have h2 : (torusDist x y : ℝ) ≤ 1 := by exact_mod_cast (by omega : torusDist x y ≤ 1)
    have h3 : sdist h x y ≤ κ ^ (-21 : ℝ) := by
      refine le_trans ?_ hh
      exact mul_le_of_le_one_right hmesh.le h2
    have h4 : κ ^ (-20 : ℝ) = κ * κ ^ (-21 : ℝ) := by
      rw [← Real.rpow_one_add' u0.le (by norm_num)]; norm_num
    have h5 : 0 < κ ^ (-21 : ℝ) := by positivity
    have h6 := h1.trans h3
    rw [h4] at h6
    nlinarith

/-- (51.4) [eq:P79] for the tile with pins at the time zero, in all regimes, for every tile, every
law of central shifts and every source and probe outside the radius `80 √κ`. -/
theorem screen_current : ∀ Λ C c D₁ Cc η' : ℝ, 0 < Λ → 0 < c → 0 < D₁ → 0 < Cc → 0 < η' →
    ∃ D a₁ : ℝ, 0 < D ∧ 0 < a₁ ∧ ∀ D' a' : ℝ, D ≤ D' → a₁ ≤ a' → ∃ B₁ : ℝ, ∀ B : ℝ, B₁ ≤ B →
    ∀ Cs Cn : ℝ, 7 ≤ Cn → ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∃ κ₀ : ℝ, ∀ (κ ρ : ℝ) (b q m : ℕ)
    [NeZero b] [NeZero q] [NeZero m] (s : TileScale) (p : PinTile b q) (ν : Measure ℝ),
    TileSetting κ₀ Λ C c D' a' Cn W κ ρ m s p ν → AuxRegime B Cs κ ρ s.M s.E → 5 ≤ m →
    let h := Real.sqrt (κ / s.M)
    ∀ (ι : Type) [Fintype ι] (cell mid : ι → Finset (Site (b * m * q))),
    IsGrid h ρ (Real.sqrt κ) s.rc (centreSite b q m) cell mid →
    (ρ = h → ∀ i, ∃ x, cell i = {x}) → ∀ c' : Site m,
    let o := centreSite b q m c'
    ∀ (pr : Site (b * m * q) → ℝ) (x₀ : Site (b * m * q)),
    IsFarSource h (Real.sqrt κ) o pr x₀ → ∀ β₁ β₂ : Site (b * m * q) → ℝ,
    IsPiece h ρ (Real.sqrt κ) mid o β₁ β₂ →
    ∫⁻ r, ENNReal.ofReal (min (Real.exp (Cc * κ)) |bondCur β₁ β₂
        (srcCol s.E (fun x => r.2 x / Real.sqrt s.M) (markStr b q s.p pr r.1) x₀)|)
          ∂markField p.toTile s ν m ≤
      ENNReal.ofReal (Real.exp ((2 + η') * (c * κ ^ (9 / 10 : ℝ)))) *
        ∫⁻ r, ENNReal.ofReal (absorbed s pr x₀ r o) ∂markField p.toTile s ν m +
      ENNReal.ofReal (Real.exp (-(D₁ * κ))) := by
  intro Λ C c D₁ Cc η' h1 h2 h3 h4 h5
  obtain ⟨D, a₁, hD, ha, H⟩ := current_of_aux Λ C c D₁ Cc η' h1 h2 h3 h4 h5
  obtain ⟨B₁, HA⟩ := step_aux_exists D a₁ hD ha
  refine ⟨D, a₁, hD, ha, fun D' a' hD' ha' => ⟨B₁, fun B hB Cs Cn hCn => ?_⟩⟩
  obtain ⟨W₁, H⟩ := H D' a' Cn hD' ha' hCn
  obtain ⟨W₂, HA⟩ := HA B hB Cs Cn hCn
  refine ⟨max W₁ W₂, fun W hW => ?_⟩
  obtain ⟨K₁, H⟩ := H W ((le_max_left _ _).trans hW)
  obtain ⟨K₂, HA⟩ := HA W ((le_max_right _ _).trans hW)
  refine ⟨max K₁ K₂, ?_⟩
  intro κ ρ b q m _ _ _ s p ν hS hreg hm h ι _ cell mid hG hG1 c' o pr x₀ hs β₁ β₂ hβ
  obtain ⟨S, hA⟩ := HA Λ C c D' a' W κ ρ b q m s p ν
    { hS with size := (le_max_right _ _).trans hS.size } hreg hm ι cell mid hG hG1 c'
  exact H κ ρ b q m s p ν { hS with size := (le_max_left _ _).trans hS.size } hm ι cell mid
    hG hG1 c' S hA pr x₀ hs β₁ β₂ hβ

end AndersonEdge.Screen
