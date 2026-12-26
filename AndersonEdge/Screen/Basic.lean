module

public import Anderson2D.Boundary.Elementary
public import AndersonEdge.Exposure.PinTile
public import AndersonEdge.Readings.Patch

/-!
# The screen of §51: data and statements

The bounds of Lemma 28 [lem:screen]; the grid of cells outside the cores, the pieces of a cut across
the boundary of a tile, the auxiliary pins in the ring and in the gap, the cells and pins of the
square of radius `75 √u`, and the absorbed power, §51 [sec:screen].
-/

@[expose] public section

open MeasureTheory Matrix Anderson2D.Transmission Anderson2D.Variation Anderson2D.Grid
open Anderson2D.Sampling Anderson2D.Boundary
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The screen of §51 at time zero, on the torus of sites, with pitch `P` sites, mesh `h`, size
`Pe`, loss `η`, power `L₀` and additive error `δ`: (51.1) [eq:P76], (51.2) [eq:P77] and the layer
profile of §51.4. -/
structure ScreenBounds (e : Removal) (centre : Set (Anderson2D.Site e.N)) (P : ℕ)
    (h Pe η L₀ δ : ℝ) : Prop where
  /-- (51.1) [eq:P76]. -/
  moment : ∀ o ∈ centre, ∫ w, ∑ y, (h * Anderson2D.torusDist o y) ^ 4 *
    ‖(e.initial w - 1) y o‖ ^ 2 ∂e.law ≤ Real.exp ((8 + η) * Pe)
  /-- (51.2) [eq:P77]. -/
  probes : ∀ x y : Anderson2D.Site e.N, (e.N : ℝ) ^ (1 / 20 : ℝ) ≤ Anderson2D.torusDist x y →
    ∫ w, ‖scatResolvent (e.ham w) (e.str w + Pi.single x 1 + Pi.single y 1) e.E 0 x y‖ ^ 2 ∂e.law ≤
      (e.N : ℝ) ^ (-L₀)
  /-- The layer profile of §51.4 for a contact column: the squared entries are four times the
  absorbed powers. -/
  layer : ∀ o ∈ centre, ∀ k : ℕ, 4 ≤ k →
    ∫ w, ∑ y, (if (k + 1) * P ≤ Anderson2D.torusDist o y then ‖e.initial w y o‖ ^ 2 else 0) ∂e.law ≤
      4 * Real.exp (-((k - 3) * Real.exp (-((2 + η) * Pe)))) + δ
  /-- The layer profile of §51.4 for two unit probes. -/
  layer_probes : ∀ x y : Anderson2D.Site e.N, ∀ k : ℕ, 4 ≤ k →
    (k + 1) * P ≤ Anderson2D.torusDist x y →
    ∫ w, ‖scatResolvent (e.ham w) (e.str w + Pi.single x 1 + Pi.single y 1) e.E 0 x y‖ ^ 2 ∂e.law ≤
      Real.exp (-((k - 3) * Real.exp (-((2 + η) * Pe)))) + δ

namespace Screen

open Readings Chart

variable {N : ℕ} [NeZero N]

/-! ### The equation on the sites -/

/-- The potential `X/√M` of a standardized field with literal real shifts `t_j` at the sites
`pos j`. -/
def shiftPot {κ : Type*} [Fintype κ] (M : ℝ) (X : Site N → ℝ) (pos : κ → Site N) (t : κ → ℝ)
    (x : Site N) : ℝ := X x / Real.sqrt M + ∑ j, if pos j = x then t j else 0

/-- The real matrix `H - E` with potential `v`. -/
def fieldMat (E : ℝ) (v : Site N → ℝ) : Matrix (Site N) (Site N) ℝ := torusHam N v - E • 1

/-- The column `√a_{x₀} (H - E - i diag(a))⁻¹ e_{x₀}` of the absorber at `x₀`,
§51.1 [sub:screen-1]. -/
def srcCol (E : ℝ) (v a : Site N → ℝ) (x₀ y : Site N) : ℂ :=
  (Real.sqrt (a x₀) : ℂ) * scatResolvent (torusHam N v) a E 0 y x₀

/-- The matrix `H - E - i diag(a)` is invertible with inverse of norm at most `R`. -/
def HasCap (E R : ℝ) (v a : Site N → ℝ) : Prop :=
  IsUnit (scatArg (torusHam N v) a E 0).det ∧ OpLe (scatResolvent (torusHam N v) a E 0) R

/-- The current `Σ β_{xy} Im(v̄_x v_y)` with weights `β₁`, `β₂` on the bonds `x, x + e₁` and
`x, x + e₂`, §51.3 [sub:screen-3]. -/
def bondCur (β₁ β₂ : Site N → ℝ) (v : Site N → ℂ) : ℝ :=
  ∑ x, (β₁ x * (star (v x) * v (x + (1, 0))).im + β₂ x * (star (v x) * v (x + (0, 1))).im)

/-! ### The grid outside the cores -/

/-- The cells outside the cores, §51.2 [sub:screen-2]: a partition of the sites at distance more
than `rc` from all centres `ctr c` into rectangles of scale `ρ`, with a middle part `mid i` of each
cell. No cell crosses a square of radius `20 L` about a centre. In the literal case `ρ = h` and the
cells are the sites. -/
structure IsGrid {C ι : Type*} (h ρ L : ℝ) (rc : ℕ) (ctr : C → Site N)
    (cell mid : ι → Finset (Site N)) : Prop where
  /-- The cells are rectangles. -/
  box : ∀ i, IsBox h ρ 4 (cell i)
  /-- They are disjoint. -/
  disj : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)
  /-- They cover the sites outside the cores. -/
  cover : ∀ x, (∃ i, x ∈ cell i) ↔ ∀ c, rc < torusDist x (ctr c)
  /-- The middle part. -/
  mid_sub : ∀ i, mid i ⊆ cell i
  /-- The middle part contains a rectangle of the same scale. -/
  mid_box : ∀ i, ∃ Q ⊆ mid i, IsBox h ρ 16 Q
  /-- The distance of the middle part from the outside of the cell. -/
  margin : ∀ i, ∀ x ∈ mid i, ∀ y ∉ cell i, ρ / 16 ≤ sdist h x y
  /-- The cells inside and outside the squares of radius `20 L`. -/
  align : ∀ i c, (∀ x ∈ cell i, sdist h x (ctr c) < 20 * L) ∨
    ∀ x ∈ cell i, 20 * L ≤ sdist h x (ctr c)

open Classical in
/-- The cells which meet the square of radius `75 L` about `o`. -/
def nearCells {ι : Type*} [Fintype ι] (h L : ℝ) (cell : ι → Finset (Site N)) (o : Site N) :
    Finset ι :=
  Finset.univ.filter fun i => ∃ x ∈ cell i, sdist h x o ≤ 75 * L

/-- A set of sites moved by `-o`. -/
def moveSet (o : Site N) (Q : Finset (Site N)) : Finset (Site N) := Q.image fun x => x - o

/-- The part of a cut assigned to the tile with centre `o`, §51.3 [sub:screen-3]: the bonds have
radii between `45 L` and `54 L`. When `8h ≤ ρ` the weights have size `h/L` and vanish near the
middle parts of the cells. -/
structure IsPiece {ι : Type*} (h ρ L : ℝ) (mid : ι → Finset (Site N)) (o : Site N)
    (β₁ β₂ : Site N → ℝ) : Prop where
  /-- The weights are at most one. -/
  size : ∀ x, |β₁ x| ≤ 1 ∧ |β₂ x| ≤ 1
  /-- The slope of a smooth cut. -/
  slope : 8 * h ≤ ρ → ∀ x, |β₁ x| ≤ 1000 * h / L ∧ |β₂ x| ≤ 1000 * h / L
  /-- The radii of the bonds in the first direction. -/
  radius₁ : ∀ x, β₁ x ≠ 0 → ∀ z, z = x ∨ z = x + (1, 0) →
    45 * L ≤ sdist h z o ∧ sdist h z o ≤ 54 * L
  /-- The radii of the bonds in the second direction. -/
  radius₂ : ∀ x, β₂ x ≠ 0 → ∀ z, z = x ∨ z = x + (0, 1) →
    45 * L ≤ sdist h z o ∧ sdist h z o ≤ 54 * L
  /-- The flat regions of a smooth cut, first direction. -/
  flat₁ : 8 * h ≤ ρ → ∀ i, ∀ y ∈ mid i, ∀ x,
    sdist h x y ≤ ρ / 64 ∨ sdist h (x + (1, 0)) y ≤ ρ / 64 → β₁ x = 0
  /-- The flat regions of a smooth cut, second direction. -/
  flat₂ : 8 * h ≤ ρ → ∀ i, ∀ y ∈ mid i, ∀ x,
    sdist h x y ≤ ρ / 64 ∨ sdist h (x + (0, 1)) y ≤ ρ / 64 → β₂ x = 0

/-! ### Auxiliary pins -/

/-- Auxiliary pins on the torus, §51.2 [sub:screen-2]: labels with their prior, the restriction of
the Gaussian field to a working domain as a density, the site of each pin, the union of the chart
interiors, and the map of the field at the real shifts `t_j` of `H`. -/
structure PinSys (N : ℕ) [NeZero N] (κ : Type) where
  /-- The labels: the choice of a chart in each cell and the sketches. -/
  Lb : Type
  /-- The measurable sets of labels. -/
  [mLb : MeasurableSpace Lb]
  /-- The prior law of the labels. -/
  lab : Measure Lb
  /-- The density of labels and field before the shifts. -/
  dens : Lb × (Site N → ℝ) → ℝ≥0∞
  /-- The sites of the pins. -/
  pos : Lb → κ → Site N
  /-- The union of the chart interiors. -/
  reg : Lb → Set (Site N)
  /-- The map of the field. -/
  map : (κ → ℝ) → Lb × (Site N → ℝ) → Site N → ℝ

attribute [instance] PinSys.mLb

/-- The law of labels and field before the shifts. -/
def PinSys.base {κ : Type} (S : PinSys N κ) : Measure (S.Lb × (Site N → ℝ)) :=
  (S.lab.prod (stdGauss (Site N))).withDensity S.dens

open Classical in
/-- Seen from the sites outside `S`, the matrices `A` and `A'` differ by at most `ε`, and both
blocks on `S` are invertible: the comparison (29.9) [eq:P34] for several squares at once. -/
def SchurClose (S : Set (Site N)) (ε : ℝ) (A A' : Matrix (Site N) (Site N) ℝ) : Prop :=
  IsUnit (blockOf A S).det ∧ IsUnit (blockOf A' S).det ∧
    OpLe (blockSchur A S - blockSchur A' S) ε

/-- The properties of auxiliary pins with sites in the sets `mid j`, amplitude `w`, accuracy `ε` and
exceptional probability `δ`, §51.2 [sub:screen-2]. The laws are compared with the Gaussian law in
both directions; the upper bound holds at every value of the pins. -/
structure IsAux {κ : Type} [Fintype κ] (M E w ε δ : ℝ) (mid : κ → Finset (Site N))
    (S : PinSys N κ) : Prop where
  /-- The labels have a probability law. -/
  prob : IsProbabilityMeasure S.lab
  /-- The density is measurable. -/
  meas_dens : Measurable S.dens
  /-- The field is restricted, not renormalized. -/
  dens_le : ∀ q, S.dens q ≤ 1
  /-- The sites are measurable functions of the labels. -/
  meas_pos : ∀ j x, MeasurableSet {l | S.pos l j = x}
  /-- The map is measurable. -/
  meas_map : Measurable fun q : (κ → ℝ) × (S.Lb × (Site N → ℝ)) => S.map q.1 q.2
  /-- The pins are in the middle parts of the cells. -/
  pos_mem : ∀ l j, S.pos l j ∈ mid j
  /-- So are the chart interiors. -/
  reg_sub : ∀ l, ∀ x ∈ S.reg l, ∃ j, x ∈ mid j
  /-- Outside the chart interiors the map is the translation by the shifts of the pins there. -/
  off : ∀ t q, ∀ x ∉ S.reg q.1,
    S.map t q x = q.2 x + Real.sqrt M * ∑ j, if S.pos q.1 j = x then t j else 0
  /-- The output law is at most twice the Gaussian law, at every value of the shifts. -/
  upper : ∀ t : κ → ℝ, (∀ j, |t j| ≤ w) → S.base.map (S.map t) ≤ (2 : ℝ≥0∞) • stdGauss (Site N)
  /-- A bounded nonnegative function has Gaussian integral at most twice its auxiliary integral,
  up to the exceptional probability. -/
  lower : ∀ f : (Site N → ℝ) → ℝ≥0∞, Measurable f → ∀ B : ℝ≥0∞, (∀ x, f x ≤ B) →
    ∫⁻ x, f x ∂stdGauss (Site N) ≤
      2 * ∫⁻ t, ∫⁻ q, f (S.map (fun j => w * t j) q) ∂S.base ∂cubeLaw κ + B * ENNReal.ofReal δ
  /-- (29.9) [eq:P34] at all pins, tested under the law before the shifts. -/
  schur : (S.base.prod (cubeLaw κ)) {r | ¬ SchurClose (S.reg r.1.1) ε
      (fieldMat E fun x => S.map (fun j => w * r.2 j) r.1 x / Real.sqrt M)
      (fieldMat E (shiftPot M r.1.2 (S.pos r.1.1) fun j => w * r.2 j))} ≤ ENNReal.ofReal δ

/-! ### The square of radius `75 √u` -/

/-- The cells and the pins of the square of radius `75 √u` about the site `0`, with `L = √u`: the
cells of the core, of the gap and of the ring. Either the cells have scale `u^{-20}` and the pins
have distance at least `ρ/16` from the centre and from the sides, or the cells are the sites. -/
structure IsLayout {κ : Type*} [Fintype κ] (u Cn h ρ : ℝ) (cell : κ → Finset (Site N))
    (pos : κ → Site N) : Prop where
  /-- The cells are rectangles. -/
  box : ∀ l, IsBox h ρ 4 (cell l)
  /-- They are disjoint. -/
  disj : ∀ l m, l ≠ m → Disjoint (cell l) (cell m)
  /-- One pin in each cell, away from the sides. -/
  pin : ∀ l, pos l ∈ cell l ∧ ∀ y ∉ cell l, ρ / 16 ≤ sdist h (pos l) y
  /-- The cell of the centre. -/
  centre : ∃ l, 0 ∈ cell l ∧ ∀ y ∉ cell l, ρ / 16 ≤ sdist h 0 y
  /-- No cell crosses the square of radius `20 √u`. -/
  align : ∀ l, (∀ x ∈ cell l, sdist h x 0 < 20 * Real.sqrt u) ∨
    ∀ x ∈ cell l, 20 * Real.sqrt u ≤ sdist h x 0
  /-- The cells cover the square of radius `75 √u`. -/
  lower : ∀ x, sdist h x 0 ≤ 75 * Real.sqrt u → ∃ l, x ∈ cell l
  /-- They lie in the square of radius `76 √u`. -/
  upper : ∀ l, ∀ x ∈ cell l, sdist h x 0 ≤ 76 * Real.sqrt u
  /-- The torus is larger. -/
  room : 400 * Real.sqrt u ≤ h * N
  /-- The number of cells. -/
  card : (Fintype.card κ : ℝ) ≤ u ^ Cn
  /-- The two regimes. -/
  regime : (ρ = u ^ (-20 : ℝ) ∧ h ≤ u ^ (-21 : ℝ) ∧ ∀ l, ρ / 16 ≤ sdist h (pos l) 0) ∨
    (ρ = h ∧ u ^ (-Cn) ≤ h ∧ ∀ l, cell l = {pos l})

/-- The cells outside the square of radius `20 √u`. -/
def IsOuter {κ : Type*} (u h : ℝ) (cell : κ → Finset (Site N)) (l : κ) : Prop :=
  ∀ x ∈ cell l, 20 * Real.sqrt u ≤ sdist h x 0

open Classical in
/-- The shifts of the pins outside the square of radius `20 √u`; the others are zero. -/
def outerPins {κ : Type*} (u h : ℝ) (cell : κ → Finset (Site N)) (t : κ → ℝ) (l : κ) : ℝ :=
  if IsOuter u h cell l then t l else 0

open Classical in
/-- `Y` on the set `S` and `X` elsewhere. -/
def splice (S : Set (Site N)) (Y X : Site N → ℝ) (x : Site N) : ℝ := if x ∈ S then Y x else X x

/-! ### Marks and field of a tile law -/

section TileField

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- The standardized field on the torus. -/
def glueField (w : Site m → TileField (b * q)) (x : Site (b * m * q)) : ℝ :=
  w (tileOf b q m x) (tilePos b q m x)

/-- The site with position `i` in the tile `c`. -/
def siteOf (b q m : ℕ) (c : Site m) (i : Fin (b * q) × Fin (b * q)) : Site (b * m * q) :=
  ((c.1.val * (b * q) + i.1.val : ℕ), (c.2.val * (b * q) + i.2.val : ℕ))

/-- The sites of the cores of radius `r` of all tiles. The strip is the complement. -/
def coreOf (b q m : ℕ) [NeZero b] [NeZero q] (r : ℕ) : Set (Site (b * m * q)) :=
  {x | tilePos b q m x ∈ tileSquare b q r}

/-- The field `x` in the tile `c` and the field `X` in the other tiles. -/
def putTile (c : Site m) (x : TileField (b * q)) (X : Site (b * m * q) → ℝ)
    (y : Site (b * m * q)) : ℝ :=
  if tileOf b q m y = c then x (tilePos b q m y) else X y

open Classical in
/-- The field with core `x` and, on the rest of the tile `c`, the values of `Y`. -/
def coreOver (r : ℕ) (c : Site m) (x : TileField (b * q)) (Y : Site (b * m * q) → ℝ) :
    TileField (b * q) :=
  fun i => if i ∈ tileSquare b q r then x i else Y (siteOf b q m c i)

/-- The joint law of the status of the tiles and of the standardized field. -/
def markField (t : Tile b q) (s : TileScale) (ν : Measure ℝ) (m : ℕ) [NeZero m] :
    Measure ((Site m → Fin 3) × (Site (b * m * q) → ℝ)) :=
  (Measure.pi fun _ : Site m => t.law s ν).map
    fun w => (fun c => (w c).1, glueField fun c => (w c).2.2)

/-- The strengths at time zero for the statuses `z`, with further absorbers `pr` (unit probes). -/
def markStr (b q : ℕ) [NeZero b] [NeZero q] (p : ℝ) (pr : Site (b * m * q) → ℝ)
    (z : Site m → Fin 3) (x : Site (b * m * q)) : ℝ :=
  atCentres b q m (fun c => if z c = 1 then p else 0) x + pr x

/-- The power absorbed at `y` from the source at `x₀`, `a_y a_{x₀} |G_{y x₀}|²`: a quarter of the
squared entry of the scattering matrix for `y ≠ x₀`, §51.1 [sub:screen-1]. -/
def absorbed (s : TileScale) (pr : Site (b * m * q) → ℝ) (x₀ : Site (b * m * q))
    (r : (Site m → Fin 3) × (Site (b * m * q) → ℝ)) (y : Site (b * m * q)) : ℝ :=
  let a := markStr b q s.p pr r.1
  a y * ‖srcCol s.E (fun x => r.2 x / Real.sqrt s.M) a x₀ y‖ ^ 2

/-- `F(k)` of §51.4 [sub:screen-4]: the mean power absorbed in the tiles at distance at least `k`
from the tile of the source. -/
def farPower (t : Tile b q) (s : TileScale) (ν : Measure ℝ) (pr : Site (b * m * q) → ℝ)
    (x₀ : Site (b * m * q)) (k : ℕ) : ℝ :=
  ∫ r, ∑ y, (if k ≤ torusDist (tileOf b q m y) (tileOf b q m x₀) then absorbed s pr x₀ r y else 0)
    ∂markField t s ν m

/-- The two sources of Lemma 28 [lem:screen]: the contact at the centre of a tile without probes, or
a unit probe at `x₀` with a second unit probe at `y₀`. -/
def IsSource (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m] (pr : Site (b * m * q) → ℝ)
    (x₀ y₀ : Site (b * m * q)) : Prop :=
  (pr = 0 ∧ y₀ = x₀ ∧ ∃ c, x₀ = centreSite b q m c) ∨
    (x₀ ≠ y₀ ∧ pr = Pi.single x₀ 1 + Pi.single y₀ 1)

end TileField

open Classical in
/-- The scale of the cells for a tile with pins: `h` when all sites of the core are pins, and
`u^{-20}` otherwise. -/
def cellScale {P : ℕ} [NeZero P] (s : TileScale) (p : PinTile P 1) : ℝ :=
  if Set.range p.pos = tileSquare P 1 s.rc then Real.sqrt (s.v / s.M) else s.v ^ (-20 : ℝ)

end Screen

end AndersonEdge
