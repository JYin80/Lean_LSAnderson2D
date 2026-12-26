module

public import AndersonEdge.Exposure.Circle
public import AndersonEdge.Exposure.Image
public import AndersonEdge.Exposure.Weights
public import AndersonEdge.Packet.Forms
public import AndersonEdge.Removal.TileInputs

/-!
# Tiles with pins

A tile law with finitely many further pins: the base law of the labels and of the field before the
pins, the pin maps with independent uniform real shifts, and the central map after them (§46.1). The
properties are those used in §§46–53 and not contained in the properties of a tile law.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace AndersonEdge

open Chart Packet Exposure

/-- The data of a tile law with pins. The labels are a label of the base law and the vector of the
uniform variables of the pins. -/
structure PinTile (b q : ℕ) where
  /-- The labels of the base law: the sketches of the charts. -/
  Sk : Type
  /-- The measurable sets of labels. -/
  [mSk : MeasurableSpace Sk]
  /-- The prior law of the labels. -/
  skLaw : Measure Sk
  /-- The pins. -/
  J : Type
  /-- There are finitely many pins. -/
  [fJ : Fintype J]
  /-- The site of a pin. -/
  pos : J → Fin (b * q) × Fin (b * q)
  /-- The amplitude `u^{-W}` of the real shifts at the pins. -/
  amp : ℝ
  /-- The density of the base law relative to the prior, after the smoothing and the restriction. -/
  baseDens : Sk × TileField (b * q) → ℝ≥0∞
  /-- The union of the chart squares of the pins; empty in the literal regime. -/
  region : Set (Fin (b * q) × Fin (b * q))
  /-- The map of all pins at the real shifts `t_j` of `H`. -/
  pinMap : (J → ℝ) → Sk × TileField (b * q) → TileField (b * q)
  /-- The central map at the real shift `y` of `H`. -/
  cenMap : ℝ → Sk × TileField (b * q) → TileField (b * q)
  /-- The output densities at fixed uniform variables, central shift and label. -/
  out : (J → ℝ) × ℝ → Sk → TileField (b * q) → ℝ

attribute [instance] PinTile.mSk PinTile.fJ

/-- The matrix `H - E` of a tile with field `x`, with Dirichlet boundary. -/
def siteMat {P : ℕ} (M E : ℝ) (x : TileField P) : Matrix (Fin P × Fin P) (Fin P × Fin P) ℝ :=
  tileHop P + Matrix.diagonal (fun i => x i / Real.sqrt M) - E • 1

open Classical in
/-- The block of a matrix on a set of sites. -/
def blockOf {ι : Type*} (A : Matrix ι ι ℝ) (S : Set ι) : Matrix S S ℝ :=
  A.submatrix Subtype.val Subtype.val

open Classical in
/-- The Schur term `A_{Sᶜ S} (A_{S S})⁻¹ A_{S Sᶜ}` of the elimination of a set of sites. -/
def blockSchur {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (S : Set ι) :
    Matrix ↥Sᶜ ↥Sᶜ ℝ :=
  A.submatrix Subtype.val (Subtype.val : S → ι) * (blockOf A S)⁻¹ *
    A.submatrix (Subtype.val : S → ι) Subtype.val

/-- The site of a tile of side `P` at the position `z` of the core square about the centre. -/
def coreSite {n : ℕ} [NeZero n] (P : ℕ) [NeZero P] (z : Site n) :
    Fin (P * 1) × Fin (P * 1) :=
  (Fin.ofNat (P * 1) (((P / 2 * 1 : ℕ) : ℤ) + (cen z).1).toNat,
    Fin.ofNat (P * 1) (((P / 2 * 1 : ℕ) : ℤ) + (cen z).2).toNat)

/-- The pins cover the square `D₀` at the scale `ρ` (§47.2): `D₀` is a disjoint union of rectangles
with sides between `ρ/4` and `2ρ`, each with a pin. -/
def IsPinNet (M d ρ : ℝ) {n : ℕ} [NeZero n] (Q : Set (Site n)) : Prop :=
  ∃ (B : ℕ) (a : Fin B → Site n) (m₁ m₂ : Fin B → ℕ),
    (∀ x : Site n, x ∈ (innerSq M d 0 : Set (Site n)) ↔ ∃ i, x ∈ latBox (a i) (m₁ i) (m₂ i)) ∧
    (∀ i j, i ≠ j → Disjoint (latBox (a i) (m₁ i) (m₂ i)) (latBox (a j) (m₁ j) (m₂ j))) ∧
    ∀ i, m₁ i ≤ n ∧ m₂ i ≤ n ∧ ρ / 4 ≤ packH M d * m₁ i ∧ packH M d * m₁ i ≤ 2 * ρ ∧
      ρ / 4 ≤ packH M d * m₂ i ∧ packH M d * m₂ i ≤ 2 * ρ ∧ ∃ p ∈ latBox (a i) (m₁ i) (m₂ i), p ∈ Q

/-- The cells of the pins in the core square, §47.2 and §49 [sec:readings]: the core square is a
disjoint union of rectangles with sides between `ρ/4` and `2ρ`, `D₀` is a union of some of them, and
each contains exactly one pin. The centre is at distance at least `ρ/16` from every pin, and the
centre and the pins are at distance at least `ρ/16` from the outside of their rectangle. No
rectangle crosses the boundary of the core: for odd `n` its last row and column have centred
coordinate at most `(n-1)/2`. The mesh is at most `u^{-21}`. -/
def IsCellNet (M d ρ : ℝ) {n : ℕ} [NeZero n] (Q : Set (Site n)) : Prop :=
  packH M d ≤ edgeU M (4 - d) ^ (-21 : ℝ) ∧ (∀ p ∈ Q, ρ / 16 ≤ packH M d * torusDist p 0) ∧
  ∃ (B : ℕ) (a : Fin B → Site n) (m₁ m₂ : Fin B → ℕ) (S : Finset (Fin B)),
    (∀ x : Site n, ∃ i, x ∈ latBox (a i) (m₁ i) (m₂ i)) ∧
    (∀ i j, i ≠ j → Disjoint (latBox (a i) (m₁ i) (m₂ i)) (latBox (a j) (m₁ j) (m₂ j))) ∧
    (∀ x : Site n, x ∈ (innerSq M d 0 : Set (Site n)) ↔
      ∃ i ∈ S, x ∈ latBox (a i) (m₁ i) (m₂ i)) ∧
    (∀ i, m₁ i ≤ n ∧ m₂ i ≤ n ∧ ρ / 4 ≤ packH M d * m₁ i ∧ packH M d * m₁ i ≤ 2 * ρ ∧
      ρ / 4 ≤ packH M d * m₂ i ∧ packH M d * m₂ i ≤ 2 * ρ) ∧
    (∀ i, ∃! p, p ∈ latBox (a i) (m₁ i) (m₂ i) ∧ p ∈ Q) ∧
    (∀ i, ∀ p ∈ latBox (a i) (m₁ i) (m₂ i), p ∈ Q ∨ p = 0 →
      ∀ y ∉ latBox (a i) (m₁ i) (m₂ i), ρ / 16 ≤ packH M d * torusDist p y) ∧
    ∀ i, 2 * ((cen (a i)).1 + m₁ i) ≤ n + 1 ∧ 2 * ((cen (a i)).2 + m₂ i) ≤ n + 1

/-- The cells of the core give the net of `D₀` of §47.2. -/
theorem IsCellNet.isPinNet {M d ρ : ℝ} {n : ℕ} [NeZero n] {Q : Set (Site n)}
    (h : IsCellNet M d ρ Q) : IsPinNet M d ρ Q := by
  obtain ⟨-, -, B, a, m₁, m₂, S, -, h2, h3, h4, h5, -⟩ := h
  let e := S.equivFin.symm
  refine ⟨S.card, fun i => a (e i), fun i => m₁ (e i), fun i => m₂ (e i), fun x => ?_,
    fun i j hij => h2 _ _ fun h0 => hij (e.injective (Subtype.ext h0)), fun i => ?_⟩
  · rw [h3 x]
    constructor
    · rintro ⟨i, hi, hx⟩
      exact ⟨e.symm ⟨i, hi⟩, by simpa using hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨e i, (e i).property, hx⟩
  · obtain ⟨p, hp, -⟩ := h5 (e i)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h4 (e i)
    exact ⟨b1, b2, b3, b4, b5, b6, p, hp.1, hp.2⟩

namespace PinTile

variable {b q : ℕ}

/-- The base law of labels and field. -/
def base (p : PinTile b q) : Measure (p.Sk × TileField (b * q)) :=
  (p.skLaw.prod (tileGauss (b * q))).withDensity p.baseDens

/-- The tile law of a tile with pins: the pins are applied, then the central map (§46.1). There is
no second alternative. -/
def toTile (p : PinTile b q) : Tile b q where
  Lab := p.Sk × (p.J → ℝ)
  prior := p.skLaw.prod (cubeLaw p.J)
  dens w := ENNReal.ofReal (p.out (w.1.2, 0) w.1.1 w.2)
  chg ℓ y x := p.cenMap y (ℓ.1, x)
  shiftDens y x := ENNReal.ofReal (∫ ℓ, p.out (ℓ.2, y) ℓ.1 x ∂p.skLaw.prod (cubeLaw p.J))
  lateIn _ := 1
  lateOut _ := 1

open Classical in
/-- The matrix `H - E` with literal real shifts `t_j` at the pins. -/
def ideal (p : PinTile b q) (s : TileScale) (t : p.J → ℝ) (x : TileField (b * q)) :
    Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℝ :=
  siteMat s.M s.E x + Matrix.diagonal fun i => ∑ j, if p.pos j = i then t j else 0

open Classical in
/-- (29.9) [eq:P34] for all pins at once: seen from the sites outside the chart squares, the pin
maps are literal shifts, up to the error `ε` in operator norm. -/
def PinsOK (p : PinTile b q) (s : TileScale) (ε : ℝ) (t : p.J → ℝ)
    (w : p.Sk × TileField (b * q)) : Prop :=
  IsUnit (blockOf (siteMat s.M s.E (p.pinMap t w)) p.region).det ∧
    IsUnit (blockOf (p.ideal s t w.2) p.region).det ∧
    OpLe (blockSchur (siteMat s.M s.E (p.pinMap t w)) p.region -
      blockSchur (p.ideal s t w.2) p.region) ε

end PinTile

open Classical in
/-- The properties of the tile with pins of §§45, 46 at the parameters `s` of §44, with `u = s.v`,
exceptional probabilities `e^{-D'u}`, accuracy `e^{-a'u}` of the pins, amplitude `u^{-W}`, radius
`u^{-C₁}` of the rotations and residual `e^{-c u^{0.005}}` of the witness. The number of pins is at
most `u^{Cn}`. -/
structure IsPinned {P : ℕ} [NeZero P] (s : TileScale) (D' a' c C₁ Cn W : ℝ) (p : PinTile P 1) :
    Prop where
  /-- The tile has the properties of a tile law. -/
  tile : p.toTile.IsTileLaw s
  /-- The labels have a probability law. -/
  prior : IsProbabilityMeasure p.skLaw
  /-- The label space is standard. -/
  borel : StandardBorelSpace p.Sk
  /-- The base density is measurable. -/
  meas_base : Measurable p.baseDens
  /-- (45.1) [eq:P41] after the smoothing and the restriction. -/
  base_le : ∀ w, p.baseDens w ≤ ENNReal.ofReal (Real.exp (s.v ^ (0.85 : ℝ)))
  /-- The base law has mass one. -/
  base_mass : p.base Set.univ = 1
  /-- The base density depends on the core only. -/
  base_core : ∀ σ x x', (∀ i ∈ tileSquare P 1 s.rc, x i = x' i) →
    p.baseDens (σ, x) = p.baseDens (σ, x')
  /-- The pin maps are measurable. -/
  meas_pin : Measurable fun w : (p.J → ℝ) × (p.Sk × TileField (P * 1)) => p.pinMap w.1 w.2
  /-- The law on presence is the image of the base law and of the uniform law on the whole cube. -/
  present : p.toTile.present = (p.base.prod (cubeLaw p.J)).map
    fun w => ((w.1.1, w.2), p.pinMap (fun j => p.amp * w.2 j) w.1)
  /-- The amplitude of the pins. -/
  amp_eq : p.amp = s.v ^ (-W)
  /-- The number of pins. -/
  card_le : (Fintype.card p.J : ℝ) ≤ s.v ^ Cn
  /-- The pins are at different sites. -/
  pos_inj : Function.Injective p.pos
  /-- They are in the core. -/
  pos_core : ∀ j, p.pos j ∈ tileSquare P 1 s.rc
  /-- The chart squares are in the core and do not contain the centre. -/
  region_core : p.region ⊆ tileSquare P 1 s.rc ∧ tileCtr P 1 ∉ p.region
  /-- Outside the chart squares the pin maps are translations by the shifts of the pins there. -/
  pin_off : ∀ t w, ∀ i ∉ p.region, p.pinMap t w i =
    w.2 i + Real.sqrt s.M * ∑ j, if p.pos j = i then t j else 0
  /-- Either all core sites are pins, or the pins are one in each cell of a partition of the core at
  the scale `u^{-20}`, away from the centre (§§47.2, 49). -/
  net : Set.range p.pos = tileSquare P 1 s.rc ∨
    tileCtr P 1 ∉ Set.range p.pos ∧ IsCellNet s.M (4 - s.E) (s.v ^ (-20 : ℝ))
      {z : Site (coreSide s.M) | coreSite P z ∈ Set.range p.pos}
  /-- The central map starts at the identity, with speed at most `u^{C_Θ}` in the central square. -/
  speed : (∀ w, p.cenMap 0 w = w.2) ∧ ∀ w, ∀ y : ℝ, |y| ≤ s.R →
    ∃ v, HasDerivAt (fun y' => p.cenMap y' w) v y ∧ vlen v ≤ s.v ^ s.CΘ ∧
      ∀ i ∉ tileSquare P 1 (4 * s.chartN), v i = 0
  /-- The output densities at the uniform variables in the cube and the shifts up to `R` are those
  of a system of §46.2 [sub:exposure-2]; they are zero at the other parameters. -/
  circles : ∃ (q : TileField (P * 1) × p.Sk → ℝ) (Dom Ret : Set (TileField (P * 1) × p.Sk))
    (T : (p.J → ℝ) × ℝ → TileField (P * 1) × p.Sk → TileField (P * 1))
    (DomC : p.Sk → Set (Fin (P * 1) × Fin (P * 1) → ℂ))
    (Ψ : (p.J → ℝ) × ℝ → p.Sk → (Fin (P * 1) × Fin (P * 1) → ℂ) → Fin (P * 1) × Fin (P * 1) → ℂ)
    (Λ : (p.J → ℝ) × ℝ → p.Sk → (Fin (P * 1) × Fin (P * 1) → ℂ) → ℂ),
    RotSystem s.v C₁ (expR s.v) (Real.exp (s.v ^ (0.85 : ℝ))) (s.v ^ (-C₁) / 100) p.skLaw
      {k | (∀ j, |k.1 j| ≤ 1) ∧ |k.2| ≤ s.R} q Dom Ret T p.out DomC Ψ Λ
  /-- (29.9) [eq:P34] at the pins, outside a small set of the base law and of the cube. -/
  compare : (p.base.prod (cubeLaw p.J)) {w | ¬ p.PinsOK s (Real.exp (-(a' * s.v)))
    (fun j => p.amp * w.2 j) w.1} ≤ ENNReal.ofReal (Real.exp (-(D' * s.v)))
  /-- The form bounds and the witness of (45.2) [eq:P42] before the pins, with the residual in
  `H⁻¹(D₀)`. -/
  witness : p.base {w | ¬ ∃ ψ : Site (coreSide s.M) → ℝ,
    let X : Site (coreSide s.M) → ℝ := fun z => w.2 (coreSite P z)
    FormOK (1 / 2) (s.v ^ 6) s.M (4 - s.E) X ∧
      IsDualWitness (Real.exp (-(c * s.v ^ (0.005 : ℝ)))) s.M (4 - s.E) X ψ} ≤
    ENNReal.ofReal (Real.exp (-(D' * s.v)))

/-- The conclusion of §§45, 46 on the existence of the tile with pins, for the parameters in the
regime `reg`. The constants are chosen in the order: the exponent `c` of the witness, the
exceptional order `D'`, `η` and the accuracies `a₀`, `a'`, then `B_ch`, `C₁`, then lower bounds
for `Cn`, `C_Θ`, `C₀` and `W`, then the threshold. -/
def PinnedTileExists (reg : TileScale → Prop) : Prop :=
  ∃ d₀ c₀ : ℝ, 0 < d₀ ∧ d₀ ≤ 1 ∧ 0 < c₀ ∧ ∀ c D' η a₀ a' : ℝ, 0 < c → c ≤ c₀ → 0 < η →
    η ≤ 1 / 2 → 1 < a₀ → 1 < a' →
    ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ Bch : ℝ, B₁ ≤ Bch → ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ C₁ : ℝ, C₂ ≤ C₁ →
    ∃ Cm : ℝ, 0 < Cm ∧ ∀ Cn CΘ C₀ W : ℝ, Cm ≤ Cn → Cm ≤ CΘ → Cm ≤ C₀ → Cm ≤ W → ∃ K₀ : ℝ,
    ∀ M E : ℝ, 1 < M → 4 - d₀ ≤ E → E ≤ 4 → K₀ ≤ edgeScale M E →
    ∀ (P : ℕ) [NeZero P], IsPitch M P → reg (edgeTile M E η a₀ Bch CΘ C₀) →
      ∃ p : PinTile P 1, IsPinned (edgeTile M E η a₀ Bch CΘ C₀) D' a' c C₁ Cn W p

end AndersonEdge
