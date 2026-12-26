module

public import AndersonEdge.Exposure.PinTile

/-!
# Laws with pins at a free size

The properties of a tile with pins on which the incident average rests, for any number of units and
of sites per unit and for a free size `κ`; the column relation (47.3) [eq:P53] on a tile; and the
field with literal pins. The laws of §60 and §66 use them at `κ = k` and `κ = u`.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace AndersonEdge.Well

variable {b q : ℕ}

/-- The field after literal real shifts `t_j` of `H` at the pins. -/
def pinField {P : ℕ} {J : Type*} [Fintype J] (pos : J → Fin P × Fin P) (M : ℝ) (t : J → ℝ)
    (x : TileField P) : TileField P :=
  x + ∑ j, Pi.single (pos j) (Real.sqrt M * t j)

/-- The column relation (47.3) [eq:P53] on a tile with core `C`: a function `w₀` on the core with
value one at the centre `o` and at most `H` in modulus, and `(H - E) w₀ = c + e` with `c` on the
pins, `‖c‖₁ ≤ δ`, and `e` on the core, `‖e‖₂ ≤ ε`. -/
def PinColumn {P : ℕ} {J : Type*} (M E : ℝ) (pos : J → Fin P × Fin P) (o : Fin P × Fin P)
    (C : Set (Fin P × Fin P)) (H δ ε : ℝ) (x : TileField P) : Prop :=
  ∃ w₀ c e : Fin P × Fin P → ℝ, w₀ o = 1 ∧ (∀ i ∉ C, w₀ i = 0) ∧ (∀ i, |w₀ i| ≤ H) ∧
    siteMat M E x *ᵥ w₀ = c + e ∧ (∀ i ∉ Set.range pos, c i = 0) ∧ ∑ i, |c i| ≤ δ ∧
    (∀ i ∉ C, e i = 0) ∧ Real.sqrt (∑ i, e i ^ 2) ≤ ε

/-- The properties of a tile with pins that are common to §§47, 60, 66, at the size `κ`: the base
law with density at most `e^{κ^{0.85}}`, the pins of amplitude `κ^{-W}` applied to it with
independent uniform variables, at most `κ^{Cn}` pins in the core, and (29.9) [eq:P34] at all pins
with accuracy `acc` outside probability `exc`. The chart squares stay one site away from the
boundary of the core. -/
structure IsPinLaw [NeZero b] [NeZero q] (s : TileScale) (κ acc exc Cn W : ℝ) (p : PinTile b q) :
    Prop where
  /-- The tile has the properties of a tile law. -/
  tile : p.toTile.IsTileLaw s
  /-- The labels have a probability law. -/
  prior : IsProbabilityMeasure p.skLaw
  /-- The label space is standard. -/
  borel : StandardBorelSpace p.Sk
  /-- The base density is measurable. -/
  meas_base : Measurable p.baseDens
  /-- The bound of the base density. -/
  base_le : ∀ w, p.baseDens w ≤ ENNReal.ofReal (Real.exp (κ ^ (0.85 : ℝ)))
  /-- The base law has mass one. -/
  base_mass : p.base Set.univ = 1
  /-- The base density depends on the core only. -/
  base_core : ∀ σ x x', (∀ i ∈ tileSquare b q s.rc, x i = x' i) →
    p.baseDens (σ, x) = p.baseDens (σ, x')
  /-- The pin maps are measurable. -/
  meas_pin : Measurable fun w : (p.J → ℝ) × (p.Sk × TileField (b * q)) => p.pinMap w.1 w.2
  /-- The law on presence is the image of the base law and of the uniform law on the whole cube. -/
  present : p.toTile.present = (p.base.prod (cubeLaw p.J)).map
    fun w => ((w.1.1, w.2), p.pinMap (fun j => p.amp * w.2 j) w.1)
  /-- The amplitude of the pins. -/
  amp_eq : p.amp = κ ^ (-W)
  /-- There is a pin. -/
  pins : Nonempty p.J
  /-- The number of pins. -/
  card_le : (Fintype.card p.J : ℝ) ≤ κ ^ Cn
  /-- The pins are at different sites. -/
  pos_inj : Function.Injective p.pos
  /-- They are in the core. -/
  pos_core : ∀ j, p.pos j ∈ tileSquare b q s.rc
  /-- The chart squares are inside the core and do not contain the centre. -/
  region_core : p.region ⊆ tileSquare b q (s.rc - 1) ∧ tileCtr b q ∉ p.region
  /-- Outside the chart squares the pin maps are translations by the shifts of the pins there. -/
  pin_off : ∀ t w, ∀ i ∉ p.region, p.pinMap t w i = pinField p.pos s.M t w.2 i
  /-- (29.9) [eq:P34] at the pins, outside a small set of the base law and of the cube. -/
  compare : (p.base.prod (cubeLaw p.J)) {w | ¬ p.PinsOK s acc (fun j => p.amp * w.2 j) w.1} ≤
    ENNReal.ofReal exc

/-- The properties at one accuracy and exceptional probability give those at larger ones. -/
theorem IsPinLaw.mono [NeZero b] [NeZero q] {s : TileScale} {κ acc acc' exc exc' Cn W : ℝ}
    {p : PinTile b q} (h : IsPinLaw s κ acc exc Cn W p) (ha : acc ≤ acc') (he : exc ≤ exc') :
    IsPinLaw s κ acc' exc' Cn W p := by
  refine { h with compare := ?_ }
  refine le_trans (measure_mono fun w hw => ?_) (h.compare.trans (ENNReal.ofReal_le_ofReal he))
  exact fun hP => hw ⟨hP.1, hP.2.1, fun v => (hP.2.2 v).trans
    (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _))⟩

end AndersonEdge.Well
