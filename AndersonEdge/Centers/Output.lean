module

public import AndersonEdge.Centers.Native
public import AndersonEdge.Centers.Weights

/-!
# The selected sites as one record

§36 [sec:centers]: the boxes, the selected sites, the exceptional event, the labels for lists with
one element, and the tests of the charts at the selected sites for all late times.
-/

@[expose] public section

open MeasureTheory Finset
open Anderson2D.Flow Anderson2D.Grid AndersonEdge.Lower AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {κ ι Ω : Type}

open Classical in
/-- The conclusion of §36.1 [inw:30.1] on a probability space with the past `mp` of the time `i`:
the boxes `B` in the tiles `A` of scaled width `w`, the nominal sites, the selected sites, the
labels `lab` for lists with one element, and the exception `bad`. Nothing here depends on the
candidate or on its diagonal. -/
structure CenterOut (A₀ T u h w : ℝ) [Fintype κ] (A : BoxFam l κ) [Fintype ι] (B : BoxFam l ι)
    (mp : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) (nom : ι → Site l)
    (site : Ω → ι → Site l) (lab : Finset ι) (bad : Set Ω) : Prop where
  /-- The boxes. -/
  boxes : CenterBoxes h (listCost u) (sizeCut u) A B
  /-- The nominal sites. -/
  nom_mem : ∀ j, nom j ∈ B.box j
  /-- The selected sites lie in their boxes, at every history. -/
  site_mem : ∀ ω j, site ω j ∈ B.box j
  /-- In the fine case the nominal and the selected sites lie in the middle halves of their boxes,
  §36.1 [inw:30.1]: every site at scaled distance at most `e^{−L}/16` from them is in the box. So
  the sites of different boxes have a scaled distance above `e^{−L}/16`. -/
  middle : h < Real.exp (-sizeCut u) → ∀ j y,
    (h * (torusDist (nom j) y : ℝ) ≤ Real.exp (-listCost u) / 16 → y ∈ B.box j) ∧
      ∀ ω, h * (torusDist (site ω j) y : ℝ) ≤ Real.exp (-listCost u) / 16 → y ∈ B.box j
  /-- The selected sites are functions of the past of `i`. -/
  site_meas : ∀ j, Measurable[mp] fun ω => site ω j
  /-- The exception belongs to the past of `i`. -/
  bad_meas : MeasurableSet[mp] bad
  /-- The exception under the unconditional law. -/
  bad_prob : μ bad ≤ ENNReal.ofReal (Real.exp (-(A₀ * T)))
  /-- Off the exception fewer than `⌈u²⌉` boxes of each tile are moved. -/
  moved : ∀ ω ∉ bad, ∀ a, ((B.over A {a}).filter fun j => site ω j ≠ nom j).card < ⌈u ^ 2⌉₊
  /-- In the literal case nothing is moved. -/
  literal : Real.exp (-sizeCut u) ≤ h → ∀ ω, site ω = nom
  /-- The number of the boxes in a set of tiles: `e^{O(H₀ + log u)}` for each tile. -/
  count : ∀ F : Finset κ,
    ((B.over A F).card : ℝ) ≤ F.card * (64 * w ^ 2 * Real.exp (2 * sizeCut u))
  /-- Every site is near a label, for every choice of the sites. -/
  near : ∀ x, ∃ j ∈ lab, ∀ y ∈ B.box j,
    h * (torusDist x y : ℝ) ≤ 4 * (u ^ 10)⁻¹ + 2 * Real.exp (-listCost u)
  /-- The number of the labels in a set of tiles is polynomial. -/
  few : ∀ F : Finset κ, ((lab ∩ B.over A F).card : ℝ) ≤ F.card * (16 * w ^ 2 * u ^ 20)

/-! ### The family of the possible sites -/

/-- A placement of `k + 1` candidates in a rectangle, §36.1 [inw:30.1]: the squares of half side
`min(s₁, s₂)/4` about them lie in the rectangle, and those of half side `m` are disjoint. -/
def output_placed (m k : ℕ) (g : Site l × ℕ × ℕ) (q : Fin (k + 1) → Site l) : Prop :=
  (∀ c y, torusDist (q c) y ≤ min g.2.1 g.2.2 / 4 → y ∈ Packet.latBox g.1 g.2.1 g.2.2) ∧
    ∀ c c' y, torusDist (q c) y ≤ m → torusDist (q c') y ≤ m → c = c'

end AndersonEdge
