module

public import AndersonEdge.Lift.Residual
public import Anderson2D.Forest.TreeCost
public import Anderson2D.Inner.Graphs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# The residual of the tiles and its components

§25.4 [sub:common-path-4]: the residual `T_*` as a sum over the tiles, the graph of the scaled
distance `e^{10t}`, its components on the surviving tiles, and their separation.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Spatial Anderson2D.Forest Anderson2D.Inner

noncomputable section

namespace AndersonEdge

variable {l k : ℕ} [NeZero l] [NeZero k]

/-- The residual of §25.3 [sub:common-path-3] as a sum over the `k²` tiles of the torus, on the
physical lattice: `R ω a` is the lifted part of the tile `a`, with entries on the region `Fa a`, and
`BA ω a` is its charge. `A` is the event of the warm part, `mp` the past of `s_w`. -/
structure TileSum {Ω : Type*} (mp : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
    (κ Ca u h T : ℝ) (A : Set Ω) (Fa : TileIndex k k → Finset (Site l))
    (R : Ω → TileIndex k k → Matrix (Site l) (Site l) ℂ) (BA : Ω → TileIndex k k → ℝ) : Prop where
  /-- Functions of the past of `s_w`. -/
  meas : MeasurableSet[mp] A ∧ ∀ a, (Measurable[mp] fun ω => R ω a) ∧ Measurable[mp] fun ω => BA ω a
  /-- The part of every set of tiles is a sum of signed layers with powers of `u`. -/
  layers : ∀ ω (S : Finset (TileIndex k k)), ∃ (nl : ℕ) (cg : Fin nl → CellGrid l)
    (Bl : Fin nl → Matrix (Site l) (Site l) ℂ), SignedLayers h (u ^ κ) cg Bl ∧
      ∑ a ∈ S, R ω a = ∑ j, Bl j
  /-- The entries lie on the region of the tile. -/
  support : ∀ ω a x z, R ω a x z ≠ 0 → x ∈ Fa a ∧ z ∈ Fa a
  /-- The regions are not empty, and the distance of two regions is comparable to the distance of
  the tiles. -/
  near : (∀ a, (Fa a).Nonempty) ∧ ∀ a b, ∀ x ∈ Fa a, ∀ z ∈ Fa b,
    h * torusDist x z ≤ u ^ κ * (1 + indexDist a b) ∧ (indexDist a b : ℝ) ≤ 3 + h * torusDist x z
  /-- The number of tiles. -/
  count : (k : ℝ) ^ 2 ≤ Real.exp (12 * T)
  /-- The link of rank and charge for (25.3) [eq:G97]. -/
  rank : ∀ ω ∈ A, ∀ a, BA ω a ≤ u ^ (0.99 : ℝ) →
    ((R ω a).rank : ℝ) ≤ u ^ (-(0.00018 : ℝ)) * BA ω a
  /-- (25.2) [eq:G96] with the rate `1/16`, and the maximum of the charges. -/
  charge : ((∀ ω a, 0 ≤ BA ω a) ∧ ∀ S : Finset (TileIndex k k),
    ∫⁻ ω in {ω | ∀ a ∈ S, 0 < BA ω a}, ENNReal.ofReal (Real.exp (1 / 16 * ∑ a ∈ S, BA ω a)) ∂μ ≤ 1)
    ∧ ∀ ω ∈ A, ∀ a, BA ω a ≤ Ca * T

/-- The operator `A − ∑_{a ∈ S} R_a` with the residual of the surviving tiles `S`,
§25.4 [sub:common-path-4]. -/
def tileOp (R : TileIndex k k → Matrix (Site l) (Site l) ℂ) (S : Finset (TileIndex k k)) :
    Matrix (Site l) (Site l) ℂ :=
  Anderson2D.hopping l - ∑ a ∈ S, R a

/-- The residual `Δ_S` of the set `S` of tiles, §25.4 [sub:common-path-4]. -/
def tilePt (R : TileIndex k k → Matrix (Site l) (Site l) ℂ) (S : Finset (TileIndex k k)) :
    Matrix (Site l) (Site l) ℂ :=
  ∑ a ∈ S, R a

/-- The region `F_S` of a set of tiles, §25.4 [sub:common-path-4]. -/
def tileReg (Fa : TileIndex k k → Finset (Site l)) (S : Finset (TileIndex k k)) :
    Finset (Site l) :=
  S.biUnion Fa

/-- The graph of §25.4 [sub:common-path-4] at the end `t` of an interval: two tiles are joined if
their regions are at scaled distance at most `e^{10t}`. -/
def joinG (h : ℝ) (Fa : TileIndex k k → Finset (Site l)) (t : ℝ) :
    SimpleGraph (TileIndex k k) where
  Adj a b := a ≠ b ∧ ∃ x ∈ Fa a, ∃ z ∈ Fa b, h * torusDist x z ≤ Real.exp (10 * t)
  symm := ⟨fun _ _ ⟨hab, x, hx, z, hz, hd⟩ =>
    ⟨hab.symm, z, hz, x, hx, by
      rwa [torusDist, cyclicDist, cyclicDist, min_comm (z.1 - x.1).val, min_comm (z.2 - x.2).val]⟩⟩
  loopless := ⟨fun _ hh => hh.1 rfl⟩

open Classical in
/-- The charge of an active tile, §25.4 [sub:common-path-4]: `B_a` if the residual of the tile is
not zero on the event of the warm part, and zero otherwise. -/
def actCh {Ω : Type*} (A : Set Ω) (R : Ω → TileIndex k k → Matrix (Site l) (Site l) ℂ)
    (BA : Ω → TileIndex k k → ℝ) (ω : Ω) (a : TileIndex k k) : ℝ :=
  if ω ∈ A ∧ R ω a ≠ 0 then BA ω a else 0

omit [NeZero l] in
/-- A sum of real symmetric matrices is real symmetric, for the residuals of §25.4
[sub:common-path-4]. -/
private lemma tiles_realSym_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (Site l) (Site l) ℂ)
    (hM : ∀ i, RealSym (M i)) : RealSym (∑ i ∈ s, M i) := by
  refine ⟨Matrix.IsHermitian.ext fun x y => ?_, fun x y => ?_⟩
  · rw [Matrix.sum_apply, Matrix.sum_apply, star_sum]
    exact Finset.sum_congr rfl fun i _ => (hM i).1.apply x y
  · rw [Matrix.sum_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => (hM i).2 x y

/-- The operator norm of a sum of layers, each of norm at most `c`, is at most the number of
layers times `c`, as used for (25.3) [eq:G97]. -/
private lemma tiles_opNorm_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (Site l) (Site l) ℂ)
    {c t : ℝ} (hc : 0 ≤ c) (hM : ∀ i ∈ s, OpNormLe (M i) c) (ht : (s.card : ℝ) * c ≤ t) :
    OpNormLe (∑ i ∈ s, M i) t := by
  intro v
  have h1 : ∀ a, ‖((∑ i ∈ s, M i) *ᵥ v) a‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖(M i *ᵥ v) a‖ ^ 2 := by
    intro a
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
  calc ∑ a, ‖((∑ i ∈ s, M i) *ᵥ v) a‖ ^ 2
      ≤ ∑ a, (s.card : ℝ) * ∑ i ∈ s, ‖(M i *ᵥ v) a‖ ^ 2 := Finset.sum_le_sum fun a _ => h1 a
    _ = (s.card : ℝ) * ∑ i ∈ s, ∑ a, ‖(M i *ᵥ v) a‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (s.card : ℝ) * ∑ _i ∈ s, c ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
        gcongr with i hi
        exact hM i hi v
    _ = ((s.card : ℝ) * c) ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ t ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
        gcongr

/-- The graphs grow with the time. -/
theorem joinG_mono {h : ℝ} (Fa : TileIndex k k → Finset (Site l)) {s t : ℝ} (hst : s ≤ t) :
    joinG h Fa s ≤ joinG h Fa t := by
  rintro a b ⟨hab, x, hx, z, hz, hd⟩
  exact ⟨hab, x, hx, z, hz, hd.trans (Real.exp_le_exp.2 (by linarith))⟩

variable {Ω : Type*} {mp : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
  {κ Ca u h T : ℝ} {A : Set Ω} {Fa : TileIndex k k → Finset (Site l)}
  {R : Ω → TileIndex k k → Matrix (Site l) (Site l) ℂ} {BA : Ω → TileIndex k k → ℝ}

/-- The edges of the graph at `t ≥ 2` have the cost `6 log(1 + d_tile) ≤ 67t` of §25.7
[sub:common-path-7], and tiles at distance at most five are joined once `6u^κ ≤ e^{10t}`. -/
theorem joinG_cost (hR : TileSum mp μ κ Ca u h T A Fa R BA) {t : ℝ} (ht : 2 ≤ t)
    (a b : TileIndex k k) : ((joinG h Fa t).Adj a b → edgeCost a b ≤ 67 * t) ∧
      (6 * u ^ κ ≤ Real.exp (10 * t) → a ≠ b → indexDist a b ≤ 5 → (joinG h Fa t).Adj a b) := by
  refine ⟨?_, fun h6 hab h5 => ?_⟩
  · rintro ⟨-, x, hx, z, hz, hd⟩
    have h1 : (indexDist a b : ℝ) ≤ 3 + Real.exp (10 * t) := by
      have := (hR.near.2 a b x hx z hz).2
      linarith
    have h2 : (5 : ℝ) ≤ Real.exp 2 := by
      have := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)
      norm_num at this
      exact this
    have h3 : 1 ≤ Real.exp (10 * t) := Real.one_le_exp (by linarith)
    have h4 : 1 + (indexDist a b : ℝ) ≤ Real.exp (10 * t + 2) := by
      rw [Real.exp_add]
      calc 1 + (indexDist a b : ℝ) ≤ Real.exp (10 * t) * 5 := by linarith
        _ ≤ Real.exp (10 * t) * Real.exp 2 := by gcongr
    have h5 := (Real.log_le_iff_le_exp (by positivity)).2 h4
    unfold edgeCost
    linarith
  · obtain ⟨x, hx⟩ := hR.near.1 a
    obtain ⟨z, hz⟩ := hR.near.1 b
    refine ⟨hab, x, hx, z, hz, (hR.near.2 a b x hx z hz).1.trans ?_⟩
    have h5' : (indexDist a b : ℝ) ≤ 5 := by exact_mod_cast h5
    rcases le_or_gt 0 (u ^ κ) with hu | hu
    · calc u ^ κ * (1 + (indexDist a b : ℝ)) ≤ u ^ κ * 6 := by gcongr; linarith
        _ ≤ Real.exp (10 * t) := by linarith
    · exact (mul_nonpos_of_nonpos_of_nonneg hu.le (by positivity)).trans (Real.exp_pos _).le

/-- The other surviving tiles are at scaled distance more than `e^{10t}` from a component,
§25.4 [sub:common-path-4]. -/
theorem comps_apart (Fa : TileIndex k k → Finset (Site l)) {t : ℝ} {X P : Finset (TileIndex k k)}
    (hP : P ∈ comps (joinG h Fa t) X) {a b : TileIndex k k} (ha : a ∈ P) (hb : b ∈ X)
    (hbP : b ∉ P) {x z : Site l} (hx : x ∈ Fa a) (hz : z ∈ Fa b) :
    Real.exp (10 * t) < h * torusDist x z := by
  by_contra hd
  have haX : a ∈ X := graphs_subset hP ha
  have hab : a ≠ b := fun e => hbP (e ▸ ha)
  have hadj : (joinG h Fa t).Adj a b := ⟨hab, x, hx, z, hz, not_lt.1 hd⟩
  have hind : ((joinG h Fa t).induce (X : Set (TileIndex k k))).Adj ⟨a, haX⟩ ⟨b, hb⟩ := hadj
  refine hbP ?_
  rw [← graphs_eq_compOf hP ha]
  exact graphs_mem_compOf.2 ⟨haX, hb, hind.reachable⟩

/-- A tile sum is a perturbation of §24.1 [sub:native-legs-1]: the residual of every set of tiles is
real symmetric, has scaled operator norm `u^{2κ}` and scaled range `u^κ`. -/
theorem tilePt_size (hR : TileSum mp μ κ Ca u h T A Fa R BA) (hu : 1 ≤ u) (hκ : 0 ≤ κ) (ω : Ω)
    (S : Finset (TileIndex k k)) : RealSym (tilePt (R ω) S) ∧
      OpNormLe (tilePt (R ω) S) (u ^ (2 * κ) * h ^ 2) ∧
      ∀ x z, u ^ κ < h * torusDist x z → tilePt (R ω) S x z = 0 := by
  obtain ⟨nl, cg, Bl, hB, hsum⟩ := hR.layers ω S
  rw [show tilePt (R ω) S = ∑ j, Bl j from hsum]
  have hu0 : 0 < u := by linarith
  have hK : 0 ≤ u ^ κ * h ^ 2 := mul_nonneg (Real.rpow_pos_of_pos hu0 κ).le (sq_nonneg h)
  refine ⟨tiles_realSym_sum _ _ hB.real, ?_, fun x z hxz => ?_⟩
  · refine tiles_opNorm_sum Finset.univ Bl hK (fun j _ => hB.norm j) ?_
    rw [Finset.card_univ, Fintype.card_fin, two_mul, Real.rpow_add hu0, mul_assoc]
    exact mul_le_mul_of_nonneg_right hB.layers hK
  · rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun j _ => hB.block j x z fun hc => (hB.range j x z hc).not_gt hxz

end AndersonEdge
