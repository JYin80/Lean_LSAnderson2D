module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Integration

/-!
# Laws of one tile

A tile law with labels, given by properties: the input density, the central map with the density of
its output at every fixed central shift, an optional second alternative, and the core. It contains
the laws of (44.1) [eq:A2], (64.2) [disp:recursion:2] and (66.4) [disp:growing:4].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge

/-- The standardized field on a square of side `P`. -/
abbrev TileField (P : ℕ) : Type := Fin P × Fin P → ℝ

/-- The product standard Gaussian law `γ` on a square of side `P` (§44.2). -/
def tileGauss (P : ℕ) : Measure (TileField P) := Measure.pi fun _ => gaussianReal 0 1

/-- The parameters of a tile law. -/
structure TileScale where
  /-- The inverse variance `M` of the potential. -/
  M : ℝ
  /-- The energy. -/
  E : ℝ
  /-- The chart parameter: `u` in §44, `k²` in §60, `u²` in §66. -/
  v : ℝ
  /-- The probability and the strength of a mark, `p = σ`. -/
  p : ℝ
  /-- The bound on the densities of the marked alternative. -/
  Λ : ℝ
  /-- The range of the central shift. -/
  R : ℝ
  /-- The accuracy of the central map. -/
  a₀ : ℝ
  /-- The power of the chart. -/
  Bch : ℝ
  /-- The power in the size of the central map. -/
  CΘ : ℝ
  /-- The probability of the second alternative, zero for a pure law. -/
  p' : ℝ
  /-- The strength of a contact of the second alternative. -/
  σ' : ℝ
  /-- The bound on the densities of the second alternative. -/
  Λ' : ℝ
  /-- The radius of the core in sites. -/
  rc : ℕ

namespace TileScale

variable (s : TileScale)

/-- `K_ch = v^{12 B_ch}` (§44.2). -/
def chartK : ℝ := s.v ^ (12 * s.Bch)

/-- `n₀ = ⌊√M K_ch^{-2}⌋` (§44.2). -/
def chartN : ℕ := ⌊Real.sqrt s.M * s.chartK ^ (-2 : ℝ)⌋₊

/-- The fine regime `n₀ ≥ K_ch^{100000}` (§44.2). -/
def IsFine : Prop := s.chartK ^ (100000 : ℝ) ≤ s.chartN

end TileScale

section TileLaw

/-- The centre of a tile of `b` units with `q` sites per unit. -/
def tileCtr (b q : ℕ) [NeZero b] [NeZero q] : Fin (b * q) × Fin (b * q) :=
  (Fin.ofNat (b * q) (b / 2 * q), Fin.ofNat (b * q) (b / 2 * q))

/-- The square of side `2r + 1` about the centre. -/
def tileSquare (b q : ℕ) [NeZero b] [NeZero q] (r : ℕ) : Set (Fin (b * q) × Fin (b * q)) :=
  {x | |(x.1 : ℤ) - (tileCtr b q).1| ≤ r ∧ |(x.2 : ℤ) - (tileCtr b q).2| ≤ r}

/-- The data of a tile law on a tile of `b` units with `q` sites per unit: labels with their prior,
the density of labels and field on presence relative to prior times `γ`, the central map
`chg ℓ y : x ↦ x'` for the real shift `y` of the Hamiltonian, the density of its output at the fixed
shift `y`, and the two densities of the second alternative. -/
structure Tile (b q : ℕ) where
  /-- The auxiliary labels. -/
  Lab : Type
  /-- The measurable sets of labels. -/
  [mLab : MeasurableSpace Lab]
  /-- The prior law of the labels. -/
  prior : Measure Lab
  /-- The input density on presence. -/
  dens : Lab × TileField (b * q) → ℝ≥0∞
  /-- The central map. -/
  chg : Lab → ℝ → TileField (b * q) → TileField (b * q)
  /-- The density of the field on presence after the central map at a fixed shift. -/
  shiftDens : ℝ → TileField (b * q) → ℝ≥0∞
  /-- The input density of the second alternative. -/
  lateIn : TileField (b * q) → ℝ≥0∞
  /-- The completed density of the second alternative. -/
  lateOut : TileField (b * q) → ℝ≥0∞

attribute [instance] Tile.mLab

/-- Nearest-neighbour hopping inside a square. -/
def tileHop (P : ℕ) : Matrix (Fin P × Fin P) (Fin P × Fin P) ℝ := Matrix.of fun x y =>
  if |(x.1 : ℤ) - y.1| + |(x.2 : ℤ) - y.2| = 1 then 1 else 0

open Classical in
/-- The Dirichlet pencil `E - H` on the square of side `32 n₀ + 1` about the centre, for the field
`x` and the real shift `y` of `H` at the centre. -/
def squarePencil (b q : ℕ) [NeZero b] [NeZero q] (s : TileScale) (x : TileField (b * q)) (y : ℝ) :
    Matrix (tileSquare b q (16 * s.chartN)) (tileSquare b q (16 * s.chartN)) ℝ :=
  Matrix.of fun a c => (if a = c then s.E - x a / Real.sqrt s.M -
    (if a.val = tileCtr b q then y else 0) else 0) - tileHop (b * q) a c

open Classical in
/-- `B_∂ᵀ (E - H)⁻¹ B_∂`: the central square seen from its exterior. -/
def squareSchur (b q : ℕ) [NeZero b] [NeZero q] (s : TileScale) (x : TileField (b * q)) (y : ℝ) :
    Matrix ↥(tileSquare b q (16 * s.chartN))ᶜ ↥(tileSquare b q (16 * s.chartN))ᶜ ℝ :=
  let B := (tileHop (b * q)).submatrix (Subtype.val : tileSquare b q (16 * s.chartN) → _)
    (Subtype.val : ↥(tileSquare b q (16 * s.chartN))ᶜ → _)
  Bᵀ * (squarePencil b q s x y)⁻¹ * B

namespace Tile

variable {b q : ℕ}

/-- A sample of one tile: the status (`0` absent, `1` marked, `2` second alternative), the labels
and the field. On absence and on the second alternative the labels are drawn from the prior. -/
abbrev Sample (t : Tile b q) : Type := Fin 3 × (t.Lab × TileField (b * q))

/-- `F₁`: the density of the field on presence. -/
def F₁ (t : Tile b q) (x : TileField (b * q)) : ℝ≥0∞ := ∫⁻ ℓ, t.dens (ℓ, x) ∂t.prior

/-- The joint law of labels and field on presence. -/
def present (t : Tile b q) : Measure (t.Lab × TileField (b * q)) :=
  (t.prior.prod (tileGauss (b * q))).withDensity t.dens

/-- `F_c` for the central shift law `ν`. -/
def Fc (t : Tile b q) (ν : Measure ℝ) (x : TileField (b * q)) : ℝ≥0∞ := ∫⁻ y, t.shiftDens y x ∂ν

/-- The density of absence, `1 - p F_c - p' L_c`. -/
def absent (t : Tile b q) (s : TileScale) (ν : Measure ℝ) (x : TileField (b * q)) : ℝ≥0∞ :=
  1 - (ENNReal.ofReal s.p * t.Fc ν x + ENNReal.ofReal s.p' * t.lateOut x)

/-- The law of one tile with central shift law `ν`: (44.1) [eq:A2] when `p' = 0`, and
(64.2) [disp:recursion:2], (66.4) [disp:growing:4] with a second alternative. -/
def law (t : Tile b q) (s : TileScale) (ν : Measure ℝ) : Measure t.Sample :=
  (Measure.dirac 1).prod (ENNReal.ofReal s.p • t.present) +
  (Measure.dirac 2).prod (ENNReal.ofReal s.p' •
    t.prior.prod ((tileGauss (b * q)).withDensity t.lateIn)) +
  (Measure.dirac 0).prod (t.prior.prod ((tileGauss (b * q)).withDensity (t.absent s ν)))

/-- The law of one tile that carries the second alternative alone, `p' L₁` and `1 - p' L_c`. -/
def lateLaw (t : Tile b q) (s : TileScale) : Measure t.Sample :=
  (Measure.dirac 2).prod (ENNReal.ofReal s.p' •
    t.prior.prod ((tileGauss (b * q)).withDensity t.lateIn)) +
  (Measure.dirac 0).prod (t.prior.prod
    ((tileGauss (b * q)).withDensity fun x => 1 - ENNReal.ofReal s.p' * t.lateOut x))

variable [NeZero b] [NeZero q]

open Classical in
/-- (29.9) [eq:P34] at one label and field, for all real shifts up to `R`: moving the field by the
central map is, seen from the exterior, the shift `y` at the centre. -/
def ExteriorOK (t : Tile b q) (s : TileScale) (ℓ : t.Lab) (x : TileField (b * q)) : Prop :=
  ∀ y : ℝ, |y| ≤ s.R → IsUnit (squarePencil b q s (t.chg ℓ y x) 0).det ∧
    IsUnit (squarePencil b q s x y).det ∧
    ‖squareSchur b q s (t.chg ℓ y x) 0 - squareSchur b q s x y‖ ≤ Real.exp (-(s.a₀ * s.v))

/-- The properties of a tile law. None of them contains the central shift law: the bound and the
core property of `shiftDens` hold at every fixed shift (§46.1). -/
structure IsTileLaw (t : Tile b q) (s : TileScale) : Prop where
  /-- The variance is positive. -/
  M_pos : 0 < s.M
  /-- The mark probability is positive. -/
  p_pos : 0 < s.p
  /-- The probability and the strength of the second alternative are nonnegative. -/
  late_nonneg : 0 ≤ s.p' ∧ 0 ≤ s.σ'
  /-- The density bounds are nonnegative. -/
  dens_nonneg : 0 ≤ s.Λ ∧ 0 ≤ s.Λ'
  /-- The total density of the alternatives with a contact is at most one half. -/
  small : s.p * s.Λ + s.p' * s.Λ' ≤ 1 / 2
  /-- The core contains no boundary site of the tile. -/
  room : s.rc + 1 ≤ b / 2 * q ∧ b / 2 * q + s.rc + 2 ≤ b * q
  /-- The square of the central map lies in the core. -/
  chart_core : 16 * s.chartN ≤ s.rc
  /-- The prior is a probability law. -/
  prior : IsProbabilityMeasure t.prior
  /-- The input density is measurable. -/
  meas_dens : Measurable t.dens
  /-- The input density is at most `Λ`. -/
  sup_dens : ∀ w, t.dens w ≤ ENNReal.ofReal s.Λ
  /-- The input law has mass one. -/
  mass : t.present Set.univ = 1
  /-- The input density depends on the core only. -/
  core_dens : ∀ ℓ x x', (∀ i ∈ tileSquare b q s.rc, x i = x' i) → t.dens (ℓ, x) = t.dens (ℓ, x')
  /-- The central map is jointly measurable. -/
  meas_chg : Measurable fun w : (t.Lab × TileField (b * q)) × ℝ => t.chg w.1.1 w.2 w.1.2
  /-- The output density is jointly measurable. -/
  meas_shift : Measurable fun w : ℝ × TileField (b * q) => t.shiftDens w.1 w.2
  /-- The output density is at most `Λ` at every fixed shift. -/
  sup_shift : ∀ y, |y| ≤ s.R → ∀ x, t.shiftDens y x ≤ ENNReal.ofReal s.Λ
  /-- The output density depends on the core only at every fixed shift. -/
  core_shift : ∀ y, |y| ≤ s.R → ∀ x x', (∀ i ∈ tileSquare b q s.rc, x i = x' i) →
    t.shiftDens y x = t.shiftDens y x'
  /-- `shiftDens y` is the density of the field after the central map at the shift `y`. -/
  shift_law : ∀ y, |y| ≤ s.R → t.present.map (fun w => t.chg w.1 y w.2) =
    (tileGauss (b * q)).withDensity (t.shiftDens y)
  /-- In the literal regime the central map is the translation of the central coordinate. -/
  literal : ¬ s.IsFine → ∀ ℓ y x, t.chg ℓ y x = x + Pi.single (tileCtr b q) (Real.sqrt s.M * y)
  /-- In the fine regime the central map moves only the central square, by at most
  `v^{C_Θ} |y|` (29.7) [eq:P32]. -/
  moves : s.IsFine → ∀ ℓ y x, |y| ≤ s.R →
    (∀ i ∉ tileSquare b q (4 * s.chartN), t.chg ℓ y x i = x i) ∧
      Real.sqrt (∑ i, (t.chg ℓ y x i - x i) ^ 2) ≤ s.v ^ s.CΘ * |y|
  /-- In the fine regime (29.9) [eq:P34] holds outside a set of small mass. -/
  exterior : s.IsFine → t.present {w | ¬ t.ExteriorOK s w.1 w.2} ≤
    ENNReal.ofReal (Real.exp (-(s.a₀ * s.v)))
  /-- The two densities of the second alternative are measurable. -/
  meas_late : Measurable t.lateIn ∧ Measurable t.lateOut
  /-- They are at most `Λ'`. -/
  sup_late : ∀ x, t.lateIn x ≤ ENNReal.ofReal s.Λ' ∧ t.lateOut x ≤ ENNReal.ofReal s.Λ'
  /-- They have mass one. -/
  mass_late : ∫⁻ x, t.lateIn x ∂tileGauss (b * q) = 1 ∧ ∫⁻ x, t.lateOut x ∂tileGauss (b * q) = 1
  /-- They depend on the core only. -/
  core_late : ∀ x x', (∀ i ∈ tileSquare b q s.rc, x i = x' i) →
    t.lateIn x = t.lateIn x' ∧ t.lateOut x = t.lateOut x'

variable {t : Tile b q} {s : TileScale} {ν : Measure ℝ}

/-- `F_c` is at most `Λ` for every central shift law on `[-R, R]`. -/
theorem Fc_le (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R)
    (x : TileField (b * q)) : t.Fc ν x ≤ ENNReal.ofReal s.Λ := by
  calc t.Fc ν x ≤ ∫⁻ _, ENNReal.ofReal s.Λ ∂ν :=
        lintegral_mono_ae (hR.mono fun y hy => h.sup_shift y hy x)
    _ = ENNReal.ofReal s.Λ := by simp

private theorem tileLaw_gauss_prob (P : ℕ) : IsProbabilityMeasure (tileGauss P) := by
  unfold tileGauss
  infer_instance

private theorem tileLaw_dens_sum_le (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (x : TileField (b * q)) :
    ENNReal.ofReal s.p * t.Fc ν x + ENNReal.ofReal s.p' * t.lateOut x ≤ 1 := by
  have h1 := h.small
  have h2 := h.dens_nonneg
  have h3 := h.p_pos.le
  have h4 := h.late_nonneg.1
  calc _ ≤ ENNReal.ofReal s.p * ENNReal.ofReal s.Λ + ENNReal.ofReal s.p' * ENNReal.ofReal s.Λ' := by
        gcongr
        · exact Fc_le h hν hR x
        · exact (h.sup_late x).2
    _ = ENNReal.ofReal (s.p * s.Λ + s.p' * s.Λ') := by
        rw [ENNReal.ofReal_add (mul_nonneg h3 h2.1) (mul_nonneg h4 h2.2), ENNReal.ofReal_mul h3,
          ENNReal.ofReal_mul h4]
    _ ≤ 1 := by
        rw [ENNReal.ofReal_le_one]
        linarith

private theorem tileLaw_late_le (h : t.IsTileLaw s) (x : TileField (b * q)) :
    ENNReal.ofReal s.p' * t.lateOut x ≤ 1 := by
  have h1 := h.small
  have h2 := h.dens_nonneg
  have h3 := h.p_pos.le
  have h4 := h.late_nonneg.1
  calc _ ≤ ENNReal.ofReal s.p' * ENNReal.ofReal s.Λ' := by
        gcongr
        exact (h.sup_late x).2
    _ = ENNReal.ofReal (s.p' * s.Λ') := by rw [ENNReal.ofReal_mul h4]
    _ ≤ 1 := by
        rw [ENNReal.ofReal_le_one]
        nlinarith [mul_nonneg h3 h2.1]

private theorem tileLaw_meas_Fc (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν) :
    Measurable (t.Fc ν) :=
  Measurable.lintegral_prod_left' (f := fun w : ℝ × TileField (b * q) => t.shiftDens w.1 w.2)
    h.meas_shift

private theorem tileLaw_meas_absent (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν) :
    Measurable (t.absent s ν) :=
  measurable_const.sub (((tileLaw_meas_Fc h hν).const_mul _).add (h.meas_late.2.const_mul _))

private theorem tileLaw_map_chg (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) :
    (t.present.prod ν).map (fun w => t.chg w.1.1 w.2 w.1.2) =
      (tileGauss (b * q)).withDensity (t.Fc ν) := by
  have := tileLaw_gauss_prob (b * q)
  have : IsProbabilityMeasure t.present := ⟨h.mass⟩
  have mF := tileLaw_meas_Fc h hν
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_map hφ h.meas_chg]
  refine (lintegral_prod_symm' (μ := t.present) (ν := ν) _ (hφ.comp h.meas_chg)).trans ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ mF hφ]
  have h1 : ∀ᵐ y ∂ν, ∫⁻ w, φ (t.chg w.1 y w.2) ∂t.present =
      ∫⁻ x, t.shiftDens y x * φ x ∂tileGauss (b * q) := hR.mono fun y hy => by
    have mg : Measurable fun w : t.Lab × TileField (b * q) => t.chg w.1 y w.2 :=
      h.meas_chg.comp (measurable_id.prodMk measurable_const)
    have ms : Measurable (t.shiftDens y) :=
      h.meas_shift.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_map hφ mg, h.shift_law y hy, lintegral_withDensity_eq_lintegral_mul _ ms hφ]
    rfl
  refine (lintegral_congr_ae h1).trans ?_
  rw [lintegral_lintegral_swap (h.meas_shift.mul (hφ.comp measurable_snd)).aemeasurable]
  refine lintegral_congr fun x => ?_
  have ms : Measurable fun y => t.shiftDens y x :=
    h.meas_shift.comp (measurable_id.prodMk measurable_const)
  exact lintegral_mul_const _ ms

private theorem tileLaw_late_mass (h : t.IsTileLaw s) :
    ∫⁻ x, ENNReal.ofReal s.p' * t.lateOut x ∂tileGauss (b * q) = ENNReal.ofReal s.p' := by
  rw [lintegral_const_mul _ h.meas_late.2, h.mass_late.2, mul_one]

/-- The law of one tile has mass one, for every central shift law on `[-R, R]`. -/
theorem law_isProbability (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) : IsProbabilityMeasure (t.law s ν) := by
  have := tileLaw_gauss_prob (b * q)
  have : IsProbabilityMeasure t.present := ⟨h.mass⟩
  have := h.prior
  have mF := tileLaw_meas_Fc h hν
  have hF : ∫⁻ x, t.Fc ν x ∂tileGauss (b * q) = 1 := by
    have h1 := congrArg (fun m : Measure (TileField (b * q)) => m Set.univ)
      (tileLaw_map_chg h hν hR)
    simp only [Measure.map_apply h.meas_chg MeasurableSet.univ, Set.preimage_univ, measure_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1.symm
  set g : TileField (b * q) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal s.p * t.Fc ν x + ENNReal.ofReal s.p' * t.lateOut x with hg
  have mg : Measurable g := (mF.const_mul _).add (h.meas_late.2.const_mul _)
  have hg1 : ∀ x, g x ≤ 1 := tileLaw_dens_sum_le h hν hR
  have hint : ∫⁻ x, g x ∂tileGauss (b * q) = ENNReal.ofReal s.p + ENNReal.ofReal s.p' := by
    rw [hg, lintegral_add_left (mF.const_mul _), lintegral_const_mul _ mF, hF, mul_one,
      tileLaw_late_mass h]
  have hle : ENNReal.ofReal s.p + ENNReal.ofReal s.p' ≤ 1 := by
    rw [← hint]
    exact (lintegral_mono hg1).trans (by simp)
  have habs : (tileGauss (b * q)).withDensity (t.absent s ν) Set.univ =
      1 - (ENNReal.ofReal s.p + ENNReal.ofReal s.p') := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change ∫⁻ x, (1 - g x) ∂tileGauss (b * q) = _
    rw [lintegral_sub mg (by rw [hint]; exact ne_top_of_le_ne_top ENNReal.one_ne_top hle)
      (ae_of_all _ hg1), hint, lintegral_one, measure_univ]
  refine ⟨?_⟩
  have hl : (tileGauss (b * q)).withDensity t.lateIn Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h.mass_late.1]
  have hP : t.present (Set.univ ×ˢ Set.univ) = 1 := by rw [Set.univ_prod_univ, h.mass]
  simp only [law, add_apply, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ,
    smul_apply, smul_eq_mul, one_mul, hP, hl, habs, mul_one]
  exact add_tsub_cancel_of_le hle

/-- The law of one tile with the second alternative alone has mass one. -/
theorem lateLaw_isProbability (h : t.IsTileLaw s) : IsProbabilityMeasure (t.lateLaw s) := by
  have := tileLaw_gauss_prob (b * q)
  have := h.prior
  have mg : Measurable fun x => ENNReal.ofReal s.p' * t.lateOut x := h.meas_late.2.const_mul _
  have hle : ENNReal.ofReal s.p' ≤ 1 := by
    rw [← tileLaw_late_mass h]
    exact (lintegral_mono (tileLaw_late_le h)).trans (by simp)
  have habs : (tileGauss (b * q)).withDensity (fun x => 1 - ENNReal.ofReal s.p' * t.lateOut x)
      Set.univ = 1 - ENNReal.ofReal s.p' := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_sub mg (by rw [tileLaw_late_mass h]; exact ENNReal.ofReal_ne_top)
      (ae_of_all _ (tileLaw_late_le h)), tileLaw_late_mass h, lintegral_one, measure_univ]
  have hl : (tileGauss (b * q)).withDensity t.lateIn Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h.mass_late.1]
  refine ⟨?_⟩
  simp only [lateLaw, add_apply, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ,
    smul_apply, smul_eq_mul, one_mul, hl, habs, mul_one]
  exact add_tsub_cancel_of_le hle

/-- The field of one tile has density at most `3/2` relative to the Gaussian law. -/
theorem law_field_le (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) :
    (t.law s ν).map (fun w => w.2.2) ≤ ENNReal.ofReal (3 / 2) • tileGauss (b * q) := by
  have := tileLaw_gauss_prob (b * q)
  have : IsProbabilityMeasure t.present := ⟨h.mass⟩
  have := h.prior
  refine Measure.le_iff.2 fun A hA => ?_
  have hm : Measurable fun w : t.Sample => w.2.2 := measurable_snd.comp measurable_snd
  have hset : (fun w : t.Sample => w.2.2) ⁻¹' A = Set.univ ×ˢ (Set.univ ×ˢ A) := by
    ext
    simp
  have h1 : t.present (Set.univ ×ˢ A) ≤ ENNReal.ofReal s.Λ * tileGauss (b * q) A := by
    rw [present, withDensity_apply _ (MeasurableSet.univ.prod hA)]
    refine (lintegral_mono h.sup_dens).trans ?_
    rw [setLIntegral_const, Measure.prod_prod, measure_univ, one_mul]
  have h2 : (tileGauss (b * q)).withDensity t.lateIn A ≤
      ENNReal.ofReal s.Λ' * tileGauss (b * q) A := by
    rw [withDensity_apply _ hA]
    refine (lintegral_mono fun x => (h.sup_late x).1).trans ?_
    rw [setLIntegral_const]
  have h3 : (tileGauss (b * q)).withDensity (t.absent s ν) A ≤ tileGauss (b * q) A := by
    rw [withDensity_apply _ hA]
    refine (lintegral_mono fun x => (tsub_le_self : t.absent s ν x ≤ 1)).trans ?_
    rw [setLIntegral_const, one_mul]
  have hc : ENNReal.ofReal s.p * ENNReal.ofReal s.Λ +
      ENNReal.ofReal s.p' * ENNReal.ofReal s.Λ' + 1 ≤ ENNReal.ofReal (3 / 2) := by
    have h4 := h.small
    have h5 := h.dens_nonneg
    have h6 := h.p_pos.le
    have h7 := h.late_nonneg.1
    rw [← ENNReal.ofReal_mul h6, ← ENNReal.ofReal_mul h7,
      ← ENNReal.ofReal_add (mul_nonneg h6 h5.1) (mul_nonneg h7 h5.2), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg h6 h5.1) (mul_nonneg h7 h5.2)) zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [Measure.map_apply hm hA, hset]
  simp only [law, add_apply, Measure.prod_prod, measure_univ, smul_apply, smul_eq_mul, one_mul]
  calc _ ≤ ENNReal.ofReal s.p * (ENNReal.ofReal s.Λ * tileGauss (b * q) A) +
        ENNReal.ofReal s.p' * (ENNReal.ofReal s.Λ' * tileGauss (b * q) A) +
        tileGauss (b * q) A := by gcongr
    _ = (ENNReal.ofReal s.p * ENNReal.ofReal s.Λ +
        ENNReal.ofReal s.p' * ENNReal.ofReal s.Λ' + 1) * tileGauss (b * q) A := by ring
    _ ≤ ENNReal.ofReal (3 / 2) * tileGauss (b * q) A := by gcongr

/-- Presence after one central change with a shift of law `ν`, together with absence, is the law
without the marked alternative (§44.2, §59.2, §64.2). When `p' = 0` it is the Gaussian law. -/
theorem recombine (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) :
    ENNReal.ofReal s.p • (t.present.prod ν).map (fun w => t.chg w.1.1 w.2 w.1.2) +
      (tileGauss (b * q)).withDensity (t.absent s ν) =
    (tileGauss (b * q)).withDensity fun x => 1 - ENNReal.ofReal s.p' * t.lateOut x := by
  have mF := tileLaw_meas_Fc h hν
  rw [tileLaw_map_chg h hν hR, ← withDensity_smul _ mF, ← withDensity_add_left (mF.const_smul _)]
  congr 1
  funext x
  have hle := tileLaw_dens_sum_le h hν hR x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Tile.absent]
  set u := ENNReal.ofReal s.p * t.Fc ν x
  set v := ENNReal.ofReal s.p' * t.lateOut x
  have hv : v ≠ ⊤ := ((le_add_self).trans hle |>.trans_lt ENNReal.one_lt_top).ne
  rw [add_comm u v, tsub_add_eq_tsub_tsub, add_comm]
  exact tsub_add_cancel_of_le (ENNReal.le_sub_of_add_le_left hv (by rwa [add_comm]))

/-- The completed tile (§64.2): status `1` becomes status `0` and the field is moved by the central
map. -/
def complete (t : Tile b q) (w : t.Sample × ℝ) : Fin 3 × TileField (b * q) :=
  if w.1.1 = 1 then (0, t.chg w.1.2.1 w.2 w.1.2.2) else (w.1.1, w.1.2.2)

/-- After the completion of the marked alternative with a shift of the law `ν` that defines `F_c`,
the status and the field have exactly the law with the second alternative alone (§64.2). -/
theorem complete_law (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) :
    ((t.law s ν).prod ν).map t.complete = (t.lateLaw s).map fun w => (w.1, w.2.2) := by
  have := tileLaw_gauss_prob (b * q)
  have : IsProbabilityMeasure t.present := ⟨h.mass⟩
  have := h.prior
  have hg : Measurable fun w : t.Sample => (w.1, w.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hc : Measurable t.complete := by
    refine Measurable.ite ?_ ?_ ?_
    · exact (measurable_fst.comp measurable_fst) (measurableSet_singleton (1 : Fin 3))
    · exact measurable_const.prodMk (h.meas_chg.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    · exact hg.comp measurable_fst
  -- The image of one branch whose status is kept.
  have keep : ∀ (a : Fin 3), a ≠ 1 → ∀ (m : Measure (t.Lab × TileField (b * q))) [SFinite m],
      (((Measure.dirac a).prod m).prod ν).map t.complete =
        ((Measure.dirac a).prod m).map fun w => (w.1, w.2.2) := fun a ha m _ => by
    have hcomp : t.complete ∘ Prod.map (Prod.mk a) id =
        ((fun w : t.Sample => (w.1, w.2.2)) ∘ Prod.mk a) ∘ Prod.fst := by
      funext z
      simp [complete, ha]
    rw [Measure.dirac_prod]
    conv_lhs => rw [← Measure.map_id (μ := ν)]
    rw [Measure.map_prod_map _ _ measurable_prodMk_left measurable_id,
      Measure.map_map hc (measurable_prodMk_left.prodMap measurable_id), hcomp,
      ← Measure.map_map (hg.comp measurable_prodMk_left) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, ← Measure.map_map hg measurable_prodMk_left]
  -- The image of the marked branch.
  have move : ∀ (m : Measure (t.Lab × TileField (b * q))) [SFinite m],
      (((Measure.dirac (1 : Fin 3)).prod m).prod ν).map t.complete =
        ((m.prod ν).map fun w => t.chg w.1.1 w.2 w.1.2).map (Prod.mk 0) := fun m _ => by
    have hcomp : t.complete ∘ Prod.map (Prod.mk (1 : Fin 3)) id =
        Prod.mk 0 ∘ fun w => t.chg w.1.1 w.2 w.1.2 := by
      funext z
      simp [complete]
    rw [Measure.dirac_prod]
    conv_lhs => rw [← Measure.map_id (μ := ν)]
    rw [Measure.map_prod_map _ _ measurable_prodMk_left measurable_id,
      Measure.map_map hc (measurable_prodMk_left.prodMap measurable_id), hcomp,
      ← Measure.map_map measurable_prodMk_left h.meas_chg]
  -- Forgetting the labels of a branch with labels drawn from the prior.
  have forget : ∀ (a : Fin 3) (m : Measure (TileField (b * q))) [SFinite m],
      ((Measure.dirac a).prod (t.prior.prod m)).map (fun w => (w.1, w.2.2)) =
        m.map (Prod.mk a) := fun a m _ => by
    have hcomp : (fun w : t.Sample => (w.1, w.2.2)) ∘ Prod.mk a = Prod.mk a ∘ Prod.snd := rfl
    rw [Measure.dirac_prod, Measure.map_map hg measurable_prodMk_left, hcomp,
      ← Measure.map_map measurable_prodMk_left measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
  have hmarked : (((Measure.dirac (1 : Fin 3)).prod (ENNReal.ofReal s.p • t.present)).prod ν).map
      t.complete = (ENNReal.ofReal s.p •
        (t.present.prod ν).map fun w => t.chg w.1.1 w.2 w.1.2).map (Prod.mk 0) := by
    rw [move, Measure.prod_smul_left, Measure.map_smul _ h.meas_chg.aemeasurable]
  unfold law lateLaw
  rw [Measure.add_prod, Measure.add_prod, Measure.map_add _ _ hc, Measure.map_add _ _ hc,
    Measure.map_add _ _ hg, hmarked, keep 2 (by decide), keep 0 (by decide), forget, forget,
    add_right_comm, ← Measure.map_add _ _ measurable_prodMk_left, recombine h hν hR, add_comm]

/-- Restriction of a density that depends on the labels and on the field on `S` only: the field off
`S` is Gaussian and independent. -/
private theorem tileLaw_strip_density {L : Type*} [MeasurableSpace L] {P : ℕ}
    (S : Set (Fin P × Fin P)) [Fintype ↥Sᶜ] (μ : Measure L)
    [IsProbabilityMeasure μ] (D : L × TileField P → ℝ≥0∞) (hD : Measurable D)
    (hcore : ∀ ℓ x x', (∀ i ∈ S, x i = x' i) → D (ℓ, x) = D (ℓ, x')) :
    ((μ.prod (tileGauss P)).withDensity D).map
        (fun w => ((w.1, fun i : S => w.2 i), fun i : ↥Sᶜ => w.2 i)) =
      (((μ.prod (tileGauss P)).withDensity D).map fun w => (w.1, fun i : S => w.2 i)).prod
        (Measure.pi fun _ : ↥Sᶜ => gaussianReal 0 1) := by
  classical
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin P × Fin P => ℝ) (fun i => i ∈ S)
    with he
  have := tileLaw_gauss_prob P
  set γS := Measure.pi fun _ : ↥S => gaussianReal 0 1 with hγS
  set γO := Measure.pi fun _ : ↥Sᶜ => gaussianReal 0 1 with hγO
  have hmp : MeasurePreserving e (tileGauss P) (γS.prod γO) := by
    have h1 := measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin P × Fin P => gaussianReal 0 1) (fun i => i ∈ S)
    unfold tileGauss
    rw [hγS, hγO]
    convert h1 using 3
  set Φ := fun w : L × TileField P => ((w.1, fun i : S => w.2 i), fun i : ↥Sᶜ => w.2 i) with hΦ
  have hΦmp : MeasurePreserving Φ (μ.prod (tileGauss P)) ((μ.prod γS).prod γO) :=
    ((measurePreserving_prodAssoc μ γS γO).symm _).comp ((MeasurePreserving.id μ).prod hmp)
  set D' := fun z : L × (S → ℝ) => D (z.1, e.symm (z.2, 0)) with hD'
  have mD' : Measurable D' := hD.comp (measurable_fst.prodMk
    (e.symm.measurable.comp (measurable_snd.prodMk measurable_const)))
  have hDD' : D = fun w => D' (Φ w).1 := by
    funext w
    refine hcore w.1 _ _ fun i hi => ?_
    simp [he, hΦ, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi]
  have hmap : ((μ.prod (tileGauss P)).withDensity D).map Φ =
      ((μ.prod γS).withDensity D').prod γO := by
    rw [prod_withDensity_left mD']
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    have mF : Measurable fun z : (L × (S → ℝ)) × (↥Sᶜ → ℝ) => D' z.1 := mD'.comp measurable_fst
    have mφ : Measurable fun w => φ (Φ w) := hφ.comp hΦmp.measurable
    rw [lintegral_map hφ hΦmp.measurable, lintegral_withDensity_eq_lintegral_mul _ hD mφ,
      lintegral_withDensity_eq_lintegral_mul _ mF hφ, ← hΦmp.lintegral_comp (mF.mul hφ)]
    conv_lhs => rw [hDD']
    rfl
  have hfst : (((μ.prod (tileGauss P)).withDensity D).map fun w => (w.1, fun i : S => w.2 i)) =
      (μ.prod γS).withDensity D' := by
    have hcomp : (fun w : L × TileField P => (w.1, fun i : S => w.2 i)) = Prod.fst ∘ Φ := rfl
    rw [hcomp, ← Measure.map_map measurable_fst hΦmp.measurable, hmap, Measure.map_fst_prod,
      measure_univ, one_smul]
  rw [hmap, hfst]

open Classical in
/-- Off the core the field is Gaussian and independent of the status, the labels and the core. -/
theorem law_strip (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) :
    (t.law s ν).map (fun w => ((w.1, w.2.1, fun i : tileSquare b q s.rc => w.2.2 i),
        fun i : ↥(tileSquare b q s.rc)ᶜ => w.2.2 i)) =
      ((t.law s ν).map fun w => (w.1, w.2.1, fun i : tileSquare b q s.rc => w.2.2 i)).prod
        (Measure.pi fun _ => gaussianReal 0 1) := by
  have := tileLaw_gauss_prob (b * q)
  have : IsProbabilityMeasure t.present := ⟨h.mass⟩
  have := h.prior
  set S := tileSquare b q s.rc with hS
  set ψ := fun w : t.Lab × TileField (b * q) => (w.1, fun i : S => w.2 i) with hψ
  set Φ := fun w : t.Lab × TileField (b * q) => (ψ w, fun i : ↥Sᶜ => w.2 i) with hΦ
  have mψ : Measurable ψ := measurable_fst.prodMk
    (Measurable.of_eval fun i : S => (measurable_pi_apply i.val).comp measurable_snd)
  have mΦ : Measurable Φ := mψ.prodMk
    (Measurable.of_eval fun i : ↥Sᶜ => (measurable_pi_apply i.val).comp measurable_snd)
  -- A branch with a density that depends on the labels and the core only factorizes.
  have branch : ∀ D : t.Lab × TileField (b * q) → ℝ≥0∞, Measurable D →
      (∀ ℓ x x', (∀ i ∈ S, x i = x' i) → D (ℓ, x) = D (ℓ, x')) →
      ((t.prior.prod (tileGauss (b * q))).withDensity D).map Φ =
        (((t.prior.prod (tileGauss (b * q))).withDensity D).map ψ).prod
          (Measure.pi fun _ : ↥Sᶜ => gaussianReal 0 1) := fun D hD hcore =>
    tileLaw_strip_density S t.prior D hD hcore
  have scale : ∀ (c : ℝ≥0∞) (m : Measure (t.Lab × TileField (b * q))) [SFinite m],
      m.map Φ = (m.map ψ).prod (Measure.pi fun _ : ↥Sᶜ => gaussianReal 0 1) →
      (c • m).map Φ = ((c • m).map ψ).prod (Measure.pi fun _ : ↥Sᶜ => gaussianReal 0 1) :=
    fun c m _ hm => by
      rw [Measure.map_smul _ mΦ.aemeasurable, Measure.map_smul _ mψ.aemeasurable,
        Measure.prod_smul_left, hm]
  have status : ∀ (a : Fin 3) (m : Measure (t.Lab × TileField (b * q))) [SFinite m],
      m.map Φ = (m.map ψ).prod (Measure.pi fun _ : ↥Sᶜ => gaussianReal 0 1) →
      ((Measure.dirac a).prod m).map
          (fun w => ((w.1, w.2.1, fun i : S => w.2.2 i), fun i : ↥Sᶜ => w.2.2 i)) =
        (((Measure.dirac a).prod m).map fun w => (w.1, w.2.1, fun i : S => w.2.2 i)).prod
          (Measure.pi fun _ : ↥Sᶜ => gaussianReal 0 1) := fun a m _ hm => by
    have mΦ' : Measurable fun w : t.Sample =>
        ((w.1, w.2.1, fun i : S => w.2.2 i), fun i : ↥Sᶜ => w.2.2 i) :=
      (measurable_fst.prodMk (mψ.comp measurable_snd)).prodMk
        ((measurable_snd.comp mΦ).comp measurable_snd)
    have mψ' : Measurable fun w : t.Sample => (w.1, w.2.1, fun i : S => w.2.2 i) :=
      measurable_fst.prodMk (mψ.comp measurable_snd)
    have h1 : (fun w : t.Sample =>
          ((w.1, w.2.1, fun i : S => w.2.2 i), fun i : ↥Sᶜ => w.2.2 i)) ∘ Prod.mk a =
        Prod.map (Prod.mk a) id ∘ Φ := rfl
    have h2 : (fun w : t.Sample => (w.1, w.2.1, fun i : S => w.2.2 i)) ∘ Prod.mk a =
        Prod.mk a ∘ ψ := rfl
    rw [Measure.dirac_prod, Measure.map_map mΦ' measurable_prodMk_left,
      Measure.map_map mψ' measurable_prodMk_left, h1, h2,
      ← Measure.map_map (measurable_prodMk_left.prodMap measurable_id) mΦ, hm,
      ← Measure.map_prod_map _ _ measurable_prodMk_left measurable_id, Measure.map_id,
      Measure.map_map measurable_prodMk_left mψ]
  have hpres : t.present.map Φ = (t.present.map ψ).prod
      (Measure.pi fun _ : ↥Sᶜ => gaussianReal 0 1) :=
    branch t.dens h.meas_dens h.core_dens
  have side : ∀ f : TileField (b * q) → ℝ≥0∞, Measurable f →
      (∀ x x', (∀ i ∈ S, x i = x' i) → f x = f x') →
      (t.prior.prod ((tileGauss (b * q)).withDensity f)).map Φ =
        ((t.prior.prod ((tileGauss (b * q)).withDensity f)).map ψ).prod
          (Measure.pi fun _ : ↥Sᶜ => gaussianReal 0 1) := fun f hf hcore => by
    rw [prod_withDensity_right hf]
    exact branch _ (hf.comp measurable_snd) fun _ x x' hx => hcore x x' hx
  have hlate := side t.lateIn h.meas_late.1 fun x x' hx => (h.core_late x x' hx).1
  have habsent := side (t.absent s ν) (tileLaw_meas_absent h hν) fun x x' hx => by
    have hF : t.Fc ν x = t.Fc ν x' :=
      lintegral_congr_ae (hR.mono fun y hy => h.core_shift y hy x x' hx)
    simp only [Tile.absent, hF, (h.core_late x x' hx).2]
  have h1 := status 1 _ (scale (ENNReal.ofReal s.p) _ hpres)
  have h2 := status 2 _ (scale (ENNReal.ofReal s.p') _ hlate)
  have h0 := status 0 _ habsent
  have mΦ' : Measurable fun w : t.Sample =>
      ((w.1, w.2.1, fun i : S => w.2.2 i), fun i : ↥Sᶜ => w.2.2 i) :=
    (measurable_fst.prodMk (mψ.comp measurable_snd)).prodMk
      ((measurable_snd.comp mΦ).comp measurable_snd)
  have mψ' : Measurable fun w : t.Sample => (w.1, w.2.1, fun i : S => w.2.2 i) :=
    measurable_fst.prodMk (mψ.comp measurable_snd)
  unfold law
  rw [Measure.map_add _ _ mΦ', Measure.map_add _ _ mΦ', Measure.map_add _ _ mψ',
    Measure.map_add _ _ mψ', Measure.add_prod, Measure.add_prod, h1, h2, h0]

end Tile

end TileLaw

end AndersonEdge
