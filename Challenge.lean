module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-!
# The localization scale of the planar Gaussian Anderson model throughout the bulk

Statements of Theorem 1 and of the two corollaries of §2 of F. Yang and J. Yin, *The localization
scale of the planar Gaussian Anderson model throughout the bulk*, hexagon:2612.01988, with the
definitions they use. This file imports Mathlib and nothing else; the proofs are in the library
`Anderson2D`, and `Solution.lean` connects each statement to the theorem of the library that
proves it.

The model is `H = Δ + M^{-1/2} V` with independent real standard Gaussian site potentials `V`,
where `Δ` is the sum over the four neighbours, on the periodic square of side `l` and on `ℤ²`.
The three statements are the closed propositions `BulkTheorem`, `FixedIntervalTarget` and
`RegularScaleTarget`. They concern large `M` (weak disorder) and energies in compact subsets of
`(-4, 4)`, and they have no hypotheses other than their parameters. The propositions
`FractionalTarget`, `TorusCountTarget`, `TorusVariationTarget` and `PlaneTarget` are parts of
Theorem 1 and are not separate entries.

Equation numbers are those of the paper. The Lean statements follow its corrected text: in (2.8)
the three estimates on periodic squares are stated for `l ≥ e^{BM}`. `docs/PAPER-VS-LEAN.md` lists
every difference from the printed statements.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Anderson2D
/-- The closed energy buffer in Theorem 1. -/
def bulk (κ : ℝ) : Set ℝ := Set.Icc (-4 + κ) (4 - κ)

/-- The regularized van Hove factor. -/
def height (M v : ℝ) : ℝ := 1 + max (Real.log (1 / (|v| + M⁻¹))) 0

/-- K_v uses the tested energy. -/
def scale (M v : ℝ) : ℝ := M / height M v

/-- Window centered at E with both endpoints included. -/
def energyWindow (M a E : ℝ) : Set ℝ :=
  Set.Icc (E - a / scale M E) (E + a / scale M E)

/-- The one-orbital torus. Its side is l. -/
abbrev Site (l : ℕ) := ZMod l × ZMod l
variable {l : ℕ} [NeZero l]
/-- The minimum wrap-around distance on a cyclic factor. -/
def cyclicDist (x y : ZMod l) : ℕ := min (x - y).val (y - x).val

/-- Max distance used for the radius and decay conclusions. -/
def torusDist (x y : Site l) : ℕ :=
  max (cyclicDist x.1 y.1) (cyclicDist x.2 y.2)

/-- Count the four steps with multiplicities, including on sides one and two. -/
def hopping (l : ℕ) [NeZero l] : Matrix (Site l) (Site l) ℂ :=
  Matrix.of fun x y =>
    (if y = x + (1, 0) then 1 else 0) + (if y = x - (1, 0) then 1 else 0) +
    (if y = x + (0, 1) then 1 else 0) + (if y = x - (0, 1) then 1 else 0)

/-- Independent real standard Gaussian coordinates. -/
def noiseLaw (l : ℕ) [NeZero l] : Measure (Site l → ℝ) :=
  Measure.pi fun _ : Site l => gaussianReal 0 1

/-- For M > 1 the physical variance is 1/M. -/
def hamiltonian (M : ℝ) (ω : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  hopping l + Matrix.diagonal fun x => ((ω x / Real.sqrt M : ℝ) : ℂ)

/-- Shift by a deterministic real energy. -/
def pencil (M v : ℝ) (ω : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  hamiltonian M ω - (v : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)

/-- Integrand of the fractional moment. -/
def greenHalf (M v : ℝ) (x y : Site l) (ω : Site l → ℝ) : ℝ :=
  Real.sqrt ‖(pencil M v ω)⁻¹ y x‖

/-- Invertibility and integrability must be proved, since inverse and integral
are totalized. The exceptional set may depend on fixed v. -/
def greenBound (M v c C C₀ : ℝ) (x y : Site l) : Prop :=
  (∀ᵐ ω ∂noiseLaw l, IsUnit (pencil M v ω).det) ∧
  Integrable (greenHalf M v x y) (noiseLaw l) ∧
  (∫ ω, greenHalf M v x y ω ∂noiseLaw l) ≤
    C * Real.sqrt (Real.sqrt M) *
      Real.exp (-c * (torusDist x y : ℝ) / Real.exp (C₀ * scale M v))

/-- The center is chosen after the state. Equality at half mass counts. -/
def halfMassWithin (ψ : Site l → ℂ) (r : ℝ) : Prop :=
  ∃ z : Site l, (1 : ℝ) / 2 ≤
    ∑ y : Site l, if (torusDist y z : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0

/-- Full orthonormal eigenbasis with simple spectrum. The columns are the
eigenvectors. No choice of phase or ordering is imposed. -/
def simpleFrame (M : ℝ) (ω : Site l → ℝ) (v : Site l → ℝ)
    (U : Matrix (Site l) (Site l) ℂ) : Prop :=
  Function.Injective v ∧ U.conjTranspose * U = 1 ∧
  hamiltonian M ω * U = U * Matrix.diagonal (fun j => (v j : ℂ))
open Classical in
/-- Finite counts viewed as reals for integration. -/
def tally (p : Site l → Prop) : ℝ :=
  ((Finset.univ.filter p).card : ℝ)

/-- All, small and large counts in a single window. -/
structure Counts where
  /-- The number of states in the window. -/
  total : ℝ
  /-- The number of states in the window passing the small-radius test. -/
  small : ℝ
  /-- The number of states in the window failing the large-radius test. -/
  large : ℝ

/-- Thresholds use each eigenvalue, including when the window crosses zero. -/
def frameCounts (M a E cLow cHigh : ℝ) (v : Site l → ℝ)
    (U : Matrix (Site l) (Site l) ℂ) : Counts where
  total := tally fun j => v j ∈ energyWindow M a E
  small := tally fun j => v j ∈ energyWindow M a E ∧
    halfMassWithin (fun x => U x j) (Real.exp (cLow * scale M (v j)))
  large := tally fun j => v j ∈ energyWindow M a E ∧
    ¬halfMassWithin (fun x => U x j) (Real.exp (cHigh * scale M (v j)))

/-- Require agreement with every simple frame and existence of at least
one such frame almost surely. This avoids measurable phase choices. -/
def realizesCounts (M a E cLow cHigh : ℝ) (N : (Site l → ℝ) → Counts) : Prop :=
  ∀ᵐ ω ∂noiseLaw l,
    (∃ v U, simpleFrame M ω v U) ∧
    ∀ v U, simpleFrame M ω v U → N ω = frameCounts M a E cLow cHigh v U

/-- Both normalizations use counts. The total has positive mean in countBound. -/
def tailBound (n bad : (Site l → ℝ) → ℝ) (q : ℝ) : Prop :=
  Integrable bad (noiseLaw l) ∧
  Integrable (fun ω => bad ω / max (n ω) 1) (noiseLaw l) ∧
  (∫ ω, bad ω ∂noiseLaw l) / (∫ ω, n ω ∂noiseLaw l) ≤ q ∧
  (∫ ω, bad ω / max (n ω) 1 ∂noiseLaw l) ≤ q

/-- Finite [bulk:counts] at a single side and center. -/
def countBound (l : ℕ) [NeZero l] (M a E cLow cHigh c C : ℝ) : Prop :=
  ∃ N : (Site l → ℝ) → Counts,
    realizesCounts M a E cLow cHigh N ∧
    Integrable (fun ω => (N ω).total) (noiseLaw l) ∧
    (let density := (∫ ω, (N ω).total ∂noiseLaw l) / (l : ℝ) ^ 2
     c * height M E ^ 2 / M ≤ density ∧ density ≤ C * height M E ^ 2 / M) ∧
    tailBound (fun ω => (N ω).total) (fun ω => (N ω).small)
      (C * Real.exp (-c * scale M E)) ∧
    tailBound (fun ω => (N ω).total) (fun ω => (N ω).large)
      (C * Real.exp (-Real.exp (c * scale M E)))

/-- The spectral coefficient of one column, with the (y,x) orientation. -/
def atomEntry (U : Matrix (Site l) (Site l) ℂ) (x y j : Site l) : ℂ :=
  U y j * star (U x j)
open Classical in
/-- Total variation on J for a simple frame. Distinct eigenvalues are essential. -/
def frameVariation (J : Set ℝ) (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (x y : Site l) : ℝ :=
  ∑ j : Site l, if v j ∈ J then ‖atomEntry U x y j‖ else 0
open Classical in
/-- Range of the absolute time-dependent kernel for a simple frame. -/
def frameOrbit (J : Set ℝ) (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (x y : Site l) : Set ℝ :=
  Set.range fun t : ℝ =>
    ‖∑ j : Site l, if v j ∈ J then
      Complex.exp (-Complex.I * (t : ℂ) * (v j : ℂ)) * atomEntry U x y j else 0‖

/-- The finite spectral expansion of (2.7). The scalar witnesses must coincide
with the statistics of every simple frame. The time supremum is inside the mean. -/
def variationBound (M c C C₀ : ℝ) (J : Set ℝ) (x y : Site l) : Prop :=
  ∃ D V : (Site l → ℝ) → ℝ, Integrable D (noiseLaw l) ∧ Integrable V (noiseLaw l) ∧
    (∀ᵐ ω ∂noiseLaw l,
      (∃ v U, simpleFrame M ω v U) ∧
      ∀ v U, simpleFrame M ω v U →
        BddAbove (frameOrbit J v U x y) ∧
        D ω = sSup (frameOrbit J v U x y) ∧ V ω = frameVariation J v U x y) ∧
    (∫ ω, D ω ∂noiseLaw l) ≤ (∫ ω, V ω ∂noiseLaw l) ∧
    (∫ ω, V ω ∂noiseLaw l) ≤ C * Real.sqrt M *
      ∫ v in J, Real.exp (-c * (torusDist x y : ℝ) / Real.exp (C₀ * scale M v))

/-- The all-torus fractional moment clause of Theorem 1, via Proposition 23. -/
def FractionalTarget : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 4 →
    ∃ c C C₀ M₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < C₀ ∧ 1 < M₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ v ∈ bulk κ,
        ∀ (l : ℕ) [NeZero l] (x y : Site l), greenBound M v c C C₀ x y

/-- All finite-torus count clauses of Theorem 1. -/
def TorusCountTarget : Prop :=
  ∀ κ a B : ℝ, 0 < κ → κ < 4 → 0 < a → 0 < B →
    ∃ cLow cHigh c C M₀ : ℝ, 0 < cLow ∧ cLow < cHigh ∧ 0 < c ∧ 0 < C ∧ 1 < M₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ E ∈ bulk κ, ∀ (l : ℕ) [NeZero l],
        Real.exp (B * scale M E) ≤ (l : ℝ) → countBound l M a E cLow cHigh c C

/-- The total variation and dynamics clause for every torus and Borel restriction. -/
def TorusVariationTarget : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 4 →
    ∃ c C C₀ M₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < C₀ ∧ 1 < M₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ (l : ℕ) [NeZero l] (x y : Site l),
        ∀ J : Set ℝ, MeasurableSet J → J ⊆ bulk κ → variationBound M c C C₀ J x y
open scoped ENNReal
/-- The plane `ℤ²` of (2.1) [eq:model]. -/
abbrev Plane := ℤ × ℤ

/-- Max distance on the plane, as in §2 [sec:intro]. -/
def planeDist (x y : Plane) : ℕ := max (x.1 - y.1).natAbs (x.2 - y.2).natAbs

/-- Independent standard Gaussian coordinates on the plane, (2.1) [eq:model]. -/
def planeLaw : Measure (Plane → ℝ) :=
  Measure.infinitePi fun _ : Plane => gaussianReal 0 1

/-- The operator of (2.1) [eq:model] applied pointwise; potential `ω x / √M`. -/
def planeApply (M : ℝ) (ω : Plane → ℝ) (ψ : Plane → ℂ) (x : Plane) : ℂ :=
  ψ (x + (1, 0)) + ψ (x - (1, 0)) + ψ (x + (0, 1)) + ψ (x - (0, 1)) +
    ((ω x / Real.sqrt M : ℝ) : ℂ) * ψ x

/-- A nonzero square-summable eigenvector of the plane operator at energy `e`. -/
def IsPlaneEigen (M : ℝ) (ω : Plane → ℝ) (e : ℝ) (ψ : Plane → ℂ) : Prop :=
  Memℓp ψ 2 ∧ ψ ≠ 0 ∧ ∀ x, planeApply M ω ψ x = (e : ℂ) * ψ x

/-- Unit `ℓ²` norm. -/
def IsUnitVec (ψ : Plane → ℂ) : Prop := Memℓp ψ 2 ∧ ∑' y, ‖ψ y‖ ^ 2 = 1

/-- The column `g = (H - z)⁻¹ δ_x`: the square-summable solution of `(H - z) g = δ_x`. -/
def IsResolventColumn (M : ℝ) (ω : Plane → ℝ) (z : ℂ) (x : Plane) (g : Plane → ℂ) : Prop :=
  Memℓp g 2 ∧ ∀ y, planeApply M ω g y - z * g y = if y = x then 1 else 0

/-- `μ y x` is the spectral measure `⟨δ_y, 1_·(H) δ_x⟩` of §2 [sec:intro]: its Stieltjes
transform is the resolvent entry at every nonreal `z`. -/
def IsSpectralKernel (M : ℝ) (ω : Plane → ℝ) (μ : Plane → Plane → ComplexMeasure ℝ) :
    Prop :=
  ∀ x : Plane, ∀ z : ℂ, z.im ≠ 0 → IsResolventColumn M ω z x fun y =>
    (μ y x).integral (fun v : ℝ => ((v : ℂ) - z)⁻¹) (ContinuousLinearMap.mul ℝ ℂ)

/-- Modulus of `⟨δ_y, e^{-itH} 1_J(H) δ_x⟩`, written as `∫_J e^{-itv} dμ_yx(v)`. -/
def evolutionEntry (μ : Plane → Plane → ComplexMeasure ℝ) (J : Set ℝ) (x y : Plane)
    (t : ℝ) : ℝ≥0∞ :=
  ‖((μ y x).restrict J).integral (fun v : ℝ => Complex.exp (-Complex.I * t * v))
    (ContinuousLinearMap.mul ℝ ℂ)‖ₑ

/-- (2.7) [bulk:variation] on the plane at one pair of sites and one Borel set. -/
def planeVariationBound (M c C C₀ : ℝ) (μ : (Plane → ℝ) → Plane → Plane → ComplexMeasure ℝ)
    (J : Set ℝ) (x y : Plane) : Prop :=
  AEMeasurable (fun ω => ⨆ t : ℝ, evolutionEntry (μ ω) J x y t) planeLaw ∧
  AEMeasurable (fun ω => (μ ω y x).variation J) planeLaw ∧
  (∫⁻ ω, ⨆ t : ℝ, evolutionEntry (μ ω) J x y t ∂planeLaw) ≤
    ∫⁻ ω, (μ ω y x).variation J ∂planeLaw ∧
  (∫⁻ ω, (μ ω y x).variation J ∂planeLaw) ≤ ENNReal.ofReal (C * Real.sqrt M *
    ∫ v in J, Real.exp (-c * (planeDist x y : ℝ) / Real.exp (C₀ * scale M v)))

/-- Pure point spectrum in `I`: every diagonal spectral measure is the sum of its atoms
on `I`. -/
def PurePointOn (I : Set ℝ) (μ : Plane → Plane → ComplexMeasure ℝ) : Prop :=
  ∀ x, (μ x x).variation I = ∑' e : I, (μ x x).variation {(e : ℝ)}

/-- Simple eigenvalues in `I`. -/
def SimpleOn (M : ℝ) (ω : Plane → ℝ) (I : Set ℝ) : Prop :=
  ∀ e ∈ I, ∀ ψ φ, IsPlaneEigen M ω e ψ → IsPlaneEigen M ω e φ → ∃ s : ℂ, φ = s • ψ

/-- Exponential decay of every eigenvector with eigenvalue in `I`. -/
def DecayOn (M : ℝ) (ω : Plane → ℝ) (I : Set ℝ) : Prop :=
  ∀ e ∈ I, ∀ ψ, IsPlaneEigen M ω e ψ →
    ∃ D α : ℝ, 0 < D ∧ 0 < α ∧ ∀ y, ‖ψ y‖ ≤ D * Real.exp (-α * (planeDist 0 y : ℝ))

/-- Closed half-mass test of (2.2) [eq:radius] on the plane at a real cutoff. -/
def planeHalfMassWithin (ψ : Plane → ℂ) (r : ℝ) : Prop :=
  ∃ z : Plane, (1 : ℝ) / 2 ≤ ∑' y, if (planeDist y z : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0

/-- The lexicographically first maximiser of `|ψ|` is the origin, as in §2 [sec:intro]. -/
def AnchoredAtOrigin (ψ : Plane → ℂ) : Prop :=
  (∀ y, ‖ψ y‖ ≤ ‖ψ 0‖) ∧ ∀ y, ‖ψ y‖ = ‖ψ 0‖ → toLex (0 : Plane) ≤ toLex y

/-- Number of eigenvalues in `W` with a unit eigenvector anchored at the origin that
passes `test`. -/
def anchoredCount (M : ℝ) (W : Set ℝ) (test : ℝ → (Plane → ℂ) → Prop) (ω : Plane → ℝ) :
    ℝ≥0∞ :=
  ((({e | e ∈ W ∧ ∃ ψ, IsPlaneEigen M ω e ψ ∧ IsUnitVec ψ ∧ AnchoredAtOrigin ψ ∧ test e ψ}
    : Set ℝ).encard : ℕ∞) : ℝ≥0∞)

/-- (2.5) [bulk:counts] on the plane at one center `E`. -/
def planeCountBound (M a E cLow cHigh c C : ℝ) : Prop :=
  let W := energyWindow M a E
  let n := anchoredCount M W fun _ _ => True
  let ns := anchoredCount M W fun e ψ => planeHalfMassWithin ψ (Real.exp (cLow * scale M e))
  let nl := anchoredCount M W fun e ψ => ¬planeHalfMassWithin ψ (Real.exp (cHigh * scale M e))
  AEMeasurable n planeLaw ∧ AEMeasurable ns planeLaw ∧ AEMeasurable nl planeLaw ∧
  ENNReal.ofReal (c * height M E ^ 2 / M) ≤ ∫⁻ ω, n ω ∂planeLaw ∧
  (∫⁻ ω, n ω ∂planeLaw) ≤ ENNReal.ofReal (C * height M E ^ 2 / M) ∧
  (∫⁻ ω, ns ω ∂planeLaw) ≤ ENNReal.ofReal (C * Real.exp (-c * scale M E)) *
    ∫⁻ ω, n ω ∂planeLaw ∧
  (∫⁻ ω, nl ω ∂planeLaw) ≤ ENNReal.ofReal (C * Real.exp (-Real.exp (c * scale M E))) *
    ∫⁻ ω, n ω ∂planeLaw

/-- All plane assertions of Theorem 1 [thm:bulk] at one disorder `M` and one set of
constants. -/
def planeClauses (κ a cLow cHigh c C C₀ M : ℝ) : Prop :=
  ∃ μ : (Plane → ℝ) → Plane → Plane → ComplexMeasure ℝ,
    (∀ᵐ ω ∂planeLaw, IsSpectralKernel M ω (μ ω)) ∧
    (∀ x y : Plane, ∀ J : Set ℝ, MeasurableSet J → J ⊆ bulk κ →
      planeVariationBound M c C C₀ μ J x y) ∧
    (∀ᵐ ω ∂planeLaw,
      PurePointOn (bulk κ) (μ ω) ∧ SimpleOn M ω (bulk κ) ∧ DecayOn M ω (bulk κ)) ∧
    ∀ E ∈ bulk κ, planeCountBound M a E cLow cHigh c C

/-- Number of eigenpairs of a frame with eigenvalue in `W` whose column passes `test`. -/
def frameTally (W : Set ℝ) (test : ℝ → (Site l → ℂ) → Prop) (v : Site l → ℝ)
    (U : Matrix (Site l) (Site l) ℂ) : ℝ :=
  tally fun j => v j ∈ W ∧ test (v j) fun x => U x j

/-- Almost surely a simple frame exists and `n` equals `frameTally W test` for every
simple frame. -/
def realizesTally (M : ℝ) (W : Set ℝ) (test : ℝ → (Site l → ℂ) → Prop)
    (n : (Site l → ℝ) → ℝ) : Prop :=
  ∀ᵐ ω ∂noiseLaw l,
    (∃ v U, simpleFrame M ω v U) ∧ ∀ v U, simpleFrame M ω v U → n ω = frameTally W test v U

/-- On the torus of side `l`: the states with eigenvalue in `W` have density at least `c₀`,
and those that pass `test` have ratio of means and expected fraction at most `q`. -/
def torusSetBound (l : ℕ) [NeZero l] (M : ℝ) (W : Set ℝ) (test : ℝ → (Site l → ℂ) → Prop)
    (c₀ q : ℝ) : Prop :=
  ∃ n bad : (Site l → ℝ) → ℝ,
    realizesTally M W (fun _ _ => True) n ∧ realizesTally M W test bad ∧
    Integrable n (noiseLaw l) ∧ c₀ ≤ (∫ ω, n ω ∂noiseLaw l) / (l : ℝ) ^ 2 ∧
    tailBound n bad q

/-- On the plane: the anchored states with eigenvalue in `W` have finite density at least
`c₀`, and those that pass `test` have density at most `q` times the total. -/
def planeSetBound (M : ℝ) (W : Set ℝ) (test : ℝ → (Plane → ℂ) → Prop) (c₀ q : ℝ) : Prop :=
  AEMeasurable (anchoredCount M W fun _ _ => True) planeLaw ∧
  AEMeasurable (anchoredCount M W test) planeLaw ∧
  ENNReal.ofReal c₀ ≤ ∫⁻ ω, anchoredCount M W (fun _ _ => True) ω ∂planeLaw ∧
  (∫⁻ ω, anchoredCount M W (fun _ _ => True) ω ∂planeLaw) < ∞ ∧
  (∫⁻ ω, anchoredCount M W test ω ∂planeLaw) ≤
    ENNReal.ofReal q * ∫⁻ ω, anchoredCount M W (fun _ _ => True) ω ∂planeLaw

/-- The plane part of Theorem 1 [thm:bulk]. -/
def PlaneTarget : Prop :=
  ∀ κ a : ℝ, 0 < κ → κ < 4 → 0 < a →
    ∃ cLow cHigh c C C₀ M₀ : ℝ, 0 < cLow ∧ cLow < cHigh ∧ 0 < c ∧ 0 < C ∧ 0 < C₀ ∧
      1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → planeClauses κ a cLow cHigh c C C₀ M

/-- Theorem 1 [thm:bulk] in full: torus and plane, one set of constants. -/
def BulkTheorem : Prop :=
  ∀ κ a B : ℝ, 0 < κ → κ < 4 → 0 < a → 0 < B →
    ∃ cLow cHigh c C C₀ M₀ : ℝ, 0 < cLow ∧ cLow < cHigh ∧ 0 < c ∧ 0 < C ∧ 0 < C₀ ∧
      1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
        (∀ E ∈ bulk κ, ∀ (l : ℕ) [NeZero l],
          Real.exp (B * scale M E) ≤ (l : ℝ) → countBound l M a E cLow cHigh c C) ∧
        (∀ v ∈ bulk κ, ∀ (l : ℕ) [NeZero l] (x y : Site l), greenBound M v c C C₀ x y) ∧
        (∀ (l : ℕ) [NeZero l] (x y : Site l), ∀ J : Set ℝ, MeasurableSet J →
          J ⊆ bulk κ → variationBound M c C C₀ J x y) ∧
        planeClauses κ a cLow cHigh c C C₀ M

/-- Fixed intervals crossing zero, §2 [sec:intro]: for a closed `J = [α, β] ⊆ I_κ` of
positive length and the state-dependent tests of (2.4) [bulk:tests], the two exceptional
densities are at most `C_J e^{-c K_0}` and `C_J exp(-e^{c K_0})` times the total density,
which is at least `c_J`; on the plane, and on tori with `l ≥ e^{BM}` for the ratio of
means and the expected fraction. -/
def FixedIntervalTarget : Prop :=
  ∀ κ B : ℝ, 0 < κ → κ < 4 → 0 < B →
    ∃ cLow cHigh c : ℝ, 0 < cLow ∧ cLow < cHigh ∧ 0 < c ∧
      ∀ α β : ℝ, -4 + κ ≤ α → α < β → β ≤ 4 - κ →
        ∃ cJ CJ MJ : ℝ, 0 < cJ ∧ 0 < CJ ∧ 1 < MJ ∧ ∀ M : ℝ, MJ ≤ M →
          (planeSetBound M (Set.Icc α β)
              (fun e ψ => planeHalfMassWithin ψ (Real.exp (cLow * scale M e)))
              cJ (CJ * Real.exp (-c * scale M 0)) ∧
            planeSetBound M (Set.Icc α β)
              (fun e ψ => ¬planeHalfMassWithin ψ (Real.exp (cHigh * scale M e)))
              cJ (CJ * Real.exp (-Real.exp (c * scale M 0)))) ∧
          ∀ (l : ℕ) [NeZero l], Real.exp (B * M) ≤ (l : ℝ) →
            torusSetBound l M (Set.Icc α β)
                (fun e ψ => halfMassWithin ψ (Real.exp (cLow * scale M e)))
                cJ (CJ * Real.exp (-c * scale M 0)) ∧
              torusSetBound l M (Set.Icc α β)
                (fun e ψ => ¬halfMassWithin ψ (Real.exp (cHigh * scale M e)))
                cJ (CJ * Real.exp (-Real.exp (c * scale M 0)))

/-- The regular scale (2.8) [eq:joint]: on a closed `I = [α, β]` inside `(0, 4)` or
`(-4, 0)`, with `𝒥 = (e^{b_I M}, e^{C_I M}]`, the density is at least `c_I` and the states
with radius outside `𝒥` have density at most `C_I e^{-a_I M}` times the total; on the
plane, and, for each `B > 0`, on tori with `l ≥ e^{BM}`, where the expected fraction obeys
the same bound. -/
def RegularScaleTarget : Prop :=
  ∀ α β : ℝ, α < β → ((0 < α ∧ β < 4) ∨ (-4 < α ∧ β < 0)) →
    (∃ aI bI CI cI MI : ℝ, 0 < aI ∧ 0 < bI ∧ 0 < CI ∧ 0 < cI ∧ 1 < MI ∧
      ∀ M : ℝ, MI ≤ M →
        planeSetBound M (Set.Icc α β)
          (fun _ ψ => planeHalfMassWithin ψ (Real.exp (bI * M)) ∨
            ¬planeHalfMassWithin ψ (Real.exp (CI * M)))
          cI (CI * Real.exp (-aI * M))) ∧
    ∀ B : ℝ, 0 < B →
      ∃ aI bI CI cI MI : ℝ, 0 < aI ∧ 0 < bI ∧ 0 < CI ∧ 0 < cI ∧ 1 < MI ∧
        ∀ M : ℝ, MI ≤ M → ∀ (l : ℕ) [NeZero l], Real.exp (B * M) ≤ (l : ℝ) →
          torusSetBound l M (Set.Icc α β)
            (fun _ ψ => halfMassWithin ψ (Real.exp (bI * M)) ∨
              ¬halfMassWithin ψ (Real.exp (CI * M)))
            cI (CI * Real.exp (-aI * M))
end Anderson2D
end

/-! ## The statements -/

section
namespace Anderson2D

/-- Theorem 1: the localization scale throughout the bulk (`BulkTheorem`). -/
theorem thm1 : BulkTheorem := by
  sorry

/-- §2, fixed closed intervals, which may cross zero (`FixedIntervalTarget`). -/
theorem cor_fixed_interval : FixedIntervalTarget := by
  sorry

/-- §2, (2.8): the regular scale at nonzero energies (`RegularScaleTarget`). -/
theorem cor_regular_scale : RegularScaleTarget := by
  sorry

end Anderson2D
end
