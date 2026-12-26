module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

@[expose] public section

/-!
# The localization scale of the planar Gaussian Anderson model across the band edges

Statements of the main results of F. Yang and J. Yin, *The localization scale of the planar Gaussian
Anderson model across the band edges*, hexagon:2612.03368 (version 1): Theorems 1-3, Corollaries 4-5,
Theorems 6-8, Corollary 9, Theorems 31, 33 and 34, Corollary 35 and Proposition 37, with the
definitions they use. This file imports Mathlib and nothing else; the proofs are in the library
`AndersonEdge`, and `EdgeSolution.lean` connects each statement to the theorem of the library that
proves it.

The model is `H = A + λ V` with independent real standard Gaussian site potentials `V`, where `A` is
the sum over the four neighbours, on the periodic square of side `l` and on `ℤ²`. `lam` is the
disorder `λ > 0` and `M = λ⁻²`; the sign `sg = 1` or `-1` selects the upper or the lower edge. The
thirteen statements are the closed propositions `...Target`; Theorem 33 and Corollary 35 are one
proposition. They have no hypotheses other than their parameters.

Numbers and TeX labels are those of the paper. `docs/PAPER-VS-LEAN-EDGE.md` compares each statement
with the printed one.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace AndersonEdge
/-- The density scale `h_b(v) = 1 + log₊ (1 / (|v| + M⁻¹))` of §2.5, used in
(2.14) [eq:fullscale]. -/
def height (M v : ℝ) : ℝ := 1 + max (Real.log (1 / (|v| + M⁻¹))) 0

/-- The torus `(ℤ/lℤ)²` of side `l`, §2 [sec:results]. -/
abbrev Site (l : ℕ) := ZMod l × ZMod l
section Torus
variable {l : ℕ} [NeZero l]
/-- The least periodic distance on `ℤ/lℤ`, §2 [sec:results]. -/
def cyclicDist (x y : ZMod l) : ℕ := min (x - y).val (y - x).val

/-- The max distance `d_∞` on the torus, as in (2.3) [eq:radius]. -/
def torusDist (x y : Site l) : ℕ :=
  max (cyclicDist x.1 y.1) (cyclicDist x.2 y.2)

/-- The nearest-neighbour adjacency matrix on the torus, (2.2) [eq:model]. The four steps are
counted with multiplicity, also on sides one and two. -/
def hopping (l : ℕ) [NeZero l] : Matrix (Site l) (Site l) ℂ :=
  Matrix.of fun x y =>
    (if y = x + (1, 0) then 1 else 0) + (if y = x - (1, 0) then 1 else 0) +
    (if y = x + (0, 1) then 1 else 0) + (if y = x - (0, 1) then 1 else 0)

/-- The law of independent standard Gaussian variables `V_x` on the torus, (2.2) [eq:model]. -/
def noiseLaw (l : ℕ) [NeZero l] : Measure (Site l → ℝ) :=
  Measure.pi fun _ : Site l => gaussianReal 0 1

/-- The operator `H` of (2.2) [eq:model] on the torus, with potential `ω x / √M`. -/
def hamiltonian (M : ℝ) (ω : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  hopping l + Matrix.diagonal fun x => ((ω x / Real.sqrt M : ℝ) : ℂ)

/-- The matrix `H - v` at a real energy `v`, with `H` of (2.2) [eq:model]. -/
def pencil (M v : ℝ) (ω : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  hamiltonian M ω - (v : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)

/-- The integrand `|(H - v)⁻¹(y, x)|^{1/2}` of the fractional moment in Theorem 8 [main:decay]. -/
def greenHalf (M v : ℝ) (x y : Site l) (ω : Site l → ℝ) : ℝ :=
  Real.sqrt ‖(pencil M v ω)⁻¹ y x‖

/-- The half-mass test of (2.3) [eq:radius] on the torus at a real cutoff `r`: some closed ball of
radius `r` in the max distance carries at least half of the mass. -/
def halfMassWithin (ψ : Site l → ℂ) (r : ℝ) : Prop :=
  ∃ z : Site l, (1 : ℝ) / 2 ≤
    ∑ y : Site l, if (torusDist y z : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0

/-- The columns of `U` are an orthonormal eigenbasis of the torus operator with distinct eigenvalues
`v`. The phases and the order are free; (2.4) [eq:intensity]. -/
def simpleFrame (M : ℝ) (ω : Site l → ℝ) (v : Site l → ℝ)
    (U : Matrix (Site l) (Site l) ℂ) : Prop :=
  Function.Injective v ∧ U.conjTranspose * U = 1 ∧
  hamiltonian M ω * U = U * Matrix.diagonal (fun j => (v j : ℂ))

/-- The coefficient `ψ_j(y) conj(ψ_j(x))` of the spectral measure `μ_yx` of (2.18) [main:variation]
at the `j`-th column of a frame. -/
def atomEntry (U : Matrix (Site l) (Site l) ℂ) (x y j : Site l) : ℂ :=
  U y j * star (U x j)
end Torus
/-- The plane `ℤ²` of (2.2) [eq:model]. -/
abbrev Plane := ℤ × ℤ

/-- The max distance `d_∞` on the plane, as in (2.3) [eq:radius]. -/
def planeDist (x y : Plane) : ℕ := max (x.1 - y.1).natAbs (x.2 - y.2).natAbs

/-- The law of independent standard Gaussian variables on the plane, (2.2) [eq:model]. -/
def planeLaw : Measure (Plane → ℝ) :=
  Measure.infinitePi fun _ : Plane => gaussianReal 0 1

/-- The operator `H` of (2.2) [eq:model] on the plane, applied pointwise; the potential is
`ω x / √M`. -/
def planeApply (M : ℝ) (ω : Plane → ℝ) (ψ : Plane → ℂ) (x : Plane) : ℂ :=
  ψ (x + (1, 0)) + ψ (x - (1, 0)) + ψ (x + (0, 1)) + ψ (x - (0, 1)) +
    ((ω x / Real.sqrt M : ℝ) : ℂ) * ψ x

/-- A nonzero square-summable eigenvector of the plane operator (2.2) [eq:model] at energy `e`. -/
def IsPlaneEigen (M : ℝ) (ω : Plane → ℝ) (e : ℝ) (ψ : Plane → ℂ) : Prop :=
  Memℓp ψ 2 ∧ ψ ≠ 0 ∧ ∀ x, planeApply M ω ψ x = (e : ℂ) * ψ x

/-- Unit `ℓ²` norm on the plane, as in (2.3) [eq:radius]. -/
def IsUnitVec (ψ : Plane → ℂ) : Prop := Memℓp ψ 2 ∧ ∑' y, ‖ψ y‖ ^ 2 = 1

/-- The column `g = (H - z)⁻¹ δ_x`, the square-summable solution of `(H - z) g = δ_x`, for `H` of
(2.2) [eq:model]. -/
def IsResolventColumn (M : ℝ) (ω : Plane → ℝ) (z : ℂ) (x : Plane) (g : Plane → ℂ) : Prop :=
  Memℓp g 2 ∧ ∀ y, planeApply M ω g y - z * g y = if y = x then 1 else 0

/-- `μ y x` is the spectral measure `⟨δ_y, 1_·(H) δ_x⟩` of (2.18) [main:variation]: its Stieltjes
transform is the resolvent entry at every nonreal `z`. -/
def IsSpectralKernel (M : ℝ) (ω : Plane → ℝ) (μ : Plane → Plane → ComplexMeasure ℝ) :
    Prop :=
  ∀ x : Plane, ∀ z : ℂ, z.im ≠ 0 → IsResolventColumn M ω z x fun y =>
    (μ y x).integral (fun v : ℝ => ((v : ℂ) - z)⁻¹) (ContinuousLinearMap.mul ℝ ℂ)

/-- The modulus of `⟨δ_y, e^{-itH} 1_J(H) δ_x⟩` in (2.18) [main:variation], written as
`∫_J e^{-itv} dμ_yx(v)`. -/
def evolutionEntry (μ : Plane → Plane → ComplexMeasure ℝ) (J : Set ℝ) (x y : Plane)
    (t : ℝ) : ℝ≥0∞ :=
  ‖((μ y x).restrict J).integral (fun v : ℝ => Complex.exp (-Complex.I * t * v))
    (ContinuousLinearMap.mul ℝ ℂ)‖ₑ

/-- Pure point spectrum in `I`, as in Theorem 1 [th:scales]: every diagonal spectral measure is the
sum of its atoms on `I`. -/
def PurePointOn (I : Set ℝ) (μ : Plane → Plane → ComplexMeasure ℝ) : Prop :=
  ∀ x, (μ x x).variation I = ∑' e : I, (μ x x).variation {(e : ℝ)}

/-- Simple eigenvalues in `I`, as in Theorem 1 [th:scales]. -/
def SimpleOn (M : ℝ) (ω : Plane → ℝ) (I : Set ℝ) : Prop :=
  ∀ e ∈ I, ∀ ψ φ, IsPlaneEigen M ω e ψ → IsPlaneEigen M ω e φ → ∃ s : ℂ, φ = s • ψ

/-- Exponential decay of every eigenvector with eigenvalue in `I`, as in Theorem 1 [th:scales]. -/
def DecayOn (M : ℝ) (ω : Plane → ℝ) (I : Set ℝ) : Prop :=
  ∀ e ∈ I, ∀ ψ, IsPlaneEigen M ω e ψ →
    ∃ D α : ℝ, 0 < D ∧ 0 < α ∧ ∀ y, ‖ψ y‖ ≤ D * Real.exp (-α * (planeDist 0 y : ℝ))

/-- The half-mass test of (2.3) [eq:radius] on the plane at a real cutoff `r`. -/
def planeHalfMassWithin (ψ : Plane → ℂ) (r : ℝ) : Prop :=
  ∃ z : Plane, (1 : ℝ) / 2 ≤ ∑' y, if (planeDist y z : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0

/-- `M = λ⁻²`, §2 [sec:results]. -/
def invDisorder (lam : ℝ) : ℝ := (lam ^ 2)⁻¹

/-- `c_λ = log M / (4π)`, (2.1) [eq:shift]. -/
def edgeShift (lam : ℝ) : ℝ := 1 / (4 * Real.pi) * Real.log (invDisorder lam)

/-- `B_λ = 4 + λ² c_λ`, (2.1) [eq:shift]. -/
def shiftedEdge (lam : ℝ) : ℝ := 4 + lam ^ 2 * edgeShift lam

/-- `u_E = M (B_λ - |E|)`, (2.1) [eq:shift]. -/
def scaledEnergy (lam E : ℝ) : ℝ := invDisorder lam * (shiftedEdge lam - |E|)

/-- The energy `±(B_λ - λ² v)` on the branch of sign `sg`, §2 [sec:intro]. -/
def branchEnergy (sg lam v : ℝ) : ℝ := sg * (shiftedEdge lam - lam ^ 2 * v)

/-- The physical set `J_±(I)` of a scaled set `I`, §2 [sec:intro]. -/
def branchSet (sg lam : ℝ) (I : Set ℝ) : Set ℝ := branchEnergy sg lam '' I

/-- The two signs of the energy, §2 [sec:intro]. -/
def IsEdgeSign (sg : ℝ) : Prop := sg = 1 ∨ sg = -1

/-- `K_E = M (4 - |E|) + log M`, the inward scale of Corollary 4 [th:edge]. -/
def edgeScale (M E : ℝ) : ℝ := M * (4 - |E|) + Real.log M

/-- `u_E = M (4 - |E|) + log M / (4π)`, the scaled energy written in `M`, introduced before
Corollary 4 [th:edge]. -/
def edgeU (M E : ℝ) : ℝ := M * (4 - |E|) + Real.log M / (4 * Real.pi)

/-- The scale `𝓛(E) = K_E / h_b(E)`, (2.14) [eq:fullscale]. -/
def bandScale (M E : ℝ) : ℝ := edgeScale M E / height M E

/-- The window `I(E)`, (2.14) [eq:fullscale]. -/
def bandWindow (M E : ℝ) : Set ℝ :=
  Set.Icc (E - height M E / M) (E + height M E / M) ∩ Set.Icc (-4) 4

/-- `ψ` is a unit eigenvector of the torus operator at energy `e`, as in (2.4) [eq:intensity]. -/
def TorusState {l : ℕ} [NeZero l] (M : ℝ) (ω : Site l → ℝ) (e : ℝ) (ψ : Site l → ℂ) : Prop :=
  (hamiltonian M ω).mulVec ψ = (e : ℂ) • ψ ∧ ∑ y, ‖ψ y‖ ^ 2 = 1

/-- `ψ` is a unit eigenvector of the plane operator at energy `e`, as in (2.4) [eq:intensity]. -/
def PlaneState (M : ℝ) (ω : Plane → ℝ) (e : ℝ) (ψ : Plane → ℂ) : Prop :=
  IsPlaneEigen M ω e ψ ∧ IsUnitVec ψ

/-- The radius `r(ψ)` on a torus, (2.3) [eq:radius]: the least natural number that passes the
half-mass test. -/
def torusRadius {l : ℕ} [NeZero l] (ψ : Site l → ℂ) : ℕ := sInf {m : ℕ | halfMassWithin ψ m}

/-- The radius `r(ψ)` on the plane, (2.3) [eq:radius]: the least natural number that passes the
half-mass test. -/
def planeRadius (ψ : Plane → ℂ) : ℕ := sInf {m : ℕ | planeHalfMassWithin ψ m}

/-- The sum over the eigenvalues in `J` of a phase-invariant weight `g` of the unit eigenvector, on
a torus, as in (2.4) [eq:intensity]. At each eigenvalue it takes the supremum over the unit
eigenvectors, which is the value at the eigenvector when the eigenvalue is simple. -/
def torusSum {l : ℕ} [NeZero l] (M : ℝ) (J : Set ℝ) (g : ℝ → (Site l → ℂ) → ℝ≥0∞)
    (ω : Site l → ℝ) : ℝ≥0∞ :=
  ∑' e : ℝ, ⨆ (ψ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M ω e ψ), g e ψ

/-- The sum over the eigenvalues in `J` of a phase-invariant weight `g` of the unit eigenvector, on
the plane, as in (2.4) [eq:intensity]. At each eigenvalue it takes the supremum over the unit
eigenvectors, which is the value at the eigenvector when the eigenvalue is simple. -/
def planeSum (M : ℝ) (J : Set ℝ) (g : ℝ → (Plane → ℂ) → ℝ≥0∞) (ω : Plane → ℝ) : ℝ≥0∞ :=
  ∑' e : ℝ, ⨆ (ψ : Plane → ℂ) (_ : e ∈ J ∧ PlaneState M ω e ψ), g e ψ

/-- The spectral kernel `μ_yx` of the plane operator, (2.18) [main:variation], chosen among the
kernels that satisfy `IsSpectralKernel`. -/
def planeKernel (M : ℝ) (ω : Plane → ℝ) : Plane → Plane → ComplexMeasure ℝ :=
  Classical.epsilon (IsSpectralKernel M ω)

/-- The two kinds of space in the main statements, §2 [sec:results]: the plane, or a torus. -/
inductive Space : Type
  /-- The plane `ℤ²`. -/
  | plane : Space
  /-- The torus of side `l > 0`. -/
  | torus (l : ℕ) (hl : 0 < l) : Space
namespace Space
/-- The side of the torus is at least `S`; no condition on the plane. This is the form of the side
conditions of Theorem 1 [th:scales]. -/
def SideGE : Space → ℝ → Prop
  | plane, _ => True
  | torus l _, S => S ≤ l

/-- The intensity of states with energy in `J`, weighted by a mark `m` of the energy and the radius:
per site on tori, by the mass at the origin on the plane, (2.4) [eq:intensity]. -/
def intensity : Space → ℝ → Set ℝ → (ℝ → ℕ → ℝ≥0∞) → ℝ≥0∞
  | plane, M, J, m =>
    ∫⁻ ω, planeSum M J (fun e ψ => ‖ψ 0‖ₑ ^ 2 * m e (planeRadius ψ)) ω ∂planeLaw
  | torus l hl, M, J, m =>
    haveI : NeZero l := ⟨hl.ne'⟩
    (∫⁻ ω, torusSum (l := l) M J (fun e ψ => m e (torusRadius ψ)) ω ∂noiseLaw l) / (l : ℝ≥0∞) ^ 2

/-- `∫_J w dν` for the measure `ν` of (2.4) [eq:intensity]. On the plane `ν` is the mean of the full
diagonal spectral measure at the origin. -/
def total : Space → ℝ → Set ℝ → (ℝ → ℝ≥0∞) → ℝ≥0∞
  | plane, M, J, w => ∫⁻ ω, ∫⁻ e in J, w e ∂(planeKernel M ω 0 0).variation ∂planeLaw
  | torus l hl, M, J, w => intensity (torus l hl) M J fun e _ => w e

/-- The integrands of `intensity` and `total`, (2.4) [eq:intensity], are a.e. measurable. -/
def Meas : Space → ℝ → Set ℝ → (ℝ → ℕ → ℝ≥0∞) → Prop
  | plane, M, J, m =>
    AEMeasurable (planeSum M J fun e ψ => ‖ψ 0‖ₑ ^ 2 * m e (planeRadius ψ)) planeLaw ∧
      AEMeasurable (fun ω => (planeKernel M ω 0 0).variation J) planeLaw
  | torus l hl, M, J, m =>
    haveI : NeZero l := ⟨hl.ne'⟩
    AEMeasurable (torusSum (l := l) M J fun e ψ => m e (torusRadius ψ)) (noiseLaw l) ∧
      AEMeasurable (torusSum (l := l) M J fun _ _ => 1) (noiseLaw l)
open Classical in
/-- The indicator of a condition `F` on the energy and the radius, as a mark in
(2.4) [eq:intensity]. -/
def ind (F : ℝ → ℕ → Prop) : ℝ → ℕ → ℝ≥0∞ := fun e r => if F e r then 1 else 0

/-- `ν_F(J) ≤ q ν(J)` with `0 < ν(J) < ∞`: the first ratio of (2.5) [eq:counts] is well defined and
at most `q`. -/
def IntensityTail (X : Space) (M : ℝ) (J : Set ℝ) (F : ℝ → ℕ → Prop) (q : ℝ) : Prop :=
  X.Meas M J (ind F) ∧ 0 < X.total M J (fun _ => 1) ∧ X.total M J (fun _ => 1) < ∞ ∧
    X.intensity M J (ind F) ≤ ENNReal.ofReal q * X.total M J fun _ => 1

/-- `P(n_J > 0) > 0` and `E[n_J(F) / n_J | n_J > 0] ≤ q`: the second ratio of (2.5) [eq:counts] is
well defined and at most `q`. On tori only; no condition on the plane. -/
def CondTail : Space → ℝ → Set ℝ → (ℝ → ℕ → Prop) → ℝ → Prop
  | plane, _, _, _, _ => True
  | torus l hl, M, J, F, q =>
    haveI : NeZero l := ⟨hl.ne'⟩
    let n := torusSum (l := l) M J fun _ _ => 1
    let bad := torusSum (l := l) M J fun e ψ => ind F e (torusRadius ψ)
    0 < noiseLaw l {ω | n ω ≠ 0} ∧
      ∫⁻ ω, bad ω / n ω ∂noiseLaw l ≤ ENNReal.ofReal q * noiseLaw l {ω | n ω ≠ 0}

/-- Both ratios of (2.5) [eq:counts] are at most `q`, each with its own window hypothesis: a Borel
set of positive measure for the first, an interval of positive length for the second. -/
def BothTail (X : Space) (M : ℝ) (J : Set ℝ) (F : ℝ → ℕ → Prop) (q : ℝ) : Prop :=
  (MeasurableSet J → 0 < volume J → X.IntensityTail M J F q) ∧
    (J.OrdConnected → 0 < volume J → X.CondTail M J F q)

/-- `ν_φ(J)` for a bounded real mark `φ` of the radius, §2.1 [sec:intro]: the intensity of the
positive part minus the intensity of the negative part. -/
def markedMean (X : Space) (M : ℝ) (J : Set ℝ) (φ : ℕ → ℝ) : ℝ :=
  (X.intensity M J fun _ r => ENNReal.ofReal (φ r)).toReal -
    (X.intensity M J fun _ r => ENNReal.ofReal (-φ r)).toReal

/-- The length `L` of Theorem 2 [th:law]: `λ⁻¹` on the plane and `min(λ⁻¹, lλ)` on a torus. -/
def sizeL : Space → ℝ → ℝ
  | plane, lam => lam⁻¹
  | torus l _, lam => min lam⁻¹ (l * lam)
end Space
/-- The conditional sample mean, given `n_J > 0`, of a bounded real mark `φ` of the radius on a
torus, (2.5) [eq:counts] and Theorem 2 [th:law]. -/
def condMean (l : ℕ) [NeZero l] (M : ℝ) (J : Set ℝ) (φ : ℕ → ℝ) : ℝ :=
  let n := torusSum (l := l) M J fun _ _ => 1
  ((∫⁻ ω, torusSum (l := l) M J (fun _ ψ => ENNReal.ofReal (φ (torusRadius ψ))) ω / n ω
      ∂noiseLaw l).toReal -
    (∫⁻ ω, torusSum (l := l) M J (fun _ ψ => ENNReal.ofReal (-φ (torusRadius ψ))) ω / n ω
      ∂noiseLaw l).toReal) / (noiseLaw l {ω | n ω ≠ 0}).toReal

/-- The alternating sign `(-1)^(y₁+y₂)` at the lower edge and `1` at the upper edge, as in
Theorem 6 [main:rare]. -/
def stagger (sg : ℝ) (y : Plane) : ℂ := if sg = -1 ∧ Odd (y.1 + y.2) then -1 else 1

/-- The lift of a torus function to one period of the plane centred at `a`, zero outside, with the
alternating sign removed at the lower edge, as in Theorems 6 [main:rare] and 7 [main:lattice]. -/
def torusLift {l : ℕ} [NeZero l] (sg : ℝ) (a : Site l) (ψ : Site l → ℂ) (y : Plane) : ℂ :=
  if (-(l : ℤ) < 2 * y.1 ∧ 2 * y.1 ≤ l) ∧ -(l : ℤ) < 2 * y.2 ∧ 2 * y.2 ≤ l then
    stagger sg y * ψ (a + ((y.1 : ZMod l), (y.2 : ZMod l))) else 0

/-- The translate of a plane function by `a`, with the alternating sign removed at the lower edge,
as in Theorems 6 [main:rare] and 7 [main:lattice]. -/
def planeLift (sg : ℝ) (a : Plane) (ψ : Plane → ℂ) (y : Plane) : ℂ := stagger sg y * ψ (a + y)
open Classical in
/-- The states none of whose translated lifts satisfies `P` have intensity at most `q ν(J)`, and the
integrand is a.e. measurable: the form of the profile clauses of Theorems 6 [main:rare] and
7 [main:lattice]. -/
def Space.FarBound (X : Space) (M : ℝ) (J : Set ℝ) (sg : ℝ) (P : (Plane → ℂ) → Prop) (q : ℝ) :
    Prop :=
  match X with
  | .plane =>
    let g : ℝ → (Plane → ℂ) → ℝ≥0∞ := fun _ ψ =>
      if ∃ a, P (planeLift sg a ψ) then 0 else ‖ψ 0‖ₑ ^ 2
    AEMeasurable (planeSum M J g) planeLaw ∧
      ∫⁻ ω, planeSum M J g ω ∂planeLaw ≤ ENNReal.ofReal q * Space.plane.total M J fun _ => 1
  | .torus l hl =>
    haveI : NeZero l := ⟨hl.ne'⟩
    let g : ℝ → (Site l → ℂ) → ℝ≥0∞ := fun _ ψ => if ∃ a, P (torusLift sg a ψ) then 0 else 1
    AEMeasurable (torusSum M J g) (noiseLaw l) ∧
      (∫⁻ ω, torusSum M J g ω ∂noiseLaw l) / (l : ℝ≥0∞) ^ 2 ≤
        ENNReal.ofReal q * (Space.torus l hl).total M J fun _ => 1

/-- The second derivative of `Q` at `x` in the direction `e`, for the equation of the ground state
in §2.2. -/
def dd (Q : ℝ × ℝ → ℝ) (e x : ℝ × ℝ) : ℝ := iteratedFDeriv ℝ 2 Q x ![e, e]

/-- `Q` is a positive radial decaying `C²` solution of `-ΔQ + Q = Q³` on `ℝ²`, §2.2. -/
def IsGroundState (Q : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 Q ∧ (∀ x, 0 < Q x) ∧
    (∀ x y : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 = y.1 ^ 2 + y.2 ^ 2 → Q x = Q y) ∧
    Tendsto Q (cocompact (ℝ × ℝ)) (𝓝 0) ∧
    ∀ x, -(dd Q (1, 0) x + dd Q (0, 1) x) + Q x = Q x ^ 3

/-- The normalized profile `q = Q / ‖Q‖₂`, §2.2. -/
def normProfile (Q : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := Q x / Real.sqrt (∫ y, Q y ^ 2)

/-- The half-mass radius `r_□` of `q` in the continuous max metric, §2.2; a closed ball of `ℝ × ℝ`
is a square. -/
def squareRadius (q : ℝ × ℝ → ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∃ z, 1 / 2 ≤ ∫ x in Metric.closedBall z t, q x ^ 2}

/-- The sharp constant `κ_GN` in `‖f‖₄⁴ ≤ κ ‖f‖₂² ‖∇f‖₂²` on `ℝ²`, §2.3, as the supremum of the
quotient over nonzero real smooth functions of compact support. -/
def gnConst : ℝ :=
  sSup {t : ℝ | ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
    HasCompactSupport f ∧ f ≠ 0 ∧
    t = (∫ x, f x ^ 4) /
      ((∫ x, f x ^ 2) * ∫ x, (fderiv ℝ f x (1, 0) ^ 2 + fderiv ℝ f x (0, 1) ^ 2))}

/-- The step interpolation of a lattice function on mesh `h`, of height `ψ(x)/h` on the cell at
`h x`, Theorem 6 [main:rare]. -/
def stepFun (h : ℝ) (g : Plane → ℂ) (x : ℝ × ℝ) : ℂ := g (⌊x.1 / h⌋, ⌊x.2 / h⌋) / h

/-- The step interpolation of `g` on mesh `h` is within `L²` distance `ε` of a translate of `q`
times a constant phase, Theorem 6 [main:rare]. -/
def NearProfile (h ε : ℝ) (q : ℝ × ℝ → ℝ) (g : Plane → ℂ) : Prop :=
  ∃ (z : ℝ × ℝ) (θ : ℂ), ‖θ‖ = 1 ∧
    ∫⁻ x, ‖stepFun h g x - θ * (q (x - z) : ℂ)‖ₑ ^ 2 ≤ ENNReal.ofReal (ε ^ 2)

/-- The form `⟨f, (4 - A) f⟩` as the sum of the squared differences over bonds,
Theorem 7 [main:lattice]. -/
def latticeDirichlet (f : Plane → ℂ) : ℝ :=
  ∑' x, (‖f (x + (1, 0)) - f x‖ ^ 2 + ‖f (x + (0, 1)) - f x‖ ^ 2)

/-- The quotient `(δ + ⟨f, (4 - A) f⟩)² / (2 ∑ |f|⁴)` of Theorem 7 [main:lattice]. -/
def latticeAction (δ : ℝ) (f : Plane → ℂ) : ℝ :=
  (δ + latticeDirichlet f) ^ 2 / (2 * ∑' x, ‖f x‖ ^ 4)

/-- The rate `I₁(δ)`, the infimum of the quotient over unit vectors, Theorem 7 [main:lattice]. -/
def latticeRate (δ : ℝ) : ℝ := sInf (latticeAction δ '' {f | IsUnitVec f})

/-- `g` is within `ℓ²` distance `ε` of a minimizer of the quotient that defines `I₁(δ)`,
Theorem 7 [main:lattice]. -/
def NearMinimizer (δ ε : ℝ) (g : Plane → ℂ) : Prop :=
  ∃ f, IsUnitVec f ∧ latticeAction δ f = latticeRate δ ∧
    ∑' x, ‖g x - f x‖ₑ ^ 2 ≤ ENNReal.ofReal (ε ^ 2)

/-- The four unit steps of the lattice walk in §9 [density]. -/
def unitStep : Fin 4 → Plane := ![(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- A sample of the walk of §9 [density]: the number of jumps, their times as fractions of `T`, and
the steps. -/
abbrev WalkSample := ℕ × (ℕ → unitInterval) × (ℕ → Fin 4)

/-- The law of the walk of §9 [density] with rate one to each neighbour up to time `T`: a Poisson
number of jumps of mean `4T`, independent uniform times and independent uniform steps. -/
def walkLaw (T : ℝ≥0) : Measure WalkSample :=
  (poissonMeasure (4 * T)).prod ((Measure.infinitePi fun _ => (volume : Measure unitInterval)).prod
    (Measure.infinitePi fun _ => uniformOn (Set.univ : Set (Fin 4))))

/-- The position `X_s` at time `s` of the walk of §9 [density] started at `0`. -/
def walkPos (T : ℝ) (w : WalkSample) (s : ℝ) : Plane :=
  ∑ i ∈ Finset.range w.1, if T * (w.2.1 i : ℝ) ≤ s then unitStep (w.2.2 i) else 0

/-- The integral `Y_T = T⁻¹ |{0 < s < r < T : X_s = X_r}| - log T / (4π)` of §9 [density]. -/
def bridgeIntegral (T : ℝ) (w : WalkSample) : ℝ :=
  T⁻¹ * (volume {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < T ∧
    walkPos T w p.1 = walkPos T w p.2}).toReal - 1 / (4 * Real.pi) * Real.log T

/-- The law of the walk of §9 [density] conditioned to return to `0` at time `T`. -/
def bridgeLaw (T : ℝ≥0) : Measure WalkSample := (walkLaw T)[|{w | walkPos T w T = 0}]

/-- `Y` is the weak limit of the centred walk-bridge integral as `T → ∞`, Theorem 3 [th:density] and
§9 [density]. -/
def IsBridgeLimit (Y : ProbabilityMeasure ℝ) : Prop :=
  ∀ f : ℝ →ᵇ ℝ, Tendsto (fun T : ℝ≥0 => ∫ w, f (bridgeIntegral T w) ∂bridgeLaw T) atTop
    (𝓝 (∫ y, f y ∂(Y : Measure ℝ)))

/-- The law `Z` of Theorem 3 [th:density]: `E e^{-tZ} = e^{a t log t}` for `t > 0`, with
`a = 1/(4π)`. -/
def IsShiftLaw (Z : ProbabilityMeasure ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → Integrable (fun z => Real.exp (-t * z)) (Z : Measure ℝ) ∧
    ∫ z, Real.exp (-t * z) ∂(Z : Measure ℝ) = Real.exp (1 / (4 * Real.pi) * t * Real.log t)

/-- The function `ρ(v) = a P(Z - Y ≤ v)` of (2.10) [eq:D], with `Z` and `Y` independent and
`a = 1/(4π)`. -/
def IsEdgeDensity (ρ : ℝ → ℝ) : Prop :=
  ∃ Z Y : ProbabilityMeasure ℝ, IsShiftLaw Z ∧ IsBridgeLimit Y ∧
    ∀ v : ℝ, ρ v = 1 / (4 * Real.pi) *
      (((Z : Measure ℝ).prod (Y : Measure ℝ)) {p | p.1 - p.2 ≤ v}).toReal

/-- Almost surely the plane operator has pure point spectrum on `S` with simple eigenvalues and
exponentially decaying eigenvectors, as in Theorem 1 [th:scales]. -/
def PlaneLocalized (M : ℝ) (S : Set ℝ) : Prop :=
  ∀ᵐ ω ∂planeLaw, PurePointOn S (planeKernel M ω) ∧ SimpleOn M ω S ∧ DecayOn M ω S

/-- Theorem 1 [th:scales]: the inner bounds (2.6) [eq:B], the transition bound (2.7) [eq:A], the
outer bound (2.8) [eq:outside], and the spectral statement on the plane, at both edges. -/
def ScalesTarget : Prop :=
  ∃ d₀ u₀ c C B : ℝ, 0 < d₀ ∧ d₀ < 1 ∧ 1 < u₀ ∧ 0 < c ∧ c < C ∧ 0 < B ∧
    -- (i)
    (∃ lam₀ > (0 : ℝ), ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ sg, IsEdgeSign sg → ∀ u : ℝ, u₀ ≤ u →
      u ≤ edgeShift lam + invDisorder lam * d₀ →
      ∀ I ⊆ Set.Icc (u - 1) (u + 1) ∩ Set.Iic (edgeShift lam + invDisorder lam * d₀),
      ∀ X : Space,
        (X.SideGE (Real.exp (B * (1 + u)) / lam) →
          X.BothTail (invDisorder lam) (branchSet sg lam I)
            (fun _ r => lam * r < Real.exp (c * u)) (Real.exp (-c * u))) ∧
        X.BothTail (invDisorder lam) (branchSet sg lam I)
          (fun _ r => Real.exp (C * u) < lam * r) (Real.exp (-Real.exp (c * u)))) ∧
    -- (ii)
    (∀ U ε : ℝ, 0 < U → 0 < ε → ∃ b b' : ℝ, 0 < b ∧ b < b' ∧ ∃ lam₀ > (0 : ℝ), ∃ S : ℝ,
      ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ sg, IsEdgeSign sg → ∀ I ⊆ Set.Icc (-U) U,
      ∀ X : Space, X.SideGE (S / lam) →
        X.BothTail (invDisorder lam) (branchSet sg lam I)
          (fun _ r => ¬(b ≤ lam * r ∧ lam * r ≤ b')) ε) ∧
    -- (iii)
    ((∃ Q, IsGroundState Q) ∧ ∀ Q, IsGroundState Q → ∀ ε > (0 : ℝ),
      ∃ cε > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∃ s₀ S : ℝ, 0 < s₀ ∧ ∀ lam s : ℝ, 0 < lam → s₀ ≤ s → lam * Real.sqrt s ≤ h₀ →
      ∀ sg, IsEdgeSign sg → ∀ I, MeasurableSet I → 0 < volume I → (∀ v ∈ I, |v + s| ≤ δ * s) →
      ∀ X : Space, X.SideGE (S / (lam * Real.sqrt s)) →
        X.IntensityTail (invDisorder lam) (branchSet sg lam I)
          (fun _ r => ε < |lam * Real.sqrt s * r - squareRadius (normProfile Q)|)
          (Real.exp (-cε * s))) ∧
    -- spectral
    ∃ lam₀ > (0 : ℝ), ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      PlaneLocalized (invDisorder lam) {E | 4 - d₀ ≤ |E|}

/-- Theorem 2 [th:law]: the family `P_v` of limiting laws, the estimate (2.9) [eq:C] in intensity
and for the conditional sample mean, the limit at the outer end and the bound on the inner side. -/
def LawTarget : Prop :=
  ∃ (ρ : ℝ → ℝ) (P : ℝ → ProbabilityMeasure (Set.Ioi (0 : ℝ))), IsEdgeDensity ρ ∧ Continuous P ∧
    (∀ v : ℝ, ∀ V : Set (Set.Ioi (0 : ℝ)), IsOpen V → V.Nonempty →
      0 < (P v : Measure (Set.Ioi (0 : ℝ))) V) ∧
    (∃ b₀ η L₀ : ℝ, 0 < b₀ ∧ 0 < η ∧ 1 < L₀ ∧ ∀ lam : ℝ, 0 < lam → ∀ sg, IsEdgeSign sg →
      ∀ X : Space, L₀ ≤ X.sizeL lam → ∀ I, MeasurableSet I → 0 < volume I →
      I ⊆ Set.Icc (-(b₀ * Real.log (X.sizeL lam))) (b₀ * Real.log (X.sizeL lam)) →
      ∀ φ : ℝ → ℝ, (∀ x, |φ x| ≤ 1) → LipschitzWith 1 φ →
        X.Meas (invDisorder lam) (branchSet sg lam I) (fun _ r => ENNReal.ofReal (φ (lam * r))) ∧
        0 < X.total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) ∧
        |X.markedMean (invDisorder lam) (branchSet sg lam I) (fun r => φ (lam * r)) /
            (X.total (invDisorder lam) (branchSet sg lam I) fun _ => 1).toReal -
          (∫ v in I, ρ v * ∫ x, φ x ∂(P v : Measure (Set.Ioi (0 : ℝ)))) / ∫ v in I, ρ v| ≤
          X.sizeL lam ^ (-η)) ∧
    (∃ b₀ η L₀ : ℝ, 0 < b₀ ∧ 0 < η ∧ 1 < L₀ ∧ ∀ lam : ℝ, 0 < lam → ∀ sg, IsEdgeSign sg →
      ∀ (l : ℕ) [NeZero l], L₀ ≤ min lam⁻¹ (l * lam) → ∀ I : Set ℝ, I.OrdConnected →
      0 < volume I → volume I ≤ 2 →
      I ⊆ Set.Icc (-(b₀ * Real.log (min lam⁻¹ (l * lam)))) (b₀ * Real.log (min lam⁻¹ (l * lam))) →
      ∀ φ : ℝ → ℝ, (∀ x, |φ x| ≤ 1) → LipschitzWith 1 φ →
        |condMean l (invDisorder lam) (branchSet sg lam I) (fun r => φ (lam * r)) -
          (∫ v in I, ρ v * ∫ x, φ x ∂(P v : Measure (Set.Ioi (0 : ℝ)))) / ∫ v in I, ρ v| ≤
          (min lam⁻¹ (l * lam)) ^ (-η)) ∧
    ((∃ Q, IsGroundState Q) ∧ ∀ Q, IsGroundState Q → ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun s : ℝ => ∫ x, f (Real.sqrt s * x) ∂(P (-s) : Measure (Set.Ioi (0 : ℝ)))) atTop
        (𝓝 (f (squareRadius (normProfile Q))))) ∧
    ∃ c C v₀ : ℝ, 0 < c ∧ c < C ∧ ∀ v : ℝ, v₀ ≤ v →
      1 - Real.exp (-c * v) ≤ ((P v : Measure (Set.Ioi (0 : ℝ)))
        {x | Real.exp (c * v) ≤ x ∧ (x : ℝ) ≤ Real.exp (C * v)}).toReal

/-- Theorem 3 [th:density]: the vague limit on the plane, the density `ρ` of (2.10) [eq:D] with its
expansion, the physical density (2.11) [eq:E], and the rate `-2/κ_GN` at the outer end. -/
def DensityTarget : Prop :=
  ∃ ρ : ℝ → ℝ, IsEdgeDensity ρ ∧ StrictMono ρ ∧ AnalyticOnNhd ℝ ρ Set.univ ∧
    (∀ sg, IsEdgeSign sg → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      Tendsto (fun lam : ℝ => ENNReal.ofReal (invDisorder lam) *
        Space.plane.total (invDisorder lam) Set.univ
          fun E => ENNReal.ofReal (f (invDisorder lam * (shiftedEdge lam - sg * E))))
        (𝓝[>] 0) (𝓝 (∫⁻ v, ENNReal.ofReal (f v * ρ v)))) ∧
    (fun v => ρ v - (1 / (4 * Real.pi) - (1 / (4 * Real.pi)) ^ 2 / v)) =o[atTop] (fun v => v⁻¹) ∧
    (∃ b₀ η C L₀ : ℝ, 0 < b₀ ∧ 0 < η ∧ 0 < C ∧ 1 < L₀ ∧ ∀ lam : ℝ, 0 < lam → ∀ sg, IsEdgeSign sg →
      ∀ X : Space, L₀ ≤ X.sizeL lam →
      let S := Set.Icc (-(b₀ * Real.log (X.sizeL lam))) (b₀ * Real.log (X.sizeL lam))
      ∃ ρlam : ℝ → ℝ, ContinuousOn ρlam S ∧
        (∀ I ⊆ S, MeasurableSet I → X.total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) =
          ENNReal.ofReal (lam ^ 2) * ∫⁻ v in I, ENNReal.ofReal (ρlam v)) ∧
        ∀ v ∈ S, |ρlam v - ρ v| ≤ C * X.sizeL lam ^ (-η) * ρ v) ∧
    Tendsto (fun s : ℝ => s⁻¹ * Real.log (ρ (-s))) atTop (𝓝 (-2 / gnConst))

/-- Corollary 4 [th:edge]: the two tails (2.13) [eq:edge] on every interval (2.12) [eq:inward], and
the spectral statement on the inward edge region of the plane. -/
def EdgeTarget : Prop :=
  ∃ d₀ B cm Cp c₁ M₀ : ℝ, 0 < d₀ ∧ d₀ < 1 ∧ 0 < B ∧ 0 < cm ∧ cm < Cp ∧ 0 < c₁ ∧ 1 < M₀ ∧
    ∀ M : ℝ, M₀ ≤ M →
      (∀ E : ℝ, 0 ≤ 4 - |E| → 4 - |E| ≤ d₀ → ∀ J : Set ℝ, J.OrdConnected → 0 < volume J →
        J ⊆ Set.Icc (E - 1 / M) (E + 1 / M) ∩ {v | 0 ≤ 4 - |v| ∧ 4 - |v| ≤ d₀} →
        ∀ X : Space,
          (X.SideGE (Real.exp (B * edgeScale M E)) →
            X.BothTail M J (fun _ r => (r : ℝ) < Real.exp (cm * edgeScale M E))
              (Real.exp (-c₁ * edgeScale M E))) ∧
          (X.SideGE (min (Real.exp (B * edgeScale M E)) (5 * Real.sqrt M)) →
            X.BothTail M J (fun _ r => Real.exp (Cp * edgeScale M E) < r)
              (Real.exp (-Real.exp (c₁ * edgeScale M E))))) ∧
      ∀ᵐ ω ∂planeLaw, PurePointOn {v | 0 ≤ 4 - |v| ∧ 4 - |v| ≤ d₀} (planeKernel M ω) ∧
        SimpleOn M ω {v | 0 ≤ 4 - |v| ∧ 4 - |v| ≤ d₀}

/-- Corollary 5 [cor:band]: the two tails (2.15) [eq:band] at every energy of the closed free band,
and pure point spectrum on `[-4, 4]` on the plane. -/
def BandTarget : Prop :=
  ∃ b B c C M₀ : ℝ, 0 < b ∧ 0 < B ∧ 0 < c ∧ c < C ∧ 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
    (∀ E ∈ Set.Icc (-4 : ℝ) 4, ∀ X : Space, X.SideGE (Real.exp (B * bandScale M E)) →
      X.BothTail M (bandWindow M E) (fun _ r => (r : ℝ) < Real.exp (c * bandScale M E))
        (C * Real.exp (-b * bandScale M E)) ∧
      X.BothTail M (bandWindow M E) (fun _ r => Real.exp (C * bandScale M E) < r)
        (C * Real.exp (-Real.exp (b * bandScale M E)))) ∧
    ∀ᵐ ω ∂planeLaw, PurePointOn (Set.Icc (-4) 4) (planeKernel M ω)

/-- Theorem 6 [main:rare]: the rate (2.16) [main:rate], the radius (2.17) [main:rad] and the profile
of the states, for all Borel sets in a fixed neighbourhood of `d / h² = 1`. -/
def RareTarget : Prop :=
  (∃ Q, IsGroundState Q) ∧ ∀ Q, IsGroundState Q → ∀ ε > (0 : ℝ),
    ∃ cε > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∃ s₀ S : ℝ, 0 < s₀ ∧ ∀ lam s : ℝ, 0 < lam → s₀ ≤ s → lam * Real.sqrt s ≤ h₀ →
    ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J → 0 < volume J →
    (∀ E ∈ J, |sg * E - (shiftedEdge lam + lam ^ 2 * s)| ≤ δ * (lam ^ 2 * s)) →
    ∀ X : Space, X.SideGE (S / (lam * Real.sqrt s)) →
      ENNReal.ofReal (Real.exp (-(2 / gnConst + ε) * s)) * volume J ≤
        X.total (invDisorder lam) J (fun _ => 1) ∧
      X.total (invDisorder lam) J (fun _ => 1) ≤
        ENNReal.ofReal (Real.exp (-(2 / gnConst - ε) * s)) * volume J ∧
      X.IntensityTail (invDisorder lam) J
        (fun _ r => ε < |lam * Real.sqrt s * r - squareRadius (normProfile Q)|)
        (Real.exp (-cε * s)) ∧
      X.FarBound (invDisorder lam) J sg (NearProfile (lam * Real.sqrt s) ε (normProfile Q))
        (Real.exp (-cε * s))

/-- Theorem 7 [main:lattice]: the rate `I₁(δ)`, the profile and the bounded radius at a fixed
exterior energy; the radius zero, in the quantitative form of (7.2) [high:rad], and the density at
large energies. -/
def LatticeTarget : Prop :=
  (∀ δ > (0 : ℝ), (∀ ε > (0 : ℝ), ∃ cε > (0 : ℝ), ∃ δ' > (0 : ℝ), ∃ lam₀ > (0 : ℝ),
      ∃ S : ℝ, ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J → 0 < volume J →
      (∀ E ∈ J, |sg * E - (4 + δ)| ≤ δ') → ∀ X : Space, X.SideGE S →
        ENNReal.ofReal (Real.exp (-(latticeRate δ + ε) / lam ^ 2)) * volume J ≤
          X.total (invDisorder lam) J (fun _ => 1) ∧
        X.total (invDisorder lam) J (fun _ => 1) ≤
          ENNReal.ofReal (Real.exp (-(latticeRate δ - ε) / lam ^ 2)) * volume J ∧
        X.FarBound (invDisorder lam) J sg (NearMinimizer δ ε) (Real.exp (-cε / lam ^ 2))) ∧
    ∃ R c δ' lam₀ S : ℝ, 0 < c ∧ 0 < δ' ∧ 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J → 0 < volume J →
      (∀ E ∈ J, |sg * E - (4 + δ)| ≤ δ') → ∀ X : Space, X.SideGE S →
        X.IntensityTail (invDisorder lam) J (fun _ r => R < r) (Real.exp (-c / lam ^ 2))) ∧
  (∃ v₀ lam₀ c : ℝ, 0 < v₀ ∧ 0 < lam₀ ∧ 0 < c ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ V : ℝ, v₀ ≤ V → ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J → 0 < volume J →
    (∀ E ∈ J, V ≤ sg * E) → ∀ X : Space, X.SideGE 500 →
      X.IntensityTail (invDisorder lam) J (fun _ r => 0 < r)
        (Real.exp (-c * V ^ 2 / lam ^ 2))) ∧
  ∃ lam₀ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ v₀ : ℝ, ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ sg, IsEdgeSign sg →
    ∀ J : Set ℝ, MeasurableSet J → (∀ E ∈ J, v₀ ≤ sg * E) → ∀ X : Space, X.SideGE 500 →
      ∫⁻ E in J, ENNReal.ofReal (Real.exp (-(1 + ε) * E ^ 2 / (2 * lam ^ 2))) ≤
        X.total (invDisorder lam) J (fun _ => 1) ∧
      X.total (invDisorder lam) J (fun _ => 1) ≤
        ∫⁻ E in J, ENNReal.ofReal (Real.exp (-(1 - ε) * E ^ 2 / (2 * lam ^ 2)))

/-- The total variation `|μ_yx|(J)` on a torus, (2.18) [main:variation], as the sum of the moduli of
the atoms. -/
def torusVar {l : ℕ} [NeZero l] (M : ℝ) (J : Set ℝ) (x y : Site l) : (Site l → ℝ) → ℝ≥0∞ :=
  torusSum M J fun _ ψ => ‖ψ x‖ₑ * ‖ψ y‖ₑ
open Classical in
/-- `sup_t |⟨δ_y, e^{-itH} 1_J(H) δ_x⟩|` on a torus, (2.18) [main:variation]. -/
def torusOrbit {l : ℕ} [NeZero l] (M : ℝ) (J : Set ℝ) (x y : Site l) (ω : Site l → ℝ) : ℝ≥0∞ :=
  ⨆ (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ) (_ : simpleFrame M ω v U) (t : ℝ),
    ‖∑ j, if v j ∈ J then Complex.exp (-Complex.I * t * v j) * atomEntry U x y j else 0‖ₑ

/-- The norm of `ψ` on the ball of radius `R` about `x` in a torus, as in the block estimate
(4.2) [fmm:corr]. -/
def torusBlock {l : ℕ} [NeZero l] (ψ : Site l → ℂ) (x : Site l) (R : ℕ) : ℝ :=
  Real.sqrt (∑ z, if torusDist z x ≤ R then ‖ψ z‖ ^ 2 else 0)

/-- The norm of `ψ` on the ball of radius `R` about `x` in the plane, as in the block estimate
(4.2) [fmm:corr]. -/
def planeBlock (ψ : Plane → ℂ) (x : Plane) (R : ℕ) : ℝ :=
  Real.sqrt (∑' z, if planeDist z x ≤ R then ‖ψ z‖ ^ 2 else 0)

/-- Theorem 8 [main:decay]: the fractional moment bound, the block estimate (4.2) [fmm:corr], the
spectral statement on the plane, and the bound (2.18) [main:variation]. -/
def DecayTarget : Prop :=
  ∃ s₀ : ℝ → ℝ,
    (∀ τ₀ > (0 : ℝ), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < s₀ τ₀ ∧ ∀ lam s : ℝ, 0 < lam → s₀ τ₀ ≤ s →
      lam * Real.sqrt s ≤ 1 →
      (∀ E : ℝ, τ₀ * (lam ^ 2 * s) ≤ |E| - shiftedEdge lam → ∀ (l : ℕ) [NeZero l] (x y : Site l),
        (∀ᵐ ω ∂noiseLaw l, IsUnit (pencil (invDisorder lam) E ω).det) ∧
        Integrable (greenHalf (invDisorder lam) E x y) (noiseLaw l) ∧
        ∫ ω, greenHalf (invDisorder lam) E x y ω ∂noiseLaw l ≤
          C * (Real.sqrt lam)⁻¹ * Real.exp (-c * (lam * Real.sqrt s) * torusDist x y)) ∧
      (∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J →
        (∀ E ∈ J, τ₀ * (lam ^ 2 * s) ≤ sg * E - shiftedEdge lam) →
        (∀ (l : ℕ) [NeZero l], 500 * ⌈1 / (lam * Real.sqrt s)⌉₊ ≤ l → ∀ x y : Site l,
          ∫⁻ ω, torusSum (invDisorder lam) J (fun _ ψ => ENNReal.ofReal
            (torusBlock ψ x (10 * ⌈1 / (lam * Real.sqrt s)⌉₊) *
              torusBlock ψ y (10 * ⌈1 / (lam * Real.sqrt s)⌉₊))) ω ∂noiseLaw l ≤
            ENNReal.ofReal (C * (1 + s) ^ C * ⌈1 / (lam * Real.sqrt s)⌉₊ ^ 2 *
              Real.exp (-c * torusDist x y / ⌈1 / (lam * Real.sqrt s)⌉₊)) * volume J) ∧
        ∀ x y : Plane,
          ∫⁻ ω, planeSum (invDisorder lam) J (fun _ ψ => ENNReal.ofReal
            (planeBlock ψ x (10 * ⌈1 / (lam * Real.sqrt s)⌉₊) *
              planeBlock ψ y (10 * ⌈1 / (lam * Real.sqrt s)⌉₊))) ω ∂planeLaw ≤
            ENNReal.ofReal (C * (1 + s) ^ C * ⌈1 / (lam * Real.sqrt s)⌉₊ ^ 2 *
              Real.exp (-c * planeDist x y / ⌈1 / (lam * Real.sqrt s)⌉₊)) * volume J) ∧
      PlaneLocalized (invDisorder lam) {E | τ₀ * (lam ^ 2 * s) ≤ |E| - shiftedEdge lam}) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ lam : ℝ, 0 < lam → lam ^ 2 * s₀ 1 ≤ 1 → ∀ J : Set ℝ,
      MeasurableSet J → (∀ E ∈ J, s₀ 1 * lam ^ 2 ≤ |E| - shiftedEdge lam) →
      (∀ (l : ℕ) [NeZero l] (x y : Site l),
        ∫⁻ ω, torusOrbit (invDisorder lam) J x y ω ∂noiseLaw l ≤
          ∫⁻ ω, torusVar (invDisorder lam) J x y ω ∂noiseLaw l ∧
        ∫⁻ ω, torusVar (invDisorder lam) J x y ω ∂noiseLaw l ≤ ENNReal.ofReal (C / lam) *
          ∫⁻ E in J, ENNReal.ofReal (Real.exp
            (-c * min 1 (Real.sqrt (|E| - shiftedEdge lam)) * torusDist x y))) ∧
      ∀ x y : Plane,
        ∫⁻ ω, ⨆ t : ℝ, evolutionEntry (planeKernel (invDisorder lam) ω) J x y t ∂planeLaw ≤
          ∫⁻ ω, (planeKernel (invDisorder lam) ω y x).variation J ∂planeLaw ∧
        ∫⁻ ω, (planeKernel (invDisorder lam) ω y x).variation J ∂planeLaw ≤
          ENNReal.ofReal (C / lam) * ∫⁻ E in J, ENNReal.ofReal (Real.exp
            (-c * min 1 (Real.sqrt (|E| - shiftedEdge lam)) * planeDist x y))

/-- Corollary 9 [cor:global]: decay of the spectral measure on the whole axis, localization on the
plane, and spectrum `ℝ`, in the form that every nonempty open set carries some diagonal spectral
measure. -/
def GlobalTarget : Prop :=
  ∃ c C lam₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    (∀ (l : ℕ) [NeZero l] (x y : Site l),
      ∫⁻ ω, torusVar (invDisorder lam) Set.univ x y ω ∂noiseLaw l ≤ ENNReal.ofReal
        (C * Real.exp (-c * Real.exp (-C * invDisorder lam) * torusDist x y))) ∧
    (∀ x y : Plane,
      ∫⁻ ω, (planeKernel (invDisorder lam) ω y x).variation Set.univ ∂planeLaw ≤ ENNReal.ofReal
        (C * Real.exp (-c * Real.exp (-C * invDisorder lam) * planeDist x y))) ∧
    PlaneLocalized (invDisorder lam) Set.univ ∧
    ∀ᵐ ω ∂planeLaw, ∀ V : Set ℝ, IsOpen V → V.Nonempty →
      ∃ x, (planeKernel (invDisorder lam) ω x x).variation V ≠ 0

/-- Theorem 31 [tube:thm]: the bounds (73.1) [tube:dos] on the density, (73.2) [tube:tail] on small
radii and (73.3) [tube:relative], integrated over every Borel set of scaled energies. -/
def TubeTarget : Prop :=
  ∃ u₀ ds c C lam₀ : ℝ, 1 < u₀ ∧ 0 < ds ∧ 0 < c ∧ 0 < C ∧ 0 < lam₀ ∧
    (∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ sg, IsEdgeSign sg → ∀ I ⊆ Set.Icc u₀ (edgeShift lam),
      MeasurableSet I → ∀ X : Space, (∀ u ∈ I, X.SideGE (4 * Real.sqrt u / lam)) →
      ENNReal.ofReal (lam ^ 2) * ∫⁻ u in I, ENNReal.ofReal (Real.exp (-C * u ^ (3 / 5 : ℝ))) ≤
        X.total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) ∧
      X.total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) ≤ ENNReal.ofReal (lam ^ 2) *
        ∫⁻ u in I, ENNReal.ofReal (C * u ^ (1 / 4 : ℝ) * Real.sqrt (Real.log u)) ∧
      ∀ n : ℕ, 1 ≤ lam * n → (∀ u ∈ I, lam * n ≤ ds * Real.sqrt u / Real.log u ^ 2) →
        X.intensity (invDisorder lam) (branchSet sg lam I) (Space.ind fun _ r => r ≤ c * n) ≤
          ENNReal.ofReal (lam ^ 2) * ∫⁻ u in I, ENNReal.ofReal
            (C * Real.exp (-c * u ^ (3 / 4 : ℝ) / Real.sqrt (lam * n)))) ∧
    ∀ Q > (0 : ℝ), ∃ dQ u₁ lam₁ : ℝ, 0 < dQ ∧ 1 < u₁ ∧ 0 < lam₁ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₁ →
      ∀ sg, IsEdgeSign sg → ∀ I ⊆ Set.Icc u₁ (edgeShift lam), MeasurableSet I →
      ∀ X : Space, (∀ u ∈ I, X.SideGE (4 * Real.sqrt u / lam)) →
        X.intensity (invDisorder lam) (branchSet sg lam I)
            (Space.ind fun e r => (r : ℝ) ≤ dQ / lam * scaledEnergy lam e ^ (3 / 10 : ℝ)) ≤
          X.total (invDisorder lam) (branchSet sg lam I) fun e =>
            ENNReal.ofReal (Real.exp (-Q * scaledEnergy lam e ^ (3 / 5 : ℝ)))

/-- `γ = (1 + log s) / s`, Theorem 33 [pow:main]. -/
def widthGamma (s : ℝ) : ℝ := (1 + Real.log s) / s

/-- The window `±(4 + δ + λ² J)` of Theorems 33 [pow:main] and 34 [up:thm]. -/
def freeWindow (sg lam δ : ℝ) (J : Set ℝ) : Set ℝ := (fun t => sg * (4 + δ + lam ^ 2 * t)) '' J

/-- The normalized count `n / (l² λ² w)` of eigenvalues in `S`, (74.1) [pow:count]. -/
def normCount (l : ℕ) [NeZero l] (lam w : ℝ) (S : Set ℝ) (ω : Site l → ℝ) : ℝ :=
  (torusSum (invDisorder lam) S (fun _ _ => 1) ω).toReal / ((l : ℝ) ^ 2 * lam ^ 2 * w)

/-- Theorem 33 [pow:main], with (74.1) [pow:count], and Corollary 35 [flow:main], with
(74.4) [flow:radius], with one constant `C_B`. -/
def WidthTarget : Prop :=
  ∀ B > (0 : ℝ), ∃ CB > (0 : ℝ),
    (∃ a₁ a₂ s₀ : ℝ, 0 < a₁ ∧ 1 < s₀ ∧ ∀ lam δ : ℝ, 0 < lam → lam < 1 → 0 ≤ δ →
      s₀ ≤ edgeShift lam - δ / lam ^ 2 → ∀ sg, IsEdgeSign sg → ∀ J ⊆ Set.Icc (-B) B,
      J.OrdConnected → 0 < volume J →
      CB * widthGamma (edgeShift lam - δ / lam ^ 2) ^ (1 / 4 : ℝ) ≤ (volume J).toReal →
      ∀ X : Space, X.SideGE (lam ^ (-3 : ℤ)) →
        ENNReal.ofReal (a₁ * lam ^ 2) * volume J ≤
          X.total (invDisorder lam) (freeWindow sg lam δ J) (fun _ => 1) ∧
        X.total (invDisorder lam) (freeWindow sg lam δ J) (fun _ => 1) ≤
          ENNReal.ofReal (a₂ * lam ^ 2) * volume J) ∧
    ∀ ε > (0 : ℝ), ∃ K κ s₀ : ℝ, 0 < κ ∧ 1 < s₀ ∧ ∀ lam δ : ℝ, 0 < lam → lam < 1 → 0 ≤ δ →
      s₀ ≤ edgeShift lam - δ / lam ^ 2 → ∀ sg, IsEdgeSign sg → ∀ J ⊆ Set.Icc (-B) B,
      J.OrdConnected → 0 < volume J →
      CB * widthGamma (edgeShift lam - δ / lam ^ 2) ^ (1 / 4 : ℝ) ≤ (volume J).toReal →
      (∀ X : Space, X.SideGE (lam ^ (-3 : ℤ)) →
        (K * widthGamma (edgeShift lam - δ / lam ^ 2) ^ (1 / 4 : ℝ) ≤ (volume J).toReal →
          |(X.total (invDisorder lam) (freeWindow sg lam δ J) fun _ => 1).toReal /
            (lam ^ 2 * (volume J).toReal) - 1 / (4 * Real.pi)| ≤ ε) ∧
        ∀ R : ℝ, 0 ≤ R → R ≤ κ * (Real.sqrt (edgeShift lam - δ / lam ^ 2) / lam) *
            ((volume J).toReal / widthGamma (edgeShift lam - δ / lam ^ 2)) ^ (1 / 6 : ℝ) →
          X.intensity (invDisorder lam) (freeWindow sg lam δ J) (Space.ind fun _ r => r ≤ R) ≤
            ENNReal.ofReal (ε * lam ^ 2) * volume J) ∧
      ∀ (l : ℕ) [NeZero l], lam ^ (-3 : ℤ) ≤ (l : ℝ) →
        ∫⁻ ω, ENNReal.ofReal ((normCount l lam (volume J).toReal (freeWindow sg lam δ J) ω -
          ∫ ω', normCount l lam (volume J).toReal (freeWindow sg lam δ J) ω' ∂noiseLaw l) ^ 2)
          ∂noiseLaw l ≤ ENNReal.ofReal ε

/-- Theorem 34 [up:thm]: the limit of the normalized count on a fixed window and the bound
(74.3) [up:radius] on small radii. -/
def CoreTarget : Prop :=
  ∀ J : Set ℝ, J.OrdConnected → Bornology.IsBounded J → 0 < volume J →
    (∀ ε > (0 : ℝ), ∃ s₀ : ℝ, ∀ lam δ : ℝ, 0 < lam → lam < 1 → 0 ≤ δ →
      s₀ ≤ edgeShift lam - δ / lam ^ 2 → ∀ sg, IsEdgeSign sg →
      (∀ (l : ℕ) [NeZero l], lam ^ (-3 : ℤ) ≤ (l : ℝ) → ∫⁻ ω, ENNReal.ofReal
        ((normCount l lam 1 (freeWindow sg lam δ J) ω - (volume J).toReal / (4 * Real.pi)) ^ 2)
          ∂noiseLaw l ≤ ENNReal.ofReal ε) ∧
      |(Space.plane.total (invDisorder lam) (freeWindow sg lam δ J) fun _ => 1).toReal / lam ^ 2 -
        (volume J).toReal / (4 * Real.pi)| ≤ ε) ∧
    ∃ CJ s₀ : ℝ, 0 < CJ ∧ 1 < s₀ ∧ ∀ lam δ : ℝ, 0 < lam → lam < 1 → 0 ≤ δ →
      s₀ ≤ edgeShift lam - δ / lam ^ 2 → ∀ sg, IsEdgeSign sg → ∀ R : ℝ, 1 ≤ R →
      ∀ X : Space, X.SideGE (lam ^ (-3 : ℤ)) →
        X.intensity (invDisorder lam) (freeWindow sg lam δ J) (Space.ind fun _ r => r ≤ R) ≤
          ENNReal.ofReal (CJ * lam ^ 2 *
            (lam * R / Real.sqrt (edgeShift lam - δ / lam ^ 2)) ^ (2 / 3 : ℝ))

/-- The chord coordinates `X_x = (L/π)(cos(2πx_ν/L), sin(2πx_ν/L))`, `ν = 1, 2`, of
§75.2 [up:kinetic]. -/
def chord {l : ℕ} (x : Site l) : EuclideanSpace ℝ (Fin 4) :=
  !₂[l / Real.pi * Real.cos (2 * Real.pi * x.1.val / l),
    l / Real.pi * Real.sin (2 * Real.pi * x.1.val / l),
    l / Real.pi * Real.cos (2 * Real.pi * x.2.val / l),
    l / Real.pi * Real.sin (2 * Real.pi * x.2.val / l)]

/-- The matrix `S = 1 + 2iη G` with `G = (E - H - iη)⁻¹`, Proposition 37 [up:dense]. -/
def scatter {l : ℕ} [NeZero l] (M E η : ℝ) (ω : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  1 + (2 * Complex.I * η) • (((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) -
    hamiltonian M ω)⁻¹

/-- The moment `∑_y |X_x - X_y|^k |S_xy|²` of the row at `x`, Proposition 37 [up:dense]. -/
def rowMoment {l : ℕ} [NeZero l] (k : ℕ) (M E η : ℝ) (ω : Site l → ℝ) (x : Site l) : ℝ :=
  ∑ y, ‖chord x - chord y‖ ^ k * ‖scatter M E η ω x y‖ ^ 2

/-- The square of side `m` with corner `a` in a torus, Proposition 37 [up:dense]. -/
def sqBox {l : ℕ} [NeZero l] (a : Site l) (m : ℕ) : Finset (Site l) :=
  (Finset.range m ×ˢ Finset.range m).image fun p => a + ((p.1 : ZMod l), (p.2 : ZMod l))

/-- Proposition 37 [up:dense]: the mean and the pointwise fourth-moment bound of the transmission
energy, and the bound on the average over a square of side `⌈M¹⁰⌉`. -/
def DenseTarget : Prop :=
  ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ A₀ : ℝ, A ≤ A₀ → ∃ lam₀ > (0 : ℝ),
    (∀ lam δ : ℝ, 0 < lam → lam ≤ lam₀ → 0 ≤ δ → ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l],
      lam ^ (-3 : ℤ) ≤ (l : ℝ) →
      ∫⁻ ω, ENNReal.ofReal (∑ x : Site l, rowMoment 2 (invDisorder lam) (sg * (4 + δ))
        (A₀ * lam ^ 2) ω x) ∂noiseLaw l ≤
          ENNReal.ofReal (C * Real.log (invDisorder lam) * (l : ℝ) ^ 2) ∧
      ∀ (ω : Site l → ℝ) (x : Site l), rowMoment 4 (invDisorder lam) (sg * (4 + δ))
        (A₀ * lam ^ 2) ω x ≤ C * (A₀ * lam ^ 2) ^ (-6 : ℤ)) ∧
    ∀ D > (0 : ℝ), ∃ CD : ℝ, ∀ lam δ : ℝ, 0 < lam → lam ≤ lam₀ → 0 ≤ δ → ∀ sg, IsEdgeSign sg →
      ∀ (l : ℕ) [NeZero l], 2 * invDisorder lam ^ 10 ≤ (l : ℝ) → ∀ a : Site l,
        ∫⁻ ω, ENNReal.ofReal ((∑ x ∈ sqBox a ⌈invDisorder lam ^ 10⌉₊,
            rowMoment 2 (invDisorder lam) (sg * (4 + δ)) (A₀ * lam ^ 2) ω x) /
              (⌈invDisorder lam ^ 10⌉₊ : ℝ) ^ 2 - C * Real.log (invDisorder lam)) ∂noiseLaw l ≤
          ENNReal.ofReal (CD * invDisorder lam ^ (-D))
end AndersonEdge
end

/-! ## The statements -/

section
namespace AndersonEdge

/-- Theorem 1 [th:scales]: the scales of the radius through the edge (`ScalesTarget`). -/
theorem thm1 : ScalesTarget := by
  sorry

/-- Theorem 2 [th:law]: the limiting law of the radius (`LawTarget`). -/
theorem thm2 : LawTarget := by
  sorry

/-- Theorem 3 [th:density]: the density of states (`DensityTarget`). -/
theorem thm3 : DensityTarget := by
  sorry

/-- Corollary 4 [th:edge]: inward band edges (`EdgeTarget`). -/
theorem cor4 : EdgeTarget := by
  sorry

/-- Corollary 5 [cor:band]: uniform scale on the closed free band (`BandTarget`). -/
theorem cor5 : BandTarget := by
  sorry

/-- Theorem 6 [main:rare]: rare states in arbitrary windows (`RareTarget`). -/
theorem thm6 : RareTarget := by
  sorry

/-- Theorem 7 [main:lattice]: fixed and increasing exterior energies (`LatticeTarget`). -/
theorem thm7 : LatticeTarget := by
  sorry

/-- Theorem 8 [main:decay]: exponential decay (`DecayTarget`). -/
theorem thm8 : DecayTarget := by
  sorry

/-- Corollary 9 [cor:global]: a bound for all energies (`GlobalTarget`). -/
theorem cor9 : GlobalTarget := by
  sorry

/-- Theorem 31 [tube:thm]: windows between the two edges (`TubeTarget`). -/
theorem thm31 : TubeTarget := by
  sorry

/-- Theorem 33 [pow:main] and Corollary 35 [flow:main]: counts up to the free edge (`WidthTarget`). -/
theorem thm33_cor35 : WidthTarget := by
  sorry

/-- Theorem 34 [up:thm]: fixed windows and small radii (`CoreTarget`). -/
theorem thm34 : CoreTarget := by
  sorry

/-- Proposition 37 [up:dense]: transmission at the scattering width (`DenseTarget`). -/
theorem prop37 : DenseTarget := by
  sorry

end AndersonEdge
end
