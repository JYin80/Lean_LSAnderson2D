module

public import Anderson2D.Variation.Experiment
public import Anderson2D.Variation.Triangle
public import Anderson2D.Profiles.Kernels

/-!
# The clock grid of the experiment, §42.3

The grid sample space of the experiment and its law, the states at the nodes, the centre
averages and their time integrals on the grid, the physical mean squared step, the scores, the
compensated frozen-score process, the kernels `G_{n,y}`, the grid condition, densities on the
continuous torus with a sup bound, `b_{R,L}`, and a three-node grid.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

namespace Experiment

variable (e : Experiment)

/-- The grid sample space: exposed sample and clock seeds on `n + 1` nodes. -/
abbrev GridΩ (n : ℕ) : Type := e.Sample × ClockSpace (Fin 1) n e.m

/-- The joint law of the sample and the grid clocks. -/
def gridLaw (hν : IsProbabilityMeasure e.shift) {n : ℕ} (g : GridNodes n) :
    Measure (e.GridΩ n) :=
  haveI : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  e.law.prod (clockMeasure (ι := Fin 1) g fun _ => e.shift)

/-- The aggregate matrix at node `j`. -/
def nodeS {n : ℕ} (ω : e.GridΩ n) (j : ℕ) : Matrix (Site e.N) (Site e.N) ℂ :=
  e.state ω.1 (clockRung ω.2 j) (clockY ω.2 j)

/-- The closed copy labels at node `j`. -/
def nodeA {n : ℕ} (ω : e.GridΩ n) (j : ℕ) : Finset e.Lab := e.closed (clockRung ω.2 j)

/-- The centre average `⟨H⟩ = V⁻¹ ∫_y E[1_{𝒜_y} H_y]` of §42.3.1. -/
def cAvg (hν : IsProbabilityMeasure e.shift) {n : ℕ} (g : GridNodes n)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ n)) (H : ℝ × ℝ → e.GridΩ n → ℝ) : ℝ :=
  ((e.N : ℝ) ^ 2)⁻¹ * ∫ y in torusBox e.N, ∫ ω, (𝒜 y).indicator (H y) ω ∂e.gridLaw hν g

/-- `⟨⟨H⟩⟩ = ∫_0^{s_j} ⟨H(s)⟩ ds` on the grid. -/
def cInt (hν : IsProbabilityMeasure e.shift) {n : ℕ} (g : GridNodes n)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ n)) (H : ℕ → ℝ × ℝ → e.GridΩ n → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, clockStep g k * e.cAvg hν g 𝒜 (H k)

/-- The physical mean squared step `e_i = d_i/α_i`. -/
def physE (S : Matrix (Site e.N) (Site e.N) ℂ) (i : Site e.N) : ℝ :=
  rowEn (scatW S) (siteVec e.N) i / scatAlpha S i

open scoped Classical in
/-- The score `θ_i(s_j; r)` of §42.3.2 at node `j`: one when `e_i ≥ r²`, otherwise
decaying at rate `C₅` from the last visit, zero without a visit. -/
def gridScore {n : ℕ} (g : GridNodes n) (C₅ : ℝ) (r : ℝ → ℝ) (ω : e.GridΩ n) (j : ℕ)
    (i : Site e.N) : ℝ :=
  if ∃ k ≤ j, r (clockTime g k) ^ 2 ≤ e.physE (e.nodeS ω k) i then
    Real.exp (-(C₅ * (clockTime g j - clockTime g (Nat.findGreatest
      (fun k => r (clockTime g k) ^ 2 ≤ e.physE (e.nodeS ω k) i) j))))
  else 0

/-- The compensated frozen-score process `Σ_{k<j} (Φ_k(s_{k+1}) − Φ_k(s_k) − h_k 𝓛Φ_k(s_k))` of a
step-indexed state functional. -/
def gridMart {n : ℕ} (g : GridNodes n)
    (Φ : ℕ → e.GridΩ n → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ) (j : ℕ) (ω : e.GridΩ n) : ℝ :=
  ∑ k ∈ Finset.range j, (Φ k ω (clockRung ω.2 (k + 1)) (clockY ω.2 (k + 1)) -
    Φ k ω (clockRung ω.2 k) (clockY ω.2 k) - clockStep g k *
      clockGen (fun _ => e.shift) (fun A y _ => Φ k ω A y) (clockRung ω.2 k) (clockY ω.2 k) 0)

end Experiment

/-- The kernel `G_{n,y}(dx) = (g * P_{n−1})(y − x) dx` of (42.13). -/
def gKer (N : ℕ) (n : ℕ) (g : ℝ × ℝ → ℝ) (y x : ℝ × ℝ) : ℝ :=
  match n with
  | 0 => g (y - x)
  | n + 1 => ∫ z in torusBox N, g (y - z) * kerP N n z x

/-- Grid mesh at most `h₀`, last node `T`. -/
def GridFits {n : ℕ} (g : GridNodes n) (h₀ T : ℝ) : Prop :=
  (∀ k < n, clockStep g k ≤ h₀) ∧ clockTime g n = T

/-- A probability density on the continuous torus with `‖g‖_∞ ≤ C₀ L⁻²`. -/
structure TorusDensity (N : ℕ) (C₀ L : ℝ) (g : ℝ × ℝ → ℝ) : Prop where
  /-- The density is measurable. -/
  meas : Measurable g
  /-- The density is nonnegative. -/
  nonneg : ∀ x, 0 ≤ g x
  /-- The sup bound `‖g‖_∞ ≤ C₀ L⁻²`. -/
  le : ∀ x, g x ≤ C₀ / L ^ 2
  /-- The density is `N`-periodic in each coordinate. -/
  periodic : ∀ x, g (x + ((N : ℝ), 0)) = g x ∧ g (x + (0, (N : ℝ))) = g x
  /-- The density has mass one on `[0, N)²`. -/
  mass : ∫ x in torusBox N, g x = 1

/-- `b_{R,L} = (R/L)²(1 + log(L/R))`. -/
def bRL (R L : ℝ) : ℝ := (R / L) ^ 2 * (1 + Real.log (L / R))

end Anderson2D.Variation
