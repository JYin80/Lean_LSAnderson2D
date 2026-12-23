module

public import Anderson2D.Sampling.SpecAvg
public import Anderson2D.Boundary.Angular
public import Anderson2D.Scatter.Angular
public import Anderson2D.Scatter.Trace
public import Anderson2D.Scatter.Drift
public import Anderson2D.Transmission.StageSum
public import Anderson2D.Sampling.Scales
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# The experiment of §41

The experiment on the reference torus (the exposed cell law at time zero, the copies, the shift
law, the aggregate state at a clock state, the real-time mean and the mean energy), the box
average, the budget (36.2), the terminal condition (41.1), the incident condition (41.9) at an
accuracy, Proposition 27 as a closed statement, the parameter rows that involve `M`, and the
exchange matrix of the side-`2` instance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-- The experiment of §41: the cell law of Lemma 24 at the
cell choice `cc`, the torus side `N`, the candidate translate `c₀`, `n_cp` copies per contact
and the residual `τ`. -/
structure Experiment where
  /-- The cutoff of (37.3). -/
  χ : ℝ → ℝ
  /-- The mass parameter. -/
  M : ℝ
  /-- The interior exponent of the cell law. -/
  D₁ : ℝ
  /-- The interior exponent of the cell law. -/
  D₂ : ℝ
  /-- The layer exponent of the cell law. -/
  Db : ℝ
  /-- The cell choice. -/
  cc : CellChoice (cellSide M)
  /-- The torus side. -/
  N : ℕ
  /-- The side is positive. -/
  [nz : NeZero N]
  /-- The candidate translate. -/
  c₀ : Site N
  /-- The number of ordinary copies per contact. -/
  ncp : ℕ
  /-- The residual fraction `τ`. -/
  τ : ℝ

namespace Experiment

attribute [instance] Experiment.nz

variable (e : Experiment)

/-- The copy labels `(x, k)`. -/
abbrev Lab : Type := Site e.N × Fin e.ncp

/-- The number of copy labels. -/
abbrev m : ℕ := Fintype.card e.Lab

/-- The labels as clock indices. -/
def lab : e.Lab ≃ Fin e.m := Fintype.equivFin e.Lab

/-- An exposed sample: potential and strength vector. -/
abbrev Sample : Type := (Site e.N → ℝ) × (Site e.N → ℝ)

/-- The exposed law of Lemma 24 at time zero (strength `σ` at marked roots, no shift). -/
def law : Measure e.Sample :=
  stdExposed e.χ e.M e.D₁ e.D₂ e.Db e.cc e.N e.c₀ fun _ => Measure.dirac (1, 0)

/-- The law (37.3) of one fresh shift in units of `σ`: Cauchy scale
`β = (1 − τ)/n_cp`, cutoff `A_*/σ`. -/
def shift : Measure ℝ :=
  shiftLaw e.χ (shiftCut e.M / markProb e.M) (copyBeta e.τ e.ncp).toNNReal

/-- The closed copy labels of a clock set. -/
def closed (A : Finset (Fin e.m)) : Finset e.Lab := A.map e.lab.symm.toEmbedding

/-- The aggregate scattering matrix `S(A, y)` of the sample `w`. -/
def state (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    Matrix (Site e.N) (Site e.N) ℂ :=
  physCopyState (torusHam e.N w.1) w.2 e.τ (e.closed A) (y ∘ e.lab) e.cc.E

/-- The remaining strengths `a_x = σ_x t_x`. -/
def absorb (w : e.Sample) (A : Finset (Fin e.m)) : Site e.N → ℝ :=
  physAbsorb w.2 e.τ (e.closed A)

/-- The current inverse `G`. -/
def resolvent (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    Matrix (Site e.N) (Site e.N) ℂ :=
  scatResolvent (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab)) (e.absorb w A)
    e.cc.E 0

/-- The expectation at real time `s` of a state function. -/
def mean (G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ) (s : ℝ) : ℝ :=
  ∫ w, clockMix (fun _ => e.shift) (G w) s ∂e.law

/-- The mean energy `f̄(s) = V⁻¹ E d(s)` of §41. -/
def energy (s : ℝ) : ℝ :=
  ((e.N : ℝ) ^ 2)⁻¹ * e.mean (fun w A y => transEnergy (e.state w A y)) s

/-- `𝔣 = sup_{s ≤ T} E d(s)/V` of §42.3.1. -/
def fsup (T : ℝ) : ℝ := sSup (e.energy '' Set.Icc 0 T)

/-- The angular mean `μ_i` of one closing copy at `i`, zero when none is open. -/
def copyMean (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (i : Site e.N) : ℂ :=
  if 0 < openCount (e.closed A) i then
    closeMean e.shift (copyBeta e.τ e.ncp)
      (1 + (copyP e.τ (e.closed A) i : ℂ) * (e.state w A y - 1) i i)
  else 0

/-- The initial matrix `S(0)`. -/
def initial (w : e.Sample) : Matrix (Site e.N) (Site e.N) ℂ :=
  scatMatrix (torusHam e.N w.1) w.2 e.cc.E 0

end Experiment

/-- The experiment with another copy count. -/
def Experiment.withNcp (e : Experiment) (n : ℕ) : Experiment := { e with ncp := n }

/-- The experiment with another cell choice (same cutoff, `M`, exponents, torus, translate,
copy count and residual). -/
def Experiment.withCell (e : Experiment) (cc' : CellChoice (cellSide e.M)) : Experiment :=
  { e with cc := cc' }

/-- The lattice square of side `l` with corner `z`. -/
def boxSq (N : ℕ) [NeZero N] (l : ℕ) (z : Site N) : Finset (Site N) :=
  (Finset.range l ×ˢ Finset.range l).image fun p => (z.1 + (p.1 : ZMod N), z.2 + (p.2 : ZMod N))

/-- The box average `l⁻² Σ_{x ∈ B(z,l)} d_x`. -/
def boxAvg (N : ℕ) [NeZero N] (l : ℕ) (d : Site N → ℝ) (z : Site N) : ℝ :=
  ((l : ℝ) ^ 2)⁻¹ * ∑ x ∈ boxSq N l z, d x

/-- (36.2) for a random matrix `S` on a probability space, with `z` uniform. -/
def BudgetHyp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ} [NeZero N]
    (S : Ω → Matrix (Site N) (Site N) ℂ) (Cin Cbox K A₀ Λ : ℝ) (l₀ : ℕ) : Prop :=
  ((N : ℝ) ^ 2)⁻¹ * ∫ ω, transEnergy (S ω) ∂μ ≤ Cin * K ∧
    ((N : ℝ) ^ 2)⁻¹ * ∑ z : Site N,
        ∫ ω, max (boxAvg N l₀ (siteEnergy (S ω)) z - Cbox * K) 0 ∂μ ≤
      Real.exp (-(A₀ * Λ ^ 4))

/-- (41.1): `f̄(T) ≤ ε₀`. -/
def TerminalHyp (e : Experiment) (T ε₀ : ℝ) : Prop := e.energy T ≤ ε₀

/-- (41.9) at accuracy `ε` on `[0, T]`, with response `κ_c` and threshold `q`:
`κ_c/(q A_*) ≤ ε` and `E Σ_i (|μ_i| + 1{κ_c |G_ii| ≤ q}) d_i ≤ ε E d(s)`. -/
def IncidentHyp (e : Experiment) (κc q ε T : ℝ) : Prop :=
  κc / (q * shiftCut e.M) ≤ ε ∧ ∀ s ∈ Set.Icc 0 T,
    e.mean (fun w A y => ∑ i, (‖e.copyMean w A y i‖ +
        if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e.state w A y) i) s ≤
      ε * e.mean (fun w A y => transEnergy (e.state w A y)) s

/-- Proposition 27 with (41.1), as a closed statement at `C′_box = 1` (box side
`l₀ = ⌈e^K⌉`): for every `ε₀ > 0` there are `C_T ≥ 1` and `C_N⁰ ≥ 100(4 + C_T)` such that for
every `C_N ≥ C_N⁰`, all large `M`, every admissible cell choice (bulk energy `|E| ≤ 4 − κ/2`),
every `Y` in its range and every translate, the budget (36.2) at the initial state implies (41.1)
for all large `n_cp`. -/
def SmallEnergyTarget : Prop :=
  ∀ χ : ℝ → ℝ, IsShiftCutoff χ → ∀ κ C₀ C c D₁ Db C₀' C₁ : ℝ, ∀ L₁ : ℕ,
    0 < κ → κ < 4 → 0 ≤ C₀ → 0 < C → 0 < c → C₀ + 5 < D₁ → 4 ≤ Db → 5 * Db + 3 ≤ C₀' →
    2 * C₀ + D₁ + 4 ≤ C₀' → ShellPathHyp (1 / 100) C₀' (κ / 4) 6 C₁ L₁ →
    ∃ D₂₀ : ℝ, 2 * C₀ + 5 ≤ D₂₀ ∧ ∀ D₂ : ℝ, D₂₀ ≤ D₂ →
    ∀ cY BY : ℝ, 0 < cY → 0 < BY → ∀ Cin Cbox : ℝ, 0 < Cin → 0 < Cbox →
    ∀ ε₀ : ℝ, 0 < ε₀ → ∃ CT : ℝ, 1 ≤ CT ∧ ∃ CN₀ : ℝ, 100 * (4 + CT) ≤ CN₀ ∧ 1 + 1 ≤ CN₀ ∧
    ∀ CN : ℝ, CN₀ ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
    ∀ Y : ℝ, cY ≤ Y → Y ≤ BY * Real.log M →
    ∀ (N : ℕ) [NeZero N], N = refSide M CN (trialMass M / Y) → ∀ c₀ : Site N,
    BudgetHyp (stdExposed χ M D₁ D₂ Db cc N c₀ fun _ => Measure.dirac (1, 0))
      (fun w => scatMatrix (torusHam N w.1) w.2 cc.E 0) Cin Cbox (trialMass M / Y) 201
      (Real.log M) ⌈Real.exp (trialMass M / Y)⌉₊ →
    ∃ n₀ : ℕ, ∀ ncp : ℕ, n₀ ≤ ncp →
      TerminalHyp (Experiment.mk χ M D₁ D₂ Db cc N c₀ ncp
        (Real.exp (-passTime M CT CN (trialMass M / Y))))
        (CT * (trialMass M / Y)) ε₀

end Anderson2D.Variation
