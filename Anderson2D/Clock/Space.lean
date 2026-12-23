module

public import Anderson2D.Grid.Space
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Martingale.Centering
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Contact clocks on a clock grid

Rate-one clocks rounded up to the nodes `0 = s_0 < ⋯ < s_n` of a clock grid, with fresh shifts at
the first ring; the rung sets, the observable of a step split into a time part and a jump part,
and the one-step law of the rung sets.

The clocks and the fresh shifts are those of the independent clock, §37.2.1 [step:SC1], with the
shift law (37.3) [ph:shift].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Classical

noncomputable section

namespace Anderson2D.Clock

open Anderson2D.Grid

variable {m n : ℕ} {ι : Type*} [Fintype ι]

/-! ### Objects -/

/-- The seed of one node: one coin and one fresh shift per copy. -/
abbrev ClockSeed (m : ℕ) : Type := (Fin m → Bool) × (Fin m → ℝ)

/-- Node time `s_j`, frozen at `s_n` after the last node. -/
def clockTime (g : GridNodes n) (j : ℕ) : ℝ :=
  if h : j ≤ n then g.time ⟨j, Nat.lt_succ_of_le h⟩ else g.time (Fin.last n)

/-- Step length `h_j = s_{j+1} − s_j` (zero after the last node). -/
def clockStep (g : GridNodes n) (j : ℕ) : ℝ := clockTime g (j + 1) - clockTime g j

/-- Closure probability `1 − e^{−h}` of one copy over a step of length `h`. -/
def clockProb (h : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one (1 - Real.exp (-h))

/-- Law of the seed at node `k`: the coins of step `k − 1` (none at node `0`), and fresh
shifts with laws `ν a`. -/
def clockSeedLaw (g : GridNodes n) (ν : Fin m → Measure ℝ) (k : Fin (n + 1)) :
    Measure (ClockSeed m) :=
  (Measure.pi fun _ : Fin m => bernoulliMeasure true false
      (clockProb (if (k : ℕ) = 0 then 0 else clockStep g ((k : ℕ) - 1)))).prod
    (Measure.pi ν)

/-- The seed law at each node is a probability measure. -/
instance clockSeedLaw_isProb (g : GridNodes n) (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] (k : Fin (n + 1)) :
    IsProbabilityMeasure (clockSeedLaw g ν k) := by
  unfold clockSeedLaw; infer_instance

/-- The clock sample space: one seed per node of the grid space. -/
abbrev ClockSpace (ι : Type*) (n m : ℕ) := GridSpace ι n (fun _ : Fin (n + 1) => ClockSeed m)

/-- The clock law. -/
abbrev clockMeasure (g : GridNodes n) (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] : Measure (ClockSpace ι n m) :=
  gridMeasure (clockSeedLaw g ν)

/-- The clock law is a probability measure. -/
instance clockMeasure_isProb (g : GridNodes n) (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] : IsProbabilityMeasure (clockMeasure (ι := ι) g ν) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  unfold clockMeasure gridMeasure; infer_instance

/-- The past `𝓕_j` of node `j`. -/
abbrev clockPast (ι : Type*) (n m j : ℕ) : MeasurableSpace (ClockSpace ι n m) :=
  gridPast (ι := ι) (n := n) (Ωs := fun _ : Fin (n + 1) => ClockSeed m) j

/-- The filtration `(𝓕_j)`. -/
abbrev clockFilt (ι : Type*) [Fintype ι] (n m : ℕ) :=
  gridFiltration (ι := ι) (n := n) (Ωs := fun _ : Fin (n + 1) => ClockSeed m)

/-- The seed of node `k` (no coin fires after the last node). -/
def clockSeedAt (ω : ClockSpace ι n m) (k : ℕ) : ClockSeed m :=
  if h : k < n + 1 then ω.1 ⟨k, h⟩ else (fun _ => false, fun _ => 0)

/-- Coin of copy `a` on step `j`: the copy closes during `(s_j, s_{j+1}]`. -/
def clockCoin (ω : ClockSpace ι n m) (j : ℕ) (a : Fin m) : Bool := (clockSeedAt ω (j + 1)).1 a

/-- Rung set `A_j`: the copies closed by node `s_j`. -/
def clockRung (ω : ClockSpace ι n m) (j : ℕ) : Finset (Fin m) :=
  univ.filter fun a => ∃ i < j, clockCoin ω i a = true

/-- Node index `K_a` of the closure of copy `a` (`n + 1` if it does not close by `s_n`). -/
def clockFirst (ω : ClockSpace ι n m) (a : Fin m) : ℕ :=
  if h : ∃ i, clockCoin ω i a = true then Nat.find h + 1 else n + 1

/-- Shift drawn at the closure of copy `a` (`0` if it does not close). -/
def clockShift (ω : ClockSpace ι n m) (a : Fin m) : ℝ :=
  if h : ∃ i, clockCoin ω i a = true then (clockSeedAt ω (Nat.find h + 1)).2 a else 0

/-- Shifts of the rung copies at node `j` (`0` on the open copies). -/
def clockY (ω : ClockSpace ι n m) (j : ℕ) (a : Fin m) : ℝ :=
  if a ∈ clockRung ω j then clockShift ω a else 0

/-- Generator `𝓛F(A, y, s) = ∑_{a ∉ A} 𝖤_{y_a}[F(A ∪ {a}, y_a ↦ z, s) − F(A, y, s)]`. -/
def clockGen (ν : Fin m → Measure ℝ) (F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ)
    (A : Finset (Fin m)) (y : Fin m → ℝ) (s : ℝ) : ℝ :=
  ∑ a ∈ Aᶜ, ∫ z, (F (insert a A) (Function.update y a z) s - F A y s) ∂(ν a)

/-- Squared-jump rate `ΓF(A, y, s) = ∑_{a ∉ A} 𝖤_{y_a}[(F(A ∪ {a}, y_a ↦ z, s) − F(A, y, s))²]`. -/
def clockSqRate (ν : Fin m → Measure ℝ) (F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ)
    (A : Finset (Fin m)) (y : Fin m → ℝ) (s : ℝ) : ℝ :=
  ∑ a ∈ Aᶜ, ∫ z, (F (insert a A) (Function.update y a z) s - F A y s) ^ 2 ∂(ν a)

/-- Observable `X_j = F(A_j, y_j, s_j)` at node `j`. -/
def clockObs (g : GridNodes n) (F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ) (j : ℕ)
    (ω : ClockSpace ι n m) : ℝ :=
  F (clockRung ω j) (clockY ω j) (clockTime g j)

/-- Jump part of step `j`, at the fixed time `s_{j+1}`. -/
def clockJump (g : GridNodes n) (F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ) (j : ℕ)
    (ω : ClockSpace ι n m) : ℝ :=
  F (clockRung ω (j + 1)) (clockY ω (j + 1)) (clockTime g (j + 1)) -
    F (clockRung ω j) (clockY ω j) (clockTime g (j + 1))

/-- Time part of step `j`, at the fixed state `(A_j, y_j)`. -/
def clockDrift (g : GridNodes n) (F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ) (j : ℕ)
    (ω : ClockSpace ι n m) : ℝ :=
  F (clockRung ω j) (clockY ω j) (clockTime g (j + 1)) -
    F (clockRung ω j) (clockY ω j) (clockTime g j)

end Anderson2D.Clock
