module

public import Anderson2D.Profiles.Retained

/-!
# The matched family with a law index, §45.1.1 [step:FA1]

The family of experiments whose law carries an index, its stage family at the matched pair (the
copy count is the law index), the budget (36.2) [intro:budget] at the law of a given index, the
stage family masked by the budget, and the inputs of §45.1.1 at every law index `ℓ ≥ 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### Stage level: the matched family, masked by the budget -/

section Stages

variable {In : ℝ → ℝ → Type}

/-- The family with a law index: the experiment of the input `x` with the cell choice
`Cof x ℓ`. -/
def splitX (Xb : (M CT CN : ℝ) → In M CN → Experiment)
    (Cof : (M CT CN : ℝ) → (x : In M CN) → ℕ → CellChoice (cellSide (Xb M CT CN x).M)) :
    (M CT CN : ℝ) → In M CN × ℕ → Experiment :=
  fun M CT CN p => (Xb M CT CN p.1).withCell (Cof M CT CN p.1 p.2)

/-- The stage family of the matched pair: at the copy count `n` the law has index `n`. -/
def splitStage (Xb : (M CT CN : ℝ) → In M CN → Experiment)
    (Cof : (M CT CN : ℝ) → (x : In M CN) → ℕ → CellChoice (cellSide (Xb M CT CN x).M))
    (Kof : (M CN : ℝ) → In M CN → ℝ) (G₀ : ℝ) : StageFamily In :=
  fun M CT CN x ncp _ gr =>
    toStageObs ((splitX Xb Cof M CT CN (x, ncp)).withNcp ncp) gr (Kof M CN x) G₀

/-- (36.2) at the law with index `ℓ`, `A₀ = 201`, `Λ = log M`, `l₀ = ⌈e^K⌉`. -/
def splitBudget (Xb : (M CT CN : ℝ) → In M CN → Experiment)
    (Cof : (M CT CN : ℝ) → (x : In M CN) → ℕ → CellChoice (cellSide (Xb M CT CN x).M))
    (Kof : (M CN : ℝ) → In M CN → ℝ) (Cin Cbox : ℝ) (M CT CN : ℝ) (x : In M CN) (ℓ : ℕ) :
    Prop :=
  BudgetHyp (splitX Xb Cof M CT CN (x, ℓ)).law (splitX Xb Cof M CT CN (x, ℓ)).initial Cin Cbox
    (Kof M CN x) 201 (Real.log M) ⌈Real.exp (Kof M CN x)⌉₊

open Classical in
/-- The stage family that equals `X` at the copy counts `n ≥ 1` with `B x n`, and has zero
observables elsewhere. -/
def maskStage (X : StageFamily In) (B : (M CT CN : ℝ) → In M CN → ℕ → Prop) :
    StageFamily In :=
  fun M CT CN x ncp ng gr =>
    if 1 ≤ ncp ∧ B M CT CN x ncp then X M CT CN x ncp ng gr
    else ⟨fun _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ _ => 0⟩

/-- The inputs of §45.1.1 for the family with a law index, read on the pairs `(x, ℓ)`, `ℓ ≥ 1`;
the scale, the accuracy and `κ_c` do not depend on `ℓ`. -/
def SplitInputs (χ : ℝ → ℝ) (Xb : (M CT CN : ℝ) → In M CN → Experiment)
    (Cof : (M CT CN : ℝ) → (x : In M CN) → ℕ → CellChoice (cellSide (Xb M CT CN x).M))
    (Kof : (M CN : ℝ) → In M CN → ℝ) (eps : (M CT CN : ℝ) → In M CN → ℝ)
    (Adm : (M CN : ℝ) → In M CN → Prop) (CHG : ℝ) (κc : (M CN : ℝ) → In M CN → ℝ) : Prop :=
  ExpInputs' (In := fun M CN => In M CN × ℕ) χ (splitX Xb Cof) (fun M CN p => Kof M CN p.1)
    (fun M CT CN p => eps M CT CN p.1) (fun M CN p => Adm M CN p.1 ∧ 1 ≤ p.2) CHG
    (fun M CN p => κc M CN p.1)

end Stages

end Anderson2D.Variation
