module

public import Anderson2D.Stage.StepTests

/-!
# The normalized row tests

The row family of the stage tests with the last observable `‖Y_x‖⁴_{4,c}/B(s)`, its test and
pathwise pieces, and the reduction of the row step to them.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The observables of the row primitives with the last one normalized as in (14.1): `diag(𝒬^j1)`
for `j ≤ j_* + 1` and `diag(‖Y_x‖⁴_{4,c}/B(s))`, `B = capB` at the time `s = log(Y²/(𝔪β))`,
`Y = Im m`, of the frozen node data. -/
def rowObs' (𝔪 Bs 𝔟 : ℝ) (m : ℂ) (jstar : ℕ) :
    List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ) :=
  (List.range (jstar + 2)).map (fun j => fun _ d => diagonal (d.Qd ^ j *ᵥ fun _ => 1)) ++
    [fun d₀ d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 /
      capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (Real.log (m.im ^ 2 / (𝔪 * d₀.β))) : ℝ) : ℂ)]

section RowTests

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The row tests `𝒯^row` of stage `j` with the normalized row family. -/
def rowTests' (E 𝔪 𝔟 aρ CP Bs C ϑ : ℝ) (jstar : ℕ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  {ω | StageTestOK E 𝔪 𝔟 ρ m g c k (stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k) (rowObs' 𝔪 Bs 𝔟 m jstar)
      (rowObs' 𝔪 Bs 𝔟 m jstar) (𝔟 ^ (-(dExp / 200))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}

end RowTests

end Anderson2D.Stage
