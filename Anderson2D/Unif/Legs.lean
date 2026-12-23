module

public import Anderson2D.Return.TransferData
public import Anderson2D.Return.Lists
public import Anderson2D.Flow.StopRun
public import Anderson2D.Flow.SourceObjects
public import Anderson2D.Unif.Ordinary

/-!
# Multi-leg runs of Section 18.2

The run-level hypotheses of the continuation theorem for one leg, runs over several legs with
deterministic return nodes and eligible components, the accepted change at the end of a leg, and the
coherence of a multi-leg run.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists

noncomputable section

namespace Anderson2D.Unif

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The run-level hypotheses of the continuation theorem of Section 9.1.2 for one leg. -/
def RunHyps (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ) : Prop :=
  r.gp = gp ∧ r.BaseOK ∧ Measurable[gridPast r.k₀] r.z₀ ∧
    (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) ∧ GridSizes l r.γ r.g Ng r.x N0 AF D ∧
    |r.E| ≤ 4 ∧ gridTime r.g n ≤ pVol l

/-- §18.2: legs with deterministic return nodes `ret`, one run per leg, and at node
`ret (i + 1)` the eligible components `comp i c`, `c < nc i`, their supports and acceptance. -/
structure LegRun (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) where
  /-- The number of returns. -/
  J : ℕ
  /-- The return nodes. -/
  ret : ℕ → ℕ
  /-- The run of each leg. -/
  leg : ℕ → Run l n Ωs
  /-- The number of eligible components at the end of leg `i`. -/
  nc : ℕ → ℕ
  /-- The eligible components at the end of leg `i`. -/
  comp : ℕ → ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ
  /-- Their supports. -/
  supp : ℕ → ℕ → GridSpace (Site l) n Ωs → Finset (Site l)
  /-- Their acceptance. -/
  acc : ℕ → ℕ → GridSpace (Site l) n Ωs → Prop

/-- The state of leg `i` at the absolute node `j`. -/
def LegRun.datAt (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (i j : ℕ) : RespData l :=
  (R.leg i).dat ω (j - R.ret i)

open scoped Classical in
/-- The accepted change at the end of leg `i`: the sum of the accepted components. -/
def LegRun.Δacc (R : LegRun l n Ωs) (i : ℕ) (ω : GridSpace (Site l) n Ωs) :
    Matrix (Site l) (Site l) ℂ :=
  ∑ c ∈ (Finset.range (R.nc i)).filter (fun c => R.acc i c ω), R.comp i c ω

/-- Coherence of a multi-leg run: common energy, clock and guard, start of leg `i` at `ret i`,
components and acceptance measurable at `ret (i + 1)`, the next base the restored base, the
next start the current potential. -/
def LegRun.OK (R : LegRun l n Ωs) : Prop :=
  StrictMono R.ret ∧ (∀ i, (R.leg i).k₀ = R.ret i) ∧
    (∀ i, (R.leg i).E = (R.leg 0).E ∧ (R.leg i).γ = (R.leg 0).γ ∧ (R.leg i).gp = (R.leg 0).gp ∧
      (R.leg i).g = (R.leg 0).g ∧ (R.leg i).x = (R.leg 0).x) ∧
    (∀ i c, Measurable[gridPast (R.ret (i + 1))] (R.comp i c) ∧
      MeasurableSet[gridPast (R.ret (i + 1))] {ω | R.acc i c ω}) ∧
    (∀ i ω, (R.leg (i + 1)).H0 ω = (R.leg i).H0 ω + R.Δacc i ω) ∧
    ∀ i ω, (R.leg (i + 1)).z₀ ω = ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2

end Anderson2D.Unif
