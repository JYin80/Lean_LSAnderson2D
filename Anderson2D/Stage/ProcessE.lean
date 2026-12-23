module

public import Anderson2D.Stage.RowTestsNorm
public import Anderson2D.Stage.ScTestBound
public import Anderson2D.Stage.StepTestBound
public import Anderson2D.Return.JumpRest

/-!
# The stage process over per-join corrections

The per-join correction families `StageCorr'`, the stage process driven by an abstract
correction sequence `ℰ`, its bridges to the single-partition process, the ℰ-tests,
the one-cell family, the hypotheses (i)–(iv) on `ℰ`, and the abstract path and test pieces.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Per-join cells and the ℰ-process -/

/-- Per-join correction families (§15.1): at join `j` a cell partition `cell j`, and for each
cell a metric block `V j ω i` and a correction `Φ j ω i`. -/
structure StageCorr' (l : ℕ) [NeZero l] (Ω : Type*) (κ : Type*) where
  /-- The cell partition at join `j`. -/
  cell : ℕ → Site l → κ
  /-- The metric block of cell `i` at join `j`. -/
  V : ℕ → Ω → κ → Matrix (Site l) (Site l) ℝ
  /-- The correction of cell `i` at join `j`. -/
  Φ : ℕ → Ω → κ → Matrix (Site l) (Site l) ℝ

/-- The allowed corrections at join `j` for the state `d` (§15.1): every cell correction is
symmetric of norm at most `δ` and supported on its cell block, and the metric block of the cell
is dominated by the own-copy weight of `d`. -/
def StageCorr'.AllowedAt' {Ω κ : Type*} (c : StageCorr' l Ω κ) (δ : ℝ) (j : ℕ) (ω : Ω)
    (d : RespData l) : Prop :=
  ∀ i, SymOpLe (c.Φ j ω i) δ ∧ cellBlock (c.cell j) i (c.Φ j ω i) = c.Φ j ω i ∧
    OwnCopyLe (cellBlock (c.cell j) i (c.V j ω i)) (cellZ d (c.cell j) i)
      (fun x => Real.sqrt (d.β * d.y x))

/-- The total correction at join `j`: the sum over the cells of the installed symmetrized cell
corrections. -/
def stageCorrE' {Ω κ : Type*} (c : StageCorr' l Ω κ) (j : ℕ) (ω : Ω) :
    Matrix (Site l) (Site l) ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.image (c.cell j),
    install (cellBlock (c.cell j) i (c.V j ω i)) ((1 / 2 : ℝ) • (c.Φ j ω i + (c.Φ j ω i)ᵀ))

/-- A single-partition family as a per-join family with the same partition at every join. -/
def StageCorr.toPrime {Ω κ : Type*} (c : StageCorr l Ω κ) : StageCorr' l Ω κ :=
  ⟨fun _ => c.cell, c.V, c.Φ⟩

/-- The base Hamiltonian at join `j` driven by a correction sequence `ℰ`: the hopping plus `Y⁻¹`
times the corrections of the joins before `j`. -/
def stageBaseE {Ω : Type*} (Y : ℝ) (ℰ : ℕ → Ω → Matrix (Site l) (Site l) ℝ) (ω : Ω) (j : ℕ) :
    Matrix (Site l) (Site l) ℂ :=
  hopping l + ((Y⁻¹ : ℝ) : ℂ) • (∑ j' ∈ Finset.range j, ℰ j' ω).map Complex.ofReal

section ProcessE

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The state just before join `j` of the `ℰ`-process, from the root `ν` at the join node. -/
def stagePreOfE (E 𝔪 : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ)) : RespData l :=
  baseData (stageBaseE m.im ℰ ω j) E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (k j) ω, gridTime g (k j))
    (ν.getD 0)

/-- The root just after the jump at join `j` of the `ℰ`-process (`none` once a jump fails). -/
def stagePostE (E 𝔪 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ)) : Option (Site l → ℂ) := by
  classical
  exact ν.bind fun _ =>
    if JumpOk (stagePreOfE E 𝔪 m g ℰ k ω j ν) (ℰ j ω) (tStar 𝔟) then
      some fun x => (m.im : ℂ) *
        (jumpState (stagePreOfE E 𝔪 m g ℰ k ω j ν) (ℰ j ω) (tStar 𝔟)).ν x
    else none

/-- The roots of the `ℰ`-process at the joins: the base flow runs the root from one join to the
next, after the jump. -/
def stagePreRootE (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) : ℕ → Option (Site l → ℂ)
  | 0 => rootPath E (1 / 𝔪) ρ m g ω (k 0)
  | j + 1 => baseRun (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) ρ g ω (k j)
      (stagePostE E 𝔪 𝔟 m g ℰ k ω j (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j)) (k (j + 1) - k j)

/-- The state of the `ℰ`-process just before join `j`. -/
def stagePreE (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) : RespData l :=
  stagePreOfE E 𝔪 m g ℰ k ω j (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j)

/-- The root of the `ℰ`-process at the grid node `i`. -/
def stageRootE (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Option (Site l → ℂ) :=
  if i < k 0 then rootPath E (1 / 𝔪) ρ m g ω i else
    baseRun (stageBaseE m.im ℰ ω (lastJoin k i + 1)) E (1 / 𝔪) ρ g ω (k (lastJoin k i))
      (stagePostE E 𝔪 𝔟 m g ℰ k ω (lastJoin k i) (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω (lastJoin k i)))
      (i - k (lastJoin k i))

/-- The state of the `ℰ`-process at the grid node `i`. -/
def stageDataE (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : RespData l :=
  if i < k 0 then
    clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) i ω, gridTime g i)
      ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0)
  else
    baseData (stageBaseE m.im ℰ ω (lastJoin k i + 1)) E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) i ω, gridTime g i) ((stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i).getD 0)

end ProcessE

section Bridges

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The single-partition process is the `ℰ`-process for `ℰ = stageCorrE c`: the roots at the
joins. -/
theorem stagePreRoot_eq_E (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : stagePreRoot E 𝔪 𝔟 ρ m g c k ω j =
      stagePreRootE E 𝔪 𝔟 ρ m g (stageCorrE c) k ω j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [stagePreRoot, stagePreRootE, ih]
    rfl

/-- The single-partition process is the `ℰ`-process for `ℰ = stageCorrE c`: the roots at the grid
nodes. -/
theorem stageRoot_eq_E (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : stageRoot E 𝔪 𝔟 ρ m g c k ω i = stageRootE E 𝔪 𝔟 ρ m g (stageCorrE c) k ω i := by
  unfold stageRoot stageRootE
  rw [stagePreRoot_eq_E]
  rfl

/-- The single-partition process is the `ℰ`-process for `ℰ = stageCorrE c`: the states at the
grid nodes. -/
theorem stageData_eq_E (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : stageData E 𝔪 𝔟 ρ m g c k ω i = stageDataE E 𝔪 𝔟 ρ m g (stageCorrE c) k ω i := by
  unfold stageData stageDataE
  rw [stageRoot_eq_E]
  rfl

/-- The single-partition process is the `ℰ`-process for `ℰ = stageCorrE c`: the states before the
joins. -/
theorem stagePre_eq_E (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : stagePre E 𝔪 𝔟 ρ m g c k ω j = stagePreE E 𝔪 𝔟 ρ m g (stageCorrE c) k ω j := by
  unfold stagePre stagePreE
  rw [stagePreRoot_eq_E]
  rfl

end Bridges

section Primed

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The base Hamiltonian of a per-join family: the `ℰ`-base for its total corrections. -/
def stageBase' {Ω κ : Type*} (Y : ℝ) (c : StageCorr' l Ω κ) (ω : Ω) (j : ℕ) :
    Matrix (Site l) (Site l) ℂ :=
  stageBaseE Y (stageCorrE' c) ω j

/-- The roots at the joins of the process of a per-join family. -/
def stagePreRoot' {κ : Type*} (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : Option (Site l → ℂ) :=
  stagePreRootE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω j

/-- The state before join `j` of the process of a per-join family. -/
def stagePre' {κ : Type*} (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : RespData l :=
  stagePreE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω j

/-- The root at the grid node `i` of the process of a per-join family. -/
def stageRoot' {κ : Type*} (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : Option (Site l → ℂ) :=
  stageRootE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω i

/-- The state at the grid node `i` of the process of a per-join family. -/
def stageData' {κ : Type*} (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : RespData l :=
  stageDataE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω i

end Primed

/-- Causality of a test family indexed by the corrections: stage `j` at `ω` reads `ℰ_{j'}(ω)`,
`j' ≤ j`, only. -/
def TestCausalE {Ω : Type*} (T : (ℕ → Ω → Matrix (Site l) (Site l) ℝ) → ℕ → Set Ω) : Prop :=
  ∀ ℰ ℰ' : ℕ → Ω → Matrix (Site l) (Site l) ℝ, ∀ (j : ℕ) (ω : Ω),
    (∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) → (ω ∈ T ℰ j ↔ ω ∈ T ℰ' j)

/-- Causality over per-join families: stage `j` at `ω` reads `cell j'`, `V j'`, `Φ j'`,
`j' ≤ j`, only. -/
def TestCausal' {Ω κ : Type*} (T : StageCorr' l Ω κ → ℕ → Set Ω) : Prop :=
  ∀ c c' : StageCorr' l Ω κ, ∀ (j : ℕ) (ω : Ω),
    (∀ j' ≤ j, c.cell j' = c'.cell j' ∧ c.V j' ω = c'.V j' ω ∧ c.Φ j' ω = c'.Φ j' ω) →
    (ω ∈ T c j ↔ ω ∈ T c' j)

/-- A test family that is causal in the corrections is causal over per-join families. -/
theorem testCausal'_of_E {Ω κ : Type*} {T : (ℕ → Ω → Matrix (Site l) (Site l) ℝ) → ℕ → Set Ω}
    (hT : TestCausalE T) : TestCausal' (fun (c : StageCorr' l Ω κ) j => T (stageCorrE' c) j) := by
  intro c c' j ω h
  refine hT _ _ j ω fun j' hj' => ?_
  obtain ⟨hcell, hV, hΦ⟩ := h j' hj'
  simp only [stageCorrE', hcell, hV, hΦ]

/-! ### The ℰ-tests -/

section TestsE

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The local state of stage `j` at the grid node `i` and the spatial point `Z`: one base step
from the root at `i`, with the base of stage `j`. -/
def stageLocalE (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (Z : Site l → ℝ) : RespData l :=
  baseData (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im (Z, gridTime g i)
    ((baseStep (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) ρ (Z, gridTime g i)
      ((stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i).getD 0)).getD 0)

/-- The observable `X` of stage `j` at the grid node `i` and the point `Z`, read at the state at
`i` and the local state. -/
def stageObsFnE (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ)
    (i : ℕ) (Z : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  X (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (stageLocalE E 𝔪 𝔟 ρ m g ℰ k ω j i Z)

/-- The ordinary conditions at the grid node `i` of the `ℰ`-process: the root exists and the
scalar bounds `OrdScalar` hold under the cap `capB`. -/
def stageOrdE (E 𝔪 𝔟 ρ CP Bs C ϑ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Prop :=
  let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  (stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i).isSome ∧
    OrdScalar (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟
      (Real.log 𝔪) (capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i)) CP C
      (C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ))

/-- The stage tests of stage `j` of the `ℰ`-process up to its stop: bounded draws, the primitives
of the observables in `obs` of size at most `tol`, and the second-order sums of those in
`obsχ` of size at most `tolχ`. -/
def StageTestOKE (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop)
    (obs obsχ : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)) (tol tolχ : ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Prop :=
  let γ := 1 / 𝔪
  let b := k j + stageStop (OK ω) k j
  let F := stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j
  let w : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ)
  (∀ i, k j ≤ i → i < b → i < n → ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) ∧
  (∀ X ∈ obs, ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ b →
    opNorm (gridPrimitive g γ (F X) ω k₁ k₂) ≤ tol) ∧
  ∀ X ∈ obsχ, ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ b → ∀ a a' : Site l,
    ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
      (w i ⬝ᵥ (stageHess (F X i) (gridX g γ i ω) a a' *ᵥ w i) -
        (stageHess (F X i) (gridX g γ i ω) a a').trace)‖ ≤ tolχ

/-- The invariance test of stage `j` of the `ℰ`-process: on every unit time window the primitive
of `kObs` lies between `∓tol` times the reference `refU`. -/
def InvTestOKE (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop) (L₀ tol : ℝ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : Prop :=
  let γ := 1 / 𝔪
  let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  let c₀ := d₀.β / d₀.m
  let b := k j + stageStop (OK ω) k j
  let F := stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j kObs
  ∀ e : ℕ, 1 ≤ e → e ≤ ⌈2 * L₀⌉₊ →
    let r := min (gridTime g (k j) + e) (gridTime g (k (j + 1)))
    ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ b →
      (∀ i ∈ Finset.Ico k₁ k₂, r - 1 ≤ gridTime g i ∧ gridTime g i ≤ r) →
      LoewnerLe ((gridPrimitive g γ F ω k₁ k₂).map Complex.re) (tol • refU d₀.Lap c₀ r) ∧
      LoewnerLe (-(tol • refU d₀.Lap c₀ r)) ((gridPrimitive g γ F ω k₁ k₂).map Complex.re)

/-- The tests of the scalar step at stage `j` of the `ℰ`-process. -/
def scTestsE (E 𝔪 𝔟 aρ CP Bs C ϑ L₀ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let OK := stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k
  {ω | StageTestOKE E 𝔪 𝔟 ρ m g ℰ k OK scObs (scObs ++ [kObs]) (𝔟 ^ (-(dExp / 100)))
      (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j ∧
    InvTestOKE E 𝔪 𝔟 ρ m g ℰ k OK L₀ (𝔟 ^ (-(dExp / 100))) ω j}

/-- The tests of the smoothing step at stage `j` of the `ℰ`-process. -/
def smTestsE (E 𝔪 𝔟 aρ CP Bs C ϑ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  {ω | StageTestOKE E 𝔪 𝔟 ρ m g ℰ k (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k) smObs smObs
      (𝔟 ^ (-(dExp / 100))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}

/-- The tests of the row step at stage `j` of the `ℰ`-process (normalized row observables). -/
def rowTestsE (E 𝔪 𝔟 aρ CP Bs C ϑ : ℝ) (jstar : ℕ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  {ω | StageTestOKE E 𝔪 𝔟 ρ m g ℰ k (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k) (rowObs' 𝔪 Bs 𝔟 m jstar)
      (rowObs' 𝔪 Bs 𝔟 m jstar) (𝔟 ^ (-(dExp / 200))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}

/-- The observables of the single-partition process are those of the `ℰ`-process for
`ℰ = stageCorrE c`. -/
theorem stageObsFn_eq_E (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) :
    stageObsFn E 𝔪 𝔟 ρ m g c k = stageObsFnE E 𝔪 𝔟 ρ m g (stageCorrE c) k := by
  funext ω j X i Z
  simp only [stageObsFn, stageObsFnE, stageLocal, stageLocalE, stageData_eq_E, stageRoot_eq_E]
  rfl

/-- The ordinary conditions of the single-partition process are those of the `ℰ`-process for
`ℰ = stageCorrE c`. -/
theorem stageOrd_eq_E (E 𝔪 𝔟 ρ CP Bs C ϑ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) :
    stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k = stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g (stageCorrE c) k := by
  funext ω i
  simp only [stageOrd, stageOrdE, stageData_eq_E, stageRoot_eq_E]

/-- The smoothing-step tests of the single-partition process are those of the `ℰ`-process for
`ℰ = stageCorrE c`. -/
theorem smTests_eq_E (E 𝔪 𝔟 aρ CP Bs C ϑ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (j : ℕ) :
    smTests E 𝔪 𝔟 aρ CP Bs C ϑ m g k c j = smTestsE E 𝔪 𝔟 aρ CP Bs C ϑ m g k (stageCorrE c) j := by
  simp only [smTests, smTestsE, StageTestOK, StageTestOKE, stageObsFn_eq_E, stageOrd_eq_E]

/-- The row-step tests of the single-partition process are those of the `ℰ`-process for
`ℰ = stageCorrE c`. -/
theorem rowTests_eq_E (E 𝔪 𝔟 aρ CP Bs C ϑ : ℝ) (jstar : ℕ) (m : ℂ) (g : GridNodes n)
    (k : ℕ → ℕ) {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (j : ℕ) :
    rowTests' E 𝔪 𝔟 aρ CP Bs C ϑ jstar m g k c j =
      rowTestsE E 𝔪 𝔟 aρ CP Bs C ϑ jstar m g k (stageCorrE c) j := by
  simp only [rowTests', rowTestsE, StageTestOK, StageTestOKE, stageObsFn_eq_E, stageOrd_eq_E]

end TestsE

/-! ### The one-cell family: the process lemmas transfer to a symmetric `ℰ` -/

/-- One cell, metric `1`, correction `ℰ_j(ω)`. -/
def oneCell {Ω : Type*} (ℰ : ℕ → Ω → Matrix (Site l) (Site l) ℝ) : StageCorr l Ω Unit :=
  ⟨fun _ => (), fun _ _ _ => 1, fun j ω _ => ℰ j ω⟩

/-- For a symmetric `ℰ`, the total correction of the one-cell family is `ℰ`. -/
theorem stageCorrE_oneCell {Ω : Type*} (ℰ : ℕ → Ω → Matrix (Site l) (Site l) ℝ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (j : ℕ) (ω : Ω) : stageCorrE (oneCell ℰ) j ω = ℰ j ω := by
  classical
  have hblk : cellBlock (fun _ : Site l => ()) () (1 : Matrix (Site l) (Site l) ℝ) = 1 := by
    ext x z
    simp [cellBlock]
  have hcfc : cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (1 : Matrix (Site l) (Site l) ℝ) = 1 := by
    rw [← map_one (algebraMap ℝ (Matrix (Site l) (Site l) ℝ)), cfc_algebraMap]
    simp
  have hsym : (1 / 2 : ℝ) • (ℰ j ω + (ℰ j ω)ᵀ) = ℰ j ω := by
    rw [(hs j ω).eq]
    ext x z
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  unfold stageCorrE
  simp only [oneCell, hblk, install, hcfc, one_mul, mul_one, hsym]
  convert Finset.sum_singleton (fun _ : Unit => ℰ j ω) () using 2
  ext u
  simp

section OneCell

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- For a symmetric `ℰ`, the `ℰ`-process is the process of the one-cell family: the states at
the grid nodes. -/
theorem stageDataE_oneCell (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i = stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i := by
  have h : stageCorrE (oneCell ℰ) = ℰ := funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  rw [stageData_eq_E, h]

/-- For a symmetric `ℰ`, the `ℰ`-process is the process of the one-cell family: the states before
the joins. -/
theorem stagePreE_oneCell (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j = stagePre E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j := by
  have h : stageCorrE (oneCell ℰ) = ℰ := funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  rw [stagePre_eq_E, h]

end OneCell

/-! ### The hypotheses (i)–(iv) on an abstract correction sequence -/

section Hyp

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- (i) real symmetric and (ii) adapted: `ℰ_j` is measurable for the past at `k_j`. -/
def CorrAdapted (k : ℕ → ℕ) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) :
    Prop :=
  (∀ j ω, (ℰ j ω).IsSymm) ∧ ∀ j, Measurable[gridPast (k j)] (ℰ j)

/-- (iii) the installed norm bound at the joins `j ≤ N`, conditional on the incoming-state part of
`JumpHyp` (`C_J⁻¹ ≤ y ≤ C_J`, `‖G⁻¹‖ ≤ 𝔟^d`). -/
def CorrNormLe {Ω : Type*} (Pre : Ω → ℕ → RespData l) (ℰ : ℕ → Ω → Matrix (Site l) (Site l) ℝ)
    (𝔟 CJ : ℝ) (N : ℕ) : Prop :=
  ∀ j ω, j ≤ N → (∀ x, CJ⁻¹ ≤ (Pre ω j).y x ∧ (Pre ω j).y x ≤ CJ) →
    OpNormLe (Pre ω j).G⁻¹ (𝔟 ^ dExp) →
    OpNormLe ((ℰ j ω).map Complex.ofReal)
      (1.3 * CJ ^ (1.735 : ℝ) * 𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp) * (Pre ω j).β ^ (0.265 : ℝ))

/-- (iv) the range at the joins `j ≤ N`: `ℰ_j(ω)_{xz} ≠ 0` only at torus distance `≤ C_c ℓ`,
`ℓ = h^{−1/2}` of the incoming state. -/
def CorrRange {Ω : Type*} (Pre : Ω → ℕ → RespData l) (ℰ : ℕ → Ω → Matrix (Site l) (Site l) ℝ)
    (Cc : ℝ) (N : ℕ) : Prop :=
  ∀ j ω, j ≤ N → ∀ x z, ℰ j ω x z ≠ 0 → (torusDist x z : ℝ) ≤ Cc / Real.sqrt (Pre ω j).h

/-- The bundle (i)–(iv) at the incoming states of the ℰ-process. -/
def CorrHyp (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ) (N : ℕ) (CJ Cc : ℝ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) : Prop :=
  CorrAdapted k ℰ ∧ CorrNormLe (stagePreE E 𝔪 𝔟 ρ m g ℰ k) ℰ 𝔟 CJ N ∧
    CorrRange (stagePreE E 𝔪 𝔟 ρ m g ℰ k) ℰ Cc N

/-- (i) for the installed correction of a per-join family -/
theorem stageCorrE'_isSymm {Ω κ : Type*} (c : StageCorr' l Ω κ) (j : ℕ) (ω : Ω) :
    (stageCorrE' c j ω).IsSymm := by
  classical
  have hI : ∀ V Ψ : Matrix (Site l) (Site l) ℝ, Ψᵀ = Ψ → (install V Ψ)ᵀ = install V Ψ := by
    intro V Ψ hΨ
    have hW : (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V)ᵀ = cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V := by
      have h : IsSelfAdjoint (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V) := cfc_predicate _ V
      rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
      exact h.star_eq
    simp only [install, transpose_mul, hW, hΨ, Matrix.mul_assoc]
  change (stageCorrE' c j ω)ᵀ = stageCorrE' c j ω
  unfold stageCorrE'
  rw [transpose_sum]
  refine Finset.sum_congr rfl fun i _ => hI _ _ ?_
  rw [transpose_smul, transpose_add, transpose_transpose, add_comm]

section Meas

/-- Matrices over a σ-compact space form a σ-compact space. -/
private theorem pe_matSigma {m n α : Type*} [Finite m] [Finite n] [TopologicalSpace α]
    [SigmaCompactSpace α] : SigmaCompactSpace (Matrix m n α) :=
  inferInstanceAs (SigmaCompactSpace (m → n → α))

/-- Matrices over a pseudo-metrizable space form a pseudo-metrizable space. -/
private theorem pe_matMetr {m n α : Type*} [Finite m] [Finite n] [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] :
    TopologicalSpace.PseudoMetrizableSpace (Matrix m n α) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (m → n → α))

/-- Matrices over a second-countable space form a second-countable space. -/
private theorem pe_matSecond {m n α : Type*} [Countable m] [Countable n] [TopologicalSpace α]
    [SecondCountableTopology α] : SecondCountableTopology (Matrix m n α) :=
  inferInstanceAs (SecondCountableTopology (m → n → α))

attribute [local instance] pe_matSigma pe_matMetr pe_matSecond

section Install

open Filter Topology Polynomial

/-- Polynomials converging pointwise on `ℝ` to `t ↦ (√t)⁻¹` (which is `0` for `t ≤ 0`). -/
private theorem pe_poly_approx : ∃ p : ℕ → ℝ[X], ∀ t : ℝ,
    Tendsto (fun k => (p k).eval t) atTop (𝓝 (Real.sqrt t)⁻¹) := by
  let f : ℕ → ℝ → ℝ := fun k t =>
    (Real.sqrt (max t (1 / ((k : ℝ) + 1))))⁻¹ * min 1 (max 0 (((k : ℝ) + 1) * t))
  have hf : ∀ k, Continuous (f k) := fun k => by
    have hpos : ∀ t, Real.sqrt (max t (1 / ((k : ℝ) + 1))) ≠ 0 := fun t =>
      (Real.sqrt_pos.2 (lt_max_of_lt_right (by positivity))).ne'
    exact ((Real.continuous_sqrt.comp (continuous_id.max continuous_const)).inv₀ hpos).mul
      (continuous_const.min (continuous_const.max (continuous_const.mul continuous_id)))
  choose p hp using fun k : ℕ => exists_polynomial_near_of_continuousOn
    (-((k : ℝ) + 1)) ((k : ℝ) + 1) (f k) (hf k).continuousOn (1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨p, fun t => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop ⌈|t| + |t|⁻¹⌉₊] with k hk
  have hk' : |t| + |t|⁻¹ ≤ (k : ℝ) + 1 := by
    have h1 := Nat.le_ceil (|t| + |t|⁻¹)
    have h2 : (⌈|t| + |t|⁻¹⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hfk : f k t = (Real.sqrt t)⁻¹ := by
    simp only [f]
    rcases le_or_gt t 0 with ht | ht
    · have hz : max 0 (((k : ℝ) + 1) * t) = 0 :=
        max_eq_left (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity])
      rw [hz, min_eq_right zero_le_one, mul_zero, Real.sqrt_eq_zero'.2 ht, _root_.inv_zero]
    · have h1 : t⁻¹ ≤ (k : ℝ) + 1 := by
        rw [abs_of_pos ht] at hk'
        linarith [inv_pos.2 ht]
      have h2 : 1 / ((k : ℝ) + 1) ≤ t := by
        rw [div_le_iff₀ (by positivity)]
        rw [inv_le_iff_one_le_mul₀' ht] at h1
        linarith
      have h3 : 1 ≤ ((k : ℝ) + 1) * t := by
        rw [div_le_iff₀ (by positivity)] at h2
        linarith
      rw [max_eq_left h2, max_eq_right (by linarith), min_eq_left h3, mul_one]
  have hmem : t ∈ Set.Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1) := by
    have := abs_le.1 (show |t| ≤ (k : ℝ) + 1 by linarith [inv_nonneg.2 (abs_nonneg t)])
    exact ⟨this.1, this.2⟩
  rw [Real.dist_eq, ← hfk]
  exact (hp k t hmem).le

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `V ↦ V^{−1/2}` (the continuous functional calculus of `t ↦ (√t)⁻¹`) is Borel. -/
private theorem pe_cfc_measurable :
    Measurable fun V : Matrix ι ι ℝ => cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V := by
  obtain ⟨p, hp⟩ := pe_poly_approx
  have hH : MeasurableSet {V : Matrix ι ι ℝ | V.IsHermitian} :=
    (isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id).measurableSet
  refine measurable_of_tendsto_metrizable (f := fun k V => cfc (fun t => (p k).eval t) V)
    (fun k => ?_) (tendsto_pi_nhds.2 fun V => ?_)
  · have h : (fun V : Matrix ι ι ℝ => cfc (fun t => (p k).eval t) V) =
        fun V => if V.IsHermitian then aeval V (p k) else 0 := by
      funext V
      split_ifs with hV
      · exact cfc_polynomial (p k) V hV
      · exact cfc_apply_of_not_predicate V hV
    rw [h]
    exact Measurable.ite hH (Polynomial.continuous_aeval _).measurable measurable_const
  · by_cases hV : V.IsHermitian
    · set U : Matrix ι ι ℝ := (hV.eigenvectorUnitary : Matrix ι ι ℝ) with hU
      have e : ∀ g : ℝ → ℝ, cfc g V = U * diagonal (fun i => g (hV.eigenvalues i)) * star U :=
        fun g => by
          rw [hV.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
          rfl
      simp only [e]
      have hc : Continuous fun D : ι → ℝ =>
          (hV.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal D * star (hV.eigenvectorUnitary :
            Matrix ι ι ℝ) :=
        (continuous_const.matrix_mul (continuous_id.matrix_diagonal)).matrix_mul
          continuous_const
      exact (hc.tendsto _).comp (tendsto_pi_nhds.2 fun i => hp _)
    · have h0 : ∀ g : ℝ → ℝ, cfc g V = 0 := fun g => cfc_apply_of_not_predicate V hV
      simp only [h0]
      exact tendsto_const_nhds

/-- The installation `V^{−1/2}ΦV^{−1/2}` of (15.1) [co:metric] is Borel in `(V, Φ)`. -/
private theorem pe_install_measurable :
    Measurable fun q : Matrix ι ι ℝ × Matrix ι ι ℝ => install q.1 q.2 := by
  have hc : Continuous fun r : Matrix ι ι ℝ × Matrix ι ι ℝ => r.1 * r.2 * r.1 :=
    (continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst
  have h1 : Measurable fun r : Matrix ι ι ℝ × Matrix ι ι ℝ => r.1 * r.2 * r.1 := by
    exact hc.measurable
  have h2 := h1.comp ((pe_cfc_measurable (ι := ι)).comp measurable_fst |>.prodMk measurable_snd)
  unfold install
  exact h2

end Install

/-- (ii) for the installed correction of a per-join family (`pj_corrE_measurable`). -/
theorem stageCorrE'_measurable {κ : Type*} (k : ℕ → ℕ)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i))
    (hV : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) (j : ℕ) :
    Measurable[gridPast (k j)] (stageCorrE' c j) := by
  classical
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j)
  have hblock : ∀ i, Measurable fun ω => cellBlock (c.cell j) i (c.V j ω i) := fun i =>
    Measurable.of_eval_matrix _ fun x z => by
      simp only [cellBlock, Matrix.of_apply]
      split_ifs
      · exact (hV j i).eval_matrix
      · exact measurable_const
  have hsym : Continuous fun A : Matrix (Site l) (Site l) ℝ => (1 / 2 : ℝ) • (A + Aᵀ) :=
    (continuous_const_smul _).comp (continuous_id.add continuous_id.matrix_transpose)
  unfold stageCorrE'
  convert Finset.measurable_sum (Finset.univ.image (c.cell j)) fun i _ =>
    pe_install_measurable.comp ((hblock i).prodMk (hsym.measurable.comp (hΦ j i))) using 1
  funext ω
  simp only [Function.comp_apply]

end Meas

/-- The hopping matrix is symmetric. -/
theorem hopping_transpose_eq : (hopping l)ᵀ = hopping l := by
  ext x y
  have h₁ : ∀ e : Site l, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site l, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring

/-- `L = Re C⁻¹` (§15.1) is symmetric at the state (11.1) of a complex symmetric base
`H₀`, at every root field `ν` and every `(Z, s)`. -/
theorem baseData_realL_isSymm (H0 : Matrix (Site l) (Site l) ℂ) (hH : H0ᵀ = H0) (E γ Y : ℝ)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) : (realL (baseData H0 E γ Y p ν)).IsSymm := by
  have hP : (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)ᵀ =
      fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν := by
    simp only [fieldPencil, respHam', transpose_sub, transpose_add, hH, diagonal_transpose,
      transpose_smul, transpose_one]
  have hG : (baseData H0 E γ Y p ν).Gᵀ = (baseData H0 E γ Y p ν).G := by
    simp only [baseData, transpose_smul, transpose_nonsing_inv, hP]
  have hC : (baseData H0 E γ Y p ν).Cᵀ = (baseData H0 E γ Y p ν).C := by
    ext a b
    have h := congrFun (congrFun hG a) b
    simp only [transpose_apply] at h
    simp only [transpose_apply, RespData.C, of_apply, h]
    ring
  have hCi : ((baseData H0 E γ Y p ν).C⁻¹)ᵀ = (baseData H0 E γ Y p ν).C⁻¹ := by
    rw [transpose_nonsing_inv, hC]
  change (realL (baseData H0 E γ Y p ν))ᵀ = realL (baseData H0 E γ Y p ν)
  ext x z
  have h := congrFun (congrFun hCi x) z
  simp only [transpose_apply] at h
  simp only [transpose_apply, realL, of_apply, h]

/-- The premise `L` symmetric of `stageCorrE'_normLe` at the incoming states of the ℰ-process,
for real symmetric corrections -/
theorem stagePreE_realL_isSymm (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (realL (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j)).IsSymm := by
  apply baseData_realL_isSymm
  have hsum : (∑ j' ∈ Finset.range j, ℰ j' ω)ᵀ = ∑ j' ∈ Finset.range j, ℰ j' ω := by
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun j' _ => (hs j' ω).eq
  simp only [stageBaseE, transpose_add, hopping_transpose_eq, transpose_smul, ← transpose_map, hsum]

/-- (i) for a single-partition family, through the constant per-join family. -/
theorem stageCorrE_isSymm' {Ω κ : Type*} (c : StageCorr l Ω κ) (j : ℕ) (ω : Ω) :
    (stageCorrE c j ω).IsSymm :=
  stageCorrE'_isSymm c.toPrime j ω

end Hyp

/-! ### Abstract pieces and the primed steps -/

/-- The pathwise piece of the scalar step for an abstract correction sequence `ℰ`. -/
def ScPathStmtE (aE cg Cg : ℝ) : Prop :=
    0 < aE → 0 < cg → 0 < Cg →
    ∀ CP Bs : ℝ, 0 < CP → 0 < Bs →
    ∀ B₀ DS Ab aρ : ℝ, 31 ≤ B₀ → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∀ Ca Cs Bc : ℝ, 0 < Ca → 0 < Cs → 0 < Bc → ∀ jmax : ℕ,
    ∃ C₀ ϑ₀ : ℝ, 0 < C₀ ∧ 0 < ϑ₀ ∧ ∀ C ϑ : ℝ, C₀ ≤ C → 0 < ϑ → ϑ ≤ ϑ₀ →
    ∀ L₀ : ℝ, 1 ≤ L₀ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
    (∀ j ω, (ℰ j ω).IsSymm) → (∀ j, Measurable[gridPast (k j)] (ℰ j)) →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Δ := C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)
    let s₀ := dExp * Real.log 𝔟
    let K := 𝔪 / m.im
    let A := capA K 𝔟 s₀
    let B := capB Bs K 𝔟 s₀
    let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d₀.β / d₀.m
    let ξ := 𝔟 ^ (-bjExp)
    let Ord : RespData l → ℝ → Prop := fun d s =>
      OrdScalar d d₀ c₀ s m 𝔟 (Real.log 𝔪) (B s) CP C Δ
    let D : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω i => stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i
    let Pre : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω j => stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j
    let Join : GridSpace (Site l) n Ωs → ℕ → Prop := fun ω j =>
      JumpOk (Pre ω j) (ℰ j ω) (tStar 𝔟) ∧ JumpActive (Pre ω j) (D ω (k j)) ξ ∧
      ∀ x, wNorm 4 (Pre ω j).mass (colY (D ω (k j)) x - colY (Pre ω j) x) ≤
          ξ * A (gridTime g (k j)) ∧
        wNorm 4 (D ω (k j)).mass (colY (D ω (k j)) x - colY (Pre ω j) x) ≤
          ξ * A (gridTime g (k j))
    ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), j < N →
      ω ∈ startEvent (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bc jmax m g (k 0) →
      (∀ j' ≤ j, ω ∈ scTestsE E 𝔪 𝔟 aρ CP Bs C ϑ L₀ m g k ℰ j') → (∀ j' ≤ j + 1, Join ω j') →
      (∀ i, k 0 ≤ i → i ≤ k (j + 1) →
        (∀ i', k 0 ≤ i' → i' < i → Ord (D ω i') (gridTime g i')) →
        (∀ j', k j' ≤ i → Ord (Pre ω j') (gridTime g (k j'))) →
        ScalarLines (D ω i) d₀ c₀ (gridTime g i) m 𝔟 Δ) ∧
      ∀ j', 1 ≤ j' → j' ≤ j + 1 →
        (∀ i', k 0 ≤ i' → i' < k j' → Ord (D ω i') (gridTime g i')) →
        (∀ j'' < j', Ord (Pre ω j'') (gridTime g (k j''))) →
        ScalarLines (Pre ω j') d₀ c₀ (gridTime g (k j')) m 𝔟 Δ

/-- The test piece for an abstract correction sequence `ℰ`. -/
def ScTestsStmtE (aE cg Cg : ℝ) : Prop :=
    0 < aE → 0 < cg → 0 < Cg →
    ∀ CP Bs : ℝ, 0 < CP → 0 < Bs →
    ∀ B₀ DS Ab aρ : ℝ, 31 ≤ B₀ → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∀ C ϑ : ℝ, 0 < C → 0 < ϑ → ∀ L₀ : ℝ, 1 ≤ L₀ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
    TestCausalE (fun (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) j =>
      scTestsE E 𝔪 𝔟 aρ CP Bs C ϑ L₀ m g k ℰ j) ∧
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
    (∀ j ω, (ℰ j ω).IsSymm) → (∀ j, Measurable[gridPast (k j)] (ℰ j)) →
    (∀ j < N, MeasurableSet[gridPast (k (j + 1))] (scTestsE E 𝔪 𝔟 aρ CP Bs C ϑ L₀ m g k ℰ j)) ∧
    (∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j))
      (scTestsE E 𝔪 𝔟 aρ CP Bs C ϑ L₀ m g k ℰ j)ᶜ (𝔪 ^ (-DS) / 4))

/-- The test piece for an abstract correction sequence `ℰ`. -/
def SmTestsStmtE (aE cg Cg : ℝ) : Prop :=
    0 < aE → 0 < cg → 0 < Cg →
    ∀ CP Bs : ℝ, 0 < CP → 0 < Bs →
    ∀ B₀ DS Ab aρ : ℝ, 31 ≤ B₀ → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∀ C ϑ : ℝ, 0 < C → 0 < ϑ → ∀ L₀ : ℝ, 1 ≤ L₀ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
    TestCausalE (fun (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) j =>
      smTestsE E 𝔪 𝔟 aρ CP Bs C ϑ m g k ℰ j) ∧
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
    (∀ j ω, (ℰ j ω).IsSymm) → (∀ j, Measurable[gridPast (k j)] (ℰ j)) →
    (∀ j < N, MeasurableSet[gridPast (k (j + 1))] (smTestsE E 𝔪 𝔟 aρ CP Bs C ϑ m g k ℰ j)) ∧
    (∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j))
      (smTestsE E 𝔪 𝔟 aρ CP Bs C ϑ m g k ℰ j)ᶜ (𝔪 ^ (-DS) / 4))

/-- The test piece for an abstract correction sequence `ℰ`. -/
def RowTestsStmtE (aE cg Cg : ℝ) : Prop :=
    0 < aE → 0 < cg → 0 < Cg →
    ∀ CP Bs : ℝ, 0 < CP → 0 < Bs →
    ∀ B₀ DS Ab aρ : ℝ, 31 ≤ B₀ → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∀ jstar : ℕ, ∀ C ϑ : ℝ, 0 < C → 0 < ϑ → ∀ L₀ : ℝ, 1 ≤ L₀ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
    TestCausalE (fun (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) j =>
      rowTestsE E 𝔪 𝔟 aρ CP Bs C ϑ jstar m g k ℰ j) ∧
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
    (∀ j ω, (ℰ j ω).IsSymm) → (∀ j, Measurable[gridPast (k j)] (ℰ j)) →
    (∀ j < N, MeasurableSet[gridPast (k (j + 1))] (rowTestsE E 𝔪 𝔟 aρ CP Bs C ϑ jstar m g k ℰ j)) ∧
    (∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j))
      (rowTestsE E 𝔪 𝔟 aρ CP Bs C ϑ jstar m g k ℰ j)ᶜ (𝔪 ^ (-DS) / 4))

end Anderson2D.Stage
