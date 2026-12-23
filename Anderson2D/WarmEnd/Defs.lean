module

public import Anderson2D.Source.Defs
public import Anderson2D.Regrade.Params
public import Anderson2D.Return.PathDet
public import Anderson2D.Free.Central

/-!
# The end of the warm run: definitions

The states, sources, rates and named statements of §§25.2 and 26.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists Anderson2D.Return
open Anderson2D.Stage Anderson2D.Regrade

noncomputable section

namespace Anderson2D.RLists

section Warm

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- (26.2) [low:B:2], (26.3) [low:B:3] and the pencil bound at one state of the terminal interval.
The constant of the drift insertion, fixed after `L₀`, is absorbed by one more power of the
logarithm. -/
def EndState (d : RespData l) (Cst 𝔪 𝔟 : ℝ) : Prop :=
  SrcRoot d ∧ (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) ∧ OpNormLe (analyticQ d.G d.β) (1 / 2) ∧
    d.J 0 ≤ Cst ∧ MixLe d.mass d.C Cst ∧
    OpNormLe d.Vc (Real.log 𝔪 ^ 2 / Real.sqrt d.m) ∧
    (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ Cst) ∧
    (∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (Cst * 𝔟 ^ (3 * aExp))) ∧
    IsUnit d.C.det ∧ OpNormLe d.C⁻¹ (𝔪 ^ (62 : ℝ))

/-- An incoming source on the sites `p`: support, projection, Gram the identity on the range of
`P`, `‖S‖² ≤ B`, at least `dim` directions. -/
def SrcIn (d : RespData l) (p : Fin kk → Site l) (B dim : ℝ) (q : Src l kk) : Prop :=
  (∀ x, (∀ i, p i ≠ x) → ∀ j, q.1 x j = 0) ∧ IsOrthProj q.2 ∧ q.1 * q.2 = q.1 ∧
    srcGram d q.1 = q.2 ∧ (∀ v : Fin kk → ℝ, ∑ x, (q.1 *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) ∧
    dim ≤ (q.2.rank : ℝ)

/-- The uniform fourth bound `‖RGSv‖⁴_{4,c} ≤ f‖Pv‖⁴` on the whole real sphere. -/
def DirFourth (d : RespData l) (f : ℝ) (q : Src l kk) : Prop :=
  ∀ v : Fin kk → ℝ, Fq d (colVec q.1 v) ≤ f * (∑ j, (q.2 *ᵥ v) j ^ 2) ^ 2

/-- (26.1) [low:B:1]: a source on the sites `p` with Gram the identity, `‖S‖² ≤ C_*²Y` and the
fourth constant `C_*` on the whole real sphere. -/
def WarmEnd (d : RespData l) (p : Fin kk → Site l) (Cw Y dim : ℝ) (q : Src l kk) : Prop :=
  SrcIn d p (Cw ^ 2 * Y) dim q ∧ DirFourth d Cw q

/-- `α = 10⁻⁶` of §26.2. -/
def alExp : ℝ := 1e-6

/-- `z = RGξ`. -/
def dirZ (d : RespData l) (ξ : Site l → ℂ) : Site l → ℂ := (Rmat d * d.G) *ᵥ ξ

/-- The noise `−C[Ξ]z` along the direction `j`. -/
def dirN (d : RespData l) (ξ : Site l → ℂ) (j : Site l) : Site l → ℂ :=
  -((d.C * diagonal (d.ξ j)) *ᵥ dirZ d ξ)

/-- The drift rate `Im zᵀ𝒱z` of `A_v`. -/
def rateA (d : RespData l) (ξ : Site l → ℂ) : ℝ := (dirZ d ξ ⬝ᵥ (d.Vc *ᵥ dirZ d ξ)).im

/-- The bracket rate of `A_v`. -/
def brA (d : RespData l) (ξ : Site l → ℂ) : ℝ :=
  ∑ j, ((dirZ d ξ ⬝ᵥ (diagonal (d.ξ j) *ᵥ dirZ d ξ)).im) ^ 2

/-- The derivative of `F_v` along a direction `b` of `z`. -/
def dirDF (d : RespData l) (z b : Site l → ℂ) : ℝ :=
  ∑ x, 4 * ‖z x‖ ^ 2 * (star (z x) * b x).re / d.mass x

/-- The drift rate of `F_v`: the prefactor `Kβ`, the insertion and the second order term. -/
def rateF (d : RespData l) (ξ : Site l → ℂ) : ℝ :=
  -Fq d ξ + dirDF d (dirZ d ξ) ((d.C * d.Vc) *ᵥ dirZ d ξ) +
    ∑ x, (2 * ‖dirZ d ξ x‖ ^ 2 * (∑ j, ‖dirN d ξ j x‖ ^ 2) +
      ∑ j, (2 * (star (dirZ d ξ x) * dirN d ξ j x).re) ^ 2) / d.mass x

/-- The bracket rate of `F_v`. -/
def brF (d : RespData l) (ξ : Site l → ℂ) : ℝ := ∑ j, dirDF d (dirZ d ξ) (dirN d ξ j) ^ 2

/-- The spectral restriction of §26.2: the directions of the range of `P` with `(R⁻¹S)ᵀ|C|(R⁻¹S) ≤
τ`. -/
def absCut (τ : ℝ) (d : RespData l) (q : Src l kk) : Matrix (Fin kk) (Fin kk) ℝ :=
  q.2 * lowProj τ ((diagonal (jumpRinv d) * q.1)ᵀ * dpow 1 (realL d) *
    (diagonal (jumpRinv d) * q.1))

end Warm

section Run

variable {l : ℕ} [NeZero l] {kk : ℕ} {n : ℕ} {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- (26.8) [low:B:8] on the states `ds 0, …, ds r` of a stage at the elapsed times `t i`. -/
def dirTest (𝔟 Cdir f : ℝ) (ds : ℕ → RespData l) (t : ℕ → ℝ) (q : Src l kk) (r : ℕ) : Prop :=
  ∀ i ≤ r, (∀ v : Fin kk → ℝ, |Rq (ds i) (colVec q.1 v) - ∑ j, (q.2 *ᵥ v) j ^ 2| ≤
      3 * 𝔟 ^ (-alExp) * ∑ j, (q.2 *ᵥ v) j ^ 2) ∧
    DirFourth (ds i) (Real.exp (-(t i / 2)) * f + Cdir) q

/-- (26.7) [low:B:7], (26.8) [low:B:8] on one stage: on every past event a source with the uniform
fourth bound `f ≤ 𝔟^α/2` at the stage start fails (26.8) on states of the terminal interval with
probability at most `𝔪^{−D_*}`. -/
def StageDirStmt : Prop :=
  ∀ Cst : ℝ, 1 ≤ Cst → ∃ Cdir : ℝ, 1 ≤ Cdir ∧
  ∀ CY Ab B₀ aρ L₀ DS : ℝ, 1 ≤ CY → 1 ≤ Ab → 31 ≤ B₀ → 19 ≤ aρ → 1 ≤ L₀ → 0 < DS →
  ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  RunFrame CY Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
  ∀ (κ : Type) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ),
  (∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i)) →
  (∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) →
  ∀ (kk j : ℕ) (q : GridSpace (Site l) n Ωs → Src l kk) (f : ℝ)
    (Hist : Set (GridSpace (Site l) n Ωs)), 1 ≤ kk → (kk : ℝ) ≤ 𝔪 * 𝔟 ^ (-(9e-6 : ℝ)) →
  j < N → Measurable[gridPast (k j)] q → 0 ≤ f → f ≤ 𝔟 ^ alExp / 2 →
  MeasurableSet[gridPast (k j)] Hist →
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let ds : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω i => stageDs E 𝔪 𝔟 ρ m g c k ω j i
  let r := k (j + 1) - k j
  (∀ ω ∈ Hist, IsOrthProj (q ω).2 ∧ (q ω).1 * (q ω).2 = (q ω).1 ∧
    srcGram (ds ω 0) (q ω).1 = (q ω).2 ∧ DirFourth (ds ω 0) f (q ω) ∧
    ∀ v : Fin kk → ℝ, ∑ x, ((q ω).1 *ᵥ v) x ^ 2 ≤ 𝔪 * ∑ i, v i ^ 2) →
  JointFailureBound (gridMeasure P) (gridPast (k j))
    (Hist ∩ {ω | (∀ i ≤ r, EndState (ds ω i) Cst 𝔪 𝔟) ∧
      ¬ dirTest 𝔟 Cdir f (ds ω) (fun i => gridTime g (k j + i) - gridTime g (k j)) (q ω) r})
    (𝔪 ^ (-DS))

/-- §26 for an abstract ordinary run: from the first join `k j₀` in `[51 log 𝔪, 57 log 𝔪]` and an
incoming source of dimension `dim` that reads the corrections at the joins `≤ j₀`, causal tests
with conditional rejection `r₀ + r₁` and after the last correction a past-measurable source with
(26.1) [low:B:1] of dimension `dim − δk`. The start event, the pass events and the rejection `r₀`
are parameters; the bounds (26.2), (26.3) and the join conditions are premises on reached
histories. -/
def TermRunStmt : Prop :=
  ∀ Cst Cin : ℝ, 1 ≤ Cst → 1 ≤ Cin → ∃ Cw : ℝ, 1 ≤ Cw ∧
  ∀ CY Ab C₁ B₀ aρ L₀ r₁ δ : ℝ, 1 ≤ CY → 1 ≤ Ab → 1 ≤ C₁ → 31 ≤ B₀ → 19 ≤ aρ → 1 ≤ L₀ →
    0 < r₁ → 0 < δ →
  ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  RunFrame CY Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
  ∀ j₀ ≤ N, 51 * Real.log 𝔪 ≤ gridTime g (k j₀) → gridTime g (k j₀) ≤ 57 * Real.log 𝔪 →
  ∀ (κ : Type) (kk : ℕ) (p : Fin kk → Site l)
    (Qin : StageCorr' l (GridSpace (Site l) n Ωs) κ → GridSpace (Site l) n Ωs → Src l kk),
  1 ≤ kk → (kk : ℝ) ≤ 𝔪 * 𝔟 ^ (-(9e-6 : ℝ)) →
  SrcCausal (fun c j ω => if j₀ ≤ j then Qin c ω else 0) →
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  ∃ (TS : StageCorr' l (GridSpace (Site l) n Ωs) κ → ℕ → Set (GridSpace (Site l) n Ωs))
    (Q : StageCorr' l (GridSpace (Site l) n Ωs) κ → GridSpace (Site l) n Ωs → Src l kk),
  TestCausal' TS ∧ SrcCausal (fun c j ω => if N ≤ j then Q c ω else 0) ∧
  ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κ,
  (∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i)) →
  (∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) →
  ∀ (Start : Set (GridSpace (Site l) n Ωs)) (Pass : ℕ → Set (GridSpace (Site l) n Ωs))
    (r₀ dim : ℝ), 0 ≤ r₀ →
  (∀ j ≤ N, MeasurableSet[gridPast (k j)] (stageReached Start Pass j)) →
  Measurable[gridPast (k j₀)] (Qin c) →
  (∀ ω ∈ stageReached Start Pass j₀,
    SrcIn (stageData' E 𝔪 𝔟 ρ m g c k ω (k j₀)) p (Cin * m.im) dim (Qin c ω)) →
  (∀ j, j₀ ≤ j → j < N → ∀ ω ∈ stageReached Start Pass (j + 1), ∀ i ≤ k (j + 1) - k j,
    EndState (stageDs E 𝔪 𝔟 ρ m g c k ω j i) Cst 𝔪 𝔟) →
  (∀ j, j₀ < j → j ≤ N → ∀ ω ∈ stageReached Start Pass j,
    SrcJoinOK (stagePre' E 𝔪 𝔟 ρ m g c k ω j) (stageData' E 𝔪 𝔟 ρ m g c k ω (k j)) 𝔟 C₁) →
  (∀ j < N, JointFailureBound (gridMeasure P) (gridPast (k j)) (stageRej Start Pass j) r₀) →
  let Pass' : ℕ → Set (GridSpace (Site l) n Ωs) := fun j => Pass j ∩ TS c j
  (∀ j < N, MeasurableSet[gridPast (k (j + 1))] (TS c j)) ∧ Measurable[gridPast (k N)] (Q c) ∧
  (∀ j < N, JointFailureBound (gridMeasure P) (gridPast (k j)) (stageRej Start Pass' j)
    (r₀ + r₁)) ∧
  ∀ ω ∈ stageReached Start Pass' N,
    WarmEnd (stageData' E 𝔪 𝔟 ρ m g c k ω (k N)) p Cw m.im (dim - δ * kk) (Q c ω)

/-- The data of Proposition 9 [co:jump] with the allowances (14.1), as the central estimates of
§24 export them. -/
def JumpAt (Bs C aEnd bS 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (d : RespData l) (s : ℝ) :
    Prop :=
  let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  let s₀ := dExp * Real.log 𝔟
  Stage.JumpHyp d d₀ (d₀.β / d₀.m) s 𝔪 𝔟 (capA (𝔪 / m.im) 𝔟 s₀ s) (capB Bs (𝔪 / m.im) 𝔟 s₀ s) C
    aEnd bS (capLen 𝔟 s₀ s)

/-- Times increase with the nodes. -/
theorem gridTime_mono (g : GridNodes n) {a b : ℕ} (h : a ≤ b) : gridTime g a ≤ gridTime g b :=
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

end Run

end Anderson2D.RLists
