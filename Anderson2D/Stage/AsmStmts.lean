module

public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Stage.CentralFrame
public import Anderson2D.Stage.Terminal
public import Anderson2D.Stage.CellsJoin
public import Anderson2D.Stage.StartClean

/-!
# The statements of the assembly of Proposition 8

The step units of §14 as one hypothesis, and the statement of Proposition 8 [wa:prop] over per-join
cells. The statements `Asm.L…Unit` are the unit statements of §§14.5–14.9 in the form that the units
prove; they are equal to them by definition.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The increment test of Proposition 8 [wa:prop] on the first clean stage: the potential at the
node `k₀` of the first join is at most `𝔪^{−.4}` at every site. -/
def startPot {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (𝔪 : ℝ)
    (g : GridNodes n) (k₀ : ℕ) : Set (GridSpace (Site l) n Ωs) :=
  {ω | ∀ x, |gridX g (1 / 𝔪) k₀ ω x| ≤ 𝔪 ^ (-(0.4 : ℝ))}

/-- `UnitTailF` with the start event restricted to `startPot`: the tail of the unit that bounds the
Hamiltonian at the joins. -/
def UnitTailPot (U : UnitFrame) (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4)
    (t6 : Tier6) (LineN LineJ : ℝ → LineFn) : Prop :=
  ∃ jstar : ℕ, ∀ L₀ : ℝ, t6.L₀s ≤ L₀ → ∀ (Cs : ℝ) (jmax : ℕ), 0 < Cs → jstar ≤ jmax →
  ∃ C₀ ϑ₀ : ℝ, 0 < C₀ ∧ 0 < ϑ₀ ∧ ∀ C ϑ : ℝ, Tier8.OK ⟨Cs, jmax, C, ϑ⟩ jstar C₀ ϑ₀ →
  let t8 : Tier8 := ⟨Cs, jmax, C, ϑ⟩
  ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  U.frame Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
  ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let s₀ := dExp * Real.log 𝔟
  let Λ := Real.log 𝔪
  let Start : Set (GridSpace (Site l) n Ωs) :=
    U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 𝔟 l E m n Ωs g (k 0) ↑Fam
  ∃ T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs),
  StepTestsE 𝔪 DS P k N (CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc) T ∧
  ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
  CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc ℰ →
  ∀ A B : ℝ → ℝ, CapHyp A B (𝔪 / m.im) 𝔟 s₀ Λ ((t2.Bs + 2) * 𝔟 ^ (-(dExp / 20))) (t2.Bs + 1) 2 →
  let c : Ctx :=
    ⟨𝔪, 𝔟, m.im, l, DS, firstStart g k N (30 * Λ), firstStart g k N (31 * Λ), A, B, E, m⟩
  let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  let c₀ := d₀.β / d₀.m
  StepPathE E 𝔪 𝔟 ρ m g ℰ k N (Start ∩ startPot 𝔪 g (k 0)) (T ℰ) (JoinOK 𝔟 Ab t6.aEnd t6.bS A s₀)
    (ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀ m)
    (LineN (U.delta t8 𝔟 m.im) l t2 t4 t6 t8 c ↑Fam Mo)
    (LineJ (U.delta t8 𝔟 m.im) l t2 t4 t6 t8 c ↑Fam Mo)

namespace Asm

/-- L2-a, the passive diagonals of §14.2 over a frame: for every start constant `C_a` there is
`C_pass ≥ C_a` such that on the stopped bundle `p_{ω,x} ≤ C_pass` at every width, node and incoming
join state. -/
def L2aUnit (U : UnitFrame) : Prop :=
  ∀ Ca : ℝ, 0 < Ca → ∃ Cpass : ℝ, Ca ≤ Cpass ∧ ∀ t2 : Tier2, t2.OK → t2.Ca = Ca →
    t2.Cpass = Cpass →
  ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ t2 _ _ _ _ _ _ _ _ d _ => PassiveDiagLine d t2.Cpass)
    (fun _ _ _ t2 _ _ _ _ _ _ _ _ d _ => PassiveDiagLine d t2.Cpass)

/-- L3-b, the exponential row tests of §14.5, (14.11) [wa:high], (14.12) [wa:decline], (14.13)
[wa:shells], over a frame: `∃ τ`, then `b`, then `δ` after `B₀, D_*, A_b`; `Z_h`, the row and the
fourth row tests at ratio one. The ramp start `ζ₋` is small against `τ` and against the join rate
`a_endκ_w/(1600A_b)`, §14.7. -/
def L3bUnit (U : UnitFrame) : Prop :=
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc →
  ∃ τ b δ : ℝ, 0 < τ ∧ 0 < b ∧ b < 1 ∧ 0 < δ ∧ 3 ^ b - 1 < min 0.01 (τ / 10) ∧
    Ab * (3 * (B₀ + 1) * b + 2 * ((DS + 4) / 2 + B₀ + 1) * (3 ^ b - 1)) < dExp / 10000 ∧
  ∀ t6 : Tier6, t6.OK → t6.τ = τ → t6.bS = b → t6.δR = δ →
  t6.ζm ^ t6.bS < t6.τ / 2 →
    t6.ζm ^ t6.bS * max (t6.δR ^ t6.bS) (max t6.aac t6.ap) < t6.aEnd * kwExp / (6400 * Ab) →
  UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ t6 _ c _ _ _ sF d s => RowLine d c.𝔪 c.side c.DS (capLen c.𝔟 c.s₀ s) t6.δR
      (zetaRamp t6.ζm sF s) t6.bS t6.τ c.j30 s 1)
    (fun _ _ _ _ _ t6 _ c _ _ _ sF d s => RowLine d c.𝔪 c.side c.DS (capLen c.𝔟 c.s₀ s) t6.δR
      (zetaRamp t6.ζm sF s) t6.bS t6.τ c.j30 s 1)

/-- L3-c1, §14.6 first part, (14.14) [wa:trace], (14.15) [wa:active], over a frame: `∃ a_ac`, `L₁
≥ 2` after the row parameters `τ, b, δ`; the active conjugation bounds at the rate `a_acζ^b`, for
a ramp start `ζ₋` small against the join rate `a_endκ_w/(1600A_b)`, §14.7. -/
def L3c1Unit (U : UnitFrame) : Prop :=
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc →
  ∀ τ b δ : ℝ, 0 < τ → 0 < b → b < 1 → 0 < δ →
  ∃ aac L₁ : ℝ, 0 < aac ∧ 2 ≤ L₁ ∧
  ∀ t6 : Tier6, t6.OK → t6.τ = τ → t6.bS = b → t6.δR = δ → t6.aac = aac → t6.L₁ = L₁ →
  t6.ζm ^ t6.bS < t6.τ / 2 →
    t6.ζm ^ t6.bS * max (t6.δR ^ t6.bS) (max t6.aac t6.ap) < t6.aEnd * kwExp / (6400 * Ab) →
  UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ t6 t8 c Fam _ _ sF d s => ActiveConjLine d Fam c.𝔟 t6.aac (zetaRamp t6.ζm sF s)
      t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₁)
    (fun _ _ _ _ _ t6 t8 c Fam _ _ sF d s => ActiveConjLine d Fam c.𝔟 t6.aac (zetaRamp t6.ζm sF s)
      t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₁)

/-- L3-c2, §14.6 second part, (14.16) [wa:tworates], (14.17) [wa:pass4], over a frame:
`∃ L₂ > 16L₁`, then `a_p`, after `τ, b, δ, a_ac, L₁`; the passive conjugation cap `L₂` at the two
rates of `passRate` at every width, for a ramp start `ζ₋` small against the join rate, §14.7. -/
def L3c2Unit (U : UnitFrame) : Prop :=
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc →
  ∀ τ b δ aac L₁ : ℝ, 0 < τ → 0 < b → b < 1 → 0 < δ → 0 < aac → 0 < L₁ →
  ∃ L₂ ap : ℝ, 16 * L₁ < L₂ ∧ 0 < ap ∧ ap ≤ aac ∧
  ∀ t6 : Tier6, t6.OK → t6.τ = τ → t6.bS = b → t6.δR = δ → t6.aac = aac → t6.L₁ = L₁ →
    t6.L₂ = L₂ → t6.ap = ap →
  t6.ζm ^ t6.bS < t6.τ / 2 →
    t6.ζm ^ t6.bS * max (t6.δR ^ t6.bS) (max t6.aac t6.ap) < t6.aEnd * kwExp / (6400 * Ab) →
  UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ t6 t8 c Fam _ _ sF d s => PassConjLine d Fam c.𝔪 c.𝔟 t6.ap
      (zetaRamp t6.ζm sF s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₂)
    (fun _ _ _ _ _ t6 t8 c Fam _ _ sF d s => PassConjLine d Fam c.𝔪 c.𝔟 t6.ap
      (zetaRamp t6.ζm sF s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₂)

/-- L3-d, the restart of §14.7 over a frame: `∃ a_end, ζ₋, a_*, L₀^*` after the row and conjugation
rates, with `ζ₋^b < τ/2` and `ζ₋^b max(δ^b, a_ac, a_p) < a_endκ_w/(6400A_b)`; for every common rate
`t6.aS ≤ a_*`, at every incoming join state the first line of (14.3) [wa:spatial] at `a_end`, and at
every later stage start the restarted row tests at `ζ₋` with ratios below `1/4`. -/
def L3dUnit (U : UnitFrame) : Prop :=
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc →
  ∀ τ b δ aac ap : ℝ, 0 < τ → 0 < b → b < 1 → 0 < δ → 0 < aac → 0 < ap →
  ∃ aEnd ζm aS L₀s : ℝ, 0 < aEnd ∧ 0 < ζm ∧ ζm ≤ 1 ∧
    ζm ^ b < τ / 2 ∧ ζm ^ b * max (δ ^ b) (max aac ap) <
      aEnd * kwExp / (6400 * Ab) ∧
    0 < aS ∧ aS < aEnd ∧ 16 * Real.log (1 / ζm) ≤ L₀s ∧ 2000 * Real.log 16 ≤ L₀s ∧
  ∀ t6 : Tier6, t6.OK → t6.τ = τ → t6.bS = b → t6.δR = δ → t6.aac = aac → t6.ap = ap →
    t6.aEnd = aEnd → t6.ζm = ζm → t6.aS ≤ aS → t6.L₀s = L₀s →
  UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ t6 _ c _ _ _ sF d s => sF = s → c.s₀ < s →
      RowLine d c.𝔪 c.side c.DS (capLen c.𝔟 c.s₀ s) t6.δR (zetaRamp t6.ζm sF s) t6.bS t6.τ
        c.j30 s (1 / 4))
    (fun _ _ _ _ _ t6 t8 c Fam _ _ _ d s =>
      SpatialFirst d Fam t6.aEnd t6.bS (capLen c.𝔟 c.s₀ s) t8.C)

/-- L4-b1, §14.9 first part, (14.18) [wa:pair], (14.19) [wa:bounds], over a frame: `∃ k, δ₁, B'₀` of
the polynomial weights after the fourth-moment parameters `δ_l` of §14.8, and `∃ k, δ₁, B'₀` of the
exponential weight after `a_end`; both pair lines from `31Λ`. -/
def L4b1Unit (U : UnitFrame) : Prop :=
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
  ∀ (K₀ : ℝ) (Cm δl : ℕ → ℝ), 0 < K₀ → (∀ l, 0 < δl l ∧ δl l ≤ 1) →
  ∃ (kP : ℕ → ℕ) (δ₁ B0' : ℕ → ℝ), ∀ v, 200 ≤ kP v ∧ v + 3 < kP v ∧ 0 < δ₁ v ∧ 1 ≤ B0' v ∧
  ∀ t4 : Tier4, t4.OK → t4.K₀ = K₀ → t4.Cm = Cm → t4.δl = δl →
    t4.kP = kP → t4.δ₁ = δ₁ → t4.B0' = B0' →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc →
  ∀ τ b δ aac ap aEnd : ℝ, 0 < b → b < 1 → 0 < aEnd →
  ∃ (kE : ℕ) (δE BE : ℝ), 200 ≤ kE ∧ 0 < δE ∧ δE ^ b < aEnd ∧ 1 ≤ BE ∧
  ∀ t6 : Tier6, t6.OK → t6.τ = τ → t6.bS = b → t6.δR = δ → t6.aac = aac → t6.ap = ap →
    t6.aEnd = aEnd → t6.kE = kE → t6.δE = δE → t6.BE = BE →
  UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ t4 t6 _ c _ Mo _ sF d s => c.j31 ≤ s →
      PairLine d (pairWeightE t6.δE (zetaRamp t6.ζm sF s) t6.bS t6.kE)
        (pairCap t6.BE c.K sF c.j31 s) ∧
      ∀ v : ℕ, v ≤ Mo →
        PairLine d (pairWeightP (t4.δ₁ v) (t4.kP v)) (pairCap (t4.B0' v) c.K sF c.j31 s))
    (fun _ _ _ _ t4 t6 _ c _ Mo _ sF d s => c.j31 ≤ s →
      PairLine d (pairWeightE t6.δE (zetaRamp t6.ζm sF s) t6.bS t6.kE)
        (pairCap t6.BE c.K sF c.j31 s) ∧
      ∀ v : ℕ, v ≤ Mo →
        PairLine d (pairWeightP (t4.δ₁ v) (t4.kP v)) (pairCap (t4.B0' v) c.K sF c.j31 s))

/-- L4-c, the Borel tests and the join inputs over a frame, with the first line of (14.3)
[wa:spatial] at the rate `a_end` at the same incoming state as a premise (the conclusion of §14.7):
`∃ C_g` of (15.17) [co:grid]; at every incoming join state the hypotheses `JumpHyp` of `jump_rest'`
at the rate `a_end` and the local Poincaré inequality, on `startPot`. -/
def L4cUnit (U : UnitFrame) : Prop :=
  ∃ Cgp : ℝ, 0 < Cgp ∧
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  UnitTailPot U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
    (fun _ l _ _ _ t6 t8 c Fam _ _ _ d s =>
      SpatialFirst d Fam t6.aEnd t6.bS (capLen c.𝔟 c.s₀ s) t8.C →
      let d₀ := clData (l := l) c.E (1 / c.𝔪) c.Y (0, 0) (fun _ => c.mf)
      JumpHyp d d₀ (d₀.β / d₀.m) s c.𝔪 c.𝔟 (c.A s) (c.B s) t8.C t6.aEnd t6.bS
        (capLen c.𝔟 c.s₀ s) ∧ LocalPoinc d Cgp)

/-- The eleven step units of §14 over every frame with the record `UnitFrame.OK`: the hypothesis of
the assemblies of Propositions 8 [wa:prop] and 16 [tw:warm]. -/
structure Units : Prop where
  /-- The unit `L2aUnit`. -/
  u2a : FrameGen L2aUnit
  /-- The unit `L2bStmtF`. -/
  u2b : FrameGen L2bStmtF
  /-- The unit `L3aStmtF`. -/
  u3a : FrameGen L3aStmtF
  /-- The unit `L3bUnit`. -/
  u3b : FrameGen L3bUnit
  /-- The unit `L3c1Unit`. -/
  u3c1 : FrameGen L3c1Unit
  /-- The unit `L3c2Unit`. -/
  u3c2 : FrameGen L3c2Unit
  /-- The unit `L3dUnit`. -/
  u3d : FrameGen L3dUnit
  /-- The unit `L4aStmtF`. -/
  u4a : FrameGen L4aStmtF
  /-- The unit `L4b1Unit`. -/
  u4b1 : FrameGen L4b1Unit
  /-- The unit `L4b2StmtF'`. -/
  u4b2 : FrameGen L4b2StmtF'
  /-- The unit `L4cUnit`. -/
  u4c : FrameGen L4cUnit

end Asm

/-- The line exported at the terminal state by the producer. -/
abbrev TermFn : Type := ∀ (l : ℕ) [NeZero l], ℝ → ℂ → RespData l → Prop

/-- The conclusion of Proposition 8 [wa:prop] after `𝔪₀`, over per-join cells: the frame, `∃`
causal tests, and for every adapted allowed `StageCorr'` family with `CellGeom` at every incoming
state the probability of the start, the measurability and the conditional probability of the
rejections, the bounds (14.2) [wa:ordinary] and (14.3) [wa:spatial] at every node and incoming
state of a reached history (at the incoming states also at the rate `a_end` of §14.7), and (14.4)
[wa:terminal] with the line `Extra` at the end. The start event is
`startEvent' ∩ startPot`. -/
def StageTail (aE cg Cg Ca Bc Bs CP Ab : ℝ) (Cm Cv : ℕ → ℝ) (Mo : ℕ) (B₀ DS aρ CF Cc aS aEnd bS
    L₀ Cs : ℝ) (jmax : ℕ) (C ϑ Ag 𝔪₀ : ℝ) (Extra : TermFn) : Prop :=
  ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  StageFrame aE cg Cg Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
  ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
  ∀ (κ : Type),
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let Δ := C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)
  let s₀ := dExp * Real.log 𝔟
  let Λ := Real.log 𝔪
  let A := capA (𝔪 / m.im) 𝔟 s₀
  let B := capB Bs (𝔪 / m.im) 𝔟 s₀
  let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  let c₀ := d₀.β / d₀.m
  let Good : RespData l → ℝ → Prop := fun d s =>
    Ordinary d d₀ c₀ s m 𝔟 Λ (A s) (B s) CP C Δ ∧ SpatialFirst d ↑Fam aS bS (capLen 𝔟 s₀ s) C ∧
    (31 * Λ ≤ s → SpatialLate d aS bS (capLen 𝔟 s₀ s) C ∧ ∀ m' : ℕ, m' ≤ Mo → d.J m' ≤ Cm m')
  let GoodPre : RespData l → ℝ → Prop := fun d s =>
    Good d s ∧ SpatialFirst d ↑Fam aEnd bS (capLen 𝔟 s₀ s) C
  let Term : RespData l → Prop := fun d =>
    SpatialEnd d aS bS 1 C ∧ ∀ v' : ℕ, v' ≤ Mo → TerminalEnd d v' (Cv v')
  let Start : Set (GridSpace (Site l) n Ωs) :=
    startEvent' E 𝔪 𝔟 cg ρ Ca Cs Bc jmax m g (k 0) ∩ startPot 𝔪 g (k 0)
  let GoodSet : StageCorr' l (GridSpace (Site l) n Ωs) κ → ℕ → Set (GridSpace (Site l) n Ωs) :=
    fun c j => {ω |
      (∀ i, k j ≤ i → i ≤ k (j + 1) → (stageRoot' E 𝔪 𝔟 ρ m g c k ω i).isSome ∧
        Good (stageData' E 𝔪 𝔟 ρ m g c k ω i) (gridTime g i)) ∧
      (stagePreRoot' E 𝔪 𝔟 ρ m g c k ω (j + 1)).isSome ∧
      GoodPre (stagePre' E 𝔪 𝔟 ρ m g c k ω (j + 1)) (gridTime g (k (j + 1))) ∧
      (j + 1 = N → Term (stageData' E 𝔪 𝔟 ρ m g c k ω (k N)))}
  ∃ T : StageCorr' l (GridSpace (Site l) n Ωs) κ → ℕ → Set (GridSpace (Site l) n Ωs),
  TestCausal' T ∧
  ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κ,
  (∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i)) →
  (∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) →
  (∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' E 𝔪 𝔟 ρ m g c k ω j)) →
  (∀ j ω, j ≤ N → CellGeom (stagePre' E 𝔪 𝔟 ρ m g c k ω j) (c.cell j) Cc) →
  let Pass : ℕ → Set (GridSpace (Site l) n Ωs) := fun j => GoodSet c j ∩ T c j
  1 - 2 * 𝔪 ^ (-DS) ≤ (gridMeasure P).real (stageReached Start Pass 0) ∧
  (∀ j < N, MeasurableSet[gridPast (k (j + 1))] (T c j)) ∧
  (∀ j ≤ N, MeasurableSet[gridPast (k j)] (stageReached Start Pass j)) ∧
  (∀ j < N, MeasurableSet[gridPast (k (j + 1))] (stageRej Start Pass j)) ∧
  (∀ j < N, stageReached Start Pass (j + 1) =
    stageReached Start Pass j ∩ (stageRej Start Pass j)ᶜ) ∧
  (∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j))
    (stageReached Start Pass j ∩ stageRej Start Pass j) (𝔪 ^ (-DS))) ∧
  (∀ j ≤ N, ∀ ω ∈ stageReached Start Pass j,
    (∀ i, k 0 ≤ i → i ≤ k j → Good (stageData' E 𝔪 𝔟 ρ m g c k ω i) (gridTime g i)) ∧
    ∀ j' ≤ j, GoodPre (stagePre' E 𝔪 𝔟 ρ m g c k ω j') (gridTime g (k j'))) ∧
  ∀ ω ∈ stageReached Start Pass N, Term (stageData' E 𝔪 𝔟 ρ m g c k ω (k N)) ∧
    Extra l 𝔪 m (stageData' E 𝔪 𝔟 ρ m g c k ω (k N))

/-- Proposition 8 [wa:prop] after the constants `C_{m'}, C'_{v'}`: `∀ M_o, B₀, D_*, a_ρ, C_F,
C_c`, `∃ a_*, a_end, b, L₀^*`, `∀ L₀`, `∃ C_s, j_max, C, ϑ, A_g`, then every `δ` with `Q δ`, then
`∃ 𝔪₀`; at the end of a success the line `Extra`. -/
def StageAfter (aE cg Cg Ca Bc Bs CP Ab : ℝ) (Cm Cv : ℕ → ℝ) (Extra : ℕ → ℝ → TermFn)
    (Q : ℝ → Prop) : Prop :=
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc →
  ∃ aS aEnd bS L₀s : ℝ, 0 < aS ∧ aS < aEnd ∧ 0 < bS ∧ bS < 1 ∧ 0 < L₀s ∧
  ∀ L₀ : ℝ, L₀s ≤ L₀ →
  ∃ (Cs : ℝ) (jmax : ℕ) (C ϑ Ag : ℝ), 0 < Cs ∧ 0 < C ∧ 0 < ϑ ∧
  ∀ δ : ℝ, Q δ → ∃ 𝔪₀ : ℝ,
  StageTail aE cg Cg Ca Bc Bs CP Ab Cm Cv Mo B₀ DS aρ CF Cc aS aEnd bS L₀ Cs jmax C ϑ Ag 𝔪₀
    (Extra Mo δ)

/-- The statement of Proposition 8 [wa:prop] over `StageCorr'`: `C_a, B_c, B_*, C_P` first, then
`A_b`, then `C_{m'}, C'_{v'}`, before `M_o, B₀, D_*`. -/
def StageProp'' (aE cg Cg : ℝ) : Prop :=
  ∃ Ca Bc Bs CP : ℝ, 0 < Ca ∧ 0 < Bc ∧ 0 < Bs ∧ 0 < CP ∧
  ∀ Ab : ℝ, 1 ≤ Ab → ∃ Cm Cv : ℕ → ℝ,
  StageAfter aE cg Cg Ca Bc Bs CP Ab Cm Cv (fun _ _ _ _ _ _ _ => True) (fun δ => δ = 1)

/-- The join premise `JoinOK` of the units gives the unsigned `JumpActive` of the premise of the
scalar, smoothing and row pieces. -/
theorem joinOK_join {d d' : RespData l} {𝔟 Ab aEnd bS s₀ s : ℝ} {A : ℝ → ℝ}
    {ℰ : Matrix (Site l) (Site l) ℝ} (h : JoinOK 𝔟 Ab aEnd bS A s₀ d d' ℰ s) :
    JumpOk d ℰ (tStar 𝔟) ∧ JumpActive d d' (𝔟 ^ (-bjExp)) := by
  exact ⟨h.1, jumpActive'_jumpActive h.2.1⟩

end Anderson2D.Stage
