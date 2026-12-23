module

public import Anderson2D.Stage.StepBundle
public import Anderson2D.Stage.RowClean
public import Anderson2D.Stage.Window
public import Anderson2D.Free.Central
public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsCells
public import Anderson2D.Evol.LateSmooth
public import Anderson2D.Evol.LatePrimitive
public import Anderson2D.Evol.Smooth

/-!
# The step units over a frame record

The data and bounds that the step units of §14 read from a frame: they hold for the central frame of
Proposition 8 [wa:prop] and for the transition frame of Proposition 16 [tw:warm]. The twelve unit
statements are stated once, over an abstract frame.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The frame record of Proposition 8 [wa:prop] and §20 [tw:sec] -/

/-- The frame of a realization as a parameter: `(A_b, B₀, L₀, A_g, 𝔪, 𝔟, l, E, m, g, N, k)`. -/
abbrev FrameFn : Type :=
  ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ∀ (l : ℕ) [NeZero l], ℝ → ℂ → ∀ {n : ℕ}, GridNodes n → ℕ →
    (ℕ → ℕ) → Prop

/-- The start event as a parameter of `(A_b, B₀, D_*, a_ρ, C_F)`, the tiers, `𝔪, 𝔟`, the side,
`E, m`, the grid, the first join `k₀` and the family `𝓕`. -/
abbrev StartFn : Type 1 :=
  ℝ → ℝ → ℝ → ℝ → ℝ → Tier2 → Tier6 → Tier8 → ℝ → ℝ → ∀ (l : ℕ) [NeZero l], ℝ → ℂ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)], GridNodes n → ℕ →
      Set (Site l → ℝ) → Set (GridSpace (Site l) n Ωs)

/-- The data that distinguish the frames of Proposition 8 [wa:prop] and of Proposition 16
[tw:warm]: the frame predicate, the start event and the explicit `o(1)` error `Δ(t₈, 𝔟, Y)` of
(14.2) [wa:ordinary]. -/
structure UnitFrame where
  /-- The frame predicate. -/
  frame : FrameFn
  /-- The start event. -/
  start : StartFn
  /-- The error `Δ` of (14.2) as a function of the step-8 tier, `𝔟` and `Y`. -/
  delta : Tier8 → ℝ → ℝ → ℝ

/-- The bounds of the Fourier field R3 at one frequency `ξ`, at the original variance `γ = 1/𝔪`:
`c_f ≤ 1 − Re Q̂₀`, `c_f ≤ 1 + P̂₀`, `c_f min(1, v²)/Y ≤ a₀ ≤ C_f v²/Y` with `v = |ξ|/η`,
`a₀ = 1 − Re P̂₀`, and `a₀ ≥ c_f` for `|ξ| ≥ 𝔪^{−3/4}` (the common weakening of (12.2)
[fr:freq] and (19.3) [ts:freq]). -/
def SymbolBounds (L : ℕ) [NeZero L] (𝔪 E : ℝ) (m : ℂ) (cf Cf : ℝ) (ξ : Site L) : Prop :=
  let z := Anderson2D.PathWarm.freeZ 𝔪 E m
  let v := freqNorm L ξ / z.im
  let a₀ := 1 - (freePhat L (1 / 𝔪) z ξ).re
  cf ≤ 1 - (freeQhat L (1 / 𝔪) z ξ).re ∧ cf ≤ 1 + (freePhat L (1 / 𝔪) z ξ).re ∧
    cf * min 1 (v ^ 2) / m.im ≤ a₀ ∧ a₀ ≤ Cf * v ^ 2 / m.im ∧
    (𝔪 ^ (-(3 / 4 : ℝ)) ≤ freqNorm L ξ → cf ≤ a₀)

/-- The Fourier field R3: `SymbolBounds` at every frequency and the second moment of a lift of a
`P₀` step, `E|X|² ≤ C_f/(Yη²)` (Lemma 3 [fr:gap], last sentence; (19.3) [ts:freq]). -/
def FrameSymbol (L : ℕ) [NeZero L] (𝔪 E : ℝ) (m : ℂ) (cf Cf : ℝ) : Prop :=
  (∀ ξ : Site L, SymbolBounds L 𝔪 E m cf Cf ξ) ∧
    Anderson2D.PathWarm.freeStepVar L (1 / 𝔪) (Anderson2D.PathWarm.freeZ 𝔪 E m) ≤
      Cf / (m.im * (Anderson2D.PathWarm.freeZ 𝔪 E m).im ^ 2)

/-- R1: the base frame (`0 < 𝔟 ≤ 2𝔪`, `𝔪 ≤ 𝔟^{A_b}`, the even side `𝔪^{32} ≤ l ≤ 𝔪^{B₀+1}`,
the free root, the mesh and the stage division) for all large `𝔪`. -/
def UnitFrame.BaseOK (U : UnitFrame) : Prop :=
  ∀ Ab : ℝ, ∃ 𝔪₁ : ℝ, ∀ (B₀ L₀ Ag 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), 𝔪₁ ≤ 𝔪 → U.frame Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
    0 < 𝔟 ∧ 𝔟 ≤ 2 * 𝔪 ∧ 𝔪 ≤ 𝔟 ^ Ab ∧ Even l ∧ 𝔪 ^ 32 ≤ (l : ℝ) ∧
      (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) ∧ FreeRoot l E (1 / 𝔪) m ∧ g.MeshCond ((l : ℝ) ^ 2) Ag ∧
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k

/-- R2: `c₀ ≤ Y ≤ C₀(2 + log 𝔪)` and `|Re m| ≤ C₀` for all large `𝔪`. -/
def UnitFrame.RootOK (U : UnitFrame) (c₀ C₀ : ℝ) : Prop :=
  ∀ Ab : ℝ, ∃ 𝔪₁ : ℝ, ∀ (B₀ L₀ Ag 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), 𝔪₁ ≤ 𝔪 → U.frame Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
    c₀ ≤ m.im ∧ m.im ≤ C₀ * (2 + Real.log 𝔪) ∧ |m.re| ≤ C₀

/-- R3: the Fourier field `FrameSymbol` with constants `c_f, C_f` for all large `𝔪`. -/
def UnitFrame.SymbolOK (U : UnitFrame) (cf Cf : ℝ) : Prop :=
  ∀ Ab : ℝ, ∃ 𝔪₁ : ℝ, ∀ (B₀ L₀ Ag 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), 𝔪₁ ≤ 𝔪 → U.frame Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
    FrameSymbol l 𝔪 E m cf Cf

/-- R4: the start event lies in the start tests and the clean tests (constant `c_g`) on
`g|k₀`. -/
def UnitFrame.StartOK (U : UnitFrame) (cg : ℝ) : Prop :=
  ∀ (Ab B₀ DS aρ CF : ℝ) (t2 : Tier2) (t6 : Tier6) (t8 : Tier8) (𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l]
    (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (g : GridNodes n) (k₀ : ℕ) (Fam : Set (Site l → ℝ)),
    U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 𝔟 l E m n Ωs g k₀ Fam ⊆
      truncSpace k₀ ⁻¹' (startTests (Ωs := truncΩ Ωs k₀) E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) t8.jmax m
          (truncNodes g k₀) ∩
        cleanTests (Ωs := truncΩ Ωs k₀) E 𝔪 𝔟 cg (((l : ℝ) ^ 2) ^ (-aρ)) t8.jmax m
          (truncNodes g k₀))

/-- R5: `0 ≤ Δ ≤ ε` for `𝔪 ≥ 𝔪₁(t₈, ε, A_b)`. -/
def UnitFrame.DeltaOK (U : UnitFrame) : Prop :=
  ∀ t8 : Tier8, 0 < t8.ϑ → 0 < t8.C → ∀ ε : ℝ, 0 < ε → ∀ Ab : ℝ, ∃ 𝔪₁ : ℝ,
    ∀ (B₀ L₀ Ag 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (g : GridNodes n) (N : ℕ)
      (k : ℕ → ℕ), 𝔪₁ ≤ 𝔪 → U.frame Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
      0 ≤ U.delta t8 𝔟 m.im ∧ U.delta t8 𝔟 m.im ≤ ε

/-- R6: on the start event, `p_{ω,x} ≤ C_a` (the start constant `t₂.C_a`) at every width
`ω ≥ 1` at the state before the first join ((13.6) [cl:passive]; (19.5) [ts:width]). -/
def UnitFrame.PassOK (U : UnitFrame) : Prop :=
  ∀ Ab : ℝ, ∃ 𝔪₁ : ℝ, ∀ (B₀ DS aρ CF : ℝ) (t2 : Tier2) (t6 : Tier6) (t8 : Tier8)
    (L₀ Ag 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ)
    (Fam : Set (Site l → ℝ)), t2.OK → 𝔪₁ ≤ 𝔪 → U.frame Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
    ∀ ω ∈ U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 𝔟 l E m n Ωs g (k 0) Fam,
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
      PassiveDiagLine (stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω 0) t2.Ca

/-- The record `UnitFrame.OK` that the step units read (R1–R6): every field is one conjunct, so
that the record grows by conjuncts and each producer is assembled from one lemma per field. -/
def UnitFrame.OK (U : UnitFrame) (c₀ C₀ cf Cf cg : ℝ) : Prop :=
  U.BaseOK ∧ U.RootOK c₀ C₀ ∧ U.SymbolOK cf Cf ∧ U.StartOK cg ∧ U.DeltaOK ∧ U.PassOK

/-- The stopped provisional bundle `ProvBundle` with the error `Δ` as a parameter. -/
def ProvBundleF (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8) (c : Ctx) (Δ : ℝ)
    (Fam : Set (Site l → ℝ)) (Mo : ℕ) (d₀ : RespData l) (c₀ : ℝ) (m : ℂ)
    (dF : RespData l) (sF : ℝ) (d : RespData l) (s : ℝ) : Prop :=
  let R := capLen c.𝔟 c.s₀ s
  let ζ := zetaRamp t6.ζm sF s
  Ordinary d d₀ c₀ s m c.𝔟 c.Λ (c.A s) (c.B s) t2.CP t8.C Δ ∧
    SpatialFirst d Fam t6.aS t6.bS R t8.C ∧
    (31 * c.Λ ≤ s → SpatialLate d t6.aS t6.bS R t8.C ∧ ∀ m' : ℕ, m' ≤ Mo → d.J m' ≤ t4.Cm m') ∧
    PassiveDiagLine d t2.Cpass ∧
    FixedRatioLine dF d c.𝔟 (c.A sF ^ 2) 1 c.vlo c.vhi ∧
    DisplLine d R t4.K₀ t4.n₀ 1 ∧
    RowLine d c.𝔪 c.side c.DS R t6.δR ζ t6.bS t6.τ c.j30 s 1 ∧
    ActiveConjLine d Fam c.𝔟 t6.aac ζ t6.bS R t8.C t6.L₁ ∧
    PassConjLine d Fam c.𝔪 c.𝔟 t6.ap ζ t6.bS R t8.C t6.L₂ ∧
    (c.j30 ≤ s → FourthLine d t4.δl (fourthMax t4 Mo) (rowB4 c.𝔪 c.j30 s) 1) ∧
    (c.j31 ≤ s → PairLine d (pairWeightE t6.δE ζ t6.bS t6.kE) (pairCap t6.BE c.K sF c.j31 s) ∧
      ∀ v : ℕ, v ≤ Mo →
        PairLine d (pairWeightP (t4.δ₁ v) (t4.kP v)) (pairCap (t4.B0' v) c.K sF c.j31 s))

/-- The common tail of a step unit, with the frame, the start event and `Δ` of a `UnitFrame`; a line
receives `Δ` as its first argument. -/
def UnitTailF (U : UnitFrame) (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4)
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
  StepPathE E 𝔪 𝔟 ρ m g ℰ k N Start (T ℰ) (JoinOK 𝔟 Ab t6.aEnd t6.bS A s₀)
    (ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀ m)
    (LineN (U.delta t8 𝔟 m.im) l t2 t4 t6 t8 c ↑Fam Mo)
    (LineJ (U.delta t8 𝔟 m.im) l t2 t4 t6 t8 c ↑Fam Mo)

/-- `UnitTailF` with the two cap-relative start margins of L2-b and L2-c after `CapHyp`: M2,
`A(s₀)⁴ ≤ 16K𝔟^{−d/250}` with `K = 𝔪/Y`, as a premise; M1, the fixed-shift ratios at most `1/2`
against `A(s₀)²` at the state before the first join, as a restriction of the start event. -/
def UnitTailMF (U : UnitFrame) (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4)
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
  A s₀ ^ 4 ≤ 16 * (𝔪 / m.im) * 𝔟 ^ (-(dExp / 250)) →
  let c : Ctx :=
    ⟨𝔪, 𝔟, m.im, l, DS, firstStart g k N (30 * Λ), firstStart g k N (31 * Λ), A, B, E, m⟩
  let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  let c₀ := d₀.β / d₀.m
  let M1 : Set (GridSpace (Site l) n Ωs) :=
    {ω | FixedRatioLine (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) 𝔟
      (A s₀ ^ 2) (1 / 2) c.vlo c.vhi}
  StepPathE E 𝔪 𝔟 ρ m g ℰ k N (Start ∩ M1) (T ℰ) (JoinOK 𝔟 Ab t6.aEnd t6.bS A s₀)
    (ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀ m)
    (LineN (U.delta t8 𝔟 m.im) l t2 t4 t6 t8 c ↑Fam Mo)
    (LineJ (U.delta t8 𝔟 m.im) l t2 t4 t6 t8 c ↑Fam Mo)

/-- The central frame of Proposition 8 [wa:prop]: `StageFrame`, `startEvent'` and
`Δ = CY^{−.15} + 𝔟^{−ϑ}`. -/
def centralFrame (aE cg Cg : ℝ) : UnitFrame where
  frame := StageFrame aE cg Cg
  start := fun _ _ _ aρ _ t2 _ t8 𝔪 𝔟 l _ E m _ _ _ g k₀ _ =>
    startEvent' E 𝔪 𝔟 cg (((l : ℝ) ^ 2) ^ (-aρ)) t2.Ca t8.Cs t2.Bc t8.jmax m g k₀
  delta := fun t8 𝔟 Y => t8.C * Y ^ (-(0.15 : ℝ)) + 𝔟 ^ (-t8.ϑ)

/-! ### The step units of §14 -/

/-- L2-b, the fixed shifts of §14.3, (14.8) [wa:fixed], (14.9) [wa:hs], over a frame: for
`C_P ≥ C_P^{(2b)}`, the two mixed bounds of (14.2) [wa:ordinary] and the fixed-shift ratios at most
one against the frozen stage start. -/
def L2bStmtF (U : UnitFrame) : Prop :=
  ∃ CPb : ℝ, 0 < CPb ∧ ∀ t2 : Tier2, t2.OK → CPb ≤ t2.CP →
  ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  UnitTailMF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ t2 _ _ _ c _ _ dF sF d s => MixedLines d c.𝔟 (c.A s) t2.CP ∧
      FixedRatioLine dF d c.𝔟 (c.A sF ^ 2) 1 c.vlo c.vhi)
    (fun _ _ _ t2 _ _ _ c _ _ dF sF d s => MixedLines d c.𝔟 (c.A s) t2.CP ∧
      FixedRatioLine dF d c.𝔟 (c.A sF ^ 2) 1 c.vlo c.vhi)

/-- L3-a, the displacement (14.10) [wa:displacement] over a frame: `∃ n₀, K₀` after `A_b`; `X_j ≤ 1`
at the nodes and `X_j ≤ 1/5` at the incoming join states. -/
def L3aStmtF (U : UnitFrame) : Prop :=
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
  ∃ (n₀ : ℕ) (K₀ : ℝ), 1 ≤ n₀ ∧ 0 < K₀ ∧ ∀ t4 : Tier4, t4.OK → t4.n₀ = n₀ → t4.K₀ = K₀ →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ t4 _ _ c _ _ _ _ d s => DisplLine d (capLen c.𝔟 c.s₀ s) t4.K₀ t4.n₀ 1)
    (fun _ _ _ _ t4 _ _ c _ _ _ _ d s => DisplLine d (capLen c.𝔟 c.s₀ s) t4.K₀ t4.n₀ (1 / 5))

/-- L4-a, the fourth moments of §14.8 over a frame: `∃ δ_l, C_{m'} = C_J + 2δ_l^{−4l}` after `K₀`;
from `j₀` the fourth tests at ratio one (`1/4` at the joins), from `31Λ` the bounds
`J_{m'} ≤ C_{m'}`. -/
def L4aStmtF (U : UnitFrame) : Prop :=
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab → ∀ K₀ : ℝ, 0 < K₀ →
  ∃ δl Cm : ℕ → ℝ, (∀ l, 0 < δl l ∧ δl l ≤ 1) ∧
    (∀ m' : ℕ, Cm m' =
      t2.Bs + 1 + 2 * δl (max 100 ((m' + 1) / 2)) ^ (-(4 * max 100 ((m' + 1) / 2) : ℤ))) ∧
  ∀ t4 : Tier4, t4.OK → t4.K₀ = K₀ → t4.δl = δl → t4.Cm = Cm →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ t4 _ _ c _ Mo _ _ d s =>
      (c.j30 ≤ s → FourthLine d t4.δl (fourthMax t4 Mo) (rowB4 c.𝔪 c.j30 s) 1) ∧
      (c.j31 ≤ s → ∀ m' : ℕ, m' ≤ Mo → d.J m' ≤ t4.Cm m'))
    (fun _ _ _ _ t4 _ _ c _ Mo _ _ d s =>
      (c.j30 ≤ s → FourthLine d t4.δl (fourthMax t4 Mo) (rowB4 c.𝔪 c.j30 s) (1 / 4)) ∧
      (c.j31 ≤ s → ∀ m' : ℕ, m' ≤ Mo → d.J m' ≤ t4.Cm m'))

/-! ### Bridges -/

/-- The pathwise piece is antitone in the start event. -/
theorem stepPathE_mono {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ} {N : ℕ}
    {Start Start' : Set (GridSpace (Site l) n Ωs)} {T : ℕ → Set (GridSpace (Site l) n Ωs)}
    {Jn : RespData l → RespData l → Matrix (Site l) (Site l) ℝ → ℝ → Prop}
    {Prov LineN LineJ : RespData l → ℝ → RespData l → ℝ → Prop} (hS : Start' ⊆ Start)
    (h : StepPathE E 𝔪 𝔟 ρ m g ℰ k N Start T Jn Prov LineN LineJ) :
    StepPathE E 𝔪 𝔟 ρ m g ℰ k N Start' T Jn Prov LineN LineJ := by
  exact fun ω j hj hω => h ω j hj (hS hω)

/-- The tail without the start margins gives the tail with them. -/
theorem unitTailMF_of_F {U : UnitFrame} {Ab B₀ DS aρ CF Cc : ℝ} {Mo : ℕ} {t2 : Tier2}
    {t4 : Tier4} {t6 : Tier6} {LineN LineJ : ℝ → LineFn}
    (h : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6 LineN LineJ) :
    UnitTailMF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6 LineN LineJ := by
  obtain ⟨js, h⟩ := h
  refine ⟨js, fun L₀ hL Cs jmax hCs hj => ?_⟩
  obtain ⟨C₀, ϑ₀, h1, h2, h⟩ := h L₀ hL Cs jmax hCs hj
  refine ⟨C₀, ϑ₀, h1, h2, fun C ϑ hok => ?_⟩
  obtain ⟨Ag, 𝔪₀, h⟩ := h C ϑ hok
  refine ⟨Ag, 𝔪₀, fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam hFam => ?_⟩
  obtain ⟨T, hT, h⟩ := h 𝔪 𝔟 h𝔪 l E m n Ωs P g N k hfr Fam hFam
  exact ⟨T, hT, fun ℰ hℰ A B hAB _ => stepPathE_mono Set.inter_subset_left (h ℰ hℰ A B hAB)⟩

/-- A statement about every frame with the record `UnitFrame.OK` at positive constants. -/
def FrameGen (S : UnitFrame → Prop) : Prop :=
  ∀ (U : UnitFrame) (c₀ C₀ cf Cf cg : ℝ), 0 < c₀ → 0 < C₀ → 0 < cf → 0 < Cf → 0 < cg →
    U.OK c₀ C₀ cf Cf cg → S U

/-- R3 is exactly the transition pair (19.3) [ts:freq]: `TsGapAux ∧ TsGapOrig`. -/
theorem frameSymbol_iff_ts (L : ℕ) [NeZero L] (𝔪 E : ℝ) (m : ℂ) (c C : ℝ) :
    FrameSymbol L 𝔪 E m c C ↔
      Anderson2D.PathWarm.TsGapAux L 𝔪 E m c ∧ Anderson2D.PathWarm.TsGapOrig L 𝔪 E m c C := by
  constructor
  · rintro ⟨h, hv⟩
    exact ⟨fun ξ => ⟨(h ξ).1, (h ξ).2.1⟩,
      ⟨fun ξ => ⟨(h ξ).2.2.2.2, (h ξ).2.2.1, (h ξ).2.2.2.1⟩, hv⟩⟩
  · rintro ⟨ha, ho, hv⟩
    exact ⟨fun ξ => ⟨(ha ξ).1, (ha ξ).2, (ho ξ).2.1, (ho ξ).2.2, (ho ξ).1⟩, hv⟩

end Anderson2D.Stage
