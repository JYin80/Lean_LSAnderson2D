module

public import AndersonEdge.Stage.Process
public import AndersonEdge.Warm.EdgeDefs
public import AndersonEdge.Warm.FreeSymbol
public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Stage.BorelJoin
public import Anderson2D.Stage.ScalarNode

/-!
# The step units of the warm stage over a frame record with its own variance (§17.3–§18.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

section

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The deterministic frame of one realization: `𝔪, 𝔟, Y = Im m`, the side `l`, the failure
exponent `D_*`, the first stage starts after `30Λ` and `31Λ`, the allowances `A, B`, the energy `E`
and the free root `m`. -/
structure Ctx where
  /-- The scale `𝔪`. -/
  𝔪 : ℝ
  /-- The variance `γ`. -/
  γ : ℝ
  /-- The scale `𝔟`. -/
  𝔟 : ℝ
  /-- `Y = Im m`. -/
  Y : ℝ
  /-- The side `l` of the torus. -/
  side : ℝ
  /-- The failure exponent `D_*`. -/
  DS : ℝ
  /-- The first stage start at or after `30Λ`. -/
  j30 : ℝ
  /-- The first stage start at or after `31Λ`. -/
  j31 : ℝ
  /-- The allowance `A`. -/
  A : ℝ → ℝ
  /-- The allowance `B`. -/
  B : ℝ → ℝ
  /-- The energy `E`. -/
  E : ℝ
  /-- The free root `m`. -/
  mf : ℂ

/-- `Λ = log 𝔪`. -/
def Ctx.Λ (c : Ctx) : ℝ := Real.log c.𝔪

/-- `K = 𝔪/Y`. -/
def Ctx.K (c : Ctx) : ℝ := c.𝔪 / c.Y

/-- `s₀ = d log 𝔟`. -/
def Ctx.s₀ (c : Ctx) : ℝ := dExp * Real.log c.𝔟

/-- The lowest dyadic shift `β_{s_w}/2` of §18.1 [sub:closure-1]. -/
def Ctx.vlo (c : Ctx) : ℝ := c.Y ^ 2 * remVar c.γ (60 * c.Λ) / 2

/-- The highest dyadic shift `𝔪^{199}/γ` of §18.1 [sub:closure-1] (beyond twice the polynomial
bound of the conjugated `C⁻¹` of §18.2 [inw:12.2]). -/
def Ctx.vhi (c : Ctx) : ℝ := c.𝔪 ^ (199 : ℝ) / c.γ

/-- The type of a unit line: at the frozen stage start `(d_F, s_F)`, the state `(d, s)`. -/
abbrev LineFn : Type :=
  ∀ (l : ℕ) [NeZero l], Tier2 → Tier4 → Tier6 → Tier8 → Ctx → Set (Site l → ℝ) → ℕ →
    RespData l → ℝ → RespData l → ℝ → Prop

/-- The pathwise piece of a step unit (deterministic): on the start event `Start`, the unit's tests
of the stages so far and the joins, if the provisional bundle `Prov` held at every earlier node and
join (the stop of the warm stage), then the unit's line `LineN` holds at the node and `LineJ` at
the incoming state of every join `1 ≤ j' ≤ j + 1`. The frozen stage start of node `i` is the state
at `k_{lastJoin i}`. -/
def StepPathE (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (N : ℕ)
    (Start : Set (GridSpace (Site l) n Ωs)) (T : ℕ → Set (GridSpace (Site l) n Ωs))
    (Jn : RespData l → RespData l → Matrix (Site l) (Site l) ℝ → ℝ → Prop)
    (Prov LineN LineJ : RespData l → ℝ → RespData l → ℝ → Prop) : Prop :=
  let D : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω i => stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i
  let Pre : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω j => stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j
  let t : ℕ → ℝ := fun i => gridTime g i
  let fz : ℕ → ℕ := fun i => k (lastJoin k i)
  ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), j < N → ω ∈ Start → (∀ j' ≤ j, ω ∈ T j') →
    (∀ j' ≤ j + 1, Jn (Pre ω j') (D ω (k j')) (ℰ j' ω) (t (k j'))) →
    (∀ i, k 0 ≤ i → i ≤ k (j + 1) →
      (∀ i', k 0 ≤ i' → i' < i → Prov (D ω (fz i')) (t (fz i')) (D ω i') (t i')) →
      (∀ j', k j' ≤ i → Prov (D ω (fz (k j' - 1))) (t (fz (k j' - 1))) (Pre ω j') (t (k j'))) →
      LineN (D ω (fz i)) (t (fz i)) (D ω i) (t i)) ∧
    ∀ j', 1 ≤ j' → j' ≤ j + 1 →
      (∀ i', k 0 ≤ i' → i' < k j' → Prov (D ω (fz i')) (t (fz i')) (D ω i') (t i')) →
      (∀ j'' < j', Prov (D ω (fz (k j'' - 1))) (t (fz (k j'' - 1))) (Pre ω j'') (t (k j''))) →
      LineJ (D ω (fz (k j' - 1))) (t (fz (k j' - 1))) (Pre ω j') (t (k j'))

end

/-- The frame of a realization as a parameter: `(A_b, B₀, L₀, A_g, 𝔪, γ, 𝔟, l, E, m, g, N, k)`. -/
abbrev FrameFn : Type :=
  ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ∀ (l : ℕ) [NeZero l], ℝ → ℂ → ∀ {n : ℕ}, GridNodes n → ℕ →
    (ℕ → ℕ) → Prop

/-- The start event as a parameter of `(A_b, B₀, D_*, a_ρ, C_F)`, the tiers, `𝔪, γ, 𝔟`, the side,
`E, m`, the grid, the first join `k₀` and the family `𝓕`. -/
abbrev StartFn : Type 1 :=
  ℝ → ℝ → ℝ → ℝ → ℝ → Tier2 → Tier6 → Tier8 → ℝ → ℝ → ℝ → ∀ (l : ℕ) [NeZero l], ℝ → ℂ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)], GridNodes n → ℕ →
      Set (Site l → ℝ) → Set (GridSpace (Site l) n Ωs)

/-- The data of a frame of the warm stage: the frame predicate, the start event and the explicit
`o(1)` error `Δ(t₈, 𝔟, Y)` of `Ordinary`. -/
structure UnitFrame where
  /-- The frame predicate. -/
  frame : FrameFn
  /-- The start event. -/
  start : StartFn
  /-- The error `Δ` of `Ordinary` as a function of the step-8 tier, `𝔟` and `Y`. -/
  delta : Tier8 → ℝ → ℝ → ℝ

/-- R1: the base frame (`BasePt`, the mesh and the stage division) for all large `𝔪`. -/
def UnitFrame.BaseOK (U : UnitFrame) : Prop :=
  ∀ Ab : ℝ, ∃ 𝔪₁ : ℝ, ∀ (B₀ L₀ Ag 𝔪 γ 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), 𝔪₁ ≤ 𝔪 → U.frame Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k →
    BasePt Ab B₀ 𝔪 γ 𝔟 l E m ∧ g.MeshCond ((l : ℝ) ^ 2) Ag ∧
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k

/-- R2: the root bounds `RootPt` for all large `𝔪`. -/
def UnitFrame.RootOK (U : UnitFrame) (c₀ C₀ : ℝ) : Prop :=
  ∀ Ab : ℝ, ∃ 𝔪₁ : ℝ, ∀ (B₀ L₀ Ag 𝔪 γ 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), 𝔪₁ ≤ 𝔪 → U.frame Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k →
    RootPt c₀ C₀ 𝔪 m

/-- R3: the Fourier field `FrameSymbol` with constants `c_f, C_f` for all large `𝔪`. -/
def UnitFrame.SymbolOK (U : UnitFrame) (cf Cf : ℝ) : Prop :=
  ∀ Ab : ℝ, ∃ 𝔪₁ : ℝ, ∀ (B₀ L₀ Ag 𝔪 γ 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), 𝔪₁ ≤ 𝔪 → U.frame Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k →
    FrameSymbol l 𝔪 γ E m cf Cf

/-- R4: the start event lies in the start tests and the clean tests (constant `c_g`) on `g|k₀`. -/
def UnitFrame.StartOK (U : UnitFrame) (cg : ℝ) : Prop :=
  ∀ (Ab B₀ DS aρ CF : ℝ) (t2 : Tier2) (t6 : Tier6) (t8 : Tier8) (𝔪 γ 𝔟 : ℝ) (l : ℕ) [NeZero l]
    (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (g : GridNodes n) (k₀ : ℕ) (Fam : Set (Site l → ℝ)),
    U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 γ 𝔟 l E m n Ωs g k₀ Fam ⊆
      truncSpace k₀ ⁻¹' (startTests (Ωs := truncΩ Ωs k₀) E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) t8.jmax m
          (truncNodes g k₀) ∩
        cleanTests (Ωs := truncΩ Ωs k₀) E 𝔪 γ 𝔟 cg (((l : ℝ) ^ 2) ^ (-aρ)) t8.jmax m
          (truncNodes g k₀))

/-- R5: `0 ≤ Δ ≤ ε` for `𝔪 ≥ 𝔪₁(t₈, ε, A_b)`. -/
def UnitFrame.DeltaOK (U : UnitFrame) : Prop :=
  ∀ t8 : Tier8, 0 < t8.ϑ → 0 < t8.C → ∀ ε : ℝ, 0 < ε → ∀ Ab : ℝ, ∃ 𝔪₁ : ℝ,
    ∀ (B₀ L₀ Ag 𝔪 γ 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (g : GridNodes n) (N : ℕ)
      (k : ℕ → ℕ), 𝔪₁ ≤ 𝔪 → U.frame Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k →
      0 ≤ U.delta t8 𝔟 m.im ∧ U.delta t8 𝔟 m.im ≤ ε

/-- R6: on the start event, `p_{ω,x} ≤ C_a` (the start constant `t₂.C_a`) at every width `ω ≥ 1` at
the state before the first join (`PassiveDiagLine`). -/
def UnitFrame.PassOK (U : UnitFrame) : Prop :=
  ∀ Ab : ℝ, ∃ 𝔪₁ : ℝ, ∀ (B₀ DS aρ CF : ℝ) (t2 : Tier2) (t6 : Tier6) (t8 : Tier8)
    (L₀ Ag 𝔪 γ 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ)
    (Fam : Set (Site l → ℝ)), t2.OK → 𝔪₁ ≤ 𝔪 → U.frame Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k →
    ∀ ω ∈ U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 γ 𝔟 l E m n Ωs g (k 0) Fam,
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
      PassiveDiagLine (stagePreE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω 0) t2.Ca

/-- The conjugated passive bound for weights of bounded slope: for every width `ω ≥ 1` and every
real `φ` on the sites with `|φ(x) − φ(z)| ≤ q|x − z|`, `‖e^φ ωC_ω e^{−φ}‖ ≤ C`. -/
def PassiveSlopeLine (d : RespData l) (q C : ℝ) : Prop :=
  ∀ w : ℝ, 1 ≤ w → ∀ φ : Site l → ℝ, (∀ x z, |φ x - φ z| ≤ q * torusDist x z) →
    OpNormLe (diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) * ((w : ℂ) • passiveC d.C w) *
      diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ))) C

/-- R7: on the start event, at the state before the first join, the conjugated passive bound of
§18.2 [inw:12.2] for every weight whose slope per bond is at most `𝔟^{−3d/4}√h`, with a constant
`C_sp` chosen with `c₀, C₀, c_f, C_f`. -/
def UnitFrame.SlopeOK (U : UnitFrame) (Csp : ℝ) : Prop :=
  ∀ Ab : ℝ, ∃ 𝔪₁ : ℝ, ∀ (B₀ DS aρ CF : ℝ) (t2 : Tier2) (t6 : Tier6) (t8 : Tier8)
    (L₀ Ag 𝔪 γ 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ)
    (Fam : Set (Site l → ℝ)), t2.OK → 𝔪₁ ≤ 𝔪 → U.frame Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k →
    ∀ ω ∈ U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 γ 𝔟 l E m n Ωs g (k 0) Fam,
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
      let d := stagePreE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω 0
      PassiveSlopeLine d (𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h) Csp

/-- The record `UnitFrame.OK` that the step units read (R1–R7): every field is one conjunct, so
that the record grows by conjuncts and each producer is assembled from one lemma per field. -/
def UnitFrame.OK (U : UnitFrame) (c₀ C₀ cf Cf cg Csp : ℝ) : Prop :=
  U.BaseOK ∧ U.RootOK c₀ C₀ ∧ U.SymbolOK cf Cf ∧ U.StartOK cg ∧ U.DeltaOK ∧ U.PassOK ∧
    U.SlopeOK Csp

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

/-- The common tail of a step unit, with the frame, the start event and `Δ` of a `UnitFrame`; a
line receives `Δ` as its first argument. -/
def UnitTailF (U : UnitFrame) (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4)
    (t6 : Tier6) (LineN LineJ : ℝ → LineFn) : Prop :=
  ∃ jstar : ℕ, ∀ L₀ : ℝ, t6.L₀s ≤ L₀ → ∀ (Cs : ℝ) (jmax : ℕ), 0 < Cs → jstar ≤ jmax →
  ∃ C₀ ϑ₀ : ℝ, 0 < C₀ ∧ 0 < ϑ₀ ∧ ∀ C ϑ : ℝ, Tier8.OK ⟨Cs, jmax, C, ϑ⟩ jstar C₀ ϑ₀ →
  let t8 : Tier8 := ⟨Cs, jmax, C, ϑ⟩
  ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 γ 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  U.frame Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k →
  ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let s₀ := dExp * Real.log 𝔟
  let Λ := Real.log 𝔪
  let Start : Set (GridSpace (Site l) n Ωs) :=
    U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 γ 𝔟 l E m n Ωs g (k 0) ↑Fam
  ∃ T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs),
  StepTestsE 𝔪 DS P k N (CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc) T ∧
  ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
  CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc ℰ →
  ∀ A B : ℝ → ℝ, CapHyp A B (𝔪 / m.im) 𝔟 s₀ Λ ((t2.Bs + 2) * 𝔟 ^ (-(dExp / 20))) (t2.Bs + 1) 2 →
  let c : Ctx :=
    ⟨𝔪, γ, 𝔟, m.im, l, DS, firstStart g k N (30 * Λ), firstStart g k N (31 * Λ), A, B, E, m⟩
  let d₀ := clData E 𝔪 γ m.im (0, 0) (fun _ => m)
  let c₀ := d₀.β / d₀.m
  StepPathE E 𝔪 γ 𝔟 ρ m g ℰ k N Start (T ℰ) (JoinOK 𝔟 Ab t6.aEnd t6.bS A s₀)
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
  ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 γ 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  U.frame Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k →
  ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let s₀ := dExp * Real.log 𝔟
  let Λ := Real.log 𝔪
  let Start : Set (GridSpace (Site l) n Ωs) :=
    U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 γ 𝔟 l E m n Ωs g (k 0) ↑Fam
  ∃ T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs),
  StepTestsE 𝔪 DS P k N (CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc) T ∧
  ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
  CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc ℰ →
  ∀ A B : ℝ → ℝ, CapHyp A B (𝔪 / m.im) 𝔟 s₀ Λ ((t2.Bs + 2) * 𝔟 ^ (-(dExp / 20))) (t2.Bs + 1) 2 →
  A s₀ ^ 4 ≤ 16 * (𝔪 / m.im) * 𝔟 ^ (-(dExp / 250)) →
  let c : Ctx :=
    ⟨𝔪, γ, 𝔟, m.im, l, DS, firstStart g k N (30 * Λ), firstStart g k N (31 * Λ), A, B, E, m⟩
  let d₀ := clData E 𝔪 γ m.im (0, 0) (fun _ => m)
  let c₀ := d₀.β / d₀.m
  let M1 : Set (GridSpace (Site l) n Ωs) :=
    {ω | FixedRatioLine (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0) (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0) 𝔟
      (A s₀ ^ 2) (1 / 2) c.vlo c.vhi}
  StepPathE E 𝔪 γ 𝔟 ρ m g ℰ k N (Start ∩ M1) (T ℰ) (JoinOK 𝔟 Ab t6.aEnd t6.bS A s₀)
    (ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀ m)
    (LineN (U.delta t8 𝔟 m.im) l t2 t4 t6 t8 c ↑Fam Mo)
    (LineJ (U.delta t8 𝔟 m.im) l t2 t4 t6 t8 c ↑Fam Mo)

/-- L2-b, the fixed shifts of §18.3 [sec:mixture], `FixedRatioLine`, `MixedLines`, over a frame:
for `C_P ≥ C_P^{(2b)}`, the two mixed bounds of `Ordinary` and the fixed-shift ratios at most one
against the frozen stage start. -/
def L2bUnit (U : UnitFrame) : Prop :=
  ∃ CPb : ℝ, 0 < CPb ∧ ∀ t2 : Tier2, t2.OK → CPb ≤ t2.CP →
  ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  UnitTailMF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ t2 _ _ _ c _ _ dF sF d s => MixedLines d c.𝔟 (c.A s) t2.CP ∧
      FixedRatioLine dF d c.𝔟 (c.A sF ^ 2) 1 c.vlo c.vhi)
    (fun _ _ _ t2 _ _ _ c _ _ dF sF d s => MixedLines d c.𝔟 (c.A s) t2.CP ∧
      FixedRatioLine dF d c.𝔟 (c.A sF ^ 2) 1 c.vlo c.vhi)

/-- L3-a, the displacement `DisplLine` over a frame: `∃ n₀, K₀` after `A_b`; `X_j ≤ 1` at the nodes
and `X_j ≤ 1/5` at the incoming join states. -/
def L3aUnit (U : UnitFrame) : Prop :=
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
  ∃ (n₀ : ℕ) (K₀ : ℝ), 1 ≤ n₀ ∧ 0 < K₀ ∧ ∀ t4 : Tier4, t4.OK → t4.n₀ = n₀ → t4.K₀ = K₀ →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ t4 _ _ c _ _ _ _ d s => DisplLine d (capLen c.𝔟 c.s₀ s) t4.K₀ t4.n₀ 1)
    (fun _ _ _ _ t4 _ _ c _ _ _ _ d s => DisplLine d (capLen c.𝔟 c.s₀ s) t4.K₀ t4.n₀ (1 / 5))

/-- L4-a, the fourth moments of §17.4 [sub:warm-4] over a frame: `∃ δ_l, C_{m'} = C_J + 2δ_l^{−4l}`
after `K₀`; from `j₀` the fourth tests at ratio one (`1/4` at the joins), from `31Λ` the bounds
`J_{m'} ≤ C_{m'}`. -/
def L4aUnit (U : UnitFrame) : Prop :=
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

/-- The pathwise piece is antitone in the start event. -/
theorem stepPathE_mono {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ} {N : ℕ}
    {Start Start' : Set (GridSpace (Site l) n Ωs)} {T : ℕ → Set (GridSpace (Site l) n Ωs)}
    {Jn : RespData l → RespData l → Matrix (Site l) (Site l) ℝ → ℝ → Prop}
    {Prov LineN LineJ : RespData l → ℝ → RespData l → ℝ → Prop} (hS : Start' ⊆ Start)
    (h : StepPathE E 𝔪 γ 𝔟 ρ m g ℰ k N Start T Jn Prov LineN LineJ) :
    StepPathE E 𝔪 γ 𝔟 ρ m g ℰ k N Start' T Jn Prov LineN LineJ := by
  intro ω j hj hω
  exact h ω j hj (hS hω)

/-- The tail without the start margins gives the tail with them. -/
theorem unitTailMF_of_F {U : UnitFrame} {Ab B₀ DS aρ CF Cc : ℝ} {Mo : ℕ} {t2 : Tier2}
    {t4 : Tier4} {t6 : Tier6} {LineN LineJ : ℝ → LineFn}
    (h : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6 LineN LineJ) :
    UnitTailMF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6 LineN LineJ := by
  obtain ⟨jstar, h⟩ := h
  refine ⟨jstar, fun L₀ hL₀ Cs jmax hCs hj => ?_⟩
  obtain ⟨C₀, ϑ₀, hC₀, hϑ₀, h⟩ := h L₀ hL₀ Cs jmax hCs hj
  refine ⟨C₀, ϑ₀, hC₀, hϑ₀, fun C ϑ ht8 => ?_⟩
  obtain ⟨Ag, 𝔪₀, h⟩ := h C ϑ ht8
  refine ⟨Ag, 𝔪₀, fun 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hU Fam hFam => ?_⟩
  obtain ⟨T, hT, h⟩ := h 𝔪 γ 𝔟 h𝔪 l E m n Ωs P g N k hU Fam hFam
  exact ⟨T, hT, fun ℰ hℰ A B hAB _ => stepPathE_mono Set.inter_subset_left (h ℰ hℰ A B hAB)⟩

/-- The increment test of the warm stage on the first clean stage: the potential at the node `k₀`
of the first join is at most `𝔪^{−.4}` at every site. -/
def startPot {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (𝔪 γ : ℝ)
    (g : GridNodes n) (k₀ : ℕ) : Set (GridSpace (Site l) n Ωs) :=
  {ω | ∀ x, |gridX g γ k₀ ω x| ≤ 𝔪 ^ (-(0.4 : ℝ))}

/-- `UnitTailF` with the start event restricted to `startPot`: the tail of the unit that bounds the
Hamiltonian at the joins. -/
def UnitTailPot (U : UnitFrame) (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4)
    (t6 : Tier6) (LineN LineJ : ℝ → LineFn) : Prop :=
  ∃ jstar : ℕ, ∀ L₀ : ℝ, t6.L₀s ≤ L₀ → ∀ (Cs : ℝ) (jmax : ℕ), 0 < Cs → jstar ≤ jmax →
  ∃ C₀ ϑ₀ : ℝ, 0 < C₀ ∧ 0 < ϑ₀ ∧ ∀ C ϑ : ℝ, Tier8.OK ⟨Cs, jmax, C, ϑ⟩ jstar C₀ ϑ₀ →
  let t8 : Tier8 := ⟨Cs, jmax, C, ϑ⟩
  ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 γ 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  U.frame Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k →
  ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let s₀ := dExp * Real.log 𝔟
  let Λ := Real.log 𝔪
  let Start : Set (GridSpace (Site l) n Ωs) :=
    U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 γ 𝔟 l E m n Ωs g (k 0) ↑Fam
  ∃ T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs),
  StepTestsE 𝔪 DS P k N (CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc) T ∧
  ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
  CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc ℰ →
  ∀ A B : ℝ → ℝ, CapHyp A B (𝔪 / m.im) 𝔟 s₀ Λ ((t2.Bs + 2) * 𝔟 ^ (-(dExp / 20))) (t2.Bs + 1) 2 →
  let c : Ctx :=
    ⟨𝔪, γ, 𝔟, m.im, l, DS, firstStart g k N (30 * Λ), firstStart g k N (31 * Λ), A, B, E, m⟩
  let d₀ := clData E 𝔪 γ m.im (0, 0) (fun _ => m)
  let c₀ := d₀.β / d₀.m
  StepPathE E 𝔪 γ 𝔟 ρ m g ℰ k N (Start ∩ startPot 𝔪 γ g (k 0)) (T ℰ)
      (JoinOK 𝔟 Ab t6.aEnd t6.bS A s₀)
    (ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀ m)
    (LineN (U.delta t8 𝔟 m.im) l t2 t4 t6 t8 c ↑Fam Mo)
    (LineJ (U.delta t8 𝔟 m.im) l t2 t4 t6 t8 c ↑Fam Mo)

/-- L2-a, the passive diagonals of §18.1 [sub:closure-1] over a frame: for every start constant
`C_a` there is `C_pass ≥ C_a` such that on the stopped bundle `p_{ω,x} ≤ C_pass` at every width,
node and incoming join state. -/
def L2aUnit (U : UnitFrame) : Prop :=
  ∀ Ca : ℝ, 0 < Ca → ∃ Cpass : ℝ, Ca ≤ Cpass ∧ ∀ t2 : Tier2, t2.OK → t2.Ca = Ca →
    t2.Cpass = Cpass →
  ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ t2 _ _ _ _ _ _ _ _ d _ => PassiveDiagLine d t2.Cpass)
    (fun _ _ _ t2 _ _ _ _ _ _ _ _ d _ => PassiveDiagLine d t2.Cpass)

/-- L3-b, the exponential row tests of §18.2 [inw:12.2], (18.1) [eq:W19], over a frame: `∃ τ`, then
`b`, then `δ` after `B₀, D_*, A_b`; `Z_h`, the row and the fourth row tests at ratio one. The ramp
start `ζ₋` is small against `τ` and against the join rate `a_endκ_w/(1600A_b)`, §18.2 [inw:12.2].
-/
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

/-- L3-c1, §18.2 [inw:12.2] first part, `ActiveConjLine`, over a frame: `∃ a_ac`, `L₁ ≥ 2` after
the row parameters `τ, b, δ`; the active conjugation bounds at the rate `a_acζ^b`, for a ramp start
`ζ₋` small against the join rate `a_endκ_w/(1600A_b)`, §18.2 [inw:12.2]. -/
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

/-- L3-c2, §18.2 [inw:12.2] second part, (18.2) [eq:W22], over a frame: `∃ L₂ > 16L₁`, then `a_p`,
after `τ, b, δ, a_ac, L₁`; the passive conjugation cap `L₂` at the two rates of `passRate` at every
width, for a ramp start `ζ₋` small against the join rate, §18.2 [inw:12.2]. -/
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

/-- L3-d, the restart of §18.2 [inw:12.2] over a frame: `∃ a_end, ζ₋, a_*, L₀^*` after the row and
conjugation rates, with `ζ₋^b < τ/2` and `ζ₋^b max(δ^b, a_ac, a_p) < a_endκ_w/(6400A_b)`; for every
common rate `t6.aS ≤ a_*`, at every incoming join state the first line of `SpatialFirst` at
`a_end`, and at every later stage start the restarted row tests at `ζ₋` with ratios below `1/4`. -/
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

/-- L4-b1, §18.3 [sec:mixture] first part, (18.3) [eq:W12], over a frame: `∃ k, δ₁, B'₀` of the
polynomial weights after the fourth-moment parameters `δ_l` of §17.4 [sub:warm-4], and
`∃ k, δ₁, B'₀` of the exponential weight after `a_end`; both pair lines from `31Λ`. -/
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

/-- L4-b2, §18.3 [sec:mixture] second part, (18.3) [eq:W12], over a frame: `∃ C'_{v'}` after
`k, δ₁, B'₀`; at the final window time the third line of `SpatialFirst` and the second line of
`TerminalEnd` for `v' ≤ M_o`. The common rate `a_*` is at most the rate `δ₁^b` of the exponential
pair weight and at most the join rate `a_endκ_w/(1600A_b)` (§18.2 [inw:12.2], end). -/
def L4b2Unit (U : UnitFrame) : Prop :=
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
  ∀ (K₀ : ℝ) (Cm : ℕ → ℝ) (kP : ℕ → ℕ) (δ₁ B0' : ℕ → ℝ), 0 < K₀ →
  ∃ Cv : ℕ → ℝ, (∀ v, 0 < Cv v) ∧
  ∀ t4 : Tier4, t4.OK → t4.K₀ = K₀ → t4.Cm = Cm → t4.kP = kP → t4.δ₁ = δ₁ → t4.B0' = B0' →
    t4.Cv = Cv →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  t6.aS ≤ t6.δE ^ t6.bS → t6.aS ≤ t6.aEnd * kwExp / (1600 * Ab) →
  UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ t4 t6 t8 c _ Mo _ _ d s => 60 * c.Λ ≤ s →
      SpatialEnd d t6.aS t6.bS 1 t8.C ∧ ∀ v' : ℕ, v' ≤ Mo → TerminalEnd d v' (t4.Cv v'))
    (fun _ _ _ _ t4 t6 t8 c _ Mo _ _ d s => 60 * c.Λ ≤ s →
      SpatialEnd d t6.aS t6.bS 1 t8.C ∧ ∀ v' : ℕ, v' ≤ Mo → TerminalEnd d v' (t4.Cv v'))

/-- The bounds at an incoming join state `d` that the correction `ℰ` of a join needs (§18.2
[inw:12.2]): the field `‖ν‖ ≤ C(2 + log 𝔪)`, `‖Q‖ ≤ 1/2`, the lower form bound against the
reference state `d₀`, the allowances, the mixed norms, the spatial bound, `‖G⁻¹‖ ≤ 𝔟^{dExp}`, and
the scales `h^{−1/2} ≤ l`, `β⁻¹ ≤ l²`, `𝔪^{32} ≤ l` of the torus. -/
def JumpHyp (d d₀ : RespData l) (c₀ s 𝔪 𝔟 A B C aS bS R : ℝ) : Prop :=
  (∀ x, ‖d.ν x‖ ≤ C * (2 + Real.log 𝔪) ∧ C⁻¹ ≤ d.y x ∧ d.y x ≤ C) ∧
  OpNormLe (analyticQ d.G d.β) (1 / 2) ∧ LoewnerLe ((1 / 2 : ℝ) • refL d₀.Lap c₀ s) d.Lap ∧
  d.J 0 ≤ C * B ∧ B ≤ C * A ^ 4 ∧ MixLe d.mass d.C (C * A ^ 2) ∧
  (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ C) ∧
  (∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (C * 𝔟 ^ kwExp * A ^ 2)) ∧
  SpatialFirst d distFam aS bS R C ∧
  IsUnit d.G.det ∧ OpNormLe d.G⁻¹ (𝔟 ^ dExp) ∧
  C⁻¹ ≤ 𝔪 / d.m ∧ 𝔪 / d.m ≤ C * Real.log 𝔪 ∧
  1 / Real.sqrt d.h ≤ l ∧ 1 / d.β ≤ (l : ℝ) ^ 2 ∧ 𝔪 ^ 32 ≤ (l : ℝ)

/-- L4-c, the Borel tests and the join inputs over a frame, with the first line of `SpatialFirst`
at the rate `a_end` at the same incoming state as a premise (the conclusion of §18.2 [inw:12.2]):
`∃ C_g` of `LocalPoinc`; at every incoming join state the hypotheses `JumpHyp` of `jump_rest'` at
the rate `a_end` and the local Poincaré inequality, on `startPot`. -/
def L4cUnit (U : UnitFrame) : Prop :=
  ∃ Cgp : ℝ, 0 < Cgp ∧
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  UnitTailPot U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
    (fun _ l _ _ _ t6 t8 c Fam _ _ _ d s =>
      SpatialFirst d Fam t6.aEnd t6.bS (capLen c.𝔟 c.s₀ s) t8.C →
      let d₀ := clData (l := l) c.E c.𝔪 c.γ c.Y (0, 0) (fun _ => c.mf)
      JumpHyp d d₀ (d₀.β / d₀.m) s c.𝔪 c.𝔟 (c.A s) (c.B s) t8.C t6.aEnd t6.bS
        (capLen c.𝔟 c.s₀ s) ∧ LocalPoinc d Cgp)

/-- A statement about every frame with the record `UnitFrame.OK` at positive constants. -/
def FrameGen (S : UnitFrame → Prop) : Prop :=
  ∀ (U : UnitFrame) (c₀ C₀ cf Cf cg Csp : ℝ), 0 < c₀ → 0 < C₀ → 0 < cf → 0 < Cf → 0 < cg →
    0 < Csp → U.OK c₀ C₀ cf Cf cg Csp → S U

/-- The eleven step units of §18 [sec:warm-widths] over every frame with the record `UnitFrame.OK`:
the hypothesis of the assemblies of the warm stage. -/
structure Units : Prop where
  /-- The unit `L2aUnit`. -/
  u2a : FrameGen L2aUnit
  /-- The unit `L2bUnit`. -/
  u2b : FrameGen L2bUnit
  /-- The unit `L3aUnit`. -/
  u3a : FrameGen L3aUnit
  /-- The unit `L3bUnit`. -/
  u3b : FrameGen L3bUnit
  /-- The unit `L3c1Unit`. -/
  u3c1 : FrameGen L3c1Unit
  /-- The unit `L3c2Unit`. -/
  u3c2 : FrameGen L3c2Unit
  /-- The unit `L3dUnit`. -/
  u3d : FrameGen L3dUnit
  /-- The unit `L4aUnit`. -/
  u4a : FrameGen L4aUnit
  /-- The unit `L4b1Unit`. -/
  u4b1 : FrameGen L4b1Unit
  /-- The unit `L4b2Unit`. -/
  u4b2 : FrameGen L4b2Unit
  /-- The unit `L4cUnit`. -/
  u4c : FrameGen L4cUnit

end AndersonEdge
