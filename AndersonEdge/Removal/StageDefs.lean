module

public import AndersonEdge.Removal.Basic
public import Anderson2D.Profiles.GridLines
public import Anderson2D.Profiles.TerminalTerms
public import Anderson2D.Profiles.CentroidTerms
public import Anderson2D.Profiles.MiddleRows
public import Anderson2D.Profiles.MovingThreshold
public import Anderson2D.Profiles.ScoreErrors
public import Anderson2D.Profiles.Halving
public import Anderson2D.Profiles.MovingEnergyStep
public import Anderson2D.Profiles.SmallEnergy

/-!
# Observables and statements of the removal process

The observables of §§54–56 for an arbitrary law, and the inputs of the threshold estimate of
§54.5 as statements.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### The initial observable (§55.2 [sub:entropy-2]) -/

/-- `𝓑₀ = V⁻¹ E Σ_{ik} W_{ik}(0) u_0(r_{ik})` of §55.2 [sub:entropy-2], with
`r_{ik} = ‖X_i − X_k‖`. -/
def Removal.initB (e : Removal) (ψ b : ℝ → ℝ) : ℝ :=
  ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, ∑ i, ∑ k, scatW (e.initial w) i k *
    profU ψ (b 0) ‖siteVec e.N i - siteVec e.N k‖ ∂e.law

/-! ### The retained variation and its time integrals (§55.1 [sub:entropy-1]) -/

/-- `F_l^*` of §55.1 [sub:entropy-1] at the state `S`: the sphere variation `Z_l` over the rows with
`e_i ≥ 𝓑^{−100} R_l²`, `R_l = 2^l`. -/
def Removal.retainF (e : Removal) (Bs : ℝ) (l : ℕ) (S : Matrix (Site e.N) (Site e.N) ℂ) (x :
    ℝ × ℝ) : ℝ :=
  testZ (scatW S) (Finset.univ.filter fun i => Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ l) ^ 2 ≤ e.physE S i)
    l x

/-- `J_l^*(s_j) = ∫_0^{s_j} F_l^*` of §55.1 [sub:entropy-1] on the grid prefix `[0, s_j]`. -/
def Removal.retainJ (e : Removal) {ng : ℕ} (gr : GridNodes ng) (Bs : ℝ) (l : ℕ) (ω :
    e.GridΩ ng) (j : ℕ)
    (x : ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.range j, clockStep gr k * e.retainF Bs l (e.nodeS ω k) x

/-- `D_l^{int}(s_j) = ∫_0^{s_j} P_l ∗ d_•` of §55.1 [sub:entropy-1] on the grid prefix, as a
left-point node sum. -/
def Removal.retainD (e : Removal) {ng : ℕ} (gr : GridNodes ng) (l : ℕ) (ω : e.GridΩ ng) (j :
    ℕ) (x : ℝ × ℝ) : ℝ :=
  ∑ i ∈ Finset.range j, clockStep gr i *
    ∑ r, kerP e.N l x (siteEmb r) * rowEn (scatW (e.nodeS ω i)) (siteVec e.N) r

/-! ### The smoothed fields and their excess (§56 [sec:decay], §56.1 [sub:decay-1]) -/

/-- `A_n(s_j, y) = (g_n * J_n^*(s_j))(y)` of §56 [sec:decay], `g_n = λ_{𝓑^{G₀} R_n}`. -/
def Removal.retainA (e : Removal) {ng : ℕ} (gr : GridNodes ng) (Bs G₀ : ℝ) (n : ℕ) (ω :
    e.GridΩ ng) (j : ℕ)
    (y : ℝ × ℝ) : ℝ :=
  ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x) * e.retainJ gr Bs n ω j x

/-- `⟨(A_n(s_j) − H)_+⟩` of §56.1 [sub:decay-1]. -/
def Removal.retainExcess (e : Removal) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr :
    GridNodes ng) (Bs G₀ : ℝ)
    (n j : ℕ) (H : ℝ) : ℝ :=
  e.cAvg hν gr (fun _ => Set.univ) fun y ω => max 0 (e.retainA gr Bs G₀ n ω j y - H)

/-- `⟨A_n(s_j)⟩` of §56.1 [sub:decay-1]. -/
def Removal.retainMean (e : Removal) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr :
    GridNodes ng) (Bs G₀ : ℝ)
    (n j : ℕ) : ℝ :=
  e.cAvg hν gr (fun _ => Set.univ) fun y ω => e.retainA gr Bs G₀ n ω j y

/-! ### The maximal process of the spherical test (§55.1 [sub:entropy-1]) -/

/-- `U_l` of §55.1 [sub:entropy-1] at node `j`: the maximum over the nodes `i ≤ j` of
`(|M_l(i)| − J_l^*(i)/2 − 𝓑^{−100} D_l^{int}(i)/2)_+`, with `M_l` the compensated process of
`Q_l(x)`. -/
def Removal.sphereU (e : Removal) {ng : ℕ} (gr : GridNodes ng) (Bs : ℝ) (l : ℕ) (ω :
    e.GridΩ ng) (j : ℕ)
    (x : ℝ × ℝ) : ℝ :=
  (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one fun i =>
    max 0 (|e.gridMart gr (fun _ ω' A y => testQ (scatW (e.state ω'.1 A y)) l x) i ω| -
      e.retainJ gr Bs l ω i x / 2 - Bs ^ (-100 : ℝ) * e.retainD gr l ω i x / 2)

/-! ### The step data and the stage observables (§56.1 [sub:decay-1],
§56.2 [sub:decay-2], §56.4 [sub:decay-4]) -/

/-- The step data of §56.2 [sub:decay-2]: `κ = Σ_{i<j_t} (s_{i+1} − s_i)·(law ⊗
δ_{s_i})`, the event `𝒜`, `ε_f = 𝓑^{−2}` and the node state (the identity off the samples with
nonnegative strengths, a null set of the law). -/
def moveStep (e : Removal) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (jt m : ℕ) (Bs D Z : ℝ) (b₀ : ℝ → ℝ)
    (g : ℝ × ℝ → ℝ) : FSData where
  N := e.N
  m := m
  Ω := e.GridΩ ng
  κ := ∑ i ∈ Finset.range jt,
    ENNReal.ofReal (clockStep gr i) • (e.gridLaw hν gr).prod (Measure.dirac (clockTime gr i))
  ev := {q | q.1.1 ∈ 𝒜 q.2}
  Bp := Bs
  D := D
  Z := Z
  εf := Bs ^ (-2 : ℝ)
  b₀ := b₀
  g := g
  S := fun p => if ∀ x, 0 ≤ e.str p.1.1 x then e.nodeS p.1 (gridIdx gr p.2) else 1

/-- The observables of `e` on the grid `gr` at the box scale `Bs`. -/
def stageObs (e : Removal) {ng : ℕ} (gr : GridNodes ng) (Bs G₀ : ℝ) : ℕ → ℝ → ℝ → ℝ :=
  open Classical in fun k s H => if hν : IsProbabilityMeasure e.shift then
    e.retainExcess hν gr Bs G₀ k (gridIdx gr s) H else 0

/-! ### The scales and the bounds on the data (§56 [sec:decay]) -/

/-- The scales of §56: box scale between `K⁴` and the scale of the bulk, first index `a ≥ C_s K`
with `C_s log 2 > a_f + 1` where `e^{a_f K}` bounds the fourth moment and the box side. -/
structure Scales (K ℬ af Cs T τ : ℝ) (N : ℕ) : Prop where
  /-- The box scale is at least `K⁴`. -/
  box_ge : K ^ 4 ≤ ℬ
  /-- The box scale is at most the scale of the bulk. -/
  box_le : Real.log ℬ ≤ Real.log K ^ 4
  /-- The exponent of the fourth moment is positive. -/
  af_pos : 0 < af
  /-- The first index is above the fourth moment. -/
  first : af + 1 < Cs * Real.log 2
  /-- The final time is at least `K`. -/
  time_ge : K ≤ T
  /-- The final time is at most `K²`. -/
  time_le : T ≤ K ^ 2
  /-- The residual fraction is positive. -/
  tau_pos : 0 < τ
  /-- The residual fraction is at most `e^{-2T}`. -/
  tau_le : τ ≤ Real.exp (-(2 * T))
  /-- The logarithm of the side is at most `K²`. -/
  side : 1 + Real.log N ≤ K ^ 2

/-- A width `D` admissible at the level `H`: `D_j = K/(1+j)³` of §56 and `√(KH)` both are. -/
structure Width (K ℬ Cht H D : ℝ) : Prop where
  /-- The width is above the logarithms of the box scale. -/
  large : Real.log ℬ ^ 2 * Real.log K ≤ D
  /-- The width is at most `K`. -/
  le : D ≤ K
  /-- The level is at most a multiple of the width. -/
  level : H ≤ Cht * D

/-- The bounds on the data that every estimate of §56 uses, at one copy count. -/
structure StageHyp (e : Removal) (K ℬ af T κc q ε : ℝ) : Prop where
  /-- The scale of the response is positive. -/
  q_pos : 0 < q
  /-- The accuracy is nonnegative. -/
  eps_nonneg : 0 ≤ ε
  /-- The accuracy is at most `ℬ^{-100}`. -/
  eps_le : ε ≤ ℬ ^ (-100 : ℝ)
  /-- The incident bound on `[0, T]`. -/
  incident : e.Incident κc q ε T
  /-- The largest mean energy is at most `K²`. -/
  fsup_le : e.fsup T ≤ K ^ 2
  /-- The fourth moment at time zero is at most `e^{a_f K}`. -/
  fourth : ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law ≤ Real.exp (af * K)

/-! ### The inputs of the threshold estimate (§54.5 [sub:clock-5]) -/

/-- The two integrated lines of the score recursion of §54.5 [sub:clock-5] with the martingale
term, for an arbitrary law. It is proved in its own module. -/
def GridLines (χ : ℝ → ℝ) : Prop :=
  ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ ηg : ℝ, 0 < ηg → ηg < 1 → ∃ Cη : ℝ, 0 < Cη ∧ ∀ Cd : ℝ, 0 < Cd → ∃ Cm : ℝ, 0 < Cm ∧
    ∀ (N : ℕ) [NeZero N] (sig Astar τ : ℝ), 0 < sig → 0 < Astar →
    ∀ T : ℝ, 0 < T → 0 < τ → τ < 1 →
    ∀ (n : ℕ) (L : ℝ), (2 : ℝ) ^ n ≤ L → L ≤ N → ∀ g : ℝ × ℝ → ℝ, TorusDensity N Cd L g →
    ∀ C₅ : ℝ, 0 ≤ C₅ → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ e' : Removal, e'.IsRegular → e'.χ = χ → e'.N =
    N →
      e'.sig = sig → e'.Astar = Astar → e'.τ = τ → n₀ ≤ e'.ncp →
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ r r' : ℝ → ℝ, (∀ s, 0 < r' s ∧ r' s ≤ r s) →
      ∀ 𝒜 : ℝ × ℝ → Set (e'.GridΩ ng),
      MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} → ∀ (jt : ℕ), jt ≤ ng →
      let ℓ := ξ * e'.Astar
      let 𝒜c := fun (ω : e'.GridΩ ng) (k : ℕ) =>
        activeCopies (Finset.univ.filter fun x : Site e'.N => e'.str ω.1 x ≠ 0) (e'.nodeA ω k)
      let Sh := fun (ω : e'.GridΩ ng) (k : ℕ) => copyMatrix e'.τ (e'.nodeA ω k) (e'.nodeS ω k)
      let th := fun (ω : e'.GridΩ ng) (k : ℕ) (a : CopyIdx (Site e'.N) e'.ncp) =>
        e'.gridScore gr C₅ r ω k a.1
      let thp := fun (ω : e'.GridΩ ng) (k : ℕ) (a : CopyIdx (Site e'.N) e'.ncp) =>
        e'.gridScore gr C₅ r' ω k a.1
      let mart := Cm * (2 ^ n / L) * Real.sqrt ((1 + Real.log (L / 2 ^ n)) * T * e'.fsup T)
      let Vst := fun (k : ℕ) (y : ℝ × ℝ) (ω : e'.GridΩ ng) => testAt e'.N n g y fun X =>
        scoreVstar (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k)
      let V1o := fun (k : ℕ) (y : ℝ × ℝ) (ω : e'.GridΩ ng) => testAt e'.N n g y fun X =>
        scoreV1or (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k)
      let HR := fun (k : ℕ) (y : ℝ × ℝ) (ω : e'.GridΩ ng) => testAt e'.N n g y fun X =>
        markHH (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ X +
        markRR (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ
          (copyOmega e'.τ (e'.nodeA ω k)) X
      (c * e'.cInt hν gr 𝒜 V1o jt ≤
        e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N n g y fun X =>
          scoreV0 (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) +
        (C + C₅) * e'.cInt hν gr 𝒜 Vst jt + C * e'.cInt hν gr 𝒜 HR jt +
        (1 + 3 * C₅ * T) * mart + η) ∧
      c * e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N n g y fun X =>
          scoreVplus (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k)) jt ≤
        e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N n g y fun X =>
          scoreV1and (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) +
        ηg * e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N n g y fun X =>
          scoreVplus (𝒜c ω k) (Sh ω k) (fun a => X a.1) (thp ω k)) jt +
        (Cη + 2 * C₅) * e'.cInt hν gr 𝒜 V1o jt +
        Cη * (e'.cInt hν gr 𝒜 Vst jt + e'.cInt hν gr 𝒜 HR jt +
          e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N n g y fun X =>
            scoreLstar (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k) (thp ω k)) jt) +
        (1 + 6 * C₅ * T) * mart + η

/-- The terminal terms of the score recursion, for an arbitrary law. It is proved in its own
    module. -/
def TerminalTerms (χ : ℝ → ℝ) : Prop :=
  ∀ C₁ : ℝ, 0 < C₁ →
    ∃ C₅₀ C : ℝ, 0 < C ∧ ∀ C₅ : ℝ, C₅₀ ≤ C₅ → ∀ (N : ℕ) [NeZero N] (sig Astar τ : ℝ), 0 < sig → 0 <
    Astar →
     ∀ T : ℝ, 0 < T → 0 < τ → τ < 1 →
    ∀ (m : ℕ) (L Cd : ℝ), (2 : ℝ) ^ m ≤ L → L ≤ N → ∀ g : ℝ × ℝ → ℝ,
    TorusDensity N Cd L g → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ e' : Removal, e'.IsRegular → e'.χ = χ →
    e'.N = N →
      e'.sig = sig → e'.Astar = Astar → e'.τ = τ → n₀ ≤ e'.ncp →
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ r : ℝ → ℝ, (∀ s, 0 < r s) → Monotone r →
      (∀ v s, 0 ≤ v → v ≤ s → r s / r v ≤ (2 : ℝ) ^ (C₁ * (1 + s - v))) →
      ∀ (jt : ℕ), jt ≤ ng → ∀ bt : ℕ, bt ≤ m → ∀ 𝒜 : ℝ × ℝ → Set (e'.GridΩ ng),
      MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} →
      let 𝒜c := fun (ω : e'.GridΩ ng) (k : ℕ) =>
        activeCopies (Finset.univ.filter fun x : Site e'.N => e'.str ω.1 x ≠ 0) (e'.nodeA ω k)
      let Sh := fun (ω : e'.GridΩ ng) (k : ℕ) => copyMatrix e'.τ (e'.nodeA ω k) (e'.nodeS ω k)
      let th := fun (ω : e'.GridΩ ng) (k : ℕ) (a : CopyIdx (Site e'.N) e'.ncp) =>
        e'.gridScore gr C₅ r ω k a.1
      e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
          scoreV0 (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) +
        e'.cAvg hν gr 𝒜 (fun y ω => testAt e'.N m g y fun X =>
          scoreV1and (𝒜c ω jt) (Sh ω jt) (fun a => X a.1) (th ω jt)) ≤
        C * e'.cAvg hν gr 𝒜 (fun y ω => ∫ x in torusBox e'.N, g (y - x) *
          testB (scatW (e'.nodeS ω jt)) m bt x) +
        C * (1 + Real.log e'.N) * e'.fsup T * 4 ^ bt / r (clockTime gr jt) ^ 2 + η

/-- The centroid terms of the score recursion, for an arbitrary law. It is proved in its own
    module. -/
def CentroidTerms (χ : ℝ → ℝ) : Prop :=
  ∀ C₁ : ℝ, 0 < C₁ →
    ∃ C₅₀ C : ℝ, 0 < C ∧ ∀ C₅ : ℝ, C₅₀ ≤ C₅ → ∀ (N : ℕ) [NeZero N] (sig Astar τ : ℝ), 0 < sig → 0 <
    Astar →
     ∀ T : ℝ, 0 < T → 0 < τ → τ < 1 →
    ∀ (m : ℕ) (L Cd : ℝ), (2 : ℝ) ^ m ≤ L → L ≤ N → ∀ g : ℝ × ℝ → ℝ,
    TorusDensity N Cd L g → ∀ Λ₀ : ℝ, 0 ≤ Λ₀ → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ e' : Removal,
    e'.IsRegular → e'.χ = χ → e'.N = N →
      e'.sig = sig → e'.Astar = Astar → e'.τ = τ → n₀ ≤ e'.ncp →
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ r : ℝ → ℝ, (∀ s, 0 < r s) → Monotone r →
      (∀ v s, 0 ≤ v → v ≤ s → r s / r v ≤ (2 : ℝ) ^ (C₁ * (1 + s - v))) →
      ∀ Λ : ℝ → ℝ, (∀ s, 0 ≤ Λ s ∧ Λ s ≤ Λ₀) → ∀ (jt : ℕ), jt ≤ ng →
      ∀ 𝒜 : ℝ × ℝ → Set (e'.GridΩ ng),
      MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} →
      let 𝒜c := fun (ω : e'.GridΩ ng) (k : ℕ) =>
        activeCopies (Finset.univ.filter fun x : Site e'.N => e'.str ω.1 x ≠ 0) (e'.nodeA ω k)
      let Sh := fun (ω : e'.GridΩ ng) (k : ℕ) => copyMatrix e'.τ (e'.nodeA ω k) (e'.nodeS ω k)
      let th := fun (ω : e'.GridΩ ng) (k : ℕ) (a : CopyIdx (Site e'.N) e'.ncp) =>
        e'.gridScore gr C₅ r ω k a.1
      e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N m g y fun X =>
          scoreVstar (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k)) jt ≤
        C * e'.cInt hν gr 𝒜 (fun k y ω => ∫ x in torusBox e'.N, g (y - x) *
          testZ (scatW (e'.nodeS ω k)) (Finset.univ.filter fun i =>
            Λ (clockTime gr k) ≤ e'.physE (e'.nodeS ω k) i) m x) jt +
        C * e'.fsup T * (∑ k ∈ Finset.range jt,
          clockStep gr k * Λ (clockTime gr k) / r (clockTime gr k) ^ 2) + η ∧
      e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N m g y fun X =>
          scoreVplus (𝒜c ω k) (Sh ω k) (fun a => X a.1) (th ω k)) jt ≤
        clockTime gr jt * e'.fsup T

/-- The angular and score errors, for an arbitrary law; the only input that uses the angular
estimate. It is proved in its own module. -/
def ScoreErrors (χ : ℝ → ℝ) : Prop :=
  ∀ C₁ C₀ : ℝ, 0 < C₁ → 0 < C₀ →
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ C₅₀ C : ℝ, 0 < C ∧ ∀ C₅ : ℝ, C₅₀ ≤ C₅ →
    ∀ (N : ℕ) [NeZero N] (sig Astar τ : ℝ), 0 < sig → 0 < Astar → ∀ T κc q ε : ℝ, 2 < T → 0 < q → 0
    < τ → τ ≤ Real.exp (-(2 * T)) →
    ∀ (n : ℕ) (L : ℝ), (2 : ℝ) ^ n ≤ L → L ≤ N → ∀ g : ℝ × ℝ → ℝ, TorusDensity N C₀ L g →
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ e' : Removal, e'.IsRegular → e'.χ = χ → e'.N = N →
      e'.sig = sig → e'.Astar = Astar → e'.τ = τ → n₀ ≤ e'.ncp → e'.Incident κc q ε T →
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ r r' : ℝ → ℝ, (∀ s, 0 < r' s ∧ r' s ≤ r s) → Monotone r →
      Monotone r' → (∀ v s, 0 ≤ v → v ≤ s → r s / r v ≤ (2 : ℝ) ^ (C₁ * (1 + s - v)) ∧
        r' s / r' v ≤ (2 : ℝ) ^ (C₁ * (1 + s - v))) →
      ∀ (𝒜 : ℝ × ℝ → Set (e'.GridΩ ng)) (j : ℕ), j ≤ ng →
      let ℓ := ξ * e'.Astar
      e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N n g y fun X =>
          markHH (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ X +
          markRR (e'.nodeS ω k) (e'.absorb ω.1 (clockRung ω.2 k)) ℓ
            (copyOmega e'.τ (e'.nodeA ω k)) X) j ≤
        C * ε * (1 + T) * e'.fsup T + η ∧
      e'.cInt hν gr 𝒜 (fun k y ω => testAt e'.N n g y fun X =>
          scoreLstar (activeCopies (Finset.univ.filter fun x => e'.str ω.1 x ≠ 0) (e'.nodeA ω k))
            (copyMatrix e'.τ (e'.nodeA ω k) (e'.nodeS ω k)) (fun c => X c.1)
            (fun c => e'.gridScore gr C₅ r ω k c.1) (fun c => e'.gridScore gr C₅ r' ω k c.1)) j ≤
        C * T * e'.fsup T * sSup ((fun s => (r' s / r s) ^ 2) '' Set.Icc 0 (clockTime gr j)) +
          η

/-- The rows with a large middle index, for an arbitrary law. It is proved in its own module. -/
def MiddleRows : Prop :=
  ∀ (e : Removal) [e.IsRegular] (hν : IsProbabilityMeasure e.shift)
    (_ : 0 < e.τ) (_ : e.τ < 1) (m : ℕ)
    (_ : (2 : ℝ) ^ m ≤ e.N) {Cd L : ℝ} {g : ℝ × ℝ → ℝ} (_ : TorusDensity e.N Cd L g)
    {T h₀ : ℝ} {ng : ℕ} {gr : GridNodes ng} (_ : GridFits gr h₀ T) (jt : ℕ) (_ : jt ≤ ng)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (_ : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (ρ : ℝ → ℝ) {Q : ℝ}
    (_ : 0 < Q),
    let sel := fun (ω : e.GridΩ ng) (k : ℕ) => Finset.univ.filter fun i =>
      ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) i
    let J := fun (ω : e.GridΩ ng) (k : ℕ) => Finset.univ.filter fun j =>
      Q * ρ (clockTime gr k) ^ 2 ≤ e.physE (e.nodeS ω k) j
    e.cInt hν gr 𝒜 (fun k y ω => testAt e.N m g y fun X =>
        ∑ j ∈ J ω k, ∑ i ∈ (sel ω k)ᶜ,
          (scatW (e.nodeS ω k) j i + scatW (e.nodeS ω k) i j) / scatAlpha (e.nodeS ω k) i *
            rowEn (scatW (e.nodeS ω k)) X i) jt ≤
      2 / Q * clockTime gr jt * e.fsup T

end AndersonEdge
