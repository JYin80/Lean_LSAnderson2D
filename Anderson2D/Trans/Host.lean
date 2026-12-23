module

public import Anderson2D.Inner.Host
public import Anderson2D.Trans.Scale

/-!
# The evolution of the short range

The data and the hypotheses of one evolution of §34, its tested components, and the events of the
rounds.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.PathWarm Anderson2D.Stage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

section Incoming

variable {α : Type*} [Fintype α] (D : GraphData α)

/-- The parts incoming at level `j`. -/
def inT (fail : ℕ → Finset α → Prop) (j : ℕ) : Finset (Finset α) :=
  comps (D.act j) (D.out fail (j - 1))

end Incoming

/-- Warm sources on the short paths with `kk` sites: a source with at least `d·kk` directions,
from (28.3) [low:M:3]; the family is fixed before the run, the eligible members at the node `kw`.
-/
def WarmPaths {L n : ℕ} [NeZero L] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (kw : ℕ)
    (d : GridSpace (Site L) n Ωs → RespData L) (Cw Y dm : ℝ) (kk : ℕ)
    (Bud : Set (GridSpace (Site L) n Ωs))
    (Elig : (Fin kk → Site L) → Set (GridSpace (Site L) n Ωs)) : Prop :=
  ∀ p : Fin kk → Site L, IsShortPath p → MeasurableSet[gridPast kw] (Elig p) ∧
    ∃ q : GridSpace (Site L) n Ωs → Src L kk, Measurable[gridPast kw] q ∧
      ∀ ω ∈ Bud ∩ Elig p, WarmEnd (d ω) p Cw Y (dm * kk) (q ω)

/-- A real space on the sites of a path with at least `dm` directions and Gram floor `e^{−lam}`.
-/
def PathSpace {L : ℕ} [NeZero L] (d : RespData L) {kk : ℕ} (p : Fin kk → Site L) (dm lam : ℝ) :
    Prop :=
  ∃ W : Submodule ℝ (Site L → ℝ), W ≤ coordSp (Finset.univ.image p) ∧
    dm ≤ (Module.finrank ℝ W : ℝ) ∧
    ∀ v ∈ W, Real.exp (-lam) * ∑ z, v z ^ 2 ≤ Rq d (realVec v)

/-- The residuals in the range of §34: those of §33, and the two prices of (28.6) [low:M:6] for an
unmarked supertile. -/
def TrnResid {L : ℕ} [NeZero L] {N₁ N₂ : ℕ} (D₂ M K : ℝ) (tile : Site L → TileIndex N₁ N₂)
    (C : Finset (TileIndex N₁ N₂)) (r : Resid L N₁ N₂) : Prop :=
  ResidOK D₂ M K tile C r ∧ ∀ A ∉ C,
    ((r.lr A).rank : ℝ) ≤ dPow M (16 / 1000000) * r.B A ∧
    (r.B A ≤ M / 2 * dPow M (-(105 / 10000)) →
      ((r.lr A).rank : ℝ) ≤ dPow M (-(18 / 100000)) * r.B A)

section Build

variable {L n N₁ N₂ : ℕ} [NeZero L] [NeZero N₁] [NeZero N₂] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

open Classical in
/-- The components of the run: every set of supertiles has an index, it carries its residual when it
is tested at the level `j` with the exponent `θ_j`, and it is accepted when the tests pass; no leg
after the return `Jt` has a component. -/
def CompGen (R : LegRun L n Ωs) (rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂)
    (gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)) (θ : ℕ → ℝ) (Jt : ℕ) : Prop :=
  R.J = Jt + 1 ∧ (∀ i, Jt ≤ i → R.nc i = 0) ∧
  ∀ j, 1 ≤ j → j ≤ Jt →
    R.nc (j - 1) = Fintype.card (Finset (TileIndex N₁ N₂)) ∧
    ∀ (P : Finset (TileIndex N₁ N₂)) (ω : GridSpace (Site L) n Ωs),
      let c : ℕ := Fintype.equivFin (Finset (TileIndex N₁ N₂)) P
      let e : Prop := (gd ω).Elig (fun i Q => ¬ Tests R rs (θ i) ω i Q) j P
      R.comp (j - 1) c ω = (if e then (rs ω).Δ P else 0) ∧
      R.supp (j - 1) c ω = (if e then (rs ω).supp P else ∅) ∧
      (R.acc (j - 1) c ω ↔ ∀ x, InverseTests (R.datAt ω (j - 1) (R.ret j)) (R.comp (j - 1) c ω)
        (R.supp (j - 1) c ω) x (Real.exp (5 * θ j * tN R j)) (Real.exp (-(2 * θ j * tN R j))))

end Build

/-- One evolution of §34: the data of §33 and the nodes of the free increments, one interval of
variance `σ²` and one for each round. -/
structure TrnHost extends CenHost where
  /-- The nodes of the free increments. -/
  kf : ℕ → ℕ

namespace TrnHost

variable (h : TrnHost)

/-- The graph data at the warm history: `H` ordinary levels, `H + 499` levels in all, thresholds
`U_h, W_s`. -/
def gdT (pr : CenPar) (M : ℝ) (ω : h.Ω) : GraphData (TileIndex h.N₁ h.N₂) :=
  { B := (h.rs ω).B
    Gs := h.Gs
    Ga := h.Ga
    U := lvU pr M
    δ := (Real.log M)⁻¹ ^ 2
    J := lvJ pr M
    Jt := lvJ pr M + 499 }

/-- The failure pattern of all tests, with the exponent of each level. -/
def failT (pr : CenPar) (M : ℝ) (ω : h.Ω) : ℕ → Finset (TileIndex h.N₁ h.N₂) → Prop :=
  fun j P => ¬ Tests h.R h.rs (lvθ pr M j) ω j P

/-- The outstanding set after level `j`. -/
def outAt (pr : CenPar) (M : ℝ) (ω : h.Ω) (j : ℕ) : Finset (TileIndex h.N₁ h.N₂) :=
  (h.gdT pr M ω).out (h.failT pr M ω) j

/-- The incoming components at level `j`. -/
def inAt (pr : CenPar) (M : ℝ) (ω : h.Ω) (j : ℕ) : Finset (Finset (TileIndex h.N₁ h.N₂)) :=
  inT (h.gdT pr M ω) (h.failT pr M ω) j

/-- The components tested at level `j`; at the last round all of them. -/
def Tst (pr : CenPar) (M : ℝ) (ω : h.Ω) (j : ℕ) (P : Finset (TileIndex h.N₁ h.N₂)) : Prop :=
  P ∈ h.inAt pr M ω j ∧ (j < lvJ pr M + 500 → (h.gdT pr M ω).Light j P)

/-- The incoming trace at the return `j`. -/
def dR (ω : h.Ω) (j : ℕ) : RespData h.L := h.R.datAt ω (j - 1) (h.R.ret j)

/-- All tests of level `j` pass, (33.12) [low:I:8] at `T = t_s`. -/
def PassAt (pr : CenPar) (M : ℝ) (j : ℕ) (ω : h.Ω) : Prop :=
  ∀ P, h.Tst pr M ω j P → Tests h.R h.rs (lvθ pr M j) ω j P

/-- The components of the run at the levels `1, …, Jt` and none on the last leg. -/
def CompT (pr : CenPar) (M : ℝ) : Prop :=
  CompGen h.R h.rs (h.gdT pr M) (lvθ pr M) (lvJ pr M + 499)

open Classical in
/-- `B_u` on the supertiles: the unmarked cost of the supertiles at grid distance at most one
from a site of the path. -/
def pathCost (pr : CenPar) (M : ℝ) (ω : h.Ω) {kk : ℕ} (p : Fin kk → Site h.L) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A => A ∉ (h.gdT pr M ω).marked ∧
    ∃ i, indexDist (h.tile (p i)) A ≤ 1), (h.rs ω).B A

/-- The hypotheses on one evolution of §34 at the constants `lo, pr`, accuracy `e` and size `M`.
-/
structure OK (lo : TrnLow) (pr : CenPar) (e M : ℝ) : Prop where
  /-- (23.1) [sharp:volumes]. -/
  side : h.L = hostSide h.o M
  /-- The energy lies in the range of §34. -/
  energy : TrnEnergy lo.κ M h.u
  /-- `p ≤ c_vol K`. -/
  vol : pVol h.L ≤ pr.cv * h.K M ∧ 100 * lastTime M ≤ pVol h.L
  /-- The free root. -/
  root : ∃ (l₀ : ℕ) (_ : NeZero l₀), M ^ 4 ≤ (l₀ : ℝ) ∧ FreeRoot l₀ h.u (1 / h.mass M) h.m
  /-- The volumes and the height of the root. -/
  range : TrnRange (lo.Cq + 1) M (h.K M) (pVol h.L) ∧ lo.cq ≤ h.Y ∧ h.Y ≤ lo.Cq * Real.log M ∧
    lo.cq * height M h.u ≤ h.Y ∧ h.Y ≤ lo.Cq * height M h.u
  /-- The run on the grid. -/
  coh : h.R.OK
  /-- The hypotheses of the run hold on every leg. -/
  hyps : ∃ Ng : ℝ, ∀ i, RunHyps (h.R.leg i) lo.gp lo.aH Ng pr.N0 pr.AF lo.pow
  /-- The unit of the run. -/
  scale : (h.R.leg 0).E = 0 ∧ (h.R.leg 0).γ = 1 / h.K M
  /-- The range of the reference matrices. -/
  hop : ∀ i ω, HopRange ((h.R.leg i).H0 ω) (h.K M ^ (2 * lo.D₂))
  /-- The start of the run. -/
  start : Real.log M ≤ tN h.R 0 ∧ tN h.R 0 ≤ 61 * Real.log M
  /-- The times (34.2) [trn:ordinary], (34.4) [trn:rounds]. -/
  nodes : (∀ j, 1 ≤ j → j ≤ lvJ pr M + 500 → tN h.R j = lvT pr M j) ∧
    h.R.ret (lvJ pr M + 500) < h.n
  /-- The components of the run are the tested components. -/
  comp : h.CompT pr M
  /-- The warm data are functions of the history at the start. -/
  warmData : WarmData (h.R.ret 0) h.rs ∧ Measurable[gridPast (h.R.ret 0)] h.v₀ ∧
    MeasurableSet[gridPast (h.R.ret 0)] h.warm
  /-- The edges; beyond `H` the static edges are those of level `H`. -/
  first : ∀ A A', ((h.Gs 1).Adj A A' ↔ A ≠ A' ∧ indexDist A A' ≤ 5) ∧
    ((h.Ga 1).Adj A A' ↔ A ≠ A' ∧ indexDist A A' ≤ 5)
  /-- The edges of the two graphs from the second level on. -/
  edges : (∀ j, 2 ≤ j → j ≤ lvJ pr M → ∀ A A',
      ((h.Gs j).Adj A A' ↔ A ≠ A' ∧ h.Near (Real.exp (11 * lvT pr M j)) A A')) ∧
    (∀ j, lvJ pr M < j → h.Gs j = h.Gs (lvJ pr M)) ∧
    ∀ j, 2 ≤ j → ∀ A A',
      ((h.Ga j).Adj A A' ↔ A ≠ A' ∧ h.Near (Real.exp (10 * lvT pr M j)) A A')
  /-- The size of the supertiles. -/
  tiles : ∀ A A' : TileIndex h.N₁ h.N₂, ∀ x z, h.tile x = A → h.tile z = A' →
    ((indexDist A A' : ℝ) - 1) * (M ^ (30 * pr.C₁) * Real.log M ^ 2) ≤ torusDist x z ∧
    (torusDist x z : ℝ) ≤ 2 * ((indexDist A A' : ℝ) + 1) * (M ^ (30 * pr.C₁) * Real.log M ^ 2)
  /-- The number of supertiles. -/
  count : (h.N₁ : ℝ) * h.N₂ ≤ (h.L : ℝ) ^ 2
  /-- The residuals and prices, on the warm event only: it lies in the budget event `max_A B_A ≤
  a_cap K`. -/
  resid : ∀ ω ∈ h.warm, TrnResid lo.D₂ M (h.K M) h.tile (h.gdT pr M ω).marked (h.rs ω)
  /-- On the warm event a cost is zero or greater than `H_act`, and at most `a_cap K`. -/
  cost : (∀ ω A, 0 ≤ (h.rs ω).B A) ∧ ∀ ω ∈ h.warm, ∀ A,
    ((h.rs ω).B A = 0 ∨ actCost M < (h.rs ω).B A) ∧ (h.rs ω).B A ≤ h.K M / pr.H₃
  /-- The native matrix is the reference plus the outstanding residuals. -/
  native : ∀ ω ∈ h.warm, ctNative h.Y h.u (h.v₀ ω) =
    respHam' ((h.R.leg 0).H0 ω) ((h.R.leg 0).z₀ ω) + (h.rs ω).Δ (h.outAt pr M ω 0)
  /-- The law of the native potential at the last return. -/
  law : Measurable (fun ω => h.v ω (h.R.ret (lvJ pr M + 500))) ∧
    h.μ.map (fun ω => h.v ω (h.R.ret (lvJ pr M + 500))) = Measure.pi fun _ : Site h.L =>
      gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-pathJ pr.C₁ pr.Rs M) / h.Y) / h.mass M))
  /-- (28.2) [low:M:2] with the factor `e^{−Λ|S|}`. -/
  moment : ∀ S : Finset (TileIndex h.N₁ h.N₂), S.Nonempty →
    ∫⁻ ω in {ω | ∀ A ∈ S, 0 < (h.rs ω).B A},
      ENNReal.ofReal (Real.exp (lo.a₁ * ∑ A ∈ S, (h.rs ω).B A)) ∂h.μ ≤
        ENNReal.ofReal (Real.exp (-(Real.log M * S.card)))
  /-- (28.3) [low:M:3] for the ordinary and the diagonal paths. -/
  paths : (∀ j, 1 ≤ j → j ≤ lvJ pr M → WarmPaths (h.R.ret 0) (fun ω => h.R.datAt ω 0 (h.R.ret 0))
      pr.H₁ h.Y (3 / 4 * lo.d₁) (pathLen (cPath pr) pr.C₁ pr.Rs M j) h.warm
      fun p => {ω | h.pathCost pr M ω p ≤ lvU pr M j}) ∧
    WarmPaths (h.R.ret 0) (fun ω => h.R.datAt ω 0 (h.R.ret 0)) pr.H₁ h.Y (3 / 4 * lo.d₁) (termLen M)
      h.warm fun p => {ω | h.pathCost pr M ω p ≤ termU M}
  /-- The state at the start of the run. -/
  entrance : ∀ ω ∈ h.warm, h.LowAt lo.toLowPar (1 / 4) pr.cv (tN h.R 0) h.G0
      (h.R.datAt ω 0 (h.R.ret 0)) ∧
    EntranceHigh (h.R.datAt ω 0 (h.R.ret 0)) pr.k pr.H₁ h.G0 ∧
    (∀ x, ‖(h.R.datAt ω 0 (h.R.ret 0)).ν x - h.ms‖ ≤ pr.cv) ∧
    LowC11 pr.H₁ (h.R.datAt ω 0 (h.R.ret 0))
  /-- The warm event has high probability. -/
  warmP : h.μ h.warmᶜ ≤ h.small
  /-- The cell grids of the returns. -/
  cells : ∀ j, (h.cg j).Comparable lo.κm lo.κp (Spatial.ellAt (h.K M) (tN h.R j)) ∧
    (∀ t : ZMod h.L, ((h.cg j).cx (t + 1)).val = ((h.cg j).cx t).val ∨
      ((h.cg j).cx (t + 1)).val = (((h.cg j).cx t).val + 1) % (h.cg j).k₁) ∧
    ∀ t : ZMod h.L, ((h.cg j).cy (t + 1)).val = ((h.cg j).cy t).val ∨
      ((h.cg j).cy (t + 1)).val = (((h.cg j).cy t).val + 1) % (h.cg j).k₂
  /-- The schedules and the cell grids of the legs. -/
  sched : (∀ j, h.sc j = refSched (4 * pr.k) (1 / pr.H₂) pr.H₂) ∧
    ∀ i j, (h.Gl i j).Comparable lo.κm lo.κp
      (Spatial.ellAt (h.K M) (gridTime (h.R.leg 0).g (h.R.ret i + j)))
  /-- The free grid intervals between `i_w` and `T_1`: one of scaled variance `σ²`, `σ =
  M^{−D_4}`, `D_4 = 2D_2 + 130`, and for each round one of variance `e^{−40R_s}`. -/
  free : h.R.ret 0 ≤ h.kf 0 ∧ (∀ i : ℕ, i ≤ (500 : ℕ) → h.kf i < h.kf (i + 1)) ∧
    h.kf 501 ≤ h.R.ret 1 ∧
    remVar (1 / h.K M) (gridTime (h.R.leg 0).g (h.kf 0)) -
      remVar (1 / h.K M) (gridTime (h.R.leg 0).g (h.kf 1)) = (M ^ (-(2 * lo.D₂ + 130))) ^ 2 ∧
    ∀ s, 1 ≤ s → s ≤ 500 → remVar (1 / h.K M) (gridTime (h.R.leg 0).g (h.kf s)) -
      remVar (1 / h.K M) (gridTime (h.R.leg 0).g (h.kf (s + 1))) =
        Real.exp (-(40 * roundRtest pr.c₃ pr.C₁ pr.Rs M s))
  /-- The start is late: `59Λ ≤ i_w`. -/
  startLate : 59 * Real.log M ≤ tN h.R 0
  /-- Every supertile holds a site. -/
  onto : Function.Surjective h.tile

/-- The physical bound at every return. -/
def Phys (pr : CenPar) (M : ℝ) : Set h.Ω :=
  {ω | ∀ j ∈ Finset.Icc 1 (lvJ pr M + 500), ∀ x, |h.v ω (h.R.ret j) x| ≤ 1}

/-- The run estimates at the ordinary returns. -/
def OrdRun (lo : TrnLow) (pr : CenPar) (M : ℝ) (ω : h.Ω) : Prop :=
  ∀ i ∈ Finset.Icc 1 (lvJ pr M), h.Reach ω i ∧
    RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀ lo.κm i

/-- The path spaces of the tested components at the ordinary return `j`. -/
def OrdFloor (lo : TrnLow) (pr : CenPar) (M : ℝ) (j : ℕ) (ω : h.Ω) : Prop :=
  ∀ P, h.Tst pr M ω j P → ∀ p : Fin (pathLen (cPath pr) pr.C₁ pr.Rs M j) → Site h.L,
    IsShortPath p → (∀ i, p i ∈ h.nb M ω P) →
    PathSpace (h.dR ω j) p (lo.d₁ / 2 * pathLen (cPath pr) pr.C₁ pr.Rs M j)
      (pr.τ / 200 * tN h.R j / 2)

/-- The bounds on a component tested at the round `s`: (34.8)–(34.11) [trn:prefix],
[trn:unmarked], [trn:covers], [trn:prev]. All are properties of the warm data and of the set. -/
def TrnCand (pr : CenPar) (M : ℝ) (ω : h.Ω) (s : ℕ) (S : Finset (TileIndex h.N₁ h.N₂)) : Prop :=
  S.Nonempty ∧ S ⊆ h.outAt pr M ω 0 ∧ treeCost S ≤ 83 * pVol h.L ∧
    ∑ A ∈ S, (h.rs ω).B A ≤ pr.H₃ * pVol h.L ∧
    (S.card : ℝ) ≤ pr.H₃ * (pVol h.L * dPow M (-(14 / 10))) ∧
    ∑ A ∈ S with A ∉ (h.gdT pr M ω).marked, (h.rs ω).B A ≤ termU M ∧
    (((h.rs ω).D S).rank : ℝ) ≤ dPow M (16 / 1000000) * termU M ∧
    (∀ j, 1 ≤ j → j < lvJ pr M + s → ((comps ((h.gdT pr M ω).act j) S).card : ℝ) ≤
      pr.H₃ * (pVol h.L * min (dPow M (-(14 / 10))) (Real.log M ^ 2 / lvT pr M j))) ∧
    ((comps ((h.gdT pr M ω).act (lvJ pr M + s - 1)) S).card : ℝ) ≤ pr.H₃ * mPrev M s

/-- (34.8)–(34.11) for every component tested at a round reached without failure. -/
def PrefixGood (pr : CenPar) (M : ℝ) (ω : h.Ω) : Prop :=
  ∀ s ∈ Finset.Icc 1 500, (∀ s', 1 ≤ s' → s' < s → h.PassAt pr M (lvJ pr M + s') ω) →
    ∀ S, h.Tst pr M ω (lvJ pr M + s) S → h.TrnCand pr M ω s S

/-- The stopped estimates at `t_s^-`, without a component. -/
def UnifS (lo : TrnLow) (pr : CenPar) (M : ℝ) (s : ℕ) (ω : h.Ω) : Prop :=
  UnifGood (h.dR ω (lvJ pr M + s)) (h.cg (lvJ pr M + s)) 0 (fun _ => 0) pr.α
    (roundTime pr.C₁ pr.Rs M s) lo.gp.q pr.H₃ pr.H₃ (4 * pr.k) (pr.k + 10) (fun _ => pr.H₃) h.ms
    lo.ρ₀ (1 / 4)

/-- The return at `t_s` is reached, with the stopped estimates and the comparisons at slack one
half. -/
def Arr (lo : TrnLow) (pr : CenPar) (e M : ℝ) (s : ℕ) (ω : h.Ω) : Prop :=
  h.Reach ω (lvJ pr M + s) ∧ h.UnifS lo pr M s ω ∧
    h.CmpAt lo.toLowPar (1 / 2) e (roundTime pr.C₁ pr.Rs M s) (h.cg (lvJ pr M + s))
      (h.dR ω (lvJ pr M + s))

/-- (34.13) [trn:logs] on the leg ending at `t_s`, its envelope from the start of the leg, the
node bounds on its terminal part and the common event of §32. -/
def Ent (lo : TrnLow) (pr : CenPar) (M : ℝ) (s : ℕ) (ω : h.Ω) : Prop :=
  let i := lvJ pr M + s - 1
  let r := h.R.leg i
  let je := h.R.ret (i + 1) - h.R.ret i
  (∀ j ≤ je, LogCapLe (r.dat ω j) (logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) s)) ∧
    (∀ j ≤ je, EnvLe (r.dat ω j) (lo.CX * (1 + Real.log M + stL pr.c₃ pr.C₁ pr.Rs M s) +
        lo.CX * (√(1 + (r.t j - r.t 0)) + (r.t j - r.t 0) * √r.γ))
      (lo.CX * (1 + Real.log (2 + (r.t j - r.t 0))))) ∧
    LegNodes (pr.grow lo.toLowPar) r ω (tN h.R i) (h.sc i) (h.Gl i) je ∧
    GrowthGood (pr.grow lo.toLowPar) h.R ω (tN h.R) (Real.log M) h.sc h.Gl (lvJ pr M + s)

/-- The exterior budget `𝓗 = M²D^{−.3}` at `t_s` through order `k₀`, in the form (31.8) [low:H:8].
-/
def ExtS (lo : TrnLow) (pr : CenPar) (M : ℝ) (s : ℕ) (ω : h.Ω)
    (S : Finset (TileIndex h.N₁ h.N₂)) : Prop :=
  ∀ (x₀ : Site h.L) (N : ℕ) (e : Fin N → Site h.L), Function.Injective e →
    (∀ i, e i ∈ h.nb M ω S ∨ e i = x₀) → trnK0 lo.d₁ M ≤ N →
    ExteriorBudget (trnK0 lo.d₁ M) (patchC (h.dR ω (lvJ pr M + s)) e)
      (fun i => h.w0 lo.toLowPar M ω S (e i)) (trnH M)

/-- (34.14) [trn:source]: the source bounds with regularizer `e^{−b'_sT}` on the support and any
singleton, and at most `d_s = ⌊a_sK⌋` directions on each part at the preceding return. -/
def RespS (lo : TrnLow) (pr : CenPar) (M : ℝ) (s : ℕ) (ω : h.Ω)
    (S : Finset (TileIndex h.N₁ h.N₂)) : Prop :=
  let ε := Real.exp (-(pr.c₂ * roundA M s * roundTime pr.C₁ pr.Rs M s))
  (∀ x, SourceBoundOn (h.dR ω (lvJ pr M + s)) (srcSpace (projOn ((h.rs ω).supp S)) x) ε
    (pr.k + 10) (srcOf lo.Sl pr.Hs)) ∧
  ∀ Q ∈ comps ((h.gdT pr M ω).act (lvJ pr M + s - 1)) S,
    SingLe (h.dR ω (lvJ pr M + s)) ((h.rs ω).supp Q) ⌊roundA M s * h.K M⌋₊ ε

/-- (34.16) [trn:gram]: the spaces of the diagonal paths near a component keep the floor
`e^{−o(R/Λ)}`. -/
def FloorS (lo : TrnLow) (pr : CenPar) (M : ℝ) (s : ℕ) (ω : h.Ω)
    (S : Finset (TileIndex h.N₁ h.N₂)) : Prop :=
  ∀ p : Fin (termLen M) → Site h.L, IsShortPath p → (∀ i, p i ∈ h.nb M ω S) →
    PathSpace (h.dR ω (lvJ pr M + s)) p (3 / 4 * lo.d₁ * termLen M)
      (roundRtest pr.c₃ pr.C₁ pr.Rs M s / (pr.H₃ * Real.log M))

/-- The pre-test estimates at the round `s`. -/
def Pre (lo : TrnLow) (pr : CenPar) (M : ℝ) (s : ℕ) (ω : h.Ω) : Prop :=
  h.Ent lo pr M s ω ∧ ∀ S, h.Tst pr M ω (lvJ pr M + s) S →
    h.ExtS lo pr M s ω S ∧ h.RespS lo pr M s ω S ∧ h.FloorS lo pr M s ω S

/-- All rounds before `s` are reached, prepared and passed. -/
def Prev (lo : TrnLow) (pr : CenPar) (e M : ℝ) (s : ℕ) (ω : h.Ω) : Prop :=
  ∀ s', 1 ≤ s' → s' < s → h.Arr lo pr e M s' ω ∧ h.Pre lo pr M s' ω ∧
    h.PassAt pr M (lvJ pr M + s') ω

/-- The histories before the first round. -/
def Base (lo : TrnLow) (pr : CenPar) (M : ℝ) : Set h.Ω :=
  {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∩ h.Phys pr M ∧ h.OrdRun lo pr M ω ∧
    (∀ j, 1 ≤ j → j ≤ lvJ pr M → h.OrdFloor lo pr M j ω) ∧ h.PrefixGood pr M ω}

/-- The good histories: every round is reached, prepared and passed. -/
def Good (lo : TrnLow) (pr : CenPar) (e M : ℝ) : Set h.Ω :=
  {ω | ω ∈ h.Base lo pr M ∧ h.Prev lo pr e M 501 ω}

end TrnHost

end Anderson2D.Trans
