module

public import Anderson2D.Inner.CompareLegs
public import Anderson2D.Inner.Graphs
public import Anderson2D.Inner.Scale
public import Anderson2D.Inner.Order
public import Anderson2D.Growth.Growth
public import Anderson2D.ListTests.Geometry
public import Anderson2D.ListTests.ChainRows
public import Anderson2D.WarmEnd.ListRows
public import Anderson2D.Unif.UnifLegEntries
public import Anderson2D.Resp.Defs
public import Anderson2D.Native.Defs

/-!
# The central evolution

The residuals on the supertiles, the run of §33 with its tested components, the data and the
hypotheses of one central evolution, and the events of the closing.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Inner

/-- The observation at the coefficient `c_vol = C b`. -/
def ObsVol (C cv a M u : ℝ) : Obs → Prop
  | .spectral b E => C * b = cv ∧ |u - E| ≤ 2 * (a + 1) / scale M E
  | .transmission => True

/-! ### Residuals of the warm construction, (33.4) [low:I:4] -/

/-- The residuals on the supertiles: costs `B_A`, the low rank part `D_A`, the installed diagonal
`d_A`, the union of the nonzero residual cells. -/
structure Resid (L : ℕ) [NeZero L] (N₁ N₂ : ℕ) where
  /-- The costs `B_A`. -/
  B : TileIndex N₁ N₂ → ℝ
  /-- The low rank parts `D_A`. -/
  lr : TileIndex N₁ N₂ → Matrix (Site L) (Site L) ℂ
  /-- The installed diagonals `d_A`. -/
  dg : TileIndex N₁ N₂ → Site L → ℝ
  /-- The nonzero residual cells. -/
  cells : TileIndex N₁ N₂ → Finset (Site L)

namespace Resid

variable {L : ℕ} [NeZero L] {N₁ N₂ : ℕ} (r : Resid L N₁ N₂)

/-- `D_S`. -/
def D (S : Finset (TileIndex N₁ N₂)) : Matrix (Site L) (Site L) ℂ := ∑ A ∈ S, r.lr A

/-- `d_S`. -/
def d (S : Finset (TileIndex N₁ N₂)) (x : Site L) : ℝ := ∑ A ∈ S, r.dg A x

/-- `Δ_S = D_S + diag d_S`. -/
def Δ (S : Finset (TileIndex N₁ N₂)) : Matrix (Site L) (Site L) ℂ :=
  ∑ A ∈ S, (r.lr A + rdiag (r.dg A))

/-- `F_0(S)`: the union of the nonzero residual cells. -/
def supp (S : Finset (TileIndex N₁ N₂)) : Finset (Site L) := S.biUnion r.cells

end Resid

/-- (33.4) [low:I:4] for each supertile, with the supports: a marked supertile has a diagonal
residual of `ℓ¹` norm at most `K^{.02}D^{b_j}B_A`, an unmarked one has rank at most
`D^{.00005}B_A`; the residual lives on its cells and is polynomially bounded. -/
def ResidOK {L : ℕ} [NeZero L] {N₁ N₂ : ℕ} (D₂ M K : ℝ) (tile : Site L → TileIndex N₁ N₂)
    (C : Finset (TileIndex N₁ N₂)) (r : Resid L N₁ N₂) : Prop :=
  ∀ A, 0 ≤ r.B A ∧ RealSym (r.lr A) ∧ (∀ x ∈ r.cells A, tile x = A) ∧
    (∀ x z, x ∉ r.cells A ∨ z ∉ r.cells A → r.lr A x z = 0) ∧ (∀ x ∉ r.cells A, r.dg A x = 0) ∧
    (A ∈ C → r.lr A = 0 ∧ ∑ x, |r.dg A x| ≤ K ^ (0.02 : ℝ) * dPow M (1 / 320000) * r.B A) ∧
    (A ∉ C → r.dg A = 0 ∧ ((r.lr A).rank : ℝ) ≤ dPow M (5 / 100000) * r.B A) ∧
    (A ∉ C → ((r.cells A).card : ℝ) ≤ M ^ D₂ * r.B A) ∧
    ((r.cells A).card : ℝ) ≤ M ^ D₂ * (1 + r.B A) ∧ (r.B A = 0 → r.cells A = ∅) ∧
    ‖r.lr A‖ ≤ M ^ D₂ * r.B A ∧ HopRange (r.lr A) (M ^ D₂)

/-- `r_j = D^{.00005}U_j` of (33.6) [inner:rank]. -/
def cenRank (ε C₁ Rs M : ℝ) (j : ℕ) : ℝ := dPow M (5 / 100000) * cenU ε C₁ Rs M j

/-! ### The run, §33.3 -/

section Run

variable {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]

/-- The two inverse tests at `T_j` on the change of a set of supertiles, at the incoming trace. -/
def Tests (R : LegRun L n Ωs) (rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂) (θ : ℝ)
    (ω : GridSpace (Site L) n Ωs) (j : ℕ) (P : Finset (TileIndex N₁ N₂)) : Prop :=
  ∀ x, InverseTests (R.datAt ω (j - 1) (R.ret j)) ((rs ω).Δ P) ((rs ω).supp P) x
    (Real.exp (5 * θ * tN R j)) (Real.exp (-(2 * θ * tN R j)))

/-- The failure pattern of the ordinary tests. -/
def failR (R : LegRun L n Ωs) (rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂) (τ : ℝ)
    (ω : GridSpace (Site L) n Ωs) : ℕ → Finset (TileIndex N₁ N₂) → Prop :=
  fun j P => ¬ Tests R rs τ ω j P

open Classical in
/-- The components of the run: every set of supertiles has an index; it carries its residual when
it is tested, and is accepted when the tests pass. The last leg has no component. -/
def CompOK (R : LegRun L n Ωs) (rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂)
    (gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)) (τ : ℝ) (J : ℕ) : Prop :=
  R.J = J + 1 ∧ (∀ i, J ≤ i → R.nc i = 0) ∧
  ∀ j, 1 ≤ j → j ≤ J → R.nc (j - 1) = Fintype.card (Finset (TileIndex N₁ N₂)) ∧
    ∀ (P : Finset (TileIndex N₁ N₂)) (ω : GridSpace (Site L) n Ωs),
      let c : ℕ := Fintype.equivFin (Finset (TileIndex N₁ N₂)) P
      let e : Prop := (gd ω).Elig (failR R rs τ ω) j P
      R.comp (j - 1) c ω = (if e then (rs ω).Δ P else 0) ∧
      R.supp (j - 1) c ω = (if e then (rs ω).supp P else ∅) ∧
      (R.acc (j - 1) c ω ↔ ∀ x, InverseTests (R.datAt ω (j - 1) (R.ret j)) (R.comp (j - 1) c ω)
        (R.supp (j - 1) c ω) x (Real.exp (5 * τ * tN R j)) (Real.exp (-(2 * τ * tN R j))))

/-- The warm data are functions of the history at the node `k`. -/
def WarmData (k : ℕ) (rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂) : Prop :=
  ∀ A, (Measurable[gridPast k] fun ω => (rs ω).B A) ∧
    (Measurable[gridPast k] fun ω => (rs ω).lr A) ∧
    (Measurable[gridPast k] fun ω => (rs ω).dg A) ∧
    ∀ s, MeasurableSet[gridPast k] {ω | (rs ω).cells A = s}

end Run

namespace CenPar

/-- The number of ordinary levels. -/
def J (pr : CenPar) (M : ℝ) : ℕ := cenJ pr.C₁ pr.Rs M

/-- The scale `T_jk_j`. -/
def Tk (pr : CenPar) (M : ℝ) (j : ℕ) : ℝ :=
  levelTime pr.C₁ pr.Rs M j * listLen (pr.τ / 200) pr.C₁ pr.Rs M j

/-- The parameters of §32 at `lo, pr`: the ceilings of `J₀, J₆₀, J₁₂₀` are the low ones. -/
def grow (pr : CenPar) (lo : LowPar) : GrowPar :=
  ⟨lo.gp, lo.aH, lo.κm, lo.κp, 1 / pr.H₂, 1, lo.Kt, lo.Kt, lo.Kt, 4 * pr.k, pr.H₂, pr.H₂, pr.H₂,
    pr.H₂, pr.H₂, lo.Cq + 1⟩

end CenPar

/-- All data of one central evolution: the enlarged space, the run, the supertiles with the two
families of edges, the residuals, the native potential at `i_w`, the warm event, grids and
schedules, the free root, the observation and the test energy, and the nodes of the two free
increments. -/
structure CenHost where
  /-- The side of the torus. -/
  L : ℕ
  /-- The side is positive. -/
  [iL : NeZero L]
  /-- The number of grid intervals. -/
  n : ℕ
  /-- The factors of the enlarged space. -/
  Ωs : Fin (n + 1) → Type
  /-- Their σ-algebras. -/
  [iΩ : ∀ k, MeasurableSpace (Ωs k)]
  /-- They are standard Borel spaces. -/
  [iS : ∀ k, StandardBorelSpace (Ωs k)]
  /-- Their laws. -/
  P : ∀ k, Measure (Ωs k)
  /-- The laws are probability measures. -/
  [iP : ∀ k, IsProbabilityMeasure (P k)]
  /-- The run. -/
  R : LegRun L n Ωs
  /-- The number of columns of supertiles. -/
  N₁ : ℕ
  /-- The number of rows of supertiles. -/
  N₂ : ℕ
  /-- There is a column. -/
  [i₁ : NeZero N₁]
  /-- There is a row. -/
  [i₂ : NeZero N₂]
  /-- The supertile of a site. -/
  tile : Site L → TileIndex N₁ N₂
  /-- The static edges. -/
  Gs : ℕ → SimpleGraph (TileIndex N₁ N₂)
  /-- The actual edges. -/
  Ga : ℕ → SimpleGraph (TileIndex N₁ N₂)
  /-- The residuals. -/
  rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂
  /-- The native potential at the start. -/
  v₀ : GridSpace (Site L) n Ωs → Site L → ℝ
  /-- The warm event. -/
  warm : Set (GridSpace (Site L) n Ωs)
  /-- The cell grid of each return. -/
  cg : ℕ → Spatial.CellGrid L
  /-- The cell grid of the start. -/
  G0 : Spatial.CellGrid L
  /-- The cell grids of each leg. -/
  Gl : ℕ → ℕ → Spatial.CellGrid L
  /-- The weight schedule of each leg. -/
  sc : ℕ → Schedule
  /-- The free root. -/
  m : ℂ
  /-- The observation. -/
  o : Obs
  /-- The test energy. -/
  u : ℝ
  /-- The start of the first free increment. -/
  k₁ : ℕ
  /-- The end of the first free increment. -/
  k₂ : ℕ
  /-- The end of the second free increment. -/
  k₃ : ℕ

attribute [instance] CenHost.iL CenHost.iΩ CenHost.iS CenHost.iP CenHost.i₁ CenHost.i₂

namespace CenHost

variable (h : CenHost)

/-- The enlarged space. -/
abbrev Ω : Type := GridSpace (Site h.L) h.n h.Ωs

/-- Its law. -/
def μ : Measure h.Ω := gridMeasure h.P

/-- `Y = Im m`. -/
def Y : ℝ := h.m.im

/-- `𝔪`. -/
def mass (M : ℝ) : ℝ := trialMassOf h.o M

/-- `K = 𝔪/Y`. -/
def K (M : ℝ) : ℝ := h.mass M / h.Y

/-- The scaled free root `m/Y`, of imaginary part one. -/
def ms : ℂ := h.m / (h.Y : ℂ)

/-- The graph data at the warm history. -/
def gd (pr : CenPar) (M : ℝ) (ω : h.Ω) : GraphData (TileIndex h.N₁ h.N₂) :=
  { B := (h.rs ω).B
    Gs := h.Gs
    Ga := h.Ga
    U := cenU (pr.τ / 200) pr.C₁ pr.Rs M
    δ := (Real.log M)⁻¹ ^ 2
    J := pr.J M }

/-- The outstanding set after level `j`. -/
def out (pr : CenPar) (M : ℝ) (ω : h.Ω) (j : ℕ) : Finset (TileIndex h.N₁ h.N₂) :=
  (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) j

/-- The last components. -/
def last (pr : CenPar) (M : ℝ) (ω : h.Ω) : Finset (Finset (TileIndex h.N₁ h.N₂)) :=
  (h.gd pr M ω).last (failR h.R h.rs pr.τ ω)

/-- The incoming trace at `T`. -/
def dT (pr : CenPar) (M : ℝ) (ω : h.Ω) : RespData h.L :=
  h.R.datAt ω (pr.J M) (h.R.ret (pr.J M + 1))

/-- The reference matrix of leg `j` at the absolute node `k`. -/
def Href (ω : h.Ω) (j k : ℕ) : Matrix (Site h.L) (Site h.L) ℂ :=
  respHam' ((h.R.leg j).H0 ω) ((h.R.leg j).st ω (k - h.R.ret j)).2

/-- The native potential at the absolute node `k ≥ ret 0`, in physical units. -/
def v (ω : h.Ω) (k : ℕ) (x : Site h.L) : ℝ :=
  h.v₀ ω x + (gridX (h.R.leg 0).g (h.R.leg 0).γ k ω x -
    gridX (h.R.leg 0).g (h.R.leg 0).γ (h.R.ret 0) ω x) / h.Y

/-- The node of `T`. -/
def kT (pr : CenPar) (M : ℝ) : ℕ := h.R.ret (pr.J M + 1)

/-- No draw is truncated. -/
def Untr : Set h.Ω := {ω | ∀ k < h.n, ∀ x, |drawAt ω k x| ≤ (h.R.leg 0).x}

/-- The return `j` is reached before the joint stop. -/
def Reach (ω : h.Ω) (j : ℕ) : Prop := h.R.ret j - h.R.ret 0 ≤ h.R.uStop ω

/-- Supertiles holding two sites at distance at most `s`. -/
def Near (s : ℝ) (A A' : TileIndex h.N₁ h.N₂) : Prop :=
  ∃ x z, h.tile x = A ∧ h.tile z = A' ∧ (torusDist x z : ℝ) ≤ s

/-- The `M²` neighbourhood `F` of the nonzero residual cells of `S`. -/
def nb (M : ℝ) (ω : h.Ω) (S : Finset (TileIndex h.N₁ h.N₂)) : Finset (Site h.L) := by
  classical
  exact Finset.univ.filter fun x => ∃ z ∈ (h.rs ω).supp S, (torusDist x z : ℝ) ≤ M ^ 2

open Classical in
/-- `B_u` of §27.6 on the supertiles: the unmarked cost of the supertiles at grid distance at most
one from a site of the list. -/
def winCost (pr : CenPar) (M : ℝ) (ω : h.Ω) (D : List (ℤ × ℤ)) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A => A ∉ (h.gd pr M ω).marked ∧
    ∃ x ∈ listSet h.L D, indexDist (h.tile x) A ≤ 1), (h.rs ω).B A

/-- The list step `⌊H log 𝔪⌋`. -/
def step (M : ℝ) : ℕ := stepM M (excessVar h.o M)

/-- The failure probability allowed to each exceptional event. -/
def small : ENNReal := ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-61 : ℝ))

/-- The low data (23.4) [re:data] at a state, with slack `θ`. -/
def LowAt (lo : LowPar) (θ e s : ℝ) (G : Spatial.CellGrid h.L) (d : RespData h.L) : Prop :=
  EntranceLow d s (θ * lo.qg) lo.Cent (Real.exp lo.Cent) lo.Cm 1 h.ms lo.ρ₀ (θ * e) (lo.b / θ)
    (θ * lo.B) lo.κm lo.κp G {0, 60} fun _ => θ * lo.Cent

/-- The comparison part of (23.4) [re:data] at a state, with slack `θ`: no ceiling of moments. -/
def CmpAt (lo : LowPar) (θ e s : ℝ) (G : Spatial.CellGrid h.L) (d : RespData h.L) : Prop :=
  EntranceLow d s (θ * lo.qg) lo.Cent (Real.exp lo.Cent) lo.Cm 1 h.ms lo.ρ₀ (θ * e) (lo.b / θ)
    (θ * lo.B) lo.κm lo.κp G ∅ fun _ => 0

/-- The comparisons and the two moments give the low data. -/
theorem lowAt_of_cmp {lo : LowPar} {θ e s : ℝ} {G : Spatial.CellGrid h.L} {d : RespData h.L}
    (hc : h.CmpAt lo θ e s G d) (h0 : d.J 0 ≤ θ * lo.Cent) (h60 : d.J 60 ≤ θ * lo.Cent) :
    h.LowAt lo θ e s G d := by
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := hc
  refine ⟨c1, c2, c3, c4, c5, fun j hj => ?_⟩
  rcases Finset.mem_insert.1 hj with rfl | hj
  · exact h0
  · rw [Finset.mem_singleton.1 hj]; exact h60

/-- (25.10) [low:A:10] for the native potential at `i_w`: on the warm event, for every root whose
supertile has cost at most `U_j` on the supertiles at distance at most one, the sum of `|V_0|` over
every chain of at most `n_j` steps is at most `n_j/10⁶`. -/
def NatDiag (pr : CenPar) (M : ℝ) : Prop :=
  ∀ ω ∈ h.warm, ∀ j, 1 ≤ j → j ≤ pr.J M → ∀ (root : ℤ × ℤ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    ∑ A ∈ Finset.univ.filter (fun A => indexDist (h.tile (toSite h.L root)) A ≤ 1), (h.rs ω).B A ≤
      cenU (pr.τ / 200) pr.C₁ pr.Rs M j →
    ChainLe (fun z => |h.v₀ ω (toSite h.L z)|) (listCount (pr.τ / 200) pr.C₁ pr.Rs M j) (h.step M)
      σ root ((listCount (pr.τ / 200) pr.C₁ pr.Rs M j : ℕ) / 10 ^ 6)

/-- The hypotheses on one central evolution at the constants `lo, pr`, accuracy `e`, size `M`. -/
structure OK (lo : LowPar) (pr : CenPar) (e M : ℝ) : Prop where
  /-- (33.1) [low:I:1]. -/
  side : h.L = hostSide h.o M
  /-- The energy is central. -/
  energy : CenEnergy M h.u
  /-- `p ≤ c_vol K`. -/
  vol : pVol h.L ≤ pr.cv * h.K M ∧ 100 * lastTime M ≤ pVol h.L
  /-- The free root on a comparison square. -/
  root : ∃ (l₀ : ℕ) (_ : NeZero l₀), M ^ 4 ≤ (l₀ : ℝ) ∧ FreeRoot l₀ h.u (1 / h.mass M) h.m
  /-- The volumes and the height of the root. -/
  range : CenRange (lo.Cq + 1) M (h.K M) (pVol h.L) ∧ lo.cq * Real.log M ≤ h.Y ∧
    h.Y ≤ lo.Cq * Real.log M ∧ lo.cq * height M h.u ≤ h.Y ∧ h.Y ≤ lo.Cq * height M h.u
  /-- The run on the grid. -/
  coh : h.R.OK
  /-- The hypotheses of the run hold on every leg. -/
  hyps : ∃ Ng : ℝ, ∀ i, RunHyps (h.R.leg i) lo.gp lo.aH Ng pr.N0 pr.AF lo.pow
  /-- The unit of the run. -/
  scale : (h.R.leg 0).E = 0 ∧ (h.R.leg 0).γ = 1 / h.K M
  /-- The range of the reference matrices. -/
  hop : ∀ i ω, HopRange ((h.R.leg i).H0 ω) (h.K M ^ (2 * lo.D₂))
  /-- `i_w = 60Λ − log Y`. -/
  start : Real.log M ≤ tN h.R 0 ∧ tN h.R 0 ≤ 61 * Real.log M
  /-- The ordinary times and the last time. -/
  nodes : (∀ j, 1 ≤ j → j ≤ pr.J M → tN h.R j = levelTime pr.C₁ pr.Rs M j) ∧
    tN h.R (pr.J M + 1) = lastTime M ∧ h.R.ret (pr.J M + 1) < h.n
  /-- The components of the run are the tested components. -/
  comp : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)
  /-- The warm data are functions of the history at the start. -/
  warmData : WarmData (h.R.ret 0) h.rs ∧ Measurable[gridPast (h.R.ret 0)] h.v₀ ∧
    MeasurableSet[gridPast (h.R.ret 0)] h.warm
  /-- The edges of the two graphs. -/
  first : ∀ A A', ((h.Gs 1).Adj A A' ↔ A ≠ A' ∧ indexDist A A' ≤ 5) ∧
    ((h.Ga 1).Adj A A' ↔ A ≠ A' ∧ indexDist A A' ≤ 5)
  /-- The edges of the two graphs from the second level on. -/
  edges : ∀ j, 2 ≤ j → ∀ A A',
    ((h.Gs j).Adj A A' ↔ A ≠ A' ∧ h.Near (Real.exp (11 * tN h.R j)) A A') ∧
    ((h.Ga j).Adj A A' ↔ A ≠ A' ∧ h.Near (Real.exp (10 * tN h.R j)) A A')
  /-- Supertiles of side at least `M^{30C_1}Λ²` and at most twice that. -/
  tiles : ∀ A A' : TileIndex h.N₁ h.N₂, ∀ x z, h.tile x = A → h.tile z = A' →
    ((indexDist A A' : ℝ) - 1) * (M ^ (30 * pr.C₁) * Real.log M ^ 2) ≤ torusDist x z ∧
    (torusDist x z : ℝ) ≤ 2 * ((indexDist A A' : ℝ) + 1) * (M ^ (30 * pr.C₁) * Real.log M ^ 2)
  /-- The number of supertiles. -/
  count : (h.N₁ : ℝ) * h.N₂ ≤ (h.L : ℝ) ^ 2
  /-- (33.4) [low:I:4]. -/
  resid : ∀ ω, ResidOK lo.D₂ M (h.K M) h.tile (h.gd pr M ω).marked (h.rs ω)
  /-- Native minus reference at `i_w`. -/
  native : ∀ ω, ctNative h.Y h.u (h.v₀ ω) =
    respHam' ((h.R.leg 0).H0 ω) ((h.R.leg 0).z₀ ω) + (h.rs ω).Δ (h.out pr M ω 0)
  /-- The native law at `T`. -/
  law : Measurable (fun ω => h.v ω (h.kT pr M)) ∧ h.μ.map (fun ω => h.v ω (h.kT pr M)) =
    Measure.pi fun _ : Site h.L =>
      gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-lastTime M) / h.Y) / h.mass M))
  /-- (33.3) [low:I:3]. -/
  moment : ∀ S : Finset (TileIndex h.N₁ h.N₂), S.Nonempty →
    ∫⁻ ω in {ω | ∀ A ∈ S, 0 < (h.rs ω).B A},
      ENNReal.ofReal (Real.exp (lo.a₁ * ∑ A ∈ S, (h.rs ω).B A)) ∂h.μ ≤
        ENNReal.ofReal (Real.exp (-(pr.D₁ * Real.log M * S.card)))
  /-- The assigned lists of the ordinary levels and of the last family in the host, eligible under
  the window cost of (33.5) [inner:loss]. -/
  lists : (∀ j, 1 ≤ j → j ≤ pr.J M → WarmLists (h.R.ret 0) (fun ω => h.R.datAt ω 0 (h.R.ret 0))
      pr.H₁ h.Y (listCount (pr.τ / 200) pr.C₁ pr.Rs M j) (h.step M) (listBlock M) h.warm
      fun D => {ω | h.winCost pr M ω D ≤ cenU (pr.τ / 200) pr.C₁ pr.Rs M j}) ∧
    WarmLists (h.R.ret 0) (fun ω => h.R.datAt ω 0 (h.R.ret 0)) pr.H₁ h.Y (lastCount M)
      (h.step M) (listBlock M) h.warm
      fun D => {ω | h.winCost pr M ω D ≤ M * dPow M (-(35 / 100000))}
  /-- The positive root of the host and (27.11) [low:C:11]. -/
  entrance : ∀ ω ∈ h.warm, h.LowAt lo (1 / 4) pr.cv (tN h.R 0) h.G0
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
  /-- Two grid intervals after `i_w` and before `T_1` of scaled variances `σ²`, `e^{−40R}`, `σ =
  M^{−D_4}`, `D_4 = 2D_2 + 130`. -/
  free : h.R.ret 0 ≤ h.k₁ ∧ h.k₁ < h.k₂ ∧ h.k₂ < h.k₃ ∧ h.k₃ ≤ h.R.ret 1 ∧
    remVar (1 / h.K M) (gridTime (h.R.leg 0).g h.k₁) -
      remVar (1 / h.K M) (gridTime (h.R.leg 0).g h.k₂) = (M ^ (-(2 * lo.D₂ + 130))) ^ 2 ∧
    remVar (1 / h.K M) (gridTime (h.R.leg 0).g h.k₂) -
      remVar (1 / h.K M) (gridTime (h.R.leg 0).g h.k₃) = Real.exp (-(40 * cenR pr.c₃ M))
  /-- The start is late: `59Λ ≤ i_w`. -/
  startLate : 59 * Real.log M ≤ tN h.R 0
  /-- Every supertile holds a site. -/
  onto : Function.Surjective h.tile
  /-- (25.10) [low:A:10] for the native potential at the start. -/
  natDiag : h.NatDiag pr M

/-! ### The events of the closing, §33.7 -/

/-- The run estimates at every return, the last time included. -/
def RunGood (lo : LowPar) (pr : CenPar) (M : ℝ) (ω : h.Ω) : Prop :=
  ∀ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i ∧
    RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀ lo.κm i

/-- The recovered bounds of the last leg: from `203T_J` on the ceilings `K_t` of `J₀, J₆₀, J₁₂₀`
with the high bounds of order `4k`, and from the start of the leg the envelope with the constant
`C_X`. -/
def LastLeg (lo : LowPar) (pr : CenPar) (M : ℝ) (ω : h.Ω) : Prop :=
  LegNodes (pr.grow lo) (h.R.leg (pr.J M)) ω (tN h.R (pr.J M)) (h.sc (pr.J M)) (h.Gl (pr.J M))
      (h.R.ret (pr.J M + 1) - h.R.ret (pr.J M)) ∧
    ∀ j ≤ h.R.ret (pr.J M + 1) - h.R.ret (pr.J M),
      EnvLe ((h.R.leg (pr.J M)).dat ω j) (tN h.R (pr.J M) + lo.CX *
          (√(1 + ((h.R.leg (pr.J M)).t j - (h.R.leg (pr.J M)).t 0)) +
            ((h.R.leg (pr.J M)).t j - (h.R.leg (pr.J M)).t 0) * √(h.R.leg (pr.J M)).γ))
        (lo.CX * (1 + Real.log (2 + ((h.R.leg (pr.J M)).t j - (h.R.leg (pr.J M)).t 0))))

/-- The common event of §32 at the observation `J + 1`, with the bounds of the last leg. -/
def GrowGood (lo : LowPar) (pr : CenPar) (M : ℝ) (ω : h.Ω) : Prop :=
  GrowthGood (pr.grow lo) h.R ω (tN h.R) (Real.log M) h.sc h.Gl (pr.J M + 1) ∧ h.LastLeg lo pr M ω

/-- The protected lists and the native displacement at the ordinary return `j`. -/
def OrdGood (pr : CenPar) (M : ℝ) (j : ℕ) (ω : h.Ω) : Prop :=
  (∀ P, (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P → ∀ (root : ℤ × ℤ) (D : List (ℤ × ℤ)),
    toSite h.L root ∈ (h.rs ω).supp P →
    IsListFrom root (listCount (pr.τ / 200) pr.C₁ pr.Rs M j) (h.step M) (listBlock M) D →
    ListSpace (h.R.datAt ω (j - 1) (h.R.ret j)) D (pr.τ / 200 * tN h.R j / 2)) ∧
  ∀ k, h.R.ret 0 ≤ k → k ≤ h.R.ret j → ∀ x, |h.v ω k x - h.v₀ ω x| ≤ M ^ (-10 : ℝ)

/-- The warm requirements on a candidate: (33.7) [low:I:5] without the cost of failures, and the
tree cutoff `83p`. -/
def WarmCand (pr : CenPar) (M : ℝ) (ω : h.Ω) (S : Finset (TileIndex h.N₁ h.N₂)) : Prop :=
  S.Nonempty ∧ S ⊆ h.out pr M ω 0 ∧ treeCost S ≤ 83 * pVol h.L ∧
    ∑ A ∈ S, (h.rs ω).B A ≤ pr.H₃ * pVol h.L ∧ (S.card : ℝ) ≤ pr.H₃ * pVol h.L / Real.log M ∧
    ∑ A ∈ S with A ∉ (h.gd pr M ω).marked, (h.rs ω).B A ≤ M * dPow M (-(35 / 100000)) ∧
    (((h.rs ω).D S).rank : ℝ) ≤ M * dPow M (-(3 / 10000)) ∧
    (∀ j, 1 ≤ j → j ≤ pr.J M → ((comps ((h.gd pr M ω).act j) S).card : ℝ) ≤
      M * dPow M (-(74 / 100000)) / levelTime pr.C₁ pr.Rs M j) ∧
    ((comps ((h.gd pr M ω).act (pr.J M)) S).card : ℝ) ≤ dPow M (73 / 1000000)

/-- (33.7) [low:I:5] for every last component. -/
def ForestGood (pr : CenPar) (M : ℝ) (ω : h.Ω) : Prop :=
  ∀ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧
    (h.gd pr M ω).cost (pr.Tk M) (pr.J M + 1) S ≤ pr.H₃ * pVol h.L

/-- The weights `w^0 = 2|d_S| + M^{−D_3}`, `D_3 = D_2 + 17`. -/
def w0 (lo : LowPar) (M : ℝ) (ω : h.Ω) (S : Finset (TileIndex h.N₁ h.N₂)) (x : Site h.L) : ℝ :=
  2 * |(h.rs ω).d S x| + M ^ (-(lo.D₂ + 17))

/-- (33.10) [low:I:6] for a candidate and every extra site, in the form (31.8) [low:H:8]. -/
def ExtGood (lo : LowPar) (pr : CenPar) (M : ℝ) (ω : h.Ω)
    (S : Finset (TileIndex h.N₁ h.N₂)) : Prop :=
  ∀ (x₀ : Site h.L) (N : ℕ) (e : Fin N → Site h.L), Function.Injective e →
    (∀ i, e i ∈ h.nb M ω S ∨ e i = x₀) → lastLen0 M ≤ N →
    ExteriorBudget (lastLen0 M) (patchC (h.dT pr M ω) e) (fun i => h.w0 lo M ω S (e i))
      (M ^ 2 * dPow M (-(6 / 10000)))

/-- `d_* = ⌊a_*K⌋`. -/
def dStar (M : ℝ) : ℕ := ⌊aStar M * h.K M⌋₊

/-- The response of a candidate at `T`: sources with regularizer `e^{−b'T}` on the support and an
arbitrary singleton, with the low ceiling through order 30, and at most `d_*` directions on each
part at `T_J`. -/
def RespGood (lo : LowPar) (pr : CenPar) (M : ℝ) (ω : h.Ω)
    (S : Finset (TileIndex h.N₁ h.N₂)) : Prop :=
  (∀ x, SourceBoundOn (h.dT pr M ω) (srcSpace (projOn ((h.rs ω).supp S)) x)
    (Real.exp (-(pr.c₂ * aStar M * lastTime M))) (pr.k + 10)
    (srcOf lo.Sl pr.Hs)) ∧
  ∀ Q ∈ comps ((h.gd pr M ω).act (pr.J M)) S, SingLe (h.dT pr M ω) ((h.rs ω).supp Q) (h.dStar M)
    (Real.exp (-(pr.c₂ * aStar M * lastTime M)))

/-- `log Z_0` of (33.9) [inner:entry]. -/
def logZ (pr : CenPar) (M : ℝ) : ℝ :=
  pr.H₃ * (levelTime pr.C₁ pr.Rs M (pr.J M) + √(lastTime M) + lastTime M / √(h.K M) + Real.log M)

/-- The protected spaces of the last family at `T` in the buffer of a component. -/
def LastLists (pr : CenPar) (M : ℝ) (ω : h.Ω) (S : Finset (TileIndex h.N₁ h.N₂)) : Prop :=
  ∀ (root : ℤ × ℤ) (D : List (ℤ × ℤ)), IsListFrom root (lastCount M) (h.step M) (listBlock M) D →
    listSet h.L D ⊆ h.nb M ω S →
    ∃ W : Submodule ℝ (Site h.L → ℝ), W ≤ coordSp (listSet h.L D) ∧
      (1 - 1 / 50) * ((listSet h.L D).card : ℝ) ≤ Module.finrank ℝ W ∧
      ∀ v ∈ W, Real.exp (-(M * dPow M (-(22 / 100000)))) * ∑ z, v z ^ 2 ≤
        v ⬝ᵥ ((h.dT pr M ω).G.map Complex.im *ᵥ v)

/-- The diagonal average at `T` on all chains near a component. -/
def DiagGood (pr : CenPar) (M : ℝ) (ω : h.Ω) (S : Finset (TileIndex h.N₁ h.N₂)) : Prop :=
  ∀ root : ℤ × ℤ, toSite h.L root ∈ h.nb M ω S → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
    ChainLe (fun z => ‖((h.dT pr M ω).β : ℂ) * (h.dT pr M ω).ν (toSite h.L z) / (h.Y : ℂ) -
      ((h.v ω (h.kT pr M) (toSite h.L z) - h.u : ℝ) : ℂ)‖)
      (lastCount M) (h.step M) σ root ((lastCount M : ℕ) / 10 ^ 5)

/-- The pre-test event at `T`. -/
def PreT (lo : LowPar) (pr : CenPar) (M : ℝ) : Set h.Ω :=
  {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo pr M ω ∧ h.GrowGood lo pr M ω ∧
    h.ForestGood pr M ω ∧ LogCapLe (h.dT pr M ω) (h.logZ pr M) ∧ ∀ S ∈ h.last pr M ω,
      h.ExtGood lo pr M ω S ∧ h.RespGood lo pr M ω S ∧ h.LastLists pr M ω S ∧ h.DiagGood pr M ω S}

/-- (33.12) [low:I:8] for every last component. -/
def LastPass (pr : CenPar) (M : ℝ) : Set h.Ω :=
  {ω | ∀ S ∈ h.last pr M ω, Tests h.R h.rs (cenTau pr.c₃ M) ω (pr.J M + 1) S}

/-- The comparisons at `T^-` with slack one half, accuracy `e/2`. -/
def CmpT (lo : LowPar) (pr : CenPar) (e M : ℝ) : Set h.Ω :=
  {ω | h.CmpAt lo (1 / 2) e (lastTime M) (h.cg (pr.J M + 1)) (h.dT pr M ω)}

/-- The low data at `T^-` with slack one half, accuracy `e/2`. -/
def LowT (lo : LowPar) (pr : CenPar) (e M : ℝ) : Set h.Ω :=
  {ω | h.LowAt lo (1 / 2) e (lastTime M) (h.cg (pr.J M + 1)) (h.dT pr M ω)}

/-- `J₀, J₆₀ ≤ C_ent/2` at `T^-` come from the recovery on the last leg: `T ≥ 203T_J`, the
ceilings are `K_t`, and `2K_t ≤ C_ent`. -/
theorem lowT_of_lastLeg {lo : LowPar} {pr : CenPar} {e M : ℝ} {ω : h.Ω} (hR : h.R.OK)
    (hK : 2 * lo.Kt ≤ lo.Cent) (hT : tN h.R (pr.J M + 1) = lastTime M)
    (h203 : 203 * tN h.R (pr.J M) ≤ lastTime M) (hc : ω ∈ h.CmpT lo pr e M)
    (hl : h.LastLeg lo pr M ω) : ω ∈ h.LowT lo pr e M := by
  have hlt := hR.1 (Nat.lt_succ_self (pr.J M))
  have hk := hR.2.1 (pr.J M)
  obtain ⟨-, -, -, hg, -⟩ := hR.2.2.1 (pr.J M)
  have ht : (h.R.leg (pr.J M)).t (h.R.ret (pr.J M + 1) - h.R.ret (pr.J M)) = lastTime M := by
    rw [← hT]
    unfold Run.t tN
    rw [hg, hk]
    congr 1
    simp only [Nat.succ_eq_add_one] at hlt
    omega
  obtain ⟨-, n0, n60, -⟩ := hl.1 _ le_rfl (by rw [ht]; exact h203)
  exact h.lowAt_of_cmp hc (n0.trans (by change lo.Kt ≤ _; linarith))
    (n60.trans (by change lo.Kt ≤ _; linarith))

end CenHost

end Anderson2D.Inner
