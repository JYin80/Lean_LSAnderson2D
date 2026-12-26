module

public import AndersonEdge.Assembly.Columns
public import AndersonEdge.Common.Tiles
public import AndersonEdge.Common.LegRun
public import AndersonEdge.Glue.Lists
public import AndersonEdge.Hybrid.InitialTrace
public import AndersonEdge.Jump.Output
public import AndersonEdge.Lower.ScheduleReturns
public import AndersonEdge.Lower.Family
public import AndersonEdge.Native.Event
public import AndersonEdge.Returns.PatchBlocks
public import AndersonEdge.Sources.Start

/-!
# The path of the inward schedule

§43.4 [sub:joint-4]: one native path with the residuals of the selected tiles, the outstanding set
after every level of (31.3) [eq:R3], and the record of a stage. Stage `0` is the time `s_w`, stage
`1` the time `i`, and stage `n + 1` the level `n`. A stage is read twice at its node: before the
change, with the operator of the leg that ends there, and after the change.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return Anderson2D.Stage AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The parameters of (L) [eq:lower] with the mesh: the size `u`, the clock `T`, the mass `M`, the
distance `d` to the edge, and `h² = uγ`, (15.4) [eq:dictionary]. -/
structure HostPar where
  /-- The size `u`. -/
  u : ℝ
  /-- The clock `T`. -/
  T : ℝ
  /-- The mass `M`. -/
  M : ℝ
  /-- The distance to the edge. -/
  d : ℝ

/-- The mesh `h = e^{−X/2}` of (15.4) [eq:dictionary]. -/
def HostPar.h (H : HostPar) : ℝ := Real.exp (-(edgeLog H.u (edgeVar H.M H.T) / 2))

/-- A list of `k` columns on the sites of the torus of side `l`. -/
abbrev ListIx (l : ℕ) : Type := Σ k : ℕ, Matrix (Site l) (Fin k) ℝ

/-- The list has a site of a support within the scaled distance `ρ` of `x₀`. -/
def ListIx.Near {l : ℕ} (s : ListIx l) (h ρ : ℝ) (x₀ : Site l) : Prop :=
  ∃ x j, s.2 x j ≠ 0 ∧ h * torusDist x x₀ ≤ ρ

/-- The sites on every host at which a column of a list may be placed, §36.1 [inw:30.1]: the
candidates in the designated boxes, one box for every cell of scaled side `u^{−10}`. The family is
fixed before the lists. -/
abbrev SiteFam : Type := HostPar → ∀ l : ℕ, Set (Site l)

/-- For every power `ρ` at most `u^{κ(1+ρ)}` sites of the family lie within the scaled distance
`u^ρ` of a site, §36.1 [inw:30.1]. -/
def SiteFam.Ok (𝒞 : SiteFam) (κ : ℝ) : Prop :=
  ∃ u₀ : ℝ, ∀ (H : HostPar) (l : ℕ) [NeZero l], u₀ ≤ H.u → ∀ ρ : ℝ, 0 ≤ ρ → ∀ x₀ : Site l,
    ({x ∈ 𝒞 H l | H.h * torusDist x x₀ ≤ H.u ^ ρ}.ncard : ℝ) ≤ H.u ^ (κ * (1 + ρ))

/-- What is fixed on every host before `c_*` and before the path: the protected lists of §43.2
[sub:joint-2], and the tests of §36.1 [inw:30.1] at a site for all late times. A test reads the
native field at the time `i`, standardized to variance one. -/
structure ListRule where
  /-- The constant of the lengths, of the separation, of the number of lists, and of the tests. -/
  κ : ℝ
  /-- The lists on the torus of side `l`. -/
  fam : HostPar → ∀ l : ℕ, Set (ListIx l)
  /-- The fields for which the tests at the site `c` fail; the times of the levels are given. -/
  bad : HostPar → (ℕ → ℝ) → ∀ l : ℕ, Site l → Set (Site l → ℝ)

/-- The bounds of a rule on one host: the lengths `k ≤ κuD^{−0.04}` of (31.4) [eq:R4], the columns
of (17.3) [eq:W3], and for every power `ρ` at most `e^{κ(1+ρ)k log u}` lists of length `k` within
the scaled distance `u^ρ` of a site; in the fine case the tests at a site fail with probability at
most `κe^{−100L}`, and they read the field within the scaled distance `e^{−2L}` of the site only. -/
structure ListRule.At (𝒲 : ListRule) (H : HostPar) (l : ℕ) [NeZero l] : Prop where
  /-- The lengths. -/
  len : ∀ s ∈ 𝒲.fam H l, 1 ≤ s.1 ∧ (s.1 : ℝ) ≤ 𝒲.κ * H.u * scaleD H.u ^ (-(4 / 100) : ℝ)
  /-- The columns. -/
  cols : ∀ s ∈ 𝒲.fam H l, PrimaryList (5 / 4 * H.h) H.u 𝒲.κ⁻¹ 𝒲.κ s.2
  /-- The lists of one length near a site are finitely many, and their number. -/
  count : ∀ ρ : ℝ, 0 ≤ ρ → ∀ (x₀ : Site l) (k : ℕ),
    {s ∈ 𝒲.fam H l | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀}.Finite ∧
      ({s ∈ 𝒲.fam H l | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀}.ncard : ℝ) ≤
        Real.exp (𝒲.κ * (1 + ρ) * k * Real.log H.u)
  /-- The tests: measurable, rarely failing, local. -/
  tests : ∀ τ : ℕ → ℝ, RoundedTimes H.u τ → H.h < Real.exp (-sizeCut H.u) → ∀ c : Site l,
    MeasurableSet (𝒲.bad H τ l c) ∧
      stdGauss (Site l) (𝒲.bad H τ l c) ≤
        ENNReal.ofReal (𝒲.κ * Real.exp (-(100 * listCost H.u))) ∧
      ∀ X X' : Site l → ℝ, (∀ x, H.h * torusDist c x ≤ Real.exp (-(2 * listCost H.u)) →
        X x = X' x) → (X ∈ 𝒲.bad H τ l c ↔ X' ∈ 𝒲.bad H τ l c)

/-- A rule is admissible if its bounds hold on every host with `u` large. -/
def ListRule.Ok (𝒲 : ListRule) : Prop :=
  1 ≤ 𝒲.κ ∧ ∃ u₀ : ℝ, ∀ (H : HostPar) (l : ℕ) [NeZero l], u₀ ≤ H.u → 𝒲.At H l

/-- The constants of the estimates at `s_w` that §38 [sec:growth] reads. -/
structure WarmConst where
  /-- The bound of `|log y|`. -/
  B₀ : ℝ
  /-- The constant of (33.4) [eq:L14]. -/
  Ct : ℝ
  /-- The constant of the separation of the sites in (33.4). -/
  c₁ : ℝ
  /-- The power of `u` in the bound of a weight in (33.4). -/
  C₁ : ℝ

/-- The constants at `s_w` are positive and cover the sites and the weights of §36 [sec:centers]:
the separation `e^{−L}/16` and the weights `u^κe^{−L}`. -/
def WarmConst.Ok (w : WarmConst) (κ : ℝ) : Prop :=
  0 ≤ w.B₀ ∧ 0 < w.Ct ∧ 0 < w.c₁ ∧ w.c₁ ≤ 1 / 16 ∧ κ ≤ w.C₁

/-- The families of weighted sites of (33.4) [eq:L14] on a host of size `u` and mesh `h` with the
center `m₀`, `g₀ = Re m₀`: distinct sites, weights of total at most `u^{1.1}`; in the fine case the
separation `c₁e^{−L}`, the weights at most `u^{C₁}e^{−L}` and `g = g₀`; in the literal case `g = 0`.
-/
structure WarmFam (c₁ C₁ u h g₀ : ℝ) {l N : ℕ} (w : Fin N → ℝ) (x : Fin N → Site l) (g : ℝ) :
    Prop where
  /-- The sites are distinct. -/
  inj : Function.Injective x
  /-- The weights are nonnegative. -/
  nonneg : ∀ j, 0 ≤ w j
  /-- The total weight. -/
  total : ∑ j, w j ≤ u ^ (1.1 : ℝ)
  /-- The fine case and the literal case. -/
  case : (sizeCut u < Real.log (1 / h) ∧ g = g₀ ∧
      (∀ i j, i ≠ j → c₁ * Real.exp (-listCost u) ≤ h * torusDist (x i) (x j)) ∧
      ∀ j, w j ≤ u ^ C₁ * Real.exp (-listCost u)) ∨
    (Real.log (1 / h) ≤ sizeCut u ∧ g = 0)

/-- The estimates of a state at `s_w` that §38 [sec:growth] starts from: `|log y| ≤ B₀` at every
site, the size of the scalar `Re m₀`, and (33.4) [eq:L14] for all families of weighted sites at
once. The labels of a component are selected at `i` and are not known at `s_w`. -/
structure WarmState (w : WarmConst) (u h : ℝ) (m₀ : ℂ) {l : ℕ} [NeZero l] (d : RespData l) :
    Prop where
  /-- The field from below and from above. -/
  logy : ∀ x, |Real.log (d.y x)| ≤ w.B₀
  /-- The real part of the center. -/
  scalar : |m₀.re| ≤ 2 * u
  /-- (33.4) [eq:L14]. -/
  trace : ∀ (N : ℕ) (v : Fin N → ℝ) (x : Fin N → Site l) (g : ℝ),
    WarmFam w.c₁ w.C₁ u h m₀.re v x g →
      Anderson2D.Growth.smoothTrace (centM v x d.G g) + ∑ j, ‖centM v x d.G g j j‖ ≤
        w.Ct * (1 + Real.log u + sizeCut u) * u ^ (1.1 : ℝ)

/-- The arcs of a partition are labelled in cyclic order on both axes, as a return reads them. -/
def CyclicArcs {l : ℕ} (G : CellGrid l) : Prop :=
  (∀ s : ZMod l, (G.cx (s + 1)).val = (G.cx s).val ∨
    (G.cx (s + 1)).val = ((G.cx s).val + 1) % G.k₁) ∧
  ∀ s : ZMod l, (G.cy (s + 1)).val = (G.cy s).val ∨
    (G.cy (s + 1)).val = ((G.cy s).val + 1) % G.k₂

/-- The constants of the record of a stage: the low data, the high order and its constant for every
stage, after the change at its node and before it, and the constants of §43.3 [sub:joint-3] and of
the removal tests. -/
structure StageConst where
  /-- The low data at the stage. -/
  c : ℕ → LegLow
  /-- The high order at the stage. -/
  k : ℕ → ℕ
  /-- The constant of the high order. -/
  Ck : ℕ → ℝ
  /-- The low data at the end of the leg from the stage. -/
  cl : ℕ → LegLow
  /-- The constant of the high order at the end of the leg from the stage. -/
  Chl : ℕ → ℝ
  /-- The empirical error at the end of the leg from the stage. -/
  el : ℕ → ℝ
  /-- The constant `C` of (34.1) [eq:L15] for the leg from the stage. -/
  Cl : ℕ → ℝ
  /-- The constant `C_D` of (34.1) [eq:L15] for the leg from the stage. -/
  CD : ℕ → ℝ
  /-- The constant of (34.4) [eq:L17]. -/
  CG : ℝ
  /-- The exponent `θ` of the removal tests. -/
  θ : ℝ
  /-- The constant of the logarithm of the entries. -/
  Cb : ℝ
  /-- The empirical error at the stage. -/
  e : ℕ → ℝ
  /-- The rule of the protected lists and of the tests. -/
  rule : ListRule
  /-- The constant `c` of the dimension `ck/log(2 + k)` that is kept from a list of length `k`. -/
  cV : ℝ
  /-- The constant `C_*` of (43.1) [eq:L43]. -/
  CL : ℝ
  /-- The ceiling of the fourth norms on the lists at the stage. -/
  C4 : ℕ → ℝ
  /-- The constants of the estimates at `s_w`. -/
  w : WarmConst

/-- The slope of the removal test at a level: one at the ordinary levels and `a_s` at the late round
`s`, (31.3) [eq:R3]. -/
def levelSlope (u : ℝ) (n : ℕ) : ℝ := if n ≤ numOrd then 1 else lateSlope u (n - numOrd)

/-- The logarithm of the entries after the change at a stage: `C(1 + log u)` at `s_w`,
`C(1 + √i + log u)` at `i`, and `C(1 + θa_nT_n)` at the level `n`, after (42.4) [eq:L38]. -/
def StageConst.b (K : StageConst) (u : ℝ) (τ : ℕ → ℝ) : ℕ → ℝ
  | 0 => K.Cb * (1 + Real.log u)
  | 1 => K.Cb * (1 + √(insertTime u) + Real.log u)
  | n + 2 => K.Cb * (1 + K.θ * levelSlope u (n + 1) * τ (n + 1))

/-- The logarithm of the entries at the end of the leg from the stage `m`, at the time `t`, before
the change there: (34.1) [eq:L15] with `log(1 + |G| + 1/y)` at the start of the leg. The coefficient
of the root does not depend on `C_D`, because `C_D√(p/u) ≤ 1` on the path. -/
def StageConst.bl (K : StageConst) (u : ℝ) (τ : ℕ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  K.Cl m * (1 + K.b u τ m) + √(1 + t) + K.CD m * ((1 + t) / √u)

/-- The boxes of a component with one label for each box, §36 [sec:centers]: the site of the box
before the choice, the selected site, and the weight. -/
structure SiteLabels (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type) where
  /-- The number of boxes. -/
  num : Finset (TileIndex kt kt) → ℕ
  /-- The nominal site of a box. -/
  nom : ∀ S, Fin (num S) → Site l
  /-- The selected site of a box. -/
  site : ∀ S, GridSpace (Site l) n Ωs → Fin (num S) → Site l
  /-- The weight of a box. -/
  wt : ∀ S, GridSpace (Site l) n Ωs → Fin (num S) → ℝ

/-- The data of the path on a native grid. -/
structure AsmPath (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] where
  /-- The laws of the seeds. -/
  P : ∀ k, Measure (Ωs k)
  /-- The laws of the seeds are probabilities. -/
  prob : ∀ k, IsProbabilityMeasure (P k)
  /-- The native grid; its last node is the time `T`. -/
  g : GridNodes n
  /-- The node of the physical time zero. -/
  n₀ : ℕ
  /-- The node of a stage. -/
  nd : ℕ → ℕ
  /-- The times of the levels, (31.3) [eq:R3], rounded. -/
  τ : ℕ → ℝ
  /-- The region of a tile. -/
  Fa : TileIndex kt kt → Finset (Site l)
  /-- The distance of tiles. -/
  ds : TileIndex kt kt → TileIndex kt kt → ℝ
  /-- The charges of (32.4) [eq:L9]. -/
  B : GridSpace (Site l) n Ωs → TileIndex kt kt → ℝ
  /-- The signed blocks of a tile, (32.5) [eq:L10] and (33.1) [eq:L11]; they do not change at `i`.
  -/
  Rs : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ
  /-- The marked diagonal `e` of a tile, (35.3) [eq:I3]. -/
  e : GridSpace (Site l) n Ωs → TileIndex kt kt → Site l → ℝ
  /-- The moved diagonal `Pe` of a tile, (35.4) [eq:I4]. -/
  Pe : GridSpace (Site l) n Ωs → TileIndex kt kt → Site l → ℝ
  /-- The boxes and the selected sites of the components; `Pe` lives on the selected sites. -/
  Y : SiteLabels l kt n Ωs
  /-- The center `m₀`. -/
  m₀ : ℂ
  /-- The partition at a stage. -/
  G : ℕ → CellGrid l
  /-- The dimension that is kept from a list of a given length, §43.2 [sub:joint-2]. -/
  dm : ℕ → ℕ
  /-- The orthonormal frames of the lists, chosen at `s_w`, §43.2 [sub:joint-2]. -/
  V : ∀ s : ListIx l, GridSpace (Site l) n Ωs → Matrix (Fin s.1) (Fin (dm s.1)) ℝ

namespace AsmPath

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar)

instance (k : Fin (n + 1)) : IsProbabilityMeasure (Q.P k) := Q.prob k

/-- The residual of a tile, the signed blocks and a diagonal: before (`0`) and after (`1`) the
change at `i`. -/
def R (r : ℕ) (ω : GridSpace (Site l) n Ωs) (a : TileIndex kt kt) :
    Matrix (Site l) (Site l) ℂ :=
  Q.Rs ω a + diagonal fun x => ((if r = 0 then Q.e ω a x else Q.Pe ω a x : ℝ) : ℂ)

/-- The physical time of a stage. -/
def t (m : ℕ) : ℝ := physTime Q.g H.h (Q.nd m)

/-- The native potential at the node of `i`, from the physical time zero on, standardized to
variance one, §36.1 [inw:30.1]: `√M' Z` with `(M')^{−1} = (h²/u)(1 − e^{−i})`. -/
def std (ω : GridSpace (Site l) n Ωs) (x : Site l) : ℝ :=
  √(H.u / (H.h ^ 2 * (1 - Real.exp (-(gridTime Q.g (Q.nd 1) - gridTime Q.g Q.n₀))))) *
    nativeX Q.g (1 / H.u) Q.n₀ (Q.nd 1) ω x

/-- The state at the node `j` when the residuals `R r` of the tiles in `A` are present. -/
def stAt (r j : ℕ) (A : Finset (TileIndex kt kt)) (ω : GridSpace (Site l) n Ωs) : RespData l :=
  nodeSt Q.g H.u (4 - H.d) Q.n₀ (tileOp (Q.R r ω) A) j ω

/-- The removal of the part `S` from the outstanding set `A` at the level `n` succeeds: the tests
before (42.4) [eq:L38] with the exponent `θa_n`. -/
def passes (r : ℕ) (A S : Finset (TileIndex kt kt)) (ω : GridSpace (Site l) n Ωs) : Prop :=
  Success (Q.stAt H 1 (Q.nd (r + 1)) A ω) (tilePt (Q.R 1 ω) S) (tileReg Q.Fa S)
    (K.θ * levelSlope H.u r) (Q.τ r) (-(2 * Real.log H.h))

open Classical in
/-- The outstanding set after the level `n` by the rule of §31.2: at an ordinary level a part is
removed if it is eligible and passes, at a late round every part of weight at most the threshold is
removed. -/
def out (ω : GridSpace (Site l) n Ωs) : ℕ → Finset (TileIndex kt kt)
  | 0 => Finset.univ.filter fun x => 0 < Q.B ω x
  | r + 1 => (out ω r).filter fun x =>
      let S := partOf (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) (r + 1)) (out ω r) x
      if r + 1 ≤ numOrd then
        Eligible (schedLevels H.u Q.τ) Q.ds (Q.B ω) (r + 1) S → ¬ Q.passes K H (r + 1) (out ω r) S ω
      else levelCut H.u (r + 1) < ∑ y ∈ S, Q.B ω y

/-- The failure of the part `S` at the level `n`, the event of (43.2) [eq:L45]. -/
def Fail (r : ℕ) (S : Finset (TileIndex kt kt)) : Set (GridSpace (Site l) n Ωs) :=
  {ω | ¬ Q.passes K H r (Q.out K H ω (r - 1)) S ω}

/-- The rule of the path is the process of §31.2 for the failures `Fail`. -/
theorem out_eq_alive (ω : GridSpace (Site l) n Ωs) (r : ℕ) :
    Q.out K H ω r = alive (schedLevels H.u Q.τ) Q.ds (Q.B ω) (fun k S => ω ∈ Q.Fail K H k S) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [out, alive, ← ih]
    ext x
    simp only [Finset.mem_filter]
    exact Iff.rfl

/-- The outstanding set at a stage: after the last round, which tests every remaining part, nothing
is outstanding, §43.5 [sub:joint-5]. -/
def left (ω : GridSpace (Site l) n Ωs) (m : ℕ) : Finset (TileIndex kt kt) :=
  if m ≤ lastLevel then Q.out K H ω (m - 1) else ∅

/-- The operator after the change at a stage. -/
def op (m : ℕ) (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ :=
  tileOp (Q.R (min m 1) ω) (Q.left K H ω m)

/-- The part of the record of a stage that starts the next leg. -/
structure StartRec (m : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop where
  /-- Root, gap `1/16`, masses, form, low and high moments, the logarithm of the entries, the
  empirical error. -/
  state : StartState (K.c m) (K.k m) (K.Ck m) (K.b H.u Q.τ m) (K.e m) Q.m₀ (Q.G m) (Q.op K H m ω)
    (4 - H.d) (1 / H.u) (gridTime Q.g (Q.nd m)) (nodePt Q.g H.u Q.n₀ (Q.nd m) ω).1
  /-- The initial estimate (34.4) [eq:L17] of the sources. -/
  kernel : KernelStart (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd m) ω) K.CG
    (Q.t H m) (-(2 * Real.log H.h))

/-- The estimates at `s_w` that §38 [sec:growth] starts from, on the path. -/
def WarmRec (ω : GridSpace (Site l) n Ωs) : Prop :=
  WarmState K.w H.u H.h Q.m₀ (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 0) ω)

/-- The estimates of a state at the end of the leg from the stage `m`, at the node of the stage
`m + 1` and with the operator of the leg, before the change there: root, gap `1/32`, masses, form,
low and high moments, the logarithm of the entries, the empirical error. -/
def LeftState (m : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  StartState (K.cl m) (K.k m) (K.Chl m) (K.bl H.u Q.τ m (Q.t H (m + 1))) (K.el m) Q.m₀ (Q.G (m + 1))
    (Q.op K H m ω) (4 - H.d) (1 / H.u) (gridTime Q.g (Q.nd (m + 1)))
    (nodePt Q.g H.u Q.n₀ (Q.nd (m + 1)) ω).1

/-- The list `s` is protected at the stage `m`, §43.2 [sub:joint-2]: it is a list of the rule, and
one of the tiles near it is outstanding. When the last of these tiles is removed, the list is not
followed any more. -/
def Prot (m : ℕ) (ω : GridSpace (Site l) n Ωs) (s : ListIx l) : Prop :=
  s ∈ K.rule.fam H l ∧ ∃ a ∈ Q.left K H ω m, ∃ z ∈ Q.Fa a, s.Near H.h (H.u ^ (2 : ℝ)) z

/-- The bounds of (43.1) [eq:L43] at the node `j` for the operator of the stage `m`, with the
constant `cg` of the Gram matrices and the ceiling `c4` of the fourth norms, on every protected
list of the stage `m`. -/
def ListAt (cg c4 : ℝ) (m j : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  let st := nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) j ω
  let t := physTime Q.g H.h j
  ∀ s : ListIx l, Q.Prot K H m ω s → ∀ f : Fin (Q.dm s.1) → ℝ,
    Real.exp (-(cg * (1 + Real.log H.u + √t + t / √H.u + t * s.1 / H.u))) * ∑ j, f j ^ 2 ≤
        f ⬝ᵥ (srcGram st (s.2 * Q.V s ω) *ᵥ f) ∧
      √(Fq st (colVec (s.2 * Q.V s ω) f)) ≤ c4 * Rq st (colVec (s.2 * Q.V s ω) f)

/-- (43.1) [eq:L43] at a stage, after the change: every leg adds its loss once. -/
def ListRec (m : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  Q.ListAt K H (K.CL * (m + 1)) (K.C4 m) m (Q.nd m) ω

/-- (43.1) [eq:L43] at the end of the leg from the stage `m`, before the change there: half of the
loss of the leg, and half of the next ceiling. -/
def LeftLists (m : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  Q.ListAt K H (K.CL * (m + 3 / 2)) (K.C4 (m + 1) / 2) m (Q.nd (m + 1)) ω

/-- **The estimates through the left limit** at the node of the stage `m + 1`, that is at the level
`m` if `m ≥ 1`: (43.2) [eq:L45] and the late tests of the level read them on the set that is still
outstanding. -/
structure LeftRec (m : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop where
  /-- The state before the change. -/
  state : Q.LeftState K H m ω
  /-- The lists before the change. -/
  lists : Q.LeftLists K H m ω

/-- The part `S` is tested at the late level `r`, §31.2: it is a part of the outstanding set, and
its weight is at most the threshold unless the round is the last one, which tests every part. -/
def Tested (r : ℕ) (S : Finset (TileIndex kt kt)) (ω : GridSpace (Site l) n Ωs) : Prop :=
  S ∈ partsIn (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) r) (Q.out K H ω (r - 1)) ∧
    (r = lastLevel ∨ ∑ y ∈ S, Q.B ω y ≤ levelCut H.u r)

/-- No tested part fails at the level `r`. -/
def LateRec (r : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  ∀ S, Q.Tested K H r S ω → ω ∉ Q.Fail K H r S

/-- **The record of a stage**: what is known on the path at the node of the stage `m`, §§43.3, 43.4
[sub:joint-4], first through the left limit with the operator of the leg that ends there, then after
the change. -/
structure Rec (m : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop where
  /-- The estimates through the left limit at the node. -/
  left : ∀ r, m = r + 1 → Q.LeftRec K H r ω
  /-- The start of the next leg. -/
  start : Q.StartRec K H m ω
  /-- The lists that are protected after the change. -/
  lists : Q.ListRec K H m ω
  /-- At a late round every tested part passes. -/
  late : ∀ r, m = r + 1 → numOrd < r → Q.LateRec K H r ω
  /-- The estimates at `s_w`. -/
  warm : m = 0 → Q.WarmRec K H ω

/-- The path has reached the stage `m`: the records of all stages up to `m`. It decreases in `m`.
`Reach (n + 1)` contains the estimates through the left limit at the level `n`, by `Rec.left`. -/
def Reach (m : ℕ) : Set (GridSpace (Site l) n Ωs) := {ω | ∀ j ≤ m, Q.Rec K H j ω}

/-- The native events of the guard of (43.2) [eq:L45], §43.4 [sub:joint-4]: a decreasing family,
known at the levels, whose exceptional probability is charged once on the original law. -/
structure NatEvents (A₀ : ℝ) (𝒩 : ℕ → Set (GridSpace (Site l) n Ωs)) : Prop where
  /-- The event of the level `r` is known at its node. -/
  meas : ∀ r, MeasurableSet[gridPast (Q.nd (r + 1))] (𝒩 r)
  /-- The events decrease. -/
  anti : Antitone 𝒩
  /-- One failure for all levels. -/
  fail : gridMeasure Q.P (⋂ r, 𝒩 r)ᶜ ≤ ENNReal.ofReal (Real.exp (-((A₀ + 5) * H.T)))

/-- The guard of (43.2) [eq:L45] at the level `r`: the records through the level, the left limit
included, and the native event of the level. -/
def guard (𝒩 : ℕ → Set (GridSpace (Site l) n Ωs)) (r : ℕ) : Set (GridSpace (Site l) n Ωs) :=
  Q.Reach K H (r + 1) ∩ 𝒩 r

/-- The event of (43.3) [eq:L46] on the whole path: every component that is incoming on the guard
satisfies the bounds (31.10) [eq:R10]. -/
def Forest (𝒩 : ℕ → Set (GridSpace (Site l) n Ωs)) (a b Γ : ℝ) : Set (GridSpace (Site l) n Ωs) :=
  {ω | ∀ r S, 1 ≤ r → r ≤ lastLevel →
    ω ∈ incomingSet (schedLevels H.u Q.τ) Q.ds Q.B (Q.Fail K H) (Q.guard K H 𝒩) r S →
    ForestBounds (schedLevels H.u Q.τ) Q.ds (Q.B ω) r S a b (actFloor H.u) Γ H.T}

/-- The residuals of the tiles before and after the change at `i`, §§32, 33 and 35: the split into
signed blocks and one diagonal, the layers, the link of rank and charge, the norms of the diagonal,
and the rule of the change. The marked set is that of §31.2, a function of the charges. -/
structure Resid (κ : ℝ) : Prop where
  /-- The blocks and the diagonal are known at `s_w`, the moved diagonal at `i`. -/
  meas : (∀ a, Measurable[gridPast (Q.nd 0)] fun ω => Q.Rs ω a) ∧
    (∀ a, Measurable[gridPast (Q.nd 0)] fun ω => Q.e ω a) ∧
    ∀ a, Measurable[gridPast (Q.nd 1)] fun ω => Q.Pe ω a
  /-- The blocks are real symmetric, with rows of polynomial size. -/
  real : ∀ ω a, RealSym (Q.Rs ω a) ∧ ∀ x, ∑ z, ‖Q.Rs ω a x z‖ ≤ H.u ^ κ
  /-- Everything is supported on the tile, and it is zero without a charge. -/
  supp : ∀ ω a, (∀ x z, Q.Rs ω a x z ≠ 0 → x ∈ Q.Fa a ∧ z ∈ Q.Fa a) ∧
    (∀ x, Q.e ω a x ≠ 0 ∨ Q.Pe ω a x ≠ 0 → x ∈ Q.Fa a) ∧
    (Q.B ω a = 0 → Q.Rs ω a = 0 ∧ Q.e ω a = 0 ∧ Q.Pe ω a = 0)
  /-- (33.1) [eq:L11]: a marked tile has only the diagonal, an unmarked one only the blocks. -/
  split : ∀ ω a, (a ∈ markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω) → Q.Rs ω a = 0) ∧
    (a ∉ markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω) → Q.e ω a = 0 ∧ Q.Pe ω a = 0)
  /-- The signed layers of every set of tiles, (35.2) [eq:I2]. -/
  layers : ∀ ω (S : Finset (TileIndex kt kt)), ∃ (nl : ℕ) (cg : Fin nl → CellGrid l)
    (Bl : Fin nl → Matrix (Site l) (Site l) ℂ), SignedLayers H.h (H.u ^ κ) cg Bl ∧
      ∑ a ∈ S, Q.Rs ω a = ∑ j, Bl j
  /-- The rank against the charge, (31.2) [eq:R2]: `D^{0.000016}B` always, and `D^{−0.00018}B` if
  the charge is at most `uD^{−0.0105}`. -/
  rank : ∀ ω a, ((Q.Rs ω a).rank : ℝ) ≤ scaleD H.u ^ (0.000016 : ℝ) * Q.B ω a ∧
    (Q.B ω a ≤ H.u * scaleD H.u ^ (-(0.0105 : ℝ)) →
      ((Q.Rs ω a).rank : ℝ) ≤ scaleD H.u ^ (-(0.00018 : ℝ)) * Q.B ω a)
  /-- The columns of the blocks, (32.3) [eq:L8] and (42.1) [eq:L35], as functions of the past at
  `s_w`: the sum of the squared first norms is at most `u^κ`, and the number of columns has the two
  bounds of the rank. -/
  factor : ∀ a, ∃ (N : ℕ) (W : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin N) ℝ)
    (s : GridSpace (Site l) n Ωs → Fin N → ℝ) (r : GridSpace (Site l) n Ωs → ℕ),
    (Measurable[gridPast (Q.nd 0)] W ∧ Measurable[gridPast (Q.nd 0)] s ∧
      Measurable[gridPast (Q.nd 0)] r) ∧ ∀ ω,
      BlockCols (H.u ^ κ) (Q.Fa a) (Q.Rs ω a) (W ω) (s ω) (r ω) ∧
      (r ω : ℝ) ≤ scaleD H.u ^ (0.000016 : ℝ) * Q.B ω a ∧
      (Q.B ω a ≤ H.u * scaleD H.u ^ (-(0.0105 : ℝ)) →
        (r ω : ℝ) ≤ scaleD H.u ^ (-(0.00018 : ℝ)) * Q.B ω a)
  /-- The local second norm of the diagonal of every set of tiles, (35.3) [eq:I3]. -/
  localSq : ∀ ω (S : Finset (TileIndex kt kt)),
    LocalDiag H.h (H.u ^ κ) fun x => ∑ a ∈ S, Q.e ω a x
  /-- The first and the second norm of the diagonal of a set of tiles against its charge, (33.2)
  [eq:L12]. -/
  mass : ∀ ω (S : Finset (TileIndex kt kt)),
    ∑ x, |∑ a ∈ S, Q.e ω a x| ≤ H.u ^ (0.025 : ℝ) * ∑ a ∈ S, Q.B ω a ∧
      ∑ x, (∑ a ∈ S, Q.e ω a x) ^ 2 ≤ 2 * (H.h ^ 2 / H.u) * ∑ a ∈ S, Q.B ω a
  /-- The mass of the diagonal near a site, from the sparsity of §35.1 [sub:compress-2]. -/
  near : ∀ ω (S : Finset (TileIndex kt kt)) (x : Site l),
    ∑ z with H.h * torusDist x z ≤ Real.exp (100 * insertTime H.u),
      |∑ a ∈ S, Q.e ω a z| ≤ H.u ^ κ
  /-- The change at `i`, (35.4) [eq:I4], for the diagonal of every set of tiles. -/
  jump : ∀ ω (S : Finset (TileIndex kt kt)), JumpRule H.h (listCost H.u) (sizeCut H.u)
    (fun x => ∑ a ∈ S, Q.e ω a x) fun x => ∑ a ∈ S, Q.Pe ω a x

/-- What §§38 to 41 read of the choice of §36 [sec:centers] for the component `S` at one
realization. The labels are those of all boxes in the buffer of the component, also where the
diagonal vanishes: one site for each box, the moved diagonal of the component on these sites, a
label at a site of the family `𝒞` near every site of the buffer, few moved boxes near their nominal
sites, a separation of the sites, weights that dominate the diagonal with the sum `u^{1.1}`, and the
number of labels. -/
structure Good (κ : ℝ) (𝒞 : SiteFam) (S : Finset (TileIndex kt kt)) (ω : GridSpace (Site l) n Ωs) :
    Prop where
  /-- One site for each box. -/
  inj : Function.Injective (Q.Y.site S ω)
  /-- The sites lie in the buffer of the component. -/
  mem : ∀ j, ∃ a ∈ S, ∃ z ∈ Q.Fa a, H.h * torusDist (Q.Y.site S ω j) z ≤ H.u ^ 2 + 2 * H.u ^ κ
  /-- Every site within the scaled distance `u²` of the component has a label near it, at a site of
  the family, §36.1 [inw:30.1]. -/
  dense : ∀ a ∈ S, ∀ z ∈ Q.Fa a, ∀ x, H.h * torusDist x z ≤ H.u ^ 2 →
    ∃ j, Q.Y.site S ω j ∈ 𝒞 H l ∧ H.h * torusDist x (Q.Y.site S ω j) ≤ 5 * (H.u ^ 10)⁻¹
  /-- The moved diagonal of the component is supported on the sites. -/
  supp : ∀ x, ∑ a ∈ S, Q.Pe ω a x ≠ 0 → ∃ j, Q.Y.site S ω j = x
  /-- The number of the moved boxes: at most `u²` in each of the tiles of the buffer. -/
  moved : ((Finset.univ.filter fun j => Q.Y.site S ω j ≠ Q.Y.nom S j).card : ℝ) ≤
    S.card * H.u ^ 7
  /-- A moved site stays in the box of its nominal site. -/
  near : ∀ j, H.h * torusDist (Q.Y.site S ω j) (Q.Y.nom S j) ≤ 4 * Real.exp (-listCost H.u)
  /-- In the literal case nothing is moved. -/
  literal : Real.exp (-sizeCut H.u) ≤ H.h → Q.Y.site S ω = Q.Y.nom S
  /-- In the fine case the sites lie in the middle halves of different boxes, and so do the nominal
  sites. -/
  sep : H.h < Real.exp (-sizeCut H.u) → ∀ i j, i ≠ j →
    Real.exp (-listCost H.u) / 16 ≤ H.h * torusDist (Q.Y.site S ω i) (Q.Y.site S ω j) ∧
      Real.exp (-listCost H.u) / 16 ≤ H.h * torusDist (Q.Y.nom S i) (Q.Y.nom S j)
  /-- The weights dominate twice the diagonal. -/
  dom : ∀ j, 2 * |∑ a ∈ S, Q.Pe ω a (Q.Y.site S ω j)| < Q.Y.wt S ω j
  /-- The floor of the weights. -/
  floor : ∀ j, Real.exp (-(varCost H.u / 2)) ≤ Q.Y.wt S ω j
  /-- In the fine case every weight is at most `u^κe^{−L}`. -/
  top : H.h < Real.exp (-sizeCut H.u) → ∀ j, Q.Y.wt S ω j ≤ H.u ^ κ * Real.exp (-listCost H.u)
  /-- The sum of the weights. -/
  sum : ∑ j, Q.Y.wt S ω j ≤ H.u ^ (11 / 10 : ℝ)
  /-- The sum of the weights of the moved boxes. -/
  sum_moved : ∑ j with Q.Y.site S ω j ≠ Q.Y.nom S j, Q.Y.wt S ω j ≤
    Real.exp (-(listCost H.u / 2))
  /-- The number of labels. -/
  count : (Q.Y.num S : ℝ) ≤ Real.exp (κ * (sizeCut H.u + Real.log H.u))

/-- **§36 [sec:centers] on the path**: the weights are known at the node of `s_w` and the sites at
the node of `i`. Off one static event of the unconditional law they are good for every set of
charged tiles that a component can be, and in the fine case the native field at `i` passes the tests
of the rule at every selected site. -/
structure Centers (A₀ κ : ℝ) (𝒞 : SiteFam) (St : Set (GridSpace (Site l) n Ωs)) : Prop where
  /-- The sites are functions of the past at `i`, the weights of the past at `s_w`. -/
  meas : ∀ S j, (Measurable[gridPast (Q.nd 1)] fun ω => Q.Y.site S ω j) ∧
    Measurable[gridPast (Q.nd 0)] fun ω => Q.Y.wt S ω j
  /-- The event is known at `i`. -/
  event : MeasurableSet[gridPast (Q.nd 1)] St
  /-- Its failure: one part `e^{−T}` of the unit of the static events, so that the static events of
  §§39 [sec:determinant] and 41 [sec:witness] have room in the same unit. -/
  fail : gridMeasure Q.P Stᶜ ≤ ENNReal.ofReal (Real.exp (-((A₀ + 6) * H.T)))
  /-- The sites and the weights. -/
  good : ∀ ω ∈ St, ∀ S : Finset (TileIndex kt kt), (S.card : ℝ) ≤ H.u →
    ∑ a ∈ S, Q.B ω a ≤ H.u ^ (1.004 : ℝ) → (∀ a ∈ S, 0 < Q.B ω a) → Q.Good H κ 𝒞 S ω
  /-- The tests at the selected sites. -/
  tests : H.h < Real.exp (-sizeCut H.u) → ∀ ω ∈ St, ∀ S : Finset (TileIndex kt kt),
    (S.card : ℝ) ≤ H.u → ∑ a ∈ S, Q.B ω a ≤ H.u ^ (1.004 : ℝ) → (∀ a ∈ S, 0 < Q.B ω a) →
    ∀ j, Q.std H ω ∉ K.rule.bad H Q.τ l (Q.Y.site S ω j)

/-- The structural properties of the path, §§32, 33 and 43.4 [sub:joint-4]: the grid and the nodes,
the partitions, the tiles, the charges with (32.4) [eq:L9], the residuals with the change at `i`,
the selected sites, the frames of the lists. No estimate of a resolvent is part of it. `κ` is a
power of `u`, `𝒞` the family of the sites of the lists, `a` the rate of the charges, and `A₀` the
power of the failure of the choice of the sites. -/
structure Ok (A₀ κ : ℝ) (𝒞 : SiteFam) (a ε N0 AF D : ℝ) : Prop where
  /-- The native grid with the physical time zero at `n₀` and the time `T` at the last node. -/
  grid : ∃ Ng x : ℝ, NodeGrid ε l H.u H.h (4 - H.d) H.T Ng x N0 AF D Q.g Q.n₀
  /-- The nodes of the stages increase from `n₀` to the last node. -/
  nodes : Q.n₀ < Q.nd 0 ∧ (∀ m ≤ lastLevel, Q.nd m < Q.nd (m + 1)) ∧ Q.nd (lastLevel + 1) < n ∧
    ∀ m, lastLevel < m → Q.nd m = Q.nd (lastLevel + 1)
  /-- The time `s_w = 60 log u`, the time `i` rounded up by at most one unit, and the levels. -/
  times : Q.t H 0 = 60 * Real.log H.u ∧ (insertTime H.u ≤ Q.t H 1 ∧
    Q.t H 1 ≤ insertTime H.u + 1) ∧ RoundedTimes H.u Q.τ ∧
    ∀ r, 1 ≤ r → r ≤ lastLevel → Q.t H (r + 1) = Q.τ r
  /-- The partitions of the stages at the scale `ℓ = ue^{s/2}` of the node: at `s_w` that of the
  lifted start, §33 [sec:hybrid], and from `i` on rectangles of the cut torus with sides in `[ℓ/2,
  2ℓ]`, the range of the partitions of a leg in §15.1 [sub:continuation-1], in cyclic order. -/
  cells : (Q.G 0).Comparable (1 / 6) 46 (ellAt H.u (gridTime Q.g (Q.nd 0))) ∧
    ∀ m, 1 ≤ m → m ≤ lastLevel + 1 →
      ((Q.G m).Comparable (1 / 2) 2 (ellAt H.u (gridTime Q.g (Q.nd m))) ∧ CyclicArcs (Q.G m)) ∧
        ∀ I, Probe.cellSet (Q.G m) I ∈ cutRects (l := l) (Finset.range (l + 1))
  /-- The regions of the tiles, their distance and their number. -/
  tiles : (∀ a, (Q.Fa a).Nonempty) ∧ TileDist Q.ds (H.u ^ κ) ∧
    (∀ a b, (indexDist a b : ℝ) ≤ 3 + Q.ds a b) ∧ (kt : ℝ) * kt ≤ Real.exp (12 * H.T) ∧
    ∀ a b, ∀ x ∈ Q.Fa a, ∀ z ∈ Q.Fa b, Q.ds a b ≤ H.h * torusDist x z ∧
      H.h * torusDist x z ≤ Q.ds a b + 2 * H.u ^ κ
  /-- The charges are known at `s_w`, and a positive charge is above the floor. -/
  charge : (∀ a, Measurable[gridPast (Q.nd 0)] fun ω => Q.B ω a) ∧ (∀ ω a, 0 ≤ Q.B ω a) ∧
    ∀ ω a, 0 < Q.B ω a → actFloor H.u ≤ Q.B ω a
  /-- (32.4) [eq:L9]. -/
  moment : ∀ S : Finset (TileIndex kt kt), S.Nonempty →
    ∫⁻ ω in {ω | ∀ x ∈ S, 0 < Q.B ω x}, ENNReal.ofReal (Real.exp (a * ∑ x ∈ S, Q.B ω x))
      ∂gridMeasure Q.P ≤ ENNReal.ofReal (Real.exp (-(actFloor H.u / 128 * S.card)))
  /-- The residuals and the change at `i`. -/
  resid : Q.Resid H κ
  /-- The selected sites that carry the moved diagonal, with their weights. -/
  centers : ∃ St, Q.Centers K H A₀ κ 𝒞 St
  /-- The frames are known at `s_w` and orthonormal on the lists of the rule; the dimension that is
  kept from a list of length `k` is at least `ck/log(2 + k)`, §43.2 [sub:joint-2]. -/
  frames : (∀ s, Measurable[gridPast (Q.nd 0)] (Q.V s)) ∧
    (∀ ω, ∀ s ∈ K.rule.fam H l, (Q.V s ω)ᵀ * Q.V s ω = 1) ∧
    ∀ k : ℕ, 1 ≤ k → Q.dm k ≤ k ∧ K.cV * (k / Real.log (2 + k)) ≤ Q.dm k

end AsmPath

end AndersonEdge
