module

public import Anderson2D.Source.Defs
public import Anderson2D.Stage.PropAssembly
public import Anderson2D.Free.Central
public import Anderson2D.Host.Entrance
public import Anderson2D.Host.Installed
public import Anderson2D.Host.Cost
public import Anderson2D.PathWarm.TrSetsProb
public import Anderson2D.PathWarm.TrRank
public import Anderson2D.PathWarm.TrDriftProb
public import Anderson2D.PathWarm.TrRestart
public import Anderson2D.PathWarm.PathGram
public import Anderson2D.Return.PathDet
public import Anderson2D.Regrade.PathExport
public import Mathlib.Probability.ProductMeasure
public import Anderson2D.WarmEnd.Defs

/-!
# The assignment of the host

Definitions and statements of §§27 and 28: histories of a square, the local run, tiles and costs,
the installation table, the output of the assignment, prices and residuals, and the terminal
bounds.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

variable {l : ℕ} [NeZero l]

/-- The frame of a run: energy, base mass, base, tolerance exponent of the root continuation, free
root, grid, last join and join nodes. -/
structure Fr (n : ℕ) where
  /-- The energy. -/
  E : ℝ
  /-- The base mass. -/
  𝔪 : ℝ
  /-- The base. -/
  𝔟 : ℝ
  /-- The exponent of the tolerance of the root continuation. -/
  aρ : ℝ
  /-- The free root. -/
  m : ℂ
  /-- The grid. -/
  g : GridNodes n
  /-- The last join. -/
  N : ℕ
  /-- The nodes of the joins. -/
  k : ℕ → ℕ

section Frame

variable {n : ℕ}

/-- `K = 𝔪/Y`. -/
def Fr.K (F : Fr n) : ℝ := F.𝔪 / F.m.im

/-- `β_j = β(s_j)` in scaled units. -/
def Fr.bet (F : Fr n) (j : ℕ) : ℝ := F.m.im ^ 2 * remVar (1 / F.𝔪) (gridTime F.g (F.k j))

/-- `δ = 𝔟^{−b_c}`. -/
def Fr.dl (F : Fr n) : ℝ := F.𝔟 ^ (-bcExp)

/-- The first node of stage `j`: `0` for `j = 0`, the join `j − 1` otherwise. -/
def Fr.lo (F : Fr n) : ℕ → ℕ
  | 0 => 0
  | j + 1 => F.k j

/-- `(β_{j−1} − β_j)/Y²`, the physical variance of the native increment of stage `j`. -/
def Fr.var (F : Fr n) (j : ℕ) : ℝ :=
  ∑ i : Fin n, if F.lo j ≤ i ∧ (i : ℕ) < F.k j then F.g.stepVar (1 / F.𝔪) i else 0

/-- `σ_j = √(β_{j−1} − β_j)`. -/
def Fr.sig (F : Fr n) (j : ℕ) : ℝ := F.m.im * Real.sqrt (F.var j)

/-- The clip `K^{−.02}β_j` of §27.2. -/
def Fr.clp (F : Fr n) (j : ℕ) : ℝ := F.K ^ (-(0.02 : ℝ)) * F.bet j

/-- The conditions on a frame: positive scales, `Y ≥ c_Y`, increasing joins in the grid with a
nonempty first stage, and `σ_j² ≤ 𝔟^{b_j}β_j`. -/
def Fr.OK (F : Fr n) (cY : ℝ) : Prop :=
  1 ≤ F.𝔪 ∧ 1 ≤ F.𝔟 ∧ 0 < cY ∧ cY ≤ F.m.im ∧ StrictMono F.k ∧ F.k F.N ≤ n ∧ 0 < F.k 0 ∧
    ∀ j ≤ F.N, F.sig j ^ 2 ≤ F.𝔟 ^ bjExp * F.bet j

/-- The standardized endpoint of stage `j` of a family of draws. -/
def Fr.stEnd {ι : Type} (F : Fr n) (j : ℕ) (G : Fin n → ι → ℝ) (x : ι) : ℝ :=
  (∑ i : Fin n, if F.lo j ≤ i ∧ (i : ℕ) < F.k j then
    Real.sqrt (F.g.stepVar (1 / F.𝔪) i) * G i x else 0) / Real.sqrt (F.var j)

/-- The draws with the endpoint of stage `j` replaced by `z` and the bridge kept. -/
def Fr.stSet {ι : Type} (F : Fr n) (j : ℕ) (G : Fin n → ι → ℝ) (z : ι → ℝ) : Fin n → ι → ℝ :=
  fun i x => if F.lo j ≤ i ∧ (i : ℕ) < F.k j then
    G i x + Real.sqrt (F.g.stepVar (1 / F.𝔪) i) / Real.sqrt (F.var j) * (z x - F.stEnd j G x)
    else G i x

/-- A history of one square without its probability space: the cells, metrics and blocks at the
joins, and the draws. -/
structure Hist (l : ℕ) [NeZero l] (n : ℕ) (κ : Type) where
  /-- The cells, metrics and blocks at the joins. -/
  c : StageCorr' l Unit κ
  /-- The draws. -/
  G : Fin n → Site l → ℝ

/-- The draws as a point of the grid space with trivial seeds. -/
def ptOf {ι : Type} (G : Fin n → ι → ℝ) : GridSpace ι n (fun _ => Unit) := (fun _ => (), G, 0)

variable {κ : Type}

/-- The blocks of a history over the grid space with trivial seeds. -/
def Hist.lift (h : Hist l n κ) : StageCorr' l (GridSpace (Site l) n (fun _ => Unit)) κ :=
  ⟨h.c.cell, fun j _ i => h.c.V j () i, fun j _ i => h.c.Φ j () i⟩

/-- The state just before join `j`. -/
def Hist.pre (h : Hist l n κ) (F : Fr n) (j : ℕ) : RespData l :=
  stagePre' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g h.lift F.k (ptOf h.G) j

/-- The state at the node `i`. -/
def Hist.dat (h : Hist l n κ) (F : Fr n) (i : ℕ) : RespData l :=
  stageData' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g h.lift F.k (ptOf h.G) i

variable {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The history of a run at a point. -/
def histOf (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (ω : GridSpace (Site l) n Ωs) :
    Hist l n κ :=
  ⟨⟨c.cell, fun j _ i => c.V j ω i, fun j _ i => c.Φ j ω i⟩, ω.2.1⟩

/-- The grid path reads the draws only. -/
theorem gridX_pt {ι : Type} [Fintype ι] (g : GridNodes n) (γ : ℝ) (i : ℕ)
    (ω : GridSpace ι n Ωs) : gridX g γ i (ptOf ω.2.1) = gridX g γ i ω := rfl

/-- The free root path reads the draws only. -/
theorem rootPath_pt (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    rootPath E γ ρ m g (ptOf ω.2.1) i = rootPath E γ ρ m g ω i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [rootPath, ih, gridX_pt]

/-- The run from a base matrix reads the draws only. -/
theorem baseRun_pt (H0 : Matrix (Site l) (Site l) ℂ) (E γ ρ : ℝ) (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) (k₀ : ℕ) (ν₀ : Option (Site l → ℂ)) (r : ℕ) :
    baseRun H0 E γ ρ g (ptOf ω.2.1) k₀ ν₀ r = baseRun H0 E γ ρ g ω k₀ ν₀ r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [baseRun, ih, gridX_pt]

/-- The process at a point depends on the draws and on the values of the blocks at that point
only. -/
theorem hist_eval (F : Fr n) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)
    (ω : GridSpace (Site l) n Ωs) :
    (∀ j, (histOf c ω).pre F j =
      stagePre' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g c F.k ω j) ∧
    ∀ i, (histOf c ω).dat F i =
      stageData' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g c F.k ω i := by
  have hE : ∀ j, stageCorrE' (histOf c ω).lift j (ptOf ω.2.1) = stageCorrE' c j ω := fun j => rfl
  have hB : ∀ j, stageBaseE F.m.im (stageCorrE' (histOf c ω).lift) (ptOf ω.2.1) j =
      stageBaseE F.m.im (stageCorrE' c) ω j := fun j => rfl
  have hR : ∀ j, stagePreRootE F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g
      (stageCorrE' (histOf c ω).lift) F.k (ptOf ω.2.1) j =
      stagePreRootE F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (stageCorrE' c) F.k ω j := by
    intro j
    induction j with
    | zero => exact rootPath_pt _ _ _ _ _ ω _
    | succ j ih =>
      simp only [stagePreRootE, ih, hB, baseRun_pt]
      rfl
  have hP : ∀ j, (histOf c ω).pre F j =
      stagePre' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g c F.k ω j := by
    intro j
    change stagePreE _ _ _ _ _ _ (stageCorrE' (histOf c ω).lift) _ (ptOf ω.2.1) j =
      stagePreE _ _ _ _ _ _ (stageCorrE' c) _ ω j
    simp only [stagePreE, hR]
    rfl
  refine ⟨hP, fun i => ?_⟩
  change stageDataE _ _ _ _ _ _ (stageCorrE' (histOf c ω).lift) _ (ptOf ω.2.1) i =
    stageDataE _ _ _ _ _ _ (stageCorrE' c) _ ω i
  simp only [stageDataE, stageRootE, hR, hB, baseRun_pt, rootPath_pt]
  rfl

/-- Two histories agree in the past of `s_w`: the cells and blocks at the joins `j ≤ N` and the
draws before the join `N`. -/
structure Hist.Agree (F : Fr n) (h h' : Hist l n κ) : Prop where
  /-- The cells agree. -/
  cell : ∀ j ≤ F.N, h.c.cell j = h'.c.cell j
  /-- The metrics agree. -/
  V : ∀ j ≤ F.N, h.c.V j () = h'.c.V j ()
  /-- The blocks agree. -/
  Φ : ∀ j ≤ F.N, h.c.Φ j () = h'.c.Φ j ()
  /-- The draws before the join `N` agree. -/
  G : ∀ i : Fin n, (i : ℕ) < F.k F.N → h.G i = h'.G i

/-- A property of a history through join `j`. -/
abbrev HistProp (l n : ℕ) [NeZero l] : Type 1 := ∀ κ : Type, Hist l n κ → ℕ → Prop

/-- At `s_w` the property `W` reads the past only. -/
def PastProp (F : Fr n) (W : HistProp l n) : Prop :=
  ∀ (κ : Type) (h h' : Hist l n κ), h.Agree F h' → W κ h F.N → W κ h' F.N

/-- The corrections of the class of Proposition 8 [wa:prop]: adapted, allowed at every point, with
the cell geometry. -/
def InClass (F : Fr n) (Cc : ℝ) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) : Prop :=
  (∀ j i, Measurable[gridPast (F.k j)] fun ω => c.Φ j ω i) ∧
  (∀ j i, Measurable[gridPast (F.k j)] fun ω => c.V j ω i) ∧
  (∀ j ω, j ≤ F.N → c.AllowedAt' F.dl j ω ((histOf c ω).pre F j)) ∧
  ∀ j ω, j ≤ F.N → CellGeom ((histOf c ω).pre F j) (c.cell j) Cc

/-- **the local run** on a square of side `l`: a start event and causal tests, which are the pass
events; start failure and conditional rejection at most `r`; the pointwise property `W` on every
reached history, after the correction of its last join. -/
def LocalRun (l : ℕ) [NeZero l] (F : Fr n) (Cc r : ℝ) (W : HistProp l n) : Prop :=
  ∀ (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (κ : Type),
  ∃ (Start : Set (GridSpace (Site l) n Ωs))
    (T : StageCorr' l (GridSpace (Site l) n Ωs) κ → ℕ → Set (GridSpace (Site l) n Ωs)),
  TestCausal' T ∧ MeasurableSet[gridPast (F.k 0)] Start ∧ 1 - r ≤ (gridMeasure P).real Start ∧
  ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κ, InClass F Cc c →
  (∀ j < F.N, MeasurableSet[gridPast (F.k (j + 1))] (T c j)) ∧
  (∀ j < F.N, JointFailureBound (gridMeasure P) (gridPast (F.k j))
    (stageRej Start (T c) j) r) ∧
  ∀ j ≤ F.N, ∀ ω ∈ stageReached Start (T c) j, W κ (histOf c ω) j

/-- One more real seed at every node. -/
abbrev extS (Ωs : Fin (n + 1) → Type) : Fin (n + 1) → Type := fun k => Ωs k × ℝ

/-- The point without the additional seeds. -/
def prE {ι : Type} (ω : GridSpace ι n (extS Ωs)) : GridSpace ι n Ωs := (fun k => (ω.1 k).1, ω.2)

/-- The local run with tests that do not read the seeds of their own stage: with one more real
seed at every node, the start event reads the draws only and the test of stage `j + 1` reads the
seeds up to the join `j` and the draws before the join `j + 1`. -/
def FreshRun (l : ℕ) [NeZero l] (F : Fr n) (Cc r : ℝ) (W : HistProp l n) : Prop :=
  ∀ (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] [∀ k, StandardBorelSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (κ : Type) [Fintype κ],
  (∀ k : Fin (n + 1), (k : ℕ) < F.k 0 → Subsingleton (Ωs k)) →
  let μ := gridMeasure (ι := Site l) (fun k => (P k).prod (gaussianReal 0 1))
  ∃ (Start : Set (GridSpace (Site l) n (extS Ωs)))
    (T : StageCorr' l (GridSpace (Site l) n Ωs) κ → ℕ →
      Set (GridSpace (Site l) n (extS Ωs))),
  (∀ c c' : StageCorr' l (GridSpace (Site l) n Ωs) κ, InClass F Cc c → InClass F Cc c' →
    ∀ (j : ℕ) (ω : GridSpace (Site l) n (extS Ωs)), (∀ j' ≤ j, c.cell j' = c'.cell j' ∧
      ∀ ω' : GridSpace (Site l) n Ωs, c.V j' ω' = c'.V j' ω' ∧ c.Φ j' ω' = c'.Φ j' ω') →
      (ω ∈ T c j ↔ ω ∈ T c' j)) ∧
  MeasurableSet[gridPast (F.k 0)] Start ∧ 1 - r ≤ μ.real Start ∧
  (∀ ω ω' : GridSpace (Site l) n (extS Ωs),
    (∀ i : Fin n, (i : ℕ) < F.k 0 → ω.2.1 i = ω'.2.1 i) → (ω ∈ Start ↔ ω' ∈ Start)) ∧
  ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κ, InClass F Cc c →
  (∀ j < F.N, MeasurableSet[gridPast (F.k (j + 1))] (T c j)) ∧
  (∀ j < F.N, ∀ ω ω' : GridSpace (Site l) n (extS Ωs),
    (∀ i : Fin n, (i : ℕ) < F.k (j + 1) → ω.2.1 i = ω'.2.1 i) →
    (∀ i : Fin (n + 1), (i : ℕ) ≤ F.k j → ω.1 i = ω'.1 i) → (ω ∈ T c j ↔ ω' ∈ T c j)) ∧
  (∀ j < F.N, JointFailureBound μ (gridPast (F.k j)) (stageRej Start (T c) j) r) ∧
  ∀ j ≤ F.N, ∀ᵐ ω ∂μ, ω ∈ stageReached Start (T c) j → W κ (histOf c (prE ω)) j

/-- A run with rate `r` is a run with any larger rate and any weaker property. -/
theorem LocalRun.mono {F : Fr n} {Cc r r' : ℝ} {W W' : HistProp l n} (h : LocalRun l F Cc r W)
    (hr : r ≤ r') (hW : ∀ κ h j, W κ h j → W' κ h j) : LocalRun l F Cc r' W' := by
  intro Ωs _ P _ κ
  obtain ⟨S, T, h1, h2, h3, h4⟩ := h Ωs P κ
  refine ⟨S, T, h1, h2, by linarith, fun c hc => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h4 c hc
  refine ⟨a1, fun j hj E hE => (a2 j hj E hE).trans ?_, fun j hj ω hω => hW _ _ _ (a3 j hj ω hω)⟩
  gcongr

/-- At the node of a join the last join is that join: the state there contains the correction of
that join. A pass event that reads this state is not decided before the correction. -/
theorem lastJoin_self {k : ℕ → ℕ} (hk : StrictMono k) (j : ℕ) : lastJoin k (k j) = j := by
  unfold lastJoin
  refine le_antisymm ?_ (Nat.le_findGreatest (hk.id_le j) le_rfl)
  by_contra h
  have h1 : 0 < Nat.findGreatest (fun j' => k j' ≤ k j) (k j) := by omega
  have h2 := Nat.findGreatest_of_ne_zero (P := fun j' => k j' ≤ k j) rfl h1.ne'
  exact absurd (hk (not_le.1 h)) (not_lt.2 h2)

end Frame

section Assign

variable {n : ℕ}

/-- A fine tile as a pair of naturals. -/
abbrev Tl (k : ℕ) : Type := Fin k × Fin k

/-- A fine tile as a pair of indices. -/
def ix {k : ℕ} (a : Tl k) : ℕ × ℕ := (a.1.val, a.2.val)

/-- `x` is in the tile `a`. -/
def InTile (L k : ℕ) (a : Tl k) (x : Site L) : Prop :=
  Host.tileOf L k x.1 = a.1.val ∧ Host.tileOf L k x.2 = a.2.val

/-- The periodic maximum distance of two fine tiles. -/
def tdist {k : ℕ} [NeZero k] (a b : Tl k) : ℕ :=
  torusDist (((a.1.val : ℕ) : ZMod k), ((a.2.val : ℕ) : ZMod k))
    (((b.1.val : ℕ) : ZMod k), ((b.2.val : ℕ) : ZMod k))

/-- The fine tile `a` is in the supertile `A` of the balanced division into `q` intervals. -/
def InSuper (k q : ℕ) (A : Tl q) (a : Tl k) : Prop :=
  Host.tileOf k q ((a.1.val : ℕ) : ZMod k) = A.1.val ∧
    Host.tileOf k q ((a.2.val : ℕ) : ZMod k) = A.2.val

/-- The fine tiles of a set of supertiles. -/
def smask (k q : ℕ) (S : Finset (Tl q)) : Finset (Tl k) := by
  classical exact Finset.univ.filter fun a => ∃ A ∈ S, InSuper k q A a

/-- The cells at one join on the host and on the primary squares: a host cell lies in one tile,
the maps into the squares keep the cells, and the private sites of a square have their own cells.
-/
def CellMatch (L k np : ℕ) {κ : Type} (cH : Site L → κ) (cP : Tl k → Site np → κ) : Prop :=
  (∀ x z, cH x = cH z → ∀ a, InTile L k a x → InTile L k a z) ∧
  (∀ a x, Host.inWindow L k (ix a) x → cP a (Host.primEmb L k np (ix a) x) = cH x) ∧
  ∀ a y, (∀ x, Host.inWindow L k (ix a) x → Host.primEmb L k np (ix a) x ≠ y) →
    ∀ x, cP a y ≠ cH x

/-- `h_x = v_x 1(|v_x| ≤ t)`. -/
def clip {ι : Type} (t : ℝ) (v : ι → ℝ) : ι → ℝ := fun x => if |v x| ≤ t then v x else 0

/-- The primary block: the signed cutoff of `v` at `δ`; on a marked tile above the threshold the
diagonal `h`, cut at `δ/2`. -/
def primPhi (V : Matrix (Site l) (Site l) ℝ) (δ t : ℝ) (mk : Prop) (v : Site l → ℝ) :
    Matrix (Site l) (Site l) ℝ := by
  classical exact if mk then phi V (δ / 2) (clip t v) else phi V δ v

/-- The auxiliary block of the same table. -/
def auxPhi (V : Matrix (Site l) (Site l) ℝ) (δ t : ℝ) (mk : Prop) (v w : Site l → ℝ) :
    Matrix (Site l) (Site l) ℝ := by
  classical exact if mk then phi V (δ / 2) w + phi V (δ / 2) (clip t v)
    else phi V (δ / 2) (fun x => w x + v x)

/-- The restriction of a vector to a cell. -/
def cut {κ : Type} (cell : Site l → κ) (i : κ) (v : Site l → ℝ) : Site l → ℝ := by
  classical exact fun x => if cell x = i then v x else 0

/-- `R⁻¹ZR⁻¹` of one copy on the cell `i`. -/
def ownV {κ : Type} (d : RespData l) (cell : Site l → κ) (i : κ) : Matrix (Site l) (Site l) ℝ :=
  cellMetric (fun _ : Unit => fun x => Real.sqrt (d.β * d.y x)) (fun _ => cellZ d cell i)

/-- The data of one mask: assigned shared draws `G` and common blocks `c` on the host, primary
squares, auxiliary squares indexed by `I`. -/
structure Asg (L k np n : ℕ) [NeZero L] [NeZero np] (Ω κ I : Type) where
  /-- The assigned shared draws. -/
  G : Ω → Fin n → Site L → ℝ
  /-- The common blocks on the host. -/
  c : StageCorr' L Ω κ
  /-- The draws of the primary squares. -/
  Gp : Ω → Tl k → Fin n → Site np → ℝ
  /-- The blocks of the primary squares. -/
  cp : Tl k → StageCorr' np Ω κ
  /-- The draws of the auxiliary squares. -/
  Gx : Ω → I → Fin n → Site np → ℝ
  /-- The blocks of the auxiliary squares. -/
  cx : I → StageCorr' np Ω κ

variable {L k np : ℕ} [NeZero L] [NeZero np] {Ω κ I : Type}

/-- The values of a family of blocks at a point. -/
def frz (c : StageCorr' l Ω κ) (ω : Ω) : StageCorr' l Unit κ :=
  ⟨c.cell, fun j _ i => c.V j ω i, fun j _ i => c.Φ j ω i⟩

/-- The history of the primary square of the tile `a`. -/
def Asg.hp (A : Asg L k np n Ω κ I) (ω : Ω) (a : Tl k) : Hist np n κ := ⟨frz (A.cp a) ω, A.Gp ω a⟩

/-- The history of the auxiliary square `i`. -/
def Asg.hx (A : Asg L k np n Ω κ I) (ω : Ω) (i : I) : Hist np n κ := ⟨frz (A.cx i) ω, A.Gx ω i⟩

/-- The standardized native minus assigned endpoint of stage `j` at a shared site. -/
def Asg.dv (A : Asg L k np n Ω κ I) (F : Fr n) (nat : Ω → Fin n → Site L → ℝ) (ω : Ω) (j : ℕ)
    (x : Site L) : ℝ := F.stEnd j (nat ω) x - F.stEnd j (A.G ω) x

/-- The standardized primary minus auxiliary endpoint of stage `j` on the square of `i`. -/
def Asg.dw (A : Asg L k np n Ω κ I) (F : Fr n) (la : I → Tl k) (ω : Ω) (i : I) (j : ℕ)
    (y : Site np) : ℝ := F.stEnd j (A.Gp ω (la i)) y - F.stEnd j (A.Gx ω i) y

/-- The squared norm of a host vector on a tile. -/
def tcost (L k : ℕ) [NeZero L] (u : Site L → ℝ) (a : Tl k) : ℝ := by
  classical exact ∑ x ∈ Finset.univ.filter (InTile L k a), u x ^ 2

/-- `x` is in a marked tile whose standardized cost at stage `j` is above `H_act`. -/
def Asg.big (A : Asg L k np n Ω κ I) (F : Fr n) (nat : Ω → Fin n → Site L → ℝ) (Hact : ℝ)
    (mk : Finset (Tl k)) (ω : Ω) (j : ℕ) (x : Site L) : Prop :=
  ∃ a ∈ mk, InTile L k a x ∧ Hact < tcost L k (A.dv F nat ω j) a

/-- A host vector on the window of `a` carried to the primary square, `0` on private sites. -/
def toSq (L k np : ℕ) (a : Tl k) (v : Site L → ℝ) : Site np → ℝ := by
  classical exact fun y =>
    if h : ∃ x, Host.inWindow L k (ix a) x ∧ Host.primEmb L k np (ix a) x = y then v h.choose
    else 0

/-- **The reference host of a mask**: the assigned draws and the blocks satisfy the installation
table with threshold `H_act` (`0` in §27, `M^{.00014}` in §28) in the metric that sums the
incident primary copies; the primary squares carry the same shared draws and blocks and no blocks
on private cells; the auxiliary squares carry the auxiliary column in their own metric. -/
structure IsAsg (F : Fr n) (Hact : ℝ) (mk : Finset (Tl k)) (la : I → Tl k)
    (nat : Ω → Fin n → Site L → ℝ) (A : Asg L k np n Ω κ I) : Prop where
  /-- A primary square carries the shared draws on its window. -/
  draws : ∀ ω a i x, Host.inWindow L k (ix a) x →
    A.Gp ω a i (Host.primEmb L k np (ix a) x) = A.G ω i x
  /-- The cells match. -/
  cells : ∀ j, CellMatch L k np (A.c.cell j) fun a => (A.cp a).cell j
  /-- An auxiliary square has the cells of its primary square. -/
  cellsx : ∀ j i, (A.cx i).cell j = (A.cp (la i)).cell j
  /-- The metric of a host cell sums the incident primary copies. -/
  met : ∀ ω j x z, A.c.cell j x = A.c.cell j z →
    A.c.V j ω (A.c.cell j x) x z = ∑ a : Tl k, open Classical in
      if Host.inWindow L k (ix a) x then
        ownV ((A.hp ω a).pre F j) ((A.cp a).cell j) (A.c.cell j x)
          (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) else 0
  /-- The primary squares carry the metric of the host on their windows. -/
  metp : ∀ ω j a x z, Host.inWindow L k (ix a) x → A.c.cell j x = A.c.cell j z →
    (A.cp a).V j ω (A.c.cell j x) (Host.primEmb L k np (ix a) x)
      (Host.primEmb L k np (ix a) z) = A.c.V j ω (A.c.cell j x) x z
  /-- A private cell has its own metric. -/
  metq : ∀ ω j a y, (∀ x, Host.inWindow L k (ix a) x → Host.primEmb L k np (ix a) x ≠ y) →
    (A.cp a).V j ω ((A.cp a).cell j y) =
      ownV ((A.hp ω a).pre F j) ((A.cp a).cell j) ((A.cp a).cell j y)
  /-- An auxiliary square has its own metric. -/
  metx : ∀ ω j i q, (A.cx i).V j ω q = ownV ((A.hx ω i).pre F j) ((A.cx i).cell j) q
  /-- The primary column of the table. -/
  phi : ∀ ω j x, A.c.Φ j ω (A.c.cell j x) =
    primPhi (cellBlock (A.c.cell j) (A.c.cell j x) (A.c.V j ω (A.c.cell j x))) F.dl (F.clp j)
      (A.big F nat Hact mk ω j x)
      (cut (A.c.cell j) (A.c.cell j x) fun z => F.sig j * A.dv F nat ω j z)
  /-- The primary squares carry the blocks of the host. -/
  phip : ∀ ω j a x z z', Host.inWindow L k (ix a) x → A.c.cell j x = A.c.cell j z →
    A.c.cell j x = A.c.cell j z' →
    (A.cp a).Φ j ω (A.c.cell j x) (Host.primEmb L k np (ix a) z)
      (Host.primEmb L k np (ix a) z') = A.c.Φ j ω (A.c.cell j x) z z'
  /-- A block is supported on its cell. -/
  phis : ∀ ω j a q y y', (A.cp a).Φ j ω q y y' ≠ 0 →
    (A.cp a).cell j y = q ∧ (A.cp a).cell j y' = q
  /-- There is no block on a private cell. -/
  phiq : ∀ ω j a y, (∀ x, Host.inWindow L k (ix a) x → Host.primEmb L k np (ix a) x ≠ y) →
    (A.cp a).Φ j ω ((A.cp a).cell j y) = 0
  /-- The auxiliary column of the table. -/
  phix : ∀ ω j i y, let q := (A.cx i).cell j y
    (A.cx i).Φ j ω q = auxPhi (cellBlock ((A.cx i).cell j) q ((A.cx i).V j ω q)) F.dl (F.clp j)
      (∃ x, Host.inWindow L k (ix (la i)) x ∧ A.c.cell j x = q ∧ A.big F nat Hact mk ω j x)
      (cut ((A.cx i).cell j) q (toSq L k np (la i) fun z => F.sig j * A.dv F nat ω j z))
      (cut ((A.cx i).cell j) q fun z => F.sig j * A.dw F la ω i j z)
  /-- An auxiliary block is supported on its cell. -/
  phixs : ∀ ω j i q y y', (A.cx i).Φ j ω q y y' ≠ 0 →
    (A.cx i).cell j y = q ∧ (A.cx i).cell j y' = q

/-- The matrix after the join `N` at scale `Yo` from blocks and draws: `Y_o(A − E + Y⁻¹Σ_jℰ_j +
diag X)`. At `Y_o = Y` it is `scaledHam`. -/
def refMat (Yo : ℝ) (F : Fr n) (c : StageCorr' l Ω κ) (ω : Ω) (G : Fin n → Site l → ℝ) :
    Matrix (Site l) (Site l) ℂ :=
  (Yo : ℂ) • (respHam' (stageBase' F.m.im c ω (F.N + 1))
    (gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf G)) - (F.E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ))

/-- The reference host, the primary matrices, the auxiliary matrices and the native matrix. -/
def Asg.host (A : Asg L k np n Ω κ I) (Yo : ℝ) (F : Fr n) (ω : Ω) : Matrix (Site L) (Site L) ℂ :=
  refMat Yo F A.c ω (A.G ω)

/-- The primary matrix of a tile. -/
def Asg.prim (A : Asg L k np n Ω κ I) (Yo : ℝ) (F : Fr n) (ω : Ω) (a : Tl k) :
    Matrix (Site np) (Site np) ℂ := refMat Yo F (A.cp a) ω (A.Gp ω a)

/-- The matrix of an auxiliary square. -/
def Asg.auxm (A : Asg L k np n Ω κ I) (Yo : ℝ) (F : Fr n) (ω : Ω) (i : I) :
    Matrix (Site np) (Site np) ℂ := refMat Yo F (A.cx i) ω (A.Gx ω i)

/-- The native matrix after the join `N` at scale `Yo`. -/
def natMat (Yo : ℝ) (F : Fr n) (G : Fin n → Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  (Yo : ℂ) • (respHam' (hopping l) (gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf G)) -
    (F.E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ))

/-- The thresholded cost of a tile through `s_w` for one mask: `Σ_j b(v_{j,a}) 1(b > H_act)`. -/
def Asg.tc (A : Asg L k np n Ω κ I) (F : Fr n) (nat : Ω → Fin n → Site L → ℝ) (Hact : ℝ) (ω : Ω)
    (a : Tl k) : ℝ :=
  ∑ j ∈ Finset.range (F.N + 1), if Hact < tcost L k (A.dv F nat ω j) a then
    tcost L k (A.dv F nat ω j) a else 0

/-- `B_u` over the unmarked tiles of the primary window. -/
def Asg.Bu (A : Asg L k np n Ω κ I) (F : Fr n) (nat : Ω → Fin n → Site L → ℝ) (Hact : ℝ)
    (mk : Finset (Tl k)) (ω : Ω) (a : Tl k) : ℝ :=
  ∑ b : Tl k, open Classical in
    if b ∉ mk ∧ ∃ x, InTile L k b x ∧ Host.inWindow L k (ix a) x then A.tc F nat Hact ω b else 0

/-- `Σ_j b(w_j)` on the whole square of the auxiliary copy `i`. -/
def Asg.Fx (A : Asg L k np n Ω κ I) (F : Fr n) (la : I → Tl k) (ω : Ω) (i : I) : ℝ :=
  ∑ j ∈ Finset.range (F.N + 1), ∑ y, A.dw F la ω i j y ^ 2

/-- (27.8) [low:C:8], (28.8) [low:M:8]: the charge of the position `(j, a)`, the maximum over the
sets of marked supertiles, above `H_act`. -/
def chg (F : Fr n) (nat : Ω → Fin n → Site L → ℝ) (Hact : ℝ) (q : ℕ)
    (As : Finset (Tl k) → Asg L k np n Ω κ I) (j : ℕ) (a : Tl k) (ω : Ω) : ℝ :=
  let b := (Finset.univ : Finset (Finset (Tl q))).sup' Finset.univ_nonempty
    fun S => tcost L k ((As (smask k q S)).dv F nat ω j) a
  if Hact < b then b else 0

/-- `B_A` of a supertile. -/
def BA (F : Fr n) (nat : Ω → Fin n → Site L → ℝ) (Hact : ℝ) (q : ℕ)
    (As : Finset (Tl k) → Asg L k np n Ω κ I) (ω : Ω) (S : Tl q) : ℝ :=
  ∑ a : Tl k, open Classical in
    if InSuper k q S a then ∑ j ∈ Finset.range (F.N + 1), chg F nat Hact q As j a ω else 0

end Assign

section Output

variable {n : ℕ}

/-- Cells of a scale `h^{−1/2}` that match on the host and on every primary square, with the
geometry of §15.1 on the squares. -/
def Cells (Cc : ℝ) : Prop := ∀ (L k np : ℕ) [NeZero L] [NeZero np], 4 ≤ k →
    2 * k ≤ L → np = 6 * Host.tileLen L k → ∀ h : ℝ, 0 < h → h ≤ 1 →
    1 / Real.sqrt h ≤ Host.tileLen L k →
    ∃ (cH : Site L → Site L ⊕ Site np) (cP : Tl k → Site np → Site L ⊕ Site np),
      CellMatch L k np cH cP ∧ (∀ x z, cH x = cH z → (torusDist x z : ℝ) ≤ Cc / Real.sqrt h) ∧
        ∀ (a : Tl k) (d : RespData np), d.h = h → CellGeom d (cP a) Cc

/-- The law `½δ₀ + ½γ` that dominates a standardized displacement. -/
def mixLaw (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • stdGauss ι

/-- The seeds at the joins carry a sequence of independent standard Gaussians. -/
def SeedRich (F : Fr n) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) : Prop :=
  ∀ j ≤ F.N, ∃ (h : F.k j < n + 1) (S : Ωs ⟨F.k j, h⟩ → ℕ → ℝ), Measurable S ∧
    (P ⟨F.k j, h⟩).map S = Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

/-- The supertiles: `q` intervals of lengths in `[m_tile, 2m_tile]`, and the dependence radius
`200(n + 1)` below `m_tile`. -/
def SuperOK (k q N mt : ℕ) : Prop := mt ≤ k ∧ q = Host.tileCount k mt ∧ 200 * (N + 1) < mt

/-- The bound `ε_M` of one position, (27.9) [low:C:9] with rejection `9e^{−H_rej/2^{19}}` and its
threshold form. -/
def epsM (Hrej Hact : ℝ) : ℝ :=
  2 ^ 9 * min (Real.sqrt (Host.costConst (1 / 2) * (9 * Real.exp (-Hrej / 2 ^ 19))))
    (Host.costConst (1 / 2) * Real.exp (-Hact / 16))

variable {L k np : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ I : Type} [Fintype I]
  {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The native draws of the host. -/
abbrev natD (ω : GridSpace (Site L) n Ωs) : Fin n → Site L → ℝ := ω.2.1

/-- (27.7) [low:C:7], (28.7) [low:M:7]: `c₀F ≤ log|𝒟_l| + log Ψ_{−1} + (n + 1) log C₂`. -/
def FxOK (F : Fr n) (Hrej : ℝ) (la : I → Tl k) (lev : I → ℕ)
    (A : Asg L k np n (GridSpace (Site L) n Ωs) κ I) (ω : GridSpace (Site L) n Ωs) : Prop :=
  ∀ i, A.Fx F la ω i / 8 ≤
    Real.log (Nat.card {i' // la i' = la i ∧ lev i' = lev i}) +
    Real.log (Nat.card (Set.range fun i' : {i' // la i' = la i} => lev i')) +
    (F.N + 1) * Real.log (2 * Host.costConst (1 / 2) * Real.exp Hrej)

/-- The output of the simultaneous assignment for all masks (§27.3–§27.4). -/
structure AsgOut (F : Fr n) (Hact Hrej : ℝ) (la : I → Tl k) (lev : I → ℕ) (W : HistProp np n)
    (Wx : I → HistProp np n) (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I)
    (Aw : Set (GridSpace (Site L) n Ωs)) : Prop where
  /-- Every mask has a reference host. -/
  is : ∀ mk, IsAsg F Hact mk la natD (As mk)
  /-- The blocks and the assigned draws are adapted. -/
  meas : ∀ mk, ∀ j ≤ F.N,
    (∀ i, Measurable[gridPast (F.k j)] fun ω => (As mk).c.Φ j ω i) ∧
    (∀ i, Measurable[gridPast (F.k j)] fun ω => (As mk).c.V j ω i) ∧
    (∀ a i, Measurable[gridPast (F.k j)] fun ω => ((As mk).cp a).Φ j ω i) ∧
    (∀ a i, Measurable[gridPast (F.k j)] fun ω => ((As mk).cp a).V j ω i) ∧
    (∀ u i, Measurable[gridPast (F.k j)] fun ω => ((As mk).cx u).Φ j ω i) ∧
    (∀ u i, Measurable[gridPast (F.k j)] fun ω => ((As mk).cx u).V j ω i) ∧
    ∀ i : Fin n, (i : ℕ) < F.k j → Measurable[gridPast (F.k j)] (fun ω => (As mk).G ω i) ∧
      (∀ a, Measurable[gridPast (F.k j)] fun ω => (As mk).Gp ω a i) ∧
      ∀ u, Measurable[gridPast (F.k j)] fun ω => (As mk).Gx ω u i
  /-- The event of a completed assignment has probability 1. -/
  aw : MeasurableSet[gridPast (F.k F.N)] Aw ∧ gridMeasure P Aw = 1
  /-- The terminal properties and the average bound hold on it. -/
  comp : ∀ ω ∈ Aw, ∀ mk, (∀ a, W κ ((As mk).hp ω a) F.N) ∧
    (∀ i, Wx i κ ((As mk).hx ω i) F.N) ∧ FxOK F Hrej la lev (As mk) ω
  /-- The assignment at a tile reads the mask near the tile only. -/
  loc : ∀ (mk mk' : Finset (Tl k)) (a : Tl k), ∀ j ≤ F.N,
    (∀ b, tdist a b ≤ 200 * (j + 1) → (b ∈ mk ↔ b ∈ mk')) →
    ∀ (ω : GridSpace (Site L) n Ωs) (i : Fin n) (x : Site L), (i : ℕ) < F.k j → InTile L k a x →
      (As mk).G ω i x = (As mk').G ω i x
  /-- The conditional exponential moments of the charges. -/
  mom : ∀ q mt : ℕ, SuperOK k q F.N mt →
    ∃ (e : Fin ((F.N + 1) * (k * k)) ≃ Fin (F.N + 1) × Tl k)
      (ℱ : ℕ → MeasurableSpace (GridSpace (Site L) n Ωs)), Monotone ℱ ∧
      (∀ i, ℱ i ≤ (inferInstance : MeasurableSpace (GridSpace (Site L) n Ωs))) ∧
      (∀ i : Fin ((F.N + 1) * (k * k)),
        Measurable[ℱ (i + 1)] (chg F natD Hact q As (e i).1 (e i).2)) ∧
      ∀ i : Fin ((F.N + 1) * (k * k)), ∀ E, MeasurableSet[ℱ i] E →
        ∫⁻ ω in E ∩ {ω | 0 < chg F natD Hact q As (e i).1 (e i).2 ω},
          ENNReal.ofReal (Real.exp (1 / 16 * chg F natD Hact q As (e i).1 (e i).2 ω))
          ∂(gridMeasure P) ≤ ENNReal.ofReal (epsM Hrej Hact) * gridMeasure P E

/-- **`CostMoment`**: a cost is `0` or above `H_act`, and the moment bound with the rate `ϱ` per
supertile holds for every deterministic set (27.1) [low:C:1], (28.2) [low:M:2]. -/
def CostMoment (F : Fr n) (Hact ϱ : ℝ) (q : ℕ) (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)]
    (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I) : Prop :=
  (∀ ω A, BA F natD Hact q As ω A = 0 ∨ Hact < BA F natD Hact q As ω A) ∧
  ∀ S : Finset (Tl q),
    ∫⁻ ω in {ω | ∀ A ∈ S, 0 < BA F natD Hact q As ω A},
      ENNReal.ofReal (Real.exp (1 / 16 * ∑ A ∈ S, BA F natD Hact q As ω A)) ∂(gridMeasure P) ≤
      ENNReal.ofReal (ϱ ^ S.card)

/-- **`BudgetEvent`**. -/
def BudgetEvent (F : Fr n) (Hact ϱ acap : ℝ) (q : ℕ) (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)]
    (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I) : Prop :=
  gridMeasure P {ω | ∃ A, acap * F.K < BA F natD Hact q As ω A} ≤
    ENNReal.ofReal ((q : ℝ) ^ 2 * ϱ * Real.exp (-(acap * F.K) / 16))

end Output

section Average

variable {I : Type} [Fintype I]

/-- `Ψ` of §27.3: over the levels, the average of `e^{F_i/8}` on the level. -/
def psi (lev : I → ℕ) (Fv : I → ℝ) : ℝ := by
  classical exact ∑ r ∈ Finset.univ.image lev,
    ((Finset.univ.filter fun i => lev i = r).card : ℝ)⁻¹ *
      (∑ i ∈ Finset.univ.filter fun i => lev i = r, Real.exp (Fv i / 8))

end Average

section Table

variable {n : ℕ}

/-- What the installation reads of one incoming copy: `1/2 ≤ y ≤ 2`, and on the cell `β/K ≼ Z ≼
1`, `(Z²)_xx ≤ C_Z(βy)²/β`. -/
def MetOK {κ : Type} (CZ : ℝ) (d : RespData l) (cell : Site l → κ) : Prop :=
  0 < d.β ∧ (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) ∧ ∀ i,
    (cellZ d cell i).IsSymm ∧ (1 - cellZ d cell i).PosSemidef ∧
    (∀ v : Site l → ℝ, (∀ x, cell x ≠ i → v x = 0) →
      d.β / d.m * ∑ x, v x ^ 2 ≤ v ⬝ᵥ (cellZ d cell i *ᵥ v)) ∧
    ∀ x, (cellZ d cell i * cellZ d cell i) x x ≤ CZ * (d.β * d.y x) ^ 2 / d.β

/-- The price of a discrepancy in one metric on one cell: rank at most `pr` per unit of
standardized cost up to `bmax`, exact installation up to `ex`, exact installation of a clipped
diagonal. -/
def PriceOn (F : Fr n) (pr bmax ex : ℝ) (V : Matrix (Site l) (Site l) ℝ) (I : Site l → Prop)
    (j : ℕ) : Prop :=
  (∀ (δ' : ℝ) (z : Site l → ℝ), (δ' = F.dl ∨ δ' = F.dl / 2) → (∀ x, ¬ I x → z x = 0) →
    ((∑ x, z x ^ 2) / F.sig j ^ 2 ≤ bmax →
      ((rest V δ' z).rank : ℝ) ≤ pr * ((∑ x, z x ^ 2) / F.sig j ^ 2)) ∧
    ((∑ x, z x ^ 2) / F.sig j ^ 2 ≤ ex → rest V δ' z = 0)) ∧
  ∀ z : Site l → ℝ, (∀ x, ¬ I x → z x = 0) → (∀ x, |z x| ≤ F.clp j) → rest V (F.dl / 2) z = 0

variable {L k np : ℕ} [NeZero L] [NeZero np] {Ω κ I : Type}

/-- The price on every cell of the host and of the auxiliary squares, at every join. -/
def Price (F : Fr n) (pr bmax ex : ℝ) (A : Asg L k np n Ω κ I) (ω : Ω) : Prop :=
  ∀ j ≤ F.N,
    (∀ q, PriceOn F pr bmax ex (cellBlock (A.c.cell j) q (A.c.V j ω q))
      (fun x => A.c.cell j x = q) j) ∧
    ∀ i q, PriceOn F pr bmax ex (cellBlock ((A.cx i).cell j) q ((A.cx i).V j ω q))
      (fun y => (A.cx i).cell j y = q) j

/-- Polynomial bounds on the installed blocks of the host. -/
def BlockOK (M : ℝ) (F : Fr n) (A : Asg L k np n Ω κ I) (ω : Ω) : Prop :=
  ∀ j ≤ F.N, ∀ q, SymOpLe (install (cellBlock (A.c.cell j) q (A.c.V j ω q)) (A.c.Φ j ω q)) (M ^ 3)

/-- **The frame of a run**: `𝔪 ≤ M ≤ 2𝔪`, the base, an even square, the window `win` of the
energy, a free root, the mesh and the stage division. -/
def Fr.At (win : ℝ → ℝ → Prop) (aρ B₀ L₀ Ag M : ℝ) (F : Fr n) (l : ℕ) [NeZero l] : Prop :=
  F.𝔪 ≤ M ∧ M ≤ 2 * F.𝔪 ∧ 0 < F.𝔟 ∧ F.𝔟 ≤ 2 * F.𝔪 ∧ F.𝔪 ≤ F.𝔟 ^ (10000 : ℝ) ∧ F.aρ = aρ ∧
    Even l ∧ M ^ 32 ≤ (l : ℝ) ∧ (l : ℝ) ≤ M ^ (B₀ + 1) ∧ win F.𝔟 F.E ∧
    FreeRoot l F.E (1 / F.𝔪) F.m ∧ F.g.MeshCond ((l : ℝ) ^ 2) Ag ∧
    IsStageDiv F.g L₀ (dExp * Real.log F.𝔟) (60 * Real.log F.𝔪) F.N F.k

/-- The scale `Y_o` and the scalar `w` of the plane, against the free root on the square. -/
def Fr.Near (F : Fr n) (Yo : ℝ) (w : ℂ) : Prop :=
  w.im = 1 ∧ |Yo - F.m.im| ≤ F.𝔪 ^ (-(10 : ℝ)) ∧ ‖w - F.m / (F.m.im : ℂ)‖ ≤ F.𝔪 ^ (-(10 : ℝ))

/-- `K` and `β(s_w)` in the units of `Y_o`. -/
def Fr.Ko (F : Fr n) (Yo : ℝ) : ℝ := F.𝔪 / Yo

/-- `β(s_w)` in the units of `Y_o`. -/
def Fr.bo (F : Fr n) (Yo : ℝ) : ℝ := Yo ^ 2 * remVar (1 / F.𝔪) (60 * Real.log F.𝔪)

/-- The numerical consequences of a frame in the window `win`. -/
def WinOK (win : ℝ → ℝ → Prop) (cY Cν : ℝ) : Prop :=
  ∀ aρ B₀ L₀ Cc : ℝ, 1 ≤ L₀ → ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ (Ag : ℝ) {n : ℕ} (F : Fr n)
    (l : ℕ) [NeZero l], F.At win aρ B₀ L₀ Ag M l →
  F.OK cY ∧ (∀ j ≤ F.N, 0 < F.sig j ∧ 0 < F.bet j / F.K ∧ F.bet j / F.K ≤ 1 ∧
    1 / Real.sqrt (F.bet j / F.K) ≤ M ^ 32 ∧ Cc / Real.sqrt (F.bet j / F.K) ≤ M ^ 33) ∧
  F.m.im ≤ Real.log M ^ 2 ∧ F.m.im ≤ M ∧ ‖F.m‖ ≤ Cν * F.m.im ∧
  (F.N : ℝ) + 1 ≤ 61 * Real.log M ∧ (F.N : ℝ) ≤ M ∧
  ∀ (Yo : ℝ) (w : ℂ), F.Near Yo w → ‖w‖ ≤ Cν + 1 ∧ 0 < Yo ∧ M ^ (9 / 10 : ℝ) ≤ F.Ko Yo ∧
    F.Ko Yo ≤ M ^ 2 ∧
    0 < F.bo Yo ∧ (F.bo Yo)⁻¹ ≤ M ^ 62 ∧ 1 ≤ F.Ko Yo / F.bo Yo ∧ F.Ko Yo / F.bo Yo ≤ M ^ 100

/-- The central window (24.1) [rg:ranges]; at `𝔟 = 𝔪` it contains `|E| ≤ M^{−.003}`. -/
def winC (𝔟 E : ℝ) : Prop := |E| ≤ 3 * 𝔟 ^ (-(0.003 : ℝ))

/-- What the installation reads of the incoming states of a square, as a property of the history;
the arguments are the cell constant and a pair of constants that follow `L₀`. -/
abbrev MtTy : Type 1 := ℝ → ℝ × ℝ → ∀ {n : ℕ}, Fr n → ∀ (l : ℕ) [NeZero l], HistProp l n

/-- The central case: `MetOK` at every incoming state. -/
def MtC : MtTy := fun _ θ _ F _ _ _ h j => ∀ j' ≤ j, MetOK θ.1 (h.pre F j') (h.c.cell j')

/-- The costs, ceilings and prices that hold for every assignment from the lines `Mt`. The four
functions depend on `M` and `𝔟`. -/
def PriceAt (win : ℝ → ℝ → Prop) (Mt : MtTy) (Hact pr bmax ex : ℝ → ℝ → ℝ) : Prop :=
  ∀ (Cc aρ B₀ L₀ : ℝ) (θ : ℝ × ℝ), 0 < Cc → 1 ≤ L₀ → 0 < θ.1 → 0 < θ.2 → ∃ M₀ : ℝ,
  ∀ M : ℝ, M₀ ≤ M → ∀ (Ag : ℝ) {n : ℕ} (F : Fr n) (L k np : ℕ) [NeZero L] [NeZero np], 4 ≤ k →
    k ≤ L → np = 6 * Host.tileLen L k → F.At win aρ B₀ L₀ Ag M np →
  0 ≤ Hact M F.𝔟 ∧ 4 * Hact M F.𝔟 ≤ ex M F.𝔟 ∧ 0 ≤ pr M F.𝔟 ∧
  ∀ (Ω κ I : Type) (mk : Finset (Tl k)) (la : I → Tl k) (nat : Ω → Fin n → Site L → ℝ)
    (A : Asg L k np n Ω κ I), IsAsg F (Hact M F.𝔟) mk la nat A → ∀ ω,
  (∀ a, Mt Cc θ F np κ (A.hp ω a) F.N) → (∀ i, Mt Cc θ F np κ (A.hx ω i) F.N) →
    Price F (pr M F.𝔟) (bmax M F.𝔟) (ex M F.𝔟) A ω ∧ BlockOK M F A ω

/-- The unrestricted price on the cells of the host: rank at most `pu` per unit of standardized
cost, with no ceiling on the cost. -/
def FreePrice (F : Fr n) (pu : ℝ) (A : Asg L k np n Ω κ I) (ω : Ω) : Prop :=
  ∀ j ≤ F.N, ∀ q, ∀ (δ' : ℝ) (z : Site L → ℝ), (δ' = F.dl ∨ δ' = F.dl / 2) →
    (∀ x, ¬ A.c.cell j x = q → z x = 0) →
    ((rest (cellBlock (A.c.cell j) q (A.c.V j ω q)) δ' z).rank : ℝ) ≤
      pu * ((∑ x, z x ^ 2) / F.sig j ^ 2)

/-- The unrestricted price holds for every assignment from the lines `Mt` on the primary squares.
-/
def FreeAt (win : ℝ → ℝ → Prop) (Mt : MtTy) (pu : ℝ → ℝ → ℝ) : Prop :=
  ∀ (Cc aρ B₀ L₀ : ℝ) (θ : ℝ × ℝ), 0 < Cc → 1 ≤ L₀ → 0 < θ.1 → 0 < θ.2 → ∃ M₀ : ℝ,
  ∀ M : ℝ, M₀ ≤ M → ∀ (Ag : ℝ) {n : ℕ} (F : Fr n) (L k np : ℕ) [NeZero L] [NeZero np], 4 ≤ k →
    k ≤ L → np = 6 * Host.tileLen L k → F.At win aρ B₀ L₀ Ag M np →
  0 ≤ pu M F.𝔟 ∧
  ∀ (Ω κ I : Type) (Hact : ℝ) (mk : Finset (Tl k)) (la : I → Tl k) (nat : Ω → Fin n → Site L → ℝ)
    (A : Asg L k np n Ω κ I), IsAsg F Hact mk la nat A → ∀ ω,
  (∀ a, Mt Cc θ F np κ (A.hp ω a) F.N) → FreePrice F (pu M F.𝔟) A ω

/-- The lines `Mt` contain `MetOK` at every incoming state, with a constant that depends on the
pair that follows `L₀`. -/
def HasMet (Mt : MtTy) : Prop := ∃ CZ : ℝ × ℝ → ℝ, (∀ θ, 0 < θ.1 → 0 < CZ θ) ∧
  ∀ (Cc : ℝ) (θ : ℝ × ℝ) {n : ℕ} (F : Fr n) (l : ℕ) [NeZero l] (κ : Type) (h : Hist l n κ) (j : ℕ),
    Mt Cc θ F l κ h j → ∀ j' ≤ j, MetOK (CZ θ) (h.pre F j') (h.c.cell j')

/-- The central lines contain `MetOK`. -/
theorem mtC_met : HasMet MtC :=
  ⟨fun θ => θ.1, fun _ h => h, fun _ _ _ _ _ _ _ _ _ h => h⟩

/-- The residual of one cell: `diag(v) − ℰ`. -/
def Asg.res (A : Asg L k np n Ω κ I) (F : Fr n) (nat : Ω → Fin n → Site L → ℝ) (ω : Ω) (j : ℕ)
    (q : κ) : Matrix (Site L) (Site L) ℝ :=
  diagonal (cut (A.c.cell j) q fun x => F.sig j * A.dv F nat ω j x) -
    install (cellBlock (A.c.cell j) q (A.c.V j ω q)) (A.c.Φ j ω q)

/-- **`Residuals`**: native minus reference is the sum of the residuals over stages and cells; the
individual ranks on unmarked tiles and the individual `ℓ¹` norms on marked tiles are bounded by
the charged costs before any cancellation, (27.2) [low:C:2]; every partial restoration keeps
polynomial range and rows. The rank is at most `pu` per unit cost on every set of unmarked tiles,
and at most `pr` on a set of unmarked tiles whose own charged discrepancies are at most `bmax`
(Proposition 20 [low:M:warm]). -/
def Residuals (F : Fr n) (Hact pr pu bmax Yo M : ℝ) (mk : Finset (Tl k))
    (nat : Ω → Fin n → Site L → ℝ) (A : Asg L k np n Ω κ I) (ω : Ω) : Prop := by
  classical exact
  (natMat Yo F (nat ω) - A.host Yo F ω = ((Yo / F.m.im : ℝ) : ℂ) •
    (∑ j ∈ Finset.range (F.N + 1), ∑ q ∈ Finset.univ.image (A.c.cell j),
      A.res F nat ω j q).map Complex.ofReal) ∧
  (∀ 𝒯 : Finset (Tl k), Disjoint 𝒯 mk →
    let rk : ℝ := ∑ j ∈ Finset.range (F.N + 1), ∑ q ∈ (Finset.univ.filter fun x => ∃ a ∈ 𝒯,
      InTile L k a x).image (A.c.cell j), ((A.res F nat ω j q).rank : ℝ)
    rk ≤ pu * ∑ a ∈ 𝒯, A.tc F nat Hact ω a ∧
    ((∀ a ∈ 𝒯, ∀ j ≤ F.N, Hact < tcost L k (A.dv F nat ω j) a →
        tcost L k (A.dv F nat ω j) a ≤ bmax) →
      rk ≤ pr * ∑ a ∈ 𝒯, A.tc F nat Hact ω a)) ∧
  (∀ 𝒯 : Finset (Tl k), 𝒯 ⊆ mk →
    (∀ j ≤ F.N, ∀ x, (∃ a ∈ 𝒯, InTile L k a x) → ∀ z, z ≠ x →
      A.res F nat ω j (A.c.cell j x) x z = 0) ∧
    (∑ j ∈ Finset.range (F.N + 1), ∑ x ∈ Finset.univ.filter fun x => ∃ a ∈ 𝒯, InTile L k a x,
      |A.res F nat ω j (A.c.cell j x) x x|) ≤
      F.K ^ (0.02 : ℝ) * F.𝔟 ^ bjExp * ∑ a ∈ 𝒯, A.tc F nat Hact ω a) ∧
  ∀ Z : Finset (ℕ × κ), (∀ p ∈ Z, p.1 ≤ F.N) →
    let R := A.host Yo F ω + ((Yo / F.m.im : ℝ) : ℂ) •
      (∑ p ∈ Z, A.res F nat ω p.1 p.2).map Complex.ofReal
    Host.RangeLe R (M ^ 100) ∧ Host.RowSumLe R (2 * M ^ 100)

/-- A charged discrepancy of a tile is at most the cost of the tile, so the second rank bound of
`Residuals` applies to a set of tiles of cost at most `bmax`. -/
theorem tcost_le_tc (A : Asg L k np n Ω κ I) (F : Fr n) (nat : Ω → Fin n → Site L → ℝ) {Hact : ℝ}
    (hH : 0 ≤ Hact) (ω : Ω) (a : Tl k) {j : ℕ} (hj : j ≤ F.N)
    (h : Hact < tcost L k (A.dv F nat ω j) a) :
    tcost L k (A.dv F nat ω j) a ≤ A.tc F nat Hact ω a := by
  have h1 := Finset.single_le_sum (f := fun j => if Hact < tcost L k (A.dv F nat ω j) a then
    tcost L k (A.dv F nat ω j) a else 0) (s := Finset.range (F.N + 1))
    (fun i _ => by split_ifs with h2 <;> linarith) (Finset.mem_range.2 (by omega : j < F.N + 1))
  exact (ite_eq_left h).symm.trans_le h1

/-- The bounds of one primary matrix `H` at `s_w` in scaled units: the per-tile premises of
`Host.entrance` and the passive diagonals. -/
def PrimOut (Z K β : ℝ) (w : ℂ) (δ CP : ℝ) (Mo : ℕ) (Cb Cv : ℕ → ℝ) (am ap : ℝ)
    (H : Matrix (Site l) (Site l) ℂ) : Prop :=
  RealSym H ∧ Host.RangeLe H Z ∧ Host.RowSumLe H Z ∧ ∃ ν : Site l → ℂ,
    IsPositiveRoot H 0 β ν ∧ (∀ x, ‖ν x - w‖ ≤ δ) ∧
    AnalyticGap (analyticQ (Host.green H β ν) β) δ ∧
    (∀ 𝔅 𝔙 : Finset ℕ, 𝔅 ⊆ Finset.range (Mo + 1) → 𝔙 ⊆ Finset.range (Mo + 1) →
      Host.SpatialBounds (Host.resp K β H ν) 𝔅 𝔙 Cb Cv) ∧
    (∃ G : Spatial.CellGrid l, G.Comparable (1 / 3) 1 (Real.sqrt (K / β)) ∧
      Host.FormEquiv (Spatial.SpatialData.ofResp (Host.resp K β H ν)) G am ap) ∧
    ∀ μ : ℝ, 1 ≤ μ → ∀ x, (passiveN (Host.resp K β H ν).C μ x x).re ≤
      CP * (K * (Host.resp K β H ν).mass x)

/-- **`HostWarm`** at one point: the host and its primary matrices meet every premise of
`Host.entrance`. -/
def HostWarm (L k np : ℕ) [NeZero L] [NeZero np] (Z K β : ℝ) (w : ℂ) (δ CP : ℝ) (Mo : ℕ)
    (Cb Cv : ℕ → ℝ) (am ap : ℝ) (H : Matrix (Site L) (Site L) ℂ)
    (Hp : Tl k → Matrix (Site np) (Site np) ℂ) : Prop :=
  RealSym H ∧ Host.RangeLe H Z ∧ Host.RowSumLe H Z ∧
    (∀ a, PrimOut Z K β w δ CP Mo Cb Cv am ap (Hp a)) ∧
    ∀ a x z, Host.inWindow L k (ix a) x → Host.inWindow L k (ix a) z →
      Hp a (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) = H x z

/-- **the terminal property of an auxiliary run**: at `s_w` the state is the one of its matrix,
the root is within `δ` of `m/Y`, and there is a source (26.1) [low:B:1] = (27.4) [low:C:4] on the
sites `p`; `Mt` is what the installation reads of the incoming states. -/
def AuxEnd (F : Fr n) (Mt : HistProp l n) (δ Cw dim : ℝ) {kk : ℕ} (p : Fin kk → Site l) :
    HistProp l n := fun κ h j =>
  Mt κ h j ∧ (j = F.N → ∃ ν : Site l → ℂ,
    h.dat F (F.k F.N) = Host.resp F.K (F.bet F.N) (refMat F.m.im F h.c () h.G) ν ∧
    RealSym (refMat F.m.im F h.c () h.G) ∧
    IsPositiveRoot (refMat F.m.im F h.c () h.G) 0 (F.bet F.N) ν ∧
    (∀ x, ‖ν x - F.m / (F.m.im : ℂ)‖ ≤ δ) ∧
    ∃ q : Src l kk, WarmEnd (h.dat F (F.k F.N)) p Cw F.m.im dim q)

/-- **the terminal property of a primary run.** -/
def PrimW (F : Fr n) (Mt : HistProp l n) (Z Yo : ℝ) (w : ℂ) (δ CP : ℝ) (Mo : ℕ) (Cb Cv : ℕ → ℝ)
    (am ap : ℝ) : HistProp l n := fun κ h j =>
  Mt κ h j ∧ (j = F.N → PrimOut Z (F.Ko Yo) (F.bo Yo) w δ CP Mo Cb Cv am ap
    (refMat Yo F h.c () h.G))

/-- **The primary runs** on every square of a frame: the local run with rejection `M^{−D_*}` and
the terminal property. The constants of the conclusion precede `B₀, D_*, δ`; `θ`, the mesh and
`M₀` follow the stage length, and every weaker `θ` and finer mesh is allowed. -/
def PrimAt (win : ℝ → ℝ → Prop) (Mt : MtTy) (Cc : ℝ) (Mo : ℕ) (CP : ℝ) (Cb Cv : ℕ → ℝ)
    (am ap : ℝ) : Prop :=
  ∀ aρ B₀ DS δ : ℝ, 19 ≤ aρ → 4000 < B₀ → 0 < DS → 0 < δ → ∃ L₀s : ℝ, ∀ L₀ : ℝ,
  L₀s ≤ L₀ → ∃ (θ₀ : ℝ × ℝ) (Ag₀ M₀ : ℝ), 0 < θ₀.1 ∧ 0 < θ₀.2 ∧ ∀ θ : ℝ × ℝ, θ₀.1 ≤ θ.1 →
  0 < θ.2 → θ.2 ≤ θ₀.2 → ∀ Ag : ℝ, Ag₀ ≤ Ag → ∀ M : ℝ, M₀ ≤ M → ∀ (n : ℕ) (F : Fr n) (l : ℕ)
    [NeZero l], F.At win aρ B₀ L₀ Ag M l → ∀ (Yo : ℝ) (w : ℂ), F.Near Yo w →
  LocalRun l F Cc (M ^ (-DS)) (PrimW F (Mt Cc θ F l) (M ^ 100) Yo w δ CP Mo Cb Cv am ap)

/-- **The auxiliary runs** for every member `p` of a class `Adm` of site families: a local run
with rejection `1/2` that ends with a source of dimension `d₁k`. -/
def AuxAt (win : ℝ → ℝ → Prop) (Mt : MtTy) (Cc : ℝ)
    (Adm : ℝ → ℝ → ∀ (l : ℕ) [NeZero l] (kk : ℕ), (Fin kk → Site l) → Prop) (Cw d₁ : ℝ) : Prop :=
  ∀ aρ B₀ δ : ℝ, 19 ≤ aρ → 4000 < B₀ → 0 < δ → ∃ L₀s : ℝ, ∀ L₀ : ℝ,
  L₀s ≤ L₀ → ∃ (θ₀ : ℝ × ℝ) (Ag₀ M₀ : ℝ), 0 < θ₀.1 ∧ 0 < θ₀.2 ∧ ∀ θ : ℝ × ℝ, θ₀.1 ≤ θ.1 →
  0 < θ.2 → θ.2 ≤ θ₀.2 → ∀ Ag : ℝ, Ag₀ ≤ Ag → ∀ M : ℝ, M₀ ≤ M → ∀ (n : ℕ) (F : Fr n) (l : ℕ)
    [NeZero l], F.At win aρ B₀ L₀ Ag M l → ∀ (kk : ℕ) (p : Fin kk → Site l), Adm F.𝔪 F.𝔟 l kk p →
  LocalRun l F Cc (1 / 2) (AuxEnd F (Mt Cc θ F l) δ Cw (d₁ * kk) p)

end Table

end Anderson2D.Assign
