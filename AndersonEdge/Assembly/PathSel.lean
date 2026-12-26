module

public import AndersonEdge.Assembly.PathGrid
public import AndersonEdge.Assembly.StartOrder
public import AndersonEdge.Centers.Output
public import AndersonEdge.Jump.Sparse

/-!
# The path from the selection at `s_w`

§§32, 33 and 36 on one native grid: the tiles, the charges, the residuals and the labels of the path
as functions of the selection at `s_w` and of the sites that are selected at `i`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign Anderson2D.Spatial
open Anderson2D.Forest Anderson2D.Stage AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The data from which the path is built: the grid with its nodes, times and partitions, the
selection of §32 [sec:admission] at `s_w` with the event on which it is used, and the boxes with the
selection of their sites, §36.1 [inw:30.1]. -/
structure PathSel (l l' n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] where
  /-- The laws of the seeds. -/
  P : ∀ k, Measure (Ωs k)
  /-- The laws of the seeds are probabilities. -/
  prob : ∀ k, IsProbabilityMeasure (P k)
  /-- The native grid. -/
  g : GridNodes n
  /-- The node of the physical time zero. -/
  n₀ : ℕ
  /-- The nodes of the stages. -/
  nd : ℕ → ℕ
  /-- The times of the levels. -/
  τ : ℕ → ℝ
  /-- The partitions of the stages. -/
  G : ℕ → CellGrid l
  /-- The selection at `s_w`. -/
  W : SelObj (GridSpace (Site l) n Ωs) l l'
  /-- The event on which the selection is used. -/
  A : Set (GridSpace (Site l) n Ωs)
  /-- The number of the boxes. -/
  nb : ℕ
  /-- The boxes. -/
  bx : BoxFam l (Fin nb)
  /-- The nominal sites. -/
  nom : Fin nb → Site l
  /-- The selected sites as functions of the standardized field at `i`. -/
  sel : (Site l → ℝ) → Fin nb → Site l

namespace PathSel

variable {l l' n : ℕ} [NeZero l] [NeZero l'] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] (D : PathSel l l' n Ωs) [NeZero D.W.q] (H : HostPar)

instance (k : Fin (n + 1)) : IsProbabilityMeasure (D.P k) := D.prob k

/-- The native potential at `s_w`. -/
def X₀ (ω : GridSpace (Site l) n Ωs) : Site l → ℝ := nativeX D.g (1 / H.u) D.n₀ (D.nd 0) ω

/-- The static mask, §33.6 [sub:hybrid-6]. -/
def msk (ω : GridSpace (Site l) n Ωs) : Finset (Tl D.W.k) := D.W.mask (schedLevels H.u D.τ) ω

/-- The region of a supertile on the physical lattice. -/
def reg (a : TileIndex D.W.q D.W.q) : Finset (Site l) :=
  open Classical in Finset.univ.filter (D.W.AboveSet {(tileIdx D.W.q).symm a})

/-- The charges (32.4) [eq:L9], zero off the event. -/
def ch (ω : GridSpace (Site l) n Ωs) (a : TileIndex D.W.q D.W.q) : ℝ :=
  open Classical in if ω ∈ D.A then D.W.chg ω a else 0

/-- The signed blocks of the unmarked fine tiles of a supertile, (33.1) [eq:L11], zero off the
event. -/
def blk (ω : GridSpace (Site l) n Ωs) (a : TileIndex D.W.q D.W.q) : Matrix (Site l) (Site l) ℂ :=
  open Classical in if ω ∈ D.A then
    ∑ b ∈ Finset.univ.filter fun b => b ∉ D.msk H ω ∧
      InSuper D.W.k D.W.q ((tileIdx D.W.q).symm a) b, ∑ j, liftMat D.W.a₀ (D.W.Bl ω j b)
  else 0

/-- The distributed diagonal of the marked fine tiles of a supertile, (33.1) [eq:L11], zero off the
event. -/
def dg (ω : GridSpace (Site l) n Ωs) (a : TileIndex D.W.q D.W.q) (x : Site l) : ℝ :=
  open Classical in if ω ∈ D.A ∧ x ∈ D.reg a then D.W.dPhys ω (D.msk H ω) x else 0

/-- The selected sites at the node of `i`, §36.1 [inw:30.1]. -/
def site (ω : GridSpace (Site l) n Ωs) (j : Fin D.nb) : Site l :=
  D.sel (stdNative D.g H.u H.h D.n₀ (D.nd 1) ω) j

/-- The boxes of the buffer of a set of supertiles: those in a supertile at scaled distance at most
`u² + 1` from the set, so that a label near a site at distance `u²` belongs to the buffer. -/
def buf (S : Finset (TileIndex D.W.q D.W.q)) : Finset (Fin D.nb) :=
  open Classical in Finset.univ.filter fun j => ∃ a ∈ S, ∃ b, D.W.supDist a b ≤ H.u ^ 2 + 1 ∧
    D.bx.box j ⊆ D.reg b

/-- The labels of the components, §36 [sec:centers]. -/
def labels : SiteLabels l D.W.q n Ωs where
  num S := (D.buf H S).card
  nom S j := D.nom ((D.buf H S).equivFin.symm j)
  site S ω j := D.site H ω ((D.buf H S).equivFin.symm j)
  wt S ω j := centerWeight D.bx (varCost H.u) (fun x => ∑ a ∈ S, D.dg H ω a x)
    ((D.buf H S).equivFin.symm j)

/-- **The path from the selection**, with the frames `V` of the lists. -/
def path (dm : ℕ → ℕ) (V : ∀ s : ListIx l, GridSpace (Site l) n Ωs →
    Matrix (Fin s.1) (Fin (dm s.1)) ℝ) : AsmPath l D.W.q n Ωs where
  P := D.P
  prob := D.prob
  g := D.g
  n₀ := D.n₀
  nd := D.nd
  τ := D.τ
  Fa := D.reg
  ds := D.W.supDist
  B := D.ch
  Rs := D.blk H
  e := D.dg H
  Pe ω a := pointDiag Finset.univ (D.site H ω) (D.bx.sum (D.dg H ω a))
  Y := D.labels H
  m₀ := D.W.m + (liftShift D.W.h D.W.h' : ℂ)
  G := D.G
  dm := dm
  V := V

/-- The reference operator at `s_w` with the static mask, (33.1) [eq:L11]. -/
def base (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ :=
  (D.W.pt (D.X₀ H) ω (D.msk H ω)).base

/-- The state at `s_w`. -/
def st (ω : GridSpace (Site l) n Ωs) : RespData l :=
  nodeSt D.g H.u (4 - H.d) D.n₀ (D.base H ω) (D.nd 0) ω

end PathSel

/-- The constants of the output of §33 [sec:hybrid] that the construction reads. -/
structure SelConst where
  /-- The power of the failure. -/
  A : ℝ
  /-- The cap of the charges. -/
  acap : ℝ
  /-- The power of the width of the supertiles. -/
  Cd : ℝ
  /-- The lower constant of the form. -/
  b : ℝ
  /-- The upper constant of the form. -/
  B : ℝ
  /-- The empirical error. -/
  e₀ : ℝ
  /-- The constant of the passive diagonal. -/
  CP : ℝ
  /-- The constant of the factors. -/
  C : ℝ
  /-- The top order. -/
  Mo : ℕ
  /-- The constants of the moments. -/
  Ck : ℕ → ℝ

variable {l l' n : ℕ} [NeZero l] [NeZero l'] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The output of §33 [sec:hybrid] and the sparse event of §35.1 [sub:compress-2] on the nodes of
the path. -/
structure PathSel.SelOk (D : PathSel l l' n Ωs) (H : HostPar) (c : SelConst) : Prop where
  /-- The size, the energy and the mesh of the selection. -/
  host : D.W.u = H.u ∧ D.W.d = H.d ∧ D.W.h = H.h
  /-- The nodes `0 < s_w < i`. -/
  node : D.n₀ < D.nd 0 ∧ D.nd 0 < D.nd 1 ∧ D.nd 1 ≤ n ∧ physTime D.g H.h D.n₀ = 0 ∧
    physTime D.g H.h (D.nd 0) = 60 * Real.log H.u
  /-- The times of the levels. -/
  times : RoundedTimes H.u D.τ
  /-- The imaginary part of the center. -/
  center : 1 / 8 ≤ D.W.m.im
  /-- The tiles. -/
  geom : HybGeom (H.u ^ c.Cd) H.T D.W
  /-- The output of §32.1 [sub:admission-1] with the past of `s_w`. -/
  sel : SelOut (gridPast (D.nd 0)) (gridMeasure D.P) (gluePar 1 (4 * c.acap)) c.b c.B c.e₀ c.CP
    c.acap (c.A + 1) H.T c.C c.Mo c.Ck (D.X₀ H) D.W
  /-- The event is known at `s_w`, it lies in the event of the selection, and on it every ball of
  scaled radius `e^{100i}` meets few charged supertiles. -/
  event : D.A ⊆ D.W.A ∧ MeasurableSet[gridPast (D.nd 0)] D.A ∧ ∀ ω ∈ D.A,
    SparseAt D.W (Real.exp (100 * insertTime H.u)) (sparseCount (c.A - 1) H.T H.u) ω

/-- The sites of §36.1 [inw:30.1] on the path: the boxes in the supertiles, the selection at the
node of `i`, and the tests `bad` at the selected sites. -/
structure PathSel.SiteOk (D : PathSel l l' n Ωs) [NeZero D.W.q] (H : HostPar) (A₀ Cw : ℝ)
    (𝒞 : SiteFam) (bad : Site l → Set (Site l → ℝ)) (F : BoxFam l (TileIndex D.W.q D.W.q))
    (lab : Finset (Fin D.nb)) (E : Set (Site l → ℝ)) : Prop where
  /-- The supertiles are rectangles. -/
  tiles : TileGeom H.h (H.u ^ Cw) H.T F ∧ ∀ a x, x ∈ D.reg a ↔ x ∈ F.box a
  /-- The record of the sites. -/
  out : CenterOut A₀ H.T H.u H.h (H.u ^ Cw) F D.bx (gridPast (D.nd 1)) (gridMeasure D.P) D.nom
    (D.site H) lab (stdNative D.g H.u H.h D.n₀ (D.nd 1) ⁻¹' E)
  /-- The labels are at sites of the family. -/
  fam : ∀ j ∈ lab, D.nom j ∈ 𝒞 H l ∧ ∀ X, D.sel X j ∈ 𝒞 H l
  /-- The tests. -/
  tests : H.h < Real.exp (-sizeCut H.u) → ∀ X ∉ E, ∀ j, X ∉ bad (D.sel X j)

end AndersonEdge
