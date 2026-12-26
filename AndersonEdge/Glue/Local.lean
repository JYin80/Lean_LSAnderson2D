module

public import AndersonEdge.Glue.Frame
public import AndersonEdge.Lists.EdgeLists

/-!
# The local run on one primary square

§25.2 [sub:common-path-2]: Proposition 19 [pr:warm] with the lists of §19 [sec:primary] is opened
once on a periodic primary; its start and its tests are the tests of the assignment, and one event
serves every admissible family of displacements.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Free Anderson2D.Stage
open Anderson2D.Return Anderson2D.Assign Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

variable {l n : ℕ} [NeZero l] {κ : Type}

/-- The constants of Proposition 19 [pr:warm] on a primary square. -/
structure PrimCst where
  /-- The bound `B_*` of `J₀` in (17.1) [eq:W1]. -/
  Bs : ℝ
  /-- The bound of the passive diagonals. -/
  CP : ℝ
  /-- The bound of the mixed norm after `51 log u`. -/
  Cx : ℝ
  /-- The bounds of the moments `J_m`. -/
  Cm : ℕ → ℝ
  /-- The bounds of the weighted mixed norms at `s_w`. -/
  Cv : ℕ → ℝ
  /-- The constant of the spatial bounds. -/
  C : ℝ
  /-- The constant of the restricted squares. -/
  C₁ : ℝ
  /-- The exponent of the field and form errors. -/
  ϑ : ℝ
  /-- The rate of the spatial weight. -/
  aS : ℝ
  /-- The power of the spatial weight. -/
  bS : ℝ
  /-- The fraction of the directions of a list. -/
  cw : ℝ
  /-- The bound of the source of a list. -/
  Cw : ℝ

/-- The signs of the constants of Proposition 19 [pr:warm]. -/
structure PrimCst.Ok (c : PrimCst) : Prop where
  /-- The constants of the first two choices. -/
  first : 0 < c.Bs ∧ 0 < c.CP ∧ 0 < c.Cx
  /-- The constants after the stage length. -/
  last : 0 < c.ϑ ∧ 0 < c.C₁ ∧ 0 < c.cw ∧ 0 < c.Cw
  /-- The spatial weight. -/
  weight : 0 < c.aS ∧ 0 < c.bS ∧ c.bS < 1

/-- The cells of a history have the geometry of §15.1 at the joins through `j`, in units of the
size `u`. -/
def EdgeGeom (Cc u γ : ℝ) (F : Fr n) : HistProp l n := fun _ h j =>
  ∀ j' ≤ j, CellGeom (edgePre u γ F h j') (h.c.cell j') Cc

/-- The bounds of Proposition 19 [pr:warm] on a history through the join `j`, and at `s_w` the
terminal bounds and the sources of all the lists `S₀`, §19 [sec:primary]. -/
def PrimLines (u γ : ℝ) (F : Fr n) (cs : PrimCst) (Mo : ℕ) {ι : Type} {kk : ι → ℕ}
    (S₀ : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) : HistProp l n := fun _ h j =>
  let ρ := ((l : ℝ) ^ 2) ^ (-F.aρ)
  (TwPrefix' F.E u γ F.𝔟 ρ cs.Bs cs.CP cs.C (F.𝔟 ^ (-cs.ϑ)) cs.aS cs.bS F.m F.g h.lift F.k
      (distFam (l := l)) Mo cs.Cm j (ptOf h.G) ∧
    LateMixed F.E u γ F.𝔟 ρ cs.Cx F.m F.g h.lift F.k j (ptOf h.G) ∧
    ∀ j' ≤ j, SetsAt (edgePre u γ F h j') u F.𝔟 cs.C₁) ∧
  (j = F.N → RootState (edgeDat u γ F h (F.k F.N)) ∧
    (∀ v' ≤ Mo, TerminalEnd (edgeDat u γ F h (F.k F.N)) v' (cs.Cv v')) ∧
    ∀ i, ListOut (edgeDat u γ F h (F.k F.N)) (S₀ i) cs.cw cs.Cw)

/-- The local run for the families with the cell geometry in units of the size `u`: the start event
and the tests of §25.2 [sub:common-path-2] with rejection at most `r`, and the property `W` on every
reached history. The start event does not read the family. -/
def GeomRun (l : ℕ) [NeZero l] (Cc u γ r : ℝ) (F : Fr n) (W : HistProp l n) : Prop :=
  ∀ (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)],
  ∃ Start : Set (GridSpace (Site l) n Ωs), MeasurableSet[gridPast (F.k 0)] Start ∧
    1 - r ≤ (gridMeasure P).real Start ∧ ∀ κ : Type,
  ∃ T : StageCorr' l (GridSpace (Site l) n Ωs) κ → ℕ → Set (GridSpace (Site l) n Ωs),
  TestCausal' T ∧ ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κ,
    (∀ j i, Measurable[gridPast (F.k j)] fun ω => c.Φ j ω i) →
    (∀ j i, Measurable[gridPast (F.k j)] fun ω => c.V j ω i) →
    (∀ j ω, j ≤ F.N → c.AllowedAt' F.dl j ω (edgePre u γ F (histOf c ω) j)) →
    (∀ ω, EdgeGeom Cc u γ F κ (histOf c ω) F.N) →
  (∀ j < F.N, MeasurableSet[gridPast (F.k (j + 1))] (T c j)) ∧
  (∀ j < F.N, JointFailureBound (gridMeasure P) (gridPast (F.k j))
    (stageRej Start (T c) j) r) ∧
  ∀ j ≤ F.N, ∀ ω ∈ stageReached Start (T c) j, W κ (histOf c ω) j

/-! ### The states read the draws and the blocks -/

section States

variable {Ωs Ωs' : Fin (n + 1) → Type}

omit [NeZero l] in
/-- The grid paths of two points with the same draws are equal. -/
private theorem local_gridX (g : GridNodes n) (γ : ℝ) {ω : GridSpace (Site l) n Ωs}
    {ω' : GridSpace (Site l) n Ωs'} (hG : ω.2.1 = ω'.2.1) (i : ℕ) :
    gridX g γ i ω = gridX g γ i ω' := by
  funext x
  simp only [gridX, hG]

/-- The free roots of two points with the same draws are equal. -/
private theorem local_rootPath (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n)
    {ω : GridSpace (Site l) n Ωs} {ω' : GridSpace (Site l) n Ωs'} (hG : ω.2.1 = ω'.2.1) (i : ℕ) :
    Evol.rootPath E γ ρ m g ω i = Evol.rootPath E γ ρ m g ω' i := by
  induction i with
  | zero => simp only [Evol.rootPath, local_gridX g γ hG]
  | succ i ih => simp only [Evol.rootPath, ih, local_gridX g γ hG]

/-- The runs from one base matrix of two points with the same draws are equal. -/
private theorem local_baseRun (H0 : Matrix (Site l) (Site l) ℂ) (E γ ρ : ℝ) (g : GridNodes n)
    {ω : GridSpace (Site l) n Ωs} {ω' : GridSpace (Site l) n Ωs'} (hG : ω.2.1 = ω'.2.1)
    (k₀ : ℕ) (ν₀ : Option (Site l → ℂ)) (r : ℕ) :
    baseRun H0 E γ ρ g ω k₀ ν₀ r = baseRun H0 E γ ρ g ω' k₀ ν₀ r := by
  induction r with
  | zero => simp only [baseRun]
  | succ r ih => simp only [baseRun, ih, local_gridX g γ hG]

/-- Two points with the same draws and the same corrections at the joins through `J` have the same
states at the joins through `J` and at the nodes before the next join. -/
private theorem local_states (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {ℰ' : ℕ → GridSpace (Site l) n Ωs' → Matrix (Site l) (Site l) ℝ}
    {ω : GridSpace (Site l) n Ωs} {ω' : GridSpace (Site l) n Ωs'} (hG : ω.2.1 = ω'.2.1) {J : ℕ}
    (hE : ∀ j ≤ J, ℰ j ω = ℰ' j ω') :
    (∀ j ≤ J, stagePreE E u γ 𝔟 ρ m g ℰ k ω j = stagePreE E u γ 𝔟 ρ m g ℰ' k ω' j) ∧
      ∀ i, lastJoin k i ≤ J →
        stageDataE E u γ 𝔟 ρ m g ℰ k ω i = stageDataE E u γ 𝔟 ρ m g ℰ' k ω' i := by
  have hX := local_gridX (l := l) g γ hG
  have hB : ∀ j ≤ J + 1, stageBaseE m.im ℰ ω j = stageBaseE m.im ℰ' ω' j := by
    intro j hj
    unfold stageBaseE
    rw [Finset.sum_congr rfl fun j' hj' => hE j' (by have := Finset.mem_range.1 hj'; omega)]
  have hO : ∀ j ≤ J, ∀ ν, stagePreOfE E u γ m g ℰ k ω j ν = stagePreOfE E u γ m g ℰ' k ω' j ν := by
    intro j hj ν
    unfold stagePreOfE
    rw [hB j (by omega), hX]
  have hP : ∀ j ≤ J, ∀ ν,
      stagePostE E u γ 𝔟 m g ℰ k ω j ν = stagePostE E u γ 𝔟 m g ℰ' k ω' j ν := by
    intro j hj ν
    unfold stagePostE
    rw [hO j hj ν, hE j hj]
  have hR : ∀ j ≤ J,
      stagePreRootE E u γ 𝔟 ρ m g ℰ k ω j = stagePreRootE E u γ 𝔟 ρ m g ℰ' k ω' j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [stagePreRootE]
      exact local_rootPath E γ ρ m g hG _
    | succ j ih =>
      intro hj
      simp only [stagePreRootE, ih (by omega), hP j (by omega), hB (j + 1) (by omega)]
      exact local_baseRun _ E γ ρ g hG _ _ _
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · unfold stagePreE
    rw [hR j hj, hO j hj]
  · unfold stageDataE stageRootE
    split_ifs with h0
    · rw [hX i, local_rootPath E γ ρ m g hG i]
    · rw [hB _ (by omega), hX i, hR _ hi, hP _ hi, local_baseRun _ E γ ρ g hG]

/-- The corrections of the history of a run at a point are those of the run. -/
private theorem local_corr (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    stageCorrE' (histOf c ω).lift j (ptOf (histOf c ω).G) = stageCorrE' c j ω := by
  simp only [stageCorrE', Hist.lift, histOf]

/-- The states of a run at a point are the states of its history there. -/
private theorem local_eval (u γ : ℝ) (F : Fr n) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)
    (ω : GridSpace (Site l) n Ωs) :
    (∀ j, edgePre u γ F (histOf c ω) j =
      AndersonEdge.stagePre' F.E u γ F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g c F.k ω j) ∧
    ∀ i, edgeDat u γ F (histOf c ω) i =
      AndersonEdge.stageData' F.E u γ F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g c F.k ω i := by
  have hG : (ptOf (histOf c ω).G).2.1 = ω.2.1 := by simp only [ptOf, histOf]
  have H := fun J => local_states F.E u γ F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g F.k hG (J := J)
    fun j _ => local_corr c ω j
  exact ⟨fun j => (H j).1 j le_rfl, fun i => (H _).2 i le_rfl⟩

/-- Two runs with the same corrections at a point at the joins through `J` have the same states
there: at the joins through `J` and at the nodes through that of the join `J`. -/
private theorem local_agree {κ' : Type} (u γ : ℝ) (F : Fr n) (hk : StrictMono F.k)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (c' : StageCorr' l (GridSpace (Site l) n Ωs) κ')
    (ω : GridSpace (Site l) n Ωs) {J : ℕ} (hE : ∀ j ≤ J, stageCorrE' c j ω = stageCorrE' c' j ω) :
    (∀ j ≤ J, edgePre u γ F (histOf c ω) j = edgePre u γ F (histOf c' ω) j) ∧
      ∀ i ≤ F.k J, edgeDat u γ F (histOf c ω) i = edgeDat u γ F (histOf c' ω) i := by
  have H := local_states F.E u γ F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g F.k (rfl : ω.2.1 = ω.2.1) hE
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · rw [(local_eval u γ F c ω).1, (local_eval u γ F c' ω).1]
    exact H.1 j hj
  · rw [(local_eval u γ F c ω).2, (local_eval u γ F c' ω).2]
    refine H.2 i ?_
    rcases Nat.eq_zero_or_pos (lastJoin F.k i) with h0 | h0
    · omega
    · have h1 : F.k (lastJoin F.k i) ≤ i :=
        Nat.findGreatest_of_ne_zero (P := fun j => F.k j ≤ i) rfl h0.ne'
      exact hk.le_iff_le.1 (h1.trans hi)

end States

/-! ### The size and the scale of a state -/

/-- A state before a join in the units of the size `u` has the width, the field and the kernel of
the state of the library frame. -/
private theorem local_pre {u γ : ℝ} {F : Fr n} (h𝔪 : F.𝔪 = γ⁻¹) (h : Hist l n κ) (j : ℕ) :
    edgePre u γ F h j = ⟨u / F.m.im, (h.pre F j).β, (h.pre F j).G, (h.pre F j).ν⟩ := by
  have e : glueFr F.E γ F.𝔟 F.aρ F.m F.g F.N F.k = F := by
    cases F
    subst h𝔪
    simp only [glueFr]
  have e1 := (hist_edge F.E u γ F.𝔟 F.aρ F.m F.g F.N F.k h).1 j
  rwa [e] at e1

/-- The scale of the state before the join `j` is the same for all histories. -/
private theorem local_histScale {u γ : ℝ} {F : Fr n} (h𝔪 : F.𝔪 = γ⁻¹) (h : Hist l n κ) (j : ℕ) :
    (edgePre u γ F h j).h = F.bet j * F.m.im / u := by
  have hβ : (h.pre F j).β = F.bet j := by
    simp only [Hist.pre, Anderson2D.Stage.stagePre', Anderson2D.Stage.stagePreE,
      Anderson2D.Stage.stagePreOfE, Anderson2D.Stage.baseData, Fr.bet]
  rw [local_pre h𝔪, hβ]
  simp only [RespData.h, div_div_eq_mul_div]

/-- The weight `Z_i` of a cell does not read the size of the state. -/
private theorem local_cellZ (a : ℝ) (d : RespData l) (cell : Site l → κ) (i : κ) :
    cellZ (⟨a, d.β, d.G, d.ν⟩ : RespData l) cell i = cellZ d cell i := by
  have hC : (⟨a, d.β, d.G, d.ν⟩ : RespData l).C = d.C := by
    ext x z
    simp only [RespData.C, RespData.y, Matrix.of_apply]
  have hL : realL (⟨a, d.β, d.G, d.ν⟩ : RespData l) = realL d := by
    unfold realL
    rw [hC]
  unfold cellZ
  rw [hL]

/-- The geometry of a partition reads the scale of the state only, and it passes to a relabeling
with the same cells. -/
private theorem local_geom {κ' : Type} {d d' : RespData l} (hd : d.h = d'.h) {cell : Site l → κ}
    {Cc : ℝ} (f : κ → κ') (hf : ∀ x z, f (cell x) = f (cell z) → cell x = cell z)
    (h : CellGeom d cell Cc) : CellGeom d' (fun x => f (cell x)) Cc := by
  classical
  unfold CellGeom at h ⊢
  rw [hd] at h
  refine ⟨fun x z hxz => h.1 x z (hf x z hxz), fun x₀ t ht => le_trans ?_ (h.2 x₀ t ht)⟩
  have e : ((Finset.univ.filter fun z =>
      (Anderson2D.torusDist x₀ z : ℝ) ≤ t / Real.sqrt d'.h).image
      fun x => f (cell x)) = ((Finset.univ.filter fun z =>
        (Anderson2D.torusDist x₀ z : ℝ) ≤ t / Real.sqrt d'.h).image cell).image f := by
    rw [Finset.image_image]
    simp only [Function.comp_def]
  rw [e]
  exact_mod_cast Finset.card_image_le

/-! ### The completion of a family -/

/-- The cells of a family have the geometry in units of the size `u` at the joins through `j`. -/
def local_good (Cc u : ℝ) (F : Fr n) (cell : ℕ → Site l → κ) (j : ℕ) : Prop :=
  ∀ j' ≤ j, ∀ d : RespData l, d.h = F.bet j' * F.m.im / u → CellGeom d (cell j') Cc

open Classical in
/-- The family with zero blocks from its first join without the geometry on, on the cells `cg`. -/
def local_zero {Ω : Type} (Cc u : ℝ) (F : Fr n) (cg : ℕ → Site l → Site l)
    (c : StageCorr' l Ω κ) : StageCorr' l Ω (κ ⊕ Site l) :=
  ⟨fun j x => if local_good Cc u F c.cell j then Sum.inl (c.cell j x) else Sum.inr (cg j x),
    fun j ω => Sum.elim (fun q => if local_good Cc u F c.cell j then c.V j ω q else 0) fun _ => 0,
    fun j ω => Sum.elim (fun q => if local_good Cc u F c.cell j then c.Φ j ω q else 0) fun _ => 0⟩

open Classical in
/-- The same family with the metric of the state before the join in place of the zero metric. -/
def local_fill {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (Cc u : ℝ) (F : Fr n)
    (cg : ℕ → Site l → Site l) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) :
    StageCorr' l (GridSpace (Site l) n Ωs) (κ ⊕ Site l) :=
  let c₀ := local_zero Cc u F cg c
  ⟨c₀.cell, fun j ω i => if local_good Cc u F c.cell j ∧ i.isLeft then c₀.V j ω i else
    ownV ((histOf c₀ ω).pre F j) (c₀.cell j) i, c₀.Φ⟩

section Fill

variable {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {Cc u γ : ℝ} {F : Fr n}
  {cg : ℕ → Site l → Site l}

/-- Without blocks the correction is zero. -/
private theorem local_corr_zero {Ω : Type} {c : StageCorr' l Ω κ} {j : ℕ} {ω : Ω}
    (h : ∀ i, c.Φ j ω i = 0) : stageCorrE' c j ω = 0 := by
  unfold stageCorrE'
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [h, CommonJump.install, transpose_zero, add_zero, smul_zero, Matrix.mul_zero,
    Matrix.zero_mul]

omit [NeZero l] in
/-- The block of a cell after the relabeling by `Sum.inl`. -/
private theorem local_block_inl {β : Type} (cell : Site l → κ) (q : κ)
    (X : Matrix (Site l) (Site l) ℝ) :
    cellBlock (fun x => (Sum.inl (cell x) : κ ⊕ β)) (Sum.inl q) X = cellBlock cell q X := by
  have e : ∀ x, (Sum.inl (cell x) : κ ⊕ β) = Sum.inl q ↔ cell x = q := fun x =>
    Sum.inl_injective.eq_iff
  ext x z
  simp only [cellBlock, Matrix.of_apply]
  by_cases h : cell x = q ∧ cell z = q
  · rw [ite_eq_left h, ite_eq_left ⟨(e x).2 h.1, (e z).2 h.2⟩]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨(e x).1 h'.1, (e z).1 h'.2⟩]

/-- The correction is the same after the relabeling by `Sum.inl`. -/
private theorem local_corr_inl {Ω β : Type} {c : StageCorr' l Ω κ} {c' : StageCorr' l Ω (κ ⊕ β)}
    {j : ℕ} {ω : Ω} (hcell : c'.cell j = fun x => Sum.inl (c.cell j x))
    (hV : ∀ q, c'.V j ω (Sum.inl q) = c.V j ω q) (hΦ : ∀ q, c'.Φ j ω (Sum.inl q) = c.Φ j ω q) :
    stageCorrE' c' j ω = stageCorrE' c j ω := by
  classical
  have e : Finset.univ.image (c'.cell j) =
      (Finset.univ.image (c.cell j)).image (Sum.inl : κ → κ ⊕ β) := by
    rw [hcell, Finset.image_image]
    simp only [Function.comp_def]
  unfold stageCorrE'
  have h : ∀ s : Finset κ, (∑ i ∈ s.image (Sum.inl : κ → κ ⊕ β),
      CommonJump.install (cellBlock (c'.cell j) i (c'.V j ω i))
        ((1 / 2 : ℝ) • (c'.Φ j ω i + (c'.Φ j ω i)ᵀ))) =
      ∑ q ∈ s, CommonJump.install (cellBlock (c.cell j) q (c.V j ω q))
        ((1 / 2 : ℝ) • (c.Φ j ω q + (c.Φ j ω q)ᵀ)) := fun s => by
    rw [Finset.sum_image fun a _ b _ h => Sum.inl_injective h]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hV, hΦ, hcell, local_block_inl]
  convert h (Finset.univ.image (c.cell j)) using 2
  convert e

/-- The corrections of the two completed families: those of the family at the joins with the
geometry, zero after them. -/
private theorem local_corr_fill (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (j : ℕ)
    (ω : GridSpace (Site l) n Ωs) :
    stageCorrE' (local_fill Cc u F cg c) j ω = stageCorrE' (local_zero Cc u F cg c) j ω ∧
      (local_good Cc u F c.cell j →
        stageCorrE' (local_zero Cc u F cg c) j ω = stageCorrE' c j ω) := by
  by_cases hj : local_good Cc u F c.cell j
  · have h1 : stageCorrE' (local_zero Cc u F cg c) j ω = stageCorrE' c j ω :=
      local_corr_inl (by simp only [local_zero, hj, ite_true])
        (fun q => by simp only [local_zero, hj, ite_true, Sum.elim_inl])
        fun q => by simp only [local_zero, hj, ite_true, Sum.elim_inl]
    have h2 : stageCorrE' (local_fill Cc u F cg c) j ω = stageCorrE' c j ω :=
      local_corr_inl (by simp only [local_fill, local_zero, hj, ite_true])
        (fun q => by
          simp only [local_fill, local_zero, hj, Sum.isLeft_inl, and_self, ite_true, Sum.elim_inl])
        fun q => by simp only [local_fill, local_zero, hj, ite_true, Sum.elim_inl]
    exact ⟨h2.trans h1.symm, fun _ => h1⟩
  · have h0 : ∀ i, (local_zero Cc u F cg c).Φ j ω i = 0 := fun i => by
      cases i <;> simp only [local_zero, hj, ite_false, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∀ i, (local_fill Cc u F cg c).Φ j ω i = 0 := fun i => by
      rw [← h0 i]
      simp only [local_fill]
    exact ⟨(local_corr_zero h1).trans (local_corr_zero h0).symm, fun h => absurd h hj⟩

/-- The completed family at the join `j` reads the family at the joins through `j` at the same
point. -/
private theorem local_fill_causal (hk : StrictMono F.k)
    (c c' : StageCorr' l (GridSpace (Site l) n Ωs) κ) (j : ℕ) (ω : GridSpace (Site l) n Ωs)
    (h : ∀ j' ≤ j, c.cell j' = c'.cell j' ∧ c.V j' ω = c'.V j' ω ∧ c.Φ j' ω = c'.Φ j' ω) :
    (local_fill Cc u F cg c).cell j = (local_fill Cc u F cg c').cell j ∧
      (local_fill Cc u F cg c).V j ω = (local_fill Cc u F cg c').V j ω ∧
      (local_fill Cc u F cg c).Φ j ω = (local_fill Cc u F cg c').Φ j ω := by
  have hg : ∀ j' ≤ j, (local_good Cc u F c.cell j' ↔ local_good Cc u F c'.cell j') :=
    fun j' hj' => by
      unfold local_good
      exact forall_congr' fun i => forall_congr' fun hi => by rw [(h i (hi.trans hj')).1]
  have hz : ∀ j' ≤ j, (local_zero Cc u F cg c).cell j' = (local_zero Cc u F cg c').cell j' ∧
      (local_zero Cc u F cg c).V j' ω = (local_zero Cc u F cg c').V j' ω ∧
      (local_zero Cc u F cg c).Φ j' ω = (local_zero Cc u F cg c').Φ j' ω := fun j' hj' => by
    obtain ⟨h1, h2, h3⟩ := h j' hj'
    by_cases hj : local_good Cc u F c.cell j'
    · have hj2 := (hg j' hj').1 hj
      simp only [local_zero, hj, hj2, h1, h2, h3, and_self]
    · have hj2 : ¬ local_good Cc u F c'.cell j' := fun h => hj ((hg j' hj').2 h)
      simp only [local_zero, hj, hj2, ite_false, and_self]
  have hpre : (histOf (local_zero Cc u F cg c) ω).pre F j =
      (histOf (local_zero Cc u F cg c') ω).pre F j :=
    run_pre_congr hk (fun i hi => (hz i hi.le).1) (fun i hi => (hz i hi.le).2.1)
      (fun i hi => (hz i hi.le).2.2) fun _ _ => rfl
  obtain ⟨h1, h2, h3⟩ := hz j le_rfl
  refine ⟨h1, ?_, h3⟩
  funext i
  by_cases hj : local_good Cc u F c.cell j ∧ i.isLeft
  · have hj2 : local_good Cc u F c'.cell j ∧ i.isLeft := ⟨(hg j le_rfl).1 hj.1, hj.2⟩
    simp only [local_fill, hj, hj2, and_self, ite_true, h2]
  · have hj2 : ¬ (local_good Cc u F c'.cell j ∧ i.isLeft) := fun h =>
      hj ⟨(hg j le_rfl).2 h.1, h.2⟩
    simp only [local_fill, hj, hj2, ite_false, h1, hpre]

/-- The completed family is adapted. -/
private theorem local_fill_meas (hk : StrictMono F.k)
    {c : StageCorr' l (GridSpace (Site l) n Ωs) κ}
    (hΦ : ∀ j i, Measurable[gridPast (F.k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (F.k j)] fun ω => c.V j ω i) :
    (∀ j i, Measurable[gridPast (F.k j)] fun ω => (local_fill Cc u F cg c).Φ j ω i) ∧
      ∀ j i, Measurable[gridPast (F.k j)] fun ω => (local_fill Cc u F cg c).V j ω i := by
  have h0Φ : ∀ j i, Measurable[gridPast (F.k j)] fun ω => (local_zero Cc u F cg c).Φ j ω i := by
    intro j i
    by_cases hj : local_good Cc u F c.cell j <;> cases i <;>
      simp only [local_zero, hj, ite_true, ite_false, Sum.elim_inl, Sum.elim_inr]
    exacts [hΦ j _, measurable_const, measurable_const, measurable_const]
  have h0V : ∀ j i, Measurable[gridPast (F.k j)] fun ω => (local_zero Cc u F cg c).V j ω i := by
    intro j i
    by_cases hj : local_good Cc u F c.cell j <;> cases i <;>
      simp only [local_zero, hj, ite_true, ite_false, Sum.elim_inl, Sum.elim_inr]
    exacts [hV j _, measurable_const, measurable_const, measurable_const]
  refine ⟨fun j i => h0Φ j i, fun j i => ?_⟩
  -- the history through the join `j`
  obtain ⟨H, hH⟩ : ∃ H : GridSpace (Site l) n Ωs → Run_HS l n (κ ⊕ Site l), H = fun ω =>
      (fun (a : ℕ) q => if a < j then
          ((local_zero Cc u F cg c).V a ω q, (local_zero Cc u F cg c).Φ a ω q) else 0,
        fun (a : Fin n) => if (a : ℕ) < F.k j then ω.2.1 a else 0) := ⟨_, rfl⟩
  have hHm : Measurable[gridPast (F.k j)] H := by
    rw [hH]
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (F.k j)
    refine Measurable.prodMk ?_ ?_
    · refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun q => ?_
      split_ifs with ha
      · have hle := gridPast_mono (ι := Site l) (Ωs := Ωs) (hk ha).le
        exact ((h0V a q).mono hle le_rfl).prodMk ((h0Φ a q).mono hle le_rfl)
      · exact measurable_const
    · refine measurable_pi_iff.2 fun a => ?_
      split_ifs with ha
      · exact Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le a ha le_rfl))
      · exact measurable_const
  have hpre : ∀ ω, (histOf (local_zero Cc u F cg c) ω).pre F j =
      (run_hist (local_zero Cc u F cg c).cell (H ω)).pre F j := fun ω => by
    refine run_pre_congr hk (fun a _ => ?_) (fun a ha => ?_) (fun a ha => ?_) fun a ha => ?_
    · simp only [histOf, run_hist]
    · simp only [histOf, run_hist, hH, ha, ite_true]
    · simp only [histOf, run_hist, hH, ha, ite_true]
    · simp only [histOf, run_hist, hH, ha, ite_true]
  have hown : Measurable[gridPast (F.k j)] fun ω =>
      ownV ((histOf (local_zero Cc u F cg c) ω).pre F j) ((local_zero Cc u F cg c).cell j) i := by
    simp only [hpre]
    exact (run_ownV_meas F hk (local_zero Cc u F cg c).cell j _ i).comp hHm
  by_cases hi : local_good Cc u F c.cell j ∧ i.isLeft
  · simp only [local_fill, hi, and_self, ite_true]
    exact h0V j i
  · simp only [local_fill, hi, ite_false]
    exact hown

/-- The zero block in the metric of the state is allowed. -/
private theorem local_own_allowed (a δ : ℝ) (d : RespData l) (cell : Site l → κ) (i : κ) :
    SymOpLe (0 : Matrix (Site l) (Site l) ℝ) δ ∧
      cellBlock cell i (0 : Matrix (Site l) (Site l) ℝ) = 0 ∧
      OwnCopyLe (cellBlock cell i (ownV d cell i))
        (cellZ (⟨a, d.β, d.G, d.ν⟩ : RespData l) cell i)
        fun x => Real.sqrt ((⟨a, d.β, d.G, d.ν⟩ : RespData l).β *
          (⟨a, d.β, d.G, d.ν⟩ : RespData l).y x) := by
  refine ⟨⟨isSymm_zero, fun v => ?_⟩, ?_, ?_⟩
  · simp only [Matrix.zero_mulVec, Pi.zero_apply]
    have : 0 ≤ δ ^ 2 * ∑ x, v x ^ 2 := by positivity
    simpa using this
  · ext x z
    simp only [cellBlock, Matrix.of_apply, Matrix.zero_apply, ite_self]
  · have h1 : cellBlock cell i (ownV d cell i) = ownV d cell i :=
      resid_cellBlock_self fun x z h => run_ownV_supp _ _ _ h
    have h2 : ownV d cell i = CommonJump.cellMetric (fun _ : Unit => fun x => Real.sqrt
        ((⟨a, d.β, d.G, d.ν⟩ : RespData l).β * (⟨a, d.β, d.G, d.ν⟩ : RespData l).y x))
        fun _ => cellZ (⟨a, d.β, d.G, d.ν⟩ : RespData l) cell i := by
      rw [local_cellZ]
      simp only [ownV, RespData.y]
    unfold OwnCopyLe
    rw [h1, ← h2, sub_self]
    exact PosSemidef.zero

/-- The completed family is allowed at every point. -/
private theorem local_fill_allowed (hk : StrictMono F.k) (h𝔪 : F.𝔪 = γ⁻¹)
    {c : StageCorr' l (GridSpace (Site l) n Ωs) κ} {j : ℕ} {ω : GridSpace (Site l) n Ωs}
    (hc : c.AllowedAt' F.dl j ω ((histOf c ω).pre F j)) :
    (local_fill Cc u F cg c).AllowedAt' F.dl j ω
      (edgePre u γ F (histOf (local_fill Cc u F cg c) ω) j) := by
  have h0 : edgePre u γ F (histOf (local_fill Cc u F cg c) ω) j =
      edgePre u γ F (histOf (local_zero Cc u F cg c) ω) j :=
    (local_agree u γ F hk _ _ ω fun i _ => (local_corr_fill c i ω).1).1 j le_rfl
  intro i
  by_cases hi : local_good Cc u F c.cell j ∧ i.isLeft
  · obtain ⟨hj, hi'⟩ := hi
    obtain ⟨q, rfl⟩ := Sum.isLeft_iff.1 hi'
    have hs : ∀ i ≤ j, local_good Cc u F c.cell i := fun i hi j' hj' => hj j' (hj'.trans hi)
    have h1 : edgePre u γ F (histOf (local_fill Cc u F cg c) ω) j =
        edgePre u γ F (histOf c ω) j :=
      h0.trans ((local_agree u γ F hk _ _ ω fun i hi =>
        (local_corr_fill (cg := cg) c i ω).2 (hs i hi)).1 j le_rfl)
    rw [h1, local_pre h𝔪]
    obtain ⟨a1, a2, a3⟩ := hc q
    have e1 : (local_fill Cc u F cg c).cell j = fun x => Sum.inl (c.cell j x) := by
      simp only [local_fill, local_zero, hj, ite_true]
    have e2 : (local_fill Cc u F cg c).V j ω (Sum.inl q) = c.V j ω q := by
      simp only [local_fill, local_zero, hj, Sum.isLeft_inl, and_self, ite_true, Sum.elim_inl]
    have e3 : (local_fill Cc u F cg c).Φ j ω (Sum.inl q) = c.Φ j ω q := by
      simp only [local_fill, local_zero, hj, ite_true, Sum.elim_inl]
    have e4 : cellZ ((histOf c ω).pre F j) (fun x => (Sum.inl (c.cell j x) : κ ⊕ Site l))
        (Sum.inl q) = cellZ ((histOf c ω).pre F j) (c.cell j) q := by
      unfold cellZ
      rw [local_block_inl]
    rw [e1, e2, e3, local_block_inl, local_block_inl, local_cellZ, e4]
    exact ⟨a1, a2, a3⟩
  · have e2 : (local_fill Cc u F cg c).V j ω i =
        ownV ((histOf (local_zero Cc u F cg c) ω).pre F j) ((local_fill Cc u F cg c).cell j) i := by
      simp only [local_fill, hi, ite_false]
    have e3 : (local_fill Cc u F cg c).Φ j ω i = 0 := by
      cases i with
      | inl q =>
        have hj : ¬ local_good Cc u F c.cell j := fun h => hi ⟨h, by simp only [Sum.isLeft_inl]⟩
        simp only [local_fill, local_zero, hj, ite_false, Sum.elim_inl]
      | inr q => simp only [local_fill, local_zero, Sum.elim_inr]
    rw [h0, local_pre h𝔪, e2, e3]
    exact local_own_allowed _ _ _ _ i

/-- The cells of the completed family have the geometry at every join through `N`. -/
private theorem local_fill_geom (h𝔪 : F.𝔪 = γ⁻¹)
    (hcg : ∀ j ≤ F.N, ∀ d : RespData l, d.h = F.bet j * F.m.im / u → CellGeom d (cg j) Cc)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (ω : GridSpace (Site l) n Ωs) :
    EdgeGeom Cc u γ F _ (histOf (local_fill Cc u F cg c) ω) F.N := by
  intro j hj
  have hd := local_histScale (u := u) h𝔪 (histOf (local_fill Cc u F cg c) ω) j
  by_cases h : local_good Cc u F c.cell j
  · have e : (histOf (local_fill Cc u F cg c) ω).c.cell j = fun x => Sum.inl (c.cell j x) := by
      simp only [histOf, local_fill, local_zero, h, ite_true]
    rw [e]
    exact local_geom rfl Sum.inl (fun _ _ h => Sum.inl_injective h) (h j le_rfl _ hd)
  · have e : (histOf (local_fill Cc u F cg c) ω).c.cell j = fun x => Sum.inr (cg j x) := by
      simp only [histOf, local_fill, local_zero, h, ite_false]
    rw [e]
    exact local_geom rfl Sum.inr (fun _ _ h => Sum.inr_injective h) (hcg j hj _ hd)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A family with the geometry through the join `j` has the geometry at the scale of every
history. -/
private theorem local_good_of_geom (h𝔪 : F.𝔪 = γ⁻¹)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (ω : GridSpace (Site l) n Ωs) {j : ℕ}
    (h : EdgeGeom Cc u γ F κ (histOf c ω) j) : local_good Cc u F c.cell j := by
  intro j' hj' d hd
  have h1 := h j' hj'
  have h2 := local_histScale (u := u) h𝔪 (histOf c ω) j'
  exact local_geom (h2.trans hd.symm) id (fun _ _ h => h) h1

end Fill

/-! ### The local run -/

/-- The bounds of Proposition 19 [pr:warm] and of the mixed norm through the join `j` read only the
states at the joins and nodes through `j`. -/
private theorem local_prefix {κ' : Type} {Ωs Ωs' : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] [∀ k, MeasurableSpace (Ωs' k)]
    {E u γ 𝔟 ρ Bs CP Cx C Δ aS bS : ℝ} {m : ℂ} {g : GridNodes n}
    {c : StageCorr' l (GridSpace (Site l) n Ωs) κ} {c' : StageCorr' l (GridSpace (Site l) n Ωs') κ'}
    {k : ℕ → ℕ} {Fam : Set (Site l → ℝ)} {Mo : ℕ} {Cm : ℕ → ℝ} {j : ℕ}
    {ω : GridSpace (Site l) n Ωs} {ω' : GridSpace (Site l) n Ωs'}
    (h1 : ∀ j' ≤ j, AndersonEdge.stagePre' E u γ 𝔟 ρ m g c k ω j' =
      AndersonEdge.stagePre' E u γ 𝔟 ρ m g c' k ω' j')
    (h2 : ∀ i ≤ k j, AndersonEdge.stageData' E u γ 𝔟 ρ m g c k ω i =
      AndersonEdge.stageData' E u γ 𝔟 ρ m g c' k ω' i) :
    (AndersonEdge.TwPrefix' E u γ 𝔟 ρ Bs CP C Δ aS bS m g c k Fam Mo Cm j ω →
      AndersonEdge.TwPrefix' E u γ 𝔟 ρ Bs CP C Δ aS bS m g c' k Fam Mo Cm j ω') ∧
    (LateMixed E u γ 𝔟 ρ Cx m g c k j ω → LateMixed E u γ 𝔟 ρ Cx m g c' k j ω') := by
  refine ⟨fun ⟨t0, t1, t2⟩ => ⟨?_, fun i hi hij => ?_, fun j' hj' => ?_⟩,
    fun ⟨m1, m2⟩ => ⟨fun i hi hij ht => ?_, fun j' hj' ht => ?_⟩⟩
  · rw [← h1 0 (Nat.zero_le j)]
    exact t0
  · rw [← h2 i hij]
    exact t1 i hi hij
  · rw [← h1 j' hj']
    exact t2 j' hj'
  · rw [← h2 i hij]
    exact m1 i hi hij ht
  · rw [← h1 j' hj']
    exact m2 j' hj' ht

/-- The family of the distances to the sites has at most `l²` functions, all `1`-Lipschitz. -/
private theorem local_fam {l : ℕ} [NeZero l] :
    (∀ f ∈ Finset.univ.image fun x z : Site l => (Anderson2D.torusDist x z : ℝ), LipOne f) ∧
      distFam (l := l) ⊆ ((Finset.univ.image fun x z : Site l => (Anderson2D.torusDist x z : ℝ) :
        Finset (Site l → ℝ)) : Set (Site l → ℝ)) ∧
      ((Finset.univ.image fun x z : Site l => (Anderson2D.torusDist x z : ℝ)).card : ℝ) ≤
        (l : ℝ) ^ (2 : ℝ) := by
  refine ⟨fun f hf => ?_, ?_, ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hf
    refine ⟨fun z => Nat.cast_nonneg _, fun a b => ?_⟩
    have h1 : (Anderson2D.torusDist x a : ℝ) ≤
        Anderson2D.torusDist x b + Anderson2D.torusDist a b := by
      rw [transferSquares_torusDist_comm a b]
      exact_mod_cast transferSquares_torusDist_triangle x b a
    have h2 : (Anderson2D.torusDist x b : ℝ) ≤
        Anderson2D.torusDist x a + Anderson2D.torusDist a b := by
      exact_mod_cast transferSquares_torusDist_triangle x a b
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · simp only [distFam, Finset.coe_image, Finset.coe_univ, Set.image_univ, subset_rfl]
  · rw [Real.rpow_two]
    refine (Nat.cast_le.2 Finset.card_image_le).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
    push_cast
    ring

/-- Proposition 19 [pr:warm] opened once on a primary square of side `l`, with all its lists: the
failure is at most half of the first threshold `e^{−H}`, `H = C_H log u`, of §25.2
[sub:common-path-2]. The constants of the bounds are chosen before the power `D₁` of (25.2)
[eq:G96] and before the constants of the lists. -/
theorem prim_geomRun (h : EdgeListsStmt) (B Cc : ℝ) (hB : 0 < B) : ∃ d₀ Bs CP : ℝ, 0 < d₀ ∧
    ∀ Mo : ℕ, ∃ (Cx : ℝ) (Cm Cv : ℕ → ℝ), ∀ D₁ cs Cs CL Cl : ℝ, 0 < D₁ → 0 < cs → 0 < Cs →
    0 < CL → 0 ≤ Cl → ∃ L₀s : ℝ, 1 ≤ L₀s ∧ ∀ L₀ : ℝ, L₀s ≤ L₀ → ∃ (c : PrimCst) (Ag u₀ : ℝ),
    c.Ok ∧ (c.Bs = Bs ∧ c.CP = CP ∧ c.Cx = Cx ∧ c.Cm = Cm ∧ c.Cv = Cv) ∧
    ∀ (u M T d : ℝ), u₀ ≤ u → EdgeParams (B + 1) d₀ u M T d → ∀ (l : ℕ) [NeZero l] (m : ℂ),
    BasePt 10000 (gluePow B) u (edgeVar M T) (glueBase u) l (4 - d) m →
    ∀ (ι : Type) [Fintype ι] (kk : ι → ℕ) (S₀ : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ),
    (∀ i, 1 ≤ kk i ∧ (kk i : ℝ) ≤ CL * u * glueBase u ^ (-(0.04 : ℝ)) ∧
      PrimaryList (Real.sqrt (u / M)) u cs Cs (S₀ i)) →
    (∀ k : ℕ, (Nat.card {i // kk i = k} : ℝ) ≤ Real.exp (Cl * k * Real.log u)) →
    ∀ (n : ℕ) (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), g.MeshCond ((l : ℝ) ^ 2) Ag →
    let F := glueFr (4 - d) (edgeVar M T) (glueBase u) 19 m g N k
    GlueFrame u (edgeVar M T) L₀ F →
      GeomRun l Cc u (edgeVar M T) (Real.exp (-glueRej D₁ u) / 2) F
        (PrimLines u (edgeVar M T) F c Mo S₀) := by
  obtain ⟨d₀, Bs, CP, hd₀, hBs, hCP, h⟩ := h (B + 1) (gluePow B) Cc (by linarith)
    (by unfold gluePow; linarith)
  refine ⟨d₀, Bs, CP, hd₀, fun Mo => ?_⟩
  obtain ⟨Cx, Cm, Cv, hCx, h⟩ := h 10000 (by norm_num) Mo
  refine ⟨Cx, Cm, Cv, fun D₁ cs Cs CL Cl hD₁ hcs hCs hCL hCl => ?_⟩
  obtain ⟨aS, bS, L₀s, haS, hbS, hbS1, -, h⟩ := h (glueFail D₁) 19 2 cs Cs CL Cl
    (by unfold glueFail; positivity) le_rfl two_pos hcs hCs hCL hCl
  refine ⟨max L₀s 1, le_max_right _ _, fun L₀ hL₀ => ?_⟩
  obtain ⟨ϑ, C, C₁, cw, Cw, Ag, u₀, hϑ, hC₁, hcw, hCw, h⟩ := h L₀ ((le_max_left _ _).trans hL₀)
  obtain ⟨u₁, -, hrej⟩ := glue_rejection D₁ hD₁
  refine ⟨⟨Bs, CP, Cx, Cm, Cv, C, C₁, ϑ, aS, bS, cw, Cw⟩, Ag, max u₀ u₁,
    ⟨⟨hBs, hCP, hCx⟩, ⟨hϑ, hC₁, hcw, hCw⟩, ⟨haS, hbS, hbS1⟩⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro u M T d hu hpar l _ m hbase ι _ kk S₀ hS₀ hcard n g N k hmesh F hF Ωs _ P _
  have hr := (hrej u ((le_max_right _ _).trans hu)).1
  have h := h u (glueBase u) M T d ((le_max_left _ _).trans hu) hpar l m hbase ι kk S₀ hS₀ hcard n
    Ωs P g hmesh (Finset.univ.image fun x z : Site l => (torusDist x z : ℝ)) local_fam.1
    local_fam.2.1 local_fam.2.2 N k hF.stages
  obtain ⟨Start, h⟩ := h
  -- the states of a family are those of its histories
  have e1 := fun (κ : Type) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) ω =>
    (local_eval u (edgeVar M T) F c ω).1
  have e2 := fun (κ : Type) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) ω =>
    (local_eval u (edgeVar M T) F c ω).2
  -- the run for one family that satisfies the conditions
  have key : ∀ κ : Type, ∃ Tests : StageCorr' l (GridSpace (Site l) n Ωs) κ → ℕ →
      Set (GridSpace (Site l) n Ωs), TestCausal' Tests ∧
      ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κ,
        (∀ j i, Measurable[gridPast (F.k j)] fun ω => c.Φ j ω i) →
        (∀ j i, Measurable[gridPast (F.k j)] fun ω => c.V j ω i) →
        (∀ j ω, j ≤ F.N →
          c.AllowedAt' F.dl j ω (edgePre u (edgeVar M T) F (histOf c ω) j)) →
        (∀ ω, EdgeGeom Cc u (edgeVar M T) F κ (histOf c ω) F.N) →
        (MeasurableSet[gridPast (F.k 0)] Start ∧
          1 - Real.exp (-glueRej D₁ u) / 2 ≤ (gridMeasure P).real Start) ∧
        (∀ j < F.N, MeasurableSet[gridPast (F.k (j + 1))] (Tests c j)) ∧
        (∀ j < F.N, JointFailureBound (gridMeasure P) (gridPast (F.k j))
          (stageRej Start (Tests c) j) (Real.exp (-glueRej D₁ u) / 2)) ∧
        ∀ j ≤ F.N, ∀ ω ∈ stageReached Start (Tests c) j,
          PrimLines u (edgeVar M T) F
            ⟨Bs, CP, Cx, Cm, Cv, C, C₁, ϑ, aS, bS, cw, Cw⟩ Mo S₀ κ (histOf c ω) j := by
    intro κ
    obtain ⟨Tests, hT, H⟩ := h κ
    refine ⟨Tests, hT, fun c hΦ hV hall hgeo => ?_⟩
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := H c hΦ hV
      (fun j ω hj => by have := hall j ω hj; rwa [e1] at this)
      fun j ω hj => by have := hgeo ω j hj; rwa [e1] at this
    refine ⟨⟨p2, by linarith⟩, fun j _ => p3 j, fun j hj E hE => (p4 j hj E hE).trans ?_,
      fun j hj ω hω => ?_⟩
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hr) _
    · obtain ⟨t, lm, -, s⟩ := p5 j hj ω hω
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at t
      have H := local_prefix (Bs := Bs) (CP := CP) (Cx := Cx) (C := C) (Δ := glueBase u ^ (-ϑ))
        (aS := aS) (bS := bS) (Fam := distFam (l := l)) (Mo := Mo) (Cm := Cm)
        (fun j' (_ : j' ≤ j) => (e1 κ c ω j').symm) fun i (_ : i ≤ F.k j) => (e2 κ c ω i).symm
      refine ⟨⟨H.1 t, H.2 lm, fun j' hj' => ?_⟩, fun hjN => ?_⟩
      · rw [e1]
        exact s j' hj'
      · rw [hjN] at hω
        obtain ⟨q1, -, q3, q4⟩ := p6 ω hω
        rw [e2]
        exact ⟨q1, q3, q4⟩
  have hr0 : 0 ≤ Real.exp (-glueRej D₁ u) / 2 := by positivity
  by_cases hA : ∃ (κ : Type) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ),
      (∀ j i, Measurable[gridPast (F.k j)] fun ω => c.Φ j ω i) ∧
      (∀ j i, Measurable[gridPast (F.k j)] fun ω => c.V j ω i) ∧
      (∀ j ω, j ≤ F.N → c.AllowedAt' F.dl j ω (edgePre u (edgeVar M T) F (histOf c ω) j)) ∧
      ∀ ω, EdgeGeom Cc u (edgeVar M T) F κ (histOf c ω) F.N
  · obtain ⟨κ₀, c₀, a1, a2, a3, a4⟩ := hA
    obtain ⟨T₀, -, H₀⟩ := key κ₀
    refine ⟨Start, (H₀ c₀ a1 a2 a3 a4).1.1, (H₀ c₀ a1 a2 a3 a4).1.2, fun κ => ?_⟩
    obtain ⟨Tests, hT, H⟩ := key κ
    exact ⟨Tests, hT, fun c b1 b2 b3 b4 => (H c b1 b2 b3 b4).2⟩
  · refine ⟨Set.univ, MeasurableSet.univ, ?_, fun κ => ⟨fun _ _ => Set.univ,
      fun _ _ _ _ _ => Iff.rfl, fun c b1 b2 b3 b4 => absurd ⟨κ, c, b1, b2, b3, b4⟩ hA⟩⟩
    have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
      have : IsProbabilityMeasure (stdGauss (Site l)) := run_std_prob _
      unfold gridMeasure
      infer_instance
    rw [probReal_univ]
    linarith


/-- The passage to the library run, §25.2 [sub:common-path-2]: a family is followed up to its first
join without the cell geometry and continued by zero blocks on good cells, and the tests after that
join are void. So the run holds for every cell constant of the library, with the geometry as a
premise inside the property. -/
theorem geomRun_local {Cc u γ r : ℝ} {F : Fr n} {W : HistProp l n} (hu : 0 < u) (hr : 0 ≤ r)
    (hF : F.OK (1 / 8)) (hγ : 0 < γ ∧ F.𝔪 = γ⁻¹)
    (hgood : ∀ j ≤ F.N, ∃ (κc : Type) (cell : Site l → κc), ∀ d : RespData l,
      d.h = F.bet j * F.m.im / u → CellGeom d cell Cc)
    (hW : PathProp u γ F W) (h : GeomRun l Cc u γ r F W) (Cc' : ℝ) :
    LocalRun l F Cc' r fun κ h j => EdgeGeom Cc u γ F κ h j → W κ h j := by
  have hk : StrictMono F.k := hF.2.2.2.2.1
  -- the good cells with the sites as labels
  have hg : ∀ j, ∃ cg : Site l → Site l, j ≤ F.N → ∀ d : RespData l,
      d.h = F.bet j * F.m.im / u → CellGeom d cg Cc := fun j => by
    by_cases hj : j ≤ F.N
    · obtain ⟨κc, cell, hcell⟩ := hgood j hj
      refine ⟨fun x => Function.invFun cell (cell x), fun _ d hd =>
        local_geom rfl (Function.invFun cell) (fun x z hxz => ?_) (hcell d hd)⟩
      have h1 := congrArg cell hxz
      rwa [Function.apply_invFun_apply (f := cell) (a := x),
        Function.apply_invFun_apply (f := cell) (a := z)] at h1
    · exact ⟨id, fun h => absurd h hj⟩
  choose cg hcg using hg
  intro Ωs _ P _ κ
  obtain ⟨Start, hS1, hS2, hS⟩ := h Ωs P
  obtain ⟨T, hT, HT⟩ := hS (κ ⊕ Site l)
  refine ⟨Start, fun c => T (local_fill Cc u F cg c), fun c c' j ω hcc => ?_, hS1, hS2,
    fun c hc => ?_⟩
  · exact hT _ _ j ω fun j' hj' =>
      local_fill_causal hk c c' j' ω fun i hi => hcc i (hi.trans hj')
  · obtain ⟨hΦ, hV, hall, -⟩ := hc
    obtain ⟨m1, m2⟩ := local_fill_meas (Cc := Cc) (u := u) (cg := cg) hk hΦ hV
    obtain ⟨t1, t2, t3⟩ := HT (local_fill Cc u F cg c) m1 m2
      (fun j ω hj => local_fill_allowed hk hγ.2 (hall j ω hj))
      fun ω => local_fill_geom hγ.2 hcg c ω
    refine ⟨t1, t2, fun j hj ω hω hgeo => ?_⟩
    have hj' := local_good_of_geom hγ.2 c ω hgeo
    obtain ⟨s1, s2⟩ := local_agree u γ F hk (local_fill Cc u F cg c) c ω (J := j) fun i hi =>
      (local_corr_fill c i ω).1.trans
        ((local_corr_fill c i ω).2 fun a ha => hj' a (ha.trans hi))
    exact hW _ _ _ _ j hj s1 s2 (t3 j hj ω hω)


/-- The property of a primary run reads the states through the join `j` only, §25.2
[sub:common-path-2]. -/
theorem primLines_path (u γ : ℝ) (F : Fr n) (hk : StrictMono F.k) (cs : PrimCst) (Mo : ℕ)
    {ι : Type} {kk : ι → ℕ} (S₀ : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) :
    PathProp u γ F (PrimLines u γ F cs Mo S₀) := by
  intro κ κ' h h' j hj h1 h2 hW
  -- the bounds through the join `j` in the form of the processes
  have H := local_prefix (Bs := cs.Bs) (CP := cs.CP) (Cx := cs.Cx) (C := cs.C)
    (Δ := F.𝔟 ^ (-cs.ϑ)) (aS := cs.aS) (bS := cs.bS) (Fam := distFam (l := l)) (Mo := Mo)
    (Cm := cs.Cm) (by simpa only [edgePre] using h1) (by simpa only [edgeDat] using h2)
  obtain ⟨⟨t, m, s⟩, hlast⟩ := hW
  refine ⟨⟨H.1 t, H.2 m, fun j' hj' => ?_⟩, fun hjN => ?_⟩
  · rw [← h1 j' hj']
    exact s j' hj'
  · rw [← h2 (F.k F.N) (by rw [hjN])]
    exact hlast hjN


/-- With the cell geometry as a premise, such a property reads the past of `s_w` only, §25.2
[sub:common-path-2]. -/
theorem geom_past {Cc u γ : ℝ} {F : Fr n} (hk : StrictMono F.k) {W : HistProp l n}
    (hW : PathProp u γ F W) :
    PastProp F fun κ h j => EdgeGeom Cc u γ F κ h j → W κ h j := by
  intro κ h h' hh hP hg
  obtain ⟨h1, h2⟩ := AndersonEdge.hist_past u γ F hk h h' hh
  refine hW κ κ h h' F.N le_rfl h1 h2 (hP fun j hj => ?_)
  rw [h1 j hj, hh.cell j hj]
  exact hg j hj


end AndersonEdge
