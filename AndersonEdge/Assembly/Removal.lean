module

public import AndersonEdge.Assembly.OrdCover
public import AndersonEdge.Assembly.ChangeIn
public import AndersonEdge.Density.PastRec
public import AndersonEdge.Common.FailJoint
public import Anderson2D.ListTests.Geometry

/-!
# The removal at the ordinary levels

§43.4 [sub:joint-4]: (43.2) [eq:L45] at every ordinary level and the premises of §31.3 on the law of
the path.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return Anderson2D.Stage AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- **(43.2) [eq:L45] at one ordinary level**: `q` parts that are specified at the start of the leg
fail together, on the records through the level and on the native event, with conditional
probability at most `e^{−bqτ²/log(2 + τ)}`. -/
def LevelClaim (𝒟 : ℝ → OrdData) (cl cρ Cf : ℝ → ℝ) (Cc : ℝ) : PathClaim :=
  @fun _ _ K H b _ l kt n _ _ Ωs _ Q =>
  (𝒟 K.θ).In K.θ (cl K.θ) (cρ K.θ) (Cf K.θ) K.rule H l → ∀ ka, Q.MidNodes H K.θ ka →
    ∀ r, 1 ≤ r → r ≤ numOrd → ∀ (𝒬 : Finset (Finset (TileIndex kt kt)))
      (E : Set (GridSpace (Site l) n Ωs)), MeasurableSet[gridPast (Q.nd r)] E →
      (∀ ω ∈ E, ∀ S ∈ 𝒬, Eligible (schedLevels H.u Q.τ) Q.ds (Q.B ω) r S ∧
        S ∈ partsIn (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) r) (Q.out K H ω (r - 1))) →
      gridMeasure Q.P (E ∩ (Q.Reach K H (r + 1) ∩ {ω | Q.NatAt H (𝒟 K.θ) K.θ Cc (ka r) r ω} ∩
        ⋂ S ∈ 𝒬, Q.Fail K H r S)) ≤
          ENNReal.ofReal (Real.exp (-(b * (𝒬.card * (schedLevels H.u Q.τ).cost r)))) *
            gridMeasure Q.P E

/-! ### The records of the stages -/

section Past

variable {κ A₀ a ε N0 AF D : ℝ} {𝒞 : SiteFam} {Q : AsmPath l kt n Ωs} {K : StageConst}
  {H : HostPar}

/-- A choice among events by a choice with countably many measurable values. -/
private theorem removal_bind_set {α β : Type*} [MeasurableSpace α] [Countable β] {f : α → β}
    (hf : ∀ b, MeasurableSet {a | f a = b}) {p : β → α → Prop}
    (hp : ∀ b, MeasurableSet {a | p b a}) : MeasurableSet {a | p (f a) a} := by
  have e : {a | p (f a) a} = ⋃ b, {a | f a = b} ∩ {a | p b a} := by
    ext a
    simp
  rw [e]
  exact MeasurableSet.iUnion fun b => (hf b).inter (hp b)

/-- A filtered finite set takes a given value on an event if every condition is an event. -/
private theorem removal_filter {α β : Type*} [MeasurableSpace α] [Finite β] (X : Finset β)
    (p : α → β → Prop) [∀ a, DecidablePred (p a)] (hp : ∀ y, MeasurableSet {a | p a y})
    (T : Finset β) : MeasurableSet {a | X.filter (p a) = T} := by
  have e : {a | X.filter (p a) = T} = ⋂ y, {a | (y ∈ X ∧ p a y) ↔ y ∈ T} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter]
  rw [e]
  refine MeasurableSet.iInter fun y => ?_
  rw [measurableSet_setOfPred]
  exact (measurable_const.and (measurableSet_setOfPred.1 (hp y))).iff measurable_const

/-- The static sets of §31.2 take a given value on an event of the charges. -/
private theorem removal_static {α β : Type*} [MeasurableSpace α] [Fintype β] {B : α → β → ℝ}
    (hB : ∀ x, Measurable fun a => B a x) (Λ : LevelData) (ds : β → β → ℝ) (j : ℕ)
    (T : Finset β) : MeasurableSet {a | staticSet Λ ds (B a) j = T} := by
  classical
  unfold staticSet
  induction j generalizing T with
  | zero =>
    simp only [staticSel]
    exact removal_filter _ _ (fun x => measurableSet_lt measurable_const (hB x)) T
  | succ j ih =>
    simp only [staticSel]
    refine removal_bind_set ih (p := fun X a => X.filter (fun x => Λ.drop * Λ.cut (j + 1) <
      compWeight (distGraph ds (Real.exp (11 * Λ.time (j + 1)))) X (B a) x) = T) fun X => ?_
    refine removal_filter _ _ (fun x => measurableSet_lt measurable_const ?_) T
    unfold compWeight
    exact Finset.measurable_sum _ fun y _ => hB y

/-- The graph of the process of §31.2 takes a given value on an event of the charges. -/
private theorem removal_graph {α β : Type*} [MeasurableSpace α] [Fintype β] {B : α → β → ℝ}
    (hB : ∀ x, Measurable fun a => B a x) (Λ : LevelData) (ds : β → β → ℝ) (j : ℕ)
    (G : SimpleGraph β) : MeasurableSet {a | actGraph Λ ds (B a) j = G} := by
  unfold actGraph markedTiles
  exact removal_bind_set (removal_static hB Λ ds Λ.ord) (p := fun C _ =>
    distGraph ds (Real.exp (10 * Λ.time j)) ⊔ SimpleGraph.fromRel (fun x y =>
    j ≤ Λ.ord ∧ x ∈ C ∧ y ∈ C ∧ ds x y ≤ Real.exp (11 * Λ.time j)) = G)
    fun _ => MeasurableSet.const _

/-- The nodes of the stages increase, §43.4 [sub:joint-4]. -/
private theorem removal_mono (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) : Monotone Q.nd := by
  refine monotone_nat_of_le_succ fun m => ?_
  rcases le_or_gt m lastLevel with h | h
  · exact (hQ.nodes.2.1 m h).le
  · rw [hQ.nodes.2.2.2 m h, hQ.nodes.2.2.2 (m + 1) (by omega)]

/-- The charges of (32.4) [eq:L9] are known at every node of a stage. -/
private theorem removal_charge (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (m : ℕ) (x : TileIndex kt kt) :
    Measurable[gridPast (Q.nd m)] fun ω => Q.B ω x :=
  (hQ.charge.1 x).mono (gridPast_mono (removal_mono hQ (Nat.zero_le m))) le_rfl

/-- The residual of a tile after the change at `i` is known at `i`. -/
private theorem removal_resid (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (x : TileIndex kt kt) :
    Measurable[gridPast (Q.nd 1)] fun ω => Q.R 1 ω x := by
  have h1 := (hQ.resid.meas.1 x).mono (gridPast_mono (removal_mono hQ (Nat.zero_le 1))) le_rfl
  have h2 := hQ.resid.meas.2.2 x
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd 1)
  refine Measurable.of_eval_matrix _ fun y z => ?_
  simp only [AsmPath.R, one_ne_zero, ite_false, Matrix.add_apply, Matrix.diagonal_apply]
  refine h1.eval_matrix.add ?_
  split_ifs
  · exact Complex.measurable_ofReal.comp ((measurable_pi_apply y).comp h2)
  · exact measurable_const

omit [NeZero l] in
/-- The sum of two real symmetric matrices is real symmetric. -/
private theorem removal_sym_add {M N : Matrix (Site l) (Site l) ℂ} (hM : RealSym M)
    (hN : RealSym N) : RealSym (M + N) :=
  ⟨hM.1.add hN.1, fun x z => by rw [Matrix.add_apply, Complex.add_im, hM.2, hN.2, add_zero]⟩

/-- The operator `A − ∑ R_a` after the change at `i` is real symmetric, §25.4
[sub:common-path-4]. -/
private theorem removal_sym (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (A : Finset (TileIndex kt kt))
    (ω : GridSpace (Site l) n Ωs) : RealSym (tileOp (Q.R 1 ω) A) := by
  have hR : ∀ x, RealSym (Q.R 1 ω x) := fun x => by
    refine removal_sym_add (hQ.resid.real ω x).1 ⟨Matrix.IsHermitian.ext fun y z => ?_,
      fun y z => ?_⟩
    · by_cases h : y = z
      · subst h
        simp
      · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h), star_zero]
    · by_cases h : y = z
      · subst h
        simp
      · rw [Matrix.diagonal_apply_ne _ h, Complex.zero_im]
  have hS : RealSym (∑ x ∈ A, Q.R 1 ω x) :=
    Finset.sum_induction _ (RealSym (l := l)) (fun _ _ => removal_sym_add)
      ⟨Matrix.isHermitian_zero, fun _ _ => by simp⟩ fun x _ => hR x
  have h0 : RealSym (Anderson2D.hopping l) := Anderson2D.Probe.realSym_hopping
  unfold tileOp
  exact ⟨h0.1.sub hS.1, fun y z => by rw [Matrix.sub_apply, Complex.sub_im, h0.2, hS.2, sub_zero]⟩

/-- The residual `Δ_S` after the change at `i` is known at `i`. -/
private theorem removal_pt (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (S : Finset (TileIndex kt kt)) :
    Measurable[gridPast (Q.nd 1)] fun ω => tilePt (Q.R 1 ω) S := by
  have h := removal_resid hQ
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd 1)
  unfold tilePt
  refine Measurable.of_eval_matrix _ fun y z => ?_
  simp only [Matrix.sum_apply]
  exact Finset.measurable_sum _ fun x _ => (h x).eval_matrix

/-- The resolvent of the state at the node of a stage from `i` on, for a fixed set of tiles, is
known at the node, §25.4 [sub:common-path-4]. -/
private theorem removal_green (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u)
    (A : Finset (TileIndex kt kt)) (r : ℕ) :
    Measurable[gridPast (Q.nd (r + 1))] fun ω => (Q.stAt H 1 (Q.nd (r + 1)) A ω).G := by
  have hR := removal_resid hQ
  have hH : Measurable[gridPast (Q.nd 1)] fun ω => tileOp (Q.R 1 ω) A := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd 1)
    unfold tileOp
    refine Measurable.of_eval_matrix _ fun y z => ?_
    simp only [Matrix.sub_apply, Matrix.sum_apply]
    exact measurable_const.sub (Finset.measurable_sum _ fun x _ => (hR x).eval_matrix)
  exact (stateDat_node (Ωs := Ωs) Q.g hu (4 - H.d)
    (hQ.nodes.1.le.trans (removal_mono hQ (Nat.zero_le (r + 1))))
    (removal_mono hQ (Nat.le_add_left 1 r)) hH (removal_sym hQ A)).2.2.2.1

/-- The test before (42.4) [eq:L38] of a level, for fixed sets, is known at its node. -/
private theorem removal_passes (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) (r : ℕ)
    (A S : Finset (TileIndex kt kt)) :
    MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.passes K H r A S ω} := by
  have hG := removal_green hQ hu A r
  have hΔ := (removal_pt hQ S).mono (gridPast_mono (removal_mono hQ (Nat.le_add_left 1 r))) le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (r + 1))
  exact stateDat_success hG hΔ _ _ _ _

omit [NeZero kt] in
/-- The field `y = Im ν` of a measurable family of states is measurable. -/
private theorem removal_y {α : Type*} [MeasurableSpace α] {d : α → RespData l}
    (hν : Measurable fun a => (d a).ν) (x : Site l) : Measurable fun a => (d a).y x := by
  simp only [RespData.y]
  exact Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)

omit [NeZero kt] in
/-- The conditions of a start other than the root, (A) [eq:gap] and (B) [eq:regular], are an event
on the data of a state with fixed mass scale and width. -/
private theorem removal_data {α : Type*} [MeasurableSpace α] {d : α → RespData l} {m β : ℝ}
    (hm : ∀ a, (d a).m = m) (hβ : ∀ a, (d a).β = β) (hG : Measurable fun a => (d a).G)
    (hν : Measurable fun a => (d a).ν) (c : LegLow) (k : ℕ) (Ck b e : ℝ) (m₀ : ℂ)
    (Gr : CellGrid l) :
    MeasurableSet {a | OpNormLe (analyticQ (d a).G (d a).β) c.qin ∧
      (∀ x z, Real.log (2 + (‖(d a).G x z‖ + 1 / (d a).y x)) ≤ b) ∧
      (c.ym ≤ m₀.im ∧ m₀.im ≤ c.Yp) ∧
      EmpErr (d a) m₀ c.ρ₀ e ∧
      Gr.Comparable c.κm c.κp (ellOf (d a)) ∧
      FormBounds (d a) Gr c.b c.B ∧
      (∀ j ∈ c.low, (d a).J j ≤ c.K j) ∧
      EntranceHigh (d a) k Ck Gr} := by
  obtain ⟨G, hGd⟩ : ∃ G : α → Matrix (Site l) (Site l) ℂ, G = fun a => (d a).G := ⟨_, rfl⟩
  obtain ⟨ν, hνd⟩ : ∃ ν : α → Site l → ℂ, ν = fun a => (d a).ν := ⟨_, rfl⟩
  have hGm : Measurable G := hGd ▸ hG
  have hνm : Measurable ν := hνd ▸ hν
  have hd : d = Anderson2D.Unif.uniform_dat m β G ν := by
    funext a
    rw [← hm a, ← hβ a, hGd, hνd]
  rw [hd]
  have hy : ∀ x, Measurable fun a => (Anderson2D.Unif.uniform_dat m β G ν a).y x :=
    fun x => Anderson2D.Unif.uniform_y_meas (G := G) m β hνm x
  have hform : ∀ {w : α → Site l → ℝ}, (∀ x, Measurable fun a => w a x) → ∀ f : Site l → ℝ,
      Measurable fun a => Gr.form (w a) f := by
    intro w hw f
    have h0 : ∀ I, Measurable fun a => Gr.cellMass (w a) I := fun I => by
      unfold CellGrid.cellMass
      refine Finset.measurable_sum _ fun x _ => ?_
      split_ifs
      exacts [hw x, measurable_const]
    have h1 : ∀ I, Measurable fun a => Gr.cellMean (w a) f I := fun I => by
      unfold CellGrid.cellMean
      refine (Finset.measurable_sum _ fun x _ => ?_).div (h0 I)
      split_ifs
      exacts [(hw x).mul_const _, measurable_const]
    unfold CellGrid.form
    refine (Finset.measurable_sum _ fun x _ => ?_).add
      (Finset.measurable_sum _ fun I _ => Finset.measurable_sum _ fun J _ => ?_)
    · exact (hw x).mul ((measurable_const.sub (h1 _)).pow_const 2)
    · split_ifs
      exacts [((h1 I).sub (h1 J)).pow_const 2, measurable_const]
  have hcont : ∀ w : Site l → ℝ, Continuous fun f : Site l → ℝ => Gr.form w f := by
    intro w
    have h1 : ∀ I, Continuous fun f : Site l → ℝ => Gr.cellMean w f I := fun I => by
      unfold CellGrid.cellMean
      refine (continuous_finsetSum _ fun x _ => ?_).div_const _
      split_ifs
      exacts [continuous_const.mul (continuous_apply x), continuous_const]
    unfold CellGrid.form
    refine (continuous_finsetSum _ fun x _ => ?_).add
      (continuous_finsetSum _ fun I _ => continuous_finsetSum _ fun J _ => ?_)
    · exact continuous_const.mul (((continuous_apply x).sub (h1 _)).pow 2)
    · split_ifs
      exacts [((h1 I).sub (h1 J)).pow 2, continuous_const]
  have h1 : MeasurableSet {a | OpNormLe (analyticQ (G a) β) c.qin} := by
    have hQm : Measurable fun a => analyticQ (G a) β :=
      Measurable.of_eval_matrix _ fun x z => by
        simp only [analyticQ, Matrix.of_apply]
        exact measurable_const.mul (hGm.eval_matrix.pow_const 2)
    refine Anderson2D.Unif.uniform_meas_forall _ _ (fun v => ?_) (fun _ => measurable_const)
      (fun a => ?_) (fun a => by fun_prop)
    · exact Finset.measurable_sum _ fun i _ =>
        ((Finset.measurable_sum _ fun j _ => hQm.eval_matrix.mul_const _).norm).pow_const 2
    · exact continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id)).norm).pow 2
  have h2 : MeasurableSet {a | ∀ x z,
      Real.log (2 + (‖G a x z‖ + 1 / (Anderson2D.Unif.uniform_dat m β G ν a).y x)) ≤ b} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun z => measurableSet_le
      (Real.measurable_log.comp (measurable_const.add (hGm.eval_matrix.norm.add
        (measurable_const.div (hy x))))) measurable_const
  have h3 : MeasurableSet {_a : α | c.ym ≤ m₀.im ∧ m₀.im ≤ c.Yp} := MeasurableSet.const _
  have h4 := Anderson2D.Unif.uniform_empErr_meas (G := G) m β hνm m₀ c.ρ₀ e
  have h5 : MeasurableSet
      {a | Gr.Comparable c.κm c.κp (ellOf (Anderson2D.Unif.uniform_dat m β G ν a))} := by
    have e1 : ∀ a, ellOf (Anderson2D.Unif.uniform_dat m β G ν a) = 1 / Real.sqrt (β / m) :=
      fun a => by simp only [ellOf, RespData.h]
    simp only [e1]
    exact MeasurableSet.const _
  have hmass : ∀ x, Measurable fun a => (Anderson2D.Unif.uniform_dat m β G ν a).mass x := fun x =>
    (measurable_pi_apply x).comp (Anderson2D.Unif.uniform_mass_meas (G := G) m β hνm)
  have hC := Anderson2D.Unif.uniform_C_meas m β hGm hνm
  have h6 : MeasurableSet {a | FormBounds (Anderson2D.Unif.uniform_dat m β G ν a) Gr c.b c.B} := by
    have hlm : ∀ f : Site l → ℝ,
        Measurable fun a => lapForm (Anderson2D.Unif.uniform_dat m β G ν a) f := by
      intro f
      unfold lapForm dotProduct mulVec dotProduct RespData.Lap
      refine Finset.measurable_sum _ fun x _ => measurable_const.mul
        (Finset.measurable_sum _ fun z _ => Measurable.mul_const ?_ _)
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, RespData.T0]
      refine Measurable.sub ?_ ((hC.eval_matrix.norm.pow_const 2).div measurable_const)
      split_ifs
      exacts [hmass x, measurable_const]
    have hlc : ∀ a, Continuous fun f : Site l → ℝ =>
        lapForm (Anderson2D.Unif.uniform_dat m β G ν a) f :=
      fun a => continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have e1 : {a | FormBounds (Anderson2D.Unif.uniform_dat m β G ν a) Gr c.b c.B} =
        {a | ∀ f, c.b * Gr.form (Anderson2D.Unif.uniform_dat m β G ν a).mass f ≤
          lapForm (Anderson2D.Unif.uniform_dat m β G ν a) f} ∩
        {a | ∀ f, lapForm (Anderson2D.Unif.uniform_dat m β G ν a) f ≤
          c.B * Gr.form (Anderson2D.Unif.uniform_dat m β G ν a).mass f} := by
      ext a
      exact ⟨fun h => ⟨fun f => (h f).1, fun f => (h f).2⟩, fun h f => ⟨h.1 f, h.2 f⟩⟩
    rw [e1]
    refine (Anderson2D.Unif.uniform_meas_forall _ _
      (fun f => measurable_const.mul (hform hmass f)) hlm
      (fun a => continuous_const.mul (hcont _)) hlc).inter
      (Anderson2D.Unif.uniform_meas_forall _ _ hlm
        (fun f => measurable_const.mul (hform hmass f)) hlc
        (fun a => continuous_const.mul (hcont _)))
  have h7 : MeasurableSet
      {a | ∀ j ∈ c.low, (Anderson2D.Unif.uniform_dat m β G ν a).J j ≤ c.K j} := by
    simp only [Set.ofPred_forall]
    exact Finset.measurableSet_biInter c.low fun j _ =>
      measurableSet_le (Anderson2D.Unif.uniform_J_meas m β hGm hνm j) measurable_const
  have h9 : MeasurableSet {a | (Anderson2D.Unif.uniform_dat m β G ν a).J (2 * k) ≤ Ck} :=
    measurableSet_le (Anderson2D.Unif.uniform_J_meas m β hGm hνm (2 * k)) measurable_const
  have h10 : MeasurableSet {a | CellWeighted (Anderson2D.Unif.uniform_dat m β G ν a) k Ck Gr} := by
    unfold CellWeighted
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact (Anderson2D.Unif.uniform_cellWeighted_one_meas m β hνm hC k Ck Gr).inter
      (Anderson2D.Unif.uniform_cellWeighted_one_meas m β hνm
        (Anderson2D.Unif.uniform_conjT_meas hC) k Ck Gr)
  have h8 : MeasurableSet {a | EntranceHigh (Anderson2D.Unif.uniform_dat m β G ν a) k Ck Gr} :=
    h9.inter h10
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))

omit [NeZero kt] in
/-- The initial estimate (34.4) [eq:L17] of the sources is an event of the resolvent and the
field. -/
private theorem removal_kernel {α : Type*} [MeasurableSpace α] {d : α → RespData l}
    (hG : Measurable fun a => (d a).G) (hν : Measurable fun a => (d a).ν) (CG r X : ℝ) :
    MeasurableSet {a | KernelStart (d a) CG r X} := by
  unfold KernelStart
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun x => MeasurableSet.iInter fun z =>
    measurableSet_le hG.eval_matrix.norm measurable_const).inter
    (MeasurableSet.iInter fun x => (measurableSet_lt measurable_const (removal_y hν x)).inter
      (measurableSet_le (removal_y hν x) measurable_const))

/-- The outstanding set after every level, §31.2, is known at the node of the level; the nodes are
constant after the last stage. -/
private theorem removal_out (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) (r : ℕ) :
    ∀ T, MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.out K H ω r = T} := by
  classical
  induction r with
  | zero => exact AsmPath.out_past hQ hu (Nat.zero_le _)
  | succ r ih =>
    rcases Nat.lt_or_ge lastLevel (r + 1) with hr | hr
    swap
    · exact AsmPath.out_past hQ hu hr
    intro T
    have ih' : ∀ T, MeasurableSet[gridPast (Q.nd (r + 2))] {ω | Q.out K H ω r = T} := fun T =>
      gridPast_mono (removal_mono hQ (Nat.le_succ (r + 1))) _ (ih T)
    have h := removal_charge hQ (r + 2)
    have : Finite (SimpleGraph (TileIndex kt kt)) :=
      Finite.of_injective _ SimpleGraph.adj_injective
    have hn : ¬ r + 1 ≤ numOrd := by unfold lastLevel at hr; omega
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (r + 2))
    simp only [AsmPath.out, hn, ite_false]
    refine removal_bind_set ih' (p := fun A ω => A.filter (fun x => levelCut H.u (r + 1) <
        ∑ y ∈ partOf (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) (r + 1)) A x, Q.B ω y) = T)
      fun A => ?_
    refine removal_bind_set (removal_graph h (schedLevels H.u Q.τ) Q.ds (r + 1))
      (p := fun G ω => A.filter (fun x =>
        levelCut H.u (r + 1) < ∑ y ∈ partOf G A x, Q.B ω y) = T) fun G => ?_
    exact removal_filter _ _ (fun x =>
      measurableSet_lt measurable_const (Finset.measurable_sum _ fun y _ => h y)) T

/-- The outstanding set before a level is known at the node of the level. -/
private theorem removal_before (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) (r : ℕ)
    (T : Finset (TileIndex kt kt)) :
    MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.out K H ω (r - 1) = T} :=
  gridPast_mono (removal_mono hQ (by omega)) _ (removal_out hQ hu (r - 1) T)

/-- The failure of a part at a level, the event of (43.2) [eq:L45], is known at the node of the
level. -/
private theorem removal_fail (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) (r : ℕ)
    (S : Finset (TileIndex kt kt)) :
    MeasurableSet[gridPast (Q.nd (r + 1))] (Q.Fail K H r S) := by
  have h1 := removal_before hQ hu r
  have h2 := fun A => removal_passes hQ hu r A S
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (r + 1))
  exact removal_bind_set h1 (p := fun A ω => ¬ Q.passes K H r A S ω) fun A => (h2 A).compl

/-- The late tests of a level, §31.2, are known at the node of the level. -/
private theorem removal_late (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) (r : ℕ) :
    MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.LateRec K H r ω} := by
  have h1 := removal_before hQ hu r
  have h2 := fun S => removal_fail hQ hu r S
  have h := removal_charge hQ (r + 1)
  have : Finite (SimpleGraph (TileIndex kt kt)) :=
    Finite.of_injective _ SimpleGraph.adj_injective
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (r + 1))
  have e : {ω | Q.LateRec K H r ω} = ⋂ S, {ω | Q.Tested K H r S ω → ω ∉ Q.Fail K H r S} := by
    ext ω
    simp only [AsmPath.LateRec, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [e]
  refine MeasurableSet.iInter fun S => MeasurableSet.imp ?_ (h2 S).compl
  refine removal_bind_set h1 (p := fun A ω =>
    S ∈ partsIn (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) r) A ∧
      (r = lastLevel ∨ ∑ y ∈ S, Q.B ω y ≤ levelCut H.u r)) fun A => ?_
  refine removal_bind_set (removal_graph h (schedLevels H.u Q.τ) Q.ds r)
    (p := fun G ω => S ∈ partsIn G A ∧
      (r = lastLevel ∨ ∑ y ∈ S, Q.B ω y ≤ levelCut H.u r)) fun G => ?_
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).union
    (measurableSet_le (Finset.measurable_sum _ fun y _ => h y) measurable_const))

/-- After the last level nothing is outstanding, and the operator of a stage is that of the clean
path. -/
private theorem removal_op {m : ℕ} (hm : lastLevel < m) (ω : GridSpace (Site l) n Ωs) :
    Q.op K H m ω = Anderson2D.hopping l := by
  rw [AsmPath.op, AsmPath.left, ite_eq_right (by omega), tileOp, Finset.sum_empty, sub_zero]

/-- The data of the state of the clean path at the node of a stage are known at the node. -/
private theorem removal_node (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) (j : ℕ) :
    MeasurableSet[gridPast (Q.nd j)] {ω : GridSpace (Site l) n Ωs |
        nodePt Q.g H.u Q.n₀ (Q.nd j) ω ∈ rootDomain' (Anderson2D.hopping l) (4 - H.d) (1 / H.u)} ∧
      Measurable[gridPast (Q.nd j)]
        (fun ω : GridSpace (Site l) n Ωs =>
          (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Anderson2D.hopping l) (Q.nd j) ω).G) ∧
      Measurable[gridPast (Q.nd j)]
        (fun ω : GridSpace (Site l) n Ωs =>
          (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Anderson2D.hopping l) (Q.nd j) ω).ν) := by
  obtain ⟨h1, -, -, h2, h3⟩ := stateDat_node (Ωs := Ωs) Q.g hu (4 - H.d)
    (hQ.nodes.1.le.trans (removal_mono hQ (Nat.zero_le j))) (le_refl (Q.nd j))
    (H := fun _ => Anderson2D.hopping l) (@measurable_const _ _ _ (gridPast (Q.nd j)) _)
    fun _ => Anderson2D.Probe.realSym_hopping
  exact ⟨h1, h2, h3⟩

/-- The record of a start of the clean path at the node of a stage, §34.1 [sub:response-1], is known
at the node. -/
private theorem removal_start (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) (j : ℕ)
    (c : LegLow) (k : ℕ) (Ck b e : ℝ) (Gr : CellGrid l) :
    MeasurableSet[gridPast (Q.nd j)]
      {ω : GridSpace (Site l) n Ωs | StartState c k Ck b e Q.m₀ Gr (Anderson2D.hopping l)
        (4 - H.d) (1 / H.u) (gridTime Q.g (Q.nd j)) (nodePt Q.g H.u Q.n₀ (Q.nd j) ω).1} := by
  obtain ⟨hdom, hG, hν⟩ := removal_node hQ hu j
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd j)
  -- the point of the record is the point of the node, and its state is the state of the node
  have hpt : ∀ ω : GridSpace (Site l) n Ωs,
      ((nodePt Q.g H.u Q.n₀ (Q.nd j) ω).1, gridTime Q.g (Q.nd j)) =
        nodePt Q.g H.u Q.n₀ (Q.nd j) ω := fun ω => by
    simp only [nodePt]
  have hst : ∀ ω : GridSpace (Site l) n Ωs, stateData' (Anderson2D.hopping l) (4 - H.d) (1 / H.u)
      ((nodePt Q.g H.u Q.n₀ (Q.nd j) ω).1, gridTime Q.g (Q.nd j)) =
        nodeSt Q.g H.u (4 - H.d) Q.n₀ (Anderson2D.hopping l) (Q.nd j) ω := fun ω => by
    rw [hpt ω]
    simp only [nodeSt]
  have hm' : ∀ ω : GridSpace (Site l) n Ωs,
      (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Anderson2D.hopping l) (Q.nd j) ω).m = 1 / (1 / H.u) :=
    fun ω => by
    simp only [nodeSt, stateData']
  have hβ' : ∀ ω : GridSpace (Site l) n Ωs,
      (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Anderson2D.hopping l) (Q.nd j) ω).β =
        remVar (1 / H.u) (gridTime Q.g (Q.nd j)) := fun ω => by
    simp only [nodeSt, stateData', nodePt]
  have h := removal_data hm' hβ' hG hν c k Ck b e Q.m₀ Gr
  refine (congrArg MeasurableSet ?_).mpr (hdom.inter h)
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro s
    have hroot := s.root
    have hgap := s.gap
    have hcap := s.cap
    have hemp := s.emp
    have hcmp := s.part_cmp
    have hform := s.form
    have hmom := s.moments
    have hhigh := s.high
    rw [hpt ω] at hroot
    rw [hst ω] at hgap hcap hemp hcmp hform hmom hhigh
    exact ⟨hroot, hgap, hcap, s.center, hemp, hcmp, hform, hmom, hhigh⟩
  · rintro ⟨hroot, hgap, hcap, hcen, hemp, hcmp, hform, hmom, hhigh⟩
    rw [← hpt ω] at hroot
    rw [← hst ω] at hgap hcap hemp hcmp hform hmom hhigh
    exact ⟨hroot, hgap, hcap, hcen, hemp, hcmp, hform, hmom, hhigh⟩

/-- The record of a stage after the first stage with nothing outstanding, §43.4 [sub:joint-4], is
known at the node of the stage: no list is protected, and every operator is that of the clean
path. -/
private theorem removal_record (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) {r : ℕ}
    (hr : lastLevel < r) :
    MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.Rec K H (r + 1) ω} := by
  have h1 := removal_start hQ hu (r + 1) (K.cl r) (K.k r) (K.Chl r)
    (K.bl H.u Q.τ r (Q.t H (r + 1))) (K.el r) (Q.G (r + 1))
  have h2 := removal_start hQ hu (r + 1) (K.c (r + 1)) (K.k (r + 1)) (K.Ck (r + 1))
    (K.b H.u Q.τ (r + 1)) (K.e (r + 1)) (Q.G (r + 1))
  have h3 := removal_late hQ hu r
  obtain ⟨-, hG, hν⟩ := removal_node hQ hu (r + 1)
  have hP : ∀ m, lastLevel < m → ∀ ω s, ¬ Q.Prot K H m ω s := by
    rintro m hm ω s ⟨-, b, hb, -⟩
    rw [AsmPath.left, ite_eq_right (by omega)] at hb
    exact Finset.notMem_empty b hb
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (r + 1))
  have h4 := removal_kernel hG hν K.CG (Q.t H (r + 1)) (-(2 * Real.log H.h))
  refine (congrArg MeasurableSet ?_).mpr ((h1.inter h3).inter (h2.inter h4))
  ext ω
  have o1 : Q.op K H r ω = Anderson2D.hopping l := removal_op hr ω
  have o2 : Q.op K H (r + 1) ω = Anderson2D.hopping l := removal_op (by omega) ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    have g1 := (h.left r rfl).state
    have g2 := h.start.state
    have g3 := h.start.kernel
    unfold AsmPath.LeftState at g1
    rw [o1] at g1
    rw [o2] at g2 g3
    exact ⟨⟨g1, h.late r rfl (by unfold lastLevel at hr; omega)⟩, g2, g3⟩
  · rintro ⟨⟨g1, g4⟩, g2, g3⟩
    rw [← o1] at g1
    rw [← o2] at g2 g3
    refine ⟨fun i hi => ?_, ⟨g2, g3⟩, fun s hs => absurd hs (hP _ (by omega) ω s),
      fun i hi _ => ?_, fun h0 => absurd h0 (by omega)⟩
    · obtain rfl : r = i := by omega
      exact ⟨g1, fun s hs => absurd hs (hP _ hr ω s)⟩
    · obtain rfl : r = i := by omega
      exact g4

end Past

/-- The outcome of every test and the records of every stage are known at their nodes, §43.4
[sub:joint-4], at all indices: the nodes are constant after the last stage. -/
theorem stage_past {κ A₀ a ε N0 AF D : ℝ} {𝒞 : SiteFam} {Q : AsmPath l kt n Ωs} {K : StageConst}
    {H : HostPar} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) (hW : K.rule.At H l) (r : ℕ) :
    (∀ S, MeasurableSet[gridPast (Q.nd (r + 1))] (Q.Fail K H r S)) ∧
      MeasurableSet[gridPast (Q.nd r)] (Q.Reach K H r) := by
  refine ⟨removal_fail hQ hu r, ?_⟩
  induction r with
  | zero => exact AsmPath.reach_past hQ hu hW (Nat.zero_le _)
  | succ r ih =>
    rcases Nat.lt_or_ge lastLevel r with hr | hr
    swap
    · exact AsmPath.reach_past hQ hu hW (by omega)
    have h1 := gridPast_mono (removal_mono hQ (Nat.le_succ r)) _ ih
    have e : Q.Reach K H (r + 1) = Q.Reach K H r ∩ {ω | Q.Rec K H (r + 1) ω} := by
      ext ω
      simp only [AsmPath.Reach, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun h => ⟨fun j hj => h j (by omega), h _ le_rfl⟩, fun h j hj => ?_⟩
      rcases Nat.lt_or_ge r j with g | g
      · obtain rfl : j = r + 1 := by omega
        exact h.2
      · exact h.1 j g
    rw [e]
    exact MeasurableSet.inter h1 (removal_record hQ hu hr)

/-! ### Cells and distances -/

/-- Powers of `u` are above every multiple of `1 + log u`, §25.5 [sub:common-path-5]. -/
private theorem removal_large (M a : ℝ) (ha : 0 < a) : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    M * (1 + Real.log u) ≤ u ^ a := by
  have hc : 0 < 1 / (2 * (|M| + 1)) := by positivity
  obtain ⟨u₁, H⟩ := Filter.eventually_atTop.1
    (((isLittleO_log_rpow_atTop ha).bound hc).and
      (Real.tendsto_log_atTop.eventually_ge_atTop 1))
  refine ⟨max u₁ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := H u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith [(le_max_right u₁ 2).trans hu]
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
    one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
  have h3 : M * (1 + Real.log u) ≤ (|M| + 1) * (2 * Real.log u) :=
    mul_le_mul (by linarith [le_abs_self M]) (by linarith) (by linarith) (by positivity)
  linarith

/-- The triangle inequality for the scaled distance on the torus, §2 [sec:results]. -/
private theorem removal_tri {l : ℕ} [NeZero l] {h : ℝ} (hh : 0 ≤ h) (x y z : Site l) :
    h * torusDist x z ≤ h * torusDist x y + h * torusDist y z := by
  have hc : ∀ a b : ZMod l, cyclicDist a b = (a - b).valMinAbs.natAbs := fun a b => by
    rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h0
    · simp [h0]
    · rfl
  have ht : ∀ a b c : ZMod l, cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := fun a b c => by
    rw [hc a b, hc b c, hc a c]
    refine (ZMod.natAbs_min_of_le_div_two l _ ((a - b).valMinAbs + (b - c).valMinAbs)
      (by rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]; ring)
      (ZMod.natAbs_valMinAbs_le _)).trans (Int.natAbs_add_le _ _)
  have h1 : torusDist x z ≤ torusDist x y + torusDist y z :=
    max_le ((ht x.1 y.1 z.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((ht x.2 y.2 z.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hh

/-- The distance on the torus is symmetric, §2 [sec:results]. -/
private theorem removal_comm {l : ℕ} (x y : Site l) : torusDist x y = torusDist y x := by
  unfold torusDist cyclicDist
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

/-- At most `2m + 1` classes are within distance `m` of a class, §2 [sec:results]. -/
private theorem removal_cyc_ball {l : ℕ} [NeZero l] (x : ZMod l) (m : ℕ) (s : Finset (ZMod l))
    (hs : ∀ z ∈ s, cyclicDist x z ≤ m) : s.card ≤ 2 * m + 1 := by
  classical
  have h1 : ∀ z ∈ s, z ∈ ((Finset.range (m + 1)).image fun j : ℕ => x - (j : ZMod l)) ∪
      ((Finset.range m).image fun j : ℕ => x + ((j + 1 : ℕ) : ZMod l)) := fun z hz => by
    have h2 := hs z hz
    unfold cyclicDist at h2
    rcases min_le_iff.1 h2 with h3 | h3
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x - z).val,
        Finset.mem_range.2 (by omega), ?_⟩)
      rw [ZMod.natCast_zmod_val]; ring
    · by_cases h0 : (z - x).val = 0
      · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), ?_⟩)
        rw [ZMod.val_eq_zero, sub_eq_zero] at h0
        rw [h0]; simp
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(z - x).val - 1,
          Finset.mem_range.2 (by omega), ?_⟩)
        rw [show (z - x).val - 1 + 1 = (z - x).val by omega, ZMod.natCast_zmod_val]; ring
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
  have h2 := Finset.card_image_le (s := Finset.range (m + 1)) (f := fun j : ℕ => x - (j : ZMod l))
  have h3 := Finset.card_image_le (s := Finset.range m)
    (f := fun j : ℕ => x + ((j + 1 : ℕ) : ZMod l))
  rw [Finset.card_range] at h2 h3
  omega

/-- A set in a ball of scaled radius `ρ ≥ h` has scaled area at most `9ρ²`, §2 [sec:results]. -/
private theorem removal_ball {l : ℕ} [NeZero l] {h ρ : ℝ} (hh : 0 < h) (hρ : h ≤ ρ) (x : Site l)
    (F : Finset (Site l)) (hF : ∀ z ∈ F, h * torusDist x z ≤ ρ) :
    h ^ 2 * (F.card : ℝ) ≤ 9 * ρ ^ 2 := by
  have hD : 1 ≤ ρ / h := (one_le_div hh).2 hρ
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊ρ / h⌋₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := hm ▸ Nat.le_floor (by exact_mod_cast hD)
  have hmD : (m : ℝ) ≤ ρ / h := hm ▸ Nat.floor_le (by linarith)
  have hd : ∀ z ∈ F, torusDist x z ≤ m := fun z hz => by
    rw [hm]
    exact Nat.le_floor ((le_div_iff₀ hh).2 (by linarith [hF z hz]))
  have h1 : (F.image Prod.fst).card ≤ 2 * m + 1 := removal_cyc_ball x.1 m _ fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact le_trans (le_max_left _ _) (hd y hy)
  have h2 : (F.image Prod.snd).card ≤ 2 * m + 1 := removal_cyc_ball x.2 m _ fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact le_trans (le_max_right _ _) (hd y hy)
  have h3 : F.card ≤ (3 * m) * (3 * m) := by
    refine (Finset.card_le_card Finset.subset_product).trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul (h1.trans (by omega)) (h2.trans (by omega))
  have h4 : (F.card : ℝ) ≤ 9 * (ρ / h) ^ 2 := by
    refine (show (F.card : ℝ) ≤ 9 * (m : ℝ) ^ 2 by exact_mod_cast h3.trans_eq (by ring)).trans ?_
    gcongr
  refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg h)).trans_eq ?_
  field_simp

/-- For `T ≥ 2` the mesh of the physical path is at most `(5/4)√(u/M)`, (15.4)
[eq:dictionary]. -/
private theorem removal_mesh {u T M dd h : ℝ} (hu : 0 < u) (hT : 2 ≤ T)
    (hg : EdgeGrid u T M dd h) : h ≤ 5 / 4 * annH u M := by
  have hM0 : 0 < M := by linarith [hg.one_le]
  have hq : 0 < 1 - Real.exp (-T) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -T < 0)
    linarith
  have huγ : 0 < u * edgeVar M T := mul_pos hu (one_div_pos.2 (mul_pos hM0 hq))
  have hh0 : 0 < h := hg.mesh ▸ Real.exp_pos _
  have hsq : h ^ 2 = u / (M * (1 - Real.exp (-T))) := by
    rw [hg.mesh, ← Real.exp_natCast_mul, edgeLog,
      show ((2 : ℕ) : ℝ) * -(-Real.log (u * edgeVar M T) / 2) = Real.log (u * edgeVar M T) by
        push_cast; ring, Real.exp_log huγ, edgeVar, mul_one_div]
  have hw : annH u M ^ 2 = u / M := Real.sq_sqrt (by positivity)
  have hw0 : 0 < annH u M := Real.sqrt_pos.2 (by positivity)
  have e : h ^ 2 * (1 - Real.exp (-T)) = annH u M ^ 2 := by
    rw [hsq, hw]
    field_simp
  refine (pow_le_pow_iff_left₀ hh0.le (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, ← e]
  have h1 : Real.exp (-T) ≤ 9 / 25 := by
    have h2 : Real.exp (-T) ≤ Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    nlinarith [Real.exp_neg_one_lt_d9, Real.exp_pos (-1)]
  nlinarith [sq_nonneg h]

/-- The set of the sites within `4t` of the region, §25.5 [sub:common-path-5]. -/
private theorem removal_mem {l : ℕ} [NeZero l] {h t : ℝ} {F : Finset (Site l)} {x : Site l} :
    x ∈ freezeReg h t F ↔ ∃ s ∈ F, h * torusDist x s ≤ 4 * t := by
  classical
  simp [freezeReg]

/-- The projection at a site depends on the cell of the site only, §25.5 [sub:common-path-5]. -/
private theorem removal_mean {l : ℕ} [NeZero l] {ι ι' : Type} [DecidableEq ι] [DecidableEq ι']
    {cell : Site l → Option ι} {cell' : Site l → Option ι'} {x : Site l}
    (hx : ∀ y, cell y = cell x ↔ cell' y = cell' x) (w : Site l → ℂ) :
    cellMean cell w x = cellMean cell' w x := by
  unfold cellMean
  have e : Nat.card {y // cell y = cell x} = Nat.card {y // cell' y = cell' x} :=
    Nat.card_congr (Equiv.subtypeEquivRight hx)
  rw [e]
  refine congrArg (fun z => z / _) (Finset.sum_congr rfl fun y _ => ?_)
  by_cases h : cell y = cell x
  · rw [ite_eq_left h, ite_eq_left ((hx y).1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((hx y).2 h')]

/-- The sets of a permitted list have scaled area at most one, §25.5 [sub:common-path-5]. -/
private theorem removal_list {l k : ℕ} [NeZero l] {h u cs Cs : ℝ} (hh : 0 < h) (hh3 : h ≤ 1 / 3)
    {𝒬 : Site l → Finset (Finset (Site l))} {c : Site l} {L : Fin k → Finset (Site l)}
    (hL : IsList h u cs Cs 𝒬 c L) (i : Fin k) : h ^ 2 * ((L i).card : ℝ) ≤ 1 := by
  obtain ⟨z, hz, -⟩ := hL.2.2.2.2
  refine (removal_ball hh hh3 (z i) (L i) fun x hx => ?_).trans (by norm_num)
  have h1 : listMat L x i ≠ 0 := by
    have h2 : 0 < (L i).card := Finset.card_pos.2 ⟨x, hx⟩
    simp only [listMat, hx, ite_true]
    positivity
  have h3 : 5 / 4 * h * (torusDist x (z i) : ℝ) ≤ 1 / 8 := hz x i h1
  rw [removal_comm]
  have h4 : 0 ≤ h * torusDist x (z i) := by positivity
  linarith

/-- The cells contained in disjoint regions `D_j`, §25.5 [sub:common-path-5]: the coordinates of all
regions together split into those of the single regions. -/
private theorem removal_cells {l : ℕ} [NeZero l] {J : Type}
    (cell : Site l → ℕ) (D : J → Finset (Site l))
    (hD : ∀ j j' x, x ∈ D j → x ∈ D j' → j = j') : ∃ (I : J → Finset ℕ)
      (cS : ∀ j, Site l → Option {i // i ∈ I j}) (cA : Site l → Option (Σ j, {i // i ∈ I j})),
      (∀ j i, ∃ x, cS j x = some i) ∧ (∀ p, ∃ x, cA x = some p) ∧
      (∀ j x y, cS j x ≠ none → (cS j y = cS j x ↔ cell y = cell x)) ∧
      (∀ j x, (∀ y, cell y = cell x → y ∈ D j) → cS j x ≠ none) ∧
      (∀ j, ∀ x ∉ D j, cS j x = none) ∧
      (∀ x y, cell y = cell x → cA y = cA x) ∧
      (∀ x p, cA x = some p → x ∈ D p.1) ∧
      ∀ j, ∀ x ∈ D j, ∀ a : (Σ j, {i // i ∈ I j}) → ℝ,
        cellField cA a x = cellField (cS j) (fun i => a ⟨j, i⟩) x := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : J → Finset ℕ, ∀ j i, i ∈ I j ↔
      (∃ x, cell x = i) ∧ ∀ x, cell x = i → x ∈ D j :=
    ⟨fun j => (Finset.univ.image cell).filter fun i => ∀ x, cell x = i → x ∈ D j, fun j i => by
      simp⟩
  obtain ⟨cS, hcS⟩ : ∃ cS : ∀ j, Site l → Option {i // i ∈ I j}, ∀ j x i,
      cS j x = some i ↔ (i : ℕ) = cell x := by
    refine ⟨fun j x => if h : cell x ∈ I j then some ⟨cell x, h⟩ else none, fun j x i => ?_⟩
    beta_reduce
    split_ifs with h
    · rw [Option.some_inj, Subtype.ext_iff, eq_comm]
    · exact ⟨fun h1 => by simp at h1, fun h1 => (h (h1 ▸ i.property)).elim⟩
  have hmem : ∀ j (i : {i // i ∈ I j}) x, (i : ℕ) = cell x → x ∈ D j := fun j i x h =>
    ((hI j i).1 i.property).2 x h.symm
  obtain ⟨cA, hcA⟩ : ∃ cA : Site l → Option (Σ j, {i // i ∈ I j}), ∀ x p,
      cA x = some p ↔ (p.2 : ℕ) = cell x := by
    refine ⟨fun x => if h : ∃ j, cell x ∈ I j then some ⟨h.choose, cell x, h.choose_spec⟩ else none,
      fun x p => ?_⟩
    beta_reduce
    split_ifs with h
    · rw [Option.some_inj]
      constructor
      · rintro rfl; rfl
      · intro h1
        have h2 : h.choose = p.1 := hD _ _ x
          (hmem _ ⟨cell x, h.choose_spec⟩ x rfl) (hmem _ p.2 x h1)
        obtain ⟨j, i⟩ := p
        obtain ⟨j', hj'⟩ : ∃ j', j' = h.choose := ⟨_, rfl⟩
        have h3 : cell x ∈ I j' := hj' ▸ h.choose_spec
        have h4 : (⟨h.choose, ⟨cell x, h.choose_spec⟩⟩ : Σ j, {i // i ∈ I j}) =
            ⟨j', ⟨cell x, h3⟩⟩ := by
          subst hj'; rfl
        rw [h4]
        have h5 : j' = j := hj'.trans h2
        subst h5
        exact congrArg (Sigma.mk j') (Subtype.ext h1.symm)
    · exact ⟨fun h1 => by simp at h1, fun h1 => (h ⟨p.1, h1 ▸ p.2.property⟩).elim⟩
  have hsome : ∀ j x, cS j x ≠ none → ∃ i, cS j x = some i := fun j x h =>
    Option.ne_none_iff_exists'.1 h
  refine ⟨I, cS, cA, fun j i => ?_, fun p => ?_, fun j x y hx => ?_, fun j x hx => ?_,
    fun j x hx => ?_, fun x y hxy => ?_, fun x p hp => hmem _ p.2 x ((hcA x p).1 hp),
    fun j x hx a => ?_⟩
  · obtain ⟨x, hx⟩ := ((hI j i).1 i.property).1
    exact ⟨x, (hcS j x i).2 hx.symm⟩
  · obtain ⟨x, hx⟩ := ((hI p.1 p.2).1 p.2.property).1
    exact ⟨x, (hcA x p).2 hx.symm⟩
  · obtain ⟨i, hi⟩ := hsome j x hx
    rw [hi, hcS, ← (hcS j x i).1 hi, eq_comm]
  · have h1 : cell x ∈ I j := (hI j _).2 ⟨⟨x, rfl⟩, hx⟩
    rw [(hcS j x ⟨cell x, h1⟩).2 rfl]
    exact Option.some_ne_none _
  · by_contra h
    obtain ⟨i, hi⟩ := hsome j x h
    exact hx (hmem j i x ((hcS j x i).1 hi))
  · refine Option.ext fun p => ?_
    rw [hcA, hcA, hxy]
  · -- the two expansions on `D_j`
    by_cases hn : cS j x = none
    · have h1 : cA x = none := by
        by_contra h
        obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 h
        have h2 := (hcA x p).1 hp
        have h3 : p.1 = j := hD _ _ x (hmem _ p.2 x h2) hx
        obtain ⟨j', i⟩ := p
        subst h3
        rw [(hcS j' x i).2 h2] at hn
        exact Option.some_ne_none i hn
      unfold cellField
      rw [h1, hn]
    · obtain ⟨i, hi⟩ := hsome j x hn
      have h1 := (hcS j x i).1 hi
      have h2 : cA x = some ⟨j, i⟩ := (hcA x ⟨j, i⟩).2 h1
      have h3 : Nat.card {y // cA y = some ⟨j, i⟩} = Nat.card {y // cS j y = some i} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun y => by rw [hcA, hcS])
      unfold cellField
      rw [h2, hi]
      simp only [h3]

/-- Two histories with the same past have the same values of every function of the past,
§25.5 [sub:common-path-5]. -/
private theorem removal_same {Ω β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    {mp : MeasurableSpace Ω} {ω ω₀ : Ω} (h : ∀ B, MeasurableSet[mp] B → (ω ∈ B ↔ ω₀ ∈ B))
    {f : Ω → β} (hf : Measurable[mp] f) : f ω = f ω₀ :=
  (h _ (hf (measurableSet_singleton (f ω₀)))).2 rfl

/-- An expansion in the cells depends on the cell of the site only, §25.5 [sub:common-path-5]. -/
private theorem removal_const {l : ℕ} {ι : Type} {cell : Site l → Option ι} (a : ι → ℝ)
    {x y : Site l} (h : cell y = cell x) : cellField cell a y = cellField cell a x := by
  unfold cellField
  rw [h]

/-- The two guards on the cells of §25.5 [sub:common-path-5]: a potential that is constant on the
cells and is the difference of two increments with means at most `b` on the cells is at most
`2b`. -/
private theorem removal_guard {l : ℕ} [NeZero l] {cell : Site l → ℕ} {b : ℝ}
    {Y Y' δ : Site l → ℝ} (hδ : ∀ x y, cell y = cell x → δ y = δ x) (hd : ∀ x, δ x = Y' x - Y x)
    (h1 : ∀ x, |∑ y, if cell y = cell x then Y y else 0| ≤
      b * (Nat.card {y // cell y = cell x} : ℝ))
    (h2 : ∀ x, |∑ y, if cell y = cell x then Y' y else 0| ≤
      b * (Nat.card {y // cell y = cell x} : ℝ)) (x : Site l) : |δ x| ≤ 2 * b := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (Nat.card {y // cell y = cell x} : ℝ) := ⟨_, rfl⟩
  have hn0 : 0 < n := by
    have : Nonempty {y // cell y = cell x} := ⟨⟨x, rfl⟩⟩
    rw [hn]
    exact_mod_cast Nat.card_pos
  have h3 : n * δ x = (∑ y, if cell y = cell x then Y' y else 0) -
      ∑ y, if cell y = cell x then Y y else 0 := by
    rw [← Finset.sum_sub_distrib]
    have e : ∀ y, ((if cell y = cell x then Y' y else 0) - if cell y = cell x then Y y else 0) =
        if cell y = cell x then δ x else 0 := fun y => by
      split_ifs with h
      · rw [← hδ x y h, hd]
      · exact sub_zero 0
    rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      hn, Nat.subtype_card (Finset.univ.filter fun y => cell y = cell x) fun y => by simp]
  have h4 : n * |δ x| ≤ n * (2 * b) := by
    rw [← abs_of_pos hn0, ← abs_mul, h3, abs_of_pos hn0]
    refine (abs_sub _ _).trans ?_
    have := h1 x
    have := h2 x
    rw [← hn] at *
    linarith
  exact le_of_mul_le_mul_left h4 hn0

/-- The variance of the increment between the times `θt` and `t`, (15.4) [eq:dictionary]. -/
private theorem removal_var {n : ℕ} {g : GridNodes n} {u h s t : ℝ} {ka k₁ : ℕ} (hu : 0 < u)
    (hh : 0 < h) (h1 : physTime g h ka = s) (h2 : physTime g h k₁ = t) :
    remVar (1 / u) (gridTime g ka) - remVar (1 / u) (gridTime g k₁) =
      h ^ 2 * (Real.exp (-s) - Real.exp (-t)) / u := by
  have e : ∀ (k : ℕ) (r : ℝ), physTime g h k = r →
      remVar (1 / u) (gridTime g k) = h ^ 2 * Real.exp (-r) / u := fun k r hr => by
    have e1 : gridTime g k = r - 2 * Real.log h := by
      unfold physTime at hr
      linarith
    rw [e1, remVar, show -(r - 2 * Real.log h) = Real.log h + Real.log h + -r by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hh]
    field_simp
  rw [e ka s h1, e k₁ t h2]
  ring

/-! ### Scales and parts -/

/-- An ordinary scale is a power of `u`, (31.3) [eq:R3]. -/
private theorem removal_scale_eq {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ordScale u n = u ^ ((1 / 10000 : ℝ) * (13 / 10 + ordRate * ((n : ℝ) - 1))) := by
  unfold ordScale scaleD
  rw [← Real.rpow_mul hu.le]

/-- The first ordinary scale, (31.3) [eq:R3]. -/
private theorem removal_scale_one {u : ℝ} (hu : 0 < u) :
    ordScale u 1 = u ^ (13 / 100000 : ℝ) := by
  rw [removal_scale_eq hu]
  congr 1
  norm_num

/-- The last ordinary scale is `uD^{−0.04}`, (31.3) [eq:R3]. -/
private theorem removal_scale_top {u : ℝ} (hu : 0 < u) :
    ordScale u numOrd = u ^ (1 - 4 / 1000000 : ℝ) := by
  rw [removal_scale_eq hu]
  congr 1
  unfold ordRate numOrd
  push_cast
  norm_num

/-- The ordinary scales increase, (31.3) [eq:R3]. -/
private theorem removal_scale_mono {u : ℝ} (hu : 1 ≤ u) {m n : ℕ} (h : m ≤ n) :
    ordScale u m ≤ ordScale u n := by
  have h1 : 1 ≤ scaleD u := by unfold scaleD; exact Real.one_le_rpow hu (by norm_num)
  have h2 : (0 : ℝ) ≤ ordRate := by unfold ordRate; norm_num
  have h3 : (m : ℝ) ≤ n := by exact_mod_cast h
  have h4 : ordRate * ((m : ℝ) - 1) ≤ ordRate * ((n : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) h2
  unfold ordScale
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

/-- A part of `A` is the part of each of its elements. -/
private theorem removal_part_eq {α : Type*} [Finite α] {G : SimpleGraph α} {A P : Finset α}
    (hP : P ∈ partsIn G A) {a : α} (ha : a ∈ P) : partOf G A a = P := by
  classical
  have := Fintype.ofFinite α
  have haA : a ∈ A := ((partsIn_partition G A).1 a).2 ⟨P, hP, ha⟩
  have hself : a ∈ partOf G A a := by
    unfold partOf
    exact Finset.mem_filter.2 ⟨haA, haA, haA, SimpleGraph.Reachable.refl _⟩
  have hQ : partOf G A a ∈ partsIn G A := by
    unfold partsIn
    exact Finset.mem_image_of_mem _ haA
  by_contra h
  exact Finset.disjoint_left.1 ((partsIn_partition G A).2.1 hQ hP h) hself ha

/-- A part of `A` holds the neighbours in `A` of its elements. -/
private theorem removal_part_adj {α : Type*} [Finite α] {G : SimpleGraph α} {A P : Finset α}
    (hP : P ∈ partsIn G A) {a b : α} (ha : a ∈ P) (hb : b ∈ A) (h : G.Adj a b) : b ∈ P := by
  classical
  have := Fintype.ofFinite α
  have haA : a ∈ A := ((partsIn_partition G A).1 a).2 ⟨P, hP, ha⟩
  rw [← removal_part_eq hP ha]
  unfold partOf
  have hind : (G.induce (A : Set α)).Adj ⟨a, haA⟩ ⟨b, hb⟩ := h
  exact Finset.mem_filter.2 ⟨hb, haA, hb, hind.reachable⟩

/-- An element of `A` outside a part of the graph of the level `m` is at distance more than
`e^{10T_m}` from the part, §25.4 [sub:common-path-4]. -/
private theorem removal_apart {α : Type*} [Fintype α] {Λ : LevelData} {ds : α → α → ℝ} {B : α → ℝ}
    {m : ℕ} {A P : Finset α} (hP : P ∈ partsIn (actGraph Λ ds B m) A) {a b : α} (ha : a ∈ P)
    (hb : b ∈ A) (hbP : b ∉ P) : Real.exp (10 * Λ.time m) < ds a b := by
  by_contra h
  have hab : a ≠ b := fun e => hbP (e ▸ ha)
  have hadj : (actGraph Λ ds B m).Adj a b := by
    unfold actGraph distGraph
    rw [SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
    exact Or.inl ⟨hab, Or.inl (not_lt.1 h)⟩
  exact hbP (removal_part_adj hP ha hb hadj)

/-- The time of an ordinary level lies in `[T_r, T_r + 1]`, §31.1. -/
private theorem removal_tau {u : ℝ} {τ : ℕ → ℝ} (h : RoundedTimes u τ) {r : ℕ} (hr : r ≤ numOrd) :
    ordScale u r ≤ τ r ∧ τ r ≤ ordScale u r + 1 := by
  have h1 := h r
  simp only [levelScale, hr, ↓reduceIte] at h1
  exact h1

/-- The fields of the schedule of the levels. -/
private theorem removal_sched (u : ℝ) (τ : ℕ → ℝ) :
    (schedLevels u τ).time = τ ∧ (schedLevels u τ).cut = levelCut u := ⟨rfl, rfl⟩

/-- The cost of a level is `τ²/log(2 + τ)`. -/
private theorem removal_cost_eq (u : ℝ) (τ : ℕ → ℝ) (r : ℕ) :
    (schedLevels u τ).cost r = τ r ^ 2 / Real.log (2 + τ r) := by
  rw [LevelData.cost, (removal_sched u τ).1]

/-- The fields of the record of the stages. -/
private theorem removal_stage (w : WarmConst) (x : ℕ → LegPar) (CG θ Cb : ℝ) (𝒲 : ListRule)
    (cV CL : ℝ) (C4 : ℕ → ℝ) (m : ℕ) :
    (stageOf w x CG θ Cb 𝒲 cV CL C4).θ = θ ∧ (stageOf w x CG θ Cb 𝒲 cV CL C4).Cb = Cb ∧
      (stageOf w x CG θ Cb 𝒲 cV CL C4).k m = (x m).k ∧
      (stageOf w x CG θ Cb 𝒲 cV CL C4).Chl m = (x m).Ch ∧
      (stageOf w x CG θ Cb 𝒲 cV CL C4).Cl m = (x m).O.C ∧
      (stageOf w x CG θ Cb 𝒲 cV CL C4).CD m = (x m).CD :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The size `u` of the edge at the gap `d`, (2.13) [eq:fullscale]. -/
private theorem removal_edgeU {u M d : ℝ} (hg : u = M * d + Real.log M / (4 * Real.pi))
    (hd4 : d ≤ 4) : edgeU M (4 - d) = u := by
  rw [edgeU, abs_of_nonneg (by linarith), sub_sub_cancel]
  exact hg.symm

/-- The cap from the logarithm: `log(2 + X) ≤ B` and `B + 1 ≤ A` give `X ≤ e^A`. -/
private theorem removal_capOf {X B A : ℝ} (h : Real.log (2 + X) ≤ B) (h' : B + 1 ≤ A)
    (hX : 0 ≤ X) :
    X ≤ Real.exp A := by
  have h1 : 2 + X ≤ Real.exp B := by
    rwa [Real.log_le_iff_le_exp (by linarith)] at h
  have h2 : Real.exp B ≤ Real.exp A := Real.exp_le_exp.2 (by linarith)
  linarith

/-- The fields of the record with another `θ` and another `C_b`. -/
private theorem removal_fields (K : StageConst) (θ Cb : ℝ) :
    (ordCover_rec K θ Cb).θ = θ ∧ (ordCover_rec K θ Cb).Cb = Cb ∧
      (ordCover_rec K θ Cb).Cl = K.Cl ∧ (ordCover_rec K θ Cb).CD = K.CD :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The rate `b` after a change at a stage grows with `C_b` when `C_bθ` is fixed, after (42.4)
[eq:L38]. -/
private theorem removal_b_le (K : StageConst) {θ Cb u : ℝ} (τ : ℕ → ℝ) (hu : 1 ≤ u)
    (h1 : K.Cb ≤ Cb) (h2 : Cb * θ = K.Cb * K.θ) (m : ℕ) :
    K.b u τ m ≤ (ordCover_rec K θ Cb).b u τ m := by
  obtain ⟨e1, e2, -, -⟩ := removal_fields K θ Cb
  have hl : 0 ≤ Real.log u := Real.log_nonneg hu
  rcases m with _ | _ | m
  · simp only [StageConst.b, e2]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  · simp only [StageConst.b, e2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · simp only [StageConst.b, e1, e2]
    have e : Cb * (1 + θ * levelSlope u (m + 1) * τ (m + 1)) =
        Cb + Cb * θ * (levelSlope u (m + 1) * τ (m + 1)) := by ring
    have e' : K.Cb * (1 + K.θ * levelSlope u (m + 1) * τ (m + 1)) =
        K.Cb + K.Cb * K.θ * (levelSlope u (m + 1) * τ (m + 1)) := by ring
    rw [e, e', h2]
    linarith

/-- The logarithm of the entries at the end of a leg grows with `b`, (34.1) [eq:L15]. -/
private theorem removal_bl_le (K : StageConst) {θ Cb u : ℝ} (τ : ℕ → ℝ) (hu : 1 ≤ u)
    (h1 : K.Cb ≤ Cb) (h2 : Cb * θ = K.Cb * K.θ) {m : ℕ} (hCl : 0 ≤ K.Cl m) (t : ℝ) :
    K.bl u τ m t ≤ (ordCover_rec K θ Cb).bl u τ m t := by
  obtain ⟨-, -, e3, e4⟩ := removal_fields K θ Cb
  unfold StageConst.bl
  rw [e3, e4]
  have := removal_b_le K τ hu h1 h2 m
  have h5 := mul_le_mul_of_nonneg_left (add_le_add_left this 1) hCl
  linarith

/-- The cap at an ordinary level: `b_l + 1 ≤ θτ_m/10⁹` for large `u`, by `start_row` at the rate
`θ/(5·10⁶)`, §43.4 [sub:joint-4]. -/
private theorem removal_capRow (θ Cb Cl CD : ℝ) (hθ : 0 < θ) (hCb : 0 ≤ Cb) (hCl : 0 ≤ Cl)
    (hCD : 0 ≤ CD) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (u : ℝ) (τ : ℕ → ℝ) (K : StageConst) (m : ℕ),
      u₀ ≤ u → RoundedTimes u τ → K.θ = θ → K.Cb = Cb → 1 ≤ m → m ≤ numOrd → 0 ≤ K.Cl m →
      K.Cl m ≤ Cl → 0 ≤ K.CD m → K.CD m ≤ CD → K.bl u τ m (τ m) + 1 ≤ θ / 10 ^ 9 * τ m := by
  obtain ⟨u₀, hu₀, h⟩ := start_row (θ / (5 * 10 ^ 6)) (Cb * (5 * 10 ^ 6)) Cl CD 0 (by positivity)
    (by positivity) hCl hCD
  refine ⟨u₀, hu₀, fun u τ K m hu hτ hKθ hKCb hm1 hm hCl0 hCl1 hCD0 hCD1 => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := removal_fields K (θ / (5 * 10 ^ 6)) (Cb * (5 * 10 ^ 6))
  have hmL : m ≤ lastLevel := hm.trans (Nat.le_add_right _ _)
  have h1 := (h u τ (ordCover_rec K (θ / (5 * 10 ^ 6)) (Cb * (5 * 10 ^ 6))) m hu hτ e1 e2 hm1 hmL
    (by rw [e3]; exact hCl0) (by rw [e3]; exact hCl1) (by rw [e4]; exact hCD0)
    (by rw [e4]; exact hCD1)).1
  have h2 := removal_bl_le K (θ := θ / (5 * 10 ^ 6)) (Cb := Cb * (5 * 10 ^ 6)) τ (hu₀.trans hu)
    (by rw [hKCb]; linarith)
    (by rw [hKCb, hKθ]; ring) hCl0 (τ m)
  have h3 : retT (θ / (5 * 10 ^ 6)) u m / 200 = θ / 10 ^ 9 := by
    rw [retT, levelSlope]
    simp only [hm, ↓reduceIte]
    ring
  rw [h3] at h1
  linarith

/-! ### The state of the path at a level -/

section Path

variable {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {A₀ κ a ε N0 AF D : ℝ}
  {𝒞 : SiteFam}

/-- The operator of the leg that ends at the level `r`, §43.4 [sub:joint-4]. -/
private theorem removal_leg {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ lastLevel)
    (ω : GridSpace (Site l) n Ωs) :
    Q.op K H r ω = tileOp (Q.R 1 ω) (Q.out K H ω (r - 1)) := by
  rw [AsmPath.op, AsmPath.left, min_eq_right hr1]
  simp only [hr, ↓reduceIte]

/-- The width, the mass and the resolvent of a state of the path, §25.4 [sub:common-path-4]. -/
private theorem removal_st (j : ℕ) (A : Finset (TileIndex kt kt)) (ω : GridSpace (Site l) n Ωs) :
    (Q.stAt H 1 j A ω).β = 1 / H.u * Real.exp (-gridTime Q.g j) ∧
      (Q.stAt H 1 j A ω).m = 1 / (1 / H.u) ∧
      (Q.stAt H 1 j A ω).G = (fieldPencil (respHam' (tileOp (Q.R 1 ω) A)
        (nativeX Q.g (1 / H.u) Q.n₀ j ω)) (4 - H.d) (Q.stAt H 1 j A ω).β
          (Q.stAt H 1 j A ω).ν)⁻¹ :=
  ⟨rfl, rfl, rfl⟩

/-- The mass scale of a state of the path is `u`. -/
private theorem removal_m (j : ℕ) (A : Finset (TileIndex kt kt))
    (ω : GridSpace (Site l) n Ωs) : (Q.stAt H 1 j A ω).m = H.u := by
  rw [(removal_st j A ω).2.1, one_div_one_div]

/-- At a state of the domain the root is positive and `G` is its resolvent, so the state is a
positive solution, §25.5 [sub:common-path-5], and the Ward identity `‖RGSv‖² = vᵗSᵗ(Im G)Sv` holds
for every list `S` of columns, §4. -/
private theorem removal_src (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) {j : ℕ}
    {A : Finset (TileIndex kt kt)} {ω : GridSpace (Site l) n Ωs}
    (h : nodePt Q.g H.u Q.n₀ j ω ∈ rootDomain' (tileOp (Q.R 1 ω) A) (4 - H.d) (1 / H.u)) :
    SrcRoot (Q.stAt H 1 j A ω) ∧
      ∀ {kk : ℕ} (S : Matrix (Site l) (Fin kk) ℝ) (v : Fin kk → ℝ),
        Rq (Q.stAt H 1 j A ω) (colVec S v) = v ⬝ᵥ (srcGram (Q.stAt H 1 j A ω) S *ᵥ v) := by
  have hH := removal_sym hQ A ω
  have hZ : RealSym (respHam' (tileOp (Q.R 1 ω) A) (nativeX Q.g (1 / H.u) Q.n₀ j ω)) := by
    refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal _)), fun x z => ?_⟩
    rw [respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
    by_cases hxz : x = z
    · subst hxz
      simp
    · simp [diagonal_apply_ne _ hxz]
  obtain ⟨q, hq⟩ := h.choose_spec
  have hν : (Q.stAt H 1 j A ω).ν = h.choose := by
    unfold AsmPath.stAt nodeSt stateData' rootField'
    exact dite_eq_left_of_eq_true (eq_true h)
  have hroot : IsPositiveRoot (respHam' (tileOp (Q.R 1 ω) A) (nativeX Q.g (1 / H.u) Q.n₀ j ω))
      (4 - H.d) (Q.stAt H 1 j A ω).β (Q.stAt H 1 j A ω).ν := by
    rw [hν]
    exact hq.1
  have hβ : 0 < (Q.stAt H 1 j A ω).β := by
    rw [(removal_st j A ω).1]
    positivity
  have hm : 0 < (Q.stAt H 1 j A ω).m := by
    rw [removal_m]
    exact hu
  have hres := (removal_st (Q := Q) (H := H) j A ω).2.2
  obtain ⟨hL, hC⟩ := Anderson2D.Stage.conjPassiveCol_lap (Q.stAt H 1 j A ω)
    ⟨hβ, hm, _, _, hZ, hroot, hres⟩
  refine ⟨⟨hm, hβ, fun x => hroot.2.2 x, fun x => ?_, hL, ?_⟩, fun S v =>
    Anderson2D.RLists.rq_colVec_src hZ.1 _ hβ hroot hres S v⟩
  · rw [hres]
    exact hroot.2.1 x
  · rw [hC, Complex.ofReal_one, mul_one]

/-- What the left limit at the level `r` gives at the node of the level: the root, and the
cap, §43.4 [sub:joint-4]. -/
private theorem removal_left {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ lastLevel)
    {ω : GridSpace (Site l) n Ωs}
    (h : Q.LeftState K H r ω) :
    nodePt Q.g H.u Q.n₀ (Q.nd (r + 1)) ω ∈
        rootDomain' (tileOp (Q.R 1 ω) (Q.out K H ω (r - 1))) (4 - H.d) (1 / H.u) ∧
      (∀ x z, Real.log (2 + (‖(Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω).G x z‖ +
        1 / (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω).y x)) ≤
          K.bl H.u Q.τ r (Q.t H (r + 1))) := by
  unfold AsmPath.LeftState at h
  rw [removal_leg hr1 hr] at h
  exact ⟨h.root, h.cap⟩

omit [NeZero l] [NeZero kt] in
/-- The native potential at a node is known in the past of the node, §25.5 [sub:common-path-5]. -/
private theorem removal_native (g : GridNodes n) (γ : ℝ) {n₀ k : ℕ} (hk : n₀ ≤ k) :
    Measurable[gridPast k] (nativeX g γ n₀ k : GridSpace (Site l) n Ωs → Site l → ℝ) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  exact ((measurable_pi_apply x).comp
      (Stage.stp_gridX_measurable (Ωs := Ωs) (l := l) g γ (le_refl k))).sub
    ((measurable_pi_apply x).comp (Stage.stp_gridX_measurable (Ωs := Ωs) (l := l) g γ hk))

/-- (43.1) [eq:L43] through the left limit gives the retained span of a protected list, §25.4
[sub:common-path-4]: the frame of the list has at least `c_Vk/log(2 + k)` columns, and the Gram form
is `‖RGSv‖²`. -/
private theorem removal_span (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ lastLevel) {ω : GridSpace (Site l) n Ωs} (hlist : Q.LeftLists K H r ω)
    (hward : ∀ {kk : ℕ} (S : Matrix (Site l) (Fin kk) ℝ) (v : Fin kk → ℝ),
      Rq (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω) (colVec S v) =
        v ⬝ᵥ (srcGram (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω) S *ᵥ v))
    {k : ℕ} (hk : 1 ≤ k) {S₀ : Matrix (Site l) (Fin k) ℝ} (hs : Q.Prot K H r ω ⟨k, S₀⟩) {B : ℝ}
    (hB : K.CL * (r + 3 / 2) * (1 + Real.log H.u + √(Q.τ r) + Q.τ r / √H.u + Q.τ r * k / H.u) ≤
      B) :
    SpanOK (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω) S₀ K.cV (Real.exp (-B))
      (K.C4 (r + 1) / 2) := by
  have h1 := hlist
  unfold AsmPath.LeftLists AsmPath.ListAt at h1
  have ht : physTime Q.g H.h (Q.nd (r + 1)) = Q.τ r := hQ.times.2.2.2 r hr1 hr
  simp only [ht] at h1
  rw [removal_leg hr1 hr] at h1
  refine ⟨Q.dm k, Q.V ⟨k, S₀⟩ ω, (hQ.frames.2.2 k hk).2, hQ.frames.2.1 ω _ hs.1, fun v => ?_⟩
  obtain ⟨h2, h3⟩ := h1 ⟨k, S₀⟩ hs v
  refine ⟨?_, h3⟩
  rw [hward]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hB))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans h2

end Path

/-! ### The candidates of one part -/

/-- The variance of the increment from a time `s ∈ [θτ, θτ + 1]` is at least `e^{−2}` times that
from `θτ`, §25.5 [sub:common-path-5]. -/
private theorem removal_ratio {θ τ s h u : ℝ} (hh : 0 < h) (hu : 0 < u) (hs : s ≤ θ * τ + 1)
    (hτ : θ * τ + 2 ≤ τ) : ∃ ϱ : ℝ, Real.exp (-1) ≤ ϱ ∧
      √(h ^ 2 * (Real.exp (-s) - Real.exp (-τ)) / u) =
        ϱ * √(h ^ 2 * (Real.exp (-(θ * τ)) - Real.exp (-τ)) / u) := by
  obtain ⟨A, hA⟩ : ∃ A, A = Real.exp (-(θ * τ)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Real.exp (-τ) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-1) := ⟨_, rfl⟩
  have hA0 : 0 < A := hA ▸ Real.exp_pos _
  have hB0 : 0 < B := hB ▸ Real.exp_pos _
  have he0 : 0 < e := he ▸ Real.exp_pos _
  have he1 : e ≤ 1 / 2 := by
    rw [he]
    linarith [Real.exp_neg_one_lt_d9]
  have hee : Real.exp (-2) = e ^ 2 := by rw [he, ← Real.exp_natCast_mul]; norm_num
  have hBA : B ≤ e ^ 2 * A := by
    rw [← hee, hA, hB, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hAs : e * A ≤ Real.exp (-s) := by
    rw [he, hA, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have he2 : e ^ 2 ≤ 1 / 4 := by nlinarith
  have hAB : 0 < A - B := by linarith [mul_le_mul_of_nonneg_right he2 hA0.le]
  have hkey : e ^ 2 * (A - B) ≤ Real.exp (-s) - B := by
    have h1 : B * (1 - e ^ 2) ≤ e ^ 2 * A :=
      (mul_le_of_le_one_right hB0.le (by nlinarith)).trans hBA
    nlinarith
  rw [← hA, ← hB]
  refine ⟨√((Real.exp (-s) - B) / (A - B)), ?_, ?_⟩
  · rw [← he]
    refine Real.le_sqrt_of_sq_le ?_
    rwa [le_div_iff₀ hAB]
  · rw [← Real.sqrt_mul (div_nonneg (by nlinarith [mul_pos (pow_pos he0 2) hAB]) hAB.le)]
    congr 1
    field_simp

/-- The union over the cover of §25.5 [sub:common-path-5] at a level: the time `τ` of the level, the
time `t'` of the lists and the time `s` of the start of the increment differ by at most one unit
each. The cell coordinates `a` for which some vector of the cover satisfies (25.8) [eq:G102] with
the potential `q − √v a` on `D` have Gaussian measure at most the size of the cover times
`exp(−(θτ/8)c₂k/log(2 + k))`. -/
private theorem removal_set {k : ℕ} {ι : Type} [Fintype ι]
    {θ τ t' s h u Cf cρ c₂ Hs : ℝ} (hθ : 0 < θ ∧ θ ≤ 1 / 1000)
    (hh : 0 < h ∧ h ≤ 1 / 3) (hu : 1 ≤ u) (hτ : 1 ≤ τ) (ht' : τ ≤ t') (hs : s ≤ θ * τ + 1)
    (ht1 : 100 * (1 + Real.log u) ≤ θ * τ)
    (ht2 : 1000 + 8 * Real.log (2 + Cf + t') ≤ θ / 100000 * τ) (hCf : 1 ≤ Cf)
    (hk : 1 ≤ k ∧ (k : ℝ) ≤ t') {d : RespData l} (hd : Anderson2D.Stage.SrcRoot d)
    (hcap : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (θ / 10 ^ 9 * τ)) {cell : Site l → ℕ}
    {net : Finset (Site l)} {𝒬 : Site l → Finset (Finset (Site l))}
    (hfam : ChartFam Cf cρ h t' cell net 𝒬) {D : Finset (Site l)} {cellS : Site l → Option ι}
    (hc : ∀ i, ∃ x, cellS x = some i)
    (hc1 : ∀ x y, cellS x ≠ none → (cellS y = cellS x ↔ cell y = cell x))
    (hc2 : ∀ x, (∀ y, cell y = cell x → y ∈ D) → cellS x ≠ none) (hc3 : ∀ x ∉ D, cellS x = none)
    {near : Site l → Prop}
    (hlist : ∀ c ∈ net, ∀ L : Fin k → Finset (Site l), IsList h u 1 1 𝒬 c L → (∀ i, L i ⊆ D) →
      SpanOK d (listMat L) c₂ (Real.exp (-(θ * τ / 50000))) Hs) (q : Site l → ℝ)
    (𝒩 : Finset (Site l → ℂ)) :
    stdGauss ι {a | ∃ ξ₀ ∈ 𝒩, ∃ c ∈ net, near c ∧
        ∃ L : Fin k → Finset (Site l), IsList h u 1 1 𝒬 c L ∧ (∀ i, L i ⊆ D) ∧
          h ^ 2 * ∑ x ∈ Finset.univ.biUnion L,
              ‖(d.G *ᵥ ξ₀) x - cellMean (fun y => some (cell y)) (d.G *ᵥ ξ₀) x‖ ^ 2 ≤
            Real.exp (-(θ * τ / 100)) ∧
          (∀ i, h ^ 2 * (Nat.card {x // x ∈ L i ∧
              ‖cellMean (fun y => some (cell y)) (d.G *ᵥ ξ₀) x‖ < Real.exp (-(θ * τ / 50000))} : ℝ)
            ≤ Real.exp (-(θ * τ / 3))) ∧
          Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ fun x => ξ₀ x + if x ∈ D then
            ((q x - Real.sqrt (h ^ 2 * (Real.exp (-s) - Real.exp (-τ)) / u) *
              cellField cellS a x : ℝ) : ℂ) * (d.G *ᵥ ξ₀) x else 0)) ≤
              Real.exp (-(3 * θ * τ / 4))} ≤
      ENNReal.ofReal (𝒩.card * Real.exp (-(θ * τ / 8 * (c₂ * (k / Real.log (2 + k)))))) := by
  classical
  have hh0 : 0 < h := hh.1
  have hτ0 : 0 < τ := by linarith
  have ht0 : 0 < t' := by linarith
  have hθτ0 : 0 < θ * τ := mul_pos hθ.1 hτ0
  have hbig : 1000 ≤ θ * τ := by
    have h1 : 0 ≤ Real.log (2 + Cf + t') := Real.log_nonneg (by linarith)
    have h2 : 1000 ≤ θ / 100000 * τ := by linarith
    have h3 : θ / 100000 * τ ≤ θ * τ := by
      have : θ / 100000 * τ = θ * τ / 100000 := by ring
      rw [this]
      exact div_le_self hθτ0.le (by norm_num)
    linarith
  have hτ2 : θ * τ + 2 ≤ τ := by
    have h1 : θ * τ ≤ 1 / 1000 * τ := mul_le_mul_of_nonneg_right hθ.2 hτ0.le
    linarith
  obtain ⟨ϱ, hϱ, hϱe⟩ := removal_ratio (h := h) (u := u) hh.1 (by linarith) hs hτ2
  have hϱ0 : 0 < ϱ := (Real.exp_pos _).trans_le hϱ
  -- the exponents at the time of the lists
  obtain ⟨θ', hθ'⟩ : ∃ θ', θ' = θ * τ / t' := ⟨_, rfl⟩
  have hθ'0 : 0 < θ' := hθ' ▸ div_pos hθτ0 ht0
  have hθt : θ' * t' = θ * τ := by rw [hθ']; field_simp
  obtain ⟨η, hη⟩ : ∃ η, η = θ' / 100000 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact div_pos hθ'0 (by norm_num)
  have hηt : η * t' = θ * τ / 100000 := by rw [hη, ← hθt]; ring
  have h2η : 2 * η * t' = θ * τ / 50000 := by rw [mul_assoc, hηt]; ring
  -- the exponent of the lower bound at the time of the level
  obtain ⟨η₁, hη₁⟩ : ∃ η₁, η₁ = θ / 100000 + 1 / (6 * τ) := ⟨_, rfl⟩
  have hη₁0 : 0 < η₁ := by
    rw [hη₁]
    have := div_pos hθ.1 (show (0 : ℝ) < 100000 by norm_num)
    positivity
  have hη₁t : 6 * η₁ * τ = 6 * η * t' + 1 := by
    have h1 : 6 * η * t' = 6 * (θ * τ / 100000) := by rw [mul_assoc, hηt]
    rw [h1, hη₁]
    field_simp
  have hη₁θ : 2000 * η₁ ≤ θ := by
    have h1 : 1 / (6 * τ) ≤ θ / 6000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [hη₁]
    linarith
  -- one member of the cover
  have hone : ∀ ξ₀ : Site l → ℂ, stdGauss ι {a | ∃ c ∈ net, near c ∧
        ∃ L : Fin k → Finset (Site l), IsList h u 1 1 𝒬 c L ∧ (∀ i, L i ⊆ D) ∧
          h ^ 2 * ∑ x ∈ Finset.univ.biUnion L,
              ‖(d.G *ᵥ ξ₀) x - cellMean (fun y => some (cell y)) (d.G *ᵥ ξ₀) x‖ ^ 2 ≤
            Real.exp (-(θ * τ / 100)) ∧
          (∀ i, h ^ 2 * (Nat.card {x // x ∈ L i ∧
              ‖cellMean (fun y => some (cell y)) (d.G *ᵥ ξ₀) x‖ < Real.exp (-(θ * τ / 50000))} : ℝ)
            ≤ Real.exp (-(θ * τ / 3))) ∧
          Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ fun x => ξ₀ x + if x ∈ D then
            ((q x - Real.sqrt (h ^ 2 * (Real.exp (-s) - Real.exp (-τ)) / u) *
              cellField cellS a x : ℝ) : ℂ) * (d.G *ᵥ ξ₀) x else 0)) ≤
              Real.exp (-(3 * θ * τ / 4))} ≤
      ENNReal.ofReal (Real.exp (-(θ * τ / 8 * (c₂ * (k / Real.log (2 + k)))))) := by
    intro ξ₀
    by_cases hgood : ∃ c ∈ net, near c ∧
        ∃ L : Fin k → Finset (Site l), IsList h u 1 1 𝒬 c L ∧ (∀ i, L i ⊆ D) ∧
          h ^ 2 * ∑ x ∈ Finset.univ.biUnion L,
              ‖(d.G *ᵥ ξ₀) x - cellMean (fun y => some (cell y)) (d.G *ᵥ ξ₀) x‖ ^ 2 ≤
            Real.exp (-(θ * τ / 100)) ∧
          ∀ i, h ^ 2 * (Nat.card {x // x ∈ L i ∧
              ‖cellMean (fun y => some (cell y)) (d.G *ᵥ ξ₀) x‖ < Real.exp (-(θ * τ / 50000))} : ℝ)
            ≤ Real.exp (-(θ * τ / 3))
    · obtain ⟨c, hcn, -, L, hL, hLD, h1, h2⟩ := hgood
      have hin : ∀ i, ∀ x ∈ L i, cellS x ≠ none := fun i x hx =>
        hc2 x fun y hy => hLD i ((hfam.mass c (L i) (hL.1 i)).2 x hx y hy.symm)
      have hmean : ∀ i, ∀ x ∈ L i, cellMean cellS (d.G *ᵥ ξ₀) x =
          cellMean (fun y => some (cell y)) (d.G *ᵥ ξ₀) x := fun i x hx =>
        removal_mean (fun y => by rw [hc1 x y (hin i x hx), Option.some_inj]) _
      have hsp := hlist c hcn L hL hLD
      rw [← h2η] at hsp
      have hcap' : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (η / 100 * t') := fun x z => by
        refine (hcap x z).trans (Real.exp_le_exp.2 ?_)
        have e1 : η / 100 * t' = θ * τ / 10000000 := by
          rw [div_mul_eq_mul_div, hηt]; ring
        have e2 : θ / 10 ^ 9 * τ = θ * τ / 1000000000 := by ring
        rw [e1, e2]
        linarith
      obtain ⟨V, hV1, hV2⟩ := singular_space (θ := θ') (η := η) (α := η / 100) (C := Cf)
        (c₂ := c₂) (w := d.G *ᵥ ξ₀) ⟨hη0, by rw [hη]; linarith⟩
        ⟨by positivity, by linarith⟩
        (by rw [hηt]; linarith) hh.1 hCf (by linarith) hd hcap' hc hk (L := L)
        (fun i x hx => ⟨hin i x hx, fun y hxy =>
          (hfam.mass c (L i) (hL.1 i)).2 x hx y ((hc1 x y (hin i x hx)).1 hxy.symm).symm⟩)
        hL.2.1 (fun i => ⟨(hfam.mass c (L i) (hL.1 i)).1, removal_list hh.1 hh.2 hL i⟩) hsp
        (by
          rw [hθt]
          refine le_trans (le_of_eq ?_) h1
          refine congrArg _ (Finset.sum_congr rfl fun x hx => ?_)
          obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hx
          rw [hmean i x hi])
        (fun i => by
          rw [hθt]
          refine le_trans (le_of_eq ?_) (h2 i)
          rw [h2η]
          refine congrArg (fun n : ℕ => h ^ 2 * (n : ℝ))
            (Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_))
          exact and_congr_right fun hx => by rw [hmean i x hx])
      -- the affine map on the coordinates
      obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sqrt (h ^ 2 * (Real.exp (-(θ * τ)) - Real.exp (-τ)) / u) :=
        ⟨_, rfl⟩
      obtain ⟨v₁, hv₁⟩ : ∃ v₁ : Site l → ℂ, ∀ x, v₁ x =
          ξ₀ x + if x ∈ D then (q x : ℂ) * (d.G *ᵥ ξ₀) x else 0 := ⟨_, fun _ => rfl⟩
      have hV3 : ∀ a ∈ V, Real.exp (-(6 * η₁ * τ)) / h * ‖a‖ ≤
          Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ fun x =>
            (((-ϱ : ℝ) : ℂ) • (d.G *ᵥ ξ₀)) x * ((cellField cellS (fun i => a i) x : ℝ) : ℂ))) :=
          fun a ha => by
        have e : (fun x => (((-ϱ : ℝ) : ℂ) • (d.G *ᵥ ξ₀)) x *
            ((cellField cellS (fun i => a i) x : ℝ) : ℂ)) =
            ((-ϱ : ℝ) : ℂ) • fun x => (d.G *ᵥ ξ₀) x * ((cellField cellS (fun i => a i) x : ℝ) : ℂ)
            := by
          funext x
          rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
        have e2 : ∀ v : Site l → ℂ, Real.sqrt (l2sq (((-ϱ : ℝ) : ℂ) • v)) =
            ϱ * Real.sqrt (l2sq v) := fun v => by
          have e3 : l2sq (((-ϱ : ℝ) : ℂ) • v) = ϱ ^ 2 * l2sq v := by
            unfold l2sq
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
              neg_sq]
          rw [e3, Real.sqrt_mul (sq_nonneg ϱ), Real.sqrt_sq hϱ0.le]
        rw [e, mulVec_smul, e2]
        refine le_trans (le_of_eq ?_) (mul_le_mul hϱ (hV2 a ha) (by positivity) hϱ0.le)
        rw [hη₁t, neg_add, Real.exp_add]
        ring
      have h3 := candidate_small (v₀ := (Rmat d * d.G) *ᵥ v₁) ⟨hθ.1, by linarith [hθ.2]⟩
        ⟨hη₁0, hη₁θ⟩ hh.1 hu ht1 hc hV3
      refine (measure_mono ?_).trans (h3.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (neg_le_neg (mul_le_mul_of_nonneg_left hV1 (by positivity))))))
      rintro a ⟨-, -, -, -, -, -, -, -, h4⟩
      refine le_trans (le_of_eq ?_) h4
      rw [hϱe, ← hσ, ← mulVec_add]
      refine congrArg (fun f => Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ f))) (funext fun x => ?_)
      rw [Pi.add_apply, hv₁, Pi.smul_apply, smul_eq_mul]
      by_cases hx : x ∈ D
      · rw [ite_eq_left hx, ite_eq_left hx]
        push_cast
        ring
      · have h5 : cellField cellS a x = 0 := by
          unfold cellField
          rw [hc3 x hx]
        rw [ite_eq_right hx, ite_eq_right hx, h5]
        simp
    · refine (measure_mono_null (fun a ha => hgood ?_) measure_empty).le.trans zero_le
      obtain ⟨c, hcn, hnear, L, hL, hLD, h1, h2, -⟩ := ha
      exact ⟨c, hcn, hnear, L, hL, hLD, h1, h2⟩
  calc _ ≤ ∑ ξ₀ ∈ 𝒩, _ := by
        refine le_trans (measure_mono fun a ha => ?_) (measure_biUnion_finset_le 𝒩 _)
        obtain ⟨ξ₀, hξ₀, h1⟩ := ha
        exact Set.mem_iUnion₂.2 ⟨ξ₀, hξ₀, h1⟩
    _ ≤ ∑ ξ₀ ∈ 𝒩, ENNReal.ofReal (Real.exp (-(θ * τ / 8 * (c₂ * (k / Real.log (2 + k)))))) :=
        Finset.sum_le_sum fun ξ₀ _ => hone ξ₀
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

/-! ### The sizes of a level -/

/-- The gain of the small ball at a level: a list of length `k ∈ [c_lτ/2, τ + 1]` gives at least
`θc_lc_V/32` times the cost `τ²/log(2 + τ)`, §43.4 [sub:joint-4]. -/
private theorem removal_gain {θ cl cV τ : ℝ} {k : ℕ} (hθ : 0 < θ) (hcl : 0 < cl) (hcV : 0 < cV)
    (hτ : 1 ≤ τ) (h1 : cl * τ / 2 ≤ k) (h2 : (k : ℝ) ≤ τ + 1) :
    θ * cl * cV / 32 * (τ ^ 2 / Real.log (2 + τ)) ≤
      θ * τ / 8 * (cV * ((k : ℝ) / Real.log (2 + (k : ℝ)))) := by
  have hτ0 : 0 < τ := by linarith
  have h5 : 0 < cl * τ / 2 := by positivity
  have hb0 : 0 < Real.log (2 + τ) := Real.log_pos (by linarith)
  have hb1 : 0 < Real.log (2 + (k : ℝ)) := Real.log_pos (by linarith)
  have hb2 : Real.log (2 + (k : ℝ)) ≤ 2 * Real.log (2 + τ) := by
    have h3 : Real.log (2 + (k : ℝ)) ≤ Real.log ((2 + τ) ^ 2) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at h3
  have h3 : cl * τ / 2 / (2 * Real.log (2 + τ)) ≤ (k : ℝ) / Real.log (2 + (k : ℝ)) :=
    div_le_div₀ (by linarith) h1 hb1 hb2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h3 hcV.le) (by positivity))
  field_simp
  ring

/-- The loss of the Gram matrices at a level against a small multiple of the time, (43.1)
[eq:L43]. -/
private theorem removal_loss {B C c L τ u k : ℝ} (hc : 0 ≤ c) (hC : C = B * c / 8)
    (hτ : 0 < τ) (hu : 0 < u) (p1 : B * L ≤ τ) (h1 : B ^ 2 ≤ τ) (h2 : B ^ 2 ≤ u)
    (h3 : B * k ≤ 2 * u) : C * (L + √τ + τ / √u + τ * k / u) ≤ c * τ := by
  have hst : 0 ≤ √τ := Real.sqrt_nonneg τ
  have hsu : 0 < √u := Real.sqrt_pos.2 hu
  have p2 : B * √τ ≤ τ := by
    calc B * √τ ≤ √τ * √τ := mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le h1) hst
      _ = τ := Real.mul_self_sqrt hτ.le
  have p3 : B * (τ / √u) ≤ τ := by
    rw [← mul_div_assoc, div_le_iff₀ hsu, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h2) hτ.le
  have p4 : B * (τ * k / u) ≤ 2 * τ := by
    rw [← mul_div_assoc, div_le_iff₀ hu]
    have := mul_le_mul_of_nonneg_left h3 hτ.le
    linarith
  have p5 : B * (L + √τ + τ / √u + τ * k / u) ≤ 8 * τ := by
    rw [mul_add, mul_add, mul_add]
    linarith
  rw [hC]
  calc B * c / 8 * (L + √τ + τ / √u + τ * k / u)
      = c / 8 * (B * (L + √τ + τ / √u + τ * k / u)) := by ring
    _ ≤ c / 8 * (8 * τ) := mul_le_mul_of_nonneg_left p5 (by positivity)
    _ = c * τ := by ring

/-- The sizes of an ordinary level for large `u`, at a scale `T ∈ [u^{0.00013}, u^{1 − 4·10^{−6}}]`
and a time `τ ∈ [T, T + 1]`, §43.4 [sub:joint-4]: the density of the small ball, the entropy of the
lists, their length, the loss of the Gram matrices, the gain of the small ball against the cover,
and the radius of the protection. -/
private theorem removal_sizes {θ cl cV Cf : ℝ} (C : ℝ) (hθ : 0 < θ) (hcl : 0 < cl ∧ cl ≤ 1)
    (hcV : 0 < cV) (hCf : 1 ≤ Cf) (hC : 0 ≤ C) : ∃ U : ℝ, 36 ≤ U ∧ ∀ u T τ : ℝ, U ≤ u →
      u ^ (13 / 100000 : ℝ) ≤ T → T ≤ u ^ (1 - 4 / 1000000 : ℝ) → T ≤ τ → τ ≤ T + 1 →
      1 ≤ τ ∧ 100 * (1 + Real.log u) ≤ θ * τ ∧
      1000 + 8 * Real.log (2 + Cf + (T + 1)) ≤ θ / 100000 * τ ∧
      (1 ≤ ⌊cl * (T + 1)⌋₊ ∧ (⌊cl * (T + 1)⌋₊ : ℝ) ≤ T + 1) ∧
      C * (1 + Real.log u + √τ + τ / √u + τ * (⌊cl * (T + 1)⌋₊ : ℝ) / u) ≤ θ * τ / 50000 ∧
      θ * cl * cV / 32 * (τ ^ 2 / Real.log (2 + τ)) ≤
        θ * τ / 8 * (cV * ((⌊cl * (T + 1)⌋₊ : ℝ) / Real.log (2 + (⌊cl * (T + 1)⌋₊ : ℝ)))) ∧
      4 * τ ≤ u ^ (2 : ℝ) := by
  obtain ⟨c, hc⟩ : ∃ c, c = θ / 50000 := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ by positivity
  obtain ⟨B, hB⟩ : ∃ B, B = 8 * C / c := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ by positivity
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + 2 / cl + 100 / θ + (1008 + 8 * (4 + Cf)) / (θ / 100000) + B + B ^ 2
    := ⟨_, rfl⟩
  have k1 : 0 < 2 / cl := div_pos two_pos hcl.1
  have k2 : 0 < 100 / θ := by positivity
  have k3 : 0 < (1008 + 8 * (4 + Cf)) / (θ / 100000) := by positivity
  have k4 : 0 ≤ B ^ 2 := sq_nonneg B
  obtain ⟨u₁, -, H₁⟩ := removal_large A (13 / 100000) (by norm_num)
  obtain ⟨u₂, -, H₂⟩ := removal_large A (4 / 1000000) (by norm_num)
  refine ⟨max (max u₁ u₂) (max 36 (B ^ 2)), (le_max_left _ _).trans (le_max_right _ _),
    fun u T τ hu hT hT' h1 h2 => ?_⟩
  have hu36 : 36 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have huB : B ^ 2 ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have g1 := (H₁ u ((le_max_left _ _).trans ((le_max_left _ _).trans hu))).trans hT
  have g2 := H₂ u ((le_max_right _ _).trans ((le_max_left _ _).trans hu))
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + Real.log u := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by linarith [Real.log_nonneg hu1]
  rw [← hL] at g1 g2 ⊢
  have habs : ∀ a b : ℝ, 0 < b → a / b ≤ A → a * L ≤ b * T := fun a b hb hab => by
    have h3 : a / b * L ≤ T := (mul_le_mul_of_nonneg_right hab (by linarith)).trans g1
    rw [div_mul_eq_mul_div, div_le_iff₀ hb] at h3
    linarith
  have hA1 : A ≤ T := by
    have : A * 1 ≤ A * L := mul_le_mul_of_nonneg_left hL1 (by rw [hA]; linarith)
    linarith
  have hT1 : 1 ≤ T := by
    refine le_trans ?_ hA1
    rw [hA]; linarith
  have hT0 : 0 < T := by linarith
  have hτ1 : 1 ≤ τ := by linarith
  have hτ0 : 0 < τ := by linarith
  have q1 : 100 * L ≤ θ * τ :=
    (habs _ _ hθ (by rw [hA]; linarith)).trans (mul_le_mul_of_nonneg_left h1 hθ.le)
  have q2 : (1008 + 8 * (4 + Cf)) * L ≤ θ / 100000 * τ :=
    (habs _ _ (by positivity) (by rw [hA]; linarith)).trans
      (mul_le_mul_of_nonneg_left h1 (by positivity))
  have q3 : 2 * L ≤ cl * T := habs _ _ hcl.1 (by rw [hA]; linarith)
  have hTu : T * u ^ (4 / 1000000 : ℝ) ≤ u := by
    refine (mul_le_mul_of_nonneg_right hT' (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hu0]
    norm_num
  have hTu1 : T ≤ u := by
    refine le_trans ?_ hTu
    exact le_mul_of_one_le_right hT0.le (Real.one_le_rpow hu1 (by norm_num))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊cl * (T + 1)⌋₊ := ⟨_, rfl⟩
  rw [← hk]
  have hk1 : (k : ℝ) ≤ T + 1 := by
    rw [hk]
    exact (Nat.floor_le (mul_nonneg hcl.1.le (by linarith))).trans
      (mul_le_of_le_one_left (by linarith) hcl.2)
  have hk2 : cl * (T + 1) / 2 ≤ k := by
    have h3 := Nat.lt_floor_add_one (cl * (T + 1))
    rw [← hk] at h3
    nlinarith [hcl.1]
  refine ⟨hτ1, q1, ?_, ⟨hk ▸ Nat.le_floor (by push_cast; nlinarith [hcl.1]), hk1⟩, ?_, ?_, ?_⟩
  · have h3 : Real.log (2 + Cf + (T + 1)) ≤ (4 + Cf) + Real.log u := by
      have h4 : 2 + Cf + (T + 1) ≤ (4 + Cf) * u := by nlinarith
      refine (Real.log_le_log (by linarith) h4).trans ?_
      rw [Real.log_mul (by positivity) hu0.ne']
      linarith [Real.log_le_self (by linarith : (0 : ℝ) ≤ 4 + Cf)]
    have h5 : (1008 + 8 * (4 + Cf)) * 1 ≤ (1008 + 8 * (4 + Cf)) * L :=
      mul_le_mul_of_nonneg_left hL1 (by linarith)
    nlinarith
  · -- the loss of the Gram matrices
    have hBA : B ≤ A := by rw [hA]; linarith
    have hAL : A * 1 ≤ A * L := mul_le_mul_of_nonneg_left hL1 (by linarith)
    have e : θ * τ / 50000 = c * τ := by rw [hc]; ring
    rw [e]
    refine removal_loss hc0.le (by rw [hB]; field_simp) hτ0 hu0 ?_ ?_ huB ?_
    · have h3 := mul_le_mul_of_nonneg_right hBA (by linarith : 0 ≤ L)
      linarith
    · have h3 : B ^ 2 ≤ A := by rw [hA]; linarith
      linarith
    · calc B * k ≤ B * (2 * T) := mul_le_mul_of_nonneg_left (by linarith) hB0
        _ = 2 * (T * B) := by ring
        _ ≤ 2 * (T * u ^ (4 / 1000000 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hT0.le) two_pos.le
        _ ≤ 2 * u := by linarith
  · have h3 : cl * τ ≤ cl * (T + 1) := mul_le_mul_of_nonneg_left h2 hcl.1.le
    exact removal_gain hθ hcl.1 hcV hτ1 (by linarith) (by linarith)
  · have e : u ^ (2 : ℝ) = u * u := by rw [Real.rpow_two, sq]
    rw [e]
    nlinarith

/-! ### The joint failure on one path -/

/-- The regions of the freezing of different parts of one graph at the level `r` are far from each
other, §25.4 [sub:common-path-4]. -/
private theorem removal_far {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}
    {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hh : 0 ≤ H.h) {r : ℕ}
    (hτ : 1 ≤ Q.τ r) {B : TileIndex kt kt → ℝ} {A S S' : Finset (TileIndex kt kt)}
    (hS : S ∈ partsIn (actGraph (schedLevels H.u Q.τ) Q.ds B r) A)
    (hS' : S' ∈ partsIn (actGraph (schedLevels H.u Q.τ) Q.ds B r) A) (hne : S ≠ S') {x s : Site l}
    (hx : x ∈ freezeReg H.h (Q.τ r) (tileReg Q.Fa S')) (hs : s ∈ tileReg Q.Fa S) :
    Real.exp (4 * Q.τ r) + 4 * Q.τ r < H.h * torusDist x s := by
  obtain ⟨t, ht⟩ : ∃ t, t = Q.τ r := ⟨_, rfl⟩
  rw [← ht] at hτ hx ⊢
  have hexp10 : Real.exp (4 * t) + 8 * t ≤ Real.exp (10 * t) := by
    have h1 : Real.exp (4 * t) * (1 + 6 * t) ≤ Real.exp (10 * t) := by
      have h2 : Real.exp (10 * t) = Real.exp (4 * t) * Real.exp (6 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (6 * t)])
        (Real.exp_pos _).le
    have h3 : 2 ≤ Real.exp (4 * t) := by linarith [Real.add_one_le_exp (4 * t)]
    nlinarith
  obtain ⟨z, hz, hxz⟩ := removal_mem.1 hx
  obtain ⟨b, hb, hsb⟩ := Finset.mem_biUnion.1 hs
  obtain ⟨b', hb', hzb⟩ := Finset.mem_biUnion.1 hz
  have h1 := removal_apart hS hb (partsIn_subset hS' hb')
    (fun h => hne ((removal_part_eq hS h).symm.trans (removal_part_eq hS' hb')))
  rw [(removal_sched _ _).1, ← ht] at h1
  have h2 := (hQ.tiles.2.2.2.2 b b' s hsb z hzb).1
  have h3 := removal_tri hh s x z
  rw [removal_comm s x] at h3
  linarith

/-- The native event of a level is measurable, §43.4 [sub:joint-4]. -/
private theorem removal_nat {Q : AsmPath l kt n Ωs} {H : HostPar} {𝒟 : OrdData} {θ Cc : ℝ}
    {ka r : ℕ} (hCc : 0 < Cc) (hu : 0 < H.u) (hM : 0 < H.M) (h1 : Q.n₀ ≤ Q.nd (r + 1))
    (h2 : Q.n₀ ≤ ka) : MeasurableSet {ω | Q.NatAt H 𝒟 θ Cc ka r ω} := by
  have hX₁ : Measurable (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) :
      GridSpace (Site l) n Ωs → Site l → ℝ) :=
    (removal_native Q.g (1 / H.u) h1).mono (gridPast_le _) le_rfl
  have hXa : Measurable (nativeX Q.g (1 / H.u) Q.n₀ ka : GridSpace (Site l) n Ωs → Site l → ℝ) :=
    (removal_native Q.g (1 / H.u) h2).mono (gridPast_le _) le_rfl
  unfold AsmPath.NatAt
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter (hX₁ (chartsGood_closed hCc hu hM _).measurableSet)
    (MeasurableSet.iInter fun x => measurableSet_le ?_ measurable_const)
  refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun y _ => ?_)
  split_ifs
  · exact ((measurable_pi_apply y).comp hX₁).sub ((measurable_pi_apply y).comp hXa)
  · exact measurable_const

/-- (43.2) [eq:L45] on one path from the cover (25.8) [eq:G102] and the sizes of the levels: on a
section of the increment of the leg the parts have disjoint coordinates, and each fails with
probability at most the size of its cover times the small ball of one candidate, §25.5
[sub:common-path-5]. -/
private theorem removal_joint {𝒟 : ℝ → OrdData} {cl cρ Cf : ℝ → ℝ} {Cc A₀ κ a ε N0 AF D b η : ℝ}
    {δ : StageConst → ℝ} {𝒞 : SiteFam} {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}
    (hCc : 0 < Cc) (hCf : 1 ≤ Cf K.θ) (hθ : 0 < K.θ ∧ K.θ ≤ 1 / 1000)
    (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 1 ≤ H.u) (hM : 0 < H.M) (hh : 0 < H.h ∧ H.h ≤ 1 / 3)
    (hW : K.rule.At H l) (hsz : ∀ r, 1 ≤ r → r ≤ numOrd → ∃ k : ℕ,
      k = ⌊cl K.θ * (ordScale H.u r + 1)⌋₊ ∧ 1 ≤ Q.τ r ∧ Q.τ r ≤ ordScale H.u r + 1 ∧
      100 * (1 + Real.log H.u) ≤ K.θ * Q.τ r ∧
      1000 + 8 * Real.log (2 + Cf K.θ + (ordScale H.u r + 1)) ≤ K.θ / 100000 * Q.τ r ∧
      (1 ≤ k ∧ (k : ℝ) ≤ ordScale H.u r + 1) ∧
      K.CL * (r + 3 / 2) * (1 + Real.log H.u + √(Q.τ r) + Q.τ r / √H.u + Q.τ r * k / H.u) ≤
        K.θ * Q.τ r / 50000 ∧
      δ K * (Q.τ r ^ 2 / Real.log (2 + Q.τ r)) +
          -(K.θ * Q.τ r / 8 * (K.cV * ((k : ℝ) / Real.log (2 + (k : ℝ))))) ≤
        -(b * (Q.τ r ^ 2 / Real.log (2 + Q.τ r))) ∧
      4 * Q.τ r ≤ H.u ^ (2 : ℝ) ∧ K.bl H.u Q.τ r (Q.τ r) + 1 ≤ K.θ / 10 ^ 9 * Q.τ r)
    (hcov : CoverClaim 𝒟 cl cρ Cf Cc δ A₀ a K H b η Q) :
    LevelClaim 𝒟 cl cρ Cf Cc A₀ a K H b η Q := by
  classical
  intro hIn ka hmid r hr1 hr 𝒬 E hE hpart
  obtain ⟨k, hk, hτ1, hτ2, hs1, hs2, hk1, hs3, hs4, hs5, hs6⟩ := hsz r hr1 hr
  subst hk
  have hu0 : 0 < H.u := by linarith
  have hrL : r ≤ lastLevel := hr.trans (Nat.le_add_right _ _)
  obtain ⟨⟨hka1, hka2⟩, hka3, hka4⟩ := hmid r hr1 hr
  have hmono := removal_mono hQ
  have hn1 : Q.n₀ ≤ ka r := hQ.nodes.1.le.trans ((hmono (Nat.zero_le r)).trans hka1)
  have hn2 : Q.nd (r + 1) ≤ n :=
    (hmono (show r + 1 ≤ lastLevel + 1 by omega)).trans hQ.nodes.2.2.1.le
  have htime : physTime Q.g H.h (Q.nd (r + 1)) = Q.τ r := hQ.times.2.2.2 r hr1 hrL
  obtain ⟨hfam, hrule⟩ := hIn r hr1 hr
  obtain ⟨Bad, hBad⟩ : ∃ Bad, Bad = E ∩ (Q.Reach K H (r + 1) ∩
      {ω | Q.NatAt H (𝒟 K.θ) K.θ Cc (ka r) r ω} ∩ ⋂ S ∈ 𝒬, Q.Fail K H r S) := ⟨_, rfl⟩
  rw [← hBad]
  have hBadm : ∀ ω, ω ∈ Bad → ω ∈ E ∧ ω ∈ Q.Reach K H (r + 1) ∧
      Q.NatAt H (𝒟 K.θ) K.θ Cc (ka r) r ω ∧ ∀ S ∈ 𝒬, ω ∈ Q.Fail K H r S := fun ω h => by
    rw [hBad] at h
    exact ⟨h.1, h.2.1.1, h.2.1.2, fun S hS => Set.mem_iInter₂.1 h.2.2 S hS⟩
  rcases Set.eq_empty_or_nonempty Bad with h0 | ⟨ω₁, hω₁⟩
  · rw [h0, measure_empty]
    exact zero_le
  -- the event is measurable
  have hBm : MeasurableSet Bad := by
    rw [hBad]
    have h1 := stage_past hQ hu0 hW (r + 1)
    have h2 := stage_past hQ hu0 hW r
    exact (gridPast_le _ _ hE).inter (((gridPast_le _ _ h1.2).inter
      (removal_nat hCc hu0 hM (hn1.trans hka2.le) hn1)).inter
        (Finset.measurableSet_biInter _ fun S _ => gridPast_le _ _ (h2.1 S)))
  -- the section bound gives the claim
  have hEB : E ∩ Bad = Bad := Set.inter_eq_right.2 fun ω hω => (hBadm ω hω).1
  rw [← hEB]
  obtain ⟨cost, hcost⟩ : ∃ c, c = (schedLevels H.u Q.τ).cost r := ⟨_, rfl⟩
  have hcost' : cost = Q.τ r ^ 2 / Real.log (2 + Q.τ r) := by rw [hcost, removal_cost_eq]
  rw [← hcost]
  rw [← hcost'] at hs4
  -- the regions of the parts are disjoint
  have hpt₁ := hpart ω₁ (hBadm ω₁ hω₁).1
  have hfar : ∀ S ∈ 𝒬, ∀ S' ∈ 𝒬, S ≠ S' → ∀ x ∈ freezeReg H.h (Q.τ r) (tileReg Q.Fa S'),
      ∀ s ∈ tileReg Q.Fa S, Real.exp (4 * Q.τ r) + 4 * Q.τ r < H.h * torusDist x s :=
    fun S hS S' hS' hne x hx s hs =>
      removal_far hQ hh.1.le hτ1 (hpt₁ S hS).2 (hpt₁ S' hS').2 hne hx hs
  obtain ⟨I, cS, cA, hcS, hcA, hc1, hc2, hc3, hcA1, hcA2, hcA3⟩ := removal_cells
    (J := {S // S ∈ 𝒬}) ((𝒟 K.θ).cell H l r) (fun S => freezeReg H.h (Q.τ r) (tileReg Q.Fa S.val))
    fun S S' x hx hx' => by
      by_contra hne
      obtain ⟨s, hs1, hs2⟩ := removal_mem.1 hx
      have h1 := hfar S.val S.property S'.val S'.property (fun h => hne (Subtype.ext h)) x hx' s hs1
      linarith [Real.exp_pos (4 * Q.τ r)]
  refine section_joint Q.P Q.g hu0 hn1 hka2 hn2 cA hcA hBm (Real.exp_pos _).le ?_ E
    (gridPast_mono hka1 _ hE)
  intro ω₀ hω₀
  obtain ⟨hE₀, hR₀, hN₀, hF₀⟩ := hBadm ω₀ hω₀
  have hpt₀ := hpart ω₀ hE₀
  -- the state at the base
  have hleft := (hR₀ (r + 1) le_rfl).left r rfl
  obtain ⟨hdom₀, hlog₀⟩ := removal_left hr1 hrL hleft.state
  have htr : Q.t H (r + 1) = Q.τ r := htime
  rw [htr] at hlog₀
  obtain ⟨hsrc₀, hward₀⟩ := removal_src hQ hu0 hdom₀
  have hcap₀ := fun x z => removal_capOf (hlog₀ x z) hs6 (add_nonneg (norm_nonneg _)
    (one_div_pos.2 (hsrc₀.2.2.1 x)).le)
  -- the covers at the base
  have hcover := fun S : {S // S ∈ 𝒬} => hcov hIn ka hmid r hr1 hr ω₀ hR₀ hN₀ S.val
    (hpt₀ S.val S.property).1 (hpt₀ S.val S.property).2
  choose 𝒳 h𝒳 hcand using hcover
  obtain ⟨q, hq⟩ : ∃ q : Site l → ℝ, q = cellField cA (cellCoef cA fun y =>
      nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω₀ y -
        nativeX Q.g (1 / H.u) Q.n₀ (ka r) ω₀ y) := ⟨_, rfl⟩
  -- the lists near a part are protected
  have hlist : ∀ S ∈ 𝒬, ∀ c ∈ (𝒟 K.θ).net H l r,
      ∀ L : Fin ⌊cl K.θ * (ordScale H.u r + 1)⌋₊ → Finset (Site l),
      IsList H.h H.u 1 1 ((𝒟 K.θ).sets H l r) c L →
      (∀ i, L i ⊆ freezeReg H.h (Q.τ r) (tileReg Q.Fa S)) →
      SpanOK (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω₀ (r - 1)) ω₀) (listMat L) K.cV
        (Real.exp (-(K.θ * Q.τ r / 50000))) (K.C4 (r + 1) / 2) := by
    intro S hS c hc L hL hLD
    refine removal_span hQ hr1 hrL hleft.lists hward₀ hk1.1 ⟨hrule c hc L hL, ?_⟩ hs3
    obtain ⟨i₀, -⟩ : ∃ i₀ : Fin ⌊cl K.θ * (ordScale H.u r + 1)⌋₊, True := ⟨⟨0, hk1.1⟩, trivial⟩
    have hne : (L i₀).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro h0
      have h1 := (hfam.fam.mass c (L i₀) (hL.1 i₀)).1
      rw [h0, Finset.card_empty, Nat.cast_zero, mul_zero] at h1
      have h2 : 0 < 1 / (Cf K.θ * (ordScale H.u r + 1) ^ 2) := by
        have h3 : 0 < ordScale H.u r + 1 := by linarith
        have h4 : 0 < Cf K.θ := by linarith
        positivity
      linarith
    obtain ⟨x, hx⟩ := hne
    obtain ⟨s, hs, hxs⟩ := removal_mem.1 (hLD i₀ hx)
    obtain ⟨b, hb, hsb⟩ := Finset.mem_biUnion.1 hs
    refine ⟨b, ?_, s, hsb, x, i₀, ?_, hxs.trans hs5⟩
    · rw [AsmPath.left, ite_eq_left hrL]
      exact partsIn_subset (hpt₀ S hS).2 hb
    · simp only [listMat, hx, ite_true]
      exact inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨x, hx⟩).ne')
  have hset := fun S : {S // S ∈ 𝒬} => removal_set (Hs := K.C4 (r + 1) / 2) hθ hh hu hτ1 hτ2 hka4
    hs1 hs2 hCf hk1 hsrc₀ hcap₀ hfam.fam (hcS S) (hc1 S) (hc2 S) (hc3 S)
    (near := fun c => ∃ s ∈ tileReg Q.Fa S.val, H.h * torusDist c s ≤ 1 / 2)
    (hlist S.val S.property) q (𝒳 S)
  refine le_trans (measure_mono ?_) ((stdGauss_sigma_le _ _).trans
    ((Finset.prod_le_prod fun S _ => (hset S).trans (ENNReal.ofReal_le_ofReal
      (q := Real.exp (-(b * cost))) ?_)).trans_eq ?_))
  rotate_left
  · refine (mul_le_mul_of_nonneg_right (h𝒳 S) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← hcost]
    exact Real.exp_le_exp.2 hs4
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← ENNReal.ofReal_pow
      (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    congr 2; ring
  -- the failures on the section
  rintro a ⟨ω, ⟨hpast, hZω⟩, hω⟩ S
  obtain ⟨-, hR, hN, hF⟩ := hBadm ω hω
  have hnat : ∀ y, nativeX Q.g (1 / H.u) Q.n₀ (ka r) ω y =
      nativeX Q.g (1 / H.u) Q.n₀ (ka r) ω₀ y := fun y =>
    removal_same hpast (f := fun ω => nativeX Q.g (1 / H.u) Q.n₀ (ka r) ω y)
      ((measurable_pi_apply y).comp (removal_native Q.g (1 / H.u) hn1))
  rw [removal_var hu0 hh.1 rfl htime, ← hq] at hZω
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sqrt (H.h ^ 2 * (Real.exp (-physTime Q.g H.h (ka r)) -
      Real.exp (-Q.τ r)) / H.u) := ⟨_, rfl⟩
  rw [← hσ] at hZω
  have hdiff : ∀ x, nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω₀ x -
      nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω x = q x - σ * cellField cA a x := fun x => by
    rw [hZω x]; ring
  have hsec : Q.SameSection H K.θ (ka r) r ω₀ ω := ⟨hpast, fun x => by
    refine (removal_guard (cell := (𝒟 K.θ).cell H l r)
      (b := H.h ^ 2 * Real.exp (-(7 * K.θ * Q.τ r / 16)))
      (δ := fun x => nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω₀ x -
        nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω x)
      (fun x y hxy => ?_) (fun x => ?_) hN.2 hN₀.2 x).trans_eq (by ring)
    · rw [hdiff, hdiff, hq, removal_const _ (hcA1 x y hxy), removal_const _ (hcA1 x y hxy)]
    · rw [hnat x]; ring⟩
  obtain ⟨ξ₀, hξ₀, c, hc, hcs, L, hL, hLD, h1, h2, h3⟩ := hcand S ω hR hN hsec
    (hF S.val S.property) fun x hx hne s hs => by
      by_cases hn : cA x = none
      · refine (hne ?_).elim
        have h4 := hdiff x
        have h5 : ∀ b, cellField cA b x = 0 := fun b => by unfold cellField; rw [hn]
        rw [hq, h5, h5] at h4
        linarith
      · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hn
        have h4 := hcA2 x p hp
        have h5 := hfar S.val S.property p.1.val p.1.property (fun h => hx (h ▸ h4)) x h4 s hs
        linarith
  refine ⟨ξ₀, hξ₀, c, hc, hcs, L, hL, hLD, h1, h2, le_trans (le_of_eq ?_) h3⟩
  rw [← hσ]
  refine congrArg (fun f => Real.sqrt (l2sq ((Rmat (Q.stAt H 1 (Q.nd (r + 1))
    (Q.out K H ω₀ (r - 1)) ω₀) * (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω₀ (r - 1)) ω₀).G) *ᵥ f)))
    (funext fun x => ?_)
  by_cases hx : x ∈ freezeReg H.h (Q.τ r) (tileReg Q.Fa S.val)
  · rw [ite_eq_left hx, ite_eq_left hx, hdiff x, hcA3 S x hx a]
  · rw [ite_eq_right hx, ite_eq_right hx]

/-- The probability of the failures from their cover: the small-ball estimate of
§25.5 [sub:common-path-5] on the cells near the parts, for all parts at once. -/
theorem level_joint (𝒟 : ℝ → OrdData) (cl cρ Cf : ℝ → ℝ) (Cc : ℝ) (hc : 0 < Cc)
    (h1 : ∀ θ, (0 < cl θ ∧ cl θ ≤ 1) ∧ 0 < cρ θ ∧ cρ θ ≤ 1 / 400) (h2 : ∀ θ, 1 ≤ Cf θ)
    (hC : ∀ δ : StageConst → ℝ, (∀ K, 0 < δ K) → GateStmt (CoverClaim 𝒟 cl cρ Cf Cc δ)) :
    GateStmt (LevelClaim 𝒟 cl cρ Cf Cc) := by
  classical
  obtain ⟨δ, hδd⟩ : ∃ δ : StageConst → ℝ, δ = fun K =>
    if 0 < K.θ ∧ 0 < K.cV then K.θ * cl K.θ * K.cV / 64 else 1 := ⟨_, rfl⟩
  have hδ : ∀ K, 0 < δ K := fun K => by
    rw [hδd]
    dsimp only
    split_ifs with h
    · have h3 := h.1
      have h4 := h.2
      have h5 := (h1 K.θ).1.1
      positivity
    · exact one_pos
  intro A₀ J
  refine (hC δ hδ A₀ J).use 0 ?_
  rintro - hJ a κ 𝒞 w D up R CG y - hκ - - - - - - h
  obtain ⟨p₂, q₂, h⟩ := h
  refine ⟨min p₂ (1 / 1000), lt_min q₂ (by norm_num), fun θ hθ hθ' => ?_⟩
  have hθ1 : θ ≤ 1 / 1000 := hθ'.trans (min_le_right _ _)
  obtain ⟨p₃, h⟩ := h θ hθ (hθ'.trans (min_le_left _ _))
  refine ⟨max p₃ 0, fun Cb hCb' => ?_⟩
  have hCb : 0 ≤ Cb := (le_max_right _ _).trans hCb'
  obtain ⟨t₀, s₀, h⟩ := h Cb ((le_max_left _ _).trans hCb')
  refine ⟨t₀, s₀, fun x hx => ?_⟩
  obtain ⟨𝒲₀, w₀, h⟩ := h x hx
  refine ⟨𝒲₀, w₀, fun 𝒲 w₁ w₂ cV hcV => ?_⟩
  obtain ⟨p₄, r₄, g, h⟩ := h 𝒲 w₁ w₂ cV hcV
  refine ⟨p₄, r₄, g, fun CL C4 h5 h6 h7 => ?_⟩
  obtain ⟨p₅, q₅, h⟩ := h CL C4 h5 h6 h7
  obtain ⟨b₁, hb₁⟩ : ∃ b₁, b₁ = θ * cl θ * cV / 32 := ⟨_, rfl⟩
  obtain ⟨⟨hcl0, hcl1⟩, -⟩ := h1 θ
  have hb₁0 : 0 < b₁ := hb₁ ▸ by positivity
  refine ⟨min p₅ (b₁ / 4), lt_min q₅ (by positivity), fun b h8 h9 => ?_⟩
  have hbb : b ≤ b₁ / 4 := h9.trans (min_le_right _ _)
  obtain ⟨p₆, q₆, h⟩ := h b h8 (h9.trans (min_le_left _ _))
  refine ⟨p₆, q₆, fun ε h10 h11 => ?_⟩
  obtain ⟨c₀, q₈, h⟩ := h ε h10 h11
  refine ⟨c₀, q₈, fun cs h14 h15 => ?_⟩
  obtain ⟨r₆, h⟩ := h cs h14 h15
  refine ⟨r₆, fun AF h12 => ?_⟩
  obtain ⟨p₇, h⟩ := h AF h12
  refine ⟨p₇, fun N0 h13 η hη => ?_⟩
  obtain ⟨p₉, r₉, q₉, h⟩ := h N0 h13 η hη
  -- the constants of the legs
  obtain ⟨Clm, hClm⟩ : ∃ C, C = ∑ m ∈ Finset.range (numOrd + 1), |(x m).O.C| := ⟨_, rfl⟩
  obtain ⟨CDm, hCDm⟩ : ∃ C, C = ∑ m ∈ Finset.range (numOrd + 1), |(x m).CD| := ⟨_, rfl⟩
  have hbd : ∀ (f : ℕ → ℝ) (m : ℕ), m ≤ numOrd →
      f m ≤ ∑ m ∈ Finset.range (numOrd + 1), |f m| := fun f m hm =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun m => |f m|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega)))
  have hClm0 : 0 ≤ Clm := hClm ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCDm0 : 0 ≤ CDm := hCDm ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hxL : ∀ m, m ≤ numOrd → (x m).Ok (11 + 2 * J) D := fun m hm =>
    hx.1.2.1 m (by unfold lastLevel at *; omega)
  -- the thresholds in `d` and `u`
  obtain ⟨-, u₁, HW⟩ := w₁
  obtain ⟨d₀, u₂, hd₀, Hm⟩ := Annular.mesh_small (h₀ := 1 / 4) (by norm_num)
  obtain ⟨u₃, -, HB⟩ := removal_capRow θ Cb Clm CDm hθ hCb hClm0 hCDm0
  obtain ⟨u₄, -, HS⟩ := removal_sizes (|CL| * ((numOrd : ℝ) + 3 / 2)) hθ ⟨hcl0, hcl1⟩ hcV (h2 θ)
    (by positivity)
  refine ⟨min p₉ (min d₀ 1), max (max r₉ (2 / cs)) (max (max u₁ u₂) (max u₃ (max u₄ 1))),
    lt_min q₉ (lt_min hd₀ one_pos), fun H l kt n _ _ Ωs _ Q hu hH hQ => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨hu9, hucs⟩, ⟨hu1', hu2'⟩, hu3', hu4', hu1⟩ := hu
  have hu0 : 0 < H.u := by linarith
  have hcov := h H l kt n Ωs Q hu9 { hH with
    gap_le := hH.gap_le.trans (min_le_left _ _), side := hH.side.trans (min_le_left _ _) } hQ
  -- the host
  have hT2 : 2 ≤ H.T := by
    rw [hH.time]
    have := (div_le_iff₀ h14).1 hucs
    linarith
  have hg : EdgeGrid H.u H.T H.M H.d H.h :=
    ⟨hH.mass_gt.le, hH.gap_nonneg, hH.size, by rw [HostPar.h]⟩
  have hdd : H.d ≤ min d₀ 1 := hH.gap_le.trans (min_le_right _ _)
  have hh3 : H.h ≤ 1 / 3 := by
    have e := removal_edgeU hH.size (show H.d ≤ 4 by linarith [min_le_right d₀ 1])
    have h1 := Hm H.M H.d hH.mass_gt.le hH.gap_nonneg (hdd.trans (min_le_left _ _))
      (by rw [e]; exact hu2')
    rw [e] at h1
    have h2 : annH H.u H.M ≤ 1 / 4 := h1
    linarith [removal_mesh hu0 hT2 hg]
  have hh0 : 0 < H.h := by rw [HostPar.h]; exact Real.exp_pos _
  obtain ⟨-, -, hRT, -⟩ := hQ.times
  obtain ⟨K, hK⟩ : ∃ K, K = stageOf w x CG θ Cb 𝒲 cV CL C4 := ⟨_, rfl⟩
  have hKW : K.rule = 𝒲 ∧ K.cV = cV ∧ K.CL = CL := by
    rw [hK]
    exact ⟨rfl, rfl, rfl⟩
  have hKs := removal_stage w x CG θ Cb 𝒲 cV CL C4
  rw [← hK] at hQ hcov hKs ⊢
  have hKθ : K.θ = θ := (hKs 0).1
  have hδK : δ K = b₁ / 2 := by
    rw [hδd]
    dsimp only
    rw [hKθ, hKW.2.1, ite_eq_left ⟨hθ, hcV⟩, hb₁]
    ring
  refine removal_joint hc (h2 _) ⟨by rw [hKθ]; exact hθ, by rw [hKθ]; exact hθ1⟩ hQ hu1
    (by linarith [hH.mass_gt]) ⟨hh0, hh3⟩ (by rw [hKW.1]; exact HW H l hu1') (fun r hr1 hr => ?_)
    hcov
  have hτ := removal_tau hRT hr
  obtain ⟨-, -, -, -, hKCl, hKCD⟩ := hKs r
  have hxr := hxL r hr
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := HS H.u (ordScale H.u r) (Q.τ r) hu4'
    ((removal_scale_one hu0) ▸ removal_scale_mono hu1 hr1)
    ((removal_scale_top hu0) ▸ removal_scale_mono hu1 hr) hτ.1 hτ.2
  rw [hKθ, hKW.2.1, hKW.2.2, hδK]
  refine ⟨_, rfl, g1, hτ.2, g2, g3, g4, ?_, ?_, g7, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) g5
    · refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
      have : (r : ℝ) ≤ (numOrd : ℝ) := by exact_mod_cast hr
      linarith
    · have := Real.log_nonneg hu1
      positivity
  · rw [← hb₁] at g6
    have h20 : 0 ≤ Q.τ r ^ 2 / Real.log (2 + Q.τ r) :=
      div_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith))
    have h21 := mul_le_mul_of_nonneg_right hbb h20
    linarith [mul_nonneg hb₁0.le h20]
  · exact HB H.u Q.τ K r hu3' hRT hKθ (hKs 0).2.1 hr1 hr (by rw [hKCl]; exact hxr.out.entry.le)
      (by rw [hKCl, hClm]; exact hbd (fun m => (x m).O.C) r hr) (by rw [hKCD]; exact hxr.pos.1.le)
      (by rw [hKCD, hCDm]; exact hbd (fun m => (x m).CD) r hr)


/-! ### The premises of the forest law -/

/-- The premises of §31.3 from (43.2) [eq:L45] and the native events of the levels. -/
theorem premise_of_levels {κ A₀ a ε N0 AF D b η Cc : ℝ} {𝒞 : SiteFam} {𝒟 : ℝ → OrdData}
    {cl cρ Cf : ℝ → ℝ} {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}
    (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) (hW : K.rule.At H l)
    (hI : (𝒟 K.θ).In K.θ (cl K.θ) (cρ K.θ) (Cf K.θ) K.rule H l)
    (hL : LevelClaim 𝒟 cl cρ Cf Cc A₀ a K H b η Q)
    {𝒩 : ℕ → Set (GridSpace (Site l) n Ωs)} {ka : ℕ → ℕ} (h𝒩 : Q.NatEvents H A₀ 𝒩)
    (hka : Q.MidNodes H K.θ ka) (hN : ∀ r, 1 ≤ r → r ≤ numOrd → ∀ ω ∈ 𝒩 r,
      Q.NatAt H (𝒟 K.θ) K.θ Cc (ka r) r ω) : ForestPremise A₀ a K H b η Q := by
  have hmono : Monotone Q.nd := monotone_nat_of_le_succ fun m => by
    obtain ⟨-, h1, -, h2⟩ := hQ.nodes
    rcases Nat.lt_or_ge lastLevel m with h | h
    · rw [h2 m h, h2 (m + 1) (by omega)]
    · exact (h1 m h).le
  refine ⟨𝒩, h𝒩, ⟨fun r => gridPast (Q.nd (r + 1)), fun i j hij => gridPast_mono
    (hmono (by omega)), fun r => gridPast_le _⟩, fun r _ => rfl, ?_⟩
  have hm0 : ∀ x, Measurable[gridPast (Q.nd (0 + 1))] fun ω => Q.B ω x := fun x =>
    (hQ.charge.1 x).mono (gridPast_mono (hmono (by omega))) le_rfl
  exact
    { charge_meas := hm0
      charge_nonneg := hQ.charge.2.1
      charge_floor := hQ.charge.2.2
      fail_meas := fun r S => (stage_past hQ hu hW r).1 S
      guard_meas := fun r => (stage_past hQ hu hW (r + 1)).2.inter (h𝒩.meas r)
      moment := hQ.moment
      joint := by
        intro r hr1 hr 𝒬 E hE hS
        have hr' : r - 1 + 1 = r := by omega
        change MeasurableSet[gridPast (Q.nd (r - 1 + 1))] E at hE
        rw [hr'] at hE
        refine (measure_mono ?_).trans (hL hI ka hka r hr1 hr 𝒬 E hE fun ω hω S hSQ => ?_)
        · rintro ω ⟨h1, ⟨h2, h3⟩, h4⟩
          exact ⟨h1, ⟨h2, hN r hr1 hr ω h3⟩, h4⟩
        · rw [Q.out_eq_alive]
          exact hS ω hω S hSQ }

/-- **(43.2) [eq:L45] at every ordinary level**, §43.4 [sub:joint-4], in the form of the premises of
§31.3 with one family of native events. -/
theorem node_removal : RemovalStmt := by
  obtain ⟨Cc, η₁, hCc, hη₁, hη₂, hnat⟩ := native_levels
  obtain ⟨cl, cρ, hcl, hcov⟩ := level_cover Cc hCc
  choose Cf 𝒟 𝒲 hCf hW hIn using fun θ : {θ : ℝ // 0 < θ ∧ θ ≤ 1 / 1000} =>
    ord_lists (cl θ) (cρ θ) (hcl θ).1 (hcl θ).2 θ.property.1 θ.property.2
  classical
  obtain ⟨Cf', hCf'⟩ : ∃ Cf' : ℝ → ℝ,
      Cf' = fun θ => if h : 0 < θ ∧ θ ≤ 1 / 1000 then Cf ⟨θ, h⟩ else 1 := ⟨_, rfl⟩
  obtain ⟨𝒟', h𝒟'⟩ : ∃ 𝒟' : ℝ → OrdData,
      𝒟' = fun θ => if h : 0 < θ ∧ θ ≤ 1 / 1000 then 𝒟 ⟨θ, h⟩ else
      ⟨fun _ _ _ _ => 0, fun _ _ _ => ∅, fun _ _ _ _ => ∅⟩ := ⟨_, rfl⟩
  have hCf1 : ∀ θ, 1 ≤ Cf' θ := fun θ => by
    rw [hCf']; dsimp only; split_ifs with h
    · exact hCf _
    · exact le_rfl
  intro A₀ J
  refine (level_joint 𝒟' cl cρ Cf' Cc hCc hcl hCf1 (fun δ hδ => hcov 𝒟' Cf' δ hCf1 hδ)
    A₀ J).use 0 ?_
  rintro hA hJ a κ 𝒞 w D up R CG y ha hκ - - - - - - h
  -- the lists and the native events with the constants of the frame
  have h' : AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun _ K H _ _ l _ _ _ _ _ _ Q => K.rule.At H l ∧
      (𝒟' K.θ).In K.θ (cl K.θ) (cρ K.θ) (Cf' K.θ) K.rule H l ∧
      ∃ 𝒩 ka, Q.NatEvents H A₀ 𝒩 ∧ Q.MidNodes H K.θ ka ∧ ∀ r, 1 ≤ r → r ≤ numOrd → ∀ ω ∈ 𝒩 r,
        Q.NatAt H (𝒟' K.θ) K.θ Cc (ka r) r ω) := by
    refine ⟨1 / 1000, by norm_num, fun θ h1 h2 => ?_⟩
    obtain ⟨c₁, hc₁, hnat₁⟩ := hnat A₀ θ (cρ θ) (Cf' θ) (𝒟' θ) (by linarith) h1 h2 (hCf1 θ)
    refine ⟨0, fun Cb _ => ⟨1, one_pos, fun x _ =>
      ⟨𝒲 ⟨θ, h1, h2⟩, hW _, fun 𝒲' h3 h4 cV _ => ⟨0, 0, id, fun CL C4 _ _ _ => ⟨1, one_pos,
      fun b hb _ => ⟨1, one_pos, fun ε _ _ => ⟨min (1 / (2 * (11 + 2 * J))) c₁,
      lt_min (by positivity) hc₁, fun cs hcs hcs' => ⟨0, fun AF hAF =>
      ⟨0, fun N0 _ η _ => ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩
    have hJc : (11 + 2 * J) * cs ≤ 1 / 2 := by
      have h5 := hcs'.trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h5
      linarith
    have e1 : 𝒟' θ = 𝒟 ⟨θ, h1, h2⟩ := by rw [h𝒟']; exact dite_eq_left ⟨h1, h2⟩
    have e2 : Cf' θ = Cf ⟨θ, h1, h2⟩ := by rw [hCf']; exact dite_eq_left ⟨h1, h2⟩
    obtain ⟨-, u₁, H₁⟩ := h3
    obtain ⟨u₂, H₂⟩ := hIn ⟨θ, h1, h2⟩ cs J hcs hJ hJc
    obtain ⟨u₃, H₃⟩ := hnat₁ cs J hcs (hcs'.trans (min_le_right _ _)) hJ hJc
    refine ⟨η₁, max u₁ (max u₂ u₃), hη₁, fun H l kt n _ _ Ωs _ Q hu hH hQ => ?_⟩
    have hH' : HostParams cs J (1 / 2) H.u H.T H.M H.d l :=
      { hH with
        gap_le := hH.gap_le.trans hη₂
        side := hH.side.trans hη₂ }
    simp only [max_le_iff] at hu
    have g1 : (𝒟' θ).In θ (cl θ) (cρ θ) (Cf' θ) 𝒲' H l := by
      rw [e1, e2]
      intro r hr1 hr
      obtain ⟨g2, g3⟩ := H₂ H l hu.2.1 hH' r hr1 hr
      exact ⟨g2, fun c hc L hL => h4.1 H l (g3 c hc L hL)⟩
    exact ⟨H₁ H l hu.1, g1, H₃ _ H l kt n Ωs Q κ a ε N0 AF D 𝒞 hu.2.2 hH hAF hQ
      fun r hr1 hr => (g1 r hr1 hr).1⟩
  refine (h.and h').imp_late 0 fun Cb _ => ⟨1, one_pos, fun x _ b _ => ⟨1, one_pos, fun cs _ _ =>
    ⟨1, fun θ 𝒲' cV CL C4 H η l kt n _ _ Ωs _ Q ε N0 AF _ _ _ hu _ _ _ hQ hw => ?_⟩⟩⟩
  obtain ⟨g1, g2, g3, 𝒩, ka, g4, g5, g6⟩ := hw
  exact premise_of_levels hQ (by linarith) g2 g3 g1 g4 g5 g6

end AndersonEdge
