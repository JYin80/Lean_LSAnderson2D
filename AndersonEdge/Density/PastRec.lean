module

public import AndersonEdge.Density.Past

/-!
# The records of the stages are known at the nodes

§39 [sec:determinant]: "the original event still tests all adaptive decisions". The records of the
stages are events of the past at their nodes: the state, the finitely many protected lists, and
(33.4) [eq:L14] on a separable set of weighted sites.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

namespace AsmPath

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}
  {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam}

/-! ### Choices among countably many values -/

/-- An event selected by a function with countably many values, each taken on a measurable set, is
measurable. -/
private theorem pastRec_bind_set {α β : Type*} [MeasurableSpace α] [Countable β] {f : α → β}
    (hf : ∀ b, MeasurableSet {a | f a = b}) {p : β → α → Prop}
    (hp : ∀ b, MeasurableSet {a | p b a}) : MeasurableSet {a | p (f a) a} := by
  have e : {a | p (f a) a} = ⋃ b, {a | f a = b} ∩ {a | p b a} := by
    ext a
    simp
  rw [e]
  exact MeasurableSet.iUnion fun b => (hf b).inter (hp b)

/-- A function selected in the same way among measurable functions is measurable. -/
private theorem pastRec_bind {α β γ : Type*} [MeasurableSpace α] [Countable β] [MeasurableSpace γ]
    {f : α → β} (hf : ∀ b, MeasurableSet {a | f a = b}) {g : β → α → γ}
    (hg : ∀ b, Measurable (g b)) : Measurable fun a => g (f a) a :=
  fun s hs => pastRec_bind_set (p := fun b a => g b a ∈ s) hf fun b => hg b hs

/-! ### The operators of the path -/

/-- The nodes of the stages increase, §43.4 [sub:joint-4]. -/
private theorem pastRec_mono (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) : Monotone Q.nd := by
  refine monotone_nat_of_le_succ fun m => ?_
  rcases le_or_gt m lastLevel with h | h
  · exact (hQ.nodes.2.1 m h).le
  · rw [hQ.nodes.2.2.2 m h, hQ.nodes.2.2.2 (m + 1) (by omega)]

/-- The outstanding set at a stage, §31.2, is known at the node of the stage: at `s_w` it is the set
of the charged tiles, later the set after the previous level. -/
private theorem pastRec_left (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) (m : ℕ)
    (T : Finset (TileIndex kt kt)) :
    MeasurableSet[gridPast (Q.nd m)] {ω | Q.left K H ω m = T} := by
  classical
  unfold AsmPath.left
  by_cases hm : m ≤ lastLevel
  · simp only [hm, ite_true]
    cases m with
    | zero =>
      have hB := hQ.charge.1
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd 0)
      simp only [Nat.zero_sub, AsmPath.out]
      have e : {ω | Finset.univ.filter (fun x => 0 < Q.B ω x) = T} =
          ⋂ x, {ω | 0 < Q.B ω x ↔ x ∈ T} := by
        ext ω
        simp [Finset.ext_iff]
      rw [e]
      refine MeasurableSet.iInter fun x => ?_
      rw [measurableSet_setOfPred]
      exact (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (hB x))).iff
        measurable_const
    | succ m =>
      simpa only [Nat.add_sub_cancel] using out_past hQ hu (by omega : m ≤ lastLevel) T
  · simp only [hm, ite_false]
    exact @MeasurableSet.const _ (gridPast (Q.nd m)) _

/-- The residual of a tile that the operator of a stage subtracts is known at the node of the stage:
before the change at `i` for the time `s_w`, after it later, (35.4) [eq:I4]. -/
private theorem pastRec_resid (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (x : TileIndex kt kt) (m : ℕ) :
    Measurable[gridPast (Q.nd m)] fun ω => Q.R (min m 1) ω x := by
  have h1 := (hQ.resid.meas.1 x).mono (gridPast_mono (pastRec_mono hQ (Nat.zero_le m))) le_rfl
  have h2 : Measurable[gridPast (Q.nd m)]
      fun ω y => if min m 1 = 0 then Q.e ω x y else Q.Pe ω x y := by
    cases m with
    | zero => simpa using hQ.resid.meas.2.1 x
    | succ k =>
      simpa using (hQ.resid.meas.2.2 x).mono
        (gridPast_mono (pastRec_mono hQ (Nat.le_add_left 1 k))) le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd m)
  refine Measurable.of_eval_matrix _ fun y z => ?_
  simp only [AsmPath.R, Matrix.add_apply, Matrix.diagonal_apply]
  refine h1.eval_matrix.add ?_
  by_cases h : y = z
  · simp only [h, ite_true]
    exact Complex.measurable_ofReal.comp ((measurable_pi_apply z).comp h2)
  · simp only [h, ite_false]
    exact measurable_const

omit [NeZero l] in
/-- The sum of two real symmetric matrices is real symmetric. -/
private theorem pastRec_sym_add {M N : Matrix (Site l) (Site l) ℂ} (hM : RealSym M)
    (hN : RealSym N) : RealSym (M + N) :=
  ⟨hM.1.add hN.1, fun x z => by rw [Matrix.add_apply, Complex.add_im, hM.2, hN.2, add_zero]⟩

/-- The operator of a stage is real symmetric, §25.4 [sub:common-path-4]. -/
private theorem pastRec_real (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (m : ℕ)
    (ω : GridSpace (Site l) n Ωs) : RealSym (Q.op K H m ω) := by
  have hR : ∀ x, RealSym (Q.R (min m 1) ω x) := fun x => by
    refine pastRec_sym_add (hQ.resid.real ω x).1 ⟨Matrix.IsHermitian.ext fun y z => ?_,
      fun y z => ?_⟩
    · by_cases h : y = z
      · subst h
        simp
      · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h), star_zero]
    · by_cases h : y = z
      · subst h
        rw [Matrix.diagonal_apply_eq, Complex.ofReal_im]
      · rw [Matrix.diagonal_apply_ne _ h, Complex.zero_im]
  have hS : RealSym (∑ x ∈ Q.left K H ω m, Q.R (min m 1) ω x) :=
    Finset.sum_induction _ (RealSym (l := l)) (fun _ _ => pastRec_sym_add)
      ⟨Matrix.isHermitian_zero, fun _ _ => by simp⟩ fun x _ => hR x
  have h0 : RealSym (Anderson2D.hopping l) := Anderson2D.Probe.realSym_hopping
  unfold AsmPath.op tileOp
  exact ⟨h0.1.sub hS.1, fun y z => by rw [Matrix.sub_apply, Complex.sub_im, h0.2, hS.2, sub_zero]⟩

/-- The operator of a stage is known at the node of the stage, §43.4 [sub:joint-4]. -/
private theorem pastRec_op (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) (m : ℕ) :
    Measurable[gridPast (Q.nd m)] fun ω => Q.op K H m ω := by
  have hR := fun x => pastRec_resid hQ x m
  have hleft := pastRec_left hQ hu m
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd m)
  have hA : ∀ A : Finset (TileIndex kt kt),
      Measurable fun ω => tileOp (Q.R (min m 1) ω) A := by
    intro A
    unfold tileOp
    refine Measurable.of_eval_matrix _ fun y z => ?_
    simp only [Matrix.sub_apply, Matrix.sum_apply]
    exact measurable_const.sub (Finset.measurable_sum _ fun x _ => (hR x).eval_matrix)
  simp only [AsmPath.op]
  exact pastRec_bind hleft (g := fun A ω => tileOp (Q.R (min m 1) ω) A) hA

/-- At a node not before that of the stage, the root domain for the operator of the stage is an
event and the data of its state are measurable, §25.4 [sub:common-path-4]. -/
private theorem pastRec_node (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) {m j : ℕ}
    (hmj : m ≤ j) :
    MeasurableSet[gridPast (Q.nd j)]
        {ω | nodePt Q.g H.u Q.n₀ (Q.nd j) ω ∈ rootDomain' (Q.op K H m ω) (4 - H.d) (1 / H.u)} ∧
      Measurable[gridPast (Q.nd j)]
        (fun ω => (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd j) ω).m) ∧
      Measurable[gridPast (Q.nd j)]
        (fun ω => (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd j) ω).β) ∧
      Measurable[gridPast (Q.nd j)]
        (fun ω => (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd j) ω).G) ∧
      Measurable[gridPast (Q.nd j)]
        (fun ω => (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd j) ω).ν) :=
  stateDat_node (Ωs := Ωs) Q.g hu (4 - H.d)
    (hQ.nodes.1.le.trans (pastRec_mono hQ (Nat.zero_le j))) (pastRec_mono hQ hmj)
    (pastRec_op hQ hu m) (pastRec_real hQ m)

/-! ### The conditions of a record as events -/

omit [NeZero kt] in
/-- The field `y = Im ν` of a measurable family of states is measurable. -/
private theorem pastRec_y {α : Type*} [MeasurableSpace α] {d : α → RespData l}
    (hν : Measurable fun a => (d a).ν) (x : Site l) : Measurable fun a => (d a).y x := by
  simp only [RespData.y]
  exact Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)

omit [NeZero kt] in
/-- The conditions of a start other than the root, (A) [eq:gap] and (B) [eq:regular], are an event
on the data of a state with fixed mass scale and width. -/
private theorem pastRec_data {α : Type*} [MeasurableSpace α] {d : α → RespData l} {m β : ℝ}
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

/-- The record of a start of the stage `m`, §34.1 [sub:response-1], at a node not before that of the
stage, is an event of the past of the node. -/
private theorem pastRec_start (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) {m j : ℕ}
    (hmj : m ≤ j) (c : LegLow) (k : ℕ) (Ck b e : ℝ) (Gr : CellGrid l) :
    MeasurableSet[gridPast (Q.nd j)]
      {ω | StartState c k Ck b e Q.m₀ Gr (Q.op K H m ω) (4 - H.d) (1 / H.u)
        (gridTime Q.g (Q.nd j)) (nodePt Q.g H.u Q.n₀ (Q.nd j) ω).1} := by
  obtain ⟨hdom, -, -, hG, hν⟩ := pastRec_node hQ hu hmj
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd j)
  -- the point of the record is the point of the node, and its state is the state of the node
  have hpt : ∀ ω : GridSpace (Site l) n Ωs,
      ((nodePt Q.g H.u Q.n₀ (Q.nd j) ω).1, gridTime Q.g (Q.nd j)) =
        nodePt Q.g H.u Q.n₀ (Q.nd j) ω := fun ω => by
    simp only [nodePt]
  have hst : ∀ ω, stateData' (Q.op K H m ω) (4 - H.d) (1 / H.u)
      ((nodePt Q.g H.u Q.n₀ (Q.nd j) ω).1, gridTime Q.g (Q.nd j)) =
        nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd j) ω := fun ω => by
    rw [hpt ω]
    simp only [nodeSt]
  have hm' : ∀ ω, (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd j) ω).m =
      1 / (1 / H.u) := fun ω => by
    simp only [nodeSt, stateData']
  have hβ' : ∀ ω, (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd j) ω).β =
      remVar (1 / H.u) (gridTime Q.g (Q.nd j)) := fun ω => by
    simp only [nodeSt, stateData', nodePt]
  have h := pastRec_data hm' hβ' hG hν c k Ck b e Q.m₀ Gr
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

omit [NeZero kt] in
/-- The initial estimate (34.4) [eq:L17] of the sources is an event of the resolvent and the
field. -/
private theorem pastRec_kernel {α : Type*} [MeasurableSpace α] {d : α → RespData l}
    (hG : Measurable fun a => (d a).G) (hν : Measurable fun a => (d a).ν) (CG r X : ℝ) :
    MeasurableSet {a | KernelStart (d a) CG r X} := by
  unfold KernelStart
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun x => MeasurableSet.iInter fun z =>
    measurableSet_le hG.eval_matrix.norm measurable_const).inter
    (MeasurableSet.iInter fun x => (measurableSet_lt measurable_const (pastRec_y hν x)).inter
      (measurableSet_le (pastRec_y hν x) measurable_const))

/-- The smooth trace `Φ` of (33.4) [eq:L14] is continuous. -/
private theorem pastRec_cont_phi (N : ℕ) :
    Continuous (Anderson2D.Growth.smoothTrace (N := N)) := by
  obtain ⟨B, -, -, hstep⟩ := Anderson2D.Growth.smoothTrace_step N
  refine continuous_iff_continuousAt.2 fun Z => ?_
  obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin N) (Fin N) ℂ → ℝ,
      L = fun Z' => ((B Z)ᴴ * (Z' - Z)).trace.re := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin N) (Fin N) ℂ → ℝ,
      S = fun Z' => 1 / 2 * ∑ i, ∑ j, ‖(Z' - Z) i j‖ ^ 2 := ⟨_, rfl⟩
  have hLc : Continuous L := by
    rw [hL]
    exact Complex.continuous_re.comp
      ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_trace)
  have hSc : Continuous S := by
    rw [hS]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ?_)
    exact (((continuous_id.sub continuous_const).matrix_elem i j).norm).pow 2
  have hL0 : L Z = 0 := by simp [hL]
  have hS0 : S Z = 0 := by simp [hS]
  have h1 : Filter.Tendsto (fun Z' => Anderson2D.Growth.smoothTrace Z + L Z') (nhds Z)
      (nhds (Anderson2D.Growth.smoothTrace Z)) := by
    have hc : Continuous fun Z' => Anderson2D.Growth.smoothTrace Z + L Z' :=
      continuous_const.add hLc
    have h := hc.tendsto Z
    rwa [hL0, add_zero] at h
  have h2 : Filter.Tendsto (fun Z' => Anderson2D.Growth.smoothTrace Z + L Z' + S Z') (nhds Z)
      (nhds (Anderson2D.Growth.smoothTrace Z)) := by
    have hc : Continuous fun Z' => Anderson2D.Growth.smoothTrace Z + L Z' + S Z' :=
      (continuous_const.add hLc).add hSc
    have h := hc.tendsto Z
    rwa [hL0, hS0, add_zero, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun Z' => ?_) fun Z' => ?_
  · have := (hstep Z Z').1
    simp only [hL]
    linarith
  · have := (hstep Z Z').2
    simp only [hL, hS]
    linarith

omit [NeZero kt] in
/-- The estimates at `s_w` of §38 [sec:growth] are an event of the resolvent and the field: the
families of (33.4) [eq:L14] are a subset of a separable space, and the left side is continuous in
them. -/
private theorem pastRec_warm {α : Type*} [MeasurableSpace α] {d : α → RespData l}
    (hG : Measurable fun a => (d a).G) (hν : Measurable fun a => (d a).ν) (w : WarmConst)
    (u h : ℝ) (m₀ : ℂ) : MeasurableSet {a | WarmState w u h m₀ (d a)} := by
  have e : {a | WarmState w u h m₀ (d a)} =
      (⋂ x, {a | |Real.log ((d a).y x)| ≤ w.B₀}) ∩ {_a | |m₀.re| ≤ 2 * u} ∩
        ⋂ N : ℕ, ⋂ x : Fin N → Site l,
          {a | ∀ p : {p : (Fin N → ℝ) × ℝ // WarmFam w.c₁ w.C₁ u h m₀.re p.1 x p.2},
            Anderson2D.Growth.smoothTrace (centM p.val.1 x (d a).G p.val.2) +
              ∑ j, ‖centM p.val.1 x (d a).G p.val.2 j j‖ ≤
                w.Ct * (1 + Real.log u + sizeCut u) * u ^ (1.1 : ℝ)} := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hw
      exact ⟨⟨hw.logy, hw.scalar⟩, fun N x p => hw.trace N p.val.1 x p.val.2 p.property⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun N v x g hf => h3 N x ⟨(v, g), hf⟩⟩
  rw [e]
  have hlog : ∀ x, Measurable fun a => |Real.log ((d a).y x)| := fun x =>
    continuous_abs.measurable.comp (Real.measurable_log.comp (pastRec_y hν x))
  refine ((MeasurableSet.iInter fun x => measurableSet_le (hlog x) measurable_const).inter
    (MeasurableSet.const _)).inter
    (MeasurableSet.iInter fun N => MeasurableSet.iInter fun x => ?_)
  have hc : ∀ G : Matrix (Site l) (Site l) ℂ,
      Continuous fun p : {p : (Fin N → ℝ) × ℝ // WarmFam w.c₁ w.C₁ u h m₀.re p.1 x p.2} =>
        centM p.val.1 x G p.val.2 := fun G => by
    unfold centM compr
    refine Continuous.sub ?_ ?_
    · exact continuous_matrix fun i j => by
        simp only [Matrix.of_apply]
        fun_prop
    · exact Continuous.matrix_diagonal (continuous_pi fun j => by fun_prop)
  have hm : ∀ p : {p : (Fin N → ℝ) × ℝ // WarmFam w.c₁ w.C₁ u h m₀.re p.1 x p.2},
      Measurable fun a => centM p.val.1 x (d a).G p.val.2 := fun p => by
    refine Measurable.of_eval_matrix _ fun i j => ?_
    simp only [centM, compr, Matrix.sub_apply, Matrix.of_apply]
    exact (measurable_const.mul hG.eval_matrix).sub measurable_const
  refine Anderson2D.Unif.uniform_meas_forall _ _ (fun p => ?_) (fun _ => measurable_const)
    (fun a => ?_) fun _ => continuous_const
  · exact ((pastRec_cont_phi N).measurable.comp (hm p)).add
      (Finset.measurable_sum _ fun j _ => ((hm p).eval_matrix).norm)
  · exact ((pastRec_cont_phi N).comp (hc _)).add
      (continuous_finsetSum _ fun j _ => ((hc _).matrix_elem j j).norm)

/-- The bounds of (43.1) [eq:L43] for the operator of the stage `m` at a node not before that of the
stage are an event of the past of the node: the protected lists lie in a countable set by the count
of the lists near a site, §43.2 [sub:joint-2], and the bounds are closed in the vector. -/
private theorem pastRec_lists (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u)
    (hW : K.rule.At H l) {m j : ℕ} (hmj : m ≤ j) (cg c4 : ℝ) :
    MeasurableSet[gridPast (Q.nd j)] {ω | Q.ListAt K H cg c4 m (Q.nd j) ω} := by
  obtain ⟨-, hm, hβ, hG, hν⟩ := pastRec_node hQ hu hmj
  have hleft : ∀ T, MeasurableSet[gridPast (Q.nd j)] {ω | Q.left K H ω m = T} := fun T =>
    gridPast_mono (pastRec_mono hQ hmj) _ (pastRec_left hQ hu m T)
  have hV : ∀ s, Measurable[gridPast (Q.nd j)] (Q.V s) := fun s =>
    (hQ.frames.1 s).mono (gridPast_mono (pastRec_mono hQ (Nat.zero_le j))) le_rfl
  obtain ⟨d, hd⟩ : ∃ d : GridSpace (Site l) n Ωs → RespData l,
      d = fun ω => nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd j) ω := ⟨_, rfl⟩
  have hdm : Measurable[gridPast (Q.nd j)] fun ω => (d ω).m := by rw [hd]; exact hm
  have hdβ : Measurable[gridPast (Q.nd j)] fun ω => (d ω).β := by rw [hd]; exact hβ
  have hdG : Measurable[gridPast (Q.nd j)] fun ω => (d ω).G := by rw [hd]; exact hG
  have hdν : Measurable[gridPast (Q.nd j)] fun ω => (d ω).ν := by rw [hd]; exact hν
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd j)
  obtain ⟨C, hCd⟩ : ∃ C : Set (ListIx l), C = {s | s ∈ K.rule.fam H l ∧
      ∃ x₀, s.Near H.h (H.u ^ (2 : ℝ)) x₀} := ⟨_, rfl⟩
  have hC : C.Countable := by
    have e : C = ⋃ i : ℕ, ⋃ x₀ : Site l,
        {s ∈ K.rule.fam H l | s.1 = i ∧ s.Near H.h (H.u ^ (2 : ℝ)) x₀} := by
      rw [hCd]
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨h1, x₀, h2⟩ => ⟨s.1, x₀, h1, rfl, h2⟩,
        fun ⟨_, x₀, h1, _, h2⟩ => ⟨h1, x₀, h2⟩⟩
    rw [e]
    exact Set.countable_iUnion fun i => Set.countable_iUnion fun x₀ =>
      (hW.count 2 (by norm_num) x₀ i).1.countable
  have e : {ω | Q.ListAt K H cg c4 m (Q.nd j) ω} =
      ⋂ s ∈ C, {ω | Q.Prot K H m ω s → ∀ f : Fin (Q.dm s.1) → ℝ,
        Real.exp (-(cg * (1 + Real.log H.u + √(physTime Q.g H.h (Q.nd j)) +
            physTime Q.g H.h (Q.nd j) / √H.u + physTime Q.g H.h (Q.nd j) * s.1 / H.u))) *
              ∑ i, f i ^ 2 ≤
          f ⬝ᵥ (Anderson2D.Stage.srcGram (d ω) (s.2 * Q.V s ω) *ᵥ f) ∧
        √(Anderson2D.Return.Fq (d ω) (Anderson2D.Return.colVec (s.2 * Q.V s ω) f)) ≤
          c4 * Anderson2D.Return.Rq (d ω) (Anderson2D.Return.colVec (s.2 * Q.V s ω) f)} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, AsmPath.ListAt, hd]
    refine ⟨fun h s _ hp f => h s hp f, fun h s hp f => h s ?_ hp f⟩
    obtain ⟨hs, x, -, z, -, hz⟩ := hp
    rw [hCd]
    exact ⟨hs, z, hz⟩
  rw [e]
  refine MeasurableSet.biInter hC fun s _ => MeasurableSet.imp ?_ ?_
  · unfold AsmPath.Prot
    exact pastRec_bind_set hleft (p := fun A _ => s ∈ K.rule.fam H l ∧
      ∃ a ∈ A, ∃ z ∈ Q.Fa a, s.Near H.h (H.u ^ (2 : ℝ)) z) fun _ => MeasurableSet.const _
  have hVs : ∀ i i', Measurable fun ω => (s.2 * Q.V s ω) i i' := fun i i' => by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun x _ => measurable_const.mul ((hV s).eval_matrix)
  have hy : ∀ x, Measurable fun ω => (d ω).y x := fun x => pastRec_y hdν x
  have hh : Measurable fun ω => (d ω).h := by
    simp only [RespData.h]
    exact hdβ.div hdm
  have hcol : ∀ f : Fin (Q.dm s.1) → ℝ, ∀ z,
      Measurable fun ω => Anderson2D.Return.colVec (s.2 * Q.V s ω) f z := fun f z => by
    unfold Anderson2D.Return.colVec
    simp only [Matrix.mulVec, dotProduct]
    exact Complex.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ => (hVs z i).mul_const _)
  have hX : ∀ f : Fin (Q.dm s.1) → ℝ, ∀ x, Measurable fun ω =>
      ((Anderson2D.Return.Rmat (d ω) * (d ω).G) *ᵥ
        Anderson2D.Return.colVec (s.2 * Q.V s ω) f) x := fun f x => by
    unfold Anderson2D.Return.Rmat
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul]
    exact Finset.measurable_sum _ fun z _ => ((Complex.measurable_ofReal.comp
      (hdβ.mul (hy x)).sqrt).mul hdG.eval_matrix).mul (hcol f z)
  have hRq : ∀ f : Fin (Q.dm s.1) → ℝ, Measurable fun ω =>
      Anderson2D.Return.Rq (d ω) (Anderson2D.Return.colVec (s.2 * Q.V s ω) f) := fun f => by
    unfold Anderson2D.Return.Rq Anderson2D.Return.l2sq
    exact Finset.measurable_sum _ fun x _ => ((hX f x).norm).pow_const 2
  have hFq : ∀ f : Fin (Q.dm s.1) → ℝ, Measurable fun ω =>
      Anderson2D.Return.Fq (d ω) (Anderson2D.Return.colVec (s.2 * Q.V s ω) f) := fun f => by
    unfold Anderson2D.Return.Fq Anderson2D.Return.fourthC RespData.mass
    exact Finset.measurable_sum _ fun x _ => (((hX f x).norm).pow_const 4).div
      (hh.mul ((hy x).pow_const 2))
  have hgram : ∀ f : Fin (Q.dm s.1) → ℝ, Measurable fun ω =>
      f ⬝ᵥ (Anderson2D.Stage.srcGram (d ω) (s.2 * Q.V s ω) *ᵥ f) := fun f => by
    have hIm : ∀ x z, Measurable fun ω => ((d ω).G.map Complex.im) x z := fun x z => by
      simp only [Matrix.map_apply]
      exact Complex.measurable_im.comp hdG.eval_matrix
    have hM : ∀ i i', Measurable fun ω =>
        Anderson2D.Stage.srcGram (d ω) (s.2 * Q.V s ω) i i' := fun i i' => by
      unfold Anderson2D.Stage.srcGram
      simp only [Matrix.mul_apply (M := _ * _)]
      refine Finset.measurable_sum _ fun x _ => Measurable.mul ?_ (hVs x i')
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.measurable_sum _ fun z _ => (hVs z i).mul (hIm z x)
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul
      (Finset.measurable_sum _ fun i' _ => (hM i i').mul_const _)
  have hcc : ∀ ω, Continuous fun f : Fin (Q.dm s.1) → ℝ =>
      Anderson2D.Return.colVec (s.2 * Q.V s ω) f := fun ω => by
    unfold Anderson2D.Return.colVec
    refine continuous_pi fun z => Complex.continuous_ofReal.comp ?_
    exact (continuous_apply z).comp (continuous_const.matrix_mulVec continuous_id)
  have hXc : ∀ ω x, Continuous fun f : Fin (Q.dm s.1) → ℝ =>
      ((Anderson2D.Return.Rmat (d ω) * (d ω).G) *ᵥ
        Anderson2D.Return.colVec (s.2 * Q.V s ω) f) x := fun ω x =>
    (continuous_apply x).comp (continuous_const.matrix_mulVec (hcc ω))
  have hRqc : ∀ ω, Continuous fun f : Fin (Q.dm s.1) → ℝ =>
      Anderson2D.Return.Rq (d ω) (Anderson2D.Return.colVec (s.2 * Q.V s ω) f) := fun ω => by
    unfold Anderson2D.Return.Rq Anderson2D.Return.l2sq
    exact continuous_finsetSum _ fun x _ => ((hXc ω x).norm).pow 2
  have hFqc : ∀ ω, Continuous fun f : Fin (Q.dm s.1) → ℝ =>
      Anderson2D.Return.Fq (d ω) (Anderson2D.Return.colVec (s.2 * Q.V s ω) f) := fun ω => by
    unfold Anderson2D.Return.Fq Anderson2D.Return.fourthC
    exact continuous_finsetSum _ fun x _ => (((hXc ω x).norm).pow 4).div_const _
  simp only [forall_and, Set.ofPred_and]
  refine (Anderson2D.Unif.uniform_meas_forall
    (fun (_ : GridSpace (Site l) n Ωs) (f : Fin (Q.dm s.1) → ℝ) =>
      Real.exp (-(cg * (1 + Real.log H.u + √(physTime Q.g H.h (Q.nd j)) +
        physTime Q.g H.h (Q.nd j) / √H.u + physTime Q.g H.h (Q.nd j) * s.1 / H.u))) *
          ∑ i, f i ^ 2)
    _ (fun f => measurable_const) hgram
    (fun _ => continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2))
    (fun ω => ?_)).inter
    (Anderson2D.Unif.uniform_meas_forall _ _ (fun f => (hFq f).sqrt)
      (fun f => measurable_const.mul (hRq f)) (fun ω => (hFqc ω).sqrt)
      (fun ω => continuous_const.mul (hRqc ω)))
  exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

/-- The start of the next leg, §34.1 [sub:response-1], is known at the node of the stage. -/
private theorem pastRec_startRec (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) (j : ℕ) :
    MeasurableSet[gridPast (Q.nd j)] {ω | Q.StartRec K H j ω} := by
  have h1 := pastRec_start hQ hu (le_refl j) (K.c j) (K.k j) (K.Ck j) (K.b H.u Q.τ j) (K.e j)
    (Q.G j)
  obtain ⟨-, -, -, hG, hν⟩ := pastRec_node hQ hu (le_refl j)
  have h2 : MeasurableSet[gridPast (Q.nd j)]
      {ω | KernelStart (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H j ω) (Q.nd j) ω) K.CG
        (Q.t H j) (-(2 * Real.log H.h))} := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd j)
    exact pastRec_kernel hG hν _ _ _
  have e : {ω | Q.StartRec K H j ω} =
      {ω | StartState (K.c j) (K.k j) (K.Ck j) (K.b H.u Q.τ j) (K.e j) Q.m₀ (Q.G j)
        (Q.op K H j ω) (4 - H.d) (1 / H.u) (gridTime Q.g (Q.nd j))
        (nodePt Q.g H.u Q.n₀ (Q.nd j) ω).1} ∩
      {ω | KernelStart (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H j ω) (Q.nd j) ω) K.CG
        (Q.t H j) (-(2 * Real.log H.h))} := by
    ext ω
    exact ⟨fun h => ⟨h.state, h.kernel⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [e]
  exact MeasurableSet.inter h1 h2

/-- The estimates at `s_w` on the path, §38 [sec:growth], are known at the node of `s_w`. -/
private theorem pastRec_warmRec (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) :
    MeasurableSet[gridPast (Q.nd 0)] {ω | Q.WarmRec K H ω} := by
  obtain ⟨-, -, -, hG, hν⟩ := pastRec_node hQ hu (le_refl 0)
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd 0)
  exact pastRec_warm hG hν K.w H.u H.h Q.m₀

/-- The late tests of a level, §31.2, are an event of the past of the node of the level. -/
private theorem pastRec_late (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) {r : ℕ}
    (hr1 : 1 ≤ r) (hr : r ≤ lastLevel) :
    MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.LateRec K H r ω} := by
  have h := fun S => fail_past hQ hu hr1 hr S
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (r + 1))
  have hF : ∀ S, MeasurableSet (Q.Fail K H r S) := fun S => by
    rw [fail_cover]
    exact MeasurableSet.iUnion fun q => (h S).2 q
  have e : {ω | Q.LateRec K H r ω} = ⋂ S, {ω | Q.Tested K H r S ω → ω ∉ Q.Fail K H r S} := by
    ext ω
    simp only [AsmPath.LateRec, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [e]
  exact MeasurableSet.iInter fun S => MeasurableSet.imp (h S).1 (hF S).compl

/-! ### The records -/

/-- The estimates through the left limit are known at the node, §43.4 [sub:joint-4]. -/
theorem left_past (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) (hW : K.rule.At H l) {r : ℕ}
    (hr : r ≤ lastLevel) : MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.LeftRec K H r ω} := by
  have h1 : MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.LeftState K H r ω} :=
    pastRec_start hQ hu (Nat.le_succ r) (K.cl r) (K.k r) (K.Chl r)
      (K.bl H.u Q.τ r (Q.t H (r + 1))) (K.el r) (Q.G (r + 1))
  have h2 : MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.LeftLists K H r ω} :=
    pastRec_lists hQ hu hW (Nat.le_succ r) (K.CL * (r + 3 / 2)) (K.C4 (r + 1) / 2)
  have e : {ω | Q.LeftRec K H r ω} = {ω | Q.LeftState K H r ω} ∩ {ω | Q.LeftLists K H r ω} := by
    ext ω
    exact ⟨fun h => ⟨h.state, h.lists⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [e]
  exact MeasurableSet.inter h1 h2

/-- The record of a stage, §43.4 [sub:joint-4], is known at the node of the stage, up to the stage
after the last level. -/
private theorem pastRec_record (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u)
    (hW : K.rule.At H l) {j : ℕ} (hj : j ≤ lastLevel + 1) :
    MeasurableSet[gridPast (Q.nd j)] {ω | Q.Rec K H j ω} := by
  have hleft : ∀ r, j = r + 1 → MeasurableSet[gridPast (Q.nd j)] {ω | Q.LeftRec K H r ω} := by
    intro r h
    subst h
    exact left_past hQ hu hW (by omega)
  have hstart := pastRec_startRec hQ hu j
  have hlists : MeasurableSet[gridPast (Q.nd j)] {ω | Q.ListRec K H j ω} :=
    pastRec_lists hQ hu hW (le_refl j) (K.CL * (j + 1)) (K.C4 j)
  have hlate : ∀ r, j = r + 1 → numOrd < r →
      MeasurableSet[gridPast (Q.nd j)] {ω | Q.LateRec K H r ω} := by
    intro r h h'
    subst h
    exact pastRec_late hQ hu (by omega) (by omega)
  have hwarm : j = 0 → MeasurableSet[gridPast (Q.nd j)] {ω | Q.WarmRec K H ω} := by
    intro h
    subst h
    exact pastRec_warmRec hQ hu
  have e : {ω | Q.Rec K H j ω} =
      (⋂ r, ⋂ (_ : j = r + 1), {ω | Q.LeftRec K H r ω}) ∩ {ω | Q.StartRec K H j ω} ∩
        {ω | Q.ListRec K H j ω} ∩
        (⋂ r, ⋂ (_ : j = r + 1), ⋂ (_ : numOrd < r), {ω | Q.LateRec K H r ω}) ∩
        ⋂ (_ : j = 0), {ω | Q.WarmRec K H ω} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨⟨⟨h.left, h.start⟩, h.lists⟩, h.late⟩, h.warm⟩,
      fun h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩
  rw [e]
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd j)
  exact ((((MeasurableSet.iInter fun r => MeasurableSet.iInter fun h => hleft r h).inter
    hstart).inter hlists).inter (MeasurableSet.iInter fun r => MeasurableSet.iInter fun h =>
      MeasurableSet.iInter fun h' => hlate r h h')).inter (MeasurableSet.iInter fun h => hwarm h)

/-- The record of all stages up to `m` is known at the node of the stage, §43.4 [sub:joint-4]. -/
theorem reach_past (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) (hW : K.rule.At H l) {m : ℕ}
    (hm : m ≤ lastLevel + 1) : MeasurableSet[gridPast (Q.nd m)] (Q.Reach K H m) := by
  have e : Q.Reach K H m = ⋂ j, ⋂ (_ : j ≤ m), {ω | Q.Rec K H j ω} := by
    ext ω
    simp only [AsmPath.Reach, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  have h : ∀ j, j ≤ m → MeasurableSet[gridPast (Q.nd m)] {ω | Q.Rec K H j ω} := fun j hj =>
    gridPast_mono (pastRec_mono hQ hj) _ (pastRec_record hQ hu hW (hj.trans hm))
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd m)
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => h j hj

end AsmPath

end AndersonEdge
