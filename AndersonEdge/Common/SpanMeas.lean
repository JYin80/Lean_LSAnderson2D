module

public import AndersonEdge.Common.Span
public import AndersonEdge.Common.State

/-!
# Measurability of the retained span

§25.4 [sub:common-path-4]: the condition that a list has its retained span at a node is known in the
past of the node.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- On a compact separable space, the existence of a point at which countably many continuous
functions are all nonpositive is a measurable condition on a parameter, if the functions are
measurable in it. It is applied to the frames of §25.4 [sub:common-path-4]. -/
private theorem spanMeas_exists {α Y : Type*} [MeasurableSpace α] [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace.SeparableSpace Y] {f : ℕ → α → Y → ℝ}
    (hc : ∀ i a, Continuous (f i a)) (hm : ∀ i y, Measurable fun a => f i a y) :
    MeasurableSet {a | ∃ y, ∀ i, f i a y ≤ 0} := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense Y
  have e : {a | ∃ y, ∀ i, f i a y ≤ 0} =
      ⋂ N : ℕ, ⋃ y ∈ D, ⋂ i ∈ Finset.range N, {a | f i a y < 1 / ((N : ℝ) + 1)} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨y, hy⟩ N
      have ho : IsOpen (⋂ i ∈ Finset.range N, {z | f i a z < 1 / ((N : ℝ) + 1)}) :=
        isOpen_biInter_finset fun i _ => isOpen_lt (hc i a) continuous_const
      have hmem : y ∈ ⋂ i ∈ Finset.range N, {z | f i a z < 1 / ((N : ℝ) + 1)} :=
        Set.mem_iInter₂.2 fun i _ => (hy i).trans_lt Nat.one_div_pos_of_nat
      obtain ⟨z, hz, hzD⟩ := hd.inter_open_nonempty _ ho ⟨y, hmem⟩
      exact ⟨z, hzD, fun i hi => Set.mem_iInter₂.1 hz i hi⟩
    · intro h
      have hcl : ∀ N : ℕ,
          IsClosed (⋂ i ∈ Finset.range N, {z | f i a z ≤ 1 / ((N : ℝ) + 1)}) := fun N =>
        isClosed_biInter fun i _ => isClosed_le (hc i a) continuous_const
      have hne : (⋂ N : ℕ, ⋂ i ∈ Finset.range N,
          {z | f i a z ≤ 1 / ((N : ℝ) + 1)}).Nonempty := by
        refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun N => ?_)
          (fun N => ?_) (hcl 0).isCompact hcl
        · refine Set.subset_iInter₂ fun i hi z hz => ?_
          have h1 : f i a z ≤ 1 / (((N + 1 : ℕ) : ℝ) + 1) :=
            Set.mem_iInter₂.1 hz i (Finset.range_mono (Nat.le_succ N) hi)
          exact h1.trans (Nat.one_div_le_one_div (Nat.le_succ N))
        · obtain ⟨y, -, hy⟩ := h N
          exact ⟨y, Set.mem_iInter₂.2 fun i hi => le_of_lt (α := ℝ) (hy i hi)⟩
      obtain ⟨y, hy⟩ := hne
      refine ⟨y, fun i => ?_⟩
      refine ge_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ?_
      filter_upwards [Filter.eventually_gt_atTop i] with N hN
      exact Set.mem_iInter₂.1 (Set.mem_iInter.1 hy N) i (Finset.mem_range.2 hN)
  rw [e]
  exact MeasurableSet.iInter fun N => MeasurableSet.biUnion hD fun y _ =>
    Finset.measurableSet_biInter _ fun i _ => measurableSet_lt (hm i y) measurable_const

/-- The frames `DᵀD = 1` of §25.4 [sub:common-path-4] form a compact set. -/
private theorem spanMeas_compact (q r : ℕ) :
    IsCompact {D : Fin q → Fin r → ℝ | (Matrix.of D)ᵀ * Matrix.of D = 1} := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin q =>
      Set.univ.pi fun _ : Fin r => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hof : Continuous fun D : Fin q → Fin r → ℝ => Matrix.of D := continuous_id
  refine hbox.of_isClosed_subset
    (isClosed_eq (hof.matrix_transpose.matrix_mul hof) continuous_const) fun D hD i _ j _ => ?_
  have h1 : ∑ k, D k j ^ 2 = 1 := by
    have := congrFun (congrFun hD j) j
    simpa [Matrix.mul_apply, sq] using this
  have h2 : D i j ^ 2 ≤ 1 :=
    h1 ▸ Finset.single_le_sum (f := fun k => D k j ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ i)
  exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h2)

/-- `D_a = ‖RGa‖²` and `B_a = ‖RGa‖²_{4,c}` of §25.4 [sub:common-path-4] are continuous in a
parameter on which `a` depends continuously. -/
private theorem spanMeas_cont {X : Type*} [TopologicalSpace X] {l : ℕ} [NeZero l]
    (d : RespData l) {w : X → Site l → ℂ} (hw : Continuous w) :
    (Continuous fun x => Return.Rq d (w x)) ∧
      Continuous fun x => Real.sqrt (Return.Fq d (w x)) := by
  have h : ∀ a, Continuous fun x => ‖((Return.Rmat d * d.G) *ᵥ w x) a‖ := fun a =>
    ((continuous_apply a).comp (continuous_const.matrix_mulVec hw)).norm
  constructor
  · unfold Return.Rq Return.l2sq
    exact continuous_finsetSum _ fun a _ => (h a).pow 2
  · unfold Return.Fq Return.fourthC
    exact (continuous_finsetSum _ fun a _ => ((h a).pow 4).div_const _).sqrt

/-- `D_a` and `B_a` of §25.4 [sub:common-path-4] are measurable in the data of the state. -/
private theorem spanMeas_meas {α : Type*} [MeasurableSpace α] {l : ℕ} [NeZero l]
    {d : α → RespData l} (hm : Measurable fun a => (d a).m) (hβ : Measurable fun a => (d a).β)
    (hG : Measurable fun a => (d a).G) (hν : Measurable fun a => (d a).ν) (w : Site l → ℂ) :
    (Measurable fun a => Return.Rq (d a) w) ∧
      Measurable fun a => Real.sqrt (Return.Fq (d a) w) := by
  have hy : ∀ x, Measurable fun a => (d a).y x := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
  have hmass : ∀ x, Measurable fun a => (d a).mass x := fun x =>
    (hβ.div hm).mul ((hy x).pow_const 2)
  have h : ∀ x, Measurable fun a => ‖((Return.Rmat (d a) * (d a).G) *ᵥ w) x‖ := fun x => by
    simp only [← mulVec_mulVec, Return.Rmat, mulVec_diagonal]
    exact ((Complex.measurable_ofReal.comp (hβ.mul (hy x)).sqrt).mul
      (Finset.measurable_sum _ fun z _ => hG.eval_matrix.mul_const _)).norm
  constructor
  · unfold Return.Rq Return.l2sq
    exact Finset.measurable_sum _ fun x _ => (h x).pow_const 2
  · unfold Return.Fq Return.fourthC
    exact (Finset.measurable_sum _ fun x _ => ((h x).pow_const 4).div (hmass x)).sqrt

/-- The existence of a frame of `r` directions with the bounds `SpanAt` of §25.4
[sub:common-path-4] is a measurable condition on the data of the state. -/
private theorem spanMeas_frames {α : Type*} [MeasurableSpace α] {l q : ℕ} [NeZero l]
    {d : α → RespData l} (hm : Measurable fun a => (d a).m) (hβ : Measurable fun a => (d a).β)
    (hG : Measurable fun a => (d a).G) (hν : Measurable fun a => (d a).ν)
    (S₀ : Matrix (Site l) (Fin q) ℝ) (lo H : ℝ) (r : ℕ) :
    MeasurableSet {a | ∃ D : Matrix (Fin q) (Fin r) ℝ, Dᵀ * D = 1 ∧ SpanAt (d a) S₀ D lo H} := by
  have : CompactSpace {D : Fin q → Fin r → ℝ // (Matrix.of D)ᵀ * Matrix.of D = 1} :=
    isCompact_iff_compactSpace.1 (spanMeas_compact q r)
  set c : (Fin q → Fin r → ℝ) → (Fin r → ℝ) → Site l → ℂ :=
    fun D v => Return.colVec (S₀ * Matrix.of D) v
  have hcD : ∀ v, Continuous fun D => c D v := fun v => by
    have hof : Continuous fun D : Fin q → Fin r → ℝ => Matrix.of D := continuous_id
    exact continuous_pi fun x => Complex.continuous_ofReal.comp ((continuous_apply x).comp
      ((continuous_const.matrix_mul hof).matrix_mulVec continuous_const))
  have hcv : ∀ D, Continuous fun v => c D v := fun D =>
    continuous_pi fun x => Complex.continuous_ofReal.comp ((continuous_apply x).comp
      (continuous_const.matrix_mulVec continuous_id))
  set v := TopologicalSpace.denseSeq (Fin r → ℝ) with hv
  set f : ℕ → α → {D : Fin q → Fin r → ℝ // (Matrix.of D)ᵀ * Matrix.of D = 1} → ℝ :=
    fun i a D => max (lo * (∑ j, v i j ^ 2) - Return.Rq (d a) (c D.val (v i)))
      (Real.sqrt (Return.Fq (d a) (c D.val (v i))) - H * Return.Rq (d a) (c D.val (v i))) with hf
  have key : ∀ (a : α) (D : {D : Fin q → Fin r → ℝ // (Matrix.of D)ᵀ * Matrix.of D = 1}),
      SpanAt (d a) S₀ (Matrix.of D.val) lo H ↔ ∀ i, f i a D ≤ 0 := by
    intro a D
    simp only [hf, max_le_iff, sub_nonpos]
    refine ⟨fun h i => h (v i), fun h w => ?_⟩
    have hsum : Continuous fun w : Fin r → ℝ => lo * ∑ j, w j ^ 2 :=
      continuous_const.mul (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2)
    have hq := spanMeas_cont (d a) (hcv D.val)
    have hcl : IsClosed {w : Fin r → ℝ | lo * ∑ j, w j ^ 2 ≤ Return.Rq (d a) (c D.val w) ∧
        Real.sqrt (Return.Fq (d a) (c D.val w)) ≤ H * Return.Rq (d a) (c D.val w)} :=
      (isClosed_le hsum hq.1).inter (isClosed_le hq.2 (continuous_const.mul hq.1))
    exact hcl.closure_subset_iff.2 (Set.range_subset_iff.2 h)
      (TopologicalSpace.denseRange_denseSeq (Fin r → ℝ) w)
  have e : {a | ∃ D : Matrix (Fin q) (Fin r) ℝ, Dᵀ * D = 1 ∧ SpanAt (d a) S₀ D lo H} =
      {a | ∃ D, ∀ i, f i a D ≤ 0} := by
    ext a
    constructor
    · rintro ⟨D, hD, h⟩
      exact ⟨⟨Matrix.of.symm D, hD⟩, (key a _).1 h⟩
    · rintro ⟨D, h⟩
      exact ⟨Matrix.of D.val, D.property, (key a D).2 h⟩
  rw [e]
  refine spanMeas_exists (fun i a => ?_) fun i D => ?_
  · have hq := spanMeas_cont (d a) (w := fun D : {D : Fin q → Fin r → ℝ //
      (Matrix.of D)ᵀ * Matrix.of D = 1} => c D.val (v i)) ((hcD (v i)).comp continuous_subtypeVal)
    exact (continuous_const.sub hq.1).max (hq.2.sub (continuous_const.mul hq.1))
  · have hq := spanMeas_meas hm hβ hG hν (c D.val (v i))
    exact (measurable_const.sub hq.1).max (hq.2.sub (measurable_const.mul hq.1))

/-- The retained span of §25.4 [sub:common-path-4] is a measurable condition on the data of the
state. -/
private theorem spanMeas_data {α : Type*} [MeasurableSpace α] {l q : ℕ} [NeZero l]
    {d : α → RespData l} (hm : Measurable fun a => (d a).m) (hβ : Measurable fun a => (d a).β)
    (hG : Measurable fun a => (d a).G) (hν : Measurable fun a => (d a).ν)
    (S₀ : Matrix (Site l) (Fin q) ℝ) (c₂ lo H : ℝ) :
    MeasurableSet {a | SpanOK (d a) S₀ c₂ lo H} := by
  have e : {a | SpanOK (d a) S₀ c₂ lo H} = ⋃ r : ℕ, {_a | c₂ * (q / Real.log (2 + q)) ≤ r} ∩
      {a | ∃ D : Matrix (Fin q) (Fin r) ℝ, Dᵀ * D = 1 ∧ SpanAt (d a) S₀ D lo H} := by
    ext a
    simp only [SpanOK, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_and_left]
  rw [e]
  exact MeasurableSet.iUnion fun r =>
    (MeasurableSet.const _).inter (spanMeas_frames hm hβ hG hν S₀ lo H r)

/-- The nodes with a gapped positive root at which the list `S₀` has the retained span of §25.4
[sub:common-path-4] form an event of the past of the node. -/
theorem spanMeas_ok {l n q : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) {u : ℝ} (hu : 0 < u) (E c₂ lo H : ℝ)
    {n₀ k₀ k : ℕ} (hn : n₀ ≤ k) (hk : k₀ ≤ k)
    {H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}
    (hH : Measurable[gridPast k₀] H0) (hr : ∀ ω, RealSym (H0 ω)) (S₀ : Matrix (Site l) (Fin q) ℝ) :
    MeasurableSet[gridPast k] {ω | nodePt g u n₀ k ω ∈ rootDomain' (H0 ω) E (1 / u) ∧
      SpanOK (nodeSt g u E n₀ (H0 ω) k ω) S₀ c₂ lo H} := by
  obtain ⟨hdom, hm, hβ, hG, hν⟩ := stateDat_node g hu E hn hk hH hr
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  exact hdom.inter (spanMeas_data hm hβ hG hν S₀ c₂ lo H)

end AndersonEdge
