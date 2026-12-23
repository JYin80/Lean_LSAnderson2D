module

public import Anderson2D.Return.BlockLaw
public import Anderson2D.Trans.Run
public import Anderson2D.Unif.DynStepTools

/-!
# The events of an ordinary return

The tested components, the tests, the estimates of the return and the path spaces are events of the
history at the return, and the native potential is the history at an earlier node plus a free
increment, §34.3.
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

/-! ### Spaces on a path as an event -/

section PathEvent

variable {L : ℕ} [NeZero L]

/-- A space of dimension `m` on `s` with a floor, by an orthonormal frame. -/
private theorem ordMeas_frame (B : Matrix (Site L) (Site L) ℂ) (s : Finset (Site L)) (c : ℝ)
    (dm : ℝ) :
    (∃ W : Submodule ℝ (Site L → ℝ), W ≤ coordSp s ∧ dm ≤ (Module.finrank ℝ W : ℝ) ∧
      ∀ v ∈ W, c * ∑ z, v z ^ 2 ≤ l2sq (B *ᵥ realVec v)) ↔
    ∃ m ∈ {m : ℕ | dm ≤ m}, ∃ F ∈ {F : Matrix (Site L) (Fin m) ℝ | Fᵀ * F = 1 ∧
      ∀ z ∉ s, ∀ j, F z j = 0},
      ∀ a : Fin m → ℝ, c * ∑ z, (F *ᵥ a) z ^ 2 ≤ l2sq (B *ᵥ realVec (F *ᵥ a)) := by
  constructor
  · rintro ⟨W, h1, h2, h3⟩
    let e := (WithLp.linearEquiv 2 ℝ (Site L → ℝ)).symm
    let W' : Submodule ℝ (EuclideanSpace ℝ (Site L)) := W.map e.toLinearMap
    let b := stdOrthonormalBasis ℝ W'
    have hW' : ∀ w ∈ W', WithLp.ofLp w ∈ W := by
      rintro _ ⟨v, hv, rfl⟩
      exact hv
    have hdim : Module.finrank ℝ W' = Module.finrank ℝ W := LinearEquiv.finrank_map_eq e W
    let F : Matrix (Site L) (Fin (Module.finrank ℝ W')) ℝ := fun z j => (b j : EuclideanSpace ℝ _) z
    have hF : ∀ a, F *ᵥ a ∈ W := by
      intro a
      have : F *ᵥ a = ∑ j, a j • WithLp.ofLp (b j : EuclideanSpace ℝ (Site L)) := by
        funext z
        simp only [mulVec, dotProduct, F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [this]
      exact W.sum_mem fun j _ => W.smul_mem _ (hW' _ (b j).property)
    refine ⟨Module.finrank ℝ W', by rw [Set.mem_ofPred_eq, hdim]; exact h2, F, ⟨?_, ?_⟩,
      fun a => h3 _ (hF a)⟩
    · ext i j
      have h := orthonormal_iff_ite.1 b.orthonormal i j
      rw [Matrix.one_apply, ← h, Submodule.coe_inner, PiLp.inner_apply]
      change ∑ z, F z i * F z j = _
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    · intro z hz j
      exact h1 (hW' _ (b j).property) z hz
  · rintro ⟨m, hm, F, ⟨hF, hs⟩, h⟩
    refine ⟨LinearMap.range F.mulVecLin, ?_, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩ z hz
      simp [mulVec, dotProduct, hs z hz]
    · have hinj : Function.Injective F.mulVecLin := fun a a' haa => by
        have h1 : F *ᵥ a = F *ᵥ a' := haa
        have h2 := congrArg (Fᵀ *ᵥ ·) h1
        simpa [mulVec_mulVec, hF] using h2
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      exact hm
    · rintro _ ⟨a, rfl⟩
      exact h a

/-- The matrices `RG` with a space of dimension at least `dm` on `s` and floor `c` form a closed
set. -/
private theorem ordMeas_closed (s : Finset (Site L)) (c : ℝ) (m : ℕ) :
    IsClosed {B : Matrix (Site L) (Site L) ℂ |
      ∃ F ∈ {F : Matrix (Site L) (Fin m) ℝ | Fᵀ * F = 1 ∧ ∀ z ∉ s, ∀ j, F z j = 0},
      ∀ a : Fin m → ℝ, c * ∑ z, (F *ᵥ a) z ^ 2 ≤ l2sq (B *ᵥ realVec (F *ᵥ a))} := by
  set K := {F : Matrix (Site L) (Fin m) ℝ | Fᵀ * F = 1 ∧ ∀ z ∉ s, ∀ j, F z j = 0} with hK
  have hKc : IsCompact K := by
    refine IsCompact.of_isClosed_subset (s := Set.univ.pi fun _ : Site L => Set.univ.pi
      fun _ : Fin m => Set.Icc (-1 : ℝ) 1) (isCompact_univ_pi fun _ => isCompact_univ_pi
        fun _ => isCompact_Icc) ?_ ?_
    · have h1 : Continuous fun F : Matrix (Site L) (Fin m) ℝ => Fᵀ * F :=
        (Continuous.matrix_transpose continuous_id).matrix_mul continuous_id
      have e : K = {F | Fᵀ * F = 1} ∩ {F | ∀ z ∉ s, ∀ j, F z j = 0} := rfl
      rw [e]
      refine IsClosed.inter (isClosed_eq h1 continuous_const) ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_iInter fun j =>
        isClosed_eq (Continuous.matrix_elem continuous_id z j) continuous_const
    · rintro F ⟨hF, -⟩ z - j -
      have h : ∑ z, F z j * F z j = 1 := by
        have h0 := congrFun (congrFun hF j) j
        rw [Matrix.one_apply_eq] at h0
        exact h0
      have h1 : F z j ^ 2 ≤ 1 := by
        rw [← h]
        have := Finset.single_le_sum (f := fun z => F z j * F z j)
          (fun z _ => mul_self_nonneg _) (Finset.mem_univ z)
        simpa [sq] using this
      exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h1)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hcl : IsClosed {p : Matrix (Site L) (Site L) ℂ × K | ∀ a : Fin m → ℝ,
      c * ∑ z, (p.2.val *ᵥ a) z ^ 2 ≤ l2sq (p.1 *ᵥ realVec (p.2.val *ᵥ a))} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun a => isClosed_le ?_ ?_
    · fun_prop
    · unfold l2sq realVec
      fun_prop
  have := isClosedMap_fst_of_compactSpace (Y := K) _ hcl
  convert this using 1
  ext B
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right,
    Subtype.exists, exists_prop]

/-- A path space with a floor is an event when `RG` is measurable. -/
theorem ord_pathSpace_meas {Ω : Type*} [MeasurableSpace Ω] {d : Ω → RespData L}
    (hB : Measurable fun ω => Rmat (d ω) * (d ω).G) {kk : ℕ} (p : Fin kk → Site L) (dm lam : ℝ) :
    MeasurableSet {ω | PathSpace (d ω) p dm lam} := by
  have h : {ω | PathSpace (d ω) p dm lam} = (fun ω => Rmat (d ω) * (d ω).G) ⁻¹'
      ⋃ m ∈ {m : ℕ | dm ≤ m}, {B : Matrix (Site L) (Site L) ℂ |
        ∃ F ∈ {F : Matrix (Site L) (Fin m) ℝ | Fᵀ * F = 1 ∧
          ∀ z ∉ Finset.univ.image p, ∀ j, F z j = 0},
        ∀ a : Fin m → ℝ, Real.exp (-lam) * ∑ z, (F *ᵥ a) z ^ 2 ≤
          l2sq (B *ᵥ realVec (F *ᵥ a))} := by
    ext ω
    rw [Set.mem_ofPred_eq, PathSpace]
    unfold Rq
    rw [ordMeas_frame]
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [h]
  exact hB (MeasurableSet.biUnion (Set.to_countable _) fun m _ =>
    (ordMeas_closed _ _ m).measurableSet)

end PathEvent

/-! ### Measurable families of finite sets -/

section Meas

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]

/-- The inverse tests at every site are a measurable event of a measurable family of states and
changes, on a fixed support. -/
private theorem ordMeas_tests_meas {d : Ω → RespData L} {Δ : Ω → Matrix (Site L) (Site L) ℂ}
    (hG : Measurable fun ω => (d ω).G) (hΔ : Measurable Δ) (S : Finset (Site L)) (a b : ℝ) :
    MeasurableSet {ω | ∀ y, InverseTests (d ω) (Δ ω) S y a b} := by
  have hB : Measurable fun ω => gB (d ω) (Δ ω) := by
    unfold gB
    refine PathWarm.tsEvent_inv_meas (Measurable.of_eval_matrix _ fun i j => ?_)
    simp only [Matrix.add_apply]
    exact (PathWarm.tsEvent_inv_meas hG).eval_matrix.add hΔ.eval_matrix
  have hop : ∀ (M : Ω → Matrix (Site L) (Site L) ℂ), (∀ i j, Measurable fun ω => M ω i j) →
      ∀ t, MeasurableSet {ω | OpNormLe (M ω) t} := by
    intro M hM t
    have hC : IsClosed {N : Site L → Site L → ℂ | OpNormLe (Matrix.of N) t} := by
      have e : {N : Site L → Site L → ℂ | OpNormLe (Matrix.of N) t} =
          ⋂ x : Site L → ℂ, {N | ∑ a, ‖∑ b, N a b * x b‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
        ext N
        simp [OpNormLe, mulVec, dotProduct]
      rw [e]
      exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const
    have hM' : Measurable fun ω => (fun i j => M ω i j) :=
      Measurable.of_eval fun i => Measurable.of_eval fun j => hM i j
    exact hM' hC.measurableSet
  have e : {ω | ∀ y, InverseTests (d ω) (Δ ω) S y a b} =
      ⋂ y, ({ω | OpNormLe (projOn (insert y S) * gB (d ω) (Δ ω) * projOn (insert y S)) a} ∩
        {ω | b ≤ (gB (d ω) (Δ ω) y y).im}) := by
    ext ω
    simp [InverseTests]
  rw [e]
  refine MeasurableSet.iInter fun y => (hop _ (fun i j => ?_) a).inter ?_
  · simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => (Finset.measurable_sum _ fun k' _ =>
      hB.eval_matrix.const_mul _).mul_const _
  · exact measurableSet_le measurable_const (Complex.measurable_im.comp hB.eval_matrix)

omit [NeZero L] in
/-- The conjunction of two measurable events. -/
private theorem ordMeas_and_meas {p q : Ω → Prop} (hp : MeasurableSet {ω | p ω})
    (hq : MeasurableSet {ω | q ω}) : MeasurableSet {ω | p ω ∧ q ω} := by
  rw [Set.ofPred_and]
  exact hp.inter hq

omit [NeZero L] in
/-- An event that depends on a measurable parameter with finitely many values is measurable when it
is so for every fixed value. -/
private theorem ordMeas_param_meas {β : Type*} [Countable β] {O : Ω → β}
    (hO : ∀ s, MeasurableSet {ω | O ω = s}) {p : β → Ω → Prop}
    (hp : ∀ s, MeasurableSet {ω | p s ω}) : MeasurableSet {ω | p (O ω) ω} := by
  have e : {ω | p (O ω) ω} = ⋃ s, ({ω | O ω = s} ∩ {ω | p s ω}) := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.iUnion fun s => (hO s).inter (hp s)

/-- A family of finite sets is measurable when the membership of each point is. -/
private theorem ordMeas_finset_meas {α : Type*} [Finite α] {O : Ω → Finset α}
    (hO : ∀ x, MeasurableSet {ω | x ∈ O ω}) (s : Finset α) : MeasurableSet {ω | O ω = s} := by
  have e : {ω | O ω = s} = ⋂ x, {ω | x ∈ O ω ↔ x ∈ s} := by
    ext ω
    simp [Finset.ext_iff]
  rw [e]
  refine MeasurableSet.iInter fun x => ?_
  by_cases h : x ∈ s
  · simpa [h] using hO x
  · have e : {ω | x ∈ O ω ↔ x ∈ s} = {ω | x ∈ O ω}ᶜ := by
      ext ω
      simp [h]
    rw [e]
    exact (hO x).compl

/-- The survivors of the static selection are a measurable function of the costs. -/
private theorem ordMeas_static_meas {α : Type*} [Fintype α] (G : ℕ → SimpleGraph α) (θ : ℕ → ℝ)
    {B : Ω → α → ℝ} (hB : ∀ x, Measurable fun ω => B ω x) (j : ℕ) (s : Finset α) :
    MeasurableSet {ω | staticSel G (B ω) θ j = s} := by
  classical
  induction j generalizing s with
  | zero =>
    refine ordMeas_finset_meas (fun x => ?_) s
    simp only [staticSel, Finset.mem_filter, Finset.mem_univ, true_and]
    exact measurableSet_lt measurable_const (hB x)
  | succ j ih =>
    refine ordMeas_finset_meas (fun x => ?_) s
    simp only [staticSel, Finset.mem_filter]
    refine ordMeas_param_meas ih (p := fun X ω =>
      x ∈ X ∧ θ (j + 1) < compWeight (G (j + 1)) X (B ω) x)
      fun X => ordMeas_and_meas (MeasurableSet.const _) (measurableSet_lt measurable_const ?_)
    exact Finset.measurable_sum _ fun y _ => hB y

end Meas

section Graph

variable {α : Type*} [Fintype α]

/-- With fixed edges, thresholds and number of levels, the light components of a measurable set and
the next outstanding set are measurable functions of the costs. -/
private theorem ordMeas_graph_meas {Ω : Type*} [MeasurableSpace Ω] {D : Ω → GraphData α}
    (hB : ∀ x, Measurable fun ω => (D ω).B x)
    (hD : ∀ ω ω', (D ω).Gs = (D ω').Gs ∧ (D ω).Ga = (D ω').Ga ∧ (D ω).U = (D ω').U ∧
      (D ω).δ = (D ω').δ ∧ (D ω).J = (D ω').J)
    {O : Ω → Finset α} (hO : ∀ s, MeasurableSet {ω | O ω = s}) (j : ℕ) :
    (∀ P, MeasurableSet {ω | P ∈ comps ((D ω).act j) (O ω) ∧ (D ω).Light j P}) ∧
      ∀ pass : Ω → Finset α → Prop, (∀ P, MeasurableSet {ω | pass ω P}) →
        ∀ x, MeasurableSet {ω | x ∈ O ω ∧ (¬ (D ω).Light j (compOf ((D ω).act j) (O ω) x) ∨
          ¬ pass ω (compOf ((D ω).act j) (O ω) x))} := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact ⟨fun P => by rw [Set.eq_empty_of_isEmpty {ω | _}]; exact MeasurableSet.empty,
      fun _ _ x => by rw [Set.eq_empty_of_isEmpty {ω | _}]; exact MeasurableSet.empty⟩
  -- the marked set
  have hm : ∀ s, MeasurableSet {ω | (D ω).marked = s} := by
    intro s
    have e : ∀ ω, (D ω).marked =
        staticSel (D ω₀).Gs (D ω).B (fun j => (D ω₀).δ * (D ω₀).U j) (D ω₀).J := by
      intro ω
      obtain ⟨h1, -, h3, h4, h5⟩ := hD ω ω₀
      rw [GraphData.marked, h1, h3, h4, h5]
    simp only [e]
    exact ordMeas_static_meas _ _ hB _ s
  -- the actual graph as a function of the marked set
  obtain ⟨f, hf⟩ : ∃ f : Finset α → SimpleGraph α, ∀ ω, (D ω).act j = f (D ω).marked := by
    refine ⟨fun m => (D ω₀).Ga j ⊔ SimpleGraph.fromRel fun x y =>
      ((D ω₀).Gs j).Adj x y ∧ x ∈ m ∧ y ∈ m, fun ω => ?_⟩
    obtain ⟨h1, h2, -⟩ := hD ω ω₀
    ext x y
    simp only [GraphData.act, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj, h1, h2]
    refine or_congr Iff.rfl ⟨fun h => ⟨h.1.ne, Or.inl h⟩, fun h => h.2.elim id fun h => ?_⟩
    exact ⟨h.1.symm, h.2.2, h.2.1⟩
  have hL : ∀ P, MeasurableSet {ω | (D ω).Light j P} := by
    intro P
    have e : {ω | (D ω).Light j P} = {ω | j ≤ (D ω₀).J → ∀ x ∈ P, x ∉ (D ω).marked} ∩
        {ω | ∑ x ∈ P, (D ω).B x ≤ (D ω₀).U j} := by
      ext ω
      obtain ⟨-, -, h3, -, h5⟩ := hD ω ω₀
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      unfold GraphData.Light GraphData.wt
      rw [h3, h5]
    rw [e]
    exact (ordMeas_param_meas hm (p := fun m _ => j ≤ (D ω₀).J → ∀ x ∈ P, x ∉ m)
      fun _ => MeasurableSet.const _).inter
        (measurableSet_le (Finset.measurable_sum _ fun x _ => hB x) measurable_const)
  constructor
  · intro P
    refine ordMeas_and_meas ?_ (hL P)
    simp only [hf]
    exact ordMeas_param_meas hm (p := fun m ω => P ∈ comps (f m) (O ω)) fun m =>
      ordMeas_param_meas hO (p := fun X _ => P ∈ comps (f m) X) fun _ => MeasurableSet.const _
  · intro pass hp x
    simp only [hf]
    refine ordMeas_param_meas hm (p := fun m ω => x ∈ O ω ∧
      (¬ (D ω).Light j (compOf (f m) (O ω) x) ∨
      ¬ pass ω (compOf (f m) (O ω) x))) fun m => ordMeas_param_meas hO (p := fun X ω => x ∈ X ∧
        (¬ (D ω).Light j (compOf (f m) X x) ∨ ¬ pass ω (compOf (f m) X x))) fun X => ?_
    refine ordMeas_and_meas (MeasurableSet.const _) ?_
    rw [Set.ofPred_or]
    exact (hL _).compl.union (hp _).compl

end Graph

/-! ### The state at a node of a leg -/

section Dat

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The resolvent of the state of leg `i` at a node `k ≥ ret i` is measurable for the past at
`k`. -/
theorem ord_datG_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) {i k : ℕ} (hik : R.ret i ≤ k) :
    Measurable[gridPast k] fun ω => (R.datAt ω i k).G := by
  obtain ⟨j, hj⟩ : ∃ j, j = k - R.ret i := ⟨_, rfl⟩
  have hk : (R.leg i).k₀ + j = k := by rw [hR.2.1 i, hj, Nat.add_sub_cancel' hik]
  have h := hH i
  have hγ : 0 < (R.leg i).γ := h.2.2.2.2.1.1
  have hG := (rootField_smooth' (l := l) (R.leg i).E (R.leg i).γ hγ).2.2
  have hB := h.2.1
  have hθ : Measurable[gridPast ((R.leg i).k₀ + j)] fun ω =>
      (⟨(R.leg i).H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
  have hst := (run_adapted gp aH D l n Ωs (R.leg i) Ng N0 AF 0 j h measurable_const).1
  have hc := hG.comp (hθ.prodMk (hst.prodMk (measurable_const (a := (R.leg i).t j))))
  rw [hk] at hc
  unfold LegRun.datAt
  rw [← hj]
  exact hc

/-- The estimates at the return `i ≥ 1` are an event of the past at `ret i`. -/
theorem ord_retGood_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (cg : ℕ → Spatial.CellGrid l) (T : ℕ → ℝ)
    (αret q Hn An : ℝ) (m' : ℕ) (S : ℕ → ℝ) (m : ℂ) (ρ₀ κm : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    MeasurableSet[gridPast (R.ret i)] {ω | RetGood R ω cg T αret q Hn An m' S m ρ₀ κm i} := by
  have hle : R.ret (i - 1) ≤ R.ret i := hR.1.monotone (Nat.sub_le i 1)
  have hG := ord_datG_meas R hR gp aH Ng N0 AF D hH hle
  have hν := uniform_datAt_meas R hR gp aH Ng N0 AF D hH hle
  have hΔ : ∀ c, Measurable[gridPast (R.ret i)] fun ω => R.comp (i - 1) c ω := fun c => by
    have := (hR.2.2.2.1 (i - 1) c).1
    rwa [Nat.sub_add_cancel hi] at this
  obtain ⟨r, hr⟩ : ∃ r, r = R.leg (i - 1) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = R.ret i - R.ret (i - 1) := ⟨_, rfl⟩
  have hU := @uniform_unifGood_meas l _ (GridSpace (Site l) n Ωs) (gridPast (R.ret i))
    (1 / r.γ) (remVar r.γ (r.t j)) (fun ω => (R.datAt ω (i - 1) (R.ret i)).G)
    (fun ω => (R.datAt ω (i - 1) (R.ret i)).ν) hG hν
    (fun c ω => R.comp (i - 1) c ω) hΔ (cg i) (R.nc (i - 1)) αret (T i) q Hn An (4 * m')
    (m' + 10) S m ρ₀ (1 / 4)
  have hE := @uniform_empErr_meas l _ (GridSpace (Site l) n Ωs) (gridPast (R.ret i))
    (1 / r.γ) (remVar r.γ (r.t j)) (fun ω => (R.datAt ω (i - 1) (R.ret i)).G)
    (fun ω => (R.datAt ω (i - 1) (R.ret i)).ν) hν m (min ρ₀ κm) (1 / 4)
  have hS : ∀ x, MeasurableSet[gridPast (R.ret i)] {ω | SourceBoundOn (R.datAt ω (i - 1) (R.ret i))
      (srcSpace (0 : Matrix (Site l) (Site l) ℂ) x) (Real.exp (-(T i / 200))) (m' + 10) S} := by
    intro x
    have := @uniform_srcBound_meas l _ (GridSpace (Site l) n Ωs) (gridPast (R.ret i))
      (1 / r.γ) (remVar r.γ (r.t j)) (fun ω => (R.datAt ω (i - 1) (R.ret i)).G)
      (fun ω => (R.datAt ω (i - 1) (R.ret i)).ν) hG hν
      (fun _ => 0) measurable_const x (Real.exp (-(T i / 200))) (m' + 10) S
    subst hr hj
    exact this
  subst hr hj
  unfold RetGood
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_forall]
  exact hU.inter (hE.inter (MeasurableSet.iInter hS))

end Dat

/-! ### The tested components of an evolution -/

section Host

variable {lo : TrnLow} {pr : CenPar} {e M : ℝ} {h : TrnHost}

/-- The support of a set of supertiles is a function of the warm history. -/
theorem ord_supp_meas (ok : h.OK lo pr e M) (P : Finset (TileIndex h.N₁ h.N₂))
    (s : Finset (Site h.L)) : MeasurableSet[gridPast (h.R.ret 0)] {ω | (h.rs ω).supp P = s} := by
  classical
  have hw := ok.warmData.1
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  refine ordMeas_finset_meas (fun x => ?_) s
  have e1 : {ω : h.Ω | x ∈ (h.rs ω).supp P} = ⋃ A ∈ P, {ω | x ∈ (h.rs ω).cells A} := by
    ext ω
    simp [Resid.supp]
  rw [e1]
  exact Finset.measurableSet_biUnion _ fun A _ =>
    ordMeas_param_meas (hw A).2.2.2 (p := fun s _ => x ∈ s) fun _ => MeasurableSet.const _

/-- The change of a set of supertiles is a function of the warm history. -/
theorem ord_Δ_meas (ok : h.OK lo pr e M) (P : Finset (TileIndex h.N₁ h.N₂)) :
    Measurable[gridPast (h.R.ret 0)] fun ω => (h.rs ω).Δ P := by
  have hw := ok.warmData.1
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [Resid.Δ, Matrix.sum_apply, Matrix.add_apply, rdiag, diagonal_apply]
  refine Finset.measurable_sum _ fun A _ => (hw A).2.1.eval_matrix.add ?_
  split_ifs
  · exact Complex.measurable_ofReal.comp ((measurable_pi_apply x).comp (hw A).2.2.1)
  · exact measurable_const

/-- The tests of a set of supertiles at the return `j` are an event of the history there. -/
theorem ord_tests_meas (ok : h.OK lo pr e M) (θ : ℝ) (j : ℕ)
    (P : Finset (TileIndex h.N₁ h.N₂)) :
    MeasurableSet[gridPast (h.R.ret j)] {ω | Tests h.R h.rs θ ω j P} := by
  obtain ⟨Ng, hH⟩ := ok.hyps
  have hmono := ok.coh.1.monotone
  have h0 : h.R.ret 0 ≤ h.R.ret j := hmono (Nat.zero_le j)
  have hG := ord_datG_meas h.R ok.coh _ _ _ _ _ _ hH (hmono (Nat.sub_le j 1))
  have hs := fun s => gridPast_mono h0 _ (ord_supp_meas ok P s)
  have hΔ := (ord_Δ_meas ok P).mono (gridPast_mono h0) le_rfl
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret j)
  exact ordMeas_param_meas hs (p := fun s ω => ∀ x, InverseTests (h.R.datAt ω (j - 1) (h.R.ret j))
    ((h.rs ω).Δ P) s x (Real.exp (5 * θ * tN h.R j)) (Real.exp (-(2 * θ * tN h.R j))))
    fun s => ordMeas_tests_meas hG hΔ s _ _

/-- The outstanding set after level `i` is a function of the history at the return `i`. -/
theorem ord_out_meas (ok : h.OK lo pr e M) (i : ℕ) (s : Finset (TileIndex h.N₁ h.N₂)) :
    MeasurableSet[gridPast (h.R.ret i)] {ω | h.outAt pr M ω i = s} := by
  classical
  have hw := ok.warmData.1
  induction i generalizing s with
  | zero =>
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
    refine ordMeas_finset_meas (fun x => ?_) s
    have e1 : {ω : h.Ω | x ∈ h.outAt pr M ω 0} = {ω | 0 < (h.rs ω).B x} := by
      ext ω
      exact GraphData.graphs_mem_out_zero _ _
    rw [e1]
    exact measurableSet_lt measurable_const (hw x).1
  | succ i ih =>
    have h01 : h.R.ret i ≤ h.R.ret (i + 1) := ok.coh.1.monotone (Nat.le_succ i)
    have h00 : h.R.ret 0 ≤ h.R.ret (i + 1) := ok.coh.1.monotone (Nat.zero_le _)
    have hB := fun x => (hw x).1.mono (gridPast_mono h00) le_rfl
    have hO := fun s => gridPast_mono h01 _ (ih s)
    have hT := fun P => ord_tests_meas ok (lvθ pr M (i + 1)) (i + 1) P
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret (i + 1))
    refine ordMeas_finset_meas (fun x => ?_) s
    have e1 : {ω : h.Ω | x ∈ h.outAt pr M ω (i + 1)} = {ω | x ∈ h.outAt pr M ω i ∧
        (¬ (h.gdT pr M ω).Light (i + 1)
            (compOf ((h.gdT pr M ω).act (i + 1)) (h.outAt pr M ω i) x) ∨
          ¬ Tests h.R h.rs (lvθ pr M (i + 1)) ω (i + 1)
            (compOf ((h.gdT pr M ω).act (i + 1)) (h.outAt pr M ω i) x))} := by
      ext ω
      exact GraphData.graphs_mem_out_succ _ _ _
    rw [e1]
    exact (ordMeas_graph_meas (D := fun ω => h.gdT pr M ω) hB
      (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) hO (i + 1)).2
      (fun ω P => Tests h.R h.rs (lvθ pr M (i + 1)) ω (i + 1) P) hT x

/-- Being tested at a level `j` before the last is an event of the history at the return `j − 1`.
-/
theorem ord_tst_meas (ok : h.OK lo pr e M) {j : ℕ} (hj : j < lvJ pr M + 500)
    (P : Finset (TileIndex h.N₁ h.N₂)) :
    MeasurableSet[gridPast (h.R.ret (j - 1))] {ω | h.Tst pr M ω j P} := by
  have hw := ok.warmData.1
  have h00 : h.R.ret 0 ≤ h.R.ret (j - 1) := ok.coh.1.monotone (Nat.zero_le _)
  have hB := fun x => (hw x).1.mono (gridPast_mono h00) le_rfl
  have hO := ord_out_meas (pr := pr) (M := M) ok (j - 1)
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret (j - 1))
  have e1 : {ω : h.Ω | h.Tst pr M ω j P} = {ω | P ∈ comps ((h.gdT pr M ω).act j)
      (h.outAt pr M ω (j - 1)) ∧ (h.gdT pr M ω).Light j P} := by
    ext ω
    exact and_congr Iff.rfl (forall_prop_of_true hj)
  rw [e1]
  exact (ordMeas_graph_meas (D := fun ω => h.gdT pr M ω) hB
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) hO j).1 P

/-- The `M²` neighbourhood of the residual cells is a function of the warm history. -/
theorem ord_nb_meas (ok : h.OK lo pr e M) (P : Finset (TileIndex h.N₁ h.N₂))
    (s : Finset (Site h.L)) : MeasurableSet[gridPast (h.R.ret 0)] {ω | h.nb M ω P = s} := by
  classical
  have hs := ord_supp_meas ok P
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  exact ordMeas_param_meas hs (p := fun t _ => (Finset.univ.filter fun x : Site h.L =>
    ∃ z ∈ t, (torusDist x z : ℝ) ≤ M ^ 2) = s) fun _ => MeasurableSet.const _

/-- The floors of the path spaces at the return `j` are an event of the history there. -/
theorem ord_floor_meas (ok : h.OK lo pr e M) {j : ℕ} (hj : j < lvJ pr M + 500) :
    MeasurableSet[gridPast (h.R.ret j)] {ω | h.OrdFloor lo pr M j ω} := by
  classical
  obtain ⟨Ng, hH⟩ := ok.hyps
  have hle : h.R.ret (j - 1) ≤ h.R.ret j := ok.coh.1.monotone (Nat.sub_le j 1)
  have h0 : h.R.ret 0 ≤ h.R.ret j := ok.coh.1.monotone (Nat.zero_le j)
  have hG := ord_datG_meas h.R ok.coh _ _ _ _ _ _ hH hle
  have hν := uniform_datAt_meas h.R ok.coh _ _ _ _ _ _ hH hle
  have hT := fun P => gridPast_mono hle _ (ord_tst_meas (pr := pr) (M := M) ok hj P)
  have hN := fun P s => gridPast_mono h0 _ (ord_nb_meas ok P s)
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret j)
  have hB : Measurable fun ω => Rmat (h.dR ω j) * (h.dR ω j).G := by
    refine Measurable.of_eval_matrix _ fun x z => ?_
    simp only [Rmat, diagonal_mul]
    refine Measurable.mul ?_ hG.eval_matrix
    refine Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp ?_)
    exact (Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)).const_mul
      (remVar (h.R.leg (j - 1)).γ ((h.R.leg (j - 1)).t (h.R.ret j - h.R.ret (j - 1))))
  unfold TrnHost.OrdFloor
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun P => ?_
  have imp : ∀ {p q : h.Ω → Prop}, MeasurableSet {ω | p ω} → MeasurableSet {ω | q ω} →
      MeasurableSet {ω | p ω → q ω} := fun hp hq => by
    simp only [imp_iff_not_or, Set.ofPred_or]
    exact hp.compl.union hq
  have h1 : MeasurableSet {ω | ∀ p : Fin (pathLen (cPath pr) pr.C₁ pr.Rs M j) → Site h.L,
      IsShortPath p → (∀ i, p i ∈ h.nb M ω P) → PathSpace (h.dR ω j) p
        (lo.d₁ / 2 * pathLen (cPath pr) pr.C₁ pr.Rs M j) (pr.τ / 200 * tN h.R j / 2)} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun p => imp (MeasurableSet.const _) (imp ?_
      (ord_pathSpace_meas hB p _ _))
    exact ordMeas_param_meas (hN P) (p := fun s _ => ∀ i, p i ∈ s) fun _ => MeasurableSet.const _
  exact imp (hT P) h1

/-! ### The native potential after an earlier node -/

/-- The native potential at a node `k` is a function of the history there. -/
theorem ord_v_meas (ok : h.OK lo pr e M) {k : ℕ} (hk : h.R.ret 0 ≤ k) :
    Measurable[gridPast k] fun ω => h.v ω k := by
  have h0 := ok.warmData.2.1.mono (gridPast_mono hk) le_rfl
  have h1 := tsEvent_gridX_measurable (l := h.L) (Ωs := h.Ωs) (h.R.leg 0).g (h.R.leg 0).γ
    (le_refl k)
  have h2 := tsEvent_gridX_measurable (l := h.L) (Ωs := h.Ωs) (h.R.leg 0).g (h.R.leg 0).γ hk
  let _ : MeasurableSpace h.Ω := gridPast k
  refine Measurable.of_eval fun x => ?_
  exact ((measurable_pi_apply x).comp h0).add ((((measurable_pi_apply x).comp h1).sub
    ((measurable_pi_apply x).comp h2)).div_const _)

/-- The matrix of the native potential at the node `k` less the outstanding residuals after level
`i`. -/
def ordFailMeas_prev (h : TrnHost) (pr : CenPar) (M : ℝ) (i k : ℕ) (ω : h.Ω) :
    Matrix (Site h.L) (Site h.L) ℂ :=
  ctNative h.Y h.u (h.v ω k) - (h.rs ω).Δ (h.outAt pr M ω i)

/-- It is a function of the history at `k ≥ ret i`. -/
theorem ord_prev_meas (ok : h.OK lo pr e M) {i k : ℕ} (hk : h.R.ret i ≤ k) :
    Measurable[gridPast k] (ordFailMeas_prev h pr M i k) := by
  classical
  have h0 : h.R.ret 0 ≤ k := (ok.coh.1.monotone (Nat.zero_le i)).trans hk
  have hv := ord_v_meas ok h0
  have hΔ := fun P => (ord_Δ_meas ok P).mono (gridPast_mono h0) le_rfl
  have hO := fun s => gridPast_mono hk _ (ord_out_meas (pr := pr) (M := M) ok i s)
  let _ : MeasurableSpace h.Ω := gridPast k
  have h1 : Measurable fun ω => (h.rs ω).Δ (h.outAt pr M ω i) := by
    intro t ht
    exact ordMeas_param_meas hO (p := fun s ω => (h.rs ω).Δ s ∈ t) fun s => hΔ s ht
  refine Measurable.of_eval_matrix _ fun x z => ?_
  refine Measurable.sub ?_ h1.eval_matrix
  have h2 : Measurable fun ω : h.Ω => if x = z then h.v ω k x else 0 := by
    split_ifs
    · exact (measurable_pi_apply x).comp hv
    · exact measurable_const
  have h3 : ∀ ω : h.Ω, ctNative h.Y h.u (h.v ω k) x z = (h.Y : ℂ) *
      ((((((hopping h.L).map Complex.re) x z + if x = z then h.v ω k x else 0 : ℝ)) : ℂ) -
        ((h.u : ℂ) • (1 : Matrix (Site h.L) (Site h.L) ℂ)) x z) := fun ω => by
    simp only [ctNative, Sampling.torusHam, Matrix.smul_apply (h.Y : ℂ), Matrix.sub_apply,
      Matrix.add_apply, Matrix.map_apply, diagonal_apply, smul_eq_mul]
  simp only [h3]
  exact (Measurable.sub_const (Complex.measurable_ofReal.comp (h2.const_add _)) _).const_mul _

/-- At the return `i + 1` the reference matrix is `ordFailMeas_prev` at an earlier node `k` plus the
diagonal of the free increment from `k`. -/
theorem ord_ref_inc (hY : h.Y ≠ 0) {ω : h.Ω} {i k kT : ℕ}
    (hnat : ctNative h.Y h.u (h.v ω kT) = h.Href ω i kT + (h.rs ω).Δ (h.outAt pr M ω i)) :
    h.Href ω i kT = ordFailMeas_prev h pr M i k ω + diagonal
      (fun x => (jointXinc (h.R.leg 0).g (h.R.leg 0).γ 1 k kT ω x : ℂ)) := by
  have h1 : ctNative h.Y h.u (h.v ω kT) = ctNative h.Y h.u (h.v ω k) + diagonal
      (fun x => (jointXinc (h.R.leg 0).g (h.R.leg 0).γ 1 k kT ω x : ℂ)) := by
    have hY' : (h.Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
    ext x z
    simp only [ctNative, Sampling.torusHam, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.map_apply, diagonal_apply, smul_eq_mul, jointXinc, CenHost.v]
    split_ifs
    · push_cast
      field_simp
      ring
    · simp
  rw [ordFailMeas_prev, eq_sub_of_add_eq hnat.symm, h1]
  abel

end Host

end Anderson2D.Trans
