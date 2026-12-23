module

public import Anderson2D.Inner.Host
public import Anderson2D.Inner.LowOrder
public import Anderson2D.ListTests.OfFail
public import Anderson2D.Inner.Forest
public import Anderson2D.Inner.OrdFail
public import Anderson2D.Inner.Prune
public import Anderson2D.Sharp.ForestRows

/-!
# The surviving components of the evolution

(33.7) [low:I:5] for every last component, §33.4.
-/

@[expose] public section

noncomputable section

section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native
open scoped Matrix.Norms.L2Operator

namespace Anderson2D.Inner

/-! ### Measurable families of finite sets -/

section Meas

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]

/-- The inverse tests at every site are a measurable event of a measurable family of states and
changes, on a fixed support. -/
private theorem forestGood_inv_meas {d : Ω → RespData L} {Δ : Ω → Matrix (Site L) (Site L) ℂ}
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

omit [NeZero L] [MeasurableSpace Ω] in
/-- The conjunction of two measurable events. -/
private theorem forestGood_and_meas {m : MeasurableSpace Ω} {p q : Ω → Prop}
    (hp : MeasurableSet[m] {ω | p ω}) (hq : MeasurableSet[m] {ω | q ω}) :
    MeasurableSet[m] {ω | p ω ∧ q ω} := by
  rw [Set.ofPred_and]
  exact hp.inter hq

omit [NeZero L] in
/-- An event that depends on a measurable parameter with finitely many values is measurable when it
is so for every fixed value. -/
private theorem forestGood_param_meas {β : Type*} [Countable β] {O : Ω → β}
    (hO : ∀ s, MeasurableSet {ω | O ω = s}) {p : β → Ω → Prop}
    (hp : ∀ s, MeasurableSet {ω | p s ω}) : MeasurableSet {ω | p (O ω) ω} := by
  have e : {ω | p (O ω) ω} = ⋃ s, ({ω | O ω = s} ∩ {ω | p s ω}) := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.iUnion fun s => (hO s).inter (hp s)

/-- A family of finite sets is measurable when the membership of each point is. -/
private theorem forestGood_finset_meas {α : Type*} [Finite α] {O : Ω → Finset α}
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

end Meas

section Graph

variable {α : Type*} [Fintype α]

/-- With fixed edges, thresholds and number of levels, the light components of a measurable set and
the next outstanding set are measurable functions of the costs. -/
private theorem forestGood_graph_meas {Ω : Type*} [MeasurableSpace Ω] {D : Ω → GraphData α}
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
    exact staticSel_meas _ _ _ hB _ s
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
    exact (forestGood_param_meas hm (p := fun m _ => j ≤ (D ω₀).J → ∀ x ∈ P, x ∉ m)
      fun _ => MeasurableSet.const _).inter
        (measurableSet_le (Finset.measurable_sum _ fun x _ => hB x) measurable_const)
  constructor
  · intro P
    refine forestGood_and_meas ?_ (hL P)
    simp only [hf]
    exact forestGood_param_meas hm (p := fun m ω => P ∈ comps (f m) (O ω)) fun m =>
      forestGood_param_meas hO (p := fun X _ => P ∈ comps (f m) X) fun _ => MeasurableSet.const _
  · intro pass hp x
    simp only [hf]
    refine forestGood_param_meas hm (p := fun m ω => x ∈ O ω ∧
      (¬ (D ω).Light j (compOf (f m) (O ω) x) ∨
      ¬ pass ω (compOf (f m) (O ω) x))) fun m => forestGood_param_meas hO (p := fun X ω => x ∈ X ∧
        (¬ (D ω).Light j (compOf (f m) X x) ∨ ¬ pass ω (compOf (f m) X x))) fun X => ?_
    refine forestGood_and_meas (MeasurableSet.const _) ?_
    rw [Set.ofPred_or]
    exact (hL _).compl.union (hp _).compl

end Graph

/-! ### The draws before and after a node -/

section Draws

variable {L n : ℕ} [NeZero L] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The draws of the steps before the node `K` are bounded: an event of the past at `K`. -/
private theorem forestGood_past_meas (K : ℕ) (X : ℝ) :
    MeasurableSet[gridPast K]
      {ω : GridSpace (Site L) n Ωs | ∀ k < K, ∀ x, |drawAt ω k x| ≤ X} := by
  have h1 : ∀ k < K, ∀ x : Site L,
      Measurable[gridPast K] fun ω : GridSpace (Site L) n Ωs => drawAt ω k x := by
    intro k hk x
    by_cases hn : k < n
    · have h2 : Measurable[gridPast K] fun ω : GridSpace (Site L) n Ωs => ω.2.1 ⟨k, hn⟩ :=
        Measurable.of_comap_le (le_sup_of_le_right (le_iSup_of_le (⟨k, hn⟩ : Fin n)
          (le_iSup_of_le hk le_rfl)))
      simp only [drawAt, dite_eq_left hn]
      exact (measurable_pi_apply x).comp h2
    · simp only [drawAt, dite_eq_right hn]
      exact measurable_const
  let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast K
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk => MeasurableSet.iInter fun x =>
    measurableSet_le (continuous_abs.measurable.comp (h1 k hk x)) measurable_const

/-- The draws of the steps from the node `K` on are bounded: an event of the future after `K`. -/
private theorem forestGood_future_meas (K : ℕ) (X : ℝ) :
    MeasurableSet[gridFuture K]
      {ω : GridSpace (Site L) n Ωs | ∀ k, K ≤ k → k < n → ∀ x, |drawAt ω k x| ≤ X} := by
  have h1 : ∀ k, K ≤ k → k < n → ∀ x : Site L,
      Measurable[gridFuture K] fun ω : GridSpace (Site L) n Ωs => drawAt ω k x := by
    intro k hk hn x
    have h2 : Measurable[gridFuture K] fun ω : GridSpace (Site L) n Ωs => ω.2.1 ⟨k, hn⟩ :=
      Measurable.of_comap_le (le_sup_of_le_left (le_sup_of_le_right
        (le_iSup_of_le (⟨k, hn⟩ : Fin n) (le_iSup_of_le hk le_rfl))))
    simp only [drawAt, dite_eq_left hn]
    exact (measurable_pi_apply x).comp h2
  let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridFuture K
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk => MeasurableSet.iInter fun hn =>
    MeasurableSet.iInter fun x =>
      measurableSet_le (continuous_abs.measurable.comp (h1 k hk hn x)) measurable_const

end Draws

/-! ### The events of an evolution along the returns -/

section Host

variable {lo : LowPar} {pr : CenPar} {e M : ℝ} {h : CenHost}

/-- The support of a set of supertiles is a function of the warm history. -/
private theorem forestGood_supp_meas (ok : h.OK lo pr e M) (P : Finset (TileIndex h.N₁ h.N₂))
    (s : Finset (Site h.L)) : MeasurableSet[gridPast (h.R.ret 0)] {ω | (h.rs ω).supp P = s} := by
  classical
  have hw := ok.warmData.1
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  refine forestGood_finset_meas (fun x => ?_) s
  have e1 : {ω : h.Ω | x ∈ (h.rs ω).supp P} = ⋃ A ∈ P, {ω | x ∈ (h.rs ω).cells A} := by
    ext ω
    simp [Resid.supp]
  rw [e1]
  exact Finset.measurableSet_biUnion _ fun A _ =>
    forestGood_param_meas (hw A).2.2.2 (p := fun s _ => x ∈ s) fun _ => MeasurableSet.const _

/-- The change of a set of supertiles is a function of the warm history. -/
private theorem forestGood_change_meas (ok : h.OK lo pr e M) (P : Finset (TileIndex h.N₁ h.N₂)) :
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
private theorem forestGood_tests_meas (ok : h.OK lo pr e M) (θ : ℝ) (j : ℕ)
    (P : Finset (TileIndex h.N₁ h.N₂)) :
    MeasurableSet[gridPast (h.R.ret j)] {ω | Tests h.R h.rs θ ω j P} := by
  obtain ⟨Ng, hH⟩ := ok.hyps
  have hmono := ok.coh.1.monotone
  have h0 : h.R.ret 0 ≤ h.R.ret j := hmono (Nat.zero_le j)
  have hG := Trans.ord_datG_meas h.R ok.coh _ _ _ _ _ _ hH (hmono (Nat.sub_le j 1))
  have hs := fun s => gridPast_mono h0 _ (forestGood_supp_meas ok P s)
  have hΔ := (forestGood_change_meas ok P).mono (gridPast_mono h0) le_rfl
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret j)
  exact forestGood_param_meas hs (p := fun s ω => ∀ x,
    InverseTests (h.R.datAt ω (j - 1) (h.R.ret j)) ((h.rs ω).Δ P) s x
      (Real.exp (5 * θ * tN h.R j)) (Real.exp (-(2 * θ * tN h.R j))))
    fun s => forestGood_inv_meas hG hΔ s _ _

/-- The outstanding set after level `i` is a function of the history at the return `i`. -/
private theorem forestGood_out_meas (ok : h.OK lo pr e M) (i : ℕ)
    (s : Finset (TileIndex h.N₁ h.N₂)) :
    MeasurableSet[gridPast (h.R.ret i)] {ω | h.out pr M ω i = s} := by
  classical
  have hw := ok.warmData.1
  induction i generalizing s with
  | zero =>
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
    refine forestGood_finset_meas (fun x => ?_) s
    have e1 : {ω : h.Ω | x ∈ h.out pr M ω 0} = {ω | 0 < (h.rs ω).B x} := by
      ext ω
      exact GraphData.graphs_mem_out_zero _ _
    rw [e1]
    exact measurableSet_lt measurable_const (hw x).1
  | succ i ih =>
    have h01 : h.R.ret i ≤ h.R.ret (i + 1) := ok.coh.1.monotone (Nat.le_succ i)
    have h00 : h.R.ret 0 ≤ h.R.ret (i + 1) := ok.coh.1.monotone (Nat.zero_le _)
    have hB := fun x => (hw x).1.mono (gridPast_mono h00) le_rfl
    have hO := fun s => gridPast_mono h01 _ (ih s)
    have hT := fun P => forestGood_tests_meas ok pr.τ (i + 1) P
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret (i + 1))
    refine forestGood_finset_meas (fun x => ?_) s
    have e1 : {ω : h.Ω | x ∈ h.out pr M ω (i + 1)} = {ω | x ∈ h.out pr M ω i ∧
        (¬ (h.gd pr M ω).Light (i + 1)
            (compOf ((h.gd pr M ω).act (i + 1)) (h.out pr M ω i) x) ∨
          ¬ Tests h.R h.rs pr.τ ω (i + 1)
            (compOf ((h.gd pr M ω).act (i + 1)) (h.out pr M ω i) x))} := by
      ext ω
      exact GraphData.graphs_mem_out_succ _ _ _
    rw [e1]
    exact (forestGood_graph_meas (D := fun ω => h.gd pr M ω) hB
      (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) hO (i + 1)).2
      (fun ω P => Tests h.R h.rs pr.τ ω (i + 1) P) hT x

/-- Being tested at the level `j` is an event of the history at the return `j − 1`. -/
private theorem forestGood_elig_meas (ok : h.OK lo pr e M) (j : ℕ)
    (P : Finset (TileIndex h.N₁ h.N₂)) :
    MeasurableSet[gridPast (h.R.ret (j - 1))]
      {ω | (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P} := by
  have hw := ok.warmData.1
  have h00 : h.R.ret 0 ≤ h.R.ret (j - 1) := ok.coh.1.monotone (Nat.zero_le _)
  have hB := fun x => (hw x).1.mono (gridPast_mono h00) le_rfl
  have hO := forestGood_out_meas (pr := pr) (M := M) ok (j - 1)
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret (j - 1))
  exact (forestGood_graph_meas (D := fun ω => h.gd pr M ω) hB
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) hO j).1 P

/-- The native potential at a node `k` is a function of the history there. -/
private theorem forestGood_native_meas (ok : h.OK lo pr e M) {k : ℕ} (hk : h.R.ret 0 ≤ k) :
    Measurable[gridPast k] fun ω => h.v ω k := by
  have h0 := ok.warmData.2.1.mono (gridPast_mono hk) le_rfl
  have h1 := PathWarm.tsEvent_gridX_measurable (l := h.L) (Ωs := h.Ωs) (h.R.leg 0).g (h.R.leg 0).γ
    (le_refl k)
  have h2 := PathWarm.tsEvent_gridX_measurable (l := h.L) (Ωs := h.Ωs) (h.R.leg 0).g (h.R.leg 0).γ
    hk
  let _ : MeasurableSpace h.Ω := gridPast k
  refine Measurable.of_eval fun x => ?_
  exact ((measurable_pi_apply x).comp h0).add ((((measurable_pi_apply x).comp h1).sub
    ((measurable_pi_apply x).comp h2)).div_const _)

/-- The protected lists and the native displacement at the return `j` are an event of the history
there. -/
private theorem forestGood_ord_meas (ok : h.OK lo pr e M) (j : ℕ) :
    MeasurableSet[gridPast (h.R.ret j)] {ω | h.OrdGood pr M j ω} := by
  classical
  obtain ⟨Ng, hH⟩ := ok.hyps
  have hle : h.R.ret (j - 1) ≤ h.R.ret j := ok.coh.1.monotone (Nat.sub_le j 1)
  have h0 : h.R.ret 0 ≤ h.R.ret j := ok.coh.1.monotone (Nat.zero_le j)
  have hG := Trans.ord_datG_meas h.R ok.coh _ _ _ _ _ _ hH hle
  have hν := uniform_datAt_meas h.R ok.coh _ _ _ _ _ _ hH hle
  have hT := fun P => gridPast_mono hle _ (forestGood_elig_meas (pr := pr) (M := M) ok j P)
  have hS := fun P s => gridPast_mono h0 _ (forestGood_supp_meas ok P s)
  have hv0 := ok.warmData.2.1.mono (gridPast_mono h0) le_rfl
  have hv : ∀ k, h.R.ret 0 ≤ k → k ≤ h.R.ret j →
      Measurable[gridPast (h.R.ret j)] fun ω => h.v ω k := fun k h1 h2 =>
    (forestGood_native_meas ok h1).mono (gridPast_mono h2) le_rfl
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret j)
  have hB : Measurable fun ω => Rmat (h.R.datAt ω (j - 1) (h.R.ret j)) *
      (h.R.datAt ω (j - 1) (h.R.ret j)).G := by
    refine Measurable.of_eval_matrix _ fun x z => ?_
    simp only [Rmat, diagonal_mul]
    refine Measurable.mul ?_ hG.eval_matrix
    refine Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp ?_)
    exact (Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)).const_mul
      (remVar (h.R.leg (j - 1)).γ ((h.R.leg (j - 1)).t (h.R.ret j - h.R.ret (j - 1))))
  have imp : ∀ {p q : h.Ω → Prop}, MeasurableSet {ω | p ω} → MeasurableSet {ω | q ω} →
      MeasurableSet {ω | p ω → q ω} := fun hp hq => by
    simp only [imp_iff_not_or, Set.ofPred_or]
    exact hp.compl.union hq
  have hL : ∀ (D : List (ℤ × ℤ)) (lam : ℝ),
      MeasurableSet {ω | ListSpace (h.R.datAt ω (j - 1) (h.R.ret j)) D lam} := by
    intro D lam
    have h1 := Trans.ord_pathSpace_meas hB (fun i : Fin D.length => toSite h.L (D.get i))
      ((1 - 1 / 100) * (D.length : ℝ)) lam
    have h2 : Finset.univ.image (fun i : Fin D.length => toSite h.L (D.get i)) = listSet h.L D := by
      ext z
      simp only [listSet, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, List.get_mem D i, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨i, rfl⟩ := List.get_of_mem hw
        exact ⟨i, rfl⟩
    unfold Trans.PathSpace at h1
    rw [h2] at h1
    exact h1
  unfold CenHost.OrdGood
  refine forestGood_and_meas ?_ ?_
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun P => ?_
    have h1 : MeasurableSet {ω | ∀ (root : ℤ × ℤ) (D : List (ℤ × ℤ)),
        toSite h.L root ∈ (h.rs ω).supp P →
        IsListFrom root (listCount (pr.τ / 200) pr.C₁ pr.Rs M j) (h.step M) (listBlock M) D →
        ListSpace (h.R.datAt ω (j - 1) (h.R.ret j)) D (pr.τ / 200 * tN h.R j / 2)} := by
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun root => MeasurableSet.iInter fun D => ?_
      have h2 := imp (forestGood_param_meas (hS P) (p := fun s _ => toSite h.L root ∈ s)
        fun _ => MeasurableSet.const _) (imp (MeasurableSet.const (IsListFrom root
          (listCount (pr.τ / 200) pr.C₁ pr.Rs M j) (h.step M) (listBlock M) D))
          (hL D (pr.τ / 200 * tN h.R j / 2)))
      simpa only [Set.ofPred_forall] using h2
    have h3 := imp (hT P) h1
    simpa only [Set.ofPred_forall] using h3
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun h1 => MeasurableSet.iInter
      fun h2 => MeasurableSet.iInter fun x => measurableSet_le ?_ measurable_const
    exact continuous_abs.measurable.comp (((measurable_pi_apply x).comp (hv k h1 h2)).sub
      ((measurable_pi_apply x).comp hv0))

end Host

/-! ### The scalar rows -/

/-- The constant of the pruning rows: the ranges of `K, p`, the weight and the charged cost. -/
def forestGood_C (lo : LowPar) (pr : CenPar) : ℝ :=
  max (lo.Cq + 1) (max (332 / lo.a₁) (664 * 10 ^ 6 / pr.τ))

/-- The scalar rows of the forest iteration and of the pruning at one point of the constants. -/
structure ForestGood_Row (lo : LowPar) (pr : CenPar) (M : ℝ) : Prop where
  /-- The rows of the joint estimate of one ordinary level. -/
  ho : OrdFail_Row lo 0 pr M
  /-- The rate of the moment of the costs is positive. -/
  ha₁ : 0 < lo.a₁
  /-- The range of the roots. -/
  hCq : 1 ≤ lo.Cq
  /-- The exponent of the polynomial sizes. -/
  hD₂ : 10 ≤ lo.D₂
  /-- The rate constant of the supertiles is positive. -/
  hD₁ : 0 < pr.D₁
  /-- The ratio of the level times. -/
  hRs : 4 ≤ pr.Rs
  /-- `log M` against `τ`. -/
  hlogτ : 2 * 10 ^ 6 / pr.τ ≤ Real.log M
  /-- `M` against the size of a surviving component. -/
  hMD : 996 * (lo.Cq + 1) / pr.D₁ ≤ M
  /-- `H₃` covers the weight. -/
  hH₃a : 332 / lo.a₁ ≤ pr.H₃
  /-- `H₃` covers the number of supertiles. -/
  hH₃D : 332 / pr.D₁ ≤ pr.H₃
  /-- `H₃` covers the charged cost. -/
  hH₃τ : 664 * 10 ^ 6 / pr.τ ≤ pr.H₃
  /-- The number of ordinary levels against `log M`. -/
  hJle : (pr.J M : ℝ) ≤ 1 + Real.log M / Real.log pr.Rs
  /-- The first list is nonempty. -/
  hn1 : 1 ≤ listCount (pr.τ / 200) pr.C₁ pr.Rs M 1
  /-- The rate of the independent step. -/
  hlam : 24 * Real.log 6 ≤ pr.D₁ * Real.log M ∧
    2 * walkConst ^ 2 * Real.exp (-(pr.D₁ * Real.log M / 4)) ≤ 1
  /-- The sum of the ratios of the times to the thresholds. -/
  hsum : (∑ i ∈ Finset.Ico 1 (pr.J M), levelTime pr.C₁ pr.Rs M (i + 1) /
      ((Real.log M)⁻¹ ^ 2 * cenU (pr.τ / 200) pr.C₁ pr.Rs M i)) +
    lastTime M / ((Real.log M)⁻¹ ^ 2 * cenU (pr.τ / 200) pr.C₁ pr.Rs M (pr.J M)) ≤
      lo.a₁ / 268
  /-- The next time against the scale of a level. -/
  hnext : ∀ i ∈ Finset.Ico 1 (pr.J M),
    levelTime pr.C₁ pr.Rs M (i + 1) ≤ pr.τ / (2 * 10 ^ 6) / 268 * pr.Tk M i
  /-- The last time against the scale of the last level. -/
  hlast : lastTime M ≤ pr.τ / (2 * 10 ^ 6) / 268 * pr.Tk M (pr.J M)
  /-- The rows of the pruning. -/
  hprune : ∀ K p : ℝ, CenRange (forestGood_C lo pr) M K p → ∃ μ : ℝ,
    (∀ j, 1 ≤ j → j ≤ pr.J M → 0 < pr.Tk M j ∧
      cenU (pr.τ / 200) pr.C₁ pr.Rs M j ≤ μ * pr.Tk M j) ∧
    (1 - (Real.log M)⁻¹ ^ 2)⁻¹ ^ pr.J M * (μ * (forestGood_C lo pr * p)) ≤
      M * dPow M (-(35 / 100000)) ∧
    (∀ j, 1 ≤ j → j ≤ pr.J M →
      forestGood_C lo pr * p / ((Real.log M)⁻¹ ^ 2 * cenU (pr.τ / 200) pr.C₁ pr.Rs M j) +
        forestGood_C lo pr * p / pr.Tk M j ≤
          M * dPow M (-(74 / 100000)) / levelTime pr.C₁ pr.Rs M j) ∧
    forestGood_C lo pr * p /
        ((Real.log M)⁻¹ ^ 2 * cenU (pr.τ / 200) pr.C₁ pr.Rs M (pr.J M)) +
      forestGood_C lo pr * p / pr.Tk M (pr.J M) ≤ dPow M (73 / 1000000)

/-- The rows do not read the guard of the low data. -/
theorem forestGood_row_warm {lo : LowPar} {pr : CenPar} {M : ℝ} (hr : ForestGood_Row lo pr M)
    (kt c H₂ : ℝ) : ForestGood_Row (lo.warm kt c H₂) pr M :=
  { hr with ho := ordFail_row_warm hr.ho kt c H₂ }

/-- `D^x = M^{x/10^4}` for `M ≥ 0`. -/
private theorem forestGood_dPow {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM]
  congr 1
  ring

/-- The first level time constant is at least `4000`. -/
private theorem forestGood_C₁ {lo : LowPar} {pr : CenPar} {M : ℝ} (hr : ForestGood_Row lo pr M) :
    4000 ≤ pr.C₁ := by
  have h1 := hr.ho.hC₁
  have h2 := hr.hD₂
  linarith

/-- The list of an ordinary level is nonempty. -/
private theorem forestGood_len {lo : LowPar} {pr : CenPar} {M : ℝ} (hr : ForestGood_Row lo pr M)
    (j : ℕ) : 1 ≤ listLen (pr.τ / 200) pr.C₁ pr.Rs M j := by
  have hM := hr.ho.h32
  have hΛ := hr.ho.hlog
  have hRs := hr.hRs
  have hτ := hr.ho.hτ
  have hC : 0 ≤ pr.C₁ := by linarith [forestGood_C₁ hr]
  have h1 : 1 ≤ listCount (pr.τ / 200) pr.C₁ pr.Rs M j := by
    refine hr.hn1.trans (Nat.floor_mono ?_)
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
    unfold levelTime
    rw [Nat.sub_self, pow_zero]
    exact mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (mul_nonneg hC (by linarith))
  have h2 : 1 ≤ listBlock M := by
    refine Nat.le_floor ?_
    rw [forestGood_dPow (by linarith), Nat.cast_one]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  exact Nat.mul_pos h1 h2

/-- The scale of an ordinary level is at least `C₁ log M`. -/
private theorem forestGood_scale {lo : LowPar} {pr : CenPar} {M : ℝ} (hr : ForestGood_Row lo pr M)
    (j : ℕ) : pr.C₁ * Real.log M ≤ pr.Tk M j ∧ 0 < pr.Tk M j := by
  have hC := forestGood_C₁ hr
  have hΛ := hr.ho.hlog
  have hRs := hr.hRs
  have h1 : pr.C₁ * Real.log M ≤ levelTime pr.C₁ pr.Rs M j :=
    le_mul_of_one_le_right (mul_nonneg (by linarith) (by linarith)) (one_le_pow₀ (by linarith))
  have h2 : (1 : ℝ) ≤ listLen (pr.τ / 200) pr.C₁ pr.Rs M j := by
    exact_mod_cast forestGood_len hr j
  have h3 : 0 < pr.C₁ * Real.log M := mul_pos (by linarith) (by linarith)
  have h4 : pr.C₁ * Real.log M ≤ pr.Tk M j :=
    h1.trans (le_mul_of_one_le_right (h3.le.trans h1) h2)
  exact ⟨h4, h3.trans_le h4⟩

/-- The threshold of an ordinary level is positive. -/
private theorem forestGood_thr {lo : LowPar} {pr : CenPar} {M : ℝ} (hr : ForestGood_Row lo pr M)
    (j : ℕ) : 0 < cenU (pr.τ / 200) pr.C₁ pr.Rs M j := by
  have hM := hr.ho.h32
  have h1 : (0 : ℝ) < listLen (pr.τ / 200) pr.C₁ pr.Rs M j := by
    exact_mod_cast forestGood_len hr j
  have h2 : ∀ x : ℝ, 0 < dPow M x := fun x => by
    rw [forestGood_dPow (by linarith)]
    exact Real.rpow_pos_of_pos (by linarith) _
  unfold cenU
  refine mul_pos h1 ?_
  split_ifs
  · exact h2 _
  · exact h2 _

/-- The premises of the forest iteration on the times `T_j`, the thresholds and the scales. -/
private theorem forestGood_hrow {lo : LowPar} {pr : CenPar} {M : ℝ} (hr : ForestGood_Row lo pr M)
    (T : ℕ → ℝ) (hT : ∀ j, 1 ≤ j → j ≤ pr.J M → T j = levelTime pr.C₁ pr.Rs M j)
    (hT' : T (pr.J M + 1) = lastTime M) :
    268 * ((∑ j ∈ Finset.Icc 1 (pr.J M), T (j + 1) /
          ((Real.log M)⁻¹ ^ 2 * cenU (pr.τ / 200) pr.C₁ pr.Rs M j)) +
        ∑ j ∈ Finset.Ioc (pr.J M) (pr.J M), T (j + 1) / cenU (pr.τ / 200) pr.C₁ pr.Rs M j) ≤
        lo.a₁ ∧
      ∀ j, 1 ≤ j → j ≤ pr.J M → 268 * T (j + 1) ≤ pr.τ / (2 * 10 ^ 6) * pr.Tk M j := by
  have hJ : 2 ≤ pr.J M := hr.ho.hJ
  have hnext : ∀ j, 1 ≤ j → j < pr.J M → T (j + 1) = levelTime pr.C₁ pr.Rs M (j + 1) :=
    fun j _ h2 => hT (j + 1) (by omega) h2
  refine ⟨?_, fun j h1 h2 => ?_⟩
  · rw [Finset.Ioc_self, Finset.sum_empty, add_zero, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ pr.J M), hT']
    rw [Finset.sum_congr rfl fun j hj => by
      rw [hnext j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2]]
    linarith [hr.hsum]
  · rcases h2.lt_or_eq with h | h
    · rw [hnext j h1 h]
      linarith [hr.hnext j (Finset.mem_Ico.2 ⟨h1, h⟩)]
    · rw [h, hT']
      linarith [hr.hlast]

/-- The rows of the forest iteration and of the pruning hold in the order of the constants. -/
theorem forestGood_row_order (lo : LowPar) (hlo : lo.OK) :
    InOrder fun pr _ M => ForestGood_Row lo pr M := by
  have ho := ordFail_row_order lo hlo fun _ _ => 0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCq, -, ha₁, hD₂, -⟩ := hlo
  have own : InOrder fun pr _ M => OrdFail_Row lo 0 pr M → ForestGood_Row lo pr M := by
    unfold InOrder
    refine Eventually.of_forall fun k => Eventually.of_forall fun H₁ => ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    refine Eventually.of_forall fun α => Eventually.of_forall fun H₂ =>
      Eventually.of_forall fun Hs => ?_
    filter_upwards [eventually_ge_atTop (4000 : ℝ)] with C₁ hC₁
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with D₁ hD₁
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with Rs hRs
    refine Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ => ?_
    filter_upwards [eventually_ge_atTop (332 / lo.a₁), eventually_ge_atTop (332 / D₁),
      eventually_ge_atTop (664 * 10 ^ 6 / τ)] with H₃ h3a h3D h3τ e _
    refine Eventually.of_forall fun cv => Eventually.of_forall fun AF =>
      Eventually.of_forall fun N0 => ?_
    have hε : 0 < τ / 200 := by positivity
    have hC0 : (0 : ℝ) < C₁ := by linarith
    have hR1 : (1 : ℝ) < Rs := by linarith
    have hδ : 0 < min (lo.a₁ / 268) (τ / (2 * 10 ^ 6) / 268) :=
      lt_min (by positivity) (by positivity)
    have hC : 1 ≤ max (lo.Cq + 1) (max (332 / lo.a₁) (664 * 10 ^ 6 / τ)) :=
      le_max_of_le_left (by linarith)
    filter_upwards [cen_schedule_eventually hε hC0 hR1, cen_forest_rows hε hC0 hR1 hδ,
      inner_prune_rows hε (by linarith : 1 < C₁) hR1 hC,
      eventually_ge_atTop (996 * (lo.Cq + 1) / D₁),
      Real.tendsto_log_atTop.eventually_ge_atTop (2 * 10 ^ 6 / τ),
      (Real.tendsto_log_atTop.const_mul_atTop hD₁).eventually_ge_atTop
        (max (24 * Real.log 6) (4 * Real.log (2 * walkConst ^ 2)))] with M hs hf hp hMD hlogτ hlam
    intro hoM
    obtain ⟨-, hJle, hn1, -⟩ := hs
    obtain ⟨hsum, hnext, hlast, -, -⟩ := hf
    have hw : 0 < 2 * walkConst ^ 2 := by
      have := walkConst_bounds.1
      positivity
    have hexp : 2 * walkConst ^ 2 * Real.exp (-(D₁ * Real.log M / 4)) ≤ 1 := by
      have h1 : Real.log (2 * walkConst ^ 2) ≤ D₁ * Real.log M / 4 := by
        linarith [le_trans (le_max_right _ _) hlam]
      have h2 : 2 * walkConst ^ 2 ≤ Real.exp (D₁ * Real.log M / 4) :=
        (Real.log_le_iff_le_exp hw).1 h1
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact h2
    have hΛ : 0 < Real.log M := lt_of_lt_of_le one_pos hoM.hlog
    have hRs4 : 4 ≤ Rs := hRs
    have hpos : ∀ i, 1 ≤ i → 0 < levelTime C₁ Rs M i * (listLen (τ / 200) C₁ Rs M i : ℝ) := by
      intro i hi
      have h1 : 0 < levelTime C₁ Rs M i := by
        unfold levelTime
        exact mul_pos (mul_pos hC0 hΛ) (pow_pos (by linarith) _)
      have h2 : 1 ≤ listCount (τ / 200) C₁ Rs M i := by
        refine hn1.trans (Nat.floor_mono ?_)
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hε.le) (by norm_num)
        unfold levelTime
        rw [Nat.sub_self, pow_zero]
        exact mul_le_mul_of_nonneg_left (one_le_pow₀ hR1.le) (mul_nonneg hC0.le hΛ.le)
      have h3 : 1 ≤ listBlock M := by
        refine Nat.le_floor ?_
        rw [forestGood_dPow (by linarith [hoM.h32]), Nat.cast_one]
        exact Real.one_le_rpow (by linarith [hoM.h32]) (by norm_num)
      have h4 : (0 : ℝ) < listLen (τ / 200) C₁ Rs M i := by
        exact_mod_cast Nat.mul_pos h2 h3
      exact mul_pos h1 h4
    have hJ : 1 ≤ cenJ C₁ Rs M := le_trans one_le_two hoM.hJ
    refine ⟨hoM, ha₁, hCq, hD₂, hD₁, hRs, hlogτ, hMD, h3a, h3D, h3τ, hJle, hn1,
      ⟨(le_max_left _ _).trans hlam, hexp⟩, hsum.trans (min_le_left _ _), fun i hi => ?_, ?_, hp⟩
    · exact (div_le_iff₀ (hpos i (Finset.mem_Ico.1 hi).1)).1 ((hnext i hi).trans (min_le_right _ _))
    · exact (div_le_iff₀ (hpos _ hJ)).1 (hlast.trans (min_le_right _ _))
  exact (ho.and own).mono fun _ _ _ h => h.2 h.1

/-! ### The graphs of the evolution -/

section Geometry

variable {lo : LowPar} {pr : CenPar} {e M : ℝ} {h : CenHost}

/-- The node times increase. -/
private theorem forestGood_times (ok : h.OK lo pr e M) : Monotone (tN h.R) :=
  fun _ _ hab => gridTime_mono _ (ok.coh.1.monotone hab)

/-- Every node time is at least `log M`. -/
private theorem forestGood_time_pos (ok : h.OK lo pr e M) (j : ℕ) : Real.log M ≤ tN h.R j :=
  ok.start.1.trans (forestGood_times ok (Nat.zero_le j))

/-- From the second level on the node times are at least `4C₁ log M`. -/
private theorem forestGood_time_two (hr : ForestGood_Row lo pr M) (ok : h.OK lo pr e M) {j : ℕ}
    (hj : 2 ≤ j) : 4 * pr.C₁ * Real.log M ≤ tN h.R j := by
  have hC := forestGood_C₁ hr
  have hΛ := hr.ho.hlog
  refine le_trans ?_ (forestGood_times ok hj)
  rw [ok.nodes.1 2 (by norm_num) hr.ho.hJ]
  unfold levelTime
  rw [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, mul_assoc,
    mul_comm (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left hr.hRs (mul_nonneg (by linarith) (by linarith))

/-- The side of a supertile against the edge length of a time `T ≥ 4C₁ log M`. -/
private theorem forestGood_side (hr : ForestGood_Row lo pr M) {T : ℝ}
    (hT : 4 * pr.C₁ * Real.log M ≤ T) :
    12 * (M ^ (30 * pr.C₁) * Real.log M ^ 2) ≤ Real.exp (10 * T) := by
  have hC := forestGood_C₁ hr
  have hM := hr.ho.h32
  have hM0 : 0 < M := by linarith
  have hΛ := hr.ho.hlog
  have h1 : 12 * Real.log M ^ 2 ≤ Real.exp (Real.log M * (10 * pr.C₁)) := by
    have h2 : Real.log M ≤ M := Real.log_le_self hM0.le
    have h3 : Real.log M ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    have h4 : 12 * M ^ 2 ≤ M ^ 4 := by
      have : 12 ≤ M ^ 2 := by nlinarith
      nlinarith [sq_nonneg M]
    have h5 : M ^ 4 ≤ Real.exp (Real.log M * (10 * pr.C₁)) := by
      rw [← Real.rpow_def_of_pos hM0, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      push_cast
      linarith
    linarith
  rw [Real.rpow_def_of_pos hM0, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- The static edges and the actual edges increase with the level, and agree at the first. -/
private theorem forestGood_static (hr : ForestGood_Row lo pr M) (ok : h.OK lo pr e M) :
    (∀ j, 1 ≤ j → h.Gs j ≤ h.Gs (j + 1)) ∧ (∀ j, 1 ≤ j → h.Ga j ≤ h.Ga (j + 1)) ∧
      h.Gs 1 = h.Ga 1 := by
  have h1 : h.Gs 1 = h.Ga 1 := by
    ext A A'
    rw [(ok.first A A').1, (ok.first A A').2]
  have hnear : ∀ {s s' : ℝ} {A A'}, s ≤ s' → h.Near s A A' → h.Near s' A A' := by
    rintro s s' A A' hs ⟨x, z, hx, hz, hd⟩
    exact ⟨x, z, hx, hz, hd.trans hs⟩
  have hT0 : ∀ j, 0 ≤ tN h.R j := fun j =>
    (zero_le_one.trans hr.ho.hlog).trans (forestGood_time_pos ok j)
  have h12 : ∀ A A' : TileIndex h.N₁ h.N₂, A ≠ A' → indexDist A A' ≤ 5 →
      h.Near (Real.exp (10 * tN h.R 2)) A A' := by
    intro A A' _ hd
    obtain ⟨x, hx⟩ := ok.onto A
    obtain ⟨z, hz⟩ := ok.onto A'
    refine ⟨x, z, hx, hz, (ok.tiles A A' x z hx hz).2.trans ?_⟩
    have h2 := forestGood_side hr (forestGood_time_two hr ok le_rfl)
    have h3 : (indexDist A A' : ℝ) ≤ 5 := by exact_mod_cast hd
    have h4 : 0 ≤ M ^ (30 * pr.C₁) * Real.log M ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (by linarith [hr.ho.h32]) _) (sq_nonneg _)
    nlinarith
  have hstep : ∀ j, 2 ≤ j → ∀ c : ℝ, 0 ≤ c → Real.exp (c * tN h.R j) ≤
      Real.exp (c * tN h.R (j + 1)) := fun j _ c hc =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (forestGood_times ok (Nat.le_succ j)) hc)
  refine ⟨fun j hj A A' hA => ?_, fun j hj A A' hA => ?_, h1⟩
  · rcases hj.eq_or_lt with rfl | hj
    · obtain ⟨hne, hd⟩ := (ok.first A A').1.1 hA
      refine (ok.edges 2 le_rfl A A').1.2 ⟨hne, hnear ?_ (h12 A A' hne hd)⟩
      exact Real.exp_le_exp.2 (by linarith [hT0 2])
    · obtain ⟨hne, hN⟩ := (ok.edges j hj A A').1.1 hA
      exact (ok.edges (j + 1) (by omega) A A').1.2 ⟨hne, hnear (hstep j hj 11 (by norm_num)) hN⟩
  · rcases hj.eq_or_lt with rfl | hj
    · obtain ⟨hne, hd⟩ := (ok.first A A').2.1 hA
      exact (ok.edges 2 le_rfl A A').2.2 ⟨hne, h12 A A' hne hd⟩
    · obtain ⟨hne, hN⟩ := (ok.edges j hj A A').2.1 hA
      exact (ok.edges (j + 1) (by omega) A A').2.2 ⟨hne, hnear (hstep j hj 10 (by norm_num)) hN⟩

/-- The actual graphs with the marked edges increase with the level. -/
private theorem forestGood_act_mono (hr : ForestGood_Row lo pr M) (ok : h.OK lo pr e M) (ω : h.Ω)
    (j : ℕ) (hj : 1 ≤ j) : (h.gd pr M ω).act j ≤ (h.gd pr M ω).act (j + 1) := by
  obtain ⟨hs, ha, -⟩ := forestGood_static hr ok
  intro x y hxy
  rcases hxy with h1 | ⟨h1, h2, h3⟩
  · exact Or.inl (ha j hj h1)
  · exact Or.inr ⟨hs j hj h1, h2, h3⟩

/-- An edge at the first level joins supertiles at grid distance at most `5`. -/
private theorem forestGood_act_one (ok : h.OK lo pr e M) (ω : h.Ω)
    (A A' : TileIndex h.N₁ h.N₂) (hA : ((h.gd pr M ω).act 1).Adj A A') : indexDist A A' ≤ 5 := by
  rcases hA with h1 | ⟨h1, -⟩
  · exact ((ok.first A A').2.1 h1).2
  · exact ((ok.first A A').1.1 h1).2

/-- An edge at the level `j + 1` costs at most `67T_{j+1}`. -/
private theorem forestGood_edge (hr : ForestGood_Row lo pr M) (ok : h.OK lo pr e M) (ω : h.Ω)
    (j : ℕ) (hj : 1 ≤ j) (A A' : TileIndex h.N₁ h.N₂)
    (hA : ((h.gd pr M ω).act (j + 1)).Adj A A') : edgeCost A A' ≤ 67 * tN h.R (j + 1) := by
  have hM := hr.ho.h32
  have hT : 12 ≤ tN h.R (j + 1) := by
    refine le_trans ?_ (forestGood_time_pos ok (j + 1))
    refine le_trans ?_ hr.hlogτ
    rw [le_div_iff₀ hr.ho.hτ]
    linarith [hr.ho.hτ']
  set T := tN h.R (j + 1) with hTdef
  have hN : h.Near (Real.exp (11 * T)) A A' := by
    rcases hA with h1 | ⟨h1, -⟩
    · obtain ⟨x, z, hx, hz, hd⟩ := ((ok.edges (j + 1) (by omega) A A').2.1 h1).2
      exact ⟨x, z, hx, hz, hd.trans (Real.exp_le_exp.2 (by linarith))⟩
    · exact ((ok.edges (j + 1) (by omega) A A').1.1 h1).2
  obtain ⟨x, z, hx, hz, hd⟩ := hN
  have hσ : 1 ≤ M ^ (30 * pr.C₁) * Real.log M ^ 2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith)
      (by linarith [forestGood_C₁ hr])) (one_le_pow₀ hr.ho.hlog)
  have h1 := ((ok.tiles A A' x z hx hz).1).trans hd
  have hE : 1 ≤ Real.exp (11 * T) := Real.one_le_exp (by linarith)
  have h2 : (indexDist A A' : ℝ) ≤ 1 + Real.exp (11 * T) := by
    by_cases hd1 : (1 : ℝ) ≤ indexDist A A'
    · have := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ indexDist A A' - 1) hσ
      linarith
    · linarith
  have h3 : Real.log (1 + indexDist A A') ≤ Real.log 3 + 11 * T := by
    rw [← Real.log_exp (11 * T), ← Real.log_mul (by norm_num) (Real.exp_pos _).ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have h4 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  unfold edgeCost
  linarith

/-- A surviving component of polynomial size has no more static edges than the actual ones. -/
private theorem forestGood_geo (hr : ForestGood_Row lo pr M) (ok : h.OK lo pr e M) (ω : h.Ω)
    (S : Finset (TileIndex h.N₁ h.N₂))
    (hS : (S.card : ℝ) ≤ 332 / pr.D₁ * ((lo.Cq + 1) * M)) : GeoOn (h.gd pr M ω) S := by
  intro j hj2 _ x y hxy hreach
  have hM := hr.ho.h32
  have hM0 : 0 < M := by linarith
  have hΛ := hr.ho.hlog
  have hC := forestGood_C₁ hr
  set T := tN h.R j with hTdef
  set σ := M ^ (30 * pr.C₁) * Real.log M ^ 2 with hσdef
  have hT : 4 * pr.C₁ * Real.log M ≤ T := forestGood_time_two hr ok hj2
  have hσE : 12 * σ ≤ Real.exp (10 * T) := forestGood_side hr hT
  have hσ0 : 0 ≤ σ := mul_nonneg (Real.rpow_nonneg hM0.le _) (sq_nonneg _)
  have walk : ∀ (u v : (S : Set (TileIndex h.N₁ h.N₂)))
      (w : ((h.Ga j).induce (S : Set (TileIndex h.N₁ h.N₂))).Walk u v) (a : Site h.L),
      h.tile a = u.val → ∃ b, h.tile b = v.val ∧
        (torusDist a b : ℝ) ≤ w.length * (Real.exp (10 * T) + 2 * σ) := by
    intro u v w
    induction w with
    | nil => intro a ha; exact ⟨a, ha, by simp [torusDist_self]⟩
    | @cons u u' v hadj w ih =>
      intro a ha
      obtain ⟨x1, z1, hx1, hz1, hd⟩ := ((ok.edges j hj2 u.val u'.val).2.1 hadj).2
      have h1 : (torusDist a x1 : ℝ) ≤ 2 * σ := by
        have h2 := (ok.tiles u.val u.val a x1 ha hx1).2
        have h0 : indexDist u.val u.val = 0 := by simp [indexDist, cyclicDist]
        rw [h0, Nat.cast_zero, zero_add, mul_one] at h2
        exact h2
      obtain ⟨b, hb, hd'⟩ := ih z1 hz1
      refine ⟨b, hb, ?_⟩
      have t1 := transferSquares_torusDist_triangle a x1 b
      have t2 := transferSquares_torusDist_triangle x1 z1 b
      have t3 : (torusDist a b : ℝ) ≤ torusDist a x1 + torusDist x1 z1 + torusDist z1 b := by
        exact_mod_cast (by omega :
          torusDist a b ≤ torusDist a x1 + torusDist x1 z1 + torusDist z1 b)
      rw [SimpleGraph.Walk.length_cons]
      push_cast
      linarith
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hlen : (p.length : ℝ) ≤ S.card := by
    have := hp.length_lt_natCard
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at this
    exact_mod_cast this.le
  obtain ⟨a, ha⟩ := ok.onto x.val
  obtain ⟨b, hb, hd⟩ := walk x y p a ha
  refine (ok.edges j hj2 x.val y.val).1.2 ⟨fun hc => hxy (Subtype.ext hc), a, b, ha, hb, ?_⟩
  have hcard : (S.card : ℝ) ≤ M ^ 2 / 3 := by
    refine hS.trans ?_
    have h1 : 996 * (lo.Cq + 1) ≤ M * pr.D₁ := (div_le_iff₀ hr.hD₁).1 hr.hMD
    rw [div_mul_eq_mul_div, div_le_iff₀ hr.hD₁]
    nlinarith
  have hM2 : M ^ 2 ≤ Real.exp T := by
    have h1 : M ^ 2 = Real.exp (2 * Real.log M) := by
      rw [show (2 : ℝ) * Real.log M = (2 : ℕ) * Real.log M by norm_num, Real.exp_natCast_mul,
        Real.exp_log hM0]
    rw [h1]
    refine Real.exp_le_exp.2 (le_trans ?_ hT)
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  calc (torusDist a b : ℝ) ≤ p.length * (Real.exp (10 * T) + 2 * σ) := hd
    _ ≤ (M ^ 2 / 3) * (3 * Real.exp (10 * T)) :=
        mul_le_mul (hlen.trans hcard) (by linarith [Real.exp_pos (10 * T)])
          (by linarith [Real.exp_pos (10 * T)]) (by positivity)
    _ = M ^ 2 * Real.exp (10 * T) := by ring
    _ ≤ Real.exp T * Real.exp (10 * T) :=
        mul_le_mul_of_nonneg_right hM2 (Real.exp_pos _).le
    _ = Real.exp (11 * T) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- The rank of a sum of matrices is at most the sum of the ranks. -/
private theorem forestGood_rank_sum {ι m : Type*} [Finite m] (s : Finset ι)
    (A : ι → Matrix m m ℂ) : (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  have := Fintype.ofFinite m
  refine Finset.le_sum_of_subadditive (fun B : Matrix m m ℂ => B.rank) (by simp) (fun B C => ?_)
    s A
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The low rank part of a set of supertiles of small unmarked weight has small rank. -/
private theorem forestGood_rank (hr : ForestGood_Row lo pr M) (ok : h.OK lo pr e M) (ω : h.Ω)
    (S : Finset (TileIndex h.N₁ h.N₂))
    (hu : ∑ A ∈ S with A ∉ (h.gd pr M ω).marked, (h.rs ω).B A ≤
      M * dPow M (-(35 / 100000))) :
    (((h.rs ω).D S).rank : ℝ) ≤ M * dPow M (-(3 / 10000)) := by
  have hM0 : 0 < M := by linarith [hr.ho.h32]
  have h1 : (((h.rs ω).D S).rank : ℝ) ≤ ∑ A ∈ S, ((((h.rs ω).lr A).rank : ℕ) : ℝ) := by
    exact_mod_cast forestGood_rank_sum S (h.rs ω).lr
  have h2 : ∑ A ∈ S, ((((h.rs ω).lr A).rank : ℕ) : ℝ) ≤
      ∑ A ∈ S with A ∉ (h.gd pr M ω).marked, dPow M (5 / 100000) * (h.rs ω).B A := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun A _ => ?_
    obtain ⟨-, -, -, -, -, hm, hun, -⟩ := ok.resid ω A
    by_cases hA : A ∈ (h.gd pr M ω).marked
    · rw [ite_eq_right (not_not.2 hA), (hm hA).1, Matrix.rank_zero, Nat.cast_zero]
    · rw [ite_eq_left hA]
      exact (hun hA).2
  have hd : 0 ≤ dPow M (5 / 100000) := by
    rw [forestGood_dPow hM0.le]
    exact Real.rpow_nonneg hM0.le _
  have h3 : dPow M (5 / 100000) * (M * dPow M (-(35 / 100000))) =
      M * dPow M (-(3 / 10000)) := by
    rw [forestGood_dPow hM0.le, forestGood_dPow hM0.le, forestGood_dPow hM0.le, mul_left_comm,
      ← Real.rpow_add hM0]
    congr 2
    norm_num
  refine h1.trans (h2.trans ?_)
  rw [← Finset.mul_sum, ← h3]
  exact mul_le_mul_of_nonneg_left hu hd

/-- A component of the level `J + 1` whose weighted sum is at most `332p` satisfies (33.7)
[low:I:5]. -/
private theorem forestGood_cand (hr : ForestGood_Row lo pr M) (ok : h.OK lo pr e M) (ω : h.Ω)
    {S : Finset (TileIndex h.N₁ h.N₂)}
    (hS : S ∈ comps ((h.gd pr M ω).act (pr.J M + 1)) (h.out pr M ω (pr.J M)))
    (hsum : lo.a₁ * (h.gd pr M ω).wt S +
      pr.τ / (2 * 10 ^ 6) * (h.gd pr M ω).cost (pr.Tk M) (pr.J M + 1) S +
      pr.D₁ * Real.log M * S.card ≤ 332 * pVol h.L)
    (htree : 4 * treeCost S ≤ lo.a₁ * (h.gd pr M ω).wt S +
      pr.τ / (2 * 10 ^ 6) * (h.gd pr M ω).cost (pr.Tk M) (pr.J M + 1) S +
      pr.D₁ * Real.log M * S.card) :
    h.WarmCand pr M ω S ∧ (h.gd pr M ω).cost (pr.Tk M) (pr.J M + 1) S ≤ pr.H₃ * pVol h.L := by
  have hτ := hr.ho.hτ
  have hD := hr.hD₁
  have ha := hr.ha₁
  have hΛ := hr.ho.hlog
  have hM := hr.ho.h32
  have hp1 : 1 ≤ pVol h.L := ok.range.1.2.2.2.1
  have hB0 : ∀ x, 0 ≤ (h.rs ω).B x := fun x => (ok.resid ω x).1
  have hwt : 0 ≤ (h.gd pr M ω).wt S := Finset.sum_nonneg fun x _ => hB0 x
  have hTk : ∀ j, 1 ≤ j → j ≤ pr.J M → 0 < pr.Tk M j := fun j _ _ =>
    (forestGood_scale hr j).2
  have hcost : 0 ≤ (h.gd pr M ω).cost (pr.Tk M) (pr.J M + 1) S := by
    have e1 : (h.gd pr M ω).J = pr.J M := rfl
    refine Finset.sum_nonneg fun j hj => mul_nonneg (Nat.cast_nonneg _) (hTk j ?_ ?_).le
    all_goals rw [e1, min_self, Finset.mem_Ico] at hj; omega
  have h1 : lo.a₁ * (h.gd pr M ω).wt S ≤ 332 * pVol h.L := by
    have := mul_nonneg (show 0 ≤ pr.τ / (2 * 10 ^ 6) by positivity) hcost
    have := mul_nonneg (mul_nonneg hD.le (zero_le_one.trans hΛ)) (Nat.cast_nonneg (α := ℝ) S.card)
    linarith
  have h2 : pr.τ / (2 * 10 ^ 6) * (h.gd pr M ω).cost (pr.Tk M) (pr.J M + 1) S ≤
      332 * pVol h.L := by
    have := mul_nonneg ha.le hwt
    have := mul_nonneg (mul_nonneg hD.le (zero_le_one.trans hΛ)) (Nat.cast_nonneg (α := ℝ) S.card)
    linarith
  have h3 : pr.D₁ * Real.log M * S.card ≤ 332 * pVol h.L := by
    have := mul_nonneg (show 0 ≤ pr.τ / (2 * 10 ^ 6) by positivity) hcost
    have := mul_nonneg ha.le hwt
    linarith
  have hp0 : 0 ≤ pVol h.L := zero_le_one.trans hp1
  have hwtp : (h.gd pr M ω).wt S ≤ 332 / lo.a₁ * pVol h.L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]
    exact h1
  have hcostp : (h.gd pr M ω).cost (pr.Tk M) (pr.J M + 1) S ≤
      664 * 10 ^ 6 / pr.τ * pVol h.L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * 10 ^ 6 by norm_num)
    linarith
  have hcard : (S.card : ℝ) ≤ 332 / pr.D₁ * pVol h.L / Real.log M := by
    rw [le_div_iff₀ (lt_of_lt_of_le one_pos hΛ), div_mul_eq_mul_div, le_div_iff₀ hD]
    linarith
  have hC1 : 332 / lo.a₁ ≤ forestGood_C lo pr := le_max_of_le_right (le_max_left _ _)
  have hC2 : 664 * 10 ^ 6 / pr.τ ≤ forestGood_C lo pr := le_max_of_le_right (le_max_right _ _)
  have hC0 : lo.Cq + 1 ≤ forestGood_C lo pr := le_max_left _ _
  have hwtC : (h.gd pr M ω).wt S ≤ forestGood_C lo pr * pVol h.L :=
    hwtp.trans (mul_le_mul_of_nonneg_right hC1 hp0)
  have hcostC : (h.gd pr M ω).cost (pr.Tk M) (pr.J M + 1) S ≤ forestGood_C lo pr * pVol h.L :=
    hcostp.trans (mul_le_mul_of_nonneg_right hC2 hp0)
  have hrange : CenRange (forestGood_C lo pr) M (h.K M) (pVol h.L) := by
    obtain ⟨r1, r2, r3, r4, r5⟩ := ok.range.1
    have hMΛ : 0 < M / Real.log M := div_pos (by linarith) (lt_of_lt_of_le one_pos hΛ)
    have hK : 0 ≤ h.K M := by
      have : 0 < (lo.Cq + 1) * h.K M := hMΛ.trans_le r2
      exact (pos_of_mul_pos_right this (by linarith [hr.hCq])).le
    exact ⟨r1, r2.trans (mul_le_mul_of_nonneg_right hC0 hK),
      r3.trans (mul_le_mul_of_nonneg_right hC0 hMΛ.le), r4,
      r5.trans (mul_le_mul_of_nonneg_right hC0 hMΛ.le)⟩
  obtain ⟨μ, hμ1, hμ2, hμ3, hμ4⟩ := hr.hprune _ _ hrange
  have hJ2 : 2 ≤ pr.J M := hr.ho.hJ
  have hU : ∀ j, 1 ≤ j → 0 < cenU (pr.τ / 200) pr.C₁ pr.Rs M j := fun j _ =>
    forestGood_thr hr j
  have hμ0 : 0 < μ := by
    obtain ⟨t1, t2⟩ := hμ1 1 le_rfl (by omega)
    exact pos_of_mul_pos_left ((hU 1 le_rfl).trans_le t2) t1.le
  have hgeo : GeoOn (h.gd pr M ω) S := by
    refine forestGood_geo hr ok ω S (hcard.trans ?_)
    have h4 : pVol h.L ≤ (lo.Cq + 1) * M := by
      refine ok.range.1.2.2.2.2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith [hr.hCq]))
      exact div_le_self (by linarith) hΛ
    refine (div_le_self (mul_nonneg (by positivity) hp0) hΛ).trans ?_
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have hδ0 : 0 < (Real.log M)⁻¹ ^ 2 := pow_pos (inv_pos.2 (by linarith)) 2
  have hΛ2 : 1 < Real.log M := by
    refine lt_of_lt_of_le ?_ hr.hlogτ
    rw [lt_div_iff₀ hτ]
    linarith [hr.ho.hτ']
  have hδ1 : (Real.log M)⁻¹ ^ 2 < 1 :=
    pow_lt_one₀ (inv_nonneg.2 (by linarith)) (inv_lt_one_of_one_lt₀ hΛ2) two_ne_zero
  obtain ⟨hs, ha', h1'⟩ := forestGood_static hr ok
  have key := inner_prune (h.gd pr M ω) hB0 0 le_rfl
    (fun x => (hB0 x).eq_or_lt.imp Eq.symm id) ⟨hδ0, hδ1⟩ le_rfl (fun j hj _ => hU j hj)
    (forestGood_act_mono hr ok ω) hs h1' (failR h.R h.rs pr.τ ω) (pr.Tk M) hTk μ
    (fun j t1 t2 _ => (hμ1 j t1 t2).2) (pr.J M + 1) (Nat.lt_succ_self _) le_rfl
    (fun i t1 t2 => absurd (show pr.J M < i from t1) (by omega)) S hS hgeo
  have hunm : ∑ A ∈ S with A ∉ (h.gd pr M ω).marked, (h.rs ω).B A ≤
      M * dPow M (-(35 / 100000)) := by
    have k1 : ∑ A ∈ S with A ∉ (h.gd pr M ω).marked, (h.rs ω).B A ≤
        (1 - (Real.log M)⁻¹ ^ 2)⁻¹ ^ pr.J M *
          (μ * (h.gd pr M ω).cost (pr.Tk M) (pr.J M + 1) S) := by
      convert key.1 <;> rfl
    refine k1.trans (le_trans ?_ hμ2)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcostC hμ0.le) ?_
    exact pow_nonneg (inv_nonneg.2 (by linarith)) _
  have hparts : ∀ j, 1 ≤ j → j ≤ pr.J M →
      ((comps ((h.gd pr M ω).act j) S).card : ℝ) ≤
        forestGood_C lo pr * pVol h.L /
            ((Real.log M)⁻¹ ^ 2 * cenU (pr.τ / 200) pr.C₁ pr.Rs M j) +
          forestGood_C lo pr * pVol h.L / pr.Tk M j := by
    intro j t1 t2
    refine (key.2.1 j t1 t2).trans (add_le_add ?_ ?_)
    · exact div_le_div_of_nonneg_right hwtC (mul_nonneg hδ0.le (hU j t1).le)
    · exact div_le_div_of_nonneg_right hcostC (hTk j t1 t2).le
  have hsub : S ⊆ h.out pr M ω 0 :=
    (graphs_subset hS).trans ((h.gd pr M ω).graphs_out_anti _ (Nat.zero_le _))
  refine ⟨⟨graphs_nonempty hS, hsub, ?_, ?_, ?_, hunm, forestGood_rank hr ok ω S hunm,
    fun j t1 t2 => (hparts j t1 t2).trans (hμ3 j t1 t2),
    (hparts _ (by omega) le_rfl).trans hμ4⟩, ?_⟩
  · linarith
  · exact hwtp.trans (mul_le_mul_of_nonneg_right hr.hH₃a hp0)
  · exact hcard.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr.hH₃D hp0)
      (by linarith))
  · exact hcostp.trans (mul_le_mul_of_nonneg_right hr.hH₃τ hp0)

end Geometry

/-! ### The forest iteration on the evolution -/

/-- The forest iteration and the pruning at one evolution, from the joint estimate of each ordinary
level given the history at the preceding return. -/
private theorem forestGood_point {lo lw : LowPar} {pr : CenPar} {e M : ℝ} {h : CenHost}
    (hr : ForestGood_Row lw pr M) (ok : h.OK lw pr e M)
    (hjoint : ∀ j, 1 ≤ j → j ≤ pr.J M → ∀ Q : Finset (Finset (TileIndex h.N₁ h.N₂)),
      JointFailureBound h.μ (gridPast (h.R.ret (j - 1)))
        {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.Reach ω j ∧
          RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀
            lo.κm j ∧ h.OrdGood pr M j ω ∧
          ∀ P ∈ Q, (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P ∧ ¬ Tests h.R h.rs pr.τ ω j P}
        (Real.exp (-(pr.τ / 10 ^ 6 * Q.card * pr.Tk M j))))
    (hsmall : h.μ h.Untrᶜ ≤ h.small) :
    h.μ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo pr M ω ∧
      (∀ j, 1 ≤ j → j ≤ pr.J M → h.OrdGood pr M j ω) ∧ ¬ h.ForestGood pr M ω} ≤ h.small := by
  have hprob : IsProbabilityMeasure h.μ := by
    have : IsProbabilityMeasure (stdGauss (Site h.L)) := by unfold stdGauss; infer_instance
    unfold CenHost.μ gridMeasure
    infer_instance
  have hτ := hr.ho.hτ
  have hΛ := hr.ho.hlog
  have hM := hr.ho.h32
  have hJ2 : 2 ≤ pr.J M := hr.ho.hJ
  have hΛ2 : 1 < Real.log M := by
    refine lt_of_lt_of_le ?_ hr.hlogτ
    rw [lt_div_iff₀ hτ]
    linarith [hr.ho.hτ']
  have hmono := ok.coh.1.monotone
  obtain ⟨Ng, hH⟩ := ok.hyps
  -- the volume
  set V : ℝ := (h.L : ℝ) ^ 2 with hVdef
  have hpV : pVol h.L = 1 + Real.log V := rfl
  have hlast : 1 ≤ lastTime M := hΛ.trans hr.ho.hlogT
  have hV0 : 0 < V := by
    have : (0 : ℝ) < h.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)
    positivity
  have hVlog : 100 * Real.log M ≤ V := by
    have h1 := ok.vol.2
    rw [hpV] at h1
    have h2 := Real.log_le_sub_one_of_pos hV0
    linarith [hr.ho.hlogT]
  have hV2 : 2 ≤ V := by linarith
  -- the good events
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace h.Ω) :=
    { seq := fun j => gridPast (h.R.ret j)
      mono' := fun i j hij => gridPast_mono (hmono hij)
      le' := fun j => gridPast_le _ }
  let A : ℕ → Set h.Ω := fun j =>
    {ω | ∀ k < h.R.ret j, ∀ x : Site h.L, |drawAt ω k x| ≤ (h.R.leg 0).x}
  let Step : ℕ → h.Ω → Prop := fun i ω => h.Reach ω i ∧
    RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀ lo.κm i ∧
    h.OrdGood pr M i ω
  let Good : ℕ → Set h.Ω := fun j =>
    {ω | j ≤ pr.J M ∧ ω ∈ h.warm ∧ ω ∈ A j ∧ ∀ i ∈ Finset.Icc 1 j, Step i ω}
  have hStep : ∀ i, 1 ≤ i → MeasurableSet[gridPast (h.R.ret i)] {ω | Step i ω} := fun i hi =>
    forestGood_and_meas (uniform_reach_meas h.R ok.coh _ _ _ _ _ _ hH i)
      (forestGood_and_meas (Trans.ord_retGood_meas h.R ok.coh _ _ _ _ _ _ hH _ _ _ _ _ _ _ _ _ _ _
        hi) (forestGood_ord_meas (pr := pr) (M := M) ok i))
  have hwarm : ∀ j, MeasurableSet[gridPast (h.R.ret j)] h.warm := fun j =>
    gridPast_mono (hmono (Nat.zero_le j)) _ ok.warmData.2.2
  have hGm : ∀ j, MeasurableSet[ℱ j] (Good j) := by
    intro j
    change MeasurableSet[gridPast (h.R.ret j)] (Good j)
    refine forestGood_and_meas (@MeasurableSet.const _ (gridPast (h.R.ret j)) _)
      (forestGood_and_meas (hwarm j) (forestGood_and_meas (forestGood_past_meas _ _) ?_))
    have h1 : ∀ i ∈ Finset.Icc 1 j, MeasurableSet[gridPast (h.R.ret j)] {ω | Step i ω} :=
      fun i hi => gridPast_mono (hmono (Finset.mem_Icc.1 hi).2) _ (hStep i (Finset.mem_Icc.1 hi).1)
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret j)
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => h1 i hi
  have hG : Antitone Good := by
    intro i j hij ω hω
    refine ⟨hij.trans hω.1, hω.2.1, fun k hk x => hω.2.2.1 k (hk.trans_le (hmono hij)) x,
      fun l hl => hω.2.2.2 l ?_⟩
    rw [Finset.mem_Icc] at hl ⊢
    exact ⟨hl.1, hl.2.trans hij⟩
  have hdat : ∀ ω, ((h.gd pr M ω).J = pr.J M ∧ (h.gd pr M ω).Jt = pr.J M) ∧
      (h.gd pr M ω).U = cenU (pr.τ / 200) pr.C₁ pr.Rs M ∧
      (h.gd pr M ω).δ = (Real.log M)⁻¹ ^ 2 ∧ (∀ X, 0 ≤ (h.gd pr M ω).B X) ∧
      (∀ j, 1 ≤ j → (h.gd pr M ω).act j ≤ (h.gd pr M ω).act (j + 1)) ∧
      (∀ j, 1 ≤ j → (h.gd pr M ω).Gs j ≤ (h.gd pr M ω).Gs (j + 1)) ∧
      (h.gd pr M ω).Gs 1 = (h.gd pr M ω).Ga 1 ∧
      (∀ X X', ((h.gd pr M ω).act 1).Adj X X' → indexDist X X' ≤ 5) ∧
      ∀ j, 1 ≤ j → j ≤ pr.J M → ∀ X X', ((h.gd pr M ω).act (j + 1)).Adj X X' →
        edgeCost X X' ≤ 67 * tN h.R (j + 1) := fun ω =>
    ⟨⟨rfl, rfl⟩, rfl, rfl, fun X => (ok.resid ω X).1, forestGood_act_mono hr ok ω,
      (forestGood_static hr ok).1, (forestGood_static hr ok).2.2, forestGood_act_one ok ω,
      fun j hj _ => forestGood_edge hr ok ω j hj⟩
  have hT0 : ∀ j, 0 ≤ tN h.R j := fun j =>
    (zero_le_one.trans hΛ).trans (forestGood_time_pos ok j)
  have hδ : 0 < (Real.log M)⁻¹ ^ 2 ∧ (Real.log M)⁻¹ ^ 2 < 1 :=
    ⟨pow_pos (inv_pos.2 (by linarith)) 2,
      pow_lt_one₀ (inv_nonneg.2 (by linarith)) (inv_lt_one_of_one_lt₀ hΛ2) two_ne_zero⟩
  -- the joint estimate on the good events
  have hjoint' : ∀ j, 1 ≤ j → j ≤ pr.J M → ∀ Q : Finset (Finset (TileIndex h.N₁ h.N₂)),
      JointFailureBound h.μ (ℱ (j - 1))
        {ω | ω ∈ Good j ∧ ∀ P ∈ Q, (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P ∧
          failR h.R h.rs pr.τ ω j P}
        (Real.exp (-(pr.τ / (2 * 10 ^ 6) * Q.card * pr.Tk M j))) := by
    intro j hj1 hj Q E hE
    change MeasurableSet[gridPast (h.R.ret (j - 1))] E at hE
    rcases Q.eq_empty_or_nonempty with rfl | hQ
    · rw [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, neg_zero, Real.exp_zero,
        ENNReal.ofReal_one, one_mul]
      exact measure_mono Set.inter_subset_left
    let X : Set h.Ω := {ω | ω ∈ h.warm ∧ Step j ω ∧ ∀ P ∈ Q,
      (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P ∧ ¬ Tests h.R h.rs pr.τ ω j P}
    let B : Set h.Ω := {ω | ∀ k, h.R.ret j ≤ k → k < h.n → ∀ x : Site h.L,
      |drawAt ω k x| ≤ (h.R.leg 0).x}
    have hXm : MeasurableSet[gridPast (h.R.ret j)] X := by
      refine forestGood_and_meas (hwarm j) (forestGood_and_meas (hStep j hj1) ?_)
      have h1 : ∀ P, MeasurableSet[gridPast (h.R.ret j)]
          {ω | (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P} := fun P =>
        gridPast_mono (hmono (Nat.sub_le j 1)) _ (forestGood_elig_meas ok j P)
      have h2 := fun P => forestGood_tests_meas ok pr.τ j P
      let _ : MeasurableSpace h.Ω := gridPast (h.R.ret j)
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun P => MeasurableSet.iInter fun _ =>
        forestGood_and_meas (h1 P) (h2 P).compl
    have hYm : MeasurableSet[gridPast (h.R.ret j)] (E ∩ X ∩ A j) :=
      ((gridPast_mono (hmono (Nat.sub_le j 1)) _ hE).inter hXm).inter (forestGood_past_meas _ _)
    have hind : h.μ (E ∩ X ∩ A j ∩ B) = h.μ (E ∩ X ∩ A j) * h.μ B :=
      (Indep_iff _ _ _).1 (gridFuture_indep h.P (h.R.ret j)) _ _ hYm
        (forestGood_future_meas _ _)
    have h1 : E ∩ {ω | ω ∈ Good j ∧ ∀ P ∈ Q,
        (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P ∧ failR h.R h.rs pr.τ ω j P} ⊆
        E ∩ X ∩ A j := by
      rintro ω ⟨hωE, hωG, hωQ⟩
      exact ⟨⟨hωE, hωG.2.1, hωG.2.2.2 j (Finset.mem_Icc.2 ⟨hj1, le_rfl⟩), hωQ⟩, hωG.2.2.1⟩
    have h2 : E ∩ X ∩ A j ∩ B ⊆ E ∩ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.Reach ω j ∧
        RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀
          lo.κm j ∧ h.OrdGood pr M j ω ∧
        ∀ P ∈ Q, (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P ∧
          ¬ Tests h.R h.rs pr.τ ω j P} := by
      rintro ω ⟨⟨⟨hωE, hω, hs, hωQ⟩, hA⟩, hB⟩
      refine ⟨hωE, hω, fun k hk x => ?_, hs.1, hs.2.1, hs.2.2, hωQ⟩
      by_cases hkj : k < h.R.ret j
      · exact hA k hkj x
      · exact hB k (by omega) hk x
    have h3 := (measure_mono (μ := h.μ) h2).trans (hjoint j hj1 hj Q E hE)
    have h4 : (2 : ENNReal)⁻¹ ≤ h.μ B := by
      have hBc : h.μ Bᶜ ≤ (2 : ENNReal)⁻¹ := by
        have hsub : Bᶜ ⊆ h.Untrᶜ := Set.compl_subset_compl.2 fun ω hω k _ hk x => hω k hk x
        refine ((measure_mono hsub).trans hsmall).trans ?_
        have h2inv : (2 : ENNReal)⁻¹ = ENNReal.ofReal 2⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
        rw [h2inv]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← hVdef]
        refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ V)
          (by norm_num : (-61 : ℝ) ≤ -1)).trans ?_
        rw [Real.rpow_neg_one]
        exact inv_anti₀ two_pos hV2
      have h5 : (1 : ENNReal) ≤ h.μ B + 2⁻¹ := by
        rw [← measure_univ (μ := h.μ), ← Set.union_compl_self B]
        exact (measure_union_le _ _).trans (add_le_add le_rfl hBc)
      rw [← ENNReal.one_sub_inv_two]
      exact tsub_le_iff_right.2 h5
    set z : ℝ := pr.τ / (2 * 10 ^ 6) * Q.card * pr.Tk M j with hz
    have hz1 : 1 ≤ z := by
      have hQ1 : (1 : ℝ) ≤ Q.card := by exact_mod_cast hQ.card_pos
      have hTk : 2 * 10 ^ 6 / pr.τ ≤ pr.Tk M j := by
        refine hr.hlogτ.trans (le_trans ?_ (forestGood_scale hr j).1)
        exact le_mul_of_one_le_left (by linarith) (by linarith [forestGood_C₁ hr])
      have h6 : 1 ≤ pr.τ / (2 * 10 ^ 6) * pr.Tk M j := by
        have := mul_le_mul_of_nonneg_left hTk (show 0 ≤ pr.τ / (2 * 10 ^ 6) by positivity)
        refine le_trans (le_of_eq ?_) this
        field_simp
      calc (1 : ℝ) ≤ Q.card * (pr.τ / (2 * 10 ^ 6) * pr.Tk M j) :=
            one_le_mul_of_one_le_of_one_le hQ1 h6
        _ = z := by rw [hz]; ring
    have hz2 : pr.τ / 10 ^ 6 * Q.card * pr.Tk M j = z + z := by
      rw [hz]
      ring
    rw [hz2] at h3
    have h6 : h.μ (E ∩ X ∩ A j) ≤ ENNReal.ofReal (2 * Real.exp (-(z + z))) * h.μ E := by
      have h7 : h.μ (E ∩ X ∩ A j) * 2⁻¹ ≤ ENNReal.ofReal (Real.exp (-(z + z))) * h.μ E :=
        ((mul_le_mul' le_rfl h4).trans_eq hind.symm).trans h3
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]
      calc h.μ (E ∩ X ∩ A j) = 2 * (h.μ (E ∩ X ∩ A j) * 2⁻¹) := by
            rw [mul_comm (h.μ (E ∩ X ∩ A j)), ← mul_assoc,
              ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ 2 * (ENNReal.ofReal (Real.exp (-(z + z))) * h.μ E) := mul_le_mul' le_rfl h7
    have h8 : 2 * Real.exp (-(z + z)) ≤ Real.exp (-z) := by
      have h9 : Real.exp (-z) ≤ 2⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp z])
      rw [neg_add, Real.exp_add]
      nlinarith [Real.exp_pos (-z)]
    exact (measure_mono h1).trans (h6.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal h8) le_rfl))
  have key := inner_forest h.μ ℱ (fun ω => h.gd pr M ω) (pr.J M) (pr.J M) le_rfl (tN h.R)
    (pr.Tk M) (cenU (pr.τ / 200) pr.C₁ pr.Rs M) ((Real.log M)⁻¹ ^ 2) lw.a₁
    (pr.τ / (2 * 10 ^ 6)) (pr.D₁ * Real.log M) V (fun ω => failR h.R h.rs pr.τ ω) Good hdat
    (fun _ _ => ⟨rfl, rfl⟩) (fun X => (ok.warmData.1 X).1) hG hGm
    (fun j P => (hGm j).inter (forestGood_tests_meas ok pr.τ j P).compl)
    (fun j t1 t2 => absurd t1 (by omega)) hδ
    (fun j _ _ => ⟨forestGood_thr hr j, hT0 _⟩) (fun j _ _ => (forestGood_scale hr j).2)
    hr.ha₁ (by positivity) ok.count hr.hlam
    (forestGood_hrow hr (tN h.R) ok.nodes.1 ok.nodes.2.1) (fun S hS => ok.moment S hS) hjoint'
  refine (measure_mono ?_).trans (key.1.trans ?_)
  · rintro ω ⟨hw, hu, hrun, hord, hnot⟩
    have hret : h.R.ret (pr.J M) ≤ h.n := (hmono (Nat.le_succ _)).trans ok.nodes.2.2.le
    have hGJ : ω ∈ Good (pr.J M) := by
      refine ⟨le_rfl, hw, fun k hk x => hu k (hk.trans_le hret) x, fun i hi => ?_⟩
      rw [Finset.mem_Icc] at hi
      have h1 := hrun i (Finset.mem_Icc.2 ⟨hi.1, by omega⟩)
      exact ⟨h1.1, h1.2, hord i hi.1 hi.2⟩
    by_contra hbad
    refine hnot fun S hS => ?_
    have hS' : S ∈ comps ((h.gd pr M ω).act (pr.J M + 1)) (h.out pr M ω (pr.J M)) := hS
    refine forestGood_cand hr ok ω hS' ?_ (key.2 ω (pr.J M + 1) (Nat.succ_pos _) le_rfl
      (fun i t1 t2 => absurd t1 (by omega)) S hS')
    rw [hpV]
    exact le_of_not_gt fun hlt => hbad ⟨pr.J M + 1, Nat.succ_pos _, le_rfl, hGJ, S, hS', hlt⟩
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [← hVdef]
    have hJV : (pr.J M : ℝ) + 1 ≤ V := by
      have h1 : 1 ≤ Real.log pr.Rs := by
        rw [Real.le_log_iff_exp_le (by linarith [hr.hRs])]
        linarith [Real.exp_one_lt_d9, hr.hRs]
      have h2 : Real.log M / Real.log pr.Rs ≤ Real.log M := div_le_self (by linarith) h1
      linarith [hr.hJle]
    have hV1 : 1 ≤ V := by linarith
    calc ((pr.J M : ℝ) + 1) * V ^ (-165 : ℝ) ≤ V ^ (1 : ℝ) * V ^ (-165 : ℝ) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right hJV (Real.rpow_nonneg hV0.le _)
      _ = V ^ (-164 : ℝ) := by
          rw [← Real.rpow_add hV0]
          norm_num
      _ ≤ V ^ (-61 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)

/-- (33.7) [low:I:5] for every last component on the evolution, from the joint failure bound of
§33.4 and the pruning of §29. -/
theorem inner_forestGood' (lo : LowPar) (hlo : lo.OK) (hO : ListOfFail) :
    ForHosts' lo fun lo pr _ M h =>
    h.μ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo pr M ω ∧
      (∀ j, 1 ≤ j → j ≤ pr.J M → h.OrdGood pr M j ω) ∧ ¬ h.ForestGood pr M ω} ≤ h.small := by
  refine (InLow.and (InLow.of_order (forestGood_row_order lo hlo))
    (InLow.and (inner_ordFail' lo hlo hO) (inner_native_id' lo hlo))).mono
    fun kt sl c cx pr e M H h ok => ?_
  obtain ⟨hr, hord, hnat⟩ := H
  exact forestGood_point (lw := lo.warm kt c pr.H₂) (forestGood_row_warm hr kt c pr.H₂) ok
    (hord h ok) (hnat h ok).1

end Anderson2D.Inner

end

end
