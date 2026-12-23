module

public import Anderson2D.Inner.Run
public import Anderson2D.Trans.Host
public import Anderson2D.Trans.LowOrder

/-!
# The run of the short range

The multi-leg run whose components are the tested parts, the native matrix at the returns, and the
cutoff of the native potential, §34.1–§34.2.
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

/-! ### Measurable families of matrices and of finite sets -/

section Meas

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]

/-- The inverse tests at every site are a measurable event of a measurable family of states and
changes, on a fixed support. -/
private theorem run_tests_meas {d : Ω → RespData L} {Δ : Ω → Matrix (Site L) (Site L) ℂ}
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
private theorem run_and_meas {p q : Ω → Prop} (hp : MeasurableSet {ω | p ω})
    (hq : MeasurableSet {ω | q ω}) : MeasurableSet {ω | p ω ∧ q ω} := by
  rw [Set.ofPred_and]
  exact hp.inter hq

omit [NeZero L] in
/-- An event that depends on a measurable parameter with finitely many values is measurable when it
is so for every fixed value. -/
private theorem run_param_meas {β : Type*} [Countable β] {O : Ω → β}
    (hO : ∀ s, MeasurableSet {ω | O ω = s}) {p : β → Ω → Prop}
    (hp : ∀ s, MeasurableSet {ω | p s ω}) : MeasurableSet {ω | p (O ω) ω} := by
  have e : {ω | p (O ω) ω} = ⋃ s, ({ω | O ω = s} ∩ {ω | p s ω}) := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.iUnion fun s => (hO s).inter (hp s)

/-- A family of finite sets is measurable when the membership of each point is. -/
private theorem run_finset_meas {α : Type*} [Finite α] {O : Ω → Finset α}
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
private theorem run_static_meas {α : Type*} [Fintype α] (G : ℕ → SimpleGraph α) (θ : ℕ → ℝ)
    {B : Ω → α → ℝ} (hB : ∀ x, Measurable fun ω => B ω x) (j : ℕ) (s : Finset α) :
    MeasurableSet {ω | staticSel G (B ω) θ j = s} := by
  classical
  induction j generalizing s with
  | zero =>
    refine run_finset_meas (fun x => ?_) s
    simp only [staticSel, Finset.mem_filter, Finset.mem_univ, true_and]
    exact measurableSet_lt measurable_const (hB x)
  | succ j ih =>
    refine run_finset_meas (fun x => ?_) s
    simp only [staticSel, Finset.mem_filter]
    refine run_param_meas ih (p := fun X ω => x ∈ X ∧ θ (j + 1) < compWeight (G (j + 1)) X (B ω) x)
      fun X => run_and_meas (MeasurableSet.const _) (measurableSet_lt measurable_const ?_)
    exact Finset.measurable_sum _ fun y _ => hB y

end Meas

/-! ### The outstanding set and the tested components -/

section Graph

variable {α : Type*} [Fintype α]

/-- With fixed edges, thresholds and number of levels, the light components of a measurable set and
the next outstanding set are measurable functions of the costs. -/
private theorem run_graph_meas {Ω : Type*} [MeasurableSpace Ω] {D : Ω → GraphData α}
    (hB : ∀ x, Measurable fun ω => (D ω).B x)
    (hD : ∀ ω ω', (D ω).Gs = (D ω').Gs ∧ (D ω).Ga = (D ω').Ga ∧ (D ω).U = (D ω').U ∧
      (D ω).δ = (D ω').δ ∧ (D ω).J = (D ω').J)
    {O : Ω → Finset α} (hO : ∀ s, MeasurableSet {ω | O ω = s}) (j : ℕ) :
    (∀ P, MeasurableSet {ω | run_elig (D ω) (O ω) j P}) ∧
      ∀ pass : Ω → Finset α → Prop, (∀ P, MeasurableSet {ω | pass ω P}) →
        ∀ s, MeasurableSet {ω | run_out (D ω) (O ω) j (pass ω) = s} := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact ⟨fun P => by rw [Set.eq_empty_of_isEmpty {ω | _}]; exact MeasurableSet.empty,
      fun _ _ s => by rw [Set.eq_empty_of_isEmpty {ω | _}]; exact MeasurableSet.empty⟩
  -- the marked set
  have hm : ∀ s, MeasurableSet {ω | (D ω).marked = s} := by
    intro s
    have e : ∀ ω, (D ω).marked =
        staticSel (D ω₀).Gs (D ω).B (fun j => (D ω₀).δ * (D ω₀).U j) (D ω₀).J := by
      intro ω
      obtain ⟨h1, -, h3, h4, h5⟩ := hD ω ω₀
      rw [GraphData.marked, h1, h3, h4, h5]
    simp only [e]
    exact run_static_meas _ _ hB _ s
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
    exact (run_param_meas hm (p := fun m _ => j ≤ (D ω₀).J → ∀ x ∈ P, x ∉ m)
      fun _ => MeasurableSet.const _).inter
        (measurableSet_le (Finset.measurable_sum _ fun x _ => hB x) measurable_const)
  constructor
  · intro P
    refine run_and_meas ?_ (hL P)
    simp only [hf]
    exact run_param_meas hm (p := fun m ω => P ∈ comps (f m) (O ω)) fun m =>
      run_param_meas hO (p := fun X _ => P ∈ comps (f m) X) fun _ => MeasurableSet.const _
  · intro pass hp
    refine run_finset_meas fun x => ?_
    simp only [run_out, Finset.mem_filter, hf]
    refine run_param_meas hm (p := fun m ω => x ∈ O ω ∧ (¬ (D ω).Light j (compOf (f m) (O ω) x) ∨
      ¬ pass ω (compOf (f m) (O ω) x))) fun m => run_param_meas hO (p := fun X ω => x ∈ X ∧
        (¬ (D ω).Light j (compOf (f m) X x) ∨ ¬ pass ω (compOf (f m) X x))) fun X => ?_
    refine run_and_meas (MeasurableSet.const _) ?_
    rw [Set.ofPred_or]
    exact (hL _).compl.union (hp _).compl

/-- A sum over the outstanding set is the sum over the next one plus the sums over the light
components that pass. -/
private theorem run_out_sum {M : Type*} [AddCommMonoid M] (D : GraphData α) (O : Finset α) (j : ℕ)
    (pass : Finset α → Prop) (a : α → M) :
    ∑ x ∈ O, a x = (∑ x ∈ run_out D O j pass, a x) +
      ∑ P, (by classical exact if run_elig D O j P ∧ pass P then ∑ x ∈ P, a x else 0) := by
  classical
  have h1 : O.filter (fun x => ¬ (¬ D.Light j (compOf (D.act j) O x) ∨
      ¬ pass (compOf (D.act j) O x))) = O.filter fun x => D.Light j (compOf (D.act j) O x) ∧
        pass (compOf (D.act j) O x) := Finset.filter_congr fun x _ => by tauto
  rw [← Finset.sum_filter_add_sum_filter_not O (fun x => ¬ D.Light j (compOf (D.act j) O x) ∨
    ¬ pass (compOf (D.act j) O x)) a, h1]
  refine congrArg₂ _ (Finset.sum_congr (by simp only [run_out]) fun _ _ => rfl) ?_
  rw [← Finset.sum_fiberwise _ (fun x => compOf (D.act j) O x)]
  refine Finset.sum_congr rfl fun P _ => ?_
  split_ifs with h
  · refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, -⟩, rfl⟩
      exact graphs_self_mem _ hx
    · intro hx
      have e := graphs_eq_compOf h.1.1 hx
      exact ⟨⟨graphs_subset h.1.1 hx, by rw [e]; exact ⟨h.1.2, h.2⟩⟩, e⟩
  · refine Finset.sum_eq_zero fun x hx => absurd ?_ h
    simp only [Finset.mem_filter] at hx
    obtain ⟨⟨hx, h2, h3⟩, rfl⟩ := hx
    exact ⟨⟨graphs_mem_comps.2 ⟨x, hx, rfl⟩, h2⟩, h3⟩

end Graph

/-! ### Adaptedness of a run at every scale `γ` -/

section Adapted

variable {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- At a nonpositive width a Hermitian matrix has no positive root: the imaginary part of the
diagonal of the resolvent is the width times a positive sum. -/
private theorem run_no_root {H : Matrix (Site L) (Site L) ℂ} (hH : H.IsHermitian) {E β : ℝ}
    (hβ : β ≤ 0) {ν : Site L → ℂ} (h : IsPositiveRoot H E β ν) : False := by
  have hHs : (H - (E : ℂ) • (1 : Matrix (Site L) (Site L) ℂ)).IsHermitian :=
    hH.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hG : (H - (E : ℂ) • (1 : Matrix (Site L) (Site L) ℂ) -
      diagonal (fun z => (β : ℂ) * ν z)) * (fieldPencil H E β ν)⁻¹ = 1 := by
    have e : fieldPencil H E β ν = H - (E : ℂ) • (1 : Matrix (Site L) (Site L) ℂ) -
        diagonal (fun z => (β : ℂ) * ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e]
    exact mul_nonsing_inv _ h.1
  have h1 := Ward.weighted_column hHs hG 0
  rw [← h.2.1] at h1
  refine absurd (h.2.2 0) (not_lt.2 (h1.trans_le (Finset.sum_nonpos fun z _ => ?_)))
  rw [Complex.im_ofReal_mul]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hβ (h.2.2 z).le) (sq_nonneg _)

/-- For `γ ≤ 0` no state has a gapped positive root. -/
private theorem run_domain_empty {H0 : Matrix (Site L) (Site L) ℂ} (hH : RealSym H0) (E : ℝ)
    {γ : ℝ} (hγ : γ ≤ 0) (p : (Site L → ℝ) × ℝ) : p ∉ rootDomain' H0 E γ := by
  rintro ⟨ν, q, hν⟩
  refine run_no_root ?_ (mul_nonpos_of_nonpos_of_nonneg hγ (Real.exp_pos (-p.2)).le) hν.1
  exact hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _))

/-- The guard is a Borel set of pairs of a real symmetric base matrix and a potential, for every
real `γ`. -/
private theorem run_guard_meas (E γ q J Ac KV KI V : ℝ) (kI : ℕ) (g : GridNodes n) (k : ℕ) :
    MeasurableSet {p : {H : Matrix (Site L) (Site L) ℂ // RealSym H} × (Site L → ℝ) |
      p.2 ∈ respGuardSet' p.1.val E γ q J Ac KV KI V kI g k} := by
  rcases lt_or_ge 0 γ with hγ | hγ
  · exact stopRun_guard_measurable E γ hγ q J Ac KV KI V kI g k
  · rw [Set.eq_empty_of_forall_notMem (s := {p | _}) fun p hp =>
      run_domain_empty p.1.property E hγ _ hp.1]
    exact MeasurableSet.empty

/-- The resolvent at a fixed time is a measurable function of the base matrix and the potential, for
every real `γ`. -/
private theorem run_stateG_meas {Ω : Type*} [MeasurableSpace Ω] (E γ s : ℝ)
    {H : Ω → Matrix (Site L) (Site L) ℂ} (hH : Measurable H) (hs : ∀ ω, RealSym (H ω))
    {Z : Ω → Site L → ℝ} (hZ : Measurable Z) :
    Measurable fun ω => stateG' (H ω) E γ (Z ω, s) := by
  rcases lt_or_ge 0 γ with hγ | hγ
  · have hθ : Measurable fun ω => (⟨H ω, hs ω⟩ : {H : Matrix (Site L) (Site L) ℂ // RealSym H}) :=
      hH.subtype_mk
    have hq : Measurable fun ω =>
        ((⟨H ω, hs ω⟩ : {H : Matrix (Site L) (Site L) ℂ // RealSym H}), (Z ω, s)) :=
      hθ.prodMk (hZ.prodMk measurable_const)
    have h := (rootField_smooth' (l := L) E γ hγ).2.2.comp hq
    exact h
  · have e : ∀ ω, rootField' (H ω) E γ (Z ω, s) = 0 := fun ω => by
      unfold rootField'
      exact dite_eq_right (run_domain_empty (hs ω) E hγ _)
    unfold stateG'
    simp only [e]
    refine PathWarm.tsEvent_inv_meas (Measurable.of_eval_matrix _ fun x z => ?_)
    simp only [fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply, diagonal_apply]
    refine ((hH.eval_matrix.add ?_).sub measurable_const).sub measurable_const
    split_ifs
    · exact Complex.measurable_ofReal.comp ((measurable_pi_apply x).comp hZ)
    · exact measurable_const

/-- The potential of a run is adapted, for every real `γ`. -/
private theorem run_st_meas (r : Run L n Ωs) (hB : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀)
    (m : ℕ) : Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) := by
  classical
  have key : ∀ m, Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
    intro m
    induction m with
    | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
    | succ m ih =>
      have hle : gridPast (ι := Site L) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
          gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
      have hθ : Measurable[gridPast (r.k₀ + m)] fun ω =>
          (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site L) (Site L) ℂ // RealSym H}) :=
        (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
      have hg : MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
        (hθ.prodMk ih.1) (run_guard_meas (L := L) r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
          ((L : ℝ) ^ 2) 40 r.g (r.k₀ + m))
      let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (r.k₀ + (m + 1))
      have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
      have hdraw : Measurable (fun ω : GridSpace (Site L) n Ωs => drawAt ω (r.k₀ + m)) := by
        by_cases h : r.k₀ + m < n
        · simp only [drawAt, dite_eq_left h]
          exact Measurable.of_comap_le (le_sup_of_le_right
            (le_iSup₂_of_le (⟨r.k₀ + m, h⟩ : Fin n) (Nat.lt_succ_self _) le_rfl))
        · simp only [drawAt, dite_eq_right h]
          exact measurable_const
      have hbox : MeasurableSet
          {ω : GridSpace (Site L) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun y =>
          measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
            measurable_const
      have hstep : MeasurableSet {ω | (r.st ω m).1 = true ∧
          (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧ ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} :=
        run_and_meas (hle _ ih.2) (run_and_meas (hle _ hg) hbox)
      have hval : (fun ω => (r.st ω (m + 1)).2) = fun ω =>
          if (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
              ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x then
            (r.st ω m).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m)
          else (r.st ω m).2 := by
        funext ω
        exact apply_ite Prod.snd _ _ _
      have halive : {ω | (r.st ω (m + 1)).1 = true} =
          {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
            ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Run.st, frozenSeq]
        split_ifs with h
        · exact iff_of_true rfl h
        · exact iff_of_false (by simp) h
      refine ⟨?_, halive ▸ hstep⟩
      rw [hval]
      exact Measurable.ite hstep
        (hZ.add (hdraw.const_smul (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m))))) hZ
  exact (key m).1

/-- The resolvent of the state of a run is adapted, for every real `γ`. -/
private theorem run_datG_meas (r : Run L n Ωs) (hB : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀)
    (m : ℕ) : Measurable[gridPast (r.k₀ + m)] fun ω => (r.dat ω m).G :=
  @run_stateG_meas L _ _ (gridPast (r.k₀ + m)) r.E r.γ (r.t m) r.H0
    (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl) hB.2 _ (run_st_meas r hB hz m)

omit [NeZero L] in
/-- The change of a set of supertiles is measurable when the residuals are. -/
private theorem run_Δ_meas {N₁ N₂ : ℕ} [NeZero L] {k : ℕ}
    {rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂} (hrs : WarmData k rs)
    (P : Finset (TileIndex N₁ N₂)) : Measurable[gridPast k] fun ω => (rs ω).Δ P := by
  let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast k
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [Resid.Δ, Matrix.sum_apply, Matrix.add_apply, rdiag, diagonal_apply]
  refine Finset.measurable_sum _ fun A _ => (hrs A).2.1.eval_matrix.add ?_
  split_ifs
  · exact Complex.measurable_ofReal.comp ((measurable_pi_apply x).comp (hrs A).2.2.1)
  · exact measurable_const

/-- The change of a set of supertiles is real symmetric when the low rank parts are. -/
private theorem run_Δ_sym {N₁ N₂ : ℕ} {r : Resid L N₁ N₂} (h : ∀ A, RealSym (r.lr A))
    (P : Finset (TileIndex N₁ N₂)) : RealSym (r.Δ P) := by
  constructor
  · unfold Resid.Δ
    refine Matrix.IsHermitian.ext fun x z => ?_
    simp only [Matrix.sum_apply, Matrix.add_apply, star_sum, star_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [(h A).1.apply]
    congr 1
    simp only [rdiag, diagonal_apply]
    by_cases hxz : x = z
    · subst hxz
      simp
    · simp [hxz, Ne.symm hxz]
  · intro x z
    simp only [Resid.Δ, Matrix.sum_apply, Matrix.add_apply, Complex.im_sum, Complex.add_im]
    refine Finset.sum_eq_zero fun A _ => ?_
    rw [(h A).2, zero_add, rdiag, diagonal_apply]
    split_ifs <;> simp

end Adapted

section Run

variable {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]

/-! ### The recursion of the run, §34.1 -/

omit [NeZero L] in
/-- The set of the index of `P` is `P`. -/
private theorem run_set_equiv (P : Finset (TileIndex N₁ N₂)) :
    run_set N₁ N₂ (Fintype.equivFin (Finset (TileIndex N₁ N₂)) P : ℕ) = P := by
  unfold run_set
  rw [dite_eq_left (Fin.is_lt _)]
  exact Equiv.symm_apply_apply _ _

open Classical in
/-- The leg and the outstanding set at each level. The next leg starts from the current potential on
the base matrix restored by the accepted components. -/
def run_genSeq (r₀ : Run L n Ωs) (ret : ℕ → ℕ) (J : ℕ) (θ : ℕ → ℝ)
    (rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂)
    (gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)) :
    ℕ → Run L n Ωs × (GridSpace (Site L) n Ωs → Finset (TileIndex N₁ N₂))
  | 0 => (r₀, fun ω => Finset.univ.filter fun A => 0 < (gd ω).B A)
  | i + 1 =>
    let q := run_genSeq r₀ ret J θ rs gd i
    let t := gridTime r₀.g (ret (i + 1))
    ({ q.1 with
        k₀ := ret (i + 1)
        z₀ := fun ω => (q.1.st ω (ret (i + 1) - ret i)).2
        H0 := fun ω => q.1.H0 ω + ∑ c ∈ (Finset.range (run_nc N₁ N₂ J i)).filter
          (fun c => run_pass (θ (i + 1)) t (run_dat ret i q.1 ω)
            (run_comp (rs ω) (gd ω) J i (q.2 ω) c) (run_supp (rs ω) (gd ω) J i (q.2 ω) c)),
              run_comp (rs ω) (gd ω) J i (q.2 ω) c },
      fun ω => run_out (gd ω) (q.2 ω) (i + 1) fun P =>
        run_pass (θ (i + 1)) t (run_dat ret i q.1 ω) ((rs ω).Δ P) ((rs ω).supp P))

/-- The multi-leg run of the recursion. -/
def run_genLegs (r₀ : Run L n Ωs) (ret : ℕ → ℕ) (J : ℕ) (θ : ℕ → ℝ)
    (rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂)
    (gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)) : LegRun L n Ωs where
  J := J + 1
  ret := ret
  leg := fun i => (run_genSeq r₀ ret J θ rs gd i).1
  nc := run_nc N₁ N₂ J
  comp := fun i c ω => run_comp (rs ω) (gd ω) J i ((run_genSeq r₀ ret J θ rs gd i).2 ω) c
  supp := fun i c ω => run_supp (rs ω) (gd ω) J i ((run_genSeq r₀ ret J θ rs gd i).2 ω) c
  acc := fun i c ω => run_pass (θ (i + 1)) (gridTime r₀.g (ret (i + 1)))
    (run_dat ret i (run_genSeq r₀ ret J θ rs gd i).1 ω)
    (run_comp (rs ω) (gd ω) J i ((run_genSeq r₀ ret J θ rs gd i).2 ω) c)
    (run_supp (rs ω) (gd ω) J i ((run_genSeq r₀ ret J θ rs gd i).2 ω) c)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The outstanding set of the recursion is that of the graph data for the failure pattern of the
run. -/
private theorem run_genSeq_out (r₀ : Run L n Ωs) (ret : ℕ → ℕ) (J : ℕ) (θ : ℕ → ℝ)
    (rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂)
    (gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)) (ω : GridSpace (Site L) n Ωs)
    (i : ℕ) : (run_genSeq r₀ ret J θ rs gd i).2 ω =
      (gd ω).out (fun j P => ¬ Tests (run_genLegs r₀ ret J θ rs gd) rs (θ j) ω j P) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    ext x
    rw [GraphData.graphs_mem_out_succ, ← ih]
    simp only [run_genSeq, run_out, Finset.mem_filter]
    rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The clock, the energy, the guard and the truncation level are those of the first leg. -/
private theorem run_genSeq_fields (r₀ : Run L n Ωs) (ret : ℕ → ℕ) (h0 : r₀.k₀ = ret 0)
    (J : ℕ) (θ : ℕ → ℝ) (rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂)
    (gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)) (i : ℕ) :
    (run_genSeq r₀ ret J θ rs gd i).1.k₀ = ret i ∧ (run_genSeq r₀ ret J θ rs gd i).1.E = r₀.E ∧
      (run_genSeq r₀ ret J θ rs gd i).1.γ = r₀.γ ∧ (run_genSeq r₀ ret J θ rs gd i).1.gp = r₀.gp ∧
      (run_genSeq r₀ ret J θ rs gd i).1.g = r₀.g ∧ (run_genSeq r₀ ret J θ rs gd i).1.x = r₀.x := by
  induction i with
  | zero => exact ⟨h0, rfl, rfl, rfl, rfl, rfl⟩
  | succ i ih => exact ⟨rfl, ih.2⟩

/-- The components at the end of a leg and their acceptance are functions of the history at the next
return, when the leg and the outstanding set are functions of the history at the last one. -/
private theorem run_comp_meas {ret : ℕ → ℕ} (hret : StrictMono ret) (J : ℕ) (τ t : ℝ)
    {rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂} (hrs : WarmData (ret 0) rs)
    {gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)} (hgB : ∀ ω, (gd ω).B = (rs ω).B)
    (hgd : ∀ ω ω', (gd ω).Gs = (gd ω').Gs ∧ (gd ω).Ga = (gd ω').Ga ∧ (gd ω).U = (gd ω').U ∧
      (gd ω).δ = (gd ω').δ ∧ (gd ω).J = (gd ω').J) (i : ℕ) {r : Run L n Ωs} (hk : r.k₀ = ret i)
    (hB : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀)
    {O : GridSpace (Site L) n Ωs → Finset (TileIndex N₁ N₂)}
    (hO : ∀ s, MeasurableSet[gridPast (ret i)] {ω | O ω = s}) :
    (∀ c, Measurable[gridPast (ret (i + 1))] (fun ω => run_comp (rs ω) (gd ω) J i (O ω) c) ∧
      MeasurableSet[gridPast (ret (i + 1))] {ω | run_pass τ t (run_dat ret i r ω)
        (run_comp (rs ω) (gd ω) J i (O ω) c) (run_supp (rs ω) (gd ω) J i (O ω) c)}) ∧
    ∀ s, MeasurableSet[gridPast (ret (i + 1))] {ω | run_out (gd ω) (O ω) (i + 1) (fun P =>
        run_pass τ t (run_dat ret i r ω) ((rs ω).Δ P) ((rs ω).supp P)) = s} := by
  classical
  have h01 : ret i ≤ ret (i + 1) := hret.monotone (Nat.le_succ i)
  have h00 : ret 0 ≤ ret (i + 1) := hret.monotone (Nat.zero_le _)
  have hG : Measurable[gridPast (ret (i + 1))] fun ω => (run_dat ret i r ω).G := by
    have h := run_datG_meas r hB hz (ret (i + 1) - ret i)
    rwa [hk, Nat.add_sub_cancel' h01] at h
  have hΔ : ∀ P, Measurable[gridPast (ret (i + 1))] fun ω => (rs ω).Δ P := fun P =>
    (run_Δ_meas hrs P).mono (gridPast_mono h00) le_rfl
  have hC : ∀ A s, MeasurableSet[gridPast (ret (i + 1))] {ω | (rs ω).cells A = s} := fun A s =>
    gridPast_mono h00 _ ((hrs A).2.2.2 s)
  have hBm : ∀ A, Measurable[gridPast (ret (i + 1))] fun ω => (gd ω).B A := fun A => by
    simp only [hgB]
    exact (hrs A).1.mono (gridPast_mono h00) le_rfl
  have hO' : ∀ s, MeasurableSet[gridPast (ret (i + 1))] {ω | O ω = s} := fun s =>
    gridPast_mono h01 _ (hO s)
  let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (ret (i + 1))
  obtain ⟨hel, hout⟩ := run_graph_meas hBm hgd hO' (i + 1)
  have hS : ∀ P s, MeasurableSet {ω | (rs ω).supp P = s} := fun P s => by
    refine run_finset_meas (fun x => ?_) s
    simp only [Resid.supp, Finset.mem_biUnion]
    have e : {ω | ∃ A ∈ P, x ∈ (rs ω).cells A} = ⋃ A ∈ P, {ω | x ∈ (rs ω).cells A} := by
      ext ω
      simp
    rw [e]
    exact Finset.measurableSet_biUnion _ fun A _ =>
      run_param_meas (hC A) (p := fun s _ => x ∈ s) fun _ => MeasurableSet.const _
  have hhas : ∀ c, MeasurableSet {ω | run_has (gd ω) J i (O ω) c} := fun c =>
    run_and_meas (MeasurableSet.const _) (hel _)
  have hcomp : ∀ c, Measurable fun ω => run_comp (rs ω) (gd ω) J i (O ω) c := fun c =>
    Measurable.ite (hhas c) (hΔ _) measurable_const
  have hsupp : ∀ c s, MeasurableSet {ω | run_supp (rs ω) (gd ω) J i (O ω) c = s} := fun c s => by
    have e : {ω | run_supp (rs ω) (gd ω) J i (O ω) c = s} =
        ({ω | run_has (gd ω) J i (O ω) c} ∩ {ω | (rs ω).supp (run_set N₁ N₂ c) = s}) ∪
          ({ω | run_has (gd ω) J i (O ω) c}ᶜ ∩ {ω | ∅ = s}) := by
      ext ω
      simp only [run_supp, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      split_ifs with h <;> simp [h]
    rw [e]
    exact ((hhas c).inter (hS _ s)).union ((hhas c).compl.inter (MeasurableSet.const _))
  refine ⟨fun c => ⟨hcomp c, ?_⟩, hout _ fun P => ?_⟩
  · exact run_param_meas (hsupp c) (p := fun S ω => run_pass τ t (run_dat ret i r ω)
      (run_comp (rs ω) (gd ω) J i (O ω) c) S) fun S => run_tests_meas hG (hcomp c) S _ _
  · exact run_param_meas (hS P) (p := fun S ω => run_pass τ t (run_dat ret i r ω)
      ((rs ω).Δ P) S) fun S => run_tests_meas hG (hΔ P) S _ _

/-- Every leg has a real symmetric base matrix, and its base matrix, its start and the outstanding
set are functions of the history at its first node. -/
private theorem run_genSeq_adapted (r₀ : Run L n Ωs) {ret : ℕ → ℕ} (hret : StrictMono ret)
    (h0 : r₀.k₀ = ret 0) (hB : r₀.BaseOK) (hz : Measurable[gridPast r₀.k₀] r₀.z₀)
    (J : ℕ) (θ : ℕ → ℝ) {rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂} (hrs : WarmData (ret 0) rs)
    (hsym : ∀ ω A, RealSym ((rs ω).lr A))
    {gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)} (hgB : ∀ ω, (gd ω).B = (rs ω).B)
    (hgd : ∀ ω ω', (gd ω).Gs = (gd ω').Gs ∧ (gd ω).Ga = (gd ω').Ga ∧ (gd ω).U = (gd ω').U ∧
      (gd ω).δ = (gd ω').δ ∧ (gd ω).J = (gd ω').J) (i : ℕ) :
    (run_genSeq r₀ ret J θ rs gd i).1.BaseOK ∧
      Measurable[gridPast (run_genSeq r₀ ret J θ rs gd i).1.k₀]
        (run_genSeq r₀ ret J θ rs gd i).1.z₀ ∧
      ∀ s, MeasurableSet[gridPast (ret i)] {ω | (run_genSeq r₀ ret J θ rs gd i).2 ω = s} := by
  classical
  induction i with
  | zero =>
    refine ⟨hB, hz, fun s => ?_⟩
    let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (ret 0)
    refine run_finset_meas (fun A => ?_) s
    simp only [run_genSeq, Finset.mem_filter, Finset.mem_univ, true_and, hgB]
    exact measurableSet_lt measurable_const (hrs A).1
  | succ i ih =>
    obtain ⟨iB, iz, iO⟩ := ih
    have hk := (run_genSeq_fields r₀ ret h0 J θ rs gd i).1
    have h01 : ret i ≤ ret (i + 1) := hret.monotone (Nat.le_succ i)
    obtain ⟨hc, hout⟩ := run_comp_meas hret J (θ (i + 1)) (gridTime r₀.g (ret (i + 1))) hrs hgB
      hgd i hk iB iz iO
    refine ⟨⟨?_, fun ω => ?_⟩, ?_, hout⟩
    · have hH : Measurable[gridPast (ret (i + 1))] (run_genSeq r₀ ret J θ rs gd i).1.H0 := by
        have h := iB.1
        rw [hk] at h
        exact h.mono (gridPast_mono h01) le_rfl
      change Measurable[gridPast (ret (i + 1))] _
      let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (ret (i + 1))
      refine Measurable.of_eval_matrix _ fun x z => ?_
      simp only [run_genSeq, Matrix.add_apply, Finset.sum_filter, Matrix.sum_apply]
      refine hH.eval_matrix.add (Finset.measurable_sum _ fun c _ => ?_)
      have h : Measurable fun ω => if run_pass (θ (i + 1)) (gridTime r₀.g (ret (i + 1)))
          (run_dat ret i (run_genSeq r₀ ret J θ rs gd i).1 ω)
          (run_comp (rs ω) (gd ω) J i ((run_genSeq r₀ ret J θ rs gd i).2 ω) c)
          (run_supp (rs ω) (gd ω) J i ((run_genSeq r₀ ret J θ rs gd i).2 ω) c) then
            run_comp (rs ω) (gd ω) J i ((run_genSeq r₀ ret J θ rs gd i).2 ω) c else 0 :=
        Measurable.ite (hc c).2 (hc c).1 measurable_const
      exact h.eval_matrix
    · have hadd : ∀ {A B : Matrix (Site L) (Site L) ℂ}, RealSym A → RealSym B → RealSym (A + B) :=
        fun hA hB => ⟨hA.1.add hB.1, fun x z => by
          rw [Matrix.add_apply, Complex.add_im, hA.2, hB.2, add_zero]⟩
      have hzero : RealSym (0 : Matrix (Site L) (Site L) ℂ) := ⟨isHermitian_zero, fun _ _ => rfl⟩
      change RealSym (_ + _)
      refine hadd (iB.2 ω) (Finset.sum_induction _ RealSym (fun _ _ => hadd) hzero fun c _ => ?_)
      unfold run_comp
      split_ifs
      · exact run_Δ_sym (hsym ω) _
      · exact hzero
    · have h := run_st_meas _ iB iz (ret (i + 1) - ret i)
      rwa [hk, Nat.add_sub_cancel' h01] at h

end Run

section Build

variable {L n N₁ N₂ : ℕ} [NeZero L] [NeZero N₁] [NeZero N₂] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- From a start state at the node `ret 0` and warm residuals, the multi-leg run whose components
are the tested parts of the general recursion. -/
theorem trn_build (r₀ : Run L n Ωs) (ret : ℕ → ℕ) (hret : StrictMono ret) (h0 : r₀.k₀ = ret 0)
    (hB : r₀.BaseOK) (hz : Measurable[gridPast r₀.k₀] r₀.z₀) (Jt : ℕ) (θ : ℕ → ℝ)
    (rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂) (hrs : WarmData (ret 0) rs)
    (hsym : ∀ ω A, RealSym ((rs ω).lr A))
    (gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)) (hgB : ∀ ω, (gd ω).B = (rs ω).B)
    (hgd : ∀ ω ω', (gd ω).Gs = (gd ω').Gs ∧ (gd ω).Ga = (gd ω').Ga ∧ (gd ω).U = (gd ω').U ∧
      (gd ω).δ = (gd ω').δ ∧ (gd ω).J = (gd ω').J ∧ (gd ω).Jt = (gd ω').Jt) :
    ∃ R : LegRun L n Ωs, R.OK ∧ R.leg 0 = r₀ ∧ R.ret = ret ∧ CompGen R rs gd θ Jt := by
  have hgd5 := fun ω ω' => (⟨(hgd ω ω').1, (hgd ω ω').2.1, (hgd ω ω').2.2.1, (hgd ω ω').2.2.2.1,
    (hgd ω ω').2.2.2.2.1⟩ : (gd ω).Gs = (gd ω').Gs ∧ (gd ω).Ga = (gd ω').Ga ∧
      (gd ω).U = (gd ω').U ∧ (gd ω).δ = (gd ω').δ ∧ (gd ω).J = (gd ω').J)
  classical
  have hF := run_genSeq_fields r₀ ret h0 Jt θ rs gd
  have hA := run_genSeq_adapted r₀ hret h0 hB hz Jt θ hrs hsym hgB hgd5
  refine ⟨run_genLegs r₀ ret Jt θ rs gd, ⟨hret, fun i => (hF i).1, fun i => (hF i).2, fun i c => ?_,
    fun i ω => ?_, fun i ω => rfl⟩, rfl, rfl, rfl, fun i hi => ite_eq_right (not_lt.2 hi),
    fun j h1 hJ => ?_⟩
  · exact (run_comp_meas hret Jt (θ (i + 1)) (gridTime r₀.g (ret (i + 1))) hrs hgB hgd5 i
      (hF i).1 (hA i).1 (hA i).2.1 (hA i).2.2).1 c
  · change _ + _ = _ + _
    refine congrArg _ ?_
    unfold LegRun.Δacc
    exact Finset.sum_congr (Finset.filter_congr fun _ _ => Iff.rfl) fun _ _ => rfl
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hnc : run_nc N₁ N₂ Jt i = Fintype.card (Finset (TileIndex N₁ N₂)) := ite_eq_left hJ
    refine ⟨hnc, fun P ω => ?_⟩
    have he : run_has (gd ω) Jt i ((run_genSeq r₀ ret Jt θ rs gd i).2 ω)
        (Fintype.equivFin (Finset (TileIndex N₁ N₂)) P : ℕ) ↔
          (gd ω).Elig (fun j P => ¬ Tests (run_genLegs r₀ ret Jt θ rs gd) rs (θ j) ω j P)
            (i + 1) P := by
      unfold run_has run_elig GraphData.Elig
      rw [run_set_equiv, run_genSeq_out, hnc]
      exact ⟨fun h => h.2, fun h => ⟨Fin.is_lt _, h⟩⟩
    refine ⟨?_, ?_, Iff.rfl⟩
    · change run_comp _ _ _ _ _ _ = _
      unfold run_comp
      rw [run_set_equiv]
      exact if_congr he rfl rfl
    · change run_supp _ _ _ _ _ _ = _
      unfold run_supp
      rw [run_set_equiv]
      exact if_congr he rfl rfl

end Build

/-! ### The reference plus the outstanding residuals, §34.1 -/

section Identity

variable {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The accepted change at the end of leg `i < J` is the change of the light components of level
`i + 1` that pass: with the next outstanding set it makes up the last one. -/
private theorem run_restored (R : LegRun L n Ωs) {rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂}
    {gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)} {θ : ℕ → ℝ} {J : ℕ}
    (hC : CompGen R rs gd θ J) (ω : GridSpace (Site L) n Ωs) {i : ℕ} (hi : i < J) :
    (rs ω).Δ ((gd ω).out (fun j P => ¬ Tests R rs (θ j) ω j P) i) =
      (rs ω).Δ ((gd ω).out (fun j P => ¬ Tests R rs (θ j) ω j P) (i + 1)) + R.Δacc i ω := by
  classical
  obtain ⟨hnc, hc⟩ := hC.2.2 (i + 1) (by omega) hi
  simp only [Nat.add_sub_cancel] at hnc hc
  have h1 := run_out_sum (gd ω) ((gd ω).out (fun j P => ¬ Tests R rs (θ j) ω j P) i) (i + 1)
    (fun P => Tests R rs (θ (i + 1)) ω (i + 1) P) (fun A => (rs ω).lr A + rdiag ((rs ω).dg A))
  have h2 : run_out (gd ω) ((gd ω).out (fun j P => ¬ Tests R rs (θ j) ω j P) i) (i + 1)
      (fun P => Tests R rs (θ (i + 1)) ω (i + 1) P) =
        (gd ω).out (fun j P => ¬ Tests R rs (θ j) ω j P) (i + 1) := by
    ext x
    rw [GraphData.graphs_mem_out_succ]
    simp only [run_out, Finset.mem_filter]
  rw [h2] at h1
  unfold Resid.Δ
  rw [h1]
  refine congrArg _ ?_
  unfold LegRun.Δacc
  rw [Finset.sum_filter, hnc, ← Fin.sum_univ_eq_sum_range (fun c => if R.acc i c ω then
    R.comp i c ω else 0), ← Equiv.sum_comp (Fintype.equivFin (Finset (TileIndex N₁ N₂)))]
  refine Finset.sum_congr rfl fun P _ => ?_
  obtain ⟨c1, c2, c3⟩ := hc P ω
  by_cases he : (gd ω).Elig (fun j P => ¬ Tests R rs (θ j) ω j P) (i + 1) P
  · rw [ite_eq_left he] at c1 c2
    rw [c1, c2] at c3
    rw [c1]
    refine if_congr ?_ rfl rfl
    rw [c3]
    exact ⟨fun h => h.2, fun h => ⟨he, h⟩⟩
  · rw [ite_eq_right he] at c1
    rw [c1, ite_self, ite_eq_right fun h => he h.1]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- While a run is alive its potential moves by the increments of the native diagonal. -/
private theorem run_st_native (r : Run L n Ωs) (ω : GridSpace (Site L) n Ωs) (m : ℕ)
    (h : (r.st ω m).1 = true) (x : Site L) :
    (r.st ω m).2 x = r.z₀ ω x + (gridX r.g r.γ (r.k₀ + m) ω x - gridX r.g r.γ r.k₀ ω x) := by
  classical
  induction m with
  | zero => simp [Run.st, frozenSeq]
  | succ m ih =>
    have hs : r.st ω (m + 1) = if (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x then
        (true, (r.st ω m).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m))
        else (false, (r.st ω m).2) := by
      simp only [Run.st, frozenSeq]
      congr
    have hp : (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x := by
      by_contra hn
      rw [hs, ite_eq_right hn] at h
      exact absurd h (by simp)
    have hX : gridX r.g r.γ (r.k₀ + (m + 1)) ω x = gridX r.g r.γ (r.k₀ + m) ω x +
        Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) * drawAt ω (r.k₀ + m) x := by
      by_cases hk : r.k₀ + m < n
      · have := congrFun (Grid.gridX_succ_sub r.g r.γ (r.k₀ + m) hk ω) x
        rw [Pi.sub_apply] at this
        rw [← this, ← add_assoc]
        ring
      · have hd : drawAt ω (r.k₀ + m) x = 0 := by simp [drawAt, hk]
        rw [hd, mul_zero, add_zero]
        unfold gridX
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    rw [hs, ite_eq_left hp, hX]
    change (r.st ω m).2 x + _ * _ = _
    rw [ih hp.1]
    ring

/-- On a coherent run that reaches the return `j + 1 ≤ J` before the joint stop, the potential of
leg `j` there is the first start plus the increment of the native diagonal. -/
private theorem run_reach_native (R : LegRun L n Ωs) (hR : R.OK) (ω : GridSpace (Site L) n Ωs)
    {j : ℕ} (hj : j < R.J) (hu : R.ret (j + 1) - R.ret 0 ≤ R.uStop ω) (x : Site L) :
    ((R.leg j).st ω (R.ret (j + 1) - R.ret j)).2 x = (R.leg 0).z₀ ω x +
      (gridX (R.leg 0).g (R.leg 0).γ (R.ret (j + 1)) ω x -
        gridX (R.leg 0).g (R.leg 0).γ (R.ret 0) ω x) := by
  obtain ⟨hret, hk, hc, -, -, hz⟩ := id hR
  have hs : ∀ i < R.J, R.ret (i + 1) - R.ret 0 ≤ R.uStop ω →
      ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2 x = (R.leg i).z₀ ω x +
        (gridX (R.leg 0).g (R.leg 0).γ (R.ret (i + 1)) ω x -
          gridX (R.leg 0).g (R.leg 0).γ (R.ret i) ω x) := by
    intro i hi hu
    have hle : R.ret i ≤ R.ret (i + 1) := hret.monotone (Nat.le_succ i)
    have hal : ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).1 = true := by
      have h := jointRun_alive_of_uStop R hR ω (i + 1) (by omega) hu
      have h2 := (uniform_legIdx_ret R hret hi).2
      rw [Nat.add_sub_cancel' (hret.monotone (Nat.zero_le _))] at h2
      rw [h2] at h
      refine h i le_rfl (R.ret (i + 1)) hle ?_
      rw [ite_eq_right (lt_irrefl i), min_self]
    have hs := run_st_native (R.leg i) ω _ hal x
    obtain ⟨-, hγ, -, hg, -⟩ := hc i
    rwa [hk, Nat.add_sub_cancel' hle, hγ, hg] at hs
  induction j with
  | zero => exact hs 0 hj hu
  | succ j ih =>
    have hle : R.ret (j + 1) ≤ R.ret (j + 1 + 1) := hret.monotone (Nat.le_succ _)
    rw [hs _ hj hu, hz, ih (by omega) (by omega)]
    ring

/-- The native matrix is affine in the potential. -/
private theorem run_ctNative_add {Y : ℝ} (hY : Y ≠ 0) (u : ℝ) (v w : Site L → ℝ) :
    ctNative Y u (fun x => v x + w x / Y) = ctNative Y u v + diagonal fun x => ((w x : ℝ) : ℂ) := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  simp only [ctNative, Sampling.torusHam, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.map_apply, diagonal_apply, smul_eq_mul]
  split_ifs
  · push_cast
    field_simp
    ring
  · simp

/-- On a coherent run with the tested components, a native matrix that is at the start the reference
plus the outstanding residuals is so at every return reached before the joint stop. -/
private theorem run_native_id (R : LegRun L n Ωs) (hR : R.OK)
    {rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂}
    {gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)} {θ : ℕ → ℝ} {J : ℕ}
    (hC : CompGen R rs gd θ J) {Y u : ℝ} (hY : Y ≠ 0) (ω : GridSpace (Site L) n Ωs)
    (v₀ : Site L → ℝ) (h0 : ctNative Y u v₀ = respHam' ((R.leg 0).H0 ω) ((R.leg 0).z₀ ω) +
      (rs ω).Δ ((gd ω).out (fun j P => ¬ Tests R rs (θ j) ω j P) 0)) {j : ℕ} (hj : j ≤ J)
    (hu : R.ret (j + 1) - R.ret 0 ≤ R.uStop ω) :
    ctNative Y u (fun x => v₀ x + (gridX (R.leg 0).g (R.leg 0).γ (R.ret (j + 1)) ω x -
        gridX (R.leg 0).g (R.leg 0).γ (R.ret 0) ω x) / Y) =
      respHam' ((R.leg j).H0 ω) ((R.leg j).st ω (R.ret (j + 1) - R.ret j)).2 +
        (rs ω).Δ ((gd ω).out (fun j P => ¬ Tests R rs (θ j) ω j P) j) := by
  have hH : ∀ i ≤ J, (R.leg i).H0 ω +
      (rs ω).Δ ((gd ω).out (fun j P => ¬ Tests R rs (θ j) ω j P) i) =
      (R.leg 0).H0 ω + (rs ω).Δ ((gd ω).out (fun j P => ¬ Tests R rs (θ j) ω j P) 0) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih (by omega), run_restored R hC ω (Nat.lt_of_succ_le hi), hR.2.2.2.2.1]
      abel
  have hZ := funext (run_reach_native R hR ω (j := j) (by rw [hC.1]; omega) hu)
  rw [run_ctNative_add hY, h0, hZ]
  unfold respHam'
  rw [add_right_comm _ _ ((rs ω).Δ _), add_right_comm _ _ ((rs ω).Δ _), hH j hj, add_assoc]
  congr 1
  rw [diagonal_add]
  congr 1
  funext x
  push_cast
  ring

end Identity

/-! ### Tails of centered Gaussian variables -/

section Tail

/-- Each closed half line that ends at zero has mass at least one half under a centered Gaussian
law. -/
private theorem run_half (v : NNReal) : 1 / 2 ≤ gaussianReal 0 v {t | 0 ≤ t} ∧
    1 / 2 ≤ gaussianReal 0 v {t | t ≤ 0} := by
  have h1 : gaussianReal 0 v {t | t ≤ 0} = gaussianReal 0 v {t | 0 ≤ t} := by
    have h := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at h
    have h2 := Measure.map_apply (μ := gaussianReal 0 v) (f := fun x : ℝ => -x) measurable_neg
      (measurableSet_le measurable_id measurable_const : MeasurableSet {t : ℝ | t ≤ 0})
    rw [h] at h2
    rw [h2]
    congr 1
    ext t
    simp
  have h2 : (1 : ENNReal) ≤ gaussianReal 0 v {t | 0 ≤ t} + gaussianReal 0 v {t | 0 ≤ t} := by
    conv_rhs => rw [← h1]
    rw [h1]
    calc (1 : ENNReal) = gaussianReal 0 v Set.univ := measure_univ.symm
      _ ≤ gaussianReal 0 v ({t | 0 ≤ t} ∪ {t | t ≤ 0}) :=
          measure_mono fun t _ => le_total 0 t
      _ ≤ _ := (measure_union_le _ _).trans_eq (by rw [h1])
  have h3 : 1 / 2 ≤ gaussianReal 0 v {t | 0 ≤ t} := by
    rw [← two_mul] at h2
    exact ENNReal.div_le_of_le_mul' h2
  exact ⟨h3, h1 ▸ h3⟩

/-- The tail beyond one of a centered Gaussian law of variance at most `1/m`. -/
private theorem run_gauss_tail {v : NNReal} {m : ℝ} (hm : 0 < m) (hv : (v : ℝ) ≤ 1 / m) :
    gaussianReal 0 v {t | 1 < |t|} ≤ ENNReal.ofReal (2 * Real.exp (-m / 2)) := by
  have hmgf : ∀ t : ℝ, mgf (fun s : ℝ => s) (gaussianReal 0 v) t = Real.exp (v * t ^ 2 / 2) :=
    fun t => by simp [mgf_gaussianReal (p := gaussianReal 0 v) (X := fun s : ℝ => s)
      (μ := 0) (v := v) HasLaw.id]
  have hvm : (v : ℝ) * m ^ 2 / 2 ≤ m / 2 := by
    have h := mul_le_mul_of_nonneg_right hv (sq_nonneg m)
    have e : 1 / m * m ^ 2 = m := by field_simp
    linarith
  have hup : (gaussianReal 0 v).real {t : ℝ | 1 ≤ id t} ≤ Real.exp (-m / 2) := by
    refine (measure_ge_le_exp_mul_mgf 1 hm.le (integrable_exp_mul_gaussianReal m)).trans ?_
    rw [hmgf, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hlo : (gaussianReal 0 v).real {t : ℝ | id t ≤ -1} ≤ Real.exp (-m / 2) := by
    refine (measure_le_le_exp_mul_mgf (-1) (neg_nonpos.2 hm.le)
      (integrable_exp_mul_gaussianReal (-m))).trans ?_
    rw [hmgf, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [neg_sq m])
  have hsub : {t : ℝ | 1 < |t|} ⊆ {t : ℝ | 1 ≤ id t} ∪ {t : ℝ | id t ≤ -1} := by
    intro t (ht : 1 < |t|)
    rcases lt_abs.1 ht with h | h
    · exact Or.inl h.le
    · exact Or.inr (show t ≤ -1 by linarith)
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [measureReal_mono (μ := gaussianReal 0 v) hsub,
    measureReal_union_le (μ := gaussianReal 0 v) {t : ℝ | 1 ≤ id t} {t : ℝ | id t ≤ -1}]

/-- The tail of a variable is at most four times the tail after an independent centered Gaussian
increment. -/
private theorem run_tail_back {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b : Ω → ℝ}
    (h : IndepFun a b μ) (hb : Measurable b) {v : NNReal} (hl : μ.map b = gaussianReal 0 v) :
    μ {ω | 1 < |a ω|} ≤ 4 * μ {ω | 1 < |a ω + b ω|} := by
  have key : ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B → 1 / 2 ≤ gaussianReal 0 v B →
      (∀ s ∈ A, ∀ t ∈ B, 1 < |s + t|) → μ (a ⁻¹' A) ≤ 2 * μ {ω | 1 < |a ω + b ω|} := by
    intro A B hA hB hv hAB
    have h1 := h.measure_inter_preimage_eq_mul A B hA hB
    rw [← hl, Measure.map_apply hb hB] at hv
    have h2 : μ (a ⁻¹' A) * (1 / 2) ≤ μ {ω | 1 < |a ω + b ω|} :=
      (mul_le_mul' le_rfl hv).trans (h1 ▸ measure_mono fun ω hω => hAB _ hω.1 _ hω.2)
    calc μ (a ⁻¹' A) = 2 * (μ (a ⁻¹' A) * (1 / 2)) := by
          rw [mul_left_comm, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
            mul_one]
      _ ≤ _ := mul_le_mul' le_rfl h2
  have h1 := key (A := {s | 1 < s}) (B := {t | 0 ≤ t})
    (measurableSet_lt measurable_const measurable_id)
    (measurableSet_le measurable_const measurable_id) (run_half v).1
    fun s hs t ht => lt_abs.2 (Or.inl (by simp only [Set.mem_ofPred_eq] at hs ht; linarith))
  have h2 := key (A := {s | s < -1}) (B := {t | t ≤ 0})
    (measurableSet_lt measurable_id measurable_const)
    (measurableSet_le measurable_id measurable_const) (run_half v).2
    fun s hs t ht => lt_abs.2 (Or.inr (by simp only [Set.mem_ofPred_eq] at hs ht; linarith))
  have hsub : {ω | 1 < |a ω|} ⊆ a ⁻¹' {s | 1 < s} ∪ a ⁻¹' {s | s < -1} := fun ω hω => by
    rcases lt_abs.1 (show 1 < |a ω| from hω) with h | h
    · exact Or.inl h
    · exact Or.inr (show a ω < -1 by linarith)
  calc μ {ω | 1 < |a ω|} ≤ _ := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ 2 * μ {ω | 1 < |a ω + b ω|} + 2 * μ {ω | 1 < |a ω + b ω|} := add_le_add h1 h2
    _ = 4 * μ {ω | 1 < |a ω + b ω|} := by rw [← add_mul]; norm_num

end Tail

/-! ### The rows of the cutoff -/

section Rows

/-- The number of ordinary levels is at most `Λ + 2`. -/
private theorem run_level_count {C₁ R M : ℝ} (hM : 1 ≤ M) (hC : 1 ≤ C₁ * Real.log M)
    (hR : Real.exp 1 ≤ R) : (pathH C₁ R M : ℝ) ≤ Real.log M + 2 := by
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg hM
  have h1 : dPow M (-(4 / 100)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_rpow hM (by norm_num)) (by norm_num)
  have h2 : M ≤ R ^ ⌈Real.log M⌉₊ := by
    calc M = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp ⌈Real.log M⌉₊ := Real.exp_le_exp.2 (Nat.le_ceil _)
      _ = Real.exp 1 ^ ⌈Real.log M⌉₊ := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le hR _
  have h3 : ⌈Real.log M⌉₊ + 1 ∈
      {l : ℕ | 1 ≤ l ∧ M * dPow M (-(4 / 100)) ≤ levelTime C₁ R M l} := by
    refine ⟨Nat.le_add_left _ _, ?_⟩
    unfold levelTime
    rw [Nat.add_sub_cancel]
    calc M * dPow M (-(4 / 100)) ≤ M := mul_le_of_le_one_right (by linarith) h1
      _ ≤ R ^ ⌈Real.log M⌉₊ := h2
      _ ≤ _ := le_mul_of_one_le_left (by linarith) hC
  have h4 : pathH C₁ R M ≤ ⌈Real.log M⌉₊ + 1 := Nat.sInf_le h3
  have h5 : (pathH C₁ R M : ℝ) ≤ ⌈Real.log M⌉₊ + 1 := by exact_mod_cast h4
  linarith [Nat.ceil_lt_add_one hΛ]

/-- The conditions on the constants for the cutoff. -/
private theorem run_order (lo : TrnLow) (hlo : lo.OK) : InOrder fun pr _ M =>
    0 < pr.cv ∧ pr.cv ≤ lo.cq / 1000 ∧ (lvJ pr M : ℝ) ≤ Real.log M + 2 ∧
      1 ≤ Real.log M ∧ Real.log M ≤ lastTime M := by
  have hcq : 0 < lo.cq := by
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩, -⟩ := hlo
    exact h
  have hc0 : (0 : ℝ) < lo.cq / 1000 := by positivity
  unfold InOrder
  refine Eventually.of_forall fun k => Eventually.of_forall fun H₁ => Eventually.of_forall fun τ =>
    Eventually.of_forall fun α => Eventually.of_forall fun H₂ => Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with C₁ hC
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with Rs hR
  refine Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ => Eventually.of_forall
    fun H₃ e _ => ?_
  filter_upwards [Ioc_mem_nhdsGT hc0] with cv hcv
  refine Eventually.of_forall fun AF => Eventually.of_forall fun N0 => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound one_pos] with M hM hΛ hl
  refine ⟨hcv.1, hcv.2, run_level_count hM (by nlinarith) hR, hΛ, ?_⟩
  have hM0 : 0 < M := by linarith
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg hM0.le _),
    one_mul] at hl
  refine hl.trans ?_
  have e : lastTime M = M ^ (1 + -(1 / 10 ^ 8) : ℝ) := by
    unfold lastTime dPow Transmission.transD
    rw [Real.rpow_add hM0, Real.rpow_one, ← Real.rpow_mul hM0.le]
    norm_num
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)

/-- `8NVe^{−m/2} ≤ V^{−61}` for `p = 1 + log V ≤ m/1000` and `N ≤ p + 502`. -/
private theorem run_cut_row {V m N : ℝ} (hV : 1 ≤ V) (hp : 1000 * (1 + Real.log V) ≤ m)
    (hN : N ≤ 1 + Real.log V + 502) :
    N * (V * (4 * (2 * Real.exp (-m / 2)))) ≤ V ^ (-61 : ℝ) := by
  have hV0 : 0 < V := by linarith
  set q := Real.log V with hq
  have hq0 : 0 ≤ q := Real.log_nonneg hV
  have h1 : 8 * N ≤ Real.exp (438 * (1 + q)) := by
    have h := Real.add_one_le_exp (219 * (1 + q))
    have e : Real.exp (438 * (1 + q)) = Real.exp (219 * (1 + q)) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [e]
    nlinarith
  rw [Real.rpow_def_of_pos hV0, ← hq]
  calc N * (V * (4 * (2 * Real.exp (-m / 2)))) = 8 * N * (V * Real.exp (-m / 2)) := by ring
    _ ≤ Real.exp (438 * (1 + q)) * (V * Real.exp (-m / 2)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Real.exp (438 * (1 + q) + (q + -m / 2)) := by
        rw [Real.exp_add, Real.exp_add, hq, Real.exp_log hV0]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

end Rows

/-! ### The native matrix at the returns and the cutoff, §34.1–§34.2 -/

/-- One evolution: no draw is truncated, and the native matrix is the reference plus the outstanding
residuals at every reached return. -/
private theorem run_native_host {lo : TrnLow} (hCF : 0 ≤ lo.CF) (hcq : 0 < lo.cq) {pr : CenPar}
    {e M : ℝ} {h : TrnHost} (hOK : h.OK lo pr e M) :
    h.μ h.Untrᶜ ≤ h.small ∧ ∀ ω ∈ h.warm ∩ h.Untr, ∀ j, 1 ≤ j → j ≤ lvJ pr M + 500 → h.Reach ω j →
      ctNative h.Y h.u (h.v ω (h.R.ret j)) =
        h.Href ω (j - 1) (h.R.ret j) + (h.rs ω).Δ (h.outAt pr M ω (j - 1)) := by
  have hY : h.Y ≠ 0 := by
    have h1 : lo.cq ≤ h.Y := hOK.range.2.1
    exact (hcq.trans_le h1).ne'
  refine ⟨?_, fun ω hω j h1 hj hr => ?_⟩
  · obtain ⟨Ng, hN⟩ := hOK.hyps
    obtain ⟨-, -, -, -, ⟨-, -, -, -, hVN, -, -, hcap, -⟩, -, -⟩ := hN 0
    have hn : 0 < h.n := (Nat.zero_le _).trans_lt hOK.nodes.2
    have hV : (1 : ℝ) ≤ (h.L : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ h.L := by exact_mod_cast NeZero.one_le
      nlinarith
    have hNg : 1 ≤ Ng := hV.trans hVN
    have hD : (91 : ℝ) ≤ max (lo.pow + 2) (pr.AF + 4) := by
      refine le_trans ?_ (le_max_left _ _)
      change (91 : ℝ) ≤ 88 + lo.CF + 3 + 2
      linarith
    set D := max (lo.pow + 2) (pr.AF + 4)
    have hsub : h.Untrᶜ ⊆ (truncEvent (ι := Site h.L) (n := h.n) (Ωs := h.Ωs)
        (truncCap (Fintype.card (Site h.L)) h.n Ng D))ᶜ := by
      refine Set.compl_subset_compl.2 fun ω hω k hk x => ?_
      simp only [drawAt, dite_eq_left hk]
      exact (hω ⟨k, hk⟩ x).trans hcap
    refine (measure_mono hsub).trans ((truncEvent_compl_le h.P hn hNg (by linarith)).trans ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    calc Ng ^ (-(D + 2)) ≤ Ng ^ (-61 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNg (by linarith)
      _ ≤ ((h.L : ℝ) ^ 2) ^ (-61 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hVN (by norm_num)
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact run_native_id h.R hOK.coh hOK.comp hY ω (h.v₀ ω) (hOK.native ω hω.1) (by omega) hr

/-- No draw is truncated, and on such a history the native matrix is the reference plus the
outstanding residuals at every reached return. -/
theorem trn_native_id' (lo : TrnLow) (hlo : lo.OK) : ForTrn' lo fun _ pr _ M h =>
    h.μ h.Untrᶜ ≤ h.small ∧ ∀ ω ∈ h.warm ∩ h.Untr, ∀ j, 1 ≤ j → j ≤ lvJ pr M + 500 → h.Reach ω j →
      ctNative h.Y h.u (h.v ω (h.R.ret j)) =
        h.Href ω (j - 1) (h.R.ret j) + (h.rs ω).Δ (h.outAt pr M ω (j - 1)) := by
  have hCF : 0 ≤ lo.CF := by
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩, -⟩ := hlo
    exact h
  have hcq : 0 < lo.cq := by
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩, -⟩ := hlo
    exact h
  exact inLow_range.mono fun kt _ c _ pr _ _ _ _ hOK =>
    run_native_host (lo := lo.warm kt c pr.H₂) hCF hcq hOK

/-- One evolution: the native potential is at most one at every return. -/
private theorem run_cutoff_host {lo : TrnLow} (hcq : 0 < lo.cq) {pr : CenPar} {e M : ℝ}
    (hp : 0 < pr.cv ∧ pr.cv ≤ lo.cq / 1000 ∧ (lvJ pr M : ℝ) ≤ Real.log M + 2 ∧
      1 ≤ Real.log M ∧ Real.log M ≤ lastTime M) {h : TrnHost} (hOK : h.OK lo pr e M) :
    h.μ (h.Phys pr M)ᶜ ≤ h.small := by
  classical
  obtain ⟨hcv, hcv', hJ, hΛ, hlast⟩ := hp
  have hY1 : lo.cq ≤ h.Y := hOK.range.2.1
  have hY : 0 < h.Y := hcq.trans_le hY1
  have hp1 : 1 ≤ pVol h.L := hOK.range.1.2.2.2.1
  obtain ⟨hv1, hv2⟩ := hOK.vol
  have hK : 0 < h.K M := by
    by_contra hn
    nlinarith [mul_nonneg hcv.le (sub_nonneg.2 (not_lt.1 hn))]
  have hm0 : h.mass M = h.K M * h.Y := (div_mul_cancel₀ _ hY.ne').symm
  have hm : 0 < h.mass M := hm0 ▸ mul_pos hK hY
  have hpm : 1000 * pVol h.L ≤ h.mass M := by
    have h1 : pr.cv * h.K M ≤ lo.cq / 1000 * h.K M := mul_le_mul_of_nonneg_right hcv' hK.le
    have h2 : lo.cq * h.K M ≤ h.Y * h.K M := mul_le_mul_of_nonneg_right hY1 hK.le
    linarith
  have hγ : 0 < (h.R.leg 0).γ := by
    rw [hOK.scale.2]
    exact one_div_pos.2 hK
  have hret := hOK.coh.1.monotone
  have hkn : h.R.ret (lvJ pr M + 500) < h.n := hOK.nodes.2
  -- the tail at the last return
  have hend : ∀ x, h.μ {ω | 1 < |h.v ω (h.R.ret (lvJ pr M + 500)) x|} ≤
      ENNReal.ofReal (2 * Real.exp (-h.mass M / 2)) := by
    intro x
    set s := Real.toNNReal ((1 - Real.exp (-pathJ pr.C₁ pr.Rs M) / h.Y) / h.mass M) with hs
    have hs1 : (s : ℝ) ≤ 1 / h.mass M := by
      rw [hs, Real.coe_toNNReal']
      refine max_le (div_le_div_of_nonneg_right ?_ hm.le) (by positivity)
      linarith [div_nonneg (Real.exp_pos (-pathJ pr.C₁ pr.Rs M)).le hY.le]
    have hE : MeasurableSet {t : ℝ | 1 < |t|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have h1 := (measurePreserving_eval (fun _ : Site h.L => gaussianReal 0 s) x).measure_preimage
      hE.nullMeasurableSet
    have h2 := hOK.law.2
    rw [← hs] at h2
    rw [← h2, Measure.map_apply hOK.law.1 (hE.preimage (measurable_pi_apply x))] at h1
    exact h1.trans_le (run_gauss_tail hm hs1)
  -- an earlier return: the increment up to the last one is centered and independent of the past
  have hall : ∀ j ∈ Finset.Icc 1 (lvJ pr M + 500), ∀ x, h.μ {ω | 1 < |h.v ω (h.R.ret j) x|} ≤
      4 * ENNReal.ofReal (2 * Real.exp (-h.mass M / 2)) := by
    intro j hj x
    have hj2 := (Finset.mem_Icc.1 hj).2
    set k := h.R.ret j with hk
    set k' := h.R.ret (lvJ pr M + 500) with hk'
    have hkk : k ≤ k' := hret hj2
    set g := (h.R.leg 0).g
    set γ := (h.R.leg 0).γ
    have hX : ∀ i ≤ k, Measurable[gridPast k] fun ω : h.Ω => gridX g γ i ω x := fun i hi =>
      (measurable_pi_apply x).comp (PathWarm.tsEvent_gridX_measurable g γ hi)
    have h0k : h.R.ret 0 ≤ k := hret (Nat.zero_le _)
    have hv : Measurable[gridPast k] fun ω => h.v ω k x := by
      have h1 : Measurable[gridPast k] fun ω => h.v₀ ω x :=
        (measurable_pi_apply x).comp (hOK.warmData.2.1.mono (gridPast_mono h0k) le_rfl)
      let _ : MeasurableSpace h.Ω := gridPast k
      exact h1.add (((hX k le_rfl).sub (hX _ h0k)).div_const _)
    obtain ⟨hind, hlaw⟩ := gridX_increment (ι := Site h.L) h.P g hγ
      ⟨k, by omega⟩ ⟨k', by omega⟩ hkk
    set s := (remVar γ (g.time ⟨k, by omega⟩) - remVar γ (g.time ⟨k', by omega⟩)).toNNReal
    have hw : Measurable fun (ω : h.Ω) y => gridX g γ k' ω y - gridX g γ k ω y :=
      ((PathWarm.tsEvent_gridX_measurable g γ (le_refl k')).mono (gridPast_le _) le_rfl).sub
        ((PathWarm.tsEvent_gridX_measurable g γ (le_refl k)).mono (gridPast_le _) le_rfl)
    have hf : Measurable fun w : Site h.L → ℝ => h.Y⁻¹ * w x :=
      (measurable_pi_apply x).const_mul _
    set b : h.Ω → ℝ := fun ω => h.Y⁻¹ * (gridX g γ k' ω x - gridX g γ k ω x) with hb
    have hbm : Measurable b := hf.comp hw
    obtain ⟨v, hbl⟩ : ∃ v : NNReal, h.μ.map b = gaussianReal 0 v := by
      have h1 := Measure.map_map (μ := h.μ) hf hw
      have h2 := Measure.map_map (μ := Measure.pi fun _ : Site h.L => gaussianReal 0 s)
        (measurable_const_mul h.Y⁻¹) (measurable_pi_apply x)
      rw [(measurePreserving_eval (fun _ : Site h.L => gaussianReal 0 s) x).map_eq,
        gaussianReal_map_const_mul, mul_zero] at h2
      exact ⟨_, h1.symm.trans ((congrArg (Measure.map _) hlaw).trans h2.symm)⟩
    have hib : IndepFun (fun ω => h.v ω k x) b h.μ :=
      indep_of_indep_of_le_left (indep_of_indep_of_le_right hind
        (Measurable.comap_le (hf.comp (comap_measurable _)))) hv.comap_le
    have h1 := run_tail_back hib hbm hbl
    refine h1.trans (mul_le_mul' le_rfl ?_)
    have h2 : ∀ ω, h.v ω k x + b ω = h.v ω k' x := fun ω => by
      simp only [CenHost.v, hb]
      field_simp
      ring
    simp only [h2]
    exact hend x
  -- the union over the returns and the sites
  have hsub : (h.Phys pr M)ᶜ ⊆ ⋃ j ∈ Finset.Icc 1 (lvJ pr M + 500), ⋃ x : Site h.L,
      {ω | 1 < |h.v ω (h.R.ret j) x|} := by
    intro ω hω
    simp only [TrnHost.Phys, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
    push Not at hω
    obtain ⟨j, hj, x, hx⟩ := hω
    exact Set.mem_biUnion hj (Set.mem_iUnion.2 ⟨x, hx⟩)
  have hcard : (Fintype.card (Site h.L) : ℝ) = (h.L : ℝ) ^ 2 := by
    simp [Fintype.card_prod, ZMod.card, sq]
  have hV : (1 : ℝ) ≤ (h.L : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ h.L := by exact_mod_cast NeZero.one_le
    nlinarith
  have hrow := run_cut_row (N := ((lvJ pr M + 500 : ℕ) : ℝ)) hV hpm (by
    have h1 : 1 + Real.log ((h.L : ℝ) ^ 2) = pVol h.L := rfl
    rw [h1]
    push_cast
    linarith)
  calc h.μ (h.Phys pr M)ᶜ ≤ ∑ j ∈ Finset.Icc 1 (lvJ pr M + 500), ∑ _x : Site h.L,
        4 * ENNReal.ofReal (2 * Real.exp (-h.mass M / 2)) :=
          (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun j hj => (measure_iUnion_fintype_le _ _).trans
              (Finset.sum_le_sum fun x _ => hall j hj x)))
    _ = ENNReal.ofReal (((lvJ pr M + 500 : ℕ) : ℝ) * ((h.L : ℝ) ^ 2 *
          (4 * (2 * Real.exp (-h.mass M / 2))))) := by
        rw [Finset.sum_const, Finset.sum_const, Nat.card_Icc, Finset.card_univ, nsmul_eq_mul,
          nsmul_eq_mul, ← hcard, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, Nat.add_sub_cancel]
        norm_num
    _ ≤ h.small := ENNReal.ofReal_le_ofReal hrow

/-- The native potential is at most one at every return. -/
theorem trn_cutoff' (lo : TrnLow) (hlo : lo.OK)
    : ForTrn' lo fun _ pr _ M h => h.μ (h.Phys pr M)ᶜ ≤ h.small := by
  have hcq : 0 < lo.cq := by
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩, -⟩ := hlo
    exact h
  exact (InLow.of_order (run_order lo hlo)).mono fun kt _ c _ pr _ _ hp _ hOK =>
    run_cutoff_host (lo := lo.warm kt c pr.H₂) hcq hp hOK

/-! ### Evolutions at the low data of the outputs -/

/-- An evolution at the low data of the start is one at the low data of the outputs, for `c` beyond
the constants of the start. -/
theorem run_host_out {h : TrnHost} {lo : TrnLow} {pr : CenPar} {e M kt c H : ℝ}
    (ok : h.OK (lo.warm kt c H) pr e M) (sl cx : ℝ) (hq : 0 ≤ lo.qg) (hqq : lo.qg ≤ 1 / 4)
    (hC : lo.Cent ≤ c) (hb : 1 / c ≤ lo.b) (hB : lo.B ≤ c) :
    h.OK (lo.out kt sl c cx H) pr e M := by
  obtain ⟨Ng, hN⟩ := ok.hyps
  have hγ : 0 ≤ (h.R.leg 0).γ := (hN 0).2.2.2.2.1.1.le
  exact { ok with
    hyps := ok.hyps
    entrance := fun ω hω => ⟨lowAt_weaker (by norm_num) (chain_time_nonneg _ _)
      (mass_nonneg_of_hyps hγ ω _) hq hqq hC hb hB (ok.entrance ω hω).1, (ok.entrance ω hω).2⟩ }

/-- A statement about every evolution at the low data of the outputs holds in the new order. -/
theorem run_of_out {lo : TrnLow} (hlo : lo.OK) {Q : TrnLow → CenPar → ℝ → ℝ → TrnHost → Prop}
    (h : InLow fun kt sl c cx pr e M => ∀ h : TrnHost, h.OK (lo.out kt sl c cx pr.H₂) pr e M →
      Q (lo.out kt sl c cx pr.H₂) pr e M h) : ForTrn' lo Q := by
  have hlo' := hlo
  obtain ⟨⟨-, -, -, -, -, -, -, -, a9, a10, -, a12, -⟩, -⟩ := hlo'
  have h0 : InLow fun kt sl c cx pr e M => ∀ h : TrnHost, h.OK (lo.warm kt c pr.H₂) pr e M →
      h.OK (lo.out kt sl c cx pr.H₂) pr e M := by
    unfold InLow
    refine Eventually.of_forall fun kt => Eventually.of_forall fun sl => ?_
    filter_upwards [eventually_ge_atTop lo.Cent, eventually_ge_atTop (1 / lo.b),
      eventually_ge_atTop lo.B] with c h1 h2 h3
    refine Eventually.of_forall fun cx => ?_
    exact (trn_order lo hlo).mono fun pr e M _ h ok =>
      run_host_out ok sl cx a9 (by linarith) h1 (by
        have hc : 0 < c := (one_div_pos.2 a12).trans_le h2
        rw [div_le_iff₀ hc, mul_comm, ← div_le_iff₀ a12]
        exact h2) h3
  exact (InLow.and h0 h).mono fun _ _ _ _ _ _ _ H k ok => H.2 k (H.1 k ok)

end Anderson2D.Trans
