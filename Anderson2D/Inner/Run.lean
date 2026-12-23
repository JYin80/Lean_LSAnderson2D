module

public import Anderson2D.Inner.Host
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Return.JointRun

/-!
# The run of the central evolution

The multi-leg run whose components are the tested actual components, and the native matrix at the
returns, §33.3.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Inner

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

/-- A component of the actual graph of level `j` on `O` that is light. -/
def run_elig (D : GraphData α) (O : Finset α) (j : ℕ) (P : Finset α) : Prop :=
  P ∈ comps (D.act j) O ∧ D.Light j P

open Classical in
/-- One level of the outstanding set, for the set `pass` of passing components. -/
def run_out (D : GraphData α) (O : Finset α) (j : ℕ) (pass : Finset α → Prop) : Finset α :=
  O.filter fun x => ¬ D.Light j (compOf (D.act j) O x) ∨ ¬ pass (compOf (D.act j) O x)

/-- With fixed edges, thresholds and number of levels, the light components of a measurable set and
the next outstanding set are measurable functions of the costs. -/
private theorem run_graph_meas {Ω : Type*} [MeasurableSpace Ω] {D : Ω → GraphData α} {J : ℕ}
    (hB : ∀ x, Measurable fun ω => (D ω).B x)
    (hD : ∀ ω ω', (D ω).Gs = (D ω').Gs ∧ (D ω).Ga = (D ω').Ga ∧ (D ω).U = (D ω').U ∧
      (D ω).δ = (D ω').δ ∧ (D ω).J = J)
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
        staticSel (D ω₀).Gs (D ω).B (fun j => (D ω₀).δ * (D ω₀).U j) J := by
      intro ω
      obtain ⟨h1, -, h3, h4, h5⟩ := hD ω ω₀
      rw [GraphData.marked, h1, h3, h4, h5]
    simp only [e]
    exact run_static_meas _ _ hB J s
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
    have e : {ω | (D ω).Light j P} = {ω | j ≤ J → ∀ x ∈ P, x ∉ (D ω).marked} ∩
        {ω | ∑ x ∈ P, (D ω).B x ≤ (D ω₀).U j} := by
      ext ω
      obtain ⟨-, -, h3, -, h5⟩ := hD ω ω₀
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      unfold GraphData.Light GraphData.wt
      rw [h3, h5]
    rw [e]
    exact (run_param_meas hm (p := fun m _ => j ≤ J → ∀ x ∈ P, x ∉ m)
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

/-! ### The recursion of the run, §33.4 -/

/-- The set of supertiles of index `c`. -/
def run_set (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] (c : ℕ) : Finset (TileIndex N₁ N₂) :=
  if h : c < Fintype.card (Finset (TileIndex N₁ N₂)) then
    (Fintype.equivFin (Finset (TileIndex N₁ N₂))).symm ⟨c, h⟩ else ∅

omit [NeZero L] in
/-- The set of the index of `P` is `P`. -/
private theorem run_set_equiv (P : Finset (TileIndex N₁ N₂)) :
    run_set N₁ N₂ (Fintype.equivFin (Finset (TileIndex N₁ N₂)) P : ℕ) = P := by
  unfold run_set
  rw [dite_eq_left (Fin.is_lt _)]
  exact Equiv.symm_apply_apply _ _

/-- The number of components at the end of leg `i`: every set has an index, and there is no
component after level `J`. -/
def run_nc (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] (J i : ℕ) : ℕ :=
  if i < J then Fintype.card (Finset (TileIndex N₁ N₂)) else 0

/-- The component `c` at the end of leg `i` is present: its set is a light component of the actual
graph of level `i + 1` on the outstanding set `O`. -/
def run_has (D : GraphData (TileIndex N₁ N₂)) (J i : ℕ) (O : Finset (TileIndex N₁ N₂)) (c : ℕ) :
    Prop :=
  c < run_nc N₁ N₂ J i ∧ run_elig D O (i + 1) (run_set N₁ N₂ c)

open Classical in
/-- The change carried by the component `c` at the end of leg `i`. -/
def run_comp (r : Resid L N₁ N₂) (D : GraphData (TileIndex N₁ N₂)) (J i : ℕ)
    (O : Finset (TileIndex N₁ N₂)) (c : ℕ) : Matrix (Site L) (Site L) ℂ :=
  if run_has D J i O c then r.Δ (run_set N₁ N₂ c) else 0

open Classical in
/-- The support of the component `c` at the end of leg `i`. -/
def run_supp (r : Resid L N₁ N₂) (D : GraphData (TileIndex N₁ N₂)) (J i : ℕ)
    (O : Finset (TileIndex N₁ N₂)) (c : ℕ) : Finset (Site L) :=
  if run_has D J i O c then r.supp (run_set N₁ N₂ c) else ∅

/-- The two inverse tests at every site, at the state `d` of time `t`. -/
def run_pass (τ t : ℝ) (d : RespData L) (Δ : Matrix (Site L) (Site L) ℂ) (S : Finset (Site L)) :
    Prop :=
  ∀ x, InverseTests d Δ S x (Real.exp (5 * τ * t)) (Real.exp (-(2 * τ * t)))

/-- The state of leg `r` at the node `ret (i + 1)`, for a leg that starts at `ret i`. -/
def run_dat (ret : ℕ → ℕ) (i : ℕ) (r : Run L n Ωs) (ω : GridSpace (Site L) n Ωs) : RespData L :=
  r.dat ω (ret (i + 1) - ret i)

open Classical in
/-- The leg and the outstanding set at each level. The next leg starts from the current potential on
the base matrix restored by the accepted components. -/
def run_seq (r₀ : Run L n Ωs) (ret : ℕ → ℕ) (J : ℕ) (τ : ℝ)
    (rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂)
    (gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)) :
    ℕ → Run L n Ωs × (GridSpace (Site L) n Ωs → Finset (TileIndex N₁ N₂))
  | 0 => (r₀, fun ω => Finset.univ.filter fun A => 0 < (gd ω).B A)
  | i + 1 =>
    let q := run_seq r₀ ret J τ rs gd i
    let t := gridTime r₀.g (ret (i + 1))
    ({ q.1 with
        k₀ := ret (i + 1)
        z₀ := fun ω => (q.1.st ω (ret (i + 1) - ret i)).2
        H0 := fun ω => q.1.H0 ω + ∑ c ∈ (Finset.range (run_nc N₁ N₂ J i)).filter
          (fun c => run_pass τ t (run_dat ret i q.1 ω) (run_comp (rs ω) (gd ω) J i (q.2 ω) c)
            (run_supp (rs ω) (gd ω) J i (q.2 ω) c)), run_comp (rs ω) (gd ω) J i (q.2 ω) c },
      fun ω => run_out (gd ω) (q.2 ω) (i + 1) fun P =>
        run_pass τ t (run_dat ret i q.1 ω) ((rs ω).Δ P) ((rs ω).supp P))

/-- The multi-leg run of the recursion. -/
def run_legs (r₀ : Run L n Ωs) (ret : ℕ → ℕ) (J : ℕ) (τ : ℝ)
    (rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂)
    (gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)) : LegRun L n Ωs where
  J := J + 1
  ret := ret
  leg := fun i => (run_seq r₀ ret J τ rs gd i).1
  nc := run_nc N₁ N₂ J
  comp := fun i c ω => run_comp (rs ω) (gd ω) J i ((run_seq r₀ ret J τ rs gd i).2 ω) c
  supp := fun i c ω => run_supp (rs ω) (gd ω) J i ((run_seq r₀ ret J τ rs gd i).2 ω) c
  acc := fun i c ω => run_pass τ (gridTime r₀.g (ret (i + 1)))
    (run_dat ret i (run_seq r₀ ret J τ rs gd i).1 ω)
    (run_comp (rs ω) (gd ω) J i ((run_seq r₀ ret J τ rs gd i).2 ω) c)
    (run_supp (rs ω) (gd ω) J i ((run_seq r₀ ret J τ rs gd i).2 ω) c)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The outstanding set of the recursion is that of the graph data for the failure pattern of the
run. -/
private theorem run_seq_out (r₀ : Run L n Ωs) (ret : ℕ → ℕ) (J : ℕ) (τ : ℝ)
    (rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂)
    (gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)) (ω : GridSpace (Site L) n Ωs)
    (i : ℕ) : (run_seq r₀ ret J τ rs gd i).2 ω =
      (gd ω).out (failR (run_legs r₀ ret J τ rs gd) rs τ ω) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    ext x
    rw [GraphData.graphs_mem_out_succ, ← ih]
    simp only [run_seq, run_out, Finset.mem_filter]
    rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The clock, the energy, the guard and the truncation level are those of the first leg. -/
private theorem run_seq_fields (r₀ : Run L n Ωs) (ret : ℕ → ℕ) (h0 : r₀.k₀ = ret 0) (J : ℕ) (τ : ℝ)
    (rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂)
    (gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)) (i : ℕ) :
    (run_seq r₀ ret J τ rs gd i).1.k₀ = ret i ∧ (run_seq r₀ ret J τ rs gd i).1.E = r₀.E ∧
      (run_seq r₀ ret J τ rs gd i).1.γ = r₀.γ ∧ (run_seq r₀ ret J τ rs gd i).1.gp = r₀.gp ∧
      (run_seq r₀ ret J τ rs gd i).1.g = r₀.g ∧ (run_seq r₀ ret J τ rs gd i).1.x = r₀.x := by
  induction i with
  | zero => exact ⟨h0, rfl, rfl, rfl, rfl, rfl⟩
  | succ i ih => exact ⟨rfl, ih.2⟩

/-- The components at the end of a leg and their acceptance are functions of the history at the next
return, when the leg and the outstanding set are functions of the history at the last one. -/
private theorem run_comp_meas {ret : ℕ → ℕ} (hret : StrictMono ret) (J : ℕ) (τ t : ℝ)
    {rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂} (hrs : WarmData (ret 0) rs)
    {gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)} (hgB : ∀ ω, (gd ω).B = (rs ω).B)
    (hgd : ∀ ω ω', (gd ω).Gs = (gd ω').Gs ∧ (gd ω).Ga = (gd ω').Ga ∧ (gd ω).U = (gd ω').U ∧
      (gd ω).δ = (gd ω').δ ∧ (gd ω).J = J) (i : ℕ) {r : Run L n Ωs} (hk : r.k₀ = ret i)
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
private theorem run_seq_adapted (r₀ : Run L n Ωs) {ret : ℕ → ℕ} (hret : StrictMono ret)
    (h0 : r₀.k₀ = ret 0) (hB : r₀.BaseOK) (hz : Measurable[gridPast r₀.k₀] r₀.z₀) (J : ℕ) (τ : ℝ)
    {rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂} (hrs : WarmData (ret 0) rs)
    (hsym : ∀ ω A, RealSym ((rs ω).lr A))
    {gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)} (hgB : ∀ ω, (gd ω).B = (rs ω).B)
    (hgd : ∀ ω ω', (gd ω).Gs = (gd ω').Gs ∧ (gd ω).Ga = (gd ω').Ga ∧ (gd ω).U = (gd ω').U ∧
      (gd ω).δ = (gd ω').δ ∧ (gd ω).J = J) (i : ℕ) :
    (run_seq r₀ ret J τ rs gd i).1.BaseOK ∧
      Measurable[gridPast (run_seq r₀ ret J τ rs gd i).1.k₀] (run_seq r₀ ret J τ rs gd i).1.z₀ ∧
      ∀ s, MeasurableSet[gridPast (ret i)] {ω | (run_seq r₀ ret J τ rs gd i).2 ω = s} := by
  classical
  induction i with
  | zero =>
    refine ⟨hB, hz, fun s => ?_⟩
    let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (ret 0)
    refine run_finset_meas (fun A => ?_) s
    simp only [run_seq, Finset.mem_filter, Finset.mem_univ, true_and, hgB]
    exact measurableSet_lt measurable_const (hrs A).1
  | succ i ih =>
    obtain ⟨iB, iz, iO⟩ := ih
    have hk := (run_seq_fields r₀ ret h0 J τ rs gd i).1
    have h01 : ret i ≤ ret (i + 1) := hret.monotone (Nat.le_succ i)
    obtain ⟨hc, hout⟩ := run_comp_meas hret J τ (gridTime r₀.g (ret (i + 1))) hrs hgB hgd i hk iB iz
      iO
    refine ⟨⟨?_, fun ω => ?_⟩, ?_, hout⟩
    · have hH : Measurable[gridPast (ret (i + 1))] (run_seq r₀ ret J τ rs gd i).1.H0 := by
        have h := iB.1
        rw [hk] at h
        exact h.mono (gridPast_mono h01) le_rfl
      change Measurable[gridPast (ret (i + 1))] _
      let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (ret (i + 1))
      refine Measurable.of_eval_matrix _ fun x z => ?_
      simp only [run_seq, Matrix.add_apply, Finset.sum_filter, Matrix.sum_apply]
      refine hH.eval_matrix.add (Finset.measurable_sum _ fun c _ => ?_)
      have h : Measurable fun ω => if run_pass τ (gridTime r₀.g (ret (i + 1)))
          (run_dat ret i (run_seq r₀ ret J τ rs gd i).1 ω)
          (run_comp (rs ω) (gd ω) J i ((run_seq r₀ ret J τ rs gd i).2 ω) c)
          (run_supp (rs ω) (gd ω) J i ((run_seq r₀ ret J τ rs gd i).2 ω) c) then
            run_comp (rs ω) (gd ω) J i ((run_seq r₀ ret J τ rs gd i).2 ω) c else 0 :=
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

/-- From a start state at the node `ret 0` and warm residuals, the multi-leg run whose components
are the tested actual components. -/
theorem inner_build (r₀ : Run L n Ωs) (ret : ℕ → ℕ) (hret : StrictMono ret) (h0 : r₀.k₀ = ret 0)
    (hB : r₀.BaseOK) (hz : Measurable[gridPast r₀.k₀] r₀.z₀) (J : ℕ) (τ : ℝ)
    (rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂) (hrs : WarmData (ret 0) rs)
    (hsym : ∀ ω A, RealSym ((rs ω).lr A))
    (gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)) (hgB : ∀ ω, (gd ω).B = (rs ω).B)
    (hgd : ∀ ω ω', (gd ω).Gs = (gd ω').Gs ∧ (gd ω).Ga = (gd ω').Ga ∧ (gd ω).U = (gd ω').U ∧
      (gd ω).δ = (gd ω').δ ∧ (gd ω).J = J) :
    ∃ R : LegRun L n Ωs, R.OK ∧ R.leg 0 = r₀ ∧ R.ret = ret ∧ CompOK R rs gd τ J := by
  classical
  have hF := run_seq_fields r₀ ret h0 J τ rs gd
  have hA := run_seq_adapted r₀ hret h0 hB hz J τ hrs hsym hgB hgd
  refine ⟨run_legs r₀ ret J τ rs gd, ⟨hret, fun i => (hF i).1, fun i => (hF i).2, fun i c => ?_,
    fun i ω => ?_, fun i ω => rfl⟩, rfl, rfl, rfl, fun i hi => ite_eq_right (not_lt.2 hi),
    fun j h1 hJ => ?_⟩
  · exact (run_comp_meas hret J τ (gridTime r₀.g (ret (i + 1))) hrs hgB hgd i (hF i).1 (hA i).1
      (hA i).2.1 (hA i).2.2).1 c
  · change _ + _ = _ + _
    refine congrArg _ ?_
    unfold LegRun.Δacc
    exact Finset.sum_congr (Finset.filter_congr fun _ _ => Iff.rfl) fun _ _ => rfl
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hnc : run_nc N₁ N₂ J i = Fintype.card (Finset (TileIndex N₁ N₂)) := ite_eq_left hJ
    refine ⟨hnc, fun P ω => ?_⟩
    have he : run_has (gd ω) J i ((run_seq r₀ ret J τ rs gd i).2 ω)
        (Fintype.equivFin (Finset (TileIndex N₁ N₂)) P : ℕ) ↔
          (gd ω).Elig (failR (run_legs r₀ ret J τ rs gd) rs τ ω) (i + 1) P := by
      unfold run_has run_elig GraphData.Elig
      rw [run_set_equiv, run_seq_out, hnc]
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

/-! ### The reference plus the outstanding residuals, §33.4 -/

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The accepted change at the end of leg `i < J` is the change of the light components of level
`i + 1` that pass: with the next outstanding set it makes up the last one. -/
private theorem run_restored (R : LegRun L n Ωs) {rs : GridSpace (Site L) n Ωs → Resid L N₁ N₂}
    {gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)} {τ : ℝ} {J : ℕ}
    (hC : CompOK R rs gd τ J) (ω : GridSpace (Site L) n Ωs) {i : ℕ} (hi : i < J) :
    (rs ω).Δ ((gd ω).out (failR R rs τ ω) i) =
      (rs ω).Δ ((gd ω).out (failR R rs τ ω) (i + 1)) + R.Δacc i ω := by
  classical
  obtain ⟨hnc, hc⟩ := hC.2.2 (i + 1) (by omega) hi
  simp only [Nat.add_sub_cancel] at hnc hc
  have h1 := run_out_sum (gd ω) ((gd ω).out (failR R rs τ ω) i) (i + 1)
    (fun P => Tests R rs τ ω (i + 1) P) (fun A => (rs ω).lr A + rdiag ((rs ω).dg A))
  have h2 : run_out (gd ω) ((gd ω).out (failR R rs τ ω) i) (i + 1)
      (fun P => Tests R rs τ ω (i + 1) P) = (gd ω).out (failR R rs τ ω) (i + 1) := by
    ext x
    rw [GraphData.graphs_mem_out_succ]
    simp only [run_out, Finset.mem_filter]
    rfl
  rw [h2] at h1
  unfold Resid.Δ
  rw [h1]
  refine congrArg _ ?_
  unfold LegRun.Δacc
  rw [Finset.sum_filter, hnc, ← Fin.sum_univ_eq_sum_range (fun c => if R.acc i c ω then
    R.comp i c ω else 0), ← Equiv.sum_comp (Fintype.equivFin (Finset (TileIndex N₁ N₂)))]
  refine Finset.sum_congr rfl fun P _ => ?_
  obtain ⟨c1, c2, c3⟩ := hc P ω
  by_cases he : (gd ω).Elig (failR R rs τ ω) (i + 1) P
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
    {gd : GridSpace (Site L) n Ωs → GraphData (TileIndex N₁ N₂)} {τ : ℝ} {J : ℕ}
    (hC : CompOK R rs gd τ J) {Y u : ℝ} (hY : Y ≠ 0) (ω : GridSpace (Site L) n Ωs)
    (v₀ : Site L → ℝ) (h0 : ctNative Y u v₀ = respHam' ((R.leg 0).H0 ω) ((R.leg 0).z₀ ω) +
      (rs ω).Δ ((gd ω).out (failR R rs τ ω) 0)) {j : ℕ} (hj : j ≤ J)
    (hu : R.ret (j + 1) - R.ret 0 ≤ R.uStop ω) :
    ctNative Y u (fun x => v₀ x + (gridX (R.leg 0).g (R.leg 0).γ (R.ret (j + 1)) ω x -
        gridX (R.leg 0).g (R.leg 0).γ (R.ret 0) ω x) / Y) =
      respHam' ((R.leg j).H0 ω) ((R.leg j).st ω (R.ret (j + 1) - R.ret j)).2 +
        (rs ω).Δ ((gd ω).out (failR R rs τ ω) j) := by
  have hH : ∀ i ≤ J, (R.leg i).H0 ω + (rs ω).Δ ((gd ω).out (failR R rs τ ω) i) =
      (R.leg 0).H0 ω + (rs ω).Δ ((gd ω).out (failR R rs τ ω) 0) := by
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

end Run

/-- No draw is truncated outside a small event, and on such a history the native matrix is the
reference plus the outstanding residuals at every reached return. -/
theorem inner_native_id' (lo : LowPar) (hlo : lo.OK) : ForHosts' lo fun _ pr _ M h =>
    h.μ h.Untrᶜ ≤ h.small ∧ ∀ ω ∈ h.Untr, ∀ j ≤ pr.J M, h.Reach ω (j + 1) →
      ctNative h.Y h.u (h.v ω (h.R.ret (j + 1))) =
        h.Href ω j (h.R.ret (j + 1)) + (h.rs ω).Δ (h.out pr M ω j) := by
  have hCF : 0 ≤ lo.CF := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hlo
    exact h
  have hcq : 0 < lo.cq := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hlo
    exact h
  refine (InLow.of_order (inner_order lo hlo)).mono fun kt sl c cx pr e M hp h hOK => ?_
  have hM : 1 ≤ Real.log M := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hM⟩ := hp
    exact hM
  have hY : h.Y ≠ 0 := by
    have h1 : lo.cq * Real.log M ≤ h.Y := hOK.range.2.1
    have h2 : 0 < lo.cq * Real.log M := mul_pos hcq (by linarith)
    exact (h2.trans_le h1).ne'
  refine ⟨?_, fun ω _ j hj hr => ?_⟩
  · obtain ⟨Ng, hN⟩ := hOK.hyps
    obtain ⟨-, -, -, -, ⟨-, -, -, -, hVN, -, -, hcap, -⟩, -, -⟩ := hN 0
    have hn : 0 < h.n := (Nat.zero_le _).trans_lt hOK.nodes.2.2
    have hV : (1 : ℝ) ≤ (h.L : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ h.L := by exact_mod_cast NeZero.one_le
      nlinarith
    have hNg : 1 ≤ Ng := hV.trans hVN
    have hD : (91 : ℝ) ≤ max ((lo.warm kt c pr.H₂).pow + 2) (pr.AF + 4) := by
      refine le_trans ?_ (le_max_left _ _)
      change (91 : ℝ) ≤ 88 + lo.CF + 3 + 2
      linarith
    set D := max ((lo.warm kt c pr.H₂).pow + 2) (pr.AF + 4)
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
  · exact run_native_id h.R hOK.coh hOK.comp hY ω (h.v₀ ω) (hOK.native ω) hj hr

end Anderson2D.Inner
