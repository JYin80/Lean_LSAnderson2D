module

public import Anderson2D.Unif.UnifLegEntries
public import Anderson2D.Unif.StepCarry

/-!
# One leg of §18.2

§18.2 [re:uniform] with §9.2.1–§9.2.4 [sc-B19-12] and §10.2.6 [sc-B20-6]: from the start of a
leg (the conclusions of `uniform_legEntries`) on an event of the past at the leg start, outside
conditional probability `(V² + V + 4)V^{−D}`, if the leg reaches the next return before the
joint stop with the leg comparisons along it, and the gap and (9.2) hold at the incoming trace,
then the common event holds there. The `V² + V` source events come from the measurable
selection `Δ^{(y)}` of the components.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Probe

noncomputable section

namespace Anderson2D.Unif

open scoped Classical in
/-- The selection `Δ^{(y)}` of §18.2 [re:uniform]: the sum of the components
whose row `y` is not zero. -/
def compSel {l : ℕ} [NeZero l] {Ω : Type*} (N : ℕ) (Δ : ℕ → Ω → Matrix (Site l) (Site l) ℂ)
    (y : Site l) (ω : Ω) : Matrix (Site l) (Site l) ℂ :=
  ∑ c ∈ (Finset.range N).filter (fun c => ∃ z, Δ c ω y z ≠ 0), Δ c ω

/-- The measurable selection of the components of §18.2 [re:uniform]:
(i) every `Δ^{(y)}` is measurable for the σ-algebra of the components; (ii) at most one
component has a nonzero row `y`, so `Δ^{(y)}` is `0` or one component, of rank `≤ r`; (iii)
every nonzero component is some `Δ^{(y)}`. Uses that the patches are supported on their
supports and that separated supports are disjoint. -/
theorem uniform_compSel {l : ℕ} [NeZero l] {Ω : Type*} (mΩ : MeasurableSpace Ω) (N : ℕ)
    (Δ : ℕ → Ω → Matrix (Site l) (Site l) ℂ) (F : ℕ → Ω → Finset (Site l)) (r : ℕ)
    (Kpol T : ℝ) (hΔ : ∀ c, Measurable[mΩ] (Δ c))
    (hord : ∀ c ω, c < N → OrdComp (Δ c ω) (F c ω) r Kpol)
    (hsep : ∀ c c' ω, c < N → c' < N → c ≠ c' → Separated (F c ω) (F c' ω) T) :
    (∀ y, Measurable[mΩ] (compSel N Δ y)) ∧
    (∀ y ω c c', c < N → c' < N → (∃ z, Δ c ω y z ≠ 0) → (∃ z, Δ c' ω y z ≠ 0) → c = c') ∧
    (∀ y ω, compSel N Δ y ω = 0 ∨ ∃ c < N, compSel N Δ y ω = Δ c ω) ∧
    (∀ y ω, (compSel N Δ y ω).rank ≤ r) ∧
    ∀ ω c, c < N → Δ c ω ≠ 0 → ∃ y, compSel N Δ y ω = Δ c ω := by
  classical
  -- two components with a nonzero row `y` have `y` in both supports, at distance `0`
  have huniq : ∀ y ω c c', c < N → c' < N → (∃ z, Δ c ω y z ≠ 0) → (∃ z, Δ c' ω y z ≠ 0) →
      c = c' := by
    rintro y ω c c' hc hc' ⟨z, hz⟩ ⟨z', hz'⟩
    by_contra hne
    have hy : y ∈ F c ω := by
      by_contra hy
      exact hz ((hord c ω hc).1.1 y z (Or.inl hy))
    have hy' : y ∈ F c' ω := by
      by_contra hy
      exact hz' ((hord c' ω hc').1.1 y z' (Or.inl hy))
    have h := hsep c c' ω hc hc' hne y hy y hy'
    have h0 : (torusDist y y : ℝ) = 0 := by simp [torusDist, cyclicDist]
    linarith [Real.exp_pos (10 * T)]
  -- the selection is the sum over at most one component
  have hone : ∀ y ω c, c < N → (∃ z, Δ c ω y z ≠ 0) → compSel N Δ y ω = Δ c ω := by
    intro y ω c hc hcz
    unfold compSel
    have hmem : c ∈ (Finset.range N).filter (fun c => ∃ z, Δ c ω y z ≠ 0) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hc, hcz⟩
    refine Finset.sum_eq_single_of_mem c hmem fun b hb hbc => ?_
    obtain ⟨hbN, hbz⟩ := Finset.mem_filter.1 hb
    exact absurd (huniq y ω b c (Finset.mem_range.1 hbN) hc hbz hcz) hbc
  have hsel : ∀ y ω, compSel N Δ y ω = 0 ∨ ∃ c < N, compSel N Δ y ω = Δ c ω := by
    intro y ω
    by_cases h : ∃ c < N, ∃ z, Δ c ω y z ≠ 0
    · obtain ⟨c, hc, hcz⟩ := h
      exact Or.inr ⟨c, hc, hone y ω c hc hcz⟩
    · left
      unfold compSel
      refine Finset.sum_eq_zero fun c hc => ?_
      obtain ⟨hcN, hcz⟩ := Finset.mem_filter.1 hc
      exact absurd ⟨c, Finset.mem_range.1 hcN, hcz⟩ h
  refine ⟨fun y => ?_, huniq, hsel, fun y ω => ?_, fun ω c hc hne => ?_⟩
  · -- measurability: a finite sum of measurable indicators times measurable components
    let _ : MeasurableSpace Ω := mΩ
    have hset : ∀ c, MeasurableSet {ω | ∃ z, Δ c ω y z ≠ 0} := fun c => by
      have e : {ω | ∃ z, Δ c ω y z ≠ 0} = ⋃ z, (fun ω => Δ c ω y z) ⁻¹' {0}ᶜ := by
        ext ω
        simp
      rw [e]
      exact MeasurableSet.iUnion fun z =>
        (hΔ c).eval_matrix (measurableSet_singleton 0).compl
    have e : compSel N Δ y = fun ω => ∑ c ∈ Finset.range N,
        if ∃ z, Δ c ω y z ≠ 0 then Δ c ω else 0 := by
      funext ω
      unfold compSel
      rw [Finset.sum_filter]
    rw [e]
    refine Measurable.of_eval_matrix _ fun a b => ?_
    have e2 : (fun ω => (∑ c ∈ Finset.range N,
        if ∃ z, Δ c ω y z ≠ 0 then Δ c ω else 0) a b) = fun ω => ∑ c ∈ Finset.range N,
        if ∃ z, Δ c ω y z ≠ 0 then Δ c ω a b else 0 := by
      funext ω
      simp only [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> simp
    rw [e2]
    exact Finset.measurable_sum _ fun c _ =>
      Measurable.ite (hset c) (hΔ c).eval_matrix measurable_const
  · rcases hsel y ω with h | ⟨c, hc, h⟩
    · rw [h, Matrix.rank_zero]
      exact Nat.zero_le r
    · rw [h]
      exact (hord c ω hc).2.2
  · have hz : ∃ y z, Δ c ω y z ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Matrix.ext h)
    obtain ⟨y, z, hyz⟩ := hz
    exact ⟨y, hone y ω c hc ⟨z, hyz⟩⟩

/-- The global clauses of the common event at the incoming trace of the return `i`: the gap
`q` and (9.2) with error `1/4` at `ρ₀` and at `ρ₁ = min(ρ₀, κ₋)` (suppliers outside the leg:
`legs_gapLine`, `masses_returns'`). -/
def RetGlob {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (q : ℝ) (m : ℂ) (ρ₀ κm : ℝ) (i : ℕ) :
    Prop :=
  OpNormLe (analyticQ (R.datAt ω (i - 1) (R.ret i)).G (R.datAt ω (i - 1) (R.ret i)).β) q ∧
    EmpErr (R.datAt ω (i - 1) (R.ret i)) m ρ₀ (1 / 4) ∧
    EmpErr (R.datAt ω (i - 1) (R.ret i)) m (min ρ₀ κm) (1 / 4)

/-- The failure of leg `p`: it reaches `ret (p + 1)` before the joint stop, the track predicate
holds at every node of the leg before the incoming trace, the global clauses hold there, and
the common event with (9.2) at `ρ₁` (`RetGood`) fails there. -/
def LegBad {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (R : LegRun l n Ωs) (cg : ℕ → Spatial.CellGrid l) (T : ℕ → ℝ) (αret q Hn An : ℝ)
    (m' : ℕ) (S : ℕ → ℝ) (m : ℂ) (ρ₀ κm : ℝ) (Trk : ℕ → GridSpace (Site l) n Ωs → Prop)
    (p : ℕ) : Set (GridSpace (Site l) n Ωs) :=
  {ω | R.ret (p + 1) - R.ret 0 ≤ R.uStop ω ∧ (∀ j < R.ret (p + 1) - R.ret p, Trk j ω) ∧
    RetGlob R ω q m ρ₀ κm (p + 1) ∧ ¬ RetGood R ω cg T αret q Hn An m' S m ρ₀ κm (p + 1)}

/-! ### Measurability along one leg

The states of a run at a node are measurable for the past at that node; so are the tests that
enter the stops of the leg: alive in the guard, the envelope (10.26), the moments, (7.1)–(7.2),
the gap and the common event. -/

section LegMeas

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The draw of step `k` at a site is measurable for the past at any node `K > k`. -/
private theorem legGood_draw_meas (k K : ℕ) (hk : k < K) (y : Site l) :
    Measurable[gridPast K] fun ω : GridSpace (Site l) n Ωs => drawAt ω k y := by
  by_cases hn : k < n
  · have e : (fun ω : GridSpace (Site l) n Ωs => drawAt ω k y) = fun ω => ω.2.1 ⟨k, hn⟩ y := by
      funext ω
      simp [drawAt, hn]
    rw [e]
    have h : Measurable[gridPast K] fun ω : GridSpace (Site l) n Ωs => ω.2.1 ⟨k, hn⟩ :=
      Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le ⟨k, hn⟩ hk le_rfl))
    exact (measurable_pi_apply y).comp h
  · have e : (fun ω : GridSpace (Site l) n Ωs => drawAt ω k y) = fun _ => 0 := by
      funext ω
      simp [drawAt, hn]
    rw [e]
    exact measurable_const

/-- The frozen potential of a run with a measurable base and start is adapted. -/
private theorem legGood_state_adapted (r : Run l n Ωs) (hγ : 0 < r.γ) (hB : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) := by
  classical
  have hθ : ∀ m, Measurable[gridPast (r.k₀ + m)] fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) := fun m =>
    (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
  have hguard := fun k => stopRun_guard_measurable (l := l) r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac
    r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40 r.g k
  have hgd : ∀ m, Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) →
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
    fun m hZ => ((hθ m).prodMk hZ) (hguard (r.k₀ + m))
  have key : ∀ m, Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
    intro m
    induction m with
    | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
    | succ m ih =>
      have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
          gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
      have hg := hgd m ih.1
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
      have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
      have hdraw : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
        Measurable.of_eval fun y =>
          legGood_draw_meas (n := n) (Ωs := Ωs) (r.k₀ + m) (r.k₀ + (m + 1)) (by omega) y
      have hbox : MeasurableSet
          {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun y =>
          measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
            measurable_const
      have hstep : MeasurableSet {ω | (r.st ω m).1 = true ∧
          (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧ ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} :=
        (hle _ ih.2).inter ((hle _ hg).inter hbox)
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

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Alive at the next node means alive and inside the guard at the current one. -/
private theorem legGood_alive_succ (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (m : ℕ)
    (h : (r.st ω (m + 1)).1 = true) :
    (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) := by
  classical
  have e : (r.st ω (m + 1)).1 = true ↔ (r.st ω m).1 = true ∧
      (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧ ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x := by
    simp only [Run.st, frozenSeq]
    split_ifs with h'
    · exact iff_of_true rfl h'
    · exact iff_of_false (by simp) h'
  obtain ⟨h1, h2, -⟩ := e.1 h
  exact ⟨h1, h2⟩

/-- The four components of the state of a run at node `j` are measurable for the past at
`k₀ + j`. -/
private theorem legGood_dat_meas (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (h : RunHyps r gp aH Ng N0 AF D) (j : ℕ) :
    Measurable[gridPast (r.k₀ + j)] (fun ω => (r.dat ω j).m) ∧
      Measurable[gridPast (r.k₀ + j)] (fun ω => (r.dat ω j).β) ∧
      Measurable[gridPast (r.k₀ + j)] (fun ω => (r.dat ω j).G) ∧
      Measurable[gridPast (r.k₀ + j)] (fun ω => (r.dat ω j).ν) := by
  have hγ : 0 < r.γ := h.2.2.2.2.1.1
  obtain ⟨-, hν, hG⟩ := rootField_smooth' (l := l) r.E r.γ hγ
  have hB := h.2.1
  have hθ : Measurable[gridPast (r.k₀ + j)] fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
  have hst := legGood_state_adapted r hγ hB h.2.2.1 j
  have h1 := hG.comp (hθ.prodMk (hst.prodMk (measurable_const (a := r.t j))))
  have h2 := hν.comp (hθ.prodMk (hst.prodMk (measurable_const (a := r.t j))))
  have h3 : Measurable[gridPast (r.k₀ + j)] fun _ : GridSpace (Site l) n Ωs => 1 / r.γ :=
    measurable_const
  have h4 : Measurable[gridPast (r.k₀ + j)] fun _ : GridSpace (Site l) n Ωs =>
      remVar r.γ (r.t j) := measurable_const
  exact ⟨h3, h4, h1, h2⟩

/-- Alive and inside the guard at node `j` is an event of the past at `k₀ + j`. -/
private theorem legGood_aliveGuard_meas (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (h : RunHyps r gp aH Ng N0 AF D) (j : ℕ) :
    MeasurableSet[gridPast (r.k₀ + j)]
      {ω | (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)} := by
  have hγ : 0 < r.γ := h.2.2.2.2.1.1
  have hB := h.2.1
  have hθ : Measurable[gridPast (r.k₀ + j)] fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
  have hZ := legGood_state_adapted r hγ hB h.2.2.1 j
  have hg : MeasurableSet[gridPast (r.k₀ + j)] {ω | (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)} :=
    (hθ.prodMk hZ) (stopRun_guard_measurable (l := l) r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac
      r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40 r.g (r.k₀ + j))
  exact (uniform_flag_meas r gp aH Ng N0 AF D h j).inter hg

/-- The operator bound is a closed condition, so `{ω | ‖M(ω)‖ ≤ t}` is measurable. -/
private theorem legGood_opNormLe_meas {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Matrix (Site l) (Site l) ℂ} (hM : Measurable M) (t : ℝ) :
    MeasurableSet {ω | OpNormLe (M ω) t} := by
  have hC : IsClosed {N : Matrix (Site l) (Site l) ℂ | OpNormLe N t} := by
    have e : {N : Matrix (Site l) (Site l) ℂ | OpNormLe N t} =
        ⋂ x : Site l → ℂ, {N | ∑ a, ‖(N *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
      ext N
      simp [OpNormLe]
    rw [e]
    refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
    exact continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp (continuous_id.matrix_mulVec continuous_const)).norm.pow 2
  exact hM hC.measurableSet

/-- The envelope (10.26) at node `j` is an event of the past at `k₀ + j`. -/
private theorem legGood_envLe_meas (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (h : RunHyps r gp aH Ng N0 AF D) (j : ℕ) (t c : ℝ) :
    MeasurableSet[gridPast (r.k₀ + j)] {ω | EnvLe (r.dat ω j) t c} := by
  have hν := (legGood_dat_meas r gp aH Ng N0 AF D h j).2.2.2
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
  simp only [EnvLe, Set.ofPred_forall, Set.ofPred_and]
  refine MeasurableSet.iInter fun x => (measurableSet_le ?_ measurable_const).inter
    (measurableSet_le ?_ measurable_const)
  · have : Measurable fun ω => ((r.dat ω j).ν x).im := Complex.measurable_im.comp
      ((measurable_pi_apply x).comp hν)
    change Measurable fun ω => max ((r.dat ω j).ν x).im (1 / ((r.dat ω j).ν x).im)
    fun_prop
  · have : Measurable fun ω => (r.dat ω j).ν x := (measurable_pi_apply x).comp hν
    fun_prop

end LegMeas

section MBOuter

variable {l : ℕ} [NeZero l]

section MBMeas

variable {α : Type*} [MeasurableSpace α]

/-- A predicate closed in a separable variable and measurable at each value of it stays
measurable under the universal quantifier. -/
private theorem legGood_mb_forall {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] {P : α → X → Prop} (hc : ∀ a, IsClosed {x | P a x})
    (hm : ∀ x, Measurable fun a => P a x) : Measurable fun a => ∀ x, P a x := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense X
  have hset : {a | ∀ x, P a x} = ⋂ x ∈ s, {a | P a x} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h x _ => h x, fun h x => ?_⟩
    have hcl : closure s ⊆ {x | P a x} := (hc a).closure_subset_iff.2 fun y hy => h y hy
    exact hcl (hd.closure_eq ▸ Set.mem_univ x)
  rw [← measurableSet_setOfPred, hset]
  exact MeasurableSet.biInter hs fun x _ => measurableSet_setOfPred.2 (hm x)

/-- `‖·‖_{p,c}` with `p > 0` is continuous along a continuous family of vectors. -/
private theorem legGood_mb_wNorm_cont {X : Type*} [TopologicalSpace X] {p : ℝ} (hp : 0 < p)
    (c : Site l → ℝ) {f : X → Site l → ℂ} (hf : Continuous f) :
    Continuous fun x => wNorm p c (f x) := by
  unfold wNorm
  refine (Real.continuous_rpow_const (by positivity)).comp
    (continuous_finsetSum _ fun a _ => continuous_const.mul
      ((Real.continuous_rpow_const hp.le).comp (continuous_norm.comp
        ((continuous_apply a).comp hf))))

/-- `‖·‖_{p,c}` is measurable in the masses and the vector. -/
private theorem legGood_mb_wNorm_meas (p : ℝ) {c : α → Site l → ℝ}
    (hc : ∀ y, Measurable fun a => c a y)
    {f : α → Site l → ℂ} (hf : ∀ y, Measurable fun a => f a y) :
    Measurable fun a => wNorm p (c a) (f a) := by
  unfold wNorm
  fun_prop

omit [NeZero l] in
/-- The restriction `P_B` is continuous. -/
private theorem legGood_mb_restrict_cont (B : Finset (Site l)) :
    Continuous fun x : Site l → ℂ => restrictTo B x := by
  refine continuous_pi fun y => ?_
  unfold restrictTo
  split_ifs
  · exact continuous_apply y
  · exact continuous_const

/-- `x ↦ Sx` is continuous. -/
private theorem legGood_mb_mulVec_cont (S : Matrix (Site l) (Site l) ℂ) {X : Type*}
    [TopologicalSpace X]
    {f : X → Site l → ℂ} (hf : Continuous f) : Continuous fun x => S *ᵥ f x :=
  continuous_const.matrix_mulVec hf

/-- Each coordinate of `S(a)x` is measurable in `a` for a measurable matrix `S`. -/
private theorem legGood_mb_mulVec_meas {S : α → Matrix (Site l) (Site l) ℂ} (hS : Measurable S)
    (v : Site l → ℂ) (y : Site l) : Measurable fun a => (S a *ᵥ v) y := by
  simp only [Matrix.mulVec, dotProduct]
  have := fun z => hS.eval_matrix (i := y) (j := z)
  fun_prop

/-- `b_* > 0`. -/
private theorem legGood_mb_bStar_pos : 0 < bStar := by
  unfold bStar dExp
  norm_num

/-- `Λ_s` is continuous along a continuous family of vectors. -/
private theorem legGood_mb_lam_cont (sc : Schedule) (c : Site l → ℝ) (s : ℝ) {X : Type*}
    [TopologicalSpace X] {f : X → Site l → ℂ} (hf : Continuous f) :
    Continuous fun x => sc.Lam c s (f x) := by
  have h1 := legGood_mb_wNorm_cont legGood_mb_bStar_pos c hf
  have h2 := legGood_mb_wNorm_cont (p := 4 / 3) (by norm_num) c hf
  show Continuous fun x => wNorm bStar c (f x) + sc.A s ^ (-dExp) * wNorm (4 / 3) c (f x)
  exact h1.add (continuous_const.mul h2)

/-- `Λ_s(x)` is measurable in the masses. -/
private theorem legGood_mb_lam_meas (sc : Schedule) (s : ℝ) {c : α → Site l → ℝ}
    (hc : ∀ y, Measurable fun a => c a y) (v : Site l → ℂ) :
    Measurable fun a => sc.Lam (c a) s v := by
  have h1 := legGood_mb_wNorm_meas bStar hc (f := fun _ => v) fun _ => measurable_const
  have h2 := legGood_mb_wNorm_meas (4 / 3) hc (f := fun _ => v) fun _ => measurable_const
  show Measurable fun a => wNorm bStar (c a) v + sc.A s ^ (-dExp) * wNorm (4 / 3) (c a) v
  exact h1.add (measurable_const.mul h2)


variable {D : α → RespData l}

/-- The masses `c_x` of a measurable state are measurable. -/
private theorem legGood_mb_meas_mass (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (x : Site l) :
    Measurable fun a => (D a).mass x := by
  obtain ⟨hm, hβ, hG, hν⟩ := hD
  simp only [RespData.mass, RespData.h, RespData.y]
  fun_prop

/-- The matrix `C` of a measurable state is measurable. -/
private theorem legGood_mb_meas_C (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => (D a).C := by
  obtain ⟨hm, hβ, hG, hν⟩ := hD
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [RespData.C, RespData.y, Matrix.of_apply]
  have := hG.eval_matrix (i := x) (j := z)
  fun_prop

/-- The matrix `C*` of a measurable state is measurable. -/
private theorem legGood_mb_meas_CH (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => (D a).Cᴴ := by
  have hC := legGood_mb_meas_C hD
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [Matrix.conjTranspose_apply]
  exact continuous_star.measurable.comp hC.eval_matrix

/-- The scaled distances `ρ_xz` of a measurable state are measurable. -/
private theorem legGood_mb_meas_rho (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (x z : Site l) :
    Measurable fun a => (D a).rho x z := by
  obtain ⟨hm, hβ, -, -⟩ := hD
  simp only [RespData.rho, RespData.h]
  fun_prop

/-- The moments `J_k` of a measurable state are measurable. -/
private theorem legGood_mb_meas_J (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (k : ℕ) :
    Measurable fun a => (D a).J k := by
  have hC := legGood_mb_meas_C hD
  have hρ := legGood_mb_meas_rho hD
  have hc := legGood_mb_meas_mass hD
  obtain ⟨hm, -, -, -⟩ := hD
  simp only [RespData.J, RespData.D]
  refine Measurable.iSup fun x => ?_
  have := fun z => hC.eval_matrix (i := x) (j := z)
  have := hρ x
  fun_prop

/-- The distances `ρ_{xB}` of a measurable state are measurable. -/
private theorem legGood_mb_meas_rhoSet (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (B : Finset (Site l)) (x : Site l) :
    Measurable fun a => rhoSet (D a) B x := by
  unfold rhoSet
  by_cases hB : B.Nonempty
  · simp only [hB, ↓reduceDIte]
    have e : (fun a => B.inf' hB ((D a).rho x)) = B.inf' hB (fun b a => (D a).rho x b) := by
      funext a
      rw [Finset.inf'_apply]
    rw [e]
    exact Finset.inf'_induction hB _ (p := Measurable) (fun f hf g hg => hf.inf hg)
      fun b _ => legGood_mb_meas_rho hD x b
  · simp only [hB, ↓reduceDIte]
    exact measurable_const

/-- The bounds of (7.1)–(7.2) for one matrix `S` are measurable in a measurable state. -/
private theorem legGood_mb_meas_matS (sc : Schedule) (s : ℝ) (G : Spatial.CellGrid l)
    (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) {S : α → Matrix (Site l) (Site l) ℂ} (hS : Measurable S) :
    Measurable fun a =>
      (∀ x, wNorm 4 (D a).mass (S a *ᵥ x) ≤ sc.A s ^ 2 * wNorm (4 / 3) (D a).mass x) ∧
      ∀ (I : Fin G.k₁ × Fin G.k₂) (x : Site l → ℂ), ∀ m ∈ sc.orders,
        wNorm 4 (D a).mass (fun y => ((sc.dw m s * rhoSet (D a) (cellSet G I) y) ^ m : ℝ) *
          (S a *ᵥ restrictTo (cellSet G I) x) y) ≤
        sc.Lfun s * sc.Lam (D a).mass s (restrictTo (cellSet G I) x) := by
  have hc := legGood_mb_meas_mass hD
  refine Measurable.and (legGood_mb_forall (fun a => isClosed_le ?_ ?_) fun x => ?_)
    (Measurable.forall fun I => legGood_mb_forall (fun a => ?_) fun x => ?_)
  · exact legGood_mb_wNorm_cont (by norm_num) _ (legGood_mb_mulVec_cont _ continuous_id)
  · exact continuous_const.mul (legGood_mb_wNorm_cont (by norm_num) _ continuous_id)
  · exact measurableSet_setOfPred.1 (measurableSet_le
      (legGood_mb_wNorm_meas _ hc (legGood_mb_mulVec_meas hS x))
      (measurable_const.mul (legGood_mb_wNorm_meas _ hc (f := fun _ => x)
        fun _ => measurable_const)))
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_le
      (legGood_mb_wNorm_cont (by norm_num) _ (continuous_pi fun y => continuous_const.mul
        ((continuous_apply y).comp (legGood_mb_mulVec_cont _ (legGood_mb_restrict_cont _)))))
      (continuous_const.mul (legGood_mb_lam_cont _ _ _ (legGood_mb_restrict_cont _)))
  · refine Measurable.forall fun m => Measurable.forall fun _ =>
      measurableSet_setOfPred.1 (measurableSet_le ?_ ?_)
    · refine legGood_mb_wNorm_meas _ hc fun y => ?_
      have h1 := legGood_mb_meas_rhoSet hD (cellSet G I) y
      have h2 := legGood_mb_mulVec_meas hS (restrictTo (cellSet G I) x) y
      fun_prop
    · exact measurable_const.mul (legGood_mb_lam_meas _ _ hc _)

/-- A statement for `S ∈ {A, B}` is the conjunction of the two cases. -/
private theorem legGood_mb_pair_iff {β : Type*} {A B : β} (R : β → Prop) :
    (∀ S ∈ ({A, B} : Set β), R S) ↔ R A ∧ R B := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]

/-- `MatrixBounds` is measurable in a measurable state. -/
private theorem legGood_mb_meas_matrixBounds (sc : Schedule) (s : ℝ) (G : Spatial.CellGrid l)
    (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => MatrixBounds sc (D a) s G := by
  unfold MatrixBounds
  simp only [legGood_mb_pair_iff]
  exact (Measurable.forall fun m => Measurable.forall fun _ => measurableSet_setOfPred.1
    (measurableSet_le (measurable_const.mul (legGood_mb_meas_J hD _)) measurable_const)).and
    ((legGood_mb_meas_matS sc s G hD (legGood_mb_meas_C hD)).and
      (legGood_mb_meas_matS sc s G hD (legGood_mb_meas_CH hD)))

end MBMeas

end MBOuter

/-! ### The stops, the rows and the schedules of one leg -/

section LegTools

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- Before the first violation no violation occurs. -/
private theorem legGood_lt_firstBad {Ω : Type*} (bad : ℕ → Ω → Prop) (jmax : ℕ) (ω : Ω) {j : ℕ}
    (hj : j < firstBad bad jmax ω) : ¬ bad j ω := by
  intro hb
  have hle := firstBad_le bad jmax ω
  have : firstBad bad jmax ω ≤ j :=
    (firstBad_le_iff bad jmax ω j).2 (Or.inr ⟨j, le_rfl, by omega, hb⟩)
  omega

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- Without a violation below `jmax`, the first violation is `jmax`. -/
private theorem legGood_firstBad_eq {Ω : Type*} (bad : ℕ → Ω → Prop) (jmax : ℕ) (ω : Ω)
    (h : ∀ j < jmax, ¬ bad j ω) : firstBad bad jmax ω = jmax := by
  refine le_antisymm (firstBad_le bad jmax ω) ?_
  by_contra hlt
  push Not at hlt
  rcases (firstBad_le_iff bad jmax ω (firstBad bad jmax ω)).1 le_rfl with h1 | ⟨i, hi, -, hb⟩
  · omega
  · exact h i (by omega) hb

/-- The first violation of node tests measurable at their nodes, capped at `jmax` with
`k₀ + jmax ≤ n`, is a stopping index of the run. -/
private theorem legGood_isStop (r : Run l n Ωs) (bad : ℕ → GridSpace (Site l) n Ωs → Prop)
    (jmax : ℕ) (hbad : ∀ j, MeasurableSet[gridPast (r.k₀ + j)] {ω | bad j ω})
    (hj : r.k₀ + jmax ≤ n) : r.IsStop (firstBad bad jmax) :=
  ⟨firstBad_measurable _ gridPast_mono _ jmax r.k₀ hbad,
    fun _ => (Nat.add_le_add_left (firstBad_le _ _ _) _).trans hj⟩

/-- The envelope (10.26) is monotone in both exponents. -/
private theorem legGood_envLe_mono {d : RespData l} {t c t' c' : ℝ} (h : EnvLe d t c)
    (ht : t ≤ t') (htc : t + c ≤ t' + c') : EnvLe d t' c' := fun x =>
  ⟨(h x).1.trans (Real.exp_le_exp.2 ht), (h x).2.trans (Real.exp_le_exp.2 htc)⟩

/-- The envelope (10.26) bounds the field: `|ν| + 1/y ≤ 2e^{t + c}` for `c ≥ 0`. -/
private theorem legGood_envLe_field {d : RespData l} {t c : ℝ} (h : EnvLe d t c) (hc : 0 ≤ c)
    (a : Site l) : ‖d.ν a‖ + 1 / d.y a ≤ 2 * Real.exp (t + c) := by
  have h1 : 1 / d.y a ≤ Real.exp (t + c) :=
    (le_max_right _ _).trans ((h a).1.trans (Real.exp_le_exp.2 (by linarith)))
  have h2 : ‖d.ν a‖ ≤ Real.exp (t + c) := (le_max_left _ _).trans (h a).2
  linarith

/-- The regularized source norm grows with the regularizer. -/
private theorem legGood_bNorm_mono (d : RespData l) {reg reg' : ℝ} (h : reg ≤ reg')
    (ξ : Site l → ℂ) : bNorm d reg ξ ≤ bNorm d reg' ξ := by
  unfold bNorm bNormSq
  refine Real.sqrt_le_sqrt ?_
  have : 0 ≤ l2sq ξ := Finset.sum_nonneg fun a _ => by positivity
  nlinarith

/-- The source bounds (10.8) persist under a larger regularizer. -/
private theorem legGood_src_mono {d : RespData l} {V : Set (Site l → ℂ)} {reg reg' : ℝ} {m : ℕ}
    {S : ℕ → ℝ} (h : SourceBoundOn d V reg m S) (hr : reg ≤ reg') (hS : ∀ j, 0 ≤ S j) :
    SourceBoundOn d V reg' m S := by
  intro i ξ hξ
  obtain ⟨h1, h2⟩ := h i ξ hξ
  have hb := legGood_bNorm_mono d hr ξ
  have hb0 : 0 ≤ bNorm d reg ξ := Real.sqrt_nonneg _
  refine ⟨fun j hj A hA => (h1 j hj A hA).trans (mul_le_mul_of_nonneg_left hb (hS j)),
    fun j hj1 hj2 ζ hζ => (h2 j hj1 hj2 ζ hζ).trans ?_⟩
  have hc := legGood_bNorm_mono d hr ζ
  have hc0 : 0 ≤ bNorm d reg ζ := Real.sqrt_nonneg _
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb (hS j)) hc hc0
    (mul_nonneg (hS j) (hb0.trans hb))

/-- `LΛ = λ_op(A^{2+d}‖x‖_{b_*} + A²‖x‖_{4/3})` is monotone in `λ_op ≥ 0` and in `A > 0`. -/
private theorem legGood_LLam_mono (sc sc2 : Schedule) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (s s2 : ℝ) (hl : 0 ≤ sc.lamOp) (hl2 : sc.lamOp ≤ sc2.lamOp) (hA : 0 < sc.A s)
    (hA2 : sc.A s ≤ sc2.A s2) (x : Site l → ℂ) :
    sc.Lfun s * sc.Lam c s x ≤ sc2.Lfun s2 * sc2.Lam c s2 x := by
  have hA2p : 0 < sc2.A s2 := hA.trans_le hA2
  have e : ∀ A : ℝ, 0 < A → A ^ (2 + dExp) * A ^ (-dExp) = A ^ 2 := fun A hA0 => by
    rw [← Real.rpow_add hA0, show (2 + dExp + -dExp) = ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hb := detect_wNorm_nonneg bStar c hc x
  have hq := detect_wNorm_nonneg (4 / 3) c hc x
  have h1 : sc.A s ^ (2 + dExp) ≤ sc2.A s2 ^ (2 + dExp) :=
    Real.rpow_le_rpow hA.le hA2 (by norm_num [dExp])
  have h2 : sc.A s ^ 2 ≤ sc2.A s2 ^ 2 := pow_le_pow_left₀ hA.le hA2 2
  have hp1 : 0 ≤ sc.A s ^ (2 + dExp) := Real.rpow_nonneg hA.le _
  unfold Schedule.Lfun Schedule.Lam
  have E1 : sc.lamOp * sc.A s ^ (2 + dExp) *
      (wNorm bStar c x + sc.A s ^ (-dExp) * wNorm (4 / 3) c x) =
      sc.lamOp * (sc.A s ^ (2 + dExp) * wNorm bStar c x + sc.A s ^ 2 * wNorm (4 / 3) c x) := by
    rw [← e _ hA]
    ring
  have E2 : sc2.lamOp * sc2.A s2 ^ (2 + dExp) *
      (wNorm bStar c x + sc2.A s2 ^ (-dExp) * wNorm (4 / 3) c x) =
      sc2.lamOp * (sc2.A s2 ^ (2 + dExp) * wNorm bStar c x + sc2.A s2 ^ 2 * wNorm (4 / 3) c x) := by
    rw [← e _ hA2p]
    ring
  rw [E1, E2]
  have hin : sc.A s ^ (2 + dExp) * wNorm bStar c x + sc.A s ^ 2 * wNorm (4 / 3) c x ≤
      sc2.A s2 ^ (2 + dExp) * wNorm bStar c x + sc2.A s2 ^ 2 * wNorm (4 / 3) c x :=
    add_le_add (mul_le_mul_of_nonneg_right h1 hb) (mul_le_mul_of_nonneg_right h2 hq)
  have hin0 : 0 ≤ sc.A s ^ (2 + dExp) * wNorm bStar c x + sc.A s ^ 2 * wNorm (4 / 3) c x :=
    add_nonneg (mul_nonneg hp1 hb) (mul_nonneg (sq_nonneg _) hq)
  exact mul_le_mul hl2 hin hin0 (hl.trans hl2)

/-- (7.1)–(7.2) pass to a schedule with fewer orders, the same weights on them, a larger
amplitude and a larger `λ_op`. -/
private theorem legGood_mb_mono (sc sc2 : Schedule) (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    (s s2 : ℝ) (G : Spatial.CellGrid l) (hord : sc2.orders ⊆ sc.orders)
    (hdw : ∀ m ∈ sc2.orders, sc2.dw m s2 = sc.dw m s) (hl : 0 ≤ sc.lamOp)
    (hl2 : sc.lamOp ≤ sc2.lamOp) (hA : 0 < sc.A s) (hA2 : sc.A s ≤ sc2.A s2)
    (h : MatrixBounds sc d s G) : MatrixBounds sc2 d s2 G := by
  obtain ⟨hJ, hS⟩ := h
  refine ⟨fun m hm => ?_, fun S hSm => ⟨fun x => ?_, fun I x m hm => ?_⟩⟩
  · rw [hdw m hm]
    exact hJ m (hord hm)
  · refine ((hS S hSm).1 x).trans (mul_le_mul_of_nonneg_right ?_
      (detect_wNorm_nonneg _ _ hc x))
    exact pow_le_pow_left₀ hA.le hA2 2
  · rw [hdw m hm]
    exact ((hS S hSm).2 I x m (hord hm)).trans
      (legGood_LLam_mono sc sc2 hc s s2 hl hl2 hA hA2 _)

/-- The local tests (7.17) at fraction `1` give the local tests at fraction `1/2` for a schedule
with fewer orders, the same weights on them, a larger amplitude and twice `λ_op`. -/
private theorem legGood_lt_half (sc sc2 : Schedule) (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    (s s2 C₀ : ℝ) (hord : sc2.orders ⊆ sc.orders)
    (hdw : ∀ m ∈ sc2.orders, sc2.dw m s2 = sc.dw m s) (hl : 0 ≤ sc.lamOp)
    (hl2 : sc2.lamOp = 2 * sc.lamOp) (hA : 0 < sc.A s) (hA2 : sc.A s ≤ sc2.A s2)
    (h : LocalTests sc d s C₀ 1) : LocalTests sc2 d s2 C₀ (1 / 2) := by
  have key : ∀ x : Site l → ℂ, 1 * sc.Lfun s * sc.Lam d.mass s x ≤
      1 / 2 * sc2.Lfun s2 * sc2.Lam d.mass s2 x := by
    intro x
    have hm := legGood_LLam_mono sc ⟨sc2.k, sc2.orders, sc2.dw, sc2.A, sc.lamOp⟩ hc s s2 hl
      le_rfl hA hA2 x
    have e : (⟨sc2.k, sc2.orders, sc2.dw, sc2.A, sc.lamOp⟩ : Schedule).Lfun s2 *
        (⟨sc2.k, sc2.orders, sc2.dw, sc2.A, sc.lamOp⟩ : Schedule).Lam d.mass s2 x =
        1 / 2 * sc2.Lfun s2 * sc2.Lam d.mass s2 x := by
      simp only [Schedule.Lfun, Schedule.Lam, hl2]
      ring
    linarith
  intro B hB hadm x hx S hS
  obtain ⟨h1, h2⟩ := h B hB hadm x hx S hS
  refine ⟨h1.trans (key x), fun m hm => ?_⟩
  rw [hdw m hm]
  exact (h2 m (hord hm)).trans (key x)

/-- The start bounds (10.26) at a state `(Z, t)` of a real symmetric `H₀ + diag Z` with
`𝔪 = 1/γ`: from `|ν_x| + 1/y_x ≤ e^{i_e}` with `y > 0`, the absorption `‖G‖ ≤ 1/(β min y)` with
`β = γe^{−t}` gives `log max(2, |ν| + 1/y, |G|) ≤ i_e + t + log 𝔪 + log 2`. -/
private theorem legGood_start (H0 : Matrix (Site l) (Site l) ℂ) (E γ t ie : ℝ) (Z : Site l → ℝ)
    (hH : RealSym H0) (hγ : 0 < γ) (hie : 0 ≤ ie) (ht : 0 ≤ t + Real.log (1 / γ))
    (hy : ∀ a, 0 < (stateData' H0 E γ (Z, t)).y a)
    (hΛ : ∀ a, ‖(stateData' H0 E γ (Z, t)).ν a‖ + 1 / (stateData' H0 E γ (Z, t)).y a ≤
      Real.exp ie) :
    LogCapLe (stateData' H0 E γ (Z, t)) (ie + t + Real.log (1 / γ) + Real.log 2) := by
  set d := stateData' H0 E γ (Z, t) with hd
  have hRS : RealSym (respHam' H0 Z) := by
    refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
    rw [respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  have hβ : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hyl : ∀ a, Real.exp (-ie) ≤ (d.ν a).im := fun a => by
    have h1 : 1 / d.y a ≤ Real.exp ie := by linarith [hΛ a, norm_nonneg (d.ν a)]
    rw [Real.exp_neg, ← one_div]
    rwa [one_div_le (hy a) (Real.exp_pos _)] at h1
  obtain ⟨-, hop⟩ := pencil_inv_le (E := E) hRS hβ (Real.exp_pos (-ie)) hyl
  have hGe : ∀ x' z, ‖d.G x' z‖ ≤ Real.exp (ie + t + Real.log (1 / γ)) := by
    intro x' z
    have h1 := runHypCaps_entry_le (by positivity) hop x' z
    have e : 1 / (d.β * Real.exp (-ie)) = Real.exp (ie + t + Real.log (1 / γ)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
      change 1 / (remVar γ t * Real.exp (-ie)) = _
      rw [remVar, Real.exp_neg, Real.exp_neg]
      field_simp
    rw [← e]
    exact h1
  have hE1 : Real.exp ie ≤ Real.exp (ie + t + Real.log (1 / γ)) :=
    Real.exp_le_exp.2 (by linarith)
  intro x x' z
  rw [Real.exp_add _ (Real.log 2), Real.exp_log (by norm_num)]
  have hE2 : 1 ≤ Real.exp (ie + t + Real.log (1 / γ)) := Real.one_le_exp (by linarith)
  refine max_le (by linarith) (max_le ?_ ?_)
  · linarith [hΛ x]
  · linarith [hGe x' z]

/-- The run hypotheses hold for every smaller size threshold `N₀`. -/
private theorem legGood_runHyps_mono {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 N0' AF D : ℝ}
    (h : RunHyps r gp aH Ng N0 AF D) (hN : N0' ≤ N0) : RunHyps r gp aH Ng N0' AF D := by
  obtain ⟨h1, h2, h3, h4, ⟨g1, g2, g3, g4, g5⟩, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, ⟨g1, g2, g3, hN.trans g4, g5⟩, h6, h7⟩

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- `K√(2 + t) ≤ t` for `t ≥ max(2, 2K²)`. -/
private theorem legGood_sqrt_row {K t : ℝ} (ht2 : 2 ≤ t) (htK : 2 * K ^ 2 ≤ t) :
    K * Real.sqrt (2 + t) ≤ t := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 + t by linarith)
  have hs0 := Real.sqrt_nonneg (2 + t)
  have h1 : (K * Real.sqrt (2 + t)) ^ 2 ≤ t ^ 2 := by
    rw [mul_pow, hs]
    nlinarith [sq_nonneg K]
  nlinarith

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- `log x ≤ 2√x` for `x > 0`. -/
private theorem legGood_log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The leg in force at a node of `[ret p, ret(p + 1))` is `p`. -/
private theorem legGood_returns_idx {ret : ℕ → ℕ} (hret : StrictMono ret) {p k : ℕ}
    (h1 : ret p ≤ k) (h2 : k < ret (p + 1)) : returns_idx ret k = p := by
  unfold returns_idx
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨p, h2⟩ fun i hi => ?_)
  by_contra hlt
  push Not at hlt
  have : ret (i + 1) ≤ ret p := hret.monotone (by omega)
  simp only [Set.mem_ofPred_eq] at hi
  omega

/-- (9.3) persists under a larger constant. -/
private theorem legGood_cellWeighted_mono {d : RespData l} {k : ℕ} {C C' : ℝ}
    {G : Spatial.CellGrid l} (hc : ∀ a, 0 < d.mass a) (h : CellWeighted d k C G) (hC : C ≤ C') :
    CellWeighted d k C' G :=
  fun S hS I x => (h S hS I x).trans (mul_le_mul_of_nonneg_right hC (detect_wNorm_nonneg _ _ hc _))

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- Arcs comparable at `ℓ` are comparable at `ℓ' ∈ [ℓ/2, ℓ]` with the upper constant doubled. -/
private theorem legGood_arc_rescale {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ ℓ' : ℝ}
    (hκm : 0 ≤ κm) (hκp : 0 ≤ κp) (h : Spatial.ArcComparable cz κm κp ℓ) (h1 : ℓ' ≤ ℓ)
    (h2 : ℓ ≤ 2 * ℓ') : Spatial.ArcComparable cz κm (2 * κp) ℓ' := by
  intro i
  obtain ⟨a, len, h0, hl, hcz, hlo, hhi⟩ := h i
  refine ⟨a, len, h0, hl, hcz, ?_, ?_⟩
  · rcases hlo with hlo | hlo
    · exact Or.inl ((mul_le_mul_of_nonneg_left h1 hκm).trans hlo)
    · exact Or.inr hlo
  · nlinarith

/-- The failure event of leg `p` is an event of the past at `ret (p + 1)`: the return reached
before the joint stop, the track predicate on the nodes of the leg, the gap and (9.2) at the
incoming trace, and the common event there with the singleton source bounds, are measurable
there. -/
private theorem legGood_legBad_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar)
    (aH Ng N0 AF D : ℝ) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D)
    (cg : ℕ → Spatial.CellGrid l) (T : ℕ → ℝ) (αret q Hn An : ℝ) (m' : ℕ) (S : ℕ → ℝ) (m : ℂ)
    (ρ₀ κm : ℝ) (Trk : ℕ → GridSpace (Site l) n Ωs → Prop) (p : ℕ)
    (hTrk : ∀ j, MeasurableSet[gridPast (R.ret p + j)] {ω | Trk j ω}) :
    MeasurableSet[gridPast (R.ret (p + 1))] (LegBad R cg T αret q Hn An m' S m ρ₀ κm Trk p) := by
  classical
  have hret : StrictMono R.ret := hR.1
  have hpp : R.ret p ≤ R.ret (p + 1) := hret.monotone (Nat.le_succ p)
  set r := R.leg p with hr
  set N := R.ret (p + 1) - R.ret p with hN
  have hkN : r.k₀ + N = R.ret (p + 1) := by
    rw [hr, hR.2.1 p, hN]
    exact Nat.add_sub_cancel' hpp
  obtain ⟨-, -, hG, hν⟩ := legGood_dat_meas r gp aH Ng N0 AF D (hH p) N
  rw [hkN] at hG hν
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (R.ret (p + 1))
  have hΔ : ∀ c, Measurable fun ω => R.comp p c ω := fun c => (hR.2.2.2.1 p c).1
  have hU := uniform_unifGood_meas (1 / r.γ) (remVar r.γ (r.t N)) hG hν hΔ (cg (p + 1))
    (R.nc p) αret (T (p + 1)) q Hn An (4 * m') (m' + 10) S m ρ₀ (1 / 4)
  have hE0 := uniform_empErr_meas (1 / r.γ) (remVar r.γ (r.t N))
    (G := fun ω => (r.dat ω N).G) hν m ρ₀ (1 / 4)
  have hE1 := uniform_empErr_meas (1 / r.γ) (remVar r.γ (r.t N))
    (G := fun ω => (r.dat ω N).G) hν m (min ρ₀ κm) (1 / 4)
  have hsg : MeasurableSet {ω | ∀ x, SourceBoundOn (r.dat ω N)
      (srcSpace (0 : Matrix (Site l) (Site l) ℂ) x) (Real.exp (-(T (p + 1) / 200))) (m' + 10)
        S} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => uniform_srcBound_meas (1 / r.γ) (remVar r.γ (r.t N)) hG hν
      (Δ := fun _ => (0 : Matrix (Site l) (Site l) ℂ)) measurable_const x _ (m' + 10) S
  have hQ : Measurable fun ω => analyticQ (r.dat ω N).G (r.dat ω N).β := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    have hGab : Measurable fun ω => (r.dat ω N).G a b := hG.eval_matrix
    change Measurable fun ω => ((remVar r.γ (r.t N) : ℝ) : ℂ) * (r.dat ω N).G a b ^ 2
    fun_prop
  have hgap' := legGood_opNormLe_meas hQ q
  have hreach := uniform_reach_meas R hR gp aH Ng N0 AF D hH (p + 1)
  have htrk : MeasurableSet {ω | ∀ j < N, Trk j ω} := by
    have e : {ω | ∀ j < N, Trk j ω} = ⋂ j ∈ Finset.range N, {ω | Trk j ω} := by
      ext ω
      simp
    rw [e]
    exact Finset.measurableSet_biInter _ fun j hj =>
      gridPast_mono (by have := Finset.mem_range.1 hj; omega) _ (hTrk j)
  have e : LegBad R cg T αret q Hn An m' S m ρ₀ κm Trk p =
      {ω | R.ret (p + 1) - R.ret 0 ≤ R.uStop ω} ∩ {ω | ∀ j < N, Trk j ω} ∩
        ({ω | OpNormLe (analyticQ (r.dat ω N).G (r.dat ω N).β) q} ∩
          {ω | EmpErr (r.dat ω N) m ρ₀ (1 / 4)} ∩ {ω | EmpErr (r.dat ω N) m (min ρ₀ κm) (1 / 4)}) ∩
        ({ω | UnifGood (r.dat ω N) (cg (p + 1)) (R.nc p) (fun c => R.comp p c ω) αret (T (p + 1))
            q Hn An (4 * m') (m' + 10) S m ρ₀ (1 / 4)} ∩
          {ω | EmpErr (r.dat ω N) m (min ρ₀ κm) (1 / 4)} ∩
          {ω | ∀ x, SourceBoundOn (r.dat ω N) (srcSpace (0 : Matrix (Site l) (Site l) ℂ) x)
            (Real.exp (-(T (p + 1) / 200))) (m' + 10) S})ᶜ := by
    ext ω
    simp only [LegBad, RetGlob, RetGood, Nat.add_sub_cancel, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_compl_iff, LegRun.datAt]
    tauto
  rw [e]
  exact ((hreach.inter htrk).inter ((hgap'.inter hE0).inter hE1)).inter
    ((hU.inter hE1).inter hsg).compl

/-- Inside the guard at node `j`, the state has `y > 0`, positive masses, `h > 0` and the mass
cap `K_V`. -/
private theorem legGood_guard_pos (r : Run l n Ωs) (hB : r.BaseOK) (hγ : 0 < r.γ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (h : (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) :
    (∀ a, 0 < (r.dat ω j).y a) ∧ (∀ a, 0 < (r.dat ω j).mass a) ∧ 0 < (r.dat ω j).h ∧
      MassCap (r.dat ω j) r.gp.KV := by
  obtain ⟨hdom, hRG, -⟩ := h
  have hy := i9_y_pos (hB.2 ω) hγ hdom
  have hc := sourcesSteps_mass_pos (hB.2 ω) hγ hdom
  have hh : 0 < (r.dat ω j).h := by
    obtain ⟨a⟩ : Nonempty (Site l) := inferInstance
    have h1 : 0 < (r.dat ω j).h * (r.dat ω j).y a ^ 2 := hc a
    have h2 : 0 < (r.dat ω j).y a ^ 2 := pow_pos (hy a) 2
    exact lt_of_not_ge fun hle => absurd h1 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hle h2.le))
  exact ⟨hy, hc, hh, hRG.2.2.2.2.1⟩

/-- On the failure event of leg `p < J`, the next return is at most `n`, and the run of leg `p`
is alive and inside its guard at every node before the incoming trace. -/
private theorem legGood_legBad_alive (R : LegRun l n Ωs) (hR : R.OK) (p : ℕ) (hpJ : p < R.J)
    (ω : GridSpace (Site l) n Ωs) (h : R.ret (p + 1) - R.ret 0 ≤ R.uStop ω) :
    R.ret (p + 1) ≤ n ∧ ∀ j < R.ret (p + 1) - R.ret p, ((R.leg p).st ω j).1 = true ∧
      ((R.leg p).st ω j).2 ∈ (R.leg p).guard ω ((R.leg p).k₀ + j) := by
  have hret : StrictMono R.ret := hR.1
  have h0p : R.ret 0 < R.ret (p + 1) := hret (Nat.succ_pos p)
  have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
  have h0p' : R.ret 0 ≤ R.ret p := hret.monotone (Nat.zero_le p)
  set bad : ℕ → GridSpace (Site l) n Ωs → Prop :=
    fun j ω => ¬ R.AliveTo ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1) with hbad
  set jm := min (R.ret (R.J + 1)) n - R.ret 0 with hjm
  have hU : R.uStop ω = firstBad bad jm ω := rfl
  rw [hU] at h
  have hjmM : R.ret (p + 1) - R.ret 0 ≤ jm := h.trans (firstBad_le _ _ _)
  have hn : R.ret (p + 1) ≤ n := by
    have h1 : R.ret (p + 1) - R.ret 0 ≤ min (R.ret (R.J + 1)) n - R.ret 0 := hjmM
    have h2 := min_le_right (R.ret (R.J + 1)) n
    omega
  refine ⟨hn, fun j hj => ?_⟩
  have hk : R.ret 0 + (R.ret p + j - R.ret 0) = R.ret p + j := by omega
  have hlt : R.ret p + j - R.ret 0 < firstBad bad jm ω := by
    have h1 : R.ret p + j - R.ret 0 < R.ret (p + 1) - R.ret 0 := by omega
    exact h1.trans_le h
  have hnb := legGood_lt_firstBad bad jm ω hlt
  simp only [hbad, not_not, hk] at hnb
  have hidx : R.legIdx (R.ret p + j) = p := by
    unfold LegRun.legIdx
    rw [legGood_returns_idx hret (p := p) (by omega) (by omega)]
    exact min_eq_left hpJ.le
  rw [hidx] at hnb
  have ha := hnb p le_rfl (R.ret p + j + 1) (by omega) (by
    simp only [lt_irrefl, ↓reduceIte]
    exact le_min (by omega) le_rfl)
  have e : R.ret p + j + 1 - R.ret p = j + 1 := by omega
  rw [e] at ha
  exact legGood_alive_succ (R.leg p) ω j ha

/-- A first violation of node conditions measurable at their nodes, capped at `N` with
`k₀ + N ≤ n`, that include alive and inside the guard: a stopping index of the run, alive
before it, with the conditions at every node before it, equal to `N` when they hold below `N`. -/
private theorem legGood_stop (r : Run l n Ωs) (Q : ℕ → GridSpace (Site l) n Ωs → Prop) (N : ℕ)
    (hQ : ∀ j, MeasurableSet[gridPast (r.k₀ + j)] {ω | Q j ω}) (hN : r.k₀ + N ≤ n)
    (hAG : ∀ j ω, Q j ω → (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) :
    ∃ τ : GridSpace (Site l) n Ωs → ℕ, r.IsStop τ ∧ r.AliveBefore τ ∧
      (∀ ω j, j < τ ω → Q j ω) ∧ (∀ ω, (∀ j < N, Q j ω) → τ ω = N) := by
  have hbad : ∀ j, MeasurableSet[gridPast (r.k₀ + j)] {ω | ¬ Q j ω} := fun j => (hQ j).compl
  have hlt : ∀ ω j, j < firstBad (fun j ω => ¬ Q j ω) N ω → Q j ω := fun ω j hj => by
    have h := legGood_lt_firstBad (fun j ω => ¬ Q j ω) N ω hj
    simpa using h
  refine ⟨firstBad (fun j ω => ¬ Q j ω) N, legGood_isStop r _ N hbad hN,
    fun ω j hj => hAG j ω (hlt ω j hj), hlt, fun ω h => ?_⟩
  exact legGood_firstBad_eq _ N ω fun j hj hb => hb (h j hj)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The union bound over four events, `V²` events indexed by pairs of sites and `V` events
indexed by sites, each of measure at most `c μ(A)`. -/
private theorem legGood_sum_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B s0 s1 s2 s3 : Set Ω) (sy : Site l × Site l → Set Ω) (sx : Site l → Set Ω) (c : ENNReal)
    (h0 : μ s0 ≤ c * μ A) (h1 : μ s1 ≤ c * μ A) (h2 : μ s2 ≤ c * μ A) (h3 : μ s3 ≤ c * μ A)
    (hy : ∀ i, μ (sy i) ≤ c * μ A) (hx : ∀ i, μ (sx i) ≤ c * μ A)
    (hsub : A ∩ B ⊆ s0 ∪ s1 ∪ s2 ∪ s3 ∪ (⋃ i, sy i) ∪ ⋃ i, sx i) :
    μ (A ∩ B) ≤ ((Fintype.card (Site l) : ENNReal) ^ 2 + Fintype.card (Site l) + 4) * c * μ A := by
  have hY : μ (⋃ i, sy i) ≤ (Fintype.card (Site l) : ENNReal) ^ 2 * (c * μ A) := by
    refine (measure_iUnion_fintype_le μ sy).trans ?_
    refine (Finset.sum_le_sum fun i _ => hy i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    push_cast
    rw [sq]
  have hX : μ (⋃ i, sx i) ≤ (Fintype.card (Site l) : ENNReal) * (c * μ A) := by
    refine (measure_iUnion_fintype_le μ sx).trans ?_
    refine (Finset.sum_le_sum fun i _ => hx i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc μ (A ∩ B) ≤ μ (s0 ∪ s1 ∪ s2 ∪ s3 ∪ (⋃ i, sy i) ∪ ⋃ i, sx i) := measure_mono hsub
    _ ≤ μ s0 + μ s1 + μ s2 + μ s3 + μ (⋃ i, sy i) + μ (⋃ i, sx i) := by
      have u1 := measure_union_le (μ := μ) (s0 ∪ s1 ∪ s2 ∪ s3 ∪ ⋃ i, sy i) (⋃ i, sx i)
      have u2 := measure_union_le (μ := μ) (s0 ∪ s1 ∪ s2 ∪ s3) (⋃ i, sy i)
      have u3 := measure_union_le (μ := μ) (s0 ∪ s1 ∪ s2) s3
      have u4 := measure_union_le (μ := μ) (s0 ∪ s1) s2
      have u5 := measure_union_le (μ := μ) s0 s1
      refine u1.trans (add_le_add (u2.trans (add_le_add (u3.trans (add_le_add (u4.trans
        (add_le_add u5 le_rfl)) le_rfl)) le_rfl)) le_rfl)
    _ ≤ c * μ A + c * μ A + c * μ A + c * μ A +
        (Fintype.card (Site l) : ENNReal) ^ 2 * (c * μ A) +
        (Fintype.card (Site l) : ENNReal) * (c * μ A) := by gcongr
    _ = ((Fintype.card (Site l) : ENNReal) ^ 2 + Fintype.card (Site l) + 4) * c * μ A := by
      ring

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- `K√γ ≤ 1` for `log(1 + K²) ≤ log(1/γ)` and `γ > 0`. -/
private theorem legGood_sqrt_gamma {K γ : ℝ} (hγ : 0 < γ)
    (h : Real.log (1 + K ^ 2) ≤ Real.log (1 / γ)) : K * Real.sqrt γ ≤ 1 := by
  have h1 : 1 + K ^ 2 ≤ 1 / γ := (Real.log_le_log_iff (by positivity) (by positivity)).1 h
  have h2 : K ^ 2 * γ ≤ 1 := by
    rw [le_div_iff₀ hγ] at h1
    nlinarith
  have hs := Real.sq_sqrt hγ.le
  have hs0 := Real.sqrt_nonneg γ
  nlinarith [sq_nonneg (K * Real.sqrt γ - 1)]

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The envelope start row: for `t ≥ max(2, 128C_X²)`, `0 ≤ Δ ≤ t`, `2C_X√γ ≤ 1` and `i₀ ≤ t`,
`i₀ + C_X(√(1 + Δ) + Δ√γ) + C_X(1 + log(2 + Δ)) ≤ 2t`. -/
private theorem legGood_row_env {CX γ t Δ i₀ : ℝ} (hCX : 0 < CX) (hγ : 2 * CX * Real.sqrt γ ≤ 1)
    (ht2 : 2 ≤ t) (htC : 128 * CX ^ 2 ≤ t) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ t) (hi : i₀ ≤ t) :
    i₀ + CX * (Real.sqrt (1 + Δ) + Δ * Real.sqrt γ) + CX * (1 + Real.log (2 + Δ)) ≤ 2 * t := by
  set s := Real.sqrt (2 + t) with hs
  have hs1 : 1 ≤ s := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1 : Real.sqrt (1 + Δ) ≤ s := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.log (2 + Δ) ≤ 2 * s := (legGood_log_le_sqrt (by linarith)).trans
    (by linarith [Real.sqrt_le_sqrt (show 2 + Δ ≤ 2 + t by linarith)])
  have h3 : CX * (Δ * Real.sqrt γ) ≤ t / 2 := by
    have : CX * (Δ * Real.sqrt γ) = Δ * (CX * Real.sqrt γ) := by ring
    rw [this]
    nlinarith
  have h4 : 8 * CX * s ≤ t := by
    have := legGood_sqrt_row (K := 8 * CX) ht2 (by nlinarith)
    linarith
  nlinarith

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The cap row of the site pairs: for `T ≥ max(2, 2K²)` with `K = 4(3C + 2)/α`, `0 ≤ Δ ≤ T`
and `4C√γ ≤ α ≤ 1`, `C(√(1 + Δ) + Δ√γ + log(2 + Δ)) + 2 log 2 ≤ αT/2`. -/
private theorem legGood_row_cap {C α γ T Δ : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hγ : 4 * C * Real.sqrt γ ≤ α) (hT2 : 2 ≤ T) (hTK : 2 * (4 * (3 * C + 2) / α) ^ 2 ≤ T)
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ T) :
    C * (Real.sqrt (1 + Δ) + Δ * Real.sqrt γ + Real.log (2 + Δ)) + 2 * Real.log 2 ≤
      α * T / 2 := by
  set s := Real.sqrt (2 + T) with hs
  have hs1 : 1 ≤ s := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1 : Real.sqrt (1 + Δ) ≤ s := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.log (2 + Δ) ≤ 2 * s := (legGood_log_le_sqrt (by linarith)).trans
    (by linarith [Real.sqrt_le_sqrt (show 2 + Δ ≤ 2 + T by linarith)])
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h3 : C * (Δ * Real.sqrt γ) ≤ α * T / 4 := by
    have : C * (Δ * Real.sqrt γ) = Δ * (C * Real.sqrt γ) := by ring
    rw [this]
    have hc0 : 0 ≤ C * Real.sqrt γ := mul_nonneg hC.le (Real.sqrt_nonneg _)
    nlinarith
  have h4 : 4 * (3 * C + 2) / α * s ≤ T := legGood_sqrt_row hT2 hTK
  have h5 : (3 * C + 2) * s ≤ α * T / 4 := by
    have e : 4 * (3 * C + 2) / α * s = 4 * ((3 * C + 2) * s) / α := by ring
    rw [e, div_le_iff₀ hα] at h4
    linarith
  nlinarith

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The regularizer row of the sources: with `C_κ ≥ 0`, `(C_κ + 1)η < 1/400`, `t′ ≤ s_r + 1 ≤ ηT`,
`s_r ≥ 0`, `400C_κ ≤ T`, `t″ ≥ T − 1` and `γ ≤ 1`,
`e^{C_κ(1 + t′)}e^{−(t″ − t′)/100}γ ≤ e^{−T/200}`. -/
private theorem legGood_row_reg {Cκ η sr t' t'' T γ : ℝ} (hCκ : 0 ≤ Cκ) (hη : 0 < η)
    (hCη : (Cκ + 1) * η < 1 / 400) (hsr : 0 ≤ sr) (ht' : t' ≤ sr + 1) (hsrT : sr + 1 ≤ η * T)
    (hCT : 400 * Cκ ≤ T) (ht'' : T - 1 ≤ t'') (hγ1 : γ ≤ 1) :
    kappaRegL Cκ t' (1 / 100) t'' * γ ≤ Real.exp (-(T / 200)) := by
  unfold kappaRegL
  rw [← Real.exp_add]
  have hT0 : 0 ≤ T := by linarith
  have hηT : t' ≤ η * T := ht'.trans hsrT
  have e1 : (Cκ + 1 / 100) * t' ≤ (Cκ + 1 / 100) * (η * T) :=
    mul_le_mul_of_nonneg_left hηT (by positivity)
  have e2 : (Cκ + 1) * η * T ≤ T / 400 := by nlinarith
  have hexp : Cκ * (1 + t') + -(1 / 100 * (t'' - t')) ≤ -(T / 200) := by nlinarith
  calc Real.exp (Cκ * (1 + t') + -(1 / 100 * (t'' - t'))) * γ
      ≤ Real.exp (Cκ * (1 + t') + -(1 / 100 * (t'' - t'))) * 1 :=
        mul_le_mul_of_nonneg_left hγ1 (Real.exp_pos _).le
    _ ≤ Real.exp (-(T / 200)) := by rw [mul_one]; exact Real.exp_le_exp.2 hexp

/-- `{j < τ}` is an event of the past at `k₀ + j` for a stopping index `τ`. -/
private theorem legGood_lt_meas (r : Run l n Ωs) {τ : GridSpace (Site l) n Ωs → ℕ}
    (hτ : r.IsStop τ) (j : ℕ) : MeasurableSet[gridPast (r.k₀ + j)] {ω | j < τ ω} := by
  have e : {ω | j < τ ω} = {ω | τ ω ≤ j}ᶜ := by
    ext ω
    simp
  rw [e]
  exact (hτ.1 j).compl

/-- The ceilings (9.5) and (7.1)–(7.2) at node `j` form an event of the past at `k₀ + j`. -/
private theorem legGood_nt_meas (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (h : RunHyps r gp aH Ng N0 AF D) (j : ℕ) (sc : Schedule) (G : Spatial.CellGrid l)
    (low : Finset ℕ) (K : ℕ → ℝ) :
    MeasurableSet[gridPast (r.k₀ + j)] {ω | (∀ jj ∈ low, (r.dat ω j).J jj ≤ K jj) ∧
      MatrixBounds sc (r.dat ω j) (r.t j) G} := by
  have hD := legGood_dat_meas r gp aH Ng N0 AF D h j
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (legGood_mb_meas_matrixBounds sc (r.t j)
    G hD))
  exact Measurable.forall fun jj => Measurable.forall fun _ => measurableSet_setOfPred.1
    (measurableSet_le (legGood_mb_meas_J hD jj) measurable_const)

/-- The envelope (10.26) from node `j′` on, at node `j`, is an event of the past at `k₀ + j`. -/
private theorem legGood_ev1_meas (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (h : RunHyps r gp aH Ng N0 AF D) (j j' : ℕ) (t c : ℝ) :
    MeasurableSet[gridPast (r.k₀ + j)] {ω | j' ≤ j → EnvLe (r.dat ω j) t c} := by
  by_cases hj : j' ≤ j
  · simpa [hj] using legGood_envLe_meas r gp aH Ng N0 AF D h j t c
  · simp only [hj, false_imp_iff, Set.ofPred_true]
    exact @MeasurableSet.univ _ (gridPast (r.k₀ + j))

/-- The caps (10.26) at two levels give the cap at the smaller level. -/
private theorem legGood_logCap_min {d : RespData l} {a b : ℝ} (ha : LogCapLe d a)
    (hb : LogCapLe d b) : LogCapLe d (min a b) := fun x x' z => by
  rw [Real.exp_monotone.map_min]
  exact le_min (ha x x' z) (hb x x' z)

/-- The cap (10.26) is monotone in its level. -/
private theorem legGood_logCap_mono {d : RespData l} {a b : ℝ} (ha : LogCapLe d a) (h : a ≤ b) :
    LogCapLe d b := fun x x' z => (ha x x' z).trans (Real.exp_le_exp.2 h)

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The ceiling (9.5) after its start is at most `H° + H⁺` for `H⁺ ≥ 0`. -/
private theorem legGood_ceil_le {Hc Hp i s : ℝ} (hHp : 0 ≤ Hp) (hs : i ≤ s) :
    ceilH Hc Hp i s ≤ Hc + Hp := by
  unfold ceilH
  have : Real.exp (-(s - i) / 100) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The ceiling (9.5) on the plateau: `H° + H⁺e^{−(s − i)/100} ≤ H° + 1` for
`0 ≤ H⁺ ≤ X` and `log(1 + X) ≤ (s − i)/100`. -/
private theorem legGood_ceil_plateau {Hc Hp X i s : ℝ} (hHp : 0 ≤ Hp) (hX : Hp ≤ X)
    (hs : Real.log (1 + X) ≤ (s - i) / 100) : ceilH Hc Hp i s ≤ Hc + 1 := by
  unfold ceilH
  have hX0 : 0 ≤ X := hHp.trans hX
  have h1 : Real.exp (-(s - i) / 100) ≤ 1 / (1 + X) := by
    rw [show -(s - i) / 100 = -((s - i) / 100) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      ((Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.2 hs))
  have h2 : Hp * Real.exp (-(s - i) / 100) ≤ X * (1 / (1 + X)) :=
    mul_le_mul hX h1 (Real.exp_pos _).le hX0
  have h3 : X * (1 / (1 + X)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  linarith

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The weight (9.18) on the plateau: `d_n(s) = δ_n` for `C_init i ≤ (s − i)/100`, `δ_n ≤ 1`. -/
private theorem legGood_dWeight_plat {δn Cinit i s : ℝ} (hδ : δn ≤ 1)
    (h : Cinit * i ≤ (s - i) / 100) : dWeight δn Cinit i s = δn :=
  min_eq_left (hδ.trans (Real.one_le_exp (by linarith)))

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The amplitude (9.19) of a leg lies in `(0, A∘ + A₊]` for `A∘ ≥ 1`, `A₊ ≥ 0`, `λ_A ≥ 0`. -/
private theorem legGood_sched_A (k : ℕ) (δk δn Cinit i A0 Ap lamA lamOp s : ℝ) (hA0 : 1 ≤ A0)
    (hAp : 0 ≤ Ap) (hlam : 0 ≤ lamA) :
    0 < (legSched k δk δn Cinit i A0 Ap lamA lamOp).A s ∧
      (legSched k δk δn Cinit i A0 Ap lamA lamOp).A s ≤ A0 + Ap := by
  change 0 < A0 + Ap * Real.exp (-(lamA * (max s i - i))) ∧
    A0 + Ap * Real.exp (-(lamA * (max s i - i))) ≤ A0 + Ap
  have h0 : 0 ≤ Ap * Real.exp (-(lamA * (max s i - i))) := mul_nonneg hAp (Real.exp_pos _).le
  have h1 : Real.exp (-(lamA * (max s i - i))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [le_max_right s i])
  refine ⟨by linarith, ?_⟩
  nlinarith

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The amplitude (9.19) on the plateau: `A(s) ≤ A∘ + 1` for `s ≥ i` and
`log(1 + A₊) ≤ λ_A(s − i)`. -/
private theorem legGood_sched_A_plat (k : ℕ) (δk δn Cinit i A0 Ap lamA lamOp s : ℝ)
    (hAp : 0 ≤ Ap) (hs : i ≤ s) (h : Real.log (1 + Ap) ≤ lamA * (s - i)) :
    (legSched k δk δn Cinit i A0 Ap lamA lamOp).A s ≤ A0 + 1 := by
  change A0 + Ap * Real.exp (-(lamA * (max s i - i))) ≤ A0 + 1
  rw [max_eq_left hs]
  have h1 : Real.exp (-(lamA * (s - i))) ≤ 1 / (1 + Ap) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      ((Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.2 h))
  have h2 : Ap * Real.exp (-(lamA * (s - i))) ≤ Ap * (1 / (1 + Ap)) :=
    mul_le_mul_of_nonneg_left h1 hAp
  have h3 : Ap * (1 / (1 + Ap)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  linarith

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- `e^x ≤ 2` for `x ≤ 1/2`. -/
private theorem legGood_exp_half {x : ℝ} (h : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  calc Real.exp x ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
    _ = 2 := Real.exp_log (by norm_num)

end LegTools

/-- §18.2 [re:uniform], one leg, in the order of choices of §9.2.4 [sc-B19-12], §10.2.6
[sc-B20-6] and §18.2: the low ceilings `H°`, `D_j` and the low source
thresholds `S_lo` first (the restart sources run on the plateau, where `J_j ≤ H_j° + 1`); then
`H⁺` on `{0, 60}`; then `m′`, `δ_n`, `H_n`, `S = 2S_rs` and `C_κ`; then `α_ret`, `η_src`;
then `H₁₂₀⁺`, `W`, `δ_k`; then `λ_op, D₁, λ_A, A∘` and the operator bound `A_n` of the plateau
schedule `(4m′, {4m′}, δ_n, A∘ + 1, λ_op)`; then `C_in`, `A₊`; then the thresholds on `c_p`
and `a₀` (plateau, decay `A₊e^{−λ_A(s − T_p)} ≤ 1`, `K₁₂₀` decay, cap and sizes). For a leg
`p < J` started at `T_p` with `LegStart` on `A′ ∈ ℱ_{ret p}`, with an adapted track predicate
that gives the leg comparisons: the failure event `LegBad` of the leg is an event of the past at
`ret (p + 1)`, of conditional probability at most `(V² + V + 4)V^{−D}` on `A′`. -/
theorem uniform_legGood (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH κm κp ρ₀ cK D : ℝ) (mlo mhi b B Cinit C₀ Cε : ℝ) (Rst : ℝ → ℝ) (hD : 0 < D)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < b ∧ b ≤ B)
    (hC : 2 ≤ Cinit) (hC₀ : 5 < C₀) (hCε : 0 < Cε) (hRst : ∀ w, 1 ≤ Rst w) :
    ∃ Hc : ℕ → ℝ, (∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 < Hc j) ∧ ∃ Dj : ℕ → ℝ → ℝ,
    ∃ Slo : ℕ → ℝ, (∀ j, 1 ≤ Slo j) ∧
    ∀ Hp : ℕ → ℝ, (∀ j ∈ ({0, 60} : Finset ℕ), 0 ≤ Hp j) →
    ∃ m' : ℕ, 600 ≤ m' ∧ ∃ δn : ℝ, 0 < δn ∧ δn ≤ 1 ∧
    ∃ (Hn : ℝ) (S : ℕ → ℝ), 0 < Hn ∧ Monotone S ∧ (∀ j, 1 ≤ S j) ∧
      (∀ j : ℕ, j ≤ 30 → S j = 2 * Slo j) ∧
    ∃ Cκ : ℝ, 0 ≤ Cκ ∧
    ∀ αret : ℝ, 0 < αret → ∀ ηsrc : ℝ, 0 < ηsrc → (Cκ + 1) * ηsrc < 1 / 400 →
    ∀ H120p : ℝ, 0 ≤ H120p →
    ∃ W : Finset ℝ, 1 ∈ W ∧ (∀ w ∈ W, 0 < w) ∧
    ∃ δk0 : ℝ, 0 < δk0 ∧ ∀ δk : ℝ, 0 < δk → δk ≤ δk0 →
    ∃ lamOp D1 lamA : ℝ, 0 < lamOp ∧ lamOp ≤ 1 ∧ 0 < lamA ∧ lamA * D1 ≤ Real.log 2 ∧
    ∃ A0 : ℝ, 1 ≤ A0 ∧ ∃ An : ℝ, 0 < An ∧
    ∀ Cin : ℝ, ∃ Ap0 : ℝ, ∀ Ap : ℝ, Ap0 ≤ Ap →
    ∃ cpE aE : ℝ, 0 < cpE ∧ 0 < aE ∧ ∀ cp a0 : ℝ, 0 < cp → cp ≤ cpE → 0 < a0 → a0 ≤ aE →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng : ℝ) (T : ℕ → ℝ) (rk : ℕ → ℕ) (cg : ℕ → Spatial.CellGrid l) (m : ℂ) (p : ℕ)
      (env ic ie : ℝ) (Trk : ℕ → GridSpace (Site l) n Ωs → Prop)
      (A' : Set (GridSpace (Site l) n Ωs)),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) →
      (∀ c, Measurable[gridPast (R.ret p)] fun ω => R.comp p c ω) →
      (∀ i, T i = gridTime (R.leg 0).g (R.ret i)) → p < R.J →
      T (p + 1) ≤ pVol l / 100 → 1 / (R.leg 0).γ ≤ l →
      pVol l * (R.leg 0).γ ≤ cp → ((rk p : ℝ) + 1) * (R.leg 0).γ ≤ a0 →
      (∀ c ω, c < R.nc p →
        OrdComp (R.comp p c ω) (R.supp p c ω) (rk p) ((1 / (R.leg 0).γ) ^ cK)) →
      (∀ c c' ω, c < R.nc p → c' < R.nc p → c ≠ c' →
        Separated (R.supp p c ω) (R.supp p c' ω) (T (p + 1))) →
      (cg (p + 1)).Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (T (p + 1))) →
      (3 + 100 * Cinit) * T p + 1 ≤ ηsrc * T (p + 1) → 400 * Cκ ≤ T (p + 1) →
      ie ≤ 100 * Cinit * T p → 35 * (1 + ic) ≤ αret * T (p + 1) / 2 →
      (∀ j ∈ ({60, 120} : Finset ℕ), ∀ s, 2 * Hc 0 < ceilH (Hc 0) (Hp 0) (T p) s →
        Dj j (Hc 0 + Hp 0) ≤ ceilH (Hc j) (Function.update Hp 120 H120p j) (T p) s) →
      MeasurableSet[gridPast (R.ret p)] A' →
      (∀ ω ∈ A', LegStart ((R.leg p).dat ω 0) (R.leg 0).γ (T p) m' δk δn Cinit A0 Ap lamA
        lamOp C₀ Hc Hp H120p Cin env ic ie) →
      (∀ j, MeasurableSet[gridPast (R.ret p + j)] {ω | Trk j ω}) →
      (∀ ω j, Trk j ω → ∀ G : Spatial.CellGrid l,
        G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) →
        LegComp ((R.leg p).dat ω j) (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) G κm κp
          mlo mhi b B Cε Rst W) →
      MeasurableSet[gridPast (R.ret (p + 1))] (LegBad R cg T αret gp.q Hn An m' S m ρ₀ κm Trk p) ∧
        gridMeasure P (A' ∩ LegBad R cg T αret gp.q Hn An m' S m ρ₀ κm Trk p) ≤
          ENNReal.ofReal ((((l : ℝ) ^ 2) ^ 2 + (l : ℝ) ^ 2 + 4) * ((l : ℝ) ^ 2) ^ (-D)) *
            gridMeasure P A' := by
  classical
  obtain ⟨hq0, hq1, hJ1, hAc1⟩ := hgp
  have hgp' : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac := ⟨hq0, hq1, hJ1, hAc1⟩
  obtain ⟨hκm0, hκm4, hκp4⟩ := hκ
  -- the envelope constant `C_X` of the restarts
  obtain ⟨CX, hCX, cvE, hcvE, AFE, HE⟩ := restart_envelope gp hgp' aH D hD
  -- the low ceilings `H°` and `D_j` of the leg recovery
  obtain ⟨Hc, hHc, Dj, HR1⟩ := leg_recovery' gp hgp' aH D κm κp mlo mhi b B Cinit C₀ Cε Rst hD
    ⟨hκm0, hκm4, hκp4⟩ hm hb hC hC₀ hCε hRst 600
  -- the low source thresholds at the plateau ceilings `H_j° + 1`
  obtain ⟨Slo, hSlo, HS1⟩ := restart_sources' gp hgp' aH D CX hD hCX (Hc 0 + 1) (Hc 60 + 1)
    (Hc 120 + 1)
  refine ⟨Hc, hHc, Dj, Slo, hSlo, fun Hp hHp => ?_⟩
  have hHp0 : 0 ≤ Hp 0 := hHp 0 (by simp)
  have hHp60 : 0 ≤ Hp 60 := hHp 60 (by simp)
  have hHc0 : 0 < Hc 0 := hHc 0 (by simp)
  obtain ⟨m', -, hm'600, δn, hδn0, hδn1, HR2⟩ := HR1 Hp hHp
  obtain ⟨Cκ, hCκ, HS2⟩ := HS1 (m' + 10) (4 * m') (by omega) (by omega)
  set Ckrs : ℝ := 4 / δn ^ (16 * m') with hCkrs
  have hCkrs0 : 0 < Ckrs := by positivity
  obtain ⟨Srs, hSmono, hS1, hSlo30, HS3⟩ := HS2 δn Ckrs hδn0 hδn1
  set Hn' : ℝ := Hc 0 + Hp 0 + Ckrs + 1 with hHn'
  have hHn'1 : 1 ≤ Hn' := by linarith
  refine ⟨m', hm'600, δn, hδn0, hδn1, 2 * Hn', fun j => 2 * Srs j, by linarith,
    fun i j hij => by simp only; linarith [hSmono hij], fun j => by linarith [hS1 j],
    fun j hj => by simp only; rw [hSlo30 j hj], Cκ, hCκ, ?_⟩
  intro αret hα ηsrc hη hηC H120p hH120
  obtain ⟨W, hW1, hWpos, δk0, hδk00, HR3⟩ := HR2 H120p hH120
  refine ⟨W, hW1, hWpos, δk0, hδk00, fun δk hδk hδkle => ?_⟩
  obtain ⟨lamOp, D1, lamA, hl0, hl1, hlA, hlD, A0, hA0, HR4⟩ := HR3 δk hδk hδkle
  -- the cell constant of the plateau schedule with `2λ_op` (the local tests at fraction `1/2`)
  obtain ⟨Ccell, hCcell, HC⟩ := highImprove_cells κm (2 * κp) gp.KV C₀
    ⟨hκm0, by linarith⟩ (by linarith) (4 * m') δn (2 * lamOp) (A0 + 1) hδn0
  refine ⟨lamOp, D1, lamA, hl0, hl1, hlA, hlD, A0, hA0, 2 * max Ccell 1, by positivity,
    fun Cin => ?_⟩
  obtain ⟨Ap0r, HR5⟩ := HR4 Cin
  refine ⟨max Ap0r 0, fun Ap hAp => ?_⟩
  have hAp0 : 0 ≤ Ap := (le_max_right _ _).trans hAp
  obtain ⟨cvR, hcvR, AFR, HR6⟩ := HR5 Ap ((le_max_left _ _).trans hAp)
  -- the plateau schedule and the schedule of the site pairs
  set sc' : Schedule := ⟨4 * m', {4 * m'}, fun _ _ => δn, fun _ => A0 + 1, lamOp⟩ with hsc'
  set sclt : Schedule := ⟨m', {m'}, fun _ _ => δk, fun _ => A0 + Ap, lamOp⟩ with hsclt
  have hv' : sc'.Valid δn (A0 + 1) := by
    refine ⟨by simp only [hsc']; omega, Or.inl rfl, hδn0, fun _ => rfl, ?_, ?_,
      continuous_const, fun _ _ _ => le_rfl, ⟨A0 + 1, ?_⟩, by linarith, fun _ => le_rfl, hl0, hl1⟩
    · intro m hm hmk
      exact absurd (Finset.mem_singleton.1 hm) hmk
    · intro m hm hmk
      exact absurd (Finset.mem_singleton.1 hm) hmk
    · rintro _ ⟨s, rfl⟩
      exact le_rfl
  have hvlt : sclt.Valid δk (A0 + Ap) := by
    refine ⟨by simp only [hsclt]; omega, Or.inl rfl, hδk, fun _ => rfl, ?_, ?_,
      continuous_const, fun _ _ _ => le_rfl, ⟨A0 + Ap, ?_⟩, by linarith, fun _ => le_rfl, hl0,
      hl1⟩
    · intro m hm hmk
      exact absurd (Finset.mem_singleton.1 hm) hmk
    · intro m hm hmk
      exact absurd (Finset.mem_singleton.1 hm) hmk
    · rintro _ ⟨s, rfl⟩
      exact le_rfl
  obtain ⟨a0rs, cvrs, ha0rs, hcvrs, AFrs, HS4⟩ := HS3 (1 / 2) 2 (by norm_num) (by norm_num) sc'
    (A0 + 1) hv' rfl
  set Cksp : ℝ := 4 / δk ^ (4 * m') with hCksp
  obtain ⟨CXp, hCXp, cvsp, hcvsp, AFsp, HSP1⟩ := restart_sitePairs gp hgp' aH D CX hD hCX
    (Hc 0 + Hp 0) (Hc 60 + Hp 60) (Hc 120 + H120p) (1 / 2) 2 (by norm_num) (by norm_num) sclt δk
    (A0 + Ap) hvlt (by simp only [hsclt]; omega) Cksp
  obtain ⟨AFst, HST1⟩ := uniform_stepCarry gp.q ⟨hq0.le, hq1⟩ aH (4 * m') (m' + 10)
  -- the threshold `L ≤ log(1/c_p)` that closes the rows
  set αm := min αret 1 with hαm
  have hαm0 : 0 < αm := lt_min hα one_pos
  set L : ℝ := max (max (max 1 (Real.log (1 + Hp 0 + Hp 60 + H120p)))
    (Real.log (1 + Ap) / lamA)) (max (max (2 + 128 * CX ^ 2) (Real.log (1 + 4 * CX ^ 2)))
      (max (Real.log (1 + 16 * CXp ^ 2 / αm ^ 2)) (2 + 2 * (4 * (3 * CXp + 2) / αm) ^ 2)))
    with hL
  refine ⟨min (min (min cvR cvE) (min cvrs cvsp)) (Real.exp (-L)), a0rs,
    lt_min (lt_min (lt_min hcvR hcvE) (lt_min hcvrs hcvsp)) (Real.exp_pos _), ha0rs,
    fun cp a0 hcp hcpE ha0 ha0E => ?_⟩
  refine ⟨max (max (max AFR AFE) (max AFrs AFsp)) (max AFst 0), fun AF hAF => ?_⟩
  obtain ⟨N0R, HR7⟩ := HR6 AF ((le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hAF)))
  obtain ⟨N0E, HE2⟩ := HE AF ((le_max_right _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hAF)))
  obtain ⟨N0rs, HS5⟩ := HS4 AF ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hAF)))
  obtain ⟨N0sp, HSP2⟩ := HSP1 AF ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hAF)))
  obtain ⟨N0st, HST2⟩ := HST1 AF ((le_max_left _ _).trans ((le_max_right _ _).trans hAF))
  have hAF0 : 0 ≤ AF := (le_max_right _ _).trans ((le_max_right _ _).trans hAF)
  refine ⟨max (max (max N0R N0E) (max N0rs N0sp)) N0st, ?_⟩
  intro l _ n Ωs _ P _ R Ng T rk cg m p env ic ie Trk A' hOK hRH hcomp hT hpJ hTvol hγl hvol hrk
    hord hsep hcg hrst hCκT hie hic hDj hA' hstart hTrkm hTrk
  refine ⟨legGood_legBad_meas R hOK gp aH Ng _ AF D hRH cg T αret gp.q _ _ m' _ m ρ₀ κm Trk p
    hTrkm, ?_⟩
  -- the leg `p`: its clock, its sizes and its start
  have hret : StrictMono R.ret := hOK.1
  have hk₀ : (R.leg p).k₀ = R.ret p := hOK.2.1 p
  obtain ⟨-, hγeq, -, hgeq, -⟩ := hOK.2.2.1 p
  have hRp := hRH p
  obtain ⟨hgpr, hBase, -, hBM, hsz, hE4, hTn⟩ := hRH p
  obtain ⟨hγ0, hγ1, -, hN0Ng, hVNg, hmesh, -, -, -⟩ := hsz
  rw [← hγeq] at hvol hrk hcg hstart hTrk
  set r := R.leg p with hr
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hpV1 : 1 ≤ pVol l := by
    unfold pVol
    linarith [Real.log_nonneg hV1]
  have hNg1 : 1 ≤ Ng := hV1.trans hVNg
  have ht : ∀ j, r.t j = gridTime (R.leg 0).g (R.ret p + j) := fun j => by
    change gridTime r.g (r.k₀ + j) = _
    rw [hgeq, hk₀]
  set N := R.ret (p + 1) - R.ret p with hNdef
  have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
  have hN1 : 1 ≤ N := by omega
  have hk₀N : r.k₀ + N = R.ret (p + 1) := by rw [hk₀]; omega
  have ht0 : r.t 0 = T p := by rw [ht, hT, Nat.add_zero]
  have htN : r.t N = T (p + 1) := by
    rw [ht, hT]
    congr 1
    omega
  have hstep : ∀ j, r.t (j + 1) - r.t j ≤ 1 := fun j =>
    (Spatial.empiricalStep_step_le_mesh r.g (r.k₀ + j)).trans
      (hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith)))
  have htmono : ∀ a b, a ≤ b → r.t a ≤ r.t b := fun a b h => chain_time_mono r.g (by omega)
  have htnn : ∀ j, 0 ≤ r.t j := fun j => chain_time_nonneg r.g _
  -- a leg that does not reach `n`, or an empty start event, gives nothing
  by_cases hn : R.ret (p + 1) ≤ n
  swap
  · have h0 : gridMeasure P (A' ∩ LegBad R cg T αret gp.q (2 * Hn') (2 * max Ccell 1) m'
        (fun j => 2 * Srs j) m ρ₀ κm Trk p) = 0 :=
      measure_mono_null (fun ω hω => absurd (legGood_legBad_alive R hOK p hpJ ω hω.2.1).1 hn)
        measure_empty
    rw [h0]
    exact bot_le
  rcases Set.eq_empty_or_nonempty A' with hA0 | ⟨ω₀, hω₀⟩
  · rw [hA0, Set.empty_inter, measure_empty]
    exact bot_le
  obtain ⟨-, hlogi, hlogic, -, hEnvω₀, -⟩ := hstart ω₀ hω₀
  have hie0 : 0 ≤ ie := by
    have h := (le_max_right _ _).trans (hEnvω₀ (0, 0)).2
    rw [add_zero] at h
    exact Real.one_le_exp_iff.1 h
  -- the thresholds on `L`
  have hγcp : r.γ ≤ cp := (le_mul_of_one_le_left hγ0.le hpV1).trans hvol
  have hcpL : cp ≤ Real.exp (-L) := hcpE.trans (min_le_right _ _)
  have hLγ : L ≤ Real.log (1 / r.γ) := by
    rw [one_div, Real.log_inv]
    have h := Real.log_le_log hγ0 (hγcp.trans hcpL)
    rw [Real.log_exp] at h
    linarith
  have hL1 : 1 ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hLH : Real.log (1 + Hp 0 + Hp 60 + H120p) ≤ L :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hLA : Real.log (1 + Ap) / lamA ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hLX1 : 2 + 128 * CX ^ 2 ≤ L :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hLX2 : Real.log (1 + 4 * CX ^ 2) ≤ L :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hLP1 : Real.log (1 + 16 * CXp ^ 2 / αm ^ 2) ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hLP2 : 2 + 2 * (4 * (3 * CXp + 2) / αm) ^ 2 ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  -- the rows of the times
  have hTpL : L ≤ T p := hLγ.trans hlogi
  have hTp0 : 0 ≤ T p := by linarith
  have hT0 : 0 ≤ T (p + 1) := htN ▸ htnn N
  have hη400 : ηsrc < 1 / 400 := (le_mul_of_one_le_left hη.le (by linarith only [hCκ])).trans_lt hηC
  set sr := (3 + 100 * Cinit) * T p with hsr
  have hsr0 : 0 ≤ sr := by positivity
  have hsrT : 3 * T p ≤ sr := by nlinarith only [hTp0, hC]
  have hsrie : ie ≤ sr := by nlinarith only [hTp0, hie]
  have hT400 : 400 * (sr + 1) ≤ T (p + 1) := by nlinarith only [hrst, hη400, hT0]
  have htNm : T (p + 1) - 1 ≤ r.t (N - 1) := by
    have h := hstep (N - 1)
    rw [Nat.sub_add_cancel hN1, htN] at h
    linarith
  obtain ⟨j', hj'1, hj'2, hj'N⟩ : ∃ j', sr ≤ r.t j' ∧ r.t j' ≤ sr + 1 ∧ j' ≤ N - 1 := by
    have hex : ∃ j, sr ≤ r.t j := ⟨N - 1, by linarith⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_, Nat.find_min' hex (by linarith)⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, ht0]
      linarith
    · have hlt := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      push Not at hlt
      have h := hstep (Nat.find hex - 1)
      rw [Nat.sub_add_cancel hpos] at h
      linarith
  have hplat : ∀ j, j' ≤ j → sr ≤ r.t j := fun j hj => hj'1.trans (htmono _ _ hj)
  have hplat' : ∀ s, sr ≤ s → Real.log (1 + Hp 0 + Hp 60 + H120p) ≤ (s - T p) / 100 ∧
      Cinit * T p ≤ (s - T p) / 100 ∧ Real.log (1 + Ap) ≤ lamA * (s - T p) ∧ T p ≤ s := by
    intro s hs
    have h1 : Cinit * T p ≤ (s - T p) / 100 := by nlinarith only [hs, hTp0, hC]
    have h2 : T p ≤ (s - T p) / 100 := by nlinarith only [hs, hTp0, hC]
    have h3 : Real.log (1 + Ap) ≤ lamA * L := by
      have := (div_le_iff₀ hlA).1 hLA
      linarith
    refine ⟨by linarith only [h2, hTpL, hLH], h1, h3.trans ?_, by linarith only [h2, hTp0]⟩
    exact mul_le_mul_of_nonneg_left (by linarith only [h2, hTpL, hTp0]) hlA.le
  -- the schedule of the leg and its ceilings
  set sch := legSched m' δk δn Cinit (T p) A0 Ap lamA lamOp with hsch
  set Hp' := Function.update Hp 120 H120p with hHp'
  have hHp'b : ∀ jj ∈ ({0, 60, 120} : Finset ℕ), 0 ≤ Hp' jj ∧ Hp' jj ≤ Hp 0 + Hp 60 + H120p := by
    intro jj hjj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hjj
    rcases hjj with rfl | rfl | rfl
    · rw [hHp', Function.update_of_ne (by norm_num)]
      exact ⟨hHp0, by linarith⟩
    · rw [hHp', Function.update_of_ne (by norm_num)]
      exact ⟨hHp60, by linarith⟩
    · rw [hHp', Function.update_self]
      exact ⟨hH120, by linarith⟩
  have hceil : ∀ jj ∈ ({0, 60, 120} : Finset ℕ), ∀ s, sr ≤ s →
      ceilH (Hc jj) (Hp' jj) (T p) s ≤ Hc jj + 1 := fun jj hjj s hs =>
    legGood_ceil_plateau (hHp'b jj hjj).1 (hHp'b jj hjj).2
      (by rw [show 1 + (Hp 0 + Hp 60 + H120p) = 1 + Hp 0 + Hp 60 + H120p by ring]
          exact (hplat' s hs).1)
  have hschA := fun s => legGood_sched_A m' δk δn Cinit (T p) A0 Ap lamA lamOp s hA0 hAp0 hlA.le
  -- the grids of the nodes
  have hell1 : ∀ j, 1 ≤ Spatial.ellAt (1 / r.γ) (r.t j) := fun j => by
    unfold Spatial.ellAt
    exact one_le_mul_of_one_le_of_one_le (by rw [le_div_iff₀ hγ0]; linarith only [hγ1])
      (Real.one_le_exp (by linarith only [htnn j]))
  choose Gs hGs using fun j => highImprove_grid l (Spatial.ellAt (1 / r.γ) (r.t j)) (hell1 j)
  have hGell : ∀ ω j, (Gs j).Comparable (1 / 2) 2 (ellOf (r.dat ω j)) := fun ω j => by
    have e : ellOf (r.dat ω j) = Spatial.ellAt (1 / r.γ) (r.t j) :=
      Spatial.empiricalLineRun_ellOf (r.H0 ω) r.E hγ0 _
    rw [e]
    exact (hGs j).1
  -- the exponents of the envelopes and the start levels
  set i₀ := min ie ic with hi₀
  set icS := min ic (ie + Real.log 2 + r.t 0 + Real.log (1 / r.γ) + Real.log 2) with hicS
  have hi₀S : i₀ ≤ icS := le_min (min_le_right _ _) ((min_le_left _ _).trans
    (by linarith only [hlog20, htnn 0, hLγ, hL1]))
  obtain ⟨envF, henvF⟩ : ∃ f : ℕ → ℝ, f = fun j => max env (2 * Real.exp
      (i₀ + CX * (Real.sqrt (1 + (r.t j - r.t 0)) + (r.t j - r.t 0) * Real.sqrt r.γ) +
        CX * (1 + Real.log (2 + (r.t j - r.t 0))))) := ⟨_, rfl⟩
  have hc0 : ∀ j, 0 ≤ CX * (1 + Real.log (2 + (r.t j - r.t 0))) := fun j =>
    mul_nonneg hCX.le (by linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 + (r.t j - r.t 0) by
      linarith only [htmono 0 j (Nat.zero_le j)])])
  -- the four stops of the leg
  have hmTrk : ∀ j, MeasurableSet[gridPast (r.k₀ + j)] {ω | Trk j ω} := fun j => by
    rw [hk₀]
    exact hTrkm j
  have hmAG := legGood_aliveGuard_meas r gp aH Ng _ AF D hRp
  have hmEV0 := fun j => legGood_envLe_meas r gp aH Ng _ AF D hRp j
    (i₀ + CX * (Real.sqrt (1 + (r.t j - r.t 0)) + (r.t j - r.t 0) * Real.sqrt r.γ))
    (CX * (1 + Real.log (2 + (r.t j - r.t 0))))
  have hmNT := fun j => legGood_nt_meas r gp aH Ng _ AF D hRp j sch (Gs j) {0, 60, 120}
    (fun jj => ceilH (Hc jj) (Hp' jj) (T p) (r.t j))
  have hmEV1 := fun j => legGood_ev1_meas r gp aH Ng _ AF D hRp j j'
    (2 * r.t j' + CX * (Real.sqrt (1 + (r.t j - r.t j')) + (r.t j - r.t j') * Real.sqrt r.γ))
    (CX * (1 + Real.log (2 + (r.t j - r.t j'))))
  have hNn : r.k₀ + N ≤ n := hk₀N ▸ hn
  obtain ⟨τa, hτaS, hτaA, hτaQ, hτaN⟩ := legGood_stop r (fun j ω => (r.st ω j).1 = true ∧
    (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) N hmAG hNn fun j ω h => h
  obtain ⟨τ1, hτ1S, hτ1A, hτ1Q, hτ1N⟩ := legGood_stop r (fun j ω => ((r.st ω j).1 = true ∧
    (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧ Trk j ω ∧ EnvLe (r.dat ω j)
      (i₀ + CX * (Real.sqrt (1 + (r.t j - r.t 0)) + (r.t j - r.t 0) * Real.sqrt r.γ))
      (CX * (1 + Real.log (2 + (r.t j - r.t 0))))) N
    (fun j => (hmAG j).inter ((hmTrk j).inter (hmEV0 j))) hNn fun j ω h => h.1
  obtain ⟨τ2, hτ2S, hτ2A, hτ2Q, hτ2N⟩ := legGood_stop r (fun j ω => ((r.st ω j).1 = true ∧
    (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧ Trk j ω ∧ EnvLe (r.dat ω j)
      (i₀ + CX * (Real.sqrt (1 + (r.t j - r.t 0)) + (r.t j - r.t 0) * Real.sqrt r.γ))
      (CX * (1 + Real.log (2 + (r.t j - r.t 0)))) ∧
    ((∀ jj ∈ ({0, 60, 120} : Finset ℕ), (r.dat ω j).J jj ≤ ceilH (Hc jj) (Hp' jj) (T p) (r.t j)) ∧
      MatrixBounds sch (r.dat ω j) (r.t j) (Gs j))) N
    (fun j => (hmAG j).inter ((hmTrk j).inter ((hmEV0 j).inter (hmNT j)))) hNn fun j ω h => h.1
  obtain ⟨τ4, hτ4S, hτ4A, hτ4Q, hτ4N⟩ := legGood_stop r (fun j ω => ((r.st ω j).1 = true ∧
    (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧ Trk j ω ∧ EnvLe (r.dat ω j)
      (i₀ + CX * (Real.sqrt (1 + (r.t j - r.t 0)) + (r.t j - r.t 0) * Real.sqrt r.γ))
      (CX * (1 + Real.log (2 + (r.t j - r.t 0)))) ∧
    ((∀ jj ∈ ({0, 60, 120} : Finset ℕ), (r.dat ω j).J jj ≤ ceilH (Hc jj) (Hp' jj) (T p) (r.t j)) ∧
      MatrixBounds sch (r.dat ω j) (r.t j) (Gs j)) ∧
    (j' ≤ j → EnvLe (r.dat ω j)
      (2 * r.t j' + CX * (Real.sqrt (1 + (r.t j - r.t j')) + (r.t j - r.t j') * Real.sqrt r.γ))
      (CX * (1 + Real.log (2 + (r.t j - r.t j')))))) N
    (fun j => (hmAG j).inter ((hmTrk j).inter ((hmEV0 j).inter ((hmNT j).inter (hmEV1 j)))))
    hNn fun j ω h => h.1
  -- the bounds of the suppliers on events of the past
  have hA'k : MeasurableSet[gridPast r.k₀] A' := by
    rw [hk₀]
    exact hA'
  have hA'j : ∀ j, MeasurableSet[gridPast (r.k₀ + j)] A' := fun j =>
    gridPast_mono (Nat.le_add_right _ _) _ hA'k
  have hvolX : ∀ cv, cp ≤ cv → pVol l ≤ cv / r.γ := fun cv h => by
    rw [le_div_iff₀ hγ0]
    exact hvol.trans h
  have hcpR : cp ≤ cvR :=
    hcpE.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hcpE' : cp ≤ cvE :=
    hcpE.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hcprs : cp ≤ cvrs :=
    hcpE.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcpsp : cp ≤ cvsp :=
    hcpE.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hN0R : RunHyps r gp aH Ng N0R AF D := legGood_runHyps_mono hRp
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hN0E : RunHyps r gp aH Ng N0E AF D := legGood_runHyps_mono hRp
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hN0rs : RunHyps r gp aH Ng N0rs AF D := legGood_runHyps_mono hRp
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hN0sp : RunHyps r gp aH Ng N0sp AF D := legGood_runHyps_mono hRp
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  -- (10.26) from the start of the leg
  have hE0pre : ∀ ω ∈ A' ∩ {ω | 0 < τa ω}, 0 < τa ω ∧
      ∀ x, max ‖(r.dat ω 0).ν x‖ (1 / (r.dat ω 0).y x) ≤ Real.exp i₀ := by
    intro ω hω
    refine ⟨hω.2, fun x => ?_⟩
    obtain ⟨-, -, -, hcap, -, hmx⟩ := hstart ω hω.1
    have hy := (legGood_guard_pos r hBase hγ0 ω 0 (hτaQ ω 0 hω.2).2).1 x
    rw [Real.exp_monotone.map_min]
    refine le_min (hmx x) ((max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (norm_nonneg _))).trans ?_)
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (hcap x x x))
  have hCE0 := HE2 l n Ωs P r Ng τa 0 i₀ (A' ∩ {ω | 0 < τa ω}) hN0E (hvolX cvE hcpE') hτaS hτaA
    (hA'k.inter (legGood_lt_meas r hτaS 0)) hE0pre
  -- the leg recovery
  have hR1node : ∀ ω ∈ A', NodeTests sch (r.dat ω 0) (T p) (T p) (Gs 0) C₀ {0, 60, 120} Hc Hp'
        (envF 0) ∧
      (∀ j ∈ ({0, 60, 120} : Finset ℕ), (r.dat ω 0).J j ≤ ceilH (Hc j) (Hp' j) (T p) (T p) / 4) ∧
      (∀ mm ∈ ({m', 4 * m'} : Finset ℕ),
        sch.dw mm (T p) ^ (4 * mm) * (r.dat ω 0).J (2 * mm) ≤ 1 / 10 ^ 12) ∧
      InitCells sch (r.dat ω 0) (T p) (Gs 0) Cin := by
    intro ω hω
    obtain ⟨hNT, h2, h3, h4⟩ := (hstart ω hω).1 (Gs 0) (ht0 ▸ (hGs 0).1) (hGs 0).2
    refine ⟨⟨hNT.1, hNT.2.1, hNT.2.2.1, fun a => (hNT.2.2.2 a).trans ?_⟩, h2, h3, h4⟩
    rw [henvF]
    exact le_max_left _ _
  have hR1path : ∀ ω ∈ A', ∀ j < τ1 ω, LegComp (r.dat ω j) (Spatial.ellAt (1 / r.γ) (r.t j))
      (Gs j) κm κp mlo mhi b B Cε Rst W ∧
        ∀ a, ‖(r.dat ω j).ν a‖ + 1 / (r.dat ω j).y a ≤ envF j := by
    intro ω _ j hj
    obtain ⟨-, htr, hev⟩ := hτ1Q ω j hj
    refine ⟨hTrk ω j htr (Gs j) (hGs j).1, fun a => ?_⟩
    rw [henvF]
    exact (legGood_envLe_field hev (hc0 j) a).trans (le_max_right _ _)
  have hCR1 := HR7 l n Ωs P r Ng (T p) τ1 Gs envF A' hN0R (hvolX cvR hcpR) hτ1S hτ1A ht0 hlogi hGs
    hDj hA'k hR1node hR1path
  -- the site pairs from the start of the leg
  have hSPpre : ∀ ω ∈ A' ∩ {ω | 0 < τ2 ω}, 0 < τ2 ω ∧ LogCapLe (r.dat ω 0) icS := by
    intro ω hω
    refine ⟨hω.2, ?_⟩
    obtain ⟨-, -, -, hcap, -, hmx⟩ := hstart ω hω.1
    have hy := (legGood_guard_pos r hBase hγ0 ω 0 (hτ2Q ω 0 hω.2).1.2).1
    refine legGood_logCap_min hcap (legGood_start (r.H0 ω) r.E r.γ (r.t 0) (ie + Real.log 2)
      (r.st ω 0).2 (hBase.2 ω) hγ0 (by linarith only [hie0, hlog20])
      (by linarith only [htnn 0, hLγ, hL1]) hy fun a => ?_)
    have h := hmx a
    rw [Real.exp_add, Real.exp_log (by norm_num)]
    have h1 : ‖(r.dat ω 0).ν a‖ ≤ Real.exp ie := (le_max_left _ _).trans h
    have h2 : 1 / (r.dat ω 0).y a ≤ Real.exp ie := (le_max_right _ _).trans h
    change ‖(r.dat ω 0).ν a‖ + 1 / (r.dat ω 0).y a ≤ Real.exp ie * 2
    linarith
  have hSPpath : ∀ ω j, 0 ≤ j → j < τ2 ω → (Gs j).Comparable (1 / 2) 2 (ellOf (r.dat ω j)) ∧
      (r.dat ω j).J 0 ≤ Hc 0 + Hp 0 ∧ (r.dat ω j).J 60 ≤ Hc 60 + Hp 60 ∧
      (r.dat ω j).J 120 ≤ Hc 120 + H120p ∧ (r.dat ω j).J (2 * sclt.k) ≤ Cksp ∧
      MatrixBounds sclt (r.dat ω j) (r.t j) (Gs j) ∧
      EnvLe (r.dat ω j) (icS + CX * (Real.sqrt (1 + (r.t j - r.t 0)) +
        (r.t j - r.t 0) * Real.sqrt r.γ)) (CX * (1 + Real.log (2 + (r.t j - r.t 0)))) := by
    intro ω j _ hj
    obtain ⟨hAG, -, hev, hJ, hMB⟩ := hτ2Q ω j hj
    have hc := (legGood_guard_pos r hBase hγ0 ω j hAG.2).2.1
    have hij : T p ≤ r.t j := ht0 ▸ htmono 0 j (Nat.zero_le j)
    have hJc : ∀ jj ∈ ({0, 60, 120} : Finset ℕ), (r.dat ω j).J jj ≤ Hc jj + Hp' jj :=
      fun jj hjj => (hJ jj hjj).trans (legGood_ceil_le (hHp'b jj hjj).1 hij)
    have hdk : sch.dw m' (r.t j) = δk := by
      change (if m' = m' then δk else dWeight δn Cinit (T p) (r.t j)) = δk
      simp
    refine ⟨hGell ω j, ?_, ?_, ?_, ?_, ?_,
      legGood_envLe_mono hev (by linarith only [hi₀S]) (by linarith only [hi₀S])⟩
    · have h := hJc 0 (by simp)
      rwa [hHp', Function.update_of_ne (by norm_num)] at h
    · have h := hJc 60 (by simp)
      rwa [hHp', Function.update_of_ne (by norm_num)] at h
    · have h := hJc 120 (by simp)
      rwa [hHp', Function.update_self] at h
    · have h := hMB.1 m' (by simp [hsch, legSched])
      rw [hdk] at h
      change (r.dat ω j).J (2 * m') ≤ 4 / δk ^ (4 * m')
      rw [le_div_iff₀ (by positivity)]
      linarith only [h, mul_comm (δk ^ (4 * m')) ((r.dat ω j).J (2 * m'))]
    · exact legGood_mb_mono sch sclt _ hc (r.t j) (r.t j) (Gs j)
        (show ({m'} : Finset ℕ) ⊆ {m', 4 * m'} from Finset.singleton_subset_iff.2 (by simp))
        (fun mm hmm => by rw [Finset.mem_singleton.1 hmm, hdk]) hl0.le le_rfl
        (hschA (r.t j)).1 (hschA (r.t j)).2 hMB
  have hCSP := HSP2 l n Ωs P r Ng τ2 0 icS Gs (A' ∩ {ω | 0 < τ2 ω}) hN0sp (hvolX cvsp hcpsp)
    hτ2S hτ2A (le_min hlogic (by linarith only [hie0, hlog20, htnn 0]))
    (hA'k.inter (legGood_lt_meas r hτ2S 0)) hSPpre hSPpath
  -- (10.26) from the plateau start `j′`
  have hE1pre : ∀ ω ∈ A' ∩ {ω | j' < τ2 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0},
      j' < τ2 ω ∧ ∀ x, max ‖(r.dat ω j').ν x‖ (1 / (r.dat ω j').y x) ≤ Real.exp (2 * r.t j') := by
    intro ω hω
    refine ⟨hω.1.2, fun x => max_le ?_ ((le_max_right _ _).trans (hω.2 x).1)⟩
    have h := (hω.2 x).2
    rw [add_zero] at h
    exact (le_max_left _ _).trans h
  have hCE1 := HE2 l n Ωs P r Ng τ2 j' (2 * r.t j')
    (A' ∩ {ω | j' < τ2 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0}) hN0E (hvolX cvE hcpE') hτ2S
    hτ2A (((hA'j j').inter (legGood_lt_meas r hτ2S j')).inter
      (legGood_envLe_meas r gp aH Ng _ AF D hRp j' _ _)) hE1pre
  -- the sources on the plateau, for the selections and the singletons
  have hsel := uniform_compSel (gridPast (R.ret p)) (R.nc p) (fun c ω => R.comp p c ω)
    (R.supp p) (rk p) ((1 / (R.leg 0).γ) ^ cK) (T (p + 1)) hcomp hord hsep
  have hrank : ∀ M : Matrix (Site l) (Site l) ℂ, M.rank ≤ rk p →
      (M.rank : ℝ) + 1 ≤ a0rs / r.γ := fun M hM => by
    rw [le_div_iff₀ hγ0]
    have h : (M.rank : ℝ) ≤ rk p := by exact_mod_cast hM
    nlinarith only [h, hrk, ha0E, hγ0]
  have hSpath : ∀ ω j, j' ≤ j → j < τ4 ω → (Gs j).Comparable (1 / 2) 2 (ellOf (r.dat ω j)) ∧
      (r.dat ω j).J 0 ≤ Hc 0 + 1 ∧ (r.dat ω j).J 60 ≤ Hc 60 + 1 ∧
      (r.dat ω j).J 120 ≤ Hc 120 + 1 ∧ (r.dat ω j).J (2 * (4 * m')) ≤ Ckrs ∧
      MatrixBounds sc' (r.dat ω j) (r.t j) (Gs j) ∧
      EnvLe (r.dat ω j) (2 * r.t j' + CX * (Real.sqrt (1 + (r.t j - r.t j')) +
        (r.t j - r.t j') * Real.sqrt r.γ)) (CX * (1 + Real.log (2 + (r.t j - r.t j')))) := by
    intro ω j hj'j hj
    obtain ⟨hAG, -, -, ⟨hJ, hMB⟩, hev1⟩ := hτ4Q ω j hj
    have hc := (legGood_guard_pos r hBase hγ0 ω j hAG.2).2.1
    have hs := hplat j hj'j
    obtain ⟨-, hCi, hAi, hij⟩ := hplat' (r.t j) hs
    have hd4 : sch.dw (4 * m') (r.t j) = δn := by
      change (if 4 * m' = m' then δk else dWeight δn Cinit (T p) (r.t j)) = δn
      simp only [show ¬(4 * m' = m') by omega, ↓reduceIte]
      exact legGood_dWeight_plat hδn1 hCi
    have hAp := legGood_sched_A_plat m' δk δn Cinit (T p) A0 Ap lamA lamOp (r.t j) hAp0 hij hAi
    refine ⟨hGell ω j, (hJ 0 (by simp)).trans (hceil 0 (by simp) _ hs),
      (hJ 60 (by simp)).trans (hceil 60 (by simp) _ hs),
      (hJ 120 (by simp)).trans (hceil 120 (by simp) _ hs), ?_, ?_, hev1 hj'j⟩
    · have h := hMB.1 (4 * m') (by simp [hsch, legSched])
      rw [hd4] at h
      rw [hCkrs, le_div_iff₀ (by positivity), show 16 * m' = 4 * (4 * m') by ring]
      linarith only [h, mul_comm (δn ^ (4 * (4 * m'))) ((r.dat ω j).J (2 * (4 * m')))]
    · exact legGood_mb_mono sch sc' _ hc (r.t j) (r.t j) (Gs j)
        (show ({4 * m'} : Finset ℕ) ⊆ {m', 4 * m'} from Finset.singleton_subset_iff.2 (by simp))
        (fun mm hmm => by rw [Finset.mem_singleton.1 hmm, hd4]) hl0.le le_rfl
        (hschA (r.t j)).1 hAp hMB
  have hmAsrc : MeasurableSet[gridPast (r.k₀ + j')]
      (A' ∩ {ω | j' < τ4 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0}) :=
    ((hA'j j').inter (legGood_lt_meas r hτ4S j')).inter
      (legGood_envLe_meas r gp aH Ng _ AF D hRp j' _ _)
  have hSpre : ∀ ω ∈ A' ∩ {ω | j' < τ4 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0},
      j' < τ4 ω ∧ EnvLe (r.dat ω j') (2 * r.t j') 0 := fun ω hω => ⟨hω.1.2, hω.2⟩
  have h203 : 203 * T p ≤ r.t j' := by nlinarith only [hj'1, hTp0, hC, hsr]
  have hselm : ∀ y, Measurable[gridPast (r.k₀ + j')]
      (compSel (R.nc p) (fun c ω => R.comp p c ω) y) := fun y =>
    (hsel.1 y).mono (gridPast_mono (by rw [hk₀]; exact Nat.le_add_right _ _)) le_rfl
  have hCS := fun y x => HS5 l n Ωs P r Ng τ4 j' (T p) (1 / 100) Gs
    (compSel (R.nc p) (fun c ω => R.comp p c ω) y) x
    (A' ∩ {ω | j' < τ4 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0}) hN0rs (hvolX cvrs hcprs)
    hτ4S hτ4A (by norm_num) le_rfl h203 hlogi (hselm y)
    (fun ω => hrank _ (hsel.2.2.2.1 y ω)) hmAsrc hSpre hSpath
  have hCS0 := fun x => HS5 l n Ωs P r Ng τ4 j' (T p) (1 / 100) Gs
    (fun _ => (0 : Matrix (Site l) (Site l) ℂ)) x
    (A' ∩ {ω | j' < τ4 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0}) hN0rs (hvolX cvrs hcprs)
    hτ4S hτ4A (by norm_num) le_rfl h203 hlogi measurable_const
    (fun ω => hrank 0 (by simp)) hmAsrc hSpre hSpath
  -- the deterministic rows at the plateau start and at the incoming trace
  have hd4 : ∀ s, sr ≤ s → sch.dw (4 * m') s = δn := fun s hs => by
    change (if 4 * m' = m' then δk else dWeight δn Cinit (T p) s) = δn
    simp only [show ¬(4 * m' = m') by omega, ↓reduceIte]
    exact legGood_dWeight_plat hδn1 (hplat' s hs).2.1
  have hAplat : ∀ s, sr ≤ s → sch.A s ≤ A0 + 1 := fun s hs =>
    legGood_sched_A_plat m' δk δn Cinit (T p) A0 Ap lamA lamOp s hAp0 (hplat' s hs).2.2.2
      (hplat' s hs).2.2.1
  have hγX : 2 * CX * Real.sqrt r.γ ≤ 1 := legGood_sqrt_gamma hγ0
    (by rw [show (2 * CX) ^ 2 = 4 * CX ^ 2 by ring]; linarith only [hLX2, hLγ])
  have hrowE := legGood_row_env (t := r.t j') (Δ := r.t j' - r.t 0) (i₀ := i₀) hCX hγX
    (by linarith only [hj'1, hsrT, hTpL, hL1]) (by linarith only [hj'1, hsrT, hTpL, hLX1, hTp0])
    (by linarith only [htmono 0 j' (Nat.zero_le _)]) (by linarith only [htnn 0])
    (by linarith only [min_le_left ie ic, hsrie, hj'1])
  have hR3a : i₀ + CX * (Real.sqrt (1 + (r.t j' - r.t 0)) + (r.t j' - r.t 0) * Real.sqrt r.γ) ≤
      2 * r.t j' := by linarith only [hrowE, hc0 j']
  have hR3b : i₀ + CX * (Real.sqrt (1 + (r.t j' - r.t 0)) + (r.t j' - r.t 0) * Real.sqrt r.γ) +
      CX * (1 + Real.log (2 + (r.t j' - r.t 0))) ≤ 2 * r.t j' + 0 := by linarith only [hrowE]
  have hαm1 : αm ≤ αret := min_le_left _ _
  have hαm2 : αm ≤ 1 := min_le_right _ _
  have hγP : 4 * CXp * Real.sqrt r.γ ≤ αm := by
    have h := legGood_sqrt_gamma (K := 4 * CXp / αm) hγ0
      (by rw [show (4 * CXp / αm) ^ 2 = 16 * CXp ^ 2 / αm ^ 2 by ring]; linarith only [hLP1, hLγ])
    rwa [div_mul_eq_mul_div, div_le_one hαm0] at h
  have hTL : L ≤ T (p + 1) := by linarith only [hT400, hsr0, hsrT, hTpL]
  have hTN1 : r.t (N - 1) ≤ T (p + 1) := htN ▸ htmono _ _ (Nat.sub_le N 1)
  have hrowC := legGood_row_cap (T := T (p + 1)) (Δ := r.t (N - 1) - r.t 0) hCXp hαm0 hγP
    (by linarith only [hTL, hLP2, sq_nonneg (4 * (3 * CXp + 2) / αm)])
    (by linarith only [hTL, hLP2]) (by linarith only [htmono 0 (N - 1) (Nat.zero_le _)])
    (by linarith only [hTN1, htnn 0])
  set tcap := 35 * (1 + icS) + CXp * (Real.sqrt (1 + (r.t (N - 1) - r.t 0)) +
    (r.t (N - 1) - r.t 0) * Real.sqrt r.γ + Real.log (2 + (r.t (N - 1) - r.t 0))) with htcap
  have hαT : αm * T (p + 1) / 2 ≤ αret * T (p + 1) / 2 := by nlinarith only [hαm1, hT0]
  have hαT1 : αm * T (p + 1) / 2 ≤ T (p + 1) / 2 := by nlinarith only [hαm2, hT0]
  have hicS2 : icS ≤ sr + 2 := (min_le_right _ _).trans
    (by linarith only [hie, ht0, hLγ, hlogi, hlog2, hsr, hTp0])
  have hcapRow : tcap + 2 * Real.log 2 ≤ αret * T (p + 1) := by
    have hm : icS ≤ ic := min_le_left _ _
    have h35 : 35 * (1 + icS) ≤ 35 * (1 + ic) := by linarith only [hm]
    linarith only [hrowC, hαT, h35, hic]
  have hcapV : tcap ≤ pVol l := by
    linarith only [hrowC, hαT1, hicS2, hT400, hTvol, hlog20, hsr0, htcap]
  have hregRow := legGood_row_reg hCκ hη hηC hsr0 hj'2 hrst hCκT htNm hγ1
  have hTV : Real.exp (-pVol l) ≤ Real.exp (-(T (p + 1) / 200)) :=
    Real.exp_le_exp.2 (by linarith only [hTvol, hT0])
  have hN1lt : N - 1 < N := by omega
  have hplatN := hplat (N - 1) hj'N
  -- the grid of the return at the scale of the last node of the leg
  have hGcg : ∀ ω, (cg (p + 1)).Comparable κm (2 * κp) (ellOf (r.dat ω (N - 1))) := fun ω => by
    have e : ellOf (r.dat ω (N - 1)) = Spatial.ellAt (1 / r.γ) (r.t (N - 1)) :=
      Spatial.empiricalLineRun_ellOf (r.H0 ω) r.E hγ0 _
    have hg : 0 ≤ 1 / r.γ := by positivity
    have h1 : Spatial.ellAt (1 / r.γ) (r.t (N - 1)) ≤ Spatial.ellAt (1 / r.γ) (T (p + 1)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hTN1])) hg
    have h2 : Spatial.ellAt (1 / r.γ) (T (p + 1)) ≤ 2 * Spatial.ellAt (1 / r.γ) (r.t (N - 1)) := by
      unfold Spatial.ellAt
      have h3 : Real.exp (T (p + 1) / 2) ≤ 2 * Real.exp (r.t (N - 1) / 2) := by
        have e2 : Real.exp (T (p + 1) / 2) =
            Real.exp ((T (p + 1) - r.t (N - 1)) / 2) * Real.exp (r.t (N - 1) / 2) := by
          rw [← Real.exp_add]
          ring_nf
        rw [e2]
        exact mul_le_mul_of_nonneg_right (legGood_exp_half (by linarith only [htNm]))
          (Real.exp_pos _).le
      nlinarith only [h3, hg]
    rw [e]
    exact ⟨legGood_arc_rescale hκm0.le (by linarith only [hκp4]) hcg.1 h1 h2,
      legGood_arc_rescale hκm0.le (by linarith only [hκp4]) hcg.2 h1 h2⟩
  -- the union bound
  have hcf : ∀ {A bad : Set (GridSpace (Site l) n Ωs)}, A ⊆ A' →
      CondFail l (gridMeasure P) A bad D →
        gridMeasure P (A ∩ bad) ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) * gridMeasure P A' :=
    fun hA h => h.trans (by gcongr)
  have hsubS : A' ∩ {ω | j' < τ4 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0} ⊆ A' :=
    Set.inter_subset_left.trans Set.inter_subset_left
  refine (legGood_sum_bound (gridMeasure P) A' _ _ _ _ _ _ _ _ (hcf Set.inter_subset_left hCE0)
    (hcf subset_rfl hCR1) (hcf Set.inter_subset_left hCSP)
    (hcf (Set.inter_subset_left.trans Set.inter_subset_left) hCE1)
    (fun yx => hcf hsubS (hCS yx.1 yx.2)) (fun x => hcf hsubS (hCS0 x)) ?_).trans (le_of_eq ?_)
  swap
  · have hcard : (Fintype.card (Site l) : ENNReal) = ENNReal.ofReal ((l : ℝ) ^ 2) := by
      rw [show ((l : ℝ)) ^ 2 = ((l * l : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast,
        Fintype.card_prod, ZMod.card]
    rw [hcard, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), show (4 : ENNReal) = ENNReal.ofReal 4 by simp,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  -- off the `V² + V + 4` events the common event holds at the incoming trace
  intro ω hω
  obtain ⟨hωA, hreach, htrk, hglob, hnot⟩ := hω
  by_contra hcon
  have hn0 : ∀ {S S' : Set (GridSpace (Site l) n Ωs)}, ω ∉ S ∪ S' → ω ∉ S ∧ ω ∉ S' :=
    fun h => ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
  obtain ⟨hc', hcx⟩ := hn0 hcon
  obtain ⟨hc', hcy⟩ := hn0 hc'
  obtain ⟨hc', hc3⟩ := hn0 hc'
  obtain ⟨hc', hc2⟩ := hn0 hc'
  obtain ⟨hc0', hc1⟩ := hn0 hc'
  obtain ⟨-, hal⟩ := legGood_legBad_alive R hOK p hpJ ω hreach
  have hτa : τa ω = N := hτaN ω hal
  have hEV0 : ∀ j < N, EnvLe (r.dat ω j)
      (i₀ + CX * (Real.sqrt (1 + (r.t j - r.t 0)) + (r.t j - r.t 0) * Real.sqrt r.γ))
      (CX * (1 + Real.log (2 + (r.t j - r.t 0)))) := by
    intro j hj
    by_contra hb
    exact hc0' ⟨⟨hωA, show 0 < τa ω by omega⟩, j, Nat.zero_le j, by omega, hb⟩
  have hτ1 : τ1 ω = N := hτ1N ω fun j hj => ⟨hal j hj, htrk j hj, hEV0 j hj⟩
  have hNTs : ∀ j < N, NodeTests sch (r.dat ω j) (r.t j) (T p) (Gs j) C₀ {0, 60, 120} Hc Hp'
      (envF j) := by
    intro j hj
    by_contra hb
    exact hc1 ⟨hωA, j, by omega, hb⟩
  have hτ2 : τ2 ω = N := hτ2N ω fun j hj =>
    ⟨hal j hj, htrk j hj, hEV0 j hj, (hNTs j hj).1, (hNTs j hj).2.1⟩
  have hcapN : LogCapLe (r.dat ω (N - 1)) tcap := by
    by_contra hb
    exact hc2 ⟨⟨hωA, show 0 < τ2 ω by omega⟩, N - 1, Nat.zero_le _, by omega, hb⟩
  have hR3 : EnvLe (r.dat ω j') (2 * r.t j') 0 :=
    legGood_envLe_mono (hEV0 j' (by omega)) hR3a hR3b
  have hEV1 : ∀ j, j' ≤ j → j < N → EnvLe (r.dat ω j)
      (2 * r.t j' + CX * (Real.sqrt (1 + (r.t j - r.t j')) + (r.t j - r.t j') * Real.sqrt r.γ))
      (CX * (1 + Real.log (2 + (r.t j - r.t j')))) := by
    intro j hj'j hj
    by_contra hb
    exact hc3 ⟨⟨⟨hωA, show j' < τ2 ω by omega⟩, hR3⟩, j, hj'j, by omega, hb⟩
  have hτ4 : τ4 ω = N := hτ4N ω fun j hj => ⟨hal j hj, htrk j hj, hEV0 j hj,
    ⟨(hNTs j hj).1, (hNTs j hj).2.1⟩, fun h => hEV1 j h hj⟩
  have hAsrc : ω ∈ A' ∩ {ω | j' < τ4 ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0} :=
    ⟨⟨hωA, show j' < τ4 ω by omega⟩, hR3⟩
  have hSB : ∀ y x, SourceBoundOn (r.dat ω (N - 1))
      (srcSpace (compSel (R.nc p) (fun c ω => R.comp p c ω) y ω) x)
      (kappaRegL Cκ (r.t j') (1 / 100) (r.t (N - 1)) * r.γ) (m' + 10) Srs := by
    intro y x
    by_contra hb
    exact hcy (Set.mem_iUnion.2 ⟨(y, x), hAsrc, N - 1, hj'N, by omega, hb⟩)
  have hSB0 : ∀ x, SourceBoundOn (r.dat ω (N - 1)) (srcSpace 0 x)
      (kappaRegL Cκ (r.t j') (1 / 100) (r.t (N - 1)) * r.γ) (m' + 10) Srs := by
    intro x
    by_contra hb
    exact hcx (Set.mem_iUnion.2 ⟨x, hAsrc, N - 1, hj'N, by omega, hb⟩)
  -- the step from the last node of the leg to the incoming trace
  have hgN : (r.st ω (N - 1)).2 ∈ r.guard ω (r.k₀ + (N - 1)) := (hal (N - 1) hN1lt).2
  obtain ⟨-, hcN, hhN, hMC⟩ := legGood_guard_pos r hBase hγ0 ω (N - 1) hgN
  have hN0st : N0st ≤ Ng := (le_max_right _ _).trans hN0Ng
  have hst := HST2 l n Ωs r Ng _ D ω (N - 1) hN0st (hRH p).2.2.2.2.1 hE4 (by rw [hgpr]) (hBM ω)
    hTn hgN tcap hcapV hcapN
  rw [Nat.sub_add_cancel hN1] at hst
  obtain ⟨hcap1, hsum, hJs, hCW, hSrc⟩ := hst
  have hNT := hNTs (N - 1) hN1lt
  -- (10.7) at order `4m′` on the plateau
  have hJN : (r.dat ω (N - 1)).J 0 + (r.dat ω (N - 1)).J (2 * (4 * m')) ≤ Hn' := by
    have h0 := (hNT.1 0 (by simp)).trans (legGood_ceil_le (hHp'b 0 (by simp)).1
      (by linarith only [hplatN, hsrT, hTp0]))
    have h1 := hNT.2.1.1 (4 * m') (by simp [hsch, legSched])
    rw [hd4 _ hplatN] at h1
    have h2 : (r.dat ω (N - 1)).J (2 * (4 * m')) ≤ Ckrs := by
      rw [hCkrs, le_div_iff₀ (by positivity), show 16 * m' = 4 * (4 * m') by ring]
      linarith only [h1, mul_comm (δn ^ (4 * (4 * m'))) ((r.dat ω (N - 1)).J (2 * (4 * m')))]
    have h3 : Hp' 0 = Hp 0 := by rw [hHp', Function.update_of_ne (by norm_num)]
    rw [h3] at h0
    linarith only [h0, h2, hHn']
  -- (9.3) at order `4m′` on the grid of the return
  have hCWN : CellWeighted (r.dat ω (N - 1)) (4 * m') (max Ccell 1) (cg (p + 1)) := by
    have hLT := legGood_lt_half sch ⟨4 * m', {4 * m'}, fun _ _ => δn, fun _ => A0 + 1, 2 * lamOp⟩
      _ hcN (r.t (N - 1)) (r.t (N - 1)) C₀
      (show ({4 * m'} : Finset ℕ) ⊆ {m', 4 * m'} from Finset.singleton_subset_iff.2 (by simp))
      (fun mm hmm => by rw [Finset.mem_singleton.1 hmm, hd4 _ hplatN]) hl0.le rfl
      (hschA _).1 (hAplat _ hplatN) hNT.2.2.1
    have hMC' : MassCap (r.dat ω (N - 1)) gp.KV := hgpr ▸ hMC
    exact legGood_cellWeighted_mono hcN (HC l ⟨4 * m', {4 * m'}, fun _ _ => δn, fun _ => A0 + 1,
      2 * lamOp⟩ (r.dat ω (N - 1)) (r.t (N - 1)) (cg (p + 1)) rfl (fun _ => rfl) rfl
      (by simp only; linarith only [hA0]) le_rfl hhN hcN (hGcg ω) hMC' hLT) (le_max_left _ _)
  -- the common event at the incoming trace
  apply hnot
  simp only [RetGlob, Nat.add_sub_cancel, LegRun.datAt] at hglob
  simp only [RetGood, Nat.add_sub_cancel, LegRun.datAt]
  have hsrcN : ∀ V, SourceBoundOn (r.dat ω (N - 1)) V
      (kappaRegL Cκ (r.t j') (1 / 100) (r.t (N - 1)) * r.γ) (m' + 10) Srs →
      SourceBoundOn (r.dat ω N) V (Real.exp (-(T (p + 1) / 200))) (m' + 10)
        (fun j => 2 * Srs j) := fun V h =>
    hSrc V _ Srs hTV (fun i _ => hS1 i) (legGood_src_mono h hregRow fun j => by
      linarith only [hS1 j])
  have hE2 : Real.exp (tcap + Real.log 2 + Real.log 2) = Real.exp tcap * 2 * 2 := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log two_pos]
  refine ⟨⟨legGood_logCap_mono hcap1 (by linarith only [hcapRow, hlog20]),
    ⟨hglob.1, fun x x' z => ?_, hJs Hn' hHn'1 hJN, hCW _ _ (le_max_right _ _) hCWN⟩, hglob.2.1,
    fun c hc x => ?_⟩, hglob.2.2, fun x => hsrcN _ (hSB0 x)⟩
  · have hZ : ∀ x x' z, ‖(r.dat ω (N - 1)).ν x‖ + 1 / (r.dat ω (N - 1)).y x +
        ‖(r.dat ω (N - 1)).G x' z‖ ≤ 2 * Real.exp tcap := fun x x' z => by
      have h := hcapN x x' z
      have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans h)
      have h2 := (le_max_right _ _).trans ((le_max_right _ _).trans h)
      linarith only [h1, h2]
    refine (hsum _ hZ x x' z).trans ?_
    have h := Real.exp_le_exp.2 (show tcap + Real.log 2 + Real.log 2 ≤ αret * T (p + 1) by
      linarith only [hcapRow])
    rw [hE2] at h
    linarith only [h]
  · have hSBc : SourceBoundOn (r.dat ω (N - 1)) (srcSpace (R.comp p c ω) x)
        (kappaRegL Cκ (r.t j') (1 / 100) (r.t (N - 1)) * r.γ) (m' + 10) Srs := by
      by_cases h0 : R.comp p c ω = 0
      · rw [h0]
        exact hSB0 x
      · obtain ⟨y, hy⟩ := hsel.2.2.2.2 ω c hc h0
        have hy' : compSel (R.nc p) (fun c ω => R.comp p c ω) y ω = R.comp p c ω := hy
        rw [← hy']
        exact hSB y x
    exact hsrcN _ hSBc

/-! ### The tools of one leg for a reference schedule

(7.1)–(7.2) under a change of schedule, the plateau of the weight (9.18) and the amplitude (9.19),
positivity inside the guard, the first-violation stopping index, and the measurability of the node
events, §18.2 [re:uniform]. -/

section LegReference

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- (7.1)–(7.2) pass to a schedule with fewer orders, the same weights on them, a larger
amplitude and a larger `λ_op`. -/
theorem unifLegGood_mb_mono (sc sc2 : Schedule) (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    (s s2 : ℝ) (G : Spatial.CellGrid l) (hord : sc2.orders ⊆ sc.orders)
    (hdw : ∀ m ∈ sc2.orders, sc2.dw m s2 = sc.dw m s) (hl : 0 ≤ sc.lamOp)
    (hl2 : sc.lamOp ≤ sc2.lamOp) (hA : 0 < sc.A s) (hA2 : sc.A s ≤ sc2.A s2)
    (h : MatrixBounds sc d s G) : MatrixBounds sc2 d s2 G :=
  legGood_mb_mono sc sc2 d hc s s2 G hord hdw hl hl2 hA hA2 h

/-- The weight (9.18) on the plateau: `d_n(s) = δ_n` for `C_init i ≤ (s − i)/100`, `δ_n ≤ 1`. -/
theorem unifLegGood_dWeight_plat {δn Cinit i s : ℝ} (hδ : δn ≤ 1)
    (h : Cinit * i ≤ (s - i) / 100) : dWeight δn Cinit i s = δn :=
  legGood_dWeight_plat hδ h

/-- The amplitude (9.19) of a leg lies in `(0, A∘ + A₊]` for `A∘ ≥ 1`, `A₊ ≥ 0`, `λ_A ≥ 0`. -/
theorem unifLegGood_sched_A (k : ℕ) (δk δn Cinit i A0 Ap lamA lamOp s : ℝ) (hA0 : 1 ≤ A0)
    (hAp : 0 ≤ Ap) (hlam : 0 ≤ lamA) :
    0 < (legSched k δk δn Cinit i A0 Ap lamA lamOp).A s ∧
      (legSched k δk δn Cinit i A0 Ap lamA lamOp).A s ≤ A0 + Ap :=
  legGood_sched_A k δk δn Cinit i A0 Ap lamA lamOp s hA0 hAp hlam

/-- The amplitude (9.19) on the plateau: `A(s) ≤ A∘ + 1` for `s ≥ i` and
`log(1 + A₊) ≤ λ_A(s − i)`. -/
theorem unifLegGood_sched_A_plat (k : ℕ) (δk δn Cinit i A0 Ap lamA lamOp s : ℝ)
    (hAp : 0 ≤ Ap) (hs : i ≤ s) (h : Real.log (1 + Ap) ≤ lamA * (s - i)) :
    (legSched k δk δn Cinit i A0 Ap lamA lamOp).A s ≤ A0 + 1 :=
  legGood_sched_A_plat k δk δn Cinit i A0 Ap lamA lamOp s hAp hs h

/-- Inside the guard at node `j`: `y > 0`, the masses and `h` are positive, and the mass cap
holds. -/
theorem unifLegGood_guard_pos (r : Run l n Ωs) (hB : r.BaseOK) (hγ : 0 < r.γ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (h : (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) :
    (∀ a, 0 < (r.dat ω j).y a) ∧ (∀ a, 0 < (r.dat ω j).mass a) ∧ 0 < (r.dat ω j).h ∧
      MassCap (r.dat ω j) r.gp.KV :=
  legGood_guard_pos r hB hγ ω j h

/-- A first violation of node conditions measurable at their nodes, capped at `N` with
`k₀ + N ≤ n`, that include alive and inside the guard: a stopping index of the run, alive
before it, with the conditions at every node before it, equal to `N` when they hold below `N`. -/
theorem unifLegGood_stop (r : Run l n Ωs) (Q : ℕ → GridSpace (Site l) n Ωs → Prop) (N : ℕ)
    (hQ : ∀ j, MeasurableSet[gridPast (r.k₀ + j)] {ω | Q j ω}) (hN : r.k₀ + N ≤ n)
    (hAG : ∀ j ω, Q j ω → (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) :
    ∃ τ : GridSpace (Site l) n Ωs → ℕ, r.IsStop τ ∧ r.AliveBefore τ ∧
      (∀ ω j, j < τ ω → Q j ω) ∧ (∀ ω, (∀ j < N, Q j ω) → τ ω = N) :=
  legGood_stop r Q N hQ hN hAG

/-- For a stopping index `τ` of the run, `j < τ` is an event of the past at `k₀ + j`. -/
theorem unifLegGood_lt_meas (r : Run l n Ωs) {τ : GridSpace (Site l) n Ωs → ℕ}
    (hτ : r.IsStop τ) (j : ℕ) : MeasurableSet[gridPast (r.k₀ + j)] {ω | j < τ ω} :=
  legGood_lt_meas r hτ j

/-- Alive and inside the guard at node `j` is an event of the past at `k₀ + j`. -/
theorem unifLegGood_aliveGuard_meas (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (h : RunHyps r gp aH Ng N0 AF D) (j : ℕ) :
    MeasurableSet[gridPast (r.k₀ + j)]
      {ω | (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)} :=
  legGood_aliveGuard_meas r gp aH Ng N0 AF D h j

/-- The ceilings (9.5) and (7.1)–(7.2) at node `j` form an event of the past at `k₀ + j`. -/
theorem unifLegGood_nt_meas (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (h : RunHyps r gp aH Ng N0 AF D) (j : ℕ) (sc : Schedule) (G : Spatial.CellGrid l)
    (low : Finset ℕ) (K : ℕ → ℝ) :
    MeasurableSet[gridPast (r.k₀ + j)] {ω | (∀ jj ∈ low, (r.dat ω j).J jj ≤ K jj) ∧
      MatrixBounds sc (r.dat ω j) (r.t j) G} :=
  legGood_nt_meas r gp aH Ng N0 AF D h j sc G low K

/-- The envelope (10.26) at node `j` is an event of the past at `k₀ + j`. -/
theorem unifLegGood_envLe_meas (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (h : RunHyps r gp aH Ng N0 AF D) (j : ℕ) (t c : ℝ) :
    MeasurableSet[gridPast (r.k₀ + j)] {ω | EnvLe (r.dat ω j) t c} :=
  legGood_envLe_meas r gp aH Ng N0 AF D h j t c

end LegReference

end Anderson2D.Unif
