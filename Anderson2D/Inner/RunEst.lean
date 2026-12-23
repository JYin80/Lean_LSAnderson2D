module

public import Anderson2D.Inner.Host
public import Anderson2D.Inner.HostAdapter
public import Anderson2D.Inner.HostBlock
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Inner.RunUnif
public import Anderson2D.WarmEnd.ListRows

/-!
# The run estimates

The estimates of §18.2 at every return of the central evolution, §33.7.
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

/-! ### The run with zero components outside the index range -/

section Cut

variable {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The run whose components of index `c ≥ nc i` are zero. -/
def runEst_cut (R : LegRun L n Ωs) : LegRun L n Ωs :=
  { R with comp := fun i c ω => if c < R.nc i then R.comp i c ω else 0 }

/-- The accepted changes read only the components of the index range. -/
private theorem runEst_cut_ok {R : LegRun L n Ωs} (hR : R.OK) : (runEst_cut R).OK := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR
  refine ⟨h1, h2, h3, fun i c => ⟨?_, (h4 i c).2⟩, fun i ω => ?_, h6⟩
  · change Measurable[gridPast (R.ret (i + 1))] fun ω => if c < R.nc i then R.comp i c ω else 0
    by_cases h : c < R.nc i
    · simpa only [h, ite_true] using (h4 i c).1
    · simp only [h, ite_false]
      exact measurable_const
  · change (R.leg (i + 1)).H0 ω = (R.leg i).H0 ω + (runEst_cut R).Δacc i ω
    rw [h5]
    congr 1
    unfold LegRun.Δacc
    exact Finset.sum_congr rfl fun c hc =>
      (ite_eq_left (Finset.mem_range.1 (Finset.mem_filter.1 hc).1)).symm

/-- Source bounds are monotone in the ceilings of the orders that occur. -/
private theorem runEst_source_mono {d : RespData L} {V : Set (Site L → ℂ)} {reg : ℝ} {m₀ : ℕ}
    {S S' : ℕ → ℝ} (h : SourceBoundOn d V reg m₀ S) (hS : ∀ j ≤ m₀, S j ≤ S' j) :
    SourceBoundOn d V reg m₀ S' := by
  have hb : ∀ ξ, 0 ≤ bNorm d reg ξ := fun ξ => Real.sqrt_nonneg _
  intro i ξ hξ
  obtain ⟨h1, h2⟩ := h i ξ hξ
  refine ⟨fun j hj A hA => (h1 j hj A hA).trans
    (mul_le_mul_of_nonneg_right (hS j hj) (hb ξ)), fun j hj1 hj ζ hζ => (h2 j hj1 hj ζ hζ).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hS j hj) (hb ξ)) (hb ζ)

/-- The common event at a return for the run with zero components outside the range gives the common
event of the run at larger ceilings. -/
private theorem runEst_good_mono {R : LegRun L n Ωs} {ω : GridSpace (Site L) n Ωs}
    {cg : ℕ → Spatial.CellGrid L} {T : ℕ → ℝ} {α q Hn An Hn' An' : ℝ} {k : ℕ} {S S' : ℕ → ℝ}
    {m : ℂ} {ρ₀ κm : ℝ} {i : ℕ} (hγ : 0 < (R.leg (i - 1)).γ) (hH : Hn ≤ Hn') (hA : An ≤ An')
    (hS : ∀ j ≤ k + 10, S j ≤ S' j)
    (h : RetGood (runEst_cut R) ω cg T α q Hn An k S m ρ₀ κm i) :
    RetGood R ω cg T α q Hn' An' k S' m ρ₀ κm i := by
  obtain ⟨⟨h1, ⟨p1, p2, p3, p4⟩, h3, h4⟩, h5, h6⟩ := h
  have hmass : ∀ a, 0 ≤ (R.datAt ω (i - 1) (R.ret i)).mass a := by
    intro a
    change 0 ≤ remVar (R.leg (i - 1)).γ _ / (1 / (R.leg (i - 1)).γ) * _ ^ 2
    unfold remVar
    positivity
  refine ⟨⟨h1, ⟨p1, p2, p3.trans hH, ?_⟩, h3, fun c hc x => ?_⟩, h5, fun x =>
    runEst_source_mono (h6 x) hS⟩
  · exact continuationTheoremSteps_cellWeighted_mono p4 hA hmass
  · have h7 := h4 c hc x
    have e : (runEst_cut R).comp (i - 1) c ω = R.comp (i - 1) c ω := ite_eq_left hc
    simp only [e] at h7
    exact runEst_source_mono h7 hS

end Cut

/-! ### Measurability of a choice among finitely many events -/

/-- An event which for each value of a finite measurable function is a measurable event. -/
private theorem runEst_fin_meas {Ω β : Type*} [MeasurableSpace Ω] [Finite β] {f : Ω → β}
    (hf : ∀ b, MeasurableSet {ω | f ω = b}) {p : Ω → Prop}
    (hp : ∀ ω₀, ∃ E, MeasurableSet E ∧ ∀ ω, f ω = f ω₀ → (p ω ↔ ω ∈ E)) :
    MeasurableSet {ω | p ω} := by
  classical
  have h : ∀ b, MeasurableSet {ω | f ω = b ∧ p ω} := by
    intro b
    by_cases hb : ∃ ω₀, f ω₀ = b
    · obtain ⟨ω₀, rfl⟩ := hb
      obtain ⟨E, hE, hpE⟩ := hp ω₀
      have e : {ω | f ω = f ω₀ ∧ p ω} = {ω | f ω = f ω₀} ∩ E := by
        ext ω
        exact and_congr_right (hpE ω)
      rw [e]
      exact (hf _).inter hE
    · have e : {ω | f ω = b ∧ p ω} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω => hb ⟨ω, hω.1⟩
      rw [e]
      exact MeasurableSet.empty
  have e : {ω | p ω} = ⋃ b, {ω | f ω = b ∧ p ω} := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.iUnion h

/-- A random finite set is measurable when its membership events are. -/
private theorem runEst_finset_meas {Ω β : Type*} [MeasurableSpace Ω] [Finite β]
    {f : Ω → Finset β} (h : ∀ x, MeasurableSet {ω | x ∈ f ω}) (X : Finset β) :
    MeasurableSet {ω | f ω = X} := by
  have e : {ω | f ω = X} = ⋂ x, {ω | x ∈ f ω ↔ x ∈ X} := by
    ext ω
    simp [Finset.ext_iff]
  rw [e]
  refine MeasurableSet.iInter fun x => ?_
  by_cases hx : x ∈ X
  · simpa [hx] using h x
  · have e : {ω | x ∈ f ω ↔ x ∈ X} = {ω | x ∈ f ω}ᶜ := by
      ext ω
      simp [hx]
    rw [e]
    exact (h x).compl

/-! ### The components of a central evolution -/

section Host

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e M : ℝ}

/-- The graphs of the levels depend on the history through the marked set only. -/
private theorem runEst_act_eq {ω ω₀ : h.Ω}
    (hm : (h.gd pr M ω).marked = (h.gd pr M ω₀).marked) (j : ℕ) :
    (h.gd pr M ω).act j = (h.gd pr M ω₀).act j := by
  ext x y
  change (_ ∨ (_ ∧ x ∈ (h.gd pr M ω).marked ∧ y ∈ (h.gd pr M ω).marked)) ↔
    (_ ∨ (_ ∧ x ∈ (h.gd pr M ω₀).marked ∧ y ∈ (h.gd pr M ω₀).marked))
  rw [hm]
  rfl

/-- On a tested component the tests are the acceptance. -/
private theorem runEst_fail_iff (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) {j : ℕ}
    (hj : 1 ≤ j) (hjJ : j ≤ pr.J M) {ω : h.Ω} {P : Finset (TileIndex h.N₁ h.N₂)}
    (hP : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P) :
    failR h.R h.rs pr.τ ω j P ↔ ¬ h.R.acc (j - 1) (Fintype.equivFin _ P) ω := by
  obtain ⟨h1, h2, h3⟩ := (hc.2.2 j hj hjJ).2 P ω
  simp only [hP, ite_true] at h1 h2
  rw [h3, h1, h2]
  rfl

/-- The marked set is a function of the history at the start. -/
private theorem runEst_marked_meas (hw : WarmData (h.R.ret 0) h.rs) (X) :
    MeasurableSet[gridPast (h.R.ret 0)] {ω | (h.gd pr M ω).marked = X} := by
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  exact staticSel_meas h.Gs (fun j => (Real.log M)⁻¹ ^ 2 * cenU (pr.τ / 200) pr.C₁ pr.Rs M j)
    (fun ω A => (h.rs ω).B A) (fun A => (hw A).1) (pr.J M) X

/-- The weight of a set at most a threshold is an event of the start. -/
private theorem runEst_wt_meas (hw : WarmData (h.R.ret 0) h.rs) (P) (U : ℝ) :
    MeasurableSet[gridPast (h.R.ret 0)] {ω | (h.gd pr M ω).wt P ≤ U} := by
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  exact measurableSet_le (Finset.measurable_sum _ fun A _ => (hw A).1) measurable_const

/-- The pair of the marked set and the outstanding set. -/
private theorem runEst_pair_meas {m : MeasurableSpace h.Ω} (hm : ∀ X, MeasurableSet[m]
    {ω | (h.gd pr M ω).marked = X}) {i : ℕ}
    (ho : ∀ X, MeasurableSet[m] {ω | h.out pr M ω i = X}) (b) :
    MeasurableSet[m] {ω | ((h.gd pr M ω).marked, h.out pr M ω i) = b} := by
  obtain ⟨X, Y⟩ := b
  have e : {ω | ((h.gd pr M ω).marked, h.out pr M ω i) = (X, Y)} =
      {ω | (h.gd pr M ω).marked = X} ∩ {ω | h.out pr M ω i = Y} := by
    ext ω
    simp
  rw [e]
  exact (hm X).inter (ho Y)

/-- The outstanding set after level `i` is a function of the history at the return `i`. -/
private theorem runEst_out_meas (hR : h.R.OK) (hw : WarmData (h.R.ret 0) h.rs)
    (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) {i : ℕ} (hi : i ≤ pr.J M) :
    ∀ X, MeasurableSet[gridPast (h.R.ret i)] {ω | h.out pr M ω i = X} := by
  classical
  induction i with
  | zero =>
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
    refine runEst_finset_meas fun A => ?_
    have e : {ω | A ∈ h.out pr M ω 0} = {ω | 0 < (h.rs ω).B A} := by
      ext ω
      exact GraphData.graphs_mem_out_zero _ _
    rw [e]
    exact measurableSet_lt measurable_const (hw A).1
  | succ i ih =>
    have h01 : h.R.ret i ≤ h.R.ret (i + 1) := hR.1.monotone (Nat.le_succ i)
    have h00 : h.R.ret 0 ≤ h.R.ret (i + 1) := hR.1.monotone (Nat.zero_le _)
    have hmk := fun X => gridPast_mono h00 _ (runEst_marked_meas (pr := pr) (M := M) hw X)
    have hou := fun X => gridPast_mono h01 _ (ih (by omega) X)
    have hwt := fun P U => gridPast_mono h00 _ (runEst_wt_meas (pr := pr) (M := M) hw P U)
    have hacc := fun c => (hR.2.2.2.1 i c).2
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret (i + 1))
    refine runEst_finset_meas fun A => runEst_fin_meas (runEst_pair_meas hmk hou) fun ω₀ => ?_
    set P := compOf ((h.gd pr M ω₀).act (i + 1)) (h.out pr M ω₀ i) A with hPdef
    by_cases hA : A ∈ h.out pr M ω₀ i
    swap
    · refine ⟨∅, MeasurableSet.empty, fun ω hω => ?_⟩
      have h2 : h.out pr M ω i = h.out pr M ω₀ i := (Prod.ext_iff.1 hω).2
      refine ⟨fun h3 => absurd ?_ hA, fun h3 => absurd h3 (Set.notMem_empty _)⟩
      rw [← h2]
      exact (((h.gd pr M ω).graphs_mem_out_succ _ i).1 h3).1
    by_cases hmP : ∀ x ∈ P, x ∉ (h.gd pr M ω₀).marked
    swap
    · refine ⟨Set.univ, MeasurableSet.univ, fun ω hω => ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hω
      replace h1 : (h.gd pr M ω).marked = (h.gd pr M ω₀).marked := h1
      replace h2 : h.out pr M ω i = h.out pr M ω₀ i := h2
      refine ((h.gd pr M ω).graphs_mem_out_succ _ i).2 ⟨?_, Or.inl fun hl => hmP ?_⟩
      · change A ∈ h.out pr M ω i
        rw [h2]
        exact hA
      have h3 := hl.1 hi
      rw [h1, runEst_act_eq h1, show (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i =
        h.out pr M ω₀ i from h2] at h3
      exact h3
    refine ⟨{ω | (h.gd pr M ω).wt P ≤ (h.gd pr M ω₀).U (i + 1)}ᶜ ∪
      {ω | h.R.acc i (Fintype.equivFin _ P) ω}ᶜ, (hwt P _).compl.union (hacc _).compl,
      fun ω hω => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hω
    replace h1 : (h.gd pr M ω).marked = (h.gd pr M ω₀).marked := h1
    replace h2 : (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i = h.out pr M ω₀ i := h2
    have hP : compOf ((h.gd pr M ω).act (i + 1)) ((h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i) A =
        P := by rw [runEst_act_eq h1, h2]
    have hlight : (h.gd pr M ω).Light (i + 1) P ↔
        (h.gd pr M ω).wt P ≤ (h.gd pr M ω₀).U (i + 1) :=
      ⟨fun hl => hl.2, fun hl => ⟨fun _ => by rw [h1]; exact hmP, hl⟩⟩
    have helig : (h.gd pr M ω).Light (i + 1) P →
        (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P := fun hl =>
      ⟨graphs_mem_comps.2 ⟨A, by rw [Nat.add_sub_cancel, h2]; exact hA, hP⟩, hl⟩
    have hfail := fun hl => runEst_fail_iff hc (Nat.succ_pos i) hi (helig hl)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hfail
    change A ∈ (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) (i + 1) ↔ _
    rw [GraphData.graphs_mem_out_succ, hP, h2]
    change _ ↔ (¬ (h.gd pr M ω).wt P ≤ (h.gd pr M ω₀).U (i + 1)) ∨ ¬ h.R.acc i _ ω
    rw [← hlight]
    constructor
    · rintro ⟨-, h3 | h3⟩
      · exact Or.inl h3
      · by_cases hl : (h.gd pr M ω).Light (i + 1) P
        · exact Or.inr ((hfail hl).1 h3)
        · exact Or.inl hl
    · rintro (h3 | h3)
      · exact ⟨hA, Or.inl h3⟩
      · by_cases hl : (h.gd pr M ω).Light (i + 1) P
        · exact ⟨hA, Or.inr ((hfail hl).2 h3)⟩
        · exact ⟨hA, Or.inl hl⟩

/-- A set is tested at level `i + 1` by an event of the return `i`. -/
private theorem runEst_elig_meas (hR : h.R.OK) (hw : WarmData (h.R.ret 0) h.rs)
    (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) {i : ℕ} (hi : i < pr.J M)
    (P : Finset (TileIndex h.N₁ h.N₂)) :
    MeasurableSet[gridPast (h.R.ret i)]
      {ω | (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P} := by
  have h00 : h.R.ret 0 ≤ h.R.ret i := hR.1.monotone (Nat.zero_le _)
  have hmk := fun X => gridPast_mono h00 _ (runEst_marked_meas (pr := pr) (M := M) hw X)
  have hou := runEst_out_meas hR hw hc hi.le
  have hwt := fun P U => gridPast_mono h00 _ (runEst_wt_meas (pr := pr) (M := M) hw P U)
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret i)
  refine runEst_fin_meas (runEst_pair_meas hmk hou) fun ω₀ => ?_
  by_cases hP : P ∈ comps ((h.gd pr M ω₀).act (i + 1)) (h.out pr M ω₀ i) ∧
      ∀ x ∈ P, x ∉ (h.gd pr M ω₀).marked
  · refine ⟨{ω | (h.gd pr M ω).wt P ≤ (h.gd pr M ω₀).U (i + 1)}, hwt P _, fun ω hω => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hω
    replace h1 : (h.gd pr M ω).marked = (h.gd pr M ω₀).marked := h1
    replace h2 : (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i = h.out pr M ω₀ i := h2
    refine ⟨fun hE => hE.2.2, fun hU => ⟨?_, fun _ => by rw [h1]; exact hP.2, hU⟩⟩
    rw [Nat.add_sub_cancel, h2, runEst_act_eq h1]
    exact hP.1
  · refine ⟨∅, MeasurableSet.empty, fun ω hω => ⟨fun hE => absurd ?_ hP, fun h3 =>
      absurd h3 (Set.notMem_empty _)⟩⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hω
    replace h1 : (h.gd pr M ω).marked = (h.gd pr M ω₀).marked := h1
    replace h2 : (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i = h.out pr M ω₀ i := h2
    obtain ⟨hE1, hE2, -⟩ := hE
    rw [Nat.add_sub_cancel, h2, runEst_act_eq h1] at hE1
    exact ⟨hE1, by rw [← h1]; exact hE2 hi⟩

/-- The change of a set of supertiles is a function of the history at the start. -/
private theorem runEst_Δ_meas (hw : WarmData (h.R.ret 0) h.rs)
    (P : Finset (TileIndex h.N₁ h.N₂)) :
    Measurable[gridPast (h.R.ret 0)] fun ω => (h.rs ω).Δ P := by
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [Resid.Δ, Matrix.sum_apply, Matrix.add_apply, rdiag, diagonal_apply]
  refine Finset.measurable_sum _ fun A _ => (hw A).2.1.eval_matrix.add ?_
  split_ifs
  · exact Complex.measurable_ofReal.comp ((measurable_pi_apply x).comp (hw A).2.2.1)
  · exact measurable_const

/-- An index of the range at leg `i` is the index of a set of supertiles, at an ordinary leg. -/
private theorem runEst_index (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) {i c : ℕ}
    (hci : c < h.R.nc i) : i < pr.J M ∧ ∃ P : Finset (TileIndex h.N₁ h.N₂),
      ((Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂))) P : ℕ) = c := by
  have hi : i < pr.J M := by
    by_contra hi
    rw [hc.2.1 i (not_lt.1 hi)] at hci
    exact absurd hci (Nat.not_lt_zero _)
  have hn := (hc.2.2 (i + 1) (Nat.succ_pos i) hi).1
  rw [Nat.add_sub_cancel] at hn
  rw [hn] at hci
  exact ⟨hi, (Fintype.equivFin _).symm ⟨c, hci⟩, by simp⟩

/-- The components with the index range are functions of the history at the start of their leg. -/
private theorem runEst_comp_meas (hR : h.R.OK) (hw : WarmData (h.R.ret 0) h.rs)
    (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) (i c : ℕ) :
    Measurable[gridPast (h.R.ret i)] fun ω => (runEst_cut h.R).comp i c ω := by
  classical
  change Measurable[gridPast (h.R.ret i)] fun ω => if c < h.R.nc i then h.R.comp i c ω else 0
  by_cases hci : c < h.R.nc i
  swap
  · simp only [hci, ite_false]
    exact measurable_const
  obtain ⟨hi, P, rfl⟩ := runEst_index hc hci
  have h00 : h.R.ret 0 ≤ h.R.ret i := hR.1.monotone (Nat.zero_le _)
  have h1 := runEst_elig_meas hR hw hc hi P
  have h2 := (runEst_Δ_meas hw P).mono (gridPast_mono h00) le_rfl
  have h3 : (fun ω => if ((Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂))) P : ℕ) < h.R.nc i then
      h.R.comp i ((Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂))) P) ω else 0) =
      fun ω => if (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P then (h.rs ω).Δ P
        else 0 := by
    funext ω
    rw [ite_eq_left hci]
    exact ((hc.2.2 (i + 1) (Nat.succ_pos i) hi).2 P ω).1
  rw [h3]
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret i)
  exact Measurable.ite h1 h2 measurable_const

end Host

/-! ### The patches of a tested component -/

section Patch

variable {L : ℕ} [NeZero L] {N₁ N₂ : ℕ}

/-- `Σ ‖(A v)_i‖² ≤ ‖A‖² Σ ‖v_j‖²` for the operator norm. -/
private theorem runEst_opNorm (A : Matrix (Site L) (Site L) ℂ) : OpNormLe A ‖A‖ := by
  intro v
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-- The rank of a finite sum is at most the sum of the ranks. -/
private theorem runEst_rank_sum {α : Type*} (P : Finset α)
    (F : α → Matrix (Site L) (Site L) ℂ) : (∑ A ∈ P, F A).rank ≤ ∑ A ∈ P, (F A).rank := by
  classical
  have hadd : ∀ X Z : Matrix (Site L) (Site L) ℂ, (X + Z).rank ≤ X.rank + Z.rank := by
    intro X Z
    have h : LinearMap.range (X + Z).mulVecLin ≤
        LinearMap.range X.mulVecLin ⊔ LinearMap.range Z.mulVecLin := by
      rintro _ ⟨v, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
      exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
      ← Matrix.finrank_range_mulVecLin]
    exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hadd _ _).trans (Nat.add_le_add_left ih _)

/-- (33.4) [low:I:4] on a set of unmarked supertiles of weight at most `U`: a patch of rank at most
`D^{.00005}U`, with polynomial size and range. -/
private theorem runEst_ordComp {D₂ M K U Kp : ℝ} {tile : Site L → TileIndex N₁ N₂}
    {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂} (hr : ResidOK D₂ M K tile C r) (hM : 1 ≤ M)
    {P : Finset (TileIndex N₁ N₂)} (hP : ∀ A ∈ P, A ∉ C) (hU : ∑ A ∈ P, r.B A ≤ U)
    (hK1 : M ^ D₂ ≤ Kp) (hK2 : 2 * (M ^ D₂ * U) ≤ Kp) :
    OrdComp (r.Δ P) (r.supp P) ⌊dPow M (5 / 100000) * U⌋₊ Kp := by
  classical
  have hMD : 0 ≤ M ^ D₂ := Real.rpow_nonneg (zero_le_one.trans hM) _
  have hd : 0 ≤ dPow M (5 / 100000) := by
    unfold dPow Transmission.transD
    positivity
  have hΔ : r.Δ P = ∑ A ∈ P, r.lr A := by
    unfold Resid.Δ
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [((hr A).2.2.2.2.2.2.1 (hP A hA)).1]
    ext x z
    simp [rdiag]
  have hentry : ∀ x z, x ∉ r.supp P ∨ z ∉ r.supp P → r.Δ P x z = 0 := by
    intro x z hxz
    rw [hΔ, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun A hA => (hr A).2.2.2.1 x z ?_
    exact hxz.imp (fun h h' => h (Finset.mem_biUnion.2 ⟨A, hA, h'⟩))
      fun h h' => h (Finset.mem_biUnion.2 ⟨A, hA, h'⟩)
  have hsym : RealSym (r.Δ P) := by
    rw [hΔ]
    refine Finset.sum_induction _ RealSym (fun A B hA hB => ⟨hA.1.add hB.1, fun x z => ?_⟩)
      ⟨isHermitian_zero, fun _ _ => rfl⟩ fun A _ => (hr A).2.1
    rw [Matrix.add_apply, Complex.add_im, hA.2, hB.2, add_zero]
  have hnorm : ‖r.Δ P‖ ≤ M ^ D₂ * U := by
    rw [hΔ]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun A _ =>
      (hr A).2.2.2.2.2.2.2.2.2.2.1).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hU hMD
  have hcard : ((r.supp P).card : ℝ) ≤ M ^ D₂ * U := by
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun A hA => (hr A).2.2.2.2.2.2.2.1 (hP A hA)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hU hMD
  have hrank : ((r.Δ P).rank : ℝ) ≤ dPow M (5 / 100000) * U := by
    rw [hΔ]
    refine (Nat.cast_le.2 (runEst_rank_sum P r.lr)).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun A hA => ((hr A).2.2.2.2.2.2.1 (hP A hA)).2).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hU hd
  -- an entry in the row `x` comes from the supertile of `x`
  have hrow : ∀ x z A, r.lr A x z ≠ 0 → tile x = A := by
    intro x z A hne
    by_contra hx
    exact hne ((hr A).2.2.2.1 x z (Or.inl fun h => hx ((hr A).2.2.1 x h)))
  have hone : ∀ x z, ‖r.Δ P x z‖ ≤ ‖r.lr (tile x) x z‖ := by
    intro x z
    rw [hΔ, Matrix.sum_apply]
    by_cases hx : tile x ∈ P
    · rw [Finset.sum_eq_single_of_mem (tile x) hx fun A _ hA => by
        by_contra hne
        exact hA (hrow x z A hne).symm]
    · rw [Finset.sum_eq_zero fun A hA => by
        by_contra hne
        exact hx (hrow x z A hne ▸ hA), norm_zero]
      exact norm_nonneg _
  refine ⟨⟨hentry, hsym, ‖r.Δ P‖, norm_nonneg _, runEst_opNorm _, by linarith⟩,
    ⟨fun x z hxz => ?_, fun x => ?_⟩, Nat.le_floor hrank⟩
  · have h1 := ((hr (tile x)).2.2.2.2.2.2.2.2.2.2.2).1 x z (hK1.trans_lt hxz)
    have h2 := hone x z
    rw [h1, norm_zero] at h2
    exact norm_le_zero_iff.1 h2
  · exact (Finset.sum_le_sum fun z _ => hone x z).trans
      ((((hr (tile x)).2.2.2.2.2.2.2.2.2.2.2).2 x).trans hK1)

end Patch

/-! ### The separation of the tested components -/

section Sep

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e M : ℝ}

/-- Two components tested at the same level are at distance larger than `e^{10T_j}`. -/
private theorem runEst_separated (hok : h.OK lo pr e M) (hM : 1 ≤ M) (hΛ : 1 ≤ Real.log M)
    (hC₁ : 0 < pr.C₁) {ω : h.Ω} {j : ℕ} (hj : 1 ≤ j) (hjJ : j ≤ pr.J M)
    {P P' : Finset (TileIndex h.N₁ h.N₂)}
    (hP : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P)
    (hP' : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P') (hne : P ≠ P') :
    Separated ((h.rs ω).supp P) ((h.rs ω).supp P') (tN h.R j) := by
  classical
  intro x hx z hz
  obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨A', hA', hzA'⟩ := Finset.mem_biUnion.1 hz
  have htx : h.tile x = A := (hok.resid ω A).2.2.1 x hxA
  have htz : h.tile z = A' := (hok.resid ω A').2.2.1 z hzA'
  have hAA : A ≠ A' := by
    rintro rfl
    exact hne ((graphs_eq_compOf hP.1 hA).symm.trans (graphs_eq_compOf hP'.1 hA'))
  have hGa : ¬ (h.Ga j).Adj A A' := by
    intro hadj
    have h1 := graphs_compOf_adj (graphs_subset hP.1 hA) (graphs_subset hP'.1 hA')
      (G := (h.gd pr M ω).act j) (Or.inl hadj)
    rw [graphs_eq_compOf hP.1 hA, graphs_eq_compOf hP'.1 hA'] at h1
    exact hne h1.symm
  rcases hj.eq_or_lt with rfl | hj2
  · rw [(hok.first A A').2] at hGa
    have h6 : (6 : ℝ) ≤ indexDist A A' := by
      have : ¬ indexDist A A' ≤ 5 := fun h => hGa ⟨hAA, h⟩
      exact_mod_cast (by omega : 6 ≤ indexDist A A')
    have h1 := (hok.tiles A A' x z htx htz).1
    have h3 : tN h.R 1 = pr.C₁ * Real.log M := by
      rw [hok.nodes.1 1 le_rfl hjJ]
      simp [levelTime]
    have hM0 : 0 < M := by linarith
    have h4 : Real.exp (10 * tN h.R 1) ≤ M ^ (30 * pr.C₁) := by
      rw [h3, Real.rpow_def_of_pos hM0]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h5 : 0 < M ^ (30 * pr.C₁) := Real.rpow_pos_of_pos hM0 _
    have h6' : M ^ (30 * pr.C₁) ≤ M ^ (30 * pr.C₁) * Real.log M ^ 2 :=
      le_mul_of_one_le_right h5.le (one_le_pow₀ hΛ)
    have h7 : 5 * (M ^ (30 * pr.C₁) * Real.log M ^ 2) ≤
        ((indexDist A A' : ℝ) - 1) * (M ^ (30 * pr.C₁) * Real.log M ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · rw [(hok.edges j hj2 A A').2] at hGa
    by_contra hcon
    exact hGa ⟨hAA, x, z, htx, htz, not_lt.1 hcon⟩

end Sep

/-! ### The rows of the size `M` -/

/-- `D^x > 0`. -/
private theorem runEst_dPow_pos {M : ℝ} (hM : 0 < M) (x : ℝ) : 0 < dPow M x :=
  Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hM _) _

/-- `D^x → ∞` for `x > 0`. -/
private theorem runEst_dPow_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun M => dPow M x) atTop atTop :=
  (tendsto_rpow_atTop hx).comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000))

/-- The rows of the premises that are eventual in `M`: the levels, the last ratio `T/T_J`, the
size of `K`, the sum of the ranks, and the polynomial sizes. -/
private theorem runEst_rows {B C₁ Rs D₂ δ Rm ε : ℝ} (hB : 1 ≤ B) (hC₁ : 1 < C₁) (hRs : 1 < Rs)
    (hD₂ : 10 ≤ D₂) (hδ : 0 < δ) (hRm : 1 ≤ Rm) (hε : 0 < ε) :
    ∀ᶠ M in atTop, 1 ≤ M ∧ 1 ≤ Real.log M ∧ 2 ≤ cenJ C₁ Rs M ∧
      Rm * levelTime C₁ Rs M (cenJ C₁ Rs M) ≤ lastTime M ∧ Real.log M ≤ lastTime M ∧
      ∀ K p : ℝ, CenRange B M K p → 1 ≤ K ∧ K ≤ M ∧ 1 / K ≤ δ ∧
        ∑ j ∈ Finset.Icc 1 (cenJ C₁ Rs M), cenRank ε C₁ Rs M j ≤ δ * K ∧
        M ^ D₂ ≤ K ^ (2 * D₂) ∧ ∀ U, U ≤ K → 2 * (M ^ D₂ * U) ≤ K ^ (2 * D₂) := by
  have hB0 : 0 < B := by linarith
  filter_upwards [eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop B,
    cen_schedule_eventually hε (by linarith : 0 < C₁) hRs,
    (runEst_dPow_tendsto (by norm_num : (0 : ℝ) < 126 / 100000)).eventually_ge_atTop (Rm * Rs),
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).bound (one_div_pos.2 hB0),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).eventually_ge_atTop (1 / δ),
    cen_loss_rows hε hC₁ hRs hB0 hδ]
    with M hM2 hΛB hsch hdP hlog hMδ hloss
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hΛ : 1 ≤ Real.log M := hB.trans hΛB
  have hΛ0 : 0 < Real.log M := by linarith
  obtain ⟨hJ, -, -, -, hlast, -⟩ := hsch
  have hT0 : 0 < lastTime M := mul_pos hM0 (runEst_dPow_pos hM0 _)
  have hTJ : Rm * levelTime C₁ Rs M (cenJ C₁ Rs M) ≤ lastTime M := by
    rw [div_lt_iff₀ hT0] at hlast
    have hd := runEst_dPow_pos hM0 (126 / 100000)
    have hinv : dPow M (-(126 / 100000)) = (dPow M (126 / 100000))⁻¹ :=
      Real.rpow_neg (Real.rpow_nonneg hM0.le _) _
    rw [hinv] at hlast
    have h1 : Rm * Rs * (dPow M (126 / 100000))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hd]
      exact hdP
    calc Rm * levelTime C₁ Rs M (cenJ C₁ Rs M)
        ≤ Rm * (Rs * (dPow M (126 / 100000))⁻¹ * lastTime M) :=
          mul_le_mul_of_nonneg_left hlast.le (by linarith)
      _ = Rm * Rs * (dPow M (126 / 100000))⁻¹ * lastTime M := by ring
      _ ≤ 1 * lastTime M := mul_le_mul_of_nonneg_right h1 hT0.le
      _ = lastTime M := one_mul _
  have hlev : Real.log M ≤ levelTime C₁ Rs M (cenJ C₁ Rs M) := by
    unfold levelTime
    have h1 : 1 ≤ Rs ^ (cenJ C₁ Rs M - 1) := one_le_pow₀ hRs.le
    have h2 : Real.log M ≤ C₁ * Real.log M := le_mul_of_one_le_left hΛ0.le hC₁.le
    exact h2.trans (le_mul_of_one_le_right (hΛ0.le.trans h2) h1)
  refine ⟨hM1, hΛ, hJ, hTJ, hlev.trans ((le_mul_of_one_le_left (hΛ0.le.trans hlev) hRm).trans hTJ),
    ?_⟩
  rintro K p ⟨-, hK1, hK2, -, -⟩
  -- `K ≥ M^{2/3}`
  have hBΛ : B * Real.log M ≤ M ^ (1 / 3 : ℝ) := by
    rw [Real.norm_of_nonneg hΛ0.le, Real.norm_of_nonneg (Real.rpow_nonneg hM0.le _), one_div,
      inv_mul_eq_div, le_div_iff₀ hB0] at hlog
    linarith
  have hK23 : M ^ (2 / 3 : ℝ) ≤ K := by
    have h1 : M ≤ B * K * Real.log M := (div_le_iff₀ hΛ0).1 hK1
    have h2 : M = M ^ (2 / 3 : ℝ) * M ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hM0]
      norm_num
    have hK0 : 0 ≤ K := by
      by_contra hneg
      push Not at hneg
      nlinarith [mul_pos hB0 hΛ0]
    have h3 : M ^ (2 / 3 : ℝ) * M ^ (1 / 3 : ℝ) ≤ K * M ^ (1 / 3 : ℝ) := by
      rw [← h2]
      calc M ≤ K * (B * Real.log M) := by linarith
        _ ≤ K * M ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hBΛ hK0
    exact le_of_mul_le_mul_right h3 (Real.rpow_pos_of_pos hM0 _)
  have hK1' : 1 ≤ K := (Real.one_le_rpow hM1 (by norm_num)).trans hK23
  have hK0 : 0 < K := by linarith
  have hpow : 2 * M ^ D₂ ≤ K ^ (2 * D₂ - 1) := by
    calc 2 * M ^ D₂ ≤ M * M ^ D₂ :=
          mul_le_mul_of_nonneg_right hM2 (Real.rpow_nonneg hM0.le _)
      _ = M ^ (1 + D₂) := by rw [Real.rpow_add hM0, Real.rpow_one]
      _ ≤ M ^ (2 / 3 * (2 * D₂ - 1)) := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
      _ = (M ^ (2 / 3 : ℝ)) ^ (2 * D₂ - 1) := Real.rpow_mul hM0.le _ _
      _ ≤ K ^ (2 * D₂ - 1) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hM0.le _) hK23 (by linarith)
  have hKK : K ^ (2 * D₂) = K ^ (2 * D₂ - 1) * K := by
    rw [Real.rpow_sub_one hK0.ne', div_mul_cancel₀ _ hK0.ne']
  have hMD : 0 ≤ M ^ D₂ := Real.rpow_nonneg hM0.le _
  have hsize : ∀ U, U ≤ K → 2 * (M ^ D₂ * U) ≤ K ^ (2 * D₂) := by
    intro U hU
    calc 2 * (M ^ D₂ * U) ≤ 2 * (M ^ D₂ * K) := by
          linarith [mul_le_mul_of_nonneg_left hU hMD]
      _ = 2 * M ^ D₂ * K := by ring
      _ ≤ K ^ (2 * D₂ - 1) * K := mul_le_mul_of_nonneg_right hpow hK0.le
      _ = K ^ (2 * D₂) := hKK.symm
  refine ⟨hK1', hK2.trans ?_, ?_, ?_, ?_, hsize⟩
  · rw [← mul_div_assoc, div_le_iff₀ hΛ0]
    nlinarith
  · rw [div_le_comm₀ hK0 hδ]
    exact hMδ.trans hK23
  · refine (hloss K ?_).2.1
    rw [div_le_iff₀ (by positivity)]
    have h1 : M ≤ B * K * Real.log M := (div_le_iff₀ hΛ0).1 hK1
    nlinarith [mul_pos hB0 hK0, mul_pos (mul_pos hB0 hK0) hΛ0]
  · have h1 := hsize 1 hK1'
    linarith

/-! ### The constants in the order of §33.7 -/

/-- The uniform estimates of §18.2 [re:uniform] at the low data `lo`, the order `k` and one value of
every constant: gap `1/8`, entrance gap `q_g/4`, low ceilings `C_ent/4`, form constants `4b` and
`B/4`, power `D_0 + C_F + 3`, range exponent `2D_2`. -/
def runEst_UnifAt (lo : LowPar) (k : ℕ) (H₁ τ α Hn An C1 Rs cp δj a0 AF N0 : ℝ) (S : ℕ → ℝ) :
    Prop :=
  ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
    (Ng tw : ℝ) (T : ℕ → ℝ) (rk : ℕ → ℕ) (cg : ℕ → Spatial.CellGrid l)
    (G0 : Spatial.CellGrid l) (m : ℂ) (A : Set (GridSpace (Site l) n Ωs)),
    R.OK → (∀ i, RunHyps (R.leg i) lo.gp lo.aH Ng N0 AF lo.pow) →
    (∀ i c, Measurable[gridPast (R.ret i)] fun ω => R.comp i c ω) →
    (∀ i ω, HopRange ((R.leg i).H0 ω) ((1 / (R.leg 0).γ) ^ (2 * lo.D₂))) →
    (∀ i, T i = gridTime (R.leg 0).g (R.ret i)) → T 0 = tw → C1 * (1 + tw) ≤ T 1 →
    (∀ i, 1 ≤ i → i < R.J → Rs * T i ≤ T (i + 1)) → Real.log (1 / (R.leg 0).γ) ≤ tw →
    T R.J ≤ pVol l / 100 → 1 / (R.leg 0).γ ≤ l →
    pVol l * (R.leg 0).γ ≤ cp →
    (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ ≤ δj →
    (∀ i, ((rk i : ℝ) + 1) * (R.leg 0).γ ≤ a0) →
    (∀ i c ω, c < R.nc i →
      OrdComp (R.comp i c ω) (R.supp i c ω) (rk i) ((1 / (R.leg 0).γ) ^ (2 * lo.D₂))) →
    (∀ i c c' ω, c < R.nc i → c' < R.nc i → c ≠ c' →
      Separated (R.supp i c ω) (R.supp i c' ω) (T (i + 1))) →
    (∀ i c ω, c < R.nc i → (R.acc i c ω ↔ ∀ x, InverseTests (R.datAt ω i (R.ret (i + 1)))
      (R.comp i c ω) (R.supp i c ω) x (Real.exp (5 * τ * T (i + 1)))
        (Real.exp (-(2 * τ * T (i + 1)))))) →
    (∀ i, (cg i).Comparable lo.κm lo.κp (Spatial.ellAt (1 / (R.leg 0).γ) (T i))) →
    MeasurableSet[gridPast (R.ret 0)] A →
    (∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw (1 / 4 * lo.qg) lo.Cent (Real.exp lo.Cent)
        lo.Cm 1 m lo.ρ₀ (1 / 8) (lo.b / (1 / 4)) (1 / 4 * lo.B) lo.κm lo.κp G0 {0, 60}
        (fun _ => 1 / 4 * lo.Cent) ∧
      EntranceHigh (R.datAt ω 0 (R.ret 0)) k H₁ G0 ∧
      ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8) →
    (∀ i, MeasurableSet[gridPast (R.ret i)] {ω | R.ret i - R.ret 0 ≤ R.uStop ω ∧
      ¬ RetGood R ω cg T α lo.gp.q Hn An k S m lo.ρ₀ lo.κm i}) ∧
    CondFail l (gridMeasure P) A {ω | ∃ i ∈ Finset.Icc 1 R.J, R.ret i - R.ret 0 ≤ R.uStop ω ∧
      ¬ RetGood R ω cg T α lo.gp.q Hn An k S m lo.ρ₀ lo.κm i} 75

/-- The hypotheses of a leg are monotone in the threshold `N₀`. -/
private theorem runEst_runHyps_mono {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 N0' AF D : ℝ}
    (h : RunHyps r gp aH Ng N0 AF D) (hN : N0' ≤ N0) : RunHyps r gp aH Ng N0' AF D := by
  obtain ⟨h1, h2, h3, h4, ⟨s1, s2, s3, s4, s5⟩, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, ⟨s1, s2, s3, hN.trans s4, s5⟩, h6, h7⟩

/-- The constants of the run in the order of §33.7: the thresholds of the uniform estimates of §18.2
[re:uniform] lie below the constants of the order, and the rows of the size `M` hold. -/
theorem runEst_constants' (lo : LowPar) (hlo : lo.OK) : InLow fun kt sl c _ pr _ M =>
    1 < pr.C₁ ∧ 1 < pr.Rs ∧ 0 < pr.cv ∧ pr.cv ≤ 1 / 8 ∧
    ∃ (S : ℕ → ℝ) (Hn An C1 Rs cp δj a0 δ : ℝ), (∀ j ≤ pr.k + 10, S j ≤ srcOf sl pr.H₁ j) ∧ Hn ≤
    pr.H₂ ∧
      An ≤ pr.H₂ ∧ 0 < C1 ∧ 62 * C1 ≤ pr.C₁ ∧ Rs ≤ pr.Rs ∧ pr.cv ≤ cp ∧ 0 < a0 ∧
      0 < δ ∧ δ ≤ 1 ∧ δ ≤ δj ∧ δ ≤ a0 / 2 ∧
      runEst_UnifAt (lo.warm kt c pr.H₂) pr.k pr.H₁ pr.τ pr.α Hn An C1 Rs cp δj a0 pr.AF pr.N0 S ∧
      1 ≤ M ∧ 1 ≤ Real.log M ∧ 2 ≤ pr.J M ∧
      Rs * levelTime pr.C₁ pr.Rs M (pr.J M) ≤ lastTime M ∧ Real.log M ≤ lastTime M ∧
      ∀ K p : ℝ, CenRange (lo.Cq + 1) M K p → 1 ≤ K ∧ K ≤ M ∧ 1 / K ≤ δ ∧
        ∑ j ∈ Finset.Icc 1 (pr.J M), cenRank (pr.τ / 200) pr.C₁ pr.Rs M j ≤ δ * K ∧
        M ^ lo.D₂ ≤ K ^ (2 * lo.D₂) ∧ ∀ U, U ≤ K → 2 * (M ^ lo.D₂ * U) ≤ K ^ (2 * lo.D₂) := by
  obtain ⟨hq, hJ1, hAc1, hκ0, hκ1, hκ2, hρ0, hρ1, hqg0, hqg1, -, hb0, hbB, -, -, hCq, -, -, hD₂,
    hCF, -, -, -, -, -⟩ := hlo
  have HV := runUnif_retGood_all' lo.gp.q ⟨by rw [hq]; norm_num, by rw [hq]; norm_num⟩ lo.aH
    lo.κm lo.κp lo.ρ₀ (2 * lo.D₂) lo.pow (1 / 4 * lo.qg) lo.Cent (Real.exp lo.Cent) lo.Cm 1
    (lo.b / (1 / 4)) (1 / 4 * lo.B) {0, 60} (fun _ => 1 / 4 * lo.Cent)
    (by unfold LowPar.pow; linarith) ⟨hκ0, hκ1, hκ2⟩ ⟨hρ0, by linarith⟩
    ⟨by linarith, by rw [hq]; linarith⟩ ⟨by positivity, by linarith⟩ (by simp) le_rfl
  unfold InLow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with kt hkt
  obtain ⟨Slo, hSlo, HV⟩ := HV kt
  filter_upwards [eventually_ge_atTop (∑ j ∈ Finset.range 31, 2 * Slo j)] with sl hsl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
  refine Eventually.of_forall fun cx => ?_
  obtain ⟨k₀, HU⟩ := HV c c hc
  unfold InOrder
  filter_upwards [eventually_ge_atTop k₀, eventually_ge_atTop 600] with k hk₀ hk
  obtain ⟨Hn, S, -, hSm, -, hS30, Cκ, hCκ, HU⟩ := HU k hk₀ hk
  filter_upwards [eventually_ge_atTop (S (k + 10))] with H₁ hH₁
  have hτ0 : (0 : ℝ) < min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15))) :=
    lt_min (by norm_num) (by positivity)
  filter_upwards [Ioc_mem_nhdsGT hτ0] with τ ⟨hτpos, hτle⟩
  filter_upwards [Ioc_mem_nhdsGT (div_pos hτpos (by positivity : (0 : ℝ) < 10 ^ 5))]
    with α ⟨hαpos, hαle⟩
  have hη : (Cκ + 1) * (1 / (800 * (Cκ + 1))) < 1 / 400 := by
    have e : (Cκ + 1) * (1 / (800 * (Cκ + 1))) = 1 / 800 := by
      field_simp
    rw [e]
    norm_num
  obtain ⟨C1, hC1, Rs', hRs', HU⟩ := HU τ hτpos hτle α hαpos hαle (1 / (800 * (Cκ + 1)))
    (by positivity) hη
  obtain ⟨An, -, HU⟩ := HU H₁
  filter_upwards [eventually_ge_atTop Hn, eventually_ge_atTop An, eventually_ge_atTop (1 : ℝ)]
    with H₂ hHn hAn hH₂
  obtain ⟨cp, δj, a0, hcp, hδj, ha0, AF0, HU⟩ := HU ⟨lo.gp.q, c, H₂, kt, c⟩ rfl rfl rfl rfl hH₂
  refine Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_ge_atTop (62 * C1), eventually_gt_atTop (1 : ℝ)] with C₁ hC₁ hC₁1
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop Rs', eventually_gt_atTop (1 : ℝ)] with Rs hRs hRs1
  refine Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ =>
    Eventually.of_forall fun H₃ e _ => ?_
  filter_upwards [Ioc_mem_nhdsGT (lt_min hcp (by norm_num : (0 : ℝ) < 1 / 8))]
    with cv ⟨hcv0, hcv⟩
  filter_upwards [eventually_ge_atTop AF0] with AF hAF
  obtain ⟨N0', HU⟩ := HU AF hAF
  filter_upwards [eventually_ge_atTop N0'] with N0 hN0
  have hmin : 0 < min (min δj (a0 / 2)) 1 := lt_min (lt_min hδj (by linarith)) one_pos
  filter_upwards [runEst_rows (B := lo.Cq + 1) (by linarith) hC₁1 hRs1 hD₂ hmin hRs'
    (div_pos hτpos (by norm_num : (0 : ℝ) < 200))] with M hM
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hM
  refine ⟨hC₁1, hRs1, hcv0, hcv.trans (min_le_right _ _), S, Hn, An, C1, Rs', cp, δj, a0, _,
    fun j hj => ?_, hHn, hAn, by linarith, hC₁, hRs, hcv.trans (min_le_left _ _),
    ha0, hmin, min_le_right _ _, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), ?_, h1, h2, h3, h4, h5, h6⟩
  · unfold srcOf
    split_ifs with h30
    · rw [hS30 j h30]
      exact (Finset.single_le_sum (f := fun j => 2 * Slo j)
        (fun i _ => by linarith [hSlo i]) (Finset.mem_range.2 (by omega))).trans hsl
    · exact (hSm hj).trans hH₁
  intro l _ n Ωs _ P _ R Ng tw T rk cg G0 m A hR hH
  exact HU l n Ωs P R Ng tw T rk cg G0 m A hR fun i => runEst_runHyps_mono (hH i) hN0

/-! ### The estimates at one central evolution -/

section Main

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e M : ℝ}

/-- The level times grow by the ratio `R_*`. -/
private theorem runEst_levelTime_succ (C₁ R M : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    levelTime C₁ R M (i + 1) = R * levelTime C₁ R M i := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  unfold levelTime
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

/-- The run estimates of §18.2 [re:uniform] at one central evolution, from the uniform estimates at
one value of every constant. -/
theorem runEst_host' (hok : h.OK lo pr e M) {S : ℕ → ℝ}
    {Hn An C1 Rs cp δj a0 δ : ℝ} (hC₁ : 1 < pr.C₁) (hRs1 : 1 < pr.Rs)
    (hcv8 : pr.cv ≤ 1 / 8) {sl : ℝ} (hS : ∀ j ≤ pr.k + 10, S j ≤ srcOf sl pr.H₁ j) (hHn : Hn ≤
    pr.H₂)
    (hAn : An ≤ pr.H₂) (hC1 : 0 < C1) (hC1C : 62 * C1 ≤ pr.C₁) (hRs : Rs ≤ pr.Rs)
    (hcv : pr.cv ≤ cp) (ha0 : 0 < a0) (hδ1 : δ ≤ 1) (hδj : δ ≤ δj) (hδa : δ ≤ a0 / 2)
    (hU : runEst_UnifAt lo pr.k pr.H₁ pr.τ pr.α Hn An C1 Rs cp δj a0 pr.AF pr.N0 S)
    (hM : 1 ≤ M) (hΛ : 1 ≤ Real.log M) (hJ : 2 ≤ pr.J M)
    (hlast : Rs * levelTime pr.C₁ pr.Rs M (pr.J M) ≤ lastTime M)
    (hΛT : Real.log M ≤ lastTime M)
    (hrow : ∀ K p : ℝ, CenRange (lo.Cq + 1) M K p → 1 ≤ K ∧ K ≤ M ∧ 1 / K ≤ δ ∧
        ∑ j ∈ Finset.Icc 1 (pr.J M), cenRank (pr.τ / 200) pr.C₁ pr.Rs M j ≤ δ * K ∧
        M ^ lo.D₂ ≤ K ^ (2 * lo.D₂) ∧ ∀ U, U ≤ K → 2 * (M ^ lo.D₂ * U) ≤ K ^ (2 * lo.D₂)) :
    h.μ {ω | ω ∈ h.warm ∧ ∃ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i ∧
      ¬ RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (srcOf sl pr.H₁) h.ms lo.ρ₀ lo.κm
        i} ≤ h.small := by
  classical
  have hM0 : 0 < M := by linarith
  obtain ⟨hK1, hKM, hKa, hsum, hKD, hKU⟩ := hrow _ _ hok.range.1
  set K := h.K M with hKdef
  have hK0 : 0 < K := by linarith
  have hγ : (h.R.leg 0).γ = 1 / K := hok.scale.2
  have hγK : 1 / (h.R.leg 0).γ = K := by rw [hγ, one_div_one_div]
  have hγ0 : 0 < (h.R.leg 0).γ := by rw [hγ]; positivity
  obtain ⟨hR, ⟨Ng, hH⟩, hcomp⟩ := And.intro hok.coh (And.intro hok.hyps hok.comp)
  have hRJ : h.R.J = pr.J M + 1 := hcomp.1
  have hd1 : 1 ≤ dPow M (5 / 100000) :=
    Real.one_le_rpow (Real.one_le_rpow hM (by norm_num)) (by norm_num)
  have hU0 : ∀ j, 0 ≤ cenU (pr.τ / 200) pr.C₁ pr.Rs M j := by
    intro j
    unfold cenU
    have h1 := (runEst_dPow_pos hM0 (-(6 / 10000))).le
    have h2 := (runEst_dPow_pos hM0 (-(6 / 100000))).le
    split_ifs <;> positivity
  have hr0 : ∀ j, 0 ≤ cenRank (pr.τ / 200) pr.C₁ pr.Rs M j := fun j =>
    mul_nonneg (zero_le_one.trans hd1) (hU0 j)
  have hrj : ∀ j, 1 ≤ j → j ≤ pr.J M →
      cenRank (pr.τ / 200) pr.C₁ pr.Rs M j ≤ δ * K := fun j h1 h2 =>
    (Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_Icc.2 ⟨h1, h2⟩)).trans hsum
  have hUK : ∀ j, 1 ≤ j → j ≤ pr.J M → cenU (pr.τ / 200) pr.C₁ pr.Rs M j ≤ K := fun j h1 h2 =>
    (le_mul_of_one_le_left (hU0 j) hd1).trans ((hrj j h1 h2).trans
      (mul_le_of_le_one_left hK0.le hδ1))
  -- the ranks of the legs
  obtain ⟨rk, hrk⟩ : ∃ rk : ℕ → ℕ, rk = fun i =>
      if i < pr.J M then ⌊cenRank (pr.τ / 200) pr.C₁ pr.Rs M (i + 1)⌋₊ else 0 := ⟨_, rfl⟩
  have hrkle : ∀ i, i < pr.J M → (rk i : ℝ) ≤ cenRank (pr.τ / 200) pr.C₁ pr.Rs M (i + 1) := by
    intro i hi
    simp only [hrk, hi, ite_true]
    exact Nat.floor_le (hr0 _)
  have hrkJ : ∀ i, pr.J M ≤ i → rk i = 0 := fun i hi => by simp [hrk, not_lt.2 hi]
  -- the tested set of an index of the range
  have hidx : ∀ i c, c < h.R.nc i → i < pr.J M ∧ ∃ P : Finset (TileIndex h.N₁ h.N₂),
      ((Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂))) P : ℕ) = c ∧ ∀ ω,
      h.R.comp i c ω = (if (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P then
        (h.rs ω).Δ P else 0) ∧
      h.R.supp i c ω = (if (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P then
        (h.rs ω).supp P else ∅) ∧
      (h.R.acc i c ω ↔ ∀ x, InverseTests (h.R.datAt ω i (h.R.ret (i + 1))) (h.R.comp i c ω)
        (h.R.supp i c ω) x (Real.exp (5 * pr.τ * tN h.R (i + 1)))
          (Real.exp (-(2 * pr.τ * tN h.R (i + 1))))) := by
    intro i c hc
    obtain ⟨hi, P, rfl⟩ := runEst_index hcomp hc
    exact ⟨hi, P, rfl, fun ω => (hcomp.2.2 (i + 1) (Nat.succ_pos i) hi).2 P ω⟩
  have hcut : ∀ i c ω, c < h.R.nc i → (runEst_cut h.R).comp i c ω = h.R.comp i c ω :=
    fun i c ω hc => ite_eq_left hc
  have htN : ∀ j, 1 ≤ j → j ≤ pr.J M → tN h.R j = levelTime pr.C₁ pr.Rs M j := hok.nodes.1
  have hT1 : tN h.R 1 = pr.C₁ * Real.log M := by
    rw [htN 1 le_rfl (by omega)]
    simp [levelTime]
  have hlev0 : ∀ i, 0 ≤ levelTime pr.C₁ pr.Rs M i := by
    intro i
    unfold levelTime
    have h1 : 0 < pr.C₁ := by linarith
    have h2 : 0 < pr.Rs := by linarith
    have h3 : 0 < Real.log M := by linarith
    positivity
  have hL1 : (1 : ℝ) ≤ h.L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne h.L)
  have hKL : K ≤ h.L := by
    have h1 : Real.log K ≤ Real.log M := Real.log_le_log hK0 hKM
    have h2 := hok.vol.2
    unfold pVol at h2
    rw [Real.log_pow] at h2
    push_cast at h2
    exact (Real.log_le_log_iff hK0 (by linarith)).1 (by linarith)
  have hest := hU h.L h.n h.Ωs h.P (runEst_cut h.R) Ng (tN h.R 0) (tN h.R) rk h.cg h.G0 h.ms h.warm
    (runEst_cut_ok hR) hH (runEst_comp_meas hR hok.warmData.1 hcomp)
    (fun i ω => by
      change HopRange ((h.R.leg i).H0 ω) ((1 / (h.R.leg 0).γ) ^ (2 * lo.D₂))
      rw [hγK]
      exact hok.hop i ω)
    (fun _ => rfl) rfl
    (by
      rw [hT1]
      have h1 := hok.start.2
      have h2 : C1 * (1 + tN h.R 0) ≤ C1 * (62 * Real.log M) :=
        mul_le_mul_of_nonneg_left (by linarith) hC1.le
      have h3 := mul_le_mul_of_nonneg_right hC1C (by linarith : 0 ≤ Real.log M)
      linarith)
    (fun i hi hiJ => by
      change i < h.R.J at hiJ
      rw [hRJ] at hiJ
      rcases (Nat.lt_succ_iff.1 hiJ).eq_or_lt with rfl | hi2
      · rw [htN _ hi le_rfl, hok.nodes.2.1]
        exact hlast
      · rw [htN _ hi hi2.le, htN _ (by omega) hi2, runEst_levelTime_succ _ _ _ hi]
        exact mul_le_mul_of_nonneg_right hRs (hlev0 i))
    (by
      change Real.log (1 / (h.R.leg 0).γ) ≤ _
      rw [hγK]
      exact (Real.log_le_log hK0 hKM).trans hok.start.1)
    (by
      change tN h.R h.R.J ≤ _
      rw [hRJ, hok.nodes.2.1]
      linarith [hok.vol.2])
    (by
      change 1 / (h.R.leg 0).γ ≤ _
      rw [hγK]
      exact hKL)
    (by
      change pVol h.L * (h.R.leg 0).γ ≤ cp
      rw [hγ, mul_one_div, div_le_iff₀ hK0]
      exact hok.vol.1.trans (mul_le_mul_of_nonneg_right hcv hK0.le))
    (by
      change (∑ i ∈ Finset.range h.R.J, (rk i : ℝ)) * (h.R.leg 0).γ ≤ δj
      rw [hγ, mul_one_div, div_le_iff₀ hK0, hRJ, Finset.sum_range_succ, hrkJ _ le_rfl,
        Nat.cast_zero, add_zero]
      refine ((Finset.sum_le_sum fun i hi => hrkle i (Finset.mem_range.1 hi)).trans ?_).trans
        (mul_le_mul_of_nonneg_right hδj hK0.le)
      refine le_trans (le_of_eq ?_) hsum
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j => cenRank (pr.τ / 200) pr.C₁ pr.Rs M j)
        0 (pr.J M) 1]
      rfl)
    (fun i => by
      change ((rk i : ℝ) + 1) * (h.R.leg 0).γ ≤ a0
      rw [hγ, mul_one_div, add_div]
      have h1 : (rk i : ℝ) / K ≤ a0 / 2 := by
        rw [div_le_iff₀ hK0]
        by_cases hi : i < pr.J M
        · exact ((hrkle i hi).trans (hrj _ (Nat.succ_pos i) hi)).trans
            (mul_le_mul_of_nonneg_right hδa hK0.le)
        · rw [hrkJ i (not_lt.1 hi), Nat.cast_zero]
          positivity
      linarith)
    (fun i c ω hc => by
      change OrdComp ((runEst_cut h.R).comp i c ω) (h.R.supp i c ω) (rk i)
        ((1 / (h.R.leg 0).γ) ^ (2 * lo.D₂))
      obtain ⟨hi, P, -, hP⟩ := hidx i c hc
      obtain ⟨h1, h2, -⟩ := hP ω
      rw [hcut i c ω hc, h1, h2, hγK]
      have hKp : 0 ≤ K ^ (2 * lo.D₂) := Real.rpow_nonneg hK0.le _
      by_cases he : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P
      · simp only [he, ite_true]
        have h3 := runEst_ordComp (hok.resid ω) hM (he.2.1 hi) he.2.2 hKD
          (hKU _ (hUK (i + 1) (Nat.succ_pos i) hi))
        have h4 : rk i = ⌊dPow M (5 / 100000) * (h.gd pr M ω).U (i + 1)⌋₊ := by
          simp only [hrk, hi, ite_true]
          rfl
        rw [h4]
        exact h3
      · simp only [he, ite_false]
        refine ⟨⟨fun _ _ _ => rfl, ⟨isHermitian_zero, fun _ _ => rfl⟩, 0, le_rfl, fun x => ?_, ?_⟩,
          ⟨fun _ _ _ => rfl, fun x => ?_⟩, ?_⟩
        · simp
        · simpa using hKp
        · simpa using hKp
        · rw [Matrix.rank_zero]
          exact Nat.zero_le _)
    (fun i c c' ω hc hc' hcc => by
      change Separated (h.R.supp i c ω) (h.R.supp i c' ω) (tN h.R (i + 1))
      obtain ⟨hi, P, hPc, hP⟩ := hidx i c hc
      obtain ⟨-, P', hPc', hP'⟩ := hidx i c' hc'
      rw [(hP ω).2.1, (hP' ω).2.1]
      by_cases he : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P
      · by_cases he' : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P'
        · simp only [he, he', ite_true]
          refine runEst_separated hok hM hΛ (by linarith) (Nat.succ_pos i) hi he he' ?_
          rintro rfl
          exact hcc (hPc.symm.trans hPc')
        · simp only [he', ite_false]
          intro x _ z hz
          exact absurd hz (Finset.notMem_empty z)
      · simp only [he, ite_false]
        intro x hx
        exact absurd hx (Finset.notMem_empty x))
    (fun i c ω hc => by
      obtain ⟨-, P, -, hP⟩ := hidx i c hc
      have h1 := (hP ω).2.2
      rw [hcut i c ω hc]
      exact h1)
    (fun i => by
      change (h.cg i).Comparable lo.κm lo.κp (Spatial.ellAt (1 / (h.R.leg 0).γ) (tN h.R i))
      rw [hγK]
      exact (hok.cells i).1)
    hok.warmData.2.2
    (fun ω hω => by
      obtain ⟨⟨a1, a2, ⟨a3, a4, a5⟩, a6⟩, b1, b2, -⟩ := hok.entrance ω hω
      refine ⟨⟨a1, a2, ⟨a3, a4, fun x₀ y₀ R hR' => (a5 x₀ y₀ R hR').trans ?_⟩, a6⟩, b1,
        fun x => (b2 x).trans hcv8⟩
      exact mul_le_mul_of_nonneg_right (by linarith [hcv8]) (Nat.cast_nonneg R))
  have hest2 := hest.2
  unfold CondFail at hest2
  have hprob : h.μ h.warm ≤ 1 := by
    have : IsProbabilityMeasure (gridMeasure (ι := Site h.L) h.P) := by
      unfold gridMeasure stdGauss
      infer_instance
    exact prob_le_one (μ := gridMeasure (ι := Site h.L) h.P)
  have hL2 : (1 : ℝ) ≤ (h.L : ℝ) ^ 2 := one_le_pow₀ hL1
  refine (measure_mono ?_).trans (hest2.trans ?_)
  · rintro ω ⟨hω, i, hi, hr, hbad⟩
    refine ⟨hω, i, ?_, hr, fun hG => hbad ?_⟩
    · change i ∈ Finset.Icc 1 h.R.J
      rw [hRJ]
      exact hi
    · refine runEst_good_mono ?_ hHn hAn hS hG
      rw [(hR.2.2.1 (i - 1)).2.1]
      exact hγ0
  · refine (mul_le_of_le_one_right zero_le hprob).trans (ENNReal.ofReal_le_ofReal ?_)
    exact Real.rpow_le_rpow_of_exponent_le hL2 (by norm_num)

/-- The estimates with the low source ceilings give those with the ceiling `H₁`. -/
theorem retGood_of_low {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {R : LegRun L n Ωs} {ω : GridSpace (Site L) n Ωs}
    {cg : ℕ → Spatial.CellGrid L} {T : ℕ → ℝ} {α q Hn An sl H₁ : ℝ} {k : ℕ} {m : ℂ} {ρ₀ κm : ℝ}
    {i : ℕ} (hs : sl ≤ H₁) (h : RetGood R ω cg T α q Hn An k (srcOf sl H₁) m ρ₀ κm i) :
    RetGood R ω cg T α q Hn An k (fun _ => H₁) m ρ₀ κm i := by
  have hS : ∀ j ≤ k + 10, srcOf sl H₁ j ≤ (fun _ => H₁) j := fun j _ => by
    unfold srcOf
    split_ifs
    · exact hs
    · exact le_rfl
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h
  refine ⟨⟨h1, h2, h3, fun c hc x => ?_⟩, h5, fun x => ?_⟩
  · have h7 := h4 c hc x
    exact runEst_source_mono h7 hS
  · have h7 := h6 x
    exact runEst_source_mono h7 hS

end Main

/-- The run estimates at every reached return, with the source ceiling `sl` through order 30. -/
theorem inner_run_low (lo : LowPar) (hlo : lo.OK) : ForHosts' lo fun lo pr _ M h =>
    h.μ {ω | ω ∈ h.warm ∧ ∃ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i ∧
      ¬ RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (srcOf lo.Sl pr.H₁) h.ms lo.ρ₀
        lo.κm i} ≤ h.small := by
  refine (runEst_constants' lo hlo).mono fun kt sl c cx pr e M hp h hok => ?_
  obtain ⟨hC₁, hRs1, -, hcv8, S, Hn, An, C1, Rs, cp, δj, a0, δ, hS, hHn, hAn, hC1, hC1C, hRs, hcv,
    ha0, -, hδ1, hδj, hδa, hU, hM, hΛ, hJ, hlast, hΛT, hrow⟩ := hp
  exact runEst_host' hok hC₁ hRs1 hcv8 hS hHn hAn hC1 hC1C hRs hcv ha0 hδ1 hδj hδa hU hM
    hΛ hJ hlast hΛT hrow

/-- In the new order `sl ≤ H₁`. -/
theorem inLow_sl : InLow fun _ sl _ _ pr _ _ => sl ≤ pr.H₁ := by
  unfold InLow
  refine Eventually.of_forall fun kt => Eventually.of_forall fun sl => Eventually.of_forall fun c =>
    Eventually.of_forall fun cx => ?_
  unfold InOrder
  refine Eventually.of_forall fun k => ?_
  filter_upwards [eventually_ge_atTop sl] with H₁ h1
  exact Eventually.of_forall fun τ => Eventually.of_forall fun α => Eventually.of_forall fun H₂ =>
    Eventually.of_forall fun Hs => Eventually.of_forall fun C₁ => Eventually.of_forall fun D₁ =>
    Eventually.of_forall fun Rs => Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ =>
    Eventually.of_forall fun H₃ => fun e _ => Eventually.of_forall fun cv =>
    Eventually.of_forall fun AF => Eventually.of_forall fun N0 => Eventually.of_forall fun M => h1

/-- The run estimates of §18.2 [re:uniform] at every reached return. -/
theorem inner_run' (lo : LowPar) (hlo : lo.OK) : ForHosts' lo fun lo pr _ M h =>
    h.μ {ω | ω ∈ h.warm ∧ ∃ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i ∧
      ¬ RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀ lo.κm
        i} ≤ h.small := by
  refine (InLow.and (inner_run_low lo hlo) inLow_sl).mono fun kt sl c cx pr e M H h hok => ?_
  refine (measure_mono ?_).trans (H.1 h hok)
  rintro ω ⟨w, i, hi, hr, hn⟩
  exact ⟨w, i, hi, hr, fun hg => hn (retGood_of_low H.2 hg)⟩

end Anderson2D.Inner
