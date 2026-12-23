module

public import Anderson2D.Inner.Host
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Inner.LastTracks
public import Anderson2D.Inner.RunEst
public import Anderson2D.Inner.LegExit
public import Anderson2D.Inner.LegOrder
public import Anderson2D.Inner.HostAdapter
public import Anderson2D.Legs.LastEntry
public import Anderson2D.Unif.RestartSitePairs
public import Anderson2D.Unif.Envelope
public import Anderson2D.Unif.UnifLegEntries
public import Anderson2D.Unif.RestartEntry
public import Anderson2D.Unif.UnifLegGood
public import Anderson2D.Growth.Plateau
public import Anderson2D.Growth.Jump
public import Anderson2D.Return.Locality
public import Anderson2D.Flow.HighImprove
public import Anderson2D.Spatial.EmpiricalLineRun

/-!
# The entries at the last time

The entry logarithms and the node bounds of §32 on every leg, and (33.9) [inner:entry].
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
/-! ### The run with zero components outside the index range -/

section Cut

variable {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The accepted changes read only the components of the index range. -/
private theorem lastEntries_cut_ok {R : LegRun L n Ωs} (hR : R.OK) : (runEst_cut R).OK := by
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

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The accepted changes of the run with zero components outside the index range are those of the
run. -/
private theorem lastEntries_cut_Δ (R : LegRun L n Ωs) (i : ℕ) (ω : GridSpace (Site L) n Ωs) :
    (runEst_cut R).Δacc i ω = R.Δacc i ω := by
  classical
  unfold LegRun.Δacc
  exact Finset.sum_congr rfl fun c hc => ite_eq_left (Finset.mem_range.1 (Finset.mem_filter.1 hc).1)

end Cut

/-! ### Measurability of a choice among finitely many events -/

/-- An event which for each value of a finite measurable function is a measurable event. -/
private theorem lastEntries_fin_meas {Ω β : Type*} [MeasurableSpace Ω] [Finite β] {f : Ω → β}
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
private theorem lastEntries_finset_meas {Ω β : Type*} [MeasurableSpace Ω] [Finite β]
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
private theorem lastEntries_act_eq {ω ω₀ : h.Ω}
    (hm : (h.gd pr M ω).marked = (h.gd pr M ω₀).marked) (j : ℕ) :
    (h.gd pr M ω).act j = (h.gd pr M ω₀).act j := by
  ext x y
  change (_ ∨ (_ ∧ x ∈ (h.gd pr M ω).marked ∧ y ∈ (h.gd pr M ω).marked)) ↔
    (_ ∨ (_ ∧ x ∈ (h.gd pr M ω₀).marked ∧ y ∈ (h.gd pr M ω₀).marked))
  rw [hm]
  rfl

/-- On a tested component the tests are the acceptance. -/
private theorem lastEntries_fail_iff (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) {j : ℕ}
    (hj : 1 ≤ j) (hjJ : j ≤ pr.J M) {ω : h.Ω} {P : Finset (TileIndex h.N₁ h.N₂)}
    (hP : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P) :
    failR h.R h.rs pr.τ ω j P ↔ ¬ h.R.acc (j - 1) (Fintype.equivFin _ P) ω := by
  obtain ⟨h1, h2, h3⟩ := (hc.2.2 j hj hjJ).2 P ω
  simp only [hP, ite_true] at h1 h2
  rw [h3, h1, h2]
  rfl

/-- The marked set is a function of the history at the start. -/
private theorem lastEntries_marked_meas (hw : WarmData (h.R.ret 0) h.rs) (X) :
    MeasurableSet[gridPast (h.R.ret 0)] {ω | (h.gd pr M ω).marked = X} := by
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  exact staticSel_meas h.Gs (fun j => (Real.log M)⁻¹ ^ 2 * cenU (pr.τ / 200) pr.C₁ pr.Rs M j)
    (fun ω A => (h.rs ω).B A) (fun A => (hw A).1) (pr.J M) X

/-- The weight of a set at most a threshold is an event of the start. -/
private theorem lastEntries_wt_meas (hw : WarmData (h.R.ret 0) h.rs) (P) (U : ℝ) :
    MeasurableSet[gridPast (h.R.ret 0)] {ω | (h.gd pr M ω).wt P ≤ U} := by
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  exact measurableSet_le (Finset.measurable_sum _ fun A _ => (hw A).1) measurable_const

/-- The pair of the marked set and the outstanding set. -/
private theorem lastEntries_pair_meas {m : MeasurableSpace h.Ω} (hm : ∀ X, MeasurableSet[m]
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
private theorem lastEntries_out_meas (hR : h.R.OK) (hw : WarmData (h.R.ret 0) h.rs)
    (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) {i : ℕ} (hi : i ≤ pr.J M) :
    ∀ X, MeasurableSet[gridPast (h.R.ret i)] {ω | h.out pr M ω i = X} := by
  classical
  induction i with
  | zero =>
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
    refine lastEntries_finset_meas fun A => ?_
    have e : {ω | A ∈ h.out pr M ω 0} = {ω | 0 < (h.rs ω).B A} := by
      ext ω
      exact GraphData.graphs_mem_out_zero _ _
    rw [e]
    exact measurableSet_lt measurable_const (hw A).1
  | succ i ih =>
    have h01 : h.R.ret i ≤ h.R.ret (i + 1) := hR.1.monotone (Nat.le_succ i)
    have h00 : h.R.ret 0 ≤ h.R.ret (i + 1) := hR.1.monotone (Nat.zero_le _)
    have hmk := fun X => gridPast_mono h00 _ (lastEntries_marked_meas (pr := pr) (M := M) hw X)
    have hou := fun X => gridPast_mono h01 _ (ih (by omega) X)
    have hwt := fun P U => gridPast_mono h00 _ (lastEntries_wt_meas (pr := pr) (M := M) hw P U)
    have hacc := fun c => (hR.2.2.2.1 i c).2
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret (i + 1))
    refine lastEntries_finset_meas fun A =>
      lastEntries_fin_meas (lastEntries_pair_meas hmk hou) fun ω₀ => ?_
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
      rw [h1, lastEntries_act_eq h1, show (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i =
        h.out pr M ω₀ i from h2] at h3
      exact h3
    refine ⟨{ω | (h.gd pr M ω).wt P ≤ (h.gd pr M ω₀).U (i + 1)}ᶜ ∪
      {ω | h.R.acc i (Fintype.equivFin _ P) ω}ᶜ, (hwt P _).compl.union (hacc _).compl,
      fun ω hω => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hω
    replace h1 : (h.gd pr M ω).marked = (h.gd pr M ω₀).marked := h1
    replace h2 : (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i = h.out pr M ω₀ i := h2
    have hP : compOf ((h.gd pr M ω).act (i + 1)) ((h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i) A =
        P := by rw [lastEntries_act_eq h1, h2]
    have hlight : (h.gd pr M ω).Light (i + 1) P ↔
        (h.gd pr M ω).wt P ≤ (h.gd pr M ω₀).U (i + 1) :=
      ⟨fun hl => hl.2, fun hl => ⟨fun _ => by rw [h1]; exact hmP, hl⟩⟩
    have helig : (h.gd pr M ω).Light (i + 1) P →
        (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P := fun hl =>
      ⟨graphs_mem_comps.2 ⟨A, by rw [Nat.add_sub_cancel, h2]; exact hA, hP⟩, hl⟩
    have hfail := fun hl => lastEntries_fail_iff hc (Nat.succ_pos i) hi (helig hl)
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
private theorem lastEntries_elig_meas (hR : h.R.OK) (hw : WarmData (h.R.ret 0) h.rs)
    (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) {i : ℕ} (hi : i < pr.J M)
    (P : Finset (TileIndex h.N₁ h.N₂)) :
    MeasurableSet[gridPast (h.R.ret i)]
      {ω | (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P} := by
  have h00 : h.R.ret 0 ≤ h.R.ret i := hR.1.monotone (Nat.zero_le _)
  have hmk := fun X => gridPast_mono h00 _ (lastEntries_marked_meas (pr := pr) (M := M) hw X)
  have hou := lastEntries_out_meas hR hw hc hi.le
  have hwt := fun P U => gridPast_mono h00 _ (lastEntries_wt_meas (pr := pr) (M := M) hw P U)
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret i)
  refine lastEntries_fin_meas (lastEntries_pair_meas hmk hou) fun ω₀ => ?_
  by_cases hP : P ∈ comps ((h.gd pr M ω₀).act (i + 1)) (h.out pr M ω₀ i) ∧
      ∀ x ∈ P, x ∉ (h.gd pr M ω₀).marked
  · refine ⟨{ω | (h.gd pr M ω).wt P ≤ (h.gd pr M ω₀).U (i + 1)}, hwt P _, fun ω hω => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hω
    replace h1 : (h.gd pr M ω).marked = (h.gd pr M ω₀).marked := h1
    replace h2 : (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i = h.out pr M ω₀ i := h2
    refine ⟨fun hE => hE.2.2, fun hU => ⟨?_, fun _ => by rw [h1]; exact hP.2, hU⟩⟩
    rw [Nat.add_sub_cancel, h2, lastEntries_act_eq h1]
    exact hP.1
  · refine ⟨∅, MeasurableSet.empty, fun ω hω => ⟨fun hE => absurd ?_ hP, fun h3 =>
      absurd h3 (Set.notMem_empty _)⟩⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hω
    replace h1 : (h.gd pr M ω).marked = (h.gd pr M ω₀).marked := h1
    replace h2 : (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i = h.out pr M ω₀ i := h2
    obtain ⟨hE1, hE2, -⟩ := hE
    rw [Nat.add_sub_cancel, h2, lastEntries_act_eq h1] at hE1
    exact ⟨hE1, by rw [← h1]; exact hE2 hi⟩

/-- The change of a set of supertiles is a function of the history at the start. -/
private theorem lastEntries_Δ_meas (hw : WarmData (h.R.ret 0) h.rs)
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
private theorem lastEntries_index (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) {i c : ℕ}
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
private theorem lastEntries_comp_meas (hR : h.R.OK) (hw : WarmData (h.R.ret 0) h.rs)
    (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) (i c : ℕ) :
    Measurable[gridPast (h.R.ret i)] fun ω => (runEst_cut h.R).comp i c ω := by
  classical
  change Measurable[gridPast (h.R.ret i)] fun ω => if c < h.R.nc i then h.R.comp i c ω else 0
  by_cases hci : c < h.R.nc i
  swap
  · simp only [hci, ite_false]
    exact measurable_const
  obtain ⟨hi, P, rfl⟩ := lastEntries_index hc hci
  have h00 : h.R.ret 0 ≤ h.R.ret i := hR.1.monotone (Nat.zero_le _)
  have h1 := lastEntries_elig_meas hR hw hc hi P
  have h2 := (lastEntries_Δ_meas hw P).mono (gridPast_mono h00) le_rfl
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
private theorem lastEntries_opNorm (A : Matrix (Site L) (Site L) ℂ) : OpNormLe A ‖A‖ := by
  intro v
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-- The rank of a finite sum is at most the sum of the ranks. -/
private theorem lastEntries_rank_sum {α : Type*} (P : Finset α)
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
private theorem lastEntries_ordComp {D₂ M K U Kp : ℝ} {tile : Site L → TileIndex N₁ N₂}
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
    refine (Nat.cast_le.2 (lastEntries_rank_sum P r.lr)).trans ?_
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
  refine ⟨⟨hentry, hsym, ‖r.Δ P‖, norm_nonneg _, lastEntries_opNorm _, by linarith⟩,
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
private theorem lastEntries_separated (hok : h.OK lo pr e M) (hM : 1 ≤ M) (hΛ : 1 ≤ Real.log M)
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
private theorem lastEntries_dPow_pos {M : ℝ} (hM : 0 < M) (x : ℝ) : 0 < dPow M x :=
  Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hM _) _

/-- `D^x → ∞` for `x > 0`. -/
private theorem lastEntries_dPow_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun M => dPow M x) atTop atTop :=
  (tendsto_rpow_atTop hx).comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000))

/-- The rows of the premises that are eventual in `M`: the levels, the last ratio `T/T_J`, the
size of `K`, the sum of the ranks, and the polynomial sizes. -/
private theorem lastEntries_rows {B C₁ Rs D₂ δ Rm ε : ℝ} (hB : 1 ≤ B) (hC₁ : 1 < C₁) (hRs : 1 < Rs)
    (hD₂ : 10 ≤ D₂) (hδ : 0 < δ) (hRm : 1 ≤ Rm) (hε : 0 < ε) :
    ∀ᶠ M in atTop, 1 ≤ M ∧ 1 ≤ Real.log M ∧ 2 ≤ cenJ C₁ Rs M ∧
      Rm * levelTime C₁ Rs M (cenJ C₁ Rs M) ≤ lastTime M ∧ Real.log M ≤ lastTime M ∧
      ∀ K p : ℝ, CenRange B M K p → 1 ≤ K ∧ K ≤ M ∧ 1 / K ≤ δ ∧
        ∑ j ∈ Finset.Icc 1 (cenJ C₁ Rs M), cenRank ε C₁ Rs M j ≤ δ * K ∧
        M ^ D₂ ≤ K ^ (2 * D₂) ∧ ∀ U, U ≤ K → 2 * (M ^ D₂ * U) ≤ K ^ (2 * D₂) := by
  have hB0 : 0 < B := by linarith
  filter_upwards [eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop B,
    cen_schedule_eventually hε (by linarith : 0 < C₁) hRs,
    (lastEntries_dPow_tendsto (by norm_num : (0 : ℝ) < 126 / 100000)).eventually_ge_atTop (Rm * Rs),
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).bound (one_div_pos.2 hB0),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).eventually_ge_atTop (1 / δ),
    cen_loss_rows hε hC₁ hRs hB0 hδ]
    with M hM2 hΛB hsch hdP hlog hMδ hloss
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hΛ : 1 ≤ Real.log M := hB.trans hΛB
  have hΛ0 : 0 < Real.log M := by linarith
  obtain ⟨hJ, -, -, -, hlast, -⟩ := hsch
  have hT0 : 0 < lastTime M := mul_pos hM0 (lastEntries_dPow_pos hM0 _)
  have hTJ : Rm * levelTime C₁ Rs M (cenJ C₁ Rs M) ≤ lastTime M := by
    rw [div_lt_iff₀ hT0] at hlast
    have hd := lastEntries_dPow_pos hM0 (126 / 100000)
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


/-! ### The premises of the estimates along the central evolution -/

/-- The data of a run of §18.2 [re:uniform] that do not depend on the guard: coherence, adapted
components, hop range `K^{2D_2}`, the level times and their ratios, the size rows, the ordered
separated components with ranks `rk`, their acceptance by the tests, comparable grids and the warm
entrance with low constants of (23.4) [re:data]. -/
def lastEntries_Premises (lo : LowPar) (H₁ τ C1 Rs cp δj a0 : ℝ) (k : ℕ)
    {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (R : LegRun l n Ωs) (tw : ℝ)
    (T : ℕ → ℝ) (rk : ℕ → ℕ) (cg : ℕ → Spatial.CellGrid l) (G0 : Spatial.CellGrid l) (m : ℂ)
    (A : Set (GridSpace (Site l) n Ωs)) : Prop :=
  R.OK ∧
  (∀ i c, Measurable[gridPast (R.ret i)] fun ω => R.comp i c ω) ∧
  (∀ i ω, HopRange ((R.leg i).H0 ω) ((1 / (R.leg 0).γ) ^ (2 * lo.D₂))) ∧
  (∀ i, T i = gridTime (R.leg 0).g (R.ret i)) ∧ T 0 = tw ∧ C1 * (1 + tw) ≤ T 1 ∧
  (∀ i, 1 ≤ i → i < R.J → Rs * T i ≤ T (i + 1)) ∧ Real.log (1 / (R.leg 0).γ) ≤ tw ∧
  T R.J ≤ pVol l / 100 ∧ 1 / (R.leg 0).γ ≤ l ∧ pVol l * (R.leg 0).γ ≤ cp ∧
  (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ ≤ δj ∧
  (∀ i, ((rk i : ℝ) + 1) * (R.leg 0).γ ≤ a0) ∧
  (∀ i c ω, c < R.nc i →
    OrdComp (R.comp i c ω) (R.supp i c ω) (rk i) ((1 / (R.leg 0).γ) ^ (2 * lo.D₂))) ∧
  (∀ i c c' ω, c < R.nc i → c' < R.nc i → c ≠ c' →
    Separated (R.supp i c ω) (R.supp i c' ω) (T (i + 1))) ∧
  (∀ i c ω, c < R.nc i → (R.acc i c ω ↔ ∀ x, InverseTests (R.datAt ω i (R.ret (i + 1)))
    (R.comp i c ω) (R.supp i c ω) x (Real.exp (5 * τ * T (i + 1)))
      (Real.exp (-(2 * τ * T (i + 1)))))) ∧
  (∀ i, (cg i).Comparable lo.κm lo.κp (Spatial.ellAt (1 / (R.leg 0).γ) (T i))) ∧
  MeasurableSet[gridPast (R.ret 0)] A ∧
  (∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw (1 / 4 * lo.qg) lo.Cent (Real.exp lo.Cent)
      lo.Cm 1 m lo.ρ₀ (1 / 8) (lo.b / (1 / 4)) (1 / 4 * lo.B) lo.κm lo.κp G0 {0, 60}
      (fun _ => 1 / 4 * lo.Cent) ∧
    EntranceHigh (R.datAt ω 0 (R.ret 0)) k H₁ G0 ∧
    ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8)

section Prem

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e M : ℝ}

/-- The level times grow by the ratio `R_*`. -/
private theorem lastEntries_levelTime_succ (C₁ R M : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    levelTime C₁ R M (i + 1) = R * levelTime C₁ R M i := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  unfold levelTime
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

/-- The premises of the estimates of §18.2 [re:uniform] at one central evolution, for the run with
zero components outside the index range and the ranks of §33.7. -/
private theorem lastEntries_host_premises (hok : h.OK lo pr e M) {C1 Rs cp δj a0 δ : ℝ}
    (hC₁ : 1 < pr.C₁) (hRs1 : 1 < pr.Rs) (hcv8 : pr.cv ≤ 1 / 8) (hC1 : 0 < C1)
    (hC1C : 62 * C1 ≤ pr.C₁) (hRs : Rs ≤ pr.Rs) (hcv : pr.cv ≤ cp) (ha0 : 0 < a0)
    (hδ1 : δ ≤ 1) (hδj : δ ≤ δj) (hδa : δ ≤ a0 / 2) (hM : 1 ≤ M) (hΛ : 1 ≤ Real.log M)
    (hJ : 2 ≤ pr.J M) (hlast : Rs * levelTime pr.C₁ pr.Rs M (pr.J M) ≤ lastTime M)
    (hΛT : Real.log M ≤ lastTime M)
    (hrow : ∀ K p : ℝ, CenRange (lo.Cq + 1) M K p → 1 ≤ K ∧ K ≤ M ∧ 1 / K ≤ δ ∧
        ∑ j ∈ Finset.Icc 1 (pr.J M), cenRank (pr.τ / 200) pr.C₁ pr.Rs M j ≤ δ * K ∧
        M ^ lo.D₂ ≤ K ^ (2 * lo.D₂) ∧ ∀ U, U ≤ K → 2 * (M ^ lo.D₂ * U) ≤ K ^ (2 * lo.D₂)) :
    ∃ rk : ℕ → ℕ, lastEntries_Premises lo pr.H₁ pr.τ C1 Rs cp δj a0 pr.k (runEst_cut h.R)
      (tN h.R 0) (tN h.R) rk h.cg h.G0 h.ms h.warm := by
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
    have h1 := (lastEntries_dPow_pos hM0 (-(6 / 10000))).le
    have h2 := (lastEntries_dPow_pos hM0 (-(6 / 100000))).le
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
    obtain ⟨hi, P, rfl⟩ := lastEntries_index hcomp hc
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
  refine ⟨rk, (lastEntries_cut_ok hR),
    (lastEntries_comp_meas hR hok.warmData.1 hcomp),
    (fun i ω => by
      change HopRange ((h.R.leg i).H0 ω) ((1 / (h.R.leg 0).γ) ^ (2 * lo.D₂))
      rw [hγK]
      exact hok.hop i ω),
    (fun _ => rfl),
    rfl,
    (by
      rw [hT1]
      have h1 := hok.start.2
      have h2 : C1 * (1 + tN h.R 0) ≤ C1 * (62 * Real.log M) :=
        mul_le_mul_of_nonneg_left (by linarith) hC1.le
      have h3 := mul_le_mul_of_nonneg_right hC1C (by linarith : 0 ≤ Real.log M)
      linarith),
    (fun i hi hiJ => by
      change i < h.R.J at hiJ
      rw [hRJ] at hiJ
      rcases (Nat.lt_succ_iff.1 hiJ).eq_or_lt with rfl | hi2
      · rw [htN _ hi le_rfl, hok.nodes.2.1]
        exact hlast
      · rw [htN _ hi hi2.le, htN _ (by omega) hi2, lastEntries_levelTime_succ _ _ _ hi]
        exact mul_le_mul_of_nonneg_right hRs (hlev0 i)),
    (by
      change Real.log (1 / (h.R.leg 0).γ) ≤ _
      rw [hγK]
      exact (Real.log_le_log hK0 hKM).trans hok.start.1),
    (by
      change tN h.R h.R.J ≤ _
      rw [hRJ, hok.nodes.2.1]
      linarith [hok.vol.2]),
    (by
      change 1 / (h.R.leg 0).γ ≤ _
      rw [hγK]
      exact hKL),
    (by
      change pVol h.L * (h.R.leg 0).γ ≤ cp
      rw [hγ, mul_one_div, div_le_iff₀ hK0]
      exact hok.vol.1.trans (mul_le_mul_of_nonneg_right hcv hK0.le)),
    (by
      change (∑ i ∈ Finset.range h.R.J, (rk i : ℝ)) * (h.R.leg 0).γ ≤ δj
      rw [hγ, mul_one_div, div_le_iff₀ hK0, hRJ, Finset.sum_range_succ, hrkJ _ le_rfl,
        Nat.cast_zero, add_zero]
      refine ((Finset.sum_le_sum fun i hi => hrkle i (Finset.mem_range.1 hi)).trans ?_).trans
        (mul_le_mul_of_nonneg_right hδj hK0.le)
      refine le_trans (le_of_eq ?_) hsum
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j => cenRank (pr.τ / 200) pr.C₁ pr.Rs M j)
        0 (pr.J M) 1]
      rfl),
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
      linarith),
    (fun i c ω hc => by
      change OrdComp ((runEst_cut h.R).comp i c ω) (h.R.supp i c ω) (rk i)
        ((1 / (h.R.leg 0).γ) ^ (2 * lo.D₂))
      obtain ⟨hi, P, -, hP⟩ := hidx i c hc
      obtain ⟨h1, h2, -⟩ := hP ω
      rw [hcut i c ω hc, h1, h2, hγK]
      have hKp : 0 ≤ K ^ (2 * lo.D₂) := Real.rpow_nonneg hK0.le _
      by_cases he : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P
      · simp only [he, ite_true]
        have h3 := lastEntries_ordComp (hok.resid ω) hM (he.2.1 hi) he.2.2 hKD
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
          exact Nat.zero_le _),
    (fun i c c' ω hc hc' hcc => by
      change Separated (h.R.supp i c ω) (h.R.supp i c' ω) (tN h.R (i + 1))
      obtain ⟨hi, P, hPc, hP⟩ := hidx i c hc
      obtain ⟨-, P', hPc', hP'⟩ := hidx i c' hc'
      rw [(hP ω).2.1, (hP' ω).2.1]
      by_cases he : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P
      · by_cases he' : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P'
        · simp only [he, he', ite_true]
          refine lastEntries_separated hok hM hΛ (by linarith) (Nat.succ_pos i) hi he he' ?_
          rintro rfl
          exact hcc (hPc.symm.trans hPc')
        · simp only [he', ite_false]
          intro x _ z hz
          exact absurd hz (Finset.notMem_empty z)
      · simp only [he, ite_false]
        intro x hx
        exact absurd hx (Finset.notMem_empty x)),
    (fun i c ω hc => by
      obtain ⟨-, P, -, hP⟩ := hidx i c hc
      have h1 := (hP ω).2.2
      rw [hcut i c ω hc]
      exact h1),
    (fun i => by
      change (h.cg i).Comparable lo.κm lo.κp (Spatial.ellAt (1 / (h.R.leg 0).γ) (tN h.R i))
      rw [hγK]
      exact (hok.cells i).1),
    hok.warmData.2.2,
    (fun ω hω => by
      obtain ⟨⟨a1, a2, ⟨a3, a4, a5⟩, a6⟩, b1, b2, -⟩ := hok.entrance ω hω
      refine ⟨⟨a1, a2, ⟨a3, a4, fun x₀ y₀ R hR' => (a5 x₀ y₀ R hR').trans ?_⟩, a6⟩, b1,
        fun x => (b2 x).trans hcv8⟩
      exact mul_le_mul_of_nonneg_right (by linarith [hcv8]) (Nat.cast_nonneg R))⟩

end Prem


/-! ### The run estimate at `V^{−75}` -/

/-- The common event at a return is that of the run with zero components outside the index
range. -/
private theorem lastEntries_good_cut {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {R : LegRun L n Ωs} {ω : GridSpace (Site L) n Ωs}
    {cg : ℕ → Spatial.CellGrid L} {T : ℕ → ℝ} {α q Hn An : ℝ} {k : ℕ} {S : ℕ → ℝ} {m : ℂ}
    {ρ₀ κm : ℝ} {i : ℕ} :
    RetGood (runEst_cut R) ω cg T α q Hn An k S m ρ₀ κm i ↔
      RetGood R ω cg T α q Hn An k S m ρ₀ κm i := by
  have e : ∀ c < R.nc (i - 1), (runEst_cut R).comp (i - 1) c ω = R.comp (i - 1) c ω :=
    fun c hc => ite_eq_left hc
  unfold RetGood UnifGood
  exact and_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun c hc => by
      change (∀ x, SourceBoundOn (R.datAt ω (i - 1) (R.ret i))
          (srcSpace ((runEst_cut R).comp (i - 1) c ω) x) (Real.exp (-(T i / 200))) (k + 10) S) ↔
        ∀ x, SourceBoundOn (R.datAt ω (i - 1) (R.ret i))
          (srcSpace (R.comp (i - 1) c ω) x) (Real.exp (-(T i / 200))) (k + 10) S
      rw [e c hc]) Iff.rfl

section Est

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e M : ℝ}

/-- The run estimates of §18.2 [re:uniform] at one central evolution, at every return, with
conditional probability `V^{−75}`: with `Hn, An` and the source ceilings `S` of the run. -/
private theorem lastEntries_runEst (hok : h.OK lo pr e M) {S : ℕ → ℝ} {Hn An C1 Rs cp δj a0 : ℝ}
    (hU : runEst_UnifAt lo pr.k pr.H₁ pr.τ pr.α Hn An C1 Rs cp δj a0 pr.AF pr.N0 S)
    {rk : ℕ → ℕ} (hP : lastEntries_Premises lo pr.H₁ pr.τ C1 Rs cp δj a0 pr.k (runEst_cut h.R)
      (tN h.R 0) (tN h.R) rk h.cg h.G0 h.ms h.warm) :
    h.μ {ω | ω ∈ h.warm ∧ ∃ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i ∧
      ¬ RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q Hn An pr.k S h.ms lo.ρ₀ lo.κm i} ≤
      ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-75 : ℝ)) := by
  classical
  obtain ⟨Ng, hH⟩ := hok.hyps
  have hRJ : h.R.J = pr.J M + 1 := hok.comp.1
  obtain ⟨hR', hcomp', hHop, hT, hT0, hT1, hRsT, hlog, hTJ, hγl, hcpγ, hδjγ, ha0γ, hord, hsep,
    hacc, hcg, hAm, hent⟩ := hP
  have hest := hU h.L h.n h.Ωs h.P (runEst_cut h.R) Ng (tN h.R 0) (tN h.R) rk h.cg h.G0 h.ms h.warm
    hR' hH hcomp' hHop hT hT0 hT1 hRsT hlog hTJ hγl hcpγ hδjγ ha0γ hord hsep hacc hcg hAm hent
  have hest2 := hest.2
  unfold CondFail at hest2
  have hprob : h.μ h.warm ≤ 1 := by
    have : IsProbabilityMeasure (gridMeasure (ι := Site h.L) h.P) := by
      unfold gridMeasure stdGauss
      infer_instance
    exact prob_le_one (μ := gridMeasure (ι := Site h.L) h.P)
  refine (measure_mono ?_).trans (hest2.trans (mul_le_of_le_one_right zero_le hprob))
  rintro ω ⟨hω, i, hi, hr, hbad⟩
  refine ⟨hω, i, ?_, hr, fun hG => hbad (lastEntries_good_cut.1 hG)⟩
  change i ∈ Finset.Icc 1 h.R.J
  rw [hRJ]
  exact hi

end Est


/-! ### The locality of a restoration at a return -/

/-- (32.4) [growth:jump] at a return of a multi-leg run (`JumpLocal`): with the common event at the
incoming trace, the accepted components changing the base matrix have the locality of §10.2.5, at
every return time past `4000 (D₂ + 1) log M`. -/
private theorem lastEntries_jump (lo : LowPar) (hlo : lo.OK) (k : ℕ) (hk : 600 ≤ k)
    (S : ℕ → ℝ) (hSm : Monotone S) (hS1 : ∀ j, 1 ≤ S j) {q Hn An τ α : ℝ} (hq : q = 1 / 8)
    (hHn : 0 < Hn) (hAn : 0 < An) (hτ : 0 < τ)
    (hτ' : τ ≤ min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15)))) (hα : 0 < α)
    (hα' : α ≤ τ / 10 ^ 5) :
    ∃ s Clog m₀ : ℝ, 0 < s ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (i : ℕ)
      (gp : GuardPar) (aH Ng N0 AF D T K M : ℝ) (Tf : ℕ → ℝ) (cg : ℕ → Spatial.CellGrid l)
      (r : ℕ) (m : ℂ),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) → (R.leg 0).γ = 1 / K →
      gridTime (R.leg 0).g (R.ret (i + 1)) = T → Tf (i + 1) = T →
      RetGood R ω cg Tf α q Hn An k S m lo.ρ₀ lo.κm (i + 1) →
      ((R.leg (i + 1)).st ω 0).2 ∈ (R.leg (i + 1)).guard ω ((R.leg (i + 1)).k₀ + 0) →
      HopRange ((R.leg i).H0 ω) ((1 / (R.leg 0).γ) ^ (2 * lo.D₂)) →
      (∀ c < R.nc i, OrdComp (R.comp i c ω) (R.supp i c ω) r ((1 / (R.leg 0).γ) ^ (2 * lo.D₂))) →
      (∀ c c', c < R.nc i → c' < R.nc i → c ≠ c' →
        Separated (R.supp i c ω) (R.supp i c' ω) T) →
      (∀ c < R.nc i, (R.acc i c ω ↔ ∀ x, InverseTests (R.datAt ω i (R.ret (i + 1)))
        (R.comp i c ω) (R.supp i c ω) x (Real.exp (5 * τ * T)) (Real.exp (-(2 * τ * T))))) →
      (cg (i + 1)).Comparable lo.κm lo.κp (Spatial.ellAt (1 / (R.leg 0).γ) T) →
      (∀ t : ZMod l, ((cg (i + 1)).cx (t + 1)).val = ((cg (i + 1)).cx t).val ∨
        ((cg (i + 1)).cx (t + 1)).val = (((cg (i + 1)).cx t).val + 1) % (cg (i + 1)).k₁) →
      (∀ t : ZMod l, ((cg (i + 1)).cy (t + 1)).val = ((cg (i + 1)).cy t).val ∨
        ((cg (i + 1)).cy (t + 1)).val = (((cg (i + 1)).cy t).val + 1) % (cg (i + 1)).k₂) →
      ‖m‖ ≤ max lo.Cm 0 → 1 ≤ m.im →
      1 ≤ K → K ≤ M → 8 ≤ M → 1 ≤ Real.log M → 4000 * (lo.D₂ + 1) * Real.log M ≤ T →
      Clog * (2 * Real.log M) ≤ T → 0 ≤ Real.log M → T ≤ pVol l / 100 → pVol l ≤ K → m₀ ≤ K →
      lo.κp ≤ M → 1 ≤ min lo.ρ₀ lo.κm * K → 2 * (r : ℝ) / K ≤ s →
      JumpLocal (gIn R ω (i + 1)) (gOut R ω (i + 1)) (R.Δacc i ω) T := by
  obtain ⟨-, -, -, hκm, hκm4, hκp, hρ, -, -, -, -, -, -, -, -, -, -, -, hD₂, -⟩ := hlo
  have hκ : 0 < lo.κm ∧ lo.κm ≤ lo.κp := ⟨hκm, by linarith⟩
  set ρ₁ := min lo.ρ₀ lo.κm with hρ₁def
  have hρ₁ : 0 < ρ₁ ∧ ρ₁ ≤ lo.κm := ⟨lt_min hρ hκm, min_le_right _ _⟩
  set Cm := max lo.Cm 0 with hCmdef
  have hCm : 0 ≤ Cm := le_max_right _ _
  have hchi : 0 < (Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2 :=
    mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)
  have hclo : 0 < min ((1 - 1 / 4) ^ 2 * ρ₁ ^ 2) ((Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2) :=
    lt_min (mul_pos (by norm_num) (pow_pos hρ₁.1 2)) hchi
  have hτb : τ ≤ min ((1 / 200 : ℝ) / 200) (1 / (1000 * ((k : ℝ) + 15))) :=
    le_min ((hτ'.trans (min_le_left _ _)).trans_eq (by norm_num)) (hτ'.trans (min_le_right _ _))
  have hατ : α ≤ τ / 100 :=
    hα'.trans (div_le_div_of_nonneg_left hτ.le (by norm_num) (by norm_num))
  obtain ⟨δ, s, Clog, m₀, hδ, hs, htr⟩ := transfer_locality lo.κm lo.κp
    (min ((1 - 1 / 4) ^ 2 * ρ₁ ^ 2) ((Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2))
    ((Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2) hκ ⟨hclo, min_le_right _ _⟩ k S
    (by omega) hSm hS1 q Hn An (1 / 200) τ α (2 * lo.D₂) 1
    (by rw [hq]; norm_num) (by rw [hq]; norm_num) hHn hAn (by norm_num)
    le_rfl hτ hτb hα hατ (by linarith) one_pos le_rfl
  refine ⟨s, Clog, m₀, hs, ?_⟩
  intro l _ n Ωs _ R ω i gp aH Ng N0 AF D T K M Tf cg r m hR hH hγ hT hTf hRet hguard hhop hOC
    hsepc hacc hcg hcx hcy hmC hymm hK1 hKM h8 hlog hC₁T hClogT' _ hTp hvol hm₀K hκpM hρK hrank
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hK0 : 0 < K := by linarith
  have h4T : 4 * Real.log M ≤ T :=
    (mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ 4000 * (lo.D₂ + 1))
      (by linarith)).trans hC₁T
  have hT1 : 1 ≤ T := by linarith
  set H0 := (R.leg i).H0 ω with hH0def
  set Z := ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2 with hZdef
  set E := (R.leg 0).E with hEdef
  have hkk : ∀ j, (R.leg j).k₀ = R.ret j := hR.2.1
  have hsame := hR.2.2.1
  have hγi : ∀ j, (R.leg j).γ = 1 / K := fun j => (hsame j).2.1.trans hγ
  have hEi : ∀ j, (R.leg j).E = E := fun j => (hsame j).1
  have hgi : ∀ j, (R.leg j).g = (R.leg 0).g := fun j => (hsame j).2.2.2.1
  have hmono : StrictMono R.ret := hR.1
  have hret : R.ret i < R.ret (i + 1) := hmono (Nat.lt_succ_self _)
  have ht : (R.leg i).t (R.ret (i + 1) - R.ret i) = T := by
    unfold Run.t
    rw [hgi, hkk, Nat.add_sub_cancel' hret.le]
    exact hT
  set d := stateData' H0 E (1 / K) (Z, T) with hddef
  have hd : R.datAt ω i (R.ret (i + 1)) = d := by
    unfold LegRun.datAt Run.dat
    rw [hEi, hγi, ht]
  have hsymi : RealSym H0 := (hH i).2.1.2 ω
  have hsym1 : RealSym ((R.leg (i + 1)).H0 ω) := (hH (i + 1)).2.1.2 ω
  have hγ0 : (0 : ℝ) < 1 / K := one_div_pos.2 hK0
  have hγ1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK1
  have hγinv : 1 / (1 / K) = K := one_div_one_div _
  have hγK : 1 / (R.leg 0).γ = K := by rw [hγ, one_div_one_div]
  have hell : Spatial.ellAt (1 / (1 / K)) T = K * Real.exp (T / 2) := by
    rw [hγinv]
    rfl
  have hexp : ∀ c : ℝ, c * Real.log M ≤ T / 2 → M ^ c ≤ Real.exp (T / 2) := fun c hc => by
    rw [Real.rpow_def_of_pos hM0]
    exact Real.exp_le_exp.2 (by linarith)
  have hexp2 : M ^ (2 : ℝ) ≤ Real.exp (T / 2) := hexp 2 (by linarith)
  have hdiam : lo.κp * Spatial.ellAt (1 / (1 / K)) T ≤ Real.exp T := by
    rw [hell]
    have h1 : lo.κp * K ≤ Real.exp (T / 2) := by
      refine (mul_le_mul hκpM hKM hK0.le hM0.le).trans (le_trans (le_of_eq ?_) hexp2)
      rw [Real.rpow_two, sq]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (T / 2)).le
    rw [← Real.exp_add, add_halves] at h2
    linarith
  set P := K ^ (2 * lo.D₂) with hPdef
  have hmax : max (2 * lo.D₂) 1 = 2 * lo.D₂ := max_eq_left (by linarith)
  have hP1 : 1 ≤ P := Real.one_le_rpow hK1 (by linarith)
  have hch : Real.exp (-(1 / 200 * T)) * (P + P ^ 2 * Real.exp (5 * τ * T)) ^ 2 *
      (P * Real.exp (α * T) + Real.exp (-(1 / 200 * T))) ≤ 1 := by
    have hτT : 0 ≤ τ * T := mul_nonneg hτ.le (by linarith)
    have hαT : 0 ≤ α * T := mul_nonneg hα.le (by linarith)
    have e1 : P + P ^ 2 * Real.exp (5 * τ * T) ≤ 2 * (P ^ 2 * Real.exp (5 * τ * T)) := by
      have : P ≤ P ^ 2 * Real.exp (5 * τ * T) :=
        (le_self_pow₀ hP1 two_ne_zero).trans (le_mul_of_one_le_right (by positivity)
          (Real.one_le_exp (by linarith)))
      linarith
    have e2 : P * Real.exp (α * T) + Real.exp (-(1 / 200 * T)) ≤
        2 * (P * Real.exp (α * T)) := by
      have h1 : Real.exp (-(1 / 200 * T)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h2 : 1 ≤ P * Real.exp (α * T) :=
        one_le_mul_of_one_le_of_one_le hP1 (Real.one_le_exp hαT)
      linarith
    have e3 : 8 * P ^ 5 ≤ Real.exp (T / 250) := by
      have h1 : P ^ 5 ≤ M ^ (10 * lo.D₂) := by
        have h0 : P ≤ M ^ (2 * lo.D₂) := Real.rpow_le_rpow hK0.le hKM (by linarith)
        refine (pow_le_pow_left₀ (by linarith) h0 5).trans (le_of_eq ?_)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
        congr 1
        push_cast
        ring
      have h2 : 8 * M ^ (10 * lo.D₂) ≤ M ^ (10 * lo.D₂ + 1) := by
        rw [Real.rpow_add hM0, Real.rpow_one, mul_comm (M ^ (10 * lo.D₂))]
        exact mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hM0.le _)
      have h3 : M ^ (10 * lo.D₂ + 1) ≤ Real.exp (T / 250) := by
        rw [Real.rpow_def_of_pos hM0]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_right
          (by linarith : 250 * (10 * lo.D₂ + 1) ≤ 4000 * (lo.D₂ + 1))
          (by linarith : (0 : ℝ) ≤ Real.log M)
        linarith
      linarith
    have e4 : -(1 / 200 * T) + 10 * (τ * T) + α * T ≤ -(T / 250) := by
      have h1 : τ ≤ 1 / 40000 := hτ'.trans (min_le_left _ _)
      have h2 : α ≤ 1 / 40000 := by
        refine hα'.trans (le_trans (div_le_self hτ.le (by norm_num)) h1)
      have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ T)
      have := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ T)
      linarith
    calc Real.exp (-(1 / 200 * T)) * (P + P ^ 2 * Real.exp (5 * τ * T)) ^ 2 *
          (P * Real.exp (α * T) + Real.exp (-(1 / 200 * T)))
        ≤ Real.exp (-(1 / 200 * T)) * (2 * (P ^ 2 * Real.exp (5 * τ * T))) ^ 2 *
          (2 * (P * Real.exp (α * T))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e1 2)
            (Real.exp_pos _).le) e2 (by positivity) (by positivity)
      _ = 8 * P ^ 5 * Real.exp (-(1 / 200 * T) + 10 * (τ * T) + α * T) := by
          have h1 : Real.exp (5 * τ * T) ^ 2 = Real.exp (10 * (τ * T)) := by
            rw [← Real.exp_natCast_mul]
            congr 1
            push_cast
            ring
          rw [Real.exp_add, Real.exp_add, ← h1]
          ring
      _ ≤ 8 * P ^ 5 * Real.exp (-(T / 250)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 e4) (by positivity)
      _ ≤ Real.exp (T / 250) * Real.exp (-(T / 250)) :=
          mul_le_mul_of_nonneg_right e3 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hρℓ : 1 ≤ ρ₁ * Spatial.ellAt (1 / (1 / K)) T := by
    rw [hell, ← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hρK (Real.one_le_exp (by linarith))
  have hℓl : Spatial.ellAt (1 / (1 / K)) T ≤ (l : ℝ) := by
    rw [hell]
    have hL : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    have hp : pVol l = 1 + 2 * Real.log l := by
      unfold pVol
      rw [Real.log_pow]
      norm_num
    have h1 : Real.log K ≤ Real.log M := Real.log_le_log hK0 hKM
    have h2 : Real.log K + T / 2 ≤ Real.log l := by linarith
    calc K * Real.exp (T / 2) = Real.exp (Real.log K + T / 2) := by
          rw [Real.exp_add, Real.exp_log hK0]
      _ ≤ Real.exp (Real.log l) := Real.exp_le_exp.2 h2
      _ = l := Real.exp_log hL
  have hHR : HopRange H0 ((1 / (1 / K)) ^ (2 * lo.D₂)) := by
    rw [hγinv, ← hγK]
    exact hhop
  have hcg' : (cg (i + 1)).Comparable lo.κm lo.κp (Spatial.ellAt (1 / (1 / K)) T) := by
    rw [hγinv, ← hγK]
    exact hcg
  have hacc' : ∀ c < R.nc i, (R.acc i c ω ↔ ∀ x, InverseTests d (R.comp i c ω)
      (R.supp i c ω) x (Real.exp (5 * τ * T)) (Real.exp (-(2 * τ * T)))) := by
    intro c hc
    have h := hacc c hc
    rwa [hd] at h
  unfold RetGood at hRet
  simp only [Nat.add_sub_cancel, hd, hTf] at hRet
  obtain ⟨hUG, hEmp, hsrc⟩ := hRet
  obtain ⟨-, ⟨Δc, Sc, hTH⟩, hκ2⟩ := uniform_transferHyp lo.κm lo.κp ρ₁ 1 Cm (2 * lo.D₂)
    ⟨hκm, hκm4, hκp⟩ hρ₁ le_rfl hCm k S q Hn An τ α hτ hα
    hατ l H0 E (1 / K) T Z (cg (i + 1)) (R.nc i) r (fun c => R.comp i c ω)
    (fun c => R.supp i c ω) (fun c => R.acc i c ω) m lo.ρ₀ hsymi hγ0 hγ1 hT1 hdiam
    (by rw [hγinv, hmax]; exact hch) hρℓ hℓl hHR
    (fun c hc => by rw [hγinv, ← hγK]; exact hOC c hc) hsepc hacc' hcg' hymm hmC hUG hEmp hsrc
  rw [hmax] at hTH
  set Δ := R.Δacc i ω with hΔdef
  have hΔsum : ∀ (inst : DecidablePred fun c => R.acc i c ω),
      (∑ c ∈ @Finset.filter ℕ (fun c => R.acc i c ω) inst (Finset.range (R.nc i)),
        R.comp i c ω) = Δ := by
    intro inst
    rw [hΔdef]
    unfold LegRun.Δacc
    congr
  rw [hΔsum] at hTH
  rw [hΔsum] at hκ2
  have hnext : (R.leg (i + 1)).H0 ω = H0 + Δ := hR.2.2.2.2.1 i ω
  have hz : (R.leg (i + 1)).z₀ ω = Z := hR.2.2.2.2.2 i ω
  have hZ1 : ((R.leg (i + 1)).st ω 0).2 = Z := by
    rw [← hz]
    rfl
  have ht1 : (R.leg (i + 1)).t 0 = T := by
    unfold Run.t
    rw [hgi, hkk, Nat.add_zero]
    exact hT
  set ds := stateData' (H0 + Δ) E (1 / K) (Z, T) with hdsdef
  have hds : (R.leg (i + 1)).dat ω 0 = ds := by
    unfold Run.dat
    rw [hnext, hEi, hγi, hZ1, ht1]
  have hmem : (Z, T) ∈ rootDomain' (H0 + Δ) E (1 / K) := by
    have h1 := hguard.1
    rw [hnext, hEi, hγi, hZ1] at h1
    have h2 : gridTime (R.leg (i + 1)).g ((R.leg (i + 1)).k₀ + 0) = T := ht1
    rwa [h2] at h1
  obtain ⟨-, -, hroot, hG, -⟩ := dynGenR_state (H0 + Δ) E (1 / K) Z T (hnext ▸ hsym1) hγ0 hmem
  have hresp : respHam' (H0 + Δ) Z = respHam' H0 Z + Δ := by
    unfold respHam'
    abel
  rw [hresp] at hroot hG
  have hm1 : ds.m = d.m := Eq.trans (b := 1 / (1 / K)) rfl rfl
  have hβ1 : ds.β = d.β := Eq.trans (b := remVar (1 / K) T) rfl rfl
  have hres : ds = restored (respHam' H0 Z) Δ E d ds.ν := by
    change (⟨ds.m, ds.β, ds.G, ds.ν⟩ : RespData l) =
      ⟨d.m, d.β, (fieldPencil (respHam' H0 Z + Δ) E d.β ds.ν)⁻¹, ds.ν⟩
    rw [← hm1, ← hβ1]
    congr 1
  have hdm : d.m = K := hγinv
  have hClogT : Clog * Real.log (Real.exp 1 * d.m) ≤ T := by
    rw [hdm, Real.log_mul (Real.exp_pos 1).ne' hK0.ne', Real.log_exp]
    have h1 : Real.log K ≤ Real.log M := Real.log_le_log hK0 hKM
    have h2 : 0 ≤ Real.log K := Real.log_nonneg hK1
    rcases le_or_gt Clog 0 with hc | hc
    · exact (mul_nonpos_of_nonpos_of_nonneg hc (by linarith)).trans (by linarith)
    · have h3 := mul_le_mul_of_nonneg_left (show 1 + Real.log K ≤ 2 * Real.log M by linarith)
        hc.le
      linarith
  refine jumpLocal_of_transfer _ _ _ _ fun U hrest => ?_
  obtain ⟨-, hjump, -⟩ := htr l (respHam' H0 Z) Δ E d (cg (i + 1)) Δc Sc T (2 * r) U ds.ν
    (by rw [hdm]; exact hm₀K) hClogT hTp
    (by rw [hdm, one_mul]; exact hvol)
    hTH hcx hcy hκ2 (by rw [hdm]; exact hrank) hrest hroot
  have hin : gIn R ω (i + 1) = d := by
    unfold gIn
    rw [Nat.add_sub_cancel]
    exact hd
  have hout : gOut R ω (i + 1) = ds := by
    unfold gOut LegRun.datAt
    rw [Nat.sub_self]
    exact hds
  rw [hin, hout, hres]
  exact hjump

/-! ### The constants of one leg and the arithmetic of §32 -/

/-- The initial ceilings of one leg: the constant of the run on `J₀`, and on `J₆₀` a constant
raised so that its ceiling dominates the one that the recovery of §9.2 asks. -/
def lastEntries_Hp (B0 B60 : ℝ) (Dj : ℕ → ℝ → ℝ) (Hc : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then B0 else max B60 (Dj 60 (Hc 0 + B0) * B0 / Hc 0)

/-- The initial ceiling on `J₁₂₀` of one leg. -/
def lastEntries_H120 (B120 B0 : ℝ) (Dj : ℕ → ℝ → ℝ) (Hc : ℕ → ℝ) : ℝ :=
  B120 + max (Dj 120 (Hc 0 + B0) * B0 / Hc 0) 0

private theorem lastEntries_Hp_nonneg {B0 B60 : ℝ} {Dj : ℕ → ℝ → ℝ} {Hc : ℕ → ℝ} (h0 : 0 ≤ B0)
    (h60 : 0 ≤ B60) (j : ℕ) : 0 ≤ lastEntries_Hp B0 B60 Dj Hc j := by
  unfold lastEntries_Hp
  split_ifs
  · exact h0
  · exact h60.trans (le_max_left _ _)

private theorem lastEntries_Hp_zero (B0 B60 : ℝ) (Dj : ℕ → ℝ → ℝ) (Hc : ℕ → ℝ) :
    lastEntries_Hp B0 B60 Dj Hc 0 = B0 := ite_eq_left rfl

private theorem lastEntries_Hp_sixty (B0 B60 : ℝ) (Dj : ℕ → ℝ → ℝ) (Hc : ℕ → ℝ) :
    B60 ≤ lastEntries_Hp B0 B60 Dj Hc 60 := by
  unfold lastEntries_Hp
  rw [ite_eq_right (by norm_num)]
  exact le_max_left _ _

/-- The ceilings of `J₆₀`, `J₁₂₀` pass the level that the recovery of §9.2 asks while the ceiling of
`J₀` is above `2 H_c`. -/
private theorem lastEntries_row {B0 B60 H120 : ℝ} {Dj : ℕ → ℝ → ℝ} {Hc : ℕ → ℝ} (_ : 0 < B0)
    (hB60 : 0 ≤ B60) (hHc : ∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 < Hc j)
    (h120 : max (Dj 120 (Hc 0 + B0) * B0 / Hc 0) 0 ≤ H120) (i : ℝ) :
    ∀ j ∈ ({60, 120} : Finset ℕ), ∀ s,
      2 * Hc 0 < ceilH (Hc 0) (lastEntries_Hp B0 B60 Dj Hc 0) i s →
      Dj j (Hc 0 + lastEntries_Hp B0 B60 Dj Hc 0) ≤
        ceilH (Hc j) (Function.update (lastEntries_Hp B0 B60 Dj Hc) 120 H120 j) i s := by
  intro j hj s h
  have h0 := hHc 0 (by simp)
  rw [lastEntries_Hp_zero] at h ⊢
  unfold ceilH at h ⊢
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(s - i) / 100) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  rw [← hE] at h ⊢
  have hBE : Hc 0 < B0 * E := by linarith
  have key : ∀ (D H : ℝ), D * B0 / Hc 0 ≤ H → 0 ≤ H → D ≤ H * E := by
    intro D H h1 h2
    rcases le_or_gt D 0 with hD | hD
    · exact hD.trans (mul_nonneg h2 hE0.le)
    · rw [div_le_iff₀ h0] at h1
      have h3 : D * Hc 0 ≤ H * E * Hc 0 :=
        calc D * Hc 0 ≤ D * (B0 * E) := mul_le_mul_of_nonneg_left hBE.le hD.le
          _ = D * B0 * E := by ring
          _ ≤ H * Hc 0 * E := mul_le_mul_of_nonneg_right h1 hE0.le
          _ = H * E * Hc 0 := by ring
      exact le_of_mul_le_mul_right h3 h0
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have h60 := (hHc 60 (by simp)).le
    have e : Function.update (lastEntries_Hp B0 B60 Dj Hc) 120 H120 60 =
        max B60 (Dj 60 (Hc 0 + B0) * B0 / Hc 0) := by
      rw [Function.update_of_ne (by norm_num)]
      unfold lastEntries_Hp
      rw [ite_eq_right (by norm_num)]
    rw [e]
    exact (key _ _ (le_max_right _ _) (hB60.trans (le_max_left _ _))).trans
      (le_add_of_nonneg_left h60)
  · have h12 := (hHc 120 (by simp)).le
    rw [Function.update_self]
    exact (key _ _ ((le_max_left _ _).trans h120) ((le_max_right _ _).trans h120)).trans
      (le_add_of_nonneg_left h12)

/-- A weight of `J_{4k}` below the floor of §9.2 and the two smallness conditions of the leg. -/
private theorem lastEntries_weight (k : ℕ) (hk : 1 ≤ k) (δ0 a b : ℝ) (hδ0 : 0 < δ0) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : ∃ δ, 0 < δ ∧ δ ≤ δ0 ∧ δ ≤ 1 ∧ δ ^ (4 * k) * a ≤ 1 / 10 ^ 12 ∧
      δ ^ (4 * k) * b ≤ 1 / 10 ^ 12 := by
  obtain ⟨X, hX⟩ : ∃ X, X = a + b + 1 := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  refine ⟨min (min δ0 1) (1 / (10 ^ 12 * X)), lt_min (lt_min hδ0 one_pos) (by positivity),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (min δ0 1) (1 / (10 ^ 12 * X)) := ⟨_, rfl⟩
  have hδp : 0 < δ := hδ ▸ lt_min (lt_min hδ0 one_pos) (by positivity)
  have hδ1 : δ ≤ 1 := hδ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hδX : δ ≤ 1 / (10 ^ 12 * X) := hδ ▸ min_le_right _ _
  have hpow : δ ^ (4 * k) ≤ δ := pow_le_of_le_one hδp.le hδ1 (by omega)
  have key : ∀ c, 0 ≤ c → c ≤ X → δ ^ (4 * k) * c ≤ 1 / 10 ^ 12 := by
    intro c hc hcX
    refine (mul_le_mul (hpow.trans hδX) hcX hc (by positivity)).trans_eq ?_
    field_simp
  rw [← hδ]
  exact ⟨key a ha (by linarith), key b hb (by linarith)⟩

/-- (33.9): the last entry logarithm against `τ_* T` and `R / log M`. -/
private theorem lastEntries_scalar {c₃ M H₃ B TJ K : ℝ} (hc : 0 < c₃) (hM : 1 ≤ M)
    (hΛ : 1 ≤ Real.log M) (hH : 0 ≤ H₃) (hB : H₃ ≤ B) (hTJ : 0 ≤ TJ) (_ : 0 < K)
    (hrow : B * (1 + TJ + Real.log M + √(1 + lastTime M) + lastTime M / √K) ≤
      1 / 10 ^ 5 * cenR c₃ M / Real.log M) :
    H₃ * (TJ + √(lastTime M) + lastTime M / √K + Real.log M) ≤ cenTau c₃ M / 10 ^ 5 * lastTime M ∧
      H₃ * (TJ + √(lastTime M) + lastTime M / √K + Real.log M) * Real.log M ≤
        cenR c₃ M / 10 ^ 5 := by
  have hM0 : 0 < M := by linarith
  have hT : 0 ≤ lastTime M := mul_nonneg hM0.le (lastEntries_dPow_pos hM0 _).le
  have hτ : 0 ≤ cenTau c₃ M := mul_nonneg hc.le (lastEntries_dPow_pos hM0 _).le
  have hΛ0 : 0 < Real.log M := by linarith
  have hs : √(lastTime M) ≤ √(1 + lastTime M) := Real.sqrt_le_sqrt (by linarith)
  have hdiv : 0 ≤ lastTime M / √K := div_nonneg hT (Real.sqrt_nonneg _)
  have h0 : 0 ≤ TJ + √(lastTime M) + lastTime M / √K + Real.log M := by
    have := Real.sqrt_nonneg (lastTime M)
    linarith
  have hle : H₃ * (TJ + √(lastTime M) + lastTime M / √K + Real.log M) ≤
      B * (1 + TJ + Real.log M + √(1 + lastTime M) + lastTime M / √K) :=
    mul_le_mul hB (by linarith) h0 (hH.trans hB)
  have h1 := hle.trans hrow
  rw [le_div_iff₀ hΛ0] at h1
  have h2 : H₃ * (TJ + √(lastTime M) + lastTime M / √K + Real.log M) * Real.log M ≤
      cenR c₃ M / 10 ^ 5 := by
    refine h1.trans_eq ?_
    ring
  refine ⟨?_, h2⟩
  have h3 := le_mul_of_one_le_right (mul_nonneg hH h0) hΛ
  refine (h3.trans h2).trans ?_
  unfold cenR
  have h4 := mul_nonneg hτ hT
  have e : cenTau c₃ M / 10 ^ 5 * lastTime M = cenTau c₃ M * lastTime M / 10 ^ 5 := by ring
  rw [e]
  linarith

/-- The probability of the failures along all legs against `V^{−61}`. -/
private theorem lastEntries_total {V D J : ℝ} (hV : 5 ≤ V) (hD : 91 ≤ D) (_ : 0 ≤ J)
    (hJV : J + 2 ≤ V) :
    V ^ (-75 : ℝ) + V ^ (-(D - 2)) + (J + 2) * (3 * V ^ (-D)) ≤ V ^ (-61 : ℝ) := by
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have h1 : V ^ (-(D - 2)) ≤ V ^ (-75 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have h2 : (J + 2) * (3 * V ^ (-D)) ≤ 3 * V ^ (-75 : ℝ) := by
    have h3 : V ^ (-D) ≤ V ^ (-76 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have h4 : V * V ^ (-76 : ℝ) = V ^ (-75 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one V]
      rw [← Real.rpow_add hV0]
      norm_num
    calc (J + 2) * (3 * V ^ (-D)) ≤ V * (3 * V ^ (-76 : ℝ)) :=
          mul_le_mul hJV (mul_le_mul_of_nonneg_left h3 (by norm_num))
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hV0.le _)) hV0.le
      _ = 3 * (V * V ^ (-76 : ℝ)) := by ring
      _ = 3 * V ^ (-75 : ℝ) := by rw [h4]
  have h5 : V * V ^ (-75 : ℝ) = V ^ (-74 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one V]
    rw [← Real.rpow_add hV0]
    norm_num
  have h6 : V ^ (-74 : ℝ) ≤ V ^ (-61 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  have h7 : 5 * V ^ (-75 : ℝ) ≤ V * V ^ (-75 : ℝ) :=
    mul_le_mul_of_nonneg_right hV (Real.rpow_nonneg hV0.le _)
  linarith

/-- The premises of §18.2 [re:uniform] persist under weaker constants. -/
private theorem lastEntries_premises_mono (lo : LowPar)
    {H₁ τ C1 Rs cp δj a0 C1' Rs' cp' δj' a0' : ℝ} (k : ℕ) {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (R : LegRun l n Ωs) (tw : ℝ)
    (T : ℕ → ℝ) (rk : ℕ → ℕ) (cg : ℕ → Spatial.CellGrid l) (G0 : Spatial.CellGrid l) (m : ℂ)
    (A : Set (GridSpace (Site l) n Ωs)) (hC : C1' ≤ C1) (hRs : Rs' ≤ Rs) (hcp : cp ≤ cp')
    (hδj : δj ≤ δj') (ha : a0 ≤ a0') (htw : 0 ≤ tw) (hT : ∀ i, 0 ≤ T i)
    (h : lastEntries_Premises lo H₁ τ C1 Rs cp δj a0 k R tw T rk cg G0 m A) :
    lastEntries_Premises lo H₁ τ C1' Rs' cp' δj' a0' k R tw T rk cg G0 m A := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19⟩ := h
  exact ⟨h1, h2, h3, h4, h5, (mul_le_mul_of_nonneg_right hC (by linarith)).trans h6,
    fun i hi hiJ => (mul_le_mul_of_nonneg_right hRs (hT i)).trans (h7 i hi hiJ), h8, h9, h10,
    h11.trans hcp, h12.trans hδj, fun i => (h13 i).trans ha, h14, h15, h16, h17, h18, h19⟩

/-- From `203 i` on: the low ceilings of `J₀, J₆₀, J₁₂₀`, the ceiling of `J_{8k}` and the matrix
bounds of the reference schedule of §32 on every comparable grid. -/
private theorem lastEntries_node {l : ℕ} [NeZero l] (d : RespData l) (G G' : Spatial.CellGrid l)
    (k : ℕ) (hk : 600 ≤ k) {δk δn i A0 Ap lamA lamOp s env C₀ kt H₂ κm κp H120p : ℝ}
    {Hc Hp : ℕ → ℝ}
    (hNT : NodeTests (legSched k δk δn 2 i A0 Ap lamA lamOp) d s i G C₀ {0, 60, 120} Hc
      (Function.update Hp 120 H120p) env)
    (hδn : 0 < δn) (hδn1 : δn ≤ 1) (hA0 : 1 ≤ A0) (hAp : 0 ≤ Ap) (hlam : 0 ≤ lamA)
    (hlO : 0 < lamOp) (hlO1 : lamOp ≤ 1) (hi : 0 ≤ i) (his : 203 * i ≤ s)
    (hlogA : Real.log (1 + Ap) ≤ lamA * (s - i))
    (hexp : ∀ j ∈ ({0, 60, 120} : Finset ℕ),
      Function.update Hp 120 H120p j * Real.exp (-(s - i) / 100) ≤ 1)
    (hkt : ∀ j ∈ ({0, 60, 120} : Finset ℕ), Hc j + 1 ≤ kt)
    (hH2 : 4 / δn ^ (16 * k) ≤ H₂) (hH2δ : 2 / δn ≤ H₂) (hH2κ : 2 * κp ≤ H₂) (hκm : 0 < κm)
    (hκm2 : κm ≤ 1 / 2) (hκp : 2 ≤ κp)
    (hA2 : 2 * ((⌊κp / κm⌋₊ : ℝ) + 2) ^ 2 * (A0 + 1) ≤ H₂) (hh : 0 < d.h)
    (hc : ∀ a, 0 < d.mass a) (hG : G.Comparable (1 / 2) 2 (ellOf d))
    (hG' : G'.Comparable κm κp (ellOf d)) :
    d.J 0 ≤ kt ∧ d.J 60 ≤ kt ∧ d.J 120 ≤ kt ∧ d.J (2 * (4 * k)) ≤ H₂ ∧
      MatrixBounds (refSched (4 * k) (1 / H₂) H₂) d s G' := by
  have hH0 : 0 < H₂ := lt_of_lt_of_le (by positivity) hA2
  have hJ : ∀ j ∈ ({0, 60, 120} : Finset ℕ), d.J j ≤ kt := by
    intro j hj
    have h1 := hNT.1 j hj
    unfold ceilH at h1
    have h2 := hexp j hj
    have h3 := hkt j hj
    linarith
  have hsi : i ≤ s := by linarith
  have hC : 2 * i ≤ (s - i) / 100 := by linarith
  obtain ⟨hMB, hJ8⟩ := plateau_high l k δk δn 2 i A0 Ap lamA lamOp s d G hk hδn hδn1 hA0 hAp
    hlam hlO hlO1 hsi hC hlogA hc hNT.2.1
  refine ⟨hJ 0 (by simp), hJ 60 (by simp), hJ 120 (by simp), ?_, ?_⟩
  · rw [show 2 * (4 * k) = 8 * k by ring]
    exact hJ8.trans hH2
  refine lastTracks_regrid (4 * k) hκm hκm2 hκp (δn := δn) (δ := 1 / H₂) (A1 := A0 + 1)
    (A2 := H₂) (by positivity) ?_ ?_ (by linarith) hA2 d G G' s hh hc hG hG' hMB
  · rw [div_le_iff₀ hδn] at hH2δ
    rw [div_le_iff₀ hH0]
    linarith
  · rw [one_div_mul_eq_div, div_le_iff₀ hH0]
    linarith

/-- The bound `2 e^{t + c}` of the field at the start of a leg covers `|ν| + 1/y ≤ 2 e^{t}`. -/
private theorem lastEntries_envStart_le {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (ie : ℝ) {CX : ℝ}
    (hCX : 0 ≤ CX) : Real.exp ie ≤ lastTracks_env r ie CX 0 := by
  unfold lastTracks_env
  rw [sub_self, add_zero, add_zero, Real.sqrt_one, zero_mul, add_zero]
  have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h2 : Real.exp ie ≤ Real.exp (ie + CX * 1 + CX * (1 + Real.log 2)) :=
    Real.exp_le_exp.2 (by
      have := mul_nonneg hCX (by linarith : 0 ≤ 1 + Real.log 2)
      linarith)
  have h3 := Real.exp_pos (ie + CX * 1 + CX * (1 + Real.log 2))
  linarith

private theorem lastEntries_envStart {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {r : Run l n Ωs} {ie CX : ℝ}
    {d : RespData l} (h : ∀ x, max ‖d.ν x‖ (1 / d.y x) ≤ Real.exp ie) (hCX : 0 ≤ CX)
    (a : Site l) : ‖d.ν a‖ + 1 / d.y a ≤ lastTracks_env r ie CX 0 := by
  have h1 := (le_max_left _ _).trans (h a)
  have h2 := (le_max_right _ _).trans (h a)
  refine (add_le_add h1 h2).trans ?_
  unfold lastTracks_env
  rw [sub_self, add_zero, add_zero, Real.sqrt_one, zero_mul, add_zero, ← two_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have := mul_nonneg hCX (by linarith : 0 ≤ 1 + Real.log 2)
  linarith

/-- The high part of a ceiling of §9.2 is at most `1` once `log (1 + X)` is below the decay. -/
private theorem lastEntries_decay {H X u : ℝ} (hH : H ≤ X) (hX : 0 ≤ X)
    (hu : Real.log (1 + X) ≤ u / 100) : H * Real.exp (-u / 100) ≤ 1 := by
  have h1 : 0 < 1 + X := by linarith
  have h2 : Real.exp (-u / 100) ≤ (1 + X)⁻¹ := by
    rw [← Real.exp_log (inv_pos.2 h1), Real.log_inv]
    exact Real.exp_le_exp.2 (by rw [neg_div]; linarith)
  refine (mul_le_mul hH h2 (Real.exp_pos _).le hX).trans ?_
  rw [← div_eq_mul_inv, div_le_one h1]
  linarith

/-- The envelope of the last leg stays below `V / 4`. -/
private theorem lastEntries_envCap {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) {j : ℕ} {τ tJ T TJ Λ K B R M CX : ℝ}
    (hγ : r.γ = 1 / K) (hCX : 0 ≤ CX) (hCXB : CX ≤ B) (ha : 0 ≤ r.t j - r.t 0)
    (haT : r.t j - r.t 0 ≤ T) (_ : 0 ≤ τ) (hτ4 : τ ≤ 1 / 40000) (htJ : tJ = TJ) (hTJ : 0 ≤ TJ)
    (hΛ : 1 ≤ Λ) (hT1 : 1 ≤ T) (hTM : Λ = Real.log M ∧ T ≤ M ∨ Real.log (2 + T) ≤ 2 + Λ)
    (hB : 1 ≤ B) (hrow : B * (1 + TJ + Λ + √(1 + T) + T / √K) ≤ 1 / 10 ^ 5 * R / Λ)
    (hR : R ≤ T / 1000) (hV : 0 < ((l : ℝ)) ^ 2)
    (hpV : 100 * T ≤ 1 + Real.log ((l : ℝ) ^ 2)) :
    lastTracks_env r (7 * τ * tJ) CX j ≤ (l : ℝ) ^ 2 / 4 := by
  have hT0 : 0 ≤ T := by linarith
  have hlog : Real.log (2 + T) ≤ 2 + Λ := by
    rcases hTM with ⟨hΛM, hTM⟩ | h
    · have hM0 : 0 < M := by linarith
      have h5 : Real.log (2 + T) ≤ Real.log (3 * M) :=
        Real.log_le_log (by linarith) (by linarith)
      have h6 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
        linarith
      rw [Real.log_mul (by norm_num) hM0.ne', ← hΛM] at h5
      linarith
    · exact h
  obtain ⟨a, haa⟩ : ∃ a, a = r.t j - r.t 0 := ⟨_, rfl⟩
  rw [← haa] at ha haT
  obtain ⟨S, hS⟩ : ∃ S, S = 1 + TJ + Λ + √(1 + T) + T / √K := ⟨_, rfl⟩
  rw [← hS] at hrow
  have hsq := Real.sqrt_nonneg (1 + T)
  have hdiv : 0 ≤ T / √K := div_nonneg hT0 (Real.sqrt_nonneg _)
  have hS0 : 0 ≤ S := by linarith
  have hBS : B * S ≤ T / 10 ^ 8 := by
    have h1 : 1 / 10 ^ 5 * R / Λ ≤ 1 / 10 ^ 5 * (T / 1000) := by
      rw [div_le_iff₀ (by linarith)]
      have h2 : 1 / 10 ^ 5 * R ≤ 1 / 10 ^ 5 * (T / 1000) :=
        mul_le_mul_of_nonneg_left hR (by norm_num)
      refine h2.trans (le_mul_of_one_le_right ?_ hΛ)
      positivity
    refine (hrow.trans h1).trans_eq ?_
    ring
  have hSle : S ≤ T / 10 ^ 8 := (le_mul_of_one_le_left hS0 hB).trans hBS
  have h1 : 7 * τ * tJ ≤ T / 10 ^ 8 := by
    rw [htJ]
    have h2 : 7 * τ * TJ ≤ TJ := mul_le_of_le_one_left hTJ (by linarith)
    linarith
  have h2 : √(1 + a) ≤ √(1 + T) := Real.sqrt_le_sqrt (by linarith)
  have h3 : a * √r.γ ≤ T / √K := by
    rw [hγ, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
    exact div_le_div_of_nonneg_right haT (Real.sqrt_nonneg _)
  have h4 : Real.log (2 + a) ≤ 2 + Λ :=
    (Real.log_le_log (by linarith) (by linarith)).trans hlog
  have h5 : CX * (√(1 + a) + a * √r.γ) + CX * (1 + Real.log (2 + a)) ≤ 3 * (T / 10 ^ 8) := by
    rw [← mul_add]
    have h6 : √(1 + a) + a * √r.γ + (1 + Real.log (2 + a)) ≤ 3 * S := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 hCX
    have h8 : CX * (3 * S) ≤ B * (3 * S) := mul_le_mul_of_nonneg_right hCXB (by linarith)
    have h9 : B * (3 * S) = 3 * (B * S) := by ring
    linarith
  have hexp : 7 * τ * tJ + CX * (√(1 + a) + a * √r.γ) + CX * (1 + Real.log (2 + a)) ≤ T := by
    linarith
  unfold lastTracks_env
  rw [← haa, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have h6 : Real.exp (7 * τ * tJ + CX * (√(1 + a) + a * √r.γ) + CX * (1 + Real.log (2 + a))) ≤
      Real.exp T := Real.exp_le_exp.2 hexp
  have h7 : 8 * Real.exp T ≤ (l : ℝ) ^ 2 := by
    have h8 : (8 : ℝ) ≤ Real.exp 3 := by
      have h9 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have h10 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      rw [h10]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h9 3)
    refine (mul_le_mul_of_nonneg_right h8 (Real.exp_pos T).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_log hV]
    exact Real.exp_le_exp.2 (by linarith)
  linarith

/-! ### The entries at the last time -/

set_option maxHeartbeats 1000000 in
-- the proof keeps the whole order of the constants and all legs in one context
/-- the legs carry the entry logarithms and the node bounds of §32, with the low ceilings `K_t` of
`J₀, J₆₀, J₁₂₀` on the terminal part of every leg, the last one included, and its envelope; the
last leg gives (33.9) [inner:entry]. -/
theorem inner_entry' (lo : LowPar) (hlo : lo.OK) : ForHosts' lo fun lo pr _ M h =>
    h.μ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo pr M ω ∧
        ¬ (h.GrowGood lo pr M ω ∧ LogCapLe (h.dT pr M ω) (h.logZ pr M))} ≤ h.small ∧
    h.logZ pr M ≤ cenTau pr.c₃ M / 10 ^ 5 * lastTime M ∧
    h.logZ pr M * Real.log M ≤ cenR pr.c₃ M / 10 ^ 5 := by
  obtain ⟨hq, -, -, hκm, hκm4, hκp, hρ0, hρ1, hqg0, hqg1, hCent, hb0, hbB, hcq, hcqC, hCq, -, -,
    hD₂, hCF, -, -, -, -, -⟩ := id hlo
  have hqE : (0 : ℝ) < lo.gp.q ∧ lo.gp.q < 1 := by
    rw [hq]
    norm_num
  have hDpos : (0 : ℝ) < lo.pow := by
    unfold LowPar.pow
    linarith only [hρ0, hρ1, hCF]
  have hD80 : (80 : ℝ) ≤ lo.pow := by
    unfold LowPar.pow
    linarith only [hρ0, hρ1, hCF]
  have hD91 : (91 : ℝ) ≤ lo.pow := by
    unfold LowPar.pow
    linarith only [hCF]
  have hκ : 0 < lo.κm ∧ lo.κm ≤ 1 / 4 ∧ 4 ≤ lo.κp := ⟨hκm, hκm4, hκp⟩
  have hρ : 0 < lo.ρ₀ ∧ lo.ρ₀ ≤ 1 / 2 := ⟨hρ0, by linarith only [hρ0, hρ1]⟩
  have hqin : 0 ≤ 1 / 4 * lo.qg ∧ 1 / 4 * lo.qg < lo.gp.q :=
    ⟨by linarith only [hqg0], by rw [hq]; linarith only [hρ0, hρ1, hqg1]⟩
  have hqin' : 0 ≤ 1 / 4 * lo.qg ∧ 1 / 4 * lo.qg ≤ 1 / 16 := ⟨by linarith only [hqg0],
      by linarith only [hρ0, hρ1, hqg1]⟩
  have hb : 0 < lo.b / (1 / 4) ∧ lo.b / (1 / 4) ≤ 1 / 4 * lo.B :=
    ⟨div_pos hb0 (by norm_num), by linarith only [hbB]⟩
  -- the constants that do not depend on the parameters
  obtain ⟨mlo, mhi, b', B', Cε, Rst, hmlo, hmm, hb', hbB', hCε, hRst, HN⟩ :=
    lastTracks_nodes lo.aH lo.κm lo.κp lo.ρ₀ (2 * lo.D₂) lo.pow (1 / 4 * lo.qg) lo.Cent
      (Real.exp lo.Cent) lo.Cm 1 (lo.b / (1 / 4)) (1 / 4 * lo.B) {0, 60}
      (fun _ => 1 / 4 * lo.Cent) hD80 hκ hρ hqin' hb (by simp) le_rfl
  obtain ⟨CiE, hCiE, -, Cj, hCj, HU⟩ :=
    uniform_legEntries' lo.gp.q hqE lo.aH lo.κm lo.κp lo.ρ₀ (2 * lo.D₂) lo.pow (1 / 4 * lo.qg)
      lo.Cent (Real.exp lo.Cent) lo.Cm 1 (lo.b / (1 / 4)) (1 / 4 * lo.B) {0, 60}
      (fun _ => 1 / 4 * lo.Cent) hD80 hκ hρ hqin hb (by simp) le_rfl 6 (by norm_num)
  obtain ⟨HcE, hHcE, DjE, HRE⟩ := leg_recovery_all' lo.aH lo.pow lo.κm lo.κp mlo mhi b' B' CiE 6
    Cε Rst hDpos hκ ⟨hmlo, hmm⟩ ⟨hb', hbB'⟩ hCiE (by norm_num) hCε hRst
  obtain ⟨Hc2, hHc2, Dj2, HR2⟩ := leg_recovery_all' lo.aH lo.pow lo.κm lo.κp mlo mhi b' B' 2 6
    Cε Rst hDpos hκ ⟨hmlo, hmm⟩ ⟨hb', hbB'⟩ le_rfl (by norm_num) hCε hRst
  obtain ⟨HcX, hHcX, DjX, KV₀, HX⟩ := leg_exit lo.aH lo.pow lo.κm lo.κp mlo mhi b' B' 2 6 Cε
    Rst hDpos hκ ⟨hmlo, hmm⟩ ⟨hb', hbB'⟩ le_rfl (by norm_num) hCε hRst
  have HV := runUnif_retGood_all' lo.gp.q hqE lo.aH lo.κm lo.κp lo.ρ₀ (2 * lo.D₂) lo.pow
    (1 / 4 * lo.qg) lo.Cent (Real.exp lo.Cent) lo.Cm 1 (lo.b / (1 / 4)) (1 / 4 * lo.B) {0, 60}
    (fun _ => 1 / 4 * lo.Cent) hD80 hκ hρ hqin hb (by simp) le_rfl
  -- the choice of the parameters, in the order of §26.6
  unfold ForHosts' InLow
  have hHc20 := hHc2 0 (by simp)
  have hHc260 := hHc2 60 (by simp)
  have hHc2120 := hHc2 120 (by simp)
  filter_upwards [eventually_ge_atTop (max KV₀ (Hc2 0 + Hc2 60 + Hc2 120 + 1))] with kt hkt
  have hktKV : KV₀ ≤ kt := (le_max_left _ _).trans hkt
  have hktH : Hc2 0 + Hc2 60 + Hc2 120 + 1 ≤ kt := (le_max_right _ _).trans hkt
  have hkt2 : ∀ j ∈ ({0, 60, 120} : Finset ℕ), Hc2 j + 1 ≤ kt := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> linarith only [hHc260, hHc2120, hktH, hHc20]
  have hkt0 : 0 ≤ kt := by linarith only [hρ0, hρ1, hHc20, hHc260, hHc2120, hktH]
  obtain ⟨Slo, hSlo, HV⟩ := HV kt
  obtain ⟨Q0, hQ0⟩ : ∃ x : ℝ, True → x =
      (Cj 0 * (1 + 2 * Slo 0) ^ 6 + 1) ^ 4 := ⟨_, fun _ => rfl⟩
  obtain ⟨Q30, hQ30⟩ : ∃ x : ℝ, True → x =
      (Cj 30 * (1 + 2 * Slo 30) ^ 66 + 1) ^ 4 := ⟨_, fun _ => rfl⟩
  have hQ00 : 0 ≤ Q0 := (hQ0 trivial) ▸ Even.pow_nonneg (by decide) _
  have hQ300 : 0 ≤ Q30 := (hQ30 trivial) ▸ Even.pow_nonneg (by decide) _
  obtain ⟨B0, hB0⟩ : ∃ x : ℝ, x = 16 * Q0 + lo.Cent + 1 := ⟨_, rfl⟩
  obtain ⟨B60, hB60⟩ : ∃ x : ℝ, x = 16 * Q30 + lo.Cent + 1 := ⟨_, rfl⟩
  have hB0p : 0 < B0 := by linarith only [hρ0, hρ1, hCent, hQ00, hB0]
  have hB60p : 0 < B60 := by linarith only [hρ0, hρ1, hCent, hQ300, hB60]
  refine Eventually.of_forall fun sl => ?_
  obtain ⟨cE, -, HX⟩ := HX kt hktKV (lastEntries_Hp B0 B60 DjX HcX)
    (fun j _ => lastEntries_Hp_nonneg hB0p.le hB60p.le j)
  filter_upwards [eventually_ge_atTop cE, eventually_ge_atTop (1 : ℝ)] with c hcc hc1
  obtain ⟨kE, HRE⟩ := HRE (lastEntries_Hp B0 B60 DjE HcE)
    (fun j _ => lastEntries_Hp_nonneg hB0p.le hB60p.le j) lo.gp.q c kt c hqE.1 hqE.2 hc1
  obtain ⟨k2, HR2⟩ := HR2 (lastEntries_Hp B0 B60 Dj2 Hc2)
    (fun j _ => lastEntries_Hp_nonneg hB0p.le hB60p.le j) lo.gp.q c kt c hqE.1 hqE.2 hc1
  obtain ⟨kX, HX⟩ := HX c hcc
  obtain ⟨krun, HV⟩ := HV c c hc1
  obtain ⟨CXe, hCXe, cvolE, hcvolE, HE⟩ := restart_envelope' lo.gp.q c kt c hqE hc1 lo.aH lo.pow
    hDpos
  filter_upwards [eventually_ge_atTop CXe] with cx hcx
  unfold InOrder
  filter_upwards [eventually_ge_atTop (max (max kE k2) (max kX krun)), eventually_ge_atTop 600]
    with k hk hk6
  simp only [max_le_iff] at hk
  obtain ⟨δnE, hδnE, hδnE1, HRE⟩ := HRE k hk.1.1 hk6
  obtain ⟨δn2, hδn2, hδn21, HR2⟩ := HR2 k hk.1.2 hk6
  obtain ⟨δnX, hδnX, hδnX1, HX⟩ := HX k hk.2.1 hk6
  obtain ⟨Hn, S, hHn, hSm, hS1, hS30, Cκ, hCκ, HV⟩ := HV k hk.2.2 hk6
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₁ hH₁
  obtain ⟨Q60, hQ60⟩ : ∃ x : ℝ, True → x =
      (Cj 60 * (1 + S 60) ^ 126 + 1) ^ 4 := ⟨_, fun _ => rfl⟩
  obtain ⟨Qk, hQk⟩ : ∃ x : ℝ, True → x =
      (Cj k * (1 + S k) ^ (2 * k + 6) + 1) ^ 4 := ⟨_, fun _ => rfl⟩
  have hQ600 : 0 ≤ Q60 := (hQ60 trivial) ▸ Even.pow_nonneg (by decide) _
  have hQk0 : 0 ≤ Qk := (hQk trivial) ▸ Even.pow_nonneg (by decide) _
  obtain ⟨B120, hB120⟩ : ∃ x : ℝ, x = 16 * Q60 + lo.Cent + 4 * H₁ := ⟨_, rfl⟩
  have hB120p : 0 ≤ B120 := by linarith only [hρ0, hρ1, hCent, hH₁, hQ600, hB120]
  obtain ⟨hE, hhE⟩ : ∃ x : ℝ, x = lastEntries_H120 B120 B0 DjE HcE := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ x : ℝ, x = lastEntries_H120 B120 B0 Dj2 Hc2 := ⟨_, rfl⟩
  obtain ⟨hX, hhX⟩ : ∃ x : ℝ, x = lastEntries_H120 B120 B0 DjX HcX := ⟨_, rfl⟩
  have h120 : ∀ (Dj : ℕ → ℝ → ℝ) (Hc : ℕ → ℝ),
      B120 ≤ lastEntries_H120 B120 B0 Dj Hc ∧
        max (Dj 120 (Hc 0 + B0) * B0 / Hc 0) 0 ≤ lastEntries_H120 B120 B0 Dj Hc ∧
        0 ≤ lastEntries_H120 B120 B0 Dj Hc := by
    intro Dj Hc
    unfold lastEntries_H120
    have := le_max_right (Dj 120 (Hc 0 + B0) * B0 / Hc 0) 0
    exact ⟨by linarith only [this], by linarith only [hρ0, hρ1, hCent, hH₁, hQ600, hB120],
        by linarith only [hρ0, hρ1, hCent, hH₁, hQ600, hB120, this]⟩
  have h120E := h120 DjE HcE
  have h1202 := h120 Dj2 Hc2
  have h120X := h120 DjX HcX
  rw [← hhE] at h120E
  rw [← hh2] at h1202
  rw [← hhX] at h120X
  obtain ⟨WE, h1WE, hWE, δk0E, hδk0E, HRE⟩ := HRE hE h120E.2.2
  obtain ⟨W2, h1W2, hW2, δk02, hδk02, HR2⟩ := HR2 h2 h1202.2.2
  obtain ⟨WX, h1WX, hWX, δk0X, hδk0X, HX⟩ := HX hX h120X.2.2
  obtain ⟨W, hW⟩ : ∃ W : Finset ℝ, W = WE ∪ W2 ∪ WX := ⟨_, rfl⟩
  have h1W : (1 : ℝ) ∈ W := by
    rw [hW]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ h1WE)
  have hWpos : ∀ w ∈ W, 0 < w := by
    intro w hw
    rw [hW] at hw
    rcases Finset.mem_union.1 hw with hw | hw
    · rcases Finset.mem_union.1 hw with hw | hw
      · exact hWE w hw
      · exact hW2 w hw
    · exact hWX w hw
  have hWEW : WE ⊆ W := by
    rw [hW]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hW2W : W2 ⊆ W := by
    rw [hW]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have hWXW : WX ⊆ W := by
    rw [hW]
    exact Finset.subset_union_right
  have hτ0 : (0 : ℝ) < min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15))) :=
    lt_min (by norm_num) (by positivity)
  filter_upwards [Ioc_mem_nhdsGT hτ0] with τ ⟨hτpos, hτle⟩
  filter_upwards [Ioc_mem_nhdsGT (div_pos hτpos (by positivity : (0 : ℝ) < 10 ^ 5))]
    with α ⟨hαpos, hαle⟩
  have hτ4 : τ ≤ 1 / 40000 := hτle.trans (min_le_left _ _)
  have hη : (Cκ + 1) * (1 / (800 * (Cκ + 1))) < 1 / 400 := by
    have e : (Cκ + 1) * (1 / (800 * (Cκ + 1))) = 1 / 800 := by
      field_simp
    rw [e]
    norm_num
  obtain ⟨C1R, hC1R, RsR, hRsR, HV⟩ := HV τ hτpos hτle α hαpos hαle (1 / (800 * (Cκ + 1)))
    (by positivity) hη
  obtain ⟨An, hAn, HV⟩ := HV H₁
  obtain ⟨C1E, hC1E, HU⟩ := HU k Hn S hk6 hHn hSm hS1 τ hτpos hτle α hαpos hαle
  obtain ⟨Ak, Ce, hAk, hCe, HU⟩ := HU H₁ (by linarith only [hH₁, hαpos, hαle, hτ4]) An hAn
  obtain ⟨C1N, RsN, hC1N, hRsN, HN⟩ := HN W h1W hWpos k hk6 Hn S hHn hSm hS1 τ hτpos hτle α
    hαpos hαle
  obtain ⟨sJ, Clog, m₀, hsJ, HJ⟩ := lastEntries_jump lo hlo k hk6 S hSm hS1 (q := lo.gp.q)
    (Hn := Hn) (An := An) (τ := τ) (α := α) hq hHn hAn hτpos hτle hαpos hαle
  -- the weights of the three instances
  have hCjk : 0 ≤ 4 * Qk := by linarith only [hQk0]
  have hk1 : 1 ≤ k := by omega
  obtain ⟨δkE, hδkE, hδkE0, hδkE1, hδkEC, hδkEX⟩ :=
    lastEntries_weight k hk1 δk0E H₁ _ hδk0E (by linarith only [hH₁, hαpos, hαle, hτ4]) hCjk
  obtain ⟨δk2, hδk2, hδk20, hδk21, -, hδk2X⟩ :=
    lastEntries_weight k hk1 δk02 H₁ _ hδk02 (by linarith only [hH₁, hαpos, hαle, hτ4]) hCjk
  obtain ⟨δkX, hδkX, hδkX0, hδkX1, -, hδkXX⟩ :=
    lastEntries_weight k hk1 δk0X H₁ _ hδk0X (by linarith only [hH₁, hαpos, hαle, hτ4]) hCjk
  obtain ⟨lamOpE, D1E, lamAE, hlOE, hlOE1, hlAE, -, A0E, hA0E, HRE⟩ := HRE δkE hδkE hδkE0
  obtain ⟨lamOp2, D12, lamA2, hlO2, hlO21, hlA2, -, A02, hA02, HR2⟩ := HR2 δk2 hδk2 hδk20
  obtain ⟨lamOpX, D1X, lamAX, hlOX, hlOX1, hlAX, -, A0X, hA0X, HX⟩ := HX δkX hδkX hδkX0
  -- the common conditions on the ceilings
  have hS0 : S 0 = 2 * Slo 0 := hS30 0 (by norm_num)
  have hS30' : S 30 = 2 * Slo 30 := hS30 30 le_rfl
  have hHpcond : ∀ (Dj : ℕ → ℝ → ℝ) (Hc : ℕ → ℝ),
      ∀ j ∈ ({0, 60} : Finset ℕ), 4 * max (1 / 4 * lo.Cent) 0 ≤ lastEntries_Hp B0 B60 Dj Hc j := by
    intro Dj Hc j hj
    have e : 4 * max (1 / 4 * lo.Cent) 0 = lo.Cent := by
      rw [max_eq_left (by linarith only [hCent])]
      ring
    rw [e]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [lastEntries_Hp_zero]
      linarith only [hQ00, hB0, hαpos, hαle, hτ4]
    · refine le_trans ?_ (lastEntries_Hp_sixty B0 B60 Dj Hc)
      linarith only [hQ300, hB60, hαpos, hαle, hτ4]
  have hcond16 : ∀ (Dj : ℕ → ℝ → ℝ) (Hc : ℕ → ℝ) (H120p : ℝ), (∀ j ∈ ({0, 60, 120} : Finset ℕ),
      0 < Hc j) → B120 ≤ H120p → ∀ j ∈ ({0, 60, 120} : Finset ℕ),
      16 * (Cj (j / 2) * (1 + S (j / 2)) ^ (2 * (j / 2) + 6) + 1) ^ 4 ≤
        Hc j + Function.update (lastEntries_Hp B0 B60 Dj Hc) 120 H120p j := by
    intro Dj Hc H120p hHc hle j hj
    have hHcj := (hHc j hj).le
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · rw [Function.update_of_ne (by norm_num), lastEntries_Hp_zero,
        show (Cj (0 / 2) * (1 + S (0 / 2)) ^ (2 * (0 / 2) + 6) + 1) ^ 4 = Q0 by
          rw [hQ0 trivial, ← hS0]]
      linarith only [hCent, hB0, hαpos, hαle, hτ4, hHcj]
    · have h60 := lastEntries_Hp_sixty B0 B60 Dj Hc
      rw [Function.update_of_ne (by norm_num),
        show (Cj (60 / 2) * (1 + S (60 / 2)) ^ (2 * (60 / 2) + 6) + 1) ^ 4 = Q30 by
          rw [hQ30 trivial, ← hS30']]
      linarith only [hCent, hB60, hαpos, hαle, hτ4, hHcj, h60]
    · rw [Function.update_self,
        show (Cj (120 / 2) * (1 + S (120 / 2)) ^ (2 * (120 / 2) + 6) + 1) ^ 4 = Q60 by
          rw [hQ60 trivial]]
      linarith only [hCent, hH₁, hB120, hαpos, hαle, hτ4, hle, hHcj]
  have h120C : ∀ H120p : ℝ, B120 ≤ H120p → 4 * (max (1 / 4 * lo.Cent) 0 + H₁) ≤ H120p := by
    intro H120p hle
    rw [max_eq_left (by linarith only [hCent])]
    linarith only [hQ600, hB120, hle]
  -- the estimates at the last three constants
  obtain ⟨CinE, ApU, HU⟩ := HU HcE (lastEntries_Hp B0 B60 DjE HcE) hE δkE δnE lamOpE hHcE
    (hHpcond DjE HcE) (h120C hE h120E.1) (hcond16 DjE HcE hE hHcE h120E.1) hδkE hδkE1 hδnE
    hδnE1 hlOE hlOE1 hδkEC (by rwa [← hQk trivial])
  obtain ⟨ApR, HRE⟩ := HRE CinE
  obtain ⟨ApE, hApE⟩ : ∃ x : ℝ, x = max (max ApU ApR) 0 := ⟨_, rfl⟩
  have hApE0 : 0 ≤ ApE := hApE ▸ le_max_right _ _
  have hApEU : ApU ≤ ApE := hApE ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hApER : ApR ≤ ApE := hApE ▸ (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨cpE, aE, hcpE, haE, HU⟩ := HU CinE A0E ApE lamAE le_rfl hA0E hApEU hlAE.le
  have HRE := HRE ApE hApER
  obtain ⟨Cin2, Ap2₀, -, HRent2⟩ := restart_entry 6 (by norm_num) k hk6 δk2 δn2 lamOp2 Ak
    ⟨hδk2, hδk21⟩ ⟨hδn2, hδn21⟩ ⟨hlO2, hlO21⟩ hAk
  obtain ⟨ApR2, HR2⟩ := HR2 Cin2
  obtain ⟨Ap2, hAp2⟩ : ∃ x : ℝ, x = max (max Ap2₀ ApR2) 0 := ⟨_, rfl⟩
  have hAp20 : 0 ≤ Ap2 := hAp2 ▸ le_max_right _ _
  have hAp2E : Ap2₀ ≤ Ap2 := hAp2 ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hAp2R : ApR2 ≤ Ap2 := hAp2 ▸ (le_max_right _ _).trans (le_max_left _ _)
  have HR2 := HR2 Ap2 hAp2R
  obtain ⟨CinX, ApX₀, -, HRentX⟩ := restart_entry 6 (by norm_num) k hk6 δkX δnX lamOpX Ak
    ⟨hδkX, hδkX1⟩ ⟨hδnX, hδnX1⟩ ⟨hlOX, hlOX1⟩ hAk
  obtain ⟨ApRX, HX⟩ := HX CinX
  obtain ⟨ApX, hApX⟩ : ∃ x : ℝ, x = max (max ApX₀ ApRX) 0 := ⟨_, rfl⟩
  have hApX0 : 0 ≤ ApX := hApX ▸ le_max_right _ _
  have hApXE : ApX₀ ≤ ApX := hApX ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hApXR : ApRX ≤ ApX := hApX ▸ (le_max_right _ _).trans (le_max_left _ _)
  have HX := HX ApX hApXR
  -- the entry logarithms with a fixed guard amplitude
  clear h120 hHpcond h120C
  obtain ⟨Ac₀, hAc₀⟩ : ∃ x : ℝ, x = max (A0E + ApE) (A02 + Ap2) + 1 := ⟨_, rfl⟩
  have hAcE : A0E + ApE ≤ Ac₀ := by
    have := le_max_left (A0E + ApE) (A02 + Ap2)
    linarith only [hαpos, hαle, hτ4, hAc₀, this]
  have hAc2 : A02 + Ap2 ≤ Ac₀ := by
    have := le_max_right (A0E + ApE) (A02 + Ap2)
    linarith only [hαpos, hαle, hτ4, hAc₀, this]
  have hAc1 : 1 ≤ Ac₀ := by linarith only [hA0E, hApE0, hAcE]
  have hgpS : 0 < lo.gp.q ∧ lo.gp.q < 1 ∧ 1 ≤ c ∧ 1 ≤ Ac₀ := ⟨hqE.1, hqE.2, hc1, hAc1⟩
  obtain ⟨CXpE, hCXpE, cvSE, hcvSE, AF0SE, HSE⟩ := restart_sitePairs
    ⟨lo.gp.q, c, Ac₀, kt, c⟩ hgpS lo.aH lo.pow CXe hDpos hCXe
    (HcE 0 + lastEntries_Hp B0 B60 DjE HcE 0) (HcE 60 + lastEntries_Hp B0 B60 DjE HcE 60)
    (HcE 120 + hE) lo.κm lo.κp hκm (by linarith only [hκm4, hκp, hαpos, hαle,
        hτ4]) (refSched k δkE (A0E + ApE)) δkE (A0E + ApE)
    (refSched_valid hk6 hδkE (by linarith only [hA0E,
        hApE0])) (by change 264 < k; omega) (4 / δkE ^ (4 * k))
  obtain ⟨CXp2, hCXp2, cvS2, hcvS2, AF0S2, HS2⟩ := restart_sitePairs
    ⟨lo.gp.q, c, Ac₀, kt, c⟩ hgpS lo.aH lo.pow CXe hDpos hCXe
    (Hc2 0 + lastEntries_Hp B0 B60 Dj2 Hc2 0) (Hc2 60 + lastEntries_Hp B0 B60 Dj2 Hc2 60)
    (Hc2 120 + h2) lo.κm lo.κp hκm (by linarith only [hκm4, hκp, hαpos, hαle,
        hτ4]) (refSched k δk2 (A02 + Ap2)) δk2 (A02 + Ap2)
    (refSched_valid hk6 hδk2 (by linarith only [hA02,
        hAp20])) (by change 264 < k; omega) (4 / δk2 ^ (4 * k))
  -- `H₂`
  obtain ⟨X2, hX2⟩ : ∃ x : ℝ, x = Hn + An + Ac₀ + H₁ + 4 / δn2 ^ (16 * k) + 2 / δn2 +
      2 * lo.κp + 2 * ((⌊lo.κp / lo.κm⌋₊ : ℝ) + 2) ^ 2 * (A02 + 1) + |lo.Cm| +
      200 * (lo.Cent + 3) + 4 * CXpE + 4 * CXp2 + (A0X + ApX + 1) + 1 := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop X2] with H₂ hH₂
  have t1 : 0 ≤ 4 / δn2 ^ (16 * k) := by positivity
  have t2 : 0 ≤ 2 / δn2 := by positivity
  have t3 : 0 ≤ 2 * ((⌊lo.κp / lo.κm⌋₊ : ℝ) + 2) ^ 2 * (A02 + 1) := by
    have : 0 ≤ A02 + 1 := by linarith only [hαpos, hαle, hτ4, hA02]
    positivity
  have t4 := abs_nonneg lo.Cm
  have hH2Hn : Hn ≤ H₂ := by linarith only [hκp, hCent, hH₁, hαpos, hαle, hτ4, hAn, hA0E, hA0X,
      hApE0, hApX0, hAcE, hCXpE, hCXp2, hX2, hH₂, t1, t2, t3, t4]
  have hH2An : An ≤ H₂ := by linarith only [hκp, hCent, hHn, hH₁, hαpos, hαle, hτ4, hA0E, hA0X,
      hApE0, hApX0, hAcE, hCXpE, hCXp2, hX2, hH₂, t1, t2, t3, t4]
  have hH2Ac : Ac₀ ≤ H₂ := by linarith only [hκp, hCent, hHn, hH₁, hαpos, hαle, hτ4, hAn, hA0X,
      hApX0, hCXpE, hCXp2, hX2, hH₂, t1, t2, t3, t4]
  have hH2H1 : H₁ ≤ H₂ := by linarith only [hκp, hCent, hHn, hαpos, hαle, hτ4, hAn, hA0E, hA0X,
      hApE0, hApX0, hAcE, hCXpE, hCXp2, hX2, hH₂, t1, t2, t3, t4]
  have hH2J : 4 / δn2 ^ (16 * k) ≤ H₂ := by linarith only [hκp, hCent, hHn, hH₁, hαpos, hαle, hτ4,
      hAn, hA0E, hA0X, hApE0, hApX0, hAcE, hCXpE, hCXp2, hX2, hH₂, t2, t3, t4]
  have hH2δ : 2 / δn2 ≤ H₂ := by linarith only [hκp, hCent, hHn, hH₁, hαpos, hαle, hτ4, hAn, hA0E,
      hA0X, hApE0, hApX0, hAcE, hCXpE, hCXp2, hX2, hH₂, t1, t3, t4]
  have hH2κ : 2 * lo.κp ≤ H₂ := by linarith only [hCent, hHn, hH₁, hαpos, hαle, hτ4, hAn, hA0E,
      hA0X, hApE0, hApX0, hAcE, hCXpE, hCXp2, hX2, hH₂, t1, t2, t3, t4]
  have hH2A : 2 * ((⌊lo.κp / lo.κm⌋₊ : ℝ) + 2) ^ 2 * (A02 + 1) ≤ H₂ := by linarith only [hκp,
      hCent, hHn, hH₁, hαpos, hαle, hτ4, hAn, hA0E, hA0X, hApE0, hApX0, hAcE, hCXpE, hCXp2, hX2,
      hH₂, t1, t2, t4]
  have hH2Cm : |lo.Cm| + 1 ≤ H₂ := by linarith only [hκp, hCent, hHn, hH₁, hαpos, hαle, hτ4, hAn,
      hA0E, hA0X, hApE0, hApX0, hAcE, hCXpE, hCXp2, hX2, hH₂, t1, t2, t3]
  have hH2C : 200 * (lo.Cent + 3) ≤ H₂ := by linarith only [hκp, hHn, hH₁, hαpos, hαle, hτ4, hAn,
      hA0E, hA0X, hApE0, hApX0, hAcE, hCXpE, hCXp2, hX2, hH₂, t1, t2, t3, t4]
  have hH2XE : 4 * CXpE ≤ H₂ := by linarith only [hκp, hCent, hHn, hH₁, hαpos, hαle, hτ4, hAn,
      hA0E, hA0X, hApE0, hApX0, hAcE, hCXp2, hX2, hH₂, t1, t2, t3, t4]
  have hH2X2 : 4 * CXp2 ≤ H₂ := by linarith only [hκp, hCent, hHn, hH₁, hαpos, hαle, hτ4, hAn,
      hA0E, hA0X, hApE0, hApX0, hAcE, hCXpE, hX2, hH₂, t1, t2, t3, t4]
  have hH2X : A0X + ApX + 1 ≤ H₂ := by linarith only [hκp, hCent, hHn, hH₁, hαpos, hαle, hτ4, hAn,
      hA0E, hApE0, hAcE, hCXpE, hCXp2, hX2, hH₂, t1, t2, t3, t4]
  have hH21 : 1 ≤ H₂ := by linarith only [hκp, hCent, hHn, hH₁, hαpos, hαle, hτ4, hAn, hA0E, hA0X,
      hApE0, hApX0, hAcE, hCXpE, hCXp2, hX2, hH₂, t1, t2, t3, t4]
  obtain ⟨cpR, δjR, a0R, hcpR, hδjR, ha0R, AF0R, HV⟩ := HV ⟨lo.gp.q, c, H₂, kt, c⟩ rfl rfl rfl
    rfl hH21
  obtain ⟨cpN, δjN, a0N, hcpN, hδjN, ha0N, AF0N, HN⟩ := HN An hAn Ce hCe
    ⟨lo.gp.q, c, H₂, kt, c⟩ hq hc1 hH21
  obtain ⟨cvRE, hcvRE, AF0RE, HRE⟩ := HRE ⟨lo.gp.q, c, H₂, kt, c⟩ rfl rfl rfl rfl hH21
  obtain ⟨cvR2, hcvR2, AF0R2, HR2⟩ := HR2 ⟨lo.gp.q, c, H₂, kt, c⟩ rfl rfl rfl rfl hH21
  obtain ⟨cvX, hcvX, AF0X, HX⟩ := HX H₂ hH2X
  obtain ⟨AF0E, HE⟩ := HE ⟨lo.gp.q, c, H₂, kt, c⟩ rfl rfl rfl rfl
  refine Eventually.of_forall fun Hs => ?_
  obtain ⟨C1s, hC1s⟩ : ∃ x : ℝ, x = max C1R (max C1N C1E) := ⟨_, rfl⟩
  have hC1sR : C1R ≤ C1s := hC1s ▸ le_max_left _ _
  have hC1sN : C1N ≤ C1s := hC1s ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hC1sE : C1E ≤ C1s := hC1s ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hC1s0 : 0 < C1s := by linarith only [hαpos, hαle, hτ4, hC1R, hC1sR]
  filter_upwards [eventually_ge_atTop (62 * C1s + 4000 * (lo.D₂ + 1) + 2 * max Clog 0 + 1)]
    with C₁ hC₁
  refine Eventually.of_forall fun D₁ => ?_
  obtain ⟨Rss, hRss⟩ : ∃ x : ℝ, x = max RsR (max RsN 10) := ⟨_, rfl⟩
  have hRssR : RsR ≤ Rss := hRss ▸ le_max_left _ _
  have hRssN : RsN ≤ Rss := hRss ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hRss10 : 10 ≤ Rss := hRss ▸ (le_max_right _ _).trans (le_max_right _ _)
  filter_upwards [eventually_ge_atTop Rss] with Rs hRs
  refine Eventually.of_forall fun c₂ => ?_
  filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with c₃ ⟨hc₃, hc₃1⟩
  filter_upwards [eventually_ge_atTop (200 + 4 * CXp2 + CXe)] with H₃ hH₃
  intro e _
  obtain ⟨cvm, hcvm⟩ : ∃ x : ℝ, x = min (min (min (min cpR cpN) (min cpE cvolE))
      (min (min cvRE cvR2) (min cvX cvSE))) (min cvS2 (1 / 8)) := ⟨_, rfl⟩
  have hcvm0 : 0 < cvm := by
    rw [hcvm]
    exact lt_min (lt_min (lt_min (lt_min hcpR hcpN) (lt_min hcpE hcvolE))
      (lt_min (lt_min hcvRE hcvR2) (lt_min hcvX hcvSE))) (lt_min hcvS2 (by norm_num))
  filter_upwards [Ioc_mem_nhdsGT hcvm0] with cv ⟨hcv0, hcv⟩
  rw [hcvm] at hcv
  simp only [le_min_iff] at hcv
  obtain ⟨⟨⟨⟨hcvR, hcvN⟩, hcvU, hcvEn⟩, ⟨hcvRe, hcvR2'⟩, hcvX', hcvSE'⟩, hcvS2', hcv8⟩ := hcv
  obtain ⟨AFm, hAFm⟩ : ∃ x : ℝ, x = max (max (max (max AF0R AF0N) (max AF0RE AF0R2))
      (max AF0X AF0E)) (max AF0SE AF0S2) := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop AFm] with AF hAF
  rw [hAFm] at hAF
  simp only [max_le_iff] at hAF
  obtain ⟨⟨⟨⟨hAFR, hAFN⟩, hAFRE, hAFR2⟩, hAFX, hAFE⟩, hAFSE, hAFS2⟩ := hAF
  obtain ⟨N0R, HV⟩ := HV AF hAFR
  obtain ⟨N0N, HN⟩ := HN AF hAFN
  obtain ⟨N0RE, HRE⟩ := HRE AF hAFRE
  obtain ⟨N0R2, HR2⟩ := HR2 AF hAFR2
  obtain ⟨N0X, HX⟩ := HX AF hAFX
  obtain ⟨N0E, HE⟩ := HE AF hAFE
  obtain ⟨N0SE, HSE⟩ := HSE AF hAFSE
  obtain ⟨N0S2, HS2⟩ := HS2 AF hAFS2
  obtain ⟨N0m, hN0m⟩ : ∃ x : ℝ, x = max (max (max (max N0R N0N) (max N0RE N0R2))
      (max N0X N0E)) (max N0SE N0S2) := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop N0m] with N0 hN0
  rw [hN0m] at hN0
  simp only [max_le_iff] at hN0
  obtain ⟨⟨⟨⟨hN0R, hN0N⟩, hN0RE, hN0R2⟩, hN0X, hN0E⟩, hN0SE, hN0S2⟩ := hN0
  -- `M`
  obtain ⟨a0m, ha0m⟩ : ∃ x : ℝ, x = min a0R (min a0N (min aE (sJ / 2))) := ⟨_, rfl⟩
  have ha0m0 : 0 < a0m := by
    rw [ha0m]
    exact lt_min ha0R (lt_min ha0N (lt_min haE (by linarith only [hsJ])))
  have ha0mR : a0m ≤ a0R := ha0m ▸ min_le_left _ _
  have ha0mN : a0m ≤ a0N := ha0m ▸ (min_le_right _ _).trans (min_le_left _ _)
  have ha0mE : a0m ≤ aE := ha0m ▸ (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have ha0mJ : a0m ≤ sJ / 2 := ha0m ▸ (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = min (min (min δjR δjN) (a0m / 2))
      (min (min (1 / (|m₀| + 1)) (min lo.ρ₀ lo.κm)) 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact lt_min (lt_min (lt_min hδjR hδjN) (by linarith only [ha0m0]))
      (lt_min (lt_min (by positivity) (lt_min hρ0 hκm)) one_pos)
  have hδjR' : δ ≤ δjR := hδ ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδjN' : δ ≤ δjN := hδ ▸ (min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _))
  have hδa : δ ≤ a0m / 2 := hδ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hδm : δ ≤ 1 / (|m₀| + 1) := hδ ▸ (min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _))
  have hδρ : δ ≤ min lo.ρ₀ lo.κm := hδ ▸ (min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _))
  have hδ1 : δ ≤ 1 := hδ ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hC₁1 : 1 < C₁ := by
    have := le_max_right Clog 0
    linarith only [hD₂, hαpos, hαle, hτ4, hC1R, hC1sR, hC₁, this]
  have hRs1 : 1 < Rs := by linarith only [hαpos, hαle, hτ4, hRss10, hRs]
  have hH₃0 : 0 ≤ H₃ := by linarith only [hCXe, hαpos, hαle, hτ4, hCXp2, hH₃]
  have hBq : 1 ≤ H₃ + lo.Cq + 1 := by linarith only [hCq, hCXe, hαpos, hαle, hτ4, hCXp2, hH₃]
  obtain ⟨ΛX, hΛX0⟩ : ∃ x : ℝ, x = Real.log (1 + (lastEntries_Hp B0 B60 Dj2 Hc2 0 +
      lastEntries_Hp B0 B60 Dj2 Hc2 60 + h2)) + Real.log (1 + Ap2) / lamA2 + 1 := ⟨_, rfl⟩
  filter_upwards [lastEntries_rows (B := lo.Cq + 1) (C₁ := C₁) (Rs := Rs) (D₂ := lo.D₂) (δ := δ)
      (Rm := Rss) (ε := τ / 200) (by linarith only [hCq, hαpos, hαle,
          hτ4]) hC₁1 hRs1 hD₂ hδ0 (by linarith only [hαpos, hαle, hτ4, hRss10]) (by positivity),
    cen_last_rows (C₁ := C₁) (R := Rs) (B := H₃ + lo.Cq + 1) (c₃ := c₃) (δ := 1 / 10 ^ 5) hC₁1
      hRs1 hBq hc₃ (by norm_num),
    eventually_ge_atTop (8 : ℝ), eventually_ge_atTop lo.κp,
    Real.tendsto_log_atTop.eventually_ge_atTop ΛX] with M hrows hlast hM8 hMκ hΛX
  intro h hok
  obtain ⟨pr, hpr⟩ : ∃ pr : CenPar, pr = ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF,
    N0⟩ := ⟨_, rfl⟩
  rw [← hpr] at hok ⊢
  have prk : pr.k = k := by rw [hpr]
  have prH1 : pr.H₁ = H₁ := by rw [hpr]
  have prτ : pr.τ = τ := by rw [hpr]
  have prα : pr.α = α := by rw [hpr]
  have prH2 : pr.H₂ = H₂ := by rw [hpr]
  have prC1 : pr.C₁ = C₁ := by rw [hpr]
  have prRs : pr.Rs = Rs := by rw [hpr]
  have prc3 : pr.c₃ = c₃ := by rw [hpr]
  have prH3 : pr.H₃ = H₃ := by rw [hpr]
  have prcv : pr.cv = cv := by rw [hpr]
  have prAF : pr.AF = AF := by rw [hpr]
  have prN0 : pr.N0 = N0 := by rw [hpr]
  obtain ⟨J, hJ⟩ : ∃ J, J = pr.J M := ⟨_, rfl⟩
  have hJc : J = cenJ C₁ Rs M := by
    rw [hJ]
    change cenJ pr.C₁ pr.Rs M = _
    rw [prC1, prRs]
  obtain ⟨hM1, hΛ, hJ2, hlast1, hΛT, hrow⟩ := hrows
  rw [← hJc] at hJ2 hlast1 hrow
  have hM0 : 0 < M := by linarith only [hαpos, hαle, hτ4, hM8]
  have hΛ0 : 0 < Real.log M := by linarith only [hαpos, hαle, hτ4, hΛ]
  obtain ⟨K, hKdef⟩ : ∃ K, K = h.K M := ⟨_, rfl⟩
  have hrange : CenRange (lo.Cq + 1) M K (pVol h.L) := hKdef ▸ hok.range.1
  obtain ⟨hK1, hKM, hKδ, -, -, -⟩ := hrow _ _ hrange
  have hK0 : 0 < K := by linarith only [hαpos, hαle, hτ4, hK1]
  -- the scalars of (33.9)
  have hTlast0 : 0 ≤ lastTime M := hΛ0.le.trans hΛT
  have hTlastM : lastTime M ≤ M := by
    unfold lastTime dPow
    refine mul_le_of_le_one_right hM0.le ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (Real.one_le_rpow (by linarith only [hαpos, hαle, hτ4, hM8]) (by norm_num)) (by norm_num)
  have hlev0 : 0 ≤ levelTime C₁ Rs M J := by
    unfold levelTime
    exact mul_nonneg (mul_nonneg (by linarith only [hαpos, hαle, hτ4,
        hC₁1]) hΛ0.le) (pow_nonneg (by linarith only [hαpos, hαle, hτ4, hRss10, hRs]) _)
  have hKlow : M / (2 * (H₃ + lo.Cq + 1) * (1 + Real.log M)) ≤ K := by
    have h1 := hrange.2.1
    rw [div_le_iff₀ hΛ0] at h1
    rw [div_le_iff₀ (mul_pos (by linarith only [hCq, hCXe, hαpos, hαle, hτ4, hCXp2,
        hH₃]) (by linarith only [hαpos, hαle, hτ4, hΛ]))]
    have h2' : (lo.Cq + 1) * K * Real.log M ≤ K * (2 * (H₃ + lo.Cq + 1) * (1 + Real.log M)) := by
      have e : (lo.Cq + 1) * K * Real.log M = K * ((lo.Cq + 1) * Real.log M) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (by linarith only [hCq, hCXe, hαpos, hαle, hτ4, hCXp2, hH₃]) (by linarith only [
            hαpos, hαle, hτ4]) hΛ0.le (by linarith only [hCq, hCXe, hαpos, hαle, hτ4, hCXp2,
            hH₃])) hK0.le
    exact h1.trans h2'
  have hsc := (hlast K hKlow).1
  rw [← hJc] at hsc
  have hlogZ : h.logZ pr M = H₃ * (levelTime C₁ Rs M J + √(lastTime M) + lastTime M / √K +
      Real.log M) := by
    rw [hKdef, hJ]
    unfold CenHost.logZ
    rw [prC1, prRs, prH3]
  have hscal := lastEntries_scalar (B := H₃ + lo.Cq + 1) hc₃ (by linarith only [hαpos, hαle, hτ4,
      hM8]) hΛ hH₃0
    (by linarith only [hCq, hαpos, hαle, hτ4]) hlev0 hK0 hsc
  refine ⟨?_, by rw [hlogZ]; exact hscal.1, by rw [hlogZ]; exact hscal.2⟩
  -- the run
  have hR := hok.coh
  have hRJ : h.R.J = J + 1 := hJ ▸ hok.comp.1
  have hγ0 : (h.R.leg 0).γ = 1 / K := hKdef ▸ hok.scale.2
  have hγ : ∀ i, (h.R.leg i).γ = 1 / K := fun i => (hR.2.2.1 i).2.1.trans hγ0
  have hγK : ∀ i, 1 / (h.R.leg i).γ = K := fun i => by rw [hγ, one_div_one_div]
  have hγp : ∀ i, 0 < (h.R.leg i).γ := fun i => by rw [hγ]; positivity
  obtain ⟨Ng, hH⟩ := hok.hyps
  have hH' : ∀ i, RunHyps (h.R.leg i) ⟨lo.gp.q, c, H₂, kt, c⟩ lo.aH Ng N0 AF lo.pow := by
    intro i
    have h1 := hH i
    rw [prN0, prAF] at h1
    exact h1
  -- the times
  have hTmono : ∀ p q, p ≤ q → tN h.R p ≤ tN h.R q := fun p q hpq =>
    chain_time_mono _ (hR.1.monotone hpq)
  have hTlo : ∀ p, Real.log M ≤ tN h.R p := fun p =>
    hok.start.1.trans (hTmono 0 p (Nat.zero_le _))
  have hT0' : ∀ p, 0 ≤ tN h.R p := fun p => hΛ0.le.trans (hTlo p)
  have hlev : ∀ p, 1 ≤ p → p ≤ J → tN h.R p = levelTime C₁ Rs M p := by
    intro p h1 h2'
    have h3 := hok.nodes.1 p h1 (hJ ▸ h2')
    rwa [prC1, prRs] at h3
  have hTfin : tN h.R (J + 1) = lastTime M := by
    have h3 := hok.nodes.2.1
    rwa [← hJ] at h3
  have hretn : h.R.ret (J + 1) < h.n := hJ ▸ hok.nodes.2.2
  have hTup : ∀ p, p ≤ J + 1 → tN h.R p ≤ lastTime M := fun p hp => hTfin ▸ hTmono p _ hp
  have hTC : ∀ p, 1 ≤ p → p ≤ J → C₁ * Real.log M ≤ tN h.R p := by
    intro p h1 h2'
    rw [hlev p h1 h2']
    unfold levelTime
    exact le_mul_of_one_le_right (mul_nonneg (by linarith only [hαpos, hαle, hτ4,
        hC₁1]) hΛ0.le) (one_le_pow₀ hRs1.le)
  have hJ1 : 1 ≤ J := by omega
  have hTJ : tN h.R J = levelTime C₁ Rs M J := hlev J hJ1 le_rfl
  have hTJlast : Rss * tN h.R J ≤ lastTime M := hTJ ▸ hlast1
  have hTJlt : tN h.R J < tN h.R (J + 1) := by
    rw [hTfin]
    have h1 : 0 < tN h.R J := lt_of_lt_of_le hΛ0 (hTlo J)
    have h2' : 10 * tN h.R J ≤ Rss * tN h.R J := mul_le_mul_of_nonneg_right hRss10 h1.le
    linarith only [hαpos, hαle, hτ4, hΛ, hΛT, hTJlast, h2']
  have hretJ : h.R.ret J < h.R.ret (J + 1) := hR.1 (Nat.lt_succ_self J)
  -- the premises of §18.2 at the run
  obtain ⟨rk, hP⟩ := lastEntries_host_premises (lo := lo.warm kt c H₂) (pr := pr) hok
    (C1 := C1s) (Rs := Rss) (cp := min cpR (min cpN cpE)) (δj := min δjR δjN) (a0 := a0m)
    (δ := δ) (by rw [prC1]; exact hC₁1) (by rw [prRs]; exact hRs1) (by rw [prcv]; linarith only [
        hcv8])
    hC1s0 (by
      rw [prC1]
      have := le_max_right Clog 0
      linarith only [hD₂, hαpos, hαle, hτ4, hC₁,
          this]) (by rw [prRs]; exact hRs) (by rw [prcv]; exact le_min hcvR (le_min hcvN hcvU))
    ha0m0 hδ1 (le_min hδjR' hδjN') hδa (by linarith only [hαpos, hαle, hτ4,
        hM8]) hΛ (by rw [← hJ]; exact hJ2)
    (by rw [← hJ, prC1, prRs]; exact hlast1) hΛT (by
      intro K' p' hr
      rw [← hJ, prτ, prC1, prRs]
      exact hrow K' p' hr)
  obtain ⟨Rc, hRc⟩ : ∃ Rc : LegRun h.L h.n h.Ωs, Rc = runEst_cut h.R := ⟨_, rfl⟩
  rw [← hRc, prH1, prτ, prk] at hP
  have hRcleg : Rc.leg = h.R.leg := by rw [hRc]; rfl
  have hRcret : Rc.ret = h.R.ret := by rw [hRc]; rfl
  have hRcJ : Rc.J = J + 1 := by rw [hRc]; exact hRJ
  have hRcdat : ∀ ω i j, Rc.datAt ω i j = h.R.datAt ω i j := fun ω i j => by rw [hRc]; rfl
  have hRcleg' : ∀ ω i j, Rc.legQ ω i j = h.R.legQ ω i j := fun ω i j => by rw [hRc]; rfl
  have hRcu : ∀ ω, Rc.uStop ω = h.R.uStop ω := fun ω => by rw [hRc]; rfl
  have hRcgood : ∀ ω i, RetGood Rc ω h.cg (tN h.R) α lo.gp.q Hn An k S h.ms lo.ρ₀ lo.κm i ↔
      RetGood h.R ω h.cg (tN h.R) α lo.gp.q Hn An k S h.ms lo.ρ₀ lo.κm i := fun ω i => by
    rw [hRc]
    exact lastEntries_good_cut
  obtain ⟨hcR, hcomp, hHop, hTdef, hT0eq, hC1T, hratio, hlogγ, hTJp, hγl, hcpγ, hδjγ, ha0γ,
    hord, hsep, hacc, hcg, hAm, hent⟩ := hP
  have hHc' : ∀ i, RunHyps (Rc.leg i) ⟨lo.gp.q, c, H₂, kt, c⟩ lo.aH Ng N0 AF lo.pow := fun i => by
    rw [hRcleg]
    exact hH' i
  have hPfull : lastEntries_Premises (lo.warm kt c H₂) H₁ τ C1s Rss (min cpR (min cpN cpE))
      (min δjR δjN) a0m k Rc (tN h.R 0) (tN h.R) rk h.cg h.G0 h.ms h.warm :=
    ⟨hcR, hcomp, hHop, hTdef, hT0eq, hC1T, hratio, hlogγ, hTJp, hγl, hcpγ, hδjγ, ha0γ, hord,
      hsep, hacc, hcg, hAm, hent⟩
  -- the run estimates
  have hrun : h.μ {ω | ω ∈ h.warm ∧ ∃ i ∈ Finset.Icc 1 (J + 1), h.Reach ω i ∧
      ¬ RetGood h.R ω h.cg (tN h.R) α lo.gp.q Hn An k S h.ms lo.ρ₀ lo.κm i} ≤
      ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-75 : ℝ)) := by
    have hU : runEst_UnifAt (lo.warm kt c H₂) k H₁ τ α Hn An C1R RsR cpR δjR a0R AF N0 S := by
      intro l _ n Ωs _ P _ R Ng' tw T rk' cg G0 m A hR' hH''
      exact HV l n Ωs P R Ng' tw T rk' cg G0 m A hR' fun i =>
        lastTracks_runHyps_mono (hH'' i) hN0R
    have hPR := lastEntries_premises_mono (lo.warm kt c H₂) k Rc (tN h.R 0) (tN h.R) rk h.cg h.G0
      h.ms h.warm (C1' := C1R) (Rs' := RsR) (cp' := cpR) (δj' := δjR) (a0' := a0R) hC1sR hRssR
      (min_le_left _ _) (min_le_left _ _) ha0mR (hT0' 0) hT0' hPfull
    have h1 := lastEntries_runEst (lo := lo.warm kt c H₂) (pr := pr) hok (S := S) (Hn := Hn)
      (An := An) (C1 := C1R) (Rs := RsR) (cp := cpR) (δj := δjR) (a0 := a0R)
      (by rw [prk, prH1, prτ, prα, prAF, prN0]; exact hU) (rk := rk)
      (by rw [prH1, prτ, prk, ← hRc]; exact hPR)
    rw [prα, prk, ← hJ] at h1
    exact h1
  clear HV
  -- the estimates of §18.2 on the legs
  have hUn := HU (min cpR (min cpN cpE)) a0m (lt_min hcpR (lt_min hcpN hcpE))
    ((min_le_right _ _).trans (min_le_right _ _)) ha0m0 ha0mE ⟨lo.gp.q, c, H₂, kt, c⟩ rfl C1s Rss
    hC1sE (by linarith only [hαpos, hαle, hτ4,
        hRss10]) AF N0 h.L h.n h.Ωs Rc Ng (tN h.R 0) (tN h.R) rk h.cg h.G0 h.ms h.warm hcR
    hHc' hHop hTdef hT0eq hC1T hratio hlogγ hTJp hγl hcpγ ha0γ hord hsep hacc hcg hent
  obtain ⟨hStart0, hTrans⟩ := hUn
  rw [hRcleg] at hStart0
  have hTr : ∀ ω ∈ h.warm, ∀ i ∈ Finset.Icc 1 (J + 1),
      RetGood h.R ω h.cg (tN h.R) α lo.gp.q Hn An k S h.ms lo.ρ₀ lo.κm i →
      LegTransfer (h.R.datAt ω (i - 1) (h.R.ret i)) ((h.R.leg i).dat ω 0) lo.κm lo.κp k Ce
        (2 * (rk (i - 1) : ℝ) * (h.R.leg 0).γ) (min lo.ρ₀ lo.κm) τ (tN h.R i)
        (fun j => Cj j * (1 + S j) ^ (2 * j + 6)) Ak ∧
      ∀ env : ℝ, Real.exp (7 * τ * tN h.R i) ≤ env →
        LegStart ((h.R.leg i).dat ω 0) (h.R.leg 0).γ (tN h.R i) k δkE δnE CiE A0E ApE lamAE
          lamOpE 6 HcE (lastEntries_Hp B0 B60 DjE HcE) hE CinE env
          ((2 + 7 * τ) * tN h.R i + Real.log 2) (7 * τ * tN h.R i) := by
    intro ω hω i hi hgood
    have h1 := hTrans ω hω i (by rw [hRcJ]; exact hi) ((hRcgood ω i).2 hgood)
    rw [hRcleg, hRcret] at h1
    rw [hRcdat] at h1
    exact h1
  clear HU
  -- the node comparisons of §18.2
  have hnodes : h.μ (h.warm ∩ {ω | (∀ i ∈ Finset.Icc 1 (J + 1), h.Reach ω i ∧
        RetGood h.R ω h.cg (tN h.R) α lo.gp.q Hn An k S h.ms lo.ρ₀ lo.κm i) ∧
      ¬ ∀ p < J + 1, ∀ j ≤ h.R.ret (p + 1) - h.R.ret p,
        (∀ G : Spatial.CellGrid h.L,
          G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / (h.R.leg 0).γ) ((h.R.leg p).t j)) →
          LegComp ((h.R.leg p).dat ω j) (Spatial.ellAt (1 / (h.R.leg 0).γ) ((h.R.leg p).t j)) G
            lo.κm lo.κp mlo mhi b' B' Cε Rst W) ∧
        OpNormLe (analyticQ ((h.R.leg p).dat ω j).G ((h.R.leg p).dat ω j).β) (3 / 32)}) ≤
      ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-(lo.pow - 2))) := by
    have hPN := lastEntries_premises_mono (lo.warm kt c H₂) k Rc (tN h.R 0) (tN h.R) rk h.cg h.G0
      h.ms h.warm (C1' := C1N) (Rs' := RsN) (cp' := cpN) (δj' := δjN) (a0' := a0N) hC1sN hRssN
      ((min_le_right _ _).trans (min_le_left _ _)) (min_le_right _ _) ha0mN (hT0' 0) hT0' hPfull
    obtain ⟨-, -, -, -, -, hC1TN, hratioN, -, -, -, hcpγN, hδjγN, ha0γN, -⟩ := hPN
    have hjump : ∀ i < Rc.J, ∀ ω ∈ h.warm,
        RetGood Rc ω h.cg (tN h.R) α lo.gp.q Hn An k S h.ms lo.ρ₀ lo.κm (i + 1) →
        OpNormLe (Rc.legQ ω (i + 1) (Rc.ret (i + 1)) - Rc.legQ ω i (Rc.ret (i + 1)))
          (2 * Ce * ((rk i : ℝ) * (Rc.leg 0).γ)) ∧
        ∀ (x₀ y₀ : ZMod h.L) (Rr : ℕ),
          min lo.ρ₀ lo.κm * ellOf (Rc.datAt ω i (Rc.ret (i + 1))) ≤ Rr →
          Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr, ‖(Rc.datAt ω (i + 1) (Rc.ret (i + 1))).ν a -
            (Rc.datAt ω i (Rc.ret (i + 1))).ν a‖ ^ 2) ≤
            2 * Ce * ((rk i : ℝ) * (Rc.leg 0).γ) * Rr := by
      intro i hi ω hω hgood
      rw [hRcleg', hRcleg', hRcret, hRcdat, hRcdat, hRcleg]
      rw [hRcJ] at hi
      obtain ⟨cg', -, -, -, -, hQ, -, -, hν, -⟩ :=
        (hTr ω hω (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) ((hRcgood ω _).1 hgood)).1
      have hds : (h.R.leg (i + 1)).dat ω 0 = h.R.datAt ω (i + 1) (h.R.ret (i + 1)) := by
        unfold LegRun.datAt
        rw [Nat.sub_self]
      simp only [Nat.add_sub_cancel] at hQ hν
      rw [hds] at hQ hν
      have e' : Ce * (2 * (rk i : ℝ) * (h.R.leg 0).γ) = 2 * Ce * ((rk i : ℝ) * (h.R.leg 0).γ) := by
        ring
      rw [e'] at hQ hν
      exact ⟨hQ, hν⟩
    have h1 := HN h.L h.n h.Ωs h.P Rc Ng (tN h.R 0) (tN h.R) rk h.cg h.G0 h.ms h.warm hcR
      (fun i => lastTracks_runHyps_mono (hHc' i) hN0N) hcomp hHop hTdef hT0eq hC1TN hratioN hlogγ
      hTJp hγl hcpγN hδjγN ha0γN hord hsep hacc hcg hAm
      (fun ω hω => ⟨(hent ω hω).1, (hent ω hω).2.2⟩) hjump
    have hprob : h.μ h.warm ≤ 1 := by
      have : IsProbabilityMeasure (gridMeasure (ι := Site h.L) h.P) := by
        unfold gridMeasure stdGauss
        infer_instance
      exact prob_le_one (μ := gridMeasure (ι := Site h.L) h.P)
    have h2' := h1.trans (mul_le_of_le_one_right zero_le hprob)
    refine le_trans (le_of_eq ?_) h2'
    have e1 : h.μ = gridMeasure h.P := rfl
    rw [← e1]
    congr 2
    ext ω
    simp only [Set.mem_ofPred_eq, hRcJ, hRcleg, hRcret, hRcu]
    refine and_congr_left' (forall₂_congr fun i _ => and_congr_right' ?_)
    exact (hRcgood ω i).symm
  clear HN
  -- the data of the legs
  have hk0 : ∀ p, (h.R.leg p).k₀ = h.R.ret p := hR.2.1
  have htj : ∀ p j, (h.R.leg p).t j = gridTime (h.R.leg 0).g (h.R.ret p + j) :=
    lastTracks_leg_t h.R hR
  have ht0 : ∀ p, (h.R.leg p).t 0 = tN h.R p := fun p => by
    rw [htj, Nat.add_zero]
    rfl
  have htge : ∀ p j, tN h.R p ≤ (h.R.leg p).t j := fun p j => by
    rw [htj]
    exact chain_time_mono _ (Nat.le_add_right _ _)
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, N = fun p => h.R.ret (p + 1) - h.R.ret p := ⟨_, rfl⟩
  have hNp : ∀ p, h.R.ret p + N p = h.R.ret (p + 1) := fun p => by
    rw [hN]
    have := hR.1.monotone (show p ≤ p + 1 by omega)
    dsimp only
    omega
  have hretn : h.R.ret (J + 1) < h.n := by
    rw [hJ]
    exact hok.nodes.2.2
  have hNn : ∀ p ≤ J, (h.R.leg p).k₀ + (N p + 1) ≤ h.n := by
    intro p hp
    have h1 := hR.1.monotone (show p + 1 ≤ J + 1 by omega)
    have h2' := hNp p
    rw [hk0]
    omega
  have htlast : ∀ p ≤ J, ∀ j ≤ N p, (h.R.leg p).t j ≤ lastTime M := by
    intro p hp j hj
    rw [← hTfin, htj]
    refine chain_time_mono _ ?_
    have h1 := hR.1.monotone (show p + 1 ≤ J + 1 by omega)
    have h2' := hNp p
    omega
  have hlog2 : ∀ p j, 0 ≤ Real.log (2 + ((h.R.leg p).t j - (h.R.leg p).t 0)) := fun p j =>
    Real.log_nonneg (by have := htge p j; rw [ht0]; linarith only [hαpos, hαle, hτ4, this])
  have hlogγp : ∀ p, Real.log (1 / (h.R.leg p).γ) ≤ tN h.R p := fun p => by
    rw [hγK]
    exact (Real.log_le_log hK0 hKM).trans (hTlo p)
  have hvol : ∀ p (cvl : ℝ), cv ≤ cvl → pVol h.L ≤ cvl / (h.R.leg p).γ := by
    intro p cvl hle
    rw [hγ p, div_div_eq_mul_div, div_one]
    have h1 := hok.vol.1
    rw [prcv, ← hKdef] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hle hK0.le)
  have hinner : ∀ p ω k', innerGuard (h.R.leg p) ω k' ⊆ (h.R.leg p).guard ω k' := by
    intro p ω k'
    have h1 := (hH' p).1
    refine innerGuard_subset (h.R.leg p) (hH' p).2.1.2 (hγp p) ?_ ?_ ?_ ?_ ?_ ω k'
    all_goals rw [h1]
    · exact hqE.1.le
    · exact zero_le_one.trans hc1
    · exact hH21
    · exact hkt0
    · exact zero_le_one.trans hc1
  -- the grids of the recovery
  have hgrid : ∀ p j, ∃ G : Spatial.CellGrid h.L,
      G.Comparable (1 / 2) 2 (Spatial.ellAt K ((h.R.leg p).t j)) ∧ ∀ I, IsRect (cellSet G I) := by
    intro p j
    refine highImprove_grid h.L _ ?_
    unfold Spatial.ellAt
    have h1 : 0 ≤ (h.R.leg p).t j := (hT0' p).trans (htge p j)
    exact one_le_mul_of_one_le_of_one_le hK1 (Real.one_le_exp (by linarith only [h1]))
  choose Gs hGsc hGsr using hgrid
  have hGs : ∀ p j, (Gs p j).Comparable (1 / 2) 2
      (Spatial.ellAt (1 / (h.R.leg p).γ) ((h.R.leg p).t j)) := fun p j => by
    rw [hγK]
    exact hGsc p j
  have hGsκ : ∀ p j, (Gs p j).Comparable lo.κm lo.κp
      (Spatial.ellAt (1 / (h.R.leg p).γ) ((h.R.leg p).t j)) := fun p j => by
    have h0 : 0 < Spatial.ellAt (1 / (h.R.leg p).γ) ((h.R.leg p).t j) := by
      rw [hγK]
      exact mul_pos hK0 (Real.exp_pos _)
    exact lastTracks_comparable_mono (Gs p j) h0.le (by linarith only [hκm4, hαpos, hαle,
        hτ4]) (by linarith only [hκp, hαpos, hαle, hτ4]) (hGs p j)
  -- the comparisons at a node and their measurability
  obtain ⟨Cmp, hCmp⟩ : ∃ Cmp : Finset ℝ → ℕ → ℕ → h.Ω → Prop, Cmp = fun W' p j ω =>
      (∀ G : Spatial.CellGrid h.L, G.Comparable (1 / 2) 2
          (Spatial.ellAt (1 / (h.R.leg p).γ) ((h.R.leg p).t j)) →
        LegComp ((h.R.leg p).dat ω j) (Spatial.ellAt (1 / (h.R.leg p).γ) ((h.R.leg p).t j)) G
          lo.κm lo.κp mlo mhi b' B' Cε Rst W') ∧
      OpNormLe (analyticQ ((h.R.leg p).dat ω j).G ((h.R.leg p).dat ω j).β) (3 / 32) := ⟨_, rfl⟩
  have hCmpm : ∀ W' p j, MeasurableSet[gridPast ((h.R.leg p).k₀ + j)] {ω | Cmp W' p j ω} := by
    intro W' p j
    have h1 := lastTracks_trk_meas h.R hR _ lo.aH Ng N0 AF lo.pow hH' p j
      (Spatial.ellAt (1 / (h.R.leg p).γ) ((h.R.leg p).t j)) lo.κm lo.κp mlo mhi b' B' Cε Rst W'
    have h2' := @lastTracks_opNorm_meas _ _ h.Ω (gridPast ((h.R.leg p).k₀ + j)) _
      (lastTracks_datG_meas (h.R.leg p) _ lo.aH Ng N0 AF lo.pow (hH' p) j)
      (remVar (h.R.leg p).γ ((h.R.leg p).t j)) (3 / 32)
    rw [← hk0 p] at h1
    rw [hCmp]
    exact h1.inter h2'
  have hCmpW : ∀ W' ⊆ W, ∀ p j ω, Cmp W p j ω → Cmp W' p j ω := by
    intro W' hsub p j ω hc
    rw [hCmp] at hc ⊢
    exact ⟨fun G hG => ⟨(hc.1 G hG).1, fun w hw => (hc.1 G hG).2 w (hsub hw)⟩, hc.2⟩
  -- the three estimates on a leg: envelope, recovery and entry logarithms
  have hEnv : ∀ p (ie : ℝ) (τ' : h.Ω → ℕ) (A : Set h.Ω), (h.R.leg p).IsStop τ' →
      (h.R.leg p).AliveBefore τ' → MeasurableSet[gridPast ((h.R.leg p).k₀ + 0)] A →
      (∀ ω ∈ A, 0 < τ' ω ∧ ∀ x, max ‖((h.R.leg p).dat ω 0).ν x‖
        (1 / ((h.R.leg p).dat ω 0).y x) ≤ Real.exp ie) →
      CondFail h.L (gridMeasure h.P) A {ω | ∃ j, 0 ≤ j ∧ j < τ' ω ∧
        ¬ EnvLe ((h.R.leg p).dat ω j)
          (ie + CXe * (√(1 + ((h.R.leg p).t j - (h.R.leg p).t 0)) +
            ((h.R.leg p).t j - (h.R.leg p).t 0) * √(h.R.leg p).γ))
          (CXe * (1 + Real.log (2 + ((h.R.leg p).t j - (h.R.leg p).t 0))))} lo.pow :=
    fun p ie τ' A h1 h2' h3 h4 => HE h.L h.n h.Ωs h.P (h.R.leg p) Ng τ' 0 ie A
      (lastTracks_runHyps_mono (hH' p) hN0E) (hvol p cvolE hcvEn) h1 h2' h3 h4
  clear HE
  -- the union bound
  have hV : 0 < (h.L : ℝ) ^ 2 := by
    have : (0 : ℝ) < (h.L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)
    positivity
  have hpV : 100 * lastTime M ≤ 1 + Real.log ((h.L : ℝ) ^ 2) := hok.vol.2
  have hVlog := Real.log_le_sub_one_of_pos hV
  have hΛ1T : 1 ≤ lastTime M := hΛ.trans hΛT
  have hV100 : 100 ≤ (h.L : ℝ) ^ 2 := by linarith only [hΛ, hΛT, hpV, hVlog]
  have hJT : (J : ℝ) ≤ lastTime M := by
    have h1 : (J : ℝ) ≤ Rs ^ (J - 1) := by
      have h2' : J - 1 < 2 ^ (J - 1) := Nat.lt_two_pow_self
      have h3 : J ≤ 2 ^ (J - 1) := by omega
      have h4 : (J : ℝ) ≤ 2 ^ (J - 1) := by exact_mod_cast h3
      exact h4.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [hαpos, hαle, hτ4, hRss10,
          hRs]) _)
    have h5 : Rs ^ (J - 1) ≤ levelTime C₁ Rs M J := by
      unfold levelTime
      refine le_mul_of_one_le_left (pow_nonneg (by linarith only [hαpos, hαle, hτ4, hRss10,
          hRs]) _) ?_
      exact one_le_mul_of_one_le_of_one_le hC₁1.le hΛ
    exact (h1.trans h5).trans (hTJ ▸ hTup J (by omega))
  have hJV : (J : ℝ) + 2 ≤ (h.L : ℝ) ^ 2 := by linarith only [hαpos, hαle, hτ4, hΛ, hΛT, hpV,
      hVlog, hJT]
  have hbound : ∀ X : Set h.Ω, ∀ Y : Set h.Ω, ∀ Z : ℕ → Set h.Ω, ∀ U : Set h.Ω,
      h.μ X ≤ ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-75 : ℝ)) →
      h.μ Y ≤ ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-(lo.pow - 2))) →
      (∀ p ∈ Finset.range (J + 1), h.μ (Z p) ≤
        ENNReal.ofReal (3 * ((h.L : ℝ) ^ 2) ^ (-lo.pow))) →
      h.μ U ≤ ENNReal.ofReal (3 * ((h.L : ℝ) ^ 2) ^ (-lo.pow)) →
      h.μ (X ∪ Y ∪ (⋃ p ∈ Finset.range (J + 1), Z p) ∪ U) ≤ h.small := by
    intro X Y Z U h1 h2' h3 h4
    have hZ : h.μ (⋃ p ∈ Finset.range (J + 1), Z p) ≤
        ENNReal.ofReal (((J : ℝ) + 1) * (3 * ((h.L : ℝ) ^ 2) ^ (-lo.pow))) := by
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h3).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (J : ℝ) + 1)]
      congr 1
      rw [← ENNReal.ofReal_natCast]
      push_cast
      rfl
    have e1 : 0 ≤ ((h.L : ℝ) ^ 2) ^ (-75 : ℝ) := Real.rpow_nonneg hV.le _
    have e2 : 0 ≤ ((h.L : ℝ) ^ 2) ^ (-(lo.pow - 2)) := Real.rpow_nonneg hV.le _
    have e3 : 0 ≤ ((J : ℝ) + 1) * (3 * ((h.L : ℝ) ^ 2) ^ (-lo.pow)) :=
      mul_nonneg (by positivity) (mul_nonneg (by norm_num) (Real.rpow_nonneg hV.le _))
    have e4 : 0 ≤ 3 * ((h.L : ℝ) ^ 2) ^ (-lo.pow) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hV.le _)
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2')) hZ)) h4).trans ?_)
    rw [← ENNReal.ofReal_add e1 e2, ← ENNReal.ofReal_add (add_nonneg e1 e2) e3,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg e1 e2) e3) e4]
    unfold CenHost.small
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := lastEntries_total (V := (h.L : ℝ) ^ 2) (D := lo.pow) (J := (J : ℝ)) (by linarith
        only [hαpos, hαle, hτ4, hΛ, hΛT, hpV, hVlog])
      hD91 (Nat.cast_nonneg _) hJV
    linarith only [h5]
  -- the entry conditions of leg `0`, and of the legs after a return
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ → Set h.Ω, E = fun p => h.warm ∩ {ω | 1 ≤ p →
      RetGood h.R ω h.cg (tN h.R) α lo.gp.q Hn An k S h.ms lo.ρ₀ lo.κm p} := ⟨_, rfl⟩
  have hEm : ∀ p, MeasurableSet[gridPast ((h.R.leg p).k₀)] (E p) := by
    intro p
    have h1 : MeasurableSet[gridPast ((h.R.leg p).k₀)] h.warm := by
      rw [hk0]
      exact gridPast_mono (hR.1.monotone (Nat.zero_le p)) _ hok.warmData.2.2
    rw [hEdef]
    refine h1.inter ?_
    by_cases hp : 1 ≤ p
    · have h2' := lastTracks_retGood_meas Rc hcR _ lo.aH Ng N0 AF lo.pow hHc' hcomp h.cg
        (tN h.R) α lo.gp.q Hn An k S h.ms lo.ρ₀ lo.κm p
      rw [hRcret, ← hk0 p] at h2'
      have e' : {ω | 1 ≤ p →
          RetGood h.R ω h.cg (tN h.R) α lo.gp.q Hn An k S h.ms lo.ρ₀ lo.κm p} =
          {ω | RetGood Rc ω h.cg (tN h.R) α lo.gp.q Hn An k S h.ms lo.ρ₀ lo.κm p} := by
        ext ω
        simp only [Set.mem_ofPred_eq, hp, true_implies, hRcgood]
      rw [e']
      exact h2'
    · have e' : {ω | 1 ≤ p →
          RetGood h.R ω h.cg (tN h.R) α lo.gp.q Hn An k S h.ms lo.ρ₀ lo.κm p} =
          Set.univ := by
        ext ω
        simp [hp]
      rw [e']
      exact @MeasurableSet.univ _ (gridPast _)
  have hEw : ∀ p ω, ω ∈ E p → ω ∈ h.warm := fun p ω hω => by
    rw [hEdef] at hω
    exact hω.1
  have hEg : ∀ p ω, 1 ≤ p → ω ∈ E p →
      RetGood h.R ω h.cg (tN h.R) α lo.gp.q Hn An k S h.ms lo.ρ₀ lo.κm p := fun p ω hp hω => by
    rw [hEdef] at hω
    exact hω.2 hp
  -- the leg after a return: entry from the transfer
  have hstartP : ∀ p, 1 ≤ p → p ≤ J → ∀ ω ∈ E p,
      (LogCapLe ((h.R.leg p).dat ω 0) ((2 + 7 * τ) * tN h.R p + Real.log 2) ∧
        ∀ x, max ‖((h.R.leg p).dat ω 0).ν x‖ (1 / ((h.R.leg p).dat ω 0).y x) ≤
          Real.exp (7 * τ * tN h.R p)) := by
    intro p hp hpJ ω hω
    have h1 := (hTr ω (hEw p ω hω) p (Finset.mem_Icc.2 ⟨hp, by omega⟩) (hEg p ω hp hω)).2
      _ le_rfl
    exact ⟨h1.2.2.2.1, h1.2.2.2.2.2⟩
  have hentryP : ∀ p, 1 ≤ p → p ≤ J → ∀ ω ∈ E p,
      ((h.R.leg p).st ω 0).2 ∈ (h.R.leg p).guard ω (h.R.leg p).k₀ →
      (∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 < Hc2 j) →
      LegEntry (legSched k δk2 δn2 2 (tN h.R p) A02 Ap2 lamA2 lamOp2) ((h.R.leg p).dat ω 0)
        (tN h.R p) (Gs p 0) 6 Hc2 (Function.update (lastEntries_Hp B0 B60 Dj2 Hc2) 120 h2)
        (lastTracks_env (h.R.leg p) (7 * τ * tN h.R p) CXe 0) Cin2 k := by
    intro p hp hpJ ω hω hg hHcp
    obtain ⟨⟨cg', -, htr⟩, -⟩ := hTr ω (hEw p ω hω) p (Finset.mem_Icc.2 ⟨hp, by omega⟩)
      (hEg p ω hp hω)
    have hpos := unifLegGood_guard_pos (h.R.leg p) (hH' p).2.1 (hγp p) ω 0 hg
    refine HRent2 h.L cg' (Gs p 0) _ _ _ _ _ _ _ _ 2 A02 Ap2 lamA2 _ Cin2 Hc2 _ htr (hT0' p)
      le_rfl hA02 hAp2E hlA2.le le_rfl hpos.2.2.1 hpos.2.1 (fun j hj => ?_) (by rwa [← hQk trivial])
      (fun a => ?_)
    · refine ⟨hHcp j hj, ?_, hcond16 Dj2 Hc2 h2 hHcp h1202.1 j hj⟩
      rcases eq_or_ne j 120 with rfl | hj'
      · rw [Function.update_self]
        exact h1202.2.2
      · rw [Function.update_of_ne hj']
        exact lastEntries_Hp_nonneg hB0p.le hB60p.le j
    · exact lastEntries_envStart (hstartP p hp hpJ ω hω).2 hCXe.le a
  have hentryX : ∀ ω ∈ E J, ((h.R.leg J).st ω 0).2 ∈ (h.R.leg J).guard ω (h.R.leg J).k₀ →
      LegEntry (legSched k δkX δnX 2 (tN h.R J) A0X ApX lamAX lamOpX) ((h.R.leg J).dat ω 0)
        (tN h.R J) (Gs J 0) 6 HcX (Function.update (lastEntries_Hp B0 B60 DjX HcX) 120 hX)
        (lastTracks_env (h.R.leg J) (7 * τ * tN h.R J) CXe 0) CinX k := by
    intro ω hω hg
    obtain ⟨⟨cg', -, htr⟩, -⟩ := hTr ω (hEw J ω hω) J (Finset.mem_Icc.2 ⟨hJ1, by omega⟩)
      (hEg J ω hJ1 hω)
    have hpos := unifLegGood_guard_pos (h.R.leg J) (hH' J).2.1 (hγp J) ω 0 hg
    refine HRentX h.L cg' (Gs J 0) _ _ _ _ _ _ _ _ 2 A0X ApX lamAX _ CinX HcX _ htr (hT0' J)
      le_rfl hA0X hApXE hlAX.le le_rfl hpos.2.2.1 hpos.2.1 (fun j hj => ?_) (by rwa [← hQk trivial])
      (fun a => ?_)
    · refine ⟨hHcX j hj, ?_, hcond16 DjX HcX hX hHcX h120X.1 j hj⟩
      rcases eq_or_ne j 120 with rfl | hj'
      · rw [Function.update_self]
        exact h120X.2.2
      · rw [Function.update_of_ne hj']
        exact lastEntries_Hp_nonneg hB0p.le hB60p.le j
    · exact lastEntries_envStart (hstartP J hJ1 le_rfl ω hω).2 hCXe.le a
  -- the entry at leg `0`
  have hie0 : lo.Cent * tN h.R 0 + lo.Cent ≤
      (2 + lo.Cent) * tN h.R 0 + Real.log 2 + lo.Cent := by
    have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [add_mul]
    linarith only [h1, hT0' 0]
  have hleg0data : ∀ ω ∈ E 0,
      (((h.R.leg 0).st ω 0).2 ∈ (h.R.leg 0).guard ω (h.R.leg 0).k₀ →
        LegEntry (legSched k δkE δnE CiE (tN h.R 0) A0E ApE lamAE lamOpE) ((h.R.leg 0).dat ω 0)
          (tN h.R 0) (Gs 0 0) 6 HcE (Function.update (lastEntries_Hp B0 B60 DjE HcE) 120 hE)
          (lastTracks_env (h.R.leg 0) (lo.Cent * tN h.R 0 + lo.Cent) CXe 0) CinE k) ∧
      LogCapLe ((h.R.leg 0).dat ω 0)
        ((2 + lo.Cent) * tN h.R 0 + Real.log 2 + lo.Cent) ∧
      ∀ x, max ‖((h.R.leg 0).dat ω 0).ν x‖ (1 / ((h.R.leg 0).dat ω 0).y x) ≤
        Real.exp (lo.Cent * tN h.R 0 + lo.Cent) := by
    intro ω hω
    have hKf : 1 ≤ Real.exp lo.Cent := Real.one_le_exp hCent
    have h1 := hStart0 ω (hEw 0 ω hω)
      (lastTracks_env (h.R.leg 0) (lo.Cent * tN h.R 0 + lo.Cent) CXe 0) (by
        have h3 := lastEntries_envStart_le (h.R.leg 0) (lo.Cent * tN h.R 0 + lo.Cent) hCXe.le
        rw [← Real.exp_add, add_comm]
        exact h3)
    have e1 : (2 + max lo.Cent 0) * tN h.R 0 + Real.log (2 * max (Real.exp lo.Cent) 1) =
        (2 + lo.Cent) * tN h.R 0 + Real.log 2 + lo.Cent := by
      rw [max_eq_left hCent, max_eq_left hKf, Real.log_mul (by norm_num) (Real.exp_pos _).ne',
        Real.log_exp]
      ring
    have e2 : max lo.Cent 0 * tN h.R 0 + Real.log (max (Real.exp lo.Cent) 1) =
        lo.Cent * tN h.R 0 + lo.Cent := by
      rw [max_eq_left hCent, max_eq_left hKf, Real.log_exp]
    rw [e1, e2] at h1
    refine ⟨fun _ => h1.1 (Gs 0 0) ?_ (hGsr 0 0), h1.2.2.2.1, h1.2.2.2.2.2⟩
    have h3 := hGs 0 0
    rwa [ht0] at h3
  -- the bounds on a leg
  obtain ⟨Out, hOutdef⟩ : ∃ Out : ℕ → h.Ω → ℕ → Prop, Out = fun p ω j =>
      LogCapLe ((h.R.leg p).dat ω j) (H₂ * (1 + tN h.R p + Real.log M) +
        H₂ * (√((h.R.leg p).t j - (h.R.leg p).t 0) +
          ((h.R.leg p).t j - (h.R.leg p).t 0) * √(h.R.leg p).γ)) ∧
      (1 ≤ p →
        EnvLe ((h.R.leg p).dat ω j)
          (7 * τ * tN h.R p + CXe * (√(1 + ((h.R.leg p).t j - (h.R.leg p).t 0)) +
            ((h.R.leg p).t j - (h.R.leg p).t 0) * √(h.R.leg p).γ))
          (CXe * (1 + Real.log (2 + ((h.R.leg p).t j - (h.R.leg p).t 0)))) ∧
        LogCapLe ((h.R.leg p).dat ω j) (35 * (1 + ((2 + 7 * τ) * tN h.R p + Real.log 2)) +
          CXp2 * (√(1 + ((h.R.leg p).t j - (h.R.leg p).t 0)) +
            ((h.R.leg p).t j - (h.R.leg p).t 0) * √(h.R.leg p).γ +
            Real.log (2 + ((h.R.leg p).t j - (h.R.leg p).t 0)))) ∧
        (203 * tN h.R p ≤ (h.R.leg p).t j →
          (h.Gl p j).Comparable lo.κm lo.κp (ellOf ((h.R.leg p).dat ω j)) ∧
          ((h.R.leg p).dat ω j).J 0 ≤ kt ∧ ((h.R.leg p).dat ω j).J 60 ≤ kt ∧
          ((h.R.leg p).dat ω j).J 120 ≤ kt ∧ ((h.R.leg p).dat ω j).J (2 * (4 * k)) ≤ H₂ ∧
          MatrixBounds (h.sc p) ((h.R.leg p).dat ω j) ((h.R.leg p).t j) (h.Gl p j))) := ⟨_, rfl⟩
  have hcapT : ∀ p j, 0 ≤ (h.R.leg p).t j - (h.R.leg p).t 0 := fun p j => by
    have := htge p j
    rw [ht0]
    linarith only [this]
  -- the bad set of leg `0`
  clear hTr hStart0 hcond16
  have hlegZ : ∀ p ∈ Finset.range (J + 1), ∃ Z : Set h.Ω,
      h.μ Z ≤ ENNReal.ofReal (3 * ((h.L : ℝ) ^ 2) ^ (-lo.pow)) ∧ ∀ ω ∈ E p, ω ∉ Z →
        (∀ j ≤ N p, ((h.R.leg p).st ω j).1 = true ∧
          ((h.R.leg p).st ω j).2 ∈ (h.R.leg p).guard ω ((h.R.leg p).k₀ + j)) →
        (∀ j ≤ N p, Cmp W p j ω) → ∀ j ≤ N p, Out p ω j := by
    intro p hp
    have hpJ : p ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
    have hsite : ∀ (Ac₁ : ℝ) (p : ℕ), RunHyps ({h.R.leg p with gp :=
        ⟨(h.R.leg p).gp.q, (h.R.leg p).gp.J, Ac₁, (h.R.leg p).gp.KV, (h.R.leg p).gp.K40⟩} :
        Run h.L h.n h.Ωs) ⟨lo.gp.q, c, Ac₁, kt, c⟩ lo.aH Ng N0 AF lo.pow := by
      intro Ac₁ p
      refine ⟨?_, (hH' p).2⟩
      change (⟨(h.R.leg p).gp.q, (h.R.leg p).gp.J, Ac₁, (h.R.leg p).gp.KV,
        (h.R.leg p).gp.K40⟩ : GuardPar) = _
      rw [(hH' p).1]
    have hlogic : ∀ (p : ℕ) (ic : ℝ), tN h.R p ≤ ic → Real.log (1 / (h.R.leg p).γ) ≤ ic :=
      fun p ic h1 => (hlogγp p).trans h1
    have hgpAc : ∀ p, Ac₀ ≤ (h.R.leg p).gp.Ac := fun p => by
      rw [(hH' p).1]
      exact hH2Ac
    have hHp : ∀ (Dj : ℕ → ℝ → ℝ) (Hc : ℕ → ℝ) (H120p : ℝ), 0 ≤ H120p →
        ∀ j ∈ ({0, 60, 120} : Finset ℕ),
        0 ≤ Function.update (lastEntries_Hp B0 B60 Dj Hc) 120 H120p j := by
      intro Dj Hc H120p h0 j _
      rcases eq_or_ne j 120 with rfl | hj'
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hj']
        exact lastEntries_Hp_nonneg hB0p.le hB60p.le j
    have hKle : ∀ (Dj : ℕ → ℝ → ℝ) (Hc : ℕ → ℝ) (H120p : ℝ),
        Hc 0 + Function.update (lastEntries_Hp B0 B60 Dj Hc) 120 H120p 0 ≤
          Hc 0 + lastEntries_Hp B0 B60 Dj Hc 0 ∧
        Hc 60 + Function.update (lastEntries_Hp B0 B60 Dj Hc) 120 H120p 60 ≤
          Hc 60 + lastEntries_Hp B0 B60 Dj Hc 60 ∧
        Hc 120 + Function.update (lastEntries_Hp B0 B60 Dj Hc) 120 H120p 120 ≤ Hc 120 + H120p := by
      intro Dj Hc H120p
      rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
        Function.update_self]
      exact ⟨le_rfl, le_rfl, le_rfl⟩
    rcases Nat.eq_zero_or_pos p with rfl | hp1
    · clear HR2 HS2 HX HJ hentryP hentryX hstartP
      obtain ⟨Z, hZ, hZout⟩ := lastTracks_leg (h.R.leg 0) ⟨lo.gp.q, c, H₂, kt, c⟩ lo.aH Ng N0
        AF lo.pow (hH' 0) (N 0) (hNn 0 hpJ) (E 0) (hEm 0) (lo.Cent * tN h.R 0 + lo.Cent)
        ((2 + lo.Cent) * tN h.R 0 + Real.log 2 + lo.Cent) CXe (tN h.R 0) hie0 hCXe.le (hlog2 0)
        (htge 0) (Gs 0) δkE δnE CiE A0E ApE lamAE lamOpE 6 CinE k hk6 HcE
        (Function.update (lastEntries_Hp B0 B60 DjE HcE) 120 hE) lo.κm lo.κp mlo mhi b' B' Cε
        Rst WE Ac₀ _ _ _ CXpE hδkE hlOE.le hlOE1 hA0E hApE0 hlAE.le hAcE (hgpAc 0)
        (hHp DjE HcE hE h120E.2.2) (hKle DjE HcE hE).1 (hKle DjE HcE hE).2.1
        (hKle DjE HcE hE).2.2 (hGs 0) (hGsκ 0) (fun ω hω hg => (hleg0data ω hω).1 hg)
        (fun ω hω _ => (hleg0data ω hω).2) (hEnv 0 _)
        (fun j => by have h6 := hCmpm WE 0 j; rw [hCmp] at h6; exact h6)
        (fun τ' A h1 h2' h3 h4 h5 => HRE h.L h.n h.Ωs h.P (h.R.leg 0) Ng (tN h.R 0) τ' (Gs 0)
          (fun j => lastTracks_env (h.R.leg 0) (lo.Cent * tN h.R 0 + lo.Cent) CXe j) A
          (lastTracks_runHyps_mono (hH' 0) hN0RE) (hvol 0 cvRE hcvRe) h1 h2' (ht0 0) (hlogγp 0)
          (fun j => ⟨hGs 0 j, hGsr 0 j⟩)
          (lastEntries_row hB0p hB60p.le hHcE h120E.2.1 (tN h.R 0)) h3 h4 h5)
        (fun τ' A h1 h2' h3 h4 h5 => HSE h.L h.n h.Ωs h.P _ Ng τ' 0 _ (Gs 0) A
          (lastTracks_runHyps_mono (hsite Ac₀ 0) hN0SE) (hvol 0 cvSE hcvSE') h1 h2'
          (hlogic 0 _ (by
            have h6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            have h7 := mul_nonneg (add_nonneg zero_le_one hCent) (hT0' 0)
            rw [show (2 + lo.Cent) * tN h.R 0 = tN h.R 0 + (1 + lo.Cent) * tN h.R 0 by ring]
            linarith only [h6, h7, hCent])) h3 h4 h5)
      refine ⟨Z, hZ, fun ω hω hbad hag hc j hj => ?_⟩
      have h1 := hZout ω hω hbad hag (fun j hj => by
        have h2' := hCmpW WE hWEW 0 j ω (hc j hj)
        rwa [hCmp] at h2') j hj
      rw [hOutdef]
      refine ⟨?_, fun h0 => absurd h0 (by omega)⟩
      intro x x' z
      refine (h1.2.2 x x' z).trans (Real.exp_le_exp.2 ?_)
      refine lastTracks_cap hH2XE hCXpE.le ?_ (hT0' 0) hΛ (hcapT 0 j) (Real.sqrt_nonneg _)
      have h6 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith only [this]
      have h7 := hT0' 0
      have h8 : 35 * (1 + ((2 + lo.Cent) * tN h.R 0 + Real.log 2 + lo.Cent)) ≤
          35 * (2 + lo.Cent) * (1 + tN h.R 0) := by
        have e : 35 * (2 + lo.Cent) * (1 + tN h.R 0) =
            35 * (1 + ((2 + lo.Cent) * tN h.R 0 + Real.log 2 + lo.Cent)) +
              35 * (1 - Real.log 2) := by ring
        linarith only [e, h6]
      refine h8.trans (mul_le_mul_of_nonneg_right ?_ (by linarith only [hαpos, hαle, hτ4, h7]))
      linarith only [hκp, hCent, hHn, hH₁, hαpos, hαle, hτ4, hAn, hA0E, hA0X, hApE0, hApX0, hAcE,
          hCXpE, hCXp2, hX2, hH₂, t1, t2, t3, t4]
    · clear HRE HSE HX HJ hleg0data hentryX
      obtain ⟨Z, hZ, hZout⟩ := lastTracks_leg (h.R.leg p) ⟨lo.gp.q, c, H₂, kt, c⟩ lo.aH Ng N0
        AF lo.pow (hH' p) (N p) (hNn p hpJ) (E p) (hEm p) (7 * τ * tN h.R p)
        ((2 + 7 * τ) * tN h.R p + Real.log 2) CXe (tN h.R p) (by
          have h6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          have h7 := hT0' p
          have h8 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) hτpos.le) h7
          rw [add_mul]
          linarith only [h6, h7, h8]) hCXe.le (hlog2 p)
        (htge p) (Gs p) δk2 δn2 2 A02 Ap2 lamA2 lamOp2 6 Cin2 k hk6 Hc2
        (Function.update (lastEntries_Hp B0 B60 Dj2 Hc2) 120 h2) lo.κm lo.κp mlo mhi b' B' Cε
        Rst W2 Ac₀ _ _ _ CXp2 hδk2 hlO2.le hlO21 hA02 hAp20 hlA2.le hAc2 (hgpAc p)
        (hHp Dj2 Hc2 h2 h1202.2.2) (hKle Dj2 Hc2 h2).1 (hKle Dj2 Hc2 h2).2.1
        (hKle Dj2 Hc2 h2).2.2 (hGs p) (hGsκ p)
        (fun ω hω hg => hentryP p hp1 hpJ ω hω hg hHc2) (fun ω hω _ => hstartP p hp1 hpJ ω hω)
        (hEnv p _) (fun j => by have h6 := hCmpm W2 p j; rw [hCmp] at h6; exact h6)
        (fun τ' A h1 h2' h3 h4 h5 => HR2 h.L h.n h.Ωs h.P (h.R.leg p) Ng (tN h.R p) τ' (Gs p)
          (fun j => lastTracks_env (h.R.leg p) (7 * τ * tN h.R p) CXe j) A
          (lastTracks_runHyps_mono (hH' p) hN0R2) (hvol p cvR2 hcvR2') h1 h2' (ht0 p) (hlogγp p)
          (fun j => ⟨hGs p j, hGsr p j⟩)
          (lastEntries_row hB0p hB60p.le hHc2 h1202.2.1 (tN h.R p)) h3 h4 h5)
        (fun τ' A h1 h2' h3 h4 h5 => HS2 h.L h.n h.Ωs h.P _ Ng τ' 0 _ (Gs p) A
          (lastTracks_runHyps_mono (hsite Ac₀ p) hN0S2) (hvol p cvS2 hcvS2') h1 h2'
          (hlogic p _ (by
            have h6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            have h7 := hT0' p
            have h8 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) hτpos.le) h7
            rw [add_mul]
            linarith only [h6, h7, h8])) h3 h4 h5)
      refine ⟨Z, hZ, fun ω hω hbad hag hc j hj => ?_⟩
      have h1 := hZout ω hω hbad hag (fun j hj => by
        have h2' := hCmpW W2 hW2W p j ω (hc j hj)
        rwa [hCmp] at h2') j hj
      obtain ⟨hEnvj, hNT, hLogj⟩ := h1
      have h6 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith only [this]
      have h7 := hT0' p
      rw [hOutdef]
      refine ⟨?_, fun _ => ⟨hEnvj, hLogj, fun hs => ?_⟩⟩
      · intro x x' z
        refine (hLogj x x' z).trans (Real.exp_le_exp.2 ?_)
        refine lastTracks_cap hH2X2 hCXp2.le ?_ (hT0' p) hΛ (hcapT p j) (Real.sqrt_nonneg _)
        have h8 : 35 * (1 + ((2 + 7 * τ) * tN h.R p + Real.log 2)) ≤
            300 * (1 + tN h.R p) := by
          have h9 : 7 * τ * tN h.R p ≤ tN h.R p :=
            mul_le_of_le_one_left h7 (by linarith only [hτ4])
          rw [add_mul]
          linarith only [h6, h7, h9]
        exact h8.trans (mul_le_mul_of_nonneg_right (by linarith only [hκp, hCent, hHn, hH₁, hαpos,
            hαle, hτ4, hAn, hA0E, hA0X, hApE0, hApX0, hAcE, hCXpE, hCXp2, hX2, hH₂, t1, t2, t3,
            t4]) (by linarith only [hαpos, hαle, hτ4, h7]))
      have hgj := (hag j hj).2
      have hpos := unifLegGood_guard_pos (h.R.leg p) (hH' p).2.1 (hγp p) ω j hgj
      have hell : ellOf ((h.R.leg p).dat ω j) =
          Spatial.ellAt (1 / (h.R.leg p).γ) ((h.R.leg p).t j) :=
        Spatial.empiricalLineRun_ellOf ((h.R.leg p).H0 ω) (h.R.leg p).E (hγp p)
          (((h.R.leg p).st ω j).2, (h.R.leg p).t j)
      have hGl : (h.Gl p j).Comparable lo.κm lo.κp (ellOf ((h.R.leg p).dat ω j)) := by
        have h9 := hok.sched.2 p j
        rw [← htj, ← hKdef, ← hγK p, ← hell] at h9
        exact h9
      have hTp : Real.log M ≤ tN h.R p := hTlo p
      have hΛX' := hΛX
      rw [hΛX0] at hΛX'
      obtain ⟨X, hX'⟩ : ∃ X, X = lastEntries_Hp B0 B60 Dj2 Hc2 0 +
          lastEntries_Hp B0 B60 Dj2 Hc2 60 + h2 := ⟨_, rfl⟩
      rw [← hX'] at hΛX'
      have hp0 := lastEntries_Hp_nonneg (Dj := Dj2) (Hc := Hc2) hB0p.le hB60p.le 0
      have hp60 := lastEntries_Hp_nonneg (Dj := Dj2) (Hc := Hc2) hB0p.le hB60p.le 60
      have h120p := h1202.2.2
      have hX0 : 0 ≤ X := by linarith only [hCent, hH₁, hQ600, hB120, h1202, hαpos, hαle, hτ4, hX',
          hp0, hp60]
      have hlX : 0 ≤ Real.log (1 + X) := Real.log_nonneg (by linarith only [hCent, hH₁, hQ600,
          hB120, h1202, hαpos, hαle, hτ4, hX', hp0, hp60])
      have hlA' : 0 ≤ Real.log (1 + Ap2) / lamA2 :=
        div_nonneg (Real.log_nonneg (by linarith only [hAp20])) hlA2.le
      have hgap : tN h.R p ≤ ((h.R.leg p).t j - tN h.R p) / 100 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
        linarith only [hαpos, hαle, hτ4, hΛ, hs, hTp]
      have hsite' := lastEntries_node ((h.R.leg p).dat ω j) (Gs p j) (h.Gl p j) k hk6
        (kt := kt) (H₂ := H₂) (κm := lo.κm) (κp := lo.κp) hNT hδn2 hδn21 hA02 hAp20 hlA2.le hlO2
        hlO21 h7 hs (by
          have h9 : Real.log (1 + Ap2) / lamA2 ≤ (h.R.leg p).t j - tN h.R p := by linarith only [
              hαpos, hαle, hτ4, hΛ, hs, hTp, hΛX', hlX]
          rw [div_le_iff₀ hlA2, mul_comm] at h9
          exact h9) (by
          intro jj hjj
          have h9 : Function.update (lastEntries_Hp B0 B60 Dj2 Hc2) 120 h2 jj ≤ X := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hjj
            rcases hjj with rfl | rfl | rfl
            · rw [Function.update_of_ne (by norm_num)]
              linarith only [hCent, hH₁, hQ600, hB120, h1202, hαpos, hαle, hτ4, hX', hp60]
            · rw [Function.update_of_ne (by norm_num)]
              linarith only [hCent, hH₁, hQ600, hB120, h1202, hαpos, hαle, hτ4, hX', hp0]
            · rw [Function.update_self]
              linarith only [hX', hp0, hp60]
          exact lastEntries_decay h9 hX0 (by linarith only [hαpos, hαle, hτ4, hΛ, hs, hTp, hΛX',
              hlA'])) hkt2 hH2J hH2δ hH2κ hκm (by linarith only [hκm4, hαpos, hαle, hτ4])
        (by linarith only [hκp, hαpos, hαle, hτ4]) hH2A hpos.2.2.1 hpos.2.1 (hell ▸ hGs p j) hGl
      refine ⟨hGl, hsite'.1, hsite'.2.1, hsite'.2.2.1, hsite'.2.2.2.1, ?_⟩
      rw [hok.sched.1 p, prk, prH2]
      exact hsite'.2.2.2.2
  clear HRE HSE HR2 HS2 hleg0data hentryP
  choose! Z hZ hZout using hlegZ
  -- the end node of the last leg
  have henvJ : ∀ j ≤ N J, lastTracks_env (h.R.leg J) (7 * τ * tN h.R J) CXe j ≤
      (h.L : ℝ) ^ 2 / 4 := by
    intro j hj
    refine lastEntries_envCap (T := lastTime M) (TJ := levelTime C₁ Rs M J) (Λ := Real.log M)
      (K := K) (B := H₃ + lo.Cq + 1) (R := cenR c₃ M) (h.R.leg J) (hγ J) hCXe.le (by linarith only [
          hCq, hαpos, hαle, hτ4, hCXp2, hH₃])
      (hcapT J j) (by
        have h1 := htlast J le_rfl j hj
        have h2' := hT0' J
        rw [ht0]
        linarith only [hlev0, hTJ, h1]) hτpos.le hτ4 hTJ hlev0 hΛ hΛ1T (Or.inl ⟨rfl,
            hTlastM⟩) (by linarith only [hCq, hCXe, hαpos, hαle, hτ4, hCXp2, hH₃]) hsc ?_ hV hpV
    unfold cenR cenTau
    have h1 : dPow M (-(8 / 100000)) ≤ 1 := by
      unfold dPow
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (Real.one_le_rpow (by linarith only [hαpos, hαle, hτ4, hM8]) (by norm_num)) (by norm_num)
    have h2' : c₃ * dPow M (-(8 / 100000)) ≤ 1 := by
      refine (mul_le_mul hc₃1 h1 (lastEntries_dPow_pos hM0 _).le zero_le_one).trans ?_
      norm_num
    have h3 := mul_le_mul_of_nonneg_right h2' hTlast0
    linarith only [h3]
  obtain ⟨ZX, hZX, hZXout⟩ := lastTracks_exit (h.R.leg J) ⟨lo.gp.q, c, H₂, kt, c⟩ lo.aH Ng N0
    AF lo.pow (hH' J) (N J) (hNn J le_rfl) (E J) (hEm J) (7 * τ * tN h.R J) CXe (tN h.R J)
    hCXe.le (hlog2 J) (Gs J) (legSched k δkX δnX 2 (tN h.R J) A0X ApX lamAX lamOpX) 6 CinX k
    HcX (Function.update (lastEntries_Hp B0 B60 DjX HcX) 120 hX) lo.κm lo.κp mlo mhi b' B' Cε
    Rst WX (hGs J) hentryX (fun ω hω _ => (hstartP J hJ1 le_rfl ω hω).2) (hEnv J _)
    (fun j => by have h6 := hCmpm WX J j; rw [hCmp] at h6; exact h6)
    (fun Trk A h1 h2' h3 h4 => HX h.L h.n h.Ωs h.P (h.R.leg J) Ng
      (tN h.R J) (N J) (Gs J)
      (fun j => lastTracks_env (h.R.leg J) (7 * τ * tN h.R J) CXe j) Trk A
      (by
        have h5 := lastTracks_runHyps_mono (hH' J) hN0X
        rwa [hq] at h5)
      (hvol J cvX hcvX') (by
        have := hNn J le_rfl
        omega) (by
        refine (htlast J le_rfl (N J) le_rfl).trans ?_
        unfold pVol
        linarith only [hpV]) (by
        rw [hγK]
        have h5 := hγl
        rwa [hRcleg, hγK] at h5) (ht0 J) (hlogγp J) (fun j => ⟨hGs J j, hGsr J j⟩)
      (lastEntries_row hB0p hB60p.le hHcX h120X.2.1 (tN h.R J)) henvJ h1 h2' h3 h4) (hinner J)
  -- the union bound and the conclusions off the bad sets
  clear HX hentryX hstartP hCmpm hEnv
  refine (measure_mono ?_).trans (hbound _ _ Z ZX hrun hnodes (fun p hp => hZ p hp) hZX)
  rintro ω ⟨hw, -, hgood, hnot⟩
  by_contra hcon
  simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hcon
  obtain ⟨⟨⟨hnR, hcN⟩, hcZ⟩, hcX⟩ := hcon
  have hreach : ∀ i, 1 ≤ i → i ≤ J + 1 → h.Reach ω i := fun i h1 h2' =>
    (hgood i (Finset.mem_Icc.2 ⟨h1, hJ ▸ h2'⟩)).1
  have hRG : ∀ i ∈ Finset.Icc 1 (J + 1),
      RetGood h.R ω h.cg (tN h.R) α lo.gp.q Hn An k S h.ms lo.ρ₀ lo.κm i := by
    intro i hi
    by_contra hbad
    have hi' := Finset.mem_Icc.1 hi
    exact hnR ⟨hw, i, hi, hreach i hi'.1 hi'.2, hbad⟩
  have hC : ∀ p ≤ J, ∀ j ≤ N p, Cmp W p j ω := by
    have h1 := not_not.1 fun hbad => hcN ⟨hw, fun i hi =>
      ⟨hreach i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2, hRG i hi⟩, hbad⟩
    intro p hp j hj
    have h2' := h1 p (by omega) j (by rw [hN] at hj; exact hj)
    rw [hCmp]
    change (∀ G : Spatial.CellGrid h.L, _) ∧ _
    rw [hγ p, ← hγ0]
    exact h2'
  have hreach' : ∀ i, 1 ≤ i → i ≤ J + 1 → h.R.ret i - h.R.ret 0 ≤ h.R.uStop ω := hreach
  have hag : ∀ p < J, ∀ j ≤ N p, ((h.R.leg p).st ω j).1 = true ∧
      ((h.R.leg p).st ω j).2 ∈ (h.R.leg p).guard ω ((h.R.leg p).k₀ + j) := by
    intro p hp j hj
    have h1 := lastTracks_alive_ret h.R hR.1 ω (p := p + 1) (by omega)
      (hreach' (p + 1 + 1) (by omega) (by omega))
    have h2' := hNp p
    have h3 := h1 p (Nat.le_succ p) (h.R.ret p + (N p + 1)) (by omega) (by
      rw [ite_eq_left (Nat.lt_succ_self p)]
      omega)
    rw [Nat.add_sub_cancel_left] at h3
    exact lastTracks_alive_prefix (h.R.leg p) ω (N p + 1) h3 j (by omega)
  have hmemE : ∀ p ≤ J, ω ∈ E p := by
    intro p hp
    rw [hEdef]
    exact ⟨hw, fun h1 => hRG p (Finset.mem_Icc.2 ⟨h1, by omega⟩)⟩
  have hagJ : ∀ j ≤ N J, ((h.R.leg J).st ω j).1 = true ∧
      ((h.R.leg J).st ω j).2 ∈ (h.R.leg J).guard ω ((h.R.leg J).k₀ + j) := by
    have h1 := lastTracks_alive_ret h.R hR.1 ω (p := J) (by omega)
      (hreach' (J + 1) (by omega) le_rfl)
    have h2' := hNp J
    have h3 := h1 J le_rfl (h.R.ret J + N J) (by omega) (by
      rw [ite_eq_right (lt_irrefl J), min_self]
      omega)
    rw [Nat.add_sub_cancel_left] at h3
    have h4 := lastTracks_alive_prefix (h.R.leg J) ω (N J) h3 0 (by omega)
    exact hZXout ω (hmemE J le_rfl) hcX h4.2 fun j hj => by
      have h5 := hCmpW WX hWXW J j ω (hC J le_rfl j hj)
      rwa [hCmp] at h5
  have hag' : ∀ p ≤ J, ∀ j ≤ N p, ((h.R.leg p).st ω j).1 = true ∧
      ((h.R.leg p).st ω j).2 ∈ (h.R.leg p).guard ω ((h.R.leg p).k₀ + j) := by
    intro p hp
    rcases lt_or_eq_of_le hp with hp | rfl
    · exact hag p hp
    · exact hagJ
  have hOut : ∀ p ≤ J, ∀ j ≤ N p, Out p ω j := fun p hp =>
    have hmem : p ∈ Finset.range (J + 1) := Finset.mem_range.2 (by omega)
    hZout p hmem ω (hmemE p hp) (hcZ p hmem) (hag' p hp) (hC p hp)
  have hNN : ∀ p, h.R.ret (p + 1) - h.R.ret p = N p := fun p => by rw [hN]
  have hNodes : ∀ p, 1 ≤ p → p ≤ J → LegNodes (pr.grow (lo.out kt sl c cx H₂)) (h.R.leg p) ω
      (tN h.R p) (h.sc p) (h.Gl p) (h.R.ret (p + 1) - h.R.ret p) := by
    intro p h1 h2' j hj hs
    rw [hNN] at hj
    have h3 := hOut p h2' j hj
    rw [hOutdef] at h3
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := (h3.2 h1).2.2 hs
    refine ⟨g1, g2, g3, g4, ?_, g6⟩
    change ((h.R.leg p).dat ω j).J (2 * (4 * pr.k)) ≤ pr.H₂
    rw [prk, prH2]
    exact g5
  have hent0 := hok.entrance ω hw
  have hm1 : ‖h.ms‖ ≤ lo.Cm := hent0.1.2.2.1.1
  have hm2 : 1 ≤ h.ms.im := hent0.1.2.2.1.2.1
  have hy : ∀ x, 7 / 8 ≤ (h.R.datAt ω 0 (h.R.ret 0)).y x ∧
      (h.R.datAt ω 0 (h.R.ret 0)).y x ≤ lo.Cm + 1 / 8 := by
    intro x
    have h1 := hent0.2.2.1 x
    rw [prcv] at h1
    have h2' := (Complex.abs_im_le_norm ((h.R.datAt ω 0 (h.R.ret 0)).ν x - h.ms)).trans h1
    rw [Complex.sub_im, abs_le] at h2'
    have h3 := (Complex.im_le_norm h.ms).trans hm1
    change 7 / 8 ≤ ((h.R.datAt ω 0 (h.R.ret 0)).ν x).im ∧
      ((h.R.datAt ω 0 (h.R.ret 0)).ν x).im ≤ lo.Cm + 1 / 8
    exact ⟨by linarith only [hcv8, hm2, h2'.1], by linarith only [hcv8, h3, h2'.2]⟩
  refine hnot ⟨⟨?_, ?_⟩, ?_⟩
  · unfold CenHost.GrowGood at *
    rw [show pr.J M + 1 = J + 1 by rw [hJ]]
    refine ⟨fun p hp j hj => ?_, fun p h1 h2' => hNodes p h1 (by omega), fun j h1 h2' => ?_,
      fun x => ?_, ?_⟩
    · have hpJ : p ≤ J := by omega
      rw [hNN] at hj
      refine ⟨(hag' p hpJ j hj).1, (hag' p hpJ j hj).2, ?_⟩
      have h3 := hOut p hpJ j hj
      rw [hOutdef] at h3
      change LogCapLe _ (pr.H₂ * (1 + tN h.R p + Real.log M) + pr.H₂ *
        (√((h.R.leg p).t j - (h.R.leg p).t 0) +
          ((h.R.leg p).t j - (h.R.leg p).t 0) * √(h.R.leg p).γ))
      rw [prH2]
      exact h3.1
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hiJ : i + 1 ≤ J := by omega
      have hcl : C₁ * Real.log M ≤ tN h.R (i + 1) := hTC (i + 1) h1 hiJ
      have hK' : 1 / K ≤ min lo.ρ₀ lo.κm := hKδ.trans hδρ
      have h1K : 1 ≤ min lo.ρ₀ lo.κm * K := by rwa [div_le_iff₀ hK0] at hK'
      have hm₀ : m₀ ≤ K := by
        have h3 := hKδ.trans hδm
        have h4 := (one_div_le_one_div hK0 (by positivity)).1 h3
        linarith only [hαpos, hαle, hτ4, h4, le_abs_self m₀]
      have hrank : 2 * (rk i : ℝ) / K ≤ sJ := by
        have h3 := ha0γ i
        rw [hRcleg, hγ0, mul_one_div] at h3
        have h4 : (rk i : ℝ) / K ≤ sJ / 2 :=
          (div_le_div_of_nonneg_right (by linarith only [hαpos, hαle,
              hτ4]) hK0.le).trans (h3.trans ha0mJ)
        rw [mul_div_assoc]
        linarith only [h4]
      have hClog : Clog * (2 * Real.log M) ≤ tN h.R (i + 1) := by
        have h3 := le_max_left Clog 0
        have h4 : Clog * (2 * Real.log M) ≤ max Clog 0 * (2 * Real.log M) :=
          mul_le_mul_of_nonneg_right h3 (by linarith only [hαpos, hαle, hτ4, hΛ])
        have h5 : 2 * max Clog 0 * Real.log M ≤ C₁ * Real.log M :=
          mul_le_mul_of_nonneg_right (by linarith only [hD₂, hαpos, hαle, hτ4, hC1R, hC1sR,
              hC₁]) hΛ0.le
        linarith only [hcl, h4, h5]
      have h4000 : 4000 * (lo.D₂ + 1) * Real.log M ≤ tN h.R (i + 1) := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hΛ0.le) hcl
        have h3 := le_max_right Clog 0
        linarith only [hαpos, hαle, hτ4, hC1R, hC1sR, hC₁, h3]
      have hpK : pVol h.L ≤ K := by
        have h3 := hok.vol.1
        rw [prcv, ← hKdef] at h3
        exact h3.trans (mul_le_of_le_one_left hK0.le (by linarith only [hαpos, hαle, hτ4, hcv8]))
      have hTp100 : tN h.R (i + 1) ≤ pVol h.L / 100 := by
        refine (hTup (i + 1) (by omega)).trans ?_
        unfold pVol
        linarith only [hpV]
      have h3 := HJ h.L h.n h.Ωs Rc ω i ⟨lo.gp.q, c, H₂, kt, c⟩ lo.aH Ng N0 AF lo.pow
        (tN h.R (i + 1)) K M (tN h.R) h.cg (rk i) h.ms hcR hHc' (by rw [hRcleg]; exact hγ0)
        (by rw [hRcleg, hRcret]; rfl) rfl ((hRcgood ω _).2 (hRG (i + 1)
          (Finset.mem_Icc.2 ⟨by omega, by omega⟩)))
        (by rw [hRcleg]; exact (hag' (i + 1) hiJ 0 (Nat.zero_le _)).2) (hHop i ω)
        (fun c' hc' => hord i c' ω hc') (fun c' c'' hc' hc'' hne => hsep i c' c'' ω hc' hc'' hne)
        (fun c' hc' => hacc i c' ω hc') (hcg (i + 1)) (hok.cells (i + 1)).2.1
        (hok.cells (i + 1)).2.2 (hm1.trans (le_max_left _ _)) hm2 hK1 hKM hM8 hΛ h4000 hClog
        hΛ0.le hTp100 hpK hm₀ hMκ h1K hrank
      have e1 : gIn Rc ω (i + 1) = gIn h.R ω (i + 1) := by
        unfold gIn
        rw [hRcdat, hRcret]
      have e2 : gOut Rc ω (i + 1) = gOut h.R ω (i + 1) := by
        unfold gOut
        rw [hRcdat, hRcret]
      have e3 : Rc.Δacc i ω = h.R.Δacc i ω := by
        rw [hRc]
        exact lastEntries_cut_Δ h.R i ω
      rw [e1, e2, e3] at h3
      simpa only [Nat.add_sub_cancel] using h3
    · change |Real.log ((h.R.datAt ω 0 (h.R.ret 0)).y x)| ≤ pr.H₂
      rw [prH2, abs_le]
      have h1 := hy x
      have h0 : 0 < (h.R.datAt ω 0 (h.R.ret 0)).y x := by linarith only [hαpos, hαle, hτ4, h1.1]
      have h3 := Real.log_le_sub_one_of_pos h0
      have h4 := Real.one_sub_inv_le_log_of_pos h0
      have h5 : ((h.R.datAt ω 0 (h.R.ret 0)).y x)⁻¹ ≤ (7 / 8 : ℝ)⁻¹ := by
        exact inv_anti₀ (by norm_num) h1.1
      rw [show (7 / 8 : ℝ)⁻¹ = 8 / 7 by norm_num] at h5
      have h6 := le_abs_self lo.Cm
      constructor <;> linarith only [hκp, hCent, hHn, hH₁, hαpos, hαle, hτ4, hAn, hA0E, hA0X,
          hApE0, hApX0, hAcE, hCXpE, hCXp2, hX2, hH₂, t1, t2, t3, h4, h5, h6, h3, h1.2]
    · change LowC11 pr.H₂ (h.R.datAt ω 0 (h.R.ret 0))
      obtain ⟨P, p1, p2, p3⟩ := hent0.2.2.2
      refine ⟨P, p1, p2, fun x => (p3 x).trans ?_⟩
      have hm' : (h.R.datAt ω 0 (h.R.ret 0)).m = K := by
        change 1 / (h.R.leg 0).γ = K
        exact hγK 0
      have hβ : 0 ≤ (h.R.datAt ω 0 (h.R.ret 0)).β := by
        change 0 ≤ remVar (h.R.leg 0).γ _
        unfold remVar
        have := (hγp 0).le
        positivity
      have h0 : 0 ≤ (h.R.datAt ω 0 (h.R.ret 0)).y x := by linarith only [hαpos, hαle, hτ4, (hy x).1]
      rw [hm', prH1, prH2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hH2H1 (Real.log_nonneg hK1)) hβ) h0
  · unfold CenHost.LastLeg
    rw [show pr.J M = J from hJ.symm]
    refine ⟨hNodes J hJ1 le_rfl, fun j hj x => ?_⟩
    rw [hNN] at hj
    have h3 := hOut J le_rfl j hj
    rw [hOutdef] at h3
    have h4 := (h3.2 hJ1).1 x
    have hτT : 7 * τ * tN h.R J ≤ tN h.R J :=
      mul_le_of_le_one_left (hT0' J) (by linarith only [hαpos, hαle, hτ4])
    have ha := hcapT J j
    have hq1 : 0 ≤ √(1 + ((h.R.leg J).t j - (h.R.leg J).t 0)) +
        ((h.R.leg J).t j - (h.R.leg J).t 0) * √(h.R.leg J).γ :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg ha (Real.sqrt_nonneg _))
    have hq2 : 0 ≤ 1 + Real.log (2 + ((h.R.leg J).t j - (h.R.leg J).t 0)) := by
      have := hlog2 J j
      linarith only [hαpos, hαle, hτ4, this]
    change _ ≤ Real.exp (tN h.R J + cx * (√(1 + ((h.R.leg J).t j - (h.R.leg J).t 0)) +
        ((h.R.leg J).t j - (h.R.leg J).t 0) * √(h.R.leg J).γ)) ∧
      _ ≤ Real.exp (tN h.R J + cx * (√(1 + ((h.R.leg J).t j - (h.R.leg J).t 0)) +
        ((h.R.leg J).t j - (h.R.leg J).t 0) * √(h.R.leg J).γ) +
        cx * (1 + Real.log (2 + ((h.R.leg J).t j - (h.R.leg J).t 0))))
    have hb1 := mul_le_mul_of_nonneg_right hcx hq1
    have hb2 := mul_le_mul_of_nonneg_right hcx hq2
    exact ⟨h4.1.trans (Real.exp_le_exp.2 (add_le_add hτT hb1)),
      h4.2.trans (Real.exp_le_exp.2 (add_le_add (add_le_add hτT hb1) hb2))⟩
  · have h3 := hOut J le_rfl (N J) le_rfl
    rw [hOutdef] at h3
    have h4 := (h3.2 hJ1).2.1
    have e1 : h.dT pr M ω = (h.R.leg J).dat ω (N J) := by
      unfold CenHost.dT LegRun.datAt
      rw [← hJ, hNN]
    rw [e1, hlogZ, ← hTJ]
    intro x x' z
    refine (h4 x x' z).trans (Real.exp_le_exp.2 ?_)
    rw [hγ J]
    refine lastTracks_last (by linarith only [hCXe,
        hH₃]) hCXp2.le ?_ (hT0' J) hΛ (hcapT J (N J)) (by
      have h5 := htlast J le_rfl (N J) le_rfl
      have h6 := hT0' J
      rw [ht0]
      linarith only [hlev0, hTJ, h5]) ?_
    · have h5 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith only [this]
      have h6 := mul_le_mul_of_nonneg_right hτ4 (hT0' J)
      have h7 := hT0' J
      linarith only [hlev0, hTJ, h5, h6]
    · have h5 : Real.log (2 + lastTime M) ≤ Real.log (3 * M) :=
        Real.log_le_log (by linarith only [hαpos, hαle, hτ4, hΛ, hΛT]) (by linarith only [hαpos,
            hαle, hτ4, hM8, hTlastM])
      have h6 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
        linarith only [this]
      rw [Real.log_mul (by norm_num) hM0.ne'] at h5
      linarith only [h5, h6]

end Anderson2D.Inner

end

end
