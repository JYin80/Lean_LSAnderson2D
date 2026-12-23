module

public import Anderson2D.Inner.Host
public import Anderson2D.Inner.HostAdapter
public import Anderson2D.Inner.Section
public import Anderson2D.ListTests.OfFail
public import Anderson2D.Inner.HostBlock
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Inner.LastExchange
public import Anderson2D.Inner.Witness
public import Anderson2D.Inner.TwoHistories

/-!
# The last tests

All last tests pass on the pre-test event, §33.6.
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

/-! ### Measurability of the last components -/

section Host

/-- An event which for each value of a finite measurable function is a measurable event. -/
private theorem lastTests_fin_meas {Ω β : Type*} [MeasurableSpace Ω] [Finite β] {f : Ω → β}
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
private theorem lastTests_finset_meas {Ω β : Type*} [MeasurableSpace Ω] [Finite β]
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

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e M : ℝ}

/-- The graphs of the levels depend on the history through the marked set only. -/
private theorem lastTests_act_eq {ω ω₀ : h.Ω}
    (hm : (h.gd pr M ω).marked = (h.gd pr M ω₀).marked) (j : ℕ) :
    (h.gd pr M ω).act j = (h.gd pr M ω₀).act j := by
  ext x y
  change (_ ∨ (_ ∧ x ∈ (h.gd pr M ω).marked ∧ y ∈ (h.gd pr M ω).marked)) ↔
    (_ ∨ (_ ∧ x ∈ (h.gd pr M ω₀).marked ∧ y ∈ (h.gd pr M ω₀).marked))
  rw [hm]
  rfl

/-- On a tested component the tests are the acceptance. -/
private theorem lastTests_fail_iff (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) {j : ℕ}
    (hj : 1 ≤ j) (hjJ : j ≤ pr.J M) {ω : h.Ω} {P : Finset (TileIndex h.N₁ h.N₂)}
    (hP : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P) :
    failR h.R h.rs pr.τ ω j P ↔ ¬ h.R.acc (j - 1) (Fintype.equivFin _ P) ω := by
  obtain ⟨h1, h2, h3⟩ := (hc.2.2 j hj hjJ).2 P ω
  simp only [hP, ite_true] at h1 h2
  rw [h3, h1, h2]
  rfl

/-- The marked set is a function of the history at the start. -/
private theorem lastTests_marked_meas (hw : WarmData (h.R.ret 0) h.rs) (X) :
    MeasurableSet[gridPast (h.R.ret 0)] {ω | (h.gd pr M ω).marked = X} := by
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  exact staticSel_meas h.Gs (fun j => (Real.log M)⁻¹ ^ 2 * cenU (pr.τ / 200) pr.C₁ pr.Rs M j)
    (fun ω A => (h.rs ω).B A) (fun A => (hw A).1) (pr.J M) X

/-- The weight of a set at most a threshold is an event of the start. -/
private theorem lastTests_wt_meas (hw : WarmData (h.R.ret 0) h.rs) (P) (U : ℝ) :
    MeasurableSet[gridPast (h.R.ret 0)] {ω | (h.gd pr M ω).wt P ≤ U} := by
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  exact measurableSet_le (Finset.measurable_sum _ fun A _ => (hw A).1) measurable_const

/-- The pair of the marked set and the outstanding set. -/
private theorem lastTests_pair_meas {m : MeasurableSpace h.Ω} (hm : ∀ X, MeasurableSet[m]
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
private theorem lastTests_out_meas (hR : h.R.OK) (hw : WarmData (h.R.ret 0) h.rs)
    (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) {i : ℕ} (hi : i ≤ pr.J M) :
    ∀ X, MeasurableSet[gridPast (h.R.ret i)] {ω | h.out pr M ω i = X} := by
  classical
  induction i with
  | zero =>
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
    refine lastTests_finset_meas fun A => ?_
    have e : {ω | A ∈ h.out pr M ω 0} = {ω | 0 < (h.rs ω).B A} := by
      ext ω
      exact GraphData.graphs_mem_out_zero _ _
    rw [e]
    exact measurableSet_lt measurable_const (hw A).1
  | succ i ih =>
    have h01 : h.R.ret i ≤ h.R.ret (i + 1) := hR.1.monotone (Nat.le_succ i)
    have h00 : h.R.ret 0 ≤ h.R.ret (i + 1) := hR.1.monotone (Nat.zero_le _)
    have hmk := fun X => gridPast_mono h00 _ (lastTests_marked_meas (pr := pr) (M := M) hw X)
    have hou := fun X => gridPast_mono h01 _ (ih (by omega) X)
    have hwt := fun P U => gridPast_mono h00 _ (lastTests_wt_meas (pr := pr) (M := M) hw P U)
    have hacc := fun c => (hR.2.2.2.1 i c).2
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret (i + 1))
    refine lastTests_finset_meas fun A =>
      lastTests_fin_meas (lastTests_pair_meas hmk hou) fun ω₀ => ?_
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
      rw [h1, lastTests_act_eq h1, show (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i =
        h.out pr M ω₀ i from h2] at h3
      exact h3
    refine ⟨{ω | (h.gd pr M ω).wt P ≤ (h.gd pr M ω₀).U (i + 1)}ᶜ ∪
      {ω | h.R.acc i (Fintype.equivFin _ P) ω}ᶜ, (hwt P _).compl.union (hacc _).compl,
      fun ω hω => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hω
    replace h1 : (h.gd pr M ω).marked = (h.gd pr M ω₀).marked := h1
    replace h2 : (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i = h.out pr M ω₀ i := h2
    have hP : compOf ((h.gd pr M ω).act (i + 1)) ((h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i) A =
        P := by rw [lastTests_act_eq h1, h2]
    have hlight : (h.gd pr M ω).Light (i + 1) P ↔
        (h.gd pr M ω).wt P ≤ (h.gd pr M ω₀).U (i + 1) :=
      ⟨fun hl => hl.2, fun hl => ⟨fun _ => by rw [h1]; exact hmP, hl⟩⟩
    have helig : (h.gd pr M ω).Light (i + 1) P →
        (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P := fun hl =>
      ⟨graphs_mem_comps.2 ⟨A, by rw [Nat.add_sub_cancel, h2]; exact hA, hP⟩, hl⟩
    have hfail := fun hl => lastTests_fail_iff hc (Nat.succ_pos i) hi (helig hl)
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

/-- The change of a set of supertiles is a function of the history at the start. -/
private theorem lastTests_Δ_meas (hw : WarmData (h.R.ret 0) h.rs)
    (P : Finset (TileIndex h.N₁ h.N₂)) :
    Measurable[gridPast (h.R.ret 0)] fun ω => (h.rs ω).Δ P := by
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [Resid.Δ, Matrix.sum_apply, Matrix.add_apply, rdiag, diagonal_apply]
  refine Finset.measurable_sum _ fun A _ => (hw A).2.1.eval_matrix.add ?_
  split_ifs
  · exact Complex.measurable_ofReal.comp ((measurable_pi_apply x).comp (hw A).2.2.1)
  · exact measurable_const

/-- The sets with a given support form an event of the start. -/
private theorem lastTests_supp_meas (hw : WarmData (h.R.ret 0) h.rs)
    (S : Finset (TileIndex h.N₁ h.N₂)) (F₀ : Finset (Site h.L)) :
    MeasurableSet[gridPast (h.R.ret 0)] {ω | (h.rs ω).supp S = F₀} := by
  classical
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  refine lastTests_finset_meas (fun x => ?_) F₀
  have e : {ω | x ∈ (h.rs ω).supp S} = ⋃ A ∈ S, ⋃ s ∈ {s : Finset (Site h.L) | x ∈ s},
      {ω | (h.rs ω).cells A = s} := by
    ext ω
    simp [Resid.supp]
  rw [e]
  exact MeasurableSet.biUnion S.countable_toSet fun A _ =>
    MeasurableSet.biUnion (Set.to_countable _) fun s _ => (hw A).2.2.2 s

/-- A set of supertiles is a last component by a measurable event. -/
private theorem lastTests_last_meas (hR : h.R.OK) (hw : WarmData (h.R.ret 0) h.rs)
    (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) (S : Finset (TileIndex h.N₁ h.N₂)) :
    MeasurableSet {ω | S ∈ h.last pr M ω} := by
  have hmk := fun X => gridPast_le _ _ (lastTests_marked_meas (pr := pr) (M := M) hw X)
  have hou := fun X => gridPast_le _ _ (lastTests_out_meas hR hw hc (le_refl (pr.J M)) X)
  refine lastTests_fin_meas (lastTests_pair_meas hmk hou) fun ω₀ => ?_
  have key : ∀ ω, ((h.gd pr M ω).marked, h.out pr M ω (pr.J M)) =
      ((h.gd pr M ω₀).marked, h.out pr M ω₀ (pr.J M)) → h.last pr M ω = h.last pr M ω₀ := by
    intro ω hω
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hω
    change comps ((h.gd pr M ω).act (pr.J M + 1)) (h.out pr M ω (pr.J M)) =
      comps ((h.gd pr M ω₀).act (pr.J M + 1)) (h.out pr M ω₀ (pr.J M))
    rw [lastTests_act_eq h1, show h.out pr M ω (pr.J M) = h.out pr M ω₀ (pr.J M) from h2]
  by_cases hS : S ∈ h.last pr M ω₀
  · exact ⟨Set.univ, MeasurableSet.univ, fun ω hω => ⟨fun _ => Set.mem_univ _, fun _ => by
      rw [key ω hω]; exact hS⟩⟩
  · exact ⟨∅, MeasurableSet.empty, fun ω hω => ⟨fun h3 => absurd (key ω hω ▸ h3) hS,
      fun h3 => absurd h3 (Set.notMem_empty _)⟩⟩

/-- The resolvent and the field at `T` are measurable, with constant mass and width. -/
private theorem lastTests_dT_meas (ok : h.OK lo pr e M) :
    (Measurable fun ω => (h.dT pr M ω).G) ∧ (Measurable fun ω => (h.dT pr M ω).ν) ∧
      ∀ ω, h.dT pr M ω = ⟨h.K M, 1 / h.K M * Real.exp (-lastTime M), (h.dT pr M ω).G,
        (h.dT pr M ω).ν⟩ := by
  obtain ⟨Ng, hN⟩ := ok.hyps
  have hr := hN (pr.J M)
  set r := h.R.leg (pr.J M) with hrdef
  set j := h.R.ret (pr.J M + 1) - h.R.ret (pr.J M)
  obtain ⟨hst, -⟩ := run_adapted lo.gp lo.aH lo.pow h.L h.n h.Ωs r Ng pr.N0 pr.AF
    (fun _ _ => 1) j hr measurable_const
  have hst' : Measurable fun ω => (r.st ω j).2 := hst.mono (gridPast_le _) le_rfl
  have hγ : 0 < r.γ := hr.2.2.2.2.1.1
  obtain ⟨-, hν, hG⟩ := rootField_smooth' (l := h.L) r.E r.γ hγ
  have hB := hr.2.1
  have hθ : Measurable fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site h.L) (Site h.L) ℂ // RealSym H}) :=
    (hB.1.mono (gridPast_le _) le_rfl).subtype_mk
  have h1 := hG.comp (hθ.prodMk (hst'.prodMk (measurable_const (a := r.t j))))
  have h2 := hν.comp (hθ.prodMk (hst'.prodMk (measurable_const (a := r.t j))))
  refine ⟨h1, h2, fun ω => ?_⟩
  have h3 := (uniform_datAt_ret h.R ok.coh (pr.J M) ω).1
  rw [ok.scale.1, ok.scale.2] at h3
  have h4 : gridTime (h.R.leg 0).g (h.R.ret (pr.J M + 1)) = lastTime M := ok.nodes.2.1
  rw [h4] at h3
  change h.R.datAt ω (pr.J M) (h.R.ret (pr.J M + 1)) = _
  unfold CenHost.dT
  rw [h3]
  unfold stateData'
  simp only [one_div_one_div]
  rfl

omit h in
/-- `B_G^F` of a measurable family of states of constant width is measurable. -/
private theorem lastTests_bF_meas {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} [NeZero L]
    {d : Ω → RespData L} (β₀ : ℝ) (hG : Measurable fun ω => (d ω).G)
    (hν : Measurable fun ω => (d ω).ν) (hβ : ∀ ω, (d ω).β = β₀) {N : ℕ} (e : Fin N → Site L) :
    Measurable fun ω => bF (d ω) e := by
  have h1 : Measurable fun ω => Rmat (d ω) := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    unfold Rmat
    by_cases hab : a = b
    · subst hab
      simp only [diagonal_apply_eq, hβ]
      have h2 : Measurable fun ω => (d ω).y a :=
        Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
      exact Complex.measurable_ofReal.comp (h2.const_mul β₀).sqrt
    · simp only [diagonal_apply_ne _ hab]
      exact measurable_const
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [bF, submatrix_apply, Matrix.mul_apply, id]
  exact Finset.measurable_sum _ fun z _ => (Finset.measurable_sum _ fun w _ =>
    h1.eval_matrix.mul hG.eval_matrix).mul_const _

/-- The joint conditions at `T` for a set `S` of supertiles, an extra site `x`, the support `F₀`
and an enumerated buffer: (33.10) [low:I:6] on the buffer, frames with a floor on the family `𝒟`,
and a witness (33.13) [low:I:9] above `2e^{−R}` on a member of `𝒟`. -/
def lastTests_Good (h : CenHost) (lo : LowPar) (pr : CenPar) (M : ℝ)
    (S : Finset (TileIndex h.N₁ h.N₂)) (x : Site h.L) (F₀ : Finset (Site h.L)) {N : ℕ}
    (e : Fin N → Site h.L) (𝒟 : Finset (Finset (Fin N))) (ω : h.Ω) : Prop :=
  ω ∈ h.Untr ∧ h.Reach ω (pr.J M + 1) ∧ S ∈ h.last pr M ω ∧
    (∀ z, 0 < ((h.dT pr M ω).ν z).im) ∧ LogCapLe (h.dT pr M ω) (h.logZ pr M) ∧
    (lastLen0 M ≤ N → ExteriorBudget (lastLen0 M) (patchC (h.dT pr M ω) e)
      (fun i => h.w0 lo M ω S (e i)) (M ^ 2 * dPow M (-(6 / 10000)))) ∧
    (∀ t ∈ 𝒟, ∃ U : Matrix (Fin N) (Fin (lastLen0 M)) ℂ, TwoGauss.IsFrame U t ∧
      Real.exp (-(M * dPow M (-(22 / 100000)) / 2)) ≤
        sv (bF (h.dT pr M ω) e * U) (lastLen0 M - 1)) ∧
    ∃ isNorm : Bool, ∃ t ∈ 𝒟, ∃ χ : Site h.L → ℂ,
      JointWitness (gB (h.dT pr M ω) ((h.rs ω).Δ S)) F₀ (Finset.univ.image e)
        (Real.exp (2 * h.logZ pr M)) (cenTau pr.c₃ M) (lastTime M) isNorm x χ ∧
      ∀ z ∈ t.image e, 2 * Real.exp (-cenR pr.c₃ M) ≤
        ‖jointWitnessVec (gB (h.dT pr M ω) ((h.rs ω).Δ S)) F₀ χ z‖

/-- The joint conditions form a measurable event. -/
private theorem lastTests_good_meas (ok : h.OK lo pr e M) (S : Finset (TileIndex h.N₁ h.N₂))
    (x : Site h.L) (F₀ : Finset (Site h.L)) {N : ℕ} (f : Fin N → Site h.L)
    (𝒟 : Finset (Finset (Fin N))) : MeasurableSet {ω | lastTests_Good h lo pr M S x F₀ f 𝒟 ω} := by
  obtain ⟨hG, hν, hd⟩ := lastTests_dT_meas ok
  obtain ⟨Ng, hN⟩ := ok.hyps
  have hw := ok.warmData.1
  have hΔ : Measurable fun ω => (h.rs ω).Δ S :=
    (lastTests_Δ_meas hw S).mono (gridPast_le _) le_rfl
  have m1 : MeasurableSet h.Untr := by
    unfold CenHost.Untr
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk => MeasurableSet.iInter
      fun x => measurableSet_le ?_ measurable_const
    have e1 : (fun ω : h.Ω => |drawAt ω k x|) = fun ω => |ω.2.1 ⟨k, hk⟩ x| := by
      funext ω
      simp [drawAt, hk]
    rw [e1]
    exact continuous_abs.measurable.comp ((measurable_pi_apply x).comp
      ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)))
  have m2 : MeasurableSet {ω | h.Reach ω (pr.J M + 1)} :=
    gridPast_le _ _ (uniform_reach_meas h.R ok.coh lo.gp lo.aH Ng pr.N0 pr.AF lo.pow hN
      (pr.J M + 1))
  have m3 := lastTests_last_meas ok.coh hw ok.comp S
  have m4 : MeasurableSet {ω | ∀ z, 0 < ((h.dT pr M ω).ν z).im} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun z => measurableSet_lt measurable_const
      (Complex.measurable_im.comp ((measurable_pi_apply z).comp hν))
  have m5 : MeasurableSet {ω | LogCapLe (h.dT pr M ω) (h.logZ pr M)} := by
    have h1 := uniform_logCap_meas (h.K M) (1 / h.K M * Real.exp (-lastTime M)) hG hν (h.logZ pr M)
    have e1 : {ω | LogCapLe (h.dT pr M ω) (h.logZ pr M)} = {ω | LogCapLe
        (uniform_dat (h.K M) (1 / h.K M * Real.exp (-lastTime M)) (fun ω => (h.dT pr M ω).G)
          (fun ω => (h.dT pr M ω).ν) ω) (h.logZ pr M)} := by
      ext ω
      change _ ↔ LogCapLe _ _
      rw [show uniform_dat (h.K M) (1 / h.K M * Real.exp (-lastTime M))
        (fun ω => (h.dT pr M ω).G) (fun ω => (h.dT pr M ω).ν) ω = h.dT pr M ω from (hd ω).symm]
      rfl
    rw [e1]
    exact h1
  have hC : Measurable fun ω => patchC (h.dT pr M ω) f :=
    Measurable.of_eval_matrix _ fun i j => hG.eval_matrix
  have hw0 : Measurable fun ω => fun i => h.w0 lo M ω S (f i) := by
    refine Measurable.of_eval fun i => ?_
    unfold CenHost.w0 Resid.d
    refine (Measurable.const_mul ?_ 2).add_const _
    exact continuous_abs.measurable.comp (Finset.measurable_sum _ fun A _ =>
      (measurable_pi_apply (f i)).comp ((hw A).2.2.1.mono (gridPast_le _) le_rfl))
  have m6 : MeasurableSet {ω | lastLen0 M ≤ N → ExteriorBudget (lastLen0 M)
      (patchC (h.dT pr M ω) f) (fun i => h.w0 lo M ω S (f i)) (M ^ 2 * dPow M (-(6 / 10000)))} := by
    by_cases hk : lastLen0 M ≤ N
    · simp only [hk, true_imp_iff]
      exact (hC.prodMk hw0) (last_budget_closed _ _).measurableSet
    · simp [hk]
  have hB : Measurable fun ω => bF (h.dT pr M ω) f :=
    lastTests_bF_meas (1 / h.K M * Real.exp (-lastTime M)) hG hν (fun ω => by rw [hd ω]) f
  have m7 : MeasurableSet {ω | ∀ t ∈ 𝒟, ∃ U : Matrix (Fin N) (Fin (lastLen0 M)) ℂ,
      TwoGauss.IsFrame U t ∧ Real.exp (-(M * dPow M (-(22 / 100000)) / 2)) ≤
        sv (bF (h.dT pr M ω) f * U) (lastLen0 M - 1)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
      hB (last_frame_closed t _ _).measurableSet
  have hgB : Measurable fun ω => gB (h.dT pr M ω) ((h.rs ω).Δ S) := by
    unfold gB
    exact last_inv_meas ((last_inv_meas hG).add hΔ)
  have m8 : MeasurableSet {ω | ∃ isNorm : Bool, ∃ t ∈ 𝒟, ∃ χ : Site h.L → ℂ,
      JointWitness (gB (h.dT pr M ω) ((h.rs ω).Δ S)) F₀ (Finset.univ.image f)
        (Real.exp (2 * h.logZ pr M)) (cenTau pr.c₃ M) (lastTime M) isNorm x χ ∧
      ∀ z ∈ t.image f, 2 * Real.exp (-cenR pr.c₃ M) ≤
        ‖jointWitnessVec (gB (h.dT pr M ω) ((h.rs ω).Δ S)) F₀ χ z‖} := by
    have e1 : {ω | ∃ isNorm : Bool, ∃ t ∈ 𝒟, ∃ χ : Site h.L → ℂ,
        JointWitness (gB (h.dT pr M ω) ((h.rs ω).Δ S)) F₀ (Finset.univ.image f)
          (Real.exp (2 * h.logZ pr M)) (cenTau pr.c₃ M) (lastTime M) isNorm x χ ∧
        ∀ z ∈ t.image f, 2 * Real.exp (-cenR pr.c₃ M) ≤
          ‖jointWitnessVec (gB (h.dT pr M ω) ((h.rs ω).Δ S)) F₀ χ z‖} =
        ⋃ isNorm : Bool, ⋃ t ∈ 𝒟, (fun ω => gB (h.dT pr M ω) ((h.rs ω).Δ S)) ⁻¹'
          {Gb | ∃ χ : Site h.L → ℂ, JointWitness Gb F₀ (Finset.univ.image f)
            (Real.exp (2 * h.logZ pr M)) (cenTau pr.c₃ M) (lastTime M) isNorm x χ ∧
          ∀ z ∈ t.image f, 2 * Real.exp (-cenR pr.c₃ M) ≤ ‖jointWitnessVec Gb F₀ χ z‖} := by
      ext ω
      simp
    rw [e1]
    exact MeasurableSet.iUnion fun isNorm => MeasurableSet.biUnion 𝒟.countable_toSet fun t _ =>
      hgB (last_witness_closed F₀ _ _ (Real.exp_pos _) _ _ _ isNorm x).measurableSet
  exact m1.inter (m2.inter (m3.inter (m4.inter (m5.inter (m6.inter (m7.inter m8))))))

end Host

/-! ### The scalar bounds -/

/-- `D^x = M^{x/10^4}` for `M ≥ 0`. -/
private theorem lastTests_dPow {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM]
  congr 1
  ring

/-- `A log M ≤ M^r` eventually, for `r > 0`. -/
private theorem lastTests_log_rpow (A : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ M in atTop, A * Real.log M ≤ M ^ r := by
  have hK : (0 : ℝ) < |A| + 1 := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound (one_div_pos.2 hK),
    eventually_ge_atTop (1 : ℝ)] with M hM h1
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg h1
  rw [Real.norm_of_nonneg hΛ, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_div,
    inv_mul_eq_div, le_div_iff₀ hK] at hM
  have := mul_le_mul_of_nonneg_left (le_abs_self A) hΛ
  nlinarith

/-- `M^{1/2} ≤ T` and `A log M ≤ √T` eventually. -/
private theorem lastTests_time (A : ℝ) : ∀ᶠ M in atTop, A * Real.log M ≤ √(lastTime M) ∧
    1 ≤ lastTime M ∧ √M ≤ lastTime M := by
  filter_upwards [lastTests_log_rpow A (r := 1 / 4) (by norm_num), eventually_ge_atTop (1 : ℝ)]
    with M hA h1
  have hM0 : 0 < M := by linarith
  have hT : lastTime M = M ^ (1 - 1 / 10 ^ 8 : ℝ) := by
    unfold lastTime
    rw [lastTests_dPow hM0.le]
    nth_rw 1 [← Real.rpow_one M]
    rw [← Real.rpow_add hM0]
    norm_num
  have h2 : √M ≤ lastTime M := by
    rw [hT, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  refine ⟨hA.trans ?_, (Real.one_le_sqrt.2 h1).trans h2, h2⟩
  refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) h2)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le, Real.sqrt_eq_rpow]
  norm_num

/-- A larger constant in the central range. -/
private theorem lastTests_range {C B M K p : ℝ} (hC : 0 < C) (hCB : C ≤ B) (h : CenRange C M K p) :
    0 < K ∧ CenRange B M K p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hM0 : 0 < M := by
    by_contra hM
    have h6 : 0 ≤ C * (M / Real.log M) := by linarith
    have h7 : M / Real.log M ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 hM) (by linarith)
    nlinarith
  have hq : 0 < M / Real.log M := div_pos hM0 (by linarith)
  have hK : 0 < K := by
    by_contra hK
    nlinarith
  exact ⟨hK, h1, h2.trans (by gcongr), h3.trans (by gcongr), h4, h5.trans (by gcongr)⟩

/-- The scalar bounds of §33.6 at the size `M`: `R` and `k_0` against the thresholds of the failure
section, the logarithms of the sizes, the budget, the floor and the ranks against `R` and `k_0R`,
the scales of the exact equation, and the union over sites and candidates. -/
structure lastTests_Num (D₂ H₃ Cx ε₀ c₄ CF R₀ : ℝ) (n₀ : ℕ) (c₃ M K p lZ : ℝ) : Prop where
  /-- `M ≥ 1`. -/
  one : 1 ≤ M
  /-- `Λ ≥ 1`. -/
  log : 1 ≤ Real.log M
  /-- `K ≥ 1`. -/
  mass : 1 ≤ K
  /-- `log K ≤ 2Λ`. -/
  logK : Real.log K ≤ 2 * Real.log M
  /-- `R` is above the threshold. -/
  largeR : R₀ ≤ cenR c₃ M ∧ 4 ≤ cenR c₃ M ∧ cenR c₃ M ≤ M
  /-- `k_0` is above the threshold. -/
  largek : n₀ ≤ lastLen0 M ∧ 1 ≤ lastLen0 M
  /-- `0 < τ_* ≤ 1`. -/
  tau : 0 < cenTau c₃ M ∧ cenTau c₃ M ≤ 1
  /-- `log Z₀` is above the logarithms of the sizes. -/
  sizes : (D₂ + 18) * Real.log M ≤ lZ
  /-- The entries and the sizes on the scale `R`. -/
  cap : lZ + (D₂ + 18) * Real.log M ≤ ε₀ * cenR c₃ M
  /-- The deviation `σ` against `e^{−20R}`. -/
  dev : (2 * D₂ + 130) * Real.log M ≤ 20 * cenR c₃ M
  /-- The number of families of sites. -/
  count : lastLen M * ((D₂ + 7) * Real.log M) ≤ ε₀ * lastLen0 M * cenR c₃ M
  /-- The exterior budget. -/
  budget : (M ^ 2 * dPow M (-(6 / 10000)) + 1) * ((4 * D₂ + 141) * Real.log M) ≤
    ε₀ * lastLen0 M * cenR c₃ M
  /-- The floor. -/
  floor : (1 + (lZ + (2 * D₂ + 30) * Real.log M) + M * dPow M (-(22 / 100000)) / 2) *
    ((4 * D₂ + 141) * Real.log M) ≤ ε₀ * cenR c₃ M
  /-- The low rank part. -/
  rank : 300 * (M * dPow M (-(3 / 10000)) + 1) ≤ lastLen0 M
  /-- The scale of the exact equation. -/
  exact : Cx * (2 * lZ) ≤ cenTau c₃ M * lastTime M
  /-- The volume against the time. -/
  vol : p ≤ Real.exp (lastTime M) ∧ 1 ≤ lastTime M
  /-- The range of the reference matrix. -/
  hop : K ^ (2 * D₂) ≤ Real.exp (lastTime M / 8)
  /-- The number of sites of a buffer. -/
  sites : M ^ D₂ * (H₃ * p + H₃ * p) * (2 * M ^ 2 + 1) ^ 2 + 1 ≤ M ^ (D₂ + 6)
  /-- The norm of a change. -/
  change : 2 * M ^ D₂ * (H₃ * p) ≤ M ^ (D₂ + 2)
  /-- The union bound. -/
  union : (CF + 62) * p + Real.log 2 ≤ c₄ * lastLen0 M * cenR c₃ M ∧
    (CF + 62) * p + Real.log 2 ≤ cenR c₃ M ^ 2 / 4

/-- The scalar bounds hold eventually, uniformly in the central range. -/
private theorem lastTests_num {C₁ Rs c₃ H₃ C D₂ Cx ε₀ c₄ CF R₀ : ℝ} {n₀ : ℕ} (hC₁ : 1 < C₁)
    (hRs : 1 < Rs) (hc₃ : 0 < c₃) (hH : 1 ≤ H₃) (hC : 1 ≤ C) (hD : 10 ≤ D₂) (hCx : 1 ≤ Cx)
    (hε : 0 < ε₀) (hc₄ : 0 < c₄) (hCF : 0 ≤ CF) :
    ∀ᶠ M in atTop, ∀ K p : ℝ, CenRange C M K p →
      lastTests_Num D₂ H₃ Cx ε₀ c₄ CF R₀ n₀ c₃ M K p
        (H₃ * (levelTime C₁ Rs M (cenJ C₁ Rs M) + √(lastTime M) + lastTime M / √K +
          Real.log M)) := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = H₃ + C + 20000 * (D₂ + 7) + (4 * D₂ + 141) + CF + 64 := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min (min ε₀ c₄) (min (1 / 4) (1 / (2 * Cx))) := ⟨_, rfl⟩
  have hB : 1 ≤ B := by rw [hBdef]; linarith
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min (lt_min hε hc₄) (lt_min (by norm_num) (by positivity))
  have hδε : δ ≤ ε₀ := hδdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hδc : δ ≤ c₄ := hδdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hδ4 : δ ≤ 1 / 4 := hδdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hδx : 2 * Cx * δ ≤ 1 := by
    have h1 : δ ≤ 1 / (2 * Cx) := hδdef ▸ (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at h1
  have hτ : ∀ᶠ M in atTop, cenTau c₃ M ≤ 1 := by
    have h0 : Tendsto (fun M : ℝ => c₃ * M ^ (-(8 / 100000 / 10000) : ℝ)) atTop (𝓝 (c₃ * 0)) :=
      (tendsto_rpow_neg_atTop (by norm_num)).const_mul c₃
    rw [mul_zero] at h0
    filter_upwards [h0.eventually_le_const one_pos, eventually_gt_atTop (0 : ℝ)] with M h1 h2
    unfold cenTau
    rw [lastTests_dPow h2.le]
    convert h1 using 3
    norm_num
  have hk : ∀ᶠ M in atTop, (n₀ : ℝ) ≤ M * dPow M (-(3 / 10000)) := by
    filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop
      (n₀ : ℝ), eventually_ge_atTop (1 : ℝ)] with M h1 h2
    refine h1.trans ?_
    have h3 : 0 < M := by linarith
    rw [lastTests_dPow h3.le]
    nth_rw 2 [← Real.rpow_one M]
    rw [← Real.rpow_add h3]
    exact Real.rpow_le_rpow_of_exponent_le h2 (by norm_num)
  filter_upwards [inner_rows hC₁ hRs hc₃ hB hδ, hτ, hk, lastTests_time (32 * D₂ + 2),
    eventually_ge_atTop (18 * H₃ * C + 1), eventually_ge_atTop C,
    Real.tendsto_log_atTop.eventually_ge_atTop (max R₀ 4)] with M hr hτ hk hT hMs hMC hΛR K p hKp
  obtain ⟨hK0, hr'⟩ := lastTests_range (B := B) (by linarith) (by rw [hBdef]; linarith) hKp
  obtain ⟨-, -, -, -, -, r6, -, r8, r9, r10, r11, r12, -, -, -, -, r17⟩ := hr K p hr'
  obtain ⟨hΛ, hK1, hK2, hp1, hp2⟩ := hKp
  have hM1 : 1 ≤ M := by nlinarith [mul_nonneg (show 0 ≤ H₃ by linarith) (show 0 ≤ C by linarith)]
  have hM0 : 0 < M := by linarith
  set Λ := Real.log M with hΛdef
  set T := lastTime M with hTdef
  set R := cenR c₃ M with hRdef
  set S := levelTime C₁ Rs M (cenJ C₁ Rs M) + √T + T / √K + Λ with hS
  have hT1 : 1 ≤ T := hT.2.1
  have hTJ : 0 ≤ levelTime C₁ Rs M (cenJ C₁ Rs M) := by
    unfold levelTime
    have : 0 ≤ Real.log M := by linarith
    positivity
  have hSΛ : Λ ≤ S := by
    have h1 : 0 ≤ T / √K := by positivity
    have h2 : 0 ≤ √T := Real.sqrt_nonneg _
    linarith
  have hS1 : 1 ≤ S := hΛ.trans hSΛ
  have hτ0 : 0 < cenTau c₃ M := mul_pos hc₃ (by rw [lastTests_dPow hM0.le]; positivity)
  have hR0 : 0 ≤ R := by
    rw [hRdef]
    unfold cenR
    positivity
  have hRT : 1000 * R = cenTau c₃ M * T := by
    rw [hRdef]
    unfold cenR
    ring
  have hk0 : (0 : ℝ) ≤ lastLen0 M := Nat.cast_nonneg _
  have hkR : 0 ≤ (lastLen0 M : ℝ) * R := mul_nonneg hk0 hR0
  -- `B S ≤ δ R`
  have hBS : B * S ≤ δ * R := by
    refine le_trans ?_ r8
    exact le_mul_of_one_le_right (mul_nonneg (by linarith) (by linarith)) hΛ
  have hBSR : ∀ c, 0 ≤ c → c ≤ B → c * S ≤ δ * R := fun c _ h2 =>
    (mul_le_mul_of_nonneg_right h2 (by linarith)).trans hBS
  have hδR : δ * R ≤ ε₀ * R := mul_le_mul_of_nonneg_right hδε hR0
  have hδR1 : δ * R ≤ R := mul_le_of_le_one_left hR0 (hδ4.trans (by norm_num))
  have hDS : ∀ c, 0 ≤ c → c * Λ ≤ c * S := fun c h => mul_le_mul_of_nonneg_left hSΛ h
  have hΛR' : Λ ≤ R := by
    have h1 := hBSR 1 zero_le_one hB
    linarith
  have hKM : K ≤ C * M := by
    refine hK2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact div_le_self hM0.le hΛ
  have hpM : p ≤ C * M := by
    refine hp2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact div_le_self hM0.le hΛ
  have hCM : C * M ≤ Real.exp (2 * Λ) := by
    have h1 : Real.exp (2 * Λ) = M * M := by
      rw [two_mul, Real.exp_add, hΛdef, Real.exp_log hM0]
    rw [h1]
    exact mul_le_mul_of_nonneg_right hMC hM0.le
  have hlogK : Real.log K ≤ 2 * Λ := (Real.log_le_iff_le_exp hK0).2 (hKM.trans hCM)
  have hMd : 0 ≤ M * dPow M (-(3 / 10000)) := by
    rw [lastTests_dPow hM0.le]
    positivity
  have hMd2 : 0 ≤ M * dPow M (-(22 / 100000)) := by
    rw [lastTests_dPow hM0.le]
    positivity
  have hMd6 : 0 ≤ M ^ 2 * dPow M (-(6 / 10000)) := by
    rw [lastTests_dPow hM0.le]
    positivity
  have hK1' : 1 ≤ K := by linarith
  have hsqT : √T ≤ T := by
    rw [Real.sqrt_le_left (zero_le_one.trans hT1)]
    exact le_self_pow₀ hT1 two_ne_zero
  have hP : 0 < M ^ D₂ := Real.rpow_pos_of_pos hM0 _
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hH0 : 0 ≤ H₃ := by linarith
  have hBp : (CF + 62) * p + Real.log 2 ≤ B * p := by
    have h1 : (CF + 63) * p ≤ B * p :=
      mul_le_mul_of_nonneg_right (by rw [hBdef]; linarith) (by linarith)
    linarith
  refine ⟨hM1, hΛ, hK1', hlogK, ⟨((le_max_left _ _).trans hΛR).trans hΛR',
    ((le_max_right _ _).trans hΛR).trans hΛR', ?_⟩, ⟨?_, ?_⟩, ⟨hτ0, hτ⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    r11, ?_, ⟨?_, hT1⟩, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · have h1 : cenTau c₃ M * T ≤ T := mul_le_of_le_one_left (by linarith) hτ
    have h2 : T ≤ M := by
      rw [hTdef]
      unfold lastTime
      rw [lastTests_dPow hM0.le]
      exact mul_le_of_le_one_right hM0.le
        (Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num))
    linarith
  · have h1 : (n₀ : ℝ) ≤ lastLen0 M := by linarith
    exact_mod_cast h1
  · have h1 : (1 : ℝ) ≤ lastLen0 M := by linarith
    exact_mod_cast h1
  · have h1 : (32 * D₂ + 2) * Λ ≤ S := by
      have h2 : 0 ≤ T / √K := by positivity
      linarith [hT.1]
    have h3 : (D₂ + 18) * Λ ≤ (32 * D₂ + 2) * Λ :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    exact (h3.trans h1).trans (le_mul_of_one_le_left (by linarith) hH)
  · have h1 := hBSR (H₃ + (D₂ + 18)) (by linarith) (by rw [hBdef]; linarith)
    have h2 := hDS (D₂ + 18) (by linarith)
    linarith
  · have h1 := hBSR (2 * D₂ + 130) (by linarith) (by rw [hBdef]; linarith)
    have h2 := hDS (2 * D₂ + 130) (by linarith)
    linarith
  · have h1 : (lastLen M : ℝ) ≤ 20000 * lastLen0 M := by
      have h2 : 1 ≤ lastLen0 M := by
        have h1 : (1 : ℝ) ≤ lastLen0 M := by linarith
        exact_mod_cast h1
      have h3 : lastLen M ≤ 20000 * lastLen0 M := by
        unfold lastLen0 at h2 ⊢
        omega
      exact_mod_cast h3
    have h2 := hBSR (20000 * (D₂ + 7)) (by linarith) (by rw [hBdef]; linarith)
    have h3 := hDS (20000 * (D₂ + 7)) (by linarith)
    calc (lastLen M : ℝ) * ((D₂ + 7) * Λ) ≤ 20000 * lastLen0 M * ((D₂ + 7) * Λ) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) (by linarith))
      _ = lastLen0 M * (20000 * (D₂ + 7) * Λ) := by ring
      _ ≤ lastLen0 M * (ε₀ * R) := mul_le_mul_of_nonneg_left (by linarith) hk0
      _ = _ := by ring
  · have h1 : (M ^ 2 * dPow M (-(6 / 10000)) + 1) * ((4 * D₂ + 141) * Λ) ≤
        B * (M ^ 2 * dPow M (-(6 / 10000)) + 1) * Λ := by
      have h2 : 0 ≤ (M ^ 2 * dPow M (-(6 / 10000)) + 1) * Λ :=
        mul_nonneg (by linarith) (by linarith)
      have h3 : 4 * D₂ + 141 ≤ B := by rw [hBdef]; linarith
      have h4 := mul_le_mul_of_nonneg_right h3 h2
      linarith
    refine (h1.trans r9).trans ?_
    rw [mul_assoc ε₀]
    exact mul_le_mul_of_nonneg_right hδε hkR
  · refine le_trans ?_ (r10.trans hδR)
    have h1 : 1 + (H₃ * S + (2 * D₂ + 30) * Λ) ≤ B * S := by
      have h2 := hDS (2 * D₂ + 30) (by linarith)
      have h3 : (1 + H₃ + (2 * D₂ + 30)) * S ≤ B * S :=
        mul_le_mul_of_nonneg_right (by rw [hBdef]; linarith) (by linarith)
      linarith
    have h4 : 1 + (H₃ * S + (2 * D₂ + 30) * Λ) + M * dPow M (-(22 / 100000)) / 2 ≤
        M * dPow M (-(22 / 100000)) + B * S + Λ := by linarith
    have h5 : 4 * D₂ + 141 ≤ B := by rw [hBdef]; linarith
    have h6 : 0 ≤ M * dPow M (-(22 / 100000)) + B * S + Λ := by
      have := mul_nonneg (show 0 ≤ B by linarith) (show 0 ≤ S by linarith)
      linarith
    calc _ ≤ (M * dPow M (-(22 / 100000)) + B * S + Λ) * (B * Λ) :=
          mul_le_mul h4 (mul_le_mul_of_nonneg_right h5 (by linarith))
            (mul_nonneg (by linarith) (by linarith)) h6
      _ = _ := by ring
  · have h1 := hBSR H₃ hH0 (by rw [hBdef]; linarith)
    rw [← hRT]
    calc Cx * (2 * (H₃ * S)) = 2 * Cx * (H₃ * S) := by ring
      _ ≤ 2 * Cx * (δ * R) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 2 * Cx * δ * R := by ring
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right hδx hR0
      _ ≤ 1000 * R := by linarith
  · refine (hpM.trans hCM).trans (Real.exp_le_exp.2 ?_)
    have h1 : 0 ≤ D₂ * Λ := mul_nonneg (by linarith) (by linarith)
    linarith [hT.1]
  · rw [Real.rpow_def_of_pos hK0]
    refine Real.exp_le_exp.2 ?_
    have h1 : Real.log K * (2 * D₂) ≤ 2 * Λ * (2 * D₂) :=
      mul_le_mul_of_nonneg_right hlogK (by linarith)
    linarith [hT.1]
  · have h1 : (2 * M ^ 2 + 1) ^ 2 ≤ 9 * M ^ 4 := by
      have h2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
      calc (2 * M ^ 2 + 1) ^ 2 ≤ (3 * M ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith only [h2]) 2
        _ = 9 * M ^ 4 := by ring
    have h2 : M ^ (D₂ + 6) = M ^ D₂ * (M * M ^ 5) := by
      rw [Real.rpow_add hM0, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have h3 : 1 ≤ M ^ D₂ * M ^ 5 :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hM1 (by linarith)) (one_le_pow₀ hM1)
    have h4 : H₃ * p ≤ H₃ * (C * M) := mul_le_mul_of_nonneg_left hpM hH0
    have h5 : 0 ≤ H₃ * p := mul_nonneg hH0 (by linarith)
    calc M ^ D₂ * (H₃ * p + H₃ * p) * (2 * M ^ 2 + 1) ^ 2 + 1
        ≤ M ^ D₂ * (H₃ * (C * M) + H₃ * (C * M)) * (9 * M ^ 4) + M ^ D₂ * M ^ 5 := by gcongr
      _ = (18 * H₃ * C + 1) * (M ^ D₂ * M ^ 5) := by ring
      _ ≤ M * (M ^ D₂ * M ^ 5) := mul_le_mul_of_nonneg_right hMs (by positivity)
      _ = _ := by rw [h2]; ring
  · have h2 : M ^ (D₂ + 2) = M ^ D₂ * (M * M) := by
      rw [Real.rpow_add hM0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have h4 : H₃ * p ≤ H₃ * (C * M) := mul_le_mul_of_nonneg_left hpM hH0
    have h5 : 0 ≤ H₃ * C := mul_nonneg hH0 (by linarith)
    calc 2 * M ^ D₂ * (H₃ * p) ≤ 2 * M ^ D₂ * (H₃ * (C * M)) := by gcongr
      _ = M ^ D₂ * (2 * H₃ * C * M) := by ring
      _ ≤ M ^ D₂ * (M * M) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hM0.le) hP.le
          linarith
      _ = _ := h2.symm
  · have h1 : B * p ≤ B * (p + Λ + lastLen M + lastCount M * Λ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have h2 : (0 : ℝ) ≤ lastLen M := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ lastCount M * Λ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith
    refine (hBp.trans (h1.trans r6)).trans ?_
    rw [mul_assoc c₄]
    exact mul_le_mul_of_nonneg_right hδc hkR
  · have h1 : δ * R ^ 2 ≤ 1 / 4 * R ^ 2 := mul_le_mul_of_nonneg_right hδ4 (sq_nonneg _)
    linarith

/-! ### The residuals of a component -/

/-- A ball of the torus has at most `(2r + 1)²` sites. -/
private theorem lastTests_ball {L : ℕ} [NeZero L] (z : Site L) (r : ℕ) :
    (Finset.univ.filter fun x : Site L => torusDist x z ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  have h1 : (Finset.univ.filter fun x : Site L => torusDist x z ≤ r) ⊆
      (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).image
        fun k => (z.1 + (k.1 : ZMod L), z.2 + (k.2 : ZMod L)) := by
    have key : ∀ a b : ZMod L, cyclicDist a b ≤ r →
        ∃ k : ℤ, k ∈ Finset.Icc (-(r : ℤ)) r ∧ b + (k : ZMod L) = a := by
      intro a b hab
      unfold cyclicDist at hab
      rcases min_le_iff.1 hab with h | h
      · refine ⟨((a - b).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
      · refine ⟨-((b - a).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
        rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
    intro x hx
    have h2 : torusDist x z ≤ r := (Finset.mem_filter.1 hx).2
    unfold torusDist at h2
    obtain ⟨k, hk, hk'⟩ := key x.1 z.1 ((le_max_left _ _).trans h2)
    obtain ⟨m, hm, hm'⟩ := key x.2 z.2 ((le_max_right _ _).trans h2)
    exact Finset.mem_image.2 ⟨(k, m), Finset.mem_product.2 ⟨hk, hm⟩, Prod.ext hk' hm'⟩
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_product, Int.card_Icc, sq]
  congr 1 <;> omega

/-- A sum of real symmetric matrices is real symmetric. -/
private theorem lastTests_realSym_sum {L : ℕ} [NeZero L] {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Site L) (Site L) ℂ) (hf : ∀ i ∈ s, RealSym (f i)) :
    RealSym (∑ i ∈ s, f i) := by
  refine ⟨?_, fun x z => ?_⟩
  · unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun i hi => (hf i hi).1
  · rw [Matrix.sum_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun i hi => (hf i hi).2 x z

/-- A real diagonal is real symmetric. -/
private theorem lastTests_realSym_diag {L : ℕ} [NeZero L] (v : Site L → ℝ) : RealSym (rdiag v) := by
  refine ⟨isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (v x)),
    fun x z => ?_⟩
  unfold rdiag
  rw [diagonal_apply]
  split_ifs <;> simp

/-- A sum of two real symmetric matrices is real symmetric. -/
private theorem lastTests_realSym_add {L : ℕ} [NeZero L] {A B : Matrix (Site L) (Site L) ℂ}
    (hA : RealSym A) (hB : RealSym B) : RealSym (A + B) :=
  ⟨hA.1.add hB.1, fun x z => by rw [Matrix.add_apply, Complex.add_im, hA.2, hB.2, add_zero]⟩

section Resid

variable {L : ℕ} [NeZero L] {N₁ N₂ : ℕ} {D₂ M K : ℝ}
  {tile : Site L → TileIndex N₁ N₂} {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂}

/-- The change of a component is real symmetric. -/
private theorem lastTests_resid_real (hr : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂)) :
    RealSym (r.Δ S) :=
  lastTests_realSym_sum _ _ fun A _ => lastTests_realSym_add (hr A).2.1 (lastTests_realSym_diag _)

/-- The residual of one supertile lives on its cells. -/
private theorem lastTests_resid_cell (hr : ResidOK D₂ M K tile C r) (A : TileIndex N₁ N₂)
    {x z : Site L} (h : x ∉ r.cells A ∨ z ∉ r.cells A) :
    (r.lr A + rdiag (r.dg A)) x z = 0 := by
  obtain ⟨-, -, -, h1, h2, -⟩ := hr A
  rw [Matrix.add_apply, h1 x z h, zero_add, rdiag, diagonal_apply]
  split_ifs with hx
  · subst hx
    rw [h2 x (h.elim id id), Complex.ofReal_zero]
  · rfl

/-- The change of a component lives on its residual cells. -/
private theorem lastTests_resid_supp (hr : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂))
    {x z : Site L} (h : x ∉ r.supp S ∨ z ∉ r.supp S) : r.Δ S x z = 0 := by
  unfold Resid.Δ
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun A hA => lastTests_resid_cell hr A (h.imp ?_ ?_) <;>
  · intro h1 h2
    exact h1 (Finset.mem_biUnion.2 ⟨A, hA, h2⟩)

/-- The number of residual cells of a component. -/
private theorem lastTests_resid_card (hr : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂)) :
    ((r.supp S).card : ℝ) ≤ M ^ D₂ * (S.card + ∑ A ∈ S, r.B A) := by
  have h1 : ((r.supp S).card : ℝ) ≤ ∑ A ∈ S, ((r.cells A).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  refine h1.trans ?_
  calc ∑ A ∈ S, ((r.cells A).card : ℝ) ≤ ∑ A ∈ S, M ^ D₂ * (1 + r.B A) :=
        Finset.sum_le_sum fun A _ => (hr A).2.2.2.2.2.2.2.2.1
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp

/-- The sizes of the low rank part and of the diagonal of a component. -/
private theorem lastTests_resid_sizes (hr : ResidOK D₂ M K tile C r) (hM : 1 ≤ M) (hK : 0 < K)
    (hKM : K ≤ M) (hD : 10 ≤ D₂) (S : Finset (TileIndex N₁ N₂)) :
    ‖r.D S‖ ≤ M ^ D₂ * ∑ A ∈ S, r.B A ∧ ∀ x, |r.d S x| ≤ M ^ D₂ * ∑ A ∈ S, r.B A := by
  have hM0 : 0 < M := by linarith
  have h2 : K ^ (0.02 : ℝ) * dPow M (1 / 320000) ≤ M ^ D₂ := by
    have h3 : K ^ (0.02 : ℝ) ≤ M ^ (0.02 : ℝ) := Real.rpow_le_rpow hK.le hKM (by norm_num)
    calc K ^ (0.02 : ℝ) * dPow M (1 / 320000)
        ≤ M ^ (0.02 : ℝ) * M ^ (1 / 320000 / 10000 : ℝ) := by
          rw [lastTests_dPow hM0.le]
          gcongr
      _ = M ^ (0.02 + 1 / 320000 / 10000 : ℝ) := (Real.rpow_add hM0 _ _).symm
      _ ≤ M ^ D₂ := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  constructor
  · unfold Resid.D
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => (hr A).2.2.2.2.2.2.2.2.2.2.1)
  · intro x
    unfold Resid.d
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => ?_)
    obtain ⟨h0, -, -, -, -, h3, h4, -⟩ := hr A
    by_cases hA : A ∈ C
    · refine (Finset.single_le_sum (f := fun x => |r.dg A x|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ x)).trans ((h3 hA).2.trans (mul_le_mul_of_nonneg_right h2 h0))
    · rw [(h4 hA).1]
      simp only [Pi.zero_apply, abs_zero]
      positivity

/-- The change of a component is its low rank part plus its diagonal. -/
private theorem lastTests_change_eq (r : Resid L N₁ N₂) (S : Finset (TileIndex N₁ N₂)) :
    r.Δ S = r.D S + rdiag (r.d S) := by
  unfold Resid.Δ Resid.D
  rw [Finset.sum_add_distrib]
  congr 1
  ext x z
  rw [Matrix.sum_apply]
  simp only [rdiag, diagonal_apply]
  split_ifs
  · unfold Resid.d
    push_cast
    rfl
  · simp

/-- The norm of the change of a component. -/
private theorem lastTests_change_norm (hr : ResidOK D₂ M K tile C r) (hM : 1 ≤ M) (hK : 0 < K)
    (hKM : K ≤ M) (hD : 10 ≤ D₂) (S : Finset (TileIndex N₁ N₂)) :
    ‖r.Δ S‖ ≤ 2 * M ^ D₂ * ∑ A ∈ S, r.B A := by
  obtain ⟨h1, h2⟩ := lastTests_resid_sizes hr hM hK hKM hD S
  rw [lastTests_change_eq]
  have h0 : 0 ≤ M ^ D₂ * ∑ A ∈ S, r.B A := (norm_nonneg _).trans h1
  have h3 : ‖(rdiag (r.d S) : Matrix (Site L) (Site L) ℂ)‖ ≤ M ^ D₂ * ∑ A ∈ S, r.B A := by
    unfold rdiag
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg h0).2 fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact h2 x
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The low rank part and the diagonal live on the residual cells. -/
private theorem lastTests_parts_supp (hr : ResidOK D₂ M K tile C r)
    (S : Finset (TileIndex N₁ N₂)) : (∀ x z, x ∉ r.supp S ∨ z ∉ r.supp S → r.D S x z = 0) ∧
      ∀ x ∉ r.supp S, r.d S x = 0 := by
  constructor
  · intro x z h
    unfold Resid.D
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun A hA => (hr A).2.2.2.1 x z (h.imp ?_ ?_) <;>
    · intro h1 h2
      exact h1 (Finset.mem_biUnion.2 ⟨A, hA, h2⟩)
  · intro x hx
    unfold Resid.d
    exact Finset.sum_eq_zero fun A hA => (hr A).2.2.2.2.1 x fun h =>
      hx (Finset.mem_biUnion.2 ⟨A, hA, h⟩)

/-- The change of a component in the coordinates of a patch that contains its cells. -/
private theorem lastTests_change_patch (hr : ResidOK D₂ M K tile C r)
    (S : Finset (TileIndex N₁ N₂)) {N : ℕ} {e : Fin N → Site L} (he : Function.Injective e)
    (hs : r.supp S ⊆ Finset.univ.image e) :
    inc e * ((r.D S).submatrix e e + rdiag fun i => r.d S (e i)) * (inc e)ᴴ = r.Δ S := by
  have hE : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (x z : Site L), (inc e * A * (inc e)ᴴ) x z =
      ∑ i, ∑ j, (if e i = x then 1 else 0) * A i j * (if e j = z then 1 else 0) := by
    intro A x z
    simp only [Matrix.mul_apply, inc, of_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  obtain ⟨h1, h2⟩ := lastTests_parts_supp hr S
  ext x z
  rw [hE, lastTests_change_eq, Matrix.add_apply]
  by_cases hx : ∃ i, e i = x
  · obtain ⟨i, rfl⟩ := hx
    rw [Finset.sum_eq_single i (fun i' _ h => by simp [he.ne h]) (by simp)]
    by_cases hz : ∃ j, e j = z
    · obtain ⟨j, rfl⟩ := hz
      rw [Finset.sum_eq_single j (fun j' _ h => by simp [he.ne h]) (by simp)]
      simp only [ite_true, one_mul, mul_one, Matrix.add_apply, submatrix_apply, rdiag,
        diagonal_apply, he.eq_iff]
    · push Not at hz
      have hz' : z ∉ r.supp S := fun h => by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hs h)
        exact hz j hj
      rw [Finset.sum_eq_zero fun j _ => by simp [hz j], h1 _ _ (Or.inr hz'), rdiag,
        diagonal_apply_ne _ (hz i), add_zero]
  · push Not at hx
    have hx' : x ∉ r.supp S := fun h => by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hs h)
      exact hx j hj
    rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [hx i],
      h1 _ _ (Or.inl hx'), rdiag, diagonal_apply, h2 x hx']
    simp

end Resid

/-! ### The sizes of the weights -/

section Weights

/-- `log⁺ x ≤ c` for `x ≤ e^c`. -/
private theorem lastTests_posLog_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ≤ Real.exp c) :
    Real.posLog x ≤ c := by
  rw [Real.posLog_apply]
  refine max_le hc ?_
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    exact hc
  · exact (Real.log_le_iff_le_exp h0).2 h

/-- The sizes of the weights `w = 2|d_S| + M^{−(D_2+17)}` and of the factor `log Q`. -/
private theorem lastTests_weights {M D₂ : ℝ} (hM : 1 ≤ M) (hΛ : 1 ≤ Real.log M) (hD : 10 ≤ D₂)
    {N : ℕ} (hN : 1 ≤ N) (hNM : (N : ℝ) ≤ M ^ (D₂ + 6)) {dS : Fin N → ℝ}
    (hd : ∀ i, |dS i| ≤ M ^ (D₂ + 2)) :
    let w : Fin N → ℝ := fun i => 2 * |dS i| + M ^ (-(D₂ + 17))
    ‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ ≤ M ^ (D₂ + 4) ∧
      ‖((rdiag w)⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖ ≤ M ^ (D₂ + 17) ∧
      ‖(rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖ ≤ M ^ (D₂ + 17) ∧
      Real.posLog (‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ +
        ‖(rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖) ≤ (D₂ + 18) * Real.log M ∧
      logQ (M ^ (-(2 * D₂ + 130))) w ≤ (4 * D₂ + 141) * Real.log M ∧
      Real.log N ≤ (D₂ + 6) * Real.log M := by
  intro w
  have hM0 : 0 < M := by linarith
  have hM2 : 2 ≤ M := by
    have h1 := Real.add_one_le_exp (Real.log M)
    rw [Real.exp_log hM0] at h1
    linarith
  have hexp : ∀ a : ℝ, M ^ a = Real.exp (a * Real.log M) := fun a => by
    rw [Real.rpow_def_of_pos hM0, mul_comm]
  have hw0 : ∀ i, M ^ (-(D₂ + 17)) ≤ w i := fun i =>
    le_add_of_nonneg_left (mul_nonneg zero_le_two (abs_nonneg _))
  have hP : 0 < M ^ (-(D₂ + 17)) := Real.rpow_pos_of_pos hM0 _
  have h1 : ‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ ≤ M ^ (D₂ + 4) := by
    unfold rdiag
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_pos_of_pos hM0 _).le).2 fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP.le.trans (hw0 i))]
    have h2 : M ^ (-(D₂ + 17)) ≤ M ^ (D₂ + 2) :=
      Real.rpow_le_rpow_of_exponent_le hM (by linarith)
    have h3 : M ^ (D₂ + 4) = M ^ (D₂ + 2) * (M * M) := by
      rw [show D₂ + 4 = D₂ + 2 + ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hM0,
        Real.rpow_natCast]
      ring
    have h4 : 0 < M ^ (D₂ + 2) := Real.rpow_pos_of_pos hM0 _
    have h5 : 4 ≤ M * M := by nlinarith
    calc w i ≤ 2 * M ^ (D₂ + 2) + M ^ (D₂ + 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hd i) zero_le_two) h2
      _ ≤ M ^ (D₂ + 2) * 4 := by linarith
      _ ≤ _ := by rw [h3]; exact mul_le_mul_of_nonneg_left h5 h4.le
  have h2 : ‖(rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖ ≤ M ^ (D₂ + 17) := by
    unfold rdiag
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_pos_of_pos hM0 _).le).2 fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, Pi.inv_apply,
      abs_of_nonneg (inv_nonneg.2 (hP.le.trans (hw0 i))), ← neg_neg (D₂ + 17), Real.rpow_neg hM0.le]
    exact inv_anti₀ hP (hw0 i)
  have h3 : (rdiag w)⁻¹ = (rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ) := by
    refine Matrix.inv_eq_left_inv ?_
    unfold rdiag
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [Pi.inv_apply, ← Complex.ofReal_mul, inv_mul_cancel₀ (hP.trans_le (hw0 i)).ne',
      Complex.ofReal_one]
  have hlogN : Real.log N ≤ (D₂ + 6) * Real.log M := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.log_le_iff_le_exp hN0, ← hexp]
    exact hNM
  refine ⟨h1, by rw [h3]; exact h2, h2, ?_, ?_, hlogN⟩
  · refine lastTests_posLog_le (by positivity) (mul_nonneg (by linarith) (by linarith)) ?_
    rw [← hexp]
    have h4 : M ^ (D₂ + 18) = M ^ (D₂ + 17) * M := by
      rw [show D₂ + 18 = D₂ + 17 + 1 by ring, Real.rpow_add hM0, Real.rpow_one]
    have h5 : M ^ (D₂ + 4) ≤ M ^ (D₂ + 17) := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
    have h6 : 0 < M ^ (D₂ + 17) := Real.rpow_pos_of_pos hM0 _
    rw [h4]
    nlinarith
  · unfold logQ
    have h4 : Real.posLog (‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ / M ^ (-(2 * D₂ + 130))) ≤
        (3 * D₂ + 134) * Real.log M := by
      refine lastTests_posLog_le (div_nonneg (norm_nonneg _) (Real.rpow_nonneg hM0.le _))
        (mul_nonneg (by linarith) (by linarith)) ?_
      have h5 : M ^ (3 * D₂ + 134) = M ^ (D₂ + 4) * M ^ (2 * D₂ + 130) := by
        rw [← Real.rpow_add hM0]
        congr 1
        ring
      rw [Real.rpow_neg hM0.le, div_inv_eq_mul, ← hexp, h5]
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hM0.le _)
    linarith

end Weights

/-! ### The state at the last time -/

/-- A field that vanishes is not close to a number of imaginary part one. -/
private theorem lastTests_emp {L : ℕ} [NeZero L] {d : RespData L} {m : ℂ} {ρ : ℝ} (hν : d.ν = 0)
    (hm : m.im = 1) (hL : ρ * ellOf d ≤ L) : ¬ EmpErr d m ρ (1 / 4) := by
  intro he
  have h1 := he 0 0 L hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h2 : sqrW (0 : ZMod L) 0 L = Finset.univ := by
    unfold sqrW
    exact Finset.filter_true_of_mem fun a _ => ⟨ZMod.val_lt _, ZMod.val_lt _⟩
  have h3 : (1 : ℝ) ≤ ‖m‖ ^ 2 := by
    have h4 := Complex.abs_im_le_norm m
    rw [hm, abs_one] at h4
    exact one_le_pow₀ h4
  have h5 : (L : ℝ) ^ 2 ≤ ∑ a ∈ sqrW (0 : ZMod L) 0 L, ‖d.ν a - m‖ ^ 2 := by
    rw [h2, hν]
    simp only [Pi.zero_apply, zero_sub, norm_neg, Finset.sum_const, nsmul_eq_mul]
    have h6 : ((Finset.univ : Finset (Site L)).card : ℝ) = (L : ℝ) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
      push_cast
      ring
    rw [h6]
    exact le_mul_of_one_le_right (by positivity) h3
  have h7 := Real.le_sqrt_of_sq_le h5
  linarith

section State

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e M : ℝ}

/-- The incoming trace at `T` as the state of the last leg. -/
private theorem lastTests_dT (ok : h.OK lo pr e M) (ω : h.Ω) :
    h.dT pr M ω = stateData' ((h.R.leg (pr.J M)).H0 ω) 0 (1 / h.K M)
      (((h.R.leg (pr.J M)).st ω (h.R.ret (pr.J M + 1) - h.R.ret (pr.J M))).2, lastTime M) := by
  have h1 := (uniform_datAt_ret h.R ok.coh (pr.J M) ω).1
  rw [ok.scale.1, ok.scale.2] at h1
  rw [← ok.nodes.2.1]
  exact h1

/-- A field with positive imaginary parts at `T` is the positive root of the reference matrix. -/
private theorem lastTests_statePt (ok : h.OK lo pr e M) (hK : 0 < h.K M) {ω : h.Ω}
    (hν : ∀ z, 0 < ((h.dT pr M ω).ν z).im) :
    StatePt (h.Href ω (pr.J M) (h.kT pr M)) 0 (h.dT pr M ω) := by
  have hd := lastTests_dT ok ω
  set p : (Site h.L → ℝ) × ℝ :=
    (((h.R.leg (pr.J M)).st ω (h.R.ret (pr.J M + 1) - h.R.ret (pr.J M))).2, lastTime M) with hp
  set H0 := (h.R.leg (pr.J M)).H0 ω with hH0
  obtain ⟨Ng, hN⟩ := ok.hyps
  have hreal : RealSym (h.Href ω (pr.J M) (h.kT pr M)) :=
    lastTests_realSym_add ((hN (pr.J M)).2.2.2.1 ω).1 (lastTests_realSym_diag _)
  have hdom : p ∈ rootDomain' H0 0 (1 / h.K M) := by
    by_contra hcon
    have h1 : (h.dT pr M ω).ν = 0 := by
      rw [hd]
      change rootField' H0 0 (1 / h.K M) p = 0
      unfold rootField'
      exact dite_eq_right hcon
    have h2 := hν 0
    rw [h1] at h2
    simp at h2
  have hroot : IsPositiveRoot (respHam' H0 p.1) 0 (h.dT pr M ω).β (h.dT pr M ω).ν := by
    obtain ⟨q', hq'⟩ := (show ∃ ν q, _ from hdom).choose_spec
    have hν : (h.dT pr M ω).ν = (show ∃ ν q, _ from hdom).choose := by
      rw [hd]
      change rootField' H0 0 (1 / h.K M) p = _
      unfold rootField'
      exact dite_eq_left hdom
    rw [hν, hd]
    exact hq'.1
  refine ⟨hreal, ?_, ?_, hroot, ?_⟩
  · rw [hd]
    change 0 < 1 / (1 / h.K M)
    positivity
  · rw [hd]
    change 0 < 1 / h.K M * Real.exp (-lastTime M)
    positivity
  · rw [hd]
    rfl

/-- On the run estimates the field at `T` has positive imaginary parts. -/
private theorem lastTests_im_pos (ok : h.OK lo pr e M) (hY : 0 < h.Y) (hK : 0 < h.K M) {ω : h.Ω}
    (hr : h.RunGood lo pr M ω) (hL : lo.ρ₀ * (h.K M * Real.exp (lastTime M / 2)) ≤ h.L) :
    ∀ z, 0 < ((h.dT pr M ω).ν z).im := by
  have hd := lastTests_dT ok ω
  set p : (Site h.L → ℝ) × ℝ :=
    (((h.R.leg (pr.J M)).st ω (h.R.ret (pr.J M + 1) - h.R.ret (pr.J M))).2, lastTime M) with hp
  set H0 := (h.R.leg (pr.J M)).H0 ω with hH0
  have hgood := (hr (pr.J M + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).2.1.2.2.1
  change EmpErr (h.dT pr M ω) h.ms lo.ρ₀ (1 / 4) at hgood
  have hms : h.ms.im = 1 := by
    unfold CenHost.ms
    rw [Complex.div_ofReal_im]
    exact div_self hY.ne'
  have hell : ellOf (h.dT pr M ω) = h.K M * Real.exp (lastTime M / 2) := by
    have e1 : (h.dT pr M ω).h = ((h.K M * Real.exp (lastTime M / 2))⁻¹) ^ 2 := by
      rw [hd]
      change 1 / h.K M * Real.exp (-lastTime M) / (1 / (1 / h.K M)) = _
      rw [mul_inv, mul_pow, ← Real.exp_neg, sq (Real.exp _), ← Real.exp_add]
      rw [show -(lastTime M / 2) + -(lastTime M / 2) = -lastTime M by ring]
      field_simp
    unfold ellOf
    rw [e1, Real.sqrt_sq (by positivity), one_div, inv_inv]
  have hdom : p ∈ rootDomain' H0 0 (1 / h.K M) := by
    by_contra hcon
    refine lastTests_emp ?_ hms (by rw [hell]; exact hL) hgood
    rw [hd]
    change rootField' H0 0 (1 / h.K M) p = 0
    unfold rootField'
    exact dite_eq_right hcon
  obtain ⟨q', hq'⟩ := (show ∃ ν q, _ from hdom).choose_spec
  have hν : (h.dT pr M ω).ν = (show ∃ ν q, _ from hdom).choose := by
    rw [hd]
    change rootField' H0 0 (1 / h.K M) p = _
    unfold rootField'
    exact dite_eq_left hdom
  rw [hν]
  exact hq'.1.2.2

/-- The range of the reference matrix at `T`. -/
private theorem lastTests_href_range (ok : h.OK lo pr e M) (hK : 0 < h.K M) (ω : h.Ω) :
    HopRange (h.Href ω (pr.J M) (h.kT pr M)) (h.K M ^ (2 * lo.D₂)) := by
  have hhop := ok.hop (pr.J M) ω
  have hK0 : 0 ≤ h.K M ^ (2 * lo.D₂) := Real.rpow_nonneg hK.le _
  have hoff : ∀ x z : Site h.L, x ≠ z → h.Href ω (pr.J M) (h.kT pr M) x z =
      (h.R.leg (pr.J M)).H0 ω x z := fun x z hxz => by
    unfold CenHost.Href
    rw [respHam', Matrix.add_apply, diagonal_apply_ne _ hxz, add_zero]
  refine ⟨fun x z hxz => ?_, fun x => ?_⟩
  · have hne : x ≠ z := by
      rintro rfl
      rw [torusDist_self, Nat.cast_zero] at hxz
      linarith
    exact (hoff x z hne).trans (hhop.1 x z hxz)
  · exact (Finset.sum_congr rfl fun z hz => congrArg norm
      (hoff x z (Finset.ne_of_mem_erase hz).symm)).trans_le (hhop.2 x)

/-- The buffer of radius `M²` of a set of sites. -/
def lastTests_buf {L : ℕ} [NeZero L] (M : ℝ) (F₀ : Finset (Site L)) : Finset (Site L) := by
  classical
  exact Finset.univ.filter fun x => ∃ z ∈ F₀, (torusDist x z : ℝ) ≤ M ^ 2

/-- The buffer contains the set. -/
private theorem lastTests_buf_sub {L : ℕ} [NeZero L] (M : ℝ) (F₀ : Finset (Site L)) :
    F₀ ⊆ lastTests_buf M F₀ := fun x hx => by
  classical
  unfold lastTests_buf
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, by
    rw [torusDist_self, Nat.cast_zero]; positivity⟩

/-- The buffer has at most `(2M² + 1)²` sites per site. -/
private theorem lastTests_buf_card {L : ℕ} [NeZero L] (M : ℝ) (F₀ : Finset (Site L)) :
    ((lastTests_buf M F₀).card : ℝ) ≤ F₀.card * (2 * M ^ 2 + 1) ^ 2 := by
  classical
  have h1 : lastTests_buf M F₀ ⊆ F₀.biUnion fun z =>
      Finset.univ.filter fun x : Site L => torusDist x z ≤ ⌊M ^ 2⌋₊ := by
    intro x hx
    unfold lastTests_buf at hx
    obtain ⟨z, hz, hd⟩ := (Finset.mem_filter.1 hx).2
    exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_floor hd⟩⟩
  have h2 := (Finset.card_le_card h1).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => lastTests_ball z ⌊M ^ 2⌋₊)
  have h3 : ((lastTests_buf M F₀).card : ℝ) ≤ F₀.card * (2 * (⌊M ^ 2⌋₊ : ℝ) + 1) ^ 2 := by
    exact_mod_cast h2
  refine h3.trans ?_
  have h4 : (⌊M ^ 2⌋₊ : ℝ) ≤ M ^ 2 := Nat.floor_le (by positivity)
  gcongr

/-- The residuals of two histories with the same past at the start agree. -/
private theorem lastTests_rs_agree (hw : WarmData (h.R.ret 0) h.rs) {ω ω' : h.Ω}
    (h1 : ω.1 = ω'.1) (h2 : ∀ j : Fin h.n, (j : ℕ) < h.R.ret 0 → ω.2.1 j = ω'.2.1 j) :
    h.rs ω = h.rs ω' := by
  have a1 : (h.rs ω).B = (h.rs ω').B := funext fun A => last_agree (hw A).1 h1 h2
  have a2 : (h.rs ω).lr = (h.rs ω').lr := funext fun A => by
    ext x z
    exact last_agree ((measurable_id (α := Matrix (Site h.L) (Site h.L) ℂ)).eval_matrix.comp
      (hw A).2.1) h1 h2
  have a3 : (h.rs ω).dg = (h.rs ω').dg := funext fun A => last_agree (hw A).2.2.1 h1 h2
  have a4 : (h.rs ω).cells = (h.rs ω').cells := funext fun A =>
    ((last_agree_set ((hw A).2.2.2 ((h.rs ω).cells A)) h1 h2).1 rfl).symm
  obtain ⟨b1, b2, b3, b4⟩ : (h.rs ω).B = (h.rs ω').B ∧ (h.rs ω).lr = (h.rs ω').lr ∧
    (h.rs ω).dg = (h.rs ω').dg ∧ (h.rs ω).cells = (h.rs ω').cells := ⟨a1, a2, a3, a4⟩
  generalize h.rs ω = r at *
  generalize h.rs ω' = r' at *
  cases r
  cases r'
  simp only at b1 b2 b3 b4
  rw [b1, b2, b3, b4]

end State

/-! ### The frozen data and the exact equation at one realization -/

section Point

/-- The data at one realization with the joint conditions satisfy the premises of (31.4) [low:H:4]
in the variant (31.8) [low:H:8]. -/
private theorem lastTests_frozen {D₂ H₃ Cx ε₀ c₄ CF R₀ : ℝ} {n₀ : ℕ} {c₃ M K p lZ : ℝ}
    (num : lastTests_Num D₂ H₃ Cx ε₀ c₄ CF R₀ n₀ c₃ M K p lZ) (hD : 10 ≤ D₂) {L : ℕ} [NeZero L]
    {N : ℕ} {e : Fin N → Site L} (he : Function.Injective e) (hN : 1 ≤ N)
    (hNM : (N : ℝ) ≤ M ^ (D₂ + 6)) {H : Matrix (Site L) (Site L) ℂ} {d : RespData L}
    (hd : StatePt H 0 d) (hcap : LogCapLe d lZ) {dS : Fin N → ℝ}
    (hdS : ∀ i, |dS i| ≤ M ^ (D₂ + 2)) {𝒟 : Finset (Finset (Fin N))}
    (hU : ∀ t ∈ 𝒟, ∃ U : Matrix (Fin N) (Fin (lastLen0 M)) ℂ, TwoGauss.IsFrame U t ∧
      Real.exp (-(M * dPow M (-(22 / 100000)) / 2)) ≤ sv (bF d e * U) (lastLen0 M - 1))
    (hE : ExteriorBudget (lastLen0 M) (patchC d e) (fun i => 2 * |dS i| + M ^ (-(D₂ + 17)))
      (M ^ 2 * dPow M (-(6 / 10000)))) {𝒰 : Submodule ℂ (EuclideanSpace ℂ (Fin N))}
    (h𝒰 : 300 * Module.finrank ℂ 𝒰 ≤ lastLen0 M) :
    Frozen ε₀ (cenR c₃ M) (lastLen0 M) (M ^ (-(2 * D₂ + 130))) dS
      (fun i => 2 * |dS i| + M ^ (-(D₂ + 17))) (M ^ 2 * dPow M (-(6 / 10000)))
      (M * dPow M (-(22 / 100000)) / 2) 𝒟 (patchC d e) (bF d e) 𝒰 := by
  have hM1 := num.one
  have hM0 : 0 < M := by linarith
  have hΛ := num.log
  have hM2 : 2 ≤ M := by
    have h1 := Real.add_one_le_exp (Real.log M)
    rw [Real.exp_log hM0] at h1
    linarith
  have hexp : ∀ a : ℝ, M ^ a = Real.exp (a * Real.log M) := fun a => by
    rw [Real.rpow_def_of_pos hM0, mul_comm]
  obtain ⟨w1, -, w2, -, w5, -⟩ := lastTests_weights hM1 hΛ hD hN hNM hdS
  set w : Fin N → ℝ := fun i => 2 * |dS i| + M ^ (-(D₂ + 17)) with hw
  have hlZ : 0 ≤ lZ := le_trans (mul_nonneg (by linarith) (by linarith)) num.sizes
  have hG : ∀ x z, ‖d.G x z‖ ≤ Real.exp lZ := fun x z =>
    (le_max_right _ _).trans ((le_max_right _ _).trans (hcap x x z))
  obtain ⟨hC, hB⟩ := last_patch_norm hd (Real.one_le_exp hlZ) hG he hN
  have hNZ : N * Real.exp lZ ≤ Real.exp (lZ + (D₂ + 6) * Real.log M) := by
    rw [Real.exp_add, ← hexp, mul_comm]
    exact mul_le_mul_of_nonneg_left hNM (Real.exp_pos _).le
  have hDΛ : 0 ≤ D₂ * Real.log M := mul_nonneg (by linarith) (by linarith)
  choose! U hU using hU
  refine ⟨?_, ⟨U, hU⟩, ?_, hE, h𝒰, fun i => ?_⟩
  · refine le_trans (lastTests_posLog_le (by positivity) (add_nonneg hlZ (mul_nonneg (by linarith)
      (by linarith))) ?_) num.cap
    have h1 : Real.exp (lZ + (D₂ + 7) * Real.log M) =
        Real.exp (lZ + (D₂ + 6) * Real.log M) * M := by
      nth_rw 3 [← Real.exp_log hM0]
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (lZ + (D₂ + 7) * Real.log M) ≤ Real.exp (lZ + (D₂ + 18) * Real.log M) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 : 0 < Real.exp (lZ + (D₂ + 6) * Real.log M) := Real.exp_pos _
    have h4 := mul_le_mul_of_nonneg_left hM2 h3.le
    linarith
  · have h1 : Real.posLog (‖bF d e‖ * √(‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ *
        ‖(rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖)) ≤ lZ + (2 * D₂ + 30) * Real.log M := by
      refine lastTests_posLog_le (by positivity) (add_nonneg hlZ (mul_nonneg (by linarith)
        (by linarith))) ?_
      have h2 : √(‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ *
          ‖(rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖) ≤ Real.exp ((D₂ + 17) * Real.log M) := by
        refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
        rw [← hexp, sq]
        refine mul_le_mul (w1.trans ?_) w2 (norm_nonneg _) (Real.rpow_nonneg hM0.le _)
        exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
      refine (mul_le_mul (hB.trans hNZ) h2 (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have hl : 0 ≤ M * dPow M (-(22 / 100000)) / 2 := by
      rw [lastTests_dPow hM0.le]
      positivity
    have h3 := Real.posLog_nonneg (x := ‖bF d e‖ * √(‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ *
        ‖(rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖))
    have h4 : (1 + Real.posLog (‖bF d e‖ * √(‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ *
        ‖(rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖)) + M * dPow M (-(22 / 100000)) / 2) *
        logQ (M ^ (-(2 * D₂ + 130))) w ≤ ε₀ * cenR c₃ M :=
      (mul_le_mul_of_nonneg_left w5 (by linarith)).trans ((mul_le_mul_of_nonneg_right
        (by linarith) (mul_nonneg (by linarith) (by linarith))).trans num.floor)
    calc _ = (lastLen0 M : ℝ) * ((1 + Real.posLog (‖bF d e‖ *
          √(‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ *
          ‖(rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖)) + M * dPow M (-(22 / 100000)) / 2) *
          logQ (M ^ (-(2 * D₂ + 130))) w) := by ring
      _ ≤ lastLen0 M * (ε₀ * cenR c₃ M) := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
      _ = _ := by ring
  · have hR := num.largeR
    have h1 : cenR c₃ M * N ≤ M * M ^ (D₂ + 6) :=
      mul_le_mul hR.2.2 hNM (Nat.cast_nonneg _) hM0.le
    have h2 : 3 * (M ^ (-(2 * D₂ + 130)) * cenR c₃ M * N) ≤ M ^ (-(D₂ + 17)) := by
      have h3 : 0 ≤ M ^ (-(2 * D₂ + 130)) := Real.rpow_nonneg hM0.le _
      calc 3 * (M ^ (-(2 * D₂ + 130)) * cenR c₃ M * N)
          = 3 * (M ^ (-(2 * D₂ + 130)) * (cenR c₃ M * N)) := by ring
        _ ≤ (M * M) * (M ^ (-(2 * D₂ + 130)) * (M * M ^ (D₂ + 6))) := by
            refine mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_left h1 h3)
              (mul_nonneg h3 (mul_nonneg (by linarith) (Nat.cast_nonneg _))) (by positivity)
        _ = M ^ (2 : ℝ) * (M ^ (-(2 * D₂ + 130)) * (M ^ (1 : ℝ) * M ^ (D₂ + 6))) := by
            rw [Real.rpow_one, Real.rpow_two]
            ring
        _ = M ^ (2 + (-(2 * D₂ + 130) + (1 + (D₂ + 6)))) := by
            rw [← Real.rpow_add hM0, ← Real.rpow_add hM0, ← Real.rpow_add hM0]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    have h4 := abs_nonneg (dS i)
    linarith

/-- A diagonal supported on the patch in the coordinates of the patch. -/
private theorem lastTests_diag_patch {L : ℕ} [NeZero L] {N : ℕ} {e : Fin N → Site L}
    (he : Function.Injective e) {u : Site L → ℝ} {q : Fin N → ℝ} (h1 : ∀ i, u (e i) = q i)
    (h2 : ∀ z, (∀ i, e i ≠ z) → u z = 0) :
    (rdiag u : Matrix (Site L) (Site L) ℂ) = inc e * rdiag q * (inc e)ᴴ := by
  ext x z
  have hE : (inc e * rdiag q * (inc e)ᴴ) x z =
      ∑ j, (if e j = x then (q j : ℂ) else 0) * (if e j = z then 1 else 0) := by
    simp only [Matrix.mul_apply, inc, of_apply, conjTranspose_apply, rdiag, diagonal_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp), ite_eq_left rfl]
    split_ifs <;> simp
  rw [hE]
  by_cases hx : ∃ i, e i = x
  · obtain ⟨i, rfl⟩ := hx
    rw [Finset.sum_eq_single i (fun j _ h => by simp [he.ne h]) (by simp)]
    simp only [rdiag, diagonal_apply, h1, ite_true]
    split_ifs <;> simp
  · push Not at hx
    rw [Finset.sum_eq_zero fun j _ => by simp [hx j], rdiag, diagonal_apply, h2 x hx]
    simp

end Point

/-! ### The exchange in a central evolution -/

section Exch

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e₀ M : ℝ} {N : ℕ}

/-- The history in which the increments over the two free grid intervals at the sites `e i` are
replaced by `X` and `Z`. -/
def lastTests_exch (h : CenHost) (lo : LowPar) (pr : CenPar) (M : ℝ) {N : ℕ}
    (e : Fin N → Site h.L) (ω : h.Ω) (p : (Fin N → ℝ) × (Fin N → ℝ)) : h.Ω :=
  last_swap (M ^ (-(2 * lo.D₂ + 130))) (Real.exp (-(20 * cenR pr.c₃ M)))
    (last_dir (h.R.leg 0).g (1 / h.K M) h.k₁ h.k₂ (M ^ (-(2 * lo.D₂ + 130))))
    (last_dir (h.R.leg 0).g (1 / h.K M) h.k₂ h.k₃ (Real.exp (-(20 * cenR pr.c₃ M)))) e ω p

/-- The nodes and the variances of the two free intervals. -/
private theorem lastTests_free (ok : h.OK lo pr e₀ M) : h.R.ret 0 ≤ h.k₁ ∧ h.k₁ ≤ h.k₂ ∧
    h.k₂ ≤ h.k₃ ∧ h.k₃ ≤ h.kT pr M ∧ h.kT pr M ≤ h.n ∧
    remVar (1 / h.K M) (gridTime (h.R.leg 0).g h.k₂) -
      remVar (1 / h.K M) (gridTime (h.R.leg 0).g h.k₃) =
        Real.exp (-(20 * cenR pr.c₃ M)) ^ 2 := by
  obtain ⟨f0, f1, f2, f3, -, f5⟩ := ok.free
  refine ⟨f0, f1.le, f2.le, f3.trans (ok.coh.1.monotone (by omega)), ok.nodes.2.2.le, ?_⟩
  rw [f5, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The exchange keeps the law. -/
private theorem lastTests_exch_law (ok : h.OK lo pr e₀ M) (hM : 0 < M) (hK : 0 < h.K M)
    {e : Fin N → Site h.L} (he : Function.Injective e) :
    MeasurePreserving (fun q : h.Ω × ((Fin N → ℝ) × (Fin N → ℝ)) =>
      lastTests_exch h lo pr M e q.1 q.2)
      (h.μ.prod (twoGaussLaw N (M ^ (-(2 * lo.D₂ + 130))) (cenR pr.c₃ M))) h.μ := by
  obtain ⟨-, f1, f2, f3, f4, f5⟩ := lastTests_free ok
  have hσ : 0 < M ^ (-(2 * lo.D₂ + 130)) := Real.rpow_pos_of_pos hM _
  have hγ : 0 < 1 / h.K M := by positivity
  exact last_swap_law h.P hσ
    (last_dir_sq _ hγ hσ f1 (f2.trans (f3.trans f4)) ok.free.2.2.2.2.1)
    (last_dir_sq _ hγ (Real.exp_pos _) f2 (f3.trans f4) f5)
    (last_dir_orth _ _ _ _) he

/-- A second exchange forgets the first one. -/
private theorem lastTests_exch_exch (ok : h.OK lo pr e₀ M) (hM : 0 < M) (hK : 0 < h.K M)
    {e : Fin N → Site h.L} (he : Function.Injective e) (ω : h.Ω)
    (p q : (Fin N → ℝ) × (Fin N → ℝ)) :
    lastTests_exch h lo pr M e (lastTests_exch h lo pr M e ω p) q =
      lastTests_exch h lo pr M e ω q := by
  obtain ⟨-, f1, f2, f3, f4, f5⟩ := lastTests_free ok
  exact last_swap_swap _ (by positivity) (Real.rpow_pos_of_pos hM _) (Real.exp_pos _) f1 f2
    (f3.trans f4) ok.free.2.2.2.2.1 f5 he ω p q

/-- The seeds and the draws before the start do not change. -/
private theorem lastTests_exch_past (ok : h.OK lo pr e₀ M) (e : Fin N → Site h.L) (ω : h.Ω)
    (p : (Fin N → ℝ) × (Fin N → ℝ)) : (lastTests_exch h lo pr M e ω p).1 = ω.1 ∧
      ∀ j : Fin h.n, (j : ℕ) < h.R.ret 0 → (lastTests_exch h lo pr M e ω p).2.1 j = ω.2.1 j := by
  obtain ⟨f0, f1, -⟩ := lastTests_free ok
  exact ⟨rfl, fun j hj => last_swap_past _ _ _ _ f1 ω p j (hj.trans_le f0)⟩

/-- The residuals do not change. -/
private theorem lastTests_exch_rs (ok : h.OK lo pr e₀ M) (e : Fin N → Site h.L) (ω : h.Ω)
    (p : (Fin N → ℝ) × (Fin N → ℝ)) : h.rs (lastTests_exch h lo pr M e ω p) = h.rs ω :=
  lastTests_rs_agree ok.warmData.1 (lastTests_exch_past ok e ω p).1
    (lastTests_exch_past ok e ω p).2

/-- The native potential at the start of the evolution, as a function of the past. -/
private theorem lastTests_exch_start (ok : h.OK lo pr e₀ M) (e : Fin N → Site h.L) (ω : h.Ω)
    (p : (Fin N → ℝ) × (Fin N → ℝ)) (z : Site h.L) :
    h.v₀ (lastTests_exch h lo pr M e ω p) z = h.v₀ ω z ∧
      gridX (h.R.leg 0).g (h.R.leg 0).γ (h.R.ret 0) (lastTests_exch h lo pr M e ω p) z =
        gridX (h.R.leg 0).g (h.R.leg 0).γ (h.R.ret 0) ω z := by
  obtain ⟨h1, h2⟩ := lastTests_exch_past ok e ω p
  refine ⟨congrFun (last_agree ok.warmData.2.1 h1 h2) z, ?_⟩
  unfold gridX
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [h2 j hj]
  · rfl

/-- The difference of the native potentials at `T` of two exchanges of one history. -/
private theorem lastTests_exch_v (ok : h.OK lo pr e₀ M) (hM : 0 < M) (hK : 0 < h.K M)
    (hY : h.Y ≠ 0) {e : Fin N → Site h.L} (he : Function.Injective e) (ω : h.Ω)
    (p q : (Fin N → ℝ) × (Fin N → ℝ)) :
    (∀ i, h.Y * (h.v (lastTests_exch h lo pr M e ω p) (h.kT pr M) (e i) -
      h.v (lastTests_exch h lo pr M e ω q) (h.kT pr M) (e i)) =
        p.1 i - q.1 i + (p.2 i - q.2 i)) ∧
    ∀ z, (∀ i, e i ≠ z) → h.v (lastTests_exch h lo pr M e ω p) (h.kT pr M) z =
      h.v (lastTests_exch h lo pr M e ω q) (h.kT pr M) z := by
  obtain ⟨-, f1, f2, f3, f4, f5⟩ := lastTests_free ok
  constructor
  · intro i
    have h1 := lastTests_exch_start ok e ω p (e i)
    have h2 := lastTests_exch_start ok e ω q (e i)
    have h3 := last_swap_X (h.R.leg 0).g (γ := 1 / h.K M) (by positivity)
      (Real.rpow_pos_of_pos hM (-(2 * lo.D₂ + 130))) (Real.exp_pos (-(20 * cenR pr.c₃ M))) f1 f2
      (f3.trans f4) f3 ok.free.2.2.2.2.1 f5 he ω p q i
    rw [← h3]
    unfold CenHost.v
    rw [h1.1, h1.2, h2.1, h2.2, ok.scale.2]
    change h.Y * (_ + (gridX _ _ _ (lastTests_exch h lo pr M e ω p) (e i) - _) / h.Y -
      (_ + (gridX _ _ _ (lastTests_exch h lo pr M e ω q) (e i) - _) / h.Y)) =
      gridX _ _ _ (lastTests_exch h lo pr M e ω p) (e i) -
        gridX _ _ _ (lastTests_exch h lo pr M e ω q) (e i)
    field_simp
    ring
  · intro z hz
    have h1 := lastTests_exch_start ok e ω p z
    have h2 := lastTests_exch_start ok e ω q z
    unfold CenHost.v
    rw [h1.1, h1.2, h2.1, h2.2]
    congr 3
    exact (last_swap_X_off _ _ _ _ _ _ ω p hz).trans
      (last_swap_X_off _ _ _ _ _ _ ω q hz).symm

end Exch

/-! ### The failure section of one candidate -/

section Sec

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e₀ M : ℝ}

/-- The sizes of a warm candidate: the low rank part, the diagonal, the change, the buffer with an
extra site and the rank. -/
private theorem lastTests_cand_sizes {Cx ε₀ c₄ R₀ : ℝ} {n₀ : ℕ} (ok : h.OK lo pr e₀ M)
    (hD : 10 ≤ lo.D₂) (hH : 1 ≤ pr.H₃)
    (num : lastTests_Num lo.D₂ pr.H₃ Cx ε₀ c₄ lo.CF R₀ n₀ pr.c₃ M (h.K M) (pVol h.L) (h.logZ pr M))
    (hKM : h.K M ≤ M) {ω : h.Ω} {S : Finset (TileIndex h.N₁ h.N₂)}
    (hω : h.WarmCand pr M ω S) (x : Site h.L) :
    ‖(h.rs ω).D S‖ ≤ M ^ (lo.D₂ + 2) ∧ (∀ z, |(h.rs ω).d S z| ≤ M ^ (lo.D₂ + 2)) ∧
      ‖(h.rs ω).Δ S‖ ≤ M ^ (lo.D₂ + 2) ∧
      ((insert x (lastTests_buf M ((h.rs ω).supp S))).card : ℝ) ≤ M ^ (lo.D₂ + 6) := by
  have hM1 := num.one
  have hM0 : 0 < M := by linarith
  have hK : 0 < h.K M := by linarith [num.mass]
  obtain ⟨-, -, -, hB, hSc, -⟩ := hω
  have hp1 : 1 ≤ pVol h.L := ok.range.1.2.2.2.1
  have hHp : 0 ≤ pr.H₃ * pVol h.L := mul_nonneg (by linarith) (by linarith)
  have hP : 0 < M ^ lo.D₂ := Real.rpow_pos_of_pos hM0 _
  obtain ⟨h1, h2⟩ := lastTests_resid_sizes (ok.resid ω) hM1 hK hKM hD S
  have h3 := lastTests_change_norm (ok.resid ω) hM1 hK hKM hD S
  have h4 : M ^ lo.D₂ * ∑ A ∈ S, (h.rs ω).B A ≤ M ^ (lo.D₂ + 2) := by
    refine le_trans ?_ num.change
    have h5 := mul_le_mul_of_nonneg_left hB hP.le
    have h6 := mul_nonneg hP.le hHp
    linarith
  have h5 : 2 * M ^ lo.D₂ * ∑ A ∈ S, (h.rs ω).B A ≤ M ^ (lo.D₂ + 2) :=
    (mul_le_mul_of_nonneg_left hB (by positivity)).trans num.change
  refine ⟨h1.trans h4, fun z => (h2 z).trans h4, h3.trans h5, ?_⟩
  have hFc : (((h.rs ω).supp S).card : ℝ) ≤
      M ^ lo.D₂ * (pr.H₃ * pVol h.L + pr.H₃ * pVol h.L) := by
    refine (lastTests_resid_card (ok.resid ω) S).trans (mul_le_mul_of_nonneg_left ?_ hP.le)
    exact add_le_add (hSc.trans (div_le_self hHp num.log)) hB
  have h6 : ((insert x (lastTests_buf M ((h.rs ω).supp S))).card : ℝ) ≤
      (lastTests_buf M ((h.rs ω).supp S)).card + 1 := by
    exact_mod_cast Finset.card_insert_le _ _
  refine h6.trans (le_trans ?_ num.sites)
  have h7 := (lastTests_buf_card M ((h.rs ω).supp S)).trans
    (mul_le_mul_of_nonneg_right hFc (by positivity))
  linarith

/-- The bounds (33.17) [low:I:13] for two exchanges of one history that satisfy the joint
conditions: the second pair of increments is in the exceptional set of the data at the first. -/
private theorem lastTests_incl {ε₀ c₄ R₀ : ℝ} {n₀ : ℕ} (ok : h.OK lo pr e₀ M)
    (hD : 10 ≤ lo.D₂) (hY : 0 < h.Y)
    (num : lastTests_Num lo.D₂ pr.H₃ (inner_exact (|lo.aH| + 2)).choose ε₀ c₄ lo.CF R₀ n₀ pr.c₃ M
      (h.K M) (pVol h.L) (h.logZ pr M))
    (htwo : ∀ ω ∈ h.Untr, ∀ ω' ∈ h.Untr, h.Reach ω (pr.J M + 1) → h.Reach ω' (pr.J M + 1) →
      h.rs ω = h.rs ω' → ∀ S ∈ h.last pr M ω, S ∈ h.last pr M ω' → ∀ x : Site h.L,
      (∀ z, z ∉ insert x (h.nb M ω S) → h.v ω (h.kT pr M) z = h.v ω' (h.kT pr M) z) →
      ∃ Dfar : Matrix (Site h.L) (Site h.L) ℂ, RealSym Dfar ∧
        ‖Dfar‖ ≤ 4 * ((h.L : ℝ) ^ 2) ^ lo.aH ∧
        (∀ z z', Dfar z z' ≠ 0 → ∀ y ∈ (h.rs ω).supp S,
          Real.exp (10 * lastTime M) < torusDist z y ∧
            Real.exp (10 * lastTime M) < torusDist z' y) ∧
        h.Href ω (pr.J M) (h.kT pr M) - h.Href ω' (pr.J M) (h.kT pr M) =
          rdiag (fun z => h.Y * (h.v ω (h.kT pr M) z - h.v ω' (h.kT pr M) z)) + Dfar)
    {ω : h.Ω} {S : Finset (TileIndex h.N₁ h.N₂)} {x : Site h.L} {N : ℕ} {e : Fin N → Site h.L}
    (he : Function.Injective e)
    (himg : Finset.univ.image e = insert x (lastTests_buf M ((h.rs ω).supp S)))
    (hNM : (N : ℝ) ≤ M ^ (lo.D₂ + 6)) (hDS : ‖(h.rs ω).D S‖ ≤ M ^ (lo.D₂ + 2))
    (hdS : ∀ z, |(h.rs ω).d S z| ≤ M ^ (lo.D₂ + 2)) {𝒟 : Finset (Finset (Fin N))}
    {a y : (Fin N → ℝ) × (Fin N → ℝ)}
    (hac : a ∈ secCut N (M ^ (-(2 * lo.D₂ + 130))) (cenR pr.c₃ M))
    (hyc : y ∈ secCut N (M ^ (-(2 * lo.D₂ + 130))) (cenR pr.c₃ M))
    (ha : lastTests_Good h lo pr M S x ((h.rs ω).supp S) e 𝒟 (lastTests_exch h lo pr M e ω a))
    (hy : lastTests_Good h lo pr M S x ((h.rs ω).supp S) e 𝒟 (lastTests_exch h lo pr M e ω y)) :
    y ∈ witnessSet (cenR pr.c₃ M) (patchC (h.dT pr M (lastTests_exch h lo pr M e ω a)) e)
      (bF (h.dT pr M (lastTests_exch h lo pr M e ω a)) e) 𝒟
      ((fun i => (h.rs ω).d S (e i)) - a.1 - a.2)
      (LinearMap.range (toEuclideanLin (((h.rs ω).D S).submatrix e e)) ⊔
        Submodule.span ℂ {WithLp.toLp 2 ((inc e)ᴴ *ᵥ Pi.single x 1)}) := by
  have hM1 := num.one
  have hM0 : 0 < M := by linarith
  have hΛ := num.log
  have hK : 0 < h.K M := by linarith [num.mass]
  have hexp : ∀ a : ℝ, M ^ a = Real.exp (a * Real.log M) := fun a => by
    rw [Real.rpow_def_of_pos hM0, mul_comm]
  have hDΛ : 0 ≤ lo.D₂ * Real.log M := mul_nonneg (by linarith) (by linarith)
  have hlZ := num.sizes
  have hra := lastTests_exch_rs ok e ω a
  have hry := lastTests_exch_rs ok e ω y
  obtain ⟨hv1, hv2⟩ := lastTests_exch_v ok hM0 hK hY.ne' he ω y a
  set ωa := lastTests_exch h lo pr M e ω a with hωa
  set ωy := lastTests_exch h lo pr M e ω y with hωy
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := ha
  obtain ⟨y1, y2, y3, y4, y5, -, -, isNorm, t, ht, χ, hW, hlow⟩ := hy
  have hnb : h.nb M ωy S = lastTests_buf M ((h.rs ω).supp S) := by
    unfold CenHost.nb lastTests_buf
    rw [hry]
  obtain ⟨Dfar, d1, d2, d3, d4⟩ := htwo ωy y1 ωa a1 y2 a2 (hry.trans hra.symm) S y3 a3 x
    fun z hz => hv2 z fun i hi => hz (by
      rw [hnb, ← himg]
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  have hsa := lastTests_statePt ok hK a4
  have hsy := lastTests_statePt ok hK y4
  have hda := lastTests_dT ok ωa
  have hdy := lastTests_dT ok ωy
  have hma : (h.dT pr M ωa).m = h.K M := by
    rw [hda]
    exact one_div_one_div _
  have hmy : (h.dT pr M ωy).m = h.K M := by
    rw [hdy]
    exact one_div_one_div _
  have hβa : (h.dT pr M ωa).β = Real.exp (-lastTime M) / h.K M := by
    rw [hda]
    change 1 / h.K M * Real.exp (-lastTime M) = _
    ring
  have hβy : (h.dT pr M ωy).β = Real.exp (-lastTime M) / h.K M := by
    rw [hdy]
    change 1 / h.K M * Real.exp (-lastTime M) = _
    ring
  have hsupp : (h.rs ω).supp S ⊆ Finset.univ.image e := by
    rw [himg]
    exact (lastTests_buf_sub M _).trans (Finset.subset_insert _ _)
  have hΔ := lastTests_change_patch (ok.resid ω) S he hsupp
  obtain ⟨s1, s2⟩ := lastTests_parts_supp (ok.resid ω) S
  have hlZ0 : 0 ≤ h.logZ pr M := le_trans (mul_nonneg (by linarith) (by linarith)) hlZ
  have hcap : ∀ {d : RespData h.L}, LogCapLe d (h.logZ pr M) → LogCapLe d (2 * h.logZ pr M) :=
    fun hd u u' z => (hd u u' z).trans (Real.exp_le_exp.2 (by linarith))
  -- the sizes of the increments
  have hσN : M ^ (-(2 * lo.D₂ + 130)) * (cenR pr.c₃ M * N) ≤ 1 := by
    have hR := num.largeR
    have h1 : cenR pr.c₃ M * N ≤ M * M ^ (lo.D₂ + 6) :=
      mul_le_mul hR.2.2 hNM (Nat.cast_nonneg _) hM0.le
    calc _ ≤ M ^ (-(2 * lo.D₂ + 130)) * (M ^ (1 : ℝ) * M ^ (lo.D₂ + 6)) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hM0.le _)
      _ = M ^ (-(2 * lo.D₂ + 130) + (1 + (lo.D₂ + 6))) := by
          rw [← Real.rpow_add hM0, ← Real.rpow_add hM0]
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
  have hsN : Real.exp (-(20 * cenR pr.c₃ M)) * (cenR pr.c₃ M * N) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith [num.largeR.2.1])
      (Nat.cast_nonneg _))) hσN
    rw [hexp]
    exact Real.exp_le_exp.2 (by linarith [num.dev])
  have hcut : ∀ q ∈ secCut N (M ^ (-(2 * lo.D₂ + 130))) (cenR pr.c₃ M), ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1 :=
    fun q hq => ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (hq.1 i).trans hσN,
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (hq.2 i).trans hsN⟩
  have hnorms : ‖((h.rs ω).D S).submatrix e e‖ + ‖fun i => (h.rs ω).d S (e i)‖ + ‖y.1‖ + ‖y.2‖ +
      ‖a.1‖ + ‖a.2‖ + N ≤ Real.exp (2 * h.logZ pr M) := by
    have h1 : ‖((h.rs ω).D S).submatrix e e‖ ≤ N * M ^ (lo.D₂ + 2) :=
      last_norm_entries (Real.rpow_nonneg hM0.le _) fun i j =>
        (last_entry_le ((h.rs ω).D S) (e i) (e j)).trans hDS
    have h2 : ‖fun i => (h.rs ω).d S (e i)‖ ≤ M ^ (lo.D₂ + 2) :=
      (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hM0.le _)).2 fun i => hdS _
    have h3 : (N : ℝ) * M ^ (lo.D₂ + 2) ≤ M ^ (lo.D₂ + 6) * M ^ (lo.D₂ + 2) :=
      mul_le_mul_of_nonneg_right hNM (Real.rpow_nonneg hM0.le _)
    have h4 : (1 : ℝ) ≤ M ^ (lo.D₂ + 6) := Real.one_le_rpow hM1 (by linarith)
    have h5 : (1 : ℝ) ≤ M ^ (lo.D₂ + 2) := Real.one_le_rpow hM1 (by linarith)
    have h6 : M ^ (lo.D₂ + 6) ≤ M ^ (lo.D₂ + 6) * M ^ (lo.D₂ + 2) :=
      le_mul_of_one_le_right (by linarith) h5
    have h7 : M ^ (lo.D₂ + 2) ≤ M ^ (lo.D₂ + 6) * M ^ (lo.D₂ + 2) :=
      le_mul_of_one_le_left (by linarith) h4
    have h8 : 7 * (M ^ (lo.D₂ + 6) * M ^ (lo.D₂ + 2)) ≤ Real.exp (2 * h.logZ pr M) := by
      have h9 : (7 : ℝ) ≤ Real.exp (6 * Real.log M) := by
        linarith [Real.add_one_le_exp (6 * Real.log M)]
      calc 7 * (M ^ (lo.D₂ + 6) * M ^ (lo.D₂ + 2))
          ≤ Real.exp (6 * Real.log M) * (M ^ (lo.D₂ + 6) * M ^ (lo.D₂ + 2)) :=
            mul_le_mul_of_nonneg_right h9 (by positivity)
        _ = Real.exp (6 * Real.log M + ((lo.D₂ + 6) * Real.log M + (lo.D₂ + 2) * Real.log M)) := by
            rw [hexp, hexp, ← Real.exp_add, ← Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    obtain ⟨c1, c2⟩ := hcut y hyc
    obtain ⟨c3, c4⟩ := hcut a hac
    linarith
  have hp1 : 1 ≤ pVol h.L := ok.range.1.2.2.2.1
  have hfar : ‖Dfar‖ ≤ Real.exp ((|lo.aH| + 2) * pVol h.L) := by
    refine d2.trans ?_
    have hL0 : (0 : ℝ) < (h.L : ℝ) ^ 2 := by
      have : (0 : ℝ) < h.L := by exact_mod_cast NeZero.pos h.L
      positivity
    have h1 : ((h.L : ℝ) ^ 2) ^ lo.aH ≤ Real.exp (|lo.aH| * pVol h.L) := by
      rw [Real.rpow_def_of_pos hL0]
      refine Real.exp_le_exp.2 ?_
      have h2 : Real.log ((h.L : ℝ) ^ 2) = pVol h.L - 1 := by unfold pVol; ring
      rw [h2, mul_comm]
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    have h3 : (4 : ℝ) ≤ Real.exp (2 * pVol h.L) := by
      have h4 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith [Real.exp_one_gt_d9]
      rw [← Real.exp_add] at h4
      exact h4.trans (Real.exp_le_exp.2 (by linarith))
    rw [add_mul, Real.exp_add, mul_comm (Real.exp _)]
    exact mul_le_mul h3 h1 (by positivity) (Real.exp_pos _).le
  have hrd : (rdiag (fun z => h.Y * (h.v ωy (h.kT pr M) z - h.v ωa (h.kT pr M) z)) :
      Matrix (Site h.L) (Site h.L) ℂ) = inc e * rdiag (y.1 - a.1 + y.2 - a.2) * (inc e)ᴴ := by
    refine lastTests_diag_patch he (fun i => ?_) fun z hz => ?_
    · rw [hv1 i]
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    · rw [hv2 z hz, sub_self, mul_zero]
  rw [hry] at hW hlow d3
  refine (inner_exact (|lo.aH| + 2)).choose_spec.2 h.L N e (h.Href ωy (pr.J M) (h.kT pr M))
    (h.Href ωa (pr.J M) (h.kT pr M)) Dfar (h.dT pr M ωy) (h.dT pr M ωa) ((h.rs ω).supp S)
    (((h.rs ω).D S).submatrix e e) (fun i => (h.rs ω).d S (e i)) y.1 y.2 a.1 a.2
    (2 * h.logZ pr M) (cenTau pr.c₃ M) (lastTime M) (h.K M ^ (2 * lo.D₂)) isNorm x χ t he ?_
    hsy hsa (hma.trans hmy.symm) (hβa.trans hβy.symm) (by rw [hβy, hmy])
    (by rw [hmy]; exact num.mass)
    (by rw [hmy]; linarith [num.logK]) (hcap y5) (hcap a5) num.tau.1 num.tau.2 (by linarith)
    num.exact num.vol.1 ?_ num.hop ?_ (fun i hi => ⟨fun i' => ⟨s1 _ _ (Or.inl hi),
      s1 _ _ (Or.inr hi)⟩, s2 _ hi⟩) hnorms (by rw [d4, hrd]) d1 hfar d3 ?_ ?_ 𝒟 ht
  · rw [himg]
    exact Finset.insert_subset_insert _ (lastTests_buf_sub M _)
  · intro M' hM'
    rcases hM' with rfl | hM'
    · exact lastTests_href_range ok hK _
    · rw [Set.mem_singleton_iff.1 hM']
      exact lastTests_href_range ok hK _
  · rw [hΔ]
    exact lastTests_resid_real (ok.resid ω) S
  · rw [hΔ]
    exact hW
  · intro i hi
    rw [hΔ]
    exact hlow (e i) (Finset.mem_image_of_mem e hi)


/-- The probability of the joint conditions in the two free increments, for a warm candidate and
everything else fixed: at most `e^{−c_4k_0R} + e^{−R²/4}`. -/
private theorem lastTests_section {c₄ ε₀ R₀ : ℝ} {n₀ : ℕ} (hε : 0 < ε₀)
    (hsec : ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, n₀ ≤ k → ∀ N : ℕ, k ≤ N →
      ∀ (σ : ℝ) (dS w : Fin N → ℝ) (HH ℓ : ℝ) (𝒟 : Finset (Finset (Fin N)))
        (Sec : Set ((Fin N → ℝ) × (Fin N → ℝ))),
      0 < σ → Real.exp (-(20 * R)) ≤ σ → Real.log N ≤ ε₀ * R → Real.log 𝒟.card ≤ ε₀ * k * R →
      Real.posLog (‖rdiag w‖ + ‖rdiag w⁻¹‖) ≤ ε₀ * R → 0 ≤ HH → (HH + 1) * logQ σ w ≤ ε₀ * k * R →
      0 ≤ ℓ →
      (∀ a ∈ Sec ∩ secCut N σ R, ∃ (m : ℕ) (C : Matrix (Fin N) (Fin N) ℂ)
        (B : Matrix (Fin m) (Fin N) ℂ) (𝒰 : Submodule ℂ (EuclideanSpace ℂ (Fin N))),
        Frozen ε₀ R k σ dS w HH ℓ 𝒟 C B 𝒰 ∧
        Sec ∩ secCut N σ R ⊆ witnessSet R C B 𝒟 (dS - a.1 - a.2) 𝒰) →
      twoGaussLaw N σ R Sec ≤
        ENNReal.ofReal (Real.exp (-(c₄ * k * R)) + 4 * N * Real.exp (-((R * N) ^ 2 / 2))))
    (ok : h.OK lo pr e₀ M) (hD : 10 ≤ lo.D₂) (hH : 1 ≤ pr.H₃) (hY : 0 < h.Y) (hKM : h.K M ≤ M)
    (num : lastTests_Num lo.D₂ pr.H₃ (inner_exact (|lo.aH| + 2)).choose ε₀ c₄ lo.CF R₀ n₀ pr.c₃ M
      (h.K M) (pVol h.L) (h.logZ pr M))
    (htwo : ∀ ω ∈ h.Untr, ∀ ω' ∈ h.Untr, h.Reach ω (pr.J M + 1) → h.Reach ω' (pr.J M + 1) →
      h.rs ω = h.rs ω' → ∀ S ∈ h.last pr M ω, S ∈ h.last pr M ω' → ∀ x : Site h.L,
      (∀ z, z ∉ insert x (h.nb M ω S) → h.v ω (h.kT pr M) z = h.v ω' (h.kT pr M) z) →
      ∃ Dfar : Matrix (Site h.L) (Site h.L) ℂ, RealSym Dfar ∧
        ‖Dfar‖ ≤ 4 * ((h.L : ℝ) ^ 2) ^ lo.aH ∧
        (∀ z z', Dfar z z' ≠ 0 → ∀ y ∈ (h.rs ω).supp S,
          Real.exp (10 * lastTime M) < torusDist z y ∧
            Real.exp (10 * lastTime M) < torusDist z' y) ∧
        h.Href ω (pr.J M) (h.kT pr M) - h.Href ω' (pr.J M) (h.kT pr M) =
          rdiag (fun z => h.Y * (h.v ω (h.kT pr M) z - h.v ω' (h.kT pr M) z)) + Dfar)
    {ω : h.Ω} {S : Finset (TileIndex h.N₁ h.N₂)} (hω : h.WarmCand pr M ω S) {x : Site h.L} {N : ℕ}
    {e : Fin N → Site h.L} (he : Function.Injective e)
    (himg : Finset.univ.image e = insert x (lastTests_buf M ((h.rs ω).supp S)))
    {𝒟 : Finset (Finset (Fin N))} (h𝒟 : ∀ t ∈ 𝒟, t.card ≤ lastLen M) :
    twoGaussLaw N (M ^ (-(2 * lo.D₂ + 130))) (cenR pr.c₃ M)
        {y | lastTests_Good h lo pr M S x ((h.rs ω).supp S) e 𝒟 (lastTests_exch h lo pr M e ω y)} ≤
      ENNReal.ofReal (Real.exp (-(c₄ * lastLen0 M * cenR pr.c₃ M)) +
        Real.exp (-(cenR pr.c₃ M ^ 2 / 4))) := by
  have hM1 := num.one
  have hM0 : 0 < M := by linarith
  have hΛ := num.log
  have hK : 0 < h.K M := by linarith [num.mass]
  have hexp : ∀ a : ℝ, M ^ a = Real.exp (a * Real.log M) := fun a => by
    rw [Real.rpow_def_of_pos hM0, mul_comm]
  have hDΛ : 0 ≤ lo.D₂ * Real.log M := mul_nonneg (by linarith) (by linarith)
  have hR4 := num.largeR.2.1
  obtain ⟨z1, z2, -, z4⟩ := lastTests_cand_sizes ok hD hH num hKM hω x
  rw [← himg, Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin] at z4
  by_cases hkN : lastLen0 M ≤ N
  swap
  · have h0 : {y | lastTests_Good h lo pr M S x ((h.rs ω).supp S) e 𝒟
        (lastTests_exch h lo pr M e ω y)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => hkN ?_
      obtain ⟨-, -, -, -, -, -, hU, -, t, ht, -⟩ := hy
      obtain ⟨U, hU, -⟩ := hU t ht
      exact last_frame_card hU
    rw [h0, measure_empty]
    exact bot_le
  have hN : 1 ≤ N := num.largek.2.trans hkN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set dS : Fin N → ℝ := fun i => (h.rs ω).d S (e i) with hdS
  obtain ⟨-, -, -, w4, w5, w6⟩ := lastTests_weights hM1 hΛ hD hN z4 (dS := dS) fun i => z2 _
  have hcap := num.cap
  have hlZ : 0 ≤ h.logZ pr M := le_trans (mul_nonneg (by linarith) (by linarith)) num.sizes
  have hHH : 0 ≤ M ^ 2 * dPow M (-(6 / 10000)) := by
    rw [lastTests_dPow hM0.le]
    positivity
  have h1 := hsec (cenR pr.c₃ M) num.largeR.1 (lastLen0 M) num.largek.1 N hkN
    (M ^ (-(2 * lo.D₂ + 130))) dS (fun i => 2 * |dS i| + M ^ (-(lo.D₂ + 17)))
    (M ^ 2 * dPow M (-(6 / 10000))) (M * dPow M (-(22 / 100000)) / 2) 𝒟
    {y | lastTests_Good h lo pr M S x ((h.rs ω).supp S) e 𝒟 (lastTests_exch h lo pr M e ω y)}
    (Real.rpow_pos_of_pos hM0 _) (by
      rw [hexp]
      exact Real.exp_le_exp.2 (by linarith [num.dev])) (w6.trans (by linarith)) ?_
    (w4.trans (by linarith)) hHH ((mul_le_mul_of_nonneg_left w5 (by linarith)).trans num.budget)
    (by rw [lastTests_dPow hM0.le]; positivity) ?_
  · refine h1.trans (ENNReal.ofReal_le_ofReal (add_le_add_right ?_ _))
    set R := cenR pr.c₃ M
    have h2 : 4 * (N : ℝ) ≤ Real.exp ((R * N) ^ 2 / 4) := by
      have h3 : 4 * (N : ℝ) ≤ (R * N) ^ 2 / 4 := by
        have h4 : 4 * (N : ℝ) ≤ R * N := mul_le_mul_of_nonneg_right hR4 (by linarith)
        have h5 : 4 ≤ R * N := by linarith
        nlinarith
      linarith [Real.add_one_le_exp ((R * N) ^ 2 / 4)]
    calc 4 * (N : ℝ) * Real.exp (-((R * N) ^ 2 / 2))
        ≤ Real.exp ((R * N) ^ 2 / 4) * Real.exp (-((R * N) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (-((R * N) ^ 2 / 4)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ _ := by
          refine Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ?_ (by norm_num)))
          exact pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hN') 2
  · have h2 := last_count N (lastLen M) 𝒟 h𝒟
    have hrhs : 0 ≤ ε₀ * lastLen0 M * cenR pr.c₃ M :=
      mul_nonneg (mul_nonneg hε.le (Nat.cast_nonneg _)) (by linarith)
    rcases Nat.eq_zero_or_pos 𝒟.card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact hrhs
    refine le_trans ?_ num.count
    refine (Real.log_le_log (by exact_mod_cast h0) h2).trans ?_
    rw [Real.log_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Real.log_le_iff_le_exp (by positivity), ← hexp]
    have h3 : M ^ (lo.D₂ + 7) = M ^ (lo.D₂ + 6) * M := by
      rw [show lo.D₂ + 7 = lo.D₂ + 6 + 1 by ring, Real.rpow_add hM0, Real.rpow_one]
    have h4 : 2 ≤ M := by
      have h5 := Real.add_one_le_exp (Real.log M)
      rw [Real.exp_log hM0] at h5
      linarith
    rw [h3]
    nlinarith
  · intro a ha
    obtain ⟨ha1, ha2⟩ := ha
    have hs := lastTests_statePt ok hK ha1.2.2.2.1
    have hrs := lastTests_exch_rs ok e ω a
    refine ⟨_, patchC (h.dT pr M (lastTests_exch h lo pr M e ω a)) e,
      bF (h.dT pr M (lastTests_exch h lo pr M e ω a)) e,
      LinearMap.range (toEuclideanLin (((h.rs ω).D S).submatrix e e)) ⊔
        Submodule.span ℂ {WithLp.toLp 2 ((inc e)ᴴ *ᵥ Pi.single x 1)}, ?_, fun y hy =>
      lastTests_incl ok hD hY num htwo he himg z4 z1 z2 ha2 hy.2 ha1 hy.1⟩
    have hE := ha1.2.2.2.2.2.1 hkN
    unfold CenHost.w0 at hE
    rw [hrs] at hE
    refine lastTests_frozen num hD he hN z4 hs ha1.2.2.2.2.1 (fun i => z2 _)
      ha1.2.2.2.2.2.2.1 hE ?_
    have h2 : Module.finrank ℂ (LinearMap.range (toEuclideanLin (((h.rs ω).D S).submatrix e e)) ⊔
        Submodule.span ℂ {WithLp.toLp 2 ((inc e)ᴴ *ᵥ Pi.single x 1)} :
          Submodule ℂ (EuclideanSpace ℂ (Fin N))) ≤ ((h.rs ω).D S).rank + 1 := by
      refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add ?_ ?_)
      · have h3 : (((h.rs ω).D S).submatrix e e).rank = Module.finrank ℂ
            (LinearMap.range (toEuclideanLin (((h.rs ω).D S).submatrix e e))) := by
          rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
          exact Matrix.rank_eq_finrank_range_toLin _ _ _
        rw [← h3]
        exact Matrix.rank_submatrix_le _ _ _
      · exact (finrank_span_le_card _).trans (by simp)
    have h3 : (((h.rs ω).D S).rank : ℝ) ≤ M * dPow M (-(3 / 10000)) := hω.2.2.2.2.2.2.1
    have h4 : ((300 * (((h.rs ω).D S).rank + 1) : ℕ) : ℝ) ≤ lastLen0 M := by
      push_cast
      linarith [num.rank]
    have h5 : 300 * (((h.rs ω).D S).rank + 1) ≤ lastLen0 M := by exact_mod_cast h4
    omega

end Sec

/-! ### The sizes of the lists -/

/-- The sizes of the last lists: `n_*`, `h₀ = ⌊H log 𝔪⌋` and `H`. -/
private theorem lastTests_sizes : ∀ᶠ M in atTop, 32 ≤ M ∧ 3 ≤ Real.log M ∧ √M ≤ lastCount M ∧
    (lastCount M : ℝ) ≤ M ∧ 2 ≤ listBlock M ∧ ∀ η, 0 ≤ η → η ≤ M⁻¹ →
      2 * listBlock M ≤ stepM M η ∧ stepM M η ≤ listStep M ∧ (stepM M η : ℝ) ≤ M ∧
      ((20 * lastCount M * stepM M η + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp (lastCount M / 50) := by
  filter_upwards [cen_schedule_eventually (ε := 1) (C₁ := 1) (R := 2) one_pos one_pos one_lt_two,
    eventually_ge_atTop (32 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (3 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (show (0 : ℝ) < 135 / 100000 / 10000 by norm_num)).eventually_ge_atTop 2,
    lastTests_log_rpow 1 (r := 1 / 2) (by norm_num),
    lastTests_log_rpow 300 (r := 1 / 2) (by norm_num)]
    with M hs hM hΛ h4 hD hL1 hL2
  obtain ⟨-, -, -, -, -, -, -, -, hlo, -⟩ := hs
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hsq : √M = M ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow M
  have hsqM : √M * √M = M := Real.mul_self_sqrt hM0.le
  have hs1 : 1 ≤ √M := Real.one_le_sqrt.2 hM1
  rw [← hsq] at hL1 hL2
  have hHb : 2 ≤ listBlock M := by
    unfold listBlock
    rw [lastTests_dPow hM0.le]
    exact Nat.le_floor (by exact_mod_cast hD)
  have hHb' : (2 : ℝ) ≤ listBlock M := by exact_mod_cast hHb
  have hHbu : (listBlock M : ℝ) ≤ √M := by
    unfold listBlock
    refine (Nat.floor_le (by rw [lastTests_dPow hM0.le]; positivity)).trans ?_
    rw [lastTests_dPow hM0.le, hsq]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hnn : √M ≤ lastCount M := by
    have h1 : 2 * √M ≤ M * dPow M (-(155 / 100000)) := by
      rw [lastTests_dPow hM0.le]
      nth_rw 2 [← Real.rpow_one M]
      rw [← Real.rpow_add hM0]
      calc 2 * √M ≤ M ^ (1 / 4 : ℝ) * M ^ (1 / 2 : ℝ) := by rw [hsq]; gcongr
        _ = M ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hM0]; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    linarith
  have hnu : (lastCount M : ℝ) ≤ M := by
    unfold lastCount
    refine (Nat.floor_le (div_nonneg (mul_nonneg hM0.le (by rw [lastTests_dPow hM0.le]; positivity))
      (by linarith))).trans ?_
    refine (div_le_self (mul_nonneg hM0.le (by rw [lastTests_dPow hM0.le]; positivity))
      (by linarith)).trans ?_
    refine mul_le_of_le_one_right hM0.le ?_
    rw [lastTests_dPow hM0.le]
    exact Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
  refine ⟨hM, hΛ, hnn, hnu, hHb, fun η h0 h1 => ?_⟩
  obtain ⟨hm1, hm2⟩ := Regrade.massM_bounds hM1 h0 h1
  have hm0 : 0 < Regrade.massM M η := by linarith
  have hlogm : 2 ≤ Real.log (Regrade.massM M η) := by
    have h2 := Real.log_le_log (by positivity) hm1
    rw [Real.log_div hM0.ne' two_ne_zero] at h2
    linarith [Real.log_two_lt_d9]
  have hlogm' : Real.log (Regrade.massM M η) ≤ Real.log M := Real.log_le_log hm0 hm2
  have hle : stepM M η ≤ listStep M :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left hlogm' (by linarith))
  have hhM : (stepM M η : ℝ) ≤ M := by
    have h2 : (listStep M : ℝ) ≤ listBlock M * Real.log M :=
      Nat.floor_le (mul_nonneg (by linarith) (by linarith))
    have h3 : (stepM M η : ℝ) ≤ listStep M := by exact_mod_cast hle
    calc (stepM M η : ℝ) ≤ listBlock M * Real.log M := h3.trans h2
      _ ≤ √M * √M := mul_le_mul hHbu (by linarith) (by linarith) (by linarith)
      _ = M := hsqM
  refine ⟨?_, hle, hhM, ?_⟩
  · refine Nat.le_floor ?_
    push_cast
    nlinarith
  · have hn0 : (0 : ℝ) ≤ lastCount M := Nat.cast_nonneg _
    have hh0 : (0 : ℝ) ≤ stepM M η := Nat.cast_nonneg _
    have h2 : (20 * lastCount M * stepM M η + 1 : ℝ) ≤ M ^ 3 := by
      have h3 : (lastCount M : ℝ) * stepM M η ≤ M * M := mul_le_mul hnu hhM hh0 hM0.le
      nlinarith [mul_pos hM0 hM0]
    push_cast
    calc (20 * lastCount M * stepM M η + 1 : ℝ) ^ 2 ≤ (M ^ 3) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
      _ = Real.exp (6 * Real.log M) := by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hM0]
          ring
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The constants of the order, with the size `M` chosen after all of them. -/
private theorem lastTests_order {Q : CenPar → ℝ → ℝ → Prop}
    (hQ : ∀ pr : CenPar, 1 < pr.C₁ → 1 < pr.Rs → 0 < pr.c₃ → 1 ≤ pr.H₃ → 0 < pr.cv → ∀ e : ℝ,
      ∀ᶠ M in atTop, Q pr e M) : InOrder Q := by
  refine Eventually.of_forall fun k => Eventually.of_forall fun H₁ => Eventually.of_forall fun τ =>
    Eventually.of_forall fun α => Eventually.of_forall fun H₂ => Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with C₁ hC
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Rs hR
  refine Eventually.of_forall fun c₂ => ?_
  filter_upwards [self_mem_nhdsWithin] with c₃ (hc : 0 < c₃)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₃ hH e _
  filter_upwards [self_mem_nhdsWithin] with cv (hcv : 0 < cv)
  exact Eventually.of_forall fun AF => Eventually.of_forall fun N0 => hQ _ hC hR hc hH hcv e

/-- The excess variance is at most `1/M` at the volumes of §33. -/
private theorem lastTests_excess : ∀ᶠ M in atTop, ∀ o : Obs,
    100 * lastTime M ≤ pVol (hostSide o M) →
    0 ≤ excessVar o M ∧ excessVar o M ≤ M⁻¹ := by
  filter_upwards [excessVar_le_rpow 1 (b := 1) one_pos, lastTests_time 1,
    eventually_gt_atTop (1 : ℝ)]
    with M h1 hT hM o hp
  have hM0 : 0 < M := by linarith
  have h2 := h1 .transmission trivial
  rw [Real.rpow_neg_one] at h2
  cases o with
  | transmission => exact ⟨(Real.exp_pos _).le, h2⟩
  | spectral b E =>
    set L := hostSide (.spectral b E) M with hL
    have hL1 : 1 ≤ L := (hostSide_props (.spectral b E) hM0).1
    have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by
      have : (0 : ℝ) < L := by exact_mod_cast hL1
      positivity
    have he : excessVar (.spectral b E) M = ((L : ℝ) ^ 2) ^ (-(3 / 4) : ℝ) := by
      unfold excessVar hostVol
      push_cast
      rfl
    rw [he]
    refine ⟨Real.rpow_nonneg hL0.le _, ?_⟩
    rw [Real.rpow_def_of_pos hL0, ← Real.exp_log (inv_pos.2 hM0), Real.log_inv]
    refine Real.exp_le_exp.2 ?_
    unfold pVol at hp
    have h3 : √(lastTime M) ≤ lastTime M := by
      rw [Real.sqrt_le_left (by linarith [hT.2.1])]
      nlinarith [hT.2.1]
    linarith [hT.1, hT.2.1]

/-- The side of the torus is at least `M⁴`. -/
private theorem lastTests_side : ∀ᶠ M in atTop, ∀ L : ℕ,
    100 * lastTime M ≤ pVol L → M ^ 4 ≤ (L : ℝ) := by
  filter_upwards [lastTests_time 1, eventually_gt_atTop (1 : ℝ)] with M hT hM L hp
  have hM0 : 0 < M := by linarith
  have h3 : √(lastTime M) ≤ lastTime M := by
    rw [Real.sqrt_le_left (by linarith [hT.2.1])]
    nlinarith [hT.2.1]
  have hL0 : (0 : ℝ) < L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · unfold pVol at hp
      norm_num at hp
      linarith [hT.2.1]
    · exact_mod_cast h
  unfold pVol at hp
  rw [Real.log_pow] at hp
  push_cast at hp
  have h4 : 4 * Real.log M ≤ Real.log L := by linarith [hT.1, hT.2.1]
  rw [← Real.log_le_log_iff (by positivity) hL0, Real.log_pow]
  exact_mod_cast h4

/-! ### The union over candidates, sites and supports -/

section Union

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e₀ M : ℝ}

/-- An enumeration of a set of sites. -/
def lastTests_enum {L : ℕ} (A : Finset (Site L)) (i : Fin A.card) : Site L :=
  (A.equivFin.symm i).val

private theorem lastTests_enum_inj {L : ℕ} (A : Finset (Site L)) :
    Function.Injective (lastTests_enum A) :=
  Subtype.val_injective.comp A.equivFin.symm.injective

private theorem lastTests_enum_image {L : ℕ} (A : Finset (Site L)) :
    Finset.univ.image (lastTests_enum A) = A := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ => hi ▸ (A.equivFin.symm i).property, fun hx => ⟨A.equivFin ⟨x, hx⟩, ?_⟩⟩
  simp [lastTests_enum]

open Classical in
/-- The sets of indices that hold a sixth of a list of the last family in the buffer. -/
def lastTests_fam (L : ℕ) [NeZero L] (M : ℝ) (n₁ : ℕ) (F : Finset (Site L)) {N : ℕ}
    (e : Fin N → Site L) : Finset (Finset (Fin N)) :=
  Finset.univ.filter fun t => ∃ (root : ℤ × ℤ) (D : List (ℤ × ℤ)),
    IsListFrom root (lastCount M) n₁ (listBlock M) D ∧ listSet L D ⊆ F ∧
      t.image e ⊆ listSet L D ∧ (listSet L D).card ≤ 6 * t.card

/-- The members of the family have at most `k_*` elements. -/
private theorem lastTests_fam_card {L : ℕ} [NeZero L] {M : ℝ} {n₁ : ℕ} {F : Finset (Site L)}
    {N : ℕ} {e : Fin N → Site L} (he : Function.Injective e) :
    ∀ t ∈ lastTests_fam L M n₁ F e, t.card ≤ lastLen M := by
  classical
  intro t ht
  obtain ⟨root, D, hD, -, hsub, -⟩ := (Finset.mem_filter.1 ht).2
  rw [← Finset.card_image_of_injective t he]
  refine (Finset.card_le_card hsub).trans (le_trans ?_ hD.length_le)
  exact Finset.card_image_le.trans (List.toFinset_card_le D)

/-- The number of sites of a list, and of its sites with a given property. -/
private theorem lastTests_list_card {L : ℕ} [NeZero L] {root : ℤ × ℤ} {n h H : ℕ}
    {D : List (ℤ × ℤ)} (hD : IsListFrom root n h H D) (hL : 2 * n * (2 * h + 1) < L)
    (q : Site L → Prop) [DecidablePred q] : (listSet L D).card = D.length ∧
      D.countP (fun z => decide (q (toSite L z))) ≤ ((listSet L D).filter q).card := by
  classical
  have hinj := hD.injOn_toSite hL
  constructor
  · unfold listSet
    rw [Finset.card_image_of_injOn (fun x hx y hy => hinj (List.mem_toFinset.1 hx)
      (List.mem_toFinset.1 hy)), List.toFinset_card_of_nodup hD.nodup]
  · rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hD.nodup.filter _), ← Finset.card_image_of_injOn
        (f := toSite L) (fun x hx y hy => hinj (List.mem_filter.1 (List.mem_toFinset.1 hx)).1
          (List.mem_filter.1 (List.mem_toFinset.1 hy)).1)]
    refine Finset.card_le_card fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_toFinset.1 hy)
    exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨y, List.mem_toFinset.2 h1, rfl⟩,
      of_decide_eq_true h2⟩

/-- On the pre-test event a last component whose tests fail satisfies the joint conditions at some
extra site. -/
private theorem lastTests_cover {Cx ε₀ c₄ R₀ : ℝ} {n₀ : ℕ} (ok : h.OK lo pr e₀ M)
    (hD : 10 ≤ lo.D₂) (hH : 1 ≤ pr.H₃) (hρ : 0 < lo.ρ₀ ∧ lo.ρ₀ ≤ 1 / 16) (hY : 0 < h.Y)
    (hKM : h.K M ≤ M)
    (num : lastTests_Num lo.D₂ pr.H₃ Cx ε₀ c₄ lo.CF R₀ n₀ pr.c₃ M (h.K M) (pVol h.L) (h.logZ pr M))
    (hside : 2 * lastCount M * (2 * h.step M + 1) < h.L)
    (hfr : ∀ (L : ℕ) [NeZero L] (H : Matrix (Site L) (Site L) ℂ)
      (E : ℝ) (d : RespData L), StatePt H E d → ∀ (N : ℕ) (e : Fin N → Site L),
      Function.Injective e →
      ∀ (s : Finset (Site L)) (t : Finset (Fin N)) (W : Submodule ℝ (Site L → ℝ)), W ≤ coordSp s →
      t.image e ⊆ s → lastLen M ≤ 1000 * s.card → s.card ≤ 6 * t.card →
      (1 - 1 / 50) * (s.card : ℝ) ≤ Module.finrank ℝ W →
      (∀ v ∈ W, Real.exp (-(M * dPow M (-(22 / 100000)))) * ∑ z, v z ^ 2 ≤
        v ⬝ᵥ (d.G.map Complex.im *ᵥ v)) → 1 ≤ lastLen0 M →
      ∃ U : Matrix (Fin N) (Fin (lastLen0 M)) ℂ, TwoGauss.IsFrame U t ∧
        Real.exp (-(M * dPow M (-(22 / 100000)) / 2)) ≤ sv (bF d e * U) (lastLen0 M - 1))
    {ω : h.Ω} (hω : ω ∈ h.PreT lo pr M) {S : Finset (TileIndex h.N₁ h.N₂)}
    (hS : S ∈ h.last pr M ω)
    (hwit : ∃ (isNorm : Bool) (x : Site h.L) (χ : Site h.L → ℂ),
      JointWitness (gB (h.dT pr M ω) ((h.rs ω).Δ S)) ((h.rs ω).supp S) (h.nb M ω S)
        (Real.exp (h.logZ pr M)) (cenTau pr.c₃ M) (lastTime M) isNorm x χ ∧
      ∃ (root : ℤ × ℤ) (D : List (ℤ × ℤ)),
        IsListFrom root (lastCount M) (h.step M) (listBlock M) D ∧
        listSet h.L D ⊆ h.nb M ω S ∧
        D.length ≤ 6 * D.countP (fun z => decide (2 * Real.exp (-cenR pr.c₃ M) ≤
          ‖jointWitnessVec (gB (h.dT pr M ω) ((h.rs ω).Δ S)) ((h.rs ω).supp S) χ
            (toSite h.L z)‖))) :
    ∃ x : Site h.L, lastTests_Good h lo pr M S x ((h.rs ω).supp S)
      (lastTests_enum (insert x (lastTests_buf M ((h.rs ω).supp S))))
      (lastTests_fam h.L M (h.step M) (lastTests_buf M ((h.rs ω).supp S))
        (lastTests_enum (insert x (lastTests_buf M ((h.rs ω).supp S))))) ω := by
  classical
  obtain ⟨isNorm, x, χ, hW, root, D, hlist, hsub, hcount⟩ := hwit
  have hM1 := num.one
  have hM0 : 0 < M := by linarith
  have hΛ := num.log
  have hK : 0 < h.K M := by linarith [num.mass]
  have hT1 := num.vol.2
  obtain ⟨-, hU, hrun, -, hfor, hcap, hall⟩ := hω
  obtain ⟨hext, -, hlists, -⟩ := hall S hS
  have hwc := (hfor S hS).1
  have hreach := (hrun (pr.J M + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).1
  have hexp : ∀ a : ℝ, M ^ a = Real.exp (a * Real.log M) := fun a => by
    rw [Real.rpow_def_of_pos hM0, mul_comm]
  have hnb : h.nb M ω S = lastTests_buf M ((h.rs ω).supp S) := rfl
  rw [hnb] at hW hsub
  set F := lastTests_buf M ((h.rs ω).supp S) with hF
  set e := lastTests_enum (insert x F) with he
  have hei : Function.Injective e := lastTests_enum_inj _
  have heA : Finset.univ.image e = insert x F := lastTests_enum_image _
  -- the root
  have hL : lo.ρ₀ * (h.K M * Real.exp (lastTime M / 2)) ≤ h.L := by
    have hL0 : (0 : ℝ) < h.L := by exact_mod_cast NeZero.pos h.L
    have h1 : h.K M ≤ Real.exp (lastTime M / 8) := by
      refine le_trans ?_ num.hop
      nth_rw 1 [← Real.rpow_one (h.K M)]
      exact Real.rpow_le_rpow_of_exponent_le num.mass (by linarith)
    have h2 : Real.exp (5 / 8 * lastTime M) ≤ h.L := by
      rw [← Real.le_log_iff_exp_le hL0]
      have h3 := ok.vol.2
      unfold pVol at h3
      rw [Real.log_pow] at h3
      push_cast at h3
      linarith
    calc lo.ρ₀ * (h.K M * Real.exp (lastTime M / 2))
        ≤ 1 * (Real.exp (lastTime M / 8) * Real.exp (lastTime M / 2)) := by
          refine mul_le_mul (by linarith [hρ.2])
            (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (by positivity) zero_le_one
      _ = Real.exp (5 / 8 * lastTime M) := by
          rw [one_mul, ← Real.exp_add]
          congr 1
          ring
      _ ≤ _ := h2
  have him := lastTests_im_pos ok hY hK hrun hL
  have hst := lastTests_statePt ok hK him
  refine ⟨x, hU, hreach, hS, him, hcap, fun hk => ?_, fun t ht => ?_, isNorm, ?_⟩
  · refine hext x _ e hei (fun i => ?_) hk
    have h1 : e i ∈ insert x F := by
      rw [← heA]
      exact Finset.mem_image_of_mem e (Finset.mem_univ i)
    rcases Finset.mem_insert.1 h1 with h2 | h2
    · exact Or.inr h2
    · exact Or.inl h2
  · obtain ⟨root', D', hlist', hsub', ht1, ht2⟩ := (Finset.mem_filter.1 ht).2
    obtain ⟨W, hW1, hW2, hW3⟩ := hlists root' D' hlist' hsub'
    refine hfr h.L (h.Href ω (pr.J M) (h.kT pr M)) 0 (h.dT pr M ω) hst _ e hei
      (listSet h.L D') t W hW1 ht1 ?_ ht2 hW2 hW3 num.largek.2
    rw [(lastTests_list_card hlist' hside fun _ => True).1]
    have h1 := hlist'.length_ge
    unfold lastLen
    omega
  · set v := jointWitnessVec (gB (h.dT pr M ω) ((h.rs ω).Δ S)) ((h.rs ω).supp S) χ with hv
    obtain ⟨c1, c2⟩ := lastTests_list_card hlist hside
      fun z => 2 * Real.exp (-cenR pr.c₃ M) ≤ ‖v z‖
    set t : Finset (Fin (insert x F).card) := Finset.univ.filter fun i =>
      e i ∈ (listSet h.L D).filter fun z => 2 * Real.exp (-cenR pr.c₃ M) ≤ ‖v z‖ with ht
    have hti : t.image e = (listSet h.L D).filter fun z =>
        2 * Real.exp (-cenR pr.c₃ M) ≤ ‖v z‖ := by
      ext z
      constructor
      · intro hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
        exact (Finset.mem_filter.1 hi).2
      · intro hz
        have h1 : z ∈ Finset.univ.image e := by
          rw [heA]
          exact Finset.mem_insert_of_mem (hsub (Finset.mem_filter.1 hz).1)
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
        exact Finset.mem_image_of_mem e (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩)
    refine ⟨t, ?_, χ, ?_, fun z hz => ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, root, D, hlist, hsub, ?_, ?_⟩
      · rw [hti]
        exact Finset.filter_subset _ _
      · rw [c1, ← Finset.card_image_of_injective t hei, hti]
        exact hcount.trans (Nat.mul_le_mul_left 6 c2)
    · rw [heA]
      have hZ2 : (2 : ℝ) ≤ Real.exp (h.logZ pr M) := (le_max_left _ _).trans (hcap x x x)
      have hDΛ : 0 ≤ lo.D₂ * Real.log M := mul_nonneg (by linarith) (by linarith)
      obtain ⟨-, -, z3, z4⟩ := lastTests_cand_sizes ok hD hH num hKM hwc x
      have hle : ∀ a, a ≤ lo.D₂ + 18 → M ^ a ≤ Real.exp (h.logZ pr M) := fun a ha => by
        rw [hexp]
        exact Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right ha (by linarith)).trans num.sizes)
      have h1 := last_witness_insert hst hZ2 (fun x' z => (le_max_right _ _).trans
        ((le_max_right _ _).trans (hcap x' x' z))) (lastTests_resid_real (ok.resid ω) S)
        (z3.trans (hle _ (by linarith))) (fun z w hzw => lastTests_resid_supp (ok.resid ω) S hzw)
        (x := x) (le_trans ?_ (z4.trans (hle _ (by linarith)))) hW
      · rwa [← Real.exp_natCast_mul] at h1
      · exact_mod_cast Finset.card_le_card (Finset.insert_subset_insert x (lastTests_buf_sub M _))
    · rw [hti] at hz
      exact (Finset.mem_filter.1 hz).2

end Union

/-! ### The union bound -/

section Final

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e₀ M : ℝ}

/-- `𝔪 = (M⁻¹ + η_f)⁻¹` lies between `M/2` and `M`, and `K = 𝔪/Y > 0`. -/
private theorem lastTests_mass (ok : h.OK lo pr e M) (hM : 1 ≤ M) (hY : 0 < h.Y)
    (hη : ∀ o : Obs, 100 * lastTime M ≤ pVol (hostSide o M) →
      0 ≤ excessVar o M ∧ excessVar o M ≤ M⁻¹) :
    (0 ≤ excessVar h.o M ∧ excessVar h.o M ≤ M⁻¹) ∧ M / 2 ≤ h.mass M ∧ h.mass M ≤ M ∧
      0 < h.K M := by
  have h1 := hη h.o (by rw [← ok.side]; exact ok.vol.2)
  have h2 := Regrade.massM_bounds hM h1.1 h1.2
  have h3 : h.mass M = Regrade.massM M (excessVar h.o M) := rfl
  rw [← h3] at h2
  exact ⟨h1, h2.1, h2.2, div_pos (by linarith) hY⟩

/-- The union bound: `e^{C_Fp}` candidates and `L²` sites against `e^{−c_4k_0R} + e^{−R²/4}`. -/
private theorem lastTests_total {CF p a b n : ℝ} {L : ℕ} [NeZero L] (hp : p = pVol L)
    (hn : n ≤ Real.exp (CF * p)) (ha : (CF + 62) * p + Real.log 2 ≤ a)
    (hb : (CF + 62) * p + Real.log 2 ≤ b) :
    n * (L : ℝ) ^ 2 * (Real.exp (-a) + Real.exp (-b)) ≤ ((L : ℝ) ^ 2) ^ (-61 : ℝ) := by
  have hL : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    positivity
  have hLe : (L : ℝ) ^ 2 = Real.exp (p - 1) := by
    rw [hp]
    unfold pVol
    rw [add_sub_cancel_left, Real.exp_log hL]
  have h1 : Real.exp (-a) + Real.exp (-b) ≤ Real.exp (-((CF + 62) * p)) := by
    have h2 : Real.exp (-((CF + 62) * p)) =
        Real.exp (-((CF + 62) * p + Real.log 2)) + Real.exp (-((CF + 62) * p + Real.log 2)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log two_pos]
      ring
    rw [h2]
    exact add_le_add (Real.exp_le_exp.2 (neg_le_neg ha)) (Real.exp_le_exp.2 (neg_le_neg hb))
  calc n * (L : ℝ) ^ 2 * (Real.exp (-a) + Real.exp (-b))
      ≤ Real.exp (CF * p) * Real.exp (p - 1) * Real.exp (-((CF + 62) * p)) := by
        rw [hLe]
        gcongr
    _ = Real.exp (-61 * p - 1) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (-61 * (p - 1)) := Real.exp_le_exp.2 (by linarith)
    _ = _ := by
        rw [Real.rpow_def_of_pos hL, hLe, Real.log_exp]
        congr 1
        ring

/-- The union over the candidates, the sites and the supports at one evolution. -/
private theorem lastTests_union {c₄ ε₀ R₀ : ℝ} {n₀ : ℕ} (hε : 0 < ε₀)
    (hsec : ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, n₀ ≤ k → ∀ N : ℕ, k ≤ N →
      ∀ (σ : ℝ) (dS w : Fin N → ℝ) (HH ℓ : ℝ) (𝒟 : Finset (Finset (Fin N)))
        (Sec : Set ((Fin N → ℝ) × (Fin N → ℝ))),
      0 < σ → Real.exp (-(20 * R)) ≤ σ → Real.log N ≤ ε₀ * R → Real.log 𝒟.card ≤ ε₀ * k * R →
      Real.posLog (‖rdiag w‖ + ‖rdiag w⁻¹‖) ≤ ε₀ * R → 0 ≤ HH → (HH + 1) * logQ σ w ≤ ε₀ * k * R →
      0 ≤ ℓ →
      (∀ a ∈ Sec ∩ secCut N σ R, ∃ (m : ℕ) (C : Matrix (Fin N) (Fin N) ℂ)
        (B : Matrix (Fin m) (Fin N) ℂ) (𝒰 : Submodule ℂ (EuclideanSpace ℂ (Fin N))),
        Frozen ε₀ R k σ dS w HH ℓ 𝒟 C B 𝒰 ∧
        Sec ∩ secCut N σ R ⊆ witnessSet R C B 𝒟 (dS - a.1 - a.2) 𝒰) →
      twoGaussLaw N σ R Sec ≤
        ENNReal.ofReal (Real.exp (-(c₄ * k * R)) + 4 * N * Real.exp (-((R * N) ^ 2 / 2))))
    (ok : h.OK lo pr e₀ M) (hD : 10 ≤ lo.D₂) (hH : 1 ≤ pr.H₃) (hY : 0 < h.Y) (hKM : h.K M ≤ M)
    (num : lastTests_Num lo.D₂ pr.H₃ (inner_exact (|lo.aH| + 2)).choose ε₀ c₄ lo.CF R₀ n₀ pr.c₃ M
      (h.K M) (pVol h.L) (h.logZ pr M))
    (htwo : ∀ ω ∈ h.Untr, ∀ ω' ∈ h.Untr, h.Reach ω (pr.J M + 1) → h.Reach ω' (pr.J M + 1) →
      h.rs ω = h.rs ω' → ∀ S ∈ h.last pr M ω, S ∈ h.last pr M ω' → ∀ x : Site h.L,
      (∀ z, z ∉ insert x (h.nb M ω S) → h.v ω (h.kT pr M) z = h.v ω' (h.kT pr M) z) →
      ∃ Dfar : Matrix (Site h.L) (Site h.L) ℂ, RealSym Dfar ∧
        ‖Dfar‖ ≤ 4 * ((h.L : ℝ) ^ 2) ^ lo.aH ∧
        (∀ z z', Dfar z z' ≠ 0 → ∀ y ∈ (h.rs ω).supp S,
          Real.exp (10 * lastTime M) < torusDist z y ∧
            Real.exp (10 * lastTime M) < torusDist z' y) ∧
        h.Href ω (pr.J M) (h.kT pr M) - h.Href ω' (pr.J M) (h.kT pr M) =
          rdiag (fun z => h.Y * (h.v ω (h.kT pr M) z - h.v ω' (h.kT pr M) z)) + Dfar)
    (hcount : ∀ (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] (p : ℝ), 1 + Real.log ((m₁ : ℝ) * m₂) ≤ p →
      0 ≤ p → (({S : Finset (TileIndex m₁ m₂) | S.Nonempty ∧ treeCost S ≤ 83 * p}.ncard : ℕ) : ℝ) ≤
        Real.exp (lo.CF * p))
    (hcov : ∀ ω ∈ h.PreT lo pr M, ∀ S ∈ h.last pr M ω,
      ¬ Tests h.R h.rs (cenTau pr.c₃ M) ω (pr.J M + 1) S →
      ∃ x : Site h.L, lastTests_Good h lo pr M S x ((h.rs ω).supp S)
        (lastTests_enum (insert x (lastTests_buf M ((h.rs ω).supp S))))
        (lastTests_fam h.L M (h.step M) (lastTests_buf M ((h.rs ω).supp S))
          (lastTests_enum (insert x (lastTests_buf M ((h.rs ω).supp S))))) ω) :
    h.μ (h.PreT lo pr M ∩ (h.LastPass pr M)ᶜ) ≤ h.small := by
  classical
  have hM0 : 0 < M := by linarith [num.one]
  have hK : 0 < h.K M := by linarith [num.mass]
  have hP : IsProbabilityMeasure h.μ := by
    unfold CenHost.μ gridMeasure
    infer_instance
  have hP' : ∀ (N : ℕ) (σ R : ℝ), IsProbabilityMeasure (twoGaussLaw N σ R) := fun N σ R => by
    unfold twoGaussLaw
    infer_instance
  set ε : ℝ := Real.exp (-(c₄ * lastLen0 M * cenR pr.c₃ M)) + Real.exp (-(cenR pr.c₃ M ^ 2 / 4))
    with hεd
  set 𝒞 : Finset (Finset (TileIndex h.N₁ h.N₂)) :=
    Finset.univ.filter fun S => S.Nonempty ∧ treeCost S ≤ 83 * pVol h.L with h𝒞
  let V : Finset (TileIndex h.N₁ h.N₂) → Finset (Site h.L) → Set h.Ω := fun S F₀ =>
    {ω | (h.rs ω).supp S = F₀}
  let Q : Finset (TileIndex h.N₁ h.N₂) → Finset (Site h.L) → Set h.Ω := fun S F₀ =>
    {ω | h.WarmCand pr M ω S ∧ (h.rs ω).supp S = F₀}
  let B : Finset (TileIndex h.N₁ h.N₂) → Site h.L → Finset (Site h.L) → Set h.Ω := fun S x F₀ =>
    {ω | lastTests_Good h lo pr M S x F₀ (lastTests_enum (insert x (lastTests_buf M F₀)))
      (lastTests_fam h.L M (h.step M) (lastTests_buf M F₀)
        (lastTests_enum (insert x (lastTests_buf M F₀)))) ω}
  have hVm : ∀ S F₀, MeasurableSet (V S F₀) := fun S F₀ =>
    gridPast_le _ _ (lastTests_supp_meas ok.warmData.1 S F₀)
  have hsub : h.PreT lo pr M ∩ (h.LastPass pr M)ᶜ ⊆
      ⋃ S ∈ 𝒞, ⋃ x ∈ (Finset.univ : Finset (Site h.L)),
        ⋃ F₀ ∈ (Finset.univ : Finset (Finset (Site h.L))), Q S F₀ ∩ (B S x F₀ ∩ V S F₀) := by
    rintro ω ⟨hω, hfail⟩
    have h1 : ¬ ∀ S ∈ h.last pr M ω, Tests h.R h.rs (cenTau pr.c₃ M) ω (pr.J M + 1) S := hfail
    push Not at h1
    obtain ⟨S, hS, hT⟩ := h1
    obtain ⟨x, hx⟩ := hcov ω hω S hS hT
    have hw : h.WarmCand pr M ω S := (hω.2.2.2.2.1 S hS).1
    simp only [Set.mem_iUnion]
    exact ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw.1, hw.2.2.1⟩, x, Finset.mem_univ _,
      (h.rs ω).supp S, Finset.mem_univ _, ⟨hw, rfl⟩, hx, rfl⟩
  have hone : ∀ S x F₀, h.μ (Q S F₀ ∩ (B S x F₀ ∩ V S F₀)) ≤ ENNReal.ofReal ε * h.μ (V S F₀) := by
    intro S x F₀
    have hinj := lastTests_enum_inj (insert x (lastTests_buf M F₀))
    refine last_core (lastTests_exch_law ok hM0 hK hinj)
      (fun ω y y' => lastTests_exch_exch ok hM0 hK hinj ω y y') (lastTests_good_meas ok _ _ _ _ _)
      (hVm S F₀) (fun ω y => ?_) _ fun ω hω => ?_
    · change (h.rs _).supp S = F₀ ↔ (h.rs ω).supp S = F₀
      rw [lastTests_exch_rs ok]
    · obtain ⟨hw, rfl⟩ := hω
      exact lastTests_section hε hsec ok hD hH hY hKM num htwo hw hinj (lastTests_enum_image _)
        (lastTests_fam_card hinj)
  have hV1 : ∀ S, ∑ F₀ : Finset (Site h.L), h.μ (V S F₀) ≤ 1 := by
    intro S
    rw [← measure_biUnion_finset (fun F₀ _ F₁ _ h01 => Set.disjoint_left.2 fun ω h0 h1 =>
      h01 ((show (h.rs ω).supp S = F₀ from h0).symm.trans h1)) fun F₀ _ => hVm S F₀]
    exact prob_le_one
  have hc : ((𝒞.card : ℕ) : ℝ) ≤ Real.exp (lo.CF * pVol h.L) := by
    have hN₁ : (0 : ℝ) < h.N₁ := by exact_mod_cast NeZero.pos h.N₁
    have hN₂ : (0 : ℝ) < h.N₂ := by exact_mod_cast NeZero.pos h.N₂
    have h1 := hcount h.N₁ h.N₂ (pVol h.L) (by
      unfold pVol
      exact add_le_add_right (Real.log_le_log (by positivity) ok.count) 1)
      (by linarith [ok.range.1.2.2.2.1])
    have h2 : ((𝒞 : Finset (Finset (TileIndex h.N₁ h.N₂))) :
        Set (Finset (TileIndex h.N₁ h.N₂))) = {S | S.Nonempty ∧ treeCost S ≤ 83 * pVol h.L} := by
      rw [h𝒞]
      simp
    rwa [← h2, Set.ncard_coe_finset] at h1
  calc h.μ (h.PreT lo pr M ∩ (h.LastPass pr M)ᶜ)
      ≤ ∑ S ∈ 𝒞, ∑ x : Site h.L, ∑ F₀ : Finset (Site h.L), h.μ (Q S F₀ ∩ (B S x F₀ ∩ V S F₀)) :=
        (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun S _ => (measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun x _ => measure_biUnion_finset_le _ _)))
    _ ≤ ∑ S ∈ 𝒞, ∑ x : Site h.L, ENNReal.ofReal ε := by
        refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun x _ => ?_
        refine (Finset.sum_le_sum fun F₀ _ => hone S x F₀).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right' (hV1 S)
    _ = ENNReal.ofReal (𝒞.card * (h.L : ℝ) ^ 2 * ε) := by
        have hcard : Fintype.card (Site h.L) = h.L ^ 2 := by
          rw [Fintype.card_prod, ZMod.card, sq]
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, hcard, smul_smul, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← ENNReal.ofReal_natCast]
        push_cast
        rfl
    _ ≤ h.small := ENNReal.ofReal_le_ofReal (lastTests_total rfl hc num.union.1 num.union.2)

end Final

/-- The numerical rows, the sizes and the frames of the last tests at one choice of the constants
and one size `M`. -/
def lastTests_Rows (lo : LowPar) (ε₀ c₄ R₀ : ℝ) (n₀ : ℕ) (pr : CenPar) (M : ℝ) : Prop :=
  1 ≤ pr.H₃ ∧
    (∀ K p : ℝ, CenRange (lo.Cq + 1) M K p → lastTests_Num lo.D₂ pr.H₃
      (inner_exact (|lo.aH| + 2)).choose ε₀ c₄ lo.CF R₀ n₀ pr.c₃ M K p
      (pr.H₃ * (levelTime pr.C₁ pr.Rs M (cenJ pr.C₁ pr.Rs M) + √(lastTime M) + lastTime M / √K +
        Real.log M))) ∧
    (32 ≤ M ∧ (lastCount M : ℝ) ≤ M ∧ (∀ η, 0 ≤ η → η ≤ M⁻¹ → (stepM M η : ℝ) ≤ M) ∧
      (∀ o : Obs, 100 * lastTime M ≤ pVol (hostSide o M) →
        0 ≤ excessVar o M ∧ excessVar o M ≤ M⁻¹) ∧
      (∀ L : ℕ, 100 * lastTime M ≤ pVol L → M ^ 4 ≤ (L : ℝ)) ∧ 1 / lo.cq ≤ Real.log M) ∧
    ∀ (L : ℕ) [NeZero L] (H : Matrix (Site L) (Site L) ℂ)
      (E : ℝ) (d : RespData L), StatePt H E d → ∀ (N : ℕ) (e : Fin N → Site L),
      Function.Injective e →
      ∀ (s : Finset (Site L)) (t : Finset (Fin N)) (W : Submodule ℝ (Site L → ℝ)), W ≤ coordSp s →
      t.image e ⊆ s → lastLen M ≤ 1000 * s.card → s.card ≤ 6 * t.card →
      (1 - 1 / 50) * (s.card : ℝ) ≤ Module.finrank ℝ W →
      (∀ v ∈ W, Real.exp (-(M * dPow M (-(22 / 100000)))) * ∑ z, v z ^ 2 ≤
        v ⬝ᵥ (d.G.map Complex.im *ᵥ v)) → 1 ≤ lastLen0 M →
      ∃ U : Matrix (Fin N) (Fin (lastLen0 M)) ℂ, TwoGauss.IsFrame U t ∧
        Real.exp (-(M * dPow M (-(22 / 100000)) / 2)) ≤ sv (bF d e * U) (lastLen0 M - 1)

/-- The rows hold in the order of §33, with thresholds that read neither the guard nor the
ceilings. -/
private theorem lastTests_rows {lo : LowPar} (hlo : lo.OK) {ε₀ c₄ : ℝ} (R₀ : ℝ) (n₀ : ℕ)
    (hε : 0 < ε₀) (hc₄ : 0 < c₄) :
    InOrder fun pr _ M => lastTests_Rows lo ε₀ c₄ R₀ n₀ pr M := by
  have hCq : 1 ≤ lo.Cq := hlo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hD₂ : 10 ≤ lo.D₂ := hlo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCF : 0 ≤ lo.CF := hlo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCx := (inner_exact (|lo.aH| + 2)).choose_spec.1
  refine lastTests_order ?_
  intro pr hC₁ hRs hc₃ hH₃ _ _
  filter_upwards [lastTests_num (n₀ := n₀) (R₀ := R₀) hC₁ hRs hc₃ hH₃
    (show 1 ≤ lo.Cq + 1 by linarith) hD₂ hCx hε hc₄ hCF, lastTests_sizes, lastTests_excess,
    lastTests_side, inner_frames, Real.tendsto_log_atTop.eventually_ge_atTop (1 / lo.cq)]
    with M h1 h2 h3 h4 h5 h6
  exact ⟨hH₃, h1, ⟨h2.1, h2.2.2.2.1, fun η a b => (h2.2.2.2.2.2 η a b).2.2.1, h3, h4, h6⟩, h5⟩

/-- All last tests of one evolution pass, up to `V^{−61}`, from the rows, the witness of a failure,
the two histories and the failure section; of the ranges of the low data only those of `c_q`, `D_2`,
`ρ_0` and the count of the supports are used. -/
private theorem lastTests_host {lo : LowPar} {pr : CenPar} {e M : ℝ} {h : CenHost}
    {c₄ ε₀ R₀ : ℝ} {n₀ : ℕ}
    (ok : h.OK lo pr e M) (hcq : 0 < lo.cq) (hD₂ : 10 ≤ lo.D₂) (hρ : 0 < lo.ρ₀ ∧ lo.ρ₀ ≤ 1 / 16)
    (hcount : ∀ (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] (p : ℝ), 1 + Real.log ((m₁ : ℝ) * m₂) ≤ p →
      0 ≤ p → (({S : Finset (TileIndex m₁ m₂) | S.Nonempty ∧ treeCost S ≤ 83 * p}.ncard : ℕ) : ℝ) ≤
        Real.exp (lo.CF * p))
    (hε : 0 < ε₀)
    (hsec : ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, n₀ ≤ k → ∀ N : ℕ, k ≤ N →
      ∀ (σ : ℝ) (dS w : Fin N → ℝ) (HH ℓ : ℝ) (𝒟 : Finset (Finset (Fin N)))
        (Sec : Set ((Fin N → ℝ) × (Fin N → ℝ))),
      0 < σ → Real.exp (-(20 * R)) ≤ σ → Real.log N ≤ ε₀ * R → Real.log 𝒟.card ≤ ε₀ * k * R →
      Real.posLog (‖rdiag w‖ + ‖rdiag w⁻¹‖) ≤ ε₀ * R → 0 ≤ HH → (HH + 1) * logQ σ w ≤ ε₀ * k * R →
      0 ≤ ℓ →
      (∀ a ∈ Sec ∩ secCut N σ R, ∃ (m : ℕ) (C : Matrix (Fin N) (Fin N) ℂ)
        (B : Matrix (Fin m) (Fin N) ℂ) (𝒰 : Submodule ℂ (EuclideanSpace ℂ (Fin N))),
        Frozen ε₀ R k σ dS w HH ℓ 𝒟 C B 𝒰 ∧
        Sec ∩ secCut N σ R ⊆ witnessSet R C B 𝒟 (dS - a.1 - a.2) 𝒰) →
      twoGaussLaw N σ R Sec ≤
        ENNReal.ofReal (Real.exp (-(c₄ * k * R)) + 4 * N * Real.exp (-((R * N) ^ 2 / 2))))
    (H : lastTests_Rows lo ε₀ c₄ R₀ n₀ pr M)
    (hwit : ∀ ω ∈ h.PreT lo pr M, ∀ S ∈ h.last pr M ω,
      ¬ Tests h.R h.rs (cenTau pr.c₃ M) ω (pr.J M + 1) S →
        ∃ (isNorm : Bool) (x : Site h.L) (χ : Site h.L → ℂ),
          JointWitness (gB (h.dT pr M ω) ((h.rs ω).Δ S)) ((h.rs ω).supp S) (h.nb M ω S)
            (Real.exp (h.logZ pr M)) (cenTau pr.c₃ M) (lastTime M) isNorm x χ ∧
          ∃ (root : ℤ × ℤ) (D : List (ℤ × ℤ)),
            IsListFrom root (lastCount M) (h.step M) (listBlock M) D ∧
            listSet h.L D ⊆ h.nb M ω S ∧
            D.length ≤ 6 * D.countP (fun z => decide (2 * Real.exp (-cenR pr.c₃ M) ≤
              ‖jointWitnessVec (gB (h.dT pr M ω) ((h.rs ω).Δ S)) ((h.rs ω).supp S) χ
                (toSite h.L z)‖)))
    (htwo : ∀ ω ∈ h.Untr, ∀ ω' ∈ h.Untr, h.Reach ω (pr.J M + 1) → h.Reach ω' (pr.J M + 1) →
      h.rs ω = h.rs ω' → ∀ S ∈ h.last pr M ω, S ∈ h.last pr M ω' → ∀ x : Site h.L,
      (∀ z, z ∉ insert x (h.nb M ω S) → h.v ω (h.kT pr M) z = h.v ω' (h.kT pr M) z) →
      ∃ Dfar : Matrix (Site h.L) (Site h.L) ℂ, RealSym Dfar ∧ ‖Dfar‖ ≤ 4 * ((h.L : ℝ) ^ 2) ^ lo.aH ∧
        (∀ z z', Dfar z z' ≠ 0 → ∀ y ∈ (h.rs ω).supp S,
          Real.exp (10 * lastTime M) < torusDist z y ∧
            Real.exp (10 * lastTime M) < torusDist z' y) ∧
        h.Href ω (pr.J M) (h.kT pr M) - h.Href ω' (pr.J M) (h.kT pr M) =
          rdiag (fun z => h.Y * (h.v ω (h.kT pr M) z - h.v ω' (h.kT pr M) z)) + Dfar) :
    h.μ (h.PreT lo pr M ∩ (h.LastPass pr M)ᶜ) ≤ h.small := by
  obtain ⟨hH₃, hnum, ⟨hM32, hnM, hstep, hexc, hside, hΛc⟩, hfr⟩ := H
  have hM1 : 1 ≤ M := by linarith
  have hnum' := hnum _ _ ok.range.1
  have hYc : lo.cq * Real.log M ≤ h.Y := ok.range.2.1
  have hY1 : 1 ≤ h.Y := by
    refine le_trans ?_ hYc
    rwa [div_le_iff₀' hcq] at hΛc
  have hY : 0 < h.Y := by linarith
  have hη : 0 ≤ excessVar h.o M ∧ excessVar h.o M ≤ M⁻¹ := hexc h.o (by
    rw [← ok.side]
    exact ok.vol.2)
  obtain ⟨-, hMm, hmM, -⟩ := lastTests_mass ok hM1 hY hexc
  have hKM : h.K M ≤ M := (div_le_self (by linarith) hY1).trans hmM
  have hL : 2 * lastCount M * (2 * h.step M + 1) < h.L := by
    have h1 := hside h.L ok.vol.2
    have h2 : (h.step M : ℝ) ≤ M := hstep _ hη.1 hη.2
    have h3 : ((2 * lastCount M * (2 * h.step M + 1) : ℕ) : ℝ) < h.L := by
      push_cast
      calc 2 * (lastCount M : ℝ) * (2 * h.step M + 1) ≤ 2 * M * (2 * M + 1) := by gcongr
        _ = 4 * (M * M) + 2 * M := by ring
        _ < (32 * 32) * (M * M) := by nlinarith
        _ ≤ (M * M) * (M * M) := by gcongr
        _ = M ^ 4 := by ring
        _ ≤ h.L := h1
    exact_mod_cast h3
  exact lastTests_union (lo := lo) hε hsec ok hD₂ hH₃ hY hKM hnum' htwo hcount
    fun ω hω S hSl hf => lastTests_cover ok hD₂ hH₃ hρ hY hKM hnum' hL hfr hω hSl
      (hwit ω hω S hSl hf)

/-- all last tests pass on the pre-test event, by B4–B8, the product law of the two free
increments given the warm history, and the union over candidates, sites and types. -/
theorem inner_lastTests' (lo : LowPar) (hlo : lo.OK) (hO : ListOfFailLast)
    (hS : FailureSectionStmt) :
    ForHosts' lo fun lo pr _ M h => h.μ (h.PreT lo pr M ∩ (h.LastPass pr M)ᶜ) ≤ h.small := by
  have hcq : 0 < lo.cq := hlo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hD₂ : 10 ≤ lo.D₂ := hlo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ : 0 < lo.ρ₀ ∧ lo.ρ₀ ≤ 1 / 16 := ⟨hlo.2.2.2.2.2.2.1, hlo.2.2.2.2.2.2.2.1⟩
  have hcount := hlo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨c₄, ε₀, R₀, n₀, hc₄, hε, hsec⟩ := hS
  exact (InLow.and (InLow.and (inLow_hosts lo hlo) (InLow.of_order (lastTests_rows hlo R₀ n₀ hε
    hc₄))) (InLow.and (inner_witness' lo hlo hO) (inner_twoHist' lo hlo))).mono
    fun kt sl c cx pr e M H h ok => lastTests_host (lo := lo.out kt sl c cx pr.H₂)
      (H.1.1 h ok).2 hcq hD₂ hρ hcount hε hsec H.1.2 (H.2.1 h ok) (H.2.2 h ok)

end Anderson2D.Inner
