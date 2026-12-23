module

public import Anderson2D.Inner.CompareLegs
public import Anderson2D.Inner.Host
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Inner.FirstContact
public import Anderson2D.Inner.RunEst

/-!
# The comparison on the prefix

One comparison closes the stop and gives the comparison part of the low data at the last time,
§33.7.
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

/-! ### Elementary bounds -/

/-- An eventual property of `M` holds in the order of §33.7. -/
private theorem compare_order {Q : ℝ → Prop} (h : ∀ᶠ M in atTop, Q M) :
    InOrder fun _ _ M => Q M := by
  unfold InOrder
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    fun _ _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => h

/-- `T ≥ 1` for `M ≥ 1`. -/
private theorem compare_one_le_lastTime {M : ℝ} (hM : 1 ≤ M) : 1 ≤ lastTime M := by
  have hM0 : 0 < M := by linarith
  have hD : lastTime M = M ^ (1 - 1 / 10 ^ 8 : ℝ) := by
    unfold lastTime dPow Transmission.transD
    rw [← Real.rpow_mul hM0.le]
    nth_rewrite 1 [← Real.rpow_one M]
    rw [← Real.rpow_add hM0]
    norm_num
  rw [hD]
  exact Real.one_le_rpow hM (by norm_num)

/-- `V^{−75} + V^{−75} ≤ V^{−61}` for `V ≥ 2`. -/
private theorem compare_small_add {V : ℝ} (hV : 2 ≤ V) :
    ENNReal.ofReal (V ^ (-75 : ℝ)) + ENNReal.ofReal (V ^ (-75 : ℝ)) ≤
      ENNReal.ofReal (V ^ (-61 : ℝ)) := by
  have hV0 : 0 < V := by linarith
  have p : ∀ a : ℝ, 0 ≤ V ^ a := fun a => Real.rpow_nonneg hV0.le _
  have h : 2 * V ^ (-75 : ℝ) ≤ V ^ (-61 : ℝ) :=
    calc 2 * V ^ (-75 : ℝ) ≤ V * V ^ (-75 : ℝ) := mul_le_mul_of_nonneg_right hV (p _)
      _ = V ^ (1 + (-75) : ℝ) := by rw [Real.rpow_add hV0, Real.rpow_one]
      _ ≤ V ^ (-61 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [← ENNReal.ofReal_add (p _) (p _)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Four events of small conditional probability on a set of probability at most one give a set of
probability at most `V^{−75}`. -/
private theorem compare_four {Ω : Type*} [MeasurableSpace Ω] {l : ℕ} {μ : Measure Ω}
    {A S B₁ B₂ B₃ B₄ : Set Ω} {D₁ D₂ D₃ D₄ : ℝ} (h₁ : CondFail l μ A B₁ D₁)
    (h₂ : CondFail l μ A B₂ D₂) (h₃ : CondFail l μ A B₃ D₃) (h₄ : CondFail l μ A B₄ D₄)
    (hμ : μ A ≤ 1) (hl : (2 : ℝ) ≤ (l : ℝ)) (hD₁ : 86 ≤ D₁) (hD₂ : 86 ≤ D₂) (hD₃ : 86 ≤ D₃)
    (hD₄ : 86 ≤ D₄) (hS : ∀ ω ∈ S, ω ∈ A ∧ (ω ∈ B₁ ∨ ω ∈ B₂ ∨ ω ∈ B₃ ∨ ω ∈ B₄)) :
    μ S ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-75 : ℝ)) := by
  set V := (l : ℝ) ^ 2 with hV
  have hV4 : 4 ≤ V := by rw [hV]; nlinarith
  have hV0 : 0 < V := by linarith
  have p : ∀ a : ℝ, 0 ≤ V ^ a := fun a => Real.rpow_nonneg hV0.le _
  have hb : ∀ {B : Set Ω} {D : ℝ}, CondFail l μ A B D → 86 ≤ D →
      μ (A ∩ B) ≤ ENNReal.ofReal (V ^ (-86 : ℝ)) := by
    intro B D h hD
    unfold CondFail at h
    rw [← hV] at h
    refine h.trans ((mul_le_of_le_one_right zero_le hμ).trans (ENNReal.ofReal_le_ofReal ?_))
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hsub : S ⊆ (((A ∩ B₁) ∪ (A ∩ B₂)) ∪ (A ∩ B₃)) ∪ (A ∩ B₄) := by
    intro ω hω
    obtain ⟨hA, h | h | h | h⟩ := hS ω hω
    · exact Or.inl (Or.inl (Or.inl ⟨hA, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hA, h⟩))
    · exact Or.inl (Or.inr ⟨hA, h⟩)
    · exact Or.inr ⟨hA, h⟩
  have h4 := (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add (hb h₁ hD₁) (hb h₂ hD₂))) (hb h₃ hD₃)))
    (hb h₄ hD₄)))
  refine h4.trans ?_
  rw [← ENNReal.ofReal_add (p _) (p _), ← ENNReal.ofReal_add (add_nonneg (p _) (p _)) (p _),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (p _) (p _)) (p _)) (p _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h11 : (4 : ℝ) ≤ V ^ (11 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ V)
      (show (1 : ℝ) ≤ 11 by norm_num)
    rw [Real.rpow_one] at this
    linarith
  calc V ^ (-86 : ℝ) + V ^ (-86 : ℝ) + V ^ (-86 : ℝ) + V ^ (-86 : ℝ)
      = 4 * V ^ (-86 : ℝ) := by ring
    _ ≤ V ^ (11 : ℝ) * V ^ (-86 : ℝ) := mul_le_mul_of_nonneg_right h11 (p _)
    _ = V ^ (-75 : ℝ) := by rw [← Real.rpow_add hV0]; norm_num

/-! ### Forms, masses and the conclusions of the transfer -/

/-- The cell form (9.1) of a nonnegative mass is nonnegative. -/
private theorem compare_form_nonneg {l : ℕ} [NeZero l] (G : Spatial.CellGrid l) {c : Site l → ℝ}
    (hc : ∀ a, 0 ≤ c a) (f : Site l → ℝ) : 0 ≤ G.form c f := by
  unfold Spatial.CellGrid.form
  refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- The masses of a state of a leg are nonnegative. -/
private theorem compare_mass_nonneg {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (R : LegRun l n Ωs) {i j : ℕ} (hγ : 0 ≤ (R.leg i).γ)
    (ω : GridSpace (Site l) n Ωs) (a : Site l) : 0 ≤ (R.datAt ω i j).mass a := by
  change 0 ≤ remVar (R.leg i).γ _ / (1 / (R.leg i).γ) * _ ^ 2
  unfold remVar
  positivity

/-- (10.9)–(10.12) hold at larger constants and a larger window `ρ₀`. -/
private theorem compare_transfer_mono {l : ℕ} [NeZero l] {cg : Spatial.CellGrid l}
    {d ds : RespData l} {k : ℕ} {C C' ρ ρ₀ ρ₀' τ T : ℝ} {Dc Dc' : ℕ → ℝ} {Ak ε₁ : ℝ}
    (hC : 0 ≤ C) (hCC : C ≤ C') (hρ : 0 ≤ ρ) (hρ0 : ρ₀ ≤ ρ₀') (hD0 : ∀ j ≤ k, 0 ≤ Dc j)
    (hD : ∀ j ≤ k, Dc j ≤ Dc' j) (hmass : ∀ a, 0 ≤ ds.mass a)
    (h : TransferConcl cg d ds k C ρ ρ₀ τ T Dc Ak ε₁) :
    TransferConcl cg d ds k C' ρ ρ₀' τ T Dc' Ak ε₁ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  have hCρ : 0 ≤ C * ρ := mul_nonneg hC hρ
  have hle : C * ρ ≤ C' * ρ := mul_le_mul_of_nonneg_right hCC hρ
  have hsq : (C * ρ) ^ 2 ≤ (C' * ρ) ^ 2 := pow_le_pow_left₀ hCρ hle 2
  have hgrid : ∀ {s : ℝ} {A : Matrix (Site l) (Site l) ℂ}, GridNormLe cg s A (C * ρ) →
      GridNormLe cg s A (C' * ρ) := by
    intro s A hA I J
    have hd : (0 : ℝ) < (1 + (Host.cellDist cg I J : ℝ)) ^ s :=
      Real.rpow_pos_of_pos (by positivity) _
    exact first_opNormLe_mono (div_nonneg hCρ hd.le) (div_le_div_of_nonneg_right hle hd.le)
      (hA I J)
  refine ⟨fun I => (h1 I).trans hsq, hgrid h2, hgrid h3, first_opNormLe_mono hCρ hle h4,
    fun I => (h5 I).trans hsq, h6, fun x₀ y₀ R hR => ?_, fun f => ?_, fun j hj => ?_, h10, h11,
    h12⟩
  · have hell : 0 ≤ ellOf d := by unfold ellOf; positivity
    exact (h7 x₀ y₀ R ((mul_le_mul_of_nonneg_right hρ0 hell).trans hR)).trans
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg R))
  · exact (h8 f).trans (mul_le_mul_of_nonneg_right hle (compare_form_nonneg cg hmass f))
  · have hj0 := hD0 j hj
    have hj1 := hD j hj
    exact (h9 j hj).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) 4) (by norm_num))

/-! ### The run with zero components outside the index range -/

section Cut

variable {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The accepted changes read only the components of the index range. -/
private theorem compare_cut_ok {R : LegRun L n Ωs} (hR : R.OK) : (runEst_cut R).OK := by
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

end Cut

/-! ### Measurability of a choice among finitely many events -/

/-- An event which for each value of a finite measurable function is a measurable event. -/
private theorem compare_fin_meas {Ω β : Type*} [MeasurableSpace Ω] [Finite β] {f : Ω → β}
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
private theorem compare_finset_meas {Ω β : Type*} [MeasurableSpace Ω] [Finite β]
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
private theorem compare_act_eq {ω ω₀ : h.Ω}
    (hm : (h.gd pr M ω).marked = (h.gd pr M ω₀).marked) (j : ℕ) :
    (h.gd pr M ω).act j = (h.gd pr M ω₀).act j := by
  ext x y
  change (_ ∨ (_ ∧ x ∈ (h.gd pr M ω).marked ∧ y ∈ (h.gd pr M ω).marked)) ↔
    (_ ∨ (_ ∧ x ∈ (h.gd pr M ω₀).marked ∧ y ∈ (h.gd pr M ω₀).marked))
  rw [hm]
  rfl

/-- On a tested component the tests are the acceptance. -/
private theorem compare_fail_iff (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) {j : ℕ}
    (hj : 1 ≤ j) (hjJ : j ≤ pr.J M) {ω : h.Ω} {P : Finset (TileIndex h.N₁ h.N₂)}
    (hP : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P) :
    failR h.R h.rs pr.τ ω j P ↔ ¬ h.R.acc (j - 1) (Fintype.equivFin _ P) ω := by
  obtain ⟨h1, h2, h3⟩ := (hc.2.2 j hj hjJ).2 P ω
  simp only [hP, ite_true] at h1 h2
  rw [h3, h1, h2]
  rfl

/-- The marked set is a function of the history at the start. -/
private theorem compare_marked_meas (hw : WarmData (h.R.ret 0) h.rs) (X) :
    MeasurableSet[gridPast (h.R.ret 0)] {ω | (h.gd pr M ω).marked = X} := by
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  exact staticSel_meas h.Gs (fun j => (Real.log M)⁻¹ ^ 2 * cenU (pr.τ / 200) pr.C₁ pr.Rs M j)
    (fun ω A => (h.rs ω).B A) (fun A => (hw A).1) (pr.J M) X

/-- The weight of a set at most a threshold is an event of the start. -/
private theorem compare_wt_meas (hw : WarmData (h.R.ret 0) h.rs) (P) (U : ℝ) :
    MeasurableSet[gridPast (h.R.ret 0)] {ω | (h.gd pr M ω).wt P ≤ U} := by
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  exact measurableSet_le (Finset.measurable_sum _ fun A _ => (hw A).1) measurable_const

/-- The pair of the marked set and the outstanding set. -/
private theorem compare_pair_meas {m : MeasurableSpace h.Ω} (hm : ∀ X, MeasurableSet[m]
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
private theorem compare_out_meas (hR : h.R.OK) (hw : WarmData (h.R.ret 0) h.rs)
    (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) {i : ℕ} (hi : i ≤ pr.J M) :
    ∀ X, MeasurableSet[gridPast (h.R.ret i)] {ω | h.out pr M ω i = X} := by
  classical
  induction i with
  | zero =>
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
    refine compare_finset_meas fun A => ?_
    have e : {ω | A ∈ h.out pr M ω 0} = {ω | 0 < (h.rs ω).B A} := by
      ext ω
      exact GraphData.graphs_mem_out_zero _ _
    rw [e]
    exact measurableSet_lt measurable_const (hw A).1
  | succ i ih =>
    have h01 : h.R.ret i ≤ h.R.ret (i + 1) := hR.1.monotone (Nat.le_succ i)
    have h00 : h.R.ret 0 ≤ h.R.ret (i + 1) := hR.1.monotone (Nat.zero_le _)
    have hmk := fun X => gridPast_mono h00 _ (compare_marked_meas (pr := pr) (M := M) hw X)
    have hou := fun X => gridPast_mono h01 _ (ih (by omega) X)
    have hwt := fun P U => gridPast_mono h00 _ (compare_wt_meas (pr := pr) (M := M) hw P U)
    have hacc := fun c => (hR.2.2.2.1 i c).2
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret (i + 1))
    refine compare_finset_meas fun A => compare_fin_meas (compare_pair_meas hmk hou) fun ω₀ => ?_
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
      rw [h1, compare_act_eq h1, show (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i =
        h.out pr M ω₀ i from h2] at h3
      exact h3
    refine ⟨{ω | (h.gd pr M ω).wt P ≤ (h.gd pr M ω₀).U (i + 1)}ᶜ ∪
      {ω | h.R.acc i (Fintype.equivFin _ P) ω}ᶜ, (hwt P _).compl.union (hacc _).compl,
      fun ω hω => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hω
    replace h1 : (h.gd pr M ω).marked = (h.gd pr M ω₀).marked := h1
    replace h2 : (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i = h.out pr M ω₀ i := h2
    have hP : compOf ((h.gd pr M ω).act (i + 1)) ((h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i) A =
        P := by rw [compare_act_eq h1, h2]
    have hlight : (h.gd pr M ω).Light (i + 1) P ↔
        (h.gd pr M ω).wt P ≤ (h.gd pr M ω₀).U (i + 1) :=
      ⟨fun hl => hl.2, fun hl => ⟨fun _ => by rw [h1]; exact hmP, hl⟩⟩
    have helig : (h.gd pr M ω).Light (i + 1) P →
        (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P := fun hl =>
      ⟨graphs_mem_comps.2 ⟨A, by rw [Nat.add_sub_cancel, h2]; exact hA, hP⟩, hl⟩
    have hfail := fun hl => compare_fail_iff hc (Nat.succ_pos i) hi (helig hl)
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
private theorem compare_elig_meas (hR : h.R.OK) (hw : WarmData (h.R.ret 0) h.rs)
    (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) {i : ℕ} (hi : i < pr.J M)
    (P : Finset (TileIndex h.N₁ h.N₂)) :
    MeasurableSet[gridPast (h.R.ret i)]
      {ω | (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P} := by
  have h00 : h.R.ret 0 ≤ h.R.ret i := hR.1.monotone (Nat.zero_le _)
  have hmk := fun X => gridPast_mono h00 _ (compare_marked_meas (pr := pr) (M := M) hw X)
  have hou := compare_out_meas hR hw hc hi.le
  have hwt := fun P U => gridPast_mono h00 _ (compare_wt_meas (pr := pr) (M := M) hw P U)
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret i)
  refine compare_fin_meas (compare_pair_meas hmk hou) fun ω₀ => ?_
  by_cases hP : P ∈ comps ((h.gd pr M ω₀).act (i + 1)) (h.out pr M ω₀ i) ∧
      ∀ x ∈ P, x ∉ (h.gd pr M ω₀).marked
  · refine ⟨{ω | (h.gd pr M ω).wt P ≤ (h.gd pr M ω₀).U (i + 1)}, hwt P _, fun ω hω => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hω
    replace h1 : (h.gd pr M ω).marked = (h.gd pr M ω₀).marked := h1
    replace h2 : (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i = h.out pr M ω₀ i := h2
    refine ⟨fun hE => hE.2.2, fun hU => ⟨?_, fun _ => by rw [h1]; exact hP.2, hU⟩⟩
    rw [Nat.add_sub_cancel, h2, compare_act_eq h1]
    exact hP.1
  · refine ⟨∅, MeasurableSet.empty, fun ω hω => ⟨fun hE => absurd ?_ hP, fun h3 =>
      absurd h3 (Set.notMem_empty _)⟩⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hω
    replace h1 : (h.gd pr M ω).marked = (h.gd pr M ω₀).marked := h1
    replace h2 : (h.gd pr M ω).out (failR h.R h.rs pr.τ ω) i = h.out pr M ω₀ i := h2
    obtain ⟨hE1, hE2, -⟩ := hE
    rw [Nat.add_sub_cancel, h2, compare_act_eq h1] at hE1
    exact ⟨hE1, by rw [← h1]; exact hE2 hi⟩

/-- The change of a set of supertiles is a function of the history at the start. -/
private theorem compare_Δ_meas (hw : WarmData (h.R.ret 0) h.rs)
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
private theorem compare_index (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) {i c : ℕ}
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
private theorem compare_comp_meas (hR : h.R.OK) (hw : WarmData (h.R.ret 0) h.rs)
    (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) (i c : ℕ) :
    Measurable[gridPast (h.R.ret i)] fun ω => (runEst_cut h.R).comp i c ω := by
  classical
  change Measurable[gridPast (h.R.ret i)] fun ω => if c < h.R.nc i then h.R.comp i c ω else 0
  by_cases hci : c < h.R.nc i
  swap
  · simp only [hci, ite_false]
    exact measurable_const
  obtain ⟨hi, P, rfl⟩ := compare_index hc hci
  have h00 : h.R.ret 0 ≤ h.R.ret i := hR.1.monotone (Nat.zero_le _)
  have h1 := compare_elig_meas hR hw hc hi P
  have h2 := (compare_Δ_meas hw P).mono (gridPast_mono h00) le_rfl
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
private theorem compare_opNorm (A : Matrix (Site L) (Site L) ℂ) : OpNormLe A ‖A‖ := by
  intro v
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-- The rank of a finite sum is at most the sum of the ranks. -/
private theorem compare_rank_sum {α : Type*} (P : Finset α)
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
private theorem compare_ordComp {D₂ M K U Kp : ℝ} {tile : Site L → TileIndex N₁ N₂}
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
    refine (Nat.cast_le.2 (compare_rank_sum P r.lr)).trans ?_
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
  refine ⟨⟨hentry, hsym, ‖r.Δ P‖, norm_nonneg _, compare_opNorm _, by linarith⟩,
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
private theorem compare_separated (hok : h.OK lo pr e M) (hM : 1 ≤ M) (hΛ : 1 ≤ Real.log M)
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
private theorem compare_dPow_pos {M : ℝ} (hM : 0 < M) (x : ℝ) : 0 < dPow M x :=
  Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hM _) _

/-- `D^x → ∞` for `x > 0`. -/
private theorem compare_dPow_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun M => dPow M x) atTop atTop :=
  (tendsto_rpow_atTop hx).comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000))

/-- The rows of the premises that are eventual in `M`: the levels, the last ratio `T/T_J`, the
size of `K`, the sum of the ranks, and the polynomial sizes. -/
private theorem compare_rows {B C₁ Rs D₂ δ Rm ε : ℝ} (hB : 1 ≤ B) (hC₁ : 1 < C₁) (hRs : 1 < Rs)
    (hD₂ : 10 ≤ D₂) (hδ : 0 < δ) (hRm : 1 ≤ Rm) (hε : 0 < ε) :
    ∀ᶠ M in atTop, 1 ≤ M ∧ 1 ≤ Real.log M ∧ 2 ≤ cenJ C₁ Rs M ∧
      Rm * levelTime C₁ Rs M (cenJ C₁ Rs M) ≤ lastTime M ∧ Real.log M ≤ lastTime M ∧
      ∀ K p : ℝ, CenRange B M K p → 1 ≤ K ∧ K ≤ M ∧ 1 / K ≤ δ ∧
        ∑ j ∈ Finset.Icc 1 (cenJ C₁ Rs M), cenRank ε C₁ Rs M j ≤ δ * K ∧
        M ^ D₂ ≤ K ^ (2 * D₂) ∧ ∀ U, U ≤ K → 2 * (M ^ D₂ * U) ≤ K ^ (2 * D₂) := by
  have hB0 : 0 < B := by linarith
  filter_upwards [eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop B,
    cen_schedule_eventually hε (by linarith : 0 < C₁) hRs,
    (compare_dPow_tendsto (by norm_num : (0 : ℝ) < 126 / 100000)).eventually_ge_atTop (Rm * Rs),
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).bound (one_div_pos.2 hB0),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).eventually_ge_atTop (1 / δ),
    cen_loss_rows hε hC₁ hRs hB0 hδ]
    with M hM2 hΛB hsch hdP hlog hMδ hloss
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hΛ : 1 ≤ Real.log M := hB.trans hΛB
  have hΛ0 : 0 < Real.log M := by linarith
  obtain ⟨hJ, -, -, -, hlast, -⟩ := hsch
  have hT0 : 0 < lastTime M := mul_pos hM0 (compare_dPow_pos hM0 _)
  have hTJ : Rm * levelTime C₁ Rs M (cenJ C₁ Rs M) ≤ lastTime M := by
    rw [div_lt_iff₀ hT0] at hlast
    have hd := compare_dPow_pos hM0 (126 / 100000)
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

/-- The level times grow by the ratio `R_*`. -/
private theorem compare_levelTime_succ (C₁ R M : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    levelTime C₁ R M (i + 1) = R * levelTime C₁ R M i := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  unfold levelTime
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

/-! ### The premises of §18.2 at one central evolution -/

/-- The patch ranks of the schedule are nonnegative. -/
private theorem compare_cenRank_nonneg {M : ℝ} (hM : 0 < M) (ε C₁ Rs : ℝ) (j : ℕ) :
    0 ≤ cenRank ε C₁ Rs M j := by
  have h0 := (compare_dPow_pos hM (5 / 100000)).le
  have h1 := (compare_dPow_pos hM (-(6 / 10000))).le
  have h2 := (compare_dPow_pos hM (-(6 / 100000))).le
  unfold cenRank cenU
  split_ifs <;> positivity

/-- The premises of the uniform estimates of §18.2 [re:uniform] at one central evolution: the ranks
`rk` of the legs, the level times, the sizes and the warm entrance. -/
structure compare_Geom (h : CenHost) (lo : LowPar) (pr : CenPar) (M δ C1 : ℝ)
    (rk : ℕ → ℕ) : Prop where
  /-- The run is coherent. -/
  coh : h.R.OK
  /-- The run has `J + 1` returns. -/
  J : h.R.J = pr.J M + 1
  /-- `γ = 1/K`. -/
  gam : (h.R.leg 0).γ = 1 / h.K M
  /-- `γ > 0`. -/
  gam0 : 0 < (h.R.leg 0).γ
  /-- `γ ≤ 1`. -/
  gam1 : (h.R.leg 0).γ ≤ 1
  /-- `γ ≤ δ`. -/
  gamδ : (h.R.leg 0).γ ≤ δ
  /-- `L ≥ 2`. -/
  L2 : (2 : ℝ) ≤ h.L
  /-- `K ≤ L`. -/
  KL : h.K M ≤ h.L
  /-- `pγ ≤ c_v`. -/
  vol : pVol h.L * (h.R.leg 0).γ ≤ pr.cv
  /-- `p ≥ 1`. -/
  vol1 : 1 ≤ pVol h.L
  /-- `log(1/γ) ≤ t_w`. -/
  start : Real.log (1 / (h.R.leg 0).γ) ≤ tN h.R 0
  /-- `C(1 + t_w) ≤ T_1`. -/
  first : C1 * (1 + tN h.R 0) ≤ tN h.R 1
  /-- The level times at least double. -/
  step : ∀ i, 1 ≤ i → i < h.R.J → 2 * tN h.R i ≤ tN h.R (i + 1)
  /-- The last time is at most `p/100`. -/
  last : tN h.R h.R.J ≤ pVol h.L / 100
  /-- The return `J + 1` is at the last time. -/
  lastT : tN h.R (pr.J M + 1) = lastTime M
  /-- `T_1 ≥ 1`. -/
  one : 1 ≤ tN h.R 1
  /-- The sum of the ranks is at most `δK`. -/
  rk_sum : (∑ i ∈ Finset.range (pr.J M), (rk i : ℝ)) * (h.R.leg 0).γ ≤ δ
  /-- The legs from `J` on have rank zero. -/
  rk_zero : ∀ i, pr.J M ≤ i → rk i = 0
  /-- Each rank is at most `δK`. -/
  rk_one : ∀ i, ((rk i : ℝ) + 1) * (h.R.leg 0).γ ≤ 2 * δ
  /-- The hopping range of the legs. -/
  hop : ∀ i ω, HopRange ((h.R.leg i).H0 ω) ((1 / (h.R.leg 0).γ) ^ (2 * lo.D₂))
  /-- The components are patches of rank at most `rk`. -/
  ord : ∀ i c ω, c < h.R.nc i →
    OrdComp (h.R.comp i c ω) (h.R.supp i c ω) (rk i) ((1 / (h.R.leg 0).γ) ^ (2 * lo.D₂))
  /-- The components of a level are separated. -/
  sep : ∀ i c c' ω, c < h.R.nc i → c' < h.R.nc i → c ≠ c' →
    Separated (h.R.supp i c ω) (h.R.supp i c' ω) (tN h.R (i + 1))
  /-- The acceptance is the inverse tests. -/
  acc : ∀ i c ω, c < h.R.nc i → (h.R.acc i c ω ↔ ∀ x, InverseTests
    (h.R.datAt ω i (h.R.ret (i + 1))) (h.R.comp i c ω) (h.R.supp i c ω) x
    (Real.exp (5 * pr.τ * tN h.R (i + 1))) (Real.exp (-(2 * pr.τ * tN h.R (i + 1)))))
  /-- The cell grids of the returns are comparable. -/
  cells : ∀ i, (h.cg i).Comparable lo.κm lo.κp
    (Spatial.ellAt (1 / (h.R.leg 0).γ) (tN h.R i))
  /-- The grids are cyclic. -/
  cyc : ∀ j, (∀ t : ZMod h.L, ((h.cg j).cx (t + 1)).val = ((h.cg j).cx t).val ∨
      ((h.cg j).cx (t + 1)).val = (((h.cg j).cx t).val + 1) % (h.cg j).k₁) ∧
    ∀ t : ZMod h.L, ((h.cg j).cy (t + 1)).val = ((h.cg j).cy t).val ∨
      ((h.cg j).cy (t + 1)).val = (((h.cg j).cy t).val + 1) % (h.cg j).k₂
  /-- The components within the index range are measurable for the past of their leg. -/
  comp_meas : ∀ i c, Measurable[gridPast (h.R.ret i)] fun ω => (runEst_cut h.R).comp i c ω
  /-- The warm event is in the past of the start. -/
  warm : MeasurableSet[gridPast (h.R.ret 0)] h.warm
  /-- The warm entrance. -/
  entr : ∀ ω ∈ h.warm, EntranceLow (h.R.datAt ω 0 (h.R.ret 0)) (tN h.R 0) (1 / 4 * lo.qg) lo.Cent
      (Real.exp lo.Cent) lo.Cm 1 h.ms lo.ρ₀ (1 / 4 * pr.cv) (lo.b / (1 / 4)) (1 / 4 * lo.B) lo.κm
      lo.κp h.G0 {0, 60} (fun _ => 1 / 4 * lo.Cent) ∧
    ∀ x, ‖(h.R.datAt ω 0 (h.R.ret 0)).ν x - h.ms‖ ≤ pr.cv

/-- The premises of §18.2 [re:uniform] hold at a central evolution with the rows of the size `M`. -/
private theorem compare_geom {h : CenHost} {lo : LowPar} {pr : CenPar} {e M δ C1 : ℝ}
    (hok : h.OK lo pr e M) (hC₁ : 1 < pr.C₁) (hRs : 2 ≤ pr.Rs) (hC1 : 0 < C1)
    (hC1C : 62 * C1 ≤ pr.C₁) (hδ : δ ≤ 1 / 2) (hM : 1 ≤ M)
    (hΛ : 1 ≤ Real.log M) (hJ : 2 ≤ pr.J M)
    (hlast : 2 * levelTime pr.C₁ pr.Rs M (pr.J M) ≤ lastTime M) (hΛT : Real.log M ≤ lastTime M)
    (hrow : ∀ K p : ℝ, CenRange (lo.Cq + 1) M K p → 1 ≤ K ∧ K ≤ M ∧ 1 / K ≤ δ ∧
        ∑ j ∈ Finset.Icc 1 (pr.J M), cenRank (pr.τ / 200) pr.C₁ pr.Rs M j ≤ δ * K ∧
        M ^ lo.D₂ ≤ K ^ (2 * lo.D₂) ∧ ∀ U, U ≤ K → 2 * (M ^ lo.D₂ * U) ≤ K ^ (2 * lo.D₂)) :
    ∃ rk : ℕ → ℕ, compare_Geom h lo pr M δ C1 rk := by
  classical
  have hM0 : 0 < M := by linarith
  obtain ⟨hK1, hKM, hKa, hsum, hKD, hKU⟩ := hrow _ _ hok.range.1
  set K := h.K M with hKdef
  have hK0 : 0 < K := by linarith
  have hγ : (h.R.leg 0).γ = 1 / K := hok.scale.2
  have hγK : 1 / (h.R.leg 0).γ = K := by rw [hγ, one_div_one_div]
  have hγ0 : 0 < (h.R.leg 0).γ := by rw [hγ]; positivity
  have hR := hok.coh
  have hcomp := hok.comp
  have hRJ : h.R.J = pr.J M + 1 := hcomp.1
  have hd1 : 1 ≤ dPow M (5 / 100000) :=
    Real.one_le_rpow (Real.one_le_rpow hM (by norm_num)) (by norm_num)
  have hU0 : ∀ j, 0 ≤ cenU (pr.τ / 200) pr.C₁ pr.Rs M j := by
    intro j
    unfold cenU
    have h1 := (compare_dPow_pos hM0 (-(6 / 10000))).le
    have h2 := (compare_dPow_pos hM0 (-(6 / 100000))).le
    split_ifs <;> positivity
  have hr0 : ∀ j, 0 ≤ cenRank (pr.τ / 200) pr.C₁ pr.Rs M j :=
    compare_cenRank_nonneg hM0 _ _ _
  have hrj : ∀ j, 1 ≤ j → j ≤ pr.J M →
      cenRank (pr.τ / 200) pr.C₁ pr.Rs M j ≤ δ * K := fun j h1 h2 =>
    (Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_Icc.2 ⟨h1, h2⟩)).trans hsum
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hKa
  have hUK : ∀ j, 1 ≤ j → j ≤ pr.J M → cenU (pr.τ / 200) pr.C₁ pr.Rs M j ≤ K := fun j h1 h2 =>
    (le_mul_of_one_le_left (hU0 j) hd1).trans ((hrj j h1 h2).trans
      (mul_le_of_le_one_left hK0.le (by linarith)))
  obtain ⟨rk, hrk⟩ : ∃ rk : ℕ → ℕ, rk = fun i =>
      if i < pr.J M then ⌊cenRank (pr.τ / 200) pr.C₁ pr.Rs M (i + 1)⌋₊ else 0 := ⟨_, rfl⟩
  have hrkle : ∀ i, i < pr.J M → (rk i : ℝ) ≤ cenRank (pr.τ / 200) pr.C₁ pr.Rs M (i + 1) := by
    intro i hi
    simp only [hrk, hi, ite_true]
    exact Nat.floor_le (hr0 _)
  have hrkJ : ∀ i, pr.J M ≤ i → rk i = 0 := fun i hi => by simp [hrk, not_lt.2 hi]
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
    obtain ⟨hi, P, rfl⟩ := compare_index hcomp hc
    exact ⟨hi, P, rfl, fun ω => (hcomp.2.2 (i + 1) (Nat.succ_pos i) hi).2 P ω⟩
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
  have hK2 : 2 ≤ K := by
    have h1 : 1 / K ≤ 1 / 2 := hKa.trans hδ
    have := (one_div_le_one_div hK0 (by norm_num : (0 : ℝ) < 2)).1 h1
    exact this
  have hstart : Real.log (1 / (h.R.leg 0).γ) ≤ tN h.R 0 := by
    rw [hγK]
    exact (Real.log_le_log hK0 hKM).trans hok.start.1
  refine ⟨rk, ?_⟩
  refine
    { coh := hR
      J := hRJ
      gam := hγ
      gam0 := hγ0
      gam1 := by rw [hγ, div_le_one hK0]; linarith
      gamδ := by rw [hγ]; exact hKa
      L2 := hK2.trans hKL
      KL := hKL
      vol := by
        rw [hγ, mul_one_div, div_le_iff₀ hK0]
        exact hok.vol.1
      vol1 := by
        unfold pVol
        have := Real.log_nonneg (one_le_pow₀ hL1 : (1 : ℝ) ≤ (h.L : ℝ) ^ 2)
        linarith
      start := hstart
      first := by
        rw [hT1]
        have h1 := hok.start.2
        have h2 : C1 * (1 + tN h.R 0) ≤ C1 * (62 * Real.log M) :=
          mul_le_mul_of_nonneg_left (by linarith) hC1.le
        have h3 := mul_le_mul_of_nonneg_right hC1C (by linarith : 0 ≤ Real.log M)
        linarith
      step := fun i hi hiJ => by
        rw [hRJ] at hiJ
        rcases (Nat.lt_succ_iff.1 hiJ).eq_or_lt with rfl | hi2
        · rw [htN _ hi le_rfl, hok.nodes.2.1]
          exact hlast
        · rw [htN _ hi hi2.le, htN _ (by omega) hi2, compare_levelTime_succ _ _ _ hi]
          exact mul_le_mul_of_nonneg_right hRs (hlev0 i)
      last := by
        rw [hRJ, hok.nodes.2.1]
        linarith [hok.vol.2]
      lastT := hok.nodes.2.1
      one := by
        rw [hT1]
        have := mul_le_mul hC₁.le hΛ zero_le_one (by linarith : (0 : ℝ) ≤ pr.C₁)
        linarith
      rk_sum := by
        rw [hγ, mul_one_div, div_le_iff₀ hK0]
        refine (Finset.sum_le_sum fun i hi => hrkle i (Finset.mem_range.1 hi)).trans
          (le_trans (le_of_eq ?_) hsum)
        rw [Finset.range_eq_Ico, Finset.sum_Ico_add'
          (fun j => cenRank (pr.τ / 200) pr.C₁ pr.Rs M j) 0 (pr.J M) 1]
        rfl
      rk_zero := hrkJ
      rk_one := fun i => by
        rw [hγ, mul_one_div, add_div]
        have h1 : (rk i : ℝ) / K ≤ δ := by
          rw [div_le_iff₀ hK0]
          by_cases hi : i < pr.J M
          · exact (hrkle i hi).trans (hrj _ (Nat.succ_pos i) hi)
          · rw [hrkJ i (not_lt.1 hi), Nat.cast_zero]
            positivity
        linarith
      hop := fun i ω => by
        rw [hγK]
        exact hok.hop i ω
      ord := fun i c ω hc => by
        obtain ⟨hi, P, -, hP⟩ := hidx i c hc
        obtain ⟨h1, h2, -⟩ := hP ω
        rw [h1, h2, hγK]
        have hKp : 0 ≤ K ^ (2 * lo.D₂) := Real.rpow_nonneg hK0.le _
        by_cases he : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P
        · simp only [he, ite_true]
          have h3 := compare_ordComp (hok.resid ω) hM (he.2.1 hi) he.2.2 hKD
            (hKU _ (hUK (i + 1) (Nat.succ_pos i) hi))
          have h4 : rk i = ⌊dPow M (5 / 100000) * (h.gd pr M ω).U (i + 1)⌋₊ := by
            simp only [hrk, hi, ite_true]
            rfl
          rw [h4]
          exact h3
        · simp only [he, ite_false]
          refine ⟨⟨fun _ _ _ => rfl, ⟨isHermitian_zero, fun _ _ => rfl⟩, 0, le_rfl, fun x => ?_,
            ?_⟩, ⟨fun _ _ _ => rfl, fun x => ?_⟩, ?_⟩
          · simp
          · simpa using hKp
          · simpa using hKp
          · rw [Matrix.rank_zero]
            exact Nat.zero_le _
      sep := fun i c c' ω hc hc' hcc => by
        obtain ⟨hi, P, hPc, hP⟩ := hidx i c hc
        obtain ⟨-, P', hPc', hP'⟩ := hidx i c' hc'
        rw [(hP ω).2.1, (hP' ω).2.1]
        by_cases he : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P
        · by_cases he' : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P'
          · simp only [he, he', ite_true]
            refine compare_separated hok hM hΛ (by linarith) (Nat.succ_pos i) hi he he' ?_
            rintro rfl
            exact hcc (hPc.symm.trans hPc')
          · simp only [he', ite_false]
            intro x _ z hz
            exact absurd hz (Finset.notMem_empty z)
        · simp only [he, ite_false]
          intro x hx
          exact absurd hx (Finset.notMem_empty x)
      acc := fun i c ω hc => by
        obtain ⟨-, P, -, hP⟩ := hidx i c hc
        exact (hP ω).2.2
      cells := fun i => by
        rw [hγK]
        exact (hok.cells i).1
      cyc := fun j => (hok.cells j).2
      comp_meas := compare_comp_meas hR hok.warmData.1 hcomp
      warm := hok.warmData.2.2
      entr := fun ω hω => by
        obtain ⟨a1, -, a2, -⟩ := hok.entrance ω hω
        exact ⟨a1, a2⟩ }

/-! ### The transfer at a return -/

/-- The histories on which the field jump of (10.9) at the return `ret (i + 1)` is at most
`C_j r_i γ` per unit of side. -/
def compare_Gj (h : CenHost) (ρ₁ Cj : ℝ) (rk : ℕ → ℕ) (i : ℕ) : Set h.Ω :=
  {ω | ∀ (x₀ y₀ : ZMod h.L) (Rr : ℕ), ρ₁ * ellOf (h.R.datAt ω i (h.R.ret (i + 1))) ≤ Rr →
    Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr, ‖(h.R.datAt ω (i + 1) (h.R.ret (i + 1))).ν a -
      (h.R.datAt ω i (h.R.ret (i + 1))).ν a‖ ^ 2) ≤ Cj * ((rk i : ℝ) * (h.R.leg 0).γ) * Rr}

/-- (10.9)–(10.12) at the return `ret (i + 1)`, `i ≤ J`: the root of the incoming trace is positive,
and for `i < J` the transfer to the step datum holds with charge `2 r_i γ`. -/
private theorem compare_step {h : CenHost} {lo : LowPar} {pr : CenPar} {M δ C1 : ℝ} {rk : ℕ → ℕ}
    (G : compare_Geom h lo pr M δ C1 rk) {gp : GuardPar} {aH Ng N0 AF D : ℝ}
    (hH : ∀ i, RunHyps (h.R.leg i) gp aH Ng N0 AF D)
    {ρ₁ Cm q Hn An ClogT Ak CT sT mT ε₁ : ℝ} {CjT : ℕ → ℝ}
    (hκ : 0 < lo.κm ∧ lo.κm ≤ 1 / 4 ∧ 4 ≤ lo.κp) (hρ₁ : 0 < ρ₁ ∧ ρ₁ ≤ lo.κm)
    (hρ₁d : ρ₁ = min lo.ρ₀ lo.κm) (hCm : 0 ≤ Cm) (hτ : 0 < pr.τ)
    (hτb : pr.τ ≤ 1 / 40000) (hα : 0 < pr.α) (hατ : pr.α ≤ pr.τ / 10 ^ 5) (hq0 : 0 ≤ q)
    (hC1 : max (4000 * max (2 * lo.D₂) 1) (max ClogT (4 * Real.log lo.κp)) ≤ C1)
    (hTR : ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : Spatial.CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (T κ : ℝ),
      mT ≤ d.m → ClogT * Real.log (Real.exp 1 * d.m) ≤ T →
      T ≤ pVol l / 100 → pVol l ≤ 1 * d.m →
      TransferHyp H E d cg Δall Δc Sc lo.κm lo.κp
        (min ((1 - 1 / 4) ^ 2 * ρ₁ ^ 2) ((Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2))
        ((Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2) pr.k (fun _ => pr.H₁) q Hn An (1 / 200) pr.τ pr.α T
        (d.m ^ max (2 * lo.D₂) 1) κ →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ sT →
      (∃! ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν') ∧
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        TransferConcl cg d (restored H Δall E d ν') pr.k CT (κ / d.m) ρ₁ pr.τ T
          (fun j => CjT j * (1 + pr.H₁) ^ (2 * j + 6)) Ak ε₁)
    (hmT : mT ≤ h.K M) (hvol : pr.cv ≤ 1) (hsT : 2 * δ ≤ sT) (hCT : 0 < CT)
    (hgap : CT * (2 * δ) + q < 1) (hδρ : δ ≤ ρ₁) (hmsy : 1 ≤ h.ms.im) (hmsC : ‖h.ms‖ ≤ Cm)
    (ω : h.Ω) {i : ℕ} (hi : i < h.R.J)
    (hRet : RetGood h.R ω h.cg (tN h.R) pr.α q Hn An pr.k (fun _ => pr.H₁) h.ms lo.ρ₀ lo.κm
      (i + 1)) :
    (∀ a, 0 < (h.R.datAt ω i (h.R.ret (i + 1))).y a) ∧
    (i < pr.J M → TransferConcl (h.cg (i + 1)) (h.R.datAt ω i (h.R.ret (i + 1)))
      (h.R.datAt ω (i + 1) (h.R.ret (i + 1))) pr.k CT (2 * (rk i : ℝ) * (h.R.leg 0).γ) ρ₁ pr.τ
      (tN h.R (i + 1)) (fun j => CjT j * (1 + pr.H₁) ^ (2 * j + 6)) Ak ε₁) := by
  classical
  have hR := G.coh
  have hJ := G.J
  set γ := (h.R.leg 0).γ with hγd
  set E := (h.R.leg 0).E with hEd
  set T := tN h.R (i + 1) with hTd
  set Z := ((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2 with hZd
  set H0 := (h.R.leg i).H0 ω with hH0d
  obtain ⟨e1, e2⟩ := uniform_datAt_ret h.R hR i ω
  change h.R.datAt ω i (h.R.ret (i + 1)) = stateData' H0 E γ (Z, T) at e1
  change h.R.datAt ω (i + 1) (h.R.ret (i + 1)) = stateData' (H0 + h.R.Δacc i ω) E γ (Z, T) at e2
  obtain ⟨hm1, hm2⟩ := first_grow (tN h.R) h.R.J 2 le_rfl (by linarith [G.one]) G.step
  have hTge : tN h.R 1 ≤ T := hm1 (i + 1) (by omega) (by omega)
  have hTle : T ≤ pVol h.L / 100 := by
    rcases (show i + 1 < h.R.J ∨ i + 1 = h.R.J by omega) with hlt | heq
    · have h2 := hm2 (i + 1) h.R.J (by omega) (by omega) le_rfl
      have := G.last
      have := G.one
      linarith
    · rw [hTd, heq]
      exact G.last
  have hT1 : 1 ≤ T := G.one.trans hTge
  have hγ0 := G.gam0
  have hrows := first_retRows h.L γ (tN h.R 0) T C1 ClogT lo.κp (2 * lo.D₂) pr.τ pr.α hγ0 G.gam1
    G.start hC1 (G.first.trans hTge) hTle G.L2 hκ.2.2 hτ hτb hα hατ
  have hsym : RealSym H0 := (hH i).2.1.2 ω
  have hρℓ : 1 ≤ ρ₁ * Spatial.ellAt (1 / γ) T := by
    have h1 : 1 ≤ ρ₁ * (1 / γ) := by
      rw [mul_one_div, one_le_div hγ0]
      exact G.gamδ.trans hδρ
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hρ₁.1.le)
    unfold Spatial.ellAt
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith))
  unfold RetGood at hRet
  simp only [Nat.add_sub_cancel] at hRet
  obtain ⟨hUG, hEmp, hsrc⟩ := hRet
  rw [← hρ₁d] at hEmp
  rw [e1] at hUG hEmp hsrc
  have hacc : ∀ c < h.R.nc i, (h.R.acc i c ω ↔ ∀ x, InverseTests (stateData' H0 E γ (Z, T))
      (h.R.comp i c ω) (h.R.supp i c ω) x (Real.exp (5 * pr.τ * T))
      (Real.exp (-(2 * pr.τ * T)))) := by
    intro c hc
    rw [← e1]
    exact G.acc i c ω hc
  obtain ⟨hroot, ⟨Δc, Sc, hTH⟩, hκ2⟩ := uniform_transferHyp lo.κm lo.κp ρ₁ 1 Cm (2 * lo.D₂)
    hκ hρ₁ le_rfl hCm pr.k (fun _ => pr.H₁) q Hn An pr.τ pr.α hτ hα
    (hατ.trans (by linarith)) h.L H0 E γ T Z (h.cg (i + 1)) (h.R.nc i) (rk i)
    (fun c => h.R.comp i c ω) (fun c => h.R.supp i c ω) (fun c => h.R.acc i c ω) h.ms lo.ρ₀ hsym
    hγ0 G.gam1 hT1 hrows.2.1 hrows.2.2.1 hρℓ hrows.2.2.2 (G.hop i ω)
    (fun c hc => G.ord i c ω hc) (fun c c' hc hc' hne => G.sep i c c' ω hc hc' hne) hacc
    (G.cells (i + 1)) hmsy hmsC hUG hEmp hsrc
  refine ⟨fun a => by rw [e1]; exact hroot.2.2 a, fun hiJ => ?_⟩
  set d := stateData' H0 E γ (Z, T) with hdd
  set Δ := h.R.Δacc i ω with hΔd
  have hΔsum : ∀ (inst : DecidablePred fun c => h.R.acc i c ω),
      (∑ c ∈ @Finset.filter ℕ (fun c => h.R.acc i c ω) inst (Finset.range (h.R.nc i)),
        h.R.comp i c ω) = Δ := by
    intro inst
    rw [hΔd]
    unfold LegRun.Δacc
    congr
  rw [hΔsum] at hTH
  rw [hΔsum] at hκ2
  have hρ0 : 0 ≤ 2 * (rk i : ℝ) * γ := mul_nonneg (by positivity) hγ0.le
  have hρδ : 2 * (rk i : ℝ) * γ ≤ 2 * δ := by
    have h1 : (rk i : ℝ) ≤ ∑ j ∈ Finset.range (pr.J M), (rk j : ℝ) :=
      Finset.single_le_sum (f := fun j => (rk j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.2 hiJ)
    have h2 := (mul_le_mul_of_nonneg_right h1 hγ0.le).trans G.rk_sum
    linarith
  have hdm : d.m = 1 / γ := rfl
  have hdK : d.m = h.K M := by rw [hdm, hγd, G.gam, one_div_one_div]
  have hρe : (2 * (rk i : ℝ)) / d.m = 2 * (rk i : ℝ) * γ := by
    rw [hdm, div_div_eq_mul_div, div_one]
  have hvol' : pVol h.L ≤ 1 * d.m := by
    rw [hdm, one_mul, le_div_iff₀ hγ0]
    exact G.vol.trans hvol
  have hconc := hTR h.L (respHam' H0 Z) Δ E d (h.cg (i + 1)) Δc Sc T (2 * (rk i : ℝ))
    (by rw [hdK]; exact hmT) (by rw [hdm]; exact hrows.1) hTle hvol' hTH (G.cyc (i + 1)).1
    (G.cyc (i + 1)).2 hκ2 (by rw [hρe]; exact hρδ.trans hsT)
  obtain ⟨⟨ν', hν', -⟩, hall⟩ := hconc
  have hHam : respHam' (H0 + Δ) Z = respHam' H0 Z + Δ := by
    unfold respHam'
    abel
  have hgap' : CT * (2 * (rk i : ℝ) * γ) + q < 1 := by
    have := mul_le_mul_of_nonneg_left hρδ hCT.le
    linarith
  have hC0 : 0 ≤ CT * (2 * (rk i : ℝ) * γ) := mul_nonneg hCT.le hρ0
  have hdom' : (Z, T) ∈ rootDomain' (H0 + Δ) E γ := by
    refine ⟨ν', CT * (2 * (rk i : ℝ) * γ) + q, ?_⟩
    have hc4 := (hall ν' hν').2.2.2.1
    rw [hρe] at hc4
    have hQ := rootFixed_op_add hC0 hq0 hc4 hUG.2.1.1
    rw [sub_add_cancel] at hQ
    change IsGappedRoot (respHam' (H0 + Δ) Z) E d.β (CT * (2 * (rk i : ℝ) * γ) + q) ν'
    rw [hHam]
    exact ⟨hν', by linarith, hgap', hQ⟩
  have hν'' : IsPositiveRoot (respHam' H0 Z + Δ) E d.β (rootField' (H0 + Δ) E γ (Z, T)) := by
    have e : rootField' (H0 + Δ) E γ (Z, T) = hdom'.choose := by
      unfold rootField'
      exact dite_eq_left_of_eq_true (eq_true hdom')
    rw [e, ← hHam]
    exact hdom'.choose_spec.choose_spec.1
  have hdsr : stateData' (H0 + Δ) E γ (Z, T) =
      restored (respHam' H0 Z) Δ E d (rootField' (H0 + Δ) E γ (Z, T)) := by
    simp only [stateData', restored, stateG', hHam]
    rfl
  have hcon := hall _ hν''
  rw [hρe, ← hdsr, ← e2] at hcon
  rw [e1]
  exact hcon

/-! ### The stop and the comparisons at the last node -/

/-- The stop at the incoming trace of the return `J + 1` closes: its hypotheses hold with the cell
grid of the last return, so `b'𝒟 ≤ 𝓛 ≤ B'𝒟` there (§18.2 [re:uniform], (9.1), (9.7)). -/
private theorem compare_stop {h : CenHost} {lo : LowPar} {pr : CenPar} {M δ C1 : ℝ} {rk : ℕ → ℕ}
    (G : compare_Geom h lo pr M δ C1 rk) {gp : GuardPar} {aH Ng N0 AF D : ℝ}
    (hH : ∀ i, RunHyps (h.R.leg i) gp aH Ng N0 AF D) (hAF : 0 ≤ AF)
    {ω : h.Ω} (hω : ω ∈ h.warm) (hn : h.R.ret (pr.J M + 1) < h.n)
    (hreach : h.Reach ω (pr.J M + 1))
    {ρ₁ Cm η₀ Λ₀ e₀ ε CM CR Cs Cj mlo' mhi' b' B' Cε Rsn : ℝ}
    (hκ : 0 < lo.κm ∧ lo.κm ≤ 1 / 4 ∧ 4 ≤ lo.κp)
    (hρ₁ : 0 < ρ₁ ∧ ρ₁ ≤ lo.κm) (hCm : lo.Cm ≤ Cm) (hcv : pr.cv ≤ 1 / 8)
    (hγρ : 1 ≤ ρ₁ * (1 / (h.R.leg 0).γ)) (hγ2 : 2 ≤ 1 / (h.R.leg 0).γ) (hε0 : 0 ≤ ε)
    (hε3 : 3 * ε ≤ Real.log 2) (hε2 : 2 * ε ≤ η₀ / 2) (hη₀ : 0 ≤ η₀) (he₀ : 0 ≤ e₀)
    (hηd : CM * (Real.sqrt (pVol h.L * (h.R.leg 0).γ) + Real.sqrt (h.R.leg 0).γ) ≤ η₀ / 2)
    (hCs : 0 ≤ Cs) (hsq : Cs * Real.sqrt (pVol h.L * (h.R.leg 0).γ) ≤ 1 / 16)
    (hsr : Cs * δ ≤ 1 / 16) (hCR : 0 ≤ CR) (hΛ : 2 * CR * δ ≤ Λ₀)
    (hOne : ∀ j, h.R.ActAt ω j →
      0 ≤ (h.R.legTrack (uniform_legGrid h.R h.cg lo.κm lo.κp) ω).s (j + 1) -
        (h.R.legTrack (uniform_legGrid h.R h.cg lo.κm lo.κp) ω).s j ∧
      (h.R.legTrack (uniform_legGrid h.R h.cg lo.κm lo.κp) ω).s (j + 1) -
        (h.R.legTrack (uniform_legGrid h.R h.cg lo.κm lo.κp) ω).s j ≤ ε ∧
      (∀ a, |Real.log (((h.R.legTrack (uniform_legGrid h.R h.cg lo.κm lo.κp) ω).pre (j + 1)).c a /
          ((h.R.legTrack (uniform_legGrid h.R h.cg lo.κm lo.κp) ω).dat j).c a) +
        ((h.R.legTrack (uniform_legGrid h.R h.cg lo.κm lo.κp) ω).s (j + 1) -
          (h.R.legTrack (uniform_legGrid h.R h.cg lo.κm lo.κp) ω).s j)| ≤ 2 * ε) ∧
      ((h.R.legTrack (uniform_legGrid h.R h.cg lo.κm lo.κp) ω).dat j).IsMarkov ∧
      ((h.R.legTrack (uniform_legGrid h.R h.cg lo.κm lo.κp) ω).pre (j + 1)).IsMarkov)
    (hjump : ∀ i < pr.J M, ω ∈ compare_Gj h ρ₁ Cj rk i)
    (hdrift : ¬ ∃ i' ≤ h.R.J, ∃ j, h.R.ret i' ≤ j ∧ j ≤ h.R.ret (i' + 1) ∧ h.R.AliveTo ω i' j ∧
      ¬ (h.R.legTrack (uniform_legGrid h.R h.cg lo.κm lo.κp) ω).MassDrift
        (CM * (Real.sqrt (pVol h.L * (h.R.leg 0).γ) + Real.sqrt (h.R.leg 0).γ)) (j - h.R.ret 0))
    (hmass : ¬ ∃ i' ≤ h.R.J, ∃ j, h.R.ret i' ≤ j ∧ j ≤ h.R.ret (i' + 1) ∧
      (∀ i'' < i', ω ∈ compare_Gj h ρ₁ Cj rk i'') ∧ h.R.AliveTo ω i' j ∧
      ¬ EmpErr (h.R.datAt ω i' j) h.ms ρ₁ (pr.cv + Cs * (Real.sqrt (pVol h.L * (h.R.leg 0).γ) +
        (∑ i'' ∈ Finset.range i', (rk i'' : ℝ)) * (h.R.leg 0).γ)))
    (hCmp : (h.R.legTrack (uniform_legGrid h.R h.cg lo.κm lo.κp) ω).CompareHyp e₀
      (h.R.ret (pr.J M + 1) - h.R.ret 0))
    (hRH : ∀ i < pr.J M, EmpErr (h.R.datAt ω i (h.R.ret (i + 1))) h.ms ρ₁ (1 / 4) →
      (uniform_legGrid h.R h.cg lo.κm lo.κp (h.R.ret (i + 1) - h.R.ret 0)).ReturnHyp
        ((h.R.legTrack (uniform_legGrid h.R h.cg lo.κm lo.κp) ω).pre (h.R.ret (i + 1) - h.R.ret 0))
        ((h.R.legTrack (uniform_legGrid h.R h.cg lo.κm lo.κp) ω).dat (h.R.ret (i + 1) - h.R.ret 0))
        (CR * (2 * (rk i : ℝ) * (h.R.leg 0).γ)))
    (hNC : ∀ (l : ℕ) [NeZero l] (T : Spatial.Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → (∀ j < k, T.s j < T.s (j + 1)) → (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m lo.κm lo.κp (9 / 32 * ρ₁ ^ 2) (2 * (Cm + 1) ^ 2 * (2 * lo.κp + 1) ^ 2)
        (lo.b / (1 / 4)) (1 / 4 * lo.B) (1 / 4 * lo.Cent) (1 / 4 * lo.Cent) k →
      0 ≤ η → η ≤ η₀ → T.MassDrift η k → 0 ≤ Λ → Λ ≤ Λ₀ → T.Returns m lo.κm lo.κp 1 Λ lam k →
      0 ≤ e → e ≤ e₀ → T.CompareHyp e k →
      ∀ d : RespData l, Spatial.SpatialData.ofResp d = T.dat k → 0 < d.h →
        ellOf d = Spatial.ellAt m (T.s k) → ∀ G' : Spatial.CellGrid l,
          G'.Comparable lo.κm lo.κp (ellOf d) →
          LegComp d (ellOf d) G' lo.κm lo.κp mlo' mhi' b' B' Cε (fun _ => Rsn) {1}) :
    FormBounds (h.dT pr M ω) (h.cg (pr.J M + 1)) b' B' := by
  classical
  have hret := G.coh.1
  have hJ := G.J
  set Gr := uniform_legGrid h.R h.cg lo.κm lo.κp with hGr
  set k₁ := h.R.ret (pr.J M + 1) - h.R.ret 0 with hk₁
  have h0J : h.R.ret 0 ≤ h.R.ret (pr.J M + 1) := hret.monotone (Nat.zero_le _)
  have hk : h.R.ret 0 + k₁ = h.R.ret (pr.J M + 1) := by omega
  have hJR : h.R.ret h.R.J = h.R.ret (pr.J M + 1) := by rw [hJ]
  set γ := (h.R.leg 0).γ with hγd
  have hγ0 : 0 < γ := G.gam0
  have hent : ∀ ω' ∈ h.warm, EntranceLow (h.R.datAt ω' 0 (h.R.ret 0)) (tN h.R 0)
      (1 / 4 * lo.qg) lo.Cent (Real.exp lo.Cent) Cm 1 h.ms lo.ρ₀ (1 / 8) (lo.b / (1 / 4))
      (1 / 4 * lo.B) lo.κm lo.κp h.G0 {0, 60} (fun _ => 1 / 4 * lo.Cent) ∧
      ∀ a, ‖(h.R.datAt ω' 0 (h.R.ret 0)).ν a - h.ms‖ ≤ 1 / 8 := by
    intro ω' hω'
    obtain ⟨⟨a1, a2, ⟨a3, a4, a5⟩, a6⟩, a7⟩ := G.entr ω' hω'
    refine ⟨⟨a1, a2, ⟨a3.trans hCm, a4, fun x₀ y₀ Rr hR' => (a5 x₀ y₀ Rr hR').trans ?_⟩, a6⟩,
      fun a => (a7 a).trans hcv⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg Rr)
  have hn0 : h.R.ret 0 ≤ h.n := by omega
  obtain ⟨-, -, -, hact, hle⟩ :=
    (uniform_tauFlat_feeds h.R gp aH Ng N0 AF D G.coh hH).2 hn0
  have hreach' : k₁ ≤ h.R.uStop ω := hreach
  have hactk : ∀ j < k₁, h.R.ActAt ω j := fun j hj =>
    hact ω j (lt_of_lt_of_le hj (hle ω (pr.J M + 1) hreach))
  have hGjb : ∀ i', h.R.ret (i' + 1) < h.R.ret 0 + k₁ → ω ∈ compare_Gj h ρ₁ Cj rk i' := by
    intro i' hi'
    refine hjump i' ?_
    have := hret.lt_iff_lt.1 (show h.R.ret (i' + 1) < h.R.ret (pr.J M + 1) by omega)
    omega
  have hE0 : EmpErr (h.R.datAt ω 0 (h.R.ret 0)) h.ms ρ₁ (1 / 4) :=
    i9_empErr_mono (uniform_empErr_of_pointwise _ h.ms ρ₁ (1 / 8) (by norm_num) (hent ω hω).2)
      (by norm_num)
  have hr1 : h.R.ret 0 + 0 < h.R.ret 1 := by simpa using hret Nat.zero_lt_one
  have hr0 : h.R.ret 0 + 0 - 1 < h.R.ret 1 := by omega
  have hband0 : uniform_band h.R h.ms ρ₁ (η₀ / 2) 0 ω := by
    refine ⟨?_, ?_, fun v hv => absurd hv (Nat.not_lt_zero v)⟩
    · rw [first_legIdx_zero h.R hr1, Nat.add_zero]
      exact hE0
    · rw [first_legIdx_zero h.R hr0, Nat.add_zero]
      exact hE0
  have hrate : ∀ i' ≤ h.R.J, pr.cv + Cs * (Real.sqrt (pVol h.L * γ) +
      (∑ i'' ∈ Finset.range i', (rk i'' : ℝ)) * γ) ≤ 1 / 4 := by
    intro i' hi'
    have hs : (∑ i'' ∈ Finset.range i', (rk i'' : ℝ)) ≤
        ∑ i'' ∈ Finset.range (pr.J M), (rk i'' : ℝ) := by
      calc (∑ i'' ∈ Finset.range i', (rk i'' : ℝ))
          ≤ ∑ i'' ∈ Finset.range (pr.J M + 1), (rk i'' : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
              fun _ _ _ => Nat.cast_nonneg _
        _ = _ := by rw [Finset.sum_range_succ, G.rk_zero _ le_rfl, Nat.cast_zero, add_zero]
    have h1 : (∑ i'' ∈ Finset.range i', (rk i'' : ℝ)) * γ ≤ δ :=
      (mul_le_mul_of_nonneg_right hs hγ0.le).trans G.rk_sum
    have h2 := mul_le_mul_of_nonneg_left h1 hCs
    rw [mul_add]
    linarith
  have hband := first_band h.R hret Gr h.ms ρ₁ (η₀ / 2)
    (CM * (Real.sqrt (pVol h.L * γ) + Real.sqrt γ))
    (fun i' => pr.cv + Cs * (Real.sqrt (pVol h.L * γ) +
      (∑ i'' ∈ Finset.range i', (rk i'' : ℝ)) * γ)) (compare_Gj h ρ₁ Cj rk) ω k₁
    (by rw [hk, hJR]) hreach' hGjb hband0 hrate hηd hmass hdrift
  have hroot := uniform_entrance_root h.R h.warm (tN h.R 0) (1 / 4 * lo.qg) lo.Cent
    (Real.exp lo.Cent) Cm 1 h.ms lo.ρ₀ (1 / 8) (lo.b / (1 / 4)) (1 / 4 * lo.B) lo.κm lo.κp h.G0
    {0, 60} (fun _ => 1 / 4 * lo.Cent) (fun ω' hω' => (hent ω' hω').1) ω hω
  have hcons := h.R.legTrack_consistent Gr gp aH Ng N0 AF D G.coh (hH 0) hAF ω
  obtain ⟨lam, hlamd⟩ : ∃ lam : ℕ → ℝ, lam = fun j =>
      CR * (2 * (rk (h.R.legIdx (h.R.ret 0 + j) - 1) : ℝ) * γ) := ⟨_, rfl⟩
  have hlam : ∀ j, 0 ≤ lam j := fun j => by
    rw [hlamd]
    exact mul_nonneg hCR (mul_nonneg (by positivity) hγ0.le)
  have hlamj : ∀ i < h.R.J, lam (h.R.ret (i + 1) - h.R.ret 0) = CR * (2 * (rk i : ℝ) * γ) := by
    intro i hi
    rw [hlamd]
    dsimp only
    rw [(uniform_legIdx_ret h.R hret hi).1, Nat.add_sub_cancel]
  obtain ⟨Λ, hΛd⟩ : ∃ Λ : ℝ, Λ = 2 * CR * ((∑ i ∈ Finset.range (pr.J M), (rk i : ℝ)) * γ) :=
    ⟨_, rfl⟩
  have hsum0 : 0 ≤ (∑ i ∈ Finset.range (pr.J M), (rk i : ℝ)) * γ :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hγ0.le
  have hΛ0 : 0 ≤ Λ := by rw [hΛd]; exact mul_nonneg (by positivity) hsum0
  have hΛ' : Λ ≤ Λ₀ := by
    rw [hΛd]
    exact (mul_le_mul_of_nonneg_left G.rk_sum (by positivity)).trans hΛ
  have hsum : ∑ j ∈ (h.R.legTrack Gr ω).ret, lam j ≤ Λ := by
    change ∑ j ∈ (Finset.range h.R.J).image (fun i => h.R.ret (i + 1) - h.R.ret 0), lam j ≤ Λ
    rw [Finset.sum_image]
    · rw [Finset.sum_congr rfl fun i hi => hlamj i (Finset.mem_range.1 hi), hJ,
        Finset.sum_range_succ, G.rk_zero _ le_rfl, Nat.cast_zero, mul_zero, zero_mul, mul_zero,
        add_zero, hΛd, Finset.sum_mul, Finset.mul_sum]
      exact le_of_eq (Finset.sum_congr rfl fun i _ => by ring)
    · intro a _ b _ hab
      have ha' : h.R.ret 0 ≤ h.R.ret (a + 1) := hret.monotone (Nat.zero_le _)
      have hb' : h.R.ret 0 ≤ h.R.ret (b + 1) := hret.monotone (Nat.zero_le _)
      have : h.R.ret (a + 1) = h.R.ret (b + 1) := by simp only at hab; omega
      have := hret.injective this
      omega
  have hk' : ∀ i, h.R.ret 0 + (h.R.ret (i + 1) - h.R.ret 0) = h.R.ret (i + 1) := fun i => by
    have := hret.monotone (Nat.zero_le (i + 1))
    omega
  have hGrc : ∀ i < h.R.J, (Gr (h.R.ret (i + 1) - h.R.ret 0)).Comparable lo.κm lo.κp
      (Spatial.ellAt (1 / γ)
        (gridTime (h.R.leg 0).g (h.R.ret 0 + (h.R.ret (i + 1) - h.R.ret 0)))) := by
    intro i hi
    rw [hGr]
    unfold uniform_legGrid
    rw [(uniform_legIdx_ret h.R hret hi).1, hk']
    obtain ⟨e₁, e₂, heq, hc, -⟩ := uniform_cycGrid_spec (h.cg (i + 1)) lo.κm lo.κp _
      (G.cells (i + 1))
    have heq' : uniform_cycGrid (h.cg (i + 1)) lo.κm lo.κp
        (Spatial.ellAt (1 / γ) (gridTime (h.R.leg 0).g (h.R.ret (i + 1)))) =
        uniform_relabel (h.cg (i + 1)) e₁ e₂ := heq
    rw [← hγd, heq']
    exact hc
  obtain ⟨hm1, hm2⟩ := first_grow (tN h.R) h.R.J 2 le_rfl (by linarith [G.one]) G.step
  have hgap : ∀ i i', i < h.R.J → i' < h.R.J → i < i' →
      1 ≤ gridTime (h.R.leg 0).g (h.R.ret 0 + (h.R.ret (i' + 1) - h.R.ret 0)) -
        gridTime (h.R.leg 0).g (h.R.ret 0 + (h.R.ret (i + 1) - h.R.ret 0)) := by
    intro i i' hi hi' hii'
    rw [hk', hk']
    change 1 ≤ tN h.R (i' + 1) - tN h.R (i + 1)
    have h1 := hm2 (i + 1) (i' + 1) (by omega) (by omega) (by omega)
    have h2 := hm1 (i + 1) (by omega) (by omega)
    have := G.one
    linarith
  obtain ⟨Bd, hBdd⟩ : ∃ Bd : ℕ → Set h.Ω, Bd = fun i =>
      if i = pr.J M + 1 then Set.univ else ∅ := ⟨_, rfl⟩
  have hfree : ∀ i, 1 ≤ i → i ≤ pr.J M → ω ∉ Bd i := by
    intro i _ hi
    have hne : i ≠ pr.J M + 1 := by omega
    simp [hBdd, hne]
  have hRH' : ∀ i < h.R.J, ω ∉ Bd (i + 1) →
      EmpErr (h.R.datAt ω (h.R.legIdx (h.R.ret 0 + (h.R.ret (i + 1) - h.R.ret 0) - 1))
        (h.R.ret 0 + (h.R.ret (i + 1) - h.R.ret 0))) h.ms ρ₁ (1 / 4) →
      (Gr (h.R.ret (i + 1) - h.R.ret 0)).ReturnHyp
        ((h.R.legTrack Gr ω).pre (h.R.ret (i + 1) - h.R.ret 0))
        ((h.R.legTrack Gr ω).dat (h.R.ret (i + 1) - h.R.ret 0))
        (lam (h.R.ret (i + 1) - h.R.ret 0)) := by
    intro i hi hB hE
    rcases (show i < pr.J M ∨ i = pr.J M by omega) with hiJ | hiJ
    · rw [(uniform_legIdx_ret h.R hret hi).2, hk'] at hE
      rw [hlamj i hi]
      exact hRH i hiJ hE
    · exact absurd (show ω ∈ Bd (i + 1) by simp [hBdd, hiJ]) hB
  have hlog : Real.log (1 / γ) ≤ gridTime (h.R.leg 0).g (h.R.ret h.R.J) := by
    rw [hJR]
    exact G.start.trans (chain_time_mono _ h0J)
  have hTJ : gridTime (h.R.leg 0).g (h.R.ret h.R.J) ≤ pVol h.L / 100 := G.last
  obtain ⟨hBs, hMDs, hRets⟩ := first_stopHyps h.R G.coh hγ0 Gr ω h.ms ρ₁ η₀ ε (tN h.R 0)
    (1 / 4 * lo.qg) lo.Cent (Real.exp lo.Cent) Cm 1 lo.ρ₀ (lo.b / (1 / 4)) (1 / 4 * lo.B) lo.κm
    lo.κp Λ h.G0 {0, 60} (fun _ => 1 / 4 * lo.Cent) lam Bd (pr.J M) (by rw [hJ]; omega) k₁
    (by omega) hκ hρ₁ le_rfl hγρ hγ2 hlog hTJ G.L2 hε0 hε3 hε2 hactk hband
    (fun j hj => hOne j hj) (hent ω hω) hroot ((hH 0).2.1.2 ω) (by simp) hcons.1 hlam hsum hGrc
    hgap hfree hRH'
  have hCmp' := first_stop_compare (h.R.legTrack Gr ω) (e := e₀) (k := k₁) (k' := k₁) (K := k₁)
    le_rfl le_rfl hCmp
  have hlt : h.R.ret (pr.J M) < h.R.ret (pr.J M + 1) := hret (Nat.lt_succ_self _)
  have hdat : (trackStopAt (h.R.legTrack Gr ω) k₁).dat k₁ =
      Spatial.SpatialData.ofResp (h.dT pr M ω) := by
    change Function.update _ k₁ _ k₁ = _
    rw [Function.update_self]
    change Spatial.SpatialData.ofResp (h.R.datAt ω (h.R.legIdx (h.R.ret 0 + k₁ - 1))
      (h.R.ret 0 + k₁)) = _
    rw [hk, first_legIdx_eq h.R hret (p := pr.J M) (by rw [hJ]; omega) (by omega) (by omega)]
    rfl
  have hs : ∀ j < k₁, (trackStopAt (h.R.legTrack Gr ω) k₁).s j <
      (trackStopAt (h.R.legTrack Gr ω) k₁).s (j + 1) ∧
      (trackStopAt (h.R.legTrack Gr ω) k₁).s (j + 1) -
        (trackStopAt (h.R.legTrack Gr ω) k₁).s j ≤ 1 := fun j hj => hcons.2 j (by omega)
  have hhpos : 0 < (h.dT pr M ω).h :=
    first_dat_h (h.R.leg (pr.J M)) (by rw [(G.coh.2.2.1 _).2.1]; exact G.gam0) ω _
  have hellT : ellOf (h.dT pr M ω) = Spatial.ellAt (1 / γ) (tN h.R (pr.J M + 1)) :=
    uniform_ellOf_datAt h.R G.coh G.gam0 hlt.le ω
  have hell : ellOf (h.dT pr M ω) =
      Spatial.ellAt (1 / γ) ((trackStopAt (h.R.legTrack Gr ω) k₁).s k₁) := by
    change _ = Spatial.ellAt (1 / γ) (gridTime (h.R.leg 0).g (h.R.ret 0 + k₁))
    rw [hk]
    exact hellT
  have hcg' : (h.cg (pr.J M + 1)).Comparable lo.κm lo.κp (ellOf (h.dT pr M ω)) := by
    rw [hellT]
    exact G.cells (pr.J M + 1)
  have hlc := hNC h.L (trackStopAt (h.R.legTrack Gr ω) k₁) (1 / γ) η₀ Λ e₀ lam k₁
    (first_stop_consistent hcons.1 k₁) (fun j hj => (hs j hj).1) (fun j hj => (hs j hj).2)
    (hBs k₁ le_rfl) hη₀ le_rfl (hMDs k₁ le_rfl) hΛ0 hΛ' (hRets k₁ le_rfl) he₀ le_rfl hCmp'
    (h.dT pr M ω) hdat.symm hhpos hell (h.cg (pr.J M + 1)) hcg'
  exact (hlc.1 (h.cg (pr.J M + 1)) hcg').2

/-! ### The comparison part of the low data -/

/-- The comparisons at the last node give the comparison part of (23.4) [re:data] at the output
instance, with slack one half. -/
private theorem compare_assemble {h : CenHost} {lo : LowPar} {pr : CenPar} {kt sl c cx H e M : ℝ}
    {ω : h.Ω} {b' B' : ℝ} (hform : FormBounds (h.dT pr M ω) (h.cg (pr.J M + 1)) b' B')
    (hmass : ∀ a, 0 ≤ (h.dT pr M ω).mass a) (hb : 2 / c ≤ b') (hB : B' ≤ c / 2) (hc : 1 ≤ c)
    (hy : ∀ a, 0 < (h.dT pr M ω).y a) (hE : EmpErr (h.dT pr M ω) h.ms lo.ρ₀ (e / 2))
    (hQ : OpNormLe (analyticQ (h.dT pr M ω).G (h.dT pr M ω).β) (3 / 32))
    (hcap : LogCapLe (h.dT pr M ω) (pr.α * lastTime M)) (hα : pr.α ≤ 1) (hT : 0 ≤ lastTime M)
    (hm : ‖h.ms‖ ≤ lo.Cm) (hms : 1 ≤ h.ms.im)
    (hcg : (h.cg (pr.J M + 1)).Comparable lo.κm lo.κp (ellOf (h.dT pr M ω))) :
    ω ∈ h.CmpT (lo.out kt sl c cx H) pr e M := by
  change EntranceLow (h.dT pr M ω) (lastTime M) (1 / 2 * (1 / 4)) c (Real.exp c) lo.Cm 1 h.ms
    lo.ρ₀ (1 / 2 * e) (1 / c / (1 / 2)) (1 / 2 * c) lo.κm lo.κp (h.cg (pr.J M + 1)) ∅
    fun _ => 0
  refine ⟨first_opNormLe_mono (by norm_num) (by norm_num) hQ, fun a => ⟨hy a, ?_⟩,
    ⟨hm, hms, ?_⟩, hcg, fun f => ⟨?_, ?_⟩, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  · have h1 : ‖(h.dT pr M ω).ν a‖ + 1 / (h.dT pr M ω).y a ≤ Real.exp (pr.α * lastTime M) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hcap a a a)
    refine h1.trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : pr.α * lastTime M ≤ 1 * lastTime M := mul_le_mul_of_nonneg_right hα hT
    have h3 : 1 * lastTime M ≤ c * lastTime M := mul_le_mul_of_nonneg_right hc hT
    linarith
  · rw [show 1 / 2 * e = e / 2 by ring]
    exact hE
  · rw [show 1 / c / (1 / 2) = 2 / c by ring]
    exact (mul_le_mul_of_nonneg_right hb (compare_form_nonneg _ hmass f)).trans (hform f).1
  · rw [show 1 / 2 * c = c / 2 by ring]
    exact (hform f).2.trans (mul_le_mul_of_nonneg_right hB (compare_form_nonneg _ hmass f))


set_option maxHeartbeats 500000 in
-- the constants of §33.7 and the four events are assembled in one proof
/-- second half: the comparison at `T^-` where every return is reached. -/
theorem inner_cmpT (lo : LowPar) (hlo : lo.OK) (hC : CompareStmt') : ForHosts' lo fun lo pr e M h =>
    h.μ {ω | ω ∈ h.warm ∧ h.RunGood lo pr M ω ∧ ω ∉ h.CmpT lo pr e M} ≤
      ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-75 : ℝ)) := by
  obtain ⟨hq, hJ1, hAc1, hκ0, hκ4, hκp, hρ0, hρ16, hqg0, hqg8, hCent0, hb0, h16b, hcq, -, hCq1,
    -, -, hD₂, hCF, hKt1, -, -, hKtC, -⟩ := hlo
  obtain ⟨C1c, hC'⟩ := hC
  have hq01 : 0 < lo.gp.q ∧ lo.gp.q < 1 := ⟨by rw [hq]; norm_num, by rw [hq]; norm_num⟩
  have hq8 : lo.gp.q ≤ 1 / 8 := hq.le
  obtain ⟨ρ₁, hρ₁d⟩ : ∃ x : ℝ, x = min lo.ρ₀ lo.κm := ⟨_, rfl⟩
  have hρ₁0 : 0 < ρ₁ := by rw [hρ₁d]; exact lt_min hρ0 hκ0
  have hρ₁κ : ρ₁ ≤ lo.κm := by rw [hρ₁d]; exact min_le_right _ _
  have hρ₁ρ : ρ₁ ≤ lo.ρ₀ := by rw [hρ₁d]; exact min_le_left _ _
  obtain ⟨Cm, hCmd⟩ : ∃ x : ℝ, x = max lo.Cm 0 := ⟨_, rfl⟩
  have hCm0 : 0 ≤ Cm := by rw [hCmd]; exact le_max_right _ _
  have hCmle : lo.Cm ≤ Cm := by rw [hCmd]; exact le_max_left _ _
  have hκ : 0 < lo.κm ∧ lo.κm ≤ 1 / 4 ∧ 4 ≤ lo.κp := ⟨hκ0, hκ4, hκp⟩
  have hbB : 0 < lo.b / (1 / 4) ∧ lo.b / (1 / 4) ≤ 1 / 4 * lo.B :=
    ⟨div_pos hb0 (by norm_num), by linarith⟩
  have hD : (91 : ℝ) ≤ lo.pow := by unfold LowPar.pow; linarith
  have hmm : 0 < 9 / 32 * ρ₁ ^ 2 ∧
      9 / 32 * ρ₁ ^ 2 ≤ 2 * (Cm + 1) ^ 2 * (2 * lo.κp + 1) ^ 2 := by
    refine ⟨by positivity, ?_⟩
    have h2 : ρ₁ ^ 2 ≤ 1 := pow_le_one₀ hρ₁0.le (by linarith)
    have h3 : (1 : ℝ) ≤ (Cm + 1) ^ 2 := one_le_pow₀ (by linarith)
    have h4 : (1 : ℝ) ≤ (2 * lo.κp + 1) ^ 2 := one_le_pow₀ (by linarith)
    have h5 : (1 : ℝ) ≤ (Cm + 1) ^ 2 * (2 * lo.κp + 1) ^ 2 :=
      one_le_mul_of_one_le_of_one_le h3 h4
    linarith
  -- the constants that do not depend on the point of the order
  obtain ⟨mlo', mhi', b', B', -, -, hb', -, Cε, -, hNCw⟩ := legs_nodeComp lo.κm lo.κp _ _
    (lo.b / (1 / 4)) (1 / 4 * lo.B) (1 / 4 * lo.Cent) (1 / 4 * lo.Cent) 1 hκ hmm hbB one_pos
  obtain ⟨Rsn, e₀n, η₀n, Λ₀n, -, he₀n, hη₀n, hΛ₀n, hNC⟩ := hNCw 1 one_pos
  have HL := uniform_compare_legs' lo.gp.q hq01 lo.aH lo.κm lo.κp lo.ρ₀ (2 * lo.D₂) lo.pow Cm 1
    (lo.b / (1 / 4)) (1 / 4 * lo.B) (fun _ => 1 / 4 * lo.Cent) (by linarith) hκ
    ⟨hρ0, by linarith⟩ hbB le_rfl
  have hchi : 0 < (Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2 :=
    mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)
  obtain ⟨CjT, hCjT, hTR⟩ := transfer_root' lo.κm lo.κp
    (min ((1 - 1 / 4) ^ 2 * ρ₁ ^ 2) ((Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2))
    ((Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2) ⟨hκ0, by linarith⟩
    ⟨lt_min (mul_pos (by norm_num) (pow_pos hρ₁0 2)) hchi, min_le_right _ _⟩
  obtain ⟨-, -, hRS⟩ := uniform_return_step lo.κm lo.κp ρ₁ 1 Cm (2 * lo.D₂) hκ ⟨hρ₁0, hρ₁κ⟩
    le_rfl hCm0
  obtain ⟨AFO, hOne⟩ := uniform_oneStep_leg lo.gp.q ⟨hq01.1.le, hq01.2⟩ lo.aH
  -- the order of §33.7
  unfold ForHosts' InLow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with kt hkt
  refine Eventually.of_forall fun sl => ?_
  filter_upwards [eventually_ge_atTop (2 / b'), eventually_ge_atTop (2 * B'),
    eventually_ge_atTop (1 : ℝ)] with c hcb hcB hc1
  refine Eventually.of_forall fun cx => ?_
  unfold InOrder
  filter_upwards [eventually_ge_atTop 600] with k hk
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₁ hH₁
  have hτ0 : (0 : ℝ) < min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15))) :=
    lt_min (by norm_num) (by positivity)
  filter_upwards [Ioc_mem_nhdsGT hτ0] with τ ⟨hτ, hτb⟩
  filter_upwards [Ioc_mem_nhdsGT (div_pos hτ (by positivity : (0 : ℝ) < 10 ^ 5))]
    with α ⟨hα, hαle⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop lo.Cent] with H₂ hH₂ hH₂C
  have hH₂0 : (0 : ℝ) < H₂ := by linarith
  have hτ4 : τ ≤ 1 / 40000 := hτb.trans (min_le_left _ _)
  have hα100 : α ≤ τ / 100 := hαle.trans (by linarith)
  let gp : GuardPar := (lo.warm kt c H₂).gp
  have hgq : gp.q = lo.gp.q := rfl
  have hgJ : 1 ≤ gp.J := hc1
  have hgA : 1 ≤ gp.Ac := hH₂
  have hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac := ⟨hq01.1, hq01.2, hgJ, hgA⟩
  have hSm : Monotone fun _ : ℕ => H₁ := monotone_const
  obtain ⟨C1L, HL⟩ := HL k hk H₂ (fun _ => H₁) hH₂0 hSm (fun _ => hH₁) τ hτ hτb α hα hαle
  obtain ⟨ClogT, -, hTR⟩ := hTR k (fun _ => H₁) (by omega) hSm (fun _ => hH₁) ρ₁ lo.gp.q H₂
    (1 / 200) τ α (max (2 * lo.D₂) 1) 1 (1 / 10 ^ 12) hρ₁0 hq01.1.le hq01.2 hH₂0 (by norm_num)
    le_rfl hτ (le_min (hτ4.trans (by norm_num)) (hτb.trans (min_le_right _ _))) hα hα100
    (lt_of_lt_of_le one_pos (le_max_right _ _)) one_pos le_rfl (by positivity)
  obtain ⟨Ak, CT, sT, mT, -, hCT, hsT, hTR⟩ := hTR H₂ hH₂0
  obtain ⟨ClogR, -, hRS⟩ := hRS k (fun _ => H₁) (by omega) hSm (fun _ => hH₁) lo.gp.q H₂ τ α
    hq01.1.le hq01.2 hH₂0 hτ hτb hα hα100
  obtain ⟨CR, sR, mR, hCR, hsR, hStep⟩ := hRS H₂ hH₂0
  obtain ⟨C1, hC1d⟩ : ∃ x : ℝ, x = max C1c (max C1L (max (max ClogT ClogR)
    (max (4000 * max (2 * lo.D₂) 1) (max (4 * Real.log lo.κp) 1000)))) := ⟨_, rfl⟩
  have hC1all : C1 ≤ C1 := le_rfl
  nth_rewrite 1 [hC1d] at hC1all
  simp only [max_le_iff] at hC1all
  obtain ⟨hC1c, hC1L, ⟨hC1T, hC1R⟩, hC1D, hC1κ, hC1k⟩ := hC1all
  have hC10 : 0 < C1 := by linarith
  refine Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_ge_atTop (62 * C1), eventually_ge_atTop (2 : ℝ)] with C₁ hC₁ hC₁2
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with Rs hRs
  refine Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ =>
    Eventually.of_forall fun H₃ e he => ?_
  obtain ⟨CjC, hCjCd⟩ : ∃ x : ℝ, x = max CT (∑ j ∈ Finset.range (k + 1),
    CjT j * (1 + H₁) ^ (2 * j + 6)) := ⟨_, rfl⟩
  have hCTC : CT ≤ CjC := by rw [hCjCd]; exact le_max_left _ _
  have hterm : ∀ j, 0 ≤ CjT j * (1 + H₁) ^ (2 * j + 6) := fun j =>
    mul_nonneg (hCjT j).le (pow_nonneg (by linarith) _)
  have hCjle : ∀ j ≤ k, CjT j * (1 + H₁) ^ (2 * j + 6) ≤ CjC := by
    intro j hj
    rw [hCjCd]
    exact (Finset.single_le_sum (f := fun j => CjT j * (1 + H₁) ^ (2 * j + 6))
      (fun i _ => hterm i) (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)
  obtain ⟨e₀c, cpc, δjc, he₀c, hcpc, hδjc, AFc, HC⟩ := hC' gp lo.aH lo.κm lo.κp lo.ρ₀ lo.pow
    (lo.b / (1 / 4)) (1 / 4 * lo.B) Cm (2 * lo.D₂) lo.Cent (Real.exp lo.Cent) k H₂ H₂ CjC Ak
    (1 / 10 ^ 12) τ α ⟨hgp.1, by rw [hgq]; exact hq8, hgJ, hgA⟩ hκ ⟨hρ0, by linarith⟩
    (by linarith) hbB hk hH₂0 hH₂0 hα hτ hα100 hτ4 C1 2 hC1c le_rfl (e / 2) (half_pos he)
  obtain ⟨cpL, δjL, a0L, hcpL, hδjL, ha0L, AFL, HL⟩ := HL gp hgq hgJ hgA C1 2 hC1L le_rfl H₂
    hH₂0 e₀n he₀n
  obtain ⟨Cs, hCs, cvR, hcvR, AFR, hMR⟩ := masses_returns' gp hgp lo.aH lo.pow ρ₁ (2 * CT)
    (by linarith) ⟨hρ₁0, by linarith⟩
  obtain ⟨CM, hCM, AFD, hDr⟩ := legs_massDrift gp hgp lo.aH lo.pow (by linarith)
  obtain ⟨cvm, hcvmd⟩ : ∃ x : ℝ, x = min (1 / 8) (min e₀c (min cpc (min cpL (min cvR
    (min ((1 / (16 * Cs)) ^ 2) ((η₀n / (4 * CM)) ^ 2)))))) := ⟨_, rfl⟩
  have hcvm0 : 0 < cvm := by
    rw [hcvmd]
    exact lt_min (by norm_num) (lt_min he₀c (lt_min hcpc (lt_min hcpL (lt_min hcvR
      (lt_min (pow_pos (by positivity) 2) (pow_pos (by positivity) 2))))))
  filter_upwards [Ioc_mem_nhdsGT hcvm0] with cv ⟨hcv0, hcvle⟩
  rw [hcvmd] at hcvle
  simp only [le_min_iff] at hcvle
  obtain ⟨hcv8, hcvc, hcvcp, hcvL, hcvR', hcvs, hcvη⟩ := hcvle
  filter_upwards [eventually_ge_atTop (max 0 (max AFc (max AFL (max AFD (max AFR AFO)))))]
    with AF hAF
  simp only [max_le_iff] at hAF
  obtain ⟨hAF0, hAFc, hAFL, hAFD, hAFR, hAFO⟩ := hAF
  obtain ⟨N0c, HC⟩ := HC AF hAFc
  obtain ⟨N0L, HL⟩ := HL AF hAFL
  obtain ⟨N0D, hDr⟩ := hDr AF hAFD
  obtain ⟨N0R, hMR⟩ := hMR AF hAFR
  obtain ⟨N0O, hOne⟩ := hOne AF hAFO
  filter_upwards [eventually_ge_atTop
    (max N0c (max N0L (max N0D (max N0R (max N0O (max 5 (4 / η₀n)))))))] with N0 hN0
  simp only [max_le_iff] at hN0
  obtain ⟨hN0c, hN0L, hN0D, hN0R, hN0O, hN05, hN0η⟩ := hN0
  obtain ⟨a0R, ha0Rd⟩ : ∃ x : ℝ, x = min (sR / 2) ((1 - gp.q) / (4 * CR)) := ⟨_, rfl⟩
  have h1q : 0 < 1 - gp.q := by linarith [hgp.2.1]
  have ha0R : 0 < a0R := by
    rw [ha0Rd]
    exact lt_min (by positivity) (div_pos h1q (by positivity))
  obtain ⟨δ, hδd⟩ : ∃ x : ℝ, x = min (δjc / 2) (min δjL (min (a0L / 2) (min (Λ₀n / (2 * CR))
    (min (1 / (16 * Cs)) (min ρ₁ (min (1 / 2) (min (1 / max mT 1) (min (1 / max mR 1)
    (min (sT / 2) (min ((1 - lo.gp.q) / (4 * CT)) (a0R / 2))))))))))) := ⟨_, rfl⟩
  have hq1' : 0 < 1 - lo.gp.q := by linarith [hq01.2]
  have hmT1 : (1 : ℝ) ≤ max mT 1 := le_max_right _ _
  have hmR1 : (1 : ℝ) ≤ max mR 1 := le_max_right _ _
  have hδ0 : 0 < δ := by
    rw [hδd]
    refine lt_min (by positivity) (lt_min hδjL (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min hρ₁0 (lt_min (by norm_num)
      (lt_min (one_div_pos.2 (by linarith)) (lt_min (one_div_pos.2 (by linarith))
      (lt_min (by positivity) (lt_min (div_pos hq1' (by positivity))
      (by positivity)))))))))))
  have hδall : δ ≤ δ := le_rfl
  nth_rewrite 2 [hδd] at hδall
  simp only [le_min_iff] at hδall
  obtain ⟨dc, dL, da, dΛ, ds, dρ, dh, dmT, dmR, dsT, dq, daR⟩ := hδall
  filter_upwards [compare_rows (B := lo.Cq + 1) (C₁ := C₁) (Rs := Rs) (D₂ := lo.D₂) (δ := δ)
    (Rm := 2) (ε := τ / 200) (by linarith) (by linarith) (by linarith) hD₂ hδ0 (by norm_num)
    (div_pos hτ (by norm_num))] with M hM
  obtain ⟨hM1, hΛ, hJ2, hlast, hΛT, hrow⟩ := hM
  intro h hok
  let pr : CenPar := ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩
  change h.OK (lo.warm kt c H₂) pr e M at hok
  change h.μ {ω | ω ∈ h.warm ∧ h.RunGood (lo.out kt sl c cx H₂) pr M ω ∧
    ω ∉ h.CmpT (lo.out kt sl c cx H₂) pr e M} ≤ _
  -- the premises at this central evolution
  obtain ⟨rk, G⟩ := compare_geom (δ := δ) (C1 := C1) hok (show (1 : ℝ) < C₁ by linarith) hRs hC10
    hC₁ dh hM1 hΛ hJ2 hlast hΛT hrow
  rcases h.warm.eq_empty_or_nonempty with hw | ⟨ω₀, hω₀⟩
  · have : {ω | ω ∈ h.warm ∧ h.RunGood (lo.out kt sl c cx H₂) pr M ω ∧
        ω ∉ h.CmpT (lo.out kt sl c cx H₂) pr e M} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro ω ⟨w, -⟩
      rw [hw] at w
      exact w
    rw [this, measure_empty]
    exact zero_le
  have hmsC0 : ‖h.ms‖ ≤ lo.Cm := (G.entr ω₀ hω₀).1.2.2.1.1
  have hmsC : ‖h.ms‖ ≤ Cm := hmsC0.trans hCmle
  obtain ⟨Ng, hH⟩ := hok.hyps
  have hH0 : ∀ i, RunHyps (h.R.leg i) gp lo.aH Ng N0 AF lo.pow := hH
  have hHc : ∀ i, RunHyps (h.R.leg i) gp lo.aH Ng N0c AF lo.pow := fun i =>
    first_runHyps_mono (hH0 i) hN0c
  have hHL : ∀ i, RunHyps (h.R.leg i) gp lo.aH Ng N0L AF lo.pow := fun i =>
    first_runHyps_mono (hH0 i) hN0L
  have hHD : ∀ i, RunHyps (h.R.leg i) gp lo.aH Ng N0D AF lo.pow := fun i =>
    first_runHyps_mono (hH0 i) hN0D
  have hHR : ∀ i, RunHyps (h.R.leg i) gp lo.aH Ng N0R AF lo.pow := fun i =>
    first_runHyps_mono (hH0 i) hN0R
  have hHO : ∀ i, RunHyps (h.R.leg i) gp lo.aH Ng N0O AF lo.pow := fun i =>
    first_runHyps_mono (hH0 i) hN0O
  have hR := G.coh
  have hRJ : h.R.J = pr.J M + 1 := G.J
  have hγ0 := G.gam0
  have hγ1 := G.gam1
  have hγδ := G.gamδ
  have hγK : 1 / (h.R.leg 0).γ = h.K M := by rw [G.gam, one_div_one_div]
  have hγl : 1 / (h.R.leg 0).γ ≤ h.L := by rw [hγK]; exact G.KL
  have hbig : ∀ m : ℝ, 0 < m → δ ≤ 1 / m → m ≤ 1 / (h.R.leg 0).γ := by
    intro m hm hδm
    rw [le_one_div hm hγ0]
    exact hγδ.trans hδm
  have hmTK : mT ≤ h.K M := by
    rw [← hγK]
    exact (le_max_left _ _).trans (hbig _ (by linarith) dmT)
  have hmRK : mR ≤ 1 / (h.R.leg 0).γ :=
    (le_max_left _ _).trans (hbig _ (by linarith) dmR)
  have hvolγ : pVol h.L * (h.R.leg 0).γ ≤ cv := G.vol
  have hY : 0 < h.Y :=
    lt_of_lt_of_le (mul_pos hcq (by linarith : 0 < Real.log M)) hok.range.2.1
  have hms1 : (1 : ℝ) ≤ h.ms.im := by
    unfold CenHost.ms
    rw [Complex.div_ofReal_im]
    exact le_of_eq (div_self hY.ne').symm
  have hμ1 : h.μ h.warm ≤ 1 := by
    have : IsProbabilityMeasure (gridMeasure (ι := Site h.L) h.P) := by
      unfold gridMeasure stdGauss
      infer_instance
    exact prob_le_one (μ := gridMeasure (ι := Site h.L) h.P)
  have htw0 : 0 ≤ tN h.R 0 := chain_time_nonneg (h.R.leg 0).g (h.R.ret 0)
  obtain ⟨hm1, hm2⟩ := first_grow (tN h.R) h.R.J 2 le_rfl (by linarith [G.one]) G.step
  have hcut : ∀ i c' ω, c' < h.R.nc i → (runEst_cut h.R).comp i c' ω = h.R.comp i c' ω :=
    fun i c' ω hc' => ite_eq_left hc'
  have hent : ∀ (qin ε : ℝ) (K : ℕ → ℝ), 1 / 4 * lo.qg ≤ qin → cv ≤ ε →
      (∀ j, 1 / 4 * lo.Cent ≤ K j) → ∀ ω ∈ h.warm,
      EntranceLow (h.R.datAt ω 0 (h.R.ret 0)) (tN h.R 0) qin lo.Cent (Real.exp lo.Cent) Cm 1 h.ms
        lo.ρ₀ ε (lo.b / (1 / 4)) (1 / 4 * lo.B) lo.κm lo.κp h.G0 {0, 60} K ∧
      ∀ a, ‖(h.R.datAt ω 0 (h.R.ret 0)).ν a - h.ms‖ ≤ ε := by
    intro qin ε K hqin hε hK ω hω
    obtain ⟨⟨a1, a2, ⟨a3, a4, a5⟩, a6, a7, a8⟩, b⟩ := G.entr ω hω
    have hqg' : 0 ≤ 1 / 4 * lo.qg := by linarith
    have hε' : 1 / 4 * cv ≤ ε := by linarith
    exact ⟨⟨first_opNormLe_mono hqg' hqin a1, a2, ⟨a3.trans hCmle, a4, i9_empErr_mono a5 hε'⟩, a6,
      a7, fun j hj => (a8 j hj).trans (hK j)⟩, fun a => (b a).trans hε⟩
  -- the event of the comparisons at the returns
  have hsum0 : (∑ i ∈ Finset.range (pr.J M), (rk i : ℝ)) * (h.R.leg 0).γ ≤ δ := G.rk_sum
  have hsum1 : (∑ i ∈ Finset.Icc 1 h.R.J, 2 * (rk (i - 1) : ℝ)) * (h.R.leg 0).γ ≤ δjc := by
    have e1 : ∑ i ∈ Finset.Icc 1 (pr.J M + 1), (rk (i - 1) : ℝ) =
        ∑ i ∈ Finset.range (pr.J M + 1), (rk i : ℝ) := by
      rw [Finset.range_eq_Ico]
      refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => by
        rw [Nat.add_sub_cancel] : ∑ i ∈ Finset.Ico 0 (pr.J M + 1), (rk (i + 1 - 1) : ℝ) = _)
      rw [Finset.sum_Ico_add' (fun j => (rk (j - 1) : ℝ)) 0 (pr.J M + 1) 1]
      rfl
    rw [hRJ, ← Finset.mul_sum, e1, Finset.sum_range_succ, G.rk_zero _ le_rfl, Nat.cast_zero,
      add_zero, mul_assoc]
    linarith
  have hE1 := HC h.L h.n h.Ωs h.P h.R Ng h.cg h.G0 h.ms h.warm (fun i => 2 * (rk (i - 1) : ℝ))
    hR hHc (fun i ω => G.hop i ω) G.start G.first G.step G.last hγl (hvolγ.trans hcvcp)
    (fun i => by positivity) hsum1 G.cells G.warm
    (hent (1 / 32) e₀c (fun _ => H₂) (by linarith) hcvc (fun _ => by linarith))
  -- the event of the comparison along the track
  have hsum2 : (∑ i ∈ Finset.range (runEst_cut h.R).J, (rk i : ℝ)) * (h.R.leg 0).γ ≤ δjL := by
    change (∑ i ∈ Finset.range h.R.J, (rk i : ℝ)) * (h.R.leg 0).γ ≤ δjL
    rw [hRJ, Finset.sum_range_succ, G.rk_zero _ le_rfl, Nat.cast_zero, add_zero]
    exact hsum0.trans dL
  have hE2 := HL h.L h.n h.Ωs h.P (runEst_cut h.R) Ng (tN h.R 0) (tN h.R) rk h.cg h.G0 h.ms h.warm
    (1 / 4 * lo.qg) lo.Cent (Real.exp lo.Cent) {0, 60} (compare_cut_ok hR) hHL G.comp_meas
    (fun i ω => G.hop i ω) (fun _ => rfl) rfl G.first G.step G.start G.last hγl
    (hvolγ.trans hcvL) hsum2 (fun i => (G.rk_one i).trans (by linarith))
    (fun i c' ω hc' => by
      rw [hcut i c' ω hc']
      exact G.ord i c' ω hc')
    (fun i c' c'' ω hc' hc'' hne => G.sep i c' c'' ω hc' hc'' hne)
    (fun i c' ω hc' => by
      rw [hcut i c' ω hc']
      exact G.acc i c' ω hc')
    G.cells G.warm (by simp)
    (hent (1 / 4 * lo.qg) (1 / 8) (fun _ => 1 / 4 * lo.Cent) le_rfl hcv8 (fun _ => le_rfl))
  -- the events of the two error lines
  have hJL : (h.R.J : ℝ) + 1 ≤ h.L :=
    uniform_returns_le h.L C1 2 (tN h.R 0) (tN h.R) h.R.J (by linarith) htw0 G.first le_rfl G.step
      G.last
  have hL1 : (1 : ℝ) ≤ h.L := by linarith [G.L2]
  have hE3 := hDr h.L h.n h.Ωs h.P h.R Ng (uniform_legGrid h.R h.cg lo.κm lo.κp) h.warm hR hHD
    (hJL.trans (le_self_pow₀ hL1 two_ne_zero)) G.warm
  have hE4 := hMR h.L h.n h.Ωs h.P h.R Ng cv h.ms rk (compare_Gj h ρ₁ (2 * CT) rk) h.warm hR hHR
    (by rw [le_div_iff₀ hγ0]; exact hvolγ.trans hcvR')
    (fun i => uniform_jump_meas h.R hR gp lo.aH Ng N0R AF lo.pow hHR ρ₁ (2 * CT) rk i)
    (fun i ω hω => hω) G.warm (fun ω hω a => (G.entr ω hω).2 a)
  refine compare_four hE1 hE2 hE3 hE4 hμ1 (by linarith [G.L2]) (by linarith) (by linarith)
    (by linarith) (by linarith) fun ω hω => ?_
  obtain ⟨hω, hrun, hncmp⟩ := hω
  refine ⟨hω, ?_⟩
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨n1, n2, n3, n4⟩ := hn
  have hmem : pr.J M + 1 ∈ Finset.Icc 1 h.R.J := by
    rw [hRJ]
    exact Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  have hreach : h.Reach ω (pr.J M + 1) :=
    (hrun (pr.J M + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).1
  have hRet : ∀ i < h.R.J, RetGood h.R ω h.cg (tN h.R) α lo.gp.q H₂ H₂ k (fun _ => H₁) h.ms lo.ρ₀
      lo.κm (i + 1) := fun i hi =>
    (hrun (i + 1) (Finset.mem_Icc.2 ⟨by omega, show i + 1 ≤ pr.J M + 1 by omega⟩)).2
  have hστ : 2 * δ ≤ sT := by linarith
  have hgap : CT * (2 * δ) + lo.gp.q < 1 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 4 * CT)).1 dq
    linarith
  have hstep := fun (i : ℕ) (hi : i < h.R.J) =>
    compare_step G hH0 hκ ⟨hρ₁0, hρ₁κ⟩ hρ₁d hCm0 hτ hτ4 hα hαle hq01.1.le
      (max_le hC1D (max_le hC1T hC1κ)) hTR hmTK (show cv ≤ 1 by linarith) hστ hCT hgap dρ hms1
      hmsC ω hi (hRet i hi)
  have hjump : ∀ i < pr.J M, ω ∈ compare_Gj h ρ₁ (2 * CT) rk i := by
    intro i hi x₀ y₀ Rr hRr
    have h7 := ((hstep i (by omega)).2 hi).2.2.2.2.2.2.1 x₀ y₀ Rr hRr
    exact h7.trans (le_of_eq (by ring))
  have hEQ : EmpErr (h.dT pr M ω) h.ms lo.ρ₀ (e / 2) ∧
      OpNormLe (analyticQ (h.dT pr M ω).G (h.dT pr M ω).β) (3 / 32) := by
    by_contra hc
    refine n1 ⟨pr.J M + 1, hmem, hreach, fun i' h1 h2 => ?_, fun i' h1 h2 => ?_, hc⟩
    · have h3 := hRet (i' - 1) (by omega)
      rw [Nat.sub_add_cancel h1] at h3
      unfold RetGood at h3
      obtain ⟨⟨u1, u2, u3, -⟩, -, -⟩ := h3
      exact ⟨u1, u2, u3, fun c' hc' => absurd hc' (Nat.not_lt_zero c')⟩
    · have hi' : i' - 1 < pr.J M := by omega
      have h3 := (hstep (i' - 1) (by omega)).2 hi'
      rw [Nat.sub_add_cancel h1] at h3
      refine compare_transfer_mono hCT.le hCTC (mul_nonneg (by positivity) hγ0.le) hρ₁ρ
        (fun j _ => hterm j) hCjle (fun a => compare_mass_nonneg h.R ?_ ω a) h3
      rw [(hR.2.2.1 i').2.1]
      exact hγ0.le
  have hCmp : (h.R.legTrack (uniform_legGrid h.R h.cg lo.κm lo.κp) ω).CompareHyp e₀n
      (h.R.ret (pr.J M + 1) - h.R.ret 0) := by
    by_contra hc
    refine n2 ⟨pr.J M + 1, hmem, hreach, fun i' h1 h2 => ?_, hc⟩
    have h3 := hRet (i' - 1) (by omega)
    rw [Nat.sub_add_cancel h1] at h3
    unfold RetGood at h3
    obtain ⟨⟨u1, u2, u3, u4⟩, -, -⟩ := h3
    refine ⟨u1, u2, u3, fun c' hc' x => ?_⟩
    have e := hcut (i' - 1) c' ω hc'
    simp only [e]
    exact u4 c' hc' x
  -- the smallness rows of the stop
  have hNg : N0 ≤ Ng := (hH0 0).2.2.2.2.1.2.2.2.1
  have hNg5 : 5 ≤ Ng := hN05.trans hNg
  have hNgη : 4 / η₀n ≤ Ng := hN0η.trans hNg
  have hε0 : 0 ≤ Ng ^ (-(17 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hεinv : Ng ^ (-(17 : ℝ)) ≤ 1 / Ng := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hε5 : 1 / Ng ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hNg5
  have hεη : 1 / Ng ≤ η₀n / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have := (div_le_iff₀ hη₀n).1 hNgη
    linarith
  have h3ε : 3 * Ng ^ (-(17 : ℝ)) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have h2ε : 2 * Ng ^ (-(17 : ℝ)) ≤ η₀n / 2 := by linarith
  have hsqs : Real.sqrt (pVol h.L * (h.R.leg 0).γ) ≤ 1 / (16 * Cs) :=
    (Real.sqrt_le_left (by positivity)).2 (hvolγ.trans hcvs)
  have hsqη : Real.sqrt (pVol h.L * (h.R.leg 0).γ) ≤ η₀n / (4 * CM) :=
    (Real.sqrt_le_left (by positivity)).2 (hvolγ.trans hcvη)
  have hsqγ : Real.sqrt (h.R.leg 0).γ ≤ η₀n / (4 * CM) :=
    (Real.sqrt_le_sqrt (le_mul_of_one_le_left hγ0.le G.vol1)).trans hsqη
  have hηd : CM * (Real.sqrt (pVol h.L * (h.R.leg 0).γ) + Real.sqrt (h.R.leg 0).γ) ≤ η₀n / 2 := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hsqη hsqγ) hCM.le).trans (le_of_eq ?_)
    field_simp
    ring
  have hsq : Cs * Real.sqrt (pVol h.L * (h.R.leg 0).γ) ≤ 1 / 16 := by
    refine (mul_le_mul_of_nonneg_left hsqs hCs.le).trans (le_of_eq ?_)
    field_simp
  have hsr : Cs * δ ≤ 1 / 16 := by
    refine (mul_le_mul_of_nonneg_left ds hCs.le).trans (le_of_eq ?_)
    field_simp
  have hΛ' : 2 * CR * δ ≤ Λ₀n := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * CR)).1 dΛ
    linarith
  have hργ : 1 ≤ ρ₁ * (1 / (h.R.leg 0).γ) := by
    rw [mul_one_div, one_le_div hγ0]
    exact hγδ.trans dρ
  have h2γ : 2 ≤ 1 / (h.R.leg 0).γ := hbig 2 two_pos dh
  have hvol1 : pVol h.L ≤ 1 / (h.R.leg 0).γ := by
    rw [le_div_iff₀ hγ0]
    linarith
  have hRH : ∀ i < pr.J M, EmpErr (h.R.datAt ω i (h.R.ret (i + 1))) h.ms ρ₁ (1 / 4) →
      (uniform_legGrid h.R h.cg lo.κm lo.κp (h.R.ret (i + 1) - h.R.ret 0)).ReturnHyp
        ((h.R.legTrack (uniform_legGrid h.R h.cg lo.κm lo.κp) ω).pre (h.R.ret (i + 1) - h.R.ret 0))
        ((h.R.legTrack (uniform_legGrid h.R h.cg lo.κm lo.κp) ω).dat (h.R.ret (i + 1) - h.R.ret 0))
        (CR * (2 * (rk i : ℝ) * (h.R.leg 0).γ)) := by
    intro i hi hE
    have hiR : i < h.R.J := by omega
    have hTi : C1 * (1 + tN h.R 0) ≤ tN h.R (i + 1) :=
      G.first.trans (hm1 (i + 1) (by omega) (by omega))
    have hTiJ : tN h.R (i + 1) ≤ pVol h.L / 100 := by
      have h2 := hm2 (i + 1) h.R.J (by omega) (by omega) le_rfl
      have h3 := G.last
      have h4 := hm1 (i + 1) (by omega) (by omega)
      have h5 := G.one
      linarith
    have ha0i : ((rk i : ℝ) + 1) * (h.R.leg 0).γ ≤ a0R := (G.rk_one i).trans (by linarith)
    exact first_retStep gp lo.κm lo.κp ρ₁ (2 * lo.D₂) 1 Cm τ α H₂ H₂ ClogR CR sR mR C1
      (tN h.R 0) a0R k (fun _ => H₁) hStep h.R hR h.cg (tN h.R) rk h.ms lo.ρ₀ ω i hiR
      ((hHO i).2.1.2 ω) hγ0 hγ1 hmRK hvol1 G.L2 hργ G.start (max_le hC1D (max_le hC1R hC1κ)) hκp
      hτ hτ4 hα hαle hCR hq01.2 (by rw [ha0Rd]; exact min_le_left _ _)
      (by rw [ha0Rd]; exact min_le_right _ _) hms1 hmsC (fun _ => rfl) hTi hTiJ ha0i (G.hop i ω)
      (fun c' hc' => G.ord i c' ω hc') (fun c' c'' hc' hc'' hne => G.sep i c' c'' ω hc' hc'' hne)
      (fun c' hc' => G.acc i c' ω hc') (G.cells (i + 1)) (hRet i hiR).1 hE
  have hform : FormBounds (h.dT pr M ω) (h.cg (pr.J M + 1)) b' B' :=
    compare_stop G hH0 hAF0 hω hok.nodes.2.2 hreach hκ ⟨hρ₁0, hρ₁κ⟩ hCmle hcv8 hργ h2γ hε0 h3ε
      h2ε hη₀n.le he₀n.le hηd hCs.le hsq hsr hCR.le hΛ'
      (fun j hj => hOne h.L h.n h.Ωs h.R gp Ng lo.pow (uniform_legGrid h.R h.cg lo.κm lo.κp) ω j
        hR hHO rfl hj)
      hjump n3 n4 hCmp hRH hNC
  -- the low data at the last node
  have hcap : LogCapLe (h.dT pr M ω) (α * lastTime M) := by
    have h3 := hRet (pr.J M) (by omega)
    unfold RetGood at h3
    rw [G.lastT] at h3
    exact h3.1.1
  have h2c : 2 / c ≤ b' := by
    have h1 := (div_le_iff₀ hb').1 hcb
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hBc : B' ≤ c / 2 := by linarith
  have hlt : h.R.ret (pr.J M) ≤ h.R.ret (pr.J M + 1) := hR.1.monotone (Nat.le_succ _)
  have hcg : (h.cg (pr.J M + 1)).Comparable lo.κm lo.κp (ellOf (h.dT pr M ω)) := by
    rw [show ellOf (h.dT pr M ω) = Spatial.ellAt (1 / (h.R.leg 0).γ) (tN h.R (pr.J M + 1)) from
      uniform_ellOf_datAt h.R hR hγ0 hlt ω]
    exact G.cells (pr.J M + 1)
  have hmass : ∀ a, 0 ≤ (h.dT pr M ω).mass a := fun a =>
    compare_mass_nonneg h.R (by rw [(hR.2.2.1 (pr.J M)).2.1]; exact hγ0.le) ω a
  exact hncmp (compare_assemble hform hmass h2c hBc hc1 ((hstep (pr.J M) (by omega)).1) hEQ.1
    hEQ.2 hcap (show α ≤ 1 by linarith) (by linarith [compare_one_le_lastTime hM1]) hmsC0 hms1 hcg)

/-- one comparison on the prefix closes the stop and gives the comparison part of the low data at
`T^-` with accuracy `e/2`. The ceilings of `J₀, J₆₀` at `T^-` are those of the last leg
(`CenHost.LastLeg`, `CenHost.lowT_of_lastLeg`). -/
theorem inner_compare' (lo : LowPar) (hlo : lo.OK) : ForHosts' lo fun lo pr e M h =>
    h.μ {ω | ω ∈ h.warm ∧ (∀ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i →
        RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀ lo.κm
          i) ∧
      ¬ ((∀ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i) ∧ ω ∈ h.CmpT lo pr e M)} ≤ h.small := by
  have hL : InLow fun _ _ _ _ _ _ M => 1 ≤ lastTime M := InLow.of_order (compare_order
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hM => compare_one_le_lastTime hM))
  refine (InLow.and hL (InLow.and inLow_range (InLow.and (inner_firstContact lo hlo)
    (inner_cmpT lo hlo inner_compareStmt')))).mono fun kt sl c cx pr e M H h ok => ?_
  obtain ⟨hT, ⟨r1, -, r3, -, r5⟩, h1, h2⟩ := H
  have hV : (2 : ℝ) ≤ (h.L : ℝ) ^ 2 := by
    have hv := ok.vol.2
    have hV0 : (0 : ℝ) < (h.L : ℝ) ^ 2 := by
      have : 0 < h.L := Nat.pos_of_ne_zero (NeZero.ne _)
      positivity
    unfold pVol at hv
    linarith [Real.log_le_sub_one_of_pos hV0]
  refine (measure_mono (t := _ ∪ _) ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (h1 h ok) (h2 h ok)).trans (compare_small_add hV)))
  rintro ω ⟨w, g, n⟩
  by_cases hr : ∀ p ≤ pr.J M, h.LegIn p ω
  · obtain ⟨Ng, hN⟩ := ok.hyps
    have hre : ∀ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i := fun i hi => by
      have hi' := (Finset.mem_Icc.1 hi).2
      exact reach_of_first hlo ok.coh hN r1 r3 r5 (by rw [ok.comp.1]; exact hi')
        ((ok.coh.1.monotone hi').trans ok.nodes.2.2.le) fun p hp => hr p (by omega)
    exact Or.inr ⟨w, fun i hi => ⟨hre i hi, g i hi (hre i hi)⟩, fun hc => n ⟨hre, hc⟩⟩
  · exact Or.inl ⟨w, hr⟩

end Anderson2D.Inner

end

end
