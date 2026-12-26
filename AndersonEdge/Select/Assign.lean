module

public import AndersonEdge.Select.Cost
public import AndersonEdge.Select.Tests
public import Anderson2D.Assign.RunDraw

/-!
# One assignment for all masks

§32.3 [sub:admission-4]: one assigned endpoint, one metric and two blocks for each location and
stage, fixed before a mask is selected, on which every state of every primary square passes its
tests.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign

noncomputable section

namespace AndersonEdge

variable {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] {Ωs : Fin (n + 1) → Type}
  [∀ i, MeasurableSpace (Ωs i)] {κ : Type}

/-- The output of §32.3 [sub:admission-4] with the property `W a` of the square of the tile `a`: one
register with the threshold `Hact` and the clip levels `θ j`, functions of the past of `s_w`, and an
event of probability one on which every state of every square has its property. -/
structure RegRun (F : Fr n) (Hact : ℝ) (θ : ℕ → ℝ) (W : Tl k → HistProp np n)
    (P : ∀ i, Measure (Ωs i)) [∀ i, IsProbabilityMeasure (P i)] (cH : ℕ → Site L → κ)
    (cP : ℕ → Tl k → Site np → κ) (R : Reg L k np n (GridSpace (Site L) n Ωs) κ)
    (Aw : Set (GridSpace (Site L) n Ωs)) : Prop where
  /-- The rule of the register. -/
  rule : RegRule F Hact θ natD R
  /-- The cells. -/
  cells : ∀ j, R.cell j = cH j ∧ ∀ a s, (R.sq a s).cell j = cP j a
  /-- The common metrics and the two blocks are functions of the past of their join. -/
  adapted : ∀ j ≤ F.N, (∀ i, Measurable[gridPast (F.k j)] fun ω => R.V j ω i) ∧
    ∀ b i, Measurable[gridPast (F.k j)] fun ω => R.Φ b j ω i
  /-- The assigned draws of the past are functions of the past. -/
  draws : ∀ i : Fin n, (i : ℕ) < F.k F.N → Measurable[gridPast (F.k F.N)] fun ω => R.G ω i
  /-- The event of a completed assignment. -/
  event : MeasurableSet[gridPast (F.k F.N)] Aw ∧ gridMeasure P Aw = 1
  /-- Every state of every square passes all its tests. -/
  pass : ∀ ω ∈ Aw, ∀ a s, W a κ (R.hs ω a s) F.N

/-! ### The assigned state on the grid space -/

/-- The cells of a table with the rule match. -/
private theorem assign_cells {F : Fr n} {Hact : ℝ} {θ : ℕ → ℝ} {cH : ℕ → Site L → κ}
    {cP : ℕ → Tl k → Site np → κ} {𝒯 : RegTab L k np n κ} (h𝒯 : 𝒯.OK F Hact θ cH cP) (j : ℕ) :
    CellMatch L k np (cH j) (cP j) := by
  have h := (h𝒯.rule Unit (fun _ => 0) (fun _ => 0) (fun _ => 0) fun _ _ _ _ _ => by
    simp only [Pi.zero_apply]).cells j fun _ => ∅
  simpa only [RegTab.reg] using h

omit [NeZero k] in
/-- The assigned value of a position is a function of the past of the join of its stage, §32.3
[sub:admission-4]. -/
private theorem assign_value {F : Fr n} (hm : StrictMono F.k) {p₀ : ℝ}
    {B : Fin (F.N + 1) → Tl k → Set (SelSt L k np n F.N)}
    {Z : SelIn L k np n F.N → SelSt L k np n F.N} (hZ : SelRun F p₀ B Z)
    {ξ : GridSpace (Site L) n Ωs → SelIn L k np n F.N}
    (hξ : ∀ s, Measurable[gridPast (F.k s.1)] fun ω => ξ ω s) (s : Fin (F.N + 1) × Run_Pos k Empty)
    {j : ℕ} (hs : (s.1 : ℕ) ≤ j) : Measurable[gridPast (F.k j)] fun ω => Z (ξ ω) s := by
  have h1 : @Measurable _ _ (gridPast (F.k j)) (⨆ s', ⨆ _ : run_rk s' ≤ run_rk s,
      MeasurableSpace.comap (fun x : SelIn L k np n F.N => x s') inferInstance) ξ := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_iSup]
    refine iSup_le fun s' => ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hs' => ?_
    rw [MeasurableSpace.comap_comp]
    have h2 : s'.1 ≤ s.1 := by
      rcases hs'.lt_or_eq with h | h
      · exact run_rk_stage h
      · rw [run_rk_inj h]
    have h3 : (s'.1 : ℕ) ≤ j := le_trans h2 hs
    exact ((hξ s').mono (gridPast_mono (hm.monotone h3)) le_rfl).comap_le
  exact (hZ.adapted s).comp h1

/-- The assigned draws of the host and of the squares before the join `j` are functions of the
past of this join. -/
private theorem assign_draws {F : Fr n} (hm : StrictMono F.k) {p₀ : ℝ}
    {B : Fin (F.N + 1) → Tl k → Set (SelSt L k np n F.N)}
    {Z : SelIn L k np n F.N → SelSt L k np n F.N} (hZ : SelRun F p₀ B Z)
    {ξ : GridSpace (Site L) n Ωs → SelIn L k np n F.N}
    (hξ : ∀ s, Measurable[gridPast (F.k s.1)] fun ω => ξ ω s) {j : ℕ} {i : Fin n}
    (hi : (i : ℕ) < F.k j) :
    (Measurable[gridPast (F.k j)] fun ω => run_gG F (Z (ξ ω)) i) ∧
      ∀ a : Tl k, Measurable[gridPast (F.k j)] fun ω => run_rd F (Z (ξ ω)) (Sum.inl a) i := by
  have h := fun p => assign_value hm hZ hξ (run_stg F i, p) (run_stg_le hm hi)
  constructor
  · refine @Measurable.of_eval _ _ _ (gridPast (F.k j)) _ _ fun x => ?_
    exact (measurable_pi_apply _).comp (measurable_fst.comp (h (Sum.inl (Sum.inl (run_tile k x)))))
  · intro a
    refine @Measurable.of_eval _ _ _ (gridPast (F.k j)) _ _ fun y => ?_
    exact (measurable_pi_apply _).comp (measurable_fst.comp
      (h (run_src L k np n (Sum.inl a) (i, y)).1))

omit [NeZero L] in
/-- A native draw before the join `j` is a function of the past of this join. -/
private theorem assign_native {m : ℕ} {i : Fin n} (hi : (i : ℕ) < m) :
    Measurable[gridPast m] fun ω : GridSpace (Site L) n Ωs => natD ω i :=
  (comap_measurable _).mono (le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl)) le_rfl

omit [∀ i, MeasurableSpace (Ωs i)] in
/-- Before `s_w` native minus assigned is the displacement of the assigned state. -/
private theorem assign_disp {F : Fr n} {p₀ : ℝ}
    {B : Fin (F.N + 1) → Tl k → Set (SelSt L k np n F.N)}
    {Z : SelIn L k np n F.N → SelSt L k np n F.N} (hZ : SelRun F p₀ B Z)
    {ξ : GridSpace (Site L) n Ωs → SelIn L k np n F.N}
    (hnat : ∀ ω (i : Fin n) (x : Site L), (i : ℕ) < F.k F.N →
      (ξ ω (run_stg F i, Sum.inl (Sum.inl (run_tile k x)))).1 (i, Sum.inl x) = ω.2.1 i x)
    (ω : GridSpace (Site L) n Ωs) {i : Fin n} (hi : (i : ℕ) < F.k F.N) (x : Site L) :
    natD ω i x - run_gG F (Z (ξ ω)) i x = run_gD F (Z (ξ ω)) i x := by
  have h1 := hZ.nat (ξ ω) (run_stg F i, Sum.inl (Sum.inl (run_tile k x))) (i, Sum.inl x)
  rw [hnat ω i x hi] at h1
  unfold run_gG run_gD
  linarith

/-! ### The statements -/

/-- The register read along an assignment of the positions, §32.3 [sub:admission-4]: on the grid
space the assigned state gives the draws, the table gives the metrics and the blocks, and both are
functions of the past. -/
theorem reg_of_choice [Finite κ] (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k)
    {F : Fr n} {cY : ℝ} (hF : F.OK cY) {Hact : ℝ} {θ : ℕ → ℝ} {cH : ℕ → Site L → κ}
    {cP : ℕ → Tl k → Site np → κ} {𝒯 : RegTab L k np n κ} (h𝒯 : 𝒯.OK F Hact θ cH cP) {p₀ : ℝ}
    {B : Fin (F.N + 1) → Tl k → Set (SelSt L k np n F.N)}
    {Z : SelIn L k np n F.N → SelSt L k np n F.N} (hZ : SelRun F p₀ B Z)
    {ξ : GridSpace (Site L) n Ωs → SelIn L k np n F.N}
    (hξ : ∀ s, Measurable[gridPast (F.k s.1)] fun ω => ξ ω s)
    (hnat : ∀ ω (i : Fin n) (x : Site L), (i : ℕ) < F.k F.N →
      (ξ ω (run_stg F i, Sum.inl (Sum.inl (run_tile k x)))).1 (i, Sum.inl x) = ω.2.1 i x) :
    ∃ R : Reg L k np n (GridSpace (Site L) n Ωs) κ, RegRule F Hact θ natD R ∧
      (∀ j, R.cell j = cH j ∧ ∀ a s, (R.sq a s).cell j = cP j a) ∧
      (∀ j ≤ F.N, (∀ i, Measurable[gridPast (F.k j)] fun ω => R.V j ω i) ∧
        ∀ b i, Measurable[gridPast (F.k j)] fun ω => R.Φ b j ω i) ∧
      (∀ i : Fin n, (i : ℕ) < F.k F.N → Measurable[gridPast (F.k F.N)] fun ω => R.G ω i) ∧
      (∀ ω, ∀ j ≤ F.N, ∀ a, tcost L k (R.dv F natD ω j) a =
        tcost L k (F.stEnd j (run_gD F (Z (ξ ω)))) a) ∧
      ∀ ω a s, (R.hs ω a s).Agree F ((stReg 𝒯 F cH cP).hs (Z (ξ ω)) a s) := by
  have hm : StrictMono F.k := hF.2.2.2.2.1
  have hle : ∀ {j}, j ≤ F.N → F.k j ≤ F.k F.N := fun h => hm.monotone h
  have hC : (⟨F, cH, cP, Empty.elim, Hact⟩ : Run_Cfg L k np n κ Empty).OK :=
    ⟨hk, hkL, hnp, hm, assign_cells h𝒯⟩
  -- the blocks at the native displacement are those at the displacement of the state
  have hcau := fun ω => h𝒯.causal F.N (fun a => run_rd F (Z (ξ ω)) (Sum.inl a))
    (fun a => run_rd F (Z (ξ ω)) (Sum.inl a))
    (fun i x => natD ω i x - run_gG F (Z (ξ ω)) i x) (run_gD F (Z (ξ ω))) (fun _ _ _ => rfl)
    fun i hi => funext fun x => assign_disp hZ hnat ω hi x
  refine ⟨𝒯.reg cH cP natD (fun ω => run_gG F (Z (ξ ω)))
    fun ω a => run_rd F (Z (ξ ω)) (Sum.inl a), ?_, fun j => ⟨rfl, fun _ _ => rfl⟩, fun j hj => ?_,
    fun i hi => (assign_draws hm hZ hξ hi).1, fun ω j hj a => ?_, fun ω a s => ?_⟩
  · exact h𝒯.rule _ _ _ _ fun ω a i x hx => run_rd_emb hC (Z (ξ ω)) a i x hx
  · have h := table_adapted h𝒯 (gridPast (F.k j)) natD (fun ω => run_gG F (Z (ξ ω)))
      (fun ω a => run_rd F (Z (ξ ω)) (Sum.inl a)) j
      (fun a i hi => (assign_draws hm hZ hξ hi).2 a)
      fun i hi => ⟨assign_native hi, (assign_draws hm hZ hξ hi).1⟩
    exact ⟨h.1, h.2.1⟩
  · have h : ∀ x, F.stEnd j (natD ω) x - F.stEnd j (run_gG F (Z (ξ ω))) x =
        F.stEnd j (run_gD F (Z (ξ ω))) x := fun x =>
      (run_stEnd_sub F j (natD ω) (run_gG F (Z (ξ ω))) x).symm.trans
        (run_stEnd_congr F j fun i _ hi => assign_disp hZ hnat ω (hi.trans_le (hle hj)) x)
    unfold tcost Reg.dv
    simp only [RegTab.reg, h]
  · refine ⟨fun _ _ => ?_, fun j hj => ?_, fun j hj => ?_, fun _ _ => ?_⟩
    · simp only [Reg.hs, frz, stReg, RegTab.reg]
    · simp only [Reg.hs, frz, stReg, RegTab.reg, add_sub_cancel_left, (hcau ω j hj).1 a s]
    · simp only [Reg.hs, frz, stReg, RegTab.reg, add_sub_cancel_left, (hcau ω j hj).1 a s]
    · simp only [Reg.hs, stReg, RegTab.reg]

/-- **The assignment of §32.3 [sub:admission-4]**, for every threshold `Hact ≥ 0`, all clip levels
`θ j`, the forbidden mass `9e^{−H/2^{19}} ≤ 1/2` and local runs of Proposition 19 [pr:warm] with
failure at most `r`, `2⁹r ≤ e^{−H}`. The draws, the metrics, the blocks and the charges have no mask
as an argument, and the charge of each position has the conditional moment of §32.4
[sub:admission-5]. -/
theorem select_run [Fintype κ] (hk : 4 ≤ k) (hkL : 2 * k ≤ L) (hnp : np = 6 * Host.tileLen L k)
    (F : Fr n) (hF : F.OK (1 / 8)) (P : ∀ i, Measure (Ωs i)) [∀ i, IsProbabilityMeasure (P i)]
    (hS : SeedRich F Ωs P) (cH : ℕ → Site L → κ) (cP : ℕ → Tl k → Site np → κ)
    (hcell : ∀ j, CellMatch L k np (cH j) (cP j)) (W : Tl k → HistProp np n)
    (hW : ∀ a, PastProp F (W a)) (Hact : ℝ) (hact : 0 ≤ Hact) (θ : ℕ → ℝ) (H r : ℝ)
    (hH : 9 * Real.exp (-H / 2 ^ 19) ≤ 1 / 2) (hr : 0 ≤ r) (hrH : 2 ^ 9 * r ≤ Real.exp (-H))
    (hrun : ∀ (a : Tl k) (Cc : ℝ), LocalRun np F Cc r (W a)) :
    ∃ (R : Reg L k np n (GridSpace (Site L) n Ωs) κ) (Aw : Set (GridSpace (Site L) n Ωs)),
      RegRun F Hact θ W P cH cP R Aw ∧
      ∃ e : Fin ((F.N + 1) * (k * k)) ≃ Fin (F.N + 1) × Tl k, PosMoment (gridMeasure P)
        (fun i ω => posPart Hact (tcost L k (R.dv F natD ω (e i).1) (e i).2)) (epsM H Hact) := by
  have hkL' : k ≤ L := by omega
  have hm : StrictMono F.k := hF.2.2.2.2.1
  have hH0 : 0 < H := by
    by_contra h0
    have h1 : (1 : ℝ) ≤ Real.exp (-H / 2 ^ 19) := Real.one_le_exp (by
      have := not_lt.1 h0
      exact div_nonneg (by linarith) (by norm_num))
    linarith
  have hr1 : r < 1 := by
    have : Real.exp (-H) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  obtain ⟨𝒯, h𝒯⟩ := table_exists hk hkL' hnp F hm cH cP hcell Hact θ
  obtain ⟨B, hB, hBW⟩ := reg_tests hk hkL' hnp hF hcell h𝒯 ⟨hr, hr1⟩ hrH hW hrun
  obtain ⟨Z, hZ⟩ := sel_exists hk hH hB
  obtain ⟨ξ, hξ, hξm, hξn⟩ := run_draw (I := Empty) (L := L) (k := k) (np := np) F hm P hS
  obtain ⟨R, h1, h2, h3, h4, h5, h6⟩ := reg_of_choice hk hkL' hnp hF h𝒯 hZ hξm hξn
  have hae : ∀ᵐ x ∂run_law L k np n Empty F.N,
      ∀ a s, W a κ ((stReg 𝒯 F cH cP).hs (Z x) a s) F.N := by
    filter_upwards [hZ.dom _ hBW, hZ.pass] with x q1 q2 using q1 q2
  -- a measurable null set contains the exceptions
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  have hξp : @Measurable _ _ (gridPast (F.k F.N)) _ ξ :=
    @Measurable.of_eval _ _ _ (gridPast (F.k F.N)) _ _ fun s =>
      (hξm s).mono (gridPast_mono (hm.monotone (Nat.lt_succ_iff.1 s.1.isLt))) le_rfl
  have hprob := run_grid_prob (ι := Site L) P
  refine ⟨R, ξ ⁻¹' Sᶜ, ⟨h1, h2, h3, h4, ⟨hξp hS2.compl, ?_⟩, fun ω hω a s => ?_⟩, ?_⟩
  · rw [Set.preimage_compl, prob_compl_eq_one_iff (hξ.measurable hS2),
      hξ.measure_preimage hS2.nullMeasurableSet, hS3]
  · have h8 := h6 ω a s
    refine hW a κ ((stReg 𝒯 F cH cP).hs (Z (ξ ω)) a s) _ ⟨fun j hj => (h8.cell j hj).symm,
      fun j hj => (h8.V j hj).symm, fun j hj => (h8.Φ j hj).symm, fun i hi => (h8.G i hi).symm⟩ ?_
    by_contra h0
    exact hω (hS1 fun h7 => h0 (h7 a s))
  · obtain ⟨e, he⟩ := sel_posMoment hk hm hF.1 hact hZ (gridMeasure P) hξ
    refine ⟨e, ?_⟩
    have h7 : (fun i ω => stCost F Hact (Z (ξ ω)) (e i).1 (e i).2) =
        fun (i : Fin ((F.N + 1) * (k * k))) ω =>
          posPart Hact (tcost L k (R.dv F natD ω (e i).1) (e i).2) := by
      funext i ω
      unfold stCost
      rw [h5 ω (e i).1 (Nat.lt_succ_iff.1 (e i).1.isLt)]
    rwa [h7] at he

end AndersonEdge
