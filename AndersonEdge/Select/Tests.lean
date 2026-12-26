module

public import AndersonEdge.Select.Admit
public import AndersonEdge.Select.Step
public import AndersonEdge.Glue.Frame
public import Anderson2D.Assign.RunRead

/-!
# The tests of a register

§32.3 [sub:admission-4]: for every primary square all its states are combined into one test of each
stage. The tests are fixed by the past at the start of the stage and fail with probability at most
`e^{−H_rej}`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Stage Anderson2D.Assign

noncomputable section

namespace AndersonEdge

variable {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ : Type}

/-- The draws of the square of `a` and of the host, and the displacement, read from a state; the
register of a table at this state, §32.3 [sub:admission-4]. -/
def stReg (𝒯 : RegTab L k np n κ) (F : Fr n) (cH : ℕ → Site L → κ)
    (cP : ℕ → Tl k → Site np → κ) : Reg L k np n (SelSt L k np n F.N) κ :=
  𝒯.reg cH cP (fun z i x => run_gG F z i x + run_gD F z i x) (fun z => run_gG F z)
    fun z a => run_rd F z (Sum.inl a)

/-! ### Histories and their truncations -/

/-- The history before a correction reads the past of a later stage `j` and the draws of the stage
`j`. -/
private theorem tests_cb {l : ℕ} (F : Fr n) (hm : StrictMono F.k) {i j : ℕ} (hij : i ≤ j)
    {q q' : Run_HS l n κ} (hp : run_past F j q = run_past F j q')
    (hg : ∀ t : Fin n, F.lo j ≤ t → (t : ℕ) < F.k j → q.2 t = q'.2 t) :
    run_cb F i q = run_cb F i q' := by
  refine Prod.ext (funext fun i' => ?_) (funext fun t => ?_)
  · simp only [run_cb]
    split_ifs with h
    · simpa only [run_past, h.trans_le hij, ite_true] using congrFun (congrArg Prod.fst hp) i'
    · rfl
  · simp only [run_cb]
    split_ifs with h
    · by_cases h1 : (t : ℕ) < F.lo j
      · simpa only [run_past, h1, ite_true] using congrFun (congrArg Prod.snd hp) t
      · exact hg t (not_lt.1 h1) (h.trans_le (hm.monotone hij))
    · rfl

/-- The past of a stage with new draws reads these draws in the stage only. -/
private theorem tests_nxt {l : ℕ} (F : Fr n) (j : ℕ) (q : Run_HS l n κ)
    {g g' : Fin n → Site l → ℝ}
    (h : ∀ t : Fin n, F.lo j ≤ t → (t : ℕ) < F.k j → g t = g' t) :
    run_nxt F j q g = run_nxt F j q g' := by
  refine Prod.ext (by simp only [run_nxt]) (funext fun t => ?_)
  simp only [run_nxt]
  split_ifs with h1 h2
  · rfl
  · exact h t (not_lt.1 h1) h2
  · rfl

/-- A history truncated after the last join agrees with the full one in the past of `s_w`. -/
private theorem tests_agree {l : ℕ} [NeZero l] (F : Fr n) (cell : ℕ → Site l → κ)
    (q : Run_HS l n κ) :
    (run_hist cell (run_past F (F.N + 1) q)).Agree F (run_hist cell q) := by
  have e : ∀ j ≤ F.N, (run_past F (F.N + 1) q).1 j = q.1 j := fun j hj => by
    simp only [run_past]
    exact ite_eq_left (Nat.lt_succ_of_le hj)
  refine ⟨fun _ _ => by simp only [run_hist], fun j hj => ?_, fun j hj => ?_, fun i hi => ?_⟩
  · funext c
    simp only [run_hist, e j hj]
  · funext c
    simp only [run_hist, e j hj]
  · simp only [run_hist, run_past]
    exact ite_eq_left (show (i : ℕ) < F.lo (F.N + 1) from hi)

/-! ### The geometry of a square -/

/-- The state before the join `j` of any history of a square has the mesh `β_jY/𝔪`. -/
private theorem tests_mesh {l : ℕ} [NeZero l] (F : Fr n) (h : Hist l n κ) (j : ℕ) :
    (h.pre F j).h = F.bet j * F.m.im / F.𝔪 := by
  unfold Hist.pre Anderson2D.Stage.stagePre' Anderson2D.Stage.stagePreE
    Anderson2D.Stage.stagePreOfE Anderson2D.Stage.baseData RespData.h
  dsimp only
  unfold Fr.bet
  rw [div_div_eq_mul_div, div_one]
  ring

/-- A cell geometry for one constant is one for every larger constant. -/
private theorem tests_geom_mono {l : ℕ} [NeZero l] {d : RespData l} {cell : Site l → κ}
    {C C' : ℝ} (h : CellGeom d cell C) (hC : C ≤ C') : CellGeom d cell C' := by
  unfold CellGeom at h ⊢
  refine ⟨fun x z hxz => (h.1 x z hxz).trans
    (div_le_div_of_nonneg_right hC (Real.sqrt_nonneg _)), fun x₀ t ht => ?_⟩
  exact (h.2 x₀ t ht).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))

/-- One constant of the cell geometry serves all joins through `N`, all histories of a square and
all cells. -/
private theorem tests_geom {cY : ℝ} {F : Fr n} (hF : F.OK cY) :
    ∃ Cc : ℝ, ∀ j ≤ F.N, ∀ (h : Hist np n κ) (cell : Site np → κ),
      CellGeom (h.pre F j) cell Cc := by
  have hY : 0 < F.m.im := hF.2.2.1.trans_le hF.2.2.2.1
  have h𝔪 : 0 < F.𝔪 := lt_of_lt_of_le one_pos hF.1
  have hpos : ∀ j, 0 < F.bet j * F.m.im / F.𝔪 := fun j => by
    unfold Fr.bet remVar
    positivity
  choose Cc hCc hgeo using fun j => cell_geom_any np (F.bet j * F.m.im / F.𝔪) (hpos j)
  refine ⟨∑ j ∈ Finset.range (F.N + 1), Cc j, fun j hj h cell => ?_⟩
  refine tests_geom_mono (hgeo j _ κ cell (tests_mesh F h j)) ?_
  exact Finset.single_le_sum (fun i _ => (hCc i).le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

/-! ### The history of a square in a state -/

/-- The history of a square in one state of the register is made of its blocks in the table and of
its draws, §32.3 [sub:admission-4]. -/
private theorem tests_hs (𝒯 : RegTab L k np n κ) (F : Fr n) (cH : ℕ → Site L → κ)
    (cP : ℕ → Tl k → Site np → κ) (z : SelSt L k np n F.N) (a : Tl k) (s : Bits) :
    (stReg 𝒯 F cH cP).hs z a s = run_hist (fun j => cP j a)
      (𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s, run_rd F z (Sum.inl a)) := by
  unfold stReg RegTab.reg Reg.hs run_hist frz
  simp only [add_sub_cancel_left]

/-- The register of a table at a state satisfies the rule of §32.3 [sub:admission-4]. -/
private theorem tests_rule (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k) {F : Fr n}
    (hm : StrictMono F.k) {Hact : ℝ} {θ : ℕ → ℝ} {cH : ℕ → Site L → κ}
    {cP : ℕ → Tl k → Site np → κ} (hcell : ∀ j, CellMatch L k np (cH j) (cP j))
    {𝒯 : RegTab L k np n κ} (h𝒯 : 𝒯.OK F Hact θ cH cP) :
    RegRule F Hact θ (fun z i x => run_gG F z i x + run_gD F z i x) (stReg 𝒯 F cH cP) := by
  have hC : (⟨F, cH, cP, Empty.elim, Hact⟩ : Run_Cfg L k np n κ Empty).OK :=
    ⟨hk, hkL, hnp, hm, hcell⟩
  exact h𝒯.rule _ _ _ _ fun z a i x hx => run_rd_emb hC z a i x hx

/-- The blocks of a square in a state of the register are allowed at every join. -/
private theorem tests_allowed (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k)
    {F : Fr n} {cY : ℝ} (hF : F.OK cY) {Hact : ℝ} {θ : ℕ → ℝ} {cH : ℕ → Site L → κ}
    {cP : ℕ → Tl k → Site np → κ} (hcell : ∀ j, CellMatch L k np (cH j) (cP j))
    {𝒯 : RegTab L k np n κ} (h𝒯 : 𝒯.OK F Hact θ cH cP) (z : SelSt L k np n F.N) (a : Tl k)
    (s : Bits) (j : ℕ) :
    run_allowed F (fun j => cP j a) j
      (𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s, run_rd F z (Sum.inl a))
      (𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s j) := by
  have h1 := reg_allowed hk hkL hnp hF.2.1 (tests_rule hk hkL hnp hF.2.2.2.2.1 hcell h𝒯) z a s j
  rw [tests_hs] at h1
  unfold StageCorr'.AllowedAt' at h1
  unfold run_allowed
  intro q
  have h2 := h1 q
  simp only [stReg, RegTab.reg, add_sub_cancel_left] at h2
  exact h2

/-- The blocks of the table and the draws of a square are measurable in the state. -/
private theorem tests_meas {F : Fr n} {Hact : ℝ} {θ : ℕ → ℝ} {cH : ℕ → Site L → κ}
    {cP : ℕ → Tl k → Site np → κ} {𝒯 : RegTab L k np n κ} (h𝒯 : 𝒯.OK F Hact θ cH cP)
    (a : Tl k) (s : Bits) :
    Measurable fun z : SelSt L k np n F.N =>
      ((𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s,
        run_rd F z (Sum.inl a)) : Run_HS np n κ) := by
  have h : Measurable fun z : SelSt L k np n F.N =>
      ((fun a => run_rd F z (Sum.inl a), run_gD F z) :
        (Tl k → Fin n → Site np → ℝ) × (Fin n → Site L → ℝ)) :=
    (Measurable.of_eval fun a => run_rd_meas F (Sum.inl a)).prodMk (run_gD_meas F)
  refine (Measurable.of_eval fun j => ?_).prodMk (run_rd_meas F (Sum.inl a))
  exact ((h𝒯.meas j).1 a s).comp h

/-- Before the stage `j` the draws of the squares and the displacement read the positions of the
earlier stages. -/
private theorem tests_early {F : Fr n} (hm : StrictMono F.k) {j : ℕ} {z z' : SelSt L k np n F.N}
    (h : ∀ t, (t.1 : ℕ) < j → z t = z' t) {i : Fin n} (hi : (i : ℕ) < F.lo j) :
    (∀ a : Tl k, run_rd F z (Sum.inl a) i = run_rd F z' (Sum.inl a) i) ∧
      run_gD F z i = run_gD F z' i := by
  refine ⟨fun a => run_rd_congr F fun y => ?_, funext fun x => ?_⟩
  · rw [h _ (run_stg_lt hm hi)]
  · simp only [run_gD, h (run_stg F i, Sum.inl (Sum.inl (run_tile k x))) (run_stg_lt hm hi)]

/-- The past of the stage `j` of a square in a state reads the positions of the earlier stages. -/
private theorem tests_past {F : Fr n} {Hact : ℝ} {θ : ℕ → ℝ} {cH : ℕ → Site L → κ}
    {cP : ℕ → Tl k → Site np → κ} {𝒯 : RegTab L k np n κ} (h𝒯 : 𝒯.OK F Hact θ cH cP)
    (hm : StrictMono F.k) (a : Tl k) (s : Bits) {j : ℕ} {z z' : SelSt L k np n F.N}
    (h : ∀ t, (t.1 : ℕ) < j → z t = z' t) :
    run_past F j
        (𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s, run_rd F z (Sum.inl a)) =
      run_past F j
        (𝒯.bk (fun a => run_rd F z' (Sum.inl a)) (run_gD F z') a s, run_rd F z' (Sum.inl a)) := by
  have hbk : ∀ i < j, 𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s i =
      𝒯.bk (fun a => run_rd F z' (Sum.inl a)) (run_gD F z') a s i := by
    intro i hi
    cases j with
    | zero => exact absurd hi (Nat.not_lt_zero _)
    | succ j =>
      exact (h𝒯.causal j _ _ _ _ (fun a t ht => (tests_early hm h (i := t) ht).1 a)
        (fun t ht => (tests_early hm h (i := t) ht).2) i (Nat.lt_succ_iff.1 hi)).1 a s
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [run_past]
    split_ifs with hi
    · exact hbk i hi
    · rfl
  · simp only [run_past]
    split_ifs with hi
    · exact (tests_early hm h hi).1 a
    · rfl

/-- A state spliced at the stage `j` has the history of the past of `w` continued by the draws of
`z` in the stage `j`. -/
private theorem tests_splice {F : Fr n} {Hact : ℝ} {θ : ℕ → ℝ} {cH : ℕ → Site L → κ}
    {cP : ℕ → Tl k → Site np → κ} {𝒯 : RegTab L k np n κ} (h𝒯 : 𝒯.OK F Hact θ cH cP)
    (hm : StrictMono F.k) (a : Tl k) (s : Bits) {j : ℕ} (hj : j ≤ F.N)
    (w z : SelSt L k np n F.N) :
    run_cb F j (𝒯.bk (fun a => run_rd F (spliceSt j w z) (Sum.inl a))
        (run_gD F (spliceSt j w z)) a s, run_rd F (spliceSt j w z) (Sum.inl a)) =
      run_nxt F j (run_past F j
          (𝒯.bk (fun a => run_rd F w (Sum.inl a)) (run_gD F w) a s, run_rd F w (Sum.inl a)))
        (run_rd F z (Sum.inl a)) := by
  rw [← run_nxt_past F hm j,
    tests_past h𝒯 hm a s (j := j) (z := spliceSt j w z) (z' := w) fun t ht => ite_eq_left ht]
  refine tests_nxt F j _ fun i hi _ => run_rd_congr F fun y => ?_
  exact congrArg Prod.fst (ite_eq_right (not_lt.2 (run_stg_ge hm hj hi)))

/-! ### The statements -/

/-- Under the reference law each state of a square is one adapted family of corrections: before the
join `j` of a state the draws of the stage are independent standard Gaussians, and the blocks are
allowed, §32.3 [sub:admission-4]. -/
theorem state_law [Finite κ] (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k) {F : Fr n}
    {cY : ℝ} (hF : F.OK cY) {Hact : ℝ} {θ : ℕ → ℝ} {cH : ℕ → Site L → κ}
    {cP : ℕ → Tl k → Site np → κ} (hcell : ∀ j, CellMatch L k np (cH j) (cP j))
    {𝒯 : RegTab L k np n κ} (h𝒯 : 𝒯.OK F Hact θ cH cP) (a : Tl k) (s : Bits) :
    Run_Fam F (fun j => cP j a) fun j => (run_ref L k np n Empty F.N).map fun z =>
      run_past F j (𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s,
        run_rd F z (Sum.inl a)) := by
  have hm : StrictMono F.k := hF.2.2.2.2.1
  have := run_std_prob (Site np)
  have hXm : ∀ j, Measurable fun z : SelSt L k np n F.N => run_past F j
      ((𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s, run_rd F z (Sum.inl a)) :
        Run_HS np n κ) := fun j => (run_past_meas F j).comp (tests_meas h𝒯 a s)
  have hP : ∀ j, IsProbabilityMeasure ((run_ref L k np n Empty F.N).map fun z => run_past F j
      ((𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s, run_rd F z (Sum.inl a)) :
        Run_HS np n κ)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hXm j).aemeasurable).2 inferInstance
  refine ⟨hP, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have h : (fun z : SelSt L k np n F.N => run_past F 0
        ((𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s, run_rd F z (Sum.inl a)) :
          Run_HS np n κ)) = fun _ => 0 := by
      funext z
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · simp [run_past]
      · simp [run_past, Fr.lo]
    rw [h, Measure.map_const, measure_univ, one_smul]
  · -- the positions from the stage `j` on are refreshed
    have h1 := run_indep (μ := run_ref L k np n Empty F.N) (β := run_ref L k np n Empty F.N)
      (Θ := fun q => spliceSt j q.1 q.2)
      (run_pi_mix (fun _ : Fin (F.N + 1) × Run_Pos k Empty => run_r0 L np n)
        fun t => (t.1 : ℕ) < j)
      (R := Set.univ) MeasurableSet.univ (fun _ _ => Iff.rfl) (hXm j)
      (Z := fun z => run_cb F j
        ((𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s, run_rd F z (Sum.inl a)) :
          Run_HS np n κ))
      ((run_cb_meas F j).comp (tests_meas h𝒯 a s))
      (Ψ := fun q => run_nxt F j q.1 (run_rd F q.2 (Sum.inl a)))
      ((run_nxt_meas F j).comp (measurable_fst.prodMk
        ((run_rd_meas F (Sum.inl a)).comp measurable_snd)))
      (fun w z => tests_splice h𝒯 hm a s hj w z)
    rw [Measure.restrict_univ] at h1
    have h2 : ((run_ref L k np n Empty F.N).map fun z => run_past F (j + 1)
          ((𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s, run_rd F z (Sum.inl a)) :
            Run_HS np n κ)).map (run_cb F j) =
        (run_ref L k np n Empty F.N).map fun z => run_cb F j
          ((𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s, run_rd F z (Sum.inl a)) :
            Run_HS np n κ) := by
      rw [Measure.map_map (run_cb_meas F j) (hXm (j + 1))]
      exact Measure.map_congr (ae_of_all _ fun z => run_cb_past F j _)
    have h3 := run_rd_law (L := L) (np := np) F (Sum.inl a : Tl k ⊕ Empty)
    have := hP j
    rw [h2, h1, ← h3.map_eq]
    conv_rhs => rw [← Measure.map_id (μ := (run_ref L k np n Empty F.N).map fun z => run_past F j
      ((𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s, run_rd F z (Sum.inl a)) :
        Run_HS np n κ))]
    rw [Measure.map_prod_map _ _ measurable_id h3.measurable,
      Measure.map_map (run_nxt_meas F j) (measurable_id.prodMap h3.measurable)]
    rfl
  · have hev : Measurable fun p : Run_HS np n κ => p.1 j :=
      (measurable_pi_apply j).comp measurable_fst
    refine (ae_map_iff (hXm (j + 1)).aemeasurable (MeasurableSet.inter
      (((run_cb_meas F j).prodMk hev) (run_allowed_meas F hm (fun j => cP j a) j))
      (measurableSet_eq_fun measurable_id (run_past_meas F (j + 1))))).2
        (ae_of_all _ fun z => ?_)
    have h1 := tests_allowed hk hkL hnp hF hcell h𝒯 z a s j
    have h2 : ∀ q : Run_HS np n κ, (run_past F (j + 1) q).1 j = q.1 j := fun q => by
      simp only [run_past]
      exact ite_eq_left (Nat.lt_succ_self j)
    refine ⟨?_, (run_past_past F (j + 1) _).symm⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [h2, run_cb_past]
    exact (run_allowed_cb F hm _ j (run_cb_cb F j _) _).2 h1

/-- The accepted histories of one state of one square, §32.3 [sub:admission-4], from the local run
of Proposition 19 [pr:warm]: after an accepted history the next one is rejected with probability at
most `r`, and an accepted last history has the property `W`. -/
theorem state_sets [Finite κ] (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k)
    {F : Fr n} {cY : ℝ} (hF : F.OK cY) {Hact : ℝ} {θ : ℕ → ℝ} {cH : ℕ → Site L → κ}
    {cP : ℕ → Tl k → Site np → κ} (hcell : ∀ j, CellMatch L k np (cH j) (cP j))
    {𝒯 : RegTab L k np n κ} (h𝒯 : 𝒯.OK F Hact θ cH cP) (a : Tl k) (s : Bits) {r : ℝ} (hr : r < 1)
    {W : HistProp np n} (hW : PastProp F W) (hrun : ∀ Cc : ℝ, LocalRun np F Cc r W) :
    ∃ Good : ℕ → Set (Run_HS np n κ), (∀ j, MeasurableSet (Good j)) ∧
      (∀ j ≤ F.N, ∀ᵐ z ∂run_ref L k np n Empty F.N,
        let p : Run_HS np n κ := (𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s,
          run_rd F z (Sum.inl a))
        (∀ i, i + 1 = j → run_cb F i p ∈ Good i) →
          (Measure.pi fun _ : Fin n => stdGauss (Site np))
            {g | run_nxt F j (run_past F j p) g ∉ Good j} ≤ ENNReal.ofReal r) ∧
      ∀ᵐ z ∂run_ref L k np n Empty F.N,
        let p : Run_HS np n κ := (𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s,
          run_rd F z (Sum.inl a))
        run_cb F F.N p ∈ Good F.N → W κ ((stReg 𝒯 F cH cP).hs z a s) F.N := by
  have := Fintype.ofFinite κ
  obtain ⟨Cc, hgeo⟩ := tests_geom (np := np) (κ := κ) hF
  have hXm : ∀ j, Measurable fun z : SelSt L k np n F.N => run_past F j
      ((𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s, run_rd F z (Sum.inl a)) :
        Run_HS np n κ) := fun j => (run_past_meas F j).comp (tests_meas h𝒯 a s)
  obtain ⟨Good, h1, h2, h3⟩ := run_good hF hW (fresh_run F hF hr (hrun Cc))
    (cell := fun j => cP j a) (fun j hj h => hgeo j hj h _)
    (state_law hk hkL hnp hF hcell h𝒯 a s)
  refine ⟨Good, h1, fun j hj => ?_, ?_⟩
  · filter_upwards [ae_of_ae_map (hXm j).aemeasurable (h2 j hj)] with z hz
    intro p hacc
    refine hz fun i hi => ?_
    subst hi
    rw [run_cb_past]
    exact hacc i rfl
  · filter_upwards [ae_of_ae_map (hXm (F.N + 1)).aemeasurable h3] with z hz
    intro p hacc
    rw [run_cb_past] at hz
    rw [tests_hs]
    exact hW κ _ _ (tests_agree F (fun j => cP j a) p) (hz hacc)

/-- An acceptance at every stage that follows from the acceptance at the stage before holds at every
stage. -/
private theorem tests_passed {α β : Type*} (P : ℕ → α → β → Prop) (m : ℕ)
    (h : ∀ i < m, ∀ a s, (∀ i', i' + 1 = i → P i' a s) → P i a s) : ∀ i < m, ∀ a s, P i a s := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih => exact fun hi a s => h i hi a s fun i' hi' => ih i' (by omega) (by omega) a s

/-- The tests of the register, §32.3 [sub:admission-4]: the test of a square is the conjunction over
its `2⁹` states, with failure at most `2⁹r ≤ e^{−H}`. When no test fails, every state of every
square has its property at `s_w`. -/
theorem reg_tests [Finite κ] (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k)
    {F : Fr n} {cY : ℝ} (hF : F.OK cY) {Hact : ℝ} {θ : ℕ → ℝ} {cH : ℕ → Site L → κ}
    {cP : ℕ → Tl k → Site np → κ} (hcell : ∀ j, CellMatch L k np (cH j) (cP j))
    {𝒯 : RegTab L k np n κ} (h𝒯 : 𝒯.OK F Hact θ cH cP) {r H : ℝ} (hr : 0 ≤ r ∧ r < 1)
    (hH : 2 ^ 9 * r ≤ Real.exp (-H)) {W : Tl k → HistProp np n} (hW : ∀ a, PastProp F (W a))
    (hrun : ∀ (a : Tl k) (Cc : ℝ), LocalRun np F Cc r (W a)) :
    ∃ B : Fin (F.N + 1) → Tl k → Set (SelSt L k np n F.N), SelTests F H B ∧
      ∀ᵐ z ∂run_ref L k np n Empty F.N, (∀ j a, z ∉ B j a) →
        ∀ a s, W a κ ((stReg 𝒯 F cH cP).hs z a s) F.N := by
  have hm : StrictMono F.k := hF.2.2.2.2.1
  choose Good hGm hstep hend using fun (a : Tl k) (s : Bits) =>
    state_sets hk hkL hnp hF hcell h𝒯 a s hr.2 (hW a) (hrun a)
  obtain ⟨q, hq⟩ : ∃ q : Tl k → Bits → SelSt L k np n F.N → Run_HS np n κ, ∀ a s z, q a s z =
      (𝒯.bk (fun a => run_rd F z (Sum.inl a)) (run_gD F z) a s, run_rd F z (Sum.inl a)) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hqm : ∀ a s, Measurable (q a s) := fun a s => by
    rw [show q a s = _ from funext (hq a s)]
    exact tests_meas h𝒯 a s
  have hdraw : ∀ a s z, (q a s z).2 = run_rd F z (Sum.inl a) := fun a s z => by rw [hq]
  refine ⟨fun j a => ⋃ s : Bits, {z | (∀ i, i + 1 = (j : ℕ) → run_cb F i (q a s z) ∈ Good a s i) ∧
      run_cb F j (q a s z) ∉ Good a s j},
    ⟨fun j a => ?_, fun j a z z' h h' => ?_, fun j => ?_⟩, ?_⟩
  · refine MeasurableSet.iUnion fun s => ?_
    have hc : ∀ i, MeasurableSet {z | run_cb F i (q a s z) ∈ Good a s i} := fun i =>
      ((run_cb_meas F i).comp (hqm a s)) (hGm a s i)
    have e : {z | (∀ i, i + 1 = (j : ℕ) → run_cb F i (q a s z) ∈ Good a s i) ∧
          run_cb F j (q a s z) ∉ Good a s j} =
        (⋂ i, ⋂ _ : i + 1 = (j : ℕ), {z | run_cb F i (q a s z) ∈ Good a s i}) ∩
          {z | run_cb F j (q a s z) ∈ Good a s j}ᶜ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    rw [e]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hc i).inter (hc j).compl
  · have hcb : ∀ s, ∀ i ≤ (j : ℕ), run_cb F i (q a s z) = run_cb F i (q a s z') := by
      intro s i hi
      refine tests_cb F hm hi ?_ fun t h1 h2 => ?_
      · rw [hq, hq]
        exact tests_past h𝒯 hm a s fun t ht => h t (Fin.lt_def.2 ht)
      · rw [hdraw, hdraw]
        exact run_rd_stage hk hm j h' h1 h2
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine exists_congr fun s => and_congr (forall₂_congr fun i hi => ?_) ?_
    · rw [hcb s i (by omega)]
    · rw [hcb s j le_rfl]
  · have hstep' : ∀ᵐ w ∂run_ref L k np n Empty F.N, ∀ a s,
        (∀ i, i + 1 = (j : ℕ) → run_cb F i (q a s w) ∈ Good a s i) →
          (Measure.pi fun _ : Fin n => stdGauss (Site np))
            {g | run_nxt F j (run_past F j (q a s w)) g ∉ Good a s j} ≤ ENNReal.ofReal r := by
      refine ae_all_iff.2 fun a => ae_all_iff.2 fun s => ?_
      filter_upwards [hstep a s j (Nat.lt_succ_iff.1 j.isLt)] with w hw
      rw [hq]
      exact hw
    filter_upwards [hstep'] with w hw hpass a
    have hacc : ∀ i < (j : ℕ), ∀ a s, run_cb F i (q a s w) ∈ Good a s i :=
      tests_passed (fun i a s => run_cb F i (q a s w) ∈ Good a s i) j fun i hi a s hp => by
        by_contra hc
        exact hpass ⟨i, hi.trans j.isLt⟩ (Fin.lt_def.2 hi) a (Set.mem_iUnion.2 ⟨s, hp, hc⟩)
    have hsub : {z | spliceSt j w z ∈ ⋃ s : Bits, {z |
          (∀ i, i + 1 = (j : ℕ) → run_cb F i (q a s z) ∈ Good a s i) ∧
            run_cb F j (q a s z) ∉ Good a s j}} ⊆
        ⋃ s : Bits, (fun z => run_rd F z (Sum.inl a)) ⁻¹'
          {g | run_nxt F j (run_past F j (q a s w)) g ∉ Good a s j} := by
      intro z hz
      obtain ⟨s, -, hrej⟩ := Set.mem_iUnion.1 hz
      refine Set.mem_iUnion.2 ⟨s, ?_⟩
      have e : run_cb F j (q a s (spliceSt j w z)) =
          run_nxt F j (run_past F j (q a s w)) (run_rd F z (Sum.inl a)) := by
        rw [hq a s (spliceSt j w z), hq a s w]
        exact tests_splice h𝒯 hm a s (Nat.lt_succ_iff.1 j.isLt) w z
      rw [e] at hrej
      exact hrej
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    have hs : ∀ s : Bits, run_ref L k np n Empty F.N ((fun z => run_rd F z (Sum.inl a)) ⁻¹'
        {g | run_nxt F j (run_past F j (q a s w)) g ∉ Good a s j}) ≤ ENNReal.ofReal r := by
      intro s
      have hset : MeasurableSet
          {g : Fin n → Site np → ℝ | run_nxt F j (run_past F j (q a s w)) g ∉ Good a s j} :=
        (((run_nxt_meas F j).comp (measurable_const.prodMk measurable_id)) (hGm a s j)).compl
      rw [(run_rd_law (L := L) (np := np) F (Sum.inl a : Tl k ⊕ Empty)).measure_preimage
        hset.nullMeasurableSet]
      exact hw a s fun i hi => hacc i (by omega) a s
    refine (Finset.sum_le_sum fun s _ => hs s).trans ?_
    have hcard : Fintype.card Bits = 2 ^ 9 := by
      rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => hr.1, Finset.sum_const, Finset.card_univ, hcard,
      nsmul_eq_mul]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hH)
  · have hend' : ∀ᵐ z ∂run_ref L k np n Empty F.N, ∀ a s,
        run_cb F F.N (q a s z) ∈ Good a s F.N → W a κ ((stReg 𝒯 F cH cP).hs z a s) F.N := by
      refine ae_all_iff.2 fun a => ae_all_iff.2 fun s => ?_
      filter_upwards [hend a s] with z hz
      rw [hq]
      exact hz
    filter_upwards [hend'] with z hz hpass a s
    refine hz a s (tests_passed (fun i a s => run_cb F i (q a s z) ∈ Good a s i) (F.N + 1)
      (fun i hi a s hp => ?_) F.N (Nat.lt_succ_self _) a s)
    by_contra hc
    exact hpass ⟨i, hi⟩ a (Set.mem_iUnion.2 ⟨s, hp, hc⟩)

end AndersonEdge
