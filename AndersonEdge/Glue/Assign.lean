module

public import Anderson2D.Assign.Moment
public import Anderson2D.Assign.Run
public import Anderson2D.HostWarm.HostPoint
public import AndersonEdge.MainDefs

/-!
# The shared assignment

§25.2 [sub:common-path-2]: the sequential rule with 19 groups, applied without masks and without
auxiliary squares; the target is the unmodified increment of the native path.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Stage Anderson2D.Return
open Anderson2D.Assign

noncomputable section

namespace AndersonEdge

variable {L k np n : ℕ} [NeZero L] [NeZero np] {Ωs : Fin (n + 1) → Type}
  [∀ i, MeasurableSpace (Ωs i)] {κ : Type}

/-- The charge `B_A` of (25.2) [eq:G96]: the sum over the stages of the squared distance between the
standardized native endpoint and the accepted one on the tile `a`. -/
def tileCharge (F : Fr n) (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty)
    (ω : GridSpace (Site L) n Ωs) (a : Tl k) : ℝ :=
  ∑ j ∈ Finset.range (F.N + 1), tcost L k (A.dv F natD ω j) a

/-- The conditional exponential moments before (25.2) [eq:G96]: along a filtration the cost of each
position is at most a variable `X i` whose moment with the rate `a₁ = 1/16` on `{X i > 0}`, given
the past of the position, is at most `ε`. -/
def PosMoment {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) {mm : ℕ} (b : Fin mm → Ω → ℝ)
    (ε : ℝ) : Prop :=
  ∃ (ℱ : ℕ → MeasurableSpace Ω) (X : Fin mm → Ω → ℝ), Monotone ℱ ∧ (∀ i, ℱ i ≤ mΩ) ∧
    (∀ i : Fin mm, Measurable[ℱ (i + 1)] (X i)) ∧ (∀ i ω, 0 ≤ X i ω ∧ b i ω ≤ X i ω) ∧
    ∀ i : Fin mm, ∀ E, MeasurableSet[ℱ i] E →
      ∫⁻ ω in E ∩ {ω | 0 < X i ω}, ENNReal.ofReal (Real.exp (1 / 16 * X i ω)) ∂μ ≤
        ENNReal.ofReal ε * μ E

/-- The output of the assignment of §25.2 [sub:common-path-2] with the property `W a` of the primary
square of the tile `a`: the rule of the shared cells, the past, and the event of probability one on
which all primary squares pass. -/
structure GlueRun (F : Fr n) (W : Tl k → HistProp np n) (P : ∀ i, Measure (Ωs i))
    [∀ i, IsProbabilityMeasure (P i)] (cH : ℕ → Site L → κ) (cP : ℕ → Tl k → Site np → κ)
    (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty) (Aw : Set (GridSpace (Site L) n Ωs)) :
    Prop where
  /-- The reference host with the empty mask and the threshold `0`. -/
  is : IsAsg F 0 ∅ Empty.elim natD A
  /-- The cells. -/
  cells : ∀ j, A.c.cell j = cH j ∧ ∀ a, (A.cp a).cell j = cP j a
  /-- The common blocks are functions of the past of the join. -/
  adapted : ∀ j ≤ F.N, (∀ i, Measurable[gridPast (F.k j)] fun ω => A.c.Φ j ω i) ∧
    ∀ i, Measurable[gridPast (F.k j)] fun ω => A.c.V j ω i
  /-- The assigned draws of the past are functions of the past. -/
  draws : ∀ i : Fin n, (i : ℕ) < F.k F.N → Measurable[gridPast (F.k F.N)] fun ω => A.G ω i
  /-- The event of a completed assignment. -/
  event : MeasurableSet[gridPast (F.k F.N)] Aw ∧ gridMeasure P Aw = 1
  /-- Every primary square passes all its tests. -/
  pass : ∀ ω ∈ Aw, ∀ a, W a κ (A.hp ω a) F.N

/-! ### The sequential rule -/

/-- The blocks of the host at a join read the pasts and the displacements before the join. -/
private theorem assign_host_past {I : Type} {C : Run_Cfg L k np n κ I} (hm : StrictMono C.F.k)
    (mk : Finset (Tl k)) (j : ℕ) {h h' : Tl k ⊕ I → Run_HS np n κ} {D D' : Fin n → Site L → ℝ}
    (hh : ∀ u, Run_ag C.F j (h u) (h' u)) (hD : ∀ i : Fin n, (i : ℕ) < C.F.k j → D i = D' i) :
    run_hV C j h = run_hV C j h' ∧ run_hΦ C mk j h D = run_hΦ C mk j h' D' := by
  have h1 : run_hV C j h = run_hV C j h' := by
    funext q
    simp only [run_hV, run_own_congr hm (hh _)]
  have h2 : C.F.stEnd j D = C.F.stEnd j D' :=
    funext fun x => run_stEnd_congr C.F j fun i _ hi => congrFun (hD i hi) x
  refine ⟨h1, funext fun q => ?_⟩
  have h3 : run_v C j D = run_v C j D' := funext fun x => by simp only [run_v, h2]
  simp only [run_hΦ, run_big, h1, h2, h3]

/-- The blocks of the host and the assigned draws at a join are measurable in the values of the
stages up to it. -/
private theorem assign_table_meas {I : Type} [NeZero k] {C : Run_Cfg L k np n κ I} (hC : C.OK)
    (mk : Finset (Tl k))
    {Ω : Type} [MeasurableSpace Ω] {nat : Ω → Fin n → Site L → ℝ}
    {z : Ω → Run_St L k np n I C.F.N} (j : ℕ)
    (hz : ∀ s, (s.1 : ℕ) ≤ j → Measurable fun ω => z ω s)
    (hD : ∀ ω, ∀ i : Fin n, (i : ℕ) < C.F.k j →
      (fun x => nat ω i x - run_gG C.F (z ω) i x) = run_gD C.F (z ω) i) :
    let A := run_asg C mk nat (fun ω => run_gG C.F (z ω)) fun ω => run_rd C.F (z ω)
    (∀ i, Measurable fun ω => A.c.Φ j ω i) ∧ (∀ i, Measurable fun ω => A.c.V j ω i) ∧
    (∀ a i, Measurable fun ω => (A.cp a).Φ j ω i) ∧
    (∀ a i, Measurable fun ω => (A.cp a).V j ω i) ∧
    (∀ u i, Measurable fun ω => (A.cx u).Φ j ω i) ∧
    (∀ u i, Measurable fun ω => (A.cx u).V j ω i) ∧
    ∀ i : Fin n, (i : ℕ) < C.F.k j → Measurable (fun ω => A.G ω i) ∧
      (∀ a, Measurable fun ω => A.Gp ω a i) ∧ ∀ u, Measurable fun ω => A.Gx ω u i := by
  classical
  intro A
  have hm := hC.mono
  have hz1 : ∀ s, (s.1 : ℕ) ≤ j → ∀ q, Measurable fun ω => (z ω s).1 q := fun s hs q =>
    (measurable_pi_apply q).comp (measurable_fst.comp (hz s hs))
  -- the later stages are set to zero
  let zt : Ω → Run_St L k np n I C.F.N := fun ω s => if (s.1 : ℕ) ≤ j then z ω s else 0
  have hzt : Measurable zt := by
    refine Measurable.of_eval fun s => ?_
    by_cases hs : (s.1 : ℕ) ≤ j
    · simp only [zt, hs, ite_true]
      exact hz s hs
    · simp only [zt, hs, ite_false]
      exact measurable_const
  have hrd : ∀ ω u, ∀ i : Fin n, (i : ℕ) < C.F.k j →
      run_rd C.F (z ω) u i = run_rd C.F (zt ω) u i := fun ω u i hi =>
    run_rd_congr C.F fun y => congrArg Prod.fst (ite_eq_left (run_stg_le hm hi)).symm
  have hgD : ∀ ω, ∀ i : Fin n, (i : ℕ) < C.F.k j →
      (fun x => nat ω i x - run_gG C.F (z ω) i x) = run_gD C.F (zt ω) i := fun ω i hi => by
    rw [hD ω i hi]
    funext x
    exact congrFun (congrArg Prod.snd (ite_eq_left (run_stg_le hm hi)).symm) _
  have hrm : ∀ u, Measurable fun ω => run_rd C.F (zt ω) u := fun u =>
    (run_rd_meas C.F u).comp hzt
  have hDm : Measurable fun ω => run_gD C.F (zt ω) := (run_gD_meas C.F).comp hzt
  have hHm := fun u => run_h_meas C hm mk hrm hDm u
  have hblk : ∀ ω u, ∀ i ≤ j, (run_h C mk (run_rd C.F (z ω))
      (fun i x => nat ω i x - run_gG C.F (z ω) i x) u).1 i =
        (run_h C mk (run_rd C.F (zt ω)) (run_gD C.F (zt ω)) u).1 i := fun ω u =>
    run_h_causal hC mk j (fun u i hi => hrd ω u i hi) (hgD ω) u
  have hhost := fun ω => assign_host_past (C := C) hm mk j
    (h := run_h C mk (run_rd C.F (z ω)) fun i x => nat ω i x - run_gG C.F (z ω) i x)
    (h' := run_h C mk (run_rd C.F (zt ω)) (run_gD C.F (zt ω)))
    (D := fun i x => nat ω i x - run_gG C.F (z ω) i x) (D' := run_gD C.F (zt ω))
    (fun u => ⟨fun i hi => hblk ω u i hi.le, fun i hi => hrd ω u i hi⟩) (hgD ω)
  have hb : ∀ u i, Measurable fun ω => (run_h C mk (run_rd C.F (z ω))
      (fun i x => nat ω i x - run_gG C.F (z ω) i x) u).1 j i := fun u i => by
    simp only [fun ω => hblk ω u j le_rfl]
    exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp
      (measurable_fst.comp (hHm u)))
  refine ⟨fun i => ?_, fun i => ?_, fun a i => measurable_snd.comp (hb (Sum.inl a) i),
    fun a i => measurable_fst.comp (hb (Sum.inl a) i),
    fun u i => measurable_snd.comp (hb (Sum.inr u) i),
    fun u i => measurable_fst.comp (hb (Sum.inr u) i), fun i hi => ⟨?_, fun a => ?_, fun u => ?_⟩⟩
  · simp only [A, run_asg, fun ω => (hhost ω).2]
    exact run_hΦ_meas C hm mk j hHm hDm i
  · simp only [A, run_asg, fun ω => (hhost ω).1]
    exact run_hV_meas C hm j hHm i
  · exact Measurable.of_eval fun x => hz1 (run_stg C.F i, _) (run_stg_le hm hi) _
  · exact Measurable.of_eval fun y => hz1 (run_stg C.F i, _) (run_stg_le hm hi) _
  · exact Measurable.of_eval fun y => hz1 (run_stg C.F i, _) (run_stg_le hm hi) _

/-- The sequential rule of §25.2 [sub:common-path-2] for every mask of the library, with a property
`W a` of the primary square that depends on the tile `a`, as the lists near a tile do. §25 uses the
empty mask. For a nonempty mask this is not the rule of §32.3 [sub:admission-4]: a marked tile is
cut at `F.clp j`, which is `(γ⁻¹/Im m)^{−.02}β_j` in the frame of the edge and not `u^{−.02}β_j`,
and every mask has its own draws and its own metric in place of one assignment for all masks. -/
theorem assign_tiles [NeZero k] {I : Type} [Fintype I] (hk : 4 ≤ k) (hkL : k ≤ L)
    (hnp : np = 6 * Host.tileLen L k) (F : Fr n) {cY : ℝ} (hF : F.OK cY) (P : ∀ i, Measure (Ωs i))
    [∀ i, IsProbabilityMeasure (P i)] (hS : SeedRich F Ωs P) [Fintype κ] (cH : ℕ → Site L → κ)
    (cP : ℕ → Tl k → Site np → κ) (hcell : ∀ j, CellMatch L k np (cH j) (cP j)) (Cc : ℝ)
    (hgeo : ∀ j ≤ F.N, ∀ (a : Tl k) (h : Hist np n κ), CellGeom (h.pre F j) (cP j a) Cc)
    (la : I → Tl k) (lev : I → ℕ) (W : Tl k → HistProp np n) (Wx : I → HistProp np n)
    (Hact Hrej : ℝ) (hact : 0 ≤ Hact) (hrej : 9 * Real.exp (-Hrej / 2 ^ 19) ≤ 1 / 2)
    (hpW : ∀ a, PastProp F (W a)) (hpWx : ∀ i, PastProp F (Wx i))
    (hW : ∀ a, LocalRun np F Cc (Real.exp (-Hrej) / 2) (W a))
    (hWx : ∀ i, LocalRun np F Cc (1 / 2) (Wx i)) :
    ∃ (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I)
      (Aw : Set (GridSpace (Site L) n Ωs)),
      AsgOut F Hact Hrej la lev (fun _ _ _ => True) Wx P As Aw ∧
      (∀ ω ∈ Aw, ∀ mk a, W a κ ((As mk).hp ω a) F.N) ∧
      ∀ mk j, (As mk).c.cell j = cH j ∧ ∀ a, ((As mk).cp a).cell j = cP j a := by
  classical
  have hm : StrictMono F.k := hF.2.2.2.2.1
  let C : Run_Cfg L k np n κ I := ⟨F, cH, cP, la, Hact⟩
  have hC : C.OK := ⟨hk, hkL, hnp, hm, hcell⟩
  have hH : 0 < Hrej := by
    by_contra h
    have h1 : 1 ≤ Real.exp (-Hrej / 2 ^ 19) :=
      Real.one_le_exp (div_nonneg (neg_nonneg.2 (not_lt.1 h)) (by positivity))
    linarith
  have hr1 : Real.exp (-Hrej) / 2 < 1 := by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hH)
    linarith
  -- the accepted histories, the choices and the variables
  obtain ⟨Good, g1, g2, g3⟩ := run_sets hC hF hgeo (Sum.elim W Wx)
    (by rintro (a | i); exacts [hpW a, hpWx i])
    (Sum.elim (fun _ => Real.exp (-Hrej) / 2) fun _ => 1 / 2) (by
      rintro (a | i)
      · exact fresh_run F hF hr1 (hW a)
      · exact fresh_run F hF (by norm_num [Sum.elim]) (hWx i))
  let Y : Run_Sys L k np n κ I := ⟨C, lev, Hrej, Good⟩
  have hY : Y.OK := ⟨hC, ⟨cY, hF⟩, g1, hrej⟩
  choose ret hr using run_ret hY
  obtain ⟨ξ, x1, x2, x3⟩ := run_draw (L := L) (k := k) (np := np) (I := I) F hm P hS
  have := run_std_prob (Run_Ix L np n)
  let zz : Finset (Tl k) → GridSpace (Site L) n Ωs → Run_St L k np n I F.N :=
    fun mk ω => run_zz Y ret mk (ξ ω)
  let As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I := fun mk =>
    run_asg C mk natD (fun ω => run_gG F (zz mk ω)) fun ω => run_rd F (zz mk ω)
  -- the displacement of the state
  have hD : ∀ mk ω, ∀ i : Fin n, (i : ℕ) < F.k F.N →
      (fun x => natD ω i x - run_gG F (zz mk ω) i x) = run_gD F (zz mk ω) i := by
    intro mk ω i hi
    funext x
    let s : Fin (F.N + 1) × Run_Pos k I := (run_stg F i, Sum.inl (Sum.inl (run_tile k x)))
    have h1 := (hr s).nat _ rfl (run_info C mk s (zz mk ω)) (ξ ω s) (i, Sum.inl x)
    have h2 := run_zz_fix hY ret mk (ξ ω) s
    rw [x3 ω i x hi] at h1
    simp only [run_gG, run_gD, zz]
    rw [h2]
    exact h1.symm
  have hkN : ∀ {j}, j ≤ F.N → ∀ {i : Fin n}, (i : ℕ) < F.k j → (i : ℕ) < F.k F.N :=
    fun hj _ hi => hi.trans_le (hm.monotone hj)
  have hblk : ∀ mk ω u, ∀ j ≤ F.N, (run_h C mk (run_rd F (zz mk ω))
      (fun i x => natD ω i x - run_gG F (zz mk ω) i x) u).1 j = (run_H C mk (zz mk ω) u).1 j :=
    fun mk ω u j hj => run_h_causal hC mk F.N (fun _ _ _ => rfl) (hD mk ω) u j hj
  -- the completed states
  let R : (Fin (F.N + 1) × Run_Pos k I → Run_X L np n) → Prop := fun x => ∀ mk,
    (∀ u, (Sum.elim W Wx : Tl k ⊕ I → HistProp np n) u κ (run_hist (run_cell C u)
      (run_past F (F.N + 1) (run_H C mk (run_zz Y ret mk x) u))) F.N) ∧
    ∀ i, (∑ j ∈ Finset.range (F.N + 1), run_dc C (run_zz Y ret mk x) j i) / 8 ≤
      Real.log (Nat.card {i' // la i' = la i ∧ lev i' = lev i}) +
      Real.log (Nat.card (Set.range fun i' : {i' // la i' = la i} => lev i')) +
      (F.N + 1) * Real.log (2 * Host.costConst (1 / 2) * Real.exp Hrej)
  have hR : ∀ᵐ x ∂run_law L k np n I F.N, R x := by
    refine ae_all_iff.2 fun mk => ?_
    have h1 : ∀ᵐ x ∂run_law L k np n I F.N, ∀ s, (run_info C mk s (run_zz Y ret mk x),
        (run_zz Y ret mk x s).1) ∈ run_Aa Y s := ae_all_iff.2 fun s => run_zz_acc hY hr mk s
    have h2 := ae_all_iff.2 fun u : Tl k ⊕ I => ae_all_iff.2 fun j : Fin (F.N + 1) =>
      run_zz_ref hY hr mk (g2 mk u j (Nat.lt_succ_iff.1 j.isLt))
    have h3 := ae_all_iff.2 fun u : Tl k ⊕ I => run_zz_ref hY hr mk (g3 mk u)
    filter_upwards [h1, h2, h3] with x a1 a2 a3
    obtain ⟨b1, b2⟩ := run_end hY a1
      (fun a j hj hp => a2 (Sum.inl a) ⟨j, Nat.lt_succ_of_le hj⟩ hp)
      fun i j hj hp => a2 (Sum.inr i) ⟨j, Nat.lt_succ_of_le hj⟩ hp
    refine ⟨fun u => a3 u ?_, b2⟩
    rw [run_cb_past]
    exact b1 u F.N le_rfl
  obtain ⟨T, hTR, hTm, hT1⟩ : ∃ T : Set (Fin (F.N + 1) × Run_Pos k I → Run_X L np n),
      T ⊆ {x | R x} ∧ MeasurableSet T ∧ run_law L k np n I F.N T = 1 := by
    obtain ⟨S, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 hR)
    refine ⟨Sᶜ, fun x hx => ?_, h2.compl, (prob_compl_eq_one_iff h2).2 h3⟩
    by_contra hc
    exact hx (h1 hc)
  have hξN : Measurable[gridPast (F.k F.N)] ξ :=
    @Measurable.of_eval _ _ _ (gridPast (F.k F.N)) _ _ fun s =>
      (x2 s).mono (gridPast_mono (hm.monotone (Nat.lt_succ_iff.1 s.1.isLt))) le_rfl
  have hpass : ∀ ω ∈ ξ ⁻¹' T, ∀ mk, (∀ a, W a κ ((As mk).hp ω a) F.N) ∧
      (∀ i, Wx i κ ((As mk).hx ω i) F.N) ∧ FxOK F Hrej la lev (As mk) ω := by
    intro ω hω mk
    obtain ⟨h1, h2⟩ := hTR hω mk
    have hag : ∀ u : Tl k ⊕ I, ∀ h' : Hist np n κ, h'.c.cell = run_cell C u →
        (∀ j q, (h'.c.V j () q, h'.c.Φ j () q) = (run_h C mk (run_rd F (zz mk ω))
          (fun i x => natD ω i x - run_gG F (zz mk ω) i x) u).1 j q) →
        h'.G = run_rd F (zz mk ω) u → (run_hist (run_cell C u) (run_past F (F.N + 1)
          (run_H C mk (zz mk ω) u))).Agree F h' := by
      intro u h' c1 c2 c3
      have h4 : ∀ j ≤ F.N, ∀ q, (run_past F (F.N + 1) (run_H C mk (zz mk ω) u)).1 j q =
          (h'.c.V j () q, h'.c.Φ j () q) := fun j hj q => by
        rw [c2, hblk mk ω u j hj]
        exact congrFun (ite_eq_left (Nat.lt_succ_of_le hj)) q
      refine ⟨fun j _ => congrFun c1.symm j, fun j hj => funext fun q =>
        congrArg Prod.fst (h4 j hj q), fun j hj => funext fun q => congrArg Prod.snd (h4 j hj q),
        fun i hi => ?_⟩
      rw [c3]
      exact ite_eq_left hi
    exact ⟨fun a => hpW a κ _ _ (hag (Sum.inl a) _ rfl (fun _ _ => rfl) rfl) (h1 (Sum.inl a)),
      fun i => hpWx i κ _ _ (hag (Sum.inr i) _ rfl (fun _ _ => rfl) rfl) (h1 (Sum.inr i)), h2⟩
  refine ⟨As, ξ ⁻¹' T, ⟨fun mk => ?_, fun mk j hj => ?_, ⟨hξN hTm, ?_⟩,
    fun ω hω mk => ⟨fun _ => trivial, (hpass ω hω mk).2⟩,
    fun mk mk' a j hj hmk ω i x hi hx => ?_, fun q mt hq => ?_⟩,
    fun ω hω mk a => (hpass ω hω mk).1 a, fun mk j => ⟨rfl, fun a => rfl⟩⟩
  · exact run_isAsg hC mk natD _ _ fun ω a i x hx => run_rd_emb hC (zz mk ω) a i x hx
  · refine @assign_table_meas _ _ _ _ _ _ _ _ _ C hC mk _ (gridPast (F.k j)) natD (zz mk) j
      (fun s hs => ?_) fun ω i hi => hD mk ω i (hkN hj hi)
    refine @run_zz_meas _ _ _ _ _ _ _ _ _ _ Y hY ret hr mk _ (gridPast (F.k j)) ξ s
      fun s' hs' => ?_
    refine (x2 s').mono (gridPast_mono (hm.monotone ?_)) le_rfl
    rcases hs'.eq_or_lt with h | h
    · rw [run_rk_inj h]
      exact hs
    · exact (show (s'.1 : ℕ) ≤ s.1 from run_rk_stage h).trans hs
  · rw [x1.measure_preimage hTm.nullMeasurableSet, hT1]
  · have h1 := (run_zz_loc hY ret mk mk' (ξ ω) (j + 1)).2
      (run_stg F i, Sum.inl (Sum.inl (run_tile k x))) (Nat.lt_succ_of_le (run_stg_le hm hi)) (by
        intro b hb
        have h2 := run_stg_le hm hi
        have h3 : tdist a b ≤ 60 * (run_stg F i : ℕ) + 56 := run_tile_eq hk hx ▸ hb
        exact hmk b (by omega))
    exact congrFun (congrArg Prod.fst h1) (i, Sum.inl x)
  · refine run_cg_out hY hr hact hq (gridMeasure P) x1
      (fun j b => chg F natD Hact q As j b) fun j b ω => ?_
    have h1 : ∀ S : Finset (Tl q), tcost L k ((As (smask k q S)).dv F natD ω j) b =
        run_dh F (run_zz Y ret (smask k q S) (ξ ω)) j b := by
      intro S
      unfold run_dh
      refine congrArg (fun v => tcost L k v b) (funext fun x => ?_)
      refine (run_stEnd_sub F j (natD ω) _ x).symm.trans (run_stEnd_congr F j fun i _ hi => ?_)
      exact congrFun (hD (smask k q S) ω i (hkN (Nat.lt_succ_iff.1 j.isLt) hi)) x
    simp only [chg, run_cg, h1, Y, C]

/-! ### The geometry of the cells -/

/-- The value of `h = β/𝔪` before a join is the same for all histories. -/
private theorem assign_pre_h (F : Fr n) (h : Hist np n κ) (j : ℕ) :
    (h.pre F j).h = F.bet j * F.m.im / F.𝔪 := by
  have e1 : (h.pre F j).β = F.bet j := by
    unfold Hist.pre stagePre' stagePreE stagePreOfE baseData Fr.bet
    dsimp only
  have e2 : (h.pre F j).m = 1 / (1 / F.𝔪 * F.m.im) := by
    unfold Hist.pre stagePre' stagePreE stagePreOfE baseData
    dsimp only
  unfold RespData.h
  rw [e1, e2, div_div_eq_mul_div, div_one]
  ring

/-- On a finite square the two clauses of the cell geometry hold with one constant at all joins
`j ≤ N` and all histories. -/
private theorem assign_cellGeom (F : Fr n) {cY : ℝ} (hF : F.OK cY)
    (cP : ℕ → Tl k → Site np → κ) :
    ∃ Cc : ℝ, ∀ j ≤ F.N, ∀ (a : Tl k) (h : Hist np n κ), CellGeom (h.pre F j) (cP j a) Cc := by
  classical
  have h𝔪 : 0 < F.𝔪 := lt_of_lt_of_le one_pos hF.1
  have hY : 0 < F.m.im := lt_of_lt_of_le hF.2.2.1 hF.2.2.2.1
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun j => F.bet j * F.m.im / F.𝔪 := ⟨_, rfl⟩
  have hr0 : ∀ j, 0 < r j := fun j => by
    rw [hr]
    unfold Fr.bet remVar
    have := Real.exp_pos (-gridTime F.g (F.k j))
    positivity
  refine ⟨(np : ℝ) ^ 2 + ∑ j ∈ Finset.range (F.N + 1), (np : ℝ) * Real.sqrt (r j),
    fun j hj a h => ?_⟩
  have hd : (h.pre F j).h = r j := by rw [assign_pre_h, hr]
  have hsum : (np : ℝ) * Real.sqrt (r j) ≤
      ∑ i ∈ Finset.range (F.N + 1), (np : ℝ) * Real.sqrt (r i) :=
    Finset.single_le_sum (f := fun i => (np : ℝ) * Real.sqrt (r i)) (fun i _ => by positivity)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range (F.N + 1), (np : ℝ) * Real.sqrt (r i) :=
    Finset.sum_nonneg fun i _ => by positivity
  unfold CellGeom
  rw [hd]
  refine ⟨fun x z _ => ?_, fun x₀ t ht => ?_⟩
  · have hc : ∀ s t : ZMod np, cyclicDist s t ≤ np := fun s t =>
      (min_le_left _ _).trans (ZMod.val_lt _).le
    have h1 : (torusDist x z : ℝ) ≤ np := by
      exact_mod_cast (show torusDist x z ≤ np from max_le (hc _ _) (hc _ _))
    rw [le_div_iff₀ (Real.sqrt_pos.2 (hr0 j))]
    calc (torusDist x z : ℝ) * Real.sqrt (r j) ≤ np * Real.sqrt (r j) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ ≤ _ := hsum.trans (le_add_of_nonneg_left (sq_nonneg _))
  · have h1 : ∀ s : Finset (Site np), ((s.image (cP j a)).card : ℝ) ≤ (np : ℝ) ^ 2 := by
      intro s
      have h2 : (s.image (cP j a)).card ≤ np * np :=
        Finset.card_image_le.trans ((Finset.card_le_univ s).trans
          (le_of_eq (by rw [Fintype.card_prod, ZMod.card])))
      rw [sq]
      exact_mod_cast h2
    refine (h1 _).trans ?_
    calc (np : ℝ) ^ 2 ≤ ((np : ℝ) ^ 2 +
          ∑ i ∈ Finset.range (F.N + 1), (np : ℝ) * Real.sqrt (r i)) * 1 := by
          rw [mul_one]
          exact le_add_of_nonneg_right hsum0
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (sq_nonneg _) hsum0)
          exact one_le_pow₀ (by linarith)

/-- The assignment of §25.2 [sub:common-path-2]: the thresholds `e^{−H/2^l}` for the 19 groups of a
test, the forbidden mass `9e^{−H/2^{19}} ≤ 1/2`, and the conditional exponential moment of each
position with the rate `1/16`. The path `natD` is the native path with its own law, and no step
conditions on its endpoint. -/
theorem glue_run (hk : 4 ≤ k) (hkL : 2 * k ≤ L) (hnp : np = 6 * Host.tileLen L k) (F : Fr n)
    (hF : F.OK (1 / 8)) (P : ∀ i, Measure (Ωs i)) [∀ i, IsProbabilityMeasure (P i)]
    (hS : SeedRich F Ωs P) [Fintype κ] (cH : ℕ → Site L → κ) (cP : ℕ → Tl k → Site np → κ)
    (hcell : ∀ j, CellMatch L k np (cH j) (cP j)) (W : Tl k → HistProp np n)
    (hW : ∀ a, PastProp F (W a)) (H : ℝ) (hH : 9 * Real.exp (-H / 2 ^ 19) ≤ 1 / 2)
    (hrun : ∀ (a : Tl k) (Cc : ℝ), LocalRun np F Cc (Real.exp (-H) / 2) (W a))
    (hNk : 200 * (F.N + 1) < k) :
    ∃ (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty) (Aw : Set (GridSpace (Site L) n Ωs)),
      GlueRun F W P cH cP A Aw ∧
      ∃ e : Fin ((F.N + 1) * (k * k)) ≃ Fin (F.N + 1) × Tl k, PosMoment (gridMeasure P)
        (fun i ω => tcost L k (A.dv F natD ω (e i).1) (e i).2) (epsM H 0) := by
  classical
  have : NeZero k := ⟨by omega⟩
  obtain ⟨Cc, hgeo⟩ := assign_cellGeom F hF cP
  obtain ⟨As, Aw, hout, hpass, hcells⟩ := assign_tiles (I := Empty) hk (by omega) hnp F hF P hS
    cH cP hcell Cc hgeo Empty.elim Empty.elim W Empty.elim 0 H le_rfl hH hW (fun i => i.elim)
    (fun a => hrun a Cc) (fun i => i.elim)
  refine ⟨As ∅, Aw, ⟨hout.is ∅, hcells ∅, fun j hj => ⟨(hout.meas ∅ j hj).1,
    (hout.meas ∅ j hj).2.1⟩, fun i hi => ((hout.meas ∅ F.N le_rfl).2.2.2.2.2.2 i hi).1, hout.aw,
    fun ω hω a => hpass ω hω ∅ a⟩, ?_⟩
  -- the positions, with one supertile of side `k`
  have hsup : SuperOK k (Host.tileCount k k) F.N k := ⟨le_rfl, rfl, hNk⟩
  obtain ⟨e, ℱ, hmono, hle, hmeas, hmom⟩ := hout.mom _ k hsup
  refine ⟨e, ℱ, fun i ω => chg F natD 0 (Host.tileCount k k) As (e i).1 (e i).2 ω, hmono, hle,
    hmeas, fun i ω => ?_, hmom⟩
  have h0 : ∀ (v : Site L → ℝ) (a : Tl k), 0 ≤ tcost L k v a := fun v a => by
    unfold tcost
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmask : smask k (Host.tileCount k k) (∅ : Finset (Tl (Host.tileCount k k))) = ∅ := by
    unfold smask
    ext a
    simp
  have hsupr : tcost L k ((As ∅).dv F natD ω (e i).1) (e i).2 ≤
      (Finset.univ : Finset (Finset (Tl (Host.tileCount k k)))).sup' Finset.univ_nonempty
        fun S => tcost L k ((As (smask k (Host.tileCount k k) S)).dv F natD ω (e i).1) (e i).2 := by
    refine le_trans (le_of_eq (by rw [hmask])) (Finset.le_sup' (fun S =>
      tcost L k ((As (smask k (Host.tileCount k k) S)).dv F natD ω (e i).1) (e i).2)
      (Finset.mem_univ ∅))
  unfold chg
  dsimp only
  split_ifs with h1
  · exact ⟨h1.le, hsupr⟩
  · exact ⟨le_rfl, hsupr.trans (not_lt.1 h1)⟩

/-- What the agreement on the windows reads of a rule, §25.2 [sub:common-path-2] and §32.3
[sub:admission-4]: the primary squares carry the draws, the cells, the metric and the blocks of the
host on their windows, a block lies on its cell, and there is no block on a private cell. The rule
of the metric and of the blocks does not enter. -/
structure WinAsg {Ω I : Type} (A : Asg L k np n Ω κ I) : Prop where
  /-- A primary square carries the shared draws on its window. -/
  draws : ∀ ω a i x, Host.inWindow L k (ix a) x →
    A.Gp ω a i (Host.primEmb L k np (ix a) x) = A.G ω i x
  /-- The cells match. -/
  cells : ∀ j, CellMatch L k np (A.c.cell j) fun a => (A.cp a).cell j
  /-- The primary squares carry the metric of the host on their windows. -/
  metp : ∀ ω j a x z, Host.inWindow L k (ix a) x → A.c.cell j x = A.c.cell j z →
    (A.cp a).V j ω (A.c.cell j x) (Host.primEmb L k np (ix a) x)
      (Host.primEmb L k np (ix a) z) = A.c.V j ω (A.c.cell j x) x z
  /-- The primary squares carry the blocks of the host. -/
  phip : ∀ ω j a x z z', Host.inWindow L k (ix a) x → A.c.cell j x = A.c.cell j z →
    A.c.cell j x = A.c.cell j z' →
    (A.cp a).Φ j ω (A.c.cell j x) (Host.primEmb L k np (ix a) z)
      (Host.primEmb L k np (ix a) z') = A.c.Φ j ω (A.c.cell j x) z z'
  /-- A block is supported on its cell. -/
  phis : ∀ ω j a q y y', (A.cp a).Φ j ω q y y' ≠ 0 →
    (A.cp a).cell j y = q ∧ (A.cp a).cell j y' = q
  /-- There is no block on a private cell. -/
  phiq : ∀ ω j a y, (∀ x, Host.inWindow L k (ix a) x → Host.primEmb L k np (ix a) x ≠ y) →
    (A.cp a).Φ j ω ((A.cp a).cell j y) = 0

/-- The library rule of a mask has these properties, §25.2 [sub:common-path-2]. -/
theorem isAsg_win {Ω I : Type} {F : Fr n} {Hact : ℝ} {mk : Finset (Tl k)} {la : I → Tl k}
    {nat : Ω → Fin n → Site L → ℝ} {A : Asg L k np n Ω κ I} (h : IsAsg F Hact mk la nat A) :
    WinAsg A :=
  ⟨h.draws, h.cells, h.metp, h.phip, h.phis, h.phiq⟩

/-! ### Installations that agree on a block -/

section Block

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- An intertwining relation of two real symmetric matrices passes to every function of them. -/
private theorem assign_cfc_intertwine {A : Matrix ι ι ℝ} {A' : Matrix ι' ι' ℝ}
    {J : Matrix ι' ι ℝ} (hA : IsSelfAdjoint A) (hA' : IsSelfAdjoint A') (h : A' * J = J * A)
    (f : ℝ → ℝ) : cfc f A' * J = J * cfc f A := by
  classical
  have hfin : (spectrum ℝ A ∪ spectrum ℝ A').Finite :=
    (Matrix.finite_real_spectrum (A := A)).union (Matrix.finite_real_spectrum (A := A'))
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, ∀ t ∈ spectrum ℝ A ∪ spectrum ℝ A', p.eval t = f t :=
    ⟨Lagrange.interpolate hfin.toFinset id f, fun t ht =>
      Lagrange.eval_interpolate_at_node (s := hfin.toFinset) (v := id) f
        (Set.injOn_id _) (hfin.mem_toFinset.2 ht)⟩
  have e : cfc f A = Polynomial.aeval A p := by
    rw [← cfc_polynomial p A hA]
    exact cfc_congr fun t ht => (hp t (Or.inl ht)).symm
  have e' : cfc f A' = Polynomial.aeval A' p := by
    rw [← cfc_polynomial p A' hA']
    exact cfc_congr fun t ht => (hp t (Or.inr ht)).symm
  have hpow : ∀ m : ℕ, A' ^ m * J = J * A ^ m := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ m ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc]
  rw [e, e', Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.sum_mul,
    Matrix.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, hpow]

/-- A function of a real matrix is symmetric. -/
private theorem assign_cfc_symm (f : ℝ → ℝ) (A : Matrix ι ι ℝ) (x z : ι) :
    cfc f A x z = cfc f A z x := by
  have h : IsSelfAdjoint (cfc f A) := cfc_predicate f A
  have h1 := congrFun (congrFun h.star_eq z) x
  rwa [star_apply, star_trivial] at h1

/-- A function with `f(0) = 0` of a matrix with support in `s × s` has support in `s × s`. -/
private theorem assign_cfc_supp {A : Matrix ι ι ℝ} {s : ι → Prop}
    (hs : ∀ x z, ¬ s z → A x z = 0) {f : ℝ → ℝ} (hf : f 0 = 0) (x z : ι) (hz : ¬ s z) :
    cfc f A x z = 0 := by
  classical
  by_cases hA : IsSelfAdjoint A
  · have h0 : A * diagonal (fun u => if s u then (0 : ℝ) else 1) =
        diagonal (fun u => if s u then (0 : ℝ) else 1) * (0 : Matrix ι ι ℝ) := by
      ext a b
      rw [mul_diagonal, Matrix.mul_zero, Matrix.zero_apply]
      split_ifs with h
      · rw [mul_zero]
      · rw [hs a b h, zero_mul]
    have h1 := congrFun (congrFun (assign_cfc_intertwine (.zero _) hA h0 f) x) z
    rw [cfc_apply_zero, hf, map_zero, Matrix.mul_zero, mul_diagonal, ite_eq_right hz, mul_one,
      Matrix.zero_apply] at h1
    exact h1
  · rw [cfc_apply_of_not_predicate A hA, Matrix.zero_apply]

/-- The installation in a metric with support in `s × s` has support in `s × s`. -/
private theorem assign_install_supp {A Φ : Matrix ι ι ℝ} {s : ι → Prop}
    (hs : ∀ x z, ¬ s z → A x z = 0) (x z : ι) (h : ¬ (s x ∧ s z)) :
    Anderson2D.CommonJump.install A Φ x z = 0 := by
  have hf : (fun t : ℝ => (Real.sqrt t)⁻¹) 0 = 0 := by simp
  unfold Anderson2D.CommonJump.install
  by_cases hz : s z
  · have hx : ¬ s x := fun hx => h ⟨hx, hz⟩
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [assign_cfc_symm, assign_cfc_supp hs hf u x hx, zero_mul]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [assign_cfc_supp hs hf u z hz, mul_zero]

/-- Installations agree on a block: `e` carries `s` injectively onto the support of the metric
`A'`, and the metrics and the blocks agree on `s` through `e`. -/
private theorem assign_install_eq {A Φ : Matrix ι ι ℝ} {A' Φ' : Matrix ι' ι' ℝ} {s : ι → Prop}
    {e : ι → ι'} (hinj : ∀ x z, s x → s z → e x = e z → x = z)
    (hs : ∀ x z, ¬ (s x ∧ s z) → A x z = 0)
    (hs' : ∀ y y', (¬ ((∃ x, s x ∧ e x = y) ∧ ∃ x, s x ∧ e x = y')) → A' y y' = 0)
    (hA : ∀ x z, s x → s z → A' (e x) (e z) = A x z)
    (hΦ : ∀ x z, s x → s z → Φ' (e x) (e z) = Φ x z) (x z : ι) (hx : s x) (hz : s z) :
    Anderson2D.CommonJump.install A' Φ' (e x) (e z) = Anderson2D.CommonJump.install A Φ x z := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J : Matrix ι' ι ℝ, J = of fun y x => if s x ∧ y = e x then 1 else 0 :=
    ⟨_, rfl⟩
  have hMJ : ∀ (M : Matrix ι' ι' ℝ) y u, (M * J) y u = if s u then M y (e u) else 0 := by
    intro M y u
    rw [hJ, Matrix.mul_apply]
    by_cases hu : s u
    · simp [hu]
    · simp [hu]
  have hJM : ∀ (M : Matrix ι' ι ℝ) u y, (Jᵀ * M) u y = if s u then M (e u) y else 0 := by
    intro M u y
    rw [hJ, Matrix.mul_apply]
    by_cases hu : s u
    · simp [hu]
    · simp [hu]
  have hsym : IsSelfAdjoint A ↔ IsSelfAdjoint A' := by
    have hiff : ∀ {ι₀ : Type _} (M : Matrix ι₀ ι₀ ℝ), IsSelfAdjoint M ↔ ∀ a b, M a b = M b a := by
      intro ι₀ M
      rw [isSelfAdjoint_iff, ← Matrix.ext_iff]
      simp only [star_apply, star_trivial]
      exact ⟨fun h a b => (h a b).symm, fun h a b => h b a⟩
    have hiff' : ∀ (M : Matrix ι' ι' ℝ), IsSelfAdjoint M ↔ ∀ a b, M a b = M b a := by
      intro M
      rw [isSelfAdjoint_iff, ← Matrix.ext_iff]
      simp only [star_apply, star_trivial]
      exact ⟨fun h a b => (h a b).symm, fun h a b => h b a⟩
    rw [hiff, hiff']
    constructor
    · intro h y y'
      by_cases hy : (∃ x, s x ∧ e x = y) ∧ ∃ x, s x ∧ e x = y'
      · obtain ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩ := hy
        rw [hA u v hu hv, hA v u hv hu, h]
      · rw [hs' y y' hy, hs' y' y fun h' => hy ⟨h'.2, h'.1⟩]
    · intro h u v
      by_cases hu : s u ∧ s v
      · rw [← hA u v hu.1 hu.2, ← hA v u hu.2 hu.1, h]
      · rw [hs u v hu, hs v u fun h' => hu ⟨h'.2, h'.1⟩]
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t => (Real.sqrt t)⁻¹ := ⟨_, rfl⟩
  have hf0 : f 0 = 0 := by simp [hf]
  by_cases hsa : IsSelfAdjoint A
  · have hAJ : A' * J = J * A := by
      ext y u
      rw [hMJ, hJ, Matrix.mul_apply]
      by_cases hu : s u
      · rw [ite_eq_left hu]
        by_cases hy : ∃ v, s v ∧ e v = y
        · obtain ⟨v, hv, rfl⟩ := hy
          rw [hA v u hv hu, Finset.sum_eq_single v]
          · simp [hv]
          · intro b _ hb
            have : ¬ (s b ∧ e v = e b) := fun h => hb (hinj v b hv h.1 h.2).symm
            simp [this]
          · simp
        · rw [hs' y (e u) fun h => hy h.1]
          refine (Finset.sum_eq_zero fun v _ => ?_).symm
          have : ¬ (s v ∧ y = e v) := fun h => hy ⟨v, h.1, h.2.symm⟩
          simp [this]
      · rw [ite_eq_right hu]
        exact (Finset.sum_eq_zero fun v _ => by rw [hs v u fun h => hu h.2, mul_zero]).symm
    have h1 := assign_cfc_intertwine hsa (hsym.1 hsa) hAJ f
    have h2 : Jᵀ * cfc f A' = cfc f A * Jᵀ := by
      have h3 := congrArg Matrix.transpose h1
      have t1 : (cfc f A')ᵀ = cfc f A' := by ext a b; exact assign_cfc_symm f A' b a
      have t2 : (cfc f A)ᵀ = cfc f A := by ext a b; exact assign_cfc_symm f A b a
      rwa [transpose_mul, transpose_mul, t1, t2] at h3
    have h4 : Jᵀ * (Anderson2D.CommonJump.install A' Φ' * J) =
        cfc f A * (Jᵀ * (Φ' * J)) * cfc f A := by
      unfold Anderson2D.CommonJump.install
      rw [← hf]
      calc Jᵀ * (cfc f A' * Φ' * cfc f A' * J) = (Jᵀ * cfc f A') * Φ' * (cfc f A' * J) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [h2, h1]
            simp only [Matrix.mul_assoc]
    have h5 := congrFun (congrFun h4 x) z
    rw [hJM, ite_eq_left hx, hMJ, ite_eq_left hz] at h5
    rw [h5]
    unfold Anderson2D.CommonJump.install
    rw [← hf]
    simp only [Matrix.mul_apply (M := cfc f A * _), Matrix.mul_apply (M := cfc f A)]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : s b
    · refine congrArg (· * cfc f A b z) (Finset.sum_congr rfl fun a _ => ?_)
      by_cases ha : s a
      · rw [hJM, ite_eq_left ha, hMJ, ite_eq_left hb, hΦ a b ha hb]
      · rw [assign_cfc_supp (fun u v hv => hs u v fun h => hv h.2) hf0 x a ha, zero_mul, zero_mul]
    · rw [assign_cfc_symm f A b z,
        assign_cfc_supp (fun u v hv => hs u v fun h => hv h.2) hf0 z b hb, mul_zero, mul_zero]
  · unfold Anderson2D.CommonJump.install
    rw [← hf, cfc_apply_of_not_predicate A hsa,
      cfc_apply_of_not_predicate A' fun h => hsa (hsym.2 h)]
    simp

end Block

/-! ### The windows -/

section Window

open Anderson2D.Host

/-- The tile starts increase with the tile index. -/
private theorem assign_start_mono {L k : ℕ} (hk : 0 < k) {i j : ℤ} (h : i ≤ j) :
    tileStart L k i ≤ tileStart L k j :=
  Int.ediv_le_ediv (by exact_mod_cast hk) (Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg L))

/-- The tile starts are periodic up to the shift `L`. -/
private theorem assign_start_period {L k : ℕ} (hk : 0 < k) (j m : ℤ) :
    tileStart L k (j + m * k) = tileStart L k j + m * L := by
  unfold tileStart
  rw [add_mul, mul_right_comm, Int.add_mul_ediv_right _ _ (by omega : (k : ℤ) ≠ 0)]

/-- A window of an axis is a union of tiles. -/
private theorem assign_axis_tile {L k : ℕ} [NeZero L] (hk : 4 ≤ k) (hkL : k ≤ L) (i : ℕ)
    {t t' : ZMod L} (h : tileOf L k t = tileOf L k t')
    (ht : (t - (tileStart L k ((i : ℤ) - 1) : ZMod L)).val < winLen L k i) :
    (t' - (tileStart L k ((i : ℤ) - 1) : ZMod L)).val < winLen L k i := by
  have hk0 : 0 < k := by omega
  have hT : 1 ≤ tileLen L k := Nat.div_pos hkL hk0
  obtain ⟨-, a1, a2⟩ := tileOf_spec (L := L) (by omega : 1 ≤ k) t
  obtain ⟨-, b1, b2⟩ := tileOf_spec (L := L) (by omega : 1 ≤ k) t'
  rw [← h] at b1 b2
  obtain ⟨-, -, w3⟩ := winLen_bounds (L := L) hk i
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = tileStart L k ((i : ℤ) - 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (tileOf L k t : ℤ) := ⟨_, rfl⟩
  rw [← hb] at a1 a2 b1 b2
  rw [← hS] at ht ⊢
  obtain ⟨v, hv⟩ : ∃ v : ℕ, v = (t - (S : ZMod L)).val := ⟨_, rfl⟩
  rw [← hv] at ht
  have hdvd : (L : ℤ) ∣ S + v - t.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hv, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  obtain ⟨m, hm⟩ := hdvd
  have hm' : S + v = t.val + m * L := by linarith [mul_comm (L : ℤ) m]
  have p1 := assign_start_period (L := L) hk0 b m
  have p2 := assign_start_period (L := L) hk0 (b + 1) m
  have hwin : (winLen L k i : ℤ) = tileStart L k ((i : ℤ) + 2) - S := by
    have h1 := assign_start_mono (L := L) hk0 (show (i : ℤ) - 1 ≤ i + 2 by omega)
    unfold winLen
    omega
  have hlo : (i : ℤ) - 1 ≤ b + m * k := by
    by_contra hc
    have h1 := assign_start_mono (L := L) hk0 (show b + 1 + m * k ≤ (i : ℤ) - 1 by omega)
    omega
  have hhi : b + 1 + m * k ≤ (i : ℤ) + 2 := by
    by_contra hc
    have h1 := assign_start_mono (L := L) hk0 (show (i : ℤ) + 2 ≤ b + m * k by omega)
    omega
  have h1 := assign_start_mono (L := L) hk0 hlo
  have h2 := assign_start_mono (L := L) hk0 hhi
  have e : t' - (S : ZMod L) = ((t'.val + m * L - S : ℤ) : ZMod L) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_self]
    ring
  have h3 : ((t' - (S : ZMod L)).val : ℤ) = t'.val + m * L - S := by
    rw [e, ZMod.val_intCast]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  omega

/-- A window is a union of tiles. -/
private theorem assign_win_tile {L k : ℕ} [NeZero L] (hk : 4 ≤ k) (hkL : k ≤ L) (a : ℕ × ℕ)
    {x z : Site L} (h1 : tileOf L k x.1 = tileOf L k z.1) (h2 : tileOf L k x.2 = tileOf L k z.2)
    (hx : inWindow L k a x) : inWindow L k a z :=
  ⟨assign_axis_tile hk hkL _ h1 hx.1, assign_axis_tile hk hkL _ h2 hx.2⟩

/-- On a window the axis map keeps equality and the unit step, when the tiles have at least two
sites. -/
private theorem assign_axis_step {L k np : ℕ} [NeZero L] [NeZero np] (hk : 4 ≤ k)
    (hT : 2 ≤ tileLen L k) (hnp : np = 6 * tileLen L k) (i : ℕ) {s t : ZMod L}
    (hs : (s - (tileStart L k ((i : ℤ) - 1) : ZMod L)).val < winLen L k i)
    (ht : (t - (tileStart L k ((i : ℤ) - 1) : ZMod L)).val < winLen L k i) :
    (axisEmb L k np i t = axisEmb L k np i s ↔ t = s) ∧
      (axisEmb L k np i t = axisEmb L k np i s + 1 ↔ t = s + 1) := by
  obtain ⟨w1, w2, w3⟩ := winLen_bounds (L := L) hk i
  obtain ⟨S, hS⟩ : ∃ S : ZMod L, S = (tileStart L k ((i : ℤ) - 1) : ZMod L) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = (np - winLen L k i) / 2 := ⟨_, rfl⟩
  unfold axisEmb
  rw [← hS] at hs ht ⊢
  rw [← hp]
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = (s - S).val := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ, v = (t - S).val := ⟨_, rfl⟩
  have es : s = S + (u : ZMod L) := by rw [hu, ZMod.natCast_zmod_val]; ring
  have et : t = S + (v : ZMod L) := by rw [hv, ZMod.natCast_zmod_val]; ring
  rw [← hu] at hs
  rw [← hv] at ht
  rw [← hu, ← hv]
  have hcast : ∀ {N : ℕ} {a b : ℕ}, a < N → b < N → ((a : ZMod N) = (b : ZMod N) ↔ a = b) := by
    intro N a b ha hb
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  constructor
  · rw [hcast (by omega) (by omega), es, et, add_right_inj, hcast (by omega) (by omega)]
    omega
  · have e1 : (((u + p : ℕ) : ZMod np)) + 1 = ((u + p + 1 : ℕ) : ZMod np) := by push_cast; ring
    have e2 : S + (u : ZMod L) + 1 = S + ((u + 1 : ℕ) : ZMod L) := by push_cast; ring
    rw [e1, hcast (by omega) (by omega), es, et, e2, add_right_inj,
      hcast (by omega) (by omega)]
    omega

/-- The hopping matrices of the host and of a primary square agree on the window. -/
private theorem assign_hopping_window {L k np : ℕ} [NeZero L] [NeZero np] (hk : 4 ≤ k)
    (hT : 2 ≤ tileLen L k) (hnp : np = 6 * tileLen L k) (a : ℕ × ℕ) {x z : Site L}
    (hx : inWindow L k a x) (hz : inWindow L k a z) :
    Anderson2D.hopping np (primEmb L k np a x) (primEmb L k np a z) = Anderson2D.hopping L x z := by
  rw [host_hopping_apply, host_hopping_apply]
  simp only [primEmb, (assign_axis_step hk hT hnp a.1 hx.1 hz.1).1,
    (assign_axis_step hk hT hnp a.1 hx.1 hz.1).2, (assign_axis_step hk hT hnp a.1 hz.1 hx.1).2,
    (assign_axis_step hk hT hnp a.2 hx.2 hz.2).1, (assign_axis_step hk hT hnp a.2 hx.2 hz.2).2,
    (assign_axis_step hk hT hnp a.2 hz.2 hx.2).2]

end Window

/-! ### The host against its primary matrices -/

/-- The installed correction by entries: `0` between two cells, the installation of the cell on
one cell. -/
private theorem assign_corr_apply {Ω : Type} {l : ℕ} [NeZero l] (c : StageCorr' l Ω κ) (j : ℕ)
    (ω : Ω) (x z : Site l) :
    (c.cell j x ≠ c.cell j z → stageCorrE' c j ω x z = 0) ∧
    (c.cell j x = c.cell j z → stageCorrE' c j ω x z =
      Anderson2D.CommonJump.install (cellBlock (c.cell j) (c.cell j x) (c.V j ω (c.cell j x)))
        ((1 / 2 : ℝ) • (c.Φ j ω (c.cell j x) + (c.Φ j ω (c.cell j x))ᵀ)) x z) := by
  classical
  have h0 : ∀ q, ¬ (c.cell j x = q ∧ c.cell j z = q) →
      Anderson2D.CommonJump.install (cellBlock (c.cell j) q (c.V j ω q))
        ((1 / 2 : ℝ) • (c.Φ j ω q + (c.Φ j ω q)ᵀ)) x z = 0 := fun q hq => by
    refine assign_install_supp (s := fun u => c.cell j u = q) (fun u v hv => ?_) x z hq
    simp only [cellBlock, of_apply]
    exact ite_eq_right fun h => hv h.2
  constructor
  · intro h
    rw [stageCorrE', Matrix.sum_apply]
    exact Finset.sum_eq_zero fun q _ => h0 q fun hq => h (hq.1.trans hq.2.symm)
  · intro h
    rw [stageCorrE', Matrix.sum_apply]
    exact Finset.sum_eq_single_of_mem (c.cell j x)
      (Finset.mem_image_of_mem _ (Finset.mem_univ x)) fun q _ hq => h0 q fun h' => hq h'.1.symm

/-- The installed corrections of the host and of a primary square agree on the window. -/
private theorem assign_corr_window {Ω I : Type} (hk : 4 ≤ k) (hkL : k ≤ L)
    (hnp : np = 6 * Host.tileLen L k) {A : Asg L k np n Ω κ I} (hA : WinAsg A) (ω : Ω) (j : ℕ)
    (a : Tl k) {x z : Site L} (hx : Host.inWindow L k (ix a) x)
    (hz : Host.inWindow L k (ix a) z) :
    stageCorrE' (A.cp a) j ω (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) =
      stageCorrE' A.c j ω x z := by
  obtain ⟨hc1, hc2', hc3'⟩ := hA.cells j
  have hc2 : ∀ u, Host.inWindow L k (ix a) u →
      (A.cp a).cell j (Host.primEmb L k np (ix a) u) = A.c.cell j u := hc2' a
  have hc3 : ∀ y, (∀ u, Host.inWindow L k (ix a) u → Host.primEmb L k np (ix a) u ≠ y) →
      ∀ u, (A.cp a).cell j y ≠ A.c.cell j u := hc3' a
  have ex := hc2 x hx
  have ez := hc2 z hz
  by_cases h : A.c.cell j x = A.c.cell j z
  · rw [(assign_corr_apply A.c j ω x z).2 h, (assign_corr_apply (A.cp a) j ω _ _).2
      (by rw [ex, ez, h]), ex]
    obtain ⟨q, hq⟩ : ∃ q, q = A.c.cell j x := ⟨_, rfl⟩
    have hwin : ∀ u, A.c.cell j u = q → Host.inWindow L k (ix a) u := by
      intro u hu
      have h1 := hc1 x u (by rw [hu, hq])
        (⟨Host.tileOf L k x.1, (Host.tileOf_spec (by omega : 1 ≤ k) x.1).1⟩,
          ⟨Host.tileOf L k x.2, (Host.tileOf_spec (by omega : 1 ≤ k) x.2).1⟩) ⟨rfl, rfl⟩
      exact assign_win_tile hk hkL (ix a) h1.1.symm h1.2.symm hx
    rw [← hq]
    refine assign_install_eq (s := fun u => A.c.cell j u = q) (fun u v hu hv huv => ?_)
      (fun u v huv => ?_) (fun y y' hy => ?_) (fun u v hu hv => ?_) (fun u v hu hv => ?_) x z
      hq.symm (by rw [← h, hq])
    · exact Host.primEmb_injOn hk hkL hnp (ix a) (hwin u hu) (hwin v hv) huv
    · simp only [cellBlock, of_apply]
      exact ite_eq_right huv
    · simp only [cellBlock, of_apply]
      refine ite_eq_right fun hyy => hy ?_
      have key : ∀ y, (A.cp a).cell j y = q →
          ∃ u, A.c.cell j u = q ∧ Host.primEmb L k np (ix a) u = y := by
        intro y hy
        by_contra hcon
        have h1 : ∀ u, Host.inWindow L k (ix a) u → Host.primEmb L k np (ix a) u ≠ y := by
          intro u hu huy
          exact hcon ⟨u, by rw [← hc2 u hu, huy, hy], huy⟩
        exact hc3 y h1 x (by rw [hy, hq])
      exact ⟨key y hyy.1, key y' hyy.2⟩
    · have h1 := hA.metp ω j a u v (hwin u hu) (by rw [hu, hv])
      rw [hu] at h1
      simp only [cellBlock, of_apply]
      rw [ite_eq_left ⟨by rw [hc2 u (hwin u hu), hu], by rw [hc2 v (hwin v hv), hv]⟩,
        ite_eq_left ⟨hu, hv⟩, h1]
    · have h1 := hA.phip ω j a u u v (hwin u hu) rfl (by rw [hu, hv])
      have h2 := hA.phip ω j a u v u (hwin u hu) (by rw [hu, hv]) rfl
      rw [hu] at h1 h2
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, h1, h2]
  · rw [(assign_corr_apply A.c j ω x z).1 h, (assign_corr_apply (A.cp a) j ω _ _).1
      (by rw [ex, ez]; exact h)]

/-- The agreement on the shared windows, §25.2 [sub:common-path-2] and §32.3 [sub:admission-4]: at
`s_w` every primary matrix is the host matrix on its window, for every rule of the blocks. -/
theorem glue_agree {Ω I : Type} (hk : 4 ≤ k) (hkL : 2 * k ≤ L) (hnp : np = 6 * Host.tileLen L k)
    {F : Fr n} {A : Asg L k np n Ω κ I} (hA : WinAsg A) (Yo : ℝ) (ω : Ω) (a : Tl k)
    (x z : Site L) (hx : Host.inWindow L k (ix a) x) (hz : Host.inWindow L k (ix a) z) :
    A.prim Yo F ω a (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) =
      A.host Yo F ω x z := by
  have hkL' : k ≤ L := by omega
  have hT : 2 ≤ Host.tileLen L k := by
    unfold Host.tileLen
    exact (Nat.le_div_iff_mul_le (by omega)).2 hkL
  have hxz : Host.primEmb L k np (ix a) x = Host.primEmb L k np (ix a) z ↔ x = z :=
    ⟨fun h => Host.primEmb_injOn hk hkL' hnp (ix a) hx hz h, fun h => by rw [h]⟩
  have hX : gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf (A.Gp ω a)) (Host.primEmb L k np (ix a) x) =
      gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf (A.G ω)) x := by
    unfold gridX ptOf
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hA.draws ω a i x hx]
  rw [Asg.prim, Asg.host, host_ref_apply, host_ref_apply, hX,
    assign_hopping_window hk hT hnp (ix a) hx hz,
    Finset.sum_congr rfl fun j _ => assign_corr_window hk hkL' hnp hA ω j a hx hz]
  simp only [hxz]

end AndersonEdge
