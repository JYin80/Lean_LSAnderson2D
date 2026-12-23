module

public import Anderson2D.Assign.Prefix
public import Anderson2D.Assign.Local
public import Anderson2D.Assign.Average
public import Anderson2D.HostWarm.Resid
public import Anderson2D.Assign.Frame
public import Anderson2D.Assign.RunEnd
public import Anderson2D.Assign.RunMom
public import Anderson2D.Assign.RunDraw

/-!
# The simultaneous assignment

The assignment of the shared draws for all masks at once, §§27.3 and 27.4.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

variable {n : ℕ}

variable {L k np : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ I : Type} [Fintype I]
  {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero k] [Fintype I] in
/-- The blocks of the host at a join read the pasts and the displacements before the join. -/
private theorem run_host_past {C : Run_Cfg L k np n κ I} (hm : StrictMono C.F.k)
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

omit [Fintype I] in
/-- The blocks and the draws at a join are measurable in the values of the stages up to it. -/
private theorem run_asg_meas {C : Run_Cfg L k np n κ I} (hC : C.OK) (mk : Finset (Tl k))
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
  have hhost := fun ω => run_host_past (C := C) hm mk j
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

/-- The simultaneous assignment for all masks: from a local run with rejection `e^{−H_rej}/2` on
the primary square, an auxiliary run with success at least `1/2` for each member of a finite
family, cells with the geometry of §15.1 and rich seeds. -/
theorem assign_all (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k) (F : Fr n)
    {cY : ℝ} (hF : F.OK cY) (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (hS : SeedRich F Ωs P) [Fintype κ] (cH : ℕ → Site L → κ) (cP : ℕ → Tl k → Site np → κ)
    (hcell : ∀ j, CellMatch L k np (cH j) (cP j)) (Cc : ℝ)
    (hgeo : ∀ j ≤ F.N, ∀ (a : Tl k) (h : Hist np n κ), CellGeom (h.pre F j) (cP j a) Cc)
    (la : I → Tl k) (lev : I → ℕ) (W : HistProp np n) (Wx : I → HistProp np n) (Hact Hrej : ℝ)
    (hact : 0 ≤ Hact) (hrej : 9 * Real.exp (-Hrej / 2 ^ 19) ≤ 1 / 2)
    (hpW : PastProp F W) (hpWx : ∀ i, PastProp F (Wx i))
    (hW : LocalRun np F Cc (Real.exp (-Hrej) / 2) W)
    (hWx : ∀ i, LocalRun np F Cc (1 / 2) (Wx i)) :
    ∃ (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I)
      (Aw : Set (GridSpace (Site L) n Ωs)), AsgOut F Hact Hrej la lev W Wx P As Aw ∧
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
  obtain ⟨Good, g1, g2, g3⟩ := run_sets hC hF hgeo (Sum.elim (fun _ => W) Wx)
    (by rintro (a | i); exacts [hpW, hpWx i])
    (Sum.elim (fun _ => Real.exp (-Hrej) / 2) fun _ => 1 / 2) (by
      rintro (a | i)
      · exact fresh_run F hF hr1 hW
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
    (∀ u, (Sum.elim (fun _ => W) Wx : Tl k ⊕ I → HistProp np n) u κ (run_hist (run_cell C u)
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
  refine ⟨As, ξ ⁻¹' T, ⟨fun mk => ?_, fun mk j hj => ?_, ⟨hξN hTm, ?_⟩, fun ω hω mk => ?_,
    fun mk mk' a j hj hmk ω i x hi hx => ?_, fun q mt hq => ?_⟩, fun mk j => ⟨rfl, fun a => rfl⟩⟩
  · exact run_isAsg hC mk natD _ _ fun ω a i x hx => run_rd_emb hC (zz mk ω) a i x hx
  · refine @run_asg_meas _ _ _ _ _ _ _ _ _ C hC mk _ (gridPast (F.k j)) natD (zz mk) j
      (fun s hs => ?_) fun ω i hi => hD mk ω i (hkN hj hi)
    refine @run_zz_meas _ _ _ _ _ _ _ _ _ _ Y hY ret hr mk _ (gridPast (F.k j)) ξ s
      fun s' hs' => ?_
    refine (x2 s').mono (gridPast_mono (hm.monotone ?_)) le_rfl
    rcases hs'.eq_or_lt with h | h
    · rw [run_rk_inj h]
      exact hs
    · exact (show (s'.1 : ℕ) ≤ s.1 from run_rk_stage h).trans hs
  · rw [x1.measure_preimage hTm.nullMeasurableSet, hT1]
  · obtain ⟨h1, h2⟩ := hTR hω mk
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
    exact ⟨fun a => hpW κ _ _ (hag (Sum.inl a) _ rfl (fun _ _ => rfl) rfl) (h1 (Sum.inl a)),
      fun i => hpWx i κ _ _ (hag (Sum.inr i) _ rfl (fun _ _ => rfl) rfl) (h1 (Sum.inr i)), h2⟩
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
      congr 1
      funext x
      refine (run_stEnd_sub F j (natD ω) _ x).symm.trans (run_stEnd_congr F j fun i _ hi => ?_)
      exact congrFun (hD (smask k q S) ω i (hkN (Nat.lt_succ_iff.1 j.isLt) hi)) x
    simp only [chg, run_cg, h1]
    rfl

end Anderson2D.Assign
