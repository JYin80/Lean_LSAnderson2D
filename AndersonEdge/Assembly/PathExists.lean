module

public import AndersonEdge.Assembly.PathStart
public import AndersonEdge.Assembly.Units
public import AndersonEdge.Common.WarmStart
public import AndersonEdge.Lists.WarmClosed

/-!
# The path on a host

§43.2 [sub:joint-2]: the path with all its structural properties and the record at `s_w`, from the
selection of §§32 and 33, the sites of §36 and the grid of the schedule.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign Anderson2D.Spatial
open Anderson2D.Forest Anderson2D.Stage AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The lists of a rule on one host as one finite family of §25.2 [sub:common-path-2]. -/
theorem rule_listFam {𝒲 : ListRule} {H : HostPar} {l : ℕ} [NeZero l] (hu : 1 < H.u)
    (hh : 0 < H.h) (hW : 𝒲.At H l) (B : ℝ) (hB : 0 ≤ B) :
    (𝒲.fam H l).Finite ∧ ∀ [Fintype {s // s ∈ 𝒲.fam H l}],
      ListFam H.h H.u B 𝒲.κ⁻¹ 𝒲.κ 𝒲.κ (𝒲.κ * (1 + (gluePow B + 1)))
        (fun s : {s // s ∈ 𝒲.fam H l} => s.1.1) fun s => s.1.2 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (∑ x : Site l, H.h * (torusDist x 0 : ℝ)) hu
  have hl : ∀ x : Site l, H.h * (torusDist x 0 : ℝ) ≤ H.u ^ (m : ℝ) := fun x => by
    rw [Real.rpow_natCast]
    exact (Finset.single_le_sum (f := fun x : Site l => H.h * (torusDist x 0 : ℝ))
      (fun x _ => mul_nonneg hh.le (Nat.cast_nonneg _)) (Finset.mem_univ x)).trans hm.le
  have hne : ∀ s ∈ 𝒲.fam H l, ∃ x j, s.2 x j ≠ 0 := by
    intro s hs
    obtain ⟨-, h2, -⟩ := hW.cols s hs
    obtain ⟨j, -⟩ : ∃ j : Fin s.1, True := ⟨⟨0, (hW.len s hs).1⟩, trivial⟩
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((h2 j).trans_ne one_ne_zero)
    exact ⟨x, j, hx⟩
  refine ⟨?_, ?_⟩
  · refine Set.Finite.subset ((Finset.range (⌈𝒲.κ * H.u * scaleD H.u ^ (-(4 / 100) : ℝ)⌉₊ + 1)
      ).finite_toSet.biUnion fun k _ => (hW.count m (Nat.cast_nonneg _) 0 k).1) fun s hs => ?_
    refine Set.mem_biUnion (x := s.1) ?_ ⟨hs, rfl, ?_⟩
    · have := (hW.len s hs).2
      have h2 : s.1 ≤ ⌈𝒲.κ * H.u * scaleD H.u ^ (-(4 / 100) : ℝ)⌉₊ := by
        exact_mod_cast this.trans (Nat.le_ceil _)
      simpa using Nat.lt_succ_of_le h2
    · obtain ⟨x, j, hx⟩ := hne s hs
      exact ⟨x, j, hx, hl x⟩
  · intro _
    refine ⟨fun s => ?_, fun s => hW.cols _ s.2, fun x₀ k => ?_⟩
    · obtain ⟨h2, h3⟩ := hW.len _ s.2
      refine ⟨h2, h3.trans (le_of_eq ?_)⟩
      unfold glueBase scaleD; norm_num
    · have h2 := (hW.count (gluePow B + 1) (by unfold gluePow; positivity) x₀ k)
      refine le_trans ?_ h2.2
      rw [← Nat.card_coe_set_eq]
      have := h2.1.to_subtype
      refine Nat.cast_le.2 (Nat.card_le_card_of_injective
        (fun i => (⟨i.1.1, i.1.2, i.2.1, i.2.2⟩ : {s ∈ 𝒲.fam H l | s.1 = k ∧
          s.Near H.h (H.u ^ (gluePow B + 1)) x₀})) fun a b hab => ?_)
      exact Subtype.ext (Subtype.ext (Subtype.mk.inj hab))

/-- **The path on a host and its start at `s_w`**, the premise of §43 [sec:joint] on the path. The
width `u^{C_d}` of the supertiles is chosen before the power `κ`; the selection and the sparse event
fail with probability `e^{−(A₀+6)T}` each, and so do the sites. -/
theorem path_exists : PathStmt := by
  classical
  intro A₀ J hA hJ
  obtain ⟨C₀, B, d₀, Cd, b', B', CP, c, Ckw, hC₀, hB, hd₀, hok, hq, hlow, hr, hstart⟩ :=
    start_order edgeLists_holds (A₀ + 5) 1 1 (by linarith) one_pos one_pos (lowOrders lastLevel)
      (lowOrders_ok _)
  obtain ⟨𝒞, h𝒞, hsites⟩ := sites_exist
  obtain ⟨Cm, hCm⟩ : ∃ Cm, Cm = max Cd 0 := ⟨_, rfl⟩
  have hCm0 : 0 ≤ Cm := hCm ▸ le_max_right _ _
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = max 150 (Cm + 2) := ⟨_, rfl⟩
  have hκ : 150 ≤ κ := hκd ▸ le_max_left _ _
  have hκ' : Cm + 2 ≤ κ := hκd ▸ le_max_right _ _
  obtain ⟨w, hw, hstart⟩ := hstart κ
  refine ⟨1 / 64, κ, C₀, C₀ / 60, 𝒞, w, c, Ckw, by norm_num, by linarith, h𝒞 κ hκ, hw,
    ⟨hok, hq, hlow, hr.1, hr.2.1⟩, fun k => ?_⟩
  obtain ⟨q₁, hq₁, hstart⟩ := hstart k
  refine ⟨q₁, hq₁, fun e₀ he he' 𝒲 hW => ?_⟩
  have hκW : 0 < 𝒲.κ := one_pos.trans_le hW.1
  obtain ⟨cw, Cw, hcw, hCw, hstart⟩ := hstart (e₀ / 2) (by linarith) (by linarith) 𝒲.κ⁻¹ 𝒲.κ 𝒲.κ
    (𝒲.κ * (1 + (gluePow B + 1))) (inv_pos.2 hκW) hκW hκW (by unfold gluePow; positivity)
  obtain ⟨cV, CL₀, C4₀, hcV, hCL₀, hframes⟩ := frames_exist cw Cw hcw hCw
  refine ⟨cV, CL₀, C4₀, hcV, fun K k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 ε Dt hε hDt => ?_⟩
  obtain ⟨c₁, hc₁, hgrid⟩ := schedule_grid hJ hε
  have hJ0 : 0 < 11 + 2 * J := by linarith
  have hA0 : 0 < A₀ + 25 := by linarith
  refine ⟨min c₁ (min (1 / (2 * (11 + 2 * J))) (1 / (256 * (A₀ + 25)))), by positivity,
    fun cs hcs hcs' N0 AF => ?_⟩
  simp only [le_min_iff] at hcs'
  obtain ⟨hc1, hc2, hc3⟩ := hcs'
  have hcJ : (11 + 2 * J) * cs ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hc2; linarith
  have hcs1 : cs ≤ 1 := by nlinarith
  have hcA : cs < 1 / (128 * (A₀ + 5 + 20)) := by
    refine hc3.trans_lt (one_div_lt_one_div_of_lt (by linarith) (by linarith))
  obtain ⟨C, Mo, Ck, u₁, hstart⟩ := hstart cs hcs hcs1 hcA
  obtain ⟨sc, hsc⟩ : ∃ sc : SelConst,
      sc = ⟨A₀ + 5, 1, Cm, b', B', e₀ / 2, CP, C, Mo, Ck⟩ := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂, hgrid⟩ := hgrid cs hcs hc1
  obtain ⟨u₃, hu₃, hscale⟩ := host_scale hJ hcs hcs le_rfl hcJ
  obtain ⟨u₄, hu₄, htiles⟩ := path_tiles hCm0 hκ'
  obtain ⟨u₅, -, hresid⟩ := path_resid (Cd := Cm) (Cw := Cm) (κ := κ) (by linarith) ⟨hcs, hcs1⟩ sc
    (by rw [hsc]) (by rw [hsc]; change 1 ≤ A₀ + 5; linarith) (by rw [hsc]; exact one_pos)
  obtain ⟨u₆, -, hcent⟩ := path_centers (Cd := Cm) (Cw := Cm) (κ := κ) ⟨hκ, hκ', hκ'⟩ hCm0
    ⟨hcs, hcs1⟩ sc (by rw [hsc]) (by rw [hsc]; change 1 ≤ A₀ + 5; linarith)
    (by rw [hsc]; exact one_pos)
  obtain ⟨u₇, -, hrec⟩ := start_rec κ C₀ hC₀ c k (Ckw k) w sc (by rw [hsc]; exact half_pos he)
    hr.2.2 hw
  obtain ⟨u₈, -, hsites⟩ := hsites (A₀ + 6) Cm cs 𝒲 (by linarith) hcs hW
  obtain ⟨u₉, -, hsparse⟩ := sparse_prob (A₀ + 4) Cm cs (by linarith) hCm0 ⟨hcs, hcs1⟩
  obtain ⟨hκW1, u₁₀, hWat⟩ := hW
  refine ⟨min (1 / 2) d₀, max (max (max u₁ u₂) (max u₃ u₄)) (max (max (max u₅ u₆) (max u₇ u₈))
    (max (max u₉ u₁₀) (1 / cs))), lt_min (by norm_num) hd₀, fun H l _ hu hH => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨v1, v2⟩, v3, v4⟩, ⟨⟨v5, v6⟩, v7, v8⟩, ⟨v9, v10⟩, v11⟩ := hu
  have hT : H.T = cs * H.u := hH.time
  have hu2 : 2 ≤ H.u := hu₄.trans v4
  have hu0 : 0 < H.u := by linarith
  have hT1 : 1 ≤ H.T := by
    rw [div_le_iff₀ hcs] at v11; rw [hT]; linarith
  have hη : min (1 / 2) d₀ ≤ 1 / 2 := min_le_left _ _
  obtain ⟨hscl, -, hphys⟩ := hscale H l _ hη v3 hH
  have hphys : PhysScale 1 d₀ H.u H.T H.M H.d H.h l :=
    ⟨hphys.clock, hphys.grid, hphys.energy.trans (min_le_right _ _), hphys.side⟩
  have hh : 0 < H.h := hscl.base.mesh.1
  have hWl := hWat H l v10
  -- the grid, the native potential and the seeds at `s_w`
  obtain ⟨n, g, n₀, nd, G, hNG, hnodes, htimes, hcells⟩ := hgrid H l _ hη v2 hH N0 AF Dt
  have hn0 : n₀ < nd 0 := hnodes.1
  have hn1 : nd 0 < nd 1 := hnodes.2.1 0 (Nat.zero_le _)
  have hinc : ∀ j ≤ lastLevel + 1, nd (lastLevel + 1 - j) ≤ n := by
    intro j
    induction j with
    | zero => exact fun _ => hnodes.2.2.1.le
    | succ j ih =>
      intro h
      have h1 := hnodes.2.1 (lastLevel + 1 - (j + 1)) (by omega)
      rw [show lastLevel + 1 - (j + 1) + 1 = lastLevel + 1 - j by omega] at h1
      exact h1.le.trans (ih (by omega))
  have hnn : nd 1 ≤ n := by
    have := hinc lastLevel (by omega)
    rwa [show lastLevel + 1 - lastLevel = 1 by omega] at this
  have hz : physTime g H.h n₀ = 0 := by obtain ⟨_, _, h⟩ := hNG; exact h.start.2
  obtain ⟨S₁, hS₁⟩ := native_past (l := l) (Ωs := fun _ => ℕ → ℝ) (fun _ => seqLaw) g (u := H.u)
    (h := H.h) (by linarith) hh hn0.le hz ⟨htimes.1, by omega, id, measurable_id, Measure.map_id⟩
  -- the selection for the lists of the rule
  obtain ⟨hfin, hfam⟩ := rule_listFam (by linarith : 1 < H.u) hh hWl B (by linarith)
  have hft : Fintype {s // s ∈ 𝒲.fam H l} := hfin.fintype
  obtain ⟨l', hl', W, hhost, hcen, hgeo, hsel, hleg⟩ := hstart H.u H.T H.M H.d H.h l v1 hT hphys
    {s // s ∈ 𝒲.fam H l} (fun s => s.1.1) (fun s => s.1.2) hfam n (fun _ => ℕ → ℝ)
    (fun _ => seqLaw) (nd 0) (nativeX g (1 / H.u) n₀ (nd 0)) S₁ hS₁
  have hgeo' : HybGeom (H.u ^ Cm) H.T W :=
    { hgeo with width := hgeo.width.trans (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (hCm ▸ le_max_left _ _)) }
  have hq0 : NeZero W.q := ⟨by have := hgeo.tiles.2.2.1; omega⟩
  obtain ⟨F, hF, hFx⟩ := super_tiles hgeo' hsel.charge.super
  rw [hhost.2.2] at hF
  obtain ⟨nb, bx, nom, lab, sel, E, hs1, hs2, hs3⟩ := hsites H l (TileIndex W.q W.q) F v8 hT
    hscl.base.log_le hF
  have hgt : gridTime g n₀ = -(2 * Real.log H.h) := by unfold physTime at hz; linarith
  obtain ⟨hl1, hl2⟩ := stdNative_law (l := l) (Ωs := fun _ => ℕ → ℝ) (fun _ => seqLaw) g hu0 hh
    (hn0.trans hn1) hnn hgt
  have hout := hs2 _ (gridPast (nd 1)) (gridMeasure fun _ => seqLaw) _ hl2 hl1
    (hl2.mono (gridPast_le _) le_rfl).aemeasurable
  -- the event of the selection with the sparse event
  obtain ⟨Sp, hSp⟩ : ∃ Sp, Sp = {ω | SparseAt W (Real.exp (100 * insertTime H.u))
      (sparseCount (A₀ + 4) H.T H.u) ω} := ⟨_, rfl⟩
  have hSpm : MeasurableSet[gridPast (nd 0)] Sp := by
    rw [hSp]; exact sparse_meas W hsel.meas.2.2.2.2.2 _ _
  have hu' : ENNReal.ofReal (Real.exp (-((A₀ + 5 + 1) * H.T))) = failUnit (A₀ + 1) H := by
    rw [(failUnit_succ A₀ H).1]; ring_nf
  have hAp : gridMeasure (fun _ => seqLaw) (W.A ∩ Sp)ᶜ ≤ 2 * failUnit (A₀ + 1) H := by
    have h1 := hsel.event.2
    have h2 := hsparse _ (gridMeasure fun _ => seqLaw) l l' (1 : ℝ) H.T W
      (by rw [hhost.1]; exact v9) (by rw [hhost.1]; exact hT) (by rw [hhost.1]; exact hgeo')
      hsel.charge
    rw [hhost.1, show A₀ + 4 + 2 = A₀ + 5 + 1 by ring] at h2
    rw [Set.compl_inter, two_mul, ← hu']
    refine (measure_union_le _ _).trans (add_le_add h1 (le_trans (measure_mono ?_) h2))
    rw [hSp]; exact fun ω hω => hω
  have hAn : (W.A ∩ Sp).Nonempty := by
    refine Set.ne_empty_iff_nonempty.1 fun h0 => ?_
    have := Assign.run_grid_prob (ι := Site l) (n := n) (Ωs := fun _ => ℕ → ℝ) fun _ => seqLaw
    rw [h0, Set.compl_empty, measure_univ, (failUnit_succ A₀ H).1] at hAp
    have h3 : (2 : ENNReal) * ENNReal.ofReal (Real.exp (-((A₀ + 6) * H.T))) =
        ENNReal.ofReal (2 * Real.exp (-((A₀ + 6) * H.T))) := by
      rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    have h4 : 2 * Real.exp (-((A₀ + 6) * H.T)) < 1 := by
      have h5 : Real.exp (-((A₀ + 6) * H.T)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by nlinarith)
      have := Real.exp_neg_one_lt_d9
      linarith
    rw [h3] at hAp
    exact absurd hAp (not_le.2 (by rw [ENNReal.ofReal_lt_one]; exact h4))
  obtain ⟨D, hq1, hD, ⟨F', lab', E', hSi⟩, hDp, hDn, hDG, hDl, hDg, hDN, hDt, hDc⟩ :
      ∃ (D : PathSel l l' n fun _ => ℕ → ℝ) (_ : NeZero D.W.q), D.SelOk H sc ∧
        (∃ F lab E, D.SiteOk H (A₀ + 6) Cm 𝒞 (K.rule.bad H D.τ l) F lab E) ∧
        gridMeasure D.P D.Aᶜ ≤ 2 * failUnit (A₀ + 1) H ∧ D.A.Nonempty ∧
        D.G 0 = liftCells D.W.a₀ D.W.part ∧
        (∀ (mk : GridSpace (Site l) n (fun _ => ℕ → ℝ) → Finset (Tl D.W.k))
          (L : Leg l n fun _ => ℕ → ℝ), L.AtMask (D.X₀ H) D.W mk C₀ sc.e₀ → L.Low c ∧
            L.High k (Ckw k) ∧ (L.m₀ = D.W.m + (liftShift D.W.h D.W.h' : ℂ) →
              ∀ ω ∈ L.A, WarmState w H.u H.h L.m₀ (L.dat ω 0)) ∧
            ∀ ω ∈ L.A, KernelStart (L.dat ω 0) (C₀ / 60) (60 * Real.log H.u)
                (-(2 * Real.log H.h)) ∧
              ∀ s : {s // s ∈ 𝒲.fam H l}, ListOut (L.dat ω 0) s.1.2 cw Cw) ∧
        (∃ Ng x : ℝ, NodeGrid ε l H.u H.h (4 - H.d) H.T Ng x N0 AF Dt D.g D.n₀) ∧
        (D.n₀ < D.nd 0 ∧ (∀ m ≤ lastLevel, D.nd m < D.nd (m + 1)) ∧ D.nd (lastLevel + 1) < n ∧
          ∀ m, lastLevel < m → D.nd m = D.nd (lastLevel + 1)) ∧
        (physTime D.g H.h (D.nd 0) = 60 * Real.log H.u ∧
          (insertTime H.u ≤ physTime D.g H.h (D.nd 1) ∧
            physTime D.g H.h (D.nd 1) ≤ insertTime H.u + 1) ∧ RoundedTimes H.u D.τ ∧
          ∀ r, 1 ≤ r → r ≤ lastLevel → physTime D.g H.h (D.nd (r + 1)) = D.τ r) ∧
        ∀ m, 1 ≤ m → m ≤ lastLevel + 1 →
          ((D.G m).Comparable (1 / 2) 2 (ellAt H.u (gridTime D.g (D.nd m))) ∧
            CyclicArcs (D.G m)) ∧
            ∀ I, Probe.cellSet (D.G m) I ∈ cutRects (l := l) (Finset.range (l + 1)) := by
    refine ⟨⟨fun _ => seqLaw, fun _ => inferInstance, g, n₀, nd, levelScale H.u,
      fun m => if m = 0 then liftCells W.a₀ W.part else G m, W, W.A ∩ Sp, nb, bx, nom, sel⟩, hq0,
      ⟨hhost, ⟨hn0, hn1, hnn, hz, htimes.1⟩, htimes.2.2.1, hcen (hAn.mono Set.inter_subset_left),
        ?_, ?_, Set.inter_subset_left, hsel.event.1.inter hSpm, ?_⟩, ⟨F, lab, E, ⟨hF, ?_⟩, hout,
        hs1, ?_⟩, hAp, hAn, by dsimp only; exact ite_eq_left rfl, ?_, hNG, hnodes,
        htimes, fun m h1 h2 => ?_⟩
    · rw [hsc]; exact hgeo'
    · rw [hsc]; exact hsel
    · rw [hsc]
      intro ω hω
      have := hω.2
      rw [hSp] at this
      rwa [show A₀ + 5 - 1 = A₀ + 4 by ring]
    · intro a x
      rw [← hFx a x]
      unfold PathSel.reg
      simp
    · rw [k6]; exact hs3
    · rw [hsc]; exact hleg
    · dsimp only
      rw [ite_eq_right (by omega : ¬ m = 0)]
      exact hcells m h1 h2
  -- the frames of the lists and the record at `s_w`
  have hrec := fun dm V => hrec l l' n (fun _ => ℕ → ℝ) D H K {s // s ∈ 𝒲.fam H l}
    (fun s => s.1.1) (fun s => s.1.2) cw Cw dm V v7 hD hDn hDG
    ⟨k1, k2, k3, by rw [k4, hsc]; ring, k5⟩ k8 k9 hDl
  have hlo := fun ω hω => (((hrec (fun _ => 0) fun _ _ => 0).2) ω hω).2.2
  obtain ⟨dm, V, hV1, hV2⟩ := hframes _ (gridPast (D.nd 0)) D.A l (D.st H) (𝒲.fam H l) hfin
    (fun s hs => (hWl.len s hs).1) hD.event.2.1 (fun s _ f => forms_meas D hD s f)
    fun ω hω s hs => hlo ω hω ⟨s, hs⟩
  obtain ⟨hG0, hrec⟩ := hrec dm V
  have hch := path_charge D hD (by linarith)
  refine ⟨D.W.q, n, hq1, fun _ => ℕ → ℝ, fun _ => inferInstance, D.path H dm V,
    { grid := hDg
      nodes := hDN
      times := hDt
      cells := ⟨hG0, hDc⟩
      tiles := htiles l l' n _ D H sc (by rw [hsc]) v4 hD
      charge := hch.1
      moment := hch.2
      resid := hresid l l' n _ D H _ 𝒞 _ F' lab' E' dm V v5 hT hD hSi
      centers := hcent l l' n _ D H K A₀ 𝒞 F' lab' E' dm V v6 hT hD hSi
      frames := ⟨hV1.1, by rw [k6]; exact hV1.2.1, by rw [k7]; exact hV1.2.2⟩ }, ?_⟩
  have h2 : 2 * failUnit (A₀ + 1) H ≤ failUnit A₀ H := by
    rw [(failUnit_succ A₀ H).2, ← mul_assoc]
    refine le_trans (mul_le_mul_left ?_ _) (one_mul _).le
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_le_one]
    have h5 : Real.exp (-H.T) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have := Real.exp_neg_one_lt_d9
    linarith
  refine le_trans (measure_mono (Set.compl_subset_compl.2 fun ω hω => ?_)) (hDp.trans h2)
  obtain ⟨r1, r2, -⟩ := hrec ω hω
  exact
    { left := fun r hr => absurd hr (by omega)
      start := r1
      lists := lists_zero D hD (by linarith) K hCL₀ k10 k11 hω (by rw [k6]; exact hV2 ω hω)
      late := fun r hr => absurd hr (by omega)
      warm := fun _ => r2 }

end AndersonEdge
