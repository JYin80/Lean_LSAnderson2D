module

public import Anderson2D.Inner.Host
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Legs.Keep
public import Anderson2D.Legs.LastFloor
public import Anderson2D.ListTests.OfFail
public import Anderson2D.Resp.Sources
public import Anderson2D.Inner.Candidates
public import Anderson2D.Inner.Compare
public import Anderson2D.Inner.Eligible
public import Anderson2D.Inner.ForestGood
public import Anderson2D.Inner.HostAdapter
public import Anderson2D.Inner.LastEntries
public import Anderson2D.Inner.LastFramesLow
public import Anderson2D.Inner.LastResponse
public import Anderson2D.Inner.LastTests
public import Anderson2D.Inner.LastTransfer
public import Anderson2D.Inner.Rows
public import Anderson2D.Inner.Run
public import Anderson2D.Inner.RunEst
public import Anderson2D.Inner.Section
public import Anderson2D.Inner.Witness
public import Anderson2D.Legs.PathEst
public import Anderson2D.Resp.TransferUnif

/-!
# Total probability

The good event of the central evolution, §33.7.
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

/-- The closing on one evolution. -/
def CoreAt (lo : LowPar) (pr : CenPar) (e M : ℝ) (h : CenHost) : Prop :=
  ∃ Good : Set h.Ω, h.μ Goodᶜ ≤ ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-60 : ℝ)) ∧
    ∀ ω ∈ Good, SharpData (ctNative h.Y h.u (h.v ω (h.kT pr M))) (h.Y / h.mass M) (lastTime M)
      lo.qg lo.Cent lo.Cm lo.ρ₀ e lo.b lo.B lo.κm lo.κp h.ms (h.cg (pr.J M + 1)) pr.k pr.H₃

/-- The statements of §§25–32 used by the closing. -/
structure Inputs' : Prop where
  /-- The leg-by-leg floor (25.3) [low:A:3]. -/
  keep : LegKeepStmt
  /-- The floor of the last leg. -/
  floor : LastFloorStmt
  /-- A failed ordinary test gives a list. -/
  fail : ListOfFail
  /-- A failed last test gives a list. -/
  failLast : ListOfFailLast
  /-- The singular values of §30. -/
  singular : ∀ (p : RespPar) (D : ℝ), p.OK → 0 < D → RespSingularStmt p D
  /-- The sources of §30. -/
  sources : ∀ q aH D KV K0 K60 K120 : ℝ, 0 < q ∧ q ≤ 1 / 8 → 0 < D →
    RespSourcesStmt' q aH D KV K0 K60 K120
  /-- The root of the transfer of §30.3. -/
  transfer : TransferRootStmt

/-- A statement for large `M` holds in the order. -/
theorem InOrder.of_eventually {Q : ℝ → Prop} (h : ∀ᶠ M in atTop, Q M) :
    InOrder fun _ _ M => Q M := by
  unfold InOrder
  iterate 12 refine Eventually.of_forall fun _ => ?_
  intro _ _
  iterate 3 refine Eventually.of_forall fun _ => ?_
  exact h

/-- `T ≥ 1` and `T/Λ → ∞`. -/
theorem lastTime_large (R : ℝ) :
    ∀ᶠ M in atTop, 1 ≤ M ∧ 1 ≤ Real.log M ∧ 1 ≤ lastTime M ∧ R * Real.log M ≤ lastTime M := by
  have h1 : ∀ᶠ M : ℝ in atTop, ‖Real.log M‖ ≤ (max R 1)⁻¹ * ‖M ^ (1 / 2 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def (by positivity)
  filter_upwards [h1, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with M h hM hl
  have hR : 0 < max R 1 := by positivity
  have hM0 : 0 < M := by linarith
  have hD : lastTime M = M ^ (1 - 1 / 10 ^ 8 : ℝ) := by
    unfold lastTime dPow Transmission.transD
    rw [← Real.rpow_mul hM0.le]
    nth_rewrite 1 [← Real.rpow_one M]
    rw [← Real.rpow_add hM0]
    norm_num
  have hhalf : M ^ (1 / 2 : ℝ) ≤ lastTime M := by
    rw [hD]; exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)] at h
  have h2 : max R 1 * Real.log M ≤ M ^ (1 / 2 : ℝ) := by
    calc max R 1 * Real.log M ≤ max R 1 * ((max R 1)⁻¹ * M ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h hR.le
      _ = _ := by field_simp
  refine ⟨hM, hl, ?_, ?_⟩
  · exact (Real.one_le_rpow hM (by norm_num)).trans hhalf
  · exact ((mul_le_mul_of_nonneg_right (le_max_left R 1) (by linarith)).trans h2).trans hhalf

/-- `203 T_J ≤ T` and `203 · 61Λ ≤ T` in the order of §33. -/
theorem order_lastLeg : InOrder fun pr _ M =>
    203 * levelTime pr.C₁ pr.Rs M (pr.J M) ≤ lastTime M ∧ 203 * 61 * Real.log M ≤ lastTime M := by
  unfold InOrder
  refine Eventually.of_forall fun k => Eventually.of_forall fun H₁ => Eventually.of_forall fun τ =>
    Eventually.of_forall fun α => Eventually.of_forall fun H₂ => Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with C₁ hC₁
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Rs hRs
  refine Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ =>
    Eventually.of_forall fun H₃ => fun e _ => Eventually.of_forall fun cv =>
    Eventually.of_forall fun AF => Eventually.of_forall fun N0 => ?_
  filter_upwards [inner_rows (c₃ := 1) (B := 1) (δ := 1 / 203) hC₁ hRs one_pos le_rfl (by norm_num),
    lastTime_large (203 * 61)] with M hM hl
  obtain ⟨hM1, hΛ, hT1, hT⟩ := hl
  refine ⟨?_, hT⟩
  have hM0 : 0 < M := by linarith
  have h1 := (hM (M / Real.log M) 1 ⟨hΛ, by linarith, by linarith, le_rfl, by
    rw [one_mul, one_le_div (by linarith)]
    linarith [Real.log_le_sub_one_of_pos hM0]⟩).1
  have ha : aStar M ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num)
    exact Real.one_le_rpow hM1 (by norm_num)
  have h2 : aStar M * lastTime M ≤ lastTime M := mul_le_of_le_one_left (by linarith) ha
  change 203 * levelTime C₁ Rs M (cenJ C₁ Rs M) ≤ _
  linarith

/-- A history outside the exceptional events is good. -/
theorem inner_core_good (h : CenHost) (lo : LowPar) (pr : CenPar) (e M : ℝ) (ω : h.Ω)
    (c1 : ω ∉ h.warmᶜ) (c2 : ω ∉ h.Untrᶜ)
    (c3 : ω ∉ {ω | ω ∈ h.warm ∧ ∃ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i ∧
      ¬ RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀ lo.κm
        i})
    (c4 : ω ∉ {ω | ω ∈ h.warm ∧ (∀ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i →
        RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀ lo.κm
          i) ∧
      ¬ ((∀ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i) ∧ ω ∈ h.CmpT lo pr e M)})
    (c5 : ω ∉ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo pr M ω ∧
        ¬ (h.GrowGood lo pr M ω ∧ LogCapLe (h.dT pr M ω) (h.logZ pr M))})
    (c6 : ω ∉ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo pr M ω ∧
      ¬ ∀ j, 1 ≤ j → j ≤ pr.J M → h.OrdGood pr M j ω})
    (c7 : ω ∉ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo pr M ω ∧
      (∀ j, 1 ≤ j → j ≤ pr.J M → h.OrdGood pr M j ω) ∧ ¬ h.ForestGood pr M ω})
    (c8 : ω ∉ {ω | ω ∈ h.warm ∧ h.GrowGood lo pr M ω ∧
      ∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧ ¬ h.ExtGood lo pr M ω S})
    (c9 : ω ∉ {ω | ω ∈ h.warm ∧ h.RunGood lo pr M ω ∧ h.GrowGood lo pr M ω ∧
      ∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧ ¬ h.RespGood lo pr M ω S})
    (c10 : ω ∉ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo pr M ω ∧ h.GrowGood lo pr M ω ∧
      LogCapLe (h.dT pr M ω) (h.logZ pr M) ∧
      ∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧ ¬ h.LastLists pr M ω S})
    (c11 : ω ∉ {ω | LogCapLe (h.dT pr M ω) (h.logZ pr M) ∧
      ∃ S ∈ h.last pr M ω, ¬ h.DiagGood pr M ω S})
    (c12 : ω ∉ h.PreT lo pr M ∩ (h.LastPass pr M)ᶜ)
    (hlow : ω ∈ h.CmpT lo pr e M → h.LastLeg lo pr M ω → ω ∈ h.LowT lo pr e M) :
    ω ∈ h.PreT lo pr M ∩ h.LastPass pr M ∩ h.LowT lo pr e M := by
  have w : ω ∈ h.warm := not_not.1 c1
  have un : ω ∈ h.Untr := not_not.1 c2
  have g : ∀ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i →
      RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀ lo.κm
        i := fun i hi hr => by
    by_contra hb
    exact c3 ⟨w, i, hi, hr, hb⟩
  obtain ⟨hr, hl⟩ := not_not.1 fun hb => c4 ⟨w, g, hb⟩
  have run : h.RunGood lo pr M ω := fun i hi => ⟨hr i hi, g i hi (hr i hi)⟩
  obtain ⟨gr, cap⟩ := not_not.1 fun hb => c5 ⟨w, un, run, hb⟩
  have ord := not_not.1 fun hb => c6 ⟨w, un, run, hb⟩
  have fo : h.ForestGood pr M ω := not_not.1 fun hb => c7 ⟨w, un, run, ord, hb⟩
  have pre : ω ∈ h.PreT lo pr M := by
    refine ⟨w, un, run, gr, fo, cap, fun S hS => ?_⟩
    have hc := (fo S hS).1
    exact ⟨not_not.1 fun hb => c8 ⟨w, gr, S, hS, hc, hb⟩,
      not_not.1 fun hb => c9 ⟨w, run, gr, S, hS, hc, hb⟩,
      not_not.1 fun hb => c10 ⟨w, un, run, gr, cap, S, hS, hc, hb⟩,
      not_not.1 fun hb => c11 ⟨cap, S, hS, hb⟩⟩
  exact ⟨⟨pre, not_not.1 fun hb => c12 ⟨pre, hb⟩⟩, hlow hl gr.2⟩

/-- `p ≤ c_vol K` and `100 T ≤ p` with `T ≥ 1` give `V ≥ 12`. -/
private theorem prob_vol {h : CenHost} {lo : LowPar} {pr : CenPar} {e M : ℝ} (ok : h.OK lo pr e M)
    (hT : 1 ≤ lastTime M) : (12 : ℝ) ≤ (h.L : ℝ) ^ 2 := by
  have h1 : 100 ≤ pVol h.L := by linarith [ok.vol.2]
  have hL : (0 : ℝ) < (h.L : ℝ) ^ 2 := by
    have : 0 < h.L := Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  have h2 : (12 : ℝ) ≤ Real.log ((h.L : ℝ) ^ 2) := by
    unfold pVol at h1; linarith
  linarith [Real.log_le_sub_one_of_pos hL]

/-- A statement outside a set of small measure holds on a set whose complement is small. -/
private theorem prob_compl {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : Set Ω}
    {b : ENNReal} (hB : μ B ≤ b) {P : Ω → Prop} (hP : ∀ ω ∉ B, P ω) :
    ∃ Good : Set Ω, μ Goodᶜ ≤ b ∧ ∀ ω ∈ Good, P ω :=
  ⟨Bᶜ, by rwa [compl_compl], hP⟩

/-- Outside an event of probability at most `V^{-60}` the premises of `inner_core_good` hold, §33.7
[inner:closing]: the twelve exceptional events have probability at most `V^{-61}` each. -/
private theorem prob_events (lo : LowPar) (hlo : lo.OK) (hin : Inputs') :
    ForHosts' lo fun lo pr e M h => ∃ Good : Set h.Ω,
      h.μ Goodᶜ ≤ ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-60 : ℝ)) ∧ ∀ ω ∈ Good,
      ω ∉ h.warmᶜ ∧ ω ∉ h.Untrᶜ ∧
      ω ∉ {ω | ω ∈ h.warm ∧ ∃ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i ∧
        ¬ RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀
          lo.κm i} ∧
      ω ∉ {ω | ω ∈ h.warm ∧ (∀ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i →
          RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀
            lo.κm i) ∧
        ¬ ((∀ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i) ∧ ω ∈ h.CmpT lo pr e M)} ∧
      ω ∉ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo pr M ω ∧
        ¬ (h.GrowGood lo pr M ω ∧ LogCapLe (h.dT pr M ω) (h.logZ pr M))} ∧
      ω ∉ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo pr M ω ∧
        ¬ ∀ j, 1 ≤ j → j ≤ pr.J M → h.OrdGood pr M j ω} ∧
      ω ∉ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo pr M ω ∧
        (∀ j, 1 ≤ j → j ≤ pr.J M → h.OrdGood pr M j ω) ∧ ¬ h.ForestGood pr M ω} ∧
      ω ∉ {ω | ω ∈ h.warm ∧ h.GrowGood lo pr M ω ∧
        ∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧ ¬ h.ExtGood lo pr M ω S} ∧
      ω ∉ {ω | ω ∈ h.warm ∧ h.RunGood lo pr M ω ∧ h.GrowGood lo pr M ω ∧
        ∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧ ¬ h.RespGood lo pr M ω S} ∧
      ω ∉ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo pr M ω ∧ h.GrowGood lo pr M ω ∧
        LogCapLe (h.dT pr M ω) (h.logZ pr M) ∧
        ∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧ ¬ h.LastLists pr M ω S} ∧
      ω ∉ {ω | LogCapLe (h.dT pr M ω) (h.logZ pr M) ∧
        ∃ S ∈ h.last pr M ω, ¬ h.DiagGood pr M ω S} ∧
      ω ∉ h.PreT lo pr M ∩ (h.LastPass pr M)ᶜ ∧
      (ω ∈ h.CmpT lo pr e M → h.LastLeg lo pr M ω → ω ∈ h.LowT lo pr e M) := by
  have hM : ForHosts' lo fun _ _ _ M _ => 1 ≤ lastTime M :=
    ForHosts'.of_order (InOrder.of_eventually ((lastTime_large 0).mono fun _ h => h.2.2.1))
  have H := (hM.and (ForHosts'.of_order order_lastLeg)).and ((forHosts'_ok lo).and
    ((inner_native_id' lo hlo).and ((inner_run' lo hlo).and ((inner_compare' lo hlo).and
    ((inner_entry' lo hlo).and ((inner_lists' lo hlo hin.keep).and
    ((inner_forestGood' lo hlo hin.fail).and ((inner_exterior' lo hlo hin.singular).and
    ((inner_response' lo hlo hin.sources).and ((inner_lastLists' lo hlo hin.keep hin.floor).and
    ((inner_diag' lo hlo).and (inner_lastTests' lo hlo hin.failLast inner_section))))))))))))
  refine H.mono ?_
  rintro lo pr e M h ⟨⟨hT, hJ, hw⟩, ⟨⟨_, ok⟩, hK⟩, ⟨e2, -⟩, e3, e4, ⟨e5, -⟩, e6, e7, e8, e9,
    e10, e11, e12⟩
  have e1 := ok.warmP
  have hV := prob_vol ok hT
  have hs : 12 * h.small ≤ ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-60 : ℝ)) := by
    unfold CenHost.small
    rw [show (12 : ENNReal) = ENNReal.ofReal 12 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hV0 : (0 : ℝ) < (h.L : ℝ) ^ 2 := by linarith
    rw [show (-60 : ℝ) = 1 + -61 by norm_num, Real.rpow_add hV0, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hV (Real.rpow_nonneg hV0.le _)
  have U : ∀ {A B : Set h.Ω} {a b : ENNReal}, h.μ A ≤ a → h.μ B ≤ b → h.μ (A ∪ B) ≤ a + b :=
    fun ha hb => (measure_union_le _ _).trans (add_le_add ha hb)
  have hU := U e1 (U e2 (U e3 (U e4 (U e5 (U e6 (U e7 (U e8 (U e9 (U e10 (U e11 e12))))))))))
  have h203 : 203 * tN h.R (pr.J M) ≤ lastTime M := by
    rcases Nat.eq_zero_or_pos (pr.J M) with h0 | h0
    · rw [h0]; linarith [ok.start.2]
    · rw [ok.nodes.1 _ h0 le_rfl]; exact hJ
  refine prob_compl (hU.trans ((le_of_eq (by ring)).trans hs)) fun ω hω => ?_
  simp only [Set.mem_union, not_or] at hω
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hω
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
    fun a b => h.lowT_of_lastLeg ok.coh hK ok.nodes.2.1 h203 a b⟩

/-- the union over the twelve exceptional events. -/
theorem inner_core' (lo : LowPar) (hlo : lo.OK) (hin : Inputs') : ForHosts' lo CoreAt := by
  refine ((prob_events lo hlo hin).and (inner_restored' lo hlo hin.transfer)).mono ?_
  rintro lo pr e M h ⟨⟨Good, hG, hc⟩, hfin⟩
  refine ⟨Good, hG, fun ω hω => hfin ω ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hlow⟩ := hc ω hω
  exact inner_core_good h lo pr e M ω c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 hlow

end Anderson2D.Inner

end

end
