module

public import Anderson2D.Inner.Native
public import Anderson2D.Trans.Core
public import Anderson2D.Trans.Join
public import Anderson2D.Trans.LowOrder

/-!
# The output of the short range

The two outputs of §34 from the evolution and the inputs of §§25–32.
-/

@[expose] public section

noncomputable section

section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.Transmission Anderson2D.PathWarm
open scoped Matrix.Norms.L2Operator

namespace Anderson2D.Trans

/-- One evolution with the closing at every size, in the order of the constants. -/
theorem trn_order_extract' (κ a : ℝ) (hH : TrnHostStmt' κ a) (hin : TrnInputs') :
    ∃ (lo : TrnLow) (C kt sl c cx : ℝ), lo.OK ∧ 1 ≤ C ∧ 1 ≤ kt ∧ 1 ≤ sl ∧ 2 * kt ≤ c ∧ 1 ≤ cx ∧
      InOrder fun pr e M => ∀ (o : Obs) (u : ℝ), TrnEnergy κ M u → ObsVol C pr.cv a M u o →
        ∃ h : TrnHost, h.OK (lo.warm kt c pr.H₂) pr e M ∧ h.o = o ∧ h.u = u ∧
          TrnCore (lo.out kt sl c cx pr.H₂) pr e M h := by
  obtain ⟨lo, C, hlo, -, hC, hH⟩ := hH
  have H := InLow.and inLow_range (InLow.and hH (trn_core' lo hlo hin))
  unfold InLow at H
  obtain ⟨kt, H⟩ := H.exists
  obtain ⟨sl, H⟩ := H.exists
  obtain ⟨c, H⟩ := H.exists
  obtain ⟨cx, H⟩ := H.exists
  obtain ⟨_, _, _, _, _, _, _, _, ⟨h1, h2, h3, h4, -⟩, -⟩ :=
    lowOrder_point (InLow.of_order H)
  refine ⟨lo, C, kt, sl, c, cx, hlo, hC, h1, h2, h3, h4, H.mono ?_⟩
  rintro pr e M ⟨-, b1, b2⟩ o u hu ho
  obtain ⟨h, ok, h5, h6⟩ := b1 o u hu ho
  exact ⟨h, ok, h5, h6, b2 h ok⟩

/-- The two bounds of the outputs at one evolution. -/
theorem trn_out' {lw lo : TrnLow} {pr : CenPar} {e M : ℝ} {h : TrnHost} (ok : h.OK lw pr e M)
    (hc : TrnCore lo pr e M h) (L : ℕ) [NeZero L] (hL : L = hostSide h.o M) :
    ∃ (m : ℂ) (G : Spatial.CellGrid L) (S : Set (Site L → ℝ)), MeasurableSet S ∧
      (∀ v ∈ S, SharpData (ctNative h.Y h.u v) (h.Y / trialMassOf h.o M) (pathJ pr.C₁ pr.Rs M) lo.qg
        lo.Cent lo.Cm lo.ρ₀ e lo.b lo.B lo.κm lo.κp m G pr.k pr.H₃) ∧
      (Measure.pi fun _ : Site L => gaussianReal 0
        (Real.toNNReal ((1 - Real.exp (-pathJ pr.C₁ pr.Rs M) / h.Y) / trialMassOf h.o M))) Sᶜ ≤
        ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ)) := by
  obtain rfl : L = h.L := hL.trans ok.side.symm
  obtain ⟨Good, h1, h2⟩ := hc
  have : IsProbabilityMeasure h.μ := by unfold CenHost.μ gridMeasure stdGauss; infer_instance
  obtain ⟨S, hS, hS1, hS2⟩ := inner_native h.μ (fun ω => h.v ω (h.R.ret (lvJ pr M + 500)))
    ok.law.1 Good _ h1
    (fun v => SharpData (ctNative h.Y h.u v) (h.Y / h.mass M) (pathJ pr.C₁ pr.Rs M) lo.qg
      lo.Cent lo.Cm lo.ρ₀ e lo.b lo.B lo.κm lo.κp h.ms (h.cg (lvJ pr M + 500)) pr.k pr.H₃) h2
  refine ⟨h.ms, h.cg (lvJ pr M + 500), S, hS, hS1, ?_⟩
  rw [ok.law.2] at hS2
  exact hS2

/-- `C₁, R_* > 1` in the order of the constants. -/
private theorem output_order_gt_one : InOrder fun pr _ _ => 1 < pr.C₁ ∧ 1 < pr.Rs := by
  unfold InOrder
  refine Eventually.of_forall fun k => Eventually.of_forall fun H₁ => Eventually.of_forall fun τ =>
    Eventually.of_forall fun α => Eventually.of_forall fun H₂ => Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with C₁ hC₁
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Rs hRs
  exact Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ => Eventually.of_forall fun H₃ =>
    fun e _ => Eventually.of_forall fun cv => Eventually.of_forall fun AF =>
    Eventually.of_forall fun N0 => Eventually.of_forall fun M => ⟨hC₁, hRs⟩

/-- `RΛ ≤ t_N ≤ T` for every fixed `R`, at the last return time `t_N` of (34.5) [trn:margins]. -/
private theorem output_pathJ_large {C₁ Rs : ℝ} (hC₁ : 1 < C₁) (hRs : 1 < Rs) (R : ℝ) :
    ∀ᶠ M in atTop,
      0 ≤ lastTime M ∧ R * Real.log M ≤ pathJ C₁ Rs M ∧ pathJ C₁ Rs M ≤ lastTime M := by
  filter_upwards [trn_rows (C₁ := C₁) (Rs := Rs) (c₃ := 1) (d₁ := 1) (B := 1) (δ := (max R 1)⁻¹)
    hC₁ hRs one_pos one_pos le_rfl (by positivity), lastTime_large 1] with M hM hl
  obtain ⟨hM1, hΛ, hT1, -⟩ := hl
  have hM0 : 0 < M := by linarith
  have hr : TrnRange 1 M (M / Real.log M) 1 := ⟨hΛ, by linarith, by
    rw [one_mul]; exact div_le_self hM0.le hΛ, le_rfl, by linarith⟩
  obtain ⟨hT0, -, -, -, -, h6, -, h8, -⟩ := hM _ _ hr 500 (by norm_num) le_rfl
  refine ⟨by linarith, ?_, h8⟩
  have hR0 : 0 < max R 1 := by positivity
  have ha1 : roundA M 500 ≤ 1 := by
    unfold roundA dPow Transmission.transD
    exact Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_rpow hM1 (by norm_num)) (by norm_num)
  have h9 : max R 1 * Real.log M ≤ roundTime C₁ Rs M 500 := by
    calc max R 1 * Real.log M ≤ max R 1 * ((max R 1)⁻¹ *
          (roundA M 500 * roundTime C₁ Rs M 500)) := mul_le_mul_of_nonneg_left h6 hR0.le
      _ = roundA M 500 * roundTime C₁ Rs M 500 := by field_simp
      _ ≤ _ := mul_le_of_le_one_left hT0.le ha1
  exact (mul_le_mul_of_nonneg_right (le_max_left R 1) (by linarith)).trans h9

/-- transmission output: O1 for the energies of §34, at `j = t_N`. -/
theorem trn_output_entry' (κ a : ℝ) (hH : TrnHostStmt' κ a) (hin : TrnInputs') : ShortEntryHyp κ :=
    by
  obtain ⟨lo, C, kt, sl, c, cx, hlo, -, hkt, -, hkc, -, H⟩ := trn_order_extract' κ a hH hin
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, -⟩ := hlo.1.out (sl := sl) (cx := cx) (H := 1) hkt hkc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, a14, a15, a16, -⟩ := hlo.1
  refine ⟨lo.cq, lo.Cq, a14, a15, 1 / 4, c, lo.Cm, lo.ρ₀, 1 / c, c, lo.κm, lo.κp, o1, o2, o3, o4,
    o5, o6, o7, o8, o9, ?_⟩
  have H := H.and output_order_gt_one
  unfold InOrder at H
  obtain ⟨m₀, H⟩ := eventually_atTop.1 H
  refine ⟨m₀, fun m' hm => ?_⟩
  obtain ⟨H₁, H⟩ := (H m' hm).exists
  obtain ⟨τ, H⟩ := H.exists
  obtain ⟨α, H⟩ := H.exists
  obtain ⟨H₂, H⟩ := H.exists
  obtain ⟨Hs, H⟩ := H.exists
  obtain ⟨C₁, H⟩ := H.exists
  obtain ⟨D₁, H⟩ := H.exists
  obtain ⟨Rs, H⟩ := H.exists
  obtain ⟨c₂, H⟩ := H.exists
  obtain ⟨c₃, H⟩ := H.exists
  obtain ⟨H₃, H⟩ := H.exists
  refine ⟨H₃, fun ε R hε _ => ?_⟩
  obtain ⟨cv, H⟩ := (H ε hε).exists
  obtain ⟨AF, H⟩ := H.exists
  obtain ⟨N0, H⟩ := H.exists
  obtain ⟨-, -, hC₁, hRs⟩ := H.exists
  obtain ⟨M₀, H⟩ := eventually_atTop.1 (H.and (output_pathJ_large hC₁ hRs R))
  refine ⟨M₀, fun M hM E _ hE => ?_⟩
  obtain ⟨⟨H, -⟩, b2, b3, b4⟩ := H M hM
  obtain ⟨h, ok, ho, hu, hc⟩ := H .transmission E hE trivial
  obtain ⟨-, r1, r2, r3, r4⟩ := ok.range
  change lo.cq ≤ _ at r1
  rw [hu] at r3 r4
  refine ⟨h.Y, r1, r2, r3, r4, pathJ C₁ Rs M, b3, b4.trans (le_mul_of_one_le_left b2 a16),
    fun L _ hL => ?_⟩
  have := trn_out' ok hc L (by rw [ho]; exact hL)
  rw [ho, hu] at this
  exact this

/-- spectral output: `b₁` after `ε`, test energies `u ≠ E` allowed. -/
theorem trn_output_spectral' (κ a : ℝ) (hH : TrnHostStmt' κ a) (hin : TrnInputs') :
    ShortSpectralHyp κ a := by
  obtain ⟨lo, C, kt, sl, c, cx, hlo, hC, hkt, -, hkc, -, H⟩ := trn_order_extract' κ a hH hin
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, -⟩ := hlo.1.out (sl := sl) (cx := cx) (H := 1) hkt hkc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, a14, a15, a16, -⟩ := hlo.1
  refine ⟨lo.cq, lo.Cq, a14, a15, 1 / 4, c, lo.Cm, lo.ρ₀, 1 / c, c, lo.κm, lo.κp, o1, o2, o3, o4,
    o5, o6, o7, o8, o9, ?_⟩
  have H := H.and output_order_gt_one
  unfold InOrder at H
  obtain ⟨m₀, H⟩ := eventually_atTop.1 H
  refine ⟨m₀, fun m' hm => ?_⟩
  obtain ⟨H₁, H⟩ := (H m' hm).exists
  obtain ⟨τ, H⟩ := H.exists
  obtain ⟨α, H⟩ := H.exists
  obtain ⟨H₂, H⟩ := H.exists
  obtain ⟨Hs, H⟩ := H.exists
  obtain ⟨C₁, H⟩ := H.exists
  obtain ⟨D₁, H⟩ := H.exists
  obtain ⟨Rs, H⟩ := H.exists
  obtain ⟨c₂, H⟩ := H.exists
  obtain ⟨c₃, H⟩ := H.exists
  obtain ⟨H₃, H⟩ := H.exists
  refine ⟨H₃, fun ε hε => ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (H ε hε)
  have hc₀' : (0 : ℝ) < c₀ := hc₀
  refine ⟨c₀ / C, div_pos hc₀' (by linarith), fun b hb hb' R _ => ?_⟩
  have hcv : C * b ∈ Set.Ioc 0 c₀ := ⟨mul_pos (by linarith) hb, by
    rw [le_div_iff₀ (by linarith)] at hb'; linarith⟩
  obtain ⟨AF, H⟩ := (H hcv).exists
  obtain ⟨N0, H⟩ := H.exists
  obtain ⟨-, -, hC₁, hRs⟩ := H.exists
  obtain ⟨M₀, H⟩ := eventually_atTop.1 (H.and (output_pathJ_large hC₁ hRs R))
  refine ⟨M₀, fun M hM E _ u _ huE hE => ?_⟩
  obtain ⟨⟨H, -⟩, b2, b3, b4⟩ := H M hM
  obtain ⟨h, ok, ho, hu, hc⟩ := H (.spectral b E) u hE ⟨rfl, huE⟩
  obtain ⟨-, r1, -, r3, r4⟩ := ok.range
  change lo.cq ≤ _ at r1
  rw [hu] at r3 r4
  refine ⟨h.Y, r1, r3, r4, pathJ C₁ Rs M, b3, b4.trans (le_mul_of_one_le_left b2 a16),
    fun L _ hL => ?_⟩
  have := trn_out' ok hc L (by rw [ho]; exact hL)
  rw [ho, hu] at this
  exact this

end Anderson2D.Trans

end

end
