module

public import Anderson2D.Inner.Host
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Inner.Native
public import Anderson2D.Inner.Prob
public import Anderson2D.Trans.Join

/-!
# The output on the central energies

The two outputs of §33 from the central evolutions and the inputs of §§25–32, §33.8.
-/

@[expose] public section

noncomputable section

section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Trans
open scoped Matrix.Norms.L2Operator

namespace Anderson2D.Inner

/-- One evolution with the closing at every size, in the order of the constants. -/
theorem inner_order_extract' (a : ℝ) (hH : HostStmt' a) (hin : Inputs') :
    ∃ (lo : LowPar) (C kt sl c cx : ℝ), lo.OK ∧ 1 ≤ C ∧ 1 ≤ kt ∧ 1 ≤ sl ∧ 2 * kt ≤ c ∧ 1 ≤ cx ∧
      InOrder fun pr e M => ∀ (o : Obs) (u : ℝ), CenEnergy M u → ObsVol C pr.cv a M u o →
        ∃ h : CenHost, h.OK (lo.warm kt c pr.H₂) pr e M ∧ h.o = o ∧ h.u = u ∧
          CoreAt (lo.out kt sl c cx pr.H₂) pr e M h := by
  obtain ⟨lo, C, hlo, hC, hH⟩ := hH
  have H := InLow.and inLow_range (InLow.and hH (inner_core' lo hlo hin))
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

/-- The two bounds of O1 at one evolution. -/
theorem inner_out' {lw lo : LowPar} {pr : CenPar} {e M : ℝ} {h : CenHost} (ok : h.OK lw pr e M)
    (hc : CoreAt lo pr e M h) (L : ℕ) [NeZero L] (hL : L = hostSide h.o M) :
    ∃ (m : ℂ) (G : Spatial.CellGrid L) (S : Set (Site L → ℝ)), MeasurableSet S ∧
      (∀ v ∈ S, SharpData (ctNative h.Y h.u v) (h.Y / trialMassOf h.o M) (lastTime M) lo.qg
        lo.Cent lo.Cm lo.ρ₀ e lo.b lo.B lo.κm lo.κp m G pr.k pr.H₃) ∧
      (Measure.pi fun _ : Site L => gaussianReal 0
        (Real.toNNReal ((1 - Real.exp (-lastTime M) / h.Y) / trialMassOf h.o M))) Sᶜ ≤
        ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ)) := by
  obtain rfl : L = h.L := hL.trans ok.side.symm
  obtain ⟨Good, h1, h2⟩ := hc
  have : IsProbabilityMeasure h.μ := by unfold CenHost.μ gridMeasure; infer_instance
  obtain ⟨S, hS, hS1, hS2⟩ := inner_native h.μ (fun ω => h.v ω (h.kT pr M)) ok.law.1 Good _ h1
    (fun v => SharpData (ctNative h.Y h.u v) (h.Y / h.mass M) (lastTime M) lo.qg
      lo.Cent lo.Cm lo.ρ₀ e lo.b lo.B lo.κm lo.κp h.ms (h.cg (pr.J M + 1)) pr.k pr.H₃) h2
  refine ⟨h.ms, h.cg (pr.J M + 1), S, hS, hS1, ?_⟩
  rw [ok.law.2] at hS2
  exact hS2

/-- The transmission output on the central energies. -/
theorem inner_output_entry' (κ a : ℝ) (hH : HostStmt' a) (hin : Inputs') : CentralEntryHyp κ := by
  obtain ⟨lo, C, kt, sl, c, cx, hlo, -, hkt, -, hkc, -, H⟩ := inner_order_extract' a hH hin
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, -⟩ := hlo.out (sl := sl) (cx := cx) (H := 1) hkt hkc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, a14, a15, a16, -⟩ := hlo
  refine ⟨lo.cq, lo.Cq, a14, a15, 1 / 4, c, lo.Cm, lo.ρ₀, 1 / c, c, lo.κm, lo.κp, o1, o2, o3, o4,
    o5, o6, o7, o8, o9, ?_⟩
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
  obtain ⟨M₀, H⟩ := eventually_atTop.1 (H.and (lastTime_large R))
  refine ⟨M₀, fun M hM E _ hE => ?_⟩
  obtain ⟨H, -, b2, b3, b4⟩ := H M hM
  obtain ⟨h, ok, ho, hu, hc⟩ := H .transmission E hE trivial
  obtain ⟨-, r1, r2, r3, r4⟩ := ok.range
  change lo.cq * _ ≤ _ at r1
  rw [hu] at r3 r4
  refine ⟨h.Y, by nlinarith, r2, r3, r4, lastTime M, b4, by nlinarith, fun L _ hL => ?_⟩
  have := inner_out' ok hc L (by rw [ho]; exact hL)
  rw [ho, hu] at this
  exact this

/-- The spectral output on the central energies. -/
theorem inner_output_spectral' (κ a : ℝ) (hH : HostStmt' a) (hin : Inputs') :
    CentralSpectralHyp κ a := by
  obtain ⟨lo, C, kt, sl, c, cx, hlo, hC, hkt, -, hkc, -, H⟩ := inner_order_extract' a hH hin
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, -⟩ := hlo.out (sl := sl) (cx := cx) (H := 1) hkt hkc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, a14, a15, a16, -⟩ := hlo
  refine ⟨lo.cq, lo.Cq, a14, a15, 1 / 4, c, lo.Cm, lo.ρ₀, 1 / c, c, lo.κm, lo.κp, o1, o2, o3, o4,
    o5, o6, o7, o8, o9, ?_⟩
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
  obtain ⟨M₀, H⟩ := eventually_atTop.1 (H.and (lastTime_large R))
  refine ⟨M₀, fun M hM E _ u _ huE hE => ?_⟩
  obtain ⟨H, -, b2, b3, b4⟩ := H M hM
  obtain ⟨h, ok, ho, hu, hc⟩ := H (.spectral b E) u hE ⟨rfl, huE⟩
  obtain ⟨-, r1, r2, r3, r4⟩ := ok.range
  change lo.cq * _ ≤ _ at r1
  rw [hu] at r3 r4
  refine ⟨h.Y, by nlinarith, r3, r4, lastTime M, b4, by nlinarith, fun L _ hL => ?_⟩
  have := inner_out' ok hc L (by rw [ho]; exact hL)
  rw [ho, hu] at this
  exact this

end Anderson2D.Inner

end

end
