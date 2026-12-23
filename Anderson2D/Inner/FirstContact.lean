module

public import Anderson2D.Inner.CompareLegs
public import Anderson2D.Inner.FirstContactHost
public import Anderson2D.Inner.GuardStart
public import Anderson2D.Inner.LegExit
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Inner.RunEst

/-!
# First contact and arrival

Every node of every leg lies in the guard with a margin, and every return is reached, §33.7.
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

/-- An eventual property of `M` holds in the order of §33.7. -/
private theorem first_order {Q : ℝ → Prop} (h : ∀ᶠ M in atTop, Q M) :
    InOrder fun _ _ M => Q M := by
  unfold InOrder
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    fun _ _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => h

/-- `T ≥ 1` and `T/Λ → ∞`. -/
private theorem first_lastTime (R : ℝ) :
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

/-- `V^{−75} + V^{−75} ≤ V^{−61}` and `V^{−75} + V^{−61} ≤ V^{−60}` for `V ≥ 2`. -/
private theorem first_small_add {V : ℝ} (hV : 2 ≤ V) :
    ENNReal.ofReal (V ^ (-75 : ℝ)) + ENNReal.ofReal (V ^ (-75 : ℝ)) ≤
        ENNReal.ofReal (V ^ (-61 : ℝ)) ∧
    ENNReal.ofReal (V ^ (-75 : ℝ)) + ENNReal.ofReal (V ^ (-61 : ℝ)) ≤
      ENNReal.ofReal (V ^ (-60 : ℝ)) := by
  have hV0 : 0 < V := by linarith
  have e : ∀ a b : ℝ, 1 + a ≤ b → 2 * V ^ a ≤ V ^ b := fun a b hab =>
    calc 2 * V ^ a ≤ V * V ^ a := mul_le_mul_of_nonneg_right hV (Real.rpow_nonneg hV0.le _)
      _ = V ^ (1 + a) := by rw [Real.rpow_add hV0, Real.rpow_one]
      _ ≤ V ^ b := Real.rpow_le_rpow_of_exponent_le (by linarith) hab
  have h1 := e (-75) (-61) (by norm_num)
  have h2 := e (-61) (-60) (by norm_num)
  have h3 : V ^ (-75 : ℝ) ≤ V ^ (-61 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have p : ∀ a : ℝ, 0 ≤ V ^ a := fun a => Real.rpow_nonneg hV0.le _
  refine ⟨?_, ?_⟩
  all_goals
    rw [← ENNReal.ofReal_add (p _) (p _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- `V = L² ≥ 2` on a host. -/
private theorem first_vol_two {L : ℕ} [NeZero L] {M : ℝ} (hT : 1 ≤ lastTime M)
    (hv : 100 * lastTime M ≤ pVol L) : (2 : ℝ) ≤ (L : ℝ) ^ 2 := by
  have hV0 : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : 0 < L := Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  unfold pVol at hv
  linarith [Real.log_le_sub_one_of_pos hV0]

/-- At the guard of `lo.warm` the return `i` is reached when the legs before it stay in the margin
guard. -/
theorem reach_of_first {h : CenHost} {lo : LowPar} (hlo : lo.OK) {kt c H Ng N0 AF D : ℝ}
    (hR : h.R.OK) (hN : ∀ i, RunHyps (h.R.leg i) (lo.warm kt c H).gp lo.aH Ng N0 AF D)
    (h1 : 1 ≤ kt) (h3 : 2 * kt ≤ c) (h5 : 1 ≤ H) {ω : h.Ω} {i : ℕ} (hi : i ≤ h.R.J)
    (hn : h.R.ret i ≤ h.n) (H' : ∀ p < i, h.LegIn p ω) : h.Reach ω i := by
  exact reach_of_legIn hR hN (by change 0 ≤ lo.gp.q; rw [hlo.1]; norm_num)
    (by change 0 ≤ c; linarith) h5 (by change 0 ≤ kt; linarith) (by change 0 ≤ c; linarith) ω hi hn
    H'

/-- *First contact.* Outside probability `V^{−75}` every grid node from `i_w` to `T` lies in the
guard with a strict margin in each condition: on every leg from its start to its end node, both
included, so the node after the last guarded one and the two sides of every return are covered. -/
theorem inner_firstContact (lo : LowPar) (hlo : lo.OK) : ForHosts' lo fun _ pr _ M h =>
    h.μ {ω | ω ∈ h.warm ∧ ¬ ∀ p ≤ pr.J M, h.LegIn p ω} ≤
      ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-75 : ℝ)) := by
  refine (InLow.and inLow_range (first_constants lo hlo)).mono
    fun kt sl c cx pr e M H h hok => ?_
  obtain ⟨⟨r1, -, r3, -, r5⟩, hC₁, hRs1, -, hcv8, C1, Rs, cp, δj, a0, δ, hC1, hC1C, hRs, hcv, ha0,
      -,
    hδ1, hδj, hδa, hU, hM, hΛ, hJ, hlast, hΛT, hrow⟩ := H
  refine (measure_mono ?_).trans (first_host hok hC₁ hRs1 hcv8 hC1 hC1C hRs hcv ha0 hδ1 hδj
    hδa hU hM hΛ hJ hlast hΛT hrow)
  rintro ω ⟨hω, hn⟩
  classical
  have hex : ∃ p, p ≤ pr.J M ∧ ¬ h.LegIn p ω := by
    push Not at hn
    exact hn
  obtain ⟨hp, hbad⟩ := Nat.find_spec hex
  have hst : ∀ p' < Nat.find hex, h.LegIn p' ω := fun p' hp' => by
    by_contra hc
    exact Nat.find_min hex hp' ⟨hp'.le.trans hp, hc⟩
  obtain ⟨Ng, hN⟩ := hok.hyps
  have hle : Nat.find hex ≤ pr.J M + 1 := by omega
  exact ⟨hω, Nat.find hex, hp, reach_of_first hlo hok.coh hN r1 r3 r5
    (by rw [hok.comp.1]; exact hle) ((hok.coh.1.monotone hle).trans hok.nodes.2.2.le) hst, hst,
    hbad⟩

/-- *Arrival.* Every return up to `T` is reached, with its estimates and the low source ceilings
through order 30, outside probability `V^{−60}`. -/
theorem inner_arrival (lo : LowPar) (hlo : lo.OK) : ForHosts' lo fun lo pr _ M h =>
    h.μ {ω | ω ∈ h.warm ∧ ∃ i ∈ Finset.Icc 1 (pr.J M + 1), ¬ (h.Reach ω i ∧
      RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (srcOf lo.Sl pr.H₁) h.ms lo.ρ₀
        lo.κm i)} ≤ ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-60 : ℝ)) := by
  have hL : InLow fun _ _ _ _ _ _ M => 1 ≤ lastTime M :=
    InLow.of_order (first_order ((first_lastTime 0).mono fun _ h => h.2.2.1))
  refine (InLow.and hL (InLow.and inLow_range (InLow.and (inner_firstContact lo hlo)
    (inner_run_low lo hlo)))).mono fun kt sl c cx pr e M H h ok => ?_
  obtain ⟨hT, ⟨r1, -, r3, -, r5⟩, h1, h2⟩ := H
  refine (measure_mono (t := _ ∪ _) ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (h1 h ok) (h2 h ok)).trans (first_small_add
    (first_vol_two hT ok.vol.2)).2))
  rintro ω ⟨w, i, hi, n⟩
  by_cases hr : ∀ p ≤ pr.J M, h.LegIn p ω
  · obtain ⟨Ng, hN⟩ := ok.hyps
    have hi' := (Finset.mem_Icc.1 hi).2
    have hre : h.Reach ω i := reach_of_first hlo ok.coh hN r1 r3 r5
      (by rw [ok.comp.1]; exact hi') ((ok.coh.1.monotone hi').trans ok.nodes.2.2.le)
      fun p hp => hr p (by omega)
    exact Or.inr ⟨w, i, hi, hre, fun hg => n ⟨hre, hg⟩⟩
  · exact Or.inl ⟨w, hr⟩

end Anderson2D.Inner

end

end
