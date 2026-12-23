module

public import Anderson2D.Inner.Candidates
public import Anderson2D.Inner.HostAdapter
public import Anderson2D.Inner.LastFrames
public import Anderson2D.Inner.LastResponse
public import Anderson2D.Inner.LastTransfer
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Inner.RunEst
public import Anderson2D.Inner.TwoHistories
public import Anderson2D.Inner.Witness

/-!
# The frames of the last test in the order of the low constants

The protected spaces of the last family in the buffer of a component, §33.5, for every evolution in
the order of the ceilings of §33.7.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Inner

/-- The bound of the exceptional event of the last lists, for every evolution at the constants
`lo, pr, e, M`. -/
def lastFramesLow_concl (lo : LowPar) (pr : CenPar) (e M : ℝ) : Prop :=
  ∀ h : CenHost, h.OK lo pr e M →
    h.μ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo pr M ω ∧ h.GrowGood lo pr M ω ∧
      LogCapLe (h.dT pr M ω) (h.logZ pr M) ∧
      ∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧ ¬ h.LastLists pr M ω S} ≤ h.small

set_option maxHeartbeats 1000000 in
-- All constants are fixed in one context, in the order of §33, before the union over lists.
/-- The protected spaces of the last family at given `k, H₁, τ, α, H₂`, for the later constants in
their order. The guard of `lo` may depend on `H₂`: the coefficient of the kept bound is chosen here,
not at `H₁`. -/
private theorem lastFramesLow_tail (lo : LowPar) (hlo : lo.OK) (hK : LegKeepStmt)
    (hF : LastFloorStmt) (k : ℕ) {H₁ τ : ℝ} (hH₁1 : 1 ≤ H₁) (hτ : 0 < τ) (α H₂ : ℝ) :
    ∀ᶠ Hs : ℝ in atTop, ∀ᶠ C₁ : ℝ in atTop, ∀ᶠ D₁ : ℝ in atTop, ∀ᶠ Rs : ℝ in atTop,
    ∀ᶠ c₂ : ℝ in 𝓝[>] 0, ∀ᶠ c₃ : ℝ in 𝓝[>] 0, ∀ᶠ H₃ : ℝ in atTop, ∀ e : ℝ, 0 < e →
    ∀ᶠ cv : ℝ in 𝓝[>] 0, ∀ᶠ AF : ℝ in atTop, ∀ᶠ N0 : ℝ in atTop, ∀ᶠ M : ℝ in atTop,
    lastFramesLow_concl lo
      ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ e M := by
  obtain ⟨hq, hJ1, hAc1, -, -, -, -, -, -, -, -, -, -, hcq0, -, hCq, -, -, -, hCF0, -⟩ := hlo
  have hgp : 0 < lo.gp.q ∧ lo.gp.q < 1 ∧ 1 ≤ lo.gp.J ∧ 1 ≤ lo.gp.Ac :=
    ⟨by rw [hq]; norm_num, by rw [hq]; norm_num, hJ1, hAc1⟩
  have hpow : 0 < lo.pow := by
    unfold LowPar.pow
    linarith
  obtain ⟨H0K, -, hK⟩ := hK lo.gp hgp lo.aH lo.pow hpow
  obtain ⟨H0F, -, hF⟩ := hF lo.gp hgp lo.aH lo.pow hpow
  obtain ⟨Hk, hHk⟩ : ∃ Hk : ℝ, Hk = 2 * max H₁ (max H0K H0F) := ⟨_, rfl⟩
  have hHk1 : H₁ ≤ Hk / 2 := by rw [hHk]; linarith [le_max_left H₁ (max H0K H0F)]
  have hHk3 : max H0K H0F ≤ Hk / 2 := by rw [hHk]; linarith [le_max_right H₁ (max H0K H0F)]
  have hHkK : H0K ≤ Hk := by linarith [le_max_left H0K H0F]
  have hHkF : H0F ≤ Hk := by linarith [le_max_right H0K H0F]
  obtain ⟨Ce, ce, γK, T0, hCe, hce, hγK, -, AF0K, hK⟩ :=
    hK (1 / 80) (1 / 20) Hk (by norm_num) (by norm_num) (by norm_num) hHkK
  obtain ⟨CF, cF, γF, hCF, hcF, hγF, AF0F, hF⟩ := hF Hk hHkF
  obtain ⟨Tj, hTj⟩ := keptSpace_jump Hk (1 / 80) (1 / 20) (by linarith) (by norm_num)
    (by norm_num)
  refine Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_ge_atTop (320 : ℝ)] with C₁ hC₁
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop (10 : ℝ)] with Rs hRs
  refine Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ => ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with H₃ hH₃ e _
  obtain ⟨cm, hcm⟩ : ∃ cm : ℝ, cm = min ce cF := ⟨_, rfl⟩
  have hcm0 : 0 < cm := hcm ▸ lt_min hce hcF
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < cm / 248 by positivity)] with cv hcv
  filter_upwards [eventually_ge_atTop (max AF0K AF0F)] with AF hAF
  obtain ⟨N0K, hK⟩ := hK AF ((le_max_left _ _).trans hAF)
  obtain ⟨N0F, hF⟩ := hF AF ((le_max_right _ _).trans hAF)
  filter_upwards [eventually_ge_atTop (max N0K N0F)] with N0 hN0
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = lo.Cq + 1 := ⟨_, rfl⟩
  obtain ⟨Cm, hCm⟩ : ∃ Cm : ℝ, Cm = max Ce CF := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 + 406 * Rs + 4 * C₁ + H₁ ^ 2 * C' + C' / γK + C' / γF +
      4 * (2 * Cm + 15) * C' / (3 * cm) +
      100 * (Rs + 3 * Cm * C' + 2 + H₃ * (Rs + C' + 2)) := ⟨_, rfl⟩
  filter_upwards [lastFrames_rows A (max (7 * Cm + 1) 64) (max (max 1 T0) Tj),
    cen_schedule_eventually (ε := τ / 200) (C₁ := C₁) (R := Rs) (div_pos hτ (by norm_num))
      (by linarith only [hC₁]) (by linarith only [hRs])] with M hM hsch
  obtain ⟨hMK, hΛ0, hAw⟩ := hM
  obtain ⟨hJ2, hJle, -, -, hTup, -, -, -, -, hlc⟩ := hsch
  intro h hOK
  obtain ⟨lo', hlo'⟩ : ∃ lo' : LowPar, lo' = lo := ⟨_, rfl⟩
  rw [← hlo'] at hOK ⊢
  have egp : lo'.gp = lo.gp := by rw [hlo']
  have eaH : lo'.aH = lo.aH := by rw [hlo']
  have epw : lo'.pow = lo.pow := by rw [hlo']
  have ecq : lo'.cq = lo.cq := by rw [hlo']
  have eCq : lo'.Cq = lo.Cq := by rw [hlo']
  -- sizes of `M`
  simp only [max_le_iff] at hMK hΛ0
  obtain ⟨hM7, hM64⟩ := hMK
  obtain ⟨⟨hΛ1, hΛT0⟩, hΛTj⟩ := hΛ0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.log M := ⟨_, rfl⟩
  rw [← hΛ] at hΛ1 hΛT0 hΛTj hAw hJle
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) hM64
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM64
  have hexpΛ : Real.exp Λ = M := hΛ ▸ Real.exp_log hM0
  have hΛM : Λ ≤ M := hΛ ▸ Real.log_le_self hM0.le
  have hC'2 : 2 ≤ C' := by
    rw [hC']
    linarith only [hCq]
  have hC'0 : 0 < C' := lt_of_lt_of_le two_pos hC'2
  have hCm1 : 1 ≤ Cm := hCm ▸ hCe.trans (le_max_left _ _)
  have hCm0 : 0 < Cm := lt_of_lt_of_le one_pos hCm1
  have hCeC : Ce ≤ Cm := hCm ▸ le_max_left _ _
  have hCFC : CF ≤ Cm := hCm ▸ le_max_right _ _
  have hce' : cm ≤ ce := hcm ▸ min_le_left _ _
  have hcF' : cm ≤ cF := hcm ▸ min_le_right _ _
  have hrp : ∀ a c : ℝ, a ≤ c → M ^ a ≤ M ^ c := fun a c hac =>
    Real.rpow_le_rpow_of_exponent_le hM1 hac
  have hrm : ∀ a c : ℝ, M ^ a * M ^ c = M ^ (a + c) := fun a c => (Real.rpow_add hM0 a c).symm
  have hrpos : ∀ a : ℝ, 0 < M ^ a := fun a => Real.rpow_pos_of_pos hM0 a
  have hr1 : M ^ (1 : ℝ) = M := Real.rpow_one M
  have hr0 : M ^ (0 : ℝ) = 1 := Real.rpow_zero M
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = M ^ (-(3 / 10 ^ 9) : ℝ) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ hrpos _
  rw [← hδ] at hAw
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Λ ^ 2 * δ := ⟨_, rfl⟩
  rw [← hw] at hAw
  have hw0 : 0 < w := hw ▸ mul_pos (pow_pos (lt_of_lt_of_le one_pos hΛ1) 2) hδ0
  have hΛ2 : Λ ≤ Λ ^ 2 := le_self_pow₀ hΛ1 two_ne_zero
  have hΛ21 : 1 ≤ Λ ^ 2 := hΛ1.trans hΛ2
  have hδw : δ ≤ w := hw ▸ le_mul_of_one_le_left hδ0.le hΛ21
  -- each constant of `A` alone
  have hrow : ∀ B : ℝ, B ≤ A → B * w ≤ 1 := fun B hB =>
    (mul_le_mul_of_nonneg_right hB hw0.le).trans hAw
  have t2 : 0 ≤ 406 * Rs := mul_nonneg (by norm_num) (le_trans (by norm_num) hRs)
  have t3 : 0 ≤ 4 * C₁ := mul_nonneg (by norm_num) (le_trans (by norm_num) hC₁)
  have t4 : 0 ≤ H₁ ^ 2 * C' := mul_nonneg (sq_nonneg _) hC'0.le
  have t5 : 0 ≤ C' / γK := (div_pos hC'0 hγK).le
  have t6 : 0 ≤ C' / γF := (div_pos hC'0 hγF).le
  have t7 : 0 ≤ 4 * (2 * Cm + 15) * C' / (3 * cm) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hCm0])) hC'0.le)
      (mul_nonneg (by norm_num) hcm0.le)
  have t8 : 0 ≤ 100 * (Rs + 3 * Cm * C' + 2 + H₃ * (Rs + C' + 2)) := by
    have h1 : 0 ≤ H₃ * (Rs + C' + 2) := mul_nonneg hH₃ (by linarith only [hRs, hC'0])
    have h2 : 0 ≤ Cm * C' := mul_nonneg hCm0.le hC'0.le
    linarith only [h1, h2, hRs]
  have r2 : 2 * w ≤ 1 := hrow 2 (by rw [hA]; linarith only [t2, t3, t4, t5, t6, t7, t8])
  have rT : 406 * Rs * w ≤ 1 := hrow _ (by rw [hA]; linarith only [t2, t3, t4, t5, t6, t7, t8])
  have rC : 4 * C₁ * w ≤ 1 := hrow _ (by rw [hA]; linarith only [t2, t3, t4, t5, t6, t7, t8])
  have rH : H₁ ^ 2 * C' * w ≤ 1 := hrow _ (by rw [hA]; linarith only [t2, t3, t4, t5, t6, t7, t8])
  have rK : C' / γK * w ≤ 1 := hrow _ (by rw [hA]; linarith only [t2, t3, t4, t5, t6, t7, t8])
  have rF : C' / γF * w ≤ 1 := hrow _ (by rw [hA]; linarith only [t2, t3, t4, t5, t6, t7, t8])
  have rU : 4 * (2 * Cm + 15) * C' / (3 * cm) * w ≤ 1 :=
    hrow _ (by rw [hA]; linarith only [t2, t3, t4, t5, t6, t7, t8])
  have rD : 100 * (Rs + 3 * Cm * C' + 2 + H₃ * (Rs + C' + 2)) * w ≤ 1 :=
    hrow _ (by rw [hA]; linarith only [t2, t3, t4, t5, t6, t7, t8])
  have hδh : δ ≤ 1 / 2 := hδw.trans (by linarith only [r2])
  have hΛδ : Λ ≤ M ^ (3 / 10 ^ 9 : ℝ) := by
    have h1 : Λ ^ 2 * δ ≤ 1 := by
      rw [← hw]
      linarith only [r2, hw0]
    rw [hδ, Real.rpow_neg hM0.le, ← div_eq_mul_inv, div_le_one (hrpos _)] at h1
    exact hΛ2.trans h1
  have hΛM1 : Λ * M ^ (-1 : ℝ) ≤ w := by
    rw [hw, hδ]
    exact mul_le_mul hΛ2 (hrp _ _ (by norm_num)) (hrpos _).le (sq_nonneg _)
  -- the data of the host
  obtain ⟨hrange, hYq, hYQ, -, -⟩ := hOK.range
  rw [eCq, ← hC'] at hrange
  rw [ecq] at hYq
  rw [eCq] at hYQ
  obtain ⟨-, hKlo, -, hp1, -⟩ := hrange
  rw [← hΛ] at hKlo hYQ
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = h.K M := ⟨_, rfl⟩
  rw [← hKdef] at hKlo
  have hMΛ : 0 < M / Λ := div_pos hM0 (lt_of_lt_of_le one_pos hΛ1)
  have hK0 : 0 < K := pos_of_mul_pos_right (lt_of_lt_of_le hMΛ hKlo) hC'0.le
  have hY0 : 0 < h.Y := by
    rw [← hΛ] at hYq
    exact lt_of_lt_of_le (mul_pos hcq0 (lt_of_lt_of_le one_pos hΛ1)) hYq
  have hγ0 : (h.R.leg 0).γ = 1 / K := hKdef ▸ hOK.scale.2
  have hγpos : 0 < (h.R.leg 0).γ := hγ0 ▸ one_div_pos.2 hK0
  have hinvK : 1 / K ≤ C' * Λ * M ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ hK0 hM0, one_mul]
    rw [div_le_iff₀ (lt_of_lt_of_le one_pos hΛ1)] at hKlo
    linarith only [hKlo]
  have hγw : 1 / K ≤ C' * w := by
    refine hinvK.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hΛM1 hC'0.le
  have hγK' : (h.R.leg 0).γ ≤ γK := by
    refine hγ0 ▸ hγw.trans ?_
    rw [div_mul_eq_mul_div, div_le_one hγK] at rK
    exact rK
  have hγF' : (h.R.leg 0).γ ≤ γF := by
    refine hγ0 ▸ hγw.trans ?_
    rw [div_mul_eq_mul_div, div_le_one hγF] at rF
    exact rF
  -- the times
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = cenJ C₁ Rs M := ⟨_, rfl⟩
  rw [← hJ] at hJ2 hJle hTup
  have hJ' : (⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ : CenPar).J M = J :=
    hJ.symm
  have hnodes : ∀ j, 1 ≤ j → j ≤ J → tN h.R j = C₁ * Λ * Rs ^ (j - 1) := fun j h1 h2 => by
    rw [hOK.nodes.1 j h1 (by rw [hJ']; exact h2), hΛ]
    rfl
  have hlast : tN h.R (J + 1) = lastTime M := by
    have h1 := hOK.nodes.2.1
    rwa [hJ'] at h1
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = lastTime M := ⟨_, rfl⟩
  have hdP : ∀ x : ℝ, dPow M x = M ^ (x / 10000) := fun x => by
    unfold dPow Transmission.transD
    rw [← Real.rpow_mul hM0.le]
    congr 1
    ring
  have hT : T = M ^ (1 - 1 / 10 ^ 8 : ℝ) := by
    rw [hTdef, lastTime, hdP, sub_eq_add_neg, ← hrm, hr1]
    congr 2
    norm_num
  have hC₁Λ : 320 * Λ ≤ C₁ * Λ := mul_le_mul_of_nonneg_right hC₁ (le_trans zero_le_one hΛ1)
  have hTlow : ∀ j, 1 ≤ j → j ≤ J → C₁ * Λ ≤ tN h.R j := fun j h1 h2 => by
    rw [hnodes j h1 h2]
    exact le_mul_of_one_le_right (by linarith only [hC₁Λ, hΛ1])
      (one_le_pow₀ (by linarith only [hRs]))
  have hTpos : ∀ j, 1 ≤ j → j ≤ J → 0 < tN h.R j := fun j h1 h2 =>
    lt_of_lt_of_le (by linarith only [hC₁Λ, hΛ1]) (hTlow j h1 h2)
  obtain ⟨TJ, hTJdef⟩ : ∃ TJ : ℝ, TJ = tN h.R J := ⟨_, rfl⟩
  have hTJpos : 0 < TJ := hTJdef ▸ hTpos J (by omega) le_rfl
  have hTJ : TJ ≤ Rs * M ^ (1 - 136 / 10 ^ 9 : ℝ) := by
    have h1 : levelTime C₁ Rs M J = TJ := by
      rw [hTJdef, hnodes J (by omega) le_rfl, hΛ]
      rfl
    rw [h1, ← hTdef] at hTup
    have h2 : 0 < T := hT ▸ hrpos _
    rw [div_lt_iff₀ h2] at hTup
    have h3 : dPow M (-(126 / 100000)) * T = M ^ (1 - 136 / 10 ^ 9 : ℝ) := by
      rw [hdP, hT, hrm]
      congr 1
      norm_num
    rw [mul_assoc, h3] at hTup
    exact hTup.le
  have hTJsmall : TJ ≤ T / 406 := by
    have h1 : M ^ (1 - 136 / 10 ^ 9 : ℝ) ≤ δ * T := by
      rw [hδ, hT, hrm]
      exact hrp _ _ (by norm_num)
    have h2 : Rs * (δ * T) ≤ Rs * (w * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδw (hT ▸ (hrpos _).le))
        (le_trans (by norm_num) hRs)
    have h3 : 406 * Rs * w * T ≤ 1 * T := mul_le_mul_of_nonneg_right rT (hT ▸ (hrpos _).le)
    have h4 := hTJ.trans (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ Rs by linarith only [hRs]))
    rw [le_div_iff₀ (show (0 : ℝ) < 406 by norm_num)]
    calc TJ * 406 ≤ Rs * (w * T) * 406 :=
          mul_le_mul_of_nonneg_right (h4.trans h2) (by norm_num)
      _ = 406 * Rs * w * T := by ring
      _ ≤ T := h3.trans_eq (one_mul T)
  have hThalf : M ^ (1 / 2 : ℝ) ≤ T := hT ▸ hrp _ _ (by norm_num)
  have hsq64 : (8 : ℝ) ≤ M ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) hM64)
  have hT8 : 8 ≤ T := hsq64.trans hThalf
  have hTM : T ≤ M := by
    refine hT ▸ (hrp _ 1 (by norm_num)).trans_eq hr1
  -- lengths
  have hbl : (listBlock M : ℝ) ≤ M ^ (135 / 10 ^ 9 : ℝ) := by
    unfold listBlock
    refine (Nat.floor_le ?_).trans (le_of_eq ?_)
    · rw [hdP]
      exact (hrpos _).le
    · rw [hdP]
      congr 1
      norm_num
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = M ^ (1 - 20 / 10 ^ 9 : ℝ) := ⟨_, rfl⟩
  have hP0 : 0 < P := hP ▸ hrpos _
  have hlc' : (lastCount M : ℝ) ≤ 2 * M ^ (1 - 155 / 10 ^ 9 : ℝ) := by
    refine hlc.trans (le_of_eq ?_)
    rw [hdP, mul_assoc, sub_eq_add_neg, ← hrm, hr1]
    congr 3
    norm_num
  have hlen : (lastCount M : ℝ) * listBlock M ≤ 2 * P := by
    refine (mul_le_mul hlc' hbl (Nat.cast_nonneg _) (mul_nonneg two_pos.le (hrpos _).le)).trans
      (le_of_eq ?_)
    rw [mul_assoc, hrm, hP]
    congr 2
    norm_num
  have hnP : (lastCount M : ℝ) ≤ P := by
    refine hlc'.trans ?_
    have h1 : M ^ (1 - 155 / 10 ^ 9 : ℝ) ≤ δ * P := by
      rw [hδ, hP, hrm]
      exact hrp _ _ (by norm_num)
    have h2 : δ * P ≤ 1 / 2 * P := mul_le_mul_of_nonneg_right hδh hP0.le
    linarith only [h1, h2]
  have h2PM : 2 * P ≤ M := by
    have h1 : P ≤ δ * M := by
      have h2 : δ * M = M ^ (1 - 3 / 10 ^ 9 : ℝ) := by
        rw [hδ, sub_eq_add_neg, ← hrm, hr1, mul_comm]
      rw [h2, hP]
      exact hrp _ _ (by norm_num)
    have h3 : δ * M ≤ 1 / 2 * M := mul_le_mul_of_nonneg_right hδh hM0.le
    linarith only [h1, h3]
  have hΛP : Λ ≤ P := hΛδ.trans (hP ▸ hrp _ _ (by norm_num))
  have hP1 : 1 ≤ P := hΛ1.trans hΛP
  -- the step of the lists
  have hstep : (h.step M : ℝ) + 1 ≤ M := by
    have h1 : h.mass M ≤ M := by
      have h2 : 0 ≤ excessVar h.o M := by
        unfold excessVar
        cases h.o
        · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
        · exact (Real.exp_pos _).le
      unfold CenHost.mass trialMassOf
      refine (inv_anti₀ (inv_pos.2 hM0) (le_add_of_nonneg_right h2)).trans (le_of_eq (inv_inv M))
    have h3 : 0 < h.mass M := by
      have h4 : h.K M = h.mass M / h.Y := rfl
      rw [hKdef, h4] at hK0
      exact (div_pos_iff_of_pos_right hY0).1 hK0
    have h5 : (h.step M : ℝ) ≤ M ^ (135 / 10 ^ 9 : ℝ) * Λ := by
      have h6 : (h.step M : ℝ) ≤ (listBlock M : ℝ) * max (Real.log (h.mass M)) 0 := by
        have h7 : h.step M ≤ ⌊(listBlock M : ℝ) * max (Real.log (h.mass M)) 0⌋₊ :=
          Nat.floor_le_floor (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
        exact (Nat.cast_le.2 h7).trans
          (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)))
      refine h6.trans (mul_le_mul hbl (max_le ?_ (le_trans zero_le_one hΛ1))
        (le_max_right _ _) (hrpos _).le)
      rw [hΛ]
      exact Real.log_le_log h3 h1
    have h8 : M ^ (135 / 10 ^ 9 : ℝ) * Λ ≤ M ^ (1 / 2 : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hΛδ (hrpos _).le).trans ?_
      rw [hrm]
      exact hrp _ _ (by norm_num)
    have h9 : M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) = M := by
      rw [hrm]
      norm_num
    have h10 : (8 : ℝ) * M ^ (1 / 2 : ℝ) ≤ M :=
      (mul_le_mul_of_nonneg_right hsq64 (hrpos _).le).trans_eq h9
    have h11 : (1 : ℝ) ≤ M ^ (1 / 2 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
    linarith only [h5, h8, h10, h11]
  have hlogstep : Real.log (4 * ((h.step M : ℝ) + 1) ^ 4) ≤ 10 * Λ := by
    have h1 : 4 * ((h.step M : ℝ) + 1) ^ 4 ≤ M ^ 10 := by
      have h2 : ((h.step M : ℝ) + 1) ^ 4 ≤ M ^ 4 :=
        pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) hstep 4
      have h3 : (4 : ℝ) ≤ M ^ 6 :=
        le_trans (le_trans (by norm_num) hM64) (le_self_pow₀ hM1 (by norm_num))
      calc 4 * ((h.step M : ℝ) + 1) ^ 4 ≤ M ^ 6 * M ^ 4 :=
            mul_le_mul h3 h2 (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) 4)
              (pow_nonneg hM0.le 6)
        _ = M ^ 10 := by ring
    refine (Real.log_le_log (mul_pos (by norm_num)
      (pow_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) 4)) h1).trans (le_of_eq ?_)
    rw [Real.log_pow, ← hΛ]
    norm_num
  -- the legs
  obtain ⟨Ng, hRH'⟩ := hOK.hyps
  have hRH : ∀ i, RunHyps (h.R.leg i) lo.gp lo.aH Ng N0 AF lo.pow := by
    rw [← egp, ← eaH, ← epw]
    exact hRH'
  obtain ⟨pr, hpr⟩ : ∃ pr : CenPar,
      pr = ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ := ⟨_, rfl⟩
  rw [← hpr] at hOK hJ' ⊢
  have hprN : pr.N0 = N0 := by rw [hpr]
  have hprA : pr.AF = AF := by rw [hpr]
  have hprH : pr.H₁ = H₁ := by rw [hpr]
  have hprC : pr.C₁ = C₁ := by rw [hpr]
  have hprR : pr.Rs = Rs := by rw [hpr]
  have hprH3 : pr.H₃ = H₃ := by rw [hpr]
  have hprcv : pr.cv = cv := by rw [hpr]
  have hRHpr : ∀ i, RunHyps (h.R.leg i) lo'.gp lo'.aH Ng pr.N0 pr.AF lo'.pow := by
    rw [hprN, hprA, egp, eaH, epw]
    exact hRH
  obtain ⟨τs, hτs, hτs'⟩ := lastFrames_stops h hOK hRHpr
  obtain ⟨hmono, hk0, hpar, -⟩ := hOK.coh
  have hstarti := hOK.start
  have hleg0 : legEnd h.R 0 = C₁ * Λ := by
    have e : legEnd h.R 0 = tN h.R 1 := rfl
    rw [e, hnodes 1 le_rfl (by omega)]
    norm_num
  have hKeep := hK h.L h.n h.Ωs h.P h.R Ng τs hOK.coh
    (fun i => lastFrames_mono ((le_max_left _ _).trans hN0) (hRH i)) hγK'
    (by
      rw [hleg0]
      linarith only [hΛT0, hC₁Λ, hΛ1])
    (by
      have e : gridTime (h.R.leg 0).g (h.R.ret 0) = tN h.R 0 := rfl
      rw [e, hleg0]
      have h1 := hstarti.2
      rw [← hΛ] at h1
      linarith only [h1, hC₁Λ, hΛ1])
    (J - 1) (fun i hi => hτs i (by rw [hJ']; omega))
    (fun i hi => by
      have e1 : legEnd h.R i = tN h.R (i + 1) := rfl
      have e2 : legEnd h.R (i + 1) = tN h.R (i + 1 + 1) := rfl
      rw [e1, e2, hnodes (i + 1) (by omega) (by omega), hnodes (i + 1 + 1) (by omega) (by omega),
        Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ]
      have h1 : 0 ≤ C₁ * Λ * Rs ^ i :=
        mul_nonneg (mul_nonneg (by linarith only [hC₁]) (by linarith only [hΛ1]))
          (pow_nonneg (by linarith only [hRs]) _)
      exact (mul_le_mul_of_nonneg_right hRs h1).trans_eq (by ring))
  have htJ : (h.R.leg J).t (legLen h.R J) = T := by
    have e : (h.R.leg J).t (legLen h.R J) = tN h.R (J + 1) := by
      unfold Run.t tN legLen
      rw [(hpar J).2.2.2.1, hk0 J]
      congr 1
      have := hmono (Nat.lt_succ_self J)
      simp only [Nat.succ_eq_add_one] at this
      omega
    rw [e, hlast, hTdef]
  have ht0 : (h.R.leg J).t 0 = TJ := by
    unfold Run.t
    rw [hTJdef]
    unfold tN
    rw [(hpar J).2.2.2.1, hk0 J, add_zero]
  have hγJ : (h.R.leg J).γ = 1 / K := (hpar J).2.1.trans hγ0
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = T - TJ := ⟨_, rfl⟩
  have hg1 : 1 ≤ g := by linarith only [hg, hTJsmall, hT8]
  have hgT : g ≤ T := by linarith only [hg, hTJpos]
  have hFloor := hF h.L h.n h.Ωs h.P (h.R.leg J) Ng (τs J) (legLen h.R J)
    (lastFrames_mono ((le_max_right _ _).trans hN0) (hRH J))
    (hγJ ▸ hγ0 ▸ hγF') (hτs J hJ'.ge).1 (hτs J hJ'.ge).2
    (by rw [htJ, ht0, ← hg]; exact hg1)
  -- the powers in the deficiency and in the exceptional probabilities
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = M * dPow M (-(22 / 100000)) := ⟨_, rfl⟩
  have hlamv : lam = M ^ (1 - 22 / 10 ^ 9 : ℝ) := by
    rw [hlam, hdP, sub_eq_add_neg, ← hrm, hr1]
    congr 2
    norm_num
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = M * dPow M (-(25 / 100000)) := ⟨_, rfl⟩
  have hxv : x = M ^ (1 - 25 / 10 ^ 9 : ℝ) := by
    rw [hx, hdP, sub_eq_add_neg, ← hrm, hr1]
    congr 2
    norm_num
  have hx0 : 0 < x := hxv ▸ hrpos _
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = lam * w := ⟨_, rfl⟩
  have hQv : Q = Λ ^ 2 * M ^ (1 - 25 / 10 ^ 9 : ℝ) := by
    rw [hQ, hw, hlamv, hδ, mul_left_comm, hrm]
    congr 2
    norm_num
  have hQlow : ∀ a : ℝ, a ≤ 1 - 25 / 10 ^ 9 → M ^ a ≤ Q := fun a ha => by
    rw [hQv]
    exact (hrp _ _ ha).trans (le_mul_of_one_le_left (hrpos _).le hΛ21)
  have hQlowΛ : ∀ a : ℝ, a ≤ 1 - 25 / 10 ^ 9 → Λ * M ^ a ≤ Q := fun a ha => by
    rw [hQv]
    exact mul_le_mul hΛ2 (hrp _ _ ha) (hrpos _).le (sq_nonneg _)
  have hQ0 : 0 ≤ Q := hQv ▸ mul_nonneg (sq_nonneg _) (hrpos _).le
  have hTJQ : TJ ≤ Rs * Q :=
    hTJ.trans (mul_le_mul_of_nonneg_left (hQlow _ (by norm_num))
      (le_trans (by norm_num) hRs))
  have hinvK' : 1 / K ≤ (C' * Λ) ^ 2 * M ^ (-1 : ℝ) := by
    refine hinvK.trans (mul_le_mul_of_nonneg_right ?_ (hrpos _).le)
    have h1 : 1 ≤ C' * Λ :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hC'2]) hΛ1
    exact le_self_pow₀ h1 two_ne_zero
  have hsqK : Real.sqrt (1 / K) ≤ C' * Λ * M ^ (-(1 / 2) : ℝ) := by
    refine Real.sqrt_le_iff.2
      ⟨mul_nonneg (mul_nonneg hC'0.le (le_trans zero_le_one hΛ1)) (hrpos _).le, ?_⟩
    refine hinvK'.trans (le_of_eq ?_)
    rw [mul_pow (C' * Λ), ← Real.rpow_mul_natCast hM0.le]
    congr 2
    norm_num
  have hTsq : T * Real.sqrt (1 / K) ≤ C' * Q := by
    have h1 : T * Real.sqrt (1 / K) ≤ M ^ (1 - 1 / 10 ^ 8 : ℝ) * (C' * Λ * M ^ (-(1 / 2) : ℝ)) :=
      by
        rw [← hT]
        exact mul_le_mul_of_nonneg_left hsqK (le_trans (by norm_num) hT8)
    refine h1.trans ?_
    have h2 : M ^ (1 - 1 / 10 ^ 8 : ℝ) * (C' * Λ * M ^ (-(1 / 2) : ℝ)) =
        C' * (Λ * M ^ (1 - 1 / 10 ^ 8 + -(1 / 2) : ℝ)) := by
      rw [← hrm]
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left (hQlowΛ _ (by norm_num)) hC'0.le
  have hxQ : x ≤ Q := hxv ▸ hQlow _ le_rfl
  have hΛQ : Λ ≤ Q := by
    have h1 := hQlowΛ 0 (by norm_num)
    rwa [hr0, mul_one] at h1
  have hsqTQ : Real.sqrt T ≤ Q := by
    have h1 : Real.sqrt T ≤ M ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt hTM
    exact h1.trans (hQlow _ (by norm_num))
  have hlogZ : h.logZ pr M = H₃ * (TJ + Real.sqrt T + T / Real.sqrt K + Λ) := by
    have h1 : levelTime C₁ Rs M J = TJ := by
      rw [hTJdef, hnodes J (by omega) le_rfl, hΛ]
      rfl
    unfold CenHost.logZ
    rw [hprH3, hprC, hprR, hJ', h1, ← hTdef, ← hKdef, ← hΛ]
  have hTsK : T / Real.sqrt K = T * Real.sqrt (1 / K) := by
    rw [one_div, Real.sqrt_inv, div_eq_mul_inv]
  have hT0' : 0 ≤ T := le_trans (by norm_num) hT8
  have hlogZ0 : 0 ≤ h.logZ pr M := by
    rw [hlogZ, hTsK]
    refine mul_nonneg hH₃ (add_nonneg (add_nonneg (add_nonneg hTJpos.le (Real.sqrt_nonneg _))
      (mul_nonneg hT0' (Real.sqrt_nonneg _))) (le_trans zero_le_one hΛ1))
  have hlogZQ : h.logZ pr M ≤ H₃ * ((Rs + C' + 2) * Q) := by
    rw [hlogZ, hTsK]
    exact mul_le_mul_of_nonneg_left (by linarith only [hTJQ, hsqTQ, hTsq, hΛQ]) hH₃
  -- the deficiency
  have hdef : ∀ md : ℕ, (md : ℝ) ≤ 2 * P → 1 / 80 * TJ + CF * (g * Real.sqrt (1 / K) +
      g * md * (1 / K)) + x + (h.logZ pr M + Λ) ≤ 3 / 199 * lam := by
    intro md hmd
    have h1 : g * Real.sqrt (1 / K) ≤ C' * Q :=
      (mul_le_mul_of_nonneg_right hgT (Real.sqrt_nonneg _)).trans hTsq
    have h2 : g * md * (1 / K) ≤ 2 * C' * Q := by
      have h3 : g * md ≤ M ^ (1 - 1 / 10 ^ 8 : ℝ) * (2 * P) :=
        hT ▸ mul_le_mul hgT hmd (Nat.cast_nonneg _) hT0'
      refine (mul_le_mul h3 hinvK (one_div_nonneg.2 hK0.le)
        (mul_nonneg (hrpos _).le (mul_nonneg two_pos.le hP0.le))).trans ?_
      have h4 : M ^ (1 - 1 / 10 ^ 8 : ℝ) * (2 * P) * (C' * Λ * M ^ (-1 : ℝ)) =
          2 * C' * (Λ * M ^ (1 - 1 / 10 ^ 8 + (1 - 20 / 10 ^ 9) + -1 : ℝ)) := by
        rw [hP, ← hrm, ← hrm]
        ring
      rw [h4]
      exact mul_le_mul_of_nonneg_left (hQlowΛ _ (by norm_num)) (mul_nonneg two_pos.le hC'0.le)
    have h5 : CF * (g * Real.sqrt (1 / K) + g * md * (1 / K)) ≤ Cm * (3 * C' * Q) := by
      refine mul_le_mul hCFC (by linarith only [h1, h2]) ?_ hCm0.le
      refine add_nonneg (mul_nonneg (le_trans zero_le_one hg1) (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg (le_trans zero_le_one hg1) (Nat.cast_nonneg _))
          (one_div_nonneg.2 hK0.le))
    have h6 : (Rs + 3 * Cm * C' + 2 + H₃ * (Rs + C' + 2)) * Q ≤ 3 / 199 * lam := by
      have h7 : (Rs + 3 * Cm * C' + 2 + H₃ * (Rs + C' + 2)) * w ≤ 1 / 100 := by
        rw [mul_assoc] at rD
        linarith only [rD]
      have hlam0 : 0 ≤ lam := hlamv ▸ (hrpos _).le
      rw [hQ, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left h7 hlam0).trans ?_
      linarith only [hlam0]
    refine le_trans ?_ h6
    have h8 : 1 / 80 * TJ ≤ Rs * Q := le_trans (by linarith only [hTJpos]) hTJQ
    have h9 : H₃ * ((Rs + C' + 2) * Q) = H₃ * (Rs + C' + 2) * Q := by ring
    have h10 : (Rs + 3 * Cm * C' + 2 + H₃ * (Rs + C' + 2)) * Q =
        Rs * Q + Cm * (3 * C' * Q) + 2 * Q + H₃ * (Rs + C' + 2) * Q := by ring
    linarith only [h8, h5, hxQ, hlogZQ, hΛQ, h9, h10]
  -- the separations of the supertiles
  have hM1' : 1 < M := lt_of_lt_of_le (by norm_num) hM64
  have hexp : ∀ a : ℝ, Real.exp (Λ * a) = M ^ a := fun a => by
    rw [Real.rpow_def_of_pos hM0, ← hΛ]
  have hsM : M ^ 2 < M ^ (30 * C₁) * Real.log M ^ 2 := by
    have h1 : M ^ (2 : ℝ) < M ^ (30 * C₁) := Real.rpow_lt_rpow_of_exponent_lt hM1'
      (by linarith only [hC₁])
    rw [Real.rpow_two] at h1
    rw [← hΛ]
    exact lt_of_lt_of_le h1 (le_mul_of_one_le_right (hrpos _).le hΛ21)
  have hT4 : 4 * C₁ * Λ ≤ T := by
    have h1 : 4 * C₁ * Λ * δ ≤ 1 := by
      refine le_trans ?_ rC
      rw [hw, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΛ2 (by linarith only [hC₁])) hδ0.le
    rw [hδ, Real.rpow_neg hM0.le, ← div_eq_mul_inv, div_le_one (hrpos _)] at h1
    exact h1.trans (hT ▸ hrp _ _ (by norm_num))
  have htj : ∀ j, 2 ≤ j → j ≤ J → 10 * (C₁ * Λ) ≤ tN h.R j := fun j h1 h2 => by
    rw [hnodes j (by omega) h2]
    have h3 : Rs ≤ Rs ^ (j - 1) := le_self_pow₀ (le_trans (by norm_num) hRs) (by omega)
    rw [mul_comm 10]
    exact mul_le_mul_of_nonneg_left (hRs.trans h3) (by linarith only [hC₁Λ, hΛ1])
  have hsT : ∀ j, 2 ≤ j → j ≤ J + 1 →
      6 * (M ^ (30 * C₁) * Real.log M ^ 2) ≤ Real.exp (10 * tN h.R j) := by
    intro j h1 h2
    have h3 : 4 * C₁ * Λ ≤ tN h.R j := by
      rcases Nat.lt_or_ge j (J + 1) with h4 | h4
      · exact le_trans (by linarith only [hC₁Λ, hΛ1]) (htj j h1 (by omega))
      · obtain rfl : j = J + 1 := by omega
        rw [hlast, ← hTdef]
        exact hT4
    have h5 : M ^ (30 * C₁) * M ^ (10 * C₁) ≤ Real.exp (10 * tN h.R j) := by
      rw [hrm, ← hexp]
      refine Real.exp_le_exp.2 ?_
      linarith only [h3]
    refine le_trans ?_ h5
    have h6 : 6 * Λ ^ 2 ≤ M ^ (10 * C₁) := by
      have h7 : (3 : ℝ) ≤ 10 * C₁ := by linarith only [hC₁]
      have h8 : M ^ (3 : ℕ) ≤ M ^ (10 * C₁) := by
        rw [← Real.rpow_natCast]
        exact hrp _ _ (by exact_mod_cast h7)
      refine le_trans ?_ h8
      have h9 : Λ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (le_trans zero_le_one hΛ1) hΛM 2
      calc 6 * Λ ^ 2 ≤ M * M ^ 2 :=
            mul_le_mul (le_trans (by norm_num) hM64) h9 (sq_nonneg _) hM0.le
        _ = M ^ 3 := by ring
    rw [← hΛ]
    calc 6 * (M ^ (30 * C₁) * Λ ^ 2) = M ^ (30 * C₁) * (6 * Λ ^ 2) := by ring
      _ ≤ M ^ (30 * C₁) * M ^ (10 * C₁) := mul_le_mul_of_nonneg_left h6 (hrpos _).le
  have hT1 : Real.exp (8 * tN h.R 1) ≤ 4 * (M ^ (30 * C₁) * Real.log M ^ 2) := by
    rw [hnodes 1 le_rfl (by omega), Nat.sub_self, pow_zero, mul_one,
      show 8 * (C₁ * Λ) = Λ * (8 * C₁) by ring, hexp, ← hΛ]
    have h1 : M ^ (8 * C₁) ≤ M ^ (30 * C₁) := hrp _ _ (by linarith only [hC₁])
    have h2 : M ^ (30 * C₁) ≤ M ^ (30 * C₁) * Λ ^ 2 :=
      le_mul_of_one_le_right (hrpos _).le hΛ21
    have h3 : 0 ≤ M ^ (30 * C₁) * Λ ^ 2 := mul_nonneg (hrpos _).le (sq_nonneg _)
    linarith only [h1, h2, h3]
  have hTj2 : ∀ j, 2 ≤ j → j ≤ J →
      M ^ 2 + Real.exp (8 * tN h.R j) ≤ Real.exp (10 * tN h.R j) := by
    intro j h1 h2
    have h3 := htj j h1 h2
    have h4 : 1 ≤ tN h.R j := le_trans (by linarith only [hC₁Λ, hΛ1]) h3
    have h5 : M ^ 2 ≤ Real.exp (8 * tN h.R j) := by
      rw [← Real.rpow_two, ← hexp]
      exact Real.exp_le_exp.2 (by linarith only [h3, hC₁Λ, hΛ1])
    have h6 : 2 ≤ Real.exp (2 * tN h.R j) :=
      le_trans (by linarith only [h4]) (Real.add_one_le_exp _)
    have h7 : Real.exp (10 * tN h.R j) = Real.exp (8 * tN h.R j) * Real.exp (2 * tN h.R j) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h7]
    have h8 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (8 * tN h.R j)).le
    linarith only [h5, h8]
  -- the floor at the start
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = 1 / (H₁ ^ 2 * h.Y) := ⟨_, rfl⟩
  have hb : Real.exp (-(1 / 80 * legEnd h.R 0 / 4)) ≤ b := by
    have h1 : H₁ ^ 2 * h.Y ≤ M := by
      have h2 : h.Y ≤ C' * Λ := hYQ.trans (mul_le_mul_of_nonneg_right (by linarith only [hC'])
        (le_trans zero_le_one hΛ1))
      have h3 : H₁ ^ 2 * (C' * Λ) * M ^ (-1 : ℝ) ≤ 1 := by
        refine le_trans ?_ rH
        rw [show H₁ ^ 2 * (C' * Λ) * M ^ (-1 : ℝ) = H₁ ^ 2 * C' * (Λ * M ^ (-1 : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left hΛM1 t4
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hM0] at h3
      exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans h3
    have h4 : 0 < H₁ ^ 2 * h.Y := mul_pos (pow_pos (lt_of_lt_of_le one_pos hH₁1) 2) hY0
    rw [hbdef, hleg0]
    refine le_trans ?_ (one_div_le_one_div_of_le h4 h1)
    rw [one_div M, ← hexpΛ, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith only [hC₁Λ])
  -- the exceptional probability of one list
  have hper : ∀ (root : ℤ × ℤ) (D : List (ℤ × ℤ)),
      IsListFrom root (lastCount M) (h.step M) (listBlock M) D →
      h.μ {ω | ω ∈ h.warm ∧ h.GrowGood lo' pr M ω ∧ LogCapLe (h.dT pr M ω) (h.logZ pr M) ∧
        (∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧ listSet h.L D ⊆ h.nb M ω S) ∧
        ¬ ∃ W : Submodule ℝ (Site h.L → ℝ), W ≤ coordSp (listSet h.L D) ∧
          (1 - 1 / 50) * ((listSet h.L D).card : ℝ) ≤ Module.finrank ℝ W ∧
          ∀ v ∈ W, Real.exp (-(M * dPow M (-(22 / 100000)))) * ∑ z, v z ^ 2 ≤
            v ⬝ᵥ ((h.dT pr M ω).G.map Complex.im *ᵥ v)} ≤
        ENNReal.ofReal (Real.exp ((Cm + 1) * (2 * P) - cm * K + 3 * Λ)) := by
    intro root D hD
    have hlD : (D.length : ℝ) ≤ 2 * P := by
      have h1 : (D.length : ℝ) ≤ (lastCount M : ℝ) * listBlock M := by
        exact_mod_cast hD.length_le
      exact h1.trans hlen
    refine (lastFrames_list' (Hk := Hk) h hOK hRHpr hτs' (by rw [hprH]; exact hHk1) (Ce := Ce)
      (ce := ce) (CF := CF) (cF := cF) (Tj := Tj) (b := b) (x := x)
      (u := h.logZ pr M + Real.log M) (lam := lam) hD
      (by rw [hJ']; exact hKeep) (by rw [hJ']; exact hFloor) (hprH ▸ hH₁1) hY0 hγpos
      (by rw [hprH]; exact hbdef) hb (by rw [hJ']; exact hJ2) hTj
      (by
        rw [hJ', ← hTJdef]
        have h1 := hTlow J (by omega) le_rfl
        rw [← hTJdef] at h1
        linarith only [h1, hΛTj, hC₁Λ, hΛ1])
      (by rw [hJ']; exact hTpos) hx0 hlam rfl hlogZ0
      (by
        rw [← hΛ, hexpΛ]
        exact hlD.trans h2PM)
      (hlamv ▸ hrpos _) (by rw [← hΛ]; exact (le_trans zero_le_one hΛ1)) (by rw [hprC]; exact hsM)
      (by rw [hprC, hJ']; exact hsT) (by rw [hprC]; exact hT1) (by rw [hJ']; exact hTj2)
      (by
        intro md hmd
        rw [hJ', htJ, ht0, hγJ, ← hg, ← hTJdef, ← hΛ]
        exact hdef md (le_trans (by exact_mod_cast hmd) hlD))).trans ?_
    rw [hJ', htJ, ht0, hγJ, hγ0, ← hg]
    have hdiv : ∀ a : ℝ, a / (1 / K) = a * K := fun a => by
      rw [div_div_eq_mul_div, div_one]
    obtain ⟨Ek, hEk⟩ : ∃ Ek : ℝ, Ek = Real.exp ((Cm + 1) * D.length - cm * K) := ⟨_, rfl⟩
    have hEk0 : 0 < Ek := hEk ▸ Real.exp_pos _
    have hg0 : 0 ≤ g := le_trans zero_le_one hg1
    have hgM : g ≤ M := hgT.trans hTM
    have hA1 : ∀ i ∈ Finset.range J, Ce * (1 + legEnd h.R i) *
        Real.exp (Ce * D.length - ce / (1 / K)) ≤ Cm * (1 + M) * Ek := by
      intro i hi
      rw [Finset.mem_range] at hi
      have e : legEnd h.R i = tN h.R (i + 1) := rfl
      have h1 : tN h.R (i + 1) ≤ TJ := by
        rw [hTJdef, hnodes (i + 1) (by omega) (by omega), hnodes J (by omega) le_rfl]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (le_trans (by norm_num) hC₁)
          (le_trans zero_le_one hΛ1))
        exact pow_le_pow_right₀ (le_trans (by norm_num) hRs) (by omega)
      have h2 : 0 ≤ tN h.R (i + 1) := (hTpos (i + 1) (by omega) (by omega)).le
      have h3 : Real.exp (Ce * D.length - ce / (1 / K)) ≤ Ek := by
        rw [hEk, hdiv]
        refine Real.exp_le_exp.2 ?_
        have h4 : Ce * D.length ≤ (Cm + 1) * D.length :=
          mul_le_mul_of_nonneg_right (by linarith only [hCeC]) (Nat.cast_nonneg _)
        have h5 : cm * K ≤ ce * K := mul_le_mul_of_nonneg_right hce' hK0.le
        linarith only [h4, h5]
      rw [e]
      refine mul_le_mul (mul_le_mul hCeC (by linarith only [h1, hTJsmall, hTM, hT0'])
        (by linarith only [h2]) hCm0.le) h3 (Real.exp_pos _).le
        (mul_nonneg hCm0.le (by linarith only [hM0]))
    have hA2 : ∀ J' ∈ (Finset.univ : Finset (Fin D.length)).powerset,
        Real.exp (-(cF * x ^ 2 / (1 / K * g))) +
          CF * (1 + g) * Real.exp (CF * J'.card - cF / (1 / K)) ≤
          (1 + Cm * (1 + M)) * Real.exp (Cm * D.length - cm * K) := by
      intro J' _
      have hmd : (J'.card : ℝ) ≤ D.length := by
        have h1 := Finset.card_le_univ J'
        rw [Fintype.card_fin] at h1
        exact_mod_cast h1
      have h5 : cm * K ≤ cF * K := mul_le_mul_of_nonneg_right hcF' hK0.le
      have h6 : 0 ≤ Cm * (D.length : ℝ) := mul_nonneg hCm0.le (Nat.cast_nonneg _)
      have h1 : Real.exp (-(cF * x ^ 2 / (1 / K * g))) ≤ Real.exp (Cm * D.length - cm * K) := by
        have h2 : g ≤ x ^ 2 := by
          have h3 : M ≤ x ^ 2 := by
            have h4 : x ^ 2 = M ^ (2 - 50 / 10 ^ 9 : ℝ) := by
              rw [hxv, sq, hrm]
              congr 1
              norm_num
            rw [h4]
            refine le_of_eq_of_le hr1.symm (hrp _ _ (by norm_num))
          exact hgM.trans h3
        have h7 : cF * K ≤ cF * x ^ 2 / (1 / K * g) := by
          have e : 1 / K * g = g / K := by ring
          rw [e, div_div_eq_mul_div, le_div_iff₀ (lt_of_lt_of_le one_pos hg1)]
          have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hcF.le hK0.le)
          linarith only [this]
        exact Real.exp_le_exp.2 (by linarith only [h7, h5, h6])
      have h8 : CF * (1 + g) * Real.exp (CF * J'.card - cF / (1 / K)) ≤
          Cm * (1 + M) * Real.exp (Cm * D.length - cm * K) := by
        refine mul_le_mul (mul_le_mul hCFC (by linarith only [hgM]) (by linarith only [hg0])
          hCm0.le) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
          (mul_nonneg hCm0.le (by linarith only [hM0]))
        have h9 : CF * (J'.card : ℝ) ≤ Cm * D.length :=
          mul_le_mul hCFC hmd (Nat.cast_nonneg _) hCm0.le
        rw [hdiv]
        linarith only [h9, h5]
      linarith only [h1, h8]
    have hn1 : ∀ i ∈ Finset.range J, 0 ≤ Ce * (1 + legEnd h.R i) *
        Real.exp (Ce * D.length - ce / (1 / K)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have e : legEnd h.R i = tN h.R (i + 1) := rfl
      have h2 : 0 ≤ tN h.R (i + 1) := (hTpos (i + 1) (by omega) (by omega)).le
      exact mul_nonneg (mul_nonneg (le_trans zero_le_one hCe) (by rw [e]; linarith only [h2]))
        (Real.exp_pos _).le
    have hn2 : ∀ J' ∈ (Finset.univ : Finset (Fin D.length)).powerset,
        0 ≤ Real.exp (-(cF * x ^ 2 / (1 / K * g))) +
          CF * (1 + g) * Real.exp (CF * J'.card - cF / (1 / K)) := fun J' _ =>
      add_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg (le_trans zero_le_one hCF) (by linarith only [hg0]))
          (Real.exp_pos _).le)
    rw [← ENNReal.ofReal_sum_of_nonneg hn1, ← ENNReal.ofReal_sum_of_nonneg hn2,
      ← ENNReal.ofReal_add (Finset.sum_nonneg hn1) (Finset.sum_nonneg hn2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hS1 := Finset.sum_le_sum hA1
    have hS2 := Finset.sum_le_sum hA2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hS1
    rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hS2
    have h2k : ((2 ^ D.length : ℕ) : ℝ) * Real.exp (Cm * D.length - cm * K) ≤ Ek := by
      have h1 : ((2 ^ D.length : ℕ) : ℝ) ≤ Real.exp (D.length : ℝ) := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ)
          linarith only [this]
        have h3 := pow_le_pow_left₀ two_pos.le h2 D.length
        rw [← Real.exp_natCast_mul, mul_one] at h3
        exact_mod_cast h3
      refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [hEk, ← Real.exp_add]
      congr 1
      ring
    have hS3 : ((2 ^ D.length : ℕ) : ℝ) * ((1 + Cm * (1 + M)) *
        Real.exp (Cm * D.length - cm * K)) ≤ (1 + Cm * (1 + M)) * Ek := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h2k
        (add_nonneg zero_le_one (mul_nonneg hCm0.le (by linarith only [hM0])))
    have hJM : (J : ℝ) ≤ 1 + M := by
      have h1 : 1 ≤ Real.log Rs := by
        rw [Real.le_log_iff_exp_le (by linarith only [hRs])]
        have := Real.exp_one_lt_d9
        linarith only [this, hRs]
      have h2 : Λ / Real.log Rs ≤ Λ := div_le_self (le_trans zero_le_one hΛ1) h1
      linarith only [hJle, h2, hΛM]
    have hpoly : (J : ℝ) * (Cm * (1 + M)) + (1 + Cm * (1 + M)) ≤ M ^ 3 := by
      have h1 : (J : ℝ) * (Cm * (1 + M)) ≤ (1 + M) * (Cm * (1 + M)) :=
        mul_le_mul_of_nonneg_right hJM (mul_nonneg hCm0.le (by linarith only [hM0]))
      have h2 : (1 + M) * (Cm * (1 + M)) + Cm * (1 + M) ≤ Cm * (6 * M ^ 2) := by
        have h3 : (1 + M) * (2 + M) ≤ 6 * M ^ 2 := by
          have h5 : M ≤ M ^ 2 := le_self_pow₀ hM1 two_ne_zero
          have h6 : (1 + M) * (2 + M) = 2 + 3 * M + M ^ 2 := by ring
          linarith only [h5, h6, hM64]
        have h4 := mul_le_mul_of_nonneg_left h3 hCm0.le
        linarith only [h4]
      have h5 : 1 ≤ Cm * M ^ 2 + M ^ 2 := by
        have h6 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
        have h7 : 0 ≤ Cm * M ^ 2 := mul_nonneg hCm0.le (sq_nonneg _)
        linarith only [h6, h7]
      have h8 : (7 * Cm + 1) * M ^ 2 ≤ M * M ^ 2 := mul_le_mul_of_nonneg_right hM7 (sq_nonneg _)
      have h9 : M * M ^ 2 = M ^ 3 := by ring
      linarith only [h1, h2, h5, h8, h9]
    have hfin : Real.exp ((Cm + 1) * (2 * P) - cm * K + 3 * Λ) =
        M ^ 3 * Real.exp ((Cm + 1) * (2 * P) - cm * K) := by
      rw [Real.exp_add, mul_comm, ← hexpΛ, ← Real.exp_natCast_mul]
      norm_num
    have hEkP : Ek ≤ Real.exp ((Cm + 1) * (2 * P) - cm * K) := by
      rw [hEk]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hlD (show (0 : ℝ) ≤ Cm + 1 by linarith only [hCm0])
      linarith only [this]
    rw [hfin]
    refine le_trans ?_ (mul_le_mul hpoly hEkP hEk0.le (pow_nonneg hM0.le 3))
    have e : (J : ℝ) * (Cm * (1 + M) * Ek) = (J : ℝ) * (Cm * (1 + M)) * Ek := by ring
    rw [e] at hS1
    linarith only [hS1, hS2, hS3]
  -- all the lists
  obtain ⟨Ds, hDc, hDs, hDr⟩ := lastFrames_reps h.L (lastCount M) (h.step M) (listBlock M)
  obtain ⟨E, hE⟩ : ∃ E : List (ℤ × ℤ) → Set h.Ω, E = fun D => {ω | ω ∈ h.warm ∧
      h.GrowGood lo' pr M ω ∧ LogCapLe (h.dT pr M ω) (h.logZ pr M) ∧
      (∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧ listSet h.L D ⊆ h.nb M ω S) ∧
      ¬ ∃ W : Submodule ℝ (Site h.L → ℝ), W ≤ coordSp (listSet h.L D) ∧
        (1 - 1 / 50) * ((listSet h.L D).card : ℝ) ≤ Module.finrank ℝ W ∧
        ∀ v ∈ W, Real.exp (-(M * dPow M (-(22 / 100000)))) * ∑ z, v z ^ 2 ≤
          v ⬝ᵥ ((h.dT pr M ω).G.map Complex.im *ᵥ v)} := ⟨_, rfl⟩
  have hsub : {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo' pr M ω ∧ h.GrowGood lo' pr M ω ∧
      LogCapLe (h.dT pr M ω) (h.logZ pr M) ∧
      ∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧ ¬ h.LastLists pr M ω S} ⊆
        ⋃ D ∈ Ds, E D := by
    rintro ω ⟨hwm, -, -, hGG, hLC, S, hS, hWC, hnL⟩
    unfold CenHost.LastLists at hnL
    simp only [not_forall] at hnL
    obtain ⟨root, D, hD, hDnb, hnW⟩ := hnL
    obtain ⟨D', hD', hls, -⟩ := hDr root D hD
    refine Set.mem_biUnion hD' ?_
    rw [hE]
    refine ⟨hwm, hGG, hLC, ⟨S, hS, hWC, ?_⟩, ?_⟩
    · rw [hls]
      exact hDnb
    · rw [hls]
      exact hnW
  have hμ : ∀ D ∈ Ds, h.μ (E D) ≤
      ENNReal.ofReal (Real.exp ((Cm + 1) * (2 * P) - cm * K + 3 * Λ)) := fun D hD => by
    obtain ⟨root, hr⟩ := hDs D hD
    rw [hE]
    exact hper root D hr
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hμ).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), CenHost.small]
  refine ENNReal.ofReal_le_ofReal ?_
  have hL0 : (0 : ℝ) < (h.L : ℝ) ^ 2 :=
    pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)) 2
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = pVol h.L := ⟨_, rfl⟩
  have hLp : (h.L : ℝ) ^ 2 = Real.exp (p - 1) := by
    have e : p - 1 = Real.log ((h.L : ℝ) ^ 2) := by
      rw [hp]
      unfold pVol
      ring
    rw [e, Real.exp_log hL0]
  have hvol : p ≤ cv * K := by
    have h1 := hOK.vol.1
    rwa [hprcv, ← hKdef, ← hp] at h1
  have hcount : (Ds.card : ℝ) ≤
      Real.exp (p - 1) * (6 * Real.exp (10 * Λ * lastCount M)) := by
    have h1 : (Ds.card : ℝ) ≤
        (h.L : ℝ) ^ 2 * (6 * (4 * ((h.step M : ℝ) + 1) ^ 4) ^ lastCount M) := by
      exact_mod_cast hDc
    have h2 : (4 * ((h.step M : ℝ) + 1) ^ 4) ^ lastCount M ≤ Real.exp (10 * Λ * lastCount M) := by
      have h3 : 4 * ((h.step M : ℝ) + 1) ^ 4 ≤ Real.exp (10 * Λ) := by
        refine (Real.log_le_iff_le_exp (mul_pos (by norm_num)
          (pow_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) 4))).1 hlogstep
      refine (pow_le_pow_left₀ (mul_nonneg (by norm_num)
        (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) 4)) h3 _).trans (le_of_eq ?_)
      rw [← Real.exp_natCast_mul, mul_comm]
    rw [← hLp]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 (by norm_num)) hL0.le)
  have h62 : 62 * p ≤ cm * K / 4 := by
    have h1 : cv * K ≤ cm / 248 * K := mul_le_mul_of_nonneg_right hcv.2.le hK0.le
    linarith only [h1, hvol]
  have hmain : (2 * Cm + 15) * (Λ * P) ≤ 3 / 4 * (cm * K) := by
    have h1 : M ≤ C' * K * Λ := by
      rwa [div_le_iff₀ (lt_of_lt_of_le one_pos hΛ1)] at hKlo
    have h2 : P ≤ δ * M := by
      have h3 : δ * M = M ^ (1 - 3 / 10 ^ 9 : ℝ) := by
        rw [hδ, sub_eq_add_neg, ← hrm, hr1, mul_comm]
      rw [h3, hP]
      exact hrp _ _ (by norm_num)
    have h4 : (2 * Cm + 15) * C' * w ≤ 3 / 4 * cm := by
      have h5 : 4 * (2 * Cm + 15) * C' / (3 * cm) * w =
          (2 * Cm + 15) * C' * w * 4 / (3 * cm) := by ring
      rw [h5, div_le_one (mul_pos (by norm_num) hcm0)] at rU
      linarith only [rU]
    have h6 : (2 * Cm + 15) * (Λ * P) * M ≤ 3 / 4 * (cm * K) * M := by
      have h7 : (2 * Cm + 15) * (Λ * P) * M ≤ (2 * Cm + 15) * (Λ * (δ * M)) * (C' * K * Λ) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one hΛ1))
          (by linarith only [hCm0])) h1 hM0.le ?_
        exact mul_nonneg (by linarith only [hCm0])
          (mul_nonneg (le_trans zero_le_one hΛ1) (mul_nonneg hδ0.le hM0.le))
      have h8 : (2 * Cm + 15) * (Λ * (δ * M)) * (C' * K * Λ) =
          (2 * Cm + 15) * C' * w * (K * M) := by
        rw [hw]
        ring
      have h9 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hK0.le hM0.le)
      linarith only [h7, h8, h9]
    exact le_of_mul_le_mul_right h6 hM0
  have hn : (lastCount M : ℝ) ≤ P := hnP
  have hexpo : p - 1 + 2 + 10 * Λ * lastCount M + ((Cm + 1) * (2 * P) - cm * K + 3 * Λ) ≤
      (p - 1) * (-61) := by
    have h1 : 10 * Λ * lastCount M ≤ 10 * (Λ * P) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hn (le_trans zero_le_one hΛ1)) (by norm_num)
    have h2 : (Cm + 1) * (2 * P) ≤ 2 * (Cm + 1) * (Λ * P) := by
      have h3 : P ≤ Λ * P := le_mul_of_one_le_left hP0.le hΛ1
      have h4 := mul_le_mul_of_nonneg_left h3
        (show (0 : ℝ) ≤ 2 * (Cm + 1) by linarith only [hCm0])
      linarith only [h4]
    have h5 : 3 * Λ ≤ 3 * (Λ * P) :=
      mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (le_trans zero_le_one hΛ1) hP1) (by norm_num)
    have h6 : 0 ≤ cm * K := mul_nonneg hcm0.le hK0.le
    linarith only [h1, h2, h5, h6, hmain, h62]
  have h6e : (6 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h2]
    have h3 : (2.7 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) h1)
    refine le_trans ?_ (mul_le_mul h3 h3 (by norm_num) (Real.exp_pos 1).le)
    norm_num
  rw [Real.rpow_def_of_pos hL0, show Real.log ((h.L : ℝ) ^ 2) = p - 1 by
    rw [hLp, Real.log_exp]]
  refine (mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le).trans ?_
  have hfac : Real.exp (p - 1) * (6 * Real.exp (10 * Λ * lastCount M)) *
      Real.exp ((Cm + 1) * (2 * P) - cm * K + 3 * Λ) ≤
      Real.exp (p - 1 + 2 + 10 * Λ * lastCount M + ((Cm + 1) * (2 * P) - cm * K + 3 * Λ)) := by
    have e : Real.exp (p - 1 + 2 + 10 * Λ * lastCount M +
          ((Cm + 1) * (2 * P) - cm * K + 3 * Λ)) =
        Real.exp (p - 1) * (Real.exp 2 * Real.exp (10 * Λ * lastCount M)) *
          Real.exp ((Cm + 1) * (2 * P) - cm * K + 3 * Λ) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h6e (Real.exp_pos _).le) (Real.exp_pos _).le)
      (Real.exp_pos _).le
  exact hfac.trans (Real.exp_le_exp.2 hexpo)

/-- on the evolution: the protected spaces of the last family at `T` with floor
`e^{−MD^{−.00022}}` in the buffer of every last component. -/
theorem inner_lastLists' (lo : LowPar) (hlo : lo.OK) (hK : LegKeepStmt) (hF : LastFloorStmt) :
    ForHosts' lo fun lo pr _ M h =>
    h.μ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo pr M ω ∧ h.GrowGood lo pr M ω ∧
      LogCapLe (h.dT pr M ω) (h.logZ pr M) ∧
      ∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧ ¬ h.LastLists pr M ω S} ≤ h.small := by
  refine InLow.of_mid (Q := fun lo pr _ M h =>
    h.μ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.RunGood lo pr M ω ∧ h.GrowGood lo pr M ω ∧
      LogCapLe (h.dT pr M ω) (h.logZ pr M) ∧
      ∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧ ¬ h.LastLists pr M ω S} ≤ h.small) hlo ?_
  unfold InLow InOrder
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with kt hkt
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with sl hsl
  filter_upwards [eventually_ge_atTop (2 * kt)] with c hc
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with cx hcx
  refine Eventually.of_forall fun k => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₁ hH₁
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  refine Eventually.of_forall fun α => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₂ hH₂
  exact lastFramesLow_tail (lo.mid kt sl c cx H₂) (hlo.mid hkt hsl hc hcx hH₂) hK hF k hH₁ hτ α H₂

end Anderson2D.Inner
