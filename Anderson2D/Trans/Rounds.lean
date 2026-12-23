module

public import Anderson2D.Inner.CompareLegs
public import Anderson2D.Inner.GuardMargin
public import Anderson2D.Resp.Sources
public import Anderson2D.Trans.HostAdapter
public import Anderson2D.Trans.LowOrder
public import Anderson2D.Trans.RoundCore
public import Anderson2D.Trans.RoundHost
public import Anderson2D.Trans.RoundTrans
public import Anderson2D.Trans.RoundTransfer
public import Anderson2D.Trans.Rows

/-!
# The arrival at a round

After `s − 1` passed rounds the return at `t_s` is reached with the stopped estimates and the
comparisons at slack one half.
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

/-! ### The rows of one evolution -/

section Host

variable {h : TrnHost} {lo : TrnLow} {pr : CenPar} {e M B δ : ℝ}

/-- Small constants. -/
private theorem rounds_small (X : ℝ) {Y : ℝ} (hY : 0 < Y) : ∀ᶠ δ : ℝ in 𝓝[>] 0, X * δ ≤ Y := by
  have h : Tendsto (fun δ : ℝ => X * δ) (𝓝[>] 0) (𝓝 (X * 0)) :=
    (tendsto_id.const_mul X).mono_left nhdsWithin_le_nhds
  rw [mul_zero] at h
  exact (h.eventually_lt_const hY).mono fun _ h => h.le

/-- The times of the returns: `log K ≤ 2Λ ≤ T_0`, `K ≤ L`, the gap before the first return, the
ratios of the return times, and `T_i ≤ p/100`. -/
private theorem rounds_times (hok : h.OK lo pr e M)
    (hrow : RoundHost_Rows pr lo.D₂ B δ M (h.K M) (pVol h.L)) (hB : lo.Cq + 1 ≤ B) (hB1 : 1 ≤ B)
    (hCq : 0 ≤ lo.Cq) (hRs : 1 < pr.Rs) (hδ1 : pr.Rs * δ ≤ 1) :
    Real.log (h.K M) ≤ 2 * Real.log M ∧ 2 * Real.log M ≤ tN h.R 0 ∧ h.K M ≤ h.L ∧
      (∀ C, 0 ≤ C → 62 * C ≤ pr.C₁ → C * (1 + tN h.R 0) ≤ tN h.R 1) ∧
      (∀ i, 1 ≤ i → i < lvJ pr M + 500 → pr.Rs * tN h.R i ≤ tN h.R (i + 1)) ∧
      (∀ i, 1 ≤ i → i ≤ lvJ pr M + 500 → tN h.R 1 ≤ tN h.R i) ∧
      (∀ i, i ≤ lvJ pr M + 500 → tN h.R i ≤ pVol h.L / 100) ∧
      ∀ i, 1 ≤ i → i ≤ lvJ pr M → 2 * Real.log M ≤ tN h.R i := by
  have hΛ := hrow.log
  have hM0 : 0 < M := by linarith only [hrow.one_le]
  have hK0 : 0 < h.K M := by linarith only [hrow.oneK]
  have hH := hrow.two_le
  have hT0 : ∀ i, 0 ≤ tN h.R i := fun i => chain_time_nonneg _ _
  have htN : ∀ j, 1 ≤ j → j ≤ lvJ pr M → tN h.R j = levelTime pr.C₁ pr.Rs M j := by
    intro j h1 h2
    rw [hok.nodes.1 j h1 (by omega)]
    unfold lvT
    rw [ite_eq_left h2]
  have htR : ∀ r, r ≤ 500 → tN h.R (lvJ pr M + r) = roundTime pr.C₁ pr.Rs M r := by
    intro r hr
    rw [hok.nodes.1 _ (by omega) (by omega), roundHost_lvT]
  have hT1 : tN h.R 1 = pr.C₁ * Real.log M := by
    rw [htN 1 le_rfl (by omega)]
    simp [levelTime]
  have hlogK : Real.log (h.K M) ≤ 2 * Real.log M := by
    have h2 := Real.log_le_log hK0 (hok.range.1.2.2.1)
    rw [Real.log_mul (by linarith only [hCq]) hM0.ne'] at h2
    linarith only [h2, Real.log_le_sub_one_of_pos (by linarith only [hCq] : 0 < lo.Cq + 1), hB, hΛ]
  have h500 := (hrow.rnd 500 (by norm_num) le_rfl).2.2.2.2.2.2.2.1
  have hratio : ∀ i, 1 ≤ i → i < lvJ pr M + 500 → pr.Rs * tN h.R i ≤ tN h.R (i + 1) := by
    intro i hi1 hi2
    rcases Nat.lt_or_ge i (lvJ pr M) with hi | hi
    · rw [htN _ hi1 hi.le, htN _ (by omega) hi]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      unfold levelTime
      rw [show j + 1 + 1 - 1 = j + 1 from rfl, show j + 1 - 1 = j from rfl, pow_succ]
      exact le_of_eq (by ring)
    · obtain ⟨r, rfl⟩ : ∃ r, i = lvJ pr M + r := ⟨i - lvJ pr M, by omega⟩
      rw [htR _ (by omega), add_assoc, htR _ (by omega)]
      obtain ⟨r1, -, -, -, -, -, r7, -⟩ := hrow.rnd (r + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at r7
      calc _ ≤ pr.Rs * (δ * roundTime pr.C₁ pr.Rs M (r + 1)) :=
            mul_le_mul_of_nonneg_left r7 (by linarith only [hRs])
        _ = pr.Rs * δ * roundTime pr.C₁ pr.Rs M (r + 1) := by ring
        _ ≤ _ := mul_le_of_le_one_left r1.le hδ1
  have hstep : ∀ i, 1 ≤ i → i < lvJ pr M + 500 → tN h.R i ≤ tN h.R (i + 1) := fun i h1 h2 =>
    (le_mul_of_one_le_left (hT0 i) hRs.le).trans (hratio i h1 h2)
  have hmono : ∀ i, 1 ≤ i → ∀ j, i ≤ j → j ≤ lvJ pr M + 500 → tN h.R i ≤ tN h.R j := by
    intro i hi j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hij ih => exact fun hj => (ih (by omega)).trans (hstep j (by omega) (by omega))
  have hs := hok.start
  have hl := hok.startLate
  have hgap : ∀ C, 0 ≤ C → 62 * C ≤ pr.C₁ → C * (1 + tN h.R 0) ≤ tN h.R 1 := fun C hC h1 => by
    rw [hT1]
    have h2 := mul_le_mul_of_nonneg_left (by linarith only [hs.2, hB1, hΛ] :
      1 + tN h.R 0 ≤ 62 * Real.log M) hC
    have h3 := mul_le_mul_of_nonneg_right h1 (by linarith only [hB1, hΛ] : 0 ≤ Real.log M)
    linarith only [h2, h3]
  have hT01 : tN h.R 0 ≤ tN h.R 1 := by
    rw [hT1]
    have h1 := hok.free
    have h2 : h.R.ret 0 ≤ h.R.ret 1 := hok.coh.1.monotone zero_le_one
    rw [← hT1]
    exact gridTime_mono _ h2
  have hle : ∀ i, i ≤ lvJ pr M + 500 → tN h.R i ≤ pVol h.L / 100 := by
    intro i hi
    have h1 : tN h.R i ≤ tN h.R (lvJ pr M + 500) := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact hT01.trans (hmono 1 le_rfl _ (by omega) le_rfl)
      · exact hmono i hi0 _ hi le_rfl
    rw [htR _ le_rfl] at h1
    linarith only [h1, h500, hok.vol.2]
  refine ⟨hlogK, by linarith only [hl, hB1, hΛ], ?_, hgap, hratio,
    fun i h1 h2 => hmono 1 le_rfl i h1 h2, hle, fun i h1 h2 =>
      le_trans (by linarith only [hl, hB1, hΛ]) (hT01.trans (hmono 1 le_rfl i h1 (by omega)))⟩
  have h2 := hle 0 (Nat.zero_le _)
  unfold pVol at h2
  rw [Real.log_pow] at h2
  push_cast at h2
  exact (Real.log_le_log_iff hK0 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L))).1
    (by linarith only [h2, hlogK, hl, hB1, hΛ])

/-- A union over the sets of the count, each of failure at most `V^{−D₀−C_F−3}`. -/
private theorem rounds_count (hok : h.OK lo pr e M) (hlo : lo.OK)
    (hp : lo.CF ≤ 3 * (pVol h.L - 1)) :
    ((roundHost_sets h).card : ℝ) * ((h.L : ℝ) ^ 2) ^ (-lo.pow) ≤ ((h.L : ℝ) ^ 2) ^ (-88 : ℝ) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCF, -, -, -, -, hc⟩ := hlo.1
  have hp0 : 1 ≤ pVol h.L := hok.range.1.2.2.2.1
  have hN : ((roundHost_sets h).card : ℝ) ≤ Real.exp (lo.CF * pVol h.L) := by
    have h1 := hc h.N₁ h.N₂ (pVol h.L) (by
      unfold pVol
      have h2 : (0 : ℝ) < (h.N₁ : ℝ) * h.N₂ := by
        have a := Nat.pos_of_ne_zero (NeZero.ne h.N₁)
        have b := Nat.pos_of_ne_zero (NeZero.ne h.N₂)
        positivity
      linarith [Real.log_le_log h2 hok.count]) (by linarith)
    refine le_trans (le_of_eq ?_) h1
    rw [← Set.ncard_coe_finset]
    simp [roundHost_sets]
  have hL : (0 : ℝ) < (h.L : ℝ) ^ 2 := by
    have : (0 : ℝ) < h.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)
    positivity
  have h1 : Real.log ((h.L : ℝ) ^ 2) = pVol h.L - 1 := by unfold pVol; ring
  rw [Real.rpow_def_of_pos hL, Real.rpow_def_of_pos hL, h1]
  refine (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  unfold LowPar.pow
  nlinarith

/-- The entry bounds at the starts of the legs: `(2 + 7τ)T_h + log 2` after an ordinary return and
`24c₃a_st_s` after a round. -/
def rounds_gc (pr : CenPar) (M : ℝ) (T : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p = 0 then T 0 else if p ≤ lvJ pr M then (2 + 7 * pr.τ) * T p + Real.log 2 else
    24 * (pr.c₃ * roundA M (p - lvJ pr M)) * roundTime pr.C₁ pr.Rs M (p - lvJ pr M)

/-- The rows of §30.4 for the clusters at the round `r`. -/
private theorem rounds_rows {Ca amax a1 : ℝ} (hok : h.OK lo pr e M)
    (hrow : RoundHost_Rows pr lo.D₂ B δ M (h.K M) (pVol h.L)) (hτ : pr.τ ≤ 1 / 40000)
    (hc₃ : 0 < pr.c₃) (hc₃1 : pr.c₃ ≤ 1) (hCa : 1 ≤ Ca) (hB : 30 * Ca ≤ B) (hδ0 : 0 < δ)
    (hδ1 : 2 * Ca * δ ≤ 1) (ham : δ ≤ amax) (ha1 : δ ≤ a1) (hH₃1 : 1 ≤ pr.H₃) (hH₃ : pr.H₃ ≤ B)
    (hKL : h.K M ≤ h.L) {p : ℕ} (hp : lvJ pr M ≤ p) (hp5 : p < lvJ pr M + 500) :
    Ca * √(1 / h.K M) ≤ roundA M (p + 1 - lvJ pr M) ∧ roundA M (p + 1 - lvJ pr M) ≤ amax ∧
      Ca ≤ roundA M (p + 1 - lvJ pr M) ^ 2 * tN h.R (p + 1) ∧
      Ca * (1 + tN h.R p) ≤ tN h.R (p + 1) ∧
      Ca * (1 + rounds_gc pr M (tN h.R) p + √(1 + tN h.R (p + 1)) +
        tN h.R (p + 1) * √(1 / h.K M) + Real.log (2 + tN h.R (p + 1))) ≤
          roundA M (p + 1 - lvJ pr M) * tN h.R (p + 1) ∧
      (⌊pr.H₃ * mPrev M (p + 1 - lvJ pr M)⌋₊ : ℝ) * roundA M (p + 1 - lvJ pr M) ≤ a1 ∧
      (⌊pr.H₃ * mPrev M (p + 1 - lvJ pr M)⌋₊ : ℝ) ≤ (h.L : ℝ) ^ 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, p = lvJ pr M + r := ⟨p - lvJ pr M, by omega⟩
  have hr : lvJ pr M + r + 1 - lvJ pr M = r + 1 := by omega
  have hH := hrow.two_le
  have htR : ∀ r, r ≤ 500 → tN h.R (lvJ pr M + r) = roundTime pr.C₁ pr.Rs M r := by
    intro r hr
    rw [hok.nodes.1 _ (by omega) (by omega), roundHost_lvT]
  have hm := roundHost_mPrev_nonneg hrow.one_le (r + 1)
  rw [hr, add_assoc, htR r (by omega), htR (r + 1) (by omega)]
  obtain ⟨r1, r2, r3, r4, r5, -, r7, -, r9, -⟩ := hrow.rnd (r + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at r7
  have hC0 : 0 < Ca := by linarith only [hCa]
  have hCd : Ca * δ ≤ 1 / 2 := by linarith only [hδ1]
  have hδ' : δ ≤ 1 / 2 := by nlinarith only [hCd, hCa, hδ0]
  have hK1 := hrow.oneK
  have hs0 : 0 < √(h.K M) := Real.sqrt_pos.2 (by linarith only [hK1])
  have hr0 : 0 ≤ roundTime pr.C₁ pr.Rs M r := by
    rw [← htR r (by omega)]
    exact chain_time_nonneg _ _
  set T := roundTime pr.C₁ pr.Rs M (r + 1) with hT
  set t := roundTime pr.C₁ pr.Rs M r with ht
  set a := roundA M (r + 1) with ha
  have haT : a ^ 2 * T ≤ T := mul_le_of_le_one_left r1.le
    (pow_le_one₀ r2.le (by linarith only [r3, hδ']))
  have e1 : √(1 / h.K M) = 1 / √(h.K M) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  refine ⟨?_, r3.trans ham, ?_, ?_, ?_, ?_⟩
  · rw [e1, mul_one_div, div_le_iff₀ hs0]
    have h1 := mul_le_mul_of_nonneg_left r5 hC0.le
    have h2 : Ca * (δ * (a * √(h.K M))) = Ca * δ * (a * √(h.K M)) := by ring
    have h3 := mul_le_mul_of_nonneg_right hCd (mul_pos r2 hs0).le
    linarith only [h1, h2, h3, (mul_pos r2 hs0).le]
  · have h1 := mul_le_mul_of_nonneg_left r4 hC0.le
    have h3 := mul_le_mul_of_nonneg_right hCd (mul_pos (pow_pos r2 2) r1).le
    linarith only [h1, h3, (mul_pos (pow_pos r2 2) r1).le]
  · have h1 := mul_le_mul_of_nonneg_left (r4.trans (mul_le_mul_of_nonneg_left haT hδ0.le)) hC0.le
    have h2 := mul_le_mul_of_nonneg_left r7 hC0.le
    have h3 := mul_le_mul_of_nonneg_right hCd r1.le
    linarith only [h1, h2, h3]
  · obtain ⟨X, hX⟩ : ∃ X, X = 1 + Real.log M + stL pr.c₃ pr.C₁ pr.Rs M (r + 1) + √T +
      T / √(h.K M) := ⟨_, rfl⟩
    have r9' : B * X * Real.log M ≤ δ * (pr.c₃ * a * T / 1000) := by rw [hX]; exact r9
    have hΛ : 1 ≤ Real.log M := by linarith only [hrow.log, hB, hCa]
    have hq : 0 ≤ T / √(h.K M) := div_nonneg r1.le hs0.le
    have hsT := Real.sqrt_nonneg T
    have hgc : rounds_gc pr M (tN h.R) (lvJ pr M + r) ≤
        24 * stL pr.c₃ pr.C₁ pr.Rs M (r + 1) + 1 ∧ 0 ≤ stL pr.c₃ pr.C₁ pr.Rs M (r + 1) := by
      unfold rounds_gc stL
      rw [ite_eq_right (by omega)]
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), htR _ (by omega)]
        have h1 : roundTime pr.C₁ pr.Rs M 0 = levelTime pr.C₁ pr.Rs M (pathH pr.C₁ pr.Rs M) := by
          simp [roundTime, dPow]
        rw [← h1, ← ht]
        have h2 := mul_le_mul_of_nonneg_right hτ hr0
        exact ⟨by linarith only [h2, hr0, Real.log_two_lt_d9], hr0⟩
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
          Nat.add_sub_cancel]
        obtain ⟨-, q2, -⟩ := hrow.rnd r h0 (by omega)
        exact ⟨by linarith only, mul_nonneg (mul_nonneg hc₃.le q2.le) hr0⟩
    have h1 : √(1 + T) ≤ 1 + √T := by
      refine Real.sqrt_le_iff.2 ⟨by linarith only [hsT], ?_⟩
      nlinarith only [Real.mul_self_sqrt r1.le, hsT]
    have h2 : Real.log (2 + T) ≤ 2 + 2 * √T := by
      have h3 : 0 < 1 + √T := by linarith only [hsT]
      have h4 : 2 + T ≤ 2 * (1 + √T) ^ 2 := by nlinarith only [Real.mul_self_sqrt r1.le, hsT]
      have h5 := Real.log_le_log (by linarith only [r1]) h4
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h5
      push_cast at h5
      linarith only [h5, Real.log_le_sub_one_of_pos h3, Real.log_two_lt_d9]
    have h3 : 1 + rounds_gc pr M (tN h.R) (lvJ pr M + r) + √(1 + T) + T * √(1 / h.K M) +
        Real.log (2 + T) ≤ 30 * X := by
      rw [e1, mul_one_div, hX]
      linarith only [hgc.1, hgc.2, h1, h2, hq, hsT, hΛ]
    have hX0 : 0 ≤ X := by rw [hX]; linarith only [hgc.2, hq, hsT, hΛ]
    have h4 : Ca * (30 * X) ≤ B * X := by
      have := mul_le_mul_of_nonneg_right hB hX0
      linarith only [this]
    have hBX : 0 ≤ B * X := mul_nonneg (by linarith only [hB, hC0]) hX0
    have h5 : B * X ≤ B * X * Real.log M := le_mul_of_one_le_right hBX hΛ
    have h6 := (mul_pos r2 r1).le
    have h7 : δ * (pr.c₃ * a * T / 1000) ≤ a * T := by
      have h8 : pr.c₃ * (a * T) ≤ a * T := mul_le_of_le_one_left h6 hc₃1
      have h9 : δ * (pr.c₃ * (a * T)) ≤ pr.c₃ * (a * T) :=
        mul_le_of_le_one_left (mul_nonneg hc₃.le h6) (by linarith only [hδ'])
      have h10 : δ * (pr.c₃ * a * T / 1000) = δ * (pr.c₃ * (a * T)) / 1000 := by ring
      linarith only [h8, h9, h10, h6]
    exact (mul_le_mul_of_nonneg_left h3 hC0.le).trans (by linarith only [h4, h5, r9', h7])
  · obtain ⟨-, h1, h2⟩ := roundHost_parts hrow (by linarith only [hδ']) hH₃
      (by omega : 1 ≤ r + 1) (by omega) (Nat.floor_le (mul_nonneg (by linarith only [hH₃1]) hm))
    have hL1 : (1 : ℝ) ≤ h.L := by linarith only [hK1, hKL]
    exact ⟨h1.trans ha1, (h2.trans hKL).trans (le_self_pow₀ hL1 two_ne_zero)⟩

end Host

/-! ### The events and the estimates on one history -/

section Events

variable {h : TrnHost} {lo lo' : TrnLow} {pr : CenPar} {e M : ℝ}

/-- On the base event with the earlier rounds good, the event of the first contact holds at every
earlier round: all tests pass, (34.13) [trn:logs] holds and every tested component is in the
count. -/
private theorem rounds_ev {ω : h.Ω} (hp : 1 ≤ pVol h.L) (hM : 1 ≤ M) (hH₃ : 0 ≤ pr.H₃) {s : ℕ}
    (hs : s ≤ 500) (hB : ω ∈ h.Base lo pr M) (hP : h.Prev lo pr e M s ω) {i : ℕ}
    (hi : lvJ pr M < i) (his : i < lvJ pr M + s) : ω ∈ roundHost_ev h pr M i := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, i = lvJ pr M + r := ⟨i - lvJ pr M, by omega⟩
  obtain ⟨-, hpre, hpass⟩ := hP r (by omega) (by omega)
  have hr : lvJ pr M + r - lvJ pr M = r := by omega
  refine ⟨hpass, ?_, fun P hT => ?_⟩
  · have h1 := hpre.1.1 _ le_rfl
    rw [show lvJ pr M + r - 1 + 1 = lvJ pr M + r by omega] at h1
    rw [hr]
    exact h1
  · obtain ⟨c1, -, c3, c4, c5, -, -, -, c9⟩ := hB.2.2.2.2 r (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      (fun s' h1 h2 => (hP s' h1 (by omega)).2.2) P hT
    rw [hr]
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, c1, c3⟩, c4, c5.trans ?_, c9⟩
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by linarith) ?_) hH₃
    exact Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_rpow hM (by norm_num)) (by norm_num)

open Classical in
/-- The changes accepted at an ordinary level. -/
private theorem rounds_acc (hok : h.OK lo pr e M) (η : ℝ) {ω : h.Ω} (hω : ω ∈ h.warm) {i : ℕ}
    (hi : i < lvJ pr M) : let F := roundHost_fam h pr M η
    (∀ c < F.nc i, (h.R.acc i c ω ↔ ∀ x, InverseTests (h.R.datAt ω i (h.R.ret (i + 1)))
      (F.cmp i c ω) (F.sup i c ω) x (Real.exp (5 * pr.τ * tN h.R (i + 1)))
        (Real.exp (-(2 * pr.τ * tN h.R (i + 1)))))) ∧
    h.R.Δacc i ω = ∑ c ∈ (Finset.range (F.nc i)).filter
      (fun c => h.R.acc i c ω), F.cmp i c ω := by
  classical
  intro F
  have hnc : F.nc i = h.R.nc i := ite_eq_left hi
  have hθ : lvθ pr M (i + 1) = pr.τ := ite_eq_left (by omega)
  have hF : ∀ c < h.R.nc i, F.cmp i c ω = h.R.comp i c ω ∧ F.sup i c ω = h.R.supp i c ω :=
    fun c hc => ⟨ite_eq_left ⟨hi, hc, hω⟩, ite_eq_left ⟨hi, hc, hω⟩⟩
  refine ⟨fun c hc => ?_, ?_⟩
  · rw [hnc] at hc
    obtain ⟨P, -, hP⟩ := (roundHost_idx hok (by omega : i < lvJ pr M + 499)).2 c hc
    rw [(hF c hc).1, (hF c hc).2, ← hθ]
    exact (hP ω).2.2
  · unfold LegRun.Δacc
    rw [hnc]
    refine Finset.sum_congr (by ext; simp) fun c hc => ?_
    exact (hF c (Finset.mem_range.1 (Finset.mem_filter.1 hc).1)).1.symm

/-- The common event at larger ceilings, without a component. -/
private theorem rounds_good {l : ℕ} [NeZero l] {d : RespData l} {cg : Spatial.CellGrid l} {N : ℕ}
    {Δ : ℕ → Matrix (Site l) (Site l) ℂ} {α T q Hn An Hn' An' : ℝ} {n m₀ : ℕ} {S S' : ℕ → ℝ}
    {m : ℂ} {ρ₀ e : ℝ} (h : UnifGood d cg N Δ α T q Hn An n m₀ S m ρ₀ e) (hm : ∀ a, 0 ≤ d.mass a)
    (hH : Hn ≤ Hn') (hA : An ≤ An') :
    UnifGood d cg 0 (fun _ => 0) α T q Hn' An' n m₀ S' m ρ₀ e := by
  obtain ⟨h1, ⟨p1, p2, p3, p4⟩, h3, -⟩ := h
  exact ⟨h1, ⟨p1, p2, p3.trans hH, continuationTheoremSteps_cellWeighted_mono p4 hA hm⟩, h3,
    fun c hc => absurd hc (Nat.not_lt_zero c)⟩

/-- The masses are positive where the field is. -/
private theorem rounds_mass {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ}
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) (a : Site l) (hy : 0 < (stateData' H0 E γ p).y a) :
    0 < (stateData' H0 E γ p).mass a := by
  change 0 < remVar γ _ / (1 / γ) * (stateData' H0 E γ p).y a ^ 2
  unfold remVar
  positivity

/-- The measure of a host is at most one. -/
private theorem rounds_prob (h : TrnHost) (A : Set h.Ω) : h.μ A ≤ 1 := by
  have : IsProbabilityMeasure (gridMeasure (ι := Site h.L) h.P) := by
    unfold gridMeasure stdGauss
    infer_instance
  exact prob_le_one (μ := gridMeasure (ι := Site h.L) h.P)

end Events

/-! ### The estimates up to a round -/

set_option maxHeartbeats 1000000 in
-- the constants of the legs, of the transfers and of the comparison are chosen in one declaration
/-- For every round `s` one event of probability `V^{−75}` outside which, on the base event with the
earlier rounds good, every node of every leg up to `t_s` lies in the margin guard, the stopped
estimates hold at `t_s`, and the comparisons at slack one half hold there if it is reached. -/
private theorem rounds_run (lo : TrnLow) (hlo : lo.OK) (hE : TransferRootStmt) (hC : CompareStmt')
    (hR : ∀ q aH D KV K0 K60 K120 : ℝ, 0 < q ∧ q ≤ 1 / 8 → 0 < D →
      RespSourcesStmt' q aH D KV K0 K60 K120) : ForTrn' lo fun lo pr e M h =>
    ∀ s, 1 ≤ s → s ≤ 500 → ∃ bad : Set h.Ω,
      h.μ bad ≤ ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-75 : ℝ)) ∧
      ∀ ω ∈ h.Base lo pr M, h.Prev lo pr e M s ω → ω ∉ bad →
        (∀ p < lvJ pr M + s, h.LegIn p ω) ∧ h.UnifS lo pr M s ω ∧
        (h.Reach ω (lvJ pr M + s) → h.CmpAt lo.toLowPar (1 / 2) e (roundTime pr.C₁ pr.Rs M s)
          (h.cg (lvJ pr M + s)) (h.dR ω (lvJ pr M + s))) := by
  classical
  obtain ⟨hq, -, -, hκ0, hκ1, hκ2, hρ0, hρ1, hqg0, hqg1, hCe, hb0, hbB, -, -, hCq, -, -, hD₂, hCF,
    -⟩ := hlo.1
  have hκ : 0 < lo.κm ∧ lo.κm ≤ 1 / 4 ∧ 4 ≤ lo.κp := ⟨hκ0, hκ1, hκ2⟩
  have hpow : 91 ≤ lo.pow := by unfold LowPar.pow; linarith only [hCF]
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁, ρ₁ = min lo.ρ₀ lo.κm := ⟨_, rfl⟩
  have hρ₁0 : 0 < ρ₁ := by rw [hρ₁]; exact lt_min hρ0 hκ0
  have hρ₁κ : ρ₁ ≤ lo.κm := by rw [hρ₁]; exact min_le_right _ _
  have hρ₁ρ : ρ₁ ≤ lo.ρ₀ := by rw [hρ₁]; exact min_le_left _ _
  obtain ⟨Cm, hCm⟩ : ∃ Cm, Cm = max lo.Cm 0 := ⟨_, rfl⟩
  have hCm0 : 0 ≤ Cm := by rw [hCm]; exact le_max_right _ _
  obtain ⟨cK, hcK⟩ : ∃ cK, cK = 2 * lo.D₂ + 4 := ⟨_, rfl⟩
  obtain ⟨Cb, hCb, HB⟩ := roundTrans_base lo.κm lo.κp ρ₁ 1 Cm cK hκ ⟨hρ₁0, hρ₁κ⟩ le_rfl hCm0
  obtain ⟨CjO, hCjO, HO⟩ := roundTrans_ord hE lo.κm lo.κp ρ₁ 1 Cm cK hκ ⟨hρ₁0, hρ₁κ⟩ le_rfl hCm0
  obtain ⟨clo, hclo⟩ : ∃ clo, clo = min ((1 - 1 / 4) ^ 2 * ρ₁ ^ 2)
    ((Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2) := ⟨_, rfl⟩
  obtain ⟨chi, hchi⟩ : ∃ chi, chi = (Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hclo, ← hchi] at HB
  obtain ⟨CjR, hCjR, HR⟩ := roundTrans_round hE lo.κm lo.κp clo chi
    ⟨hκ0, by linarith only [hκ1, hκ2]⟩ ⟨by
      rw [hclo]
      have : 0 < lo.κp + 1 := by linarith only [hκ2]
      exact lt_min (by positivity) (by positivity), by rw [hclo, hchi]; exact min_le_right _ _⟩
  obtain ⟨Cjt, hCjt⟩ : ∃ Cjt : ℕ → ℝ, Cjt = fun j => max (CjO j) (CjR j) := ⟨_, rfl⟩
  have hCjt0 : ∀ j, 0 < Cjt j := fun j => by rw [hCjt]; exact lt_max_of_lt_left (hCjO j)
  obtain ⟨bo, Bo, hbo, hboB, KV₀, HF⟩ := roundCore_legs lo.aH lo.κm lo.κp lo.ρ₀ cK lo.pow
    (1 / 4 * lo.qg) lo.Cent (Real.exp lo.Cent) lo.Cm 1 (lo.b / (1 / 4)) (1 / 4 * lo.B) {0, 60}
    (fun _ => 1 / 4 * lo.Cent) Cjt hCjt0 hpow hκ ⟨hρ0, by linarith only [hρ1]⟩
    ⟨by linarith only [hqg0], by linarith only [hqg1]⟩
    ⟨by positivity, by linarith only [hbB]⟩ (by simp) le_rfl
    fun KV K0 K60 K120 => hR _ _ _ _ _ _ _ (by norm_num) (by linarith only [hpow])
  obtain ⟨C1₀, HC⟩ := hC
  have HS := (trn_start lo hlo).and (trn_ranks' lo hlo)
  unfold ForTrn' InLow at HS ⊢
  filter_upwards [HS, eventually_ge_atTop KV₀] with kt HS hkt
  obtain ⟨Slo, -, c₀, -, HF⟩ := HF kt hkt
  filter_upwards [HS] with sl HS
  filter_upwards [HS, eventually_ge_atTop c₀, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 / bo), eventually_ge_atTop (2 * Bo)] with c HS hc hc1 hcb hcB
  obtain ⟨k₀, HF⟩ := HF c hc
  filter_upwards [HS] with cx HS
  unfold InOrder at HS ⊢
  filter_upwards [HS, eventually_ge_atTop k₀, eventually_ge_atTop 600] with k HS hk₀ hk
  obtain ⟨Hn, S, hHn, hSm, hS1, -, HF⟩ := HF k hk₀ hk
  have HB := HB k S Hn
  have HO := HO k S Hn
  have HR := HR k S (by omega) hSm hS1
  filter_upwards [HS] with H₁ HS
  have hτ0 : (0 : ℝ) < min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15))) :=
    lt_min (by norm_num) (by positivity)
  filter_upwards [HS, Ioc_mem_nhdsGT hτ0] with τ HS hτ
  filter_upwards [HS, Ioc_mem_nhdsGT (div_pos hτ.1 (by positivity : (0 : ℝ) < 10 ^ 5))]
    with α HS hα
  have hτ4 : τ ≤ 1 / 40000 := hτ.2.trans (min_le_left _ _)
  obtain ⟨C1, hC1, Rs0, hRs0, HF⟩ := HF τ hτ.1 hτ.2 α hα.1 hα.2
  obtain ⟨An, hAn, HF⟩ := HF H₁
  have HB := HB An τ α hτ.1 hτ4 hα.1 hα.2
  obtain ⟨CO, hCO, HO⟩ := HO τ α (by omega) hSm hS1 hHn hτ.1 hτ.2 hα.1 hα.2
  obtain ⟨AkO, CtO, a0O, m₀, hAkO, hCtO, ha0O, HO⟩ := HO An hAn
  obtain ⟨AkR, CtR, hAkR, hCtR, HR⟩ := HR ρ₁ Hn cK An hρ₁0 hHn (by linarith only [hcK, hD₂]) hAn
  obtain ⟨Ak, hAkO', hAkR'⟩ : ∃ Ak, AkO ≤ Ak ∧ AkR ≤ Ak := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨Ct, hCtO', hCtR'⟩ : ∃ Ct, CtO ≤ Ct ∧ CtR ≤ Ct := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨Hlow, hHlow, HF⟩ := HF Ak Ct (hAkO.trans_le hAkO') (hCtO.trans_le hCtO')
  -- the constants of the comparison
  obtain ⟨Hq, hHq1, hHq2⟩ : ∃ Hq, Hn ≤ Hq ∧ lo.Cent ≤ Hq := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨Dq, hDq⟩ : ∃ Dq : ℕ → ℝ, Dq = fun j => Cjt j * (1 + S j) ^ (2 * j + 6) := ⟨_, rfl⟩
  have hS0 : ∀ j, 0 ≤ S j := fun j => zero_le_one.trans (hS1 j)
  have hDq0 : ∀ j, 0 ≤ Dq j := fun j => by
    rw [hDq]
    exact mul_nonneg (hCjt0 j).le (pow_nonneg (by linarith only [hS0 j]) _)
  obtain ⟨Cq, hCq1, hCq2⟩ : ∃ Cq, Ct ≤ Cq ∧ ∀ j ≤ k, Dq j ≤ Cq :=
    ⟨Ct + ∑ j ∈ Finset.range (k + 1), Dq j,
      le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hDq0 j), fun j hj =>
        (Finset.single_le_sum (fun j _ => hDq0 j) (Finset.mem_range.2 (by omega))).trans
          (le_add_of_nonneg_left (hCtO.trans_le hCtO').le)⟩
  filter_upwards [HS, eventually_ge_atTop Hlow] with H₂ HS hH₂
  have hH₂1 := hHlow.trans hH₂
  obtain ⟨cp, δj, a0, a1, cs, η, Ca, amax, hcp, hδj, ha0, ha1, hcs, hcs1, hη, hCa, hamax, AF0,
    HF⟩ := HF H₂ hH₂
  have HC := HC ⟨1 / 8, c, H₂, kt, c⟩ lo.aH lo.κm lo.κp lo.ρ₀ lo.pow (lo.b / (1 / 4))
    (1 / 4 * lo.B) lo.Cm cK lo.Cent (Real.exp lo.Cent) k Hq An Cq Ak (1 / 10 ^ 12) τ α
    ⟨by norm_num, le_rfl, hc1, hH₂1⟩ hκ ⟨hρ0, by linarith only [hρ1]⟩ (by linarith only [hpow])
    ⟨by positivity, by linarith only [hbB]⟩ hk (hHn.trans_le hHq1) hAn hα.1 hτ.1
    (hα.2.trans (div_le_div_of_nonneg_left hτ.1.le (by norm_num) (by norm_num))) hτ4
  filter_upwards [HS] with Hs HS
  filter_upwards [HS, eventually_ge_atTop (62 * max (max C1 (max C1₀ 0)) (max CO Cb)),
    eventually_gt_atTop (1 : ℝ)] with C₁ HS hC₁ hC₁1
  filter_upwards [HS] with D₁ HS
  filter_upwards [HS, eventually_ge_atTop Rs0, eventually_ge_atTop (2 : ℝ)] with Rs HS hRs hRs2
  have HC := HC (max C1₀ 0) Rs (le_max_left _ _) hRs2
  filter_upwards [HS] with c₂ HS
  filter_upwards [HS, Ioc_mem_nhdsGT (lt_min (by positivity : 0 < cs / 200) hτ.1)] with c₃ HS hc₃
  have hc₃cs : c₃ ≤ cs / 200 := hc₃.2.trans (min_le_left _ _)
  have hc₃τ : c₃ ≤ τ := hc₃.2.trans (min_le_right _ _)
  filter_upwards [HS, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop Hn,
    eventually_ge_atTop An] with H₃ HS hH₃1 hH₃H hH₃A
  intro e he
  obtain ⟨e₀, cp', δj', he₀, hcp', hδj', AF1, HC⟩ := HC (e / 2) (half_pos he)
  filter_upwards [HS e he, Ioc_mem_nhdsGT (lt_min (lt_min hcp hcp')
    (lt_min he₀ (by norm_num : (0 : ℝ) < 1 / 8)))] with cv HS hcv
  filter_upwards [HS, eventually_ge_atTop AF0, eventually_ge_atTop AF1] with AF HS hAF hAF1
  obtain ⟨N0', HF⟩ := HF AF hAF
  obtain ⟨N0q, HC⟩ := HC AF hAF1
  filter_upwards [HS, eventually_ge_atTop N0', eventually_ge_atTop N0q] with N0 HS hN0 hN0q
  obtain ⟨B, hB1, hBq, hBH, hBC, hBF⟩ : ∃ B, 1 ≤ B ∧ lo.Cq + 1 ≤ B ∧ H₃ ≤ B ∧ 30 * Ca ≤ B ∧
      lo.CF ≤ B := ⟨lo.Cq + 1 + H₃ + 30 * Ca + lo.CF, by linarith, by linarith, by linarith,
        by linarith, by linarith⟩
  obtain ⟨δ, hδ0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and ((rounds_small 200 one_pos).and
    ((rounds_small (30 * C₁ + 4 * lo.D₂ + 40) hη).and ((rounds_small (2 * Ca) one_pos).and
    ((rounds_small 1 hamax).and ((rounds_small 1 ha1).and
    ((rounds_small Rs one_pos).and ((rounds_small 1 hc₃.1).and ((rounds_small 2 ha0).and
    ((rounds_small 2 ha0O).and ((rounds_small 1 hδj).and ((rounds_small 2 hδj').and
    (rounds_small m₀ one_pos))))))))))))).exists
  replace hδ0 : 0 < δ := hδ0
  filter_upwards [HS, roundHost_rows ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩
    (B := B) (D₂ := lo.D₂) hC₁1 (by linarith only [hRs2] : 1 < Rs) hτ.1 hc₃.1 hD₂ hB1 hδ0,
    HR cs c₃ B C₁ Rs hcs hc₃.1 hc₃cs hB1 hC₁1 (by linarith only [hRs2]),
    eventually_ge_atTop (1 : ℝ)] with M HS hrows HR hM1
  intro h hok s hs hs5
  obtain ⟨hstart, hrank⟩ := HS h hok
  set pr : CenPar := ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ with hpr
  have hrange : TrnRange B M (h.K M) (pVol h.L) := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hok.range.1
    have hK : 0 ≤ (lo.Cq + 1) * h.K M :=
      (div_nonneg (by linarith only [hM1]) (by linarith only [q1])).trans q2
    have hK0 : 0 ≤ h.K M := (mul_nonneg_iff_of_pos_left (by linarith only [hCq])).1 hK
    exact ⟨q1, q2.trans (mul_le_mul_of_nonneg_right hBq hK0),
      q3.trans (mul_le_mul_of_nonneg_right hBq (by linarith only [hM1])), q4,
      q5.trans (mul_le_mul_of_nonneg_right hBq (by linarith only [hM1]))⟩
  have hrow := hrows _ _ hrange
  have hK1 := hrow.oneK
  have hK0 : 0 < h.K M := by linarith only [hK1]
  have hδs : δ ≤ 1 / 200 := by linarith only [d1]
  obtain ⟨t1, t2, hKL, tgap, trat, tmin, tle, tord⟩ := rounds_times hok hrow hBq hB1
    (by linarith only [hCq] : 0 ≤ lo.Cq) (by linarith only [hRs2] : 1 < Rs) d6
  have hγ : (h.R.leg 0).γ = 1 / h.K M := hok.scale.2
  have hγK : 1 / (h.R.leg 0).γ = h.K M := by rw [hγ, one_div_one_div]
  have hγ0 : 0 < (h.R.leg 0).γ := by rw [hγ]; exact one_div_pos.2 hK0
  have hdiv : ∀ x y : ℝ, x ≤ y * h.K M → x * (h.R.leg 0).γ ≤ y := fun x y hx => by
    rw [hγ, mul_one_div]
    exact (div_le_iff₀ hK0).2 hx
  have hp1 : 1 ≤ pVol h.L := hrange.2.2.2.1
  have hL2 : (2 : ℝ) ≤ h.L := by
    have h1 : h.L ≠ 0 := NeZero.ne h.L
    have h2 : h.L ≠ 1 := fun h2 => by
      have h3 := hrow.log
      have h4 := tle 0 (Nat.zero_le _)
      have h5 : pVol h.L = 1 := by unfold pVol; rw [h2]; norm_num
      linarith only [h4, h3, hB1, t2, h5]
    exact_mod_cast (by omega : 2 ≤ h.L)
  obtain ⟨Ng, hN⟩ := hok.hyps
  have egp : (lo.warm kt c H₂).gp = ⟨1 / 8, c, H₂, kt, c⟩ := by
    change (⟨lo.gp.q, c, H₂, kt, c⟩ : GuardPar) = _
    rw [hq]
  have hN' : ∀ N, N ≤ N0 → ∀ i, RunHyps (h.R.leg i) ⟨1 / 8, c, H₂, kt, c⟩ lo.aH Ng N AF lo.pow :=
    fun N hN1 i => by
      have h1 := ordLegs_runHyps_mono (hN i) hN1
      rwa [egp] at h1
  have hhop : ∀ i ω, HopRange ((h.R.leg i).H0 ω) (h.K M ^ cK) := fun i ω =>
    uniform_hopRange_mono (hok.hop i ω) (Real.rpow_le_rpow_of_exponent_le hK1
      (by rw [hcK]; exact le_add_of_nonneg_right (by norm_num)))
  have hord := fun i hi => roundHost_ordComp hok hrow hB1 hC₁1 (fun ω hω j h1 h2 P hT =>
    ⟨((hrank ω hω j h1 (by omega) P hT).1 h2).1, ((hrank ω hω j h1 (by omega) P hT).1 h2).2.1⟩) η
    (p := i) hi
  have hcK' : 2 * (lo.warm kt c H₂).D₂ + 4 = cK := hcK.symm
  rw [hcK'] at hord
  obtain ⟨hrkS, hrk⟩ := roundHost_rk_le hrow hBH hB1
  set F := roundHost_fam h pr M η with hF
  set rk := roundHost_rk pr M (h.K M) with hrkd
  have hT0 : ∀ i, 0 ≤ tN h.R i := fun i => chain_time_nonneg _ _
  have hC1T : ∀ C, 0 ≤ C → C ≤ max (max C1 (max C1₀ 0)) (max CO Cb) → ∀ i, 1 ≤ i →
      i ≤ lvJ pr M + 500 → C * (1 + tN h.R 0) ≤ tN h.R i := fun C h0 h1 i h2 h3 =>
    (tgap C h0 (by linarith only [h1, hC₁])).trans (tmin i h2 h3)
  have hent := fun ω hω => hok.entrance ω hω
  -- the root at a good return
  have hbase : ∀ ω ∈ h.warm, ∀ i, i + 1 ≤ lvJ pr M + s →
      RoundCore_Good h.R F h.cg (tN h.R) α cs Hn An k S h.ms lo.ρ₀ lo.κm (i + 1) ω →
      let d := h.R.datAt ω i (h.R.ret (i + 1))
      let H := respHam' ((h.R.leg i).H0 ω) ((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2
      RealSym H ∧ IsPositiveRoot H 0 d.β d.ν ∧ d.G = (fieldPencil H 0 d.β d.ν)⁻¹ ∧
      d.m = h.K M ∧ d.β = Real.exp (-tN h.R (i + 1)) / d.m ∧
      (h.cg (i + 1)).Comparable lo.κm lo.κp (ellOf d) ∧
      lo.κp * ellOf d ≤ Real.exp (tN h.R (i + 1)) ∧
      (∀ I, clo ≤ (h.cg (i + 1)).cellMass d.mass I ∧ (h.cg (i + 1)).cellMass d.mass I ≤ chi) ∧
      HopRange H (d.m ^ cK) := by
    intro ω hω i hi hG d H
    obtain ⟨⟨-, -, ⟨m1, m2, -⟩, -⟩, -⟩ := hent ω hω
    have h1 := HB h.L h.n h.Ωs h.R i ω (tN h.R (i + 1)) (tN h.R 0) (h.cg (i + 1)) (F.nc i)
      (fun c => F.cmp i c ω) h.ms lo.ρ₀ hok.coh ((hN i).2.2.2.1 ω).1 hγ0
      (by rw [hγ]; exact (div_le_one hK0).2 hK1) hL2 rfl (by rw [hγK]; linarith only [t1, t2])
      (hC1T Cb (by linarith only [hCb]) ((le_max_right _ _).trans (le_max_right _ _)) _
        (Nat.succ_pos i) (by omega)) (tle _ (by omega)) (by rw [hγK]; exact hhop i ω)
      (by rw [hγK]; exact (hok.cells _).1) m2 (m1.trans (by rw [hCm]; exact le_max_left _ _))
      d H rfl rfl hG.1 (by rw [hρ₁]; exact hG.2.1) hG.2.2.1
    rw [hok.scale.1, hγK, max_eq_left (by linarith only [hcK, hD₂] : 1 ≤ cK)] at h1
    exact h1
  -- the jump at a good return
  have hjump : ∀ ω ∈ h.warm, ∀ i, i + 1 < lvJ pr M + s → ω ∈ F.Q (i + 1) →
      RoundCore_Good h.R F h.cg (tN h.R) α cs Hn An k S h.ms lo.ρ₀ lo.κm (i + 1) ω →
      RoundCore_Jump h.R h.cg (tN h.R) (rounds_gc pr M (tN h.R)) rk k Ct ρ₁ τ Dq Ak ω i := by
    intro ω hω i hi hQ hG
    have hb := hbase ω hω i hi.le hG
    obtain ⟨⟨-, -, ⟨m1, m2, -⟩, -⟩, -⟩ := hent ω hω
    have hrk0 : 0 ≤ 2 * (rk i : ℝ) * (h.R.leg 0).γ := by positivity
    have hDj : ∀ (Cj : ℕ → ℝ), (∀ j, 0 < Cj j ∧ Cj j ≤ Cjt j) →
        (∀ j, 0 ≤ Cj j * (1 + S j) ^ (2 * j + 6)) ∧
        ∀ j ≤ k, Cj j * (1 + S j) ^ (2 * j + 6) ≤ Dq j := fun Cj hCj => by
      have h1 : ∀ j, 0 ≤ (1 + S j) ^ (2 * j + 6) := fun j =>
        pow_nonneg (by linarith only [hS0 j]) _
      rw [hDq]
      exact ⟨fun j => mul_nonneg (hCj j).1.le (h1 j), fun j _ =>
        mul_le_mul_of_nonneg_right (hCj j).2 (h1 j)⟩
    rcases Nat.lt_or_ge i (lvJ pr M) with hiH | hiH
    · obtain ⟨a1', a2'⟩ := rounds_acc hok η hω hiH
      obtain ⟨y1, y2, y3, y4⟩ := HO h.L h.n h.Ωs h.R i ω (tN h.R (i + 1)) (tN h.R 0) (h.cg (i + 1))
        (F.nc i) (rk i) (fun c => F.cmp i c ω) (fun c => F.sup i c ω) (fun c => h.R.acc i c ω) h.ms
        lo.ρ₀ hok.coh ((hN i).2.2.2.1 ω).1 hγ0 (by rw [hγ]; exact (div_le_one hK0).2 hK1)
        (by
          rw [hγK]
          have h1 := mul_le_mul_of_nonneg_right d12 hK0.le
          rcases le_total m₀ 0 with h2 | h2
          · exact h2.trans hK0.le
          · have h3 := mul_le_mul_of_nonneg_left hrow.oneδ h2
            linarith only [h1, h3]) hL2 rfl (by rw [hγK]; linarith only [t1, t2])
        (hC1T CO (by linarith only [hCO]) ((le_max_left _ _).trans (le_max_right _ _)) _
          (Nat.succ_pos i) (by omega)) (tle _ (by omega))
        (by
          rw [hγK]
          have h1 := hcv.2.trans ((min_le_right _ _).trans (min_le_right _ _))
          exact hok.vol.1.trans (mul_le_of_le_one_left hK0.le (by linarith only [h1])))
        (hdiv _ _ (by nlinarith only [hrk i, d9, hK0])) (by rw [hγK]; exact hhop i ω)
        (fun c hc => by rw [hγK]; exact (hord i hiH).1 c ω hc)
        (fun c c' hc hc' => (hord i hiH).2 c c' ω hc hc') a1' a2'
        (by rw [hγK]; exact (hok.cells _).1) (hok.cells _).2.1 (hok.cells _).2.2 m2
        (m1.trans (by rw [hCm]; exact le_max_left _ _)) hG.1 (by rw [hρ₁]; exact hG.2.1) hG.2.2.1
      refine ⟨y1, y2, ?_, ?_⟩
      · unfold rounds_gc
        rw [ite_eq_right (Nat.succ_ne_zero i), ite_eq_left (Nat.succ_le_of_lt hiH)]
        exact y3
      · obtain ⟨p1, p2⟩ := hDj CjO fun j => ⟨hCjO j, by rw [hCjt]; exact le_max_left _ _⟩
        exact roundTrans_mono (fun a => rounds_mass _ _ (hN (i + 1)).2.2.2.2.1.1 _ a (y2 a))
          (mul_nonneg hCtO.le hrk0) (mul_le_mul_of_nonneg_right hCtO' hrk0) le_rfl le_rfl
          (hT0 _) p1 p2 hAkO' y4
    · have hQ' : ω ∈ roundHost_ev h pr M (i + 1) := by
        have e1 : F.Q (i + 1) = roundHost_ev h pr M (i + 1) := ite_eq_left ⟨by omega, by omega⟩
        rwa [e1] at hQ
      obtain ⟨r, hr, r1, r5⟩ : ∃ r, i + 1 - lvJ pr M = r ∧ 1 ≤ r ∧ r ≤ 500 :=
        ⟨_, rfl, by omega, by omega⟩
      have htr := roundHost_transfer hok hrow hD₂ hC₁1 hBq hB1 hH₃1 hBH hδ0 hδs d2 ⟨hcs, hcs1⟩
        hc₃.1 hS0 hiH (by omega) hω hQ' rfl (by rw [hcK']; exact hb) hG
      rw [hcK', hr] at htr
      obtain ⟨hTr, Δc, Sc, htr⟩ := htr
      obtain ⟨-, r2, r3, -, -, -, -, -, -, -⟩ := hrow.rnd r r1 r5
      obtain ⟨n1, -, n3⟩ := roundHost_parts hrow (by linarith only [hδs]) hBH r1 r5
        (Nat.floor_le (mul_nonneg (by linarith only [hH₃1]) (roundHost_mPrev_nonneg hM1 r)))
      have hdm : (h.R.datAt ω i (h.R.ret (i + 1))).m = h.K M := hb.2.2.2.1
      obtain ⟨y1, y2, y3, y4⟩ := HR r r1 r5 h.L h.n h.Ωs h.R i ω (h.cg (i + 1)) Δc Sc
        ⌊H₃ * mPrev M r⌋₊ _ hok.coh rfl hok.scale.1 (by rw [hdm]; exact hrange)
        (by
          rw [hdm]
          have h1 := hcv.2.trans ((min_le_right _ _).trans (min_le_right _ _))
          exact hok.vol.1.trans (mul_le_of_le_one_left hK0.le (by linarith only [h1])))
        (by rw [← hTr]; exact tle _ (by omega)) n1
        (n3.trans (hrange.2.2.1.trans (by
          have h1 := hrow.log.trans (Real.log_le_self (by linarith only [hM1]))
          rw [sq]
          exact mul_le_mul_of_nonneg_right h1 (by linarith only [hM1])))) htr (hok.cells _).2.1
        (hok.cells _).2.2
      refine ⟨y1, y2, ?_, ?_⟩
      · unfold rounds_gc
        rw [ite_eq_right (Nat.succ_ne_zero i), ite_eq_right (by omega), hr]
        exact y3
      · obtain ⟨p1, p2⟩ := hDj CjR fun j => ⟨hCjR j, by rw [hCjt]; exact le_max_right _ _⟩
        rw [← hTr, hdm] at y4
        have erk : rk i = ⌊H₃ * mPrev M r⌋₊ * ⌊roundA M r * h.K M⌋₊ + 1 := by
          rw [hrkd, ← hr]
          exact (ite_eq_right (not_lt.2 hiH)).trans (ite_eq_left (by omega))
        have hρ : 0 ≤ (2 * (⌊H₃ * mPrev M r⌋₊ : ℝ) * ⌊roundA M r * h.K M⌋₊ + 1) / h.K M := by
          positivity
        refine roundTrans_mono (fun a => rounds_mass _ _ (hN (i + 1)).2.2.2.2.1.1 _ a (y2 a))
          (mul_nonneg hCtR.le hρ) (mul_le_mul hCtR' ?_ hρ (hCtR.le.trans hCtR')) le_rfl
          ((mul_le_of_le_one_right hc₃.1.le (by linarith only [r3, hδs])).trans hc₃τ)
          (hT0 _) p1 p2 hAkR' y4
        rw [hγ, mul_one_div, erk]
        push_cast
        exact div_le_div_of_nonneg_right (by linarith only) hK0.le
  have hRJ : h.R.J = lvJ pr M + 500 := hok.comp.1
  have hrk' : ∀ X : ℝ, 2 * δ ≤ X → ∀ i, ((rk i : ℝ) + 1) * (h.R.leg 0).γ ≤ X := fun X hX i =>
    hdiv _ _ ((hrk i).trans (by nlinarith only [hX, hK0]))
  have hcvb := hcv.2.trans (min_le_right _ _)
  -- the first contact
  obtain ⟨bad₁, hbad₁, hF1⟩ := HF h.L h.n h.Ωs h.P { h.R with J := lvJ pr M + s } F Ng (tN h.R 0)
    (tN h.R) (rounds_gc pr M (tN h.R)) rk h.cg h.G0 h.ms h.warm hok.coh
    (lt_of_le_of_lt (hok.coh.1.monotone (by omega : lvJ pr M + s ≤ lvJ pr M + 500)) hok.nodes.2)
    (hN' N0' hN0) (fun p _ c => roundHost_cmp_meas hok η p c)
    (fun i ω => by rw [hγK]; exact hhop i ω) (fun i => rfl) rfl
    (hC1T C1 (by linarith only [hC1]) ((le_max_left _ _).trans (le_max_left _ _)) 1 le_rfl
      (by omega)) (fun i h1 h2 => (mul_le_mul_of_nonneg_right hRs (hT0 i)).trans
      (trat i h1 (h2.trans_le (Nat.add_le_add_left hs5 _))))
    (by rw [hγK]; linarith only [t1, t2]) (ite_eq_left rfl)
    (fun p h1 h2 => by
      rw [hγK]
      have h2' : p < lvJ pr M + s := h2
      unfold rounds_gc
      rw [ite_eq_right (by omega)]
      split_ifs with h3
      · have h4 := tord p h1 h3
        have h5 : 0 ≤ 7 * τ * tN h.R p := mul_nonneg (by linarith only [hτ.1]) (hT0 p)
        exact ⟨by linarith only [h4, h5, t1, hT0 p, Real.log_pos one_lt_two], le_rfl⟩
      · obtain ⟨r, rfl⟩ : ∃ r, p = lvJ pr M + r := ⟨p - lvJ pr M, by omega⟩
        obtain ⟨r1, r2, r3, -, -, r6, -⟩ := hrow.rnd r (by omega) (by omega)
        rw [Nat.add_sub_cancel_left, hok.nodes.1 _ h1 (by omega), roundHost_lvT]
        have h4 := mul_le_mul_of_nonneg_right (by linarith only [d7] : δ ≤ c₃) (mul_pos r2 r1).le
        have h5 : c₃ * roundA M r ≤ 1 / 200 := (mul_le_of_le_one_left r2.le
          (by linarith only [hc₃τ, hτ4])).trans (r3.trans hδs)
        have h6 := mul_le_mul_of_nonneg_right h5 r1.le
        have h7 : 0 ≤ 7 * τ * roundTime C₁ Rs M r := mul_nonneg (by linarith only [hτ.1]) r1.le
        have h8 := (mul_pos (mul_pos hc₃.1 r2) r1).le
        exact ⟨by linarith only [t1, r6, h4, h8],
          by linarith only [h6, h7, r1, Real.log_pos one_lt_two]⟩)
    (tle _ (by omega : lvJ pr M + s ≤ lvJ pr M + 500)) (by rw [hγK]; exact hKL)
    (hdiv _ _ (hok.vol.1.trans (mul_le_mul_of_nonneg_right (hcv.2.trans ((min_le_left _ _).trans
      (min_le_left _ _))) hK0.le)))
    (hdiv _ _ ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono
      (by omega : lvJ pr M + s ≤ lvJ pr M + 500)) fun _ _ _ => Nat.cast_nonneg _).trans
        (hrkS.trans (mul_le_mul_of_nonneg_right (by linarith only [d10]) hK0.le))))
    (hrk' a0 d8)
    (fun p _ c ω hc => by
      rcases Nat.lt_or_ge p (lvJ pr M) with h1 | h1
      · rw [hγK]; exact (hord p h1).1 c ω hc
      · have e1 : F.nc p = 0 := ite_eq_right (not_lt.2 h1)
        rw [e1] at hc
        exact absurd hc (Nat.not_lt_zero c))
    (fun p _ c c' ω hc hc' => by
      rcases Nat.lt_or_ge p (lvJ pr M) with h1 | h1
      · exact (hord p h1).2 c c' ω hc hc'
      · have e1 : F.nc p = 0 := ite_eq_right (not_lt.2 h1)
        rw [e1] at hc
        exact absurd hc (Nat.not_lt_zero c))
    (fun i => by rw [hγK]; exact (hok.cells i).1)
    (fun i => roundHost_Q_meas hok (by
      change 0 < lo.gp.q ∧ lo.gp.q < 1
      rw [hq]; norm_num) η i)
    (fun p _ f _ c => roundHost_S_meas hok η p f c)
    (fun p _ => by
      have h1 : (F.num p : ℝ) ≤ (roundHost_sets h).card := by
        refine Nat.cast_le.2 ?_
        change (if p < lvJ pr M then 0 else (roundHost_sets h).card) ≤ _
        split_ifs
        exacts [Nat.zero_le _, le_rfl]
      have h2 := hrow.log
      refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (sq_nonneg _) _)).trans
        (rounds_count (lo := lo.warm kt c H₂) hok (hlo.warm kt hc1 hH₂1) ?_)
      have h3 := tle 0 (Nat.zero_le _)
      change lo.CF ≤ _
      linarith only [h2, h3, hBF, t2, hB1])
    (fun p h1 f hf => by
      have h1' : p < lvJ pr M + s := h1
      have h2 : lvJ pr M ≤ p := by
        by_contra h3
        have e1 : F.num p = 0 := ite_eq_left (not_le.1 h3)
        rw [e1] at hf
        exact absurd hf (Nat.not_lt_zero f)
      rw [show ({ h.R with J := lvJ pr M + s } : LegRun h.L h.n h.Ωs).leg 0 = h.R.leg 0 from rfl,
        hγ]
      exact rounds_rows hok hrow hτ4 hc₃.1 (by linarith only [hc₃τ, hτ4]) hCa hBC hδ0 d3
        (by linarith only [d4]) (by linarith only [d5]) hH₃1 hBH hKL h2 (by omega))
    (fun p h1 f hf ω hω => by
      have h1' : p < lvJ pr M + s := h1
      have h2 : lvJ pr M ≤ p := by
        by_contra h3
        have e1 : F.num p = 0 := ite_eq_left (not_le.1 h3)
        rw [e1] at hf
        exact absurd hf (Nat.not_lt_zero f)
      rw [show ({ h.R with J := lvJ pr M + s } : LegRun h.L h.n h.Ωs).leg 0 = h.R.leg 0 from rfl,
        hγ, hok.nodes.1 (p + 1) (Nat.succ_pos p) (by omega),
        show p + 1 = lvJ pr M + (p + 1 - lvJ pr M) by omega, roundHost_lvT]
      exact roundHost_fam_ok hok hrow hD₂ hC₁1 hBq hB1 hH₃1 hBH hδ0 (by linarith only [hδs]) d2 h2
        (by omega) f hω)
    hok.warmData.2.2
    (fun ω hω => by
      obtain ⟨⟨b1, b2, ⟨b3, b4, b5⟩, b6⟩, b7, b8, -⟩ := hent ω hω
      have h1 := hcvb.trans (min_le_right _ _)
      exact ⟨⟨b1, b2, ⟨b3, b4, i9_empErr_mono b5 (by linarith only [h1])⟩, b6⟩, b7,
        fun x => (b8 x).trans h1⟩)
    (fun ω hω => hstart ω hω)
    (fun ω hω i hi hQ hG => by
      rw [← hρ₁, ← hDq]
      exact hjump ω hω i hi hQ hG)
  -- the comparison of the prefix
  have hκ0' : ∀ i, 0 ≤ 2 * (rk (i - 1) : ℝ) := fun i => by positivity
  have hF2 := HC h.L h.n h.Ωs h.P h.R Ng h.cg h.G0 h.ms h.warm (fun i => 2 * (rk (i - 1) : ℝ))
    hok.coh (hN' N0q hN0q) (fun i ω => by rw [hγK]; exact hhop i ω)
    (by rw [hγK]; linarith only [t1, t2])
    (hC1T _ (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _)) 1 le_rfl (by omega))
    (fun i h1 h2 => trat i h1 (by rw [← hRJ]; exact h2)) (tle _ hRJ.le) (by rw [hγK]; exact hKL)
    (hdiv _ _ (hok.vol.1.trans (mul_le_mul_of_nonneg_right (hcv.2.trans ((min_le_left _ _).trans
      (min_le_right _ _))) hK0.le))) hκ0'
    (hdiv _ _ (by
      rw [hRJ, ← Finset.mul_sum]
      have h1 : ∑ i ∈ Finset.Icc 1 (lvJ pr M + 500), (rk (i - 1) : ℝ) =
          ∑ i ∈ Finset.range (lvJ pr M + 500), (rk i : ℝ) := by
        rw [Finset.range_eq_Ico]
        exact (Finset.sum_Ico_add' (fun j => (rk (j - 1) : ℝ)) 0 (lvJ pr M + 500) 1).symm
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_right d11 hK0.le
      linarith only [hrkS, h2]))
    (fun i => by rw [hγK]; exact (hok.cells i).1) hok.warmData.2.2
    (fun ω hω => by
      obtain ⟨⟨b1, b2, ⟨b3, b4, b5⟩, b6, b7, b8⟩, -, b9, -⟩ := hent ω hω
      have h1 := hcvb.trans (min_le_left _ _)
      exact ⟨⟨continuationTheoremSteps_opNorm_mono b1 (by
          change 0 ≤ 1 / 4 * lo.qg
          linarith only [hqg0]) (by
          change 1 / 4 * lo.qg ≤ 1 / 32
          linarith only [hqg1]), b2, ⟨b3, b4, i9_empErr_mono b5
            (by linarith only [h1, hcv.1])⟩, b6, b7, fun j hj => (b8 j hj).trans (by
              change 1 / 4 * lo.Cent ≤ Hq
              linarith only [hHq2, hCe])⟩, fun x => (b9 x).trans h1⟩)
  have hprob := rounds_prob h h.warm
  unfold CondFail at hbad₁ hF2
  refine ⟨(h.warm ∩ bad₁) ∪ (h.warm ∩ {ω | ∃ i ∈ Finset.Icc 1 h.R.J, _}),
    (measure_union_le _ _).trans ((add_le_add (hbad₁.trans (mul_le_of_le_one_right zero_le hprob))
      (hF2.trans (mul_le_of_le_one_right zero_le hprob))).trans ?_), fun ω hB hP hbad => ?_⟩
  · have hV : (4 : ℝ) ≤ (h.L : ℝ) ^ 2 := by nlinarith only [hL2]
    have hx : ∀ x : ℝ, 0 ≤ ((h.L : ℝ) ^ 2) ^ x := fun x => Real.rpow_nonneg (sq_nonneg _) _
    rw [← ENNReal.ofReal_add (hx _) (hx _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ∀ x : ℝ, x ≤ -76 → ((h.L : ℝ) ^ 2) ^ x ≤ ((h.L : ℝ) ^ 2) ^ (-76 : ℝ) := fun x hx =>
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hV]) hx
    have h2 := h1 (-80) (by norm_num)
    have h3 := h1 (-(lo.pow - 5)) (by linarith only [hpow])
    have h4 : ((h.L : ℝ) ^ 2) ^ (-75 : ℝ) =
        ((h.L : ℝ) ^ 2) ^ (-76 : ℝ) * (h.L : ℝ) ^ 2 := by
      rw [← Real.rpow_add_one (by positivity)]
      norm_num
    rw [h4]
    nlinarith only [h2, h3, hV, hx (-76)]
  have hω : ω ∈ h.warm := hB.1
  have hQ : ∀ i, 1 ≤ i → i < lvJ pr M + s → ω ∈ F.Q i := fun i h1 h2 => by
    change ω ∈ if lvJ pr M < i ∧ i < lvJ pr M + 500 then roundHost_ev h pr M i else Set.univ
    split_ifs with h3
    · exact rounds_ev hp1 hM1 (by linarith only [hH₃1] : 0 ≤ H₃) hs5 hB hP h3.1 h2
    · exact Set.mem_univ ω
  obtain ⟨G1, G2⟩ := hF1 ω hω (fun h1 => hbad (Or.inl ⟨hω, h1⟩)) hQ
  have hJ1 : lvJ pr M + s - 1 + 1 = lvJ pr M + s := by omega
  obtain ⟨g1, g2, g3⟩ := G2 (lvJ pr M + s) (by omega) le_rfl
  have hmass : ∀ i a, 0 ≤ (h.R.datAt ω (i - 1) (h.R.ret i)).mass a := fun i a =>
    ordLegs_mass_nonneg _ _ (hN (i - 1)).2.2.2.2.1.1 _ a
  have hTs : tN h.R (lvJ pr M + s) = roundTime C₁ Rs M s := by
    rw [hok.nodes.1 _ (by omega) (by omega), roundHost_lvT]
  refine ⟨fun p hp j hj => G1 p hp j hj, ?_, fun hre => ?_⟩
  · have h1 := rounds_good (S' := fun _ => H₃) g1.1 (hmass _) hH₃H hH₃A
    rw [hTs] at h1
    change UnifGood _ _ 0 _ α _ lo.gp.q _ _ _ _ _ _ _ _
    rw [hq]
    exact h1
  · have h1 : EmpErr (h.dR ω (lvJ pr M + s)) h.ms lo.ρ₀ (e / 2) := by
      by_contra hcon
      refine hbad (Or.inr ⟨hω, lvJ pr M + s, Finset.mem_Icc.2 ⟨by omega, by rw [hRJ]; omega⟩, hre,
        fun i' h1 h2 => rounds_good (G2 i' h1 h2).1.1 (hmass _) hHq1 le_rfl, fun i' h1 h2 => ?_,
        fun h3 => hcon h3.1⟩)
      obtain ⟨i, rfl⟩ : ∃ i, i' = i + 1 := ⟨i' - 1, by omega⟩
      obtain ⟨-, y2, -, y4⟩ := hjump ω hω i h2 (hQ _ h1 h2) (G2 _ h1 h2.le).1
      have hrk0 : 0 ≤ 2 * (rk i : ℝ) * (h.R.leg 0).γ := by positivity
      have hCt0 := hCtO.le.trans hCtO'
      exact roundTrans_mono (fun a => rounds_mass _ _ (hN (i + 1)).2.2.2.2.1.1 _ a (y2 a))
        (mul_nonneg hCt0 hrk0) (mul_le_mul_of_nonneg_right hCq1 hrk0) hρ₁ρ le_rfl (hT0 _) hDq0 hCq2
        le_rfl y4
    have hb := hbase ω hω (lvJ pr M + s - 1) hJ1.le (by rw [hJ1]; exact g1)
    rw [hJ1] at hb
    obtain ⟨-, b2, -, -, -, b6, -⟩ := hb
    obtain ⟨⟨-, -, ⟨m1, m2, -⟩, -⟩, -⟩ := hent ω hω
    refine ⟨continuationTheoremSteps_opNorm_mono g2 (by norm_num) (by
        change 3 / 32 ≤ 1 / 2 * (1 / 4 : ℝ)
        norm_num), fun a => ⟨b2.2.2 a, ?_⟩, ⟨m1, m2, i9_empErr_mono h1 (by linarith only)⟩, b6,
      fun f => ?_, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    · have h2 := g1.1.2.1.2.1 a a a
      change _ ≤ Real.exp c * Real.exp (c * roundTime C₁ Rs M s)
      rw [← hTs, ← Real.exp_add]
      refine (le_add_of_nonneg_right (norm_nonneg _)).trans (h2.trans (Real.exp_le_exp.2 ?_))
      have h3 : α ≤ c := by
        have := hα.2
        linarith only [this, hτ4, hc1]
      have h4 := mul_le_mul_of_nonneg_right h3 (hT0 (lvJ pr M + s))
      linarith only [h4, hc1]
    · obtain ⟨f1, f2⟩ := g3 f
      have h2 := i9_form_nonneg (h.cg (lvJ pr M + s)) (hmass (lvJ pr M + s)) f
      have h3 : 1 / c / (1 / 2) ≤ bo := by
        have h4 : 2 / bo ≤ c := hcb
        rw [div_le_iff₀ hbo] at h4
        rw [div_div_eq_mul_div, div_one, div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hc1])]
        linarith only [h4]
      exact ⟨(mul_le_mul_of_nonneg_right h3 h2).trans f1, f2.trans
        (mul_le_mul_of_nonneg_right (by linarith only [hcB] : Bo ≤ 1 / 2 * c) h2)⟩

/-- *First contact on the rounds.* On the base event, with the earlier rounds good, every node up
to `t_s` lies in the margin guard. -/
theorem trn_roundContact (lo : TrnLow) (hlo : lo.OK) (hE : TransferRootStmt) (hC : CompareStmt')
    (hR : ∀ q aH D KV K0 K60 K120 : ℝ, 0 < q ∧ q ≤ 1 / 8 → 0 < D →
      RespSourcesStmt' q aH D KV K0 K60 K120) : ForTrn' lo fun lo pr e M h =>
    ∀ s, 1 ≤ s → s ≤ 500 →
      h.μ {ω | ω ∈ h.Base lo pr M ∧ h.Prev lo pr e M s ω ∧ ¬ ∀ p < lvJ pr M + s, h.LegIn p ω} ≤
        ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-75 : ℝ)) := by
  refine (rounds_run lo hlo hE hC hR).mono fun lo pr e M h H s hs hs5 => ?_
  obtain ⟨bad, hbad, H⟩ := H s hs hs5
  refine (measure_mono ?_).trans hbad
  rintro ω ⟨hB, hP, hω⟩
  by_contra hb
  exact hω (H ω hB hP hb).1

/-- C3 and after `s − 1` passed rounds the return at `t_s` is reached, with the stopped
estimates and the comparisons at slack one half. The prefix is compared once, with the charges
`κ_i`. -/
theorem trn_arrive' (lo : TrnLow) (hlo : lo.OK)
    (hE : TransferRootStmt) (hC : CompareStmt')
    (hR : ∀ q aH D KV K0 K60 K120 : ℝ, 0 < q ∧ q ≤ 1 / 8 → 0 < D →
      RespSourcesStmt' q aH D KV K0 K60 K120) : ForTrn' lo fun lo pr e M h =>
    ∀ s, 1 ≤ s → s ≤ 500 →
      h.μ {ω | ω ∈ h.Base lo pr M ∧ h.Prev lo pr e M s ω ∧ ¬ h.Arr lo pr e M s ω} ≤ h.small := by
  have H' : InLow fun kt _ c _ pr _ _ => 0 ≤ kt ∧ 1 ≤ c ∧ 1 ≤ pr.H₂ := by
    unfold InLow
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with kt hkt
    refine Eventually.of_forall fun sl => ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
    exact Eventually.of_forall fun cx => (trn_order lo hlo).mono fun _ _ _ hp =>
      ⟨hkt, hc, hp.1.2.2.2.2.2.2.1⟩
  refine (InLow.and (rounds_run lo hlo hE hC hR) H').mono ?_
  rintro kt sl c cx pr e M ⟨H, hkt, hc, hH₂⟩ h hok s hs hs5
  obtain ⟨bad, hbad, H⟩ := H h hok s hs hs5
  obtain ⟨Ng, hH⟩ := hok.hyps
  have hq : (0 : ℝ) ≤ lo.gp.q := by rw [hlo.1.1]; norm_num
  have hreach : ∀ ω, (∀ p < lvJ pr M + s, h.LegIn p ω) → h.Reach ω (lvJ pr M + s) := fun ω h1 =>
    reach_of_legIn hok.coh hH hq (zero_le_one.trans hc) hH₂ hkt
      (zero_le_one.trans hc) ω (by rw [hok.comp.1]; omega)
      ((hok.coh.1.monotone (by omega : lvJ pr M + s ≤ lvJ pr M + 500)).trans hok.nodes.2.le) h1
  refine (measure_mono (t := bad) ?_).trans (hbad.trans (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le ?_ (by norm_num))))
  · rintro ω ⟨hB, hP, hω⟩
    by_contra hb
    obtain ⟨h1, h2, h3⟩ := H ω hB hP hb
    exact hω ⟨hreach ω h1, h2, h3 (hreach ω h1)⟩
  · have : (1 : ℝ) ≤ h.L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne h.L)
    exact one_le_pow₀ this

end Anderson2D.Trans

end

end
