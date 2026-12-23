module

public import Anderson2D.Return.JointRun
public import Anderson2D.Return.Witness
public import Anderson2D.Trans.Host
public import Anderson2D.Trans.PathOfFail
public import Anderson2D.Trans.Rows
public import Anderson2D.Trans.Run

/-!
# The witness of a failed round

A failed test at a round gives the witness (33.13) [low:I:9] and a path of `k_*` sites with
modulus at least `2e^{−R_s}`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.PathWarm Anderson2D.Stage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-! ### Scalar bounds -/

/-- `D^x = M^{x/10^4}` for `M ≥ 0`. -/
private theorem fwit_dPow {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM]
  congr 1
  ring

/-- `A log M ≤ M^r` eventually, for `r > 0`. -/
private theorem fwit_log_rpow (A : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ M in atTop, A * Real.log M ≤ M ^ r := by
  have hK : (0 : ℝ) < |A| + 1 := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound (one_div_pos.2 hK),
    eventually_ge_atTop (1 : ℝ)] with M hM h1
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg h1
  rw [Real.norm_of_nonneg hΛ, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_div,
    inv_mul_eq_div, le_div_iff₀ hK] at hM
  have := mul_le_mul_of_nonneg_left (le_abs_self A) hΛ
  nlinarith

/-- `M^{1/2} ≤ T` and `A log M ≤ √T` eventually. -/
private theorem fwit_time (A : ℝ) : ∀ᶠ M in atTop, A * Real.log M ≤ √(lastTime M) ∧
    1 ≤ lastTime M ∧ √M ≤ lastTime M := by
  filter_upwards [fwit_log_rpow A (r := 1 / 4) (by norm_num), eventually_ge_atTop (1 : ℝ)]
    with M hA h1
  have hM0 : 0 < M := by linarith
  have hT : lastTime M = M ^ (1 - 1 / 10 ^ 8 : ℝ) := by
    unfold lastTime
    rw [fwit_dPow hM0.le]
    nth_rw 1 [← Real.rpow_one M]
    rw [← Real.rpow_add hM0]
    norm_num
  have h2 : √M ≤ lastTime M := by
    rw [hT, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  refine ⟨hA.trans ?_, (Real.one_le_sqrt.2 h1).trans h2, h2⟩
  refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) h2)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le, Real.sqrt_eq_rpow]
  norm_num

/-- The constants of the order, with the size `M` chosen after all of them. -/
private theorem fwit_order {Q : CenPar → ℝ → ℝ → Prop}
    (hQ : ∀ pr : CenPar, 1 < pr.C₁ → 1 < pr.Rs → 0 < pr.c₃ → 1 ≤ pr.H₃ → 0 < pr.cv → ∀ e : ℝ,
      ∀ᶠ M in atTop, Q pr e M) : InOrder Q := by
  refine Eventually.of_forall fun k => Eventually.of_forall fun H₁ => Eventually.of_forall fun τ =>
    Eventually.of_forall fun α => Eventually.of_forall fun H₂ => Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with C₁ hC
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Rs hR
  refine Eventually.of_forall fun c₂ => ?_
  filter_upwards [self_mem_nhdsWithin] with c₃ (hc : 0 < c₃)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₃ hH e _
  filter_upwards [self_mem_nhdsWithin] with cv (hcv : 0 < cv)
  exact Eventually.of_forall fun AF => Eventually.of_forall fun N0 => hQ _ hC hR hc hH hcv e

/-- The excess variance is at most `1/M` at the volumes of §34. -/
private theorem fwit_excess : ∀ᶠ M in atTop, ∀ o : Obs, 100 * lastTime M ≤ pVol (hostSide o M) →
    0 ≤ excessVar o M ∧ excessVar o M ≤ M⁻¹ := by
  filter_upwards [excessVar_le_rpow 1 (b := 1) one_pos, fwit_time 1, eventually_gt_atTop (1 : ℝ)]
    with M h1 hT hM o hp
  have hM0 : 0 < M := by linarith
  have h2 := h1 .transmission trivial
  rw [Real.rpow_neg_one] at h2
  cases o with
  | transmission => exact ⟨(Real.exp_pos _).le, h2⟩
  | spectral b E =>
    set L := hostSide (.spectral b E) M with hL
    have hL1 : 1 ≤ L := (hostSide_props (.spectral b E) hM0).1
    have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by
      have : (0 : ℝ) < L := by exact_mod_cast hL1
      positivity
    have he : excessVar (.spectral b E) M = ((L : ℝ) ^ 2) ^ (-(3 / 4) : ℝ) := by
      unfold excessVar hostVol
      push_cast
      rfl
    rw [he]
    refine ⟨Real.rpow_nonneg hL0.le _, ?_⟩
    rw [Real.rpow_def_of_pos hL0, ← Real.exp_log (inv_pos.2 hM0), Real.log_inv]
    refine Real.exp_le_exp.2 ?_
    unfold pVol at hp
    have h3 : √(lastTime M) ≤ lastTime M := by
      rw [Real.sqrt_le_left (by linarith [hT.2.1])]
      nlinarith [hT.2.1]
    linarith [hT.1, hT.2.1]

/-- The side of the torus is at least `M⁴`. -/
private theorem fwit_side : ∀ᶠ M in atTop, ∀ L : ℕ, 100 * lastTime M ≤ pVol L →
    M ^ 4 ≤ (L : ℝ) := by
  filter_upwards [fwit_time 1, eventually_gt_atTop (1 : ℝ)] with M hT hM L hp
  have hM0 : 0 < M := by linarith
  have h3 : √(lastTime M) ≤ lastTime M := by
    rw [Real.sqrt_le_left (by linarith [hT.2.1])]
    nlinarith [hT.2.1]
  have hL0 : (0 : ℝ) < L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · unfold pVol at hp
      norm_num at hp
      linarith [hT.2.1]
    · exact_mod_cast h
  unfold pVol at hp
  rw [Real.log_pow] at hp
  push_cast at hp
  have h4 : 4 * Real.log M ≤ Real.log L := by linarith [hT.1, hT.2.1]
  rw [← Real.log_le_log_iff (by positivity) hL0, Real.log_pow]
  exact_mod_cast h4


/-- The rows of the exponential conjugation and of the far sites, for a matrix of range and row
sums at most `S₀ ≤ e^{T/8}`. -/
private theorem fwit_matrix {K S₀ T ζ Λ : ℝ} (hK : 0 < K) (hKe : K ≤ Real.exp (2 * Λ))
    (hS0 : 0 ≤ S₀) (hST : S₀ ≤ Real.exp (T / 8)) (hT0 : 0 < T) (hζ3 : 3 ≤ ζ) (hΛ : 0 ≤ Λ)
    (hζT : 100 * (ζ + Λ) ≤ T) :
    S₀ * (Real.exp (Real.exp (-(3 * T / 2)) * S₀) - 1) ≤
        Real.exp (-T) / K * (Real.exp ζ)⁻¹ / 2 ∧
      8 * Real.exp ζ ^ 2 * (1 + Real.exp ζ / (Real.exp (-T) / K)) ^ 4 ≤
        Real.exp (2 * Real.exp (3 * T / 2)) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  constructor
  · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (-(3 * T / 2)) * S₀ := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have hxT : x ≤ Real.exp (-(11 * T / 8)) := by
      calc x ≤ Real.exp (-(3 * T / 2)) * Real.exp (T / 8) := by rw [hx]; gcongr
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hx1 : x ≤ 1 := hxT.trans (Real.exp_le_one_iff.2 (by linarith))
    have h1 : Real.exp x - 1 ≤ 2 * x := by
      have h2 := Real.abs_exp_sub_one_le (x := x) (by rwa [abs_of_nonneg hx0])
      rw [abs_of_nonneg hx0] at h2
      exact (le_abs_self _).trans h2
    rw [← hx]
    calc S₀ * (Real.exp x - 1) ≤ Real.exp (T / 8) * (2 * Real.exp (-(11 * T / 8))) := by
          refine mul_le_mul hST (h1.trans (by gcongr)) ?_ (Real.exp_pos _).le
          linarith [Real.add_one_le_exp x]
      _ = 2 * Real.exp (-(5 * T / 4)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
      _ ≤ Real.exp (-T) / K * (Real.exp ζ)⁻¹ / 2 := by
          rw [le_div_iff₀ (by norm_num), ← Real.exp_neg, div_mul_eq_mul_div, le_div_iff₀ hK,
            ← Real.exp_add]
          calc 2 * Real.exp (-(5 * T / 4)) * 2 * K
              ≤ Real.exp 1 * Real.exp (-(5 * T / 4)) * Real.exp 1 *
                Real.exp (2 * Λ) := by gcongr
            _ = Real.exp (1 + -(5 * T / 4) + 1 + 2 * Λ) := by
                rw [Real.exp_add, Real.exp_add, Real.exp_add]
            _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · have h1 : Real.exp ζ / (Real.exp (-T) / K) = K * Real.exp (ζ + T) := by
      rw [Real.exp_add, Real.exp_neg]
      field_simp
    have h2 : 1 + Real.exp ζ / (Real.exp (-T) / K) ≤ Real.exp (1 + 2 * Λ + (ζ + T)) := by
      rw [h1, Real.exp_add (1 + 2 * Λ), Real.exp_add 1]
      have h3 : 1 ≤ Real.exp (2 * Λ) := Real.one_le_exp (by linarith)
      have h4 : 1 ≤ Real.exp (ζ + T) := Real.one_le_exp (by linarith)
      have h5 : 1 ≤ Real.exp (2 * Λ) * Real.exp (ζ + T) :=
        one_le_mul_of_one_le_of_one_le h3 h4
      have h6 : K * Real.exp (ζ + T) ≤ Real.exp (2 * Λ) * Real.exp (ζ + T) := by gcongr
      calc 1 + K * Real.exp (ζ + T) ≤ 2 * (Real.exp (2 * Λ) * Real.exp (ζ + T)) := by
            linarith
        _ ≤ Real.exp 1 * (Real.exp (2 * Λ) * Real.exp (ζ + T)) := by gcongr
        _ = _ := by ring
    have h8 : (8 : ℝ) ≤ Real.exp 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h2e 3
        _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
    calc 8 * Real.exp ζ ^ 2 * (1 + Real.exp ζ / (Real.exp (-T) / K)) ^ 4
        ≤ Real.exp 3 * Real.exp ζ ^ 2 * Real.exp (1 + 2 * Λ + (ζ + T)) ^ 4 := by
          have h9 : 0 ≤ 1 + Real.exp ζ / (Real.exp (-T) / K) := by positivity
          gcongr
      _ = Real.exp (3 + 2 * ζ + 4 * (1 + 2 * Λ + (ζ + T))) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
          norm_num
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have h10 : Real.exp 1 * (3 * T / 2) ≤ Real.exp (3 * T / 2) := by
            have h11 := Real.add_one_le_exp (3 * T / 2 - 1)
            rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h11
            linarith
          have h12 : 2 * (3 * T / 2) ≤ Real.exp 1 * (3 * T / 2) := by gcongr
          linarith

/-- The premises of the tests and of the path at the round `s`, uniformly in `1 ≤ s ≤ 500`:
`ζ = log Z` of (34.13) [trn:logs], `θ = τ_s`, `T = t_s`. -/
private theorem fwit_rows {C₁ Rs c₃ H₃ C D₂ : ℝ} (A : ℝ) (hC₁ : 1 < C₁) (hRs : 1 < Rs)
    (hc : 0 < c₃) (hH : 1 ≤ H₃) (hC : 1 ≤ C) (hD : 10 ≤ D₂) :
    ∀ᶠ M in atTop, ∀ (K p : ℝ) (L : ℕ), 0 < K → TrnRange C M K p → p = pVol L →
      100 * lastTime M ≤ pVol L → ∀ s : ℕ, 1 ≤ s → s ≤ 500 →
      let ζ := logT H₃ c₃ C₁ Rs M K s
      let θ := c₃ * roundA M s
      let T := roundTime C₁ Rs M s
      (K ≤ M ^ (2 : ℝ) ∧ 0 < T ∧ 0 < θ ∧ θ ≤ 1 ∧ A ≤ ζ ∧ 3 ≤ ζ ∧ 10 ^ 5 * ζ ≤ θ * T ∧ ζ ≤ T) ∧
        (2 * M ^ D₂ * (H₃ * p) ≤ Real.exp ζ ^ (1 / 10 : ℝ) ∧
          M ^ D₂ * (H₃ * p + H₃ * p) * (2 * M ^ 2 + 1) ^ 2 ≤ Real.exp ζ ^ (1 / 10 : ℝ) ∧
          M ^ 2 ≤ Real.exp (10 * T)) ∧
        (K ^ (2 * D₂) * (Real.exp (Real.exp (-(3 * T / 2)) * K ^ (2 * D₂)) - 1) ≤
            Real.exp (-T) / K * (Real.exp ζ)⁻¹ / 2 ∧
          8 * Real.exp ζ ^ 2 * (1 + Real.exp ζ / (Real.exp (-T) / K)) ^ 4 ≤
            Real.exp (2 * Real.exp (3 * T / 2))) ∧
        1 ≤ termLen M ∧ 4 * termLen M + 2 < L ∧ 2 * (termLen M : ℝ) + 2 ≤ M ^ 2 ∧
          termLen M * Real.log 20 ≤ θ * T / 200 ∧
          2 * Real.exp (-roundRtest c₃ C₁ Rs M s) ≤ ((20 : ℝ) ^ termLen M)⁻¹ := by
  have hC0 : 0 < C := by linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max H₃ C := ⟨_, rfl⟩
  have hBH : H₃ ≤ B := hB ▸ le_max_left _ _
  have hBC : C ≤ B := hB ▸ le_max_right _ _
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (1 / 100) (1 / c₃) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 100 := hδ ▸ min_le_left _ _
  have hδ2 : δ ≤ 1 / c₃ := hδ ▸ min_le_right _ _
  filter_upwards [trn_rows (d₁ := 1) hC₁ hRs hc one_pos (hH.trans hBH) hδ0,
    path_schedule_eventually (cp := 1) (C₁ := C₁) one_pos (by linarith) hRs hc, fwit_side,
    fwit_log_rpow (|A| + 10 * (D₂ + 6) + 64 * D₂) (r := 1 / 4) (by norm_num),
    eventually_ge_atTop (18 * H₃ * C),
    Real.tendsto_log_atTop.eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (32 : ℝ)]
    with M hrow hsch hside hΛM hMC hΛ hM32 K p L hK hKp hpL hp s hs1 hs2
  intro ζ θ T
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  obtain ⟨-, k1, k2, p1, p2⟩ := hKp
  have hKp' : TrnRange B M K p :=
    ⟨by linarith, k1.trans (by gcongr), k2.trans (by gcongr), p1, p2.trans (by gcongr)⟩
  obtain ⟨hT0, ha0, haδ, -, -, -, -, -, hζ, -, -, -, -, -, hk, -, -, -⟩ :=
    hrow K p hKp' s hs1 hs2
  change 0 < T at hT0
  change logT B c₃ C₁ Rs M K s * Real.log M ≤ δ * roundRtest c₃ C₁ Rs M s at hζ
  change termLen M * Real.log 20 + Real.log 2 ≤ roundRtest c₃ C₁ Rs M s at hk
  have hRR : roundRtest c₃ C₁ Rs M s = θ * T / 1000 := rfl
  have hθ0 : 0 < θ := mul_pos hc ha0
  have hθ1 : θ ≤ 1 := by
    have h1 : roundA M s ≤ 1 / c₃ := haδ.trans hδ2
    rw [le_div_iff₀ hc] at h1
    change c₃ * roundA M s ≤ 1
    linarith
  have hθT : 0 < θ * T := mul_pos hθ0 hT0
  have hθT' : θ * T ≤ T := mul_le_of_le_one_left hT0.le hθ1
  -- the parts of `ζ`
  have hTH : 0 ≤ levelTime C₁ Rs M (pathH C₁ Rs M) := by
    unfold levelTime
    have : 0 ≤ Real.log M := by linarith
    positivity
  have hst : 0 ≤ stL c₃ C₁ Rs M s := by
    unfold stL roundA roundTime dPow Transmission.transD
    split_ifs
    · exact hTH
    · positivity
  have hsum : 0 ≤ 1 + Real.log M + stL c₃ C₁ Rs M s + √T + T / √K := by positivity
  have hsT : √T ≤ ζ := by
    have h1 : √T ≤ 1 + Real.log M + stL c₃ C₁ Rs M s + √T + T / √K := by
      have h2 : 0 ≤ T / √K := by positivity
      linarith
    exact h1.trans (le_mul_of_one_le_left hsum hH)
  have hζB : ζ ≤ logT B c₃ C₁ Rs M K s := mul_le_mul_of_nonneg_right hBH hsum
  have hζ0 : 0 ≤ ζ := (Real.sqrt_nonneg _).trans hsT
  have hζT : 10 ^ 5 * ζ ≤ θ * T := by
    have h1 : ζ ≤ logT B c₃ C₁ Rs M K s * Real.log M :=
      hζB.trans (le_mul_of_one_le_right (hζ0.trans hζB) (by linarith))
    have h2 : δ * roundRtest c₃ C₁ Rs M s ≤ 1 / 100 * (θ * T / 1000) := by
      rw [hRR]
      exact mul_le_mul_of_nonneg_right hδ1 (by positivity)
    linarith
  -- `T ≥ √M`
  have hTM : √M ≤ T := by
    have h1 := (hsch.2.2.2.2.1 s hs1 hs2).1
    have h2 : roundA M s ^ 2 * T ≤ T := by
      refine mul_le_of_le_one_left hT0.le (pow_le_one₀ ha0.le ?_)
      linarith
    refine le_trans ?_ (h1.trans h2)
    rw [fwit_dPow hM0.le]
    nth_rw 2 [← Real.rpow_one M]
    rw [← Real.rpow_add hM0, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hA : (|A| + 10 * (D₂ + 6) + 64 * D₂) * Real.log M ≤ ζ := by
    refine hΛM.trans (le_trans (Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hTM)) hsT)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le, Real.sqrt_eq_rpow]
    norm_num
  have hΛ0 : 0 < Real.log M := by linarith
  have e1 : 0 ≤ |A| * Real.log M := by positivity
  have e2 : 0 ≤ D₂ * Real.log M := by positivity
  have hD2 : 10 * Real.log M ≤ D₂ * Real.log M := mul_le_mul_of_nonneg_right hD hΛ0.le
  have hAζ : A ≤ ζ := by
    have h1 : |A| ≤ |A| * Real.log M := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    linarith [le_abs_self A]
  have hζ3 : 3 ≤ ζ := by linarith
  have hζT' : ζ ≤ T := by linarith
  have hCM : C * M ≤ M ^ (2 : ℝ) := by
    rw [Real.rpow_two, sq]
    refine mul_le_mul_of_nonneg_right ?_ hM0.le
    have h1 : C ≤ H₃ * C := le_mul_of_one_le_left hC0.le hH
    linarith
  have hKM : K ≤ M ^ (2 : ℝ) := k2.trans hCM
  have hexp : ∀ a : ℝ, M ^ a = Real.exp (a * Real.log M) := fun a => by
    rw [Real.rpow_def_of_pos hM0, mul_comm]
  have hZr : ∀ a : ℝ, Real.exp ζ ^ a = Real.exp (a * ζ) := fun a => by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  have hbig : M ^ (D₂ + 6) ≤ Real.exp ζ ^ (1 / 10 : ℝ) := by
    rw [hexp, hZr]
    exact Real.exp_le_exp.2 (by linarith)
  have hP0 : 0 < M ^ D₂ := Real.rpow_pos_of_pos hM0 _
  have hP6 : M ^ (D₂ + 6) = M ^ D₂ * M ^ 6 := by
    rw [Real.rpow_add hM0]
    norm_cast
  have hHp0 : 0 ≤ H₃ * p := mul_nonneg (by linarith) (by linarith)
  have hHp2 : 18 * (H₃ * p) ≤ M ^ 2 := by
    calc 18 * (H₃ * p) ≤ 18 * (H₃ * (C * M)) := by gcongr
      _ = 18 * H₃ * C * M := by ring
      _ ≤ M * M := mul_le_mul_of_nonneg_right hMC hM0.le
      _ = M ^ 2 := (sq M).symm
  have hM2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM1
  have hM4 : M ^ 2 ≤ M ^ 2 * (M ^ 2 * M ^ 2) :=
    le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hM2 hM2)
  have hM6 : M ^ 6 = M ^ 2 * (M ^ 2 * M ^ 2) := by ring
  -- the matrix range against `e^{T/8}`
  have hS0 : 0 ≤ K ^ (2 * D₂) := Real.rpow_nonneg hK.le _
  have hST : K ^ (2 * D₂) ≤ Real.exp (T / 8) := by
    calc K ^ (2 * D₂) ≤ (M ^ (2 : ℝ)) ^ (2 * D₂) :=
          Real.rpow_le_rpow hK.le hKM (by linarith)
      _ = Real.exp (4 * D₂ * Real.log M) := by
          rw [← Real.rpow_mul hM0.le, hexp]
          congr 1
          ring
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hKe : K ≤ Real.exp (2 * Real.log M) := by rwa [hexp] at hKM
  -- the count of the path
  have hk0 : 0 < M * dPow M (-(5 / 100)) := by
    rw [fwit_dPow hM0.le]
    positivity
  have hkM : (termLen M : ℝ) ≤ M := by
    refine (Nat.floor_le hk0.le).trans (mul_le_of_le_one_right hM0.le ?_)
    rw [fwit_dPow hM0.le]
    exact Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
  have hk1 : 1 ≤ termLen M := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, fwit_dPow hM0.le]
    nth_rw 1 [← Real.rpow_one M]
    rw [← Real.rpow_add hM0]
    exact Real.one_le_rpow hM1 (by norm_num)
  have hMsq : 32 * M ≤ M ^ 2 := by nlinarith
  refine ⟨⟨hKM, hT0, hθ0, hθ1, hAζ, hζ3, hζT, hζT'⟩, ⟨?_, ?_, ?_⟩, ?_, hk1, ?_, by linarith,
    ?_, ?_⟩
  · refine le_trans ?_ hbig
    rw [hP6, hM6, mul_right_comm, mul_comm _ (M ^ D₂)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hHp0, hHp2, hM4]) hP0.le
  · refine le_trans ?_ hbig
    rw [hP6, hM6, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hP0.le
    have h1 : (2 * M ^ 2 + 1) ^ 2 ≤ 9 * (M ^ 2 * M ^ 2) := by
      calc (2 * M ^ 2 + 1) ^ 2 ≤ (3 * M ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity)
            (by linarith only [hM2]) 2
        _ = _ := by ring
    calc (H₃ * p + H₃ * p) * (2 * M ^ 2 + 1) ^ 2
        ≤ (H₃ * p + H₃ * p) * (9 * (M ^ 2 * M ^ 2)) := by gcongr
      _ = 18 * (H₃ * p) * (M ^ 2 * M ^ 2) := by ring
      _ ≤ _ := by gcongr
  · have h1 : M ^ 2 = Real.exp (2 * Real.log M) := by rw [← hexp, Real.rpow_two]
    rw [h1]
    exact Real.exp_le_exp.2 (by linarith)
  · exact fwit_matrix hK hKe hS0 hST hT0 hζ3 (by linarith) (by linarith)
  · have h1 := hside L hp
    have h2 : M ^ 2 * M ^ 2 = M ^ 4 := by ring
    have h3 : M ^ 2 ≤ M ^ 4 := by rw [← h2]; exact le_mul_of_one_le_left (by positivity) hM2
    have h4 : (4 * (termLen M : ℝ) + 2) < L := by linarith
    exact_mod_cast h4
  · rw [hRR] at hk
    have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  · have h1 : 2 * (20 : ℝ) ^ termLen M ≤ Real.exp (roundRtest c₃ C₁ Rs M s) := by
      refine le_trans (le_of_eq ?_) (Real.exp_le_exp.2 hk)
      rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by norm_num),
        Real.exp_log (by norm_num), mul_comm]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul,
      le_div_iff₀ (by positivity)]
    exact h1

/-! ### Real symmetric matrices and residuals -/

/-- One step of the grid field. -/
private theorem fwit_gridX_succ {ι : Type*} {n : ℕ} {Ωs : Fin (n + 1) → Type*} (g : GridNodes n)
    (γ : ℝ) (k : ℕ) (ω : GridSpace ι n Ωs) (x : ι) :
    gridX g γ (k + 1) ω x = gridX g γ k ω x + √(g.stepVarN γ k) * drawAt ω k x := by
  by_cases hk : k < n
  · have h1 : √(g.stepVarN γ k) * drawAt ω k x =
        ∑ j : Fin n, if j = ⟨k, hk⟩ then √(g.stepVar γ j) * ω.2.1 j x else 0 := by
      rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
      simp only [GridNodes.stepVarN, drawAt, dite_eq_left hk]
    rw [h1, gridX, gridX, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy (j : ℕ) k with h | h | h
    · have hne : j ≠ ⟨k, hk⟩ := fun e => by rw [e] at h; exact lt_irrefl _ h
      simp [h, hne, h.trans (Nat.lt_succ_self k)]
    · have he : j = ⟨k, hk⟩ := Fin.ext h
      subst he
      simp
    · have hne : j ≠ ⟨k, hk⟩ := fun e => by rw [e] at h; exact lt_irrefl _ h
      simp [hne, not_lt.2 h.le, show ¬ (j : ℕ) < k + 1 by omega]
  · have h1 : drawAt ω k x = 0 := by simp [drawAt, hk]
    rw [h1, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := j.isLt
    simp [show (j : ℕ) < k + 1 by omega, show (j : ℕ) < k by omega]

open Classical in
/-- While it is alive, a leg moves by the increments of the grid field. -/
private theorem fwit_st {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (m : ℕ)
    (ha : (r.st ω m).1 = true) (x : Site l) :
    (r.st ω m).2 x = r.z₀ ω x + (gridX r.g r.γ (r.k₀ + m) ω x - gridX r.g r.γ r.k₀ ω x) := by
  induction m with
  | zero =>
    rw [add_zero, sub_self, add_zero]
    rfl
  | succ m ih =>
    have h1 : r.st ω (m + 1) = if (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x then
          (true, (r.st ω m).2 + √(r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m))
        else (false, (r.st ω m).2) := rfl
    by_cases hc : (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x
    · rw [ite_eq_left hc] at h1
      rw [h1, ← add_assoc, fwit_gridX_succ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ih hc.1]
      ring
    · rw [ite_eq_right hc] at h1
      rw [h1] at ha
      exact absurd ha (by simp)

open Classical in
/-- The change of the outstanding set at one level is the sum over the tested components that
pass. -/
private theorem fwit_out_sum {α G : Type*} [Fintype α] [AddCommGroup G] (D : GraphData α)
    (fail : ℕ → Finset α → Prop) (j : ℕ) (f : α → G) :
    (∑ P ∈ Finset.univ.filter (fun P => D.Elig fail (j + 1) P ∧ ¬ fail (j + 1) P), ∑ x ∈ P, f x) +
      ∑ x ∈ D.out fail (j + 1), f x = ∑ x ∈ D.out fail j, f x := by
  set E := Finset.univ.filter (fun P => D.Elig fail (j + 1) P ∧ ¬ fail (j + 1) P) with hE
  have hmem : ∀ P, P ∈ E ↔ (P ∈ comps (D.act (j + 1)) (D.out fail j) ∧ D.Light (j + 1) P) ∧
      ¬ fail (j + 1) P := fun P => by
    rw [hE, Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  have hU : E.biUnion id = D.out fail j \ D.out fail (j + 1) := by
    ext x
    rw [Finset.mem_biUnion, Finset.mem_sdiff, D.graphs_mem_out_succ]
    constructor
    · rintro ⟨P, hP, hx⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := (hmem P).1 hP
      refine ⟨graphs_subset h1 hx, fun h => ?_⟩
      rw [graphs_eq_compOf h1 hx] at h
      exact h.2.elim (fun h => h h2) h3
    · rintro ⟨hx, h⟩
      have h1 : ¬ (¬ D.Light (j + 1) (compOf (D.act (j + 1)) (D.out fail j) x) ∨
          fail (j + 1) (compOf (D.act (j + 1)) (D.out fail j) x)) := fun h' => h ⟨hx, h'⟩
      push Not at h1
      exact ⟨_, (hmem _).2 ⟨⟨graphs_mem_comps.2 ⟨x, hx, rfl⟩, h1.1⟩, h1.2⟩,
        graphs_self_mem _ hx⟩
  have hdisj : (E : Set (Finset α)).PairwiseDisjoint id := by
    intro P hP Q hQ hne
    refine Finset.disjoint_left.2 fun x hxP hxQ => hne ?_
    rw [← graphs_eq_compOf ((hmem P).1 hP).1.1 hxP, ← graphs_eq_compOf ((hmem Q).1 hQ).1.1 hxQ]
  have h1 := Finset.sum_biUnion (f := f) hdisj
  rw [hU] at h1
  simp only [id] at h1
  rw [← h1]
  exact Finset.sum_sdiff (D.graphs_out_anti fail (Nat.le_succ j))

/-- The scaled native matrix moves by the diagonal increment. -/
private theorem fwit_native_add {L : ℕ} [NeZero L] (Y E : ℝ) (v w : Site L → ℝ) :
    ctNative Y E w = ctNative Y E v + diagonal fun x => ((Y * (w x - v x) : ℝ) : ℂ) := by
  ext x z
  unfold ctNative Sampling.torusHam
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul]
  by_cases hx : x = z
  · subst hx
    simp only [diagonal_apply_eq]
    push_cast
    ring
  · simp only [diagonal_apply_ne _ hx]
    push_cast
    ring

/-- Adding to the potential adds to the diagonal. -/
private theorem fwit_ham_add {L : ℕ} [NeZero L] (H0 : Matrix (Site L) (Site L) ℂ)
    (z w : Site L → ℝ) :
    respHam' H0 (z + w) = respHam' H0 z + diagonal fun x => ((w x : ℝ) : ℂ) := by
  unfold respHam'
  rw [add_assoc, diagonal_add]
  congr 2
  funext x
  simp

/-- A ball of the torus has at most `(2r + 1)²` sites. -/
private theorem fwit_ball {L : ℕ} [NeZero L] (z : Site L) (r : ℕ) :
    (Finset.univ.filter fun x : Site L => torusDist x z ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  have h1 : (Finset.univ.filter fun x : Site L => torusDist x z ≤ r) ⊆
      (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).image
        fun k => (z.1 + (k.1 : ZMod L), z.2 + (k.2 : ZMod L)) := by
    have key : ∀ a b : ZMod L, cyclicDist a b ≤ r →
        ∃ k : ℤ, k ∈ Finset.Icc (-(r : ℤ)) r ∧ b + (k : ZMod L) = a := by
      intro a b hab
      unfold cyclicDist at hab
      rcases min_le_iff.1 hab with h | h
      · refine ⟨((a - b).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
      · refine ⟨-((b - a).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
        rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
    intro x hx
    have h2 : torusDist x z ≤ r := (Finset.mem_filter.1 hx).2
    unfold torusDist at h2
    obtain ⟨k, hk, hk'⟩ := key x.1 z.1 ((le_max_left _ _).trans h2)
    obtain ⟨m, hm, hm'⟩ := key x.2 z.2 ((le_max_right _ _).trans h2)
    exact Finset.mem_image.2 ⟨(k, m), Finset.mem_product.2 ⟨hk, hm⟩, Prod.ext hk' hm'⟩
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_product, Int.card_Icc, sq]
  congr 1 <;> omega

/-- A sum of real symmetric matrices is real symmetric. -/
private theorem fwit_realSym_sum {L : ℕ} [NeZero L] {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Site L) (Site L) ℂ) (hf : ∀ i ∈ s, RealSym (f i)) :
    RealSym (∑ i ∈ s, f i) := by
  refine ⟨?_, fun x z => ?_⟩
  · unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun i hi => (hf i hi).1
  · rw [Matrix.sum_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun i hi => (hf i hi).2 x z

/-- A real diagonal is real symmetric. -/
private theorem fwit_realSym_diag {L : ℕ} [NeZero L] (v : Site L → ℝ) : RealSym (rdiag v) := by
  refine ⟨isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (v x)),
    fun x z => ?_⟩
  unfold rdiag
  rw [diagonal_apply]
  split_ifs <;> simp

/-- A sum of two real symmetric matrices is real symmetric. -/
private theorem fwit_realSym_add {L : ℕ} [NeZero L] {A B : Matrix (Site L) (Site L) ℂ}
    (hA : RealSym A) (hB : RealSym B) : RealSym (A + B) :=
  ⟨hA.1.add hB.1, fun x z => by rw [Matrix.add_apply, Complex.add_im, hA.2, hB.2, add_zero]⟩


section Resid

variable {L : ℕ} [NeZero L] {N₁ N₂ : ℕ} {D₂ M K : ℝ}
  {tile : Site L → TileIndex N₁ N₂} {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂}

/-- The change of a component is real symmetric. -/
private theorem fwit_resid_real (hr : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂)) :
    RealSym (r.Δ S) :=
  fwit_realSym_sum _ _ fun A _ => fwit_realSym_add (hr A).2.1 (fwit_realSym_diag _)

/-- The residual of one supertile lives on its cells. -/
private theorem fwit_resid_cell (hr : ResidOK D₂ M K tile C r) (A : TileIndex N₁ N₂)
    {x z : Site L} (h : x ∉ r.cells A ∨ z ∉ r.cells A) :
    (r.lr A + rdiag (r.dg A)) x z = 0 := by
  obtain ⟨-, -, -, h1, h2, -⟩ := hr A
  rw [Matrix.add_apply, h1 x z h, zero_add, rdiag, diagonal_apply]
  split_ifs with hx
  · subst hx
    rw [h2 x (h.elim id id), Complex.ofReal_zero]
  · rfl

/-- The change of a component lives on its residual cells. -/
private theorem fwit_resid_supp (hr : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂))
    {x z : Site L} (h : x ∉ r.supp S ∨ z ∉ r.supp S) : r.Δ S x z = 0 := by
  unfold Resid.Δ
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun A hA => fwit_resid_cell hr A (h.imp ?_ ?_) <;>
  · intro h1 h2
    exact h1 (Finset.mem_biUnion.2 ⟨A, hA, h2⟩)

/-- The norm of the change of a component. -/
private theorem fwit_resid_norm (hr : ResidOK D₂ M K tile C r) (hM : 1 ≤ M) (hK : 0 < K)
    (hKM : K ≤ M ^ (2 : ℝ)) (hD : 10 ≤ D₂) (S : Finset (TileIndex N₁ N₂)) :
    ‖r.Δ S‖ ≤ 2 * M ^ D₂ * ∑ A ∈ S, r.B A := by
  have hM0 : 0 < M := by linarith
  have h2 : K ^ (0.02 : ℝ) * dPow M (1 / 320000) ≤ M ^ D₂ := by
    have h3 : K ^ (0.02 : ℝ) ≤ M ^ (0.04 : ℝ) := by
      refine (Real.rpow_le_rpow hK.le hKM (by norm_num)).trans (le_of_eq ?_)
      rw [← Real.rpow_mul hM0.le]
      norm_num
    calc K ^ (0.02 : ℝ) * dPow M (1 / 320000)
        ≤ M ^ (0.04 : ℝ) * M ^ (1 / 320000 / 10000 : ℝ) := by
          rw [fwit_dPow hM0.le]
          gcongr
      _ = M ^ (0.04 + 1 / 320000 / 10000 : ℝ) := (Real.rpow_add hM0 _ _).symm
      _ ≤ M ^ D₂ := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  unfold Resid.Δ
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => ?_)
  obtain ⟨h0, -, -, -, -, h3, h4, -, -, -, h5, -⟩ := hr A
  have h6 : ‖rdiag (r.dg A)‖ ≤ ∑ x, |r.dg A x| := by
    unfold rdiag
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun x => |r.dg A x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ x)
  have h7 : ∑ x, |r.dg A x| ≤ M ^ D₂ * r.B A := by
    by_cases hA : A ∈ C
    · exact (h3 hA).2.trans (mul_le_mul_of_nonneg_right h2 h0)
    · rw [(h4 hA).1]
      simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero]
      positivity
  calc _ ≤ ‖r.lr A‖ + ‖rdiag (r.dg A)‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- The number of residual cells of a component. -/
private theorem fwit_resid_card (hr : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂)) :
    ((r.supp S).card : ℝ) ≤ M ^ D₂ * (S.card + ∑ A ∈ S, r.B A) := by
  have h1 : ((r.supp S).card : ℝ) ≤ ∑ A ∈ S, ((r.cells A).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  refine h1.trans ?_
  calc ∑ A ∈ S, ((r.cells A).card : ℝ) ≤ ∑ A ∈ S, M ^ D₂ * (1 + r.B A) :=
        Finset.sum_le_sum fun A _ => (hr A).2.2.2.2.2.2.2.2.1
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp


end Resid

/-- The bound of the operator norm on vectors. -/
private theorem fwit_opNorm {L : ℕ} [NeZero L] {A : Matrix (Site L) (Site L) ℂ} {t : ℝ}
    (hA : ‖A‖ ≤ t) : OpNormLe A t := fun x => by
  have h1 := (Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  exact h2


/-! ### The tests on an empty support -/

/-- The two inverse tests without a change: the bounds of (34.13) [trn:logs] on `G` and on
`1/Im ν` imply them. -/
private theorem fwit_empty {L : ℕ} [NeZero L] {H : Matrix (Site L) (Site L) ℂ} {d : RespData L}
    {ζ a b : ℝ} (hd : StatePt H 0 d) (hcap : LogCapLe d ζ) (ha : ζ ≤ a) (hb : ζ ≤ b)
    (x : Site L) : InverseTests d 0 ∅ x (Real.exp a) (Real.exp (-b)) := by
  obtain ⟨-, -, -, hroot, hG⟩ := hd
  have hgB : gB d 0 = d.G := by
    unfold gB
    rw [add_zero, hG, Matrix.nonsing_inv_nonsing_inv _ hroot.1]
  unfold InverseTests
  rw [hgB]
  constructor
  · intro w
    have h1 : ∀ a, ((projOn (insert x ∅) * d.G * projOn (insert x ∅)) *ᵥ w) a =
        if a = x then d.G x x * w x else 0 := by
      intro a
      simp only [projOn, mulVec, dotProduct, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [Finset.sum_eq_single x]
      · by_cases ha : a = x
        · subst ha
          simp
        · simp [ha]
      · intro b _ hb
        simp [hb]
      · simp
    have h2 : ‖d.G x x‖ ≤ Real.exp a :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (hcap x x x))).trans
        (Real.exp_le_exp.2 ha)
    calc ∑ a, ‖((projOn (insert x ∅) * d.G * projOn (insert x ∅)) *ᵥ w) a‖ ^ 2
        = ‖d.G x x * w x‖ ^ 2 := by
          rw [Finset.sum_eq_single x]
          · rw [h1, ite_eq_left rfl]
          · intro b _ hb
            rw [h1, ite_eq_right hb]
            simp
          · simp
      _ = ‖d.G x x‖ ^ 2 * ‖w x‖ ^ 2 := by rw [norm_mul, mul_pow]
      _ ≤ Real.exp a ^ 2 * ∑ a, ‖w a‖ ^ 2 := by
          gcongr
          exact Finset.single_le_sum (f := fun a => ‖w a‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ x)
  · have h3 : d.G x x = d.ν x := by
      rw [hG]
      exact (hroot.2.1 x).symm
    rw [h3]
    have h1 : ‖d.ν x‖ + 1 / (d.ν x).im ≤ Real.exp ζ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (hcap x x x))
    refine (Real.exp_le_exp.2 (neg_le_neg hb)).trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (hroot.2.2 x), ← one_div]
    linarith [norm_nonneg (d.ν x)]

/-! ### The native identity at the returns -/

namespace TrnHost

variable {h : TrnHost} {lo : TrnLow} {pr : CenPar} {e M : ℝ}

/-- The return `H + s` is at `t_s`. -/
private theorem fwit_lvT {s : ℕ} (hs : 1 ≤ s) :
    lvT pr M (lvJ pr M + s) = roundTime pr.C₁ pr.Rs M s := by
  unfold lvT
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The exponent of the level `H + s` is `τ_s`. -/
private theorem fwit_lvθ {s : ℕ} (hs : 1 ≤ s) :
    lvθ pr M (lvJ pr M + s) = pr.c₃ * roundA M s := by
  unfold lvθ
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- `𝔪 = (M⁻¹ + η_f)⁻¹` lies between `M/2` and `M`, and `K = 𝔪/Y > 0`. -/
private theorem fwit_mass (ok : h.OK lo pr e M) (hM : 1 ≤ M) (hY : 0 < h.Y)
    (hη : ∀ o : Obs, 100 * lastTime M ≤ pVol (hostSide o M) →
      0 ≤ excessVar o M ∧ excessVar o M ≤ M⁻¹) :
    M / 2 ≤ h.mass M ∧ h.mass M ≤ M ∧ 0 < h.K M := by
  have h1 := hη h.o (by rw [← ok.side]; exact ok.vol.2)
  have h2 := Regrade.massM_bounds hM h1.1 h1.2
  have h3 : h.mass M = Regrade.massM M (excessVar h.o M) := rfl
  rw [← h3] at h2
  exact ⟨h2.1, h2.2, div_pos (by linarith) hY⟩

open Classical in
/-- The accepted change at the end of a leg before the last one is the change of the components
that pass. -/
private theorem fwit_acc (ok : h.OK lo pr e M) (ω : h.Ω) {j : ℕ} (hj : j < lvJ pr M + 499) :
    h.R.Δacc j ω + (h.rs ω).Δ (h.outAt pr M ω (j + 1)) = (h.rs ω).Δ (h.outAt pr M ω j) := by
  obtain ⟨-, -, hc⟩ := ok.comp
  obtain ⟨hnc, hP⟩ := hc (j + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hnc hP
  set D := h.gdT pr M ω with hD
  set fail := h.failT pr M ω with hfail
  have h1 : _ + (h.rs ω).Δ (h.outAt pr M ω (j + 1)) = (h.rs ω).Δ (h.outAt pr M ω j) :=
    fwit_out_sum D fail j fun A => (h.rs ω).lr A + rdiag ((h.rs ω).dg A)
  rw [← h1]
  congr 1
  unfold LegRun.Δacc
  set q := Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂)) with hq
  have e1 : ∑ c ∈ (Finset.range (h.R.nc j)).filter (fun c => h.R.acc j c ω), h.R.comp j c ω =
      ∑ P : Finset (TileIndex h.N₁ h.N₂),
        if h.R.acc j (q P) ω then h.R.comp j (q P) ω else 0 := by
    rw [Finset.sum_filter, hnc, Finset.sum_range]
    exact (Equiv.sum_comp q fun c : Fin _ => if h.R.acc j c ω then h.R.comp j c ω else 0).symm
  rw [e1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ => ?_
  obtain ⟨p1, p2, p3⟩ := hP P ω
  change h.R.comp j (q P) ω = (if D.Elig fail (j + 1) P then (h.rs ω).Δ P else 0) at p1
  change h.R.supp j (q P) ω = (if D.Elig fail (j + 1) P then (h.rs ω).supp P else ∅) at p2
  by_cases he : D.Elig fail (j + 1) P
  · rw [ite_eq_left he] at p1 p2
    have h2 : h.R.acc j (q P) ω ↔ ¬ fail (j + 1) P := by
      rw [p3, p1, p2, hfail]
      unfold failT
      rw [not_not]
      rfl
    by_cases hf : fail (j + 1) P
    · rw [ite_eq_right (fun h' => h2.1 h' hf), ite_eq_right (fun h' => h'.2 hf)]
    · rw [ite_eq_left (h2.2 hf), ite_eq_left ⟨he, hf⟩, p1]
      rfl
  · rw [ite_eq_right he] at p1
    rw [p1, ite_self, ite_eq_right fun h' => he h'.1]

/-- Every leg up to `i` is alive through its last node when the return `i + 1` is reached. -/
private theorem fwit_alive (ok : h.OK lo pr e M) {ω : h.Ω} {i : ℕ} (hi : i < lvJ pr M + 500)
    (hr : h.Reach ω (i + 1)) {j : ℕ} (hj : j ≤ i) :
    ((h.R.leg j).st ω (h.R.ret (j + 1) - h.R.ret j)).1 = true := by
  have h1 := jointRun_alive_of_uStop h.R ok.coh ω (i + 1) (by omega) hr
  have hJ : i < h.R.J := by rw [ok.comp.1]; omega
  have h2 := (uniform_legIdx_ret h.R ok.coh.1 hJ).2
  have h3 := ok.coh.1.monotone (Nat.zero_le (i + 1))
  rw [show h.R.ret 0 + (h.R.ret (i + 1) - h.R.ret 0) - 1 = h.R.ret (i + 1) - 1 by omega] at h2
  rw [h2] at h1
  refine h1 j hj (h.R.ret (j + 1)) (ok.coh.1.monotone (Nat.le_succ j)) ?_
  split_ifs with h4
  · omega
  · rw [show j = i by omega]
    exact le_min le_rfl le_rfl

/-- A leg that is alive through its last node ends at its start plus the native increment. -/
private theorem fwit_leg_end (ok : h.OK lo pr e M) (hY : h.Y ≠ 0) (ω : h.Ω) {j : ℕ}
    (ha : ((h.R.leg j).st ω (h.R.ret (j + 1) - h.R.ret j)).1 = true) :
    ((h.R.leg j).st ω (h.R.ret (j + 1) - h.R.ret j)).2 = (h.R.leg j).z₀ ω +
      fun x => h.Y * (h.v ω (h.R.ret (j + 1)) x - h.v ω (h.R.ret j) x) := by
  funext x
  have h1 := fwit_st (h.R.leg j) ω _ ha x
  obtain ⟨-, hγ, -, hg, -⟩ := ok.coh.2.2.1 j
  rw [ok.coh.2.1 j, hγ, hg, Nat.add_sub_cancel' (ok.coh.1.monotone (Nat.le_succ j))] at h1
  rw [h1, Pi.add_apply]
  unfold CenHost.v
  field_simp
  ring

/-- Native minus reference at the start of leg `j` is the outstanding change. -/
private theorem fwit_native (ok : h.OK lo pr e M) (hY : h.Y ≠ 0) {ω : h.Ω} (hω : ω ∈ h.warm)
    {i : ℕ} (hi : i < lvJ pr M + 500) (hr : h.Reach ω (i + 1)) {j : ℕ} (hj : j ≤ i) :
    ctNative h.Y h.u (h.v ω (h.R.ret j)) =
      respHam' ((h.R.leg j).H0 ω) ((h.R.leg j).z₀ ω) + (h.rs ω).Δ (h.outAt pr M ω j) := by
  induction j with
  | zero =>
    have h1 : h.v ω (h.R.ret 0) = h.v₀ ω := by
      funext x
      simp [CenHost.v]
    rw [h1]
    exact ok.native ω hω
  | succ j ih =>
    have h1 := ih (by omega)
    rw [fwit_native_add h.Y h.u (h.v ω (h.R.ret j)), h1, ← fwit_acc ok ω (by omega),
      ok.coh.2.2.2.2.1 j ω, ok.coh.2.2.2.2.2 j ω,
      fwit_leg_end ok hY ω (fwit_alive ok hi hr (by omega : j ≤ i)), fwit_ham_add]
    unfold respHam'
    abel

/-- The native identity at the return `i + 1`: native minus reference is the outstanding change. -/
private theorem fwit_native_last (ok : h.OK lo pr e M) (hY : h.Y ≠ 0) {ω : h.Ω} (hω : ω ∈ h.warm)
    {i : ℕ} (hi : i < lvJ pr M + 500) (hr : h.Reach ω (i + 1)) :
    ctNative h.Y h.u (h.v ω (h.R.ret (i + 1))) =
      h.Href ω i (h.R.ret (i + 1)) + (h.rs ω).Δ (h.outAt pr M ω i) := by
  unfold CenHost.Href
  rw [fwit_native_add h.Y h.u (h.v ω (h.R.ret i)), fwit_native ok hY hω hi hr le_rfl,
    fwit_leg_end ok hY ω (fwit_alive ok hi hr le_rfl), fwit_ham_add]
  abel

/-- The `M²` neighbourhood of the residual cells has at most `(2M² + 1)²` sites per cell. -/
private theorem fwit_nb_card (M : ℝ) (ω : h.Ω) (S : Finset (TileIndex h.N₁ h.N₂)) :
    ((h.nb M ω S).card : ℝ) ≤ ((h.rs ω).supp S).card * (2 * M ^ 2 + 1) ^ 2 := by
  classical
  have h1 : h.nb M ω S ⊆ ((h.rs ω).supp S).biUnion fun z =>
      Finset.univ.filter fun x : Site h.L => torusDist x z ≤ ⌊M ^ 2⌋₊ := by
    intro x hx
    unfold CenHost.nb at hx
    obtain ⟨z, hz, hd⟩ := (Finset.mem_filter.1 hx).2
    exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_floor hd⟩⟩
  have h2 := (Finset.card_le_card h1).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => fwit_ball z ⌊M ^ 2⌋₊)
  have h3 : ((h.nb M ω S).card : ℝ) ≤
      ((h.rs ω).supp S).card * (2 * (⌊M ^ 2⌋₊ : ℝ) + 1) ^ 2 := by exact_mod_cast h2
  refine h3.trans ?_
  have h4 : (⌊M ^ 2⌋₊ : ℝ) ≤ M ^ 2 := Nat.floor_le (by positivity)
  gcongr

/-- A site belongs to the patch of a component iff it is near a residual cell. -/
private theorem fwit_mem_nb {ω : h.Ω} {S : Finset (TileIndex h.N₁ h.N₂)} {x : Site h.L} :
    x ∈ h.nb M ω S ↔ ∃ z ∈ (h.rs ω).supp S, (torusDist x z : ℝ) ≤ M ^ 2 := by
  classical
  unfold CenHost.nb
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- Near the residual cells of an incoming component no other outstanding supertile has a cell, so
the native row is restored by the change of that component alone. -/
private theorem fwit_native_row (ok : h.OK lo pr e M) (hY : h.Y ≠ 0) {ω : h.Ω} (hω : ω ∈ h.warm)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i < lvJ pr M + 500) (hr : h.Reach ω (i + 1))
    {S : Finset (TileIndex h.N₁ h.N₂)} (hS : S ∈ h.inAt pr M ω (i + 1)) {x z : Site h.L}
    (hx : x ∈ (h.rs ω).supp S) (hxz : (torusDist x z : ℝ) ≤ Real.exp (10 * lvT pr M (i + 1)))
    (z' : Site h.L) :
    (h.Href ω i (h.R.ret (i + 1)) + (h.rs ω).Δ S) z z' =
      ctNative h.Y h.u (h.v ω (h.R.ret (i + 1))) z z' := by
  classical
  have hres := (ok.resid ω hω).1
  have hS' : S ∈ comps ((h.gdT pr M ω).act (i + 1)) (h.outAt pr M ω i) := hS
  have hsub := graphs_subset hS'
  obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
  have hfar : ∀ A' ∈ h.outAt pr M ω i \ S, z ∉ (h.rs ω).cells A' := by
    intro A' hA' hz
    obtain ⟨ho, hn⟩ := Finset.mem_sdiff.1 hA'
    have hne : A ≠ A' := fun h' => hn (h' ▸ hA)
    have hadj : (h.Ga (i + 1)).Adj A A' := (ok.edges.2.2 (i + 1) (by omega) A A').2
      ⟨hne, x, z, (hres A).2.2.1 x hxA, (hres A').2.2.1 z hz, hxz⟩
    have h1 := graphs_compOf_adj (G := (h.gdT pr M ω).act (i + 1)) (hsub hA) ho (Or.inl hadj)
    rw [graphs_eq_compOf hS' hA] at h1
    exact hn (h1 ▸ graphs_self_mem _ ho)
  have h3 : (h.rs ω).Δ (h.outAt pr M ω i) z z' = (h.rs ω).Δ S z z' := by
    unfold Resid.Δ
    rw [← Finset.sum_sdiff hsub, Matrix.add_apply, Matrix.sum_apply,
      Finset.sum_eq_zero fun A' hA' => fwit_resid_cell hres A' (Or.inl (hfar A' hA')), zero_add]
  rw [fwit_native_last ok hY hω hi hr, Matrix.add_apply, Matrix.add_apply, h3]

/-! ### The state at a return -/

/-- The incoming trace at the return `i + 1` as the state of the leg `i`. -/
private theorem fwit_dR (ok : h.OK lo pr e M) (ω : h.Ω) (i : ℕ) :
    h.dR ω (i + 1) = stateData' ((h.R.leg i).H0 ω) 0 (1 / h.K M)
      (((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2, tN h.R (i + 1)) := by
  have h1 := (uniform_datAt_ret h.R ok.coh i ω).1
  rw [ok.scale.1, ok.scale.2] at h1
  exact h1

/-- With the comparisons the incoming trace is the positive root of the reference matrix and its
resolvent; its mass is `K` and its width `e^{−T}/K`. -/
private theorem fwit_root (ok : h.OK lo pr e M) (hK : 0 < h.K M) {ω : h.Ω} {i : ℕ}
    {θ e' s : ℝ} {G : Spatial.CellGrid h.L}
    (hcmp : h.CmpAt lo.toLowPar θ e' s G (h.dR ω (i + 1))) :
    StatePt (h.Href ω i (h.R.ret (i + 1))) 0 (h.dR ω (i + 1)) ∧
      (h.dR ω (i + 1)).β = Real.exp (-tN h.R (i + 1)) / h.K M ∧ (h.dR ω (i + 1)).m = h.K M ∧
      Host.RangeLe (h.Href ω i (h.R.ret (i + 1))) (h.K M ^ (2 * lo.D₂)) ∧
      JointOffRowSumLe (h.Href ω i (h.R.ret (i + 1))) (h.K M ^ (2 * lo.D₂)) := by
  have hd := fwit_dR ok ω i
  set p : (Site h.L → ℝ) × ℝ :=
    (((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2, tN h.R (i + 1)) with hp
  set H0 := (h.R.leg i).H0 ω with hH0
  have hdom : p ∈ rootDomain' H0 0 (1 / h.K M) := by
    unfold CenHost.CmpAt at hcmp
    rw [hd] at hcmp
    exact uniform_entranceLow_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcmp
  have hm : (h.dR ω (i + 1)).m = h.K M := by
    rw [hd]
    exact one_div_one_div _
  have hβ : (h.dR ω (i + 1)).β = Real.exp (-tN h.R (i + 1)) / h.K M := by
    rw [hd]
    change 1 / h.K M * Real.exp (-tN h.R (i + 1)) = _
    ring
  have hroot : IsPositiveRoot (respHam' H0 p.1) 0 (h.dR ω (i + 1)).β (h.dR ω (i + 1)).ν := by
    obtain ⟨q', hq'⟩ := (show ∃ ν q, _ from hdom).choose_spec
    have hν : (h.dR ω (i + 1)).ν = (show ∃ ν q, _ from hdom).choose := by
      rw [hd]
      change rootField' H0 0 (1 / h.K M) p = _
      unfold rootField'
      exact dite_eq_left hdom
    rw [hν, hd]
    exact hq'.1
  have hoff : ∀ x z : Site h.L, x ≠ z → respHam' H0 p.1 x z = H0 x z := fun x z hxz => by
    rw [respHam', Matrix.add_apply, diagonal_apply_ne _ hxz, add_zero]
  have hhop := ok.hop i ω
  have hK0 : 0 ≤ h.K M ^ (2 * lo.D₂) := Real.rpow_nonneg hK.le _
  obtain ⟨Ng, hN⟩ := ok.hyps
  refine ⟨⟨fwit_realSym_add ((hN i).2.2.2.1 ω).1 (fwit_realSym_diag _), hm ▸ hK, ?_, hroot, ?_⟩, hβ,
    hm, fun x z hxz => ?_, fun x => ?_⟩
  · rw [hβ]
    positivity
  · rw [hd]
    rfl
  · have hne : x ≠ z := by
      rintro rfl
      rw [torusDist_self, Nat.cast_zero] at hxz
      linarith
    exact (hoff x z hne).trans (hhop.1 x z hxz)
  · exact (Finset.sum_congr rfl fun z hz => congrArg norm
      (hoff x z (Finset.ne_of_mem_erase hz).symm)).trans_le (hhop.2 x)

end TrnHost

/-! ### The witness -/

/-- The witness in the order of the constants, for every evolution at low data with the same
`c_q, C_q, D₂, κ`. -/
private theorem fwit_all (lo₀ : TrnLow) (hlo₀ : lo₀.OK) : InOrder fun pr e M =>
    ∀ lo : TrnLow, lo.cq = lo₀.cq → lo.Cq = lo₀.Cq → lo.D₂ = lo₀.D₂ → lo.κ = lo₀.κ →
    ∀ h : TrnHost, h.OK lo pr e M → ∀ s, 1 ≤ s → s ≤ 500 →
    ∀ ω ∈ h.Base lo pr M, h.Prev lo pr e M s ω → h.Arr lo pr e M s ω → h.Pre lo pr M s ω →
    ∀ S, h.Tst pr M ω (lvJ pr M + s) S →
      ¬ Tests h.R h.rs (lvθ pr M (lvJ pr M + s)) ω (lvJ pr M + s) S →
      ∃ (isNorm : Bool) (x : Site h.L) (χ : Site h.L → ℂ),
        JointWitness (gB (h.dR ω (lvJ pr M + s)) ((h.rs ω).Δ S)) ((h.rs ω).supp S) (h.nb M ω S)
          (Real.exp (logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) s)) (pr.c₃ * roundA M s)
          (roundTime pr.C₁ pr.Rs M s) isNorm x χ ∧
        ∃ p : Fin (termLen M) → Site h.L, IsShortPath p ∧ Function.Injective p ∧
          (∀ i, p i ∈ h.nb M ω S) ∧
          ∀ i, 2 * Real.exp (-roundRtest pr.c₃ pr.C₁ pr.Rs M s) ≤
            ‖jointWitnessVec (gB (h.dR ω (lvJ pr M + s)) ((h.rs ω).Δ S)) ((h.rs ω).supp S) χ
              (p i)‖ := by
  have hcq₀ : 0 < lo₀.cq := hlo₀.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCq₀ : 1 ≤ lo₀.Cq := hlo₀.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hD₀ : 10 ≤ lo₀.D₂ := hlo₀.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Cp, -, hpath⟩ := trn_path
  refine fwit_order fun pr hC₁ hRs hc₃ hH₃ _ e => ?_
  filter_upwards [fwit_excess, eventually_ge_atTop (2 : ℝ),
    fwit_rows (C := lo₀.Cq + 1) (D₂ := lo₀.D₂) (|Cp| + |Real.log lo₀.cq|) hC₁ hRs hc₃ hH₃
      (by linarith) hD₀,
    path_schedule_eventually (cp := 1) (C₁ := pr.C₁) (R := pr.Rs) one_pos (by linarith) hRs hc₃]
    with M hη hM2 hrow hsch lo e1 e2 e3 e4 h ok s hs1 hs2 ω hω hprev harr hpre S hS hfail
  rw [← e1, ← e2, ← e3] at hrow
  have hcq : 0 < lo.cq := e1 ▸ hcq₀
  have hD₂ : 10 ≤ lo.D₂ := e3 ▸ hD₀
  have hκ : 0 < lo.κ := e4 ▸ hlo₀.2.1
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hrange : TrnRange (lo.Cq + 1) M (h.K M) (pVol h.L) := ok.range.1
  have hYq : lo.cq ≤ h.Y := ok.range.2.1
  have hY : 0 < h.Y := by linarith
  obtain ⟨hMm, hmM, hK⟩ := TrnHost.fwit_mass ok hM1 hY hη
  have hH2 : 2 ≤ lvJ pr M := hsch.1
  obtain ⟨⟨hKM, hT0, hθ0, hθ1, hAζ, hζ3, hζT, hζT'⟩, ⟨s1, s2, s3⟩, ⟨r1, r2⟩, k1, k2, k3, k4, k5⟩ :=
    hrow (h.K M) (pVol h.L) h.L hK hrange rfl ok.vol.2 s hs1 hs2
  -- the event
  obtain ⟨hwarm, ⟨-, hphys⟩, -, -, hpref⟩ := hω
  have hcand := hpref s (Finset.mem_Icc.2 ⟨hs1, hs2⟩) (fun s' h1 h2 => (hprev s' h1 h2).2.2) S hS
  obtain ⟨-, -, -, hB, hSc, -⟩ := hcand
  obtain ⟨hreach, -, hcmp⟩ := harr
  have hvT := TrnHost.fwit_lvT (pr := pr) (M := M) hs1
  have hvθ := TrnHost.fwit_lvθ (pr := pr) (M := M) hs1
  have htN : tN h.R (lvJ pr M + s) = roundTime pr.C₁ pr.Rs M s :=
    (ok.nodes.1 _ (by omega) (by omega)).trans hvT
  have hv := hphys (lvJ pr M + s) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  rw [hvθ] at hfail
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i, i = lvJ pr M + t := ⟨_, rfl⟩
  have hi' : lvJ pr M + (t + 1) = i + 1 := by omega
  have hcap : LogCapLe (h.dR ω (lvJ pr M + (t + 1)))
      (logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) (t + 1)) := hpre.1.1 _ le_rfl
  rw [hi'] at hS hfail hreach hcmp htN hv hvT hcap ⊢
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) (t + 1) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = pr.c₃ * roundA M (t + 1) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = roundTime pr.C₁ pr.Rs M (t + 1) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = roundRtest pr.c₃ pr.C₁ pr.Rs M (t + 1) := ⟨_, rfl⟩
  simp only [← hζ, ← hθ, ← hT, ← hR] at *
  obtain ⟨hst, hβ, hm, hrg, hoffs⟩ := TrnHost.fwit_root ok hK hcmp
  rw [htN] at hβ
  have hres := (ok.resid ω hwarm).1
  have hS1 : S ∈ h.inAt pr M ω (i + 1) := hS.1
  have hθT : 0 < θ * T := mul_pos hθ0 hT0
  -- the support is not empty
  have hF : ((h.rs ω).supp S).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    refine hfail fun x => ?_
    have hΔ : (h.rs ω).Δ S = 0 := by
      ext x z
      exact fwit_resid_supp hres S (Or.inl (by rw [hcon]; exact Finset.notMem_empty x))
    rw [htN, hΔ, hcon]
    exact fwit_empty hst hcap (by linarith) (by linarith) x
  -- the sizes of the component
  have hp1 : 1 ≤ pVol h.L := hrange.2.2.2.1
  have hHp : 0 ≤ pr.H₃ * pVol h.L := mul_nonneg (by linarith) (by linarith)
  have hP : 0 < M ^ lo.D₂ := Real.rpow_pos_of_pos hM0 _
  have hΔn : ‖(h.rs ω).Δ S‖ ≤ Real.exp ζ ^ (1 / 10 : ℝ) :=
    (fwit_resid_norm hres hM1 hK hKM hD₂ S).trans
      ((mul_le_mul_of_nonneg_left hB (by positivity)).trans s1)
  have hSc' : (S.card : ℝ) ≤ pr.H₃ * pVol h.L := by
    refine hSc.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by linarith) ?_)
      (by linarith))
    rw [fwit_dPow hM0.le]
    exact Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
  have hFc : (((h.rs ω).supp S).card : ℝ) ≤
      M ^ lo.D₂ * (pr.H₃ * pVol h.L + pr.H₃ * pVol h.L) :=
    (fwit_resid_card hres S).trans (mul_le_mul_of_nonneg_left (add_le_add hSc' hB) hP.le)
  have hq1 : (1 : ℝ) ≤ (2 * M ^ 2 + 1) ^ 2 :=
    one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  have hFZ : (((h.rs ω).supp S).card : ℝ) ≤ Real.exp ζ ^ (1 / 10 : ℝ) :=
    hFc.trans ((le_mul_of_one_le_right (by positivity) hq1).trans s2)
  have hAZ : ((h.nb M ω S).card : ℝ) ≤ Real.exp ζ ^ (1 / 10 : ℝ) :=
    (TrnHost.fwit_nb_card M ω S).trans
      ((mul_le_mul_of_nonneg_right hFc (by positivity)).trans s2)
  have hFA : (h.rs ω).supp S ⊆ h.nb M ω S := fun x hx =>
    TrnHost.fwit_mem_nb.2 ⟨x, hx, by rw [torusDist_self, Nat.cast_zero]; positivity⟩
  have hZ4 : (4 : ℝ) ≤ Real.exp ζ := by linarith [Real.add_one_le_exp ζ]
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  -- the witness
  obtain ⟨isNorm, x, χ, hJW⟩ : ∃ isNorm x χ, JointWitness (gB (h.dR ω (i + 1)) ((h.rs ω).Δ S))
      ((h.rs ω).supp S) (h.nb M ω S) (Real.exp ζ) θ T isNorm x χ := by
    refine joint_witness_of_fail' (H := h.Href ω i (h.R.ret (i + 1))) _ hst.1 hst.2.2.2.1
      hst.2.2.2.2 hst.2.2.1 hZ4
      (fun x z => (le_max_right _ _).trans ((le_max_right _ _).trans (hcap x x z))) (fun x => ?_)
      hrg hoffs (by rw [hβ]; exact r1) (by rw [hβ]; exact r2) (fwit_resid_real hres S)
      (fun x z hxz => fwit_resid_supp hres S hxz) (fwit_opNorm hΔn) hF hFA hFZ hAZ hθ0 hT0 ?_ ?_
      (fun hpass => hfail fun x => by rw [htN]; exact hpass x)
    · have h1 : ‖(h.dR ω (i + 1)).ν x‖ + 1 / ((h.dR ω (i + 1)).ν x).im ≤ Real.exp ζ :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (hcap x x x))
      rw [inv_le_comm₀ (Real.exp_pos _) (hst.2.2.2.1.2.2 x), ← one_div]
      linarith [norm_nonneg ((h.dR ω (i + 1)).ν x)]
    · calc 4 * Real.exp ζ ^ 3 ≤ Real.exp ζ * Real.exp ζ ^ 3 := by gcongr
        _ = Real.exp (4 * ζ) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add]
            congr 1
            push_cast
            ring
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    · rw [le_div_iff₀ (by norm_num)]
      calc Real.exp ζ * 2 ≤ Real.exp ζ * Real.exp 1 := by gcongr
        _ = Real.exp (ζ + 1) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  -- the path
  have hu : |h.u| ≤ 4 := ok.energy.2.trans (by change 4 - lo.κ / 2 ≤ 4; linarith)
  have hKY : h.K M * h.Y = h.mass M := div_mul_cancel₀ _ hY.ne'
  obtain ⟨p, p1, p2, p3, p4⟩ := hpath h.L (h.Href ω i (h.R.ret (i + 1))) ((h.rs ω).Δ S)
    (h.dR ω (i + 1)) ((h.rs ω).supp S) (h.nb M ω S) (h.v ω (h.R.ret (i + 1))) h.u h.Y ζ θ T
    (termLen M) isNorm x χ hst (by rw [hβ, hm]) (fwit_resid_real hres S) hcap hu hY
    (by
      have h1 : Real.log lo.cq ≤ Real.log h.Y := Real.log_le_log hcq hYq
      linarith [neg_abs_le (Real.log lo.cq), abs_nonneg Cp])
    (by
      rw [hβ, div_mul_eq_mul_div, ← Real.exp_add, div_le_iff₀ hK, mul_comm h.Y, hKY]
      have h1 : Real.exp (-T + ζ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith)
    hθ0 hθ1 (by linarith) hζT (by linarith [le_abs_self Cp, abs_nonneg (Real.log lo.cq)])
    k1 k2 k4
    (fun z hz => by
      obtain ⟨y, hy, hzy⟩ := hz
      refine ⟨hv z, TrnHost.fwit_native_row ok hY.ne' hwarm (by omega) (by omega) hreach hS1 hy ?_⟩
      rw [hvT, transferSquares_torusDist_comm]
      refine le_trans ?_ (k3.trans s3)
      exact_mod_cast hzy)
    hJW
  refine ⟨isNorm, x, χ, hJW, p, p1, p2, fun j => ?_, fun j => k5.trans (p4 j)⟩
  obtain ⟨y, hy, hd⟩ := p3 j
  have hd' : (torusDist (p j) y : ℝ) ≤ 2 * termLen M := by exact_mod_cast hd
  exact TrnHost.fwit_mem_nb.2 ⟨y, hy, by linarith⟩

/-- A failed test at a round gives the witness (33.13) [low:I:9] at the exponent `τ_s` and a path
with `k_*` sites in the patch of modulus at least `2e^{−R_s}`. -/
theorem trn_witness' (lo : TrnLow) (hlo : lo.OK)
    : ForTrn' lo fun lo pr e M h => ∀ s, 1 ≤ s → s ≤ 500 →
    ∀ ω ∈ h.Base lo pr M, h.Prev lo pr e M s ω → h.Arr lo pr e M s ω → h.Pre lo pr M s ω →
    ∀ S, h.Tst pr M ω (lvJ pr M + s) S →
      ¬ Tests h.R h.rs (lvθ pr M (lvJ pr M + s)) ω (lvJ pr M + s) S →
      ∃ (isNorm : Bool) (x : Site h.L) (χ : Site h.L → ℂ),
        JointWitness (gB (h.dR ω (lvJ pr M + s)) ((h.rs ω).Δ S)) ((h.rs ω).supp S) (h.nb M ω S)
          (Real.exp (logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) s)) (pr.c₃ * roundA M s)
          (roundTime pr.C₁ pr.Rs M s) isNorm x χ ∧
        ∃ p : Fin (termLen M) → Site h.L, IsShortPath p ∧ Function.Injective p ∧
          (∀ i, p i ∈ h.nb M ω S) ∧
          ∀ i, 2 * Real.exp (-roundRtest pr.c₃ pr.C₁ pr.Rs M s) ≤
            ‖jointWitnessVec (gB (h.dR ω (lvJ pr M + s)) ((h.rs ω).Δ S)) ((h.rs ω).supp S) χ
              (p i)‖ := by
  exact run_of_out hlo
    ((InLow.of_order (fwit_all lo hlo)).mono fun _ _ _ _ _ _ _ H => H _ rfl rfl rfl rfl)

end Anderson2D.Trans
