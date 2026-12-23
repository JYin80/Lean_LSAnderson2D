module

public import Anderson2D.Transmission.Params
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The scales of §39

The marking probability, the cutoffs, the reserved variance, the auxiliary side, the orders
and the time of the reverse flow, and the relations among them for large `M`.
-/

@[expose] public section

noncomputable section

namespace Anderson2D.Sampling

open Anderson2D.Transmission

/-! ### Scales, (37.1) and §39.1 -/

/-- `p_mark = σ = e^{-P}` of (37.1). -/
def markProb (M : ℝ) : ℝ := Real.exp (-transP M)

/-- The shift cutoff `A_* = M^{-620}` of (37.1). -/
def shiftCut (M : ℝ) : ℝ := M ^ (-(620 : ℝ))

/-- The total-displacement cutoff `d_* = M^{-1/20}` of (37.1). -/
def totalCut (M : ℝ) : ℝ := M ^ (-(1 / 20 : ℝ))

/-- The reserved variance `r = e^{-P/Λ}` of (37.1). -/
def reserveVar (M : ℝ) : ℝ := Real.exp (-(transP M / Real.log M))

/-- The side `L_* = P_* ⌈M⁴ e^{64P}/P_*⌉` of the auxiliary torus, §37.1. -/
def auxSide (M : ℝ) : ℕ :=
  candPeriod M * ⌈M ^ (4 : ℝ) * Real.exp (64 * transP M) / candPeriod M⌉₊

/-- `J_* = ⌈30000 log M⌉`, §39.1.1. -/
def revOrder (M : ℝ) : ℕ := ⌈30000 * Real.log M⌉₊

/-- `k_* = 2J_* + 4`, §39.1.1. -/
def derivOrder (M : ℝ) : ℕ := 2 * revOrder M + 4

/-- `θ = (50000 log M)⁻¹`, §39.1.1. -/
def powerLoss (M : ℝ) : ℝ := (50000 * Real.log M)⁻¹

/-- `t = -log a`, `a = √(1 - M r)`, §39.1.2. -/
def revTime (M : ℝ) : ℝ := -Real.log (Real.sqrt (1 - M * reserveVar M))

/-! ### Estimates on the scales -/

/-- `Λ³ ≤ P` for large `Λ = log M`: `log M ≤ M^{1/50}` and `P = M^{1 - 5·10⁻⁹}`. -/
private theorem scales_log_cube {M : ℝ} (hM : 1 ≤ M) (hΛ : 0 ≤ Real.log M)
    (h : Real.log M ≤ M ^ (1 / 50 : ℝ)) : Real.log M ^ 3 ≤ transP M := by
  have hM0 : 0 < M := by linarith
  calc Real.log M ^ 3 ≤ (M ^ (1 / 50 : ℝ)) ^ 3 := pow_le_pow_left₀ hΛ h 3
    _ = M ^ (3 / 50 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
    _ ≤ M ^ (1 - 5 / 10 ^ 9 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
    _ = transP M := (transP_eq_rpow hM0).symm

/-- `65 P ≤ M²`, from `P = M^{1 - 5·10⁻⁹}` and `M ≥ 65`. -/
private theorem scales_sq_ge {M : ℝ} (hM : 2000 ≤ M) : 65 * transP M ≤ M ^ (2 : ℝ) := by
  have hM0 : 0 < M := by linarith
  have h1 : M ≤ M ^ (1 + 5 / 10 ^ 9 : ℝ) :=
    calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
      _ ≤ M ^ (1 + 5 / 10 ^ 9 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : M ^ (2 : ℝ) = transP M * M ^ (1 + 5 / 10 ^ 9 : ℝ) := by
    rw [transP_eq_rpow hM0, ← Real.rpow_add hM0]; norm_num
  have h3 : 0 < transP M := by
    rw [transP_eq_rpow hM0]; exact Real.rpow_pos_of_pos hM0 _
  have h4 : (65 : ℝ) ≤ M ^ (1 + 5 / 10 ^ 9 : ℝ) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 h3.le
  rw [h2]; linarith

/-- The cell side satisfies `1 ≤ L_c`. -/
private theorem scales_cellSide_pos {M : ℝ} (hM : 0 < M) : 1 ≤ cellSide M :=
  Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM _)

/-- The cell side satisfies `L_c ≤ 2 M^{1/5}` for `M ≥ 1`, (37.1) [ph:scales]. -/
private theorem scales_cellSide_le {M : ℝ} (hM : 1 ≤ M) :
    (cellSide M : ℝ) ≤ 2 * M ^ (1 / 5 : ℝ) := by
  have h1 : 1 ≤ M ^ (1 / 5 : ℝ) := Real.one_le_rpow hM (by norm_num)
  have h2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ M ^ (1 / 5 : ℝ))
  unfold cellSide
  linarith

/-- `1000 L_c ≤ M⁴` for `M ≥ 2000`. -/
private theorem scales_cellSide_mul_le {M : ℝ} (hM : 2000 ≤ M) :
    1000 * (cellSide M : ℝ) ≤ M ^ (4 : ℝ) := by
  have hM0 : 0 < M := by linarith
  have h1 := scales_cellSide_le (by linarith : 1 ≤ M)
  have h2 : M ≤ M ^ (19 / 5 : ℝ) :=
    calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
      _ ≤ M ^ (19 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h3 : M ^ (4 : ℝ) = M ^ (1 / 5 : ℝ) * M ^ (19 / 5 : ℝ) := by
    rw [← Real.rpow_add hM0]; norm_num
  have h4 : 0 < M ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hM0 _
  rw [h3]
  nlinarith

/-- The candidate period is positive. -/
private theorem scales_candPeriod_pos {M : ℝ} (hM : 0 < M) : (0 : ℝ) < candPeriod M := by
  have h : (1 : ℝ) ≤ cellSide M := by exact_mod_cast scales_cellSide_pos hM
  unfold candPeriod
  push_cast
  linarith

/-- `M⁴ e^{64P} ≤ L_*`, the lower bound of (37.1) [ph:scales]. -/
private theorem scales_auxSide_ge {M : ℝ} (hM : 0 < M) :
    M ^ (4 : ℝ) * Real.exp (64 * transP M) ≤ (auxSide M : ℝ) := by
  have hc := scales_candPeriod_pos hM
  have h := Nat.le_ceil (M ^ (4 : ℝ) * Real.exp (64 * transP M) / candPeriod M)
  unfold auxSide
  rw [Nat.cast_mul]
  calc M ^ (4 : ℝ) * Real.exp (64 * transP M)
      = candPeriod M * (M ^ (4 : ℝ) * Real.exp (64 * transP M) / candPeriod M) := by
        field_simp
    _ ≤ candPeriod M * ⌈M ^ (4 : ℝ) * Real.exp (64 * transP M) / candPeriod M⌉₊ :=
        mul_le_mul_of_nonneg_left h hc.le

/-- `L_* ≤ e^{1 + 4 log M + 64 P}` for `M ≥ 2000`, from `L_* < M⁴ e^{64P} + P_*` and
`P_* ≤ M⁴`. -/
private theorem scales_auxSide_le {M : ℝ} (hM : 2000 ≤ M) :
    (auxSide M : ℝ) ≤ Real.exp (1 + 4 * Real.log M + 64 * transP M) := by
  have hM0 : 0 < M := by linarith
  have hc := scales_candPeriod_pos hM0
  have hcM : (candPeriod M : ℝ) ≤ M ^ (4 : ℝ) := by
    have h1 : (1 : ℝ) ≤ cellSide M := by exact_mod_cast scales_cellSide_pos hM0
    have h2 := scales_cellSide_mul_le hM
    unfold candPeriod
    push_cast
    linarith
  have hz : M ^ (4 : ℝ) * Real.exp (64 * transP M) =
      Real.exp (4 * Real.log M + 64 * transP M) := by
    rw [Real.rpow_def_of_pos hM0, ← Real.exp_add]
    congr 1
    ring
  have hexp : (1 : ℝ) ≤ Real.exp (64 * transP M) := by
    apply Real.one_le_exp
    have := scales_sq_ge hM
    have h3 : 0 < transP M := by
      rw [transP_eq_rpow hM0]; exact Real.rpow_pos_of_pos hM0 _
    linarith
  have hM4 : 0 < M ^ (4 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have hzpos : 0 < M ^ (4 : ℝ) * Real.exp (64 * transP M) := by positivity
  have hceil := Nat.ceil_lt_add_one
    (div_nonneg hzpos.le hc.le : 0 ≤ M ^ (4 : ℝ) * Real.exp (64 * transP M) / candPeriod M)
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsum : Real.exp (1 + 4 * Real.log M + 64 * transP M) =
      Real.exp 1 * (M ^ (4 : ℝ) * Real.exp (64 * transP M)) := by
    rw [hz, ← Real.exp_add]; congr 1; ring
  unfold auxSide
  rw [Nat.cast_mul, hsum]
  calc (candPeriod M : ℝ) *
        (⌈M ^ (4 : ℝ) * Real.exp (64 * transP M) / candPeriod M⌉₊ : ℕ)
      ≤ candPeriod M * (M ^ (4 : ℝ) * Real.exp (64 * transP M) / candPeriod M + 1) :=
        mul_le_mul_of_nonneg_left hceil.le hc.le
    _ = M ^ (4 : ℝ) * Real.exp (64 * transP M) + candPeriod M := by field_simp
    _ ≤ 2 * (M ^ (4 : ℝ) * Real.exp (64 * transP M)) := by nlinarith
    _ ≤ Real.exp 1 * (M ^ (4 : ℝ) * Real.exp (64 * transP M)) :=
        mul_le_mul_of_nonneg_right h2e hzpos.le

/-- `M r ≤ e^{-(39/40) P/Λ}` once `40 Λ ≤ P/Λ`, with `r = e^{-P/Λ}` of (37.1) [ph:scales]. -/
private theorem scales_reserve_le {M : ℝ} (hM : 0 < M)
    (hQ : 40 * Real.log M ≤ transP M / Real.log M) :
    M * reserveVar M ≤ Real.exp (-(39 / 40) * (transP M / Real.log M)) := by
  unfold reserveVar
  have h1 : M * Real.exp (-(transP M / Real.log M)) =
      Real.exp (Real.log M + -(transP M / Real.log M)) := by
    rw [Real.exp_add, Real.exp_log hM]
  rw [h1]
  exact Real.exp_le_exp.2 (by linarith)

/-- `e^{-(39/40) y} ≤ 1/2` for `y ≥ 2`. -/
private theorem scales_exp_neg_le_half {y : ℝ} (hy : 2 ≤ y) :
    Real.exp (-(39 / 40) * y) ≤ 1 / 2 := by
  have h0 : -(39 / 40) * y = -(39 / 40 * y) := by ring
  rw [h0, Real.exp_neg]
  have h : (2 : ℝ) ≤ Real.exp (39 / 40 * y) := by
    linarith [Real.add_one_le_exp (39 / 40 * y)]
  calc (Real.exp (39 / 40 * y))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h
    _ = 1 / 2 := by norm_num

/-- For `0 < x ≤ 1/2`, `t = -log √(1 - x)` satisfies `0 < t ≤ x`, §39.1.2 [step:Law4]. -/
private theorem scales_revTime_bounds {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    0 < -Real.log (Real.sqrt (1 - x)) ∧ -Real.log (Real.sqrt (1 - x)) ≤ x := by
  have h1 : 0 < 1 - x := by linarith
  rw [Real.log_sqrt h1.le]
  have h2 : Real.log (1 - x) < 0 := Real.log_neg h1 (by linarith)
  refine ⟨by linarith, ?_⟩
  have h3 : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.2 h1)
  rw [Real.log_inv] at h3
  have h4 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_eq_one_div, div_le_iff₀ h1]
    nlinarith [mul_nonneg hx0.le (by linarith : 0 ≤ 1 - 2 * x)]
  linarith

/-- The truncation term of §39.1.2 [step:Law4]: if `0 < t ≤ e^{-(39/40) P/Λ}`, `30000 Λ ≤ n`
and `ε ≤ 1/10`, then `t^n / n! · e^{εP} ≤ e^{-20000 P}`. -/
private theorem scales_trunc_aux {t P Λ ε : ℝ} {n : ℕ} (ht : 0 < t)
    (htQ : t ≤ Real.exp (-(39 / 40) * (P / Λ))) (hΛ : 0 < Λ) (hP : 0 ≤ P)
    (hn : 30000 * Λ ≤ n) (hε : ε ≤ 1 / 10) :
    t ^ n / (n.factorial : ℝ) * Real.exp (ε * P) ≤ Real.exp (-(20000 * P)) := by
  have hq : 0 ≤ P / Λ := div_nonneg hP hΛ.le
  have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h1 : t ^ n / (n.factorial : ℝ) ≤ t ^ n := div_le_self (pow_pos ht n).le hfac
  have h2 : t ^ n ≤ Real.exp (-(39 / 40) * (P / Λ)) ^ n := pow_le_pow_left₀ ht.le htQ n
  have h3 : Real.exp (-(39 / 40) * (P / Λ)) ^ n = Real.exp (n * (-(39 / 40) * (P / Λ))) :=
    (Real.exp_natCast_mul n _).symm
  have h4 : 30000 * Λ * (P / Λ) = 30000 * P := by field_simp
  have h5 : 30000 * Λ * (P / Λ) ≤ n * (P / Λ) := mul_le_mul_of_nonneg_right hn hq
  have h6 : Real.exp (ε * P) ≥ 0 := (Real.exp_pos _).le
  calc t ^ n / (n.factorial : ℝ) * Real.exp (ε * P)
      ≤ Real.exp (n * (-(39 / 40) * (P / Λ))) * Real.exp (ε * P) := by
        apply mul_le_mul _ le_rfl h6 (Real.exp_pos _).le
        rw [← h3]; exact h1.trans h2
    _ = Real.exp (n * (-(39 / 40) * (P / Λ)) + ε * P) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(20000 * P)) := by
        apply Real.exp_le_exp.2
        nlinarith

/-- The negative-set term of §39.1.2 [step:Law4]: if `0 < t ≤ e^{-(39/40) P/Λ}`, `t ≤ 1/2`,
`20 ≤ P/Λ` and `ε ≤ 1/10`, then `(t e^t e^{εP/Λ})^{50000 Λ} ≤ e^{-40000 P}`. -/
private theorem scales_neg_aux {t P Λ ε : ℝ} (ht : 0 < t)
    (htQ : t ≤ Real.exp (-(39 / 40) * (P / Λ))) (ht2 : t ≤ 1 / 2) (hΛ : 0 < Λ)
    (hQ : 20 ≤ P / Λ) (hε : ε ≤ 1 / 10) :
    (t * Real.exp t * Real.exp (ε * P / Λ)) ^ (50000 * Λ) ≤ Real.exp (-(40000 * P)) := by
  have hεQ : ε * P / Λ ≤ 1 / 10 * (P / Λ) := by
    have hP : 0 ≤ P := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 20) hΛ.le
      have h' : 20 * Λ ≤ P / Λ * Λ := mul_le_mul_of_nonneg_right hQ hΛ.le
      rw [div_mul_cancel₀ _ hΛ.ne'] at h'
      linarith
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hε (div_nonneg hP hΛ.le)
  have hbase : t * Real.exp t * Real.exp (ε * P / Λ) ≤ Real.exp (-(4 / 5) * (P / Λ)) := by
    have h1 : Real.exp t ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 ht2
    have h2 : Real.exp (ε * P / Λ) ≤ Real.exp (1 / 10 * (P / Λ)) := Real.exp_le_exp.2 hεQ
    calc t * Real.exp t * Real.exp (ε * P / Λ)
        ≤ Real.exp (-(39 / 40) * (P / Λ)) * Real.exp (1 / 2) *
            Real.exp (1 / 10 * (P / Λ)) := by
          apply mul_le_mul (mul_le_mul htQ h1 (Real.exp_pos _).le (Real.exp_pos _).le) h2
            (Real.exp_pos _).le (by positivity)
      _ = Real.exp (-(39 / 40) * (P / Λ) + 1 / 2 + 1 / 10 * (P / Λ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(4 / 5) * (P / Λ)) := Real.exp_le_exp.2 (by linarith)
  have hy : 0 ≤ 50000 * Λ := by linarith
  calc (t * Real.exp t * Real.exp (ε * P / Λ)) ^ (50000 * Λ)
      ≤ Real.exp (-(4 / 5) * (P / Λ)) ^ (50000 * Λ) :=
        Real.rpow_le_rpow (by positivity) hbase hy
    _ = Real.exp (-(4 / 5) * (P / Λ) * (50000 * Λ)) := (Real.exp_mul _ _).symm
    _ = Real.exp (-(40000 * P)) := by
        congr 1
        field_simp
        ring

/-- The cell loss of (39.1) [eq:SV6]: `C L_c² (Λ + L_c^{1/10}) ≤ εP/Λ`, once `M ≥ 2000`,
`Λ ≤ M^{1/50}` and `12 C/ε ≤ M^{1/4}`. -/
private theorem scales_loss {M C ε : ℝ} (hM : 2000 ≤ M) (hC : 0 < C) (hε : 0 < ε)
    (hΛ : 0 < Real.log M) (hΛs : Real.log M ≤ M ^ (1 / 50 : ℝ))
    (hK : 12 * C / ε ≤ M ^ (1 / 4 : ℝ)) :
    C * (cellSide M : ℝ) ^ 2 * (Real.log M + (cellSide M : ℝ) ^ (1 / 10 : ℝ)) ≤
      ε * transP M / Real.log M := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hs : 0 < M ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have hL1 : (1 : ℝ) ≤ cellSide M := by exact_mod_cast scales_cellSide_pos hM0
  have hL2 := scales_cellSide_le hM1
  have hLr : (cellSide M : ℝ) ^ (1 / 10 : ℝ) ≤ cellSide M :=
    calc (cellSide M : ℝ) ^ (1 / 10 : ℝ) ≤ (cellSide M : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = cellSide M := Real.rpow_one _
  have hΛ5 : Real.log M ≤ M ^ (1 / 5 : ℝ) :=
    hΛs.trans (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num))
  have hsum : Real.log M + (cellSide M : ℝ) ^ (1 / 10 : ℝ) ≤ 3 * M ^ (1 / 5 : ℝ) := by
    linarith
  have hLsq : (cellSide M : ℝ) ^ 2 ≤ (2 * M ^ (1 / 5 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hL2 2
  have hnn : 0 ≤ Real.log M + (cellSide M : ℝ) ^ (1 / 10 : ℝ) := by positivity
  have hLHS : C * (cellSide M : ℝ) ^ 2 * (Real.log M + (cellSide M : ℝ) ^ (1 / 10 : ℝ)) ≤
      12 * C * (M ^ (1 / 5 : ℝ)) ^ 3 := by
    calc C * (cellSide M : ℝ) ^ 2 * (Real.log M + (cellSide M : ℝ) ^ (1 / 10 : ℝ))
        ≤ C * (2 * M ^ (1 / 5 : ℝ)) ^ 2 * (3 * M ^ (1 / 5 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLsq hC.le) hsum hnn (by positivity)
      _ = 12 * C * (M ^ (1 / 5 : ℝ)) ^ 3 := by ring
  have hP : M ^ (31 / 50 : ℝ) * M ^ (1 / 4 : ℝ) ≤ transP M := by
    rw [← Real.rpow_add hM0, transP_eq_rpow hM0]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hprod : (M ^ (1 / 5 : ℝ)) ^ 3 * M ^ (1 / 50 : ℝ) = M ^ (31 / 50 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le, ← Real.rpow_add hM0]; norm_num
  have hs50 : 0 < M ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have hs31 : 0 < M ^ (31 / 50 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have hK' : 12 * C ≤ M ^ (1 / 4 : ℝ) * ε := (div_le_iff₀ hε).1 hK
  have hP0 : 0 ≤ ε * transP M := by
    have := hP.trans' (by positivity : 0 ≤ M ^ (31 / 50 : ℝ) * M ^ (1 / 4 : ℝ))
    positivity
  calc C * (cellSide M : ℝ) ^ 2 * (Real.log M + (cellSide M : ℝ) ^ (1 / 10 : ℝ))
      ≤ 12 * C * (M ^ (1 / 5 : ℝ)) ^ 3 := hLHS
    _ = 12 * C * M ^ (31 / 50 : ℝ) / M ^ (1 / 50 : ℝ) := by
        rw [← hprod]; field_simp
    _ ≤ ε * (M ^ (31 / 50 : ℝ) * M ^ (1 / 4 : ℝ)) / M ^ (1 / 50 : ℝ) := by
        apply div_le_div_of_nonneg_right _ hs50.le
        have := mul_le_mul_of_nonneg_right hK' hs31.le
        nlinarith
    _ ≤ ε * transP M / M ^ (1 / 50 : ℝ) := by gcongr
    _ ≤ ε * transP M / Real.log M := div_le_div_of_nonneg_left hP0 hΛ hΛs

/-- The scale relations used in §39 hold for large `M`, in the form of the standing bounds
`M ≥ 2000`, `Λ ≥ 40`, `Λ ≤ M^{1/50}` and `12 C/ε ≤ M^{1/4}`. -/
private theorem scales_core {M C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hM : 2000 ≤ M) (hΛ : 40 ≤ Real.log M) (hΛs : Real.log M ≤ M ^ (1 / 50 : ℝ))
    (hK : 12 * C / ε ≤ M ^ (1 / 4 : ℝ)) :
    markProb M ≤ shiftCut M ∧ M * reserveVar M ≤ 1 / 2 ∧ 0 < revTime M ∧
      revTime M ≤ M * reserveVar M ∧ 1000 * cellSide M ≤ auxSide M ∧
      candPeriod M ∣ auxSide M ∧ Real.log (auxSide M) ≤ M ^ (2 : ℝ) ∧
      (auxSide M : ℝ) ^ 2 * Real.exp (-(10000 * transP M)) ≤
        etaF M ^ 15 * Real.exp (-transP M) ∧
      C * (cellSide M : ℝ) ^ 2 * (Real.log M + (cellSide M : ℝ) ^ (1 / 10 : ℝ)) ≤
        ε * transP M / Real.log M ∧
      revTime M ^ (revOrder M + 1) / ((revOrder M + 1).factorial : ℝ) *
          Real.exp (ε * transP M) ≤ Real.exp (-(20000 * transP M)) ∧
      (revTime M * Real.exp (revTime M) * Real.exp (ε * transP M / Real.log M)) ^
          (powerLoss M)⁻¹ ≤ Real.exp (-(40000 * transP M)) := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hP3 : Real.log M ^ 3 ≤ transP M := scales_log_cube hM1 hΛ0.le hΛs
  have hP0 : 0 < transP M := lt_of_lt_of_le (pow_pos hΛ0 3) hP3
  have hP1 : 40 * Real.log M * Real.log M ≤ transP M := by
    nlinarith [mul_le_mul_of_nonneg_right hΛ (sq_nonneg (Real.log M))]
  have hQ : 40 * Real.log M ≤ transP M / Real.log M := by
    rw [le_div_iff₀ hΛ0]; exact hP1
  have hQ20 : 20 ≤ transP M / Real.log M := by linarith
  have hP620 : 620 * Real.log M ≤ transP M := by
    nlinarith [mul_le_mul_of_nonneg_left hΛ hΛ0.le]
  have hxle := scales_reserve_le hM0 hQ
  have hx0 : 0 < M * reserveVar M := by unfold reserveVar; positivity
  have hx12 : M * reserveVar M ≤ 1 / 2 :=
    hxle.trans (scales_exp_neg_le_half (by linarith))
  have ht : 0 < revTime M ∧ revTime M ≤ M * reserveVar M := scales_revTime_bounds hx0 hx12
  have htQ : revTime M ≤ Real.exp (-(39 / 40) * (transP M / Real.log M)) := ht.2.trans hxle
  have hgeA := scales_auxSide_ge hM0
  have hleA := scales_auxSide_le hM
  have hAnn : (0 : ℝ) ≤ auxSide M := Nat.cast_nonneg _
  have hz1 : M ^ (4 : ℝ) ≤ M ^ (4 : ℝ) * Real.exp (64 * transP M) := by
    have : (1 : ℝ) ≤ Real.exp (64 * transP M) := Real.one_le_exp (by linarith)
    have h4 : 0 < M ^ (4 : ℝ) := Real.rpow_pos_of_pos hM0 _
    nlinarith
  refine ⟨?_, hx12, ht.1, ht.2, ?_, ⟨_, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- `σ ≤ A_*`
    unfold markProb shiftCut
    rw [Real.rpow_def_of_pos hM0]
    exact Real.exp_le_exp.2 (by linarith)
  · -- `L_* ≥ 1000 L_c`
    have h : (1000 * cellSide M : ℝ) ≤ (auxSide M : ℝ) :=
      calc (1000 * cellSide M : ℝ) ≤ M ^ (4 : ℝ) := scales_cellSide_mul_le hM
        _ ≤ _ := hz1
        _ ≤ _ := hgeA
    exact_mod_cast h
  · -- `log L_* ≤ M²`
    have hApos : 0 < (auxSide M : ℝ) :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < M ^ (4 : ℝ) * Real.exp (64 * transP M)) hgeA
    calc Real.log (auxSide M) ≤ Real.log (Real.exp (1 + 4 * Real.log M + 64 * transP M)) :=
          Real.log_le_log hApos hleA
      _ = 1 + 4 * Real.log M + 64 * transP M := Real.log_exp _
      _ ≤ 65 * transP M := by linarith
      _ ≤ M ^ (2 : ℝ) := scales_sq_ge hM
  · -- `V_* e^{-10000P} ≤ η_f^{15} e^{-P}`
    have h1 : (auxSide M : ℝ) ^ 2 ≤ Real.exp (1 + 4 * Real.log M + 64 * transP M) ^ 2 :=
      pow_le_pow_left₀ hAnn hleA 2
    have h2 : Real.exp (1 + 4 * Real.log M + 64 * transP M) ^ 2 =
        Real.exp (2 * (1 + 4 * Real.log M + 64 * transP M)) := by
      rw [← Real.exp_natCast_mul]; norm_num
    have h3 : etaF M ^ 15 * Real.exp (-transP M) =
        Real.exp (15 * (-128 * transP M) + -transP M) := by
      unfold etaF
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
    rw [h3]
    calc (auxSide M : ℝ) ^ 2 * Real.exp (-(10000 * transP M))
        ≤ Real.exp (2 * (1 + 4 * Real.log M + 64 * transP M)) *
            Real.exp (-(10000 * transP M)) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (2 * (1 + 4 * Real.log M + 64 * transP M) + -(10000 * transP M)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (15 * (-128 * transP M) + -transP M) :=
          Real.exp_le_exp.2 (by linarith)
  · exact scales_loss hM hC hε hΛ0 hΛs hK
  · -- truncation
    apply scales_trunc_aux ht.1 htQ hΛ0 hP0.le _ hε1
    unfold revOrder
    push_cast
    linarith [Nat.le_ceil (30000 * Real.log M)]
  · -- negative set
    have hinv : (powerLoss M)⁻¹ = 50000 * Real.log M := by
      unfold powerLoss; rw [inv_inv]
    rw [hinv]
    exact scales_neg_aux ht.1 htQ (ht.2.trans hx12) hΛ0 hQ20 hε1

/-- The nonnegative part of `log` below `M^{1/50}`: for large `M`, `log M ≤ M^{1/50}`. -/
private theorem scales_log_le_eventually :
    ∀ᶠ M : ℝ in Filter.atTop, Real.log M ≤ M ^ (1 / 50 : ℝ) := by
  filter_upwards [(isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 50)).def one_pos,
    Filter.eventually_gt_atTop (0 : ℝ)] with M h hM
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hM _), one_mul] at h
  exact le_trans (le_abs_self _) h

/-- The scale relations used in §39 hold for large `M`: `σ ≤ A_*`, `t ≤ M r ≤ 1/2`,
`P_* ∣ L_*`, `L_* ≥ 1000 L_c`, `log L_* ≤ M²`, `V_* e^{-10000P} ≤ η_f^{15} e^{-P}`, the loss
(39.1) against `εP/log M`, the truncation error `e^{-20000P}` and the negative-set
bound `H^{1/θ} ≤ e^{-40000P}` of §39.1.2. -/
theorem scales_eventually (C : ℝ) (hC : 0 < C) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 10 → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
      markProb M ≤ shiftCut M ∧ M * reserveVar M ≤ 1 / 2 ∧ 0 < revTime M ∧
      revTime M ≤ M * reserveVar M ∧ 1000 * cellSide M ≤ auxSide M ∧
      candPeriod M ∣ auxSide M ∧ Real.log (auxSide M) ≤ M ^ (2 : ℝ) ∧
      (auxSide M : ℝ) ^ 2 * Real.exp (-(10000 * transP M)) ≤
        etaF M ^ 15 * Real.exp (-transP M) ∧
      C * (cellSide M : ℝ) ^ 2 * (Real.log M + (cellSide M : ℝ) ^ (1 / 10 : ℝ)) ≤
        ε * transP M / Real.log M ∧
      revTime M ^ (revOrder M + 1) / ((revOrder M + 1).factorial : ℝ) *
          Real.exp (ε * transP M) ≤ Real.exp (-(20000 * transP M)) ∧
      (revTime M * Real.exp (revTime M) * Real.exp (ε * transP M / Real.log M)) ^
          (powerLoss M)⁻¹ ≤ Real.exp (-(40000 * transP M)) := by
  intro ε hε hε1
  have hev : ∀ᶠ M : ℝ in Filter.atTop, 2000 ≤ M ∧ 40 ≤ Real.log M ∧
      Real.log M ≤ M ^ (1 / 50 : ℝ) ∧ 12 * C / ε ≤ M ^ (1 / 4 : ℝ) :=
    (Filter.eventually_ge_atTop (2000 : ℝ)).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop (40 : ℝ)).and
        (scales_log_le_eventually.and
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop
            (12 * C / ε))))
  obtain ⟨M₀, h⟩ := Filter.eventually_atTop.1 hev
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h M hM
  exact scales_core hC hε hε1 h1 h2 h3 h4

end Anderson2D.Sampling
