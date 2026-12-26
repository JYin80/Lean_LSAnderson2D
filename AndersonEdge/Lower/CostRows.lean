module

public import AndersonEdge.Lower.Levels
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

/-!
# The margins of the sequence of returns (§§31.1–31.4)

The rows (31.5) [eq:R5], the coefficients of (31.8) [eq:R8], the last line of (31.11) [eq:R11] and
the numbers of (31.13) [eq:R13], (31.14) [eq:R14].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Lower

/-- The coefficients of (31.8) [eq:R8]: of `B(S)` and of `F_r(S)`. -/
structure EdgeRows (u η : ℝ) (q : ℕ) : Prop where
  /-- `∑_ℓ T_{ℓ+1}/(δU_ℓ) + ∑_{s<500} t_{s+1}/W_s = o(1)`. -/
  sums : Real.log u ^ q * ((∑ n ∈ Finset.Icc 1 numOrd, nextScale u n / (dropFrac u * ordCut u n)) +
    ∑ s ∈ Finset.Ico 1 numLate, lateScale u (s + 1) / lateCut u s) ≤ η
  /-- `max_ℓ T_{ℓ+1} log(2 + T_ℓ)/T_ℓ² = o(1)`. -/
  maxima : ∀ n, 1 ≤ n → n ≤ numOrd →
    Real.log u ^ q * (nextScale u n * Real.log (2 + ordScale u n)) ≤ η * ordScale u n ^ 2

/-- The rows of (31.11) [eq:R11] and (31.12) [eq:R12]. -/
structure LossRows (u η : ℝ) (q : ℕ) : Prop where
  /-- If a level can restore a vertex, that is `H_act ≤ U_ℓ`, then `U_ℓ log(2 + T_ℓ)/T_ℓ² ≤ (log
  u)D^{−1.4+0.00024}`. -/
  level : ∀ n, 1 ≤ n → n ≤ numOrd → actFloor u ≤ ordCut u n →
    ordCut u n * Real.log (2 + ordScale u n) ≤
      Real.log u * scaleD u ^ (-(139976 / 100000) : ℝ) * ordScale u n ^ 2
  /-- `u(log u)^qD^{−1.4+0.00024} = o(uD^{−1.2})`. -/
  total : Real.log u ^ q * (u * scaleD u ^ (-(139976 / 100000) : ℝ)) ≤
    η * (u * scaleD u ^ (-(12 / 10) : ℝ))
  /-- `T = o(T_H²/log(2 + T_H))`, so that no part is eligible at the last ordinary level. -/
  top : Real.log u ^ q * (u * Real.log (2 + ordScale u numOrd)) ≤ η * ordScale u numOrd ^ 2

/-- The numbers of (31.13) [eq:R13] and the sum (31.14) [eq:R14]. -/
structure PrevRows (u η : ℝ) (q : ℕ) : Prop where
  /-- `W₁/(δU_H) = (log u)²D^{0.00002}`. -/
  first : lateCut u 1 / (dropFrac u * ordCut u numOrd) =
    Real.log u ^ 2 * scaleD u ^ (2 / 100000 : ℝ)
  /-- `W_s/W_{s−1} = D^{0.00006}`. -/
  middle : ∀ s, 1 ≤ s → lateCut u (s + 1) / lateCut u s = scaleD u ^ (6 / 100000 : ℝ)
  /-- `u/W₄₉₉ = D^{0.00998}`. -/
  final : u / lateCut u (numLate - 1) = scaleD u ^ (998 / 100000 : ℝ)
  /-- The three products with `a_s`, summed over the rounds. -/
  sum : Real.log u ^ q * (Real.log u ^ 2 * scaleD u ^ (2 / 100000 : ℝ) * lateSlope u 1 +
    (∑ s ∈ Finset.Ico 2 numLate, scaleD u ^ (6 / 100000 : ℝ) * lateSlope u s) +
      scaleD u ^ (998 / 100000 : ℝ) * lateSlope u numLate) ≤ η

/-! ### The scales as powers of `u` -/

/-- A power of `D` is a power of `u`. -/
private theorem costRows_scaleD_rpow {u : ℝ} (hu : 0 < u) (e : ℝ) :
    scaleD u ^ e = u ^ (e / 10000) := by
  unfold scaleD
  rw [← Real.rpow_mul hu.le]
  congr 1; ring

/-- `uD^e` is a power of `u`. -/
private theorem costRows_mul_scaleD_rpow {u : ℝ} (hu : 0 < u) (e : ℝ) :
    u * scaleD u ^ e = u ^ (1 + e / 10000) := by
  rw [costRows_scaleD_rpow hu, Real.rpow_add hu, Real.rpow_one]

/-- `T_ℓ` is a power of `u`. -/
private theorem costRows_ordScale_eq {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ordScale u n = u ^ levels_exp n :=
  costRows_scaleD_rpow hu _

/-- The value of `ρ`. -/
private theorem costRows_ordRate_val : ordRate = 99986600 / 10 ^ 12 := by unfold ordRate; norm_num

/-- The exponent of `T_H`. -/
private theorem costRows_exp_top : levels_exp numOrd = 1 - 4 / 1000000 := by
  unfold levels_exp ordRate numOrd; push_cast; norm_num

/-- The exponent of `T₁`. -/
private theorem costRows_exp_one : levels_exp 1 = 13 / 100000 := by unfold levels_exp; norm_num

/-- The exponent grows by `ρ/10000` at each ordinary level. -/
private theorem costRows_exp_succ (n : ℕ) :
    levels_exp (n + 1) = levels_exp n + ordRate / 10000 := by
  unfold levels_exp; push_cast; ring

/-- The exponents of the ordinary scales increase. -/
private theorem costRows_exp_mono {m n : ℕ} (h : m ≤ n) : levels_exp m ≤ levels_exp n := by
  unfold levels_exp
  have h1 : (m : ℝ) ≤ n := by exact_mod_cast h
  have h2 : 0 < ordRate := by rw [costRows_ordRate_val]; norm_num
  have := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 1) h2.le
  linarith

/-- The exponent of `T_ℓ` is at least the one of `T₁`. -/
private theorem costRows_exp_ge {n : ℕ} (hn : 1 ≤ n) : 13 / 100000 ≤ levels_exp n := by
  rw [← costRows_exp_one]; exact costRows_exp_mono hn

/-- The exponent of `T_ℓ` is at most the one of `T_H`. -/
private theorem costRows_exp_le {n : ℕ} (hn : n ≤ numOrd) : levels_exp n ≤ 1 - 4 / 1000000 := by
  rw [← costRows_exp_top]; exact costRows_exp_mono hn

/-- `t_s` is a power of `u`. -/
private theorem costRows_lateScale_eq {u : ℝ} (hu : 0 < u) (s : ℕ) :
    lateScale u s = u ^ (1 - 4 / 1000000 + 6 / 10 ^ 9 * (s : ℝ)) := by
  unfold lateScale
  rw [costRows_ordScale_eq hu, costRows_exp_top, costRows_scaleD_rpow hu, ← Real.rpow_add hu]
  congr 1; ring

/-- `U_ℓ` is a power of `u`. -/
private theorem costRows_ordCut_eq {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ordCut u n = u ^ (levels_exp n + 12 / 10 ^ 9) := by
  unfold ordCut
  rw [costRows_ordScale_eq hu, costRows_scaleD_rpow hu, ← Real.rpow_add hu]
  congr 1; ring

/-- `W_s` is a power of `u`. -/
private theorem costRows_lateCut_eq {u : ℝ} (hu : 0 < u) (s : ℕ) :
    lateCut u s = u ^ (1 - 4 / 1000000 + 6 / 10 ^ 9 * (s : ℝ) + 8 / 10 ^ 9) := by
  unfold lateCut
  rw [costRows_lateScale_eq hu, costRows_scaleD_rpow hu, ← Real.rpow_add hu]
  congr 1; ring

/-- `a_s` is a power of `u`. -/
private theorem costRows_lateSlope_eq {u : ℝ} (hu : 0 < u) (s : ℕ) :
    lateSlope u s = u ^ (-(4 / 10 ^ 9 * (s : ℝ))) := by
  unfold lateSlope
  rw [costRows_scaleD_rpow hu]
  congr 1; ring

/-- `H_act` is a power of `u`. -/
private theorem costRows_actFloor_eq {u : ℝ} (hu : 0 < u) : actFloor u = u ^ (14 / 100000 : ℝ) := by
  unfold actFloor; rw [costRows_scaleD_rpow hu]; norm_num

/-- The scale that follows `T_ℓ` is a power of `u`. -/
private theorem costRows_nextScale_eq {u : ℝ} (hu : 0 < u) (n : ℕ) :
    nextScale u n = u ^ levels_nextExp n := by
  unfold nextScale levels_nextExp
  split_ifs with h
  · rw [costRows_ordScale_eq hu, costRows_exp_succ]
  · rw [costRows_lateScale_eq hu]; norm_num

/-- The exponent gap of consecutive times is at most `ρ/10000`. -/
private theorem costRows_nextExp_le {n : ℕ} (hn : n ≤ numOrd) :
    levels_nextExp n ≤ levels_exp n + 99986600 / 10 ^ 16 := by
  unfold levels_nextExp
  split_ifs with h
  · rw [costRows_ordRate_val]; norm_num
  · have : n = numOrd := by omega
    rw [this, costRows_exp_top]; norm_num

/-! ### The absorption of powers of `log u` -/

/-- One threshold serves all rows with the gap `10^{−11}`: for large `u`, powers of `log u` up to
`q + 2`, constants up to `10¹⁰` and the tolerance `η/10¹⁰` are absorbed. -/
theorem costRows_absorb_eventually {η : ℝ} (q : ℕ) (hη : 0 < η) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → levels_Absorb u (10 ^ 10) (η / 10 ^ 10) (q + 2) := by
  obtain ⟨u₁, h₁⟩ := log_pow_absorb (C := 10 ^ 10) (η := min (η / 10 ^ 10) 1) (g := 1 / 10 ^ 11)
    (q + 2) (by positivity) (by norm_num)
  refine ⟨max u₁ (Real.exp 1), fun u hu => ?_⟩
  have hu1 : Real.exp 1 ≤ u := le_trans (le_max_right _ _) hu
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu1
  have hl : 1 ≤ Real.log u := by rwa [Real.le_log_iff_exp_le hu0]
  refine ⟨hu0, hl, fun r hr C' hC' η' hη' a b hab => ?_⟩
  refine le_trans ?_ (le_trans (h₁ u (le_trans (le_max_left _ _) hu) a b hab) ?_)
  · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hu0.le _)
    exact mul_le_mul hC' (pow_le_pow_right₀ hl hr) (by positivity) (by norm_num)
  · exact mul_le_mul_of_nonneg_right hη' (Real.rpow_nonneg hu0.le _)

/-- The size is at least one when its logarithm is. -/
private theorem costRows_one_le_size {u : ℝ} (hu : 0 < u) (hl : 1 ≤ Real.log u) : 1 ≤ u := by
  rw [← Real.log_nonneg_iff hu]; linarith

/-- The absorption with the constant one and the tolerance `η/10¹⁰`. -/
private theorem costRows_absorb_fine {u η : ℝ} {Q : ℕ}
    (A : levels_Absorb u (10 ^ 10) (η / 10 ^ 10) Q)
    {r : ℕ} (hr : r ≤ Q) {a b : ℝ} (h : 1 / 10 ^ 11 ≤ b - a) :
    Real.log u ^ r * u ^ a ≤ η / 10 ^ 10 * u ^ b := by
  have := A.2.2 r hr 1 (by norm_num) _ (min_le_left _ _) a b h
  simpa using this

/-- The absorption with the constant one and the tolerance `η`. -/
private theorem costRows_absorb_one {u η : ℝ} {Q : ℕ} (hη : 0 < η)
    (A : levels_Absorb u (10 ^ 10) (η / 10 ^ 10) Q) {r : ℕ} (hr : r ≤ Q) {a b : ℝ}
    (h : 1 / 10 ^ 11 ≤ b - a) : Real.log u ^ r * u ^ a ≤ η * u ^ b := by
  have hu0 := A.1
  refine (costRows_absorb_fine A hr h).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu0.le _))
  linarith

/-- The absorption at a negative exponent. -/
private theorem costRows_absorb_neg {u η : ℝ} {Q : ℕ}
    (A : levels_Absorb u (10 ^ 10) (η / 10 ^ 10) Q)
    {r : ℕ} (hr : r ≤ Q) {a : ℝ} (h : a ≤ -(1 / 10 ^ 11)) :
    Real.log u ^ r * u ^ a ≤ η / 10 ^ 10 := by
  have := costRows_absorb_fine A hr (a := a) (b := 0) (by linarith)
  rwa [Real.rpow_zero, mul_one] at this

/-- `log(2 + T_ℓ) ≤ log u`. -/
private theorem costRows_log_ordScale_le {u η : ℝ} {Q : ℕ}
    (A : levels_Absorb u (10 ^ 10) (η / 10 ^ 10) Q) {n : ℕ} (hn : n ≤ numOrd) :
    Real.log (2 + ordScale u n) ≤ Real.log u := by
  obtain ⟨hu0, hl, A1⟩ := id A
  have hu1 := costRows_one_le_size hu0 hl
  have := A1 0 (by omega) 4 (by norm_num) 1 (min_le_right _ _) (1 - 4 / 1000000) 1 (by norm_num)
  rw [Real.rpow_one, pow_zero, mul_one, one_mul] at this
  have h1 : (1 : ℝ) ≤ u ^ (1 - 4 / 1000000 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
  have h2 : ordScale u n ≤ u ^ (1 - 4 / 1000000 : ℝ) := by
    rw [costRows_ordScale_eq hu0]; exact Real.rpow_le_rpow_of_exponent_le hu1 (costRows_exp_le hn)
  have h3 : 0 < ordScale u n := by rw [costRows_ordScale_eq hu0]; positivity
  exact Real.log_le_log (by linarith) (by linarith)

/-- `T_ℓ²` is a power of `u`. -/
private theorem costRows_ordScale_sq {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ordScale u n ^ 2 = u ^ (2 * levels_exp n) := by
  rw [costRows_ordScale_eq hu, ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu.le]
  congr 1; push_cast; ring

/-! ### The rows at a size where the absorption holds -/

/-- The two coefficients after (31.8) [eq:R8] at every size where the absorption holds. -/
theorem costRows_edge {u η : ℝ} {q : ℕ} (hη : 0 < η)
    (A : levels_Absorb u (10 ^ 10) (η / 10 ^ 10) (q + 2)) : EdgeRows u η q := by
  obtain ⟨hu0, hl, -⟩ := id A
  have hl0 : 0 < Real.log u := by linarith
  constructor
  · have e1 : ∀ n, nextScale u n / (dropFrac u * ordCut u n) =
        Real.log u ^ 2 * u ^ (levels_nextExp n - (levels_exp n + 12 / 10 ^ 9)) := fun n => by
      rw [costRows_nextScale_eq hu0, costRows_ordCut_eq hu0, dropFrac, Real.rpow_sub hu0]
      field_simp
    have e2 : ∀ s, lateScale u (s + 1) / lateCut u s = u ^ (-(2 / 10 ^ 9) : ℝ) := fun s => by
      rw [costRows_lateScale_eq hu0, costRows_lateCut_eq hu0, ← Real.rpow_sub hu0]
      congr 1; push_cast; ring
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have b1 : ∑ n ∈ Finset.Icc 1 numOrd,
        Real.log u ^ q * (nextScale u n / (dropFrac u * ordCut u n)) ≤
          ∑ _n ∈ Finset.Icc 1 numOrd, η / 10 ^ 10 := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [e1, ← mul_assoc, ← pow_add]
      apply costRows_absorb_neg A le_rfl
      have := costRows_nextExp_le (Finset.mem_Icc.1 hn).2
      norm_num at this ⊢; linarith
    have b2 : ∑ s ∈ Finset.Ico 1 numLate,
        Real.log u ^ q * (lateScale u (s + 1) / lateCut u s) ≤
          ∑ _s ∈ Finset.Ico 1 numLate, η / 10 ^ 10 := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [e2]
      exact costRows_absorb_neg A (by omega) (by norm_num)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at b1
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at b2
    norm_num [numOrd, numLate] at b1 b2 ⊢
    linarith
  · intro n h1 h2
    have hlog := costRows_log_ordScale_le A h2
    have h3 := costRows_nextExp_le h2
    have h4 := costRows_exp_ge h1
    calc Real.log u ^ q * (nextScale u n * Real.log (2 + ordScale u n))
        ≤ Real.log u ^ q * (nextScale u n * Real.log u) := by
          rw [costRows_nextScale_eq hu0]; gcongr
      _ = Real.log u ^ (q + 1) * u ^ levels_nextExp n := by rw [costRows_nextScale_eq hu0]; ring
      _ ≤ η * u ^ (2 * levels_exp n) :=
          costRows_absorb_one hη A (by omega) (by norm_num at h3 h4 ⊢; linarith)
      _ = _ := by rw [costRows_ordScale_sq hu0]

/-- The powers of `D` in (31.11) [eq:R11] and before (31.13) [eq:R13] at every size where the
absorption holds. -/
theorem costRows_loss {u η : ℝ} {q : ℕ} (hη : 0 < η)
    (A : levels_Absorb u (10 ^ 10) (η / 10 ^ 10) (q + 2)) : LossRows u η q := by
  obtain ⟨hu0, hl, -⟩ := id A
  have hu1 := costRows_one_le_size hu0 hl
  have hl0 : 0 < Real.log u := by linarith
  have hu1' : 1 < u := (Real.log_pos_iff hu0.le).1 hl0
  refine ⟨?_, ?_, ?_⟩
  · intro n _ h2 h3
    have hlog := costRows_log_ordScale_le A h2
    rw [costRows_actFloor_eq hu0, costRows_ordCut_eq hu0, Real.rpow_le_rpow_left_iff hu1'] at h3
    rw [costRows_ordScale_sq hu0, costRows_ordCut_eq hu0, costRows_scaleD_rpow hu0, mul_assoc,
      ← Real.rpow_add hu0, mul_comm]
    apply mul_le_mul hlog _ (by positivity) hl0.le
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num at h3 ⊢; linarith)
  · rw [costRows_mul_scaleD_rpow hu0, costRows_mul_scaleD_rpow hu0]
    exact costRows_absorb_one hη A (by omega) (by norm_num)
  · have hlog := costRows_log_ordScale_le A le_rfl
    rw [costRows_ordScale_sq hu0, costRows_exp_top]
    calc _ ≤ Real.log u ^ q * (u * Real.log u) := by gcongr
      _ = Real.log u ^ (q + 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
      _ ≤ _ := costRows_absorb_one hη A (by omega) (by norm_num)

/-- The powers of `D` in (31.13) [eq:R13] and the sum (31.14) [eq:R14] at every size where the
absorption holds. -/
theorem costRows_prev {u η : ℝ} {q : ℕ} (hη : 0 < η)
    (A : levels_Absorb u (10 ^ 10) (η / 10 ^ 10) (q + 2)) : PrevRows u η q := by
  obtain ⟨hu0, hl, -⟩ := id A
  have hl0 : 0 < Real.log u := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [costRows_lateCut_eq hu0, costRows_ordCut_eq hu0, dropFrac, costRows_exp_top,
      costRows_scaleD_rpow hu0,
      show (2 / 100000 / 10000 : ℝ) = (1 - 4 / 1000000 + 6 / 10 ^ 9 * ((1 : ℕ) : ℝ) + 8 / 10 ^ 9) -
        (1 - 4 / 1000000 + 12 / 10 ^ 9) by norm_num, Real.rpow_sub hu0]
    field_simp
  · intro s _
    rw [costRows_lateCut_eq hu0, costRows_lateCut_eq hu0, ← Real.rpow_sub hu0,
      costRows_scaleD_rpow hu0]
    congr 1; push_cast; ring
  · rw [costRows_lateCut_eq hu0, costRows_scaleD_rpow hu0]
    nth_rewrite 1 [← Real.rpow_one u]
    rw [← Real.rpow_sub hu0]; congr 1; norm_num [numLate]
  · have b0 : Real.log u ^ q * (Real.log u ^ 2 * scaleD u ^ (2 / 100000 : ℝ) * lateSlope u 1) ≤
        η / 10 ^ 10 := by
      rw [costRows_scaleD_rpow hu0, costRows_lateSlope_eq hu0, mul_assoc, ← Real.rpow_add hu0,
        ← mul_assoc, ← pow_add]
      exact costRows_absorb_neg A le_rfl (by norm_num)
    have b1 : ∑ s ∈ Finset.Ico 2 numLate,
        Real.log u ^ q * (scaleD u ^ (6 / 100000 : ℝ) * lateSlope u s) ≤
          ∑ _s ∈ Finset.Ico 2 numLate, η / 10 ^ 10 := by
      refine Finset.sum_le_sum fun s hs => ?_
      have : (2 : ℝ) ≤ s := by exact_mod_cast (Finset.mem_Ico.1 hs).1
      rw [costRows_scaleD_rpow hu0, costRows_lateSlope_eq hu0, ← Real.rpow_add hu0]
      exact costRows_absorb_neg A (by omega) (by norm_num; linarith)
    have b2 : Real.log u ^ q * (scaleD u ^ (998 / 100000 : ℝ) * lateSlope u numLate) ≤
        η / 10 ^ 10 := by
      rw [costRows_scaleD_rpow hu0, costRows_lateSlope_eq hu0, ← Real.rpow_add hu0]
      exact costRows_absorb_neg A (by omega) (by norm_num [numLate])
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum] at b1
    rw [mul_add, mul_add]
    norm_num [numLate] at b0 b1 b2 ⊢
    linarith

/-! ### The rows for large `u` -/

/-- The two coefficients after (31.8) [eq:R8], for large `u`. -/
theorem edgeRows_eventually {η : ℝ} (q : ℕ) (hη : 0 < η) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → EdgeRows u η q := by
  obtain ⟨u₀, h₀⟩ := costRows_absorb_eventually q hη
  exact ⟨u₀, fun u hu => costRows_edge hη (h₀ u hu)⟩

/-- The powers of `D` in (31.11) [eq:R11] and before (31.13) [eq:R13], for large `u`. -/
theorem lossRows_eventually {η : ℝ} (q : ℕ) (hη : 0 < η) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → LossRows u η q := by
  obtain ⟨u₀, h₀⟩ := costRows_absorb_eventually q hη
  exact ⟨u₀, fun u hu => costRows_loss hη (h₀ u hu)⟩

/-- The powers of `D` in (31.13) [eq:R13] and the sum (31.14) [eq:R14], for large `u`. -/
theorem prevRows_eventually {η : ℝ} (q : ℕ) (hη : 0 < η) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → PrevRows u η q := by
  obtain ⟨u₀, h₀⟩ := costRows_absorb_eventually q hη
  exact ⟨u₀, fun u hu => costRows_prev hη (h₀ u hu)⟩

end AndersonEdge.Lower
