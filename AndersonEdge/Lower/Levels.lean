module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

/-!
# The schedule of the lower bound (§§30, 31.1)

The quantities of (30.2) [eq:D3], (30.3) [eq:D4], (30.4) [eq:D5], (31.3) [eq:R3] as functions of the
size `u` and of the slope `θ`, and the order of the times and of the logarithmic costs. The
exponents are exponents of `D = u^{0.0001}` as in the paper.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Lower

/-! ### Quantities -/

/-- `D = u^{0.0001}`, §30. -/
def scaleD (u : ℝ) : ℝ := u ^ (1 / 10000 : ℝ)

/-- `ε = 10^{−10}`, (30.2) [eq:D3]. -/
def fineExp : ℝ := 1 / 10 ^ 10

/-- The logarithmic cost `L = u^{2ε}` of (30.2) [eq:D3]. -/
def listCost (u : ℝ) : ℝ := u ^ (2 * fineExp)

/-- The deterministic time `i = u^{3ε}` of (30.2) [eq:D3], before rounding. -/
def insertTime (u : ℝ) : ℝ := u ^ (3 * fineExp)

/-- The size cutoff `H₀ = u^{4ε}` of (30.2) [eq:D3]. -/
def sizeCut (u : ℝ) : ℝ := u ^ (4 * fineExp)

/-- The logarithmic cost `J₀ = u^{6ε}` of (30.2) [eq:D3]; this is not the row moment. -/
def varCost (u : ℝ) : ℝ := u ^ (6 * fineExp)

/-- The deviation `σ = e^{−J₀}` of (30.2) [eq:D3]. -/
def varDev (u : ℝ) : ℝ := Real.exp (-varCost u)

/-- The end `s_w = 60 log u` of the warm stage, §30. -/
def warmEnd (u : ℝ) : ℝ := 60 * Real.log u

/-- `𝓗 = u²D^{−0.3}`, (30.4) [eq:D5]. -/
def volCost (u : ℝ) : ℝ := u ^ 2 * scaleD u ^ (-(3 / 10) : ℝ)

/-- `H_act = D^{1.4}`, the least positive charge of a supertile, §31 and (31.9) [eq:R9]. -/
def actFloor (u : ℝ) : ℝ := scaleD u ^ (14 / 10 : ℝ)

/-- The number `H = 10⁸ + 1` of ordinary levels, (31.3) [eq:R3]. -/
def numOrd : ℕ := 10 ^ 8 + 1

/-- The number `N_d = 500` of late rounds, (31.3) [eq:R3]. -/
def numLate : ℕ := 500

/-- The step `ρ = (10000 − 0.04 − 1.3)/(H − 1)` of the exponents, (31.3) [eq:R3]. -/
def ordRate : ℝ := (10000 - 4 / 100 - 13 / 10) / 10 ^ 8

/-- The ordinary scale `T_ℓ = D^{1.3 + ρ(ℓ−1)}`, `1 ≤ ℓ ≤ H`, before rounding, (31.3) [eq:R3]. -/
def ordScale (u : ℝ) (n : ℕ) : ℝ := scaleD u ^ (13 / 10 + ordRate * ((n : ℝ) - 1))

/-- The threshold `U_ℓ = T_ℓD^{0.00012}`, (31.3) [eq:R3]. -/
def ordCut (u : ℝ) (n : ℕ) : ℝ := ordScale u n * scaleD u ^ (12 / 100000 : ℝ)

/-- `δ = (log u)^{−2}`, (31.3) [eq:R3]. -/
def dropFrac (u : ℝ) : ℝ := (Real.log u ^ 2)⁻¹

/-- The late scale `t_s = t₀D^{0.00006s}`, `t₀ = T_H`, before rounding, (30.3) [eq:D4]. -/
def lateScale (u : ℝ) (s : ℕ) : ℝ := ordScale u numOrd * scaleD u ^ (6 / 100000 * (s : ℝ))

/-- The late threshold `W_s = t_sD^{0.00008}`, (31.3) [eq:R3]. -/
def lateCut (u : ℝ) (s : ℕ) : ℝ := lateScale u s * scaleD u ^ (8 / 100000 : ℝ)

/-- The slope factor `a_s = D^{−0.00004s}`, (30.3) [eq:D4]. -/
def lateSlope (u : ℝ) (s : ℕ) : ℝ := scaleD u ^ (-(4 / 100000 * (s : ℝ)))

/-- The depth `L_s = b_s = θa_st_s` for `s ≥ 1`, and `L₀ = b₀ = t₀`, §§30, 31.1. -/
def lateDepth (u θ : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then lateScale u 0 else θ * lateSlope u s * lateScale u s

/-- The rate `R_s = θa_st_s/1000`, (30.3) [eq:D4]. -/
def testRate (u θ : ℝ) (s : ℕ) : ℝ := θ * lateSlope u s * lateScale u s / 1000

/-- The list length `k_* = ⌊uD^{−0.05}⌋`, (30.3) [eq:D4]. -/
def listCut (u : ℝ) : ℕ := ⌊u * scaleD u ^ (-(5 / 100) : ℝ)⌋₊

/-- The scale that follows `T_ℓ`: `T_{ℓ+1}` for `ℓ < H` and `T_{H+1} = t₁`, (31.8) [eq:R8]. -/
def nextScale (u : ℝ) (n : ℕ) : ℝ := if n < numOrd then ordScale u (n + 1) else lateScale u 1

/-! ### The order of the times and of the costs -/

/-- The order of the scales of (30.2) [eq:D3] and (31.3) [eq:R3], each with the power `(log u)^q`
and the constant `η`: `s_w, L ≪ i ≪ L²`, `√i + log u ≪ L ≪ H₀ ≪ J₀`, `i ≪ T₁ ≪ H_act`, and every
ratio of consecutive times is small. -/
structure ScaleOrder (u η : ℝ) (q : ℕ) : Prop where
  /-- The size is positive. -/
  size_pos : 0 < u
  /-- The size is at least `e`. -/
  one_le_log : 1 ≤ Real.log u
  /-- `s_w = o(i)`. -/
  warm_insert : Real.log u ^ q * warmEnd u ≤ η * insertTime u
  /-- `√i + log u = o(L)`. -/
  insert_list : Real.log u ^ q * (√(insertTime u) + Real.log u) ≤ η * listCost u
  /-- `L = o(i)`. -/
  list_insert : Real.log u ^ q * listCost u ≤ η * insertTime u
  /-- `i = o(L²)`. -/
  insert_sq : Real.log u ^ q * insertTime u ≤ η * listCost u ^ 2
  /-- `L = o(H₀)`. -/
  list_size : Real.log u ^ q * listCost u ≤ η * sizeCut u
  /-- `H₀ = o(J₀)`. -/
  size_var : Real.log u ^ q * sizeCut u ≤ η * varCost u
  /-- `J₀ = o(T₁)`; with the previous rows also `i = o(T₁)`. -/
  var_first : Real.log u ^ q * varCost u ≤ η * ordScale u 1
  /-- `T₁ = o(H_act)`. -/
  first_floor : Real.log u ^ q * ordScale u 1 ≤ η * actFloor u
  /-- The ratios of the ordinary times, with `T_{H+1} = t₁`. -/
  ord_step : ∀ n, 1 ≤ n → n ≤ numOrd → Real.log u ^ q * ordScale u n ≤ η * nextScale u n
  /-- The ratios of the late times. -/
  late_step : ∀ s, s < numLate → Real.log u ^ q * lateScale u s ≤ η * lateScale u (s + 1)
  /-- The last time `t₅₀₀ = uD^{−0.01} = o(u)`. -/
  last : Real.log u ^ q * lateScale u numLate ≤ η * u

/-- A power of `log u` is absorbed by every positive power of `u`; the constant `C`, the power `q`
and the tolerance `η` are fixed before the size. -/
theorem log_pow_absorb {C η g : ℝ} (q : ℕ) (hη : 0 < η) (hg : 0 < g) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → ∀ a b : ℝ, g ≤ b - a → C * Real.log u ^ q * u ^ a ≤ η * u ^ b := by
  have h : (fun u : ℝ => Real.log u ^ (q : ℝ)) =o[Filter.atTop] fun u : ℝ => u ^ g :=
    isLittleO_log_rpow_rpow_atTop _ hg
  have hc : 0 < η / (|C| + 1) := by positivity
  have h1 := (h.def hc).and (Filter.eventually_ge_atTop (Real.exp 1))
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 h1
  refine ⟨u₀, fun u hu a b hab => ?_⟩
  obtain ⟨h2, h3⟩ := hu₀ u hu
  have hu1 : 1 ≤ u := le_trans (Real.one_le_exp (by norm_num)) h3
  have hu0 : 0 < u := by linarith
  have hl : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlq : 0 ≤ Real.log u ^ q := pow_nonneg hl q
  rw [Real.rpow_natCast, Real.norm_of_nonneg hlq,
    Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)] at h2
  have h4 : C * Real.log u ^ q ≤ η * u ^ g := by
    have hC : 0 < |C| + 1 := by positivity
    calc C * Real.log u ^ q ≤ (|C| + 1) * Real.log u ^ q := by
          apply mul_le_mul_of_nonneg_right _ hlq
          linarith [le_abs_self C]
      _ ≤ (|C| + 1) * (η / (|C| + 1) * u ^ g) := mul_le_mul_of_nonneg_left h2 hC.le
      _ = η * u ^ g := by field_simp
  calc C * Real.log u ^ q * u ^ a ≤ η * u ^ g * u ^ a :=
        mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hu0.le _)
    _ = η * u ^ (g + a) := by rw [Real.rpow_add hu0]; ring
    _ ≤ η * u ^ b := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)) hη.le

/-! ### The scales as powers of `u` -/

/-- A power of `D` is a power of `u`. -/
private theorem scaleD_rpow {u : ℝ} (hu : 0 < u) (e : ℝ) : scaleD u ^ e = u ^ (e / 10000) := by
  unfold scaleD
  rw [← Real.rpow_mul hu.le]
  congr 1; ring

/-- `uD^e` is a power of `u`. -/
private theorem mul_scaleD_rpow {u : ℝ} (hu : 0 < u) (e : ℝ) :
    u * scaleD u ^ e = u ^ (1 + e / 10000) := by
  rw [scaleD_rpow hu, Real.rpow_add hu, Real.rpow_one]

/-- The exponent of `T_ℓ`, as a power of `u`. -/
def levels_exp (n : ℕ) : ℝ := (13 / 10 + ordRate * ((n : ℝ) - 1)) / 10000

/-- `T_ℓ` is a power of `u`. -/
private theorem ordScale_eq {u : ℝ} (hu : 0 < u) (n : ℕ) : ordScale u n = u ^ levels_exp n :=
  scaleD_rpow hu _

/-- The value of `ρ`. -/
private theorem ordRate_val : ordRate = 99986600 / 10 ^ 12 := by unfold ordRate; norm_num

/-- The exponent of `T_H`. -/
private theorem levels_exp_top : levels_exp numOrd = 1 - 4 / 1000000 := by
  unfold levels_exp ordRate numOrd; push_cast; norm_num

/-- The exponent of `T₁`. -/
private theorem levels_exp_one : levels_exp 1 = 13 / 100000 := by unfold levels_exp; norm_num

/-- The exponent grows by `ρ/10000` at each ordinary level. -/
private theorem levels_exp_succ (n : ℕ) : levels_exp (n + 1) = levels_exp n + ordRate / 10000 := by
  unfold levels_exp; push_cast; ring

/-- `t_s` is a power of `u`. -/
private theorem lateScale_eq {u : ℝ} (hu : 0 < u) (s : ℕ) :
    lateScale u s = u ^ (1 - 4 / 1000000 + 6 / 10 ^ 9 * (s : ℝ)) := by
  unfold lateScale
  rw [ordScale_eq hu, levels_exp_top, scaleD_rpow hu, ← Real.rpow_add hu]
  congr 1; ring

/-- `H_act` is a power of `u`. -/
private theorem actFloor_eq {u : ℝ} (hu : 0 < u) : actFloor u = u ^ (14 / 100000 : ℝ) := by
  unfold actFloor; rw [scaleD_rpow hu]; norm_num

/-- The exponent of the scale that follows `T_ℓ`. -/
def levels_nextExp (n : ℕ) : ℝ :=
  if n < numOrd then levels_exp n + ordRate / 10000 else 1 - 4 / 1000000 + 6 / 10 ^ 9

/-- The scale that follows `T_ℓ` is a power of `u`. -/
private theorem nextScale_eq {u : ℝ} (hu : 0 < u) (n : ℕ) :
    nextScale u n = u ^ levels_nextExp n := by
  unfold nextScale levels_nextExp
  split_ifs with h
  · rw [ordScale_eq hu, levels_exp_succ]
  · rw [lateScale_eq hu]; norm_num

/-- The exponent gap of consecutive times is at least `6·10^{−9}`. -/
private theorem levels_nextExp_gap {n : ℕ} (hn : n ≤ numOrd) :
    levels_exp n + 6 / 10 ^ 9 ≤ levels_nextExp n := by
  unfold levels_nextExp
  split_ifs with h
  · rw [ordRate_val]; norm_num
  · have : n = numOrd := by omega
    rw [this, levels_exp_top]

/-- The exponents of (31.3) [eq:R3]: `0 < ρ < 0.0001`, `T_H = uD^{−0.04}` and `t₅₀₀ = uD^{−0.01}`.
-/
theorem schedule_exponents {u : ℝ} (hu : 0 < u) :
    0 < ordRate ∧ ordRate < 1 / 10000 ∧
      ordScale u numOrd = u * scaleD u ^ (-(4 / 100) : ℝ) ∧
      lateScale u 0 = ordScale u numOrd ∧
      lateScale u numLate = u * scaleD u ^ (-(1 / 100) : ℝ) := by
  refine ⟨by rw [ordRate_val]; norm_num, by rw [ordRate_val]; norm_num, ?_, ?_, ?_⟩
  · rw [ordScale_eq hu, levels_exp_top, mul_scaleD_rpow hu]; norm_num
  · rw [lateScale_eq hu, ordScale_eq hu, levels_exp_top]; norm_num
  · rw [lateScale_eq hu, mul_scaleD_rpow hu]; norm_num [numLate]

/-- The absorption of `(log u)^r`, `r ≤ Q`, and of constants up to `C`, at the gap `10^{−11}`. -/
def levels_Absorb (u C η : ℝ) (Q : ℕ) : Prop :=
  0 < u ∧ 1 ≤ Real.log u ∧ ∀ r ≤ Q, ∀ C' ≤ C, ∀ η', min η 1 ≤ η' → ∀ a b : ℝ, 1 / 10 ^ 11 ≤ b - a →
    C' * Real.log u ^ r * u ^ a ≤ η' * u ^ b

/-- One threshold serves all rows with the gap `10^{−11}`. -/
private theorem absorb_eventually {C η : ℝ} (hC : 0 ≤ C) (Q : ℕ) (hη : 0 < η) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → levels_Absorb u C η Q := by
  obtain ⟨u₁, h₁⟩ := log_pow_absorb (C := C) (η := min η 1) (g := 1 / 10 ^ 11) Q
    (by positivity) (by norm_num)
  refine ⟨max u₁ (Real.exp 1), fun u hu => ?_⟩
  have hu1 : Real.exp 1 ≤ u := le_trans (le_max_right _ _) hu
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu1
  have hl : 1 ≤ Real.log u := by rwa [Real.le_log_iff_exp_le hu0]
  refine ⟨hu0, hl, fun r hr C' hC' η' hη' a b hab => ?_⟩
  refine le_trans ?_ (le_trans (h₁ u (le_trans (le_max_left _ _) hu) a b hab) ?_)
  · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hu0.le _)
    exact mul_le_mul hC' (pow_le_pow_right₀ hl hr) (by positivity) hC
  · exact mul_le_mul_of_nonneg_right hη' (Real.rpow_nonneg hu0.le _)

/-- (30.2) [eq:D3], (31.3) [eq:R3]: the order of the scales for large `u`. -/
theorem scaleOrder_eventually (q : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → ScaleOrder u η q := by
  obtain ⟨u₀, h₀⟩ := absorb_eventually (C := 100) (η := η) (by norm_num) (q + 1) hη
  refine ⟨u₀, fun u hu => ?_⟩
  obtain ⟨hu0, hl, A⟩ := h₀ u hu
  have hlq : 1 ≤ Real.log u ^ q := one_le_pow₀ hl
  have hη' : min η 1 ≤ η := min_le_left _ _
  have A1 : ∀ a b : ℝ, 1 / 10 ^ 11 ≤ b - a → Real.log u ^ q * u ^ a ≤ η * u ^ b := fun a b h => by
    have := A q (by omega) 1 (by norm_num) η hη' a b h
    simpa using this
  have B : ∀ n, n ≤ numOrd → 6 / 10 ^ 9 ≤ levels_nextExp n - levels_exp n := fun n h => by
    linarith [levels_nextExp_gap h]
  refine ⟨hu0, hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := A (q + 1) le_rfl 60 (by norm_num) η hη' 0 (3 * fineExp) (by norm_num [fineExp])
    rw [Real.rpow_zero] at this
    unfold warmEnd insertTime
    calc _ = 60 * Real.log u ^ (q + 1) * 1 := by ring
      _ ≤ _ := this
  · have h1 : √(insertTime u) = u ^ (3 / 2 * fineExp) := by
      unfold insertTime
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu0.le]; congr 1; ring
    have h2 : (1 : ℝ) ≤ u ^ (3 / 2 * fineExp) := by
      apply Real.one_le_rpow _ (by norm_num [fineExp])
      rw [← Real.log_nonneg_iff hu0]; linarith
    have := A (q + 1) le_rfl 2 (by norm_num) η hη' (3 / 2 * fineExp) (2 * fineExp)
      (by norm_num [fineExp])
    rw [h1]
    unfold listCost
    refine le_trans ?_ this
    rw [show 2 * Real.log u ^ (q + 1) * u ^ (3 / 2 * fineExp) = Real.log u ^ q *
      (Real.log u * u ^ (3 / 2 * fineExp) + Real.log u * u ^ (3 / 2 * fineExp)) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · nlinarith
    · nlinarith
  · exact A1 _ _ (by norm_num [fineExp])
  · unfold listCost insertTime
    rw [← Real.rpow_natCast (u ^ (2 * fineExp)), ← Real.rpow_mul hu0.le]
    exact A1 _ _ (by norm_num [fineExp])
  · exact A1 _ _ (by norm_num [fineExp])
  · exact A1 _ _ (by norm_num [fineExp])
  · rw [ordScale_eq hu0, levels_exp_one]
    exact A1 _ _ (by norm_num [fineExp])
  · rw [ordScale_eq hu0, levels_exp_one, actFloor_eq hu0]
    exact A1 _ _ (by norm_num)
  · intro n _ h2
    rw [ordScale_eq hu0, nextScale_eq hu0]
    exact A1 _ _ (by have := B n h2; linarith)
  · intro s _
    rw [lateScale_eq hu0, lateScale_eq hu0]
    exact A1 _ _ (by push_cast; linarith)
  · rw [lateScale_eq hu0]
    have := A1 (1 - 4 / 1000000 + 6 / 10 ^ 9 * (numLate : ℝ)) 1 (by norm_num [numLate])
    rwa [Real.rpow_one] at this

end AndersonEdge.Lower
