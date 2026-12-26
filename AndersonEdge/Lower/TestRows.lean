module

public import AndersonEdge.Lower.Levels
public import Mathlib.Analysis.Real.Sqrt

/-!
# The margins of the late tests (§§30, 31.1)

The rows (30.4) [eq:D5], (30.5) [eq:D6] and (31.4) [eq:R4] for `1 ≤ s ≤ 500`. Rows that are exact
for the scales before rounding keep the paper's power of `D`; the others carry a power of `log u`
and a constant `η`. The list length `k` of a test is any integer comparable to `k_*/log u`.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Lower

/-- The five exact ratios of (31.4) [eq:R4], with their constants, and the size of `k_*`. -/
structure TestRatios (u θ : ℝ) : Prop where
  /-- `uD^{−0.05}/2 ≤ k_*`. -/
  cut_ge : u * scaleD u ^ (-(5 / 100) : ℝ) / 2 ≤ listCut u
  /-- `k_* ≤ uD^{−0.05}`. -/
  cut_le : (listCut u : ℝ) ≤ u * scaleD u ^ (-(5 / 100) : ℝ)
  /-- `L_{s−1}/R_s ≤ (1000/θ)D^{−0.00002}`. -/
  depth : ∀ s, 1 ≤ s → s ≤ numLate →
    lateDepth u θ (s - 1) ≤ 1000 / θ * scaleD u ^ (-(2 / 100000) : ℝ) * testRate u θ s
  /-- `a_s²t_s ≥ uD^{−0.05}`, with equality at `s = 500`. -/
  slope_time : ∀ s, 1 ≤ s → s ≤ numLate →
    u * scaleD u ^ (-(5 / 100) : ℝ) ≤ lateSlope u s ^ 2 * lateScale u s
  /-- `R_s/k_* ≥ (θ/1000)D^{0.01002}`. -/
  rate_cut : ∀ s, 1 ≤ s → s ≤ numLate →
    θ / 1000 * scaleD u ^ (1002 / 100000 : ℝ) * listCut u ≤ testRate u θ s
  /-- `√(k_*/u)/a_s ≤ D^{−0.005}`. -/
  cut_slope : ∀ s, 1 ≤ s → s ≤ numLate →
    √(listCut u / u) ≤ scaleD u ^ (-(5 / 1000) : ℝ) * lateSlope u s

/-- The rows of (30.5) [eq:D6] and of the last line of (31.4) [eq:R4]. -/
structure TestCosts (u θ η : ℝ) (q : ℕ) : Prop where
  /-- (30.5) [eq:D6] with a power of `log u`. -/
  legs : ∀ s, 1 ≤ s → s ≤ numLate → Real.log u ^ q * (varCost u *
    (1 + lateDepth u θ (s - 1) + Real.log u + √(lateScale u s) + lateScale u s / √u +
      lateScale u s * √(listCut u / u))) ≤ η * testRate u θ s
  /-- `J₀² = o(R_s)`: the cost of the weights in (40.1) [eq:D12]. -/
  weights : ∀ s, 1 ≤ s → s ≤ numLate →
    Real.log u ^ q * varCost u ^ 2 ≤ η * testRate u θ s

/-- The rows of (30.4) [eq:D5] and (31.4) [eq:R4] for the product `kR_s`, for every list length
`κk_*/log u ≤ k ≤ Kk_*/log u`. -/
structure TestProducts (u θ κ K η : ℝ) (q : ℕ) : Prop where
  /-- `kR_s ≥ (κθ/2000)u²D^{−0.08998}/log u`. -/
  product : ∀ s, 1 ≤ s → s ≤ numLate → ∀ k : ℕ, κ * listCut u / Real.log u ≤ k →
    κ * θ / 2000 * (u ^ 2 * scaleD u ^ (-(8998 / 100000) : ℝ)) / Real.log u ≤
      k * testRate u θ s
  /-- `J₀(1 + 𝓗) = o(kR_s)`. -/
  volume : ∀ s, 1 ≤ s → s ≤ numLate → ∀ k : ℕ, κ * listCut u / Real.log u ≤ k →
    Real.log u ^ q * (varCost u * (1 + volCost u)) ≤ η * (k * testRate u θ s)
  /-- `T + k_* log u = o(kR_s)`: the logarithm of the number of lists, §§31.1, 40. -/
  lists : ∀ s, 1 ≤ s → s ≤ numLate → ∀ k : ℕ, κ * listCut u / Real.log u ≤ k →
    Real.log u ^ q * (u + listCut u * Real.log u) ≤ η * (k * testRate u θ s)
  /-- `k ≤ k_*`, so that a list may be truncated. -/
  trunc : ∀ k : ℕ, (k : ℝ) ≤ K * listCut u / Real.log u → k ≤ listCut u

/-! ### The scales as powers of `u` -/

/-- A power of `D` is a power of `u`. -/
private theorem testRows_scaleD_rpow {u : ℝ} (hu : 0 < u) (e : ℝ) :
    scaleD u ^ e = u ^ (e / 10000) := by
  unfold scaleD
  rw [← Real.rpow_mul hu.le]
  congr 1; ring

/-- `uD^e` is a power of `u`. -/
private theorem testRows_mul_scaleD_rpow {u : ℝ} (hu : 0 < u) (e : ℝ) :
    u * scaleD u ^ e = u ^ (1 + e / 10000) := by
  rw [testRows_scaleD_rpow hu, Real.rpow_add hu, Real.rpow_one]

/-- `u²D^e` is a power of `u`. -/
private theorem testRows_sq_mul_scaleD_rpow {u : ℝ} (hu : 0 < u) (e : ℝ) :
    u ^ 2 * scaleD u ^ e = u ^ (2 + e / 10000) := by
  rw [testRows_scaleD_rpow hu, Real.rpow_add hu, Real.rpow_two]

/-- `t_s` is a power of `u`. -/
private theorem testRows_lateScale_eq {u : ℝ} (hu : 0 < u) (s : ℕ) :
    lateScale u s = u ^ (1 - 4 / 1000000 + 6 / 10 ^ 9 * (s : ℝ)) := by
  unfold lateScale
  rw [(schedule_exponents hu).2.2.1, testRows_mul_scaleD_rpow hu, testRows_scaleD_rpow hu,
    ← Real.rpow_add hu]
  congr 1; ring

/-- `a_s` is a power of `u`. -/
private theorem testRows_lateSlope_eq {u : ℝ} (hu : 0 < u) (s : ℕ) :
    lateSlope u s = u ^ (-(4 / 10 ^ 9 * (s : ℝ))) := by
  unfold lateSlope
  rw [testRows_scaleD_rpow hu]
  congr 1; ring

/-- `J₀` is a power of `u`. -/
private theorem testRows_varCost_eq (u : ℝ) : varCost u = u ^ (6 / 10 ^ 10 : ℝ) := by
  unfold varCost fineExp; norm_num

/-- `uD^{−0.05}` is a power of `u`. -/
private theorem testRows_cut_eq {u : ℝ} (hu : 0 < u) :
    u * scaleD u ^ (-(5 / 100) : ℝ) = u ^ (1 - 5 / 1000000 : ℝ) := by
  rw [testRows_mul_scaleD_rpow hu]; norm_num

/-- The exponent of `a_st_s`, as a power of `u`. -/
def testRows_exp (s : ℕ) : ℝ := 1 - 4 / 1000000 + 2 / 10 ^ 9 * (s : ℝ)

/-- `R_s` is `θ/1000` times a power of `u`. -/
private theorem testRows_testRate_eq {u : ℝ} (hu : 0 < u) (θ : ℝ) (s : ℕ) :
    testRate u θ s = θ / 1000 * u ^ testRows_exp s := by
  unfold testRate
  rw [testRows_lateSlope_eq hu, testRows_lateScale_eq hu, mul_assoc, ← Real.rpow_add hu]
  rw [show -(4 / 10 ^ 9 * (s : ℝ)) + (1 - 4 / 1000000 + 6 / 10 ^ 9 * (s : ℝ)) = testRows_exp s by
    unfold testRows_exp; ring]
  ring

/-- `L_{s−1} ≤ a_st_sD^{−0.00002}` for `s ≥ 1`. -/
private theorem testRows_lateDepth_le {u θ : ℝ} (hu : 0 < u) (hθ : θ ≤ 1) (s : ℕ) (hs : 1 ≤ s) :
    lateDepth u θ (s - 1) ≤ u ^ (testRows_exp s - 2 / 10 ^ 9) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  unfold lateDepth
  rw [Nat.add_sub_cancel, show testRows_exp (m + 1) - 2 / 10 ^ 9 = testRows_exp m by
    unfold testRows_exp; push_cast; ring]
  split_ifs with h
  · subst h; rw [testRows_lateScale_eq hu]; unfold testRows_exp; norm_num
  · have h1 := testRows_testRate_eq hu θ m
    unfold testRate at h1
    have h2 : θ * lateSlope u m * lateScale u m = θ * u ^ testRows_exp m := by linarith
    rw [h2]
    have := Real.rpow_nonneg hu.le (testRows_exp m)
    nlinarith

/-- `uD^{−0.05}/2 ≤ k_* ≤ uD^{−0.05}` for `u ≥ 1`. -/
private theorem testRows_listCut_bounds {u : ℝ} (hu : 1 ≤ u) :
    u ^ (1 - 5 / 1000000 : ℝ) / 2 ≤ listCut u ∧
      (listCut u : ℝ) ≤ u ^ (1 - 5 / 1000000 : ℝ) := by
  have h0 : 1 ≤ u ^ (1 - 5 / 1000000 : ℝ) := Real.one_le_rpow hu (by norm_num)
  unfold listCut
  rw [testRows_cut_eq (by linarith)]
  have h1 := Nat.lt_floor_add_one (u ^ (1 - 5 / 1000000 : ℝ))
  have h2 : (1 : ℝ) ≤ ⌊u ^ (1 - 5 / 1000000 : ℝ)⌋₊ := by
    exact_mod_cast (Nat.one_le_floor_iff _).2 h0
  exact ⟨by linarith, Nat.floor_le (by linarith)⟩

/-- `√(k_*/u) ≤ D^{−0.025}`. -/
private theorem testRows_sqrt_cut {u : ℝ} (hu : 0 < u)
    (h : (listCut u : ℝ) ≤ u ^ (1 - 5 / 1000000 : ℝ)) :
    √(listCut u / u) ≤ u ^ (-(25 / 10 ^ 7) : ℝ) := by
  have h1 : (listCut u : ℝ) / u ≤ u ^ (-(5 / 1000000) : ℝ) := by
    rw [div_le_iff₀ hu]
    nth_rewrite 3 [← Real.rpow_one u]
    rw [← Real.rpow_add hu]
    convert h using 2; norm_num
  calc √(listCut u / u) ≤ √(u ^ (-(5 / 1000000) : ℝ)) := Real.sqrt_le_sqrt h1
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]; norm_num

/-- One threshold absorbs `(log u)^r`, `r ≤ Q`, at the gap `10^{−11}` with the constant `η`. -/
private theorem testRows_absorb_eventually {η : ℝ} (Q : ℕ) (hη : 0 < η) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → 1 ≤ u ∧ 1 ≤ Real.log u ∧ ∀ r ≤ Q, ∀ a b : ℝ,
      1 / 10 ^ 11 ≤ b - a → Real.log u ^ r * u ^ a ≤ η * u ^ b := by
  obtain ⟨u₁, h₁⟩ := log_pow_absorb (C := 1) (g := 1 / 10 ^ 11) Q hη (by norm_num)
  refine ⟨max u₁ (Real.exp 1), fun u hu => ?_⟩
  have hu1 : Real.exp 1 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := (Real.exp_pos 1).trans_le hu1
  have hl : 1 ≤ Real.log u := by rwa [Real.le_log_iff_exp_le hu0]
  refine ⟨(Real.one_le_exp zero_le_one).trans hu1, hl, fun r hr a b hab => ?_⟩
  refine le_trans ?_ (h₁ u ((le_max_left _ _).trans hu) a b hab)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl hr) (Real.rpow_nonneg hu0.le _)

/-! ### The rows -/

/-- (31.4) [eq:R4], the exact ratios, for every `u ≥ 1`. -/
theorem testRows_ratios {u θ : ℝ} (hu1 : 1 ≤ u) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    TestRatios u θ := by
  have hu0 : 0 < u := by linarith
  obtain ⟨k1, k2⟩ := testRows_listCut_bounds hu1
  have e := testRows_cut_eq hu0
  refine ⟨by rw [e]; exact k1, by rw [e]; exact k2, ?_, ?_, ?_, ?_⟩
  · intro s h1 _
    refine (testRows_lateDepth_le hu0 hθ1 s h1).trans (le_of_eq ?_)
    rw [testRows_testRate_eq hu0, testRows_scaleD_rpow hu0,
      show testRows_exp s - 2 / 10 ^ 9 = -(2 / 100000) / 10000 + testRows_exp s by ring,
      Real.rpow_add hu0]
    field_simp
  · intro s _ h2
    rw [e, testRows_lateSlope_eq hu0, testRows_lateScale_eq hu0, ← Real.rpow_natCast (u ^ _),
      ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]
    apply Real.rpow_le_rpow_of_exponent_le hu1
    have : (s : ℝ) ≤ 500 := by exact_mod_cast h2
    push_cast
    linarith
  · intro s h1 _
    rw [testRows_testRate_eq hu0, testRows_scaleD_rpow hu0, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc u ^ (1002 / 100000 / 10000 : ℝ) * listCut u
        ≤ u ^ (1002 / 100000 / 10000 : ℝ) * u ^ (1 - 5 / 1000000 : ℝ) := by gcongr
      _ = u ^ (1002 / 100000 / 10000 + (1 - 5 / 1000000) : ℝ) := by rw [Real.rpow_add hu0]
      _ ≤ u ^ testRows_exp s := by
          apply Real.rpow_le_rpow_of_exponent_le hu1
          have : (1 : ℝ) ≤ s := by exact_mod_cast h1
          unfold testRows_exp; linarith
  · intro s _ h2
    refine (testRows_sqrt_cut hu0 k2).trans ?_
    rw [testRows_scaleD_rpow hu0, testRows_lateSlope_eq hu0, ← Real.rpow_add hu0]
    apply Real.rpow_le_rpow_of_exponent_le hu1
    have : (s : ℝ) ≤ 500 := by exact_mod_cast h2
    linarith

/-- (31.4) [eq:R4], the exact ratios, for large `u`. -/
theorem testRatios_eventually {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → TestRatios u θ :=
  ⟨1, fun _ hu => testRows_ratios hu hθ hθ1⟩

/-- (30.5) [eq:D6] and the last line of (31.4) [eq:R4], for large `u`; `θ`, `q`, `η` are fixed
before `u`. -/
theorem testCosts_eventually {θ η : ℝ} (q : ℕ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hη : 0 < η) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → TestCosts u θ η q := by
  have hη6 : 0 < θ / 1000 * η / 6 := by positivity
  obtain ⟨u₀, h₀⟩ := testRows_absorb_eventually (q + 1) hη6
  refine ⟨u₀, fun u hu => ?_⟩
  obtain ⟨hu1, hl, P⟩ := h₀ u hu
  have hu0 : 0 < u := by linarith
  have k2 := (testRows_listCut_bounds hu1).2
  have hJ := testRows_varCost_eq u
  constructor
  · intro s h1 h2
    have s1 : (1 : ℝ) ≤ s := by exact_mod_cast h1
    have s2 : (s : ℝ) ≤ 500 := by exact_mod_cast h2
    have term : ∀ X a : ℝ, 0 ≤ X → X ≤ u ^ a → a ≤ testRows_exp s - 8 / 10 ^ 10 →
        Real.log u ^ q * (varCost u * X) ≤ θ / 1000 * η / 6 * u ^ testRows_exp s := by
      intro X a hX hXa ha
      calc Real.log u ^ q * (varCost u * X)
          ≤ Real.log u ^ q * (u ^ (6 / 10 ^ 10 : ℝ) * u ^ a) := by rw [hJ]; gcongr
        _ = Real.log u ^ q * u ^ (6 / 10 ^ 10 + a) := by rw [Real.rpow_add hu0]
        _ ≤ _ := P q (by omega) _ _ (by linarith)
    have r1 : 1 - 4 / 1000000 + 2 / 10 ^ 9 ≤ testRows_exp s := by unfold testRows_exp; linarith
    have t1 := term 1 0 zero_le_one (by simp) (by linarith)
    have t2 := term (lateDepth u θ (s - 1)) _ (by
      unfold lateDepth; split_ifs
      · rw [testRows_lateScale_eq hu0]; positivity
      · rw [testRows_lateSlope_eq hu0, testRows_lateScale_eq hu0]; positivity)
      (testRows_lateDepth_le hu0 hθ1 s h1) (by linarith)
    have t3 : Real.log u ^ q * (varCost u * Real.log u) ≤
        θ / 1000 * η / 6 * u ^ testRows_exp s := by
      rw [show Real.log u ^ q * (varCost u * Real.log u) = Real.log u ^ (q + 1) * varCost u by
        ring, hJ]
      exact P _ le_rfl _ _ (by linarith)
    have hts : lateScale u s ≤ u ^ (1 : ℝ) := by
      rw [testRows_lateScale_eq hu0]; exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have hsq : √u = u ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow u
    have t4 := term (√(lateScale u s)) (1 / 2) (by positivity) (by
      rw [← hsq]; apply Real.sqrt_le_sqrt; simpa using hts) (by linarith)
    have t5 := term (lateScale u s / √u) (1 / 2) (by rw [testRows_lateScale_eq hu0]; positivity) (by
      rw [div_le_iff₀ (by positivity), hsq, ← Real.rpow_add hu0]
      convert hts using 2; norm_num) (by linarith)
    have t6 := term (lateScale u s * √(listCut u / u))
      (1 - 4 / 1000000 + 6 / 10 ^ 9 * (s : ℝ) + -(25 / 10 ^ 7))
      (by rw [testRows_lateScale_eq hu0]; positivity) (by
      calc _ ≤ lateScale u s * u ^ (-(25 / 10 ^ 7) : ℝ) :=
            mul_le_mul_of_nonneg_left (testRows_sqrt_cut hu0 k2)
              (by rw [testRows_lateScale_eq hu0]; positivity)
        _ = _ := by rw [testRows_lateScale_eq hu0, ← Real.rpow_add hu0])
      (by unfold testRows_exp; linarith)
    rw [testRows_testRate_eq hu0]
    calc _ = Real.log u ^ q * (varCost u * 1)
          + Real.log u ^ q * (varCost u * lateDepth u θ (s - 1))
          + Real.log u ^ q * (varCost u * Real.log u)
          + Real.log u ^ q * (varCost u * √(lateScale u s))
          + Real.log u ^ q * (varCost u * (lateScale u s / √u))
          + Real.log u ^ q * (varCost u * (lateScale u s * √(listCut u / u))) := by ring
      _ ≤ 6 * (θ / 1000 * η / 6 * u ^ testRows_exp s) := by linarith
      _ = _ := by ring
  · intro s h1 _
    have s1 : (1 : ℝ) ≤ s := by exact_mod_cast h1
    rw [testRows_testRate_eq hu0, hJ, ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu0.le]
    refine (P q (by omega) _ (testRows_exp s)
      (by unfold testRows_exp; push_cast; linarith)).trans ?_
    have : 0 ≤ θ / 1000 * η * u ^ testRows_exp s := by positivity
    linarith

/-- (30.4) [eq:D5] and `k₀R_s ≫ T` of (31.4) [eq:R4], for large `u`; `θ`, `κ`, `K`, `q`, `η` are
fixed before `u`. -/
theorem testProducts_eventually {θ κ K η : ℝ} (q : ℕ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hκ : 0 < κ)
    (hK : 0 < K) (hη : 0 < η) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → TestProducts u θ κ K η q := by
  have hη2 : 0 < κ * θ / 2000 * η / 2 := by positivity
  obtain ⟨u₀, h₀⟩ := testRows_absorb_eventually (q + 2) hη2
  refine ⟨max u₀ (Real.exp K), fun u hu => ?_⟩
  obtain ⟨hu1, hl, P⟩ := h₀ u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith
  have hl0 : 0 < Real.log u := by linarith
  obtain ⟨k1, k2⟩ := testRows_listCut_bounds hu1
  have hJ := testRows_varCost_eq u
  have eP : u ^ 2 * scaleD u ^ (-(8998 / 100000) : ℝ) = u ^ (2 - 8998 / 10 ^ 9 : ℝ) := by
    rw [testRows_sq_mul_scaleD_rpow hu0]; norm_num
  have main : ∀ s, 1 ≤ s → s ≤ numLate → ∀ k : ℕ, κ * listCut u / Real.log u ≤ k →
      κ * θ / 2000 * u ^ (2 - 8998 / 10 ^ 9 : ℝ) / Real.log u ≤ k * testRate u θ s := by
    intro s h1 _ k hk
    have s1 : (1 : ℝ) ≤ s := by exact_mod_cast h1
    rw [testRows_testRate_eq hu0]
    calc κ * θ / 2000 * u ^ (2 - 8998 / 10 ^ 9 : ℝ) / Real.log u
        = κ * (u ^ (1 - 5 / 1000000 : ℝ) / 2) / Real.log u *
          (θ / 1000 * u ^ (1 - 4 / 1000000 + 2 / 10 ^ 9 : ℝ)) := by
          rw [show (2 - 8998 / 10 ^ 9 : ℝ) = (1 - 5 / 1000000) + (1 - 4 / 1000000 + 2 / 10 ^ 9) by
            norm_num, Real.rpow_add hu0]
          ring
      _ ≤ κ * listCut u / Real.log u * (θ / 1000 * u ^ testRows_exp s) := by
          have : u ^ (1 - 4 / 1000000 + 2 / 10 ^ 9 : ℝ) ≤ u ^ testRows_exp s :=
            Real.rpow_le_rpow_of_exponent_le hu1 (by unfold testRows_exp; linarith)
          gcongr
      _ ≤ _ := by gcongr
  have low : ∀ s, 1 ≤ s → s ≤ numLate → ∀ k : ℕ, κ * listCut u / Real.log u ≤ k → ∀ X : ℝ,
      Real.log u ^ (q + 1) * X ≤ 2 * (κ * θ / 2000 * η / 2 * u ^ (2 - 8998 / 10 ^ 9 : ℝ)) →
      Real.log u ^ q * X ≤ η * (k * testRate u θ s) := by
    intro s h1 h2 k hk X hX
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (main s h1 h2 k hk) hη.le)
    rw [show η * (κ * θ / 2000 * u ^ (2 - 8998 / 10 ^ 9 : ℝ) / Real.log u) =
      2 * (κ * θ / 2000 * η / 2 * u ^ (2 - 8998 / 10 ^ 9 : ℝ)) / Real.log u by ring,
      le_div_iff₀ hl0]
    calc _ = Real.log u ^ (q + 1) * X := by ring
      _ ≤ _ := hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s h1 h2 k hk
    rw [eP]; exact main s h1 h2 k hk
  · intro s h1 h2 k hk
    apply low s h1 h2 k hk
    have e2 : volCost u = u ^ (2 - 3 / 10 ^ 5 : ℝ) := by
      unfold volCost; rw [testRows_sq_mul_scaleD_rpow hu0]; norm_num
    rw [hJ, e2]
    have a1 := P (q + 1) (by omega) (6 / 10 ^ 10) (2 - 8998 / 10 ^ 9) (by norm_num)
    have a2 := P (q + 1) (by omega) (6 / 10 ^ 10 + (2 - 3 / 10 ^ 5)) (2 - 8998 / 10 ^ 9)
      (by norm_num)
    rw [Real.rpow_add hu0] at a2
    linarith
  · intro s h1 h2 k hk
    apply low s h1 h2 k hk
    have a1 := P (q + 1) (by omega) 1 (2 - 8998 / 10 ^ 9) (by norm_num)
    have a2 := P (q + 2) (by omega) (1 - 5 / 1000000) (2 - 8998 / 10 ^ 9) (by norm_num)
    rw [Real.rpow_one] at a1
    have a3 : Real.log u ^ (q + 2) * (listCut u : ℝ) ≤
        Real.log u ^ (q + 2) * u ^ (1 - 5 / 1000000 : ℝ) := by gcongr
    calc _ = Real.log u ^ (q + 1) * u + Real.log u ^ (q + 2) * listCut u := by ring
      _ ≤ _ := by linarith
  · intro k hk
    have hKl : K ≤ Real.log u := by
      rw [Real.le_log_iff_exp_le hu0]; exact (le_max_right _ _).trans hu
    have h : (k : ℝ) ≤ listCut u := by
      refine hk.trans ?_
      rw [div_le_iff₀ hl0]
      have : (0 : ℝ) ≤ listCut u := by positivity
      nlinarith
    exact_mod_cast h

end AndersonEdge.Lower
