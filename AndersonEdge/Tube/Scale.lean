module

public import AndersonEdge.Count.Radius
public import AndersonEdge.Decay.PlaneWeight
public import AndersonEdge.Tube.Defs

/-!
# Scales between the two edges

The size of `c_n`, the relations between `b`, `k`, `μ` and `N` in the range of Theorem 31
[tube:thm], and the equation of a state on a square, §73.1 [tube:fourier].
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- A nonzero frequency has modulus at least one, §73.1 [tube:fourier]. -/
private theorem scale_freq_one {n : ℕ} [NeZero n] {p : Site n} (hp : p ≠ 0) : 1 ≤ freqSq p := by
  have h : ∀ z : ZMod n, z ≠ 0 → (1 : ℝ) ≤ (z.valMinAbs : ℝ) ^ 2 := fun z hz => by
    have h0 : z.valMinAbs ≠ 0 := fun h => hz ((ZMod.valMinAbs_eq_zero z).1 h)
    have h1 : (1 : ℤ) ≤ z.valMinAbs ^ 2 := by
      have h2 := Int.one_le_abs h0
      rw [← sq_abs]
      exact one_le_pow₀ h2
    exact_mod_cast h1
  unfold freqSq
  by_cases h1 : p.1 = 0
  · have h2 : p.2 ≠ 0 := fun h2 => hp (Prod.ext h1 h2)
    have := h p.2 h2
    have := sq_nonneg (p.1.valMinAbs : ℝ)
    linarith
  · have := h p.1 h1
    have := sq_nonneg (p.2.valMinAbs : ℝ)
    linarith

/-- The term by which `c_n` differs from the counterterm (3.4) [gauge:counter] is summable,
§73.1 [tube:fourier]. -/
private theorem scale_term {n : ℕ} [NeZero n] (p : Site n) :
    |(gridSymbol p)⁻¹ - gridSymbol p / (1 + gridSymbol p) ^ 2| ≤
      (1 + freqSq p) ^ (-(1 + (1 : ℝ))) * Real.log (2 + Real.sqrt (freqSq p)) /
        (32 * Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq0 : 0 ≤ freqSq p := by unfold freqSq; positivity
  have hlog : Real.log 2 ≤ Real.log (2 + Real.sqrt (freqSq p)) :=
    Real.log_le_log two_pos (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hrpow : (1 + freqSq p) ^ (-(1 + (1 : ℝ))) = ((1 + freqSq p) ^ 2)⁻¹ := by
    rw [show -(1 + (1 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  have hR : ((1 + freqSq p) ^ 2)⁻¹ / 32 ≤ (1 + freqSq p) ^ (-(1 + (1 : ℝ))) *
      Real.log (2 + Real.sqrt (freqSq p)) / (32 * Real.log 2) := by
    rw [hrpow, ← div_div]
    refine div_le_div_of_nonneg_right ?_ (by norm_num) |>.trans_eq (by ring :
      ((1 + freqSq p) ^ 2)⁻¹ * Real.log (2 + Real.sqrt (freqSq p)) / 32 / Real.log 2 =
        ((1 + freqSq p) ^ 2)⁻¹ * Real.log (2 + Real.sqrt (freqSq p)) / Real.log 2 / 32).symm
    rw [le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  refine le_trans ?_ hR
  by_cases hp : p = 0
  · have hf : freqSq p = 0 := by simp [hp, freqSq]
    have ha : gridSymbol p = 0 := by
      obtain ⟨h1, h2⟩ := gridSymbol_bounds p
      rw [hf, mul_zero] at h1 h2
      exact le_antisymm h2 h1
    rw [ha]
    simp only [inv_zero, zero_div, sub_zero, abs_zero]
    positivity
  have hq := scale_freq_one hp
  have ha := (gridSymbol_bounds p).1
  set a := gridSymbol p with hadef
  set q := freqSq p with hqdef
  have ha0 : 0 < a := by linarith
  have e : a⁻¹ - a / (1 + a) ^ 2 = (2 * a + 1) / (a * (1 + a) ^ 2) := by
    field_simp
    ring
  rw [e, abs_of_nonneg (by positivity)]
  have h1 : (2 * a + 1) / (a * (1 + a) ^ 2) ≤ 2 / a ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos ha0 ha0, mul_pos (mul_pos ha0 ha0) ha0]
  have h2 : 2 / a ^ 2 ≤ ((1 + q) ^ 2)⁻¹ / 32 := by
    have h3 : 8 * (1 + q) ≤ a := by linarith
    have h4 : (8 * (1 + q)) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    rw [inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact h1.trans h2

/-- `c_n = (2π)⁻¹ log n + O(1)`, §73.1 [tube:fourier]. -/
theorem tubeConst_log : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
    |tubeConst n - Real.log n / (2 * Real.pi)| ≤ C := by
  obtain ⟨C₀, hC₀, h₀⟩ := gridCounter_log
  obtain ⟨C₁, hC₁, h₁⟩ := latticeSum_log one_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₀ + C₁ / (32 * Real.log 2), by positivity, fun n _ => ?_⟩
  have hdiff : |tubeConst n - gridCounter n| ≤ C₁ / (32 * Real.log 2) := by
    rw [tubeConst, gridCounter, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun p _ => scale_term p).trans ?_
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (h₁ n) (by positivity)
  have htri := abs_add_le (tubeConst n - gridCounter n)
    (gridCounter n - Real.log n / (2 * Real.pi))
  rw [sub_add_sub_cancel] at htri
  linarith [h₀ n]

/-- The shift (2.1) [eq:shift] written with the logarithm of the disorder. -/
private theorem scale_edge_shift_log (lam : ℝ) : edgeShift lam = -Real.log lam / (2 * Real.pi) := by
  rw [edgeShift, invDisorder, Real.log_inv, Real.log_pow]
  push_cast
  ring

/-- The dyadic `N` of §73.2 [tube:aux] is at most `2 k^A`. -/
private theorem scale_size_le {A : ℕ} {k : ℝ} (hk : 1 ≤ k) : (tubeSize A k : ℝ) ≤ 2 * k ^ A := by
  have hk0 : 0 < k := by linarith
  rw [tubeSize]
  push_cast
  have hc : (⌈A * Real.logb 2 k⌉₊ : ℝ) ≤ A * Real.logb 2 k + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (Real.logb_nonneg one_lt_two hk))).le
  calc (2 : ℝ) ^ ⌈A * Real.logb 2 k⌉₊ = (2 : ℝ) ^ ((⌈A * Real.logb 2 k⌉₊ : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (A * Real.logb 2 k + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc
    _ = 2 * k ^ A := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm (A : ℝ),
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hk0,
          Real.rpow_natCast]
        ring

/-- The scales of §73.1 [tube:fourier] and the choice of `N` in §73.2 [tube:aux]: in the range of
Theorem 31 [tube:thm] one has `k ≥ k₀`, `b ≤ k`, `N⁸ ≤ n³`, `μ ≍ k²`, `b² log k = o(k)`, and `μ`
changes by at most `k/2` when `u` changes by at most `√u / (2b)`. -/
theorem tube_scales (A : ℕ) (k₀ : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ u₀ : ℝ, 1 < u₀ ∧
    ∀ (lam u : ℝ) (n : ℕ) [NeZero n], TubeRange 1 u₀ lam u n →
      k₀ ≤ tubeFreq lam n u ∧ lam * n ≤ tubeFreq lam n u ∧
      tubeSize A (tubeFreq lam n u) ^ 8 ≤ n ^ 3 ∧
      tubeFreq lam n u ^ 2 / 2 ≤ tubeMu n lam u ∧
      tubeMu n lam u ≤ 2 * tubeFreq lam n u ^ 2 ∧
      (lam * n) ^ 2 * Real.log (tubeFreq lam n u) ≤ c₀ * tubeFreq lam n u ∧
      ∀ v : ℝ, |v - u| ≤ Real.sqrt u / (2 * (lam * n)) →
        |tubeMu n lam v - tubeMu n lam u| ≤ tubeFreq lam n u / 2 := by
  obtain ⟨C, hC, hc⟩ := tubeConst_log
  refine ⟨max (max (4 * C) 3) (max (max (k₀ ^ 2)
    (Real.log (256 * (8 * A).factorial))) (Real.exp (1 / c₀))),
    lt_max_of_lt_left (lt_max_of_lt_right (by norm_num)), ?_⟩
  intro lam u n _ hR
  have hu := hR.u_ge
  simp only [max_le_iff] at hu
  obtain ⟨⟨hu4, hu3⟩, ⟨huk, hufac⟩, huexp⟩ := hu
  have hu0 : 0 < u := by linarith
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hl := hR.lam_pos
  have hb := hR.b_ge
  have hb0 : 0 < lam * n := by linarith
  have hlu : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  have hlu2 : 1 ≤ Real.log u ^ 2 := one_le_pow₀ hlu
  have hbl : lam * n * Real.log u ^ 2 ≤ Real.sqrt u := by
    have h := hR.b_le
    rwa [one_mul, le_div_iff₀ (by positivity)] at h
  have hbs : lam * n ≤ Real.sqrt u := (le_mul_of_one_le_right hb0.le hlu2).trans hbl
  have hs1 : 1 ≤ Real.sqrt u := hb.trans hbs
  have hsu : Real.sqrt u ≤ u := Real.sqrt_le_iff.2 ⟨hu0.le, by nlinarith⟩
  have hbu : lam * n ≤ u := hbs.trans hsu
  have hsk : Real.sqrt u ≤ tubeFreq lam n u := by
    unfold tubeFreq
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hb
  have hk1 : 1 ≤ tubeFreq lam n u := hs1.trans hsk
  have hk0 : 0 < tubeFreq lam n u := by linarith
  have hku : tubeFreq lam n u ≤ u := by
    unfold tubeFreq
    calc lam * n * Real.sqrt u ≤ Real.sqrt u * Real.sqrt u := by gcongr
      _ = u := Real.mul_self_sqrt hu0.le
  have hk2 : tubeFreq lam n u ^ 2 = (lam * n) ^ 2 * u := by
    rw [tubeFreq, mul_pow, Real.sq_sqrt hu0.le]
  -- the size of `μ`
  have h1 := abs_le.1 (hc n)
  have h2 : Real.log n / (2 * Real.pi) - edgeShift lam = Real.log (lam * n) / (2 * Real.pi) := by
    rw [scale_edge_shift_log, Real.log_mul hl.ne' hn.ne']
    ring
  have h3 : 0 ≤ Real.log (lam * n) := Real.log_nonneg hb
  have h4 : Real.log (lam * n) / (2 * Real.pi) ≤ u / 6 := by
    have g1 : Real.log (lam * n) ≤ u := (Real.log_le_log hb0 hbu).trans
      ((Real.log_le_sub_one_of_pos hu0).trans (by linarith))
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_gt_three]
  have h5 : 0 ≤ Real.log (lam * n) / (2 * Real.pi) := by positivity
  have hb2 : 0 < (lam * n) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (le_abs_self k₀).trans (le_trans ?_ hsk)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt huk
  · unfold tubeFreq
    exact le_mul_of_one_le_right hb0.le hs1
  · have hN : (tubeSize A (tubeFreq lam n u) : ℝ) ≤ 2 * u ^ A :=
      (scale_size_le hk1).trans (by gcongr)
    have hfac : (0 : ℝ) < (8 * A).factorial := by exact_mod_cast Nat.factorial_pos _
    have hX : 256 * ((8 * A).factorial : ℝ) ≤ Real.exp u := by
      have := Real.exp_le_exp.2 hufac
      rwa [Real.exp_log (by positivity)] at this
    have hpow : u ^ (8 * A) ≤ Real.exp u * (8 * A).factorial :=
      (div_le_iff₀ hfac).1 (Real.pow_div_factorial_le_exp u hu0.le (8 * A))
    have hlogn : 2 * Real.pi * u ≤ Real.log n := by
      have g1 : u ≤ -Real.log lam / (2 * Real.pi) := scale_edge_shift_log lam ▸ hR.u_le
      rw [le_div_iff₀ (by positivity)] at g1
      have g2 : 0 ≤ Real.log lam + Real.log n := by rwa [← Real.log_mul hl.ne' hn.ne']
      linarith
    have hn3 : Real.exp (2 * u) ≤ (n : ℝ) ^ 3 := by
      have g1 : 2 * u ≤ (3 : ℕ) * Real.log n := by
        push_cast
        nlinarith [Real.pi_gt_three]
      refine (Real.exp_le_exp.2 g1).trans_eq ?_
      rw [Real.exp_natCast_mul, Real.exp_log hn]
    have key : (tubeSize A (tubeFreq lam n u) : ℝ) ^ 8 ≤ (n : ℝ) ^ 3 := by
      calc (tubeSize A (tubeFreq lam n u) : ℝ) ^ 8 ≤ (2 * u ^ A) ^ 8 := by gcongr
        _ = 256 * u ^ (8 * A) := by
            rw [mul_pow, ← pow_mul, mul_comm A 8]
            norm_num
        _ ≤ 256 * (Real.exp u * (8 * A).factorial) := by gcongr
        _ = 256 * ((8 * A).factorial : ℝ) * Real.exp u := by ring
        _ ≤ Real.exp u * Real.exp u := by gcongr
        _ = Real.exp (2 * u) := by rw [← Real.exp_add, two_mul]
        _ ≤ (n : ℝ) ^ 3 := hn3
    exact_mod_cast key
  · rw [hk2, tubeMu, mul_div_assoc]
    gcongr
    linarith
  · rw [hk2, tubeMu, mul_left_comm]
    gcongr
    linarith
  · have hlk : Real.log (tubeFreq lam n u) ≤ Real.log u := Real.log_le_log hk0 hku
    have hcl : 1 ≤ c₀ * Real.log u := by
      have g1 : 1 / c₀ ≤ Real.log u := by
        rw [Real.le_log_iff_exp_le hu0]
        exact huexp
      rw [div_le_iff₀ hc₀] at g1
      linarith
    have hbc : lam * n * Real.log u ≤ c₀ * Real.sqrt u := by
      calc lam * n * Real.log u ≤ lam * n * Real.log u * (c₀ * Real.log u) :=
            le_mul_of_one_le_right (by positivity) hcl
        _ = c₀ * (lam * n * Real.log u ^ 2) := by ring
        _ ≤ c₀ * Real.sqrt u := by gcongr
    calc (lam * n) ^ 2 * Real.log (tubeFreq lam n u) ≤ (lam * n) ^ 2 * Real.log u := by gcongr
      _ = lam * n * (lam * n * Real.log u) := by ring
      _ ≤ lam * n * (c₀ * Real.sqrt u) := by gcongr
      _ = c₀ * tubeFreq lam n u := by
          unfold tubeFreq
          ring
  · intro v hv
    have e : tubeMu n lam v - tubeMu n lam u = (lam * n) ^ 2 * (v - u) := by
      unfold tubeMu
      ring
    rw [e, abs_mul, abs_of_pos hb2]
    refine (mul_le_mul_of_nonneg_left hv hb2.le).trans_eq ?_
    unfold tubeFreq
    field_simp

/-- The side `n = ⌊u^{3/10} / λ⌋` of §73.3 [tube:level]. -/
def tubeSide (lam u : ℝ) : ℕ := ⌊u ^ (3 / 10 : ℝ) / lam⌋₊

/-- The side of §73.3 [tube:level] is in the range of Theorem 31 [tube:thm], with
`b ≍ u^{3/10}`. -/
theorem tubeSide_range {ds : ℝ} (hds : 0 < ds) (v : ℝ) : ∃ u₀ : ℝ, 1 < u₀ ∧ v ≤ u₀ ∧
    ∀ lam u : ℝ, 0 < lam → u₀ ≤ u → u ≤ edgeShift lam →
      TubeRange ds v lam u (tubeSide lam u) ∧
        u ^ (3 / 10 : ℝ) / 2 ≤ lam * tubeSide lam u ∧
        lam * tubeSide lam u ≤ u ^ (3 / 10 : ℝ) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).def
    (Real.sqrt_pos.2 hds)
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1 h
  refine ⟨max (max u₁ 16) v, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 16)
    ((le_max_right _ _).trans (le_max_left _ _)), le_max_right _ _, ?_⟩
  intro lam u hlam hu huc
  simp only [max_le_iff] at hu
  obtain ⟨⟨hu1, hu16⟩, huv⟩ := hu
  have hu0 : 0 < u := by linarith
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlam1 : lam < 1 := by
    have g1 : u ≤ -Real.log lam / (2 * Real.pi) := scale_edge_shift_log lam ▸ huc
    rw [le_div_iff₀ (by positivity)] at g1
    have g2 : Real.log lam < 0 := by nlinarith [Real.pi_pos, mul_pos hu0 Real.pi_pos]
    exact (Real.log_neg_iff hlam).1 g2
  have hx2 : 2 ≤ u ^ (3 / 10 : ℝ) := by
    have g1 : (16 : ℝ) ^ (3 / 10 : ℝ) = 2 ^ (6 / 5 : ℝ) := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ (6 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      _ = 16 ^ (3 / 10 : ℝ) := g1.symm
      _ ≤ u ^ (3 / 10 : ℝ) := Real.rpow_le_rpow (by norm_num) hu16 (by norm_num)
  have hhi : lam * tubeSide lam u ≤ u ^ (3 / 10 : ℝ) := by
    have g1 : (tubeSide lam u : ℝ) ≤ u ^ (3 / 10 : ℝ) / lam := Nat.floor_le (by positivity)
    rw [le_div_iff₀ hlam] at g1
    linarith
  have hlo : u ^ (3 / 10 : ℝ) / 2 ≤ lam * tubeSide lam u := by
    have g1 : u ^ (3 / 10 : ℝ) / lam < (tubeSide lam u : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hlam] at g1
    nlinarith
  have hlog : Real.log u ^ 2 ≤ ds * u ^ (1 / 5 : ℝ) := by
    have g1 := hu₁ u hu1
    rw [Real.norm_of_nonneg hlu.le, Real.norm_of_nonneg (by positivity)] at g1
    calc Real.log u ^ 2 ≤ (Real.sqrt ds * u ^ (1 / 10 : ℝ)) ^ 2 := by gcongr
      _ = ds * u ^ (1 / 5 : ℝ) := by
          rw [mul_pow, Real.sq_sqrt hds.le, ← Real.rpow_natCast (u ^ (1 / 10 : ℝ)),
            ← Real.rpow_mul hu0.le]
          norm_num
  refine ⟨⟨hlam, huv, huc, ?_, ?_⟩, hlo, hhi⟩
  · linarith
  · refine hhi.trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc u ^ (3 / 10 : ℝ) * Real.log u ^ 2 ≤ u ^ (3 / 10 : ℝ) * (ds * u ^ (1 / 5 : ℝ)) := by
          gcongr
      _ = ds * Real.sqrt u := by
          rw [mul_left_comm, ← Real.rpow_add hu0, Real.sqrt_eq_rpow]
          norm_num

/-- One step on the plane multiplies the alternating sign by the sign of the edge, §73.1
[tube:fourier]. -/
private theorem scale_stagger_step {sg : ℝ} (hsg : IsEdgeSign sg) (x y : Plane)
    (h : x.1 + x.2 = y.1 + y.2 + 1 ∨ x.1 + x.2 = y.1 + y.2 - 1) :
    stagger sg x = sg * stagger sg y := by
  have h1 : Odd (x.1 + x.2) ↔ ¬Odd (y.1 + y.2) := by
    rw [Int.odd_iff, Int.odd_iff]
    omega
  rcases hsg with rfl | rfl
  · have : ¬(1 : ℝ) = -1 := by norm_num
    simp [stagger, this]
  · simp only [stagger, h1, true_and]
    by_cases h2 : Odd (y.1 + y.2) <;> simp [h2]

/-- The change of frame of §73.1 [tube:fourier] at one site: an eigenvalue equation at the scaled
energy `u` becomes `(K - μ) w = 0` for the function with the alternating sign removed. -/
private theorem scale_site {sg lam u : ℝ} (hsg : IsEdgeSign sg) (n : ℕ) [NeZero n]
    (ω : Plane → ℝ)
    (ψ : Plane → ℂ) (x : Plane)
    (h : planeApply (invDisorder lam) (fun y => sg * ω y) ψ x =
      (branchEnergy sg lam u : ℂ) * ψ x) :
    (n : ℂ) ^ 2 * (((4 + lam ^ 2 * tubeConst n : ℝ) : ℂ) * (stagger sg x * ψ x) -
        planeApply (invDisorder lam) ω (fun y => stagger sg y * ψ y) x) -
      (tubeMu n lam u : ℂ) * (stagger sg x * ψ x) = 0 := by
  have h1 : stagger sg (x + (1, 0)) = sg * stagger sg x :=
    scale_stagger_step hsg _ _ (Or.inl (by simp only [Prod.fst_add, Prod.snd_add]; omega))
  have h2 : stagger sg (x - (1, 0)) = sg * stagger sg x :=
    scale_stagger_step hsg _ _ (Or.inr (by simp only [Prod.fst_sub, Prod.snd_sub]; omega))
  have h3 : stagger sg (x + (0, 1)) = sg * stagger sg x :=
    scale_stagger_step hsg _ _ (Or.inl (by simp only [Prod.fst_add, Prod.snd_add]; omega))
  have h4 : stagger sg (x - (0, 1)) = sg * stagger sg x :=
    scale_stagger_step hsg _ _ (Or.inr (by simp only [Prod.fst_sub, Prod.snd_sub]; omega))
  have hsg2 : (sg : ℂ) * sg = 1 := by
    rcases hsg with rfl | rfl <;> norm_num
  simp only [planeApply, branchEnergy, shiftedEdge] at h
  simp only [planeApply, h1, h2, h3, h4, tubeMu]
  push_cast at h ⊢
  linear_combination (-((n : ℂ) ^ 2) * sg * stagger sg x) * h +
    (-((n : ℂ) ^ 2 * stagger sg x * ψ x *
      (4 + (lam : ℂ) ^ 2 * edgeShift lam - (lam : ℂ) ^ 2 * u -
        (ω x : ℂ) / (Real.sqrt (invDisorder lam) : ℂ)))) * hsg2

/-- A state on a torus at the scaled energy `u`, read on the plane with the alternating sign removed
at the lower edge, solves `(K - μ) w = 0` on every square, §73.1 [tube:fourier]. No condition on the
sides. -/
theorem tubeEq_of_torus {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) {l : ℕ} [NeZero l]
    {V : Site l → ℝ} {ψ : Site l → ℂ} {u : ℝ}
    (h : TorusState (invDisorder lam) (fun x => sg * V x) (branchEnergy sg lam u) ψ)
    (n : ℕ) [NeZero n] (z : Plane) (x₀ : Site l) :
    TubeEq lam n (tubeMu n lam u) z (torusPull x₀ V)
      (fun x => stagger sg x * ψ (x₀.1 + (x.1 : ZMod l), x₀.2 + (x.2 : ZMod l))) 0 := by
  intro x _
  refine scale_site hsg n (torusPull x₀ V)
    (fun y => ψ (x₀.1 + (y.1 : ZMod l), x₀.2 + (y.2 : ZMod l))) x ?_
  set X : Site l := (x₀.1 + (x.1 : ZMod l), x₀.2 + (x.2 : ZMod l)) with hX
  have h0 := congrFun h.1 X
  have hhop : (hopping l).mulVec ψ X =
      ψ (X + (1, 0)) + ψ (X - (1, 0)) + ψ (X + (0, 1)) + ψ (X - (0, 1)) := by
    simp [hopping, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  rw [hamiltonian, Matrix.add_mulVec, Pi.add_apply, hhop, Matrix.mulVec_diagonal, Pi.smul_apply,
    smul_eq_mul] at h0
  have e1 : (x₀.1 + ((x + (1, 0)).1 : ZMod l), x₀.2 + ((x + (1, 0)).2 : ZMod l)) =
      X + (1, 0) := by
    ext <;> simp [hX, add_assoc]
  have e2 : (x₀.1 + ((x - (1, 0)).1 : ZMod l), x₀.2 + ((x - (1, 0)).2 : ZMod l)) =
      X - (1, 0) := by
    ext <;> simp [hX, add_sub_assoc]
  have e3 : (x₀.1 + ((x + (0, 1)).1 : ZMod l), x₀.2 + ((x + (0, 1)).2 : ZMod l)) =
      X + (0, 1) := by
    ext <;> simp [hX, add_assoc]
  have e4 : (x₀.1 + ((x - (0, 1)).1 : ZMod l), x₀.2 + ((x - (0, 1)).2 : ZMod l)) =
      X - (0, 1) := by
    ext <;> simp [hX, add_sub_assoc]
  simp only [planeApply, e1, e2, e3, e4, torusPull, ← hX]
  exact h0

/-- A state on the plane at the scaled energy `u`, with the alternating sign removed at the lower
edge, solves `(K - μ) w = 0` on every square, §73.1 [tube:fourier]. -/
theorem tubeEq_of_plane {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) {ω : Plane → ℝ}
    {ψ : Plane → ℂ} {u : ℝ}
    (h : PlaneState (invDisorder lam) (fun x => sg * ω x) (branchEnergy sg lam u) ψ)
    (n : ℕ) [NeZero n] (z : Plane) :
    TubeEq lam n (tubeMu n lam u) z ω (fun x => stagger sg x * ψ x) 0 := by
  intro x _
  exact scale_site hsg n ω ψ x (h.1.2.2 x)

/-- An inequality of two measures on the parts of a set in small intervals around its points holds
on all its Borel subsets: the energies of §73.4 [tube:annulus] are treated in intervals on which `μ`
changes by at most `k/2`. -/
theorem tube_le_of_cells {Λ ν : Measure ℝ} {S : Set ℝ} {r : ℝ} (hr : 0 < r)
    (h : ∀ v ∈ S, ∀ I ⊆ S, MeasurableSet I → (∀ u ∈ I, |u - v| ≤ r) → Λ I ≤ ν I) {I : Set ℝ}
    (hI : I ⊆ S) (hIm : MeasurableSet I) : Λ I ≤ ν I := by
  set J : ℤ → Set ℝ := fun j => I ∩ Set.Ico ((j : ℝ) * r) (((j : ℝ) + 1) * r) with hJ
  have hJf : ∀ j u, u ∈ J j ↔ u ∈ I ∧ ⌊u / r⌋ = j := fun j u => by
    simp only [hJ, Set.mem_inter_iff, Set.mem_Ico, Int.floor_eq_iff, le_div_iff₀ hr,
      div_lt_iff₀ hr]
  have hJm : ∀ j, MeasurableSet (J j) := fun j => hIm.inter measurableSet_Ico
  have hJd : Pairwise (Function.onFun Disjoint J) := fun i j hij =>
    Set.disjoint_left.2 fun u hu hv =>
      hij (((hJf i u).1 hu).2.symm.trans ((hJf j u).1 hv).2)
  have hJU : ⋃ j, J j = I := by
    ext u
    simp [hJf]
  have hle : ∀ j, Λ (J j) ≤ ν (J j) := by
    intro j
    rcases (J j).eq_empty_or_nonempty with he | ⟨v, hv⟩
    · simp [he]
    rw [hJf] at hv
    refine h v (hI hv.1) (J j) (fun u hu => hI ((hJf j u).1 hu).1) (hJm j) fun u hu => ?_
    have e : ⌊u / r⌋ = ⌊v / r⌋ := ((hJf j u).1 hu).2.trans hv.2.symm
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor e
    rw [← sub_div, abs_div, abs_of_pos hr, div_lt_one hr] at h1
    exact h1.le
  rw [← hJU, measure_iUnion hJd hJm, measure_iUnion hJd hJm]
  exact tsum_le_tsum hle

end AndersonEdge
