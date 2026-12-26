module

public import AndersonEdge.MainDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The comparisons of exponents in Theorem 34 and Corollary 35

The elementary inequalities behind (74.3) [up:radius] and (74.4) [flow:radius], for the scaled
radius `x = λ R` and `s = c_λ - δ/λ²` large. The constant `c > 0` is the one of
(68.8) [disp:lower:7].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- The scaled radii of (74.4) [flow:radius] are at most polynomial in `s`: if
`R ≤ κ (√s/λ) (w/γ)^{1/6}` and `0 < w ≤ 2 B`, then `λ R ≤ κ (2 B)^{1/6} s^{2/3}`. -/
theorem scaled_radius_le {lam κ s w B R : ℝ} (hlam : 0 < lam) (hκ : 0 < κ) (hs : 1 ≤ s)
    (hw : 0 < w) (hwB : w ≤ 2 * B)
    (hR : R ≤ κ * (Real.sqrt s / lam) * (w / widthGamma s) ^ (1 / 6 : ℝ)) :
    lam * R ≤ κ * (2 * B) ^ (1 / 6 : ℝ) * s ^ (2 / 3 : ℝ) := by
  have hs0 : 0 < s := by linarith
  have hlog := Real.log_nonneg hs
  have hg : 1 / s ≤ widthGamma s := by
    rw [widthGamma]
    gcongr
    linarith
  have hg0 : 0 < widthGamma s := lt_of_lt_of_le (by positivity) hg
  have h1 : w / widthGamma s ≤ 2 * B * s := by
    rw [div_le_iff₀ hg0]
    have h2 : 1 ≤ s * widthGamma s := by
      rw [div_le_iff₀ hs0] at hg
      linarith
    nlinarith
  have h3 : (w / widthGamma s) ^ (1 / 6 : ℝ) ≤ (2 * B) ^ (1 / 6 : ℝ) * s ^ (1 / 6 : ℝ) := by
    rw [← Real.mul_rpow (by linarith) hs0.le]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  calc lam * R ≤ lam * (κ * (Real.sqrt s / lam) * (w / widthGamma s) ^ (1 / 6 : ℝ)) := by gcongr
    _ = κ * Real.sqrt s * (w / widthGamma s) ^ (1 / 6 : ℝ) := by field_simp
    _ ≤ κ * Real.sqrt s * ((2 * B) ^ (1 / 6 : ℝ) * s ^ (1 / 6 : ℝ)) := by gcongr
    _ = κ * (2 * B) ^ (1 / 6 : ℝ) * s ^ (2 / 3 : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (2 / 3 : ℝ) = 1 / 2 + 1 / 6 by norm_num, Real.rpow_add hs0]
        ring

/-- A power of `s` is below `e^{.29 c (s - B + 1)}` for large `s`: the radii `x ≤ √s` of
(74.3) [up:radius] and `x ≤ a s^{2/3}` of (74.4) [flow:radius] satisfy the condition on the radius
in (68.8) [disp:lower:7] on every strip. -/
theorem radii_row {c : ℝ} (hc : 0 < c) (a p B : ℝ) : ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
    a * s ^ p ≤ Real.exp (0.29 * (c * (s - B + 1))) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (0.29 * c) (by positivity)).const_mul
    (a * Real.exp (0.29 * (c * (B - 1))))
  rw [mul_zero] at h1
  obtain ⟨s₀, h2⟩ := Filter.eventually_atTop.1 (h1.eventually (ge_mem_nhds one_pos))
  refine ⟨max s₀ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun s hs => ?_⟩
  have h3 := h2 s ((le_max_left _ _).trans hs)
  have h4 : 0 < Real.exp (0.29 * (c * (s - B + 1))) := Real.exp_pos _
  have h5 := mul_le_mul_of_nonneg_right h3 h4.le
  rw [one_mul] at h5
  refine le_trans (le_of_eq ?_) h5
  have h6 : Real.exp (0.29 * (c * (B - 1))) * Real.exp (-(0.29 * c) * s) *
      Real.exp (0.29 * (c * (s - B + 1))) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
    ring
  calc a * s ^ p = a * s ^ p * (Real.exp (0.29 * (c * (B - 1))) * Real.exp (-(0.29 * c) * s) *
        Real.exp (0.29 * (c * (s - B + 1)))) := by rw [h6, mul_one]
    _ = _ := by ring

/-- The exceptional mass `O_B(e^{-39 c s})` in the proof of (74.4) [flow:radius] tends to zero. -/
theorem mass_row {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (B : ℝ) : ∃ s₀ : ℝ, 1 < s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → Real.exp (39 * (c * (B - 1))) * Real.exp (-39 * (c * s)) ≤ ε := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (39 * c) (by positivity)).const_mul
    (Real.exp (39 * (c * (B - 1))))
  rw [mul_zero] at h1
  obtain ⟨s₀, h2⟩ := Filter.eventually_atTop.1 (h1.eventually (ge_mem_nhds hε))
  refine ⟨max s₀ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun s hs => ?_⟩
  have h3 := h2 s ((le_max_left _ _).trans hs)
  rwa [Real.rpow_zero, one_mul, show -(39 * c) * s = -39 * (c * s) by ring] at h3

/-- The middle range `e^{-c s} ≤ x` of (74.3) [up:radius]: `e^{-39 c s + O_J(1)}` is at most
`C_J (x/√s)^{2/3}`. -/
theorem middle_row {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (a : ℝ) : ∃ s₀ : ℝ, 1 < s₀ ∧
    ∀ s x : ℝ, s₀ ≤ s → Real.exp (-(c * s)) ≤ x →
      a * Real.exp (-39 * (c * s)) ≤ C * (x / Real.sqrt s) ^ (2 / 3 : ℝ) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 3) (115 / 3 * c)
    (by positivity)).const_mul a
  rw [mul_zero] at h1
  obtain ⟨s₀, h2⟩ := Filter.eventually_atTop.1 (h1.eventually (ge_mem_nhds hC))
  refine ⟨max s₀ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun s x hs hx => ?_⟩
  have h3 := h2 s ((le_max_left _ _).trans hs)
  have hs0 : 0 < s := by linarith [(le_max_right s₀ 2).trans hs]
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hp : 0 < s ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hs0 _
  have h4 : Real.exp (-(2 / 3 * (c * s))) / s ^ (1 / 3 : ℝ) ≤ (x / Real.sqrt s) ^ (2 / 3 : ℝ) := by
    rw [Real.div_rpow ((Real.exp_pos _).le.trans hx) hsq.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hs0.le, show (1 / 2 * (2 / 3) : ℝ) = 1 / 3 by norm_num]
    refine div_le_div_of_nonneg_right ?_ hp.le
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (Real.exp_pos _).le hx (by norm_num))
    rw [← Real.exp_mul]
    congr 1
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 hC.le)
  rw [mul_div_assoc', le_div_iff₀ hp]
  have h5 : Real.exp (-39 * (c * s)) =
      Real.exp (-(115 / 3 * c) * s) * Real.exp (-(2 / 3 * (c * s))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc a * Real.exp (-39 * (c * s)) * s ^ (1 / 3 : ℝ)
      = a * (s ^ (1 / 3 : ℝ) * Real.exp (-(115 / 3 * c) * s)) *
          Real.exp (-(2 / 3 * (c * s))) := by rw [h5]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- The low range `x ≤ e^{-c s}` of (74.3) [up:radius]: `C_J (1 + s)² x²` is at most
`C_J (x/√s)^{2/3}`. -/
theorem low_row {c C a : ℝ} (hc : 0 < c) (hC : 0 < C) (ha : 0 ≤ a) (B : ℝ) :
    ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s x : ℝ, s₀ ≤ s → 0 ≤ x → x ≤ Real.exp (-(c * s)) →
      a * (s + B) ^ 2 * x ^ 2 ≤ C * (x / Real.sqrt s) ^ (2 / 3 : ℝ) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (7 / 3) (4 / 3 * c)
    (by positivity)).const_mul (a * (1 + |B|) ^ 2)
  rw [mul_zero] at h1
  obtain ⟨s₀, h2⟩ := Filter.eventually_atTop.1 (h1.eventually (ge_mem_nhds hC))
  refine ⟨max s₀ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun s x hs hx0 hx => ?_⟩
  have h3 := h2 s ((le_max_left _ _).trans hs)
  have hs2 : 2 ≤ s := (le_max_right s₀ 2).trans hs
  have hs0 : 0 < s := by linarith
  have hp : 0 < s ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hs0 _
  have hxp : 0 ≤ x ^ (2 / 3 : ℝ) := Real.rpow_nonneg hx0 _
  have h4 : (x / Real.sqrt s) ^ (2 / 3 : ℝ) = x ^ (2 / 3 : ℝ) / s ^ (1 / 3 : ℝ) := by
    rw [Real.div_rpow hx0 (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hs0.le,
      show (1 / 2 * (2 / 3) : ℝ) = 1 / 3 by norm_num]
  have h5 : x ^ 2 ≤ x ^ (2 / 3 : ℝ) * Real.exp (-(4 / 3 * c) * s) := by
    have h6 : x ^ 2 = x ^ (2 / 3 : ℝ) * x ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add_of_nonneg hx0 (by norm_num) (by norm_num), ← Real.rpow_natCast]
      norm_num
    rw [h6]
    refine mul_le_mul_of_nonneg_left ?_ hxp
    refine (Real.rpow_le_rpow hx0 hx (by norm_num)).trans_eq ?_
    rw [← Real.exp_mul]
    congr 1
    ring
  have h7 : (s + B) ^ 2 ≤ (1 + |B|) ^ 2 * s ^ 2 := by
    rw [← mul_pow]
    refine sq_le_sq' ?_ ?_ <;> nlinarith [abs_nonneg B, neg_abs_le B, le_abs_self B]
  have h8 : s ^ 2 * s ^ (1 / 3 : ℝ) = s ^ (7 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs0]
    norm_num
  rw [h4, mul_div_assoc', le_div_iff₀ hp]
  calc a * (s + B) ^ 2 * x ^ 2 * s ^ (1 / 3 : ℝ)
      ≤ a * ((1 + |B|) ^ 2 * s ^ 2) * (x ^ (2 / 3 : ℝ) * Real.exp (-(4 / 3 * c) * s)) *
          s ^ (1 / 3 : ℝ) := by gcongr
    _ = a * (1 + |B|) ^ 2 * (s ^ (7 / 3 : ℝ) * Real.exp (-(4 / 3 * c) * s)) *
          x ^ (2 / 3 : ℝ) := by rw [← h8]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hxp

end AndersonEdge
