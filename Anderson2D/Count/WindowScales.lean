module

public import Anderson2D.MainDefs
public import Anderson2D.Scales

/-!
# Scales across a shrinking window

The height `h(v) = 1 + log_+ (1/(|v| + M⁻¹))` of (2.3) [bulk:scale] is at most `1 + log M`, so
`log M = o(K_v)` uniformly in the energy; on the enlarged window `|v − E| ≤ 2(a+1)/K_E` the
scales `K_v` and `K_E` are comparable, (48.1) [win:scales]; and for large `M` the windows
centred in the bulk `I_κ` lie in `I_{κ/2}`.
-/

@[expose] public section

noncomputable section

namespace Anderson2D

/-- The height is at most `1 + log M` for `M ≥ 1`. -/
theorem height_le_one_add_log {M : ℝ} (hM : 1 ≤ M) (v : ℝ) :
    height M v ≤ 1 + Real.log M := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hden : 0 < |v| + M⁻¹ := add_pos_of_nonneg_of_pos (abs_nonneg v) (inv_pos.mpr hM0)
  have hle : 1 / (|v| + M⁻¹) ≤ M := by
    rw [div_le_iff₀ hden, mul_add, mul_inv_cancel₀ hM0.ne']
    exact le_add_of_nonneg_left (mul_nonneg hM0.le (abs_nonneg v))
  exact add_le_add le_rfl
    (max_le (Real.log_le_log (div_pos one_pos hden) hle) (Real.log_nonneg hM))

/-- `log M = o(K_v)` uniformly in the energy. -/
theorem log_le_mul_scale {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ v : ℝ, Real.log M ≤ ε * scale M v := by
  refine ⟨max ((20 / ε) ^ 2) 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun M hM v => ?_⟩
  have hM2 : 2 ≤ M := (le_max_right _ _).trans hM
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hlog : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hsqrt : 20 ≤ Real.sqrt M * ε :=
    (div_le_iff₀ hε).mp (Real.le_sqrt_of_sq_le ((le_max_left _ _).trans hM))
  have hsq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0.le
  -- the fourth root `s` of `M` satisfies `log s ≤ s - 1` and `log M = 4 log s`
  set s := Real.sqrt (Real.sqrt M) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hM0)
  have hss : s * s = Real.sqrt M := Real.mul_self_sqrt (Real.sqrt_nonneg M)
  have hlogs : Real.log s = Real.log M / 4 := by
    rw [hs, Real.log_sqrt (Real.sqrt_nonneg M), Real.log_sqrt hM0.le]
    ring
  have hfour : Real.log M ≤ 4 * s - 4 := by
    have := Real.log_le_sub_one_of_pos hs0
    linarith
  have hh : 0 < height M v := lt_of_lt_of_le zero_lt_one (one_le_height M v)
  have hhs : height M v ≤ 4 * s :=
    (height_le_one_add_log hM1 v).trans (by linarith)
  have hprod : Real.log M * height M v ≤ (4 * s) * (4 * s) :=
    mul_le_mul (by linarith) hhs hh.le (by linarith)
  have hfin : (4 * s) * (4 * s) ≤ ε * M := by
    have h1 : 16 * Real.sqrt M ≤ (Real.sqrt M * ε) * Real.sqrt M :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg M)
    calc (4 * s) * (4 * s) = 16 * (s * s) := by ring
      _ = 16 * Real.sqrt M := by rw [hss]
      _ ≤ (Real.sqrt M * ε) * Real.sqrt M := h1
      _ = ε * (Real.sqrt M * Real.sqrt M) := by ring
      _ = ε * M := by rw [hsq]
  unfold scale
  rw [← mul_div_assoc, le_div_iff₀ hh]
  exact hprod.trans hfin

/-- If `|w| + M⁻¹ ≤ 2 (|u| + M⁻¹)`, then the height at `u` is at most twice the height at `w`. -/
private theorem window_height_le_two_mul {M u w : ℝ} (hM : 0 < M)
    (h : |w| + M⁻¹ ≤ 2 * (|u| + M⁻¹)) : height M u ≤ 2 * height M w := by
  have hu : 0 < |u| + M⁻¹ := add_pos_of_nonneg_of_pos (abs_nonneg u) (inv_pos.mpr hM)
  have hw : 0 < |w| + M⁻¹ := add_pos_of_nonneg_of_pos (abs_nonneg w) (inv_pos.mpr hM)
  have hinv : 1 / (|u| + M⁻¹) ≤ 2 * (1 / (|w| + M⁻¹)) := by
    rw [mul_one_div, div_le_div_iff₀ hu hw, one_mul]
    exact h
  have hlog : Real.log (1 / (|u| + M⁻¹)) ≤ Real.log 2 + Real.log (1 / (|w| + M⁻¹)) := by
    rw [← Real.log_mul two_ne_zero (div_pos one_pos hw).ne']
    exact Real.log_le_log (div_pos one_pos hu) hinv
  have htwo : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have htwo0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hmax : max (Real.log (1 / (|u| + M⁻¹))) 0 ≤
      Real.log 2 + max (Real.log (1 / (|w| + M⁻¹))) 0 :=
    max_le (hlog.trans (add_le_add le_rfl (le_max_left _ _)))
      (add_nonneg htwo0 (le_max_right _ _))
  have h1 := one_le_height M w
  unfold height at h1 ⊢
  linarith

/-- For `M ≥ e (6a+7)⁴` one has `log (6(a+1)(1 + log M) + 1) ≤ (1 + log M)/2`. -/
private theorem window_log_le_half {a M : ℝ} (ha : 0 < a)
    (hM : Real.exp 1 * (6 * a + 7) ^ 4 ≤ M) :
    Real.log (6 * (a + 1) * (1 + Real.log M) + 1) ≤ (1 + Real.log M) / 2 := by
  have hb : (0 : ℝ) < 6 * a + 7 := by linarith
  have hthr : 0 < Real.exp 1 * (6 * a + 7) ^ 4 := mul_pos (Real.exp_pos 1) (pow_pos hb 4)
  have hlogM : 1 + 4 * Real.log (6 * a + 7) ≤ Real.log M := by
    have h := Real.log_le_log hthr hM
    rw [Real.log_mul (Real.exp_ne_zero 1) (pow_pos hb 4).ne', Real.log_exp, Real.log_pow] at h
    exact_mod_cast h
  have hlogb : 0 ≤ Real.log (6 * a + 7) := Real.log_nonneg (by linarith)
  set L := 1 + Real.log M with hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hCL : 6 * (a + 1) * L + 1 ≤ (6 * a + 7) * L := by
    have : (6 * a + 7) * L = 6 * (a + 1) * L + L := by ring
    linarith
  have hCL0 : 0 < 6 * (a + 1) * L + 1 := by
    have : 0 ≤ 6 * (a + 1) * L := mul_nonneg (by linarith) hL0.le
    linarith
  have h1 : Real.log (6 * (a + 1) * L + 1) ≤ Real.log (6 * a + 7) + Real.log L := by
    rw [← Real.log_mul hb.ne' hL0.ne']
    exact Real.log_le_log hCL0 hCL
  have h2 : Real.log L ≤ L / 4 - 1 + Real.log 4 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hL0 (four_pos : (0 : ℝ) < 4))
    rw [Real.log_div hL0.ne' four_ne_zero] at h
    linarith
  have h4 : Real.log 4 ≤ 3 / 2 := by
    rw [Real.log_le_iff_le_exp four_pos]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- (48.1) [win:scales]: on the enlarged window the scales are comparable. -/
theorem scale_window_comparable {a : ℝ} (ha : 0 < a) :
    ∃ A₀ M₀ : ℝ, 1 ≤ A₀ ∧ 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ E v : ℝ,
      |v - E| ≤ 2 * (a + 1) / scale M E →
        scale M E / A₀ ≤ scale M v ∧ scale M v ≤ A₀ * scale M E := by
  have hthr1 : 1 < Real.exp 1 * (6 * a + 7) ^ 4 :=
    one_lt_mul_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) (one_le_pow₀ (by linarith))
  refine ⟨2, Real.exp 1 * (6 * a + 7) ^ 4, one_le_two, hthr1, fun M hM E v hv => ?_⟩
  have hM1 : 1 ≤ M := hthr1.le.trans hM
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hhE : 0 < height M E := lt_of_lt_of_le zero_lt_one (one_le_height M E)
  have hhv : 0 < height M v := lt_of_lt_of_le zero_lt_one (one_le_height M v)
  have hdiv : ∀ c : ℝ, c / scale M E = c * height M E / M := fun c => by
    rw [scale, div_div_eq_mul_div]
  rw [hdiv] at hv
  -- the two heights are within a factor two of each other
  have hheights : height M v ≤ 2 * height M E ∧ height M E ≤ 2 * height M v := by
    have htri1 : |v| ≤ |E| + |v - E| := by
      have := abs_add_le E (v - E)
      rwa [add_sub_cancel] at this
    have htri2 : |E| ≤ |v| + |v - E| := by
      have := abs_add_le v (E - v)
      rwa [add_sub_cancel, abs_sub_comm E v] at this
    have hinv : 0 ≤ M⁻¹ := inv_nonneg.mpr hM0.le
    by_cases hE : 4 * (a + 1) * height M E / M < |E|
    · have hhalf : |v - E| ≤ |E| / 2 := by
        have : 2 * (a + 1) * height M E / M = 4 * (a + 1) * height M E / M / 2 := by ring
        linarith
      have hE0 := abs_nonneg E
      have hv0 := abs_nonneg v
      exact ⟨window_height_le_two_mul hM0 (by linarith),
        window_height_le_two_mul hM0 (by linarith)⟩
    · have hE' : |E| ≤ 4 * (a + 1) * height M E / M := not_lt.mp hE
      set L := 1 + Real.log M with hL
      have hEL : height M E ≤ L := height_le_one_add_log hM1 E
      have hvL : height M v ≤ L := height_le_one_add_log hM1 v
      have hEsmall : |E| ≤ 6 * (a + 1) * L / M := by
        refine hE'.trans (div_le_div_of_nonneg_right ?_ hM0.le)
        exact mul_le_mul (by linarith) hEL hhE.le (by linarith)
      have hvsmall : |v| ≤ 6 * (a + 1) * L / M := by
        have h6 : |E| + |v - E| ≤ 6 * (a + 1) * height M E / M := by
          have : 6 * (a + 1) * height M E / M =
              4 * (a + 1) * height M E / M + 2 * (a + 1) * height M E / M := by ring
          linarith
        refine htri1.trans (h6.trans (div_le_div_of_nonneg_right ?_ hM0.le))
        exact mul_le_mul_of_nonneg_left hEL (by linarith)
      have hlow : ∀ u : ℝ, |u| ≤ 6 * (a + 1) * L / M → L ≤ 2 * height M u := by
        intro u hu
        have hden : 0 < |u| + M⁻¹ :=
          add_pos_of_nonneg_of_pos (abs_nonneg u) (inv_pos.mpr hM0)
        have hCL0 : 0 < 6 * (a + 1) * L + 1 := by
          have hL0 : 0 ≤ L := add_nonneg zero_le_one (Real.log_nonneg hM1)
          have : 0 ≤ 6 * (a + 1) * L := mul_nonneg (by linarith) hL0
          linarith
        have hup : |u| + M⁻¹ ≤ (6 * (a + 1) * L + 1) / M := by
          rw [add_div, one_div]
          exact add_le_add hu le_rfl
        have hrec : M / (6 * (a + 1) * L + 1) ≤ 1 / (|u| + M⁻¹) := by
          have h := one_div_le_one_div_of_le hden hup
          rwa [one_div_div] at h
        have hlog := Real.log_le_log (div_pos hM0 hCL0) hrec
        rw [Real.log_div hM0.ne' hCL0.ne'] at hlog
        have hhalf : Real.log (6 * (a + 1) * L + 1) ≤ L / 2 := window_log_le_half ha hM
        have hmax := hlog.trans (le_max_left _ 0)
        unfold height
        linarith
      have h1 := hlow E hEsmall
      have h2 := hlow v hvsmall
      exact ⟨by linarith, by linarith⟩
  obtain ⟨hvE, hEv⟩ := hheights
  unfold scale
  constructor
  · rw [div_div, div_le_div_iff_of_pos_left hM0 (mul_pos hhE two_pos) hhv, mul_comm]
    exact hvE
  · rw [← mul_div_assoc, div_le_div_iff₀ hhv hhE]
    have := mul_le_mul_of_nonneg_left hEv hM0.le
    linarith

/-- For large `M` every window centred in `I_κ` lies in `I_{κ/2}`. -/
theorem energyWindow_subset_bulk {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) :
    ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ E ∈ bulk κ, energyWindow M a E ⊆ bulk (κ / 2) := by
  refine ⟨max ((4 * a / κ) ^ 2) 2, lt_of_lt_of_le one_lt_two (le_max_right _ _),
    fun M hM E hE x hx => ?_⟩
  have hM2 : 2 ≤ M := (le_max_right _ _).trans hM
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hsqrt : 4 * a ≤ Real.sqrt M * κ :=
    (div_le_iff₀ hκ).mp (Real.le_sqrt_of_sq_le ((le_max_left _ _).trans hM))
  have hsq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0.le
  have hr0 : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM0
  have hheight : height M E ≤ 2 * Real.sqrt M := by
    have h1 := height_le_one_add_log hM1 E
    have h2 := Real.log_le_sub_one_of_pos hr0
    rw [Real.log_sqrt hM0.le] at h2
    linarith
  have hwidth : a / scale M E ≤ κ / 2 := by
    rw [scale, div_div_eq_mul_div, div_le_iff₀ hM0]
    have h1 : a * height M E ≤ a * (2 * Real.sqrt M) := mul_le_mul_of_nonneg_left hheight ha.le
    have h2 : (4 * a) * Real.sqrt M ≤ (Real.sqrt M * κ) * Real.sqrt M :=
      mul_le_mul_of_nonneg_right hsqrt hr0.le
    have h3 : (Real.sqrt M * κ) * Real.sqrt M = κ * M := by
      rw [mul_comm (Real.sqrt M) κ, mul_assoc, hsq]
    linarith
  obtain ⟨hE1, hE2⟩ := hE
  obtain ⟨hx1, hx2⟩ := hx
  exact ⟨by linarith, by linarith⟩

end Anderson2D
end
