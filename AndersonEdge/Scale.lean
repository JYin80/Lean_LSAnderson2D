module

public import AndersonEdge.MainDefs

/-!
# Comparison of the energy scales

The inequalities between `u_E`, `K_E` and `𝓛(E)` of §2, and the density factor on the window `I(E)`.
-/

@[expose] public section

namespace AndersonEdge

/-- The density scale `h_b(v)` of §2 is at least one. -/
private lemma one_le_height (M v : ℝ) : 1 ≤ height M v :=
  le_add_of_nonneg_right (le_max_right _ _)

/-- The scaled energy (2.1) [eq:shift] in the variable `M = λ⁻²`. -/
theorem scaledEnergy_eq_edgeU {lam : ℝ} (h : 0 < lam) (E : ℝ) :
    scaledEnergy lam E = edgeU (invDisorder lam) E := by
  have hl : lam ^ 2 ≠ 0 := pow_ne_zero 2 h.ne'
  have hM : invDisorder lam * lam ^ 2 = 1 := inv_mul_cancel₀ hl
  unfold scaledEnergy edgeU shiftedEdge edgeShift
  linear_combination (1 / (4 * Real.pi) * Real.log (invDisorder lam)) * hM

/-- `u_E ≤ K_E`, in the proof of Corollary 4 [th:edge]. -/
theorem edgeU_le_edgeScale {M : ℝ} (hM : 1 ≤ M) (E : ℝ) : edgeU M E ≤ edgeScale M E := by
  have hL : 0 ≤ Real.log M := Real.log_nonneg hM
  have hpi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
  have := div_le_self hL hpi
  unfold edgeU edgeScale
  linarith

/-- `K_E ≤ 4π u_E` on the free band, in the proof of Corollary 4 [th:edge]. -/
theorem edgeScale_le_edgeU {M E : ℝ} (hM : 1 ≤ M) (hE : |E| ≤ 4) :
    edgeScale M E ≤ 4 * Real.pi * edgeU M E := by
  have hpi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
  have hA : 0 ≤ M * (4 - |E|) := mul_nonneg (by linarith) (by linarith)
  have h1 := le_mul_of_one_le_left hA hpi
  have h2 : 4 * Real.pi * (Real.log M / (4 * Real.pi)) = Real.log M :=
    mul_div_cancel₀ _ (by positivity)
  unfold edgeU edgeScale
  rw [mul_add, h2]
  linarith

/-- `|h_b(v) - h_b(E)| ≤ log (1 + h_b(E))` for `v` in `I(E)`, in the proof of Corollary 5
[cor:band]. -/
theorem abs_height_sub_le {M E v : ℝ} (hM : 1 ≤ M) (hv : v ∈ bandWindow M E) :
    |height M v - height M E| ≤ Real.log (1 + height M E) := by
  have hM0 : 0 < M := by linarith
  have hinv : 0 < M⁻¹ := inv_pos.2 hM0
  have hH : 1 ≤ height M E := one_le_height M E
  have hxv : 0 < |v| + M⁻¹ := add_pos_of_nonneg_of_pos (abs_nonneg v) hinv
  have hxE : 0 < |E| + M⁻¹ := add_pos_of_nonneg_of_pos (abs_nonneg E) hinv
  have hd : |v - E| ≤ height M E * M⁻¹ := by
    obtain ⟨⟨h1, h2⟩, -⟩ := hv
    rw [div_eq_mul_inv] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hvE : |v| + M⁻¹ ≤ (1 + height M E) * (|E| + M⁻¹) := by
    have h1 := abs_sub_abs_le_abs_sub v E
    have h2 := mul_nonneg (by linarith : 0 ≤ height M E) (abs_nonneg E)
    linear_combination h1 + hd + h2
  have hEv : |E| + M⁻¹ ≤ (1 + height M E) * (|v| + M⁻¹) := by
    have h1 := abs_sub_abs_le_abs_sub E v
    rw [abs_sub_comm] at h1
    have h2 := mul_nonneg (by linarith : 0 ≤ height M E) (abs_nonneg v)
    linear_combination h1 + hd + h2
  have hH1 : (1 + height M E) ≠ 0 := by positivity
  have l1 := Real.log_le_log hxv hvE
  have l2 := Real.log_le_log hxE hEv
  rw [Real.log_mul hH1 hxE.ne'] at l1
  rw [Real.log_mul hH1 hxv.ne'] at l2
  have key : |Real.log (1 / (|v| + M⁻¹)) - Real.log (1 / (|E| + M⁻¹))|
      ≤ Real.log (1 + height M E) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsub : height M v - height M E
      = max (Real.log (1 / (|v| + M⁻¹))) 0 - max (Real.log (1 / (|E| + M⁻¹))) 0 :=
    add_sub_add_left_eq_sub _ _ _
  rw [hsub]
  exact (abs_max_sub_max_le_abs _ _ _).trans key

/-- `h_b(v)` and `h_b(E)` are comparable for `v` in `I(E)`, in the proof of Corollary 5
[cor:band]. -/
theorem height_comparable {M E v : ℝ} (hM : 1 ≤ M) (hv : v ∈ bandWindow M E) :
    (1 - Real.log 2) * height M E ≤ height M v ∧
      height M v ≤ (1 + Real.log 2) * height M E := by
  have hH : 1 ≤ height M E := one_le_height M E
  have hlog : Real.log (1 + height M E) ≤ Real.log 2 * height M E := by
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (x := 2) two_pos
      linarith
    have h3 := Real.log_le_sub_one_of_pos (x := (1 + height M E) / 2) (by linarith)
    rw [Real.log_div (by positivity) two_ne_zero] at h3
    have h4 := mul_nonneg (by linarith : 0 ≤ height M E - 1) (by linarith : 0 ≤ Real.log 2 - 1 / 2)
    linear_combination h3 + h4
  obtain ⟨h1, h2⟩ := abs_le.1 ((abs_height_sub_le hM hv).trans hlog)
  exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Lower bound of `𝓛(E)` of (2.14) [eq:fullscale] away from the band edge. -/
theorem le_bandScale {d₀ M E : ℝ} (hM : 1 ≤ M) (hE : d₀ / 2 ≤ 4 - |E|) :
    d₀ / 2 * (M / height M E) ≤ bandScale M E := by
  have hH : 0 < height M E := zero_lt_one.trans_le (one_le_height M E)
  have hL : 0 ≤ Real.log M := Real.log_nonneg hM
  have h1 := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ M)
  unfold bandScale edgeScale
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hH]
  linear_combination h1 + hL

/-- Upper bound of `𝓛(E)` of (2.14) [eq:fullscale]. -/
theorem bandScale_le {M E : ℝ} (hM : 1 ≤ M) : bandScale M E ≤ 5 * (M / height M E) := by
  have hH : 0 < height M E := zero_lt_one.trans_le (one_le_height M E)
  have hL : Real.log M ≤ M := Real.log_le_self (by linarith)
  have h1 := mul_nonneg (by linarith : 0 ≤ M) (abs_nonneg E)
  unfold bandScale edgeScale
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hH]
  linear_combination hL + h1

end AndersonEdge
