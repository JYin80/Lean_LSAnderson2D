module

public import Anderson2D.Evol.Inverse
public import Anderson2D.Evol.Passive

/-!
# The free gap data on a range of sizes

Lemma 3 [fr:gap] at every size in `[𝔪^{1/3}, 𝔪]` (the trial-grid frame of §13.10) in the window
`|E| ≤ 𝔪^{−.003}` of Proposition 7 at even side `l ≥ 𝔪⁴`: `FreeGapRange l 𝔪 E c C` with constants
`c, C` independent of `𝔪`, `l` and `E`.
-/

@[expose] public section

open Anderson2D Anderson2D.Evol

noncomputable section

namespace Anderson2D.Stage

/-- The free gap data at every size in `[𝔪^{1/3}, 𝔪]` in the window `|E| ≤ 𝔪^{−.003}` at even
side `l ≥ 𝔪⁴`, from Lemma 3 at each size. -/
theorem freeGapRange_window : ∃ c C 𝔪₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 4 ≤ (l : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-(0.003 : ℝ)) → FreeGapRange l 𝔪 E c C := by
  obtain ⟨c, C, 𝔪g, hc, hC, hg⟩ := freeGapHyp_window
  refine ⟨c, C, max 1 (max 𝔪g 1 ^ (3 : ℝ)), hc, hC, fun 𝔪 h𝔪 l _ hev hl E hE => ?_⟩
  intro 𝔪' h1 h2 m' hm'
  have h𝔪1 : 1 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪pos : 0 < 𝔪 := lt_of_lt_of_le one_pos h𝔪1
  have hcube : max 𝔪g 1 ≤ 𝔪 ^ (1 / 3 : ℝ) := by
    have h3 : max 𝔪g 1 ^ (3 : ℝ) ≤ 𝔪 := (le_max_right _ _).trans h𝔪
    calc max 𝔪g 1 = (max 𝔪g 1 ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ 𝔪 ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
  have h𝔪'1 : 1 ≤ 𝔪' := (le_max_right _ _).trans (hcube.trans h1)
  have h𝔪'pos : 0 < 𝔪' := lt_of_lt_of_le one_pos h𝔪'1
  have hl' : 𝔪' ^ 4 ≤ (l : ℝ) := (pow_le_pow_left₀ h𝔪'pos.le h2 4).trans hl
  have hE' : |E| ≤ 𝔪' ^ (-(0.003 : ℝ)) :=
    hE.trans (Real.rpow_le_rpow_of_nonpos h𝔪'pos h2 (by norm_num))
  exact hg 𝔪' ((le_max_left _ _).trans (hcube.trans h1)) l hev hl' E hE' m' hm'

end Anderson2D.Stage
