module

public import Anderson2D.Statement.Plane
public import Anderson2D.Statement.Fractional
public import Anderson2D.Spectral.Measurable
public import Anderson2D.Count.LargeState
public import Anderson2D.Count.Fraction
public import Anderson2D.Count.SmallState
public import Anderson2D.Native.Interval1
public import Anderson2D.PathWarm.Defs
public import Anderson2D.Spectral.VariationTorus
public import Anderson2D.Count.RowPhysical
public import Anderson2D.Count.ShortField
public import Anderson2D.Count.WindowDensity
public import Anderson2D.Count.TorusCount

/-!
# The bulk theorem from the sharp estimate

Theorem 1 [thm:bulk] from the two rows of Proposition 19 [prop:sharp].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal
open Anderson2D.Native Anderson2D.Sharp Anderson2D.Flow Anderson2D.Spatial Anderson2D.Boundary

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-- Theorem 1 [thm:bulk] from the two rows of Proposition 19 [prop:sharp]. -/
theorem bulkTheorem_of_sharp (hT : ∀ κ : ℝ, 0 < κ → κ < 4 → SharpEntryHyp κ)
    (hS : ∀ κ a : ℝ, 0 < κ → κ < 4 → 0 < a → SharpSpectralHyp κ a) : BulkTheorem := by
  have h₁ : FractionalTarget := fractionalTarget_of_sharp hT
  have h₂ : TorusVariationTarget := variationTorus_target_of_fractional h₁
  have hR : RowTarget := rowTarget_of_spectral hS
  have h₃ : TorusCountTarget :=
    torusCountTarget_of_row h₂ hR (torusDensity_of_shortField shortFieldHyp_of_clean)
  exact bulkTheorem_of_targets h₁ h₂ h₃ (planeTarget_of_torus h₂ h₃ hR)

/-! ### Checks -/

/- Every clause at one point, from the two rows: `κ = a = B = 1`, disorder
`max M₀ (exp 12)`, energy `0`; the counts on a torus of side `n > 1` with
`exp (scale M 0) ≤ n`; decay and variation on the side-7 torus at the sites `(0, 0)` and
`(3, 2)`, with `J = [-1, 1]`; and the plane clauses. -/
example (hT : ∀ κ : ℝ, 0 < κ → κ < 4 → SharpEntryHyp κ)
    (hS : ∀ κ a : ℝ, 0 < κ → κ < 4 → 0 < a → SharpSpectralHyp κ a) :
    ∃ cLow cHigh c C C₀ M : ℝ, 0 < cLow ∧ cLow < cHigh ∧ 0 < c ∧ 0 < C ∧ 0 < C₀ ∧
      Real.exp 12 ≤ M ∧
      (∃ (n : ℕ) (_ : NeZero n), 1 < n ∧ countBound n M 1 0 cLow cHigh c C) ∧
      greenBound M 0 c C C₀ ((0, 0) : Site 7) (3, 2) ∧
      variationBound M c C C₀ (Set.Icc (-1) 1) ((0, 0) : Site 7) (3, 2) ∧
      planeClauses 1 1 cLow cHigh c C C₀ M := by
  obtain ⟨cLow, cHigh, c, C, C₀, M₀, hl, hlh, hc, hC, hC₀, -, hM⟩ :=
    bulkTheorem_of_sharp hT hS 1 1 1 one_pos (by norm_num) one_pos one_pos
  obtain ⟨hcount, hgreen, hvar, hplane⟩ := hM (max M₀ (Real.exp 12)) (le_max_left _ _)
  have h0 : (0 : ℝ) ∈ bulk 1 := by constructor <;> norm_num
  have hJ : Set.Icc (-1 : ℝ) 1 ⊆ bulk 1 := Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hscale : 0 < scale (max M₀ (Real.exp 12)) 0 :=
    div_pos (lt_of_lt_of_le (Real.exp_pos 12) (le_max_right _ _))
      (add_pos_of_pos_of_nonneg one_pos (le_max_right _ _))
  have hn : 1 < ⌈Real.exp (1 * scale (max M₀ (Real.exp 12)) 0)⌉₊ := by
    rw [Nat.lt_ceil, Nat.cast_one, one_mul]
    exact Real.one_lt_exp_iff.2 hscale
  have : NeZero ⌈Real.exp (1 * scale (max M₀ (Real.exp 12)) 0)⌉₊ :=
    ⟨(zero_lt_one.trans hn).ne'⟩
  exact ⟨cLow, cHigh, c, C, C₀, _, hl, hlh, hc, hC, hC₀, le_max_right _ _,
    ⟨_, this, hn, hcount 0 h0 _ (Nat.le_ceil _)⟩, hgreen 0 h0 _ _ _,
    hvar _ _ _ _ measurableSet_Icc hJ, hplane⟩

end Anderson2D

#print axioms Anderson2D.bulkTheorem_of_sharp
