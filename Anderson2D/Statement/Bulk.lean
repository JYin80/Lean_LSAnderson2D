module

public import Anderson2D.Statement.Combination
public import Anderson2D.Statement.PlaneMono
public import Anderson2D.Spectral.Measurable
public import Anderson2D.Plane.HalfMassTest

/-!
# Theorem 1 from the four targets

The fractional-moment, torus-variation, torus-count and plane targets, each with its own
constants, combine into the bulk theorem with one set of constants.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Anderson2D

/-- The four targets together give Theorem 1 [thm:bulk] with one set of constants. -/
theorem bulkTheorem_of_targets (h₁ : FractionalTarget) (h₂ : TorusVariationTarget)
    (h₃ : TorusCountTarget) (h₄ : PlaneTarget) : BulkTheorem := by
  intro κ a B hκ hκ4 ha hB
  obtain ⟨cf, Cf, C₀f, Mf, hcf, hCf, hC₀f, hMf, hf⟩ := h₁ κ hκ hκ4
  obtain ⟨cv, Cv, C₀v, Mv, hcv, -, -, -, hv⟩ := h₂ κ hκ hκ4
  obtain ⟨lt, ut, ct, Ct, Mt, hlt, -, hct, hCt, -, ht⟩ := h₃ κ a B hκ hκ4 ha hB
  obtain ⟨lp, up, cp, Cp, C₀p, Mp, hlp, hlup, hcp, -, -, -, hp⟩ := h₄ κ a hκ hκ4 ha
  -- the smallest rate and lower threshold, the largest constants and upper threshold
  obtain ⟨c, hc, hccf, hccv, hcct, hccp⟩ :
      ∃ c : ℝ, 0 < c ∧ c ≤ cf ∧ c ≤ cv ∧ c ≤ ct ∧ c ≤ cp :=
    ⟨min (min cf cv) (min ct cp), lt_min (lt_min hcf hcv) (lt_min hct hcp),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨C, hCfC, hCvC, hCtC, hCpC⟩ : ∃ C : ℝ, Cf ≤ C ∧ Cv ≤ C ∧ Ct ≤ C ∧ Cp ≤ C :=
    ⟨max (max Cf Cv) (max Ct Cp),
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨C₀, hC₀fC, hC₀vC, hC₀pC⟩ : ∃ C₀ : ℝ, C₀f ≤ C₀ ∧ C₀v ≤ C₀ ∧ C₀p ≤ C₀ :=
    ⟨max C₀f (max C₀v C₀p), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨M₀, hMfM, hMvM, hMtM, hMpM⟩ : ∃ M₀ : ℝ, Mf ≤ M₀ ∧ Mv ≤ M₀ ∧ Mt ≤ M₀ ∧ Mp ≤ M₀ :=
    ⟨max (max Mf Mv) (max Mt Mp),
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨min lt lp, max ut up, c, C, C₀, M₀, lt_min hlt hlp,
    (min_le_right _ _).trans_lt (hlup.trans_le (le_max_right _ _)), hc, hCf.trans_le hCfC,
    hC₀f.trans_le hC₀fC, hMf.trans_le hMfM, fun M hM => ?_⟩
  have hM0 : 0 < M := zero_lt_one.trans (hMf.trans_le (hMfM.trans hM))
  refine ⟨fun E hE l _ hlE => ?_, fun v hvκ l _ x y => ?_, fun l _ x y J hJ hJκ => ?_, ?_⟩
  · exact countBound_mono_constants hM0 hCt.le hcct hCtC
      (countBound_mono_thresholds hM0 (min_le_left _ _) (le_max_left _ _)
        (ht M (hMtM.trans hM) E hE l hlE))
  · exact greenBound_mono (hf M (hMfM.trans hM) v hvκ l x y) hM0.le hc.le hccf hCfC hC₀fC
  · exact variationBound_mono (hv M (hMvM.trans hM) l x y J hJ hJκ) hM0.le hc.le hccv hCvC
      hC₀vC
  · obtain ⟨μ, hker, hvar, hspec, hcount⟩ := hp M (hMpM.trans hM)
    refine ⟨μ, hker, fun x y J hJ hJκ =>
      planeVariationBound_mono (hvar x y J hJ hJκ) hM0.le hc.le hccp hCpC hC₀pC, hspec,
      fun E hE => ?_⟩
    obtain ⟨-, hs, hb⟩ := aemeasurable_planeCounts hM0 a E (min lt lp) (max ut up)
    exact planeCountBound_mono_constants
      (planeCountBound_mono_thresholds (hcount E hE) hM0.le (min_le_right _ _)
        (le_max_right _ _) hs hb) hM0.le hccp hCpC

/-! ### Checks -/

/- Round trip: the four instances of `BulkTheorem` give `BulkTheorem` back. -/
example (h : BulkTheorem) : BulkTheorem := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := targets_of_bulkTheorem h
  exact bulkTheorem_of_targets h₁ h₂ h₃ h₄

/- All clauses at one point: `κ = a = B = 1`, disorder `max M₀ 40`, energy `0`, a torus side
`l > 1` with `exp (scale M 0) ≤ l`, the sites `(0, 0)` and `(1, 0)`, and `J = [-1, 1]`. -/
example (h₁ : FractionalTarget) (h₂ : TorusVariationTarget) (h₃ : TorusCountTarget)
    (h₄ : PlaneTarget) :
    ∃ cLow cHigh c C C₀ M₀ : ℝ, 0 < cLow ∧ cLow < cHigh ∧ 0 < c ∧ 0 < C ∧ 0 < C₀ ∧ 1 < M₀ ∧
      ∃ (l : ℕ) (_ : NeZero l), 1 < l ∧
        countBound l (max M₀ 40) 1 0 cLow cHigh c C ∧
        greenBound (max M₀ 40) 0 c C C₀ ((0, 0) : Site l) (1, 0) ∧
        variationBound (max M₀ 40) c C C₀ (Set.Icc (-1) 1) ((0, 0) : Site l) (1, 0) ∧
        planeClauses 1 1 cLow cHigh c C C₀ (max M₀ 40) := by
  obtain ⟨cLow, cHigh, c, C, C₀, M₀, hl, hlh, hc, hC, hC₀, hM₀, hM⟩ :=
    bulkTheorem_of_targets h₁ h₂ h₃ h₄ 1 1 1 one_pos (by norm_num) one_pos one_pos
  obtain ⟨hcount, hgreen, hvar, hplane⟩ := hM (max M₀ 40) (le_max_left _ _)
  have h0 : (0 : ℝ) ∈ bulk 1 := by constructor <;> norm_num
  have hJ : Set.Icc (-1 : ℝ) 1 ⊆ bulk 1 := Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hscale : 0 < scale (max M₀ 40) 0 :=
    div_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
      (add_pos_of_pos_of_nonneg one_pos (le_max_right _ _))
  have hlt : 1 < ⌈Real.exp (1 * scale (max M₀ 40) 0)⌉₊ := by
    rw [Nat.lt_ceil, Nat.cast_one, one_mul]
    exact Real.one_lt_exp_iff.2 hscale
  have : NeZero ⌈Real.exp (1 * scale (max M₀ 40) 0)⌉₊ := ⟨(zero_lt_one.trans hlt).ne'⟩
  exact ⟨cLow, cHigh, c, C, C₀, M₀, hl, hlh, hc, hC, hC₀, hM₀, _, this, hlt,
    hcount 0 h0 _ (Nat.le_ceil _), hgreen 0 h0 _ _ _,
    hvar _ _ _ _ measurableSet_Icc hJ, hplane⟩

end Anderson2D

#print axioms Anderson2D.bulkTheorem_of_targets
