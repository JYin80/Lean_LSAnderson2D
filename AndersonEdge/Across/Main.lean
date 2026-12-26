module

public import AndersonEdge.Across.Cells
public import AndersonEdge.Across.Lower

/-!
# The lower radius bound across meshes

The conclusions of §68 [lower]: (68.6) [disp:lower:5] and the two bounds of (68.8) [disp:lower:7]
with one choice of `c_*` and of the cutoffs, in the region of Theorem 1 [th:scales] (i).
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The second bound of (68.8) [disp:lower:7] with the constant `c = c_*` and the cutoffs `lam₀`,
`u₀`, `d₀`: with `T = c u` the states with `λ r ≤ e^{.29T}` are at most the fraction `e^{-37T}` of
`ν` in every Borel window of the strip `[u - 1, u + 1]`. -/
def SmallRatioAt (c lam₀ u₀ d₀ : ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ sg, IsEdgeSign sg → ∀ u : ℝ, u₀ ≤ u →
    lam ^ 2 * (u - edgeShift lam) ≤ d₀ → ∀ I ⊆ Set.Icc (u - 1) (u + 1), MeasurableSet I →
    ∀ X : Space, X.SideGE (3 * Real.exp (6 * (c * (u + 1))) / lam) →
      X.intensity (invDisorder lam) (branchSet sg lam I)
          (Space.ind fun _ r => lam * r ≤ Real.exp (0.29 * (c * u))) ≤
        ENNReal.ofReal (Real.exp (-37 * (c * u))) *
          X.total (invDisorder lam) (branchSet sg lam I) fun _ => 1

/-- The conclusions of §68 [lower] with one tuple of constants: (68.6) [disp:lower:5] and the two
bounds of (68.8) [disp:lower:7], with fixed cutoffs as in the last paragraph of §68. -/
def AcrossBounds : Prop :=
  ∃ c lam₀ u₀ d₀ : ℝ, 0 < c ∧ c < 1 / 10 ∧ 0 < lam₀ ∧ 0 < d₀ ∧ LowerDensityAt c lam₀ u₀ d₀ ∧
    SmallRadiusAt c lam₀ u₀ d₀ ∧ SmallRatioAt c lam₀ u₀ d₀

/-- The second bound of (68.8) [disp:lower:7] from the first one and (68.6) [disp:lower:5]:
`-39 + 1.5 ≤ -37`. A null window is allowed. -/
theorem smallRatio_of {c lam₀ u₀ d₀ : ℝ} (hc : 0 < c) (hu₀ : 0 ≤ u₀)
    (h : LowerDensityAt c lam₀ u₀ d₀) (h' : SmallRadiusAt c lam₀ u₀ d₀) :
    SmallRatioAt c lam₀ u₀ d₀ := by
  intro lam hlam hlam' sg hsg u hu hd I hI hIm X hX
  refine (h' lam hlam hlam' sg hsg u hu hd I hI hIm X hX).trans ?_
  refine le_trans ?_ (mul_le_mul_right (h lam hlam hlam' sg hsg u hu hd I hI hIm X hX) _)
  rw [← mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _) (volume I),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have : 0 ≤ c * u := mul_nonneg hc.le (hu₀.trans hu)
  calc lam ^ 2 * Real.exp (-39 * (c * u)) ≤
      lam ^ 2 * Real.exp (-37 * (c * u) + -1.5 * (c * u)) := by gcongr; linarith
    _ = _ := by rw [Real.exp_add]; ring

/-- The cutoffs of the three bounds may be shrunk. -/
theorem SmallRadiusAt.mono {c lam₀ u₀ d₀ lam₁ u₁ d₁ : ℝ} (h : SmallRadiusAt c lam₀ u₀ d₀)
    (hl : lam₁ ≤ lam₀) (hu : u₀ ≤ u₁) (hd : d₁ ≤ d₀) : SmallRadiusAt c lam₁ u₁ d₁ :=
  fun lam h0 h1 sg hsg u h2 h3 => h lam h0 (h1.trans hl) sg hsg u (hu.trans h2) (h3.trans hd)

/-- The cutoffs of (68.6) [disp:lower:5] may be shrunk. -/
theorem LowerDensityAt.mono {c lam₀ u₀ d₀ lam₁ u₁ d₁ : ℝ} (h : LowerDensityAt c lam₀ u₀ d₀)
    (hl : lam₁ ≤ lam₀) (hu : u₀ ≤ u₁) (hd : d₁ ≤ d₀) : LowerDensityAt c lam₁ u₁ d₁ :=
  fun lam h0 h1 sg hsg u h2 h3 => h lam h0 (h1.trans hl) sg hsg u (hu.trans h2) (h3.trans hd)

/-- **§68 [lower], the conclusion**: (68.6) [disp:lower:5] and (68.8) [disp:lower:7] with fixed
cutoffs, from Proposition 15 [pr:lower]. -/
theorem acrossBounds_of_lower (h : LowerStmt) : AcrossBounds := by
  obtain ⟨c, hc, hc', us₀, d₁, hd₁, hrow⟩ := hostStmt_of_lower h
  obtain ⟨l1, u1, hl1, h1⟩ := lowerDensity hc hc' hd₁ hrow
  obtain ⟨l2, u2, hl2, h2⟩ := smallRadius hc hc' hd₁ hrow
  have h1' : LowerDensityAt c (min l1 l2) (max 0 (max u1 u2)) d₁ :=
    h1.mono (min_le_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) le_rfl
  have h2' : SmallRadiusAt c (min l1 l2) (max 0 (max u1 u2)) d₁ :=
    h2.mono (min_le_right _ _) ((le_max_right _ _).trans (le_max_right _ _)) le_rfl
  exact ⟨c, min l1 l2, max 0 (max u1 u2), d₁, hc, hc', lt_min hl1 hl2, hd₁, h1', h2',
    smallRatio_of hc (le_max_left _ _) h1' h2'⟩

/-- The first bound of (68.8) [disp:lower:7] in the form that Theorem 34 [up:thm] reads. -/
theorem smallRadiusBound_of_across (h : AcrossBounds) : SmallRadiusBound := by
  obtain ⟨c, lam₀, u₀, d₀, hc, hc', hl, hd, -, h, -⟩ := h
  exact ⟨c, lam₀, u₀, d₀, hc, hc', hl, hd, h⟩

end AndersonEdge
