module

public import AndersonEdge.Profile.Tail
public import AndersonEdge.Profile.Vague

/-!
# The density at both edges

The clauses of Theorem 3 [th:density] that belong to §9 [density], for the one function `ρ` of
(2.10) [eq:D], and the cumulative form at both edges.
-/

@[expose] public section

open MeasureTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- A function given by the formula of (2.10) [eq:D] for the laws `Z` and `Y` is the profile of
these two laws. -/
private lemma main_profile_eq {ρ : ℝ → ℝ} {Z Y : ProbabilityMeasure ℝ}
    (h : ∀ v : ℝ, ρ v = 1 / (4 * Real.pi) *
      (((Z : Measure ℝ).prod (Y : Measure ℝ)) {p | p.1 - p.2 ≤ v}).toReal) :
    ρ = edgeProfile Z Y := funext h

/-- A limit of `μ_h` on the plane at the upper edge is also the limit at the edge of either sign,
§9 [density]. -/
private lemma main_both_edges {sg : ℝ} (hsg : IsEdgeSign sg) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {z : ℝ≥0∞} (h : Tendsto (fun h : ℝ => edgeTotal Space.plane 1 h f) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun h : ℝ => edgeTotal Space.plane sg h f) (𝓝[>] 0) (𝓝 z) := by
  rcases hsg with rfl | rfl
  · exact h
  · refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (edgeTotal_lower hx hf).symm

/-- There is exactly one function `ρ` of (2.10) [eq:D]. -/
theorem edgeDensity_unique : ∃! ρ : ℝ → ℝ, IsEdgeDensity ρ := by
  obtain ⟨Z, hZ, -⟩ := shiftLaw_exists
  obtain ⟨Y, hY⟩ := bridgeLimit_exists
  refine ⟨edgeProfile Z Y, ⟨Z, Y, hZ, hY, fun _ => by rw [edgeProfile]⟩, ?_⟩
  rintro ρ ⟨Z', Y', hZ', hY', h⟩
  rw [main_profile_eq h, shiftLaw_unique hZ' hZ, bridgeLimit_unique hY' hY]

/-- The function `ρ` of (2.10) [eq:D] increases strictly from zero to `a`, is real analytic and has
the expansion (9.2) [disp:density:2]. -/
theorem edgeDensity_shape {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) :
    StrictMono ρ ∧ AnalyticOnNhd ℝ ρ Set.univ ∧ Tendsto ρ atBot (𝓝 0) ∧
      Tendsto ρ atTop (𝓝 (1 / (4 * Real.pi))) ∧
      (fun v => ρ v - (1 / (4 * Real.pi) - (1 / (4 * Real.pi)) ^ 2 / v)) =o[atTop]
        (fun v => v⁻¹) := by
  obtain ⟨Z, Y, hZ, hY, h⟩ := hρ
  rw [main_profile_eq h]
  obtain ⟨-, -, h1, h2⟩ := edgeProfile_limits Z Y
  exact ⟨edgeProfile_strictMono hZ Y, edgeProfile_analytic hZ Y, h1, h2,
    edgeProfile_expand hZ (bridgeLimit_moments hY).1⟩

/-- (9.1) [disp:density:1] on the plane at both edges, in the form of Theorem 3 [th:density]. -/
theorem edgeDensity_vague {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) {sg : ℝ} (hsg : IsEdgeSign sg)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (h0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun lam : ℝ => ENNReal.ofReal (invDisorder lam) *
        Space.plane.total (invDisorder lam) Set.univ
          fun E => ENNReal.ofReal (f (invDisorder lam * (shiftedEdge lam - sg * E))))
      (𝓝[>] 0) (𝓝 (∫⁻ v, ENNReal.ofReal (f v * ρ v))) := by
  obtain ⟨Z, Y, hZ, hY, h⟩ := hρ
  rw [main_profile_eq h]
  exact main_both_edges hsg hf.measurable.ennreal_ofReal (density_vague hZ hY hf hs h0)

/-- (9.1) [disp:density:1] at both edges for the cumulative measure, in the form of
§74 [pow:sec]. -/
theorem edgeDensity_cumulative {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) {sg : ℝ} (hsg : IsEdgeSign sg)
    (v : ℝ) :
    Tendsto (fun h : ℝ => edgeTotal Space.plane sg h ((Set.Iic v).indicator 1)) (𝓝[>] 0)
        (𝓝 (∫⁻ x in Set.Iic v, ENNReal.ofReal (ρ x))) ∧
      ∫⁻ x in Set.Iic v, ENNReal.ofReal (ρ x) ≠ ∞ := by
  obtain ⟨Z, Y, hZ, hY, h⟩ := hρ
  rw [main_profile_eq h]
  exact ⟨main_both_edges hsg (measurable_one.indicator measurableSet_Iic)
    (density_cumulative hZ hY v).1, (density_cumulative hZ hY v).2⟩

end AndersonEdge
