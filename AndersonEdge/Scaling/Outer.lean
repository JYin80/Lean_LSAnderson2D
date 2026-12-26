module

public import AndersonEdge.Plane.Rare
public import AndersonEdge.Profile.Main
public import AndersonEdge.Heat.Total
public import AndersonEdge.Count.Branch

/-!
# The two ends of the density

The rate `-2/κ_GN` of the density of (2.10) [eq:D] at the outer end from Theorem 6 [main:rare], and
its bounds from above and from below, (69.1) [disp:limit:1].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- The density of (2.10) [eq:D] is positive and below `1/(4π)`. -/
private theorem outer_density_range {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) (v : ℝ) :
    0 < ρ v ∧ ρ v < 1 / (4 * Real.pi) := by
  obtain ⟨hm, -, h0, h1, -⟩ := edgeDensity_shape hρ
  constructor
  · exact (le_of_tendsto h0 ((eventually_le_atBot (v - 1)).mono fun x hx =>
      hm.monotone hx)).trans_lt (hm (by linarith))
  · exact (hm (show v < v + 1 by linarith)).trans_le
      (ge_of_tendsto h1 ((eventually_ge_atTop (v + 1)).mono fun x hx => hm.monotone hx))

/-- The measure of a window at the mesh is that of its physical set. -/
private theorem outer_window_total {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (X : Space)
    {s : Set ℝ} (hs : MeasurableSet s) :
    edgeTotal X sg h (s.indicator 1) = ENNReal.ofReal (invDisorder h) *
      X.total (invDisorder h) (branchSet sg h s) (fun _ => 1) := by
  rw [edgeTotal]
  refine congrArg (ENNReal.ofReal (invDisorder h) * ·) ?_
  have hJ : MeasurableSet (branchSet sg h s) :=
    (measurableSet_branchSet_iff hsg hh s).2 hs
  have e : ∀ E, (s.indicator 1 (edgeCoord sg h E) : ℝ≥0∞) = (branchSet sg h s).indicator 1 E := by
    intro E
    have h1 : E ∈ branchSet sg h s ↔ edgeCoord sg h E ∈ s := mem_branchSet_iff hsg hh s E
    by_cases hE : E ∈ branchSet sg h s
    · rw [Set.indicator_of_mem hE, Set.indicator_of_mem (h1.1 hE)]
      simp only [Pi.one_apply]
    · rw [Set.indicator_of_notMem hE, Set.indicator_of_notMem fun h => hE (h1.2 h)]
  obtain ⟨ρ, hρ, -, hX⟩ := X.exists_density (M := invDisorder h) (by unfold invDisorder; positivity)
  rw [hX _ _ hJ measurable_const, hX _ _ MeasurableSet.univ (by
    simp only [e]; exact measurable_one.indicator hJ), Measure.restrict_univ,
    ← lintegral_indicator hJ]
  refine lintegral_congr fun E => ?_
  rw [e E]
  by_cases hE : E ∈ branchSet sg h s
  · rw [Set.indicator_of_mem hE, Set.indicator_of_mem hE]
    simp only [Pi.one_apply]
  · rw [Set.indicator_of_notMem hE, Set.indicator_of_notMem hE, zero_mul]

/-- Two-sided bounds of the measures of a window at small meshes pass to the density. -/
private theorem outer_window_limit {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) {a b : ℝ} (hab : a < b)
    {c : ℝ} (hc : 0 ≤ c) :
    ((∀ᶠ h : ℝ in 𝓝[>] 0, ENNReal.ofReal (c * (b - a)) ≤
      edgeTotal Space.plane 1 h ((Set.Ioc a b).indicator 1)) → c ≤ ρ b) ∧
    ((∀ᶠ h : ℝ in 𝓝[>] 0, edgeTotal Space.plane 1 h ((Set.Ioc a b).indicator 1) ≤
      ENNReal.ofReal (c * (b - a))) → ρ a ≤ c) := by
  obtain ⟨hm, -, -, -, -⟩ := edgeDensity_shape hρ
  have hpos := fun v => (outer_density_range hρ v).1
  obtain ⟨ta, fa⟩ := edgeDensity_cumulative hρ (Or.inl rfl) a
  obtain ⟨tb, -⟩ := edgeDensity_cumulative hρ (Or.inl rfl) b
  have hmeas : Measurable fun x => ENNReal.ofReal (ρ x) := hm.monotone.measurable.ennreal_ofReal
  have hU : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := Set.Iic_union_Ioc_eq_Iic hab.le
  have hdis : Disjoint (Set.Iic a) (Set.Ioc a b) := Set.Iic_disjoint_Ioc le_rfl
  have hF : ∫⁻ x in Set.Iic b, ENNReal.ofReal (ρ x) = (∫⁻ x in Set.Iic a, ENNReal.ofReal (ρ x)) +
      ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (ρ x) := by
    rw [← hU, lintegral_union measurableSet_Ioc hdis]
  have hμ : ∀ᶠ h : ℝ in 𝓝[>] 0, edgeTotal Space.plane 1 h ((Set.Iic b).indicator 1) =
      edgeTotal Space.plane 1 h ((Set.Iic a).indicator 1) +
        edgeTotal Space.plane 1 h ((Set.Ioc a b).indicator 1) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    obtain ⟨μ, h1, -, -⟩ := edgeTotal_measure Space.plane (Or.inl rfl) hh
    rw [h1 _ (measurable_one.indicator measurableSet_Iic),
      h1 _ (measurable_one.indicator measurableSet_Iic),
      h1 _ (measurable_one.indicator measurableSet_Ioc), lintegral_indicator_one measurableSet_Iic,
      lintegral_indicator_one measurableSet_Iic, lintegral_indicator_one measurableSet_Ioc,
      ← hU, measure_union hdis measurableSet_Ioc]
  have hv : volume (Set.Ioc a b) = ENNReal.ofReal (b - a) := Real.volume_Ioc
  constructor
  · intro H
    have h1 : (∫⁻ x in Set.Iic a, ENNReal.ofReal (ρ x)) + ENNReal.ofReal (c * (b - a)) ≤
        ∫⁻ x in Set.Iic b, ENNReal.ofReal (ρ x) := by
      refine le_of_tendsto_of_tendsto (ta.add tendsto_const_nhds) tb ?_
      filter_upwards [H, hμ] with h h1 h2
      rw [h2]; gcongr
    rw [hF] at h1
    have h2 := (ENNReal.add_le_add_iff_left fa).1 h1
    have h3 : ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (ρ x) ≤ ENNReal.ofReal (ρ b * (b - a)) := by
      rw [ENNReal.ofReal_mul (hpos b).le, ← hv, ← setLIntegral_const]
      exact setLIntegral_mono measurable_const fun x hx =>
        ENNReal.ofReal_le_ofReal (hm.monotone hx.2)
    have h4 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hpos b).le (by linarith))).1 (h2.trans h3)
    exact le_of_mul_le_mul_right h4 (by linarith)
  · intro H
    have h1 : ∫⁻ x in Set.Iic b, ENNReal.ofReal (ρ x) ≤
        (∫⁻ x in Set.Iic a, ENNReal.ofReal (ρ x)) + ENNReal.ofReal (c * (b - a)) := by
      refine le_of_tendsto_of_tendsto tb (ta.add tendsto_const_nhds) ?_
      filter_upwards [H, hμ] with h h1 h2
      rw [h2]; gcongr
    rw [hF] at h1
    have h2 := (ENNReal.add_le_add_iff_left fa).1 h1
    have h3 : ENNReal.ofReal (ρ a * (b - a)) ≤ ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (ρ x) := by
      rw [ENNReal.ofReal_mul (hpos a).le, ← hv, ← setLIntegral_const]
      exact setLIntegral_mono hmeas fun x hx => ENNReal.ofReal_le_ofReal (hm.monotone hx.1.le)
    have h4 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (by linarith))).1 (h3.trans h2)
    exact le_of_mul_le_mul_right h4 (by linarith)

/-- The two bounds of the density of (2.10) [eq:D] at `-s` for large `s`, from Theorem 6
[main:rare] on the plane. -/
private theorem outer_bounds {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      Real.exp (-(2 / gnConst + ε) * s) ≤ ρ (-s) ∧
        ρ (-s) ≤ Real.exp (-(2 / gnConst - ε) * s) := by
  obtain ⟨⟨Q, hQ⟩, hrare⟩ := rare_holds
  obtain ⟨_, _, h₀, hh₀, δ, hδ, s₀, S, hs₀, H⟩ := hrare Q hQ ε hε
  refine ⟨s₀, hs₀, fun s hs => ?_⟩
  have hs0 : 0 < s := hs₀.trans_le hs
  have hsm : ∀ᶠ h : ℝ in 𝓝[>] 0, h * Real.sqrt s ≤ h₀ := by
    have h1 : Tendsto (fun h : ℝ => h * Real.sqrt s) (𝓝[>] 0) (𝓝 (0 * Real.sqrt s)) :=
      ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at h1
    exact h1.eventually_le_const hh₀
  -- windows near `-s`
  have win : ∀ a b : ℝ, a < b → -s - δ * s ≤ a → b ≤ -s + δ * s → ∀ᶠ h : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (Real.exp (-(2 / gnConst + ε) * s) * (b - a)) ≤
        edgeTotal Space.plane 1 h ((Set.Ioc a b).indicator 1) ∧
      edgeTotal Space.plane 1 h ((Set.Ioc a b).indicator 1) ≤
        ENNReal.ofReal (Real.exp (-(2 / gnConst - ε) * s) * (b - a)) := by
    intro a b hab ha hb
    filter_upwards [self_mem_nhdsWithin, hsm] with h hh hhs
    have hh : 0 < h := hh
    have hvol : volume (branchSet 1 h (Set.Ioc a b)) = ENNReal.ofReal (h ^ 2 * (b - a)) := by
      rw [volume_branchSet (Or.inl rfl) hh, Real.volume_Ioc, ENNReal.ofReal_mul (by positivity)]
    have hh2 : 0 < h ^ 2 := by positivity
    obtain ⟨h1, h2, -⟩ := H h s hh hs hhs 1 (Or.inl rfl) (branchSet 1 h (Set.Ioc a b))
      ((measurableSet_branchSet_iff (Or.inl rfl) hh _).2 measurableSet_Ioc)
      (by rw [hvol]; exact ENNReal.ofReal_pos.2 (mul_pos hh2 (by linarith))) (by
        rintro E ⟨v, hv, rfl⟩
        have e : 1 * branchEnergy 1 h v - (shiftedEdge h + h ^ 2 * s) = -(h ^ 2 * (v + s)) := by
          unfold branchEnergy; ring
        rw [e, abs_neg, abs_mul, abs_of_pos hh2, mul_left_comm]
        gcongr
        rw [abs_le]; constructor <;> linarith [hv.1, hv.2]) Space.plane trivial
    rw [outer_window_total (Or.inl rfl) hh _ measurableSet_Ioc]
    have hM : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal (x * (b - a)) = ENNReal.ofReal (invDisorder h) *
        (ENNReal.ofReal x * volume (branchSet 1 h (Set.Ioc a b))) := fun x hx => by
      rw [hvol, ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul (by unfold invDisorder; positivity)]
      refine congrArg ENNReal.ofReal ?_
      unfold invDisorder; field_simp
    rw [hM _ (Real.exp_nonneg _), hM _ (Real.exp_nonneg _)]
    exact ⟨mul_le_mul_right h1 _, mul_le_mul_right h2 _⟩
  have hd : 0 < δ * s := by positivity
  constructor
  · refine (outer_window_limit hρ (a := -s - δ * s) (b := -s) (by linarith)
      (Real.exp_nonneg _)).1 ?_
    exact (win _ _ (by linarith) le_rfl (by linarith)).mono fun h h1 => h1.1
  · refine (outer_window_limit hρ (a := -s) (b := -s + δ * s) (by linarith)
      (Real.exp_nonneg _)).2 ?_
    exact (win _ _ (by linarith) (by linarith) le_rfl).mono fun h h1 => h1.2

/-- **The outer rate**, last clause of Theorem 3 [th:density]: `s⁻¹ log ρ(-s) → -2/κ_GN`, from
Theorem 6 [main:rare] on the plane and (9.1) [disp:density:1]. -/
theorem edgeDensity_outer {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) :
    Tendsto (fun s : ℝ => s⁻¹ * Real.log (ρ (-s))) atTop (𝓝 (-2 / gnConst)) := by
  have hpos := fun v => (outer_density_range hρ v).1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s₀, hs₀, H⟩ := outer_bounds hρ (ε := ε / 2) (by positivity)
  refine ⟨s₀, fun s hs => ?_⟩
  have hs0 : 0 < s := hs₀.trans_le hs
  obtain ⟨h1, h2⟩ := H s hs
  have k1 := (Real.le_log_iff_exp_le (hpos (-s))).2 h1
  have k2 := (Real.log_le_iff_le_exp (hpos (-s))).2 h2
  rw [Real.dist_eq, abs_lt]
  have e : s⁻¹ * Real.log (ρ (-s)) = Real.log (ρ (-s)) / s := by ring
  rw [e, neg_div]
  constructor
  · have : -(2 / gnConst + ε / 2) ≤ Real.log (ρ (-s)) / s := (le_div_iff₀ hs0).2 k1
    linarith
  · have : Real.log (ρ (-s)) / s ≤ -(2 / gnConst - ε / 2) := (div_le_iff₀ hs0).2 k2
    linarith

/-- "`ρ(-s) ≥ e^{-Cs}` for every `C > 2/κ_GN` and all sufficiently large `s`",
§69.5 [ss:limit:5]. -/
theorem edgeDensity_outer_ge {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) {C : ℝ} (hC : 2 / gnConst < C) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → Real.exp (-(C * s)) ≤ ρ (-s) := by
  have hpos := fun v => (outer_density_range hρ v).1
  have h1 := (edgeDensity_outer hρ).eventually_const_le
    (show -C < -2 / gnConst by rw [neg_div]; linarith)
  obtain ⟨s₀, h2⟩ := eventually_atTop.1 h1
  refine ⟨max s₀ 1, by positivity, fun s hs => ?_⟩
  have hs0 : 0 < s := one_pos.trans_le ((le_max_right _ _).trans hs)
  have h3 := h2 s ((le_max_left _ _).trans hs)
  rw [inv_mul_eq_div, le_div_iff₀ hs0] at h3
  exact (Real.le_log_iff_exp_le (hpos _)).1 (by linarith)

/-- The density is positive, at least `ρ(0)` for `v ≥ 0`, and below `1/(4π)`, §69.5 [ss:limit:5]. -/
theorem edgeDensity_bounds {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) :
    0 < ρ 0 ∧ (∀ v : ℝ, 0 ≤ v → ρ 0 ≤ ρ v) ∧ ∀ v, 0 < ρ v ∧ ρ v < 1 / (4 * Real.pi) := by
  obtain ⟨hm, -⟩ := edgeDensity_shape hρ
  exact ⟨(outer_density_range hρ 0).1, fun v hv => hm.monotone hv, outer_density_range hρ⟩

/-- The lower bound of (69.1) [disp:limit:1] for the density of (2.10) [eq:D]. -/
theorem edgeDensity_ge {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ v : ℝ, c * Real.exp (-(C * |v|)) ≤ ρ v := by
  obtain ⟨hm, -⟩ := edgeDensity_shape hρ
  have hpos := fun v => (outer_density_range hρ v).1
  have hκ := gnConst_pos
  obtain ⟨s₀, hs₀, h⟩ := edgeDensity_outer_ge hρ (C := 2 / gnConst + 1) (by linarith)
  have hC : 0 < 2 / gnConst + 1 := by positivity
  refine ⟨min (ρ (-s₀)) 1, 2 / gnConst + 1, lt_min (hpos _) one_pos, hC, fun v => ?_⟩
  rcases le_total (-s₀) v with hv | hv
  · calc _ ≤ ρ (-s₀) * 1 := by
          have := (hpos (-s₀)).le
          gcongr
          · exact min_le_left _ _
          · exact Real.exp_le_one_iff.2 (by have := abs_nonneg v; nlinarith)
      _ ≤ ρ v := by rw [mul_one]; exact hm.monotone hv
  · have h1 := h (-v) (by linarith)
    rw [neg_neg] at h1
    have e : |v| = -v := abs_of_nonpos (by linarith)
    rw [e]
    calc _ ≤ 1 * Real.exp (-((2 / gnConst + 1) * -v)) := by gcongr; exact min_le_right _ _
      _ ≤ _ := by rwa [one_mul]

end AndersonEdge
