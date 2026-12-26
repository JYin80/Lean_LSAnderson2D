module

public import AndersonEdge.Profile.Laplace
public import AndersonEdge.Walk.Bridge

/-!
# The bridge variable

The law `Y` of §9 [density]: existence of the limit along all `T → ∞`, uniqueness, the finite first
absolute moment and the transform on an interval, §9.3 [ss:density:3].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- The laws of `Y_T` under the bridge are probability measures, and `Y` is a limit law exactly
when they converge weakly to `Y`, §9.3 [ss:density:3]. -/
private lemma limit_laws : ∃ μ : ℝ≥0 → ProbabilityMeasure ℝ,
    (∀ (T : ℝ≥0) (f : ℝ → ℝ≥0∞), Measurable f →
      ∫⁻ x, f x ∂(μ T : Measure ℝ) = ∫⁻ w, f (bridgeIntegral T w) ∂bridgeLaw T) ∧
    ∀ Y : ProbabilityMeasure ℝ, IsBridgeLimit Y ↔ Tendsto μ atTop (𝓝 Y) := by
  have hm : ∀ T : ℝ≥0, Measurable (bridgeIntegral T) := fun T => (bridgeIntegral_bounds T).1
  have hp : ∀ T : ℝ≥0, IsProbabilityMeasure ((bridgeLaw T).map (bridgeIntegral T)) := fun T =>
    (Measure.isProbabilityMeasure_map_iff (hm T).aemeasurable).2 (bridgeLaw_prob T)
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ≥0 → ProbabilityMeasure ℝ,
      ∀ T : ℝ≥0, (μ T : Measure ℝ) = (bridgeLaw T).map (bridgeIntegral T) :=
    ⟨fun T => ⟨(bridgeLaw T).map (bridgeIntegral T), hp T⟩, fun _ => rfl⟩
  refine ⟨μ, fun T f hf => ?_, fun Y => ?_⟩
  · rw [hμ, lintegral_map hf (hm T)]
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine forall_congr' fun f => ?_
  have h : ∀ T : ℝ≥0, ∫ x, f x ∂(μ T : Measure ℝ) =
      ∫ w, f (bridgeIntegral T w) ∂bridgeLaw T := fun T => by
    rw [hμ, integral_map (hm T).aemeasurable f.continuous.measurable.aestronglyMeasurable]
  simp only [h]

/-- A limit law of `Y_T` with a finite first absolute moment and the transform
`(t/a) e^{-at log t} Z_*(t)` on an interval `(0, δ)`, §9.3 [ss:density:3]. -/
private lemma limit_data : ∃ Y : ProbabilityMeasure ℝ, IsBridgeLimit Y ∧
    Integrable (fun y : ℝ => y) (Y : Measure ℝ) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∃ z : ℝ≥0, Tendsto (fun h : ℝ => heatTrace Space.plane 1 h t) (𝓝[>] 0) (𝓝 (z : ℝ≥0∞)) ∧
        ∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂(Y : Measure ℝ) =
          ENNReal.ofReal (4 * Real.pi * t * Real.exp (-(1 / (4 * Real.pi) * t * Real.log t))) *
            z := by
  classical
  obtain ⟨μ, hμ, hiff⟩ := limit_laws
  obtain ⟨δ, hδ, hlim⟩ := heatTrace_limit
  obtain ⟨C, T₀, -, hb⟩ := bridge_abs_bound
  have hz : ∀ t : ℝ, ∃ z : ℝ≥0, 0 < t → t < δ →
      Tendsto (fun h : ℝ => heatTrace Space.plane 1 h t) (𝓝[>] 0) (𝓝 (z : ℝ≥0∞)) := fun t => by
    by_cases ht : 0 < t ∧ t < δ
    · obtain ⟨z, hz, -⟩ := hlim t ht.1 ht.2
      exact ⟨z, fun _ _ => hz⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
  choose z hz using hz
  have hC : ∀ᶠ T in (atTop : Filter ℝ≥0),
      ∫⁻ x, ENNReal.ofReal |x| ∂(μ T : Measure ℝ) ≤ ENNReal.ofReal C := by
    filter_upwards [eventually_ge_atTop T₀.toNNReal] with T hT
    rw [hμ T (fun x => ENNReal.ofReal |x|) (by fun_prop)]
    exact hb T (Real.toNNReal_le_iff_le_coe.1 hT)
  obtain ⟨Y, hY, h1, h2⟩ := exists_limit_of_laplace (F := (atTop : Filter ℝ≥0)) (μ := μ)
    (C := C) hδ hC
    (m := fun t => ENNReal.ofReal (4 * Real.pi * t *
      Real.exp (-(1 / (4 * Real.pi) * t * Real.log t))) * z t) (fun t ht htδ => by
        refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top, ?_⟩
        refine (bridge_exp_tendsto ht (hz t ht htδ)).congr fun T => ?_
        exact (hμ T (fun x => ENNReal.ofReal (Real.exp (t * x))) (by fun_prop)).symm)
  refine ⟨Y, (hiff Y).2 hY, ⟨by fun_prop, ?_⟩, δ, hδ,
    fun t ht htδ => ⟨z t, hz t ht htδ, h2 t ht htδ⟩⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs]
  exact h1.trans_lt ENNReal.ofReal_lt_top

/-- `Y_T` has a limiting law under the bridge, §9.3 [ss:density:3]. -/
theorem bridgeLimit_exists : ∃ Y : ProbabilityMeasure ℝ, IsBridgeLimit Y := by
  obtain ⟨Y, hY, -⟩ := limit_data
  exact ⟨Y, hY⟩

/-- The limiting law is unique. -/
theorem bridgeLimit_unique {Y Y' : ProbabilityMeasure ℝ} (hY : IsBridgeLimit Y)
    (hY' : IsBridgeLimit Y') : Y = Y' := by
  obtain ⟨μ, -, hiff⟩ := limit_laws
  exact tendsto_nhds_unique ((hiff Y).1 hY) ((hiff Y').1 hY')

/-- The limiting law has a finite first absolute moment, and on an interval `(0, δ)` its transform
is `(t/a) e^{-at log t} Z_*(t)` with the limit `Z_*` of the heat traces, §9.3 [ss:density:3]. -/
theorem bridgeLimit_moments {Y : ProbabilityMeasure ℝ} (hY : IsBridgeLimit Y) :
    Integrable (fun y : ℝ => y) (Y : Measure ℝ) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∃ z : ℝ≥0, Tendsto (fun h : ℝ => heatTrace Space.plane 1 h t) (𝓝[>] 0) (𝓝 (z : ℝ≥0∞)) ∧
        ∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂(Y : Measure ℝ) =
          ENNReal.ofReal (4 * Real.pi * t * Real.exp (-(1 / (4 * Real.pi) * t * Real.log t))) *
            z := by
  obtain ⟨Y', hY', h⟩ := limit_data
  rw [bridgeLimit_unique hY hY']
  exact h

end AndersonEdge
