module

public import AndersonEdge.Profile.Density
public import AndersonEdge.Walk.Limit

/-!
# The vague limit at the upper edge

(9.1) [disp:density:1] on the plane, for tests of compact support and for the cumulative measure,
§9.3 [ss:density:3].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- The bilateral transform of `ρ` is `(a/t) e^{at log t} E e^{tY}`, by Tonelli, for every law `Y`,
§9.3 [ss:density:3]. -/
theorem edgeProfile_laplace {Z : ProbabilityMeasure ℝ} (hZ : IsShiftLaw Z)
    (Y : ProbabilityMeasure ℝ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v))) * ENNReal.ofReal (edgeProfile Z Y v) =
      ENNReal.ofReal ((4 * Real.pi * t)⁻¹ * Real.exp (1 / (4 * Real.pi) * t * Real.log t)) *
        ∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂(Y : Measure ℝ) := by
  have hE : ∀ v : ℝ, Real.exp (-(t * v)) = Real.exp (-t * v) := fun v => by rw [neg_mul]
  have hm : Measurable fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal (Real.exp (-(t * q.1))) *
      {q : ℝ × (ℝ × ℝ) | q.2.1 - q.2.2 ≤ q.1}.indicator 1 q :=
    (by fun_prop : Measurable fun q : ℝ × (ℝ × ℝ) =>
      ENNReal.ofReal (Real.exp (-(t * q.1)))).mul
        (measurable_one.indicator (measurableSet_le (by fun_prop) (by fun_prop)))
  have h1 : ∀ v : ℝ, ENNReal.ofReal (Real.exp (-(t * v))) * ENNReal.ofReal (edgeProfile Z Y v) =
      ENNReal.ofReal (1 / (4 * Real.pi)) * ∫⁻ p, ENNReal.ofReal (Real.exp (-(t * v))) *
        {q : ℝ × (ℝ × ℝ) | q.2.1 - q.2.2 ≤ q.1}.indicator 1 (v, p)
          ∂(Z : Measure ℝ).prod (Y : Measure ℝ) := fun v => by
    have hs : MeasurableSet {p : ℝ × ℝ | p.1 - p.2 ≤ v} :=
      measurableSet_le (by fun_prop) measurable_const
    have h2 : ∫⁻ p, {q : ℝ × (ℝ × ℝ) | q.2.1 - q.2.2 ≤ q.1}.indicator
        (1 : ℝ × (ℝ × ℝ) → ℝ≥0∞) (v, p) ∂(Z : Measure ℝ).prod (Y : Measure ℝ) =
          (Z : Measure ℝ).prod (Y : Measure ℝ) {p | p.1 - p.2 ≤ v} := by
      rw [← lintegral_indicator_one hs]
      refine lintegral_congr fun p => ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2, edgeProfile,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top _ _),
      mul_left_comm]
  have h3 : ∀ p : ℝ × ℝ, ∫⁻ v : ℝ, ENNReal.ofReal (Real.exp (-(t * v))) *
      {q : ℝ × (ℝ × ℝ) | q.2.1 - q.2.2 ≤ q.1}.indicator 1 (v, p) =
        ENNReal.ofReal t⁻¹ * (ENNReal.ofReal (Real.exp (-t * p.1)) *
          ENNReal.ofReal (Real.exp (t * p.2))) := fun p => by
    have h4 : ∀ v : ℝ, ENNReal.ofReal (Real.exp (-(t * v))) *
        {q : ℝ × (ℝ × ℝ) | q.2.1 - q.2.2 ≤ q.1}.indicator 1 (v, p) =
          (Set.Ici (p.1 - p.2)).indicator (fun v => ENNReal.ofReal (Real.exp (-t * v))) v :=
      fun v => by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ici, Pi.one_apply, mul_ite,
          mul_one, mul_zero, hE]
    rw [lintegral_congr h4, lintegral_indicator measurableSet_Ici, setLIntegral_congr
      Ioi_ae_eq_Ici.symm, ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_exp_mul_Ioi (neg_lt_zero.2 ht) _)
        (Eventually.of_forall fun _ => (Real.exp_pos _).le),
      integral_exp_mul_Ioi (neg_lt_zero.2 ht), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le), neg_div_neg_eq,
      div_eq_inv_mul, show -t * (p.1 - p.2) = -t * p.1 + t * p.2 by ring]
  obtain ⟨hi, hz⟩ := hZ t ht
  have h5 : ∫⁻ z, ENNReal.ofReal (Real.exp (-t * z)) ∂(Z : Measure ℝ) =
      ENNReal.ofReal (Real.exp (1 / (4 * Real.pi) * t * Real.log t)) := by
    rw [← hz, ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  rw [lintegral_congr h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap hm.aemeasurable, lintegral_congr h3,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_prod_mul (f := fun z => ENNReal.ofReal (Real.exp (-t * z)))
      (g := fun y => ENNReal.ofReal (Real.exp (t * y))) (by fun_prop) (by fun_prop), h5,
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), one_div, ← mul_inv]

/-- The function `ρ` is measurable, since it is monotone, §9 [density]. -/
private lemma vague_measurable (Z Y : ProbabilityMeasure ℝ) : Measurable (edgeProfile Z Y) :=
  (edgeProfile_limits Z Y).1.measurable

/-- The two prefactors `(a/t) e^{at log t}` and `(t/a) e^{-at log t}` have product one,
§9.3 [ss:density:3]. -/
private lemma vague_cancel {t : ℝ} (ht : 0 < t) :
    (4 * Real.pi * t)⁻¹ * Real.exp (1 / (4 * Real.pi) * t * Real.log t) *
      (4 * Real.pi * t * Real.exp (-(1 / (4 * Real.pi) * t * Real.log t))) = 1 := by
  have h : 4 * Real.pi * t ≠ 0 := by positivity
  rw [mul_mul_mul_comm, inv_mul_cancel₀ h, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- The heat traces of the plane converge to the transform of `ρ` at all small `t`,
§9.3 [ss:density:3]. -/
theorem heatTrace_profile {Z Y : ProbabilityMeasure ℝ} (hZ : IsShiftLaw Z) (hY : IsBridgeLimit Y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v))) * ENNReal.ofReal (edgeProfile Z Y v) ≠ ∞ ∧
      Tendsto (fun h : ℝ => heatTrace Space.plane 1 h t) (𝓝[>] 0)
        (𝓝 (∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v))) * ENNReal.ofReal (edgeProfile Z Y v))) := by
  obtain ⟨-, δ, hδ, h⟩ := bridgeLimit_moments hY
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  obtain ⟨z, hz, hYz⟩ := h t ht htδ
  have h1 : ∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v))) * ENNReal.ofReal (edgeProfile Z Y v) =
      z := by
    rw [edgeProfile_laplace hZ Y ht, hYz, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      vague_cancel ht, ENNReal.ofReal_one, one_mul]
  rw [h1]
  exact ⟨ENNReal.coe_ne_top, hz⟩

/-- The measures `μ_h` of §9 [density] on the plane at the upper edge, as one family. -/
private lemma vague_family : ∃ μ : ℝ → Measure ℝ, ∀ h : ℝ, 0 < h → ∀ f : ℝ → ℝ≥0∞,
    Measurable f → edgeTotal Space.plane 1 h f = ∫⁻ v, f v ∂μ h := by
  have hex : ∀ h : ℝ, ∃ μ : Measure ℝ, 0 < h → ∀ f : ℝ → ℝ≥0∞, Measurable f →
      edgeTotal Space.plane 1 h f = ∫⁻ v, f v ∂μ := fun h => by
    by_cases hh : 0 < h
    · obtain ⟨μ, hμ, -⟩ := edgeTotal_measure Space.plane (Or.inl rfl) hh
      exact ⟨μ, fun _ => hμ⟩
    · exact ⟨0, fun h' => absurd h' hh⟩
  choose μ hμ using hex
  exact ⟨μ, hμ⟩

/-- The transforms of the measures `μ_h` converge to that of `ρ(v) dv` at all small `t`,
§9.3 [ss:density:3]. -/
private lemma vague_transforms {Z Y : ProbabilityMeasure ℝ} (hZ : IsShiftLaw Z)
    (hY : IsBridgeLimit Y) {μ : ℝ → Measure ℝ}
    (hμ : ∀ h : ℝ, 0 < h → ∀ f : ℝ → ℝ≥0∞, Measurable f →
      edgeTotal Space.plane 1 h f = ∫⁻ v, f v ∂μ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → ∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v)))
        ∂(volume.withDensity fun v => ENNReal.ofReal (edgeProfile Z Y v)) ≠ ∞ ∧
      Tendsto (fun h => ∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v))) ∂μ h) (𝓝[>] 0)
        (𝓝 (∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v)))
          ∂(volume.withDensity fun v => ENNReal.ofReal (edgeProfile Z Y v)))) := by
  obtain ⟨δ, hδ, h⟩ := heatTrace_profile hZ hY
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  have hm : Measurable fun v : ℝ => ENNReal.ofReal (Real.exp (-(t * v))) := by fun_prop
  have he : ∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v)))
      ∂(volume.withDensity fun v => ENNReal.ofReal (edgeProfile Z Y v)) =
      ∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v))) * ENNReal.ofReal (edgeProfile Z Y v) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (vague_measurable Z Y).ennreal_ofReal hm]
    exact lintegral_congr fun v => by rw [Pi.mul_apply, mul_comm]
  rw [he]
  refine ⟨(h t ht htδ).1, (h t ht htδ).2.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact hμ x hx _ hm

/-- (9.1) [disp:density:1] at the upper edge: vague convergence on the plane. -/
theorem density_vague {Z Y : ProbabilityMeasure ℝ} (hZ : IsShiftLaw Z) (hY : IsBridgeLimit Y)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (h0 : ∀ v, 0 ≤ f v) :
    Tendsto (fun h : ℝ => edgeTotal Space.plane 1 h fun v => ENNReal.ofReal (f v)) (𝓝[>] 0)
      (𝓝 (∫⁻ v, ENNReal.ofReal (f v * edgeProfile Z Y v))) := by
  obtain ⟨μ, hμ⟩ := vague_family
  obtain ⟨δ, hδ, h⟩ := vague_transforms hZ hY hμ
  have h1 := vague_of_laplace hδ h hf hs
  have he : ∫⁻ v, ENNReal.ofReal (f v)
      ∂(volume.withDensity fun v => ENNReal.ofReal (edgeProfile Z Y v)) =
      ∫⁻ v, ENNReal.ofReal (f v * edgeProfile Z Y v) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (vague_measurable Z Y).ennreal_ofReal
      hf.measurable.ennreal_ofReal]
    refine lintegral_congr fun v => ?_
    rw [Pi.mul_apply, mul_comm, ENNReal.ofReal_mul (h0 v)]
  rw [he] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hμ x hx _ hf.measurable.ennreal_ofReal).symm

/-- (9.1) [disp:density:1] at the upper edge for the cumulative measure, with a finite limit, in the
form of §74 [pow:sec]. -/
theorem density_cumulative {Z Y : ProbabilityMeasure ℝ} (hZ : IsShiftLaw Z) (hY : IsBridgeLimit Y)
    (v : ℝ) :
    Tendsto (fun h : ℝ => edgeTotal Space.plane 1 h ((Set.Iic v).indicator 1)) (𝓝[>] 0)
        (𝓝 (∫⁻ x in Set.Iic v, ENNReal.ofReal (edgeProfile Z Y x))) ∧
      ∫⁻ x in Set.Iic v, ENNReal.ofReal (edgeProfile Z Y x) ≠ ∞ := by
  obtain ⟨μ, hμ⟩ := vague_family
  obtain ⟨δ, hδ, h⟩ := vague_transforms hZ hY hμ
  have h1 := cumulative_of_laplace (fun v => withDensity_absolutelyContinuous _ _
    (measure_singleton v)) le_rfl hδ h v
  rw [withDensity_apply _ measurableSet_Iic] at h1
  refine ⟨h1.1.congr' ?_, h1.2⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [hμ x hx _ (measurable_one.indicator measurableSet_Iic), lintegral_indicator_one
    measurableSet_Iic]

end AndersonEdge
