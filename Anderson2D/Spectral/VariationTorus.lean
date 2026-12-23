module

public import Anderson2D.Statement.Plane
public import Anderson2D.Statement.Fractional
public import Anderson2D.Spectral.Measurable
public import Anderson2D.Count.LargeState
public import Anderson2D.Count.Fraction
public import Anderson2D.Count.SmallState
public import Anderson2D.Native.Interval1
public import Anderson2D.PathWarm.Defs
public import Anderson2D.Spectral.Averaging

/-!
# Spectral variation on tori

The torus part of (2.7) [bulk:variation] from the fractional estimate (2.6), §3 [sec:spectral].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal
open Anderson2D.Native Anderson2D.Sharp Anderson2D.Flow Anderson2D.Spatial Anderson2D.Boundary

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-- (2.7) [bulk:variation] on a torus from (2.6) [bulk:fractional] on `J`, constant doubled. -/
theorem variationTorus_of_greenBound {l : ℕ} [NeZero l] {M c C C₀ κ : ℝ} (hM : 0 < M)
    {J : Set ℝ} (hJ : MeasurableSet J) (hJb : J ⊆ bulk κ) {x y : Site l}
    (hG : ∀ v ∈ J, greenBound M v c C C₀ x y) :
    variationBound M c (2 * C) C₀ J x y := by
  have : IsProbabilityMeasure (noiseLaw l) := noiseLaw_isProbabilityMeasure
  obtain ⟨hD, hV⟩ := torusVariation_integrable (l := l) hM hJ x y
  have hr := torusVariation_realizes (l := l) hM J x y
  have hV0 : 0 ≤ᵐ[noiseLaw l] torusVariation M J x y := by
    filter_upwards [hr] with ω ⟨⟨v, U, h⟩, hω⟩
    obtain ⟨-, -, h2⟩ := hω v U h
    rw [Pi.zero_apply, h2]
    classical
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  refine ⟨torusOrbitSup M J x y, torusVariation M J x y, hD, hV, hr, ?_, ?_⟩
  · refine integral_mono_ae hD hV ?_
    filter_upwards [hr] with ω ⟨⟨v, U, h⟩, hω⟩
    obtain ⟨-, h1, h2⟩ := hω v U h
    rw [h1, h2]
    exact (frameOrbit_bddAbove_sSup_le J v U x y).2
  · set e : ℝ → ℝ := fun v => Real.exp (-c * (torusDist x y : ℝ) / Real.exp (C₀ * scale M v))
    have he : Continuous e :=
      Real.continuous_exp.comp (continuous_const.div
        (Real.continuous_exp.comp (continuous_const.mul (continuous_scale hM)))
        fun _ => (Real.exp_pos _).ne')
    set f : ℝ → ℝ := fun v => C * Real.sqrt (Real.sqrt M) * e v
    have hfi : IntegrableOn f J :=
      ((continuous_const.mul he).continuousOn.integrableOn_compact
        (isCompact_Icc : IsCompact (bulk κ))).mono_set hJb
    have hf0 : ∀ v ∈ J, 0 ≤ f v := fun v hv =>
      (integral_nonneg fun ω => Real.sqrt_nonneg _).trans (hG v hv).2.2
    have hGf : ∫⁻ v in J, ∫⁻ ω, ENNReal.ofReal (greenHalf M v x y ω) ∂noiseLaw l ≤
        ENNReal.ofReal (∫ v in J, f v) := by
      rw [ofReal_integral_eq_lintegral_ofReal hfi (ae_restrict_of_forall_mem hJ hf0)]
      refine setLIntegral_mono' hJ fun v hv => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hG v hv).2.1
        (Eventually.of_forall fun ω => Real.sqrt_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hG v hv).2.2
    have hVf : ENNReal.ofReal (∫ ω, torusVariation M J x y ω ∂noiseLaw l) ≤
        ENNReal.ofReal (2 * Real.sqrt (Real.sqrt M) * ∫ v in J, f v) := by
      rw [ofReal_integral_eq_lintegral_ofReal hV hV0,
        ENNReal.ofReal_mul (mul_nonneg zero_le_two (Real.sqrt_nonneg _))]
      exact (averaging_torus_le hM hJ x y).trans (mul_le_mul_right hGf _)
    refine ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg
      (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (setIntegral_nonneg hJ hf0))).1 hVf).trans_eq ?_
    have hs : Real.sqrt (Real.sqrt M) * Real.sqrt (Real.sqrt M) = Real.sqrt M :=
      Real.mul_self_sqrt (Real.sqrt_nonneg M)
    simp only [f, integral_const_mul]
    linear_combination (2 * C * ∫ v in J, e v) * hs

/-- The torus variation clause of Theorem 1 [thm:bulk] from the fractional clause. -/
theorem variationTorus_target_of_fractional (h : FractionalTarget) : TorusVariationTarget := by
  intro κ hκ hκ4
  obtain ⟨c, C, C₀, M₀, hc, hC, hC₀, hM₀, hf⟩ := h κ hκ hκ4
  exact ⟨c, 2 * C, C₀, M₀, hc, by linarith, hC₀, hM₀, fun M hM l _ x y J hJ hJκ =>
    variationTorus_of_greenBound (by linarith) hJ hJκ fun v hv => hf M hM v (hJκ hv) l x y⟩

end Anderson2D
