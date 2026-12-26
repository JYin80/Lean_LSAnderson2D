module

public import AndersonEdge.Invert.Flat
public import AndersonEdge.Volume.Distance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The first level under two nearby measures

The comparison of the laws of the first level under two finite measures on `𝒞`, §69.6
[ss:limit:6]. An averaged level is a Lipschitz function of the curve and agrees with the first level
off the plateau event, so two fixed tests replace the coupling of the text.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- The weight that is `1` up to `1/2 - ε`, `0` from `1/2` on, and linear between. -/
def levelRamp (ε x : ℝ) : ℝ := max 0 (min 1 ((1 / 2 - x) / ε))

/-- The averaged level `∫₀ᵀ ψ_ε(F(t)) dt`: a Lipschitz function of the curve in place of the first
level, for the fixed tests of §69.6 [ss:limit:6]. -/
def meanLevel (ε T : ℝ) (F : Curve) : ℝ := ∫ t in (0 : ℝ)..T, levelRamp ε (F.fn t)

/-- The weight has values in `[0, 1]`. -/
private theorem level_ramp_mem (ε x : ℝ) : 0 ≤ levelRamp ε x ∧ levelRamp ε x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The weight is Lipschitz with constant `1 / ε`. -/
private theorem level_ramp_lip {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    |levelRamp ε x - levelRamp ε y| ≤ |x - y| / ε := by
  have lip : LipschitzWith 1 fun t : ℝ => max 0 (min 1 t) :=
    (LipschitzWith.id.const_min 1).const_max 0
  have h := lip.dist_le_mul ((1 / 2 - x) / ε) ((1 / 2 - y) / ε)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hε,
    show 1 / 2 - x - (1 / 2 - y) = -(x - y) by ring, abs_neg] at h
  exact h

/-- The weight is continuous. -/
private theorem level_ramp_cont (ε : ℝ) : Continuous (levelRamp ε) := by
  unfold levelRamp
  fun_prop

/-- A curve is continuous in the finite radius. -/
private theorem level_fn_cont (F : Curve) : Continuous F.fn :=
  F.val.continuous.comp ENNReal.continuous_ofReal

/-- A curve has values in `[0, 1]`. -/
private theorem level_fn_mem (F : Curve) (t : ℝ) : 0 ≤ F.fn t ∧ F.fn t ≤ 1 := by
  constructor
  · rw [← F.property.2.1]
    exact F.property.1 zero_le
  · rw [← F.property.2.2]
    exact F.property.1 le_top

/-- The values of two curves differ by at most their distance. -/
private theorem level_fn_dist (F G : Curve) (t : ℝ) : |F.fn t - G.fn t| ≤ dist F G := by
  rw [← Real.dist_eq, Subtype.dist_eq]
  exact ContinuousMap.dist_apply_le_dist (f := F.val) (g := G.val) (ENNReal.ofReal t)

/-- The integrand of the averaged level is integrable on every interval. -/
private theorem level_ramp_int (ε : ℝ) (F : Curve) (a b : ℝ) :
    IntervalIntegrable (fun t => levelRamp ε (F.fn t)) volume a b :=
  ((level_ramp_cont ε).comp (level_fn_cont F)).intervalIntegrable _ _

/-- The averaged level is Lipschitz with constant `T / ε`. -/
theorem meanLevel_lip {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) (F G : Curve) :
    |meanLevel ε T F - meanLevel ε T G| ≤ T / ε * dist F G := by
  unfold meanLevel
  rw [← intervalIntegral.integral_sub (level_ramp_int ε F 0 T) (level_ramp_int ε G 0 T),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := dist F G / ε)
    fun t _ => ?_).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs]
    refine (level_ramp_lip hε _ _).trans ?_
    gcongr
    exact level_fn_dist F G t
  · rw [sub_zero, abs_of_nonneg hT]
    ring

/-- The averaged level is at most the first level. -/
theorem meanLevel_mem {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) (F : Curve) :
    0 ≤ meanLevel ε T F ∧ meanLevel ε T F ≤ min F.hit T := by
  have hm := level_ramp_mem ε
  have hp := (curve_hit_spec F).1
  have hle : ∀ a : ℝ, 0 ≤ a → ∫ t in (0 : ℝ)..a, levelRamp ε (F.fn t) ≤ a := fun a ha => by
    refine (intervalIntegral.integral_mono_on ha (level_ramp_int ε F 0 a)
      (intervalIntegrable_const (c := (1 : ℝ))) fun t _ => (hm _).2).trans (le_of_eq ?_)
    simp
  refine ⟨intervalIntegral.integral_nonneg hT fun t _ => (hm _).1, le_min ?_ (hle T hT)⟩
  rcases le_total T F.hit with h | h
  · exact (hle T hT).trans h
  · unfold meanLevel
    rw [← intervalIntegral.integral_add_adjacent_intervals (level_ramp_int ε F 0 F.hit)
      (level_ramp_int ε F F.hit T)]
    have h0 : ∫ t in F.hit..T, levelRamp ε (F.fn t) = 0 := by
      refine intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht => ?_)
      rw [Set.uIoc_of_le h] at ht
      have : 1 / 2 ≤ F.fn t := (curve_hit_le_iff F (hp.le.trans ht.1.le)).1 ht.1.le
      exact max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le))
    rw [h0, add_zero]
    exact hle _ hp.le

/-- Off the plateau event the averaged level is within `η` of the first level cut at `T`, §69.6
[ss:limit:6]. -/
theorem meanLevel_near {η ε T : ℝ} (hη : 0 ≤ η) (hε : 0 < ε) (hT : 0 ≤ T) {F : Curve}
    (hF : F ∉ flatSet η ε) : min F.hit T - η ≤ meanLevel ε T F := by
  have h0 := (meanLevel_mem hε hT F).1
  rcases le_total (min F.hit T - η) 0 with h | h
  · exact h.trans h0
  have haT : min F.hit T - η ≤ T := by linarith [min_le_right F.hit T]
  have hah : min F.hit T - η + η ≤ F.hit := by linarith [min_le_left F.hit T]
  generalize min F.hit T - η = a at h haT hah ⊢
  unfold meanLevel
  rw [← intervalIntegral.integral_add_adjacent_intervals (level_ramp_int ε F 0 a)
    (level_ramp_int ε F a T)]
  have h1 : 0 ≤ ∫ t in a..T, levelRamp ε (F.fn t) :=
    intervalIntegral.integral_nonneg haT fun t _ => (level_ramp_mem _ _).1
  have h2 : ∫ t in (0 : ℝ)..a, levelRamp ε (F.fn t) = ∫ _ in (0 : ℝ)..a, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ a := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t hta ht
    rw [Set.uIoc_of_le h] at ht
    have hlt : t < a := lt_of_le_of_ne ht.2 hta
    have hlow : F.fn t < 1 / 2 - ε := by
      by_contra hc
      refine hF ⟨t, ht.1.le, not_lt.1 hc, ?_⟩
      by_contra hc'
      have := (curve_hit_le_iff F (show 0 ≤ t + η by linarith [ht.1])).2 (by linarith)
      linarith
    unfold levelRamp
    rw [min_eq_left ((one_le_div hε).2 (by linarith)), max_eq_right zero_le_one]
  rw [h2, intervalIntegral.integral_const, smul_eq_mul]
  linarith

/-- The plateau event under a second measure: the bound for closed sets in the bounded-Lipschitz
distance, §69.6 [ss:limit:6]. -/
theorem flat_transfer (ν κ : Measure Curve) [IsFiniteMeasure ν] [IsFiniteMeasure κ] {η δ ε : ℝ}
    (hη : 0 ≤ η) (hδ : δ < 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ν.real (flatSet η δ) ≤ κ.real (flatSet η (δ + ε)) + blDist ν κ / ε := by
  refine (measure_le_thickening ν κ (flatSet_isClosed hη hδ) hε hε').trans ?_
  have := measureReal_mono (μ := κ) (flatSet_thickening (η := η) (δ := δ) (r := ε))
  linarith

/-- `F ↦ 1 - F(T)` is a test of the bounded-Lipschitz distance. -/
private theorem level_late_test (T : ℝ) : IsBLTest fun F : Curve => 1 - F.fn T := by
  refine ⟨fun F => abs_le.2 ⟨by linarith [(level_fn_mem F T).2],
    by linarith [(level_fn_mem F T).1]⟩, LipschitzWith.of_dist_le_mul fun F G => ?_⟩
  rw [NNReal.coe_one, one_mul, Real.dist_eq,
    show 1 - F.fn T - (1 - G.fn T) = G.fn T - F.fn T by ring, abs_sub_comm]
  exact level_fn_dist F G T

/-- Few curves reach `1/2` after a radius `T` at which all curves of the second measure are equal to
one, §69.6 [ss:limit:6]. -/
theorem late_transfer (ν κ : Measure Curve) [IsFiniteMeasure ν] [IsFiniteMeasure κ] {ε T : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hT : 0 ≤ T) (hκ : ∀ᵐ F ∂κ, F.fn T = 1) :
    ν.real {F | T < F.hit} ≤ blDist ν κ / ε := by
  have hG := level_late_test T
  have h1 := (blDist_le_iff ν κ).1 le_rfl _ hG
  have h2 : ∫ F, (1 - F.fn T) ∂κ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hκ] with F h
    simp [h]
  rw [h2, sub_zero] at h1
  have hi : Integrable (fun F : Curve => 1 - F.fn T) ν :=
    Integrable.of_bound hG.lip.continuous.aestronglyMeasurable 1 (ae_of_all _ hG.bound)
  have h3 := mul_meas_ge_le_integral_of_nonneg (μ := ν)
    (ae_of_all _ fun F : Curve => sub_nonneg.2 (level_fn_mem F T).2) hi (1 / 2)
  have h4 : ν.real {F | T < F.hit} ≤ ν.real {F : Curve | 1 / 2 ≤ 1 - F.fn T} := by
    refine measureReal_mono fun F hF => ?_
    have : ¬1 / 2 ≤ F.fn T := fun h => absurd ((curve_hit_le_iff F hT).2 h) (not_le.2 hF)
    rw [Set.mem_ofPred_eq]
    linarith
  have h5 := (le_abs_self _).trans h1
  have h0 : 0 ≤ blDist ν κ := (abs_nonneg _).trans h1
  have h6 : 0 ≤ ν.real {F | T < F.hit} := measureReal_nonneg
  rw [le_div_iff₀ hε]
  nlinarith

/-- A test at the first level and at the averaged level differ by at most `η`, up to `2` on the
plateau event and `2` on the curves with first level beyond `T`, §69.6 [ss:limit:6]. -/
private theorem level_hit_diff {η ε T : ℝ} (hη : 0 ≤ η) (hε : 0 < ε) (hT : 0 ≤ T) {φ : ℝ → ℝ}
    (hφ : ∀ x, |φ x| ≤ 1) (hφ' : LipschitzWith 1 φ) (F : Curve) :
    |φ F.hit - φ (meanLevel ε T F)| ≤ η + (flatSet η ε).indicator (fun _ => (2 : ℝ)) F +
      {F : Curve | T < F.hit}.indicator (fun _ => (2 : ℝ)) F := by
  have h2 : |φ F.hit - φ (meanLevel ε T F)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [hφ F.hit, hφ (meanLevel ε T F)])
  have i1 : 0 ≤ (flatSet η ε).indicator (fun _ => (2 : ℝ)) F :=
    Set.indicator_nonneg (fun _ _ => by norm_num) _
  have i2 : 0 ≤ {F : Curve | T < F.hit}.indicator (fun _ => (2 : ℝ)) F :=
    Set.indicator_nonneg (fun _ _ => by norm_num) _
  by_cases h1 : F ∈ flatSet η ε
  · rw [Set.indicator_of_mem h1]
    linarith
  by_cases h3 : F ∈ {F : Curve | T < F.hit}
  · rw [Set.indicator_of_mem h3]
    linarith
  have h4 := meanLevel_near hη hε hT h1
  have h5 := (meanLevel_mem hε hT F).2
  rw [min_eq_left (not_lt.1 h3)] at h4 h5
  have h6 := hφ'.dist_le_mul F.hit (meanLevel ε T F)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h5)] at h6
  linarith

/-- The integrals of a test at the first level and at the averaged level under one finite measure,
§69.6 [ss:limit:6]. -/
private theorem level_hit_mean (ν : Measure Curve) [IsFiniteMeasure ν] {η ε T : ℝ} (hη : 0 ≤ η)
    (hε : 0 < ε) (hε' : ε < 1 / 2) (hT : 0 ≤ T) {φ : ℝ → ℝ} (hφ : ∀ x, |φ x| ≤ 1)
    (hφ' : LipschitzWith 1 φ) :
    |∫ F, φ F.hit ∂ν - ∫ F, φ (meanLevel ε T F) ∂ν| ≤ η * ν.real Set.univ +
      2 * ν.real (flatSet η ε) + 2 * ν.real {F | T < F.hit} := by
  have hA : Continuous (meanLevel ε T) := by
    refine (LipschitzWith.of_dist_le_mul (K := (T / ε).toNNReal) fun F G => ?_).continuous
    rw [Real.coe_toNNReal _ (div_nonneg hT hε.le), Real.dist_eq]
    exact meanLevel_lip hε hT F G
  have i1 : Integrable (fun F : Curve => φ F.hit) ν := Integrable.of_bound
    (hφ'.continuous.measurable.comp measurable_curve_hit).aestronglyMeasurable 1
    (ae_of_all _ fun F => hφ _)
  have i2 : Integrable (fun F : Curve => φ (meanLevel ε T F)) ν := Integrable.of_bound
    (hφ'.continuous.comp hA).aestronglyMeasurable 1 (ae_of_all _ fun F => hφ _)
  have m1 : MeasurableSet (flatSet η ε) := (flatSet_isClosed hη hε').measurableSet
  have m2 : MeasurableSet {F : Curve | T < F.hit} :=
    measurableSet_lt measurable_const measurable_curve_hit
  have i3 : Integrable ((flatSet η ε).indicator fun _ : Curve => (2 : ℝ)) ν :=
    (integrable_const _).indicator m1
  have i4 : Integrable ({F : Curve | T < F.hit}.indicator fun _ : Curve => (2 : ℝ)) ν :=
    (integrable_const _).indicator m2
  have i5 : Integrable (fun F : Curve => η + (flatSet η ε).indicator (fun _ => (2 : ℝ)) F) ν :=
    (integrable_const η).add i3
  have i6 : Integrable (fun F : Curve => η + (flatSet η ε).indicator (fun _ => (2 : ℝ)) F +
      {F : Curve | T < F.hit}.indicator (fun _ => (2 : ℝ)) F) ν := i5.add i4
  have e : ∫ F, (η + (flatSet η ε).indicator (fun _ => (2 : ℝ)) F +
      {F : Curve | T < F.hit}.indicator (fun _ => (2 : ℝ)) F) ∂ν =
      η * ν.real Set.univ + 2 * ν.real (flatSet η ε) + 2 * ν.real {F | T < F.hit} := by
    rw [integral_add i5 i4, integral_add (integrable_const η) i3,
      integral_indicator_const _ m1, integral_indicator_const _ m2, integral_const]
    simp only [smul_eq_mul]
    ring
  rw [← integral_sub i1 i2, ← e]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (i1.sub i2).abs i6 fun F => level_hit_diff hη hε hT hφ hφ' F)

/-- **The comparison of the laws of the first level,** §69.6 [ss:limit:6], for any two finite
measures on `𝒞`. The test of the plateau is read for the second measure only, at tolerance `2ε`.
The error `η` keeps the masses as a factor, so it stays relative after a division by the mass. -/
theorem hit_compare (ν κ : Measure Curve) [IsFiniteMeasure ν] [IsFiniteMeasure κ] {η ε T : ℝ}
    (hη : 0 ≤ η) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hT : 1 ≤ T) (hκ : ∀ᵐ F ∂κ, F.fn T = 1)
    {φ : ℝ → ℝ} (hφ : ∀ x, |φ x| ≤ 1) (hφ' : LipschitzWith 1 φ) :
    |∫ F, φ F.hit ∂ν - ∫ F, φ F.hit ∂κ| ≤ η * (ν.real Set.univ + κ.real Set.univ) +
      4 * κ.real (flatSet η (2 * ε)) + (T + 4) / ε * blDist ν κ := by
  have hT0 : 0 ≤ T := by linarith
  have a1 := level_hit_mean ν hη hε (by linarith) hT0 hφ hφ'
  have a2 := level_hit_mean κ hη hε (by linarith) hT0 hφ hφ'
  have a3 := flat_transfer ν κ (η := η) (δ := ε) (ε := ε) hη (by linarith) hε (by linarith)
  have a4 := late_transfer ν κ (ε := ε) hε (by linarith) hT0 hκ
  have a5 : κ.real {F | T < F.hit} = 0 := by
    rw [measureReal_eq_zero_iff, ← nonpos_iff_eq_zero]
    refine (measure_mono_null (fun F hF => ?_) (ae_iff.1 hκ)).le
    intro h
    exact absurd ((curve_hit_le_iff F hT0).2 (by rw [h]; norm_num)) (not_le.2 hF)
  have a6 : κ.real (flatSet η ε) ≤ κ.real (flatSet η (2 * ε)) :=
    measureReal_mono (flatSet_mono le_rfl (by linarith))
  rw [show ε + ε = 2 * ε by ring] at a3
  have hk : 0 < T / ε := div_pos (by linarith) hε
  have hG : IsBLTest fun F : Curve => (T / ε)⁻¹ * φ (meanLevel ε T F) := by
    have h1 : (T / ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ((one_le_div hε).2 (by linarith))
    refine ⟨fun F => ?_, LipschitzWith.of_dist_le_mul fun F G => ?_⟩
    · rw [abs_mul, abs_of_pos (inv_pos.2 hk)]
      exact (mul_le_mul h1 (hφ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hk),
        inv_mul_le_iff₀ hk]
      have := hφ'.dist_le_mul (meanLevel ε T F) (meanLevel ε T G)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at this
      exact this.trans (meanLevel_lip hε hT0 F G)
  have a7 := (blDist_le_iff ν κ).1 le_rfl _ hG
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hk),
    inv_mul_le_iff₀ hk] at a7
  have e : (T + 4) / ε * blDist ν κ = T / ε * blDist ν κ + 4 * (blDist ν κ / ε) := by ring
  rw [e]
  rw [abs_sub_comm] at a2
  have t1 := abs_sub_le (∫ F, φ F.hit ∂ν) (∫ F, φ (meanLevel ε T F) ∂ν) (∫ F, φ F.hit ∂κ)
  have t2 := abs_sub_le (∫ F, φ (meanLevel ε T F) ∂ν) (∫ F, φ (meanLevel ε T F) ∂κ)
    (∫ F, φ F.hit ∂κ)
  linarith

end AndersonEdge
