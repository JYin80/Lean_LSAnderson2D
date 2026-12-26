module

public import AndersonEdge.Walk.Local
public import AndersonEdge.Walk.Removal

/-!
# The transform of the bridge variable

(9.5) [disp:density:5], the convergence of `E e^{tY_T}` along all `T → ∞`, and the first absolute
moments, §9.3 [ss:density:3].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- The time `t / h²` of (9.5) [disp:density:5] is nonnegative, so it survives the cast to
`ℝ≥0`. -/
private lemma bridge_coe_time {h t : ℝ} (ht : 0 < t) :
    (((t / h ^ 2).toNNReal : ℝ≥0) : ℝ) = t / h ^ 2 := Real.coe_toNNReal _ (by positivity)

/-- The probability of `X_T = 0` is `p_T(0)`, §9.2 [ss:density:2]. -/
private lemma bridge_prob_ofReal (T : ℝ≥0) :
    walkLaw T {w | walkPos T w T = 0} = ENNReal.ofReal (walkProb T 0) := by
  have := walkLaw_prob T
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- On the plane, the return event of (9.4) [disp:density:4] is `X_T = 0`. -/
private lemma bridge_return_plane (T : ℝ) :
    walkReturn Space.plane T = {w | walkPos T w T = 0} :=
  Set.ext fun _ => Iff.rfl

/-- The bridge expectation is the walk expectation on `X_T = 0` divided by `p_T(0)`,
§9 [density]. -/
private lemma bridge_lintegral (T : ℝ≥0) (f : WalkSample → ℝ≥0∞) : ∫⁻ w, f w ∂bridgeLaw T =
    (ENNReal.ofReal (walkProb T 0))⁻¹ * ∫⁻ w in walkReturn Space.plane T, f w ∂walkLaw T := by
  rw [bridgeLaw, ProbabilityTheory.cond, lintegral_smul_measure, bridge_prob_ofReal,
    bridge_return_plane, smul_eq_mul]

/-- The centering of (9.5) [disp:density:5]: `a t log t - a t log (t / h²) = -t c_h`, where
`a = 1 / (4π)`. -/
private lemma bridge_shift_log {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    1 / (4 * Real.pi) * t * Real.log t - t * (1 / (4 * Real.pi) * Real.log (t / h ^ 2)) =
      -(t * edgeShift h) := by
  rw [edgeShift, invDisorder, div_eq_mul_inv t, Real.log_mul ht.ne' (by positivity)]
  ring

/-- (9.5) [disp:density:5] with `T = t / h²`, for every `t > 0`. -/
theorem heatTrace_bridge {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    heatTrace Space.plane 1 h t = ENNReal.ofReal ((h ^ 2)⁻¹ * walkProb (t / h ^ 2).toNNReal 0 *
        Real.exp (1 / (4 * Real.pi) * t * Real.log t)) *
      ∫⁻ w, ENNReal.ofReal (Real.exp (t * bridgeIntegral (t / h ^ 2).toNNReal w))
        ∂bridgeLaw (t / h ^ 2).toNNReal := by
  set T := (t / h ^ 2).toNNReal with hTdef
  have hT : (T : ℝ) = t / h ^ 2 := bridge_coe_time ht
  have hp : 0 < walkProb T 0 := walkProb_le.1 T
  rw [heatTrace_plane hh ht, bridgeTrace, bridge_lintegral, ← hTdef, ← hT]
  have h1 : ∀ w, ENNReal.ofReal (Real.exp (t * bridgeIntegral T w)) =
      ENNReal.ofReal (Real.exp (-(t * (1 / (4 * Real.pi) * Real.log T)))) *
        ENNReal.ofReal (Real.exp (h ^ 2 * walkMeet Space.plane T w)) := fun w => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ((bridgeIntegral_bounds T).2 w).1]
    refine congrArg (fun x => ENNReal.ofReal (Real.exp x)) ?_
    rw [hT]
    field_simp
    ring
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h2 : (h ^ 2)⁻¹ * walkProb T 0 * Real.exp (1 / (4 * Real.pi) * t * Real.log t) =
      walkProb T 0 * ((h ^ 2)⁻¹ * Real.exp (1 / (4 * Real.pi) * t * Real.log t)) := by ring
  rw [h2, ENNReal.ofReal_mul hp.le, mul_assoc,
    mul_left_comm (ENNReal.ofReal ((h ^ 2)⁻¹ * _)), ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top, one_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add, hT,
    ← sub_eq_add_neg, bridge_shift_log hh ht]

/-- `T p_T(0) → 1 / (4π)`, §9.2 [ss:density:2]. -/
private lemma bridge_prob_tendsto : Tendsto (fun T : ℝ≥0 => (T : ℝ) * walkProb T 0) atTop
    (𝓝 (1 / (4 * Real.pi))) := by
  obtain ⟨C, hC, h⟩ := walkProb_zero
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun T : ℝ≥0 => C * (T : ℝ)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).const_mul C
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have h1 := mul_le_mul_of_nonneg_left (h T hT) hT0.le
  rw [Real.norm_eq_abs, show (T : ℝ) * walkProb T 0 - 1 / (4 * Real.pi) =
    T * (walkProb T 0 - 1 / (4 * Real.pi) / T) by field_simp, abs_mul, abs_of_pos hT0]
  refine h1.trans (le_of_eq ?_)
  field_simp

/-- `E e^{tY_T} → (t/a) e^{-at log t} Z_*(t)` along all `T → ∞`, by `h = √(t/T)`,
§9.3 [ss:density:3]. -/
theorem bridge_exp_tendsto {t : ℝ} (ht : 0 < t) {z : ℝ≥0}
    (hz : Tendsto (fun h : ℝ => heatTrace Space.plane 1 h t) (𝓝[>] 0) (𝓝 (z : ℝ≥0∞))) :
    Tendsto (fun T : ℝ≥0 => ∫⁻ w, ENNReal.ofReal (Real.exp (t * bridgeIntegral T w)) ∂bridgeLaw T)
      atTop (𝓝 (ENNReal.ofReal (4 * Real.pi * t *
        Real.exp (-(1 / (4 * Real.pi) * t * Real.log t))) * z)) := by
  have hmesh : Tendsto (fun T : ℝ≥0 => Real.sqrt (t / T)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun T : ℝ≥0 => t / (T : ℝ)) atTop (𝓝 0) :=
        (NNReal.tendsto_coe_atTop.2 tendsto_id).const_div_atTop t
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      exact h2
    · filter_upwards [eventually_gt_atTop 0] with T hT
      exact Real.sqrt_pos.2 (div_pos ht (by exact_mod_cast hT))
  set e := Real.exp (1 / (4 * Real.pi) * t * Real.log t) with he
  have he0 : 0 < e := Real.exp_pos _
  have h1 : Tendsto (fun T : ℝ≥0 => (ENNReal.ofReal (T * walkProb T 0 * (t⁻¹ * e)))⁻¹) atTop
      (𝓝 (ENNReal.ofReal (4 * Real.pi * t *
        Real.exp (-(1 / (4 * Real.pi) * t * Real.log t))))) := by
    have h2 : ENNReal.ofReal (4 * Real.pi * t *
        Real.exp (-(1 / (4 * Real.pi) * t * Real.log t))) =
        (ENNReal.ofReal (1 / (4 * Real.pi) * (t⁻¹ * e)))⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos (by positivity), Real.exp_neg, ← he]
      refine congrArg ENNReal.ofReal ?_
      field_simp
    rw [h2]
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (bridge_prob_tendsto.mul_const _)).inv
  have h3 := ENNReal.Tendsto.mul h1 (Or.inr ENNReal.coe_ne_top) (hz.comp hmesh)
    (Or.inr ENNReal.ofReal_ne_top)
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hs : Real.sqrt (t / T) ^ 2 = t / T := Real.sq_sqrt (by positivity)
  have hT' : (t / Real.sqrt (t / T) ^ 2).toNNReal = T := by
    rw [hs, div_div_cancel₀ ht.ne', Real.toNNReal_coe]
  have hp := walkProb_le.1 T
  simp only [Function.comp]
  rw [heatTrace_bridge (Real.sqrt_pos.2 (div_pos ht hT0)) ht, hT', hs, ← he,
    show (t / (T : ℝ))⁻¹ * walkProb T 0 * e = T * walkProb T 0 * (t⁻¹ * e) by
      rw [inv_div]; ring, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-- `E |Y_T|` is bounded, from the mean and one positive exponential moment,
§9.3 [ss:density:3]. -/
theorem bridge_abs_bound : ∃ C T₀ : ℝ, 0 < C ∧ ∀ T : ℝ≥0, T₀ ≤ T →
    ∫⁻ w, ENNReal.ofReal |bridgeIntegral T w| ∂bridgeLaw T ≤ ENNReal.ofReal C := by
  obtain ⟨t₀, ht₀, hlim⟩ := heatTrace_limit
  obtain ⟨C, hC, hmean⟩ := bridge_mean_bound
  have ht : 0 < t₀ / 2 := by linarith
  obtain ⟨z, hz, -⟩ := hlim (t₀ / 2) ht (by linarith)
  have h1 := bridge_exp_tendsto ht hz
  set t := t₀ / 2
  set L := ENNReal.ofReal (4 * Real.pi * t *
    Real.exp (-(1 / (4 * Real.pi) * t * Real.log t))) * z with hL
  have hLtop : L ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
  have h2 := h1.eventually (eventually_lt_nhds
    (ENNReal.lt_add_right hLtop one_ne_zero : L < L + 1))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 h2
  refine ⟨2 / t * (L + 1).toReal + C, max 1 T₁, by positivity, fun T hT => ?_⟩
  have hT1 : (1 : ℝ≥0) ≤ T := by
    have := (le_max_left _ _).trans hT
    exact_mod_cast this
  have hT2 : T₁ ≤ T := by
    have := (le_max_right _ _).trans hT
    exact_mod_cast this
  have hT0 : (0 : ℝ) < T := by
    have : (1 : ℝ) ≤ T := by exact_mod_cast hT1
    linarith
  have hprob := bridgeLaw_prob T
  obtain ⟨hm, hb⟩ := bridgeIntegral_bounds T
  have hY : Integrable (bridgeIntegral T) (bridgeLaw T) :=
    Integrable.of_bound hm.aestronglyMeasurable
      (|1 / (4 * Real.pi) * Real.log T| + T / 2) (Eventually.of_forall fun w => by
        obtain ⟨b1, b2⟩ := (hb w).2 hT0
        have := abs_le.1 (le_refl |1 / (4 * Real.pi) * Real.log T|)
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith)
  have hE : ∫⁻ w, ENNReal.ofReal (Real.exp (t * bridgeIntegral T w)) ∂bridgeLaw T ≤ L + 1 :=
    (hT₁ T hT2).le
  have hEi : Integrable (fun w => Real.exp (t * bridgeIntegral T w)) (bridgeLaw T) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact hE.trans_lt (ENNReal.add_lt_top.2 ⟨hLtop.lt_top, ENNReal.one_lt_top⟩)
  have hEv : ∫ w, Real.exp (t * bridgeIntegral T w) ∂bridgeLaw T ≤ (L + 1).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      hEi.aestronglyMeasurable]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hLtop, ENNReal.one_ne_top⟩) hE
  rw [← ofReal_integral_eq_lintegral_ofReal hY.abs (Eventually.of_forall fun _ => abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : ∫ w, |bridgeIntegral T w| ∂bridgeLaw T ≤
      ∫ w, (2 / t * Real.exp (t * bridgeIntegral T w) - bridgeIntegral T w) ∂bridgeLaw T := by
    refine integral_mono hY.abs ((hEi.const_mul _).sub hY) fun w => ?_
    -- `|y| ≤ (2/t) e^{ty} - y`, as `e^{ty} ≥ max (ty, 0)`.
    have key : ∀ y : ℝ, |y| ≤ 2 / t * Real.exp (t * y) - y := fun y => by
      have e1 : t * y ≤ Real.exp (t * y) := by linarith [Real.add_one_le_exp (t * y)]
      have e3 : y ≤ Real.exp (t * y) / t := by rw [le_div_iff₀ ht]; linarith
      have e4 : 0 < Real.exp (t * y) / t := div_pos (Real.exp_pos _) ht
      have e5 : 2 / t * Real.exp (t * y) = 2 * (Real.exp (t * y) / t) := by ring
      rw [e5, abs_le]
      constructor <;> linarith
    exact key _
  rw [integral_sub (hEi.const_mul _) hY, integral_const_mul] at h3
  have h4 := (abs_le.1 (hmean T hT1)).1
  have h5 : 2 / t * ∫ w, Real.exp (t * bridgeIntegral T w) ∂bridgeLaw T ≤
      2 / t * (L + 1).toReal := mul_le_mul_of_nonneg_left hEv (by positivity)
  linarith

end AndersonEdge
