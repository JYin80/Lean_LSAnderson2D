module

public import Anderson2D.Native.HarmonicMeasure

/-!
# Sources of the centre sub-mean property

The truncated logarithm of the norm of a holomorphic map, minus the logarithm of the imaginary part
of a holomorphic map into the upper half-plane, and the closure of the centre sub-mean property
under sums, maxima and constants.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native

noncomputable section

namespace Anderson2D.Native

open Anderson2D.Spatial

/-- The Cayley map sends the open unit disk into the open lower half-plane. -/
private lemma cayleyLow_im_neg {w : ℂ} (hw : ‖w‖ < 1) : (cayleyLow w).im < 0 := by
  have h2 : w.re ^ 2 + w.im ^ 2 < 1 := by
    have := Complex.sq_norm w
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg w]
  have hw1 : 1 - w ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hw
    exact lt_irrefl _ hw
  rw [cayleyLow, Complex.div_im]
  simp only [neg_mul, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im]
  have hN : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 hw1
  rw [← sub_div]
  apply div_neg_of_neg_of_pos _ hN
  nlinarith

/-- The Cayley map is analytic off `1`. -/
private lemma cayleyLow_analyticAt {w : ℂ} (hw : w ≠ 1) : AnalyticAt ℂ cayleyLow w := by
  have hne : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  unfold cayleyLow
  exact AnalyticAt.div (by fun_prop) (by fun_prop) hne

private lemma ne_one_of_norm_lt {w : ℂ} (hw : ‖w‖ < 1) : w ≠ 1 := by
  rintro rfl
  rw [norm_one] at hw
  exact lt_irrefl _ hw

/-- A map holomorphic on the open lower half-plane, composed with the Cayley map, is analytic on
the open unit disk. -/
private lemma analyticAt_comp_cayleyLow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} (hf : DifferentiableOn ℂ f {z | z.im < 0}) {w : ℂ}
    (hw : ‖w‖ < 1) : AnalyticAt ℂ (f ∘ cayleyLow) w := by
  have hopen : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  exact (hf.analyticAt (hopen.mem_nhds (cayleyLow_im_neg hw))).comp
    (cayleyLow_analyticAt (ne_one_of_norm_lt hw))

/-- A function continuous on the open lower half-plane, composed with the Cayley map, is
integrable on every circle of radius `ρ ∈ (0, 1)`. -/
private lemma circleIntegrable_comp_cayleyLow {u : ℂ → ℝ} (hu : ContinuousOn u {z | z.im < 0})
    {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : CircleIntegrable (u ∘ cayleyLow) 0 ρ := by
  apply ContinuousOn.circleIntegrable h0.le
  have hlt : ∀ w ∈ Metric.sphere (0 : ℂ) ρ, ‖w‖ < 1 := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    rw [hw]
    exact h1
  refine hu.comp (fun w hw => ?_) (fun w hw => cayleyLow_im_neg (hlt w hw))
  exact (cayleyLow_analyticAt (ne_one_of_norm_lt (hlt w hw))).continuousAt.continuousWithinAt

/-- (J2): `log max(‖f‖, e^λ)` of a holomorphic map into a normed space. -/
theorem subMeanAt_log_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (f : ℂ → F) (hf : DifferentiableOn ℂ f {z | z.im < 0})
    (hfc : ContinuousOn f {z | z.im ≤ 0}) (lam : ℝ) :
    SubMeanAt fun z => Real.log (max ‖f z‖ (Real.exp lam)) := by
  have hmax_pos : ∀ z : ℂ, 0 < max ‖f z‖ (Real.exp lam) :=
    fun z => lt_max_of_lt_right (Real.exp_pos lam)
  have hcont : ContinuousOn (fun z => Real.log (max ‖f z‖ (Real.exp lam))) {z | z.im < 0} :=
    ContinuousOn.log (hf.continuousOn.norm.sup continuousOn_const) fun z _ => (hmax_pos z).ne'
  have hlow : ∀ z : ℂ, lam ≤ Real.log (max ‖f z‖ (Real.exp lam)) := by
    intro z
    calc lam = Real.log (Real.exp lam) := (Real.log_exp lam).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos lam) (le_max_right _ _)
  refine ⟨hcont, fun ρ h0 h1 => ?_⟩
  have hint := circleIntegrable_comp_cayleyLow hcont h0 h1
  have hab : |ρ| = ρ := abs_of_pos h0
  set x₀ := f (-Complex.I) with hx₀
  by_cases hcase : ‖x₀‖ ≤ Real.exp lam
  · -- the truncation is active at the centre
    have hc : Real.log (max ‖x₀‖ (Real.exp lam)) = lam := by
      rw [max_eq_right hcase, Real.log_exp]
    change Real.log (max ‖x₀‖ (Real.exp lam)) ≤ _
    rw [hc]
    calc lam = Real.circleAverage (fun _ => lam) 0 ρ := (Real.circleAverage_const lam 0 ρ).symm
      _ ≤ _ := Real.circleAverage_mono (circleIntegrable_const _ _ _) hint
          fun w _ => hlow (cayleyLow w)
  · -- a norming functional at the centre and Jensen's formula
    replace hcase := not_le.1 hcase
    have hx0 : ‖x₀‖ ≠ 0 := (lt_trans (Real.exp_pos lam) hcase).ne'
    obtain ⟨ℓ, hℓ1, hℓx⟩ := exists_dual_vector ℂ x₀ hx0
    have hℓf : DifferentiableOn ℂ (ℓ ∘ f) {z | z.im < 0} :=
      ℓ.differentiable.comp_differentiableOn hf
    set h : ℂ → ℂ := fun w => ((Real.exp (-lam) : ℝ) : ℂ) * (ℓ ∘ f) (cayleyLow w) with hh
    have hlt : ∀ w ∈ Metric.closedBall (0 : ℂ) |ρ|, ‖w‖ < 1 := by
      intro w hw
      rw [mem_closedBall_zero_iff, hab] at hw
      linarith
    have han : AnalyticOnNhd ℂ h (Metric.closedBall 0 |ρ|) := fun w hw =>
      analyticAt_const.mul (analyticAt_comp_cayleyLow hℓf (hlt w hw))
    have hcay0 : cayleyLow 0 = -Complex.I := by simp [cayleyLow]
    have hℓx' : ‖ℓ x₀‖ = ‖x₀‖ := by
      rw [hℓx]
      simp
    have hnh0 : ‖h 0‖ = Real.exp (-lam) * ‖x₀‖ := by
      simp only [hh, Function.comp_apply, hcay0, ← hx₀]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hℓx']
    have hh0ne : h 0 ≠ 0 := by
      rw [← norm_ne_zero_iff, hnh0]
      exact mul_ne_zero (Real.exp_pos _).ne' hx0
    have hjensen := han.circleAverage_log_norm hh0ne
    have hsum : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor h (Metric.closedBall 0 |ρ|) u : ℝ) *
        Real.log (ρ * ‖0 - u‖⁻¹) := by
      apply finsum_nonneg
      intro u
      by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |ρ|
      · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg han u) ?_
        by_cases hu0 : u = 0
        · simp [hu0]
        · apply Real.log_nonneg
          rw [mem_closedBall_zero_iff, hab] at hu
          have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu0
          rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div hpos]
          exact hu
      · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
    have hlogh0 : Real.log ‖h 0‖ + lam = Real.log ‖x₀‖ := by
      rw [hnh0, Real.log_mul (Real.exp_pos _).ne' hx0, Real.log_exp]
      ring
    have hhint : CircleIntegrable (fun w => Real.log ‖h w‖) 0 ρ :=
      (han.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    have hpt : ∀ w ∈ Metric.sphere (0 : ℂ) |ρ|, Real.log ‖h w‖ + lam ≤
        ((fun z => Real.log (max ‖f z‖ (Real.exp lam))) ∘ cayleyLow) w := by
      intro w _
      simp only [Function.comp_apply]
      by_cases hw0 : h w = 0
      · rw [hw0, norm_zero, Real.log_zero, zero_add]
        exact hlow _
      · have hpos : 0 < ‖h w‖ := norm_pos_iff.2 hw0
        have hnw : ‖h w‖ = Real.exp (-lam) * ‖ℓ (f (cayleyLow w))‖ := by
          rw [hh, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          rfl
        have hℓpos : 0 < ‖ℓ (f (cayleyLow w))‖ := by
          rw [hnw] at hpos
          exact pos_of_mul_pos_right hpos (Real.exp_pos _).le
        have hle : ‖ℓ (f (cayleyLow w))‖ ≤ max ‖f (cayleyLow w)‖ (Real.exp lam) := by
          calc ‖ℓ (f (cayleyLow w))‖ ≤ ‖ℓ‖ * ‖f (cayleyLow w)‖ := ℓ.le_opNorm _
            _ = ‖f (cayleyLow w)‖ := by rw [hℓ1, one_mul]
            _ ≤ _ := le_max_left _ _
        rw [hnw, Real.log_mul (Real.exp_pos _).ne' hℓpos.ne', Real.log_exp]
        have := Real.log_le_log hℓpos hle
        linarith
    change Real.log (max ‖x₀‖ (Real.exp lam)) ≤ _
    rw [max_eq_left hcase.le, ← hlogh0]
    calc Real.log ‖h 0‖ + lam
        ≤ Real.circleAverage (fun w => Real.log ‖h w‖) 0 ρ + lam := by
          rw [hjensen]
          linarith
      _ = Real.circleAverage (fun w => Real.log ‖h w‖ + lam) 0 ρ := by
          rw [Real.circleAverage_fun_add hhint (circleIntegrable_const _ _ _),
            Real.circleAverage_const]
      _ ≤ _ := Real.circleAverage_mono (hhint.add (circleIntegrable_const _ _ _)) hint hpt

/-- (J2): `−log Im g` of a holomorphic `g` with `Im g > 0`. -/
theorem subMeanAt_neg_log_im (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g {z | z.im < 0})
    (hgc : ContinuousOn g {z | z.im ≤ 0}) (hpos : ∀ z : ℂ, z.im ≤ 0 → 0 < (g z).im) :
    SubMeanAt fun z => -Real.log (g z).im := by
  have hcont : ContinuousOn (fun z => -Real.log (g z).im) {z | z.im < 0} :=
    (ContinuousOn.log (Complex.continuous_im.comp_continuousOn hg.continuousOn)
      fun z hz => (hpos z (le_of_lt hz)).ne').neg
  refine ⟨hcont, fun ρ h0 h1 => ?_⟩
  have hint := circleIntegrable_comp_cayleyLow hcont h0 h1
  have hab : |ρ| = ρ := abs_of_pos h0
  set G : ℂ → ℂ := g ∘ cayleyLow with hGdef
  have hlt : ∀ w ∈ Metric.closedBall (0 : ℂ) |ρ|, ‖w‖ < 1 := by
    intro w hw
    rw [mem_closedBall_zero_iff, hab] at hw
    linarith
  have hdiff : DifferentiableOn ℂ G (Metric.closedBall 0 |ρ|) := fun w hw =>
    (analyticAt_comp_cayleyLow hg (hlt w hw)).differentiableAt.differentiableWithinAt
  have hGcont : ContinuousOn G (Metric.sphere 0 ρ) := by
    rw [← hab]
    exact hdiff.continuousOn.mono Metric.sphere_subset_closedBall
  have hGint : CircleIntegrable G 0 ρ := ContinuousOn.circleIntegrable h0.le hGcont
  have hmean : Real.circleAverage G 0 ρ = G 0 :=
    (hdiff.diffContOnCl_ball subset_rfl).circleAverage
  have hG0 : G 0 = g (-Complex.I) := by simp [hGdef, cayleyLow]
  set a := (g (-Complex.I)).im with ha
  have ha0 : 0 < a := hpos _ (by simp)
  have hvpos : ∀ w ∈ Metric.sphere (0 : ℂ) |ρ|, 0 < (G w).im := by
    intro w hw
    exact hpos _ (cayleyLow_im_neg (hlt w (Metric.sphere_subset_closedBall hw))).le
  have hv : Real.circleAverage (fun w => (G w).im) 0 ρ = a := by
    have := Complex.imCLM.circleAverage_comp_comm hGint
    rw [hmean, hG0] at this
    simpa [Function.comp_def] using this
  have hvint : CircleIntegrable (fun w => (G w).im) 0 ρ :=
    ContinuousOn.circleIntegrable h0.le (Complex.continuous_im.comp_continuousOn hGcont)
  have hsint : CircleIntegrable (fun w => (-a⁻¹) * (G w).im) 0 ρ :=
    ContinuousOn.circleIntegrable h0.le
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hGcont))
  have htan : Real.circleAverage (fun w => (-Real.log a + 1) + (-a⁻¹) * (G w).im) 0 ρ =
      -Real.log a := by
    rw [Real.circleAverage_fun_add (circleIntegrable_const _ _ _) hsint,
      Real.circleAverage_const]
    have hs := Real.circleAverage_fun_smul (a := -a⁻¹) (f := fun w => (G w).im) (c := 0) (R := ρ)
    simp only [smul_eq_mul] at hs
    rw [hs, hv]
    field_simp
    ring
  have hpt : ∀ w ∈ Metric.sphere (0 : ℂ) |ρ|, (-Real.log a + 1) + (-a⁻¹) * (G w).im ≤
      ((fun z => -Real.log (g z).im) ∘ cayleyLow) w := by
    intro w hw
    have hx := hvpos w hw
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx ha0)
    rw [Real.log_div hx.ne' ha0.ne'] at hlog
    simp only [Function.comp_apply]
    change (-Real.log a + 1) + (-a⁻¹) * (G w).im ≤ -Real.log (G w).im
    rw [div_eq_inv_mul] at hlog
    linarith
  change -Real.log a ≤ _
  rw [← htan]
  exact Real.circleAverage_mono ((circleIntegrable_const _ _ _).add hsint) hint hpt

/-- (J2): sums keep the centre sub-mean property. -/
theorem subMeanAt_add {u v : ℂ → ℝ} (hu : SubMeanAt u) (hv : SubMeanAt v) :
    SubMeanAt (u + v) := by
  refine ⟨hu.1.add hv.1, fun ρ h0 h1 => ?_⟩
  have hui := circleIntegrable_comp_cayleyLow hu.1 h0 h1
  have hvi := circleIntegrable_comp_cayleyLow hv.1 h0 h1
  have hsum : (u + v) ∘ cayleyLow = u ∘ cayleyLow + v ∘ cayleyLow := rfl
  rw [hsum, Real.circleAverage_add hui hvi, Pi.add_apply]
  linarith [hu.2 ρ h0 h1, hv.2 ρ h0 h1]

end Anderson2D.Native
