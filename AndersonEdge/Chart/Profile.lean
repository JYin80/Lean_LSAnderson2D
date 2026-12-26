module

public import AndersonEdge.Chart.Dbar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# One Fourier block at a low and at a middle frequency, §§27.2–27.3

The harmonic approximation (27.5) [eq:P14], and two statements for one lattice function `f` of the
scaled difference and one scaled frequency `a = k / K`: the middle range (27.4) [eq:P13], and the
low range that gives (27.7) [eq:P16].
-/

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped ContDiff

noncomputable section

namespace AndersonEdge.Chart

private lemma profile_jap_pos (z : ℂ) : 0 < dbar_jap z := Real.sqrt_pos.2 (by positivity)

private lemma profile_jap_sq (z : ℂ) : dbar_jap z ^ 2 = 1 + z.re ^ 2 + z.im ^ 2 := by
  rw [dbar_jap, Real.sq_sqrt (by positivity), Complex.sq_norm, Complex.normSq_apply]; ring

private lemma profile_jap_smooth : ContDiff ℝ ∞ dbar_jap :=
  ContDiff.sqrt (contDiff_const.add (contDiff_norm_sq ℝ)) fun z => by positivity

private lemma profile_jap_hasFDerivAt (z : ℂ) : HasFDerivAt dbar_jap
    ((z.re / dbar_jap z) • Complex.reCLM + (z.im / dbar_jap z) • Complex.imCLM) z := by
  have h1 : dbar_jap = fun w : ℂ => Real.sqrt (1 + w.re ^ 2 + w.im ^ 2) := by
    funext w; rw [← profile_jap_sq, Real.sqrt_sq (profile_jap_pos w).le]
  have h2 : HasFDerivAt (fun w : ℂ => 1 + w.re ^ 2 + w.im ^ 2)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
    have a := (Complex.reCLM.hasFDerivAt (x := z)).pow 2
    have b := (Complex.imCLM.hasFDerivAt (x := z)).pow 2
    refine ((a.const_add 1).add b).congr_fderiv ?_
    ext
    simp
  have h3 := h2.sqrt (by positivity)
  rw [← h1, show Real.sqrt (1 + z.re ^ 2 + z.im ^ 2) = dbar_jap z from (congrFun h1 z).symm] at h3
  refine h3.congr_fderiv ?_
  have := (profile_jap_pos z).ne'
  ext
  simp
  field_simp

private lemma profile_planeW_eq (z : ℂ) : planeW z = Real.exp (-dbar_jap z) := rfl

private lemma profile_pW_pos (z : ℂ) : 0 < planeW z := Real.exp_pos _

private lemma profile_pW_smooth : ContDiff ℝ ∞ planeW :=
  Real.contDiff_exp.comp profile_jap_smooth.neg

private lemma profile_pW_cont : Continuous planeW := profile_pW_smooth.continuous

private lemma profile_pW_le_one (z : ℂ) : planeW z ≤ 1 := by
  rw [profile_planeW_eq]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (profile_jap_pos z).le)

private lemma profile_star_fderiv {v : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℝ v z) :
    HasFDerivAt (fun w => star (v w)) ((starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap ∘L
      fderiv ℝ v z) z :=
  ((starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.hasFDerivAt (x := v z)).comp z h.hasFDerivAt

private lemma profile_jap_le (z : ℂ) : dbar_jap z ≤ 1 + ‖z‖ := by
  rw [dbar_jap]
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg z]⟩

private lemma profile_jap_grad_le (z : ℂ) :
    (z.re / dbar_jap z) ^ 2 + (z.im / dbar_jap z) ^ 2 ≤ 1 := by
  have h := profile_jap_pos z
  rw [div_pow, div_pow, ← add_div, div_le_one (by positivity), profile_jap_sq]
  linarith

private lemma profile_pW_inv_hasFDerivAt (z : ℂ) : HasFDerivAt (fun w => (planeW w)⁻¹)
    ((planeW z)⁻¹ • ((z.re / dbar_jap z) • Complex.reCLM +
      (z.im / dbar_jap z) • Complex.imCLM)) z := by
  have h : (fun w => (planeW w)⁻¹) = fun w => Real.exp (dbar_jap w) := by
    funext w; rw [profile_planeW_eq, ← Real.exp_neg, neg_neg]
  rw [h, profile_planeW_eq, ← Real.exp_neg, neg_neg]
  exact (profile_jap_hasFDerivAt z).exp

private lemma profile_pW_hasFDerivAt (z : ℂ) : HasFDerivAt planeW
    (-(planeW z) • ((z.re / dbar_jap z) • Complex.reCLM +
      (z.im / dbar_jap z) • Complex.imCLM)) z := by
  refine ((profile_jap_hasFDerivAt z).neg.exp).congr_fderiv ?_
  rw [profile_planeW_eq]
  ext
  simp
  ring

/-- The gradient of the product with a real function. -/
private lemma profile_gradSq_mul {a : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ} (ha : DifferentiableAt ℝ a z)
    (hf : DifferentiableAt ℝ f z) : gradSq (fun w => (a w : ℂ) * f w) z ≤
      2 * a z ^ 2 * gradSq f z +
        2 * (fderiv ℝ a z 1 ^ 2 + fderiv ℝ a z Complex.I ^ 2) * ‖f z‖ ^ 2 := by
  have h1 := ((Complex.ofRealCLM.hasFDerivAt (x := a z)).comp z ha.hasFDerivAt).mul hf.hasFDerivAt
  have h2 (e : ℂ) : fderiv ℝ (fun w => (a w : ℂ) * f w) z e =
      (a z : ℂ) * fderiv ℝ f z e + (fderiv ℝ a z e : ℂ) * f z := by
    have : fderiv ℝ (fun w => (a w : ℂ) * f w) z = _ := h1.fderiv
    rw [this]; simp; ring
  have h3 (e : ℂ) : ‖fderiv ℝ (fun w => (a w : ℂ) * f w) z e‖ ^ 2 ≤
      2 * (a z ^ 2 * ‖fderiv ℝ f z e‖ ^ 2) + 2 * (fderiv ℝ a z e ^ 2 * ‖f z‖ ^ 2) := by
    rw [h2]
    have h4 := norm_add_le ((a z : ℂ) * fderiv ℝ f z e) ((fderiv ℝ a z e : ℂ) * f z)
    have h5 : ‖(a z : ℂ) * fderiv ℝ f z e‖ ^ 2 = a z ^ 2 * ‖fderiv ℝ f z e‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h6 : ‖(fderiv ℝ a z e : ℂ) * f z‖ ^ 2 = fderiv ℝ a z e ^ 2 * ‖f z‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← h5, ← h6]
    calc _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ ≤ _ := add_sq_le.trans_eq (mul_add _ _ _)
  unfold gradSq
  linarith [h3 1, h3 Complex.I]

private lemma profile_smooth_dir {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (e : ℂ) :
    ContDiff ℝ ∞ fun z => fderiv ℝ v z e :=
  (hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma profile_fderiv_zero_off {v : ℂ → ℂ} {z : ℂ} (h : z ∉ tsupport v) :
    fderiv ℝ v z = 0 := by
  rw [(notMem_tsupport_iff_eventuallyEq.1 h).fderiv_eq]
  simp

/-- The first norm of a test in the reciprocal weight is bounded by the two integrals. -/
private lemma profile_planeH1_test {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v) :
    planeH1 (-1) v ≤ ENNReal.ofReal (3 * ((∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2) +
      ∫ z, (planeW z)⁻¹ ^ 2 * gradSq v z)) := by
  have hz {z : ℂ} (h : z ∉ tsupport v) : v z = 0 := image_eq_zero_of_notMem_tsupport h
  have hd (e : ℂ) : Continuous fun z => fderiv ℝ v z e := (profile_smooth_dir hv e).continuous
  have hWc : Continuous fun z => (planeW z)⁻¹ :=
    profile_pW_cont.inv₀ fun z => (profile_pW_pos z).ne'
  have hgc : Continuous (gradSq v) := ((hd 1).norm.pow 2).add ((hd _).norm.pow 2)
  have hg0 (z : ℂ) : 0 ≤ gradSq v z := by unfold gradSq; positivity
  have i1 : Integrable fun z => ((planeW z)⁻¹ * ‖v z‖) ^ 2 :=
    ((hWc.mul hv.continuous.norm).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hs fun z h => by simp [hz h])
  have i2 : Integrable fun z => (planeW z)⁻¹ ^ 2 * gradSq v z :=
    ((hWc.pow 2).mul hgc).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hs fun z h => by simp [gradSq, profile_fderiv_zero_off h])
  have e1 : planeL2 (-1) v = ENNReal.ofReal (∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal i1 (Filter.Eventually.of_forall fun z => by
      positivity)]
    simp only [planeL2, zpow_neg_one]
  have e2 : ∫⁻ z, ENNReal.ofReal (gradSq (fun w => ((planeW w ^ (-1 : ℤ) : ℝ) : ℂ) * v w) z) ≤
      ENNReal.ofReal (∫ z, (2 * ((planeW z)⁻¹ ^ 2 * gradSq v z) +
        2 * ((planeW z)⁻¹ * ‖v z‖) ^ 2)) := by
    have i3 : Integrable fun z => 2 * ((planeW z)⁻¹ ^ 2 * gradSq v z) +
      2 * ((planeW z)⁻¹ * ‖v z‖) ^ 2 := (i2.const_mul 2).add (i1.const_mul 2)
    rw [ofReal_integral_eq_lintegral_ofReal i3
      (Filter.Eventually.of_forall fun z => by have := hg0 z; positivity)]
    refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
    simp only [zpow_neg_one]
    have hW := profile_pW_inv_hasFDerivAt z
    refine (profile_gradSq_mul hW.differentiableAt (hv.differentiable (by simp) z)).trans ?_
    rw [hW.fderiv]
    have h1 := mul_le_mul_of_nonneg_left (profile_jap_grad_le z)
      (show 0 ≤ 2 * ((planeW z)⁻¹ * ‖v z‖) ^ 2 by positivity)
    simp
    nlinarith
  rw [planeH1, e1]
  refine (add_le_add le_rfl e2).trans ?_
  rw [← ENNReal.ofReal_add (integral_nonneg fun z => by positivity)
    (integral_nonneg fun z => by have := hg0 z; positivity),
    integral_add (i2.const_mul 2) (i1.const_mul 2), integral_const_mul, integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ ∫ z, (planeW z)⁻¹ ^ 2 * gradSq v z :=
    integral_nonneg fun z => by have := hg0 z; positivity
  linarith

private lemma profile_bumpSeq_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) : (dbar_bump ε hε n).rOut ≤ ε :=
  div_le_self hε.le (by have := n.cast_nonneg (α := ℝ); linarith)

private lemma profile_bumpSeq_tendsto {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n => (dbar_bump ε hε n).rOut) Filter.atTop (nhds 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε
  rw [mul_zero] at h
  exact h.congr fun n => by simp [dbar_bump, div_eq_mul_inv]

private lemma profile_bumpSeq_ratio {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, (dbar_bump ε hε n).rOut ≤ 2 * (dbar_bump ε hε n).rIn :=
  Filter.Eventually.of_forall fun n => by simp only [dbar_bump]; linarith

private lemma profile_moll_smooth {φ : ContDiffBump (0 : ℂ)} {f : ℂ → ℂ}
    (hf : LocallyIntegrable f) : ContDiff ℝ ∞ (dbar_moll φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf

private lemma profile_measurable_translate_fderiv (f : ℂ → ℂ) (x : ℂ) :
    Measurable fun t => fderiv ℝ f (x - t) :=
  (measurable_fderiv ℝ f).comp (measurable_const.sub measurable_id)

/-- The derivative of the mollification of a Lipschitz function. -/
private lemma profile_moll_hasFDerivAt (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℂ} {K : NNReal}
    (hf : LipschitzWith K f) (x : ℂ) :
    HasFDerivAt (dbar_moll φ f) (dbar_moll φ (fderiv ℝ f) x) x := by
  have hφ : Integrable (φ.normed volume) := φ.integrable_normed
  have hφc : Continuous (φ.normed (volume : Measure ℂ)) := φ.continuous_normed
  have hF (y : ℂ) : Continuous fun t => φ.normed volume t • f (y - t) :=
    hφc.smul (hf.continuous.comp (continuous_const.sub continuous_id))
  have hd : ∀ᵐ t : ℂ, DifferentiableAt ℝ f (x - t) :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hf.ae_differentiableAt
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip (s := Set.univ)
    (bound := fun t => φ.normed volume t * K) Filter.univ_mem
    (Filter.Eventually.of_forall fun y => (hF y).aestronglyMeasurable)
    ((hF x).integrable_of_hasCompactSupport φ.hasCompactSupport_normed.smul_right)
    ?_ ?_ (hφ.mul_const _) ?_).2
  · exact hφc.aestronglyMeasurable.smul
      (profile_measurable_translate_fderiv f x).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => LipschitzOnWith.of_dist_le_mul fun y _ y' _ => ?_
    have h0 := φ.nonneg_normed (μ := volume) t
    rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg h0 K.coe_nonneg), dist_eq_norm, ← smul_sub,
      norm_smul,
      Real.norm_of_nonneg h0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h0
    have := hf.dist_le_mul (y - t) (y' - t)
    rwa [dist_eq_norm, dist_sub_right] at this
  · filter_upwards [hd] with t ht
    have h1 : HasFDerivAt (fun y => f (y - t)) (fderiv ℝ f (x - t)) x :=
      ht.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const t)
    exact h1.const_smul (φ.normed volume t)

private lemma profile_norm_dir_le (L : ℂ →L[ℝ] ℂ) {K : ℝ} (h : ‖L‖ ≤ K) {e : ℂ} (he : ‖e‖ = 1) :
    ‖L e‖ ≤ K := by
  have := L.le_opNorm e
  rw [he, mul_one] at this
  exact this.trans h

private lemma profile_moll_fderiv_le (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℂ} {K : NNReal}
    (hf : LipschitzWith K f) (x : ℂ) : ‖fderiv ℝ (dbar_moll φ f) x‖ ≤ K := by
  rw [(profile_moll_hasFDerivAt φ hf x).fderiv, dbar_moll, convolution_lsmul]
  have hφ : Integrable (φ.normed (volume : Measure ℂ)) := φ.integrable_normed
  refine (norm_integral_le_of_norm_le (hφ.mul_const (K : ℝ))
    (Filter.Eventually.of_forall fun t => ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hf) (φ.nonneg_normed t)
  · rw [integral_mul_const, φ.integral_normed, one_mul]

private lemma profile_fderiv_locInt {f : ℂ → ℂ} {K : NNReal} (hf : LipschitzWith K f) :
    LocallyIntegrable (fderiv ℝ f) :=
  (locallyIntegrable_const (K : ℝ)).mono (measurable_fderiv ℝ f).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg K.coe_nonneg]; exact norm_fderiv_le_of_lipschitz ℝ hf)

/-- Smooth functions with uniformly bounded derivatives that converge to a Lipschitz function with
compact support, with almost everywhere convergence of the derivatives. -/
private lemma profile_approx {f : ℂ → ℂ} {K : NNReal} (hf : LipschitzWith K f)
    {ρ ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ z, ρ < ‖z‖ → f z = 0) : ∃ g : ℕ → ℂ → ℂ, (∀ n, ContDiff ℝ ∞ (g n)) ∧
      (∀ n z, ρ + ε < ‖z‖ → g n z = 0) ∧ (∀ n z, ‖g n z - f z‖ ≤ K * ε) ∧
      (∀ n z, ‖fderiv ℝ (g n) z‖ ≤ K) ∧
      (∀ z, Filter.Tendsto (fun n => g n z) Filter.atTop (nhds (f z))) ∧
      ∀ᵐ z, ∀ e, Filter.Tendsto (fun n => fderiv ℝ (g n) z e) Filter.atTop
        (nhds (fderiv ℝ f z e)) := by
  have hl : LocallyIntegrable f := hf.continuous.locallyIntegrable
  refine ⟨fun n => dbar_moll (dbar_bump ε hε n) f, fun n => profile_moll_smooth hl,
    fun n z hz => ?_,
    fun n z => ?_, fun n z => profile_moll_fderiv_le _ hf z, fun z => ?_, ?_⟩
  · have hc : ∀ x ∈ Metric.ball z (dbar_bump ε hε n).rOut, f x = f z := fun x hx => by
      have h1 : ‖z‖ ≤ ‖x‖ + dist x z := by
        have := norm_sub_norm_le z x
        rw [dist_comm, dist_eq_norm]; linarith
      have h2 := Metric.mem_ball.1 hx
      have h3 := profile_bumpSeq_le hε n
      rw [h0 x (by linarith), h0 z (by linarith)]
    exact (ContDiffBump.normed_convolution_eq_right hc).trans (h0 z (by linarith))
  · rw [← dist_eq_norm]
    refine ContDiffBump.dist_normed_convolution_le hl.aestronglyMeasurable fun x hx => ?_
    refine (hf.dist_le_mul x z).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    exact (Metric.mem_ball.1 hx).le.trans (profile_bumpSeq_le hε n)
  · exact ContDiffBump.convolution_tendsto_right_of_continuous (profile_bumpSeq_tendsto hε)
      hf.continuous z
  · filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
      (profile_bumpSeq_tendsto hε) (profile_bumpSeq_ratio hε)
      (profile_fderiv_locInt hf)] with z hz e
    have h1 : Filter.Tendsto (fun n => dbar_moll (dbar_bump ε hε n) (fderiv ℝ f) z e) Filter.atTop
        (nhds (fderiv ℝ f z e)) :=
      ((ContinuousLinearMap.apply ℝ ℂ e).continuous.tendsto _).comp hz
    refine h1.congr fun n => ?_
    rw [(profile_moll_hasFDerivAt _ hf z).fderiv]

/-- Dominated convergence on a disk. -/
private lemma profile_dct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : ℕ → ℂ → E}
    {h : ℂ → E}
    {B ρ : ℝ} (hm : ∀ n, AEStronglyMeasurable (H n)) (hB : ∀ n z, ‖z‖ ≤ ρ → ‖H n z‖ ≤ B)
    (h0 : ∀ n z, ρ < ‖z‖ → H n z = 0)
    (hl : ∀ᵐ z, Filter.Tendsto (fun n => H n z) Filter.atTop (nhds (h z))) :
    Filter.Tendsto (fun n => ∫ z, H n z) Filter.atTop (nhds (∫ z, h z)) := by
  have hb : MeasurableSet (Metric.closedBall (0 : ℂ) ρ) := measurableSet_closedBall
  refine tendsto_integral_of_dominated_convergence ((Metric.closedBall (0 : ℂ) ρ).indicator
    fun _ => |B|) hm ((integrable_indicator_iff hb).2 (integrableOn_const
      measure_closedBall_lt_top.ne)) (fun n => Filter.Eventually.of_forall fun z => ?_) hl
  by_cases hz : ‖z‖ ≤ ρ
  · rw [Set.indicator_of_mem (by simpa using hz)]
    exact (hB n z hz).trans (le_abs_self B)
  · rw [h0 n z (not_le.1 hz), norm_zero]
    exact Set.indicator_nonneg (fun _ _ => abs_nonneg B) z

private lemma profile_cont_bdd {E : Type*} [NormedAddCommGroup E] {b : ℂ → E}
    (hb : Continuous b) (ρ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖z‖ ≤ ρ → ‖b z‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn hb.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun z hz => (hB z (by simpa using hz)).trans (le_max_left _ _)⟩

private lemma profile_measurable_dir (f : ℂ → ℂ) (e : ℂ) : Measurable fun z => fderiv ℝ f z e :=
  (measurable_fderiv ℝ f).apply_continuousLinearMap e

private lemma profile_measurable_gradSq (f : ℂ → ℂ) : Measurable (gradSq f) :=
  ((profile_measurable_dir f 1).norm.pow_const 2).add
    ((profile_measurable_dir f _).norm.pow_const 2)

private lemma profile_gradSq_nonneg (f : ℂ → ℂ) (z : ℂ) : 0 ≤ gradSq f z :=
    by unfold gradSq; positivity

private lemma profile_gradSq_le {f : ℂ → ℂ} {z : ℂ} {K : ℝ} (h : ‖fderiv ℝ f z‖ ≤ K) :
    gradSq f z ≤ 2 * K ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (profile_norm_dir_le _ h norm_one) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (profile_norm_dir_le _ h Complex.norm_I) 2
  unfold gradSq
  linarith

private lemma profile_fderiv_zero_far {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {ρ : ℝ} (h0 : ∀ z, ρ < ‖z‖ → f z = 0) {z : ℂ}
    (hz : ρ < ‖z‖) : fderiv ℝ f z = 0 := by
  have : f =ᶠ[nhds z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact h0 w hw
  rw [this.fderiv_eq]; simp

private lemma profile_lip_mul {a b : ℂ → ℂ} {Ka Kb : NNReal} (ha : LipschitzWith Ka a)
    (hb : LipschitzWith Kb b) {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : ∀ z, ‖a z‖ ≤ A)
    (hB : ∀ z, ‖b z‖ ≤ B) : ∃ K, LipschitzWith K fun z => a z * b z := by
  refine ⟨Real.toNNReal (A * Kb + Ka * B), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have h1 := ha.dist_le_mul x y
  have h2 := hb.dist_le_mul x y
  rw [dist_eq_norm] at h1 h2
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm,
    show a x * b x - a y * b y = a x * (b x - b y) + (a x - a y) * b y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    exact mul_le_mul (hA x) h2 (norm_nonneg _) hA0
  · rw [mul_right_comm]
    exact mul_le_mul h1 (hB y) (norm_nonneg _) (by positivity)

private lemma profile_bdd_of_compact {f : ℂ → ℂ} (hf : Continuous f) {ρ : ℝ}
    (h0 : ∀ z, ρ < ‖z‖ → f z = 0) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖f z‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := profile_cont_bdd hf ρ
  refine ⟨B, hB, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ ρ
  · exact hb z hz
  · rw [h0 z (not_le.1 hz), norm_zero]; exact hB

private lemma profile_gradSq_star {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℝ f z) :
    gradSq (fun w => star (f w)) z = gradSq f z := by
  rw [gradSq, gradSq, (profile_star_fderiv h).fderiv]
  simp

/-! ### Lipschitz functions with compact support -/

/-- A Lipschitz function on the plane that vanishes outside a disk. -/
def profile_Tst (v : ℂ → ℂ) : Prop :=
  (∃ K, LipschitzWith K v) ∧ ∃ ρ : ℝ, ∀ z, ρ < ‖z‖ → v z = 0

/-- The squared first norm of a test in the reciprocal weight. -/
def profile_N2 (v : ℂ → ℂ) : ℝ := ∫ z, (planeW z)⁻¹ ^ 2 * (‖v z‖ ^ 2 + gradSq v z)

/-- The squared first norm in the weight `ω`. -/
def profile_Q (F : ℂ → ℂ) : ℝ := ∫ z, planeW z ^ 2 * (‖F z‖ ^ 2 + gradSq F z)

/-- A dual bound on Lipschitz tests with compact support. -/
def profile_DL (Λ : (ℂ → ℂ) → ℂ) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ v, profile_Tst v → ‖Λ v‖ ≤ D * Real.sqrt (profile_N2 v)

private lemma profile_Tst.bdd {v : ℂ → ℂ} (h : profile_Tst v) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖v z‖ ≤ B := by
  obtain ⟨⟨K, hK⟩, ρ, h0⟩ := h
  exact profile_bdd_of_compact hK.continuous h0

private lemma profile_Tst.cont {v : ℂ → ℂ} (h : profile_Tst v) : Continuous v :=
  h.1.choose_spec.continuous

private lemma profile_Tst.ae_diff {v : ℂ → ℂ} (h : profile_Tst v) : ∀ᵐ z, DifferentiableAt ℝ v z :=
  h.1.choose_spec.ae_differentiableAt

private lemma profile_Tst.sub {v w : ℂ → ℂ} (hv : profile_Tst v) (hw : profile_Tst w) :
    profile_Tst fun z => v z - w z := by
  obtain ⟨⟨K, hK⟩, ρ, h0⟩ := hv
  obtain ⟨⟨K', hK'⟩, ρ', h0'⟩ := hw
  refine ⟨⟨K + K', hK.sub hK'⟩, max ρ ρ', fun z hz => ?_⟩
  simp only [h0 z ((le_max_left _ _).trans_lt hz), h0' z ((le_max_right _ _).trans_lt hz), sub_zero]

private lemma profile_Tst.star {v : ℂ → ℂ} (hv : profile_Tst v) :
    profile_Tst fun z => star (v z) := by
  obtain ⟨⟨K, hK⟩, ρ, h0⟩ := hv
  refine ⟨⟨K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, ρ,
    fun z hz => by simp only [h0 z hz, star_zero]⟩
  have := hK.dist_le_mul x y
  rwa [dist_eq_norm, ← star_sub, norm_star, ← dist_eq_norm]

/-- The product with a Lipschitz function that is bounded. -/
private lemma profile_Tst.mul_left {a v : ℂ → ℂ} (hv : profile_Tst v) {K : NNReal}
    (ha : LipschitzWith K a) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ z, ‖a z‖ ≤ A) :
    profile_Tst fun z => a z * v z := by
  obtain ⟨B, hB0, hB⟩ := hv.bdd
  obtain ⟨⟨K', hK'⟩, ρ, h0⟩ := hv
  exact ⟨profile_lip_mul ha hK' hA0 hB0 hA hB, ρ, fun z hz => by simp only [h0 z hz, mul_zero]⟩

private lemma profile_Tst.comp {v : ℂ → ℂ} (hv : profile_Tst v) {g : ℂ → ℂ} (hg : LipschitzWith 1 g)
    {c : ℝ} (hc : ∀ z, ‖z‖ - c ≤ ‖g z‖) : profile_Tst fun z => v (g z) := by
  obtain ⟨⟨K, hK⟩, ρ, h0⟩ := hv
  exact ⟨⟨K * 1, hK.comp hg⟩, ρ + c, fun z hz => h0 _ (by linarith [hc z])⟩

private lemma profile_Tst.shift {v : ℂ → ℂ} (hv : profile_Tst v) (w : ℂ) :
    profile_Tst fun z => v (z + w) := by
  refine hv.comp (LipschitzWith.of_dist_le_mul fun x y => by simp) (c := ‖w‖) fun z => ?_
  have := norm_sub_le (z + w) w
  rw [add_sub_cancel_right] at this
  linarith

private lemma profile_smooth_tst {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v) :
    profile_Tst v := by
  refine ⟨(hv.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).lipschitzWith_of_hasCompactSupport hs
    one_ne_zero, ?_⟩
  obtain ⟨ρ, hρ⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨ρ, fun z hz => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := hρ h
  rw [Metric.mem_closedBall, dist_zero_right] at this
  exact absurd hz (not_lt.2 this)

private lemma profile_Tst.grad {v : ℂ → ℂ} (hv : profile_Tst v) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ z, ‖v z‖ ≤ B) ∧
    (∀ z, ‖fderiv ℝ v z‖ ≤ B) ∧ ∃ ρ : ℝ, (∀ z, ρ < ‖z‖ → v z = 0) ∧
      ∀ z, ρ < ‖z‖ → fderiv ℝ v z = 0 := by
  obtain ⟨B, hB0, hB⟩ := hv.bdd
  obtain ⟨⟨K, hK⟩, ρ, h0⟩ := hv
  exact ⟨max B K, hB0.trans (le_max_left _ _), fun z => (hB z).trans (le_max_left _ _),
    fun z => (norm_fderiv_le_of_lipschitz ℝ hK).trans (le_max_right _ _), ρ, h0,
    fun z hz => profile_fderiv_zero_far h0 hz⟩

/-- A bounded measurable function that vanishes outside a disk is integrable. -/
private lemma profile_int_disk' {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : AEStronglyMeasurable f) {ρ B : ℝ} (h0 : ∀ z, ρ < ‖z‖ → f z = 0)
    (hB : ∀ z, ‖z‖ ≤ ρ → ‖f z‖ ≤ B) : Integrable f := by
  have hm : MeasurableSet (Metric.closedBall (0 : ℂ) ρ) := measurableSet_closedBall
  refine Integrable.mono' ((integrable_indicator_iff hm).2 (integrableOn_const
    (C := B) measure_closedBall_lt_top.ne)) hf (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : ‖z‖ ≤ ρ
  · rw [Set.indicator_of_mem (by simpa using hz)]; exact hB z hz
  · rw [h0 z (not_le.1 hz), norm_zero, Set.indicator_of_notMem (by simpa using hz)]

/-- A continuous weight times the squared first density of a test is integrable. -/
private lemma profile_Tst.int_w {v : ℂ → ℂ} (hv : profile_Tst v) {w : ℂ → ℝ} (hw : Continuous w) :
    Integrable fun z => w z * (‖v z‖ ^ 2 + gradSq v z) := by
  obtain ⟨B, hB0, hB, hB', ρ, h0, h0'⟩ := hv.grad
  obtain ⟨A, hA0, hA⟩ := profile_cont_bdd hw ρ
  refine profile_int_disk' (ρ := ρ) (B := A * (B ^ 2 + 2 * B ^ 2)) (hw.measurable.mul
    ((hv.cont.norm.pow 2).measurable.add (profile_measurable_gradSq v))).aestronglyMeasurable
    (fun z hz => by simp [h0 z hz, gradSq, h0' z hz]) fun z hz => ?_
  rw [norm_mul]
  have h1 := profile_gradSq_nonneg v z
  refine mul_le_mul (hA z hz) ?_ (norm_nonneg _) hA0
  rw [Real.norm_of_nonneg (by positivity)]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hB z) 2) (profile_gradSq_le (hB' z))

private lemma profile_Tst.int_sq {v : ℂ → ℂ} (hv : profile_Tst v) {w : ℂ → ℝ} (hw : Continuous w) :
    Integrable fun z => w z * ‖v z‖ ^ 2 := by
  obtain ⟨B, hB0, hB, hB', ρ, h0, h0'⟩ := hv.grad
  obtain ⟨A, hA0, hA⟩ := profile_cont_bdd hw ρ
  refine profile_int_disk' (ρ := ρ) (B := A * B ^ 2) (hw.mul (hv.cont.norm.pow
    2)).aestronglyMeasurable (fun z hz => by simp [h0 z hz]) fun z hz => ?_
  rw [norm_mul]
  refine mul_le_mul (hA z hz) ?_ (norm_nonneg _) hA0
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB z) 2

private lemma profile_inv_cont : Continuous fun z => (planeW z)⁻¹ :=
  profile_pW_cont.inv₀ fun z => (profile_pW_pos z).ne'

private lemma profile_inv2_cont : Continuous fun z => (planeW z)⁻¹ ^ 2 := profile_inv_cont.pow 2

private lemma profile_w2_cont : Continuous fun z => planeW z ^ 2 := profile_pW_cont.pow 2

private lemma profile_N2_nonneg (v : ℂ → ℂ) : 0 ≤ profile_N2 v :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _)
    (add_nonneg (sq_nonneg _) (profile_gradSq_nonneg _ _))

private lemma profile_Q_nonneg (v : ℂ → ℂ) : 0 ≤ profile_Q v :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _)
    (add_nonneg (sq_nonneg _) (profile_gradSq_nonneg _ _))

/-- The pairings with a test: bounded coefficients. -/
private lemma profile_Tst.int_pair {v : ℂ → ℂ} (hv : profile_Tst v) {a b c : ℂ → ℂ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) {B : ℝ} (h1 : ∀ z, ‖a z‖ ≤ B)
    (h2 : ∀ z, ‖b z‖ ≤ B) (h3 : ∀ z, ‖c z‖ ≤ B) : Integrable fun z =>
      a z * fderiv ℝ v z 1 + b z * fderiv ℝ v z Complex.I + c z * v z := by
  obtain ⟨A, hA0, hA, hA', ρ, h0, h0'⟩ := hv.grad
  have hB : 0 ≤ B := (norm_nonneg _).trans (h1 0)
  refine profile_int_disk' (ρ := ρ) (B := B * A + B * A + B * A)
    (((ha.mul (profile_measurable_dir v 1)).add (hb.mul (profile_measurable_dir v _))).add
      (hc.mul hv.cont.measurable)).aestronglyMeasurable
    (fun z hz => by simp [h0 z hz, h0' z hz]) fun z _ => ?_
  refine norm_add₃_le.trans (add_le_add (add_le_add ?_ ?_) ?_) <;> rw [norm_mul]
  · exact mul_le_mul (h1 z) (profile_norm_dir_le _ (hA' z) norm_one) (norm_nonneg _) hB
  · exact mul_le_mul (h2 z) (profile_norm_dir_le _ (hA' z) Complex.norm_I) (norm_nonneg _) hB
  · exact mul_le_mul (h3 z) (hA z) (norm_nonneg _) hB

/-- A dual bound extends from smooth tests to Lipschitz tests. -/
private lemma profile_dual_ext {Λ : (ℂ → ℂ) → ℂ} {t : ℝ} (h : PlaneDualLe 1 Λ t) {a b c : ℂ → ℂ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) {B : ℝ} (h1 : ∀ z, ‖a z‖ ≤ B)
    (h2 : ∀ z, ‖b z‖ ≤ B) (h3 : ∀ z, ‖c z‖ ≤ B) (hΛ : ∀ v, Λ v = ∫ z,
      (a z * fderiv ℝ v z 1 + b z * fderiv ℝ v z Complex.I + c z * v z)) :
    profile_DL Λ (2 * t) := by
  refine ⟨by linarith [h.1], fun v hv => ?_⟩
  obtain ⟨A, hA0, hA, hA', -⟩ := hv.grad
  obtain ⟨⟨K, hK⟩, ρ, h0⟩ := hv
  have hB : 0 ≤ B := (norm_nonneg _).trans (h1 0)
  obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := profile_approx hK one_pos h0
  have hgb (n : ℕ) (z : ℂ) : ‖g n z‖ ≤ A + K := by
    have := norm_add_le (v z) (g n z - v z)
    rw [add_sub_cancel] at this
    have h5 := g3 n z
    rw [mul_one] at h5
    exact this.trans (add_le_add (hA z) h5)
  have hgc (n : ℕ) (e : ℂ) : Continuous fun z => fderiv ℝ (g n) z e :=
    (profile_smooth_dir (g1 n) e).continuous
  obtain ⟨W, hW0, hW⟩ := profile_cont_bdd profile_inv_cont (ρ + 1)
  have t1 : Filter.Tendsto (fun n => profile_N2 (g n)) Filter.atTop (nhds (profile_N2 v)) := by
    refine profile_dct (B := W ^ 2 * ((A + K) ^ 2 + 2 * (K : ℝ) ^ 2)) (ρ := ρ + 1)
      (fun n => ((profile_inv_cont.pow 2).mul (((g1 n).continuous.norm.pow 2).add
        (((hgc n 1).norm.pow 2).add ((hgc n _).norm.pow 2)))).aestronglyMeasurable)
      (fun n z hz => ?_)
      (fun n z hz => by simp [gradSq, g2 n z hz, profile_fderiv_zero_far (g2 n) hz]) ?_
    · have h5 := profile_gradSq_nonneg (g n) z
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (r := _ + _) (by positivity)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hW z hz) 2)
        (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hgb n z) 2) (profile_gradSq_le (g4 n z)))
        (by positivity) (by positivity)
    · filter_upwards [g6] with z hz
      exact (((g5 z).norm.pow 2).add (((hz 1).norm.pow 2).add ((hz _).norm.pow 2))).const_mul _
  have t2 : Filter.Tendsto (fun n => Λ (g n)) Filter.atTop (nhds (Λ v)) := by
    simp only [hΛ]
    refine profile_dct (B := B * K + B * K + B * (A + K)) (ρ := ρ + 1) (fun n => ?_)
      (fun n z hz => ?_) (fun n z hz => by simp [g2 n z hz, profile_fderiv_zero_far (g2 n) hz]) ?_
    · exact (((ha.mul (hgc n 1).measurable).add (hb.mul (hgc n _).measurable)).add
        (hc.mul (g1 n).continuous.measurable)).aestronglyMeasurable
    · refine norm_add₃_le.trans (add_le_add (add_le_add ?_ ?_) ?_) <;> rw [norm_mul]
      · exact mul_le_mul (h1 z) (profile_norm_dir_le _ (g4 n z) norm_one) (norm_nonneg _) hB
      · exact mul_le_mul (h2 z) (profile_norm_dir_le _ (g4 n z) Complex.norm_I) (norm_nonneg _) hB
      · exact mul_le_mul (h3 z) (hgb n z) (norm_nonneg _) hB
    · filter_upwards [g6] with z hz
      exact (((hz 1).const_mul _).add ((hz _).const_mul _)).add ((g5 z).const_mul _)
  refine le_of_tendsto_of_tendsto' t2.norm (t1.sqrt.const_mul (2 * t)) fun n => ?_
  have hs : HasCompactSupport (g n) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (ρ + 1)) fun z hz =>
      g2 n z (by simpa using hz)
  have hT := profile_smooth_tst (g1 n) hs
  have h6 : (planeH1 (-1) (g n)).toReal ≤ 2 ^ 2 * profile_N2 (g n) := by
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num) (profile_N2_nonneg _))
      ((profile_planeH1_test (g1 n) hs).trans (ENNReal.ofReal_le_ofReal ?_))
    have e : profile_N2 (g n) = (∫ z, ((planeW z)⁻¹ * ‖g n z‖) ^ 2) +
        ∫ z, (planeW z)⁻¹ ^ 2 * gradSq (g n) z := by
      have i1 := hT.int_sq profile_inv2_cont
      have i2 : Integrable fun z => (planeW z)⁻¹ ^ 2 * gradSq (g n) z := by
        refine ((hT.int_w profile_inv2_cont).sub i1).congr
          (Filter.Eventually.of_forall fun z => ?_)
        simp only [Pi.sub_apply]; ring
      have i3 : Integrable fun z => ((planeW z)⁻¹ * ‖g n z‖) ^ 2 :=
        i1.congr (Filter.Eventually.of_forall fun z => (mul_pow _ _ _).symm)
      rw [← integral_add i3 i2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only; ring
    rw [← e]
    linarith [profile_N2_nonneg (g n)]
  refine (h.2 _ (g1 n) hs).trans ?_
  have h7 := Real.sqrt_le_sqrt h6
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h7
  calc _ ≤ t * (2 * Real.sqrt (profile_N2 (g n))) := mul_le_mul_of_nonneg_left h7 h.1
    _ = _ := by ring

private lemma profile_helm_ext {F : ℂ → ℂ} (hF : profile_Tst F) {α t : ℝ}
    (h : PlaneDualLe 1 (helmPair α F) t) : profile_DL (helmPair α F) (2 * t) := by
  obtain ⟨B, hB0, hB, hB', -⟩ := hF.grad
  have h3 : B ≤ max B (|α| ^ 2 * B) := le_max_left _ _
  refine profile_dual_ext h (a := fun z => fderiv ℝ F z 1) (b := fun z => fderiv ℝ F z Complex.I)
    (c := fun z => (α : ℂ) ^ 2 * F z) (B := max B (|α| ^ 2 * B)) (profile_measurable_dir F 1)
    (profile_measurable_dir F _) (hF.cont.measurable.const_mul _)
    (fun z => (profile_norm_dir_le _ (hB' z) norm_one).trans h3)
    (fun z => (profile_norm_dir_le _ (hB' z) Complex.norm_I).trans h3) (fun z => ?_) fun v => rfl
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hB z) (by positivity)).trans (le_max_right _ _)

private lemma profile_deriv_ext {F : ℂ → ℂ} (hF : profile_Tst F) {e : ℂ} (he : ‖e‖ = 1) {t : ℝ}
    (h : PlaneDualLe 1 (derivPair e F) t) : profile_DL (derivPair e F) (2 * t) := by
  obtain ⟨B, hB0, hB, hB', -⟩ := hF.grad
  refine profile_dual_ext h (a := fun _ => 0) (b := fun _ => 0) (c := fun z => fderiv ℝ F z e)
    (B := B) measurable_const measurable_const (profile_measurable_dir F e) (by simpa using hB0)
    (by simpa using hB0) (fun z => profile_norm_dir_le _ (hB' z) he) fun v => ?_
  simp [derivPair]

/-- Pointwise lower bound of the pairing of the gradients of `D` and `η² D̄`. -/
private lemma profile_pair_lower {η η₁ η₂ : ℝ} {d d₁ d₂ : ℂ} :
    2⁻¹ * (η ^ 2 * (‖d₁‖ ^ 2 + ‖d₂‖ ^ 2)) - 2 * ((η₁ ^ 2 + η₂ ^ 2) * ‖d‖ ^ 2) ≤
      (d₁ * ((η ^ 2 : ℝ) * star d₁ + (2 * η * η₁ : ℝ) * star d) +
        d₂ * ((η ^ 2 : ℝ) * star d₂ + (2 * η * η₂ : ℝ) * star d)).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.add_re,
    Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (η * d₁.re + 2 * η₁ * d.re), sq_nonneg (η * d₁.im + 2 * η₁ * d.im),
    sq_nonneg (η * d₂.re + 2 * η₂ * d.re), sq_nonneg (η * d₂.im + 2 * η₂ * d.im)]

private lemma profile_sqrt_lip (z w : ℂ) :
    Real.sqrt (1 + ‖z‖ ^ 2) - Real.sqrt (1 + ‖w‖ ^ 2) ≤ ‖z - w‖ := by
  have h1 : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
  have hd : 0 ≤ ‖z - w‖ := norm_nonneg _
  have hs : Real.sqrt (1 + ‖w‖ ^ 2) ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hw : ‖w‖ ≤ Real.sqrt (1 + ‖w‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have : Real.sqrt (1 + ‖z‖ ^ 2) ≤ Real.sqrt (1 + ‖w‖ ^ 2) + ‖z - w‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hz : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by linarith
    have : ‖z‖ ^ 2 ≤ (‖w‖ + ‖z - w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    nlinarith [mul_le_mul_of_nonneg_right hw hd]
  linarith

private lemma profile_pW_shift (z w : ℂ) : planeW z ≤ Real.exp ‖w‖ * planeW (z + w) := by
  rw [planeW, planeW, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := profile_sqrt_lip (z + w) z
  rw [add_sub_cancel_left] at this
  linarith

private lemma profile_pW_inv_shift (z w : ℂ) :
    (planeW z)⁻¹ ≤ Real.exp ‖w‖ * (planeW (z + w))⁻¹ := by
  have h := profile_pW_shift (z + w) (-w)
  rw [norm_neg, add_neg_cancel_right] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (profile_pW_pos _), inv_mul_le_iff₀ (profile_pW_pos _),
    mul_comm]
  exact h

private lemma profile_pW_grad (z : ℂ) :
    fderiv ℝ planeW z 1 ^ 2 + fderiv ℝ planeW z Complex.I ^ 2 ≤ planeW z ^ 2 := by
  rw [(profile_pW_hasFDerivAt z).fderiv]
  have h := mul_le_mul_of_nonneg_left (profile_jap_grad_le z) (sq_nonneg (planeW z))
  simp
  nlinarith

private lemma profile_pW_lip : LipschitzWith 2 fun z => (planeW z : ℂ) := by
  have h : LipschitzWith 2 planeW := by
    refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (profile_pW_smooth.differentiable (by simp))
      fun z => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by simp) fun w => ?_
    have h1 := profile_pW_grad z
    have h2 : planeW z ^ 2 ≤ 1 := pow_le_one₀ (profile_pW_pos z).le (profile_pW_le_one z)
    have h3 : |fderiv ℝ planeW z 1| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      linarith [sq_nonneg (fderiv ℝ planeW z Complex.I)]
    have h4 : |fderiv ℝ planeW z Complex.I| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      linarith [sq_nonneg (fderiv ℝ planeW z 1)]
    have e : fderiv ℝ planeW z w = w.re * fderiv ℝ planeW z 1 + w.im * fderiv ℝ planeW z
        Complex.I := by
      conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by simp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [e, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h5 := mul_le_mul (Complex.abs_re_le_norm w) h3 (abs_nonneg _) (norm_nonneg _)
    have h6 := mul_le_mul (Complex.abs_im_le_norm w) h4 (abs_nonneg _) (norm_nonneg _)
    push_cast
    linarith
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Complex.dist_of_im_eq (by simp)]
  simpa using h.dist_le_mul x y

private lemma profile_pW_norm (z : ℂ) : ‖(planeW z : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (profile_pW_pos z).le]
  exact profile_pW_le_one z

/-- The test `ω² V̄` of the energy bound. -/
private lemma profile_test {V : ℂ → ℂ} (hV : profile_Tst V) :
    profile_Tst (fun z => ((planeW z ^ 2 : ℝ) : ℂ) * star (V z)) ∧
    profile_N2 (fun z => ((planeW z ^ 2 : ℝ) : ℂ) * star (V z)) ≤ 3 ^ 2 * profile_Q V ∧
    ∀ z, DifferentiableAt ℝ V z → ∀ e, fderiv ℝ (fun z => ((planeW z ^ 2 : ℝ) : ℂ) * star (V z)) z e
      = (planeW z ^ 2 : ℝ) * star (fderiv ℝ V z e) +
        (2 * planeW z * fderiv ℝ planeW z e : ℝ) * star (V z) := by
  have hT : profile_Tst fun z => ((planeW z ^ 2 : ℝ) : ℂ) * star (V z) := by
    have := (hV.star.mul_left profile_pW_lip zero_le_one profile_pW_norm).mul_left profile_pW_lip
      zero_le_one profile_pW_norm
    refine cast (congrArg _ (funext fun z => ?_)) this
    push_cast; ring
  have hd2 (z e : ℂ) : fderiv ℝ (fun z => planeW z ^ 2) z e =
      2 * planeW z * fderiv ℝ planeW z e := by
    rw [((profile_pW_smooth.differentiable (by simp) z).hasFDerivAt.pow 2).fderiv]; simp
  refine ⟨hT, ?_, fun z hz e => ?_⟩
  · rw [profile_Q, ← integral_const_mul]
    refine integral_mono_ae (hT.int_w profile_inv2_cont) ((hV.int_w profile_w2_cont).const_mul _) ?_
    filter_upwards [hV.ae_diff] with z hz
    have h1 := profile_gradSq_mul ((profile_pW_smooth.pow 2).differentiable (by simp) z)
      (profile_star_fderiv hz).differentiableAt
    rw [profile_gradSq_star hz, hd2, hd2, norm_star] at h1
    have h2 := profile_pW_grad z
    have h3 : ‖((planeW z ^ 2 : ℝ) : ℂ) * star (V z)‖ = planeW z ^ 2 * ‖V z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_star]
    simp only [h3]
    have h0 := profile_pW_pos z
    have hg := profile_gradSq_nonneg V z
    have h4 : gradSq (fun z => ((planeW z ^ 2 : ℝ) : ℂ) * star (V z)) z ≤
        2 * planeW z ^ 4 * gradSq V z + 8 * planeW z ^ 4 * ‖V z‖ ^ 2 := by
      refine h1.trans ?_
      have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8 * planeW z ^ 2 * ‖V z‖ ^ 2 by positivity)
      linarith
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    have h5 : 0 ≤ planeW z ^ 4 * gradSq V z := by positivity
    calc _ ≤ (planeW z ^ 2 * ‖V z‖) ^ 2 + (2 * planeW z ^ 4 * gradSq V z +
          8 * planeW z ^ 4 * ‖V z‖ ^ 2) := by gcongr
      _ ≤ _ := by linarith
  · have h1 := ((Complex.ofRealCLM.hasFDerivAt (x := planeW z ^ 2)).comp z
      ((profile_pW_smooth.pow 2).differentiable (by simp) z).hasFDerivAt).mul
        (profile_star_fderiv hz)
    have h2 : fderiv ℝ (fun z => ((planeW z ^ 2 : ℝ) : ℂ) * star (V z)) z = _ := h1.fderiv
    rw [h2, ← hd2]
    simp
    ring

/-- The energy bound in the weight `ω`. -/
private lemma profile_energy {V : ℂ → ℂ} (hV : profile_Tst V) {α A : ℝ}
    (h : profile_DL (helmPair α V) A) :
    2⁻¹ * (∫ z, planeW z ^ 2 * gradSq V z) + (α ^ 2 - 2) * (∫ z, planeW z ^ 2 * ‖V z‖ ^ 2) ≤
      3 * A * Real.sqrt (profile_Q V) := by
  obtain ⟨hT, hN, hd⟩ := profile_test hV
  set v : ℂ → ℂ := fun z => ((planeW z ^ 2 : ℝ) : ℂ) * star (V z) with hv
  obtain ⟨B, hB0, hB, hB', -⟩ := hV.grad
  have iM := hV.int_sq profile_w2_cont
  have iG : Integrable fun z => planeW z ^ 2 * gradSq V z := by
    refine ((hV.int_w profile_w2_cont).sub iM).congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]; ring
  have iP := hT.int_pair (a := fun z => fderiv ℝ V z 1) (b := fun z => fderiv ℝ V z Complex.I)
    (c := fun z => (α : ℂ) ^ 2 * V z) (B := max B (|α| ^ 2 * B)) (profile_measurable_dir V 1)
    (profile_measurable_dir V _) (hV.cont.measurable.const_mul _)
    (fun z => (profile_norm_dir_le _ (hB' z) norm_one).trans (le_max_left _ _))
    (fun z => (profile_norm_dir_le _ (hB' z) Complex.norm_I).trans (le_max_left _ _)) (fun z => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hB z) (by positivity)).trans (le_max_right _ _))
  have e2 := Complex.reCLM.integral_comp_comm iP
  have low : 2⁻¹ * (∫ z, planeW z ^ 2 * gradSq V z) +
      (α ^ 2 - 2) * (∫ z, planeW z ^ 2 * ‖V z‖ ^ 2) ≤ ‖helmPair α V v‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    refine le_trans ?_ (le_of_eq e2)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (iG.const_mul _) (iM.const_mul _)]
    refine integral_mono_ae ((iG.const_mul _).add (iM.const_mul _)) iP.re ?_
    filter_upwards [hV.ae_diff] with z hz
    have h1 := profile_pair_lower (η := planeW z) (η₁ := fderiv ℝ planeW z 1)
      (η₂ := fderiv ℝ planeW z Complex.I) (d := V z) (d₁ := fderiv ℝ V z 1)
      (d₂ := fderiv ℝ V z Complex.I)
    rw [← hd z hz, ← hd z hz] at h1
    have h2 := mul_le_mul_of_nonneg_right (profile_pW_grad z) (sq_nonneg ‖V z‖)
    have h3 : ((α : ℂ) ^ 2 * V z * v z).re = α ^ 2 * (planeW z ^ 2 * ‖V z‖ ^ 2) := by
      have : (α : ℂ) ^ 2 * V z * v z = ((α ^ 2 * (planeW z ^ 2 * ‖V z‖ ^ 2) : ℝ) : ℂ) := by
        have h4 := Complex.mul_conj' (V z)
        simp only [hv, Complex.star_def]
        push_cast
        linear_combination ((α : ℂ) ^ 2 * (planeW z : ℂ) ^ 2) * h4
      rw [this, Complex.ofReal_re]
    simp only [Complex.reCLM_apply]
    rw [Complex.add_re, h3]
    refine le_trans ?_ (add_le_add h1 le_rfl)
    simp only [gradSq]
    linarith
  refine low.trans ((h.2 v hT).trans ?_)
  have h5 := Real.sqrt_le_sqrt hN
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h5
  calc _ ≤ A * (3 * Real.sqrt (profile_Q V)) := mul_le_mul_of_nonneg_left h5 h.1
    _ = _ := by ring

private lemma profile_Q_split {V : ℂ → ℂ} (hV : profile_Tst V) : profile_Q V =
    (∫ z, planeW z ^ 2 * ‖V z‖ ^ 2) + ∫ z, planeW z ^ 2 * gradSq V z := by
  have iM := hV.int_sq profile_w2_cont
  have iG : Integrable fun z => planeW z ^ 2 * gradSq V z := by
    refine ((hV.int_w profile_w2_cont).sub iM).congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]; ring
  rw [← integral_add iM iG, profile_Q]
  congr 1; funext z; ring

private lemma profile_L2_nonneg (V : ℂ → ℂ) : 0 ≤ ∫ z, planeW z ^ 2 * ‖V z‖ ^ 2 :=
  integral_nonneg fun _ => by positivity

private lemma profile_G_nonneg (V : ℂ → ℂ) : 0 ≤ ∫ z, planeW z ^ 2 * gradSq V z :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (profile_gradSq_nonneg _ _)

/-- The first norm is bounded by the dual norm for the squared mass four. -/
private lemma profile_ell {V : ℂ → ℂ} (hV : profile_Tst V) {A : ℝ}
    (h : profile_DL (helmPair 2 V) A) : profile_Q V ≤ (6 * A) ^ 2 := by
  have h1 := profile_energy hV h
  have h2 := profile_Q_split hV
  have h3 := profile_L2_nonneg V
  have h4 := profile_G_nonneg V
  have h5 := Real.sq_sqrt (profile_Q_nonneg V)
  have h6 := Real.sqrt_nonneg (profile_Q V)
  have h7 : Real.sqrt (profile_Q V) ≤ 6 * A := by
    by_contra hc
    push Not at hc
    have := h.1
    nlinarith
  rw [← h5]
  exact pow_le_pow_left₀ h6 h7 2

/-- The first norm is bounded by the dual norm and the second norm. -/
private lemma profile_ell' {V : ℂ → ℂ} (hV : profile_Tst V) {α A : ℝ}
    (h : profile_DL (helmPair α V) A) :
    profile_Q V ≤ 10 * (∫ z, planeW z ^ 2 * ‖V z‖ ^ 2) + 36 * A ^ 2 := by
  have h1 := profile_energy hV h
  have h2 := profile_Q_split hV
  have h3 := profile_L2_nonneg V
  have h5 := Real.sq_sqrt (profile_Q_nonneg V)
  have h6 := mul_nonneg (sq_nonneg α) h3
  nlinarith [sq_nonneg (Real.sqrt (profile_Q V) - 6 * A)]

/-! ### Translations -/

private lemma profile_gradSq_shift (v : ℂ → ℂ) (w z : ℂ) :
    gradSq (fun z => v (z + w)) z = gradSq v (z + w) := by
  simp only [gradSq, fderiv_comp_add_right]

private lemma profile_N2_shift {v : ℂ → ℂ} (hv : profile_Tst v) (w : ℂ) :
    profile_N2 (fun z => v (z + w)) ≤ Real.exp ‖w‖ ^ 2 * profile_N2 v := by
  have e : profile_N2 v = ∫ z, (planeW (z + w))⁻¹ ^ 2 * (‖v (z + w)‖ ^ 2 + gradSq v (z + w)) :=
    (integral_add_right_eq_self (fun z => (planeW z)⁻¹ ^ 2 * (‖v z‖ ^ 2 + gradSq v z)) w).symm
  rw [e, ← integral_const_mul]
  refine integral_mono ((hv.shift w).int_w profile_inv2_cont)
    (((hv.int_w profile_inv2_cont).comp_add_right w).const_mul _) fun z => ?_
  simp only [profile_gradSq_shift]
  rw [← mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.2 (profile_pW_pos z).le)
    (profile_pW_inv_shift z w) 2) (add_nonneg (sq_nonneg _) (profile_gradSq_nonneg _ _))

/-- The difference of `F` and its translate by `τ` along the first axis. -/
def profile_V (F : ℂ → ℂ) (τ : ℝ) (z : ℂ) : ℂ := F z - F (z + ((-τ : ℝ) : ℂ))

private lemma profile_V_tst {F : ℂ → ℂ} (hF : profile_Tst F) (τ : ℝ) :
    profile_Tst (profile_V F τ) :=
  hF.sub (hF.shift _)

private lemma profile_V_helm {F : ℂ → ℂ} (hF : profile_Tst F) (α τ : ℝ) {v : ℂ → ℂ}
    (hv : profile_Tst v) : helmPair α (profile_V F τ) v =
      helmPair α F v - helmPair α F (fun z => v (z + (τ : ℂ))) := by
  obtain ⟨B, hB0, hB, hB', -⟩ := hF.grad
  have ip (w : ℂ) := hv.int_pair (a := fun z => fderiv ℝ F (z + w) 1)
    (b := fun z => fderiv ℝ F (z + w) Complex.I)
    (c := fun z => (α : ℂ) ^ 2 * F (z + w)) (B := max B (|α| ^ 2 * B))
    ((profile_measurable_dir F 1).comp (measurable_add_const w))
    ((profile_measurable_dir F _).comp (measurable_add_const w))
    ((hF.cont.measurable.comp (measurable_add_const w)).const_mul _)
    (fun z => (profile_norm_dir_le _ (hB' _) norm_one).trans (le_max_left _ _))
    (fun z => (profile_norm_dir_le _ (hB' _) Complex.norm_I).trans (le_max_left _ _)) (fun z => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hB _) (by positivity)).trans (le_max_right _ _))
  have i0 := ip 0
  simp only [add_zero] at i0
  have i1 := ip ((-τ : ℝ) : ℂ)
  have e1 : helmPair α F (fun z => v (z + (τ : ℂ))) =
      ∫ z, (fderiv ℝ F (z + ((-τ : ℝ) : ℂ)) 1 * fderiv ℝ v z 1 +
        fderiv ℝ F (z + ((-τ : ℝ) : ℂ)) Complex.I * fderiv ℝ v z Complex.I +
        (α : ℂ) ^ 2 * F (z + ((-τ : ℝ) : ℂ)) * v z) := by
    rw [← integral_add_right_eq_self _ (τ : ℂ), helmPair]
    congr 1; funext z
    simp only [fderiv_comp_add_right]
    rw [show z + (τ : ℂ) + ((-τ : ℝ) : ℂ) = z by push_cast; ring]
  rw [e1, helmPair, helmPair, ← integral_sub i0 i1]
  refine integral_congr_ae ?_
  filter_upwards [hF.ae_diff, (hF.shift ((-τ : ℝ) : ℂ)).ae_diff] with z h1 h2
  have h3 : fderiv ℝ (profile_V F τ) z = fderiv ℝ F z - fderiv ℝ F (z + ((-τ : ℝ) : ℂ)) := by
    rw [← fderiv_comp_add_right]
    exact fderiv_fun_sub h1 h2
  rw [h3]
  simp only [profile_V, sub_apply]
  ring

/-- The derivative in the translation of a pairing. -/
private lemma profile_shift_deriv {F v : ℂ → ℂ} (hF : profile_Tst F) (hv : profile_Tst v) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => ∫ z, F (z + ((-τ : ℝ) : ℂ)) * v z)
      (-derivPair 1 F (fun z => v (z + (τ : ℂ)))) τ := by
  obtain ⟨A, hA0, hA, -, ρ, h0, -⟩ := hv.grad
  have hFc := hF.cont
  have hvc := hv.cont
  have hFd := (hF.shift ((-τ : ℝ) : ℂ)).ae_diff
  obtain ⟨⟨K, hK⟩, -⟩ := hF
  have hvi : Integrable fun z => ‖v z‖ * (K : ℝ) := by
    refine (profile_int_disk' (f := v) hvc.aestronglyMeasurable h0 fun z _ => hA z).norm.mul_const _
  have hF' (x : ℝ) : Integrable fun z => F (z + ((-x : ℝ) : ℂ)) * v z := by
    have hc : Continuous fun z => F (z + ((-x : ℝ) : ℂ)) * v z :=
      (hFc.comp (continuous_add_const _)).mul hvc
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_closedBall (0 : ℂ) ρ) fun z hz => ?_)
    rw [h0 z (by simpa using hz), mul_zero]
  have key := (hasDerivAt_integral_of_dominated_loc_of_lip (μ := (volume : Measure ℂ))
    (F := fun (x : ℝ) z => F (z + ((-x : ℝ) : ℂ)) * v z) (x₀ := τ) (s := Set.univ)
    (F' := fun z => -(fderiv ℝ F (z + ((-τ : ℝ) : ℂ)) 1) * v z)
    (bound := fun z => ‖v z‖ * (K : ℝ)) Filter.univ_mem
    (Filter.Eventually.of_forall fun x => (hF' x).aestronglyMeasurable) (hF' τ) ?_ ?_ hvi ?_).2
  · refine key.congr_deriv ?_
    simp only [neg_mul]
    rw [integral_neg, derivPair, ← integral_add_right_eq_self _ (τ : ℂ)]
    congr 2; funext z
    rw [show z + (τ : ℂ) + ((-τ : ℝ) : ℂ) = z by push_cast; ring]
  · exact ((((profile_measurable_dir F 1).comp (measurable_add_const _)).neg).mul
      hvc.measurable).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
    rw [Real.coe_nnabs, abs_of_nonneg (by positivity), dist_eq_norm, ← sub_mul, norm_mul, mul_comm,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := hK.dist_le_mul (z + ((-x : ℝ) : ℂ)) (z + ((-y : ℝ) : ℂ))
    rw [dist_eq_norm, dist_add_left, Complex.dist_of_im_eq (by simp)] at this
    simpa [dist_neg_neg] using this
  · filter_upwards [hFd] with z hz
    have h1 : HasFDerivAt F (fderiv ℝ F (z + ((-τ : ℝ) : ℂ))) (z + ((-τ : ℝ) : ℂ)) := by
      have := hz.hasFDerivAt
      rw [fderiv_comp_add_right] at this
      exact (hasFDerivAt_comp_add_right _).1 this
    have h2 : HasDerivAt (fun x : ℝ => z + ((-x : ℝ) : ℂ)) (-1) τ := by
      simpa using ((hasDerivAt_id τ).neg.ofReal_comp.const_add z)
    have h3 := (h1.comp_hasDerivAt τ h2).mul_const (v z)
    simpa using h3

/-- The translates of `F` along the first axis are close in the first norm, by the dual norms of
`(-Δ + α²) F` and `∂₁ F`. -/
private lemma profile_V_le : ∃ C : ℝ, 0 < C ∧ ∀ (F : ℂ → ℂ) (α D τ : ℝ), profile_Tst F → 0 ≤ α →
    α ≤ 2 → |τ| ≤ 3 → profile_DL (helmPair α F) D → profile_DL (derivPair 1 F) D →
    profile_Q (profile_V F τ) ≤ C * D ^ 2 := by
  set E := Real.exp 3 with hE
  have hE0 : 0 < E := Real.exp_pos _
  refine ⟨(6 * (1 + E + 4 * (3 * E))) ^ 2, by positivity,
    fun F α D τ hF hα hα2 hτ h1 h2 => ?_⟩
  have hD := h1.1
  have hNs {v : ℂ → ℂ} (hv : profile_Tst v) {x : ℝ} (hx : |x| ≤ 3) :
      Real.sqrt (profile_N2 fun z => v (z + (x : ℂ))) ≤ E * Real.sqrt (profile_N2 v) := by
    have h3 := Real.sqrt_le_sqrt (profile_N2_shift hv (x : ℂ))
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _))
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have key : profile_DL (helmPair 2 (profile_V F τ)) ((1 + E + 4 * (3 * E)) * D) := by
    refine ⟨by positivity, fun v hv => ?_⟩
    set N := Real.sqrt (profile_N2 v) with hN
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    have hVt := profile_V_tst hF τ
    have b1 : ‖helmPair α (profile_V F τ) v‖ ≤ (1 + E) * D * N := by
      rw [profile_V_helm hF α τ hv]
      refine (norm_sub_le _ _).trans ?_
      have h3 := h1.2 v hv
      have h4 := (h1.2 _ (hv.shift (τ : ℂ))).trans (mul_le_mul_of_nonneg_left (hNs hv hτ) hD)
      calc _ ≤ D * N + D * (E * N) := add_le_add h3 h4
        _ = _ := by ring
    have iV : Integrable fun z => profile_V F τ z * v z := by
      have hvc := hv.cont
      obtain ⟨-, ρ, h0⟩ := hv
      exact (hVt.cont.mul hvc).integrable_of_hasCompactSupport (HasCompactSupport.intro
        (isCompact_closedBall (0 : ℂ) ρ) fun z hz => by
          rw [Pi.mul_apply, h0 z (by simpa using hz), mul_zero])
    have b2 : ‖∫ z, profile_V F τ z * v z‖ ≤ 3 * E * D * N := by
      have h3 := (convex_Icc (-3 : ℝ) 3).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun τ : ℝ => ∫ z, F (z + ((-τ : ℝ) : ℂ)) * v z)
        (f' := fun τ : ℝ => -derivPair 1 F (fun z => v (z + (τ : ℂ)))) (C := D * (E * N))
        (x := τ) (y := 0)
        (fun x _ => (profile_shift_deriv hF hv x).hasDerivWithinAt) (fun x hx => by
          rw [norm_neg]
          exact (h2.2 _ (hv.shift (x : ℂ))).trans
            (mul_le_mul_of_nonneg_left (hNs hv (abs_le.2 hx)) hD))
        (abs_le.1 hτ) (by constructor <;> norm_num)
      have e : ∫ z, profile_V F τ z * v z = (∫ z, F (z + ((-0 : ℝ) : ℂ)) * v z) -
          ∫ z, F (z + ((-τ : ℝ) : ℂ)) * v z := by
        have hi (w : ℂ) : Integrable fun z => F (z + w) * v z := by
          have hvc := hv.cont
          obtain ⟨-, ρ, h0⟩ := hv
          exact ((hF.shift w).cont.mul hvc).integrable_of_hasCompactSupport
            (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) ρ) fun z hz => by
              rw [Pi.mul_apply, h0 z (by simpa using hz), mul_zero])
        rw [← integral_sub (hi _) (hi _)]
        congr 1; funext z
        simp only [profile_V, neg_zero, Complex.ofReal_zero, add_zero]
        ring
      rw [e]
      refine h3.trans ?_
      have h4 : ‖(0 : ℝ) - τ‖ ≤ 3 := by simpa using hτ
      calc _ ≤ D * (E * N) * 3 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    have e2 : helmPair 2 (profile_V F τ) v = helmPair α (profile_V F τ) v +
        ((4 - α ^ 2 : ℝ) : ℂ) * ∫ z, profile_V F τ z * v z := by
      obtain ⟨B, hB0, hB, hB', -⟩ := hVt.grad
      have ip := hv.int_pair (a := fun z => fderiv ℝ (profile_V F τ) z 1)
        (b := fun z => fderiv ℝ (profile_V F τ) z Complex.I)
        (c := fun z => (α : ℂ) ^ 2 * profile_V F τ z) (B := max B (|α| ^ 2 * B))
        (profile_measurable_dir _ 1) (profile_measurable_dir _ _)
        (hVt.cont.measurable.const_mul _)
        (fun z => (profile_norm_dir_le _ (hB' z) norm_one).trans (le_max_left _ _))
        (fun z => (profile_norm_dir_le _ (hB' z) Complex.norm_I).trans (le_max_left _ _))
        (fun z => by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left (hB z) (by positivity)).trans (le_max_right _ _))
      rw [helmPair, helmPair, ← integral_const_mul, ← integral_add ip (iV.const_mul _)]
      congr 1; funext z
      push_cast; ring
    have h5 : |4 - α ^ 2| ≤ 4 := by rw [abs_le]; constructor <;> nlinarith
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ (1 + E) * D * N + 4 * (3 * E * D * N) :=
          add_le_add b1 (mul_le_mul h5 b2 (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  refine (profile_ell (profile_V_tst hF τ) key).trans (le_of_eq ?_)
  ring

/-! ### Averages of a function at a small scale -/

local notation "disk₁" => Metric.closedBall (0 : ℂ) 1

/-- A radial change of the order of integration. -/
private lemma profile_radial {g : ℂ → ℝ} (hg : Measurable g) (h0 : ∀ z, 0 ≤ g z) {G : ℝ}
    (hG : ∀ z, g z ≤ G) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    IntervalIntegrable (fun t : ℝ => t * ∫ x in disk₁, ‖x‖ ^ 2 * g (t • x)) volume η 1 ∧
    ∫ t in η..1, t * ∫ x in disk₁, ‖x‖ ^ 2 * g (t • x) ≤ ∫ w in disk₁, g w := by
  have hB : MeasurableSet disk₁ := measurableSet_closedBall
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict disk₁) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hG0 : 0 ≤ G := (h0 0).trans (hG 0)
  let S : Set (ℝ × ℂ) := {p | ‖p.2‖ ≤ p.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd.norm measurable_fst
  let k : ℝ × ℂ → ℝ := S.indicator fun p => ‖p.2‖ ^ 2 * (p.1 ^ 3)⁻¹
  have hk : Measurable k := ((measurable_snd.norm.pow_const 2).mul
    (measurable_fst.pow_const 3).inv).indicator hS
  have hk0 (p : ℝ × ℂ) (hp : 0 ≤ p.1) : 0 ≤ k p := by
    by_cases h : p ∈ S
    · simp only [k, Set.indicator_of_mem h]; positivity
    · simp only [k, Set.indicator_of_notMem h, le_refl]
  have hI : Integrable (Function.uncurry fun (t : ℝ) (w : ℂ) => k (t, w) * g w)
      (((volume : Measure ℝ).restrict (Set.Ioc η 1)).prod
        ((volume : Measure ℂ).restrict disk₁)) := by
    refine Integrable.of_bound (C := (η ^ 3)⁻¹ * G)
      ((hk.mul (hg.comp measurable_snd)).aestronglyMeasurable) ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Ioc.prod hB)).2 (Filter.Eventually.of_forall ?_)
    rintro ⟨t, w⟩ ⟨⟨ht, _⟩, hw⟩
    have ht0 : 0 < t := hη.trans ht
    have hw1 : ‖w‖ ≤ 1 := by simpa using hw
    have h1 : k (t, w) ≤ (η ^ 3)⁻¹ := by
      by_cases h : (t, w) ∈ S
      · simp only [k, Set.indicator_of_mem h]
        calc _ ≤ 1 * (η ^ 3)⁻¹ := mul_le_mul (pow_le_one₀ (norm_nonneg _) hw1)
              (inv_anti₀ (by positivity) (pow_le_pow_left₀ hη.le ht.le 3)) (by positivity)
              zero_le_one
          _ = _ := one_mul _
      · simp only [k, Set.indicator_of_notMem h]; positivity
    have h2 := hk0 (t, w) ht0.le
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (mul_nonneg h2 (h0 w))]
    exact mul_le_mul h1 (hG w) (h0 w) (by positivity)
  have e (t : ℝ) (ht : t ∈ Set.Ioc η 1) : t * ∫ x in disk₁, ‖x‖ ^ 2 * g (t • x) =
      ∫ w in disk₁, k (t, w) * g w := by
    have ht0 : 0 < t := hη.trans ht.1
    let φ : ℂ → ℝ := fun w => t ^ 2 * (k (t, w) * g w)
    have h1 : t * ∫ x in disk₁, ‖x‖ ^ 2 * g (t • x) = ∫ x, φ (t • x) := by
      rw [← integral_indicator hB, ← integral_const_mul]
      congr 1; funext x
      have hn : ‖t • x‖ = t * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
      by_cases hx : ‖x‖ ≤ 1
      · have hm : (t, t • x) ∈ S := by
          change ‖t • x‖ ≤ t
          rw [hn]; exact mul_le_of_le_one_right ht0.le hx
        rw [Set.indicator_of_mem (by simpa using hx)]
        simp only [φ, k, Set.indicator_of_mem hm, hn]
        field_simp
      · have hm : (t, t • x) ∉ S := by
          change ¬‖t • x‖ ≤ t
          rw [hn, not_le]; exact lt_mul_of_one_lt_right ht0 (not_le.1 hx)
        rw [Set.indicator_of_notMem (by simpa using hx)]
        simp only [φ, k, Set.indicator_of_notMem hm, zero_mul, mul_zero]
    rw [h1, Measure.integral_comp_smul, Complex.finrank_real_complex, smul_eq_mul,
      abs_of_nonneg (by positivity), integral_const_mul, ← integral_indicator hB]
    have h2 : (∫ w, k (t, w) * g w) = ∫ w, (disk₁).indicator (fun w => k (t, w) * g w) w := by
      congr 1; funext w
      by_cases hw : ‖w‖ ≤ 1
      · rw [Set.indicator_of_mem (by simpa using hw)]
      · have hm : (t, w) ∉ S := fun h => hw (le_trans h ht.2)
        rw [Set.indicator_of_notMem (by simpa using hw)]
        simp only [k, Set.indicator_of_notMem hm, zero_mul]
    rw [h2]
    field_simp
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hη1]
    refine hI.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using (e t ht).symm
  rw [intervalIntegral.integral_of_le hη1, setIntegral_congr_fun measurableSet_Ioc e,
    integral_integral_swap hI]
  have ig : IntegrableOn g disk₁ := Integrable.of_bound (C := G) hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (h0 z)]; exact hG z)
  refine integral_mono hI.integral_prod_right ig fun w => ?_
  simp only
  rw [integral_mul_const]
  refine mul_le_of_le_one_left (h0 w) ?_
  rcases (norm_nonneg w).eq_or_lt with hr | hr
  · have : (fun t => k (t, w)) = fun _ => 0 := by
      funext t
      by_cases h : (t, w) ∈ S
      · simp only [k, Set.indicator_of_mem h, ← hr]; simp
      · simp only [k, Set.indicator_of_notMem h]
    rw [this]; simp
  set r := ‖w‖ with hrd
  have hT : MeasurableSet (Set.Ici r) := measurableSet_Ici
  have e2 : (fun t => k (t, w)) = (Set.Ici r).indicator fun t => r ^ 2 * (t ^ 3)⁻¹ := by
    funext t
    by_cases h : r ≤ t
    · rw [Set.indicator_of_mem h]
      exact Set.indicator_of_mem (show (t, w) ∈ S from h) _
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_of_notMem (show (t, w) ∉ S from h) _
  rw [e2, setIntegral_indicator hT]
  rcases le_total r 1 with hr1 | hr1
  · have hc : ContinuousOn (fun t : ℝ => r ^ 2 * (t ^ 3)⁻¹) (Set.Icc r 1) :=
      continuousOn_const.mul ((continuousOn_id.pow 3).inv₀ fun t ht =>
        (pow_pos (hr.trans_le ht.1) 3).ne')
    refine (setIntegral_mono_set (hc.integrableOn_compact isCompact_Icc)
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun t ht => ?_))
      (Filter.Eventually.of_forall fun t =>
        show t ∈ Set.Ioc η 1 ∩ Set.Ici r → t ∈ Set.Icc r 1 from fun ht => ⟨ht.2, ht.1.2⟩)).trans ?_
    · have : 0 < t := hr.trans_le ht.1
      simp only [Pi.zero_apply]; positivity
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr1,
        intervalIntegral.integral_const_mul]
      have e3 : ∫ t in r..1, (t ^ 3)⁻¹ = ∫ t in r..1, t ^ (-3 : ℤ) := by
        congr 1
      rw [e3, integral_zpow (Or.inr ⟨by norm_num, fun h => by
        rw [Set.uIcc_of_le hr1] at h; exact absurd h.1 (not_le.2 hr)⟩)]
      norm_num
      field_simp
      nlinarith [sq_nonneg r]
  · have : Set.Ioc η 1 ∩ Set.Ici r ⊆ {1} := fun t ht => le_antisymm ht.1.2 (hr1.trans ht.2)
    rw [Measure.restrict_zero_set (measure_mono_null this (by simp))]
    simp

private lemma profile_opt {x a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ l : ℝ, 0 < l → x ≤ l * a + l⁻¹ * b) : x ≤ 2 * Real.sqrt a * Real.sqrt b := by
  have sa := Real.sqrt_pos.2 ha
  rcases hb.eq_or_lt with hb | hb
  · rw [← hb, Real.sqrt_zero, mul_zero]
    by_contra hx
    push Not at hx
    have := h (x / (2 * a)) (by positivity)
    rw [← hb, mul_zero, add_zero] at this
    have e : x / (2 * a) * a = x / 2 := by field_simp
    linarith
  · have sb := Real.sqrt_pos.2 hb
    refine (h (Real.sqrt b / Real.sqrt a) (by positivity)).trans (le_of_eq ?_)
    have h1 := Real.mul_self_sqrt ha.le
    have h2 := Real.mul_self_sqrt hb.le
    rw [inv_div]
    have e1 : Real.sqrt b / Real.sqrt a * a = Real.sqrt b * Real.sqrt a := by
      nth_rw 2 [← h1]; field_simp
    have e2 : Real.sqrt a / Real.sqrt b * b = Real.sqrt b * Real.sqrt a := by
      nth_rw 2 [← h2]; field_simp
    rw [e1, e2]; ring

private lemma profile_dir_sq (L : ℂ →L[ℝ] ℂ) (x : ℂ) :
    ‖L x‖ ^ 2 ≤ ‖x‖ ^ 2 * (‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2) := by
  have e : L x = x.re • L 1 + x.im • L Complex.I := by
    conv_lhs => rw [show x = x.re • (1 : ℂ) + x.im • Complex.I by simp]
    rw [map_add, map_smul, map_smul]
  have h1 : ‖L x‖ ≤ |x.re| * ‖L 1‖ + |x.im| * ‖L Complex.I‖ := by
    rw [e]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  rw [Complex.sq_norm x, Complex.normSq_apply]
  nlinarith [sq_nonneg (|x.re| * ‖L Complex.I‖ - |x.im| * ‖L 1‖), sq_abs x.re, sq_abs x.im]

private lemma profile_ae_smul {V : ℂ → ℂ} (hV : ∀ᵐ z, DifferentiableAt ℝ V z) {t : ℝ} (ht : t ≠ 0) :
    ∀ᵐ x : ℂ, DifferentiableAt ℝ V (t • x) := by
  rw [ae_iff] at hV ⊢
  have := Measure.addHaar_preimage_smul (volume : Measure ℂ) ht {z | ¬DifferentiableAt ℝ V z}
  rw [hV, mul_zero] at this
  exact this

/-- The average of `V` at the scale `η`, by the first norm of `V`; the loss is the square root of
the logarithm. -/
private lemma profile_avg : ∃ C : ℝ, 0 < C ∧ ∀ (V : ℂ → ℂ) (m : ℂ → ℝ) (M η : ℝ), profile_Tst V →
    Continuous m → (∀ z, 1 < ‖z‖ → m z = 0) → (∀ z, |m z| ≤ M) → 0 < η → η ≤ 1 →
    ‖∫ x, (m x : ℂ) * V (η • x)‖ ≤
      C * M * Real.sqrt (1 + Real.log (1 / η)) * Real.sqrt (profile_Q V) := by
  have hB : MeasurableSet disk₁ := measurableSet_closedBall
  have hfin : IsFiniteMeasure ((volume : Measure ℂ).restrict disk₁) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  set P : ℝ := volume.real disk₁ with hP
  have hP0 : 0 ≤ P := measureReal_nonneg
  have hW : ∀ x : ℂ, ‖x‖ ≤ 1 → 1 ≤ Real.exp 4 * planeW x ^ 2 := fun x hx => by
    have h1 := profile_jap_le x
    rw [profile_planeW_eq, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.one_le_exp ?_
    push_cast; linarith
  refine ⟨2 * Real.sqrt (P + 1) * Real.sqrt (Real.exp 4), by positivity,
    fun V m M η hV hm hm0 hmM hη hη1 => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hmM 0)
  have hLg : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  set Lg := Real.log (1 / η) with hLgd
  have hVc := hV.cont
  obtain ⟨B, hB0, hBv, hBd, -⟩ := hV.grad
  obtain ⟨⟨K, hK⟩, -⟩ := id hV
  set g := gradSq V with hg
  have hgm : Measurable g := profile_measurable_gradSq V
  have hg0 := profile_gradSq_nonneg V
  have hgB (z : ℂ) : g z ≤ 2 * B ^ 2 := profile_gradSq_le (hBd z)
  -- the averages and their derivative
  let A : ℝ → ℂ := fun t => ∫ x, (m x : ℂ) * V (t • x)
  let A' : ℝ → ℂ := fun t => ∫ x, (m x : ℂ) * fderiv ℝ V (t • x) x
  have hmc : Continuous fun x => (m x : ℂ) := Complex.continuous_ofReal.comp hm
  have hm1 (x : ℂ) (hx : ‖x‖ ≤ 1 → False) : (m x : ℂ) = 0 := by
    rw [hm0 x (not_le.1 hx), Complex.ofReal_zero]
  have hcA (t : ℝ) : Continuous fun x : ℂ => (m x : ℂ) * V (t • x) :=
    hmc.mul (hVc.comp (continuous_const_smul t))
  have hiA (t : ℝ) : Integrable fun x : ℂ => (m x : ℂ) * V (t • x) :=
    (hcA t).integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_closedBall (0 : ℂ) 1) fun x hx => by
        rw [hm1 x (by simpa using hx), zero_mul])
  have hdA (t : ℝ) (ht : 0 < t) : HasDerivAt A (A' t) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ := (volume : Measure ℂ))
      (F := fun (t : ℝ) x => (m x : ℂ) * V (t • x)) (x₀ := t) (s := Set.univ)
      (bound := (disk₁).indicator fun _ => M * K) Filter.univ_mem
      (Filter.Eventually.of_forall fun t => (hcA t).aestronglyMeasurable) (hiA t) ?_ ?_ ?_ ?_).2
    · refine (hmc.measurable.mul ?_).aestronglyMeasurable
      have h1 : Measurable fun x : ℂ => fderiv ℝ V (t • x) :=
        (measurable_fderiv ℝ V).comp (measurable_const_smul t)
      exact ContinuousLinearMap.measurable_apply₂.comp (h1.prodMk measurable_id)
    · refine Filter.Eventually.of_forall fun x => LipschitzOnWith.of_dist_le_mul
        fun s _ s' _ => ?_
      by_cases hx : ‖x‖ ≤ 1
      · rw [Set.indicator_of_mem (by simpa using hx), Real.coe_nnabs,
          abs_of_nonneg (mul_nonneg hM0 K.coe_nonneg), dist_eq_norm, ← mul_sub, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        refine mul_le_mul (hmM x) ?_ (norm_nonneg _) hM0
        rw [← dist_eq_norm]
        refine (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
        rw [dist_eq_norm, ← sub_smul, norm_smul, dist_eq_norm]
        exact mul_le_of_le_one_right (norm_nonneg _) hx
      · simp only [hm1 x hx, zero_mul, dist_self]
        positivity
    · exact (integrable_indicator_iff hB).2 (integrableOn_const measure_closedBall_lt_top.ne)
    · filter_upwards [profile_ae_smul hV.ae_diff ht.ne'] with x hx
      have h1 : HasDerivAt (fun s : ℝ => s • x) x t := by
        simpa using (hasDerivAt_id t).smul_const x
      exact (hx.hasFDerivAt.comp_hasDerivAt t h1).const_mul _
  -- pointwise bounds
  have hq : IntegrableOn (fun x => ‖V x‖ ^ 2) disk₁ := by
    refine Integrable.of_bound (C := B ^ 2) (hVc.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hBv x) 2
  have hgi : IntegrableOn g disk₁ := Integrable.of_bound (C := 2 * B ^ 2)
    hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hg0 x)]; exact hgB x)
  have hhi (t : ℝ) : IntegrableOn (fun x : ℂ => ‖x‖ ^ 2 * g (t • x)) disk₁ := by
    refine Integrable.of_bound (C := 1 * (2 * B ^ 2)) (((measurable_norm.pow_const 2).mul
      (hgm.comp (measurable_const_smul t))).aestronglyMeasurable)
      ((ae_restrict_iff' hB).2 (Filter.Eventually.of_forall fun x hx => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hg0 _))]
    exact mul_le_mul (pow_le_one₀ (norm_nonneg _) (by simpa using hx)) (hgB _) (hg0 _) zero_le_one
  have hset {f : ℂ → ℂ} : ∫ x, (m x : ℂ) * f x = ∫ x in disk₁, (m x : ℂ) * f x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [hm1 x (by simpa using hx), zero_mul]
  have hA1 (l : ℝ) (hl : 0 < l) :
      ‖A 1‖ ≤ M / 2 * (l * P + l⁻¹ * ∫ x in disk₁, ‖V x‖ ^ 2) := by
    have h1 : ‖A 1‖ ≤ ∫ x in disk₁, M / 2 * (l + l⁻¹ * ‖V x‖ ^ 2) := by
      simp only [A, one_smul]
      rw [hset]
      refine norm_integral_le_of_norm_le (((integrable_const _).add
        (hq.const_mul _)).const_mul _) (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right (hmM x) (norm_nonneg _)).trans ?_
      have h2 : 2 * ‖V x‖ ≤ l + l⁻¹ * ‖V x‖ ^ 2 := by
        have : 0 ≤ l⁻¹ * (l - ‖V x‖) ^ 2 := by positivity
        have e : l⁻¹ * (l - ‖V x‖) ^ 2 = l + l⁻¹ * ‖V x‖ ^ 2 - 2 * ‖V x‖ := by field_simp; ring
        linarith
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ M / 2 by positivity)
      linarith
    refine h1.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (integrable_const _) (hq.const_mul _), integral_const_mul,
      integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm l]
  have hA2 (l : ℝ) (hl : 0 < l) (t : ℝ) (ht : 0 < t) :
      ‖A' t‖ ≤ M / 2 * (l * P * t⁻¹ + l⁻¹ * (t * ∫ x in disk₁, ‖x‖ ^ 2 * g (t • x))) := by
    have h1 : ‖A' t‖ ≤ ∫ x in disk₁, M / 2 * (l * t⁻¹ + l⁻¹ * t * (‖x‖ ^ 2 * g (t • x))) := by
      simp only [A']
      rw [hset]
      refine norm_integral_le_of_norm_le (((integrable_const _).add
        ((hhi t).const_mul _)).const_mul _) (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right (hmM x) (norm_nonneg _)).trans ?_
      have h3 := profile_dir_sq (fderiv ℝ V (t • x)) x
      set y := ‖fderiv ℝ V (t • x) x‖
      have h2 : 2 * y ≤ l * t⁻¹ + l⁻¹ * t * y ^ 2 := by
        have : 0 ≤ l⁻¹ * t * (l * t⁻¹ - y) ^ 2 := by positivity
        have e : l⁻¹ * t * (l * t⁻¹ - y) ^ 2 = l * t⁻¹ + l⁻¹ * t * y ^ 2 - 2 * y := by
          field_simp; ring
        linarith
      have h4 : y ^ 2 ≤ ‖x‖ ^ 2 * g (t • x) := h3
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ l⁻¹ * t by positivity)
      have := mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl h5))
        (show 0 ≤ M / 2 by positivity)
      linarith
    refine h1.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (integrable_const _) ((hhi t).const_mul _),
      integral_const_mul (l⁻¹ * t), integral_const, measureReal_restrict_apply_univ, smul_eq_mul,
      ← hP]
    ring
  obtain ⟨hr1, hr2⟩ := profile_radial hgm hg0 hgB hη hη1
  have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume η 1 :=
    ContinuousOn.intervalIntegrable (continuousOn_id.inv₀ fun t ht => by
      rw [Set.uIcc_of_le hη1] at ht; exact (hη.trans_le ht.1).ne')
  have hbi (l : ℝ) : IntervalIntegrable (fun t : ℝ => M / 2 * (l * P * t⁻¹ +
      l⁻¹ * (t * ∫ x in disk₁, ‖x‖ ^ 2 * g (t • x)))) volume η 1 :=
    ((hinv.const_mul _).add (hr1.const_mul _)).const_mul _
  have hA'i : IntervalIntegrable A' volume η 1 := by
    refine (hbi 1).mono_fun ?_ ?_
    · have h1 : AEStronglyMeasurable (deriv A) (volume.restrict (Set.uIoc η 1)) :=
        (stronglyMeasurable_deriv A).aestronglyMeasurable
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hη1] at ht
      exact (hdA t (hη.trans ht.1)).deriv
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hη1] at ht
      exact (hA2 1 one_pos t (hη.trans ht.1)).trans (le_abs_self _)
  have hftc : ∫ t in η..1, A' t = A 1 - A η :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
      rw [Set.uIcc_of_le hη1] at ht
      exact hdA t (hη.trans_le ht.1)) hA'i
  set q := (∫ x in disk₁, ‖V x‖ ^ 2) + ∫ x in disk₁, g x with hqd
  have hq0 : 0 ≤ q := add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg hg0)
  have hqQ : q ≤ Real.exp 4 * profile_Q V := by
    rw [hqd, ← integral_add hq hgi, profile_Q, ← integral_const_mul]
    refine (setIntegral_mono_on (hq.add hgi)
      ((hV.int_w profile_w2_cont).const_mul _).integrableOn hB fun x hx => ?_).trans
      (setIntegral_le_integral ((hV.int_w profile_w2_cont).const_mul _)
        (Filter.Eventually.of_forall fun x => ?_))
    · rw [← mul_assoc]
      exact le_mul_of_one_le_left (add_nonneg (sq_nonneg _) (hg0 x)) (hW x (by simpa using hx))
    · have := hg0 x
      simp only [Pi.zero_apply]; positivity
  have key : ‖A η‖ ≤
      2 * Real.sqrt (M / 2 * (P + 1) * (1 + Lg)) * Real.sqrt (M / 2 * q) ∨ M = 0 := by
    rcases hM0.eq_or_lt with h | hM
    · exact Or.inr h.symm
    refine Or.inl (profile_opt (by positivity) (by positivity) fun l hl => ?_)
    have h1 : ‖A η‖ ≤ ‖A 1‖ + ‖∫ t in η..1, A' t‖ := by
      rw [hftc]
      have := norm_sub_le (A 1) (A 1 - A η)
      rwa [sub_sub_cancel] at this
    have h2 : ‖∫ t in η..1, A' t‖ ≤ M / 2 * (l * P * Lg + l⁻¹ * ∫ x in disk₁, g x) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le hη1
        (Filter.Eventually.of_forall fun t ht => hA2 l hl t (hη.trans ht.1)) (hbi l)).trans ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hinv.const_mul _)
        (hr1.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_inv_of_pos hη one_pos]
      gcongr
    have h3 := hA1 l hl
    have h4 : 0 ≤ M / 2 * l * (1 + Lg) := by positivity
    rw [hqd]
    linarith
  have hgoal : ‖A η‖ ≤ 2 * Real.sqrt (P + 1) * Real.sqrt (Real.exp 4) * M * Real.sqrt (1 + Lg) *
      Real.sqrt (profile_Q V) := by
    rcases key with key | hM
    · refine key.trans ?_
      have e1 : Real.sqrt (M / 2 * (P + 1) * (1 + Lg)) =
          Real.sqrt (M / 2) * Real.sqrt (P + 1) * Real.sqrt (1 + Lg) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      have e2 : Real.sqrt (M / 2 * q) ≤
          Real.sqrt (M / 2) * (Real.sqrt (Real.exp 4) * Real.sqrt (profile_Q V)) := by
        rw [Real.sqrt_mul (by positivity), ← Real.sqrt_mul (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hqQ) (Real.sqrt_nonneg _)
      have e3 := Real.mul_self_sqrt (show 0 ≤ M / 2 by positivity)
      rw [e1]
      calc _ ≤ 2 * (Real.sqrt (M / 2) * Real.sqrt (P + 1) * Real.sqrt (1 + Lg)) *
            (Real.sqrt (M / 2) * (Real.sqrt (Real.exp 4) * Real.sqrt (profile_Q V))) := by gcongr
        _ = 2 * (Real.sqrt (M / 2) * Real.sqrt (M / 2)) * Real.sqrt (P + 1) * Real.sqrt (1 + Lg) *
            Real.sqrt (Real.exp 4) * Real.sqrt (profile_Q V) := by ring
        _ = (M * Real.sqrt (P + 1) * Real.sqrt (1 + Lg) *
            Real.sqrt (Real.exp 4) * Real.sqrt (profile_Q V)) := by rw [e3]; ring
        _ ≤ 2 * (M * Real.sqrt (P + 1) * Real.sqrt (1 + Lg) *
            Real.sqrt (Real.exp 4) * Real.sqrt (profile_Q V)) :=
              le_mul_of_one_le_left (by positivity) one_le_two
        _ = _ := by ring
    · have : A η = 0 := by
        simp only [A]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
        have h1 := hmM x
        rw [hM] at h1
        have h2 : m x = 0 := abs_nonpos_iff.1 h1
        simp [h2]
      rw [this, norm_zero]; positivity
  exact hgoal

private lemma profile_vol (s t : Set ℝ) :
    volume (Complex.reProdIm s t) = volume s * volume t := by
  rw [show Complex.reProdIm s t = Complex.measurableEquivRealProd ⁻¹' (s ×ˢ t) from rfl,
    Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod]

/-! ### The equation along the second axis -/

/-- A smooth even probability density on the line with support in `[-ρ, ρ]`. -/
private lemma profile_kernel {ρ : ℝ} (hρ : 0 < ρ) : ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧
    (∀ s, k (-s) = k s) ∧ (∀ s, 0 ≤ k s) ∧ (∀ s, ρ < |s| → k s = 0) ∧ ∫ s, k s = 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  refine ⟨f.normed volume, f.contDiff_normed, fun s => f.normed_neg s, fun s => f.nonneg_normed s,
    fun s hs => ?_, f.integral_normed⟩
  have : f s = 0 := f.zero_of_le_dist (by simpa [f] using hs.le)
  rw [ContDiffBump.normed_def, this, zero_div]

/-- The averages of `F` over horizontal lines. -/
def profile_line (k : ℝ → ℝ) (F : ℂ → ℂ) (c r : ℝ) : ℂ := ∫ s : ℝ, (k (s - c) : ℂ) * F ⟨s, r⟩

/-- The solution of `φ'' = α² φ` on both sides of zero, with zeros at `± b`. -/
def profile_tent (α b r : ℝ) : ℝ := α⁻¹ * Real.sinh (α * max (b - |r|) 0)

/-- The derivative of `profile_tent` outside `0, ± b`. -/
def profile_tent' (α b r : ℝ) : ℝ :=
  if |r| < b then (if 0 < r then -Real.cosh (α * (b - r)) else Real.cosh (α * (b + r))) else 0

private lemma profile_tent_deriv {α b r : ℝ} (hα : 0 < α) (h0 : r ≠ 0) (hb : |r| ≠ b) :
    HasDerivAt (profile_tent α b) (profile_tent' α b r) r := by
  rcases lt_or_gt_of_ne hb with h | h
  · rw [profile_tent', ite_eq_left h]
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · rw [ite_eq_right (not_lt.2 h1.le)]
      have e : profile_tent α b =ᶠ[nhds r] fun r => α⁻¹ * Real.sinh (α * (b + r)) := by
        rw [abs_of_neg h1] at h
        filter_upwards [Ioo_mem_nhds (show -b < r by linarith) h1] with x hx
        rw [profile_tent, abs_of_neg hx.2, sub_neg_eq_add, max_eq_left (by linarith [hx.1])]
      refine HasDerivAt.congr_of_eventuallyEq ?_ e
      have := ((((hasDerivAt_id r).const_add b).const_mul α).sinh).const_mul α⁻¹
      refine this.congr_deriv ?_
      simp only [id, mul_one]
      field_simp
    · rw [ite_eq_left h1]
      have e : profile_tent α b =ᶠ[nhds r] fun r => α⁻¹ * Real.sinh (α * (b - r)) := by
        rw [abs_of_pos h1] at h
        filter_upwards [Ioo_mem_nhds h1 h] with x hx
        rw [profile_tent, abs_of_pos hx.1, max_eq_left (by linarith [hx.2])]
      refine HasDerivAt.congr_of_eventuallyEq ?_ e
      have := ((((hasDerivAt_id r).const_sub b).const_mul α).sinh).const_mul α⁻¹
      refine this.congr_deriv ?_
      simp only [id]
      field_simp
  · rw [profile_tent', ite_eq_right (not_lt.2 h.le)]
    have e : profile_tent α b =ᶠ[nhds r] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h] with x hx
      have hx' : b < |x| := hx
      rw [profile_tent, max_eq_right (by linarith), mul_zero, Real.sinh_zero, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq e

private lemma profile_sinh_le (t : ℝ) : Real.sinh t ≤ t * Real.exp t := by
  have h := Real.add_one_le_exp (-(2 * t))
  have h1 : Real.exp (-t) = Real.exp t * Real.exp (-(2 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.sinh_eq, h1]
  nlinarith [Real.exp_pos t]

private lemma profile_cosh_le {t : ℝ} (ht : 0 ≤ t) : Real.cosh t ≤ Real.exp t := by
  rw [Real.cosh_eq]
  have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
  linarith

private lemma profile_tent_zero {α b r : ℝ} (h : b ≤ |r|) : profile_tent α b r = 0 := by
  rw [profile_tent, max_eq_right (by linarith), mul_zero, Real.sinh_zero, mul_zero]

private lemma profile_tent_le {α b r : ℝ} (hα : 0 < α) (h : |r| ≤ b) :
    |profile_tent α b r| ≤ b * Real.exp (α * (b - |r|)) ∧
    |profile_tent' α b r| ≤ Real.exp (α * (b - |r|)) := by
  have hr := abs_nonneg r
  have h0 : 0 ≤ α * (b - |r|) := mul_nonneg hα.le (by linarith)
  constructor
  · rw [profile_tent, max_eq_left (by linarith), abs_of_nonneg (mul_nonneg (inv_nonneg.2 hα.le)
      (Real.sinh_nonneg_iff.2 h0)), inv_mul_le_iff₀ hα]
    refine (profile_sinh_le _).trans ?_
    have := mul_le_mul_of_nonneg_right (show α * (b - |r|) ≤ α * b by nlinarith)
      (Real.exp_pos (α * (b - |r|))).le
    linarith
  · unfold profile_tent'
    split_ifs with h1 h2
    · rw [abs_neg, abs_of_pos (Real.cosh_pos _), abs_of_pos h2]
      rw [abs_of_pos h2] at h0
      exact profile_cosh_le h0
    · rw [abs_of_nonpos (not_lt.1 h2)] at h0 ⊢
      rw [sub_neg_eq_add] at h0 ⊢
      rw [abs_of_pos (Real.cosh_pos _)]
      exact profile_cosh_le h0
    · rw [abs_zero]; exact (Real.exp_pos _).le

private lemma profile_tent_lip {α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b) :
    ∃ K, LipschitzWith K (profile_tent α b) := by
  have h1 : LipschitzOnWith ⟨Real.exp (α * b), (Real.exp_pos _).le⟩
      (fun x => α⁻¹ * Real.sinh (α * x)) (Set.Icc 0 b) := by
    refine (convex_Icc 0 b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun x => Real.cosh (α * x)) (fun x _ => ?_) fun x hx => ?_
    · have := (((hasDerivAt_id x).const_mul α).sinh).const_mul α⁻¹
      refine (this.congr_deriv ?_).hasDerivWithinAt
      simp only [id]
      field_simp
    · change ‖Real.cosh (α * x)‖ ≤ Real.exp (α * b)
      rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
      exact (profile_cosh_le (mul_nonneg hα.le hx.1)).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx.2 hα.le))
  have h2 : LipschitzWith 1 fun r : ℝ => max (b - |r|) 0 := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm x y]
    exact abs_abs_sub_abs_le _ _
  refine ⟨_, lipschitzOnWith_univ.1 (h1.comp h2.lipschitzOnWith fun r _ => ⟨le_max_right _ _, ?_⟩)⟩
  exact max_le (by linarith [abs_nonneg r]) hb

/-- Integration by parts on both sides of zero, for real functions. -/
private lemma profile_ode_real {h : ℝ → ℝ} {K : NNReal} (hh : LipschitzWith K h) {α b : ℝ}
    (_hα : 0 < α) (hb : 0 ≤ b) :
    IntervalIntegrable (fun r => deriv h r * profile_tent' α b r +
      α ^ 2 * h r * profile_tent α b r) volume (-b) b ∧
    ∫ r in (-b)..b, (deriv h r * profile_tent' α b r + α ^ 2 * h r * profile_tent α b r) =
      2 * Real.cosh (α * b) * h 0 - h b - h (-b) := by
  have hac (x y : ℝ) : AbsolutelyContinuousOnInterval h x y :=
    (hh.lipschitzOnWith (s := Set.uIcc x y)).absolutelyContinuousOnInterval
  have hcc (x y : ℝ) (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) : AbsolutelyContinuousOnInterval w x y := by
    obtain ⟨K, hK⟩ := hw.contDiffOn.exists_lipschitzOnWith (s := Set.uIcc x y) one_ne_zero
      (convex_uIcc x y) isCompact_uIcc
    exact hK.absolutelyContinuousOnInterval
  let w₁ : ℝ → ℝ := fun r => Real.cosh (α * (b - r))
  let w₂ : ℝ → ℝ := fun r => Real.cosh (α * (b + r))
  have hw₁ : ContDiff ℝ 1 w₁ :=
    Real.contDiff_cosh.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hw₂ : ContDiff ℝ 1 w₂ :=
    Real.contDiff_cosh.comp (contDiff_const.mul (contDiff_const.add contDiff_id))
  have dw₁ (r : ℝ) : deriv w₁ r = -(α * Real.sinh (α * (b - r))) := by
    have := (((hasDerivAt_id r).const_sub b).const_mul α).cosh
    exact this.deriv.trans (by simp only [id]; ring)
  have dw₂ (r : ℝ) : deriv w₂ r = α * Real.sinh (α * (b + r)) := by
    have := (((hasDerivAt_id r).const_add b).const_mul α).cosh
    exact this.deriv.trans (by simp only [id]; ring)
  have i₁ := (hac 0 b).integral_deriv_mul_eq_sub (hcc 0 b w₁ hw₁)
  have i₂ := (hac (-b) 0).integral_deriv_mul_eq_sub (hcc (-b) 0 w₂ hw₂)
  have hne : ∀ᵐ r : ℝ, r ≠ 0 ∧ r ≠ b ∧ r ≠ -b := by
    filter_upwards [Measure.ae_ne volume 0, Measure.ae_ne volume b, Measure.ae_ne volume (-b)]
      with r h1 h2 h3 using ⟨h1, h2, h3⟩
  have int (x y : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) : IntervalIntegrable
      (fun r => deriv h r * w r + h r * deriv w r) volume x y := by
    refine ((hac x y).intervalIntegrable_deriv.mul_continuousOn hw.continuous.continuousOn).add ?_
    exact (hh.continuous.mul (hw.continuous_deriv le_rfl)).intervalIntegrable _ _
  have c₁ : ∀ᵐ r : ℝ, r ∈ Set.uIoc 0 b → deriv h r * profile_tent' α b r +
      α ^ 2 * h r * profile_tent α b r = -(deriv h r * w₁ r + h r * deriv w₁ r) := by
    filter_upwards [hne] with r hr hr'
    rw [Set.uIoc_of_le hb] at hr'
    have h1 : r < b := lt_of_le_of_ne hr'.2 hr.2.1
    rw [profile_tent', profile_tent, abs_of_pos hr'.1, ite_eq_left h1, ite_eq_left hr'.1, dw₁,
      max_eq_left (by linarith)]
    simp only [w₁]
    field_simp
    ring
  have c₂ : ∀ᵐ r : ℝ, r ∈ Set.uIoc (-b) 0 → deriv h r * profile_tent' α b r +
      α ^ 2 * h r * profile_tent α b r = deriv h r * w₂ r + h r * deriv w₂ r := by
    filter_upwards [hne] with r hr hr'
    rw [Set.uIoc_of_le (by linarith)] at hr'
    have h2 : r < 0 := lt_of_le_of_ne hr'.2 hr.1
    rw [profile_tent', profile_tent, abs_of_neg h2, ite_eq_left (by linarith [hr'.1]),
      ite_eq_right (not_lt.2 h2.le), dw₂, max_eq_left (by linarith [hr'.1]), sub_neg_eq_add]
    simp only [w₂]
    field_simp
  have j₁ := (int 0 b hw₁).neg.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
    (c₁.mono fun r h1 h2 => (h1 h2).symm))
  have j₂ := (int (-b) 0 hw₂).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
    (c₂.mono fun r h1 h2 => (h1 h2).symm))
  refine ⟨j₂.trans j₁, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals j₂ j₁,
    intervalIntegral.integral_congr_ae c₁, intervalIntegral.integral_congr_ae c₂,
    intervalIntegral.integral_neg, i₁, i₂]
  simp only [w₁, w₂, sub_self, sub_zero, add_zero, add_neg_cancel, mul_zero, Real.cosh_zero]
  ring

/-- Integration by parts on both sides of zero. -/
private lemma profile_ode {h : ℝ → ℂ} {K : NNReal} (hh : LipschitzWith K h) {α b : ℝ}
    (hα : 0 < α) (hb : 0 ≤ b) :
    ∫ r, (deriv h r * profile_tent' α b r + (α : ℂ) ^ 2 * h r * profile_tent α b r) =
      2 * Real.cosh (α * b) * h 0 - h b - h (-b) := by
  have hr : LipschitzWith K fun r => (h r).re := LipschitzWith.of_dist_le_mul fun x y => by
    refine le_trans ?_ (hh.dist_le_mul x y)
    rw [Real.dist_eq, dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hi : LipschitzWith K fun r => (h r).im := LipschitzWith.of_dist_le_mul fun x y => by
    refine le_trans ?_ (hh.dist_le_mul x y)
    rw [Real.dist_eq, dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  obtain ⟨r1, r2⟩ := profile_ode_real hr hα hb
  obtain ⟨s1, s2⟩ := profile_ode_real hi hα hb
  have hs : ∫ r, (deriv h r * profile_tent' α b r + (α : ℂ) ^ 2 * h r * profile_tent α b r) =
      ∫ r in (-b)..b, (deriv h r * profile_tent' α b r +
        (α : ℂ) ^ 2 * h r * profile_tent α b r) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_).symm
    have h1 : b < |r| := by
      by_contra h
      exact hr (abs_le.1 (not_lt.1 h))
    rw [profile_tent_zero h1.le, profile_tent', ite_eq_right (not_lt.2 h1.le)]
    simp
  have e : ∀ᵐ r : ℝ, r ∈ Set.uIoc (-b) b → deriv h r * profile_tent' α b r +
      (α : ℂ) ^ 2 * h r * profile_tent α b r =
      ((deriv (fun r => (h r).re) r * profile_tent' α b r +
        α ^ 2 * (h r).re * profile_tent α b r : ℝ) : ℂ) +
      ((deriv (fun r => (h r).im) r * profile_tent' α b r +
        α ^ 2 * (h r).im * profile_tent α b r : ℝ) : ℂ) * Complex.I := by
    filter_upwards [hh.ae_differentiableAt_real] with r hd _
    have h1 : deriv (fun r => (h r).re) r = (deriv h r).re :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hd.hasDerivAt).deriv
    have h2 : deriv (fun r => (h r).im) r = (deriv h r).im :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hd.hasDerivAt).deriv
    rw [h1, h2]
    apply Complex.ext <;> simp [← Complex.ofReal_pow]
  have hcst {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-b) b) :
      IntervalIntegrable (fun r => (f r : ℂ)) volume (-b) b := ⟨hf.1.ofReal, hf.2.ofReal⟩
  rw [hs, intervalIntegral.integral_congr_ae e, intervalIntegral.integral_add (hcst r1)
    ((hcst s1).mul_const _), intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, r2, s2]
  generalize Real.cosh (α * b) = q
  apply Complex.ext <;> simp

private lemma profile_ae_im (c : ℝ) : ∀ᵐ z : ℂ, z.im ≠ c := by
  have h : {z : ℂ | ¬z.im ≠ c} = Complex.reProdIm Set.univ {c} := by
    ext z; simp [Complex.mem_reProdIm]
  rw [ae_iff, h, profile_vol]
  simp

/-- The test `k(s - c) φ(r)` with `φ` the function `profile_tent`. -/
private lemma profile_tent_test {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hk0 : ∀ s, 1 < |s| → k s = 0)
    {M : ℝ} (hM : ∀ s, |k s| ≤ M) (hM' : ∀ s, |deriv k s| ≤ M) {α b c β : ℝ} (hα : 0 < α)
    (hb : 0 ≤ b) (hc : |c| ≤ 1) (hβ0 : 0 ≤ β) (hβ : α ≤ 1 + β) :
    profile_Tst (fun z => ((k (z.re - c) * profile_tent α b z.im : ℝ) : ℂ)) ∧
    (∀ᵐ z : ℂ, HasFDerivAt (fun z : ℂ => ((k (z.re - c) * profile_tent α b z.im : ℝ) : ℂ))
      (Complex.ofRealCLM ∘L ((k (z.re - c) * profile_tent' α b z.im) • Complex.imCLM +
        (profile_tent α b z.im * deriv k (z.re - c)) • Complex.reCLM)) z) ∧
    Real.sqrt (profile_N2 (fun z => ((k (z.re - c) * profile_tent α b z.im : ℝ) : ℂ))) ≤
      4 * Real.exp 3 * M * (1 + b) ^ 2 * Real.exp ((1 + β) * b) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set v : ℂ → ℂ := fun z => ((k (z.re - c) * profile_tent α b z.im : ℝ) : ℂ) with hv
  have hkc : HasCompactSupport k := HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1))
    fun s hs => hk0 s (by by_contra h; exact hs (abs_le.1 (not_lt.1 h)))
  have hv0 (z : ℂ) (hz : 1 < |z.re - c| ∨ b ≤ |z.im|) : v z = 0 := by
    rcases hz with h | h
    · simp only [hv, hk0 _ h, zero_mul, Complex.ofReal_zero]
    · simp only [hv, profile_tent_zero h, mul_zero, Complex.ofReal_zero]
  obtain ⟨Kk, hKk⟩ := (hk.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).lipschitzWith_of_hasCompactSupport
    hkc one_ne_zero
  obtain ⟨Kt, hKt⟩ := profile_tent_lip hα hb
  have hofR {f : ℂ → ℝ} {K : NNReal} (hf : LipschitzWith K f) :
      LipschitzWith K fun z => (f z : ℂ) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Complex.dist_of_im_eq (by simp)]
    simpa using hf.dist_le_mul x y
  have hre : LipschitzWith 1 fun z : ℂ => z.re - c := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right, ← Complex.sub_re, NNReal.coe_one,
      one_mul]
    exact Complex.abs_re_le_norm _
  have him : LipschitzWith 1 fun z : ℂ => z.im := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, dist_eq_norm, ← Complex.sub_im, NNReal.coe_one, one_mul]
    exact Complex.abs_im_le_norm _
  have htb (r : ℝ) : |profile_tent α b r| ≤ b * Real.exp (α * b) := by
    rcases le_total |r| b with h | h
    · refine (profile_tent_le hα h).1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hb)
      exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg r]) hα.le
    · rw [profile_tent_zero h, abs_zero]; positivity
  have hT : profile_Tst v := by
    refine ⟨?_, 2 + b, fun z hz => hv0 z ?_⟩
    · obtain ⟨K, hK⟩ := profile_lip_mul (a := fun z => ((k (z.re - c) : ℝ) : ℂ))
        (b := fun z => ((profile_tent α b z.im : ℝ) : ℂ)) (hofR (hKk.comp hre))
        (hofR (hKt.comp him)) hM0 (by positivity : 0 ≤ b * Real.exp (α * b))
        (fun z => by simpa using hM (z.re - c)) (fun z => by simpa using htb z.im)
      refine ⟨K, ?_⟩
      simp only [hv, Complex.ofReal_mul]
      exact hK
    · by_contra h
      push Not at h
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      have h2 := abs_sub_abs_le_abs_sub z.re c
      linarith [h.1, h.2]
  have hd : ∀ᵐ z : ℂ, HasFDerivAt v
      (Complex.ofRealCLM ∘L ((k (z.re - c) * profile_tent' α b z.im) • Complex.imCLM +
        (profile_tent α b z.im * deriv k (z.re - c)) • Complex.reCLM)) z := by
    filter_upwards [profile_ae_im 0, profile_ae_im b, profile_ae_im (-b)] with z h1 h2 h3
    have h4 : |z.im| ≠ b := fun h => by
      rcases (abs_eq hb).1 h with h | h
      · exact h2 h
      · exact h3 h
    have d1 := (profile_tent_deriv hα h1 h4).comp_hasFDerivAt z (Complex.imCLM.hasFDerivAt (x := z))
    have d2 := ((hk.differentiable (by simp) (z.re - c)).hasDerivAt).comp_hasFDerivAt z
      ((Complex.reCLM.hasFDerivAt (x := z)).sub_const c)
    have d3 := Complex.ofRealCLM.hasFDerivAt.comp z (d2.mul d1)
    refine d3.congr_fderiv ?_
    ext
    simp
    ring
  refine ⟨hT, hd, ?_⟩
  -- the norm
  set S : Set ℂ := Complex.reProdIm (Set.Icc (c - 1) (c + 1)) (Set.Icc (-b) b) with hS
  have hSv : volume S = ENNReal.ofReal (4 * b) := by
    rw [hS, profile_vol, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hSm : MeasurableSet S := (Complex.measurable_re measurableSet_Icc).inter
    (Complex.measurable_im measurableSet_Icc)
  set H : ℝ := (Real.exp 3) ^ 2 * (3 * M ^ 2 * (1 + b) ^ 2) * Real.exp ((1 + β) * b) ^ 2 with hH
  have hN : profile_N2 v ≤ ∫ z, S.indicator (fun _ => H) z := by
    refine integral_mono_ae (hT.int_w profile_inv2_cont) ((integrable_indicator_iff hSm).2
      (integrableOn_const (by rw [hSv]; exact ENNReal.ofReal_ne_top))) ?_
    filter_upwards [hd] with z hz
    have e1 : gradSq v z = (profile_tent α b z.im * deriv k (z.re - c)) ^ 2 +
        (k (z.re - c) * profile_tent' α b z.im) ^ 2 := by
      rw [gradSq, hz.fderiv]
      simp [mul_pow]
    have e2 : ‖v z‖ ^ 2 = (k (z.re - c) * profile_tent α b z.im) ^ 2 := by
      simp only [hv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [e1, e2]
    by_cases hzS : z ∈ S
    · rw [Set.indicator_of_mem hzS]
      have hz1 : |z.re - c| ≤ 1 := abs_le.2 ⟨by linarith [hzS.1.1], by linarith [hzS.1.2]⟩
      have hz2 : |z.im| ≤ b := abs_le.2 hzS.2
      obtain ⟨t1, t2⟩ := profile_tent_le hα hz2
      set E := Real.exp (α * (b - |z.im|)) with hE
      have hE0 : 0 < E := Real.exp_pos _
      have q1 : (k (z.re - c)) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
      have q2 : (deriv k (z.re - c)) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM' _) 2
      have q3 : (profile_tent α b z.im) ^ 2 ≤ (b * E) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) t1 2
      have q4 : (profile_tent' α b z.im) ^ 2 ≤ E ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) t2 2
      have q5 : (planeW z)⁻¹ * E ≤ Real.exp 3 * Real.exp ((1 + β) * b) := by
        rw [profile_planeW_eq, ← Real.exp_neg, neg_neg, hE, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 := profile_jap_le z
        have h2 := Complex.norm_le_abs_re_add_abs_im z
        have h3 := abs_sub_abs_le_abs_sub z.re c
        have h4 : α * (b - |z.im|) ≤ (1 + β) * (b - |z.im|) :=
          mul_le_mul_of_nonneg_right hβ (by linarith)
        have h5 : 0 ≤ β * |z.im| := mul_nonneg hβ0 (abs_nonneg _)
        linarith
      have q6 := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 (profile_pW_pos z).le) hE0.le) q5 2
      have q7 : (k (z.re - c) * profile_tent α b z.im) ^ 2 +
          ((profile_tent α b z.im * deriv k (z.re - c)) ^ 2 +
            (k (z.re - c) * profile_tent' α b z.im) ^ 2) ≤ 3 * M ^ 2 * (1 + b) ^ 2 * E ^ 2 := by
        have m1 := mul_le_mul q1 q3 (sq_nonneg _) (sq_nonneg _)
        have m2 := mul_le_mul q3 q2 (sq_nonneg _) (sq_nonneg _)
        have m3 := mul_le_mul q1 q4 (sq_nonneg _) (sq_nonneg _)
        have m4 : 0 ≤ M ^ 2 * E ^ 2 * (1 + b) := by positivity
        have m5 : 0 ≤ M ^ 2 * E ^ 2 * b ^ 2 := by positivity
        have m6 : 0 ≤ M ^ 2 * E ^ 2 * b := by positivity
        nlinarith
      calc _ ≤ (planeW z)⁻¹ ^ 2 * (3 * M ^ 2 * (1 + b) ^ 2 * E ^ 2) :=
            mul_le_mul_of_nonneg_left q7 (sq_nonneg _)
        _ = 3 * M ^ 2 * (1 + b) ^ 2 * ((planeW z)⁻¹ * E) ^ 2 := by ring
        _ ≤ 3 * M ^ 2 * (1 + b) ^ 2 * (Real.exp 3 * Real.exp ((1 + β) * b)) ^ 2 :=
            mul_le_mul_of_nonneg_left q6 (by positivity)
        _ = _ := by rw [hH]; ring
    · rw [Set.indicator_of_notMem hzS]
      refine le_of_eq ?_
      have h1 : 1 < |z.re - c| ∨ b < |z.im| := by
        by_contra h
        push Not at h
        have h2 := abs_le.1 h.1
        exact hzS ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, abs_le.1 h.2⟩
      rcases h1 with h | h
      · have h3 : deriv k (z.re - c) = 0 := by
          have : k =ᶠ[nhds (z.re - c)] fun _ => 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h] with x hx
              using hk0 x hx
          rw [this.deriv_eq, deriv_const]
        rw [hk0 _ h, h3]; ring
      · rw [profile_tent_zero h.le, profile_tent', ite_eq_right (not_lt.2 h.le)]; ring
  rw [integral_indicator hSm, setIntegral_const, Measure.real, hSv,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hN
  refine Real.sqrt_le_sqrt hN |>.trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  have h1 : 4 * b * (3 * (1 + b) ^ 2) ≤ 16 * (1 + b) ^ 4 := by
    have : b * (1 + b) ^ 2 ≤ (1 + b) ^ 2 * (1 + b) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith [pow_nonneg (show 0 ≤ 1 + b by linarith) 4]
  have h2 := mul_le_mul_of_nonneg_right h1
    (show 0 ≤ (Real.exp 3) ^ 2 * M ^ 2 * Real.exp ((1 + β) * b) ^ 2 by positivity)
  rw [hH]
  linarith

/-- The equation for the averages over horizontal lines: the value on the first axis gives the
sum of the values at `± b`. -/
private lemma profile_green {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hk0 : ∀ s, 1 < |s| → k s = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℂ → ℂ) (α D b c β : ℝ), profile_Tst F → 0 < α → 0 ≤ b → |c| ≤ 1 →
      0 ≤ β → α ≤ 1 + β → profile_DL (helmPair α F) D → profile_DL (derivPair 1 F) D →
      ‖2 * Real.cosh (α * b) * profile_line k F c 0 - profile_line k F c b -
        profile_line k F c (-b)‖ ≤ C * D * ((1 + b) ^ 2 * Real.exp ((1 + β) * b)) := by
  have hkc : HasCompactSupport k := HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1))
    fun s hs => hk0 s (by by_contra h; exact hs (abs_le.1 (not_lt.1 h)))
  have hk' : ContDiff ℝ ∞ (deriv k) := contDiff_infty_iff_deriv.1 hk |>.2
  have hk'' : ContDiff ℝ ∞ (deriv (deriv k)) := contDiff_infty_iff_deriv.1 hk' |>.2
  have hk0' : ∀ s, 1 < |s| → deriv k s = 0 := fun s hs => by
    have : k =ᶠ[nhds s] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with x hx
        using hk0 x hx
    rw [this.deriv_eq, deriv_const]
  obtain ⟨M₀, h₀⟩ := hkc.exists_bound_of_continuous hk.continuous
  obtain ⟨M₁, h₁⟩ := hkc.deriv.exists_bound_of_continuous hk'.continuous
  obtain ⟨M₂, h₂⟩ := hkc.deriv.deriv.exists_bound_of_continuous hk''.continuous
  set M := max (max M₀ M₁) (max M₂ 1) with hMd
  have m0 (s : ℝ) : |k s| ≤ M := (h₀ s).trans ((le_max_left _ _).trans (le_max_left _ _))
  have m1 (s : ℝ) : |deriv k s| ≤ M := (h₁ s).trans ((le_max_right _ _).trans (le_max_left _ _))
  have m2 (s : ℝ) : |deriv (deriv k) s| ≤ M :=
    (h₂ s).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hM : 0 < M := one_pos.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨8 * Real.exp 3 * M, by positivity,
    fun F α D b c β hF hα hb hc hβ0 hβ h1 h2 => ?_⟩
  obtain ⟨T1, d1, n1⟩ := profile_tent_test hk hk0 m0 m1 hα hb hc hβ0 hβ
  obtain ⟨T2, d2, n2⟩ := profile_tent_test hk' hk0' m1 m2 hα hb hc hβ0 hβ
  set v : ℂ → ℂ := fun z => ((k (z.re - c) * profile_tent α b z.im : ℝ) : ℂ) with hv
  set v' : ℂ → ℂ := fun z => ((deriv k (z.re - c) * profile_tent α b z.im : ℝ) : ℂ) with hv'
  obtain ⟨B, hB0, hB, hB', -⟩ := hF.grad
  obtain ⟨⟨K, hK⟩, -⟩ := id hF
  have i1 := T1.int_pair (a := fun z => fderiv ℝ F z 1)
    (b := fun z => fderiv ℝ F z Complex.I)
    (c := fun z => (α : ℂ) ^ 2 * F z) (B := max B (|α| ^ 2 * B))
    (profile_measurable_dir F 1) (profile_measurable_dir F _) (hF.cont.measurable.const_mul _)
    (fun z => (profile_norm_dir_le _ (hB' _) norm_one).trans (le_max_left _ _))
    (fun z => (profile_norm_dir_le _ (hB' _) Complex.norm_I).trans (le_max_left _ _)) (fun z => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hB _) (by positivity)).trans (le_max_right _ _))
  have i2 := T2.int_pair (a := fun _ => 0) (b := fun _ => 0) (c := fun z => fderiv ℝ F z 1)
    (B := B) measurable_const measurable_const (profile_measurable_dir F 1) (by simpa using hB0)
    (by simpa using hB0) (fun z => profile_norm_dir_le _ (hB' z) norm_one)
  simp only [zero_mul, zero_add] at i2
  let Ψ : ℂ → ℂ := fun z => (k (z.re - c) : ℂ) * (fderiv ℝ F z Complex.I *
    profile_tent' α b z.im + (α : ℂ) ^ 2 * F z * profile_tent α b z.im)
  have eΨ : (fun z => (fderiv ℝ F z 1 * fderiv ℝ v z 1 + fderiv ℝ F z Complex.I *
      fderiv ℝ v z Complex.I + (α : ℂ) ^ 2 * F z * v z) - fderiv ℝ F z 1 * v' z) =ᵐ[volume] Ψ := by
    filter_upwards [d1] with z hz
    rw [hz.fderiv]
    simp only [hv, hv', Ψ]
    simp
    ring
  have iΨ : Integrable Ψ := (i1.sub i2).congr eΨ
  have e1 : helmPair α F v - derivPair 1 F v' = ∫ z, Ψ z := by
    rw [helmPair, derivPair, ← integral_sub i1 i2]
    exact integral_congr_ae eΨ
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have iΨ' : Integrable (fun p : ℝ × ℝ => Ψ ⟨p.1, p.2⟩)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 iΨ
  have e2 : ∫ z, Ψ z = ∫ s : ℝ, ∫ r : ℝ, Ψ ⟨s, r⟩ := by
    rw [← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    exact integral_prod (fun p : ℝ × ℝ => Ψ ⟨p.1, p.2⟩) iΨ'
  have hdF : ∀ᵐ s : ℝ, ∀ᵐ r : ℝ, DifferentiableAt ℝ F ⟨s, r⟩ := by
    have := hmp.quasiMeasurePreserving.ae hF.ae_diff
    exact Measure.ae_ae_of_ae_prod this
  have hLs (s : ℝ) : LipschitzWith K fun r : ℝ => F ⟨s, r⟩ := LipschitzWith.of_dist_le_mul
    fun x y => by
      refine (hK.dist_le_mul _ _).trans (le_of_eq ?_)
      rw [Complex.dist_of_re_eq (by simp)]
  have e3 : ∫ s : ℝ, ∫ r : ℝ, Ψ ⟨s, r⟩ = ∫ s : ℝ, (k (s - c) : ℂ) *
      (2 * Real.cosh (α * b) * F ⟨s, 0⟩ - F ⟨s, b⟩ - F ⟨s, -b⟩) := by
    refine integral_congr_ae ?_
    filter_upwards [hdF] with s hs
    rw [← profile_ode (hLs s) hα hb, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hs] with r hr
    have h3 : HasDerivAt (fun r : ℝ => (⟨s, r⟩ : ℂ)) Complex.I r := by
      have h4 := ((hasDerivAt_id r).ofReal_comp.mul_const Complex.I).const_add (s : ℂ)
      simp only [id, Complex.ofReal_one, one_mul] at h4
      refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      apply Complex.ext <;> simp
    have h5 : deriv (fun r : ℝ => F ⟨s, r⟩) r = fderiv ℝ F ⟨s, r⟩ Complex.I :=
      (hr.hasFDerivAt.comp_hasDerivAt r h3).deriv
    rw [h5]
  have hint (r : ℝ) : Integrable fun s : ℝ => (k (s - c) : ℂ) * F ⟨s, r⟩ := by
    have hc1 : Continuous fun s : ℝ => (⟨s, r⟩ : ℂ) := by
      have : (fun s : ℝ => (⟨s, r⟩ : ℂ)) = fun s : ℝ => (s : ℂ) + r * Complex.I := by
        funext s; apply Complex.ext <;> simp
      rw [this]; fun_prop
    refine Continuous.integrable_of_hasCompactSupport ((Complex.continuous_ofReal.comp
      (hk.continuous.comp (continuous_sub_right c))).mul (hF.cont.comp hc1))
      (HasCompactSupport.intro (isCompact_Icc (a := c - 1) (b := c + 1)) fun s hs => ?_)
    have : 1 < |s - c| := by
      by_contra h
      have := abs_le.1 (not_lt.1 h)
      exact hs ⟨by linarith [this.1], by linarith [this.2]⟩
    simp [hk0 _ this]
  have e4 : ∫ s : ℝ, (k (s - c) : ℂ) *
      (2 * Real.cosh (α * b) * F ⟨s, 0⟩ - F ⟨s, b⟩ - F ⟨s, -b⟩) =
      2 * Real.cosh (α * b) * profile_line k F c 0 - profile_line k F c b -
        profile_line k F c (-b) := by
    have j0 := (hint 0).const_mul (2 * (Real.cosh (α * b) : ℂ))
    have j1 : Integrable fun s : ℝ => 2 * (Real.cosh (α * b) : ℂ) * ((k (s - c) : ℂ) * F ⟨s, 0⟩) -
      (k (s - c) : ℂ) * F ⟨s, b⟩ := j0.sub (hint b)
    rw [profile_line, profile_line, profile_line, ← integral_const_mul,
      ← integral_sub j0 (hint b), ← integral_sub j1 (hint (-b))]
    congr 1; funext s; ring
  rw [← e4, ← e3, ← e2, ← e1]
  refine (norm_sub_le _ _).trans ?_
  have g1 := (h1.2 v T1).trans (mul_le_mul_of_nonneg_left n1 h1.1)
  have g2 := (h2.2 v' T2).trans (mul_le_mul_of_nonneg_left n2 h1.1)
  linarith

/-! ### Averages with a probability density on the line -/

/-- A smooth even probability density on the line with support in `[-ρ, ρ]`. -/
def profile_Ker (ρ : ℝ) (k : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ k ∧ (∀ s, k (-s) = k s) ∧ (∀ s, 0 ≤ k s) ∧ (∀ s, ρ < |s| → k s = 0) ∧ ∫ s, k s = 1

private lemma profile_Ker.int_mul {ρ : ℝ} {k : ℝ → ℝ} (hk : profile_Ker ρ k) {g : ℝ → ℂ}
    (hg : Continuous g) : Integrable fun s => (k s : ℂ) * g s :=
  ((Complex.continuous_ofReal.comp hk.1.continuous).mul hg).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -ρ) (b := ρ)) fun s hs => by
      have : ρ < |s| := by by_contra h; exact hs (abs_le.1 (not_lt.1 h))
      simp [hk.2.2.2.1 s this])

private lemma profile_Ker.int {ρ : ℝ} {k : ℝ → ℝ} (hk : profile_Ker ρ k) : Integrable k := by
  by_contra h
  have := hk.2.2.2.2
  rw [integral_undef h] at this
  exact zero_ne_one this

/-- An average is bounded by the supremum on the support. -/
private lemma profile_Ker.norm_le {ρ : ℝ} {k : ℝ → ℝ} (hk : profile_Ker ρ k) {g : ℝ → ℂ}
    {B : ℝ} (hB : ∀ s, |s| ≤ ρ → ‖g s‖ ≤ B) : ‖∫ s, (k s : ℂ) * g s‖ ≤ B := by
  have h1 : ‖∫ s, (k s : ℂ) * g s‖ ≤ ∫ s, k s * B := by
    refine norm_integral_le_of_norm_le (hk.int.mul_const B) (Filter.Eventually.of_forall
      fun s => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk.2.2.1 s)]
    by_cases h : |s| ≤ ρ
    · exact mul_le_mul_of_nonneg_left (hB s h) (hk.2.2.1 s)
    · rw [hk.2.2.2.1 s (not_le.1 h), zero_mul, zero_mul]
  rwa [integral_mul_const, hk.2.2.2.2, one_mul] at h1

private lemma profile_Ker.int_const {ρ : ℝ} {k : ℝ → ℝ} (hk : profile_Ker ρ k) (c : ℂ) :
    ∫ s, (k s : ℂ) * c = c := by
  rw [integral_mul_const, integral_complex_ofReal, hk.2.2.2.2, Complex.ofReal_one, one_mul]

/-- The difference of a constant and an average. -/
private lemma profile_Ker.sub_const {ρ : ℝ} {k : ℝ → ℝ} (hk : profile_Ker ρ k) {g : ℝ → ℂ}
    (hg : Continuous g) (c : ℂ) :
    c - ∫ s, (k s : ℂ) * g s = ∫ s, (k s : ℂ) * (c - g s) := by
  simp only [mul_sub]
  rw [integral_sub (hk.int_mul continuous_const) (hk.int_mul hg), hk.int_const]

/-- The average of `F` along the first axis. -/
def profile_Z (k : ℝ → ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ := ∫ s : ℝ, (k s : ℂ) * F (z + (s : ℂ))

private lemma profile_Z_tst {k : ℝ → ℝ} (hk : profile_Ker 1 k) {F : ℂ → ℂ} (hF : profile_Tst F) :
    profile_Tst (profile_Z k F) := by
  have hc := hF.cont
  obtain ⟨⟨K, hK⟩, ρ, h0⟩ := hF
  have hcs (z : ℂ) : Continuous fun s : ℝ => F (z + (s : ℂ)) :=
    hc.comp (continuous_const.add Complex.continuous_ofReal)
  refine ⟨⟨K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, ρ + 1, fun z hz => ?_⟩
  · rw [dist_eq_norm, profile_Z, profile_Z,
      ← integral_sub (hk.int_mul (hcs x)) (hk.int_mul (hcs y))]
    simp only [← mul_sub]
    refine hk.norm_le fun s _ => ?_
    rw [← dist_eq_norm]
    refine (hK.dist_le_mul _ _).trans_eq ?_
    rw [dist_add_right]
  · rw [profile_Z]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_)
    by_cases h : |s| ≤ 1
    · have h1 := norm_sub_le (z + (s : ℂ)) (s : ℂ)
      rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at h1
      simp only [h0 (z + (s : ℂ)) (by linarith), mul_zero, Pi.zero_apply]
    · simp only [hk.2.2.2.1 s (not_le.1 h), Complex.ofReal_zero, zero_mul, Pi.zero_apply]

private lemma profile_Z_even {k : ℝ → ℝ} (hk : profile_Ker 1 k) {F : ℂ → ℂ}
    (he : ∀ z, F (-z) = F z) (z : ℂ) : profile_Z k F (-z) = profile_Z k F z := by
  rw [profile_Z, profile_Z, ← integral_neg_eq_self]
  congr 1; funext s
  rw [hk.2.1 s, ← he (z + (s : ℂ))]
  congr 2
  push_cast; ring

private lemma profile_line_eq (k : ℝ → ℝ) (F : ℂ → ℂ) (c r : ℝ) :
    profile_line k F c r = profile_Z k F ⟨c, r⟩ := by
  rw [profile_line, profile_Z, ← integral_add_right_eq_self _ c]
  congr 1; funext s
  rw [add_sub_cancel_right]
  congr 2
  apply Complex.ext <;> simp [add_comm]

private lemma profile_mk_cont : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous

/-- The average of `F` over a strip of width of order one, on the second axis. -/
def profile_Y (a k : ℝ → ℝ) (F : ℂ → ℂ) (η r : ℝ) : ℂ :=
  ∫ x : ℝ, (a x : ℂ) * profile_Z k F ⟨η * x, r⟩

private lemma profile_Y_cont' {k : ℝ → ℝ} (hk : profile_Ker 1 k) {F : ℂ → ℂ} (hF : profile_Tst F)
    (η r : ℝ) : Continuous fun x : ℝ => profile_Z k F ⟨η * x, r⟩ :=
  (profile_Z_tst hk hF).cont.comp
    (profile_mk_cont.comp ((continuous_const.mul continuous_id).prodMk continuous_const))

private lemma profile_Y_even {a k : ℝ → ℝ} (ha : profile_Ker (1 / 2) a) (hk : profile_Ker 1 k)
    {F : ℂ → ℂ} (he : ∀ z, F (-z) = F z) (η r : ℝ) :
    profile_Y a k F η (-r) = profile_Y a k F η r := by
  rw [profile_Y, profile_Y, ← integral_neg_eq_self]
  congr 1; funext x
  rw [ha.2.1 x, ← profile_Z_even hk he ⟨η * x, r⟩]
  congr 2
  apply Complex.ext <;> simp

/-- The average on the second axis is close to `cosh` times its value at zero. -/
private lemma profile_Y_cosh {k : ℝ → ℝ} (hk : profile_Ker 1 k) : ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℝ → ℝ) (F : ℂ → ℂ) (α D b η β : ℝ), profile_Ker (1 / 2) a → profile_Tst F →
      (∀ z, F (-z) = F z) → 0 < α → 0 ≤ b → 0 < η → η ≤ 1 → 0 ≤ β → α ≤ 1 + β →
      profile_DL (helmPair α F) D → profile_DL (derivPair 1 F) D →
      ‖Real.cosh (α * b) * profile_Y a k F η 0 - profile_Y a k F η b‖ ≤
        C * D * ((1 + b) ^ 2 * Real.exp ((1 + β) * b)) := by
  obtain ⟨C, hC, h⟩ := profile_green hk.1 hk.2.2.2.1
  refine ⟨C, hC, fun a F α D b η β ha hF he hα hb hη hη1 hβ0 hβ h1 h2 => ?_⟩
  have hi (r : ℝ) := ha.int_mul (profile_Y_cont' hk hF η r)
  have e : 2 * (Real.cosh (α * b) * profile_Y a k F η 0 - profile_Y a k F η b) =
      ∫ x : ℝ, (a x : ℂ) * (2 * Real.cosh (α * b) * profile_line k F (η * x) 0 -
        profile_line k F (η * x) b - profile_line k F (η * x) (-b)) := by
    have e1 : 2 * (Real.cosh (α * b) * profile_Y a k F η 0 - profile_Y a k F η b) =
        2 * Real.cosh (α * b) * profile_Y a k F η 0 - profile_Y a k F η b -
          profile_Y a k F η (-b) := by
      rw [profile_Y_even ha hk he]; ring
    have j0 := (hi 0).const_mul (2 * (Real.cosh (α * b) : ℂ))
    have j1 : Integrable fun x : ℝ => 2 * (Real.cosh (α * b) : ℂ) *
      ((a x : ℂ) * profile_Z k F ⟨η * x, 0⟩) - (a x : ℂ) * profile_Z k F ⟨η * x, b⟩ :=
      j0.sub (hi b)
    rw [e1, profile_Y, profile_Y, profile_Y, ← integral_const_mul, ← integral_sub j0 (hi b),
      ← integral_sub j1 (hi (-b))]
    congr 1; funext x
    simp only [profile_line_eq]
    ring
  have h3 : ‖2 * (Real.cosh (α * b) * profile_Y a k F η 0 - profile_Y a k F η b)‖ ≤
      C * D * ((1 + b) ^ 2 * Real.exp ((1 + β) * b)) := by
    rw [e]
    refine ha.norm_le fun x hx => h F α D b (η * x) β hF hα hb ?_ hβ0 hβ h1 h2
    rw [abs_mul, abs_of_pos hη]
    exact (mul_le_mul hη1 hx (abs_nonneg _) zero_le_one).trans (by norm_num)
  rw [norm_mul, Complex.norm_ofNat] at h3
  linarith [norm_nonneg (Real.cosh (α * b) * profile_Y a k F η 0 - profile_Y a k F η b)]

/-- The product density on the plane. -/
def profile_m (a : ℝ → ℝ) (z : ℂ) : ℝ := a z.re * a z.im

private lemma profile_m_zero {a : ℝ → ℝ} (ha : profile_Ker (1 / 2) a) {z : ℂ} (hz : 1 < ‖z‖) :
    profile_m a z = 0 := by
  have h1 := Complex.norm_le_abs_re_add_abs_im z
  rcases le_or_gt |z.re| (1 / 2) with h | h
  · have : 1 / 2 < |z.im| := by linarith
    rw [profile_m, ha.2.2.2.1 _ this, mul_zero]
  · rw [profile_m, ha.2.2.2.1 _ h, zero_mul]

private lemma profile_m_cont {a : ℝ → ℝ} (ha : profile_Ker (1 / 2) a) : Continuous (profile_m a) :=
  (ha.1.continuous.comp Complex.continuous_re).mul (ha.1.continuous.comp Complex.continuous_im)

private lemma profile_m_int {a : ℝ → ℝ} (ha : profile_Ker (1 / 2) a) {g : ℂ → ℂ}
    (hg : Continuous g) : Integrable fun z => (profile_m a z : ℂ) * g z :=
  ((Complex.continuous_ofReal.comp (profile_m_cont ha)).mul hg).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz => by
      simp [profile_m_zero ha (by simpa using hz : 1 < ‖z‖)])

private lemma profile_m_iter {a : ℝ → ℝ} (ha : profile_Ker (1 / 2) a) {g : ℂ → ℂ}
    (hg : Continuous g) : ∫ z, (profile_m a z : ℂ) * g z =
      ∫ t : ℝ, (a t : ℂ) * ∫ x : ℝ, (a x : ℂ) * g ⟨x, t⟩ := by
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hi : Integrable (fun p : ℝ × ℝ => (profile_m a ⟨p.1, p.2⟩ : ℂ) * g ⟨p.1, p.2⟩)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 (profile_m_int ha hg)
  rw [← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  refine (integral_prod_symm (fun p : ℝ × ℝ => (profile_m a ⟨p.1, p.2⟩ : ℂ) * g ⟨p.1, p.2⟩)
    hi).trans ?_
  congr 1; funext t
  rw [← integral_const_mul]
  congr 1; funext x
  simp only [profile_m]
  push_cast; ring

private lemma profile_m_norm {a : ℝ → ℝ} (ha : profile_Ker (1 / 2) a) {g : ℂ → ℂ}
    (hg : Continuous g) {B : ℝ} (hB : ∀ z, ‖z‖ ≤ 1 → ‖g z‖ ≤ B) :
    ‖∫ z, (profile_m a z : ℂ) * g z‖ ≤ B := by
  rw [profile_m_iter ha hg]
  refine ha.norm_le fun t ht => ha.norm_le fun x hx => hB _ ?_
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by simp only; linarith)

/-- The value at zero of the average on the second axis. -/
private lemma profile_Y_zero {a k : ℝ → ℝ} (ha : profile_Ker (1 / 2) a) (hk : profile_Ker 1 k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℂ → ℂ) (α D η m : ℝ) (w : ℂ), profile_Tst F →
      (∀ z, F (-z) = F z) → 0 < α → α ≤ 2 → 0 < η → η ≤ 1 / 4 →
      profile_DL (helmPair α F) D → profile_DL (derivPair 1 F) D → (∀ z, ‖z‖ ≤ η → ‖F z - w‖ ≤ m) →
      ‖profile_Y a k F η 0‖ ≤ C * (Real.sqrt (1 + Real.log (1 / η)) * D + ‖w‖ + m) := by
  obtain ⟨C₁, hC₁, h₁⟩ := profile_Y_cosh hk
  obtain ⟨C₂, hC₂, h₂⟩ := profile_avg
  obtain ⟨C₃, hC₃, h₃⟩ := profile_V_le
  obtain ⟨M₀, hM₀⟩ : ∃ M : ℝ, ∀ z, |profile_m a z| ≤ M := by
    have hs : HasCompactSupport (profile_m a) := HasCompactSupport.intro
      (isCompact_closedBall (0 : ℂ) 1) fun z hz => profile_m_zero ha (by simpa using hz)
    exact hs.exists_bound_of_continuous (profile_m_cont ha)
  have hM0 : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  refine ⟨2 * (1 + C₂ * M₀ * Real.sqrt C₃ + C₁ * (4 * Real.exp 1)), by positivity,
    fun F α D η m w hF he hα hα2 hη hη1 hA hB hm => ?_⟩
  have hD := hA.1
  have hη1' : η ≤ 1 := by linarith
  have hFc := hF.cont
  have hZ := profile_Z_tst hk hF
  have hLg : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  set Lg := Real.sqrt (1 + Real.log (1 / η)) with hLgd
  have hLg1 : 1 ≤ Lg := Real.one_le_sqrt.2 (by linarith)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 (by simpa using hη.le))
  set y0 := profile_Y a k F η 0 with hy0
  -- the average over the density at scale `η`
  have s1 : ‖∫ z, (profile_m a z : ℂ) * F (η • z)‖ ≤ ‖w‖ + m := by
    refine profile_m_norm ha (hFc.comp (continuous_const_smul η)) fun z hz => ?_
    have h4 : ‖η • z‖ ≤ η := by
      rw [norm_smul, Real.norm_of_nonneg hη.le]; exact mul_le_of_le_one_right hη.le hz
    have h5 := norm_add_le w (F (η • z) - w)
    rw [add_sub_cancel] at h5
    exact h5.trans (add_le_add le_rfl (hm _ h4))
  have s2 : ‖∫ z, (profile_m a z : ℂ) * (F (η • z) - profile_Z k F (η • z))‖ ≤
      C₂ * M₀ * Lg * (Real.sqrt C₃ * D) := by
    have e1 (z : ℂ) : F (η • z) - profile_Z k F (η • z) =
        ∫ s : ℝ, (k s : ℂ) * profile_V F (-s) (η • z) := by
      have hc1 : Continuous fun s : ℝ => F (η • z + (s : ℂ)) :=
        hFc.comp (continuous_const.add Complex.continuous_ofReal)
      rw [profile_Z, hk.sub_const hc1]
      congr 1; funext s
      rw [profile_V, neg_neg]
    have hcV : Continuous fun p : ℂ × ℝ => (profile_m a p.1 : ℂ) *
        ((k p.2 : ℂ) * profile_V F (-p.2) (η • p.1)) := by
      have c1 : Continuous fun p : ℂ × ℝ => (k p.2 : ℂ) :=
        Complex.continuous_ofReal.comp (hk.1.continuous.comp continuous_snd)
      have c2 : Continuous fun p : ℂ × ℝ => profile_V F (-p.2) (η • p.1) := by
        unfold profile_V
        refine (hFc.comp (continuous_fst.const_smul η)).sub (hFc.comp
          ((continuous_fst.const_smul η).add (Complex.continuous_ofReal.comp ?_)))
        exact continuous_snd.neg.neg
      exact (Complex.continuous_ofReal.comp ((profile_m_cont ha).comp continuous_fst)).mul
        (c1.mul c2)
    have e2 : ∫ z, (profile_m a z : ℂ) * (F (η • z) - profile_Z k F (η • z)) =
        ∫ s : ℝ, (k s : ℂ) * ∫ z, (profile_m a z : ℂ) * profile_V F (-s) (η • z) := by
      calc _ = ∫ z, ∫ s : ℝ, (profile_m a z : ℂ) * ((k s : ℂ) * profile_V F (-s) (η • z)) := by
            congr 1; funext z
            rw [e1, integral_const_mul]
        _ = ∫ s : ℝ, ∫ z, (profile_m a z : ℂ) * ((k s : ℂ) * profile_V F (-s) (η • z)) := by
            refine integral_integral_swap_of_hasCompactSupport hcV ?_
            refine HasCompactSupport.intro ((isCompact_closedBall (0 : ℂ) 1).prod
              (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) fun p hp => ?_
            simp only [Function.uncurry]
            by_cases h : ‖p.1‖ ≤ 1
            · have : 1 < |p.2| := by
                by_contra h'
                exact hp ⟨by simpa using h, abs_le.1 (not_lt.1 h')⟩
              rw [hk.2.2.2.1 _ this]; simp
            · rw [profile_m_zero ha (not_le.1 h)]; simp
        _ = _ := by
            congr 1; funext s
            rw [← integral_const_mul]
            congr 1; funext z
            ring
    rw [e2]
    refine hk.norm_le fun s hs => ?_
    refine (h₂ _ _ M₀ η (profile_V_tst hF (-s)) (profile_m_cont ha)
      (fun z hz => profile_m_zero ha hz) hM₀ hη hη1').trans ?_
    have h4 := Real.sqrt_le_sqrt (h₃ F α D (-s) hF hα.le hα2 (by rw [abs_neg]; linarith) hA hB)
    rw [Real.sqrt_mul hC₃.le, Real.sqrt_sq hD] at h4
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have e3 : ∫ z, (profile_m a z : ℂ) * profile_Z k F (η • z) =
      ∫ t : ℝ, (a t : ℂ) * profile_Y a k F η (η * t) := by
    have hc1 : Continuous fun z : ℂ => profile_Z k F (η • z) :=
      hZ.cont.comp (continuous_const_smul η)
    rw [profile_m_iter ha hc1]
    congr 1; funext t
    rw [profile_Y]
    congr 2; funext x
    congr 2
    apply Complex.ext <;> simp
  have hYb (t : ℝ) (ht : |t| ≤ 1 / 2) : ‖y0 - profile_Y a k F η (η * t)‖ ≤
      2⁻¹ * ‖y0‖ + C₁ * (4 * Real.exp 1) * D := by
    have hbt : profile_Y a k F η (η * t) = profile_Y a k F η (η * |t|) := by
      rcases abs_choice t with h | h
      · rw [h]
      · rw [h, mul_neg, profile_Y_even ha hk he]
    rw [hbt]
    set b := η * |t| with hb
    have hb0 : 0 ≤ b := mul_nonneg hη.le (abs_nonneg _)
    have hb1 : b ≤ 1 / 8 :=
      (mul_le_mul hη1 ht (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have h4 := h₁ a F α D b η 1 ha hF he hα hb0 hη hη1' zero_le_one (by linarith) hA hB
    have h5 : (1 + b) ^ 2 * Real.exp ((1 + 1) * b) ≤ 4 * Real.exp 1 :=
      mul_le_mul (by nlinarith) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by norm_num)
    have h6 : Real.cosh (α * b) ≤ 1 + 2⁻¹ := by
      refine (profile_cosh_le (mul_nonneg hα.le hb0)).trans ?_
      have h7 : α * b ≤ 1 / 4 := (mul_le_mul hα2 hb1 hb0 (by norm_num)).trans (by norm_num)
      refine (Real.exp_le_exp.2 h7).trans ?_
      have := Real.exp_bound_div_one_sub_of_interval (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        (by norm_num)
      refine this.trans (by norm_num)
    have h7 := Real.one_le_cosh (α * b)
    have e4 : y0 - profile_Y a k F η b = (Real.cosh (α * b) * y0 - profile_Y a k F η b) -
        ((Real.cosh (α * b) - 1 : ℝ) : ℂ) * y0 := by push_cast; ring
    rw [e4]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h8 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hC₁.le hD)
    have h9 := mul_le_mul_of_nonneg_right (show Real.cosh (α * b) - 1 ≤ 2⁻¹ by linarith)
      (norm_nonneg y0)
    linarith [h4]
  have s3 : ‖y0 - ∫ z, (profile_m a z : ℂ) * profile_Z k F (η • z)‖ ≤
      2⁻¹ * ‖y0‖ + C₁ * (4 * Real.exp 1) * D := by
    have hYc : Continuous fun t : ℝ => profile_Y a k F η (η * t) := by
      obtain ⟨⟨K, hK⟩, -⟩ := id hZ
      have hL : LipschitzWith K (profile_Y a k F η) := LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, profile_Y, profile_Y,
          ← integral_sub (ha.int_mul (profile_Y_cont' hk hF η x))
          (ha.int_mul (profile_Y_cont' hk hF η y))]
        simp only [← mul_sub]
        refine ha.norm_le fun s _ => ?_
        rw [← dist_eq_norm]
        refine (hK.dist_le_mul _ _).trans_eq ?_
        rw [Complex.dist_of_re_eq (by simp)]
      exact hL.continuous.comp (continuous_const.mul continuous_id)
    rw [e3, ha.sub_const hYc]
    exact ha.norm_le hYb
  have e5 : ∫ z, (profile_m a z : ℂ) * (F (η • z) - profile_Z k F (η • z)) =
      (∫ z, (profile_m a z : ℂ) * F (η • z)) -
        ∫ z, (profile_m a z : ℂ) * profile_Z k F (η • z) := by
    simp only [mul_sub]
    exact integral_sub (profile_m_int ha (hFc.comp (continuous_const_smul η)))
      (profile_m_int ha (hZ.cont.comp (continuous_const_smul η)))
  rw [e5] at s2
  set I₁ := ∫ z, (profile_m a z : ℂ) * F (η • z)
  set I₂ := ∫ z, (profile_m a z : ℂ) * profile_Z k F (η • z)
  have t1 : ‖y0‖ ≤ ‖y0 - I₂‖ + ‖I₁ - I₂‖ + ‖I₁‖ := by
    calc ‖y0‖ = ‖(y0 - I₂) - (I₁ - I₂) + I₁‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have t2 : C₁ * (4 * Real.exp 1) * D ≤ C₁ * (4 * Real.exp 1) * (Lg * D) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hD hLg1) (by positivity)
  have t3 : 0 ≤ ‖w‖ := norm_nonneg w
  have t4 : 0 ≤ Lg * D := by positivity
  have t5 : 0 ≤ C₂ * M₀ * Real.sqrt C₃ + C₁ * (4 * Real.exp 1) := by positivity
  have t6 := mul_nonneg t5 (add_nonneg t3 hm0)
  have t7 : ‖y0‖ ≤ 2 * ((C₂ * M₀ * Real.sqrt C₃ + C₁ * (4 * Real.exp 1)) * (Lg * D) + ‖w‖ + m) := by
    linarith
  refine t7.trans ?_
  linarith

/-! ### The middle range in the plane -/

private lemma profile_Ker.norm_sq_le {ρ : ℝ} {k : ℝ → ℝ} (hk : profile_Ker ρ k) {g : ℝ → ℂ}
    (hg : Continuous g) : Integrable (fun s => k s * ‖g s‖ ^ 2) ∧
      ‖∫ s, (k s : ℂ) * g s‖ ^ 2 ≤ ∫ s, k s * ‖g s‖ ^ 2 := by
  have i2 : Integrable fun s => k s * ‖g s‖ ^ 2 := by
    refine (hk.1.continuous.mul (hg.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := -ρ) (b := ρ)) fun s hs => ?_)
    have : ρ < |s| := by by_contra h; exact hs (abs_le.1 (not_lt.1 h))
    simp [hk.2.2.2.1 s this]
  have i1 : Integrable fun s => k s * ‖g s‖ := by
    refine (hk.1.continuous.mul hg.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := -ρ) (b := ρ)) fun s hs => ?_)
    have : ρ < |s| := by by_contra h; exact hs (abs_le.1 (not_lt.1 h))
    simp [hk.2.2.2.1 s this]
  refine ⟨i2, ?_⟩
  set c := ∫ s, k s * ‖g s‖ with hc
  have h1 : ‖∫ s, (k s : ℂ) * g s‖ ≤ c := by
    refine norm_integral_le_of_norm_le i1 (Filter.Eventually.of_forall fun s => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk.2.2.1 s)]
  have h2 : 0 ≤ ∫ s, k s * (‖g s‖ - c) ^ 2 :=
    integral_nonneg fun s => mul_nonneg (hk.2.2.1 s) (sq_nonneg _)
  have h3 : ∫ s, k s * (‖g s‖ - c) ^ 2 = (∫ s, k s * ‖g s‖ ^ 2) - c ^ 2 := by
    have j0 : Integrable fun s => k s * ‖g s‖ ^ 2 - 2 * c * (k s * ‖g s‖) := i2.sub (i1.const_mul _)
    calc _ = ∫ s, (k s * ‖g s‖ ^ 2 - 2 * c * (k s * ‖g s‖) + c ^ 2 * k s) := by
          congr 1; funext s; ring
      _ = _ := by
          rw [integral_add j0 (hk.int.const_mul _), integral_sub i2 (i1.const_mul _),
            integral_const_mul, integral_const_mul, hk.2.2.2.2, ← hc]
          ring
  rw [h3] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (by linarith)

private lemma profile_V_cont {F : ℂ → ℂ} (hF : Continuous F) :
    Continuous fun p : ℂ × ℝ => profile_V F p.2 p.1 := by
  unfold profile_V
  exact (hF.comp continuous_fst).sub (hF.comp (continuous_fst.add
    (Complex.continuous_ofReal.comp continuous_snd.neg)))

/-- On the strip of half width one, `F` is close to its average on the second axis. -/
private lemma profile_strip {k : ℝ → ℝ} (hk : profile_Ker 1 k) : ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℝ → ℝ) (F : ℂ → ℂ) (α D η : ℝ), profile_Ker (1 / 2) a → profile_Tst F → 0 ≤ α →
      α ≤ 2 → 0 < η → η ≤ 1 → profile_DL (helmPair α F) D → profile_DL (derivPair 1 F) D →
      ∃ G : ℂ → ℝ, Integrable G ∧ (∀ z, 0 ≤ G z) ∧
        (∀ z, |z.re| ≤ 1 → planeW z ^ 2 * ‖F z - profile_Y a k F η z.im‖ ^ 2 ≤ G z) ∧
        ∫ z, G z ≤ C * D ^ 2 := by
  obtain ⟨C₃, hC₃, h₃⟩ := profile_V_le
  obtain ⟨K₀, hK₀⟩ : ∃ M : ℝ, ∀ s, ‖k s‖ ≤ M := by
    have hs : HasCompactSupport k := HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1))
      fun s hs => hk.2.2.2.1 s (by by_contra h; exact hs (abs_le.1 (not_lt.1 h)))
    exact hs.exists_bound_of_continuous hk.1.continuous
  have hK0 : 0 ≤ K₀ := (norm_nonneg _).trans (hK₀ 0)
  refine ⟨(K₀ + 1) * (6 * C₃), by positivity, fun a F α D η ha hF hα hα2 hη hη1 hA hB => ?_⟩
  have hFc := hF.cont
  have hVc := profile_V_cont hFc
  have hZ := profile_Z_tst hk hF
  let I : Set ℝ := Set.Icc (-3) 3
  have hI : MeasurableSet I := measurableSet_Icc
  let H : ℂ × ℝ → ℝ := fun p => planeW p.1 ^ 2 * ‖profile_V F p.2 p.1‖ ^ 2
  have hH : Continuous H := (profile_w2_cont.comp continuous_fst).mul (hVc.norm.pow 2)
  have hH0 (p : ℂ × ℝ) : 0 ≤ H p := by positivity
  have iH : Integrable H ((volume : Measure ℂ).prod ((volume : Measure ℝ).restrict I)) := by
    obtain ⟨-, ρ, h0⟩ := id hF
    have e : (volume : Measure ℂ).prod ((volume : Measure ℝ).restrict I) =
        ((volume : Measure ℂ).prod (volume : Measure ℝ)).restrict (Set.univ ×ˢ I) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [e]
    have h1 : IntegrableOn H (Metric.closedBall (0 : ℂ) (ρ + 3) ×ˢ I)
        ((volume : Measure ℂ).prod (volume : Measure ℝ)) :=
      hH.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)
    refine h1.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod hI) fun p hp => ?_
    have h2 : ρ + 3 < ‖p.1‖ := by
      by_contra h
      exact hp.2 ⟨by simpa using h, hp.1.2⟩
    have h3 : |p.2| ≤ 3 := abs_le.2 hp.1.2
    have h4 : ‖p.1‖ - 3 ≤ ‖p.1 + ((-p.2 : ℝ) : ℂ)‖ := by
      have := norm_sub_le (p.1 + ((-p.2 : ℝ) : ℂ)) ((-p.2 : ℝ) : ℂ)
      rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs, abs_neg] at this
      linarith
    simp only [H, profile_V]
    rw [h0 p.1 (by linarith), h0 _ (by linarith : ρ < ‖p.1 + ((-p.2 : ℝ) : ℂ)‖)]
    simp
  refine ⟨fun z => K₀ * ∫ τ in I, H (z, τ), iH.integral_prod_left.const_mul _,
    fun z => mul_nonneg hK0 (integral_nonneg fun τ => hH0 _), fun z hz => ?_, ?_⟩
  · have hint : IntegrableOn (fun τ : ℝ => ‖profile_V F τ z‖ ^ 2) I :=
      ((hVc.comp (continuous_const.prodMk continuous_id)).norm.pow
        2).continuousOn.integrableOn_compact
        isCompact_Icc
    set g := ∫ τ in I, ‖profile_V F τ z‖ ^ 2 with hg
    have hg0 : 0 ≤ g := integral_nonneg fun _ => sq_nonneg _
    have e : ∫ τ in I, H (z, τ) = planeW z ^ 2 * g := by
      rw [hg, ← integral_const_mul]
    have key : ‖F z - profile_Y a k F η z.im‖ ≤ Real.sqrt (K₀ * g) := by
      rw [profile_Y, ha.sub_const (profile_Y_cont' hk hF η z.im)]
      refine ha.norm_le fun x hx => Real.le_sqrt_of_sq_le ?_
      set c := z.re - η * x with hc
      have hc1 : |c| ≤ 2 := by
        have h1 : |η * x| ≤ 1 := by
          rw [abs_mul, abs_of_pos hη]
          exact (mul_le_mul hη1 hx (abs_nonneg _) zero_le_one).trans (by norm_num)
        exact (abs_sub _ _).trans (by linarith)
      have hcs : Continuous fun s : ℝ => F ((⟨η * x, z.im⟩ : ℂ) + (s : ℂ)) :=
        hFc.comp (continuous_const.add Complex.continuous_ofReal)
      rw [profile_Z, hk.sub_const hcs]
      have e1 (s : ℝ) : F z - F ((⟨η * x, z.im⟩ : ℂ) + (s : ℂ)) = profile_V F (c - s) z := by
        rw [profile_V]
        congr 2
        apply Complex.ext <;> simp [hc]
        ring
      simp only [e1]
      have hVs : Continuous fun s : ℝ => profile_V F (c - s) z :=
        hVc.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
      obtain ⟨j1, j2⟩ := hk.norm_sq_le hVs
      refine j2.trans ?_
      rw [← integral_sub_left_eq_self _ volume c, ← integral_const_mul, ← integral_indicator hI]
      have j3 := j1.comp_sub_left c
      refine integral_mono j3 ((integrable_indicator_iff hI).2 (hint.const_mul _)) fun τ => ?_
      simp only [sub_sub_cancel]
      by_cases hτ : τ ∈ I
      · rw [Set.indicator_of_mem hτ]
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hK₀ _)) (sq_nonneg _)
      · rw [Set.indicator_of_notMem hτ]
        have : 1 < |c - τ| := by
          by_contra h
          have h1 := abs_le.1 (not_lt.1 h)
          have h2 := abs_le.1 hc1
          exact hτ ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
        rw [hk.2.2.2.1 _ this, zero_mul]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) key 2
    rw [Real.sq_sqrt (mul_nonneg hK0 hg0)] at h2
    simp only
    rw [e]
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (planeW z))
    linarith
  · rw [integral_const_mul, integral_integral_swap iH]
    have h1 : ∫ τ in I, ∫ z, H (z, τ) ≤ ∫ τ in I, C₃ * D ^ 2 := by
      refine setIntegral_mono_on iH.integral_prod_right
        (integrableOn_const (by simp [I])) hI fun τ hτ => ?_
      refine le_trans ?_ (h₃ F α D τ hF hα hα2 (abs_le.2 hτ) hA hB)
      rw [profile_Q_split (profile_V_tst hF τ)]
      exact le_add_of_nonneg_right (profile_G_nonneg _)
    have h2 : ∫ τ in I, C₃ * D ^ 2 = 6 * (C₃ * D ^ 2) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
        smul_eq_mul]
      norm_num
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hK0
    have h4 : 0 ≤ 6 * (C₃ * D ^ 2) := by positivity
    linarith

/-- The strips `j ≤ b₁ < j + 1`. -/
private lemma profile_tele {F : ℂ → ℂ} (hF : profile_Tst F) (j : ℕ) :
    ∫ z in {z : ℂ | (j : ℝ) ≤ z.re ∧ z.re < j + 1}, planeW z ^ 2 * ‖F z‖ ^ 2 ≤
      (j + 1) * ((∫ z in {z : ℂ | (0 : ℝ) ≤ z.re ∧ z.re < 0 + 1}, planeW z ^ 2 * ‖F z‖ ^ 2) +
        j * ∫ z, planeW z ^ 2 * ‖profile_V F 1 z‖ ^ 2) := by
  have hS (x y : ℝ) : MeasurableSet {z : ℂ | x ≤ z.re ∧ z.re < y} :=
    (measurableSet_le measurable_const Complex.measurable_re).inter
      (measurableSet_lt Complex.measurable_re measurable_const)
  have iF := hF.int_sq profile_w2_cont
  have iV := (profile_V_tst hF 1).int_sq profile_w2_cont
  set q := ∫ z, planeW z ^ 2 * ‖profile_V F 1 z‖ ^ 2 with hq
  have hq0 : 0 ≤ q := profile_L2_nonneg _
  induction j with
  | zero => simp
  | succ j ih =>
    set A : ℕ → ℝ := fun j => ∫ z in {z : ℂ | (j : ℝ) ≤ z.re ∧ z.re < j + 1},
      planeW z ^ 2 * ‖F z‖ ^ 2 with hA
    set a0 := ∫ z in {z : ℂ | (0 : ℝ) ≤ z.re ∧ z.re < 0 + 1}, planeW z ^ 2 * ‖F z‖ ^ 2
    have hj := j.cast_nonneg (α := ℝ)
    set c : ℝ := j + 1 with hc
    have hc0 : 0 < c := by positivity
    let f : ℂ → ℝ := {z : ℂ | (j : ℝ) ≤ z.re ∧ z.re < j + 1}.indicator
      fun z => planeW z ^ 2 * ‖F z‖ ^ 2
    have hf : Integrable f := iF.indicator (hS _ _)
    have step : A (j + 1) ≤ (1 + c⁻¹) * A j + (1 + c) * q := by
      have e1 : A j = ∫ z, f (z + ((-1 : ℝ) : ℂ)) := by
        rw [integral_add_right_eq_self f, integral_indicator (hS _ _)]
      rw [e1, hq, ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hf.comp_add_right _).const_mul _) (iV.const_mul _), hA]
      simp only
      rw [← integral_indicator (hS _ _)]
      refine integral_mono (iF.indicator (hS _ _))
        (((hf.comp_add_right _).const_mul _).add (iV.const_mul _)) fun z => ?_
      have hf0 (z : ℂ) : 0 ≤ f z := Set.indicator_nonneg (fun _ _ => by positivity) z
      have hV0 : 0 ≤ planeW z ^ 2 * ‖profile_V F 1 z‖ ^ 2 := by positivity
      by_cases hz : z ∈ {z : ℂ | ((j + 1 : ℕ) : ℝ) ≤ z.re ∧ z.re < ((j + 1 : ℕ) : ℝ) + 1}
      · rw [Set.indicator_of_mem hz]
        have hz1 := hz.1
        have hz2 := hz.2
        push_cast at hz1 hz2
        set w := z + ((-1 : ℝ) : ℂ) with hw
        have hre : w.re = z.re - 1 := by simp [hw]; ring
        have him : w.im = z.im := by simp [hw]
        have hwm : w ∈ {z : ℂ | (j : ℝ) ≤ z.re ∧ z.re < j + 1} :=
          ⟨by rw [hre]; linarith, by rw [hre]; linarith⟩
        have e2 : f w = planeW w ^ 2 * ‖F w‖ ^ 2 := Set.indicator_of_mem hwm _
        have hWle : planeW z ^ 2 ≤ planeW w ^ 2 := by
          refine pow_le_pow_left₀ (profile_pW_pos z).le (Real.exp_le_exp.2 ?_) 2
          refine neg_le_neg (Real.sqrt_le_sqrt ?_)
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
            hre, him]
          nlinarith
        have h2 : ‖F z‖ ≤ ‖F w‖ + ‖profile_V F 1 z‖ := by
          have : F z = F w + profile_V F 1 z := by rw [profile_V, hw]; ring
          rw [this]
          exact norm_add_le _ _
        have h3 : ‖F z‖ ^ 2 ≤ (1 + c⁻¹) * ‖F w‖ ^ 2 + (1 + c) * ‖profile_V F 1 z‖ ^ 2 := by
          refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
          have h4 : 0 ≤ c⁻¹ * (‖F w‖ - c * ‖profile_V F 1 z‖) ^ 2 := by positivity
          have h5 : c⁻¹ * (‖F w‖ - c * ‖profile_V F 1 z‖) ^ 2 = c⁻¹ * ‖F w‖ ^ 2 -
              2 * ‖F w‖ * ‖profile_V F 1 z‖ + c * ‖profile_V F 1 z‖ ^ 2 := by
            field_simp
            ring
          linarith
        simp only
        rw [e2]
        have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (planeW z))
        have h7 := mul_le_mul_of_nonneg_right hWle
          (show 0 ≤ (1 + c⁻¹) * ‖F w‖ ^ 2 by positivity)
        linarith
      · rw [Set.indicator_of_notMem hz]
        have := hf0 (z + ((-1 : ℝ) : ℂ))
        simp only
        positivity
    have h1 : (1 + c⁻¹) * A j ≤ (1 + c⁻¹) * (c * (a0 + j * q)) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have e3 : (1 + c⁻¹) * (c * (a0 + j * q)) = (c + 1) * (a0 + j * q) := by field_simp
    rw [e3] at h1
    have hgoal : A (j + 1) ≤ ((j + 1 : ℕ) + 1) * (a0 + (j + 1 : ℕ) * q) := by
      refine step.trans ?_
      push_cast
      rw [← hc]
      calc _ ≤ (c + 1) * (a0 + j * q) + (1 + c) * q := add_le_add h1 le_rfl
        _ = _ := by rw [hc]; ring
    exact hgoal

/-- The second norm of an even function by its part in the first strip. -/
private lemma profile_strips {F : ℂ → ℂ} (hF : profile_Tst F) (he : ∀ z, F (-z) = F z) {N : ℕ}
    (h0 : ∀ z : ℂ, (N : ℝ) ≤ ‖z‖ → F z = 0) :
    ∫ z, planeW z ^ 2 * ‖F z‖ ^ 2 ≤
      2 * N ^ 2 * ((∫ z in {z : ℂ | (0 : ℝ) ≤ z.re ∧ z.re < 0 + 1}, planeW z ^ 2 * ‖F z‖ ^ 2) +
        N * ∫ z, planeW z ^ 2 * ‖profile_V F 1 z‖ ^ 2) := by
  have hS (x y : ℝ) : MeasurableSet {z : ℂ | x ≤ z.re ∧ z.re < y} :=
    (measurableSet_le measurable_const Complex.measurable_re).inter
      (measurableSet_lt Complex.measurable_re measurable_const)
  have iF := hF.int_sq profile_w2_cont
  set q := ∫ z, planeW z ^ 2 * ‖profile_V F 1 z‖ ^ 2 with hq
  have hq0 : 0 ≤ q := profile_L2_nonneg _
  set a0 := ∫ z in {z : ℂ | (0 : ℝ) ≤ z.re ∧ z.re < 0 + 1}, planeW z ^ 2 * ‖F z‖ ^ 2 with ha0
  have ha : 0 ≤ a0 := integral_nonneg fun _ => by positivity
  let f : ℂ → ℝ := fun z => planeW z ^ 2 * ‖F z‖ ^ 2
  have hf0 (z : ℂ) : 0 ≤ f z := by positivity
  have hfe (z : ℂ) : f (-z) = f z := by
    simp only [f, he, planeW, norm_neg]
  let T : ℂ → ℝ := fun z => ∑ j ∈ Finset.range N,
    {z : ℂ | (j : ℝ) ≤ z.re ∧ z.re < j + 1}.indicator f z
  have hT0 (z : ℂ) : 0 ≤ T z :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => hf0 _) z
  have hTi : Integrable T := integrable_finsetSum _ fun j _ => iF.indicator (hS _ _)
  have hle (z : ℂ) (hz : 0 ≤ z.re) : f z ≤ T z := by
    by_cases h : (N : ℝ) ≤ ‖z‖
    · have : f z = 0 := by simp only [f, h0 z h, norm_zero]; ring
      rw [this]; exact hT0 z
    · have h1 : z.re < N := ((Complex.re_le_norm z).trans_lt (not_le.1 h))
      have h2 : ⌊z.re⌋₊ ∈ Finset.range N := Finset.mem_range.2 ((Nat.floor_lt hz).2 h1)
      have h3 : z ∈ {z : ℂ | ((⌊z.re⌋₊ : ℕ) : ℝ) ≤ z.re ∧ z.re < (⌊z.re⌋₊ : ℕ) + 1} :=
        ⟨Nat.floor_le hz, Nat.lt_floor_add_one _⟩
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j : ℕ =>
        {z : ℂ | (j : ℝ) ≤ z.re ∧ z.re < j + 1}.indicator f z)
        (fun j _ => Set.indicator_nonneg (fun _ _ => hf0 _) z) h2)
      exact (Set.indicator_of_mem (s := {w : ℂ | ((⌊z.re⌋₊ : ℕ) : ℝ) ≤ w.re ∧
        w.re < (⌊z.re⌋₊ : ℕ) + 1}) h3 f).symm
  have hTn : ∫ z, T (-z) = ∫ z, T z := integral_neg_eq_self T volume
  have h1 : ∫ z, f z ≤ 2 * ∫ z, T z := by
    rw [two_mul]
    nth_rw 1 [← hTn]
    rw [← integral_add hTi.comp_neg hTi]
    refine integral_mono iF (hTi.comp_neg.add hTi) fun z => ?_
    simp only
    rcases le_total 0 z.re with h | h
    · linarith [hle z h, hT0 (-z)]
    · have := hle (-z) (by simpa using h)
      rw [hfe] at this
      linarith [hT0 z]
  have h2 : ∫ z, T z ≤ N * (N * (a0 + N * q)) := by
    simp only [T]
    rw [integral_finsetSum _ fun j _ => iF.indicator (hS _ _)]
    refine (Finset.sum_le_card_nsmul _ _ (N * (a0 + N * q)) fun j hj => ?_).trans (le_of_eq ?_)
    · rw [integral_indicator (hS _ _)]
      refine (profile_tele hF j).trans ?_
      have h3 : (j : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hj
      have h4 := j.cast_nonneg (α := ℝ)
      exact mul_le_mul h3 (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) hq0))
        (add_nonneg ha (mul_nonneg h4 hq0)) (by linarith)
    · rw [Finset.card_range, nsmul_eq_mul]
  refine h1.trans ?_
  linarith

private lemma profile_Y_far {a k : ℝ → ℝ} {F : ℂ → ℂ} {R η r : ℝ}
    (h0 : ∀ z, R < ‖z‖ → F z = 0) (hr : R < |r|) : profile_Y a k F η r = 0 := by
  rw [profile_Y]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  have : profile_Z k F ⟨η * x, r⟩ = 0 := by
    rw [profile_Z]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_)
    have h1 := Complex.abs_im_le_norm ((⟨η * x, r⟩ : ℂ) + (s : ℂ))
    simp only [Complex.add_im, Complex.ofReal_im, add_zero] at h1
    simp only [h0 _ (hr.trans_le h1), mul_zero, Pi.zero_apply]
  simp only [this, mul_zero, Pi.zero_apply]

/-- The first norm of an even function by the dual norms of `(-Δ + α²) F` and `∂₁ F` and by its
values near zero, (27.4) [eq:P13] on the plane. -/
private lemma profile_core : ∃ C : ℝ, 0 < C ∧ ∀ (F : ℂ → ℂ) (α β D η m R : ℝ) (w : ℂ),
    profile_Tst F → (∀ z, F (-z) = F z) → (∀ z, R < ‖z‖ → F z = 0) → 1 ≤ R → 0 < α → α ≤ 2 →
    0 ≤ β → α ≤ 1 + β → 0 < η → η ≤ 1 / 4 → profile_DL (helmPair α F) D →
    profile_DL (derivPair 1 F) D → (∀ z, ‖z‖ ≤ η → ‖F z - w‖ ≤ m) →
    profile_Q F ≤ (C * R ^ 4 * Real.exp (β * R) *
      (Real.sqrt (1 + Real.log (1 / η)) * D + ‖w‖ + m)) ^ 2 := by
  obtain ⟨a, ha⟩ := profile_kernel (ρ := 1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := profile_kernel (ρ := 1) one_pos
  change profile_Ker (1 / 2) a at ha
  change profile_Ker 1 k at hk
  obtain ⟨C₁, hC₁, h₁⟩ := profile_Y_cosh hk
  obtain ⟨C₂, hC₂, h₂⟩ := profile_Y_zero ha hk
  obtain ⟨C₃, hC₃, h₃⟩ := profile_V_le
  obtain ⟨C₄, hC₄, h₄⟩ := profile_strip hk
  set c := C₂ + 4 * C₁ with hc
  set c' := 2 * C₄ + 8 * c ^ 2 + 3 * C₃ with hc'
  refine ⟨Real.sqrt (180 * c' + 36), by positivity,
    fun F α β D η m R w hF he h0 hR hα hα2 hβ0 hβ hη hη1 hA hB hm => ?_⟩
  have hD := hA.1
  have hη1' : η ≤ 1 := by linarith
  have hR0 : 0 < R := by linarith
  have hLg : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  set Lg := Real.sqrt (1 + Real.log (1 / η)) with hLgd
  have hLg1 : 1 ≤ Lg := Real.one_le_sqrt.2 (by linarith)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 (by simpa using hη.le))
  set X := Lg * D + ‖w‖ + m with hX
  have hDX : D ≤ X := by
    have h5 := le_mul_of_one_le_left hD hLg1
    have h6 := norm_nonneg w
    linarith
  have hX0 : 0 ≤ X := hD.trans hDX
  set E := Real.exp (β * R) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hy0 : ‖profile_Y a k F η 0‖ ≤ C₂ * X := h₂ F α D η m w hF he hα hα2 hη hη1 hA hB hm
  -- the function on the second axis
  have hY (r : ℝ) : ‖profile_Y a k F η r‖ ≤ Real.exp |r| * (c * R ^ 2 * E * X) := by
    rcases lt_or_ge R |r| with h | h
    · rw [profile_Y_far h0 h, norm_zero]; positivity
    have h5 : profile_Y a k F η r = profile_Y a k F η |r| := by
      rcases abs_choice r with h | h
      · rw [h]
      · rw [h, profile_Y_even ha hk he]
    rw [h5]
    set b := |r|
    have hb : 0 ≤ b := abs_nonneg r
    have h6 := h₁ a F α D b η β ha hF he hα hb hη hη1' hβ0 hβ hA hB
    have h7 : Real.cosh (α * b) ≤ Real.exp b * E := by
      refine (profile_cosh_le (by positivity)).trans ?_
      rw [hE, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_right hβ hb, mul_le_mul_of_nonneg_left h hβ0]
    have h8 : (1 + b) ^ 2 * Real.exp ((1 + β) * b) ≤ 4 * R ^ 2 * (Real.exp b * E) := by
      refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
      · calc (1 + b) ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ = _ := by ring
      · rw [hE, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_left h hβ0]
    have h9 : ‖profile_Y a k F η b‖ ≤ Real.cosh (α * b) * ‖profile_Y a k F η 0‖ +
        C₁ * D * ((1 + b) ^ 2 * Real.exp ((1 + β) * b)) := by
      have e : profile_Y a k F η b = Real.cosh (α * b) * profile_Y a k F η 0 -
          (Real.cosh (α * b) * profile_Y a k F η 0 - profile_Y a k F η b) := by ring
      calc _ ≤ ‖(Real.cosh (α * b) : ℂ) * profile_Y a k F η 0‖ + _ := by
            conv_lhs => rw [e]
            exact norm_sub_le _ _
        _ ≤ _ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
            exact add_le_add le_rfl h6
    refine h9.trans ?_
    have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
    have hEb := Real.exp_pos b
    calc _ ≤ Real.exp b * E * (C₂ * X) + C₁ * X * (4 * R ^ 2 * (Real.exp b * E)) :=
          add_le_add (mul_le_mul h7 hy0 (norm_nonneg _) (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left hDX hC₁.le) h8 (by positivity) (by positivity))
      _ ≤ R ^ 2 * (Real.exp b * E * (C₂ * X)) + C₁ * X * (4 * R ^ 2 * (Real.exp b * E)) :=
          add_le_add (le_mul_of_one_le_left (by positivity) hR2) le_rfl
      _ = _ := by rw [hc]; ring
  set P := c * R ^ 2 * E * X with hP
  have hP0 : 0 ≤ P := by positivity
  -- the first strip
  obtain ⟨G, iG, hG0, hG, hGi⟩ := h₄ a F α D η ha hF hα.le hα2 hη hη1' hA hB
  set S₀ : Set ℂ := {z : ℂ | (0 : ℝ) ≤ z.re ∧ z.re < 0 + 1} with hS₀
  have hS₀m : MeasurableSet S₀ := (measurableSet_le measurable_const Complex.measurable_re).inter
    (measurableSet_lt Complex.measurable_re measurable_const)
  set B₀ : Set ℂ := Complex.reProdIm (Set.Icc 0 1) (Set.Icc (-R) R) with hB₀
  have hB₀m : MeasurableSet B₀ := (Complex.measurable_re measurableSet_Icc).inter
    (Complex.measurable_im measurableSet_Icc)
  have hBv : volume B₀ = ENNReal.ofReal (2 * R) := by
    rw [hB₀, profile_vol, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have iB : Integrable (B₀.indicator fun _ => 2 * P ^ 2) := (integrable_indicator_iff hB₀m).2
    (integrableOn_const (by rw [hBv]; exact ENNReal.ofReal_ne_top))
  have hs1 : ∫ z in S₀, planeW z ^ 2 * ‖F z‖ ^ 2 ≤ 2 * (C₄ * D ^ 2) + 4 * R * P ^ 2 := by
    have h5 : ∫ z in S₀, planeW z ^ 2 * ‖F z‖ ^ 2 ≤
        ∫ z, (2 * G z + B₀.indicator (fun _ => 2 * P ^ 2) z) := by
      rw [← integral_indicator hS₀m]
      refine integral_mono ((hF.int_sq profile_w2_cont).indicator hS₀m)
        ((iG.const_mul 2).add iB) fun z => ?_
      have hB0 : 0 ≤ B₀.indicator (fun _ => 2 * P ^ 2) z :=
        Set.indicator_nonneg (fun _ _ => by positivity) z
      by_cases hz : z ∈ S₀
      · rw [Set.indicator_of_mem hz]
        have hz1 := hz.1
        have hz2 := hz.2
        rw [zero_add] at hz2
        rcases lt_or_ge R |z.im| with h | h
        · have : F z = 0 := h0 z (h.trans_le (Complex.abs_im_le_norm z))
          simp only [this, norm_zero]
          have := hG0 z
          linarith
        · have hzB : z ∈ B₀ := ⟨⟨hz1, hz2.le⟩, abs_le.1 h⟩
          rw [Set.indicator_of_mem hzB]
          have h6 := hG z (by rw [abs_of_nonneg hz1]; exact hz2.le)
          set y := profile_Y a k F η z.im with hy
          have h7 : ‖F z‖ ^ 2 ≤ 2 * ‖F z - y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
            have h8 := norm_add_le (F z - y) y
            rw [sub_add_cancel] at h8
            nlinarith [pow_le_pow_left₀ (norm_nonneg _) h8 2, sq_nonneg (‖F z - y‖ - ‖y‖)]
          have h9 : planeW z * ‖y‖ ≤ P := by
            have h10 : planeW z * Real.exp |z.im| ≤ 1 := by
              rw [profile_planeW_eq, ← Real.exp_add]
              refine Real.exp_le_one_iff.2 ?_
              have h11 : |z.im| ≤ dbar_jap z := by
                refine Real.le_sqrt_of_sq_le ?_
                have := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) 2
                linarith
              linarith
            calc _ ≤ planeW z * (Real.exp |z.im| * P) :=
                  mul_le_mul_of_nonneg_left (hY _) (profile_pW_pos z).le
              _ = planeW z * Real.exp |z.im| * P := by ring
              _ ≤ 1 * P := mul_le_mul_of_nonneg_right h10 hP0
              _ = P := one_mul P
          have h10 := pow_le_pow_left₀ (mul_nonneg (profile_pW_pos z).le (norm_nonneg _)) h9 2
          have h11 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (planeW z))
          rw [mul_pow] at h10
          linarith
      · rw [Set.indicator_of_notMem hz]
        have := hG0 z
        simp only
        positivity
    refine h5.trans ?_
    rw [integral_add (iG.const_mul 2) iB, integral_const_mul, integral_indicator hB₀m,
      setIntegral_const, Measure.real, hBv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    linarith
  -- all strips
  set N := ⌈R⌉₊ + 1 with hN
  have hNR : (N : ℝ) ≤ 3 * R := by
    have := Nat.ceil_lt_add_one hR0.le
    rw [hN]; push_cast; linarith
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hNz (z : ℂ) (hz : (N : ℝ) ≤ ‖z‖) : F z = 0 := h0 z (by
    have := Nat.le_ceil R
    rw [hN] at hz; push_cast at hz; linarith)
  have hs2 := profile_strips hF he hNz
  have hq : ∫ z, planeW z ^ 2 * ‖profile_V F 1 z‖ ^ 2 ≤ C₃ * D ^ 2 := by
    refine le_trans ?_ (h₃ F α D 1 hF hα.le hα2 (by norm_num) hA hB)
    rw [profile_Q_split (profile_V_tst hF 1)]
    exact le_add_of_nonneg_right (profile_G_nonneg _)
  have hq0 := profile_L2_nonneg (profile_V F 1)
  have hD2 : D ^ 2 ≤ R ^ 5 * E ^ 2 * X ^ 2 := by
    have h5 : 1 ≤ R ^ 5 * E ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) (one_le_pow₀ hE1)
    exact (pow_le_pow_left₀ hD hDX 2).trans (le_mul_of_one_le_left (sq_nonneg X) h5)
  set Y := R ^ 5 * E ^ 2 * X ^ 2 with hYd
  have hY0 : 0 ≤ Y := by positivity
  have hs3 : ∫ z, planeW z ^ 2 * ‖F z‖ ^ 2 ≤ 18 * R ^ 3 * (c' * Y) := by
    refine hs2.trans ?_
    have h5 : 2 * (N : ℝ) ^ 2 ≤ 18 * R ^ 2 := by
      nlinarith [pow_le_pow_left₀ hN0 hNR 2]
    have h6 : (∫ z in S₀, planeW z ^ 2 * ‖F z‖ ^ 2) +
        N * ∫ z, planeW z ^ 2 * ‖profile_V F 1 z‖ ^ 2 ≤ R * (c' * Y) := by
      have h7 : (N : ℝ) * ∫ z, planeW z ^ 2 * ‖profile_V F 1 z‖ ^ 2 ≤ 3 * R * (C₃ * Y) :=
        mul_le_mul hNR (hq.trans (mul_le_mul_of_nonneg_left hD2 hC₃.le)) hq0 (by positivity)
      have h8 : 4 * R * P ^ 2 = 4 * c ^ 2 * Y := by rw [hP, hYd]; ring
      have h9 := mul_le_mul_of_nonneg_left hD2 hC₄.le
      have h10 : 2 * (C₄ * Y) + 4 * c ^ 2 * Y ≤ R * (2 * (C₄ * Y) + 4 * c ^ 2 * Y) :=
        le_mul_of_one_le_left (by positivity) hR
      have h11 : 0 ≤ R * (4 * c ^ 2 * Y) := by positivity
      rw [h8] at hs1
      rw [hc']
      linarith
    calc _ ≤ 18 * R ^ 2 * (R * (c' * Y)) := mul_le_mul h5 h6
          (add_nonneg (integral_nonneg fun _ => by positivity) (mul_nonneg hN0 hq0)) (by positivity)
      _ = _ := by ring
  refine (profile_ell' hF hA).trans ?_
  have h5 : (Real.sqrt (180 * c' + 36) * R ^ 4 * E * X) ^ 2 =
      (180 * c' + 36) * (R ^ 3 * Y) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hYd]; ring
  have h6 : D ^ 2 ≤ R ^ 3 * Y := hD2.trans (le_mul_of_one_le_left hY0 (one_le_pow₀ hR))
  rw [h5]
  linarith

/-! ### Rotations -/

private lemma profile_rot_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : ℂ}
    (he : ‖e‖ = 1) (g : ℂ → E) : ∫ z, g (e * z) = ∫ z, g z := by
  have h := (rotation (⟨e, by simpa [Submonoid.unitSphere] using he⟩ : Circle)).measurePreserving
  exact h.integral_comp (rotation _).toHomeomorph.measurableEmbedding g

private lemma profile_rot_fderiv {e : ℂ} (he : ‖e‖ = 1) (F : ℂ → ℂ) (z h : ℂ) :
    fderiv ℝ (fun z => F (e * z)) z h = fderiv ℝ F (e * z) (e * h) := by
  have e0 : e ≠ 0 := by
    intro h; rw [h, norm_zero] at he; exact zero_ne_one he
  let L : ℂ ≃L[ℝ] ℂ := (rotation (⟨e, by simpa [Submonoid.unitSphere] using he⟩ :
    Circle)).toContinuousLinearEquiv
  have h1 := L.comp_right_fderiv (f := F) (x := z)
  have h2 : F ∘ L = fun z => F (e * z) := rfl
  rw [h2] at h1
  rw [h1]
  rfl

private lemma profile_rot_pair {e : ℂ} (he : ‖e‖ = 1) (L M : ℂ →L[ℝ] ℂ) :
    L (e * 1) * M (e * 1) + L (e * Complex.I) * M (e * Complex.I) =
      L 1 * M 1 + L Complex.I * M Complex.I := by
  have dec (L : ℂ →L[ℝ] ℂ) (x : ℂ) : L x = x.re * L 1 + x.im * L Complex.I := by
    conv_lhs => rw [show x = x.re • (1 : ℂ) + x.im • Complex.I by simp]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have h1 : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := Complex.sq_norm e
    rw [he, Complex.normSq_apply] at this
    linarith
  have h2 : (e.re : ℂ) ^ 2 + (e.im : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  rw [dec L (e * 1), dec M (e * 1), dec L (e * Complex.I), dec M (e * Complex.I)]
  simp
  linear_combination (L 1 * M 1 + L Complex.I * M Complex.I) * h2

private lemma profile_rot_gradSq {e : ℂ} (he : ‖e‖ = 1) (F : ℂ → ℂ) (z : ℂ) :
    gradSq (fun z => F (e * z)) z = gradSq F (e * z) := by
  have dec (L : ℂ →L[ℝ] ℂ) (x : ℂ) : L x = x.re * L 1 + x.im * L Complex.I := by
    conv_lhs => rw [show x = x.re • (1 : ℂ) + x.im • Complex.I by simp]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have h1 : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := Complex.sq_norm e
    rw [he, Complex.normSq_apply] at this
    linarith
  rw [gradSq, gradSq, profile_rot_fderiv he, profile_rot_fderiv he]
  generalize fderiv ℝ F (e * z) = L
  rw [dec L (e * 1), dec L (e * Complex.I)]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  linear_combination ((L 1).re ^ 2 + (L 1).im ^ 2 + (L Complex.I).re ^ 2 +
    (L Complex.I).im ^ 2) * h1

private lemma profile_rot_tst {e : ℂ} (he : ‖e‖ = 1) {F : ℂ → ℂ} (hF : profile_Tst F) :
    profile_Tst fun z => F (e * z) := by
  refine hF.comp (LipschitzWith.of_dist_le_mul fun x y => ?_) (c := 0) fun z => ?_
  · rw [dist_eq_norm, ← mul_sub, norm_mul, he, dist_eq_norm, NNReal.coe_one]
  · rw [norm_mul, he]; linarith

private lemma profile_rot_W {e : ℂ} (he : ‖e‖ = 1) (z : ℂ) : planeW (e * z) = planeW z := by
  rw [planeW, planeW, norm_mul, he, one_mul]

private lemma profile_rot_N2 {e : ℂ} (he : ‖e‖ = 1) (v : ℂ → ℂ) :
    profile_N2 (fun z => v (e * z)) = profile_N2 v := by
  rw [profile_N2, profile_N2]
  refine Eq.trans ?_ (profile_rot_int he fun z => (planeW z)⁻¹ ^ 2 * (‖v z‖ ^ 2 + gradSq v z))
  congr 1; funext z
  rw [profile_rot_gradSq he, profile_rot_W he]

private lemma profile_rot_Q {e : ℂ} (he : ‖e‖ = 1) (v : ℂ → ℂ) :
    profile_Q (fun z => v (e * z)) = profile_Q v := by
  rw [profile_Q, profile_Q]
  refine Eq.trans ?_ (profile_rot_int he fun z => planeW z ^ 2 * (‖v z‖ ^ 2 + gradSq v z))
  congr 1; funext z
  rw [profile_rot_gradSq he, profile_rot_W he]

/-- The core bound in an arbitrary direction. -/
private lemma profile_core_dir : ∃ C : ℝ, 0 < C ∧
    ∀ (F : ℂ → ℂ) (α β D η m R : ℝ) (e w : ℂ), ‖e‖ = 1 →
    profile_Tst F → (∀ z, F (-z) = F z) → (∀ z, R < ‖z‖ → F z = 0) → 1 ≤ R → 0 < α → α ≤ 2 →
    0 ≤ β → α ≤ 1 + β → 0 < η → η ≤ 1 / 4 → profile_DL (helmPair α F) D →
    profile_DL (derivPair e F) D → (∀ z, ‖z‖ ≤ η → ‖F z - w‖ ≤ m) →
    profile_Q F ≤ (C * R ^ 4 * Real.exp (β * R) *
      (Real.sqrt (1 + Real.log (1 / η)) * D + ‖w‖ + m)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := profile_core
  refine ⟨C, hC, fun F α β D η m R e w he hF hev h0 hR hα hα2 hβ0 hβ hη hη1 hA hB hm => ?_⟩
  have hee : e * star e = 1 := by
    have := Complex.mul_conj' e
    rw [he] at this
    simpa using this
  have hes : ‖star e‖ = 1 := by rw [norm_star, he]
  -- a test is the rotation of a test
  have hback (v : ℂ → ℂ) : (fun z => (fun z => v (star e * z)) (e * z)) = v := by
    funext z
    simp only
    rw [← mul_assoc, mul_comm (star e), hee, one_mul]
  have hN (v : ℂ → ℂ) : profile_N2 (fun z => v (star e * z)) = profile_N2 v := profile_rot_N2 hes v
  rw [← profile_rot_Q he]
  refine h (fun z => F (e * z)) α β D η m R w (profile_rot_tst he hF) (fun z => ?_) (fun z hz => ?_)
    hR hα hα2 hβ0 hβ hη hη1 ⟨hA.1, fun v hv => ?_⟩ ⟨hA.1, fun v hv => ?_⟩ fun z hz => ?_
  · rw [mul_neg, hev]
  · exact h0 _ (by rwa [norm_mul, he, one_mul])
  · have h1 := hA.2 _ (profile_rot_tst hes hv)
    rw [hN] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    conv_lhs => rw [← hback v]
    rw [helmPair, helmPair]
    refine Eq.trans ?_ (profile_rot_int he _)
    congr 1; funext z
    rw [profile_rot_fderiv he, profile_rot_fderiv he,
      profile_rot_fderiv he (fun z => v (star e * z)),
      profile_rot_fderiv he (fun z => v (star e * z)), profile_rot_pair he]
  · have h1 := hB.2 _ (profile_rot_tst hes hv)
    rw [hN] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    conv_lhs => rw [← hback v]
    rw [derivPair, derivPair]
    refine Eq.trans ?_ (profile_rot_int he _)
    congr 1; funext z
    rw [profile_rot_fderiv he, mul_one]
  · exact hm _ (by rwa [norm_mul, he, one_mul])

private lemma profile_latPt_add (δ : ℝ) (n m : Plane) :
    latPt δ (n + m) = latPt δ n + latPt δ m := by
  apply Complex.ext <;> simp [latPt, mul_add]

private lemma profile_wgt_eq (δ : ℝ) (n : Plane) : wgt δ n = planeW (latPt δ n) := by
  have h : ‖latPt δ n‖ ^ 2 = (δ * lenZ n) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, lenZ, Real.sq_sqrt (by positivity)]
    simp only [latPt]
    ring
  simp only [wgt, planeW, h]

private lemma profile_wgt_pos (δ : ℝ) (n : Plane) : 0 < wgt δ n := Real.exp_pos _

private lemma profile_near {δ : ℝ} (hδ1 : δ ≤ 1) (n : Plane) {z : ℂ}
    (h1 : |z.re - δ * n.1| ≤ 3 * δ) (h2 : |z.im - δ * n.2| ≤ 3 * δ) :
    planeW z ≤ Real.exp 6 * wgt δ n ∧ wgt δ n ≤ Real.exp 6 * planeW z := by
  have hd : ‖z - latPt δ n‖ ≤ 6 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (z - latPt δ n).re = z.re - δ * n.1 := by simp [latPt]
    have e2 : (z - latPt δ n).im = z.im - δ * n.2 := by simp [latPt]
    rw [e1, e2]
    linarith
  have hd' : ‖latPt δ n - z‖ ≤ 6 := by rwa [norm_sub_rev]
  have a := profile_sqrt_lip z (latPt δ n)
  have b := profile_sqrt_lip (latPt δ n) z
  rw [profile_wgt_eq]
  unfold planeW
  rw [← Real.exp_add, ← Real.exp_add]
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

private lemma profile_shift {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n m : Plane) (h1 : |m.1| ≤ 3)
    (h2 : |m.2| ≤ 3) :
    wgt δ n ≤ Real.exp 6 * wgt δ (n + m) ∧ wgt δ (n + m) ≤ Real.exp 6 * wgt δ n := by
  have key : ∀ (a b : ℤ), |b| ≤ 3 → |δ * ((a + b : ℤ) : ℝ) - δ * a| ≤ 3 * δ := by
    intro a b hb
    have e : δ * ((a + b : ℤ) : ℝ) - δ * a = δ * b := by push_cast; ring
    have hb' : |(b : ℝ)| ≤ 3 := by exact_mod_cast hb
    rw [e, abs_mul, abs_of_pos hδ, mul_comm 3]
    exact mul_le_mul_of_nonneg_left hb' hδ.le
  have h := profile_near hδ1 n (z := latPt δ (n + m)) (key n.1 m.1 h1) (key n.2 m.2 h2)
  rw [← profile_wgt_eq] at h
  exact ⟨h.2, h.1⟩

private lemma profile_norm_latPt_fwd {δ : ℝ} (hδ : 0 ≤ δ) (j : Fin 2) : ‖latPt δ (fwd j)‖ = δ := by
  have : ‖latPt δ (fwd j)‖ ^ 2 = δ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    fin_cases j <;> simp [latPt, fwd, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) hδ).1 this

private lemma profile_wdiff {δ : ℝ} (hδ1 : δ ≤ 1) (n a : Plane)
    (ha : ‖latPt δ a‖ = δ) : |wgt δ (n + a) - wgt δ n| ≤ 2 * δ * wgt δ n := by
  set D := Real.sqrt (1 + ‖latPt δ n + latPt δ a‖ ^ 2) - Real.sqrt (1 + ‖latPt δ n‖ ^ 2) with hD
  have hDle : |D| ≤ δ := by
    rw [abs_le]
    have u := profile_sqrt_lip (latPt δ n + latPt δ a) (latPt δ n)
    have v := profile_sqrt_lip (latPt δ n) (latPt δ n + latPt δ a)
    rw [add_sub_cancel_left, ha] at u
    rw [sub_add_cancel_left, norm_neg, ha] at v
    exact ⟨by linarith, by linarith⟩
  have e : wgt δ (n + a) = wgt δ n * Real.exp (-D) := by
    rw [profile_wgt_eq, profile_wgt_eq, profile_latPt_add]
    unfold planeW
    rw [← Real.exp_add, hD]
    ring_nf
  have h2 := Real.abs_exp_sub_one_le (x := -D) (by rw [abs_neg]; linarith)
  rw [abs_neg] at h2
  rw [e, show wgt δ n * Real.exp (-D) - wgt δ n = wgt δ n * (Real.exp (-D) - 1) by ring,
    abs_mul, abs_of_pos (profile_wgt_pos δ n), mul_comm (2 * δ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (profile_wgt_pos δ n).le

private lemma profile_fin {β : Type*} [Zero β] {f : Plane → ℂ} (hf : f.support.Finite)
    {g : Plane → β}
    (hg : ∀ n, (∀ s : Plane, |s.1| ≤ 3 → |s.2| ≤ 3 → f (n + s) = 0) → g n = 0) :
    g.support.Finite := by
  classical
  let S : Finset Plane := Finset.Icc (-3) 3 ×ˢ Finset.Icc (-3) 3
  refine (S.finite_toSet.biUnion fun s _ => hf.image fun n => n - s).subset fun n hn => ?_
  by_contra h
  refine hn (hg n fun s h1 h2 => ?_)
  by_contra h3
  refine h (Set.mem_biUnion (x := s) ?_ ⟨n + s, h3, by simp⟩)
  simp only [S, Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
  exact ⟨abs_le.1 h1, abs_le.1 h2⟩

private lemma profile_shift_fin {β : Type*} [Zero β] {g : Plane → β} (hg : g.support.Finite)
    (m : Plane) : (fun n => g (n + m)).support.Finite :=
  hg.preimage (add_left_injective m).injOn

private lemma profile_sqs (δ : ℝ) {X : Plane → ℂ} (hX : X.support.Finite) :
    Summable fun n => (wgt δ n * ‖X n‖) ^ 2 :=
  summable_of_hasFiniteSupport (hX.subset fun n hn h => hn (by simp [h]))

private lemma profile_h1_eq (δ : ℝ) (f : Plane → ℂ) :
    h1Sq δ 1 0 f = δ ^ 2 * (∑' n, (wgt δ n * ‖f n‖) ^ 2) +
      ∑' n, ∑ j, ‖(wgt δ (n + fwd j) : ℂ) * f (n + fwd j) - (wgt δ n : ℂ) * f n‖ ^ 2 := by
  simp [h1Sq, l2Sq]

private lemma profile_l2_le_h1 (δ : ℝ) (f : Plane → ℂ) :
    δ ^ 2 * ∑' n, (wgt δ n * ‖f n‖) ^ 2 ≤ h1Sq δ 1 0 f := by
  rw [profile_h1_eq]
  exact le_add_of_nonneg_right (tsum_nonneg fun n => Finset.sum_nonneg fun j _ => sq_nonneg _)

private lemma profile_h1_nonneg (δ : ℝ) (f : Plane → ℂ) : 0 ≤ h1Sq δ 1 0 f :=
  le_trans (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)) (profile_l2_le_h1 δ f)

private lemma profile_sq_add {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma profile_sq_sub {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := profile_sq_add a (-b)
  rwa [norm_neg, ← sub_eq_add_neg] at h

/-- The weighted differences are bounded by the first norm. -/
private lemma profile_diff_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {f : Plane → ℂ}
    (hf : f.support.Finite) (j : Fin 2) :
    ∑' n, (wgt δ n * ‖f (n + fwd j) - f n‖) ^ 2 ≤
      (2 + 8 * Real.exp 6 ^ 2) * h1Sq δ 1 0 f := by
  have hj : |(fwd j).1| ≤ 3 ∧ |(fwd j).2| ≤ 3 := by
    fin_cases j <;> simp [fwd]
  set F : Plane → ℂ := fun n => (wgt δ n : ℂ) * f n with hF
  have hFfin : F.support.Finite := hf.subset fun n hn h => hn (by simp [hF, h])
  have hD : Summable fun n => ‖F (n + fwd j) - F n‖ ^ 2 := by
    refine summable_of_hasFiniteSupport ((profile_fin hf
      (g := fun n => ‖F (n + fwd j) - F n‖ ^ 2) fun n h => ?_))
    have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
    have h1 : f (n + fwd j) = 0 := h _ hj.1 hj.2
    simp [hF, h0, h1]
  have hW : Summable fun n => (wgt δ (n + fwd j) * ‖f (n + fwd j)‖) ^ 2 :=
    (Equiv.addRight (fwd j)).summable_iff.2 (profile_sqs δ hf)
  have hWe : ∑' n, (wgt δ (n + fwd j) * ‖f (n + fwd j)‖) ^ 2 =
      ∑' n, (wgt δ n * ‖f n‖) ^ 2 :=
    (Equiv.addRight (fwd j)).tsum_eq (fun n => (wgt δ n * ‖f n‖) ^ 2)
  have hpt : ∀ n, (wgt δ n * ‖f (n + fwd j) - f n‖) ^ 2 ≤
      2 * ‖F (n + fwd j) - F n‖ ^ 2 +
        8 * Real.exp 6 ^ 2 * δ ^ 2 * (wgt δ (n + fwd j) * ‖f (n + fwd j)‖) ^ 2 := by
    intro n
    have e : (wgt δ n : ℂ) * (f (n + fwd j) - f n) = (F (n + fwd j) - F n) -
        ((wgt δ (n + fwd j) - wgt δ n : ℝ) : ℂ) * f (n + fwd j) := by
      simp only [hF]
      push_cast
      ring
    have h1 : wgt δ n * ‖f (n + fwd j) - f n‖ =
        ‖(wgt δ n : ℂ) * (f (n + fwd j) - f n)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (profile_wgt_pos _ _).le]
    have h2 : ‖((wgt δ (n + fwd j) - wgt δ n : ℝ) : ℂ) * f (n + fwd j)‖ ≤
        2 * δ * Real.exp 6 * (wgt δ (n + fwd j) * ‖f (n + fwd j)‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := (profile_wdiff hδ1 n (fwd j) (profile_norm_latPt_fwd hδ.le j)).trans
        (mul_le_mul_of_nonneg_left (profile_shift hδ hδ1 n (fwd j) hj.1 hj.2).1
          (by positivity : 0 ≤ 2 * δ))
      refine (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans (le_of_eq (by ring))
    rw [h1, e]
    refine (profile_sq_sub _ _).trans ?_
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith
  refine (Summable.tsum_le_tsum hpt ?_ ((hD.mul_left 2).add (hW.mul_left _))).trans ?_
  · exact profile_sqs δ (X := fun n => f (n + fwd j) - f n)
      (profile_fin hf fun n h => by
        have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
        have h1 : f (n + fwd j) = 0 := h _ hj.1 hj.2
        simp [h0, h1])
  rw [(hD.mul_left 2).tsum_add (hW.mul_left _), tsum_mul_left, tsum_mul_left, hWe]
  have hDle : ∑' n, ‖F (n + fwd j) - F n‖ ^ 2 ≤ h1Sq δ 1 0 f := by
    have hsum : Summable fun n => ∑ i, ‖F (n + fwd i) - F n‖ ^ 2 := by
      refine summable_of_hasFiniteSupport ((profile_fin hf
        (g := fun n => ∑ i, ‖F (n + fwd i) - F n‖ ^ 2) fun n h => ?_))
      have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : |(fwd i).1| ≤ 3 ∧ |(fwd i).2| ≤ 3 := by fin_cases i <;> simp [fwd]
      have h1 : f (n + fwd i) = 0 := h _ hi.1 hi.2
      simp [hF, h0, h1]
    refine (hD.tsum_le_tsum (fun n => Finset.single_le_sum
      (f := fun i => ‖F (n + fwd i) - F n‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)) hsum).trans ?_
    rw [profile_h1_eq]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _))
  have h4 := profile_l2_le_h1 δ f
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 8 * Real.exp 6 ^ 2)
  linear_combination 2 * hDle + h5

/-- Summation by parts on the plane lattice. -/
private lemma profile_sbp {u : Plane → ℂ} (hu : u.support.Finite) (w : Plane → ℂ) (e : Plane) :
    ∑' n, u n * (w (n + e) - w n) = -∑' n, (u n - u (n - e)) * w n := by
  have s1 : Summable fun n => u n * w (n + e) :=
    summable_of_hasFiniteSupport (hu.subset fun n hn h => hn (by simp [h]))
  have s2 : Summable fun n => u n * w n :=
    summable_of_hasFiniteSupport (hu.subset fun n hn h => hn (by simp [h]))
  have hu' : (fun n => u (n - e)).support.Finite := by
    simpa [sub_eq_add_neg] using profile_shift_fin hu (-e)
  have s3 : Summable fun n => u (n - e) * w n :=
    summable_of_hasFiniteSupport (hu'.subset fun n hn h => hn (by simp [h]))
  have e1 : ∑' n, u n * w (n + e) = ∑' n, u (n - e) * w n := by
    rw [← (Equiv.addRight e).tsum_eq (fun n => u (n - e) * w n)]
    simp
  simp_rw [mul_sub, sub_mul]
  rw [s1.tsum_sub s2, s2.tsum_sub s3, e1]
  ring

private lemma profile_formula {δ : ℝ} (f : Plane → ℂ) (n : Plane) {z : ℂ} (h1 : ⌊z.re / δ⌋ = n.1)
    (h2 : ⌊z.im / δ⌋ = n.2) :
    interp δ f z = if z.im / δ - n.2 ≤ z.re / δ - n.1 then
      f n + ((z.re / δ - n.1 : ℝ) : ℂ) * (f (n + fwd 0) - f n) +
        ((z.im / δ - n.2 : ℝ) : ℂ) * (f (n + fwd 0 + fwd 1) - f (n + fwd 0))
    else f n + ((z.im / δ - n.2 : ℝ) : ℂ) * (f (n + fwd 1) - f n) +
        ((z.re / δ - n.1 : ℝ) : ℂ) * (f (n + fwd 0 + fwd 1) - f (n + fwd 1)) := by
  have e0 : n + fwd 0 = (n.1 + 1, n.2) := by ext <;> simp [fwd]
  have e1 : n + fwd 1 = (n.1, n.2 + 1) := by ext <;> simp [fwd]
  have e01 : n + fwd 0 + fwd 1 = (n.1 + 1, n.2 + 1) := by ext <;> simp [fwd]
  rw [e01, e0, e1]
  simp only [interp, Int.fract, h1, h2, Prod.mk.eta]

/-- A value of the interpolant in a square lies in every disc which contains the corner values. -/
private lemma profile_convex {δ : ℝ} (f : Plane → ℂ) (n : Plane) {z : ℂ} (h1 : ⌊z.re / δ⌋ = n.1)
    (h2 : ⌊z.im / δ⌋ = n.2) (c : ℂ) (B : ℝ) (a0 : ‖f n - c‖ ≤ B) (a1 : ‖f (n + fwd 0) - c‖ ≤ B)
    (a2 : ‖f (n + fwd 1) - c‖ ≤ B) (a3 : ‖f (n + fwd 0 + fwd 1) - c‖ ≤ B) :
    ‖interp δ f z - c‖ ≤ B := by
  have hx0 : 0 ≤ z.re / δ - n.1 := by rw [← h1]; exact sub_nonneg.2 (Int.floor_le _)
  have hx1 : z.re / δ - n.1 ≤ 1 := by rw [← h1]; linarith [Int.lt_floor_add_one (z.re / δ)]
  have hy0 : 0 ≤ z.im / δ - n.2 := by rw [← h2]; exact sub_nonneg.2 (Int.floor_le _)
  have hy1 : z.im / δ - n.2 ≤ 1 := by rw [← h2]; linarith [Int.lt_floor_add_one (z.im / δ)]
  have comb : ∀ (l m k : ℝ), 0 ≤ l → 0 ≤ m → 0 ≤ k → l + m + k = 1 → ∀ a b d : ℂ,
      ‖a - c‖ ≤ B → ‖b - c‖ ≤ B → ‖d - c‖ ≤ B →
      ‖(l : ℂ) * a + (m : ℂ) * b + (k : ℂ) * d - c‖ ≤ B := by
    intro l m k hl hm hk hs a b d ha hb hd
    have e : (l : ℂ) * a + (m : ℂ) * b + (k : ℂ) * d - c =
        (l : ℂ) * (a - c) + (m : ℂ) * (b - c) + (k : ℂ) * (d - c) := by
      have : (l : ℂ) + m + k = 1 := by exact_mod_cast hs
      linear_combination c * this
    have hn : ∀ (r : ℝ), 0 ≤ r → ∀ w : ℂ, ‖w‖ ≤ B → ‖(r : ℂ) * w‖ ≤ r * B := by
      intro r hr w hw
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left hw hr
    rw [e]
    refine (norm_add₃_le).trans ((add_le_add (add_le_add (hn l hl _ ha) (hn m hm _ hb))
      (hn k hk _ hd)).trans (le_of_eq ?_))
    linear_combination B * hs
  rw [profile_formula f n h1 h2]
  split_ifs with h
  · have := comb (1 - (z.re / δ - n.1)) ((z.re / δ - n.1) - (z.im / δ - n.2)) (z.im / δ - n.2)
      (by linarith) (by linarith) hy0 (by ring) _ _ _ a0 a1 a3
    refine le_of_eq_of_le (congrArg (‖·‖) ?_) this
    push_cast
    ring
  · have := comb (1 - (z.im / δ - n.2)) ((z.im / δ - n.2) - (z.re / δ - n.1)) (z.re / δ - n.1)
      (by linarith) (by linarith [not_le.1 h]) hx0 (by ring) _ _ _ a0 a2 a3
    refine le_of_eq_of_le (congrArg (‖·‖) ?_) this
    push_cast
    ring

private lemma profile_fwd_small (j : Fin 2) : |(fwd j).1| ≤ 3 ∧ |(fwd j).2| ≤ 3 := by
  fin_cases j <;> simp [fwd]

/-- Cauchy-Schwarz on the lattice with the weight and its reciprocal. -/
private lemma profile_wcs {δ : ℝ} {X : Plane → ℂ} (hX : X.support.Finite) {m : Plane → ℝ}
    {B : ℝ} (hB : ∀ S : Finset Plane, ∑ n ∈ S, (m n / wgt δ n) ^ 2 ≤ B) :
    Summable (fun n => ‖X n‖ * m n) ∧
    ∑' n, ‖X n‖ * m n ≤ Real.sqrt (∑' n, (wgt δ n * ‖X n‖) ^ 2) * Real.sqrt B := by
  set S := hX.toFinset with hS
  have out : ∀ n ∉ S, X n = 0 := fun n hn => by simpa [hS] using hn
  have s : Summable (fun n => ‖X n‖ * m n) :=
    summable_of_ne_finset_zero (s := S) fun n hn => by simp [out n hn]
  refine ⟨s, ?_⟩
  rw [tsum_eq_sum (s := S) fun n hn => by simp [out n hn],
    tsum_eq_sum (s := S) fun n hn => by simp [out n hn]]
  have h := Real.sum_mul_le_sqrt_mul_sqrt S (fun n => wgt δ n * ‖X n‖) (fun n => m n / wgt δ n)
  refine (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)).trans
    (h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hB S)) (Real.sqrt_nonneg _)))
  have := (profile_wgt_pos δ n).ne'
  field_simp

/-- Cauchy-Schwarz for the pairing of two finitely supported lattice functions. -/
private lemma profile_wcs2 (δ : ℝ) {X Y : Plane → ℂ} (hX : X.support.Finite)
    (hY : Y.support.Finite) :
    ‖∑' n, star (X n) * Y n‖ ≤ Real.sqrt (∑' n, (wgt δ n * ‖X n‖) ^ 2) *
      Real.sqrt (∑' n, (‖Y n‖ / wgt δ n) ^ 2) := by
  have sY : Summable fun n => (‖Y n‖ / wgt δ n) ^ 2 :=
    summable_of_hasFiniteSupport (hY.subset fun n hn h => hn (by simp [h]))
  obtain ⟨s, h⟩ := profile_wcs (δ := δ) hX (m := fun n => ‖Y n‖)
    (B := ∑' n, (‖Y n‖ / wgt δ n) ^ 2) fun S => sY.sum_le_tsum S fun _ _ => sq_nonneg _
  have e : ∀ n, ‖star (X n) * Y n‖ = ‖X n‖ * ‖Y n‖ := fun n => by rw [norm_mul, norm_star]
  exact (norm_tsum_le_tsum_norm (s.congr fun n => (e n).symm)).trans
    ((tsum_congr e).trans_le h)

/-- A dual bound in the weight with squared mass `1 + α²`, `α ≤ 2`, gives one with mass `1`. -/
private lemma profile_dualLe_zero {δ α t : ℝ} {g : Plane → ℂ} (hα : 0 ≤ α) (hα2 : α ≤ 2)
    (h : DualLe δ 1 α g t) : DualLe δ 1 0 g (Real.sqrt 5 * t) := by
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) h.1, fun φ hφ => (h.2 φ hφ).trans ?_⟩
  have hh : h1Sq δ (-1) α φ ≤ 5 * h1Sq δ (-1) 0 φ := by
    have a : 0 ≤ l2Sq δ (-1) φ := mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
    have b : 0 ≤ ∑' n, ∑ j, ‖(wgt δ (n + fwd j) ^ (-1 : ℤ) : ℝ) * φ (n + fwd j) -
        (wgt δ n ^ (-1 : ℤ) : ℝ) * φ n‖ ^ 2 :=
      tsum_nonneg fun n => Finset.sum_nonneg fun j _ => sq_nonneg _
    have c : α ^ 2 ≤ 4 := by nlinarith
    have d := mul_le_mul_of_nonneg_right c a
    unfold h1Sq
    linear_combination d + 4 * b
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) h.1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
  ring

private lemma profile_dualLe_add {δ α t s : ℝ} {g R g' : Plane → ℂ} (h : DualLe δ 1 α g t)
    (hR : DualLe δ 1 α R s) (e : ∀ n, g' n = g n + R n) : DualLe δ 1 α g' (t + s) := by
  refine ⟨add_nonneg h.1 hR.1, fun φ hφ => ?_⟩
  have sm : ∀ w : Plane → ℂ, Summable fun n => star (w n) * φ n := fun w =>
    summable_of_hasFiniteSupport (hφ.subset fun n hn h => hn (by simp [h]))
  have es : ∑' n, star (g' n) * φ n =
      (∑' n, star (g n) * φ n) + ∑' n, star (R n) * φ n := by
    rw [← (sm g).tsum_add (sm R)]
    exact tsum_congr fun n => by rw [e, star_add, add_mul]
  rw [es, mul_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.2 φ hφ) (hR.2 φ hφ))

/-- The two lattice norms of a test function which bound its mass and its differences. -/
private lemma profile_test_lat {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {φ : Plane → ℂ}
    (hφ : φ.support.Finite) :
    δ ^ 2 * ∑' n, (‖φ n‖ / wgt δ n) ^ 2 ≤ h1Sq δ (-1) 0 φ ∧
    ∀ j : Fin 2, ∑' n, (‖φ (n + fwd j) - φ n‖ / wgt δ n) ^ 2 ≤ 8 * h1Sq δ (-1) 0 φ := by
  set D : Fin 2 → Plane → ℂ := fun j n =>
    (wgt δ (n + fwd j) ^ (-1 : ℤ) : ℝ) * φ (n + fwd j) - (wgt δ n ^ (-1 : ℤ) : ℝ) * φ n with hD
  have zp : ∀ n : Plane, wgt δ n ^ (-1 : ℤ) = (wgt δ n)⁻¹ := fun n => zpow_neg_one _
  have hfin : ∀ j : Fin 2, Summable fun n => ‖D j n‖ ^ 2 := by
    intro j
    refine summable_of_hasFiniteSupport ((hφ.union (profile_shift_fin hφ (fwd j))).subset
      fun n hn => ?_)
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hn (by simp [hD, h.1, h.2])
  have sq : Summable fun n => (‖φ n‖ / wgt δ n) ^ 2 :=
    summable_of_hasFiniteSupport (hφ.subset fun n hn h => hn (by simp [h]))
  have eq : h1Sq δ (-1) 0 φ = δ ^ 2 * (∑' n, (‖φ n‖ / wgt δ n) ^ 2) +
      ∑ j : Fin 2, ∑' n, ‖D j n‖ ^ 2 := by
    have e : l2Sq δ (-1) φ = δ ^ 2 * ∑' n, (‖φ n‖ / wgt δ n) ^ 2 := by
      unfold l2Sq
      congr 1
      exact tsum_congr fun n => by rw [zp, inv_mul_eq_div]
    unfold h1Sq
    rw [show (1 + (0 : ℝ) ^ 2) = 1 by norm_num, one_mul, e,
      Summable.tsum_finsetSum fun j _ => hfin j]
  have D0 : ∀ j : Fin 2, 0 ≤ ∑' n, ‖D j n‖ ^ 2 := fun j => tsum_nonneg fun _ => sq_nonneg _
  have q0 : 0 ≤ δ ^ 2 * ∑' n, (‖φ n‖ / wgt δ n) ^ 2 :=
    mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
  refine ⟨?_, fun j => ?_⟩
  · rw [eq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => D0 j)
  have sq' : Summable fun n => (‖φ (n + fwd j)‖ / wgt δ (n + fwd j)) ^ 2 :=
    (Equiv.addRight (fwd j)).summable_iff.2 sq
  have eq' : ∑' n, (‖φ (n + fwd j)‖ / wgt δ (n + fwd j)) ^ 2 = ∑' n, (‖φ n‖ / wgt δ n) ^ 2 :=
    (Equiv.addRight (fwd j)).tsum_eq (fun n => (‖φ n‖ / wgt δ n) ^ 2)
  have pt : ∀ n, (‖φ (n + fwd j) - φ n‖ / wgt δ n) ^ 2 ≤
      2 * ‖D j n‖ ^ 2 + 8 * δ ^ 2 * (‖φ (n + fwd j)‖ / wgt δ (n + fwd j)) ^ 2 := by
    intro n
    have w0 := profile_wgt_pos δ n
    have w1 := profile_wgt_pos δ (n + fwd j)
    have e : (((wgt δ n)⁻¹ : ℝ) : ℂ) * (φ (n + fwd j) - φ n) =
        D j n + (((wgt δ n)⁻¹ - (wgt δ (n + fwd j))⁻¹ : ℝ) : ℂ) * φ (n + fwd j) := by
      simp only [hD, zp]
      push_cast
      ring
    have e1 : ‖φ (n + fwd j) - φ n‖ / wgt δ n =
        ‖(((wgt δ n)⁻¹ : ℝ) : ℂ) * (φ (n + fwd j) - φ n)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 w0.le), inv_mul_eq_div]
    have b2 : ‖(((wgt δ n)⁻¹ - (wgt δ (n + fwd j))⁻¹ : ℝ) : ℂ) * φ (n + fwd j)‖ ≤
        2 * δ * (‖φ (n + fwd j)‖ / wgt δ (n + fwd j)) := by
      have hb : |(wgt δ n)⁻¹ - (wgt δ (n + fwd j))⁻¹| ≤ 2 * δ / wgt δ (n + fwd j) := by
        have h := profile_wdiff hδ1 n (fwd j) (profile_norm_latPt_fwd hδ.le j)
        rw [inv_sub_inv w0.ne' w1.ne', abs_div, abs_of_pos (mul_pos w0 w1),
          div_le_iff₀ (mul_pos w0 w1)]
        refine h.trans (le_of_eq ?_)
        field_simp
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans (le_of_eq (by ring))
    rw [e1, e]
    refine (profile_sq_add _ _).trans ?_
    have c2 := pow_le_pow_left₀ (norm_nonneg _) b2 2
    linear_combination 2 * c2
  have sl : Summable fun n => (‖φ (n + fwd j) - φ n‖ / wgt δ n) ^ 2 := by
    refine summable_of_hasFiniteSupport ((hφ.union (profile_shift_fin hφ (fwd j))).subset
      fun n hn => ?_)
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hn (by simp [h.1, h.2])
  refine (sl.tsum_le_tsum pt (((hfin j).mul_left 2).add (sq'.mul_left _))).trans ?_
  rw [((hfin j).mul_left 2).tsum_add (sq'.mul_left _), tsum_mul_left, tsum_mul_left, eq', eq]
  have h1 := Finset.single_le_sum (f := fun j => ∑' n, ‖D j n‖ ^ 2) (fun j _ => D0 j)
    (Finset.mem_univ j)
  have h2 : 0 ≤ ∑ j : Fin 2, ∑' n, ‖D j n‖ ^ 2 := Finset.sum_nonneg fun j _ => D0 j
  linear_combination 2 * h1 + 6 * h2

/-- The difference of the model operator and the block `B` has a small dual norm. -/
private lemma profile_rest_B {δ c1 c2 d : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h1 : |c1| ≤ 2)
    (h2 : |c2| ≤ 2) (hd : |d| ≤ 4 * δ ^ 2) {f : Plane → ℂ} (hf : f.support.Finite) :
    DualLe δ 1 0 (fun n => (c1 : ℂ) * (2 * f n - f (n + fwd 0) - f (n - fwd 0)) +
        (c2 : ℂ) * (2 * f n - f (n + fwd 1) - f (n - fwd 1)) + (d : ℂ) * f n)
      ((4 * Real.sqrt (2 + 8 * Real.exp 6 ^ 2) * Real.sqrt 8 + 4) *
        (δ * Real.sqrt (h1Sq δ 1 0 f))) := by
  set CD := 2 + 8 * Real.exp 6 ^ 2 with hCD
  have hCD0 : 0 < CD := by positivity
  set E2 := h1Sq δ 1 0 f with hE2
  have hE0 : 0 ≤ E2 := profile_h1_nonneg δ f
  set E := δ * Real.sqrt E2 with hE
  have hEn : 0 ≤ E := mul_nonneg hδ.le (Real.sqrt_nonneg _)
  refine ⟨mul_nonneg (by positivity) hEn, fun φ hφ => ?_⟩
  set H := h1Sq δ (-1) 0 φ with hH
  obtain ⟨hmass, hdiff⟩ := profile_test_lat hδ hδ1 hφ
  rw [← hH] at hmass hdiff
  have sm : ∀ w : Plane → ℂ, Summable fun n => star (w n) * φ n := fun w =>
    summable_of_hasFiniteSupport (hφ.subset fun n hn h => hn (by simp [h]))
  have dfin : ∀ j : Fin 2, (fun n => f (n + fwd j) - f n).support.Finite := fun j =>
    profile_fin hf fun n h => by
      have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
      simp [h0, h _ (profile_fwd_small j).1 (profile_fwd_small j).2]
  set Δ : Fin 2 → Plane → ℂ := fun j n => 2 * f n - f (n + fwd j) - f (n - fwd j) with hΔ
  have bΔ : ∀ j : Fin 2, δ ^ 2 * ‖∑' n, star (Δ j n) * φ n‖ ≤
      E * Real.sqrt CD * Real.sqrt 8 * Real.sqrt H := by
    intro j
    set u : Plane → ℂ := fun n => star (f (n + fwd j) - f n) with hu
    have ufin : u.support.Finite := (dfin j).subset fun n hn h => hn (by
      simp only [hu, h, star_zero])
    have sbp : ∑' n, star (Δ j n) * φ n =
        ∑' n, star (f (n + fwd j) - f n) * (φ (n + fwd j) - φ n) := by
      rw [profile_sbp ufin φ (fwd j), ← tsum_neg]
      refine tsum_congr fun n => ?_
      rw [← neg_mul]
      congr 1
      simp only [hu, hΔ, sub_add_cancel, ← star_sub, ← star_neg]
      congr 1
      ring
    have gfin : (fun n => φ (n + fwd j) - φ n).support.Finite := by
      refine ((profile_shift_fin hφ (fwd j)).union hφ).subset fun n hn => ?_
      by_contra h
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
      exact hn (by simp [h.1, h.2])
    rw [sbp]
    have cs := profile_wcs2 δ (dfin j) gfin
    have a1 : ∑' n, (wgt δ n * ‖f (n + fwd j) - f n‖) ^ 2 ≤ CD * E2 :=
      profile_diff_le hδ hδ1 hf j
    have a2 := hdiff j
    refine (mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul (Real.sqrt_le_sqrt a1)
      (Real.sqrt_le_sqrt a2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (sq_nonneg _)).trans ?_
    rw [Real.sqrt_mul hCD0.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    have q : 0 ≤ E * Real.sqrt CD * Real.sqrt 8 * Real.sqrt H :=
      mul_nonneg (mul_nonneg (mul_nonneg hEn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    have := mul_le_mul_of_nonneg_right hδ1 q
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (one_mul _)))
    simp only [hE]
    ring
  have bm : δ ^ 2 * ‖∑' n, star (f n) * φ n‖ ≤ Real.sqrt E2 * Real.sqrt H := by
    have cs := profile_wcs2 δ hf hφ
    have a1 : Real.sqrt (δ ^ 2 * ∑' n, (wgt δ n * ‖f n‖) ^ 2) ≤ Real.sqrt E2 :=
      Real.sqrt_le_sqrt (profile_l2_le_h1 δ f)
    have a2 : Real.sqrt (δ ^ 2 * ∑' n, (‖φ n‖ / wgt δ n) ^ 2) ≤ Real.sqrt H :=
      Real.sqrt_le_sqrt hmass
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ.le] at a1 a2
    refine (mul_le_mul_of_nonneg_left cs (sq_nonneg _)).trans (le_trans (le_of_eq ?_)
      (mul_le_mul a1 a2 (mul_nonneg hδ.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
    ring
  have es : ∑' n, star ((c1 : ℂ) * (2 * f n - f (n + fwd 0) - f (n - fwd 0)) +
        (c2 : ℂ) * (2 * f n - f (n + fwd 1) - f (n - fwd 1)) + (d : ℂ) * f n) * φ n =
      (c1 : ℂ) * (∑' n, star (Δ 0 n) * φ n) + (c2 : ℂ) * (∑' n, star (Δ 1 n) * φ n) +
        (d : ℂ) * ∑' n, star (f n) * φ n := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← ((sm (Δ 0)).mul_left _).tsum_add ((sm (Δ 1)).mul_left _),
      ← (((sm (Δ 0)).mul_left _).add ((sm (Δ 1)).mul_left _)).tsum_add ((sm f).mul_left _)]
    refine tsum_congr fun n => ?_
    have sr : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => Complex.conj_ofReal r
    simp only [hΔ, star_add, star_mul', sr]
    ring
  have nr : ∀ (r : ℝ) (w : ℂ), ‖(r : ℂ) * w‖ = |r| * ‖w‖ := fun r w => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [es, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  set x1 := ‖∑' n, star (Δ 0 n) * φ n‖ with hx1
  set x2 := ‖∑' n, star (Δ 1 n) * φ n‖ with hx2
  set x3 := ‖∑' n, star (f n) * φ n‖ with hx3
  have tri : ‖(c1 : ℂ) * (∑' n, star (Δ 0 n) * φ n) + (c2 : ℂ) * (∑' n, star (Δ 1 n) * φ n) +
      (d : ℂ) * ∑' n, star (f n) * φ n‖ ≤ 2 * x1 + 2 * x2 + 4 * δ ^ 2 * x3 := by
    refine norm_add₃_le.trans ?_
    rw [nr, nr, nr]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left tri (sq_nonneg _)).trans ?_
  have b0 := bΔ 0
  have b1 := bΔ 1
  have b3 : δ ^ 2 * (δ ^ 2 * x3) ≤ E * Real.sqrt H := by
    have a := mul_le_mul_of_nonneg_left bm (sq_nonneg δ)
    have q : 0 ≤ E * Real.sqrt H := mul_nonneg hEn (Real.sqrt_nonneg _)
    have := mul_le_mul_of_nonneg_right hδ1 q
    refine a.trans (le_trans (le_of_eq ?_) (this.trans (le_of_eq (one_mul _))))
    simp only [hE]
    ring
  linear_combination 2 * b0 + 2 * b1 + 4 * b3

/-- The model operator from the block `B`, end of §27.1 [sub:modes-1]. -/
private lemma profile_latHelm : ∃ C : ℝ, 0 < C ∧ ∀ (δ t : ℝ) (a : ℝ × ℝ), 0 < δ → δ ≤ 1 / 2 →
    lenR a ≤ 2 → ∀ f : Plane → ℂ, f.support.Finite → DualLe δ 1 (lenR a) (blkB δ a f) t →
    DualLe δ 1 0 (latHelm δ (lenR a) f) (C * (t + δ * Real.sqrt (h1Sq δ 1 0 f))) := by
  set KR := 4 * Real.sqrt (2 + 8 * Real.exp 6 ^ 2) * Real.sqrt 8 + 4 with hKR
  have hKR0 : 0 ≤ KR := by positivity
  refine ⟨3 + KR, by positivity, fun δ t a hδ hδ2 ha f hf hB => ?_⟩
  have hδ1 : δ ≤ 1 := by linarith
  set α := lenR a with hα
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  have hαsq : α ^ 2 = a.1 ^ 2 + a.2 ^ 2 := Real.sq_sqrt (by positivity)
  have ha1 : |a.1| ≤ 2 := by
    refine le_trans ?_ ha
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have ha2 : |a.2| ≤ 2 := by
    refine le_trans ?_ ha
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  set E := δ * Real.sqrt (h1Sq δ 1 0 f) with hE
  have hEn : 0 ≤ E := mul_nonneg hδ.le (Real.sqrt_nonneg _)
  set c : ℝ → ℝ := fun b => (1 - Real.cos (δ * b)) / δ ^ 2 with hc
  set d : ℝ → ℝ := fun b => b ^ 2 - 2 * c b with hd
  have cb : ∀ b : ℝ, |b| ≤ 2 → |c b| ≤ 2 ∧ |d b| ≤ 2 * δ ^ 2 := by
    intro b hb2
    have hx : |δ * b| ≤ 1 := by
      rw [abs_mul, abs_of_pos hδ]
      exact (mul_le_mul hδ2 hb2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hbs : b ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg b) hb2 2
      rw [sq_abs] at this
      linarith
    have c0 : 0 ≤ c b := div_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (sq_nonneg _)
    have c1 : c b ≤ 2 := by
      have h := Real.one_sub_sq_div_two_le_cos (x := δ * b)
      simp only [hc]
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hbs (sq_nonneg δ)
      nlinarith
    refine ⟨by rw [abs_of_nonneg c0]; exact c1, ?_⟩
    have h := Real.cos_bound hx
    have e : d b = 2 / δ ^ 2 * (Real.cos (δ * b) - (1 - (δ * b) ^ 2 / 2)) := by
      simp only [hd, hc]
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / δ ^ 2)]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    have h4 : |δ * b| ^ 4 ≤ 16 * δ ^ 4 := by
      rw [abs_mul, abs_of_pos hδ, mul_pow]
      have := pow_le_pow_left₀ (abs_nonneg b) hb2 4
      have := mul_le_mul_of_nonneg_left this (pow_nonneg hδ.le 4)
      linear_combination this
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4
      (by norm_num : (0 : ℝ) ≤ 5 / 96)) (by positivity : (0 : ℝ) ≤ 2 / δ ^ 2)
    refine this.trans ?_
    have e' : 2 / δ ^ 2 * (16 * δ ^ 4 * (5 / 96)) = 5 / 3 * δ ^ 2 := by
      field_simp
      ring
    rw [e']
    nlinarith [sq_nonneg δ]
  have B0 := profile_dualLe_zero hα0 ha hB
  have RB := profile_rest_B (c1 := c a.1) (c2 := c a.2) (d := d a.1 + d a.2) hδ hδ1
    (cb _ ha1).1 (cb _ ha2).1
    ((abs_add_le _ _).trans (by linarith [(cb _ ha1).2, (cb _ ha2).2])) hf
  rw [← hKR, ← hE] at RB
  have eB : ∀ n, latHelm δ α f n = blkB δ a f n +
      ((c a.1 : ℂ) * (2 * f n - f (n + fwd 0) - f (n - fwd 0)) +
        (c a.2 : ℂ) * (2 * f n - f (n + fwd 1) - f (n - fwd 1)) +
        ((d a.1 + d a.2 : ℝ) : ℂ) * f n) := by
    intro n
    have h1 : n + unitStep 0 = n + fwd 0 := by simp [unitStep, fwd]
    have h2 : n + unitStep 1 = n - fwd 0 := by
      ext <;> simp [unitStep, fwd, sub_eq_add_neg]
    have h3 : n + unitStep 2 = n + fwd 1 := by simp [unitStep, fwd]
    have h4 : n + unitStep 3 = n - fwd 1 := by
      ext <;> simp [unitStep, fwd, sub_eq_add_neg]
    have u0 : ((1, 0) : Plane) = fwd 0 := by simp [fwd]
    have u1 : ((0, 1) : Plane) = fwd 1 := by simp [fwd]
    have hα2 : (α : ℂ) ^ 2 = (a.1 : ℂ) ^ 2 + (a.2 : ℂ) ^ 2 := by exact_mod_cast hαsq
    have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    simp only [latHelm, blkB, Fin.sum_univ_four, h1, h2, h3, h4, u0, u1, hα2, hd, hc]
    push_cast
    field_simp
    ring
  have HB := profile_dualLe_add B0 RB eB
  have h5 : Real.sqrt 5 ≤ 3 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hs : Real.sqrt 5 * t + KR * E ≤ (3 + KR) * (t + E) := by
    have q1 := mul_le_mul_of_nonneg_right h5 hB.1
    have q2 : 0 ≤ KR * t := mul_nonneg hKR0 hB.1
    linarith
  exact ⟨HB.1.trans hs, fun φ hφ =>
    (HB.2 φ hφ).trans (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))⟩

/-- Near zero the interpolant of an even function is close to its value at zero. -/
private lemma profile_near_zero : ∃ C : ℝ, 0 < C ∧ ∀ (δ t : ℝ) (a : ℝ × ℝ), 0 < δ → δ ≤ 1 / 2 →
    lenR a ≤ 2 → ∀ f : Plane → ℂ, f.support.Finite → (∀ n, f (-n) = f n) →
    DualLe δ 1 (lenR a) (blkB δ a f) t →
    ∀ z, ‖z‖ ≤ δ / 2 → ‖interp δ f z - f 0‖ ≤ C * (t + δ * Real.sqrt (h1Sq δ 1 0 f)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := profile_latHelm
  obtain ⟨C₂, hC₂, h₂⟩ := second_diff_le
  refine ⟨3 * (Real.exp 2 * (C₂ * (C₁ + 1))), by positivity,
    fun δ t a hδ hδ2 ha f hf he hB z hz => ?_⟩
  have hδ1 : δ ≤ 1 := by linarith
  set E := δ * Real.sqrt (h1Sq δ 1 0 f) with hE
  have hEn : 0 ≤ E := mul_nonneg hδ.le (Real.sqrt_nonneg _)
  have hX : 0 ≤ t + E := add_nonneg hB.1 hEn
  set B := Real.exp 2 * (C₂ * (C₁ + 1)) * (t + E) with hBd
  have hB0 : 0 ≤ B := by positivity
  have key (i j : Fin 2) (n : Plane) (hn : lenZ n ≤ 1) :
      ‖f (n + fwd i + fwd j) - f (n + fwd i) - f (n + fwd j) + f n‖ ≤ B := by
    have h3 := h₂ δ (lenR a) _ hδ hδ1 (Real.sqrt_nonneg _) ha f hf (h₁ δ t a hδ hδ2 ha f hf hB) i j
    set g : Plane → ℂ := fun n => f (n + fwd i + fwd j) - f (n + fwd i) - f (n + fwd j) + f n
      with hg
    have gfin : g.support.Finite := profile_fin hf fun n h => by
      have e0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
      have e1 (i : Fin 2) : f (n + fwd i) = 0 :=
        h _ (profile_fwd_small i).1 (profile_fwd_small i).2
      have e2 : f (n + fwd i + fwd j) = 0 := by
        rw [add_assoc]
        refine h _ ?_ ?_ <;> fin_cases i <;> fin_cases j <;> simp [fwd]
      simp only [hg, e0, e1, e2, sub_self, add_zero]
    have gs : Summable fun n => (wgt δ n ^ (1 : ℤ) * ‖((1 / δ ^ 2 : ℝ) : ℂ) * g n‖) ^ 2 :=
      summable_of_hasFiniteSupport (gfin.subset fun n hn h => hn (by simp [h]))
    have h4 := gs.le_tsum n fun _ _ => sq_nonneg _
    have hw : Real.exp (-2) ≤ wgt δ n := by
      refine Real.exp_le_exp.2 (neg_le_neg (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩))
      have h5 : δ * lenZ n ≤ 1 :=
        (mul_le_mul hδ1 hn (Real.sqrt_nonneg _) zero_le_one).trans (by norm_num)
      have h6 : 0 ≤ δ * lenZ n := mul_nonneg hδ.le (Real.sqrt_nonneg _)
      nlinarith
    have h5 : Real.exp (-2) * ‖g n‖ ≤
        δ * Real.sqrt (l2Sq δ 1 fun n => ((1 / δ ^ 2 : ℝ) : ℂ) * g n) := by
      have h6 : (δ * (wgt δ n ^ (1 : ℤ) * ‖((1 / δ ^ 2 : ℝ) : ℂ) * g n‖)) ^ 2 ≤
          l2Sq δ 1 fun n => ((1 / δ ^ 2 : ℝ) : ℂ) * g n := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left h4 (sq_nonneg δ)
      have h7 := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h6) hδ.le
      refine le_trans ?_ h7
      rw [zpow_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have e : δ * (δ * (wgt δ n * (1 / δ ^ 2 * ‖g n‖))) = wgt δ n * ‖g n‖ := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    have h6 := h5.trans h3
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos 2)] at h6
    refine h6.trans ?_
    rw [hBd, ← hE, mul_assoc (Real.exp 2), mul_assoc C₂]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC₂.le) (Real.exp_pos 2).le
    linarith [hB.1]
  have l0 : lenZ 0 ≤ 1 := by simp [lenZ]
  have l1 : lenZ (-1, 0) ≤ 1 := by simp [lenZ]
  have l2 : lenZ (0, -1) ≤ 1 := by simp [lenZ]
  have p1 : ‖f (1, 0) - f 0‖ ≤ B := by
    have h := key 0 0 (-1, 0) l1
    have e1 : ((-1, 0) : Plane) + fwd 0 + fwd 0 = (1, 0) := by simp [fwd]
    have e2 : ((-1, 0) : Plane) + fwd 0 = 0 := by simp [fwd]
    have e3 : f (-1, 0) = f (1, 0) := by rw [← he (1, 0)]; simp
    rw [e1, e2, e3] at h
    have e : f (1, 0) - f 0 - f 0 + f (1, 0) = 2 * (f (1, 0) - f 0) := by ring
    rw [e, norm_mul, Complex.norm_ofNat] at h
    linarith [norm_nonneg (f (1, 0) - f 0)]
  have p2 : ‖f (0, 1) - f 0‖ ≤ B := by
    have h := key 1 1 (0, -1) l2
    have e1 : ((0, -1) : Plane) + fwd 1 + fwd 1 = (0, 1) := by simp [fwd]
    have e2 : ((0, -1) : Plane) + fwd 1 = 0 := by simp [fwd]
    have e3 : f (0, -1) = f (0, 1) := by rw [← he (0, 1)]; simp
    rw [e1, e2, e3] at h
    have e : f (0, 1) - f 0 - f 0 + f (0, 1) = 2 * (f (0, 1) - f 0) := by ring
    rw [e, norm_mul, Complex.norm_ofNat] at h
    linarith [norm_nonneg (f (0, 1) - f 0)]
  have p3 : ‖f (1, 1) - f 0‖ ≤ 3 * B := by
    have h := key 0 1 0 l0
    have e1 : (0 : Plane) + fwd 0 + fwd 1 = (1, 1) := by simp [fwd]
    have e2 : (0 : Plane) + fwd 0 = (1, 0) := by simp [fwd]
    have e3 : (0 : Plane) + fwd 1 = (0, 1) := by simp [fwd]
    rw [e1, e2, e3] at h
    have e : f (1, 1) - f 0 = (f (1, 1) - f (1, 0) - f (0, 1) + f 0) + (f (1, 0) - f 0) +
        (f (0, 1) - f 0) := by ring
    rw [e]
    exact norm_add₃_le.trans (by linarith)
  have p4 : ‖f (1, -1) - f 0‖ ≤ 3 * B := by
    have h := key 0 1 (0, -1) l2
    have e1 : ((0, -1) : Plane) + fwd 0 + fwd 1 = (1, 0) := by simp [fwd]
    have e2 : ((0, -1) : Plane) + fwd 0 = (1, -1) := by simp [fwd]
    have e3 : ((0, -1) : Plane) + fwd 1 = 0 := by simp [fwd]
    have e4 : f (0, -1) = f (0, 1) := by rw [← he (0, 1)]; simp
    rw [e1, e2, e3, e4] at h
    have e : f (1, -1) - f 0 = -(f (1, 0) - f (1, -1) - f 0 + f (0, 1)) + (f (1, 0) - f 0) +
        (f (0, 1) - f 0) := by ring
    rw [e]
    refine norm_add₃_le.trans ?_
    rw [norm_neg]
    linarith
  have hnode (m : Plane) (h1 : m.1 = -1 ∨ m.1 = 0 ∨ m.1 = 1) (h2 : m.2 = -1 ∨ m.2 = 0 ∨ m.2 = 1) :
      ‖f m - f 0‖ ≤ 3 * B := by
    obtain ⟨m1, m2⟩ := m
    have hs (m : Plane) (h : ‖f (-m) - f 0‖ ≤ 3 * B) : ‖f m - f 0‖ ≤ 3 * B := by rwa [he] at h
    simp only at h1 h2
    have h0 : ‖f (0, 0) - f 0‖ ≤ 3 * B := by
      rw [show ((0, 0) : Plane) = 0 from Prod.mk_zero_zero, sub_self, norm_zero]; positivity
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
    · exact hs _ (by simpa using p3)
    · exact hs _ (by simpa using p1.trans (by linarith))
    · exact hs _ (by simpa using p4)
    · exact hs _ (by simpa using p2.trans (by linarith))
    · exact h0
    · exact p2.trans (by linarith)
    · exact p4
    · exact p1.trans (by linarith)
    · exact p3
  have hfl (x : ℝ) (hx : |x| ≤ δ / 2) : ⌊x / δ⌋ = -1 ∨ ⌊x / δ⌋ = 0 := by
    have h1 := abs_le.1 hx
    have h2 : -1 ≤ x / δ := by rw [le_div_iff₀ hδ]; linarith
    have h3 : x / δ < 1 := by rw [div_lt_iff₀ hδ]; linarith
    have h4 : -1 ≤ ⌊x / δ⌋ := Int.le_floor.2 (by exact_mod_cast h2)
    have h5 : ⌊x / δ⌋ < 1 := Int.floor_lt.2 (by exact_mod_cast h3)
    omega
  have hi := hfl z.re ((Complex.abs_re_le_norm z).trans hz)
  have hj := hfl z.im ((Complex.abs_im_le_norm z).trans hz)
  have hfin : ‖interp δ f z - f 0‖ ≤ 3 * B := by
    refine profile_convex f (⌊z.re / δ⌋, ⌊z.im / δ⌋) rfl rfl (f 0) (3 * B) ?_ ?_ ?_ ?_ <;>
      refine hnode _ ?_ ?_ <;> rcases hi with hi | hi <;> rcases hj with hj | hj <;>
        simp [fwd, hi, hj]
  exact hfin.trans (le_of_eq (by rw [hBd]; ring))

/-! ### The two forms of the first norm -/

private lemma profile_w_grad (z : ℂ) :
    fderiv ℝ planeW z 1 ^ 2 + fderiv ℝ planeW z Complex.I ^ 2 ≤ planeW z ^ 2 := by
  rw [(profile_pW_hasFDerivAt z).fderiv]
  have h := mul_le_mul_of_nonneg_left (profile_jap_grad_le z) (sq_nonneg (planeW z))
  simp
  linarith

private lemma profile_planeH1_le {F : ℂ → ℂ} (hF : profile_Tst F) :
    planeH1 1 F ≤ ENNReal.ofReal (3 * profile_Q F) := by
  have i1 := hF.int_sq profile_w2_cont
  have i2 := hF.int_w profile_w2_cont
  have a1 : planeL2 1 F = ENNReal.ofReal (∫ z, planeW z ^ 2 * ‖F z‖ ^ 2) := by
    rw [planeL2, ofReal_integral_eq_lintegral_ofReal i1
      (Filter.Eventually.of_forall fun z => by positivity)]
    refine lintegral_congr fun z => ?_
    rw [zpow_one, mul_pow]
  have a2 : ∫⁻ z, ENNReal.ofReal (gradSq (fun z => (planeW z ^ (1 : ℤ) : ℝ) * F z) z) ≤
      ENNReal.ofReal (∫ z, 2 * (planeW z ^ 2 * (‖F z‖ ^ 2 + gradSq F z))) := by
    rw [ofReal_integral_eq_lintegral_ofReal (i2.const_mul 2)
      (Filter.Eventually.of_forall fun z => by have := profile_gradSq_nonneg F z; positivity)]
    refine lintegral_mono_ae ?_
    filter_upwards [hF.ae_diff] with z hz
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [zpow_one]
    refine (profile_gradSq_mul (profile_pW_hasFDerivAt z).differentiableAt hz).trans ?_
    have := mul_le_mul_of_nonneg_right (profile_w_grad z) (sq_nonneg ‖F z‖)
    linarith
  have a3 : ∫ z, planeW z ^ 2 * ‖F z‖ ^ 2 ≤ profile_Q F := by
    rw [profile_Q_split hF]
    exact le_add_of_nonneg_right (profile_G_nonneg _)
  rw [integral_const_mul] at a2
  change _ ≤ ENNReal.ofReal (2 * profile_Q F) at a2
  rw [planeH1, a1]
  refine (add_le_add (ENNReal.ofReal_le_ofReal a3) a2).trans ?_
  rw [← ENNReal.ofReal_add (profile_Q_nonneg F) (by linarith [profile_Q_nonneg F])]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- A function supported in a ball of the grid has finite support. -/
private lemma profile_supp_fin {δ R : ℝ} (hδ : 0 < δ) {f : Plane → ℂ}
    (h : ∀ n, R < δ * lenZ n → f n = 0) : f.support.Finite := by
  refine ((Finset.Icc (-⌈R / δ⌉) ⌈R / δ⌉ ×ˢ Finset.Icc (-⌈R / δ⌉) ⌈R / δ⌉).finite_toSet).subset
    fun n hn => ?_
  have h1 : δ * lenZ n ≤ R := by by_contra h'; exact hn (h n (not_le.1 h'))
  have h2 : lenZ n ≤ R / δ := by rw [le_div_iff₀ hδ]; linarith
  have h3 : |(n.1 : ℝ)| ≤ lenZ n := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h4 : |(n.2 : ℝ)| ≤ lenZ n := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have h5 (k : ℤ) (hk : |(k : ℝ)| ≤ lenZ n) : -⌈R / δ⌉ ≤ k ∧ k ≤ ⌈R / δ⌉ := by
    refine abs_le.1 ?_
    have := (hk.trans h2).trans (Int.le_ceil _)
    exact_mod_cast this
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
  exact ⟨h5 _ h3, h5 _ h4⟩

private lemma profile_h1_mass {δ α : ℝ} (hα : 0 ≤ α) (hα2 : α ≤ 2) (f : Plane → ℂ) :
    h1Sq δ 1 α f ≤ 5 * h1Sq δ 1 0 f ∧ h1Sq δ 1 0 f ≤ h1Sq δ 1 α f := by
  have a : 0 ≤ l2Sq δ 1 f := mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
  have b : 0 ≤ ∑' n, ∑ j, ‖(wgt δ (n + fwd j) ^ (1 : ℤ) : ℝ) * f (n + fwd j) -
      (wgt δ n ^ (1 : ℤ) : ℝ) * f n‖ ^ 2 :=
    tsum_nonneg fun n => Finset.sum_nonneg fun j _ => sq_nonneg _
  have c : α ^ 2 ≤ 4 := by nlinarith
  have d := mul_le_mul_of_nonneg_right c a
  have d' := mul_nonneg (sq_nonneg α) a
  unfold h1Sq
  exact ⟨by linear_combination d + 4 * b, by linear_combination d'⟩

/-- The interpolant of a function supported in a ball. -/
private lemma profile_interp_tst {δ U : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) {f : Plane → ℂ}
    (h0 : ∀ n, 2 * U < δ * lenZ n → f n = 0) : f.support.Finite ∧ profile_Tst (interp δ f) ∧
      ∀ z, 2 * U + 1 < ‖z‖ → interp δ f z = 0 := by
  have hf := profile_supp_fin hδ h0
  obtain ⟨-, -, h1, h2⟩ := interp_node hδ f
  have h3 : ∀ z, 2 * U + 1 < ‖z‖ → interp δ f z = 0 :=
    fun z hz => h1 (2 * U) h0 z (by linarith)
  exact ⟨hf, ⟨h2 hf, _, h3⟩, h3⟩

/-- Middle frequencies, (27.4) [eq:P13]: an even function is controlled by its two operators and its
value at zero. The growth `exp (4 U / u)` is in the constant. -/
theorem middle_le (c₀ : ℝ) : ∃ C ℓ : ℝ, 0 < C ∧ 0 ≤ ℓ ∧ ∀ (u U δ t t' : ℝ) (a : ℝ × ℝ),
    1 ≤ u → 1 ≤ U → U ≤ c₀ * u → 0 < δ → δ ≤ 1 / 2 → 0 < lenR a → lenR a ≤ 1 + 1 / u →
    ∀ f : Plane → ℂ, (∀ n, f (-n) = f n) → (∀ n, 2 * U < δ * lenZ n → f n = 0) →
    DualLe δ 1 (lenR a) (blkB δ a f) t → DualLe δ 1 (lenR a) (blkC δ a f) t' →
    Real.sqrt (h1Sq δ 1 (lenR a) f) ≤ C * U ^ ℓ * Real.sqrt (1 + Real.log (1 / δ)) *
      (t + t' / lenR a + δ * Real.sqrt (h1Sq δ 1 (lenR a) f) + ‖f 0‖) := by
  obtain ⟨C₀, hC₀, h₀⟩ := interp_block
  obtain ⟨C₁, hC₁, h₁⟩ := profile_core_dir
  obtain ⟨C₂, hC₂, h₂⟩ := profile_near_zero
  obtain ⟨c, C₃, hc, hC₃, h₃⟩ := interp_norms
  refine ⟨Real.sqrt (15 / c) * (C₁ * 81 * Real.exp (3 * c₀) * (4 * C₀ + 1 + C₂)), 4,
    by positivity, by norm_num,
    fun u U δ t t' a hu hU hUu hδ hδ2 ha0 ha f he h0 hB hC => ?_⟩
  rw [Real.rpow_ofNat]
  have hu0 : 0 < u := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have ha2 : lenR a ≤ 2 := by
    have : 1 / u ≤ 1 := by rw [div_le_one hu0]; exact hu
    linarith
  set α := lenR a with hα
  obtain ⟨hf, hF, hF0⟩ := profile_interp_tst hδ hδ2 h0
  set F := interp δ f with hFd
  have hFe : ∀ z, F (-z) = F z := (interp_node hδ f).2.1 he
  set Eα := Real.sqrt (h1Sq δ 1 α f) with hEα
  set E0 := Real.sqrt (h1Sq δ 1 0 f) with hE0
  obtain ⟨m1, m2⟩ := profile_h1_mass (δ := δ) ha0.le ha2 f
  have hE0α : E0 ≤ Eα := Real.sqrt_le_sqrt m2
  have hE00 : 0 ≤ E0 := Real.sqrt_nonneg _
  have ha00 : a ≠ 0 := by
    rintro rfl
    simp [hα, lenR] at ha0
  obtain ⟨b1, b2⟩ := h₀ δ t t' a hδ hδ2 ha2 f hf hB
  have b2 := b2 ha00 hC
  rw [← hα, ← hEα, ← hFd] at b1 b2
  have ht := hB.1
  have ht' : 0 ≤ t' / α := div_nonneg hC.1 ha0.le
  have hδE : 0 ≤ δ * Eα := mul_nonneg hδ.le (Real.sqrt_nonneg _)
  set D := C₀ * (t + t' / α + δ * Eα) with hD
  have hen : ‖(⟨a.1 / α, a.2 / α⟩ : ℂ)‖ = 1 := by
    have hαsq : α ^ 2 = a.1 ^ 2 + a.2 ^ 2 := Real.sq_sqrt (by positivity)
    have h : ‖(⟨a.1 / α, a.2 / α⟩ : ℂ)‖ ^ 2 = 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only
      field_simp
      linear_combination -hαsq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h
  have d2 := profile_deriv_ext hF hen b2
  have d1 : profile_DL (helmPair α F) (2 * D) := by
    have h := profile_helm_ext hF b1
    have hle : 2 * (C₀ * (t + δ * Eα)) ≤ 2 * D := by
      have := mul_nonneg hC₀.le ht'
      rw [hD]; linarith
    exact ⟨h.1.trans hle, fun v hv =>
      (h.2 v hv).trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))⟩
  have hnz := h₂ δ t a hδ hδ2 ha2 f hf he hB
  rw [← hE0] at hnz
  have hQ := h₁ F α (1 / u) (2 * D) (δ / 2) _ (3 * U) _ (f 0) hen hF hFe
    (fun z hz => hF0 z (by linarith)) (by linarith) ha0 ha2 (by positivity) ha (by positivity)
    (by linarith) d1 d2 hnz
  -- the logarithm
  have hLg : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  set L := Real.sqrt (1 + Real.log (1 / δ)) with hL
  have hL1 : 1 ≤ L := Real.one_le_sqrt.2 (by linarith)
  have hL2 : Real.sqrt (1 + Real.log (1 / (δ / 2))) ≤ 2 * L := by
    have e : 1 / (δ / 2) = 2 * (1 / δ) := by field_simp
    rw [e, Real.log_mul (by norm_num) (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, hL, Real.sq_sqrt (by linarith)]
    linarith [Real.log_two_lt_d9]
  set X := t + t' / α + δ * Eα + ‖f 0‖ with hX
  have hf0 := norm_nonneg (f 0)
  have hX0 : 0 ≤ X := by positivity
  have hXL : X ≤ L * X := le_mul_of_one_le_left hX0 hL1
  have hsum : Real.sqrt (1 + Real.log (1 / (δ / 2))) * (2 * D) + ‖f 0‖ + C₂ * (t + δ * E0) ≤
      (4 * C₀ + 1 + C₂) * (L * X) := by
    have hDX : D ≤ C₀ * X := mul_le_mul_of_nonneg_left (by linarith) hC₀.le
    have hD0 : 0 ≤ D := by positivity
    have q1 : Real.sqrt (1 + Real.log (1 / (δ / 2))) * (2 * D) ≤ 2 * L * (2 * (C₀ * X)) :=
      mul_le_mul hL2 (by linarith) (by positivity) (by positivity)
    have q2 : t + δ * E0 ≤ X := by
      have := mul_le_mul_of_nonneg_left hE0α hδ.le
      linarith
    have q3 := mul_le_mul_of_nonneg_left (q2.trans hXL) hC₂.le
    have q4 : ‖f 0‖ ≤ L * X := by linarith
    linarith
  have hexp : Real.exp (1 / u * (3 * U)) ≤ Real.exp (3 * c₀) := by
    refine Real.exp_le_exp.2 ?_
    have : U / u ≤ c₀ := by rwa [div_le_iff₀ hu0]
    calc 1 / u * (3 * U) = 3 * (U / u) := by ring
      _ ≤ _ := by linarith
  set P := C₁ * (3 * U) ^ 4 * Real.exp (1 / u * (3 * U)) *
    (Real.sqrt (1 + Real.log (1 / (δ / 2))) * (2 * D) + ‖f 0‖ + C₂ * (t + δ * E0)) with hP
  have hP1 : P ≤ C₁ * (3 * U) ^ 4 * Real.exp (3 * c₀) * ((4 * C₀ + 1 + C₂) * (L * X)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hsum (by positivity) (by positivity)
  have hP0 : 0 ≤ P := by positivity
  have hE : h1Sq δ 1 α f ≤ 15 / c * P ^ 2 := by
    have h4 := (h₃ δ hδ hδ1 f hf).2.2.1.trans (profile_planeH1_le hF)
    have h5 := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by norm_num) (profile_Q_nonneg F))).1 h4
    have h6 : h1Sq δ 1 0 f ≤ 3 / c * P ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    calc _ ≤ 5 * (3 / c * P ^ 2) := m1.trans (by linarith)
      _ = _ := by ring
  have hfin : Eα ≤ Real.sqrt (15 / c) * P := by
    refine (Real.sqrt_le_sqrt hE).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hP0]
  refine hfin.trans ((mul_le_mul_of_nonneg_left hP1 (Real.sqrt_nonneg _)).trans (le_of_eq ?_))
  ring

/-! ### Splitting the first norm -/

private lemma profile_gradSq_add {A B : ℂ → ℂ} {z : ℂ} (hA : DifferentiableAt ℝ A z)
    (hB : DifferentiableAt ℝ B z) :
    gradSq (fun w => A w + B w) z ≤ 2 * gradSq A z + 2 * gradSq B z := by
  have h : fderiv ℝ (fun w => A w + B w) z = fderiv ℝ A z + fderiv ℝ B z := fderiv_fun_add hA hB
  rw [gradSq, gradSq, gradSq, h, add_apply, add_apply]
  linarith [profile_sq_add (fderiv ℝ A z 1) (fderiv ℝ B z 1),
    profile_sq_add (fderiv ℝ A z Complex.I) (fderiv ℝ B z Complex.I)]

private lemma profile_gradSq_congr {A B : ℂ → ℂ} {z : ℂ} (h : A =ᶠ[nhds z] B) :
    gradSq A z = gradSq B z := by
  rw [gradSq, gradSq, h.fderiv_eq]

private lemma profile_two_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal (2 * x + 2 * y) = 2 * ENNReal.ofReal x + 2 * ENNReal.ofReal y := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- The squared first norm of a sum. -/
private lemma profile_planeH1_add' {A B u : ℂ → ℂ} (hA : Continuous A)
    (dA : ∀ᵐ z, DifferentiableAt ℝ A z) (dB : ∀ᵐ z, DifferentiableAt ℝ B z)
    (hu : ∀ z, u =ᶠ[nhds z] (fun z => A z + B z) ∨ u =ᶠ[nhds z] fun _ => 0) :
    planeH1 1 u ≤ 2 * planeH1 1 A + 2 * planeH1 1 B := by
  have a1 : planeL2 1 u ≤ 2 * planeL2 1 A + 2 * planeL2 1 B := by
    simp only [planeL2, zpow_one]
    have hm : Measurable fun z => 2 * ENNReal.ofReal ((planeW z * ‖A z‖) ^ 2) :=
      ((profile_pW_cont.mul hA.norm).pow 2).measurable.ennreal_ofReal.const_mul 2
    rw [← lintegral_const_mul' 2 _ (by norm_num), ← lintegral_const_mul' 2 _ (by norm_num),
      ← lintegral_add_left hm]
    refine lintegral_mono fun z => ?_
    rw [← profile_two_mul (sq_nonneg _) (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases hu z with h | h
    swap
    · rw [h.eq_of_nhds, norm_zero, mul_zero, zero_pow two_ne_zero]
      positivity
    rw [h.eq_of_nhds]
    have := mul_le_mul_of_nonneg_left (profile_sq_add (A z) (B z)) (sq_nonneg (planeW z))
    rw [mul_pow, mul_pow, mul_pow]
    linarith
  have a2 : ∫⁻ z, ENNReal.ofReal (gradSq (fun z => (planeW z ^ (1 : ℤ) : ℝ) * u z) z) ≤
      2 * (∫⁻ z, ENNReal.ofReal (gradSq (fun z => (planeW z ^ (1 : ℤ) : ℝ) * A z) z)) +
        2 * ∫⁻ z, ENNReal.ofReal (gradSq (fun z => (planeW z ^ (1 : ℤ) : ℝ) * B z) z) := by
    rw [← lintegral_const_mul' 2 _ (by norm_num), ← lintegral_const_mul' 2 _ (by norm_num),
      ← lintegral_add_left ((profile_measurable_gradSq _).ennreal_ofReal.const_mul 2)]
    refine lintegral_mono_ae ?_
    filter_upwards [dA, dB] with z h1 h2
    rw [← profile_two_mul (profile_gradSq_nonneg _ _) (profile_gradSq_nonneg _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hW : DifferentiableAt ℝ (fun z => ((planeW z ^ (1 : ℤ) : ℝ) : ℂ)) z := by
      simp only [zpow_one]
      exact Complex.ofRealCLM.differentiableAt.comp z (profile_pW_hasFDerivAt z).differentiableAt
    have a0 := profile_gradSq_nonneg (fun z => ((planeW z ^ (1 : ℤ) : ℝ) : ℂ) * A z) z
    have b0 := profile_gradSq_nonneg (fun z => ((planeW z ^ (1 : ℤ) : ℝ) : ℂ) * B z) z
    rcases hu z with h | h
    swap
    · have h3 : (fun z => ((planeW z ^ (1 : ℤ) : ℝ) : ℂ) * u z) =ᶠ[nhds z] fun _ => 0 := by
        filter_upwards [h] with w hw
        rw [hw, mul_zero]
      rw [profile_gradSq_congr h3]
      have h4 : gradSq (fun _ => 0) z = 0 := by simp [gradSq]
      rw [h4]
      positivity
    have h3 : (fun z => ((planeW z ^ (1 : ℤ) : ℝ) : ℂ) * u z) =ᶠ[nhds z] fun z =>
        ((planeW z ^ (1 : ℤ) : ℝ) : ℂ) * A z + ((planeW z ^ (1 : ℤ) : ℝ) : ℂ) * B z := by
      filter_upwards [h] with w hw
      rw [hw, mul_add]
    rw [profile_gradSq_congr h3]
    exact profile_gradSq_add (hW.mul h1) (hW.mul h2)
  rw [planeH1, planeH1, planeH1]
  refine (add_le_add a1 a2).trans (le_of_eq ?_)
  ring

private lemma profile_planeH1_add {A B : ℂ → ℂ} (hA : Continuous A)
    (dA : ∀ᵐ z, DifferentiableAt ℝ A z) (dB : ∀ᵐ z, DifferentiableAt ℝ B z) :
    planeH1 1 (fun z => A z + B z) ≤ 2 * planeH1 1 A + 2 * planeH1 1 B :=
  profile_planeH1_add' hA dA dB fun _ => Or.inl (Filter.EventuallyEq.refl _ _)

/-- The first norm with the weight outside the gradient. -/
def profile_M (F : ℂ → ℂ) : ENNReal :=
  ∫⁻ z, ENNReal.ofReal (planeW z ^ 2 * (‖F z‖ ^ 2 + gradSq F z))

private lemma profile_planeH1_le_M {F : ℂ → ℂ} (hF : Measurable F)
    (dF : ∀ᵐ z, DifferentiableAt ℝ F z) : planeH1 1 F ≤ 3 * profile_M F := by
  have hm : Measurable fun z => ENNReal.ofReal ((planeW z ^ (1 : ℤ) * ‖F z‖) ^ 2) := by
    simp only [zpow_one]
    exact ((profile_pW_cont.measurable.mul hF.norm).pow_const 2).ennreal_ofReal
  rw [planeH1, planeL2, ← lintegral_add_left hm, profile_M,
    ← lintegral_const_mul' 3 _ (by norm_num)]
  refine lintegral_mono_ae ?_
  filter_upwards [dF] with z hz
  have h0 := profile_gradSq_nonneg F z
  rw [← ENNReal.ofReal_add (sq_nonneg _) (profile_gradSq_nonneg _ _),
    ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [zpow_one]
  have h1 := profile_gradSq_mul (profile_pW_hasFDerivAt z).differentiableAt hz
  have h2 := mul_le_mul_of_nonneg_right (profile_w_grad z) (sq_nonneg ‖F z‖)
  have h3 := mul_nonneg (sq_nonneg (planeW z)) h0
  rw [mul_pow]
  linarith

private lemma profile_M_le {F : ℂ → ℂ} (hF : Measurable F)
    (dF : ∀ᵐ z, DifferentiableAt ℝ F z) : profile_M F ≤ 3 * planeH1 1 F := by
  have hm : Measurable fun z => ENNReal.ofReal ((planeW z ^ (1 : ℤ) * ‖F z‖) ^ 2) := by
    simp only [zpow_one]
    exact ((profile_pW_cont.measurable.mul hF.norm).pow_const 2).ennreal_ofReal
  rw [planeH1, planeL2, ← lintegral_add_left hm, profile_M,
    ← lintegral_const_mul' 3 _ (by norm_num)]
  refine lintegral_mono_ae ?_
  filter_upwards [dF] with z hz
  rw [← ENNReal.ofReal_add (sq_nonneg _) (profile_gradSq_nonneg _ _),
    ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [zpow_one]
  have hp := profile_pW_pos z
  have dW : DifferentiableAt ℝ (fun z => (planeW z : ℂ) * F z) z :=
    (Complex.ofRealCLM.differentiableAt.comp z
      (profile_pW_hasFDerivAt z).differentiableAt).mul hz
  have h1 := profile_gradSq_mul (profile_pW_inv_hasFDerivAt z).differentiableAt dW
  have e : (fun w => (((planeW w)⁻¹ : ℝ) : ℂ) * ((planeW w : ℂ) * F w)) = F := by
    funext w
    have : (planeW w : ℂ) ≠ 0 := by exact_mod_cast (profile_pW_pos w).ne'
    push_cast
    field_simp
  rw [e, (profile_pW_inv_hasFDerivAt z).fderiv] at h1
  have h2 : ((planeW z)⁻¹ • ((z.re / dbar_jap z) • Complex.reCLM +
      (z.im / dbar_jap z) • Complex.imCLM)) 1 ^ 2 + ((planeW z)⁻¹ • ((z.re / dbar_jap z) •
      Complex.reCLM + (z.im / dbar_jap z) • Complex.imCLM)) Complex.I ^ 2 ≤ (planeW z)⁻¹ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (profile_jap_grad_le z) (sq_nonneg (planeW z)⁻¹)
    simp only [smul_apply, add_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul]
    linarith
  have h3 := h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 zero_le_two) (sq_nonneg _)))
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (planeW z))
  have e2 : planeW z ^ 2 * (2 * (planeW z)⁻¹ ^ 2 * gradSq (fun z => (planeW z : ℂ) * F z) z +
      2 * (planeW z)⁻¹ ^ 2 * ‖(planeW z : ℂ) * F z‖ ^ 2) =
      2 * gradSq (fun z => (planeW z : ℂ) * F z) z + 2 * (planeW z * ‖F z‖) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
    field_simp
  rw [e2] at h4
  have h5 := profile_gradSq_nonneg (fun z => (planeW z : ℂ) * F z) z
  rw [mul_pow] at h4 ⊢
  linarith

private lemma profile_ann_mono {r r' s s' : ℝ} (h1 : s ≤ r) (h2 : r' ≤ s') (F : ℂ → ℂ) :
    annH1 r r' F ≤ annH1 s s' F :=
  lintegral_mono_set fun _ hz => ⟨h1.trans hz.1, hz.2.trans h2⟩

private lemma profile_ann_set (r r' : ℝ) : MeasurableSet {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ r'} :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

private lemma profile_ann_add {r r' : ℝ} {A B : ℂ → ℂ}
    (cA : ContinuousOn A {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ r'})
    (dA : ∀ᵐ z, z ∈ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ r'} → DifferentiableAt ℝ A z)
    (dB : ∀ᵐ z, z ∈ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ r'} → DifferentiableAt ℝ B z) :
    annH1 r r' (fun z => A z + B z) ≤ 2 * annH1 r r' A + 2 * annH1 r r' B := by
  have hS := profile_ann_set r r'
  have hm : AEMeasurable (fun z => 2 * ENNReal.ofReal (planeW z ^ 2 * (‖A z‖ ^ 2 + gradSq A z)))
      (volume.restrict {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ r'}) :=
    ((profile_w2_cont.measurable.aemeasurable.mul (((cA.aemeasurable hS).norm.pow_const 2).add
      (profile_measurable_gradSq A).aemeasurable)).ennreal_ofReal).const_mul 2
  rw [annH1, annH1, annH1, ← lintegral_const_mul' 2 _ (by norm_num),
    ← lintegral_const_mul' 2 _ (by norm_num), ← lintegral_add_left' hm]
  refine lintegral_mono_ae ((ae_restrict_iff' hS).2 ?_)
  filter_upwards [dA, dB] with z h1 h2 hz
  have a0 := profile_gradSq_nonneg A z
  have b0 := profile_gradSq_nonneg B z
  rw [← profile_two_mul (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left (add_le_add (profile_sq_add (A z) (B z))
    (profile_gradSq_add (h1 hz) (h2 hz))) (sq_nonneg (planeW z))
  linarith

private lemma profile_harmPoly_smooth (J : ℕ) (c : ℤ → ℂ) : ContDiff ℝ ∞ (harmPoly J c) := by
  unfold harmPoly
  refine ContDiff.sum fun l _ => contDiff_const.mul ?_
  unfold hpow
  refine ContDiff.div_const (ContDiff.pow ?_ _) _
  split_ifs
  · exact contDiff_id
  · exact (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff

private lemma profile_harmPoly_diff (J : ℕ) (c : ℤ → ℂ) (z : ℂ) :
    DifferentiableAt ℝ (harmPoly J c) z :=
  (profile_harmPoly_smooth J c).differentiable (by simp) z

/-- Reflection of the first norm. -/
private lemma profile_planeH1_neg {A : ℂ → ℂ} : planeH1 1 (fun z => A (-z)) = planeH1 1 A := by
  have hW (z : ℂ) : planeW (-z) = planeW z := by rw [planeW, planeW, norm_neg]
  have hI (g : ℂ → ENNReal) : ∫⁻ z, g (-z) = ∫⁻ z, g z :=
    (Measure.measurePreserving_neg (volume : Measure ℂ)).lintegral_comp_emb
      (MeasurableEquiv.neg ℂ).measurableEmbedding g
  rw [planeH1, planeH1, planeL2, planeL2]
  congr 1
  · refine Eq.trans ?_ (hI _)
    refine lintegral_congr fun z => ?_
    rw [hW]
  · refine Eq.trans ?_ (hI _)
    refine lintegral_congr fun z => ?_
    congr 1
    have e : (fun z => ((planeW z ^ (1 : ℤ) : ℝ) : ℂ) * A (-z)) =
        fun z => (fun w => ((planeW w ^ (1 : ℤ) : ℝ) : ℂ) * A w) (-1 * z) := by
      funext z; simp only [hW, neg_one_mul]
    rw [e, ← neg_one_mul z]
    exact profile_rot_gradSq (e := -1) (by simp) (fun w => ((planeW w ^ (1 : ℤ) : ℝ) : ℂ) * A w) z

/-- The polynomial without its odd powers. -/
private lemma profile_harmPoly_even (J : ℕ) (c : ℤ → ℂ) (z : ℂ) :
    harmPoly J (fun l => if Odd l then 0 else c l) z =
      2⁻¹ * harmPoly J c z + 2⁻¹ * harmPoly J c (-z) := by
  simp only [harmPoly]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h (w : ℂ) : (if 0 ≤ l then -w else star (-w)) = -(if 0 ≤ l then w else star w) := by
    split_ifs
    · rfl
    · exact star_neg w
  have hh : hpow l (-z) = (-1) ^ l.natAbs * hpow l z := by
    rw [hpow, hpow, h, neg_pow, mul_div_assoc]
  rw [hh]
  by_cases hl : Odd l
  · rw [ite_eq_left (by exact hl), (Int.natAbs_odd.2 hl).neg_one_pow]
    ring
  · rw [ite_eq_right (by exact hl), (Int.natAbs_even.2 (Int.not_odd_iff_even.1 hl)).neg_one_pow]
    ring

private lemma profile_planeH1_smul (c : ℝ) {A : ℂ → ℂ} (dA : ∀ᵐ z, DifferentiableAt ℝ A z) :
    planeH1 1 (fun z => (c : ℂ) * A z) = ENNReal.ofReal (c ^ 2) * planeH1 1 A := by
  rw [planeH1, planeH1, planeL2, planeL2, mul_add,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  · refine lintegral_congr fun z => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg c), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      ← sq_abs c]
    congr 1; ring
  · refine lintegral_congr_ae ?_
    filter_upwards [dA] with z hz
    rw [← ENNReal.ofReal_mul (sq_nonneg c)]
    congr 1
    have hW : DifferentiableAt ℝ (fun z => ((planeW z ^ (1 : ℤ) : ℝ) : ℂ) * A z) z := by
      simp only [zpow_one]
      exact (Complex.ofRealCLM.differentiableAt.comp z
        (profile_pW_hasFDerivAt z).differentiableAt).mul hz
    have e : (fun z => ((planeW z ^ (1 : ℤ) : ℝ) : ℂ) * ((c : ℂ) * A z)) =
        fun z => (c : ℂ) * (((planeW z ^ (1 : ℤ) : ℝ) : ℂ) * A z) := by funext w; ring
    rw [e, gradSq, gradSq, fderiv_const_mul hW]
    simp only [smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring

private lemma profile_gradSq_neg (A : ℂ → ℂ) (z : ℂ) : gradSq (fun w => -A w) z = gradSq A z := by
  rw [gradSq, gradSq, fderiv_fun_neg, neg_apply, neg_apply, norm_neg, norm_neg]

private lemma profile_ann_neg (r r' : ℝ) (A : ℂ → ℂ) :
    annH1 r r' (fun w => -A w) = annH1 r r' A := by
  rw [annH1, annH1]
  refine lintegral_congr fun z => ?_
  rw [profile_gradSq_neg, norm_neg]

private lemma profile_sym {A : ℂ → ℂ} (hA : Continuous A) (dA : ∀ᵐ z, DifferentiableAt ℝ A z) :
    planeH1 1 (fun z => ((2⁻¹ : ℝ) : ℂ) * A z + ((2⁻¹ : ℝ) : ℂ) * A (-z)) ≤ planeH1 1 A := by
  have dn : ∀ᵐ z, DifferentiableAt ℝ (fun z => A (-z)) z := by
    filter_upwards [(Measure.measurePreserving_neg
      (volume : Measure ℂ)).quasiMeasurePreserving.ae dA] with z hz
    exact hz.comp z differentiableAt_id.neg
  refine (profile_planeH1_add (hA.const_mul _) (dA.mono fun z h => h.const_mul _)
    (dn.mono fun z h => h.const_mul _)).trans ?_
  rw [profile_planeH1_smul _ dA, profile_planeH1_smul _ dn, profile_planeH1_neg, ← mul_assoc,
    ← add_mul, ← profile_two_mul (by positivity) (by positivity)]
  norm_num

/-- The harmonic approximation (27.5) [eq:P14]. -/
theorem harm_approx : ∃ C ℓ : ℝ, 0 < C ∧ 0 ≤ ℓ ∧ ∀ U t : ℝ, 1 ≤ U → ∀ F : ℂ → ℂ,
    (∃ k, LipschitzWith k F) → (∀ z, 2 * U + 1 < ‖z‖ → F z = 0) → PlaneDualLe 1 (helmPair 0 F) t →
    ∃ c : ℤ → ℂ, ((∀ z, F (-z) = F z) → ∀ l, Odd l → c l = 0) ∧
      planeH1 1 (fun z => F z - harmPoly ⌊100 * U⌋₊ c z) ≤ ENNReal.ofReal
        ((C * (U ^ ℓ * t + Real.exp (-(10 * U)) * Real.sqrt (planeH1 1 F).toReal)) ^ 2) := by
  obtain ⟨C₁, ℓ, hC₁, hℓ, h₁⟩ := harm_correct
  obtain ⟨C₂, hC₂, h₂⟩ := harm_project
  refine ⟨Real.sqrt (6 + 36 * C₂) * (C₁ + 1), ℓ, by positivity, hℓ, fun U t hU F hL h0 h => ?_⟩
  have hF : profile_Tst F := ⟨hL, _, h0⟩
  have hU0 : 0 < U := by linarith
  have ht := h.1
  obtain ⟨G, hG, hG1⟩ := h₁ U t hU F hL h0 h
  obtain ⟨c, -, hc1, hc2⟩ := h₂ U hU G hG
  set P := harmPoly ⌊100 * U⌋₊ c with hP
  have dP : ∀ z, DifferentiableAt ℝ P z := profile_harmPoly_diff _ _
  have cF := hF.cont
  have dF := hF.ae_diff
  set e := C₁ * U ^ ℓ * t with he
  have he0 : 0 ≤ e := by positivity
  set ε := Real.exp (-(10 * U)) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hε2 : Real.exp (-(20 * U)) = ε ^ 2 := by
    rw [hε, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [hε2] at hc1
  set X := (planeH1 1 F).toReal with hX
  have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
  have hXe : planeH1 1 F = ENNReal.ofReal X :=
    (ENNReal.ofReal_toReal ((profile_planeH1_le hF).trans_lt ENNReal.ofReal_lt_top).ne).symm
  have hMF : profile_M F ≤ ENNReal.ofReal (3 * X) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← hXe]
    exact profile_M_le cF.measurable dF
  have dG (z : ℂ) (hz : ‖z‖ ≤ 350 * U) : DifferentiableAt ℝ G z :=
    (hG z (by simpa using hz)).1.differentiableAt (by norm_num)
  have cG {r r' : ℝ} (hr : r' ≤ 350 * U) : ContinuousOn G {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ r'} :=
    fun z hz => (dG z (hz.2.trans hr)).continuousAt.continuousWithinAt
  have dFG {r r' : ℝ} (hr : r' ≤ 350 * U) : ∀ᵐ z, z ∈ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ r'} →
      DifferentiableAt ℝ (fun z => F z - G z) z := by
    filter_upwards [dF] with z hz hz'
    exact hz.sub (dG z (hz'.2.trans hr))
  -- the harmonic function on the disk `10 U`
  have s1 : annH1 0 (10 * U) G ≤ ENNReal.ofReal (2 * (3 * X) + 2 * e ^ 2) := by
    have e1 : G = fun z => F z + -(F z - G z) := by funext z; ring
    have h3 := profile_ann_add (r := 0) (r' := 10 * U) (B := fun z => -(F z - G z))
      cF.continuousOn (dF.mono fun z hz _ => hz)
      ((dFG (r := 0) (r' := 10 * U) (by linarith)).mono fun z hz h' => (hz h').neg)
    rw [← e1, profile_ann_neg] at h3
    refine h3.trans ?_
    rw [profile_two_mul (by positivity) (by positivity)]
    refine add_le_add (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans hMF) _)
      (mul_le_mul_right ((profile_ann_mono le_rfl (by linarith) _).trans hG1) _)
  -- the difference on the disk `4 U`
  have s2 : annH1 0 (4 * U) (fun z => F z - P z) ≤
      ENNReal.ofReal (2 * e ^ 2 + 2 * (C₂ * ε ^ 2 * (2 * (3 * X) + 2 * e ^ 2))) := by
    have e1 : (fun z => F z - P z) = fun z => (F z - G z) + (G z - P z) := by funext z; ring
    rw [e1]
    refine (profile_ann_add (cF.continuousOn.sub (cG (by linarith))) (dFG (by linarith))
      (Filter.Eventually.of_forall fun z hz =>
        (dG z (hz.2.trans (by linarith))).sub (dP z))).trans ?_
    rw [profile_two_mul (by positivity) (by positivity)]
    refine add_le_add (mul_le_mul_right ((profile_ann_mono le_rfl (by linarith) _).trans hG1) _)
      (mul_le_mul_right (hc1.trans ?_) _)
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C₂ * ε ^ 2)]
    exact mul_le_mul_right s1 _
  -- outside the disk `4 U`
  have hz0 (z : ℂ) (hz : 4 * U ≤ ‖z‖) : F =ᶠ[nhds z] fun _ => 0 := by
    have : IsOpen {w : ℂ | 2 * U + 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [this.mem_nhds (show 2 * U + 1 < ‖z‖ by linarith)] with w hw
    exact h0 w hw
  have s3 : annH1 (4 * U) (300 * U) G ≤ ENNReal.ofReal (e ^ 2) := by
    refine le_trans (le_of_eq ?_) ((profile_ann_mono (r := 4 * U) (r' := 300 * U) (by linarith)
      (by linarith) _).trans hG1)
    rw [← profile_ann_neg _ _ (fun z => F z - G z)]
    refine setLIntegral_congr_fun (profile_ann_set _ _) fun z hz => ?_
    have h3 : G =ᶠ[nhds z] fun z => -(F z - G z) := by
      filter_upwards [hz0 z hz.1] with w hw
      rw [hw]; ring
    simp only
    have h4 : G z = -(F z - G z) := h3.eq_of_nhds
    rw [profile_gradSq_congr h3, ← h4]
  have s4 : ∫⁻ z in {z : ℂ | 4 * U ≤ ‖z‖}, ENNReal.ofReal (planeW z ^ 2 *
      (‖F z - P z‖ ^ 2 + gradSq (fun z => F z - P z) z)) ≤ ENNReal.ofReal (C₂ * e ^ 2) := by
    rw [ENNReal.ofReal_mul hC₂.le]
    refine le_trans (le_of_eq ?_) (hc2.trans (mul_le_mul_right s3 _))
    refine setLIntegral_congr_fun (measurableSet_le measurable_const measurable_norm)
      fun z hz => ?_
    have h3 : (fun z => F z - P z) =ᶠ[nhds z] fun z => -P z := by
      filter_upwards [hz0 z hz] with w hw
      rw [hw, zero_sub]
    rw [profile_gradSq_congr h3, (hz0 z hz).eq_of_nhds, zero_sub, norm_neg, profile_gradSq_neg]
  have s5 : profile_M (fun z => F z - P z) ≤ ENNReal.ofReal
      (2 * e ^ 2 + 2 * (C₂ * ε ^ 2 * (2 * (3 * X) + 2 * e ^ 2)) + C₂ * e ^ 2) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine le_trans ?_ (add_le_add s2 s4)
    rw [profile_M, ← setLIntegral_univ, annH1]
    refine le_trans (lintegral_mono_set fun z _ => ?_) (lintegral_union_le _ _ _)
    rcases le_total ‖z‖ (4 * U) with h' | h'
    · exact Or.inl ⟨norm_nonneg z, h'⟩
    · exact Or.inr h'
  have cD : Continuous fun z => F z - P z :=
    cF.sub (profile_harmPoly_smooth _ _).continuous
  have dD : ∀ᵐ z, DifferentiableAt ℝ (fun z => F z - P z) z := dF.mono fun z hz => hz.sub (dP z)
  have s6 : planeH1 1 (fun z => F z - P z) ≤ ENNReal.ofReal
      ((Real.sqrt (6 + 36 * C₂) * (C₁ + 1) * (U ^ ℓ * t + ε * Real.sqrt X)) ^ 2) := by
    refine (profile_planeH1_le_M cD.measurable dD).trans ((mul_le_mul_right s5 _).trans ?_)
    rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu : 0 ≤ U ^ ℓ * t := by positivity
    have hx := Real.sqrt_nonneg X
    have g1 : e ^ 2 ≤ ((C₁ + 1) * (U ^ ℓ * t)) ^ 2 := by
      refine pow_le_pow_left₀ he0 ?_ 2
      rw [he]; linarith
    have g2 : ε ^ 2 * X ≤ ((C₁ + 1) * (ε * Real.sqrt X)) ^ 2 := by
      have : (ε * Real.sqrt X) ^ 2 = ε ^ 2 * X := by rw [mul_pow, Real.sq_sqrt hX0]
      rw [← this]
      exact pow_le_pow_left₀ (by positivity)
        (le_mul_of_one_le_left (by positivity) (by linarith)) 2
    have g3 : ε ^ 2 * e ^ 2 ≤ e ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg e) (pow_le_one₀ hε0.le hε1)
    have g4 : ((C₁ + 1) * (U ^ ℓ * t)) ^ 2 + ((C₁ + 1) * (ε * Real.sqrt X)) ^ 2 ≤
        ((C₁ + 1) * (U ^ ℓ * t + ε * Real.sqrt X)) ^ 2 := by
      have : 0 ≤ ((C₁ + 1) * (U ^ ℓ * t)) * ((C₁ + 1) * (ε * Real.sqrt X)) := by positivity
      linarith
    have g5 := mul_le_mul_of_nonneg_left ((add_le_add g1 g2).trans g4)
      (by positivity : 0 ≤ 6 + 36 * C₂)
    have g6 := mul_le_mul_of_nonneg_left g3 hC₂.le
    have g7 : (Real.sqrt (6 + 36 * C₂) * (C₁ + 1) * (U ^ ℓ * t + ε * Real.sqrt X)) ^ 2 =
        (6 + 36 * C₂) * ((C₁ + 1) * (U ^ ℓ * t + ε * Real.sqrt X)) ^ 2 := by
      rw [mul_assoc, mul_pow, Real.sq_sqrt (by positivity)]
    rw [g7]
    have g8 : 0 ≤ C₂ * e ^ 2 := by positivity
    have g9 : 0 ≤ ε ^ 2 * X := by positivity
    linarith
  -- parity
  by_cases hev : ∀ z, F (-z) = F z
  · refine ⟨fun l => if Odd l then 0 else c l, fun _ l hl => ite_eq_left hl, ?_⟩
    refine le_trans (le_of_eq ?_) ((profile_sym cD dD).trans s6)
    congr 1; funext z
    rw [profile_harmPoly_even, hev, hP]
    push_cast; ring
  · exact ⟨c, fun h' => absurd h' hev, s6⟩

private lemma profile_weighted_norm (J : ℕ) (c : ℤ → ℂ) :
    ∫⁻ z : ℂ, ENNReal.ofReal (‖harmPoly J c z‖ ^ 2 * Real.exp (-(2 * ‖z‖))) =
      ENNReal.ofReal (coefSq J c) := by
  set S := Finset.Icc (-(J : ℤ)) J with hS
  set T : ℤ → ℤ → ℂ → ℂ := fun l l' z =>
    (star (c l) * c l') * (star (hpow l z) * hpow l' z * (Real.exp (-(2 * ‖z‖)) : ℂ)) with hT
  have e : ∀ z, ((‖harmPoly J c z‖ ^ 2 * Real.exp (-(2 * ‖z‖)) : ℝ) : ℂ) =
      ∑ l ∈ S, ∑ l' ∈ S, T l l' z := by
    intro z
    have h1 : ((‖harmPoly J c z‖ ^ 2 : ℝ) : ℂ) = star (harmPoly J c z) * harmPoly J c z := by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      ring
    rw [Complex.ofReal_mul, h1, harmPoly, star_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l' _ => ?_
    simp only [hT, star_mul']
    ring
  have hTi : ∀ l l', Integrable (T l l') := fun l l' => (hpow_orthonormal l l').1.const_mul _
  have hi : Integrable fun z => ∑ l ∈ S, ∑ l' ∈ S, T l l' z :=
    integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => hTi l l'
  have hTv : ∀ l l', ∫ z, T l l' z = (star (c l) * c l') * if l = l' then 1 else 0 := by
    intro l l'
    simp only [hT]
    rw [integral_const_mul, (hpow_orthonormal l l').2]
  have hv : ∫ z, ∑ l ∈ S, ∑ l' ∈ S, T l l' z = (coefSq J c : ℂ) := by
    rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ fun l' _ => hTi l l'),
      coefSq, ← hS, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [integral_finsetSum _ (fun l' _ => hTi l l')]
    simp only [hTv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, ite_eq_left hl]
    rw [Complex.star_def, Complex.conj_mul']
    push_cast
    ring
  have hir : Integrable fun z => ‖harmPoly J c z‖ ^ 2 * Real.exp (-(2 * ‖z‖)) := by
    refine hi.re.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [← e z]
    exact Complex.ofReal_re _
  have hr : ∫ z, ‖harmPoly J c z‖ ^ 2 * Real.exp (-(2 * ‖z‖)) = coefSq J c := by
    have : ((∫ z, ‖harmPoly J c z‖ ^ 2 * Real.exp (-(2 * ‖z‖)) : ℝ) : ℂ) = (coefSq J c : ℂ) := by
      rw [← hv, ← integral_complex_ofReal]
      exact integral_congr_ae (Filter.Eventually.of_forall e)
    exact_mod_cast this
  rw [← hr, ofReal_integral_eq_lintegral_ofReal hir
    (Filter.Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]

/-- Cauchy-Schwarz for integrals of nonnegative functions. -/
private lemma profile_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℝ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) :
    ∫ x, a x * b x ∂μ ≤ Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, b x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (Filter.Eventually.of_forall ha0)
    (Filter.Eventually.of_forall hb0) (by simpa using ha) (by simpa using hb)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

/-! ### Interpolants of functions with infinite support -/

/-- The restriction of a lattice function to a square box. -/
def profile_box (N : ℕ) (g : Plane → ℂ) (n : Plane) : ℂ :=
  if |n.1| ≤ (N : ℤ) ∧ |n.2| ≤ (N : ℤ) then g n else 0

private lemma profile_interp_add (δ : ℝ) (u v : Plane → ℂ) (z : ℂ) :
    interp δ (fun n => u n + v n) z = interp δ u z + interp δ v z := by
  simp only [interp]
  split_ifs <;> ring

private lemma profile_interp_local {δ : ℝ} (hδ : 0 < δ) {u v : Plane → ℂ} {N : ℕ}
    (h : ∀ n : Plane, |n.1| ≤ (N : ℤ) → |n.2| ≤ (N : ℤ) → u n = v n) {z : ℂ}
    (hz : ‖z‖ < δ * (N - 2)) : interp δ u z = interp δ v z := by
  have key (x : ℝ) (hx : |x| ≤ ‖z‖) : |⌊x / δ⌋| ≤ (N : ℤ) ∧ |⌊x / δ⌋ + 1| ≤ (N : ℤ) := by
    have h1 := abs_lt.1 (hx.trans_lt hz)
    have h2 : -((N : ℝ) - 2) < x / δ := by rw [lt_div_iff₀ hδ]; linarith
    have h3 : x / δ < (N : ℝ) - 2 := by rw [div_lt_iff₀ hδ]; linarith
    have h4 := Int.floor_le (x / δ)
    have h5 := Int.lt_floor_add_one (x / δ)
    have h6 : -(N : ℤ) < ⌊x / δ⌋ := by
      have : (-(N : ℝ)) < ⌊x / δ⌋ := by linarith
      exact_mod_cast this
    have h7 : ⌊x / δ⌋ < (N : ℤ) - 1 := by
      have : (⌊x / δ⌋ : ℝ) < (N : ℝ) - 1 := by linarith
      exact_mod_cast this
    exact ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩
  obtain ⟨i0, i1⟩ := key z.re (Complex.abs_re_le_norm z)
  obtain ⟨j0, j1⟩ := key z.im (Complex.abs_im_le_norm z)
  simp only [interp]
  rw [h (⌊z.re / δ⌋, ⌊z.im / δ⌋) i0 j0, h (⌊z.re / δ⌋ + 1, ⌊z.im / δ⌋) i1 j0,
    h (⌊z.re / δ⌋, ⌊z.im / δ⌋ + 1) i0 j1, h (⌊z.re / δ⌋ + 1, ⌊z.im / δ⌋ + 1) i1 j1]

private lemma profile_box_tst {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) {N : ℕ} {f : Plane → ℂ}
    (h : ∀ n : Plane, ¬(|n.1| ≤ (N : ℤ) ∧ |n.2| ≤ (N : ℤ)) → f n = 0) :
    f.support.Finite ∧ profile_Tst (interp δ f) := by
  have h0 : ∀ n, 2 * (δ * N) < δ * lenZ n → f n = 0 := by
    refine fun n hn => h n fun h' => ?_
    have h1 : 2 * (N : ℝ) < lenZ n := by
      by_contra h2
      have := mul_le_mul_of_nonneg_left (not_lt.1 h2) hδ.le
      linarith
    have h2 : |(n.1 : ℝ)| ≤ N := by exact_mod_cast h'.1
    have h3 : |(n.2 : ℝ)| ≤ N := by exact_mod_cast h'.2
    have h4 : lenZ n ≤ 2 * N := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h5 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      have h6 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs] at h5 h6
      nlinarith
    linarith
  obtain ⟨h1, h2, -⟩ := profile_interp_tst hδ hδ2 h0
  exact ⟨h1, h2⟩

private lemma profile_box_ae {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (g : Plane → ℂ) :
    ∀ᵐ z, DifferentiableAt ℝ (interp δ g) z := by
  have h : ∀ᵐ z, ∀ N : ℕ, DifferentiableAt ℝ (interp δ (profile_box N g)) z :=
    ae_all_iff.2 fun N => (profile_box_tst hδ hδ2 (N := N) fun n hn => ite_eq_right hn).2.ae_diff
  filter_upwards [h] with z hz
  obtain ⟨N, hN⟩ := exists_nat_gt (‖z‖ / δ + 2)
  have h1 : ‖z‖ < δ * (N - 2) := by
    have : ‖z‖ / δ < N - 2 := by linarith
    rw [div_lt_iff₀ hδ] at this
    linarith
  refine (hz N).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with w hw
  exact profile_interp_local hδ (fun n h2 h3 => (ite_eq_left ⟨h2, h3⟩).symm) hw

/-- The summands of the squared first norm on the lattice. -/
def profile_term (δ : ℝ) (g : Plane → ℂ) (n : Plane) : ℝ :=
  δ ^ 2 * (wgt δ n * ‖g n‖) ^ 2 +
    ∑ j, ‖(wgt δ (n + fwd j) : ℂ) * g (n + fwd j) - (wgt δ n : ℂ) * g n‖ ^ 2

private lemma profile_term_nonneg (δ : ℝ) (g : Plane → ℂ) (n : Plane) : 0 ≤ profile_term δ g n :=
  add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma profile_term_sum {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {g : Plane → ℂ}
    (hg : Summable fun n => (wgt δ n * ‖g n‖) ^ 2) :
    Summable (profile_term δ g) ∧ h1Sq δ 1 0 g = ∑' n, profile_term δ g n ∧
      h1Sq δ 1 0 g ≤ 9 * ∑' n, (wgt δ n * ‖g n‖) ^ 2 := by
  have hs (j : Fin 2) : Summable fun n => (wgt δ (n + fwd j) * ‖g (n + fwd j)‖) ^ 2 :=
    (Equiv.addRight (fwd j)).summable_iff.2 hg
  have he (j : Fin 2) : ∑' n, (wgt δ (n + fwd j) * ‖g (n + fwd j)‖) ^ 2 =
      ∑' n, (wgt δ n * ‖g n‖) ^ 2 :=
    (Equiv.addRight (fwd j)).tsum_eq (fun n => (wgt δ n * ‖g n‖) ^ 2)
  have hn (n : Plane) : ‖(wgt δ n : ℂ) * g n‖ ^ 2 = (wgt δ n * ‖g n‖) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (profile_wgt_pos δ n).le]
  have hb (n : Plane) :
      ∑ j, ‖(wgt δ (n + fwd j) : ℂ) * g (n + fwd j) - (wgt δ n : ℂ) * g n‖ ^ 2 ≤
      2 * (wgt δ (n + fwd 0) * ‖g (n + fwd 0)‖) ^ 2 +
        2 * (wgt δ (n + fwd 1) * ‖g (n + fwd 1)‖) ^ 2 + 4 * (wgt δ n * ‖g n‖) ^ 2 := by
    rw [Fin.sum_univ_two]
    have h0 := profile_sq_sub ((wgt δ (n + fwd 0) : ℂ) * g (n + fwd 0)) ((wgt δ n : ℂ) * g n)
    have h1 := profile_sq_sub ((wgt δ (n + fwd 1) : ℂ) * g (n + fwd 1)) ((wgt δ n : ℂ) * g n)
    rw [hn, hn] at h0 h1
    linarith
  have hm := (((hs 0).mul_left 2).add ((hs 1).mul_left 2)).add (hg.mul_left 4)
  have hbs := Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _) hb hm
  have e1 : h1Sq δ 1 0 g = ∑' n, profile_term δ g n := by
    rw [profile_h1_eq, ← tsum_mul_left, ← (hg.mul_left _).tsum_add hbs]
    rfl
  refine ⟨(hg.mul_left _).add hbs, e1, ?_⟩
  rw [profile_h1_eq]
  have h2 := hbs.tsum_le_tsum hb hm
  rw [(((hs 0).mul_left 2).add ((hs 1).mul_left 2)).tsum_add (hg.mul_left 4),
    ((hs 0).mul_left 2).tsum_add ((hs 1).mul_left 2), tsum_mul_left, tsum_mul_left, tsum_mul_left,
    he, he] at h2
  have h3 : 0 ≤ ∑' n, (wgt δ n * ‖g n‖) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have h4 := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) hδ.le hδ1) h3
  linarith

/-- The lower bound of the first norm of an interpolant, for a weighted summable function. -/
private lemma profile_interp_lower : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
    ∀ g : Plane → ℂ, (Summable fun n => (wgt δ n * ‖g n‖) ^ 2) →
    ENNReal.ofReal (c * h1Sq δ 1 0 g) ≤ planeH1 1 (interp δ g) := by
  obtain ⟨c, C, hc, hC, hN⟩ := interp_norms
  refine ⟨c / 2, by positivity, fun δ hδ hδ2 g hg => ?_⟩
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨-, t2, -⟩ := profile_term_sum hδ hδ1 hg
  set s : Plane → ℝ := fun n => (wgt δ n * ‖g n‖) ^ 2 with hs
  have hs0 (n : Plane) : 0 ≤ s n := sq_nonneg _
  have key (S : Finset Plane) (ε : ℝ) (hε : 0 < ε) : ENNReal.ofReal (c * ∑ n ∈ S,
      profile_term δ g n) ≤ 2 * planeH1 1 (interp δ g) + ENNReal.ofReal ε := by
    set ε' := ε / (18 * C) with hε'
    have hε0 : 0 < ε' := by positivity
    obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Finset Plane, (∑' n, s n) - ε' < ∑ n ∈ S₀, s n :=
      (hg.hasSum.eventually (lt_mem_nhds (by linarith : (∑' n, s n) - ε' < ∑' n, s n))).exists
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ n ∈ S ∪ S₀, |n.1| + 1 ≤ (M : ℤ) ∧ |n.2| + 1 ≤ (M : ℤ) := by
      refine ⟨∑ n ∈ S ∪ S₀, (n.1.natAbs + n.2.natAbs + 1), fun n hn => ?_⟩
      have h1 : n.1.natAbs + n.2.natAbs + 1 ≤
          ∑ n ∈ S ∪ S₀, (n.1.natAbs + n.2.natAbs + 1) :=
        Finset.single_le_sum (f := fun n : Plane => n.1.natAbs + n.2.natAbs + 1)
        (fun _ _ => Nat.zero_le _) hn
      generalize ∑ n ∈ S ∪ S₀, (n.1.natAbs + n.2.natAbs + 1) = m at h1 ⊢
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      omega
    set u := profile_box M g with hu
    obtain ⟨fu, Tu⟩ := profile_box_tst hδ hδ2 (N := M) (f := u) fun n hn => ite_eq_right hn
    obtain ⟨-, ρ, h0⟩ := id Tu
    obtain ⟨N, hN'⟩ := exists_nat_gt (max (ρ / δ + 3) M)
    have hNM : (M : ℤ) ≤ N := by exact_mod_cast ((le_max_right _ _).trans_lt hN').le
    have hρN : ρ < δ * (N - 2) := by
      have : ρ / δ < N - 3 := by linarith [(le_max_left (ρ / δ + 3) (M : ℝ)).trans_lt hN']
      rw [div_lt_iff₀ hδ] at this
      linarith
    set q : Plane → ℂ := fun n => u n - profile_box N g n with hq
    obtain ⟨fq, Tq⟩ := profile_box_tst hδ hδ2 (N := N) (f := q) fun n hn => by
      have h1 : ¬(|n.1| ≤ (M : ℤ) ∧ |n.2| ≤ (M : ℤ)) := fun h => hn (by omega)
      simp only [hq, hu, profile_box, ite_eq_right h1, ite_eq_right hn, sub_zero]
    -- the part outside the box
    have sq := profile_sqs δ fq
    have hqs : ∑' n, (wgt δ n * ‖q n‖) ^ 2 ≤ ε' := by
      have h1 (n : Plane) : (wgt δ n * ‖q n‖) ^ 2 ≤ s n - (S₀ : Set Plane).indicator s n := by
        by_cases hn : n ∈ S₀
        · rw [Set.indicator_of_mem (by exact hn), sub_self]
          have h2 := hM n (Finset.mem_union_right _ hn)
          have h3 : u n = g n := ite_eq_left ⟨by omega, by omega⟩
          have h4 : profile_box N g n = g n := ite_eq_left ⟨by omega, by omega⟩
          simp only [hq, h3, h4, sub_self, norm_zero, mul_zero]
          norm_num
        · rw [Set.indicator_of_notMem (by exact hn), sub_zero]
          refine pow_le_pow_left₀ (mul_nonneg (profile_wgt_pos δ n).le (norm_nonneg _))
            (mul_le_mul_of_nonneg_left ?_ (profile_wgt_pos δ n).le) 2
          simp only [hq, hu, profile_box]
          split_ifs <;> simp
      have h2 : Summable ((S₀ : Set Plane).indicator s) := hg.indicator _
      refine (sq.tsum_le_tsum h1 (hg.sub h2)).trans ?_
      have h3 : ∑' n, (S₀ : Set Plane).indicator s n = ∑ n ∈ S₀, s n := by
        rw [tsum_eq_sum (s := S₀) fun n hn => Set.indicator_of_notMem (by exact hn) _]
        exact Finset.sum_congr rfl fun n hn => Set.indicator_of_mem (by exact hn) _
      rw [hg.tsum_sub h2, h3]
      linarith
    have hqH : planeH1 1 (interp δ q) ≤ ENNReal.ofReal (ε / 2) := by
      refine (hN δ hδ hδ1 q fq).2.2.2.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 := (profile_term_sum hδ hδ1 sq).2.2.trans
        (mul_le_mul_of_nonneg_left hqs (by norm_num))
      refine (mul_le_mul_of_nonneg_left h1 hC.le).trans (le_of_eq ?_)
      rw [hε']
      field_simp
      norm_num
    -- the sum over `S`
    have e1 : ∑ n ∈ S, profile_term δ g n ≤ h1Sq δ 1 0 u := by
      obtain ⟨u1, u2, -⟩ := profile_term_sum hδ hδ1 (profile_sqs δ fu)
      rw [u2]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun n hn => ?_))
        (u1.sum_le_tsum S fun n _ => profile_term_nonneg δ u n)
      have h2 := hM n (Finset.mem_union_left _ hn)
      have h3 : u n = g n := ite_eq_left ⟨by omega, by omega⟩
      have h4 (j : Fin 2) : u (n + fwd j) = g (n + fwd j) := by
        have a1 := abs_add_le n.1 1
        have a2 := abs_add_le n.2 1
        refine ite_eq_left ?_
        fin_cases j <;> simp [fwd] <;> simp at a1 a2 <;> constructor <;> omega
      simp only [profile_term, h3, h4]
    have e2 : planeH1 1 (interp δ u) ≤ 2 * planeH1 1 (interp δ q) + 2 * planeH1 1 (interp δ g) := by
      refine profile_planeH1_add' Tq.cont Tq.ae_diff (profile_box_ae hδ hδ2 g) fun z => ?_
      rcases lt_or_ge ρ ‖z‖ with h1 | h1
      · right
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1] with w hw
        exact h0 w hw
      · left
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
          (h1.trans_lt hρN)] with w hw
        have h3 : interp δ (profile_box N g) w = interp δ g w :=
          profile_interp_local hδ (fun n h4 h5 => ite_eq_left ⟨h4, h5⟩) hw
        rw [← h3, ← profile_interp_add]
        simp only [hq, sub_add_cancel]
    calc _ ≤ ENNReal.ofReal (c * h1Sq δ 1 0 u) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e1 hc.le)
      _ ≤ _ := (hN δ hδ hδ1 u fu).2.2.1.trans e2
      _ ≤ 2 * ENNReal.ofReal (ε / 2) + 2 * planeH1 1 (interp δ g) :=
          add_le_add (mul_le_mul_right hqH _) le_rfl
      _ = _ := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), add_comm]
          congr 2; ring
  rcases eq_or_ne (planeH1 1 (interp δ g)) ⊤ with htop | htop
  · rw [htop]; exact le_top
  set X := (planeH1 1 (interp δ g)).toReal with hX
  have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
  have hXe : planeH1 1 (interp δ g) = ENNReal.ofReal X := (ENNReal.ofReal_toReal htop).symm
  rw [hXe]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : h1Sq δ 1 0 g ≤ 2 * X / c := by
    rw [t2]
    refine Real.tsum_le_of_sum_le (fun n => profile_term_nonneg δ g n) fun S => ?_
    rw [le_div_iff₀ hc]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h2 := key S ε hε
    rw [hXe, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) hε.le] at h2
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    linarith
  rw [le_div_iff₀ hc] at h1
  linarith

/-! ### Low frequencies -/

/-- The dual norm of `Δ F` from the dual norm of `(-Δ + α²) F`. -/
private lemma profile_helm_zero {F : ℂ → ℂ} (hF : profile_Tst F) {α t X : ℝ}
    (h : PlaneDualLe 1 (helmPair α F) t) (hX : 0 ≤ X) (hL : planeL2 1 F ≤ ENNReal.ofReal (X ^ 2)) :
    PlaneDualLe 1 (helmPair 0 F) (t + α ^ 2 * X) := by
  refine ⟨add_nonneg h.1 (by positivity), fun v hv hs => ?_⟩
  have hvT := profile_smooth_tst hv hs
  obtain ⟨B, hB0, hB, hB', ρ, hρ, hρ'⟩ := hF.grad
  have cF := hF.cont
  have i1 : Integrable fun z => fderiv ℝ F z 1 * fderiv ℝ v z 1 +
      fderiv ℝ F z Complex.I * fderiv ℝ v z Complex.I + ((α : ℂ) ^ 2 * F z) * v z :=
    hvT.int_pair (profile_measurable_dir F 1) (profile_measurable_dir F Complex.I)
      (cF.measurable.const_mul _) (B := B + ‖(α : ℂ) ^ 2‖ * B)
      (fun z => (profile_norm_dir_le _ (hB' z) (by simp)).trans
        (le_add_of_nonneg_right (by positivity)))
      (fun z => (profile_norm_dir_le _ (hB' z) (by simp)).trans
        (le_add_of_nonneg_right (by positivity)))
      fun z => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _)).trans (le_add_of_nonneg_left hB0)
  have cv := hv.continuous
  have i2 : Integrable fun z => (α : ℂ) ^ 2 * (F z * v z) :=
    ((cF.mul cv).integrable_of_hasCompactSupport hs.mul_left).const_mul _
  have e1 : helmPair 0 F v = helmPair α F v - (α : ℂ) ^ 2 * ∫ z, F z * v z := by
    rw [helmPair, helmPair, ← integral_const_mul, ← integral_sub i1 i2]
    congr 1; funext z
    push_cast; ring
  set H := Real.sqrt (planeH1 (-1) v).toReal with hH
  have hfin : planeH1 (-1) v ≠ ⊤ :=
    ((profile_planeH1_test hv hs).trans_lt ENNReal.ofReal_lt_top).ne
  have mF : MemLp (fun z => planeW z * ‖F z‖) 2 :=
    (profile_pW_cont.mul cF.norm).memLp_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) ρ) fun z hz => by
        change planeW z * ‖F z‖ = 0
        rw [hρ z (by simpa using hz), norm_zero, mul_zero])
  have mv : MemLp (fun z => (planeW z)⁻¹ * ‖v z‖) 2 :=
    (profile_inv_cont.mul cv.norm).memLp_of_hasCompactSupport hs.norm.mul_left
  have h1 := profile_cs mF mv (fun z => mul_nonneg (profile_pW_pos z).le (norm_nonneg _))
    fun z => mul_nonneg (inv_nonneg.2 (profile_pW_pos z).le) (norm_nonneg _)
  have h2 : Real.sqrt (∫ z, (planeW z * ‖F z‖) ^ 2) ≤ X := by
    refine Real.sqrt_le_iff.2 ⟨hX, ?_⟩
    refine (ENNReal.ofReal_le_ofReal_iff (sq_nonneg X)).1 (le_trans (le_of_eq ?_) hL)
    rw [planeL2, ofReal_integral_eq_lintegral_ofReal mF.integrable_sq
      (Filter.Eventually.of_forall fun z => sq_nonneg _)]
    simp only [zpow_one]
  have h3 : Real.sqrt (∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2) ≤ H := by
    refine Real.sqrt_le_sqrt ((ENNReal.ofReal_le_iff_le_toReal hfin).1 ?_)
    rw [ofReal_integral_eq_lintegral_ofReal mv.integrable_sq
      (Filter.Eventually.of_forall fun z => sq_nonneg _), planeH1, planeL2]
    refine le_trans (le_of_eq ?_) le_self_add
    simp only [zpow_neg_one]
  have h4 : ‖∫ z, F z * v z‖ ≤ X * H := by
    refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq ?_)
      (h1.trans (mul_le_mul h2 h3 (Real.sqrt_nonneg _) hX)))
    congr 1; funext z
    have := (profile_pW_pos z).ne'
    rw [norm_mul]
    field_simp
  rw [e1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, add_mul]
  refine add_le_add (h.2 v hv hs) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h4 (sq_nonneg α)

private lemma profile_sq_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * y ^ 2 + 2 * x ^ 2 ≤ 4 * (x + y) ^ 2 := by
  nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg hx hy]

private lemma profile_coef_le (J : ℕ) (c : ℤ → ℂ) :
    ENNReal.ofReal (coefSq J c) ≤ ENNReal.ofReal (Real.exp 2) * planeH1 1 (harmPoly J c) := by
  rw [← profile_weighted_norm, planeH1]
  refine le_trans ?_ (mul_le_mul_right le_self_add _)
  rw [planeL2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos 2).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-(2 * ‖z‖)) ≤ Real.exp 2 * planeW z ^ 2 := by
    rw [profile_planeW_eq, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := profile_jap_le z
    push_cast
    linarith
  rw [zpow_one, mul_pow]
  have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖harmPoly J c z‖)
  linarith

/-- Low frequencies and the profile, the step from (27.5) [eq:P14] to (27.7) [eq:P16]: approximation
by a sampled harmonic polynomial of degree at most `⌊100 U⌋`. -/
theorem low_le : ∃ C ℓ : ℝ, 0 < C ∧ 0 ≤ ℓ ∧ ∀ (U δ t : ℝ) (a : ℝ × ℝ), 1 ≤ U → 0 < δ → δ ≤ 1 / 2 →
    C * U ^ ℓ * δ ≤ 1 → lenR a ≤ 1 → ∀ f : Plane → ℂ, (∀ n, 2 * U < δ * lenZ n → f n = 0) →
    DualLe δ 1 (lenR a) (blkB δ a f) t →
    ∃ c : ℤ → ℂ, ((∀ n, f (-n) = f n) → ∀ l, Odd l → c l = 0) ∧
      Real.sqrt (h1Sq δ 1 0 fun n => f n - harmPoly ⌊100 * U⌋₊ c (latPt δ n)) ≤ C * U ^ ℓ *
        (t + (δ + lenR a ^ 2 + Real.exp (-(10 * U))) * Real.sqrt (h1Sq δ 1 0 f)) := by
  obtain ⟨C₀, hC₀, h₀⟩ := interp_block
  obtain ⟨C₁, ℓ₁, hC₁, hℓ₁, h₁⟩ := harm_approx
  obtain ⟨C₂, ℓ₂, hC₂, hℓ₂, h₂⟩ := harmPoly_interp_le
  obtain ⟨_, C₃, ℓ₃, _, hC₃, hℓ₃, h₃⟩ := harmPoly_sample_norm
  obtain ⟨_, C₄, _, hC₄, h₄⟩ := interp_norms
  obtain ⟨c₅, hc₅, h₅⟩ := profile_interp_lower
  set s := Real.sqrt C₄ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set A₀ := 3 * C₀ + s with hA₀
  set A₁ := C₁ * (A₀ + s) with hA₁
  set A₂ := C₂ * 101 ^ ℓ₂ * (2 * Real.exp 1 * (A₁ + s)) with hA₂
  have hA₀0 : 0 < A₀ := by positivity
  have hA₁0 : 0 < A₁ := by positivity
  have hA₂0 : 0 < A₂ := by positivity
  set K := Real.sqrt (2 / c₅) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have h101 (ℓ : ℝ) : (0 : ℝ) < 101 ^ ℓ := by positivity
  refine ⟨C₃ * 101 ^ ℓ₃ + K * (A₁ + A₂), ℓ₁ + ℓ₂ + ℓ₃, by positivity, by positivity,
    fun U δ t a hU hδ hδ2 hsm ha f h0 hB => ?_⟩
  have hU0 : 0 < U := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have ht := hB.1
  have hα0 : 0 ≤ lenR a := Real.sqrt_nonneg _
  set α := lenR a with hα
  have hα2 : α ≤ 2 := by linarith
  obtain ⟨hf, hF, hF0⟩ := profile_interp_tst hδ hδ2 h0
  set F := interp δ f with hFd
  set E := Real.sqrt (h1Sq δ 1 0 f) with hE
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have hE2 : E ^ 2 = h1Sq δ 1 0 f := Real.sq_sqrt (profile_h1_nonneg δ f)
  set ε := Real.exp (-(10 * U)) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  set Y := t + (δ + α ^ 2 + ε) * E with hY
  have y1 : t ≤ Y := le_add_of_nonneg_right (by positivity)
  have y2 : δ * E + α ^ 2 * E + ε * E ≤ Y := by rw [hY]; linarith
  have y3 : 0 ≤ δ * E := by positivity
  have y4 : 0 ≤ α ^ 2 * E := by positivity
  have y5 : 0 ≤ ε * E := by positivity
  have hY0 : 0 ≤ Y := ht.trans y1
  have hsE : (s * E) ^ 2 = C₄ * h1Sq δ 1 0 f := by rw [mul_pow, hs, Real.sq_sqrt hC₄.le, hE2]
  have hFH : planeH1 1 F ≤ ENNReal.ofReal ((s * E) ^ 2) := by
    rw [hsE]; exact (h₄ δ hδ hδ1 f hf).2.2.2
  have hFL : planeL2 1 F ≤ ENNReal.ofReal ((s * E) ^ 2) := le_self_add.trans hFH
  -- the dual norm of the Laplacian
  have hEα : Real.sqrt (h1Sq δ 1 α f) ≤ 3 * E := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, hE2]
    linarith [(profile_h1_mass (δ := δ) hα0 hα2 f).1, profile_h1_nonneg δ f]
  have b1 := (h₀ δ t 0 a hδ hδ2 hα2 f hf hB).1
  rw [← hα, ← hFd] at b1
  have b2 := profile_helm_zero hF b1 (by positivity) hFL
  set T := C₀ * (t + δ * Real.sqrt (h1Sq δ 1 α f)) + α ^ 2 * (s * E) with hT
  have hT0 : 0 ≤ T := b2.1
  have hTY : T ≤ A₀ * Y := by
    have q1 := mul_le_mul_of_nonneg_left hEα hδ.le
    have q2 : t + δ * Real.sqrt (h1Sq δ 1 α f) ≤ 3 * Y := by linarith
    have q3 := mul_le_mul_of_nonneg_left q2 hC₀.le
    have q4 : s * (α ^ 2 * E) ≤ s * Y := mul_le_mul_of_nonneg_left (by linarith) hs0
    rw [hT, hA₀]
    linarith
  obtain ⟨c, hodd, hc⟩ := h₁ U T hU F ⟨hF.1.choose, hF.1.choose_spec⟩ hF0 b2
  set J := ⌊100 * U⌋₊ with hJ
  set P := harmPoly J c with hP
  have hXE : Real.sqrt (planeH1 1 F).toReal ≤ s * E := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hFH
  have hUp (ℓ : ℝ) (hℓ : 0 ≤ ℓ) : 1 ≤ U ^ ℓ := Real.one_le_rpow hU hℓ
  set K₁ := A₁ * (U ^ ℓ₁ * Y) with hK₁
  have hUY : Y ≤ U ^ ℓ₁ * Y := le_mul_of_one_le_left hY0 (hUp _ hℓ₁)
  have hK₁0 : 0 ≤ K₁ := by positivity
  have d1 : planeH1 1 (fun z => F z - P z) ≤ ENNReal.ofReal (K₁ ^ 2) := by
    refine hc.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2))
    have q1 := mul_le_mul_of_nonneg_left hTY (by positivity : 0 ≤ U ^ ℓ₁)
    have q2 := mul_le_mul_of_nonneg_left hXE hε0.le
    have q3 : s * (ε * E) ≤ s * (U ^ ℓ₁ * Y) := mul_le_mul_of_nonneg_left (by linarith) hs0
    rw [hK₁, hA₁, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    linarith
  have dP : ∀ z, DifferentiableAt ℝ P z := profile_harmPoly_diff _ _
  have cP : Continuous P := (profile_harmPoly_smooth _ _).continuous
  -- the coefficients
  have hco : Real.sqrt (coefSq J c) ≤ 2 * Real.exp 1 * (K₁ + s * E) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e1 : P = fun z => F z + -(F z - P z) := by funext z; ring
    have hn : planeH1 1 (fun z => -(F z - P z)) = planeH1 1 (fun z => F z - P z) := by
      have h6 := profile_planeH1_smul (-1) (A := fun z => F z - P z)
        (hF.ae_diff.mono fun z hz => hz.sub (dP z))
      simpa using h6
    have h6 : planeH1 1 P ≤ ENNReal.ofReal (2 * (s * E) ^ 2 + 2 * K₁ ^ 2) := by
      rw [profile_two_mul (sq_nonneg _) (sq_nonneg _)]
      conv_lhs => rw [e1]
      refine (profile_planeH1_add (B := fun z => -(F z - P z)) hF.cont hF.ae_diff
        (hF.ae_diff.mono fun z hz => (hz.sub (dP z)).neg)).trans ?_
      rw [hn]
      exact add_le_add (mul_le_mul_right hFH _) (mul_le_mul_right d1 _)
    have h7 := (profile_coef_le J c).trans (mul_le_mul_right h6 _)
    rw [← ENNReal.ofReal_mul (Real.exp_pos 2).le] at h7
    have h8 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h7
    refine h8.trans ?_
    have e2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [e2, mul_pow, mul_pow]
    have := mul_le_mul_of_nonneg_left (profile_sq_two hK₁0 (mul_nonneg hs0 hE0))
      (sq_nonneg (Real.exp 1))
    linarith
  -- the samples
  have hJU (ℓ : ℝ) (hℓ : 0 ≤ ℓ) : (1 + (J : ℝ)) ^ ℓ ≤ 101 ^ ℓ * U ^ ℓ := by
    rw [← Real.mul_rpow (by norm_num) hU0.le]
    refine Real.rpow_le_rpow (by positivity) ?_ hℓ
    have := Nat.floor_le (by positivity : 0 ≤ 100 * U)
    rw [← hJ] at this
    linarith
  have hUmul : U ^ (ℓ₁ + ℓ₂ + ℓ₃) = U ^ ℓ₁ * U ^ ℓ₂ * U ^ ℓ₃ := by
    rw [Real.rpow_add hU0, Real.rpow_add hU0]
  have hu1 := hUp _ hℓ₁
  have hu2 := hUp _ hℓ₂
  have hu3 := hUp _ hℓ₃
  set K₂ := A₂ * (U ^ ℓ₁ * U ^ ℓ₂ * Y) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  have d2 : planeH1 1 (fun z => P z - interp δ (fun n => P (latPt δ n)) z) ≤
      ENNReal.ofReal (K₂ ^ 2) := by
    refine (h₂ δ J c hδ hδ1).trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (by positivity) ?_ 2))
    have q1 : δ * Real.sqrt (coefSq J c) ≤ 2 * Real.exp 1 * ((A₁ + s) * (U ^ ℓ₁ * Y)) := by
      refine (mul_le_mul_of_nonneg_left hco hδ.le).trans ?_
      have q2 : δ * K₁ ≤ K₁ := mul_le_of_le_one_left hK₁0 hδ1
      have q3 : s * (δ * E) ≤ s * (U ^ ℓ₁ * Y) := mul_le_mul_of_nonneg_left (by linarith) hs0
      calc _ = 2 * Real.exp 1 * (δ * K₁ + s * (δ * E)) := by ring
        _ ≤ 2 * Real.exp 1 * (K₁ + s * (U ^ ℓ₁ * Y)) :=
            mul_le_mul_of_nonneg_left (add_le_add q2 q3) (by positivity)
        _ = _ := by rw [hK₁]; ring
    calc C₂ * δ * (1 + (J : ℝ)) ^ ℓ₂ * Real.sqrt (coefSq J c) =
          C₂ * (1 + (J : ℝ)) ^ ℓ₂ * (δ * Real.sqrt (coefSq J c)) := by ring
      _ ≤ C₂ * (101 ^ ℓ₂ * U ^ ℓ₂) * (2 * Real.exp 1 * ((A₁ + s) * (U ^ ℓ₁ * Y))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hJU _ hℓ₂) hC₂.le) q1 (by positivity)
            (by positivity)
      _ = _ := by rw [hK₂, hA₂]; ring
  have hsmall : C₃ * δ * (1 + (J : ℝ)) ^ ℓ₃ ≤ 1 := by
    refine le_trans ?_ hsm
    have q1 : U ^ ℓ₃ ≤ U ^ (ℓ₁ + ℓ₂ + ℓ₃) := Real.rpow_le_rpow_of_exponent_le hU (by linarith)
    calc _ ≤ C₃ * δ * (101 ^ ℓ₃ * U ^ ℓ₃) := mul_le_mul_of_nonneg_left (hJU _ hℓ₃) (by positivity)
      _ ≤ C₃ * δ * (101 ^ ℓ₃ * U ^ (ℓ₁ + ℓ₂ + ℓ₃)) := by gcongr
      _ = C₃ * 101 ^ ℓ₃ * U ^ (ℓ₁ + ℓ₂ + ℓ₃) * δ := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hδ.le
          exact le_add_of_nonneg_right (by positivity)
  have sp := (h₃ δ J c hδ hδ1 hsmall).1
  set g : Plane → ℂ := fun n => f n - P (latPt δ n) with hg
  have sg : Summable fun n => (wgt δ n * ‖g n‖) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      (((profile_sqs δ hf).mul_left 2).add (sp.mul_left 2))
    rw [mul_pow, mul_pow, mul_pow]
    have := mul_le_mul_of_nonneg_left (profile_sq_sub (f n) (P (latPt δ n))) (sq_nonneg (wgt δ n))
    linarith
  have hIg : interp δ g = fun z => (F z - P z) + (P z - interp δ (fun n => P (latPt δ n)) z) := by
    funext z
    have h6 := profile_interp_add δ g (fun n => P (latPt δ n)) z
    have h7 : (fun n => g n + P (latPt δ n)) = f := by funext n; simp only [hg]; ring
    rw [h7] at h6
    rw [hFd, h6]
    ring
  have d3 : planeH1 1 (interp δ g) ≤ ENNReal.ofReal (2 * K₁ ^ 2 + 2 * K₂ ^ 2) := by
    rw [hIg, profile_two_mul (sq_nonneg _) (sq_nonneg _)]
    refine (profile_planeH1_add (A := fun z => F z - P z)
      (B := fun z => P z - interp δ (fun n => P (latPt δ n)) z) (hF.cont.sub cP)
      (hF.ae_diff.mono fun z hz => hz.sub (dP z))
      ((profile_box_ae hδ hδ2 _).mono fun z hz => (dP z).sub hz)).trans ?_
    exact add_le_add (mul_le_mul_right d1 _) (mul_le_mul_right d2 _)
  have d4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((h₅ δ hδ hδ2 g sg).trans d3)
  refine ⟨c, fun he => hodd ((interp_node hδ f).2.1 he), ?_⟩
  have d5 : Real.sqrt (h1Sq δ 1 0 g) ≤ K * (K₁ + K₂) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, hK, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hc₅]
    have : 0 ≤ K₁ * K₂ := by positivity
    linarith
  refine d5.trans ?_
  have g1 : K₁ ≤ A₁ * (U ^ (ℓ₁ + ℓ₂ + ℓ₃) * Y) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hY0) hA₁0.le
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  have g2 : K₂ ≤ A₂ * (U ^ (ℓ₁ + ℓ₂ + ℓ₃) * Y) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hY0) hA₂0.le
    rw [hUmul]
    exact le_mul_of_one_le_right (by positivity) hu3
  have g3 := mul_le_mul_of_nonneg_left (add_le_add g1 g2) hK0
  have g4 : 0 ≤ C₃ * 101 ^ ℓ₃ * (U ^ (ℓ₁ + ℓ₂ + ℓ₃) * Y) := by positivity
  linarith

end AndersonEdge.Chart
