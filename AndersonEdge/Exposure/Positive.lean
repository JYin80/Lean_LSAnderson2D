module

public import AndersonEdge.Exposure.Approx
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Positivity of the interpolation

The oscillation of the output densities along short rotations and the second half of (46.5)
[eq:P39].
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Exposure

/-! ### One pair -/

section Pair

open Metric Set
open scoped ContDiff

variable {S : Type} [Fintype S] [DecidableEq S]

private theorem positive_fderiv (T : (S → ℝ) →L[ℝ] ℝ) (v : S → ℝ) :
    T v = ∑ k, v k * T (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- The real part of a function holomorphic near a real point. -/
private theorem positive_re {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {I : Set ℝ} (hI : ∀ t ∈ I, (t : ℂ) ∈ U) : ContDiffOn ℝ ∞ (fun s : ℝ => (f s).re) I ∧
      ∀ t ∈ I, HasDerivAt (fun s : ℝ => (f s).re) (deriv f t).re t := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : ContDiffAt ℂ ∞ f (t : ℂ) := ((hf.analyticOnNhd hU) t (hI t ht)).contDiffAt
    exact (Complex.reCLM.contDiff.contDiffAt.comp t ((h1.restrict_scalars ℝ).comp t
      Complex.ofRealCLM.contDiff.contDiffAt)).contDiffWithinAt
  · exact ((hf.differentiableAt (hU.mem_nhds (hI t ht))).hasDerivAt).real_of_complex

omit [DecidableEq S] in
/-- Cauchy's bound for a curve in `ℂ^S`, in the Euclidean length. -/
private theorem positive_cauchy {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : |θ| ≤ ρ / 2) {E : ℂ → S → ℂ}
    (hE : DifferentiableOn ℂ E (ball 0 (2 * ρ)))
    (hEb : ∀ z : ℂ, ‖z‖ < 2 * ρ → Chart.vlen (E z) ≤ 2) :
    ∑ i, (deriv (fun z => E z i) θ).re ^ 2 ≤ (2 / ρ) ^ 2 := by
  have hball : closedBall (θ : ℂ) ρ ⊆ ball 0 (2 * ρ) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have h1 : ‖(θ : ℂ)‖ ≤ ρ / 2 := by rwa [Complex.norm_real]
    calc ‖z‖ = ‖(z - θ) + θ‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - θ‖ + ‖(θ : ℂ)‖ := norm_add_le _ _
      _ < 2 * ρ := by linarith
  set e : ℂ → EuclideanSpace ℂ S := fun z => WithLp.toLp 2 (E z) with he
  have hd : DifferentiableOn ℂ e (ball 0 (2 * ρ)) :=
    differentiableOn_euclidean.2 fun i => differentiableOn_pi.1 hE i
  have h1 : DiffContOnCl ℂ e (ball (θ : ℂ) ρ) :=
    DifferentiableOn.diffContOnCl (hd.mono (closure_ball_subset_closedBall.trans hball))
  have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ h1 (C := 2) fun z hz =>
    (EuclideanSpace.norm_eq _).trans_le
      (hEb z (mem_ball_zero_iff.1 (hball (sphere_subset_closedBall hz))))
  have h3 : HasDerivAt e (deriv e θ) (θ : ℂ) := (hd.differentiableAt
    (isOpen_ball.mem_nhds (hball (mem_closedBall_self hρ.le)))).hasDerivAt
  have h4 : ∀ i, deriv (fun z => E z i) θ = deriv e θ i := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℂ) i).hasFDerivAt.comp_hasDerivAt (θ : ℂ) h3).deriv
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [EuclideanSpace.norm_sq_eq] at h5
  refine (Finset.sum_le_sum fun i _ => ?_).trans h5
  rw [h4, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

omit [Fintype S] [DecidableEq S] in
private theorem positive_rot (p : (S → ℝ) × (S → ℝ)) (i : S) (t : ℝ) :
    HasDerivAt (fun s => rotPt p s i) (rotPt p (t + Real.pi / 2) i) t := by
  have h := ((Real.hasDerivAt_cos t).const_mul (p.1 i)).add
    ((Real.hasDerivAt_sin t).const_mul (p.2 i))
  simp only [rotPt]
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  exact h

/-- The change of the logarithm along the rotation of one pair is at most a polynomial term plus
the integral of the gradient paired with the rotated direction. -/
private theorem positive_pair {ρ δ b M : ℝ} (hρ : 0 < ρ) (hδ : δ ≤ ρ / 2) (hb : 0 < b) (hM : 0 ≤ M)
    {A : ℂ → ℂ} (hA : DifferentiableOn ℂ A (ball 0 (2 * ρ)))
    (hAb : ∀ z : ℂ, ‖z‖ < 2 * ρ → ‖A z‖ ≤ 2) (hAr : ∀ s : ℝ, |s| ≤ ρ → 1 / 2 ≤ (A s).re)
    {E : ℂ → S → ℂ} (hE : DifferentiableOn ℂ E (ball 0 (2 * ρ)))
    (hEb : ∀ z : ℂ, ‖z‖ < 2 * ρ → Chart.vlen (E z) ≤ 2) (p : (S → ℝ) × (S → ℝ)) {g : (S → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg0 : ∀ x, 0 ≤ g x)
    (hgM : ∀ x, ∑ i, (fderiv ℝ g x (Pi.single i 1)) ^ 2 ≤ M ^ 2 * (g x + b) ^ 2) :
    let Y : ℝ → S → ℝ := fun s i => rotPt p s i + (E s i).re
    let V : ℝ → ℝ := fun s => fderiv ℝ g (Y s) (rotPt p (s + Real.pi / 2)) / (g (Y s) + b)
    ContinuousOn Y (Icc (-δ) δ) ∧ ContinuousOn V (Icc (-δ) δ) ∧ ∀ θ, |θ| ≤ δ →
      |Real.log ((A θ).re * (g (Y θ) + b)) - Real.log ((A (0 : ℝ)).re * (g (Y 0) + b))| ≤
        ∫ s in Icc (-δ) δ, ((4 + 2 * M) / ρ + |V s|) := by
  intro Y V
  have hI : ∀ t ∈ Ioo (-ρ) ρ, ((t : ℝ) : ℂ) ∈ ball (0 : ℂ) (2 * ρ) := by
    intro t ht
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_lt.2 ht).trans (by linarith)
  obtain ⟨hAs, hAd⟩ := positive_re isOpen_ball hA hI
  have hEi := fun i => positive_re isOpen_ball (differentiableOn_pi.1 hE i) hI
  have hIc : Icc (-δ) δ ⊆ Ioo (-ρ) ρ := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hYs : ContDiffOn ℝ ∞ Y (Ioo (-ρ) ρ) := contDiffOn_pi.2 fun i => by
    refine ContDiffOn.add (ContDiff.contDiffOn ?_) (hEi i).1
    unfold rotPt; fun_prop
  have hGp : ∀ x, 0 < g x + b := fun x => by linarith [hg0 x]
  have hrc : Continuous fun s : ℝ => rotPt p (s + Real.pi / 2) := by unfold rotPt; fun_prop
  have hYc : ContinuousOn Y (Icc (-δ) δ) := hYs.continuousOn.mono hIc
  have hVc : ContinuousOn V (Icc (-δ) δ) := by
    have h1 : ContinuousOn (fun s => fderiv ℝ g (Y s)) (Icc (-δ) δ) :=
      (hg.continuous_fderiv (by simp)).comp_continuousOn hYc
    exact (h1.clm_apply hrc.continuousOn).div
      ((hg.continuous.comp_continuousOn hYc).add continuousOn_const) fun s _ => (hGp _).ne'
  refine ⟨hYc, hVc, fun θ hθ => ?_⟩
  set H : ℝ → ℝ := fun s => (A s).re * (g (Y s) + b) with hH
  have hAp : ∀ s ∈ Ioo (-ρ) ρ, 0 < (A s).re := fun s hs => by linarith [hAr s (abs_lt.2 hs).le]
  have hHp : ∀ s ∈ Ioo (-ρ) ρ, 0 < H s := fun s hs => mul_pos (hAp s hs) (hGp _)
  set Φ : ℝ → ℝ := fun s => Real.log (H s) with hΦ
  have hΦs : ContDiffOn ℝ ∞ Φ (Ioo (-ρ) ρ) :=
    ((hAs.mul ((hg.comp_contDiffOn hYs).add contDiffOn_const))).log fun s hs => (hHp s hs).ne'
  have hΦc : ContinuousOn (deriv Φ) (Icc (-δ) δ) :=
    (hΦs.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).mono hIc
  have hΦd : ∀ s ∈ Icc (-δ) δ, HasDerivAt Φ (deriv Φ s) s := fun s hs =>
    ((hΦs.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds (hIc hs))).hasDerivAt
  have hbd : ∀ s ∈ Icc (-δ) δ, |deriv Φ s| ≤ (4 + 2 * M) / ρ + |V s| := by
    intro s hs
    have hs' := hIc hs
    set W : S → ℝ := fun i => (deriv (fun z => E z i) s).re with hW
    have hYd : HasDerivAt Y (rotPt p (s + Real.pi / 2) + W) s :=
      hasDerivAt_pi.2 fun i => (positive_rot p i s).add ((hEi i).2 s hs')
    have hgd := ((hg.differentiable (by simp)) (Y s)).hasFDerivAt.comp_hasDerivAt s hYd
    have h1 := ((hAd s hs').mul (hgd.add_const b)).log (hHp s hs').ne'
    have h2 : deriv Φ s =
        (deriv A s).re / (A s).re + (V s + fderiv ℝ g (Y s) W / (g (Y s) + b)) := by
      refine h1.deriv.trans ?_
      rw [map_add]
      have a1 := (hAp s hs').ne'
      have a2 := (hGp (Y s)).ne'
      simp only [Function.comp_apply, Pi.mul_apply, V]
      field_simp
    have hsθ : |s| ≤ ρ / 2 := (abs_le.2 hs).trans hδ
    have h3 : |(deriv A s).re / (A s).re| ≤ 4 / ρ := by
      have hball : closedBall (s : ℂ) ρ ⊆ ball 0 (2 * ρ) := by
        intro z hz
        rw [mem_closedBall, dist_eq_norm] at hz
        rw [mem_ball_zero_iff]
        have h1 : ‖(s : ℂ)‖ ≤ ρ / 2 := by rwa [Complex.norm_real]
        calc ‖z‖ = ‖(z - s) + s‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - s‖ + ‖(s : ℂ)‖ := norm_add_le _ _
          _ < 2 * ρ := by linarith
      have a1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
        (DifferentiableOn.diffContOnCl (hA.mono (closure_ball_subset_closedBall.trans hball)))
        (C := 2) fun z hz => hAb z (mem_ball_zero_iff.1 (hball (sphere_subset_closedBall hz)))
      have a2 := (Complex.abs_re_le_norm _).trans a1
      have a3 := hAr s (by linarith)
      rw [abs_div, abs_of_pos (hAp s hs'), div_le_iff₀ (hAp s hs')]
      refine a2.trans ?_
      have : 2 / ρ = 4 / ρ * (1 / 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left a3 (by positivity)
    have h4 : |fderiv ℝ g (Y s) W / (g (Y s) + b)| ≤ 2 * M / ρ := by
      rw [abs_div, abs_of_pos (hGp _), div_le_iff₀ (hGp _), positive_fderiv]
      refine abs_le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (hGp _).le)
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      refine (mul_le_mul (positive_cauchy hρ hsθ hE hEb) (hgM (Y s))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_
      ring
    rw [h2]
    calc _ ≤ |(deriv A s).re / (A s).re| + (|V s| + |fderiv ℝ g (Y s) W / (g (Y s) + b)|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ 4 / ρ + (|V s| + 2 * M / ρ) := add_le_add h3 (add_le_add le_rfl h4)
      _ = _ := by ring
  have hθI := abs_le.1 hθ
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hθ
  have hsub : uIcc 0 θ ⊆ Icc (-δ) δ := uIcc_subset_Icc ⟨by linarith, hδ0⟩ hθI
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := θ) (f := Φ)
    (fun x hx => hΦd x (hsub hx)) (hΦc.mono hsub).intervalIntegrable
  have hint : IntegrableOn (fun s => (4 + 2 * M) / ρ + |V s|) (Icc (-δ) δ) :=
    (continuousOn_const.add hVc.abs).integrableOn_compact isCompact_Icc
  change |Φ θ - Φ 0| ≤ _
  rw [← hftc, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have hsub' : uIoc 0 θ ⊆ Icc (-δ) δ := uIoc_subset_uIcc.trans hsub
  refine (setIntegral_mono_on ((hΦc.norm.integrableOn_compact isCompact_Icc).mono_set hsub')
    (hint.mono_set hsub') measurableSet_uIoc fun s hs => hbd s (hsub' hs)).trans ?_
  exact setIntegral_mono_set hint (Filter.Eventually.of_forall fun s =>
    add_nonneg (by positivity) (abs_nonneg _)) (Filter.Eventually.of_forall hsub')

end Pair

/-! ### The mass of the exceptional pairs -/

section Tail

open Set ProbabilityTheory Filter
open scoped ENNReal

variable {S : Type} [Fintype S]

private theorem positive_prob : IsProbabilityMeasure (stdGauss S) := by
  unfold stdGauss; infer_instance

attribute [local instance] positive_prob

/-- The exponential moment of the absolute value of a normal variable. -/
private theorem positive_exp (a : S → ℝ) {K : ℝ} (hK : ∑ i, a i ^ 2 ≤ K ^ 2) (c : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (c * |∑ i, y i * a i|)) ∂stdGauss S ≤
      ENNReal.ofReal (2 * Real.exp (c ^ 2 * K ^ 2 / 2)) := by
  have h1 : ∀ d : ℝ, d ^ 2 = c ^ 2 → Integrable (fun y : S → ℝ => Real.exp (d * ∑ i, y i * a i))
      (stdGauss S) ∧ ∫ y, Real.exp (d * ∑ i, y i * a i) ∂stdGauss S ≤
        Real.exp (c ^ 2 * K ^ 2 / 2) := by
    intro d hd
    have e : (fun y : S → ℝ => Real.exp (d * ∑ i, y i * a i)) =
        fun y => ∏ i, Real.exp ((d * a i) * y i) := by
      funext y
      rw [← Real.exp_sum, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
    rw [e]
    refine ⟨Integrable.fintype_prod (f := fun i (x : ℝ) => Real.exp ((d * a i) * x)) fun i =>
      integrable_exp_mul_gaussianReal _, ?_⟩
    rw [stdGauss, integral_fintype_prod_eq_prod (fun i (x : ℝ) => Real.exp ((d * a i) * x))]
    have h2 : ∀ t : ℝ, ∫ x, Real.exp (t * x) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
      intro t
      have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
      simpa [mgf] using this
    simp_rw [h2]
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    rw [← Finset.sum_div]
    simp_rw [mul_pow, hd]
    rw [← Finset.mul_sum]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK (sq_nonneg _)) zero_le_two
  obtain ⟨i1, b1⟩ := h1 c rfl
  obtain ⟨i2, b2⟩ := h1 (-c) (by ring)
  have h3 : ∀ y : S → ℝ, Real.exp (c * |∑ i, y i * a i|) ≤
      Real.exp (c * ∑ i, y i * a i) + Real.exp (-c * ∑ i, y i * a i) := by
    intro y
    rcases abs_choice (∑ i, y i * a i) with h | h <;> rw [h]
    · linarith [Real.exp_pos (-c * ∑ i, y i * a i)]
    · rw [mul_neg, ← neg_mul]
      linarith [Real.exp_pos (c * ∑ i, y i * a i)]
  refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (h3 y)).trans ?_
  refine (ofReal_integral_eq_lintegral_ofReal (i1.add i2)
    (Eventually.of_forall fun _ => (add_pos (Real.exp_pos _) (Real.exp_pos _)).le)).symm.trans_le ?_
  refine ENNReal.ofReal_le_ofReal ?_
  refine (integral_add i1 i2).trans_le ?_
  linarith

/-- Tonelli and Markov for the average over the angles, under the pair domination. -/
private theorem positive_markov {B : Set ((S → ℝ) × (S → ℝ))} (hB : MeasurableSet B) {δ : ℝ}
    (hδ : 0 ≤ δ) {Y : (S → ℝ) × (S → ℝ) → ℝ → S → ℝ} (hY : ∀ s, Measurable fun p => Y p s)
    (hYc : ∀ p ∈ B, ContinuousOn (Y p) (Icc (-δ) δ)) {Ψ : (S → ℝ) × (S → ℝ) → ℝ≥0∞}
    (hΨ : Measurable Ψ) {K : ℝ≥0∞} (hK : ∀ y, ∫⁻ v, Ψ (y, v) ∂stdGauss S ≤ K)
    (hdom : ∀ s ∈ Icc (-δ) δ, (((stdGauss S).prod (stdGauss S)).restrict B).map
      (fun p => (Y p s, rotPt p (s + Real.pi / 2))) ≤ (2 : ℝ≥0∞) • (stdGauss S).prod (stdGauss S))
    (T : ℝ≥0∞) :
    T * ((stdGauss S).prod (stdGauss S)) {p | p ∈ B ∧
        T ≤ ∫⁻ s in Icc (-δ) δ, Ψ (Y p s, rotPt p (s + Real.pi / 2))} ≤
      2 * K * ENNReal.ofReal (2 * δ) := by
  classical
  set μ := (stdGauss S).prod (stdGauss S) with hμ
  have hδ' : -δ ≤ δ := by linarith
  let Z : ℝ → (S → ℝ) × (S → ℝ) → S → ℝ := fun s => B.indicator fun p => Y p (projIcc _ _ hδ' s)
  have hZm : Measurable (Function.uncurry Z) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun p => ?_) fun s =>
      (hY _).indicator hB
    by_cases hp : p ∈ B
    · have : (fun s => Z s p) = (Icc (-δ) δ).domRestrict (Y p) ∘ projIcc _ _ hδ' := by
        funext s; exact indicator_of_mem hp _
      rw [this]
      exact (continuousOn_iff_continuous_domRestrict.1 (hYc p hp)).comp continuous_projIcc
    · have : (fun s => Z s p) = fun _ => 0 := by
        funext s; exact indicator_of_notMem hp _
      rw [this]; exact continuous_const
  have hZe : ∀ p ∈ B, ∀ s ∈ Icc (-δ) δ, Z s p = Y p s := fun p hp s hs => by
    change B.indicator _ p = _
    rw [indicator_of_mem hp, projIcc_of_mem hδ' hs]
  have hrm : Measurable fun q : ((S → ℝ) × (S → ℝ)) × ℝ => rotPt q.1 (q.2 + Real.pi / 2) := by
    unfold rotPt; fun_prop
  have hG : Measurable fun q : ((S → ℝ) × (S → ℝ)) × ℝ =>
      Ψ (Z q.2 q.1, rotPt q.1 (q.2 + Real.pi / 2)) :=
    hΨ.comp ((hZm.comp measurable_swap).prodMk hrm)
  let G : (S → ℝ) × (S → ℝ) → ℝ≥0∞ := fun p =>
    ∫⁻ s in Icc (-δ) δ, Ψ (Z s p, rotPt p (s + Real.pi / 2))
  have hGm : Measurable G := hG.lintegral_prod_right'
  have h1 : {p | p ∈ B ∧ T ≤ ∫⁻ s in Icc (-δ) δ, Ψ (Y p s, rotPt p (s + Real.pi / 2))} =
      {p | T ≤ G p} ∩ B := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, and_comm]
    refine and_congr_right fun hp => ?_
    rw [setLIntegral_congr_fun measurableSet_Icc fun s hs => by rw [← hZe p hp s hs]]
  rw [h1, ← Measure.restrict_apply (measurableSet_le measurable_const hGm)]
  refine (mul_meas_ge_le_lintegral hGm T).trans ?_
  change ∫⁻ p in B, (∫⁻ s in Icc (-δ) δ, Ψ (Z s p, rotPt p (s + Real.pi / 2))) ∂μ ≤ _
  rw [lintegral_lintegral_swap hG.aemeasurable]
  refine (setLIntegral_mono' measurableSet_Icc (g := fun _ => 2 * K) fun s hs => ?_).trans_eq ?_
  · have hm : Measurable fun p => (Y p s, rotPt p (s + Real.pi / 2)) :=
      (hY s).prodMk (by unfold rotPt; fun_prop)
    calc ∫⁻ p in B, Ψ (Z s p, rotPt p (s + Real.pi / 2)) ∂μ
        = ∫⁻ p in B, Ψ (Y p s, rotPt p (s + Real.pi / 2)) ∂μ :=
          setLIntegral_congr_fun hB fun p hp => by rw [← hZe p hp s hs]
      _ = ∫⁻ z, Ψ z ∂(μ.restrict B).map fun p => (Y p s, rotPt p (s + Real.pi / 2)) :=
          (lintegral_map hΨ hm).symm
      _ ≤ ∫⁻ z, Ψ z ∂((2 : ℝ≥0∞) • μ) := lintegral_mono' (hdom s hs) le_rfl
      _ = 2 * ∫⁻ y, ∫⁻ v, Ψ (y, v) ∂stdGauss S ∂stdGauss S := by
          rw [lintegral_smul_measure, hμ, lintegral_prod _ hΨ.aemeasurable, smul_eq_mul]
      _ ≤ 2 * K := by
          refine mul_le_mul_right ((lintegral_mono fun y => hK y).trans_eq ?_) _
          simp
  · rw [setLIntegral_const, Real.volume_Icc]
    congr 2; ring

/-- A large integral forces a large exponential integral, by the tangent of the exponential. -/
private theorem positive_tangent {δ a c m : ℝ} (hδ : 0 ≤ δ) (hc : 0 < c) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc (-δ) δ)) (h : 2 * δ * (a + m) < ∫ s in Icc (-δ) δ, (a + |V s|)) :
    ENNReal.ofReal (2 * δ * Real.exp (c * m)) ≤
      ∫⁻ s in Icc (-δ) δ, ENNReal.ofReal (Real.exp (c * |V s|)) := by
  have hi : ∀ {W : ℝ → ℝ}, ContinuousOn W (Icc (-δ) δ) → IntegrableOn W (Icc (-δ) δ) :=
    fun hW => hW.integrableOn_compact isCompact_Icc
  have hvol : (volume : Measure ℝ).real (Icc (-δ) δ) = 2 * δ := by
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have hexp : ContinuousOn (fun s => Real.exp (c * |V s|)) (Icc (-δ) δ) :=
    (continuousOn_const.mul hV.abs).rexp
  rw [← ofReal_integral_eq_lintegral_ofReal (hi hexp)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∫ s in Icc (-δ) δ, (Real.exp (c * m) * (1 - c * (a + m)) +
      Real.exp (c * m) * c * (a + |V s|)) ≤ ∫ s in Icc (-δ) δ, Real.exp (c * |V s|) := by
    refine setIntegral_mono_on (hi (continuousOn_const.add
      (continuousOn_const.mul (continuousOn_const.add hV.abs)))) (hi hexp) measurableSet_Icc
        fun s _ => ?_
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c * |V s| - c * m))
      (Real.exp_pos (c * m)).le
    rw [← Real.exp_add, add_sub_cancel] at h2
    refine le_trans (le_of_eq ?_) h2
    ring
  refine le_trans ?_ h1
  have i1 : IntegrableOn (fun _ : ℝ => Real.exp (c * m) * (1 - c * (a + m))) (Icc (-δ) δ) :=
    hi continuousOn_const
  have i2 : IntegrableOn (fun s => Real.exp (c * m) * c * (a + |V s|)) (Icc (-δ) δ) :=
    hi (continuousOn_const.mul (continuousOn_const.add hV.abs))
  have e2 : ∫ s in Icc (-δ) δ, Real.exp (c * m) * c * (a + |V s|) = _ := integral_const_mul _ _
  rw [integral_add i1 i2, e2, setIntegral_const, hvol, smul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_left h.le (mul_pos (Real.exp_pos (c * m)) hc).le
  nlinarith

end Tail

/-! ### The oscillation bound -/

section Osc

open Metric Set ProbabilityTheory
open scoped ENNReal ContDiff

attribute [local instance] positive_prob

private theorem positive_scale {S : Type} [Fintype S] {f : (S → ℝ) → ℝ}
    {Λ₀ r : ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ Λ₀) (hΛ : 0 < Λ₀) (hr : 0 ≤ r) (x : S → ℝ) :
    semi r f x = Λ₀ * semi r (fun y => f y / Λ₀) x := by
  classical
  have hb' : ∀ x, |f x / Λ₀| ≤ 1 := fun x => by
    rw [abs_div, abs_of_pos hΛ, div_le_one hΛ]; exact hb x
  rw [semi_rotation hf hb hr, semi_rotation (hf.div_const _) hb' hr, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  field_simp

/-- The constants of the oscillation bound. -/
private theorem positive_const {C₁ k u Z δ : ℝ} (hC₁ : 0 < C₁) (hk : 0 ≤ k) (hu : 2 ≤ u)
    (hZ : 1 ≤ 2 * Z) (hδ : 0 ≤ δ) :
    2 * δ * ((4 + 2 * (k * Z)) / (u ^ (-C₁) / 100) + 2 * u * (k * Z)) ≤
      u ^ (C₁ + 1 + 2 * (1600 + 404 * k)) * Z * δ := by
  have hu0 : 0 < u := by linarith
  set K := 1600 + 404 * k with hK
  have hK0 : 0 ≤ K := by positivity
  have h1 : K ≤ u ^ (2 * K) := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log u := by
      have := Real.one_sub_inv_le_log_of_pos hu0
      have h3 : u⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hu
      linarith
    rw [Real.rpow_def_of_pos hu0]
    have h3 := Real.add_one_le_exp (Real.log u * (2 * K))
    nlinarith
  have hq : 1 ≤ u ^ C₁ := Real.one_le_rpow (by linarith) hC₁.le
  set q := u ^ C₁ with hqd
  have e : u ^ (C₁ + 1 + 2 * K) = q * u * u ^ (2 * K) := by
    rw [Real.rpow_add hu0, Real.rpow_add hu0, Real.rpow_one]
  rw [e, Real.rpow_neg hu0.le, ← hqd]
  have e2 : (4 + 2 * (k * Z)) / (q⁻¹ / 100) = (400 + 200 * (k * Z)) * q := by
    field_simp; ring
  rw [e2]
  have hZ0 : 0 ≤ Z := by linarith
  have hqu : 0 ≤ q * u := by positivity
  have hkZ : 0 ≤ k * Z := by positivity
  have a1 : q ≤ q * u := by nlinarith
  have a2 : u ≤ q * u := by nlinarith
  have a3 : 2 * ((400 + 200 * (k * Z)) * q + 2 * u * (k * Z)) ≤ q * u * (K * Z) := by
    have b1 : (400 + 200 * (k * Z)) * q ≤ (400 + 200 * (k * Z)) * (q * u) :=
      mul_le_mul_of_nonneg_left a1 (by positivity)
    have b2 : (k * Z) * u ≤ (k * Z) * (q * u) := mul_le_mul_of_nonneg_left a2 hkZ
    have b3 : 800 * (q * u) ≤ 800 * (q * u) * (2 * Z) :=
      le_mul_of_one_le_right (by positivity) hZ
    rw [hK]
    nlinarith
  calc _ = 2 * ((400 + 200 * (k * Z)) * q + 2 * u * (k * Z)) * δ := by ring
    _ ≤ q * u * (K * Z) * δ := mul_le_mul_of_nonneg_right a3 hδ
    _ = q * u * K * Z * δ := by ring
    _ ≤ q * u * u ^ (2 * K) * Z * δ := by gcongr

end Osc

section Main

open scoped ContDiff ENNReal

/-- The oscillation bound of §46.3 [sub:exposure-3]. The floor `b₀` is added to the normalized
density: along the rotations with `|θ| ≤ δ` the logarithm of the output density changes by at most
`u^C √(log (2/b₀)/r) δ`, outside pairs of mass `e^{-u²}`. -/
theorem circle_oscillation (C₁ : ℝ) (hC₁ : 0 < C₁) : ∃ C u₀ : ℝ, 0 < C ∧ ∀ (S : Type) [Fintype S]
    [DecidableEq S] (L : Type) [MeasurableSpace L] (u r Λ₀ b₀ δ : ℝ) (π : Measure L)
    (f F : L → (S → ℝ) → ℝ) (𝒷 : Set (L × ((S → ℝ) × (S → ℝ))))
    (Lf : L × ((S → ℝ) × (S → ℝ)) → ℂ → ℂ) (η : L × ((S → ℝ) × (S → ℝ)) → ℂ → S → ℂ), u₀ ≤ u →
    0 < r → r ≤ 1 → 0 < Λ₀ → 0 < b₀ → b₀ ≤ 1 → 0 ≤ δ → δ ≤ u ^ (-C₁) / 200 →
    IsCircle u C₁ r Λ₀ π f F 𝒷 Lf η → ∀ ℓ,
      ((stdGauss S).prod (stdGauss S)) {p | (ℓ, p) ∈ 𝒷 ∧ ∃ θ : ℝ, |θ| ≤ δ ∧
        u ^ C * Real.sqrt (Real.log (2 / b₀) / r) * δ <
          |Real.log (F ℓ (rotPt p θ) / Λ₀ + b₀ * (Lf (ℓ, p) θ).re) -
            Real.log (F ℓ (rotPt p 0) / Λ₀ + b₀ * (Lf (ℓ, p) 0).re)|} ≤
      ENNReal.ofReal (Real.exp (-u ^ 2)) := by
  obtain ⟨G, hG0, hG⟩ := semi_log_gradient
  obtain ⟨_, -, hj⟩ := semi_jet
  set k := Real.sqrt G with hk
  have hk0 : 0 < k := Real.sqrt_pos.2 hG0
  refine ⟨C₁ + 1 + 2 * (1600 + 404 * k), 2, by positivity, ?_⟩
  intro S _ _ L _ u r Λ₀ b₀ δ π f F 𝒷 Lf η hu hr hr1 hΛ hb hb1 hδ hδR h ℓ
  have hu0 : 0 < u := by linarith
  set Z := Real.sqrt (Real.log (2 / b₀) / r) with hZd
  set C := C₁ + 1 + 2 * (1600 + 404 * k) with hC
  rcases hδ.eq_or_lt with h0 | hδ0
  · refine le_of_eq_of_le (measure_mono_null (t := ∅) ?_ measure_empty) zero_le
    rintro p ⟨-, θ, hθ, hlt⟩
    rw [← h0] at hθ hlt
    rw [abs_nonpos_iff.1 hθ] at hlt
    simp at hlt
  have hlog : 1 / 4 ≤ Real.log (2 / b₀) / r := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log (2 / b₀) := by
      have h3 : (2 : ℝ) ≤ 2 / b₀ := by rw [le_div_iff₀ hb]; linarith
      have h4 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 2 / b₀)
      have h5 : (2 / b₀)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos h3
      linarith
    rw [le_div_iff₀ hr]; linarith
  have hZ : 1 ≤ 2 * Z := by
    have : 1 / 2 ≤ Z := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  have hZ2 : Z ^ 2 = Real.log (2 / b₀) / r := Real.sq_sqrt (by linarith)
  set M := k * Z with hM
  have hM0 : 0 < M := mul_pos hk0 (by linarith)
  set ρ := u ^ (-C₁) / 100 with hρ
  have hρ0 : 0 < ρ := div_pos (Real.rpow_pos_of_pos hu0 _) (by norm_num)
  have hρ2 : u ^ (-C₁) / 50 = 2 * ρ := by rw [hρ]; ring
  have hδρ : δ ≤ ρ / 2 := by rw [hρ]; linarith
  -- the normalized density
  have hfm : Measurable (f ℓ) := h.meas_dens.comp measurable_prodMk_left
  have hfB : ∀ x, |f ℓ x| ≤ Λ₀ := fun x => by
    rw [abs_of_nonneg (h.dens_le _ x).1]; exact (h.dens_le _ x).2
  set q : (S → ℝ) → ℝ := fun x => f ℓ x / Λ₀ with hq
  have hqm : Measurable q := hfm.div_const _
  have hq01 : ∀ x, 0 ≤ q x ∧ q x ≤ 1 := fun x =>
    ⟨div_nonneg (h.dens_le ℓ x).1 hΛ.le, (div_le_one hΛ).2 (h.dens_le ℓ x).2⟩
  have hqB : ∀ x, |q x| ≤ 1 := fun x => by rw [abs_of_nonneg (hq01 x).1]; exact (hq01 x).2
  set g := semi r q with hg
  have hgs : ContDiff ℝ ∞ g := (hj S r 1 q hr hr1 hqm hqB).1
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    rw [hg, semi_rotation hqm hqB hr.le]
    exact integral_nonneg fun y => div_nonneg (add_nonneg (hq01 _).1 (hq01 _).1) zero_le_two
  have hgM : ∀ x, ∑ i, (fderiv ℝ g x (Pi.single i 1)) ^ 2 ≤ M ^ 2 * (g x + b₀) ^ 2 := fun x => by
    refine (hG S r b₀ q hr hr1 hb hb1 hqm hq01 x).trans_eq ?_
    rw [hM, mul_pow, hZ2, hk, Real.sq_sqrt hG0.le, ← mul_div_assoc]
  let Y : (S → ℝ) × (S → ℝ) → ℝ → S → ℝ := fun p s i => rotPt p s i + (η (ℓ, p) s i).re
  let V : (S → ℝ) × (S → ℝ) → ℝ → ℝ := fun p s =>
    fderiv ℝ g (Y p s) (rotPt p (s + Real.pi / 2)) / (g (Y p s) + b₀)
  have hrep : ∀ p, (ℓ, p) ∈ 𝒷 → ∀ s : ℝ, |s| ≤ δ →
      F ℓ (rotPt p s) / Λ₀ + b₀ * (Lf (ℓ, p) s).re = (Lf (ℓ, p) s).re * (g (Y p s) + b₀) := by
    intro p hp s hs
    have h1 := h.rep (ℓ, p) hp s (by linarith)
    simp only at h1
    rw [h1, positive_scale hfm hfB hΛ hr.le]
    change (Lf (ℓ, p) s).re * (Λ₀ * g (Y p s)) / Λ₀ + _ = _
    field_simp
  have hpair := fun p (hp : (ℓ, p) ∈ 𝒷) => positive_pair hρ0 hδρ hb hM0.le
    (hρ2 ▸ (h.hol _ hp).1) (hρ2 ▸ fun z hz => (h.bound _ hp z hz).1)
    (fun s hs => (h.real _ hp s hs).2.1) (hρ2 ▸ (h.hol _ hp).2)
    (hρ2 ▸ fun z hz => (h.bound _ hp z hz).2) p hgs hg0 hgM
  -- the exponential of the gradient paired with a direction
  set c := 2 * u / M with hc
  have hc0 : 0 < c := by positivity
  let Ψ : (S → ℝ) × (S → ℝ) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp (c * |fderiv ℝ g z.1 z.2 / (g z.1 + b₀)|))
  have hΨ : Measurable Ψ := by
    have h1 : Continuous fun z : (S → ℝ) × (S → ℝ) => fderiv ℝ g z.1 z.2 :=
      ((hgs.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
    have h2 : Measurable fun z : (S → ℝ) × (S → ℝ) => g z.1 + b₀ :=
      ((hgs.continuous.comp continuous_fst).add continuous_const).measurable
    exact (((continuous_abs.measurable.comp (h1.measurable.div h2)).const_mul c).exp).ennreal_ofReal
  have hΨK : ∀ y, ∫⁻ v, Ψ (y, v) ∂stdGauss S ≤ ENNReal.ofReal (2 * Real.exp (2 * u ^ 2)) := by
    intro y
    have hy : 0 < g y + b₀ := by linarith [hg0 y]
    have h1 := positive_exp (fun i => fderiv ℝ g y (Pi.single i 1) / (g y + b₀)) (K := M) (by
      simp_rw [div_pow]
      rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
      exact hgM y) c
    have e : c ^ 2 * M ^ 2 / 2 = 2 * u ^ 2 := by rw [hc]; field_simp
    rw [e] at h1
    refine le_of_eq_of_le (lintegral_congr fun v => ?_) h1
    change ENNReal.ofReal (Real.exp (c * |fderiv ℝ g y v / (g y + b₀)|)) = _
    rw [positive_fderiv, Finset.sum_div]
    simp_rw [mul_div_assoc]
  have hmk := positive_markov (S := S) (B := {p | (ℓ, p) ∈ 𝒷})
    (measurable_prodMk_left h.meas_set) hδ (Y := Y) (fun s => ?_) (fun p hp => (hpair p hp).1)
    hΨ hΨK (fun s hs => h.dominated s (by have := abs_le.2 hs; linarith) ℓ)
    (ENNReal.ofReal (2 * δ * Real.exp (4 * u ^ 2)))
  swap
  · refine measurable_pi_iff.2 fun i => ?_
    have h1 : Measurable fun p : (S → ℝ) × (S → ℝ) => rotPt p s i := by unfold rotPt; fun_prop
    exact h1.add (Complex.measurable_re.comp ((measurable_pi_apply i).comp
      ((h.meas_coeff s).2.comp measurable_prodMk_left)))
  have hsub : {p | (ℓ, p) ∈ 𝒷 ∧ ∃ θ : ℝ, |θ| ≤ δ ∧ u ^ C * Z * δ <
        |Real.log (F ℓ (rotPt p θ) / Λ₀ + b₀ * (Lf (ℓ, p) θ).re) -
          Real.log (F ℓ (rotPt p 0) / Λ₀ + b₀ * (Lf (ℓ, p) 0).re)|} ⊆
      {p | p ∈ {p | (ℓ, p) ∈ 𝒷} ∧ ENNReal.ofReal (2 * δ * Real.exp (4 * u ^ 2)) ≤
        ∫⁻ s in Set.Icc (-δ) δ, Ψ (Y p s, rotPt p (s + Real.pi / 2))} := by
    rintro p ⟨hp, θ, hθ, hlt⟩
    refine ⟨hp, ?_⟩
    obtain ⟨-, hVc, hle⟩ := hpair p hp
    have h0 := hrep p hp 0 (by rwa [abs_zero])
    rw [Complex.ofReal_zero] at h0
    have h1 := hle θ hθ
    rw [Complex.ofReal_zero, ← h0, ← hrep p hp θ hθ] at h1
    have h2 := (positive_const hC₁ hk0.le hu hZ hδ).trans_lt (hlt.trans_le h1)
    have h3 := positive_tangent hδ hc0 hVc h2
    have e : c * (2 * u * M) = 4 * u ^ 2 := by rw [hc]; field_simp; ring
    rw [← hM, e] at h3
    exact h3
  refine (measure_mono hsub).trans ?_
  have hT : ENNReal.ofReal (2 * δ * Real.exp (4 * u ^ 2)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  refine (ENNReal.mul_le_mul_iff_right hT ENNReal.ofReal_ne_top).1 (hmk.trans ?_)
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 4 * Real.exp (2 * u ^ 2) ≤ Real.exp (4 * u ^ 2) * Real.exp (-u ^ 2) := by
    have h2 : (4 : ℝ) ≤ Real.exp (u ^ 2) := by nlinarith [Real.add_one_le_exp (u ^ 2)]
    rw [← Real.exp_add, show 4 * u ^ 2 + -u ^ 2 = u ^ 2 + 2 * u ^ 2 by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * δ)
  linarith

end Main

/-! ### The exponents -/

section Scales

open Filter Topology

/-- The largest angle is at most the square root of eight times the time. -/
private theorem positive_angle {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    |Real.arccos (Real.exp (-t))| ≤ Real.sqrt (8 * T) := by
  set θ := Real.arccos (Real.exp (-t)) with hθ
  have h0 : 0 ≤ θ := Real.arccos_nonneg _
  have hπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have hc : Real.cos θ = Real.exp (-t) :=
    Real.cos_arccos (by linarith [Real.exp_pos (-t)]) (Real.exp_le_one_iff.2 (by linarith))
  have h1 := Real.cos_le_one_sub_mul_cos_sq (x := θ) (by rwa [abs_of_nonneg h0])
  rw [hc] at h1
  have h2 := Real.add_one_le_exp (-t)
  have h3 : 2 / Real.pi ^ 2 * θ ^ 2 ≤ t := by linarith
  have h4 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
  rw [abs_of_nonneg h0]
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h3
  nlinarith

/-- The angles, the oscillation and the three parts of the bound at the scales of §46. -/
private theorem positive_scales {C C' D C₁ : ℝ} (hC : 0 < C) (hC' : 1 ≤ C') (hD : 0 < D)
    (hC₁ : 0 < C₁) : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → 2 ≤ u ∧ 0 < expS u ∧ 1 ≤ expJ D u ∧
      Real.sqrt (8 * (expS u * 2 ^ expJ D u)) ≤ u ^ (-C₁) / 200 ∧
      u ^ C * Real.sqrt (Real.log (2 / Real.exp (-(10 * (D + 1) * expP u))) / expR u) *
        Real.sqrt (8 * (expS u * 2 ^ expJ D u)) ≤ 1 / (4 * C') ∧
      2 * C' * Real.exp (u ^ (0.85 : ℝ)) * Real.exp (-(10 * (D + 1) * expP u)) +
        3 * C' * Real.exp (u ^ (0.85 : ℝ)) * Real.exp (-u ^ 2) + C' * Real.exp (-u ^ 2) ≤
          Real.exp (-(2 * (D + 1) * expP u)) / 2 := by
  obtain ⟨c, u₁, hc, hsc⟩ := exposure_scales D hD
  set K := 20 * (c + 2 * C₁ + 2 * C + 1) + 10 * (D + 1) + 8 * C' + 30 with hK
  obtain ⟨u₂, hu₂⟩ := eventually_atTop.1 ((tendsto_rpow_atTop
    (by norm_num : (0 : ℝ) < 0.05)).eventually_ge_atTop K)
  refine ⟨max (max u₁ u₂) 2, fun u hu => ?_⟩
  have hu1 : u₁ ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have hu2 : u₂ ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have hu3 : 2 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  obtain ⟨hs, -, hJ, -, hsJ⟩ := hsc u hu1
  have hw := hu₂ u hu2
  set w := u ^ (0.05 : ℝ) with hwd
  have hp : ∀ (n : ℕ) (x : ℝ), x = 0.05 * n → u ^ x = w ^ n := by
    intro n x hx
    rw [hx, Real.rpow_mul_natCast hu0.le]
  have hP : expP u = w ^ 18 := hp 18 _ (by norm_num)
  have h85 : u ^ (0.85 : ℝ) = w ^ 17 := hp 17 _ (by norm_num)
  have h4 : u ^ (0.4 : ℝ) = w ^ 8 := hp 8 _ (by norm_num)
  have h2 : u ^ 2 = w ^ 40 := by
    rw [← hp 40 2 (by norm_num)]; norm_num
  have h1 : u = w ^ 20 := by
    rw [← hp 20 1 (by norm_num)]; exact (Real.rpow_one u).symm
  set ℓ := Real.log u with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by linarith)
  have hℓw : ℓ ≤ 20 * w := by
    have h := Real.log_le_rpow_div hu0.le (by norm_num : (0 : ℝ) < 0.05)
    refine h.trans_eq ?_
    rw [← hwd]; ring
  have hc1 : 0 < c + 2 * C₁ + 2 * C + 1 := by positivity
  have hw30 : 30 ≤ w := by
    have : 0 < 20 * (c + 2 * C₁ + 2 * C + 1) := by positivity
    linarith
  have hw1 : 1 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  have hwn : ∀ {m n : ℕ}, m ≤ n → w ^ m ≤ w ^ n := fun h => pow_le_pow_right₀ hw1 h
  have hn1 : ∀ n : ℕ, 1 ≤ w ^ n := fun n => one_le_pow₀ hw1
  -- the exponent `i`
  have hi : w ^ 17 ≤ expI u := by
    rw [expI, le_div_iff₀ hℓ0, hP]
    calc w ^ 17 * ℓ ≤ w ^ 17 * (20 * w) := mul_le_mul_of_nonneg_left hℓw (by positivity)
      _ = 20 * w ^ 18 := by ring
      _ ≤ 32 * w ^ 18 := by linarith [pow_pos hw0 18]
  -- the exponent of the largest time, with room for the factors of the oscillation
  have hmain : (c + 2 * C₁ + 2 * C + 1) * ℓ + w ^ 8 + 8 * C' + 15 ≤ w ^ 17 := by
    have a1 : (c + 2 * C₁ + 2 * C + 1) * ℓ ≤ (c + 2 * C₁ + 2 * C + 1) * (20 * w ^ 8) :=
      mul_le_mul_of_nonneg_left (hℓw.trans (by
        have := le_self_pow₀ hw1 (by norm_num : 8 ≠ 0); linarith)) hc1.le
    have a2 : w * w ^ 8 ≤ w ^ 17 := by
      rw [← pow_succ']; exact hwn (by norm_num)
    have a3 : K * w ^ 8 ≤ w * w ^ 8 := mul_le_mul_of_nonneg_right hw (by positivity)
    have a4 := hn1 8
    have a5 : (10 * (D + 1) + 8 * C' + 29) * 1 ≤ (10 * (D + 1) + 8 * C' + 29) * w ^ 8 :=
      mul_le_mul_of_nonneg_left a4 (by positivity)
    rw [hK] at a3
    nlinarith
  have hy0 : 0 ≤ 8 * (expS u * 2 ^ expJ D u) := by positivity
  set y := 8 * (expS u * 2 ^ expJ D u) with hy
  have hyb : y ≤ Real.exp (3 - expI u + c * ℓ) := by
    have h3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h6 := pow_le_pow_left₀ (by norm_num) h5 3
      rw [← Real.exp_natCast_mul] at h6
      norm_num at h6 ⊢
      exact h6
    rw [show 3 - expI u + c * ℓ = 3 + (-expI u + c * ℓ) by ring, Real.exp_add]
    exact mul_le_mul h3 hsJ (by positivity) (by positivity)
  have hrp : ∀ x : ℝ, u ^ x = Real.exp (x * ℓ) := fun x => by
    rw [Real.rpow_def_of_pos hu0, mul_comm]
  have hCℓ : 0 < C * ℓ := mul_pos hC hℓ0
  have hC₁ℓ : 0 < C₁ * ℓ := mul_pos hC₁ hℓ0
  have hw8 : 0 < w ^ 8 := pow_pos hw0 8
  refine ⟨hu3, hs, hJ, ?_, ?_, ?_⟩
  · refine Real.sqrt_le_iff.2 ⟨by positivity, hyb.trans ?_⟩
    have h5 : (200 : ℝ) ≤ Real.exp 6 := by
      have h5 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h6 := pow_le_pow_left₀ (by norm_num) h5 6
      rw [← Real.exp_natCast_mul] at h6
      norm_num at h6 ⊢
      linarith
    have h6 : Real.exp (-(C₁ * ℓ) - 6) ≤ u ^ (-C₁) / 200 := by
      rw [hrp, neg_mul, Real.exp_sub]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) h5
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h6 2)
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith
  · have hX : Real.log (2 / Real.exp (-(10 * (D + 1) * expP u))) / expR u ≤
        Real.exp (ℓ + w ^ 8) := by
      rw [Real.log_div two_ne_zero (Real.exp_pos _).ne', Real.log_exp, sub_neg_eq_add, expR, h4,
        Real.exp_neg, div_inv_eq_mul, Real.exp_add, hℓ, Real.exp_log hu0, hP]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have a1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have a2 := hn1 18
      have a3 : K * w ^ 18 ≤ w * w ^ 18 := mul_le_mul_of_nonneg_right hw (by positivity)
      have a4 : w * w ^ 18 ≤ w ^ 20 := by rw [← pow_succ']; exact hwn (by norm_num)
      have a5 : (10 * (D + 1) + 1) * w ^ 18 ≤ K * w ^ 18 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [hK]; linarith
      nlinarith
    set X := Real.log (2 / Real.exp (-(10 * (D + 1) * expP u))) / expR u with hXd
    have hX0 : 0 ≤ X := by
      refine div_nonneg (Real.log_nonneg ?_) (Real.exp_pos _).le
      rw [le_div_iff₀ (Real.exp_pos _)]
      have : Real.exp (-(10 * (D + 1) * expP u)) ≤ 1 := by
        rw [Real.exp_le_one_iff, hP]
        have : 0 ≤ 10 * (D + 1) * w ^ 18 := by positivity
        linarith
      linarith
    rw [mul_assoc, ← Real.sqrt_mul hX0]
    have h5 : Real.sqrt (X * y) ≤ Real.exp ((ℓ + w ^ 8 + (3 - expI u + c * ℓ)) / 2) := by
      refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
      rw [← Real.exp_natCast_mul]
      refine (mul_le_mul hX hyb hy0 (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1; push_cast; ring
    rw [hrp]
    refine (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    have h6 : Real.exp (-(4 * C')) ≤ 1 / (4 * C') := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (4 * C')])
    refine le_trans (Real.exp_le_exp.2 ?_) h6
    nlinarith
  · have h3 : (6 : ℝ) ≤ Real.exp 2 := by
      have h5 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h6 := pow_le_pow_left₀ (by norm_num) h5 2
      rw [← Real.exp_natCast_mul] at h6
      norm_num at h6 ⊢
      linarith
    have hE : ∀ (a x : ℝ), 0 ≤ a → a + x + 2 ≤ -(2 * (D + 1) * w ^ 18) →
        a * Real.exp x ≤ Real.exp (-(2 * (D + 1) * w ^ 18)) / 6 := by
      intro a x ha hx
      rw [le_div_iff₀ (by norm_num)]
      have a1 := Real.exp_le_exp.2 hx
      rw [Real.exp_add, Real.exp_add] at a1
      refine le_trans ?_ a1
      have a2 : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
      exact mul_le_mul (mul_le_mul_of_nonneg_right a2 (Real.exp_pos _).le) h3 (by norm_num)
        (by positivity)
    have a1 : K * w ^ 17 ≤ w ^ 18 := by
      rw [pow_succ' w 17]; exact mul_le_mul_of_nonneg_right hw (by positivity)
    have a2 : K * w ^ 18 ≤ w ^ 40 := by
      refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
      rw [← pow_succ']; exact hwn (by norm_num)
    have a3 := hn1 17
    have a4 := hn1 18
    have a5 : w ^ 17 ≤ w ^ 18 := hwn (by norm_num)
    have a6 : (3 * C' + 3) * 1 ≤ (3 * C' + 3) * w ^ 17 :=
      mul_le_mul_of_nonneg_left a3 (by positivity)
    have a7 : (3 * C' + 4) * w ^ 17 ≤ K * w ^ 17 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hK]; nlinarith
    have a8 : (3 * C' + 4 + 2 * (D + 1)) * w ^ 18 ≤ K * w ^ 18 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hK]; nlinarith
    have a9 : (3 * C' + 3) * 1 ≤ (3 * C' + 3) * w ^ 18 :=
      mul_le_mul_of_nonneg_left a4 (by positivity)
    have a10 : 0 ≤ D * w ^ 18 := by positivity
    rw [hP, h85, h2, mul_assoc (2 * C'), mul_assoc (3 * C'), ← Real.exp_add, ← Real.exp_add]
    have b1 := hE (2 * C') (w ^ 17 + -(10 * (D + 1) * w ^ 18)) (by positivity) (by linarith)
    have b2 := hE (3 * C') (w ^ 17 + -w ^ 40) (by positivity) (by linarith)
    have b3 := hE C' (-w ^ 40) (by positivity) (by linarith)
    linarith

end Scales

/-! ### Integration of the negative part -/

section Error

open Filter Topology Set ProbabilityTheory
open scoped ENNReal

variable {S : Type} [Fintype S]

attribute [local instance] positive_prob

/-- An integral over a set of pairs and labels, label by label. -/
private theorem positive_iter {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {π : Measure X}
    {μ : Measure Y} [SFinite μ] {B : Set (X × Y)} (hB : MeasurableSet B) {g : X × Y → ℝ≥0∞}
    (hg : Measurable (B.indicator g)) :
    ∫⁻ w in B, g w ∂π.prod μ = ∫⁻ x, ∫⁻ y in {y | (x, y) ∈ B}, g (x, y) ∂μ ∂π := by
  rw [← lintegral_indicator hB, lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hBx : MeasurableSet {y | (x, y) ∈ B} := measurable_prodMk_left hB
  rw [← lintegral_indicator hBx]
  rfl

/-- The negative part of the interpolated density as an average over the second field of a pair. -/
private theorem positive_split {F : (S → ℝ) → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ x, |F x| ≤ M)
    {s : ℝ} (hs : 0 < s) (J : ℕ) (x : S → ℝ) :
    ENNReal.ofReal (-interp J s F x) ≤
      ∫⁻ y, ENNReal.ofReal (-∑ j : Fin J, nodeC J j *
        ((F (rotPt (x, y) (Real.arccos (Real.exp (-(s * 2 ^ j.val))))) +
          F (rotPt (x, y) (-Real.arccos (Real.exp (-(s * 2 ^ j.val)))))) / 2)) ∂stdGauss S := by
  classical
  have hri : ∀ θ : ℝ, Integrable (fun y : S → ℝ => F (rotPt (x, y) θ)) (stdGauss S) := fun θ =>
    Integrable.of_bound (hF.comp (by unfold rotPt; fun_prop)).aestronglyMeasurable M
      (Eventually.of_forall fun y => hM _)
  set E : (S → ℝ) → ℝ := fun y => -∑ j : Fin J, nodeC J j *
    ((F (rotPt (x, y) (Real.arccos (Real.exp (-(s * 2 ^ j.val))))) +
      F (rotPt (x, y) (-Real.arccos (Real.exp (-(s * 2 ^ j.val)))))) / 2) with hE
  have hii : ∀ j : Fin J, Integrable (fun y => nodeC J j *
      ((F (rotPt (x, y) (Real.arccos (Real.exp (-(s * 2 ^ j.val))))) +
        F (rotPt (x, y) (-Real.arccos (Real.exp (-(s * 2 ^ j.val)))))) / 2)) (stdGauss S) :=
    fun j => (((hri _).add (hri _)).div_const 2).const_mul _
  have hEi : Integrable E (stdGauss S) := (integrable_finsetSum _ fun j _ => hii j).neg
  have h1 : -interp J s F x = ∫ y, E y ∂stdGauss S := by
    rw [hE, integral_neg, integral_finsetSum _ fun j _ => hii j, interp]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, semi_rotation hF hM (by positivity) x]
  have h2 : ∫ y, E y ∂stdGauss S ≤ ∫ y, max (E y) 0 ∂stdGauss S :=
    integral_mono hEi hEi.pos_part fun y => le_max_left _ _
  rw [h1]
  refine (ENNReal.ofReal_le_ofReal h2).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hEi.pos_part
    (Eventually.of_forall fun _ => le_max_right _ _)]
  refine (lintegral_congr fun y => ?_).le
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

/-- A signed average with weights of sum one of values close to `x₀`. -/
private theorem positive_sum {J : ℕ} {c a : Fin J → ℝ} {C' x₀ t : ℝ} (hc : ∑ j, c j = 1)
    (hC : ∑ j, |c j| ≤ C') (ht : 0 ≤ t) (ha : ∀ j, |a j - x₀| ≤ t) :
    x₀ - C' * t ≤ ∑ j, c j * a j := by
  have h1 : ∑ j, c j * a j = x₀ + ∑ j, c j * (a j - x₀) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hc]; ring
  have h2 : |∑ j, c j * (a j - x₀)| ≤ C' * t := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun j _ => ?_)
      ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hC ht))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha j) (abs_nonneg _)
  linarith [(abs_le.1 h2).1]

/-- Values whose logarithms differ by at most `1/(4C')` differ by a factor close to one. -/
private theorem positive_ratio {C' x y ε : ℝ} (hC' : 1 ≤ C') (hx : 0 < x) (hy : 0 < y)
    (hε : ε ≤ 1 / (4 * C')) (h : |Real.log y - Real.log x| ≤ ε) :
    |y - x| ≤ x / (2 * C') := by
  have h1 : 1 / (4 * C') ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h2 := Real.abs_exp_sub_one_le (h.trans (hε.trans h1))
  have h3 : y - x = x * (Real.exp (Real.log y - Real.log x) - 1) := by
    rw [Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
    field_simp
  rw [h3, abs_mul, abs_of_pos hx]
  have h4 : x / (2 * C') = x * (2 * (1 / (4 * C'))) := by
    field_simp; norm_num
  rw [h4]
  exact mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hx.le

/-- The negative part at given scales: the floor, the exceptional pairs of the oscillation and the
pairs off `𝒷`. -/
private theorem positive_error {C' : ℝ} (hC1 : 1 ≤ C')
    (hC : ∀ J : ℕ, ∑ j : Fin J, |nodeC J j| ≤ C') {L : Type} [MeasurableSpace L]
    {u C₁ r Λ₀ b₀ δ ε : ℝ} {π : Measure L} {f F : L → (S → ℝ) → ℝ}
    {𝒷 : Set (L × ((S → ℝ) × (S → ℝ)))} {Lf : L × ((S → ℝ) × (S → ℝ)) → ℂ → ℂ}
    {η : L × ((S → ℝ) × (S → ℝ)) → ℂ → S → ℂ} (hu : 0 < u) (hΛ : 0 < Λ₀) (hb : 0 < b₀)
    (hδR : δ ≤ u ^ (-C₁) / 200) (hε : ε ≤ 1 / (4 * C')) (h : IsCircle u C₁ r Λ₀ π f F 𝒷 Lf η)
    (hosc : ∀ ℓ, ((stdGauss S).prod (stdGauss S)) {p | (ℓ, p) ∈ 𝒷 ∧ ∃ θ : ℝ, |θ| ≤ δ ∧
      ε < |Real.log (F ℓ (rotPt p θ) / Λ₀ + b₀ * (Lf (ℓ, p) θ).re) -
        Real.log (F ℓ (rotPt p 0) / Λ₀ + b₀ * (Lf (ℓ, p) 0).re)|} ≤
          ENNReal.ofReal (Real.exp (-u ^ 2)))
    {J : ℕ} (hJ : 1 ≤ J) {s : ℝ} (hs : 0 < s) (hm : Real.sqrt (8 * (s * 2 ^ J)) ≤ δ) :
    ∫⁻ ℓ, ∫⁻ x, ENNReal.ofReal (-interp J s (F ℓ) x) ∂stdGauss S ∂π ≤
      ENNReal.ofReal (2 * C' * Λ₀ * b₀ + 3 * C' * Λ₀ * Real.exp (-u ^ 2) +
        C' * Real.exp (-u ^ 2)) := by
  classical
  have := h.prior
  have hC0 : 0 < C' := by linarith
  have hR0 : 0 < u ^ (-C₁) := Real.rpow_pos_of_pos hu _
  have hδ0 : 0 ≤ δ := (Real.sqrt_nonneg _).trans hm
  set μ := (stdGauss S).prod (stdGauss S) with hμ
  set e := Real.exp (-u ^ 2) with he
  have he0 : 0 < e := Real.exp_pos _
  set θ : Fin J → ℝ := fun j => Real.arccos (Real.exp (-(s * 2 ^ j.val))) with hθd
  have hθδ : ∀ j, |θ j| ≤ δ := fun j =>
    (positive_angle (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ one_le_two j.isLt.le) hs.le)).trans hm
  have hθδ' : ∀ j, |-θ j| ≤ δ := fun j => by rw [abs_neg]; exact hθδ j
  let Φ : L × ((S → ℝ) × (S → ℝ)) → ℝ → ℝ := fun w v => F w.1 (rotPt w.2 v)
  have hΦv : ∀ v, Measurable fun w => Φ w v := fun v => by
    have h1 : Measurable fun w : L × ((S → ℝ) × (S → ℝ)) => rotPt w.2 v := by
      unfold rotPt; fun_prop
    exact h.meas_out.comp (measurable_fst.prodMk h1)
  have hΦ0 : ∀ w v, 0 ≤ Φ w v := fun w v => (h.out_le _ _).1
  let E : L × ((S → ℝ) × (S → ℝ)) → ℝ := fun w =>
    ∑ j : Fin J, nodeC J j * ((Φ w (θ j) + Φ w (-θ j)) / 2)
  have hEm : Measurable fun w => ENNReal.ofReal (-E w) :=
    (Finset.measurable_sum _ fun j _ =>
      (((hΦv _).add (hΦv _)).div_const 2).const_mul _).neg.ennreal_ofReal
  have hEabs : ∀ w, -E w ≤ ∑ j : Fin J, |nodeC J j| * ((Φ w (θ j) + Φ w (-θ j)) / 2) := by
    intro w
    refine (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ?_))
    rw [abs_mul, abs_of_nonneg (div_nonneg (add_nonneg (hΦ0 _ _) (hΦ0 _ _)) zero_le_two)]
  -- the average over the pairs
  have hstart : ∫⁻ ℓ, ∫⁻ x, ENNReal.ofReal (-interp J s (F ℓ) x) ∂stdGauss S ∂π ≤
      ∫⁻ w, ENNReal.ofReal (-E w) ∂π.prod μ := by
    rw [lintegral_prod _ hEm.aemeasurable]
    refine lintegral_mono fun ℓ => ?_
    have hEl : Measurable fun p => ENNReal.ofReal (-E (ℓ, p)) := hEm.comp measurable_prodMk_left
    rw [hμ, lintegral_prod _ hEl.aemeasurable]
    refine lintegral_mono fun x => ?_
    have hFl : Measurable (F ℓ) := h.meas_out.comp measurable_prodMk_left
    exact positive_split hFl (M := 3 * Λ₀)
      (fun x => by rw [abs_of_nonneg (h.out_le ℓ x).1]; exact (h.out_le ℓ x).2) hs J x
  -- on the pairs of `𝒷`
  have hon : ∫⁻ w in 𝒷, ENNReal.ofReal (-E w) ∂π.prod μ ≤
      ENNReal.ofReal (2 * C' * Λ₀ * b₀ + 3 * C' * Λ₀ * e) := by
    rw [positive_iter h.meas_set (hEm.indicator h.meas_set)]
    have hlab : ∀ ℓ, ∫⁻ p in {p | (ℓ, p) ∈ 𝒷}, ENNReal.ofReal (-E (ℓ, p)) ∂μ ≤
        ENNReal.ofReal (2 * C' * Λ₀ * b₀ + 3 * C' * Λ₀ * e) := by
      intro ℓ
      set N := {p | (ℓ, p) ∈ 𝒷 ∧ ∃ θ : ℝ, |θ| ≤ δ ∧
        ε < |Real.log (F ℓ (rotPt p θ) / Λ₀ + b₀ * (Lf (ℓ, p) θ).re) -
          Real.log (F ℓ (rotPt p 0) / Λ₀ + b₀ * (Lf (ℓ, p) 0).re)|} with hN
      have h1 : ∀ p ∈ {p | (ℓ, p) ∈ 𝒷}, ENNReal.ofReal (-E (ℓ, p)) ≤
          ENNReal.ofReal (2 * C' * Λ₀ * b₀) +
            (toMeasurable μ N).indicator (fun _ => ENNReal.ofReal (3 * C' * Λ₀)) p := by
        intro p hp
        by_cases hpN : p ∈ N
        · rw [indicator_of_mem (subset_toMeasurable _ _ hpN)]
          refine le_trans (ENNReal.ofReal_le_ofReal ((hEabs _).trans ?_)) le_add_self
          calc ∑ j : Fin J, |nodeC J j| * ((Φ (ℓ, p) (θ j) + Φ (ℓ, p) (-θ j)) / 2)
              ≤ ∑ j : Fin J, |nodeC J j| * (3 * Λ₀) := by
                refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                have a1 : Φ (ℓ, p) (θ j) ≤ 3 * Λ₀ := (h.out_le _ _).2
                have a2 : Φ (ℓ, p) (-θ j) ≤ 3 * Λ₀ := (h.out_le _ _).2
                linarith
            _ ≤ C' * (3 * Λ₀) := by
                rw [← Finset.sum_mul]
                exact mul_le_mul_of_nonneg_right (hC J) (by positivity)
            _ = 3 * C' * Λ₀ := by ring
        · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
          let l : ℝ → ℝ := fun v => (Lf (ℓ, p) v).re
          let H : ℝ → ℝ := fun v => Φ (ℓ, p) v / Λ₀ + b₀ * l v
          have hl : ∀ v, |v| ≤ δ → 1 / 2 ≤ l v ∧ l v ≤ 2 := fun v hv => by
            refine ⟨(h.real _ hp v (by linarith)).2.1, (Complex.re_le_norm _).trans
              (h.bound _ hp v ?_).1⟩
            rw [Complex.norm_real, Real.norm_eq_abs]; linarith
          have hHp : ∀ v, |v| ≤ δ → 0 < H v := fun v hv =>
            add_pos_of_nonneg_of_pos (div_nonneg (hΦ0 _ _) hΛ.le)
              (mul_pos hb (by linarith [(hl v hv).1]))
          have h00 : |(0 : ℝ)| ≤ δ := by rwa [abs_zero]
          have hH0 := hHp 0 h00
          have hosc' : ∀ v, |v| ≤ δ → |H v - H 0| ≤ H 0 / (2 * C') := fun v hv => by
            refine positive_ratio hC1 hH0 (hHp v hv) hε (not_lt.1 fun hlt => hpN ⟨hp, v, hv, ?_⟩)
            rw [← Complex.ofReal_zero]; exact hlt
          have hS1 := positive_sum (c := nodeC J) (a := fun j => (H (θ j) + H (-θ j)) / 2)
            (x₀ := H 0)
            (nodeC_moments hJ).1 (hC J) (div_nonneg hH0.le (by positivity) : 0 ≤ H 0 / (2 * C'))
              fun j => by
                have a1 := abs_le.1 (hosc' _ (hθδ j))
                have a2 := abs_le.1 (hosc' _ (hθδ' j))
                exact abs_le.2 ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
          have hS2 : ∑ j : Fin J, nodeC J j * ((l (θ j) + l (-θ j)) / 2) ≤ C' * 2 := by
            refine le_trans (Finset.sum_le_sum fun j _ => ?_)
              ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hC J) zero_le_two))
            have a1 := hl _ (hθδ j)
            have a2 := hl _ (hθδ' j)
            exact mul_le_mul (le_abs_self _) (by linarith) (by linarith) (abs_nonneg _)
          have hEe : E (ℓ, p) = Λ₀ * ((∑ j : Fin J, nodeC J j * ((H (θ j) + H (-θ j)) / 2)) -
              b₀ * ∑ j : Fin J, nodeC J j * ((l (θ j) + l (-θ j)) / 2)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [H]
            field_simp
            ring
          have e1 : C' * (H 0 / (2 * C')) = H 0 / 2 := by field_simp
          rw [e1] at hS1
          have hS3 := mul_le_mul_of_nonneg_left hS2 hb.le
          have hS4 : -(b₀ * (C' * 2)) ≤ (∑ j : Fin J, nodeC J j * ((H (θ j) + H (-θ j)) / 2)) -
              b₀ * ∑ j : Fin J, nodeC J j * ((l (θ j) + l (-θ j)) / 2) := by linarith
          have hS5 := mul_le_mul_of_nonneg_left hS4 hΛ.le
          rw [hEe]
          linarith
      have hB : MeasurableSet {p | (ℓ, p) ∈ 𝒷} := measurable_prodMk_left h.meas_set
      refine (setLIntegral_mono' hB h1).trans ((setLIntegral_le_lintegral _ _).trans ?_)
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable,
        ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add le_rfl ((mul_le_mul_right (hosc ℓ) _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
    refine (lintegral_mono hlab).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  -- off the pairs of `𝒷`
  have hoff : ∫⁻ w in 𝒷ᶜ, ENNReal.ofReal (-E w) ∂π.prod μ ≤ ENNReal.ofReal (C' * e) := by
    have hme : ∀ v, Measurable fun w => ENNReal.ofReal (Φ w v) := fun v => (hΦv v).ennreal_ofReal
    have hex : ∀ v, |v| ≤ δ → ∫⁻ w in 𝒷ᶜ, ENNReal.ofReal (Φ w v) ∂π.prod μ ≤
        ENNReal.ofReal e := by
      intro v hv
      rw [positive_iter h.meas_set.compl ((hme v).indicator h.meas_set.compl)]
      exact h.exception v (hv.trans hδR)
    have h1 : ∀ w, ENNReal.ofReal (-E w) ≤ ∑ j : Fin J, ENNReal.ofReal (|nodeC J j| / 2) *
        (ENNReal.ofReal (Φ w (θ j)) + ENNReal.ofReal (Φ w (-θ j))) := by
      intro w
      refine (ENNReal.ofReal_le_ofReal (hEabs w)).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (abs_nonneg _)
        (div_nonneg (add_nonneg (hΦ0 _ _) (hΦ0 _ _)) zero_le_two)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← ENNReal.ofReal_add (hΦ0 _ _) (hΦ0 _ _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    refine (lintegral_mono h1).trans ?_
    have hme2 : ∀ j : Fin J, Measurable fun w => ENNReal.ofReal (|nodeC J j| / 2) *
        (ENNReal.ofReal (Φ w (θ j)) + ENNReal.ofReal (Φ w (-θ j))) := fun j =>
      ((hme _).add (hme _)).const_mul _
    rw [lintegral_finsetSum _ fun j _ => hme2 j]
    have h2 : ∀ j : Fin J, ∫⁻ w in 𝒷ᶜ, ENNReal.ofReal (|nodeC J j| / 2) *
        (ENNReal.ofReal (Φ w (θ j)) + ENNReal.ofReal (Φ w (-θ j))) ∂π.prod μ ≤
        ENNReal.ofReal (|nodeC J j| * e) := by
      intro j
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hme _)]
      refine (mul_le_mul_right (add_le_add (hex _ (hθδ j)) (hex _ (hθδ' j))) _).trans_eq ?_
      rw [← ENNReal.ofReal_add he0.le he0.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    refine (Finset.sum_le_sum fun j _ => h2 j).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← Finset.sum_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hC J) he0.le)
  refine hstart.trans ?_
  rw [← lintegral_add_compl _ h.meas_set]
  refine (add_le_add hon hoff).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end Error

/-- The second half of (46.5) [eq:P39], averaged over the labels, at the density bound
`e^{u^{0.85}}`. -/
theorem interp_negative (C₁ D : ℝ) (hC₁ : 0 < C₁) (hD : 0 < D) : ∃ u₀ : ℝ, ∀ (S : Type)
    [Fintype S] [DecidableEq S] (L : Type) [MeasurableSpace L] (u : ℝ) (π : Measure L)
    (f F : L → (S → ℝ) → ℝ) (𝒷 : Set (L × ((S → ℝ) × (S → ℝ))))
    (Lf : L × ((S → ℝ) × (S → ℝ)) → ℂ → ℂ) (η : L × ((S → ℝ) × (S → ℝ)) → ℂ → S → ℂ), u₀ ≤ u →
    IsCircle u C₁ (expR u) (Real.exp (u ^ (0.85 : ℝ))) π f F 𝒷 Lf η →
      ∫⁻ ℓ, ∫⁻ x, ENNReal.ofReal (-interp (expJ D u) (expS u) (F ℓ) x) ∂stdGauss S ∂π ≤
        ENNReal.ofReal (Real.exp (-(2 * (D + 1) * expP u)) / 2) := by
  obtain ⟨C, u₁, hC, hosc⟩ := circle_oscillation C₁ hC₁
  obtain ⟨C', hC1, hC'⟩ := nodeC_abs
  obtain ⟨u₂, hu₂⟩ := positive_scales hC hC1 hD hC₁
  refine ⟨max u₁ u₂, fun S _ _ L _ u π f F 𝒷 Lf η hu h => ?_⟩
  obtain ⟨hu2, hs, hJ, hm, hε, hfin⟩ := hu₂ u ((le_max_right _ _).trans hu)
  have hu0 : 0 < u := by linarith
  have hr1 : expR u ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg hu0.le _))
  have hb1 : Real.exp (-(10 * (D + 1) * expP u)) ≤ 1 := by
    have h1 : 0 ≤ expP u := Real.rpow_nonneg hu0.le _
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  exact (positive_error hC1 hC' hu0 (Real.exp_pos _) (Real.exp_pos _) hm hε h
    (hosc S L u _ _ _ _ π f F 𝒷 Lf η ((le_max_left _ _).trans hu) (Real.exp_pos _) hr1
      (Real.exp_pos _) (Real.exp_pos _) hb1 (Real.sqrt_nonneg _) hm h) hJ hs le_rfl).trans
        (ENNReal.ofReal_le_ofReal hfin)

end AndersonEdge.Exposure
