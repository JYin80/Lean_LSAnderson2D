module

public import Anderson2D.Variation.Closure
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The logarithmic weights of one closure, (41.4)

The first and second moments of `log H` and the weighted logarithmic tail of one closure under
the cutoff law, `H = 1 − 2 Re(Uv)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

section Haar

/-- Under the Cauchy law of scale `β`, the average of `F(z)`, `z = (y + iβ)/(y − iβ)`, is the
circle average of `F` (§37.2.2). -/
private theorem lw_haar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {β : ℝ}
    (hβ : 0 < β) (F : ℂ → E) :
    ∫ y, F (closePhase β y) ∂(cauchyMeasure 0 β.toNNReal) = Real.circleAverage F 0 1 := by
  rw [haar_closePhase_integral hβ, Real.circleAverage_def]
  congr 2
  ext θ
  simp [circleMap]

/-- The phase `z = (y + iβ)/(y − iβ)` is injective in `y`. -/
private theorem lw_closePhase_inj {β : ℝ} (hβ : 0 < β) : Function.Injective (closePhase β) := by
  intro y₁ y₂ h
  have hne : ∀ y : ℝ, ((y : ℂ) - β * Complex.I) ≠ 0 := by
    intro y h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  rw [closePhase, closePhase, div_eq_div_iff (hne y₁) (hne y₂)] at h
  have h2 := congrArg Complex.im h
  simp only [mul_im, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, zero_add, sub_re, zero_sub, sub_im] at h2
  have : β * (y₂ - y₁) = 0 := by linarith
  rcases mul_eq_zero.1 this with h3 | h3
  · linarith
  · linarith

/-- A single phase value is a null event under the Cauchy law. -/
private theorem lw_null {β : ℝ} (hβ : 0 < β) (z₀ : ℂ) :
    ∀ᵐ y ∂(cauchyMeasure 0 β.toNNReal), closePhase β y ≠ z₀ := by
  have hβ0 : β.toNNReal ≠ 0 := by simpa using hβ
  have hsub : (closePhase β ⁻¹' {z₀}).Subsingleton := by
    intro y₁ h₁ y₂ h₂
    exact lw_closePhase_inj hβ (h₁.trans h₂.symm)
  have h0 : volume (closePhase β ⁻¹' {z₀}) = 0 := hsub.countable.measure_zero _
  rw [cauchyMeasure_of_scale_ne_zero 0 hβ0]
  have := withDensity_absolutelyContinuous (μ := volume) (cauchyPDF 0 β.toNNReal) h0
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact this

/-- The Cauchy law of scale `β` gives mass at least `1/2` to `[-t, t]` when `t ≥ β`. -/
private theorem lw_cauchy_Icc {β t : ℝ} (hβ : 0 < β) (ht : β ≤ t) :
    ENNReal.ofReal (1 / 2) ≤ cauchyMeasure 0 β.toNNReal (Set.Icc (-t) t) := by
  have hβ0 : β.toNNReal ≠ 0 := by simpa using hβ
  have hcoe : ((β.toNNReal : ℝ≥0) : ℝ) = β := Real.coe_toNNReal _ hβ.le
  rw [cauchyMeasure_of_scale_ne_zero 0 hβ0, withDensity_apply _ measurableSet_Icc]
  simp only [cauchyPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_cauchyPDFReal 0).integrableOn
    (ae_of_all _ fun y => (cauchyPDF_pos 0 hβ0 y).le)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y => Real.pi⁻¹ * Real.arctan (y / β))
      (cauchyPDFReal 0 β.toNNReal x) x := by
    intro x
    have h := ((Real.hasDerivAt_arctan (x / β)).comp x
      ((hasDerivAt_id x).div_const β)).const_mul Real.pi⁻¹
    refine h.congr_deriv ?_
    rw [cauchyPDFReal_def, hcoe]
    simp only [sub_zero]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (integrable_cauchyPDFReal 0).intervalIntegrable]
  have h1 : 1 ≤ t / β := by rw [le_div_iff₀ hβ]; linarith
  have h2 : Real.pi / 4 ≤ Real.arctan (t / β) := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone h1
  simp only [neg_div, Real.arctan_neg]
  have hπ := Real.pi_pos
  rw [show Real.pi⁻¹ * Real.arctan (t / β) - Real.pi⁻¹ * -Real.arctan (t / β) =
    2 * Real.arctan (t / β) / Real.pi by field_simp; ring, le_div_iff₀ hπ]
  linarith

end Haar

section Law

variable {χ : ℝ → ℝ}

/-- A shift cutoff of (37.3) [ph:shift] takes values in `[0, 1]`. -/
private theorem lw_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
  have hz : ∀ y, 1 < |y| → χ y = 0 := hχ.2.2.2.2
  have habs : χ |y| = χ y := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hχ.1]
  rw [← habs]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have ha : |y| ∈ Set.Ici (0 : ℝ) := abs_nonneg y
  have h2 : |y| + 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; positivity
  constructor
  · have := hχ.2.2.1 ha h2 (by linarith)
    rw [hz _ (by rw [abs_of_nonneg (by simp only [Set.mem_Ici] at h2; exact h2)]; linarith
      [abs_nonneg y])] at this
    exact this
  · have := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at this

/-- Under `β/Λ ≤ 1/2` the law `ν` of (37.3) is a probability measure dominated by twice the
Cauchy law of scale `β`. -/
private theorem lw_dom (hχ : IsShiftCutoff χ) {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ)
    (hw : β / Λ ≤ 1 / 2) :
    IsProbabilityMeasure (shiftLaw χ Λ β.toNNReal) ∧
      shiftLaw χ Λ β.toNNReal ≤ (2 : ℝ≥0∞) • cauchyMeasure 0 β.toNNReal := by
  set κ := cauchyMeasure 0 β.toNNReal with hκ
  set f : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (χ (y / Λ)) with hf
  set W := κ.withDensity f with hW
  have hWle : ∀ s, W s ≤ κ s := by
    intro s
    rw [hW, withDensity_apply' f s]
    calc ∫⁻ y in s, f y ∂κ ≤ ∫⁻ _ in s, 1 ∂κ := by
          refine lintegral_mono fun y => ?_
          rw [hf, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (lw_chi_mem hχ _).2
      _ = κ s := by simp
  have hhalf : β ≤ Λ / 2 := by
    rw [div_le_iff₀ hΛ] at hw; linarith
  have hWge : ENNReal.ofReal (1 / 2) ≤ W Set.univ := by
    calc ENNReal.ofReal (1 / 2) ≤ κ (Set.Icc (-(Λ / 2)) (Λ / 2)) := lw_cauchy_Icc hβ hhalf
      _ = W (Set.Icc (-(Λ / 2)) (Λ / 2)) := by
          rw [hW, withDensity_apply _ measurableSet_Icc,
            setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
              simp only [hf]
              rw [hχ.2.2.2.1 (y / Λ) (by
                rw [abs_div, abs_of_pos hΛ, div_le_iff₀ hΛ]
                have := abs_le.2 ⟨hy.1, hy.2⟩
                linarith), ENNReal.ofReal_one])]
          simp
      _ ≤ W Set.univ := measure_mono (Set.subset_univ _)
  have hne : W Set.univ ≠ 0 := by
    intro h; rw [h] at hWge; simp at hWge
  have hnt : W Set.univ ≠ ⊤ := ne_top_of_le_ne_top (by simp) (hWle Set.univ)
  have hshift : shiftLaw χ Λ β.toNNReal = (W Set.univ)⁻¹ • W := rfl
  refine ⟨⟨?_⟩, ?_⟩
  · rw [hshift, _root_.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hne hnt
  · rw [hshift, Measure.le_iff]
    intro s _
    rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    have hinv : (W Set.univ)⁻¹ ≤ 2 := by
      rw [ENNReal.inv_le_iff_inv_le]
      calc (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
        _ ≤ W Set.univ := hWge
    exact mul_le_mul' hinv (hWle s)

end Law

section Domination

variable {ν κ : Measure ℝ}

/-- Integrability passes from `κ` to `ν ≤ 2κ`. -/
private theorem lw_int_dom (h : ν ≤ (2 : ℝ≥0∞) • κ) {f : ℝ → ℝ} (hf : Integrable f κ) :
    Integrable f ν :=
  (hf.smul_measure (by simp)).mono_measure h

/-- Almost sure statements pass from `κ` to `ν ≤ 2κ`. -/
private theorem lw_ae_dom (h : ν ≤ (2 : ℝ≥0∞) • κ) {p : ℝ → Prop} (hp : ∀ᵐ y ∂κ, p y) :
    ∀ᵐ y ∂ν, p y :=
  (Measure.absolutelyContinuous_of_le_smul h).ae_le hp

/-- `𝖤_ν f ≤ 2 𝖤_κ f` for `f ≥ 0` and `ν ≤ 2κ`. -/
private theorem lw_le_dom (h : ν ≤ (2 : ℝ≥0∞) • κ) {f : ℝ → ℝ} (hf : Integrable f κ)
    (hf0 : ∀ᵐ y ∂κ, 0 ≤ f y) : ∫ y, f y ∂ν ≤ 2 * ∫ y, f y ∂κ := by
  have := integral_mono_measure h (Measure.ae_smul_measure hf0 (2 : ℝ≥0∞)) (hf.smul_measure (by simp))
  rwa [integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul] at this

end Domination

section Circle

/-- A function continuous on the unit circle, composed with the phase, is integrable under the
Cauchy law. -/
private theorem lw_int_cont {E : Type*} [NormedAddCommGroup E] {β : ℝ} (hβ : 0 < β) {F : ℂ → E}
    (hF : ContinuousOn F (Metric.sphere 0 1))
    (hm : AEStronglyMeasurable (fun y => F (closePhase β y)) (cauchyMeasure 0 β.toNNReal)) :
    Integrable (fun y => F (closePhase β y)) (cauchyMeasure 0 β.toNNReal) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hF
  exact Integrable.of_bound hm M (ae_of_all _ fun y => hM _ (by simp [norm_closePhase hβ y]))

/-- On the unit circle, `|1 − cz| = |z − c̄|`. -/
private theorem lw_norm_one_sub {c z : ℂ} (hz : ‖z‖ = 1) : ‖1 - c * z‖ = ‖z - conj c‖ := by
  have hzz : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have h : 1 - c * z = z * (conj z - c) := by
    rw [mul_sub, hzz]; ring
  rw [h, norm_mul, hz, one_mul, ← Complex.norm_conj]
  simp

/-- `Re(1 − az) > 0` for `|a| < 1`, `|z| ≤ 1`. -/
private theorem lw_re_pos {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 0 < (1 - a * z).re := by
  have h1 : (a * z).re ≤ ‖a * z‖ := Complex.re_le_norm _
  have h2 : ‖a * z‖ < 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg z]
  simp only [sub_re, one_re]
  linarith

/-- Jensen on the circle: `𝖤 log|1 − cz| = 0` for `|c| ≤ 1` and Haar-distributed `z`. -/
private theorem lw_jensen {β : ℝ} (hβ : 0 < β) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ∫ y, Real.log ‖1 - c * closePhase β y‖ ∂(cauchyMeasure 0 β.toNNReal) = 0 := by
  rw [lw_haar hβ (fun z => Real.log ‖1 - c * z‖),
    Real.circleAverage_congr_sphere (f₂ := fun z => Real.log ‖z - conj c‖) (fun z hz => by
      have hz' : ‖z‖ = 1 := by simpa using hz
      simp only
      rw [lw_norm_one_sub hz']),
    circleAverage_log_norm_sub_const_eq_posLog, Real.posLog_eq_zero_iff]
  simpa using hc

/-- The variance step of (41.4) for `|c| < 1`: with `g = log(1 − cz) − log(1 − bz)`, the
holomorphic `g²` has circle average `g(0)² = 0`, so `𝖤(Re g)² = 𝖤(Im g)²`, and
`|Im g| ≤ min(π, 3|c − b||γ_b|/2)` gives `𝖤(log|1 − cz| − log|1 − bz|)² ≤ 8π²|c − b|`. -/
private theorem lw_var_strict {β : ℝ} (hβ : 0 < β) {b c : ℂ} (hb : ‖b‖ < 1) (hc : ‖c‖ < 1)
    (hcb : 2 * ‖c - b‖ ≤ 1) :
    Integrable (fun y => (Real.log ‖1 - c * closePhase β y‖ -
      Real.log ‖1 - b * closePhase β y‖) ^ 2) (cauchyMeasure 0 β.toNNReal) ∧
    ∫ y, (Real.log ‖1 - c * closePhase β y‖ - Real.log ‖1 - b * closePhase β y‖) ^ 2
      ∂(cauchyMeasure 0 β.toNNReal) ≤ 8 * Real.pi ^ 2 * ‖c - b‖ := by
  set κ := cauchyMeasure 0 β.toNNReal with hκ
  set g : ℂ → ℂ := fun z => Complex.log (1 - c * z) - Complex.log (1 - b * z) with hg
  have hdg : DifferentiableOn ℂ g (Metric.closedBall 0 1) := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.sub
    · exact DifferentiableAt.clog (by fun_prop) (mem_slitPlane_iff.2 (Or.inl (lw_re_pos hc hz')))
    · exact DifferentiableAt.clog (by fun_prop) (mem_slitPlane_iff.2 (Or.inl (lw_re_pos hb hz')))
  have hdg2 : DifferentiableOn ℂ (fun z => g z ^ 2) (Metric.closedBall 0 1) := hdg.pow 2
  have hmean : Real.circleAverage (fun z => g z ^ 2) 0 1 = 0 := by
    have h := (hdg2.diffContOnCl_ball (c := (0 : ℂ)) (R := |1|) (by simp)).circleAverage
    rw [h]
    simp [hg]
  have hcont : ContinuousOn g (Metric.sphere 0 1) := hdg.continuousOn.mono Metric.sphere_subset_closedBall
  have hmg : Measurable g := by rw [hg]; fun_prop
  have hmz : Measurable (closePhase β) := by unfold closePhase; fun_prop
  have hint2 : Integrable (fun y => g (closePhase β y) ^ 2) κ :=
    lw_int_cont hβ (hdg2.continuousOn.mono Metric.sphere_subset_closedBall)
      ((hmg.pow_const 2).comp hmz).aestronglyMeasurable
  have hintre : Integrable (fun y => (g (closePhase β y)).re ^ 2) κ :=
    lw_int_cont hβ (F := fun z => (g z).re ^ 2) ((Complex.continuous_re.comp_continuousOn hcont).pow 2)
      (((Complex.measurable_re.comp hmg).pow_const 2).comp hmz).aestronglyMeasurable
  have hintim : Integrable (fun y => (g (closePhase β y)).im ^ 2) κ :=
    lw_int_cont hβ (F := fun z => (g z).im ^ 2) ((Complex.continuous_im.comp_continuousOn hcont).pow 2)
      (((Complex.measurable_im.comp hmg).pow_const 2).comp hmz).aestronglyMeasurable
  have hEre : ∫ y, (g (closePhase β y)).re ^ 2 ∂κ = ∫ y, (g (closePhase β y)).im ^ 2 ∂κ := by
    have h0 : ∫ y, (g (closePhase β y) ^ 2).re ∂κ = 0 := by
      have h := integral_re hint2
      rw [show (∫ y, (g (closePhase β y) ^ 2).re ∂κ) = (∫ y, g (closePhase β y) ^ 2 ∂κ).re
        from h, lw_haar hβ (fun z => g z ^ 2), hmean, zero_re]
    have h1 : ∀ y, (g (closePhase β y) ^ 2).re =
        (g (closePhase β y)).re ^ 2 - (g (closePhase β y)).im ^ 2 := by
      intro y; simp only [sq, mul_re]
    simp only [h1] at h0
    rw [integral_sub hintre hintim] at h0
    linarith
  have hre_eq : ∀ y, (g (closePhase β y)).re =
      Real.log ‖1 - c * closePhase β y‖ - Real.log ‖1 - b * closePhase β y‖ := by
    intro y; simp [hg, Complex.log_re]
  set e := ‖c - b‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  set r : ℝ := 1 - 2 * e with hr
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r ≤ 1 := by linarith
  have hrb : ‖(r : ℂ) * b‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    nlinarith [norm_nonneg b]
  have hpt : ∀ z : ℂ, ‖z‖ = 1 →
      (g z).im ^ 2 ≤ 16 * Real.pi ^ 2 * e ^ 2 * ‖closeGamma ((r : ℂ) * b) z‖ ^ 2 := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := hz.le
    have hne : ∀ a : ℂ, ‖a‖ < 1 → 1 - a * z ≠ 0 := by
      intro a ha h
      have := lw_re_pos ha hz1
      rw [h] at this
      simp at this
    have hN := hne c hc
    have hD := hne b hb
    have hn := hne _ hrb
    set u := (c - b) * z / (1 - b * z) with hu
    have hexp : Complex.exp (g z) = 1 + -u := by
      simp only [hg]
      rw [Complex.exp_sub, Complex.exp_log hN, Complex.exp_log hD, hu]
      have hD' : 1 - z * b ≠ 0 := by rwa [mul_comm]
      field_simp
      ring
    have him : |(g z).im| < Real.pi := by
      have h1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (lw_re_pos hc hz1))
      have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (lw_re_pos hb hz1))
      simp only [hg, sub_im, Complex.log_im]
      rw [abs_lt] at h1 h2 ⊢
      constructor <;> linarith
    have hgz : g z = Complex.log (1 + -u) := by
      rw [← hexp, Complex.log_exp (by linarith [(abs_lt.1 him).1])
        (by linarith [(abs_lt.1 him).2])]
    have hdpos : 0 < ‖1 - b * z‖ := norm_pos_iff.2 hD
    have hnpos : 0 < ‖1 - (r : ℂ) * b * z‖ := norm_pos_iff.2 hn
    have hnu : ‖u‖ * ‖1 - b * z‖ = e := by
      rw [hu, norm_div, norm_mul, hz, mul_one, div_mul_cancel₀ _ hdpos.ne']
    have hgam : ‖closeGamma ((r : ℂ) * b) z‖ = 1 / ‖1 - (r : ℂ) * b * z‖ := by
      rw [closeGamma, norm_div, hz]
    have hnle : ‖1 - (r : ℂ) * b * z‖ ≤ ‖1 - b * z‖ + 2 * e := by
      have h1 : 1 - (r : ℂ) * b * z = (1 - b * z) + ((1 - r : ℝ) : ℂ) * (b * z) := by
        push_cast; ring
      have h2 : 1 - r = 2 * e := by rw [hr]; ring
      rw [h1]
      calc _ ≤ ‖1 - b * z‖ + ‖((1 - r : ℝ) : ℂ) * (b * z)‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, hz,
            mul_one, h2]
          nlinarith [norm_nonneg b]
    have key : (g z).im ^ 2 * ‖1 - (r : ℂ) * b * z‖ ^ 2 ≤ 16 * Real.pi ^ 2 * e ^ 2 := by
      have hπ3 : 3 < Real.pi := Real.pi_gt_three
      by_cases hcase : ‖u‖ ≤ 1 / 2
      · have hlog : ‖Complex.log (1 + -u)‖ ≤ 3 / 2 * ‖-u‖ :=
          Complex.norm_log_one_add_half_le_self (by rwa [norm_neg])
        rw [norm_neg] at hlog
        have hi : |(g z).im| ≤ 3 / 2 * ‖u‖ := (Complex.abs_im_le_norm _).trans (hgz ▸ hlog)
        have h1 : |(g z).im| * ‖1 - b * z‖ ≤ 3 / 2 * e := by
          rw [← hnu]; nlinarith [abs_nonneg (g z).im]
        have h2 : e ≤ ‖1 - b * z‖ / 2 := by rw [← hnu]; nlinarith [norm_nonneg u]
        have h3 : ‖1 - (r : ℂ) * b * z‖ ≤ 2 * ‖1 - b * z‖ := by linarith
        calc (g z).im ^ 2 * ‖1 - (r : ℂ) * b * z‖ ^ 2
            ≤ (g z).im ^ 2 * (2 * ‖1 - b * z‖) ^ 2 := by gcongr
          _ = 4 * (|(g z).im| * ‖1 - b * z‖) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
          _ ≤ 4 * (3 / 2 * e) ^ 2 := by gcongr
          _ ≤ 16 * Real.pi ^ 2 * e ^ 2 := by
              have hπ2 : 9 < Real.pi ^ 2 := by nlinarith
              nlinarith [sq_nonneg e]
      · push_neg at hcase
        have h2 : ‖1 - b * z‖ < 2 * e := by rw [← hnu]; nlinarith
        have h3 : ‖1 - (r : ℂ) * b * z‖ ≤ 4 * e := by linarith
        have hi : (g z).im ^ 2 ≤ Real.pi ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him.le 2
        calc _ ≤ Real.pi ^ 2 * (4 * e) ^ 2 :=
              mul_le_mul hi (pow_le_pow_left₀ (norm_nonneg _) h3 2) (by positivity)
                (by positivity)
          _ = 16 * Real.pi ^ 2 * e ^ 2 := by ring
    rw [hgam, div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
    exact key
  have hap : closeAperture ((r : ℂ) * b) = 1 - r ^ 2 * ‖b‖ ^ 2 := by
    rw [closeAperture, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, mul_pow]
  have hap_pos : 0 < closeAperture ((r : ℂ) * b) := by
    rw [closeAperture]; nlinarith [norm_nonneg ((r : ℂ) * b)]
  have hap_ge : 2 * e ≤ closeAperture ((r : ℂ) * b) := by
    rw [hap]
    have hb2 : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
    nlinarith [mul_le_mul_of_nonneg_left hb2 (sq_nonneg r)]
  have hgsq := cauchy_gamma_sq hβ hrb
  have hgint : Integrable (fun y => ‖closeGamma ((r : ℂ) * b) (closePhase β y)‖ ^ 2) κ := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hgsq]
    exact (one_div_pos.2 hap_pos).ne'
  have hfun : (fun y => (Real.log ‖1 - c * closePhase β y‖ -
      Real.log ‖1 - b * closePhase β y‖) ^ 2) = fun y => (g (closePhase β y)).re ^ 2 := by
    funext y; rw [hre_eq]
  rw [hfun]
  refine ⟨hintre, ?_⟩
  rw [hEre]
  calc ∫ y, (g (closePhase β y)).im ^ 2 ∂κ
      ≤ ∫ y, 16 * Real.pi ^ 2 * e ^ 2 * ‖closeGamma ((r : ℂ) * b) (closePhase β y)‖ ^ 2 ∂κ :=
        integral_mono hintim (hgint.const_mul _) fun y => hpt _ (norm_closePhase hβ y)
    _ = 16 * Real.pi ^ 2 * e ^ 2 * (1 / closeAperture ((r : ℂ) * b)) := by
        rw [integral_const_mul, hgsq]
    _ ≤ 8 * Real.pi ^ 2 * e := by
        rw [mul_one_div, div_le_iff₀ hap_pos]
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg Real.pi) he0) (sub_nonneg.2 hap_ge)]

/-- Fatou's lemma: an a.e. limit of nonnegative integrable functions whose integrals are at most
`B` is integrable, with integral at most `B`. -/
private theorem lw_fatou {μ : Measure ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {B : ℝ}
    (hF : ∀ n, Integrable (F n) μ) (hF0 : ∀ n y, 0 ≤ F n y) (hFB : ∀ n, ∫ y, F n y ∂μ ≤ B)
    (hf : AEStronglyMeasurable f μ) (hf0 : ∀ y, 0 ≤ f y)
    (hlim : ∀ᵐ y ∂μ, Tendsto (fun n => F n y) atTop (𝓝 (f y))) :
    Integrable f μ ∧ ∫ y, f y ∂μ ≤ B := by
  have hB : 0 ≤ B := (integral_nonneg (hF0 0)).trans (hFB 0)
  have hlin : ∫⁻ y, ENNReal.ofReal (f y) ∂μ ≤ ENNReal.ofReal B := by
    calc ∫⁻ y, ENNReal.ofReal (f y) ∂μ
        = ∫⁻ y, liminf (fun n => ENNReal.ofReal (F n y)) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with y hy
          exact ((ENNReal.continuous_ofReal.tendsto _).comp hy).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal (F n y) ∂μ) atTop :=
          lintegral_liminf_le' fun n => (hF n).aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal B := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hF n) (ae_of_all _ (hF0 n))]
          exact ENNReal.ofReal_le_ofReal (hFB n)
  have hfi : Integrable f μ :=
    ⟨hf, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).2
      (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf]
  exact ENNReal.toReal_le_of_le_ofReal hB hlin

/-- The variance step of (41.4) for `|ξ| ≤ 1`, by Fatou from `rξ`, `r ↑ 1`:
`𝖤(log|1 − ξz| − log|1 − bz|)² ≤ 16π²|ξ − b|`. -/
private theorem lw_var {β : ℝ} (hβ : 0 < β) {b ξ : ℂ} (hb : ‖b‖ < 1) (hξ : ‖ξ‖ ≤ 1)
    (hξb : 4 * ‖ξ - b‖ ≤ 1) :
    Integrable (fun y => (Real.log ‖1 - ξ * closePhase β y‖ -
      Real.log ‖1 - b * closePhase β y‖) ^ 2) (cauchyMeasure 0 β.toNNReal) ∧
    ∫ y, (Real.log ‖1 - ξ * closePhase β y‖ - Real.log ‖1 - b * closePhase β y‖) ^ 2
      ∂(cauchyMeasure 0 β.toNNReal) ≤ 16 * Real.pi ^ 2 * ‖ξ - b‖ := by
  rcases eq_or_ne ξ b with h | h
  · subst h
    simp
  set δ := ‖ξ - b‖ with hδ
  have hδ0 : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 h)
  set r : ℕ → ℝ := fun n => 1 - δ / (n + 2) with hr
  have hr0 : ∀ n, 0 ≤ r n := by
    intro n
    have : δ / (n + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    simp only [hr]; linarith
  have hr1 : ∀ n, r n < 1 := by intro n; simp only [hr]; have : 0 < δ / (n + 2) := by positivity
                                linarith
  have hrδ : ∀ n, 1 - r n ≤ δ := by
    intro n
    simp only [hr, sub_sub_cancel]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [n.cast_nonneg (α := ℝ)]
  have hξn : ∀ n, ‖(r n : ℂ) * ξ‖ < 1 := by
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr0 n)]
    nlinarith [hr1 n, norm_nonneg ξ, hr0 n]
  have hξnb : ∀ n, ‖(r n : ℂ) * ξ - b‖ ≤ 2 * δ := by
    intro n
    have h1 : (r n : ℂ) * ξ - b = (ξ - b) - ((1 - r n : ℝ) : ℂ) * ξ := by push_cast; ring
    rw [h1]
    calc _ ≤ ‖ξ - b‖ + ‖((1 - r n : ℝ) : ℂ) * ξ‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr1 n])]
        nlinarith [hrδ n, norm_nonneg ξ, hr1 n]
  have hstrict := fun n => lw_var_strict hβ hb (hξn n) (by linarith [hξnb n])
  have hrt : Tendsto r atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := δ)).div_atTop
      (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [hr] using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  refine lw_fatou (F := fun n y => (Real.log ‖1 - (r n : ℂ) * ξ * closePhase β y‖ -
      Real.log ‖1 - b * closePhase β y‖) ^ 2) (fun n => (hstrict n).1) (fun n y => sq_nonneg _)
    (fun n => (hstrict n).2.trans (by nlinarith [hξnb n, Real.pi_pos]))
    (by unfold closePhase; fun_prop) (fun y => sq_nonneg _) ?_
  filter_upwards [lw_null hβ ξ⁻¹] with y hy
  have hne : 1 - ξ * closePhase β y ≠ 0 := by
    intro h0
    apply hy
    have h1 : ξ * closePhase β y = 1 := by linear_combination -h0
    have hξ0 : ξ ≠ 0 := by rintro rfl; simp at h1
    field_simp
    linear_combination h1
  have hc : ContinuousAt (fun t : ℝ => (Real.log ‖1 - (t : ℂ) * ξ * closePhase β y‖ -
      Real.log ‖1 - b * closePhase β y‖) ^ 2) 1 := by
    refine ContinuousAt.pow (ContinuousAt.sub (ContinuousAt.log ?_ ?_) continuousAt_const) 2
    · fun_prop
    · simpa using hne
  have := hc.tendsto.comp hrt
  simp only [Complex.ofReal_one, one_mul] at this
  exact this

/-- `log|1 − cz|` is integrable under the Cauchy law for `|c| ≤ 1`. -/
private theorem lw_log_int {β : ℝ} (hβ : 0 < β) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    Integrable (fun y => Real.log ‖1 - c * closePhase β y‖) (cauchyMeasure 0 β.toNNReal) := by
  set b : ℂ := (7 / 8 : ℂ) * c with hbdef
  have hnb : ‖b‖ = 7 / 8 * ‖c‖ := by
    rw [hbdef, norm_mul]; norm_num
  have hb : ‖b‖ < 1 := by rw [hnb]; linarith
  have hcb : 4 * ‖c - b‖ ≤ 1 := by
    have : c - b = (1 / 8 : ℂ) * c := by rw [hbdef]; ring
    rw [this, norm_mul]; norm_num; linarith
  obtain ⟨hi, -⟩ := lw_var hβ hb hc hcb
  have hLb : Integrable (fun y => Real.log ‖1 - b * closePhase β y‖)
      (cauchyMeasure 0 β.toNNReal) := by
    have hm : Measurable (fun y => Real.log ‖1 - b * closePhase β y‖) := by
      unfold closePhase; fun_prop
    refine lw_int_cont hβ (F := fun z => Real.log ‖1 - b * z‖) (fun z hz => ?_)
      hm.aestronglyMeasurable
    have hz' : ‖z‖ ≤ 1 := by simp at hz; exact hz.le
    have hne : ‖1 - b * z‖ ≠ 0 := by
      have := lw_re_pos hb hz'
      intro h0; rw [norm_eq_zero] at h0; rw [h0] at this; simp at this
    exact (ContinuousAt.log (f := fun z => ‖1 - b * z‖) (by fun_prop) hne).continuousWithinAt
  have hd : Integrable (fun y => Real.log ‖1 - c * closePhase β y‖ -
      Real.log ‖1 - b * closePhase β y‖) (cauchyMeasure 0 β.toNNReal) := by
    refine Integrable.mono' (hi.add (integrable_const 1)) (by unfold closePhase; fun_prop)
      (ae_of_all _ fun y => ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_abs (Real.log ‖1 - c * closePhase β y‖ - Real.log ‖1 - b * closePhase β y‖),
      abs_nonneg (Real.log ‖1 - c * closePhase β y‖ - Real.log ‖1 - b * closePhase β y‖)]
  convert hd.add hLb using 1
  funext y
  simp

end Circle

section Poisson

/-- `ϖ > 0` for `|b| < 1`. -/
private theorem lw_aperture_pos {b : ℂ} (hb : ‖b‖ < 1) : 0 < closeAperture b := by
  rw [closeAperture]; nlinarith [norm_nonneg b]

/-- `ϖ = 1 − b b̄` in `ℂ`. -/
private theorem lw_aperture_c (b : ℂ) : (closeAperture b : ℂ) = 1 - b * conj b := by
  rw [Complex.mul_conj, closeAperture, Complex.normSq_eq_norm_sq]; push_cast; ring

/-- `1 − bz ≠ 0` for `|b| < 1`, `|z| ≤ 1`. -/
private theorem lw_one_sub_ne {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - b * z ≠ 0 := by
  intro h; have := lw_re_pos hb hz; rw [h] at this; simp at this

/-- `U (1 − bz) = ϖ z`. -/
private theorem lw_U_mul {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) :
    closeU b z * (1 - b * z) = (closeAperture b : ℂ) * z := by
  rw [closeU, closeGamma, mul_assoc, div_mul_cancel₀ _ (lw_one_sub_ne hb hz)]

/-- On the unit circle `|U|² = ϖ P_{b̄}(z)`, with `P_w(z) = (1 − |w|²)/|z − w|²` the Poisson
kernel. -/
private theorem lw_U_sq {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) :
    ‖closeU b z‖ ^ 2 = closeAperture b * poissonKernel 0 (conj b) z := by
  have hD := lw_one_sub_ne hb hz.le
  have hn : ‖1 - b * z‖ ≠ 0 := norm_ne_zero_iff.2 hD
  rw [poissonKernel_def]
  simp only [sub_zero, Complex.norm_conj, hz, one_pow]
  rw [← lw_norm_one_sub hz, closeU, norm_mul, Complex.norm_real, closeGamma, norm_div, hz,
    Real.norm_of_nonneg (lw_aperture_pos hb).le, closeAperture]
  field_simp

/-- `𝖤_κ[|U|² F(z)] = ϖ · (Poisson average of `F` at `b̄`)` for Haar-distributed `z`. -/
private theorem lw_U_sq_avg {β : ℝ} (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ < 1) (F : ℂ → ℝ) :
    ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 * F (closePhase β y) ∂(cauchyMeasure 0 β.toNNReal) =
      closeAperture b * Real.circleAverage (poissonKernel 0 (conj b) • F) 0 1 := by
  rw [lw_haar hβ (fun z => ‖closeU b z‖ ^ 2 * F z), ← smul_eq_mul (a := closeAperture b),
    ← Real.circleAverage_smul]
  apply Real.circleAverage_congr_sphere
  intro z hz
  have hz' : ‖z‖ = 1 := by simpa using hz
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [lw_U_sq hb hz', Pi.mul_apply]
  ring

/-- Poisson–Jensen for a point `ρ` of the circle: `𝖤_κ[|U|² log|z − ρ|] = ϖ log|b̄ − ρ|`. -/
private theorem lw_poisson_log {β : ℝ} (hβ : 0 < β) {b ρ : ℂ} (hb : ‖b‖ < 1) (hρ : ‖ρ‖ = 1) :
    ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 * Real.log ‖closePhase β y - ρ‖
        ∂(cauchyMeasure 0 β.toNNReal) = closeAperture b * Real.log ‖conj b - ρ‖ := by
  rw [lw_U_sq_avg hβ hb (fun z => Real.log ‖z - ρ‖),
    circleAverage_poissonKernel_smul_log (by simpa using hρ) (by simpa using hb)]

/-- Poisson for the harmonic `log|1 − bz|`: `𝖤_κ[|U|² log|1 − bz|] = ϖ log ϖ`. -/
private theorem lw_poisson_logb {β : ℝ} (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ < 1) :
    ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 * Real.log ‖1 - b * closePhase β y‖
        ∂(cauchyMeasure 0 β.toNNReal) = closeAperture b * Real.log (closeAperture b) := by
  rw [lw_U_sq_avg hβ hb (fun z => Real.log ‖1 - b * z‖)]
  have hh : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖1 - b * z‖)
      (Metric.closedBall 0 1) := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    exact AnalyticAt.harmonicAt_log_norm (f := fun z => 1 - b * z) (by fun_prop)
      (lw_one_sub_ne hb hz')
  rw [hh.circleAverage_poissonKernel_smul (by simpa using hb)]
  congr 2
  rw [← lw_aperture_c, Complex.norm_real, Real.norm_of_nonneg (lw_aperture_pos hb).le]

/-- `𝖤_κ|U|² = ϖ` for Haar-distributed `z`. -/
private theorem lw_EU2 {β : ℝ} (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ < 1) :
    ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂(cauchyMeasure 0 β.toNNReal) = closeAperture b := by
  have hϖ := lw_aperture_pos hb
  have h : ∀ y, ‖closeU b (closePhase β y)‖ ^ 2 =
      closeAperture b ^ 2 * ‖closeGamma b (closePhase β y)‖ ^ 2 := by
    intro y
    rw [closeU, norm_mul, Complex.norm_real, Real.norm_of_nonneg hϖ.le, mul_pow]
  simp only [h]
  rw [integral_const_mul, cauchy_gamma_sq hβ hb]
  field_simp

/-- `𝖤_κ U = 0` for Haar-distributed `z`. -/
private theorem lw_EU {β : ℝ} (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ < 1) :
    ∫ y, closeU b (closePhase β y) ∂(cauchyMeasure 0 β.toNNReal) = 0 := by
  have h0 := closeMean_cauchy hβ hb
  unfold closeMean at h0
  simp only [hb.ne, ↓reduceIte] at h0
  simp only [closeU]
  rw [integral_const_mul, h0, mul_zero]

end Poisson

section Algebra

/-- `|z| = 1` in coordinates. -/
private theorem lw_sq_one {z : ℂ} (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h : ‖z‖ ^ 2 = 1 := by rw [hz]; norm_num
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  nlinarith

/-- `z z̄ = 1` on the unit circle. -/
private theorem lw_mul_conj {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp

/-- The numerator of `H` on the circle: `H |1 − bz|² = A − 2 Re(wz)` with `w = b + ϖv` and
`A = 1 + |w|² − ϖ²|v|²`. -/
private theorem lw_H_mul {b z v : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) :
    (1 - 2 * (closeU b z * v).re) * ‖1 - b * z‖ ^ 2 =
      (1 + ‖b + (closeAperture b : ℂ) * v‖ ^ 2 - closeAperture b ^ 2 * ‖v‖ ^ 2) -
        2 * ((b + (closeAperture b : ℂ) * v) * z).re := by
  set ϖ := closeAperture b with hϖ
  have hUD := lw_U_mul (z := z) hb hz.le
  have hre : (closeU b z * v).re * ‖1 - b * z‖ ^ 2 =
      ((ϖ : ℂ) * z * v * conj (1 - b * z)).re := by
    have : (ϖ : ℂ) * z * v * conj (1 - b * z) =
        closeU b z * v * ((1 - b * z) * conj (1 - b * z)) := by
      rw [← hUD]; ring
    rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_mul_ofReal]
  have hz2 := lw_sq_one hz
  rw [sub_mul, one_mul, mul_assoc, hre]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (b.re * b.re + b.im * b.im + 2 * ϖ * (v.re * b.re + v.im * b.im)) * hz2

/-- The Möbius variable `ζ = U − b̄ = (z − b̄)/(1 − bz)`: `ζ(1 − bz) = z − b̄`, `|ζ| = 1`. -/
private theorem lw_zeta {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) :
    (closeU b z - conj b) * (1 - b * z) = z - conj b ∧ ‖closeU b z - conj b‖ = 1 := by
  have hUD := lw_U_mul (z := z) hb hz.le
  have h1 : (closeU b z - conj b) * (1 - b * z) = z - conj b := by
    rw [sub_mul, hUD, lw_aperture_c]; ring
  refine ⟨h1, ?_⟩
  have hn : ‖1 - b * z‖ ≠ 0 := norm_ne_zero_iff.2 (lw_one_sub_ne hb hz.le)
  have h2 := congrArg norm h1
  rw [norm_mul, ← lw_norm_one_sub hz] at h2
  exact mul_right_cancel₀ hn (h2.trans (one_mul _).symm)

/-- `H ≥ 0` on the circle forces `m = 1 − 2 Re(b̄v) ≥ 2|v|`: at `z₁ = (c̄ + b̄)/(1 + bc̄)`,
`c = v/|v|`, one has `U(z₁) = c̄ + b̄` and `H(z₁) = m − 2|v|`. -/
private theorem lw_m_ge {b v : ℂ} (hb : ‖b‖ < 1) (hv : v ≠ 0)
    (hH : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ 1 - 2 * (closeU b z * v).re) :
    2 * ‖v‖ ≤ 1 - 2 * (conj b * v).re := by
  have hnv : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = v / ‖v‖ := ⟨_, rfl⟩
  have hcn : ‖c‖ = 1 := by
    rw [hc, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 hv)]
  have hcc : c * conj c = 1 := lw_mul_conj hcn
  have hcb : c + b ≠ 0 := by
    intro h0
    have : ‖b‖ = 1 := by rw [show b = -c by linear_combination h0, norm_neg, hcn]
    linarith
  have h1 : 1 + b * conj c = conj c * (c + b) := by linear_combination -hcc
  have hq : 1 + b * conj c ≠ 0 := by
    rw [h1]; exact mul_ne_zero (by
      intro h0; rw [h0, mul_zero] at hcc; exact zero_ne_one hcc) hcb
  have hq' : 1 + conj c * b ≠ 0 := by rwa [mul_comm]
  have hϖ : (closeAperture b : ℂ) ≠ 0 := by exact_mod_cast (lw_aperture_pos hb).ne'
  set z₁ : ℂ := (conj c + conj b) / (1 + b * conj c) with hz₁
  have hz₁n : ‖z₁‖ = 1 := by
    rw [hz₁, norm_div, h1, norm_mul, Complex.norm_conj, hcn, one_mul,
      show conj c + conj b = conj (c + b) by simp, Complex.norm_conj]
    exact div_self (norm_ne_zero_iff.2 hcb)
  have hD : 1 - b * z₁ = (closeAperture b : ℂ) / (1 + b * conj c) := by
    rw [hz₁, lw_aperture_c]
    field_simp
    ring
  have hU : closeU b z₁ = conj c + conj b := by
    rw [closeU, closeGamma, hD, hz₁]
    field_simp
  have h := hH z₁ hz₁n
  rw [hU] at h
  have hcv : (conj c * v).re = ‖v‖ := by
    rw [hc, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
    field_simp [norm_ne_zero_iff.2 hv]
  rw [add_mul, Complex.add_re, hcv] at h
  linarith

/-- For `|c| = 1` the factor `1 − cζ` vanishes only at `ρ = (1 + cb̄)/(b + c)` on the circle:
`(1 − cζ)(1 − bz) = −(b + c)(z − ρ)`, `|ρ| = 1` and `|b + c| |b̄ − ρ| = ϖ`. -/
private theorem lw_tail_factor {b c : ℂ} (hb : ‖b‖ < 1) (hc : ‖c‖ = 1) :
    b + c ≠ 0 ∧ ‖(1 + c * conj b) / (b + c)‖ = 1 ∧
      ‖b + c‖ * ‖conj b - (1 + c * conj b) / (b + c)‖ = closeAperture b ∧
      ∀ z : ℂ, ‖z‖ = 1 → (1 - c * (closeU b z - conj b)) * (1 - b * z) =
        -(b + c) * (z - (1 + c * conj b) / (b + c)) := by
  have hcc : c * conj c = 1 := lw_mul_conj hc
  have hq : b + c ≠ 0 := by
    intro h0
    have : ‖b‖ = 1 := by rw [show b = -c by linear_combination h0, norm_neg, hc]
    linarith
  have hnq : ‖b + c‖ ≠ 0 := norm_ne_zero_iff.2 hq
  refine ⟨hq, ?_, ?_, ?_⟩
  · have h1 : 1 + c * conj b = c * conj (b + c) := by
      rw [map_add, mul_add]; linear_combination -hcc
    rw [norm_div, h1, norm_mul, hc, one_mul, Complex.norm_conj]
    exact div_self hnq
  · rw [← norm_mul]
    have h1 : (b + c) * (conj b - (1 + c * conj b) / (b + c)) = -(closeAperture b : ℂ) := by
      rw [lw_aperture_c]; field_simp; ring
    rw [h1, norm_neg, Complex.norm_real, Real.norm_of_nonneg (lw_aperture_pos hb).le]
  · intro z hz
    have h1 := (lw_zeta hb hz).1
    have h2 : (1 - c * (closeU b z - conj b)) * (1 - b * z) =
        (1 - b * z) - c * ((closeU b z - conj b) * (1 - b * z)) := by ring
    rw [h2, h1]
    field_simp
    ring

/-- The pointwise bound behind the second line of (41.4): with `c = v/|v|` and `ζ = U − b̄`,
`H ≥ (1 + |v|)|1 − cζ|²/16`, hence `log₊((1 + |v|)/H) ≤ log 16 − 2 log|1 − cζ|`. -/
private theorem lw_tail_pt {b v c z : ℂ} (hb : ‖b‖ < 1) (hv : v ≠ 0) (hc : c = v / ‖v‖)
    (hz : ‖z‖ = 1) (hm : 2 * ‖v‖ ≤ 1 - 2 * (conj b * v).re)
    (hne : 1 - c * (closeU b z - conj b) ≠ 0) :
    Real.posLog ((1 + ‖v‖) / (1 - 2 * (closeU b z * v).re)) ≤
      Real.log 16 - 2 * Real.log ‖1 - c * (closeU b z - conj b)‖ := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hvc : v = (‖v‖ : ℂ) * c := by
    rw [hc]; field_simp [(by exact_mod_cast hnv.ne' : (‖v‖ : ℂ) ≠ 0)]
  have hcn : ‖c‖ = 1 := by
    rw [hc, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hnv.ne']
  set ζ := closeU b z - conj b with hζ
  have hζn : ‖ζ‖ = 1 := (lw_zeta hb hz).2
  have hcζ : ‖c * ζ‖ = 1 := by rw [norm_mul, hcn, hζn, one_mul]
  set sc := (c * ζ).re with hsc
  have hs1 : sc ≤ 1 := by rw [hsc]; exact (Complex.re_le_norm _).trans hcζ.le
  have hs2 : -1 ≤ sc := by
    have := Complex.abs_re_le_norm (c * ζ); rw [hcζ] at this; rw [hsc]; linarith [abs_le.1 this]
  set t := ‖1 - c * ζ‖ with ht
  have ht0 : 0 < t := norm_pos_iff.2 hne
  have ht2 : t ^ 2 = 2 - 2 * sc := by
    rw [ht, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq,
      hcζ, hsc]
    simp
    ring
  have htle : t ≤ 2 := by
    rw [ht]; calc ‖1 - c * ζ‖ ≤ ‖(1 : ℂ)‖ + ‖c * ζ‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hcζ]; norm_num
  set m := 1 - 2 * (conj b * v).re with hmdef
  have hm2 : 1 - 2 * ‖v‖ ≤ m := by
    have h1 : (conj b * v).re ≤ ‖v‖ := by
      calc (conj b * v).re ≤ ‖conj b * v‖ := Complex.re_le_norm _
        _ = ‖b‖ * ‖v‖ := by rw [norm_mul, Complex.norm_conj]
        _ ≤ ‖v‖ := by nlinarith [norm_nonneg v]
    rw [hmdef]; linarith
  have hHeq : 1 - 2 * (closeU b z * v).re = m - 2 * ‖v‖ * sc := by
    have : closeU b z * v = conj b * v + (‖v‖ : ℂ) * (c * ζ) := by
      rw [hζ]; linear_combination (closeU b z - conj b) * hvc
    rw [this, Complex.add_re, Complex.re_ofReal_mul, hmdef, hsc]
    ring
  have hHge : (1 + ‖v‖) * t ^ 2 / 16 ≤ 1 - 2 * (closeU b z * v).re := by
    rw [hHeq, ht2]
    rcases le_or_gt 0 sc with h | h
    · nlinarith
    · nlinarith
  have hHpos : 0 < 1 - 2 * (closeU b z * v).re :=
    lt_of_lt_of_le (by positivity) hHge
  have hX : (1 + ‖v‖) / (1 - 2 * (closeU b z * v).re) ≤ 16 / t ^ 2 := by
    rw [div_le_div_iff₀ hHpos (by positivity)]
    nlinarith
  have hXpos : 0 < (1 + ‖v‖) / (1 - 2 * (closeU b z * v).re) := by positivity
  have h16 : 1 ≤ 16 / t ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hlog : Real.log (16 / t ^ 2) = Real.log 16 - 2 * Real.log t := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  rw [Real.posLog_def, ← hlog]
  exact max_le (Real.log_nonneg h16) (Real.log_le_log hXpos hX)

/-- The factorization behind the first line of (41.4) when `|v| > 1/8`: there are `a ∈ [27/32, 1]`
with `1 − a ≤ 5ϖ|v|` and `|ξ| ≤ 1` with `|ξ − b| ≤ 8ϖ|v|` such that
`H(z)|1 − bz|² = a|1 − ξz|²` on the circle. -/
private theorem lw_factor {b v : ℂ} (hb : ‖b‖ < 1) (hv : 1 / 8 < ‖v‖)
    (hϖv : closeAperture b * ‖v‖ ≤ 1 / 32)
    (hH : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ 1 - 2 * (closeU b z * v).re) :
    ∃ a : ℝ, ∃ ξ : ℂ, 27 / 32 ≤ a ∧ a ≤ 1 ∧ 1 - a ≤ 5 * closeAperture b * ‖v‖ ∧ ‖ξ‖ ≤ 1 ∧
      ‖ξ - b‖ ≤ 8 * closeAperture b * ‖v‖ ∧ ∀ z : ℂ, ‖z‖ = 1 →
        (1 - 2 * (closeU b z * v).re) * ‖1 - b * z‖ ^ 2 = a * ‖1 - ξ * z‖ ^ 2 := by
  have hϖ := lw_aperture_pos hb
  set ϖ := closeAperture b with hϖdef
  have hv0 : 0 < ‖v‖ := by linarith
  have hϖ8 : ϖ < 8 * (ϖ * ‖v‖) := by nlinarith
  have hb2 : ‖b‖ ^ 2 = 1 - ϖ := by rw [hϖdef, closeAperture]; ring
  set w : ℂ := b + (ϖ : ℂ) * v with hw
  set W := ‖w‖ with hW
  have hW0 : 0 ≤ W := norm_nonneg _
  set A := 1 + W ^ 2 - ϖ ^ 2 * ‖v‖ ^ 2 with hA
  have hHmul : ∀ z : ℂ, ‖z‖ = 1 →
      (1 - 2 * (closeU b z * v).re) * ‖1 - b * z‖ ^ 2 = A - 2 * (w * z).re :=
    fun z hz => lw_H_mul hb hz
  have hs : ϖ * ‖v‖ ≤ 1 / 32 := hϖv
  have hs0 : 0 ≤ ϖ * ‖v‖ := by positivity
  have hAW : 2 * W ≤ A := by
    rcases eq_or_ne w 0 with h0 | h0
    · have : W = 0 := by rw [hW, h0, norm_zero]
      rw [hA, this]; nlinarith
    · have hWpos : 0 < W := norm_pos_iff.2 h0
      have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hWpos.ne'
      set z₀ : ℂ := conj w / (W : ℂ) with hz₀
      have hz₀n : ‖z₀‖ = 1 := by
        rw [hz₀, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hW0,
          div_self hWpos.ne']
      have hwz : (w * z₀).re = W := by
        have : w * z₀ = ((W ^ 2 / W : ℝ) : ℂ) := by
          rw [hz₀, mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        rw [this, Complex.ofReal_re]; field_simp
      have h1 := hHmul z₀ hz₀n
      have h2 := mul_nonneg (hH z₀ hz₀n) (sq_nonneg ‖1 - b * z₀‖)
      rw [h1, hwz] at h2
      linarith
  have hdisc : 0 ≤ A ^ 2 - 4 * W ^ 2 := by nlinarith
  set sq := Real.sqrt (A ^ 2 - 4 * W ^ 2) with hsq
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hsq2 : sq ^ 2 = A ^ 2 - 4 * W ^ 2 := Real.sq_sqrt hdisc
  set a := (A + sq) / 2 with ha
  have hroot : a ^ 2 + W ^ 2 = A * a := by rw [ha]; nlinarith [hsq2]
  have haW : W ≤ a := by rw [ha]; linarith
  have hWlow : (‖b‖ - ϖ * ‖v‖) ^ 2 ≤ W ^ 2 := by
    have h := abs_norm_sub_norm_le b (-((ϖ : ℂ) * v))
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hϖ.le, sub_neg_eq_add] at h
    rw [← sq_abs (‖b‖ - ϖ * ‖v‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hAlow : 2 - ϖ - 2 * (ϖ * ‖v‖) ≤ A := by
    rw [hA]; nlinarith [norm_nonneg b]
  have halow : 1 - 5 * (ϖ * ‖v‖) ≤ a := by rw [ha]; linarith
  have hWup : W ≤ ‖b‖ + ϖ * ‖v‖ := by
    rw [hW, hw]
    calc ‖b + (ϖ : ℂ) * v‖ ≤ ‖b‖ + ‖(ϖ : ℂ) * v‖ := norm_add_le _ _
      _ = ‖b‖ + ϖ * ‖v‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hϖ.le]
  have hW1 : W ≤ 1 := by
    by_contra h
    push_neg at h
    have h1 : (W - 1) ^ 2 ≥ (ϖ * ‖v‖) ^ 2 := by nlinarith
    have h2 : ϖ * ‖v‖ ≤ W - 1 := by nlinarith
    linarith
  have ha1 : a ≤ 1 := by
    have h2A : A ≤ 2 := by rw [hA]; nlinarith
    have : sq ≤ 2 - A := by nlinarith
    rw [ha]; linarith
  have ha27 : 27 / 32 ≤ a := by linarith
  have hapos : 0 < a := by linarith
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast hapos.ne'
  clear_value sq a A W
  refine ⟨a, w / a, ha27, ha1, by linarith, ?_, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hapos.le, div_le_one hapos, ← hW]
    exact haW
  · have h1 : w / a - b = (((1 - a : ℝ) : ℂ) * b + (ϖ : ℂ) * v) / a := by
      rw [hw]; field_simp; push_cast; ring
    rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonneg hapos.le, div_le_iff₀ hapos]
    calc ‖((1 - a : ℝ) : ℂ) * b + (ϖ : ℂ) * v‖ ≤ ‖((1 - a : ℝ) : ℂ) * b‖ + ‖(ϖ : ℂ) * v‖ :=
          norm_add_le _ _
      _ = (1 - a) * ‖b‖ + ϖ * ‖v‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hϖ.le]
      _ ≤ 8 * ϖ * ‖v‖ * a := by nlinarith [norm_nonneg b]
  · intro z hz
    rw [hHmul z hz]
    have h1 : 1 - w / a * z = ((a : ℂ) - w * z) / a := by field_simp
    rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonneg hapos.le, div_pow,
      Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (w * z),
      norm_mul, hz, mul_one, map_mul]
    have h2 : ((a : ℂ) * (conj w * conj z)).re = a * (w * z).re := by
      rw [← map_mul, Complex.re_ofReal_mul, Complex.conj_re]
    rw [h2, ← hW]
    have h3 : a * ((a * a + W ^ 2 - 2 * (a * (w * z).re)) / a ^ 2) =
        (a ^ 2 + W ^ 2) / a - 2 * (w * z).re := by
      field_simp
    rw [h3, hroot, mul_div_assoc, div_self hapos.ne', mul_one]

end Algebra

section Lines

/-- `|U| ≤ 2` on the unit circle. -/
private theorem lw_U_le {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) : ‖closeU b z‖ ≤ 2 := by
  have h := (lw_zeta hb hz).2
  calc ‖closeU b z‖ = ‖(closeU b z - conj b) + conj b‖ := by rw [sub_add_cancel]
    _ ≤ ‖closeU b z - conj b‖ + ‖conj b‖ := norm_add_le _ _
    _ ≤ 2 := by rw [h, Complex.norm_conj]; linarith

/-- `y ↦ U(z(y))` is measurable. -/
private theorem lw_meas_U (b : ℂ) (β : ℝ) : Measurable (fun y => closeU b (closePhase β y)) := by
  unfold closeU closeGamma closePhase; fun_prop

/-- The second line of (41.4) under any law `ν ≤ 2κ`:
`𝖤_ν[|U|² log₊((1 + |v|)/H)] ≤ 2 log 16 · ϖ` when `H ≥ 0` on the circle. -/
private theorem lw_line2 {β : ℝ} (hβ : 0 < β) {ν : Measure ℝ}
    (hdom : ν ≤ (2 : ℝ≥0∞) • cauchyMeasure 0 β.toNNReal) {b v : ℂ} (hb : ‖b‖ < 1)
    (hH : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ 1 - 2 * (closeU b z * v).re) :
    ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 *
        Real.posLog ((1 + ‖v‖) / (1 - 2 * (closeU b (closePhase β y) * v).re)) ∂ν ≤
      2 * Real.log 16 * closeAperture b := by
  have hϖ := lw_aperture_pos hb
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [norm_zero, add_zero, mul_zero, zero_re, sub_zero, div_one, Real.posLog_one,
      integral_zero]
    positivity
  set κ := cauchyMeasure 0 β.toNNReal with hκ
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = v / ‖v‖ := ⟨_, rfl⟩
  have hcn : ‖c‖ = 1 := by
    rw [hc, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hnv.ne']
  obtain ⟨hq, hρ, hqρ, hfac⟩ := lw_tail_factor hb hcn
  set ρ := (1 + c * conj b) / (b + c) with hρdef
  have hm := lw_m_ge hb hv hH
  have hZ : ∀ y, ‖closePhase β y‖ = 1 := norm_closePhase hβ
  set L : ℝ → ℝ := fun y => Real.log ‖1 - c * (closeU b (closePhase β y) - conj b)‖ with hL
  have hne : ∀ y, closePhase β y ≠ ρ → 1 - c * (closeU b (closePhase β y) - conj b) ≠ 0 := by
    intro y hy h0
    have h1 := hfac _ (hZ y)
    rw [h0, zero_mul] at h1
    exact mul_ne_zero (neg_ne_zero.2 hq) (sub_ne_zero.2 hy) h1.symm
  have hLeq : ∀ y, closePhase β y ≠ ρ → L y = Real.log ‖b + c‖ +
      Real.log ‖closePhase β y - ρ‖ - Real.log ‖1 - b * closePhase β y‖ := by
    intro y hy
    have hD := lw_one_sub_ne hb (hZ y).le
    have h2 : ‖1 - c * (closeU b (closePhase β y) - conj b)‖ =
        ‖b + c‖ * ‖closePhase β y - ρ‖ / ‖1 - b * closePhase β y‖ := by
      rw [eq_div_iff (norm_ne_zero_iff.2 hD), ← norm_mul, hfac _ (hZ y), norm_mul, norm_neg]
    simp only [hL]
    rw [h2, Real.log_div (mul_ne_zero (norm_ne_zero_iff.2 hq)
      (norm_ne_zero_iff.2 (sub_ne_zero.2 hy))) (norm_ne_zero_iff.2 hD),
      Real.log_mul (norm_ne_zero_iff.2 hq) (norm_ne_zero_iff.2 (sub_ne_zero.2 hy))]
  have hi1 : Integrable (fun y => Real.log ‖closePhase β y - ρ‖) κ := by
    have := lw_log_int hβ (c := conj ρ) (by rw [Complex.norm_conj, hρ])
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only
    rw [lw_norm_one_sub (hZ y), Complex.conj_conj]
  have hi2 : Integrable (fun y => Real.log ‖1 - b * closePhase β y‖) κ := lw_log_int hβ hb.le
  have hLae : L =ᵐ[κ] fun y => Real.log ‖b + c‖ + Real.log ‖closePhase β y - ρ‖ -
      Real.log ‖1 - b * closePhase β y‖ := by
    filter_upwards [lw_null hβ ρ] with y hy
    exact hLeq y hy
  have hLi : Integrable L κ := (((integrable_const _).add hi1).sub hi2).congr hLae.symm
  have hUm : AEStronglyMeasurable (fun y => ‖closeU b (closePhase β y)‖ ^ 2) κ :=
    ((lw_meas_U b β).norm.pow_const 2).aestronglyMeasurable
  have hU4 : ∀ y, ‖closeU b (closePhase β y)‖ ^ 2 ≤ 4 := by
    intro y
    nlinarith [lw_U_le hb (hZ y), norm_nonneg (closeU b (closePhase β y))]
  have hUb : ∀ᵐ y ∂κ, ‖‖closeU b (closePhase β y)‖ ^ 2‖ ≤ 4 := ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (by positivity)]; exact hU4 y
  have hmul : ∀ {f : ℝ → ℝ}, Integrable f κ →
      Integrable (fun y => ‖closeU b (closePhase β y)‖ ^ 2 * f y) κ :=
    fun hf => hf.bdd_mul hUm hUb
  set G : ℝ → ℝ := fun y => ‖closeU b (closePhase β y)‖ ^ 2 * (Real.log 16 - 2 * L y) with hG
  have hGi : Integrable G κ := hmul ((integrable_const _).sub (hLi.const_mul 2))
  have hL2 : ∀ y, L y ≤ Real.log 2 := by
    intro y
    simp only [hL]
    have hle : ‖1 - c * (closeU b (closePhase β y) - conj b)‖ ≤ 2 := by
      calc _ ≤ ‖(1 : ℂ)‖ + ‖c * (closeU b (closePhase β y) - conj b)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, norm_mul, hcn, (lw_zeta hb (hZ y)).2]; norm_num
    rcases eq_or_lt_of_le (norm_nonneg (1 - c * (closeU b (closePhase β y) - conj b))) with h | h
    · rw [← h, Real.log_zero]; exact (Real.log_pos (by norm_num)).le
    · exact Real.log_le_log h hle
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hG0 : ∀ y, 0 ≤ G y := by
    intro y
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ Real.log 16 - 2 * L y := by rw [h16]; linarith [hL2 y]
    positivity
  have hUL : ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 * L y ∂κ = 0 := by
    have hcongr : (fun y => ‖closeU b (closePhase β y)‖ ^ 2 * L y) =ᵐ[κ]
        fun y => ‖closeU b (closePhase β y)‖ ^ 2 * Real.log ‖b + c‖ +
          ‖closeU b (closePhase β y)‖ ^ 2 * Real.log ‖closePhase β y - ρ‖ -
          ‖closeU b (closePhase β y)‖ ^ 2 * Real.log ‖1 - b * closePhase β y‖ := by
      filter_upwards [hLae] with y hy
      rw [hy]; ring
    have hA : Integrable (fun y => ‖closeU b (closePhase β y)‖ ^ 2 * Real.log ‖b + c‖) κ :=
      hmul (integrable_const _)
    have hB : Integrable (fun y => ‖closeU b (closePhase β y)‖ ^ 2 *
        Real.log ‖closePhase β y - ρ‖) κ := hmul hi1
    have hAB : Integrable (fun y => ‖closeU b (closePhase β y)‖ ^ 2 * Real.log ‖b + c‖ +
        ‖closeU b (closePhase β y)‖ ^ 2 * Real.log ‖closePhase β y - ρ‖) κ := hA.add hB
    rw [integral_congr_ae hcongr, integral_sub hAB (hmul hi2), integral_add hA hB,
      integral_mul_const, lw_EU2 hβ hb, lw_poisson_log hβ hb hρ, lw_poisson_logb hβ hb]
    have hnq : ‖b + c‖ ≠ 0 := norm_ne_zero_iff.2 hq
    have hnr : ‖conj b - ρ‖ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hqρ; linarith
    have := congrArg Real.log hqρ
    rw [Real.log_mul hnq hnr] at this
    rw [← this]; ring
  have hEG : ∫ y, G y ∂κ = Real.log 16 * closeAperture b := by
    have h1 : G = fun y => Real.log 16 * ‖closeU b (closePhase β y)‖ ^ 2 -
        2 * (‖closeU b (closePhase β y)‖ ^ 2 * L y) := by
      funext y; simp only [hG]; ring
    have hUi : Integrable (fun y => ‖closeU b (closePhase β y)‖ ^ 2) κ :=
      Integrable.of_bound hUm 4 hUb
    rw [h1, integral_sub (hUi.const_mul _) ((hmul hLi).const_mul 2), integral_const_mul,
      integral_const_mul, lw_EU2 hβ hb, hUL]
    ring
  have hpt : ∀ᵐ y ∂ν, ‖closeU b (closePhase β y)‖ ^ 2 *
      Real.posLog ((1 + ‖v‖) / (1 - 2 * (closeU b (closePhase β y) * v).re)) ≤ G y := by
    filter_upwards [lw_ae_dom hdom (lw_null hβ ρ)] with y hy
    exact mul_le_mul_of_nonneg_left (lw_tail_pt hb hv hc (hZ y) hm (hne y hy)) (by positivity)
  calc _ ≤ ∫ y, G y ∂ν := integral_mono_of_nonneg (ae_of_all _ fun y => by
          have := Real.posLog_nonneg (x := (1 + ‖v‖) / (1 - 2 * (closeU b (closePhase β y) * v).re))
          positivity) (lw_int_dom hdom hGi) hpt
    _ ≤ 2 * ∫ y, G y ∂κ := lw_le_dom hdom hGi (ae_of_all _ hG0)
    _ = 2 * Real.log 16 * closeAperture b := by rw [hEG]; ring

/-- `|log(1 + x) − x| ≤ 2x²` and `log²(1 + x) ≤ 4x²` for `|x| ≤ 1/2`. -/
private theorem lw_log_taylor {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 ∧ Real.log (1 + x) ^ 2 ≤ 4 * x ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero, div_one,
    sub_neg_eq_add, abs_neg] at h
  have h1 : |x| ^ (1 + 1) / (1 - |x|) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith), show |x| ^ (1 + 1) = x ^ 2 by rw [sq_abs]]
    nlinarith [sq_nonneg x]
  have h2 : |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
    rw [show Real.log (1 + x) - x = -x + Real.log (1 + x) by ring]; linarith
  refine ⟨h2, ?_⟩
  have h3 : |Real.log (1 + x)| ≤ 2 * |x| := by
    have := abs_sub_abs_le_abs_sub (Real.log (1 + x)) x
    nlinarith [sq_abs x, abs_nonneg x]
  calc Real.log (1 + x) ^ 2 = |Real.log (1 + x)| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * |x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    _ = 4 * x ^ 2 := by rw [mul_pow, sq_abs]; norm_num

/-- The first line of (41.4) when `|v| ≤ 1/8`: `H ∈ [1/2, 3/2]`, and the Taylor expansion of
`log H` with `𝖤U = ϖμ`, `𝖤|U|² ≤ 2ϖ` gives `|𝖤 log H| + 𝖤 log²H ≤ (2C + 6)ϖ|v|` for `|μ| ≤ C`. -/
private theorem lw_line1_small {β : ℝ} (hβ : 0 < β) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {b v μ : ℂ} {Cμ : ℝ} (hb : ‖b‖ < 1) (hv : ‖v‖ ≤ 1 / 8)
    (hEU : ∫ y, closeU b (closePhase β y) ∂ν = (closeAperture b : ℂ) * μ)
    (hEU2 : ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂ν ≤ 2 * closeAperture b) (hμ : ‖μ‖ ≤ Cμ) :
    |∫ y, Real.log (1 - 2 * (closeU b (closePhase β y) * v).re) ∂ν| +
        ∫ y, Real.log (1 - 2 * (closeU b (closePhase β y) * v).re) ^ 2 ∂ν ≤
      (2 * Cμ + 6) * closeAperture b * ‖v‖ := by
  have hϖ := lw_aperture_pos hb
  have hv0 := norm_nonneg v
  have hUm := lw_meas_U b β
  have hU2 : ∀ y, ‖closeU b (closePhase β y)‖ ≤ 2 := fun y => lw_U_le hb (norm_closePhase hβ y)
  set X : ℝ → ℝ := fun y => -2 * (closeU b (closePhase β y) * v).re with hX
  have hXm : Measurable X := by
    simp only [hX]; exact measurable_const.mul (Complex.measurable_re.comp (hUm.mul_const v))
  have hXU : ∀ y, |X y| ≤ 2 * ‖closeU b (closePhase β y)‖ * ‖v‖ := by
    intro y
    simp only [hX, abs_mul, abs_neg, abs_two]
    have := (Complex.abs_re_le_norm (closeU b (closePhase β y) * v)).trans (norm_mul _ _).le
    linarith
  have hXb : ∀ y, |X y| ≤ 1 / 2 := by
    intro y; nlinarith [hXU y, hU2 y, norm_nonneg (closeU b (closePhase β y))]
  have hX2 : ∀ y, X y ^ 2 ≤ 4 * ‖v‖ ^ 2 * ‖closeU b (closePhase β y)‖ ^ 2 := by
    intro y
    have := pow_le_pow_left₀ (abs_nonneg _) (hXU y) 2
    rw [sq_abs] at this
    nlinarith
  have hH : ∀ y, 1 - 2 * (closeU b (closePhase β y) * v).re = 1 + X y := by
    intro y; simp only [hX]; ring
  simp only [hH]
  have hT := fun y => lw_log_taylor (hXb y)
  have hUi : Integrable (fun y => ‖closeU b (closePhase β y)‖ ^ 2) ν :=
    Integrable.of_bound (hUm.norm.pow_const 2).aestronglyMeasurable 4
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (by positivity)]
        nlinarith [hU2 y, norm_nonneg (closeU b (closePhase β y))])
  have hXi : Integrable X ν :=
    Integrable.of_bound hXm.aestronglyMeasurable (1 / 2) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hXb y)
  have hX2i : Integrable (fun y => X y ^ 2) ν :=
    Integrable.of_bound (hXm.pow_const 2).aestronglyMeasurable (1 / 4) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [hXb y, sq_abs (X y), abs_nonneg (X y)])
  have hlm : Measurable fun y => Real.log (1 + X y) := (measurable_const.add hXm).log
  have hli : Integrable (fun y => Real.log (1 + X y)) ν :=
    Integrable.of_bound hlm.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      have := (hT y).2
      nlinarith [hXb y, sq_abs (X y), abs_nonneg (X y), sq_abs (Real.log (1 + X y)),
        abs_nonneg (Real.log (1 + X y))])
  have hl2i : Integrable (fun y => Real.log (1 + X y) ^ 2) ν :=
    Integrable.mono' (hX2i.const_mul 4) (hlm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hT y).2)
  -- `𝖤X = −2 Re(v ϖ μ)`
  have hEX : |∫ y, X y ∂ν| ≤ 2 * Cμ * closeAperture b * ‖v‖ := by
    have hUvi : Integrable (fun y => closeU b (closePhase β y) * v) ν :=
      (Integrable.of_bound hUm.aestronglyMeasurable 2 (ae_of_all _ hU2)).mul_const v
    have h1 : ∫ y, X y ∂ν = -2 * ((closeAperture b : ℂ) * μ * v).re := by
      simp only [hX]
      rw [integral_const_mul]
      congr 1
      have := integral_re hUvi
      rw [show (∫ y, (closeU b (closePhase β y) * v).re ∂ν) =
        (∫ y, closeU b (closePhase β y) * v ∂ν).re from this, integral_mul_const, hEU]
    rw [h1, abs_mul, abs_neg, abs_two]
    have h2 : |((closeAperture b : ℂ) * μ * v).re| ≤ closeAperture b * Cμ * ‖v‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hϖ.le]
      gcongr
    nlinarith
  have hEX2 : ∫ y, X y ^ 2 ∂ν ≤ 8 * closeAperture b * ‖v‖ ^ 2 := by
    calc ∫ y, X y ^ 2 ∂ν ≤ ∫ y, 4 * ‖v‖ ^ 2 * ‖closeU b (closePhase β y)‖ ^ 2 ∂ν :=
          integral_mono hX2i (hUi.const_mul _) hX2
      _ = 4 * ‖v‖ ^ 2 * ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂ν := integral_const_mul _ _
      _ ≤ 4 * ‖v‖ ^ 2 * (2 * closeAperture b) := by gcongr
      _ = 8 * closeAperture b * ‖v‖ ^ 2 := by ring
  have hdiff : |∫ y, Real.log (1 + X y) ∂ν - ∫ y, X y ∂ν| ≤ 2 * (8 * closeAperture b * ‖v‖ ^ 2) := by
    rw [← integral_sub hli hXi]
    calc |∫ y, (Real.log (1 + X y) - X y) ∂ν| ≤ ∫ y, |Real.log (1 + X y) - X y| ∂ν :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, 2 * X y ^ 2 ∂ν := integral_mono (hli.sub hXi).abs (hX2i.const_mul 2)
          fun y => (hT y).1
      _ = 2 * ∫ y, X y ^ 2 ∂ν := integral_const_mul _ _
      _ ≤ _ := by gcongr
  have hE2 : ∫ y, Real.log (1 + X y) ^ 2 ∂ν ≤ 4 * (8 * closeAperture b * ‖v‖ ^ 2) := by
    calc ∫ y, Real.log (1 + X y) ^ 2 ∂ν ≤ ∫ y, 4 * X y ^ 2 ∂ν :=
          integral_mono hl2i (hX2i.const_mul 4) fun y => (hT y).2
      _ = 4 * ∫ y, X y ^ 2 ∂ν := integral_const_mul _ _
      _ ≤ _ := by gcongr
  have hv2 : closeAperture b * ‖v‖ ^ 2 ≤ closeAperture b * ‖v‖ / 8 := by
    have : ‖v‖ ^ 2 ≤ ‖v‖ / 8 := by nlinarith
    nlinarith
  have habs : |∫ y, Real.log (1 + X y) ∂ν| ≤
      |∫ y, X y ∂ν| + |∫ y, Real.log (1 + X y) ∂ν - ∫ y, X y ∂ν| := by
    have := abs_add_le (∫ y, X y ∂ν) (∫ y, Real.log (1 + X y) ∂ν - ∫ y, X y ∂ν)
    simpa using this
  nlinarith

/-- The first line of (41.4) when `|v| > 1/8`: with `H = a|1 − ξz|²/|1 − bz|²` on the circle,
Jensen gives `𝖤_κ log H = log a` and `𝖤_κ H = 1`, the variance step gives
`𝖤_κ log²H ≤ 2 log²a + 128π²|ξ − b|`, and `ν ≤ 2κ` transfers the nonnegative `H − 1 − log H`
and `log²H`. -/
private theorem lw_line1_large {β : ℝ} (hβ : 0 < β) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdom : ν ≤ (2 : ℝ≥0∞) • cauchyMeasure 0 β.toNNReal)
    {b v μ : ℂ} {Cμ : ℝ} (hb : ‖b‖ < 1) (hv : 1 / 8 < ‖v‖)
    (hϖv : closeAperture b * ‖v‖ ≤ 1 / 32)
    (hH : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ 1 - 2 * (closeU b z * v).re)
    (hEU : ∫ y, closeU b (closePhase β y) ∂ν = (closeAperture b : ℂ) * μ) (hμ : ‖μ‖ ≤ Cμ) :
    |∫ y, Real.log (1 - 2 * (closeU b (closePhase β y) * v).re) ∂ν| +
        ∫ y, Real.log (1 - 2 * (closeU b (closePhase β y) * v).re) ^ 2 ∂ν ≤
      (2 * Cμ + 40000) * closeAperture b * ‖v‖ := by
  have hϖ := lw_aperture_pos hb
  have hv0 : 0 < ‖v‖ := by linarith
  have hCμ : 0 ≤ Cμ := (norm_nonneg _).trans hμ
  obtain ⟨a, ξ, ha27, ha1, ha5, hξ1, hξb, hfac⟩ := lw_factor hb hv hϖv hH
  set ϖ := closeAperture b with hϖdef
  set κ := cauchyMeasure 0 β.toNNReal with hκ
  have hapos : 0 < a := by linarith
  have hZ := norm_closePhase hβ
  have hUm := lw_meas_U b β
  set Hf : ℝ → ℝ := fun y => 1 - 2 * (closeU b (closePhase β y) * v).re with hHf
  set Lξ : ℝ → ℝ := fun y => Real.log ‖1 - ξ * closePhase β y‖ with hLξ
  set Lb : ℝ → ℝ := fun y => Real.log ‖1 - b * closePhase β y‖ with hLb
  have hpos : ∀ y, closePhase β y ≠ ξ⁻¹ →
      0 < Hf y ∧ Real.log (Hf y) = Real.log a + 2 * Lξ y - 2 * Lb y := by
    intro y hy
    have hD := lw_one_sub_ne hb (hZ y).le
    have hN : 1 - ξ * closePhase β y ≠ 0 := by
      intro h0; apply hy
      have h1 : ξ * closePhase β y = 1 := by linear_combination -h0
      have hξ0 : ξ ≠ 0 := by rintro rfl; simp at h1
      field_simp; linear_combination h1
    have hnD : 0 < ‖1 - b * closePhase β y‖ := norm_pos_iff.2 hD
    have hnN : 0 < ‖1 - ξ * closePhase β y‖ := norm_pos_iff.2 hN
    have heq : Hf y = a * ‖1 - ξ * closePhase β y‖ ^ 2 / ‖1 - b * closePhase β y‖ ^ 2 := by
      rw [eq_div_iff (by positivity)]; exact hfac _ (hZ y)
    refine ⟨by rw [heq]; positivity, ?_⟩
    rw [heq, Real.log_div (by positivity) (by positivity), Real.log_mul hapos.ne' (by positivity),
      Real.log_pow, Real.log_pow]
    simp only [hLξ, hLb]
    push_cast; ring
  have hsq : ∀ y, Real.log (Hf y) ^ 2 ≤ 2 * Real.log a ^ 2 + 8 * (Lξ y - Lb y) ^ 2 := by
    intro y
    by_cases hy : closePhase β y = ξ⁻¹
    · have hξ0 : ξ ≠ 0 := by
        intro h; rw [h, _root_.inv_zero] at hy; have := hZ y; rw [hy, norm_zero] at this
        norm_num at this
      have hN : 1 - ξ * closePhase β y = 0 := by rw [hy, mul_inv_cancel₀ hξ0, sub_self]
      have hnD : ‖1 - b * closePhase β y‖ ^ 2 ≠ 0 := by
        have := norm_pos_iff.2 (lw_one_sub_ne hb (hZ y).le); positivity
      have h0 : Hf y = 0 := by
        have h1 := hfac _ (hZ y)
        rw [hN, norm_zero] at h1
        have h2 : Hf y * ‖1 - b * closePhase β y‖ ^ 2 = 0 := by
          rw [show Hf y * ‖1 - b * closePhase β y‖ ^ 2 = a * 0 ^ 2 from h1]; ring
        exact (mul_eq_zero.1 h2).resolve_right hnD
      rw [h0, Real.log_zero]; nlinarith [sq_nonneg (Real.log a), sq_nonneg (Lξ y - Lb y)]
    · rw [(hpos y hy).2]; nlinarith [sq_nonneg (Real.log a - 2 * (Lξ y - Lb y))]
  have hnull : ∀ᵐ y ∂κ, closePhase β y ≠ ξ⁻¹ := lw_null hβ ξ⁻¹
  have hLξi : Integrable Lξ κ := lw_log_int hβ hξ1
  have hLbi : Integrable Lb κ := lw_log_int hβ hb.le
  have hξb4 : 4 * ‖ξ - b‖ ≤ 1 := by nlinarith
  obtain ⟨hDi, hDle⟩ := lw_var hβ hb hξ1 hξb4
  have hlogae : (fun y => Real.log (Hf y)) =ᵐ[κ] fun y => Real.log a + 2 * Lξ y - 2 * Lb y := by
    filter_upwards [hnull] with y hy; exact (hpos y hy).2
  have hc1 : Integrable (fun y => Real.log a + 2 * Lξ y) κ :=
    (integrable_const _).add (hLξi.const_mul 2)
  have hlogκi : Integrable (fun y => Real.log (Hf y)) κ :=
    (hc1.sub (hLbi.const_mul 2)).congr hlogae.symm
  have hElog : ∫ y, Real.log (Hf y) ∂κ = Real.log a := by
    rw [integral_congr_ae hlogae, integral_sub hc1 (hLbi.const_mul 2),
      integral_add (integrable_const _) (hLξi.const_mul 2), integral_const_mul,
      integral_const_mul, lw_jensen hβ hξ1, lw_jensen hβ hb.le]
    simp
  have hHfm : Measurable Hf :=
    measurable_const.sub (measurable_const.mul (Complex.measurable_re.comp (hUm.mul_const v)))
  have hHfb : ∀ y, ‖Hf y‖ ≤ 1 + 4 * ‖v‖ := by
    intro y
    have h1 := (Complex.abs_re_le_norm (closeU b (closePhase β y) * v)).trans (norm_mul _ _).le
    have h2 := lw_U_le hb (hZ y)
    simp only [hHf, Real.norm_eq_abs]
    calc |1 - 2 * (closeU b (closePhase β y) * v).re|
        ≤ |(1 : ℝ)| + |2 * (closeU b (closePhase β y) * v).re| := abs_sub _ _
      _ ≤ 1 + 4 * ‖v‖ := by
          rw [abs_one, abs_mul, abs_two]; nlinarith [norm_nonneg v, norm_nonneg (closeU b (closePhase β y))]
  have hHfκ : Integrable Hf κ :=
    Integrable.of_bound hHfm.aestronglyMeasurable _ (ae_of_all _ hHfb)
  have hUiκ : Integrable (fun y => closeU b (closePhase β y)) κ :=
    Integrable.of_bound hUm.aestronglyMeasurable 2 (ae_of_all _ fun y => lw_U_le hb (hZ y))
  have hEHf : ∫ y, Hf y ∂κ = 1 := by
    have hre : ∫ y, (closeU b (closePhase β y) * v).re ∂κ = 0 := by
      have := integral_re (hUiκ.mul_const v)
      rw [show (∫ y, (closeU b (closePhase β y) * v).re ∂κ) =
        (∫ y, closeU b (closePhase β y) * v ∂κ).re from this, integral_mul_const, lw_EU hβ hb,
        zero_mul, zero_re]
    have hrei : Integrable (fun y => 2 * (closeU b (closePhase β y) * v).re) κ :=
      ((hUiκ.mul_const v).re).const_mul 2
    simp only [hHf]
    rw [integral_sub (integrable_const 1) hrei, integral_const_mul, hre]
    simp
  have hHf1κ : Integrable (fun y => Hf y - 1) κ := hHfκ.sub (integrable_const 1)
  have hφκ : Integrable (fun y => Hf y - 1 - Real.log (Hf y)) κ := hHf1κ.sub hlogκi
  have hφ0 : ∀ᵐ y ∂κ, 0 ≤ Hf y - 1 - Real.log (Hf y) := by
    filter_upwards [hnull] with y hy
    have := Real.log_le_sub_one_of_pos (hpos y hy).1; linarith
  have hEφκ : ∫ y, (Hf y - 1 - Real.log (Hf y)) ∂κ = -Real.log a := by
    rw [integral_sub hHf1κ hlogκi, integral_sub hHfκ (integrable_const 1), hEHf, hElog]
    simp
  have hEφν : ∫ y, (Hf y - 1 - Real.log (Hf y)) ∂ν ≤ 2 * -Real.log a := by
    have := lw_le_dom hdom hφκ hφ0; rwa [hEφκ] at this
  have hφν0 : 0 ≤ ∫ y, (Hf y - 1 - Real.log (Hf y)) ∂ν :=
    integral_nonneg_of_ae (lw_ae_dom hdom hφ0)
  have hHfν : Integrable Hf ν := lw_int_dom hdom hHfκ
  have hlogν : Integrable (fun y => Real.log (Hf y)) ν := lw_int_dom hdom hlogκi
  have hEHfν : |∫ y, Hf y ∂ν - 1| ≤ 2 * Cμ * ϖ * ‖v‖ := by
    have hUiν : Integrable (fun y => closeU b (closePhase β y) * v) ν :=
      (Integrable.of_bound hUm.aestronglyMeasurable 2
        (ae_of_all _ fun y => lw_U_le hb (hZ y))).mul_const v
    have hrei : Integrable (fun y => 2 * (closeU b (closePhase β y) * v).re) ν :=
      (hUiν.re).const_mul 2
    have h1 : ∫ y, Hf y ∂ν - 1 = -2 * ((ϖ : ℂ) * μ * v).re := by
      simp only [hHf]
      rw [integral_sub (integrable_const 1) hrei, integral_const_mul]
      have := integral_re hUiν
      rw [show (∫ y, (closeU b (closePhase β y) * v).re ∂ν) =
        (∫ y, closeU b (closePhase β y) * v ∂ν).re from this, integral_mul_const, hEU]
      simp
    rw [h1, abs_mul, abs_neg, abs_two]
    have h2 : |((ϖ : ℂ) * μ * v).re| ≤ ϖ * Cμ * ‖v‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hϖ.le]
      gcongr
    nlinarith
  have hElogν : ∫ y, Real.log (Hf y) ∂ν =
      (∫ y, Hf y ∂ν - 1) - ∫ y, (Hf y - 1 - Real.log (Hf y)) ∂ν := by
    have hHf1ν : Integrable (fun y => Hf y - 1) ν := hHfν.sub (integrable_const 1)
    rw [integral_sub hHf1ν hlogν, integral_sub hHfν (integrable_const 1)]
    simp
  have hloga0 : Real.log a ≤ 0 := Real.log_nonpos hapos.le ha1
  have hloga : -Real.log a ≤ 6 * ϖ * ‖v‖ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.2 hapos)
    rw [Real.log_inv] at h
    have h2 : a⁻¹ - 1 ≤ 6 * ϖ * ‖v‖ := by
      rw [inv_eq_one_div, div_sub_one hapos.ne', div_le_iff₀ hapos]; nlinarith
    linarith
  have hDm : Measurable fun y => Real.log (Hf y) ^ 2 := hHfm.log.pow_const 2
  have hbound : Integrable (fun y => 2 * Real.log a ^ 2 + 8 * (Lξ y - Lb y) ^ 2) κ :=
    (integrable_const _).add (hDi.const_mul 8)
  have hl2κi : Integrable (fun y => Real.log (Hf y) ^ 2) κ :=
    Integrable.mono' hbound hDm.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq y)
  have hEl2κ : ∫ y, Real.log (Hf y) ^ 2 ∂κ ≤
      2 * Real.log a ^ 2 + 8 * (16 * Real.pi ^ 2 * ‖ξ - b‖) := by
    calc ∫ y, Real.log (Hf y) ^ 2 ∂κ ≤ ∫ y, (2 * Real.log a ^ 2 + 8 * (Lξ y - Lb y) ^ 2) ∂κ :=
          integral_mono hl2κi hbound hsq
      _ = 2 * Real.log a ^ 2 + 8 * ∫ y, (Lξ y - Lb y) ^ 2 ∂κ := by
          have h8 : Integrable (fun y => 8 * (Lξ y - Lb y) ^ 2) κ := hDi.const_mul 8
          rw [integral_add (integrable_const _) h8, integral_const_mul (8 : ℝ)]
          simp
      _ ≤ _ := by gcongr
  have hEl2ν : ∫ y, Real.log (Hf y) ^ 2 ∂ν ≤ 2 * ∫ y, Real.log (Hf y) ^ 2 ∂κ :=
    lw_le_dom hdom hl2κi (ae_of_all _ fun y => sq_nonneg _)
  have hπ : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have hla2 : Real.log a ^ 2 ≤ 36 * (ϖ * ‖v‖) ^ 2 := by nlinarith
  have hs : ϖ * ‖v‖ ≤ 1 / 32 := hϖv
  have hs0 : 0 ≤ ϖ * ‖v‖ := by positivity
  have habs : |∫ y, Real.log (Hf y) ∂ν| ≤ 2 * Cμ * ϖ * ‖v‖ + 2 * (6 * ϖ * ‖v‖) := by
    rw [hElogν]
    calc _ ≤ |∫ y, Hf y ∂ν - 1| + |∫ y, (Hf y - 1 - Real.log (Hf y)) ∂ν| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg hφν0]; linarith
  have hξb' : ‖ξ - b‖ ≤ 8 * (ϖ * ‖v‖) := by linarith
  change |∫ y, Real.log (Hf y) ∂ν| + ∫ y, Real.log (Hf y) ^ 2 ∂ν ≤ _
  have h16 : Real.pi ^ 2 * ‖ξ - b‖ ≤ 16 * (8 * (ϖ * ‖v‖)) :=
    mul_le_mul hπ hξb' (norm_nonneg _) (by norm_num)
  nlinarith

end Lines

/-- (41.4), for a closure with `ϖ ≤ 1/8`, `ϖ|v| ≤ 1/32` and `H = 1 − 2 Re(Uv) ≥ 0` on
the circle: `|𝖤 log H| + 𝖤|log H|² ≤ Cϖ|v|` and `𝖤[|U|² log₊((1 + |v|)/H)] ≤ Cϖ`. -/
theorem log_weight_moments {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ c₀ → ∀ b v : ℂ,
      ‖b‖ < 1 → closeAperture b ≤ 1 / 8 → closeAperture b * ‖v‖ ≤ 1 / 32 →
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ 1 - 2 * (closeU b z * v).re) →
      |∫ y, Real.log (1 - 2 * (closeU b (closePhase β y) * v).re) ∂shiftLaw χ Λ β.toNNReal| +
          ∫ y, Real.log (1 - 2 * (closeU b (closePhase β y) * v).re) ^ 2
            ∂shiftLaw χ Λ β.toNNReal ≤ C * closeAperture b * ‖v‖ ∧
        ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 *
            Real.posLog ((1 + ‖v‖) / (1 - 2 * (closeU b (closePhase β y) * v).re))
          ∂shiftLaw χ Λ β.toNNReal ≤ C * closeAperture b := by
  obtain ⟨c₁, Cμ, hc₁, hCμ, hang⟩ := angular_moments hχ
  obtain ⟨c₂, hc₂, hUmom⟩ := close_U_moments hχ
  refine ⟨min (min c₁ c₂) (1 / 2), 2 * Cμ + 40000, by positivity, by positivity, ?_⟩
  intro β Λ hβ hΛ hw b v hb _ hϖv hH
  have hw1 : β / Λ ≤ c₁ := hw.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hw2 : β / Λ ≤ c₂ := hw.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hw3 : β / Λ ≤ 1 / 2 := hw.trans (min_le_right _ _)
  obtain ⟨hprob, hdom⟩ := lw_dom hχ hβ hΛ hw3
  have hμ := (hang β Λ hβ hΛ hw1 b hb).2.1
  obtain ⟨-, hEU, -, hEU2⟩ := hUmom β Λ hβ hΛ hw2 b hb
  have hϖ := lw_aperture_pos hb
  refine ⟨?_, ?_⟩
  · rcases le_or_gt ‖v‖ (1 / 8) with hv | hv
    · calc _ ≤ (2 * Cμ + 6) * closeAperture b * ‖v‖ := lw_line1_small hβ hb hv hEU hEU2 hμ
        _ ≤ _ := by gcongr; linarith
    · exact lw_line1_large hβ hdom hb hv hϖv hH hEU hμ
  · calc _ ≤ 2 * Real.log 16 * closeAperture b := lw_line2 hβ hdom hb hH
      _ ≤ _ := by
        have : Real.log 16 < 16 :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans_lt (by norm_num)
        gcongr
        nlinarith

end Anderson2D.Variation
