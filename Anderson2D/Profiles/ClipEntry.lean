module

public import Anderson2D.Profiles.ClipEntropy

/-!
# One copy and one entry of the clipped entropy, (43.30)

The mean of the clipped entry over one closure at a mark, with the intermediate row argument
and the exact new link ratio, (43.30).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

section Entry

/-- `L(q) = log(1 + (1 + A)q) − log(1 + q)` where both affine functions are positive. -/
private theorem cle_logL_eq' {A q : ℝ} (h1 : 0 < 1 + q) (h2 : 0 < 1 + (1 + A) * q) :
    logL A q = Real.log (1 + (1 + A) * q) - Real.log (1 + q) := by
  have h3 : 1 + A * q / (1 + q) = (1 + (1 + A) * q) / (1 + q) := by
    field_simp; ring
  rw [logL, h3, Real.log_div h2.ne' h1.ne']

/-- `L(q) = log(1 + (1 + A)q) − log(1 + q)` for `q ≥ 0`. -/
private theorem cle_logL_eq {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) :
    logL A q = Real.log (1 + (1 + A) * q) - Real.log (1 + q) :=
  cle_logL_eq' (by linarith) (by nlinarith)

/-- `0 ≤ 1/(1 + a) − 1/(1 + (1 + A)a) ≤ 1` for `a ≥ 0`: this is `a L'(a)`. -/
private theorem cle_lam_mem {A a : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) :
    0 ≤ 1 / (1 + a) - 1 / (1 + (1 + A) * a) ∧ 1 / (1 + a) - 1 / (1 + (1 + A) * a) ≤ 1 := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 + (1 + A) * a := by nlinarith
  constructor
  · rw [sub_nonneg]
    exact one_div_le_one_div_of_le h1 (by nlinarith)
  · have : 1 / (1 + a) ≤ 1 := by rw [div_le_one h1]; linarith
    have : 0 ≤ 1 / (1 + (1 + A) * a) := by positivity
    linarith

/-- The derivative of `F_H` at `x ≥ 0`: `F_H'(x) = L(x/H) + λ(x/H)` with
`λ(q) = 1/(1 + q) − 1/(1 + (1 + A)q)`. -/
private theorem cle_hasDerivAt {A H x : ℝ} (hA : 0 ≤ A) (hH : 0 < H) (hx : 0 ≤ x) :
    HasDerivAt (entryF A H)
      (logL A (x / H) + (1 / (1 + x / H) - 1 / (1 + (1 + A) * (x / H)))) x := by
  set c := 1 + A with hc
  have hc1 : 1 ≤ c := by linarith
  have hp1 : 0 < 1 + x / H := by positivity
  have hp2 : 0 < 1 + c * (x / H) := by positivity
  have hev : (fun t => t * (Real.log (1 + c * (t / H)) - Real.log (1 + t / H))) =ᶠ[𝓝 x]
      entryF A H := by
    have h1 : {t : ℝ | 0 < 1 + t / H} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hp1
    have h2 : {t : ℝ | 0 < 1 + c * (t / H)} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hp2
    filter_upwards [h1, h2] with t ht1 ht2
    rw [entryF, cle_logL_eq' ht1 ht2]
  have hd : HasDerivAt (fun t => t * (Real.log (1 + c * (t / H)) - Real.log (1 + t / H)))
      (1 * (Real.log (1 + c * (x / H)) - Real.log (1 + x / H)) +
        x * (c * (1 / H) / (1 + c * (x / H)) - (1 / H) / (1 + x / H))) x := by
    apply (hasDerivAt_id' x).mul
    apply HasDerivAt.sub
    · exact ((((hasDerivAt_id' x).div_const H).const_mul c).const_add 1).log hp2.ne'
    · exact (((hasDerivAt_id' x).div_const H).const_add 1).log hp1.ne'
  refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [cle_logL_eq' hp1 hp2, ← hc]
  generalize Real.log (1 + c * (x / H)) = L1
  generalize Real.log (1 + x / H) = L2
  field_simp
  ring

/-- `‖w + Δ‖² = ‖w‖² + 2 Re(w̄Δ) + ‖Δ‖²` and `(2 Re(w̄Δ))² ≤ 4‖w‖²‖Δ‖²`. -/
private theorem cle_norm_add (w Δ : ℂ) :
    ‖w + Δ‖ ^ 2 = ‖w‖ ^ 2 + 2 * (starRingEnd ℂ w * Δ).re + ‖Δ‖ ^ 2 ∧
      (2 * (starRingEnd ℂ w * Δ).re) ^ 2 ≤ 4 * ‖w‖ ^ 2 * ‖Δ‖ ^ 2 := by
  constructor
  · rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
    simp [Complex.mul_re]
    ring
  · have h := Complex.abs_re_le_norm (starRingEnd ℂ w * Δ)
    rw [norm_mul, Complex.norm_conj] at h
    have h2 : (starRingEnd ℂ w * Δ).re ^ 2 ≤ (‖w‖ * ‖Δ‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith

end Entry

section Phase

open ComplexConjugate

section Haar

/-- Under the Cauchy law of scale `β`, the average of `F(z)`, `z = (y + iβ)/(y − iβ)`, is the
circle average of `F` (§37.2.2). -/
private theorem cle_haar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {β : ℝ}
    (hβ : 0 < β) (F : ℂ → E) :
    ∫ y, F (closePhase β y) ∂(cauchyMeasure 0 β.toNNReal) = Real.circleAverage F 0 1 := by
  rw [haar_closePhase_integral hβ, Real.circleAverage_def]
  congr 2
  ext θ
  simp [circleMap]

/-- The phase `z = (y + iβ)/(y − iβ)` is injective in `y`. -/
private theorem cle_closePhase_inj {β : ℝ} (hβ : 0 < β) : Function.Injective (closePhase β) := by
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
private theorem cle_null {β : ℝ} (hβ : 0 < β) (z₀ : ℂ) :
    ∀ᵐ y ∂(cauchyMeasure 0 β.toNNReal), closePhase β y ≠ z₀ := by
  have hβ0 : β.toNNReal ≠ 0 := by simpa using hβ
  have hsub : (closePhase β ⁻¹' {z₀}).Subsingleton := by
    intro y₁ h₁ y₂ h₂
    exact cle_closePhase_inj hβ (h₁.trans h₂.symm)
  have h0 : volume (closePhase β ⁻¹' {z₀}) = 0 := hsub.countable.measure_zero _
  rw [cauchyMeasure_of_scale_ne_zero 0 hβ0]
  have := withDensity_absolutelyContinuous (μ := volume) (cauchyPDF 0 β.toNNReal) h0
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact this

/-- The Cauchy law of scale `β` gives mass at least `1/2` to `[-t, t]` when `t ≥ β`. -/
private theorem cle_cauchy_Icc {β t : ℝ} (hβ : 0 < β) (ht : β ≤ t) :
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
private theorem cle_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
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
private theorem cle_dom (hχ : IsShiftCutoff χ) {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ)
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
          exact ENNReal.ofReal_le_ofReal (cle_chi_mem hχ _).2
      _ = κ s := by simp
  have hhalf : β ≤ Λ / 2 := by
    rw [div_le_iff₀ hΛ] at hw; linarith
  have hWge : ENNReal.ofReal (1 / 2) ≤ W Set.univ := by
    calc ENNReal.ofReal (1 / 2) ≤ κ (Set.Icc (-(Λ / 2)) (Λ / 2)) := cle_cauchy_Icc hβ hhalf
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
private theorem cle_int_dom (h : ν ≤ (2 : ℝ≥0∞) • κ) {f : ℝ → ℝ} (hf : Integrable f κ) :
    Integrable f ν :=
  (hf.smul_measure (by simp)).mono_measure h

/-- Almost sure statements pass from `κ` to `ν ≤ 2κ`. -/
private theorem cle_ae_dom (h : ν ≤ (2 : ℝ≥0∞) • κ) {p : ℝ → Prop} (hp : ∀ᵐ y ∂κ, p y) :
    ∀ᵐ y ∂ν, p y :=
  (Measure.absolutelyContinuous_of_le_smul h).ae_le hp

end Domination

section Circle

/-- A function continuous on the unit circle, composed with the phase, is integrable under the
Cauchy law. -/
private theorem cle_int_cont {E : Type*} [NormedAddCommGroup E] {β : ℝ} (hβ : 0 < β) {F : ℂ → E}
    (hF : ContinuousOn F (Metric.sphere 0 1))
    (hm : AEStronglyMeasurable (fun y => F (closePhase β y)) (cauchyMeasure 0 β.toNNReal)) :
    Integrable (fun y => F (closePhase β y)) (cauchyMeasure 0 β.toNNReal) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hF
  exact Integrable.of_bound hm M (ae_of_all _ fun y => hM _ (by simp [norm_closePhase hβ y]))

/-- On the unit circle, `|1 − cz| = |z − c̄|`. -/
private theorem cle_norm_one_sub {c z : ℂ} (hz : ‖z‖ = 1) : ‖1 - c * z‖ = ‖z - conj c‖ := by
  have hzz : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have h : 1 - c * z = z * (conj z - c) := by
    rw [mul_sub, hzz]; ring
  rw [h, norm_mul, hz, one_mul, ← Complex.norm_conj]
  simp

/-- `Re(1 − az) > 0` for `|a| < 1`, `|z| ≤ 1`. -/
private theorem cle_re_pos {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 0 < (1 - a * z).re := by
  have h1 : (a * z).re ≤ ‖a * z‖ := Complex.re_le_norm _
  have h2 : ‖a * z‖ < 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg z]
  simp only [sub_re, one_re]
  linarith

/-- The variance step of (41.4) for `|c| < 1`: with `g = log(1 − cz) − log(1 − bz)`, the
holomorphic `g²` has circle average `g(0)² = 0`, so `𝖤(Re g)² = 𝖤(Im g)²`, and
`|Im g| ≤ min(π, 3|c − b||γ_b|/2)` gives `𝖤(log|1 − cz| − log|1 − bz|)² ≤ 8π²|c − b|`. -/
private theorem cle_var_strict {β : ℝ} (hβ : 0 < β) {b c : ℂ} (hb : ‖b‖ < 1) (hc : ‖c‖ < 1)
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
    · exact DifferentiableAt.clog (by fun_prop) (mem_slitPlane_iff.2 (Or.inl (cle_re_pos hc hz')))
    · exact DifferentiableAt.clog (by fun_prop) (mem_slitPlane_iff.2 (Or.inl (cle_re_pos hb hz')))
  have hdg2 : DifferentiableOn ℂ (fun z => g z ^ 2) (Metric.closedBall 0 1) := hdg.pow 2
  have hmean : Real.circleAverage (fun z => g z ^ 2) 0 1 = 0 := by
    have h := (hdg2.diffContOnCl_ball (c := (0 : ℂ)) (R := |1|) (by simp)).circleAverage
    rw [h]
    simp [hg]
  have hcont : ContinuousOn g (Metric.sphere 0 1) :=
    hdg.continuousOn.mono Metric.sphere_subset_closedBall
  have hmg : Measurable g := by rw [hg]; fun_prop
  have hmz : Measurable (closePhase β) := by unfold closePhase; fun_prop
  have hint2 : Integrable (fun y => g (closePhase β y) ^ 2) κ :=
    cle_int_cont hβ (hdg2.continuousOn.mono Metric.sphere_subset_closedBall)
      ((hmg.pow_const 2).comp hmz).aestronglyMeasurable
  have hintre : Integrable (fun y => (g (closePhase β y)).re ^ 2) κ :=
    cle_int_cont hβ (F := fun z => (g z).re ^ 2)
      ((Complex.continuous_re.comp_continuousOn hcont).pow 2)
      (((Complex.measurable_re.comp hmg).pow_const 2).comp hmz).aestronglyMeasurable
  have hintim : Integrable (fun y => (g (closePhase β y)).im ^ 2) κ :=
    cle_int_cont hβ (F := fun z => (g z).im ^ 2)
      ((Complex.continuous_im.comp_continuousOn hcont).pow 2)
      (((Complex.measurable_im.comp hmg).pow_const 2).comp hmz).aestronglyMeasurable
  have hEre : ∫ y, (g (closePhase β y)).re ^ 2 ∂κ = ∫ y, (g (closePhase β y)).im ^ 2 ∂κ := by
    have h0 : ∫ y, (g (closePhase β y) ^ 2).re ∂κ = 0 := by
      have h := integral_re hint2
      rw [show (∫ y, (g (closePhase β y) ^ 2).re ∂κ) = (∫ y, g (closePhase β y) ^ 2 ∂κ).re
        from h, cle_haar hβ (fun z => g z ^ 2), hmean, zero_re]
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
      have := cle_re_pos ha hz1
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
      have h1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (cle_re_pos hc hz1))
      have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (cle_re_pos hb hz1))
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
      · push Not at hcase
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
private theorem cle_fatou {μ : Measure ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {B : ℝ}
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
private theorem cle_var {β : ℝ} (hβ : 0 < β) {b ξ : ℂ} (hb : ‖b‖ < 1) (hξ : ‖ξ‖ ≤ 1)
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
  have hstrict := fun n => cle_var_strict hβ hb (hξn n) (by linarith [hξnb n])
  have hrt : Tendsto r atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := δ)).div_atTop
      (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [hr] using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  refine cle_fatou (F := fun n y => (Real.log ‖1 - (r n : ℂ) * ξ * closePhase β y‖ -
      Real.log ‖1 - b * closePhase β y‖) ^ 2) (fun n => (hstrict n).1) (fun n y => sq_nonneg _)
    (fun n => (hstrict n).2.trans (by nlinarith [hξnb n, Real.pi_pos]))
    (by unfold closePhase; fun_prop) (fun y => sq_nonneg _) ?_
  filter_upwards [cle_null hβ ξ⁻¹] with y hy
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

end Circle

section Poisson

/-- `ϖ > 0` for `|b| < 1`. -/
private theorem cle_aperture_pos {b : ℂ} (hb : ‖b‖ < 1) : 0 < closeAperture b := by
  rw [closeAperture]; nlinarith [norm_nonneg b]

/-- `ϖ = 1 − b b̄` in `ℂ`. -/
private theorem cle_aperture_c (b : ℂ) : (closeAperture b : ℂ) = 1 - b * conj b := by
  rw [Complex.mul_conj, closeAperture, Complex.normSq_eq_norm_sq]; push_cast; ring

/-- `1 − bz ≠ 0` for `|b| < 1`, `|z| ≤ 1`. -/
private theorem cle_one_sub_ne {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - b * z ≠ 0 := by
  intro h; have := cle_re_pos hb hz; rw [h] at this; simp at this

/-- `U (1 − bz) = ϖ z`. -/
private theorem cle_U_mul {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) :
    closeU b z * (1 - b * z) = (closeAperture b : ℂ) * z := by
  rw [closeU, closeGamma, mul_assoc, div_mul_cancel₀ _ (cle_one_sub_ne hb hz)]

end Poisson

section Algebra

/-- `|z| = 1` in coordinates. -/
private theorem cle_sq_one {z : ℂ} (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h : ‖z‖ ^ 2 = 1 := by rw [hz]; norm_num
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  nlinarith


/-- The numerator of `H` on the circle: `H |1 − bz|² = A − 2 Re(wz)` with `w = b + ϖv` and
`A = 1 + |w|² − ϖ²|v|²`. -/
private theorem cle_H_mul {b z v : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) :
    (1 - 2 * (closeU b z * v).re) * ‖1 - b * z‖ ^ 2 =
      (1 + ‖b + (closeAperture b : ℂ) * v‖ ^ 2 - closeAperture b ^ 2 * ‖v‖ ^ 2) -
        2 * ((b + (closeAperture b : ℂ) * v) * z).re := by
  set ϖ := closeAperture b with hϖ
  have hUD := cle_U_mul (z := z) hb hz.le
  have hre : (closeU b z * v).re * ‖1 - b * z‖ ^ 2 =
      ((ϖ : ℂ) * z * v * conj (1 - b * z)).re := by
    have : (ϖ : ℂ) * z * v * conj (1 - b * z) =
        closeU b z * v * ((1 - b * z) * conj (1 - b * z)) := by
      rw [← hUD]; ring
    rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_mul_ofReal]
  have hz2 := cle_sq_one hz
  rw [sub_mul, one_mul, mul_assoc, hre]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (b.re * b.re + b.im * b.im + 2 * ϖ * (v.re * b.re + v.im * b.im)) * hz2

/-- The Möbius variable `ζ = U − b̄ = (z − b̄)/(1 − bz)`: `ζ(1 − bz) = z − b̄`, `|ζ| = 1`. -/
private theorem cle_zeta {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) :
    (closeU b z - conj b) * (1 - b * z) = z - conj b ∧ ‖closeU b z - conj b‖ = 1 := by
  have hUD := cle_U_mul (z := z) hb hz.le
  have h1 : (closeU b z - conj b) * (1 - b * z) = z - conj b := by
    rw [sub_mul, hUD, cle_aperture_c]; ring
  refine ⟨h1, ?_⟩
  have hn : ‖1 - b * z‖ ≠ 0 := norm_ne_zero_iff.2 (cle_one_sub_ne hb hz.le)
  have h2 := congrArg norm h1
  rw [norm_mul, ← cle_norm_one_sub hz] at h2
  exact mul_right_cancel₀ hn (h2.trans (one_mul _).symm)

/-- The factorization behind the first line of (41.4) when `|v| > 1/8`: there are `a ∈ [27/32, 1]`
with `1 − a ≤ 5ϖ|v|` and `|ξ| ≤ 1` with `|ξ − b| ≤ 8ϖ|v|` such that
`H(z)|1 − bz|² = a|1 − ξz|²` on the circle. -/
private theorem cle_factor {b v : ℂ} (hb : ‖b‖ < 1) (hv : 1 / 8 < ‖v‖)
    (hϖv : closeAperture b * ‖v‖ ≤ 1 / 32)
    (hH : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ 1 - 2 * (closeU b z * v).re) :
    ∃ a : ℝ, ∃ ξ : ℂ, 27 / 32 ≤ a ∧ a ≤ 1 ∧ 1 - a ≤ 5 * closeAperture b * ‖v‖ ∧ ‖ξ‖ ≤ 1 ∧
      ‖ξ - b‖ ≤ 8 * closeAperture b * ‖v‖ ∧ ∀ z : ℂ, ‖z‖ = 1 →
        (1 - 2 * (closeU b z * v).re) * ‖1 - b * z‖ ^ 2 = a * ‖1 - ξ * z‖ ^ 2 := by
  have hϖ := cle_aperture_pos hb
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
    fun z hz => cle_H_mul hb hz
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
    push Not at h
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
private theorem cle_U_le {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) : ‖closeU b z‖ ≤ 2 := by
  have h := (cle_zeta hb hz).2
  calc ‖closeU b z‖ = ‖(closeU b z - conj b) + conj b‖ := by rw [sub_add_cancel]
    _ ≤ ‖closeU b z - conj b‖ + ‖conj b‖ := norm_add_le _ _
    _ ≤ 2 := by rw [h, Complex.norm_conj]; linarith

/-- `y ↦ U(z(y))` is measurable. -/
private theorem cle_meas_U (b : ℂ) (β : ℝ) : Measurable (fun y => closeU b (closePhase β y)) := by
  unfold closeU closeGamma closePhase; fun_prop

end Lines

/-- Under a probability law `ν ≤ 2κ`, for `|b| < 1`, `ϖ|v| ≤ 1/32` and `H = 1 − 2 Re(Uv) ≥ 0` on
the circle: `H > 0` almost surely and `log² H` is integrable. -/
private theorem cle_logH_int {β : ℝ} (hβ : 0 < β) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdom : ν ≤ (2 : ℝ≥0∞) • cauchyMeasure 0 β.toNNReal) {b v : ℂ} (hb : ‖b‖ < 1)
    (hϖv : closeAperture b * ‖v‖ ≤ 1 / 32)
    (hH : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ 1 - 2 * (closeU b z * v).re) :
    (∀ᵐ y ∂ν, 0 < 1 - 2 * (closeU b (closePhase β y) * v).re) ∧
    Integrable (fun y => Real.log (1 - 2 * (closeU b (closePhase β y) * v).re) ^ 2) ν := by
  have hZ := norm_closePhase hβ
  have hUm := cle_meas_U b β
  set Hf : ℝ → ℝ := fun y => 1 - 2 * (closeU b (closePhase β y) * v).re with hHf
  have hHfm : Measurable Hf :=
    measurable_const.sub (measurable_const.mul (Complex.measurable_re.comp (hUm.mul_const v)))
  have hDm : Measurable fun y => Real.log (Hf y) ^ 2 := hHfm.log.pow_const 2
  rcases le_or_gt ‖v‖ (1 / 8) with hv | hv
  · have hbd : ∀ y, 1 / 2 ≤ Hf y ∧ Hf y ≤ 3 / 2 := by
      intro y
      have h1 := (Complex.abs_re_le_norm (closeU b (closePhase β y) * v)).trans
        (norm_mul _ _).le
      have h2 := cle_U_le hb (hZ y)
      have h3 : ‖closeU b (closePhase β y)‖ * ‖v‖ ≤ 1 / 4 := by
        nlinarith [norm_nonneg v, norm_nonneg (closeU b (closePhase β y))]
      have := abs_le.1 (h1.trans h3)
      simp only [hHf]; constructor <;> linarith
    refine ⟨ae_of_all _ fun y => by linarith [(hbd y).1], ?_⟩
    refine Integrable.of_bound hDm.aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
    obtain ⟨h1, h2⟩ := hbd y
    have hp : 0 < Hf y := by linarith
    have hu := Real.log_le_sub_one_of_pos hp
    have hl := Real.one_sub_inv_le_log_of_pos hp
    have hinv : (Hf y)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp (by norm_num)]; linarith
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  · obtain ⟨a, ξ, ha27, ha1, -, hξ1, hξb, hfac⟩ := cle_factor hb hv hϖv hH
    set κ := cauchyMeasure 0 β.toNNReal with hκ
    have hapos : 0 < a := by linarith
    set Lξ : ℝ → ℝ := fun y => Real.log ‖1 - ξ * closePhase β y‖ with hLξ
    set Lb : ℝ → ℝ := fun y => Real.log ‖1 - b * closePhase β y‖ with hLb
    have hpos : ∀ y, closePhase β y ≠ ξ⁻¹ →
        0 < Hf y ∧ Real.log (Hf y) = Real.log a + 2 * Lξ y - 2 * Lb y := by
      intro y hy
      have hD := cle_one_sub_ne hb (hZ y).le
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
      rw [heq, Real.log_div (by positivity) (by positivity),
        Real.log_mul hapos.ne' (by positivity), Real.log_pow, Real.log_pow]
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
          have := norm_pos_iff.2 (cle_one_sub_ne hb (hZ y).le); positivity
        have h0 : Hf y = 0 := by
          have h1 := hfac _ (hZ y)
          rw [hN, norm_zero] at h1
          have h2 : Hf y * ‖1 - b * closePhase β y‖ ^ 2 = 0 := by
            rw [show Hf y * ‖1 - b * closePhase β y‖ ^ 2 = a * 0 ^ 2 from h1]; ring
          exact (mul_eq_zero.1 h2).resolve_right hnD
        rw [h0, Real.log_zero]; nlinarith [sq_nonneg (Real.log a), sq_nonneg (Lξ y - Lb y)]
      · rw [(hpos y hy).2]; nlinarith [sq_nonneg (Real.log a - 2 * (Lξ y - Lb y))]
    have hnull : ∀ᵐ y ∂κ, closePhase β y ≠ ξ⁻¹ := cle_null hβ ξ⁻¹
    have hξb4 : 4 * ‖ξ - b‖ ≤ 1 := by nlinarith
    obtain ⟨hDi, -⟩ := cle_var hβ hb hξ1 hξb4
    have hbound : Integrable (fun y => 2 * Real.log a ^ 2 + 8 * (Lξ y - Lb y) ^ 2) κ :=
      (integrable_const _).add (hDi.const_mul 8)
    have hl2κi : Integrable (fun y => Real.log (Hf y) ^ 2) κ :=
      Integrable.mono' hbound hDm.aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq y)
    refine ⟨cle_ae_dom hdom ?_, cle_int_dom hdom hl2κi⟩
    filter_upwards [hnull] with y hy
    exact (hpos y hy).1

end Phase

section Factors

/-- With `θ = a/(1 + a)`: `log(1 + a) − θ log s ≤ log(1 + a/s) ≤ log(1 + a) − θ log s + log² s`
for `a ≥ 0` and `s > 0`. -/
private theorem cle_log_ratio {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    Real.log (1 + a) - a / (1 + a) * Real.log s ≤ Real.log (1 + a / s) ∧
    Real.log (1 + a / s) ≤ Real.log (1 + a) - a / (1 + a) * Real.log s + Real.log s ^ 2 := by
  set θ := a / (1 + a) with hθ
  have h1a : 0 < 1 + a := by linarith
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one h1a]; linarith
  have hsplit : 1 + a / s = (1 + a) * ((1 - θ) + θ * s⁻¹) := by
    rw [hθ]; field_simp; ring
  have hpos : 0 < (1 - θ) + θ * s⁻¹ := by
    have : 0 < 1 - θ := by linarith
    positivity
  have hlog : Real.log (1 + a / s) = Real.log (1 + a) + Real.log ((1 - θ) + θ * s⁻¹) := by
    rw [hsplit, Real.log_mul h1a.ne' hpos.ne']
  rw [hlog]
  set t := Real.log s with ht
  have hsinv : s⁻¹ = Real.exp (-t) := by rw [Real.exp_neg, ht, Real.exp_log hs]
  constructor
  · have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 one_pos)
      (Set.mem_Ioi.2 (inv_pos.2 hs)) (sub_nonneg.2 hθ1.le) hθ0 (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_one, mul_zero, zero_add, Real.log_inv] at hc
    linarith
  · rw [hsinv] at hpos ⊢
    have hle : Real.log ((1 - θ) + θ * Real.exp (-t)) ≤ (1 - θ) + θ * Real.exp (-t) - 1 :=
      Real.log_le_sub_one_of_pos hpos
    rcases le_or_gt |t| 1 with htt | htt
    · have he := Real.abs_exp_sub_one_sub_id_le (x := -t) (by rwa [abs_neg])
      have he' : Real.exp (-t) ≤ 1 - t + t ^ 2 := by
        have := (abs_le.1 he).2; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left he' hθ0, sq_nonneg t]
    · rcases lt_abs.1 htt with h | h
      · have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left he hθ0]
      · have he : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
        have hle2 : Real.log ((1 - θ) + θ * Real.exp (-t)) ≤ Real.log (Real.exp (-t)) :=
          Real.log_le_log hpos (by nlinarith)
        rw [Real.log_exp] at hle2
        nlinarith

/-- The first term: `x L(x/(H₀s)) ≤ x L(x/H₀) − x λ(x/H₀) log s + x log² s` for `x ≥ 0`, `H₀ > 0`,
`s > 0`, with `λ(q) = 1/(1 + q) − 1/(1 + (1 + A)q)`. -/
private theorem cle_first {A x H₀ s : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) (hH : 0 < H₀) (hs : 0 < s) :
    x * logL A (x / (H₀ * s)) ≤ x * logL A (x / H₀) -
      x * (1 / (1 + x / H₀) - 1 / (1 + (1 + A) * (x / H₀))) * Real.log s +
        x * Real.log s ^ 2 := by
  set q := x / H₀ with hq
  have hq0 : 0 ≤ q := by positivity
  have hxs : x / (H₀ * s) = q / s := by rw [hq]; field_simp
  rw [hxs, cle_logL_eq hA (by positivity), cle_logL_eq hA hq0]
  have hcq : 0 ≤ (1 + A) * q := by positivity
  obtain ⟨-, hup⟩ := cle_log_ratio hcq hs
  obtain ⟨hlow, -⟩ := cle_log_ratio hq0 hs
  rw [show (1 + A) * (q / s) = (1 + A) * q / s by ring]
  have h1 : (1 + q) ≠ 0 := by positivity
  have h2 : (1 + (1 + A) * q) ≠ 0 := by positivity
  have hlam : (1 + A) * q / (1 + (1 + A) * q) - q / (1 + q) =
      1 / (1 + q) - 1 / (1 + (1 + A) * q) := by
    field_simp; ring
  have key : Real.log (1 + (1 + A) * q / s) - Real.log (1 + q / s) ≤
      Real.log (1 + (1 + A) * q) - Real.log (1 + q) -
        (1 / (1 + q) - 1 / (1 + (1 + A) * q)) * Real.log s + Real.log s ^ 2 := by
    rw [← hlam]; linarith
  have := mul_le_mul_of_nonneg_left key hx
  linarith

/-- For `u ≥ 0` and `s ≥ 1`, `log(1 + u)` and `1/(1 + u)` change by at most `log s` between
`u/s` and `u`. -/
private theorem cle_lip_one {u s : ℝ} (hu : 0 ≤ u) (hs : 1 ≤ s) :
    |Real.log (1 + u / s) - Real.log (1 + u)| ≤ |Real.log s| ∧
    |1 / (1 + u / s) - 1 / (1 + u)| ≤ |Real.log s| := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 ≤ u / s := by positivity
  have hru : u / s ≤ u := div_le_self hu hs
  have hlogs : 0 ≤ Real.log s := Real.log_nonneg hs
  rw [abs_of_nonneg hlogs]
  have h1r : 0 < 1 + u / s := by linarith
  have h1u : 0 < 1 + u := by linarith
  have hsu : s * (1 + u / s) = s + u := by field_simp
  constructor
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log h1r (by linarith))),
      ← Real.log_div h1u.ne' h1r.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ h1r]
    linarith
  · have hd : 0 ≤ 1 / (1 + u / s) - 1 / (1 + u) :=
      sub_nonneg.2 (one_div_le_one_div_of_le h1r (by linarith))
    rw [abs_of_nonneg hd]
    have h2 := Real.one_sub_inv_le_log_of_pos hs0
    have hs1 : 0 ≤ 1 - s⁻¹ := by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hs
    have h3 : 1 / (1 + u / s) - 1 / (1 + u) ≤ 1 - s⁻¹ := by
      rw [show 1 / (1 + u / s) - 1 / (1 + u) = u * (1 - s⁻¹) / ((1 + u / s) * (1 + u)) by
        field_simp; ring, div_le_iff₀ (by positivity)]
      have hu1 : u ≤ (1 + u / s) * (1 + u) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hu1 hs1]
    linarith

/-- For `u ≥ 0` and `s > 0`, `log(1 + u)` and `1/(1 + u)` change by at most `|log s|` between
`u/s` and `u`. -/
private theorem cle_lip {u s : ℝ} (hu : 0 ≤ u) (hs : 0 < s) :
    |Real.log (1 + u / s) - Real.log (1 + u)| ≤ |Real.log s| ∧
    |1 / (1 + u / s) - 1 / (1 + u)| ≤ |Real.log s| := by
  rcases le_total 1 s with h | h
  · exact cle_lip_one hu h
  · have h' : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 h
    obtain ⟨h1, h2⟩ := cle_lip_one (u := u / s) (s := s⁻¹) (by positivity) h'
    have e : u / s / s⁻¹ = u := by field_simp
    rw [e, Real.log_inv, abs_neg] at h1 h2
    exact ⟨by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩

/-- The change of `F_H'(x) = L(x/H) + λ(x/H)` when `H₀` is replaced by `H₀ s`:
`|F'_{H₀s}(x) − F'_{H₀}(x)| ≤ 4|log s|`. -/
private theorem cle_deriv_diff {A x H₀ s : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) (hH : 0 < H₀)
    (hs : 0 < s) :
    |(logL A (x / (H₀ * s)) + (1 / (1 + x / (H₀ * s)) - 1 / (1 + (1 + A) * (x / (H₀ * s))))) -
      (logL A (x / H₀) + (1 / (1 + x / H₀) - 1 / (1 + (1 + A) * (x / H₀))))| ≤
      4 * |Real.log s| := by
  set q := x / H₀ with hq
  have hq0 : 0 ≤ q := by positivity
  have hcq : 0 ≤ (1 + A) * q := by positivity
  have hxs : x / (H₀ * s) = q / s := by rw [hq]; field_simp
  rw [hxs, cle_logL_eq hA (by positivity), cle_logL_eq hA hq0,
    show (1 + A) * (q / s) = (1 + A) * q / s by ring]
  obtain ⟨a1, a2⟩ := cle_lip hcq hs
  obtain ⟨b1, b2⟩ := cle_lip hq0 hs
  have := abs_le.1 a1
  have := abs_le.1 a2
  have := abs_le.1 b1
  have := abs_le.1 b2
  rw [abs_le]; constructor <;> linarith

end Factors

section Row

open ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Σ_e ν_e f_e = Σ_e f_e − p f_j`. -/
private theorem cle_nu_sum (p : ℝ) (j : ι) (f : ι → ℂ) :
    ∑ e, (closeNu p j e : ℂ) * f e = (∑ e, f e) - p * f j := by
  have h : ∀ e, (closeNu p j e : ℂ) * f e = f e - (if e = j then (p : ℂ) * f e else 0) := by
    intro e; by_cases h : e = j <;> simp [closeNu, h, sub_mul]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `B B* = −B − B*` for `B = S − 1` with `S` unitary. -/
private theorem cle_BB {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (a d : ι) :
    ∑ e, (S - 1) a e * conj ((S - 1) d e) = -(S - 1) a d - conj ((S - 1) d a) := by
  have hSS : S * star S = 1 := Matrix.mem_unitaryGroup_iff.1 hS
  have hM : (S - 1) * star (S - 1) = -(S - 1) - star (S - 1) := by
    rw [star_sub, star_one, sub_mul, mul_sub, mul_sub, hSS, mul_one, one_mul, one_mul]
    abel
  have h := congrFun (congrFun hM a) d
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.sub_apply, Matrix.neg_apply,
    RCLike.star_def] at h
  simpa [Matrix.sub_apply] using h

/-- `Σ_e B_{ae} conj(B_{ae}) = α_a`. -/
private theorem cle_alpha_c (S : Matrix ι ι ℂ) (a : ι) :
    ∑ e, (S - 1) a e * conj ((S - 1) a e) = (scatAlpha S a : ℂ) := by
  simp only [Complex.mul_conj', scatAlpha, scatW]
  push_cast; rfl

/-- The row sums of the new weights after the closure at `j` with phase `z`, `|z| = 1`:
`Σ_e |B'_{de}|² = ν_d α_d H_d`. -/
private theorem cle_row_sum {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32) {j : ι} (hσ : closeRowSigma S p j ≠ 0) {z : ℂ}
    (hz : ‖z‖ = 1) (d : ι) :
    wAlpha (fun a e => ‖closeNew S p j z a e‖ ^ 2) d =
      closeNu p j d * scatAlpha S d * closeHfac S p j d (closeU (closeB0 S p j) z) := by
  obtain ⟨hent, -, hap, -, -, -⟩ := close_rank_one hS hsym hp0 hp j hσ hz
  have hnu : ∀ e, 0 ≤ closeNu p j e := by
    intro e; unfold closeNu; split_ifs <;> linarith
  have hσC : (closeRowSigma S p j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ
  have hsymm : ∀ i, (S - 1) j i = (S - 1) i j := by
    intro i
    have := congrFun (congrFun hsym i) j
    simp only [Matrix.transpose_apply] at this
    simp only [Matrix.sub_apply, Matrix.one_apply, this]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  have hb : ‖closeB0 S p j‖ < 1 := by
    have h1 : 0 < closeAperture (closeB0 S p j) := by
      rw [hap]
      have h0 : 0 ≤ closeRowSigma S p j := by
        have hW0 : 0 ≤ scatW S j j := by unfold scatW; positivity
        have hWa : scatW S j j ≤ scatAlpha S j :=
          Finset.single_le_sum (f := fun k => scatW S j k) (fun k _ => by unfold scatW; positivity)
            (Finset.mem_univ j)
        unfold closeRowSigma; nlinarith
      exact mul_pos hp0 (lt_of_le_of_ne h0 (Ne.symm hσ))
    unfold closeAperture at h1
    nlinarith [norm_nonneg (closeB0 S p j)]
  set B := S - 1 with hB
  set U := closeU (closeB0 S p j) z with hU
  set σ := closeRowSigma S p j with hσdef
  set b₀ := closeB0 S p j with hb₀
  set K : ℂ := U * B d j / σ with hK
  have hsq : ∀ e, ‖closeNew S p j z d e‖ ^ 2 =
      closeNu p j d * (closeNu p j e * ‖B d e + K * B j e‖ ^ 2) := by
    intro e
    rw [hent, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_nonneg (hnu d) (hnu e))]
    have : B d e + U * closeC S p j d e = B d e + K * B j e := by
      simp only [closeC, hK, ← hB, ← hσdef]; ring
    rw [this]; ring
  unfold wAlpha
  simp only [hsq, ← Finset.mul_sum]
  rw [mul_assoc]
  congr 1
  by_cases hα : scatAlpha S d = 0
  · have hrow : ∀ e, B d e = 0 := by
      intro e
      have h1 : scatW S d e ≤ scatAlpha S d :=
        Finset.single_le_sum (f := fun k => scatW S d k) (fun k _ => by unfold scatW; positivity)
          (Finset.mem_univ e)
      have h0 : 0 ≤ scatW S d e := by unfold scatW; positivity
      have h2 : scatW S d e = 0 := by linarith
      unfold scatW at h2
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
    have hK0 : K = 0 := by rw [hK, hrow j]; simp
    simp [hrow, hK0, hα]
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj']
  have hexp : ∀ e, (closeNu p j e : ℂ) * ((B d e + K * B j e) * conj (B d e + K * B j e)) =
      (closeNu p j e : ℂ) * (B d e * conj (B d e)) +
        K * ((closeNu p j e : ℂ) * (B j e * conj (B d e))) +
        conj K * ((closeNu p j e : ℂ) * (B d e * conj (B j e))) +
        K * conj K * ((closeNu p j e : ℂ) * (B j e * conj (B j e))) := by
    intro e; simp only [map_add, map_mul]; ring
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, cle_nu_sum]
  rw [cle_alpha_c, cle_alpha_c, cle_BB hS, cle_BB hS, ← hB, hsymm d]
  have hσc : (σ : ℂ) = (scatAlpha S j : ℂ) - p * (B j j * conj (B j j)) := by
    rw [hσdef, closeRowSigma, Complex.mul_conj', scatW]; push_cast; rfl
  have hz1 := (cle_zeta hb hz).2
  rw [← hU] at hz1
  have hUU : U * conj U = (closeAperture b₀ : ℂ) + U * b₀ + conj U * conj b₀ := by
    have h1 : (U - conj b₀) * conj (U - conj b₀) = 1 := by
      rw [Complex.mul_conj', hz1]; simp
    rw [cle_aperture_c]
    simp only [map_sub, Complex.conj_conj] at h1
    linear_combination h1
  rw [hap] at hUU
  have hb0 : b₀ = 1 + p * B j j := by rw [hb₀, closeB0]
  have hKc : conj K = conj U * conj (B d j) / σ := by
    rw [hK, map_div₀, map_mul, Complex.conj_ofReal]
  have hαC : (scatAlpha S d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα
  unfold closeHfac closeV
  push_cast
  rw [Complex.re_eq_add_conj, hKc, hK]
  simp only [map_mul, map_div₀, map_pow, Complex.conj_ofReal]
  rw [hb0, map_add, map_one, map_mul, Complex.conj_ofReal] at hUU
  push_cast at hUU
  rw [← hB, ← hσdef]
  field_simp
  linear_combination (σ * (B d j * conj (B d j))) * hUU -
    (B d j * conj (B d j) * U * conj U) * hσc

end Row

section Mean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a unitary `S`, `0 < p ≤ 1/32` and `σ_row ≠ 0`: `σ_row > 0`, `(1 − p)α_j ≤ σ_row ≤ α_j`
and `α_j ≤ 4`. -/
private theorem cle_sigma {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 32) {j : ι} (hσ : closeRowSigma S p j ≠ 0) :
    0 < closeRowSigma S p j ∧ (1 - p) * scatAlpha S j ≤ closeRowSigma S p j ∧
      closeRowSigma S p j ≤ scatAlpha S j ∧ scatAlpha S j ≤ 4 := by
  have hW0 : 0 ≤ scatW S j j := by unfold scatW; positivity
  have hWa : scatW S j j ≤ scatAlpha S j :=
    Finset.single_le_sum (f := fun k => scatW S j k) (fun k _ => by unfold scatW; positivity)
      (Finset.mem_univ j)
  have hge : 0 ≤ closeRowSigma S p j := by
    unfold closeRowSigma; nlinarith
  refine ⟨lt_of_le_of_ne hge (Ne.symm hσ), ?_, ?_, ?_⟩
  · unfold closeRowSigma; nlinarith
  · unfold closeRowSigma; nlinarith
  · rw [scatAlpha_eq hS j]
    have h1 := Complex.abs_re_le_norm ((S - 1) j j)
    have h2 : ‖(S - 1) j j‖ ≤ 2 := by
      rw [Matrix.sub_apply, Matrix.one_apply_eq]
      calc ‖S j j - 1‖ ≤ ‖S j j‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith [entry_norm_bound_of_unitary hS j j]
    linarith [abs_le.1 (h1.trans h2)]

/-- `W_{de} ≤ α_d` and `W_{de} ≥ 0`. -/
private theorem cle_W_le (S : Matrix ι ι ℂ) (d e : ι) :
    0 ≤ scatW S d e ∧ scatW S d e ≤ scatAlpha S d :=
  ⟨by unfold scatW; positivity, Finset.single_le_sum (f := fun k => scatW S d k)
    (fun k _ => by unfold scatW; positivity) (Finset.mem_univ e)⟩

/-- A vanishing row sum `α_d = 0` kills the row of `B`. -/
private theorem cle_row_zero {S : Matrix ι ι ℂ} {d : ι} (h : scatAlpha S d = 0) (e : ι) :
    (S - 1) d e = 0 := by
  obtain ⟨h0, h1⟩ := cle_W_le S d e
  have h2 : scatW S d e = 0 := by linarith
  unfold scatW at h2
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

/-- `0 ≤ h_{ad} ≤ 1` for the weights `h = q/(1 + q)` of `W = |B|²`. -/
private theorem cle_wH (S : Matrix ι ι ℂ) (a d : ι) :
    0 ≤ wH (scatW S) a d ∧ wH (scatW S) a d ≤ 1 := by
  have hq : 0 ≤ wQ (scatW S) a d := by
    unfold wQ
    have := (cle_W_le S a d).1
    have : 0 ≤ wAlpha (scatW S) a := (cle_W_le S a a).1.trans (cle_W_le S a a).2
    have : 0 ≤ wAlpha (scatW S) d := (cle_W_le S d d).1.trans (cle_W_le S d d).2
    positivity
  unfold wH
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩

end Mean

/-- The argument of the logarithm multiplying `y`: with `q_ij = W_ij/(α_i α_j)`,
`q_jk = W_jk/(α_j α_k)`, `σ ≥ (31/32)α_j` and `y ≤ 4W_ij W_jk/σ²`,
`(x + y)/(α_i α_k (1 + q_ij)(1 + q_jk)) ≤ x/(α_i α_k) + 5 h_ij h_jk`. -/
private theorem cle_quad_arg {x yy αi αj αk σ Wij Wjk : ℝ} (hx : 0 ≤ x)
    (hαi : 0 < αi) (hαj : 0 < αj) (hαk : 0 < αk) (hσ : 31 / 32 * αj ≤ σ) (hWij : 0 ≤ Wij)
    (hWjk : 0 ≤ Wjk) (hy : yy ≤ 4 * (Wij * Wjk / σ ^ 2)) :
    (x + yy) / (αi * αk * ((1 + Wij / (αi * αj)) * (1 + Wjk / (αj * αk)))) ≤
      x / (αi * αk) + 5 * (Wij / (αi * αj) / (1 + Wij / (αi * αj)) *
        (Wjk / (αj * αk) / (1 + Wjk / (αj * αk)))) := by
  set qij := Wij / (αi * αj) with hqij
  set qjk := Wjk / (αj * αk) with hqjk
  have hq1 : 0 ≤ qij := by positivity
  have hq2 : 0 ≤ qjk := by positivity
  have hσ0 : 0 < σ := by linarith
  have hP : 1 ≤ (1 + qij) * (1 + qjk) := by nlinarith
  have hH : 0 < αi * αk := by positivity
  rw [add_div]
  have h1 : x / (αi * αk * ((1 + qij) * (1 + qjk))) ≤ x / (αi * αk) :=
    div_le_div_of_nonneg_left hx hH (by nlinarith)
  have h2 : yy / (αi * αk) ≤ 5 * (qij * qjk) := by
    rw [hqij, hqjk, div_le_iff₀ hH]
    have hσ2 : 4 * αj ^ 2 ≤ 5 * σ ^ 2 := by nlinarith
    have e : 5 * (Wij / (αi * αj) * (Wjk / (αj * αk))) * (αi * αk) =
        5 * (Wij * Wjk) / αj ^ 2 := by field_simp
    rw [e]
    calc yy ≤ 4 * (Wij * Wjk / σ ^ 2) := hy
      _ ≤ 5 * (Wij * Wjk) / αj ^ 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hWij hWjk]
  have h3 : yy / (αi * αk * ((1 + qij) * (1 + qjk))) ≤
      5 * (qij / (1 + qij) * (qjk / (1 + qjk))) := by
    rw [show yy / (αi * αk * ((1 + qij) * (1 + qjk))) = yy / (αi * αk) / ((1 + qij) * (1 + qjk))
      by rw [div_div], show 5 * (qij / (1 + qij) * (qjk / (1 + qjk))) =
        5 * (qij * qjk) / ((1 + qij) * (1 + qjk)) by field_simp]
    exact div_le_div_of_nonneg_right h2 (by positivity)
  linarith

/-- A measurable `f` with `f²` integrable under a probability law is integrable. -/
private theorem cle_int_of_sq {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hm : Measurable f) (h : Integrable (fun y => f y ^ 2) ν) : Integrable f ν :=
  Integrable.mono' (h.add (integrable_const 1)) hm.aestronglyMeasurable (ae_of_all _ fun y => by
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_abs (f y), abs_nonneg (f y), sq_nonneg (|f y| - 1 / 2)])

/-- `|U|² log₊(X/H)` is integrable when `|U| ≤ 2`, `X ≥ 1` and `log H` is integrable. -/
private theorem cle_int_pl {ν : Measure ℝ} [IsFiniteMeasure ν] {U : ℝ → ℂ} {H : ℝ → ℝ} {X : ℝ}
    (hX : 1 ≤ X)
    (hUm : Measurable U) (hU : ∀ y, ‖U y‖ ≤ 2) (hHm : Measurable H)
    (hl : Integrable (fun y => Real.log (H y)) ν) :
    Integrable (fun y => ‖U y‖ ^ 2 * Real.posLog (X / H y)) ν := by
  refine Integrable.mono' ((hl.abs.add (integrable_const (Real.log X))).const_mul 4)
    ((hUm.norm.pow_const 2).mul
      (Real.continuous_posLog.measurable.comp (measurable_const.div hHm))).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have h0 : 0 ≤ Real.posLog (X / H y) := Real.posLog_nonneg
  have hX' : Real.posLog X = Real.log X :=
    Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hX)
  have hi : Real.posLog (H y)⁻¹ ≤ |Real.log (H y)| := by
    change max 0 (Real.log (H y)⁻¹) ≤ _
    rw [Real.log_inv]; exact max_le (abs_nonneg _) (neg_le_abs _)
  have h1 : Real.posLog (X / H y) ≤ |Real.log (H y)| + Real.log X := by
    rw [div_eq_mul_inv]
    refine Real.posLog_mul.trans ?_
    linarith
  have hU4 : ‖U y‖ ^ 2 ≤ 4 := by nlinarith [hU y, norm_nonneg (U y)]
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  nlinarith

/-! ### New: Λ calculus -/

/-- `Λ(u, q) = log(1 + u/ϑ) + L_{1/(ϑ+u)}(q)`. -/
private theorem cle_lam_split {ϑ u q : ℝ} (hϑ : 0 < ϑ) (hu : 0 ≤ u) (hq : 0 ≤ q) :
    clipLam ϑ u q = Real.log (1 + u / ϑ) + logL (1 / (ϑ + u)) q := by
  have hs : 0 < ϑ + u := by linarith
  have h1 : 0 < 1 + q := by linarith
  have hh : 0 ≤ q / (1 + q) := div_nonneg hq h1.le
  have ha : 0 < 1 + u / ϑ := by positivity
  have hb : 0 < 1 + 1 / (ϑ + u) * q / (1 + q) := by positivity
  unfold clipLam logL
  rw [← Real.log_mul ha.ne' hb.ne']
  congr 1
  field_simp
  ring

/-- `Λ(v, q) = log(ϑ + h(q) + v) − log ϑ`. -/
private theorem cle_lam_log {ϑ v q : ℝ} (hϑ : 0 < ϑ) (hv : 0 ≤ v) (hq : 0 ≤ q) :
    clipLam ϑ v q = Real.log (ϑ + q / (1 + q) + v) - Real.log ϑ := by
  have hh : 0 ≤ q / (1 + q) := div_nonneg hq (by linarith)
  unfold clipLam
  rw [← Real.log_div (by positivity) hϑ.ne']
  congr 1
  field_simp
  ring

/-- `λ_{1/s}(q) = h(1 − h)/(s + h)` with `h = q/(1 + q)`. -/
private theorem cle_lamA {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) :
    1 / (1 + q) - 1 / (1 + (1 + 1 / s) * q) =
      q / (1 + q) * (1 - q / (1 + q)) / (s + q / (1 + q)) := by
  have h1 : 0 < 1 + q := by linarith
  have h2 : 0 < 1 + (1 + 1 / s) * q := by positivity
  have h3 : 0 < s + q / (1 + q) := by positivity
  field_simp
  ring

/-- `|log(x + σ) − log(y + σ)| ≤ |log x − log y|` for `x, y > 0`, `σ ≥ 0`. -/
private theorem cle_log_shift {x y σ : ℝ} (hx : 0 < x) (hy : 0 < y) (hσ : 0 ≤ σ) :
    |Real.log (x + σ) - Real.log (y + σ)| ≤ |Real.log x - Real.log y| := by
  have key : ∀ a b : ℝ, 0 < a → 0 < b → b ≤ a →
      |Real.log (a + σ) - Real.log (b + σ)| ≤ |Real.log a - Real.log b| := by
    intro a b ha hb hba
    have h1 : Real.log (b + σ) ≤ Real.log (a + σ) := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log b ≤ Real.log a := Real.log_le_log hb hba
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      ← Real.log_div (by linarith) (by linarith), ← Real.log_div ha.ne' hb.ne']
    refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
    rw [div_le_div_iff₀ (by linarith) hb]
    nlinarith
  rcases le_total y x with h | h
  · exact key x y hx hy h
  · rw [abs_sub_comm, abs_sub_comm (Real.log x)]
    exact key y x hy hx h

/-- `λ_{1/s}(q)` is `1`-Lipschitz in `log s`. -/
private theorem cle_lamA_lip {s s' q : ℝ} (hs : 0 < s) (hs' : 0 < s') (hq : 0 ≤ q) :
    |(1 / (1 + q) - 1 / (1 + (1 + 1 / s) * q)) - (1 / (1 + q) - 1 / (1 + (1 + 1 / s') * q))| ≤
      |Real.log s - Real.log s'| := by
  rw [cle_lamA hs hq, cle_lamA hs' hq]
  set h := q / (1 + q) with hh
  have h0 : 0 ≤ h := div_nonneg hq (by linarith)
  have h1 : h ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have key : ∀ a b : ℝ, 0 < a → 0 < b → a ≤ b →
      |h * (1 - h) / (a + h) - h * (1 - h) / (b + h)| ≤ |Real.log a - Real.log b| := by
    intro a b ha hb hab
    have hd : h * (1 - h) / (a + h) - h * (1 - h) / (b + h) =
        h * (1 - h) * (b - a) / ((a + h) * (b + h)) := by
      field_simp; ring
    have hle : h * (1 - h) * (b - a) / ((a + h) * (b + h)) ≤ (b - a) / b := by
      rw [div_le_div_iff₀ (by positivity) hb]
      have : h * (1 - h) * b ≤ (a + h) * (b + h) := by
        nlinarith [mul_nonneg (mul_nonneg h0 h0) hb.le, mul_nonneg ha.le hb.le,
          mul_nonneg ha.le h0, sq_nonneg h]
      nlinarith [mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ b - a)]
    have hlog : (b - a) / b ≤ Real.log b - Real.log a := by
      rw [← Real.log_div hb.ne' ha.ne']
      have := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
      rw [inv_div] at this
      have e : (b - a) / b = 1 - a / b := by field_simp
      linarith
    have hnn : 0 ≤ h * (1 - h) * (b - a) / ((a + h) * (b + h)) := by
      have : 0 ≤ 1 - h := by linarith
      have : 0 ≤ b - a := by linarith
      positivity
    rw [hd, abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  rcases le_total s s' with h' | h'
  · exact key s s' hs hs' h'
  · rw [abs_sub_comm, abs_sub_comm (Real.log s)]
    exact key s' s hs' hs h'

/-- The row step: `log(a + tu) − log(a + u) ≤ (u/(a + u)) log t + log² t`. -/
private theorem cle_row_step {a u t : ℝ} (ha : 0 < a) (hu : 0 < u) (ht : 0 < t) :
    Real.log (a + t * u) - Real.log (a + u) ≤ u / (a + u) * Real.log t + Real.log t ^ 2 := by
  set m := Real.log t with hm
  set r := u / (a + u) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hratio : (a + t * u) / (a + u) = 1 - r + r * t := by rw [hr]; field_simp; ring
  have hr0' : 0 < r := by positivity
  have hpos : 0 < 1 - r + r * t := by nlinarith [mul_pos hr0' ht]
  have hlog : Real.log (a + t * u) - Real.log (a + u) = Real.log (1 - r + r * t) := by
    rw [← hratio, Real.log_div (by positivity) (by positivity)]
  rw [hlog]
  have htm : t = Real.exp m := (Real.exp_log ht).symm
  rcases le_or_gt |m| 1 with hm1 | hm1
  · have he := Real.abs_exp_sub_one_sub_id_le hm1
    have he' : Real.exp m ≤ 1 + m + m ^ 2 := by have := (abs_le.1 he).2; linarith
    have h1 : 1 - r + r * t ≤ 1 + (r * m + r * m ^ 2) := by
      rw [htm]; nlinarith [mul_le_mul_of_nonneg_left he' hr0]
    have h2 := Real.log_le_sub_one_of_pos hpos
    nlinarith [mul_le_mul_of_nonneg_right hr1 (sq_nonneg m)]
  · rcases lt_abs.1 hm1 with h | h
    · have ht1 : 1 ≤ t := by rw [htm]; exact Real.one_le_exp (by linarith)
      have : Real.log (1 - r + r * t) ≤ m := Real.log_le_log hpos (by nlinarith)
      nlinarith
    · have ht1 : t ≤ 1 := by rw [htm]; exact Real.exp_le_one_iff.2 (by linarith)
      have : Real.log (1 - r + r * t) ≤ 0 := Real.log_nonpos hpos.le (by nlinarith)
      nlinarith

/-- `|Λ(u', q) − Λ(u, q)| ≤ |log u' − log u|` for `u, u' > 0`. -/
private theorem cle_lam_ulip {ϑ u u' q : ℝ} (hϑ : 0 < ϑ) (hu : 0 < u) (hu' : 0 < u')
    (hq : 0 ≤ q) : |clipLam ϑ u' q - clipLam ϑ u q| ≤ |Real.log u' - Real.log u| := by
  rw [cle_lam_log hϑ hu'.le hq, cle_lam_log hϑ hu.le hq]
  have e1 : ϑ + q / (1 + q) + u' = u' + (ϑ + q / (1 + q)) := by ring
  have e2 : ϑ + q / (1 + q) + u = u + (ϑ + q / (1 + q)) := by ring
  have hh : 0 ≤ ϑ + q / (1 + q) := by have := div_nonneg hq (by linarith : (0:ℝ) ≤ 1 + q); linarith
  rw [e1, e2, sub_sub_sub_cancel_right]
  exact cle_log_shift hu' hu hh

/-- The Taylor step at a chosen row argument `u⁺`: (41.5) for `vΛ(u⁺, v/H)`. -/
private theorem cle_taylor {C₁ ϑ v H : ℝ} (hT : ∀ A H : ℝ, 0 < A → 0 < H → ∀ w Δ : ℂ,
      entryF A H (‖w‖ ^ 2 + 2 * (starRingEnd ℂ w * Δ).re + ‖Δ‖ ^ 2) ≤
        entryF A H (‖w‖ ^ 2) + 2 * (starRingEnd ℂ w * Δ).re * deriv (entryF A H) (‖w‖ ^ 2) +
          ‖Δ‖ ^ 2 * logL A ((‖w‖ ^ 2 + ‖Δ‖ ^ 2) / H) + C₁ * ‖Δ‖ ^ 2)
    (hϑ : 0 < ϑ) (hv : 0 ≤ v) (hH : 0 < H) (w Δ : ℂ) :
    ‖w + Δ‖ ^ 2 * clipLam ϑ v (‖w + Δ‖ ^ 2 / H) ≤
      ‖w‖ ^ 2 * clipLam ϑ v (‖w‖ ^ 2 / H) +
        2 * (starRingEnd ℂ w * Δ).re * (clipLam ϑ v (‖w‖ ^ 2 / H) +
          (1 / (1 + ‖w‖ ^ 2 / H) - 1 / (1 + (1 + 1 / (ϑ + v)) * (‖w‖ ^ 2 / H)))) +
        ‖Δ‖ ^ 2 * clipLam ϑ v ((‖w‖ ^ 2 + ‖Δ‖ ^ 2) / H) + C₁ * ‖Δ‖ ^ 2 := by
  have hA : 0 < 1 / (ϑ + v) := by positivity
  have T := hT _ H hA hH w Δ
  rw [← (cle_norm_add w Δ).1, (cle_hasDerivAt hA.le hH (by positivity)).deriv] at T
  rw [cle_lam_split hϑ hv (by positivity), cle_lam_split hϑ hv (by positivity),
    cle_lam_split hϑ hv (by positivity)]
  unfold entryF at T
  have e := (cle_norm_add w Δ).1
  set K := Real.log (1 + v / ϑ)
  rw [e] at T ⊢
  nlinarith [T]

/-- The derivative `F'_{H,u}(x) = Λ(u, x/H) + λ_{1/(ϑ+u)}(x/H)` for `x > 0`. -/
private theorem cle_deriv_F {ϑ u H x : ℝ} (hϑ : 0 < ϑ) (hu : 0 ≤ u) (hH : 0 < H) (hx : 0 < x) :
    deriv (fun x => x * clipLam ϑ u (x / H)) x = clipLam ϑ u (x / H) +
      (1 / (1 + x / H) - 1 / (1 + (1 + 1 / (ϑ + u)) * (x / H))) := by
  have hA : 0 ≤ 1 / (ϑ + u) := by positivity
  have hev : (fun t => t * Real.log (1 + u / ϑ) + entryF (1 / (ϑ + u)) H t) =ᶠ[𝓝 x]
      fun x => x * clipLam ϑ u (x / H) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    rw [cle_lam_split hϑ hu (by positivity), entryF]
    ring
  have hd := ((hasDerivAt_id' x).mul_const (Real.log (1 + u / ϑ))).add
    (cle_hasDerivAt hA hH hx.le)
  have hd' : HasDerivAt (fun x => x * clipLam ϑ u (x / H)) (1 * Real.log (1 + u / ϑ) +
      (logL (1 / (ϑ + u)) (x / H) + (1 / (1 + x / H) - 1 / (1 + (1 + 1 / (ϑ + u)) * (x / H)))))
      x := hd.congr_of_eventuallyEq hev.symm
  rw [hd'.deriv, cle_lam_split hϑ hu (by positivity)]
  ring

/-- The derivative `Λ_u(u, q) = 1/(ϑ + u + h(q))`. -/
private theorem cle_deriv_u {ϑ u q : ℝ} (hϑ : 0 < ϑ) (hu : 0 ≤ u) (hq : 0 ≤ q) :
    deriv (fun u' => clipLam ϑ u' q) u = 1 / (ϑ + u + q / (1 + q)) := by
  have hh : 0 ≤ q / (1 + q) := div_nonneg hq (by linarith)
  have hp : 1 + (u + q / (1 + q)) / ϑ ≠ 0 := by positivity
  have hd : HasDerivAt (fun u' => clipLam ϑ u' q) ((1 / ϑ) / (1 + (u + q / (1 + q)) / ϑ)) u := by
    unfold clipLam
    exact ((((hasDerivAt_id' u).add_const (q / (1 + q))).div_const ϑ).const_add 1).log hp
  rw [hd.deriv]
  field_simp
  ring

/-- The link step at a fixed row argument: `xΛ(v, x/(Ds)) ≤ xΛ(v, x/D) − xλ log s + x log² s`. -/
private theorem cle_link_step {ϑ v x D s : ℝ} (hϑ : 0 < ϑ) (hv : 0 ≤ v) (hx : 0 ≤ x)
    (hD : 0 < D) (hs : 0 < s) :
    x * clipLam ϑ v (x / (D * s)) ≤ x * clipLam ϑ v (x / D) -
      x * (1 / (1 + x / D) - 1 / (1 + (1 + 1 / (ϑ + v)) * (x / D))) * Real.log s +
        x * Real.log s ^ 2 := by
  have h := cle_first (A := 1 / (ϑ + v)) (by positivity) hx hD hs
  rw [cle_lam_split hϑ hv (by positivity), cle_lam_split hϑ hv (by positivity), mul_add,
    mul_add]
  linarith

/-- The change of `F'` in the link argument: `|Ψ(v, x/(Ds)) − Ψ(v, x/D)| ≤ 4|log s|`. -/
private theorem cle_psi_q {ϑ v x D s : ℝ} (hϑ : 0 < ϑ) (hv : 0 ≤ v) (hx : 0 ≤ x)
    (hD : 0 < D) (hs : 0 < s) :
    |(clipLam ϑ v (x / (D * s)) +
        (1 / (1 + x / (D * s)) - 1 / (1 + (1 + 1 / (ϑ + v)) * (x / (D * s))))) -
      (clipLam ϑ v (x / D) + (1 / (1 + x / D) - 1 / (1 + (1 + 1 / (ϑ + v)) * (x / D))))| ≤
      4 * |Real.log s| := by
  have h := cle_deriv_diff (A := 1 / (ϑ + v)) (by positivity) hx hD hs
  rw [cle_lam_split hϑ hv (by positivity), cle_lam_split hϑ hv (by positivity)]
  convert h using 2
  ring


/-- `(4|a| + 2|b|)² ≤ 32a² + 8b²`. -/
private theorem cle_sq_aux (a b : ℝ) : (4 * |a| + 2 * |b|) ^ 2 ≤ 32 * a ^ 2 + 8 * b ^ 2 := by
  nlinarith [sq_abs a, sq_abs b, sq_nonneg (4 * |a| - 2 * |b|)]

/-- `|a||b| ≤ a² + b²`. -/
private theorem cle_abs_mul_le (a b : ℝ) : |a| * |b| ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]

/-- `|l| t ≤ y + x t²` when `l² ≤ 4xy`, `x, y, t ≥ 0`. -/
private theorem cle_lin_aux {l x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : l ^ 2 ≤ 4 * x * y) : |l| * t ≤ y + x * t ^ 2 := by
  have h3 : (|l| * t) ^ 2 ≤ (y + x * t ^ 2) ^ 2 := by
    rw [mul_pow, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg t), sq_nonneg (y - x * t ^ 2),
      mul_nonneg hx (sq_nonneg t)]
  exact (abs_le_of_sq_le_sq' h3 (by positivity)).2

/-- The value and derivative terms at `(u⁺, D H_i H_k)` against those at `(u, D)`: the
linear changes `x u Λ_u log(u⁺/u)` and `−x q Λ_q (log H_i + log H_k)`, with second order
remainder, and the derivative change on `l` paid by `y`. -/
private theorem cle_xterm {ϑ u u' x D Hi Hk l y : ℝ} (hϑ : 0 < ϑ) (hu : 0 < u) (hu' : 0 < u')
    (hx : 0 ≤ x) (hD : 0 < D) (hi : 0 < Hi) (hk : 0 < Hk) (hy : 0 ≤ y)
    (hl : l ^ 2 ≤ 4 * x * y) :
    x * clipLam ϑ u' (x / (D * (Hi * Hk))) + l * (clipLam ϑ u' (x / (D * (Hi * Hk))) +
        (1 / (1 + x / (D * (Hi * Hk))) -
          1 / (1 + (1 + 1 / (ϑ + u')) * (x / (D * (Hi * Hk)))))) ≤
      x * clipLam ϑ u (x / D) +
        l * (clipLam ϑ u (x / D) + (1 / (1 + x / D) - 1 / (1 + (1 + 1 / (ϑ + u)) * (x / D)))) +
        x * (u / (ϑ + (x / D) / (1 + x / D) + u)) * Real.log (u' / u) -
        x * (1 / (1 + x / D) - 1 / (1 + (1 + 1 / (ϑ + u)) * (x / D))) *
          (Real.log Hi + Real.log Hk) +
        70 * x * (Real.log (u' / u) ^ 2 + Real.log Hi ^ 2 + Real.log Hk ^ 2) + y := by
  set q := x / D with hq
  have hq0 : 0 ≤ q := by positivity
  set s := Hi * Hk with hs
  have hs0 : 0 < s := mul_pos hi hk
  have hls : Real.log s = Real.log Hi + Real.log Hk := Real.log_mul hi.ne' hk.ne'
  set m := Real.log (u' / u) with hm
  have hmu : Real.log u' - Real.log u = m := by rw [hm, Real.log_div hu'.ne' hu.ne']
  set lam := 1 / (1 + q) - 1 / (1 + (1 + 1 / (ϑ + u)) * q) with hlam
  set lam' := 1 / (1 + q) - 1 / (1 + (1 + 1 / (ϑ + u')) * q) with hlam'
  -- (a) the link step at `u'`
  have ha := cle_link_step hϑ hu'.le hx hD hs0
  rw [← hq] at ha
  -- (b) the row step at `q`
  have hh0 : 0 ≤ q / (1 + q) := div_nonneg hq0 (by linarith)
  have hb : clipLam ϑ u' q - clipLam ϑ u q ≤ u / (ϑ + q / (1 + q) + u) * m + m ^ 2 := by
    have := cle_row_step (a := ϑ + q / (1 + q)) (t := u' / u) (by positivity) hu
      (div_pos hu' hu)
    rw [div_mul_cancel₀ _ hu.ne'] at this
    rw [cle_lam_log hϑ hu'.le hq0, cle_lam_log hϑ hu.le hq0]
    linarith
  -- (c) the coefficient of `log s`
  have hc : |lam' - lam| ≤ |m| := by
    have h1 := cle_lamA_lip (s := ϑ + u') (s' := ϑ + u) (by positivity) (by positivity) hq0
    have h2 := cle_log_shift hu' hu hϑ.le
    rw [add_comm u' ϑ, add_comm u ϑ, hmu] at h2
    exact h1.trans h2
  -- (d) the derivative
  have hd1 := cle_psi_q hϑ hu'.le hx hD hs0
  rw [← hq] at hd1
  have hd2 := cle_lam_ulip hϑ hu hu' hq0 (ϑ := ϑ)
  rw [hmu] at hd2
  set P' := clipLam ϑ u' (x / (D * s)) +
    (1 / (1 + x / (D * s)) - 1 / (1 + (1 + 1 / (ϑ + u')) * (x / (D * s)))) with hP'
  set P := clipLam ϑ u q + lam with hP
  have hPd : |P' - P| ≤ 4 * |Real.log s| + 2 * |m| := by
    have e : P' - P = (P' - (clipLam ϑ u' q + lam')) + (clipLam ϑ u' q - clipLam ϑ u q) +
        (lam' - lam) := by rw [hP]; ring
    rw [e]
    calc _ ≤ |P' - (clipLam ϑ u' q + lam')| + |clipLam ϑ u' q - clipLam ϑ u q| + |lam' - lam| :=
          abs_add_three _ _ _
      _ ≤ _ := by linarith
  set t := 4 * |Real.log s| + 2 * |m| with ht
  have ht0 : 0 ≤ t := by positivity
  have hlt : l * P' ≤ l * P + (y + x * t ^ 2) := by
    have h1 : l * (P' - P) ≤ |l| * t := by
      calc l * (P' - P) ≤ |l * (P' - P)| := le_abs_self _
        _ = |l| * |P' - P| := abs_mul _ _
        _ ≤ |l| * t := mul_le_mul_of_nonneg_left hPd (abs_nonneg _)
    have h2 : |l| * t ≤ y + x * t ^ 2 := cle_lin_aux hx hy hl
    have e : l * P' = l * P + l * (P' - P) := by ring
    rw [e]
    linarith
  -- bookkeeping
  have hcm : -(x * lam' * Real.log s) ≤ -(x * lam * Real.log s) + x * (m ^ 2 + Real.log s ^ 2) := by
    have h1 : |lam' - lam| * |Real.log s| ≤ m ^ 2 + Real.log s ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_right hc (abs_nonneg (Real.log s))
      have h4 : |m| * |Real.log s| ≤ m ^ 2 + Real.log s ^ 2 := cle_abs_mul_le m (Real.log s)
      linarith
    have h2 : -(lam' * Real.log s) ≤ -(lam * Real.log s) + |lam' - lam| * |Real.log s| := by
      have := neg_le_abs ((lam' - lam) * Real.log s)
      rw [abs_mul] at this
      linarith
    have h5 := mul_le_mul_of_nonneg_left h2 hx
    have h6 := mul_le_mul_of_nonneg_left h1 hx
    have e1 : x * -(lam' * Real.log s) = -(x * lam' * Real.log s) := by ring
    have e2 : x * (-(lam * Real.log s) + |lam' - lam| * |Real.log s|) =
        -(x * lam * Real.log s) + x * (|lam' - lam| * |Real.log s|) := by ring
    rw [e1, e2] at h5
    linarith
  have hts : t ^ 2 ≤ 32 * Real.log s ^ 2 + 8 * m ^ 2 := cle_sq_aux (Real.log s) m
  have hls2 : Real.log s ^ 2 ≤ 2 * (Real.log Hi ^ 2 + Real.log Hk ^ 2) := by
    rw [hls]
    have := sq_nonneg (Real.log Hi - Real.log Hk)
    have e : (Real.log Hi + Real.log Hk) ^ 2 = 2 * (Real.log Hi ^ 2 + Real.log Hk ^ 2) -
      (Real.log Hi - Real.log Hk) ^ 2 := by ring
    linarith
  have hxb := mul_le_mul_of_nonneg_left hb hx
  have hxt := mul_le_mul_of_nonneg_left hts hx
  have hxl := mul_le_mul_of_nonneg_left hls2 hx
  have hm2 : 0 ≤ x * m ^ 2 := mul_nonneg hx (sq_nonneg m)
  have hgoal : Real.log Hi + Real.log Hk = Real.log s := hls.symm
  rw [hgoal]
  have e3 : x * (u / (ϑ + q / (1 + q) + u) * m + m ^ 2) =
      x * (u / (ϑ + q / (1 + q) + u)) * m + x * m ^ 2 := by ring
  rw [mul_sub, e3] at hxb
  have e4 : x * (32 * Real.log s ^ 2 + 8 * m ^ 2) =
      32 * (x * Real.log s ^ 2) + 8 * (x * m ^ 2) := by
    ring
  have e5 : x * (2 * (Real.log Hi ^ 2 + Real.log Hk ^ 2)) =
      2 * (x * Real.log Hi ^ 2) + 2 * (x * Real.log Hk ^ 2) := by ring
  have e6 : 70 * x * (m ^ 2 + Real.log Hi ^ 2 + Real.log Hk ^ 2) =
      70 * (x * m ^ 2) + 70 * (x * Real.log Hi ^ 2) + 70 * (x * Real.log Hk ^ 2) := by ring
  have e7 : x * (m ^ 2 + Real.log s ^ 2) = x * m ^ 2 + x * Real.log s ^ 2 := by ring
  rw [e4] at hxt
  rw [e5] at hxl
  rw [e7] at hcm
  rw [e6]
  have hLi : 0 ≤ x * Real.log Hi ^ 2 := mul_nonneg hx (sq_nonneg _)
  have hLk : 0 ≤ x * Real.log Hk ^ 2 := mul_nonneg hx (sq_nonneg _)
  linarith

/-! ### The row argument -/

/-- `|t| ≤ 16e + 1/16` when `t² ≤ 4e`. -/
private theorem cle_abs_le {t e : ℝ} (h : t ^ 2 ≤ 4 * e) : |t| ≤ 16 * e + 1 / 16 := by
  nlinarith [sq_abs t, sq_nonneg (2 * |t| - 1 / 4)]

/-- `(a + |b|)² ≤ 2a² + 2b²`. -/
private theorem cle_sq_add_abs (a b : ℝ) : (a + |b|) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_abs b, sq_nonneg (a - |b|)]

/-- `|log(1 + s) − s| ≤ 2s²` for `|s| ≤ 1/2`. -/
private theorem cle_log1p {s : ℝ} (hs : |s| ≤ 1 / 2) : |Real.log (1 + s) - s| ≤ 2 * s ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -s) (by rw [abs_neg]; linarith) 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
    div_one, sub_neg_eq_add, abs_neg] at h
  rw [show 1 + s = 1 + s from rfl, add_comm (-s)] at h
  have h1 : |s| ^ 2 / (1 - |s|) ≤ 2 * s ^ 2 := by
    rw [div_le_iff₀ (by linarith), sq_abs]
    nlinarith [sq_nonneg s]
  rw [show Real.log (1 + s) - s = Real.log (1 + s) + -s by ring]
  linarith

/-- `log²(1 + u) ≤ 4u` for `u ≥ 0`. -/
private theorem cle_log_sq_le {u : ℝ} (hu : 0 ≤ u) : Real.log (1 + u) ^ 2 ≤ 4 * u := by
  have hs := Real.sqrt_nonneg u
  have hss := Real.sq_sqrt hu
  have h1 : Real.log (1 + u) ≤ 2 * Real.sqrt u := by
    have h3 : Real.log (1 + u) ≤ Real.log ((1 + Real.sqrt u) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow] at h3
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt u by positivity)
    push_cast at h3
    linarith
  have h0 : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
  calc Real.log (1 + u) ^ 2 ≤ (2 * Real.sqrt u) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 * u := by rw [mul_pow, hss]; norm_num

/-- The small event of the row argument: with `|t₀|, |t₁| ≤ 1/4`, `0 ≤ e₀, e₁ ≤ 1/64`, the
change `log((1 + t₁ + e₁)/(1 + t₀ + e₀))` is `t₁ − t₀` up to `19(e₀ + e₁)`, and its square is at
most `72(e₀ + e₁)`. -/
private theorem cle_row_small {t₀ t₁ e₀ e₁ : ℝ} (h0 : t₀ ^ 2 ≤ 4 * e₀) (h1 : t₁ ^ 2 ≤ 4 * e₁)
    (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁) (hs : e₀ + e₁ ≤ 1 / 64) :
    |Real.log (1 + t₁ + e₁) - Real.log (1 + t₀ + e₀) - (t₁ - t₀)| ≤ 19 * (e₀ + e₁) ∧
      (Real.log (1 + t₁ + e₁) - Real.log (1 + t₀ + e₀)) ^ 2 ≤ 72 * (e₀ + e₁) := by
  have ht0 : |t₀| ≤ 1 / 4 := by
    have : t₀ ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith
    exact abs_le_of_sq_le_sq' this (by norm_num) |> fun h => abs_le.2 h
  have ht1 : |t₁| ≤ 1 / 4 := by
    have : t₁ ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith
    exact abs_le_of_sq_le_sq' this (by norm_num) |> fun h => abs_le.2 h
  have hs0 : |t₀ + e₀| ≤ 1 / 2 := by
    rw [abs_le] at ht0 ⊢; constructor <;> linarith
  have hs1 : |t₁ + e₁| ≤ 1 / 2 := by
    rw [abs_le] at ht1 ⊢; constructor <;> linarith
  have l0 := cle_log1p hs0
  have l1 := cle_log1p hs1
  rw [← add_assoc] at l0 l1
  have q0 : (t₀ + e₀) ^ 2 ≤ 9 * e₀ := by nlinarith [sq_nonneg (t₀ - e₀)]
  have q1 : (t₁ + e₁) ^ 2 ≤ 9 * e₁ := by nlinarith [sq_nonneg (t₁ - e₁)]
  set L0 := Real.log (1 + t₀ + e₀)
  set L1 := Real.log (1 + t₁ + e₁)
  constructor
  · have e : L1 - L0 - (t₁ - t₀) = (L1 - (t₁ + e₁)) - (L0 - (t₀ + e₀)) + e₁ - e₀ := by ring
    rw [e]
    have := abs_sub (L1 - (t₁ + e₁)) (L0 - (t₀ + e₀))
    have h2 : |L1 - (t₁ + e₁) - (L0 - (t₀ + e₀)) + e₁ - e₀| ≤
        |L1 - (t₁ + e₁) - (L0 - (t₀ + e₀))| + e₁ + e₀ := by
      have := abs_add_le (L1 - (t₁ + e₁) - (L0 - (t₀ + e₀))) (e₁ - e₀)
      have h3 : |e₁ - e₀| ≤ e₁ + e₀ := by rw [abs_le]; constructor <;> linarith
      rw [show L1 - (t₁ + e₁) - (L0 - (t₀ + e₀)) + e₁ - e₀ =
        L1 - (t₁ + e₁) - (L0 - (t₀ + e₀)) + (e₁ - e₀) by ring]
      linarith
    linarith
  · have a0 : |L0| ≤ 2 * |t₀ + e₀| := by
      have := abs_sub_abs_le_abs_sub L0 (t₀ + e₀)
      have : 2 * (t₀ + e₀) ^ 2 ≤ |t₀ + e₀| := by
        rw [← sq_abs]; nlinarith [abs_nonneg (t₀ + e₀)]
      linarith
    have a1 : |L1| ≤ 2 * |t₁ + e₁| := by
      have := abs_sub_abs_le_abs_sub L1 (t₁ + e₁)
      have : 2 * (t₁ + e₁) ^ 2 ≤ |t₁ + e₁| := by
        rw [← sq_abs]; nlinarith [abs_nonneg (t₁ + e₁)]
      linarith
    have b0 : L0 ^ 2 ≤ 4 * (t₀ + e₀) ^ 2 := by
      rw [← sq_abs L0, ← sq_abs (t₀ + e₀)]; nlinarith [abs_nonneg L0]
    have b1 : L1 ^ 2 ≤ 4 * (t₁ + e₁) ^ 2 := by
      rw [← sq_abs L1, ← sq_abs (t₁ + e₁)]; nlinarith [abs_nonneg L1]
    nlinarith [sq_nonneg (L1 + L0)]

/-- The intermediate row argument `ũ = N/D_n` with `N = αu + T₁ + Q_φ`, `D_n = α + T₀ + Q`,
`T₀² ≤ 4αQ`, `T₁² ≤ 4αuQ_φ` and `D_n ≥ αH`: the row argument `u⁺ = ũ` on the event
`Q/α + Q_φ/(αu) ≤ 1/64` and `u⁺ = max(u, ũ)` off it is at least `ũ`, and `log(u⁺/u)` is
`δu/u = (T₁ − uT₀)/(αu)` up to the squared errors. -/
private theorem cle_row {α u H T₀ T₁ Q Qφ : ℝ} (hα : 0 < α) (hu : 0 < u) (hH : 0 < H)
    (hQ : 0 ≤ Q) (hQφ : 0 ≤ Qφ) (hT₀ : T₀ ^ 2 ≤ 4 * α * Q) (hT₁ : T₁ ^ 2 ≤ 4 * (α * u) * Qφ)
    (hN : 0 ≤ α * u + T₁ + Qφ) (hD : α * H ≤ α + T₀ + Q) :
    ∃ v : ℝ, 0 < v ∧ (α * u + T₁ + Qφ) / (α + T₀ + Q) ≤ v ∧
      v ≤ max u ((α * u + T₁ + Qφ) / (α + T₀ + Q)) ∧
      (∀ w : ℝ, 0 ≤ w → w ≤ 1 → w * Real.log (v / u) ≤
        w * ((T₁ - u * T₀) / (α * u)) + 200 * (Q / α + Qφ / (α * u) + Real.log H ^ 2)) ∧
      Real.log (v / u) ^ 2 ≤ 200 * (Q / α + Qφ / (α * u) + Real.log H ^ 2) := by
  have hαu : 0 < α * u := mul_pos hα hu
  set e₀ := Q / α with he₀
  set e₁ := Qφ / (α * u) with he₁
  set t₀ := T₀ / α with ht₀
  set t₁ := T₁ / (α * u) with ht₁
  have he₀0 : 0 ≤ e₀ := by positivity
  have he₁0 : 0 ≤ e₁ := by positivity
  have h0 : t₀ ^ 2 ≤ 4 * e₀ := by
    rw [ht₀, he₀, div_pow, div_le_iff₀ (by positivity)]
    have : 4 * (Q / α) * α ^ 2 = 4 * α * Q := by field_simp
    linarith
  have h1 : t₁ ^ 2 ≤ 4 * e₁ := by
    rw [ht₁, he₁, div_pow, div_le_iff₀ (by positivity)]
    have : 4 * (Qφ / (α * u)) * (α * u) ^ 2 = 4 * (α * u) * Qφ := by field_simp
    linarith
  have hNe : α * u + T₁ + Qφ = α * u * (1 + t₁ + e₁) := by
    rw [ht₁, he₁]; field_simp
  have hDe : α + T₀ + Q = α * (1 + t₀ + e₀) := by
    rw [ht₀, he₀]; field_simp
  have hDpos : 0 < α + T₀ + Q := lt_of_lt_of_le (mul_pos hα hH) hD
  have hd : (T₁ - u * T₀) / (α * u) = t₁ - t₀ := by
    rw [ht₁, ht₀]; field_simp
  rw [hd]
  have hut : (α * u + T₁ + Qφ) / (α + T₀ + Q) = u * ((1 + t₁ + e₁) / (1 + t₀ + e₀)) := by
    rw [hNe, hDe]; field_simp
  rw [hut]
  have hL : Real.log H ^ 2 ≥ 0 := sq_nonneg _
  have a0 := cle_abs_le h0
  have a1 := cle_abs_le h1
  rcases le_or_gt (e₀ + e₁) (1 / 64) with hs | hs
  · -- the small event: `u⁺ = ũ`
    have ht0 : |t₀| ≤ 1 / 4 := by
      have : t₀ ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith
      exact abs_le.2 (abs_le_of_sq_le_sq' this (by norm_num))
    have ht1 : |t₁| ≤ 1 / 4 := by
      have : t₁ ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith
      exact abs_le.2 (abs_le_of_sq_le_sq' this (by norm_num))
    have hp0 : 0 < 1 + t₀ + e₀ := by rw [abs_le] at ht0; linarith
    have hp1 : 0 < 1 + t₁ + e₁ := by rw [abs_le] at ht1; linarith
    obtain ⟨k1, k2⟩ := cle_row_small h0 h1 he₀0 he₁0 hs
    have hv : u * ((1 + t₁ + e₁) / (1 + t₀ + e₀)) / u =
        (1 + t₁ + e₁) / (1 + t₀ + e₀) := by field_simp
    have hlog : Real.log (u * ((1 + t₁ + e₁) / (1 + t₀ + e₀)) / u) =
        Real.log (1 + t₁ + e₁) - Real.log (1 + t₀ + e₀) := by
      rw [hv, Real.log_div hp1.ne' hp0.ne']
    refine ⟨u * ((1 + t₁ + e₁) / (1 + t₀ + e₀)), by positivity, le_rfl, le_max_right _ _,
      fun w hw0 hw1 => ?_, ?_⟩
    · rw [hlog]
      set m := Real.log (1 + t₁ + e₁) - Real.log (1 + t₀ + e₀)
      have k3 : w * (m - (t₁ - t₀)) ≤ 19 * (e₀ + e₁) := by
        calc w * (m - (t₁ - t₀)) ≤ |w * (m - (t₁ - t₀))| := le_abs_self _
          _ = w * |m - (t₁ - t₀)| := by rw [abs_mul, abs_of_nonneg hw0]
          _ ≤ 1 * (19 * (e₀ + e₁)) := mul_le_mul hw1 k1 (abs_nonneg _) zero_le_one
          _ = 19 * (e₀ + e₁) := one_mul _
      rw [mul_sub] at k3
      nlinarith [sq_nonneg (Real.log H)]
    · rw [hlog]; nlinarith [sq_nonneg (Real.log H)]
  · -- the large event: `u⁺ = max(u, ũ)`
    have hd1 : |t₁ - t₀| ≤ 24 * (e₀ + e₁) := by
      have := abs_sub t₁ t₀
      linarith
    have hratio : (1 + t₁ + e₁) / (1 + t₀ + e₀) ≤ (1 + |t₁| + e₁) / H := by
      have hp : 0 < 1 + t₀ + e₀ := by
        have : 0 < α * (1 + t₀ + e₀) := by rw [← hDe]; exact hDpos
        exact pos_of_mul_pos_right this hα.le
      have hH' : H ≤ 1 + t₀ + e₀ := by
        have : α * H ≤ α * (1 + t₀ + e₀) := by rw [← hDe]; exact hD
        exact le_of_mul_le_mul_left this hα
      have hn : 0 ≤ 1 + t₁ + e₁ := by
        have : 0 ≤ α * u * (1 + t₁ + e₁) := by rw [← hNe]; exact hN
        exact nonneg_of_mul_nonneg_right (by linarith) hαu
      calc (1 + t₁ + e₁) / (1 + t₀ + e₀) ≤ (1 + t₁ + e₁) / H :=
            div_le_div_of_nonneg_left hn hH hH'
        _ ≤ (1 + |t₁| + e₁) / H :=
            div_le_div_of_nonneg_right (by linarith [le_abs_self t₁]) hH.le
    rcases le_or_gt (u * ((1 + t₁ + e₁) / (1 + t₀ + e₀))) u with hle | hgt
    · refine ⟨u, hu, hle, le_max_left _ _, fun w hw0 hw1 => ?_, ?_⟩
      · rw [div_self hu.ne', Real.log_one, mul_zero]
        have : -(w * (t₁ - t₀)) ≤ |t₁ - t₀| := by
          calc -(w * (t₁ - t₀)) ≤ |w * (t₁ - t₀)| := neg_le_abs _
            _ = w * |t₁ - t₀| := by rw [abs_mul, abs_of_nonneg hw0]
            _ ≤ 1 * |t₁ - t₀| := mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
            _ = |t₁ - t₀| := one_mul _
        linarith
      · rw [div_self hu.ne', Real.log_one]; nlinarith [sq_nonneg (Real.log H)]
    · set r := (1 + t₁ + e₁) / (1 + t₀ + e₀) with hr
      have hr1 : 1 < r := by
        by_contra h
        push Not at h
        have := mul_le_mul_of_nonneg_left h hu.le
        rw [mul_one] at this
        linarith
      have hvu : u * r / u = r := by field_simp
      have hm0 : 0 < Real.log r := Real.log_pos hr1
      have hmle : Real.log r ≤ Real.log (1 + |t₁| + e₁) - Real.log H := by
        rw [← Real.log_div (by positivity) hH.ne']
        exact Real.log_le_log (by linarith) hratio
      have hlog1 : Real.log (1 + (|t₁| + e₁)) ≤ |t₁| + e₁ :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hlog2 := cle_log_sq_le (u := |t₁| + e₁) (by positivity)
      rw [← add_assoc] at hlog1 hlog2
      have hLH : |Real.log H| ≤ Real.log H ^ 2 + 1 / 4 := by
        nlinarith [sq_abs (Real.log H), sq_nonneg (|Real.log H| - 1 / 2)]
      have hLH' : -Real.log H ≤ |Real.log H| := neg_le_abs _
      refine ⟨u * r, by positivity, le_rfl, le_max_right _ _, fun w hw0 hw1 => ?_, ?_⟩
      · rw [hvu]
        have k1 : w * Real.log r ≤ Real.log r := mul_le_of_le_one_left hm0.le hw1
        have k2 : -(w * (t₁ - t₀)) ≤ |t₁ - t₀| := by
          calc -(w * (t₁ - t₀)) ≤ |w * (t₁ - t₀)| := neg_le_abs _
            _ = w * |t₁ - t₀| := by rw [abs_mul, abs_of_nonneg hw0]
            _ ≤ 1 * |t₁ - t₀| := mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
            _ = |t₁ - t₀| := one_mul _
        rw [mul_sub] at k2 ⊢
        linarith
      · rw [hvu]
        have k : Real.log r ^ 2 ≤ (Real.log (1 + |t₁| + e₁) + |Real.log H|) ^ 2 :=
          pow_le_pow_left₀ hm0.le (by linarith) 2
        have k' := cle_sq_add_abs (Real.log (1 + |t₁| + e₁)) (Real.log H)
        linarith

/-! ### The logarithm multiplying `|ζ_{ik}|²` -/

/-- `h(a) ≤ h(b)` for `0 ≤ a ≤ b`, `h(q) = q/(1 + q)`. -/
private theorem cle_h_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- `h(cY) ≤ c h(Y)` for `c ≥ 1`, `Y ≥ 0`. -/
private theorem cle_h_scale {c Y : ℝ} (hc : 1 ≤ c) (hY : 0 ≤ Y) :
    c * Y / (1 + c * Y) ≤ c * (Y / (1 + Y)) := by
  rw [mul_div_assoc', div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ c - 1) hY) (by linarith : (0:ℝ) ≤ c)]

/-- `h(q + v) ≤ h(q) + v` for `q, v ≥ 0`. -/
private theorem cle_h_add {q v : ℝ} (hq : 0 ≤ q) (hv : 0 ≤ v) :
    (q + v) / (1 + (q + v)) ≤ q / (1 + q) + v := by
  rw [div_add' _ _ _ (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hv (mul_nonneg hq hv), mul_nonneg hv hq, mul_nonneg hv hv]

/-- `log max(1, a) = log₊ a` for `a > 0`. -/
private theorem cle_log_max {a : ℝ} (ha : 0 < a) : Real.log (max 1 a) = Real.posLog a := by
  rcases le_total 1 a with h | h
  · rw [max_eq_right h, Real.posLog_eq_log (by rw [abs_of_pos ha]; exact h)]
  · rw [max_eq_left h, Real.log_one]
    change 0 = max 0 (Real.log a)
    rw [max_eq_left (Real.log_nonpos ha.le h)]

/-- The bound of `Λ` on `|ζ_{ik}|²`: with `u⁺ ≤ 9M_i(u + h_{ij}A)` and the link argument
`Y((1 + q_{ij})/H_i)((1 + q_{jk})/H_k)`, `Y ≤ q + 5h_{ij}h_{jk}`, `Λ` is at most
`L⁺ + log 9 + log₊((1 + q_{ij})/H_i) + log₊((1 + q_{jk})/H_k)`. -/
private theorem cle_ylam {ϑ u v A hij hjk q qij qjk Y Hi Hk : ℝ} (hϑ : 0 < ϑ) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hA : 0 ≤ A) (hij0 : 0 ≤ hij) (hjk0 : 0 ≤ hjk) (hq : 0 ≤ q) (hqij : 0 ≤ qij)
    (hqjk : 0 ≤ qjk) (hi : 0 < Hi) (hk : 0 < Hk)
    (hv' : v ≤ 9 * max 1 ((1 + qij) / Hi) * (u + hij * A)) (hY0 : 0 ≤ Y)
    (hY : Y ≤ q + 5 * (hij * hjk)) :
    clipLam ϑ v (Y * ((1 + qij) / Hi) * ((1 + qjk) / Hk)) ≤
      Real.log (1 + (u + hij * A + q / (1 + q) + hij * hjk) / ϑ) + Real.log 9 +
        Real.posLog ((1 + qij) / Hi) + Real.posLog ((1 + qjk) / Hk) := by
  set ai := (1 + qij) / Hi with hai
  set ak := (1 + qjk) / Hk with hak
  have hai0 : 0 < ai := by positivity
  have hak0 : 0 < ak := by positivity
  set Mi := max 1 ai with hMi
  set Mk := max 1 ak with hMk
  have hMi1 : 1 ≤ Mi := le_max_left _ _
  have hMk1 : 1 ≤ Mk := le_max_left _ _
  have hM1 : 1 ≤ Mi * Mk := one_le_mul_of_one_le_of_one_le hMi1 hMk1
  set X := u + hij * A + q / (1 + q) + hij * hjk with hX
  have hh0 : 0 ≤ q / (1 + q) := div_nonneg hq (by linarith)
  have hX0 : 0 ≤ X := by positivity
  -- the link part
  have hQ' : Y * ai * ak ≤ Mi * Mk * Y := by
    have h1 : ai * ak ≤ Mi * Mk :=
      mul_le_mul (le_max_right _ _) (le_max_right _ _) hak0.le (by linarith)
    nlinarith
  have hhQ : Y * ai * ak / (1 + Y * ai * ak) ≤ Mi * Mk * (q / (1 + q) + 5 * (hij * hjk)) := by
    calc Y * ai * ak / (1 + Y * ai * ak) ≤ Mi * Mk * Y / (1 + Mi * Mk * Y) :=
          cle_h_mono (by positivity) hQ'
      _ ≤ Mi * Mk * (Y / (1 + Y)) := cle_h_scale hM1 hY0
      _ ≤ Mi * Mk * ((q + 5 * (hij * hjk)) / (1 + (q + 5 * (hij * hjk)))) :=
          mul_le_mul_of_nonneg_left (cle_h_mono hY0 hY) (by positivity)
      _ ≤ Mi * Mk * (q / (1 + q) + 5 * (hij * hjk)) :=
          mul_le_mul_of_nonneg_left (cle_h_add hq (by positivity)) (by positivity)
  -- the row part
  have hvM : v ≤ 9 * (Mi * Mk) * (u + hij * A) := by
    have : 9 * Mi * (u + hij * A) ≤ 9 * (Mi * Mk) * (u + hij * A) := by
      have h2 : Mi ≤ Mi * Mk := le_mul_of_one_le_right (by linarith) hMk1
      have h3 : 0 ≤ u + hij * A := by positivity
      nlinarith
    linarith
  have hsum : v + Y * ai * ak / (1 + Y * ai * ak) ≤ 9 * (Mi * Mk) * X := by
    have : Mi * Mk * (q / (1 + q) + 5 * (hij * hjk)) ≤
        9 * (Mi * Mk) * (q / (1 + q) + hij * hjk) := by
      have h4 : 0 ≤ q / (1 + q) := hh0
      have h5 : 0 ≤ hij * hjk := by positivity
      nlinarith
    rw [hX]; nlinarith
  have hpos : 0 < 1 + (v + Y * ai * ak / (1 + Y * ai * ak)) / ϑ := by positivity
  unfold clipLam
  calc Real.log (1 + (v + Y * ai * ak / (1 + Y * ai * ak)) / ϑ)
      ≤ Real.log (9 * (Mi * Mk) * (1 + X / ϑ)) := by
        apply Real.log_le_log hpos
        have := div_le_div_of_nonneg_right hsum hϑ.le
        have e : 9 * (Mi * Mk) * X / ϑ = 9 * (Mi * Mk) * (X / ϑ) := mul_div_assoc _ _ _
        rw [e] at this
        rw [mul_add, mul_one]
        linarith
    _ = Real.log (1 + X / ϑ) + Real.log 9 + Real.log Mi + Real.log Mk := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_mul (by positivity) (by positivity)]
        ring
    _ = _ := by rw [hMi, hMk, cle_log_max hai0, cle_log_max hak0]

/-! ### The intermediate row -/

section RowSums

variable {ι : Type*} [Fintype ι]

/-- The weighted squared norm of `a + U b`:
`Σ_l |a_l + U b_l|² φ_l = Σ_l |a_l|² φ_l + 2 Re(U Σ_l ā_l b_l φ_l) + |U|² Σ_l |b_l|² φ_l`. -/
private theorem cle_expand (a b : ι → ℂ) (U : ℂ) (φ : ι → ℝ) :
    ∑ l, ‖a l + U * b l‖ ^ 2 * φ l = (∑ l, ‖a l‖ ^ 2 * φ l) +
      2 * (U * ∑ l, starRingEnd ℂ (a l) * b l * (φ l : ℂ)).re +
      ‖U‖ ^ 2 * ∑ l, ‖b l‖ ^ 2 * φ l := by
  have h : ∀ l, ‖a l + U * b l‖ ^ 2 * φ l = ‖a l‖ ^ 2 * φ l +
      2 * (U * (starRingEnd ℂ (a l) * b l * (φ l : ℂ))).re + ‖U‖ ^ 2 * (‖b l‖ ^ 2 * φ l) := by
    intro l
    rw [(cle_norm_add (a l) (U * b l)).1, norm_mul, mul_pow]
    have : (U * (starRingEnd ℂ (a l) * b l * (φ l : ℂ))).re =
        (starRingEnd ℂ (a l) * (U * b l)).re * φ l := by
      rw [show U * (starRingEnd ℂ (a l) * b l * (φ l : ℂ)) =
        (starRingEnd ℂ (a l) * (U * b l)) * (φ l : ℂ) by ring, Complex.re_mul_ofReal]
    rw [this]; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  congr 1
  rw [Finset.mul_sum, Complex.re_sum]

/-- Cauchy–Schwarz for the cross term:
`(2 Re(U Σ_l ā_l b_l φ_l))² ≤ 4 (Σ_l |a_l|² φ_l)(|U|² Σ_l |b_l|² φ_l)` for `φ ≥ 0`. -/
private theorem cle_cs (a b : ι → ℂ) (U : ℂ) {φ : ι → ℝ} (hφ : ∀ l, 0 ≤ φ l) :
    (2 * (U * ∑ l, starRingEnd ℂ (a l) * b l * (φ l : ℂ)).re) ^ 2 ≤
      4 * (∑ l, ‖a l‖ ^ 2 * φ l) * (‖U‖ ^ 2 * ∑ l, ‖b l‖ ^ 2 * φ l) := by
  set X := ∑ l, starRingEnd ℂ (a l) * b l * (φ l : ℂ)
  have h1 : |(U * X).re| ≤ ‖U‖ * ∑ l, ‖a l‖ * ‖b l‖ * φ l := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (hφ l)]
  have h2 : (∑ l, ‖a l‖ * ‖b l‖ * φ l) ^ 2 ≤
      (∑ l, ‖a l‖ ^ 2 * φ l) * ∑ l, ‖b l‖ ^ 2 * φ l :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun l _ => mul_nonneg (sq_nonneg _) (hφ l))
      (fun l _ => mul_nonneg (sq_nonneg _) (hφ l)) (fun l _ => le_of_eq (by ring))
  have h3 : ((U * X).re) ^ 2 ≤ (‖U‖ * ∑ l, ‖a l‖ * ‖b l‖ * φ l) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 : (‖U‖ * ∑ l, ‖a l‖ * ‖b l‖ * φ l) ^ 2 ≤
      ‖U‖ ^ 2 * ((∑ l, ‖a l‖ ^ 2 * φ l) * ∑ l, ‖b l‖ ^ 2 * φ l) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  calc (2 * (U * X).re) ^ 2 = 4 * (U * X).re ^ 2 := by ring
    _ ≤ 4 * (‖U‖ ^ 2 * ((∑ l, ‖a l‖ ^ 2 * φ l) * ∑ l, ‖b l‖ ^ 2 * φ l)) := by
        have := h3.trans h4; linarith
    _ = _ := by ring

end RowSums

/-- The size of the intermediate row argument: `ũ = N/D_n ≤ 9 max(1, (1 + q_{ij})/H_i)
(u + h_{ij} A)` when `D_n ≥ α_i H_i`, `T₁² ≤ 4α_i u Q_φ` and `Q_φ = |U|² W_{ij} α_j A/σ²` with
`|U|² ≤ 4` and `σ ≥ (31/32) α_j`. -/
private theorem cle_ut_le {αi u Hi T₁ Qφ Dn W αj σ A U2 : ℝ} (hαi : 0 < αi) (hu : 0 ≤ u)
    (hi : 0 < Hi) (hU2 : U2 ≤ 4) (hU20 : 0 ≤ U2) (hW : 0 ≤ W) (hA : 0 ≤ A) (hαj : 0 < αj)
    (hσ : 31 / 32 * αj ≤ σ) (hQφ : Qφ = U2 * (W * αj * A / σ ^ 2))
    (hT : T₁ ^ 2 ≤ 4 * (αi * u) * Qφ) (hN : 0 ≤ αi * u + T₁ + Qφ) (hD : αi * Hi ≤ Dn) :
    (αi * u + T₁ + Qφ) / Dn ≤
      9 * max 1 ((1 + W / (αi * αj)) / Hi) * (u + W / (αi * αj) / (1 + W / (αi * αj)) * A) := by
  set q := W / (αi * αj) with hq
  have hq0 : 0 ≤ q := by positivity
  set M := max 1 ((1 + q) / Hi) with hM
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have hQ0 : 0 ≤ Qφ := by rw [hQφ]; positivity
  have hαu : 0 ≤ αi * u := by positivity
  have hT1 : T₁ ≤ αi * u + Qφ := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg (αi * u - Qφ)]
  have hk : W * αj * A / σ ^ 2 ≤ 1024 / 961 * (W * A / αj) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : αj ^ 2 ≤ 1024 / 961 * σ ^ 2 := by nlinarith
    have h2 : 1024 / 961 * (W * A / αj) * σ ^ 2 = W * A / αj * (1024 / 961 * σ ^ 2) := by ring
    rw [h2]
    calc W * αj * A = W * A / αj * αj ^ 2 := by field_simp
      _ ≤ W * A / αj * (1024 / 961 * σ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
  have hQ : Qφ ≤ 9 / 2 * (αi * (q * A)) := by
    rw [hQφ]
    have e : αi * (q * A) = W * A / αj := by rw [hq]; field_simp
    rw [e]
    have h0 : 0 ≤ W * αj * A / σ ^ 2 := by positivity
    have h3 : 0 ≤ W * A / αj := by positivity
    calc U2 * (W * αj * A / σ ^ 2) ≤ 4 * (W * αj * A / σ ^ 2) :=
          mul_le_mul_of_nonneg_right hU2 h0
      _ ≤ 4 * (1024 / 961 * (W * A / αj)) := by linarith
      _ ≤ 9 / 2 * (W * A / αj) := by nlinarith
  have hDpos : 0 < Dn := lt_of_lt_of_le (mul_pos hαi hi) hD
  have s1 : (αi * u + T₁ + Qφ) / Dn ≤ (αi * u + T₁ + Qφ) / (αi * Hi) :=
    div_le_div_of_nonneg_left hN (mul_pos hαi hi) hD
  have s2 : (αi * u + T₁ + Qφ) / (αi * Hi) ≤ (2 * u + 9 * (q * A)) / Hi := by
    rw [div_le_div_iff₀ (mul_pos hαi hi) hi]
    have : (αi * u + T₁ + Qφ) ≤ αi * (2 * u + 9 * (q * A)) := by nlinarith
    nlinarith
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMq : (1 + q) / Hi ≤ M := le_max_right _ _
  have hinv : 1 / Hi ≤ M := by
    refine le_trans ?_ hMq
    exact div_le_div_of_nonneg_right (by linarith) hi.le
  have hqh : q = q / (1 + q) * (1 + q) := by field_simp
  have s3 : (2 * u + 9 * (q * A)) / Hi ≤ 9 * M * (u + q / (1 + q) * A) := by
    have e : (2 * u + 9 * (q * A)) / Hi =
        2 * u * (1 / Hi) + 9 * (q / (1 + q) * A) * ((1 + q) / Hi) := by
      rw [hqh]; field_simp
    rw [e]
    have h1 : 0 ≤ q / (1 + q) * A := by positivity
    have h2 := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 2 * u)
    have h3 := mul_le_mul_of_nonneg_left hMq (by positivity : 0 ≤ 9 * (q / (1 + q) * A))
    have h4 : 0 ≤ M * u := by positivity
    nlinarith
  linarith

/-! ### The pointwise bound at one phase -/

/-- `log 9 ≤ 3`. -/
private theorem cle_log9 : Real.log 9 ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
  have h4 := pow_le_pow_left₀ (by norm_num) h.le 3
  rw [h3]; norm_num at h4 ⊢; linarith

/-- `Λ` is nondecreasing in the row argument. -/
private theorem cle_lam_mono {ϑ a b q : ℝ} (hϑ : 0 < ϑ) (ha : 0 ≤ a) (hab : a ≤ b) (hq : 0 ≤ q) :
    clipLam ϑ a q ≤ clipLam ϑ b q := by
  have hh : 0 ≤ q / (1 + q) := div_nonneg hq (by linarith)
  unfold clipLam
  exact Real.log_le_log (by positivity)
    (by have := div_le_div_of_nonneg_right (by linarith : a + q / (1 + q) ≤ b + q / (1 + q))
          hϑ.le
        linarith)

/-- `φ_r(r) = 1` for `r > 0`. -/
private theorem cle_phi_self {r : ℝ} (hr : 0 < r) : phiR r r = 1 := by
  unfold phiR; rw [div_self hr.ne', one_pow, min_self]

/-- The pointwise bound behind (43.30) at one phase: with `U` the closing variable,
`|U| ≤ 2`, `H_i, H_k > 0` and the intermediate row `b̃ = B_{i·} + U c_{i·}` of squared norm at
least `α_i H_i`, the new summand `|b̃_k|² Λ(ũ, |b̃_k|²/(α_i α_k H_i H_k))` is bounded by the
old summand, the two linear changes, the squared errors and the `|U c_{ik}|²` term. -/
private theorem cle_point {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (hsym : Sᵀ = S) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32)
    {j i k : Site N} (hσ : closeRowSigma S p j ≠ 0) {r : ℝ} (hr : r = ‖siteVec N i - siteVec N k‖)
    (hz : 0 < r) {ϑ C₁ : ℝ} (hϑ : 0 < ϑ) (hC₁ : 0 < C₁)
    (hT : ∀ A H : ℝ, 0 < A → 0 < H → ∀ w Δ : ℂ,
      entryF A H (‖w‖ ^ 2 + 2 * (starRingEnd ℂ w * Δ).re + ‖Δ‖ ^ 2) ≤
        entryF A H (‖w‖ ^ 2) + 2 * (starRingEnd ℂ w * Δ).re * deriv (entryF A H) (‖w‖ ^ 2) +
          ‖Δ‖ ^ 2 * logL A ((‖w‖ ^ 2 + ‖Δ‖ ^ 2) / H) + C₁ * ‖Δ‖ ^ 2)
    (hαi : 0 < scatAlpha S i) (hαk : 0 < scatAlpha S k) {U : ℂ} (hU : ‖U‖ ≤ 2) {Hi Hk : ℝ}
    (hi : 0 < Hi) (hk : 0 < Hk)
    (hrow : scatAlpha S i * Hi ≤ ∑ l, ‖(S - 1) i l + U * closeC S p j i l‖ ^ 2)
    (hvi : wQ (scatW S) i j ≤ ‖closeV S p j i‖) (hvk : wQ (scatW S) k j ≤ ‖closeV S p j k‖) :
    ‖(S - 1) i k + U * closeC S p j i k‖ ^ 2 *
        clipLam ϑ ((∑ l, ‖(S - 1) i l + U * closeC S p j i l‖ ^ 2 *
            phiR r ‖siteVec N i - siteVec N l‖) /
          ∑ l, ‖(S - 1) i l + U * closeC S p j i l‖ ^ 2)
          (‖(S - 1) i k + U * closeC S p j i k‖ ^ 2 /
            (scatAlpha S i * scatAlpha S k * (Hi * Hk))) ≤
      scatW S i k * clipLam ϑ (rowU S r i) (wQ (scatW S) i k) +
      2 * (starRingEnd ℂ ((S - 1) i k) * (U * closeC S p j i k)).re *
        (clipLam ϑ (rowU S r i) (wQ (scatW S) i k) + (1 / (1 + wQ (scatW S) i k) -
          1 / (1 + (1 + 1 / (ϑ + rowU S r i)) * wQ (scatW S) i k))) +
      scatW S i k * (1 / (ϑ + rowU S r i + wQ (scatW S) i k / (1 + wQ (scatW S) i k))) *
        (2 / scatAlpha S i * (U * ∑ l, starRingEnd ℂ ((S - 1) i l) * closeC S p j i l *
          ((phiR r ‖siteVec N i - siteVec N l‖ - rowU S r i : ℝ) : ℂ)).re) -
      scatW S i k * (1 / (1 + wQ (scatW S) i k) -
          1 / (1 + (1 + 1 / (ϑ + rowU S r i)) * wQ (scatW S) i k)) *
        (Real.log Hi + Real.log Hk) +
      15000 * scatW S i k * (‖U‖ ^ 2 * (scatW S i j * scatAlpha S j /
          (closeRowSigma S p j ^ 2 * scatAlpha S i)) +
        ‖U‖ ^ 2 * (scatW S i j * scatAlpha S j * rowA S r i j /
          (closeRowSigma S p j ^ 2 * scatAlpha S i * rowU S r i)) +
        Real.log Hi ^ 2 + Real.log Hk ^ 2) +
      ‖closeC S p j i k‖ ^ 2 * ‖U‖ ^ 2 * (clipLplus S ϑ i j k + (C₁ + 4)) +
      ‖closeC S p j i k‖ ^ 2 * (‖U‖ ^ 2 * Real.posLog ((1 + ‖closeV S p j i‖) / Hi) +
        ‖U‖ ^ 2 * Real.posLog ((1 + ‖closeV S p j k‖) / Hk)) := by
  obtain ⟨hσpos, hσα, hσle, -⟩ := cle_sigma hS hp0 hp hσ
  have hαj : 0 < scatAlpha S j := lt_of_lt_of_le hσpos hσle
  have hσ31 : 31 / 32 * scatAlpha S j ≤ closeRowSigma S p j := by nlinarith
  have hsymm : ∀ a d, (S - 1) a d = (S - 1) d a := by
    intro a d
    have := congrFun (congrFun hsym a) d
    simp only [Matrix.transpose_apply] at this
    simp only [Matrix.sub_apply, Matrix.one_apply, this]
    by_cases h : a = d
    · simp [h]
    · simp [h, Ne.symm h]
  set σ := closeRowSigma S p j with hσdef
  set αi := scatAlpha S i with hαidef
  set αj := scatAlpha S j with hαjdef
  set αk := scatAlpha S k with hαkdef
  set φ : Site N → ℝ := fun l => phiR r ‖siteVec N i - siteVec N l‖ with hφ
  set u := rowU S r i with hu
  set A := rowA S r i j with hA
  set c : Site N → ℂ := fun l => closeC S p j i l with hc
  have hφ0 : ∀ l, 0 ≤ φ l := fun l => le_min zero_le_one (by positivity)
  have hφ1 : ∀ l, φ l ≤ 1 := fun l => min_le_left _ _
  have hφk : φ k = 1 := by simp only [hφ, ← hr]; exact cle_phi_self hz
  have hWnn : ∀ a d, 0 ≤ scatW S a d := fun a d => (cle_W_le S a d).1
  -- the row sums
  have hsumB : ∑ l, ‖(S - 1) i l‖ ^ 2 = αi := rfl
  have hsumBφ : ∑ l, ‖(S - 1) i l‖ ^ 2 * φ l = αi * u := by
    rw [hu]; unfold rowU scatP
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hφ]
    rw [← hαidef]; field_simp; unfold scatW; ring
  have hcn : ∀ l, ‖c l‖ ^ 2 = scatW S i j * scatW S j l / σ ^ 2 := by
    intro l
    simp only [hc, closeC, scatW]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσpos.le]
    ring
  have hsumc : ∑ l, ‖c l‖ ^ 2 = scatW S i j * αj / σ ^ 2 := by
    simp only [hcn]
    rw [← Finset.sum_div, ← Finset.mul_sum]; rfl
  have hsumcφ : ∑ l, ‖c l‖ ^ 2 * φ l = scatW S i j * αj * A / σ ^ 2 := by
    simp only [hcn]
    have : αj * A = ∑ l, scatW S j l * φ l := by
      rw [hA]; unfold rowA scatP
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hαjdef]; field_simp; rfl
    rw [mul_assoc (scatW S i j), this, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  -- the expansions of the two row norms
  set T₁ := 2 * (U * ∑ l, starRingEnd ℂ ((S - 1) i l) * c l * (φ l : ℂ)).re with hT₁
  set T₀ := 2 * (U * ∑ l, starRingEnd ℂ ((S - 1) i l) * c l * ((1 : ℝ) : ℂ)).re with hT₀
  set Qφ := ‖U‖ ^ 2 * (scatW S i j * αj * A / σ ^ 2) with hQφ
  set Q := ‖U‖ ^ 2 * (scatW S i j * αj / σ ^ 2) with hQ
  have hNe : ∑ l, ‖(S - 1) i l + U * c l‖ ^ 2 * φ l = αi * u + T₁ + Qφ := by
    rw [cle_expand, hsumBφ, hsumcφ]
  have hDe : ∑ l, ‖(S - 1) i l + U * c l‖ ^ 2 = αi + T₀ + Q := by
    have := cle_expand (fun l => (S - 1) i l) c U (fun _ => (1 : ℝ))
    simp only [mul_one] at this
    rw [this, hsumB, hsumc]
  have hT₁sq : T₁ ^ 2 ≤ 4 * (αi * u) * Qφ := by
    have := cle_cs (fun l => (S - 1) i l) c U hφ0
    rw [hsumBφ, hsumcφ] at this
    exact this
  have hT₀sq : T₀ ^ 2 ≤ 4 * αi * Q := by
    have := cle_cs (fun l => (S - 1) i l) c U (φ := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    simp only [mul_one] at this
    rw [hsumB, hsumc] at this
    exact this
  have hQ0 : 0 ≤ Q := by rw [hQ]; have := hWnn i j; positivity
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun l _ =>
    mul_nonneg (div_nonneg (hWnn j l) hαj.le) (hφ0 l)
  have hQφ0 : 0 ≤ Qφ := by rw [hQφ]; have := hWnn i j; positivity
  have hN0 : 0 ≤ αi * u + T₁ + Qφ := by
    rw [← hNe]; exact Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (hφ0 l)
  have hDn : αi * Hi ≤ αi + T₀ + Q := by rw [← hDe]; exact hrow
  have hDpos : 0 < αi + T₀ + Q := lt_of_lt_of_le (mul_pos hαi hi) hDn
  -- the entry `(i, k)`
  set w := (S - 1) i k with hw
  set x := ‖w‖ ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hD0 : 0 < αi * αk := mul_pos hαi hαk
  set qij := scatW S i j / (αi * αj) with hqij
  set qjk := scatW S j k / (αj * αk) with hqjk
  have hqij0 : 0 ≤ qij := div_nonneg (hWnn i j) (by positivity)
  have hqjk0 : 0 ≤ qjk := div_nonneg (hWnn j k) (by positivity)
  have hWsym : scatW S j k = scatW S k j := by simp only [scatW, hsymm j k]
  have hqvi : qij ≤ ‖closeV S p j i‖ := hvi
  have hqvk : qjk ≤ ‖closeV S p j k‖ := by
    rw [hqjk, hWsym, mul_comm αj]; exact hvk
  have hU4 : ‖U‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg U]
  have hΔ : ‖U * c k‖ ^ 2 = ‖c k‖ ^ 2 * ‖U‖ ^ 2 := by rw [norm_mul, mul_pow, mul_comm]
  have hΔ4 : ‖U * c k‖ ^ 2 ≤ 4 * (scatW S i j * scatW S j k / σ ^ 2) := by
    rw [hΔ, hcn k, mul_comm]
    exact mul_le_mul_of_nonneg_right hU4 (by have := hWnn i j; have := hWnn j k; positivity)
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun l _ =>
    mul_nonneg (div_nonneg (hWnn i l) hαi.le) (hφ0 l)
  set ut := (αi * u + T₁ + Qφ) / (αi + T₀ + Q) with hut
  have hut0 : 0 ≤ ut := div_nonneg hN0 hDpos.le
  set M := max 1 ((1 + qij) / Hi) with hM
  have hutM : ut ≤ 9 * M * (u + qij / (1 + qij) * A) :=
    cle_ut_le hαi hu0 hi hU4 (sq_nonneg _) (hWnn i j) hA0 hαj hσ31 rfl hT₁sq hN0 hDn
  have huM : u ≤ 9 * M * (u + qij / (1 + qij) * A) := by
    have h1 : 1 ≤ M := le_max_left _ _
    have h2 : 0 ≤ M * (qij / (1 + qij) * A) := by positivity
    have h3 : u ≤ M * u := le_mul_of_one_le_left hu0 h1
    have h4 : 0 ≤ M * u := by positivity
    linarith
  -- the term `|U c_{ik}|² Λ`
  have hLp : clipLplus S ϑ i j k = Real.log (1 + (u + qij / (1 + qij) * A +
      x / (αi * αk) / (1 + x / (αi * αk)) + qij / (1 + qij) * (qjk / (1 + qjk))) / ϑ) := by
    unfold clipLplus; rw [← hr]; rfl
  have hy : ∀ v, 0 ≤ v → v ≤ 9 * M * (u + qij / (1 + qij) * A) →
      ‖U * c k‖ ^ 2 * clipLam ϑ v ((x + ‖U * c k‖ ^ 2) / (αi * αk * (Hi * Hk))) ≤
        ‖c k‖ ^ 2 * ‖U‖ ^ 2 * (clipLplus S ϑ i j k + Real.log 9) +
        ‖c k‖ ^ 2 * (‖U‖ ^ 2 * Real.posLog ((1 + ‖closeV S p j i‖) / Hi) +
          ‖U‖ ^ 2 * Real.posLog ((1 + ‖closeV S p j k‖) / Hk)) := by
    intro v hv0 hvM
    have hY := cle_quad_arg hx0 hαi hαj hαk hσ31 (hWnn i j) (hWnn j k) hΔ4
    have eY : (x + ‖U * c k‖ ^ 2) / (αi * αk * (Hi * Hk)) =
        (x + ‖U * c k‖ ^ 2) / (αi * αk * ((1 + qij) * (1 + qjk))) * ((1 + qij) / Hi) *
          ((1 + qjk) / Hk) := by
      field_simp
    have hY0 : 0 ≤ (x + ‖U * c k‖ ^ 2) / (αi * αk * ((1 + qij) * (1 + qjk))) := by positivity
    have hl := cle_ylam hϑ hu0 hv0 hA0 (by positivity) (by positivity) (by positivity) hqij0
      hqjk0 hi hk hvM hY0 hY
    rw [← eY, ← hLp] at hl
    have p1 : Real.posLog ((1 + qij) / Hi) ≤ Real.posLog ((1 + ‖closeV S p j i‖) / Hi) :=
      Real.posLog_le_posLog (by have : 0 ≤ (1 + qij) / Hi := by positivity
                                linarith)
        (div_le_div_of_nonneg_right (by linarith) hi.le)
    have p2 : Real.posLog ((1 + qjk) / Hk) ≤ Real.posLog ((1 + ‖closeV S p j k‖) / Hk) :=
      Real.posLog_le_posLog (by have : 0 ≤ (1 + qjk) / Hk := by positivity
                                linarith)
        (div_le_div_of_nonneg_right (by linarith) hk.le)
    have hc0 : 0 ≤ ‖U * c k‖ ^ 2 := sq_nonneg _
    have k1 := mul_le_mul_of_nonneg_left hl hc0
    have k2 := mul_le_mul_of_nonneg_left p1 hc0
    have k3 := mul_le_mul_of_nonneg_left p2 hc0
    rw [hΔ] at k1 k2 k3
    rw [hΔ]
    linarith
  have hl9 := cle_log9
  have hcU : 0 ≤ ‖c k‖ ^ 2 * ‖U‖ ^ 2 := by positivity
  have hrow' : ∑ l, ‖(S - 1) i l + U * c l‖ ^ 2 * φ l = αi * u + T₁ + Qφ := hNe
  change ‖w + U * c k‖ ^ 2 * clipLam ϑ ((∑ l, ‖(S - 1) i l + U * c l‖ ^ 2 * φ l) /
      ∑ l, ‖(S - 1) i l + U * c l‖ ^ 2) (‖w + U * c k‖ ^ 2 / (αi * αk * (Hi * Hk))) ≤
    x * clipLam ϑ u (x / (αi * αk)) +
    2 * (starRingEnd ℂ w * (U * c k)).re * (clipLam ϑ u (x / (αi * αk)) +
      (1 / (1 + x / (αi * αk)) - 1 / (1 + (1 + 1 / (ϑ + u)) * (x / (αi * αk))))) +
    x * (1 / (ϑ + u + x / (αi * αk) / (1 + x / (αi * αk)))) *
      (2 / αi * (U * ∑ l, starRingEnd ℂ ((S - 1) i l) * c l *
        ((phiR r ‖siteVec N i - siteVec N l‖ - u : ℝ) : ℂ)).re) -
    x * (1 / (1 + x / (αi * αk)) - 1 / (1 + (1 + 1 / (ϑ + u)) * (x / (αi * αk)))) *
      (Real.log Hi + Real.log Hk) +
    15000 * x * (‖U‖ ^ 2 * (scatW S i j * αj / (σ ^ 2 * αi)) +
      ‖U‖ ^ 2 * (scatW S i j * αj * A / (σ ^ 2 * αi * u)) + Real.log Hi ^ 2 + Real.log Hk ^ 2) +
    ‖c k‖ ^ 2 * ‖U‖ ^ 2 * (clipLplus S ϑ i j k + (C₁ + 4)) +
    ‖c k‖ ^ 2 * (‖U‖ ^ 2 * Real.posLog ((1 + ‖closeV S p j i‖) / Hi) +
      ‖U‖ ^ 2 * Real.posLog ((1 + ‖closeV S p j k‖) / Hk))
  rw [hrow', hDe, ← hut]
  have hl9C : ‖c k‖ ^ 2 * ‖U‖ ^ 2 * Real.log 9 ≤ ‖c k‖ ^ 2 * ‖U‖ ^ 2 * 3 :=
    mul_le_mul_of_nonneg_left hl9 hcU
  rcases eq_or_lt_of_le hx0 with hx00 | hxpos
  · -- `B_{ik} = 0`
    have hw0 : w = 0 := by
      have : ‖w‖ ^ 2 = 0 := hx00.symm
      exact norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 this)
    have hyb := hy ut hut0 hutM
    rw [← hx00, zero_add] at hyb
    have e1 : ‖w + U * c k‖ ^ 2 = ‖U * c k‖ ^ 2 := by rw [hw0, zero_add]
    rw [e1, ← hx00]
    rw [hΔ] at hyb ⊢
    have hw' : (starRingEnd ℂ w * (U * c k)).re = 0 := by rw [hw0]; simp
    rw [hw']
    have hC : ‖c k‖ ^ 2 * ‖U‖ ^ 2 * 3 ≤ ‖c k‖ ^ 2 * ‖U‖ ^ 2 * (C₁ + 4) :=
      mul_le_mul_of_nonneg_left (by linarith) hcU
    simp only [zero_mul, mul_zero, zero_add, sub_zero, add_zero]
    linarith
  · -- `B_{ik} ≠ 0`
    have hP : x / αi ≤ u := by
      have := Finset.single_le_sum (f := fun l => scatP S i l * φ l)
        (fun l _ => mul_nonneg (div_nonneg (hWnn i l) hαi.le) (hφ0 l)) (Finset.mem_univ k)
      simp only [hφk, mul_one] at this
      exact this
    have hupos : 0 < u := lt_of_lt_of_le (div_pos hxpos hαi) hP
    obtain ⟨v, hv0, hvge, hvle, hvw, hvsq⟩ :=
      cle_row hαi hupos hi hQ0 hQφ0 hT₀sq hT₁sq hN0 hDn
    have hvM : v ≤ 9 * M * (u + qij / (1 + qij) * A) := hvle.trans (max_le huM hutM)
    set H := αi * αk * (Hi * Hk) with hH
    have hH0 : 0 < H := by positivity
    have hq'0 : 0 ≤ ‖w + U * c k‖ ^ 2 / H := by positivity
    have A1 : ‖w + U * c k‖ ^ 2 * clipLam ϑ ut (‖w + U * c k‖ ^ 2 / H) ≤
        ‖w + U * c k‖ ^ 2 * clipLam ϑ v (‖w + U * c k‖ ^ 2 / H) :=
      mul_le_mul_of_nonneg_left (cle_lam_mono hϑ hut0 hvge hq'0) (sq_nonneg _)
    have A2 := cle_taylor hT hϑ hv0.le hH0 w (U * c k)
    have A3 := cle_xterm hϑ hupos hv0 hx0 hD0 hi hk (sq_nonneg ‖U * c k‖)
      (cle_norm_add w (U * c k)).2
    have A4 := hy v hv0.le hvM
    set h := x / (αi * αk) / (1 + x / (αi * αk)) with hh
    have hh0 : 0 ≤ h := by positivity
    have hw0 : 0 ≤ u / (ϑ + h + u) := by positivity
    have hw1 : u / (ϑ + h + u) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have A5 := mul_le_mul_of_nonneg_left (hvw _ hw0 hw1) hx0
    have A6 := mul_le_mul_of_nonneg_left hvsq (by positivity : 0 ≤ 70 * x)
    set R := (U * ∑ l, starRingEnd ℂ ((S - 1) i l) * c l *
      ((phiR r ‖siteVec N i - siteVec N l‖ - u : ℝ) : ℂ)).re with hR
    have e0 : T₁ - u * T₀ = 2 * R := by
      have hs : ∑ l, starRingEnd ℂ ((S - 1) i l) * c l *
          ((phiR r ‖siteVec N i - siteVec N l‖ - u : ℝ) : ℂ) =
          (∑ l, starRingEnd ℂ ((S - 1) i l) * c l * (φ l : ℂ)) -
            (u : ℂ) * ∑ l, starRingEnd ℂ ((S - 1) i l) * c l * ((1 : ℝ) : ℂ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        push_cast; ring
      rw [hR, hT₁, hT₀, hs, show ∀ a b : ℂ, U * (a - (u : ℂ) * b) = U * a - (u : ℂ) * (U * b)
        from fun a b => by ring, Complex.sub_re, Complex.re_ofReal_mul]
      ring
    have e1 : x * (u / (ϑ + h + u) * ((T₁ - u * T₀) / (αi * u))) =
        x * (1 / (ϑ + u + h)) * (2 / αi * R) := by
      rw [e0]; field_simp; ring
    have e2 : Q / αi = ‖U‖ ^ 2 * (scatW S i j * αj / (σ ^ 2 * αi)) := by
      rw [hQ]; field_simp
    have e3 : Qφ / (αi * u) = ‖U‖ ^ 2 * (scatW S i j * αj * A / (σ ^ 2 * αi * u)) := by
      rw [hQφ]; field_simp
    rw [e2, e3] at A5 A6
    have e4 : ‖w + U * c k‖ ^ 2 = x + 2 * (starRingEnd ℂ w * (U * c k)).re + ‖U * c k‖ ^ 2 :=
      (cle_norm_add w (U * c k)).1
    rw [hΔ] at A2 A3 A4
    rw [← hx] at A2
    rw [← hH] at A3
    have hC : ‖c k‖ ^ 2 * ‖U‖ ^ 2 * (C₁ + 3 + 1) ≤ ‖c k‖ ^ 2 * ‖U‖ ^ 2 * (C₁ + 4) :=
      le_of_eq (by ring)
    have hEa : 0 ≤ x * (Real.log Hi ^ 2) := by positivity
    have hEb : 0 ≤ x * (Real.log Hk ^ 2) := by positivity
    have hEc : 0 ≤ x * (‖U‖ ^ 2 * (scatW S i j * αj / (σ ^ 2 * αi)) +
        ‖U‖ ^ 2 * (scatW S i j * αj * A / (σ ^ 2 * αi * u))) := by
      have := hWnn i j; positivity
    linarith

/-! ### Integration against the cutoff law -/

/-- Integrating the pointwise bound behind (43.30) against the cutoff law, with the moments
`𝖤U = ϖμ`, `𝖤|U|² = ϖ(1 + 2 Re(b₀μ)) ≤ 2ϖ` and the logarithmic weight moments. -/
private theorem cle_integrate {ν : Measure ℝ} [IsProbabilityMeasure ν] {U : ℝ → ℂ}
    {Hi Hk f : ℝ → ℝ} {X0 Ψ0 x G lam a b c2 L K ϖ C₂ vi vk : ℝ} (Z1 Z2 μ bb : ℂ)
    (hUm : Measurable U) (hU2 : ∀ y, ‖U y‖ ≤ 2) (hHim : Measurable Hi) (hHkm : Measurable Hk)
    (hli2 : Integrable (fun y => Real.log (Hi y) ^ 2) ν)
    (hlk2 : Integrable (fun y => Real.log (Hk y) ^ 2) ν)
    (hEU : ∫ y, U y ∂ν = (ϖ : ℂ) * μ) (hEU2 : ∫ y, ‖U y‖ ^ 2 ∂ν = ϖ * (1 + 2 * (bb * μ).re))
    (hEU2' : ∫ y, ‖U y‖ ^ 2 ∂ν ≤ 2 * ϖ)
    (hLWi : |∫ y, Real.log (Hi y) ∂ν| + ∫ y, Real.log (Hi y) ^ 2 ∂ν ≤ C₂ * ϖ * vi)
    (hLWk : |∫ y, Real.log (Hk y) ∂ν| + ∫ y, Real.log (Hk y) ^ 2 ∂ν ≤ C₂ * ϖ * vk)
    (hPi : ∫ y, ‖U y‖ ^ 2 * Real.posLog ((1 + vi) / Hi y) ∂ν ≤ C₂ * ϖ)
    (hPk : ∫ y, ‖U y‖ ^ 2 * Real.posLog ((1 + vk) / Hk y) ∂ν ≤ C₂ * ϖ)
    (hvi0 : 0 ≤ vi) (hvk0 : 0 ≤ vk) (hf0 : ∀ᵐ y ∂ν, 0 ≤ f y)
    (hpt : ∀ᵐ y ∂ν, f y ≤ X0 + 2 * (U y * Z1).re * Ψ0 + x * G * (2 * (U y * Z2).re) +
      (-(x * lam)) * (Real.log (Hi y) + Real.log (Hk y)) +
      15000 * x * (‖U y‖ ^ 2 * a + ‖U y‖ ^ 2 * b + (Real.log (Hi y) ^ 2 + Real.log (Hk y) ^ 2)) +
      c2 * (L + K) * ‖U y‖ ^ 2 +
      c2 * (‖U y‖ ^ 2 * Real.posLog ((1 + vi) / Hi y) +
        ‖U y‖ ^ 2 * Real.posLog ((1 + vk) / Hk y)))
    (hx : 0 ≤ x) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hc2 : 0 ≤ c2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ y, f y ∂ν ≤ X0 + 2 * ϖ * Ψ0 * (μ * Z1).re + x * G * (2 * ϖ * (μ * Z2).re) +
      x * (C₂ * ϖ * vi + C₂ * ϖ * vk) +
      15000 * x * (2 * ϖ * a + 2 * ϖ * b + (C₂ * ϖ * vi + C₂ * ϖ * vk)) +
      c2 * (L + K) * (ϖ * (1 + 2 * (bb * μ).re)) + c2 * (2 * (C₂ * ϖ)) := by
  have hli : Integrable (fun y => Real.log (Hi y)) ν := cle_int_of_sq hHim.log hli2
  have hlk : Integrable (fun y => Real.log (Hk y)) ν := cle_int_of_sq hHkm.log hlk2
  have hpi := cle_int_pl (X := 1 + vi) (by linarith) hUm hU2 hHim hli
  have hpk := cle_int_pl (X := 1 + vk) (by linarith) hUm hU2 hHkm hlk
  have hUi : Integrable U ν := Integrable.of_bound hUm.aestronglyMeasurable 2 (ae_of_all _ hU2)
  have hU2i : Integrable (fun y => ‖U y‖ ^ 2) ν :=
    Integrable.of_bound (hUm.norm.pow_const 2).aestronglyMeasurable 4 (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [hU2 y, norm_nonneg (U y)])
  have hre : ∀ Z : ℂ, Integrable (fun y => (U y * Z).re) ν ∧
      ∫ y, (U y * Z).re ∂ν = ϖ * (μ * Z).re := by
    intro Z
    have hc : Integrable (fun y => U y * Z) ν := hUi.mul_const Z
    refine ⟨hc.re, ?_⟩
    rw [show (∫ y, (U y * Z).re ∂ν) = (∫ y, U y * Z ∂ν).re from integral_re hc,
      integral_mul_const, hEU, mul_assoc, Complex.re_ofReal_mul]
  obtain ⟨h1i, h1e⟩ := hre Z1
  obtain ⟨h2i, h2e⟩ := hre Z2
  have J1 : Integrable (fun y => 2 * (U y * Z1).re * Ψ0) ν := (h1i.const_mul 2).mul_const Ψ0
  have J2 : Integrable (fun y => x * G * (2 * (U y * Z2).re)) ν := (h2i.const_mul 2).const_mul _
  have J3 : Integrable (fun y => (-(x * lam)) * (Real.log (Hi y) + Real.log (Hk y))) ν :=
    (hli.add hlk).const_mul _
  have J4u : Integrable (fun y => ‖U y‖ ^ 2 * a + ‖U y‖ ^ 2 * b) ν :=
    (hU2i.mul_const a).add (hU2i.mul_const b)
  have hl2 : Integrable (fun y => Real.log (Hi y) ^ 2 + Real.log (Hk y) ^ 2) ν := hli2.add hlk2
  have J4v : Integrable (fun y => ‖U y‖ ^ 2 * a + ‖U y‖ ^ 2 * b +
      (Real.log (Hi y) ^ 2 + Real.log (Hk y) ^ 2)) ν := J4u.add hl2
  have J4 : Integrable (fun y => 15000 * x * (‖U y‖ ^ 2 * a + ‖U y‖ ^ 2 * b +
      (Real.log (Hi y) ^ 2 + Real.log (Hk y) ^ 2))) ν := J4v.const_mul _
  have J5 : Integrable (fun y => c2 * (L + K) * ‖U y‖ ^ 2) ν := hU2i.const_mul _
  have J6 : Integrable (fun y => c2 * (‖U y‖ ^ 2 * Real.posLog ((1 + vi) / Hi y) +
      ‖U y‖ ^ 2 * Real.posLog ((1 + vk) / Hk y))) ν := (hpi.add hpk).const_mul _
  have I1 : Integrable (fun y => X0 + 2 * (U y * Z1).re * Ψ0) ν := (integrable_const _).add J1
  have I2 : Integrable (fun y => X0 + 2 * (U y * Z1).re * Ψ0 + x * G * (2 * (U y * Z2).re)) ν :=
    I1.add J2
  have I3 : Integrable (fun y => X0 + 2 * (U y * Z1).re * Ψ0 + x * G * (2 * (U y * Z2).re) +
      (-(x * lam)) * (Real.log (Hi y) + Real.log (Hk y))) ν := I2.add J3
  have I4 : Integrable (fun y => X0 + 2 * (U y * Z1).re * Ψ0 + x * G * (2 * (U y * Z2).re) +
      (-(x * lam)) * (Real.log (Hi y) + Real.log (Hk y)) +
      15000 * x * (‖U y‖ ^ 2 * a + ‖U y‖ ^ 2 * b +
        (Real.log (Hi y) ^ 2 + Real.log (Hk y) ^ 2))) ν := I3.add J4
  have I5 : Integrable (fun y => X0 + 2 * (U y * Z1).re * Ψ0 + x * G * (2 * (U y * Z2).re) +
      (-(x * lam)) * (Real.log (Hi y) + Real.log (Hk y)) +
      15000 * x * (‖U y‖ ^ 2 * a + ‖U y‖ ^ 2 * b +
        (Real.log (Hi y) ^ 2 + Real.log (Hk y) ^ 2)) + c2 * (L + K) * ‖U y‖ ^ 2) ν := I4.add J5
  have I6 : Integrable (fun y => X0 + 2 * (U y * Z1).re * Ψ0 + x * G * (2 * (U y * Z2).re) +
      (-(x * lam)) * (Real.log (Hi y) + Real.log (Hk y)) +
      15000 * x * (‖U y‖ ^ 2 * a + ‖U y‖ ^ 2 * b +
        (Real.log (Hi y) ^ 2 + Real.log (Hk y) ^ 2)) + c2 * (L + K) * ‖U y‖ ^ 2 +
      c2 * (‖U y‖ ^ 2 * Real.posLog ((1 + vi) / Hi y) +
        ‖U y‖ ^ 2 * Real.posLog ((1 + vk) / Hk y))) ν := I5.add J6
  have hmono := integral_mono_of_nonneg hf0 I6 hpt
  rw [integral_add I5 J6, integral_add I4 J5, integral_add I3 J4, integral_add I2 J3,
    integral_add I1 J2, integral_add (integrable_const _) J1, integral_const,
    integral_mul_const, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add hli hlk, integral_add J4u hl2, integral_add (hU2i.mul_const a)
      (hU2i.mul_const b), integral_mul_const, integral_mul_const, integral_add hli2 hlk2,
    integral_add hpi hpk, h1e, h2e, hEU2] at hmono
  simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
  have hEU2'' : ϖ * (1 + 2 * (bb * μ).re) ≤ 2 * ϖ := hEU2 ▸ hEU2'
  -- the logarithmic terms
  have hai : -(lam * ∫ y, Real.log (Hi y) ∂ν) ≤ |∫ y, Real.log (Hi y) ∂ν| := by
    have h1 := mul_le_mul_of_nonneg_left (neg_le_abs (∫ y, Real.log (Hi y) ∂ν)) hlam0
    have h2 := mul_le_of_le_one_left (abs_nonneg (∫ y, Real.log (Hi y) ∂ν)) hlam1
    linarith
  have hak : -(lam * ∫ y, Real.log (Hk y) ∂ν) ≤ |∫ y, Real.log (Hk y) ∂ν| := by
    have h1 := mul_le_mul_of_nonneg_left (neg_le_abs (∫ y, Real.log (Hk y) ∂ν)) hlam0
    have h2 := mul_le_of_le_one_left (abs_nonneg (∫ y, Real.log (Hk y) ∂ν)) hlam1
    linarith
  have hE2i : 0 ≤ ∫ y, Real.log (Hi y) ^ 2 ∂ν := integral_nonneg fun y => sq_nonneg _
  have hE2k : 0 ≤ ∫ y, Real.log (Hk y) ^ 2 ∂ν := integral_nonneg fun y => sq_nonneg _
  have k1 : -(x * lam) * (∫ y, Real.log (Hi y) ∂ν + ∫ y, Real.log (Hk y) ∂ν) ≤
      x * (C₂ * ϖ * vi + C₂ * ϖ * vk) := by
    have : -(x * lam) * (∫ y, Real.log (Hi y) ∂ν + ∫ y, Real.log (Hk y) ∂ν) =
        x * (-(lam * ∫ y, Real.log (Hi y) ∂ν) + -(lam * ∫ y, Real.log (Hk y) ∂ν)) := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ hx
    have := abs_nonneg (∫ y, Real.log (Hi y) ∂ν)
    have := abs_nonneg (∫ y, Real.log (Hk y) ∂ν)
    linarith
  have k2 : 15000 * x * ((∫ y, ‖U y‖ ^ 2 ∂ν) * a + (∫ y, ‖U y‖ ^ 2 ∂ν) * b +
      (∫ y, Real.log (Hi y) ^ 2 ∂ν + ∫ y, Real.log (Hk y) ^ 2 ∂ν)) ≤
      15000 * x * (2 * ϖ * a + 2 * ϖ * b + (C₂ * ϖ * vi + C₂ * ϖ * vk)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have m1 := mul_le_mul_of_nonneg_right hEU2' ha
    have m2 := mul_le_mul_of_nonneg_right hEU2' hb
    have := abs_nonneg (∫ y, Real.log (Hi y) ∂ν)
    have := abs_nonneg (∫ y, Real.log (Hk y) ∂ν)
    linarith
  have k3 : c2 * (∫ y, ‖U y‖ ^ 2 * Real.posLog ((1 + vi) / Hi y) ∂ν +
      ∫ y, ‖U y‖ ^ 2 * Real.posLog ((1 + vk) / Hk y) ∂ν) ≤ c2 * (2 * (C₂ * ϖ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc2
  rw [← hEU2] at hmono ⊢
  have e : x * G * (2 * (ϖ * (μ * Z2).re)) = x * G * (2 * ϖ * (μ * Z2).re) := by ring
  have e' : 2 * (ϖ * (μ * Z1).re) * Ψ0 = 2 * ϖ * Ψ0 * (μ * Z1).re := by ring
  linarith

/-- The bookkeeping of the error terms of (43.30): the logarithmic weights, the squared
errors and the `|U|²` terms are absorbed into `ϖ|c_{ik}|²(L⁺ + C + Cℓ|μ|)` and
`CϖW_{ik}(q_{ij}(1 + A_{ij}/u) + q_{kj})`. -/
private theorem cle_book {x a b c2 L K ϖ C₂ C₁ vi vk qij qkj Au ℓ m rb : ℝ} (hx : 0 ≤ x)
    (hϖ : 0 ≤ ϖ) (hc2 : 0 ≤ c2) (hC₂ : 0 < C₂) (hC₁ : 0 < C₁)
    (hvi : vi ≤ 2 * qij) (hvk : vk ≤ 2 * qkj) (ha : a ≤ 2 * qij) (hb : b ≤ 2 * (qij * Au))
    (hAu : 0 ≤ Au) (hqij : 0 ≤ qij) (hqkj : 0 ≤ qkj) (hL0 : 0 ≤ L) (hL : L ≤ 3 * ℓ)
    (hℓ : 1 ≤ ℓ) (hK : K = C₁ + 4) (hm : 0 ≤ m) (hrb : rb ≤ m) :
    x * (C₂ * ϖ * vi + C₂ * ϖ * vk) +
        15000 * x * (2 * ϖ * a + 2 * ϖ * b + (C₂ * ϖ * vi + C₂ * ϖ * vk)) +
        c2 * (L + K) * (ϖ * (1 + 2 * rb)) + c2 * (2 * (C₂ * ϖ)) ≤
      ϖ * c2 * (L + (2 * C₁ + 40000 * C₂ + 60000) +
          (2 * C₁ + 40000 * C₂ + 60000) * ℓ * m) +
        (2 * C₁ + 40000 * C₂ + 60000) * ϖ * x * (qij * (1 + Au) + qkj) := by
  set C := 2 * C₁ + 40000 * C₂ + 60000 with hC
  have hP : 0 ≤ x * ϖ := mul_nonneg hx hϖ
  have t1 : x * (C₂ * ϖ * vi + C₂ * ϖ * vk) +
      15000 * x * (2 * ϖ * a + 2 * ϖ * b + (C₂ * ϖ * vi + C₂ * ϖ * vk)) =
      x * ϖ * (15001 * (C₂ * vi + C₂ * vk) + 30000 * (a + b)) := by ring
  have hc1 := mul_le_mul_of_nonneg_left hvi hC₂.le
  have hc2' := mul_le_mul_of_nonneg_left hvk hC₂.le
  have n1 : 0 ≤ C₂ * (qij * Au) := by positivity
  have n2 : 0 ≤ C₁ * qij := by positivity
  have n3 : 0 ≤ C₁ * (qij * Au) := by positivity
  have n4 : 0 ≤ C₁ * qkj := by positivity
  have n5 : 0 ≤ C₂ * qij := by positivity
  have n6 : 0 ≤ C₂ * qkj := by positivity
  have n7 : 0 ≤ qij * Au := by positivity
  have t2 : 15001 * (C₂ * vi + C₂ * vk) + 30000 * (a + b) ≤ C * (qij * (1 + Au) + qkj) := by
    have e : C * (qij * (1 + Au) + qkj) = 2 * (C₁ * qij) + 2 * (C₁ * (qij * Au)) +
        2 * (C₁ * qkj) + 40000 * (C₂ * qij) + 40000 * (C₂ * (qij * Au)) + 40000 * (C₂ * qkj) +
        60000 * qij + 60000 * (qij * Au) + 60000 * qkj := by rw [hC]; ring
    rw [e]
    have e2 : C₂ * (2 * qij) = 2 * (C₂ * qij) := by ring
    have e3 : C₂ * (2 * qkj) = 2 * (C₂ * qkj) := by ring
    rw [e2] at hc1; rw [e3] at hc2'
    linarith
  have tx := mul_le_mul_of_nonneg_left t2 hP
  have hLK : 0 ≤ L + K := by rw [hK]; linarith
  have s1 : (L + K) * (1 + 2 * rb) ≤ (L + K) + 2 * ((L + K) * m) := by
    have := mul_le_mul_of_nonneg_left hrb hLK
    linarith
  have hKℓ : K ≤ K * ℓ := le_mul_of_one_le_right (by rw [hK]; linarith) hℓ
  have s2 : (L + K) * m ≤ (3 + K) * ℓ * m := by
    refine mul_le_mul_of_nonneg_right ?_ hm
    linarith
  have hℓm : 0 ≤ ℓ * m := by positivity
  have hCm : 0 ≤ C₂ * (ℓ * m) := by positivity
  have hC1m : 0 ≤ C₁ * (ℓ * m) := by positivity
  have s3 : (L + K) * (1 + 2 * rb) + 2 * C₂ ≤ L + C + C * ℓ * m := by
    have e : (3 + K) * ℓ * m = 7 * (ℓ * m) + C₁ * (ℓ * m) := by rw [hK]; ring
    have e' : C * ℓ * m = 2 * (C₁ * (ℓ * m)) + 40000 * (C₂ * (ℓ * m)) + 60000 * (ℓ * m) := by
      rw [hC]; ring
    have hKC : K + 2 * C₂ ≤ C := by rw [hK, hC]; linarith
    rw [e] at s2
    rw [e']
    linarith
  have tc := mul_le_mul_of_nonneg_left s3 (mul_nonneg hc2 hϖ)
  have e4 : c2 * (L + K) * (ϖ * (1 + 2 * rb)) + c2 * (2 * (C₂ * ϖ)) =
      c2 * ϖ * ((L + K) * (1 + 2 * rb) + 2 * C₂) := by ring
  have e5 : ϖ * c2 * (L + C + C * ℓ * m) = c2 * ϖ * (L + C + C * ℓ * m) := by ring
  have e6 : C * ϖ * x * (qij * (1 + Au) + qkj) = x * ϖ * (C * (qij * (1 + Au) + qkj)) := by ring
  linarith [t1, e4, e5, e6, tx, tc]

/-- The size of `L⁺`: for `0 ≤ X ≤ 4` and `0 < ϑ ≤ e⁻¹`, `0 ≤ log(1 + X/ϑ) ≤ 3ℓ` with
`ℓ = log ϑ⁻¹ ≥ 1`. -/
private theorem cle_Lp {ϑ X : ℝ} (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) (hX0 : 0 ≤ X)
    (hX : X ≤ 4) :
    0 ≤ Real.log (1 + X / ϑ) ∧ Real.log (1 + X / ϑ) ≤ 3 * Real.log ϑ⁻¹ ∧
      1 ≤ Real.log ϑ⁻¹ := by
  have hℓ : 1 ≤ Real.log ϑ⁻¹ := by
    rw [Real.log_inv]
    have := Real.log_le_log hϑ hϑe
    rw [Real.log_exp] at this
    linarith
  have hϑ1 : ϑ ≤ 1 := hϑe.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hX' : 0 ≤ X / ϑ := by positivity
  refine ⟨Real.log_nonneg (by linarith), ?_, hℓ⟩
  have h5 : Real.log 5 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    have h4 := pow_le_pow_left₀ (by norm_num) h.le 2
    rw [h2]; norm_num at h4 ⊢; linarith
  have hle : 1 + X / ϑ ≤ 5 * ϑ⁻¹ := by
    have h1 : 1 ≤ ϑ⁻¹ := by rw [one_le_inv₀ hϑ]; exact hϑ1
    have h2 : X / ϑ ≤ 4 * ϑ⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hX (by positivity)
    linarith
  calc Real.log (1 + X / ϑ) ≤ Real.log (5 * ϑ⁻¹) := Real.log_le_log (by positivity) hle
    _ = Real.log 5 + Real.log ϑ⁻¹ := Real.log_mul (by norm_num) (by positivity)
    _ ≤ 3 * Real.log ϑ⁻¹ := by linarith

/-- A row average of values in `[0, 1]` is at most `1`: `Σ_l P_{il} f_l ≤ 1`. -/
private theorem cle_avg_le {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {i : Site N}
    (hα : 0 < scatAlpha S i) {f : Site N → ℝ} (hf1 : ∀ l, f l ≤ 1) :
    ∑ l, scatP S i l * f l ≤ 1 := by
  have hP : ∀ l, 0 ≤ scatP S i l := fun l => div_nonneg (cle_W_le S i l).1 hα.le
  calc ∑ l, scatP S i l * f l ≤ ∑ l, scatP S i l :=
        Finset.sum_le_sum fun l _ => mul_le_of_le_one_right (hP l) (hf1 l)
    _ = 1 := by
        unfold scatP
        rw [← Finset.sum_div]
        exact div_self hα.ne'

/-- (43.30): the mean of `W'_{ik} Λ(ũ, q'_{ik})` over one closure at `j`, with the
intermediate row argument `ũ` (right weights removed) and the exact new link ratio. -/
theorem clip_entry {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ c₀ →
    ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ Real.exp (-1) →
    ∀ {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ), S ∈ unitaryGroup (Site N) ℂ →
      Sᵀ = S → ∀ p : ℝ, 0 < p → p ≤ 1 / 32 → ∀ j : Site N, closeRowSigma S p j ≠ 0 →
      ∀ i k : Site N, 0 < ‖siteVec N i - siteVec N k‖ →
      let ν := shiftLaw χ Λ β.toNNReal
      let b₀ := closeB0 S p j
      let ϖ := closeAperture b₀
      let μ := closeMean ν β b₀
      let c := closeC S p j
      let W := scatW S
      let z := ‖siteVec N i - siteVec N k‖
      let u := rowU S z i
      let ℓ := Real.log ϑ⁻¹
      let W' : ℝ → Site N → Site N → ℝ := fun y a d => ‖closeNew S p j (closePhase β y) a d‖ ^ 2
      let ut : ℝ → ℝ := fun y =>
        (∑ l, W' y i l / closeNu p j l * phiR z ‖siteVec N i - siteVec N l‖) /
          ∑ l, W' y i l / closeNu p j l
      ∫ y, W' y i k * clipLam ϑ (ut y) (wQ (W' y) i k) ∂ν ≤ closeNu p j i * closeNu p j k *
        (W i k * clipLam ϑ u (wQ W i k) +
          2 * ϖ * deriv (fun x => x * clipLam ϑ u (x / (scatAlpha S i * scatAlpha S k)))
              (W i k) * (starRingEnd ℂ ((S - 1) i k) * μ * c i k).re +
          W i k * deriv (fun u' => clipLam ϑ u' (wQ W i k)) u *
            (2 * ϖ / scatAlpha S i * (∑ l, starRingEnd ℂ ((S - 1) i l) * μ * c i l *
              ((phiR z ‖siteVec N i - siteVec N l‖ - u : ℝ) : ℂ)).re) +
          ϖ * ‖c i k‖ ^ 2 * (clipLplus S ϑ i j k + C + C * ℓ * ‖μ‖) +
          C * ϖ * W i k * (wQ W i j * (1 + rowA S z i j / u) + wQ W k j)) := by
  obtain ⟨C₁, hC₁, hT⟩ := entry_taylor
  obtain ⟨c₁, hc₁, hUm⟩ := close_U_moments hχ
  obtain ⟨c₂, C₂, hc₂, hC₂, hlw⟩ := log_weight_moments hχ
  refine ⟨min (min c₁ c₂) (1 / 2), 2 * C₁ + 40000 * C₂ + 60000, by positivity, by positivity, ?_⟩
  intro β Λ hβ hΛ hw ϑ hϑ hϑe N _ S hS hsym p hp0 hp j hσ i k hz
  dsimp only
  have hw1 : β / Λ ≤ c₁ := hw.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hw2 : β / Λ ≤ c₂ := hw.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hw3 : β / Λ ≤ 1 / 2 := hw.trans (min_le_right _ _)
  obtain ⟨hprob, hdom⟩ := cle_dom hχ hβ hΛ hw3
  obtain ⟨hσpos, hσα, hσle, hα4⟩ := cle_sigma hS hp0 hp hσ
  have hZ := norm_closePhase hβ
  have hrank := fun (z : ℂ) (hz : ‖z‖ = 1) => close_rank_one hS hsym hp0 hp j hσ hz
  obtain ⟨-, -, hap, hϖv, hqv, -⟩ := hrank 1 (by simp)
  have hϖpos : 0 < closeAperture (closeB0 S p j) := by rw [hap]; positivity
  have hb : ‖closeB0 S p j‖ < 1 := by
    have := hϖpos; unfold closeAperture at this; nlinarith [norm_nonneg (closeB0 S p j)]
  have hϖ8 : closeAperture (closeB0 S p j) ≤ 1 / 8 := by
    rw [hap]; nlinarith [mul_le_mul_of_nonneg_left (hσle.trans hα4) hp0.le]
  have hϖv' : ∀ d, closeAperture (closeB0 S p j) * ‖closeV S p j d‖ ≤ 1 / 32 := by
    intro d
    rw [hϖv d]
    have h1 : scatP S d j ≤ 1 := by
      unfold scatP
      rcases eq_or_ne (scatAlpha S d) 0 with h | h
      · rw [h, div_zero]; norm_num
      · exact div_le_one_of_le₀ (cle_W_le S d j).2 ((cle_W_le S d j).1.trans (cle_W_le S d j).2)
    have h0 : 0 ≤ scatP S d j := by
      unfold scatP
      exact div_nonneg (cle_W_le S d j).1 ((cle_W_le S d j).1.trans (cle_W_le S d j).2)
    nlinarith
  have hHnn : ∀ d, ∀ z : ℂ, ‖z‖ = 1 →
      0 ≤ 1 - 2 * (closeU (closeB0 S p j) z * closeV S p j d).re :=
    fun d z hz => (hrank z hz).2.2.2.2.2 d
  obtain ⟨-, hEU, hEU2, hEU2'⟩ := hUm β Λ hβ hΛ hw1 (closeB0 S p j) hb
  have hLWi := hlw β Λ hβ hΛ hw2 _ (closeV S p j i) hb hϖ8 (hϖv' i) (hHnn i)
  have hLWk := hlw β Λ hβ hΛ hw2 _ (closeV S p j k) hb hϖ8 (hϖv' k) (hHnn k)
  have hLIi := cle_logH_int hβ hdom hb (hϖv' i) (hHnn i)
  have hLIk := cle_logH_int hβ hdom hb (hϖv' k) (hHnn k)
  have hsymm : ∀ a d, (S - 1) a d = (S - 1) d a := by
    intro a d
    have := congrFun (congrFun hsym a) d
    simp only [Matrix.transpose_apply] at this
    simp only [Matrix.sub_apply, Matrix.one_apply, this]
    by_cases h : a = d
    · simp [h]
    · simp [h, Ne.symm h]
  have hνpos : ∀ d, 0 < closeNu p j d := by
    intro d; unfold closeNu; split_ifs <;> linarith
  have hν1 : ∀ d, closeNu p j d ≤ 1 := by
    intro d; unfold closeNu; split_ifs <;> linarith
  have hN : 0 < closeNu p j i * closeNu p j k := mul_pos (hνpos i) (hνpos k)
  have hαi0 : 0 ≤ scatAlpha S i := (cle_W_le S i i).1.trans (cle_W_le S i i).2
  have hαk0 : 0 ≤ scatAlpha S k := (cle_W_le S k k).1.trans (cle_W_le S k k).2
  have hNorm : ∀ y a d, ‖closeNew S p j (closePhase β y) a d‖ ^ 2 =
      closeNu p j a * closeNu p j d *
        ‖(S - 1) a d + closeU (closeB0 S p j) (closePhase β y) * closeC S p j a d‖ ^ 2 := by
    intro y a d
    rw [(hrank _ (hZ y)).1 a d, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (mul_pos (hνpos a) (hνpos d)).le]
  -- the integrand at every phase
  have hid : ∀ y, ‖closeNew S p j (closePhase β y) i k‖ ^ 2 *
      clipLam ϑ ((∑ l, ‖closeNew S p j (closePhase β y) i l‖ ^ 2 / closeNu p j l *
          phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖) /
        ∑ l, ‖closeNew S p j (closePhase β y) i l‖ ^ 2 / closeNu p j l)
        (wQ (fun a d => ‖closeNew S p j (closePhase β y) a d‖ ^ 2) i k) =
      closeNu p j i * closeNu p j k *
        (‖(S - 1) i k + closeU (closeB0 S p j) (closePhase β y) * closeC S p j i k‖ ^ 2 *
          clipLam ϑ ((∑ l, ‖(S - 1) i l + closeU (closeB0 S p j) (closePhase β y) *
              closeC S p j i l‖ ^ 2 *
                phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖) /
            ∑ l, ‖(S - 1) i l + closeU (closeB0 S p j) (closePhase β y) * closeC S p j i l‖ ^ 2)
            (‖(S - 1) i k + closeU (closeB0 S p j) (closePhase β y) * closeC S p j i k‖ ^ 2 /
              (scatAlpha S i * scatAlpha S k *
                ((1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j i).re) *
                  (1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j k).re))))) := by
    intro y
    have hz := hZ y
    have hrow := fun d => cle_row_sum hS hsym hp0 hp hσ hz d
    have hdiv : ∀ l, ‖closeNew S p j (closePhase β y) i l‖ ^ 2 / closeNu p j l =
        closeNu p j i *
          ‖(S - 1) i l + closeU (closeB0 S p j) (closePhase β y) * closeC S p j i l‖ ^ 2 := by
      intro l
      rw [hNorm y i l]
      field_simp [(hνpos l).ne']
    have hq' : wQ (fun a d => ‖closeNew S p j (closePhase β y) a d‖ ^ 2) i k =
        ‖(S - 1) i k + closeU (closeB0 S p j) (closePhase β y) * closeC S p j i k‖ ^ 2 /
          (scatAlpha S i * scatAlpha S k *
            ((1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j i).re) *
              (1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j k).re))) := by
      unfold wQ
      rw [hrow i, hrow k]
      dsimp only
      rw [hNorm y i k]
      unfold closeHfac
      rw [show closeNu p j i * scatAlpha S i *
          (1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j i).re) *
          (closeNu p j k * scatAlpha S k *
            (1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j k).re)) =
          closeNu p j i * closeNu p j k * (scatAlpha S i * scatAlpha S k *
            ((1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j i).re) *
              (1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j k).re))) by ring]
      rw [mul_div_mul_left _ _ hN.ne']
    simp only [hdiv, mul_assoc (closeNu p j i), ← Finset.mul_sum]
    rw [mul_div_mul_left _ _ (hνpos i).ne', hq', hNorm y i k]
    ring
  refine (integral_congr_ae (ae_of_all _ hid)).trans_le ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hN.le
  rcases eq_or_lt_of_le (mul_nonneg hαi0 hαk0) with hH0 | hH0
  · -- a zero row: both sides vanish
    have hwk : (S - 1) i k = 0 ∧ closeC S p j i k = 0 := by
      rcases mul_eq_zero.1 hH0.symm with h | h
      · exact ⟨cle_row_zero h k, by simp [closeC, cle_row_zero h j]⟩
      · refine ⟨by rw [hsymm]; exact cle_row_zero h i, ?_⟩
        simp [closeC, hsymm j k, cle_row_zero h j]
    have hW0 : scatW S i k = 0 := by simp [scatW, hwk.1]
    simp [hwk.1, hwk.2, hW0]
  -- the main case `α_i α_k > 0`
  have hαi : 0 < scatAlpha S i := lt_of_le_of_ne hαi0 (fun h => by
    rw [← h, zero_mul] at hH0; exact lt_irrefl _ hH0)
  have hαk : 0 < scatAlpha S k := lt_of_le_of_ne hαk0 (fun h => by
    rw [← h, mul_zero] at hH0; exact lt_irrefl _ hH0)
  have hαj : 0 < scatAlpha S j := lt_of_lt_of_le hσpos hσle
  have := hprob
  have hUm' := cle_meas_U (closeB0 S p j) β
  have hU2 : ∀ y, ‖closeU (closeB0 S p j) (closePhase β y)‖ ≤ 2 := fun y => cle_U_le hb (hZ y)
  have hHm : ∀ d, Measurable fun y =>
      1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j d).re := fun d =>
    measurable_const.sub (measurable_const.mul (Complex.measurable_re.comp (hUm'.mul_const _)))
  have hσ31 : 31 / 32 * scatAlpha S j ≤ closeRowSigma S p j := by nlinarith
  -- the row bound `α_i H_i ≤ Σ_l |b̃_l|²` at every phase
  have hrowb : ∀ y, scatAlpha S i *
      (1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j i).re) ≤
      ∑ l, ‖(S - 1) i l + closeU (closeB0 S p j) (closePhase β y) * closeC S p j i l‖ ^ 2 := by
    intro y
    have hr := cle_row_sum hS hsym hp0 hp hσ (hZ y) i
    simp only [closeHfac, wAlpha] at hr
    have hle : ∑ l, ‖closeNew S p j (closePhase β y) i l‖ ^ 2 ≤ closeNu p j i *
        ∑ l, ‖(S - 1) i l + closeU (closeB0 S p j) (closePhase β y) * closeC S p j i l‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [hNorm y i l]
      have h0 : 0 ≤ closeNu p j i *
          ‖(S - 1) i l + closeU (closeB0 S p j) (closePhase β y) * closeC S p j i l‖ ^ 2 :=
        mul_nonneg (hνpos i).le (sq_nonneg _)
      have := mul_le_mul_of_nonneg_right (hν1 l) h0
      linarith
    rw [hr, mul_assoc] at hle
    exact le_of_mul_le_mul_left hle (hνpos i)
  -- the scalars of the bound
  set u := rowU S ‖siteVec N i - siteVec N k‖ i with hu
  set q := wQ (scatW S) i k with hq
  have hx0 : 0 ≤ scatW S i k := (cle_W_le S i k).1
  have hq0 : 0 ≤ q := div_nonneg hx0 (mul_nonneg hαi0 hαk0)
  have hφ0 : ∀ l, 0 ≤ phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖ :=
    fun l => le_min zero_le_one (by positivity)
  have hφ1 : ∀ l, phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖ ≤ 1 :=
    fun l => min_le_left _ _
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun l _ =>
    mul_nonneg (div_nonneg (cle_W_le S i l).1 hαi.le) (hφ0 l)
  have hu1 : u ≤ 1 := cle_avg_le S hαi hφ1
  have hA0 : 0 ≤ rowA S ‖siteVec N i - siteVec N k‖ i j := Finset.sum_nonneg fun l _ =>
    mul_nonneg (div_nonneg (cle_W_le S j l).1 hαj.le) (hφ0 l)
  have hA1 : rowA S ‖siteVec N i - siteVec N k‖ i j ≤ 1 := cle_avg_le S hαj hφ1
  have hlam := cle_lam_mem (A := 1 / (ϑ + u)) (by positivity) hq0
  obtain ⟨hL0, hL, hℓ⟩ := cle_Lp
    (X := u + wH (scatW S) i j * rowA S ‖siteVec N i - siteVec N k‖ i j +
      wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k) hϑ hϑe
    (by have := (cle_wH S i j).1; have := (cle_wH S i k).1; have := (cle_wH S j k).1; positivity)
    (by
      have h1 := cle_wH S i j; have h2 := cle_wH S i k; have h3 := cle_wH S j k
      have h4 : wH (scatW S) i j * rowA S ‖siteVec N i - siteVec N k‖ i j ≤ 1 :=
        (mul_le_mul h1.2 hA1 hA0 zero_le_one).trans (by norm_num)
      have h5 : wH (scatW S) i j * wH (scatW S) j k ≤ 1 :=
        (mul_le_mul h1.2 h3.2 h3.1 zero_le_one).trans (by norm_num)
      linarith)
  -- the coefficients of the squared errors
  set a := scatW S i j * scatAlpha S j / (closeRowSigma S p j ^ 2 * scatAlpha S i) with ha
  have hWij := (cle_W_le S i j).1
  have ha0 : 0 ≤ a := by positivity
  have ha2 : a ≤ 2 * wQ (scatW S) i j := by
    have hσsq : (31 / 32 * scatAlpha S j) ^ 2 ≤ closeRowSigma S p j ^ 2 :=
      pow_le_pow_left₀ (by positivity) hσ31 2
    have h1 : a ≤ scatW S i j * scatAlpha S j / ((31 / 32 * scatAlpha S j) ^ 2 * scatAlpha S i) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hσsq hαi.le)
    have h2 : scatW S i j * scatAlpha S j / ((31 / 32 * scatAlpha S j) ^ 2 * scatAlpha S i) =
        1024 / 961 * (scatW S i j / (scatAlpha S i * scatAlpha S j)) := by
      field_simp; ring
    have h3 : 0 ≤ scatW S i j / (scatAlpha S i * scatAlpha S j) := by positivity
    have h4 : wQ (scatW S) i j = scatW S i j / (scatAlpha S i * scatAlpha S j) := rfl
    rw [h4]; linarith
  set b := scatW S i j * scatAlpha S j * rowA S ‖siteVec N i - siteVec N k‖ i j /
    (closeRowSigma S p j ^ 2 * scatAlpha S i * u) with hbdef
  have hAu : 0 ≤ rowA S ‖siteVec N i - siteVec N k‖ i j / u := div_nonneg hA0 hu0
  have hb0 : 0 ≤ b := by positivity
  have hb2 : b ≤ 2 * (wQ (scatW S) i j * (rowA S ‖siteVec N i - siteVec N k‖ i j / u)) := by
    have e : b = a * (rowA S ‖siteVec N i - siteVec N k‖ i j / u) := by rw [hbdef, ha]; ring
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha2 hAu
  have hvi2 : ‖closeV S p j i‖ ≤ 2 * wQ (scatW S) i j := by
    have := (hqv i).2
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * (1 - p) by linarith)
      (norm_nonneg (closeV S p j i))
    linarith
  have hvk2 : ‖closeV S p j k‖ ≤ 2 * wQ (scatW S) k j := by
    have := (hqv k).2
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * (1 - p) by linarith)
      (norm_nonneg (closeV S p j k))
    linarith
  have hrb : (closeB0 S p j * closeMean (shiftLaw χ Λ β.toNNReal) β (closeB0 S p j)).re ≤
      ‖closeMean (shiftLaw χ Λ β.toNNReal) β (closeB0 S p j)‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hb.le
  -- the integral of the pointwise bound
  set μ := closeMean (shiftLaw χ Λ β.toNNReal) β (closeB0 S p j) with hμ
  set ϖ := closeAperture (closeB0 S p j) with hϖ
  set Ψ0 := clipLam ϑ u q + (1 / (1 + q) - 1 / (1 + (1 + 1 / (ϑ + u)) * q)) with hΨ0
  set G := 1 / (ϑ + u + q / (1 + q)) / scatAlpha S i with hG
  set Z1 := starRingEnd ℂ ((S - 1) i k) * closeC S p j i k with hZ1
  set Z2 := ∑ l, starRingEnd ℂ ((S - 1) i l) * closeC S p j i l *
    ((phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖ - u : ℝ) : ℂ) with hZ2
  refine (cle_integrate (Hi := fun y =>
      1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j i).re)
    (Hk := fun y => 1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j k).re)
    (X0 := scatW S i k * clipLam ϑ u q) (Ψ0 := Ψ0) (x := scatW S i k) (G := G)
    (lam := 1 / (1 + q) - 1 / (1 + (1 + 1 / (ϑ + u)) * q)) (a := a) (b := b)
    (c2 := ‖closeC S p j i k‖ ^ 2) (L := clipLplus S ϑ i j k) (K := C₁ + 4)
    Z1 Z2 μ (closeB0 S p j) hUm' hU2 (hHm i) (hHm k) hLIi.2 hLIk.2 hEU hEU2 hEU2'
    hLWi.1 hLWk.1 hLWi.2 hLWk.2 (norm_nonneg _) (norm_nonneg _) ?_ ?_ hx0 hlam.1 hlam.2
    (sq_nonneg _) ha0 hb0).trans ?_
  · -- nonnegativity of the integrand
    filter_upwards [hLIi.1, hLIk.1] with y hy1 hy2
    refine mul_nonneg (sq_nonneg _) (Real.log_nonneg ?_)
    have h1 : 0 ≤ (∑ l, ‖(S - 1) i l + closeU (closeB0 S p j) (closePhase β y) *
          closeC S p j i l‖ ^ 2 * phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖) /
        ∑ l, ‖(S - 1) i l + closeU (closeB0 S p j) (closePhase β y) * closeC S p j i l‖ ^ 2 :=
      div_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (hφ0 l))
        (Finset.sum_nonneg fun l _ => sq_nonneg _)
    have h2 : 0 ≤ ‖(S - 1) i k + closeU (closeB0 S p j) (closePhase β y) * closeC S p j i k‖ ^ 2 /
        (scatAlpha S i * scatAlpha S k *
          ((1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j i).re) *
            (1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j k).re))) := by
      positivity
    have h3 := div_nonneg h2 (by linarith : (0 : ℝ) ≤ 1 + _)
    have h4 := div_nonneg (add_nonneg h1 h3) hϑ.le
    linarith
  · -- the pointwise bound
    filter_upwards [hLIi.1, hLIk.1] with y hy1 hy2
    have h := cle_point hS hsym hp0 hp hσ rfl hz hϑ hC₁ hT hαi hαk (hU2 y) hy1 hy2 (hrowb y)
      (hqv i).1 (hqv k).1
    rw [← hu, ← hq] at h
    rw [← ha, ← hbdef, ← hΨ0, ← hZ2] at h
    have eZ : (starRingEnd ℂ ((S - 1) i k) *
        (closeU (closeB0 S p j) (closePhase β y) * closeC S p j i k)).re =
        (closeU (closeB0 S p j) (closePhase β y) * Z1).re := by
      rw [hZ1]; ring_nf
    have eG : scatW S i k * (1 / (ϑ + u + q / (1 + q))) *
        (2 / scatAlpha S i * (closeU (closeB0 S p j) (closePhase β y) * Z2).re) =
        scatW S i k * G * (2 * (closeU (closeB0 S p j) (closePhase β y) * Z2).re) := by
      rw [hG]; ring
    refine h.trans (le_of_eq ?_)
    rw [eZ, eG]
    ring
  · -- the bookkeeping
    have hbook := cle_book (x := scatW S i k) (a := a) (b := b) (c2 := ‖closeC S p j i k‖ ^ 2)
      (L := clipLplus S ϑ i j k) (K := C₁ + 4) (ϖ := ϖ)
      (Au := rowA S ‖siteVec N i - siteVec N k‖ i j / u)
      hx0 hϖpos.le (sq_nonneg _) hC₂ hC₁ hvi2 hvk2 ha2 hb2 hAu
      (div_nonneg hWij (mul_nonneg hαi0 hαj.le)) (div_nonneg (cle_W_le S k j).1
        (mul_nonneg hαk0 hαj.le)) hL0 hL hℓ rfl (norm_nonneg μ) hrb
    have eZ1 : 2 * ϖ * Ψ0 * (μ * Z1).re = 2 * ϖ *
        deriv (fun x => x * clipLam ϑ u (x / (scatAlpha S i * scatAlpha S k))) (scatW S i k) *
          (starRingEnd ℂ ((S - 1) i k) * μ * closeC S p j i k).re := by
      have e1 : (μ * Z1).re = (starRingEnd ℂ ((S - 1) i k) * μ * closeC S p j i k).re := by
        rw [hZ1]; ring_nf
      rw [e1]
      rcases eq_or_lt_of_le hx0 with hx00 | hxpos
      · have hw0 : (S - 1) i k = 0 := by
          have : ‖(S - 1) i k‖ ^ 2 = 0 := hx00.symm
          exact norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 this)
        rw [hw0]; simp
      · rw [cle_deriv_F hϑ hu0 hH0 hxpos]
        rfl
    have eZ2 : scatW S i k * G * (2 * ϖ * (μ * Z2).re) =
        scatW S i k * deriv (fun u' => clipLam ϑ u' q) u *
          (2 * ϖ / scatAlpha S i * (∑ l, starRingEnd ℂ ((S - 1) i l) * μ * closeC S p j i l *
            ((phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖ - u : ℝ) : ℂ)).re) := by
      have e2 : (∑ l, starRingEnd ℂ ((S - 1) i l) * μ * closeC S p j i l *
          ((phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖ - u : ℝ) : ℂ)) =
          μ * Z2 := by
        rw [hZ2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e2, cle_deriv_u hϑ hu0 hq0, hG]
      ring
    linarith

end Anderson2D.Variation
