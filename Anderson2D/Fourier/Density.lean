module

public import Anderson2D.Fourier.Torus
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Density of states of the free symbol

The density `ρ` of `e(p) = 2cos p₁ + 2cos p₂` under the normalized measure on the torus, the
push-forward identity for continuous tests, its logarithmic singularity at `0` with an explicit
remainder, and the logarithmic approximation `A(z)` used in the proof of Lemma 2 [fr:root].
-/

@[expose] public section

open scoped Real
open Filter Topology

noncomputable section

namespace Anderson2D.Fourier

open MeasureTheory Set

/-- The density `ρ` of the symbol under normalized Haar measure:
`2π²ρ(s) = ∫_b^1 g(t) g(b/t) dt/t`, `b = |s|/4`, `g(t) = (1 − t²)^{-1/2}`, for `0 < |s| < 4`. -/
def dos (s : ℝ) : ℝ :=
  if 0 < |s| ∧ |s| < 4 then
    (2 * π ^ 2)⁻¹ * ∫ t in |s| / 4..1,
      (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - (|s| / 4 / t) ^ 2) * t)⁻¹
  else 0

/-- The determinant of `(p, q) ↦ (a p + b q, c p + d q)` is `ad − bc`. -/
private lemma det_prod_fst_snd (a b c d : ℝ) :
    (((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)) :
        ℝ × ℝ →L[ℝ] ℝ × ℝ).det = a * d - b * c := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- The product substitution `(s, t) = (4 cos u cos v, cos u)` on `(0, π/2)²`:
`∫_0^4 ρ h = (2/π²) ∫∫_{(0,π/2)²} h(4 cos u cos v)` for continuous `h`. -/
private lemma integral_dos_mul (h : ℝ → ℂ) (hh : Continuous h) :
    IntervalIntegrable (fun s => (dos s : ℂ) * h s) volume 0 4 ∧
    ∫ s in (0 : ℝ)..4, (dos s : ℂ) * h s = (2 / (π : ℂ) ^ 2) *
      ∫ u in (0 : ℝ)..π / 2, ∫ v in (0 : ℝ)..π / 2, h (4 * Real.cos u * Real.cos v) := by
  set S : Set (ℝ × ℝ) := Ioo 0 (π / 2) ×ˢ Ioo 0 (π / 2) with hSdef
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  set Φ : ℝ × ℝ → ℝ × ℝ := fun x => (4 * Real.cos x.1 * Real.cos x.2, Real.cos x.1) with hΦ
  set Φ' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun x =>
    (((-4 * Real.sin x.1 * Real.cos x.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-4 * Real.cos x.1 * Real.sin x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-Real.sin x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) with hΦ'
  have hderiv : ∀ x ∈ S, HasFDerivWithinAt Φ (Φ' x) S x := by
    intro x _
    apply HasFDerivAt.hasFDerivWithinAt
    have hc1 : HasFDerivAt (fun x : ℝ × ℝ => Real.cos x.1)
        ((-Real.sin x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
      (Real.hasDerivAt_cos x.1).comp_hasFDerivAt x (hasFDerivAt_fst)
    have hc2 : HasFDerivAt (fun x : ℝ × ℝ => Real.cos x.2)
        ((-Real.sin x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
      (Real.hasDerivAt_cos x.2).comp_hasFDerivAt x (hasFDerivAt_snd)
    have h1 := ((hc1.const_mul 4).mul hc2).prodMk hc1
    refine h1.congr_fderiv ?_
    ext <;> simp [hΦ']
    ring
  have hinj : InjOn Φ S := by
    rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨hu₂, hv₂⟩ h
    simp only [hΦ, Prod.mk.injEq] at h
    simp only [mem_Ioo] at hu₁ hv₁ hu₂ hv₂
    have hpi := Real.pi_pos
    have hu : u₁ = u₂ := Real.injOn_cos ⟨hu₁.1.le, by linarith [hu₁.2]⟩
      ⟨hu₂.1.le, by linarith [hu₂.2]⟩ h.2
    subst hu
    have hc : 0 < Real.cos u₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu₁.1], hu₁.2⟩
    have hv : Real.cos v₁ = Real.cos v₂ := by
      have := h.1
      field_simp at this
      exact this
    have := Real.injOn_cos ⟨hv₁.1.le, by linarith [hv₁.2]⟩ ⟨hv₂.1.le, by linarith [hv₂.2]⟩ hv
    rw [this]
  set D : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 < 4 * z.2 ∧ z.2 < 1} with hDdef
  have hD : MeasurableSet D :=
    ((isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst
      (continuous_const.mul continuous_snd)).inter (isOpen_lt continuous_snd
        continuous_const))).measurableSet
  have himage : Φ '' S = D := by
    have hpi := Real.pi_pos
    ext ⟨s, t⟩
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, h⟩
      simp only [hΦ, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [mem_Ioo] at hu hv
      have hcu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith, hu.2⟩
      have hcv : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith, hv.2⟩
      have hcu1 : Real.cos u < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hu.1
      have hcv1 : Real.cos v < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hv.1
      refine ⟨by positivity, ?_, hcu1⟩
      nlinarith
    · rintro ⟨hs, hst, ht⟩
      have ht0 : 0 < t := by linarith
      have hq0 : 0 < s / (4 * t) := by positivity
      have hq1 : s / (4 * t) < 1 := by rw [div_lt_one (by positivity)]; exact hst
      refine ⟨(Real.arccos t, Real.arccos (s / (4 * t))), ⟨?_, ?_⟩, ?_⟩
      · exact ⟨Real.arccos_pos.2 ht, Real.arccos_lt_pi_div_two.2 ht0⟩
      · exact ⟨Real.arccos_pos.2 hq1, Real.arccos_lt_pi_div_two.2 hq0⟩
      · simp only [hΦ, Prod.mk.injEq]
        rw [Real.cos_arccos (by linarith) ht.le, Real.cos_arccos (by linarith) hq1.le]
        refine ⟨?_, rfl⟩
        field_simp
  set k : ℝ × ℝ → ℝ := fun z =>
    (Real.sqrt (1 - z.2 ^ 2) * Real.sqrt (1 - (|z.1| / 4 / z.2) ^ 2) * z.2)⁻¹ with hk
  set G : ℝ × ℝ → ℂ := fun z => (k z : ℂ) * h z.1 with hG
  have hreal : ∀ x ∈ S, |(Φ' x).det| * k (Φ x) = 4 := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    simp only [mem_Ioo] at hu hv
    have hpi := Real.pi_pos
    have hcu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith, hu.2⟩
    have hcv : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith, hv.2⟩
    have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith)
    have hsv : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv.1 (by linarith)
    simp only [hΦ', det_prod_fst_snd, hk, hΦ]
    rw [abs_of_pos (by positivity : 0 < 4 * Real.cos u * Real.cos v),
      show 4 * Real.cos u * Real.cos v / 4 / Real.cos u = Real.cos v by field_simp,
      ← Real.sin_sq, ← Real.sin_sq, Real.sqrt_sq hsu.le, Real.sqrt_sq hsv.le]
    rw [abs_of_neg (by nlinarith [mul_pos (mul_pos hsu hcu) hsv])]
    field_simp
    ring
  have hpt : ∀ x ∈ S, |(Φ' x).det| • G (Φ x) = 4 * h (4 * Real.cos x.1 * Real.cos x.2) := by
    intro x hx
    rw [Complex.real_smul]
    simp only [hG]
    rw [← mul_assoc, ← Complex.ofReal_mul, hreal x hx]
    simp [hΦ]
  have hcontS : Continuous (fun x : ℝ × ℝ => (4 : ℂ) * h (4 * Real.cos x.1 * Real.cos x.2)) := by
    fun_prop
  have hintS : IntegrableOn (fun x : ℝ × ℝ => (4 : ℂ) * h (4 * Real.cos x.1 * Real.cos x.2)) S :=
    (hcontS.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := (0 : ℝ)) (b := π / 2)).prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hGint : IntegrableOn G D := by
    rw [← himage, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hderiv hinj]
    exact hintS.congr_fun (fun x hx => (hpt x hx).symm) hS
  have hcov : ∫ z in D, G z = ∫ x in S, (4 : ℂ) * h (4 * Real.cos x.1 * Real.cos x.2) := by
    rw [← himage, integral_image_eq_integral_abs_det_fderiv_smul volume hS hderiv hinj]
    exact setIntegral_congr_fun hS hpt
  set F : ℝ → ℂ := fun s => (2 * (π : ℂ) ^ 2) * ((dos s : ℂ) * h s) with hF
  have hinner : ∀ s : ℝ, ∫ t, D.indicator G (s, t) = (Ioo 0 4).indicator F s := by
    intro s
    by_cases hs : s ∈ Ioo (0 : ℝ) 4
    · rw [indicator_of_mem hs]
      obtain ⟨hs0, hs4⟩ := hs
      have hfun : (fun t => D.indicator G (s, t)) =
          (Ioo (s / 4) 1).indicator (fun t => G (s, t)) := by
        funext t
        have hmem : (s, t) ∈ D ↔ t ∈ Ioo (s / 4) 1 := by
          simp only [hDdef, mem_ofPred_eq, mem_Ioo]
          constructor
          · rintro ⟨-, h1, h2⟩
            exact ⟨by linarith, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨hs0, by linarith, h2⟩
        by_cases ht : t ∈ Ioo (s / 4) 1
        · rw [indicator_of_mem ht, indicator_of_mem (hmem.2 ht)]
        · rw [indicator_of_notMem ht, indicator_of_notMem (fun h' => ht (hmem.1 h'))]
      rw [hfun, integral_indicator measurableSet_Ioo]
      simp only [hG, hk, hF]
      rw [integral_mul_const, integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith), dos,
        ite_eq_left_of_eq_true _ _ (eq_true ⟨abs_pos.2 hs0.ne', by rw [abs_of_pos hs0]; exact hs4⟩),
        abs_of_pos hs0]
      push_cast
      field_simp
    · rw [indicator_of_notMem hs]
      have hfun : (fun t => D.indicator G (s, t)) = fun _ => 0 := by
        funext t
        apply indicator_of_notMem
        rintro ⟨h0, h1, h2⟩
        exact hs ⟨h0, by linarith⟩
      rw [hfun, integral_zero]
  have hInd : Integrable (D.indicator G) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hD).2 hGint
  have hFint : IntegrableOn F (Ioo 0 4) := by
    have := hInd.integral_prod_left
    simp only [hinner] at this
    exact (integrable_indicator_iff measurableSet_Ioo).1 this
  have hFeq : ∫ s in (0 : ℝ)..4, F s = ∫ x in S, (4 : ℂ) * h (4 * Real.cos x.1 * Real.cos x.2) := by
    rw [← hcov, ← integral_indicator hD, Measure.volume_eq_prod, integral_prod _ hInd]
    simp only [hinner]
    rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo]
  have hSeq : ∫ x in S, (4 : ℂ) * h (4 * Real.cos x.1 * Real.cos x.2) = 4 *
      ∫ u in (0 : ℝ)..π / 2, ∫ v in (0 : ℝ)..π / 2, h (4 * Real.cos u * Real.cos v) := by
    have hpi := Real.pi_pos
    rw [integral_const_mul, Measure.volume_eq_prod, setIntegral_prod]
    · simp only [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ π / 2),
        integral_Ioc_eq_integral_Ioo]
    · rw [← Measure.volume_eq_prod]
      exact IntegrableOn.congr_fun (Integrable.const_mul hintS (1 / 4 : ℂ))
        (fun x _ => by ring) hS
  have hpi2 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    refine IntegrableOn.congr_fun (Integrable.const_mul hFint ((2 * (π : ℂ) ^ 2)⁻¹))
      (fun s _ => ?_) measurableSet_Ioo
    simp only [hF]
    field_simp
  · have : ∫ s in (0 : ℝ)..4, (dos s : ℂ) * h s = (2 * (π : ℂ) ^ 2)⁻¹ * ∫ s in (0 : ℝ)..4, F s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hF]
      field_simp
    rw [this, hFeq, hSeq]
    field_simp
    ring

/-- The cover `(u, v) ↦ (u + v, u − v)` of the torus preserves the integral of a continuous
doubly periodic function. -/
private lemma integral_haar_cover (F : ℝ × ℝ → ℂ) (hF : Continuous F)
    (h1 : ∀ a b : ℝ, F (a + 2 * π, b) = F (a, b)) (h2 : ∀ a b : ℝ, F (a, b + 2 * π) = F (a, b)) :
    ∫ u in (0 : ℝ)..2 * π, ∫ v in (0 : ℝ)..2 * π, F (u + v, u - v) =
      ∫ a in (0 : ℝ)..2 * π, ∫ b in (0 : ℝ)..2 * π, F (a, b) := by
  have hstep1 : ∀ u : ℝ, ∫ v in (0 : ℝ)..2 * π, F (u + v, u - v) =
      ∫ w in (0 : ℝ)..2 * π, F (w, 2 * u - w) := by
    intro u
    have hper : Function.Periodic (fun w => F (w, 2 * u - w)) (2 * π) := by
      intro w
      simp only
      rw [show 2 * u - (w + 2 * π) = 2 * u - w - 2 * π by ring, h1,
        ← h2 w (2 * u - w - 2 * π), sub_add_cancel]
    have h := intervalIntegral.integral_comp_add_left (fun w => F (w, 2 * u - w)) u
      (a := 0) (b := 2 * π)
    calc ∫ v in (0 : ℝ)..2 * π, F (u + v, u - v)
        = ∫ v in (0 : ℝ)..2 * π, F (u + v, 2 * u - (u + v)) :=
          intervalIntegral.integral_congr fun v _ => by
            congr 2
            ring
      _ = ∫ w in u + 0..u + 2 * π, F (w, 2 * u - w) := h
      _ = ∫ w in (0 : ℝ)..0 + 2 * π, F (w, 2 * u - w) := by
          rw [add_zero]
          exact hper.intervalIntegral_add_eq u 0
      _ = _ := by rw [zero_add]
  have hstep3 : ∀ w : ℝ, ∫ u in (0 : ℝ)..2 * π, F (w, 2 * u - w) =
      ∫ b in (0 : ℝ)..2 * π, F (w, b) := by
    intro w
    have hper : Function.Periodic (fun b => F (w, b)) (2 * π) := fun b => h2 w b
    have hint : ∀ a c : ℝ, IntervalIntegrable (fun b => F (w, b)) volume a c := fun a c =>
      (hF.comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable a c
    rw [intervalIntegral.integral_comp_mul_sub (fun b => F (w, b)) two_ne_zero w,
      show 2 * (2 * π) - w = (-w + 2 * π) + 2 * π by ring, show (2 : ℝ) * 0 - w = -w by ring,
      ← intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      hper.intervalIntegral_add_eq (-w) 0, hper.intervalIntegral_add_eq (-w + 2 * π) 0, zero_add,
      Complex.real_smul]
    push_cast
    ring
  rw [intervalIntegral.integral_congr (fun u _ => hstep1 u), intervalIntegral_intervalIntegral_swap]
  · exact intervalIntegral.integral_congr (fun w _ => hstep3 w)
  · have hc : Continuous (Function.uncurry fun u w : ℝ => F (w, 2 * u - w)) := by
      apply hF.comp
      fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- `∫_0^π ψ(cos u) du = ∫_0^{π/2} ψ(cos u) du + ∫_0^{π/2} ψ(−cos u) du`. -/
private lemma integral_cos_half (ψ : ℝ → ℂ) (hψ : Continuous ψ) :
    ∫ u in (0 : ℝ)..π, ψ (Real.cos u) =
      (∫ u in (0 : ℝ)..π / 2, ψ (Real.cos u)) + ∫ u in (0 : ℝ)..π / 2, ψ (-Real.cos u) := by
  have hc : ∀ a b : ℝ, IntervalIntegrable (fun u => ψ (Real.cos u)) volume a b :=
    fun a b => (hψ.comp Real.continuous_cos).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 (π / 2)) (hc (π / 2) π)]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left (fun u => ψ (Real.cos u)) π
    (a := 0) (b := π / 2)
  simp only [Real.cos_pi_sub] at h
  rw [h]
  congr 1 <;> ring

/-- `∫_0^{2π} φ(cos u) du = 2 ∫_0^{π/2} (φ(cos u) + φ(−cos u)) du`. -/
private lemma integral_cos_full (φ : ℝ → ℂ) (hφ : Continuous φ) :
    ∫ u in (0 : ℝ)..2 * π, φ (Real.cos u) =
      2 * ∫ u in (0 : ℝ)..π / 2, (φ (Real.cos u) + φ (-Real.cos u)) := by
  have hc : ∀ a b : ℝ, IntervalIntegrable (fun u => φ (Real.cos u)) volume a b :=
    fun a b => (hφ.comp Real.continuous_cos).intervalIntegrable a b
  have hc' : ∀ a b : ℝ, IntervalIntegrable (fun u => φ (-Real.cos u)) volume a b :=
    fun a b => (hφ.comp (Real.continuous_cos.neg)).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 π) (hc π (2 * π))]
  have h2 : ∫ u in π..2 * π, φ (Real.cos u) = ∫ u in (0 : ℝ)..π, φ (-Real.cos u) := by
    have h := intervalIntegral.integral_comp_add_right (fun u => φ (Real.cos u)) π
      (a := 0) (b := π)
    simp only [Real.cos_add_pi] at h
    rw [h]
    congr 1 <;> ring
  rw [h2, integral_cos_half φ hφ, integral_cos_half (fun x => φ (-x)) (hφ.comp continuous_neg)]
  simp only [neg_neg]
  rw [intervalIntegral.integral_add (hc _ _) (hc' _ _)]
  ring

/-- Push-forward of the torus average under the symbol: `∫_p g(e(p)) = ∫ g ρ`. -/
theorem torusAvg_comp_symbol (g : ℝ → ℂ) (hg : Continuous g) :
    torusAvg (fun p => g (symbol p)) = ∫ s in (-4 : ℝ)..4, (dos s : ℂ) * g s := by
  set h : ℝ → ℂ := fun x => g x + g (-x) with hhdef
  have hh : Continuous h := hg.add (hg.comp continuous_neg)
  have hheven : ∀ x, h (-x) = h x := fun x => by simp only [hhdef, neg_neg]; ring
  -- torus side
  have hcover := integral_haar_cover (fun p => g (symbol p)) (hg.comp (by unfold symbol; fun_prop))
    (fun a b => by simp only [symbol, Real.cos_add_two_pi])
    (fun a b => by simp only [symbol, Real.cos_add_two_pi])
  have hprod : ∀ u v : ℝ, symbol (u + v, u - v) = 4 * Real.cos u * Real.cos v := by
    intro u v
    simp only [symbol, Real.cos_add, Real.cos_sub]
    ring
  simp only [hprod] at hcover
  have hinner : ∀ u : ℝ, ∫ v in (0 : ℝ)..2 * π, g (4 * Real.cos u * Real.cos v) =
      2 * ∫ v in (0 : ℝ)..π / 2, h (4 * Real.cos u * Real.cos v) := by
    intro u
    have := integral_cos_full (fun c => g (4 * Real.cos u * c)) (by fun_prop)
    simp only [mul_neg] at this
    exact this
  set Ψ : ℝ → ℂ := fun c => 2 * ∫ v in (0 : ℝ)..π / 2, h (4 * c * Real.cos v) with hΨ
  have hΨc : Continuous Ψ := by
    apply continuous_const.mul
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hh.comp (by fun_prop)
  have hΨeven : ∀ c, Ψ (-c) = Ψ c := by
    intro c
    simp only [hΨ]
    congr 2
    funext v
    rw [show 4 * -c * Real.cos v = -(4 * c * Real.cos v) by ring, hheven]
  have houter : ∫ u in (0 : ℝ)..2 * π, ∫ v in (0 : ℝ)..2 * π, g (4 * Real.cos u * Real.cos v) =
      8 * ∫ u in (0 : ℝ)..π / 2, ∫ v in (0 : ℝ)..π / 2, h (4 * Real.cos u * Real.cos v) := by
    rw [intervalIntegral.integral_congr (fun u _ => hinner u)]
    have := integral_cos_full Ψ hΨc
    simp only [hΨeven] at this
    simp only [hΨ] at this
    calc _ = 2 * ∫ u in (0 : ℝ)..π / 2,
          (4 : ℂ) * ∫ v in (0 : ℝ)..π / 2, h (4 * Real.cos u * Real.cos v) := by
          rw [this]
          congr 1
          exact intervalIntegral.integral_congr fun u _ => by ring
      _ = _ := by
          rw [intervalIntegral.integral_const_mul]
          ring
  -- density side
  obtain ⟨hi1, he1⟩ := integral_dos_mul g hg
  obtain ⟨hi2, -⟩ := integral_dos_mul (fun s => g (-s)) (hg.comp continuous_neg)
  obtain ⟨-, he3⟩ := integral_dos_mul h hh
  have hdos_neg : ∀ s, dos (-s) = dos s := fun s => by simp only [dos, abs_neg]
  have hi2' : IntervalIntegrable (fun s => (dos s : ℂ) * g s) volume (-4) 0 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simp only [neg_neg, neg_zero, hdos_neg]
    exact hi2.symm
  have hneg : ∫ s in (-4 : ℝ)..0, (dos s : ℂ) * g s = ∫ s in (0 : ℝ)..4, (dos s : ℂ) * g (-s) := by
    have := intervalIntegral.integral_comp_neg (fun s => (dos s : ℂ) * g s) (a := 0) (b := 4)
    simp only [hdos_neg, neg_zero] at this
    exact this.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hi2' hi1, hneg,
    ← intervalIntegral.integral_add hi2 hi1]
  have hsum : ∫ s in (0 : ℝ)..4, ((dos s : ℂ) * g (-s) + (dos s : ℂ) * g s) =
      ∫ s in (0 : ℝ)..4, (dos s : ℂ) * h s :=
    intervalIntegral.integral_congr fun s _ => by simp only [hhdef]; ring
  rw [hsum, he3]
  simp only [torusAvg]
  rw [← hcover, houter]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

/-! ### The logarithmic singularity -/

/-- The substitution `t = √(y² + b²)/√(y² + 1)` maps `(0, ∞)` onto `(b, 1)`. -/
private lemma integral_kernel_eq_Ioi (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) :
    ∫ t in b..1, (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - (b / t) ^ 2) * t)⁻¹ =
      ∫ y in Ioi (0 : ℝ), (Real.sqrt (y ^ 2 + b ^ 2) * Real.sqrt (y ^ 2 + 1))⁻¹ := by
  set τ : ℝ → ℝ := fun y => Real.sqrt (y ^ 2 + b ^ 2) / Real.sqrt (y ^ 2 + 1) with hτ
  set τ' : ℝ → ℝ := fun y =>
    y * (1 - b ^ 2) / (Real.sqrt (y ^ 2 + 1) ^ 3 * Real.sqrt (y ^ 2 + b ^ 2)) with hτ'
  have hS : 0 < 1 - b ^ 2 := by nlinarith
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt τ (τ' y) (Ioi 0) y := by
    intro y _
    apply HasDerivAt.hasDerivWithinAt
    have hA : 0 < y ^ 2 + 1 := by positivity
    have hB : 0 < y ^ 2 + b ^ 2 := by positivity
    have h1 := ((hasDerivAt_pow 2 y).add_const (b ^ 2)).sqrt hB.ne'
    have h2 := ((hasDerivAt_pow 2 y).add_const 1).sqrt hA.ne'
    have hA' : 0 < Real.sqrt (y ^ 2 + 1) := Real.sqrt_pos.2 hA
    have hB' : 0 < Real.sqrt (y ^ 2 + b ^ 2) := Real.sqrt_pos.2 hB
    convert h1.div h2 hA'.ne' using 1
    have hA2 : Real.sqrt (y ^ 2 + 1) ^ 2 = y ^ 2 + 1 := Real.sq_sqrt hA.le
    have hB2 : Real.sqrt (y ^ 2 + b ^ 2) ^ 2 = y ^ 2 + b ^ 2 := Real.sq_sqrt hB.le
    simp only [hτ', Nat.cast_ofNat]
    field_simp
    rw [hA2, hB2]
    norm_num
  have hsq : ∀ y : ℝ, τ y ^ 2 = 1 - (1 - b ^ 2) / (y ^ 2 + 1) := by
    intro y
    have hA : 0 < y ^ 2 + 1 := by positivity
    simp only [hτ, div_pow, Real.sq_sqrt hA.le,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ y ^ 2 + b ^ 2)]
    field_simp
    ring
  have hpos : ∀ y, 0 < τ y := fun y => div_pos (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_pos.2 (by positivity))
  have hinj : InjOn τ (Ioi 0) := by
    intro y₁ hy₁ y₂ hy₂ h
    have h2 := hsq y₁
    rw [h, hsq y₂] at h2
    have hy₁' : (0:ℝ) < y₁ := hy₁
    have hy₂' : (0:ℝ) < y₂ := hy₂
    have : y₁ ^ 2 + 1 = y₂ ^ 2 + 1 := by
      have h3 : (1 - b ^ 2) / (y₂ ^ 2 + 1) = (1 - b ^ 2) / (y₁ ^ 2 + 1) := by linarith
      rw [div_eq_div_iff (by positivity) (by positivity)] at h3
      nlinarith
    nlinarith
  have himage : τ '' Ioi 0 = Ioo b 1 := by
    ext t
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : (0:ℝ) < y := hy
      have h2 := hsq y
      have hb2 : b ^ 2 < τ y ^ 2 := by
        rw [h2]
        have : (1 - b ^ 2) / (y ^ 2 + 1) < 1 - b ^ 2 := by
          rw [div_lt_iff₀ (by positivity)]
          have : 0 < (1 - b ^ 2) * y ^ 2 := by positivity
          nlinarith
        linarith
      have h12 : τ y ^ 2 < 1 := by
        rw [h2]
        have : 0 < (1 - b ^ 2) / (y ^ 2 + 1) := by positivity
        linarith
      exact ⟨by nlinarith [hpos y], by nlinarith [hpos y]⟩
    · rintro ⟨ht1, ht2⟩
      have ht0 : 0 < t := hb0.trans ht1
      have hd : 0 < 1 - t ^ 2 := by nlinarith
      have hn : 0 < t ^ 2 - b ^ 2 := by nlinarith
      refine ⟨Real.sqrt ((t ^ 2 - b ^ 2) / (1 - t ^ 2)), Real.sqrt_pos.2 (by positivity), ?_⟩
      have hy2 : Real.sqrt ((t ^ 2 - b ^ 2) / (1 - t ^ 2)) ^ 2 = (t ^ 2 - b ^ 2) / (1 - t ^ 2) :=
        Real.sq_sqrt (by positivity)
      have h2 := hsq (Real.sqrt ((t ^ 2 - b ^ 2) / (1 - t ^ 2)))
      rw [hy2] at h2
      have h3 : τ (Real.sqrt ((t ^ 2 - b ^ 2) / (1 - t ^ 2))) ^ 2 = t ^ 2 := by
        rw [h2]
        field_simp
        ring
      have := hpos (Real.sqrt ((t ^ 2 - b ^ 2) / (1 - t ^ 2)))
      nlinarith
  have hpt : ∀ y ∈ Ioi (0:ℝ), |τ' y| • (Real.sqrt (1 - τ y ^ 2) * Real.sqrt (1 - (b / τ y) ^ 2) *
      τ y)⁻¹ = (Real.sqrt (y ^ 2 + b ^ 2) * Real.sqrt (y ^ 2 + 1))⁻¹ := by
    intro y hy
    have hy' : (0:ℝ) < y := hy
    have hA : 0 < y ^ 2 + 1 := by positivity
    have hB : 0 < y ^ 2 + b ^ 2 := by positivity
    have hA' : 0 < Real.sqrt (y ^ 2 + 1) := Real.sqrt_pos.2 hA
    have hB' : 0 < Real.sqrt (y ^ 2 + b ^ 2) := Real.sqrt_pos.2 hB
    have hS' : 0 < Real.sqrt (1 - b ^ 2) := Real.sqrt_pos.2 hS
    have hA2 : Real.sqrt (y ^ 2 + 1) ^ 2 = y ^ 2 + 1 := Real.sq_sqrt hA.le
    have hB2 : Real.sqrt (y ^ 2 + b ^ 2) ^ 2 = y ^ 2 + b ^ 2 := Real.sq_sqrt hB.le
    have hS2 : Real.sqrt (1 - b ^ 2) ^ 2 = 1 - b ^ 2 := Real.sq_sqrt hS.le
    have e1 : 1 - τ y ^ 2 = (Real.sqrt (1 - b ^ 2) / Real.sqrt (y ^ 2 + 1)) ^ 2 := by
      rw [hsq, div_pow, hS2, hA2]
      ring
    have e2 : 1 - (b / τ y) ^ 2 =
        (y * Real.sqrt (1 - b ^ 2) / Real.sqrt (y ^ 2 + b ^ 2)) ^ 2 := by
      simp only [hτ]
      rw [div_div_eq_mul_div, div_pow, div_pow, mul_pow, mul_pow, hS2, hA2, hB2]
      field_simp
      ring
    rw [e1, e2, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity),
      abs_of_nonneg (by simp only [hτ']; positivity), smul_eq_mul]
    simp only [hτ', hτ]
    field_simp
    exact hS2.symm
  rw [intervalIntegral.integral_of_le hb1.le, integral_Ioc_eq_integral_Ioo, ← himage,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  exact setIntegral_congr_fun measurableSet_Ioi hpt

/-- `∫_0^∞ (1/√(y² + b²) − (1 − 1/√(y² + 1))/y) dy = log(4/b)` for `0 < b < 1`. -/
private lemma integral_main_term (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) :
    IntegrableOn (fun y : ℝ => (Real.sqrt (y ^ 2 + b ^ 2))⁻¹ -
      (1 - (Real.sqrt (y ^ 2 + 1))⁻¹) * y⁻¹) (Ioi 0) ∧
    ∫ y in Ioi (0 : ℝ), ((Real.sqrt (y ^ 2 + b ^ 2))⁻¹ -
      (1 - (Real.sqrt (y ^ 2 + 1))⁻¹) * y⁻¹) = Real.log (4 / b) := by
  set G : ℝ → ℝ := fun y => Real.log (y + Real.sqrt (y ^ 2 + b ^ 2)) -
    Real.log (1 + Real.sqrt (y ^ 2 + 1)) - Real.log b with hG
  have hraw : ∀ y : ℝ, 0 ≤ y → HasDerivAt G
      ((1 + 2 * y / (2 * Real.sqrt (y ^ 2 + b ^ 2))) / (y + Real.sqrt (y ^ 2 + b ^ 2)) -
        (2 * y / (2 * Real.sqrt (y ^ 2 + 1))) / (1 + Real.sqrt (y ^ 2 + 1))) y := by
    intro y hy
    have hA : 0 < y ^ 2 + 1 := by positivity
    have hB : 0 < y ^ 2 + b ^ 2 := by positivity
    have h1 := ((hasDerivAt_pow 2 y).add_const (b ^ 2)).sqrt hB.ne'
    have h2 := ((hasDerivAt_pow 2 y).add_const 1).sqrt hA.ne'
    have hB' : 0 < y + Real.sqrt (y ^ 2 + b ^ 2) := by positivity
    have hA' : 0 < 1 + Real.sqrt (y ^ 2 + 1) := by positivity
    have := ((((hasDerivAt_id y).add h1).log hB'.ne').sub
      (((hasDerivAt_const y (1 : ℝ)).add h2).log hA'.ne')).sub_const (Real.log b)
    convert this using 1
    all_goals first | rfl | (simp only [Pi.add_apply, id]; norm_num)
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt G ((Real.sqrt (y ^ 2 + b ^ 2))⁻¹ -
      (1 - (Real.sqrt (y ^ 2 + 1))⁻¹) * y⁻¹) y := by
    intro y hy
    have hy' : (0 : ℝ) < y := hy
    convert hraw y hy'.le using 1
    have hA : 0 < y ^ 2 + 1 := by positivity
    have hB : 0 < y ^ 2 + b ^ 2 := by positivity
    have hA' : 0 < Real.sqrt (y ^ 2 + 1) := Real.sqrt_pos.2 hA
    have hB' : 0 < Real.sqrt (y ^ 2 + b ^ 2) := Real.sqrt_pos.2 hB
    have hA2 : Real.sqrt (y ^ 2 + 1) ^ 2 = y ^ 2 + 1 := Real.sq_sqrt hA.le
    have hB2 : Real.sqrt (y ^ 2 + b ^ 2) ^ 2 = y ^ 2 + b ^ 2 := Real.sq_sqrt hB.le
    field_simp
    linear_combination (-(y + Real.sqrt (y ^ 2 + b ^ 2)) * Real.sqrt (y ^ 2 + b ^ 2)) * hA2
  have hcont : ContinuousWithinAt G (Ici 0) 0 :=
    (hraw 0 le_rfl).continuousAt.continuousWithinAt
  have hnonneg : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ (Real.sqrt (y ^ 2 + b ^ 2))⁻¹ -
      (1 - (Real.sqrt (y ^ 2 + 1))⁻¹) * y⁻¹ := by
    intro y hy
    have hy' : (0 : ℝ) < y := hy
    have hA : 0 < y ^ 2 + 1 := by positivity
    have hB : 0 < y ^ 2 + b ^ 2 := by positivity
    have hA' : 0 < Real.sqrt (y ^ 2 + 1) := Real.sqrt_pos.2 hA
    have hB' : 0 < Real.sqrt (y ^ 2 + b ^ 2) := Real.sqrt_pos.2 hB
    have hBA : Real.sqrt (y ^ 2 + b ^ 2) ≤ Real.sqrt (y ^ 2 + 1) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hA1 : Real.sqrt (y ^ 2 + 1) ≤ 1 + y := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have e1 : (Real.sqrt (y ^ 2 + 1))⁻¹ ≤ (Real.sqrt (y ^ 2 + b ^ 2))⁻¹ :=
      inv_anti₀ hB' hBA
    have e2 : (1 - (Real.sqrt (y ^ 2 + 1))⁻¹) * y⁻¹ ≤ (Real.sqrt (y ^ 2 + 1))⁻¹ := by
      rw [show (1 - (Real.sqrt (y ^ 2 + 1))⁻¹) * y⁻¹ =
        (Real.sqrt (y ^ 2 + 1) - 1) / (Real.sqrt (y ^ 2 + 1) * y) by field_simp,
        div_le_iff₀ (by positivity)]
      field_simp
      linarith
    linarith
  have hlim : Tendsto G atTop (𝓝 (Real.log 2 - Real.log b)) := by
    set F : ℝ → ℝ := fun w => (1 + Real.sqrt (1 + (b * w) ^ 2)) / (w + Real.sqrt (1 + w ^ 2))
      with hF
    have hFc : ContinuousAt F 0 := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      simp
    have hF0 : F 0 = 2 := by norm_num [hF]
    have h1 : Tendsto (fun y : ℝ => F y⁻¹) atTop (𝓝 2) := by
      rw [← hF0]
      exact hFc.tendsto.comp tendsto_inv_atTop_zero
    have h2 : Tendsto (fun y : ℝ => Real.log (F y⁻¹) - Real.log b) atTop
        (𝓝 (Real.log 2 - Real.log b)) :=
      ((Real.continuousAt_log two_ne_zero).tendsto.comp h1).sub_const _
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hA : 0 < y ^ 2 + 1 := by positivity
    have hB : 0 < y ^ 2 + b ^ 2 := by positivity
    have eB : Real.sqrt (y ^ 2 + b ^ 2) = y * Real.sqrt (1 + (b * y⁻¹) ^ 2) := by
      have : y ^ 2 + b ^ 2 = y ^ 2 * (1 + (b * y⁻¹) ^ 2) := by field_simp
      rw [this, Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.le]
    have eA : Real.sqrt (y ^ 2 + 1) = y * Real.sqrt (1 + y⁻¹ ^ 2) := by
      have : y ^ 2 + 1 = y ^ 2 * (1 + y⁻¹ ^ 2) := by field_simp
      rw [this, Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.le]
    have hpos1 : 0 < y + Real.sqrt (y ^ 2 + b ^ 2) := by positivity
    have hpos2 : 0 < 1 + Real.sqrt (y ^ 2 + 1) := by positivity
    simp only [hG, hF]
    rw [← Real.log_div hpos1.ne' hpos2.ne', eB, eA]
    congr 2
    field_simp
  have hG0 : G 0 = -Real.log 2 := by
    simp only [hG]
    norm_num [Real.sqrt_sq hb0.le]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim, hG0,
    Real.log_div (by norm_num) hb0.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

/-- `∫_0^∞ y/((y² + b²)(y² + 1)) dy = log(1/b)/(1 − b²)` for `0 < b < 1`. -/
private lemma integral_majorant (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) :
    IntegrableOn (fun y : ℝ => y / ((y ^ 2 + b ^ 2) * (y ^ 2 + 1))) (Ioi 0) ∧
    ∫ y in Ioi (0 : ℝ), y / ((y ^ 2 + b ^ 2) * (y ^ 2 + 1)) = -Real.log b / (1 - b ^ 2) := by
  set H : ℝ → ℝ := fun y =>
    (Real.log (y ^ 2 + b ^ 2) - Real.log (y ^ 2 + 1)) / (2 * (1 - b ^ 2)) with hH
  have hS : 0 < 1 - b ^ 2 := by nlinarith
  have hderiv : ∀ y ∈ Ici (0 : ℝ), HasDerivAt H (y / ((y ^ 2 + b ^ 2) * (y ^ 2 + 1))) y := by
    intro y _
    have hA : 0 < y ^ 2 + 1 := by positivity
    have hB : 0 < y ^ 2 + b ^ 2 := by positivity
    have := ((((hasDerivAt_pow 2 y).add_const (b ^ 2)).log hB.ne').sub
      (((hasDerivAt_pow 2 y).add_const 1).log hA.ne')).div_const (2 * (1 - b ^ 2))
    convert this using 1
    field_simp
    ring
  have hnonneg : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ y / ((y ^ 2 + b ^ 2) * (y ^ 2 + 1)) := by
    intro y hy
    have : (0 : ℝ) < y := hy
    positivity
  have hlim : Tendsto H atTop (𝓝 0) := by
    set F : ℝ → ℝ := fun w => (1 + (b * w) ^ 2) / (1 + w ^ 2) with hF
    have hFc : ContinuousAt F 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
    have h1 : Tendsto (fun y : ℝ => F y⁻¹) atTop (𝓝 1) := by
      have h0 : F 0 = 1 := by norm_num [hF]
      rw [← h0]
      exact hFc.tendsto.comp tendsto_inv_atTop_zero
    have h2 : Tendsto (fun y => Real.log (F y⁻¹) / (2 * (1 - b ^ 2))) atTop (𝓝 0) := by
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).div_const
        (2 * (1 - b ^ 2))
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [hH, hF]
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 2
    field_simp
  have hH0 : H 0 = Real.log b / (1 - b ^ 2) := by
    simp only [hH]
    norm_num
    field_simp
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim, hH0]
  ring

/-- Pointwise bounds on the integrand of the remainder and of its `b`-derivative; the inverted
quantities `y`, `√(y² + b²)`, `√(y² + 1)` are nonzero. -/
private lemma tail_integrand_bounds (b y : ℝ) (hb : 0 < b) (hy : 0 < y) :
    0 ≤ (y⁻¹ - (Real.sqrt (y ^ 2 + b ^ 2))⁻¹) * (1 - (Real.sqrt (y ^ 2 + 1))⁻¹) ∧
    (y⁻¹ - (Real.sqrt (y ^ 2 + b ^ 2))⁻¹) * (1 - (Real.sqrt (y ^ 2 + 1))⁻¹) ≤
      b ^ 2 * (y / ((y ^ 2 + b ^ 2) * (y ^ 2 + 1))) ∧
    0 ≤ b / (Real.sqrt (y ^ 2 + b ^ 2) * (y ^ 2 + b ^ 2)) * (1 - (Real.sqrt (y ^ 2 + 1))⁻¹) ∧
    b / (Real.sqrt (y ^ 2 + b ^ 2) * (y ^ 2 + b ^ 2)) * (1 - (Real.sqrt (y ^ 2 + 1))⁻¹) ≤
      b * (y / ((y ^ 2 + b ^ 2) * (y ^ 2 + 1))) ∧
    y ≠ 0 ∧ Real.sqrt (y ^ 2 + b ^ 2) ≠ 0 ∧ Real.sqrt (y ^ 2 + 1) ≠ 0 := by
  have hA : 0 < y ^ 2 + 1 := by positivity
  have hB : 0 < y ^ 2 + b ^ 2 := by positivity
  have hA' : 0 < Real.sqrt (y ^ 2 + 1) := Real.sqrt_pos.2 hA
  have hB' : 0 < Real.sqrt (y ^ 2 + b ^ 2) := Real.sqrt_pos.2 hB
  have hA2 : Real.sqrt (y ^ 2 + 1) ^ 2 = y ^ 2 + 1 := Real.sq_sqrt hA.le
  have hB2 : Real.sqrt (y ^ 2 + b ^ 2) ^ 2 = y ^ 2 + b ^ 2 := Real.sq_sqrt hB.le
  have hyB : y ≤ Real.sqrt (y ^ 2 + b ^ 2) := (Real.le_sqrt hy.le hB.le).2 (by nlinarith)
  have hA1 : 1 ≤ Real.sqrt (y ^ 2 + 1) := (Real.le_sqrt zero_le_one hA.le).2 (by nlinarith)
  have e1 : 0 ≤ y⁻¹ - (Real.sqrt (y ^ 2 + b ^ 2))⁻¹ := sub_nonneg.2 (inv_anti₀ hy hyB)
  have e2 : 0 ≤ 1 - (Real.sqrt (y ^ 2 + 1))⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hA1)
  have u1 : y⁻¹ - (Real.sqrt (y ^ 2 + b ^ 2))⁻¹ ≤ b ^ 2 / (y * (y ^ 2 + b ^ 2)) := by
    rw [show y⁻¹ - (Real.sqrt (y ^ 2 + b ^ 2))⁻¹ =
      (Real.sqrt (y ^ 2 + b ^ 2) - y) / (y * Real.sqrt (y ^ 2 + b ^ 2)) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 ≤ (Real.sqrt (y ^ 2 + b ^ 2) - y) * y ^ 2 * Real.sqrt (y ^ 2 + b ^ 2) := by
      have := sub_nonneg.2 hyB
      positivity
    nlinarith [hB2]
  have u2 : 1 - (Real.sqrt (y ^ 2 + 1))⁻¹ ≤ y ^ 2 / (y ^ 2 + 1) := by
    rw [show 1 - (Real.sqrt (y ^ 2 + 1))⁻¹ =
      (Real.sqrt (y ^ 2 + 1) - 1) / Real.sqrt (y ^ 2 + 1) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hA2]
  have u3 : b / (Real.sqrt (y ^ 2 + b ^ 2) * (y ^ 2 + b ^ 2)) * y ^ 2 ≤
      b * y / (y ^ 2 + b ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ b * y * (y ^ 2 + b ^ 2) * (Real.sqrt (y ^ 2 + b ^ 2) - y) := by
      have := sub_nonneg.2 hyB
      positivity
    nlinarith
  refine ⟨mul_nonneg e1 e2, ?_, by positivity, ?_, hy.ne', hB'.ne', hA'.ne'⟩
  · calc _ ≤ b ^ 2 / (y * (y ^ 2 + b ^ 2)) * (y ^ 2 / (y ^ 2 + 1)) :=
          mul_le_mul u1 u2 e2 (by positivity)
      _ = _ := by field_simp
  · calc _ ≤ b / (Real.sqrt (y ^ 2 + b ^ 2) * (y ^ 2 + b ^ 2)) * (y ^ 2 / (y ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left u2 (by positivity)
      _ = b / (Real.sqrt (y ^ 2 + b ^ 2) * (y ^ 2 + b ^ 2)) * y ^ 2 / (y ^ 2 + 1) := by ring
      _ ≤ b * y / (y ^ 2 + b ^ 2) / (y ^ 2 + 1) := by gcongr
      _ = _ := by field_simp

/-- The remainder integral `X(b) = ∫_0^∞ (1/y − 1/√(y² + b²))(1 − 1/√(y² + 1)) dy` is
differentiable in `b ∈ (0, 1)`, with the derivative under the integral sign. -/
private lemma hasDerivAt_tail (b₀ : ℝ) (hb₀ : 0 < b₀) (hb₁ : b₀ < 1) :
    HasDerivAt (fun b : ℝ => ∫ y in Ioi (0 : ℝ),
        (y⁻¹ - (Real.sqrt (y ^ 2 + b ^ 2))⁻¹) * (1 - (Real.sqrt (y ^ 2 + 1))⁻¹))
      (∫ y in Ioi (0 : ℝ), b₀ / (Real.sqrt (y ^ 2 + b₀ ^ 2) * (y ^ 2 + b₀ ^ 2)) *
        (1 - (Real.sqrt (y ^ 2 + 1))⁻¹)) b₀ := by
  set β := b₀ / 2 with hβdef
  have hβ : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by linarith
  have hs : Metric.ball b₀ β ∈ 𝓝 b₀ := Metric.ball_mem_nhds b₀ hβ
  have hmeas : ∀ b : ℝ, AEStronglyMeasurable (fun y : ℝ =>
      (y⁻¹ - (Real.sqrt (y ^ 2 + b ^ 2))⁻¹) * (1 - (Real.sqrt (y ^ 2 + 1))⁻¹))
      (volume.restrict (Ioi 0)) := fun b => by
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hmeas' : AEStronglyMeasurable (fun y : ℝ =>
      b₀ / (Real.sqrt (y ^ 2 + b₀ ^ 2) * (y ^ 2 + b₀ ^ 2)) * (1 - (Real.sqrt (y ^ 2 + 1))⁻¹))
      (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hint : Integrable (fun y : ℝ =>
      (y⁻¹ - (Real.sqrt (y ^ 2 + b₀ ^ 2))⁻¹) * (1 - (Real.sqrt (y ^ 2 + 1))⁻¹))
      (volume.restrict (Ioi 0)) := by
    refine Integrable.mono' ((integral_majorant b₀ hb₀ hb₁).1.const_mul (b₀ ^ 2)) (hmeas b₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    obtain ⟨h1, h2, -, -, -⟩ := tail_integrand_bounds b₀ y hb₀ hy
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    exact h2
  have hbound : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), ∀ b ∈ Metric.ball b₀ β,
      ‖b / (Real.sqrt (y ^ 2 + b ^ 2) * (y ^ 2 + b ^ 2)) * (1 - (Real.sqrt (y ^ 2 + 1))⁻¹)‖ ≤
        3 / β ^ 2 * (1 + y ^ 2)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    intro b hb
    have hy' : (0 : ℝ) < y := hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
    have hbβ : β ≤ b := by linarith
    have hb3 : b ≤ 3 * β := by linarith
    have hb0 : 0 < b := by linarith
    obtain ⟨-, -, h3, -, -⟩ := tail_integrand_bounds b y hb0 hy'
    rw [Real.norm_eq_abs, abs_of_nonneg h3]
    have hA : 0 < y ^ 2 + 1 := by positivity
    have hB : 0 < y ^ 2 + b ^ 2 := by positivity
    have hA1 : 1 ≤ Real.sqrt (y ^ 2 + 1) := (Real.le_sqrt zero_le_one hA.le).2 (by nlinarith)
    have hBβ : β ≤ Real.sqrt (y ^ 2 + b ^ 2) :=
      (Real.le_sqrt hβ.le hB.le).2 (by nlinarith)
    have e2 : 1 - (Real.sqrt (y ^ 2 + 1))⁻¹ ≤ 1 := by
      have : 0 ≤ (Real.sqrt (y ^ 2 + 1))⁻¹ := by positivity
      linarith
    have hden : β * (β ^ 2 * (1 + y ^ 2)) ≤ Real.sqrt (y ^ 2 + b ^ 2) * (y ^ 2 + b ^ 2) := by
      apply mul_le_mul hBβ _ (by positivity) (by positivity)
      have : β ^ 2 * y ^ 2 ≤ y ^ 2 := by
        have : β ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg y]
      nlinarith
    calc _ ≤ b / (Real.sqrt (y ^ 2 + b ^ 2) * (y ^ 2 + b ^ 2)) :=
          mul_le_of_le_one_right (by positivity) e2
      _ ≤ (3 * β) / (β * (β ^ 2 * (1 + y ^ 2))) :=
          div_le_div₀ (by positivity) hb3 (by positivity) hden
      _ = 3 / β ^ 2 * (1 + y ^ 2)⁻¹ := by field_simp
  have hbint : Integrable (fun y : ℝ => 3 / β ^ 2 * (1 + y ^ 2)⁻¹) (volume.restrict (Ioi 0)) :=
    (integrable_inv_one_add_sq.const_mul _).restrict
  have hdiff : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), ∀ b ∈ Metric.ball b₀ β,
      HasDerivAt (fun b : ℝ =>
        (y⁻¹ - (Real.sqrt (y ^ 2 + b ^ 2))⁻¹) * (1 - (Real.sqrt (y ^ 2 + 1))⁻¹))
        (b / (Real.sqrt (y ^ 2 + b ^ 2) * (y ^ 2 + b ^ 2)) *
          (1 - (Real.sqrt (y ^ 2 + 1))⁻¹)) b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    intro b hb
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
    have hb0 : 0 < b := by linarith
    have hB : 0 < y ^ 2 + b ^ 2 := by positivity
    have hB' : 0 < Real.sqrt (y ^ 2 + b ^ 2) := Real.sqrt_pos.2 hB
    have hB2 : Real.sqrt (y ^ 2 + b ^ 2) ^ 2 = y ^ 2 + b ^ 2 := Real.sq_sqrt hB.le
    have h1 := ((((hasDerivAt_pow 2 b).const_add (y ^ 2)).sqrt hB.ne').inv
      hB'.ne').const_sub y⁻¹ |>.mul_const (1 - (Real.sqrt (y ^ 2 + 1))⁻¹)
    convert h1 using 1
    rw [← hB2]
    field_simp
    norm_num
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs (Eventually.of_forall hmeas) hint
    hmeas' hbound hbint hdiff).2

/-- Bounds `0 ≤ X(b) ≤ b² log(1/b)/(1 − b²)` and `0 ≤ X′(b) ≤ b log(1/b)/(1 − b²)`; the
inverted quantities of the integrands are nonzero on `(0, ∞)`. -/
private lemma tail_bounds (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) :
    0 ≤ ∫ y in Ioi (0 : ℝ),
        (y⁻¹ - (Real.sqrt (y ^ 2 + b ^ 2))⁻¹) * (1 - (Real.sqrt (y ^ 2 + 1))⁻¹) ∧
    ∫ y in Ioi (0 : ℝ),
        (y⁻¹ - (Real.sqrt (y ^ 2 + b ^ 2))⁻¹) * (1 - (Real.sqrt (y ^ 2 + 1))⁻¹) ≤
      b ^ 2 * (-Real.log b / (1 - b ^ 2)) ∧
    0 ≤ ∫ y in Ioi (0 : ℝ), b / (Real.sqrt (y ^ 2 + b ^ 2) * (y ^ 2 + b ^ 2)) *
        (1 - (Real.sqrt (y ^ 2 + 1))⁻¹) ∧
    ∫ y in Ioi (0 : ℝ), b / (Real.sqrt (y ^ 2 + b ^ 2) * (y ^ 2 + b ^ 2)) *
        (1 - (Real.sqrt (y ^ 2 + 1))⁻¹) ≤ b * (-Real.log b / (1 - b ^ 2)) ∧
    ∀ y ∈ Ioi (0 : ℝ), y ≠ 0 ∧ Real.sqrt (y ^ 2 + b ^ 2) ≠ 0 ∧ Real.sqrt (y ^ 2 + 1) ≠ 0 := by
  obtain ⟨hmi, hm⟩ := integral_majorant b hb0 hb1
  have hpt := fun y (hy : y ∈ Ioi (0 : ℝ)) => tail_integrand_bounds b y hb0 hy
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun y hy => (hpt y hy).1, ?_,
    setIntegral_nonneg measurableSet_Ioi fun y hy => (hpt y hy).2.2.1, ?_,
    fun y hy => (hpt y hy).2.2.2.2⟩
  · rw [← hm, ← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (hmi.const_mul _) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using (hpt y hy).1
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using (hpt y hy).2.1
  · rw [← hm, ← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (hmi.const_mul _) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using (hpt y hy).2.2.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using (hpt y hy).2.2.2.1

/-- `∫_b^1 g(t) g(b/t) dt/t = log(4/b) + X(b)` for `0 < b < 1`. -/
private lemma integral_kernel_eq_log_add (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) :
    ∫ t in b..1, (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - (b / t) ^ 2) * t)⁻¹ =
      Real.log (4 / b) + ∫ y in Ioi (0 : ℝ),
        (y⁻¹ - (Real.sqrt (y ^ 2 + b ^ 2))⁻¹) * (1 - (Real.sqrt (y ^ 2 + 1))⁻¹) := by
  obtain ⟨hi1, he1⟩ := integral_main_term b hb0 hb1
  have hi2 : IntegrableOn (fun y : ℝ =>
      (y⁻¹ - (Real.sqrt (y ^ 2 + b ^ 2))⁻¹) * (1 - (Real.sqrt (y ^ 2 + 1))⁻¹)) (Ioi 0) := by
    refine Integrable.mono' ((integral_majorant b hb0 hb1).1.const_mul (b ^ 2)) ?_ ?_
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      obtain ⟨h1, h2, -, -, -⟩ := tail_integrand_bounds b y hb0 hy
      rw [Real.norm_eq_abs, abs_of_nonneg h1]
      exact h2
  rw [integral_kernel_eq_Ioi b hb0 hb1, ← he1, ← integral_add hi1 hi2]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  simp only [mul_inv]
  ring

/-- The remainder `R(s) = 2π²ρ(s) − log(16/|s|)`. -/
def dosRemainder (s : ℝ) : ℝ := 2 * π ^ 2 * dos s - Real.log (16 / |s|)

/-- `R(s) = X(|s|/4)` for `0 < |s| < 4`. -/
private lemma dosRemainder_eq_tail (s : ℝ) (hs0 : 0 < |s|) (hs4 : |s| < 4) :
    dosRemainder s = ∫ y in Ioi (0 : ℝ),
      (y⁻¹ - (Real.sqrt (y ^ 2 + (|s| / 4) ^ 2))⁻¹) * (1 - (Real.sqrt (y ^ 2 + 1))⁻¹) := by
  have hb0 : 0 < |s| / 4 := by positivity
  have hb1 : |s| / 4 < 1 := by linarith
  have h16 : 16 / |s| = 4 / (|s| / 4) := by field_simp; norm_num
  rw [dosRemainder, dos, ite_eq_left_of_eq_true _ _ (eq_true ⟨hs0, hs4⟩),
    integral_kernel_eq_log_add _ hb0 hb1, h16,
    mul_inv_cancel_left₀ (by positivity)]
  ring

/-- `R(s) = O(s² log(4/|s|))` and `R′(s) = O(|s| log(4/|s|))` on `0 < |s| ≤ 2`. -/
theorem dosRemainder_le : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < |s| → |s| ≤ 2 →
    DifferentiableAt ℝ dosRemainder s ∧
    |dosRemainder s| ≤ C * s ^ 2 * (1 + Real.log (4 / |s|)) ∧
    |deriv dosRemainder s| ≤ C * |s| * (1 + Real.log (4 / |s|)) := by
  refine ⟨1, one_pos, fun s hs0 hs2 => ?_⟩
  set X : ℝ → ℝ := fun b => ∫ y in Ioi (0 : ℝ),
    (y⁻¹ - (Real.sqrt (y ^ 2 + b ^ 2))⁻¹) * (1 - (Real.sqrt (y ^ 2 + 1))⁻¹) with hX
  set b := |s| / 4 with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b < 1 := by linarith
  have hb12 : b ≤ 1 / 2 := by linarith
  have heq : dosRemainder =ᶠ[𝓝 s] fun s' => X (|s'| / 4) := by
    have hopen : IsOpen {s' : ℝ | 0 < |s'| ∧ |s'| < 4} :=
      (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hs0, by linarith⟩] with s' hs'
    exact dosRemainder_eq_tail s' hs'.1 hs'.2
  have habs : HasDerivAt (fun s' : ℝ => |s'| / 4) ((SignType.sign s : ℝ) / 4) s :=
    (hasDerivAt_abs (abs_pos.1 hs0)).div_const 4
  have hd := ((hasDerivAt_tail b hb0 hb1).comp s habs).congr_of_eventuallyEq heq
  obtain ⟨hX0, hXb, hX'0, hX'b, -⟩ := tail_bounds b hb0 hb1
  have hlog : -Real.log b = Real.log (4 / |s|) := by
    rw [hb, ← Real.log_inv, inv_div]
  have hlog0 : 0 ≤ Real.log (4 / |s|) :=
    Real.log_nonneg (by rw [le_div_iff₀ hs0]; linarith)
  have key : ∀ c : ℝ, 0 ≤ c →
      c * (-Real.log b / (1 - b ^ 2)) ≤ c * (4 / 3 * Real.log (4 / |s|)) := by
    intro c hc
    apply mul_le_mul_of_nonneg_left _ hc
    rw [hlog, div_le_iff₀ (by nlinarith)]
    have : 0 ≤ Real.log (4 / |s|) * (1 / 4 - b ^ 2) := mul_nonneg hlog0 (by nlinarith)
    nlinarith
  have hsign : |(SignType.sign s : ℝ)| = 1 := by
    rcases (abs_pos.1 hs0).lt_or_gt with h | h <;> simp [h]
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · rw [heq.eq_of_nhds, abs_of_nonneg hX0]
    have h1 := hXb.trans (key _ (sq_nonneg b))
    have hb2 : b ^ 2 = s ^ 2 / 16 := by rw [hb, div_pow, sq_abs]; norm_num
    have h2 : b ^ 2 * (4 / 3 * Real.log (4 / |s|)) ≤ 1 * s ^ 2 * (1 + Real.log (4 / |s|)) := by
      rw [hb2]
      nlinarith [sq_nonneg s, mul_nonneg (sq_nonneg s) hlog0]
    exact h1.trans h2
  · rw [hd.deriv, abs_mul, abs_of_nonneg hX'0, abs_div, hsign, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have h1 := hX'b.trans (key _ hb0.le)
    have h2 : b * (4 / 3 * Real.log (4 / |s|)) ≤ 4 * (1 * |s| * (1 + Real.log (4 / |s|))) := by
      rw [hb]
      nlinarith [abs_nonneg s, mul_nonneg (abs_nonneg s) hlog0]
    rw [mul_one_div] 
    rw [div_le_iff₀ (by norm_num)]
    linarith

/-- The logarithmic approximation `A(z) = (i/2π) log(16/(−iz))` of the proof of
Lemma 2 [fr:root]. -/
def logRoot (z : ℂ) : ℂ := Complex.I / (2 * π) * Complex.log (16 / (-Complex.I * z))

end Anderson2D.Fourier
