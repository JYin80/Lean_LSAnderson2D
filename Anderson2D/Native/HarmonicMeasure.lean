module

public import Anderson2D.Native.Root
public import Anderson2D.Flow.ContinuationLow
public import Anderson2D.Sampling.SpecAvg
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.MeanValue

/-!
# The harmonic measure of the lower half-plane

The Cayley map onto the lower half-plane, the harmonic measure `dx/(π(1 + x²))` at `−i`, the
centre sub-mean property, and the boundary inequality for sub-mean functions of logarithmic growth.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native

noncomputable section

namespace Anderson2D.Native

open Anderson2D.Spatial

/-- The Cayley map of the unit disk onto the lower half-plane, `0 ↦ −i`. -/
def cayleyLow (w : ℂ) : ℂ := -Complex.I * (1 + w) / (1 - w)

/-- The harmonic measure of the lower half-plane at `−i`: `dx/(π(1 + x²))`. -/
def harmLow : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹)

/-- The centre sub-mean property at `−i` through the Cayley map, with continuity on the open
lower half-plane. -/
def SubMeanAt (u : ℂ → ℝ) : Prop :=
  ContinuousOn u {z | z.im < 0} ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → u (-Complex.I) ≤ Real.circleAverage (u ∘ cayleyLow) 0 ρ

/-- The Cayley map sends the closed unit disk into the closed lower half-plane. -/
private lemma cayleyLow_im_nonpos {w : ℂ} (hw : ‖w‖ ≤ 1) : (cayleyLow w).im ≤ 0 := by
  have h2 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm w
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg w]
  rw [cayleyLow, Complex.div_im]
  simp only [neg_mul, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im]
  have hN : 0 ≤ Complex.normSq (1 - w) := Complex.normSq_nonneg _
  rw [← sub_div]
  apply div_nonpos_of_nonpos_of_nonneg _ hN
  nlinarith

/-- On the unit circle, `cayleyLow (e^{iθ}) = tan (π/2 − θ/2) = cot (θ/2)`. -/
private lemma cayleyLow_circleMap_one (θ : ℝ) :
    cayleyLow (circleMap 0 1 θ) = ((Real.tan (Real.pi / 2 - θ / 2) : ℝ) : ℂ) := by
  set t : ℝ := Real.pi / 2 - θ / 2 with ht
  set e : ℂ := Complex.exp (t * Complex.I) with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hw : circleMap 0 1 θ * e ^ 2 = -1 := by
    rw [circleMap_zero, Complex.ofReal_one, one_mul, he, sq, ← mul_assoc, ← Complex.exp_add,
      ← Complex.exp_add]
    have : (θ : ℂ) * Complex.I + t * Complex.I + t * Complex.I = Real.pi * Complex.I := by
      rw [ht]; push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  have hc : cayleyLow (circleMap 0 1 θ) = (-Complex.I * (e ^ 2 - 1)) / (e ^ 2 + 1) := by
    rw [cayleyLow, ← mul_div_mul_right _ _ (pow_ne_zero 2 he0)]
    congr 1
    · linear_combination (-Complex.I) * hw
    · linear_combination (-1 : ℂ) * hw
  have htan : Complex.tan t = (-Complex.I * (e ^ 2 - 1)) / (e ^ 2 + 1) := by
    have hneg : Complex.exp (-(t : ℂ) * Complex.I) = e⁻¹ := by
      rw [neg_mul, Complex.exp_neg]
    rw [Complex.tan, Complex.sin, Complex.cos, hneg,
      ← mul_div_mul_right _ _ (mul_ne_zero two_ne_zero he0 : (2 : ℂ) * e ≠ 0)]
    congr 1
    · field_simp
      ring
    · field_simp
      ring
  rw [hc, Complex.ofReal_tan, htan]

/-- `e^{iθ} ≠ 1` for `0 < θ < 2π`. -/
private lemma circleMap_one_ne_one {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) :
    circleMap 0 1 θ ≠ 1 := by
  rw [circleMap_zero, Complex.ofReal_one, one_mul]
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have hθ : θ = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  have hpi := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by
    by_contra hc
    push Not at hc
    nlinarith
  have hn1 : (n : ℝ) < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have h0' : (0 : ℤ) < n := by exact_mod_cast hn0
  have h1' : n < 1 := by exact_mod_cast hn1
  omega

/-- The circle average of `u ∘ cayleyLow` on the unit circle is the integral of `u` against the
harmonic measure `dx/(π(1 + x²))`: the change of variables `x = cot (θ/2)`. -/
private lemma circleAverage_one_eq_harmLow (u : ℂ → ℝ) :
    Real.circleAverage (u ∘ cayleyLow) 0 1 = ∫ x : ℝ, u x ∂harmLow := by
  set G : ℝ → ℝ := fun t => u ((Real.tan t : ℝ) : ℂ) with hG
  have h1 : Real.circleAverage (u ∘ cayleyLow) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, G (Real.pi / 2 - θ / 2) := by
    rw [Real.circleAverage_def, smul_eq_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [Function.comp_apply, hG, cayleyLow_circleMap_one]
  have h2 : ∫ θ in (0 : ℝ)..2 * Real.pi, G (Real.pi / 2 - θ / 2) =
      2 * ∫ t in Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), G t := by
    rw [intervalIntegral.integral_comp_sub_div (f := G) (two_ne_zero) (Real.pi / 2), smul_eq_mul]
    have ha : Real.pi / 2 - 2 * Real.pi / 2 = -(Real.pi / 2) := by ring
    have hb : Real.pi / 2 - 0 / 2 = Real.pi / 2 := by ring
    rw [ha, hb, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo]
  have h3 : ∫ t in Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), G t =
      ∫ x : ℝ, (1 + x ^ 2)⁻¹ * u x := by
    rw [← Real.range_arctan, ← Set.image_univ,
      integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun x _ => (Real.hasDerivAt_arctan' x).hasDerivWithinAt) Real.arctan_injective.injOn,
      Measure.restrict_univ]
    congr 1
    ext x
    simp only [hG]
    rw [Real.tan_arctan, smul_eq_mul, abs_of_pos (by positivity)]
  have h4 : ∫ x : ℝ, u x ∂harmLow = Real.pi⁻¹ * ∫ x : ℝ, (1 + x ^ 2)⁻¹ * u x := by
    rw [harmLow, integral_withDensity_eq_integral_toReal_smul
      (Measurable.ennreal_ofReal (by fun_prop)) (Filter.Eventually.of_forall
        fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    congr 1
    ext x
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_inv, mul_assoc]
  rw [h1, h2, h3, h4, ← mul_assoc]
  congr 1
  field_simp

/-- For `|w| = 1`, `w ≠ 1` and `1/2 ≤ ρ ≤ 1`: `log (2 + |cayleyLow (ρw)|) ≤ log 8 − log |w − 1|`. -/
private lemma log_norm_cayleyLow_le {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) {ρ : ℝ}
    (hρ0 : 1 / 2 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Real.log (2 + ‖cayleyLow (ρ * w)‖) ≤ Real.log 8 - Real.log ‖w - 1‖ := by
  set d := ‖w - 1‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hw1)
  have hd2 : d ≤ 2 := by
    calc d ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hw, norm_one]; norm_num
  have hre : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w
    rw [Complex.normSq_apply, hw] at this
    nlinarith
  have hsq : d ^ 2 / 4 ≤ ‖1 - (ρ : ℂ) * w‖ ^ 2 := by
    rw [hd, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [sq_nonneg (1 - ρ), sq_nonneg (1 - w.re)]
  have hlow : d / 2 ≤ ‖1 - (ρ : ℂ) * w‖ := by
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg (1 - (ρ : ℂ) * w)]
  have hnum : ‖-Complex.I * (1 + (ρ : ℂ) * w)‖ ≤ 2 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    calc ‖1 + (ρ : ℂ) * w‖ ≤ ‖(1 : ℂ)‖ + ‖(ρ : ℂ) * w‖ := norm_add_le _ _
      _ = 1 + ρ := by
        rw [norm_one, norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
      _ ≤ 2 := by linarith
  have hz : ‖cayleyLow (ρ * w)‖ ≤ 4 / d := by
    rw [cayleyLow, norm_div]
    have hpos : 0 < d / 2 := by positivity
    calc ‖-Complex.I * (1 + (ρ : ℂ) * w)‖ / ‖1 - (ρ : ℂ) * w‖ ≤ 2 / (d / 2) :=
          div_le_div₀ (by norm_num) hnum hpos hlow
      _ = 4 / d := by field_simp; norm_num
  have h8 : 2 + ‖cayleyLow (ρ * w)‖ ≤ 8 / d := by
    have : 2 ≤ 4 / d := by rw [le_div_iff₀ hd0]; linarith
    calc 2 + ‖cayleyLow (ρ * w)‖ ≤ 4 / d + 4 / d := by linarith
      _ = 8 / d := by ring
  calc Real.log (2 + ‖cayleyLow (ρ * w)‖) ≤ Real.log (8 / d) :=
        Real.log_le_log (by positivity) h8
    _ = Real.log 8 - Real.log d := Real.log_div (by norm_num) hd0.ne'

/-- (J1): a centre sub-mean function, continuous on `Im z ≤ 0`, bounded below
by `λ` and above by `C(1 + log(2 + |z|))`, has `u(−i) ≤ ∫ u dω`. -/
theorem halfPlane_jensen (u : ℂ → ℝ) (lam C : ℝ)
    (hcont : ContinuousOn u {z | z.im ≤ 0}) (hlow : ∀ z : ℂ, z.im ≤ 0 → lam ≤ u z)
    (hup : ∀ z : ℂ, z.im ≤ 0 → u z ≤ C * (1 + Real.log (2 + ‖z‖))) (hsub : SubMeanAt u) :
    u (-Complex.I) ≤ ∫ x : ℝ, u x ∂harmLow := by
  rw [← circleAverage_one_eq_harmLow]
  set F : ℝ → ℝ → ℝ := fun ρ θ => u (cayleyLow (circleMap 0 ρ θ)) with hF
  set bound : ℝ → ℝ := fun θ =>
    |lam| + |C| * (1 + Real.log 8 + |Real.log ‖circleMap 0 1 θ - 1‖|) with hbound
  have hev : ∀ᶠ ρ in nhdsWithin (1 : ℝ) (Set.Iio 1), ρ ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num)
  have hcm : ∀ ρ θ : ℝ, circleMap 0 ρ θ = (ρ : ℂ) * circleMap 0 1 θ := by
    intro ρ θ
    rw [circleMap_zero, circleMap_zero, Complex.ofReal_one, one_mul]
  have hnorm1 : ∀ θ : ℝ, ‖circleMap 0 1 θ‖ = 1 := by
    intro θ
    rw [circleMap_zero, Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]
  have hae : ∀ᵐ θ : ℝ, θ ≠ 2 * Real.pi := by
    rw [ae_iff]
    simp
  have hmem : ∀ θ : ℝ, θ ∈ Set.uIoc 0 (2 * Real.pi) → θ ≠ 2 * Real.pi →
      circleMap 0 1 θ ≠ 1 := by
    intro θ hθ hne
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    exact circleMap_one_ne_one hθ.1 (lt_of_le_of_ne hθ.2 hne)
  have hlim : Filter.Tendsto
      (fun ρ => ∫ θ in (0 : ℝ)..2 * Real.pi, F ρ θ) (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (∫ θ in (0 : ℝ)..2 * Real.pi, F 1 θ)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
    · filter_upwards [hev] with ρ hρ
      apply Continuous.aestronglyMeasurable
      have hden : ∀ θ : ℝ, 1 - circleMap 0 ρ θ ≠ 0 := by
        intro θ h
        have h' : circleMap 0 ρ θ = 1 := (sub_eq_zero.1 h).symm
        have := congrArg norm h'
        rw [hcm, norm_mul, hnorm1, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_one,
          abs_of_pos (by linarith [hρ.1])] at this
        linarith [hρ.2]
      have hc : Continuous fun θ => cayleyLow (circleMap 0 ρ θ) := by
        simp only [cayleyLow]
        exact Continuous.div (by fun_prop) (by fun_prop) hden
      refine hcont.comp_continuous hc fun θ => ?_
      apply cayleyLow_im_nonpos
      rw [hcm, norm_mul, hnorm1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [hρ.1])]
      exact hρ.2.le
    · filter_upwards [hev] with ρ hρ
      filter_upwards [hae] with θ hne hθ
      have hw1 := hmem θ hθ hne
      have hz := cayleyLow_im_nonpos (w := (ρ : ℂ) * circleMap 0 1 θ) (by
        rw [norm_mul, hnorm1, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith [hρ.1])]
        exact hρ.2.le)
      have hL := log_norm_cayleyLow_le (hnorm1 θ) hw1 hρ.1.le hρ.2.le
      have hL0 : 0 ≤ Real.log (2 + ‖cayleyLow ((ρ : ℂ) * circleMap 0 1 θ)‖) :=
        Real.log_nonneg (by linarith [norm_nonneg (cayleyLow ((ρ : ℂ) * circleMap 0 1 θ))])
      have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
      have hlo := hlow _ hz
      have hhi := hup _ hz
      have hCL : C * (1 + Real.log (2 + ‖cayleyLow ((ρ : ℂ) * circleMap 0 1 θ)‖)) ≤
          |C| * (1 + Real.log 8 + |Real.log ‖circleMap 0 1 θ - 1‖|) := by
        calc C * (1 + Real.log (2 + ‖cayleyLow ((ρ : ℂ) * circleMap 0 1 θ)‖))
            ≤ |C| * (1 + Real.log (2 + ‖cayleyLow ((ρ : ℂ) * circleMap 0 1 θ)‖)) :=
              mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
          _ ≤ |C| * (1 + Real.log 8 + |Real.log ‖circleMap 0 1 θ - 1‖|) := by
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
              linarith [neg_le_abs (Real.log ‖circleMap 0 1 θ - 1‖)]
      have hB0 : 0 ≤ |C| * (1 + Real.log 8 + |Real.log ‖circleMap 0 1 θ - 1‖|) :=
        mul_nonneg (abs_nonneg C) (by positivity)
      simp only [hF, hbound, hcm ρ θ, Real.norm_eq_abs]
      rw [abs_le]
      constructor
      · linarith [neg_abs_le lam]
      · linarith [abs_nonneg lam]
    · have hint : CircleIntegrable (fun z => Real.log ‖z - 1‖) 0 1 :=
        MeromorphicOn.circleIntegrable_log_norm (f := fun z => z - 1) (by fun_prop)
      exact (intervalIntegrable_const.add
        ((intervalIntegrable_const.add hint.abs).const_mul |C|))
    · filter_upwards [hae] with θ hne hθ
      have hw1 := hmem θ hθ hne
      have hc1 : ContinuousAt (fun ρ : ℝ => cayleyLow (circleMap 0 ρ θ)) 1 := by
        simp only [cayleyLow]
        apply ContinuousAt.div (by fun_prop) (by fun_prop)
        rw [hcm, Complex.ofReal_one, one_mul]
        exact sub_ne_zero.2 (Ne.symm hw1)
      have hin : ∀ᶠ ρ in nhdsWithin (1 : ℝ) (Set.Iio 1),
          cayleyLow (circleMap 0 ρ θ) ∈ {z : ℂ | z.im ≤ 0} := by
        filter_upwards [hev] with ρ hρ
        apply cayleyLow_im_nonpos
        rw [hcm, norm_mul, hnorm1, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith [hρ.1])]
        exact hρ.2.le
      have hpt : cayleyLow (circleMap 0 1 θ) ∈ {z : ℂ | z.im ≤ 0} :=
        cayleyLow_im_nonpos (hnorm1 θ).le
      have htend : Filter.Tendsto (fun ρ : ℝ => cayleyLow (circleMap 0 ρ θ))
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhdsWithin (cayleyLow (circleMap 0 1 θ))
            {z : ℂ | z.im ≤ 0}) :=
        tendsto_nhdsWithin_iff.2 ⟨hc1.tendsto.mono_left nhdsWithin_le_nhds, hin⟩
      exact (hcont _ hpt).tendsto.comp htend
  have hle : ∀ᶠ ρ in nhdsWithin (1 : ℝ) (Set.Iio 1),
      u (-Complex.I) ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, F ρ θ := by
    filter_upwards [hev] with ρ hρ
    have := hsub.2 ρ (by linarith [hρ.1]) hρ.2
    rwa [Real.circleAverage_def, smul_eq_mul] at this
  rw [Real.circleAverage_def, smul_eq_mul]
  exact ge_of_tendsto (hlim.const_mul _) hle

end Anderson2D.Native
