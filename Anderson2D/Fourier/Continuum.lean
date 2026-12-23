module

public import Anderson2D.Fourier.Density
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# The continuum expansion of the free average

The Poisson integrals `∫₀^∞ 2ζ/(s² + ζ²) ds = π` and `∫₀^∞ log s · 2ζ/(s² + ζ²) ds = π log ζ`
for `Re ζ > 0`, and `|F(z) − A(z)| ≤ C₀|z|` on a small upper half-disk, with
`A(z) = (i/2π) log(16/(−iz))`.
-/

@[expose] public section

open scoped Real
open Filter Topology

noncomputable section

namespace Anderson2D.Fourier

open MeasureTheory Set

/-! ### The Poisson kernel `2ζ/(s² + ζ²)` on the half-line -/

/-- `a²(1 + s²) ≤ (1 + 2ρ²)|s² + ζ²|` when `a ≤ Re ζ` and `|ζ| ≤ ρ`. -/
private lemma poisson_den_lower {ζ : ℂ} {a ρ : ℝ} (ha : 0 < a) (hre : a ≤ ζ.re) (hρ : ‖ζ‖ ≤ ρ)
    (s : ℝ) : a ^ 2 * (1 + s ^ 2) ≤ (1 + 2 * ρ ^ 2) * ‖(s : ℂ) ^ 2 + ζ ^ 2‖ := by
  have hfac : (s : ℂ) ^ 2 + ζ ^ 2 =
      ((s : ℂ) + Complex.I * ζ) * ((s : ℂ) - Complex.I * ζ) := by
    linear_combination ζ ^ 2 * Complex.I_sq
  have h1 : ζ.re ≤ ‖(s : ℂ) + Complex.I * ζ‖ := by
    refine le_trans (le_abs_self _) (le_trans ?_ (Complex.abs_im_le_norm _))
    simp
  have h2 : ζ.re ≤ ‖(s : ℂ) - Complex.I * ζ‖ := by
    refine le_trans (le_abs_self _) (le_trans ?_ (Complex.abs_im_le_norm _))
    simp
  have hm1 : a ^ 2 ≤ ‖(s : ℂ) ^ 2 + ζ ^ 2‖ := by
    rw [hfac, norm_mul]
    nlinarith
  have hm2 : s ^ 2 - ρ ^ 2 ≤ ‖(s : ℂ) ^ 2 + ζ ^ 2‖ := by
    have h := norm_sub_le ((s : ℂ) ^ 2 + ζ ^ 2) (ζ ^ 2)
    rw [add_sub_cancel_right, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs] at h
    have : ‖ζ‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hρ 2
    linarith
  have haρ : a ≤ ρ := hre.trans ((Complex.re_le_norm ζ).trans hρ)
  have hm0 : 0 ≤ ‖(s : ℂ) ^ 2 + ζ ^ 2‖ := norm_nonneg _
  have e1 : a ^ 2 * s ^ 2 ≤ a ^ 2 * (‖(s : ℂ) ^ 2 + ζ ^ 2‖ + ρ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a)
  have e2 : a ^ 2 * ρ ^ 2 ≤ ‖(s : ℂ) ^ 2 + ζ ^ 2‖ * ρ ^ 2 :=
    mul_le_mul_of_nonneg_right hm1 (sq_nonneg ρ)
  have e3 : a ^ 2 * ‖(s : ℂ) ^ 2 + ζ ^ 2‖ ≤ ρ ^ 2 * ‖(s : ℂ) ^ 2 + ζ ^ 2‖ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le haρ 2) hm0
  nlinarith

/-- The denominator `s² + ζ²` does not vanish for real `s` when `Re ζ > 0`. -/
private lemma poisson_den_ne {ζ : ℂ} (hζ : 0 < ζ.re) (s : ℝ) : (s : ℂ) ^ 2 + ζ ^ 2 ≠ 0 := by
  intro h0
  have := poisson_den_lower hζ le_rfl le_rfl s
  rw [h0, norm_zero, mul_zero] at this
  nlinarith [sq_nonneg s, mul_pos hζ hζ]

/-- `|2ζ/(s² + ζ²)| ≤ K (1 + s²)⁻¹` with `K = 2ρ(1 + 2ρ²)/a²`. -/
private lemma poisson_norm_le {ζ : ℂ} {a ρ : ℝ} (ha : 0 < a) (hre : a ≤ ζ.re) (hρ : ‖ζ‖ ≤ ρ)
    (s : ℝ) : ‖2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2)‖ ≤
      2 * ρ * (1 + 2 * ρ ^ 2) / a ^ 2 * (1 + s ^ 2)⁻¹ := by
  have hD := poisson_den_lower ha hre hρ s
  have hpos : 0 < ‖(s : ℂ) ^ 2 + ζ ^ 2‖ :=
    norm_pos_iff.2 (poisson_den_ne (ha.trans_le hre) s)
  have hs : 0 < 1 + s ^ 2 := by positivity
  rw [norm_div, norm_mul, Complex.norm_two, div_le_iff₀ hpos]
  have hρ0 : 0 ≤ ρ := (norm_nonneg ζ).trans hρ
  calc 2 * ‖ζ‖ ≤ 2 * ρ := by linarith
    _ = 2 * ρ * (1 + 2 * ρ ^ 2) / a ^ 2 * (1 + s ^ 2)⁻¹ *
          (a ^ 2 * (1 + s ^ 2) / (1 + 2 * ρ ^ 2)) := by
        field_simp
    _ ≤ 2 * ρ * (1 + 2 * ρ ^ 2) / a ^ 2 * (1 + s ^ 2)⁻¹ * ‖(s : ℂ) ^ 2 + ζ ^ 2‖ := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        linarith

/-- `|2(s² − ζ²)/(s² + ζ²)²| ≤ K′ (1 + s²)⁻¹` with `K′ = 2(1 + ρ²)(1 + 2ρ²)²/a⁴`. -/
private lemma poisson_deriv_norm_le {ζ : ℂ} {a ρ : ℝ} (ha : 0 < a) (hre : a ≤ ζ.re)
    (hρ : ‖ζ‖ ≤ ρ) (s : ℝ) : ‖2 * ((s : ℂ) ^ 2 - ζ ^ 2) / ((s : ℂ) ^ 2 + ζ ^ 2) ^ 2‖ ≤
      2 * (1 + ρ ^ 2) * (1 + 2 * ρ ^ 2) ^ 2 / a ^ 4 * (1 + s ^ 2)⁻¹ := by
  have hD := poisson_den_lower ha hre hρ s
  have hpos : 0 < ‖(s : ℂ) ^ 2 + ζ ^ 2‖ :=
    norm_pos_iff.2 (poisson_den_ne (ha.trans_le hre) s)
  have hs : 0 < 1 + s ^ 2 := by positivity
  have hρ0 : 0 ≤ ρ := (norm_nonneg ζ).trans hρ
  have hnum : ‖(s : ℂ) ^ 2 - ζ ^ 2‖ ≤ (1 + ρ ^ 2) * (1 + s ^ 2) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have : ‖ζ‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hρ 2
    nlinarith [sq_nonneg s, sq_nonneg ρ]
  set m := ‖(s : ℂ) ^ 2 + ζ ^ 2‖ with hm
  rw [norm_div, norm_mul, norm_pow, Complex.norm_two, div_le_iff₀ (by positivity)]
  have hm2 : (a ^ 2 * (1 + s ^ 2)) ^ 2 ≤ ((1 + 2 * ρ ^ 2) * m) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hD 2
  calc 2 * ‖(s : ℂ) ^ 2 - ζ ^ 2‖ ≤ 2 * ((1 + ρ ^ 2) * (1 + s ^ 2)) := by linarith
    _ = 2 * (1 + ρ ^ 2) * (1 + 2 * ρ ^ 2) ^ 2 / a ^ 4 * (1 + s ^ 2)⁻¹ *
          ((a ^ 2 * (1 + s ^ 2)) ^ 2 / (1 + 2 * ρ ^ 2) ^ 2) := by
        field_simp
    _ ≤ 2 * (1 + ρ ^ 2) * (1 + 2 * ρ ^ 2) ^ 2 / a ^ 4 * (1 + s ^ 2)⁻¹ * m ^ 2 := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        linarith [hm2, mul_pow (1 + 2 * ρ ^ 2) m 2]

/-- The `ζ`-derivative of `2ζ/(s² + ζ²)` is `2(s² − ζ²)/(s² + ζ²)²`. -/
private lemma hasDerivAt_poisson_kernel {ζ : ℂ} (hζ : 0 < ζ.re) (s : ℝ) :
    HasDerivAt (fun w : ℂ => 2 * w / ((s : ℂ) ^ 2 + w ^ 2))
      (2 * ((s : ℂ) ^ 2 - ζ ^ 2) / ((s : ℂ) ^ 2 + ζ ^ 2) ^ 2) ζ := by
  have hD := poisson_den_ne hζ s
  have h1 : HasDerivAt (fun w : ℂ => 2 * w) 2 ζ := by
    simpa using (hasDerivAt_id ζ).const_mul (2 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => (s : ℂ) ^ 2 + w ^ 2) (2 * ζ) ζ := by
    simpa using (hasDerivAt_pow 2 ζ).const_add ((s : ℂ) ^ 2)
  convert h1.div h2 hD using 1
  field_simp
  ring

/-- `|log s|/(1 + s²)` is integrable on `(0, ∞)`. -/
private lemma integrableOn_abs_log_mul_inv_one_add_sq :
    IntegrableOn (fun s : ℝ => |Real.log s| * (1 + s ^ 2)⁻¹) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun s : ℝ => |Real.log s| * (1 + s ^ 2)⁻¹) volume :=
    ((continuous_abs.measurable.comp Real.measurable_log).mul
      (by fun_prop)).aestronglyMeasurable
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hlog : IntegrableOn (fun s : ℝ => |Real.log s|) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        intervalIntegral.intervalIntegrable_log').norm
    refine hlog.mono' hmeas.restrict (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : (1 + s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg s])
    calc |Real.log s| * (1 + s ^ 2)⁻¹ ≤ |Real.log s| * 1 :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = |Real.log s| := mul_one _
  · have hrpow : IntegrableOn (fun s : ℝ => 2 * s ^ (-3 / 2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul 2
    refine hrpow.mono' hmeas.restrict ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun s (hs : 1 < s) => ?_))
    have hs0 : 0 < s := zero_lt_one.trans hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (Real.log_nonneg hs.le)]
    have hlog : Real.log s ≤ s ^ (1 / 2 : ℝ) / (1 / 2) :=
      Real.log_le_rpow_div hs0.le (by norm_num)
    have hinv : (1 + s ^ 2)⁻¹ ≤ (s ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    have hpow : s ^ (-3 / 2 : ℝ) = s ^ (1 / 2 : ℝ) * (s ^ 2)⁻¹ := by
      rw [show (-3 / 2 : ℝ) = 1 / 2 - 2 by norm_num, Real.rpow_sub hs0, Real.rpow_two,
        div_eq_mul_inv]
    rw [hpow]
    calc Real.log s * (1 + s ^ 2)⁻¹ ≤ (s ^ (1 / 2 : ℝ) / (1 / 2)) * (s ^ 2)⁻¹ :=
          mul_le_mul hlog hinv (by positivity) (by positivity)
      _ = 2 * (s ^ (1 / 2 : ℝ) * (s ^ 2)⁻¹) := by ring

/-- Integrability of `h(s) · 2ζ/(s² + ζ²)` on `(0, ∞)` for `Re ζ > 0`, given
`|h|/(1 + s²)` integrable. -/
private lemma integrableOn_mul_poisson {h : ℝ → ℂ}
    (hm : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hi : Integrable (fun s => ‖h s‖ * (1 + s ^ 2)⁻¹) (volume.restrict (Ioi 0)))
    {ζ : ℂ} (hζ : 0 < ζ.re) :
    IntegrableOn (fun s : ℝ => h s * (2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2))) (Ioi 0) := by
  have hc : Continuous fun s : ℝ => 2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2) :=
    continuous_const.div (by fun_prop) (poisson_den_ne hζ)
  refine (hi.const_mul (2 * ‖ζ‖ * (1 + 2 * ‖ζ‖ ^ 2) / ζ.re ^ 2)).mono'
    (hm.mul hc.aestronglyMeasurable) (ae_of_all _ fun s => ?_)
  rw [norm_mul]
  have := poisson_norm_le hζ le_rfl le_rfl s
  calc ‖h s‖ * ‖2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2)‖ ≤
        ‖h s‖ * (2 * ‖ζ‖ * (1 + 2 * ‖ζ‖ ^ 2) / ζ.re ^ 2 * (1 + s ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := by ring

/-- `ζ ↦ ∫₀^∞ h(s) · 2ζ/(s² + ζ²) ds` is complex differentiable on `Re ζ > 0`, given
`|h|/(1 + s²)` integrable. -/
private lemma differentiableOn_integral_poisson {h : ℝ → ℂ}
    (hm : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hi : Integrable (fun s => ‖h s‖ * (1 + s ^ 2)⁻¹) (volume.restrict (Ioi 0))) :
    DifferentiableOn ℂ
      (fun ζ : ℂ => ∫ s in Ioi (0 : ℝ), h s * (2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2)))
      {ζ : ℂ | 0 < ζ.re} := by
  intro ζ₀ (h0 : 0 < ζ₀.re)
  set a := ζ₀.re / 2 with ha_def
  have ha : 0 < a := by positivity
  set ρ := ‖ζ₀‖ + a with hρ_def
  have hball : ∀ ζ ∈ Metric.ball ζ₀ a, a ≤ ζ.re ∧ ‖ζ‖ ≤ ρ := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    refine ⟨?_, ?_⟩
    · have := (Complex.abs_re_le_norm (ζ - ζ₀)).trans hζ.le
      rw [Complex.sub_re] at this
      linarith [neg_abs_le (ζ.re - ζ₀.re)]
    · have := norm_le_insert' ζ ζ₀
      linarith
  have hmeasF : ∀ ζ : ℂ, 0 < ζ.re → AEStronglyMeasurable
      (fun s : ℝ => h s * (2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2))) (volume.restrict (Ioi 0)) :=
    fun ζ hζ => hm.mul (continuous_const.div (by fun_prop)
      (poisson_den_ne hζ)).aestronglyMeasurable
  set K := 2 * (1 + ρ ^ 2) * (1 + 2 * ρ ^ 2) ^ 2 / a ^ 4
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (ζ : ℂ) (s : ℝ) => h s * (2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2)))
    (F' := fun (ζ : ℂ) (s : ℝ) => h s * (2 * ((s : ℂ) ^ 2 - ζ ^ 2) / ((s : ℂ) ^ 2 + ζ ^ 2) ^ 2))
    (x₀ := ζ₀) (bound := fun s => K * (‖h s‖ * (1 + s ^ 2)⁻¹))
    (Metric.ball_mem_nhds ζ₀ ha)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds ζ₀ ha)
      fun ζ hζ => hmeasF ζ (ha.trans_le (hball ζ hζ).1))
    (integrableOn_mul_poisson hm hi h0)
    (hm.mul (Continuous.aestronglyMeasurable (continuous_const.mul (by fun_prop) |>.div
      (by fun_prop) fun s => pow_ne_zero 2 (poisson_den_ne h0 s))))
    (ae_of_all _ fun s ζ hζ => by
      obtain ⟨h1, h2⟩ := hball ζ hζ
      rw [norm_mul]
      calc ‖h s‖ * ‖2 * ((s : ℂ) ^ 2 - ζ ^ 2) / ((s : ℂ) ^ 2 + ζ ^ 2) ^ 2‖ ≤
            ‖h s‖ * (K * (1 + s ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left (poisson_deriv_norm_le ha h1 h2 s) (norm_nonneg _)
        _ = K * (‖h s‖ * (1 + s ^ 2)⁻¹) := by ring)
    (hi.const_mul K)
    (ae_of_all _ fun s ζ hζ =>
      (hasDerivAt_poisson_kernel (ha.trans_le (hball ζ hζ).1) s).const_mul (h s))
  exact key.2.differentiableAt.differentiableWithinAt

/-- Two functions complex differentiable on `Re ζ > 0` that agree on `(0, ∞)` agree on
`Re ζ > 0` (identity theorem). -/
private lemma eq_of_eq_on_pos {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {ζ : ℂ | 0 < ζ.re})
    (hg : DifferentiableOn ℂ g {ζ : ℂ | 0 < ζ.re}) (hfg : ∀ a : ℝ, 0 < a → f a = g a)
    (ζ : ℂ) (hζ : 0 < ζ.re) : f ζ = g ζ := by
  have hU : IsOpen {ζ : ℂ | 0 < ζ.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {ζ : ℂ | 0 < ζ.re} :=
    (convex_halfSpace_re_gt (r := 0)).isPreconnected
  have ht : Tendsto (fun n : ℕ => (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
      (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
    · have h1 : Tendsto (fun n : ℕ => ((1 : ℝ) + 1 / ((n : ℝ) + 1))) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h1
      rw [← Complex.ofReal_one]
      exact (Complex.continuous_ofReal.tendsto 1).comp h1
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have h' := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.one_re] at h'
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  refine (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU)
    hconn (z₀ := 1) (by simp) ?_ hζ
  exact ht.frequently (Filter.Eventually.frequently
    (Filter.Eventually.of_forall fun n => hfg _ (by positivity)))

/-- The scaling `(at)² + a² = a²(1 + t²)`. -/
private lemma sq_add_sq_scale (a t : ℝ) :
    ((a * t : ℝ) : ℂ) ^ 2 + (a : ℂ) ^ 2 = (a : ℂ) ^ 2 * (1 + (t : ℂ) ^ 2) := by
  push_cast
  ring

/-- On the positive axis: `∫₀^∞ 2a/(s² + a²) ds = π`. -/
private lemma integral_poisson_ofReal {a : ℝ} (ha : 0 < a) :
    ∫ s in Ioi (0 : ℝ), 2 * (a : ℂ) / ((s : ℂ) ^ 2 + (a : ℂ) ^ 2) = (π : ℂ) := by
  have h := integral_comp_mul_left_Ioi
    (fun s : ℝ => 2 * (a : ℂ) / ((s : ℂ) ^ 2 + (a : ℂ) ^ 2)) 0 ha
  rw [mul_zero] at h
  have h2 : ∫ s in Ioi (0 : ℝ), 2 * (a : ℂ) / ((s : ℂ) ^ 2 + (a : ℂ) ^ 2) =
      (a : ℂ) * ∫ t in Ioi (0 : ℝ), 2 * (a : ℂ) / (((a * t : ℝ) : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    rw [h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne',
      Complex.ofReal_one, one_mul]
  rw [h2]
  have h3 : ∀ t : ℝ, (a : ℂ) * (2 * (a : ℂ) / (((a * t : ℝ) : ℂ) ^ 2 + (a : ℂ) ^ 2)) =
      ((2 * (1 + t ^ 2)⁻¹ : ℝ) : ℂ) := by
    intro t
    have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    have h1 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (1 : ℝ) + t ^ 2 ≠ 0)
    rw [sq_add_sq_scale]
    push_cast
    field_simp
  rw [← integral_const_mul]
  simp_rw [h3]
  rw [integral_complex_ofReal, integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero]
  push_cast
  ring

/-- `∫₀^∞ log t · 2(1 + t²)⁻¹ dt = 0`, by `t ↦ 1/t`. -/
private lemma integral_log_mul_two_inv_one_add_sq :
    ∫ t in Ioi (0 : ℝ), Real.log t * (2 * (1 + t ^ 2)⁻¹) = 0 := by
  have h := integral_comp_rpow_Ioi (fun t : ℝ => Real.log t * (2 * (1 + t ^ 2)⁻¹))
    (by norm_num : (-1 : ℝ) ≠ 0)
  have h2 : ∫ x in Ioi (0 : ℝ), (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) •
      (Real.log (x ^ (-1 : ℝ)) * (2 * (1 + (x ^ (-1 : ℝ)) ^ 2)⁻¹)) =
      ∫ x in Ioi (0 : ℝ), -(Real.log x * (2 * (1 + x ^ 2)⁻¹)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    rw [show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg hx.le, Real.rpow_neg_one,
      Real.log_inv, Real.rpow_two, smul_eq_mul]
    have : x ≠ 0 := hx.ne'
    field_simp
    ring
  rw [h2, integral_neg] at h
  linarith

/-- `log t · 2(1 + t²)⁻¹` is integrable on `(0, ∞)`. -/
private lemma integrableOn_log_mul_two_inv_one_add_sq :
    IntegrableOn (fun t : ℝ => Real.log t * (2 * (1 + t ^ 2)⁻¹)) (Ioi 0) := by
  refine (integrableOn_abs_log_mul_inv_one_add_sq.const_mul 2).mono'
    ((Real.measurable_log.mul (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 + t ^ 2)⁻¹)]
  linarith

/-- On the positive axis: `∫₀^∞ log s · 2a/(s² + a²) ds = π log a`. -/
private lemma integral_log_poisson_ofReal {a : ℝ} (ha : 0 < a) :
    ∫ s in Ioi (0 : ℝ), (Real.log s : ℂ) * (2 * (a : ℂ) / ((s : ℂ) ^ 2 + (a : ℂ) ^ 2)) =
      π * Complex.log a := by
  have h := integral_comp_mul_left_Ioi
    (fun s : ℝ => (Real.log s : ℂ) * (2 * (a : ℂ) / ((s : ℂ) ^ 2 + (a : ℂ) ^ 2))) 0 ha
  rw [mul_zero] at h
  have h2 : ∫ s in Ioi (0 : ℝ),
      (Real.log s : ℂ) * (2 * (a : ℂ) / ((s : ℂ) ^ 2 + (a : ℂ) ^ 2)) =
      (a : ℂ) * ∫ t in Ioi (0 : ℝ), (Real.log (a * t) : ℂ) *
        (2 * (a : ℂ) / (((a * t : ℝ) : ℂ) ^ 2 + (a : ℂ) ^ 2)) := by
    rw [h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne',
      Complex.ofReal_one, one_mul]
  rw [h2]
  have h3 : ∀ t ∈ Ioi (0 : ℝ), (a : ℂ) * ((Real.log (a * t) : ℂ) *
      (2 * (a : ℂ) / (((a * t : ℝ) : ℂ) ^ 2 + (a : ℂ) ^ 2))) =
      ((Real.log a * (2 * (1 + t ^ 2)⁻¹) + Real.log t * (2 * (1 + t ^ 2)⁻¹) : ℝ) : ℂ) := by
    intro t (ht : 0 < t)
    rw [Real.log_mul ha.ne' ht.ne', sq_add_sq_scale]
    have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    have h1 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (1 : ℝ) + t ^ 2 ≠ 0)
    push_cast
    field_simp
  have hint1 : IntegrableOn (fun t : ℝ => 2 * (1 + t ^ 2)⁻¹) (Ioi 0) :=
    (integrable_inv_one_add_sq.const_mul 2).integrableOn
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi h3, integral_complex_ofReal,
    integral_add (hint1.const_mul _) integrableOn_log_mul_two_inv_one_add_sq,
    integral_const_mul, integral_log_mul_two_inv_one_add_sq, integral_const_mul,
    integral_Ioi_inv_one_add_sq, Real.arctan_zero, ← Complex.ofReal_log ha.le]
  push_cast
  ring

/-- `∫₀^∞ 2ζ/(s² + ζ²) ds = π` for `Re ζ > 0`. -/
theorem integral_Ioi_poisson (ζ : ℂ) (hζ : 0 < ζ.re) :
    ∫ s in Set.Ioi (0 : ℝ), 2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2) = (π : ℂ) := by
  have hm : AEStronglyMeasurable (fun _ : ℝ => (1 : ℂ)) (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_const
  have hi : Integrable (fun s : ℝ => ‖(1 : ℂ)‖ * (1 + s ^ 2)⁻¹) (volume.restrict (Ioi 0)) := by
    simp only [norm_one, one_mul]
    exact integrable_inv_one_add_sq.integrableOn
  have hd := differentiableOn_integral_poisson hm hi
  simp only [one_mul] at hd
  exact eq_of_eq_on_pos hd (differentiableOn_const _)
    (fun a ha => integral_poisson_ofReal ha) ζ hζ

/-- `|log s|/(1 + s²)` hypotheses for `h(s) = log s`. -/
private lemma log_poisson_hyps :
    AEStronglyMeasurable (fun s : ℝ => (Real.log s : ℂ)) (volume.restrict (Ioi 0)) ∧
    Integrable (fun s : ℝ => ‖(Real.log s : ℂ)‖ * (1 + s ^ 2)⁻¹) (volume.restrict (Ioi 0)) := by
  refine ⟨(Complex.measurable_ofReal.comp Real.measurable_log).aestronglyMeasurable, ?_⟩
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact integrableOn_abs_log_mul_inv_one_add_sq

/-- `∫₀^∞ log s · 2ζ/(s² + ζ²) ds = π log ζ` for `Re ζ > 0`, principal logarithm. -/
theorem integral_Ioi_log_poisson (ζ : ℂ) (hζ : 0 < ζ.re) :
    ∫ s in Set.Ioi (0 : ℝ), (Real.log s : ℂ) * (2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2)) =
      π * Complex.log ζ := by
  have hd := differentiableOn_integral_poisson log_poisson_hyps.1 log_poisson_hyps.2
  have hlog : DifferentiableOn ℂ (fun ζ : ℂ => (π : ℂ) * Complex.log ζ) {ζ : ℂ | 0 < ζ.re} :=
    fun w (hw : 0 < w.re) => ((Complex.differentiableAt_log
      (Complex.mem_slitPlane_iff.2 (Or.inl hw))).const_mul _).differentiableWithinAt
  exact eq_of_eq_on_pos hd hlog (fun a ha => integral_log_poisson_ofReal ha) ζ hζ

/-! ### The remainder `R = 2π²ρ − log(16/|s|)` near the origin -/

/-- `log y ≤ 2√y` for `y > 0`. -/
private lemma log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * √y := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy)
  rw [Real.log_sqrt hy.le] at h
  linarith

/-- `−log r ≤ 2/√r` for `r > 0`. -/
private lemma neg_log_le_two_div_sqrt {r : ℝ} (hr : 0 < r) : -Real.log r ≤ 2 * (√r)⁻¹ := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 (Real.sqrt_pos.2 hr))
  rw [Real.log_inv, Real.log_sqrt hr.le] at h
  linarith

/-- `√(4/s) · √s = 2`, so `log(4/s) · √s ≤ 4` for `s > 0`. -/
private lemma log_four_div_mul_sqrt_le {s : ℝ} (hs : 0 < s) : Real.log (4 / s) * √s ≤ 4 := by
  have h := log_le_two_sqrt (by positivity : 0 < 4 / s)
  have hq : 0 < √s := Real.sqrt_pos.2 hs
  have e : √(4 / s) * √s = 2 := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hs.ne']
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  nlinarith

/-- `R(0) = 0` (both terms vanish by the conventions `ρ(0) = 0`, `log 0 = 0`). -/
private lemma dosRemainder_zero : dosRemainder 0 = 0 := by
  simp [dosRemainder, dos]

/-- `|R(s)| ≤ 6C s√s` and `|R′(s)| ≤ 6C√s` on `0 < s ≤ 2`, from the bounds
`|R| ≤ Cs²(1 + log(4/s))`, `|R′| ≤ Cs(1 + log(4/s))`. -/
private lemma dosRemainder_bounds {C : ℝ} (hC : 0 < C)
    (hR : ∀ s : ℝ, 0 < |s| → |s| ≤ 2 → DifferentiableAt ℝ dosRemainder s ∧
      |dosRemainder s| ≤ C * s ^ 2 * (1 + Real.log (4 / |s|)) ∧
      |deriv dosRemainder s| ≤ C * |s| * (1 + Real.log (4 / |s|)))
    {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2) :
    DifferentiableAt ℝ dosRemainder s ∧ |dosRemainder s| ≤ 6 * C * (s * √s) ∧
      |deriv dosRemainder s| ≤ 6 * C * √s := by
  obtain ⟨hd, h1, h2⟩ := hR s (by rwa [abs_of_pos hs0]) (by rwa [abs_of_pos hs0])
  rw [abs_of_pos hs0] at h1 h2
  have hl := log_four_div_mul_sqrt_le hs0
  have hq : 0 < √s := Real.sqrt_pos.2 hs0
  have hss : √s * √s = s := Real.mul_self_sqrt hs0.le
  have hq2 : √s ≤ 2 := by nlinarith
  set L := Real.log (4 / s)
  refine ⟨hd, h1.trans ?_, h2.trans ?_⟩
  · have e1 : s ^ 2 * L = (s * √s) * (L * √s) := by
      rw [show (s * √s) * (L * √s) = s * L * (√s * √s) by ring, hss]
      ring
    have e2 : s ^ 2 ≤ 2 * (s * √s) := by
      calc s ^ 2 = (s * √s) * √s := by rw [mul_assoc, hss]; ring
        _ ≤ (s * √s) * 2 := mul_le_mul_of_nonneg_left hq2 (by positivity)
        _ = 2 * (s * √s) := by ring
    have e3 : (s * √s) * (L * √s) ≤ (s * √s) * 4 :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    nlinarith
  · have e1 : s * L = √s * (L * √s) := by
      rw [show √s * (L * √s) = L * (√s * √s) by ring, hss]
      ring
    have e2 : s ≤ 2 * √s := by
      calc s = √s * √s := hss.symm
        _ ≤ 2 * √s := mul_le_mul_of_nonneg_right hq2 hq.le
    have e3 : √s * (L * √s) ≤ √s * 4 := mul_le_mul_of_nonneg_left hl hq.le
    nlinarith

/-- `|R(s)| ≤ 6C s√s` on `0 ≤ s ≤ 2`, including `s = 0`. -/
private lemma abs_dosRemainder_le {C : ℝ}
    (hb : ∀ s : ℝ, 0 < s → s ≤ 2 → DifferentiableAt ℝ dosRemainder s ∧
      |dosRemainder s| ≤ 6 * C * (s * √s) ∧ |deriv dosRemainder s| ≤ 6 * C * √s)
    {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) : |dosRemainder s| ≤ 6 * C * (s * √s) := by
  rcases hs0.eq_or_lt with rfl | hs
  · simp [dosRemainder_zero]
  · exact (hb s hs hs2).2.1

/-- `R` is continuous on `[0, 2]`. -/
private lemma continuousOn_dosRemainder {C : ℝ} (hC : 0 < C)
    (hb : ∀ s : ℝ, 0 < s → s ≤ 2 → DifferentiableAt ℝ dosRemainder s ∧
      |dosRemainder s| ≤ 6 * C * (s * √s) ∧ |deriv dosRemainder s| ≤ 6 * C * √s) :
    ContinuousOn dosRemainder (Icc 0 2) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (12 * C), div_pos hε (by linarith), fun {s} hs hds => ?_⟩
    rw [dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1] at hds
    rw [dist_eq_norm, dosRemainder_zero, sub_zero, Real.norm_eq_abs]
    have h := abs_dosRemainder_le hb hs.1 hs.2
    have hq2 : √s ≤ 2 := by nlinarith [Real.sq_sqrt hs.1, Real.sqrt_nonneg s, hs.2]
    have : 6 * C * (s * √s) ≤ 12 * C * s := by
      nlinarith [mul_le_mul_of_nonneg_left hq2 (mul_nonneg (by linarith : 0 ≤ 6 * C) hs.1)]
    have : 12 * C * s < ε := by
      rw [lt_div_iff₀ (by linarith)] at hds
      linarith
    linarith
  · exact (hb t ht0 ht.2).1.continuousAt.continuousWithinAt

/-- `|R(s) − R(c)| ≤ 6C√a |s − c|` for `s, c ∈ [0, a]`, `a ≤ 2` (mean value theorem). -/
private lemma dosRemainder_lip {C a : ℝ}
    (hb : ∀ s : ℝ, 0 < s → s ≤ 2 → DifferentiableAt ℝ dosRemainder s ∧
      |dosRemainder s| ≤ 6 * C * (s * √s) ∧ |deriv dosRemainder s| ≤ 6 * C * √s)
    (hcont : ContinuousOn dosRemainder (Icc 0 2)) (ha2 : a ≤ 2) {s c : ℝ}
    (hs : s ∈ Icc 0 a) (hc : c ∈ Icc 0 a) :
    |dosRemainder s - dosRemainder c| ≤ 6 * C * √a * |s - c| := by
  wlog hcs : c ≤ s generalizing s c
  · rw [abs_sub_comm, abs_sub_comm s c]
    exact this hc hs (le_of_not_ge hcs)
  rcases hcs.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨ξ, hξ, hder⟩ := exists_deriv_eq_slope dosRemainder hlt
    (hcont.mono (Icc_subset_Icc hc.1 (hs.2.trans ha2)))
    (fun x hx => (hb x (hc.1.trans_lt hx.1)
      ((hx.2.trans_le hs.2).le.trans ha2)).1.differentiableWithinAt)
  have hξb := (hb ξ (hc.1.trans_lt hξ.1) ((hξ.2.trans_le hs.2).le.trans ha2)).2.2
  rw [hder, abs_div, abs_of_pos (sub_pos.2 hlt), div_le_iff₀ (sub_pos.2 hlt)] at hξb
  rw [abs_of_pos (sub_pos.2 hlt)]
  have hξa : √ξ ≤ √a := Real.sqrt_le_sqrt (hξ.2.trans_le hs.2).le
  have hC : 0 ≤ 6 * C * √ξ := (abs_nonneg _).trans
    ((hb ξ (hc.1.trans_lt hξ.1) ((hξ.2.trans_le hs.2).le.trans ha2)).2.2)
  have hC' : 0 ≤ C := by
    rcases (Real.sqrt_nonneg ξ).eq_or_lt with h0 | h0
    · have := Real.sqrt_eq_zero'.1 h0.symm
      linarith [hc.1.trans_lt hξ.1]
    · nlinarith
  calc |dosRemainder s - dosRemainder c| ≤ 6 * C * √ξ * (s - c) := hξb
    _ ≤ 6 * C * √a * (s - c) := by gcongr

/-- `ρ` is integrable on `[−4, 4]`: its integral is `∫_p 1 = 1`. -/
private lemma intervalIntegrable_dos :
    IntervalIntegrable (fun s => (dos s : ℂ)) volume (-4) 4 := by
  have h := torusAvg_comp_symbol (fun _ => (1 : ℂ)) continuous_const
  have h1 : torusAvg (fun _ : ℝ × ℝ => (1 : ℂ)) = 1 := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [torusAvg, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast
    field_simp
  by_contra hni
  have h0 : ∫ s in (-4 : ℝ)..4, (dos s : ℂ) * 1 = 0 :=
    intervalIntegral.integral_undef (by simpa using hni)
  rw [← h, h1] at h0
  exact one_ne_zero h0

/-- `ρ` is integrable on `[0, 4]` (real-valued form). -/
private lemma intervalIntegrable_dos_real : IntervalIntegrable dos volume 0 4 := by
  have h : IntervalIntegrable (fun s => (dos s : ℂ)) volume 0 4 :=
    intervalIntegrable_dos.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  exact ⟨by simpa using h.1.re, by simp⟩

/-- `log(16/|s|)` is integrable on `[0, 4]`. -/
private lemma intervalIntegrable_log_sixteen :
    IntervalIntegrable (fun s : ℝ => Real.log (16 / |s|)) volume 0 4 := by
  have h : IntervalIntegrable (fun s : ℝ => Real.log 16 - Real.log s) volume 0 4 :=
    intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log'
  refine h.congr fun s hs => ?_
  rw [uIoc_of_le (by norm_num)] at hs
  rw [abs_of_pos hs.1, Real.log_div (by norm_num) hs.1.ne']

/-- `R` is integrable on `[0, 4]`. -/
private lemma intervalIntegrable_dosRemainder : IntervalIntegrable dosRemainder volume 0 4 :=
  (intervalIntegrable_dos_real.const_mul (2 * π ^ 2)).sub intervalIntegrable_log_sixteen

/-- `|R(s)|/s²` is integrable on `[0, 4]`. -/
private lemma intervalIntegrable_abs_dosRemainder_div_sq {C : ℝ} (hC : 0 < C)
    (hb : ∀ s : ℝ, 0 < s → s ≤ 2 → DifferentiableAt ℝ dosRemainder s ∧
      |dosRemainder s| ≤ 6 * C * (s * √s) ∧ |deriv dosRemainder s| ≤ 6 * C * √s) :
    IntervalIntegrable (fun s => |dosRemainder s| / s ^ 2) volume 0 4 := by
  have hdom : IntervalIntegrable (fun s : ℝ => 6 * C * s ^ (-1 / 2 : ℝ) + |dosRemainder s|)
      volume 0 4 :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _).add
      intervalIntegrable_dosRemainder.abs
  have hm : AEStronglyMeasurable (fun s => |dosRemainder s| / s ^ 2)
      (volume.restrict (Set.uIoc 0 4)) := by
    rw [uIoc_of_le (by norm_num)]
    have h1 := intervalIntegrable_dosRemainder.1.aestronglyMeasurable.norm.mul
      (by fun_prop : Measurable fun s : ℝ => (s ^ 2)⁻¹).aestronglyMeasurable
    refine h1.congr (ae_of_all _ fun s => ?_)
    simp [div_eq_mul_inv]
  refine hdom.mono_fun' hm ?_
  · rw [uIoc_of_le (by norm_num)]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_)
    dsimp only
    have hs0 : 0 < s := hs.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases le_or_gt s 2 with hs2 | hs2
    · have h := (hb s hs0 hs2).2.1
      have hq : 0 < √s := Real.sqrt_pos.2 hs0
      have hss : √s * √s = s := Real.mul_self_sqrt hs0.le
      have hr : s ^ (-1 / 2 : ℝ) = (√s)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs0.le]
        norm_num
      rw [hr]
      have : |dosRemainder s| / s ^ 2 ≤ 6 * C * (√s)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        calc |dosRemainder s| ≤ 6 * C * (s * √s) := h
          _ = 6 * C * (√s)⁻¹ * s ^ 2 := by
            rw [show 6 * C * (√s)⁻¹ * s ^ 2 = 6 * C * (s * (s / √s)) by ring, Real.div_sqrt]
      linarith [abs_nonneg (dosRemainder s)]
    · have : |dosRemainder s| / s ^ 2 ≤ |dosRemainder s| :=
        div_le_self (abs_nonneg _) (by nlinarith)
      have : 0 ≤ 6 * C * s ^ (-1 / 2 : ℝ) :=
        mul_nonneg (by linarith) (Real.rpow_nonneg hs0.le _)
      linarith

/-! ### The kernel `(s − z)⁻¹ − (s + z)⁻¹` -/

/-- `s − z ≠ 0` for real `s` and `Im z > 0`. -/
private lemma ofReal_sub_ne {z : ℂ} (hz : 0 < z.im) (s : ℝ) : (s : ℂ) - z ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

/-- `s + z ≠ 0` for real `s` and `Im z > 0`. -/
private lemma ofReal_add_ne {z : ℂ} (hz : 0 < z.im) (s : ℝ) : (s : ℂ) + z ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

/-- `(s − z)⁻¹ − (s + z)⁻¹ = 2z/((s − z)(s + z))`. -/
private lemma kernel_eq {z : ℂ} (hz : 0 < z.im) (s : ℝ) :
    ((s : ℂ) - z)⁻¹ - ((s : ℂ) + z)⁻¹ = 2 * z / (((s : ℂ) - z) * ((s : ℂ) + z)) := by
  have h1 := ofReal_sub_ne hz s
  have h2 := ofReal_add_ne hz s
  field_simp
  ring

/-- `(s − z)⁻¹ − (s + z)⁻¹ = i · 2ζ/(s² + ζ²)` with `ζ = −iz`. -/
private lemma kernel_eq_poisson {z : ℂ} (hz : 0 < z.im) (s : ℝ) :
    ((s : ℂ) - z)⁻¹ - ((s : ℂ) + z)⁻¹ = Complex.I *
      (2 * (-Complex.I * z) / ((s : ℂ) ^ 2 + (-Complex.I * z) ^ 2)) := by
  have e : (s : ℂ) ^ 2 + (-Complex.I * z) ^ 2 = ((s : ℂ) - z) * ((s : ℂ) + z) := by
    linear_combination z ^ 2 * Complex.I_sq
  rw [kernel_eq hz, e, ← mul_div_assoc]
  congr 1
  linear_combination (2 * z) * Complex.I_sq

/-- `|2z/((s − z)(s + z))| ≤ 8|z|/s²` for `s ≥ 2|z|`, `s > 0`. -/
private lemma norm_kernel_le_far {z : ℂ} (hz : 0 < z.im) {s : ℝ} (hs : 0 < s)
    (hsz : 2 * ‖z‖ ≤ s) : ‖2 * z / (((s : ℂ) - z) * ((s : ℂ) + z))‖ ≤ 8 * ‖z‖ / s ^ 2 := by
  rw [norm_div, norm_mul, norm_mul, Complex.norm_two]
  have e1 : s / 2 ≤ ‖(s : ℂ) - z‖ := by
    have := norm_sub_norm_le (s : ℂ) z
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at this
    linarith
  have e2 : s / 2 ≤ ‖(s : ℂ) + z‖ := by
    have := norm_sub_norm_le (s : ℂ) (-z)
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at this
    linarith
  have hp : 0 < ‖(s : ℂ) - z‖ * ‖(s : ℂ) + z‖ :=
    mul_pos (norm_pos_iff.2 (ofReal_sub_ne hz s)) (norm_pos_iff.2 (ofReal_add_ne hz s))
  rw [div_le_div_iff₀ hp (by positivity)]
  have := mul_le_mul_of_nonneg_left (mul_le_mul e1 e2 (by positivity) (norm_nonneg _))
    (norm_nonneg z)
  nlinarith

/-- `|s − |Re z|| · |2z/((s − z)(s + z))| ≤ 2` for `s ≥ 0`, `Im z > 0`. -/
private lemma abs_sub_mul_norm_kernel_le {z : ℂ} (hz : 0 < z.im) {s : ℝ} (hs : 0 ≤ s) :
    |s - (|z.re|)| * ‖2 * z / (((s : ℂ) - z) * ((s : ℂ) + z))‖ ≤ 2 := by
  rw [norm_div, norm_mul, norm_mul, Complex.norm_two]
  have hm := norm_pos_iff.2 (ofReal_sub_ne hz s)
  have hp := norm_pos_iff.2 (ofReal_add_ne hz s)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  suffices h : |s - (|z.re|)| * ‖z‖ ≤ ‖(s : ℂ) - z‖ * ‖(s : ℂ) + z‖ by linarith
  have hsq : ∀ w : ℂ, ‖w‖ = √(w.re ^ 2 + w.im ^ 2) := fun w => by
    rw [Complex.norm_def, Complex.normSq_apply]
    ring_nf
  rcases le_or_gt 0 z.re with hx | hx
  · rw [abs_of_nonneg hx]
    have e1 : |s - z.re| ≤ ‖(s : ℂ) - z‖ := by
      simpa using Complex.abs_re_le_norm ((s : ℂ) - z)
    have e2 : ‖z‖ ≤ ‖(s : ℂ) + z‖ := by
      rw [hsq, hsq]
      apply Real.sqrt_le_sqrt
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
      nlinarith
    exact mul_le_mul e1 e2 (norm_nonneg _) (norm_nonneg _)
  · rw [abs_of_neg hx]
    have e1 : |s - -z.re| ≤ ‖(s : ℂ) + z‖ := by
      simpa [sub_neg_eq_add] using Complex.abs_re_le_norm ((s : ℂ) + z)
    have e2 : ‖z‖ ≤ ‖(s : ℂ) - z‖ := by
      rw [hsq, hsq]
      apply Real.sqrt_le_sqrt
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
        neg_sq]
      nlinarith
    calc |s - -z.re| * ‖z‖ ≤ ‖(s : ℂ) + z‖ * ‖(s : ℂ) - z‖ :=
          mul_le_mul e1 e2 (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring

/-- `‖log w‖ ≤ π + 4 + 2/√t` when `0 < t ≤ ‖w‖ ≤ 3`. -/
private lemma norm_log_le {w : ℂ} {t : ℝ} (ht : 0 < t) (h1 : t ≤ ‖w‖) (h3 : ‖w‖ ≤ 3) :
    ‖Complex.log w‖ ≤ π + 4 + 2 * (√t)⁻¹ := by
  have hw : 0 < ‖w‖ := ht.trans_le h1
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  have harg := Complex.abs_arg_le_pi w
  have hup : Real.log ‖w‖ ≤ 4 := by
    have := log_le_two_sqrt hw
    have : √‖w‖ ≤ 2 := by nlinarith [Real.sq_sqrt hw.le, Real.sqrt_nonneg ‖w‖]
    linarith
  have hlow : -Real.log ‖w‖ ≤ 2 * (√t)⁻¹ := by
    refine (neg_log_le_two_div_sqrt hw).trans ?_
    gcongr
  have hpos : 0 ≤ 2 * (√t)⁻¹ := by positivity
  have : |Real.log ‖w‖| ≤ 4 + 2 * (√t)⁻¹ := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-! ### The continuum expansion -/

/-- The remainder part: `|∫₀⁴ R(s) · 2z/((s − z)(s + z)) ds| ≤ C₁|z|` for `Im z > 0`,
`|z| ≤ 1`; `R` is paired on `s ≥ 2|z|` and its value at `|Re z|` is subtracted on `s ≤ 2|z|`, as in
the proof of Lemma 2 [fr:root]. -/
private lemma remainder_part : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ 1 →
    ‖∫ s in (0 : ℝ)..4, (dosRemainder s : ℂ) * (2 * z / (((s : ℂ) - z) * ((s : ℂ) + z)))‖ ≤
      C₁ * ‖z‖ := by
  obtain ⟨C, hC, hR⟩ := dosRemainder_le
  have hb : ∀ s : ℝ, 0 < s → s ≤ 2 → DifferentiableAt ℝ dosRemainder s ∧
      |dosRemainder s| ≤ 6 * C * (s * √s) ∧ |deriv dosRemainder s| ≤ 6 * C * √s :=
    fun s hs0 hs2 => dosRemainder_bounds hC hR hs0 hs2
  have hcont := continuousOn_dosRemainder hC hb
  have hBint := intervalIntegrable_abs_dosRemainder_div_sq hC hb
  set B := ∫ s in (0 : ℝ)..4, |dosRemainder s| / s ^ 2 with hB_def
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg (by norm_num) fun s _ => by positivity
  refine ⟨8 * B + 96 * C + 6 * C * (4 * π + 16),
    by nlinarith [mul_pos hC Real.pi_pos], fun z hz hz1 => ?_⟩
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  set t := ‖z‖ with ht_def
  have ht : 0 < t := norm_pos_iff.2 hz0
  set a := 2 * t with ha_def
  have ha2 : a ≤ 2 := by linarith
  have ha0 : 0 < a := by linarith
  set c := |z.re| with hc_def
  have hct : c ≤ t := Complex.abs_re_le_norm z
  have hc0 : 0 ≤ c := abs_nonneg _
  rw [intervalIntegral.integral_congr (g := fun s : ℝ => (dosRemainder s : ℂ) *
    (((s : ℂ) - z)⁻¹ - ((s : ℂ) + z)⁻¹)) fun s _ => by dsimp only; rw [kernel_eq hz]]
  set K : ℝ → ℂ := fun s => ((s : ℂ) - z)⁻¹ - ((s : ℂ) + z)⁻¹ with hK_def
  have hKc : Continuous K :=
    ((by fun_prop : Continuous fun s : ℝ => (s : ℂ) - z).inv₀ (ofReal_sub_ne hz)).sub
      ((by fun_prop : Continuous fun s : ℝ => (s : ℂ) + z).inv₀ (ofReal_add_ne hz))
  have hRc : IntervalIntegrable (fun s => (dosRemainder s : ℂ)) volume 0 4 :=
    ⟨intervalIntegrable_dosRemainder.1.ofReal, intervalIntegrable_dosRemainder.2.ofReal⟩
  have hRK : IntervalIntegrable (fun s => (dosRemainder s : ℂ) * K s) volume 0 4 :=
    hRc.mul_continuousOn hKc.continuousOn
  have hsub : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 4 →
      IntervalIntegrable (fun s => (dosRemainder s : ℂ) * K s) volume u v := fun hu huv hv =>
    hRK.mono_set (by
      rw [uIcc_of_le huv, uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc hu hv)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hsub le_rfl ha0.le (by linarith))
    (hsub ha0.le (by linarith) le_rfl)]
  -- the part `s ≥ 2|z|`
  have hfar : ‖∫ s in a..4, (dosRemainder s : ℂ) * K s‖ ≤ 8 * t * B := by
    have hg : IntervalIntegrable (fun s => 8 * t * (|dosRemainder s| / s ^ 2)) volume 0 4 :=
      hBint.const_mul _
    calc ‖∫ s in a..4, (dosRemainder s : ℂ) * K s‖ ≤
          ∫ s in a..4, 8 * t * (|dosRemainder s| / s ^ 2) := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
            (ae_of_all _ fun s hs => ?_) (hg.mono_set ?_)
          · have hs0 : 0 < s := ha0.trans hs.1
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hk := norm_kernel_le_far hz hs0 hs.1.le
            rw [← kernel_eq hz] at hk
            calc |dosRemainder s| * ‖K s‖ ≤ |dosRemainder s| * (8 * t / s ^ 2) :=
                  mul_le_mul_of_nonneg_left hk (abs_nonneg _)
              _ = 8 * t * (|dosRemainder s| / s ^ 2) := by ring
          · rw [uIcc_of_le (by linarith), uIcc_of_le (by norm_num)]
            exact Icc_subset_Icc ha0.le le_rfl
      _ ≤ ∫ s in (0 : ℝ)..4, 8 * t * (|dosRemainder s| / s ^ 2) :=
          intervalIntegral.integral_mono_interval ha0.le (by linarith) le_rfl
            (ae_of_all _ fun s => mul_nonneg (by linarith) (by positivity)) hg
      _ = 8 * t * B := intervalIntegral.integral_const_mul _ _
  -- the part `0 ≤ s ≤ 2|z|`: subtract `R(|Re z|)`
  have hnear1 : ∀ s ∈ Icc 0 a,
      ‖((dosRemainder s - dosRemainder c : ℝ) : ℂ) * K s‖ ≤ 12 * C * √a := by
    intro s hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := dosRemainder_lip hb hcont ha2 hs ⟨hc0, hct.trans (by linarith)⟩
    have h2 := abs_sub_mul_norm_kernel_le hz hs.1
    rw [← kernel_eq hz] at h2
    have h6 : 0 ≤ 6 * C * √a := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    calc |dosRemainder s - dosRemainder c| * ‖K s‖ ≤ 6 * C * √a * |s - c| * ‖K s‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = 6 * C * √a * (|s - c| * ‖K s‖) := by ring
      _ ≤ 6 * C * √a * 2 := mul_le_mul_of_nonneg_left h2 h6
      _ = 12 * C * √a := by ring
  have hKi : IntervalIntegrable K volume 0 a := hKc.intervalIntegrable _ _
  have hD : IntervalIntegrable (fun s => ((dosRemainder s - dosRemainder c : ℝ) : ℂ) * K s)
      volume 0 a := by
    have := (hsub le_rfl ha0.le (by linarith)).sub (hKi.const_mul (dosRemainder c : ℂ))
    refine this.congr fun s _ => ?_
    push_cast
    ring
  have hsplit : ∫ s in (0 : ℝ)..a, (dosRemainder s : ℂ) * K s =
      (∫ s in (0 : ℝ)..a, ((dosRemainder s - dosRemainder c : ℝ) : ℂ) * K s) +
        (dosRemainder c : ℂ) * ∫ s in (0 : ℝ)..a, K s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hD
      (hKi.const_mul _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    push_cast
    ring
  have hΛ : ∀ x : ℝ, HasDerivAt
      (fun s : ℝ => Complex.log ((s : ℂ) - z) - Complex.log ((s : ℂ) + z)) (K x) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) - z) 1 x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).sub_const z
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) + z) 1 x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).add_const z
    have := (h1.clog_real (Complex.mem_slitPlane_iff.2 (Or.inr (by simp [hz.ne'])))).sub
      (h2.clog_real (Complex.mem_slitPlane_iff.2 (Or.inr (by simp [hz.ne']))))
    rw [show (fun s : ℝ => Complex.log ((s : ℂ) - z) - Complex.log ((s : ℂ) + z)) =
      (fun s : ℝ => Complex.log ((s : ℂ) - z)) - (fun s : ℝ => Complex.log ((s : ℂ) + z))
      from rfl]
    convert this using 1
    simp [hK_def]
  have hFTC : ∫ s in (0 : ℝ)..a, K s =
      (Complex.log ((a : ℂ) - z) - Complex.log ((a : ℂ) + z)) -
        (Complex.log (((0 : ℝ) : ℂ) - z) - Complex.log (((0 : ℝ) : ℂ) + z)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hΛ x) hKi
  have hlogs : ‖(Complex.log ((a : ℂ) - z) - Complex.log ((a : ℂ) + z)) -
      (Complex.log (((0 : ℝ) : ℂ) - z) - Complex.log (((0 : ℝ) : ℂ) + z))‖ ≤
      4 * (π + 4 + 2 * (√t)⁻¹) := by
    have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    have n1a := norm_sub_norm_le (a : ℂ) z
    have n1b := norm_sub_le (a : ℂ) z
    have n2a := norm_sub_norm_le (a : ℂ) (-z)
    have n2b := norm_add_le (a : ℂ) z
    rw [sub_neg_eq_add, norm_neg] at n2a
    have l1 := norm_log_le ht (by linarith : t ≤ ‖(a : ℂ) - z‖) (by linarith)
    have l2 := norm_log_le ht (by linarith : t ≤ ‖(a : ℂ) + z‖) (by linarith)
    have n3 : ‖((0 : ℝ) : ℂ) - z‖ = t := by simp [ht_def]
    have n4 : ‖((0 : ℝ) : ℂ) + z‖ = t := by simp [ht_def]
    have l3 := norm_log_le ht n3.ge (by linarith)
    have l4 := norm_log_le ht n4.ge (by linarith)
    calc _ ≤ ‖Complex.log ((a : ℂ) - z) - Complex.log ((a : ℂ) + z)‖ +
          ‖Complex.log (((0 : ℝ) : ℂ) - z) - Complex.log (((0 : ℝ) : ℂ) + z)‖ :=
          norm_sub_le _ _
      _ ≤ (‖Complex.log ((a : ℂ) - z)‖ + ‖Complex.log ((a : ℂ) + z)‖) +
          (‖Complex.log (((0 : ℝ) : ℂ) - z)‖ + ‖Complex.log (((0 : ℝ) : ℂ) + z)‖) :=
          add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ 4 * (π + 4 + 2 * (√t)⁻¹) := by linarith
  have hq : 0 < √t := Real.sqrt_pos.2 ht
  have htt : √t * √t = t := Real.mul_self_sqrt ht.le
  have hq1 : √t ≤ 1 := by nlinarith
  have hnear : ‖∫ s in (0 : ℝ)..a, (dosRemainder s : ℂ) * K s‖ ≤
      48 * C * t + (6 * C * (4 * π + 16) + 48 * C) * t := by
    rw [hsplit, hFTC]
    have hA : ‖∫ s in (0 : ℝ)..a, ((dosRemainder s - dosRemainder c : ℝ) : ℂ) * K s‖ ≤
        48 * C * t := by
      calc _ ≤ ∫ s in (0 : ℝ)..a, 12 * C * √a :=
            intervalIntegral.norm_integral_le_of_norm_le ha0.le
              (ae_of_all _ fun s hs => hnear1 s ⟨hs.1.le, hs.2⟩) intervalIntegrable_const
        _ = a * (12 * C * √a) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        _ ≤ 48 * C * t := by
            have : √a ≤ 2 := by nlinarith [Real.sq_sqrt ha0.le, Real.sqrt_nonneg a]
            have : a * (12 * C * √a) ≤ a * (12 * C * 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by linarith)) ha0.le
            linarith
    have hBc : ‖(dosRemainder c : ℂ) *
        ((Complex.log ((a : ℂ) - z) - Complex.log ((a : ℂ) + z)) -
          (Complex.log (((0 : ℝ) : ℂ) - z) - Complex.log (((0 : ℝ) : ℂ) + z)))‖ ≤
        (6 * C * (4 * π + 16) + 48 * C) * t := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hRc := abs_dosRemainder_le hb hc0 (hct.trans (by linarith))
      have hcc : c * √c ≤ t * √t :=
        mul_le_mul hct (Real.sqrt_le_sqrt hct) (Real.sqrt_nonneg _) ht.le
      have hR' : |dosRemainder c| ≤ 6 * C * (t * √t) :=
        hRc.trans (mul_le_mul_of_nonneg_left hcc (by linarith))
      have hinv : √t * (√t)⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
      have hpi := Real.pi_pos
      calc |dosRemainder c| * ‖_‖ ≤ (6 * C * (t * √t)) * (4 * (π + 4 + 2 * (√t)⁻¹)) :=
            mul_le_mul hR' hlogs (norm_nonneg _) (by positivity)
        _ = 6 * C * (4 * π + 16) * (t * √t) + 48 * C * t := by
            linear_combination (48 * C * t) * hinv
        _ ≤ 6 * C * (4 * π + 16) * t + 48 * C * t := by
            have : t * √t ≤ t := by nlinarith
            have h0 : 0 ≤ 6 * C * (4 * π + 16) := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_left this h0]
        _ = (6 * C * (4 * π + 16) + 48 * C) * t := by ring
    exact (norm_add_le _ _).trans (by linarith)
  calc _ ≤ ‖∫ s in (0 : ℝ)..a, (dosRemainder s : ℂ) * K s‖ +
        ‖∫ s in a..4, (dosRemainder s : ℂ) * K s‖ := norm_add_le _ _
    _ ≤ (8 * B + 96 * C + 6 * C * (4 * π + 16)) * t := by nlinarith

/-- The tail `|∫₄^∞ log(16/s) · 2ζ/(s² + ζ²) ds| ≤ C₂|ζ|` for `|ζ| ≤ 1`. -/
private lemma tail_part : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
    ‖∫ s in Ioi (4 : ℝ), (Real.log (16 / |s|) : ℂ) * (2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2))‖ ≤
      C₂ * ‖ζ‖ := by
  have hint : IntegrableOn (fun s : ℝ => 8 * s ^ (-3 / 2 : ℝ)) (Ioi 4) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul 8
  refine ⟨∫ s in Ioi (4 : ℝ), 8 * s ^ (-3 / 2 : ℝ), setIntegral_nonneg measurableSet_Ioi
    fun s (hs : 4 < s) => mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _),
    fun ζ hζ => ?_⟩
  calc _ ≤ ∫ s in Ioi (4 : ℝ), ‖ζ‖ * (8 * s ^ (-3 / 2 : ℝ)) := by
        refine norm_integral_le_of_norm_le (hint.const_mul _)
          ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s (hs : 4 < s) => ?_))
        have hs0 : 0 < s := by linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
        -- `|log(16/s)| ≤ log s ≤ 2 s^{1/2}`
        have hl : |Real.log (16 / s)| ≤ 2 * s ^ (1 / 2 : ℝ) := by
          rw [Real.log_div (by norm_num) hs0.ne']
          have h16 : Real.log 16 ≤ 2 * Real.log s := by
            rw [← Real.log_rpow hs0, Real.rpow_two]
            exact Real.log_le_log (by norm_num) (by nlinarith)
          have h160 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
          have hls : Real.log s ≤ s ^ (1 / 2 : ℝ) / (1 / 2) :=
            Real.log_le_rpow_div hs0.le (by norm_num)
          rw [abs_le]
          constructor <;> linarith
        -- `|2ζ/(s² + ζ²)| ≤ 4|ζ|/s²`
        have hk : ‖2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2)‖ ≤ 4 * ‖ζ‖ * (s ^ 2)⁻¹ := by
          have hD : s ^ 2 / 2 ≤ ‖(s : ℂ) ^ 2 + ζ ^ 2‖ := by
            have h := norm_sub_le ((s : ℂ) ^ 2 + ζ ^ 2) (ζ ^ 2)
            rw [add_sub_cancel_right, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              sq_abs] at h
            have : ‖ζ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hζ
            nlinarith
          rw [norm_div, norm_mul, Complex.norm_two, div_le_iff₀ (by nlinarith)]
          calc 2 * ‖ζ‖ = 4 * ‖ζ‖ * (s ^ 2)⁻¹ * (s ^ 2 / 2) := by field_simp; ring
            _ ≤ 4 * ‖ζ‖ * (s ^ 2)⁻¹ * ‖(s : ℂ) ^ 2 + ζ ^ 2‖ :=
              mul_le_mul_of_nonneg_left hD (by positivity)
        have hpow : s ^ (-3 / 2 : ℝ) = s ^ (1 / 2 : ℝ) * (s ^ 2)⁻¹ := by
          rw [show (-3 / 2 : ℝ) = 1 / 2 - 2 by norm_num, Real.rpow_sub hs0, Real.rpow_two,
            div_eq_mul_inv]
        rw [hpow]
        calc |Real.log (16 / s)| * ‖2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2)‖ ≤
              (2 * s ^ (1 / 2 : ℝ)) * (4 * ‖ζ‖ * (s ^ 2)⁻¹) :=
              mul_le_mul hl hk (norm_nonneg _) (by positivity)
          _ = ‖ζ‖ * (8 * (s ^ (1 / 2 : ℝ) * (s ^ 2)⁻¹)) := by ring
    _ = (∫ s in Ioi (4 : ℝ), 8 * s ^ (-3 / 2 : ℝ)) * ‖ζ‖ := by
        rw [integral_const_mul, mul_comm]

/-- `ρ(−s) = ρ(s)`. -/
private lemma dos_neg (s : ℝ) : dos (-s) = dos s := by
  simp [dos, abs_neg]

/-- Folding `∫_{−4}^4 ρ(s)(s − z)⁻¹ ds` onto `[0, 4]` by evenness of `ρ`. -/
private lemma integral_dos_fold {z : ℂ} (hz : 0 < z.im) :
    ∫ s in (-4 : ℝ)..4, (dos s : ℂ) * ((s : ℂ) - z)⁻¹ =
      ∫ s in (0 : ℝ)..4, (dos s : ℂ) * (((s : ℂ) - z)⁻¹ - ((s : ℂ) + z)⁻¹) := by
  have hc1 : Continuous fun s : ℝ => ((s : ℂ) - z)⁻¹ :=
    (by fun_prop : Continuous fun s : ℝ => (s : ℂ) - z).inv₀ (ofReal_sub_ne hz)
  have hc2 : Continuous fun s : ℝ => ((s : ℂ) + z)⁻¹ :=
    (by fun_prop : Continuous fun s : ℝ => (s : ℂ) + z).inv₀ (ofReal_add_ne hz)
  have hg := intervalIntegrable_dos.mul_continuousOn hc1.continuousOn
  have hd04 : IntervalIntegrable (fun s => (dos s : ℂ)) volume 0 4 :=
    intervalIntegrable_dos.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  have hg1 : IntervalIntegrable (fun s => (dos s : ℂ) * ((s : ℂ) - z)⁻¹) volume (-4) 0 :=
    hg.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc le_rfl (by norm_num))
  have hg2 : IntervalIntegrable (fun s => (dos s : ℂ) * ((s : ℂ) - z)⁻¹) volume 0 4 :=
    hd04.mul_continuousOn hc1.continuousOn
  have hg3 : IntervalIntegrable (fun s => (dos s : ℂ) * ((s : ℂ) + z)⁻¹) volume 0 4 :=
    hd04.mul_continuousOn hc2.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals hg1 hg2]
  have hneg : ∫ s in (-4 : ℝ)..0, (dos s : ℂ) * ((s : ℂ) - z)⁻¹ =
      ∫ s in (0 : ℝ)..4, -((dos s : ℂ) * ((s : ℂ) + z)⁻¹) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 4)
      (fun s => (dos s : ℂ) * ((s : ℂ) - z)⁻¹)
    rw [neg_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [dos_neg]
    push_cast
    rw [show -(s : ℂ) - z = -((s : ℂ) + z) by ring, inv_neg, mul_neg]
  have hg3' : IntervalIntegrable (fun s => -((dos s : ℂ) * ((s : ℂ) + z)⁻¹)) volume 0 4 :=
    hg3.neg
  rw [hneg, ← intervalIntegral.integral_add hg3' hg2]
  refine intervalIntegral.integral_congr fun s _ => ?_
  ring

/-- `log(16/ζ) = log 16 − log ζ` for `Re ζ > 0`. -/
private lemma log_sixteen_div {ζ : ℂ} (hζ : 0 < ζ.re) :
    Complex.log (16 / ζ) = (Real.log 16 : ℂ) - Complex.log ζ := by
  have hζ0 : ζ ≠ 0 := fun h => by rw [h] at hζ; simp at hζ
  have harg : ζ.arg ≠ π := fun h => by
    rw [Complex.arg_eq_pi_iff] at h
    linarith [h.1]
  rw [div_eq_mul_inv, show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num,
    Complex.log_ofReal_mul (by norm_num) (inv_ne_zero hζ0), Complex.log_inv ζ harg]
  ring

/-- `2π²(F(z) − A(z)) = −iT(ζ) + ∫₀⁴ R(s) · 2z/((s − z)(s + z)) ds`, `ζ = −iz`, with the tail
`T(ζ) = ∫₄^∞ log(16/s) · 2ζ/(s² + ζ²) ds` (the logarithm integrated in symmetric pairs, as in the
proof of Lemma 2 [fr:root]). -/
private lemma two_pi_sq_mul_sub {z : ℂ} (hz : 0 < z.im) :
    (2 * (π : ℂ) ^ 2) * (freeTorusAvg z - logRoot z) =
      -(Complex.I * ∫ s in Ioi (4 : ℝ), (Real.log (16 / |s|) : ℂ) *
        (2 * (-Complex.I * z) / ((s : ℂ) ^ 2 + (-Complex.I * z) ^ 2))) +
      ∫ s in (0 : ℝ)..4, (dosRemainder s : ℂ) * (2 * z / (((s : ℂ) - z) * ((s : ℂ) + z))) := by
  rw [intervalIntegral.integral_congr (g := fun s : ℝ => (dosRemainder s : ℂ) *
    (((s : ℂ) - z)⁻¹ - ((s : ℂ) + z)⁻¹)) fun s _ => by dsimp only; rw [kernel_eq hz]]
  have hζ : 0 < (-Complex.I * z).re := by simpa using hz
  have hc1 : Continuous fun s : ℝ => ((s : ℂ) - z)⁻¹ :=
    (by fun_prop : Continuous fun s : ℝ => (s : ℂ) - z).inv₀ (ofReal_sub_ne hz)
  have hKc : Continuous fun s : ℝ => ((s : ℂ) - z)⁻¹ - ((s : ℂ) + z)⁻¹ :=
    hc1.sub ((by fun_prop : Continuous fun s : ℝ => (s : ℂ) + z).inv₀ (ofReal_add_ne hz))
  have hF : freeTorusAvg z = ∫ s in (-4 : ℝ)..4, (dos s : ℂ) * ((s : ℂ) - z)⁻¹ := by
    unfold freeTorusAvg
    exact torusAvg_comp_symbol _ hc1
  -- integrability on `[0, 4]`
  have hℓ : IntervalIntegrable (fun s => (Real.log (16 / |s|) : ℂ) *
      (((s : ℂ) - z)⁻¹ - ((s : ℂ) + z)⁻¹)) volume 0 4 :=
    IntervalIntegrable.mul_continuousOn
      ⟨intervalIntegrable_log_sixteen.1.ofReal, intervalIntegrable_log_sixteen.2.ofReal⟩
      hKc.continuousOn
  have hR : IntervalIntegrable (fun s => (dosRemainder s : ℂ) *
      (((s : ℂ) - z)⁻¹ - ((s : ℂ) + z)⁻¹)) volume 0 4 :=
    IntervalIntegrable.mul_continuousOn
      ⟨intervalIntegrable_dosRemainder.1.ofReal, intervalIntegrable_dosRemainder.2.ofReal⟩
      hKc.continuousOn
  -- split `2π²ρ = log(16/|s|) + R`
  have hsplit : (2 * (π : ℂ) ^ 2) * freeTorusAvg z =
      (∫ s in (0 : ℝ)..4, (Real.log (16 / |s|) : ℂ) * (((s : ℂ) - z)⁻¹ - ((s : ℂ) + z)⁻¹)) +
      ∫ s in (0 : ℝ)..4, (dosRemainder s : ℂ) * (((s : ℂ) - z)⁻¹ - ((s : ℂ) + z)⁻¹) := by
    rw [hF, integral_dos_fold hz, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hℓ hR]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [dosRemainder]
    push_cast
    ring
  -- the main part through the two Poisson integrals
  set ζ := -Complex.I * z with hζ_def
  have hpk : IntegrableOn (fun s : ℝ => 2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2)) (Ioi 0) := by
    have := integrableOn_mul_poisson (h := fun _ => (1 : ℂ)) aestronglyMeasurable_const
      (by simp only [norm_one, one_mul]; exact integrable_inv_one_add_sq.integrableOn) hζ
    simpa using this
  have hlpk : IntegrableOn (fun s : ℝ => (Real.log s : ℂ) * (2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2)))
      (Ioi 0) := integrableOn_mul_poisson log_poisson_hyps.1 log_poisson_hyps.2 hζ
  have hℓpk : IntegrableOn
      (fun s : ℝ => (Real.log (16 / |s|) : ℂ) * (2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2))) (Ioi 0) := by
    have h1 : IntegrableOn (fun s : ℝ => (Real.log 16 : ℂ) * (2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2)) -
        (Real.log s : ℂ) * (2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2))) (Ioi 0) :=
      (hpk.const_mul (Real.log 16 : ℂ)).sub hlpk
    refine h1.congr_fun (fun s (hs : 0 < s) => ?_) measurableSet_Ioi
    rw [abs_of_pos hs, Real.log_div (by norm_num) hs.ne']
    push_cast
    ring
  have hall : ∫ s in Ioi (0 : ℝ),
      (Real.log (16 / |s|) : ℂ) * (2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2)) =
      (Real.log 16 : ℂ) * π - π * Complex.log ζ := by
    rw [← integral_Ioi_log_poisson ζ hζ, ← integral_Ioi_poisson ζ hζ,
      ← integral_const_mul, ← integral_sub (hpk.const_mul _) hlpk]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
    rw [abs_of_pos hs, Real.log_div (by norm_num) hs.ne']
    push_cast
    ring
  have hmain : ∫ s in (0 : ℝ)..4,
      (Real.log (16 / |s|) : ℂ) * (((s : ℂ) - z)⁻¹ - ((s : ℂ) + z)⁻¹) =
      Complex.I * ((Real.log 16 : ℂ) * π - π * Complex.log ζ -
        ∫ s in Ioi (4 : ℝ), (Real.log (16 / |s|) : ℂ) * (2 * ζ / ((s : ℂ) ^ 2 + ζ ^ 2))) := by
    rw [← hall, ← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 4),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hℓpk.mono_set Ioc_subset_Ioi_self) (hℓpk.mono_set (Ioi_subset_Ioi (by norm_num))),
      add_sub_cancel_right, intervalIntegral.integral_of_le (by norm_num),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    rw [kernel_eq_poisson hz s]
    ring
  have hA : (2 * (π : ℂ) ^ 2) * logRoot z =
      Complex.I * π * ((Real.log 16 : ℂ) - Complex.log ζ) := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [logRoot, ← hζ_def, log_sixteen_div hζ]
    field_simp
  rw [mul_sub, hsplit, hmain, hA]
  ring

/-- Continuum expansion `|F(z) − A(z)| ≤ C₀|z|` on the upper half-disk `|z| ≤ r₀`. -/
theorem freeTorusAvg_sub_logRoot : ∃ r₀ C₀ : ℝ, 0 < r₀ ∧ 0 < C₀ ∧
    ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ r₀ → ‖freeTorusAvg z - logRoot z‖ ≤ C₀ * ‖z‖ := by
  obtain ⟨C₁, hC₁, hrem⟩ := remainder_part
  obtain ⟨C₂, hC₂, htail⟩ := tail_part
  have hpi : 0 < 2 * π ^ 2 := by positivity
  refine ⟨1, (C₁ + C₂ + 1) / (2 * π ^ 2), one_pos, div_pos (by linarith) hpi,
    fun z hz hz1 => ?_⟩
  have hζn : ‖-Complex.I * z‖ = ‖z‖ := by simp
  have hT := htail (-Complex.I * z) (by rw [hζn]; exact hz1)
  have hR := hrem z hz hz1
  have key := congrArg norm (two_pi_sq_mul_sub hz)
  rw [norm_mul, show ‖(2 * (π : ℂ) ^ 2)‖ = 2 * π ^ 2 by
    rw [show (2 * (π : ℂ) ^ 2) = ((2 * π ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpi]] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ hpi, mul_comm, key]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul, Complex.norm_I, one_mul, hζn] at *
  nlinarith [norm_nonneg z]

end Anderson2D.Fourier
