module

public import Anderson2D.PathWarm.Free
public import Anderson2D.Stage.StartTests
public import Anderson2D.Evol.LateSmooth
public import Anderson2D.Evol.LatePrimitive
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.Passive
public import Anderson2D.Evol.PassiveTools
public import Anderson2D.Evol.Smooth
public import Anderson2D.Evol.Inverse
public import Anderson2D.Evol.TypicalImproveSteps
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The free diagonal at the regular energies

The bound on `Im (A − z)⁻¹_{xx}` on the torus at the regular energies of §19.4, used for the
widths (19.5) [ts:width] of Proposition 15 [ts:clean].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial

noncomputable section

namespace Anderson2D.PathWarm

open Set
open scoped Real

/-! ### The density of states -/

/-- The density of states `ρ` of the symbol is nonnegative. -/
private lemma tsFreeDiag_dos_nonneg (s : ℝ) : 0 ≤ dos s := by
  unfold dos
  split_ifs with h
  · have hb1 : |s| / 4 ≤ 1 := by linarith [h.2]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hb1 fun t ht => ?_)
    have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
    positivity
  · exact le_rfl

/-- For `0 < b < 1` the product `√(1 − t²) √(1 − (b/t)²) t` does not vanish on `(b, 1)` and
`∫_b^1 dt/(√(1 − t²) √(1 − (b/t)²) t) ≤ π/(2b)`: insert `1 ≤ t/b` and integrate
`t/(√(1 − t²) √(t² − b²))`, whose integral over `(b, 1)` is `π/2`. -/
private lemma tsFreeDiag_kernel_le {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    (∀ t ∈ Ioo b 1, Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - (b / t) ^ 2) * t ≠ 0) ∧
      ∫ t in b..1, (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - (b / t) ^ 2) * t)⁻¹ ≤
        π / (2 * b) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · have ht0 : 0 < t := hb0.trans ht.1
    have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.2]
    have h2 : 0 < 1 - (b / t) ^ 2 := by
      have : b / t < 1 := (div_lt_one ht0).2 ht.1
      have : 0 ≤ b / t := by positivity
      nlinarith
    exact (mul_pos (mul_pos (Real.sqrt_pos.2 h1) (Real.sqrt_pos.2 h2)) ht0).ne'
  have hk : 0 < 1 - b ^ 2 := by nlinarith
  set g : ℝ → ℝ := fun t => t * (Real.sqrt (1 - t ^ 2) * Real.sqrt (t ^ 2 - b ^ 2))⁻¹ with hg
  set G : ℝ → ℝ := fun t => Real.arcsin ((2 * t ^ 2 - 1 - b ^ 2) / (1 - b ^ 2)) / 2 with hG
  have hGc : ContinuousOn G (Icc b 1) := by
    simp only [hG]; fun_prop
  have hderiv : ∀ t ∈ Ioo b 1, HasDerivAt G (g t) t := by
    intro t ht
    have ht0 : 0 < t := hb0.trans ht.1
    have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.2]
    have h2 : 0 < t ^ 2 - b ^ 2 := by nlinarith [ht.1]
    have hu1 : 1 - ((2 * t ^ 2 - 1 - b ^ 2) / (1 - b ^ 2)) ^ 2 =
        (2 / (1 - b ^ 2)) ^ 2 * ((1 - t ^ 2) * (t ^ 2 - b ^ 2)) := by
      field_simp
      ring
    have hupos : 0 < 1 - ((2 * t ^ 2 - 1 - b ^ 2) / (1 - b ^ 2)) ^ 2 := by
      rw [hu1]; positivity
    have hune1 : (2 * t ^ 2 - 1 - b ^ 2) / (1 - b ^ 2) ≠ -1 := by
      intro h; rw [h] at hupos; norm_num at hupos
    have hune2 : (2 * t ^ 2 - 1 - b ^ 2) / (1 - b ^ 2) ≠ 1 := by
      intro h; rw [h] at hupos; norm_num at hupos
    have hin : HasDerivAt (fun t => (2 * t ^ 2 - 1 - b ^ 2) / (1 - b ^ 2))
        (4 * t / (1 - b ^ 2)) t := by
      have := ((((hasDerivAt_pow 2 t).const_mul 2).sub_const 1).sub_const (b ^ 2)).div_const
        (1 - b ^ 2)
      convert this using 1
      push_cast
      ring
    have hsq : Real.sqrt (1 - ((2 * t ^ 2 - 1 - b ^ 2) / (1 - b ^ 2)) ^ 2) =
        2 / (1 - b ^ 2) * (Real.sqrt (1 - t ^ 2) * Real.sqrt (t ^ 2 - b ^ 2)) := by
      rw [hu1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul h1.le]
    have h := ((Real.hasDerivAt_arcsin hune1 hune2).comp t hin).div_const 2
    refine h.congr_deriv ?_
    have hr1 : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
    have hr2 : Real.sqrt (t ^ 2 - b ^ 2) ≠ 0 := (Real.sqrt_pos.2 h2).ne'
    rw [hsq]
    simp only [hg]
    field_simp
    ring
  have hg0 : ∀ t ∈ Ioo b 1, 0 ≤ g t := fun t ht => by
    have : 0 ≤ t := (hb0.trans ht.1).le
    simp only [hg]; positivity
  have hgi : IntervalIntegrable g volume b 1 := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := G) ?_ ?_ ?_
    · rwa [uIcc_of_le hb1.le]
    · rwa [min_eq_left hb1.le, max_eq_right hb1.le]
    · rwa [min_eq_left hb1.le, max_eq_right hb1.le]
  have hgint : ∫ t in b..1, g t = π / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb1.le hGc hderiv hgi]
    have e1 : (2 * (1 : ℝ) ^ 2 - 1 - b ^ 2) / (1 - b ^ 2) = 1 := by
      rw [div_eq_iff hk.ne']; ring
    have e2 : (2 * b ^ 2 - 1 - b ^ 2) / (1 - b ^ 2) = -1 := by
      rw [div_eq_iff hk.ne']; ring
    simp only [hG, e1, e2, Real.arcsin_one, Real.arcsin_neg_one]
    ring
  by_cases hf : IntervalIntegrable
      (fun t => (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - (b / t) ^ 2) * t)⁻¹) volume b 1
  · have hmono := intervalIntegral.integral_mono_on hb1.le hf (hgi.const_mul b⁻¹) fun t ht => by
      have ht0 : 0 < t := hb0.trans_le ht.1
      have hsq : Real.sqrt (1 - (b / t) ^ 2) = Real.sqrt (t ^ 2 - b ^ 2) / t := by
        rw [show 1 - (b / t) ^ 2 = (t ^ 2 - b ^ 2) / t ^ 2 by field_simp,
          Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq ht0.le]
      have e : Real.sqrt (1 - t ^ 2) * (Real.sqrt (t ^ 2 - b ^ 2) / t) * t =
          Real.sqrt (1 - t ^ 2) * Real.sqrt (t ^ 2 - b ^ 2) := by field_simp
      change _ ≤ b⁻¹ * g t
      rw [hsq, e]
      simp only [hg]
      rw [← mul_assoc]
      refine le_mul_of_one_le_left (by positivity) ?_
      rw [inv_mul_eq_div, one_le_div hb0]
      exact ht.1
    rw [intervalIntegral.integral_const_mul, hgint] at hmono
    refine hmono.trans_eq ?_
    field_simp
  · rw [intervalIntegral.integral_undef hf]; positivity

/-- `ρ(s) ≤ 1/(π|s|)` for `0 < |s| < 4`. -/
private lemma tsFreeDiag_dos_le {s : ℝ} (hs0 : 0 < |s|) (hs4 : |s| < 4) :
    dos s ≤ 1 / (π * |s|) := by
  have hb0 : 0 < |s| / 4 := by positivity
  have hb1 : |s| / 4 < 1 := by linarith
  rw [dos, ite_eq_left ⟨hs0, hs4⟩]
  refine (mul_le_mul_of_nonneg_left (tsFreeDiag_kernel_le hb0 hb1).2
    (by positivity : (0 : ℝ) ≤ (2 * π ^ 2)⁻¹)).trans_eq ?_
  field_simp
  ring

/-- `ρ` is integrable on `[−4, 4]` with total mass `1`. -/
private lemma tsFreeDiag_dos_int :
    IntervalIntegrable dos volume (-4) 4 ∧
      IntervalIntegrable (fun s => (dos s : ℂ)) volume (-4) 4 ∧
      ∫ s in (-4 : ℝ)..4, dos s = 1 := by
  have h := torusAvg_comp_symbol (fun _ => (1 : ℂ)) continuous_const
  have h1 : torusAvg (fun _ => (1 : ℂ)) = 1 := by
    simp only [torusAvg, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
      mul_one]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  simp only [mul_one, h1] at h
  have hC : IntervalIntegrable (fun s => (dos s : ℂ)) volume (-4) 4 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [← h]; norm_num)
  rw [intervalIntegral.integral_ofReal] at h
  have h2 : ∫ s in (-4 : ℝ)..4, dos s = 1 := by exact_mod_cast h.symm
  refine ⟨?_, hC, h2⟩
  refine hC.norm.congr fun s _ => ?_
  simp only [Complex.norm_real, Real.norm_of_nonneg (tsFreeDiag_dos_nonneg s)]

/-! ### The torus integral -/

/-- `∫_{−4}^{4} η/((s − E)² + η²) ds ≤ π` for `η > 0`. -/
private lemma tsFreeDiag_poisson_le {η : ℝ} (hη : 0 < η) (E : ℝ) :
    ∫ s in (-4 : ℝ)..4, η / ((s - E) ^ 2 + η ^ 2) ≤ π := by
  have hd : ∀ s, HasDerivAt (fun s => Real.arctan ((s - E) / η))
      (η / ((s - E) ^ 2 + η ^ 2)) s := by
    intro s
    refine (((hasDerivAt_id s).sub_const E).div_const η).arctan.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hc : Continuous fun s : ℝ => η / ((s - E) ^ 2 + η ^ 2) :=
    continuous_const.div (by fun_prop) fun s => by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
  linarith [Real.arctan_lt_pi_div_two ((4 - E) / η), Real.neg_pi_div_two_lt_arctan ((-4 - E) / η)]

/-- The bounded Cauchy integral of §19.4: `Im F(z) ≤ 3/|Re z|` for `Im z > 0` and `Re z ≠ 0`,
where `F(z) = ∫_p (e(p) − z)⁻¹`. -/
private lemma tsFreeDiag_torusAvg_im_le {z : ℂ} (hz : 0 < z.im) (hE : z.re ≠ 0) :
    (freeTorusAvg z).im ≤ 3 / |z.re| := by
  obtain ⟨hdI, hdC, hd1⟩ := tsFreeDiag_dos_int
  have hpi := Real.pi_pos
  have hE0 : 0 < |z.re| := abs_pos.2 hE
  have hne : ∀ s : ℝ, (s : ℂ) - z ≠ 0 := fun s h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub,
      neg_eq_zero] at this
    exact hz.ne' this
  have hc1 : Continuous fun s : ℝ => ((s : ℂ) - z)⁻¹ :=
    Continuous.inv₀ (by fun_prop) hne
  have e := torusAvg_comp_symbol (fun s : ℝ => ((s : ℂ) - z)⁻¹) hc1
  have hf : IntervalIntegrable (fun s => (dos s : ℂ) * ((s : ℂ) - z)⁻¹) volume (-4) 4 :=
    hdC.mul_continuousOn hc1.continuousOn
  have him : (freeTorusAvg z).im =
      ∫ s in (-4 : ℝ)..4, dos s * (z.im / ((s - z.re) ^ 2 + z.im ^ 2)) := by
    rw [freeTorusAvg, e, ← Complex.imCLM_apply,
      ← ContinuousLinearMap.intervalIntegral_comp_comm _ hf]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [Complex.imCLM_apply, Complex.im_ofReal_mul, Complex.inv_im, Complex.sub_im,
      Complex.ofReal_im, zero_sub, neg_neg, Complex.normSq_apply, Complex.sub_re,
      Complex.ofReal_re, mul_neg, neg_mul, sq]
  have hP : Continuous fun s : ℝ => z.im / ((s - z.re) ^ 2 + z.im ^ 2) :=
    continuous_const.div (by fun_prop) fun s => by positivity
  have hpt : ∀ s : ℝ, dos s * (z.im / ((s - z.re) ^ 2 + z.im ^ 2)) ≤
      2 / (π * |z.re|) * (z.im / ((s - z.re) ^ 2 + z.im ^ 2)) + |z.re|⁻¹ * dos s := by
    intro s
    have hP0 : 0 ≤ z.im / ((s - z.re) ^ 2 + z.im ^ 2) := by positivity
    have hd0 := tsFreeDiag_dos_nonneg s
    by_cases hs : |s - z.re| ≤ |z.re| / 2
    · have hs2 : |z.re| / 2 ≤ |s| := by
        have := abs_sub_abs_le_abs_sub z.re s
        rw [abs_sub_comm] at this
        linarith
      have hρ : dos s ≤ 2 / (π * |z.re|) := by
        by_cases h4 : |s| < 4
        · have hs0 : 0 < |s| := by linarith
          refine (tsFreeDiag_dos_le hs0 h4).trans ?_
          rw [div_le_div_iff₀ (mul_pos hpi hs0) (mul_pos hpi hE0)]
          nlinarith
        · rw [dos, ite_eq_right (fun h => h4 h.2)]; positivity
      exact (mul_le_mul_of_nonneg_right hρ hP0).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) hd0))
    · have hP1 : z.im / ((s - z.re) ^ 2 + z.im ^ 2) ≤ |z.re|⁻¹ := by
        have h1 : |z.re| / 2 < |s - z.re| := not_le.1 hs
        rw [← one_div, div_le_div_iff₀ (by positivity) hE0, one_mul, ← sq_abs (s - z.re)]
        nlinarith [mul_lt_mul_of_pos_left h1 hz, sq_nonneg (z.im - |s - z.re|)]
      refine (mul_le_mul_of_nonneg_left hP1 hd0).trans ?_
      rw [mul_comm]
      exact le_add_of_nonneg_left (mul_nonneg (by positivity) hP0)
  have hPi := (hP.intervalIntegrable (μ := volume) (-4) 4).const_mul (2 / (π * |z.re|))
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-4 : ℝ) ≤ 4)
    (hdI.mul_continuousOn hP.continuousOn) (hPi.add (hdI.const_mul |z.re|⁻¹)) fun s _ => hpt s
  rw [intervalIntegral.integral_add hPi (hdI.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hd1] at hmono
  have hPo := mul_le_mul_of_nonneg_left (tsFreeDiag_poisson_le hz z.re)
    (by positivity : (0 : ℝ) ≤ 2 / (π * |z.re|))
  have hsum : 2 / (π * |z.re|) * π + |z.re|⁻¹ * 1 = 3 / |z.re| := by
    field_simp
    ring
  rw [him]
  linarith

/-! ### The free diagonal -/

/-- The free diagonal at the regular energies of §19.4: for `e₀/2 ≤ |Re z| ≤ 4 − κ/2` and
`0 < Im z ≤ e₀`, `A − z` is invertible on the torus of side `L` and
`Im (A − z)⁻¹_{xx} ≤ C_κ + 8π/(L(Im z)²)`. -/
theorem ts_freeDiag (κ e₀ : ℝ) (hκ : 0 < κ ∧ κ < 4) (he₀ : 0 < e₀) :
    ∃ Cκ : ℝ, 0 < Cκ ∧ ∀ (L : ℕ) [NeZero L] (z : ℂ), 0 < z.im → z.im ≤ e₀ →
    e₀ / 2 ≤ |z.re| → |z.re| ≤ 4 - κ / 2 →
    IsUnit (hopping L - z • (1 : Matrix (Site L) (Site L) ℂ)).det ∧
    ∀ x, ((hopping L - z • (1 : Matrix (Site L) (Site L) ℂ))⁻¹ x x).im ≤
      Cκ + 8 * Real.pi / (L * z.im ^ 2) := by
  refine ⟨6 / e₀, by positivity, fun L _ z hz _ hlo _ => ?_⟩
  have h := hopping_sub_smul_mul_freeKernel (L := L) z hz.ne'
  refine ⟨Matrix.isUnit_det_of_right_inverse h, fun x => ?_⟩
  rw [Matrix.inv_eq_right_inv h, freeKernel_diag]
  have hE : z.re ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hlo
    linarith
  have hF : (freeTorusAvg z).im ≤ 6 / e₀ := by
    refine (tsFreeDiag_torusAvg_im_le hz hE).trans ?_
    rw [div_le_div_iff₀ (abs_pos.2 hE) he₀]
    linarith
  have hgrid : (freeGreenAvg L z).im - (freeTorusAvg z).im ≤
      8 * Real.pi / (L * z.im ^ 2) := by
    rw [← Complex.sub_im]
    exact (Complex.im_le_norm _).trans (freeGreenAvg_sub_freeTorusAvg z hz)
  linarith

end Anderson2D.PathWarm
