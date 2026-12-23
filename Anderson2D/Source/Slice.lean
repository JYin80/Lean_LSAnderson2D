module

public import Anderson2D.Fourier.Torus
public import Anderson2D.Return.Lists
public import Anderson2D.Stage.AsmStmts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# A slice of the free symbol

The bound (16.6) [pa:slice] of §16.1 of Proposition 12 [pa:prop].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists
open Anderson2D.Fourier (freeKernel)

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- The denominator of (16.6) [pa:slice] does not vanish off the real axis. -/
private lemma slice_den_pos {z : ℂ} (hz : 0 < z.im) (q : ℝ) :
    0 < ‖(q : ℂ) - z‖ ∧ 0 < ‖(q : ℂ) + z‖ ∧
      ‖(q : ℂ) ^ 2 - z ^ 2‖ = ‖(q : ℂ) - z‖ * ‖(q : ℂ) + z‖ := by
  refine ⟨norm_pos_iff.2 fun h => ?_, norm_pos_iff.2 fun h => ?_, ?_⟩
  · have := congrArg Complex.im h
    simp at this
    linarith
  · have := congrArg Complex.im h
    simp at this
    linarith
  · rw [sq_sub_sq, norm_mul, mul_comm]

/-- The integrand of (16.6) [pa:slice] is continuous off the real axis. -/
private lemma slice_continuous {z : ℂ} (hz : 0 < z.im) :
    Continuous fun u : ℝ =>
      4 * Real.cos u ^ 2 / ‖((4 * Real.cos u : ℝ) : ℂ) ^ 2 - z ^ 2‖ := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun u => ?_
  obtain ⟨h₁, h₂, h₃⟩ := slice_den_pos hz (4 * Real.cos u)
  rw [h₃]
  exact (mul_pos h₁ h₂).ne'

/-- Pointwise bound for the integrand of (16.6) [pa:slice]: a constant for `|4 cos u|` at least
`2 |Re z|`, and a multiple of `|Re z| sin u` over the distances to the two poles otherwise. -/
private lemma slice_pointwise {z : ℂ} (hz : 0 < z.im) (ha : |z.re| ≤ 1) {u : ℝ}
    (hu : 0 ≤ Real.sin u) :
    4 * Real.cos u ^ 2 / ‖((4 * Real.cos u : ℝ) : ℂ) ^ 2 - z ^ 2‖ ≤
      1 / 3 + |z.re| / 2 *
        (Real.sin u / √((4 * Real.cos u - z.re) ^ 2 + z.im ^ 2) +
          Real.sin u / √((4 * Real.cos u - -z.re) ^ 2 + z.im ^ 2)) := by
  obtain ⟨hP, hM, hPM⟩ := slice_den_pos hz (4 * Real.cos u)
  have hPeq : √((4 * Real.cos u - z.re) ^ 2 + z.im ^ 2) = ‖((4 * Real.cos u : ℝ) : ℂ) - z‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    congr 1
    ring
  have hMeq : √((4 * Real.cos u - -z.re) ^ 2 + z.im ^ 2) =
      ‖((4 * Real.cos u : ℝ) : ℂ) + z‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im]
    congr 1
    ring
  rw [hPeq, hMeq, show 4 * Real.cos u ^ 2 = (4 * Real.cos u) ^ 2 / 4 by ring]
  have hrest : 0 ≤ |z.re| / 2 *
      (Real.sin u / ‖((4 * Real.cos u : ℝ) : ℂ) - z‖ +
        Real.sin u / ‖((4 * Real.cos u : ℝ) : ℂ) + z‖) :=
    mul_nonneg (by positivity) (add_nonneg (div_nonneg hu hP.le) (div_nonneg hu hM.le))
  rcases le_or_gt (2 * |z.re|) |4 * Real.cos u| with hfar | hnear
  · have hre : (4 * Real.cos u) ^ 2 - z.re ^ 2 + z.im ^ 2 ≤
        ‖((4 * Real.cos u : ℝ) : ℂ) ^ 2 - z ^ 2‖ := by
      refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
      rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re, pow_two z, Complex.mul_re]
      ring
    have hsq : (2 * |z.re|) ^ 2 ≤ |4 * Real.cos u| ^ 2 := by
      gcongr
    rw [mul_pow, sq_abs, sq_abs] at hsq
    have h13 : (4 * Real.cos u) ^ 2 / 4 / ‖((4 * Real.cos u : ℝ) : ℂ) ^ 2 - z ^ 2‖ ≤ 1 / 3 := by
      rw [div_le_iff₀ (hPM ▸ mul_pos hP hM)]
      nlinarith [sq_nonneg z.im]
    linarith
  · have hsum : 2 * |4 * Real.cos u| ≤
        ‖((4 * Real.cos u : ℝ) : ℂ) - z‖ + ‖((4 * Real.cos u : ℝ) : ℂ) + z‖ := by
      have h := norm_add_le (((4 * Real.cos u : ℝ) : ℂ) - z) (((4 * Real.cos u : ℝ) : ℂ) + z)
      rwa [show ((4 * Real.cos u : ℝ) : ℂ) - z + (((4 * Real.cos u : ℝ) : ℂ) + z) =
        ((2 * (4 * Real.cos u) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_two] at h
    have hsin : 1 / 2 ≤ Real.sin u := by
      have hc : |4 * Real.cos u| ≤ 2 := by linarith
      rw [abs_le] at hc
      nlinarith [Real.sin_sq_add_cos_sq u]
    have hnum : (4 * Real.cos u) ^ 2 / 4 ≤ |z.re| / 4 *
        (‖((4 * Real.cos u : ℝ) : ℂ) - z‖ + ‖((4 * Real.cos u : ℝ) : ℂ) + z‖) := by
      have h₁ : |4 * Real.cos u| * |4 * Real.cos u| ≤ 2 * |z.re| * |4 * Real.cos u| :=
        mul_le_mul_of_nonneg_right hnear.le (abs_nonneg _)
      rw [abs_mul_abs_self] at h₁
      have h₂ := mul_le_mul_of_nonneg_left hsum (abs_nonneg z.re)
      nlinarith
    rw [hPM]
    refine le_trans (div_le_div_of_nonneg_right hnum (mul_pos hP hM).le) ?_
    have hsplit : |z.re| / 4 *
          (‖((4 * Real.cos u : ℝ) : ℂ) - z‖ + ‖((4 * Real.cos u : ℝ) : ℂ) + z‖) /
          (‖((4 * Real.cos u : ℝ) : ℂ) - z‖ * ‖((4 * Real.cos u : ℝ) : ℂ) + z‖) =
        |z.re| / 4 * (1 / ‖((4 * Real.cos u : ℝ) : ℂ) - z‖ +
          1 / ‖((4 * Real.cos u : ℝ) : ℂ) + z‖) := by
      field_simp
      ring
    have hone : ∀ N : ℝ, 0 < N → |z.re| / 4 * (1 / N) ≤ |z.re| / 2 * (Real.sin u / N) := by
      intro N hN
      rw [mul_one_div, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hN.le
      nlinarith [abs_nonneg z.re]
    rw [hsplit, mul_add, mul_add]
    linarith [hone _ hP, hone _ hM]

/-- The majorant of (16.6) [pa:slice] near a pole has an explicit integral. -/
private lemma slice_integral_pole (β : ℝ) {η : ℝ} (hη : 0 < η) :
    ∫ u in (0 : ℝ)..Real.pi, Real.sin u / √((4 * Real.cos u - β) ^ 2 + η ^ 2) =
      (Real.arsinh ((4 - β) / η) + Real.arsinh ((4 + β) / η)) / 4 := by
  have hpos : ∀ u : ℝ, 0 < (4 * Real.cos u - β) ^ 2 + η ^ 2 := fun u => by positivity
  have hderiv : ∀ u : ℝ,
      HasDerivAt (fun v => -Real.arsinh ((4 * Real.cos v - β) / η) / 4)
        (Real.sin u / √((4 * Real.cos u - β) ^ 2 + η ^ 2)) u := by
    intro u
    have h := ((((((Real.hasDerivAt_cos u).const_mul 4).sub_const β).div_const
      η).arsinh).fun_neg).div_const 4
    refine h.congr_deriv ?_
    have hr : √(1 + ((4 * Real.cos u - β) / η) ^ 2) =
        √((4 * Real.cos u - β) ^ 2 + η ^ 2) / η := by
      rw [show 1 + ((4 * Real.cos u - β) / η) ^ 2 =
        ((4 * Real.cos u - β) ^ 2 + η ^ 2) / η ^ 2 by field_simp; ring,
        Real.sqrt_div' _ (sq_nonneg η), Real.sqrt_sq hη.le]
    have hs : √((4 * Real.cos u - β) ^ 2 + η ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hpos u)).ne'
    rw [hr, smul_eq_mul]
    field_simp
  have hcont : Continuous fun u : ℝ =>
      Real.sin u / √((4 * Real.cos u - β) ^ 2 + η ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun u => (Real.sqrt_pos.2 (hpos u)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont.intervalIntegrable _ _)]
  rw [Real.cos_pi, Real.cos_zero, show (4 * (-1 : ℝ) - β) / η = -((4 + β) / η) by ring,
    Real.arsinh_neg, mul_one]
  ring

/-- The size of the two logarithms in (16.6) [pa:slice]. -/
private lemma slice_log {a η : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hlog : a * Real.log (1 + a / η) ≤ 1) : a * Real.arsinh (5 / η) ≤ 12 := by
  have h11 : Real.arsinh (5 / η) ≤ Real.log 11 + Real.log η⁻¹ := by
    have hsqrt : √(1 + (5 / η) ^ 2) ≤ 6 / η := by
      rw [Real.sqrt_le_left (by positivity), div_pow, div_pow,
        le_div_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
      nlinarith
    rw [← Real.log_mul (by norm_num) (inv_ne_zero hη.ne'), Real.arsinh]
    refine Real.log_le_log (by positivity) ?_
    calc 5 / η + √(1 + (5 / η) ^ 2) ≤ 5 / η + 6 / η := by linarith
      _ = 11 * η⁻¹ := by ring
  have hlog11 : Real.log 11 ≤ 10 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 11 by norm_num)
    linarith
  have hη' : a * Real.log η⁻¹ ≤ 2 := by
    rcases ha₀.eq_or_lt with h | h
    · rw [← h]
      norm_num
    have hsplit : Real.log η⁻¹ = Real.log (a / η) + Real.log a⁻¹ := by
      rw [← Real.log_mul (div_pos h hη).ne' (inv_ne_zero h.ne')]
      congr 1
      field_simp
    have h₁ : Real.log (a / η) ≤ Real.log (1 + a / η) :=
      Real.log_le_log (div_pos h hη) (by linarith)
    have h₂ := Real.log_le_sub_one_of_pos (inv_pos.2 h)
    have h₃ : a * (a⁻¹ - 1) = 1 - a := by
      rw [mul_sub, mul_inv_cancel₀ h.ne', mul_one]
    rw [hsplit, mul_add]
    linarith [mul_le_mul_of_nonneg_left h₁ h.le, mul_le_mul_of_nonneg_left h₂ h.le]
  have h := mul_le_mul_of_nonneg_left h11 ha₀
  have h' : a * Real.log 11 ≤ 10 :=
    (mul_le_mul_of_nonneg_left hlog11 ha₀).trans (by linarith)
  rw [mul_add] at h
  linarith

/-- The integral of (16.6) [pa:slice] is twice the integral over `(0, π)`. -/
private lemma slice_half {z : ℂ} (hz : 0 < z.im) :
    ∫ u in (-Real.pi)..Real.pi,
        4 * Real.cos u ^ 2 / ‖((4 * Real.cos u : ℝ) : ℂ) ^ 2 - z ^ 2‖ =
      2 * ∫ u in (0 : ℝ)..Real.pi,
        4 * Real.cos u ^ 2 / ‖((4 * Real.cos u : ℝ) : ℂ) ^ 2 - z ^ 2‖ := by
  have hc := slice_continuous hz
  have hneg : ∫ u in (-Real.pi)..(0 : ℝ),
        4 * Real.cos u ^ 2 / ‖((4 * Real.cos u : ℝ) : ℂ) ^ 2 - z ^ 2‖ =
      ∫ u in (0 : ℝ)..Real.pi,
        4 * Real.cos u ^ 2 / ‖((4 * Real.cos u : ℝ) : ℂ) ^ 2 - z ^ 2‖ := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
      fun u : ℝ => 4 * Real.cos u ^ 2 / ‖((4 * Real.cos u : ℝ) : ℂ) ^ 2 - z ^ 2‖
    simp only [Real.cos_neg, neg_zero] at h
    exact h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
    (hc.intervalIntegrable 0 _), hneg, two_mul]

/-- (16.6) [pa:slice]. -/
theorem slice_bound : ∃ C : ℝ, ∀ z : ℂ, 0 < z.im → z.im ≤ 1 → |z.re| ≤ 1 →
    |z.re| * Real.log (1 + |z.re| / z.im) ≤ 1 →
    ∫ u in (-Real.pi)..Real.pi,
      4 * Real.cos u ^ 2 / ‖((4 * Real.cos u : ℝ) : ℂ) ^ 2 - z ^ 2‖ ≤ C := by
  refine ⟨16, fun z hz hz₁ ha hlog => ?_⟩
  have hcont : ∀ β : ℝ, Continuous fun u : ℝ =>
      Real.sin u / √((4 * Real.cos u - β) ^ 2 + z.im ^ 2) := fun β =>
    Continuous.div (by fun_prop) (by fun_prop) fun u =>
      (Real.sqrt_pos.2 (by positivity)).ne'
  have hmaj : Continuous fun u : ℝ => |z.re| / 2 *
      (Real.sin u / √((4 * Real.cos u - z.re) ^ 2 + z.im ^ 2) +
        Real.sin u / √((4 * Real.cos u - -z.re) ^ 2 + z.im ^ 2)) :=
    continuous_const.mul ((hcont z.re).add (hcont (-z.re)))
  have hsum : Continuous fun u : ℝ => 1 / 3 + |z.re| / 2 *
      (Real.sin u / √((4 * Real.cos u - z.re) ^ 2 + z.im ^ 2) +
        Real.sin u / √((4 * Real.cos u - -z.re) ^ 2 + z.im ^ 2)) :=
    continuous_const.add hmaj
  have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le
    ((slice_continuous hz).intervalIntegrable (μ := volume) 0 Real.pi)
    (hsum.intervalIntegrable 0 Real.pi)
    fun u hu => slice_pointwise hz ha (Real.sin_nonneg_of_mem_Icc hu)
  rw [intervalIntegral.integral_add intervalIntegrable_const (hmaj.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hcont z.re).intervalIntegrable _ _)
      ((hcont (-z.re)).intervalIntegrable _ _),
    slice_integral_pole z.re hz, slice_integral_pole (-z.re) hz, smul_eq_mul, sub_zero] at hmono
  have hle : ∀ β : ℝ, |β| ≤ 1 → Real.arsinh ((4 + β) / z.im) ≤ Real.arsinh (5 / z.im) := by
    intro β hβ
    refine Real.arsinh_le_arsinh.2 (div_le_div_of_nonneg_right ?_ hz.le)
    linarith [(le_abs_self β).trans hβ]
  have h₁ := mul_le_mul_of_nonneg_left (hle z.re ha) (abs_nonneg z.re)
  have h₂ := mul_le_mul_of_nonneg_left (hle (-z.re) (by rwa [abs_neg])) (abs_nonneg z.re)
  have h₃ := slice_log (abs_nonneg z.re) ha hz hz₁ hlog
  simp only [← sub_eq_add_neg, sub_neg_eq_add] at hmono h₂
  rw [slice_half hz]
  linarith [Real.pi_le_four]

end Anderson2D.Stage
