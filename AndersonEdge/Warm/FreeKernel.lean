module

public import Anderson2D.Free.Plane
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The free kernel near the band edge: decay at the rate `h/u` and the grid error (§17.2)
-/

@[expose] public section

open Anderson2D Anderson2D.Fourier Anderson2D.Free
open scoped Real

noncomputable section

namespace AndersonEdge

/-! ### The symbol under an imaginary shift of the momenta -/

/-- One term `2 cos p` of the symbol moves by at most `2x² + (33/16) x |sin p|` under the shift
`p ↦ p + iκ` with `|κ| ≤ x ≤ 1/16` (§17.2). -/
private lemma freeKernel_norm_cos_shift_le {x κ : ℝ} (hκ : |κ| ≤ x) (hx : x ≤ 1 / 16) (p : ℝ) :
    ‖2 * Complex.cos (p + κ * Complex.I) - 2 * (Real.cos p : ℂ)‖ ≤
      2 * x ^ 2 + 33 / 16 * x * |Real.sin p| := by
  have hx0 : 0 ≤ x := (abs_nonneg κ).trans hκ
  have hκ1 : |κ| ≤ 1 := hκ.trans (hx.trans (by norm_num))
  have h1 := abs_le.1 (Real.abs_exp_sub_one_sub_id_le hκ1)
  have h2 := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -κ) (by rwa [abs_neg]))
  have h3 := Real.add_one_le_exp κ
  have h4 := Real.add_one_le_exp (-κ)
  have hsq : κ ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs κ]
    exact pow_le_pow_left₀ (abs_nonneg _) hκ 2
  have hcosh : |Real.cosh κ - 1| ≤ x ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.2 (Real.one_le_cosh κ)), Real.cosh_eq]
    nlinarith
  have hsinh : |Real.sinh κ| ≤ 33 / 32 * x := by
    have h5 : |Real.sinh κ - κ| ≤ κ ^ 2 / 2 := by
      rw [Real.sinh_eq, abs_le]
      constructor <;> nlinarith
    have h6 := abs_sub_abs_le_abs_sub (Real.sinh κ) κ
    have h7 : x * x ≤ x * (1 / 16) := mul_le_mul_of_nonneg_left hx hx0
    nlinarith
  have e : 2 * Complex.cos (p + κ * Complex.I) - 2 * (Real.cos p : ℂ) =
      ((2 * Real.cos p * (Real.cosh κ - 1) : ℝ) : ℂ) -
        ((2 * Real.sin p * Real.sinh κ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cos_add_mul_I]
    push_cast
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
  have hA : 2 * |Real.cos p| * |Real.cosh κ - 1| ≤ 2 * 1 * x ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one p) zero_le_two) hcosh
      (abs_nonneg _) (by norm_num)
  have hB : 2 * |Real.sin p| * |Real.sinh κ| ≤ 2 * |Real.sin p| * (33 / 32 * x) :=
    mul_le_mul_of_nonneg_left hsinh (by positivity)
  linarith

/-- On the strip `|Im p_j| ≤ Im z/(16 |4 − z|^{1/2})` the denominator `e(p) − z` has modulus at
least `Im z/2` (§17.2). -/
private lemma freeKernel_half_im_le {z : ℂ} (hz : 0 < z.im) (hz1 : ‖(4 : ℂ) - z‖ ≤ 1)
    {w₁ w₂ : ℂ} (h1 : |w₁.im| ≤ z.im / Real.sqrt ‖(4 : ℂ) - z‖ / 16)
    (h2 : |w₂.im| ≤ z.im / Real.sqrt ‖(4 : ℂ) - z‖ / 16) :
    z.im / 2 ≤ ‖2 * Complex.cos w₁ + 2 * Complex.cos w₂ - z‖ := by
  have hηW : z.im ≤ ‖(4 : ℂ) - z‖ := by
    simpa [abs_of_pos hz] using Complex.abs_im_le_norm ((4 : ℂ) - z)
  obtain ⟨W, hW⟩ : ∃ W, W = ‖(4 : ℂ) - z‖ := ⟨_, rfl⟩
  rw [← hW] at h1 h2 hz1 hηW
  have hW0 : 0 < W := hz.trans_le hηW
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt W := ⟨_, rfl⟩
  rw [← hs] at h1 h2
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 hW0
  have hs2 : s ^ 2 = W := hs ▸ Real.sq_sqrt hW0.le
  have hs1 : s ≤ 1 := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = z.im / s := ⟨_, rfl⟩
  rw [← hr] at h1 h2
  have hr0 : 0 < r := hr ▸ div_pos hz hs0
  have hrs : r * s = z.im := by rw [hr, div_mul_cancel₀ _ hs0.ne']
  have hrs' : r ≤ s := by
    rw [hr, div_le_iff₀ hs0, ← sq, hs2]
    exact hηW
  have hx : r / 16 ≤ 1 / 16 := by linarith
  have hc1 := Real.cos_le_one w₁.re
  have hc2 := Real.cos_le_one w₂.re
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = 4 - symbol (w₁.re, w₂.re) := ⟨_, rfl⟩
  have hΩ' : Ω = 4 - (2 * Real.cos w₁.re + 2 * Real.cos w₂.re) := hΩ
  have hΩ0 : 0 ≤ Ω := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt Ω := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ Real.sqrt_nonneg _
  have ht2 : t ^ 2 = Ω := ht ▸ Real.sq_sqrt hΩ0
  have hsin : |Real.sin w₁.re| + |Real.sin w₂.re| ≤ 29 / 20 * t := by
    have a1 : Real.sin w₁.re ^ 2 ≤ 2 * (1 - Real.cos w₁.re) := by
      nlinarith [Real.sin_sq_add_cos_sq w₁.re, sq_nonneg (Real.cos w₁.re - 1)]
    have a2 : Real.sin w₂.re ^ 2 ≤ 2 * (1 - Real.cos w₂.re) := by
      nlinarith [Real.sin_sq_add_cos_sq w₂.re, sq_nonneg (Real.cos w₂.re - 1)]
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, ht2]
    nlinarith [sq_abs (Real.sin w₁.re), sq_abs (Real.sin w₂.re),
      sq_nonneg (|Real.sin w₁.re| - |Real.sin w₂.re|)]
  have hΔ : ‖2 * Complex.cos w₁ + 2 * Complex.cos w₂ - (symbol (w₁.re, w₂.re) : ℂ)‖ ≤
      4 * (r / 16) ^ 2 + 3 * (r / 16) * t := by
    have b1 := freeKernel_norm_cos_shift_le h1 hx w₁.re
    have b2 := freeKernel_norm_cos_shift_le h2 hx w₂.re
    rw [Complex.re_add_im] at b1 b2
    have e : 2 * Complex.cos w₁ + 2 * Complex.cos w₂ - (symbol (w₁.re, w₂.re) : ℂ) =
        (2 * Complex.cos w₁ - 2 * (Real.cos w₁.re : ℂ)) +
          (2 * Complex.cos w₂ - 2 * (Real.cos w₂.re : ℂ)) := by
      simp only [symbol]
      push_cast
      ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
    have b3 := mul_le_mul_of_nonneg_left hsin (show 0 ≤ 33 / 16 * (r / 16) by positivity)
    nlinarith [mul_nonneg hr0.le ht0]
  have hlow1 : z.im ≤ ‖(symbol (w₁.re, w₂.re) : ℂ) - z‖ := by
    simpa [abs_of_pos hz] using Complex.abs_im_le_norm ((symbol (w₁.re, w₂.re) : ℂ) - z)
  have hlow2 : Ω - W ≤ ‖(symbol (w₁.re, w₂.re) : ℂ) - z‖ := by
    have e : (symbol (w₁.re, w₂.re) : ℂ) - z = (4 - z) - (Ω : ℂ) := by
      rw [hΩ]
      push_cast
      ring
    have := norm_sub_norm_le (Ω : ℂ) (4 - z)
    rwa [Complex.norm_real, Real.norm_of_nonneg hΩ0, ← hW, norm_sub_rev, ← e] at this
  have htri : ‖(symbol (w₁.re, w₂.re) : ℂ) - z‖ -
      ‖2 * Complex.cos w₁ + 2 * Complex.cos w₂ - (symbol (w₁.re, w₂.re) : ℂ)‖ ≤
      ‖2 * Complex.cos w₁ + 2 * Complex.cos w₂ - z‖ := by
    have := norm_sub_norm_le ((symbol (w₁.re, w₂.re) : ℂ) - z)
      ((symbol (w₁.re, w₂.re) : ℂ) - (2 * Complex.cos w₁ + 2 * Complex.cos w₂))
    rwa [sub_sub_sub_cancel_left, norm_sub_rev (symbol (w₁.re, w₂.re) : ℂ)
      (2 * Complex.cos w₁ + 2 * Complex.cos w₂)] at this
  have hrr : r * r ≤ r * s := mul_le_mul_of_nonneg_left hrs' hr0.le
  rcases le_or_gt t (2 * s) with hcase | hcase
  · have h3 : r * t ≤ r * (2 * s) := mul_le_mul_of_nonneg_left hcase hr0.le
    nlinarith
  · have h3 : r * t ≤ t / 2 * t := mul_le_mul_of_nonneg_right (by linarith) ht0
    have h4 : r * r ≤ t / 2 * (t / 2) :=
      mul_le_mul (by linarith) (by linarith) hr0.le (by linarith)
    have h5 : (2 * s) * (2 * s) ≤ t * t := mul_le_mul hcase.le hcase.le (by positivity) ht0
    nlinarith

/-! ### The shift of the contour -/

/-- A `2π`-periodic function that is holomorphic on the strip `|Im w| ≤ x` has the same integral
over a period on each horizontal line of the strip. -/
private lemma freeKernel_integral_shift {f : ℂ → ℂ} {x κ : ℝ} (hκ : |κ| ≤ x)
    (hf : ∀ w : ℂ, |w.im| ≤ x → DifferentiableAt ℂ f w) (hper : ∀ w, f (w + 2 * π) = f w) :
    ∫ t in (0 : ℝ)..2 * π, f (t + κ * Complex.I) = ∫ t in (0 : ℝ)..2 * π, f t := by
  have hre : ((2 * π : ℝ) + κ * Complex.I : ℂ).re = 2 * π := by simp
  have him : ((2 * π : ℝ) + κ * Complex.I : ℂ).im = κ := by simp
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f 0
    ((2 * π : ℝ) + κ * Complex.I) fun w hw => by
      refine (hf w ?_).differentiableWithinAt
      have h' := Set.abs_sub_left_of_mem_uIcc hw.2
      rw [him, Complex.zero_im, sub_zero, sub_zero] at h'
      exact h'.trans hκ
  rw [hre, him] at h
  simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul, add_zero,
    zero_add] at h
  have hside : ∫ y in (0 : ℝ)..κ, f ((2 * π : ℝ) + y * Complex.I) =
      ∫ y in (0 : ℝ)..κ, f (y * Complex.I) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [add_comm, Complex.ofReal_mul, Complex.ofReal_ofNat, hper]
  rw [hside, add_sub_cancel_right, sub_eq_zero] at h
  exact h.symm

/-- The plane kernel decays at the rate `Im z/(16 |4 − z|^{1/2})` (§17.2). -/
private lemma freeKernel_norm_planeKernel_le {z : ℂ} (hz : 0 < z.im) (hz1 : ‖(4 : ℂ) - z‖ ≤ 1)
    (y : ℤ × ℤ) :
    ‖planeKernel z y‖ ≤ 2 / z.im * Real.exp (-(z.im / Real.sqrt ‖(4 : ℂ) - z‖ / 16 *
      ((y.1.natAbs : ℝ) + y.2.natAbs))) := by
  obtain ⟨x, hx⟩ : ∃ x, x = z.im / Real.sqrt ‖(4 : ℂ) - z‖ / 16 := ⟨_, rfl⟩
  rw [← hx]
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ → ℂ, g = fun w₁ w₂ =>
      Complex.exp (Complex.I * (w₁ * y.1 + w₂ * y.2)) *
        (2 * Complex.cos w₁ + 2 * Complex.cos w₂ - z)⁻¹ := ⟨_, rfl⟩
  have hne : ∀ w₁ w₂ : ℂ, |w₁.im| ≤ x → |w₂.im| ≤ x →
      2 * Complex.cos w₁ + 2 * Complex.cos w₂ - z ≠ 0 := fun w₁ w₂ h1 h2 h => by
    have := freeKernel_half_im_le hz hz1 (hx ▸ h1) (hx ▸ h2)
    rw [h, norm_zero] at this
    linarith
  have hexp : ∀ (n : ℤ) (a w : ℂ), Complex.exp (Complex.I * (a + (w + 2 * π) * n)) =
      Complex.exp (Complex.I * (a + w * n)) := by
    intro n a w
    rw [show Complex.I * (a + (w + 2 * π) * n) =
        Complex.I * (a + w * n) + n * (2 * π * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hper2 : ∀ w₁ w₂, g w₁ (w₂ + 2 * π) = g w₁ w₂ := fun w₁ w₂ => by
    simp only [hg, Complex.cos_add_two_pi, hexp]
  have hper1 : ∀ w₁ w₂, g (w₁ + 2 * π) w₂ = g w₁ w₂ := fun w₁ w₂ => by
    simp only [hg, Complex.cos_add_two_pi]
    rw [add_comm ((w₁ + 2 * π) * (y.1 : ℂ)), hexp, add_comm (w₂ * (y.2 : ℂ))]
  have hd2 : ∀ w₁ w₂ : ℂ, |w₁.im| ≤ x → |w₂.im| ≤ x → DifferentiableAt ℂ (g w₁) w₂ := by
    intro w₁ w₂ h1 h2
    rw [hg]
    exact DifferentiableAt.mul (by fun_prop) (DifferentiableAt.inv (by fun_prop) (hne _ _ h1 h2))
  have hd1 : ∀ w₁ w₂ : ℂ, |w₁.im| ≤ x → |w₂.im| ≤ x →
      DifferentiableAt ℂ (fun w => g w w₂) w₁ := by
    intro w₁ w₂ h1 h2
    rw [hg]
    exact DifferentiableAt.mul (by fun_prop) (DifferentiableAt.inv (by fun_prop) (hne _ _ h1 h2))
  obtain ⟨κ₁, hk1, hy1⟩ : ∃ κ : ℝ, |κ| ≤ x ∧ κ * y.1 = x * y.1.natAbs := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases le_total (0 : ℝ) y.1 with h | h
    · exact ⟨x, (abs_of_nonneg hx0).le, by rw [abs_of_nonneg h]⟩
    · exact ⟨-x, by rw [abs_neg, abs_of_nonneg hx0], by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨κ₂, hk2, hy2⟩ : ∃ κ : ℝ, |κ| ≤ x ∧ κ * y.2 = x * y.2.natAbs := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases le_total (0 : ℝ) y.2 with h | h
    · exact ⟨x, (abs_of_nonneg hx0).le, by rw [abs_of_nonneg h]⟩
    · exact ⟨-x, by rw [abs_neg, abs_of_nonneg hx0], by rw [abs_of_nonpos h]; ring⟩
  have him : ∀ (p κ : ℝ), ((p : ℂ) + κ * Complex.I).im = κ := fun p κ => by simp
  have hreal : ∀ p : ℝ, |(p : ℂ).im| ≤ x := fun p => by simpa using hx0
  have h0 : planeKernel z y = ((2 * π : ℂ) ^ 2)⁻¹ *
      ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π, g p₁ p₂ := by
    simp only [planeKernel, torusAvg, hg, symbol]
    push_cast
    rfl
  have hcont : Continuous (Function.uncurry fun p₁ p₂ : ℝ => g p₁ (p₂ + κ₂ * Complex.I)) := by
    rw [hg]
    refine Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun p => ?_)
    exact hne _ _ (hreal _) (by rw [him]; exact hk2)
  have hshift : ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π, g p₁ p₂ =
      ∫ p₂ in (0 : ℝ)..2 * π, ∫ p₁ in (0 : ℝ)..2 * π,
        g (p₁ + κ₁ * Complex.I) (p₂ + κ₂ * Complex.I) := by
    calc _ = ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π, g p₁ (p₂ + κ₂ * Complex.I) :=
          intervalIntegral.integral_congr fun p₁ _ =>
            (freeKernel_integral_shift hk2 (fun w hw => hd2 _ w (hreal p₁) hw) (hper2 _)).symm
      _ = ∫ p₂ in (0 : ℝ)..2 * π, ∫ p₁ in (0 : ℝ)..2 * π, g p₁ (p₂ + κ₂ * Complex.I) :=
          MeasureTheory.intervalIntegral_intervalIntegral_swap <|
            (hcont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
              (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
      _ = _ := intervalIntegral.integral_congr fun p₂ _ =>
          (freeKernel_integral_shift (f := fun w => g w (p₂ + κ₂ * Complex.I)) hk1
            (fun w hw => hd1 w _ hw (by rw [him]; exact hk2)) fun w => hper1 w _).symm
  have hpt : ∀ p₁ p₂ : ℝ, ‖g (p₁ + κ₁ * Complex.I) (p₂ + κ₂ * Complex.I)‖ ≤
      2 / z.im * Real.exp (-(x * ((y.1.natAbs : ℝ) + y.2.natAbs))) := by
    intro p₁ p₂
    have e1 : ‖Complex.exp (Complex.I * (((p₁ : ℂ) + κ₁ * Complex.I) * y.1 +
        ((p₂ : ℂ) + κ₂ * Complex.I) * y.2))‖ =
        Real.exp (-(x * ((y.1.natAbs : ℝ) + y.2.natAbs))) := by
      rw [Complex.norm_exp, mul_add x, ← hy1, ← hy2]
      congr 1
      simp
    have e2 : ‖(2 * Complex.cos ((p₁ : ℂ) + κ₁ * Complex.I) +
        2 * Complex.cos ((p₂ : ℂ) + κ₂ * Complex.I) - z)⁻¹‖ ≤ 2 / z.im := by
      rw [norm_inv, ← inv_div]
      refine inv_anti₀ (by positivity) (freeKernel_half_im_le hz hz1 ?_ ?_)
      · rw [him, ← hx]
        exact hk1
      · rw [him, ← hx]
        exact hk2
    simp only [hg]
    rw [norm_mul, e1, mul_comm (2 / z.im)]
    exact mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
    (C := 2 / z.im * Real.exp (-(x * ((y.1.natAbs : ℝ) + y.2.natAbs))) * (2 * π))
    (f := fun p₂ : ℝ => ∫ p₁ in (0 : ℝ)..2 * π,
      g (p₁ + κ₁ * Complex.I) (p₂ + κ₂ * Complex.I)) fun p₂ _ => by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun p₁ _ => hpt p₁ p₂).trans_eq ?_
      rw [sub_zero, abs_of_pos Real.two_pi_pos]
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hbound
  rw [h0, hshift, norm_mul, norm_inv, norm_pow, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_nonneg, Complex.norm_ofNat, inv_mul_le_iff₀ (by positivity)]
  exact hbound.trans_eq (by ring)

/-! ### The sum over the period copies -/

/-- `∑_{n ∈ ℤ} q^{|n|} = (1 + q)/(1 − q)`. -/
private lemma freeKernel_hasSum_pow_natAbs {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℤ => q ^ n.natAbs) ((1 + q) / (1 - q)) := by
  have h := hasSum_geometric_of_lt_one hq0 hq1
  have h1 : HasSum (fun n : ℕ => q ^ (n : ℤ).natAbs) (1 - q)⁻¹ := by simpa using h
  have h2 : HasSum (fun n : ℕ => q ^ (-((n : ℤ) + 1)).natAbs) (q * (1 - q)⁻¹) := by
    refine (h.mul_left q).congr_fun fun n => ?_
    rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ']
  rw [show (1 + q) / (1 - q) = (1 - q)⁻¹ + q * (1 - q)⁻¹ by ring]
  exact HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => q ^ n.natAbs) h1 h2

/-- The sum of the terms `k ≠ 0` of a family over `ℤ²` that is bounded by `(2/η) e^{−t|k|₁}`. -/
private lemma freeKernel_norm_tail_le {a : ℤ × ℤ → ℂ} {S : ℂ} (h : HasSum a S) {η t t₀ : ℝ}
    (hη : 0 < η) (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hb : ∀ k, k ≠ 0 → ‖a k‖ ≤ 2 / η * Real.exp (-(t * ((k.1.natAbs : ℝ) + k.2.natAbs)))) :
    ‖S - a 0‖ ≤ 8 / (1 - Real.exp (-t₀)) ^ 2 / η * Real.exp (-t) := by
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-t) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ (Real.exp_pos _).le
  have hqq : q ≤ Real.exp (-t₀) := hq ▸ Real.exp_le_exp.2 (neg_le_neg ht)
  have hq₀ : Real.exp (-t₀) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht₀)
  have hq1 : q < 1 := hqq.trans_lt hq₀
  have hpow : ∀ k : ℤ × ℤ, Real.exp (-(t * ((k.1.natAbs : ℝ) + k.2.natAbs))) =
      q ^ k.1.natAbs * q ^ k.2.natAbs := fun k => by
    rw [← pow_add, hq, ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  have hZ := freeKernel_hasSum_pow_natAbs hq0 hq1
  have h2 : HasSum (fun k : ℤ × ℤ => q ^ k.1.natAbs * q ^ k.2.natAbs)
      ((1 + q) / (1 - q) * ((1 + q) / (1 - q))) :=
    HasSum.mul (f := fun n : ℤ => q ^ n.natAbs) (g := fun n : ℤ => q ^ n.natAbs) hZ hZ
      (hZ.summable.mul_of_nonneg hZ.summable (fun _ => pow_nonneg hq0 _)
        (fun _ => pow_nonneg hq0 _))
  have hg := (h2.sub (hasSum_ite_eq (0 : ℤ × ℤ) (1 : ℝ))).mul_left (2 / η)
  have hf := h.sub (hasSum_ite_eq (0 : ℤ × ℤ) (a 0))
  refine (hf.norm_le_of_bounded hg fun k => ?_).trans ?_
  · by_cases hk : k = 0
    · subst hk
      simp
    · rw [ite_eq_right hk, ite_eq_right hk, sub_zero, sub_zero, ← hpow]
      exact hb k hk
  · have e : (1 + q) / (1 - q) * ((1 + q) / (1 - q)) - 1 = 4 * q / (1 - q) ^ 2 := by
      have : 1 - q ≠ 0 := (sub_pos.2 hq1).ne'
      field_simp
      ring
    rw [e, ← hq]
    have h3 : (1 - Real.exp (-t₀)) ^ 2 ≤ (1 - q) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.2 hq₀.le) (by linarith) 2
    have h4 : 4 * q / (1 - q) ^ 2 ≤ 4 * q / (1 - Real.exp (-t₀)) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos (sub_pos.2 hq₀) 2) h3
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    ring

/-- The plane kernel at the origin is the torus integral `F_∞` (§17.2). -/
private lemma freeKernel_planeKernel_zero (z : ℂ) : planeKernel z 0 = freeTorusAvg z := by
  simp [planeKernel, freeTorusAvg]

/-- The free average on the grid of side `l` against the torus integral `F_∞` of §17.2, with the
error `exp(−c l Im z/|4 − z|^{1/2})`. -/
theorem edgeGreen_sub_torus : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (l : ℕ) [NeZero l] (z : ℂ), 0 < z.im →
    ‖(4 : ℂ) - z‖ ≤ 1 → 1 ≤ (l : ℝ) * (z.im / Real.sqrt ‖(4 : ℂ) - z‖) →
    ‖freeGreenAvg l z - freeTorusAvg z‖ ≤ C / z.im *
      Real.exp (-(c * ((l : ℝ) * (z.im / Real.sqrt ‖(4 : ℂ) - z‖)))) := by
  refine ⟨1 / 16, 8 / (1 - Real.exp (-(1 / 16))) ^ 2, by norm_num, ?_,
    fun l _ z hz hz1 hl => ?_⟩
  · have : Real.exp (-(1 / 16)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have := sub_pos.2 this
    positivity
  have hsum : HasSum (fun k : ℤ × ℤ => planeKernel z ((l : ℤ) * k.1, (l : ℤ) * k.2))
      (freeGreenAvg l z) := by
    have h := freeKernel_hasSum_planeKernel l z hz 0 0
    rw [freeKernel_diag] at h
    simpa using h
  have h0 : planeKernel z ((l : ℤ) * (0 : ℤ × ℤ).1, (l : ℤ) * (0 : ℤ × ℤ).2) =
      freeTorusAvg z := by
    rw [← freeKernel_planeKernel_zero]
    simp [Prod.zero_eq_mk]
  have h := freeKernel_norm_tail_le hsum (η := z.im)
    (t := (l : ℝ) * (z.im / Real.sqrt ‖(4 : ℂ) - z‖) / 16) (t₀ := 1 / 16) hz (by norm_num)
    (by linarith) fun k _ => by
      refine (freeKernel_norm_planeKernel_le hz hz1 _).trans_eq ?_
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
      push_cast
      ring_nf
  rw [h0] at h
  refine h.trans_eq ?_
  ring_nf

/-! ### Holomorphy in the spectral parameter and the derivative -/

/-- The free average on the grid is holomorphic on the upper half-plane. -/
private lemma freeKernel_differentiableAt_grid (l : ℕ) [NeZero l] {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (freeGreenAvg l) z := by
  change DifferentiableAt ℂ (fun w => ((l : ℂ) ^ 2)⁻¹ *
    ∑ k : Site l, ((symbol (freq l k.1, freq l k.2) : ℂ) - w)⁻¹) z
  refine (DifferentiableAt.fun_sum fun k _ => ?_).const_mul _
  refine (differentiableAt_id.const_sub _).inv (sub_ne_zero.2 fun h => ?_)
  have := congrArg Complex.im h
  simp only [Complex.ofReal_im] at this
  linarith

/-- The free average on the grid is at most `1/Im z` in modulus. -/
private lemma freeKernel_norm_grid_le (l : ℕ) [NeZero l] {z : ℂ} (hz : 0 < z.im) :
    ‖freeGreenAvg l z‖ ≤ 1 / z.im := by
  change ‖((l : ℂ) ^ 2)⁻¹ *
    ∑ k : Site l, ((symbol (freq l k.1, freq l k.2) : ℂ) - z)⁻¹‖ ≤ 1 / z.im
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have h1 : ∀ k : Site l, ‖((symbol (freq l k.1, freq l k.2) : ℂ) - z)⁻¹‖ ≤ z.im⁻¹ := by
    intro k
    rw [norm_inv]
    refine inv_anti₀ hz ?_
    simpa [abs_of_pos hz] using
      Complex.abs_im_le_norm ((symbol (freq l k.1, freq l k.2) : ℂ) - z)
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le_of_le _ fun k _ => h1 k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, one_div]
  push_cast
  ring

/-- The torus integral `F_∞` is holomorphic on the upper half-plane, as a locally uniform limit of
the grid averages. -/
private lemma freeKernel_differentiableAt_torus {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ freeTorusAvg z := by
  have hU : ∀ w ∈ Metric.ball z (z.im / 2), z.im / 2 ≤ w.im := fun w hw => by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h1 := (abs_le.1 ((Complex.abs_im_le_norm (w - z)).trans hw.le)).1
    rw [Complex.sub_im] at h1
    linarith
  have hlim : TendstoUniformlyOn (fun n : ℕ => freeGreenAvg (n + 1)) freeTorusAvg Filter.atTop
      (Metric.ball z (z.im / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h0 : Filter.Tendsto (fun n : ℕ => 8 * π / (z.im / 2) ^ 2 * (1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (8 * π / (z.im / 2) ^ 2)
      rwa [mul_zero] at this
    filter_upwards [h0.eventually_lt_const hε] with n hn w hw
    have hw' := hU w hw
    have hw0 : 0 < w.im := by linarith
    rw [dist_comm, dist_eq_norm]
    refine (freeGreenAvg_sub_freeTorusAvg (L := n + 1) w hw0).trans_lt (lt_of_le_of_lt ?_ hn)
    rw [div_mul_div_comm, mul_one, mul_comm ((z.im / 2) ^ 2), Nat.cast_add_one]
    gcongr
  have hd : DifferentiableOn ℂ freeTorusAvg (Metric.ball z (z.im / 2)) :=
    hlim.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun n w hw =>
        (freeKernel_differentiableAt_grid (n + 1)
          (by linarith [hU w hw])).differentiableWithinAt) Metric.isOpen_ball
  exact hd.differentiableAt (Metric.ball_mem_nhds z (by positivity))

/-- The derivative of the free average on the grid against the derivative of the torus integral
(§17.2). -/
theorem edgeGreen_deriv_sub_torus : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (z : ℂ), 0 < z.im → ‖(4 : ℂ) - z‖ ≤ 1 / 2 →
    1 ≤ (l : ℝ) * (z.im / Real.sqrt ‖(4 : ℂ) - z‖) →
    ‖deriv (freeGreenAvg l) z - deriv freeTorusAvg z‖ ≤ C / z.im ^ 2 *
      Real.exp (-(c * ((l : ℝ) * (z.im / Real.sqrt ‖(4 : ℂ) - z‖)))) := by
  obtain ⟨c, C, hc, hC, h⟩ := edgeGreen_sub_torus
  have h6 : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨c / Real.sqrt 6, max (4 * C) (12 * Real.exp c), by positivity,
    lt_max_of_lt_left (by positivity), fun l _ z hz hz1 _ => ?_⟩
  have hηW : z.im ≤ ‖(4 : ℂ) - z‖ := by
    simpa [abs_of_pos hz] using Complex.abs_im_le_norm ((4 : ℂ) - z)
  have hW0 : 0 < ‖(4 : ℂ) - z‖ := hz.trans_le hηW
  have hR : 0 < z.im / 2 := by positivity
  have hdisk : ∀ w : ℂ, ‖w - z‖ ≤ z.im / 2 →
      z.im / 2 ≤ w.im ∧ ‖(4 : ℂ) - w‖ ≤ 3 * ‖(4 : ℂ) - z‖ / 2 := fun w hw => by
    constructor
    · have h1 := (abs_le.1 ((Complex.abs_im_le_norm (w - z)).trans hw)).1
      rw [Complex.sub_im] at h1
      linarith
    · have h1 := norm_sub_le_norm_sub_add_norm_sub (4 : ℂ) z w
      rw [norm_sub_rev z w] at h1
      linarith
  have hdc : DiffContOnCl ℂ (fun w => freeGreenAvg l w - freeTorusAvg w)
      (Metric.ball z (z.im / 2)) := by
    refine DifferentiableOn.diffContOnCl fun w hw => ?_
    rw [closure_ball z hR.ne', Metric.mem_closedBall, dist_eq_norm] at hw
    have hw0 : 0 < w.im := hR.trans_le (hdisk w hw).1
    exact ((freeKernel_differentiableAt_grid l hw0).fun_sub
      (freeKernel_differentiableAt_torus hw0)).differentiableWithinAt
  have hcauchy : ∀ B : ℝ,
      (∀ w ∈ Metric.sphere z (z.im / 2), ‖freeGreenAvg l w - freeTorusAvg w‖ ≤ B) →
      ‖deriv (freeGreenAvg l) z - deriv freeTorusAvg z‖ ≤ B / (z.im / 2) := fun B hB => by
    rw [← deriv_fun_sub (freeKernel_differentiableAt_grid l hz)
      (freeKernel_differentiableAt_torus hz)]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdc hB
  obtain ⟨r, hr⟩ : ∃ r, r = z.im / Real.sqrt ‖(4 : ℂ) - z‖ := ⟨_, rfl⟩
  rw [← hr]
  rcases le_or_gt (Real.sqrt 6) ((l : ℝ) * r) with hbig | hsmall
  · refine (hcauchy (C / (z.im / 2) * Real.exp (-(c / Real.sqrt 6 * ((l : ℝ) * r))))
      fun w hw => ?_).trans ?_
    · rw [mem_sphere_iff_norm] at hw
      obtain ⟨hwim, hwW⟩ := hdisk w hw.le
      have hw0 : 0 < w.im := hR.trans_le hwim
      have hww : 0 < ‖(4 : ℂ) - w‖ := by
        refine hw0.trans_le ?_
        simpa [abs_of_pos hw0] using Complex.abs_im_le_norm ((4 : ℂ) - w)
      have hrw : r / Real.sqrt 6 ≤ w.im / Real.sqrt ‖(4 : ℂ) - w‖ := by
        have h2 : Real.sqrt ‖(4 : ℂ) - z‖ * Real.sqrt 6 =
            2 * Real.sqrt (3 * ‖(4 : ℂ) - z‖ / 2) := by
          rw [← Real.sqrt_mul (norm_nonneg _),
            show ‖(4 : ℂ) - z‖ * 6 = 2 ^ 2 * (3 * ‖(4 : ℂ) - z‖ / 2) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
        have h3 : r / Real.sqrt 6 = z.im / 2 / Real.sqrt (3 * ‖(4 : ℂ) - z‖ / 2) := by
          rw [hr, div_div, h2, div_div]
        rw [h3]
        exact div_le_div₀ hw0.le hwim (Real.sqrt_pos.2 hww) (Real.sqrt_le_sqrt hwW)
      have hlw : (l : ℝ) * r / Real.sqrt 6 ≤ (l : ℝ) * (w.im / Real.sqrt ‖(4 : ℂ) - w‖) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hrw (Nat.cast_nonneg _)
      refine (h l w hw0 (by linarith) (((one_le_div h6).2 hbig).trans hlw)).trans ?_
      refine mul_le_mul (div_le_div_of_nonneg_left hC.le hR hwim)
        (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity)
      calc c / Real.sqrt 6 * ((l : ℝ) * r) = c * ((l : ℝ) * r / Real.sqrt 6) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlw hc.le
    · have e : ∀ E : ℝ, C / (z.im / 2) * E / (z.im / 2) = 4 * C / z.im ^ 2 * E := fun E => by
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (Real.exp_pos _).le
  · refine (hcauchy (6 / z.im) fun w hw => ?_).trans ?_
    · rw [mem_sphere_iff_norm] at hw
      obtain ⟨hwim, hwW⟩ := hdisk w hw.le
      have hw0 : 0 < w.im := hR.trans_le hwim
      have h1 := freeKernel_norm_grid_le l hw0
      have h2 := freeKernel_norm_planeKernel_le (z := w) hw0 (by linarith) 0
      simp only [Prod.fst_zero, Prod.snd_zero, Int.natAbs_zero, Nat.cast_zero, add_zero, mul_zero,
        neg_zero, Real.exp_zero, mul_one, freeKernel_planeKernel_zero] at h2
      refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [← add_div, div_le_div_iff₀ hw0 hz]
      linarith
    · have he : 1 ≤ Real.exp c * Real.exp (-(c / Real.sqrt 6 * ((l : ℝ) * r))) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have : c / Real.sqrt 6 * ((l : ℝ) * r) ≤ c := by
          rw [div_mul_eq_mul_div, div_le_iff₀ h6]
          exact mul_le_mul_of_nonneg_left hsmall.le hc.le
        linarith
      calc 6 / z.im / (z.im / 2) = 12 / z.im ^ 2 * 1 := by
            field_simp
            ring
        _ ≤ 12 / z.im ^ 2 * (Real.exp c * Real.exp (-(c / Real.sqrt 6 * ((l : ℝ) * r)))) :=
            mul_le_mul_of_nonneg_left he (by positivity)
        _ = 12 * Real.exp c / z.im ^ 2 * Real.exp (-(c / Real.sqrt 6 * ((l : ℝ) * r))) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (Real.exp_pos _).le

/-! ### The kernel in the fundamental domain -/

/-- In the fundamental domain `|y| ≤ l/2` the copy `y + lk` has length at least `l|k|/2`. -/
private lemma freeKernel_le_natAbs_copy {l : ℕ} {y k : ℤ} (hy : 2 * |y| ≤ l) :
    l * k.natAbs ≤ 2 * (y + l * k).natAbs := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have h1 : ((l : ℤ) * k).natAbs ≤ (y + l * k).natAbs + y.natAbs := by
    have := Int.natAbs_sub_le (y + l * k) y
    rwa [add_sub_cancel_left] at this
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
  have h2 : 2 * y.natAbs ≤ l := by
    rw [Int.abs_eq_natAbs] at hy
    exact_mod_cast hy
  have h3 : l ≤ l * k.natAbs := Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 hk)
  omega

/-- The torus kernel against the plane kernel in the fundamental domain `|y₁|, |y₂| ≤ l/2`
(§17.2). -/
theorem edgeKernel_sub_plane : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (l : ℕ) [NeZero l] (z : ℂ), 0 < z.im →
    ‖(4 : ℂ) - z‖ ≤ 1 → 1 ≤ (l : ℝ) * (z.im / Real.sqrt ‖(4 : ℂ) - z‖) →
    ∀ y : ℤ × ℤ, 2 * |y.1| ≤ l → 2 * |y.2| ≤ l →
    ‖freeKernel l z ((y.1 : ZMod l), (y.2 : ZMod l)) 0 - planeKernel z y‖ ≤ C / z.im *
      Real.exp (-(c * ((l : ℝ) * (z.im / Real.sqrt ‖(4 : ℂ) - z‖)))) := by
  refine ⟨1 / 32, 8 / (1 - Real.exp (-(1 / 32))) ^ 2, by norm_num, ?_,
    fun l _ z hz hz1 hl y hy1 hy2 => ?_⟩
  · have : Real.exp (-(1 / 32)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have := sub_pos.2 this
    positivity
  have hsum : HasSum (fun k : ℤ × ℤ => planeKernel z (y.1 + (l : ℤ) * k.1, y.2 + (l : ℤ) * k.2))
      (freeKernel l z ((y.1 : ZMod l), (y.2 : ZMod l)) 0) := by
    have h := freeKernel_hasSum_planeKernel l z hz ((y.1 : ZMod l), (y.2 : ZMod l)) 0
    simp only [sub_zero, ZMod.val_intCast] at h
    refine ((Equiv.addRight (y.1 / (l : ℤ), y.2 / (l : ℤ))).hasSum_iff.2 h).congr_fun fun k => ?_
    simp only [Function.comp_apply, Equiv.coe_addRight, Prod.fst_add, Prod.snd_add]
    refine congrArg (planeKernel z) (Prod.ext ?_ ?_)
    · simp only
      linear_combination -(Int.emod_add_mul_ediv y.1 l)
    · simp only
      linear_combination -(Int.emod_add_mul_ediv y.2 l)
  have h0 : planeKernel z (y.1 + (l : ℤ) * (0 : ℤ × ℤ).1, y.2 + (l : ℤ) * (0 : ℤ × ℤ).2) =
      planeKernel z y := by
    simp
  obtain ⟨r, hr⟩ : ∃ r, r = z.im / Real.sqrt ‖(4 : ℂ) - z‖ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  rw [← hr] at hl ⊢
  have h := freeKernel_norm_tail_le hsum (η := z.im) (t := (l : ℝ) * r / 32) (t₀ := 1 / 32) hz
    (by norm_num) (by linarith) fun k _ => by
      refine (freeKernel_norm_planeKernel_le hz hz1 _).trans ?_
      rw [← hr]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
      have c1 : (l : ℝ) * k.1.natAbs ≤ 2 * ((y.1 + l * k.1).natAbs : ℝ) := by
        exact_mod_cast freeKernel_le_natAbs_copy (k := k.1) hy1
      have c2 : (l : ℝ) * k.2.natAbs ≤ 2 * ((y.2 + l * k.2).natAbs : ℝ) := by
        exact_mod_cast freeKernel_le_natAbs_copy (k := k.2) hy2
      have c3 := mul_le_mul_of_nonneg_left (add_le_add c1 c2)
        (show (0 : ℝ) ≤ r / 32 by positivity)
      linarith
  rw [h0] at h
  refine h.trans_eq ?_
  ring_nf

end AndersonEdge
