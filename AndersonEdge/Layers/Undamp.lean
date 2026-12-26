module

public import AndersonEdge.Pins.Response
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# Undoing the damping

The shift of a real pin by `-i a` in the mean square of a response, and the readings at zero real
pins against those at the real pins, §50.3 [sub:propagation-3] and §50 [sec:propagation].
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Layers

open Pins

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-! ### One variable -/

/-- The integral of a real quadratic. -/
private theorem undamp_quad (A B D a b : ℝ) :
    ∫ t in a..b, (A + B * t + D * t ^ 2) =
      A * (b - a) + B * (b ^ 2 - a ^ 2) / 2 + D * (b ^ 3 - a ^ 3) / 3 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => A * t + B * t ^ 2 / 2 + D * t ^ 3 / 3)
      (A + B * t + D * t ^ 2) t := by
    intro t
    have h := (((hasDerivAt_id t).const_mul A).add
      (((hasDerivAt_pow 2 t).const_mul B).div_const 2)).add
        (((hasDerivAt_pow 3 t).const_mul D).div_const 3)
    refine h.congr_deriv ?_
    push_cast
    ring
  have hc : Continuous fun t : ℝ => A + B * t + D * t ^ 2 := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  ring

/-- The mean square of an affine function on an interval of length at least `w` bounds the square
of its slope. -/
private theorem undamp_affine {w a b : ℝ} (hw : 0 ≤ w) (hab : w ≤ b - a) (α β : ℂ) :
    (b - a) * (‖α‖ ^ 2 * w ^ 2 / 12) ≤ ∫ t in a..b, ‖α * t + β‖ ^ 2 := by
  have hsq : ∀ t : ℝ, ‖α * t + β‖ ^ 2 = (β.re ^ 2 + β.im ^ 2) +
      (2 * (α.re * β.re + α.im * β.im)) * t + (α.re ^ 2 + α.im ^ 2) * t ^ 2 := by
    intro t
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, zero_add]
    ring
  have hI : ∫ t in a..b, ‖α * t + β‖ ^ 2 = (b - a) *
      (‖α * (((a + b) / 2 : ℝ) : ℂ) + β‖ ^ 2 + ‖α‖ ^ 2 * (b - a) ^ 2 / 12) := by
    simp only [hsq]
    rw [undamp_quad, Complex.sq_norm α, Complex.normSq_apply]
    ring
  rw [hI]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hab 2) (sq_nonneg ‖α‖)
  linarith [sq_nonneg ‖α * (((a + b) / 2 : ℝ) : ℂ) + β‖]

/-- A part dominated by `F` and a part of mean square at most `δ²` times that of `F`. -/
private theorem undamp_young {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) {F G H K : ℝ → ℂ}
    (hF : Continuous F) (hG : Continuous G) (hK : Continuous K) (hGHK : ∀ t, G t = H t + K t)
    (hH : ∀ t, ‖H t‖ ≤ ‖F t‖)
    (hKI : ∫ t in a..b, ‖K t‖ ^ 2 ≤ δ ^ 2 * ∫ t in a..b, ‖F t‖ ^ 2) :
    ∫ t in a..b, ‖G t‖ ^ 2 ≤ (1 + δ) ^ 2 * ∫ t in a..b, ‖F t‖ ^ 2 := by
  have hpt : ∀ t, ‖G t‖ ^ 2 ≤ (1 + δ) * ‖F t‖ ^ 2 + (1 + δ⁻¹) * ‖K t‖ ^ 2 := by
    intro t
    have h1 : ‖G t‖ ≤ ‖F t‖ + ‖K t‖ := by
      rw [hGHK]
      exact (norm_add_le _ _).trans (add_le_add (hH t) le_rfl)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : 0 ≤ δ⁻¹ * (δ * ‖F t‖ - ‖K t‖) ^ 2 := by positivity
    have e : δ⁻¹ * (δ * ‖F t‖ - ‖K t‖) ^ 2 =
        δ * ‖F t‖ ^ 2 - 2 * ‖F t‖ * ‖K t‖ + δ⁻¹ * ‖K t‖ ^ 2 := by
      field_simp
      ring
    linarith
  have cF : Continuous fun t => ‖F t‖ ^ 2 := hF.norm.pow 2
  have cG : Continuous fun t => ‖G t‖ ^ 2 := hG.norm.pow 2
  have cK : Continuous fun t => ‖K t‖ ^ 2 := hK.norm.pow 2
  have iF : IntervalIntegrable (fun t => (1 + δ) * ‖F t‖ ^ 2) volume a b :=
    (cF.intervalIntegrable _ _).const_mul _
  have iK : IntervalIntegrable (fun t => (1 + δ⁻¹) * ‖K t‖ ^ 2) volume a b :=
    (cK.intervalIntegrable _ _).const_mul _
  have h4 := intervalIntegral.integral_mono_on hab (cG.intervalIntegrable (μ := volume) a b)
    (iF.add iK) fun t _ => hpt t
  rw [intervalIntegral.integral_add iF iK, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h4
  have h5 := mul_le_mul_of_nonneg_left hKI (show 0 ≤ 1 + δ⁻¹ by positivity)
  have e : ∀ X : ℝ, (1 + δ) * X + (1 + δ⁻¹) * (δ ^ 2 * X) = (1 + δ) ^ 2 * X := fun X => by
    field_simp
    ring
  linarith [e (∫ t in a..b, ‖F t‖ ^ 2)]

/-- The denominator of the Poisson kernel does not vanish, and the integral of the kernel over an
interval is at most `π / y`. -/
private theorem undamp_poisson {x y a b : ℝ} (hy : 0 < y) :
    (∀ t : ℝ, (t - x) ^ 2 + y ^ 2 ≠ 0) ∧
      ∫ t in a..b, ((t - x) ^ 2 + y ^ 2)⁻¹ ≤ Real.pi / y := by
  have hpos : ∀ t : ℝ, 0 < (t - x) ^ 2 + y ^ 2 := fun t => by positivity
  refine ⟨fun t => (hpos t).ne', ?_⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun t => y⁻¹ * Real.arctan ((t - x) / y))
      ((t - x) ^ 2 + y ^ 2)⁻¹ t := by
    intro t
    have h1 : HasDerivAt (fun t => (t - x) / y) (1 / y) t :=
      ((hasDerivAt_id t).sub_const x).div_const y
    refine (h1.arctan.const_mul y⁻¹).congr_deriv ?_
    have h2 := (hpos t).ne'
    field_simp
    ring
  have hc : Continuous fun t : ℝ => ((t - x) ^ 2 + y ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun t => (hpos t).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _),
    ← mul_sub, show Real.pi / y = y⁻¹ * Real.pi from div_eq_inv_mul _ _]
  have h1 := Real.arctan_lt_pi_div_two ((b - x) / y)
  have h2 := Real.neg_pi_div_two_lt_arctan ((a - x) / y)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The inequality of §50.3 [sub:propagation-3] for the integrals over the interval, with a
positive shift. -/
private theorem undamp_real {w a b a₁ : ℝ} {p q p' q' : ℂ} (hw : 0 < w) (ha : -(2 * w) ≤ a)
    (ha' : a ≤ -(w / 2)) (hb : w / 2 ≤ b) (hb' : b ≤ 2 * w) (h1 : 0 < a₁) (h2 : a₁ ≤ w)
    (hpole : ∀ z : ℂ, z.im ≤ 0 → p' + q' * z ≠ 0) :
    ∫ t in a..b, ‖(p + q * (t - a₁ * Complex.I)) / (p' + q' * (t - a₁ * Complex.I))‖ ^ 2 ≤
      (1 + 74 * Real.sqrt (a₁ / w)) ^ 2 *
        ∫ t in a..b, ‖(p + q * t) / (p' + q' * t)‖ ^ 2 := by
  have hlen : w ≤ b - a := by linarith
  have hab : a ≤ b := by linarith
  have hL : 0 ≤ b - a := sub_nonneg.2 hab
  have hden : ∀ t : ℝ, p' + q' * (t : ℂ) ≠ 0 := fun t => hpole _ (by simp)
  have hden' : ∀ t : ℝ, p' + q' * ((t : ℂ) - a₁ * Complex.I) ≠ 0 := fun t =>
    hpole _ (by simpa using h1.le)
  have hF : Continuous fun t : ℝ => (p + q * t) / (p' + q' * t) :=
    Continuous.div (by fun_prop) (by fun_prop) hden
  have hG : Continuous fun t : ℝ =>
      (p + q * (t - a₁ * Complex.I)) / (p' + q' * (t - a₁ * Complex.I)) :=
    Continuous.div (by fun_prop) (by fun_prop) hden'
  have hδ : 0 < 74 * Real.sqrt (a₁ / w) :=
    mul_pos (by norm_num) (Real.sqrt_pos.2 (div_pos h1 hw))
  have hδ2 : (74 * Real.sqrt (a₁ / w)) ^ 2 = 5476 * (a₁ / w) := by
    rw [mul_pow, Real.sq_sqrt (div_pos h1 hw).le]
    norm_num
  set I := ∫ t in a..b, ‖(p + q * t) / (p' + q' * t)‖ ^ 2 with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have haw : 0 ≤ a₁ / w := (div_pos h1 hw).le
  by_cases hq : q' = 0
  · have hp' : p' ≠ 0 := by simpa [hq] using hpole 0 (by simp)
    refine undamp_young hab hδ hF hG (K := fun _ => -(a₁ * Complex.I * (q / p')))
      continuous_const (H := fun t : ℝ => (p + q * t) / (p' + q' * t)) ?_ (fun _ => le_rfl) ?_
    · intro t
      simp only [hq, zero_mul, add_zero]
      ring
    · rw [hδ2, ← hI, intervalIntegral.integral_const, smul_eq_mul, norm_neg, norm_mul, norm_mul,
        Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg h1.le, mul_one]
      have hFI : (b - a) * (‖q / p'‖ ^ 2 * w ^ 2 / 12) ≤ I := by
        refine (undamp_affine hw.le hlen (q / p') (p / p')).trans (le_of_eq ?_)
        refine intervalIntegral.integral_congr fun t _ => ?_
        have e : (p + q * t) / (p' + q' * t) = q / p' * t + p / p' := by
          rw [hq, zero_mul, add_zero]
          ring
        simp only [e]
      have h3 : a₁ / w * ((b - a) * (‖q / p'‖ ^ 2 * w ^ 2 / 12)) =
          (b - a) * ‖q / p'‖ ^ 2 * (a₁ * w) / 12 := by
        field_simp
      have h4 := mul_le_mul_of_nonneg_left hFI haw
      have h5 : a₁ ^ 2 ≤ a₁ * w := by nlinarith
      have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hL (sq_nonneg ‖q / p'‖))
      have h7 := mul_nonneg haw hI0
      nlinarith
  · obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, z₀ = -p' / q' := ⟨_, rfl⟩
    have hfac : ∀ s : ℂ, p' + q' * s = q' * (s - z₀) := fun s => by
      rw [hz₀]
      field_simp
      ring
    have hy : 0 < z₀.im := by
      by_contra h
      exact hpole z₀ (not_lt.1 h) (by rw [hfac, sub_self, mul_zero])
    obtain ⟨α, hα⟩ : ∃ α : ℂ, α = q / q' := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β : ℂ, β = p / q' := ⟨_, rfl⟩
    have hform : ∀ s : ℂ, (p + q * s) / (p' + q' * s) = (α * s + β) / (s - z₀) := fun s => by
      have e : p + q * s = q' * (α * s + β) := by
        rw [hα, hβ]
        field_simp
        ring
      rw [hfac, e, mul_div_mul_left _ _ hq]
    have hne1 : ∀ t : ℝ, (t : ℂ) - z₀ ≠ 0 := fun t h => by
      have := congrArg Complex.im h
      simp at this
      linarith
    have hne2 : ∀ t : ℝ, (t : ℂ) - a₁ * Complex.I - z₀ ≠ 0 := fun t h => by
      have := congrArg Complex.im h
      simp at this
      linarith
    have hmono : ∀ t : ℝ, ‖(t : ℂ) - z₀‖ ≤ ‖(t : ℂ) - a₁ * Complex.I - z₀‖ := fun t => by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
        add_zero, zero_sub]
      nlinarith [mul_pos h1 hy]
    have hK : Continuous fun t : ℝ => -(a₁ * Complex.I * α) / (t - a₁ * Complex.I - z₀) :=
      Continuous.div continuous_const (by fun_prop) hne2
    refine undamp_young hab hδ hF hG hK
      (H := fun t : ℝ => (α * t + β) / (t - a₁ * Complex.I - z₀)) ?_ ?_ ?_
    · intro t
      rw [hform]
      ring
    · intro t
      rw [hform, norm_div, norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.2 (hne1 t)) (hmono t)
    · rw [hδ2, ← hI]
      have hnum := undamp_affine hw.le hlen α β
      have cN : Continuous fun t : ℝ => ‖α * t + β‖ ^ 2 := by fun_prop
      have hKsq : Continuous fun t : ℝ =>
          ‖-(a₁ * Complex.I * α) / (t - a₁ * Complex.I - z₀)‖ ^ 2 := hK.norm.pow 2
      have hnorm : ‖-(a₁ * Complex.I * α)‖ = a₁ * ‖α‖ := by
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg h1.le, mul_one]
      have hcomp : ∀ R : ℝ, (∀ t ∈ Set.Icc a b, ‖(t : ℂ) - z₀‖ ≤ R) →
          ∫ t in a..b, ‖α * t + β‖ ^ 2 ≤ R ^ 2 * I := by
        intro R hR
        rw [hI, ← intervalIntegral.integral_const_mul]
        have cF : Continuous fun t : ℝ => ‖(p + q * t) / (p' + q' * t)‖ ^ 2 := hF.norm.pow 2
        refine intervalIntegral.integral_mono_on hab (cN.intervalIntegrable _ _)
          ((cF.intervalIntegrable _ _).const_mul _) fun t ht => ?_
        have e : ‖α * t + β‖ = ‖(p + q * t) / (p' + q' * t)‖ * ‖(t : ℂ) - z₀‖ := by
          rw [hform, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hne1 t))]
        rw [e, mul_pow, mul_comm (R ^ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hR t ht) 2)
          (sq_nonneg _)
      have habs : ∀ t ∈ Set.Icc a b, ‖(t : ℂ)‖ ≤ 2 * w := fun t ht => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨ha.trans ht.1, ht.2.trans hb'⟩
      by_cases hz : ‖z₀‖ ≤ 10 * w
      · have h3 := hcomp (12 * w) fun t ht => by
          refine (norm_sub_le _ _).trans ?_
          linarith [habs t ht]
        have h4 : (b - a) * ‖α‖ ^ 2 ≤ 1728 * I := by
          have h5 : w ^ 2 * ((b - a) * ‖α‖ ^ 2) ≤ w ^ 2 * (1728 * I) := by
            linear_combination 12 * (hnum.trans h3)
          exact le_of_mul_le_mul_left h5 (pow_pos hw 2)
        have hyy : 0 < z₀.im + a₁ := by linarith
        have h6 : ∫ t in a..b, ‖-(a₁ * Complex.I * α) / (t - a₁ * Complex.I - z₀)‖ ^ 2 =
            (a₁ * ‖α‖) ^ 2 * ∫ t in a..b, ((t - z₀.re) ^ 2 + (z₀.im + a₁) ^ 2)⁻¹ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => ?_
          have e : ‖(t : ℂ) - a₁ * Complex.I - z₀‖ ^ 2 =
              (t - z₀.re) ^ 2 + (z₀.im + a₁) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
              sub_zero, add_zero, zero_sub]
            ring
          rw [norm_div, div_pow, hnorm, e, div_eq_mul_inv]
        have h7 : ∫ t in a..b, ‖-(a₁ * Complex.I * α) / (t - a₁ * Complex.I - z₀)‖ ^ 2 ≤
            a₁ * ‖α‖ ^ 2 * Real.pi := by
          rw [h6]
          refine (mul_le_mul_of_nonneg_left (undamp_poisson hyy).2 (sq_nonneg _)).trans ?_
          rw [mul_div_assoc', div_le_iff₀ hyy]
          have : 0 ≤ a₁ * ‖α‖ ^ 2 * Real.pi * z₀.im := by positivity
          linear_combination this
        have h8 : w * (a₁ * ‖α‖ ^ 2 * Real.pi) ≤ w * (5476 * (a₁ / w) * I) := by
          have e : w * (5476 * (a₁ / w) * I) = a₁ * (5476 * I) := by
            field_simp
          rw [e]
          have h9 : w * ‖α‖ ^ 2 ≤ 1728 * I :=
            (mul_le_mul_of_nonneg_right hlen (sq_nonneg _)).trans h4
          have h10 : 1728 * I * Real.pi ≤ 5476 * I := by
            nlinarith [mul_le_mul_of_nonneg_left Real.pi_lt_d2.le hI0]
          have h11 := mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right h9 Real.pi_pos.le).trans h10) h1.le
          linear_combination h11
        exact h7.trans (le_of_mul_le_mul_left h8 hw)
      · have hZ : 10 * w < ‖z₀‖ := not_le.1 hz
        have hZ0 : 0 < ‖z₀‖ := by linarith
        have h3 := hcomp (6 / 5 * ‖z₀‖) fun t ht => by
          refine (norm_sub_le _ _).trans ?_
          linarith [habs t ht]
        have h4 : ∀ t ∈ Set.Icc a b, 4 / 5 * ‖z₀‖ ≤ ‖(t : ℂ) - z₀‖ := fun t ht => by
          have := norm_sub_norm_le z₀ (t : ℂ)
          rw [norm_sub_rev] at this
          linarith [habs t ht]
        have h5 : ∫ t in a..b, ‖-(a₁ * Complex.I * α) / (t - a₁ * Complex.I - z₀)‖ ^ 2 ≤
            (b - a) * (a₁ * ‖α‖ / (4 / 5 * ‖z₀‖)) ^ 2 := by
          have h := intervalIntegral.integral_mono_on hab (hKsq.intervalIntegrable _ _)
            (intervalIntegrable_const (c := (a₁ * ‖α‖ / (4 / 5 * ‖z₀‖)) ^ 2) (μ := volume))
            fun t ht => by
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              rw [norm_div, hnorm]
              exact div_le_div_of_nonneg_left (mul_nonneg h1.le (norm_nonneg _))
                (by linarith) ((h4 t ht).trans (hmono t))
          rwa [intervalIntegral.integral_const, smul_eq_mul] at h
        have h6 : (b - a) * (a₁ * ‖α‖ / (4 / 5 * ‖z₀‖)) ^ 2 * w ^ 2 ≤ 27 * a₁ ^ 2 * I := by
          have e : (b - a) * (a₁ * ‖α‖ / (4 / 5 * ‖z₀‖)) ^ 2 * w ^ 2 =
              (b - a) * (‖α‖ ^ 2 * w ^ 2 / 12) * (75 * a₁ ^ 2 / (4 * ‖z₀‖ ^ 2)) := by
            field_simp
            ring
          have e' : (6 / 5 * ‖z₀‖) ^ 2 * I * (75 * a₁ ^ 2 / (4 * ‖z₀‖ ^ 2)) =
              27 * a₁ ^ 2 * I := by
            field_simp
            ring
          rw [e, ← e']
          exact mul_le_mul_of_nonneg_right (hnum.trans h3) (by positivity)
        have h7 : 27 * a₁ ^ 2 * I ≤ 5476 * (a₁ / w) * I * w ^ 2 := by
          have e : 5476 * (a₁ / w) * I * w ^ 2 = 5476 * (a₁ * w) * I := by
            field_simp
          have h8 : a₁ ^ 2 ≤ a₁ * w := by nlinarith
          have h9 := mul_le_mul_of_nonneg_right h8 hI0
          have h10 : 0 ≤ a₁ * w * I := mul_nonneg (mul_pos h1 hw).le hI0
          rw [e]
          linarith
        exact h5.trans (le_of_mul_le_mul_right (h6.trans h7) (pow_pos hw 2))

/-- The lower integral of a continuous nonnegative function for the uniform law. -/
private theorem undamp_lintegral {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ t, 0 ≤ f t) :
    ∫⁻ t, ENNReal.ofReal (f t) ∂pinLaw a b =
      (ENNReal.ofReal (b - a))⁻¹ * ENNReal.ofReal (∫ t in a..b, f t) := by
  rw [pinLaw, lintegral_smul_measure, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal hf.continuousOn.integrableOn_Icc (ae_of_all _ h0),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

/-- One variable: a quotient of affine functions without pole in the closed lower half plane. -/
theorem undamp_scalar : ∃ C : ℝ, 0 < C ∧ ∀ (w a b a₁ : ℝ) (p q p' q' : ℂ), 0 < w →
    -(2 * w) ≤ a → a ≤ -(w / 2) → w / 2 ≤ b → b ≤ 2 * w → 0 ≤ a₁ → a₁ ≤ w →
    (∀ z : ℂ, z.im ≤ 0 → p' + q' * z ≠ 0) →
    ∫⁻ t, ENNReal.ofReal (‖(p + q * (t - a₁ * Complex.I)) / (p' + q' * (t - a₁ * Complex.I))‖ ^ 2)
        ∂pinLaw a b ≤
      ENNReal.ofReal ((1 + C * Real.sqrt (a₁ / w)) ^ 2) *
        ∫⁻ t, ENNReal.ofReal (‖(p + q * t) / (p' + q' * t)‖ ^ 2) ∂pinLaw a b := by
  refine ⟨74, by norm_num, fun w a b a₁ p q p' q' hw ha ha' hb hb' h0 h1 hpole => ?_⟩
  rcases h0.eq_or_lt with rfl | h0'
  · simp
  have hab : a ≤ b := by linarith
  have hden : ∀ t : ℝ, p' + q' * (t : ℂ) ≠ 0 := fun t => hpole _ (by simp)
  have hden' : ∀ t : ℝ, p' + q' * ((t : ℂ) - a₁ * Complex.I) ≠ 0 := fun t =>
    hpole _ (by simpa using h0)
  have hF : Continuous fun t : ℝ => (p + q * t) / (p' + q' * t) :=
    Continuous.div (by fun_prop) (by fun_prop) hden
  have hG : Continuous fun t : ℝ =>
      (p + q * (t - a₁ * Complex.I)) / (p' + q' * (t - a₁ * Complex.I)) :=
    Continuous.div (by fun_prop) (by fun_prop) hden'
  have cF : Continuous fun t : ℝ => ‖(p + q * t) / (p' + q' * t)‖ ^ 2 := hF.norm.pow 2
  have cG : Continuous fun t : ℝ =>
      ‖(p + q * (t - a₁ * Complex.I)) / (p' + q' * (t - a₁ * Complex.I))‖ ^ 2 := hG.norm.pow 2
  rw [undamp_lintegral hab cG fun _ => sq_nonneg _,
    undamp_lintegral hab cF fun _ => sq_nonneg _, mul_left_comm]
  gcongr
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (undamp_real hw ha ha' hb hb' h0' h1 hpole)

/-! ### All the damped columns -/

omit [Fintype ι] in
/-- The damped coefficients are passive. -/
private theorem undamp_damp_im (t : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (S : Finset ι) (j : ι) :
    (dampAt t a S j).im ≤ 0 := by
  unfold dampAt
  split_ifs <;> simp [ha]

omit [Fintype ι] in
/-- With no damped column the coefficients are the real pins. -/
private theorem undamp_damp_empty (t : ι → ℝ) (a : ℝ) : dampAt t a ∅ = pinC t := by
  funext l
  simp [dampAt, pinC]

omit [Fintype ι] in
/-- The coefficients along one real pin outside the damped set, before and after it is damped. -/
private theorem undamp_damp_update (t : ι → ℝ) (a τ : ℝ) {S : Finset ι} {j : ι} (hj : j ∉ S) :
    dampAt (Function.update t j τ) a S = Function.update (dampAt t a S) j (τ : ℂ) ∧
      dampAt (Function.update t j τ) a (insert j S) =
        Function.update (dampAt t a S) j ((τ : ℂ) - a * Complex.I) := by
  constructor <;> funext l <;> by_cases hl : l = j
  · subst hl
    simp [dampAt, hj]
  · simp [dampAt, hl]
  · subst hl
    simp [dampAt]
  · simp [dampAt, hl]

/-- The response at the damped coefficients depends continuously on the real pins. -/
private theorem undamp_continuous {ε a₁ : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) (q : V → ℂ) (g : V → ℝ) (ha : 0 ≤ a₁) (S : Finset ι) :
    Continuous fun t : ι → ℝ => arrV A J (dampAt t a₁ S) q g := by
  have hz : Continuous fun t : ι → ℝ => dampAt t a₁ S := by
    refine continuous_pi fun j => ?_
    unfold dampAt
    fun_prop
  have hM : Continuous fun t : ι → ℝ => arrA A J (dampAt t a₁ S) :=
    continuous_const.add ((continuous_const.matrix_mul hz.matrix_diagonal).matrix_mul
      continuous_const)
  have hD : ∀ t : ι → ℝ, arrD A J (dampAt t a₁ S) ≠ 0 := fun t =>
    (arr_isUnit hε h J (undamp_damp_im t ha S)).1.ne_zero
  have hDc : Continuous fun t : ι → ℝ => arrD A J (dampAt t a₁ S) := hM.matrix_det
  have hBc : Continuous fun t : ι → ℝ => arrB A J (dampAt t a₁ S) q g :=
    continuous_const.dotProduct (hM.matrix_adjugate.matrix_mulVec continuous_const)
  have e : (fun t : ι → ℝ => arrV A J (dampAt t a₁ S) q g) =
      fun t => arrB A J (dampAt t a₁ S) q g / arrD A J (dampAt t a₁ S) := by
    funext t
    rw [(arr_multiAffine A J q g).2.2 _ (hD t), mul_div_cancel_left₀ _ (hD t)]
  rw [e]
  exact hBc.div hDc hD

/-- The removal of the damping at the columns in `R` from the mean square of a response. -/
theorem undamp_all : ∃ C : ℝ, 0 < C ∧ ∀ (V ι : Type) [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] (ε w a₁ : ℝ) (a b : ι → ℝ) (A : Matrix V V ℂ) (J : Matrix V ι ℝ)
    (R : Finset ι) (q : V → ℂ) (g : V → ℝ), 0 < ε → HasHeight ε A → PinBox w a b → 0 ≤ a₁ →
    a₁ ≤ w →
    ∫⁻ t, ENNReal.ofReal (‖arrV A J (dampAt t a₁ R) q g‖ ^ 2) ∂boxLaw a b ≤
      ENNReal.ofReal ((1 + C * Real.sqrt (a₁ / w)) ^ (2 * R.card)) *
        ∫⁻ t, ENNReal.ofReal (‖arrV A J (pinC t) q g‖ ^ 2) ∂boxLaw a b := by
  obtain ⟨C, hC, H⟩ := undamp_scalar
  refine ⟨C, hC, fun V ι _ _ _ _ ε w a₁ a b A J R q g hε hA hB h0 h1 => ?_⟩
  have : ∀ j, IsProbabilityMeasure (pinLaw (a j) (b j)) := fun j => by
    have h2 := (hB.left j).2
    have h3 := (hB.right j).1
    have h4 := hB.pos
    constructor
    rw [pinLaw, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top]
  obtain ⟨F, hF⟩ : ∃ F : Finset ι → (ι → ℝ) → ℝ≥0∞,
      F = fun S t => ENNReal.ofReal (‖arrV A J (dampAt t a₁ S) q g‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0∞, K = ENNReal.ofReal ((1 + C * Real.sqrt (a₁ / w)) ^ 2) :=
    ⟨_, rfl⟩
  have hm : ∀ S, Measurable (F S) := fun S => by
    rw [hF]
    exact (((undamp_continuous hε hA J q g h0 S).norm.pow 2).measurable).ennreal_ofReal
  have step : ∀ (S : Finset ι) (j : ι), j ∉ S →
      ∫⁻ t, F (insert j S) t ∂boxLaw a b ≤ K * ∫⁻ t, F S t ∂boxLaw a b := by
    intro S j hj
    unfold boxLaw
    rw [← lintegral_const_mul K (hm S)]
    refine lintegral_le_of_lmarginal_le {j} (hm _) ((hm S).const_mul K) fun t => ?_
    simp only [lmarginal_singleton]
    have hmu : Measurable fun τ => F S (Function.update t j τ) :=
      (hm S).comp (measurable_update t)
    rw [lintegral_const_mul K hmu]
    obtain ⟨z, hz⟩ : ∃ z, z = dampAt t a₁ S := ⟨_, rfl⟩
    have hzim : ∀ (s : ℂ), s.im ≤ 0 → ∀ l, (Function.update z j s l).im ≤ 0 := fun s hs l => by
      by_cases hl : l = j
      · rw [hl, Function.update_self]
        exact hs
      · rw [Function.update_of_ne hl, hz]
        exact undamp_damp_im t h0 S l
    have hD : ∀ s : ℂ, s.im ≤ 0 → arrD A J (Function.update z j s) ≠ 0 := fun s hs =>
      (arr_isUnit hε hA J (hzim s hs)).1.ne_zero
    obtain ⟨p', hp'⟩ : ∃ d, d = arrD A J (Function.update z j 0) := ⟨_, rfl⟩
    obtain ⟨q', hq'⟩ : ∃ d, d = arrD A J (Function.update z j 1) - p' := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ d, d = arrB A J (Function.update z j 0) q g := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ d, d = arrB A J (Function.update z j 1) q g - p := ⟨_, rfl⟩
    have hDl : ∀ s : ℂ, arrD A J (Function.update z j s) = p' + q' * s := fun s => by
      rw [(arr_multiAffine A J q g).1 z j s, hq', hp']
      ring
    have hBl : ∀ s : ℂ, arrB A J (Function.update z j s) q g = p + r * s := fun s => by
      have h := (arr_multiAffine A J q g).2.1 z j s
      beta_reduce at h
      rw [h, hr, hp]
      ring
    have hV : ∀ s : ℂ, s.im ≤ 0 →
        arrV A J (Function.update z j s) q g = (p + r * s) / (p' + q' * s) := fun s hs => by
      rw [← hBl, ← hDl, (arr_multiAffine A J q g).2.2 _ (hD s hs),
        mul_div_cancel_left₀ _ (hD s hs)]
    have e1 : ∀ τ : ℝ, F (insert j S) (Function.update t j τ) = ENNReal.ofReal
        (‖(p + r * (τ - a₁ * Complex.I)) / (p' + q' * (τ - a₁ * Complex.I))‖ ^ 2) := fun τ => by
      simp only [hF]
      rw [(undamp_damp_update t a₁ τ hj).2, ← hz, hV _ (by simpa using h0)]
    have e2 : ∀ τ : ℝ, F S (Function.update t j τ) =
        ENNReal.ofReal (‖(p + r * τ) / (p' + q' * τ)‖ ^ 2) := fun τ => by
      simp only [hF]
      rw [(undamp_damp_update t a₁ τ hj).1, ← hz, hV _ (by simp)]
    simp only [e1, e2, hK]
    exact H w (a j) (b j) a₁ p r p' q' hB.pos (hB.left j).1 (hB.left j).2 (hB.right j).1
      (hB.right j).2 h0 h1 fun s hs => by
        rw [← hDl]
        exact hD s hs
  have all : ∀ S : Finset ι,
      ∫⁻ t, F S t ∂boxLaw a b ≤ K ^ S.card * ∫⁻ t, F ∅ t ∂boxLaw a b := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.card_insert_of_notMem hj, pow_succ', mul_assoc]
      refine (step S j hj).trans ?_
      gcongr
  have eK : ENNReal.ofReal ((1 + C * Real.sqrt (a₁ / w)) ^ (2 * R.card)) = K ^ R.card := by
    rw [hK, ← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
  have e0 : ∀ t : ι → ℝ, ENNReal.ofReal (‖arrV A J (pinC t) q g‖ ^ 2) = F ∅ t := fun t => by
    simp only [hF, undamp_damp_empty]
  have eR : ∀ t : ι → ℝ, ENNReal.ofReal (‖arrV A J (dampAt t a₁ R) q g‖ ^ 2) = F R t :=
    fun t => by simp only [hF]
  simp only [eK, e0, eR]
  exact all R

/-! ### The readings -/

open scoped Matrix.Norms.L2Operator in
/-- The block of the compression at columns with damping at least `β` has norm at most `1/β`. -/
private theorem undamp_block {ε β : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) {z : ι → ℂ} (hz : ∀ j, (z j).im ≤ 0) (hβ : 0 < β) {R : Finset ι}
    (hR : ∀ j ∈ R, (z j).im ≤ -β) (x : R → ℂ) :
    ‖WithLp.toLp 2 (blkOn (arrY A J z) R R *ᵥ x)‖ ≤ β⁻¹ * ‖WithLp.toLp 2 x‖ := by
  have h1 := (arr_blocks hε h J hz hβ hR R).1
  have h2 : ‖WithLp.toLp 2 (blkOn (arrY A J z) R R *ᵥ x)‖ ≤
      ‖blkOn (arrY A J z) R R‖ * ‖WithLp.toLp 2 x‖ := by
    simpa using (blkOn (arrY A J z) R R).l2_opNorm_mulVec (WithLp.toLp 2 x)
  exact h2.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

/-- The readings in `R` with the damping `-i a` there: two choices `t, t'` of the real pins in `R`,
with `|t - t'| ≤ 2 w`, give comparable norms. With `t' = 0` in `R` this is the comparison of `y_R`
with the readings at the real pins. -/
theorem drive_compare {ε w a₁ : ℝ} (hε : 0 < ε) (hw : 0 ≤ w) (ha : 0 < a₁) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) {R : Finset ι} {t t' : ι → ℝ}
    (ht : ∀ l ∉ R, t' l = t l) (hw' : ∀ l, |t' l - t l| ≤ 2 * w) (q : V → ℂ) :
    ∑ l ∈ R, ‖arrR A J (dampAt t' a₁ R) q l‖ ^ 2 ≤
      (1 + 2 * w / a₁) ^ 2 * ∑ l ∈ R, ‖arrR A J (dampAt t a₁ R) q l‖ ^ 2 := by
  have hz := undamp_damp_im t ha.le R
  have hz' := undamp_damp_im t' ha.le R
  have hu := (arr_update hε h J hz' hz q).2.1
  obtain ⟨z, hzd⟩ : ∃ z, z = dampAt t a₁ R := ⟨_, rfl⟩
  obtain ⟨z', hzd'⟩ : ∃ z', z' = dampAt t' a₁ R := ⟨_, rfl⟩
  rw [← hzd, ← hzd'] at hu ⊢
  rw [← hzd'] at hz'
  obtain ⟨r, hr⟩ : ∃ r, r = arrR A J z q := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = arrR A J z' q := ⟨_, rfl⟩
  rw [← hr, ← hr'] at hu ⊢
  have hsum : r' = r + arrY A J z' *ᵥ (diagonal (z - z') *ᵥ r) := by
    rw [eq_sub_iff_add_eq] at hu
    exact hu.symm
  have hdiff : ∀ l, (z - z') l = ((t l - t' l : ℝ) : ℂ) := fun l => by
    rw [Pi.sub_apply, hzd, hzd', dampAt, dampAt]
    push_cast
    ring
  obtain ⟨u, hud⟩ : ∃ u : R → ℂ, u = fun l : R => r l := ⟨_, rfl⟩
  obtain ⟨u', hud'⟩ : ∃ u' : R → ℂ, u' = fun l : R => r' l := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d : R → ℂ, d = fun l : R => ((t l - t' l : ℝ) : ℂ) * r l := ⟨_, rfl⟩
  have huv : u' = u + blkOn (arrY A J z') R R *ᵥ d := by
    funext l
    have e : (arrY A J z' *ᵥ (diagonal (z - z') *ᵥ r)) l =
        (blkOn (arrY A J z') R R *ᵥ d) l := by
      have h1 : ∀ m, (diagonal (z - z') *ᵥ r) m = ((t m - t' m : ℝ) : ℂ) * r m := fun m => by
        rw [mulVec_diagonal, hdiff]
      have h2 : (arrY A J z' *ᵥ (diagonal (z - z') *ᵥ r)) l =
          ∑ m ∈ R, arrY A J z' l m * (((t m - t' m : ℝ) : ℂ) * r m) := by
        have h3 : ∀ m ∉ R, arrY A J z' l m * (((t m - t' m : ℝ) : ℂ) * r m) = 0 := fun m hm => by
          rw [ht m hm, sub_self, Complex.ofReal_zero, zero_mul, mul_zero]
        rw [Finset.sum_subset (Finset.subset_univ R) fun m _ hm => h3 m hm]
        simp only [← h1]
        exact mulVec_apply_eq_sum _ _ _
      rw [h2, ← Finset.sum_coe_sort R]
      simp only [mulVec, dotProduct, hdd, blkOn, submatrix_apply]
    simp only [hud, hud', Pi.add_apply]
    rw [hsum, Pi.add_apply, e]
  have hnorm : ∀ x : R → ℂ, ‖WithLp.toLp 2 x‖ ^ 2 = ∑ l, ‖x l‖ ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq]
  have hd : ‖WithLp.toLp 2 d‖ ≤ 2 * w * ‖WithLp.toLp 2 u‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (norm_nonneg _))
    rw [mul_pow, hnorm, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have h3 : ‖((t l - t' l : ℝ) : ℂ)‖ ≤ 2 * w := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact hw' l
    have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h3 2)
      (sq_nonneg ‖r l‖)
    rw [hdd, hud]
    beta_reduce
    rwa [norm_mul, mul_pow]
  have hblk := undamp_block hε h J hz' ha (R := R) (fun j hj => by simp [hzd', dampAt, hj]) d
  have hfin : ‖WithLp.toLp 2 u'‖ ≤ (1 + 2 * w / a₁) * ‖WithLp.toLp 2 u‖ := by
    rw [huv, WithLp.toLp_add]
    refine (norm_add_le _ _).trans ?_
    have h1 := hblk.trans (mul_le_mul_of_nonneg_left hd (inv_nonneg.2 ha.le))
    have e : (1 + 2 * w / a₁) * ‖WithLp.toLp 2 u‖ =
        ‖WithLp.toLp 2 u‖ + a₁⁻¹ * (2 * w * ‖WithLp.toLp 2 u‖) := by
      ring
    rw [e]
    exact add_le_add le_rfl h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hfin 2
  rw [mul_pow, hnorm, hnorm, hud, hud'] at h2
  rwa [Finset.sum_coe_sort R fun l => ‖r' l‖ ^ 2,
    Finset.sum_coe_sort R fun l => ‖r l‖ ^ 2] at h2

end AndersonEdge.Layers
