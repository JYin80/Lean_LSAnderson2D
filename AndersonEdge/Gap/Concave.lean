module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Two integrals for concave functions of one Gaussian variable

The curvature of a concave function through second differences, and the integration by parts of
§69.2 [ss:limit:2], item 3. No smoothness is assumed, so crossings of eigenvalues need no separate
argument.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The lower limit of the second differences `(2S(t) - S(t + τ) - S(t - τ)) / τ²` along
`τ = 1 / (m + 1)`: the curvature `-S''` in §69.2 [ss:limit:2], item 3. -/
def bend (S : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  liminf (fun m : ℕ => ENNReal.ofReal
    (((m : ℝ) + 1) ^ 2 * (2 * S t - S (t + 1 / ((m : ℝ) + 1)) - S (t - 1 / ((m : ℝ) + 1))))) atTop

/-- The curvature is measurable. -/
theorem measurable_bend {S : ℝ → ℝ} (hS : Continuous S) : Measurable (bend S) := by
  unfold bend
  exact Measurable.liminf fun m => (Continuous.measurable (by fun_prop)).ennreal_ofReal

/-- A slope bound is nonnegative. -/
private lemma slope_nonneg {S : ℝ → ℝ} {L : ℝ} (hL : ∀ s t, |S s - S t| ≤ L * |s - t|) :
    0 ≤ L := by
  have h := hL 1 0
  simp only [sub_zero, abs_one, mul_one] at h
  exact (abs_nonneg _).trans h

/-- A function with a slope bound is Lipschitz. -/
private lemma lipschitz_of_slope {S : ℝ → ℝ} {L : ℝ} (hL : ∀ s t, |S s - S t| ≤ L * |s - t|) :
    LipschitzWith L.toNNReal S :=
  LipschitzWith.of_dist_le_mul fun s t => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L (slope_nonneg hL)]
    exact hL s t

private lemma secondDiff_nonneg {S : ℝ → ℝ} (hS : ConcaveOn ℝ Set.univ S) (τ t : ℝ) :
    0 ≤ 2 * S t - S (t + τ) - S (t - τ) := by
  have h := hS.2 (Set.mem_univ (t + τ)) (Set.mem_univ (t - τ))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : (1 / 2 : ℝ) * (t + τ) + 1 / 2 * (t - τ) = t := by ring
  rw [e] at h
  linarith

/-- The second difference telescopes on an interval. -/
private lemma intervalIntegral_secondDiff_le {S : ℝ → ℝ} (hc : Continuous S) {L : ℝ}
    (hL : ∀ s t, |S s - S t| ≤ L * |s - t|) {τ : ℝ} (hτ : 0 ≤ τ) (T : ℝ) :
    ∫ t in (-T)..T, (2 * S t - S (t + τ) - S (t - τ)) ≤ 2 * L * τ ^ 2 := by
  have hL0 := slope_nonneg hL
  have hi : ∀ a b : ℝ, IntervalIntegrable S volume a b := fun a b => hc.intervalIntegrable a b
  have hr : ∀ a b : ℝ, IntervalIntegrable (fun t => S (t + τ)) volume a b := fun a b =>
    (by fun_prop : Continuous fun t => S (t + τ)).intervalIntegrable a b
  have hl : ∀ a b : ℝ, IntervalIntegrable (fun t => S (t - τ)) volume a b := fun a b =>
    (by fun_prop : Continuous fun t => S (t - τ)).intervalIntegrable a b
  have split : ∫ t in (-T)..T, (2 * S t - S (t + τ) - S (t - τ)) =
      ((∫ t in (-T)..T, S t) - ∫ t in (-T)..T, S (t + τ)) +
        ((∫ t in (-T)..T, S t) - ∫ t in (-T)..T, S (t - τ)) := by
    rw [← intervalIntegral.integral_sub (hi _ _) (hr _ _),
      ← intervalIntegral.integral_sub (hi _ _) (hl _ _),
      ← intervalIntegral.integral_add ((hi _ _).sub (hr _ _)) ((hi _ _).sub (hl _ _))]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have left : (∫ t in (-T)..(-T + τ), S t) - ∫ t in (-T - τ)..(-T), S t ≤ L * τ * τ := by
    have e : ∫ t in (-T - τ)..(-T), S t = ∫ t in (-T)..(-T + τ), S (t - τ) := by
      rw [intervalIntegral.integral_comp_sub_right, show -T + τ - τ = -T by ring]
    rw [e, ← intervalIntegral.integral_sub (hi _ _) (hl _ _)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := -T + τ)
      (f := fun t => S t - S (t - τ)) (C := L * τ) fun t _ => by
        rw [Real.norm_eq_abs]
        refine (hL t (t - τ)).trans_eq ?_
        rw [sub_sub_cancel, abs_of_nonneg hτ]
    rw [show -T + τ - -T = τ by ring, abs_of_nonneg hτ] at h
    exact (Real.le_norm_self _).trans h
  have right : (∫ t in (T - τ)..T, S t) - ∫ t in T..(T + τ), S t ≤ L * τ * τ := by
    have e : ∫ t in T..(T + τ), S t = ∫ t in (T - τ)..T, S (t + τ) := by
      rw [intervalIntegral.integral_comp_add_right, show T - τ + τ = T by ring]
    rw [e, ← intervalIntegral.integral_sub (hi _ _) (hr _ _)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := T - τ) (b := T)
      (f := fun t => S t - S (t + τ)) (C := L * τ) fun t _ => by
        rw [Real.norm_eq_abs]
        refine (hL t (t + τ)).trans_eq ?_
        rw [sub_add_cancel_left, abs_neg, abs_of_nonneg hτ]
    rw [show T - (T - τ) = τ by ring, abs_of_nonneg hτ] at h
    exact (Real.le_norm_self _).trans h
  have c1 := intervalIntegral.integral_interval_sub_interval_comm (a := -T) (b := T)
    (c := -T + τ) (d := T + τ) (hi _ _) (hi _ _) (hi _ _)
  have c2 := intervalIntegral.integral_interval_sub_interval_comm (a := -T) (b := T)
    (c := -T - τ) (d := T - τ) (hi _ _) (hi _ _) (hi _ _)
  rw [split, intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_sub_right,
    c1, c2, intervalIntegral.integral_symm (-T - τ) (-T),
    intervalIntegral.integral_symm (T - τ) T]
  linarith

/-- The integral of the second difference of a concave function over the line. -/
private lemma lintegral_secondDiff_le {S : ℝ → ℝ} (hS : ConcaveOn ℝ Set.univ S) {L : ℝ}
    (hL : ∀ s t, |S s - S t| ≤ L * |s - t|) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫⁻ t, ENNReal.ofReal (2 * S t - S (t + τ) - S (t - τ)) ≤
      ENNReal.ofReal (2 * L * τ ^ 2) := by
  have hc : Continuous S := (lipschitz_of_slope hL).continuous
  have hcs : Continuous fun t => 2 * S t - S (t + τ) - S (t - τ) := by fun_prop
  have hcover : AECover volume atTop fun n : ℕ => Set.Ioc (-(n : ℝ)) n :=
    aecover_Ioc (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  refine le_of_tendsto' (hcover.lintegral_tendsto_of_countably_generated
    hcs.measurable.ennreal_ofReal.aemeasurable) fun n => ?_
  have hn : -(n : ℝ) ≤ n := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hcs.integrableOn_Ioc
    (Eventually.of_forall fun t => secondDiff_nonneg hS τ t), ← intervalIntegral.integral_of_le hn]
  exact ENNReal.ofReal_le_ofReal (intervalIntegral_secondDiff_le hc hL hτ n)

/-- The same bound for the Bochner integral. -/
private lemma integrable_secondDiff {S : ℝ → ℝ} (hS : ConcaveOn ℝ Set.univ S) {L : ℝ}
    (hL : ∀ s t, |S s - S t| ≤ L * |s - t|) {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun t => 2 * S t - S (t + τ) - S (t - τ)) ∧
      ∫ t, (2 * S t - S (t + τ) - S (t - τ)) ≤ 2 * L * τ ^ 2 := by
  have hL0 := slope_nonneg hL
  have hcS : Continuous S := (lipschitz_of_slope hL).continuous
  have hc : Continuous fun t => 2 * S t - S (t + τ) - S (t - τ) := by fun_prop
  have h0 : 0 ≤ᵐ[volume] fun t => 2 * S t - S (t + τ) - S (t - τ) :=
    Eventually.of_forall fun t => secondDiff_nonneg hS τ t
  have h := lintegral_secondDiff_le hS hL hτ
  have hi : Integrable fun t => 2 * S t - S (t + τ) - S (t - τ) :=
    ⟨hc.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal h0).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi h0] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- The total curvature of a concave function with slope at most `L` is at most `2L`, including the
corners, §69.2 [ss:limit:2], item 3. -/
theorem lintegral_bend_le {S : ℝ → ℝ} (hS : ConcaveOn ℝ Set.univ S) {L : ℝ}
    (hL : ∀ s t, |S s - S t| ≤ L * |s - t|) : ∫⁻ t, bend S t ≤ ENNReal.ofReal (2 * L) := by
  have hc : Continuous S := (lipschitz_of_slope hL).continuous
  unfold bend
  refine (lintegral_liminf_le' fun m =>
    (Continuous.measurable (by fun_prop)).ennreal_ofReal.aemeasurable).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun m => ?_)
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h := lintegral_secondDiff_le hS hL (τ := 1 / ((m : ℝ) + 1)) (by positivity)
  simp_rw [ENNReal.ofReal_mul (sq_nonneg ((m : ℝ) + 1))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _),
    show ((m : ℝ) + 1) ^ 2 * (2 * L * (1 / ((m : ℝ) + 1)) ^ 2) = 2 * L by field_simp]

local notation "φ" => gaussianPDFReal (0 : ℝ) (1 : NNReal)

private lemma pdf_eq (t : ℝ) : φ t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
  simp [gaussianPDFReal]

private lemma pdf_pos (t : ℝ) : 0 < φ t := gaussianPDFReal_pos _ _ _ one_ne_zero

private lemma continuous_pdf : Continuous φ := by
  rw [show φ = _ from funext pdf_eq]
  fun_prop

private lemma inv_sqrt_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 0.4 := by
  have h : (2.5 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := Real.pi_gt_d2
    norm_num
    linarith
  calc (Real.sqrt (2 * Real.pi))⁻¹ ≤ (2.5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h
    _ = 0.4 := by norm_num

private lemma pdf_le (t : ℝ) : φ t ≤ 0.4 := by
  have h1 : Real.exp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
  calc φ t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := pdf_eq t
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 0.4 := by rw [mul_one]; exact inv_sqrt_le

private lemma hasDerivAt_pdf (t : ℝ) : HasDerivAt φ (-t * φ t) t := by
  have h : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-t) t :=
    ((hasDerivAt_pow 2 t).neg.div_const 2).congr_deriv (by push_cast; ring)
  rw [pdf_eq, show φ = _ from funext pdf_eq]
  exact (h.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)

private lemma integrable_abs_pdf : Integrable fun t => |t| * φ t := by
  refine ((integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).norm.const_mul
    (Real.sqrt (2 * Real.pi))⁻¹).congr (Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs, abs_mul, Real.abs_exp, pdf_eq]
  rw [show -t ^ 2 / 2 = -(1 / 2) * t ^ 2 by ring]
  ring

/-- `∫ |φ'| = 2 φ(0) ≤ 0.8`. -/
private lemma integral_abs_pdf : ∫ t, |t| * φ t ≤ 0.8 := by
  have h1 : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(1 / 2) * x ^ 2) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)
    simp only [Real.rpow_one, Real.rpow_two] at h
    rw [h]
    norm_num [Real.rpow_neg_one]
  have h2 : ∫ x in Set.Ioi (0 : ℝ), x * φ x = (Real.sqrt (2 * Real.pi))⁻¹ := by
    have e : (fun x => x * φ x) =
        fun x => (Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp (-(1 / 2) * x ^ 2)) := by
      funext x
      rw [pdf_eq, show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]
      ring
    rw [e, integral_const_mul, h1, mul_one]
  have h3 : (fun t => |t| * φ t) = fun t => (fun x => x * φ x) |t| := by
    funext t
    simp [pdf_eq, sq_abs]
  rw [h3, integral_comp_abs (f := fun x => x * φ x), h2]
  linarith [inv_sqrt_le]

/-- An integrable bound for the density on `[t, t + 1]`. -/
private lemma exists_pdf_envelope : ∃ e : ℝ → ℝ, (∀ t, 0 ≤ e t) ∧ Integrable e ∧
    Integrable (fun t => (|t| + 1) * e t) ∧ ∀ t x : ℝ, t ≤ x → x ≤ t + 1 → φ x ≤ e t := by
  have hi : Integrable fun t : ℝ => 0.4 * Real.exp (1 / 2) * Real.exp (-(1 / 4) * t ^ 2) :=
    (integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).const_mul (0.4 * Real.exp (1 / 2))
  have hi' : Integrable fun t : ℝ =>
      |t| * (0.4 * Real.exp (1 / 2) * Real.exp (-(1 / 4) * t ^ 2)) := by
    refine ((integrable_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).norm.const_mul
      (0.4 * Real.exp (1 / 2))).congr (Eventually.of_forall fun t => ?_)
    simp only [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    ring
  refine ⟨fun t => 0.4 * Real.exp (1 / 2) * Real.exp (-(1 / 4) * t ^ 2), fun t => by positivity,
    hi, (hi'.add hi).congr (Eventually.of_forall fun t => by simp only [Pi.add_apply]; ring),
    fun t x h1 h2 => ?_⟩
  have hd : (x - t) ^ 2 ≤ 1 := by nlinarith
  have hq : -x ^ 2 / 2 ≤ 1 / 2 + -(1 / 4) * t ^ 2 := by nlinarith [sq_nonneg (x + (x - t))]
  beta_reduce
  rw [pdf_eq, mul_assoc, ← Real.exp_add]
  exact mul_le_mul inv_sqrt_le (Real.exp_le_exp.2 hq) (Real.exp_pos _).le (by norm_num)

/-- The integration by parts for a nonnegative `D` of slope at most `M` whose second differences
have integral at most `N τ²`. -/
private lemma lintegral_deriv_sq_le (D : ℝ → ℝ) {M N ε : ℝ} (hM : ∀ s t, |D s - D t| ≤ M * |s - t|)
    (hpos : ∀ t, 0 ≤ D t) (hε : 0 < ε)
    (hN : ∀ τ : ℝ, 0 < τ → ∃ E : ℝ → ℝ, Integrable E ∧
      (∀ t, |D (t + τ) + D (t - τ) - 2 * D t| ≤ E t) ∧ ∫ t, E t ≤ N * τ ^ 2) :
    ∫⁻ t in {t | D t ≤ ε}, ENNReal.ofReal (deriv D t ^ 2) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (0.8 * ε * N + 1.6 * ε * M) := by
  have hM0 : 0 ≤ M := slope_nonneg hM
  have hLip : LipschitzWith M.toNNReal D := lipschitz_of_slope hM
  have hDc : Continuous D := hLip.continuous
  set a : ℝ → ℝ := fun t => max (2 * ε - D t) 0 with ha
  set u : ℝ → ℝ := fun t => a t * φ t with hu
  have ha0 : ∀ t, 0 ≤ a t := fun t => le_max_right _ _
  have ha2 : ∀ t, a t ≤ 2 * ε := fun t => max_le (by linarith [hpos t]) (by linarith)
  have haM : ∀ s t, |a s - a t| ≤ M * |s - t| := fun s t => by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 2 * ε - D s - (2 * ε - D t) = -(D s - D t) by ring, abs_neg]
    exact hM s t
  have haLip : LipschitzWith M.toNNReal a := lipschitz_of_slope haM
  have huc : Continuous u := haLip.continuous.mul continuous_pdf
  have hu0 : ∀ t, 0 ≤ u t := fun t => mul_nonneg (ha0 t) (pdf_pos t).le
  have hu1 : ∀ t, u t ≤ 0.8 * ε := fun t => by
    have h := mul_le_mul (ha2 t) (pdf_le t) (pdf_pos t).le (by linarith : 0 ≤ 2 * ε)
    calc u t ≤ 2 * ε * 0.4 := h
      _ = 0.8 * ε := by ring
  have hui : Integrable u := by
    refine ((integrable_gaussianPDFReal 0 1).const_mul (2 * ε)).mono' huc.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (hu0 t)]
    exact mul_le_mul_of_nonneg_right (ha2 t) (pdf_pos t).le
  -- Summation by parts at a fixed step.
  have hquot : ∀ τ : ℝ, 0 < τ →
      |∫ t, (u (t + τ) - u t) / τ * ((D (t + τ) - D t) / τ)| ≤ 0.8 * ε * N := by
    intro τ hτ
    obtain ⟨E, hEi, hE, hEint⟩ := hN τ hτ
    have hstep : ∀ s t : ℝ, |s - t| = τ → ‖D s - D t‖ ≤ M * τ := fun s t h => by
      rw [Real.norm_eq_abs, ← h]
      exact hM s t
    have hfw : ∀ t, ‖D (t + τ) - D t‖ ≤ M * τ := fun t =>
      hstep _ _ (by rw [add_sub_cancel_left, abs_of_pos hτ])
    have hbw : ∀ t, ‖D t - D (t - τ)‖ ≤ M * τ := fun t =>
      hstep _ _ (by rw [sub_sub_cancel, abs_of_pos hτ])
    have hfwc : Continuous fun t => D (t + τ) - D t := by fun_prop
    have hbwc : Continuous fun t => D t - D (t - τ) := by fun_prop
    have i1 : Integrable fun t => u (t + τ) * (D (t + τ) - D t) :=
      (hui.comp_add_right τ).mul_bdd hfwc.aestronglyMeasurable (Eventually.of_forall hfw)
    have i2 : Integrable fun t => u t * (D (t + τ) - D t) :=
      hui.mul_bdd hfwc.aestronglyMeasurable (Eventually.of_forall hfw)
    have i3 : Integrable fun t => u t * (D t - D (t - τ)) :=
      hui.mul_bdd hbwc.aestronglyMeasurable (Eventually.of_forall hbw)
    have shift : ∫ t, u (t + τ) * (D (t + τ) - D t) = ∫ t, u t * (D t - D (t - τ)) := by
      rw [← integral_add_right_eq_self (fun t => u t * (D t - D (t - τ))) τ]
      simp only [add_sub_cancel_right]
    have parts : ∫ t, (u (t + τ) - u t) * (D (t + τ) - D t) =
        -∫ t, u t * (D (t + τ) + D (t - τ) - 2 * D t) := by
      have e1 : ∫ t, (u (t + τ) - u t) * (D (t + τ) - D t) =
          (∫ t, u (t + τ) * (D (t + τ) - D t)) - ∫ t, u t * (D (t + τ) - D t) := by
        rw [← integral_sub i1 i2]
        exact integral_congr_ae (Eventually.of_forall fun t => by ring)
      have e2 : ∫ t, u t * (D (t + τ) + D (t - τ) - 2 * D t) =
          (∫ t, u t * (D (t + τ) - D t)) - ∫ t, u t * (D t - D (t - τ)) := by
        rw [← integral_sub i2 i3]
        exact integral_congr_ae (Eventually.of_forall fun t => by ring)
      rw [e1, e2, shift]
      ring
    have bound : ‖∫ t, u t * (D (t + τ) + D (t - τ) - 2 * D t)‖ ≤ 0.8 * ε * (N * τ ^ 2) := by
      refine (norm_integral_le_of_norm_le (hEi.const_mul (0.8 * ε))
        (Eventually.of_forall fun t => ?_)).trans ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu0 t)]
        exact mul_le_mul (hu1 t) (hE t) (abs_nonneg _) (by positivity)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hEint (by positivity)
    have hτ2 : 0 < τ ^ 2 := by positivity
    have e : ∫ t, (u (t + τ) - u t) / τ * ((D (t + τ) - D t) / τ) =
        (∫ t, (u (t + τ) - u t) * (D (t + τ) - D t)) / τ ^ 2 := by
      rw [← integral_div]
      exact integral_congr_ae (Eventually.of_forall fun t => by ring)
    rw [e, parts, abs_div, abs_neg, abs_of_pos hτ2, div_le_iff₀ hτ2]
    rw [Real.norm_eq_abs] at bound
    exact bound.trans_eq (by ring)
  -- The limit of the difference quotients.
  obtain ⟨env, henv0, henvi, henvi', henv⟩ := exists_pdf_envelope
  have hpdf : ∀ t τ : ℝ, 0 ≤ τ → τ ≤ 1 → |φ (t + τ) - φ t| ≤ (|t| + 1) * env t * τ := by
    intro t τ hτ hτ1
    have h := (convex_Icc t (t + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := fun x => -x * φ x) (C := (|t| + 1) * env t)
      (fun x _ => (hasDerivAt_pdf x).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (pdf_pos x)]
        have hx' : |x| ≤ |t| + 1 := by
          rw [abs_le]
          constructor <;> linarith [hx.1, hx.2, le_abs_self t, neg_abs_le t]
        exact mul_le_mul hx' (henv t x hx.1 hx.2) (pdf_pos x).le (by positivity))
      (x := t) (y := t + τ) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hτ] at h
  have hlim : |∫ t, deriv u t * deriv D t| ≤ 0.8 * ε * N := by
    set τ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hτdef
    have hτ0 : ∀ m, 0 < τ m := fun m => by positivity
    have hτ1 : ∀ m, τ m ≤ 1 := fun m => by
      have := Nat.cast_nonneg (α := ℝ) m
      exact (div_le_one (by positivity)).2 (by linarith)
    have hτt : Tendsto τ atTop (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun m => (hτ0 m).ne'⟩
    have htend : Tendsto (fun m => ∫ t, (u (t + τ m) - u t) / τ m * ((D (t + τ m) - D t) / τ m))
        atTop (nhds (∫ t, deriv u t * deriv D t)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun t => (M * env t + 2 * ε * ((|t| + 1) * env t)) * M) (fun m => ?_) ?_ (fun m => ?_) ?_
      · exact (Continuous.mul (by fun_prop) (by fun_prop)).aestronglyMeasurable
      · exact ((henvi.const_mul M).add (henvi'.const_mul (2 * ε))).mul_const M
      · refine Eventually.of_forall fun t => ?_
        have hτm := hτ0 m
        have hst : |t + τ m - t| = τ m := by rw [add_sub_cancel_left, abs_of_pos hτm]
        have hD : ‖(D (t + τ m) - D t) / τ m‖ ≤ M := by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hτm, div_le_iff₀ hτm]
          exact (hM _ _).trans_eq (by rw [hst])
        have hU : ‖(u (t + τ m) - u t) / τ m‖ ≤ M * env t + 2 * ε * ((|t| + 1) * env t) := by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hτm, div_le_iff₀ hτm]
          have e : u (t + τ m) - u t =
              (a (t + τ m) - a t) * φ (t + τ m) + a t * (φ (t + τ m) - φ t) := by
            simp only [hu]
            ring
          have h1 : |(a (t + τ m) - a t) * φ (t + τ m)| ≤ M * τ m * env t := by
            rw [abs_mul, abs_of_pos (pdf_pos _)]
            refine mul_le_mul ((haM _ _).trans_eq (by rw [hst]))
              (henv _ _ (by linarith) (by linarith [hτ1 m])) (pdf_pos _).le (by positivity)
          have h2 : |a t * (φ (t + τ m) - φ t)| ≤ 2 * ε * ((|t| + 1) * env t * τ m) := by
            rw [abs_mul, abs_of_nonneg (ha0 t)]
            exact mul_le_mul (ha2 t) (hpdf t _ hτm.le (hτ1 m)) (abs_nonneg _)
              (by positivity)
          rw [e]
          exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
        rw [norm_mul]
        exact mul_le_mul hU hD (norm_nonneg _) ((norm_nonneg _).trans hU)
      · filter_upwards [hLip.ae_differentiableAt_real, haLip.ae_differentiableAt_real] with t hD ha'
        have hud : DifferentiableAt ℝ u t := ha'.mul (hasDerivAt_pdf t).differentiableAt
        have h1 := hud.hasDerivAt.tendsto_slope_zero.comp hτt
        have h2 := hD.hasDerivAt.tendsto_slope_zero.comp hτt
        refine (h1.mul h2).congr fun m => ?_
        simp only [Function.comp_apply, smul_eq_mul]
        ring
    exact le_of_tendsto' htend.abs fun m => hquot _ (hτ0 m)
  -- The product of the derivatives, almost everywhere.
  set s : Set ℝ := {t | D t < 2 * ε} with hs
  have hsm : MeasurableSet s := (isOpen_lt hDc continuous_const).measurableSet
  set W : ℝ → ℝ := s.indicator fun t => deriv D t ^ 2 * φ t with hW
  set V : ℝ → ℝ := s.indicator fun t => (2 * ε - D t) * (-t * φ t) * deriv D t with hV
  have hdM : ∀ t, |deriv D t| ≤ M := fun t => by
    have h := norm_deriv_le_of_lipschitz (x₀ := t) hLip
    rwa [Real.norm_eq_abs, Real.coe_toNNReal M hM0] at h
  have hae : ∀ᵐ t, deriv u t * deriv D t = V t - W t := by
    filter_upwards [hLip.ae_differentiableAt_real] with t hD
    rcases lt_trichotomy (D t) (2 * ε) with h | h | h
    · have hts : t ∈ s := h
      have hev : u =ᶠ[nhds t] fun x => (2 * ε - D x) * φ x := by
        filter_upwards [(isOpen_lt hDc continuous_const).mem_nhds h] with x hx
        have hx' : D x < 2 * ε := hx
        simp only [hu, ha]
        rw [max_eq_left (by linarith)]
      have hd : HasDerivAt (fun x => (2 * ε - D x) * φ x)
          (-deriv D t * φ t + (2 * ε - D t) * (-t * φ t)) t :=
        (hD.hasDerivAt.const_sub (2 * ε)).mul (hasDerivAt_pdf t)
      rw [hev.deriv_eq, hd.deriv, hV, hW, Set.indicator_of_mem hts, Set.indicator_of_mem hts]
      ring
    · have hts : t ∉ s := fun h' => by
        have h'' : D t < 2 * ε := h'
        linarith
      have hut : u t = 0 := by
        simp only [hu, ha, h, sub_self, max_self, zero_mul]
      have hmin : IsLocalMin u t := Eventually.of_forall fun x => hut ▸ hu0 x
      rw [hmin.deriv_eq_zero, hV, hW, Set.indicator_of_notMem hts, Set.indicator_of_notMem hts]
      ring
    · have hts : t ∉ s := fun h' => (lt_asymm h) h'
      have hev : u =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const hDc).mem_nhds h] with x hx
        have hx' : 2 * ε < D x := hx
        simp only [hu, ha]
        rw [max_eq_right (by linarith), zero_mul]
      rw [hev.deriv_eq, deriv_const, hV, hW, Set.indicator_of_notMem hts,
        Set.indicator_of_notMem hts]
      ring
  have hW0 : ∀ t, 0 ≤ W t := fun t =>
    Set.indicator_nonneg (fun x _ => mul_nonneg (sq_nonneg _) (pdf_pos x).le) t
  have hWi : Integrable W := by
    refine Integrable.indicator ?_ hsm
    refine (integrable_gaussianPDFReal 0 1).bdd_mul (c := M ^ 2)
      ((measurable_deriv D).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hdM t) 2
  have hVb : ∀ t, ‖V t‖ ≤ 2 * ε * M * (|t| * φ t) := fun t => by
    have h0 : 0 ≤ 2 * ε * M * (|t| * φ t) :=
      mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (pdf_pos t).le)
    by_cases hts : t ∈ s
    · have h1 : 0 ≤ 2 * ε - D t := by
        have : D t < 2 * ε := hts
        linarith
      have h2 : 2 * ε - D t ≤ 2 * ε := by linarith [hpos t]
      rw [hV, Set.indicator_of_mem hts, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1,
        abs_mul, abs_neg, abs_of_pos (pdf_pos t)]
      calc (2 * ε - D t) * (|t| * φ t) * |deriv D t| ≤ 2 * ε * (|t| * φ t) * M :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2
              (mul_nonneg (abs_nonneg _) (pdf_pos t).le)) (hdM t) (abs_nonneg _)
              (mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (pdf_pos t).le))
        _ = 2 * ε * M * (|t| * φ t) := by ring
    · rw [hV, Set.indicator_of_notMem hts, norm_zero]
      exact h0
  have hVm : Measurable V := by
    refine Measurable.indicator (Measurable.mul (Continuous.measurable ?_) (measurable_deriv D)) hsm
    exact (continuous_const.sub hDc).mul (continuous_neg.mul continuous_pdf)
  have hVi : Integrable V :=
    (integrable_abs_pdf.const_mul (2 * ε * M)).mono' hVm.aestronglyMeasurable
      (Eventually.of_forall hVb)
  have hVint : ‖∫ t, V t‖ ≤ 1.6 * ε * M := by
    refine (norm_integral_le_of_norm_le (integrable_abs_pdf.const_mul (2 * ε * M))
      (Eventually.of_forall hVb)).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left integral_abs_pdf (by positivity)).trans_eq ?_
    ring
  have hWint : ∫ t, W t ≤ 0.8 * ε * N + 1.6 * ε * M := by
    have e : ∫ t, deriv u t * deriv D t = (∫ t, V t) - ∫ t, W t := by
      rw [← integral_sub hVi hWi]
      exact integral_congr_ae hae
    rw [e] at hlim
    rw [Real.norm_eq_abs] at hVint
    linarith [(abs_le.1 hlim).1, (abs_le.1 hVint).2]
  -- The Gaussian measure.
  have hsmε : MeasurableSet {t | D t ≤ ε} := (isClosed_le hDc continuous_const).measurableSet
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    setLIntegral_withDensity_eq_setLIntegral_mul volume (measurable_gaussianPDF 0 1)
      ((measurable_deriv D).pow_const 2).ennreal_ofReal hsmε]
  refine (setLIntegral_mono' (g := fun t => ENNReal.ofReal (W t)) hsmε fun t ht => ?_).trans ?_
  · have ht' : D t ≤ ε := ht
    have hts : t ∈ s := show D t < 2 * ε by linarith
    rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (pdf_pos t).le, hW,
      Set.indicator_of_mem hts, mul_comm]
  · refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hWi (Eventually.of_forall hW0)]
    exact ENNReal.ofReal_le_ofReal hWint

/-- The integration by parts against `(2ε - Δ)₊` times the Gaussian density,
§69.2 [ss:limit:2], item 3, for `Δ = S₂ - 2S₁ + S₀ ≥ 0` with `S₀`, `S₁`, `S₂` concave of slope at
most `L`. -/
theorem lintegral_slope_le {S₀ S₁ S₂ : ℝ → ℝ} (h₀ : ConcaveOn ℝ Set.univ S₀)
    (h₁ : ConcaveOn ℝ Set.univ S₁) (h₂ : ConcaveOn ℝ Set.univ S₂) {L : ℝ}
    (l₀ : ∀ s t, |S₀ s - S₀ t| ≤ L * |s - t|) (l₁ : ∀ s t, |S₁ s - S₁ t| ≤ L * |s - t|)
    (l₂ : ∀ s t, |S₂ s - S₂ t| ≤ L * |s - t|)
    (hpos : ∀ t, 0 ≤ S₂ t - 2 * S₁ t + S₀ t) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ t in {t | S₂ t - 2 * S₁ t + S₀ t ≤ ε},
        ENNReal.ofReal (deriv (fun r => S₂ r - 2 * S₁ r + S₀ r) t ^ 2) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (13 * ε * L) := by
  have hL0 := slope_nonneg l₀
  have hM : ∀ s t, |(S₂ s - 2 * S₁ s + S₀ s) - (S₂ t - 2 * S₁ t + S₀ t)| ≤ 4 * L * |s - t| := by
    intro s t
    have a := abs_le.1 (l₀ s t)
    have b := abs_le.1 (l₁ s t)
    have c := abs_le.1 (l₂ s t)
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  have hN : ∀ τ : ℝ, 0 < τ → ∃ E : ℝ → ℝ, Integrable E ∧
      (∀ t, |(S₂ (t + τ) - 2 * S₁ (t + τ) + S₀ (t + τ)) +
        (S₂ (t - τ) - 2 * S₁ (t - τ) + S₀ (t - τ)) - 2 * (S₂ t - 2 * S₁ t + S₀ t)| ≤ E t) ∧
      ∫ t, E t ≤ 8 * L * τ ^ 2 := by
    intro τ hτ
    have d₀ := integrable_secondDiff h₀ l₀ hτ.le
    have d₁ := integrable_secondDiff h₁ l₁ hτ.le
    have d₂ := integrable_secondDiff h₂ l₂ hτ.le
    have i₁ : Integrable fun t => 2 * (2 * S₁ t - S₁ (t + τ) - S₁ (t - τ)) := d₁.1.const_mul 2
    have i₂ : Integrable fun t => (2 * S₂ t - S₂ (t + τ) - S₂ (t - τ)) +
        2 * (2 * S₁ t - S₁ (t + τ) - S₁ (t - τ)) := d₂.1.add i₁
    refine ⟨fun t => (2 * S₂ t - S₂ (t + τ) - S₂ (t - τ)) +
        2 * (2 * S₁ t - S₁ (t + τ) - S₁ (t - τ)) + (2 * S₀ t - S₀ (t + τ) - S₀ (t - τ)),
      i₂.add d₀.1, fun t => ?_, ?_⟩
    · have p₀ := secondDiff_nonneg h₀ τ t
      have p₁ := secondDiff_nonneg h₁ τ t
      have p₂ := secondDiff_nonneg h₂ τ t
      rw [abs_le]
      constructor <;> linarith
    · rw [integral_add i₂ d₀.1, integral_add d₂.1 i₁, integral_const_mul]
      linarith [d₀.2, d₁.2, d₂.2]
  refine (lintegral_deriv_sq_le (fun r => S₂ r - 2 * S₁ r + S₀ r) hM hpos hε hN).trans
    (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [mul_nonneg hε.le hL0]

end AndersonEdge
