module

public import AndersonEdge.Packet.Space
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The lattice logarithm

The potential kernel of `4 - A` on `ℤ²` with its value and first differences, §49.2
[sub:readings-2], and the bound of the gradient of a harmonic function under a cutoff.

The second frequency is integrated out in closed form, which leaves a one-variable integral of
`(1 - cos (θ x₁) e^{-|x₂| μ(θ)}) / (2 sinh μ(θ))` with `cosh μ(θ) = 2 - cos θ`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge.Readings

open Packet

/-- The potential kernel `a(x)` of `4 - A` on `ℤ²`. With `b_0 = h⁻² 1_0` the kernel `K_b` of the
text is `K_b(x) = (2π)⁻¹ log (b/h) + c₀ - a(x/h)`; the function `a` depends on no scale. -/
def latLog (x : Plane) : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ * ∫ θ in Set.Icc ((-Real.pi, -Real.pi) : ℝ × ℝ) (Real.pi, Real.pi),
    (1 - Real.cos (θ.1 * x.1 + θ.2 * x.2)) / (4 - 2 * Real.cos θ.1 - 2 * Real.cos θ.2)

/-- The Euclidean length of a lattice point. -/
def latLen (x : Plane) : ℝ := Real.sqrt ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2)

/-- The exponent of the one-variable resolvent: `cosh μ(θ) = 2 - cos θ`. -/
def kernel_mu (θ : ℝ) : ℝ := 2 * Real.arsinh |Real.sin (θ / 2)|

/-- `2 sinh μ(θ)`, the denominator of the one-variable resolvent. -/
def kernel_twoSinh (θ : ℝ) : ℝ := 4 * |Real.sin (θ / 2)| * Real.sqrt (1 + Real.sin (θ / 2) ^ 2)

/-! ### The symbol on the square of frequencies -/

private lemma kernel_den_nonneg (a b : ℝ) : 0 ≤ 4 - 2 * Real.cos a - 2 * Real.cos b := by
  linarith [Real.cos_le_one a, Real.cos_le_one b]

private lemma kernel_den_lower {a b : ℝ} (ha : |a| ≤ Real.pi) (hb : |b| ≤ Real.pi) :
    4 / Real.pi ^ 2 * (a ^ 2 + b ^ 2) ≤ 4 - 2 * Real.cos a - 2 * Real.cos b := by
  have h1 := Real.cos_le_one_sub_mul_cos_sq ha
  have h2 := Real.cos_le_one_sub_mul_cos_sq hb
  have e : 4 / Real.pi ^ 2 * (a ^ 2 + b ^ 2) =
      2 * (2 / Real.pi ^ 2 * a ^ 2) + 2 * (2 / Real.pi ^ 2 * b ^ 2) := by ring
  linarith

private lemma kernel_ratio_bound {a b : ℝ} (ha : |a| ≤ Real.pi) (hb : |b| ≤ Real.pi) (m k : ℝ) :
    |(1 - Real.cos (a * m + b * k)) / (4 - 2 * Real.cos a - 2 * Real.cos b)| ≤
      Real.pi ^ 2 * (m ^ 2 + k ^ 2) / 8 := by
  have hD := kernel_den_lower ha hb
  have hnum : 0 ≤ 1 - Real.cos (a * m + b * k) := by linarith [Real.cos_le_one (a * m + b * k)]
  rw [abs_of_nonneg (div_nonneg hnum (kernel_den_nonneg a b))]
  apply div_le_of_le_mul₀ (kernel_den_nonneg a b) (by positivity)
  have h1 := Real.one_sub_sq_div_two_le_cos (x := a * m + b * k)
  have h2 : (a * m + b * k) ^ 2 ≤ (a ^ 2 + b ^ 2) * (m ^ 2 + k ^ 2) := by
    nlinarith [sq_nonneg (a * k - b * m)]
  have h3 : Real.pi ^ 2 * (m ^ 2 + k ^ 2) / 8 * (4 / Real.pi ^ 2 * (a ^ 2 + b ^ 2)) =
      (a ^ 2 + b ^ 2) * (m ^ 2 + k ^ 2) / 2 := by
    have := Real.pi_ne_zero
    field_simp
    ring
  have h4 := mul_le_mul_of_nonneg_left hD
    (show 0 ≤ Real.pi ^ 2 * (m ^ 2 + k ^ 2) / 8 by positivity)
  linarith

private lemma kernel_integrable (m k : ℝ) :
    IntegrableOn (fun θ : ℝ × ℝ => (1 - Real.cos (θ.1 * m + θ.2 * k)) /
      (4 - 2 * Real.cos θ.1 - 2 * Real.cos θ.2))
      (Set.Icc ((-Real.pi, -Real.pi) : ℝ × ℝ) (Real.pi, Real.pi)) := by
  refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top ?_
    (Real.pi ^ 2 * (m ^ 2 + k ^ 2) / 8) ?_
  · exact (by fun_prop : Measurable fun θ : ℝ × ℝ => (1 - Real.cos (θ.1 * m + θ.2 * k)) /
      (4 - 2 * Real.cos θ.1 - 2 * Real.cos θ.2)).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Icc).mono fun θ hθ => ?_
    rw [Real.norm_eq_abs]
    exact kernel_ratio_bound (abs_le.2 ⟨hθ.1.1, hθ.2.1⟩) (abs_le.2 ⟨hθ.1.2, hθ.2.2⟩) m k

private lemma kernel_sq_restrict :
    (volume : Measure (ℝ × ℝ)).restrict
        (Set.Icc ((-Real.pi, -Real.pi) : ℝ × ℝ) (Real.pi, Real.pi)) =
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)).prod
        (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Set.Icc_prod_Icc]

private lemma kernel_Icc_int (f : ℝ → ℝ) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi, f θ = ∫ θ in -Real.pi..Real.pi, f θ := by
  rw [integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

private lemma kernel_int_cos (n : ℤ) :
    ∫ θ in -Real.pi..Real.pi, Real.cos (n * θ) = if n = 0 then 2 * Real.pi else 0 := by
  split_ifs with h
  · simp [h]; ring
  · have hn : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 h
    rw [intervalIntegral.integral_comp_mul_left _ hn, integral_cos, mul_neg, Real.sin_neg,
      Real.sin_int_mul_pi]
    simp

private lemma kernel_int_sin (n : ℤ) : ∫ θ in -Real.pi..Real.pi, Real.sin (n * θ) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (fun θ => Real.sin (n * θ))
  simp only [mul_neg, Real.sin_neg, intervalIntegral.integral_neg, neg_neg] at h
  linarith

/-- The characters of `ℤ²` are orthogonal to the constant on the square. -/
private lemma kernel_int_char (x : Plane) :
    ∫ θ in Set.Icc ((-Real.pi, -Real.pi) : ℝ × ℝ) (Real.pi, Real.pi),
      Real.cos (θ.1 * x.1 + θ.2 * x.2) = if x = 0 then (2 * Real.pi) ^ 2 else 0 := by
  have hc : ∀ n : ℤ, Integrable (fun θ : ℝ => Real.cos (n * θ))
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    fun n => (by fun_prop : Continuous fun θ : ℝ => Real.cos (n * θ)).integrableOn_Icc
  have hs : ∀ n : ℤ, Integrable (fun θ : ℝ => Real.sin (n * θ))
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    fun n => (by fun_prop : Continuous fun θ : ℝ => Real.sin (n * θ)).integrableOn_Icc
  have e : ∀ θ : ℝ × ℝ, Real.cos (θ.1 * x.1 + θ.2 * x.2) =
      Real.cos (x.1 * θ.1) * Real.cos (x.2 * θ.2) -
        Real.sin (x.1 * θ.1) * Real.sin (x.2 * θ.2) := by
    intro θ
    rw [Real.cos_add, mul_comm θ.1, mul_comm θ.2]
  simp only [e]
  rw [kernel_sq_restrict, integral_sub ((hc x.1).mul_prod (hc x.2)) ((hs x.1).mul_prod (hs x.2)),
    integral_prod_mul (fun θ => Real.cos (x.1 * θ)) (fun θ => Real.cos (x.2 * θ)),
    integral_prod_mul (fun θ => Real.sin (x.1 * θ)) (fun θ => Real.sin (x.2 * θ))]
  simp only [kernel_Icc_int, kernel_int_cos, kernel_int_sin]
  by_cases h1 : x.1 = 0 <;> by_cases h2 : x.2 = 0 <;> simp [h1, h2, Prod.ext_iff, sq]

/-! ### The inverse of the one-variable symbol -/

private lemma kernel_int_res {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    ∫ θ in -Real.pi..Real.pi, Real.cos (n * θ) / (r + r⁻¹ - 2 * Real.cos θ) =
      2 * Real.pi * r ^ n / (r⁻¹ - r) := by
  set A := r + r⁻¹ with hA
  have hr' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
  have hinv : 1 < r⁻¹ := (one_lt_inv₀ hr0).2 hr1
  have hA2 : 2 < A := by
    have h1 : 0 < (1 - r) ^ 2 / r := div_pos (pow_pos (by linarith) 2) hr0
    have e : (1 - r) ^ 2 / r = A - 2 := by
      rw [hA]
      field_simp
      ring
    linarith
  have hD : ∀ θ, 0 < A - 2 * Real.cos θ := fun θ => by linarith [Real.cos_le_one θ]
  set P : ℕ → ℝ := fun n => ∫ θ in -Real.pi..Real.pi, Real.cos (n * θ) / (A - 2 * Real.cos θ)
    with hP
  have hPi : ∀ n : ℕ, IntervalIntegrable
      (fun θ => Real.cos (n * θ) / (A - 2 * Real.cos θ)) volume (-Real.pi) Real.pi :=
    fun n => (Continuous.div (by fun_prop) (by fun_prop) fun θ => (hD θ).ne').intervalIntegrable
      _ _
  have hb : ∀ n, |P n| ≤ (A - 2)⁻¹ * |Real.pi - -Real.pi| := by
    intro n
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hD θ), inv_eq_one_div]
    exact div_le_div₀ zero_le_one (Real.abs_cos_le_one _) (by linarith)
      (by linarith [Real.cos_le_one θ])
  have hrec : ∀ n : ℕ, P (n + 2) + P n = A * P (n + 1) := by
    intro n
    have h0 : ∫ θ in -Real.pi..Real.pi, Real.cos (((n + 1 : ℕ) : ℝ) * θ) = 0 := by
      have h := kernel_int_cos ((n + 1 : ℕ) : ℤ)
      rw [ite_eq_right (by omega), Int.cast_natCast] at h
      exact h
    have hcongr : ∫ θ in -Real.pi..Real.pi,
        (Real.cos (((n + 2 : ℕ) : ℝ) * θ) / (A - 2 * Real.cos θ) +
          Real.cos ((n : ℝ) * θ) / (A - 2 * Real.cos θ)) =
        ∫ θ in -Real.pi..Real.pi,
          (A * (Real.cos (((n + 1 : ℕ) : ℝ) * θ) / (A - 2 * Real.cos θ)) -
            Real.cos (((n + 1 : ℕ) : ℝ) * θ)) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hadd : Real.cos (((n + 2 : ℕ) : ℝ) * θ) + Real.cos ((n : ℝ) * θ) =
          2 * Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ := by
        rw [show ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ by push_cast; ring,
          show (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ by push_cast; ring,
          Real.cos_add, Real.cos_sub]
        ring
      have := (hD θ).ne'
      change _ / _ + _ / _ = _
      rw [← add_div, hadd, div_eq_iff this, sub_mul, mul_assoc A, div_mul_cancel₀ _ this]
      ring
    rw [intervalIntegral.integral_add (hPi _) (hPi _),
      intervalIntegral.integral_sub ((hPi _).const_mul A)
        ((by fun_prop : Continuous fun θ : ℝ =>
          Real.cos (((n + 1 : ℕ) : ℝ) * θ)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, h0, sub_zero] at hcongr
    exact hcongr
  have h0rec : 2 * P 1 = A * P 0 - 2 * Real.pi := by
    have hcongr : ∫ θ in -Real.pi..Real.pi,
        (2 * (Real.cos (((1 : ℕ) : ℝ) * θ) / (A - 2 * Real.cos θ))) =
        ∫ θ in -Real.pi..Real.pi,
          (A * (Real.cos (((0 : ℕ) : ℝ) * θ) / (A - 2 * Real.cos θ)) - 1) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have := (hD θ).ne'
      simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, Real.cos_zero]
      field_simp
      ring
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((hPi _).const_mul A) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, sub_neg_eq_add, ← two_mul] at hcongr
    exact hcongr
  have hQ : ∀ n, P (n + 1) - r * P n = r⁻¹ ^ n * (P 1 - r * P 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h : P (n + 2) - r * P (n + 1) = r⁻¹ * (P (n + 1) - r * P n) := by
        have h := hrec n
        rw [hA] at h
        linear_combination h + P n * hr'
      rw [show n + 1 + 1 = n + 2 from rfl, h, ih, pow_succ']
      ring
  have hQ0 : P 1 - r * P 0 = 0 := by
    by_contra h
    set B := (A - 2)⁻¹ * |Real.pi - -Real.pi| with hB
    have hb' : ∀ n, r⁻¹ ^ n * |P 1 - r * P 0| ≤ B + r * B := by
      intro n
      have e : r⁻¹ ^ n * |P 1 - r * P 0| = |P (n + 1) - r * P n| := by
        rw [hQ n, abs_mul, abs_of_pos (pow_pos (inv_pos.2 hr0) n)]
      rw [e]
      refine (abs_sub _ _).trans (add_le_add (hb _) ?_)
      rw [abs_mul, abs_of_pos hr0]
      exact mul_le_mul_of_nonneg_left (hb _) hr0.le
    have ht := (tendsto_pow_atTop_atTop_of_one_lt hinv).atTop_mul_const (abs_pos.2 h)
    obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop (B + r * B)).exists
    exact absurd (hb' n) (not_le.2 hn)
  have hPr : ∀ n, P n = r ^ n * P 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hQ n
      rw [hQ0, mul_zero, sub_eq_zero] at h
      rw [h, ih, pow_succ']
      ring
  have hP0 : P 0 * (r⁻¹ - r) = 2 * Real.pi := by
    have h1 := hPr 1
    rw [pow_one] at h1
    rw [h1, hA] at h0rec
    linear_combination -h0rec
  have hne : r⁻¹ - r ≠ 0 := by
    intro h
    linarith
  change P n = _
  rw [hPr n, eq_div_iff hne]
  linear_combination r ^ n * hP0

private lemma kernel_int_res_sin (A : ℝ) (n : ℤ) :
    ∫ θ in -Real.pi..Real.pi, Real.sin (n * θ) / (A - 2 * Real.cos θ) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (fun θ => Real.sin (n * θ) / (A - 2 * Real.cos θ))
  simp only [mul_neg, Real.sin_neg, Real.cos_neg, neg_div, intervalIntegral.integral_neg,
    neg_neg] at h
  linarith

/-- The two roots `e^{∓μ}` of `z + 1/z = 4 - 2 cos θ`. -/
private lemma kernel_roots (θ : ℝ) :
    Real.exp (-kernel_mu θ) + (Real.exp (-kernel_mu θ))⁻¹ = 4 - 2 * Real.cos θ ∧
      (Real.exp (-kernel_mu θ))⁻¹ - Real.exp (-kernel_mu θ) = kernel_twoSinh θ := by
  set s := |Real.sin (θ / 2)| with hs
  set w := Real.sqrt (1 + s ^ 2) with hw
  have hw2 : w ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hplus : Real.exp (Real.arsinh s) = s + w := Real.exp_arsinh s
  have hminus : Real.exp (-Real.arsinh s) = w - s := by
    rw [← Real.arsinh_neg, Real.exp_arsinh, neg_sq, ← hw]
    ring
  have h1 : Real.exp (-kernel_mu θ) = (w - s) ^ 2 := by
    rw [← hminus, sq, ← Real.exp_add]
    exact congrArg Real.exp (by rw [kernel_mu, ← hs]; ring)
  have h2 : (Real.exp (-kernel_mu θ))⁻¹ = (s + w) ^ 2 := by
    rw [← Real.exp_neg, neg_neg, ← hplus, sq, ← Real.exp_add]
    exact congrArg Real.exp (by rw [kernel_mu, ← hs]; ring)
  have hs2 : s ^ 2 = Real.sin (θ / 2) ^ 2 := by rw [hs, sq_abs]
  have hcos : Real.cos θ = 1 - 2 * s ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    rw [h, hs2]
    linear_combination 2 * Real.sin_sq_add_cos_sq (θ / 2)
  have hS : kernel_twoSinh θ = 4 * s * w := by rw [kernel_twoSinh, ← hs, ← hs2, ← hw]
  constructor
  · rw [h2, h1, hcos]
    linear_combination 2 * hw2
  · rw [h2, h1, hS]
    ring

private lemma kernel_inner (m k : ℤ) {a : ℝ} (ha : Real.sin (a / 2) ≠ 0) :
    ∫ b in -Real.pi..Real.pi,
        (1 - Real.cos (a * m + b * k)) / (4 - 2 * Real.cos a - 2 * Real.cos b) =
      2 * Real.pi / kernel_twoSinh a *
        (1 - Real.cos (m * a) * Real.exp (-kernel_mu a) ^ k.natAbs) := by
  obtain ⟨hsum, hdiff⟩ := kernel_roots a
  have hmu : 0 < kernel_mu a :=
    mul_pos two_pos (Real.arsinh_pos_iff.2 (abs_pos.2 ha))
  have hr0 : 0 < Real.exp (-kernel_mu a) := Real.exp_pos _
  have hr1 : Real.exp (-kernel_mu a) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  set r := Real.exp (-kernel_mu a) with hr
  set n := k.natAbs with hn
  have hD : ∀ b, 0 < r + r⁻¹ - 2 * Real.cos b := by
    intro b
    have h1 : 1 < r⁻¹ := (one_lt_inv₀ hr0).2 hr1
    have h2 : 0 < (1 - r) * (r⁻¹ - 1) := mul_pos (by linarith) (by linarith)
    have h3 : (1 - r) * (r⁻¹ - 1) = r + r⁻¹ - 2 := by
      have : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
      linear_combination -this
    linarith [Real.cos_le_one b]
  have hci : ∀ j : ℕ, IntervalIntegrable
      (fun b => Real.cos (j * b) / (r + r⁻¹ - 2 * Real.cos b)) volume (-Real.pi) Real.pi :=
    fun j => (Continuous.div (by fun_prop) (by fun_prop) fun b => (hD b).ne').intervalIntegrable
      _ _
  have hsi : IntervalIntegrable
      (fun b => Real.sin (k * b) / (r + r⁻¹ - 2 * Real.cos b)) volume (-Real.pi) Real.pi :=
    (Continuous.div (by fun_prop) (by fun_prop) fun b => (hD b).ne').intervalIntegrable _ _
  have hck : ∀ b : ℝ, Real.cos (k * b) = Real.cos (n * b) := by
    intro b
    rcases Int.natAbs_eq k with h | h
    · conv_lhs => rw [h]
      rw [← hn, Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [← hn, Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
  have e : ∀ b : ℝ, (1 - Real.cos (a * m + b * k)) / (4 - 2 * Real.cos a - 2 * Real.cos b) =
      Real.cos (((0 : ℕ) : ℝ) * b) / (r + r⁻¹ - 2 * Real.cos b) -
        Real.cos (m * a) * (Real.cos (n * b) / (r + r⁻¹ - 2 * Real.cos b)) +
        Real.sin (m * a) * (Real.sin (k * b) / (r + r⁻¹ - 2 * Real.cos b)) := by
    intro b
    rw [show 4 - 2 * Real.cos a - 2 * Real.cos b = r + r⁻¹ - 2 * Real.cos b by rw [hsum],
      Real.cos_add, mul_comm a, mul_comm b, hck, Nat.cast_zero, zero_mul, Real.cos_zero]
    ring
  simp only [e]
  rw [intervalIntegral.integral_add ((hci 0).sub ((hci n).const_mul _)) (hsi.const_mul _),
    intervalIntegral.integral_sub (hci 0) ((hci n).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    kernel_int_res hr0 hr1, kernel_int_res hr0 hr1, kernel_int_res_sin, hdiff]
  ring

/-! ### The kernel as a one-variable integral -/

private lemma kernel_rep (x : Plane) :
    latLog x = Real.pi⁻¹ * ∫ a in (0 : ℝ)..Real.pi,
      (1 - Real.cos (x.1 * a) * Real.exp (-kernel_mu a) ^ x.2.natAbs) / kernel_twoSinh a := by
  set F : ℝ × ℝ → ℝ := fun θ => (1 - Real.cos (θ.1 * x.1 + θ.2 * x.2)) /
    (4 - 2 * Real.cos θ.1 - 2 * Real.cos θ.2) with hF
  set H : ℝ → ℝ := fun a => 2 * Real.pi / kernel_twoSinh a *
    (1 - Real.cos (x.1 * a) * Real.exp (-kernel_mu a) ^ x.2.natAbs) with hH
  set G : ℝ → ℝ := fun a => ∫ b in -Real.pi..Real.pi, F (a, b) with hG
  have hpi := Real.pi_pos
  have hint : Integrable F ((volume.restrict (Set.Icc (-Real.pi) Real.pi)).prod
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))) := by
    rw [← kernel_sq_restrict]
    exact kernel_integrable _ _
  have hsq : ∫ θ in Set.Icc ((-Real.pi, -Real.pi) : ℝ × ℝ) (Real.pi, Real.pi), F θ =
      ∫ a in -Real.pi..Real.pi, G a := by
    rw [kernel_sq_restrict, integral_prod F hint, ← kernel_Icc_int]
    simp only [kernel_Icc_int, hG]
  have hGi : IntervalIntegrable G volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith),
      ← integrableOn_Icc_iff_integrableOn_Ioc]
    have h := hint.integral_prod_left
    simpa only [IntegrableOn, kernel_Icc_int, hG] using h
  have hGH : ∀ᵐ a ∂volume, a ∈ Set.uIoc (-Real.pi) Real.pi → G a = H a := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with a ha0 ha
    rw [Set.uIoc_of_le (by linarith)] at ha
    refine kernel_inner x.1 x.2 fun h => ha0 ?_
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (x := a / 2) (by linarith [ha.1])
      (by linarith [ha.2])).1 h
    linarith
  have hHi : IntervalIntegrable H volume (-Real.pi) Real.pi :=
    hGi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hGH)
  have heven : ∀ a, H (-a) = H a := by
    intro a
    have h1 : kernel_mu (-a) = kernel_mu a := by
      simp only [kernel_mu, neg_div, Real.sin_neg, abs_neg]
    have h2 : kernel_twoSinh (-a) = kernel_twoSinh a := by
      simp only [kernel_twoSinh, neg_div, Real.sin_neg, abs_neg, neg_sq]
    simp only [hH, h1, h2, mul_neg, Real.cos_neg]
  have hsub1 : Set.uIcc (-Real.pi) 0 ⊆ Set.uIcc (-Real.pi) Real.pi :=
    Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le (by linarith) hpi.le)
  have hsub2 : Set.uIcc 0 Real.pi ⊆ Set.uIcc (-Real.pi) Real.pi :=
    Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le (by linarith) hpi.le)
  have hhalf : ∫ a in -Real.pi..Real.pi, H a = 2 * ∫ a in (0 : ℝ)..Real.pi, H a := by
    have hneg : ∫ a in -Real.pi..(0 : ℝ), H a = ∫ a in (0 : ℝ)..Real.pi, H a := by
      have h := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) H
      rw [neg_zero] at h
      rw [← h]
      simp only [heven]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hHi.mono_set hsub1)
      (hHi.mono_set hsub2), hneg, two_mul]
  have hHint : ∫ a in (0 : ℝ)..Real.pi, H a = 2 * Real.pi * ∫ a in (0 : ℝ)..Real.pi,
      (1 - Real.cos (x.1 * a) * Real.exp (-kernel_mu a) ^ x.2.natAbs) / kernel_twoSinh a := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun a _ => ?_
    simp only [hH]
    ring
  change ((2 * Real.pi) ^ 2)⁻¹ *
    (∫ θ in Set.Icc ((-Real.pi, -Real.pi) : ℝ × ℝ) (Real.pi, Real.pi), F θ) = _
  rw [hsq, intervalIntegral.integral_congr_ae hGH, hhalf, hHint]
  field_simp

private lemma kernel_swap (x : Plane) : latLog x.swap = latLog x := by
  unfold latLog
  refine congrArg (((2 * Real.pi) ^ 2)⁻¹ * ·) ?_
  rw [kernel_sq_restrict, ← integral_prod_swap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [add_comm (θ.2 * _), sub_right_comm]

/-! ### Bounds for the exponent and the denominator -/

private lemma kernel_arsinh_lower {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 6 ≤ Real.arsinh u := by
  have hder : ∀ v : ℝ, HasDerivAt (fun v => Real.arsinh v - v + v ^ 3 / 6)
      ((Real.sqrt (1 + v ^ 2))⁻¹ - 1 + v ^ 2 / 2) v := by
    intro v
    have h := ((Real.hasDerivAt_arsinh v).sub (hasDerivAt_id v)).add
      ((hasDerivAt_pow 3 v).div_const 6)
    refine h.congr_deriv ?_
    push_cast
    ring
  have hmono : Monotone fun v => Real.arsinh v - v + v ^ 3 / 6 := by
    refine monotone_of_hasDerivAt_nonneg hder fun v => ?_
    change (0 : ℝ) ≤ (Real.sqrt (1 + v ^ 2))⁻¹ - 1 + v ^ 2 / 2
    set w := Real.sqrt (1 + v ^ 2) with hw
    have hw2 : w ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
    have hw0 : 0 < w := Real.sqrt_pos.2 (by positivity)
    have key : 1 - v ^ 2 / 2 ≤ w⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hw0]
      rcases le_or_gt 2 (v ^ 2) with h | h
      · have : (1 - v ^ 2 / 2) * w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hw0.le
        linarith
      · have h2 : ((1 - v ^ 2 / 2) * w) ^ 2 ≤ 1 := by
          rw [mul_pow, hw2]
          nlinarith [mul_nonneg (sq_nonneg (v ^ 2)) (show 0 ≤ 3 - v ^ 2 by linarith)]
        exact (abs_le_of_sq_le_sq' (by simpa using h2) zero_le_one).2
    linarith
  have h := hmono hu
  simp only [Real.arsinh_zero] at h
  norm_num at h
  linarith

private lemma kernel_sin_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    0 ≤ Real.sin (θ / 2) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])

private lemma kernel_mu_bounds {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    θ - θ ^ 3 / 12 ≤ kernel_mu θ ∧ kernel_mu θ ≤ θ ∧ θ / 6 ≤ kernel_mu θ := by
  have hs0 := kernel_sin_nonneg h0 h1
  have hv : 0 ≤ θ / 2 := by linarith
  have hsle : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le hv
  have hsge := Real.sin_ge_sub_cube hv
  have hlow : θ - θ ^ 3 / 12 ≤ kernel_mu θ := by
    rw [kernel_mu, abs_of_nonneg hs0]
    have h2 := kernel_arsinh_lower hs0
    have h3 : Real.sin (θ / 2) ^ 3 ≤ (θ / 2) ^ 3 := pow_le_pow_left₀ hs0 hsle 3
    linarith
  refine ⟨hlow, ?_, ?_⟩
  · rw [kernel_mu, abs_of_nonneg hs0]
    have h2 : Real.arsinh (Real.sin (θ / 2)) ≤ Real.arsinh (Real.sinh (θ / 2)) :=
      Real.arsinh_le_arsinh.2 (hsle.trans (Real.self_le_sinh_iff.2 hv))
    rw [Real.arsinh_sinh] at h2
    linarith
  · have h2 : θ ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2]
    have h3 : θ ^ 3 ≤ 10 * θ := by
      have := mul_le_mul_of_nonneg_right h2 h0
      linarith [show θ ^ 3 = θ ^ 2 * θ by ring]
    linarith

private lemma kernel_twoSinh_bound {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi) :
    |(kernel_twoSinh θ)⁻¹ - (2 * θ)⁻¹| ≤ θ := by
  have hpi := Real.pi_pos
  have hs0 := kernel_sin_nonneg h0.le h1
  have hsle : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
  have hsge := Real.sin_ge_sub_cube (show 0 ≤ θ / 2 by linarith)
  have hsj : θ / 4 ≤ Real.sin (θ / 2) := by
    have h := Real.mul_le_sin (show 0 ≤ θ / 2 by linarith) (by linarith)
    have h2 : θ / 4 ≤ 2 / Real.pi * (θ / 2) := by
      have e : 2 / Real.pi * (θ / 2) = θ / Real.pi := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_left h0.le hpi Real.pi_le_four
    linarith
  set s := Real.sin (θ / 2) with hs
  set w := Real.sqrt (1 + s ^ 2) with hw
  have hw2 : w ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hw1 : 1 ≤ w := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg s])
  have hwu : w ≤ 1 + s ^ 2 / 2 := by nlinarith [sq_nonneg (w - 1)]
  have hS : kernel_twoSinh θ = 4 * s * w := by rw [kernel_twoSinh, ← hs, abs_of_nonneg hs0, ← hw]
  have hSlo : 4 * s ≤ kernel_twoSinh θ := by
    rw [hS]
    exact le_mul_of_one_le_right (by linarith) hw1
  have hShi : kernel_twoSinh θ ≤ 4 * s + 2 * s ^ 3 := by
    rw [hS]
    have := mul_le_mul_of_nonneg_left hwu (show 0 ≤ 4 * s by linarith)
    linarith [show 4 * s * (1 + s ^ 2 / 2) = 4 * s + 2 * s ^ 3 by ring]
  have hs3 : s ^ 3 ≤ (θ / 2) ^ 3 := pow_le_pow_left₀ hs0 hsle 3
  have hSθ : θ ≤ kernel_twoSinh θ := by linarith
  have hSpos : 0 < kernel_twoSinh θ := h0.trans_le hSθ
  have hθ3 : 0 ≤ θ ^ 3 := by positivity
  have hclose : |2 * θ - kernel_twoSinh θ| ≤ θ ^ 3 / 4 := by
    rw [abs_le]
    constructor <;> linarith
  rw [inv_sub_inv hSpos.ne' (by positivity), abs_div, abs_of_pos (by positivity :
    0 < kernel_twoSinh θ * (2 * θ)), div_le_iff₀ (by positivity)]
  refine hclose.trans ?_
  have h2 := mul_le_mul_of_nonneg_left hSθ (show 0 ≤ 2 * θ ^ 2 by positivity)
  nlinarith [hθ3]

/-- The difference of the two exponential kernels, lattice and continuum. -/
private lemma kernel_err {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi) {n : ℕ} (hn : 1 ≤ n) :
    |Real.exp (-kernel_mu θ) ^ n * (kernel_twoSinh θ)⁻¹ - Real.exp (-θ) ^ n * (2 * θ)⁻¹| ≤
      36 / n * Real.exp (-(n / 12 * θ)) := by
  obtain ⟨hlow, hup, h6⟩ := kernel_mu_bounds h0.le h1
  have hS := kernel_twoSinh_bound h0 h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set μ := kernel_mu θ with hμ
  set y := (n : ℝ) / 12 * θ with hy
  have hy0 : 0 ≤ y := by positivity
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
  set p := Real.exp (n * -μ) with hp
  set q := Real.exp (n * -θ) with hq
  have hp0 : 0 < p := Real.exp_pos _
  have hpy : p ≤ Real.exp (-y) * Real.exp (-y) := by
    rw [hp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left h6 hn0.le
    linarith [show y = n * (θ / 6) / 2 by rw [hy]; ring]
  have hqp : q ≤ p := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hup hn0.le
    linarith
  have hpq : p - q ≤ p * (n * (θ ^ 3 / 12)) := by
    have e : q = p * Real.exp (-(n * (θ - μ))) := by
      rw [hp, hq, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have h2 := Real.add_one_le_exp (-(n * (θ - μ)))
    have h3 : (n : ℝ) * (θ - μ) ≤ n * (θ ^ 3 / 12) :=
      mul_le_mul_of_nonneg_left (by linarith) hn0.le
    have h4 := mul_le_mul_of_nonneg_left h2 hp0.le
    have h5 := mul_le_mul_of_nonneg_left h3 hp0.le
    linarith
  have esplit : p * (kernel_twoSinh θ)⁻¹ - q * (2 * θ)⁻¹ =
      p * ((kernel_twoSinh θ)⁻¹ - (2 * θ)⁻¹) + (p - q) * (2 * θ)⁻¹ := by ring
  have hA : |p * ((kernel_twoSinh θ)⁻¹ - (2 * θ)⁻¹)| ≤ p * θ := by
    rw [abs_mul, abs_of_pos hp0]
    exact mul_le_mul_of_nonneg_left hS hp0.le
  have hB : |(p - q) * (2 * θ)⁻¹| ≤ p * (n * θ ^ 2 / 24) := by
    have h2θ : (0 : ℝ) ≤ (2 * θ)⁻¹ := by positivity
    rw [abs_of_nonneg (mul_nonneg (by linarith) h2θ)]
    have h := mul_le_mul_of_nonneg_right hpq h2θ
    have e : p * (n * (θ ^ 3 / 12)) * (2 * θ)⁻¹ = p * (n * θ ^ 2 / 24) := by
      field_simp
      ring
    linarith
  have hpoly : θ + n * θ ^ 2 / 24 ≤ 36 / n * Real.exp y := by
    have e : θ + n * θ ^ 2 / 24 = (12 * y + 6 * y ^ 2) / n := by
      rw [hy]
      field_simp
      ring
    have h2 := Real.quadratic_le_exp_of_nonneg hy0
    rw [e, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg y]) hn0.le
  rw [esplit]
  calc |p * ((kernel_twoSinh θ)⁻¹ - (2 * θ)⁻¹) + (p - q) * (2 * θ)⁻¹|
      ≤ p * θ + p * (n * θ ^ 2 / 24) := (abs_add_le _ _).trans (add_le_add hA hB)
    _ = p * (θ + n * θ ^ 2 / 24) := by ring
    _ ≤ (Real.exp (-y) * Real.exp (-y)) * (36 / n * Real.exp y) :=
        mul_le_mul hpy hpoly (by positivity) (by positivity)
    _ = 36 / n * Real.exp (-y) := by
        have e : Real.exp (-y) * Real.exp y = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        linear_combination (36 / n * Real.exp (-y)) * e

/-! ### The continuum integral -/

/-- A bounded measurable function is integrable on `(0, b)`. -/
private lemma kernel_ii {f : ℝ → ℝ} {b C : ℝ} (hb : 0 ≤ b) (hf : Measurable f)
    (h : ∀ θ, 0 < θ → θ ≤ b → |f θ| ≤ C) : IntervalIntegrable f volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hf.aestronglyMeasurable C ?_
  exact (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => h θ hθ.1 hθ.2

private lemma kernel_one_sub_exp {u : ℝ} (hu : 0 < u) : |(1 - Real.exp (-u)) / u| ≤ 1 := by
  have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.add_one_le_exp (-u)
  rw [abs_of_nonneg (div_nonneg (by linarith) hu.le), div_le_one hu]
  linarith

private lemma kernel_J_int {m : ℝ} {n : ℕ} :
    IntervalIntegrable (fun θ => (1 - Real.cos (m * θ) * Real.exp (-θ) ^ n) / θ) volume 0
      Real.pi := by
  refine kernel_ii (C := n + m ^ 2 * Real.pi / 2) Real.pi_pos.le (by fun_prop) fun θ h0 h1 => ?_
  set e := Real.exp (-θ) ^ n with he
  set c := Real.cos (m * θ) with hc
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
  have he2 : 1 - e ≤ n * θ := by
    have h := Real.add_one_le_exp (n * -θ)
    rw [Real.exp_natCast_mul, ← he] at h
    linarith
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hc2 : 1 - c ≤ (m * θ) ^ 2 / 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := m * θ)
    linarith
  have hce : c * e ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hc1 he0
    linarith
  have hnum : 1 - c * e ≤ n * θ + (m * θ) ^ 2 / 2 := by
    have h2 := mul_le_mul_of_nonneg_left he1 (show 0 ≤ 1 - c by linarith)
    linarith [show 1 - c * e = (1 - e) + (1 - c) * e by ring]
  rw [abs_of_nonneg (div_nonneg (by linarith) h0.le), div_le_iff₀ h0]
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ m ^ 2 * θ / 2 by positivity)
  linarith [show (n + m ^ 2 * Real.pi / 2) * θ = n * θ + m ^ 2 * Real.pi / 2 * θ by ring,
    show (m * θ) ^ 2 / 2 = m ^ 2 * θ / 2 * θ by ring]

/-- `∫_0^T (1 - e^{-u}) / u du` is `log T` plus a constant, up to `e^{-T}`. -/
private lemma kernel_J_log : ∃ K : ℝ, ∀ T : ℝ, 1 ≤ T →
    |(∫ u in (0 : ℝ)..T, (1 - Real.exp (-u)) / u) - (K + Real.log T)| ≤ Real.exp (-T) := by
  set f : ℝ → ℝ := fun u => (1 - Real.exp (-u)) / u with hf
  set g : ℝ → ℝ := fun u => Real.exp (-u) / u with hg
  refine ⟨(∫ u in (0 : ℝ)..1, f u) - ∫ u in Set.Ioi (1 : ℝ), g u, fun T hT => ?_⟩
  have hfi : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b := fun b hb =>
    kernel_ii hb (by fun_prop) fun θ h0 _ => kernel_one_sub_exp h0
  have hexp : ∀ a : ℝ, IntegrableOn (fun u => Real.exp (-u)) (Set.Ioi a) := fun a => by
    simpa using exp_neg_integrableOn_Ioi a one_pos
  have hgle : ∀ a : ℝ, 1 ≤ a → ∀ u ∈ Set.Ioi a, 0 ≤ g u ∧ g u ≤ Real.exp (-u) := by
    intro a ha u hu
    have hu1 : 1 ≤ u := ha.trans (le_of_lt hu)
    exact ⟨div_nonneg (Real.exp_pos _).le (by linarith),
      div_le_self (Real.exp_pos _).le hu1⟩
  have hgi : ∀ a : ℝ, 1 ≤ a → IntegrableOn g (Set.Ioi a) := by
    intro a ha
    refine (hexp a).mono' (by fun_prop : Measurable g).aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hgle a ha u hu).1]
    exact (hgle a ha u hu).2
  have htail : 0 ≤ ∫ u in Set.Ioi T, g u ∧ ∫ u in Set.Ioi T, g u ≤ Real.exp (-T) := by
    constructor
    · exact setIntegral_nonneg measurableSet_Ioi fun u hu => (hgle T hT u hu).1
    · rw [← integral_exp_neg_Ioi T]
      exact setIntegral_mono_on (hgi T hT) (hexp T) measurableSet_Ioi
        fun u hu => (hgle T hT u hu).2
  have hsplit := intervalIntegral.integral_interval_add_Ioi (hgi 1 le_rfl) (hgi T hT)
  have h0T : ∫ u in (0 : ℝ)..T, f u = (∫ u in (0 : ℝ)..1, f u) + ∫ u in (1 : ℝ)..T, f u := by
    refine (intervalIntegral.integral_add_adjacent_intervals (hfi 1 zero_le_one) ?_).symm
    exact (hfi 1 zero_le_one).symm.trans (hfi T (by linarith))
  have hpos : ∀ u ∈ Set.uIcc 1 T, u ≠ 0 := by
    intro u hu
    rw [Set.uIcc_of_le hT] at hu
    exact (show (0 : ℝ) < u by linarith [hu.1]).ne'
  have hinv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 1 T :=
    (ContinuousOn.inv₀ continuousOn_id hpos).intervalIntegrable
  have hgii : IntervalIntegrable g volume 1 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact (hgi 1 le_rfl).mono_set Set.Ioc_subset_Ioi_self
  have h1T : ∫ u in (1 : ℝ)..T, f u = Real.log T - ∫ u in (1 : ℝ)..T, g u := by
    have e : ∫ u in (1 : ℝ)..T, f u = ∫ u in (1 : ℝ)..T, (u⁻¹ - g u) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [hf, hg]
      ring
    rw [e, intervalIntegral.integral_sub hinv hgii,
      integral_inv_of_pos one_pos (by linarith), div_one]
  have e : (∫ u in (0 : ℝ)..T, f u) - ((∫ u in (0 : ℝ)..1, f u) -
      (∫ u in Set.Ioi (1 : ℝ), g u) + Real.log T) = ∫ u in Set.Ioi T, g u := by
    linarith
  rw [e, abs_of_nonneg htail.1]
  exact htail.2

private lemma kernel_J_zero {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.exp (-θ) ^ n) / θ =
      ∫ u in (0 : ℝ)..(n * Real.pi), (1 - Real.exp (-u)) / u := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact this.ne'
  have e : ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.exp (-θ) ^ n) / θ =
      ∫ θ in (0 : ℝ)..Real.pi,
        (n : ℝ) * ((fun u => (1 - Real.exp (-u)) / u) ((n : ℝ) * θ)) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [← Real.exp_natCast_mul, mul_neg]
    field_simp
  rw [e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u => (1 - Real.exp (-u)) / u) hn0, mul_zero,
    smul_eq_mul, mul_inv_cancel_left₀ hn0]

/-- The dependence of the continuum integral on the frequency `m`. -/
private lemma kernel_J_shift {m : ℝ} (hm : 0 ≤ m) {n : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) :
    |(∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos (m * θ) * Real.exp (-θ) ^ n) / θ) -
        (∫ θ in (0 : ℝ)..Real.pi, (1 - Real.exp (-θ) ^ n) / θ) -
        (Real.log ((n : ℝ) ^ 2 + m ^ 2) - Real.log ((n : ℝ) ^ 2)) / 2| ≤
      2 * Real.exp (-(n * Real.pi)) := by
  have hpi := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : ∀ t : ℝ, 0 < (n : ℝ) ^ 2 + t ^ 2 := fun t => by positivity
  set R : ℝ → ℝ := fun t => Real.exp (-(n * Real.pi)) *
    ((n : ℝ) * Real.sin (t * Real.pi) + t * Real.cos (t * Real.pi)) / ((n : ℝ) ^ 2 + t ^ 2)
    with hR
  have hinner : ∀ t : ℝ, ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-θ) ^ n * Real.sin (t * θ) =
      t / ((n : ℝ) ^ 2 + t ^ 2) - R t := by
    intro t
    set P : ℝ → ℝ := fun θ => -(Real.exp (-(n * θ)) *
      ((n : ℝ) * Real.sin (t * θ) + t * Real.cos (t * θ))) / ((n : ℝ) ^ 2 + t ^ 2) with hP
    have hder : ∀ θ : ℝ, HasDerivAt P (Real.exp (-θ) ^ n * Real.sin (t * θ)) θ := by
      intro θ
      have h1 : HasDerivAt (fun θ : ℝ => Real.exp (-(n * θ)))
          (Real.exp (-(n * θ)) * -((n : ℝ) * 1)) θ :=
        ((hasDerivAt_id θ).const_mul (n : ℝ)).neg.exp
      have h2 : HasDerivAt (fun θ : ℝ => (n : ℝ) * Real.sin (t * θ))
          ((n : ℝ) * (Real.cos (t * θ) * (t * 1))) θ :=
        (((hasDerivAt_id θ).const_mul t).sin).const_mul (n : ℝ)
      have h3 : HasDerivAt (fun θ : ℝ => t * Real.cos (t * θ))
          (t * (-Real.sin (t * θ) * (t * 1))) θ :=
        (((hasDerivAt_id θ).const_mul t).cos).const_mul t
      have h := ((h1.mul (h2.add h3)).neg).div_const ((n : ℝ) ^ 2 + t ^ 2)
      refine h.congr_deriv ?_
      have e : Real.exp (-θ) ^ n = Real.exp (-(n * θ)) := by
        rw [← Real.exp_natCast_mul, mul_neg]
      rw [e, div_eq_iff (hden t).ne']
      simp only [Pi.add_apply]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P) (fun θ _ => hder θ)
      ((by fun_prop : Continuous fun θ : ℝ =>
        Real.exp (-θ) ^ n * Real.sin (t * θ)).intervalIntegrable _ _)]
    simp only [hP, hR, mul_zero, neg_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero,
      mul_one, one_mul, zero_add]
    ring
  have hdiff : (∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos (m * θ) * Real.exp (-θ) ^ n) / θ) -
      (∫ θ in (0 : ℝ)..Real.pi, (1 - Real.exp (-θ) ^ n) / θ) =
      ∫ t in (0 : ℝ)..m, ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-θ) ^ n * Real.sin (t * θ) := by
    have h0 : IntervalIntegrable (fun θ => (1 - Real.exp (-θ) ^ n) / θ) volume 0 Real.pi := by
      simpa using kernel_J_int (m := 0) (n := n)
    rw [← intervalIntegral.integral_sub kernel_J_int h0]
    have hpt : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 Real.pi →
        (1 - Real.cos (m * θ) * Real.exp (-θ) ^ n) / θ - (1 - Real.exp (-θ) ^ n) / θ =
          ∫ t in (0 : ℝ)..m, Real.exp (-θ) ^ n * Real.sin (t * θ) := by
      refine Filter.Eventually.of_forall fun θ hθ => ?_
      rw [Set.uIoc_of_le hpi.le] at hθ
      have hθ0 : θ ≠ 0 := hθ.1.ne'
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_right (fun u => Real.sin u) hθ0, zero_mul,
        integral_sin, Real.cos_zero, smul_eq_mul]
      ring
    rw [intervalIntegral.integral_congr_ae hpt]
    have hcont : Continuous (Function.uncurry fun θ t : ℝ =>
        Real.exp (-θ) ^ n * Real.sin (t * θ)) := by
      unfold Function.uncurry
      fun_prop
    exact intervalIntegral_intervalIntegral_swap
      ((hcont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
  have hRc : Continuous R := by
    refine Continuous.div ?_ (by fun_prop) fun t => (hden t).ne'
    fun_prop
  have hmain : ∫ t in (0 : ℝ)..m, t / ((n : ℝ) ^ 2 + t ^ 2) =
      (Real.log ((n : ℝ) ^ 2 + m ^ 2) - Real.log ((n : ℝ) ^ 2)) / 2 := by
    have hder : ∀ t : ℝ, HasDerivAt (fun t => Real.log ((n : ℝ) ^ 2 + t ^ 2) / 2)
        (t / ((n : ℝ) ^ 2 + t ^ 2)) t := by
      intro t
      have h := (((hasDerivAt_pow 2 t).const_add ((n : ℝ) ^ 2)).log (hden t).ne').div_const 2
      refine h.congr_deriv ?_
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      ((Continuous.div continuous_id (by fun_prop) fun t => (hden t).ne').intervalIntegrable
        _ _)]
    rw [zero_pow two_ne_zero, add_zero]
    ring
  have hRbound : ∀ t ∈ Set.uIoc 0 m, ‖R t‖ ≤ 2 * Real.exp (-(n * Real.pi)) / n := by
    intro t ht
    rw [Set.uIoc_of_le hm] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have htn : t ≤ n := ht.2.trans hmn
    have hnum : |(n : ℝ) * Real.sin (t * Real.pi) + t * Real.cos (t * Real.pi)| ≤ n + t := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos hn0]
        exact mul_le_of_le_one_right hn0.le (Real.abs_sin_le_one _)
      · rw [abs_mul, abs_of_nonneg ht0]
        exact mul_le_of_le_one_right ht0 (Real.abs_cos_le_one _)
    have hfrac : (n + t) / ((n : ℝ) ^ 2 + t ^ 2) ≤ 2 / n := by
      rw [div_le_div_iff₀ (hden t) hn0]
      have := mul_le_mul_of_nonneg_left htn hn0.le
      nlinarith [sq_nonneg t]
    rw [Real.norm_eq_abs, hR]
    simp only
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (hden t), mul_div_assoc]
    have h := (div_le_div_of_nonneg_right hnum (hden t).le).trans hfrac
    have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(n * Real.pi))).le
    refine h2.trans (le_of_eq ?_)
    ring
  have hRint : ‖∫ t in (0 : ℝ)..m, R t‖ ≤ 2 * Real.exp (-(n * Real.pi)) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hRbound).trans ?_
    rw [sub_zero, abs_of_nonneg hm, div_mul_eq_mul_div, div_le_iff₀ hn0]
    exact mul_le_mul_of_nonneg_left hmn (by positivity)
  have htot : (∫ t in (0 : ℝ)..m, ∫ θ in (0 : ℝ)..Real.pi,
        Real.exp (-θ) ^ n * Real.sin (t * θ)) =
      (Real.log ((n : ℝ) ^ 2 + m ^ 2) - Real.log ((n : ℝ) ^ 2)) / 2 -
        ∫ t in (0 : ℝ)..m, R t := by
    have hmi : IntervalIntegrable (fun t : ℝ => t / ((n : ℝ) ^ 2 + t ^ 2)) volume 0 m :=
      (Continuous.div continuous_id (by fun_prop) fun t => (hden t).ne').intervalIntegrable _ _
    simp only [hinner]
    rw [intervalIntegral.integral_sub hmi (hRc.intervalIntegrable _ _), hmain]
  rw [hdiff, htot, sub_sub_cancel_left, abs_neg, ← Real.norm_eq_abs]
  exact hRint

/-! ### The value of the kernel -/

private lemma kernel_value_sector : ∃ c : ℝ, ∀ x : Plane, x.1.natAbs ≤ x.2.natAbs →
    1 ≤ x.2.natAbs → |latLog x - ((2 * Real.pi)⁻¹ * Real.log (latLen x) + c)| ≤
      145 / (x.2.natAbs : ℝ) ^ 2 := by
  obtain ⟨K, hK⟩ := kernel_J_log
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set g : ℝ → ℝ := fun θ => (kernel_twoSinh θ)⁻¹ - (2 * θ)⁻¹ with hg
  refine ⟨Real.pi⁻¹ * (∫ θ in (0 : ℝ)..Real.pi, g θ) +
    (2 * Real.pi)⁻¹ * (K + Real.log Real.pi), fun x hmn hn => ?_⟩
  set n := x.2.natAbs with hndef
  set m : ℝ := |(x.1 : ℝ)| with hmdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : 0 ≤ m := abs_nonneg _
  have hmcast : m = (x.1.natAbs : ℝ) := by rw [hmdef, Nat.cast_natAbs, Int.cast_abs]
  have hmn' : m ≤ n := by
    rw [hmcast]
    exact_mod_cast hmn
  set c : ℝ → ℝ := fun θ => Real.cos (m * θ) with hc
  set E : ℝ → ℝ := fun θ => Real.exp (-kernel_mu θ) ^ n * (kernel_twoSinh θ)⁻¹ -
    Real.exp (-θ) ^ n * (2 * θ)⁻¹ with hE
  have hmeas : Measurable fun θ => (kernel_twoSinh θ)⁻¹ := by
    unfold kernel_twoSinh
    fun_prop
  have hmuc : Continuous kernel_mu :=
    continuous_const.mul (Real.continuous_arsinh.comp
      (Real.continuous_sin.comp (continuous_id.div_const 2)).abs)
  have hmeasmu : Measurable fun θ => Real.exp (-kernel_mu θ) :=
    (Real.continuous_exp.comp hmuc.neg).measurable
  have hgi : IntervalIntegrable g volume 0 Real.pi :=
    kernel_ii (C := Real.pi) hpi.le (hmeas.sub (by fun_prop))
      fun θ h0 h1 => (kernel_twoSinh_bound h0 h1).trans h1
  have hJi : IntervalIntegrable
      (fun θ => (1 - Real.cos (m * θ) * Real.exp (-θ) ^ n) / θ) volume 0 Real.pi := kernel_J_int
  have hEbound : ∀ θ, 0 < θ → θ ≤ Real.pi →
      |c θ * E θ| ≤ 36 / n * Real.exp (-(n / 12 * θ)) := by
    intro θ h0 h1
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (kernel_err h0 h1 hn)
  have hEmeas : Measurable fun θ => c θ * E θ :=
    (by fun_prop : Measurable c).mul (((hmeasmu.pow_const n).mul hmeas).sub (by fun_prop))
  have hEi : IntervalIntegrable (fun θ => c θ * E θ) volume 0 Real.pi := by
    refine kernel_ii (C := 36 / n) hpi.le hEmeas fun θ h0 h1 => (hEbound θ h0 h1).trans ?_
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ (n : ℝ) / 12 * θ := by positivity
    linarith
  have hEint : |∫ θ in (0 : ℝ)..Real.pi, c θ * E θ| ≤ 432 / (n : ℝ) ^ 2 := by
    have hexpi : IntervalIntegrable (fun θ : ℝ => 36 / n * Real.exp (-(n / 12 * θ))) volume 0
        Real.pi := (by fun_prop : Continuous fun θ : ℝ =>
          36 / (n : ℝ) * Real.exp (-(n / 12 * θ))).intervalIntegrable _ _
    have h1 : ‖∫ θ in (0 : ℝ)..Real.pi, c θ * E θ‖ ≤
        ∫ θ in (0 : ℝ)..Real.pi, 36 / n * Real.exp (-(n / 12 * θ)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hpi.le ?_ hexpi
      exact Filter.Eventually.of_forall fun θ hθ => hEbound θ hθ.1 hθ.2
    have h2 : ∫ θ in (0 : ℝ)..Real.pi, 36 / n * Real.exp (-(n / 12 * θ)) =
        432 / (n : ℝ) ^ 2 * (1 - Real.exp (-(n / 12 * Real.pi))) := by
      have hder : ∀ θ : ℝ, HasDerivAt
          (fun θ => -(432 / (n : ℝ) ^ 2 * Real.exp (-(n / 12 * θ))))
          (36 / n * Real.exp (-(n / 12 * θ))) θ := by
        intro θ
        have h := ((((hasDerivAt_id θ).const_mul ((n : ℝ) / 12)).neg.exp).const_mul
          (432 / (n : ℝ) ^ 2)).neg
        refine h.congr_deriv ?_
        simp only [Pi.neg_apply, id_eq]
        field_simp
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hder θ) hexpi]
      rw [mul_zero, neg_zero, Real.exp_zero]
      ring
    rw [← Real.norm_eq_abs]
    refine h1.trans (h2.le.trans (mul_le_of_le_one_right (by positivity) ?_))
    linarith [Real.exp_pos (-(n / 12 * Real.pi))]
  have hdecomp : latLog x = Real.pi⁻¹ * (∫ θ in (0 : ℝ)..Real.pi, g θ) +
      (2 * Real.pi)⁻¹ *
        (∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos (m * θ) * Real.exp (-θ) ^ n) / θ) -
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, c θ * E θ := by
    have hcos : ∀ θ : ℝ, Real.cos (x.1 * θ) = c θ := by
      intro θ
      simp only [hc, hmdef]
      rcases abs_choice (x.1 : ℝ) with h | h
      · rw [h]
      · rw [h, neg_mul, Real.cos_neg]
    have hpt : ∫ θ in (0 : ℝ)..Real.pi,
          (1 - Real.cos (x.1 * θ) * Real.exp (-kernel_mu θ) ^ n) / kernel_twoSinh θ =
        ∫ θ in (0 : ℝ)..Real.pi,
          (g θ + 2⁻¹ * ((1 - Real.cos (m * θ) * Real.exp (-θ) ^ n) / θ) - c θ * E θ) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [hcos, hg, hE, hc, mul_inv, div_eq_mul_inv]
      ring
    rw [kernel_rep, ← hndef, hpt,
      intervalIntegral.integral_sub (hgi.add (hJi.const_mul _)) hEi,
      intervalIntegral.integral_add hgi (hJi.const_mul _),
      intervalIntegral.integral_const_mul, mul_inv]
    ring
  have hshift := kernel_J_shift hm0 hn hmn'
  have hzero := hK (n * Real.pi) (by nlinarith)
  rw [← kernel_J_zero hn] at hzero
  have hlen : Real.log (latLen x) = Real.log ((n : ℝ) ^ 2 + m ^ 2) / 2 := by
    have e : (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 = (n : ℝ) ^ 2 + m ^ 2 := by
      have h2 : (n : ℝ) = |(x.2 : ℝ)| := by rw [hndef, Nat.cast_natAbs, Int.cast_abs]
      rw [h2, hmdef, sq_abs, sq_abs, add_comm]
    rw [latLen, e, Real.log_sqrt (by positivity)]
  have hlogT : Real.log (n * Real.pi) = Real.log ((n : ℝ) ^ 2) / 2 + Real.log Real.pi := by
    rw [Real.log_mul hn0.ne' hpi.ne', Real.log_pow]
    push_cast
    ring
  set J := ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos (m * θ) * Real.exp (-θ) ^ n) / θ with hJ
  set J0 := ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.exp (-θ) ^ n) / θ with hJ0
  set e := Real.exp (-(n * Real.pi)) with he
  have hJerr : |J - (K + Real.log Real.pi + Real.log ((n : ℝ) ^ 2 + m ^ 2) / 2)| ≤ 3 * e := by
    have h1 := abs_le.1 hshift
    have h2 := abs_le.1 hzero
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hen : e ≤ 1 / (n : ℝ) ^ 2 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ (n : ℝ) * Real.pi by positivity)
    have h2 : (n : ℝ) ^ 2 ≤ Real.exp (n * Real.pi) := by
      have h3 : (2 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (n : ℝ))
      nlinarith [mul_nonneg hn0.le hpi.le]
    rw [he, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) h2
  have hfinal : latLog x - ((2 * Real.pi)⁻¹ * Real.log (latLen x) +
        (Real.pi⁻¹ * (∫ θ in (0 : ℝ)..Real.pi, g θ) +
          (2 * Real.pi)⁻¹ * (K + Real.log Real.pi))) =
      (2 * Real.pi)⁻¹ * (J - (K + Real.log Real.pi + Real.log ((n : ℝ) ^ 2 + m ^ 2) / 2)) -
        Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, c θ * E θ := by
    rw [hdecomp, hlen]
    ring
  rw [hfinal]
  have h6 : (2 * Real.pi)⁻¹ ≤ 6⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  have h3 : Real.pi⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) hpi3.le
  have hA : |(2 * Real.pi)⁻¹ * (J - (K + Real.log Real.pi +
      Real.log ((n : ℝ) ^ 2 + m ^ 2) / 2))| ≤ 6⁻¹ * (3 * e) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
    exact mul_le_mul h6 hJerr (abs_nonneg _) (by norm_num)
  have hB : |Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, c θ * E θ| ≤ 3⁻¹ * (432 / (n : ℝ) ^ 2) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hpi)]
    exact mul_le_mul h3 hEint (abs_nonneg _) (by norm_num)
  refine (abs_sub _ _).trans ((add_le_add hA hB).trans ?_)
  have e1 : (145 : ℝ) / (n : ℝ) ^ 2 = 145 * (1 / (n : ℝ) ^ 2) := by ring
  have e2 : (432 : ℝ) / (n : ℝ) ^ 2 = 432 * (1 / (n : ℝ) ^ 2) := by ring
  have h0 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
  rw [e1, e2]
  linarith

private lemma kernel_len_sq (x : Plane) : latLen x ^ 2 = (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma kernel_one_le_sq {x : Plane} (hx : x ≠ 0) :
    1 ≤ (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 := by
  have h : 1 ≤ x.1 ^ 2 + x.2 ^ 2 := by
    by_contra h
    have h1 : x.1 ^ 2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    have h2 : x.2 ^ 2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    exact hx (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h1)
      (pow_eq_zero_iff two_ne_zero |>.1 h2))
  exact_mod_cast h

private lemma kernel_one_le_len {x : Plane} (hx : x ≠ 0) : 1 ≤ latLen x :=
  Real.one_le_sqrt.2 (kernel_one_le_sq hx)

private lemma kernel_value_sq : ∃ c : ℝ, ∀ x : Plane, x ≠ 0 →
    |latLog x - ((2 * Real.pi)⁻¹ * Real.log (latLen x) + c)| ≤ 300 / latLen x ^ 2 := by
  obtain ⟨c, hc⟩ := kernel_value_sector
  have main : ∀ y : Plane, y ≠ 0 → y.1.natAbs ≤ y.2.natAbs →
      |latLog y - ((2 * Real.pi)⁻¹ * Real.log (latLen y) + c)| ≤ 300 / latLen y ^ 2 := by
    intro y hy h
    have hn : 1 ≤ y.2.natAbs := by
      by_contra h0
      have h2 : y.2 = 0 := by omega
      have h1 : y.1 = 0 := by omega
      exact hy (Prod.ext h1 h2)
    refine (hc y h hn).trans ?_
    have hn0 : (0 : ℝ) < y.2.natAbs := by exact_mod_cast hn
    have hpos : 0 < latLen y ^ 2 := pow_pos (one_pos.trans_le (kernel_one_le_len hy)) 2
    have hle : latLen y ^ 2 ≤ 2 * (y.2.natAbs : ℝ) ^ 2 := by
      have h1 : (y.1 : ℝ) ^ 2 ≤ (y.2 : ℝ) ^ 2 := by
        refine sq_le_sq.2 ?_
        rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
        exact_mod_cast h
      have h2 : (y.2.natAbs : ℝ) ^ 2 = (y.2 : ℝ) ^ 2 := by
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      rw [kernel_len_sq, h2]
      linarith
    rw [div_le_div_iff₀ (pow_pos hn0 2) hpos]
    nlinarith [sq_nonneg (y.2.natAbs : ℝ)]
  refine ⟨c, fun x hx => ?_⟩
  rcases le_total x.1.natAbs x.2.natAbs with h | h
  · exact main x hx h
  · have hsw : x.swap ≠ 0 := fun h0 => hx (by
      have := congrArg Prod.swap h0
      simpa using this)
    have hlen : latLen x.swap = latLen x :=
      congrArg Real.sqrt (add_comm ((x.2 : ℝ) ^ 2) ((x.1 : ℝ) ^ 2))
    have h2 := main x.swap hsw h
    rwa [kernel_swap, hlen] at h2

/-- The equation of the kernel, with `a(0) = 0`. -/
theorem latLog_lap (x : Plane) : latLog 0 = 0 ∧ 0 ≤ latLog x ∧
    4 * latLog x - (latLog (x + (1, 0)) + latLog (x - (1, 0)) + latLog (x + (0, 1)) +
      latLog (x - (0, 1))) = if x = 0 then -1 else 0 := by
  refine ⟨by simp [latLog], ?_, ?_⟩
  · refine mul_nonneg (by positivity) (integral_nonneg fun θ => ?_)
    exact div_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (kernel_den_nonneg _ _)
  · set F : Plane → ℝ × ℝ → ℝ := fun y θ => (1 - Real.cos (θ.1 * y.1 + θ.2 * y.2)) /
      (4 - 2 * Real.cos θ.1 - 2 * Real.cos θ.2) with hF
    set μ := (volume : Measure (ℝ × ℝ)).restrict
      (Set.Icc ((-Real.pi, -Real.pi) : ℝ × ℝ) (Real.pi, Real.pi)) with hμ
    have hint : ∀ y : Plane, Integrable (F y) μ := fun y => kernel_integrable _ _
    have ha : ∀ y : Plane, latLog y = ((2 * Real.pi) ^ 2)⁻¹ * ∫ θ, F y θ ∂μ := fun y => rfl
    have key : ∫ θ, (4 * F x θ - (F (x + (1, 0)) θ + F (x - (1, 0)) θ + F (x + (0, 1)) θ +
        F (x - (0, 1)) θ)) ∂μ = ∫ θ, -Real.cos (θ.1 * x.1 + θ.2 * x.2) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (show ∀ᵐ θ : ℝ × ℝ, θ ≠ 0 by
          rw [Measure.volume_eq_prod]
          exact Measure.ae_ne _ 0)] with θ hθ h0
      have hD : 4 - 2 * Real.cos θ.1 - 2 * Real.cos θ.2 ≠ 0 := by
        have hsq : 0 < θ.1 ^ 2 + θ.2 ^ 2 := by
          by_contra h
          have h1 : θ.1 ^ 2 = 0 := by nlinarith [sq_nonneg θ.1, sq_nonneg θ.2]
          have h2 : θ.2 ^ 2 = 0 := by nlinarith [sq_nonneg θ.1, sq_nonneg θ.2]
          exact h0 (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h1)
            (pow_eq_zero_iff two_ne_zero |>.1 h2))
        have hpi := Real.pi_pos
        refine (lt_of_lt_of_le ?_ (kernel_den_lower (abs_le.2 ⟨hθ.1.1, hθ.2.1⟩)
          (abs_le.2 ⟨hθ.1.2, hθ.2.2⟩))).ne'
        positivity
      set t := θ.1 * x.1 + θ.2 * x.2 with ht
      have e1 : F (x + (1, 0)) θ = (1 - Real.cos (t + θ.1)) /
          (4 - 2 * Real.cos θ.1 - 2 * Real.cos θ.2) := by
        simp only [hF, Prod.fst_add, Prod.snd_add, add_zero, Int.cast_add, Int.cast_one]
        rw [show θ.1 * ((x.1 : ℝ) + 1) + θ.2 * x.2 = t + θ.1 by rw [ht]; ring]
      have e2 : F (x - (1, 0)) θ = (1 - Real.cos (t - θ.1)) /
          (4 - 2 * Real.cos θ.1 - 2 * Real.cos θ.2) := by
        simp only [hF, Prod.fst_sub, Prod.snd_sub, sub_zero, Int.cast_sub, Int.cast_one]
        rw [show θ.1 * ((x.1 : ℝ) - 1) + θ.2 * x.2 = t - θ.1 by rw [ht]; ring]
      have e3 : F (x + (0, 1)) θ = (1 - Real.cos (t + θ.2)) /
          (4 - 2 * Real.cos θ.1 - 2 * Real.cos θ.2) := by
        simp only [hF, Prod.fst_add, Prod.snd_add, add_zero, Int.cast_add, Int.cast_one]
        rw [show θ.1 * (x.1 : ℝ) + θ.2 * ((x.2 : ℝ) + 1) = t + θ.2 by rw [ht]; ring]
      have e4 : F (x - (0, 1)) θ = (1 - Real.cos (t - θ.2)) /
          (4 - 2 * Real.cos θ.1 - 2 * Real.cos θ.2) := by
        simp only [hF, Prod.fst_sub, Prod.snd_sub, sub_zero, Int.cast_sub, Int.cast_one]
        rw [show θ.1 * (x.1 : ℝ) + θ.2 * ((x.2 : ℝ) - 1) = t - θ.2 by rw [ht]; ring]
      have e0 : F x θ = (1 - Real.cos t) / (4 - 2 * Real.cos θ.1 - 2 * Real.cos θ.2) := rfl
      clear_value t
      rw [e0, e1, e2, e3, e4, Real.cos_add t θ.1, Real.cos_sub t θ.1, Real.cos_add t θ.2,
        Real.cos_sub t θ.2]
      field_simp
      ring
    have h1 := hint (x + (1, 0))
    have h2 := hint (x - (1, 0))
    have h3 := hint (x + (0, 1))
    have h4 := hint (x - (0, 1))
    have hchar : ∫ θ, Real.cos (θ.1 * x.1 + θ.2 * x.2) ∂μ =
        if x = 0 then (2 * Real.pi) ^ 2 else 0 := kernel_int_char x
    have h12 : Integrable (fun θ => F (x + (1, 0)) θ + F (x - (1, 0)) θ) μ := h1.add h2
    have h123 : Integrable
        (fun θ => F (x + (1, 0)) θ + F (x - (1, 0)) θ + F (x + (0, 1)) θ) μ := h12.add h3
    have h1234 : Integrable (fun θ => F (x + (1, 0)) θ + F (x - (1, 0)) θ + F (x + (0, 1)) θ +
        F (x - (0, 1)) θ) μ := h123.add h4
    rw [integral_sub ((hint x).const_mul 4) h1234, integral_const_mul,
      integral_add h123 h4, integral_add h12 h3, integral_add h1 h2, integral_neg, hchar] at key
    rw [ha x, ha (x + (1, 0)), ha (x - (1, 0)), ha (x + (0, 1)), ha (x - (0, 1))]
    have hpi := Real.pi_ne_zero
    split_ifs at key ⊢ with hx
    · have hc : ((2 * Real.pi) ^ 2)⁻¹ * (2 * Real.pi) ^ 2 = 1 :=
        inv_mul_cancel₀ (by positivity)
      linear_combination ((2 * Real.pi) ^ 2)⁻¹ * key - hc
    · linear_combination ((2 * Real.pi) ^ 2)⁻¹ * key

/-- The logarithm with a constant `c₀`, up to `O(1/|x|)` (§49.2 [sub:readings-2]). -/
theorem latLog_value : ∃ c₀ C : ℝ, 0 < C ∧ ∀ x : Plane, x ≠ 0 →
    |latLog x - ((2 * Real.pi)⁻¹ * Real.log (latLen x) + c₀)| ≤ C / latLen x := by
  obtain ⟨c, hc⟩ := kernel_value_sq
  refine ⟨c, 300, by norm_num, fun x hx => (hc x hx).trans ?_⟩
  have h1 := kernel_one_le_len hx
  exact div_le_div_of_nonneg_left (by norm_num) (one_pos.trans_le h1)
    (le_self_pow₀ h1 two_ne_zero)

/-- The first differences of the kernel, up to `O(1/|x|²)`. -/
theorem latLog_diff : ∃ C : ℝ, 0 < C ∧ ∀ x e : Plane, x ≠ 0 → x + e ≠ 0 →
    e = (1, 0) ∨ e = (0, 1) →
    |latLog (x + e) - latLog x -
      (2 * Real.pi)⁻¹ * (Real.log (latLen (x + e)) - Real.log (latLen x))| ≤ C / latLen x ^ 2 := by
  obtain ⟨c, hc⟩ := kernel_value_sq
  refine ⟨1500, by norm_num, fun x e hx hxe he => ?_⟩
  have hA := hc (x + e) hxe
  have hB := hc x hx
  have hy := kernel_one_le_sq hxe
  have hle : latLen x ^ 2 ≤ 4 * latLen (x + e) ^ 2 := by
    rw [kernel_len_sq, kernel_len_sq]
    rcases he with rfl | rfl
    · simp only [Prod.fst_add, Prod.snd_add, add_zero, Int.cast_add, Int.cast_one] at hy ⊢
      nlinarith [sq_nonneg ((x.1 : ℝ) + 1 + 1), sq_nonneg (x.2 : ℝ)]
    · simp only [Prod.fst_add, Prod.snd_add, add_zero, Int.cast_add, Int.cast_one] at hy ⊢
      nlinarith [sq_nonneg ((x.2 : ℝ) + 1 + 1), sq_nonneg (x.1 : ℝ)]
  have hx2 : 0 < latLen x ^ 2 := pow_pos (one_pos.trans_le (kernel_one_le_len hx)) 2
  have hy2 : 0 < latLen (x + e) ^ 2 := pow_pos (one_pos.trans_le (kernel_one_le_len hxe)) 2
  have hA' : 300 / latLen (x + e) ^ 2 ≤ 1200 / latLen x ^ 2 := by
    rw [div_le_div_iff₀ hy2 hx2]
    linarith
  have e1 : latLog (x + e) - latLog x -
        (2 * Real.pi)⁻¹ * (Real.log (latLen (x + e)) - Real.log (latLen x)) =
      (latLog (x + e) - ((2 * Real.pi)⁻¹ * Real.log (latLen (x + e)) + c)) -
        (latLog x - ((2 * Real.pi)⁻¹ * Real.log (latLen x) + c)) := by ring
  have e2 : 1500 / latLen x ^ 2 = 1200 / latLen x ^ 2 + 300 / latLen x ^ 2 := by ring
  rw [e1, e2]
  exact (abs_sub _ _).trans (add_le_add (hA.trans hA') hB)

/-! ### The cutoff bound on the torus -/

/-- Summation by parts along one step `v`. -/
private lemma kernel_sum_step {N : ℕ} [NeZero N] (f g : Site N → ℝ) (v : Site N) :
    ∑ x, (g (x + v) - g x) * (f (x + v) - f x) =
      ∑ x, g x * (2 * f x - f (x + v) - f (x - v)) := by
  have shift : ∀ F : Site N → ℝ, ∑ x, F (x + v) = ∑ x, F x :=
    fun F => Equiv.sum_comp (Equiv.addRight v) F
  have h1 : ∑ x, g (x + v) * f (x + v) = ∑ x, g x * f x := shift fun x => g x * f x
  have h2 : ∑ x, g (x + v) * f x = ∑ x, g x * f (x - v) := by
    have h := shift fun x => g x * f (x - v)
    simpa only [add_sub_cancel_right] using h
  have e1 : ∀ x, (g (x + v) - g x) * (f (x + v) - f x) =
      (g (x + v) * f (x + v) - g (x + v) * f x) + (g x * f x - g x * f (x + v)) :=
    fun x => by ring
  have e2 : ∀ x, g x * (2 * f x - f (x + v) - f (x - v)) =
      (g x * f x - g x * f (x - v)) + (g x * f x - g x * f (x + v)) := fun x => by ring
  simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2]

/-- The inequality on one bond, with values `a`, `b` and cutoffs `p`, `q` at its ends. -/
private lemma kernel_bond (p q a b : ℝ) :
    (p ^ 2 + q ^ 2) * (b - a) ^ 2 ≤
      4 * ((q ^ 2 * b - p ^ 2 * a) * (b - a)) + 4 * ((q - p) ^ 2 * (a ^ 2 + b ^ 2)) := by
  nlinarith [sq_nonneg ((p + q) * (b - a) + 2 * ((q - p) * (a + b))),
    sq_nonneg ((q - p) * (b - a))]

/-- The harmonic cutoff bound: where the cutoff `χ` is not zero the function is harmonic. -/
theorem harmonic_cutoff {N : ℕ} [NeZero N] {f χ : Site N → ℝ}
    (hf : ∀ x, χ x ≠ 0 → latLap 1 f x = 0) :
    ∑ x, ((χ x ^ 2 + χ (x + (1, 0)) ^ 2) * (f (x + (1, 0)) - f x) ^ 2 +
        (χ x ^ 2 + χ (x + (0, 1)) ^ 2) * (f (x + (0, 1)) - f x) ^ 2) ≤
      4 * ∑ x, ((χ (x + (1, 0)) - χ x) ^ 2 * (f x ^ 2 + f (x + (1, 0)) ^ 2) +
        (χ (x + (0, 1)) - χ x) ^ 2 * (f x ^ 2 + f (x + (0, 1)) ^ 2)) := by
  set g : Site N → ℝ := fun x => χ x ^ 2 * f x with hg
  have hzero : ∀ x, g x * (2 * f x - f (x + (1, 0)) - f (x - (1, 0))) +
      g x * (2 * f x - f (x + (0, 1)) - f (x - (0, 1))) = 0 := by
    intro x
    by_cases hx : χ x = 0
    · simp [hg, hx]
    · have h := hf x hx
      simp only [latLap, one_pow, inv_one, one_mul] at h
      linear_combination g x * h
  have hsum : ∑ x, ((g (x + (1, 0)) - g x) * (f (x + (1, 0)) - f x) +
      (g (x + (0, 1)) - g x) * (f (x + (0, 1)) - f x)) = 0 := by
    rw [Finset.sum_add_distrib, kernel_sum_step, kernel_sum_step, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun x _ => hzero x
  have hbond : ∀ x, (χ x ^ 2 + χ (x + (1, 0)) ^ 2) * (f (x + (1, 0)) - f x) ^ 2 +
        (χ x ^ 2 + χ (x + (0, 1)) ^ 2) * (f (x + (0, 1)) - f x) ^ 2 ≤
      4 * ((g (x + (1, 0)) - g x) * (f (x + (1, 0)) - f x) +
          (g (x + (0, 1)) - g x) * (f (x + (0, 1)) - f x)) +
        4 * ((χ (x + (1, 0)) - χ x) ^ 2 * (f x ^ 2 + f (x + (1, 0)) ^ 2) +
          (χ (x + (0, 1)) - χ x) ^ 2 * (f x ^ 2 + f (x + (0, 1)) ^ 2)) := by
    intro x
    have h1 := kernel_bond (χ x) (χ (x + (1, 0))) (f x) (f (x + (1, 0)))
    have h2 := kernel_bond (χ x) (χ (x + (0, 1))) (f x) (f (x + (0, 1)))
    simp only [hg]
    linarith
  refine (Finset.sum_le_sum fun x _ => hbond x).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_zero, zero_add]

end AndersonEdge.Readings
