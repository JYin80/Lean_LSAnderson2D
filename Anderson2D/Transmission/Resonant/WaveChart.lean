module

public import Anderson2D.MainDefs
public import Anderson2D.Transmission.Params
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The holomorphic chart of the energy curve, §37.5.3

Near `s₀ = σk_e`, the curve `2cos k₁ + 2cos k₂ = e` is the graph of a holomorphic function on a
strip, real with `sin K ≥ c` on the real interval.
-/

@[expose] public section

open Matrix Filter MeasureTheory

noncomputable section

namespace Anderson2D.Transmission.Resonant

open Complex in
/-- The argument `f(s) = (e − 2 cos s)/2` of the arccosine in the chart of §37.5.3 [step:W3]:
`k₁ = arccos f(k₂)` on the curve `2 cos k₁ + 2 cos k₂ = e`. -/
def waveChart_arg (e : ℝ) (s : ℂ) : ℂ := ((e : ℂ) - 2 * cos s) / 2

/-- The principal square root `(1 − f(s)²)^{1/2}` of §37.5.3 [step:W3], with `f` given by
`waveChart_arg`; on the chart it equals `sin K(s)`. -/
def waveChart_root (e : ℝ) (s : ℂ) : ℂ := (1 - waveChart_arg e s ^ 2) ^ (1 / 2 : ℂ)

open Complex in
/-- The chart `K(s) = −i log(f(s) + i (1 − f(s)²)^{1/2})` of §37.5.3 [step:W3], a holomorphic
branch of `arccos f(s)` with `f` given by `waveChart_arg`. -/
def waveChart_fun (e : ℝ) (s : ℂ) : ℂ := -I * log (waveChart_arg e s + I * waveChart_root e s)

open Complex

private theorem wave_root_sq (e : ℝ) (s : ℂ) :
    waveChart_root e s ^ 2 = 1 - waveChart_arg e s ^ 2 := by
  have h : (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ := by norm_num
  rw [waveChart_root, h, Complex.cpow_nat_inv_pow _ two_ne_zero]

private theorem wave_arg_hasDerivAt (e : ℝ) (s : ℂ) :
    HasDerivAt (waveChart_arg e) (sin s) s := by
  have h := (((hasDerivAt_cos s).const_mul 2).const_sub (e : ℂ)).div_const 2
  exact h.congr_deriv (by ring)

private theorem wave_root_ne_zero (e : ℝ) (s : ℂ)
    (h1 : 1 - waveChart_arg e s ^ 2 ∈ slitPlane) : waveChart_root e s ≠ 0 := by
  intro h
  have := wave_root_sq e s
  rw [h] at this
  exact slitPlane_ne_zero h1 (by simpa using this.symm)

private theorem wave_root_hasDerivAt (e : ℝ) (s : ℂ)
    (h1 : 1 - waveChart_arg e s ^ 2 ∈ slitPlane) :
    HasDerivAt (waveChart_root e) (-(waveChart_arg e s * sin s) / waveChart_root e s) s := by
  have hQ := wave_root_ne_zero e s h1
  have hd : HasDerivAt (fun z => 1 - waveChart_arg e z ^ 2)
      (-((2 : ℕ) * waveChart_arg e s ^ (2 - 1) * sin s)) s :=
    ((wave_arg_hasDerivAt e s).pow 2).const_sub 1
  have h2 := hd.cpow_const (c := (1 / 2 : ℂ)) h1
  have hc : (1 - waveChart_arg e s ^ 2) ^ ((1 / 2 : ℂ) - 1) = (waveChart_root e s)⁻¹ := by
    rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num, Complex.cpow_neg]
    rfl
  rw [hc] at h2
  refine h2.congr_deriv ?_
  field_simp
  push_cast
  ring

private theorem wave_fun_hasDerivAt (e : ℝ) (s : ℂ)
    (h1 : 1 - waveChart_arg e s ^ 2 ∈ slitPlane)
    (hW : waveChart_arg e s + I * waveChart_root e s ∈ slitPlane) :
    HasDerivAt (waveChart_fun e) (-sin s / waveChart_root e s) s := by
  have hQ := wave_root_ne_zero e s h1
  have hW0 := slitPlane_ne_zero hW
  have h := (((wave_arg_hasDerivAt e s).add
    ((wave_root_hasDerivAt e s h1).const_mul I)).clog hW).const_mul (-I)
  refine h.congr_deriv ?_
  simp only [Pi.add_apply]
  field_simp
  linear_combination (sin s * waveChart_arg e s) * I_sq

private theorem wave_deriv_hasDerivAt (e : ℝ) (s : ℂ)
    (h1 : 1 - waveChart_arg e s ^ 2 ∈ slitPlane) :
    HasDerivAt (fun z => -sin z / waveChart_root e z)
      (-cos s / waveChart_root e s - sin s ^ 2 * waveChart_arg e s / waveChart_root e s ^ 3) s := by
  have hQ := wave_root_ne_zero e s h1
  have h := (hasDerivAt_sin s).neg.div (wave_root_hasDerivAt e s h1) hQ
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  field_simp

/-- The identity `W (2f − W) = 1` for `W = f + i Q`, `f`, `Q` as in `waveChart_arg`,
`waveChart_root`; so `W ≠ 0` and `W⁻¹ = f − i Q`. -/
private theorem wave_W_mul (e : ℝ) (s : ℂ) :
    (waveChart_arg e s + I * waveChart_root e s) *
      (2 * waveChart_arg e s - (waveChart_arg e s + I * waveChart_root e s)) = 1 := by
  have h := wave_root_sq e s
  linear_combination h - waveChart_root e s ^ 2 * I_sq

private theorem wave_W_slit (e : ℝ) (s : ℂ) (hf : -1 < (waveChart_arg e s).re) :
    waveChart_arg e s + I * waveChart_root e s ∈ slitPlane := by
  set W := waveChart_arg e s + I * waveChart_root e s with hWdef
  set f := waveChart_arg e s
  rw [mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨hre, him⟩ := hcon
  have hm := wave_W_mul e s
  rw [← hWdef] at hm
  have hre' := congrArg Complex.re hm
  have hW : W = (W.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [hW] at hre'
  simp only [mul_re, ofReal_re, ofReal_im, sub_re, sub_im, mul_im, re_ofNat, im_ofNat,
    one_re] at hre'
  have hr0 : W.re ≠ 0 := by
    intro h0
    rw [h0] at hre'
    simp at hre'
  have hr : W.re < 0 := lt_of_le_of_ne hre hr0
  nlinarith [sq_nonneg (W.re + 1)]

/-- Increments of `cos` and `sin` at a real base point `a`: both are at most `2‖d‖` for
`‖d‖ ≤ 1`. -/
private theorem wave_trig_diff (a : ℝ) (d : ℂ) (hd : ‖d‖ ≤ 1) :
    ‖cos (a + d) - cos a‖ ≤ 2 * ‖d‖ ∧ ‖sin (a + d) - sin a‖ ≤ 2 * ‖d‖ := by
  have hu : ‖exp ((a : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I a
  have hv : ‖exp (-(a : ℂ) * I)‖ = 1 := by
    rw [show -(a : ℂ) = ((-a : ℝ) : ℂ) by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  have hp : ‖exp (d * I) - 1‖ ≤ 2 * ‖d‖ := by
    have := norm_exp_sub_one_le (x := d * I) (by simpa using hd)
    simpa using this
  have hq : ‖exp (-d * I) - 1‖ ≤ 2 * ‖d‖ := by
    have := norm_exp_sub_one_le (x := -d * I) (by simpa using hd)
    simpa using this
  have e1 : exp (((a : ℂ) + d) * I) =
      exp ((a : ℂ) * I) * (exp (d * I) - 1) + exp ((a : ℂ) * I) := by
    rw [add_mul, exp_add]; ring
  have e2 : exp (-((a : ℂ) + d) * I) =
      exp (-(a : ℂ) * I) * (exp (-d * I) - 1) + exp (-(a : ℂ) * I) := by
    rw [show -((a : ℂ) + d) * I = -(a : ℂ) * I + -d * I by ring, exp_add]; ring
  have hc : cos ((a : ℂ) + d) - cos a =
      (exp ((a : ℂ) * I) * (exp (d * I) - 1) + exp (-(a : ℂ) * I) * (exp (-d * I) - 1)) / 2 := by
    have h1 := two_cos ((a : ℂ) + d)
    have h2 := two_cos (a : ℂ)
    rw [e1, e2] at h1
    linear_combination h1 / 2 - h2 / 2
  have hs : sin ((a : ℂ) + d) - sin a =
      (exp (-(a : ℂ) * I) * (exp (-d * I) - 1) - exp ((a : ℂ) * I) * (exp (d * I) - 1)) * I /
        2 := by
    have h1 := two_sin ((a : ℂ) + d)
    have h2 := two_sin (a : ℂ)
    rw [e1, e2] at h1
    linear_combination h1 / 2 - h2 / 2
  constructor
  · rw [hc, norm_div, Complex.norm_two]
    calc ‖exp ((a : ℂ) * I) * (exp (d * I) - 1) + exp (-(a : ℂ) * I) * (exp (-d * I) - 1)‖ / 2
        ≤ (‖exp ((a : ℂ) * I) * (exp (d * I) - 1)‖ +
            ‖exp (-(a : ℂ) * I) * (exp (-d * I) - 1)‖) / 2 := by
          gcongr; exact norm_add_le _ _
      _ ≤ 2 * ‖d‖ := by
          rw [norm_mul, norm_mul, hu, hv]; linarith
  · rw [hs, norm_div, norm_mul, Complex.norm_two, norm_I, mul_one]
    calc ‖exp (-(a : ℂ) * I) * (exp (-d * I) - 1) - exp ((a : ℂ) * I) * (exp (d * I) - 1)‖ / 2
        ≤ (‖exp (-(a : ℂ) * I) * (exp (-d * I) - 1)‖ +
            ‖exp ((a : ℂ) * I) * (exp (d * I) - 1)‖) / 2 := by
          gcongr; exact norm_sub_le _ _
      _ ≤ 2 * ‖d‖ := by
          rw [norm_mul, norm_mul, hu, hv]; linarith

private theorem wave_point (e δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (he : |e / 4| ≤ 1 - δ / 4)
    (s : ℂ) (hs : ‖waveChart_arg e s - ((e / 4 : ℝ) : ℂ)‖ ≤ δ / 32) :
    1 - waveChart_arg e s ^ 2 ∈ slitPlane ∧ waveChart_arg e s + I * waveChart_root e s ∈ slitPlane ∧
      δ / 8 ≤ (1 - waveChart_arg e s ^ 2).re ∧ δ / 8 ≤ ‖waveChart_root e s‖ ∧
      ‖waveChart_arg e s‖ ≤ 2 := by
  have hre : |(waveChart_arg e s).re - e / 4| ≤ δ / 32 := by
    have := Complex.abs_re_le_norm (waveChart_arg e s - ((e / 4 : ℝ) : ℂ))
    simp only [sub_re, ofReal_re] at this
    linarith
  have hfre : |(waveChart_arg e s).re| ≤ 1 - 7 * δ / 32 := by
    rw [abs_le] at hre he ⊢
    constructor <;> linarith
  have hRe : δ / 8 ≤ (1 - waveChart_arg e s ^ 2).re := by
    have h : (1 - waveChart_arg e s ^ 2).re =
        1 - ((waveChart_arg e s).re ^ 2 - (waveChart_arg e s).im ^ 2) := by
      simp [sq]
    rw [h]
    have h0 := abs_nonneg (waveChart_arg e s).re
    have h2 := sq_abs (waveChart_arg e s).re
    nlinarith [sq_nonneg (waveChart_arg e s).im]
  have h1 : 1 - waveChart_arg e s ^ 2 ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by linarith))
  have hW : waveChart_arg e s + I * waveChart_root e s ∈ slitPlane := by
    apply wave_W_slit
    rw [abs_le] at hfre
    linarith
  have hQ : δ / 8 ≤ ‖waveChart_root e s‖ := by
    have hsq : ‖waveChart_root e s‖ ^ 2 = ‖1 - waveChart_arg e s ^ 2‖ := by
      rw [← norm_pow, wave_root_sq]
    have h3 : (1 - waveChart_arg e s ^ 2).re ≤ ‖1 - waveChart_arg e s ^ 2‖ := Complex.re_le_norm _
    have h4 := norm_nonneg (waveChart_root e s)
    by_contra hcon
    push Not at hcon
    nlinarith
  have hf : ‖waveChart_arg e s‖ ≤ 2 := by
    have h5 := norm_sub_norm_le (waveChart_arg e s) ((e / 4 : ℝ) : ℂ)
    have h6 : ‖((e / 4 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
    linarith
  exact ⟨h1, hW, hRe, hQ, hf⟩

private theorem wave_fun_cos (e : ℝ) (s : ℂ)
    (hW : waveChart_arg e s + I * waveChart_root e s ≠ 0) :
    2 * cos (waveChart_fun e s) + 2 * cos s = e := by
  have hinv : (waveChart_arg e s + I * waveChart_root e s)⁻¹ =
      2 * waveChart_arg e s - (waveChart_arg e s + I * waveChart_root e s) :=
    inv_eq_of_mul_eq_one_right (wave_W_mul e s)
  have h1 : waveChart_fun e s * I = log (waveChart_arg e s + I * waveChart_root e s) := by
    unfold waveChart_fun
    linear_combination (-log (waveChart_arg e s + I * waveChart_root e s)) * I_sq
  have h2 : -waveChart_fun e s * I = -log (waveChart_arg e s + I * waveChart_root e s) := by
    rw [neg_mul, h1]
  rw [two_cos, h1, h2, exp_neg, exp_log hW, hinv]
  unfold waveChart_arg
  ring

private theorem wave_arg_real (e t : ℝ) :
    waveChart_arg e t = (((e - 2 * Real.cos t) / 2 : ℝ) : ℂ) := by
  unfold waveChart_arg
  push_cast
  ring

private theorem wave_real (e t : ℝ) (ht : 0 < 1 - ((e - 2 * Real.cos t) / 2) ^ 2) :
    waveChart_arg e t = (((e - 2 * Real.cos t) / 2 : ℝ) : ℂ) ∧
      waveChart_root e t = ((√(1 - ((e - 2 * Real.cos t) / 2) ^ 2) : ℝ) : ℂ) ∧
      waveChart_fun e t = ((Real.arccos ((e - 2 * Real.cos t) / 2) : ℝ) : ℂ) := by
  set x := (e - 2 * Real.cos t) / 2 with hx
  have hf : waveChart_arg e t = (x : ℂ) := by
    unfold waveChart_arg
    rw [hx]
    push_cast
    ring
  have hQ : waveChart_root e t = ((√(1 - x ^ 2) : ℝ) : ℂ) := by
    rw [waveChart_root, hf, Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]
    push_cast
    ring_nf
  refine ⟨hf, hQ, ?_⟩
  set r := √(1 - x ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - x ^ 2 := Real.sq_sqrt ht.le
  have hn : ‖(x : ℂ) + I * (r : ℂ)‖ = 1 := by
    rw [mul_comm, Complex.norm_add_mul_I, hr2]
    simp
  have hne : (x : ℂ) + I * (r : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  have harg : ((x : ℂ) + I * (r : ℂ)).arg = Real.arccos x := by
    rw [Complex.arg_of_im_nonneg_of_ne_zero (by simpa using hr0) hne, hn]
    simp
  unfold waveChart_fun
  rw [hf, hQ]
  apply Complex.ext
  · simp [log_im, harg]
  · simp [log_re, hn]

/-- The holomorphic chart of §37.5.3: near `s₀ = σ k_e`, `k_e = arccos(e/4)`, the curve
`2 cos k₁ + 2 cos k₂ = e` is `k₁ = K(k₂)` on a strip, with `K(s₀) = k_e`, `K'(s₀) = -σ`,
bounded first and second derivatives, and `K` real with `sin K ≥ c` on the real interval. -/
theorem wave_chart (κ' : ℝ) (hκ' : 0 < κ') :
    ∃ h v₀ c C : ℝ, 0 < h ∧ 0 < v₀ ∧ 0 < c ∧ ∀ e : ℝ, |e| ≤ 4 - κ' → ∀ σ : ℝ,
      (σ = 1 ∨ σ = -1) → ∃ K : ℂ → ℂ,
        DifferentiableOn ℂ K
          {s : ℂ | |s.re - σ * Real.arccos (e / 4)| < h + v₀ ∧ |s.im| < v₀} ∧
        (∀ s : ℂ, |s.re - σ * Real.arccos (e / 4)| < h + v₀ → |s.im| < v₀ →
          2 * Complex.cos (K s) + 2 * Complex.cos s = e ∧ ‖deriv K s‖ ≤ C ∧
          ‖deriv (deriv K) s‖ ≤ C) ∧
        K (σ * Real.arccos (e / 4) : ℝ) = (Real.arccos (e / 4) : ℝ) ∧
        deriv K (σ * Real.arccos (e / 4) : ℝ) = -σ ∧
        ∀ t : ℝ, |t - σ * Real.arccos (e / 4)| ≤ h →
          (K t).im = 0 ∧ c ≤ Real.sin (K t).re := by
  set δ := min κ' 1 with hδ
  have hδ0 : 0 < δ := lt_min hκ' one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδκ : δ ≤ κ' := min_le_left _ _
  refine ⟨δ / 256, δ / 256, δ / 8, 2 / (δ / 8) + 2 ^ 2 * 2 / (δ / 8) ^ 3, by positivity,
    by positivity, by positivity, ?_⟩
  intro e he σ hσ
  have he4 : |e / 4| ≤ 1 - δ / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have he4' : -1 ≤ e / 4 ∧ e / 4 ≤ 1 := by
    rw [abs_le] at he4
    constructor <;> linarith
  have hcos0 : Real.cos (σ * Real.arccos (e / 4)) = e / 4 := by
    rcases hσ with rfl | rfl <;> simp [Real.cos_arccos he4'.1 he4'.2]
  have hsin0 : Real.sin (σ * Real.arccos (e / 4)) = σ * √(1 - (e / 4) ^ 2) := by
    rcases hσ with rfl | rfl <;> simp [Real.sin_arccos]
  have hS : ∀ s : ℂ, |s.re - σ * Real.arccos (e / 4)| < δ / 256 + δ / 256 →
      |s.im| < δ / 256 →
      1 - waveChart_arg e s ^ 2 ∈ slitPlane ∧
        waveChart_arg e s + I * waveChart_root e s ∈ slitPlane ∧
        δ / 8 ≤ (1 - waveChart_arg e s ^ 2).re ∧ δ / 8 ≤ ‖waveChart_root e s‖ ∧
        ‖waveChart_arg e s‖ ≤ 2 ∧ ‖sin s‖ ≤ 2 ∧ ‖cos s‖ ≤ 2 := by
    intro s h1 h2
    set a := σ * Real.arccos (e / 4) with ha
    have hd : ‖s - (a : ℂ)‖ ≤ 3 * δ / 256 := by
      have := Complex.norm_le_abs_re_add_abs_im (s - (a : ℂ))
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at this
      linarith
    have hd1 : ‖s - (a : ℂ)‖ ≤ 1 := by linarith
    obtain ⟨hc, hsn⟩ := wave_trig_diff a (s - (a : ℂ)) hd1
    rw [add_sub_cancel] at hc hsn
    have hf : waveChart_arg e s - ((e / 4 : ℝ) : ℂ) = -(cos s - cos (a : ℂ)) := by
      rw [← Complex.ofReal_cos, hcos0]
      unfold waveChart_arg
      push_cast
      ring
    have hfs : ‖waveChart_arg e s - ((e / 4 : ℝ) : ℂ)‖ ≤ δ / 32 := by
      rw [hf, norm_neg]
      linarith
    obtain ⟨p1, p2, p3, p4, p5⟩ := wave_point e δ hδ0 hδ1 he4 s hfs
    have hsa : ‖sin (a : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    have hca : ‖cos (a : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    have q1 := norm_sub_norm_le (sin s) (sin (a : ℂ))
    have q2 := norm_sub_norm_le (cos s) (cos (a : ℂ))
    exact ⟨p1, p2, p3, p4, p5, by linarith, by linarith⟩
  have hopen : IsOpen {s : ℂ | |s.re - σ * Real.arccos (e / 4)| < δ / 256 + δ / 256 ∧
      |s.im| < δ / 256} :=
    IsOpen.and (isOpen_lt (by fun_prop) continuous_const)
      (isOpen_lt (by fun_prop) continuous_const)
  have hE : 0 < 1 - (e / 4) ^ 2 := by
    have := sq_abs (e / 4)
    have h0 := abs_nonneg (e / 4)
    nlinarith
  have hreal0 : (e - 2 * Real.cos (σ * Real.arccos (e / 4))) / 2 = e / 4 := by
    rw [hcos0]; ring
  refine ⟨waveChart_fun e, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨p1, p2, -⟩ := hS s hs.1 hs.2
    exact (wave_fun_hasDerivAt e s p1 p2).differentiableAt.differentiableWithinAt
  · intro s h1 h2
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hS s h1 h2
    have hQ0 : 0 < ‖waveChart_root e s‖ := lt_of_lt_of_le (by positivity) p4
    refine ⟨wave_fun_cos e s (slitPlane_ne_zero p2), ?_, ?_⟩
    · rw [(wave_fun_hasDerivAt e s p1 p2).deriv, norm_div, norm_neg]
      have : ‖sin s‖ / ‖waveChart_root e s‖ ≤ 2 / (δ / 8) := by gcongr
      have : 0 ≤ 2 ^ 2 * 2 / (δ / 8) ^ 3 := by positivity
      linarith
    · have hev : deriv (waveChart_fun e) =ᶠ[nhds s] fun z => -sin z / waveChart_root e z := by
        filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with z hz
        obtain ⟨q1, q2, -⟩ := hS z hz.1 hz.2
        exact (wave_fun_hasDerivAt e z q1 q2).deriv
      rw [hev.deriv_eq, (wave_deriv_hasDerivAt e s p1).deriv]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_div, norm_neg, norm_mul, norm_pow, norm_pow]
      gcongr
  · obtain ⟨-, -, hK⟩ := wave_real e (σ * Real.arccos (e / 4)) (by rw [hreal0]; exact hE)
    rw [hK, hreal0]
  · have h0 := hS ((σ * Real.arccos (e / 4) : ℝ) : ℂ)
      (by rw [ofReal_re, sub_self, abs_zero]; positivity)
      (by rw [ofReal_im, abs_zero]; positivity)
    obtain ⟨p1, p2, -⟩ := h0
    obtain ⟨-, hQ, -⟩ := wave_real e (σ * Real.arccos (e / 4)) (by rw [hreal0]; exact hE)
    rw [(wave_fun_hasDerivAt e _ p1 p2).deriv, hQ, hreal0, ← Complex.ofReal_sin, hsin0]
    have hne : (√(1 - (e / 4) ^ 2) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact (Real.sqrt_pos.2 hE).ne'
    rw [Complex.ofReal_mul, neg_div, mul_div_assoc, div_self hne, mul_one]
  · intro t ht
    have ht' : |((t : ℂ)).re - σ * Real.arccos (e / 4)| < δ / 256 + δ / 256 := by
      simp only [ofReal_re]
      linarith
    obtain ⟨-, -, p3, -⟩ := hS t ht' (by rw [ofReal_im, abs_zero]; positivity)
    rw [wave_arg_real, ← ofReal_pow, ← ofReal_one, ← ofReal_sub, ofReal_re] at p3
    have hpos : 0 < 1 - ((e - 2 * Real.cos t) / 2) ^ 2 := lt_of_lt_of_le (by positivity) p3
    obtain ⟨-, -, hK⟩ := wave_real e t hpos
    rw [hK, ofReal_im, ofReal_re, Real.sin_arccos]
    refine ⟨rfl, ?_⟩
    rw [Real.le_sqrt (by positivity)]
    · nlinarith
    · exact hpos.le

end Anderson2D.Transmission.Resonant
