module

public import AndersonEdge.Warm.FreeSymbol
public import AndersonEdge.Warm.FreePassive

/-!
# The initial fourth moment and the record of the free data (§17.2)

The plane kernel near the band edge is written as an integral over one momentum, with the other
momentum integrated out. It is bounded by the second-derivative test on dyadic distances from the
turning point. The fourth power of the kernel is then summed over the periodic square, and the
free data of §17.2 are collected with one pair of constants.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

/-! ### The two square roots along one momentum -/

/-- `q(p) = 2 − 2 cos p − ζ`: at `ζ = 4 − z` one has `e(p, p') − z = 2 cos p' − (q(p) + 2)`. -/
def freeFourth_q (ζ : ℂ) (p : ℝ) : ℂ := ((2 - 2 * Real.cos p : ℝ) : ℂ) - ζ

/-- The principal square root of `q(p)`. -/
def freeFourth_s (ζ : ℂ) (p : ℝ) : ℂ := freeFourth_q ζ p ^ (((2 : ℕ) : ℂ)⁻¹)

/-- The principal square root of `q(p) + 4`. -/
def freeFourth_t (ζ : ℂ) (p : ℝ) : ℂ := (freeFourth_q ζ p + 4) ^ (((2 : ℕ) : ℂ)⁻¹)

/-- The root `λ(p)` of `λ + λ⁻¹ = q(p) + 2` inside the unit disk. -/
def freeFourth_lam (ζ : ℂ) (p : ℝ) : ℂ := ((freeFourth_t ζ p - freeFourth_s ζ p) / 2) ^ 2

/-- The integrand `λ^n / (√q √(q + 4))` of the plane kernel along one momentum. -/
def freeFourth_amp (ζ : ℂ) (n : ℕ) (p : ℝ) : ℂ :=
  freeFourth_lam ζ p ^ n / (freeFourth_s ζ p * freeFourth_t ζ p)

private lemma freeFourth_sqrt {q : ℂ} (hq : 0 < q.im) :
    (q ^ (((2 : ℕ) : ℂ)⁻¹)) ^ 2 = q ∧ 0 < (q ^ (((2 : ℕ) : ℂ)⁻¹)).re ∧
      0 < (q ^ (((2 : ℕ) : ℂ)⁻¹)).im := by
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq
  have harg0 : 0 < q.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hq.le) (fun h => by
    have := (Complex.arg_eq_zero_iff.1 h.symm).2
    linarith)
  have hargπ : q.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr hq.ne')
  have him : (Complex.log q * ((2 : ℕ) : ℂ)⁻¹).im = q.arg / 2 := by
    rw [show ((2 : ℕ) : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.im_mul_ofReal,
      Complex.log_im, div_eq_mul_inv]
  refine ⟨Complex.cpow_nat_inv_pow q two_ne_zero, ?_, ?_⟩
  · rw [Complex.cpow_def_of_ne_zero hq0, Complex.exp_re, him]
    exact mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
  · rw [Complex.cpow_def_of_ne_zero hq0, Complex.exp_im, him]
    exact mul_pos (Real.exp_pos _)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))

private lemma freeFourth_q_re (ζ : ℂ) (p : ℝ) :
    (freeFourth_q ζ p).re = 2 - 2 * Real.cos p - ζ.re := by
  rw [freeFourth_q, Complex.sub_re, Complex.ofReal_re]

private lemma freeFourth_q_im (ζ : ℂ) (p : ℝ) : (freeFourth_q ζ p).im = -ζ.im := by
  rw [freeFourth_q, Complex.sub_im, Complex.ofReal_im, zero_sub]

private lemma freeFourth_facts {ζ : ℂ} (hζ : ζ.im < 0) (p : ℝ) :
    freeFourth_s ζ p ^ 2 = freeFourth_q ζ p ∧ freeFourth_t ζ p ^ 2 = freeFourth_q ζ p + 4 ∧
      0 < (freeFourth_s ζ p).re ∧ 0 < (freeFourth_s ζ p).im ∧
      0 < (freeFourth_t ζ p).re ∧ 0 < (freeFourth_t ζ p).im := by
  have h1 : 0 < (freeFourth_q ζ p).im := by rw [freeFourth_q_im]; linarith
  have h2 : 0 < (freeFourth_q ζ p + 4).im := by
    have : (4 : ℂ).im = 0 := by norm_num
    rw [Complex.add_im, this, add_zero]
    exact h1
  obtain ⟨a1, a2, a3⟩ := freeFourth_sqrt h1
  obtain ⟨b1, b2, b3⟩ := freeFourth_sqrt h2
  exact ⟨a1, b1, a2, a3, b2, b3⟩

private lemma freeFourth_ne {ζ : ℂ} (hζ : ζ.im < 0) (p : ℝ) :
    freeFourth_s ζ p ≠ 0 ∧ freeFourth_t ζ p ≠ 0 ∧ freeFourth_q ζ p ≠ 0 := by
  obtain ⟨-, -, h1, -, h2, -⟩ := freeFourth_facts hζ p
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, Complex.zero_re] at h1; exact lt_irrefl 0 h1
  · rw [h, Complex.zero_re] at h2; exact lt_irrefl 0 h2
  · have := freeFourth_q_im ζ p
    rw [h, Complex.zero_im] at this
    linarith

private lemma freeFourth_half_mul {ζ : ℂ} (hζ : ζ.im < 0) (p : ℝ) :
    (freeFourth_t ζ p - freeFourth_s ζ p) / 2 *
      ((freeFourth_t ζ p + freeFourth_s ζ p) / 2) = 1 := by
  obtain ⟨h1, h2, -⟩ := freeFourth_facts hζ p
  linear_combination (1 / 4 : ℂ) * h2 - (1 / 4 : ℂ) * h1

private lemma freeFourth_lam_facts {ζ : ℂ} (hζ : ζ.im < 0) (p : ℝ) :
    freeFourth_lam ζ p ≠ 0 ∧
      freeFourth_lam ζ p + (freeFourth_lam ζ p)⁻¹ = freeFourth_q ζ p + 2 ∧
      (freeFourth_lam ζ p)⁻¹ - freeFourth_lam ζ p = freeFourth_s ζ p * freeFourth_t ζ p := by
  obtain ⟨h1, h2, -⟩ := freeFourth_facts hζ p
  have h := freeFourth_half_mul hζ p
  have hinv : (freeFourth_lam ζ p)⁻¹ = ((freeFourth_t ζ p + freeFourth_s ζ p) / 2) ^ 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [freeFourth_lam, ← mul_pow, h, one_pow]
  refine ⟨fun h0 => ?_, ?_, ?_⟩
  · rw [freeFourth_lam, sq_eq_zero_iff] at h0
    rw [h0, zero_mul] at h
    exact zero_ne_one h
  · rw [hinv, freeFourth_lam]
    linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
  · rw [hinv, freeFourth_lam]
    ring

private lemma freeFourth_norm_q {ζ : ℂ} (hζ1 : ‖ζ‖ ≤ 1) (p : ℝ) : ‖freeFourth_q ζ p‖ ≤ 5 := by
  have h1 : ‖((2 - 2 * Real.cos p : ℝ) : ℂ)‖ ≤ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Real.neg_one_le_cos p, Real.cos_le_one p]
  exact (norm_sub_le _ _).trans (by linarith)

private lemma freeFourth_norm_s {ζ : ℂ} (hζ : ζ.im < 0) (p : ℝ) :
    ‖freeFourth_s ζ p‖ = Real.sqrt ‖freeFourth_q ζ p‖ := by
  rw [← (freeFourth_facts hζ p).1, norm_pow, Real.sqrt_sq (norm_nonneg _)]

private lemma freeFourth_t_re {ζ : ℂ} (hζ : ζ.im < 0) (hζ1 : ‖ζ‖ ≤ 1) (p : ℝ) :
    17 / 10 ≤ (freeFourth_t ζ p).re := by
  obtain ⟨-, h2, -, -, h5, -⟩ := freeFourth_facts hζ p
  have h := congrArg Complex.re h2
  have h4 : (4 : ℂ).re = 4 := by norm_num
  rw [sq, Complex.mul_re, Complex.add_re, freeFourth_q_re, h4] at h
  have ha := (abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ1)).2
  have h3 : 3 ≤ (freeFourth_t ζ p).re ^ 2 := by
    nlinarith [sq_nonneg (freeFourth_t ζ p).im, Real.cos_le_one p]
  nlinarith

private lemma freeFourth_norm_t {ζ : ℂ} (hζ : ζ.im < 0) (hζ1 : ‖ζ‖ ≤ 1) (p : ℝ) :
    17 / 10 ≤ ‖freeFourth_t ζ p‖ :=
  (freeFourth_t_re hζ hζ1 p).trans (Complex.re_le_norm _)

/-- `‖λ‖ ≤ exp(−Re √q / 4)`. -/
private lemma freeFourth_norm_lam {ζ : ℂ} (hζ : ζ.im < 0) (hζ1 : ‖ζ‖ ≤ 1) (p : ℝ) :
    ‖freeFourth_lam ζ p‖ ≤ Real.exp (-((freeFourth_s ζ p).re / 4)) := by
  obtain ⟨h1, h2, h3, -, -, h6⟩ := freeFourth_facts hζ p
  have ht := freeFourth_t_re hζ hζ1 p
  have hmul := congrArg norm (freeFourth_half_mul hζ p)
  rw [norm_mul, norm_one] at hmul
  have hsum : 4 + 2 * (freeFourth_s ζ p).re ≤ ‖freeFourth_t ζ p + freeFourth_s ζ p‖ ^ 2 := by
    have e : ‖freeFourth_t ζ p + freeFourth_s ζ p‖ ^ 2 =
        ‖freeFourth_t ζ p‖ ^ 2 + ‖freeFourth_s ζ p‖ ^ 2 +
          2 * ((freeFourth_t ζ p).re * (freeFourth_s ζ p).re +
            (freeFourth_t ζ p).im * (freeFourth_s ζ p).im) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
      ring
    have e1 : ‖freeFourth_t ζ p‖ ^ 2 = ‖freeFourth_q ζ p + 4‖ := by rw [← norm_pow, h2]
    have e2 : ‖freeFourth_s ζ p‖ ^ 2 = ‖freeFourth_q ζ p‖ := by rw [← norm_pow, h1]
    have e3 : (4 : ℝ) ≤ ‖freeFourth_q ζ p + 4‖ + ‖freeFourth_q ζ p‖ := by
      have := norm_sub_le (freeFourth_q ζ p + 4) (freeFourth_q ζ p)
      rw [add_sub_cancel_left] at this
      have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
      linarith
    have e4 : (freeFourth_s ζ p).re ≤ (freeFourth_t ζ p).re * (freeFourth_s ζ p).re :=
      le_mul_of_one_le_left h3.le (by linarith)
    have e5 : 0 ≤ (freeFourth_t ζ p).im * (freeFourth_s ζ p).im :=
      mul_nonneg h6.le (freeFourth_facts hζ p).2.2.2.1.le
    rw [e, e1, e2]
    linarith
  have hx : (freeFourth_s ζ p).re ≤ 3 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [freeFourth_norm_s hζ]
    refine (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩)
    linarith [freeFourth_norm_q hζ1 p]
  obtain ⟨x, hxdef⟩ : ∃ x, x = (freeFourth_s ζ p).re := ⟨_, rfl⟩
  rw [← hxdef] at hx hsum ⊢
  have hx0 : 0 ≤ x := hxdef ▸ h3.le
  obtain ⟨a, ha⟩ : ∃ a, a = ‖(freeFourth_t ζ p - freeFourth_s ζ p) / 2‖ := ⟨_, rfl⟩
  have hb : ‖(freeFourth_t ζ p + freeFourth_s ζ p) / 2‖ =
      ‖freeFourth_t ζ p + freeFourth_s ζ p‖ / 2 := by
    rw [norm_div, Complex.norm_ofNat]
  rw [← ha, hb] at hmul
  have ha0 : 0 ≤ a := ha ▸ norm_nonneg _
  have hlam : ‖freeFourth_lam ζ p‖ = a ^ 2 := by rw [freeFourth_lam, norm_pow, ha]
  have h7 : a ^ 2 * (1 + x / 2) ≤ 1 := by
    have h8 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ a ^ 2 / 4 by positivity)
    have h9 : a ^ 2 / 4 * ‖freeFourth_t ζ p + freeFourth_s ζ p‖ ^ 2 = 1 := by
      have : a ^ 2 / 4 * ‖freeFourth_t ζ p + freeFourth_s ζ p‖ ^ 2 =
          (a * (‖freeFourth_t ζ p + freeFourth_s ζ p‖ / 2)) ^ 2 := by ring
      rw [this, hmul, one_pow]
    rw [h9] at h8
    linarith
  have h10 : Real.exp (x / 4) ≤ 1 + x / 2 := by
    have hy : |x / 4| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have h11 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hy)).2
    have h12 : (x / 4) ^ 2 ≤ x / 4 := by nlinarith
    linarith
  rw [hlam, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left h10 (sq_nonneg _)).trans h7

private lemma freeFourth_norm_lam_le_one {ζ : ℂ} (hζ : ζ.im < 0) (hζ1 : ‖ζ‖ ≤ 1) (p : ℝ) :
    ‖freeFourth_lam ζ p‖ ≤ 1 := by
  refine (freeFourth_norm_lam hζ hζ1 p).trans (Real.exp_le_one_iff.2 ?_)
  have := (freeFourth_facts hζ p).2.2.1
  linarith

/-! ### Derivatives along the momentum -/

private lemma freeFourth_hasDerivAt_root (ζ c : ℂ) (p : ℝ)
    (h : 0 < (freeFourth_q ζ p + c).im) :
    HasDerivAt (fun x : ℝ => (freeFourth_q ζ x + c) ^ (((2 : ℕ) : ℂ)⁻¹))
      ((Real.sin p : ℂ) / (freeFourth_q ζ p + c) ^ (((2 : ℕ) : ℂ)⁻¹)) p := by
  have e : ∀ x : ℝ, freeFourth_q ζ x + c = 2 - 2 * Complex.cos x - ζ + c := fun x => by
    rw [freeFourth_q]
    push_cast
    ring
  simp only [e] at h ⊢
  have hslit : (2 - 2 * Complex.cos p - ζ + c) ∈ Complex.slitPlane := Or.inr h.ne'
  have hQ : HasDerivAt (fun x : ℂ => 2 - 2 * Complex.cos x - ζ + c) (2 * Complex.sin p) p := by
    have h1 := ((((Complex.hasDerivAt_cos (p : ℂ)).const_mul (2 : ℂ)).const_sub
      (2 : ℂ)).sub_const ζ).add_const c
    exact h1.congr_deriv (by ring)
  refine ((hQ.cpow_const (c := ((2 : ℕ) : ℂ)⁻¹) hslit).comp_ofReal).congr_deriv ?_
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = 2 - 2 * Complex.cos p - ζ + c := ⟨_, rfl⟩
  rw [← hQdef] at h ⊢
  obtain ⟨h1, h2, -⟩ := freeFourth_sqrt h
  have hQ0 : Q ≠ 0 := fun h0 => by simp [h0] at h
  have hr0 : Q ^ (((2 : ℕ) : ℂ)⁻¹) ≠ 0 := fun h0 => by
    rw [h0, Complex.zero_re] at h2
    exact lt_irrefl 0 h2
  rw [Complex.cpow_sub _ _ hQ0, Complex.cpow_one, Complex.ofReal_sin]
  obtain ⟨r, hr⟩ : ∃ r, r = Q ^ (((2 : ℕ) : ℂ)⁻¹) := ⟨_, rfl⟩
  rw [← hr] at h1 hr0 ⊢
  rw [← h1]
  push_cast
  field_simp

private lemma freeFourth_hasDerivAt_s {ζ : ℂ} (hζ : ζ.im < 0) (p : ℝ) :
    HasDerivAt (freeFourth_s ζ) ((Real.sin p : ℂ) / freeFourth_s ζ p) p := by
  have h := freeFourth_hasDerivAt_root ζ 0 p (by rw [add_zero, freeFourth_q_im]; linarith)
  simp only [add_zero] at h
  exact h

private lemma freeFourth_hasDerivAt_t {ζ : ℂ} (hζ : ζ.im < 0) (p : ℝ) :
    HasDerivAt (freeFourth_t ζ) ((Real.sin p : ℂ) / freeFourth_t ζ p) p := by
  refine freeFourth_hasDerivAt_root ζ 4 p ?_
  have : (4 : ℂ).im = 0 := by norm_num
  rw [Complex.add_im, this, add_zero, freeFourth_q_im]
  linarith

private lemma freeFourth_continuous {ζ : ℂ} (hζ : ζ.im < 0) :
    Continuous (freeFourth_s ζ) ∧ Continuous (freeFourth_t ζ) ∧ Continuous (freeFourth_q ζ) := by
  refine ⟨continuous_iff_continuousAt.2 fun p => (freeFourth_hasDerivAt_s hζ p).continuousAt,
    continuous_iff_continuousAt.2 fun p => (freeFourth_hasDerivAt_t hζ p).continuousAt, ?_⟩
  unfold freeFourth_q
  fun_prop

private lemma freeFourth_continuous_amp {ζ : ℂ} (hζ : ζ.im < 0) (n : ℕ) :
    Continuous (freeFourth_amp ζ n) := by
  obtain ⟨hs, ht, -⟩ := freeFourth_continuous hζ
  unfold freeFourth_amp freeFourth_lam
  exact (((ht.sub hs).div_const 2).pow 2 |>.pow n).div (hs.mul ht)
    fun p => mul_ne_zero (freeFourth_ne hζ p).1 (freeFourth_ne hζ p).2.1

private lemma freeFourth_hasDerivAt_st {ζ : ℂ} (hζ : ζ.im < 0) (p : ℝ) :
    HasDerivAt (fun x => freeFourth_s ζ x * freeFourth_t ζ x)
      (2 * (Real.sin p : ℂ) * (freeFourth_q ζ p + 2) /
        (freeFourth_s ζ p * freeFourth_t ζ p)) p := by
  refine ((freeFourth_hasDerivAt_s hζ p).mul (freeFourth_hasDerivAt_t hζ p)).congr_deriv ?_
  obtain ⟨h1, h2, -⟩ := freeFourth_facts hζ p
  obtain ⟨hs, ht, -⟩ := freeFourth_ne hζ p
  field_simp
  linear_combination (Real.sin p : ℂ) * h1 + (Real.sin p : ℂ) * h2

/-- `log λ` along the momentum has derivative `−2 sin p / (√q √(q + 4))`. -/
private lemma freeFourth_hasDerivAt_log {ζ : ℂ} (hζ : ζ.im < 0) (p : ℝ) :
    HasDerivAt (fun x => 2 * Complex.log ((freeFourth_t ζ x - freeFourth_s ζ x) / 2))
      (-(2 * (Real.sin p : ℂ)) / (freeFourth_s ζ p * freeFourth_t ζ p)) p := by
  obtain ⟨-, -, hs1, -, ht1, -⟩ := freeFourth_facts hζ p
  obtain ⟨hs, ht, -⟩ := freeFourth_ne hζ p
  have h := freeFourth_half_mul hζ p
  have hne : (freeFourth_t ζ p + freeFourth_s ζ p) / 2 ≠ 0 := right_ne_zero_of_mul_eq_one h
  have hne' : (freeFourth_t ζ p - freeFourth_s ζ p) / 2 ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hslit : (freeFourth_t ζ p - freeFourth_s ζ p) / 2 ∈ Complex.slitPlane := by
    refine Or.inl ?_
    rw [eq_inv_of_mul_eq_one_left h, Complex.inv_re]
    refine div_pos ?_ (Complex.normSq_pos.2 hne)
    rw [Complex.div_ofNat_re, Complex.add_re]
    linarith
  refine (((((freeFourth_hasDerivAt_t hζ p).sub (freeFourth_hasDerivAt_s hζ p)).div_const
    2).clog_real hslit).const_mul (2 : ℂ)).congr_deriv ?_
  have hd : freeFourth_t ζ p - freeFourth_s ζ p ≠ 0 := fun h0 => hne' (by rw [h0, zero_div])
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- The second derivative of `log λ`, with `ζ(8 − 2ζ)` as its leading numerator. -/
private lemma freeFourth_hasDerivAt_log' {ζ : ℂ} (hζ : ζ.im < 0) (p : ℝ) :
    HasDerivAt (fun x => -(2 * (Real.sin x : ℂ)) / (freeFourth_s ζ x * freeFourth_t ζ x))
      ((8 * ζ - 2 * ζ ^ 2) / (freeFourth_s ζ p ^ 3 * freeFourth_t ζ p ^ 3) +
        (4 - ζ) * ((2 - 2 * Real.cos p : ℝ) : ℂ) /
          (freeFourth_s ζ p * freeFourth_t ζ p ^ 3)) p := by
  obtain ⟨h1, h2, -⟩ := freeFourth_facts hζ p
  obtain ⟨hs, ht, -⟩ := freeFourth_ne hζ p
  have hsin : HasDerivAt (fun x : ℝ => -(2 * (Real.sin x : ℂ))) (-(2 * (Real.cos p : ℂ))) p :=
    (((Real.hasDerivAt_sin p).ofReal_comp).const_mul (2 : ℂ)).neg
  refine (hsin.div (freeFourth_hasDerivAt_st hζ p) (mul_ne_zero hs ht)).congr_deriv ?_
  have hpyth : (Real.sin p : ℂ) ^ 2 = 1 - (Real.cos p : ℂ) ^ 2 := by
    have h := Real.sin_sq p
    exact_mod_cast h
  have hq : freeFourth_q ζ p = 2 - 2 * (Real.cos p : ℂ) - ζ := by
    rw [freeFourth_q]; push_cast; ring
  have hw : ((2 - 2 * Real.cos p : ℝ) : ℂ) = 2 - 2 * (Real.cos p : ℂ) := by push_cast; ring
  rw [hq] at h1 h2 ⊢
  rw [hw]
  obtain ⟨s, hsdef⟩ : ∃ s, s = freeFourth_s ζ p := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t, t = freeFourth_t ζ p := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (Real.cos p : ℂ) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (Real.sin p : ℂ) := ⟨_, rfl⟩
  rw [← hsdef] at h1 hs ⊢
  rw [← htdef] at h2 ht ⊢
  rw [← hc] at h1 h2 hpyth ⊢
  rw [← hσ] at hpyth ⊢
  field_simp
  linear_combination (-(2 * c * t ^ 2) - (4 - ζ) * (2 - 2 * c)) * h1 +
    (-(2 * c * (2 - 2 * c - ζ))) * h2 + (4 * (2 - 2 * c - ζ + 2)) * hpyth

/-! ### The turning point -/

private lemma freeFourth_turn {c : ℝ} (h0 : 0 ≤ c) (h4 : c ≤ 4) :
    2 - 2 * Real.cos (2 * Real.arcsin (Real.sqrt c / 2)) = c := by
  have h1 : Real.sqrt c / 2 ≤ 1 := by
    have : Real.sqrt c ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    linarith
  have h2 : Real.sin (Real.arcsin (Real.sqrt c / 2)) = Real.sqrt c / 2 :=
    Real.sin_arcsin (le_trans (by norm_num) (show (0 : ℝ) ≤ Real.sqrt c / 2 by positivity)) h1
  rw [Real.cos_two_mul', Real.cos_sq', h2, div_pow, Real.sq_sqrt h0]
  ring

private lemma freeFourth_turn_nonneg (c : ℝ) : 0 ≤ 2 * Real.arcsin (Real.sqrt c / 2) := by
  have : 0 ≤ Real.arcsin (Real.sqrt c / 2) := Real.arcsin_nonneg.2 (by positivity)
  linarith

private lemma freeFourth_turn_le {c : ℝ} (h : c ≤ 2) :
    2 * Real.arcsin (Real.sqrt c / 2) ≤ π / 2 := by
  have h1 : Real.sqrt c / 2 ≤ Real.sin (π / 4) := by
    rw [Real.sin_pi_div_four]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h) (by norm_num)
  have h2 := Real.monotone_arcsin h1
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h2
  linarith

private lemma freeFourth_turn_mono {c c' : ℝ} (h : c ≤ c') :
    2 * Real.arcsin (Real.sqrt c / 2) ≤ 2 * Real.arcsin (Real.sqrt c' / 2) :=
  mul_le_mul_of_nonneg_left (Real.monotone_arcsin
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h) (by norm_num))) (by norm_num)

private lemma freeFourth_turn_sin {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1 / 10) :
    98 / 100 * Real.sqrt c ≤ Real.sin (2 * Real.arcsin (Real.sqrt c / 2)) := by
  have h2 : Real.sqrt c / 2 ≤ 1 := by
    have : Real.sqrt c ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    linarith
  rw [Real.sin_two_mul, Real.cos_arcsin, Real.sin_arcsin
    (le_trans (by norm_num) (show (0 : ℝ) ≤ Real.sqrt c / 2 by positivity)) h2,
    div_pow, Real.sq_sqrt h0]
  have h3 : 98 / 100 ≤ Real.sqrt (1 - c / 2 ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg c)
  linarith

/-- On `[0, π]` the value `2 − 2 cos p` between two turning points lies between their levels. -/
private lemma freeFourth_between {c c' p : ℝ} (hc : 0 ≤ c) (hc' : c' ≤ 2) (hcc : c ≤ c')
    (h1 : 2 * Real.arcsin (Real.sqrt c / 2) ≤ p) (h2 : p ≤ 2 * Real.arcsin (Real.sqrt c' / 2)) :
    c ≤ 2 - 2 * Real.cos p ∧ 2 - 2 * Real.cos p ≤ c' := by
  have h0 := freeFourth_turn_nonneg c
  have h3 := freeFourth_turn_le hc'
  have hπ := Real.pi_pos
  have a1 := Real.cos_le_cos_of_nonneg_of_le_pi h0 (show p ≤ π by linarith) h1
  have a2 := Real.cos_le_cos_of_nonneg_of_le_pi (le_trans h0 h1)
    (show 2 * Real.arcsin (Real.sqrt c' / 2) ≤ π by linarith) h2
  have b1 := freeFourth_turn hc (by linarith)
  have b2 := freeFourth_turn (hc.trans hcc) (by linarith)
  constructor <;> linarith

/-! ### Comparison with a derivative, and the absolute integral -/

private lemma freeFourth_le_sub {φ F F' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc a b)) (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x)
    (hφ : Continuous φ) (h : ∀ x ∈ Set.Ioo a b, φ x ≤ F' x) :
    ∫ x in a..b, φ x ≤ F b - F a :=
  intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab hF
    (fun x hx => (hd x hx).hasDerivWithinAt) hφ.continuousOn.integrableOn_Icc h

private lemma freeFourth_inv_sqrt_le {c x : ℝ} (hc : 0 < c) (h : c ≤ x) :
    (Real.sqrt x)⁻¹ ≤ (Real.sqrt c)⁻¹ :=
  inv_anti₀ (Real.sqrt_pos.2 hc) (Real.sqrt_le_sqrt h)

private lemma freeFourth_continuous_inv {ζ : ℂ} (hζ : ζ.im < 0) :
    Continuous fun p => (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹ :=
  (freeFourth_continuous hζ).2.2.norm.sqrt.inv₀ fun p =>
    (Real.sqrt_pos.2 (norm_pos_iff.2 (freeFourth_ne hζ p).2.2)).ne'

private lemma freeFourth_norm_q_ge (ζ : ℂ) (p : ℝ) :
    |(2 - 2 * Real.cos p) - ‖ζ‖| ≤ ‖freeFourth_q ζ p‖ := by
  have h0 : 0 ≤ 2 - 2 * Real.cos p := by linarith [Real.cos_le_one p]
  have h := abs_norm_sub_norm_le ((2 - 2 * Real.cos p : ℝ) : ℂ) ζ
  rwa [Complex.norm_real, Real.norm_of_nonneg h0] at h

private lemma freeFourth_cos_sub {p r : ℝ} (hr0 : 0 ≤ r) (hp : p ≤ π / 2) (hrp : r ≤ p) :
    (p + r) * (p - r) / 3 ≤ (2 - 2 * Real.cos p) - (2 - 2 * Real.cos r) := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_d2
  have e : (2 - 2 * Real.cos p) - (2 - 2 * Real.cos r) =
      4 * (Real.sin ((p + r) / 2) * Real.sin ((p - r) / 2)) := by
    have h := Real.cos_sub_cos r p
    have h1 : Real.sin ((r - p) / 2) = -Real.sin ((p - r) / 2) := by
      rw [← Real.sin_neg]; congr 1; ring
    rw [h1, add_comm r p] at h
    linear_combination 2 * h
  have a1 := Real.mul_le_sin (x := (p + r) / 2) (by linarith) (by linarith)
  have a2 := Real.mul_le_sin (x := (p - r) / 2) (by linarith) (by linarith)
  have b1 : 0 ≤ 2 / π * ((p + r) / 2) := mul_nonneg (by positivity) (by linarith)
  have b2 : 0 ≤ 2 / π * ((p - r) / 2) := mul_nonneg (by positivity) (by linarith)
  have a3 := mul_le_mul a1 a2 b2 (b1.trans a1)
  have e2 : 2 / π * ((p + r) / 2) * (2 / π * ((p - r) / 2)) = (p + r) * (p - r) / π ^ 2 := by
    field_simp
  have a4 : (p + r) * (p - r) / 12 ≤ (p + r) * (p - r) / π ^ 2 :=
    div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith)) (by positivity)
      (by nlinarith)
  rw [e]
  linarith

private lemma freeFourth_trivial {ζ : ℂ} (hζ : ζ.im < 0) (hζ1 : ‖ζ‖ ≤ 1 / 100) :
    ∫ p in (0 : ℝ)..π, (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹ ≤ 9 * (1 + Real.log (1 / ‖ζ‖)) := by
  have hπ := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.2 fun h => by simp [h] at hζ
  obtain ⟨H, hH⟩ : ∃ H, H = Real.sqrt ‖ζ‖ := ⟨_, rfl⟩
  have hH0 : 0 < H := hH ▸ Real.sqrt_pos.2 hζ0
  have hHsq : H ^ 2 = ‖ζ‖ := by rw [hH, Real.sq_sqrt hζ0.le]
  have hH1 : H ≤ 1 / 10 := by
    rw [hH]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, hζ1.trans (by norm_num)⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * Real.arcsin (H / 2) := ⟨_, rfl⟩
  have hHr : H ≤ r := by
    have h1 : Real.sin (Real.arcsin (H / 2)) = H / 2 :=
      Real.sin_arcsin (by linarith) (by linarith)
    have h2 := Real.sin_le (Real.arcsin_nonneg.2 (show 0 ≤ H / 2 by linarith))
    linarith
  have hr0 : 0 < r := lt_of_lt_of_le hH0 hHr
  have hrle : r ≤ π / 4 := by
    have h1 : H / 2 ≤ Real.sin (π / 8) := by
      have h2 := Real.mul_le_sin (x := π / 8) (by positivity) (by linarith)
      have h3 : 2 / π * (π / 8) = 1 / 4 := by field_simp; ring
      linarith
    have h4 := Real.monotone_arcsin h1
    rw [Real.arcsin_sin (by linarith) (by linarith)] at h4
    linarith
  have hwr : 2 - 2 * Real.cos r = ‖ζ‖ := by
    have h := freeFourth_turn (c := ‖ζ‖) hζ0.le (hζ1.trans (by norm_num))
    rwa [← hH, ← hr] at h
  have hφ := freeFourth_continuous_inv hζ
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun p => (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹) volume a b := fun a b =>
    hφ.intervalIntegrable a b
  have hkey : ∀ p, 0 ≤ p → p ≤ π / 2 → |p - r| * (p + r) / 3 ≤ ‖freeFourth_q ζ p‖ := by
    intro p hp0 hp1
    refine le_trans ?_ (freeFourth_norm_q_ge ζ p)
    rw [← hwr]
    rcases le_total r p with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h), mul_comm]
      exact (freeFourth_cos_sub hr0.le hp1 h).trans (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub, mul_comm, add_comm p r,
        abs_sub_comm (2 - 2 * Real.cos p)]
      exact (freeFourth_cos_sub hp0 (by linarith) h).trans (le_abs_self _)
  obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt 3 / Real.sqrt r := ⟨_, rfl⟩
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr0
  have hcr : c * Real.sqrt r = Real.sqrt 3 := by rw [hc]; field_simp
  have hbound : ∀ x d : ℝ, 0 < d → r * d / 3 ≤ ‖freeFourth_q ζ x‖ →
      (Real.sqrt ‖freeFourth_q ζ x‖)⁻¹ ≤ c * (Real.sqrt d)⁻¹ := by
    intro x d hd h
    refine (freeFourth_inv_sqrt_le (by positivity) h).trans_eq ?_
    rw [hc, Real.sqrt_div (by positivity), Real.sqrt_mul hr0.le, inv_div]
    field_simp
  have I1 : ∫ p in (0 : ℝ)..r, (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹ ≤ 2 * Real.sqrt 3 := by
    have h := freeFourth_le_sub (φ := fun p => (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹)
      (F := fun p => -(2 * c * Real.sqrt (r - p))) (F' := fun p => c * (Real.sqrt (r - p))⁻¹)
      hr0.le (Continuous.continuousOn (by fun_prop)) (fun x hx => by
        have h1 := (((hasDerivAt_id x).const_sub r).sqrt (sub_pos.2 hx.2).ne').const_mul (2 * c)
        refine h1.neg.congr_deriv ?_
        have := (Real.sqrt_pos.2 (sub_pos.2 hx.2)).ne'
        simp only [id]
        field_simp) hφ (fun x hx => by
        refine hbound x (r - x) (sub_pos.2 hx.2) (le_trans ?_ (hkey x hx.1.le (by linarith [hx.2])))
        rw [abs_of_nonpos (by linarith [hx.2]), neg_sub]
        have h2 : r * (r - x) ≤ (r - x) * (x + r) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by linarith [hx.2])
        linarith)
    refine h.trans_eq ?_
    rw [sub_self, Real.sqrt_zero, sub_zero]
    linear_combination 2 * hcr
  have I2 : ∫ p in r..2 * r, (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹ ≤ 2 * Real.sqrt 3 := by
    have h := freeFourth_le_sub (φ := fun p => (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹)
      (F := fun p => 2 * c * Real.sqrt (p - r)) (F' := fun p => c * (Real.sqrt (p - r))⁻¹)
      (show r ≤ 2 * r by linarith) (Continuous.continuousOn (by fun_prop)) (fun x hx => by
        have h1 := (((hasDerivAt_id x).sub_const r).sqrt (sub_pos.2 hx.1).ne').const_mul (2 * c)
        refine h1.congr_deriv ?_
        have := (Real.sqrt_pos.2 (sub_pos.2 hx.1)).ne'
        simp only [id]
        field_simp) hφ (fun x hx => by
        refine hbound x (x - r) (sub_pos.2 hx.1)
          (le_trans ?_ (hkey x (by linarith [hx.1]) (by linarith [hx.2])))
        rw [abs_of_nonneg (by linarith [hx.1])]
        have h2 : r * (x - r) ≤ (x - r) * (x + r) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by linarith [hx.1])
        linarith)
    refine h.trans_eq ?_
    rw [sub_self, Real.sqrt_zero, mul_zero, sub_zero, show 2 * r - r = r by ring]
    linear_combination 2 * hcr
  have I3 : ∫ p in (2 * r)..(π / 2), (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹ ≤
      Real.log (1 / ‖ζ‖) := by
    have h2r : 2 * r ≤ π / 2 := by linarith
    have h := freeFourth_le_sub (φ := fun p => (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹)
      (F := fun p => 2 * Real.log p) (F' := fun p => 2 * p⁻¹) h2r
      (ContinuousOn.const_smul (Real.continuousOn_log.mono fun x hx => by
        have : 0 < x := lt_of_lt_of_le (by linarith) hx.1
        exact this.ne') (2 : ℝ))
      (fun x hx => (Real.hasDerivAt_log (show (0 : ℝ) < x by linarith [hx.1]).ne').const_mul 2)
      hφ (fun x hx => by
        have hx0 : 0 < x := by linarith [hx.1]
        have h1 : (x / 2) ^ 2 ≤ ‖freeFourth_q ζ x‖ := by
          refine le_trans ?_ (hkey x hx0.le hx.2.le)
          rw [abs_of_nonneg (by linarith [hx.1])]
          have h2 : r * r ≤ x / 2 * (x / 2) :=
            mul_le_mul (by linarith [hx.1]) (by linarith [hx.1]) hr0.le (by linarith)
          nlinarith
        refine (freeFourth_inv_sqrt_le (by positivity) h1).trans_eq ?_
        rw [Real.sqrt_sq (by positivity), inv_div, div_eq_mul_inv])
    refine h.trans ?_
    have h1 : Real.log (π / 2) ≤ Real.log (2 * r / H) := by
      refine Real.log_le_log (by positivity) ?_
      have : (2 : ℝ) ≤ 2 * r / H := by
        rw [le_div_iff₀ hH0]; linarith
      linarith
    rw [Real.log_div (by positivity) hH0.ne'] at h1
    have h2 : Real.log (1 / ‖ζ‖) = -(2 * Real.log H) := by
      rw [one_div, Real.log_inv, ← hHsq, Real.log_pow]
      push_cast
      ring
    linarith
  have I4 : ∫ p in (π / 2)..π, (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹ ≤ π / 2 := by
    have h := intervalIntegral.integral_mono_on (f := fun p => (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹)
      (g := fun _ => (1 : ℝ)) (show π / 2 ≤ π by linarith) (hint _ _) intervalIntegrable_const
      (fun p hp => by
        have h1 : Real.cos p ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hp.1 (by linarith [hp.2])
        have h2 : 1 ≤ ‖freeFourth_q ζ p‖ := by
          refine le_trans ?_ (freeFourth_norm_q_ge ζ p)
          exact le_trans (by linarith) (le_abs_self _)
        have h3 := freeFourth_inv_sqrt_le one_pos h2
        rwa [Real.sqrt_one, inv_one] at h3)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
    linarith
  have hlog : 0 ≤ Real.log (1 / ‖ζ‖) := Real.log_nonneg (by
    rw [le_div_iff₀ hζ0]; linarith)
  have hsplit : ∫ p in (0 : ℝ)..π, (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹ =
      (∫ p in (0 : ℝ)..r, (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹) +
        (∫ p in r..2 * r, (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹) +
        (∫ p in (2 * r)..(π / 2), (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹) +
        ∫ p in (π / 2)..π, (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have h3 : Real.sqrt 3 ≤ 7 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [hsplit]
  linarith

/-! ### The pieces of the momentum integral -/

private lemma freeFourth_norm_amp {ζ : ℂ} (hζ : ζ.im < 0) (hζ1 : ‖ζ‖ ≤ 1) (n : ℕ) (p : ℝ) :
    ‖freeFourth_amp ζ n p‖ ≤
      Real.exp (-((n : ℝ) * ((freeFourth_s ζ p).re / 4))) *
        (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹ := by
  rw [freeFourth_amp, norm_div, norm_pow, norm_mul, freeFourth_norm_s hζ, div_eq_mul_inv]
  have h1 : ‖freeFourth_lam ζ p‖ ^ n ≤
      Real.exp (-((n : ℝ) * ((freeFourth_s ζ p).re / 4))) := by
    rw [← mul_neg, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (freeFourth_norm_lam hζ hζ1 p) n
  have hq : 0 < Real.sqrt ‖freeFourth_q ζ p‖ :=
    Real.sqrt_pos.2 (norm_pos_iff.2 (freeFourth_ne hζ p).2.2)
  have h2 : Real.sqrt ‖freeFourth_q ζ p‖ ≤
      Real.sqrt ‖freeFourth_q ζ p‖ * ‖freeFourth_t ζ p‖ :=
    le_mul_of_one_le_right hq.le ((by norm_num : (1 : ℝ) ≤ 17 / 10).trans
      (freeFourth_norm_t hζ hζ1 p))
  exact mul_le_mul h1 (inv_anti₀ hq h2) (by positivity) (Real.exp_pos _).le

private lemma freeFourth_norm_char (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

/-- A bound of the integral over `[a, b]` by `e` times the integral of `|q|^{−1/2}`, when the
damping is at most `e` there. -/
private lemma freeFourth_abs {ζ : ℂ} (hζ : ζ.im < 0) (hζ1 : ‖ζ‖ ≤ 1) (n : ℕ) (m : ℤ)
    {a b e : ℝ} (hab : a ≤ b)
    (he : ∀ p ∈ Set.Icc a b, Real.exp (-((n : ℝ) * ((freeFourth_s ζ p).re / 4))) ≤ e) :
    ‖∫ p in a..b, Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p‖ ≤
      e * ∫ p in a..b, (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun p hp => ?_)
    (((freeFourth_continuous_inv hζ).const_smul e).intervalIntegrable _ _)
  rw [norm_mul, freeFourth_norm_char, one_mul]
  exact (freeFourth_norm_amp hζ hζ1 n p).trans
    (mul_le_mul_of_nonneg_right (he p (Set.Ioc_subset_Icc_self hp)) (by positivity))

/-- Beyond the turning point `2 − 2 cos p = Re ζ` the integral is damped. -/
private lemma freeFourth_right {ζ : ℂ} (hζ : ζ.im < 0) (hζ1 : ‖ζ‖ ≤ 1 / 100)
    (ha : 9 / 10 * ‖ζ‖ ≤ ζ.re) {n : ℕ} (hn : 0 < n) (m : ℤ)
    (hnH : 4 < Real.sqrt ‖ζ‖ * n) :
    ‖∫ p in (2 * Real.arcsin (Real.sqrt ζ.re / 2))..π,
        Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p‖ ≤
      15 / (Real.sqrt ‖ζ‖ * n) := by
  have hπ := Real.pi_gt_three
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.2 fun h => by simp [h] at hζ
  have hζ1' : ‖ζ‖ ≤ 1 := hζ1.trans (by norm_num)
  obtain ⟨H, hH⟩ : ∃ H, H = Real.sqrt ‖ζ‖ := ⟨_, rfl⟩
  have hH0 : 0 < H := hH ▸ Real.sqrt_pos.2 hζ0
  have hHsq : H ^ 2 = ‖ζ‖ := by rw [hH, Real.sq_sqrt hζ0.le]
  have hH1 : H ≤ 1 / 10 := by
    rw [hH]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, hζ1.trans (by norm_num)⟩
  rw [← hH] at hnH ⊢
  have ha0 : 0 < ζ.re := lt_of_lt_of_le (by positivity) ha
  have ha1 : ζ.re ≤ 1 / 100 := (Complex.re_le_norm ζ).trans hζ1
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * Real.arcsin (Real.sqrt ζ.re / 2) := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 ≤ r := hr ▸ freeFourth_turn_nonneg _
  have hr2 : r ≤ π / 2 := hr ▸ freeFourth_turn_le (by linarith)
  have hwr : 2 - 2 * Real.cos r = ζ.re := hr ▸ freeFourth_turn ha0.le (by linarith)
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sin r := ⟨_, rfl⟩
  have hsqa : 9 / 10 * H ≤ Real.sqrt ζ.re := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ ha)
    rw [mul_pow, hHsq]
    nlinarith
  have hSH : H / 2 ≤ S := by
    have h := freeFourth_turn_sin ha0.le (ha1.trans (by norm_num))
    rw [← hr, ← hS] at h
    linarith
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hSH
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcont : Continuous fun p =>
      Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p :=
    (by fun_prop : Continuous fun p : ℝ => Complex.exp (((p * m : ℝ) : ℂ) * Complex.I)).mul
      (freeFourth_continuous_amp hζ n)
  have hnorm : ∀ p, ‖Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p‖ =
      ‖freeFourth_amp ζ n p‖ := fun p => by rw [norm_mul, freeFourth_norm_char, one_mul]
  have hsre : ∀ p, ζ.re ≤ 2 - 2 * Real.cos p →
      Real.sqrt (2 - 2 * Real.cos p - ζ.re) ≤ (freeFourth_s ζ p).re ∧
        2 - 2 * Real.cos p - ζ.re ≤ ‖freeFourth_q ζ p‖ := by
    intro p hp
    obtain ⟨h1, -, h3, -⟩ := freeFourth_facts hζ p
    have h := congrArg Complex.re h1
    rw [sq, Complex.mul_re, freeFourth_q_re] at h
    refine ⟨Real.sqrt_le_iff.2 ⟨h3.le, by nlinarith [sq_nonneg (freeFourth_s ζ p).im]⟩, ?_⟩
    rw [← freeFourth_q_re]
    exact Complex.re_le_norm _
  have I1 : ∫ p in r..π / 2, ‖freeFourth_amp ζ n p‖ ≤ 4 / (n * S) := by
    have h := freeFourth_le_sub (φ := fun p => ‖freeFourth_amp ζ n p‖)
      (F := fun p => -(4 / (n * S) *
        Real.exp (-((n : ℝ) * (Real.sqrt (2 - 2 * Real.cos p - ζ.re) / 4)))))
      (F' := fun p => Real.sin p / S / Real.sqrt (2 - 2 * Real.cos p - ζ.re) *
        Real.exp (-((n : ℝ) * (Real.sqrt (2 - 2 * Real.cos p - ζ.re) / 4)))) hr2
      (Continuous.continuousOn (by fun_prop)) (fun x hx => by
        have hwx : ζ.re < 2 - 2 * Real.cos x := by
          have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hr0 hx.2.le hx.1
          linarith
        have hu : HasDerivAt (fun p => 2 - 2 * Real.cos p - ζ.re) (2 * Real.sin x) x :=
          ((((Real.hasDerivAt_cos x).const_mul 2).const_sub 2).sub_const ζ.re).congr_deriv
            (by ring)
        have h1 := (((hu.sqrt (sub_pos.2 hwx).ne').div_const 4).const_mul (n : ℝ)).neg.exp
        refine (h1.const_mul (4 / (n * S))).neg.congr_deriv ?_
        have := (Real.sqrt_pos.2 (sub_pos.2 hwx)).ne'
        simp only [Pi.neg_apply]
        field_simp) (freeFourth_continuous_amp hζ n).norm (fun x hx => by
        have hwx : ζ.re < 2 - 2 * Real.cos x := by
          have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hr0 hx.2.le hx.1
          linarith
        obtain ⟨b1, b2⟩ := hsre x hwx.le
        refine (freeFourth_norm_amp hζ hζ1' n x).trans ?_
        rw [mul_comm]
        have hsin : S ≤ Real.sin x := by
          rw [hS]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hx.2.le hx.1.le
        refine mul_le_mul ?_ (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le ?_
        · refine (freeFourth_inv_sqrt_le (sub_pos.2 hwx) b2).trans ?_
          rw [inv_eq_one_div]
          exact div_le_div_of_nonneg_right ((one_le_div hS0).2 hsin) (Real.sqrt_nonneg _)
        · exact mul_le_mul_of_nonneg_left (by linarith) hn'.le
        · exact div_nonneg (div_nonneg (hS0.le.trans hsin) hS0.le) (Real.sqrt_nonneg _))
    refine h.trans ?_
    rw [hwr, sub_self, Real.sqrt_zero, zero_div, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have : 0 ≤ 4 / (n * S) * Real.exp (-((n : ℝ) *
        (Real.sqrt (2 - 2 * Real.cos (π / 2) - ζ.re) / 4))) :=
      mul_nonneg (by positivity) (Real.exp_pos _).le
    linarith
  have I2 : ∫ p in (π / 2)..π, ‖freeFourth_amp ζ n p‖ ≤
      π / 2 * Real.exp (-((n : ℝ) / 4)) := by
    have h := intervalIntegral.integral_mono_on (f := fun p => ‖freeFourth_amp ζ n p‖)
      (g := fun _ => Real.exp (-((n : ℝ) / 4))) (show π / 2 ≤ π by linarith)
      ((freeFourth_continuous_amp hζ n).norm.intervalIntegrable (μ := volume) _ _)
      intervalIntegrable_const
      (fun p hp => by
        have h1 : Real.cos p ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hp.1 (by linarith [hp.2])
        have h2 : 1 ≤ 2 - 2 * Real.cos p - ζ.re := by linarith
        obtain ⟨b1, b2⟩ := hsre p (by linarith)
        have h3 : 1 ≤ (freeFourth_s ζ p).re := le_trans (Real.le_sqrt_of_sq_le (by linarith)) b1
        have h4 : (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹ ≤ 1 := by
          have := freeFourth_inv_sqrt_le one_pos (h2.trans b2)
          rwa [Real.sqrt_one, inv_one] at this
        refine (freeFourth_norm_amp hζ hζ1' n p).trans ?_
        refine (mul_le_of_le_one_right (Real.exp_pos _).le h4).trans
          (Real.exp_le_exp.2 (neg_le_neg ?_))
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (by linarith) hn'.le)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    exact h.trans_eq (by ring)
  refine (intervalIntegral.norm_integral_le_integral_norm (show r ≤ π by linarith)).trans ?_
  simp only [hnorm]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
    ((freeFourth_continuous_amp hζ n).norm.intervalIntegrable _ _)
    ((freeFourth_continuous_amp hζ n).norm.intervalIntegrable _ _)]
  have h1 : 4 / (n * S) ≤ 8 / (H * n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hSH hn'.le
    linarith
  have h2 : π / 2 * Real.exp (-((n : ℝ) / 4)) ≤ 7 / (H * n) := by
    have h3 : Real.exp (-((n : ℝ) / 4)) ≤ 4 / n := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hn']
      have := Real.add_one_le_exp ((n : ℝ) / 4)
      linarith
    have h4 : (4 : ℝ) / n ≤ 4 / (10 * (H * n)) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have := mul_le_mul_of_nonneg_right hH1 hn'.le
      linarith
    have h5 : π / 2 * Real.exp (-((n : ℝ) / 4)) ≤ 2 * (4 / (10 * (H * n))) :=
      mul_le_mul (by linarith [Real.pi_le_four]) (h3.trans h4) (Real.exp_pos _).le (by norm_num)
    refine h5.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ H * n := by positivity
    linarith
  have h6 : 15 / (H * n) = 8 / (H * n) + 7 / (H * n) := by ring
  rw [h6]
  exact add_le_add (I1.trans h1) (I2.trans h2)

/-- Next to the turning point, on `Re ζ − τ ≤ 2 − 2 cos p ≤ Re ζ`, the absolute integral of
`|q|^{−1/2}` is at most `4 √τ / |ζ|^{1/2}`. -/
private lemma freeFourth_middle {ζ : ℂ} (hζ : ζ.im < 0) (hζ1 : ‖ζ‖ ≤ 1 / 100)
    (ha : 9 / 10 * ‖ζ‖ ≤ ζ.re) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ ‖ζ‖ / 2) :
    ∫ p in (2 * Real.arcsin (Real.sqrt (ζ.re - τ) / 2))..(2 * Real.arcsin (Real.sqrt ζ.re / 2)),
        (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹ ≤ 4 * Real.sqrt τ / Real.sqrt ‖ζ‖ := by
  have hπ := Real.pi_gt_three
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.2 fun h => by simp [h] at hζ
  obtain ⟨H, hH⟩ : ∃ H, H = Real.sqrt ‖ζ‖ := ⟨_, rfl⟩
  have hH0 : 0 < H := hH ▸ Real.sqrt_pos.2 hζ0
  have hHsq : H ^ 2 = ‖ζ‖ := by rw [hH, Real.sq_sqrt hζ0.le]
  rw [← hH]
  have ha0 : 0 < ζ.re := lt_of_lt_of_le (by positivity) ha
  have ha1 : ζ.re ≤ 1 / 100 := (Complex.re_le_norm ζ).trans hζ1
  have hc0 : 0 ≤ ζ.re - τ := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * Real.arcsin (Real.sqrt (ζ.re - τ) / 2) := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = 2 * Real.arcsin (Real.sqrt ζ.re / 2) := ⟨_, rfl⟩
  rw [← hr, ← hr']
  have hr0 : 0 ≤ r := hr ▸ freeFourth_turn_nonneg _
  have hrr : r ≤ r' := by
    rw [hr, hr']; exact freeFourth_turn_mono (by linarith)
  have hr2 : r' ≤ π / 2 := hr' ▸ freeFourth_turn_le (by linarith)
  have hwr : 2 - 2 * Real.cos r = ζ.re - τ := hr ▸ freeFourth_turn hc0 (by linarith)
  have hwr' : 2 - 2 * Real.cos r' = ζ.re := hr' ▸ freeFourth_turn ha0.le (by linarith)
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sin r := ⟨_, rfl⟩
  have hSH : H / 2 ≤ S := by
    have h := freeFourth_turn_sin hc0 (by linarith)
    rw [← hr, ← hS] at h
    have h2 : 6 / 10 * H ≤ Real.sqrt (ζ.re - τ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, hHsq]
      linarith
    linarith
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hSH
  have h := freeFourth_le_sub (φ := fun p => (Real.sqrt ‖freeFourth_q ζ p‖)⁻¹)
    (F := fun p => -(2 / S * Real.sqrt (ζ.re - (2 - 2 * Real.cos p))))
    (F' := fun p => Real.sin p / S *
      (2 / Real.sqrt (ζ.re - (2 - 2 * Real.cos p)))) hrr
    (Continuous.continuousOn (by fun_prop)) (fun x hx => by
      have hwx : 2 - 2 * Real.cos x < ζ.re := by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (hr0.trans hx.1.le) hr2 hx.2
        linarith
      have hu : HasDerivAt (fun p => ζ.re - (2 - 2 * Real.cos p)) (-(2 * Real.sin x)) x :=
        ((((Real.hasDerivAt_cos x).const_mul 2).const_sub 2).const_sub ζ.re).congr_deriv (by ring)
      refine ((hu.sqrt (sub_pos.2 hwx).ne').const_mul (2 / S)).neg.congr_deriv ?_
      have := (Real.sqrt_pos.2 (sub_pos.2 hwx)).ne'
      field_simp) (freeFourth_continuous_inv hζ) (fun x hx => by
      have hwx : 2 - 2 * Real.cos x < ζ.re := by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (hr0.trans hx.1.le) hr2 hx.2
        linarith
      have hsin : S ≤ Real.sin x := by
        rw [hS]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hx.2]) hx.1.le
      have h1 : ζ.re - (2 - 2 * Real.cos x) ≤ ‖freeFourth_q ζ x‖ := by
        have h2 := Complex.abs_re_le_norm (freeFourth_q ζ x)
        rw [freeFourth_q_re] at h2
        have h3 := (abs_le.1 h2).1
        linarith
      refine (freeFourth_inv_sqrt_le (sub_pos.2 hwx) h1).trans ?_
      have h4 : 0 ≤ (Real.sqrt (ζ.re - (2 - 2 * Real.cos x)))⁻¹ := by positivity
      have h5 : 1 ≤ Real.sin x / S := (one_le_div hS0).2 hsin
      rw [div_eq_mul_inv 2]
      calc (Real.sqrt (ζ.re - (2 - 2 * Real.cos x)))⁻¹
          ≤ 2 * (Real.sqrt (ζ.re - (2 - 2 * Real.cos x)))⁻¹ := by linarith
        _ ≤ Real.sin x / S * (2 * (Real.sqrt (ζ.re - (2 - 2 * Real.cos x)))⁻¹) :=
          le_mul_of_one_le_left (by positivity) h5)
  refine h.trans ?_
  rw [hwr, hwr', sub_self, Real.sqrt_zero, mul_zero, neg_zero, zero_sub, neg_neg,
    sub_sub_cancel, div_mul_eq_mul_div, div_le_div_iff₀ hS0 hH0]
  have h1 := mul_le_mul_of_nonneg_left hSH (show (0 : ℝ) ≤ 4 * Real.sqrt τ by positivity)
  have h2 : 4 * Real.sqrt τ * (H / 2) = 2 * Real.sqrt τ * H := by ring
  linarith

/-! ### The second-derivative test next to the turning point -/

private lemma freeFourth_near_two {t q : ℂ} (h : t ^ 2 = q + 4) (htre : 0 ≤ t.re)
    (hq : ‖q‖ ≤ 12 / 1000) (htn : ‖t‖ ≤ 201 / 100) : ‖t ^ 3 - 8‖ ≤ 1 / 10 := by
  have hfac : t ^ 3 - 8 = (t - 2) * (t ^ 2 + 2 * t + 4) := by ring
  have hprod : (t - 2) * (t + 2) = q := by linear_combination h
  have h2t : 2 ≤ ‖t + 2‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    have : (2 : ℂ).re = 2 := by norm_num
    rw [Complex.add_re, this]
    linarith
  have hm : ‖t - 2‖ * 2 ≤ 12 / 1000 := by
    refine (mul_le_mul_of_nonneg_left h2t (norm_nonneg _)).trans ?_
    rw [← norm_mul, hprod]
    exact hq
  have hn : ‖t ^ 2 + 2 * t + 4‖ ≤ 13 := by
    have h1' := norm_add_le (t ^ 2 + 2 * t) 4
    have h2' := norm_add_le (t ^ 2) (2 * t)
    have h4' : ‖(4 : ℂ)‖ = 4 := by norm_num
    have h5' : ‖2 * t‖ = 2 * ‖t‖ := by rw [norm_mul, Complex.norm_ofNat]
    have h6' : ‖t ^ 2‖ ≤ (201 / 100) ^ 2 := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) htn 2
    linarith
  rw [hfac, norm_mul]
  have := mul_le_mul (show ‖t - 2‖ ≤ 6 / 1000 by linarith) hn (norm_nonneg _)
    (by norm_num)
  linarith

private lemma freeFourth_near_eight {W E : ℂ} {X : ℝ} (hX : 0 ≤ X) (hY : 13 / 16 * X ≤ W.im)
    (hN : ‖W‖ ≤ 17 / 10 * X) (hE : ‖E - 8‖ ≤ 1 / 10) : 6 * X ≤ (W * E).im := by
  have e : (W * E).im = 8 * W.im + (W * (E - 8)).im := by
    have : W * E = 8 * W + W * (E - 8) := by ring
    rw [this, Complex.add_im, Complex.mul_im]
    norm_num
  have h2 : ‖W * (E - 8)‖ ≤ 17 / 10 * X * (1 / 10) := by
    rw [norm_mul]
    exact mul_le_mul hN hE (norm_nonneg _) (by positivity)
  have h1 := (abs_le.1 (Complex.abs_im_le_norm (W * (E - 8)))).1
  rw [e]
  linarith

/-- `ζ` against the conjugate cube of a root close to the imaginary axis. -/
private lemma freeFourth_cube {ζ s : ℂ} (hζ : ζ.im < 0) (ha0 : 0 < ζ.re)
    (ha : 9 / 10 * ‖ζ‖ ≤ ζ.re) (hα0 : 0 < s.re) (hβ0 : 0 < s.im) (hαβ : s.re ≤ s.im / 4) :
    13 / 16 * (ζ.re * s.im ^ 3) ≤ (ζ * (starRingEnd ℂ) (s ^ 3)).im ∧
      ‖ζ * (starRingEnd ℂ) (s ^ 3)‖ ≤ 17 / 10 * (ζ.re * s.im ^ 3) := by
  have h0 : 0 ≤ ζ.re * s.im ^ 3 := by positivity
  have hα2 : s.re ^ 2 ≤ (s.im / 4) ^ 2 := pow_le_pow_left₀ hα0.le hαβ 2
  constructor
  · have e1 : (s ^ 3).re = s.re ^ 3 - 3 * s.re * s.im ^ 2 := by
      rw [pow_succ, sq]
      simp only [Complex.mul_re, Complex.mul_im]
      ring
    have e2 : (s ^ 3).im = 3 * s.re ^ 2 * s.im - s.im ^ 3 := by
      rw [pow_succ, sq]
      simp only [Complex.mul_re, Complex.mul_im]
      ring
    have hX : (ζ * (starRingEnd ℂ) (s ^ 3)).im = ζ.re * s.im * (s.im ^ 2 - 3 * s.re ^ 2) +
        (-ζ.im) * s.re * (3 * s.im ^ 2 - s.re ^ 2) := by
      rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, e1, e2]
      ring
    have a1 : 13 / 16 * s.im ^ 2 ≤ s.im ^ 2 - 3 * s.re ^ 2 := by linarith
    have a2 := mul_le_mul_of_nonneg_left a1 (mul_nonneg ha0.le hβ0.le)
    have a3 : 0 ≤ (-ζ.im) * s.re * (3 * s.im ^ 2 - s.re ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith) hα0.le) (by linarith [sq_nonneg s.im])
    have a4 : ζ.re * s.im * (13 / 16 * s.im ^ 2) = 13 / 16 * (ζ.re * s.im ^ 3) := by ring
    linarith
  · rw [norm_mul, Complex.norm_conj, norm_pow]
    have hz : ‖ζ‖ ≤ 10 / 9 * ζ.re := by linarith
    have hs2 : ‖s‖ ^ 2 ≤ (21 / 20 * s.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      linarith [sq_nonneg s.im]
    have hs1 : ‖s‖ ≤ 21 / 20 * s.im := (abs_le_of_sq_le_sq' hs2 (by positivity)).2
    have hs3 : ‖s‖ ^ 3 ≤ 116 / 100 * s.im ^ 3 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hs1 3).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    refine (mul_le_mul hz hs3 (by positivity) (by positivity)).trans ?_
    linarith

/-- The main term: `Im(ζ / (s³t³)) ≥ Re ζ / (20 σ³)` with `σ ≤ Im s`, `|s|² ≤ 1.2 σ²`. -/
private lemma freeFourth_main_term {ζ s t : ℂ} {σ : ℝ} (hζ : ζ.im < 0) (ha0 : 0 < ζ.re)
    (ha : 9 / 10 * ‖ζ‖ ≤ ζ.re) (hσ0 : 0 < σ) (hα0 : 0 < s.re) (hβσ : σ ≤ s.im)
    (hαβ : s.re ≤ s.im / 4) (hsσ : ‖s‖ ^ 2 ≤ 12 / 10 * σ ^ 2) (ht0 : t ≠ 0)
    (htn : ‖t‖ ≤ 201 / 100) (ht8 : ‖t ^ 3 - 8‖ ≤ 1 / 10) :
    ζ.re / (20 * σ ^ 3) ≤ (ζ / (s ^ 3 * t ^ 3)).im := by
  have hβ0 : 0 < s.im := lt_of_lt_of_le hσ0 hβσ
  obtain ⟨hY, hN⟩ := freeFourth_cube hζ ha0 ha hα0 hβ0 hαβ
  have h0 : 0 ≤ ζ.re * s.im ^ 3 := by positivity
  have hE8 : ‖(starRingEnd ℂ) (t ^ 3) - 8‖ ≤ 1 / 10 := by
    have h8 : (starRingEnd ℂ) 8 = 8 := map_ofNat _ 8
    rw [← h8, ← map_sub, Complex.norm_conj]
    exact ht8
  have hbig : 6 * (ζ.re * σ ^ 3) ≤ (ζ * (starRingEnd ℂ) (s ^ 3 * t ^ 3)).im := by
    have h := freeFourth_near_eight h0 hY hN hE8
    have hσβ : ζ.re * σ ^ 3 ≤ ζ.re * s.im ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ0.le hβσ 3) ha0.le
    have e : ζ * (starRingEnd ℂ) (s ^ 3 * t ^ 3) =
        ζ * (starRingEnd ℂ) (s ^ 3) * (starRingEnd ℂ) (t ^ 3) := by
      rw [map_mul, mul_assoc]
    rw [e]
    linarith
  have hden : ‖s ^ 3 * t ^ 3‖ ^ 2 ≤ 120 * σ ^ 6 := by
    have h6 : ‖s‖ ^ 6 ≤ (12 / 10 * σ ^ 2) ^ 3 := by
      rw [show ‖s‖ ^ 6 = (‖s‖ ^ 2) ^ 3 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) hsσ 3
    have h7 : ‖t‖ ^ 6 ≤ (201 / 100) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) htn 6
    have e : ‖s ^ 3 * t ^ 3‖ ^ 2 = ‖s‖ ^ 6 * ‖t‖ ^ 6 := by
      rw [norm_mul, norm_pow, norm_pow]; ring
    rw [e]
    refine (mul_le_mul h6 h7 (by positivity) (by positivity)).trans ?_
    have : (12 / 10 * σ ^ 2) ^ 3 * (201 / 100 : ℝ) ^ 6 =
        ((12 / 10) ^ 3 * (201 / 100) ^ 6) * σ ^ 6 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hne : s ^ 3 * t ^ 3 ≠ 0 := by
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hα0; exact lt_irrefl 0 hα0
    exact mul_ne_zero (pow_ne_zero _ hs0) (pow_ne_zero _ ht0)
  have him : (ζ / (s ^ 3 * t ^ 3)).im =
      (ζ * (starRingEnd ℂ) (s ^ 3 * t ^ 3)).im / ‖s ^ 3 * t ^ 3‖ ^ 2 := by
    have hinv : (s ^ 3 * t ^ 3)⁻¹ = (starRingEnd ℂ) (s ^ 3 * t ^ 3) *
        (((‖s ^ 3 * t ^ 3‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.inv_def, Complex.sq_norm]
    rw [div_eq_mul_inv, hinv, ← mul_assoc, Complex.im_mul_ofReal, ← div_eq_mul_inv]
  rw [him, div_le_div_iff₀ (by positivity) (pow_pos (norm_pos_iff.2 hne) 2)]
  have h9 := mul_le_mul_of_nonneg_left hden ha0.le
  have h10 := mul_le_mul_of_nonneg_right hbig (show (0 : ℝ) ≤ 20 * σ ^ 3 by positivity)
  have e1 : ζ.re * (120 * σ ^ 6) = 6 * (ζ.re * σ ^ 3) * (20 * σ ^ 3) := by ring
  linarith

private lemma freeFourth_small_one {ζ s t : ℂ} {σ : ℝ} (hσ0 : 0 < σ) (hslow : σ ≤ ‖s‖)
    (htlow : 17 / 10 ≤ ‖t‖) :
    ‖2 * ζ ^ 2 / (s ^ 3 * t ^ 3)‖ ≤ ‖ζ‖ ^ 2 / (2 * σ ^ 3) := by
  have h3 : 49 / 10 ≤ ‖t‖ ^ 3 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) htlow 3)
  have h1 : σ ^ 3 * (49 / 10) ≤ ‖s‖ ^ 3 * ‖t‖ ^ 3 :=
    mul_le_mul (pow_le_pow_left₀ hσ0.le hslow 3) h3 (by norm_num) (by positivity)
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_ofNat,
    div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h1) (by positivity)]
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖ζ‖)
  have h4 : 0 ≤ ‖ζ‖ ^ 2 * σ ^ 3 := by positivity
  linarith

private lemma freeFourth_small_two {ζ s t : ℂ} {σ w : ℝ} (hσ0 : 0 < σ) (hslow : σ ≤ ‖s‖)
    (htlow : 17 / 10 ≤ ‖t‖) (hζ : ‖ζ‖ ≤ 1 / 100) (hw0 : 0 ≤ w) (hw : w ≤ ζ.re)
    (hσa : σ ^ 2 ≤ ζ.re) :
    ‖(4 - ζ) * (w : ℂ) / (s * t ^ 3)‖ ≤ ζ.re ^ 2 / σ ^ 3 := by
  have ha0 : 0 ≤ ζ.re := hw0.trans hw
  have h3 : 49 / 10 ≤ ‖t‖ ^ 3 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) htlow 3)
  have h1 : σ * (49 / 10) ≤ ‖s‖ * ‖t‖ ^ 3 :=
    mul_le_mul hslow h3 (by norm_num) (norm_nonneg _)
  have h4 : ‖4 - ζ‖ ≤ 401 / 100 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_ofNat]
    linarith
  rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw0,
    div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h1) (by positivity)]
  have h5 : ‖4 - ζ‖ * w ≤ 401 / 100 * ζ.re := mul_le_mul h4 hw hw0 (by norm_num)
  have h6 := mul_le_mul_of_nonneg_right h5 (pow_nonneg hσ0.le 3)
  have h7 : σ ^ 3 ≤ ζ.re * σ := by
    have : σ ^ 3 = σ ^ 2 * σ := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hσa hσ0.le
  have h8 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ 401 / 100 * ζ.re by positivity)
  have h9 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ζ.re)
  have h10 : 0 ≤ ζ.re ^ 2 * σ := by positivity
  linarith

/-- The lower bound of the second derivative of `Im log λ` at the distance `v` below the turning
point, `v ≥ 2 Im z`. -/
private lemma freeFourth_im_lower {ζ : ℂ} (hζ : ζ.im < 0) (hζ1 : ‖ζ‖ ≤ 1 / 100)
    (ha : 9 / 10 * ‖ζ‖ ≤ ζ.re) {p v : ℝ} (hw : 2 - 2 * Real.cos p = ζ.re - v)
    (hv : -2 * ζ.im ≤ v) (hva : v ≤ ζ.re) :
    ‖ζ‖ / (7 * Real.sqrt v ^ 3) ≤
      ((8 * ζ - 2 * ζ ^ 2) / (freeFourth_s ζ p ^ 3 * freeFourth_t ζ p ^ 3) +
        (4 - ζ) * ((2 - 2 * Real.cos p : ℝ) : ℂ) /
          (freeFourth_s ζ p * freeFourth_t ζ p ^ 3)).im := by
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.2 fun h => by simp [h] at hζ
  have hζ1' : ‖ζ‖ ≤ 1 := hζ1.trans (by norm_num)
  have ha0 : 0 < ζ.re := lt_of_lt_of_le (by positivity) ha
  have haζ : ζ.re ≤ ‖ζ‖ := Complex.re_le_norm ζ
  have hv0 : 0 < v := by linarith
  have hv1 : v ≤ 1 / 100 := hva.trans (haζ.trans hζ1)
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := freeFourth_facts hζ p
  have hqre : (freeFourth_q ζ p).re = -v := by rw [freeFourth_q_re, hw]; ring
  have hqim := freeFourth_q_im ζ p
  have htre := freeFourth_t_re hζ hζ1' p
  have hqn : ‖freeFourth_q ζ p‖ ≤ 12 / 10 * v := by
    have hsq : ‖freeFourth_q ζ p‖ ^ 2 = v ^ 2 + ζ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hqre, hqim]; ring
    have : ζ.im ^ 2 ≤ (v / 2) ^ 2 := by
      rw [← neg_sq]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h6 : ‖freeFourth_q ζ p‖ ^ 2 ≤ (12 / 10 * v) ^ 2 := by
      rw [hsq]
      linarith [sq_nonneg v]
    exact (abs_le_of_sq_le_sq' h6 (by positivity)).2
  have hsn : ‖freeFourth_s ζ p‖ ^ 2 = ‖freeFourth_q ζ p‖ := by rw [← norm_pow, h1]
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sqrt v := ⟨_, rfl⟩
  have hσ0 : 0 < σ := hσ ▸ Real.sqrt_pos.2 hv0
  have hσsq : σ ^ 2 = v := by rw [hσ, Real.sq_sqrt hv0.le]
  rw [← hσ]
  have hsqre : (freeFourth_s ζ p).re ^ 2 - (freeFourth_s ζ p).im ^ 2 = -v := by
    have h := congrArg Complex.re h1
    rw [sq, Complex.mul_re, hqre] at h
    linear_combination h
  have hsqim : 2 * ((freeFourth_s ζ p).re * (freeFourth_s ζ p).im) = -ζ.im := by
    have h := congrArg Complex.im h1
    rw [sq, Complex.mul_im, hqim] at h
    linear_combination h
  have hβσ : σ ≤ (freeFourth_s ζ p).im := by
    have : σ ^ 2 ≤ (freeFourth_s ζ p).im ^ 2 := by
      linarith [sq_nonneg (freeFourth_s ζ p).re]
    exact (abs_le_of_sq_le_sq' this h4.le).2
  have hαβ : (freeFourth_s ζ p).re ≤ (freeFourth_s ζ p).im / 4 := by
    have h : (freeFourth_s ζ p).re * (freeFourth_s ζ p).im ≤
        (freeFourth_s ζ p).im / 4 * (freeFourth_s ζ p).im := by
      have : v ≤ (freeFourth_s ζ p).im ^ 2 := by
        linarith [sq_nonneg (freeFourth_s ζ p).re]
      have e : (freeFourth_s ζ p).im / 4 * (freeFourth_s ζ p).im =
          (freeFourth_s ζ p).im ^ 2 / 4 := by ring
      linarith
    exact le_of_mul_le_mul_right h h4
  have htn : ‖freeFourth_t ζ p‖ ≤ 201 / 100 := by
    have ht2 : ‖freeFourth_t ζ p‖ ^ 2 = ‖freeFourth_q ζ p + 4‖ := by rw [← norm_pow, h2]
    have h4' : ‖(4 : ℂ)‖ = 4 := by norm_num
    have h6 := norm_add_le (freeFourth_q ζ p) 4
    have h7 : ‖freeFourth_t ζ p‖ ^ 2 ≤ (201 / 100) ^ 2 := by
      rw [ht2]
      exact h6.trans (le_trans (by linarith) (by norm_num : (12 / 1000 : ℝ) + 4 ≤ (201 / 100) ^ 2))
    exact (abs_le_of_sq_le_sq' h7 (by norm_num)).2
  have htlow : 17 / 10 ≤ ‖freeFourth_t ζ p‖ := htre.trans (Complex.re_le_norm _)
  have hslow : σ ≤ ‖freeFourth_s ζ p‖ :=
    hβσ.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have ht8 := freeFourth_near_two h2 (le_trans (by norm_num) htre) (by linarith) htn
  have ht0 : freeFourth_t ζ p ≠ 0 := (freeFourth_ne hζ p).2.1
  have hmain := freeFourth_main_term (s := freeFourth_s ζ p) (t := freeFourth_t ζ p) hζ ha0 ha
    hσ0 h3 hβσ hαβ (by rw [hsn, hσsq]; exact hqn) ht0 htn ht8
  have hsmall1 := freeFourth_small_one (ζ := ζ) hσ0 hslow htlow
  have hwp : 0 ≤ 2 - 2 * Real.cos p := by linarith [Real.cos_le_one p]
  have hsmall2 := freeFourth_small_two (w := 2 - 2 * Real.cos p) hσ0 hslow htlow hζ1 hwp
    (by linarith) (hσsq.le.trans hva)
  obtain ⟨s, hs⟩ : ∃ s, s = freeFourth_s ζ p := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = freeFourth_t ζ p := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = 2 - 2 * Real.cos p := ⟨_, rfl⟩
  rw [← hs, ← ht, ← hwdef]
  rw [← hs, ← ht] at hmain hsmall1
  rw [← hs, ← ht, ← hwdef] at hsmall2
  have hsplit : (8 * ζ - 2 * ζ ^ 2) / (s ^ 3 * t ^ 3) =
      8 * (ζ / (s ^ 3 * t ^ 3)) - 2 * ζ ^ 2 / (s ^ 3 * t ^ 3) := by ring
  have h8im : (8 * (ζ / (s ^ 3 * t ^ 3))).im = 8 * (ζ / (s ^ 3 * t ^ 3)).im := by
    rw [Complex.mul_im]
    norm_num
  rw [hsplit, Complex.add_im, Complex.sub_im, h8im]
  have b1 := (abs_le.1 (Complex.abs_im_le_norm (2 * ζ ^ 2 / (s ^ 3 * t ^ 3)))).2
  have b2 := (abs_le.1 (Complex.abs_im_le_norm ((4 - ζ) * (w : ℂ) / (s * t ^ 3)))).1
  have hfinal : ‖ζ‖ / (7 * σ ^ 3) ≤
      8 * (ζ.re / (20 * σ ^ 3)) - ‖ζ‖ ^ 2 / (2 * σ ^ 3) - ζ.re ^ 2 / σ ^ 3 := by
    have e : 8 * (ζ.re / (20 * σ ^ 3)) - ‖ζ‖ ^ 2 / (2 * σ ^ 3) - ζ.re ^ 2 / σ ^ 3 =
        (2 / 5 * ζ.re - ‖ζ‖ ^ 2 / 2 - ζ.re ^ 2) / σ ^ 3 := by
      field_simp
      ring
    have e2 : ‖ζ‖ / (7 * σ ^ 3) = (‖ζ‖ / 7) / σ ^ 3 := by rw [div_div]
    rw [e, e2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1' : ‖ζ‖ ^ 2 ≤ ‖ζ‖ / 100 := by
      have := mul_le_mul_of_nonneg_left hζ1 hζ0.le
      linarith
    have h2' : ζ.re ^ 2 ≤ ζ.re / 100 := by
      have := mul_le_mul_of_nonneg_left (haζ.trans hζ1) ha0.le
      linarith
    linarith
  linarith

/-- One dyadic piece below the turning point, `V ≤ Re ζ − (2 − 2 cos p) ≤ 2V`, by the
second-derivative test. -/
private lemma freeFourth_piece : ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℂ, ζ.im < 0 → ‖ζ‖ ≤ 1 / 100 →
    9 / 10 * ‖ζ‖ ≤ ζ.re → ∀ (n : ℕ) (m : ℤ), 0 < n → ∀ V : ℝ, 0 < V → -2 * ζ.im ≤ V →
    V ≤ ζ.re →
    ‖∫ p in (2 * Real.arcsin (Real.sqrt (ζ.re - min (2 * V) ζ.re) / 2))..
        (2 * Real.arcsin (Real.sqrt (ζ.re - V) / 2)),
        Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p‖ ≤
      C * Real.sqrt (Real.sqrt V) / (Real.sqrt n * Real.sqrt ‖ζ‖) := by
  obtain ⟨Cv, hCv, hvdc⟩ := oscillatory_second_deriv_le
  refine ⟨15 * Cv, by positivity, fun ζ hζ hζ1 ha n m hn V hV0 hV2 hVa => ?_⟩
  have hπ := Real.pi_gt_three
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.2 fun h => by simp [h] at hζ
  have hζ1' : ‖ζ‖ ≤ 1 := hζ1.trans (by norm_num)
  have ha0 : 0 < ζ.re := lt_of_lt_of_le (by positivity) ha
  have ha1 : ζ.re ≤ 1 / 100 := (Complex.re_le_norm ζ).trans hζ1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨H, hH⟩ : ∃ H, H = Real.sqrt ‖ζ‖ := ⟨_, rfl⟩
  have hH0 : 0 < H := hH ▸ Real.sqrt_pos.2 hζ0
  have hHsq : H ^ 2 = ‖ζ‖ := by rw [hH, Real.sq_sqrt hζ0.le]
  rw [← hH]
  obtain ⟨V', hV'⟩ : ∃ V', V' = min (2 * V) ζ.re := ⟨_, rfl⟩
  have hVV : V ≤ V' := hV' ▸ le_min (by linarith) hVa
  have hV'a : V' ≤ ζ.re := hV' ▸ min_le_right _ _
  have hV'2 : V' ≤ 2 * V := hV' ▸ min_le_left _ _
  rw [← hV']
  obtain ⟨l, hl⟩ : ∃ l, l = 2 * Real.arcsin (Real.sqrt (ζ.re - V') / 2) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * Real.arcsin (Real.sqrt (ζ.re - V) / 2) := ⟨_, rfl⟩
  rw [← hl, ← hr]
  have hlr : l ≤ r := by
    rw [hl, hr]; exact freeFourth_turn_mono (by linarith)
  have hmem : ∀ p ∈ Set.Icc l r, V ≤ ζ.re - (2 - 2 * Real.cos p) ∧
      ζ.re - (2 - 2 * Real.cos p) ≤ V' := by
    intro p hp
    have h := freeFourth_between (c := ζ.re - V') (c' := ζ.re - V) (p := p) (by linarith)
      (by linarith) (by linarith) (hl ▸ hp.1) (hr ▸ hp.2)
    constructor <;> linarith [h.1, h.2]
  have hl0 : 0 ≤ l := hl ▸ freeFourth_turn_nonneg _
  have hr2 : r ≤ π / 2 := hr ▸ freeFourth_turn_le (by linarith)
  have hsin : ∀ p ∈ Set.Icc l r, 0 ≤ Real.sin p := fun p hp =>
    Real.sin_nonneg_of_nonneg_of_le_pi (hl0.trans hp.1) (by linarith [hp.2])
  have hwr : 2 - 2 * Real.cos r = ζ.re - V := hr ▸ freeFourth_turn (by linarith) (by linarith)
  -- phase and amplitude
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℂ,
      L = fun x => 2 * Complex.log ((freeFourth_t ζ x - freeFourth_s ζ x) / 2) := ⟨_, rfl⟩
  obtain ⟨L1, hL1⟩ : ∃ L1 : ℝ → ℂ, L1 = fun x =>
      -(2 * (Real.sin x : ℂ)) / (freeFourth_s ζ x * freeFourth_t ζ x) := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L2 : ℝ → ℂ, L2 = fun x =>
      (8 * ζ - 2 * ζ ^ 2) / (freeFourth_s ζ x ^ 3 * freeFourth_t ζ x ^ 3) +
        (4 - ζ) * ((2 - 2 * Real.cos x : ℝ) : ℂ) /
          (freeFourth_s ζ x * freeFourth_t ζ x ^ 3) := ⟨_, rfl⟩
  have hLd : ∀ x, HasDerivAt L (L1 x) x := fun x => by
    rw [hL, hL1]; exact freeFourth_hasDerivAt_log hζ x
  have hL1d : ∀ x, HasDerivAt L1 (L2 x) x := fun x => by
    rw [hL1, hL2]; exact freeFourth_hasDerivAt_log' hζ x
  obtain ⟨hsc, htc, -⟩ := freeFourth_continuous hζ
  have hstne : ∀ x, freeFourth_s ζ x * freeFourth_t ζ x ≠ 0 := fun x =>
    mul_ne_zero (freeFourth_ne hζ x).1 (freeFourth_ne hζ x).2.1
  have hL1c : Continuous L1 := continuous_iff_continuousAt.2 fun x => (hL1d x).continuousAt
  have hLc : Continuous L := continuous_iff_continuousAt.2 fun x => (hLd x).continuousAt
  have hL2c : Continuous L2 := by
    rw [hL2]
    refine Continuous.add ?_ ?_
    · exact continuous_const.div ((hsc.pow 3).mul (htc.pow 3)) fun x =>
        mul_ne_zero (pow_ne_zero _ (freeFourth_ne hζ x).1) (pow_ne_zero _ (freeFourth_ne hζ x).2.1)
    · exact (by fun_prop : Continuous fun x : ℝ =>
          (4 - ζ) * ((2 - 2 * Real.cos x : ℝ) : ℂ)).div (hsc.mul (htc.pow 3)) fun x =>
        mul_ne_zero (freeFourth_ne hζ x).1 (pow_ne_zero _ (freeFourth_ne hζ x).2.1)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun x => x * (m : ℝ) + (n : ℝ) * (L x).im := ⟨_, rfl⟩
  have hφd : ∀ x, HasDerivAt φ ((m : ℝ) + (n : ℝ) * (L1 x).im) x := fun x => by
    have h1 : HasDerivAt (fun y => (L y).im) (L1 x).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hLd x)
    rw [hφ]
    exact (((hasDerivAt_id x).mul_const (m : ℝ)).add (h1.const_mul (n : ℝ))).congr_deriv
      (by rw [one_mul])
  have hderivφ : deriv φ = fun x => (m : ℝ) + (n : ℝ) * (L1 x).im :=
    funext fun x => (hφd x).deriv
  have hφd2 : ∀ x, HasDerivAt (deriv φ) ((n : ℝ) * (L2 x).im) x := fun x => by
    have h1 : HasDerivAt (fun y => (L1 y).im) (L2 x).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hL1d x)
    rw [hderivφ]
    exact (h1.const_mul (n : ℝ)).const_add (m : ℝ)
  have hφC : ContDiff ℝ 2 φ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hφd x).differentiableAt, fun h => absurd h (by decide), ?_⟩
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hφd2 x).differentiableAt, ?_⟩
    have : deriv (deriv φ) = fun x => (n : ℝ) * (L2 x).im := funext fun x => (hφd2 x).deriv
    rw [this]
    exact continuous_const.mul (Complex.continuous_im.comp hL2c)
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun x => Real.exp ((n : ℝ) * (L x).re) := ⟨_, rfl⟩
  have hEd : ∀ x, HasDerivAt E (E x * ((n : ℝ) * (L1 x).re)) x := fun x => by
    have h1 : HasDerivAt (fun y => (L y).re) (L1 x).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hLd x)
    rw [hE]
    exact (h1.const_mul (n : ℝ)).exp
  have hexpL : ∀ x, Complex.exp (L x) = freeFourth_lam ζ x := fun x => by
    have h0 : (freeFourth_t ζ x - freeFourth_s ζ x) / 2 ≠ 0 :=
      left_ne_zero_of_mul_eq_one (freeFourth_half_mul hζ x)
    rw [hL]
    simp only
    rw [two_mul, Complex.exp_add, Complex.exp_log h0, freeFourth_lam, sq]
  have hEnorm : ∀ x, E x = ‖freeFourth_lam ζ x‖ ^ n := fun x => by
    rw [hE, ← hexpL, Complex.norm_exp, ← Real.exp_natCast_mul]
  have hE1 : ∀ x, E x ≤ 1 := fun x => by
    rw [hEnorm]
    exact pow_le_one₀ (norm_nonneg _) (freeFourth_norm_lam_le_one hζ hζ1' x)
  have hE0 : ∀ x, 0 < E x := fun x => by rw [hE]; exact Real.exp_pos _
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℂ,
      A = fun x => (E x : ℂ) / (freeFourth_s ζ x * freeFourth_t ζ x) := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A1 : ℝ → ℂ, A1 = fun x =>
      ((E x * ((n : ℝ) * (L1 x).re) : ℝ) : ℂ) / (freeFourth_s ζ x * freeFourth_t ζ x) -
        (E x : ℂ) * (2 * (Real.sin x : ℂ) * (freeFourth_q ζ x + 2) /
          (freeFourth_s ζ x * freeFourth_t ζ x)) /
          (freeFourth_s ζ x * freeFourth_t ζ x) ^ 2 := ⟨_, rfl⟩
  have hAd : ∀ x, HasDerivAt A (A1 x) x := fun x => by
    rw [hA, hA1]
    refine (((hEd x).ofReal_comp).div (freeFourth_hasDerivAt_st hζ x) (hstne x)).congr_deriv ?_
    have := hstne x
    field_simp
  have hEc : Continuous E := continuous_iff_continuousAt.2 fun x => (hEd x).continuousAt
  have hA1c : Continuous A1 := by
    obtain ⟨-, -, hqc⟩ := freeFourth_continuous hζ
    rw [hA1]
    refine Continuous.sub ?_ ?_
    · exact (Complex.continuous_ofReal.comp (hEc.mul (continuous_const.mul
        (Complex.continuous_re.comp hL1c)))).div (hsc.mul htc) hstne
    · refine Continuous.div ((Complex.continuous_ofReal.comp hEc).mul ?_) ((hsc.mul htc).pow 2)
        fun x => pow_ne_zero 2 (hstne x)
      exact (by fun_prop : Continuous fun x : ℝ =>
        2 * (Real.sin x : ℂ) * (freeFourth_q ζ x + 2)).div (hsc.mul htc) hstne
  have hAC : ContDiff ℝ 1 A := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hAd x).differentiableAt, ?_⟩
    have : deriv A = A1 := funext fun x => (hAd x).deriv
    rw [this]
    exact hA1c
  have hint : (∫ p in l..r, Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p) =
      ∫ p in l..r, Complex.exp (Complex.I * (φ p : ℂ)) * A p := by
    refine intervalIntegral.integral_congr fun p _ => ?_
    have hLn : (E p : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * (L p).im : ℝ) : ℂ)) =
        freeFourth_lam ζ p ^ n := by
      rw [← hexpL, ← Complex.exp_natCast_mul, hE]
      simp only
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      conv_rhs => rw [← Complex.re_add_im (L p)]
      push_cast
      ring
    have hφe : Complex.exp (Complex.I * (φ p : ℂ)) =
        Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) *
          Complex.exp (Complex.I * (((n : ℝ) * (L p).im : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, hφ]
      congr 1
      push_cast
      ring
    simp only [freeFourth_amp, hA]
    rw [hφe, ← hLn]
    ring
  rw [hint]
  -- the scales of the piece
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Real.sqrt (Real.sqrt V) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ Real.sqrt_pos.2 (Real.sqrt_pos.2 hV0)
  have hρ2 : ρ ^ 2 = Real.sqrt V := by rw [hρ, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hρ4 : ρ ^ 4 = V := by
    rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, hρ2, Real.sq_sqrt hV0.le]
  rw [← hρ]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (n : ℝ) * H ^ 2 / (20 * ρ ^ 6) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hlow : ∀ x ∈ Set.Icc l r, κ ≤ |deriv (deriv φ) x| := by
    intro x hx
    obtain ⟨b1, b2⟩ := hmem x hx
    rw [(hφd2 x).deriv]
    refine le_trans ?_ (le_abs_self _)
    have h := freeFourth_im_lower hζ hζ1 ha (p := x) (v := ζ.re - (2 - 2 * Real.cos x))
      (by ring) (hV2.trans b1) (by linarith [Real.cos_le_one x])
    have hL2x : L2 x = (8 * ζ - 2 * ζ ^ 2) / (freeFourth_s ζ x ^ 3 * freeFourth_t ζ x ^ 3) +
        (4 - ζ) * ((2 - 2 * Real.cos x : ℝ) : ℂ) /
          (freeFourth_s ζ x * freeFourth_t ζ x ^ 3) := by rw [hL2]
    rw [← hL2x] at h
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sqrt (ζ.re - (2 - 2 * Real.cos x)) := ⟨_, rfl⟩
    rw [← hσ] at h
    have hσ0 : 0 < σ := hσ ▸ Real.sqrt_pos.2 (by linarith)
    have hσ3 : σ ^ 3 ≤ 283 / 100 * ρ ^ 6 := by
      have h2 : σ ≤ 14143 / 10000 * ρ ^ 2 := by
        rw [hσ, hρ2]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt hV0.le]
        nlinarith
      refine (pow_le_pow_left₀ hσ0.le h2 3).trans ?_
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h hn'.le)
    rw [hκ, ← hHsq, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hn'.le
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by
      have := pow_nonneg hρ0.le 6
      linarith)
  have hsn : ∀ x ∈ Set.Icc l r, ρ ^ 2 ≤ ‖freeFourth_s ζ x‖ ∧
      Real.sqrt (ζ.re - (2 - 2 * Real.cos x)) ^ 3 ≤ ‖freeFourth_s ζ x‖ ^ 3 := by
    intro x hx
    obtain ⟨b1, -⟩ := hmem x hx
    have h1 : ζ.re - (2 - 2 * Real.cos x) ≤ ‖freeFourth_q ζ x‖ := by
      have h2 := Complex.abs_re_le_norm (freeFourth_q ζ x)
      rw [freeFourth_q_re] at h2
      have h3 := (abs_le.1 h2).1
      linarith
    constructor
    · rw [hρ2, freeFourth_norm_s hζ]
      exact Real.sqrt_le_sqrt (b1.trans h1)
    · refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 3
      rw [freeFourth_norm_s hζ]
      exact Real.sqrt_le_sqrt h1
  have hAr : ‖A r‖ ≤ 1 / ρ ^ 2 := by
    have hrm : r ∈ Set.Icc l r := ⟨hlr, le_rfl⟩
    rw [hA]
    simp only
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hE0 r).le, norm_mul]
    refine div_le_div₀ zero_le_one (hE1 r) (by positivity) ?_
    exact (hsn r hrm).1.trans (le_mul_of_one_le_right (norm_nonneg _)
      ((by norm_num : (1 : ℝ) ≤ 17 / 10).trans (freeFourth_norm_t hζ hζ1' r)))
  have hvar : ∫ x in l..r, ‖deriv A x‖ ≤ 2 / ρ ^ 2 := by
    have hderiv : deriv A = A1 := funext fun x => (hAd x).deriv
    rw [hderiv]
    have hpos : ∀ x ∈ Set.Icc l r, 0 < ζ.re - (2 - 2 * Real.cos x) := fun x hx =>
      lt_of_lt_of_le hV0 (hmem x hx).1
    have h := freeFourth_le_sub (φ := fun x => ‖A1 x‖)
      (F := fun x => -(E x / ρ ^ 2) + (Real.sqrt (ζ.re - (2 - 2 * Real.cos x)))⁻¹)
      (F' := fun x => -(E x * ((n : ℝ) * (L1 x).re) / ρ ^ 2) +
        Real.sin x / Real.sqrt (ζ.re - (2 - 2 * Real.cos x)) ^ 3) hlr
      (by
        refine ContinuousOn.add (hEc.div_const _).neg.continuousOn ?_
        refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
        exact (Real.sqrt_pos.2 (hpos x hx)).ne')
      (fun x hx => by
        have hx' := Set.Ioo_subset_Icc_self hx
        have hu : HasDerivAt (fun p => ζ.re - (2 - 2 * Real.cos p)) (-(2 * Real.sin x)) x :=
          ((((Real.hasDerivAt_cos x).const_mul 2).const_sub 2).const_sub ζ.re).congr_deriv
            (by ring)
        have h1 := (hu.sqrt (hpos x hx').ne').inv (Real.sqrt_pos.2 (hpos x hx')).ne'
        refine (((hEd x).div_const (ρ ^ 2)).neg.add h1).congr_deriv ?_
        have := (Real.sqrt_pos.2 (hpos x hx')).ne'
        field_simp)
      hA1c.norm (fun x hx => by
        have hx' := Set.Ioo_subset_Icc_self hx
        obtain ⟨c1, c2⟩ := hsn x hx'
        have hsinx := hsin x hx'
        have hst : 0 < (freeFourth_s ζ x * freeFourth_t ζ x).re := by
          obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := freeFourth_facts hζ x
          have him : 0 < (freeFourth_s ζ x * freeFourth_t ζ x).im := by
            rw [Complex.mul_im]
            exact add_pos (mul_pos h3' h6') (mul_pos h4' h5')
          have hsq : (freeFourth_s ζ x * freeFourth_t ζ x) ^ 2 =
              freeFourth_q ζ x * (freeFourth_q ζ x + 4) := by rw [mul_pow, h1', h2']
          have h := congrArg Complex.im hsq
          have h4re : (4 : ℂ).re = 4 := by norm_num
          have h4im : (4 : ℂ).im = 0 := by norm_num
          have e1 : ∀ w : ℂ, (w ^ 2).im = 2 * (w.re * w.im) := fun w => by
            rw [sq, Complex.mul_im]; ring
          have e2 : (freeFourth_q ζ x * (freeFourth_q ζ x + 4)).im =
              -ζ.im * (2 * (2 - 2 * Real.cos x - ζ.re) + 4) := by
            rw [Complex.mul_im, Complex.add_im, Complex.add_re, h4re, h4im,
              freeFourth_q_im, freeFourth_q_re]
            ring
          rw [e1, e2] at h
          have hpos' : 0 < (freeFourth_s ζ x * freeFourth_t ζ x).re *
              (freeFourth_s ζ x * freeFourth_t ζ x).im := by
            have : 0 < -ζ.im * (2 - 2 * Real.cos x - ζ.re + 2) :=
              mul_pos (by linarith) (by linarith [Real.cos_le_one x])
            nlinarith
          exact pos_of_mul_pos_left hpos' him.le
        have hre : (L1 x).re ≤ 0 := by
          have e : L1 x = -(2 * (Real.sin x : ℂ)) / (freeFourth_s ζ x * freeFourth_t ζ x) := by
            rw [hL1]
          have e2 : -(2 * (Real.sin x : ℂ)) = ((-(2 * Real.sin x) : ℝ) : ℂ) := by push_cast; ring
          rw [e, e2, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
            (div_nonneg hst.le (Complex.normSq_nonneg _))
        have hst1 : ρ ^ 2 ≤ ‖freeFourth_s ζ x * freeFourth_t ζ x‖ := by
          rw [norm_mul]
          exact c1.trans (le_mul_of_one_le_right (norm_nonneg _)
            ((by norm_num : (1 : ℝ) ≤ 17 / 10).trans (freeFourth_norm_t hζ hζ1' x)))
        have hAx : A1 x = ((E x * ((n : ℝ) * (L1 x).re) : ℝ) : ℂ) /
              (freeFourth_s ζ x * freeFourth_t ζ x) -
            (E x : ℂ) * (2 * (Real.sin x : ℂ) * (freeFourth_q ζ x + 2)) /
              (freeFourth_s ζ x ^ 3 * freeFourth_t ζ x ^ 3) := by
          have := hstne x
          have := (freeFourth_ne hζ x).1
          have := (freeFourth_ne hζ x).2.1
          rw [hA1]
          field_simp
        have hb1 : ‖((E x * ((n : ℝ) * (L1 x).re) : ℝ) : ℂ) /
              (freeFourth_s ζ x * freeFourth_t ζ x)‖ ≤
            -(E x * ((n : ℝ) * (L1 x).re) / ρ ^ 2) := by
          have h0 : E x * ((n : ℝ) * (L1 x).re) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (hE0 x).le (mul_nonpos_of_nonneg_of_nonpos hn'.le hre)
          rw [norm_div, Complex.norm_real, Real.norm_of_nonpos h0, ← neg_div]
          exact div_le_div_of_nonneg_left (neg_nonneg.2 h0) (by positivity) hst1
        have hb2 : ‖(E x : ℂ) * (2 * (Real.sin x : ℂ) * (freeFourth_q ζ x + 2)) /
              (freeFourth_s ζ x ^ 3 * freeFourth_t ζ x ^ 3)‖ ≤
            Real.sin x / Real.sqrt (ζ.re - (2 - 2 * Real.cos x)) ^ 3 := by
          have hq2 : ‖freeFourth_q ζ x + 2‖ ≤ 21 / 10 := by
            have hqn : ‖freeFourth_q ζ x‖ ≤ 1 / 10 := by
              obtain ⟨-, b2⟩ := hmem x hx'
              have h1' := Complex.norm_le_abs_re_add_abs_im (freeFourth_q ζ x)
              rw [freeFourth_q_re, freeFourth_q_im, abs_neg, abs_of_neg hζ] at h1'
              have h2' : |2 - 2 * Real.cos x - ζ.re| ≤ 1 / 100 := by
                rw [abs_le]
                constructor <;> linarith [Real.cos_le_one x, (hmem x hx').1]
              linarith
            have := norm_add_le (freeFourth_q ζ x) 2
            have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
            linarith
          have ht3 : 49 / 10 ≤ ‖freeFourth_t ζ x‖ ^ 3 :=
            le_trans (by norm_num)
              (pow_le_pow_left₀ (by norm_num) (freeFourth_norm_t hζ hζ1' x) 3)
          have hσ0 : 0 < Real.sqrt (ζ.re - (2 - 2 * Real.cos x)) := Real.sqrt_pos.2 (hpos x hx')
          rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hE0 x).le,
            Real.norm_of_nonneg hsinx, Complex.norm_ofNat]
          have hden : Real.sqrt (ζ.re - (2 - 2 * Real.cos x)) ^ 3 * (49 / 10) ≤
              ‖freeFourth_s ζ x‖ ^ 3 * ‖freeFourth_t ζ x‖ ^ 3 :=
            mul_le_mul c2 ht3 (by norm_num) (by positivity)
          rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hden) (pow_pos hσ0 3)]
          have hnum : E x * (2 * Real.sin x * ‖freeFourth_q ζ x + 2‖) ≤
              1 * (2 * Real.sin x * (21 / 10)) :=
            mul_le_mul (hE1 x) (mul_le_mul_of_nonneg_left hq2 (by linarith)) (by positivity)
              zero_le_one
          have h3' := mul_le_mul_of_nonneg_right hnum (pow_nonneg hσ0.le 3)
          have h4' := mul_le_mul_of_nonneg_left hden hsinx
          have h5' : 0 ≤ Real.sin x * Real.sqrt (ζ.re - (2 - 2 * Real.cos x)) ^ 3 :=
            mul_nonneg hsinx (pow_nonneg hσ0.le 3)
          linarith
        rw [hAx]
        exact (norm_sub_le _ _).trans (add_le_add hb1 hb2))
    refine h.trans ?_
    have h1' : (Real.sqrt (ζ.re - (2 - 2 * Real.cos r)))⁻¹ = 1 / ρ ^ 2 := by
      rw [hwr, sub_sub_cancel, hρ2, one_div]
    have h2' : 0 ≤ (Real.sqrt (ζ.re - (2 - 2 * Real.cos l)))⁻¹ := by positivity
    have h3' : E l / ρ ^ 2 ≤ 1 / ρ ^ 2 := div_le_div_of_nonneg_right (hE1 l) (by positivity)
    have h4' : 0 ≤ E r / ρ ^ 2 := div_nonneg (hE0 r).le (by positivity)
    have e : (2 : ℝ) / ρ ^ 2 = 1 / ρ ^ 2 + 1 / ρ ^ 2 := by ring
    rw [h1', e]
    linarith
  refine (hvdc φ A l r κ hlr hκ0 hφC hAC hlow).trans ?_
  have hsum : ‖A r‖ + ∫ x in l..r, ‖deriv A x‖ ≤ 3 / ρ ^ 2 := by
    have e : (3 : ℝ) / ρ ^ 2 = 1 / ρ ^ 2 + 2 / ρ ^ 2 := by ring
    rw [e]
    exact add_le_add hAr hvar
  have hn0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hsq20 : Real.sqrt 20 ≤ 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hκpow : κ ^ (-(1 / 2 : ℝ)) ≤ 5 * ρ ^ 3 / (Real.sqrt n * H) := by
    have e : Real.sqrt κ = Real.sqrt n * H / (Real.sqrt 20 * ρ ^ 3) := by
      rw [hκ, Real.sqrt_div (by positivity), Real.sqrt_mul hn'.le, Real.sqrt_sq hH0.le,
        Real.sqrt_mul (by norm_num), show ρ ^ 6 = (ρ ^ 3) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [Real.rpow_neg hκ0.le, ← Real.sqrt_eq_rpow, e, inv_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq20 (by positivity))
      (by positivity)
  have hfin : Cv * κ ^ (-(1 / 2 : ℝ)) * (‖A r‖ + ∫ x in l..r, ‖deriv A x‖) ≤
      Cv * (5 * ρ ^ 3 / (Real.sqrt n * H)) * (3 / ρ ^ 2) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hκpow hCv.le) hsum ?_ (by positivity)
    exact add_nonneg (norm_nonneg _)
      (intervalIntegral.integral_nonneg hlr fun _ _ => norm_nonneg _)
  refine hfin.trans_eq ?_
  field_simp
  ring

/-- Below the turning point: the dyadic pieces add up, from `V` upwards. -/
private lemma freeFourth_left : ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℂ, ζ.im < 0 → ‖ζ‖ ≤ 1 / 100 →
    9 / 10 * ‖ζ‖ ≤ ζ.re → ∀ (n : ℕ) (m : ℤ), 0 < n → ∀ V : ℝ, 0 < V → -2 * ζ.im ≤ V →
    V ≤ ζ.re →
    ‖∫ p in (0 : ℝ)..(2 * Real.arcsin (Real.sqrt (ζ.re - V) / 2)),
        Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p‖ ≤
      C / Real.sqrt (Real.sqrt ‖ζ‖ * n) := by
  obtain ⟨C₁, hC₁, hpiece⟩ := freeFourth_piece
  refine ⟨7 * C₁, by positivity, fun ζ hζ hζ1 ha n m hn V hV0 hV2 hVa => ?_⟩
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.2 fun h => by simp [h] at hζ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨H, hH⟩ : ∃ H, H = Real.sqrt ‖ζ‖ := ⟨_, rfl⟩
  have hH0 : 0 < H := hH ▸ Real.sqrt_pos.2 hζ0
  have hn0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  obtain ⟨K, hK⟩ : ∃ K, K = C₁ / (Real.sqrt n * H) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have hcont : Continuous fun p =>
      Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p :=
    (by fun_prop : Continuous fun p : ℝ => Complex.exp (((p * m : ℝ) : ℂ) * Complex.I)).mul
      (freeFourth_continuous_amp hζ n)
  have hzero : 2 * Real.arcsin (Real.sqrt (ζ.re - ζ.re) / 2) = 0 := by
    rw [sub_self, Real.sqrt_zero, zero_div, Real.arcsin_zero, mul_zero]
  have hρ : ∀ W : ℝ, W ≤ ζ.re → Real.sqrt (Real.sqrt W) ≤ Real.sqrt (Real.sqrt ζ.re) :=
    fun W hW => Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hW)
  have htwo : 7 / 6 ≤ Real.sqrt (Real.sqrt 2) := by
    refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
    norm_num
  have hpc : ∀ W : ℝ, V ≤ W → W ≤ ζ.re →
      ‖∫ p in (2 * Real.arcsin (Real.sqrt (ζ.re - min (2 * W) ζ.re) / 2))..
          (2 * Real.arcsin (Real.sqrt (ζ.re - W) / 2)),
          Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p‖ ≤
        K * Real.sqrt (Real.sqrt W) := by
    intro W hW hWa
    refine (hpiece ζ hζ hζ1 ha n m hn W (lt_of_lt_of_le hV0 hW) (hV2.trans hW) hWa).trans_eq ?_
    rw [hK, ← hH]
    ring
  have key : ∀ N : ℕ, ∀ W : ℝ, V ≤ W → W ≤ ζ.re → ζ.re ≤ 2 ^ N * W →
      ‖∫ p in (0 : ℝ)..(2 * Real.arcsin (Real.sqrt (ζ.re - W) / 2)),
          Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p‖ ≤
        K * (7 * Real.sqrt (Real.sqrt ζ.re) - 6 * Real.sqrt (Real.sqrt W)) := by
    have hbase : ∀ W : ℝ, W = ζ.re →
        ‖∫ p in (0 : ℝ)..(2 * Real.arcsin (Real.sqrt (ζ.re - W) / 2)),
            Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p‖ ≤
          K * (7 * Real.sqrt (Real.sqrt ζ.re) - 6 * Real.sqrt (Real.sqrt W)) := by
      intro W hW
      rw [hW, hzero, intervalIntegral.integral_same, norm_zero]
      exact mul_nonneg hK0.le (by linarith [Real.sqrt_nonneg (Real.sqrt ζ.re)])
    intro N
    induction N with
    | zero =>
      intro W _ hWa hN
      exact hbase W (le_antisymm hWa (by simpa using hN))
    | succ N ih =>
      intro W hW hWa hN
      rcases eq_or_lt_of_le hWa with h | h
      · exact hbase W h
      have hp := hpc W hW hWa
      have hW0 : 0 < W := lt_of_lt_of_le hV0 hW
      by_cases h2 : ζ.re ≤ 2 * W
      · rw [min_eq_right h2, hzero] at hp
        exact hp.trans (mul_le_mul_of_nonneg_left (by linarith [hρ W hWa]) hK0.le)
      · rw [not_le] at h2
        rw [min_eq_left h2.le] at hp
        have h3 := ih (2 * W) (by linarith) h2.le (le_of_le_of_eq hN (by rw [pow_succ]; ring))
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (b := 2 * Real.arcsin (Real.sqrt (ζ.re - 2 * W) / 2))
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
        refine (norm_add_le _ _).trans ((add_le_add h3 hp).trans ?_)
        have h4 : Real.sqrt (Real.sqrt (2 * W)) =
            Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt W) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (Real.sqrt_nonneg _)]
        have h5 := mul_le_mul_of_nonneg_right htwo (Real.sqrt_nonneg (Real.sqrt W))
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hK0.le
        rw [h4]
        linarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (ζ.re / V) (one_lt_two (α := ℝ))
  have h := key N V le_rfl hVa (by rw [div_lt_iff₀ hV0] at hN; exact hN.le)
  refine h.trans ?_
  rw [← hH]
  have h1 : Real.sqrt (Real.sqrt ζ.re) ≤ Real.sqrt H := by
    rw [hH]
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Complex.re_le_norm ζ))
  have h2 : K * (7 * Real.sqrt (Real.sqrt ζ.re) - 6 * Real.sqrt (Real.sqrt V)) ≤
      K * (7 * Real.sqrt H) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (Real.sqrt V)]) hK0.le
  refine h2.trans_eq ?_
  rw [hK, Real.sqrt_mul hH0.le]
  have h3 : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH0.le
  have h4 : 0 < Real.sqrt H := Real.sqrt_pos.2 hH0
  field_simp
  rw [sq, h3]

/-! ### The integral over one momentum -/

/-- Away from the band (`Re ζ ≤ 0` or `Im z` comparable with `|ζ|`) the root is damped for every
momentum. -/
private lemma freeFourth_damped {ζ : ℂ} (hζ : ζ.im < 0)
    (hcase : ¬(0 < ζ.re ∧ -ζ.im < ‖ζ‖ / 4)) (p : ℝ) :
    Real.sqrt ‖ζ‖ / 8 ≤ (freeFourth_s ζ p).re := by
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.2 fun h => by simp [h] at hζ
  obtain ⟨h1, -, h3, -⟩ := freeFourth_facts hζ p
  have hre := congrArg Complex.re h1
  rw [sq, Complex.mul_re, freeFourth_q_re] at hre
  have hsn : (freeFourth_s ζ p).re * (freeFourth_s ζ p).re +
      (freeFourth_s ζ p).im * (freeFourth_s ζ p).im = ‖freeFourth_q ζ p‖ := by
    rw [← h1, norm_pow, Complex.sq_norm, Complex.normSq_apply]
  have hqsq : ‖freeFourth_q ζ p‖ ^ 2 = (2 - 2 * Real.cos p - ζ.re) ^ 2 + ζ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, freeFourth_q_re, freeFourth_q_im]; ring
  have hζsq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hw : 0 ≤ 2 - 2 * Real.cos p := by linarith [Real.cos_le_one p]
  have hgoal : (Real.sqrt ‖ζ‖ / 8) ^ 2 ≤ (freeFourth_s ζ p).re ^ 2 := by
    have e : (Real.sqrt ‖ζ‖ / 8) ^ 2 = ‖ζ‖ / 64 := by
      rw [div_pow, Real.sq_sqrt hζ0.le]; norm_num
    rw [e]
    by_cases ha : ζ.re ≤ 0
    · have h4 : ‖ζ‖ ≤ ‖freeFourth_q ζ p‖ := by
        refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
        rw [hζsq, hqsq]
        have : (-ζ.re) ^ 2 ≤ (2 - 2 * Real.cos p - ζ.re) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith
      linarith
    · rw [not_le] at ha
      have hη : ‖ζ‖ / 4 ≤ -ζ.im := by
        by_contra hc
        exact hcase ⟨ha, not_le.1 hc⟩
      have haζ : ζ.re ≤ ‖ζ‖ := Complex.re_le_norm ζ
      have h4 : ‖ζ‖ - ζ.re - (2 - 2 * Real.cos p - ζ.re) ≤ ‖freeFourth_q ζ p‖ := by
        by_cases hc : ‖ζ‖ - ζ.re - (2 - 2 * Real.cos p - ζ.re) ≤ 0
        · exact hc.trans (norm_nonneg _)
        refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
        rw [hqsq]
        have h5 : -ζ.re ≤ 2 - 2 * Real.cos p - ζ.re := by linarith
        have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ ‖ζ‖ - ζ.re by linarith)
        nlinarith
      have h7 : ‖ζ‖ / 32 ≤ ‖ζ‖ - ζ.re := by
        have h8 : ‖ζ‖ ^ 2 / 16 ≤ ζ.im ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hη 2
          rw [neg_sq, div_pow] at this
          linarith
        have h9 : (‖ζ‖ - ζ.re) * (‖ζ‖ + ζ.re) = ζ.im ^ 2 := by
          linear_combination hζsq
        have h10 : (‖ζ‖ - ζ.re) * (‖ζ‖ + ζ.re) ≤ (‖ζ‖ - ζ.re) * (2 * ‖ζ‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h11 : ‖ζ‖ / 32 * (2 * ‖ζ‖) ≤ (‖ζ‖ - ζ.re) * (2 * ‖ζ‖) := by
          have e : ‖ζ‖ / 32 * (2 * ‖ζ‖) = ‖ζ‖ ^ 2 / 16 := by ring
          linarith
        exact le_of_mul_le_mul_right h11 (by positivity)
      linarith
  exact (abs_le_of_sq_le_sq' hgoal h3.le).2

/-- At the distance at most `2 Im`-scale below the turning point the root is damped. -/
private lemma freeFourth_damped_near {ζ : ℂ} (hζ : ζ.im < 0) {p : ℝ}
    (hb : |2 - 2 * Real.cos p - ζ.re| ≤ 2 * -ζ.im) :
    Real.sqrt (-ζ.im) / 4 ≤ (freeFourth_s ζ p).re := by
  have hη0 : 0 < -ζ.im := by linarith
  have hgsq : Real.sqrt (-ζ.im) ^ 2 = -ζ.im := Real.sq_sqrt hη0.le
  obtain ⟨h1, -, h3, -, -⟩ := freeFourth_facts hζ p
  have him := congrArg Complex.im h1
  rw [sq, Complex.mul_im, freeFourth_q_im] at him
  have hsim : (freeFourth_s ζ p).im ^ 2 ≤ 3 * -ζ.im := by
    have h5 : (freeFourth_s ζ p).im ^ 2 ≤ ‖freeFourth_q ζ p‖ := by
      rw [← h1, norm_pow, Complex.sq_norm, Complex.normSq_apply]
      linarith [sq_nonneg (freeFourth_s ζ p).re, sq (freeFourth_s ζ p).im]
    have h6 := Complex.norm_le_abs_re_add_abs_im (freeFourth_q ζ p)
    rw [freeFourth_q_re, freeFourth_q_im, abs_of_pos hη0] at h6
    linarith
  have h8 : (Real.sqrt (-ζ.im) / 4) ^ 2 ≤ (freeFourth_s ζ p).re ^ 2 := by
    have h9 : (-ζ.im) ^ 2 ≤ 4 * (freeFourth_s ζ p).re ^ 2 * (3 * -ζ.im) := by
      have e : -ζ.im = 2 * ((freeFourth_s ζ p).re * (freeFourth_s ζ p).im) := by
        linear_combination -him
      have h10 := mul_le_mul_of_nonneg_left hsim
        (show 0 ≤ 4 * (freeFourth_s ζ p).re ^ 2 by positivity)
      refine le_of_eq_of_le ?_ h10
      nth_rewrite 1 [e]
      ring
    have h11 : -ζ.im ≤ 12 * (freeFourth_s ζ p).re ^ 2 := by
      refine le_of_mul_le_mul_right ?_ hη0
      have e : 12 * (freeFourth_s ζ p).re ^ 2 * -ζ.im =
          4 * (freeFourth_s ζ p).re ^ 2 * (3 * -ζ.im) := by ring
      rw [e, ← sq]
      exact h9
    have e : (Real.sqrt (-ζ.im) / 4) ^ 2 = Real.sqrt (-ζ.im) ^ 2 / 16 := by ring
    rw [e, hgsq]
    linarith [sq_nonneg (freeFourth_s ζ p).re]
  exact (abs_le_of_sq_le_sq' h8 h3.le).2

/-- The part next to the turning point. -/
private lemma freeFourth_turn_bound {ζ : ℂ} (hζ : ζ.im < 0) (hζ1 : ‖ζ‖ ≤ 1 / 100)
    (ha : 9 / 10 * ‖ζ‖ ≤ ζ.re) {n : ℕ} (hn : 0 < n) (m : ℤ)
    (hsmall : 4 < Real.sqrt ‖ζ‖ * n) {τ : ℝ}
    (hτ : τ = max (2 * -ζ.im) (Real.sqrt ‖ζ‖ / n)) (hτζ : τ ≤ ‖ζ‖ / 2) :
    ‖∫ p in (2 * Real.arcsin (Real.sqrt (ζ.re - τ) / 2))..
        (2 * Real.arcsin (Real.sqrt ζ.re / 2)),
        Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p‖ ≤
      96 / Real.sqrt (Real.sqrt ‖ζ‖ * n) := by
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.2 fun h => by simp [h] at hζ
  have hζ1' : ‖ζ‖ ≤ 1 := hζ1.trans (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hη0 : 0 < -ζ.im := by linarith
  have ha0 : 0 < ζ.re := lt_of_lt_of_le (by positivity) ha
  have hτ0 : 0 < τ := hτ ▸ lt_max_of_lt_left (by linarith)
  have hτa : τ ≤ ζ.re := by linarith
  have hmid := freeFourth_middle hζ hζ1 ha hτ0.le hτζ
  have hrr : 2 * Real.arcsin (Real.sqrt (ζ.re - τ) / 2) ≤
      2 * Real.arcsin (Real.sqrt ζ.re / 2) := freeFourth_turn_mono (by linarith)
  obtain ⟨H, hH⟩ : ∃ H, H = Real.sqrt ‖ζ‖ := ⟨_, rfl⟩
  have hH0 : 0 < H := hH ▸ Real.sqrt_pos.2 hζ0
  rw [← hH] at hmid hsmall hτ ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Real.sqrt (H * n) := ⟨_, rfl⟩
  rw [← hY]
  have hY0 : 0 < Y := hY ▸ Real.sqrt_pos.2 (by positivity)
  have hYsq : Y ^ 2 = H * n := by rw [hY, Real.sq_sqrt (by positivity)]
  have hY2 : 2 ≤ Y := by
    rw [hY]; exact Real.le_sqrt_of_sq_le (by linarith)
  by_cases hcmp : 2 * -ζ.im ≤ H / n
  · have hτe : τ = H / n := by rw [hτ, max_eq_right hcmp]
    have h := freeFourth_abs hζ hζ1' n m (e := 1) hrr (fun p _ => by
      refine Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)
      have := (freeFourth_facts hζ p).2.2.1
      positivity)
    rw [one_mul] at h
    refine h.trans (hmid.trans ?_)
    have e : Real.sqrt τ / H = 1 / Y := by
      have h1 : Real.sqrt τ * Y = H := by
        have e2 : H / n * (H * n) = H ^ 2 := by
          field_simp
        rw [hτe, hY, ← Real.sqrt_mul (by positivity), e2, Real.sqrt_sq hH0.le]
      rw [div_eq_div_iff hH0.ne' hY0.ne', h1, one_mul]
    rw [mul_div_assoc, e, mul_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hY0.le
  · rw [not_le] at hcmp
    have hτe : τ = 2 * -ζ.im := by rw [hτ, max_eq_left hcmp.le]
    obtain ⟨g, hg⟩ : ∃ g, g = Real.sqrt (-ζ.im) := ⟨_, rfl⟩
    have hg0 : 0 < g := hg ▸ Real.sqrt_pos.2 hη0
    have hgsq : g ^ 2 = -ζ.im := by rw [hg, Real.sq_sqrt hη0.le]
    have h := freeFourth_abs hζ hζ1' n m (e := Real.exp (-((n : ℝ) * (g / 16)))) hrr
      (fun p hp => by
        have hb := freeFourth_between (c := ζ.re - τ) (c' := ζ.re) (p := p) (by linarith)
          (by linarith [(Complex.re_le_norm ζ).trans hζ1]) (by linarith) hp.1 hp.2
        have h12 := freeFourth_damped_near hζ (p := p) (by
          rw [abs_le]
          constructor <;> linarith [hb.1, hb.2])
        rw [← hg] at h12
        refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hn'.le))
        linarith)
    refine h.trans ((mul_le_mul_of_nonneg_left hmid (Real.exp_pos _).le).trans ?_)
    have hsτ : Real.sqrt τ ≤ 3 / 2 * g := by
      rw [hτe]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, hgsq]
      linarith
    have hexp : (n : ℝ) * (g / 16) * Real.exp (-((n : ℝ) * (g / 16))) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
      linarith [Real.add_one_le_exp ((n : ℝ) * (g / 16))]
    obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-((n : ℝ) * (g / 16))) := ⟨_, rfl⟩
    rw [← he] at hexp ⊢
    have he0 : 0 ≤ e := he ▸ (Real.exp_pos _).le
    have h1 : e * (4 * Real.sqrt τ / H) ≤ 96 / Y ^ 2 := by
      rw [hYsq, mul_div_assoc', div_le_div_iff₀ hH0 (by positivity)]
      have h2 : e * (4 * Real.sqrt τ) ≤ e * (6 * g) :=
        mul_le_mul_of_nonneg_left (by linarith) he0
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ H * n by positivity)
      have h4 : e * (6 * g) * (H * n) = 96 * H * ((n : ℝ) * (g / 16) * e) := by ring
      have h5 := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 96 * H by positivity)
      linarith
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) hY0, sq]
    have h7 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ Y by linarith) hY0.le
    linarith

/-- The band case: `Re ζ > 0` and `Im z < |ζ|/4`, past the range `|ζ|^{1/2} n ≤ 4`. -/
private lemma freeFourth_band : ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℂ, ζ.im < 0 → ‖ζ‖ ≤ 1 / 100 →
    0 < ζ.re → -ζ.im < ‖ζ‖ / 4 → ∀ (n : ℕ) (m : ℤ), 4 < Real.sqrt ‖ζ‖ * n →
    ‖∫ p in (0 : ℝ)..π, Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p‖ ≤
      C / Real.sqrt (Real.sqrt ‖ζ‖ * n) := by
  obtain ⟨CL, hCL, hleft⟩ := freeFourth_left
  refine ⟨CL + 104, by positivity, fun ζ hζ hζ1 ha0 hη n m hsmall => ?_⟩
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.2 fun h => by simp [h] at hζ
  have hη0 : 0 < -ζ.im := by linarith
  have hζsq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have ha : 9 / 10 * ‖ζ‖ ≤ ζ.re := by
    refine (abs_le_of_sq_le_sq' ?_ ha0.le).2
    have h8 : ζ.im ^ 2 ≤ (‖ζ‖ / 4) ^ 2 := by
      rw [← neg_sq]
      exact pow_le_pow_left₀ hη0.le hη.le 2
    nlinarith
  obtain ⟨H, hH⟩ : ∃ H, H = Real.sqrt ‖ζ‖ := ⟨_, rfl⟩
  have hH0 : 0 < H := hH ▸ Real.sqrt_pos.2 hζ0
  have hHsq : H ^ 2 = ‖ζ‖ := by rw [hH, Real.sq_sqrt hζ0.le]
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, mul_zero] at hsmall
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = max (2 * -ζ.im) (Real.sqrt ‖ζ‖ / n) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := hτ ▸ lt_max_of_lt_left (by linarith)
  have hτ2 : -2 * ζ.im ≤ τ := by
    rw [hτ, show -2 * ζ.im = 2 * -ζ.im by ring]; exact le_max_left _ _
  have hτζ : τ ≤ ‖ζ‖ / 2 := by
    rw [hτ, ← hH]
    refine max_le (by linarith) ?_
    rw [div_le_iff₀ hn', ← hHsq]
    have := mul_le_mul_of_nonneg_left (hH ▸ hsmall).le hH0.le
    have e : H ^ 2 / 2 * n = H * (H * n) / 2 := by ring
    linarith
  have hτa : τ ≤ ζ.re := by linarith
  have hcont : Continuous fun p =>
      Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p :=
    (by fun_prop : Continuous fun p : ℝ => Complex.exp (((p * m : ℝ) : ℂ) * Complex.I)).mul
      (freeFourth_continuous_amp hζ n)
  have hL := hleft ζ hζ hζ1 ha n m hn τ hτ0 hτ2 hτa
  have hM := freeFourth_turn_bound hζ hζ1 ha hn m hsmall hτ hτζ
  have hR := freeFourth_right hζ hζ1 ha hn m hsmall
  rw [← hH] at hL hM hR hsmall ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Real.sqrt (H * n) := ⟨_, rfl⟩
  rw [← hY] at hL hM ⊢
  have hY0 : 0 < Y := hY ▸ Real.sqrt_pos.2 (by positivity)
  have hYsq : Y ^ 2 = H * n := by rw [hY, Real.sq_sqrt (by positivity)]
  have hY2 : 2 ≤ Y := by
    rw [hY]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hRY : 15 / (H * n) ≤ 8 / Y := by
    rw [← hYsq, div_le_div_iff₀ (by positivity) hY0, sq]
    have h7 := mul_le_mul_of_nonneg_right hY2 hY0.le
    linarith
  have hsplit : ∫ p in (0 : ℝ)..π,
        Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p =
      (∫ p in (0 : ℝ)..(2 * Real.arcsin (Real.sqrt (ζ.re - τ) / 2)),
          Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p) +
        (∫ p in (2 * Real.arcsin (Real.sqrt (ζ.re - τ) / 2))..
            (2 * Real.arcsin (Real.sqrt ζ.re / 2)),
          Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p) +
        ∫ p in (2 * Real.arcsin (Real.sqrt ζ.re / 2))..π,
          Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  rw [hsplit]
  refine (norm_add₃_le).trans ((add_le_add (add_le_add hL hM) (hR.trans hRY)).trans_eq ?_)
  ring

/-- The integral of the plane kernel over half the period of one momentum:
`≤ C(1 + log(1/|ζ|))(1 + |ζ|^{1/2} n)^{−1/2}`. -/
private lemma freeFourth_main : ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℂ, ζ.im < 0 → ‖ζ‖ ≤ 1 / 100 →
    ∀ (n : ℕ) (m : ℤ),
    ‖∫ p in (0 : ℝ)..π, Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p‖ ≤
      C * (1 + Real.log (1 / ‖ζ‖)) / Real.sqrt (1 + Real.sqrt ‖ζ‖ * n) := by
  obtain ⟨CB, hCB, hband⟩ := freeFourth_band
  refine ⟨200 + 2 * CB, by positivity, fun ζ hζ hζ1 n m => ?_⟩
  have hπ := Real.pi_gt_three
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.2 fun h => by simp [h] at hζ
  have hζ1' : ‖ζ‖ ≤ 1 := hζ1.trans (by norm_num)
  obtain ⟨H, hH⟩ : ∃ H, H = Real.sqrt ‖ζ‖ := ⟨_, rfl⟩
  have hH0 : 0 < H := hH ▸ Real.sqrt_pos.2 hζ0
  have hH1 : H ≤ 1 / 10 := by
    rw [hH]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, hζ1.trans (by norm_num)⟩
  rw [← hH]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 1 + Real.log (1 / ‖ζ‖) := ⟨_, rfl⟩
  rw [← hΛ]
  have hΛ1 : 1 ≤ Λ := by
    have : 0 ≤ Real.log (1 / ‖ζ‖) := Real.log_nonneg (by rw [le_div_iff₀ hζ0]; linarith)
    linarith
  obtain ⟨X, hX⟩ : ∃ X, X = 1 + H * n := ⟨_, rfl⟩
  rw [← hX]
  have hX0 : 0 < X := by rw [hX]; positivity
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
  rw [le_div_iff₀ hsX]
  have htriv := freeFourth_trivial hζ hζ1
  rw [← hΛ] at htriv
  have hfin : ∀ a : ℝ, a ≤ (200 + 2 * CB) → a * Λ ≤ (200 + 2 * CB) * Λ := fun a ha =>
    mul_le_mul_of_nonneg_right ha (by linarith)
  by_cases hsmall : H * n ≤ 4
  · have h := freeFourth_abs hζ hζ1' n m (a := 0) (b := π) (e := 1) (by linarith) (fun p _ => by
      refine Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)
      have := (freeFourth_facts hζ p).2.2.1
      positivity)
    rw [one_mul] at h
    have h5 : Real.sqrt X ≤ 3 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by rw [hX]; linarith⟩
    refine (mul_le_mul (h.trans htriv) h5 hsX.le (by positivity)).trans ?_
    have := hfin 27 (by linarith)
    linarith
  rw [not_le] at hsmall
  have hn' : (0 : ℝ) < n := pos_of_mul_pos_right (by linarith) hH0.le
  by_cases hcase : 0 < ζ.re ∧ -ζ.im < ‖ζ‖ / 4
  swap
  · have h := freeFourth_abs hζ hζ1' n m (a := 0) (b := π)
      (e := Real.exp (-((n : ℝ) * (H / 32)))) (by linarith) (fun p _ => by
        refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hn'.le))
        have := freeFourth_damped hζ hcase p
        rw [← hH] at this
        linarith)
    have h5 : Real.exp (-((n : ℝ) * (H / 32))) * Real.sqrt X ≤ 4 := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h6 := Real.add_one_le_exp ((n : ℝ) * (H / 32) * 2)
      have h7 : Real.exp ((n : ℝ) * (H / 32) * 2) = Real.exp ((n : ℝ) * (H / 32)) ^ 2 := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [mul_pow, ← h7, hX]
      have : 0 ≤ H * n := by positivity
      linarith
    refine (mul_le_mul_of_nonneg_right (h.trans
      (mul_le_mul_of_nonneg_left htriv (Real.exp_pos _).le)) hsX.le).trans ?_
    have e : Real.exp (-((n : ℝ) * (H / 32))) * (9 * Λ) * Real.sqrt X =
        Real.exp (-((n : ℝ) * (H / 32))) * Real.sqrt X * (9 * Λ) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 9 * Λ by linarith)
    have := hfin 36 (by linarith)
    linarith
  · have htot := hband ζ hζ hζ1 hcase.1 hcase.2 n m (hH ▸ hsmall)
    rw [← hH] at htot
    obtain ⟨Y, hY⟩ : ∃ Y, Y = Real.sqrt (H * n) := ⟨_, rfl⟩
    rw [← hY] at htot
    have hY0 : 0 < Y := hY ▸ Real.sqrt_pos.2 (by positivity)
    have hYsq : Y ^ 2 = H * n := by rw [hY, Real.sq_sqrt (by positivity)]
    have hXY : Real.sqrt X ≤ 3 / 2 * Y := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, hYsq, hX]
      linarith
    refine (mul_le_mul htot hXY hsX.le (by positivity)).trans ?_
    have e : CB / Y * (3 / 2 * Y) = 3 / 2 * CB := by field_simp
    rw [e]
    have h1 := hfin (3 / 2 * CB) (by linarith)
    have h2 : 3 / 2 * CB ≤ 3 / 2 * CB * Λ := le_mul_of_one_le_right (by positivity) hΛ1
    linarith

/-! ### The plane kernel as an integral over one momentum -/

private lemma freeFourth_integral_char (n : ℤ) :
    ∫ p in (0 : ℝ)..2 * π, Complex.exp (((p * n : ℝ) : ℂ) * Complex.I) =
      if n = 0 then ((2 * π : ℝ) : ℂ) else 0 := by
  split_ifs with hn
  · subst hn
    simp [Complex.ofReal_mul]
  · have hc : (n : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 hn) Complex.I_ne_zero
    have e : ∀ p : ℝ, Complex.exp (((p * n : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((n : ℂ) * Complex.I * p) := fun p => by
      congr 1
      push_cast
      ring
    simp only [e]
    rw [integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have h1 : (n : ℂ) * Complex.I * ((2 * π : ℝ) : ℂ) = (n : ℂ) * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

/-- The Fourier coefficients of `(2 cos p − w)^{−1}`, `Im w > 0`, through the root `λ` of
`λ + λ^{−1} = w` in the unit disk. -/
private lemma freeFourth_coeff {w l : ℂ} (hw : 0 < w.im) (hl0 : l ≠ 0) (hl1 : ‖l‖ < 1)
    (hlw : l + l⁻¹ = w) (n : ℤ) :
    ∫ p in (0 : ℝ)..2 * π, Complex.exp (((p * n : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.cos p : ℝ) : ℂ) - w)⁻¹ =
      -((2 * π : ℝ) : ℂ) * l ^ n.natAbs / (l⁻¹ - l) := by
  have hne : ∀ p : ℝ, ((2 * Real.cos p : ℝ) : ℂ) - w ≠ 0 := fun p h => by
    have := congrArg Complex.im h
    rw [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at this
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℂ, c = fun k : ℤ => ∫ p in (0 : ℝ)..2 * π,
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (((2 * Real.cos p : ℝ) : ℂ) - w)⁻¹ :=
    ⟨_, rfl⟩
  have hcont : ∀ k : ℤ, Continuous fun p : ℝ =>
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (((2 * Real.cos p : ℝ) : ℂ) - w)⁻¹ :=
    fun k => (by fun_prop : Continuous fun p : ℝ =>
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I)).mul
      ((by fun_prop : Continuous fun p : ℝ => ((2 * Real.cos p : ℝ) : ℂ) - w).inv₀ hne)
  have hrec : ∀ k : ℤ, c (k + 1) + c (k - 1) - w * c k =
      if k = 0 then ((2 * π : ℝ) : ℂ) else 0 := fun k => by
    rw [hc, ← freeFourth_integral_char k]
    simp only
    have h12 : IntervalIntegrable (fun x : ℝ =>
        Complex.exp (((x * ((k + 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) *
            (((2 * Real.cos x : ℝ) : ℂ) - w)⁻¹ +
          Complex.exp (((x * ((k - 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) *
            (((2 * Real.cos x : ℝ) : ℂ) - w)⁻¹) volume 0 (2 * π) :=
      ((hcont _).add (hcont _)).intervalIntegrable _ _
    have h3 : IntervalIntegrable (fun x : ℝ => w *
        (Complex.exp (((x * (k : ℝ) : ℝ) : ℂ) * Complex.I) *
          (((2 * Real.cos x : ℝ) : ℂ) - w)⁻¹)) volume 0 (2 * π) :=
      (continuous_const.mul (hcont k)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((hcont _).intervalIntegrable _ _) ((hcont _).intervalIntegrable _ _),
      ← intervalIntegral.integral_sub h12 h3]
    refine intervalIntegral.integral_congr fun p _ => ?_
    have h1 : Complex.exp (((p * ((k + 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * Complex.exp ((p : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : Complex.exp (((p * ((k - 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * Complex.exp (-(p : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h3 : Complex.exp ((p : ℂ) * Complex.I) + Complex.exp (-(p : ℂ) * Complex.I) =
        ((2 * Real.cos p : ℝ) : ℂ) := by
      rw [← Complex.two_cos, ← Complex.ofReal_cos]
      push_cast
      ring
    simp only [h1, h2]
    have h4 := hne p
    obtain ⟨D, hD⟩ : ∃ D, D = ((2 * Real.cos p : ℝ) : ℂ) - w := ⟨_, rfl⟩
    rw [← hD] at h4 ⊢
    have h5 : Complex.exp ((p : ℂ) * Complex.I) + Complex.exp (-(p : ℂ) * Complex.I) - w = D := by
      rw [h3, hD]
    have h6 : D * D⁻¹ = 1 := mul_inv_cancel₀ h4
    linear_combination (Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * D⁻¹) * h5 +
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * h6
  have heven : ∀ k : ℤ, c (-k) = c k := fun k => by
    rw [hc]
    simp only
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * π)
      (fun p : ℝ => Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.cos p : ℝ) : ℂ) - w)⁻¹) (2 * π)
    rw [sub_self, sub_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun p _ => ?_
    have h1 : Complex.exp ((((2 * π - p) * k : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((p * ((-k : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
      have e : (((2 * π - p) * k : ℝ) : ℂ) * Complex.I =
          (k : ℂ) * (2 * π * Complex.I) + ((p * ((-k : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    simp only [h1, Real.cos_two_pi_sub]
  have hbound : ∀ k : ℤ, ‖c k‖ ≤ 2 * π / w.im := fun k => by
    rw [hc]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / w.im)
      fun p _ => ?_).trans_eq ?_
    · rw [norm_mul, freeFourth_norm_char, one_mul, norm_inv, one_div]
      refine inv_anti₀ hw ?_
      have h := Complex.abs_im_le_norm (((2 * Real.cos p : ℝ) : ℂ) - w)
      rwa [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hw] at h
    · rw [sub_zero, abs_of_pos Real.two_pi_pos]
      ring
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, d = fun k : ℕ => c (k + 1) - l * c k := ⟨_, rfl⟩
  have hstep : ∀ k : ℕ, l * d (k + 1) = d k := fun k => by
    have h := hrec ((k : ℤ) + 1)
    rw [ite_eq_right (by omega), add_sub_cancel_right] at h
    have h2 : l * l⁻¹ = 1 := mul_inv_cancel₀ hl0
    rw [hd]
    simp only [Nat.cast_add, Nat.cast_one]
    linear_combination l * h + (l * c ((k : ℤ) + 1)) * hlw.symm +
      (c ((k : ℤ) + 1) - l * c ((k : ℤ) + 1) * 0) * h2
  have hpow : ∀ k : ℕ, l ^ k * d k = d 0 := fun k => by
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih => rw [pow_succ, mul_assoc, hstep, ih]
  have hd0 : d 0 = 0 := by
    have hb : ∀ k : ℕ, ‖d 0‖ ≤ ‖l‖ ^ k * (2 * π / w.im + ‖l‖ * (2 * π / w.im)) := fun k => by
      rw [← hpow k, norm_mul, norm_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hd]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      exact add_le_add (hbound _) (mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _))
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg l) hl1).mul_const
      (2 * π / w.im + ‖l‖ * (2 * π / w.im))
    rw [zero_mul] at ht
    exact norm_le_zero_iff.1 (ge_of_tendsto' ht hb)
  have hsucc : ∀ k : ℕ, c (k + 1) = l * c k := fun k => by
    have h := hpow k
    rw [hd0, mul_eq_zero] at h
    have h2 : d k = 0 := h.resolve_left (pow_ne_zero _ hl0)
    rw [hd] at h2
    exact sub_eq_zero.1 h2
  have hnat : ∀ k : ℕ, c k = l ^ k * c 0 := fun k => by
    induction k with
    | zero => rw [pow_zero, one_mul, Nat.cast_zero]
    | succ k ih => rw [Nat.cast_add, Nat.cast_one, hsucc, ih, pow_succ]; ring
  have hgap : l⁻¹ - l ≠ 0 := fun h => by
    have h1 : l⁻¹ = l := sub_eq_zero.1 h
    have h2 : l * l = 1 := by
      nth_rewrite 2 [← h1]
      exact mul_inv_cancel₀ hl0
    have h3 := congrArg norm h2
    rw [norm_mul, norm_one] at h3
    have h4 := mul_lt_mul'' hl1 hl1 (norm_nonneg l) (norm_nonneg l)
    linarith
  have h0 : c 0 = -((2 * π : ℝ) : ℂ) / (l⁻¹ - l) := by
    have h := hrec 0
    rw [ite_eq_left rfl, zero_add, zero_sub, heven] at h
    have h1 : c 1 = l * c 0 := by simpa using hsucc 0
    rw [eq_div_iff hgap]
    linear_combination -h + 2 * h1 + (c 0) * hlw
  have habs : c n = c (n.natAbs : ℤ) := by
    rcases Int.natAbs_eq n with h | h
    · rw [← h]
    · rw [← heven (n.natAbs : ℤ), ← h]
  have hfin : c n = -((2 * π : ℝ) : ℂ) * l ^ n.natAbs / (l⁻¹ - l) := by
    rw [habs, hnat, h0]
    ring
  rw [hc] at hfin
  exact hfin

/-- The two momenta may be exchanged: `F(y₁, y₂) = F(y₂, y₁)`. -/
private lemma freeFourth_swap {z : ℂ} (hz : 0 < z.im) (y : ℤ × ℤ) :
    planeKernel z y = planeKernel z (y.2, y.1) := by
  unfold planeKernel torusAvg
  congr 1
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℂ, F = fun a b =>
      Complex.exp (Complex.I * ((a * y.1 + b * y.2 : ℝ) : ℂ)) *
        ((symbol (a, b) : ℂ) - z)⁻¹ := ⟨_, rfl⟩
  have hFc : Continuous (Function.uncurry F) := by
    have hne : ∀ p : ℝ × ℝ, (symbol p : ℂ) - z ≠ 0 := fun p h => by
      have := congrArg Complex.im h
      rw [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at this
      linarith
    have hs : Continuous symbol := by
      unfold symbol
      fun_prop
    have e : Function.uncurry F = fun p : ℝ × ℝ =>
        Complex.exp (Complex.I * ((p.1 * y.1 + p.2 * y.2 : ℝ) : ℂ)) *
          ((symbol p : ℂ) - z)⁻¹ := by
      rw [hF]
      rfl
    rw [e]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
        Complex.exp (Complex.I * ((p.1 * y.1 + p.2 * y.2 : ℝ) : ℂ))).mul
      (((Complex.continuous_ofReal.comp hs).sub continuous_const).inv₀ hne)
  have hswap := intervalIntegral_intervalIntegral_swap (F := F) (a := 0) (b := 2 * π) (c := 0)
    (d := 2 * π) ((hFc.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
  have e : ∀ a b : ℝ, Complex.exp (Complex.I * ((a * y.2 + b * y.1 : ℝ) : ℂ)) *
      ((symbol (a, b) : ℂ) - z)⁻¹ = F b a := fun a b => by
    have hs : symbol (a, b) = symbol (b, a) := by
      simp only [symbol]
      ring
    rw [hF]
    simp only [hs, add_comm (a * (y.2 : ℝ))]
  simp only [e]
  rw [← hswap, hF]

/-- The plane kernel near the edge with the second momentum integrated out. -/
private lemma freeFourth_repr {z : ℂ} (hz : 0 < z.im) (hz1 : ‖(4 : ℂ) - z‖ ≤ 1) (y : ℤ × ℤ) :
    planeKernel z y = -(((2 * π : ℝ) : ℂ))⁻¹ * ∫ p in (0 : ℝ)..2 * π,
      Complex.exp (((p * y.1 : ℝ) : ℂ) * Complex.I) * freeFourth_amp (4 - z) y.2.natAbs p := by
  obtain ⟨ζ, hζdef⟩ : ∃ ζ, ζ = 4 - z := ⟨_, rfl⟩
  have hζ : ζ.im < 0 := by
    have h4 : (4 : ℂ).im = 0 := by norm_num
    rw [hζdef, Complex.sub_im, h4]
    linarith
  have hζ1 : ‖ζ‖ ≤ 1 := hζdef ▸ hz1
  rw [← hζdef]
  have hinner : ∀ p₁ : ℝ, (∫ p₂ in (0 : ℝ)..2 * π,
        Complex.exp (Complex.I * ((p₁ * y.1 + p₂ * y.2 : ℝ) : ℂ)) *
          ((symbol (p₁, p₂) : ℂ) - z)⁻¹) =
      -((2 * π : ℝ) : ℂ) * (Complex.exp (((p₁ * y.1 : ℝ) : ℂ) * Complex.I) *
        freeFourth_amp ζ y.2.natAbs p₁) := by
    intro p₁
    obtain ⟨hl0, hlw, hgap⟩ := freeFourth_lam_facts hζ p₁
    have hw : 0 < (z - ((2 * Real.cos p₁ : ℝ) : ℂ)).im := by
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact hz
    have hl1 : ‖freeFourth_lam ζ p₁‖ < 1 := by
      refine (freeFourth_norm_lam hζ hζ1 p₁).trans_lt (Real.exp_lt_one_iff.2 ?_)
      have := (freeFourth_facts hζ p₁).2.2.1
      linarith
    have hlw' : freeFourth_lam ζ p₁ + (freeFourth_lam ζ p₁)⁻¹ =
        z - ((2 * Real.cos p₁ : ℝ) : ℂ) := by
      rw [hlw, freeFourth_q, hζdef]
      push_cast
      ring
    have h := freeFourth_coeff hw hl0 hl1 hlw' y.2
    have e : ∀ p₂ : ℝ, Complex.exp (Complex.I * ((p₁ * y.1 + p₂ * y.2 : ℝ) : ℂ)) *
          ((symbol (p₁, p₂) : ℂ) - z)⁻¹ =
        Complex.exp (((p₁ * y.1 : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((p₂ * y.2 : ℝ) : ℂ) * Complex.I) *
            (((2 * Real.cos p₂ : ℝ) : ℂ) - (z - ((2 * Real.cos p₁ : ℝ) : ℂ)))⁻¹) := fun p₂ => by
      have h1 : (symbol (p₁, p₂) : ℂ) - z =
          ((2 * Real.cos p₂ : ℝ) : ℂ) - (z - ((2 * Real.cos p₁ : ℝ) : ℂ)) := by
        simp only [symbol]
        push_cast
        ring
      rw [h1, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, h, hgap, freeFourth_amp]
    ring
  unfold planeKernel torusAvg
  simp only [hinner]
  rw [intervalIntegral.integral_const_mul]
  have h2π : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have e : ((2 * π : ℝ) : ℂ) = 2 * (π : ℂ) := by push_cast; ring
  rw [e, ← mul_assoc]
  congr 1
  field_simp

/-- The plane kernel of §17.2 near the edge, at every site:
`|F(y)| ≤ C(1 + log(1/|4 − z|))(1 + |4 − z|^{1/2}|y|)^{−1/2}`. -/
private lemma freeFourth_plane : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → ‖(4 : ℂ) - z‖ ≤ 1 / 100 →
    ∀ y : ℤ × ℤ, ‖planeKernel z y‖ ≤ C * (1 + Real.log (1 / ‖(4 : ℂ) - z‖)) *
      (Real.sqrt (1 + Real.sqrt ‖(4 : ℂ) - z‖ * ((|y.1| + |y.2| : ℤ) : ℝ)))⁻¹ := by
  obtain ⟨C, hC, h⟩ := freeFourth_main
  refine ⟨2 * C, by positivity, fun z hz hz1 y => ?_⟩
  wlog hy : y.1.natAbs ≤ y.2.natAbs generalizing y with H
  · have := H (y.2, y.1) (le_of_not_ge hy)
    rw [freeFourth_swap hz y]
    simpa only [add_comm |y.2|] using this
  have hπ := Real.pi_gt_three
  have hz1' : ‖(4 : ℂ) - z‖ ≤ 1 := hz1.trans (by norm_num)
  obtain ⟨ζ, hζdef⟩ : ∃ ζ, ζ = 4 - z := ⟨_, rfl⟩
  have hζ : ζ.im < 0 := by
    have h4 : (4 : ℂ).im = 0 := by norm_num
    rw [hζdef, Complex.sub_im, h4]
    linarith
  rw [freeFourth_repr hz hz1' y, ← hζdef]
  have hζ1 : ‖ζ‖ ≤ 1 / 100 := hζdef ▸ hz1
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.2 fun h => by simp [h] at hζ
  obtain ⟨n, hn⟩ : ∃ n, n = y.2.natAbs := ⟨_, rfl⟩
  rw [← hn]
  obtain ⟨B, hB⟩ : ∃ B, B = C * (1 + Real.log (1 / ‖ζ‖)) /
      Real.sqrt (1 + Real.sqrt ‖ζ‖ * n) := ⟨_, rfl⟩
  have hcont : ∀ m : ℤ, Continuous fun p : ℝ =>
      Complex.exp (((p * m : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p := fun m =>
    (by fun_prop : Continuous fun p : ℝ => Complex.exp (((p * m : ℝ) : ℂ) * Complex.I)).mul
      (freeFourth_continuous_amp hζ n)
  have hfold : ∫ p in (0 : ℝ)..2 * π,
        Complex.exp (((p * y.1 : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p =
      (∫ p in (0 : ℝ)..π,
          Complex.exp (((p * y.1 : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p) +
        ∫ p in (0 : ℝ)..π,
          Complex.exp (((p * ((-y.1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π)
      ((hcont _).intervalIntegrable _ _) ((hcont _).intervalIntegrable _ _)]
    congr 1
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π)
      (fun p : ℝ => Complex.exp (((p * y.1 : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p) (2 * π)
    rw [sub_zero, show 2 * π - π = π by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun p _ => ?_
    have h1 : Complex.exp ((((2 * π - p) * y.1 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((p * ((-y.1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
      have e : (((2 * π - p) * y.1 : ℝ) : ℂ) * Complex.I =
          (y.1 : ℂ) * (2 * π * Complex.I) + ((p * ((-y.1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    have h2 : freeFourth_amp ζ n (2 * π - p) = freeFourth_amp ζ n p := by
      simp only [freeFourth_amp, freeFourth_lam, freeFourth_s, freeFourth_t, freeFourth_q,
        Real.cos_two_pi_sub]
    simp only [h1, h2]
  have h1 := h ζ hζ hζ1 n y.1
  have h2 := h ζ hζ hζ1 n (-y.1)
  rw [← hB] at h1 h2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans h1
  have hmain : ‖-(((2 * π : ℝ) : ℂ))⁻¹ * ∫ p in (0 : ℝ)..2 * π,
      Complex.exp (((p * y.1 : ℝ) : ℂ) * Complex.I) * freeFourth_amp ζ n p‖ ≤ B := by
    rw [norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg
      Real.two_pi_pos.le, hfold, inv_mul_le_iff₀ Real.two_pi_pos]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 2 * π by linarith) hB0
    linarith
  refine hmain.trans ?_
  have hL : 0 ≤ 1 + Real.log (1 / ‖ζ‖) := by
    have : 0 ≤ Real.log (1 / ‖ζ‖) := Real.log_nonneg (by rw [le_div_iff₀ hζ0]; linarith)
    linarith
  have hsum : ((|y.1| + |y.2| : ℤ) : ℝ) ≤ 2 * n := by
    have h3 : |y.1| + |y.2| ≤ 2 * (n : ℤ) := by
      rw [hn, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      omega
    exact_mod_cast h3
  have hsum0 : (0 : ℝ) ≤ ((|y.1| + |y.2| : ℤ) : ℝ) := by
    exact_mod_cast add_nonneg (abs_nonneg y.1) (abs_nonneg y.2)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((|y.1| + |y.2| : ℤ) : ℝ) := ⟨_, rfl⟩
  rw [← hT] at hsum hsum0 ⊢
  have hX : 0 < 1 + Real.sqrt ‖ζ‖ * T := by positivity
  have hsq : Real.sqrt (1 + Real.sqrt ‖ζ‖ * T) ≤ 2 * Real.sqrt (1 + Real.sqrt ‖ζ‖ * n) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg ‖ζ‖)
    have : 0 ≤ Real.sqrt ‖ζ‖ * n := by positivity
    linarith
  have hsn : 0 < Real.sqrt (1 + Real.sqrt ‖ζ‖ * n) := Real.sqrt_pos.2 (by positivity)
  rw [hB, ← div_eq_mul_inv, div_le_div_iff₀ hsn (Real.sqrt_pos.2 hX)]
  have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ C * (1 + Real.log (1 / ‖ζ‖)) by positivity)
  linarith

/-! ### Sums over the periodic square -/

private lemma freeFourth_sum_sq {A H : ℝ} (hA : 0 < A) (hH : 0 < H) (N : ℕ) :
    (∀ k : ℕ, A + H * k ≠ 0) ∧
      ∑ k ∈ Finset.range (N + 1), ((A + H * k) ^ 2)⁻¹ ≤ (A ^ 2)⁻¹ + (H * A)⁻¹ := by
  refine ⟨fun k => (show 0 < A + H * k by positivity).ne', ?_⟩
  have key : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), ((A + H * k) ^ 2)⁻¹ ≤
      (A ^ 2)⁻¹ + H⁻¹ * (A⁻¹ - (A + H * N)⁻¹) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h1 : 0 < A + H * N := by positivity
      have h2 : 0 < A + H * ((N + 1 : ℕ) : ℝ) := by positivity
      have h3 : ((A + H * ((N + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤
          H⁻¹ * ((A + H * N)⁻¹ - (A + H * ((N + 1 : ℕ) : ℝ))⁻¹) := by
        have e : H⁻¹ * ((A + H * N)⁻¹ - (A + H * ((N + 1 : ℕ) : ℝ))⁻¹) =
            ((A + H * N) * (A + H * ((N + 1 : ℕ) : ℝ)))⁻¹ := by
          push_cast at h2 ⊢
          field_simp
          ring
        rw [e, sq]
        refine inv_anti₀ (mul_pos h1 h2) (mul_le_mul_of_nonneg_right ?_ h2.le)
        push_cast
        linarith
      have e : H⁻¹ * (A⁻¹ - (A + H * ((N + 1 : ℕ) : ℝ))⁻¹) =
          H⁻¹ * (A⁻¹ - (A + H * N)⁻¹) +
            H⁻¹ * ((A + H * N)⁻¹ - (A + H * ((N + 1 : ℕ) : ℝ))⁻¹) := by ring
      rw [e]
      linarith
  refine (key N).trans (add_le_add le_rfl ?_)
  rw [mul_inv]
  refine mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (by positivity)
  positivity

private lemma freeFourth_sum_inv {H : ℝ} (hH : 0 < H) (N : ℕ) :
    (∀ k : ℕ, 1 + H * k ≠ 0) ∧
      ∑ k ∈ Finset.range (N + 1), (1 + H * k)⁻¹ ≤ 1 + Real.log (1 + H * N) / H := by
  refine ⟨fun k => (show 0 < 1 + H * k by positivity).ne', ?_⟩
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < 1 + H * N := by positivity
    have h2 : 0 < 1 + H * ((N + 1 : ℕ) : ℝ) := by positivity
    have h3 : (1 + H * ((N + 1 : ℕ) : ℝ))⁻¹ ≤
        (Real.log (1 + H * ((N + 1 : ℕ) : ℝ)) - Real.log (1 + H * N)) / H := by
      have h4 := Real.log_le_sub_one_of_pos (div_pos h1 h2)
      rw [Real.log_div h1.ne' h2.ne'] at h4
      have e : (1 + H * N) / (1 + H * ((N + 1 : ℕ) : ℝ)) - 1 =
          -(H * (1 + H * ((N + 1 : ℕ) : ℝ))⁻¹) := by
        push_cast at h2 ⊢
        field_simp
        ring
      rw [le_div_iff₀ hH]
      linarith
    have e : Real.log (1 + H * ((N + 1 : ℕ) : ℝ)) / H = Real.log (1 + H * N) / H +
        (Real.log (1 + H * ((N + 1 : ℕ) : ℝ)) - Real.log (1 + H * N)) / H := by ring
    linarith

private lemma freeFourth_sum_two {H : ℝ} (hH : 0 < H) (hH1 : H ≤ 1) (N : ℕ) :
    (∀ j k : ℕ, 1 + H * (j + k) ≠ 0) ∧
      ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), ((1 + H * (j + k)) ^ 2)⁻¹ ≤
        2 / H ^ 2 * (1 + Real.log (1 + H * N)) := by
  refine ⟨fun j k => (show 0 < 1 + H * (j + k) by positivity).ne', ?_⟩
  have hin : ∀ j : ℕ, ∑ k ∈ Finset.range (N + 1), ((1 + H * (j + k)) ^ 2)⁻¹ ≤
      2 / H * (1 + H * j)⁻¹ := by
    intro j
    have hA : 0 < 1 + H * j := by positivity
    have hA1 : 1 ≤ 1 + H * j := by
      have : 0 ≤ H * j := by positivity
      linarith
    have e : ∀ k : ℕ, (1 + H * ((j : ℝ) + k)) = 1 + H * j + H * k := fun k => by ring
    simp only [e]
    refine (freeFourth_sum_sq hA hH N).2.trans ?_
    have h1 : ((1 + H * j) ^ 2)⁻¹ ≤ H⁻¹ * (1 + H * j)⁻¹ := by
      rw [sq, mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hA.le)
      exact (inv_le_one_of_one_le₀ hA1).trans ((one_le_inv₀ hH).2 hH1)
    have e2 : 2 / H * (1 + H * j)⁻¹ = H⁻¹ * (1 + H * j)⁻¹ + (H * (1 + H * j))⁻¹ := by
      rw [mul_inv]; ring
    linarith
  refine (Finset.sum_le_sum fun j _ => hin j).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (freeFourth_sum_inv hH N).2 (by positivity)).trans ?_
  have hlog : 0 ≤ Real.log (1 + H * N) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have e : 2 / H ^ 2 * (1 + Real.log (1 + H * N)) =
      2 / H * (H⁻¹ + Real.log (1 + H * N) / H) := by
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
  exact (one_le_inv₀ hH).2 hH1

private lemma freeFourth_sum_zmod {l : ℕ} [NeZero l] (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ j : ZMod l, f j.valMinAbs.natAbs ≤ 2 * ∑ k ∈ Finset.range (l + 1), f k := by
  have h1 : ∀ j : ZMod l, f j.valMinAbs.natAbs ≤ f j.val + f (l - j.val) := fun j => by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    rcases min_choice j.val (l - j.val) with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (hf _)
    · exact le_add_of_nonneg_left (hf _)
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  have h2 : ∀ g : ℕ → ℝ, ∑ j : ZMod l, g j.val = ∑ k ∈ Finset.range l, g k := by
    intro g
    obtain ⟨k, hk⟩ : ∃ k, l = k + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne l)
    subst hk
    exact Fin.sum_univ_eq_sum_range g (k + 1)
  rw [Finset.sum_add_distrib, h2 f, h2 (fun v => f (l - v)), two_mul]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_succ l)) fun k _ _ => hf k) ?_
  have h3 : ∑ k ∈ Finset.range l, f (l - k) = ∑ k ∈ Finset.range l, f (k + 1) := by
    rw [← Finset.sum_range_reflect (fun k => f (k + 1)) l]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    congr 1
    omega
  rw [h3, Finset.sum_range_succ']
  exact le_add_of_nonneg_right (hf 0)

private lemma freeFourth_sum_site {l : ℕ} [NeZero l] {H : ℝ} (hH : 0 < H) (hH1 : H ≤ 1) :
    (∀ x : Site l, 1 + H * ((x.1.valMinAbs.natAbs : ℝ) + x.2.valMinAbs.natAbs) ≠ 0) ∧
      ∑ x : Site l, ((1 + H * ((x.1.valMinAbs.natAbs : ℝ) + x.2.valMinAbs.natAbs)) ^ 2)⁻¹ ≤
        8 / H ^ 2 * (1 + Real.log (1 + H * l)) := by
  refine ⟨fun x => (show 0 < 1 + H * ((x.1.valMinAbs.natAbs : ℝ) + x.2.valMinAbs.natAbs) by
    positivity).ne', ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → ℝ, F = fun j k : ℕ => ((1 + H * ((j : ℝ) + k)) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hF0 : ∀ j k, 0 ≤ F j k := fun j k => by
    rw [hF]; exact inv_nonneg.2 (sq_nonneg _)
  have e : ∑ x : Site l, ((1 + H * ((x.1.valMinAbs.natAbs : ℝ) + x.2.valMinAbs.natAbs)) ^ 2)⁻¹ =
      ∑ a : ZMod l, ∑ b : ZMod l, F a.valMinAbs.natAbs b.valMinAbs.natAbs := by
    rw [hF]
    exact Fintype.sum_prod_type _
  have h1 : ∀ a : ZMod l, ∑ b : ZMod l, F a.valMinAbs.natAbs b.valMinAbs.natAbs ≤
      2 * ∑ k ∈ Finset.range (l + 1), F a.valMinAbs.natAbs k := fun a =>
    freeFourth_sum_zmod (fun k => F a.valMinAbs.natAbs k) (hF0 _)
  have h2 : ∑ a : ZMod l, ∑ k ∈ Finset.range (l + 1), F a.valMinAbs.natAbs k ≤
      2 * ∑ j ∈ Finset.range (l + 1), ∑ k ∈ Finset.range (l + 1), F j k :=
    freeFourth_sum_zmod (fun j => ∑ k ∈ Finset.range (l + 1), F j k)
      fun j => Finset.sum_nonneg fun k _ => hF0 j k
  have h3 := (freeFourth_sum_two hH hH1 l).2
  rw [e]
  refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
  rw [← Finset.mul_sum]
  have h4 : ∑ j ∈ Finset.range (l + 1), ∑ k ∈ Finset.range (l + 1), F j k ≤
      2 / H ^ 2 * (1 + Real.log (1 + H * l)) := by rw [hF]; exact h3
  have e2 : 8 / H ^ 2 * (1 + Real.log (1 + H * l)) =
      2 * (2 * (2 / H ^ 2 * (1 + Real.log (1 + H * l)))) := by ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h4 (by norm_num)))
    (by norm_num)

/-! ### The initial fourth moment -/

/-- `J(0)` is the supremum over `a` of `γuY^{−3}∑_b |F_{ab}|⁴` (§17.2). -/
private lemma freeFourth_J0_le {L : ℕ} [NeZero L] {u γ E S : ℝ} {m : ℂ} (hu : 0 < u) (hγ : 0 < γ)
    (hm : 0 < m.im) (hz : 0 < (freeZ γ E m).im)
    (h : ∀ a : Site L, γ * u / m.im ^ 3 * ∑ b, ‖freeKernel L (freeZ γ E m) a b‖ ^ 4 ≤ S) :
    freeJ0 L u γ E m ≤ S := by
  obtain ⟨d, hd⟩ : ∃ d, d = clData (l := L) E u γ m.im (0, 0) (fun _ => m) := ⟨_, rfl⟩
  have hy : ∀ a : Site L, d.y a = 1 := fun a => by
    rw [hd]
    change (m / (m.im : ℂ)).im = 1
    rw [Complex.div_ofReal_im, div_self hm.ne']
  have hβ : d.β = m.im ^ 2 * γ := by
    rw [hd]
    change m.im ^ 2 * remVar γ 0 = m.im ^ 2 * γ
    simp [remVar]
  have hmm : d.m = u / m.im := by rw [hd]; rfl
  have hG : d.G = ((m.im⁻¹ : ℝ) : ℂ) • freeKernel L (freeZ γ E m) := by
    have hpencil : fieldPencil (respHam (0 : Site L → ℝ)) E (remVar γ 0) (fun _ => m) =
        hopping L - freeZ γ E m • (1 : Matrix (Site L) (Site L) ℂ) := by
      have h0 : respHam (0 : Site L → ℝ) = hopping L := by simp [respHam]
      have h1 : remVar γ 0 = γ := by simp [remVar]
      have h2 : diagonal (fun _ : Site L => m) = m • (1 : Matrix (Site L) (Site L) ℂ) :=
        (smul_one_eq_diagonal m).symm
      rw [fieldPencil, h0, h1, h2, smul_smul, freeZ, add_smul, sub_sub]
    rw [hd]
    change ((m.im⁻¹ : ℝ) : ℂ) •
      (fieldPencil (respHam (0 : Site L → ℝ)) E (remVar γ 0) (fun _ => m))⁻¹ = _
    rw [hpencil, Matrix.inv_eq_right_inv (hopping_sub_smul_mul_freeKernel _ hz.ne')]
  have hh : d.h = m.im ^ 3 * γ / u := by
    have := hm.ne'
    rw [RespData.h, hβ, hmm]
    field_simp
  have hterm : ∀ a b : Site L, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 =
      γ * u / m.im ^ 3 * ‖freeKernel L (freeZ γ E m) a b‖ ^ 4 := by
    intro a b
    have hC : ‖d.C a b‖ = m.im * γ * ‖freeKernel L (freeZ γ E m) a b‖ := by
      simp only [RespData.C, Matrix.of_apply, hy, Real.sqrt_one, Complex.ofReal_one, mul_one, hG,
        hβ, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real]
      rw [Real.norm_of_nonneg (sq_nonneg m.im), Real.norm_of_nonneg hγ.le,
        Real.norm_of_nonneg (inv_nonneg.2 hm.le)]
      have := hm.ne'
      field_simp
    have := hm.ne'
    have := hu.ne'
    have := hγ.ne'
    rw [mul_zero, pow_zero, mul_one, RespData.D, RespData.mass, RespData.mass, hy, hy, one_pow,
      mul_one, hC, hh, hmm]
    field_simp
  change (clData (l := L) E u γ m.im (0, 0) (fun _ => m)).J 0 ≤ S
  rw [← hd, RespData.J]
  refine ciSup_le fun a => ?_
  simp only [hterm]
  rw [← Finset.mul_sum]
  exact h a

/-- The product `γu` is small: `γ = 1/(M(1 − e^{−T}))` and `u = Md + (log M)/(4π)`. -/
private lemma freeFourth_product {B u M T d : ℝ} (hP : EdgeParams B (1 / 1000) u M T d)
    (hM1 : 1 ≤ M) (hu : 1000 ≤ u) : edgeVar M T * u ≤ 1 / 300 := by
  have hπ := Real.pi_gt_three
  have hM0 : 0 < M := by linarith
  have hdd : d ≤ 1 / 1000 := hP.2.2.1
  have hu0 : 0 ≤ u := by linarith
  obtain ⟨-, g2⟩ := edgeDefs_var_bounds hM0 hP.2.2.2.1
  have hu' : u = M * d + Real.log M / (4 * π) := hP.2.2.2.2.1
  have hlog0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have h3 : M * d ≤ M * (1 / 1000) := mul_le_mul_of_nonneg_left hdd hM0.le
  have huM : u ≤ M := by
    have h1 : Real.log M ≤ M := (Real.log_le_sub_one_of_pos hM0).trans (by linarith)
    have h2 : Real.log M / (4 * π) ≤ M / 12 := div_le_div₀ hM0.le h1 (by norm_num) (by linarith)
    linarith
  have hM3 : 1000 ≤ M := hu.trans huM
  have hlog : Real.log M ≤ 7 * M / 1000 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < M / 1000 by positivity)
    rw [Real.log_div hM0.ne' (by norm_num)] at h1
    have h2 : Real.log 1000 ≤ 7 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h4 : (2.7 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 7
      rw [← Real.exp_natCast_mul] at h4
      norm_num at h4 ⊢
      linarith
    linarith
  have h4 : Real.log M / (4 * π) ≤ 7 * M / 1000 / 12 :=
    div_le_div₀ (by positivity) hlog (by norm_num) (by linarith)
  have h5 : u ≤ M * (19 / 12000) := by linarith
  have h6 : edgeVar M T * u ≤ 2 / M * (M * (19 / 12000)) := mul_le_mul g2 h5 hu0 (by positivity)
  have h7 : 2 / M * (M * (19 / 12000)) = 19 / 6000 := by
    field_simp
    ring
  linarith

/-- The sum of the fourth powers of the periodic kernel over the square, from the plane bound and
the periodisation error. -/
private lemma freeFourth_sum_kernel {l : ℕ} [NeZero l] {z : ℂ} {H K ε : ℝ}
    (hH0 : 0 < H) (hH1 : H ≤ 1) (hK0 : 0 ≤ K)
    (hplane : ∀ y : ℤ × ℤ, ‖planeKernel z y‖ ≤
      K * (Real.sqrt (1 + H * ((|y.1| + |y.2| : ℤ) : ℝ)))⁻¹)
    (herr : ∀ y : ℤ × ℤ, 2 * |y.1| ≤ l → 2 * |y.2| ≤ l →
      ‖freeKernel l z ((y.1 : ZMod l), (y.2 : ZMod l)) 0 - planeKernel z y‖ ≤ ε) :
    ∑ x : Site l, ‖freeKernel l z x 0‖ ^ 4 ≤
      8 * (K ^ 4 * (8 / H ^ 2 * (1 + Real.log (1 + H * l)))) + 8 * ((l : ℝ) ^ 2 * ε ^ 4) := by
  have hpoint : ∀ x : Site l, ‖freeKernel l z x 0‖ ^ 4 ≤
      8 * (K ^ 4 * ((1 + H * ((x.1.valMinAbs.natAbs : ℝ) + x.2.valMinAbs.natAbs)) ^ 2)⁻¹) +
        8 * ε ^ 4 := by
    intro x
    obtain ⟨y, hy⟩ : ∃ y : ℤ × ℤ, y = (x.1.valMinAbs, x.2.valMinAbs) := ⟨_, rfl⟩
    have hyx : ((y.1 : ZMod l), (y.2 : ZMod l)) = x := by
      rw [hy]; exact Prod.ext (ZMod.coe_valMinAbs _) (ZMod.coe_valMinAbs _)
    have hy2 : ∀ j : ZMod l, 2 * |j.valMinAbs| ≤ (l : ℤ) := fun j => by
      have h := ZMod.natAbs_valMinAbs_le j
      rw [Int.abs_eq_natAbs]
      omega
    have h1 := herr y (hy ▸ hy2 _) (hy ▸ hy2 _)
    rw [hyx] at h1
    have h2 := hplane y
    obtain ⟨X, hX⟩ : ∃ X, X = 1 + H * ((x.1.valMinAbs.natAbs : ℝ) + x.2.valMinAbs.natAbs) :=
      ⟨_, rfl⟩
    have hXy : 1 + H * ((|y.1| + |y.2| : ℤ) : ℝ) = X := by
      have e : ∀ a : ℤ, ((|a| : ℤ) : ℝ) = (a.natAbs : ℝ) := fun a => by
        rw [Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hX, hy]
      simp only [Int.cast_add, e]
    rw [hXy] at h2
    have hX0 : 0 < X := by rw [hX]; positivity
    rw [← hX]
    have h4 : ‖freeKernel l z x 0‖ ≤ K * (Real.sqrt X)⁻¹ + ε := by
      have h5 := norm_le_norm_add_norm_sub' (freeKernel l z x 0) (planeKernel z y)
      linarith
    have h6 : (K * (Real.sqrt X)⁻¹) ^ 4 = K ^ 4 * (X ^ 2)⁻¹ := by
      rw [mul_pow, inv_pow, show Real.sqrt X ^ 4 = (Real.sqrt X ^ 2) ^ 2 by ring,
        Real.sq_sqrt hX0.le]
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans h1
    have h7 := add_pow_le (show 0 ≤ K * (Real.sqrt X)⁻¹ by positivity) hε0 4
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 4).trans (h7.trans_eq ?_)
    rw [h6]
    ring
  refine (Finset.sum_le_sum fun x _ => hpoint x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  rw [hcard]
  have h1 := (freeFourth_sum_site (l := l) hH0 hH1).2
  have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hK0 4)
  exact add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num)) (le_of_eq (by ring))

/-- The side of the periodic square against the decay length: `u ≤ n Im z / |4 − z|^{1/2}`. -/
private lemma freeFourth_ratio {u γ H zi W : ℝ} {l : ℕ} (hu : 1000 ≤ u) (hγ : 0 < γ)
    (hH0 : 0 < H) (hHsq : H ^ 2 = W) (hW : W ≤ 3 * (γ * u)) (hzi : γ / 8 ≤ zi)
    (hlow : u ^ 63 ≤ γ * (l : ℝ) ^ 2) : u ≤ (l : ℝ) * (zi / H) := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : (u * H) ^ 2 ≤ ((l : ℝ) * (γ / 8)) ^ 2 := by
    rw [mul_pow, hHsq]
    have h2 : u ^ 2 * W ≤ u ^ 2 * (3 * (γ * u)) := mul_le_mul_of_nonneg_left hW (sq_nonneg _)
    have h3 : 192 * u ^ 3 ≤ γ * (l : ℝ) ^ 2 := by
      refine le_trans ?_ hlow
      have h4 : (192 : ℝ) ≤ u ^ 60 :=
        le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      have h5 := mul_le_mul_of_nonneg_right h4 (pow_nonneg hu0 3)
      exact h5.trans_eq (by rw [← pow_add])
    have h6 := mul_le_mul_of_nonneg_left h3 hγ.le
    have e : ((l : ℝ) * (γ / 8)) ^ 2 = γ * (γ * (l : ℝ) ^ 2) / 64 := by ring
    have e2 : u ^ 2 * (3 * (γ * u)) = γ * (192 * u ^ 3) / 64 := by ring
    linarith
  have h2 : u * H ≤ (l : ℝ) * (γ / 8) := (abs_le_of_sq_le_sq' h1 (by positivity)).2
  rw [← mul_div_assoc, le_div_iff₀ hH0]
  exact h2.trans (mul_le_mul_of_nonneg_left hzi (Nat.cast_nonneg _))

/-- The two logarithms of the fourth moment are `O(log u)`. -/
private lemma freeFourth_logs {B B₀ u γ W H : ℝ} {l : ℕ} (hB : 0 < B) (hB₀ : 40 < B₀)
    (hu : 1 ≤ u) (hγ : 0 < γ) (hinv : γ⁻¹ ≤ 4 * u ^ (4 * B + 1)) (hW : γ * u / 2 ≤ W)
    (hH : H ≤ 1) (hH0 : 0 ≤ H) (hup : (l : ℝ) ≤ u ^ (B₀ + 1)) :
    1 + Real.log (1 / W) ≤ (4 * B + 4) * (1 + Real.log u) ∧
      1 + Real.log (1 + H * l) ≤ (B₀ + 3) * (1 + Real.log u) := by
  have hu0 : 0 < u := by linarith
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hW
  constructor
  · have h1 : 1 / W ≤ 8 * u ^ (4 * B + 1) := by
      have h2 : γ / 2 ≤ W := by
        refine le_trans ?_ hW
        have := mul_le_mul_of_nonneg_left hu hγ.le
        linarith
      have h3 := one_div_le_one_div_of_le (by positivity) h2
      have h4 : 1 / (γ / 2) = 2 * γ⁻¹ := by rw [one_div_div, div_eq_mul_inv]
      linarith
    have h5 : Real.log (1 / W) ≤ Real.log 8 + (4 * B + 1) * Real.log u := by
      refine (Real.log_le_log (by positivity) h1).trans_eq ?_
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hu0 _).ne', Real.log_rpow hu0]
    have h6 : Real.log 8 ≤ 3 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    have h7 : 0 ≤ B * Real.log u := mul_nonneg hB.le hlogu
    have e : (4 * B + 4) * (1 + Real.log u) =
        4 * B + 4 + 4 * (B * Real.log u) + 4 * Real.log u := by ring
    have e2 : (4 * B + 1) * Real.log u = 4 * (B * Real.log u) + Real.log u := by ring
    linarith
  · have h1 : 1 + H * l ≤ 2 * u ^ (B₀ + 1) := by
      have h2 : H * l ≤ 1 * l := mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg _)
      have h3 : 1 ≤ u ^ (B₀ + 1) := Real.one_le_rpow hu (by linarith)
      linarith
    have h4 : Real.log (1 + H * l) ≤ Real.log 2 + (B₀ + 1) * Real.log u := by
      refine (Real.log_le_log (by positivity) h1).trans_eq ?_
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hu0 _).ne', Real.log_rpow hu0]
    have h5 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h6 : 0 ≤ B₀ * Real.log u := mul_nonneg (by linarith) hlogu
    have e : (B₀ + 3) * (1 + Real.log u) = B₀ + 3 + B₀ * Real.log u + 3 * Real.log u := by ring
    have e2 : (B₀ + 1) * Real.log u = B₀ * Real.log u + Real.log u := by ring
    linarith

/-- The periodisation error is negligible after summing over the square. -/
private lemma freeFourth_error {B B₀ u ck Ck : ℝ} {l : ℕ} (hu : 0 < u)
    (hup : (l : ℝ) ≤ u ^ (B₀ + 1))
    (h : (32 * Ck) ^ 4 * u ^ (2 * B₀ + 16 * B + 6) * Real.exp (-(4 * ck * u)) ≤ 1) :
    (l : ℝ) ^ 2 * (32 * Ck * u ^ (4 * B + 1) * Real.exp (-(ck * u))) ^ 4 ≤ 1 := by
  have h1 : (l : ℝ) ^ 2 ≤ u ^ (2 * B₀ + 2) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hup 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hu.le]
    congr 1
    push_cast
    ring
  have h2 : (32 * Ck * u ^ (4 * B + 1) * Real.exp (-(ck * u))) ^ 4 =
      (32 * Ck) ^ 4 * u ^ (16 * B + 4) * Real.exp (-(4 * ck * u)) := by
    have h3 : (u ^ (4 * B + 1)) ^ 4 = u ^ (16 * B + 4) := by
      rw [← Real.rpow_mul_natCast hu.le]
      congr 1
      push_cast
      ring
    have h4 : Real.exp (-(ck * u)) ^ 4 = Real.exp (-(4 * ck * u)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, mul_pow, h3, h4]
  refine le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) (le_trans (le_of_eq ?_) h)
  have e : u ^ (2 * B₀ + 16 * B + 6) = u ^ (2 * B₀ + 2) * u ^ (16 * B + 4) := by
    rw [← Real.rpow_add hu]
    congr 1
    ring
  rw [h2, e]
  ring

/-- The initial fourth moment of §17.2: `J(0) = γuY^{−3}∑_x|F_{0x}|⁴ ≤ C(1 + log u)⁵`. -/
theorem edgeFree_fourth (B B₀ : ℝ) (hB : 0 < B) (hB₀ : 40 < B₀) :
    ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧ ∀ᶠ u : ℝ in atTop,
    ∀ M T d : ℝ, EdgeParams B d₀ u M T d → ∀ (l : ℕ) [NeZero l], Even l →
    u ^ 63 ≤ edgeVar M T * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∀ m : ℂ, FreeRoot l (4 - d) (edgeVar M T) m →
    freeJ0 l u (edgeVar M T) (4 - d) m ≤ C * (1 + Real.log u) ^ 5 := by
  obtain ⟨Cp, hCp, hplane⟩ := freeFourth_plane
  obtain ⟨d₁, Cr, hd₁, -, -, hroot⟩ := edgeFree_root B B₀ hB hB₀
  obtain ⟨ck, Ck, hck, hCk, hker⟩ := edgeKernel_sub_plane
  refine ⟨min d₁ (1 / 1000), 512 * (128 * Cp ^ 4 * (4 * B + 4) ^ 4 * (B₀ + 3) + 8),
    lt_min hd₁ (by norm_num), ?_, ?_⟩
  · have : 0 < B₀ + 3 := by linarith
    positivity
  have hexp : ∀ᶠ u : ℝ in atTop,
      (32 * Ck) ^ 4 * u ^ (2 * B₀ + 16 * B + 6) * Real.exp (-(4 * ck * u)) ≤ 1 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * B₀ + 16 * B + 6) (4 * ck)
      (by positivity)).const_mul ((32 * Ck) ^ 4)
    rw [mul_zero] at h
    filter_upwards [h.eventually_le_const one_pos] with u hu
    rwa [mul_assoc, ← neg_mul]
  filter_upwards [hroot, edgeParams_facts B hB, eventually_ge_atTop (1000 : ℝ), hexp]
    with u hur hfacts hu hexpu
  intro M T d hP l _ heven hlow hup m hm
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hP₁ : EdgeParams B d₁ u M T d :=
    ⟨hP.1, hP.2.1, hP.2.2.1.trans (min_le_left _ _), hP.2.2.2⟩
  have hdd : d ≤ 1 / 1000 := hP.2.2.1.trans (min_le_right _ _)
  have hP8 : EdgeParams B (1 / 8) u M T d :=
    ⟨hP.1, hP.2.1, hdd.trans (by norm_num), hP.2.2.2⟩
  obtain ⟨m', hm', h18, h12, -, hlo, hhi⟩ := hur M T d hP₁ l heven hlow hup
  obtain ⟨hM1, hγ, hγu1, -, hinv⟩ := hfacts M T d hP8
  obtain rfl := freeRoot_unique l (4 - d) (edgeVar M T) hγ hm' hm
  have hγu : edgeVar M T * u ≤ 1 / 300 :=
    freeFourth_product (B := B) ⟨hP.1, hP.2.1, hdd, hP.2.2.2⟩ hM1 hu
  obtain ⟨γ, hγdef⟩ : ∃ γ, γ = edgeVar M T := ⟨_, rfl⟩
  rw [← hγdef] at hγ hγu hγu1 hinv hlow hlo hhi ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = freeZ γ (4 - d) m' := ⟨_, rfl⟩
  rw [← hz] at hlo hhi
  have hzim : z.im = γ * m'.im := by rw [hz]; simp [freeZ]
  have hY : 0 < m'.im := by linarith
  have hzim0 : 0 < z.im := by rw [hzim]; positivity
  have hγ8 : γ / 8 ≤ z.im := by
    rw [hzim]
    have := mul_le_mul_of_nonneg_left h18 hγ.le
    linarith
  have h4re : (4 - z).re = 4 - z.re := by
    have : (4 : ℂ).re = 4 := by norm_num
    rw [Complex.sub_re, this]
  have h4im : (4 - z).im = -(γ * m'.im) := by
    have : (4 : ℂ).im = 0 := by norm_num
    rw [Complex.sub_im, this, zero_sub, hzim]
  have hWlo : γ * u / 2 ≤ ‖(4 : ℂ) - z‖ := hlo.trans (h4re ▸ Complex.re_le_norm _)
  have hWhi : ‖(4 : ℂ) - z‖ ≤ 3 * (γ * u) := by
    have h := Complex.norm_le_abs_re_add_abs_im ((4 : ℂ) - z)
    have h0 : 0 ≤ 4 - z.re := le_trans (by positivity) hlo
    rw [h4re, h4im, abs_neg, abs_of_nonneg h0, abs_of_pos (by positivity : 0 < γ * m'.im)] at h
    have h1 : γ * m'.im ≤ γ * u := mul_le_mul_of_nonneg_left (by linarith) hγ.le
    linarith
  have hW0 : 0 < ‖(4 : ℂ) - z‖ := lt_of_lt_of_le (by positivity) hWlo
  have hW1 : ‖(4 : ℂ) - z‖ ≤ 1 / 100 := by linarith
  obtain ⟨H, hH⟩ : ∃ H, H = Real.sqrt ‖(4 : ℂ) - z‖ := ⟨_, rfl⟩
  have hH0 : 0 < H := hH ▸ Real.sqrt_pos.2 hW0
  have hHsq : H ^ 2 = ‖(4 : ℂ) - z‖ := by rw [hH, Real.sq_sqrt hW0.le]
  have hH1 : H ≤ 1 := by
    rw [hH]; exact Real.sqrt_le_one.2 (hW1.trans (by norm_num))
  have hratio : u ≤ (l : ℝ) * (z.im / H) :=
    freeFourth_ratio hu hγ hH0 hHsq hWhi hγ8 hlow
  -- the grid error
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 32 * Ck * u ^ (4 * B + 1) * Real.exp (-(ck * u)) := ⟨_, rfl⟩
  have herr : ∀ y : ℤ × ℤ, 2 * |y.1| ≤ l → 2 * |y.2| ≤ l →
      ‖freeKernel l z ((y.1 : ZMod l), (y.2 : ZMod l)) 0 - planeKernel z y‖ ≤ ε := by
    intro y hy1 hy2
    have h := hker l z hzim0 (hW1.trans (by norm_num)) (hH ▸ le_trans hu1 hratio) y hy1 hy2
    rw [← hH] at h
    refine h.trans ?_
    have h1 : Ck / z.im ≤ 32 * Ck * u ^ (4 * B + 1) := by
      have h2 : z.im⁻¹ ≤ (γ / 8)⁻¹ := inv_anti₀ (by positivity) hγ8
      have h3 : (γ / 8)⁻¹ = 8 * γ⁻¹ := by rw [inv_div, div_eq_mul_inv]
      have h4 : z.im⁻¹ ≤ 32 * u ^ (4 * B + 1) := by linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hCk.le
      rw [div_eq_mul_inv]
      exact h5.trans_eq (by ring)
    have h6 := Real.rpow_nonneg hu0.le (4 * B + 1)
    rw [hε]
    exact mul_le_mul h1 (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left hratio hck.le))) (Real.exp_pos _).le (by positivity)
  have hsmall : (l : ℝ) ^ 2 * ε ^ 4 ≤ 1 := hε ▸ freeFourth_error hu0 hup hexpu
  obtain ⟨hLlog, hHl⟩ := freeFourth_logs (W := ‖(4 : ℂ) - z‖) (H := H) (l := l) hB hB₀ hu1 hγ
    hinv hWlo hH1 hH0.le hup
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 1 + Real.log u := ⟨_, rfl⟩
  rw [← hΛ] at hLlog hHl ⊢
  have hΛ1 : 1 ≤ Λ := by
    have : 0 ≤ Real.log u := Real.log_nonneg hu1
    linarith
  obtain ⟨K, hK⟩ : ∃ K, K = Cp * ((4 * B + 4) * Λ) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Λ := by linarith
    rw [hK]; positivity
  have hsum : ∑ x : Site l, ‖freeKernel l z x 0‖ ^ 4 ≤
      8 * (K ^ 4 * (8 / H ^ 2 * ((B₀ + 3) * Λ))) + 8 * ((l : ℝ) ^ 2 * ε ^ 4) := by
    have h := freeFourth_sum_kernel (l := l) (z := z) (K := K) (ε := ε) hH0 hH1 hK0
      (fun y => by
        have h2 := hplane z hzim0 hW1 y
        rw [← hH] at h2
        refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        rw [hK]; exact mul_le_mul_of_nonneg_left hLlog hCp.le) herr
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hHl (by positivity)) (pow_nonneg hK0 4)) (by norm_num)) le_rfl)
  refine freeFourth_J0_le hu0 hγ hY (hz ▸ hzim0) fun a => ?_
  rw [← hz]
  have htrans : ∑ b, ‖freeKernel l z a b‖ ^ 4 = ∑ x : Site l, ‖freeKernel l z x 0‖ ^ 4 := by
    refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun b => ?_
    have e : freeKernel l z a b = freeKernel l z (a - b) 0 := by
      simp only [freeKernel, Matrix.of_apply, sub_zero]
    rw [Equiv.subLeft_apply, e]
  rw [htrans]
  have hpre : γ * u / m'.im ^ 3 ≤ 512 * (γ * u) := by
    have h1 : (1 / 8) ^ 3 ≤ m'.im ^ 3 := pow_le_pow_left₀ (by norm_num) h18 3
    have h2 := div_le_div_of_nonneg_left (show 0 ≤ γ * u by positivity)
      (by positivity : (0 : ℝ) < (1 / 8) ^ 3) h1
    exact h2.trans_eq (by ring)
  have hγuH : γ * u ≤ 2 * H ^ 2 := by rw [hHsq]; linarith
  have hsum0 : 0 ≤ ∑ x : Site l, ‖freeKernel l z x 0‖ ^ 4 :=
    Finset.sum_nonneg fun _ _ => by positivity
  refine (mul_le_mul_of_nonneg_right hpre hsum0).trans ?_
  have hmain : γ * u * (∑ x : Site l, ‖freeKernel l z x 0‖ ^ 4) ≤
      128 * K ^ 4 * ((B₀ + 3) * Λ) + 8 := by
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
    have h1 : γ * u * (8 * (K ^ 4 * (8 / H ^ 2 * ((B₀ + 3) * Λ)))) ≤
        128 * K ^ 4 * ((B₀ + 3) * Λ) := by
      have h2 : 0 ≤ 8 * (K ^ 4 * (8 / H ^ 2 * ((B₀ + 3) * Λ))) := by
        have : 0 ≤ B₀ + 3 := by linarith
        have : 0 ≤ Λ := by linarith
        positivity
      refine (mul_le_mul_of_nonneg_right hγuH h2).trans_eq ?_
      field_simp
      ring
    have h3 : γ * u * (8 * ((l : ℝ) ^ 2 * ε ^ 4)) ≤ 1 * (8 * 1) := by
      have h4 : 0 ≤ (l : ℝ) ^ 2 * ε ^ 4 :=
        mul_nonneg (sq_nonneg _) (by rw [show ε ^ 4 = (ε ^ 2) ^ 2 by ring]; exact sq_nonneg _)
      exact mul_le_mul hγu1 (mul_le_mul_of_nonneg_left hsmall (by norm_num)) (by positivity)
        zero_le_one
    rw [mul_add]
    linarith
  have hΛ5 : 1 ≤ Λ ^ 5 := one_le_pow₀ hΛ1
  have e : 512 * (γ * u) * (∑ x : Site l, ‖freeKernel l z x 0‖ ^ 4) =
      512 * (γ * u * (∑ x : Site l, ‖freeKernel l z x 0‖ ^ 4)) := by ring
  have e2 : 128 * K ^ 4 * ((B₀ + 3) * Λ) =
      128 * Cp ^ 4 * (4 * B + 4) ^ 4 * (B₀ + 3) * Λ ^ 5 := by
    rw [hK]; ring
  have e3 : 512 * (128 * Cp ^ 4 * (4 * B + 4) ^ 4 * (B₀ + 3) + 8) * Λ ^ 5 =
      512 * (128 * Cp ^ 4 * (4 * B + 4) ^ 4 * (B₀ + 3) * Λ ^ 5 + 8 * Λ ^ 5) := by ring
  rw [e, e3]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  linarith

/-! ### The record of the free data -/

/-- The free data of §17.2 with one pair of constants: the free root exists, `1/8 ≤ Y ≤ 1/2`, and
`EdgeFree` holds; with a scale `𝔟 ≤ 2u`, `u ≤ 𝔟^{A_b}`, the hypotheses `EdgeClean` of §17.3 hold. -/
theorem edgeFree_record (B B₀ : ℝ) (hB : 0 < B) (hB₀ : 40 < B₀) :
    ∃ d₀ c C : ℝ, 0 < d₀ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ u : ℝ in atTop,
    ∀ M T d : ℝ, EdgeParams B d₀ u M T d → ∀ (l : ℕ) [NeZero l], Even l →
    u ^ 63 ≤ edgeVar M T * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∃ m : ℂ, 1 / 8 ≤ m.im ∧ m.im ≤ 1 / 2 ∧ EdgeFree l u (edgeVar M T) (4 - d) m c C ∧
      ∀ Ab 𝔟 : ℝ, 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab →
        EdgeClean Ab B₀ c C u (edgeVar M T) 𝔟 l (4 - d) m := by
  obtain ⟨d₁, C₁, hd₁, hd₁8, hC₁, hroot⟩ := edgeFree_root B B₀ hB hB₀
  obtain ⟨d₂, c₀, C₀, cf, Cf, hd₂, -, -, hcf, hCf, hsymb⟩ := edgeFree_symbol B B₀ hB hB₀
  obtain ⟨d₃, C₃, hd₃, hC₃, hfourth⟩ := edgeFree_fourth B B₀ hB hB₀
  obtain ⟨d₄, C₄, hd₄, hC₄, hder⟩ := edgeFree_deriv B B₀ hB hB₀
  obtain ⟨d₅, C₅, hd₅, hC₅, hpass⟩ := edgeFree_passive B B₀ hB hB₀
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (1 / 8) cf := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 / 2 + C₁ + Cf + C₃ + C₄ + C₅ := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨min d₁ (min d₂ (min d₃ (min d₄ d₅))), c, C,
    lt_min hd₁ (lt_min hd₂ (lt_min hd₃ (lt_min hd₄ hd₅))), hc ▸ lt_min (by norm_num) hcf, hC0,
    ?_⟩
  filter_upwards [hroot, hsymb, hfourth, hder, hpass, edgeParams_facts B hB,
    eventually_ge_atTop (2 : ℝ)] with u h1 h2 h3 h4 h5 hfacts hu
  intro M T d hP l _ heven hlow hup
  have hu0 : 0 < u := by linarith
  have hmono : ∀ d' : ℝ, min d₁ (min d₂ (min d₃ (min d₄ d₅))) ≤ d' → EdgeParams B d' u M T d :=
    fun d' h => ⟨hP.1, hP.2.1, hP.2.2.1.trans h, hP.2.2.2⟩
  have hP₁ := hmono d₁ (min_le_left _ _)
  have hP₂ := hmono d₂ ((min_le_right _ _).trans (min_le_left _ _))
  have hP₃ := hmono d₃ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hP₄ := hmono d₄ ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hP₅ := hmono d₅ ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hP8 := hmono (1 / 8) ((min_le_left _ _).trans hd₁8)
  obtain ⟨m, hm, h18, h12, hre, -, -⟩ := h1 M T d hP₁ l heven hlow hup
  obtain ⟨-, hγ, hγu, hdγ, -⟩ := hfacts M T d hP8
  have hsym : FrameSymbol l u (edgeVar M T) (4 - d) m cf Cf := by
    obtain ⟨m', hm', -, -, -, h⟩ := h2 M T d hP₂ l heven hlow hup
    obtain rfl := freeRoot_unique l (4 - d) (edgeVar M T) hγ hm' hm
    exact h
  have hY : 0 < m.im := by linarith
  have hz : 0 < (freeZ (edgeVar M T) (4 - d) m).im := by
    have : (freeZ (edgeVar M T) (4 - d) m).im = edgeVar M T * m.im := by simp [freeZ]
    rw [this]; positivity
  have hlog : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hcf' : c ≤ cf := hc ▸ min_le_right _ _
  have hc8 : c ≤ 1 / 8 := hc ▸ min_le_left _ _
  have hfree : EdgeFree l u (edgeVar M T) (4 - d) m c C := by
    refine ⟨hc8.trans h18, h12.trans (by linarith), ?_,
      edgeDefs_symbol_mono hu0 hγ hY hcf' (by linarith) hsym, ?_, ?_, fun w hw => ?_⟩
    · exact hre.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    · exact (h3 M T d hP₃ l heven hlow hup m hm).trans
        (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) 5))
    · have h := h4 M T d hP₄ l heven hlow hup m hm 0 le_rfl (div_nonneg hu0.le hP.1.le)
      rw [Complex.ofReal_zero, zero_mul, add_zero] at h
      rw [freeQhat_zero_eq_deriv l _ _ hz]
      exact h.trans (div_le_div_of_nonneg_right (by linarith) hu0.le)
    · exact (h5 M T d hP₅ l heven hlow hup m hm w hw).trans
        (mul_le_mul_of_nonneg_right (by linarith) hY.le)
  refine ⟨m, h18, h12, hfree, fun Ab 𝔟 h𝔟 h𝔟2 hub => ?_⟩
  have hd0 : 0 ≤ d := hP.2.1
  exact ⟨⟨hγ, hγu, h𝔟, h𝔟2, hub, heven, hlow, hup, hm⟩, by linarith, by linarith, hfree⟩

end AndersonEdge
