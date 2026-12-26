module

public import AndersonEdge.Annular.Conjugate
public import AndersonEdge.Annular.Weight
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The antiperiodic symbol

The weight `w = |p₁| = |p₋₁|` of §21.2 [sub:propagate-2] on the half-shifted frequencies: the
counting property, and the last two bounds of (21.3) [eq:W27].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Annular

variable {N : ℕ} [NeZero N]

/-- The factor `e^{-τh + iπh/R}`, `h/R = 1/N`, of the shift in the first direction for the slope
`τ` and the antiperiodic condition of §21.2 [sub:propagate-2]. -/
def tiltZ (N : ℕ) (h τ : ℝ) : ℂ := Complex.exp (((-(τ * h) : ℝ) : ℂ) +
  ((Real.pi / N : ℝ) : ℂ) * Complex.I)

/-- The weight `|p_τ(k)|`, `p_τ` the symbol of `L_τ - m` (§21.2 [sub:propagate-2]). -/
def tiltW (h τ m : ℝ) (k : Site N) : ℝ := ‖annSym h (tiltZ N h τ) k - (m : ℂ)‖

/-! ### The shift factor and the symbol -/

/-- A factor `e^{a + ib}` with `|a| ≤ h ≤ 1/2` and `|b| ≤ πh` is within `5h` of one, as used for
the shift of §21.2 [sub:propagate-2]. -/
private lemma tilt_exp_sub_one {h a b : ℝ} (hh : h ≤ 1 / 2) (ha : |a| ≤ h)
    (hb : |b| ≤ Real.pi * h) :
    ‖Complex.exp ((a : ℂ) + (b : ℂ) * Complex.I) - 1‖ ≤ 5 * h := by
  have h0 : 0 ≤ h := (abs_nonneg a).trans ha
  have hsq : ‖Complex.exp ((a : ℂ) + (b : ℂ) * Complex.I) - 1‖ ^ 2 =
      (Real.exp a - 1) ^ 2 + 2 * Real.exp a * (1 - Real.cos b) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_add]
    linear_combination (Real.exp a) ^ 2 * Real.sin_sq_add_cos_sq b
  have ha1 : |a| ≤ 1 := ha.trans (hh.trans (by norm_num))
  have he := Real.abs_exp_sub_one_le ha1
  have he1 : (Real.exp a - 1) ^ 2 ≤ (2 * h) ^ 2 := by
    have h1 : |Real.exp a - 1| ≤ 2 * h := he.trans (by linarith)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have he2 : Real.exp a ≤ 2 := by
    have : Real.exp a - 1 ≤ 1 := (le_abs_self _).trans (he.trans (by linarith [ha.trans hh]))
    linarith
  have hb2 : b ^ 2 ≤ (3.15 * h) ^ 2 := by
    have : |b| ≤ 3.15 * h := hb.trans (mul_le_mul_of_nonneg_right Real.pi_lt_d2.le h0)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hc : 1 - Real.cos b ≤ b ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := b)]
  have hc0 : 0 ≤ 1 - Real.cos b := by linarith [Real.cos_le_one b]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [hsq]
  have := mul_le_mul he2 hc hc0 (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith

/-- The character at the first unit step, at any integer representative of the frequency. -/
private lemma tilt_phase_one (k : Site N) {n : ℤ} (hn : (n : ZMod N) = k.1) :
    Anderson2D.Fourier.phase N k (1, 0) =
      Complex.exp (((2 * Real.pi * n / N : ℝ) : ℂ) * Complex.I) := by
  have e : Anderson2D.Fourier.phase N k (1, 0) = ZMod.stdAddChar k.1 := by
    simp [Anderson2D.Fourier.phase]
  rw [e, ← hn, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- The character at the second unit step, at any integer representative of the frequency. -/
private lemma tilt_phase_two (k : Site N) {v : ℤ} (hv : (v : ZMod N) = k.2) :
    Anderson2D.Fourier.phase N k (0, 1) =
      Complex.exp (((2 * Real.pi * v / N : ℝ) : ℂ) * Complex.I) := by
  have e : Anderson2D.Fourier.phase N k (0, 1) = ZMod.stdAddChar k.2 := by
    simp [Anderson2D.Fourier.phase]
  rw [e, ← hv, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Conjugation of a unit exponential reverses the angle. -/
private lemma tilt_star_exp (t : ℝ) :
    star (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
  rw [← starRingEnd_apply, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

/-- The real and imaginary parts of the symbol of `L_τ - m` (§21.2 [sub:propagate-2]) at the
half-shifted angle `x` and the angle `y`. -/
private lemma tilt_sym (h τ m : ℝ) (k : Site N) {n v : ℤ} (hn : (n : ZMod N) = k.1)
    (hv : (v : ZMod N) = k.2) {x y : ℝ} (hx : x = Real.pi * (2 * n + 1) / N)
    (hy : y = 2 * Real.pi * v / N) :
    annSym h (tiltZ N h τ) k - (m : ℂ) =
      ⟨(h ^ 2)⁻¹ * (4 - 2 * Real.cosh (τ * h) * Real.cos x - 2 * Real.cos y) - m,
        (h ^ 2)⁻¹ * (2 * Real.sinh (τ * h) * Real.sin x)⟩ := by
  have hθ : x = 2 * Real.pi * n / N + Real.pi / N := by
    rw [hx]
    ring
  have e1 : tiltZ N h τ * Anderson2D.Fourier.phase N k (1, 0) =
      Complex.exp (((-(τ * h) : ℝ) : ℂ) + (x : ℂ) * Complex.I) := by
    rw [tilt_phase_one k hn, tiltZ, ← Complex.exp_add, hθ]
    congr 1
    push_cast
    ring
  have e2 : (tiltZ N h τ)⁻¹ * star (Anderson2D.Fourier.phase N k (1, 0)) =
      Complex.exp (((τ * h : ℝ) : ℂ) + ((-x : ℝ) : ℂ) * Complex.I) := by
    rw [tilt_phase_one k hn, tilt_star_exp, tiltZ, ← Complex.exp_neg, ← Complex.exp_add, hθ]
    congr 1
    push_cast
    ring
  have e3 : ((h : ℂ) ^ 2)⁻¹ = (((h ^ 2)⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [annSym, e1, e2, tilt_phase_two k hv, ← hy, tilt_star_exp, e3]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.exp_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, mul_zero, mul_one, sub_zero, add_zero, zero_add, Real.cos_neg,
      Real.exp_zero, one_mul]
    rw [Real.cosh_eq]
    ring
  · simp only [Complex.sub_im, Complex.exp_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.im_ofNat, mul_zero, mul_one, sub_zero, add_zero, zero_add, Real.sin_neg,
      Real.exp_zero, one_mul]
    rw [Real.sinh_eq]
    ring

/-- The symbol `ρ` of `L` through the angles of any integer representatives. -/
private lemma tilt_grid (k : Site N) {n v : ℤ} (hn : (n : ZMod N) = k.1)
    (hv : (v : ZMod N) = k.2) :
    gridSymbol k = (N : ℝ) ^ 2 * ((2 - 2 * Real.cos (2 * Real.pi * n / N)) +
      (2 - 2 * Real.cos (2 * Real.pi * v / N))) := by
  have h1 : (((k.1.val : ℤ)) : ZMod N) = k.1 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have h2 : (((k.2.val : ℤ)) : ZMod N) = k.2 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have c1 : Real.cos (2 * Real.pi * k.1.val / N) = Real.cos (2 * Real.pi * n / N) := by
    have e := congrArg Complex.re ((tilt_phase_one k h1).symm.trans (tilt_phase_one k hn))
    rwa [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Int.cast_natCast] at e
  have c2 : Real.cos (2 * Real.pi * k.2.val / N) = Real.cos (2 * Real.pi * v / N) := by
    have e := congrArg Complex.re ((tilt_phase_two k h2).symm.trans (tilt_phase_two k hv))
    rwa [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Int.cast_natCast] at e
  have a1 : 2 * (Real.pi * k.1.val / N) = 2 * Real.pi * k.1.val / N := by ring
  have a2 : 2 * (Real.pi * k.2.val / N) = 2 * Real.pi * k.2.val / N := by ring
  unfold gridSymbol
  rw [Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub, a1, a2, c1, c2]
  ring

/-! ### Centred representatives -/

/-- Representatives of a frequency: `n + 1/2` for the half-shifted first coordinate and `v` for
the second, both in the centred window. -/
private lemma tilt_coords (k : Site N) : ∃ n v : ℤ, (n : ZMod N) = k.1 ∧ (v : ZMod N) = k.2 ∧
    1 ≤ |2 * n + 1| ∧ |2 * n + 1| ≤ (N : ℤ) ∧ |2 * v| ≤ (N : ℤ) ∧ v = k.2.valMinAbs ∧
    |2 * k.1.valMinAbs| ≤ |2 * n + 1| + 1 := by
  have h1 := ZMod.valMinAbs_mem_Ioc k.1
  have h2 := ZMod.valMinAbs_mem_Ioc k.2
  rw [Set.mem_Ioc] at h1 h2
  have hN : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne N)
  have hv : |2 * k.2.valMinAbs| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  by_cases hc : 2 * k.1.valMinAbs + 1 ≤ (N : ℤ)
  · refine ⟨k.1.valMinAbs, k.2.valMinAbs, ZMod.coe_valMinAbs _, ZMod.coe_valMinAbs _,
      Int.one_le_abs (by omega), abs_le.mpr ⟨by omega, by omega⟩, hv, rfl, ?_⟩
    rcases le_or_gt 0 k.1.valMinAbs with h | h
    · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_neg (by omega), abs_of_neg (by omega)]
      omega
  · refine ⟨k.1.valMinAbs - N, k.2.valMinAbs, ?_, ZMod.coe_valMinAbs _,
      Int.one_le_abs (by omega), abs_le.mpr ⟨by omega, by omega⟩, hv, rfl, ?_⟩
    · rw [Int.cast_sub, ZMod.coe_valMinAbs, Int.cast_natCast, ZMod.natCast_self, sub_zero]
    · rw [abs_of_nonneg (by omega), abs_of_neg (by omega)]
      omega

/-- The angles of a frequency, their windows, and the two parts of the symbol of `L_1 - m`
(§21.2 [sub:propagate-2]) against its modulus. -/
private lemma tilt_frame (h m : ℝ) (k : Site N) : ∃ n v : ℤ, ∃ x y : ℝ,
    (n : ZMod N) = k.1 ∧ (v : ZMod N) = k.2 ∧ x = Real.pi * (2 * n + 1) / N ∧
    y = 2 * Real.pi * v / N ∧ |x| ≤ Real.pi ∧ Real.pi / N ≤ |x| ∧ |y| ≤ Real.pi ∧
    |2 * Real.pi * k.1.valMinAbs / N| ≤ |x| + Real.pi / N ∧ v = k.2.valMinAbs ∧
    |(h ^ 2)⁻¹ * (4 - 2 * Real.cosh h * Real.cos x - 2 * Real.cos y) - m| ≤ tiltW h 1 m k ∧
    |(h ^ 2)⁻¹ * (2 * Real.sinh h * Real.sin x)| ≤ tiltW h 1 m k ∧
    tiltW h 1 m k ≤ |(h ^ 2)⁻¹ * (4 - 2 * Real.cosh h * Real.cos x - 2 * Real.cos y) - m| +
      |(h ^ 2)⁻¹ * (2 * Real.sinh h * Real.sin x)| := by
  obtain ⟨n, v, hn, hv, h1, h2, h3, h4, h5⟩ := tilt_coords k
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hπ := Real.pi_pos
  have h1' : (1 : ℝ) ≤ |2 * (n : ℝ) + 1| := by exact_mod_cast h1
  have h2' : |2 * (n : ℝ) + 1| ≤ N := by exact_mod_cast h2
  have h3' : |2 * (v : ℝ)| ≤ N := by exact_mod_cast h3
  have h5' : |2 * (k.1.valMinAbs : ℝ)| ≤ |2 * (n : ℝ) + 1| + 1 := by exact_mod_cast h5
  have hx : |Real.pi * (2 * (n : ℝ) + 1) / N| = Real.pi * |2 * (n : ℝ) + 1| / N := by
    rw [abs_div, abs_mul, abs_of_pos hπ, Nat.abs_cast]
  have hy : |2 * Real.pi * (v : ℝ) / N| = Real.pi * |2 * (v : ℝ)| / N := by
    rw [mul_comm 2 Real.pi, mul_assoc, abs_div, abs_mul, abs_of_pos hπ, Nat.abs_cast]
  have hk : |2 * Real.pi * (k.1.valMinAbs : ℝ) / N| =
      Real.pi * |2 * (k.1.valMinAbs : ℝ)| / N := by
    rw [mul_comm 2 Real.pi, mul_assoc, abs_div, abs_mul, abs_of_pos hπ, Nat.abs_cast]
  have hsym := tilt_sym h 1 m k hn hv rfl rfl
  rw [one_mul] at hsym
  refine ⟨n, v, _, _, hn, hv, rfl, rfl, ?_, ?_, ?_, ?_, h4, ?_, ?_, ?_⟩
  · rw [hx, div_le_iff₀ hN]
    exact mul_le_mul_of_nonneg_left h2' hπ.le
  · rw [hx]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hπ.le h1') hN.le
  · rw [hy, div_le_iff₀ hN]
    exact mul_le_mul_of_nonneg_left h3' hπ.le
  · rw [hk, hx, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hN.le
    have := mul_le_mul_of_nonneg_left h5' hπ.le
    linarith
  · have h6 := Complex.abs_re_le_norm (annSym h (tiltZ N h 1) k - (m : ℂ))
    rw [hsym] at h6
    rw [tiltW, hsym]
    exact h6
  · have h6 := Complex.abs_im_le_norm (annSym h (tiltZ N h 1) k - (m : ℂ))
    rw [hsym] at h6
    rw [tiltW, hsym]
    exact h6
  · have h6 := Complex.norm_le_abs_re_add_abs_im (annSym h (tiltZ N h 1) k - (m : ℂ))
    rw [hsym] at h6
    rw [tiltW, hsym]
    exact h6

/-! ### The two regimes -/

/-- `1 + h²/2 ≤ cosh h ≤ 1 + 4h²/7` for `0 ≤ h ≤ 1/2`. -/
private lemma tilt_cosh {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1 / 2) :
    1 + h ^ 2 / 2 ≤ Real.cosh h ∧ Real.cosh h ≤ 1 + 4 / 7 * h ^ 2 := by
  constructor
  · have e : Real.cosh h = 1 + 2 * Real.sinh (h / 2) ^ 2 := by
      have h1 := Real.cosh_two_mul (h / 2)
      rw [Real.cosh_sq, show 2 * (h / 2) = h by ring] at h1
      linarith
    have hs : h / 2 ≤ Real.sinh (h / 2) := Real.self_le_sinh_iff.mpr (by linarith)
    have := pow_le_pow_left₀ (by linarith) hs 2
    nlinarith
  · have h2 := Real.exp_bound_div_one_sub_of_interval (x := h ^ 2 / 2) (by positivity)
      (by nlinarith)
    refine (Real.cosh_le_exp_half_sq h).trans (h2.trans ?_)
    have h3 : 0 < 1 - h ^ 2 / 2 := by nlinarith
    rw [div_le_iff₀ h3]
    have h4 : h ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg h)]

/-- Far from the zeros, `|(x, y)| ≥ 5h`, the real part of the symbol of `L_1 - m`
(§21.2 [sub:propagate-2]) is at least `|(x, y)/h|²/5`. -/
private lemma tilt_far {h m x y : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (hm : m ≤ 3)
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hf : 25 * h ^ 2 ≤ x ^ 2 + y ^ 2) :
    x ^ 2 + y ^ 2 ≤
      5 * h ^ 2 * ((h ^ 2)⁻¹ * (4 - 2 * Real.cosh h * Real.cos x - 2 * Real.cos y) - m) := by
  have e : 5 * h ^ 2 * ((h ^ 2)⁻¹ * (4 - 2 * Real.cosh h * Real.cos x - 2 * Real.cos y) - m) =
      5 * (4 - 2 * Real.cosh h * Real.cos x - 2 * Real.cos y) - 5 * h ^ 2 * m := by
    field_simp
  rw [e]
  have hpi : (0.201 : ℝ) ≤ 2 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hcx := Real.cos_le_one_sub_mul_cos_sq hx
  have hcy := Real.cos_le_one_sub_mul_cos_sq hy
  have hcx' : Real.cos x ≤ 1 - 0.201 * x ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hpi (sq_nonneg x)]
  have hcy' : Real.cos y ≤ 1 - 0.201 * y ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hpi (sq_nonneg y)]
  have hc := tilt_cosh hh.le hh'
  have hC : (Real.cosh h - 1) * Real.cos x ≤ 4 / 7 * h ^ 2 := by
    have h1 : 0 ≤ Real.cosh h - 1 := by nlinarith [hc.1]
    have := mul_le_mul_of_nonneg_left (Real.cos_le_one x) h1
    linarith [hc.2]
  have hm' := mul_le_mul_of_nonneg_left hm (sq_nonneg h)
  nlinarith [sq_nonneg h]

/-- `|sin x| ≥ |x|/7` for `|x| ≤ 5/2`. -/
private lemma tilt_sin {x : ℝ} (hx : |x| ≤ 5 / 2) : |x| / 7 ≤ |Real.sin x| := by
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (hx.trans (by linarith))]
  have h0 := abs_nonneg x
  rcases le_or_gt |x| (Real.pi / 2) with h | h
  · refine le_trans ?_ (Real.mul_le_sin h0 h)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) Real.pi_pos]
    nlinarith
  · rw [← Real.sin_pi_sub]
    refine le_trans ?_ (Real.mul_le_sin (by linarith) (by linarith))
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) Real.pi_pos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (by positivity : (0 : ℝ) ≤ Real.pi + 14)]

/-- Near the zeros the imaginary part of the symbol of `L_1 - m` (§21.2 [sub:propagate-2])
controls the first angle. -/
private lemma tilt_near {h x : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (hx : |x| ≤ 5 * h) :
    2 * (|x| / h) / 7 ≤ |(h ^ 2)⁻¹ * (2 * Real.sinh h * Real.sin x)| := by
  have hs := tilt_sin (hx.trans (by linarith))
  have hsh : h ≤ Real.sinh h := Real.self_le_sinh_iff.mpr hh.le
  have hsh0 : 0 ≤ Real.sinh h := hh.le.trans hsh
  rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hh 2)), abs_mul,
    abs_of_nonneg (mul_nonneg zero_le_two hsh0)]
  have h1 := mul_le_mul hsh hs (by positivity) hsh0
  have e : 2 * (|x| / h) / 7 = (h ^ 2)⁻¹ * (2 * (h * (|x| / 7))) := by
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

/-- The least value of the weight is of order `1/R` (§21.2 [sub:propagate-2]). -/
private lemma tilt_lower {h m : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (hN : 1 ≤ h * N) (hm : m ≤ 3)
    (k : Site N) : 1 / (2 * (h * N)) ≤ tiltW h 1 m k := by
  obtain ⟨n, v, x, y, -, -, -, -, hx, hxlo, hy, -, -, hP, hQ, -⟩ := tilt_frame h m k
  have hR : 0 < h * N := by linarith
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rcases le_or_gt (25 * h ^ 2) (x ^ 2 + y ^ 2) with hf | hf
  · have h1 := tilt_far hh hh' hm hx hy hf
    have h2 : 5 ≤ (h ^ 2)⁻¹ * (4 - 2 * Real.cosh h * Real.cos x - 2 * Real.cos y) - m :=
      le_of_mul_le_mul_left (show 5 * h ^ 2 * 5 ≤ 5 * h ^ 2 *
        ((h ^ 2)⁻¹ * (4 - 2 * Real.cosh h * Real.cos x - 2 * Real.cos y) - m) by
          linarith [hf.trans h1]) (by positivity)
    have h3 : 1 / (2 * (h * N)) ≤ 5 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact h3.trans (h2.trans ((le_abs_self _).trans hP))
  · have hx5 : |x| ≤ 5 * h :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) (by positivity)
    have h1 := tilt_near hh hh' hx5
    have h2 : Real.pi / (h * N) ≤ |x| / h := by
      rw [div_le_div_iff₀ hR hh]
      have h4 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hN0).mp hxlo) hh.le
      linarith
    have h3 : 1 / (2 * (h * N)) ≤ 2 * (Real.pi / (h * N)) / 7 := by
      have e : 2 * (Real.pi / (h * N)) / 7 = (4 * Real.pi / 7) / (2 * (h * N)) := by ring
      rw [e]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith [Real.pi_gt_d2]
    refine le_trans ?_ (h1.trans hQ)
    linarith

/-- A level `s ≥ 1` of the weight lies in the box `|(x, y)| ≤ 5h√s`. -/
private lemma tilt_box {h m s x y w : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (hm : m ≤ 3)
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hs : 1 ≤ s)
    (hP : |(h ^ 2)⁻¹ * (4 - 2 * Real.cosh h * Real.cos x - 2 * Real.cos y) - m| ≤ w)
    (hw : w ≤ s) : x ^ 2 + y ^ 2 ≤ 25 * h ^ 2 * s := by
  rcases le_or_gt (25 * h ^ 2) (x ^ 2 + y ^ 2) with hf | hf
  · have h1 := tilt_far hh hh' hm hx hy hf
    have h2 := mul_le_mul_of_nonneg_left (((le_abs_self _).trans hP).trans hw)
      (by positivity : (0 : ℝ) ≤ 5 * h ^ 2)
    have h3 : 0 ≤ h ^ 2 * s := mul_nonneg (sq_nonneg h) (by linarith)
    linarith
  · have h2 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 25 * h ^ 2)
    linarith

/-- A level `s < 1/10` of the weight lies near one of the two zeros of §21.2 [sub:propagate-2]. -/
private lemma tilt_small {h m s x y w : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (hm1 : 1 / 3 ≤ m)
    (hm : m ≤ 3) (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hs : s < 1 / 10)
    (hP : |(h ^ 2)⁻¹ * (4 - 2 * Real.cosh h * Real.cos x - 2 * Real.cos y) - m| ≤ w)
    (hQ : |(h ^ 2)⁻¹ * (2 * Real.sinh h * Real.sin x)| ≤ w) (hw : w ≤ s) :
    |x| ≤ 7 / 2 * h * s ∧ h ≤ |y| ∧ |y| ≤ Real.pi / 2 ∧
      |(2 - 2 * Real.cos y) - (h ^ 2 * m + 2 * (Real.cosh h - 1))| ≤ 3 * s * h ^ 2 := by
  have hs0 : 0 ≤ s := ((abs_nonneg _).trans hP).trans hw
  have hh2 : 0 < h ^ 2 := pow_pos hh 2
  have hf : x ^ 2 + y ^ 2 < 25 * h ^ 2 := by
    by_contra hf
    rw [not_lt] at hf
    have h1 := tilt_far hh hh' hm hx hy hf
    have h2 := mul_le_mul_of_nonneg_left (((le_abs_self _).trans hP).trans hw)
      (by positivity : (0 : ℝ) ≤ 5 * h ^ 2)
    have h3 := mul_lt_mul_of_pos_left (show s < 5 by linarith)
      (by positivity : (0 : ℝ) < 5 * h ^ 2)
    linarith
  have hx5 : |x| ≤ 5 * h :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) (by positivity)
  have hxs : |x| ≤ 7 / 2 * h * s := by
    have h1 := (tilt_near hh hh' hx5).trans (hQ.trans hw)
    have h2 : |x| / h ≤ 7 / 2 * s := by linarith
    rw [div_le_iff₀ hh] at h2
    linarith
  have hc := tilt_cosh hh.le hh'
  have hc0 : 0 ≤ Real.cosh h := (Real.cosh_pos h).le
  have hc8 : Real.cosh h ≤ 8 / 7 := by nlinarith [hc.2]
  have hd : |(2 - 2 * Real.cos y) - (h ^ 2 * m + 2 * (Real.cosh h - 1))| ≤ 3 * s * h ^ 2 := by
    have e : (2 - 2 * Real.cos y) - (h ^ 2 * m + 2 * (Real.cosh h - 1)) =
        h ^ 2 * ((h ^ 2)⁻¹ * (4 - 2 * Real.cosh h * Real.cos x - 2 * Real.cos y) - m) -
          2 * Real.cosh h * (1 - Real.cos x) := by
      field_simp
      ring
    have h1 : |h ^ 2 * ((h ^ 2)⁻¹ * (4 - 2 * Real.cosh h * Real.cos x - 2 * Real.cos y) - m)| ≤
        h ^ 2 * s := by
      rw [abs_mul, abs_of_pos hh2]
      exact mul_le_mul_of_nonneg_left (hP.trans hw) hh2.le
    have h2 : 1 - Real.cos x ≤ x ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
    have h3 : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
    have h4 : x ^ 2 ≤ (7 / 2 * h * s) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hxs 2
    have h5 : |2 * Real.cosh h * (1 - Real.cos x)| ≤ 8 / 7 * (7 / 2 * h * s) ^ 2 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) h3)]
      have h6 := mul_le_mul hc8 (h2.trans (div_le_div_of_nonneg_right h4 zero_le_two)) h3
        (by norm_num : (0 : ℝ) ≤ 8 / 7)
      linarith
    have h7 : h ^ 2 * s ^ 2 ≤ h ^ 2 * (s / 10) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hh2.le
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add h1 h5).trans ?_)
    nlinarith [mul_nonneg hh2.le hs0]
  have hd' := abs_le.mp hd
  have h8 : 3 * s * h ^ 2 ≤ 3 / 10 * h ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hh2.le
  have hm2 := mul_le_mul_of_nonneg_left hm (sq_nonneg h)
  have hm3 := mul_le_mul_of_nonneg_left hm1 (sq_nonneg h)
  have hlo : h ^ 2 ≤ 2 - 2 * Real.cos y := by linarith [hd'.1, hc.1]
  have hhi : 2 - 2 * Real.cos y ≤ 9 / 2 * h ^ 2 := by linarith [hd'.2, hc.2]
  have hhy : h ≤ |y| := by
    have h1 : h ^ 2 ≤ |y| ^ 2 := by
      rw [sq_abs]
      linarith [Real.one_sub_sq_div_two_le_cos (x := y)]
    exact (pow_le_pow_iff_left₀ hh.le (abs_nonneg _) two_ne_zero).mp h1
  have hyh : |y| ≤ Real.pi / 2 := by
    by_contra hcon
    have h1 := Real.cos_nonpos_of_pi_div_two_le_of_le (x := |y|) (le_of_lt (not_le.mp hcon))
      (by linarith [Real.pi_pos])
    rw [Real.cos_abs] at h1
    have h2 : h ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  exact ⟨hxs, hhy, hyh, hd⟩

/-- Two second angles near the same level differ by `O(hs)`: the derivative is bounded below at
the zeros of §21.2 [sub:propagate-2]. -/
private lemma tilt_angle {h s c y y' : ℝ} (hh : 0 < h) (hy1 : h ≤ |y|) (hy2 : |y| ≤ Real.pi / 2)
    (hy1' : h ≤ |y'|) (hy2' : |y'| ≤ Real.pi / 2)
    (hd : |(2 - 2 * Real.cos y) - c| ≤ 3 * s * h ^ 2)
    (hd' : |(2 - 2 * Real.cos y') - c| ≤ 3 * s * h ^ 2) : |(|y| - |y'|)| ≤ 8 * h * s := by
  rw [← Real.cos_abs y] at hd
  rw [← Real.cos_abs y'] at hd'
  set a := |y| with ha
  set b := |y'| with hb
  have hπ := Real.pi_pos
  have h1 : |2 * (Real.cos b - Real.cos a)| ≤ 6 * s * h ^ 2 := by
    have e : 2 * (Real.cos b - Real.cos a) =
        ((2 - 2 * Real.cos a) - c) - ((2 - 2 * Real.cos b) - c) := by ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith)
  have hsum : 2 / Real.pi * h ≤ Real.sin ((b + a) / 2) := by
    refine le_trans ?_ (Real.mul_le_sin (by linarith) (by linarith))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hab : |(b - a) / 2| ≤ Real.pi / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hdiff : |a - b| / Real.pi ≤ |Real.sin ((b - a) / 2)| := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (hab.trans (by linarith))]
    refine le_trans (le_of_eq ?_) (Real.mul_le_sin (abs_nonneg _) hab)
    rw [abs_div, abs_two, abs_sub_comm]
    ring
  have hsum0 : 0 ≤ Real.sin ((b + a) / 2) := (by positivity : (0 : ℝ) ≤ 2 / Real.pi * h).trans hsum
  have h2 : |2 * (Real.cos b - Real.cos a)| =
      4 * (Real.sin ((b + a) / 2) * |Real.sin ((b - a) / 2)|) := by
    have e : 2 * (Real.cos b - Real.cos a) =
        (-4) * (Real.sin ((b + a) / 2) * Real.sin ((b - a) / 2)) := by
      rw [Real.cos_sub_cos]
      ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg hsum0, abs_neg, abs_of_pos four_pos]
  have h3 := mul_le_mul hsum hdiff (by positivity) hsum0
  have h4 : 8 * h * |a - b| / Real.pi ^ 2 ≤ 6 * s * h ^ 2 := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 4)).trans
      (h2.symm.le.trans h1))
    field_simp
    ring
  rw [div_le_iff₀ (by positivity)] at h4
  have h5 : 0 ≤ s * h := by
    have h6 : 0 ≤ 3 * s * h ^ 2 := (abs_nonneg _).trans hd
    have h7 : 0 ≤ s := by
      by_contra hs
      have := mul_neg_of_neg_of_pos (not_le.mp hs) (pow_pos hh 2)
      linarith
    positivity
  have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2]
  have h8 : h * (8 * |a - b|) ≤ h * (60 * (s * h)) := by
    have h9 := mul_le_mul_of_nonneg_left hpi2
      (show 0 ≤ 6 * s * h ^ 2 from by
        have := mul_nonneg h5 hh.le
        nlinarith)
    nlinarith
  have h10 := le_of_mul_le_mul_left h8 hh
  nlinarith

/-! ### Counting -/

/-- A set of integers of diameter at most `D` has at most `D + 1` elements. -/
private lemma tilt_card_diam (S : Finset ℤ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ a ∈ S, ∀ b ∈ S, |(a : ℝ) - b| ≤ D) : (S.card : ℝ) ≤ D + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.card_empty, Nat.cast_zero]
    linarith
  have hsub : S ⊆ Finset.Icc (S.min' hne) (S.max' hne) := fun a ha =>
    Finset.mem_Icc.mpr ⟨S.min'_le a ha, S.le_max' a ha⟩
  have h1 := Finset.card_le_card hsub
  rw [Int.card_Icc] at h1
  have h2 := h _ (S.max'_mem hne) _ (S.min'_mem hne)
  have h3 : S.min' hne ≤ S.max' hne := S.min'_le _ (S.max'_mem hne)
  have h4 : (S.card : ℤ) ≤ S.max' hne - S.min' hne + 1 := by omega
  have h5 : (S.card : ℝ) ≤ (S.max' hne : ℝ) - (S.min' hne : ℝ) + 1 := by exact_mod_cast h4
  linarith [le_abs_self ((S.max' hne : ℝ) - (S.min' hne : ℝ))]

omit [NeZero N] in
/-- A set of frequencies is counted by its two sets of representatives. -/
private lemma tilt_card_prod (S : Finset (Site N)) (p q : Site N → ℤ)
    (hp : ∀ k, (p k : ZMod N) = k.1) (hq : ∀ k, (q k : ZMod N) = k.2) :
    S.card ≤ (S.image p).card * (S.image q).card := by
  have hinj : Set.InjOn (fun k => (p k, q k)) S := by
    intro a _ b _ hab
    rw [Prod.mk.injEq] at hab
    exact Prod.ext (by rw [← hp a, ← hp b, hab.1]) (by rw [← hq a, ← hq b, hab.2])
  rw [← Finset.card_image_of_injOn hinj, ← Finset.card_product]
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hk, Finset.mem_image_of_mem _ hk⟩

/-- The number of modes with weight at most `s ≥ 1` is `O(R²s)` (§21.2 [sub:propagate-2]). -/
private lemma tilt_count_big {h m s : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (hN : 1 ≤ h * N)
    (hm : m ≤ 3) (hs : 1 ≤ s) :
    ((Finset.univ.filter fun k : Site N => tiltW h 1 m k ≤ s).card : ℝ) ≤
      9 * (h * N) ^ 2 * s := by
  choose n v x y hn hv hx hy hxπ _ hyπ _ _ hP _ _ using fun k : Site N => tilt_frame h m k
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  set S := Finset.univ.filter fun k : Site N => tiltW h 1 m k ≤ s with hS
  set D := h * N * Real.sqrt s with hD
  have hs1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr hs
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hN hs1
  have key : ∀ k ∈ S, |2 * (n k : ℝ) + 1| ≤ 2 * D ∧ |(v k : ℝ)| ≤ D := by
    intro k hk
    have hw := (Finset.mem_filter.mp hk).2
    have hr := tilt_box hh hh' hm (hxπ k) (hyπ k) hs (hP k) hw
    have e : (5 * h * Real.sqrt s) ^ 2 = 25 * h ^ 2 * s := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring
    have hxb : |x k| ≤ 5 * h * Real.sqrt s :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (y k)]) (by positivity)
    have hyb : |y k| ≤ 5 * h * Real.sqrt s :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x k)]) (by positivity)
    have e1 : 2 * (n k : ℝ) + 1 = x k * N / Real.pi := by
      rw [hx k]
      field_simp
    have e2 : (v k : ℝ) = y k * N / (2 * Real.pi) := by
      rw [hy k]
      field_simp
    have hD0 : 0 ≤ D := by linarith
    constructor
    · rw [e1, abs_div, abs_mul, Nat.abs_cast, abs_of_pos hπ, div_le_iff₀ hπ]
      refine (mul_le_mul_of_nonneg_right hxb hN0.le).trans ?_
      have : 5 * D ≤ 2 * D * Real.pi := by nlinarith
      linear_combination this
    · rw [e2, abs_div, abs_mul, Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        div_le_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_right hyb hN0.le).trans ?_
      have : 5 * D ≤ D * (2 * Real.pi) := by nlinarith
      linear_combination this
  have hn' : ((S.image n).card : ℝ) ≤ 2 * D + 1 := by
    refine tilt_card_diam _ (by linarith) fun a ha b hb => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hb
    have h1 := abs_le.mp (key k hk).1
    have h2 := abs_le.mp (key k' hk').1
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hv' : ((S.image v).card : ℝ) ≤ 2 * D + 1 := by
    refine tilt_card_diam _ (by linarith) fun a ha b hb => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hb
    exact (abs_sub _ _).trans (by linarith [(key k hk).2, (key k' hk').2])
  have hprod : (S.card : ℝ) ≤ (S.image n).card * (S.image v).card := by
    exact_mod_cast tilt_card_prod S n v hn hv
  have e : D ^ 2 = (h * N) ^ 2 * s := by
    rw [hD, mul_pow, Real.sq_sqrt (by linarith)]
  calc (S.card : ℝ) ≤ (S.image n).card * (S.image v).card := hprod
    _ ≤ (3 * D) * (3 * D) :=
        mul_le_mul (hn'.trans (by linarith)) (hv'.trans (by linarith)) (Nat.cast_nonneg _)
          (by linarith)
    _ = 9 * (h * N) ^ 2 * s := by linear_combination 9 * e

/-- The number of modes with weight at most `s < 1/10`, `s ≳ 1/R`, is `O(R²s²)`
(§21.2 [sub:propagate-2]). -/
private lemma tilt_count_small {h m s : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (hm1 : 1 / 3 ≤ m)
    (hm : m ≤ 3) (hs : s < 1 / 10) (hRs : 1 ≤ 2 * (h * N) * s) :
    ((Finset.univ.filter fun k : Site N => tiltW h 1 m k ≤ s).card : ℝ) ≤
      32 * (h * N) ^ 2 * s ^ 2 := by
  choose n v x y hn hv hx hy hxπ _ hyπ _ _ hP hQ _ using fun k : Site N => tilt_frame h m k
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  set S := Finset.univ.filter fun k : Site N => tiltW h 1 m k ≤ s with hS
  set D := h * N * s with hD
  have hD2 : 1 ≤ 2 * D := by linear_combination hRs
  have hD0 : 0 ≤ D := by linarith
  have key : ∀ k ∈ S, |x k| ≤ 7 / 2 * h * s ∧ h ≤ |y k| ∧ |y k| ≤ Real.pi / 2 ∧
      |(2 - 2 * Real.cos (y k)) - (h ^ 2 * m + 2 * (Real.cosh h - 1))| ≤ 3 * s * h ^ 2 :=
    fun k hk => tilt_small hh hh' hm1 hm (hxπ k) (hyπ k) hs (hP k) (hQ k)
      (Finset.mem_filter.mp hk).2
  have hnk : ∀ k ∈ S, |2 * (n k : ℝ) + 1| ≤ 2 * D := by
    intro k hk
    have e1 : 2 * (n k : ℝ) + 1 = x k * N / Real.pi := by
      rw [hx k]
      field_simp
    rw [e1, abs_div, abs_mul, Nat.abs_cast, abs_of_pos hπ, div_le_iff₀ hπ]
    refine (mul_le_mul_of_nonneg_right (key k hk).1 hN0.le).trans ?_
    have : 7 / 2 * D ≤ 2 * D * Real.pi := by nlinarith
    linear_combination this
  have hn' : ((S.image n).card : ℝ) ≤ 2 * D + 1 := by
    refine tilt_card_diam _ (by linarith) fun a ha b hb => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hb
    have h1 := abs_le.mp (hnk k hk)
    have h2 := abs_le.mp (hnk k' hk')
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hpair : ∀ k ∈ S, ∀ k' ∈ S, |y k - y k'| = |(|y k| - |y k'|)| →
      |(v k : ℝ) - v k'| ≤ 2 * D := by
    intro k hk k' hk' hsign
    obtain ⟨-, h1, h2, h3⟩ := key k hk
    obtain ⟨-, h1', h2', h3'⟩ := key k' hk'
    have h4 := tilt_angle hh h1 h2 h1' h2' h3 h3'
    rw [← hsign] at h4
    have e : (v k : ℝ) - v k' = (y k - y k') * N / (2 * Real.pi) := by
      rw [hy k, hy k']
      field_simp
    rw [e, abs_div, abs_mul, Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right h4 hN0.le).trans ?_
    have : 8 * D ≤ 2 * D * (2 * Real.pi) := by nlinarith
    linear_combination this
  have hhalf : ∀ T ⊆ S.image v, (∀ a ∈ T, ∀ b ∈ T, (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) →
      (T.card : ℝ) ≤ 2 * D + 1 := by
    intro T hT hsame
    refine tilt_card_diam _ (by linarith) fun a ha b hb => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (hT ha)
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp (hT hb)
    refine hpair k hk k' hk' ?_
    have hc : 0 ≤ 2 * Real.pi / N := by positivity
    have e : ∀ j, y j = 2 * Real.pi / N * (v j : ℝ) := fun j => by
      rw [hy j]
      ring
    rcases hsame _ ha _ hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have p1 : 0 ≤ y k := by
        rw [e]
        exact mul_nonneg hc (by exact_mod_cast h1)
      have p2 : 0 ≤ y k' := by
        rw [e]
        exact mul_nonneg hc (by exact_mod_cast h2)
      rw [abs_of_nonneg p1, abs_of_nonneg p2]
    · have p1 : y k ≤ 0 := by
        rw [e]
        exact mul_nonpos_of_nonneg_of_nonpos hc (by exact_mod_cast h1)
      have p2 : y k' ≤ 0 := by
        rw [e]
        exact mul_nonpos_of_nonneg_of_nonpos hc (by exact_mod_cast h2)
      rw [abs_of_nonpos p1, abs_of_nonpos p2, neg_sub_neg, abs_sub_comm]
  have hv' : ((S.image v).card : ℝ) ≤ 2 * (2 * D + 1) := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := S.image v) (fun a => 0 ≤ a)
    have h1 := hhalf _ (Finset.filter_subset (fun a => 0 ≤ a) (S.image v)) fun a ha b hb =>
      Or.inl ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    have h2 := hhalf _ (Finset.filter_subset (fun a => ¬ 0 ≤ a) (S.image v)) fun a ha b hb =>
      Or.inr ⟨(not_le.mp (Finset.mem_filter.mp ha).2).le,
        (not_le.mp (Finset.mem_filter.mp hb).2).le⟩
    rw [← hsplit, Nat.cast_add]
    linarith
  have hprod : (S.card : ℝ) ≤ (S.image n).card * (S.image v).card := by
    exact_mod_cast tilt_card_prod S n v hn hv
  calc (S.card : ℝ) ≤ (S.image n).card * (S.image v).card := hprod
    _ ≤ (4 * D) * (8 * D) :=
        mul_le_mul (hn'.trans (by linarith)) (hv'.trans (by linarith)) (Nat.cast_nonneg _)
          (by linarith)
    _ = 32 * (h * N) ^ 2 * s ^ 2 := by
        rw [hD]
        ring

/-! ### The weight -/

/-- The two slopes give one weight, `|p₁| = |p₋₁|`, and the shift factor is close to one
(§21.2 [sub:propagate-2]). -/
theorem tilt_basic {h m : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (hN : 1 ≤ h * N) :
    (tiltW h (-1) m : Site N → ℝ) = tiltW h 1 m ∧
      ∀ τ : ℝ, τ = 1 ∨ τ = -1 → tiltZ N h τ ≠ 0 ∧ ‖tiltZ N h τ - 1‖ ≤ 5 * h ∧
        ‖(tiltZ N h τ)⁻¹ - 1‖ ≤ 5 * h := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  refine ⟨?_, fun τ hτ => ?_⟩
  · funext k
    obtain ⟨n, v, x, y, hn, hv, hx, hy, -⟩ := tilt_frame h m k
    have e : annSym h (tiltZ N h (-1)) k - (m : ℂ) =
        (starRingEnd ℂ) (annSym h (tiltZ N h 1) k - (m : ℂ)) := by
      rw [tilt_sym h (-1) m k hn hv hx hy, tilt_sym h 1 m k hn hv hx hy]
      apply Complex.ext <;> simp [Real.cosh_neg, Real.sinh_neg]
    rw [tiltW, tiltW, e, Complex.norm_conj]
  · have hτh : |τ * h| ≤ h := by
      rcases hτ with rfl | rfl <;> simp [abs_of_pos hh]
    have hb : |Real.pi / N| ≤ Real.pi * h := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hN0, mul_assoc]
      exact le_mul_of_one_le_right Real.pi_pos.le hN
    refine ⟨Complex.exp_ne_zero _, ?_, ?_⟩
    · exact tilt_exp_sub_one hh' (by rwa [abs_neg]) hb
    · have e : (tiltZ N h τ)⁻¹ =
          Complex.exp (((τ * h : ℝ) : ℂ) + ((-(Real.pi / N) : ℝ) : ℂ) * Complex.I) := by
        rw [tiltZ, ← Complex.exp_neg]
        congr 1
        push_cast
        ring
      rw [e]
      exact tilt_exp_sub_one hh' hτh (by rwa [abs_neg])

/-- The counting property of the weight, before (21.3) [eq:W27], uniformly for `m` in
`[1/3, 3]`. -/
theorem countWeight_tilt : ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ) [NeZero N] (h m : ℝ), 0 < h → h ≤ 1 / 2 →
    1 ≤ h * N → 1 / 3 ≤ m → m ≤ 3 → CountWeight A (h * N) (tiltW h 1 m : Site N → ℝ) := by
  refine ⟨1000, by norm_num, fun N _ h m hh hh' hN hm1 hm => ?_⟩
  have hlow := tilt_lower (N := N) hh hh' hN hm
  have hR2 : 0 ≤ (h * N) ^ 2 := sq_nonneg _
  refine ⟨fun k => le_trans ?_ (hlow k), fun s hs => ?_⟩
  · rw [one_div]
    exact inv_anti₀ (by linarith) (by linarith)
  rcases le_or_gt 1 s with h1 | h1
  · rw [min_eq_left (by nlinarith)]
    refine (tilt_count_big hh hh' hN hm h1).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hR2) hs.le
  rw [min_eq_right (by nlinarith)]
  rcases le_or_gt (1 / 10) s with h2 | h2
  · have hsub : (Finset.univ.filter fun k : Site N => tiltW h 1 m k ≤ s) ⊆
        Finset.univ.filter fun k : Site N => tiltW h 1 m k ≤ 1 :=
      Finset.monotone_filter_right _ fun k _ hk => hk.trans h1.le
    refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      ((tilt_count_big hh hh' hN hm le_rfl).trans ?_)
    have h3 : 1 / 100 ≤ s ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hR2]
  rcases (Finset.univ.filter fun k : Site N => tiltW h 1 m k ≤ s).eq_empty_or_nonempty with
    he | ⟨k, hk⟩
  · rw [he, Finset.card_empty, Nat.cast_zero]
    positivity
  have hRs : 1 ≤ 2 * (h * N) * s := by
    have := (hlow k).trans (Finset.mem_filter.mp hk).2
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  refine (tilt_count_small hh hh' hm1 hm h2 hRs).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hR2) (sq_nonneg _)

/-- (21.3) [eq:W27], last bound: the `H¹` norm costs `√R`. -/
theorem tilt_sobolev : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h m : ℝ), 0 < h → h ≤ 1 / 2 →
    1 ≤ h * N → 1 / 3 ≤ m → m ≤ 3 →
    (∀ k : Site N, perW (h * N) k ≤ C * (h * N) * tiltW h 1 m k) ∧
      ∀ f : Site N → ℂ, wForm (h * N) (perW (h * N)) f ≤
        C * (h * N) * wForm (h * N) (tiltW h 1 m) f := by
  refine ⟨150, by norm_num, fun N _ h m hh hh' hN _ hm => ?_⟩
  have key : ∀ k : Site N, perW (h * N) k ≤ 150 * (h * N) * tiltW h 1 m k := by
    intro k
    obtain ⟨n, v, x, y, hn, hv, hx, hy, hxπ, -, hyπ, -, -, hP, -, -⟩ := tilt_frame h m k
    have hlow := tilt_lower hh hh' hN hm k
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hg : gridSymbol k / (h * N) ^ 2 =
        (h ^ 2)⁻¹ * ((2 - 2 * Real.cos (2 * Real.pi * n / N)) + (2 - 2 * Real.cos y)) := by
      rw [tilt_grid k hn hv, hy]
      field_simp
    have hθ : 2 - 2 * Real.cos (2 * Real.pi * n / N) ≤ 2 * x ^ 2 + 2 * (Real.pi / N) ^ 2 := by
      have e : 2 * Real.pi * n / N = x - Real.pi / N := by
        rw [hx]
        ring
      rw [e]
      have := Real.one_sub_sq_div_two_le_cos (x := x - Real.pi / N)
      nlinarith [sq_nonneg (x + Real.pi / N)]
    have hyc : 2 - 2 * Real.cos y ≤ y ^ 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := y)]
    have hper : perW (h * N) k ≤ 21 + 2 * ((x ^ 2 + y ^ 2) / h ^ 2) := by
      unfold perW
      rw [hg]
      have h2 : (h ^ 2)⁻¹ * (2 * (Real.pi / N) ^ 2) ≤ 20 := by
        have e : (h ^ 2)⁻¹ * (2 * (Real.pi / N) ^ 2) = 2 * Real.pi ^ 2 / (h * N) ^ 2 := by
          field_simp
        rw [e, div_le_iff₀ (by positivity)]
        have h3 : 1 ≤ (h * N) ^ 2 := one_le_pow₀ hN
        have h4 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
        linarith
      have h5 : (h ^ 2)⁻¹ * ((2 - 2 * Real.cos (2 * Real.pi * n / N)) + (2 - 2 * Real.cos y)) ≤
          (h ^ 2)⁻¹ * (2 * (x ^ 2 + y ^ 2) + 2 * (Real.pi / N) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg y]) (by positivity)
      have e : (h ^ 2)⁻¹ * (2 * (x ^ 2 + y ^ 2) + 2 * (Real.pi / N) ^ 2) =
          2 * ((x ^ 2 + y ^ 2) / h ^ 2) + (h ^ 2)⁻¹ * (2 * (Real.pi / N) ^ 2) := by ring
      linarith
    have hh2 : 0 < h ^ 2 := pow_pos hh 2
    have hRw : 1 / 2 ≤ (h * N) * tiltW h 1 m k := by
      have := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ h * N)
      refine le_trans (le_of_eq ?_) this
      field_simp
    have hw0 : 0 ≤ tiltW h 1 m k := (abs_nonneg _).trans hP
    rcases le_or_gt (25 * h ^ 2) (x ^ 2 + y ^ 2) with hf | hf
    · have h1 := tilt_far hh hh' hm hxπ hyπ hf
      have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hP)
        (by positivity : (0 : ℝ) ≤ 5 * h ^ 2)
      have h3 : (x ^ 2 + y ^ 2) / h ^ 2 ≤ 5 * tiltW h 1 m k := by
        rw [div_le_iff₀ hh2]
        linarith
      have h4 : 25 ≤ (x ^ 2 + y ^ 2) / h ^ 2 := by
        rw [le_div_iff₀ hh2]
        exact hf
      have h5 : tiltW h 1 m k ≤ (h * N) * tiltW h 1 m k := le_mul_of_one_le_left hw0 hN
      linarith
    · have h4 : (x ^ 2 + y ^ 2) / h ^ 2 ≤ 25 := by
        rw [div_le_iff₀ hh2]
        exact hf.le
      linarith
  refine ⟨key, fun f => ?_⟩
  unfold wForm
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (key k) (sq_nonneg _)

/-- (21.3) [eq:W27], third bound: the squared dual norm of a point mass. -/
theorem tilt_delta : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h m : ℝ), 0 < h → h ≤ 1 / 2 →
    1 ≤ h * N → 1 / 3 ≤ m → m ≤ 3 →
    ((h * N) ^ 2)⁻¹ * ∑ k : Site N, (tiltW h 1 m k)⁻¹ ≤ C * (1 + Real.log (1 / h)) := by
  obtain ⟨A, hA, HA⟩ := countWeight_tilt
  obtain ⟨C, hC, HC⟩ := sum_inv_le hA
  refine ⟨4 * C, by positivity, fun N _ h m hh hh' hN hm1 hm => ?_⟩
  have hR : 0 < h * N := by linarith
  have hh2 : 0 < h ^ 2 := pow_pos hh 2
  have hh4 : h ^ 2 ≤ 1 / 4 := by nlinarith
  have hmax : ∀ k : Site N, tiltW h 1 m k ≤ 16 / h ^ 2 := by
    intro k
    obtain ⟨n, v, x, y, -, -, -, -, -, -, -, -, -, -, -, hup⟩ := tilt_frame h m k
    have hc := tilt_cosh hh.le hh'
    have hc0 : 0 ≤ Real.cosh h := (Real.cosh_pos h).le
    have hc8 : Real.cosh h ≤ 8 / 7 := by nlinarith [hc.2]
    have hs0 : 0 ≤ Real.sinh h := hh.le.trans (Real.self_le_sinh_iff.mpr hh.le)
    have hs1 : Real.sinh h ≤ 1 := by
      have h1 := Real.abs_exp_sub_one_le (x := h) (by rw [abs_of_pos hh]; linarith)
      rw [abs_of_pos hh] at h1
      have h2 := le_abs_self (Real.exp h - 1)
      have h3 := Real.exp_pos (-h)
      rw [Real.sinh_eq]
      linarith
    have hP : |(h ^ 2)⁻¹ * (4 - 2 * Real.cosh h * Real.cos x - 2 * Real.cos y) - m| ≤
        (h ^ 2)⁻¹ * 9 + 3 := by
      have h1 : |4 - 2 * Real.cosh h * Real.cos x - 2 * Real.cos y| ≤ 9 := by
        have h2 : |Real.cosh h * Real.cos x| ≤ 8 / 7 := by
          rw [abs_mul, abs_of_nonneg hc0]
          exact (mul_le_of_le_one_right hc0 (Real.abs_cos_le_one x)).trans hc8
        have h3 := abs_le.mp h2
        have h4 := abs_le.mp (Real.abs_cos_le_one y)
        rw [abs_le]
        constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (inv_pos.mpr hh2)]
        exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh2.le)
      · rw [abs_of_nonneg (by linarith)]
        exact hm
    have hQ : |(h ^ 2)⁻¹ * (2 * Real.sinh h * Real.sin x)| ≤ (h ^ 2)⁻¹ * 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hh2)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hh2.le)
      rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hs0)]
      exact (mul_le_of_le_one_right (mul_nonneg zero_le_two hs0) (Real.abs_sin_le_one x)).trans
        (by linarith)
    have h3 : 3 ≤ (h ^ 2)⁻¹ * 5 := by
      rw [inv_mul_eq_div, le_div_iff₀ hh2]
      linarith
    have e : 16 / h ^ 2 = (h ^ 2)⁻¹ * 16 := by rw [div_eq_inv_mul]
    rw [e]
    linarith
  have ht : 1 ≤ 16 / h ^ 2 := by
    rw [le_div_iff₀ hh2]
    linarith
  have hsum := HC N (h * N) _ hN (HA N h m hh hh' hN hm1 hm) (16 / h ^ 2) ht
  rw [Finset.filter_true_of_mem fun k _ => hmax k] at hsum
  have hlog : 1 + Real.log (16 / h ^ 2) ≤ 4 * (1 + Real.log (1 / h)) := by
    have e : Real.log (16 / h ^ 2) = 4 * Real.log 2 + 2 * Real.log (1 / h) := by
      rw [Real.log_div (by norm_num) hh2.ne', Real.log_pow, show (16 : ℝ) = 2 ^ 4 by norm_num,
        Real.log_pow, one_div, Real.log_inv]
      push_cast
      ring
    have h1 : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by
      rw [le_div_iff₀ hh]
      linarith)
    rw [e]
    linarith [Real.log_two_lt_d9]
  have hR2 : (h * (N : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  calc ((h * N) ^ 2)⁻¹ * ∑ k : Site N, (tiltW h 1 m k)⁻¹
      ≤ ((h * N) ^ 2)⁻¹ * (C * (h * N) ^ 2 * (1 + Real.log (16 / h ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (sq_nonneg _))
    _ = C * (1 + Real.log (16 / h ^ 2)) := by
        rw [mul_comm C, mul_assoc, inv_mul_cancel_left₀ hR2]
    _ ≤ C * (4 * (1 + Real.log (1 / h))) := mul_le_mul_of_nonneg_left hlog hC.le
    _ = 4 * C * (1 + Real.log (1 / h)) := by ring

end AndersonEdge.Annular
