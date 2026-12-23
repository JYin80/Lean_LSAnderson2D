module

public import Anderson2D.Free.Central
public import Anderson2D.Fourier.Multiplier

/-!
# The plane kernel and the profile of Lemma 4

The weight `⟨j⟩⟨n⟩` near the two crossing lines, the ratio `𝓡 = (|α| + η)/η`, the three-range
profile of (12.3), and the plane kernel on `ℤ²` with its resolvent equation, exponential decay,
periodization and cover coordinates.
-/

@[expose] public section

open scoped Real
open Filter Topology MeasureTheory

noncomputable section

namespace Anderson2D.Free

open Anderson2D.Fourier

/-- The weight `⟨j(x−u)⟩⟨n(x−u)⟩` of §12.2, `j = x₁ + x₂`, `n = x₁ − x₂`, cyclic distances. -/
def crossWeight (L : ℕ) [NeZero L] (x u : Site L) : ℝ :=
  (1 + (cyclicDist (x.1 + x.2) (u.1 + u.2) : ℝ)) * (1 + (cyclicDist (x.1 - x.2) (u.1 - u.2) : ℝ))

/-- The ratio `𝓡 = (|α| + η)/η` of §12.2 at `z = α + iη`. -/
def kernelRatio (z : ℂ) : ℝ := (|z.re| + z.im) / z.im

/-- The three-range profile of (12.3) [fr:point] at `t = ρ_u(x)`, with `𝓡 = R`. -/
def kernelProfile (R t : ℝ) : ℝ :=
  if R * t ≤ 1 then (1 + Real.log (1 / (R * t))) ^ 2
  else if t ≤ R then (R * t) ^ (-(1 / 4 : ℝ)) else Real.sqrt R / t

/-- The plane kernel `F^∞(y) = ∫_p e^{ip·y}(h(p) − z)⁻¹` on `ℤ²` in the proof of
Lemma 4 [fr:kernel]. -/
def planeKernel (z : ℂ) (y : ℤ × ℤ) : ℂ :=
  torusAvg fun p =>
    Complex.exp (Complex.I * ((p.1 * y.1 + p.2 * y.2 : ℝ) : ℂ)) * ((symbol p : ℂ) - z)⁻¹

/-! ### The character, the resolvent and linearity of the torus average -/

/-- The character `e^{ip·y}` of the torus at the lattice point `y`. -/
local notation "planeChar " y:arg p:arg =>
  Complex.exp (Complex.I * ((Prod.fst (p : ℝ × ℝ) * Prod.fst (y : ℤ × ℤ) +
    Prod.snd (p : ℝ × ℝ) * Prod.snd (y : ℤ × ℤ) : ℝ) : ℂ))

/-- The symbol is continuous. -/
private lemma plane_continuous_symbol : Continuous symbol := by
  unfold symbol
  fun_prop

/-- The denominator `h(p) − z` does not vanish off the real axis. -/
private lemma plane_symbol_sub_ne_zero (z : ℂ) (hz : 0 < z.im) (p : ℝ × ℝ) :
    (symbol p : ℂ) - z ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
  linarith

/-- The denominator `h(p) − z` does not vanish and `(h(p) − z)⁻¹` is bounded by `1/Im z`. -/
private lemma plane_norm_resolvent_le (z : ℂ) (hz : 0 < z.im) (p : ℝ × ℝ) :
    (symbol p : ℂ) - z ≠ 0 ∧ ‖((symbol p : ℂ) - z)⁻¹‖ ≤ z.im⁻¹ := by
  refine ⟨plane_symbol_sub_ne_zero z hz p, ?_⟩
  rw [norm_inv]
  refine inv_anti₀ hz (le_trans ?_ (Complex.abs_im_le_norm _))
  simp [abs_of_pos hz]

/-- The resolvent is continuous in the frequency. -/
private lemma plane_continuous_resolvent (z : ℂ) (hz : 0 < z.im) :
    Continuous fun p : ℝ × ℝ => ((symbol p : ℂ) - z)⁻¹ :=
  ((Complex.continuous_ofReal.comp plane_continuous_symbol).sub continuous_const).inv₀
    (plane_symbol_sub_ne_zero z hz)

/-- The character is continuous in the frequency. -/
private lemma plane_continuous_char (y : ℤ × ℤ) : Continuous fun p : ℝ × ℝ => planeChar y p := by
  fun_prop

/-- The inner integral of a continuous function is continuous. -/
private lemma plane_continuous_inner {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    Continuous fun a => ∫ b in (0 : ℝ)..2 * π, f (a, b) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun a b => f (a, b)) hf 0 (2 * π)

/-- The torus average is additive on continuous functions. -/
private lemma plane_torusAvg_add {f g : ℝ × ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    torusAvg (fun p => f p + g p) = torusAvg f + torusAvg g := by
  have h : ∀ a : ℝ, ∫ b in (0 : ℝ)..2 * π, (f (a, b) + g (a, b)) =
      (∫ b in (0 : ℝ)..2 * π, f (a, b)) + ∫ b in (0 : ℝ)..2 * π, g (a, b) := fun a =>
    intervalIntegral.integral_add
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp only [torusAvg, h]
  rw [intervalIntegral.integral_add ((plane_continuous_inner hf).intervalIntegrable _ _)
    ((plane_continuous_inner hg).intervalIntegrable _ _), mul_add]

/-- Constants pass through the torus average. -/
private lemma plane_torusAvg_const_mul (c : ℂ) (f : ℝ × ℝ → ℂ) :
    torusAvg (fun p => c * f p) = c * torusAvg f := by
  simp only [torusAvg, intervalIntegral.integral_const_mul]
  ring

/-- A uniform bound passes to the torus average. -/
private lemma plane_norm_torusAvg_le {f : ℝ × ℝ → ℂ} {C : ℝ} (hf : ∀ p, ‖f p‖ ≤ C) :
    ‖torusAvg f‖ ≤ C := by
  have hin : ∀ a : ℝ, ‖∫ b in (0 : ℝ)..2 * π, f (a, b)‖ ≤ C * (2 * π) := fun a => by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun b _ => hf (a, b)).trans_eq ?_
    rw [sub_zero, abs_of_pos Real.two_pi_pos]
  have hout := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
    (C := C * (2 * π)) (f := fun a => ∫ b in (0 : ℝ)..2 * π, f (a, b)) fun a _ => hin a
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hout
  rw [torusAvg, norm_mul, norm_inv, norm_pow, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_nonneg, Complex.norm_ofNat,
    inv_mul_le_iff₀ (by positivity)]
  exact hout.trans_eq (by ring)

/-! ### Orthogonality and the resolvent equation -/

/-- `∫_0^{2π} e^{inp} dp` is `2π` for `n = 0` and vanishes for `n ≠ 0`. -/
private lemma plane_integral_exp_int (n : ℤ) :
    ∫ t in (0 : ℝ)..2 * π, Complex.exp (Complex.I * ((t * n : ℝ) : ℂ)) =
      if n = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp
  · have hc : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr h)
    have hfun : (fun t : ℝ => Complex.exp (Complex.I * ((t * n : ℝ) : ℂ))) =
        fun t : ℝ => Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) := by
      funext t
      congr 1
      push_cast
      ring
    have h1 : Complex.exp (Complex.I * (n : ℂ) * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I n]
      congr 1
      push_cast
      ring
    rw [hfun, integral_exp_mul_complex hc, h1]
    simp

/-- Orthogonality on the torus: the average of `e^{ip·y}` is `1` for `y = 0` and `0`
otherwise. -/
private lemma plane_torusAvg_char (y : ℤ × ℤ) :
    torusAvg (fun p => planeChar y p) = if y = 0 then 1 else 0 := by
  have hsplit : ∀ a b : ℝ, planeChar y (a, b) =
      Complex.exp (Complex.I * ((a * y.1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((b * y.2 : ℝ) : ℂ)) := by
    intro a b
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [torusAvg, hsplit, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, plane_integral_exp_int]
  by_cases h1 : y.1 = 0 <;> by_cases h2 : y.2 = 0 <;> simp [Prod.ext_iff, h1, h2]
  field_simp

/-- The character is multiplicative in the lattice point. -/
private lemma plane_char_add (p : ℝ × ℝ) (y w : ℤ × ℤ) :
    planeChar (y + w) p = planeChar y p * planeChar w p := by
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

/-- The sum of the characters at the four unit vectors is the symbol. -/
private lemma plane_char_shifts (p : ℝ × ℝ) :
    planeChar ((1, 0) : ℤ × ℤ) p + planeChar (-((1, 0) : ℤ × ℤ)) p +
      planeChar ((0, 1) : ℤ × ℤ) p + planeChar (-((0, 1) : ℤ × ℤ)) p = (symbol p : ℂ) := by
  have h : ∀ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) + Complex.exp (-(Complex.I * (t : ℂ))) =
      ((2 * Real.cos t : ℝ) : ℂ) := by
    intro t
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_ofNat, Complex.two_cos,
      neg_mul, mul_comm Complex.I]
  simp only [Prod.fst_neg, Prod.snd_neg, neg_zero, Int.cast_zero, Int.cast_one, Int.cast_neg,
    mul_zero, mul_one, mul_neg, add_zero, zero_add, Complex.ofReal_neg]
  rw [h p.1, add_assoc, h p.2, symbol, Complex.ofReal_add]

/-- Multiplication by the symbol sums the Fourier coefficients at the four unit shifts. -/
private lemma plane_coeff_symbol_mul {g : ℝ × ℝ → ℂ} (hg : Continuous g) (y : ℤ × ℤ) :
    torusAvg (fun p => planeChar y p * ((symbol p : ℂ) * g p)) =
      torusAvg (fun p => planeChar (y + (1, 0)) p * g p) +
        torusAvg (fun p => planeChar (y - (1, 0)) p * g p) +
        torusAvg (fun p => planeChar (y + (0, 1)) p * g p) +
        torusAvg (fun p => planeChar (y - (0, 1)) p * g p) := by
  have hc : ∀ w : ℤ × ℤ, Continuous fun p : ℝ × ℝ => planeChar w p * g p := fun w =>
    (plane_continuous_char w).mul hg
  rw [← plane_torusAvg_add (hc _) (hc _),
    ← plane_torusAvg_add ((hc _).fun_add (hc _)) (hc _),
    ← plane_torusAvg_add (((hc _).fun_add (hc _)).fun_add (hc _)) (hc _)]
  congr 1
  funext p
  rw [sub_eq_add_neg y (1, 0), sub_eq_add_neg y (0, 1), plane_char_add p y (1, 0),
    plane_char_add p y (-(1, 0)), plane_char_add p y (0, 1), plane_char_add p y (-(0, 1)),
    ← plane_char_shifts p]
  ring

/-- `(A − z)F^∞ = δ₀` on `ℤ²` for `Im z > 0`. -/
theorem planeKernel_resolvent (z : ℂ) (hz : 0 < z.im) (y : ℤ × ℤ) :
    planeKernel z (y + (1, 0)) + planeKernel z (y - (1, 0)) + planeKernel z (y + (0, 1)) +
      planeKernel z (y - (0, 1)) - z * planeKernel z y = if y = 0 then 1 else 0 := by
  have hg := plane_continuous_resolvent z hz
  have hk : ∀ w, planeKernel z w =
      torusAvg fun p => planeChar w p * ((symbol p : ℂ) - z)⁻¹ := fun _ => rfl
  have hc : Continuous fun p : ℝ × ℝ => planeChar y p * ((symbol p : ℂ) - z)⁻¹ :=
    (plane_continuous_char y).mul hg
  have hzc : Continuous fun p : ℝ × ℝ => z * (planeChar y p * ((symbol p : ℂ) - z)⁻¹) :=
    continuous_const.mul hc
  simp only [hk]
  rw [← plane_coeff_symbol_mul hg y, ← plane_torusAvg_char y, sub_eq_iff_eq_add,
    ← plane_torusAvg_const_mul z, ← plane_torusAvg_add (plane_continuous_char y) hzc]
  congr 1
  funext p
  have hne := plane_symbol_sub_ne_zero z hz p
  calc planeChar y p * ((symbol p : ℂ) * ((symbol p : ℂ) - z)⁻¹)
      = planeChar y p * (((symbol p : ℂ) - z) * ((symbol p : ℂ) - z)⁻¹) +
          z * (planeChar y p * ((symbol p : ℂ) - z)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hne, mul_one]

/-! ### Decay for `Im z ≤ 1` as the limit of the torus kernels -/

/-- The character has modulus one. -/
private lemma plane_norm_char (y : ℤ × ℤ) (p : ℝ × ℝ) : ‖planeChar y p‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- The character at `y` is `|y|₁`-Lipschitz in the sup metric. -/
private lemma plane_norm_char_sub_le (y : ℤ × ℤ) (p q : ℝ × ℝ) :
    ‖planeChar y p - planeChar y q‖ ≤ (|(y.1 : ℝ)| + |(y.2 : ℝ)|) * dist p q := by
  set a : ℝ := p.1 * y.1 + p.2 * y.2 with ha
  set b : ℝ := q.1 * y.1 + q.2 * y.2 with hb
  have h : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  have h1 : |p.1 - q.1| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have h2 : |p.2 - q.2| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  have hab : a - b = (p.1 - q.1) * y.1 + (p.2 - q.2) * y.2 := by
    rw [ha, hb]
    ring
  rw [Real.norm_eq_abs, hab, add_mul, mul_comm |(y.1 : ℝ)|, mul_comm |(y.2 : ℝ)|]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)

/-- The resolvent is `4/η²`-Lipschitz, `η = Im z > 0`. -/
private lemma plane_norm_resolvent_sub_le (z : ℂ) (hz : 0 < z.im) (p q : ℝ × ℝ) :
    ((symbol p : ℂ) - z ≠ 0 ∧ (symbol q : ℂ) - z ≠ 0) ∧
      ‖((symbol p : ℂ) - z)⁻¹ - ((symbol q : ℂ) - z)⁻¹‖ ≤ 4 / z.im ^ 2 * dist p q := by
  refine ⟨⟨plane_symbol_sub_ne_zero z hz p, plane_symbol_sub_ne_zero z hz q⟩, ?_⟩
  have h1 : |q.1 - p.1| ≤ dist p q := by
    rw [abs_sub_comm, ← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have h2 : |q.2 - p.2| ≤ dist p q := by
    rw [abs_sub_comm, ← Real.dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  have hsym : |symbol q - symbol p| ≤ 4 * dist p q := by
    have c1 := abs_le.mp ((Real.abs_cos_sub_cos_le q.1 p.1).trans h1)
    have c2 := abs_le.mp ((Real.abs_cos_sub_cos_le q.2 p.2).trans h2)
    rw [abs_le]
    unfold symbol
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]
  have hnum : ‖((symbol q : ℂ) - z) - ((symbol p : ℂ) - z)‖ = |symbol q - symbol p| := by
    rw [sub_sub_sub_cancel_right, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [inv_sub_inv (plane_symbol_sub_ne_zero z hz p) (plane_symbol_sub_ne_zero z hz q),
    div_eq_mul_inv, mul_inv, norm_mul, norm_mul, hnum]
  refine (mul_le_mul hsym (mul_le_mul (plane_norm_resolvent_le z hz p).2
    (plane_norm_resolvent_le z hz q).2 (norm_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  ring

/-- The Fourier integrand of `F^∞(y)` is Lipschitz with constant `4/η² + |y|₁/η`. -/
private lemma plane_lipschitz (z : ℂ) (hz : 0 < z.im) (y : ℤ × ℤ) :
    LipschitzWith (Real.toNNReal (4 / z.im ^ 2 + (|(y.1 : ℝ)| + |(y.2 : ℝ)|) / z.im))
      fun p : ℝ × ℝ => planeChar y p * ((symbol p : ℂ) - z)⁻¹ := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  have hsplit : ∀ a b c d : ℂ, a * b - c * d = a * (b - d) + (a - c) * d := fun a b c d => by
    ring
  rw [hsplit, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, plane_norm_char, one_mul]
    exact (plane_norm_resolvent_sub_le z hz p q).2
  · rw [norm_mul]
    refine (mul_le_mul (plane_norm_char_sub_le y p q) (plane_norm_resolvent_le z hz q).2
      (norm_nonneg _) (by positivity)).trans_eq ?_
    ring

/-- A character of `ℤ/L` at an integer site is an exponential of the grid frequency. -/
private lemma plane_stdAddChar (L : ℕ) [NeZero L] (j : ZMod L) (n : ℤ) :
    (ZMod.stdAddChar (j * (n : ZMod L)) : ℂ) =
      Complex.exp (Complex.I * ((freq L j * n : ℝ) : ℂ)) := by
  have h : j * (n : ZMod L) = (((j.val : ℤ) * n : ℤ) : ZMod L) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [h, ZMod.stdAddChar_coe]
  congr 1
  simp only [freq]
  push_cast
  ring

/-- The torus kernel at the residue of `y` is the grid average of the integrand of `F^∞(y)`. -/
private lemma plane_freeKernel_eq_gridAvg (L : ℕ) [NeZero L] (z : ℂ) (y : ℤ × ℤ) :
    freeKernel L z ((y.1 : ZMod L), (y.2 : ZMod L)) 0 =
      gridAvg L fun p => planeChar y p * ((symbol p : ℂ) - z)⁻¹ := by
  simp only [freeKernel, Matrix.of_apply, sub_zero, gridAvg]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [phase, plane_stdAddChar, plane_stdAddChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- On a large side the cyclic distance of the residue of `n` to zero is `|n|`. -/
private lemma plane_cyclicDist (L : ℕ) [NeZero L] (n : ℤ) (h : 2 * n.natAbs < L) :
    cyclicDist (n : ZMod L) 0 = n.natAbs := by
  have hv : (n : ZMod L).valMinAbs = n := by
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, ?_, ?_⟩ <;> omega
  have hc : cyclicDist (n : ZMod L) 0 = (n : ZMod L).valMinAbs.natAbs := by
    rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, sub_zero, zero_sub, ZMod.neg_val]
    split_ifs with h0
    · simp [h0]
    · rfl
  rw [hc, hv]

/-- `|F^∞(y)| ≤ (2/η) e^{−(η/16)|y|₁}` for `0 < η ≤ 1`. -/
theorem planeKernel_norm_le_exp (z : ℂ) (hz : 0 < z.im) (hz1 : z.im ≤ 1) (y : ℤ × ℤ) :
    ‖planeKernel z y‖ ≤ 2 / z.im * Real.exp (-(z.im / 16) * ((|y.1| + |y.2| : ℤ) : ℝ)) := by
  set K : ℝ := 4 / z.im ^ 2 + (|(y.1 : ℝ)| + |(y.2 : ℝ)|) / z.im with hK
  have hK0 : 0 ≤ K := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * π * K / ε)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = N + 2 * (y.1.natAbs + y.2.natAbs) + 1 := ⟨_, rfl⟩
  have : NeZero L := ⟨by omega⟩
  have hgrid := gridAvg_sub_torusAvg_le (L := L) _ _ (plane_lipschitz z hz y)
  rw [← hK, Real.coe_toNNReal _ hK0, ← plane_freeKernel_eq_gridAvg L z y] at hgrid
  have hker := freeKernel_norm_le_exp (L := L) z hz hz1 ((y.1 : ZMod L), (y.2 : ZMod L)) 0
  simp only [Prod.fst_zero, Prod.snd_zero] at hker
  rw [plane_cyclicDist L y.1 (by omega), plane_cyclicDist L y.2 (by omega), Nat.cast_add,
    Nat.cast_natAbs, Nat.cast_natAbs, ← Int.cast_add] at hker
  have herr : 2 * π / L * K ≤ ε := by
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    have h1 : 2 * π * K / ε < L := hN.trans_le (Nat.cast_le.mpr (by omega))
    rw [div_lt_iff₀ hε] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hLpos, mul_comm ε]
    exact h1.le
  have htri := norm_sub_norm_le (planeKernel z y)
    (freeKernel L z ((y.1 : ZMod L), (y.2 : ZMod L)) 0)
  rw [norm_sub_rev] at htri
  have hgrid' : ‖freeKernel L z ((y.1 : ZMod L), (y.2 : ZMod L)) 0 - planeKernel z y‖ ≤
      2 * π / L * K := hgrid
  linarith

/-! ### Absolute summability for every `Im z > 0` -/

/-- Multiplication by the symbol raises the `ℓ¹` degree of the Fourier coefficients by at most
one. -/
private lemma plane_coeff_symbol_eq_zero {g : ℝ × ℝ → ℂ} (hg : Continuous g) (d : ℕ)
    (h : ∀ y : ℤ × ℤ, d < y.1.natAbs + y.2.natAbs →
      torusAvg (fun p => planeChar y p * g p) = 0)
    (y : ℤ × ℤ) (hy : d + 1 < y.1.natAbs + y.2.natAbs) :
    torusAvg (fun p => planeChar y p * ((symbol p : ℂ) * g p)) = 0 := by
  have h1 : d < (y + (1, 0)).1.natAbs + (y + (1, 0)).2.natAbs := by
    simp only [Prod.fst_add, Prod.snd_add, add_zero]
    omega
  have h2 : d < (y - (1, 0)).1.natAbs + (y - (1, 0)).2.natAbs := by
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
    omega
  have h3 : d < (y + (0, 1)).1.natAbs + (y + (0, 1)).2.natAbs := by
    simp only [Prod.fst_add, Prod.snd_add, add_zero]
    omega
  have h4 : d < (y - (0, 1)).1.natAbs + (y - (0, 1)).2.natAbs := by
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
    omega
  rw [plane_coeff_symbol_mul hg, h _ h1, h _ h2, h _ h3, h _ h4]
  simp

/-- The Fourier coefficients of `(h − z̄) qⁿ`, `q = 1 − ((h − α)² + η²)/M`, vanish beyond
`ℓ¹` length `2n + 1`. -/
private lemma plane_coeff_pow_eq_zero (z : ℂ) (M : ℝ) (n : ℕ) (y : ℤ × ℤ)
    (hy : 2 * n + 1 < y.1.natAbs + y.2.natAbs) :
    torusAvg (fun p => planeChar y p * (((symbol p : ℂ) - (starRingEnd ℂ) z) *
      ((1 - ((symbol p - z.re) ^ 2 + z.im ^ 2) / M : ℝ) : ℂ) ^ n)) = 0 := by
  induction n generalizing y with
  | zero =>
    have h1 : ∀ w : ℤ × ℤ, 0 < w.1.natAbs + w.2.natAbs →
        torusAvg (fun p => planeChar w p * (1 : ℂ)) = 0 := by
      intro w hw
      simp only [mul_one]
      rw [plane_torusAvg_char, ite_eq_right]
      rintro rfl
      simp at hw
    have hA := plane_coeff_symbol_eq_zero continuous_const 0 h1 y (by omega)
    have hB := h1 y (by omega)
    have hfun : (fun p : ℝ × ℝ => planeChar y p * (((symbol p : ℂ) - (starRingEnd ℂ) z) *
          ((1 - ((symbol p - z.re) ^ 2 + z.im ^ 2) / M : ℝ) : ℂ) ^ 0)) =
        fun p => planeChar y p * ((symbol p : ℂ) * 1) +
          -(starRingEnd ℂ) z * (planeChar y p * 1) := by
      funext p
      ring
    have hc1 : Continuous fun p : ℝ × ℝ => planeChar y p * ((symbol p : ℂ) * 1) :=
      (plane_continuous_char y).mul
        ((Complex.continuous_ofReal.comp plane_continuous_symbol).mul continuous_const)
    have hc2 : Continuous fun p : ℝ × ℝ => -(starRingEnd ℂ) z * (planeChar y p * 1) :=
      continuous_const.mul ((plane_continuous_char y).mul continuous_const)
    rw [hfun, plane_torusAvg_add hc1 hc2, plane_torusAvg_const_mul, hA, hB, mul_zero, add_zero]
  | succ n ih =>
    set g : ℝ × ℝ → ℂ := fun p => ((symbol p : ℂ) - (starRingEnd ℂ) z) *
      ((1 - ((symbol p - z.re) ^ 2 + z.im ^ 2) / M : ℝ) : ℂ) ^ n with hg
    have hs : Continuous fun p : ℝ × ℝ => (symbol p : ℂ) :=
      Complex.continuous_ofReal.comp plane_continuous_symbol
    have hgc : Continuous g := by
      have := plane_continuous_symbol
      rw [hg]
      fun_prop
    have h1 : torusAvg (fun p => planeChar y p * g p) = 0 := ih y (by omega)
    have h2 : torusAvg (fun p => planeChar y p * ((symbol p : ℂ) * g p)) = 0 :=
      plane_coeff_symbol_eq_zero hgc (2 * n + 1) ih y (by omega)
    have h3 : torusAvg (fun p => planeChar y p * ((symbol p : ℂ) * ((symbol p : ℂ) * g p))) = 0 :=
      plane_coeff_symbol_eq_zero (hs.mul hgc) (2 * n + 2)
        (fun w hw => plane_coeff_symbol_eq_zero hgc (2 * n + 1) ih w hw) y (by omega)
    set c0 : ℂ := ((1 - (z.re ^ 2 + z.im ^ 2) / M : ℝ) : ℂ) with hc0
    set c1 : ℂ := ((2 * z.re / M : ℝ) : ℂ) with hc1
    set c2 : ℂ := ((-1 / M : ℝ) : ℂ) with hc2
    have hfun : (fun p : ℝ × ℝ => planeChar y p * (((symbol p : ℂ) - (starRingEnd ℂ) z) *
          ((1 - ((symbol p - z.re) ^ 2 + z.im ^ 2) / M : ℝ) : ℂ) ^ (n + 1))) =
        fun p => c0 * (planeChar y p * g p) +
          c1 * (planeChar y p * ((symbol p : ℂ) * g p)) +
          c2 * (planeChar y p * ((symbol p : ℂ) * ((symbol p : ℂ) * g p))) := by
      funext p
      have hq : ((1 - ((symbol p - z.re) ^ 2 + z.im ^ 2) / M : ℝ) : ℂ) =
          c0 + c1 * (symbol p : ℂ) + c2 * ((symbol p : ℂ) * (symbol p : ℂ)) := by
        rw [hc0, hc1, hc2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Complex.ofReal_add, ← Complex.ofReal_add]
        congr 1
        ring
      rw [hg]
      simp only
      rw [pow_succ _ n, hq]
      ring
    have hd1 : Continuous fun p : ℝ × ℝ => c0 * (planeChar y p * g p) :=
      continuous_const.mul ((plane_continuous_char y).mul hgc)
    have hd2 : Continuous fun p : ℝ × ℝ => c1 * (planeChar y p * ((symbol p : ℂ) * g p)) :=
      continuous_const.mul ((plane_continuous_char y).mul (hs.mul hgc))
    have hd3 : Continuous fun p : ℝ × ℝ =>
        c2 * (planeChar y p * ((symbol p : ℂ) * ((symbol p : ℂ) * g p))) :=
      continuous_const.mul ((plane_continuous_char y).mul (hs.mul (hs.mul hgc)))
    rw [hfun, plane_torusAvg_add (hd1.fun_add hd2) hd3, plane_torusAvg_add hd1 hd2,
      plane_torusAvg_const_mul, plane_torusAvg_const_mul, plane_torusAvg_const_mul, h1, h2, h3]
    simp

/-- The truncated resolvent expansion: for `|y|₁ ≥ 2n` the coefficient `F^∞(y)` is the
coefficient of `qⁿ (h − z)⁻¹`. -/
private lemma plane_kernel_eq_pow (z : ℂ) (hz : 0 < z.im) (M : ℝ) (hM : M ≠ 0) (n : ℕ)
    (y : ℤ × ℤ) (hy : 2 * n ≤ y.1.natAbs + y.2.natAbs) :
    planeKernel z y = torusAvg fun p => planeChar y p *
      (((1 - ((symbol p - z.re) ^ 2 + z.im ^ 2) / M : ℝ) : ℂ) ^ n *
        ((symbol p : ℂ) - z)⁻¹) := by
  induction n with
  | zero => simp only [pow_zero, one_mul, planeKernel]
  | succ n ih =>
    rw [ih (by omega)]
    have hs := plane_continuous_symbol
    have hr := plane_continuous_resolvent z hz
    have hc1 : Continuous fun p : ℝ × ℝ => planeChar y p *
        (((1 - ((symbol p - z.re) ^ 2 + z.im ^ 2) / M : ℝ) : ℂ) ^ (n + 1) *
          ((symbol p : ℂ) - z)⁻¹) := by
      fun_prop
    have hc2 : Continuous fun p : ℝ × ℝ => (M : ℂ)⁻¹ * (planeChar y p *
        (((symbol p : ℂ) - (starRingEnd ℂ) z) *
          ((1 - ((symbol p - z.re) ^ 2 + z.im ^ 2) / M : ℝ) : ℂ) ^ n)) := by
      fun_prop
    have hfun : (fun p : ℝ × ℝ => planeChar y p *
          (((1 - ((symbol p - z.re) ^ 2 + z.im ^ 2) / M : ℝ) : ℂ) ^ n *
            ((symbol p : ℂ) - z)⁻¹)) =
        fun p => planeChar y p *
            (((1 - ((symbol p - z.re) ^ 2 + z.im ^ 2) / M : ℝ) : ℂ) ^ (n + 1) *
              ((symbol p : ℂ) - z)⁻¹) +
          (M : ℂ)⁻¹ * (planeChar y p * (((symbol p : ℂ) - (starRingEnd ℂ) z) *
            ((1 - ((symbol p - z.re) ^ 2 + z.im ^ 2) / M : ℝ) : ℂ) ^ n)) := by
      funext p
      have hne := plane_symbol_sub_ne_zero z hz p
      have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
      have hprod : (((symbol p - z.re) ^ 2 + z.im ^ 2 : ℝ) : ℂ) =
          ((symbol p : ℂ) - z) * ((symbol p : ℂ) - (starRingEnd ℂ) z) := by
        apply Complex.ext <;> simp [pow_two]
        ring
      have hq : ((1 - ((symbol p - z.re) ^ 2 + z.im ^ 2) / M : ℝ) : ℂ) =
          1 - ((symbol p : ℂ) - z) * ((symbol p : ℂ) - (starRingEnd ℂ) z) / (M : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, hprod]
      rw [pow_succ _ n, hq]
      field_simp
      ring
    rw [hfun, plane_torusAvg_add hc1 hc2, plane_torusAvg_const_mul,
      plane_coeff_pow_eq_zero z M n y (by omega), mul_zero, add_zero]

/-- Geometric decay of the plane kernel in the `ℓ¹` length, for every `Im z > 0`. -/
private lemma plane_norm_le_geometric (z : ℂ) (hz : 0 < z.im) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ y : ℤ × ℤ, ‖planeKernel z y‖ ≤ C * (r ^ y.1.natAbs * r ^ y.2.natAbs) := by
  set a : ℝ := 4 + |z.re| with ha
  set M : ℝ := a ^ 2 + z.im ^ 2 with hM
  have ha0 : 0 < a := by positivity
  have hM0 : 0 < M := by positivity
  set θ : ℝ := a ^ 2 / M with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one hM0, hM]
    have : 0 < z.im ^ 2 := by positivity
    linarith
  set r : ℝ := Real.sqrt θ with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hθ0
  have hr1 : r < 1 := by
    rw [hr, Real.sqrt_lt' one_pos, one_pow]
    exact hθ1
  have hr2 : r ^ 2 = θ := Real.sq_sqrt hθ0.le
  refine ⟨(r * z.im)⁻¹, r, by positivity, hr0.le, hr1, fun y => ?_⟩
  set m := y.1.natAbs + y.2.natAbs with hm
  set n := m / 2 with hn
  have hq : ∀ p : ℝ × ℝ, 0 ≤ 1 - ((symbol p - z.re) ^ 2 + z.im ^ 2) / M ∧
      1 - ((symbol p - z.re) ^ 2 + z.im ^ 2) / M ≤ θ := by
    intro p
    have hsym : |symbol p| ≤ 4 := by
      have h1 := abs_le.mp (Real.abs_cos_le_one p.1)
      have h2 := abs_le.mp (Real.abs_cos_le_one p.2)
      rw [abs_le]
      unfold symbol
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hsq : (symbol p - z.re) ^ 2 ≤ a ^ 2 := by
      refine sq_le_sq' ?_ ?_ <;>
        linarith [abs_le.mp hsym, neg_abs_le z.re, le_abs_self z.re]
    constructor
    · rw [sub_nonneg, div_le_one hM0, hM]
      linarith
    · have hθ' : θ = 1 - z.im ^ 2 / M := by
        rw [hθ, eq_sub_iff_add_eq, ← add_div, ← hM, div_self hM0.ne']
      rw [hθ']
      have : z.im ^ 2 / M ≤ ((symbol p - z.re) ^ 2 + z.im ^ 2) / M :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) hM0.le
      linarith
  have hbound : ‖planeKernel z y‖ ≤ θ ^ n * z.im⁻¹ := by
    rw [plane_kernel_eq_pow z hz M hM0.ne' n y (by omega)]
    refine plane_norm_torusAvg_le fun p => ?_
    rw [norm_mul, plane_norm_char, one_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (hq p).1]
    exact mul_le_mul (pow_le_pow_left₀ (hq p).1 (hq p).2 n) (plane_norm_resolvent_le z hz p).2
      (norm_nonneg _) (by positivity)
  have hpow : θ ^ n ≤ r ^ m / r := by
    rw [← hr2, ← pow_mul, le_div_iff₀ hr0, ← pow_succ]
    exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
  refine hbound.trans ((mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq ?_)
  rw [hm, pow_add, mul_inv]
  ring

/-- The plane kernel is absolutely summable over `ℤ²` for `Im z > 0`. -/
private lemma plane_summable (z : ℂ) (hz : 0 < z.im) : Summable (planeKernel z) := by
  obtain ⟨C, r, -, hr0, hr1, h⟩ := plane_norm_le_geometric z hz
  have hZ : Summable fun n : ℤ => r ^ n.natAbs := by
    refine Summable.of_nat_of_neg ?_ ?_ <;>
      simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
        summable_geometric_of_lt_one hr0 hr1
  have h2 : Summable fun y : ℤ × ℤ => r ^ y.1.natAbs * r ^ y.2.natAbs :=
    hZ.mul_of_nonneg hZ (fun _ => pow_nonneg hr0 _) (fun _ => pow_nonneg hr0 _)
  exact Summable.of_norm_bounded (h2.mul_left C) h

/-! ### Periodization -/

/-- The adjacency applied to a vector sums the four shifted entries. -/
private lemma plane_hopping_mulVec (L : ℕ) [NeZero L] (v : Site L → ℂ) (a : Site L) :
    (hopping L).mulVec v a =
      v (a + (1, 0)) + v (a - (1, 0)) + v (a + (0, 1)) + v (a - (0, 1)) := by
  simp only [Matrix.mulVec, dotProduct, hopping, Matrix.of_apply, add_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The torus kernel is the periodization of the plane kernel for `Im z > 0`. -/
theorem freeKernel_hasSum_planeKernel (L : ℕ) [NeZero L] (z : ℂ) (hz : 0 < z.im)
    (x u : Site L) :
    HasSum (fun k : ℤ × ℤ => planeKernel z
      (((x - u).1.val : ℤ) + L * k.1, ((x - u).2.val : ℤ) + L * k.2)) (freeKernel L z x u) := by
  have hL : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne L)
  have hsw : ∀ w : ℤ × ℤ,
      Summable fun k : ℤ × ℤ => planeKernel z (w.1 + L * k.1, w.2 + L * k.2) := by
    intro w
    refine (plane_summable z hz).comp_injective
      (i := fun k : ℤ × ℤ => (w.1 + L * k.1, w.2 + L * k.2)) fun k k' h => ?_
    simp only [Prod.mk.injEq, add_right_inj] at h
    exact Prod.ext (mul_left_cancel₀ hL h.1) (mul_left_cancel₀ hL h.2)
  set P : ℤ × ℤ → ℂ := fun w => ∑' k : ℤ × ℤ, planeKernel z (w.1 + L * k.1, w.2 + L * k.2)
    with hPdef
  have hP : ∀ w w' : ℤ × ℤ, (w.1 : ZMod L) = w'.1 → (w.2 : ZMod L) = w'.2 → P w = P w' := by
    intro w w' h1 h2
    obtain ⟨m1, hm1⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
    obtain ⟨m2, hm2⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2
    refine ((Equiv.addRight (m1, m2)).tsum_eq
      (fun k : ℤ × ℤ => planeKernel z (w.1 + L * k.1, w.2 + L * k.2))).symm.trans
      (tsum_congr fun k => congrArg (planeKernel z) (Prod.ext ?_ ?_))
    · simp only [Equiv.coe_addRight, Prod.fst_add]
      linear_combination -hm1
    · simp only [Equiv.coe_addRight, Prod.snd_add]
      linear_combination -hm2
  set lft : Site L → ℤ × ℤ := fun a => ((a.1.val : ℤ), (a.2.val : ℤ)) with hlft
  have hl1 : ∀ a : Site L, ((lft a).1 : ZMod L) = a.1 := fun a => by
    simp only [hlft, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hl2 : ∀ a : Site L, ((lft a).2 : ZMod L) = a.2 := fun a => by
    simp only [hlft, Int.cast_natCast, ZMod.natCast_zmod_val]
  set v : Site L → ℂ := fun a => P (lft (a - u)) with hv
  have hshift : ∀ (a s : Site L) (e : ℤ × ℤ), (e.1 : ZMod L) = s.1 → (e.2 : ZMod L) = s.2 →
      v (a + s) = P (lft (a - u) + e) := by
    intro a s e he1 he2
    refine hP _ _ ?_ ?_
    · rw [Prod.fst_add, Int.cast_add, hl1, hl1, he1, add_sub_right_comm, Prod.fst_add]
    · rw [Prod.snd_add, Int.cast_add, hl2, hl2, he2, add_sub_right_comm, Prod.snd_add]
  have hPe : ∀ w e : ℤ × ℤ,
      HasSum (fun k : ℤ × ℤ => planeKernel z ((w.1 + L * k.1, w.2 + L * k.2) + e))
        (P (w + e)) := by
    intro w e
    have h := (hsw (w + e)).hasSum
    have hfun : (fun k : ℤ × ℤ => planeKernel z ((w.1 + L * k.1, w.2 + L * k.2) + e)) =
        fun k => planeKernel z ((w + e).1 + L * k.1, (w + e).2 + L * k.2) := by
      funext k
      refine congrArg (planeKernel z) (Prod.ext ?_ ?_)
      · simp only [Prod.fst_add]
        ring
      · simp only [Prod.snd_add]
        ring
    rw [hfun]
    exact h
  have hres : (hopping L - z • (1 : Matrix (Site L) (Site L) ℂ)).mulVec v = Pi.single u 1 := by
    funext a
    set w := lft (a - u) with hw
    have e1 : v (a + (1, 0)) = P (w + (1, 0)) := hshift a (1, 0) (1, 0) (by simp) (by simp)
    have e2 : v (a - (1, 0)) = P (w - (1, 0)) := by
      rw [sub_eq_add_neg a, sub_eq_add_neg w]
      exact hshift a (-(1, 0)) (-(1, 0)) (by simp) (by simp)
    have e3 : v (a + (0, 1)) = P (w + (0, 1)) := hshift a (0, 1) (0, 1) (by simp) (by simp)
    have e4 : v (a - (0, 1)) = P (w - (0, 1)) := by
      rw [sub_eq_add_neg a, sub_eq_add_neg w]
      exact hshift a (-(0, 1)) (-(0, 1)) (by simp) (by simp)
    have e0 : v a = P w := rfl
    have hsum : HasSum
        (fun k : ℤ × ℤ => if (w.1 + L * k.1, w.2 + L * k.2) = (0 : ℤ × ℤ) then (1 : ℂ) else 0)
        (P (w + (1, 0)) + P (w - (1, 0)) + P (w + (0, 1)) + P (w - (0, 1)) - z * P w) := by
      have h := (((hPe w (1, 0)).add (hPe w (-(1, 0)))).add (hPe w (0, 1))).add
        (hPe w (-(0, 1)))
      simp only [← sub_eq_add_neg] at h
      have h' := h.sub ((hsw w).hasSum.mul_left z)
      simp only [planeKernel_resolvent z hz] at h'
      exact h'
    have hdelta : HasSum
        (fun k : ℤ × ℤ => if (w.1 + L * k.1, w.2 + L * k.2) = (0 : ℤ × ℤ) then (1 : ℂ) else 0)
        (Pi.single (M := fun _ : Site L => ℂ) u 1 a) := by
      by_cases hau : a = u
      · subst hau
        have hw0 : w = 0 := by
          rw [hw, sub_self]
          simp [hlft]
        have hfun : (fun k : ℤ × ℤ =>
              if (w.1 + L * k.1, w.2 + L * k.2) = (0 : ℤ × ℤ) then (1 : ℂ) else 0) =
            fun k => if k = 0 then 1 else 0 := by
          funext k
          simp [hw0, Prod.ext_iff, NeZero.ne L]
        rw [hfun, Pi.single_eq_same]
        exact hasSum_ite_eq 0 1
      · have hfun : (fun k : ℤ × ℤ =>
              if (w.1 + L * k.1, w.2 + L * k.2) = (0 : ℤ × ℤ) then (1 : ℂ) else 0) =
            fun _ => 0 := by
          funext k
          refine ite_eq_right fun h => hau (sub_eq_zero.mp ?_)
          rw [Prod.mk_eq_zero] at h
          have h1 := congrArg (Int.cast : ℤ → ZMod L) h.1
          have h2 := congrArg (Int.cast : ℤ → ZMod L) h.2
          simp only [hw, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_zero,
            ZMod.natCast_self, zero_mul, add_zero, hl1, hl2] at h1 h2
          exact Prod.ext h1 h2
        rw [hfun, Pi.single_eq_of_ne hau]
        exact hasSum_zero
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul, plane_hopping_mulVec, e1, e2, e3, e4, e0]
    exact hsum.unique hdelta
  have hinv : freeKernel L z * (hopping L - z • (1 : Matrix (Site L) (Site L) ℂ)) = 1 :=
    mul_eq_one_comm.mp (hopping_sub_smul_mul_freeKernel z hz.ne')
  have hvF : v = (freeKernel L z).mulVec (Pi.single u 1) := by
    rw [← hres, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hx : P (lft (x - u)) = freeKernel L z x u := by
    have h := congrFun hvF x
    rw [Matrix.mulVec_single_one] at h
    exact h
  rw [← hx]
  exact (hsw (lft (x - u))).hasSum

/-! ### Cover coordinates -/

/-- The cover `(u, v) ↦ (u + v, u − v)` of the torus preserves the integral of a continuous
doubly periodic function. -/
private lemma plane_integral_haar_cover (F : ℝ × ℝ → ℂ) (hF : Continuous F)
    (h1 : ∀ a b : ℝ, F (a + 2 * π, b) = F (a, b)) (h2 : ∀ a b : ℝ, F (a, b + 2 * π) = F (a, b)) :
    ∫ u in (0 : ℝ)..2 * π, ∫ v in (0 : ℝ)..2 * π, F (u + v, u - v) =
      ∫ a in (0 : ℝ)..2 * π, ∫ b in (0 : ℝ)..2 * π, F (a, b) := by
  have hstep1 : ∀ u : ℝ, ∫ v in (0 : ℝ)..2 * π, F (u + v, u - v) =
      ∫ w in (0 : ℝ)..2 * π, F (w, 2 * u - w) := by
    intro u
    have hper : Function.Periodic (fun w => F (w, 2 * u - w)) (2 * π) := by
      intro w
      simp only
      rw [show 2 * u - (w + 2 * π) = 2 * u - w - 2 * π by ring, h1,
        ← h2 w (2 * u - w - 2 * π), sub_add_cancel]
    have h := intervalIntegral.integral_comp_add_left (fun w => F (w, 2 * u - w)) u
      (a := 0) (b := 2 * π)
    calc ∫ v in (0 : ℝ)..2 * π, F (u + v, u - v)
        = ∫ v in (0 : ℝ)..2 * π, F (u + v, 2 * u - (u + v)) :=
          intervalIntegral.integral_congr fun v _ => by
            congr 2
            ring
      _ = ∫ w in u + 0..u + 2 * π, F (w, 2 * u - w) := h
      _ = ∫ w in (0 : ℝ)..0 + 2 * π, F (w, 2 * u - w) := by
          rw [add_zero]
          exact hper.intervalIntegral_add_eq u 0
      _ = _ := by rw [zero_add]
  have hstep3 : ∀ w : ℝ, ∫ u in (0 : ℝ)..2 * π, F (w, 2 * u - w) =
      ∫ b in (0 : ℝ)..2 * π, F (w, b) := by
    intro w
    have hper : Function.Periodic (fun b => F (w, b)) (2 * π) := fun b => h2 w b
    have hint : ∀ a c : ℝ, IntervalIntegrable (fun b => F (w, b)) volume a c := fun a c =>
      (hF.comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable a c
    rw [intervalIntegral.integral_comp_mul_sub (fun b => F (w, b)) two_ne_zero w,
      show 2 * (2 * π) - w = (-w + 2 * π) + 2 * π by ring, show (2 : ℝ) * 0 - w = -w by ring,
      ← intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      hper.intervalIntegral_add_eq (-w) 0, hper.intervalIntegral_add_eq (-w + 2 * π) 0, zero_add,
      Complex.real_smul]
    push_cast
    ring
  rw [intervalIntegral.integral_congr (fun u _ => hstep1 u), intervalIntegral_intervalIntegral_swap]
  · exact intervalIntegral.integral_congr (fun w _ => hstep3 w)
  · have hc : Continuous (Function.uncurry fun u w : ℝ => F (w, 2 * u - w)) := by
      apply hF.comp
      fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

/-- The plane kernel in the cover coordinates `p = (u + v, u − v)`:
`F^∞(y) = (2π)⁻² ∫∫ e^{i(uj + vn)}(4 cos u cos v − z)⁻¹ du dv`, `j = y₁ + y₂`, `n = y₁ − y₂`. -/
theorem planeKernel_eq_cover (z : ℂ) (hz : 0 < z.im) (y : ℤ × ℤ) :
    planeKernel z y = ((2 * π : ℂ) ^ 2)⁻¹ * ∫ u in (0 : ℝ)..2 * π, ∫ v in (0 : ℝ)..2 * π,
      Complex.exp (Complex.I * ((u * (y.1 + y.2 : ℤ) + v * (y.1 - y.2 : ℤ) : ℝ) : ℂ)) *
        (((4 * Real.cos u * Real.cos v : ℝ) : ℂ) - z)⁻¹ := by
  set F : ℝ × ℝ → ℂ := fun p => planeChar y p * ((symbol p : ℂ) - z)⁻¹ with hFdef
  have hF : Continuous F := (plane_continuous_char y).mul (plane_continuous_resolvent z hz)
  have hper : ∀ (t : ℝ) (n : ℤ),
      Complex.exp (Complex.I * (((t + 2 * π) * n : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((t * n : ℝ) : ℂ)) := by
    intro t n
    rw [show Complex.I * (((t + 2 * π) * n : ℝ) : ℂ) =
        Complex.I * ((t * n : ℝ) : ℂ) + (n : ℂ) * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsplit : ∀ a b : ℝ, planeChar y (a, b) =
      Complex.exp (Complex.I * ((a * y.1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((b * y.2 : ℝ) : ℂ)) := by
    intro a b
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h1 : ∀ a b : ℝ, F (a + 2 * π, b) = F (a, b) := by
    intro a b
    simp only [hFdef]
    rw [hsplit, hsplit, hper]
    simp only [symbol, Real.cos_add_two_pi]
  have h2 : ∀ a b : ℝ, F (a, b + 2 * π) = F (a, b) := by
    intro a b
    simp only [hFdef]
    rw [hsplit, hsplit, hper]
    simp only [symbol, Real.cos_add_two_pi]
  have hcover := plane_integral_haar_cover F hF h1 h2
  have hpt : ∀ u v : ℝ, F (u + v, u - v) =
      Complex.exp (Complex.I * ((u * (y.1 + y.2 : ℤ) + v * (y.1 - y.2 : ℤ) : ℝ) : ℂ)) *
        (((4 * Real.cos u * Real.cos v : ℝ) : ℂ) - z)⁻¹ := by
    intro u v
    have hsym : symbol (u + v, u - v) = 4 * Real.cos u * Real.cos v := by
      simp only [symbol, Real.cos_add, Real.cos_sub]
      ring
    simp only [hFdef, hsym]
    congr 3
    push_cast
    ring
  simp only [hpt] at hcover
  rw [hcover]
  rfl

/-! ### Monotonicity of the profile -/

/-- The profile of (12.3) [fr:point] is nonincreasing in `t > 0` for `𝓡 ≥ 1`. -/
theorem kernelProfile_antitoneOn (R : ℝ) (hR : 1 ≤ R) :
    AntitoneOn (kernelProfile R) (Set.Ioi 0) := by
  intro s hs t ht hst
  rw [Set.mem_Ioi] at hs ht
  have hR0 : 0 < R := one_pos.trans_le hR
  have hRs : 0 < R * s := mul_pos hR0 hs
  have hmono : R * s ≤ R * t := mul_le_mul_of_nonneg_left hst hR0.le
  have hfirst : R * s ≤ 1 → 1 ≤ (1 + Real.log (1 / (R * s))) ^ 2 := fun h => by
    have : 0 ≤ Real.log (1 / (R * s)) := Real.log_nonneg (by rw [le_div_iff₀ hRs]; linarith)
    exact one_le_pow₀ (by linarith)
  unfold kernelProfile
  by_cases ht1 : R * t ≤ 1
  · have hs1 : R * s ≤ 1 := hmono.trans ht1
    rw [ite_eq_left ht1, ite_eq_left hs1]
    have h0 : 0 ≤ Real.log (1 / (R * t)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (mul_pos hR0 ht)]; linarith)
    have hle : Real.log (1 / (R * t)) ≤ Real.log (1 / (R * s)) :=
      Real.log_le_log (one_div_pos.mpr (mul_pos hR0 ht)) (one_div_le_one_div_of_le hRs hmono)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [ite_eq_right ht1]
  have ht1' : 1 ≤ R * t := (lt_of_not_ge ht1).le
  by_cases htR : t ≤ R
  · rw [ite_eq_left htR]
    by_cases hs1 : R * s ≤ 1
    · rw [ite_eq_left hs1]
      exact (Real.rpow_le_one_of_one_le_of_nonpos ht1' (by norm_num)).trans (hfirst hs1)
    · rw [ite_eq_right hs1, ite_eq_left (hst.trans htR)]
      exact Real.rpow_le_rpow_of_nonpos hRs hmono (by norm_num)
  rw [ite_eq_right htR]
  have htR' : R ≤ t := (lt_of_not_ge htR).le
  have hjoin : Real.sqrt R / R = (R * R) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hR0.le hR0.le, ← Real.rpow_add hR0,
      ← Real.rpow_sub_one hR0.ne']
    norm_num
  have hlt : Real.sqrt R / t ≤ Real.sqrt R / R :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hR0 htR'
  have hle1 : Real.sqrt R / R ≤ 1 := by
    rw [div_le_one hR0, Real.sqrt_le_left hR0.le]
    nlinarith
  by_cases hs1 : R * s ≤ 1
  · rw [ite_eq_left hs1]
    exact (hlt.trans hle1).trans (hfirst hs1)
  rw [ite_eq_right hs1]
  by_cases hsR : s ≤ R
  · rw [ite_eq_left hsR]
    refine hlt.trans (hjoin.trans_le ?_)
    exact Real.rpow_le_rpow_of_nonpos hRs (mul_le_mul_of_nonneg_left hsR hR0.le) (by norm_num)
  · rw [ite_eq_right hsR]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hs hst

end Anderson2D.Free
