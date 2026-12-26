module

public import AndersonEdge.Mesh.Gauge

/-!
# Decay of the kernel of `Y`

The exponentially weighted square sum (8.6) [disp:proxy:6] and the sum of the standard deviations
over the tiles.
-/

@[expose] public section

open MeasureTheory Anderson2D.Fourier

noncomputable section

namespace AndersonEdge

/-- The kernel `M(z)` of `(1 + h⁻²(4 - A))⁻¹` at `h = r / N`, before (8.6) [disp:proxy:6]. -/
def massKernel {N : ℕ} [NeZero N] (r : ℝ) (z : Site N) : ℝ :=
  (((N : ℂ) ^ 2)⁻¹ * ∑ k, ((r ^ 2 / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) * phase N k z).re

/-- The four unit steps of the grid, §3.1 [ext:2.1]. -/
def kernel_step (N : ℕ) : Fin 4 → Site N := ![(1, 0), -(1, 0), (0, 1), -(0, 1)]

/-! ### Characters and the symbol of `L_N` -/

section Characters

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The symbol `ρ` is nonnegative, §3.1 [ext:2.1]. -/
private lemma kernel_symbol_nonneg (k : Site N) : 0 ≤ gridSymbol k := by
  unfold gridSymbol
  positivity

/-- A character is symmetric in the frequency and the site, §3.1 [ext:2.1]. -/
private lemma kernel_phase_comm (k x : Site N) : phase N k x = phase N x k := by
  simp only [phase, mul_comm]

/-- A character is multiplicative in the site, §3.1 [ext:2.1]. -/
private lemma kernel_phase_add (k x y : Site N) :
    phase N k (x + y) = phase N k x * phase N k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

/-- Conjugation of a character reflects the site, §3.1 [ext:2.1]. -/
private lemma kernel_phase_star (k x : Site N) : star (phase N k x) = phase N k (-x) := by
  simp only [← starRingEnd_apply, phase, map_mul, Prod.fst_neg, Prod.snd_neg, mul_neg,
    AddChar.map_neg_eq_conj]

/-- The squared distance of a character of `ℤ/N` from one, §3.1 [ext:2.1]. -/
private lemma kernel_norm_sub_one (j : ZMod N) :
    ‖(ZMod.stdAddChar j : ℂ) - 1‖ ^ 2 = 4 * Real.sin (Real.pi * j.val / N) ^ 2 := by
  have h : (ZMod.stdAddChar j : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * j.val / N : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  have harg : 2 * Real.pi * j.val / N / 2 = Real.pi * j.val / N := by ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, harg, Real.norm_eq_abs, sq_abs]
  ring

/-- `ρ(k)` through the characters at the two unit steps, §3.1 [ext:2.1]. -/
private lemma kernel_symbol_eq_norm (k : Site N) :
    gridSymbol k = (N : ℝ) ^ 2 * (‖phase N k (1, 0) - 1‖ ^ 2 + ‖phase N k (0, 1) - 1‖ ^ 2) := by
  have h1 : phase N k (1, 0) = ZMod.stdAddChar k.1 := by
    simp [phase]
  have h2 : phase N k (0, 1) = ZMod.stdAddChar k.2 := by
    simp [phase]
  rw [h1, h2, kernel_norm_sub_one, kernel_norm_sub_one, gridSymbol]
  ring

/-- A reflected step has the same distance from one, §3.1 [ext:2.1]. -/
private lemma kernel_norm_step_neg (k e : Site N) :
    ‖phase N k (-e) - 1‖ = ‖phase N k e - 1‖ := by
  have h : phase N k (-e) - 1 = (starRingEnd ℂ) (phase N k e - 1) := by
    rw [map_sub, map_one, starRingEnd_apply, kernel_phase_star]
  rw [h, RCLike.norm_conj]

/-- One step costs at most the symbol: `|N(e_k(e) - 1)|² ≤ ρ(k)`, §3.1 [ext:2.1]. -/
private lemma kernel_step_le (k : Site N) (i : Fin 4) :
    ((N : ℝ) * ‖phase N k (kernel_step N i) - 1‖) ^ 2 ≤
      gridSymbol k := by
  have h1 : 0 ≤ (N : ℝ) ^ 2 * ‖phase N k (1, 0) - 1‖ ^ 2 := by positivity
  have h2 : 0 ≤ (N : ℝ) ^ 2 * ‖phase N k (0, 1) - 1‖ ^ 2 := by positivity
  rw [mul_pow, kernel_symbol_eq_norm k, mul_add]
  fin_cases i
  · exact le_add_of_nonneg_right h2
  · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right h2)
    exact congrArg (fun t => (N : ℝ) ^ 2 * t ^ 2) (kernel_norm_step_neg k (1, 0))
  · exact le_add_of_nonneg_left h1
  · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left h1)
    exact congrArg (fun t => (N : ℝ) ^ 2 * t ^ 2) (kernel_norm_step_neg k (0, 1))

/-- The symbol `ρ` through the four steps, §3.1 [ext:2.1]. -/
private lemma kernel_symbol_steps (k : Site N) :
    (N : ℂ) ^ 2 * ∑ i, (1 - phase N k (kernel_step N i)) = (gridSymbol k : ℂ) := by
  have hunit : ∀ u : Site N, phase N k u + phase N k (-u) =
      2 - ((‖phase N k u - 1‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    have h0 : phase N k u * phase N k (-u) = 1 := by
      rw [← kernel_phase_add, add_neg_cancel]
      simp [phase]
    have hs : (starRingEnd ℂ) (phase N k u) = phase N k (-u) := by
      rw [starRingEnd_apply, kernel_phase_star]
    push_cast
    rw [← Complex.mul_conj', map_sub, map_one, hs]
    linear_combination h0
  have h1 := hunit (1, 0)
  have h2 := hunit (0, 1)
  rw [kernel_symbol_eq_norm, Fin.sum_univ_four]
  change (N : ℂ) ^ 2 * (1 - phase N k (1, 0) + (1 - phase N k (-(1, 0))) +
    (1 - phase N k (0, 1)) + (1 - phase N k (-(0, 1)))) = _
  push_cast at h1 h2 ⊢
  linear_combination (-((N : ℂ) ^ 2)) * h1 - ((N : ℂ) ^ 2) * h2

/-- The Fourier coefficient of a translate, §3.1 [ext:2.1]. -/
private lemma kernel_hat_shift (f : Site N → ℂ) (u k : Site N) :
    gridHat (fun x => f (x + u)) k = phase N k u * gridHat f k := by
  have hshift : ∑ x, star (phase N k x) * f (x + u) =
      phase N k u * ∑ x, star (phase N k x) * f x := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun x => ?_
    simp only [Equiv.coe_addRight]
    rw [← mul_assoc, kernel_phase_star, kernel_phase_star, ← kernel_phase_add, neg_add_rev,
      add_neg_cancel_left]
  rw [gridHat, hshift, gridHat]
  ring

end Characters

/-- `Y_x = h⁻¹ Σ_y M(x - y) V_y`, before (8.6) [disp:proxy:6]. -/
theorem massField_eq_kernel {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) (V : Site N → ℝ)
    (x : Site N) : massField (N * h) V x = h⁻¹ * ∑ y, massKernel (N * h) (x - y) * V y := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  set r : ℝ := N * h with hr
  have hsum : ∑ k, ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) *
        gridHat (fun y => ((N * V y : ℝ) : ℂ)) k * phase N k x =
      ∑ y, ((h⁻¹ * V y : ℝ) : ℂ) * (((N : ℂ) ^ 2)⁻¹ *
        ∑ k, ((r ^ 2 / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) * phase N k (x - y)) := by
    simp only [gridHat, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
    have hm : ((r ^ 2 / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) =
        (N : ℂ) * h * ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) := by
      rw [hr]
      push_cast
      ring
    rw [hm, kernel_phase_star, sub_eq_add_neg, kernel_phase_add]
    push_cast
    field_simp
  rw [massField, gridMult, hsum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.re_ofReal_mul, massKernel]
  ring

/-- The representative of a difference has the size of the periodic distance, §3.2 [ext:2.2]. -/
private lemma kernel_cyc_valMinAbs {N : ℕ} [NeZero N] (a b : ZMod N) :
    (a - b).valMinAbs.natAbs = cyclicDist a b := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, show b - a = -(a - b) by ring, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-! ### The weight -/

/-- `t ↦ (1 + t²)^{1/2}` is a contraction. -/
private lemma kernel_sqrt_lip (x y : ℝ) :
    |Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)| ≤ |x - y| := by
  rw [← sq_le_sq]
  have hp := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  have hq := Real.sq_sqrt (show 0 ≤ 1 + y ^ 2 by positivity)
  have h : 1 + x * y ≤ Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (x - y)]
  nlinarith

/-- First and second differences of `(1 + κ² sin²)^{1/2}` at a step `δ`. -/
private lemma kernel_weight_real {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (θ : ℝ) :
    |Real.sqrt (1 + (κ * Real.sin (θ + δ)) ^ 2) - Real.sqrt (1 + (κ * Real.sin θ) ^ 2)| ≤ κ * δ ∧
    |Real.sqrt (1 + (κ * Real.sin (θ - δ)) ^ 2) - Real.sqrt (1 + (κ * Real.sin θ) ^ 2)| ≤ κ * δ ∧
    |Real.sqrt (1 + (κ * Real.sin (θ + δ)) ^ 2) + Real.sqrt (1 + (κ * Real.sin (θ - δ)) ^ 2) -
      2 * Real.sqrt (1 + (κ * Real.sin θ) ^ 2)| ≤ 2 * (κ * δ) ^ 2 := by
  have hstep : ∀ η : ℝ, |η| = δ →
      |Real.sqrt (1 + (κ * Real.sin (θ + η)) ^ 2) - Real.sqrt (1 + (κ * Real.sin θ) ^ 2)| ≤
        κ * δ := by
    intro η hη
    refine (kernel_sqrt_lip _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg hκ]
    refine mul_le_mul_of_nonneg_left ((Real.abs_sin_sub_sin_le _ _).trans (le_of_eq ?_)) hκ
    rw [add_sub_cancel_left, hη]
  have h1 := hstep δ (abs_of_nonneg hδ)
  have h2 := hstep (-δ) (by rw [abs_neg, abs_of_nonneg hδ])
  rw [← sub_eq_add_neg] at h2
  refine ⟨h1, h2, ?_⟩
  have hp := Real.sq_sqrt (show 0 ≤ 1 + (κ * Real.sin (θ + δ)) ^ 2 by positivity)
  have hq := Real.sq_sqrt (show 0 ≤ 1 + (κ * Real.sin (θ - δ)) ^ 2 by positivity)
  have hg := Real.sq_sqrt (show 0 ≤ 1 + (κ * Real.sin θ) ^ 2 by positivity)
  have hg1 : 1 ≤ Real.sqrt (1 + (κ * Real.sin θ) ^ 2) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  set p := Real.sqrt (1 + (κ * Real.sin (θ + δ)) ^ 2)
  set q := Real.sqrt (1 + (κ * Real.sin (θ - δ)) ^ 2)
  set g := Real.sqrt (1 + (κ * Real.sin θ) ^ 2)
  have hs : p ^ 2 + q ^ 2 - 2 * g ^ 2 =
      2 * (κ * Real.sin δ) ^ 2 * (1 - 2 * Real.sin θ ^ 2) := by
    rw [hp, hq, hg, Real.sin_add, Real.sin_sub]
    have e1 := Real.sin_sq_add_cos_sq θ
    have e2 := Real.sin_sq_add_cos_sq δ
    have c1 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
    have c2 : Real.cos δ ^ 2 = 1 - Real.sin δ ^ 2 := by linarith
    ring_nf
    rw [c1, c2]
    ring
  have hsδ : (κ * Real.sin δ) ^ 2 ≤ (κ * δ) ^ 2 := by
    have h3 := Real.abs_sin_sub_sin_le δ 0
    rw [Real.sin_zero, sub_zero, sub_zero, ← sq_le_sq] at h3
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg κ)
  have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hs0 := sq_nonneg (Real.sin θ)
  have hk0 := sq_nonneg (κ * Real.sin δ)
  have h1' := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  have h2' := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
  have hup : p ^ 2 + q ^ 2 - 2 * g ^ 2 ≤ 2 * (κ * δ) ^ 2 := by
    rw [hs]
    nlinarith
  have hlo : -(2 * (κ * δ) ^ 2) ≤ p ^ 2 + q ^ 2 - 2 * g ^ 2 := by
    rw [hs]
    nlinarith
  have hid : 2 * g * (p + q - 2 * g) =
      (p ^ 2 + q ^ 2 - 2 * g ^ 2) - (p - g) ^ 2 - (q - g) ^ 2 := by ring
  have hH := sq_nonneg (κ * δ)
  rw [abs_le]
  constructor <;> by_contra hc <;> push Not at hc <;>
    nlinarith [sq_nonneg (p - g), sq_nonneg (q - g)]

/-- The weight in one coordinate: at least half the scaled periodic distance, with first
differences at most `h` and second differences at most `2h²`. -/
private lemma kernel_weight (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h) :
    ∃ g : ZMod N → ℝ, g 0 = 1 ∧ (∀ a, h * a.valMinAbs.natAbs / 2 ≤ g a) ∧
      (∀ a, |g (a + 1) - g a| ≤ h) ∧ (∀ a, |g (a - 1) - g a| ≤ h) ∧
      ∀ a, |g (a + 1) + g (a - 1) - 2 * g a| ≤ 2 * h ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hπ := Real.pi_pos
  set κ : ℝ := N * h / Real.pi with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hδ0 : 0 ≤ Real.pi / N := by positivity
  have hκδ : κ * (Real.pi / N) = h := by
    rw [hκ]
    field_simp
  set g : ZMod N → ℝ := fun a => Real.sqrt (1 + (κ * Real.sin (Real.pi * a.val / N)) ^ 2) with hg
  have hint : ∀ n : ℤ, g (n : ZMod N) =
      Real.sqrt (1 + (κ * Real.sin (Real.pi * n / N)) ^ 2) := by
    intro n
    have h1 : (((n : ZMod N).val : ℤ) : ℝ) = n - N * (n / (N : ℤ) : ℤ) := by
      rw [ZMod.val_intCast]
      have := Int.emod_add_mul_ediv n N
      have h2 : ((n % (N : ℤ) + N * (n / (N : ℤ)) : ℤ) : ℝ) = n := by rw [this]
      push_cast at h2
      linarith
    have h2 : Real.pi * ((n : ZMod N).val : ℝ) / N =
        Real.pi * n / N - (n / (N : ℤ) : ℤ) * Real.pi := by
      rw [Int.cast_natCast] at h1
      rw [h1]
      field_simp
    simp only [hg]
    have h3 : ((-1 : ℝ) ^ (n / (N : ℤ))) ^ 2 = 1 := by
      rcases Int.even_or_odd (n / (N : ℤ)) with h' | h'
      · rw [h'.neg_one_zpow, one_pow]
      · rw [h'.neg_one_zpow, neg_one_sq]
    rw [h2, mul_pow, mul_pow, Real.sin_sub_int_mul_pi, mul_pow, h3, one_mul]
  have hval : ∀ a : ZMod N, a = ((a.val : ℤ) : ZMod N) := fun a => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have h0 : ∀ a : ZMod N, g a =
      Real.sqrt (1 + (κ * Real.sin (Real.pi * a.val / N)) ^ 2) := fun a => rfl
  have hp : ∀ a : ZMod N, g (a + 1) =
      Real.sqrt (1 + (κ * Real.sin (Real.pi * a.val / N + Real.pi / N)) ^ 2) := by
    intro a
    have e : a + 1 = (((a.val : ℤ) + 1 : ℤ) : ZMod N) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [e, hint]
    congr 5
    push_cast
    ring
  have hm : ∀ a : ZMod N, g (a - 1) =
      Real.sqrt (1 + (κ * Real.sin (Real.pi * a.val / N - Real.pi / N)) ^ 2) := by
    intro a
    have e : a - 1 = (((a.val : ℤ) - 1 : ℤ) : ZMod N) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [e, hint]
    congr 5
    push_cast
    ring
  refine ⟨g, by simp [hg], fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · have hj := hint a.valMinAbs
    rw [ZMod.coe_valMinAbs] at hj
    set t : ℝ := (a.valMinAbs.natAbs : ℝ) with ht
    have htabs : t = |(a.valMinAbs : ℝ)| := by rw [ht, Nat.cast_natAbs, Int.cast_abs]
    have ht2 : t * 2 ≤ N := by
      have h2 := (Nat.le_div_iff_mul_le two_pos).mp (ZMod.natAbs_valMinAbs_le a)
      rw [ht]
      exact_mod_cast h2
    have ht0 : 0 ≤ t := Nat.cast_nonneg _
    have hs : Real.sin (Real.pi * (a.valMinAbs : ℝ) / N) ^ 2 =
        Real.sin (Real.pi * t / N) ^ 2 := by
      rw [htabs]
      rcases abs_choice (a.valMinAbs : ℝ) with h' | h'
      · rw [h']
      · rw [h', mul_neg, neg_div, Real.sin_neg, neg_sq]
    rw [hj, mul_pow, hs, ← mul_pow]
    have hθ : Real.pi * t / N ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hN]
      nlinarith
    have hlow := Real.mul_le_sin (by positivity) hθ
    have h4 := Real.pi_le_four
    have h5 : h * t / 2 ≤ κ * Real.sin (Real.pi * t / N) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow hκ0)
      have e : κ * (2 / Real.pi * (Real.pi * t / N)) = h * t * (2 / Real.pi) := by
        rw [hκ]
        field_simp
      rw [e, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [le_div_iff₀ hπ]
      linarith
    refine Real.le_sqrt_of_sq_le ?_
    have h6 : 0 ≤ h * t / 2 := by positivity
    nlinarith
  · rw [hp, h0, ← hκδ]
    exact (kernel_weight_real hκ0 hδ0 _).1
  · rw [hm, h0, ← hκδ]
    exact (kernel_weight_real hκ0 hδ0 _).2.1
  · rw [hp, hm, h0, ← hκδ]
    exact (kernel_weight_real hκ0 hδ0 _).2.2

/-! ### The unweighted square sum -/

/-- `Σ_{n < K} r² / (r² + (n+1)²) ≤ 2r`. -/
private lemma kernel_tail_sum {r : ℝ} (hr : 0 < r) (K : ℕ) :
    ∑ n ∈ Finset.range K, r ^ 2 / (r ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 2 * r := by
  have key : ∑ n ∈ Finset.range K, r ^ 2 / (r ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2) ≤
      2 * r - 2 * r ^ 2 / (r + K) := by
    induction K with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero]
      refine le_of_eq ?_
      field_simp
      ring
    | succ K ih =>
      rw [Finset.sum_range_succ]
      refine (add_le_add_left ih _).trans ?_
      have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      push_cast
      have h1 : r ^ 2 / (r ^ 2 + ((K : ℝ) + 1) ^ 2) ≤
          2 * r ^ 2 / (r + K) - 2 * r ^ 2 / (r + (K + 1)) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 : (r + K) * (r + (K + 1)) ≤ 2 * (r ^ 2 + ((K : ℝ) + 1) ^ 2) := by
          nlinarith [sq_nonneg (r - (K + 1))]
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
        nlinarith
      linarith
  refine key.trans (sub_le_self _ (by positivity))

/-- The square sum of the multiplier in one coordinate. -/
private lemma kernel_coord_sum (N : ℕ) [NeZero N] {r : ℝ} (hr : 0 < r) :
    ∑ a : ZMod N, r ^ 2 / (r ^ 2 + (a.valMinAbs : ℝ) ^ 2) ≤ 1 + 4 * r := by
  set F : ℕ → ℝ := fun n => r ^ 2 / (r ^ 2 + (n : ℝ) ^ 2) with hF
  have hF0 : ∀ n, 0 ≤ F n := fun n => by
    simp only [hF]
    positivity
  have h1 : ∀ a : ZMod N, r ^ 2 / (r ^ 2 + (a.valMinAbs : ℝ) ^ 2) ≤ F a.val + F (N - a.val) := by
    intro a
    have e : r ^ 2 / (r ^ 2 + (a.valMinAbs : ℝ) ^ 2) = F a.valMinAbs.natAbs := by
      simp only [hF]
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [e, ZMod.valMinAbs_natAbs_eq_min]
    rcases min_choice a.val (N - a.val) with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (hF0 _)
    · exact le_add_of_nonneg_left (hF0 _)
  have h2 : ∀ G : ℕ → ℝ, ∑ a : ZMod N, G a.val = ∑ n ∈ Finset.range N, G n := by
    intro G
    refine Finset.sum_nbij (fun a : ZMod N => a.val) (fun a _ => Finset.mem_range.2 (ZMod.val_lt a))
      (fun a _ b _ hab => ZMod.val_injective N hab) (fun n hn => ?_) fun _ _ => rfl
    exact ⟨(n : ZMod N), Finset.mem_coe.2 (Finset.mem_univ _),
      ZMod.val_cast_of_lt (Finset.mem_range.1 (Finset.mem_coe.1 hn))⟩
  have hT : ∑ n ∈ Finset.range N, F (n + 1) ≤ 2 * r := kernel_tail_sum hr N
  have h3 : ∑ n ∈ Finset.range N, F n ≤ 1 + 2 * r := by
    have e1 := Finset.sum_range_succ F N
    have e2 := Finset.sum_range_succ' F N
    have e3 : F 0 = 1 := by
      simp only [hF]
      rw [Nat.cast_zero, zero_pow two_ne_zero, add_zero, div_self (by positivity)]
    have := hF0 N
    linarith
  have h4 : ∑ n ∈ Finset.range N, F (N - n) ≤ 2 * r := by
    rw [← Finset.sum_range_reflect (fun n => F (N - n)) N]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n hn => ?_)) hT
    have := Finset.mem_range.1 hn
    congr 1
    omega
  calc ∑ a : ZMod N, r ^ 2 / (r ^ 2 + (a.valMinAbs : ℝ) ^ 2)
      ≤ ∑ a : ZMod N, (F a.val + F (N - a.val)) := Finset.sum_le_sum fun a _ => h1 a
    _ = ∑ n ∈ Finset.range N, (F n + F (N - n)) := h2 fun n => F n + F (N - n)
    _ ≤ 1 + 4 * r := by
      rw [Finset.sum_add_distrib]
      linarith

/-- The square sum of the multiplier `r² / (r² + ρ)`, before (8.6) [disp:proxy:6]. -/
private lemma kernel_symbol_sum (N : ℕ) [NeZero N] {r : ℝ} (hr : 0 < r) :
    ∑ k : Site N, (r ^ 2 / (r ^ 2 + gridSymbol k)) ^ 2 ≤ (1 + 4 * r) ^ 2 := by
  set f : ZMod N → ℝ := fun a => r ^ 2 / (r ^ 2 + (a.valMinAbs : ℝ) ^ 2) with hf
  have hf0 : ∀ a, 0 ≤ f a := fun a => by
    simp only [hf]
    positivity
  have h1 : ∀ k : Site N, (r ^ 2 / (r ^ 2 + gridSymbol k)) ^ 2 ≤ f k.1 * f k.2 := by
    intro k
    have hb := (gridSymbol_bounds k).1
    rw [freqSq] at hb
    have ha := sq_nonneg (k.1.valMinAbs : ℝ)
    have hb' := sq_nonneg (k.2.valMinAbs : ℝ)
    have hr2 : 0 < r ^ 2 := by positivity
    simp only [hf]
    rw [div_mul_div_comm, div_pow, ← sq]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [sq (r ^ 2 + gridSymbol k)]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  calc ∑ k : Site N, (r ^ 2 / (r ^ 2 + gridSymbol k)) ^ 2
      ≤ ∑ k : Site N, f k.1 * f k.2 := Finset.sum_le_sum fun k _ => h1 k
    _ = (∑ a, f a) ^ 2 := by rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    _ ≤ (1 + 4 * r) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => hf0 a) (kernel_coord_sum N hr) 2

/-! ### Conjugation by a weight -/

section Conjugation

variable {N : ℕ} [NeZero N]

/-- The Fourier coefficient is linear, §3.1 [ext:2.1]. -/
private lemma kernel_hat_lin (a b : ℂ) (f : Site N → ℂ) (g : Fin 4 → Site N → ℂ) (k : Site N) :
    gridHat (fun z => a * f z + b * ∑ i, g i z) k =
      a * gridHat f k + b * ∑ i, gridHat (g i) k := by
  have h1 : ∑ x, star (phase N k x) * (a * f x + b * ∑ i, g i x) =
      a * (∑ x, star (phase N k x) * f x) + b * ∑ i, ∑ x, star (phase N k x) * g i x := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    ring
  simp only [gridHat]
  rw [h1, ← Finset.mul_sum]
  ring

/-- The mean square is monotone. -/
private lemma kernel_mass_le {f u : Site N → ℂ} {a : ℝ} (hf : ∀ x, ‖f x‖ ≤ a * ‖u x‖) :
    gridMass f ≤ a ^ 2 * gridMass u := by
  unfold gridMass
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hf x) 2

/-- The kernel solves `(r² + L_N) M = r² δ₀`, before (8.6) [disp:proxy:6]. -/
private lemma kernel_equation {r : ℝ} (hr : 0 < r) (z : Site N) :
    (r : ℂ) ^ 2 * (((N : ℂ) ^ 2)⁻¹ *
        ∑ k, ((r ^ 2 / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) * phase N k z) +
      (N : ℂ) ^ 2 * ∑ i, (((N : ℂ) ^ 2)⁻¹ *
          (∑ k, ((r ^ 2 / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) * phase N k z) -
        ((N : ℂ) ^ 2)⁻¹ * ∑ k, ((r ^ 2 / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) *
          phase N k (z + kernel_step N i)) =
      if z = 0 then (r : ℂ) ^ 2 else 0 := by
  have hNc : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have h1 : ∀ i, ((N : ℂ) ^ 2)⁻¹ *
          (∑ k, ((r ^ 2 / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) * phase N k z) -
        ((N : ℂ) ^ 2)⁻¹ * ∑ k, ((r ^ 2 / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) *
          phase N k (z + kernel_step N i) =
      ((N : ℂ) ^ 2)⁻¹ * ∑ k, ((r ^ 2 / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) * phase N k z *
        (1 - phase N k (kernel_step N i)) := by
    intro i
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [kernel_phase_add]
    ring
  simp only [h1]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm ((r : ℂ) ^ 2),
    mul_left_comm ((N : ℂ) ^ 2), ← mul_add, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have h2 : ∀ k : Site N, (r : ℂ) ^ 2 * (((r ^ 2 / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) *
        phase N k z) + (N : ℂ) ^ 2 * ∑ i, ((r ^ 2 / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) *
          phase N k z * (1 - phase N k (kernel_step N i)) = (r : ℂ) ^ 2 * phase N z k := by
    intro k
    have hne : r ^ 2 + gridSymbol k ≠ 0 := by
      have := kernel_symbol_nonneg k
      positivity
    have hm : ((r ^ 2 / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) * ((r : ℂ) ^ 2 + (gridSymbol k : ℂ)) =
        (r : ℂ) ^ 2 := by
      have := congrArg (fun t : ℝ => (t : ℂ)) (div_mul_cancel₀ (r ^ 2) hne)
      push_cast at this ⊢
      exact this
    rw [← Finset.mul_sum, mul_left_comm ((N : ℂ) ^ 2), kernel_symbol_steps, kernel_phase_comm z k]
    linear_combination phase N k z * hm
  rw [Finset.sum_congr rfl fun k _ => h2 k, ← Finset.mul_sum, phase_sum]
  split_ifs
  · rw [mul_comm, mul_assoc, mul_inv_cancel₀ hNc, mul_one]
  · simp

/-- The square sum of `w M` for a weight `w` with small first and second differences: the operator
`r² + L_N` is applied to `w M`, and the terms with differences of `w` are absorbed,
(8.6) [disp:proxy:6]. -/
private lemma kernel_weighted {h : ℝ} (hh : 0 < h) (w : Site N → ℝ) (hw : ∀ z, 0 < w z)
    {β γ : ℝ} (hβ : ∀ i y, |w (y - kernel_step N i) / w y - 1| ≤ β * h)
    (hγ : ∀ y, |∑ i, (w (y - kernel_step N i) / w y - 1)| ≤ γ * h ^ 2)
    (hsmall : 12 * β ^ 2 + 3 * γ ^ 2 ≤ 1 / 2) :
    ∑ z, w z ^ 2 * massKernel (N * h) z ^ 2 ≤ 6 * w 0 ^ 2 * ((N : ℝ) ^ 2)⁻¹ *
      ∑ k : Site N, ((N * h) ^ 2 / ((N * h) ^ 2 + gridSymbol k)) ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set r : ℝ := N * h with hr
  have hr0 : 0 < r := by positivity
  set M : Site N → ℂ := fun z =>
    ((N : ℂ) ^ 2)⁻¹ * ∑ k, ((r ^ 2 / (r ^ 2 + gridSymbol k) : ℝ) : ℂ) * phase N k z with hM
  set u : Site N → ℂ := fun z => (w z : ℂ) * M z with hu
  set v : Fin 4 → Site N → ℂ := fun i y =>
    ((w (y - kernel_step N i) / w y - 1 : ℝ) : ℂ) * u y with hv
  set s : Site N → ℂ := fun y => ∑ i, v i y with hs
  -- the equation of `w M`
  have heq : ∀ z, ((r : ℂ) ^ 2 + 4 * (N : ℂ) ^ 2) * u z +
        (-(N : ℂ) ^ 2) * ∑ i, u (z + kernel_step N i) =
      1 * (if z = 0 then (r : ℂ) ^ 2 * w 0 else 0) +
        (N : ℂ) ^ 2 * ∑ i, v i (z + kernel_step N i) := by
    intro z
    have h1 : ∀ i, v i (z + kernel_step N i) =
        (w z : ℂ) * M (z + kernel_step N i) - u (z + kernel_step N i) := by
      intro i
      have hne : (w (z + kernel_step N i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw _).ne'
      simp only [hv, hu, add_sub_cancel_right]
      push_cast
      field_simp
    have h2 := kernel_equation (N := N) hr0 z
    have h3 : ∑ i, (M z - M (z + kernel_step N i)) = 4 * M z - ∑ i, M (z + kernel_step N i) := by
      rw [Finset.sum_sub_distrib]
      simp
    change (r : ℂ) ^ 2 * M z + (N : ℂ) ^ 2 * ∑ i, (M z - M (z + kernel_step N i)) = _ at h2
    rw [h3] at h2
    have h4 : (if z = 0 then (r : ℂ) ^ 2 * w 0 else 0) =
        w z * (if z = 0 then (r : ℂ) ^ 2 else 0) := by
      split_ifs with h0
      · rw [h0, mul_comm]
      · rw [mul_zero]
    simp only [h1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h4, ← h2]
    simp only [hu]
    ring
  -- the equation of the Fourier coefficients
  have hhat : ∀ k, ((r ^ 2 + gridSymbol k : ℝ) : ℂ) * gridHat u k =
      ((r ^ 2 * w 0 * ((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) +
        (∑ i, (N : ℂ) ^ 2 * (phase N k (kernel_step N i) - 1) * gridHat (v i) k) +
        (N : ℂ) ^ 2 * gridHat s k := by
    intro k
    have h1 := congrArg (fun f => gridHat f k) (funext heq)
    rw [kernel_hat_lin _ _ u (fun i z => u (z + kernel_step N i)),
      kernel_hat_lin _ _ (fun z => if z = 0 then (r : ℂ) ^ 2 * w 0 else 0)
        (fun i z => v i (z + kernel_step N i))] at h1
    simp only [kernel_hat_shift] at h1
    have h2 : gridHat (fun z : Site N => if z = 0 then (r : ℂ) ^ 2 * w 0 else 0) k =
        ((r ^ 2 * w 0 * ((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [gridHat]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have h0 : phase N k 0 = 1 := by simp [phase]
      rw [h0]
      push_cast
      simp
      ring
    have h3 : gridHat s k = ∑ i, gridHat (v i) k := by
      have := kernel_hat_lin 0 1 (0 : Site N → ℂ) v k
      simpa [hs] using this
    have h4 := kernel_symbol_steps k
    rw [h2, ← Finset.sum_mul] at h1
    rw [Finset.sum_sub_distrib] at h4
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h4
    rw [h3]
    simp only [mul_sub, sub_mul, mul_one, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    push_cast at h1 h4 ⊢
    linear_combination h1 - gridHat u k * h4
  -- the pointwise bound
  have hpt : ∀ k, ‖gridHat u k‖ ^ 2 ≤
      3 * ((w 0 * ((N : ℝ) ^ 2)⁻¹) ^ 2 * (r ^ 2 / (r ^ 2 + gridSymbol k)) ^ 2) +
        3 * ((h ^ 2)⁻¹ * ∑ i, ‖gridHat (v i) k‖ ^ 2) +
        3 * (((h ^ 2)⁻¹) ^ 2 * ‖gridHat s k‖ ^ 2) := by
    intro k
    have hρ := kernel_symbol_nonneg k
    set D : ℝ := r ^ 2 + gridSymbol k with hD
    have hD0 : 0 < D := by positivity
    have h1 := congrArg norm (hhat k)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hD0.le] at h1
    have h2 : ∀ i, ‖(N : ℂ) ^ 2 * (phase N k (kernel_step N i) - 1) * gridHat (v i) k‖ ≤
        D * ((2 * h)⁻¹ * ‖gridHat (v i) k‖) := by
      intro i
      rw [norm_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [norm_mul, norm_pow, Complex.norm_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have h3 := kernel_step_le k i
      set q := (N : ℝ) * ‖phase N k (kernel_step N i) - 1‖ with hq
      have e : (N : ℝ) ^ 2 * ‖phase N k (kernel_step N i) - 1‖ * (2 * h) = 2 * r * q := by
        rw [hq, hr]
        ring
      rw [e]
      nlinarith [sq_nonneg (r - q)]
    have h3 : ‖(N : ℂ) ^ 2 * gridHat s k‖ ≤ D * ((h ^ 2)⁻¹ * ‖gridHat s k‖) := by
      rw [norm_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [norm_pow, Complex.norm_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have e : (N : ℝ) ^ 2 * h ^ 2 = r ^ 2 := by rw [hr, mul_pow]
      linarith
    have hA0 : 0 ≤ r ^ 2 * w 0 * ((N : ℝ) ^ 2)⁻¹ := by
      have := (hw 0).le
      positivity
    have h4 : r ^ 2 * w 0 * ((N : ℝ) ^ 2)⁻¹ = D * (w 0 * ((N : ℝ) ^ 2)⁻¹ * (r ^ 2 / D)) := by
      field_simp
    have h5 : D * ‖gridHat u k‖ ≤ D * (w 0 * ((N : ℝ) ^ 2)⁻¹ * (r ^ 2 / D) +
        (∑ i, (2 * h)⁻¹ * ‖gridHat (v i) k‖) + (h ^ 2)⁻¹ * ‖gridHat s k‖) := by
      rw [h1, mul_add, mul_add, ← h4, Finset.mul_sum]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) h3)
      · rw [Complex.norm_real, Real.norm_of_nonneg hA0]
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h2 i)
    have h6 := pow_le_pow_left₀ (norm_nonneg _) (le_of_mul_le_mul_left h5 hD0) 2
    refine h6.trans ?_
    rw [← mul_pow, ← mul_pow, ← Finset.mul_sum]
    have h7 : ((2 * h)⁻¹ * ∑ i, ‖gridHat (v i) k‖) ^ 2 ≤
        (h ^ 2)⁻¹ * ∑ i, ‖gridHat (v i) k‖ ^ 2 := by
      have h8 : (∑ i, ‖gridHat (v i) k‖) ^ 2 ≤ 4 * ∑ i, ‖gridHat (v i) k‖ ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 4 => (1 : ℝ))
          fun i => ‖gridHat (v i) k‖
        simpa using this
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left h8 (sq_nonneg _)).trans (le_of_eq ?_)
      field_simp
      ring
    set X := w 0 * ((N : ℝ) ^ 2)⁻¹ * (r ^ 2 / D)
    set Y := (2 * h)⁻¹ * ∑ i, ‖gridHat (v i) k‖
    set Z := (h ^ 2)⁻¹ * ‖gridHat s k‖
    nlinarith [sq_nonneg (X - Y), sq_nonneg (Y - Z), sq_nonneg (X - Z)]
  -- the coefficients
  have hvm : ∀ i, gridMass (v i) ≤ (β * h) ^ 2 * gridMass u := fun i =>
    kernel_mass_le fun y => by
      simp only [hv]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hβ i y) (norm_nonneg _)
  have hsm : gridMass s ≤ (γ * h ^ 2) ^ 2 * gridMass u :=
    kernel_mass_le fun y => by
      simp only [hs, hv]
      rw [← Finset.sum_mul, norm_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hγ y) (norm_nonneg _)
  set S := ∑ k : Site N, (r ^ 2 / (r ^ 2 + gridSymbol k)) ^ 2 with hS
  have hsum : gridMass u ≤ 3 * ((w 0 * ((N : ℝ) ^ 2)⁻¹) ^ 2 * S) +
      3 * ((h ^ 2)⁻¹ * ∑ i, gridMass (v i)) + 3 * (((h ^ 2)⁻¹) ^ 2 * gridMass s) := by
    rw [← gridHat_parseval u]
    refine (Finset.sum_le_sum fun k _ => hpt k).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm,
      gridHat_parseval s]
    simp only [gridHat_parseval, hS]
  have hu0 : 0 ≤ gridMass u := by
    unfold gridMass
    positivity
  have h1 : (h ^ 2)⁻¹ * ∑ i, gridMass (v i) ≤ 4 * β ^ 2 * gridMass u := by
    have h2 : ∑ i, gridMass (v i) ≤ 4 * ((β * h) ^ 2 * gridMass u) := by
      refine (Finset.sum_le_sum fun i _ => hvm i).trans (le_of_eq ?_)
      simp
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h2 : ((h ^ 2)⁻¹) ^ 2 * gridMass s ≤ γ ^ 2 * gridMass u := by
    refine (mul_le_mul_of_nonneg_left hsm (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h3 : gridMass u ≤ 6 * ((w 0 * ((N : ℝ) ^ 2)⁻¹) ^ 2 * S) := by
    have := mul_le_mul_of_nonneg_right hsmall hu0
    linarith
  have h4 : ∑ z, w z ^ 2 * massKernel r z ^ 2 ≤ (N : ℝ) ^ 2 * gridMass u := by
    rw [gridMass, mul_inv_cancel_left₀ (by positivity)]
    refine Finset.sum_le_sum fun z _ => ?_
    simp only [hu]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← sq_abs (massKernel r z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (M z)) 2
  refine h4.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_))
  field_simp

end Conjugation

/-- (8.6) [disp:proxy:6]. The rate does not depend on the lower bound `1 / A` of `N h`. -/
theorem massKernel_sq_le : ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) [NeZero N] (h : ℝ), 0 < h → h ≤ 1 → 1 ≤ A * (N * h) →
      ∑ z : Site N, Real.exp (c * h * torusDist z 0) * massKernel (N * h) z ^ 2 ≤ C * h ^ 2 := by
  refine ⟨1 / 32, by norm_num, fun A hA => ⟨18 * (A + 4) ^ 2, by positivity, ?_⟩⟩
  intro N _ h hh hh1 hside
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  obtain ⟨g, hg0, hgl, hgp, hgm, hg2⟩ := kernel_weight N hh
  set w : Site N → ℝ := fun z => Real.exp (1 / 32 * (g z.1 + g z.2)) with hw
  have hratio : ∀ i y, w (y - kernel_step N i) / w y = Real.exp (1 / 32 *
      (g (y - kernel_step N i).1 + g (y - kernel_step N i).2 - (g y.1 + g y.2))) := by
    intro i y
    simp only [hw]
    rw [← Real.exp_sub]
    congr 1
    ring
  have ht : ∀ i y, |g (y - kernel_step N i).1 + g (y - kernel_step N i).2 - (g y.1 + g y.2)| ≤
      h := by
    intro i y
    have e : ∀ a b c : ℝ, a + b - (c + b) = a - c := fun a b c => by ring
    have e' : ∀ a b c : ℝ, b + a - (b + c) = a - c := fun a b c => by ring
    fin_cases i
    · simpa [kernel_step, e] using hgm y.1
    · simpa [kernel_step, e] using hgp y.1
    · simpa [kernel_step, e'] using hgm y.2
    · simpa [kernel_step, e'] using hgp y.2
  have ht2 : ∀ y, |∑ i, (g (y - kernel_step N i).1 + g (y - kernel_step N i).2 -
      (g y.1 + g y.2))| ≤ 4 * h ^ 2 := by
    intro y
    have e : ∑ i, (g (y - kernel_step N i).1 + g (y - kernel_step N i).2 - (g y.1 + g y.2)) =
        (g (y.1 + 1) + g (y.1 - 1) - 2 * g y.1) + (g (y.2 + 1) + g (y.2 - 1) - 2 * g y.2) := by
      rw [Fin.sum_univ_four]
      simp [kernel_step]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith [hg2 y.1, hg2 y.2]
  have hsm : ∀ i y, |1 / 32 * (g (y - kernel_step N i).1 + g (y - kernel_step N i).2 -
      (g y.1 + g y.2))| ≤ 1 / 32 * h := by
    intro i y
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32)]
    exact mul_le_mul_of_nonneg_left (ht i y) (by norm_num)
  have hmain := kernel_weighted hh w (fun z => Real.exp_pos _) (β := 2 / 32) (γ := 5 / 32)
    (fun i y => by
      rw [hratio]
      refine (Real.abs_exp_sub_one_le ((hsm i y).trans (by linarith))).trans ?_
      linarith [hsm i y])
    (fun y => by
      simp only [hratio]
      have h1 : ∑ i, (Real.exp (1 / 32 * (g (y - kernel_step N i).1 + g (y - kernel_step N i).2 -
            (g y.1 + g y.2))) - 1) =
          (∑ i, (Real.exp (1 / 32 * (g (y - kernel_step N i).1 + g (y - kernel_step N i).2 -
            (g y.1 + g y.2))) - 1 - 1 / 32 * (g (y - kernel_step N i).1 +
              g (y - kernel_step N i).2 - (g y.1 + g y.2)))) +
          1 / 32 * ∑ i, (g (y - kernel_step N i).1 + g (y - kernel_step N i).2 -
            (g y.1 + g y.2)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      have h2 : |∑ i, (Real.exp (1 / 32 * (g (y - kernel_step N i).1 +
            g (y - kernel_step N i).2 - (g y.1 + g y.2))) - 1 - 1 / 32 *
              (g (y - kernel_step N i).1 + g (y - kernel_step N i).2 - (g y.1 + g y.2)))| ≤
          4 * (1 / 32 * h) ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
          (Real.abs_exp_sub_one_sub_id_le ((hsm i y).trans (by linarith))).trans
            (sq_le_sq' (abs_le.mp (hsm i y)).1 (abs_le.mp (hsm i y)).2)).trans (le_of_eq ?_))
        simp
      have h3 := ht2 y
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32)]
      nlinarith [sq_nonneg h])
    (by norm_num)
  have hr0 : 0 < N * h := by positivity
  have hweight : ∀ z : Site N, Real.exp (1 / 32 * h * torusDist z 0) ≤ w z ^ 2 := by
    intro z
    simp only [hw]
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have h1 := hgl z.1
    have h2 := hgl z.2
    have p1 : 0 ≤ h * (z.1.valMinAbs.natAbs : ℝ) := by positivity
    have p2 : 0 ≤ h * (z.2.valMinAbs.natAbs : ℝ) := by positivity
    have hd : (torusDist z 0 : ℝ) = max (z.1.valMinAbs.natAbs : ℝ) z.2.valMinAbs.natAbs := by
      rw [torusDist, ← kernel_cyc_valMinAbs, ← kernel_cyc_valMinAbs]
      simp
    rw [hd]
    push_cast
    rcases max_choice (z.1.valMinAbs.natAbs : ℝ) z.2.valMinAbs.natAbs with h3 | h3 <;> rw [h3] <;>
      linarith
  have hw0 : w 0 ^ 2 ≤ 3 := by
    simp only [hw]
    rw [← Real.exp_natCast_mul]
    refine le_trans (Real.exp_le_exp.mpr ?_) Real.exp_one_lt_three.le
    simp [hg0]
    norm_num
  have hsym := kernel_symbol_sum N hr0
  have hfin : (1 + 4 * (N * h)) ^ 2 ≤ ((A + 4) * (N * h)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc ∑ z : Site N, Real.exp (1 / 32 * h * torusDist z 0) * massKernel (N * h) z ^ 2
      ≤ ∑ z, w z ^ 2 * massKernel (N * h) z ^ 2 :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hweight z) (sq_nonneg _)
    _ ≤ 6 * w 0 ^ 2 * ((N : ℝ) ^ 2)⁻¹ *
          ∑ k : Site N, ((N * h) ^ 2 / ((N * h) ^ 2 + gridSymbol k)) ^ 2 := hmain
    _ ≤ 6 * 3 * ((N : ℝ) ^ 2)⁻¹ * ((A + 4) * (N * h)) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw0 (by norm_num))
          (by positivity)) (hsym.trans hfin) (Finset.sum_nonneg fun k _ => sq_nonneg _)
          (by positivity)
    _ = 18 * (A + 4) ^ 2 * h ^ 2 := by
        field_simp
        norm_num

/-! ### The standard deviations over the tiles -/

/-- The exponential weights are summable over the integer lattice. -/
private lemma kernel_exp_summable {a : ℝ} (ha : 0 < a) :
    Summable fun p : ℤ × ℤ => Real.exp (-a * |(p.1 : ℝ)|) * Real.exp (-a * |(p.2 : ℝ)|) := by
  have h1 : Summable fun n : ℤ => Real.exp (-a * |(n : ℝ)|) := by
    have h2 : Summable fun n : ℕ => Real.exp (n * -a) :=
      Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr ha)
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩ <;>
      refine h2.congr fun n => ?_ <;> simp [mul_comm]
  exact h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le

/-- The signed periodic difference between a point of the interval of `b` and the corner of `a` is
at most `(d + 1) / N`, §8.1 [ss:proxy:1]. -/
private lemma kernel_point_dist {N : ℕ} [NeZero N] (a b : ZMod N) {t : ℝ}
    (ht : t ∈ Set.Ico ((b.val : ℝ) / N) ((b.val + 1) / N)) :
    |t - a.val / N - round (t - a.val / N)| ≤ (cyclicDist (a - b) 0 + 1) / N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set m : ℤ := (a - b).valMinAbs with hm
  have h1 : (((a.val : ℤ) - b.val - m : ℤ) : ZMod N) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hm, ZMod.coe_valMinAbs, sub_self]
  obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
  have h2 : (a.val : ℝ) = b.val + m + N * n := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hn
    push_cast at this
    linarith
  have hd : (cyclicDist (a - b) 0 : ℝ) = |(m : ℝ)| := by
    rw [← kernel_cyc_valMinAbs, sub_zero, Nat.cast_natAbs, Int.cast_abs]
  refine (round_le _ (-n)).trans ?_
  obtain ⟨h3, h4⟩ := ht
  rw [div_le_iff₀ hN] at h3
  rw [lt_div_iff₀ hN] at h4
  have h5 : t - a.val / N - ((-n : ℤ) : ℝ) = (t * N - b.val - m) / N := by
    rw [h2]
    push_cast
    field_simp
    ring
  rw [h5, hd, abs_div, abs_of_pos hN]
  refine div_le_div_of_nonneg_right ?_ hN.le
  refine (abs_sub _ _).trans ?_
  rw [add_comm]
  refine add_le_add_right ?_ _
  rw [abs_le]
  constructor <;> linarith

/-- The areas of the pieces of one cell add up to its area, §8.1 [ss:proxy:1]. -/
private lemma kernel_sum_area {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N] {S : ι → Set (ℝ × ℝ)}
    {c : ι → Site N} (hS : IsPieces S) (hc : IsRefined N S c) (y : Site N) :
    ∑ i with c i = y, (N * Real.sqrt (pieceArea S i)) ^ 2 = 1 := by
  have h := congrFun (congrFun (meshIso_isometry hS hc) y) y
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, ← h, Finset.sum_filter, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.conjTranspose_apply, meshIso, Matrix.of_apply]
  split_ifs
  · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
  · simp

/-- The square root of a tile sum against the exponential weight, and Cauchy–Schwarz over the
tiles, after (8.6) [disp:proxy:6]. -/
private lemma kernel_tile_cauchy {ι θ : Type*} [Fintype ι] [Finite θ] [DecidableEq θ]
    (P : Finset θ) (tile : ι → θ) (b D : ι → ℝ) (E : θ → ℝ) {C₁ : ℝ}
    (hE : ∀ i, tile i ∈ P → b i ≠ 0 → E (tile i) ≤ D i)
    (hC : ∑ i, Real.exp (D i) * b i ^ 2 ≤ C₁) :
    ∑ t ∈ P, Real.sqrt (∑ i with tile i = t, b i ^ 2) ≤
      Real.sqrt (∑ t ∈ P, Real.exp (-E t)) * Real.sqrt C₁ := by
  have h0 : ∀ i, 0 ≤ Real.exp (D i) * b i ^ 2 := fun i =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have h1 : ∀ t ∈ P, Real.sqrt (∑ i with tile i = t, b i ^ 2) ≤ Real.sqrt (Real.exp (-E t)) *
      Real.sqrt (∑ i with tile i = t, Real.exp (D i) * b i ^ 2) := by
    intro t ht
    rw [← Real.sqrt_mul (Real.exp_pos _).le, Finset.mul_sum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i hi => ?_)
    have hi' := (Finset.mem_filter.1 hi).2
    rw [← mul_assoc, ← Real.exp_add]
    by_cases hb : b i = 0
    · simp [hb]
    · refine le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp ?_)
      have := hE i (hi' ▸ ht) hb
      rw [hi'] at this
      linarith
  refine (Finset.sum_le_sum h1).trans ((Real.sum_sqrt_mul_sqrt_le P
    (fun t => (Real.exp_pos _).le) fun t => Finset.sum_nonneg fun i _ => h0 i).trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_trans ?_ hC)) (Real.sqrt_nonneg _)
  have := Fintype.ofFinite θ
  rw [← Finset.sum_fiberwise Finset.univ tile]
  exact Finset.sum_le_univ_sum_of_nonneg fun t => Finset.sum_nonneg fun i _ => h0 i

/-- One coordinate of the lattice point next to a point of a cell, §8.1 [ss:proxy:1]. -/
private lemma kernel_near_coord {A R h : ℝ} {N : ℕ} [NeZero N] (hA : 1 ≤ A)
    (hM : IsMesh A R h N) (a b : ZMod N) {t : ℝ}
    (ht : t ∈ Set.Ico ((b.val : ℝ) / N) ((b.val + 1) / N)) :
    ∃ p : ℤ, |(a.val / N + p / R) - t - round ((a.val / N + p / R) - t)| ≤ 1 / R ∧
      |(p : ℝ)| ≤ A * (h * cyclicDist (a - b) 0 + 3 / 2) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hR : 0 < R := by linarith [hM.two_le]
  have hd := kernel_point_dist a b ht
  set d : ℝ := ((cyclicDist (a - b) 0 : ℕ) : ℝ) with hd'
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set δ : ℝ := t - a.val / N - round (t - a.val / N) with hδ
  have hp := abs_sub_round (R * δ)
  refine ⟨round (R * δ), ?_, ?_⟩
  · refine (round_le _ (-round (t - a.val / N))).trans ?_
    have e : (a.val / N + (round (R * δ) : ℝ) / R) - t -
        ((-round (t - a.val / N) : ℤ) : ℝ) = -(R * δ - round (R * δ)) / R := by
      have e1 : t = δ + a.val / N + round (t - a.val / N) := by
        rw [hδ]
        ring
      have e2 : -(R * δ - (round (R * δ) : ℝ)) / R = (round (R * δ) : ℝ) / R - δ := by
        field_simp
        ring
      rw [e2]
      push_cast
      linarith
    rw [e, abs_div, abs_neg, abs_of_pos hR]
    exact div_le_div_of_nonneg_right (hp.trans (by norm_num)) hR.le
  · have h1 : |(round (R * δ) : ℝ)| ≤ |R * δ| + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub (round (R * δ) : ℝ) (R * δ)
      rw [abs_sub_comm] at this
      linarith
    have h2 : |R * δ| ≤ A * h * (d + 1) := by
      rw [abs_mul, abs_of_pos hR]
      refine (mul_le_mul_of_nonneg_left hd hR.le).trans ?_
      rw [mul_div_assoc', div_le_iff₀ hN]
      have := mul_le_mul_of_nonneg_right hM.le_side (by linarith : 0 ≤ d + 1)
      linarith
    have h3 : A * h ≤ A := mul_le_of_le_one_right (by linarith) hM.le_one
    linarith

/-- The lattice point next to a point of a cell, §8.1 [ss:proxy:1]. -/
private lemma kernel_near_point {A R h : ℝ} {N : ℕ} [NeZero N] (hA : 1 ≤ A)
    (hM : IsMesh A R h N) (x y : Site N) {q : ℝ × ℝ} (hq : q ∈ meshCell N y) :
    ∃ p : ℤ × ℤ, R * squareDist (x.1.val / N + p.1 / R, x.2.val / N + p.2 / R) q ≤ 1 ∧
      |(p.1 : ℝ)| + |(p.2 : ℝ)| ≤ 2 * A * (h * torusDist (x - y) 0 + 3 / 2) := by
  have hR : 0 < R := by linarith [hM.two_le]
  obtain ⟨p₁, h1, h2⟩ := kernel_near_coord hA hM x.1 y.1 hq.1
  obtain ⟨p₂, h3, h4⟩ := kernel_near_coord hA hM x.2 y.2 hq.2
  refine ⟨(p₁, p₂), ?_, ?_⟩
  · have h5 : squareDist (x.1.val / N + p₁ / R, x.2.val / N + p₂ / R) q ≤ 1 / R := max_le h1 h3
    refine (mul_le_mul_of_nonneg_left h5 hR.le).trans (le_of_eq ?_)
    field_simp
  · have key : ∀ m : ℕ, m ≤ torusDist (x - y) 0 →
        A * (h * m + 3 / 2) ≤ A * (h * torusDist (x - y) 0 + 3 / 2) := by
      intro m hm
      have hm' : (m : ℝ) ≤ torusDist (x - y) 0 := Nat.cast_le.mpr hm
      have := mul_le_mul_of_nonneg_left hm' hM.pos.le
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h5 := key _ (le_max_left (cyclicDist (x - y).1 (0 : Site N).1)
      (cyclicDist (x - y).2 (0 : Site N).2))
    have h6 := key _ (le_max_right (cyclicDist (x - y).1 (0 : Site N).1)
      (cyclicDist (x - y).2 (0 : Site N).2))
    have h7 := add_le_add (h2.trans h5) (h4.trans h6)
    refine h7.trans (le_of_eq ?_)
    ring

/-- `Σ_T s_T ≤ C` after (8.6) [disp:proxy:6]: `Y_x` is a linear polynomial in the Gaussians of the
pieces, and the standard deviations of its parts in the tiles have a bounded sum, uniformly in `R`,
the mesh and the tiling. -/
theorem massField_tile_sum {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h : ℝ) (N : ℕ) [NeZero N], IsMesh A R h N →
    ∀ {ι θ : Type} [Fintype ι] [Fintype θ] [DecidableEq θ] (S : ι → Set (ℝ × ℝ))
      (c : ι → Site N) (tile : ι → θ),
      IsPieces S → IsRefined N S c → IsTiling A R S tile → ∀ x : Site N, ∃ b : ι → ℝ,
        (∀ g, massField (N * h) (meshField S c g) x = ∑ i, b i * g i) ∧
        ∑ t, Real.sqrt (∑ i with tile i = t, b i ^ 2) ≤ C := by
  obtain ⟨κ, hκ, H⟩ := massKernel_sq_le
  obtain ⟨C₁, hC₁, H₁⟩ := H A hA
  have hA0 : 0 < A := by linarith
  set a : ℝ := κ / (2 * A) with ha
  have ha0 : 0 < a := by positivity
  have hsum := kernel_exp_summable ha0
  set W : ℤ × ℤ → ℝ := fun p => Real.exp (-a * |(p.1 : ℝ)|) * Real.exp (-a * |(p.2 : ℝ)|) with hW
  have hW0 : ∀ p, 0 ≤ W p := fun p => by
    simp only [hW]
    positivity
  refine ⟨Real.sqrt (Real.exp (3 / 2 * κ) * (A * ∑' p, W p)) * Real.sqrt C₁ + 1, by positivity, ?_⟩
  intro R h N _ hM ι θ _ _ _ S c tile hS hc hT x
  classical
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hh := hM.pos
  set b : ι → ℝ := fun i =>
    h⁻¹ * massKernel (N * h) (x - c i) * (N * Real.sqrt (pieceArea S i)) with hb
  refine ⟨b, fun g => ?_, ?_⟩
  · rw [massField_eq_kernel hh, ← Finset.sum_fiberwise Finset.univ c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [meshField, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hb]
    rw [(Finset.mem_filter.1 hi).2]
    ring
  -- the weighted square sum over the pieces
  set D : ι → ℝ := fun i => κ * h * torusDist (x - c i) 0 with hD
  have hweighted : ∑ i, Real.exp (D i) * b i ^ 2 ≤ C₁ := by
    have h1 : ∑ i, Real.exp (D i) * b i ^ 2 = (h⁻¹) ^ 2 * ∑ z : Site N,
        Real.exp (κ * h * torusDist z 0) * massKernel (N * h) z ^ 2 := by
      rw [← Finset.sum_fiberwise Finset.univ c, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => ?_
      rw [Equiv.subLeft_apply]
      have h2 : ∀ i ∈ Finset.univ.filter (fun i => c i = y), Real.exp (D i) * b i ^ 2 =
          (h⁻¹) ^ 2 * (Real.exp (κ * h * torusDist (x - y) 0) *
            massKernel (N * h) (x - y) ^ 2) * (N * Real.sqrt (pieceArea S i)) ^ 2 := by
        intro i hi
        simp only [hD, hb]
        rw [(Finset.mem_filter.1 hi).2]
        ring
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, kernel_sum_area hS hc y, mul_one]
    rw [h1]
    have h3 := H₁ N h hh hM.le_one (by linarith [hM.two_le, hM.le_side])
    refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans (le_of_eq ?_)
    field_simp
  -- one lattice point and one distance for each tile with a nonempty piece
  set P : Finset θ := Finset.univ.filter fun t => ∃ i, tile i = t ∧ (S i).Nonempty with hP
  have hpt : ∀ t, ∃ (E : ℝ) (p : ℤ × ℤ), t ∈ P →
      (∀ j, tile j = t → (S j).Nonempty → E ≤ D j) ∧
        Real.exp (-E) ≤ Real.exp (3 / 2 * κ) * W p ∧
        ∃ i, tile i = t ∧ ∃ q ∈ S i,
          R * squareDist (x.1.val / N + p.1 / R, x.2.val / N + p.2 / R) q ≤ 1 := by
    intro t
    by_cases ht : t ∈ P
    · obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.1 ht).2
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter fun i => tile i = t ∧ (S i).Nonempty) D
        ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
      obtain ⟨hit, q, hq⟩ := (Finset.mem_filter.1 hi).2
      obtain ⟨p, hp1, hp2⟩ := kernel_near_point hA hM x (c i) (hc i hq)
      refine ⟨D i, p, fun _ => ⟨fun j hj hj' =>
        hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hj'⟩), ?_, i, hit, q, hq, hp1⟩⟩
      simp only [hW, hD]
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_left hp2 ha0.le
      have h2 : a * (2 * A * (h * torusDist (x - c i) 0 + 3 / 2)) =
          κ * h * torusDist (x - c i) 0 + 3 / 2 * κ := by
        rw [ha]
        field_simp
      rw [h2] at h1
      linarith
    · exact ⟨0, 0, fun h' => absurd h' ht⟩
  choose E p hEp using hpt
  have hzero : ∀ i, b i ≠ 0 → (S i).Nonempty := by
    intro i hi
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact hi (by simp [hb, pieceArea, hne])
  have hcount : ∑ t ∈ P, Real.exp (-E t) ≤ Real.exp (3 / 2 * κ) * (A * ∑' p, W p) := by
    have h1 : ∑ t ∈ P, Real.exp (-E t) ≤ Real.exp (3 / 2 * κ) * ∑ t ∈ P, W (p t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t ht => (hEp t ht).2.1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [Finset.sum_comp W p]
    refine le_trans (Finset.sum_le_sum fun q _ => ?_)
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
        (hsum.sum_le_tsum (P.image p) fun q _ => hW0 q) hA0.le))
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_
      (hT.count (x.1.val / N + q.1 / R, x.2.val / N + q.2 / R))) (hW0 q)
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.mpr (Set.ncard_le_ncard (fun t ht => ?_) (Set.toFinite _))
    obtain ⟨ht', rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
    exact (hEp t ht').2.2
  have hoff : ∀ t ∉ P, Real.sqrt (∑ i with tile i = t, b i ^ 2) = 0 := by
    intro t ht
    rw [Finset.sum_eq_zero, Real.sqrt_zero]
    intro i hi
    by_contra hne
    exact ht (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, (Finset.mem_filter.1 hi).2,
      hzero i fun h0 => hne (by rw [h0]; ring)⟩)
  rw [← Finset.sum_subset (Finset.subset_univ P) fun t _ ht => hoff t ht]
  have h1 := kernel_tile_cauchy P tile b D E
    (fun i hi hbi => (hEp _ hi).1 i rfl (hzero i hbi)) hweighted
  have h2 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcount) (Real.sqrt_nonneg C₁)
  linarith

end AndersonEdge
