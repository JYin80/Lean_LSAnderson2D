module

public import AndersonEdge.Annular.Conjugate
public import AndersonEdge.Annular.Weight
public import AndersonEdge.Packet.Space
public import Mathlib.Analysis.Real.Sqrt

/-!
# Interpolation between the first and the second Sobolev norm

The embeddings of §21.4 [sub:propagate-4] on a periodic square of side at least one: the supremum,
the fourth norm of the gradient and the Hölder norm of exponent `1/2`.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Annular

open Anderson2D.Fourier (phase)

/-- `‖f‖_{H¹}²` with mass `h²` per site (§21.2 [sub:propagate-2]). -/
def h1Sq {N : ℕ} [NeZero N] (h : ℝ) (f : Site N → ℂ) : ℝ :=
  h ^ 2 * (∑ x, ‖f x‖ ^ 2) + gridEnergy f

/-- `‖f‖_{H²}² = ‖(1 + L) f‖_2²` with mass `h²` per site (§21.4 [sub:propagate-4]). -/
def h2Sq {N : ℕ} [NeZero N] (h : ℝ) (f : Site N → ℂ) : ℝ := h ^ 2 * ∑ x, ‖f x + annLap h 1 f x‖ ^ 2

/-! ### Characters -/

/-- The character is multiplicative in the site. -/
private lemma sobolev_phase_add {N : ℕ} [NeZero N] (k x y : Site N) :
    phase N k (x + y) = phase N k x * phase N k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

/-- Conjugation of a character reflects the site. -/
private lemma sobolev_phase_star {N : ℕ} [NeZero N] (k x : Site N) :
    star (phase N k x) = phase N k (-x) := by
  simp only [← starRingEnd_apply, phase, map_mul, Prod.fst_neg, Prod.snd_neg, mul_neg,
    AddChar.map_neg_eq_conj]

/-- The character has modulus one. -/
private lemma sobolev_phase_norm {N : ℕ} [NeZero N] (k x : Site N) : ‖phase N k x‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

/-- The Fourier coefficient of a multiple of a difference along a step `v`. -/
private lemma sobolev_hat_diff {N : ℕ} [NeZero N] (c : ℂ) (f : Site N → ℂ) (v k : Site N) :
    gridHat (fun x => c * (f (x + v) - f x)) k = c * ((phase N k v - 1) * gridHat f k) := by
  have hshift : ∑ x, star (phase N k x) * f (x + v) =
      phase N k v * ∑ x, star (phase N k x) * f x := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun x => ?_
    simp only [Equiv.coe_addRight]
    rw [← mul_assoc, sobolev_phase_star, sobolev_phase_star, ← sobolev_phase_add, neg_add_rev,
      add_neg_cancel_left]
  have e : ∑ x, star (phase N k x) * (c * (f (x + v) - f x)) =
      c * ((∑ x, star (phase N k x) * f (x + v)) - ∑ x, star (phase N k x) * f x) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [gridHat, e, hshift]
  ring

/-- The squared distance of a character of `ℤ/N` from one. -/
private lemma sobolev_char_sub_one {N : ℕ} [NeZero N] (j : ZMod N) :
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

/-- The symbol `ρ(k)` through the characters at the two unit steps. -/
private lemma sobolev_symbol {N : ℕ} [NeZero N] (k : Site N) :
    gridSymbol k = (N : ℝ) ^ 2 * (‖phase N k (1, 0) - 1‖ ^ 2 + ‖phase N k (0, 1) - 1‖ ^ 2) := by
  have h1 : phase N k (1, 0) = ZMod.stdAddChar k.1 := by simp [phase]
  have h2 : phase N k (0, 1) = ZMod.stdAddChar k.2 := by simp [phase]
  rw [h1, h2, sobolev_char_sub_one, sobolev_char_sub_one, gridSymbol]
  ring

/-! ### The two norms in Fourier variables -/

/-- The periodic weight is at least one. -/
private lemma sobolev_weight_ge {N : ℕ} [NeZero N] (R : ℝ) (k : Site N) : 1 ≤ perW R k := by
  have h0 : 0 ≤ gridSymbol k := by
    unfold gridSymbol
    positivity
  have h1 : 0 ≤ gridSymbol k / R ^ 2 := by positivity
  unfold perW
  linarith

/-- The multiplier of `1 + L` is the periodic weight. -/
private lemma sobolev_mult {N : ℕ} [NeZero N] {h : ℝ} (hh : h ≠ 0) (k : Site N) :
    1 + annSym h 1 k = (perW (h * N) k : ℂ) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have unit : ∀ u : Site N, ((‖phase N k u - 1‖ ^ 2 : ℝ) : ℂ) =
      2 - phase N k u - star (phase N k u) := by
    intro u
    have h0 : phase N k u * (starRingEnd ℂ) (phase N k u) = 1 := by
      rw [Complex.mul_conj', sobolev_phase_norm]
      simp
    push_cast
    rw [← Complex.mul_conj', map_sub, map_one, ← starRingEnd_apply]
    linear_combination h0
  rw [annSym, perW, sobolev_symbol]
  push_cast
  have u1 := unit (1, 0)
  have u2 := unit (0, 1)
  push_cast at u1 u2
  rw [u1, u2]
  field_simp
  ring

/-- Each squared difference quotient of a character is at most the weight. -/
private lemma sobolev_step_le {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) (k : Site N) :
    ‖phase N k (1, 0) - 1‖ ^ 2 / h ^ 2 ≤ perW (h * N) k ∧
      ‖phase N k (0, 1) - 1‖ ^ 2 / h ^ 2 ≤ perW (h * N) k := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have e : perW (h * N) k = 1 + (‖phase N k (1, 0) - 1‖ ^ 2 / h ^ 2 +
      ‖phase N k (0, 1) - 1‖ ^ 2 / h ^ 2) := by
    unfold perW
    rw [sobolev_symbol]
    field_simp
  have h1 : 0 ≤ ‖phase N k (1, 0) - 1‖ ^ 2 / h ^ 2 := by positivity
  have h2 : 0 ≤ ‖phase N k (0, 1) - 1‖ ^ 2 / h ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

/-- The first norm in Fourier variables, with `R = hN`. -/
private lemma sobolev_h1 {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) (f : Site N → ℂ) :
    h1Sq h f = (h * N) ^ 2 * ∑ k, perW (h * N) k * ‖gridHat f k‖ ^ 2 :=
  (wForm_periodic hh f).symm

/-- The second norm in Fourier variables, with `R = hN`. -/
private lemma sobolev_h2 {N : ℕ} [NeZero N] {h : ℝ} (hh : h ≠ 0) (f : Site N → ℂ) :
    h2Sq h f = (h * N) ^ 2 * ∑ k, perW (h * N) k ^ 2 * ‖gridHat f k‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have e : ∀ k : Site N, ‖gridHat (fun x => f x + annLap h 1 f x) k‖ ^ 2 =
      perW (h * N) k ^ 2 * ‖gridHat f k‖ ^ 2 := by
    intro k
    have hadd : gridHat (fun x => f x + annLap h 1 f x) k =
        gridHat f k + gridHat (annLap h 1 f) k := by
      simp only [gridHat, mul_add, Finset.sum_add_distrib]
    have hmul : gridHat (fun x => f x + annLap h 1 f x) k =
        (perW (h * N) k : ℂ) * gridHat f k := by
      rw [hadd, annLap_hat, ← sobolev_mult hh]
      ring
    rw [hmul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hp := gridHat_parseval (fun x => f x + annLap h 1 f x)
  simp only [e, gridMass] at hp
  rw [h2Sq, hp]
  field_simp

/-! ### The supremum -/

/-- The supremum between the two norms (§21.4 [sub:propagate-4]). -/
theorem sup_interp : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h : ℝ), 0 < h → 1 ≤ h * N →
    ∀ (f : Site N → ℂ) (x : Site N),
      ‖f x‖ ^ 2 ≤ C * (Real.sqrt (h1Sq h f) * Real.sqrt (h2Sq h f)) := by
  obtain ⟨A, hA, hcw⟩ := countWeight_periodic
  obtain ⟨C, hC, hsum⟩ := sum_threeHalves_le hA
  refine ⟨C, hC, fun N _ h hh hR f x => ?_⟩
  have hR0 : (0 : ℝ) ≤ h * N := zero_le_one.trans hR
  set w : Site N → ℝ := perW (h * N) with hwdef
  have hw : ∀ k, 0 < w k := fun k => zero_lt_one.trans_le (sobolev_weight_ge _ k)
  set v : Site N → ℝ := fun k => w k * Real.sqrt (w k) with hvdef
  have hv : ∀ k, 0 < v k := fun k => mul_pos (hw k) (Real.sqrt_pos.mpr (hw k))
  have h0 : ‖f x‖ ≤ ∑ k, ‖gridHat f k‖ := by
    rw [← gridHat_inversion f x]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, sobolev_phase_norm, mul_one]
  have cs1 : (∑ k, ‖gridHat f k‖) ^ 2 ≤
      (∑ k, v k * ‖gridHat f k‖ ^ 2) * ∑ k, (v k)⁻¹ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k => Real.sqrt (v k) * ‖gridHat f k‖) (fun k => (Real.sqrt (v k))⁻¹)
    have e0 : ∀ k, Real.sqrt (v k) * ‖gridHat f k‖ * (Real.sqrt (v k))⁻¹ = ‖gridHat f k‖ :=
      fun k => by
        have : Real.sqrt (v k) ≠ 0 := (Real.sqrt_pos.mpr (hv k)).ne'
        field_simp
    have e1 : ∀ k, (Real.sqrt (v k) * ‖gridHat f k‖) ^ 2 = v k * ‖gridHat f k‖ ^ 2 := fun k => by
      rw [mul_pow, Real.sq_sqrt (hv k).le]
    have e2 : ∀ k, (Real.sqrt (v k))⁻¹ ^ 2 = (v k)⁻¹ := fun k => by
      rw [inv_pow, Real.sq_sqrt (hv k).le]
    simpa only [e0, e1, e2] using h
  have cs2 : ∑ k, v k * ‖gridHat f k‖ ^ 2 ≤ Real.sqrt (∑ k, w k * ‖gridHat f k‖ ^ 2) *
      Real.sqrt (∑ k, w k ^ 2 * ‖gridHat f k‖ ^ 2) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun k => Real.sqrt (w k) * ‖gridHat f k‖) (fun k => w k * ‖gridHat f k‖)
    have e0 : ∀ k, Real.sqrt (w k) * ‖gridHat f k‖ * (w k * ‖gridHat f k‖) =
        v k * ‖gridHat f k‖ ^ 2 := fun k => by
      simp only [hvdef]
      ring
    have e1 : ∀ k, (Real.sqrt (w k) * ‖gridHat f k‖) ^ 2 = w k * ‖gridHat f k‖ ^ 2 := fun k => by
      rw [mul_pow, Real.sq_sqrt (hw k).le]
    have e2 : ∀ k, (w k * ‖gridHat f k‖) ^ 2 = w k ^ 2 * ‖gridHat f k‖ ^ 2 := fun k => by
      rw [mul_pow]
    simpa only [e0, e1, e2] using h
  have hs : ∑ k, (v k)⁻¹ ≤ C * (h * N) ^ 2 := by
    have e : ∀ k, (v k)⁻¹ = w k ^ (-(3 / 2) : ℝ) := fun k => by
      rw [Real.rpow_neg (hw k).le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (hw k), Real.rpow_one, ← Real.sqrt_eq_rpow]
    simp only [e]
    exact hsum N (h * N) w hR (hcw N (h * N) hR)
  have e1 : Real.sqrt (h1Sq h f) = h * N * Real.sqrt (∑ k, w k * ‖gridHat f k‖ ^ 2) := by
    rw [sobolev_h1 hh, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR0]
  have e2 : Real.sqrt (h2Sq h f) = h * N * Real.sqrt (∑ k, w k ^ 2 * ‖gridHat f k‖ ^ 2) := by
    rw [sobolev_h2 hh.ne', Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR0]
  calc ‖f x‖ ^ 2 ≤ (∑ k, ‖gridHat f k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
    _ ≤ (∑ k, v k * ‖gridHat f k‖ ^ 2) * ∑ k, (v k)⁻¹ := cs1
    _ ≤ (Real.sqrt (∑ k, w k * ‖gridHat f k‖ ^ 2) *
          Real.sqrt (∑ k, w k ^ 2 * ‖gridHat f k‖ ^ 2)) * (C * (h * N) ^ 2) :=
        mul_le_mul cs2 hs (Finset.sum_nonneg fun k _ => (inv_pos.mpr (hv k)).le) (by positivity)
    _ = C * (Real.sqrt (h1Sq h f) * Real.sqrt (h2Sq h f)) := by
        rw [e1, e2]
        ring

/-! ### The fourth norm of the gradient -/

/-- The fourth norm of a complex function, from the inequality for real functions applied to the
real and imaginary parts (§21.4 [sub:propagate-4]). -/
private lemma sobolev_four : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h : ℝ), 0 < h → h ≤ 1 →
    1 ≤ h * N → ∀ g : Site N → ℂ,
      h ^ 2 * ∑ x, ‖g x‖ ^ 4 ≤ C * (h ^ 2 * ∑ x, ‖g x‖ ^ 2) * h1Sq h g := by
  obtain ⟨C, hC, hlad⟩ := Packet.lat_ladyzhenskaya
  refine ⟨2 * C, by positivity, fun N _ h hh h1 hN g => ?_⟩
  set u : Site N → ℝ := fun x => (g x).re with hu
  set v : Site N → ℝ := fun x => (g x).im with hv
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hmass : Packet.latMass h u + Packet.latMass h v = h ^ 2 * ∑ x, ‖g x‖ ^ 2 := by
    unfold Packet.latMass
    rw [← mul_add, ← Finset.sum_add_distrib]
    simp only [hu, hv, hsq]
  have hgrad : Packet.latGrad u + Packet.latGrad v = gridEnergy g := by
    unfold Packet.latGrad gridEnergy
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hu, hv, hsq, Complex.sub_re, Complex.sub_im]
    ring
  have hH : Packet.latH1 h u + Packet.latH1 h v = h1Sq h g := by
    unfold Packet.latH1 h1Sq
    rw [← hmass, ← hgrad]
    ring
  have hm0 : ∀ a : Site N → ℝ, 0 ≤ Packet.latMass h a := fun a => by
    unfold Packet.latMass
    positivity
  have hH0 : ∀ a : Site N → ℝ, 0 ≤ Packet.latH1 h a := fun a => by
    refine add_nonneg (hm0 a) ?_
    unfold Packet.latGrad
    positivity
  have hpt : ∑ x, ‖g x‖ ^ 4 ≤ 2 * ((∑ x, u x ^ 4) + ∑ x, v x ^ 4) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [show ‖g x‖ ^ 4 = (‖g x‖ ^ 2) ^ 2 by ring, hsq]
    simp only [hu, hv]
    nlinarith [sq_nonneg ((g x).re ^ 2 - (g x).im ^ 2)]
  have hu4 := hlad N h hh h1 hN u
  have hv4 := hlad N h hh h1 hN v
  have hcross : C * Packet.latMass h u * Packet.latH1 h u +
      C * Packet.latMass h v * Packet.latH1 h v ≤
      C * (Packet.latMass h u + Packet.latMass h v) *
        (Packet.latH1 h u + Packet.latH1 h v) := by
    have c1 := mul_nonneg (mul_nonneg hC.le (hm0 u)) (hH0 v)
    have c2 := mul_nonneg (mul_nonneg hC.le (hm0 v)) (hH0 u)
    nlinarith
  rw [← hmass, ← hH]
  calc h ^ 2 * ∑ x, ‖g x‖ ^ 4 ≤ h ^ 2 * (2 * ((∑ x, u x ^ 4) + ∑ x, v x ^ 4)) :=
        mul_le_mul_of_nonneg_left hpt (sq_nonneg _)
    _ = 2 * ((h ^ 2 * ∑ x, u x ^ 4) + h ^ 2 * ∑ x, v x ^ 4) := by ring
    _ ≤ 2 * (C * (Packet.latMass h u + Packet.latMass h v) *
          (Packet.latH1 h u + Packet.latH1 h v)) :=
        mul_le_mul_of_nonneg_left ((add_le_add hu4 hv4).trans hcross) zero_le_two
    _ = _ := by ring

/-- The fourth norm of the gradient between the two norms, in place of `H^{1/2} ⊂ L⁴` for the
gradient (§21.4 [sub:propagate-4]). -/
theorem grad_interp : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h : ℝ), 0 < h → h ≤ 1 →
    1 ≤ h * N → ∀ f : Site N → ℂ, h ^ 2 * ∑ x, ((‖f (x + (1, 0)) - f x‖ / h) ^ 4 +
      (‖f (x + (0, 1)) - f x‖ / h) ^ 4) ≤ C * h1Sq h f * h2Sq h f := by
  obtain ⟨C, hC, hfour⟩ := sobolev_four
  refine ⟨C, hC, fun N _ h hh h1 hN f => ?_⟩
  have dir : ∀ v : Site N, (∀ k, ‖phase N k v - 1‖ ^ 2 / h ^ 2 ≤ perW (h * N) k) →
      h ^ 2 * ∑ x, (‖f (x + v) - f x‖ / h) ^ 4 ≤
        C * (∑ x, ‖f (x + v) - f x‖ ^ 2) * h2Sq h f := by
    intro v hv
    set g : Site N → ℂ := fun x => (h : ℂ)⁻¹ * (f (x + v) - f x) with hgdef
    have hg : ∀ x, ‖g x‖ = ‖f (x + v) - f x‖ / h := fun x => by
      simp only [hgdef, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh,
        div_eq_inv_mul]
    have hM : h ^ 2 * ∑ x, ‖g x‖ ^ 2 = ∑ x, ‖f (x + v) - f x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hg]
      field_simp
    have hH : h1Sq h g ≤ h2Sq h f := by
      rw [sobolev_h1 hh, sobolev_h2 hh.ne']
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (sq_nonneg _)
      have e : ‖gridHat g k‖ ^ 2 = ‖phase N k v - 1‖ ^ 2 / h ^ 2 * ‖gridHat f k‖ ^ 2 := by
        rw [hgdef, sobolev_hat_diff, norm_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hh]
        ring
      have hw0 : 0 ≤ perW (h * N) k := zero_le_one.trans (sobolev_weight_ge _ k)
      rw [e, sq (perW (h * N) k), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hv k) (sq_nonneg _)) hw0
    have h4 := hfour N h hh h1 hN g
    rw [hM] at h4
    simp only [hg] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left hH (by positivity))
  have h10 := dir (1, 0) fun k => (sobolev_step_le hh k).1
  have h01 := dir (0, 1) fun k => (sobolev_step_le hh k).2
  have hE : (∑ x, ‖f (x + (1, 0)) - f x‖ ^ 2) + ∑ x, ‖f (x + (0, 1)) - f x‖ ^ 2 ≤
      h1Sq h f := by
    rw [← Finset.sum_add_distrib]
    exact le_add_of_nonneg_left (by positivity)
  have h2 : 0 ≤ h2Sq h f := by
    unfold h2Sq
    positivity
  rw [Finset.sum_add_distrib, mul_add]
  refine (add_le_add h10 h01).trans ?_
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hC.le) h2
  linarith

/-! ### The Hölder bound -/

/-- The least representative of a difference is at most the cyclic distance. -/
private lemma sobolev_coord_le {N : ℕ} [NeZero N] (a b : ZMod N) :
    (a - b).valMinAbs.natAbs ≤ cyclicDist a b := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  unfold cyclicDist
  rw [show b - a = -(a - b) by ring, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · exact le_rfl

/-- The increment of a character, by the phase of the increment. -/
private lemma sobolev_phase_diff {N : ℕ} [NeZero N] (k x y : Site N) :
    ‖phase N k x - phase N k y‖ ^ 2 ≤ 4 * Real.pi * (torusDist x y : ℝ) / N *
      (|(k.1.valMinAbs : ℝ)| + |(k.2.valMinAbs : ℝ)|) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set z : Site N := x - y with hz
  set j : ℤ := k.1.valMinAbs * z.1.valMinAbs + k.2.valMinAbs * z.2.valMinAbs with hj
  set θ : ℝ := 2 * Real.pi * j / N with hθ
  have hx : phase N k x = phase N k y * phase N k z := by
    rw [← sobolev_phase_add, hz, add_sub_cancel]
  have hexp : phase N k z = Complex.exp (Complex.I * (θ : ℂ)) := by
    have e : phase N k z = ZMod.stdAddChar (j : ZMod N) := by
      unfold phase
      rw [← AddChar.map_add_eq_mul]
      congr 1
      simp only [hj, Int.cast_add, Int.cast_mul, ZMod.coe_valMinAbs]
    rw [e, ZMod.stdAddChar_coe]
    congr 1
    rw [hθ]
    push_cast
    ring
  have hsub : ‖phase N k x - phase N k y‖ = ‖2 * Real.sin (θ / 2)‖ := by
    rw [hx, ← mul_sub_one, norm_mul, sobolev_phase_norm, one_mul, hexp,
      Complex.norm_exp_I_mul_ofReal_sub_one]
  have hsin : (2 * Real.sin (θ / 2)) ^ 2 ≤ 2 * |θ| := by
    have h1 : |Real.sin (θ / 2)| ≤ 1 := Real.abs_sin_le_one _
    have h2 : |Real.sin (θ / 2)| ≤ |θ| / 2 := by
      refine Real.abs_sin_le_abs.trans (le_of_eq ?_)
      rw [abs_div, abs_two]
    have h3 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    rw [← sq, sq_abs] at h3
    linarith
  have hb : ∀ (a b : ZMod N), cyclicDist a b ≤ torusDist x y →
      |((a - b).valMinAbs : ℝ)| ≤ (torusDist x y : ℝ) := by
    intro a b hab
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast (sobolev_coord_le a b).trans hab
  have hz1 : |(z.1.valMinAbs : ℝ)| ≤ (torusDist x y : ℝ) := hb x.1 y.1 (le_max_left _ _)
  have hz2 : |(z.2.valMinAbs : ℝ)| ≤ (torusDist x y : ℝ) := hb x.2 y.2 (le_max_right _ _)
  have hjle : |(j : ℝ)| ≤
      (torusDist x y : ℝ) * (|(k.1.valMinAbs : ℝ)| + |(k.2.valMinAbs : ℝ)|) := by
    rw [hj]
    push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, mul_add, mul_comm (torusDist x y : ℝ),
      mul_comm (torusDist x y : ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left hz1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hz2 (abs_nonneg _))
  have hθabs : |θ| = 2 * Real.pi / N * |(j : ℝ)| := by
    rw [hθ, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hN]
    ring
  rw [hsub, Real.norm_eq_abs, sq_abs]
  refine hsin.trans ?_
  rw [hθabs]
  have := mul_le_mul_of_nonneg_left hjle (by positivity : (0 : ℝ) ≤ 4 * Real.pi / N)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · ring
  · ring

/-- The frequency is at most `R` times the square root of the weight. -/
private lemma sobolev_freq_le {N : ℕ} [NeZero N] {R : ℝ} (hR : 0 < R) (k : Site N) :
    |(k.1.valMinAbs : ℝ)| + |(k.2.valMinAbs : ℝ)| ≤ R * Real.sqrt (perW R k) := by
  have hw : 0 ≤ perW R k := zero_le_one.trans (sobolev_weight_ge _ k)
  have hsym : gridSymbol k ≤ R ^ 2 * perW R k := by
    have e : R ^ 2 * perW R k = R ^ 2 + gridSymbol k := by
      unfold perW
      field_simp
    rw [e]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h16 := (gridSymbol_bounds k).1
  unfold freqSq at h16
  have hsq : (|(k.1.valMinAbs : ℝ)| + |(k.2.valMinAbs : ℝ)|) ^ 2 ≤
      (R * Real.sqrt (perW R k)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hw]
    have h1 := sq_abs (k.1.valMinAbs : ℝ)
    have h2 := sq_abs (k.2.valMinAbs : ℝ)
    nlinarith [sq_nonneg (|(k.1.valMinAbs : ℝ)| - |(k.2.valMinAbs : ℝ)|),
      sq_nonneg (k.1.valMinAbs : ℝ), sq_nonneg (k.2.valMinAbs : ℝ)]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (by positivity))

/-- The Hölder bound of exponent `1/2` from the second norm (§21.4 [sub:propagate-4]). -/
theorem holder_of_h2 : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h : ℝ), 0 < h → 1 ≤ h * N →
    ∀ (f : Site N → ℂ) (x y : Site N),
      ‖f x - f y‖ ^ 2 ≤ C * (h * torusDist x y) * h2Sq h f := by
  obtain ⟨A, hA, hcw⟩ := countWeight_periodic
  obtain ⟨C, hC, hsum⟩ := sum_threeHalves_le hA
  refine ⟨4 * Real.pi * C, by positivity, fun N _ h hh hR f x y => ?_⟩
  have hR0 : (0 : ℝ) < h * N := zero_lt_one.trans_le hR
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set d : ℝ := (torusDist x y : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set w : Site N → ℝ := perW (h * N) with hwdef
  have hw : ∀ k, 0 < w k := fun k => zero_lt_one.trans_le (sobolev_weight_ge _ k)
  set e : Site N → ℝ := fun k => ‖phase N k x - phase N k y‖ with he
  have hinc : ∀ k, e k ^ 2 ≤ 4 * Real.pi * (h * d) * Real.sqrt (w k) := by
    intro k
    refine (sobolev_phase_diff k x y).trans ?_
    have := mul_le_mul_of_nonneg_left (sobolev_freq_le hR0 k)
      (by positivity : (0 : ℝ) ≤ 4 * Real.pi * d / N)
    refine this.trans (le_of_eq ?_)
    rw [← hwdef]
    field_simp
  have h0 : ‖f x - f y‖ ≤ ∑ k, ‖gridHat f k‖ * e k := by
    rw [← gridHat_inversion f x, ← gridHat_inversion f y, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
    rw [← mul_sub, norm_mul]
  have cs : (∑ k, ‖gridHat f k‖ * e k) ^ 2 ≤
      (∑ k, w k ^ 2 * ‖gridHat f k‖ ^ 2) * ∑ k, (e k / w k) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k => w k * ‖gridHat f k‖) (fun k => e k / w k)
    have e0 : ∀ k, w k * ‖gridHat f k‖ * (e k / w k) = ‖gridHat f k‖ * e k := fun k => by
      have : w k ≠ 0 := (hw k).ne'
      field_simp
    have e1 : ∀ k, (w k * ‖gridHat f k‖) ^ 2 = w k ^ 2 * ‖gridHat f k‖ ^ 2 := fun k => by
      rw [mul_pow]
    simpa only [e0, e1] using h
  have hs : ∑ k, (e k / w k) ^ 2 ≤ 4 * Real.pi * (h * d) * (C * (h * N) ^ 2) := by
    have hterm : ∀ k, (e k / w k) ^ 2 ≤ 4 * Real.pi * (h * d) * w k ^ (-(3 / 2) : ℝ) := by
      intro k
      have hr : w k ^ (-(3 / 2) : ℝ) = Real.sqrt (w k) / w k ^ 2 := by
        rw [Real.rpow_neg (hw k).le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add (hw k), Real.rpow_one, ← Real.sqrt_eq_rpow]
        have h1 : Real.sqrt (w k) ≠ 0 := (Real.sqrt_pos.mpr (hw k)).ne'
        have h2 : w k ≠ 0 := (hw k).ne'
        field_simp
        rw [Real.sq_sqrt (hw k).le]
      rw [hr, div_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hinc k) (sq_nonneg _)
    refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum N (h * N) w hR (hcw N (h * N) hR)) (by positivity)
  calc ‖f x - f y‖ ^ 2 ≤ (∑ k, ‖gridHat f k‖ * e k) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h0 2
    _ ≤ (∑ k, w k ^ 2 * ‖gridHat f k‖ ^ 2) * ∑ k, (e k / w k) ^ 2 := cs
    _ ≤ (∑ k, w k ^ 2 * ‖gridHat f k‖ ^ 2) * (4 * Real.pi * (h * d) * (C * (h * N) ^ 2)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 4 * Real.pi * C * (h * d) * h2Sq h f := by
        rw [sobolev_h2 hh.ne', ← hwdef]
        ring

end AndersonEdge.Annular
