module

public import AndersonEdge.Annular.Local
public import AndersonEdge.Annular.Tilt
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The free difference on a finite square

The column formula and (21.13) [eq:W35] of §21.5 [sub:propagate-5] with Chebyshev polynomials in
place of the root `λ`, and the lower bound of the free difference on the box off the centre.
-/

@[expose] public section

open Polynomial.Chebyshev

noncomputable section

namespace AndersonEdge.Annular

variable {N : ℕ} [NeZero N]

/-- `cosh(λh) = 1 + 2 sin²(hq₂/2) - mh²/2` for the root `λ` before (21.13) [eq:W35], at the
transverse frequency `q₂ = 2πq/R`. -/
def rootCosh (h m : ℝ) (q : ZMod N) : ℝ :=
  1 + 2 * Real.sin (Real.pi * q.val / N) ^ 2 - m * h ^ 2 / 2

/-- The axial column `F_τ` of §21.5 [sub:propagate-5] at `s = nh`, `c = cosh(λh)`. -/
def axialCol (N : ℕ) (h τ c : ℝ) (n : ℤ) : ℝ :=
  h / 2 * ((U ℝ (N - 1 - n)).eval c - Real.exp (-(τ * (h * N))) * (U ℝ (n - 1)).eval c) /
    (Real.cosh (h * N) + (T ℝ N).eval c)

/-- The difference `F₁ - F₋₁` in (21.13) [eq:W35] at `s = nh`, without the factor `1/R` and the
sum. -/
def axialDiff (N : ℕ) (h c : ℝ) (n : ℤ) : ℝ :=
  h * (U ℝ (n - 1)).eval c * Real.sinh (h * N) / (Real.cosh (h * N) + (T ℝ N).eval c)

/-- The box `3/32 < x₁ - z₁ < 5/32`, `|x₂ - z₂| < 1/32` of §21.5 [sub:propagate-5]. -/
def bumpBox (h : ℝ) (z : Site N) : Finset (Site N) :=
  Finset.univ.filter fun x => 3 / 32 < h * (Packet.cen (x - z)).1 ∧
    h * (Packet.cen (x - z)).1 < 5 / 32 ∧ |h * (Packet.cen (x - z)).2| < 1 / 32

/-- The difference of the two unweighted columns `ζ_τ^{x₁-z₁} g_τ`, `τ = 1, -1`
(§21.5 [sub:propagate-5]). -/
def colDiff (h : ℝ) (z : Site N) (g : ℝ → Site N → ℂ) (x : Site N) : ℂ :=
  shiftPow (tiltZ N h 1) z x * g 1 x - shiftPow (tiltZ N h (-1)) z x * g (-1) x

/-! ### The axial column -/

/-- `T_n ≥ -1` on `[-1, ∞)`. -/
private lemma column_cheb_ge {c : ℝ} (hc : -1 ≤ c) (n : ℤ) : -1 ≤ (T ℝ n).eval c := by
  rcases le_total c 1 with h1 | h1
  · rw [← Real.cos_arccos hc h1, T_real_cos]
    exact Real.neg_one_le_cos _
  · rw [← Real.cosh_arcosh h1, T_real_cosh]
    linarith [Real.one_le_cosh (n * Real.arcosh c)]

/-- The recurrence, the twisted periodicity and the inhomogeneity `h⁻¹` of the axial column, and
the difference of the two slopes (§21.5 [sub:propagate-5]). -/
theorem axialCol_spec {h τ c : ℝ} (hh : 0 < h) (hτ : τ = 1 ∨ τ = -1) (hc : -1 ≤ c) :
    (∀ n : ℤ, axialCol N h τ c (n + 1) + axialCol N h τ c (n - 1) = 2 * c * axialCol N h τ c n) ∧
      axialCol N h τ c N = -Real.exp (-(τ * (h * N))) * axialCol N h τ c 0 ∧
      2 * c * axialCol N h τ c 0 - axialCol N h τ c 1 +
        Real.exp (τ * (h * N)) * axialCol N h τ c (N - 1) = h ∧
      ∀ n : ℤ, axialCol N h 1 c n - axialCol N h (-1) c n = axialDiff N h c n := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hD : 0 < Real.cosh (h * N) + (T ℝ N).eval c := by
    have := Real.one_lt_cosh.mpr (mul_pos hh hN).ne'
    linarith [column_cheb_ge hc N]
  have hrec : ∀ k : ℤ, (U ℝ (k + 1)).eval c + (U ℝ (k - 1)).eval c = 2 * c * (U ℝ k).eval c := by
    intro k
    have := congrArg (Polynomial.eval c) (U_add_one ℝ k)
    simp at this
    linarith
  have u0 : (U ℝ (-1)).eval c = 0 := by simp
  refine ⟨fun n => ?_, ?_, ?_, fun n => ?_⟩
  · have h1 := hrec (N - 1 - n)
    have h2 := hrec (n - 1)
    simp only [axialCol]
    rw [show (N : ℤ) - 1 - (n + 1) = N - 1 - n - 1 by ring,
      show (N : ℤ) - 1 - (n - 1) = N - 1 - n + 1 by ring, show n + 1 - 1 = n - 1 + 1 by ring,
      ← add_div, ← mul_div_assoc]
    congr 1
    linear_combination h / 2 * h1 - h / 2 * Real.exp (-(τ * (h * N))) * h2
  · simp only [axialCol]
    rw [show (N : ℤ) - 1 - N = -1 by ring, show (0 : ℤ) - 1 = -1 by ring, sub_zero, u0]
    ring
  · have h1 := hrec (N - 1)
    have h2 := congrArg (Polynomial.eval c) (two_mul_T_eq_U_sub_U ℝ (N - 2))
    rw [show (N : ℤ) - 2 + 2 = N by ring] at h2
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_ofNat] at h2
    simp only [axialCol]
    rw [show (N : ℤ) - 1 - 1 = N - 2 by ring, show (N : ℤ) - 1 + 1 = N by ring] at h1
    rw [show (N : ℤ) - 1 - 0 = N - 1 by ring, show (0 : ℤ) - 1 = -1 by ring,
      show (N : ℤ) - 1 - 1 = N - 2 by ring, show (1 : ℤ) - 1 = 0 by ring,
      show (N : ℤ) - 1 - (N - 1) = 0 by ring, u0]
    have u1 : (U ℝ 0).eval c = 1 := by simp
    rw [u1]
    have e1 : Real.exp (τ * (h * N)) * Real.exp (-(τ * (h * N))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have e2 : Real.exp (τ * (h * N)) + Real.exp (-(τ * (h * N))) = 2 * Real.cosh (h * N) := by
      rcases hτ with rfl | rfl <;> rw [Real.cosh_eq]
      · rw [one_mul]; ring
      · rw [neg_one_mul, neg_neg]; ring
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, div_eq_iff hD.ne']
    linear_combination -(h / 2) * h1 + h / 2 * e2 - h / 2 * (U ℝ (N - 2)).eval c * e1 -
      h / 2 * h2
  · simp only [axialCol, axialDiff]
    rw [← sub_div, one_mul, neg_one_mul, neg_neg, Real.sinh_eq]
    congr 1
    ring

/-! ### The free column on the square -/

omit [NeZero N] in
/-- `cosh(λh) ≥ -1` for every transverse frequency. -/
private lemma column_root_ge {h m : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (hm' : m ≤ 3)
    (q : ZMod N) : -1 ≤ rootCosh h m q := by
  unfold rootCosh
  have h1 : m * h ^ 2 ≤ 3 * (1 / 4) :=
    mul_le_mul hm' (by nlinarith) (sq_nonneg _) (by norm_num)
  nlinarith [sq_nonneg (Real.sin (Real.pi * q.val / N))]

/-- The two transverse neighbours of a mode, through `cosh(λh)`. -/
private lemma column_char (h m : ℝ) (q : ZMod N) :
    (ZMod.stdAddChar q : ℂ) + ZMod.stdAddChar (-q) =
      ((4 - 2 * rootCosh h m q - m * h ^ 2 : ℝ) : ℂ) := by
  have h1 : (ZMod.stdAddChar q : ℂ) =
      Complex.exp (((2 * Real.pi * q.val / N : ℝ) : ℂ) * Complex.I) := by
    have := ZMod.stdAddChar_coe (N := N) (q.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at this
    rw [this]
    congr 1
    push_cast
    ring
  rw [AddChar.map_neg_eq_conj, Complex.add_conj, h1, Complex.exp_ofReal_mul_I_re]
  congr 1
  rw [rootCosh, Real.sin_sq_eq_half_sub,
    show 2 * (Real.pi * q.val / N) = 2 * Real.pi * q.val / N by ring]
  ring

/-- The columns of all transverse frequencies, divided by `R = hN`, solve the equation with one
source (§21.5 [sub:propagate-5]). -/
private lemma column_solve {h m τ : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (hm' : m ≤ 3)
    (hτ : τ = 1 ∨ τ = -1) (z : Site N) : ∃ G : Site N → ℂ,
    (∀ x, annPen h (tiltZ N h τ) m 0 G x = pointMass h z x) ∧
      ∀ n < N, ∀ j : ZMod N, tiltZ N h τ ^ n * G (z + ((n : ZMod N), j)) =
        (((h * N)⁻¹ : ℝ) : ℂ) * ∑ q : ZMod N, (ZMod.stdAddChar (q * j) : ℂ) *
          ((axialCol N h τ (rootCosh h m q) n : ℝ) : ℂ) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  set ζ := tiltZ N h τ with hζdef
  have hζ : ζ ≠ 0 := Complex.exp_ne_zero _
  set F : ZMod N → ℤ → ℝ := fun q n => axialCol N h τ (rootCosh h m q) n with hF
  set r : ℂ := (((h * N)⁻¹ : ℝ) : ℂ) with hr
  set G : Site N → ℂ := fun x => ζ⁻¹ ^ (x - z).1.val *
    (r * ∑ q : ZMod N, (ZMod.stdAddChar (q * (x - z).2) : ℂ) * (F q (x - z).1.val : ℂ)) with hG
  refine ⟨G, fun x => ?_, fun n hn j => ?_⟩
  swap
  · have e : z + ((n : ZMod N), j) - z = ((n : ZMod N), j) := add_sub_cancel_left _ _
    simp only [hG, e, ZMod.val_natCast_of_lt hn]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ, one_pow, one_mul]
  have spec := fun q : ZMod N =>
    axialCol_spec (N := N) hh hτ (column_root_ge hh hh' hm' q)
  obtain ⟨a, b, hab⟩ : ∃ a b : ZMod N, x - z = (a, b) := ⟨_, _, rfl⟩
  have hζN : ζ ^ N = -(Real.exp (-(τ * (h * N))) : ℂ) := by
    have e : (N : ℂ) * (((-(τ * h) : ℝ) : ℂ) + ((Real.pi / N : ℝ) : ℂ) * Complex.I) =
        ((-(τ * (h * N)) : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
      have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      push_cast
      field_simp
    rw [hζdef, tiltZ, ← Complex.exp_natCast_mul, e, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.ofReal_exp]
    ring
  have hζN' : ζ⁻¹ ^ N = -(Real.exp (τ * (h * N)) : ℂ) := by
    rw [inv_pow, hζN, inv_neg, ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg]
  have ee : (Real.exp (τ * (h * N)) : ℂ) * Real.exp (-(τ * (h * N))) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have up : ∀ q, ζ * (ζ⁻¹ ^ (a + 1).val * (F q (a + 1).val : ℂ)) =
      ζ⁻¹ ^ a.val * (F q (a.val + 1) : ℂ) := by
    intro q
    rcases lt_or_ge (a.val + 1) N with hlt | hge
    · have e : (a + 1).val = a.val + 1 := by
        have : a + 1 = ((a.val + 1 : ℕ) : ZMod N) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [this, ZMod.val_natCast_of_lt hlt]
      rw [e, pow_succ, Nat.cast_add, Nat.cast_one]
      linear_combination (ζ⁻¹ ^ a.val * (F q (a.val + 1) : ℂ)) * mul_inv_cancel₀ hζ
    · have hav : a.val + 1 = N := le_antisymm (ZMod.val_lt a) hge
      have e : (a + 1).val = 0 := by
        have : a + 1 = 0 := by
          rw [← ZMod.natCast_zmod_val a, ← Nat.cast_one, ← Nat.cast_add, hav, ZMod.natCast_self]
        rw [this, ZMod.val_zero]
      have e2 : (a.val : ℤ) + 1 = N := by exact_mod_cast hav
      have p : ζ⁻¹ ^ N = ζ⁻¹ ^ a.val * ζ⁻¹ := by rw [← pow_succ, hav]
      have p' : ζ⁻¹ ^ a.val = ζ⁻¹ ^ N * ζ := by
        rw [p, mul_assoc, inv_mul_cancel₀ hζ, mul_one]
      have e3 : F q N = -Real.exp (-(τ * (h * N))) * F q 0 := (spec q).2.1
      rw [e, e2, e3, p', hζN', pow_zero, one_mul, Nat.cast_zero, Complex.ofReal_mul,
        Complex.ofReal_neg]
      linear_combination -(ζ * (F q 0 : ℂ)) * ee
  have down : ∀ q, ζ⁻¹ * (ζ⁻¹ ^ (a - 1).val * (F q (a - 1).val : ℂ)) =
      ζ⁻¹ ^ a.val * ((F q (a.val - 1) : ℂ) - if a = 0 then (h : ℂ) else 0) := by
    intro q
    rcases eq_or_ne a 0 with ha | ha
    · have h1N : 1 ≤ N := NeZero.pos N
      have e : (a - 1).val = N - 1 := by
        have : a - 1 = ((N - 1 : ℕ) : ZMod N) := by
          rw [ha, Nat.cast_sub h1N, ZMod.natCast_self, Nat.cast_one]
        rw [this, ZMod.val_natCast_of_lt (Nat.sub_lt h1N one_pos)]
      have p : ζ⁻¹ ^ N = ζ⁻¹ * ζ⁻¹ ^ (N - 1) := by rw [← pow_succ', Nat.sub_add_cancel h1N]
      have hrec : F q (0 + 1) + F q (0 - 1) = 2 * rootCosh h m q * F q 0 := (spec q).1 0
      have hjump : 2 * rootCosh h m q * F q 0 - F q 1 +
          Real.exp (τ * (h * N)) * F q (N - 1) = h := (spec q).2.2.1
      rw [zero_add, zero_sub] at hrec
      have key : F q (-1) - h = -(Real.exp (τ * (h * N)) * F q (N - 1)) := by linarith
      have key' : (F q (-1) : ℂ) - h = -((Real.exp (τ * (h * N)) : ℂ) * (F q (N - 1) : ℂ)) := by
        exact_mod_cast key
      rw [ite_eq_left ha, e, Nat.cast_sub h1N, Nat.cast_one, ← mul_assoc, ← p, hζN', ha,
        ZMod.val_zero, pow_zero, one_mul, Nat.cast_zero, zero_sub, key']
      ring
    · have hpos : 1 ≤ a.val :=
        Nat.pos_of_ne_zero fun h0 => ha ((ZMod.val_eq_zero a).mp h0)
      have e : (a - 1).val = a.val - 1 := by
        have : a - 1 = ((a.val - 1 : ℕ) : ZMod N) := by
          rw [Nat.cast_sub hpos, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [this, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a))]
      have p : ζ⁻¹ ^ a.val = ζ⁻¹ * ζ⁻¹ ^ (a.val - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      rw [ite_eq_right ha, sub_zero, e, p, Nat.cast_sub hpos, Nat.cast_one, mul_assoc]
  have ex1 : x + (1, 0) - z = (a + 1, b) := by
    rw [add_sub_right_comm, hab, Prod.mk_add_mk, add_zero]
  have ex2 : x - (1, 0) - z = (a - 1, b) := by
    rw [sub_right_comm, hab, Prod.mk_sub_mk, sub_zero]
  have ex3 : x + (0, 1) - z = (a, b + 1) := by
    rw [add_sub_right_comm, hab, Prod.mk_add_mk, add_zero]
  have ex4 : x - (0, 1) - z = (a, b - 1) := by
    rw [sub_right_comm, hab, Prod.mk_sub_mk, sub_zero]
  have Gx : G x = ζ⁻¹ ^ a.val *
      (r * ∑ q : ZMod N, (ZMod.stdAddChar (q * b) : ℂ) * (F q a.val : ℂ)) := by
    simp only [hG, hab]
  have G1 : ζ * G (x + (1, 0)) = ζ⁻¹ ^ a.val *
      (r * ∑ q : ZMod N, (ZMod.stdAddChar (q * b) : ℂ) * (F q (a.val + 1) : ℂ)) := by
    simp only [hG, ex1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    linear_combination (r * (ZMod.stdAddChar (q * b) : ℂ)) * up q
  have G2 : ζ⁻¹ * G (x - (1, 0)) = ζ⁻¹ ^ a.val *
      (r * ∑ q : ZMod N, (ZMod.stdAddChar (q * b) : ℂ) *
        ((F q (a.val - 1) : ℂ) - if a = 0 then (h : ℂ) else 0)) := by
    simp only [hG, ex2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    linear_combination (r * (ZMod.stdAddChar (q * b) : ℂ)) * down q
  have G3 : G (x + (0, 1)) = ζ⁻¹ ^ a.val *
      (r * ∑ q : ZMod N, (ZMod.stdAddChar (q * b) : ℂ) * ZMod.stdAddChar q *
        (F q a.val : ℂ)) := by
    simp only [hG, ex3, mul_add, mul_one, AddChar.map_add_eq_mul]
  have G4 : G (x - (0, 1)) = ζ⁻¹ ^ a.val *
      (r * ∑ q : ZMod N, (ZMod.stdAddChar (q * b) : ℂ) * ZMod.stdAddChar (-q) *
        (F q a.val : ℂ)) := by
    simp only [hG, ex4, mul_sub, mul_one]
    simp only [sub_eq_add_neg, AddChar.map_add_eq_mul]
  have key : 4 * G x - ζ * G (x + (1, 0)) - ζ⁻¹ * G (x - (1, 0)) - G (x + (0, 1)) -
      G (x - (0, 1)) - (h : ℂ) ^ 2 * ((m : ℂ) * G x) = ζ⁻¹ ^ a.val *
        (r * ∑ q : ZMod N, (ZMod.stdAddChar (q * b) : ℂ) * if a = 0 then (h : ℂ) else 0) := by
    rw [G1, G2, G3, G4, Gx]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hrec : F q (a.val + 1) + F q (a.val - 1) = 2 * rootCosh h m q * F q a.val :=
      (spec q).1 a.val
    have hrec' : (F q (a.val + 1) : ℂ) + (F q (a.val - 1) : ℂ) =
        2 * (rootCosh h m q : ℂ) * (F q a.val : ℂ) := by exact_mod_cast hrec
    have hchar := column_char h m q
    push_cast at hchar
    linear_combination (-(ζ⁻¹ ^ a.val * r * (ZMod.stdAddChar (q * b) : ℂ))) * hrec' +
      (-(ζ⁻¹ ^ a.val * r * (ZMod.stdAddChar (q * b) : ℂ) * (F q a.val : ℂ))) * hchar
  have hm0 : (((m + (0 : Site N → ℝ) x : ℝ)) : ℂ) = m := by simp
  have e2 : (m : ℂ) * G x = ((h : ℂ) ^ 2)⁻¹ * ((h : ℂ) ^ 2 * ((m : ℂ) * G x)) := by
    rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hh0)]
  have hsum : ∑ q : ZMod N, (ZMod.stdAddChar (q * b) : ℂ) = if b = 0 then (N : ℂ) else 0 := by
    rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar N), ZMod.card]
    split_ifs <;> simp
  have hxz : x = z ↔ a = 0 ∧ b = 0 := by rw [← sub_eq_zero, hab, Prod.mk_eq_zero]
  unfold annPen annLap pointMass
  rw [hm0, e2, ← mul_sub, key, ← Finset.sum_mul, hsum]
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      rw [ite_eq_left (hxz.mpr ⟨ha, hb⟩), ite_eq_left hb, ite_eq_left ha, ha, ZMod.val_zero,
        pow_zero, one_mul, hr]
      push_cast
      field_simp
    · rw [ite_eq_right (fun h0 => hb (hxz.mp h0).2), ite_eq_right hb]
      simp
  · rw [ite_eq_right (fun h0 => ha (hxz.mp h0).1), ite_eq_right ha]
    simp

/-- The equation with one source has one solution: the symbol of `L_τ - m` has no zero
(§21.2 [sub:propagate-2]). -/
private lemma column_unique {h m τ : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (hN : 1 ≤ h * N)
    (hm : 1 / 3 ≤ m) (hm' : m ≤ 3) (hτ : τ = 1 ∨ τ = -1) {g g' : Site N → ℂ}
    (hg : ∀ x, annPen h (tiltZ N h τ) m 0 g x = annPen h (tiltZ N h τ) m 0 g' x) : g = g' := by
  obtain ⟨A, hA, HA⟩ := countWeight_tilt
  have hpos : ∀ k : Site N, 0 < tiltW h τ m k := by
    intro k
    have h1 : 0 < tiltW h 1 m k := by
      refine lt_of_lt_of_le (inv_pos.mpr (mul_pos hA ?_)) ((HA N h m hh hh' hN hm hm').lower k)
      linarith
    rcases hτ with rfl | rfl
    · exact h1
    · rwa [(tilt_basic (m := m) hh hh' hN).1]
  set d : Site N → ℂ := fun x => g x - g' x with hd
  have hlap : annLap h (tiltZ N h τ) d = fun x => (m : ℂ) * d x := by
    funext x
    have := hg x
    simp only [annPen, Pi.zero_apply, add_zero] at this
    simp only [annLap, hd] at this ⊢
    linear_combination this
  have h0 : ∀ k, gridHat d k = 0 := by
    intro k
    have h1 := annLap_hat h (tiltZ N h τ) d k
    rw [hlap] at h1
    have h2 : gridHat (fun x => (m : ℂ) * d x) k = m * gridHat d k := by
      unfold gridHat
      rw [mul_left_comm (m : ℂ), Finset.mul_sum Finset.univ _ (m : ℂ)]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h2] at h1
    have h3 : (annSym h (tiltZ N h τ) k - m) * gridHat d k = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h3).resolve_left (norm_pos_iff.mp (hpos k))
  funext x
  have := gridHat_inversion d x
  simp only [h0, zero_mul, Finset.sum_const_zero] at this
  exact sub_eq_zero.mp this.symm

/-- (21.13) [eq:W35]: the difference of the two free columns with one source on the whole square,
for a side of either parity. -/
theorem free_column {h m : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2) (hN : 1 ≤ h * N) (hm : 1 / 3 ≤ m)
    (hm' : m ≤ 3) (z : Site N) {g : ℝ → Site N → ℂ}
    (hg : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ x, annPen h (tiltZ N h τ) m 0 (g τ) x = pointMass h z x)
    {n : ℕ} (hn : n < N) (j : ZMod N) :
    tiltZ N h 1 ^ n * g 1 (z + ((n : ZMod N), j)) -
        tiltZ N h (-1) ^ n * g (-1) (z + ((n : ZMod N), j)) =
      (((h * N)⁻¹ : ℝ) : ℂ) * ∑ q : ZMod N, (ZMod.stdAddChar (q * j) : ℂ) *
        ((axialDiff N h (rootCosh h m q) n : ℝ) : ℂ) := by
  have hG : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → tiltZ N h τ ^ n * g τ (z + ((n : ZMod N), j)) =
      (((h * N)⁻¹ : ℝ) : ℂ) * ∑ q : ZMod N, (ZMod.stdAddChar (q * j) : ℂ) *
        ((axialCol N h τ (rootCosh h m q) n : ℝ) : ℂ) := by
    intro τ hτ
    obtain ⟨G, h1, h2⟩ := column_solve (N := N) hh hh' hm' hτ z
    rw [column_unique hh hh' hN hm hm' hτ fun x => (hg τ hτ x).trans (h1 x).symm]
    exact h2 n hn j
  rw [hG 1 (Or.inl rfl), hG (-1) (Or.inr rfl), ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← (axialCol_spec (N := N) hh (Or.inl rfl)
    (column_root_ge hh hh' hm' q)).2.2.2 n]
  push_cast
  ring

/-! ### The lower bound of the free difference -/

/-- `sinh t ≤ t + t²/2` on `[0, 1]`. -/
private lemma column_sinh_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.sinh t ≤ t + t ^ 2 / 2 := by
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := t) (by rwa [abs_of_nonneg h0]))).2
  have h3 := Real.add_one_le_exp (-t)
  rw [Real.sinh_eq]
  linarith

/-- `e^x ≤ 10⁻³` for `x ≤ -7`. -/
private lemma column_exp_le {x : ℝ} (hx : x ≤ -7) : Real.exp x ≤ 1 / 1000 := by
  have h1 : (1000 : ℝ) ≤ Real.exp 7 := by
    have e : Real.exp 7 = Real.exp 1 ^ 7 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [e]
    calc (1000 : ℝ) ≤ 2.7 ^ 7 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 7
  refine (Real.exp_le_exp.mpr hx).trans ?_
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h1

/-- For an imaginary root, `cosh(λh) ≤ 1`, the ratio `sinh(λs)/sinh(λh)` is at least `9s/(10h)`
on the box (§21.5 [sub:propagate-5]). -/
private lemma column_U_low {h c : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 64)
    (hc : 1 - 3 / 2 * h ^ 2 ≤ c) (hc1 : c ≤ 1) {n : ℕ} (hn : h * n < 5 / 32) :
    9 / 10 * (n : ℝ) ≤ (U ℝ ((n : ℤ) - 1)).eval c := by
  rcases hc1.lt_or_eq with hlt | rfl
  swap
  · rw [U_eval_one]
    push_cast
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hh2 : h ^ 2 ≤ (1 / 64) ^ 2 := pow_le_pow_left₀ hh.le hh' 2
  have hcm : -1 ≤ c := by linarith
  set θ := Real.arccos c with hθ
  have hcos : Real.cos θ = c := Real.cos_arccos hcm hlt.le
  have hθ0 : 0 < θ := Real.arccos_pos.mpr hlt
  have hθh : θ ≤ 11 / 4 * h := by
    have h1 := Real.cos_le_one_sub_mul_cos_sq (x := θ)
      (by rw [abs_of_pos hθ0]; exact Real.arccos_le_pi c)
    rw [hcos, div_mul_eq_mul_div] at h1
    have h2 : 2 * θ ^ 2 / Real.pi ^ 2 ≤ 3 / 2 * h ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : Real.pi ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    refine (pow_le_pow_iff_left₀ hθ0.le (by positivity) two_ne_zero).mp ?_
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg h)]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  have hnθ : 0 < n * θ := mul_pos (Nat.cast_pos.mpr hn0) hθ0
  have hnθ' : n * θ ≤ 55 / 128 := by
    have := mul_le_mul_of_nonneg_left hθh (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have h5 : 9 / 10 * (n * θ) ≤ Real.sin (n * θ) := by
    have h6 : (n * θ) ^ 2 ≤ (55 / 128) ^ 2 := pow_le_pow_left₀ hnθ.le hnθ' 2
    nlinarith [mul_le_mul_of_nonneg_left h6 hnθ.le, Real.sin_gt_sub_cube hnθ]
  have hU := U_real_cos θ ((n : ℤ) - 1)
  rw [hcos, show ((((n : ℤ) - 1 : ℤ)) : ℝ) + 1 = n by push_cast; ring] at hU
  have hs0 : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_gt_three])
  refine le_of_mul_le_mul_right ?_ hs0
  rw [hU]
  have h7 := mul_le_mul_of_nonneg_left (Real.sin_le hθ0.le)
    (show (0 : ℝ) ≤ 9 / 10 * n by positivity)
  linarith

omit [NeZero N] in
/-- The difference for an imaginary root is at least a fixed multiple of `s = nh`
(§21.5 [sub:propagate-5]). -/
private lemma column_diff_low {h c : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 64)
    (hc : 1 - 3 / 2 * h ^ 2 ≤ c) (hc1 : c ≤ 1) {n : ℕ} (hn : h * n < 5 / 32)
    (hR : 8 ≤ h * N) : 891 / 1000 * (h * n) ≤ axialDiff N h c n := by
  have hh2 : h ^ 2 ≤ (1 / 64) ^ 2 := pow_le_pow_left₀ hh.le hh' 2
  have hcm : -1 ≤ c := by linarith
  have hU := column_U_low hh hh' hc hc1 hn
  have hT : (T ℝ N).eval c ≤ 1 := by
    rw [← Real.cos_arccos hcm hc1, T_real_cos]
    exact Real.cos_le_one _
  have hD : 0 < Real.cosh (h * N) + (T ℝ N).eval c := by
    have := Real.one_lt_cosh.mpr (show h * (N : ℝ) ≠ 0 by linarith)
    linarith [column_cheb_ge hcm N]
  have hS : 99 / 100 * (Real.cosh (h * N) + 1) ≤ Real.sinh (h * N) := by
    have h1 : Real.exp (-(h * N)) ≤ 1 / 1000 := column_exp_le (by linarith)
    have h2 : Real.exp (h * N) * Real.exp (-(h * N)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 : 1000 ≤ Real.exp (h * N) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (h * N)).le]
    rw [Real.cosh_eq, Real.sinh_eq]
    linarith
  have hU0 : 0 ≤ (U ℝ ((n : ℤ) - 1)).eval c := le_trans (by positivity) hU
  unfold axialDiff
  rw [le_div_iff₀ hD]
  calc 891 / 1000 * (h * n) * (Real.cosh (h * N) + (T ℝ N).eval c)
      ≤ 891 / 1000 * (h * n) * (Real.cosh (h * N) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = h * (9 / 10 * n) * (99 / 100 * (Real.cosh (h * N) + 1)) := by ring
    _ ≤ h * (U ℝ ((n : ℤ) - 1)).eval c * Real.sinh (h * N) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hU hh.le) hS ?_ (mul_nonneg hh.le hU0)
        exact mul_nonneg (by norm_num) (by linarith [Real.cosh_pos (h * N)])

omit [NeZero N] in
/-- For a real root, `cosh(λh) = cosh μ`, the difference is nonnegative, and for `μ > 2h` it is at
most `e^{R - (N - n)μ}/4` (§21.5 [sub:propagate-5]). -/
private lemma column_diff_high {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ) (n : ℕ) (hN : 0 < h * N) :
    0 ≤ axialDiff N h (Real.cosh μ) n ∧
      (2 * h < μ → axialDiff N h (Real.cosh μ) n ≤ Real.exp (h * N - ((N : ℝ) - n) * μ) / 4) := by
  have hs : 0 < Real.sinh μ := Real.sinh_pos_iff.mpr hμ
  have hU : (U ℝ ((n : ℤ) - 1)).eval (Real.cosh μ) = Real.sinh (n * μ) / Real.sinh μ := by
    rw [eq_div_iff hs.ne', U_real_cosh]
    congr 1
    push_cast
    ring
  have hT : (T ℝ N).eval (Real.cosh μ) = Real.cosh (N * μ) := by
    rw [T_real_cosh, Int.cast_natCast]
  have hn0 : 0 ≤ Real.sinh (n * μ) := Real.sinh_nonneg_iff.mpr (by positivity)
  have hS : 0 ≤ Real.sinh (h * N) := Real.sinh_nonneg_iff.mpr hN.le
  have hD : 0 < Real.cosh (h * N) + Real.cosh (N * μ) :=
    add_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have e : axialDiff N h (Real.cosh μ) n = h / Real.sinh μ * Real.sinh (n * μ) *
      (Real.sinh (h * N) / (Real.cosh (h * N) + Real.cosh (N * μ))) := by
    rw [axialDiff, hU, hT]
    ring
  rw [e]
  have h0 : 0 ≤ h / Real.sinh μ := div_nonneg hh.le hs.le
  refine ⟨mul_nonneg (mul_nonneg h0 hn0) (div_nonneg hS hD.le), fun h2 => ?_⟩
  have h3 : h / Real.sinh μ ≤ 1 / 2 := by
    rw [div_le_iff₀ hs]
    linarith [Real.self_le_sinh_iff.mpr hμ.le]
  have h4 : Real.sinh (n * μ) ≤ Real.exp (n * μ) / 2 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-(n * μ))]
  have h5 : Real.sinh (h * N) / (Real.cosh (h * N) + Real.cosh (N * μ)) ≤
      Real.exp (h * N - N * μ) := by
    rw [div_le_iff₀ hD]
    have h6 : Real.sinh (h * N) ≤ Real.exp (h * N) / 2 := by
      rw [Real.sinh_eq]
      linarith [Real.exp_pos (-(h * N))]
    have h7 : Real.exp (N * μ) / 2 ≤ Real.cosh (h * N) + Real.cosh (N * μ) := by
      rw [Real.cosh_eq (N * μ)]
      linarith [Real.cosh_pos (h * N), Real.exp_pos (-(N * μ))]
    calc Real.sinh (h * N) ≤ Real.exp (h * N) / 2 := h6
      _ = Real.exp (h * N - N * μ) * (Real.exp (N * μ) / 2) := by
          rw [← mul_div_assoc, ← Real.exp_add, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le
  refine (mul_le_mul (mul_le_mul h3 h4 hn0 (by norm_num)) h5 (div_nonneg hS hD.le)
    (by positivity)).trans (le_of_eq ?_)
  rw [show h * N - ((N : ℝ) - n) * μ = n * μ + (h * N - N * μ) by ring, Real.exp_add]
  ring

/-- `cosh(λh)` at the representative of least absolute value of the transverse frequency. -/
private lemma column_root_eq (h m : ℝ) (q : ZMod N) :
    rootCosh h m q = 1 + 2 * Real.sin (Real.pi * q.valMinAbs / N) ^ 2 - m * h ^ 2 / 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have : Real.sin (Real.pi * q.valMinAbs / N) ^ 2 = Real.sin (Real.pi * q.val / N) ^ 2 := by
    rw [ZMod.valMinAbs_def_pos]
    split_ifs
    · rw [Int.cast_natCast]
    · push_cast
      rw [show Real.pi * ((q.val : ℝ) - N) / N = Real.pi * q.val / N - Real.pi by field_simp,
        Real.sin_sub_pi, neg_sq]
  rw [rootCosh, this]

/-- The half angle of the representative of least absolute value is at most `π/2`. -/
private lemma column_angle (q : ZMod N) : |Real.pi * q.valMinAbs / N| ≤ Real.pi / 2 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h1 : |q.valMinAbs| * 2 ≤ (N : ℤ) := by
    obtain ⟨a, b⟩ := ZMod.valMinAbs_mem_Ioc q
    rcases abs_cases q.valMinAbs with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  have h2 : |(q.valMinAbs : ℝ)| * 2 ≤ N := by exact_mod_cast h1
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, Nat.abs_cast, div_le_div_iff₀ hN0 two_pos]
  nlinarith [Real.pi_pos]

/-- Roots that are imaginary or have `λ ≤ 2` have a half angle of at most `12h/5`
(§21.5 [sub:propagate-5]). -/
private lemma column_small_angle {h m θ c : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 64) (hm' : m ≤ 3)
    (hθ : |θ| ≤ Real.pi / 2) (hc : c = 1 + 2 * Real.sin θ ^ 2 - m * h ^ 2 / 2)
    (hnt : c ≤ Real.cosh (2 * h)) : |θ| ≤ 12 / 5 * h := by
  have hh2 : h ^ 2 ≤ (1 / 64) ^ 2 := pow_le_pow_left₀ hh.le hh' 2
  have hmh : m * h ^ 2 ≤ 3 * h ^ 2 := mul_le_mul_of_nonneg_right hm' (sq_nonneg _)
  have h1 : Real.cosh (2 * h) ≤ 1 + 3 * h ^ 2 := by
    refine (Real.cosh_le_exp_half_sq _).trans ?_
    have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := (2 * h) ^ 2 / 2)
      (by rw [abs_of_nonneg (by positivity)]; nlinarith))).2
    nlinarith [mul_le_mul_of_nonneg_left hh2 (sq_nonneg h)]
  have h3 : Real.sin θ ^ 2 ≤ (3 / 2 * h) ^ 2 := by
    have e : (3 / 2 * h) ^ 2 = 9 / 4 * h ^ 2 := by ring
    linarith
  have h4 : |Real.sin θ| ≤ 3 / 2 * h := abs_le_of_sq_le_sq h3 (by positivity)
  have h6 := (Real.mul_abs_le_abs_sin hθ).trans h4
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h6
  have h7 := mul_le_mul_of_nonneg_left Real.pi_lt_d2.le (show 0 ≤ 3 / 2 * h by positivity)
  linarith

/-- A transverse frequency `y = |q₂h/2π|` above `h` gives a real root with `μ = λh ≥ 5y/2`
(§21.5 [sub:propagate-5]). -/
private lemma column_far_root {h m θ μ y : ℝ} (hh : 0 < h) (hm' : m ≤ 3)
    (hθ : |θ| ≤ Real.pi / 2) (hθy : |θ| = Real.pi * y) (hyh : h < y) (hy2 : y ≤ 1 / 2)
    (hc : Real.cosh μ = 1 + 2 * Real.sin θ ^ 2 - m * h ^ 2 / 2) (hμ : 0 < μ) :
    5 / 2 * y ≤ μ := by
  have hy0 : 0 < y := hh.trans hyh
  by_contra hlt
  have h5 : Real.sinh (μ / 2) ≤ Real.sinh (5 / 4 * y) :=
    Real.sinh_le_sinh.mpr (by linarith [not_le.mp hlt])
  have h6 := column_sinh_le (t := 5 / 4 * y) (by positivity) (by linarith)
  have h9 : Real.sinh (μ / 2) ≤ 105 / 64 * y := by
    have h13 := mul_le_mul_of_nonneg_left hy2 hy0.le
    have e : (5 / 4 * y) ^ 2 = 25 / 16 * (y * y) := by ring
    linarith
  have h10 : Real.sinh (μ / 2) ^ 2 ≤ (105 / 64 * y) ^ 2 :=
    pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (by linarith)) h9 2
  have h7 : Real.sinh (μ / 2) ^ 2 = Real.sin θ ^ 2 - m * h ^ 2 / 4 := by
    have e : Real.cosh μ = 1 + 2 * Real.sinh (μ / 2) ^ 2 := by
      have := Real.cosh_two_mul (μ / 2)
      rw [Real.cosh_sq, show 2 * (μ / 2) = μ by ring] at this
      linarith
    linarith
  have h8 : (2 * y) ^ 2 ≤ Real.sin θ ^ 2 := by
    rw [← sq_abs (Real.sin θ)]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have := Real.mul_abs_le_abs_sin hθ
    have e : 2 / Real.pi * |θ| = 2 * y := by
      rw [hθy]
      field_simp
    linarith
  have h11 : h ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hh.le hyh.le 2
  have h12 : 0 < y ^ 2 := pow_pos hy0 2
  have h14 : m * h ^ 2 ≤ 3 * y ^ 2 := mul_le_mul hm' h11 (sq_nonneg _) (by norm_num)
  have e1 : (105 / 64 * y) ^ 2 = 11025 / 4096 * y ^ 2 := by ring
  have e2 : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
  linarith

/-- One transverse frequency at one site of the box: the modes with `|q₂| ≤ 1/2` are bounded below,
the real roots `λ > 2` are exponentially small, and the other modes are nonnegative
(§21.5 [sub:propagate-5]). -/
private lemma column_mode {h m : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 64) (hR : 8 ≤ h * N)
    (hm : 1 / 3 ≤ m) (hm' : m ≤ 3) {n : ℕ} (hn : 3 / 32 < h * n) (hn' : h * n < 5 / 32) {b : ℤ}
    (hb : |h * b| < 1 / 32) (q : ZMod N) :
    (if |(q.valMinAbs : ℝ)| ≤ h * N / (4 * Real.pi) then (2 / 25 : ℝ) else 0) -
        (if |(q.valMinAbs : ℝ)| ≤ h * N then Real.exp (-(h * N) + 5 / 16) / 4 else 0) -
        Real.exp (-(9 / 10 * (h * N))) / 4 * Real.exp (-(|(q.valMinAbs : ℝ)| / 2)) ≤
      Real.cos (2 * Real.pi * q.valMinAbs * b / N) * axialDiff N h (rootCosh h m q) n := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hπ := Real.pi_pos
  have hθc := column_root_eq h m q
  have hhalf := column_angle q
  have harg : 2 * Real.pi * q.valMinAbs * b / N = 2 * (Real.pi * q.valMinAbs / N) * b := by ring
  have habs : |Real.pi * q.valMinAbs / N| = Real.pi * |(q.valMinAbs : ℝ)| / N := by
    rw [abs_div, abs_mul, abs_of_pos hπ, Nat.abs_cast]
  have hh2 : h ^ 2 ≤ (1 / 64) ^ 2 := pow_le_pow_left₀ hh.le hh' 2
  have hmh : m * h ^ 2 ≤ 3 * h ^ 2 := mul_le_mul_of_nonneg_right hm' (sq_nonneg _)
  have hmh' : 1 / 3 * h ^ 2 ≤ m * h ^ 2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  set θ := Real.pi * q.valMinAbs / N with hθ
  set c := rootCosh h m q with hcdef
  have hclow : 1 - 3 / 2 * h ^ 2 ≤ c := by nlinarith [sq_nonneg (Real.sin θ)]
  have hmain : |(q.valMinAbs : ℝ)| ≤ h * N / (4 * Real.pi) → |θ| ≤ h / 4 ∧ c ≤ 1 := by
    intro hM
    have h1 : |θ| ≤ h / 4 := by
      rw [habs, div_le_iff₀ hN0]
      have := mul_le_mul_of_nonneg_left hM hπ.le
      have e : Real.pi * (h * N / (4 * Real.pi)) = h / 4 * N := by field_simp
      linarith
    have h2 : Real.sin θ ^ 2 ≤ (h / 4) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans h1) 2
    exact ⟨h1, by nlinarith⟩
  have ha0 : 0 ≤ axialDiff N h c n := by
    rcases le_or_gt c 1 with h1 | h1
    · exact le_trans (by positivity) (column_diff_low hh hh' hclow h1 hn' hR)
    · rw [← Real.cosh_arcosh h1.le]
      exact (column_diff_high hh (Real.arcosh_pos h1) n (by linarith)).1
  have hZ : 0 ≤ Real.exp (-(9 / 10 * (h * N))) / 4 *
      Real.exp (-(|(q.valMinAbs : ℝ)| / 2)) := by positivity
  have hY : (0 : ℝ) ≤ if |(q.valMinAbs : ℝ)| ≤ h * N then
      Real.exp (-(h * N) + 5 / 16) / 4 else 0 := by split_ifs <;> positivity
  rcases le_or_gt c (Real.cosh (2 * h)) with hnt | ht
  · have hθb : |θ| ≤ 12 / 5 * h := column_small_angle hh hh' hm' hhalf hθc hnt
    have hx : |2 * θ * b| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_two]
      have h2 := mul_le_mul_of_nonneg_right hθb (abs_nonneg (b : ℝ))
      rw [abs_mul, abs_of_pos hh] at hb
      nlinarith
    have hcos : 0 ≤ Real.cos (2 * Real.pi * q.valMinAbs * b / N) := by
      rw [harg]
      have h1 := abs_le.mp hx
      have h2 := Real.pi_gt_three
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [h1.1], by linarith [h1.2]⟩
    by_cases hM : |(q.valMinAbs : ℝ)| ≤ h * N / (4 * Real.pi)
    swap
    · rw [ite_eq_right hM]
      linarith [mul_nonneg hcos ha0]
    obtain ⟨hθm, hc1⟩ := hmain hM
    rw [ite_eq_left hM]
    have hlow := column_diff_low hh hh' hclow hc1 hn' hR
    have hcos' : 999 / 1000 ≤ Real.cos (2 * Real.pi * q.valMinAbs * b / N) := by
      rw [harg]
      have h1 : |2 * θ * b| ≤ 1 / 64 := by
        rw [abs_mul, abs_mul, abs_two]
        have h2 := mul_le_mul_of_nonneg_right hθm (abs_nonneg (b : ℝ))
        rw [abs_mul, abs_of_pos hh] at hb
        nlinarith
      have h3 := Real.one_sub_sq_div_two_le_cos (x := 2 * θ * b)
      have h4 : (2 * θ * b) ^ 2 ≤ (1 / 64) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      linarith
    have := mul_le_mul hcos' hlow (by positivity) hcos
    linarith
  · have h1 : 1 < c := (Real.one_lt_cosh.mpr (by positivity)).trans ht
    have hμ := Real.arcosh_pos h1
    have hcμ := Real.cosh_arcosh h1.le
    set μ := Real.arcosh c with hμdef
    have h2μ : 2 * h < μ := by
      rw [← hcμ, Real.cosh_lt_cosh, abs_of_pos (by positivity), abs_of_pos hμ] at ht
      exact ht
    have hnotM : ¬ |(q.valMinAbs : ℝ)| ≤ h * N / (4 * Real.pi) := fun hM => by
      linarith [(hmain hM).2]
    have hb' := (column_diff_high (N := N) hh hμ n (by linarith)).2 h2μ
    rw [hcμ] at hb'
    have hterm : -axialDiff N h c n ≤
        Real.cos (2 * Real.pi * q.valMinAbs * b / N) * axialDiff N h c n := by
      have := mul_le_mul_of_nonneg_right
        (Real.neg_one_le_cos (2 * Real.pi * q.valMinAbs * b / N)) ha0
      linarith
    have hnN : (n : ℝ) ≤ 5 / 256 * N :=
      le_of_mul_le_mul_left (show h * n ≤ h * (5 / 256 * N) by linarith) hh
    have htail : axialDiff N h c n ≤
        (if |(q.valMinAbs : ℝ)| ≤ h * N then Real.exp (-(h * N) + 5 / 16) / 4 else 0) +
          Real.exp (-(9 / 10 * (h * N))) / 4 * Real.exp (-(|(q.valMinAbs : ℝ)| / 2)) := by
      refine hb'.trans ?_
      split_ifs with hS
      · refine le_add_of_le_of_nonneg ?_ hZ
        refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by norm_num)
        have := mul_le_mul_of_nonneg_left h2μ.le
          (show 0 ≤ (N : ℝ) - n by linarith)
        linarith
      · rw [zero_add, div_mul_eq_mul_div, ← Real.exp_add]
        refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by norm_num)
        set y := |(q.valMinAbs : ℝ)| / N with hy
        have hyh : h < y := by
          rw [hy, lt_div_iff₀ hN0]
          exact not_le.mp hS
        have hy0 : 0 < y := hh.trans hyh
        have hy2 : y ≤ 1 / 2 := by
          have h13 := hhalf
          rw [habs, mul_div_assoc, ← hy] at h13
          exact le_of_mul_le_mul_left (show Real.pi * y ≤ Real.pi * (1 / 2) by linarith) hπ
        have hθy : |θ| = Real.pi * y := by rw [habs, mul_div_assoc]
        have hμy : 5 / 2 * y ≤ μ :=
          column_far_root hh hm' hhalf hθy hyh hy2 (hcμ.trans hθc) hμ
        have h3 : 12 / 5 * |(q.valMinAbs : ℝ)| ≤ ((N : ℝ) - n) * μ := by
          have h4 : 12 / 5 * (N : ℝ) ≤ ((N : ℝ) - n) * (5 / 2) := by linarith
          have e : 12 / 5 * |(q.valMinAbs : ℝ)| = 12 / 5 * (N : ℝ) * y := by
            rw [hy]
            field_simp
          calc 12 / 5 * |(q.valMinAbs : ℝ)| = 12 / 5 * (N : ℝ) * y := e
            _ ≤ ((N : ℝ) - n) * (5 / 2) * y := mul_le_mul_of_nonneg_right h4 hy0.le
            _ = ((N : ℝ) - n) * (5 / 2 * y) := by ring
            _ ≤ ((N : ℝ) - n) * μ := mul_le_mul_of_nonneg_left hμy (by linarith)
        linarith [not_le.mp hS]
    rw [ite_eq_right hnotM]
    linarith

/-- The sum of `e^{-|v|/2}` over the representatives of least absolute value. -/
private lemma column_geom : ∑ q : ZMod N, Real.exp (-(|(q.valMinAbs : ℝ)| / 2)) ≤ 6 := by
  set r := Real.exp (-(1 / 2)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 2 / 3 := by
    rw [hr, Real.exp_neg, show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])
  have e : ∀ q : ZMod N, Real.exp (-(|(q.valMinAbs : ℝ)| / 2)) = r ^ q.valMinAbs.natAbs := by
    intro q
    rw [hr, ← Real.exp_natCast_mul, Nat.cast_natAbs, Int.cast_abs]
    congr 1
    ring
  have geo : ∀ n : ℕ, ∑ i ∈ Finset.range n, r ^ i ≤ 3 := by
    intro n
    have h1 := geom_sum_mul_neg r n
    have h2 : (∑ i ∈ Finset.range n, r ^ i) * (1 / 3) ≤
        (∑ i ∈ Finset.range n, r ^ i) * (1 - r) :=
      mul_le_mul_of_nonneg_left (by linarith) (Finset.sum_nonneg fun i _ => pow_nonneg hr0 i)
    linarith [pow_nonneg hr0 n]
  have half : ∀ s : Finset (ZMod N), Set.InjOn (fun q : ZMod N => q.valMinAbs.natAbs) s →
      ∑ q ∈ s, r ^ q.valMinAbs.natAbs ≤ 3 := by
    intro s hs
    rw [← Finset.sum_image (f := fun i => r ^ i) hs]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (N + 1)) ?_
      fun i _ _ => pow_nonneg hr0 i) (geo _)
    intro i hi
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range]
    obtain ⟨h1, h2⟩ := ZMod.valMinAbs_mem_Ioc q
    omega
  simp only [e]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : ZMod N => 0 ≤ q.valMinAbs)]
  have h1 := half (Finset.univ.filter fun q => 0 ≤ q.valMinAbs) (by
    intro a ha b hb hab
    refine ZMod.injective_valMinAbs ?_
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    simp only at hab
    omega)
  have h2 := half (Finset.univ.filter fun q => ¬ 0 ≤ q.valMinAbs) (by
    intro a ha b hb hab
    refine ZMod.injective_valMinAbs ?_
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    simp only at hab
    omega)
  linarith

/-- The sum over the transverse frequencies, divided by `R`, is bounded below at every site of the
box (§21.5 [sub:propagate-5]). -/
private lemma column_sum {h m : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 64) (hR : 8 ≤ h * N)
    (hm : 1 / 3 ≤ m) (hm' : m ≤ 3) {n : ℕ} (hn : 3 / 32 < h * n) (hn' : h * n < 5 / 32) {b : ℤ}
    (hb : |h * b| < 1 / 32) :
    1 / 500 ≤ (h * N)⁻¹ * ∑ q : ZMod N,
      Real.cos (2 * Real.pi * q.valMinAbs * b / N) * axialDiff N h (rootCosh h m q) n := by
  have hR0 : 0 < h * N := by linarith
  have hπ := Real.pi_pos
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun q (_ : q ∈ Finset.univ) =>
    column_mode hh hh' hR hm hm' hn hn' hb q
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hM : h * N / (4 * Real.pi) ≤ ((Finset.univ.filter fun q : ZMod N =>
      |(q.valMinAbs : ℝ)| ≤ h * N / (4 * Real.pi)).card : ℝ) := by
    set K := ⌊h * N / (4 * Real.pi)⌋₊ with hKdef
    have hK : (K : ℝ) ≤ h * N / (4 * Real.pi) := Nat.floor_le (by positivity)
    have hKN : ∀ i ∈ Finset.range (K + 1), ((i : ZMod N)).valMinAbs = i := by
      intro i hi
      refine ZMod.valMinAbs_natCast_of_le_half ?_
      have h1 : (i : ℝ) ≤ K := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h3 : h * N / (4 * Real.pi) ≤ h * N / 12 :=
        div_le_div_of_nonneg_left hR0.le (by norm_num) (by linarith [Real.pi_gt_three])
      have h4 : h * N ≤ 1 / 64 * N := mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg _)
      have h2 : (i : ℝ) * 2 ≤ N := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have h5 : i * 2 ≤ N := by exact_mod_cast h2
      omega
    have hcard : K + 1 ≤ (Finset.univ.filter fun q : ZMod N =>
        |(q.valMinAbs : ℝ)| ≤ h * N / (4 * Real.pi)).card := by
      have := Finset.card_le_card_of_injOn (s := Finset.range (K + 1))
        (t := Finset.univ.filter fun q : ZMod N =>
          |(q.valMinAbs : ℝ)| ≤ h * N / (4 * Real.pi))
        (fun i : ℕ => (i : ZMod N)) (fun i hi => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hKN i hi, Int.cast_natCast, Nat.abs_cast]
          exact le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hK)
        (fun i hi j hj hij => by
          have := congrArg ZMod.valMinAbs hij
          rw [hKN i hi, hKN j hj] at this
          exact_mod_cast this)
      rwa [Finset.card_range] at this
    have h1 := Nat.lt_floor_add_one (h * N / (4 * Real.pi))
    have h2 : (K : ℝ) + 1 ≤ ((Finset.univ.filter fun q : ZMod N =>
        |(q.valMinAbs : ℝ)| ≤ h * N / (4 * Real.pi)).card : ℝ) := by exact_mod_cast hcard
    linarith
  have hS : ((Finset.univ.filter fun q : ZMod N => |(q.valMinAbs : ℝ)| ≤ h * N).card : ℝ) ≤
      2 * (h * N) + 1 := by
    set J := ⌊h * N⌋ with hJ
    have hJ0 : 0 ≤ J := Int.floor_nonneg.mpr hR0.le
    have h1 : (Finset.univ.filter fun q : ZMod N => |(q.valMinAbs : ℝ)| ≤ h * N).card ≤
        (Finset.Icc (-J) J).card := by
      refine Finset.card_le_card_of_injOn ZMod.valMinAbs (fun q hq => ?_)
        ZMod.injective_valMinAbs.injOn
      have h2 : |(q.valMinAbs : ℝ)| ≤ h * N := (Finset.mem_filter.mp hq).2
      have h3 : |q.valMinAbs| ≤ J := Int.le_floor.mpr (by rwa [Int.cast_abs])
      exact Finset.mem_Icc.mpr (abs_le.mp h3)
    rw [Int.card_Icc] at h1
    have h4 : ((Finset.univ.filter fun q : ZMod N => |(q.valMinAbs : ℝ)| ≤ h * N).card : ℤ) ≤
        2 * J + 1 := by omega
    have h5 : ((Finset.univ.filter fun q : ZMod N => |(q.valMinAbs : ℝ)| ≤ h * N).card : ℝ) ≤
        2 * (J : ℝ) + 1 := by exact_mod_cast h4
    linarith [Int.floor_le (h * N)]
  have hE1 : Real.exp (-(h * N) + 5 / 16) ≤ 1 / 1000 := column_exp_le (by linarith)
  have hE2 : Real.exp (-(9 / 10 * (h * N))) ≤ 1 / 1000 := column_exp_le (by linarith)
  have hmain : h * N / (63 / 5) ≤ h * N / (4 * Real.pi) :=
    div_le_div_of_nonneg_left hR0.le (by positivity) (by linarith [Real.pi_lt_d2])
  have hsmall := mul_le_mul hS (div_le_div_of_nonneg_right hE1 (by norm_num : (0 : ℝ) ≤ 4))
    (by positivity) (by positivity)
  have htail := mul_le_mul (div_le_div_of_nonneg_right hE2 (by norm_num : (0 : ℝ) ≤ 4))
    (column_geom (N := N)) (Finset.sum_nonneg fun q _ => (Real.exp_pos _).le) (by norm_num)
  rw [le_inv_mul_iff₀ hR0]
  linarith

/-- Membership in the box of §21.5 [sub:propagate-5]. -/
private lemma column_mem_box {h : ℝ} {z x : Site N} : x ∈ bumpBox h z ↔
    3 / 32 < h * (Packet.cen (x - z)).1 ∧ h * (Packet.cen (x - z)).1 < 5 / 32 ∧
      |h * (Packet.cen (x - z)).2| < 1 / 32 := by
  simp only [bumpBox, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The box has mass of order one. -/
private lemma column_card {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 64) (hR : 8 ≤ h * N)
    (z : Site N) : 1 / 500 ≤ h ^ 2 * ((bumpBox h z).card : ℝ) := by
  set A := Finset.Ioo ⌊3 / (32 * h)⌋ ⌈5 / (32 * h)⌉ with hA
  set B := Finset.Ioo ⌊-(1 / (32 * h))⌋ ⌈1 / (32 * h)⌉ with hB
  have h32 : 0 < 32 * h := by positivity
  have hAm : ∀ a ∈ A, 3 / 32 < h * a ∧ h * a < 5 / 32 := by
    intro a ha
    rw [hA, Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil, div_lt_iff₀ h32, lt_div_iff₀ h32] at ha
    constructor <;> linarith [ha.1, ha.2]
  have hBm : ∀ k ∈ B, |h * k| < 1 / 32 := by
    intro k hk
    rw [hB, Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil, neg_lt, lt_div_iff₀ h32,
      lt_div_iff₀ h32] at hk
    rw [abs_lt]
    constructor <;> linarith [hk.1, hk.2]
  have hsmall : ∀ a : ℤ, |h * a| < 5 / 32 → ((a : ZMod N)).valMinAbs = a := by
    intro a ha
    rw [ZMod.valMinAbs_spec]
    have h1 : |(a : ℝ)| * 2 < N := by
      rw [abs_mul, abs_of_pos hh] at ha
      exact lt_of_mul_lt_mul_left (show h * (|(a : ℝ)| * 2) < h * N by linarith) hh.le
    have h2 : |a| * 2 < (N : ℤ) := by exact_mod_cast h1
    obtain ⟨l, u⟩ : -(N : ℤ) < a * 2 ∧ a * 2 < N := abs_lt.mp (by rwa [abs_mul, abs_two])
    exact ⟨rfl, l, u.le⟩
  have hsub : (A ×ˢ B).image (fun p => z + ((p.1 : ZMod N), (p.2 : ZMod N))) ⊆ bumpBox h z := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_product] at hp
    have h1 := hAm _ hp.1
    have h2 := hBm _ hp.2
    have e1 := hsmall p.1 (by rw [abs_of_pos (by linarith [h1.1])]; exact h1.2)
    have e2 := hsmall p.2 (by linarith)
    refine column_mem_box.mpr ?_
    simp only [add_sub_cancel_left, Packet.cen, e1, e2]
    exact ⟨h1.1, h1.2, h2⟩
  have hinj : Set.InjOn (fun p : ℤ × ℤ => z + ((p.1 : ZMod N), (p.2 : ZMod N)))
      (A ×ˢ B : Finset (ℤ × ℤ)) := by
    intro p hp p' hp' he
    rw [Finset.coe_product, Set.mem_prod] at hp hp'
    have he' := add_left_cancel he
    rw [Prod.mk.injEq] at he'
    have h5 : ∀ a ∈ A, ((a : ZMod N)).valMinAbs = a := fun a ha => by
      have h1 := hAm a ha
      exact hsmall a (by rw [abs_of_pos (by linarith [h1.1])]; exact h1.2)
    have h6 : ∀ k ∈ B, ((k : ZMod N)).valMinAbs = k := fun k hk =>
      hsmall k (by linarith [hBm k hk])
    refine Prod.ext ?_ ?_
    · have := congrArg ZMod.valMinAbs he'.1
      rwa [h5 _ hp.1, h5 _ hp'.1] at this
    · have := congrArg ZMod.valMinAbs he'.2
      rwa [h6 _ hp.2, h6 _ hp'.2] at this
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_product] at hcard
  have hAc : 1 / (16 * h) - 1 ≤ (A.card : ℝ) := by
    rw [hA, Int.card_Ioo]
    have h1 := Int.self_le_toNat (⌈5 / (32 * h)⌉ - ⌊3 / (32 * h)⌋ - 1)
    have h2 : ((⌈5 / (32 * h)⌉ - ⌊3 / (32 * h)⌋ - 1 : ℤ) : ℝ) ≤
        (((⌈5 / (32 * h)⌉ - ⌊3 / (32 * h)⌋ - 1).toNat : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast only [Int.cast_sub, Int.cast_one] at h2
    have e : 5 / (32 * h) - 3 / (32 * h) = 1 / (16 * h) := by
      field_simp
      ring
    linarith [Int.le_ceil (5 / (32 * h)), Int.floor_le (3 / (32 * h))]
  have hBc : 1 / (16 * h) - 1 ≤ (B.card : ℝ) := by
    rw [hB, Int.card_Ioo]
    have h1 := Int.self_le_toNat (⌈1 / (32 * h)⌉ - ⌊-(1 / (32 * h))⌋ - 1)
    have h2 : ((⌈1 / (32 * h)⌉ - ⌊-(1 / (32 * h))⌋ - 1 : ℤ) : ℝ) ≤
        (((⌈1 / (32 * h)⌉ - ⌊-(1 / (32 * h))⌋ - 1).toNat : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast only [Int.cast_sub, Int.cast_one] at h2
    have e : 1 / (32 * h) - -(1 / (32 * h)) = 1 / (16 * h) := by
      field_simp
      ring
    linarith [Int.le_ceil (1 / (32 * h)), Int.floor_le (-(1 / (32 * h)))]
  have h0 : 0 ≤ 1 / (16 * h) - 1 := by
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    linarith
  have h1 : (1 / (16 * h) - 1) ^ 2 ≤ ((bumpBox h z).card : ℝ) := by
    rw [sq]
    exact (mul_le_mul hAc hBc h0 (Nat.cast_nonneg _)).trans (by exact_mod_cast hcard)
  have h2 : h ^ 2 * (1 / (16 * h) - 1) ^ 2 = (1 / 16 - h) ^ 2 := by
    field_simp
  have h3 : (3 / 64 : ℝ) ^ 2 ≤ (1 / 16 - h) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg h)
  linarith [show (1 / 500 : ℝ) ≤ (3 / 64) ^ 2 by norm_num]

/-- The free case of (21.12) [eq:W34]: the real part of the difference is bounded below at every
site of the box, and the box has mass of order one. -/
theorem free_lower : ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] (h m : ℝ), 0 < h → h ≤ 1 / 64 →
    8 ≤ h * N → 1 / 3 ≤ m → m ≤ 3 → ∀ (z : Site N) (g : ℝ → Site N → ℂ),
    (∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ x, annPen h (tiltZ N h τ) m 0 (g τ) x = pointMass h z x) →
      c ≤ h ^ 2 * (bumpBox h z).card ∧ ∀ x ∈ bumpBox h z, c ≤ (colDiff h z g x).re := by
  refine ⟨1 / 500, by norm_num, fun N _ h m hh hh' hR hm hm' z g hg =>
    ⟨column_card hh hh' hR z, fun x hx => ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := column_mem_box.mp hx
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (x - z).1.valMinAbs = k := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (x - z).2.valMinAbs = b := ⟨_, rfl⟩
  have c1 : (Packet.cen (x - z)).1 = k := hk
  have c2 : (Packet.cen (x - z)).2 = b := hb
  rw [c1] at h1 h2
  rw [c2] at h3
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := pos_of_mul_pos_right (lt_trans (by norm_num) h1) hh.le
    exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk0.le⟩
  have hnr : (n : ℝ) = (k : ℝ) := by exact_mod_cast hn
  rw [← hnr] at h1 h2
  have hnN : n < N := by
    have : (n : ℝ) < N := lt_of_mul_lt_mul_left (show h * n < h * N by linarith) hh.le
    exact_mod_cast this
  have ex : z + ((n : ZMod N), (x - z).2) = x := by
    have e1 : (n : ZMod N) = (x - z).1 := by
      rw [← ZMod.coe_valMinAbs (x - z).1, hk, ← hn, Int.cast_natCast]
    rw [e1, Prod.mk.eta, add_sub_cancel]
  have hcol : colDiff h z g x =
      tiltZ N h 1 ^ n * g 1 (z + ((n : ZMod N), (x - z).2)) -
        tiltZ N h (-1) ^ n * g (-1) (z + ((n : ZMod N), (x - z).2)) := by
    unfold colDiff shiftPow
    rw [c1, ← hn, zpow_natCast, zpow_natCast, ex]
  have hterm : ∀ q : ZMod N,
      ((ZMod.stdAddChar (q * (x - z).2) : ℂ) *
          ((axialDiff N h (rootCosh h m q) n : ℝ) : ℂ)).re =
        Real.cos (2 * Real.pi * q.valMinAbs * b / N) * axialDiff N h (rootCosh h m q) n := by
    intro q
    rw [Complex.re_mul_ofReal]
    congr 1
    have e : q * (x - z).2 = ((q.valMinAbs * b : ℤ) : ZMod N) := by
      rw [Int.cast_mul, ZMod.coe_valMinAbs, ← hb, ZMod.coe_valMinAbs]
    rw [e, ZMod.stdAddChar_coe, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    ring
  rw [hcol, free_column hh (by linarith) (by linarith) hm hm' z hg hnN, Complex.re_ofReal_mul,
    Complex.re_sum]
  simp only [hterm]
  exact column_sum hh hh' hR hm hm' h1 h2 h3

end AndersonEdge.Annular
