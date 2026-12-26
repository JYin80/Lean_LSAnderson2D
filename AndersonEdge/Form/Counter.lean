module

public import AndersonEdge.Form.Grid
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The logarithmic counterterm

The asymptotics (3.4) [gauge:counter] and the comparison (3.5) [gauge:offset].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- The expansion of the square of the sine to fourth order, used after (3.4) [gauge:counter]. -/
private lemma gridCounter_sin_sq (y : ℝ) : y ^ 2 - y ^ 4 / 3 ≤ Real.sin y ^ 2 := by
  have key : ∀ z : ℝ, 0 ≤ z → z ^ 2 - z ^ 4 / 3 ≤ Real.sin z ^ 2 := by
    intro z hz
    rcases le_or_gt 3 (z ^ 2) with h | h
    · nlinarith [sq_nonneg (Real.sin z), mul_le_mul_of_nonneg_right h (sq_nonneg z)]
    · have h1 : z - z ^ 3 / 6 ≤ Real.sin z := by
        rcases hz.eq_or_lt with h0 | h0
        · simp [← h0]
        · exact (Real.sin_gt_sub_cube h0).le
      have h2 : 0 ≤ z - z ^ 3 / 6 := by nlinarith
      have h3 := pow_le_pow_left₀ h2 h1 2
      nlinarith [sq_nonneg (z ^ 3)]
  rcases le_total 0 y with h | h
  · exact key y h
  · have h' := key (-y) (neg_nonneg.mpr h)
    rwa [Real.sin_neg, neg_sq, neg_sq, Even.neg_pow (by decide : Even 4)] at h'

/-- The lower bound for one coordinate of the symbol, used after (3.4) [gauge:counter]. -/
private lemma gridCounter_coord {N : ℕ} [NeZero N] (j : ZMod N) :
    4 * Real.pi ^ 2 * (j.valMinAbs : ℝ) ^ 2 -
        4 * Real.pi ^ 4 * (j.valMinAbs : ℝ) ^ 4 / (3 * (N : ℝ) ^ 2) ≤
      4 * (N : ℝ) ^ 2 * Real.sin (Real.pi * j.val / N) ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsin : Real.sin (Real.pi * j.val / N) ^ 2 =
      Real.sin (Real.pi * (j.valMinAbs : ℝ) / N) ^ 2 := by
    rw [ZMod.valMinAbs_def_pos]
    split_ifs
    · simp
    · have : Real.pi * (((j.val : ℤ) - (N : ℤ) : ℤ) : ℝ) / N =
          Real.pi * j.val / N - Real.pi := by
        push_cast
        field_simp
      rw [this, Real.sin_sub_pi, neg_sq]
  have h := mul_le_mul_of_nonneg_left (gridCounter_sin_sq (Real.pi * (j.valMinAbs : ℝ) / N))
    (by positivity : (0 : ℝ) ≤ 4 * (N : ℝ) ^ 2)
  rw [hsin]
  refine le_trans (le_of_eq ?_) h
  field_simp

/-- A nonzero frequency has `|k|² ≥ 1`, §3.1 [ext:2.1]. -/
private lemma gridCounter_one_le {N : ℕ} [NeZero N] {k : Site N} (hk : k ≠ 0) :
    1 ≤ freqSq k := by
  have h : k.1.valMinAbs ≠ 0 ∨ k.2.valMinAbs ≠ 0 := by
    rw [Ne, Ne, ZMod.valMinAbs_eq_zero, ZMod.valMinAbs_eq_zero, ← not_and_or]
    exact fun h => hk (Prod.ext h.1 h.2)
  have hsq : ∀ a : ℤ, a ≠ 0 → (1 : ℝ) ≤ (a : ℝ) ^ 2 := fun a ha => by
    exact_mod_cast Int.lt_iff_add_one_le.mp (sq_pos_of_ne_zero ha)
  unfold freqSq
  rcases h with h | h
  · exact le_add_of_le_of_nonneg (hsq _ h) (sq_nonneg _)
  · exact le_add_of_nonneg_of_le (sq_nonneg _) (hsq _ h)

/-- The term-by-term expansion after (3.4) [gauge:counter]. -/
theorem gridCounter_term : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (k : Site N), k ≠ 0 →
    |gridSymbol k / (1 + gridSymbol k) ^ 2 - (4 * Real.pi ^ 2 * freqSq k)⁻¹| ≤
      C * ((freqSq k ^ 2)⁻¹ + ((N : ℝ) ^ 2)⁻¹) := by
  refine ⟨1, one_pos, fun N _ k hk => ?_⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have ht : 1 ≤ freqSq k := gridCounter_one_le hk
  obtain ⟨hlo, hup⟩ := gridSymbol_bounds k
  have hexp : 4 * Real.pi ^ 2 * freqSq k -
      4 * Real.pi ^ 4 * freqSq k ^ 2 / (3 * (N : ℝ) ^ 2) ≤ gridSymbol k := by
    have h1 := gridCounter_coord k.1
    have h2 := gridCounter_coord k.2
    have h4 : (k.1.valMinAbs : ℝ) ^ 4 + (k.2.valMinAbs : ℝ) ^ 4 ≤ freqSq k ^ 2 := by
      unfold freqSq
      nlinarith [mul_nonneg (sq_nonneg (k.1.valMinAbs : ℝ)) (sq_nonneg (k.2.valMinAbs : ℝ))]
    have h5 : 4 * Real.pi ^ 4 * ((k.1.valMinAbs : ℝ) ^ 4 + (k.2.valMinAbs : ℝ) ^ 4) /
        (3 * (N : ℝ) ^ 2) ≤ 4 * Real.pi ^ 4 * freqSq k ^ 2 / (3 * (N : ℝ) ^ 2) := by gcongr
    rw [mul_add, add_div] at h5
    unfold gridSymbol
    unfold freqSq at h5 ⊢
    linarith
  set t := freqSq k with htdef
  set ρ := gridSymbol k with hρdef
  have ht0 : 0 < t := one_pos.trans_le ht
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hlo
  have hmain : ρ / (1 + ρ) ^ 2 ≤ ρ⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hρ]
    nlinarith
  have hu : (4 * Real.pi ^ 2 * t)⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ hup
  have hA : ρ⁻¹ - ρ / (1 + ρ) ^ 2 ≤ (t ^ 2)⁻¹ := by
    have e : ρ⁻¹ - ρ / (1 + ρ) ^ 2 = (1 + 2 * ρ) / (ρ * (1 + ρ) ^ 2) := by
      field_simp
      ring
    have h1 : (1 + 2 * ρ) / (ρ * (1 + ρ) ^ 2) ≤ 2 / ρ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hρ hρ, mul_pos (mul_pos hρ hρ) hρ]
    have h2 : 2 / ρ ^ 2 ≤ 2 / (16 * t) ^ 2 := by gcongr
    have h3 : 2 / (16 * t) ^ 2 ≤ (t ^ 2)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos ht0 ht0]
    rw [e]
    exact h1.trans (h2.trans h3)
  have hB : ρ⁻¹ - (4 * Real.pi ^ 2 * t)⁻¹ ≤ ((N : ℝ) ^ 2)⁻¹ := by
    have hπ := Real.pi_pos
    have e : ρ⁻¹ - (4 * Real.pi ^ 2 * t)⁻¹ =
        (4 * Real.pi ^ 2 * t - ρ) / (ρ * (4 * Real.pi ^ 2 * t)) := by
      field_simp
    have h1 : (4 * Real.pi ^ 2 * t - ρ) / (ρ * (4 * Real.pi ^ 2 * t)) ≤
        (4 * Real.pi ^ 4 * t ^ 2 / (3 * (N : ℝ) ^ 2)) / (16 * t * (4 * Real.pi ^ 2 * t)) := by
      gcongr
      linarith
    have h2 : (4 * Real.pi ^ 4 * t ^ 2 / (3 * (N : ℝ) ^ 2)) / (16 * t * (4 * Real.pi ^ 2 * t)) =
        Real.pi ^ 2 / 48 * ((N : ℝ) ^ 2)⁻¹ := by
      field_simp
      ring
    have h3 : Real.pi ^ 2 / 48 ≤ 1 := by
      nlinarith [Real.pi_le_four]
    rw [e]
    refine h1.trans (h2.trans_le ?_)
    exact mul_le_of_le_one_left (by positivity) h3
  have hA0 : (0 : ℝ) ≤ (t ^ 2)⁻¹ := by positivity
  have hB0 : (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
  rw [one_mul, abs_le]
  constructor <;> linarith

/-- A symmetric sum of an even function on `ℤ`, for the sum over frequencies in
(3.4) [gauge:counter]. -/
private lemma gridCounter_even_sum (g : ℤ → ℝ) (hg : g.Even) (M : ℕ) :
    ∑ a ∈ Finset.Icc (-M : ℤ) M, g a = g 0 + 2 * ∑ i ∈ Finset.range M, g (i + 1 : ℕ) := by
  rw [Finset.sum_Icc_of_even_eq_range hg, Finset.sum_range_succ', nsmul_eq_mul]
  push_cast
  ring

/-- A sum over a square of `ℤ²` of a function even in both variables, split into the origin,
the two axes and the quadrant, for the sum over frequencies in (3.4) [gauge:counter]. -/
private lemma gridCounter_square_sum (F : ℤ → ℤ → ℝ) (h1 : ∀ a b, F (-a) b = F a b)
    (h2 : ∀ a b, F a (-b) = F a b) (M : ℕ) :
    ∑ p ∈ Finset.Icc (-M : ℤ) M ×ˢ Finset.Icc (-M : ℤ) M, F p.1 p.2 =
      F 0 0 + 2 * (∑ i ∈ Finset.range M, F 0 (i + 1 : ℕ)) +
        2 * (∑ i ∈ Finset.range M, F (i + 1 : ℕ) 0) +
        4 * (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, F (i + 1 : ℕ) (j + 1 : ℕ)) := by
  have hin : ∀ a, ∑ b ∈ Finset.Icc (-M : ℤ) M, F a b =
      F a 0 + 2 * ∑ j ∈ Finset.range M, F a (j + 1 : ℕ) :=
    fun a => gridCounter_even_sum (F a) (h2 a) M
  have hout : (fun a => F a 0 + 2 * ∑ j ∈ Finset.range M, F a (j + 1 : ℕ)).Even := fun a => by
    simp only [h1]
  rw [Finset.sum_product]
  simp only [hin]
  rw [gridCounter_even_sum _ hout]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The partial sums of `a⁻²` over `a ≥ 1` (nonzero denominators) are at most `2`, for the errors
in (3.4) [gauge:counter]. -/
private lemma gridCounter_zeta (M : ℕ) :
    (∀ i : ℕ, ((i + 1 : ℕ) : ℝ) ^ 2 ≠ 0) ∧
      (∑ i ∈ Finset.range M, (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 := by
  refine ⟨fun i => pow_ne_zero 2 (Nat.cast_ne_zero.mpr i.succ_ne_zero), ?_⟩
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (M + 1)
  have e : Finset.Ioo 0 (M + 1) = Finset.Ico (0 + 1) (M + 1) := by
    ext
    simp only [Finset.mem_Ioo, Finset.mem_Ico]
    omega
  rw [e, ← Finset.sum_Ico_add' (fun i : ℕ => ((i : ℝ) ^ 2)⁻¹) 0 M 1, ← Finset.range_eq_Ico] at h
  simpa using h

/-- One row of the sum of `|k|⁻²` in (3.4) [gauge:counter] (nonzero denominators), compared with
the integral. -/
private lemma gridCounter_row {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M) :
    (∀ j : ℕ, a ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2 ≠ 0) ∧
    Real.pi / 2 * a⁻¹ - (M : ℝ)⁻¹ - (a ^ 2)⁻¹ ≤
        ∑ j ∈ Finset.range M, (a ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ∧
      ∑ j ∈ Finset.range M, (a ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ Real.pi / 2 * a⁻¹ := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨fun j => (add_pos_of_pos_of_nonneg (pow_pos ha 2) (sq_nonneg _)).ne', ?_⟩
  set f : ℝ → ℝ := fun x => (a ^ 2 + x ^ 2)⁻¹ with hf
  have hanti : AntitoneOn f (Set.Icc 0 (0 + (M : ℝ))) := by
    intro x hx y _ hxy
    have := hx.1
    simp only [hf]
    gcongr
  have hint : ∫ x in (0 : ℝ)..0 + (M : ℝ), f x =
      a⁻¹ * (Real.pi / 2 - Real.arctan (a / M)) := by
    have e : f = fun x => (a ^ 2)⁻¹ * (1 + (x / a) ^ 2)⁻¹ := by
      funext x
      simp only [hf]
      rw [← mul_inv]
      congr 1
      field_simp
    rw [e, zero_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (fun u : ℝ => (1 + u ^ 2)⁻¹) ha.ne',
      integral_inv_one_add_sq, zero_div, Real.arctan_zero, sub_zero, smul_eq_mul,
      ← inv_div a, Real.arctan_inv_of_pos (div_pos ha hM')]
    field_simp
  have hlo := hanti.integral_le_sum
  have hup := hanti.sum_le_integral
  rw [hint] at hlo hup
  simp only [zero_add] at hlo hup
  have h0 : 0 ≤ Real.arctan (a / M) := Real.arctan_nonneg.mpr (by positivity)
  have h1 : a⁻¹ * Real.arctan (a / M) ≤ (M : ℝ)⁻¹ := by
    have h := mul_le_mul_of_nonneg_left (Real.arctan_le_self (x := a / M) (by positivity))
      (inv_nonneg.mpr ha.le)
    rwa [← mul_div_assoc, inv_mul_cancel₀ ha.ne', one_div] at h
  have h2 : 0 ≤ a⁻¹ * Real.arctan (a / M) := mul_nonneg (inv_nonneg.mpr ha.le) h0
  have hshift : ∑ i ∈ Finset.range M, f i ≤ f 0 + ∑ i ∈ Finset.range M, f (i + 1 : ℕ) := by
    have e := (Finset.sum_range_succ (fun i : ℕ => f i) M).symm.trans
      (Finset.sum_range_succ' (fun i : ℕ => f i) M)
    have hfM : 0 ≤ f M := by
      simp only [hf]
      positivity
    rw [Nat.cast_zero] at e
    linarith
  have hf0 : f 0 = (a ^ 2)⁻¹ := by simp [hf]
  change Real.pi / 2 * a⁻¹ - (M : ℝ)⁻¹ - (a ^ 2)⁻¹ ≤ ∑ j ∈ Finset.range M, f (j + 1 : ℕ) ∧
    ∑ j ∈ Finset.range M, f (j + 1 : ℕ) ≤ Real.pi / 2 * a⁻¹
  constructor <;> linarith

/-- The sum of `|k|⁻²` over a square of `ℤ²` is `2π log M + O(1)`, the sum behind
(3.4) [gauge:counter]; the only zero denominator is at the origin. -/
private lemma gridCounter_square_log {M : ℕ} (hM : 0 < M) :
    (∀ p : ℤ × ℤ, p ≠ 0 → (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≠ 0) ∧
    2 * Real.pi * Real.log M - 4 ≤
        ∑ p ∈ Finset.Icc (-M : ℤ) M ×ˢ Finset.Icc (-M : ℤ) M,
          ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ ∧
      ∑ p ∈ Finset.Icc (-M : ℤ) M ×ˢ Finset.Icc (-M : ℤ) M,
          ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ ≤
        2 * Real.pi * Real.log M + 2 * Real.pi + 8 := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hden : ∀ p : ℤ × ℤ, p ≠ 0 → (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≠ 0 := by
    intro p hp h
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
      Int.cast_eq_zero, Int.cast_eq_zero] at h
    exact hp (Prod.ext h.1 h.2)
  refine ⟨hden, ?_⟩
  rw [gridCounter_square_sum (fun a b => ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)⁻¹)
    (fun a b => by simp) (fun a b => by simp)]
  simp only [Int.cast_natCast, Int.cast_zero, zero_pow two_ne_zero, add_zero, zero_add, inv_zero]
  have hZ := (gridCounter_zeta M).2
  have hZ0 : 0 ≤ ∑ i ∈ Finset.range M, (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    Finset.sum_nonneg fun i _ => by positivity
  have hpos : ∀ i : ℕ, (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := fun i => Nat.cast_pos.mpr i.succ_pos
  have hH : (harmonic M : ℝ) = ∑ i ∈ Finset.range M, (((i + 1 : ℕ) : ℝ))⁻¹ := by
    simp [harmonic]
  have hup : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      (((i + 1 : ℕ) : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ Real.pi / 2 * (harmonic M : ℝ) := by
    rw [hH, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (gridCounter_row (hpos i) hM).2.2
  have hlo : Real.pi / 2 * (harmonic M : ℝ) - 1 -
      ∑ i ∈ Finset.range M, (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        (((i + 1 : ℕ) : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.range M) =>
      (gridCounter_row (hpos i) hM).2.1
    rwa [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hH,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hM'.ne'] at h
  have hH1 : Real.log M ≤ (harmonic M : ℝ) :=
    (Real.log_le_log hM' (by exact_mod_cast M.le_succ)).trans (log_add_one_le_harmonic M)
  have hH2 := harmonic_le_one_add_log M
  have hπ := Real.pi_pos
  have h3 := mul_le_mul_of_nonneg_left hH1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have h4 := mul_le_mul_of_nonneg_left hH2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  constructor <;> linarith

/-- A sum of a nonnegative function over the least absolute representatives of the frequencies
lies between the sums over two squares of `ℤ²`, §3.1 [ext:2.1]. -/
private lemma gridCounter_sandwich {N : ℕ} [NeZero N] (F : ℤ × ℤ → ℝ) (hF : ∀ p, 0 ≤ F p) :
    ∑ p ∈ Finset.Icc (-((N - 1) / 2 : ℕ) : ℤ) ((N - 1) / 2 : ℕ) ×ˢ
          Finset.Icc (-((N - 1) / 2 : ℕ) : ℤ) ((N - 1) / 2 : ℕ), F p ≤
        ∑ k : Site N, F (k.1.valMinAbs, k.2.valMinAbs) ∧
      ∑ k : Site N, F (k.1.valMinAbs, k.2.valMinAbs) ≤
        ∑ p ∈ Finset.Icc (-(N / 2 : ℕ) : ℤ) (N / 2 : ℕ) ×ˢ
          Finset.Icc (-(N / 2 : ℕ) : ℤ) (N / 2 : ℕ), F p := by
  have hN : N ≠ 0 := NeZero.ne N
  set v : Site N → ℤ × ℤ := fun k => (k.1.valMinAbs, k.2.valMinAbs) with hv
  have hinj : Function.Injective v := by
    intro x y h
    simp only [hv, Prod.mk.injEq] at h
    exact Prod.ext (by rw [← ZMod.coe_valMinAbs x.1, h.1, ZMod.coe_valMinAbs])
      (by rw [← ZMod.coe_valMinAbs x.2, h.2, ZMod.coe_valMinAbs])
  have hsum : ∑ k : Site N, F (k.1.valMinAbs, k.2.valMinAbs) =
      ∑ p ∈ Finset.univ.image v, F p := (Finset.sum_image hinj.injOn).symm
  have hrep : ∀ a : ℤ, a ∈ Finset.Icc (-((N - 1) / 2 : ℕ) : ℤ) ((N - 1) / 2 : ℕ) →
      (a : ZMod N).valMinAbs = a := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, ?_, ?_⟩ <;> omega
  have hbound : ∀ j : ZMod N, j.valMinAbs ∈ Finset.Icc (-(N / 2 : ℕ) : ℤ) (N / 2 : ℕ) := by
    intro j
    have h := ZMod.natAbs_valMinAbs_le j
    rw [Finset.mem_Icc]
    omega
  rw [hsum]
  constructor
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => hF p)
    rw [Finset.mem_product] at hp
    refine Finset.mem_image.mpr ⟨((p.1 : ZMod N), (p.2 : ZMod N)), Finset.mem_univ _, ?_⟩
    simp only [hv, hrep p.1 hp.1, hrep p.2 hp.2]
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => hF p)
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hbound k.1, hbound k.2⟩

/-- `Σ_k |k|⁻² = 2π log N + O(1)` on the grid, the main term of (3.4) [gauge:counter];
the term `k = 0` is zero. -/
private lemma gridCounter_inv_sum (N : ℕ) [NeZero N] :
    |(∑ k : Site N, (freqSq k)⁻¹) - 2 * Real.pi * Real.log N| ≤ 40 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  obtain ⟨hlo, hup⟩ := gridCounter_sandwich (N := N)
    (fun p => ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹) (fun p => by positivity)
  change _ ≤ ∑ k : Site N, (freqSq k)⁻¹ at hlo
  change ∑ k : Site N, (freqSq k)⁻¹ ≤ _ at hup
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hS : 0 ≤ ∑ k : Site N, (freqSq k)⁻¹ :=
    Finset.sum_nonneg fun k _ => by
      unfold freqSq
      positivity
  have h1 : ∑ k : Site N, (freqSq k)⁻¹ ≤ 2 * Real.pi * Real.log N + 16 := by
    rcases (N / 2).eq_zero_or_pos with h | h
    · rw [h] at hup
      have h0 : ∑ k : Site N, (freqSq k)⁻¹ ≤ 0 := by simpa using hup
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hlog
      linarith
    · have h2 := (gridCounter_square_log h).2.2
      have h3 : Real.log (N / 2 : ℕ) ≤ Real.log N :=
        Real.log_le_log (Nat.cast_pos.mpr h) (Nat.cast_le.mpr (Nat.div_le_self N 2))
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith
  have h2 : 2 * Real.pi * Real.log N - 28 ≤ ∑ k : Site N, (freqSq k)⁻¹ := by
    rcases ((N - 1) / 2).eq_zero_or_pos with h | h
    · have h3 : (N : ℝ) ≤ 2 := by
        have : N ≤ 2 := by omega
        exact_mod_cast this
      have h4 : Real.log N ≤ 1 := by
        have := Real.log_le_sub_one_of_pos hN
        linarith
      have h5 := mul_le_mul (mul_le_mul_of_nonneg_left hπ4 zero_le_two) h4 hlog (by positivity)
      linarith
    · have h3 := (gridCounter_square_log h).2.1
      have hm : (0 : ℝ) < ((N - 1) / 2 : ℕ) := Nat.cast_pos.mpr h
      have h4 : (N : ℝ) ≤ 4 * ((N - 1) / 2 : ℕ) := by
        have : N ≤ 4 * ((N - 1) / 2) := by omega
        exact_mod_cast this
      have h5 : Real.log N ≤ 3 + Real.log ((N - 1) / 2 : ℕ) := by
        have h6 := Real.log_le_log hN h4
        rw [Real.log_mul four_ne_zero hm.ne'] at h6
        have h7 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
        linarith
      have h8 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith
  rw [abs_le]
  constructor <;> linarith

/-- `Σ_k |k|⁻⁴` is bounded uniformly in the size of the grid, for the errors in
(3.4) [gauge:counter]. -/
private lemma gridCounter_sq_sum (N : ℕ) [NeZero N] :
    ∑ k : Site N, (freqSq k ^ 2)⁻¹ ≤ 12 := by
  have hup := (gridCounter_sandwich (N := N)
    (fun p => (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2)⁻¹) (fun p => by positivity)).2
  change ∑ k : Site N, (freqSq k ^ 2)⁻¹ ≤ _ at hup
  refine hup.trans ?_
  rw [gridCounter_square_sum (fun a b => (((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ^ 2)⁻¹)
    (fun a b => by simp) (fun a b => by simp)]
  simp only [Int.cast_natCast, Int.cast_zero, zero_pow two_ne_zero, add_zero, zero_add, inv_zero]
  set M := N / 2
  set Z := ∑ i ∈ Finset.range M, (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹ with hZdef
  have hZ : Z ≤ 2 := (gridCounter_zeta M).2
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun i _ => by positivity
  have hone : ∀ i : ℕ, (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ 2 := fun i =>
    one_le_pow₀ (by exact_mod_cast i.succ_pos)
  have haxis : ∑ i ∈ Finset.range M, ((((i + 1 : ℕ) : ℝ) ^ 2) ^ 2)⁻¹ ≤ Z :=
    Finset.sum_le_sum fun i _ =>
      inv_anti₀ (one_pos.trans_le (hone i)) (le_self_pow₀ (hone i) two_ne_zero)
  have hquad : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      ((((i + 1 : ℕ) : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2) ^ 2)⁻¹ ≤ 4⁻¹ * (Z * Z) := by
    rw [hZdef, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hi := one_pos.trans_le (hone i)
    have hj := one_pos.trans_le (hone j)
    rw [← mul_inv, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [sq_nonneg (((i + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ) ^ 2)]
  have hZZ : Z * Z ≤ 2 * 2 := mul_le_mul hZ hZ hZ0 zero_le_two
  linarith

/-- `c_N = (2π)⁻¹ log N + O(1)`, (3.4) [gauge:counter]. -/
theorem gridCounter_log : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N],
    |gridCounter N - Real.log N / (2 * Real.pi)| ≤ C := by
  obtain ⟨C, hC, h⟩ := gridCounter_term
  refine ⟨13 * C + 3, by positivity, fun N _ => ?_⟩
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hterm : ∀ k : Site N,
      |gridSymbol k / (1 + gridSymbol k) ^ 2 - (4 * Real.pi ^ 2 * freqSq k)⁻¹| ≤
        C * ((freqSq k ^ 2)⁻¹ + ((N : ℝ) ^ 2)⁻¹) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · have hf : freqSq (0 : Site N) = 0 := by simp [freqSq]
      have hρ : gridSymbol (0 : Site N) = 0 := by
        obtain ⟨hlo, hup⟩ := gridSymbol_bounds (0 : Site N)
        rw [hf, mul_zero] at hlo hup
        exact le_antisymm hup hlo
      rw [hf, hρ]
      simp only [zero_div, mul_zero, inv_zero, sub_zero, abs_zero]
      positivity
    · exact h N k hk
  have hcard : ∑ _k : Site N, ((N : ℝ) ^ 2)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    field_simp
  have herr : |gridCounter N - (∑ k : Site N, (4 * Real.pi ^ 2 * freqSq k)⁻¹)| ≤ 13 * C := by
    rw [gridCounter, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hterm k).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hcard]
    have := mul_le_mul_of_nonneg_left (gridCounter_sq_sum N) hC.le
    linarith
  have hmain : |(∑ k : Site N, (4 * Real.pi ^ 2 * freqSq k)⁻¹) -
      Real.log N / (2 * Real.pi)| ≤ 3 := by
    have hπ := Real.pi_pos
    have e : (∑ k : Site N, (4 * Real.pi ^ 2 * freqSq k)⁻¹) - Real.log N / (2 * Real.pi) =
        (4 * Real.pi ^ 2)⁻¹ *
          ((∑ k : Site N, (freqSq k)⁻¹) - 2 * Real.pi * Real.log N) := by
      simp only [mul_inv (4 * Real.pi ^ 2), ← Finset.mul_sum]
      field_simp
      ring
    have h4 : (16 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    have h5 : (4 * Real.pi ^ 2)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 * Real.pi ^ 2)⁻¹)]
    have h6 := mul_le_mul h5 (gridCounter_inv_sum N) (abs_nonneg _) (by positivity)
    linarith
  have htri := abs_sub_le (gridCounter N) (∑ k : Site N, (4 * Real.pi ^ 2 * freqSq k)⁻¹)
    (Real.log N / (2 * Real.pi))
  linarith

/-- (3.5) [gauge:offset] with `h = λ √s` and `1 ≤ hN ≤ K`. -/
theorem gridCounter_offset {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧
    ∀ (lam s : ℝ) (N : ℕ) [NeZero N], 0 < lam → 1 ≤ s → 1 ≤ lam * Real.sqrt s * N →
      lam * Real.sqrt s * N ≤ K →
      |gridCounter N - edgeShift lam| / s ≤ (C + (4 * Real.pi)⁻¹ * Real.log s) / s := by
  obtain ⟨C, hC, h⟩ := gridCounter_log
  have hπ := Real.pi_pos
  have hKlog : 0 ≤ Real.log K := Real.log_nonneg hK
  refine ⟨C + Real.log K / (2 * Real.pi), by positivity, fun lam s N _ hlam hs h1 h2 => ?_⟩
  have hs0 : 0 < s := one_pos.trans_le hs
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have hlog : Real.log (lam * Real.sqrt s * N) =
      Real.log lam + Real.log s / 2 + Real.log N := by
    rw [Real.log_mul (mul_ne_zero hlam.ne' hsq.ne') hN, Real.log_mul hlam.ne' hsq.ne',
      Real.log_sqrt hs0.le]
  have hedge : edgeShift lam = -(Real.log lam / (2 * Real.pi)) := by
    rw [edgeShift, invDisorder, Real.log_inv, Real.log_pow]
    push_cast
    field_simp
    ring
  have hsplit : gridCounter N - edgeShift lam =
      (gridCounter N - Real.log N / (2 * Real.pi)) +
        Real.log (lam * Real.sqrt s * N) / (2 * Real.pi) -
        (4 * Real.pi)⁻¹ * Real.log s := by
    rw [hedge, hlog]
    field_simp
    ring
  have hw0 : 0 ≤ Real.log (lam * Real.sqrt s * N) / (2 * Real.pi) :=
    div_nonneg (Real.log_nonneg h1) (by positivity)
  have hw1 : Real.log (lam * Real.sqrt s * N) / (2 * Real.pi) ≤ Real.log K / (2 * Real.pi) :=
    div_le_div_of_nonneg_right (Real.log_le_log (one_pos.trans_le h1) h2) (by positivity)
  have hls : 0 ≤ (4 * Real.pi)⁻¹ * Real.log s :=
    mul_nonneg (by positivity) (Real.log_nonneg hs)
  obtain ⟨hc1, hc2⟩ := abs_le.mp (h N)
  refine div_le_div_of_nonneg_right ?_ hs0.le
  rw [hsplit, abs_le]
  constructor <;> linarith

end AndersonEdge
