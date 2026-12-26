module

public import AndersonEdge.Form.Counter
public import AndersonEdge.Mesh.Gauge

/-!
# The finite part of the renormalized energy

(8.4) [disp:proxy:4] with one constant `c₀` for all meshes, and the comparison of the offsets of two
meshes.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

open MeasureTheory

/-- `s_k = 4π²|k|²`, §8.2 [ss:proxy:2]. -/
def planeSymbol (k : ℤ × ℤ) : ℝ := 4 * Real.pi ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)

/-- `Σ_{k ≠ 0} g_r(s_k)` with `g_r(s) = s / (r² + s)² - 1 / s`, (8.4) [disp:proxy:4]. -/
def massFinite (r : ℝ) : ℝ := ∑' k : {k : ℤ × ℤ // k ≠ 0},
  (planeSymbol k / (r ^ 2 + planeSymbol k) ^ 2 - (planeSymbol k)⁻¹)

/-! ### Elementary inequalities for (8.4) -/

/-- The bounds of `sin²(πx)` for `|x| ≤ 1/2`, used in (8.4) [disp:proxy:4]. -/
private lemma offset_sin_bounds {x : ℝ} (hx : |x| ≤ 1 / 2) :
    4 * x ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 ∧
      Real.sin (Real.pi * x) ^ 2 ≤ Real.pi ^ 2 * x ^ 2 ∧
      Real.pi ^ 2 * x ^ 2 - Real.sin (Real.pi * x) ^ 2 ≤ Real.pi ^ 4 * x ^ 4 / 3 := by
  have key : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 →
      4 * z ^ 2 ≤ Real.sin (Real.pi * z) ^ 2 ∧
        Real.sin (Real.pi * z) ^ 2 ≤ Real.pi ^ 2 * z ^ 2 ∧
        Real.pi ^ 2 * z ^ 2 - Real.sin (Real.pi * z) ^ 2 ≤ Real.pi ^ 4 * z ^ 4 / 3 := by
    intro z hz0 hz
    have hπ := Real.pi_pos
    have hy0 : 0 ≤ Real.pi * z := by positivity
    have hy1 : Real.pi * z ≤ Real.pi / 2 := by nlinarith
    have hlow : 2 * z ≤ Real.sin (Real.pi * z) := by
      have h := Real.mul_le_sin hy0 hy1
      have e : 2 / Real.pi * (Real.pi * z) = 2 * z := by field_simp
      rwa [e] at h
    have hup : Real.sin (Real.pi * z) ≤ Real.pi * z := Real.sin_le hy0
    have hcube : Real.pi * z - (Real.pi * z) ^ 3 / 6 ≤ Real.sin (Real.pi * z) := by
      rcases hy0.eq_or_lt with h0 | h0
      · simp [← h0]
      · exact (Real.sin_gt_sub_cube h0).le
    have hsmall : Real.pi * z ≤ 2 := by nlinarith [Real.pi_le_four]
    have hnn : 0 ≤ Real.pi * z - (Real.pi * z) ^ 3 / 6 := by
      have h4 : (Real.pi * z) ^ 2 ≤ 4 := by nlinarith
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · have h := pow_le_pow_left₀ (by positivity) hlow 2
      nlinarith
    · have h := pow_le_pow_left₀ (le_trans (by positivity) hlow) hup 2
      nlinarith
    · have h := pow_le_pow_left₀ hnn hcube 2
      nlinarith [sq_nonneg ((Real.pi * z) ^ 3)]
  rcases le_total 0 x with h | h
  · exact key x h (by rwa [abs_of_nonneg h] at hx)
  · have h' := key (-x) (neg_nonneg.mpr h) (by rwa [abs_of_nonpos h] at hx)
    rwa [mul_neg, Real.sin_neg, neg_sq, neg_sq, Even.neg_pow (by decide : Even 4)] at h'

/-- The difference of two resolvent squares, for the Lipschitz bound of (8.4)
[disp:proxy:4]. -/
private lemma offset_resolvent {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |s / (a + s) ^ 2 - s / (b + s) ^ 2| ≤ 2 * |a - b| * (s ^ 2)⁻¹ := by
  have h1 : 0 < a + s := by linarith
  have h2 : 0 < b + s := by linarith
  have e : s / (a + s) ^ 2 - s / (b + s) ^ 2 =
      (b - a) * (s / ((a + s) * (b + s) ^ 2) + s / ((a + s) ^ 2 * (b + s))) := by
    field_simp
    ring
  have h3 : s / ((a + s) * (b + s) ^ 2) ≤ (s ^ 2)⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have k : s * s ^ 2 ≤ (a + s) * (b + s) ^ 2 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ hs.le (by linarith) 2) (by positivity) h1.le
    nlinarith
  have h4 : s / ((a + s) ^ 2 * (b + s)) ≤ (s ^ 2)⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have k : s ^ 2 * s ≤ (a + s) ^ 2 * (b + s) :=
      mul_le_mul (pow_le_pow_left₀ hs.le (by linarith) 2) (by linarith) hs.le (by positivity)
    nlinarith
  have h5 : 0 ≤ s / ((a + s) * (b + s) ^ 2) + s / ((a + s) ^ 2 * (b + s)) := by positivity
  rw [e, abs_mul, abs_sub_comm, abs_of_nonneg h5]
  calc |a - b| * (s / ((a + s) * (b + s) ^ 2) + s / ((a + s) ^ 2 * (b + s)))
      ≤ |a - b| * ((s ^ 2)⁻¹ + (s ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add h3 h4) (abs_nonneg _)
    _ = 2 * |a - b| * (s ^ 2)⁻¹ := by ring

/-- The variation of `g_r(s) = s / (r² + s)² - 1 / s` in `s`, for the change of symbol in (8.4)
[disp:proxy:4]. -/
private lemma offset_step {a s t : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hst : s ≤ t) :
    |(s / (a + s) ^ 2 - s⁻¹) - (t / (a + t) ^ 2 - t⁻¹)| ≤ 4 * a * (t - s) * (s ^ 3)⁻¹ := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have h1 : 0 < a + s := by linarith
  have h2 : 0 < a + t := by linarith
  have hd : 0 ≤ t - s := by linarith
  have e : (t / (a + t) ^ 2 - t⁻¹) - (s / (a + s) ^ 2 - s⁻¹) =
      a * (t - s) * ((a + s + t) / (s * t * (a + s) * (a + t)) +
        (2 * a + s + t) / ((a + s) ^ 2 * (a + t) ^ 2)) := by
    field_simp
    ring
  have h3 : (a + s + t) / (s * t * (a + s) * (a + t)) ≤ 2 * (s ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have k1 : a + s + t ≤ 2 * (a + t) := by linarith
    have k2 : s ^ 3 ≤ s * t * (a + s) := by
      have k : s * s ≤ t * (a + s) := mul_le_mul hst (by linarith) hs.le ht.le
      nlinarith
    calc (a + s + t) * s ^ 3 ≤ (2 * (a + t)) * (s * t * (a + s)) :=
          mul_le_mul k1 k2 (by positivity) (by positivity)
      _ = 2 * (s * t * (a + s) * (a + t)) := by ring
  have h4 : (2 * a + s + t) / ((a + s) ^ 2 * (a + t) ^ 2) ≤ 2 * (s ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have k1 : 2 * a + s + t ≤ 2 * (a + t) := by linarith
    have k2 : s ^ 3 ≤ (a + s) ^ 2 * (a + t) := by
      have k : s ^ 2 * s ≤ (a + s) ^ 2 * (a + t) :=
        mul_le_mul (pow_le_pow_left₀ hs.le (by linarith) 2) (by linarith) hs.le (by positivity)
      nlinarith
    calc (2 * a + s + t) * s ^ 3 ≤ (2 * (a + t)) * ((a + s) ^ 2 * (a + t)) :=
          mul_le_mul k1 k2 (by positivity) (by positivity)
      _ = 2 * ((a + s) ^ 2 * (a + t) ^ 2) := by ring
  have h5 : 0 ≤ (a + s + t) / (s * t * (a + s) * (a + t)) +
      (2 * a + s + t) / ((a + s) ^ 2 * (a + t) ^ 2) := by positivity
  rw [abs_sub_comm, e, abs_of_nonneg (mul_nonneg (mul_nonneg ha hd) h5)]
  calc _ ≤ a * (t - s) * (2 * (s ^ 3)⁻¹ + 2 * (s ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add h3 h4) (mul_nonneg ha hd)
    _ = 4 * a * (t - s) * (s ^ 3)⁻¹ := by ring

/-! ### The series of (8.4) -/

/-- A nonzero frequency of `ℤ²` has `|k|² ≥ 1`. -/
private lemma offset_one_le {p : ℤ × ℤ} (hp : p ≠ 0) : 1 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  have h : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    rw [← not_and_or]
    exact fun h => hp (Prod.ext h.1 h.2)
  have hsq : ∀ a : ℤ, a ≠ 0 → (1 : ℝ) ≤ (a : ℝ) ^ 2 := fun a ha => by
    exact_mod_cast Int.lt_iff_add_one_le.mp (sq_pos_of_ne_zero ha)
  rcases h with h | h
  · exact le_add_of_le_of_nonneg (hsq _ h) (sq_nonneg _)
  · exact le_add_of_nonneg_of_le (sq_nonneg _) (hsq _ h)

/-- `Σ |k|⁻³` converges on `ℤ²`, for the errors in (8.4) [disp:proxy:4]. -/
private lemma offset_summable_cube : Summable fun p : ℤ × ℤ =>
    (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))⁻¹ := by
  set u : ℤ → ℝ := fun n => |(n : ℝ)| ^ (-(3 / 2) : ℝ) + if n = 0 then 1 else 0 with hudef
  have hu : Summable u :=
    (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 3 / 2)).add
      (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  have hu0 : (0 : ℤ → ℝ) ≤ u := fun n => by
    have h := Real.rpow_nonneg (abs_nonneg (n : ℝ)) (-(3 / 2))
    simp only [hudef, Pi.zero_apply]
    split <;> linarith
  have hz : u 0 = 1 := by
    simp only [hudef, Int.cast_zero, abs_zero, ite_true]
    rw [Real.zero_rpow (by norm_num), zero_add]
  have hne : ∀ n : ℤ, n ≠ 0 → u n = (|(n : ℝ)| * Real.sqrt |(n : ℝ)|)⁻¹ ∧ 1 ≤ |(n : ℝ)| := by
    intro n hn
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    refine ⟨?_, h1⟩
    simp only [hudef, ite_eq_right hn, add_zero]
    rw [Real.rpow_neg (abs_nonneg _), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (one_pos.trans_le h1), Real.rpow_one, ← Real.sqrt_eq_rpow]
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
    (hu.mul_of_nonneg hu hu0 hu0)
  have haxis : ∀ n : ℤ, n ≠ 0 →
      (((n : ℝ) ^ 2) * Real.sqrt ((n : ℝ) ^ 2))⁻¹ ≤ u n := by
    intro n hn
    obtain ⟨e, h1⟩ := hne n hn
    rw [e, Real.sqrt_sq_eq_abs, ← sq_abs (n : ℝ)]
    refine inv_anti₀ (mul_pos (one_pos.trans_le h1) (Real.sqrt_pos.mpr (one_pos.trans_le h1))) ?_
    have h2 : Real.sqrt |(n : ℝ)| ≤ |(n : ℝ)| :=
      Real.sqrt_le_iff.mpr ⟨abs_nonneg _, by nlinarith⟩
    have h3 : |(n : ℝ)| ≤ |(n : ℝ)| ^ 2 := by nlinarith
    exact mul_le_mul h3 h2 (Real.sqrt_nonneg _) (by positivity)
  obtain ⟨a, b⟩ := p
  dsimp only
  rcases eq_or_ne a 0 with ha | ha
  · rcases eq_or_ne b 0 with hb | hb
    · subst ha hb
      simp only [Int.cast_zero, zero_pow two_ne_zero, add_zero, zero_mul, inv_zero]
      exact mul_nonneg (hu0 0) (hu0 0)
    · subst ha
      rw [Int.cast_zero, zero_pow two_ne_zero, zero_add, hz, one_mul]
      exact haxis b hb
  · rcases eq_or_ne b 0 with hb | hb
    · subst hb
      rw [Int.cast_zero, zero_pow two_ne_zero, add_zero, hz, mul_one]
      exact haxis a ha
    · obtain ⟨ea, h1⟩ := hne a ha
      obtain ⟨eb, h2⟩ := hne b hb
      have h3 := one_pos.trans_le h1
      have h4 := one_pos.trans_le h2
      rw [ea, eb, ← mul_inv, ← sq_abs (a : ℝ), ← sq_abs (b : ℝ)]
      refine inv_anti₀ (mul_pos (mul_pos h3 (Real.sqrt_pos.mpr h3))
        (mul_pos h4 (Real.sqrt_pos.mpr h4))) ?_
      have h5 : |(a : ℝ)| * |(b : ℝ)| ≤ |(a : ℝ)| ^ 2 + |(b : ℝ)| ^ 2 := by
        nlinarith [sq_nonneg (|(a : ℝ)| - |(b : ℝ)|)]
      rw [mul_mul_mul_comm, ← Real.sqrt_mul (abs_nonneg _)]
      exact mul_le_mul h5 (Real.sqrt_le_sqrt h5) (Real.sqrt_nonneg _) (by positivity)

/-- `Σ s_k⁻²` converges on `ℤ²`, so that (8.4) [disp:proxy:4] converges absolutely. -/
private lemma offset_summable_symbol : Summable fun p : ℤ × ℤ => (planeSymbol p ^ 2)⁻¹ := by
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) offset_summable_cube
  rcases eq_or_ne p 0 with rfl | hp
  · simp [planeSymbol]
  · have hq := offset_one_le hp
    unfold planeSymbol
    set q := (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 with hqdef
    have hq0 : 0 < q := one_pos.trans_le hq
    refine inv_anti₀ (mul_pos hq0 (Real.sqrt_pos.mpr hq0)) ?_
    have h1 : Real.sqrt q ≤ q := Real.sqrt_le_iff.mpr ⟨hq0.le, by nlinarith⟩
    have h2 : q ≤ 4 * Real.pi ^ 2 * q :=
      le_mul_of_one_le_left hq0.le (by nlinarith [Real.two_le_pi])
    calc q * Real.sqrt q ≤ q * q := mul_le_mul_of_nonneg_left h1 hq0.le
      _ ≤ (4 * Real.pi ^ 2 * q) * (4 * Real.pi ^ 2 * q) := mul_le_mul h2 h2 hq0.le (by positivity)
      _ = (4 * Real.pi ^ 2 * q) ^ 2 := by ring

/-- At mass zero the first part of `g_r` is `1 / s`. -/
private lemma offset_div_sq (s : ℝ) : s / (0 + s) ^ 2 = s⁻¹ := by
  rcases eq_or_ne s 0 with h | h
  · simp [h]
  · rw [zero_add]
    field_simp

/-- The variation of the term of (8.4) [disp:proxy:4] in the mass. -/
private lemma offset_term (p : ℤ × ℤ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |planeSymbol p / (a + planeSymbol p) ^ 2 - planeSymbol p / (b + planeSymbol p) ^ 2| ≤
      2 * |a - b| * (planeSymbol p ^ 2)⁻¹ := by
  have hs : 0 ≤ planeSymbol p := by
    unfold planeSymbol
    positivity
  rcases hs.eq_or_lt with h | h
  · rw [← h]
    simp
  · exact offset_resolvent h ha hb

/-- The term of (8.4) [disp:proxy:4] is at most `2r² / s_k²`. -/
private lemma offset_term_zero (p : ℤ × ℤ) (r : ℝ) :
    |planeSymbol p / (r ^ 2 + planeSymbol p) ^ 2 - (planeSymbol p)⁻¹| ≤
      2 * r ^ 2 * (planeSymbol p ^ 2)⁻¹ := by
  have h := offset_term p (sq_nonneg r) le_rfl
  rwa [offset_div_sq, sub_zero, abs_of_nonneg (sq_nonneg r)] at h

/-- The series of (8.4) [disp:proxy:4] is summable over all of `ℤ²`. -/
private lemma offset_summable_term (r : ℝ) : Summable fun p : ℤ × ℤ =>
    planeSymbol p / (r ^ 2 + planeSymbol p) ^ 2 - (planeSymbol p)⁻¹ :=
  Summable.of_norm_bounded (offset_summable_symbol.mul_left (2 * r ^ 2)) fun p => by
    rw [Real.norm_eq_abs]
    exact offset_term_zero p r

/-- The term `k = 0` of (8.4) [disp:proxy:4] vanishes. -/
private lemma offset_massFinite (r : ℝ) : massFinite r =
    ∑' p : ℤ × ℤ, (planeSymbol p / (r ^ 2 + planeSymbol p) ^ 2 - (planeSymbol p)⁻¹) := by
  refine Subtype.val_injective.tsum_eq (f := fun p : ℤ × ℤ =>
    planeSymbol p / (r ^ 2 + planeSymbol p) ^ 2 - (planeSymbol p)⁻¹) fun p hp => ?_
  rw [Function.mem_support] at hp
  exact ⟨⟨p, fun h => hp (by simp [h, planeSymbol])⟩, rfl⟩

/-- The series of (8.4) [disp:proxy:4] converges absolutely and is Lipschitz in `r²`. -/
theorem massFinite_lipschitz : ∃ C : ℝ, 0 < C ∧ ∀ r r' : ℝ, 0 < r → 0 < r' →
    Summable (fun k : {k : ℤ × ℤ // k ≠ 0} =>
      |planeSymbol k / (r ^ 2 + planeSymbol k) ^ 2 - (planeSymbol k)⁻¹|) ∧
      |massFinite r| ≤ C * r ^ 2 ∧ |massFinite r - massFinite r'| ≤ C * |r ^ 2 - r' ^ 2| := by
  set T := ∑' p : ℤ × ℤ, (planeSymbol p ^ 2)⁻¹ with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun p => by positivity
  have hsum : HasSum (fun p : ℤ × ℤ => (planeSymbol p ^ 2)⁻¹) T := offset_summable_symbol.hasSum
  refine ⟨2 * T + 1, by positivity, fun r r' _ _ => ⟨?_, ?_, ?_⟩⟩
  · exact (offset_summable_term r).abs.comp_injective Subtype.val_injective
  · rw [offset_massFinite, ← Real.norm_eq_abs]
    refine (tsum_of_norm_bounded (hsum.mul_left (2 * r ^ 2)) fun p => ?_).trans ?_
    · rw [Real.norm_eq_abs]
      exact offset_term_zero p r
    · nlinarith [sq_nonneg r]
  · rw [offset_massFinite, offset_massFinite,
      ← (offset_summable_term r).tsum_sub (offset_summable_term r'), ← Real.norm_eq_abs]
    refine (tsum_of_norm_bounded (hsum.mul_left (2 * |r ^ 2 - r' ^ 2|)) fun p => ?_).trans ?_
    · rw [Real.norm_eq_abs, sub_sub_sub_cancel_right]
      exact offset_term p (sq_nonneg r) (sq_nonneg r')
    · nlinarith [abs_nonneg (r ^ 2 - r' ^ 2)]

/-! ### The frequencies of the grid as points of `ℤ²` -/

/-- The least absolute representatives of `ℤ/N`, §3.1 [ext:2.1]. -/
def offset_range (N : ℕ) : Finset ℤ :=
  Finset.Icc (-(((N - 1) / 2 : ℕ) : ℤ)) ((N / 2 : ℕ) : ℤ)

/-- A sum over the frequencies of the grid is a sum over a square of `ℤ²`. -/
private lemma offset_sum_site (N : ℕ) [NeZero N] (F : ℤ × ℤ → ℝ) :
    ∑ k : Site N, F (k.1.valMinAbs, k.2.valMinAbs) =
      ∑ p ∈ offset_range N ×ˢ offset_range N, F p := by
  have hmem : ∀ j : ZMod N, j.valMinAbs ∈ offset_range N := by
    intro j
    have h := (ZMod.valMinAbs_spec j j.valMinAbs).mp rfl
    have h2 := Set.mem_Ioc.mp h.2
    rw [offset_range, Finset.mem_Icc]
    omega
  have hrep : ∀ a ∈ offset_range N, (a : ZMod N).valMinAbs = a := by
    intro a ha
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    rw [offset_range, Finset.mem_Icc] at ha
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, ?_, ?_⟩ <;> omega
  refine Finset.sum_bij' (fun k _ => (k.1.valMinAbs, k.2.valMinAbs))
    (fun p _ => ((p.1 : ZMod N), (p.2 : ZMod N)))
    (fun k _ => Finset.mem_product.mpr ⟨hmem k.1, hmem k.2⟩) (fun _ _ => Finset.mem_univ _)
    (fun k _ => ?_) (fun p hp => ?_) (fun _ _ => rfl)
  · simp only [ZMod.coe_valMinAbs]
  · rw [Finset.mem_product] at hp
    simp only [hrep p.1 hp.1, hrep p.2 hp.2]

/-- The frequencies of the grid satisfy `|k_j / N| ≤ 1/2`. -/
private lemma offset_mem {N : ℕ} [NeZero N] {a : ℤ} (ha : a ∈ offset_range N) :
    |(a : ℝ) / N| ≤ 1 / 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [offset_range, Finset.mem_Icc] at ha
  have h1 : -(N : ℤ) ≤ 2 * a := by omega
  have h2 : 2 * a ≤ (N : ℤ) := by omega
  have h1' : -(N : ℝ) ≤ 2 * a := by exact_mod_cast h1
  have h2' : 2 * (a : ℝ) ≤ N := by exact_mod_cast h2
  rw [abs_le, le_div_iff₀ hN, div_le_iff₀ hN]
  constructor <;> linarith

/-- The symbol `ρ_N` at the least absolute representative, §3.1 [ext:2.1]. -/
private lemma offset_symbol {N : ℕ} [NeZero N] (k : Site N) :
    gridSymbol k = 4 * (N : ℝ) ^ 2 *
      (Real.sin (Real.pi * ((k.1.valMinAbs : ℝ) / N)) ^ 2 +
        Real.sin (Real.pi * ((k.2.valMinAbs : ℝ) / N)) ^ 2) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : ∀ j : ZMod N, Real.sin (Real.pi * j.val / N) ^ 2 =
      Real.sin (Real.pi * ((j.valMinAbs : ℝ) / N)) ^ 2 := by
    intro j
    rw [ZMod.valMinAbs_def_pos]
    split_ifs
    · rw [Int.cast_natCast, mul_div_assoc]
    · have e : Real.pi * ((((j.val : ℤ) - (N : ℤ) : ℤ) : ℝ) / N) =
          Real.pi * j.val / N - Real.pi := by
        push_cast
        field_simp
      rw [e, Real.sin_sub_pi, neg_sq]
  rw [gridSymbol, h, h]

/-- `16|k|² ≤ ρ_N(k) ≤ s_k` and `s_k - ρ_N(k) ≤ C|k|⁴/N²`, for (8.4) [disp:proxy:4]. -/
private lemma offset_sigma {N : ℕ} [NeZero N] (p : ℤ × ℤ) (h1 : |(p.1 : ℝ) / N| ≤ 1 / 2)
    (h2 : |(p.2 : ℝ) / N| ≤ 1 / 2) :
    16 * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ 4 * (N : ℝ) ^ 2 *
        (Real.sin (Real.pi * ((p.1 : ℝ) / N)) ^ 2 +
          Real.sin (Real.pi * ((p.2 : ℝ) / N)) ^ 2) ∧
      4 * (N : ℝ) ^ 2 * (Real.sin (Real.pi * ((p.1 : ℝ) / N)) ^ 2 +
        Real.sin (Real.pi * ((p.2 : ℝ) / N)) ^ 2) ≤ planeSymbol p ∧
      planeSymbol p - 4 * (N : ℝ) ^ 2 * (Real.sin (Real.pi * ((p.1 : ℝ) / N)) ^ 2 +
          Real.sin (Real.pi * ((p.2 : ℝ) / N)) ^ 2) ≤
        4 * Real.pi ^ 4 * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 / (3 * (N : ℝ) ^ 2) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  obtain ⟨a1, a2, a3⟩ := offset_sin_bounds h1
  obtain ⟨b1, b2, b3⟩ := offset_sin_bounds h2
  have hx : (p.1 : ℝ) = N * ((p.1 : ℝ) / N) := by field_simp
  have hy : (p.2 : ℝ) = N * ((p.2 : ℝ) / N) := by field_simp
  unfold planeSymbol
  set x := (p.1 : ℝ) / N
  set y := (p.2 : ℝ) / N
  rw [hx, hy]
  have hM : (0 : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (add_le_add a1 b1) hM
    linear_combination h
  · have h := mul_le_mul_of_nonneg_left (add_le_add a2 b2) hM
    linear_combination h
  · have h4 : x ^ 4 + y ^ 4 ≤ (x ^ 2 + y ^ 2) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg y)]
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ Real.pi ^ 4 / 3)
    have h := mul_le_mul_of_nonneg_left (add_le_add a3 b3) hM
    have h6 := mul_le_mul_of_nonneg_left h5 hM
    have e : 4 * Real.pi ^ 4 * ((N * x) ^ 2 + (N * y) ^ 2) ^ 2 / (3 * (N : ℝ) ^ 2) =
        4 * (N : ℝ) ^ 2 * (Real.pi ^ 4 / 3 * (x ^ 2 + y ^ 2) ^ 2) := by
      field_simp
    rw [e]
    linear_combination h + h6

/-- The mass term of (8.4) [disp:proxy:4] on the grid differs from the series by `C r² / N`. -/
private lemma offset_mass (N : ℕ) [NeZero N] (r : ℝ) :
    |(∑ p ∈ offset_range N ×ˢ offset_range N,
        ((4 * (N : ℝ) ^ 2 * (Real.sin (Real.pi * ((p.1 : ℝ) / N)) ^ 2 +
              Real.sin (Real.pi * ((p.2 : ℝ) / N)) ^ 2)) /
            (r ^ 2 + 4 * (N : ℝ) ^ 2 * (Real.sin (Real.pi * ((p.1 : ℝ) / N)) ^ 2 +
              Real.sin (Real.pi * ((p.2 : ℝ) / N)) ^ 2)) ^ 2 -
          (4 * (N : ℝ) ^ 2 * (Real.sin (Real.pi * ((p.1 : ℝ) / N)) ^ 2 +
            Real.sin (Real.pi * ((p.2 : ℝ) / N)) ^ 2))⁻¹)) - massFinite r| ≤
      5 * r ^ 2 * (∑' p : ℤ × ℤ, (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) *
        Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))⁻¹) / N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set w : ℤ × ℤ → ℝ := fun p => (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) *
    Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))⁻¹ with hwdef
  set G : ℝ → ℝ := fun s => s / (r ^ 2 + s) ^ 2 - s⁻¹ with hGdef
  set σ : ℤ × ℤ → ℝ := fun p => 4 * (N : ℝ) ^ 2 *
    (Real.sin (Real.pi * ((p.1 : ℝ) / N)) ^ 2 + Real.sin (Real.pi * ((p.2 : ℝ) / N)) ^ 2)
    with hσdef
  set K := offset_range N ×ˢ offset_range N with hKdef
  change |(∑ p ∈ K, G (σ p)) - massFinite r| ≤ 5 * r ^ 2 * (∑' p, w p) / N
  have hw0 : ∀ p, 0 ≤ w p := fun p => by positivity
  have hwsum : Summable w := offset_summable_cube
  have hfirst : |(∑ p ∈ K, G (σ p)) - ∑ p ∈ K, G (planeSymbol p)| ≤
      r ^ 2 * (∑' p, w p) / N := by
    have hterm : ∀ p ∈ K, |G (σ p) - G (planeSymbol p)| ≤ r ^ 2 / N * w p := by
      intro p hp
      rw [hKdef, Finset.mem_product] at hp
      obtain ⟨s1, s2, s3⟩ := offset_sigma p (offset_mem hp.1) (offset_mem hp.2)
      rcases eq_or_ne p 0 with rfl | hp0
      · have e1 : σ 0 = 0 := by simp [hσdef]
        have e2 : planeSymbol 0 = 0 := by simp [planeSymbol]
        rw [e1, e2, sub_self, abs_zero]
        exact mul_nonneg (by positivity) (hw0 0)
      have hq1 := offset_one_le hp0
      have hqN : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
        have h : ∀ a : ℤ, a ∈ offset_range N → (a : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 / 4 := by
          intro a ha
          have h := offset_mem ha
          rw [abs_div, abs_of_pos hN, div_le_iff₀ hN] at h
          have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
          rw [sq_abs] at h'
          linarith
        have h1 := h p.1 hp.1
        have h2 := h p.2 hp.2
        nlinarith [sq_nonneg (N : ℝ)]
      set q := (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 with hqdef
      have hq0 : 0 < q := one_pos.trans_le hq1
      have hσq : 16 * q ≤ σ p := s1
      have hσ0 : 0 < σ p := lt_of_lt_of_le (by positivity) hσq
      have h := offset_step (a := r ^ 2) (sq_nonneg r) hσ0 (show σ p ≤ planeSymbol p from s2)
      refine h.trans ?_
      have h3 : (σ p ^ 3)⁻¹ ≤ ((16 * q) ^ 3)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hσq 3)
      have h4 : planeSymbol p - σ p ≤ 4 * Real.pi ^ 4 * q ^ 2 / (3 * (N : ℝ) ^ 2) := s3
      have h5 : 0 ≤ planeSymbol p - σ p := sub_nonneg.mpr s2
      have h6 : 4 * r ^ 2 * (planeSymbol p - σ p) * (σ p ^ 3)⁻¹ ≤
          4 * r ^ 2 * (4 * Real.pi ^ 4 * q ^ 2 / (3 * (N : ℝ) ^ 2)) * ((16 * q) ^ 3)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) h3 (by positivity)
          (by positivity)
      refine h6.trans ?_
      have e : 4 * r ^ 2 * (4 * Real.pi ^ 4 * q ^ 2 / (3 * (N : ℝ) ^ 2)) * ((16 * q) ^ 3)⁻¹ =
          r ^ 2 / ((N : ℝ) ^ 2 * q) * (Real.pi ^ 4 / 768) := by
        field_simp
        ring
      have hπ4 : Real.pi ^ 4 / 768 ≤ 1 := by
        have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 4
        norm_num at h
        linarith
      rw [e]
      refine (mul_le_of_le_one_right (by positivity) hπ4).trans ?_
      have hsq : Real.sqrt q ≤ N := Real.sqrt_le_iff.mpr ⟨hN.le, hqN⟩
      have hsq0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
      have e2 : r ^ 2 / ((N : ℝ) ^ 2 * q) = r ^ 2 / (N : ℝ) ^ 2 * w p * Real.sqrt q := by
        simp only [hwdef, ← hqdef]
        field_simp
      have e3 : r ^ 2 / N * w p = r ^ 2 / (N : ℝ) ^ 2 * w p * N := by
        field_simp
      rw [e2, e3]
      exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (by positivity) (hw0 p))
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (hwsum.sum_le_tsum K fun p _ => hw0 p) (by positivity)
  have hsecond : |(∑ p ∈ K, G (planeSymbol p)) - massFinite r| ≤
      4 * r ^ 2 * (∑' p, w p) / N := by
    set H : ℤ × ℤ → ℝ := fun p => if p ∈ K then G (planeSymbol p) else 0 with hHdef
    have hGsum : Summable fun p => G (planeSymbol p) := offset_summable_term r
    have hHsum : Summable H := summable_of_ne_finset_zero (s := K) fun p hp => ite_eq_right hp
    have hHtsum : ∑' p, H p = ∑ p ∈ K, G (planeSymbol p) := by
      rw [tsum_eq_sum (s := K) fun p hp => ite_eq_right hp]
      exact Finset.sum_congr rfl fun p hp => ite_eq_left hp
    have hF : massFinite r = ∑' p, G (planeSymbol p) := offset_massFinite r
    rw [← hHtsum, hF, ← hHsum.tsum_sub hGsum, ← Real.norm_eq_abs]
    have hbound : ∀ p, ‖H p - G (planeSymbol p)‖ ≤ 4 * r ^ 2 / N * w p := by
      intro p
      rw [Real.norm_eq_abs]
      by_cases hp : p ∈ K
      · rw [show H p = G (planeSymbol p) from ite_eq_left hp, sub_self, abs_zero]
        exact mul_nonneg (by positivity) (hw0 p)
      rw [show H p = 0 from ite_eq_right hp, zero_sub, abs_neg]
      have hfar : (N : ℝ) ^ 2 / 4 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
        have h : ∀ a : ℤ, a ∉ offset_range N → (N : ℝ) ^ 2 / 4 ≤ (a : ℝ) ^ 2 := by
          intro a ha
          rw [offset_range, Finset.mem_Icc] at ha
          have h1 : (N : ℤ) ≤ 2 * a ∨ (N : ℤ) ≤ 2 * (-a) := by omega
          rcases h1 with h1 | h1
          · have h2 : (N : ℝ) ≤ 2 * a := by exact_mod_cast h1
            have h3 := pow_le_pow_left₀ hN.le h2 2
            linarith
          · have h2 : (N : ℝ) ≤ 2 * (-(a : ℝ)) := by exact_mod_cast h1
            have h3 := pow_le_pow_left₀ hN.le h2 2
            linarith
        rw [hKdef, Finset.mem_product, not_and_or] at hp
        rcases hp with hp | hp
        · exact le_add_of_le_of_nonneg (h _ hp) (sq_nonneg _)
        · exact le_add_of_nonneg_of_le (sq_nonneg _) (h _ hp)
      set q := (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 with hqdef
      have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hfar
      have h1 : |G (planeSymbol p)| ≤ 2 * r ^ 2 * (planeSymbol p ^ 2)⁻¹ := offset_term_zero p r
      have h2 : q ≤ planeSymbol p := by
        have e : planeSymbol p = 4 * Real.pi ^ 2 * q := rfl
        rw [e]
        exact le_mul_of_one_le_left hq0.le (by nlinarith [Real.two_le_pi])
      have h3 : (planeSymbol p ^ 2)⁻¹ ≤ (q ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hq0.le h2 2)
      refine h1.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_)
      have hsq : (N : ℝ) / 2 ≤ Real.sqrt q :=
        Real.le_sqrt_of_sq_le (by linarith)
      have hsq0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
      have e2 : 2 * r ^ 2 * (q ^ 2)⁻¹ = 4 * r ^ 2 / N * w p * (N / 2 / Real.sqrt q) := by
        simp only [hwdef, ← hqdef]
        field_simp
        rw [Real.sq_sqrt hq0.le]
        ring
      rw [e2]
      exact mul_le_of_le_one_right (mul_nonneg (by positivity) (hw0 p))
        ((div_le_one hsq0).mpr hsq)
    refine (tsum_of_norm_bounded (hwsum.hasSum.mul_left (4 * r ^ 2 / N)) hbound).trans_eq ?_
    rw [div_mul_eq_mul_div]
  have htri := abs_sub_le (∑ p ∈ K, G (σ p)) (∑ p ∈ K, G (planeSymbol p)) (massFinite r)
  have e : 5 * r ^ 2 * (∑' p, w p) / N =
      r ^ 2 * (∑' p, w p) / N + 4 * r ^ 2 * (∑' p, w p) / N := by ring
  rw [e]
  exact htri.trans (add_le_add hfirst hsecond)

/-! ### Sums over squares of `ℤ²` -/

/-- A symmetric sum of an even function on `ℤ`, for the sum over frequencies in (8.4)
[disp:proxy:4]. -/
private lemma offset_even_sum (g : ℤ → ℝ) (hg : g.Even) (M : ℕ) :
    ∑ a ∈ Finset.Icc (-M : ℤ) M, g a = g 0 + 2 * ∑ i ∈ Finset.range M, g (i + 1 : ℕ) := by
  rw [Finset.sum_Icc_of_even_eq_range hg, Finset.sum_range_succ', nsmul_eq_mul]
  push_cast
  ring

/-- A sum over a square of `ℤ²` of a function even in both variables, split into the origin, the
two axes and the quadrant. -/
private lemma offset_square_sum (F : ℤ → ℤ → ℝ) (h1 : ∀ a b, F (-a) b = F a b)
    (h2 : ∀ a b, F a (-b) = F a b) (M : ℕ) :
    ∑ p ∈ Finset.Icc (-M : ℤ) M ×ˢ Finset.Icc (-M : ℤ) M, F p.1 p.2 =
      F 0 0 + 2 * (∑ i ∈ Finset.range M, F 0 (i + 1 : ℕ)) +
        2 * (∑ i ∈ Finset.range M, F (i + 1 : ℕ) 0) +
        4 * (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, F (i + 1 : ℕ) (j + 1 : ℕ)) := by
  have hin : ∀ a, ∑ b ∈ Finset.Icc (-M : ℤ) M, F a b =
      F a 0 + 2 * ∑ j ∈ Finset.range M, F a (j + 1 : ℕ) :=
    fun a => offset_even_sum (F a) (h2 a) M
  have hout : (fun a => F a 0 + 2 * ∑ j ∈ Finset.range M, F a (j + 1 : ℕ)).Even := fun a => by
    simp only [h1]
  rw [Finset.sum_product]
  simp only [hin]
  rw [offset_even_sum _ hout]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The frequencies of the grid outside the largest symmetric square change a sum by at most `2N`
times the largest term. -/
private lemma offset_rest (N : ℕ) [NeZero N] (f : ℤ × ℤ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p ∈ offset_range N ×ˢ offset_range N, (N : ℤ) ≤ 2 * p.1 ∨ (N : ℤ) ≤ 2 * p.2 →
      |f p| ≤ B) :
    |(∑ p ∈ offset_range N ×ˢ offset_range N, f p) -
      ∑ p ∈ Finset.Icc (-(((N - 1) / 2 : ℕ) : ℤ)) (((N - 1) / 2 : ℕ) : ℤ) ×ˢ
        Finset.Icc (-(((N - 1) / 2 : ℕ) : ℤ)) (((N - 1) / 2 : ℕ) : ℤ), f p| ≤ 2 * N * B := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set M := (N - 1) / 2 with hM
  set J := Finset.Icc (-(M : ℤ)) (M : ℤ) with hJ
  have hsub : J ×ˢ J ⊆ offset_range N ×ˢ offset_range N := by
    have h : J ⊆ offset_range N := by
      intro a ha
      rw [hJ, Finset.mem_Icc] at ha
      rw [offset_range, Finset.mem_Icc]
      omega
    exact Finset.product_subset_product h h
  have hcard : (offset_range N ×ˢ offset_range N \ J ×ˢ J).card ≤ 2 * N := by
    have h1 : (offset_range N).card = N := by
      rw [offset_range, Int.card_Icc]
      omega
    have h2 : J.card = 2 * M + 1 := by
      rw [hJ, Int.card_Icc]
      omega
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_product, Finset.card_product, h1, h2]
    have h3 : N ≤ 2 * M + 2 := by omega
    have h4 : N * N ≤ (2 * M + 1) * (2 * M + 1) + 2 * N := by nlinarith
    omega
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hterm : ∀ p ∈ offset_range N ×ˢ offset_range N \ J ×ˢ J, |f p| ≤ B := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    refine hf p hp.1 ?_
    have h1 := hp.1
    have h2 := hp.2
    rw [Finset.mem_product, offset_range, Finset.mem_Icc, Finset.mem_Icc] at h1
    rw [Finset.mem_product, hJ, Finset.mem_Icc, Finset.mem_Icc] at h2
    omega
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hB
  exact_mod_cast hcard

/-! ### The sum of `|k|⁻²` -/

/-- One side of a square shell, compared with the integral. -/
private lemma offset_row {m : ℕ} (hm : 0 < m) :
    (∀ j : ℕ, (m : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2 ≠ 0) ∧
      Real.pi / 4 * (m : ℝ)⁻¹ - (2 * (m : ℝ) ^ 2)⁻¹ ≤
        ∑ j ∈ Finset.range m, ((m : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ∧
      ∑ j ∈ Finset.range m, ((m : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        Real.pi / 4 * (m : ℝ)⁻¹ := by
  have ha : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨fun j => (add_pos_of_pos_of_nonneg (pow_pos ha 2) (sq_nonneg _)).ne', ?_⟩
  set f : ℝ → ℝ := fun x => ((m : ℝ) ^ 2 + x ^ 2)⁻¹ with hf
  have hanti : AntitoneOn f (Set.Icc 0 (0 + (m : ℝ))) := by
    intro x hx y _ hxy
    have := hx.1
    simp only [hf]
    gcongr
  have hint : ∫ x in (0 : ℝ)..0 + (m : ℝ), f x = Real.pi / 4 * (m : ℝ)⁻¹ := by
    have e : f = fun x : ℝ => ((m : ℝ) ^ 2)⁻¹ * (1 + (x / (m : ℝ)) ^ 2)⁻¹ := by
      funext x
      simp only [hf]
      rw [← mul_inv]
      congr 1
      field_simp
    rw [e, zero_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (fun u : ℝ => (1 + u ^ 2)⁻¹) ha.ne',
      integral_inv_one_add_sq, zero_div, Real.arctan_zero, sub_zero, smul_eq_mul,
      div_self ha.ne', Real.arctan_one]
    field_simp
  have hlo := hanti.integral_le_sum
  have hup := hanti.sum_le_integral
  rw [hint] at hlo hup
  simp only [zero_add] at hlo hup
  have hshift : (∑ i ∈ Finset.range m, f i) + f m =
      (∑ i ∈ Finset.range m, f (i + 1 : ℕ)) + f 0 := by
    have e := (Finset.sum_range_succ (fun i : ℕ => f i) m).symm.trans
      (Finset.sum_range_succ' (fun i : ℕ => f i) m)
    rwa [Nat.cast_zero] at e
  have hf0 : f 0 = ((m : ℝ) ^ 2)⁻¹ := by simp [hf]
  have hfm : f m = (2 * (m : ℝ) ^ 2)⁻¹ := by
    simp only [hf]
    rw [two_mul]
  have hhalf : ((m : ℝ) ^ 2)⁻¹ = 2 * (2 * (m : ℝ) ^ 2)⁻¹ := by
    field_simp
  change Real.pi / 4 * (m : ℝ)⁻¹ - (2 * (m : ℝ) ^ 2)⁻¹ ≤ ∑ j ∈ Finset.range m, f (j + 1 : ℕ) ∧
    ∑ j ∈ Finset.range m, f (j + 1 : ℕ) ≤ Real.pi / 4 * (m : ℝ)⁻¹
  constructor <;> linarith

/-- A square shell of the sum of `|k|⁻²` is `2π / m` up to `O(m⁻²)`, written with the increment of
the logarithm. -/
private lemma offset_shell (M : ℕ) :
    |(4 * (∑ i ∈ Finset.range (M + 1), (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) +
          4 * ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
            (((i + 1 : ℕ) : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) -
        (4 * (∑ i ∈ Finset.range M, (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) +
          4 * ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
            (((i + 1 : ℕ) : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) -
        2 * Real.pi * (Real.log ((M + 1 : ℕ) + 1 : ℝ) - Real.log ((M : ℝ) + 1))| ≤
      (2 + 2 * Real.pi) * (((M + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  set m := M + 1 with hm
  have hm0 : 0 < m := by omega
  have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hMm : (M : ℝ) + 1 = m := by
    rw [hm]
    push_cast
    ring
  set F : ℕ → ℕ → ℝ := fun i j => (((i + 1 : ℕ) : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ with hF
  change |(4 * (∑ i ∈ Finset.range m, (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) +
      4 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, F i j) -
    (4 * (∑ i ∈ Finset.range M, (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) +
      4 * ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, F i j) -
    2 * Real.pi * (Real.log ((m : ℝ) + 1) - Real.log ((M : ℝ) + 1))| ≤
      (2 + 2 * Real.pi) * ((m : ℝ) ^ 2)⁻¹
  have hsymm : ∀ i j, F i j = F j i := fun i j => by
    simp only [hF]
    rw [add_comm]
  set R := ∑ j ∈ Finset.range m, ((m : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ with hR
  have hRM : R = (∑ j ∈ Finset.range M, F M j) + F M M := by
    have e : R = ∑ j ∈ Finset.range m, F M j := Finset.sum_congr rfl fun j _ => by
      simp only [hF, ← hm]
    rw [e, hm, Finset.sum_range_succ]
  have hMM : F M M = (2 * (m : ℝ) ^ 2)⁻¹ := by
    simp only [hF, ← hm]
    rw [two_mul]
  have hdiag : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, F i j =
      (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, F i j) + 2 * R - F M M := by
    rw [hm, Finset.sum_range_succ]
    simp only [Finset.sum_range_succ (F _)]
    rw [Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun i (_ : i ∈ Finset.range M) => hsymm i M), hRM]
    ring
  have haxis : ∑ i ∈ Finset.range m, (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
      (∑ i ∈ Finset.range M, (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) + ((m : ℝ) ^ 2)⁻¹ := by
    rw [hm, Finset.sum_range_succ]
  have hhalf : (2 * (m : ℝ) ^ 2)⁻¹ = ((m : ℝ) ^ 2)⁻¹ / 2 := by
    rw [mul_inv]
    ring
  obtain ⟨-, hlo, hup⟩ := offset_row hm0
  rw [← hR, hhalf] at hlo
  rw [← hR] at hup
  have hlog : Real.log ((m : ℝ) + 1) - Real.log ((M : ℝ) + 1) = Real.log (1 + (m : ℝ)⁻¹) := by
    rw [hMm, ← Real.log_div (by positivity) hmr.ne']
    congr 1
    field_simp
  have hx : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
  have hx2 : ((m : ℝ)⁻¹) ^ 2 = ((m : ℝ) ^ 2)⁻¹ := inv_pow _ _
  have hlup : Real.log (1 + (m : ℝ)⁻¹) ≤ (m : ℝ)⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (m : ℝ)⁻¹ by positivity)
    linarith
  have hllo : (m : ℝ)⁻¹ - ((m : ℝ) ^ 2)⁻¹ ≤ Real.log (1 + (m : ℝ)⁻¹) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + (m : ℝ)⁻¹ by positivity)
    have h2 : (m : ℝ)⁻¹ - ((m : ℝ)⁻¹) ^ 2 ≤ 1 - (1 + (m : ℝ)⁻¹)⁻¹ := by
      have e : 1 - (1 + (m : ℝ)⁻¹)⁻¹ = (m : ℝ)⁻¹ / (1 + (m : ℝ)⁻¹) := by
        field_simp
        ring
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [pow_nonneg hx 3]
    rw [hx2] at h2
    exact h2.trans h
  have hπ := Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left hlup (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have h2 := mul_le_mul_of_nonneg_left hllo (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have h3 : 0 ≤ ((m : ℝ) ^ 2)⁻¹ := by positivity
  have h4 : 0 ≤ Real.pi * ((m : ℝ) ^ 2)⁻¹ := mul_nonneg hπ.le h3
  rw [hlog, hdiag, haxis, hMM, hhalf, abs_le]
  constructor <;> linarith

/-- `Σ_{k ≠ 0} |k|⁻²` over the frequencies of the grid is `2π log N` plus a constant up to
`O(1/N)`, for (8.4) [disp:proxy:4]. -/
private lemma offset_plane : ∃ c : ℝ, ∀ (N : ℕ) [NeZero N],
    |(∑ p ∈ offset_range N ×ˢ offset_range N, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹) -
        2 * Real.pi * Real.log N - c| ≤ (16 + 10 * Real.pi) / N := by
  have hπ := Real.pi_pos
  set Bx : ℕ → ℝ := fun M => 4 * (∑ i ∈ Finset.range M, (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) +
    4 * ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      (((i + 1 : ℕ) : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ with hBx
  set f : ℕ → ℝ := fun M => Bx M - 2 * Real.pi * Real.log ((M : ℝ) + 1) with hf
  set e : ℕ → ℝ := fun M => f (M + 1) - f M with he
  have hbound : ∀ M, |e M| ≤ (2 + 2 * Real.pi) * (((M + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro M
    have h := offset_shell M
    have heq : e M = Bx (M + 1) - Bx M -
        2 * Real.pi * (Real.log ((M + 1 : ℕ) + 1 : ℝ) - Real.log ((M : ℝ) + 1)) := by
      simp only [he, hf]
      ring
    rw [heq]
    exact h
  have hsq : Summable fun M : ℕ => (((M + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr
      (Real.summable_nat_pow_inv.mpr one_lt_two)
  have hesum : Summable e :=
    Summable.of_norm_bounded (hsq.mul_left (2 + 2 * Real.pi)) fun M => by
      rw [Real.norm_eq_abs]
      exact hbound M
  have htel : ∀ M, ∑ m ∈ Finset.range M, e m = f M := by
    intro M
    have h0 : f 0 = 0 := by simp [hf, hBx]
    have h := Finset.sum_range_sub f M
    rwa [h0, sub_zero] at h
  have htail : ∀ M : ℕ, |(∑' m, e m) - ∑ m ∈ Finset.range M, e m| ≤
      (2 + 2 * Real.pi) * (2 / ((M : ℝ) + 1)) := by
    intro M
    have hsplit := hesum.sum_add_tsum_nat_add M
    have h1 : (∑' m, e m) - ∑ m ∈ Finset.range M, e m = ∑' i, e (i + M) := by
      rw [← hsplit, add_sub_cancel_left]
    have hsqM : Summable fun i : ℕ => (((i + M + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      (summable_nat_add_iff (f := fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) M).mpr hsq
    have h2 : ∑' i : ℕ, (((i + M + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 / ((M : ℝ) + 1) := by
      refine Real.tsum_le_of_sum_range_le (fun i => by positivity) fun n => ?_
      have h := sum_Ioo_inv_sq_le (α := ℝ) M (M + n + 1)
      have e1 : Finset.Ioo M (M + n + 1) = Finset.Ico (0 + (M + 1)) (n + (M + 1)) := by
        ext a
        simp only [Finset.mem_Ioo, Finset.mem_Ico]
        omega
      rw [e1, ← Finset.sum_Ico_add' (fun i : ℕ => ((i : ℝ) ^ 2)⁻¹) 0 n (M + 1),
        ← Finset.range_eq_Ico] at h
      simpa only [add_assoc] using h
    rw [h1, ← Real.norm_eq_abs]
    refine (tsum_of_norm_bounded (hsqM.hasSum.mul_left (2 + 2 * Real.pi)) fun i => ?_).trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))
    rw [Real.norm_eq_abs]
    exact hbound (i + M)
  refine ⟨(∑' m, e m) - 2 * Real.pi * Real.log 2, fun N _ => ?_⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set M := (N - 1) / 2 with hM
  have hbox : ∑ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M,
      ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ = Bx M := by
    rw [offset_square_sum (fun a b => ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)⁻¹)
      (fun a b => by simp) (fun a b => by simp)]
    simp only [Int.cast_natCast, Int.cast_zero, zero_pow two_ne_zero, add_zero, zero_add,
      inv_zero, hBx]
    ring
  have hrest := offset_rest N (fun p => ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹)
    (B := 4 / (N : ℝ) ^ 2) (by positivity) fun p _ hfar => by
      have h : ∀ a : ℤ, (N : ℤ) ≤ 2 * a → (N : ℝ) ^ 2 / 4 ≤ (a : ℝ) ^ 2 := by
        intro a ha
        have h2 : (N : ℝ) ≤ 2 * a := by exact_mod_cast ha
        have h3 := pow_le_pow_left₀ hN.le h2 2
        linarith
      have hq : (N : ℝ) ^ 2 / 4 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
        rcases hfar with h1 | h1
        · exact le_add_of_le_of_nonneg (h _ h1) (sq_nonneg _)
        · exact le_add_of_nonneg_of_le (sq_nonneg _) (h _ h1)
      rw [abs_of_nonneg (by positivity), show 4 / (N : ℝ) ^ 2 = ((N : ℝ) ^ 2 / 4)⁻¹ by
        rw [inv_div]]
      exact inv_anti₀ (by positivity) hq
  rw [← hM, hbox] at hrest
  have h8 : 2 * (N : ℝ) * (4 / (N : ℝ) ^ 2) = 8 / N := by
    field_simp
    ring
  rw [h8] at hrest
  have h2M : (N : ℝ) ≤ 2 * ((M : ℝ) + 1) := by
    have h : N ≤ 2 * (M + 1) := by omega
    exact_mod_cast h
  have h2M' : 2 * ((M : ℝ) + 1) ≤ N + 1 := by
    have h : 2 * (M + 1) ≤ N + 1 := by
      have := Nat.pos_of_ne_zero (NeZero.ne N)
      omega
    exact_mod_cast h
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  set x := 2 * ((M : ℝ) + 1) / N with hx
  have hx1 : 1 ≤ x := by
    rw [hx, one_le_div hN]
    exact h2M
  have hxlog : Real.log x = Real.log 2 + Real.log ((M : ℝ) + 1) - Real.log N := by
    rw [hx, Real.log_div (by positivity) hN.ne', Real.log_mul two_ne_zero hM1.ne']
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog1 : Real.log x ≤ 1 / N := by
    refine (Real.log_le_sub_one_of_pos (one_pos.trans_le hx1)).trans ?_
    rw [hx, div_sub_one hN.ne']
    exact div_le_div_of_nonneg_right (by linarith) hN.le
  have htailN : (2 + 2 * Real.pi) * (2 / ((M : ℝ) + 1)) ≤ (8 + 8 * Real.pi) / N := by
    have h : 2 / ((M : ℝ) + 1) ≤ 4 / N := by
      rw [div_le_div_iff₀ hM1 hN]
      linarith
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
    ring
  have h1 := (htail M).trans htailN
  rw [htel M] at h1
  have h2 : 2 * Real.pi * Real.log x ≤ 2 * Real.pi / N := by
    have h := mul_le_mul_of_nonneg_left hlog1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    rwa [mul_one_div] at h
  have h3 : 0 ≤ 2 * Real.pi * Real.log x := mul_nonneg (by positivity) hlog0
  have h4 : (16 + 10 * Real.pi) / N = 8 / N + (8 + 8 * Real.pi) / N + 2 * Real.pi / N := by ring
  obtain ⟨a1, a2⟩ := abs_le.mp hrest
  obtain ⟨b1, b2⟩ := abs_le.mp h1
  have hfM : Bx M = f M + 2 * Real.pi * Real.log ((M : ℝ) + 1) := by
    simp only [hf]
    ring
  have key : (∑ p ∈ offset_range N ×ˢ offset_range N, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹) -
        2 * Real.pi * Real.log N - ((∑' m, e m) - 2 * Real.pi * Real.log 2) =
      ((∑ p ∈ offset_range N ×ˢ offset_range N, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹) - Bx M) -
        ((∑' m, e m) - f M) + 2 * Real.pi * Real.log x := by
    rw [hxlog, hfM]
    ring
  rw [key, h4, abs_le]
  constructor <;> linarith

/-! ### The difference of the symbols `ρ_N` and `s` -/

/-- `Φ(t) = 1/(4 Σ sin² π t_j) - 1/(4π²|t|²)` lies in `[0, 1]` on `[-1/2, 1/2]²` away from
`t = 0`, where both denominators are nonzero. -/
private lemma offset_phi_bounds {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2)
    (ht : 0 < x ^ 2 + y ^ 2) :
    4 * (Real.sin (Real.pi * x) ^ 2 + Real.sin (Real.pi * y) ^ 2) ≠ 0 ∧
      4 * Real.pi ^ 2 * (x ^ 2 + y ^ 2) ≠ 0 ∧
      0 ≤ (4 * (Real.sin (Real.pi * x) ^ 2 + Real.sin (Real.pi * y) ^ 2))⁻¹ -
        (4 * Real.pi ^ 2 * (x ^ 2 + y ^ 2))⁻¹ ∧
      (4 * (Real.sin (Real.pi * x) ^ 2 + Real.sin (Real.pi * y) ^ 2))⁻¹ -
        (4 * Real.pi ^ 2 * (x ^ 2 + y ^ 2))⁻¹ ≤ 1 := by
  obtain ⟨a1, a2, a3⟩ := offset_sin_bounds hx
  obtain ⟨b1, b2, b3⟩ := offset_sin_bounds hy
  have hπ := Real.pi_pos
  set S := Real.sin (Real.pi * x) ^ 2 + Real.sin (Real.pi * y) ^ 2 with hS
  set q := x ^ 2 + y ^ 2 with hq'
  have hSq : 4 * q ≤ S := by linear_combination a1 + b1
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hSq
  have e : (4 * S)⁻¹ - (4 * Real.pi ^ 2 * q)⁻¹ =
      (Real.pi ^ 2 * q - S) / (4 * Real.pi ^ 2 * q * S) := by
    field_simp
  have hF0 : 0 ≤ Real.pi ^ 2 * q - S := by
    have h : S ≤ Real.pi ^ 2 * q := by linear_combination a2 + b2
    linarith
  have hF1 : Real.pi ^ 2 * q - S ≤ Real.pi ^ 4 * q ^ 2 / 3 := by
    have h4 : x ^ 4 + y ^ 4 ≤ q ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg y)]
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ Real.pi ^ 4 / 3)
    have h6 : Real.pi ^ 2 * q - S ≤ Real.pi ^ 4 / 3 * (x ^ 4 + y ^ 4) := by
      linear_combination a3 + b3
    linear_combination h6 + h5
  refine ⟨(mul_pos four_pos hS0).ne', (mul_pos (by positivity) ht).ne', ?_⟩
  rw [e]
  refine ⟨div_nonneg hF0 (by positivity), (div_le_one (by positivity)).mpr ?_⟩
  refine hF1.trans ?_
  have h7 : 4 * Real.pi ^ 2 * q * (4 * q) ≤ 4 * Real.pi ^ 2 * q * S :=
    mul_le_mul_of_nonneg_left hSq (by positivity)
  refine le_trans ?_ h7
  have h8 : Real.pi ^ 2 ≤ 48 := by nlinarith [Real.pi_le_four]
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 * q ^ 2)
  linear_combination h9 / 3

/-- The variation of `π²x² - sin² πx`, which is of fourth order. -/
private lemma offset_quartic_diff {r x y : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) (hy : 0 ≤ y)
    (hyr : y ≤ r) :
    |(Real.pi ^ 2 * x ^ 2 - Real.sin (Real.pi * x) ^ 2) -
        (Real.pi ^ 2 * y ^ 2 - Real.sin (Real.pi * y) ^ 2)| ≤
      2 * Real.pi ^ 4 * r ^ 3 * |x - y| := by
  have key : ∀ u v : ℝ, 0 ≤ v → v ≤ u → u ≤ r →
      |(Real.pi ^ 2 * u ^ 2 - Real.sin (Real.pi * u) ^ 2) -
          (Real.pi ^ 2 * v ^ 2 - Real.sin (Real.pi * v) ^ 2)| ≤
        2 * Real.pi ^ 4 * r ^ 3 * (u - v) := by
    intro u v hv hvu hur
    have hπ := Real.pi_pos
    have hr0 : 0 ≤ r := le_trans hv (hvu.trans hur)
    set a := Real.pi * u - Real.pi * v with ha
    set b := Real.pi * u + Real.pi * v with hb
    have ha0 : 0 ≤ a := by
      rw [ha]
      nlinarith
    have hb0 : 0 ≤ b := by
      have hu : 0 ≤ u := hv.trans hvu
      positivity
    have hid : Real.sin (Real.pi * u) ^ 2 - Real.sin (Real.pi * v) ^ 2 =
        Real.sin a * Real.sin b := by
      rw [ha, hb, Real.sin_sub, Real.sin_add]
      linear_combination (Real.sin (Real.pi * v) ^ 2) * Real.sin_sq_add_cos_sq (Real.pi * u) -
        (Real.sin (Real.pi * u) ^ 2) * Real.sin_sq_add_cos_sq (Real.pi * v)
    have e : (Real.pi ^ 2 * u ^ 2 - Real.sin (Real.pi * u) ^ 2) -
          (Real.pi ^ 2 * v ^ 2 - Real.sin (Real.pi * v) ^ 2) =
        (a - Real.sin a) * b + Real.sin a * (b - Real.sin b) := by
      have h : Real.pi ^ 2 * u ^ 2 - Real.pi ^ 2 * v ^ 2 = a * b := by
        rw [ha, hb]
        ring
      linear_combination h - hid
    have hcube : ∀ z : ℝ, 0 ≤ z → 0 ≤ z - Real.sin z ∧ z - Real.sin z ≤ z ^ 3 / 6 := by
      intro z hz
      refine ⟨sub_nonneg.mpr (Real.sin_le hz), ?_⟩
      rcases hz.eq_or_lt with h0 | h0
      · simp [← h0]
      · have h := Real.sin_gt_sub_cube h0
        linarith
    obtain ⟨c1, c2⟩ := hcube a ha0
    obtain ⟨d1, d2⟩ := hcube b hb0
    have hsa : |Real.sin a| ≤ a := by
      have h := Real.abs_sin_le_abs (x := a)
      rwa [abs_of_nonneg ha0] at h
    have h1 : |(a - Real.sin a) * b + Real.sin a * (b - Real.sin b)| ≤
        a ^ 3 / 6 * b + a * (b ^ 3 / 6) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (mul_nonneg c1 hb0)]
        exact mul_le_mul_of_nonneg_right c2 hb0
      · rw [abs_mul, abs_of_nonneg d1]
        exact mul_le_mul hsa d2 d1 ha0
    have har : a ≤ Real.pi * r := by
      have h : u - v ≤ r := by linarith
      have h' := mul_le_mul_of_nonneg_left h hπ.le
      rw [ha]
      linarith
    have hbr : b ≤ 2 * (Real.pi * r) := by
      have h : u + v ≤ 2 * r := by linarith
      have h' := mul_le_mul_of_nonneg_left h hπ.le
      rw [hb]
      linarith
    have h2 : a ^ 2 ≤ (Real.pi * r) ^ 2 := pow_le_pow_left₀ ha0 har 2
    have h3 : b ^ 2 ≤ (2 * (Real.pi * r)) ^ 2 := pow_le_pow_left₀ hb0 hbr 2
    have h4 : b * (a ^ 2 + b ^ 2) ≤ 2 * (Real.pi * r) * (5 * (Real.pi * r) ^ 2) :=
      mul_le_mul hbr (by linarith) (by positivity) (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h4 ha0
    have h6 : 0 ≤ a * (Real.pi * r) ^ 3 := mul_nonneg ha0 (by positivity)
    have e2 : 2 * Real.pi ^ 4 * r ^ 3 * (u - v) = 2 * (a * (Real.pi * r) ^ 3) := by
      rw [ha]
      ring
    rw [e, e2]
    refine h1.trans ?_
    linear_combination h5 / 6 + h6 / 3
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact key x y hy h hxr
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact key y x hx h hyr

/-- The variation of `Φ` between two points of comparable size `r` is at most `C |t - t'| / r`. -/
private lemma offset_phi_diff {r x y x' y' : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2)
    (hx : 0 ≤ x) (hxr : x ≤ r) (hy : 0 ≤ y) (hyr : y ≤ r)
    (hx' : 0 ≤ x') (hxr' : x' ≤ r) (hy' : 0 ≤ y') (hyr' : y' ≤ r)
    (hm : r / 2 ≤ x ∨ r / 2 ≤ y) (hm' : r / 2 ≤ x' ∨ r / 2 ≤ y') :
    x ^ 2 + y ^ 2 ≠ 0 ∧ x' ^ 2 + y' ^ 2 ≠ 0 ∧
      |((4 * (Real.sin (Real.pi * x) ^ 2 + Real.sin (Real.pi * y) ^ 2))⁻¹ -
          (4 * Real.pi ^ 2 * (x ^ 2 + y ^ 2))⁻¹) -
        ((4 * (Real.sin (Real.pi * x') ^ 2 + Real.sin (Real.pi * y') ^ 2))⁻¹ -
          (4 * Real.pi ^ 2 * (x' ^ 2 + y' ^ 2))⁻¹)| ≤
      (2 * Real.pi ^ 2 + 64 * Real.pi ^ 4 / 3) * (|x - x'| + |y - y'|) / r := by
  have hπ := Real.pi_pos
  have habs : ∀ z : ℝ, 0 ≤ z → z ≤ r → |z| ≤ 1 / 2 := fun z h1 h2 => by
    rw [abs_of_nonneg h1]
    exact h2.trans hr
  have hsize : ∀ u v : ℝ, 0 ≤ u → u ≤ r → 0 ≤ v → v ≤ r → (r / 2 ≤ u ∨ r / 2 ≤ v) →
      r ^ 2 / 4 ≤ u ^ 2 + v ^ 2 ∧ u ^ 2 + v ^ 2 ≤ 2 * r ^ 2 := by
    intro u v hu hur hv hvr h
    have h1 := pow_le_pow_left₀ hu hur 2
    have h2 := pow_le_pow_left₀ hv hvr 2
    refine ⟨?_, by linarith⟩
    rcases h with h | h
    · have h3 := pow_le_pow_left₀ (by positivity) h 2
      nlinarith [sq_nonneg v]
    · have h3 := pow_le_pow_left₀ (by positivity) h 2
      nlinarith [sq_nonneg u]
  have hmain : ∀ u v : ℝ, 0 ≤ u → u ≤ r → 0 ≤ v → v ≤ r → (r / 2 ≤ u ∨ r / 2 ≤ v) →
      let q := u ^ 2 + v ^ 2
      let S := Real.sin (Real.pi * u) ^ 2 + Real.sin (Real.pi * v) ^ 2
      (4 * S)⁻¹ - (4 * Real.pi ^ 2 * q)⁻¹ = (Real.pi ^ 2 * q - S) / (4 * Real.pi ^ 2 * (q * S)) ∧
        r ^ 4 / 4 ≤ q * S ∧ S ≤ Real.pi ^ 2 * q ∧ 0 ≤ S ∧
        0 ≤ Real.pi ^ 2 * q - S ∧ Real.pi ^ 2 * q - S ≤ 2 * Real.pi ^ 4 * r ^ 4 / 3 := by
    intro u v hu hur hv hvr h q S
    obtain ⟨a1, a2, a3⟩ := offset_sin_bounds (habs u hu hur)
    obtain ⟨b1, b2, b3⟩ := offset_sin_bounds (habs v hv hvr)
    obtain ⟨hq1, -⟩ := hsize u v hu hur hv hvr h
    have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq1
    have hSq : 4 * q ≤ S := by
      simp only [q, S]
      linear_combination a1 + b1
    have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hSq
    have hSup : S ≤ Real.pi ^ 2 * q := by
      simp only [q, S]
      linear_combination a2 + b2
    refine ⟨by field_simp, ?_, hSup, hS0.le, by linarith, ?_⟩
    · have h1 : r ^ 2 / 4 * r ^ 2 ≤ q * S :=
        mul_le_mul hq1 (by
          have h2 : r ^ 2 / 4 ≤ q := hq1
          linarith) (by positivity) hq0.le
      linear_combination h1
    · have h4 := pow_le_pow_left₀ hu hur 4
      have h5 := pow_le_pow_left₀ hv hvr 4
      have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 h5)
        (by positivity : (0 : ℝ) ≤ Real.pi ^ 4 / 3)
      have h7 : Real.pi ^ 2 * q - S ≤ Real.pi ^ 4 / 3 * (u ^ 4 + v ^ 4) := by
        simp only [q, S]
        linear_combination a3 + b3
      linear_combination h7 + h6
  obtain ⟨e1, p1, s1, s01, f01, -⟩ := hmain x y hx hxr hy hyr hm
  obtain ⟨e2, p2, -, s02, f02, f12⟩ := hmain x' y' hx' hxr' hy' hyr' hm'
  obtain ⟨-, q1⟩ := hsize x y hx hxr hy hyr hm
  obtain ⟨-, q2⟩ := hsize x' y' hx' hxr' hy' hyr' hm'
  set q := x ^ 2 + y ^ 2 with hq
  set q' := x' ^ 2 + y' ^ 2 with hq'
  set S := Real.sin (Real.pi * x) ^ 2 + Real.sin (Real.pi * y) ^ 2 with hS
  set S' := Real.sin (Real.pi * x') ^ 2 + Real.sin (Real.pi * y') ^ 2 with hS'
  set δ := |x - x'| + |y - y'| with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hF : |(Real.pi ^ 2 * q - S) - (Real.pi ^ 2 * q' - S')| ≤
      2 * Real.pi ^ 4 * r ^ 3 * δ := by
    have h1 := offset_quartic_diff hx hxr hx' hxr'
    have h2 := offset_quartic_diff hy hyr hy' hyr'
    have e : (Real.pi ^ 2 * q - S) - (Real.pi ^ 2 * q' - S') =
        ((Real.pi ^ 2 * x ^ 2 - Real.sin (Real.pi * x) ^ 2) -
          (Real.pi ^ 2 * x' ^ 2 - Real.sin (Real.pi * x') ^ 2)) +
        ((Real.pi ^ 2 * y ^ 2 - Real.sin (Real.pi * y) ^ 2) -
          (Real.pi ^ 2 * y' ^ 2 - Real.sin (Real.pi * y') ^ 2)) := by
      simp only [hq, hq', hS, hS']
      ring
    rw [e, hδ, mul_add]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hsin : ∀ u v : ℝ, 0 ≤ u → u ≤ r → 0 ≤ v → v ≤ r →
      |Real.sin (Real.pi * u) ^ 2 - Real.sin (Real.pi * v) ^ 2| ≤
        2 * Real.pi ^ 2 * r * |u - v| := by
    intro u v hu hur hv hvr
    have hid : Real.sin (Real.pi * u) ^ 2 - Real.sin (Real.pi * v) ^ 2 =
        Real.sin (Real.pi * u - Real.pi * v) * Real.sin (Real.pi * u + Real.pi * v) := by
      rw [Real.sin_sub, Real.sin_add]
      linear_combination (Real.sin (Real.pi * v) ^ 2) * Real.sin_sq_add_cos_sq (Real.pi * u) -
        (Real.sin (Real.pi * u) ^ 2) * Real.sin_sq_add_cos_sq (Real.pi * v)
    have h1 : |Real.sin (Real.pi * u - Real.pi * v)| ≤ Real.pi * |u - v| := by
      refine Real.abs_sin_le_abs.trans (le_of_eq ?_)
      rw [← mul_sub, abs_mul, abs_of_pos hπ]
    have h2 : |Real.sin (Real.pi * u + Real.pi * v)| ≤ 2 * (Real.pi * r) := by
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_of_nonneg (by positivity)]
      have h := mul_le_mul_of_nonneg_left (show u + v ≤ 2 * r by linarith) hπ.le
      linarith
    rw [hid, abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  have hSd : |S' - S| ≤ 2 * Real.pi ^ 2 * r * δ := by
    have h1 := hsin x x' hx hxr hx' hxr'
    have h2 := hsin y y' hy hyr hy' hyr'
    have e : S' - S = -((Real.sin (Real.pi * x) ^ 2 - Real.sin (Real.pi * x') ^ 2) +
        (Real.sin (Real.pi * y) ^ 2 - Real.sin (Real.pi * y') ^ 2)) := by
      simp only [hS, hS']
      ring
    rw [e, abs_neg, hδ, mul_add]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hsqd : ∀ u v : ℝ, 0 ≤ u → u ≤ r → 0 ≤ v → v ≤ r → |u ^ 2 - v ^ 2| ≤ 2 * r * |u - v| := by
    intro u v hu hur hv hvr
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hu hv)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hqd : |q' - q| ≤ 2 * r * δ := by
    have h1 := hsqd x x' hx hxr hx' hxr'
    have h2 := hsqd y y' hy hyr hy' hyr'
    have e : q' - q = -((x ^ 2 - x' ^ 2) + (y ^ 2 - y' ^ 2)) := by
      simp only [hq, hq']
      ring
    rw [e, abs_neg, hδ, mul_add]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hq0' : 0 ≤ q' := by positivity
  have hP : |q' * S' - q * S| ≤ 8 * Real.pi ^ 2 * r ^ 3 * δ := by
    have e : q' * S' - q * S = q' * (S' - S) + S * (q' - q) := by ring
    have h1 : |q' * (S' - S)| ≤ 2 * r ^ 2 * (2 * Real.pi ^ 2 * r * δ) := by
      rw [abs_mul, abs_of_nonneg hq0']
      exact mul_le_mul q2 hSd (abs_nonneg _) (by positivity)
    have h2 : |S * (q' - q)| ≤ Real.pi ^ 2 * (2 * r ^ 2) * (2 * r * δ) := by
      rw [abs_mul, abs_of_nonneg s01]
      exact mul_le_mul (s1.trans (mul_le_mul_of_nonneg_left q1 (by positivity))) hqd
        (abs_nonneg _) (by positivity)
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    ring
  have hr4 : 0 < r ^ 4 / 4 := by positivity
  have hP0 : 0 < q * S := lt_of_lt_of_le hr4 p1
  have hP0' : 0 < q' * S' := lt_of_lt_of_le hr4 p2
  set F := Real.pi ^ 2 * q - S with hFdef
  set F' := Real.pi ^ 2 * q' - S' with hFdef'
  set P := q * S with hPdef
  set P' := q' * S' with hPdef'
  have hdecomp : F / (4 * Real.pi ^ 2 * P) - F' / (4 * Real.pi ^ 2 * P') =
      (F - F') / (4 * Real.pi ^ 2 * P) +
        F' * (P' - P) / (4 * Real.pi ^ 2 * P * P') := by
    have := hP0.ne'
    have := hP0'.ne'
    have := hπ.ne'
    field_simp
    ring
  have hT1 : |(F - F') / (4 * Real.pi ^ 2 * P)| ≤ 2 * Real.pi ^ 2 * δ / r := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi ^ 2 * P)]
    have h : 2 * Real.pi ^ 2 * δ / r =
        2 * Real.pi ^ 4 * r ^ 3 * δ / (4 * Real.pi ^ 2 * (r ^ 4 / 4)) := by
      field_simp
    rw [h]
    exact div_le_div₀ (by positivity) hF (by positivity)
      (mul_le_mul_of_nonneg_left p1 (by positivity))
  have hT2 : |F' * (P' - P) / (4 * Real.pi ^ 2 * P * P')| ≤ 64 * Real.pi ^ 4 / 3 * δ / r := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi ^ 2 * P * P'), abs_mul,
      abs_of_nonneg f02]
    have h : 64 * Real.pi ^ 4 / 3 * δ / r =
        2 * Real.pi ^ 4 * r ^ 4 / 3 * (8 * Real.pi ^ 2 * r ^ 3 * δ) /
          (4 * Real.pi ^ 2 * (r ^ 4 / 4) * (r ^ 4 / 4)) := by
      field_simp
      ring
    rw [h]
    exact div_le_div₀ (by positivity) (mul_le_mul f12 hP (abs_nonneg _) (by positivity))
      (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left p1 (by positivity)) p2 hr4.le
        (by positivity))
  have hq1 := (hsize x y hx hxr hy hyr hm).1
  have hq2 := (hsize x' y' hx' hxr' hy' hyr' hm').1
  have hr2 : 0 < r ^ 2 / 4 := by positivity
  refine ⟨(lt_of_lt_of_le hr2 hq1).ne', (lt_of_lt_of_le hr2 hq2).ne', ?_⟩
  rw [e1, e2, hdecomp]
  refine (abs_add_le _ _).trans ((add_le_add hT1 hT2).trans (le_of_eq ?_))
  ring

/-! ### The Riemann sum -/

/-- `Σ_{i,j < M} (max(i,j) + 1)⁻¹ ≤ 2M`, the count of square shells. -/
private lemma offset_max_sum (M : ℕ) : (∀ k : ℕ, (k : ℝ) + 1 ≠ 0) ∧
    ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, (((max i j : ℕ) : ℝ) + 1)⁻¹ ≤ 2 * M := by
  refine ⟨fun k => Nat.cast_add_one_ne_zero k, ?_⟩
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : ∀ i ∈ Finset.range M, (((max i M : ℕ) : ℝ) + 1)⁻¹ = ((M : ℝ) + 1)⁻¹ := by
      intro i hi
      rw [max_eq_right (Finset.mem_range.mp hi).le]
    have h2 : ∀ j ∈ Finset.range M, (((max M j : ℕ) : ℝ) + 1)⁻¹ = ((M : ℝ) + 1)⁻¹ := by
      intro j hj
      rw [max_eq_left (Finset.mem_range.mp hj).le]
    rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_succ (fun j => (((max _ j : ℕ) : ℝ) + 1)⁻¹)]
    rw [Finset.sum_add_distrib, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, max_self,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h3 : (M : ℝ) * ((M : ℝ) + 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    have h4 : (M : ℝ) * ((M : ℝ) + 1)⁻¹ + ((M : ℝ) + 1)⁻¹ = 1 := by
      field_simp
    rw [Nat.cast_succ]
    linarith

/-- The Riemann sum of a bounded function on the quadrant `[0, 1/2]²` whose oscillation on the
cell `(i, j)` is at most `K / (max(i,j) + 1)` differs from its integral by `O(1/N)`. -/
private lemma offset_riemann (G : ℝ × ℝ → ℝ) (hG : Measurable G) {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2) ×ˢ Set.Ioc (0 : ℝ) (1 / 2), 0 ≤ G t ∧ G t ≤ 1)
    (N : ℕ) [NeZero N]
    (hcell : ∀ i j : ℕ, i < (N - 1) / 2 → j < (N - 1) / 2 →
      ∀ t ∈ Set.Ioc ((i : ℝ) / N) (((i : ℝ) + 1) / N) ×ˢ
          Set.Ioc ((j : ℝ) / N) (((j : ℝ) + 1) / N),
        |G (((i : ℝ) + 1) / N, ((j : ℝ) + 1) / N) - G t| ≤ K / (((max i j : ℕ) : ℝ) + 1)) :
    |((N : ℝ) ^ 2)⁻¹ * (∑ i ∈ Finset.range ((N - 1) / 2), ∑ j ∈ Finset.range ((N - 1) / 2),
          G (((i : ℝ) + 1) / N, ((j : ℝ) + 1) / N)) -
        ∫ t in Set.Ioc (0 : ℝ) (1 / 2) ×ˢ Set.Ioc (0 : ℝ) (1 / 2), G t| ≤
      (2 * K + 1) / N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set M := (N - 1) / 2 with hM
  have hMup : (M : ℝ) / N ≤ 1 / 2 := by
    have h : 2 * M ≤ N := by omega
    have h' : 2 * (M : ℝ) ≤ N := by exact_mod_cast h
    rw [div_le_iff₀ hN]
    linarith
  have hMlo : 1 / 2 - (M : ℝ) / N ≤ 1 / N := by
    have h : N ≤ 2 * M + 2 := by omega
    have h' : (N : ℝ) ≤ 2 * M + 2 := by exact_mod_cast h
    have e : (1 : ℝ) / 2 - M / N = ((N : ℝ) - 2 * M) / 2 / N := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hN.le
  have hM0 : 0 ≤ (M : ℝ) / N := by positivity
  set big := Set.Ioc (0 : ℝ) (1 / 2) ×ˢ Set.Ioc (0 : ℝ) (1 / 2) with hbig
  set small := Set.Ioc (0 : ℝ) ((M : ℝ) / N) ×ˢ Set.Ioc (0 : ℝ) ((M : ℝ) / N) with hsmall
  set cell : ℕ × ℕ → Set (ℝ × ℝ) := fun p =>
    Set.Ioc ((p.1 : ℝ) / N) (((p.1 : ℝ) + 1) / N) ×ˢ
      Set.Ioc ((p.2 : ℝ) / N) (((p.2 : ℝ) + 1) / N) with hcelldef
  have hvol : ∀ a b c d : ℝ, a ≤ b → c ≤ d →
      volume.real (Set.Ioc a b ×ˢ Set.Ioc c d) = (b - a) * (d - c) := by
    intro a b c d h1 h2
    rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioc_of_le h1,
      Real.volume_real_Ioc_of_le h2]
  have hfin : ∀ a b c d : ℝ, volume (Set.Ioc a b ×ˢ Set.Ioc c d) < ⊤ := by
    intro a b c d
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hbigm : MeasurableSet big := measurableSet_Ioc.prod measurableSet_Ioc
  have hsmallm : MeasurableSet small := measurableSet_Ioc.prod measurableSet_Ioc
  have hsub : small ⊆ big :=
    Set.prod_mono (Set.Ioc_subset_Ioc_right hMup) (Set.Ioc_subset_Ioc_right hMup)
  have hint : IntegrableOn G big := by
    refine Measure.integrableOn_of_bounded (M := 1) (hfin _ _ _ _).ne hG.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hbigm] with t ht
    obtain ⟨h1, h2⟩ := hbd t ht
    rwa [Real.norm_eq_abs, abs_of_nonneg h1]
  have hunion1 : ∀ x : ℝ, x ∈ Set.Ioc (0 : ℝ) ((M : ℝ) / N) ↔
      ∃ i < M, x ∈ Set.Ioc ((i : ℝ) / N) (((i : ℝ) + 1) / N) := by
    intro x
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : 0 < (N : ℝ) * x := mul_pos hN h1
      have h4 : (N : ℝ) * x ≤ M := by
        rw [le_div_iff₀ hN] at h2
        linarith
      set c := ⌈(N : ℝ) * x⌉₊ with hc
      have hc0 : 0 < c := Nat.ceil_pos.mpr h3
      have hcM : c ≤ M := Nat.ceil_le.mpr h4
      have h5 : (N : ℝ) * x ≤ c := Nat.le_ceil _
      have h6 : (c : ℝ) < N * x + 1 := Nat.ceil_lt_add_one h3.le
      have h7 : (((c - 1 : ℕ)) : ℝ) = (c : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
      refine ⟨c - 1, by omega, ?_, ?_⟩
      · rw [h7, div_lt_iff₀ hN]
        linarith
      · rw [h7, sub_add_cancel, le_div_iff₀ hN]
        linarith
    · rintro ⟨i, hi, h1, h2⟩
      refine ⟨lt_of_le_of_lt (by positivity) h1, h2.trans ?_⟩
      have h3 : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi
      exact div_le_div_of_nonneg_right h3 hN.le
  have hunion : ⋃ p ∈ Finset.range M ×ˢ Finset.range M, cell p = small := by
    ext ⟨x, y⟩
    simp only [Set.mem_iUnion, hsmall, hcelldef, Set.mem_prod, hunion1, Finset.mem_product,
      Finset.mem_range, exists_prop, Prod.exists]
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, h1, h2⟩
      exact ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩
    · rintro ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩
      exact ⟨i, j, ⟨hi, hj⟩, h1, h2⟩
  have hdisj1 : ∀ i j : ℕ, i ≠ j → Disjoint
      (Set.Ioc ((i : ℝ) / N) (((i : ℝ) + 1) / N))
      (Set.Ioc ((j : ℝ) / N) (((j : ℝ) + 1) / N)) := by
    have key : ∀ i j : ℕ, i < j → Disjoint
        (Set.Ioc ((i : ℝ) / N) (((i : ℝ) + 1) / N))
        (Set.Ioc ((j : ℝ) / N) (((j : ℝ) + 1) / N)) := by
      intro i j h
      refine Set.disjoint_left.mpr fun x hx hx' => ?_
      have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact absurd (hx'.1.trans_le hx.2) (not_lt.mpr (div_le_div_of_nonneg_right h' hN.le))
    intro i j h
    rcases Nat.lt_or_gt_of_ne h with h | h
    · exact key i j h
    · exact (key j i h).symm
  have hcellm : ∀ p, MeasurableSet (cell p) := fun p => measurableSet_Ioc.prod measurableSet_Ioc
  have hcellsub : ∀ p ∈ Finset.range M ×ˢ Finset.range M, cell p ⊆ small := by
    intro p hp
    rw [← hunion]
    exact Set.subset_biUnion_of_mem (u := cell) (Finset.mem_coe.mpr hp)
  have hsum : ∫ t in small, G t =
      ∑ p ∈ Finset.range M ×ˢ Finset.range M, ∫ t in cell p, G t := by
    rw [← hunion]
    refine integral_biUnion_finset _ (fun p _ => hcellm p) ?_
      (fun p hp => hint.mono_set ((hcellsub p hp).trans hsub))
    intro a _ b _ hab
    have h : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
      rw [← not_and_or]
      exact fun h => hab (Prod.ext h.1 h.2)
    rcases h with h | h
    · exact Set.disjoint_prod.mpr (Or.inl (hdisj1 _ _ h))
    · exact Set.disjoint_prod.mpr (Or.inr (hdisj1 _ _ h))
  have hterm : ∀ p ∈ Finset.range M ×ˢ Finset.range M,
      |((N : ℝ) ^ 2)⁻¹ * G (((p.1 : ℝ) + 1) / N, ((p.2 : ℝ) + 1) / N) - ∫ t in cell p, G t| ≤
        K * ((N : ℝ) ^ 2)⁻¹ * (((max p.1 p.2 : ℕ) : ℝ) + 1)⁻¹ := by
    intro p hp
    have hp' := Finset.mem_product.mp hp
    have hle : ∀ a : ℕ, (a : ℝ) / N ≤ ((a : ℝ) + 1) / N := fun a =>
      div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hN.le
    have hv : volume.real (cell p) = ((N : ℝ) ^ 2)⁻¹ := by
      simp only [hcelldef]
      rw [hvol _ _ _ _ (hle _) (hle _)]
      field_simp
      ring
    have hint' : IntegrableOn G (cell p) := hint.mono_set ((hcellsub p hp).trans hsub)
    have hconst : IntegrableOn (fun _ : ℝ × ℝ => G (((p.1 : ℝ) + 1) / N, ((p.2 : ℝ) + 1) / N))
        (cell p) := integrableOn_const (hfin _ _ _ _).ne
    have e : ((N : ℝ) ^ 2)⁻¹ * G (((p.1 : ℝ) + 1) / N, ((p.2 : ℝ) + 1) / N) -
        ∫ t in cell p, G t =
        ∫ t in cell p, (G (((p.1 : ℝ) + 1) / N, ((p.2 : ℝ) + 1) / N) - G t) := by
      rw [integral_sub hconst hint', setIntegral_const, hv, smul_eq_mul]
    rw [e, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := K / (((max p.1 p.2 : ℕ) : ℝ) + 1))
      (hfin _ _ _ _) fun t ht => ?_).trans (le_of_eq ?_)
    · rw [Real.norm_eq_abs]
      exact hcell p.1 p.2 (Finset.mem_range.mp hp'.1) (Finset.mem_range.mp hp'.2) t ht
    · rw [hv]
      ring
  have hmain : |((N : ℝ) ^ 2)⁻¹ * (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      G (((i : ℝ) + 1) / N, ((j : ℝ) + 1) / N)) - ∫ t in small, G t| ≤ K / N := by
    rw [hsum, ← Finset.sum_product' (Finset.range M) (Finset.range M)
      (fun i j : ℕ => G (((i : ℝ) + 1) / N, ((j : ℝ) + 1) / N)), Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_product' (Finset.range M) (Finset.range M)
      (fun i j : ℕ => (((max i j : ℕ) : ℝ) + 1)⁻¹)]
    refine (mul_le_mul_of_nonneg_left (offset_max_sum M).2
      (mul_nonneg hK (by positivity))).trans ?_
    have e : K * ((N : ℝ) ^ 2)⁻¹ * (2 * M) = K / N * (2 * ((M : ℝ) / N)) := by
      field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have hedge : |(∫ t in small, G t) - ∫ t in big, G t| ≤ 1 / N := by
    have e : (∫ t in big, G t) - ∫ t in small, G t = ∫ t in big \ small, G t :=
      (setIntegral_sdiff hsmallm hint hsub).symm
    rw [abs_sub_comm, e, ← Real.norm_eq_abs]
    have hfin' : volume (big \ small) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) (hfin _ _ _ _)
    refine (norm_setIntegral_le_of_norm_le_const (C := 1) hfin' fun t ht => ?_).trans ?_
    · obtain ⟨h1, h2⟩ := hbd t ht.1
      rwa [Real.norm_eq_abs, abs_of_nonneg h1]
    have h : volume.real (big \ small) = volume.real big - volume.real small :=
      measureReal_sdiff hsub hsmallm (hfin _ _ _ _).ne
    have h1 : volume.real big = 1 / 4 := by
      rw [hbig, hvol _ _ _ _ (by norm_num) (by norm_num)]
      norm_num
    have h2 : volume.real small = (M : ℝ) / N * ((M : ℝ) / N) := by
      rw [hsmall, hvol _ _ _ _ hM0 hM0]
      ring
    rw [one_mul, h, h1, h2]
    have h3 : (1 : ℝ) / 4 - (M : ℝ) / N * ((M : ℝ) / N) =
        (1 / 2 - (M : ℝ) / N) * (1 / 2 + (M : ℝ) / N) := by ring
    rw [h3]
    refine le_trans ?_ hMlo
    exact mul_le_of_le_one_right (by linarith) (by linarith)
  have htri := abs_sub_le (((N : ℝ) ^ 2)⁻¹ * (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      G (((i : ℝ) + 1) / N, ((j : ℝ) + 1) / N))) (∫ t in small, G t) (∫ t in big, G t)
  refine htri.trans ((add_le_add hmain hedge).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hN.le

/-- `Σ_{k ≠ 0} (ρ_N(k)⁻¹ - s_k⁻¹)` converges with rate `1/N`, for (8.4) [disp:proxy:4]. -/
private lemma offset_lattice : ∃ c C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N],
    |(∑ p ∈ offset_range N ×ˢ offset_range N,
        ((4 * (N : ℝ) ^ 2 * (Real.sin (Real.pi * ((p.1 : ℝ) / N)) ^ 2 +
            Real.sin (Real.pi * ((p.2 : ℝ) / N)) ^ 2))⁻¹ - (planeSymbol p)⁻¹)) - c| ≤ C / N := by
  set Φ : ℝ × ℝ → ℝ := fun t =>
    (4 * (Real.sin (Real.pi * t.1) ^ 2 + Real.sin (Real.pi * t.2) ^ 2))⁻¹ -
      (4 * Real.pi ^ 2 * (t.1 ^ 2 + t.2 ^ 2))⁻¹ with hΦ
  have hΦm : Measurable Φ := by
    rw [hΦ]
    fun_prop
  set L := 2 * Real.pi ^ 2 + 64 * Real.pi ^ 4 / 3 with hL
  have hL0 : 0 ≤ L := by positivity
  set I := ∫ t in Set.Ioc (0 : ℝ) (1 / 2) ×ˢ Set.Ioc (0 : ℝ) (1 / 2), Φ t with hI
  have hbd : ∀ x y : ℝ, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 → 0 ≤ Φ (x, y) ∧ Φ (x, y) ≤ 1 := by
    intro x y hx hy
    have hq0 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    rcases hq0.eq_or_lt with h | h
    · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg x) (sq_nonneg y)).mp h.symm
      rw [sq_eq_zero_iff] at h1 h2
      subst h1 h2
      simp [hΦ]
    · exact (offset_phi_bounds hx hy h).2.2
  refine ⟨4 * I, 4 * (2 * (2 * L + 1) + 1) + 4, by positivity, fun N _ => ?_⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set M := (N - 1) / 2 with hM
  have h2M : 2 * (M : ℝ) ≤ N := by
    have h : 2 * M ≤ N := by omega
    exact_mod_cast h
  set F : ℤ → ℤ → ℝ := fun a b => ((N : ℝ) ^ 2)⁻¹ * Φ ((a : ℝ) / N, (b : ℝ) / N) with hF
  have hterm : ∀ p : ℤ × ℤ, (4 * (N : ℝ) ^ 2 * (Real.sin (Real.pi * ((p.1 : ℝ) / N)) ^ 2 +
      Real.sin (Real.pi * ((p.2 : ℝ) / N)) ^ 2))⁻¹ - (planeSymbol p)⁻¹ = F p.1 p.2 := by
    intro p
    have e : planeSymbol p = (N : ℝ) ^ 2 *
        (4 * Real.pi ^ 2 * (((p.1 : ℝ) / N) ^ 2 + ((p.2 : ℝ) / N) ^ 2)) := by
      unfold planeSymbol
      field_simp
    simp only [hF, hΦ]
    rw [e, mul_sub, ← mul_inv, ← mul_inv]
    congr 2
    ring
  rw [Finset.sum_congr rfl fun p _ => hterm p]
  have hFbd : ∀ p ∈ offset_range N ×ˢ offset_range N, |F p.1 p.2| ≤ ((N : ℝ) ^ 2)⁻¹ := by
    intro p hp
    rw [Finset.mem_product] at hp
    obtain ⟨h1, h2⟩ := hbd _ _ (offset_mem hp.1) (offset_mem hp.2)
    simp only [hF]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹), abs_of_nonneg h1]
    exact mul_le_of_le_one_right (by positivity) h2
  have hrest := offset_rest N (fun p => F p.1 p.2) (B := ((N : ℝ) ^ 2)⁻¹) (by positivity)
    fun p hp _ => hFbd p hp
  rw [← hM] at hrest
  have h2N : 2 * (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ = 2 / N := by
    field_simp
  rw [h2N] at hrest
  have hodd : ∀ x y : ℝ, Φ (-x, y) = Φ (x, y) ∧ Φ (x, -y) = Φ (x, y) := by
    intro x y
    simp only [hΦ, mul_neg, Real.sin_neg, neg_sq, and_self]
  have hsq := offset_square_sum F
    (fun a b => by
      simp only [hF, Int.cast_neg, neg_div]
      rw [(hodd _ _).1])
    (fun a b => by
      simp only [hF, Int.cast_neg, neg_div]
      rw [(hodd _ _).2]) M
  have h00 : F 0 0 = 0 := by simp [hF, hΦ]
  set Q := ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
    Φ (((i : ℝ) + 1) / N, ((j : ℝ) + 1) / N) with hQ
  have hquad : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, F (i + 1 : ℕ) (j + 1 : ℕ) =
      ((N : ℝ) ^ 2)⁻¹ * Q := by
    simp only [hQ, Finset.mul_sum, hF]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rfl
  have haxis : ∀ g : ℕ → ℤ × ℤ, (∀ i < M, g i ∈ offset_range N ×ˢ offset_range N) →
      |∑ i ∈ Finset.range M, F (g i).1 (g i).2| ≤ (M : ℝ) * ((N : ℝ) ^ 2)⁻¹ := by
    intro g hg
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi =>
      hFbd _ (hg i (Finset.mem_range.mp hi))).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmemr : ∀ i < M, (((i + 1 : ℕ)) : ℤ) ∈ offset_range N := by
    intro i hi
    rw [offset_range, Finset.mem_Icc]
    omega
  have hmem0 : (0 : ℤ) ∈ offset_range N := by
    rw [offset_range, Finset.mem_Icc]
    omega
  have hax1 := haxis (fun i => (0, ((i + 1 : ℕ) : ℤ)))
    fun i hi => Finset.mem_product.mpr ⟨hmem0, hmemr i hi⟩
  have hax2 := haxis (fun i => (((i + 1 : ℕ) : ℤ), 0))
    fun i hi => Finset.mem_product.mpr ⟨hmemr i hi, hmem0⟩
  have hax : (M : ℝ) * ((N : ℝ) ^ 2)⁻¹ ≤ 1 / 2 / N := by
    have e : (M : ℝ) * ((N : ℝ) ^ 2)⁻¹ = (M : ℝ) / N / N := by
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hN.le
    rw [div_le_iff₀ hN]
    linarith
  have hri : |((N : ℝ) ^ 2)⁻¹ * Q - I| ≤ (2 * (2 * L + 1) + 1) / N := by
    refine offset_riemann Φ hΦm (K := 2 * L + 1) (by positivity) (fun t ht => ?_) N
      fun i j hi hj t ht => ?_
    · have h : ∀ z ∈ Set.Ioc (0 : ℝ) (1 / 2), |z| ≤ 1 / 2 := fun z hz => by
        rw [abs_of_pos hz.1]
        exact hz.2
      exact hbd _ _ (h _ ht.1) (h _ ht.2)
    rw [← hM] at hi hj
    obtain ⟨⟨t1, t2⟩, t3, t4⟩ := ht
    set n := max i j with hn
    have hnM : n < M := max_lt hi hj
    have hin : (i : ℝ) ≤ n := by exact_mod_cast le_max_left i j
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast le_max_right i j
    have hnr : (((n : ℝ) + 1) / N) ≤ 1 / 2 := by
      have h : 2 * (n + 1) ≤ N := by omega
      have h' : 2 * ((n : ℝ) + 1) ≤ N := by exact_mod_cast h
      rw [div_le_iff₀ hN]
      linarith
    have hr : ∀ k : ℕ, k ≤ n → ((k : ℝ) + 1) / N ≤ ((n : ℝ) + 1) / N := fun k hk => by
      have h : (k : ℝ) ≤ n := by exact_mod_cast hk
      exact div_le_div_of_nonneg_right (by linarith) hN.le
    have hpos : ∀ k : ℕ, (0 : ℝ) ≤ ((k : ℝ) + 1) / N := fun k => by positivity
    have ht1 : 0 ≤ t.1 := le_trans (by positivity) t1.le
    have ht3 : 0 ≤ t.2 := le_trans (by positivity) t3.le
    have ht1r : t.1 ≤ ((n : ℝ) + 1) / N := t2.trans (hr i (le_max_left _ _))
    have ht3r : t.2 ≤ ((n : ℝ) + 1) / N := t4.trans (hr j (le_max_right _ _))
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have h1 := hbd (((i : ℝ) + 1) / N) (((j : ℝ) + 1) / N)
        (by
          rw [abs_of_nonneg (hpos i)]
          exact (hr i (le_max_left _ _)).trans hnr)
        (by
          rw [abs_of_nonneg (hpos j)]
          exact (hr j (le_max_right _ _)).trans hnr)
      have h2 := hbd t.1 t.2 (by
          rw [abs_of_nonneg ht1]
          exact ht1r.trans hnr) (by
          rw [abs_of_nonneg ht3]
          exact ht3r.trans hnr)
      rw [h0, Nat.cast_zero, zero_add, div_one]
      have h3 : |Φ (((i : ℝ) + 1) / N, ((j : ℝ) + 1) / N) - Φ t| ≤ 1 := by
        rw [abs_le]
        have h4 : Φ (t.1, t.2) = Φ t := rfl
        rw [h4] at h2
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      exact h3.trans (by linarith)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
    have hhalf : ((n : ℝ) + 1) / N / 2 ≤ (n : ℝ) / N := by
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right (by linarith) hN.le
    have hm : ((n : ℝ) + 1) / N / 2 ≤ ((i : ℝ) + 1) / N ∨
        ((n : ℝ) + 1) / N / 2 ≤ ((j : ℝ) + 1) / N := by
      have h : (n : ℝ) / N ≤ ((n : ℝ) + 1) / N :=
        div_le_div_of_nonneg_right (by linarith) hN.le
      rcases max_choice i j with h' | h'
      · exact Or.inl (by rw [show (i : ℝ) = n by rw [hn, h']]; exact hhalf.trans h)
      · exact Or.inr (by rw [show (j : ℝ) = n by rw [hn, h']]; exact hhalf.trans h)
    have hm' : ((n : ℝ) + 1) / N / 2 ≤ t.1 ∨ ((n : ℝ) + 1) / N / 2 ≤ t.2 := by
      rcases max_choice i j with h' | h'
      · refine Or.inl (hhalf.trans ?_)
        rw [show (n : ℝ) = i by rw [hn, h']]
        exact t1.le
      · refine Or.inr (hhalf.trans ?_)
        rw [show (n : ℝ) = j by rw [hn, h']]
        exact t3.le
    have h := offset_phi_diff (r := ((n : ℝ) + 1) / N) (x := ((i : ℝ) + 1) / N)
      (y := ((j : ℝ) + 1) / N) (x' := t.1) (y' := t.2) (by positivity) hnr
      (hpos i) (hr i (le_max_left _ _)) (hpos j) (hr j (le_max_right _ _))
      ht1 ht1r ht3 ht3r hm hm'
    refine h.2.2.trans ?_
    have hstep : ∀ (k : ℕ) (z : ℝ), (k : ℝ) / N < z → z ≤ ((k : ℝ) + 1) / N →
        |((k : ℝ) + 1) / N - z| ≤ 1 / N := by
      intro k z h1 h2
      rw [abs_of_nonneg (sub_nonneg.mpr h2)]
      have e : ((k : ℝ) + 1) / N = (k : ℝ) / N + 1 / N := add_div _ _ _
      linarith
    have hδ := add_le_add (hstep i t.1 t1 t2) (hstep j t.2 t3 t4)
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h5 : L * (|((i : ℝ) + 1) / N - t.1| + |((j : ℝ) + 1) / N - t.2|) / (((n : ℝ) + 1) / N) ≤
        L * (1 / N + 1 / N) / (((n : ℝ) + 1) / N) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hL0) (by positivity)
    refine h5.trans ?_
    have e : L * (1 / N + 1 / N) / (((n : ℝ) + 1) / N) = 2 * L / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  have hbox : |(∑ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M, F p.1 p.2) - 4 * I| ≤
      (2 + 4 * (2 * (2 * L + 1) + 1)) / N := by
    rw [hsq, h00, hquad, zero_add]
    set X := ∑ i ∈ Finset.range M, F 0 (i + 1 : ℕ) with hX
    set Y := ∑ i ∈ Finset.range M, F (i + 1 : ℕ) 0 with hY
    have hX' : |X| ≤ 1 / 2 / N := hax1.trans hax
    have hY' : |Y| ≤ 1 / 2 / N := hax2.trans hax
    have e : (2 + 4 * (2 * (2 * L + 1) + 1)) / (N : ℝ) =
        2 * (1 / 2 / N) + 2 * (1 / 2 / N) + 4 * ((2 * (2 * L + 1) + 1) / N) := by ring
    obtain ⟨a1, a2⟩ := abs_le.mp hX'
    obtain ⟨b1, b2⟩ := abs_le.mp hY'
    obtain ⟨c1, c2⟩ := abs_le.mp hri
    rw [e, abs_le]
    constructor <;> linarith
  have htri := abs_sub_le (∑ p ∈ offset_range N ×ˢ offset_range N, F p.1 p.2)
    (∑ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M, F p.1 p.2) (4 * I)
  refine htri.trans ((add_le_add hrest hbox).trans (le_of_eq ?_))
  ring

/-! ### The offset of one mesh and of two meshes -/

/-- (8.4) [disp:proxy:4]: the constant `c₀` is the same for all meshes and all `r = N h`. -/
theorem meshOffset_eq : ∃ c₀ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h : ℝ), 0 < h →
    |meshOffset N h - (-(Real.log (N * h) / (2 * Real.pi)) - c₀ - massFinite (N * h))| ≤
      C * (1 + (N * h) ^ 2) / N := by
  obtain ⟨c1, hplane⟩ := offset_plane
  obtain ⟨c2, C2, hC2, hlat⟩ := offset_lattice
  set U : ℝ := ∑' p : ℤ × ℤ, (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) *
    Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))⁻¹ with hU
  have hU0 : 0 ≤ U := tsum_nonneg fun p => by positivity
  have hπ := Real.pi_pos
  refine ⟨c2 + (4 * Real.pi ^ 2)⁻¹ * c1, C2 + (16 + 10 * Real.pi) + 5 * U, by positivity,
    fun N _ h hh => ?_⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set r := (N : ℝ) * h with hr
  set K := offset_range N ×ˢ offset_range N with hK
  set σ : ℤ × ℤ → ℝ := fun p => 4 * (N : ℝ) ^ 2 *
    (Real.sin (Real.pi * ((p.1 : ℝ) / N)) ^ 2 + Real.sin (Real.pi * ((p.2 : ℝ) / N)) ^ 2)
    with hσ
  set A := ∑ p ∈ K, (σ p)⁻¹ with hA
  set B := ∑ p ∈ K, (planeSymbol p)⁻¹ with hB
  set T := ∑ p ∈ K, (σ p / (r ^ 2 + σ p) ^ 2 - (σ p)⁻¹) with hT
  set Q := ∑ p ∈ K, ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ with hQ
  have hsite : ∀ G : ℝ → ℝ, ∑ k : Site N, G (gridSymbol k) = ∑ p ∈ K, G (σ p) := by
    intro G
    rw [hK, ← offset_sum_site N fun p => G (σ p)]
    exact Finset.sum_congr rfl fun k _ => by rw [offset_symbol k]
  have hcounter : massCounter N r = A + T := by
    have h1 : massCounter N r = (∑ k : Site N, (gridSymbol k)⁻¹) +
        ∑ k : Site N, (gridSymbol k / (r ^ 2 + gridSymbol k) ^ 2 - (gridSymbol k)⁻¹) := by
      rw [massCounter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hsite fun s => s⁻¹, hsite fun s => s / (r ^ 2 + s) ^ 2 - s⁻¹]
  have hBQ : B = (4 * Real.pi ^ 2)⁻¹ * Q := by
    rw [hB, hQ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [planeSymbol, mul_inv]
  have hlat' : |A - B - c2| ≤ C2 / N := by
    have h := hlat N
    rwa [Finset.sum_sub_distrib] at h
  have hplane' : |Q - 2 * Real.pi * Real.log N - c1| ≤ (16 + 10 * Real.pi) / N := hplane N
  have hmass : |T - massFinite r| ≤ 5 * r ^ 2 * U / N := offset_mass N r
  have hedge : edgeShift h = -(Real.log h / (2 * Real.pi)) := by
    rw [edgeShift, invDisorder, Real.log_inv, Real.log_pow]
    push_cast
    field_simp
    ring
  have hlog : Real.log r = Real.log N + Real.log h := Real.log_mul hN.ne' hh.ne'
  have e : meshOffset N h -
        (-(Real.log r / (2 * Real.pi)) - (c2 + (4 * Real.pi ^ 2)⁻¹ * c1) - massFinite r) =
      -(A - B - c2) - (4 * Real.pi ^ 2)⁻¹ * (Q - 2 * Real.pi * Real.log N - c1) -
        (T - massFinite r) := by
    have h1 : meshOffset N h = edgeShift h - massCounter N r := rfl
    rw [h1, hedge, hcounter, hlog, hBQ]
    field_simp
    ring
  have hπ2 : (4 * Real.pi ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Real.two_le_pi])
  have h4 : |(4 * Real.pi ^ 2)⁻¹ * (Q - 2 * Real.pi * Real.log N - c1)| ≤
      (16 + 10 * Real.pi) / N := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 * Real.pi ^ 2)⁻¹)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hπ2).trans hplane'
  have htri : |meshOffset N h -
        (-(Real.log r / (2 * Real.pi)) - (c2 + (4 * Real.pi ^ 2)⁻¹ * c1) - massFinite r)| ≤
      C2 / N + (16 + 10 * Real.pi) / N + 5 * r ^ 2 * U / N := by
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ h4)) hmass)
    rwa [abs_neg]
  refine htri.trans ?_
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hN.le
  have h5 : 0 ≤ C2 * r ^ 2 := mul_nonneg hC2.le (sq_nonneg r)
  have h6 : 0 ≤ (16 + 10 * Real.pi) * r ^ 2 := mul_nonneg (by positivity) (sq_nonneg r)
  linear_combination h5 + h6 + 5 * hU0

/-- The offset is bounded in terms of `r = N h` only, uniformly in the mesh. -/
theorem meshOffset_abs_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h : ℝ), 0 < h →
    |meshOffset N h| ≤ C * (1 + |Real.log (N * h)| + (N * h) ^ 2) := by
  obtain ⟨c₀, C, hC, h1⟩ := meshOffset_eq
  obtain ⟨CF, hCF, h2⟩ := massFinite_lipschitz
  refine ⟨1 + |c₀| + CF + C, by positivity, fun N _ h hh => ?_⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hr : 0 < (N : ℝ) * h := mul_pos hN hh
  have e1 := h1 N h hh
  have e2 := (h2 _ _ hr hr).2.1
  have e3 : C * (1 + (N * h) ^ 2) / N ≤ C * (1 + (N * h) ^ 2) :=
    div_le_self (by positivity) hN1
  have e4 : |Real.log (N * h) / (2 * Real.pi)| ≤ |Real.log (N * h)| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    exact div_le_self (abs_nonneg _) (by linarith [Real.two_le_pi])
  set d := meshOffset N h
  set r := (N : ℝ) * h
  set l := Real.log r / (2 * Real.pi)
  set F := massFinite r
  have htri : |d| ≤ |d - (-l - c₀ - F)| + |l| + |c₀| + |F| := by
    have e : d = (d - (-l - c₀ - F)) + -l + -c₀ + -F := by ring
    calc |d| = |(d - (-l - c₀ - F)) + -l + -c₀ + -F| := by rw [← e]
      _ ≤ |(d - (-l - c₀ - F))| + |-l| + |-c₀| + |-F| :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ = _ := by simp only [abs_neg]
  have h3 : 0 ≤ (|c₀| + CF + C) * |Real.log r| := mul_nonneg (by positivity) (abs_nonneg _)
  have h4 : 0 ≤ (1 + |c₀|) * r ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have h5 : 0 ≤ CF := hCF.le
  have h6 : 0 ≤ r ^ 2 := sq_nonneg _
  linear_combination htri + e1 + e2 + e3 + e4 + h3 + h4 + h5

/-- The second inequality of (8.1) [disp:proxy:1]. -/
theorem meshPair_side_le {A R h h' : ℝ} {N N' : ℕ} [NeZero N] [NeZero N']
    (hM : IsMeshPair A R h h' N N') :
    |N * h - N' * h'| ≤ A ^ 2 * R ^ 2 / (min N N' : ℕ) := by
  have hR : 0 < R := by linarith [hM.snd.two_le]
  have hN' : (0 : ℝ) < N' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N'))
  have hh' : 0 < h' := hM.snd.pos
  have hA : 0 < A :=
    pos_of_mul_pos_left (lt_of_lt_of_le hR hM.snd.le_side) (mul_pos hN' hh').le
  have hmin : (0 : ℝ) < (min N N' : ℕ) := Nat.cast_pos.mpr
    (lt_min (Nat.pos_of_ne_zero (NeZero.ne N)) (Nat.pos_of_ne_zero (NeZero.ne N')))
  rw [le_div_iff₀ hmin]
  calc |N * h - N' * h'| * (min N N' : ℕ) ≤ (A * R * h') * N' :=
        mul_le_mul hM.side (Nat.cast_le.mpr (min_le_right _ _)) hmin.le (by positivity)
    _ = A * R * (N' * h') := by ring
    _ ≤ A * R * (A * R) := mul_le_mul_of_nonneg_left hM.snd.side_le (by positivity)
    _ = A ^ 2 * R ^ 2 := by ring

/-- The offsets of two meshes differ by at most `C R³ / n`, after (8.4) [disp:proxy:4]: the
logarithm of the ratio of the spacings cancels. -/
theorem meshOffset_sub_le {A : ℝ} (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h h' : ℝ) (N N' : ℕ) [NeZero N] [NeZero N'], IsMeshPair A R h h' N N' →
      |meshOffset N h - meshOffset N' h'| ≤ C * R ^ 3 / (min N N' : ℕ) := by
  obtain ⟨c₀, C, hC, h1⟩ := meshOffset_eq
  obtain ⟨CF, hCF, h2⟩ := massFinite_lipschitz
  have hA0 : 0 < A := one_pos.trans_le hA
  refine ⟨4 * C * A ^ 2 + A ^ 3 + 2 * CF * A ^ 3, by positivity, fun R h h' N N' _ _ hM => ?_⟩
  have hR2 : 2 ≤ R := hM.fst.two_le
  have hR : 0 < R := by linarith
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN' : (0 : ℝ) < N' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N'))
  have hmin : (0 : ℝ) < (min N N' : ℕ) := Nat.cast_pos.mpr
    (lt_min (Nat.pos_of_ne_zero (NeZero.ne N)) (Nat.pos_of_ne_zero (NeZero.ne N')))
  have hminN : ((min N N' : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (min_le_left _ _)
  have hminN' : ((min N N' : ℕ) : ℝ) ≤ N' := Nat.cast_le.mpr (min_le_right _ _)
  have hr : 0 < (N : ℝ) * h := mul_pos hN hM.fst.pos
  have hr' : 0 < (N' : ℝ) * h' := mul_pos hN' hM.snd.pos
  have hrup := hM.fst.side_le
  have hrup' := hM.snd.side_le
  have hrlo := hM.fst.le_side
  have hrlo' := hM.snd.le_side
  have hside := meshPair_side_le hM
  have e1 := h1 N h hM.fst.pos
  have e2 := h1 N' h' hM.snd.pos
  have eF := (h2 _ _ hr hr').2.2
  set r := (N : ℝ) * h
  set r' := (N' : ℝ) * h'
  set n : ℝ := ((min N N' : ℕ) : ℝ)
  set d := meshOffset N h
  set d' := meshOffset N' h'
  set F := massFinite r
  set F' := massFinite r'
  have herr : ∀ (s m : ℝ), 0 < s → s ≤ A * R → n ≤ m →
      C * (1 + s ^ 2) / m ≤ C * (1 + (A * R) ^ 2) / n := by
    intro s m hs hsA hm
    refine div_le_div₀ (by positivity) ?_ hmin hm
    have h := pow_le_pow_left₀ hs.le hsA 2
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  have f1 := e1.trans (herr r N hr hrup hminN)
  have f2 := e2.trans (herr r' N' hr' hrup' hminN')
  have hlogle : ∀ s t : ℝ, 0 < s → 0 < t → R ≤ A * t →
      Real.log s - Real.log t ≤ A / R * |s - t| := by
    intro s t hs ht htA
    have h := Real.log_le_sub_one_of_pos (div_pos hs ht)
    rw [Real.log_div hs.ne' ht.ne'] at h
    refine h.trans ?_
    rw [div_sub_one ht.ne']
    have h3 : t⁻¹ ≤ A / R := by
      rw [inv_eq_one_div, div_le_div_iff₀ ht hR]
      linarith
    rw [div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr ht.le)).trans
      (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
  have hlog : |Real.log r - Real.log r'| ≤ A ^ 3 * R / n := by
    have h3 : |Real.log r - Real.log r'| ≤ A / R * |r - r'| := by
      rw [abs_le]
      have h4 := hlogle r r' hr hr' hrlo'
      have h5 := hlogle r' r hr' hr hrlo
      rw [abs_sub_comm] at h5
      constructor <;> linarith
    refine h3.trans ((mul_le_mul_of_nonneg_left hside (by positivity)).trans (le_of_eq ?_))
    field_simp
  have hFd : |F - F'| ≤ 2 * CF * A ^ 3 * R ^ 3 / n := by
    have h3 : |r ^ 2 - r' ^ 2| ≤ A ^ 2 * R ^ 2 / n * (2 * (A * R)) := by
      rw [sq_sub_sq, abs_mul, abs_of_pos (add_pos hr hr'), mul_comm]
      exact mul_le_mul hside (by linarith) (add_pos hr hr').le (by positivity)
    refine eF.trans ((mul_le_mul_of_nonneg_left h3 hCF.le).trans (le_of_eq ?_))
    ring
  have hlog2 : |(Real.log r - Real.log r') / (2 * Real.pi)| ≤ A ^ 3 * R / n := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    exact (div_le_self (abs_nonneg _) (by linarith [Real.two_le_pi])).trans hlog
  have htri : |d - d'| ≤ C * (1 + (A * R) ^ 2) / n + C * (1 + (A * R) ^ 2) / n +
      A ^ 3 * R / n + 2 * CF * A ^ 3 * R ^ 3 / n := by
    have e : d - d' = (d - (-(Real.log r / (2 * Real.pi)) - c₀ - F)) -
        (d' - (-(Real.log r' / (2 * Real.pi)) - c₀ - F')) -
        (Real.log r - Real.log r') / (2 * Real.pi) - (F - F') := by ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add f1 f2)) hlog2)) hFd)
  refine htri.trans ?_
  rw [← add_div, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hmin.le
  have hR1 : 1 ≤ R := by linarith
  have h3 : R ≤ R ^ 3 := le_self_pow₀ hR1 (by norm_num)
  have h4 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR1 (by norm_num)
  have h5 : 1 ≤ (A * R) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hA hR1)
  have h6 : C * (1 + (A * R) ^ 2) ≤ 2 * C * A ^ 2 * R ^ 3 := by
    have h7 : (A * R) ^ 2 ≤ A ^ 2 * R ^ 3 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    have h8 := mul_le_mul_of_nonneg_left (show 1 + (A * R) ^ 2 ≤ 2 * (A ^ 2 * R ^ 3) by linarith)
      hC.le
    linear_combination h8
  have h9 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hA0.le 3)
  linear_combination 2 * h6 + h9

end AndersonEdge
