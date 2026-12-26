module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Interpolation at geometric times

The weights of the interpolation at the nodes `2^j`, §46.3 [sub:exposure-3], and the scales of §46.1
[sub:exposure-1].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Exposure

/-- `c_j = Π_{m ≠ j} (-1 - 2^m) / (2^j - 2^m)` for `0 ≤ j < J` (§46.3). -/
def nodeC (J : ℕ) (j : Fin J) : ℝ :=
  ∏ m ∈ Finset.univ.erase j, (-1 - (2 : ℝ) ^ m.val) / ((2 : ℝ) ^ j.val - (2 : ℝ) ^ m.val)

/-- `P = u^{0.9}` (§46.1). -/
def expP (u : ℝ) : ℝ := u ^ (0.9 : ℝ)

/-- `i = 32 P / log u` (§46.1). -/
def expI (u : ℝ) : ℝ := 32 * expP u / Real.log u

/-- The step `s` with `e^{-2s} = (1 - e^{-i}) / (1 - e^{-32P})` (§46.1). -/
def expS (u : ℝ) : ℝ :=
  -(Real.log ((1 - Real.exp (-expI u)) / (1 - Real.exp (-(32 * expP u)))) / 2)

/-- `r = e^{-u^{0.4}}` (§46.1). -/
def expR (u : ℝ) : ℝ := Real.exp (-u ^ (0.4 : ℝ))

/-- The number of nodes `J = ⌈10 (D + 1) P / Λ⌉`, `Λ = log (1/s)` (§46.3). -/
def expJ (D u : ℝ) : ℕ := ⌈10 * (D + 1) * expP u / Real.log (1 / expS u)⌉₊

/-- The weights reproduce at `-1` every polynomial of degree less than `J`. -/
theorem nodeC_eval (J : ℕ) (p : Polynomial ℝ) (hp : p.degree < J) :
    ∑ j : Fin J, nodeC J j * p.eval ((2 : ℝ) ^ j.val) = p.eval (-1) := by
  set v : Fin J → ℝ := fun j => (2 : ℝ) ^ j.val with hv
  have hinj : Set.InjOn v (Finset.univ : Finset (Fin J)) := by
    intro a _ b _ h
    exact Fin.ext (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h)
  have hdeg : p.degree < ((Finset.univ : Finset (Fin J)).card : WithBot ℕ) := by
    simpa using hp
  have h := Lagrange.eq_interpolate hinj hdeg
  conv_rhs => rw [h, Lagrange.interpolate_apply]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  congr 1
  rw [Lagrange.basis, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, hv]
  rw [div_eq_inv_mul]

/-- `Σ c_j = 1` and `Σ c_j (1 + 2^j)^l = 0` for `1 ≤ l < J`. -/
theorem nodeC_moments {J : ℕ} (hJ : 1 ≤ J) : ∑ j : Fin J, nodeC J j = 1 ∧
    ∀ l : ℕ, 1 ≤ l → l < J → ∑ j : Fin J, nodeC J j * (1 + (2 : ℝ) ^ j.val) ^ l = 0 := by
  constructor
  · have h := nodeC_eval J 1 (by rw [Polynomial.degree_one]; exact_mod_cast hJ)
    simpa using h
  · intro l hl hlJ
    have hdeg : ((1 + Polynomial.X : Polynomial ℝ) ^ l).degree < J := by
      have h1 : (1 + Polynomial.X : Polynomial ℝ).degree = 1 := by
        rw [add_comm, ← Polynomial.C_1, Polynomial.degree_X_add_C]
      rw [Polynomial.degree_pow, h1, nsmul_one]
      exact_mod_cast hlJ
    have h := nodeC_eval J _ hdeg
    have h0 : l ≠ 0 := by omega
    simpa [h0] using h

/-- Lower bound for the partial products of `Π_{k ≥ 1} (1 - 2^{-k})`. -/
private lemma quarter_le_prod (n : ℕ) :
    (1 / 4 : ℝ) ≤ ∏ k ∈ Finset.range n, (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
  have key : ∀ n, 1 ≤ n →
      1 / 4 + (1 / 2 : ℝ) ^ n / 2 ≤ ∏ k ∈ Finset.range n, (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hx : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
        simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hn
      have hx0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      rw [Finset.prod_range_succ, pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith))
      nlinarith [mul_le_mul_of_nonneg_left hx hx0]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    exact le_trans (by linarith) (key n hn)

private lemma one_sub_half_pow_pos (k : ℕ) : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ (k + 1) := by
  have : (1 / 2 : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

private lemma prod_inv_le_four (n : ℕ) :
    (∀ k : ℕ, 1 - (1 / 2 : ℝ) ^ (k + 1) ≠ 0) ∧
      ∏ k ∈ Finset.range n, (1 - (1 / 2 : ℝ) ^ (k + 1))⁻¹ ≤ 4 := by
  refine ⟨fun k => (one_sub_half_pow_pos k).ne', ?_⟩
  rw [Finset.prod_inv_distrib]
  have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) (quarter_le_prod n)
  simpa using h

/-- The factor of `|c_j|` for a node `m < j`. -/
private lemma factor_low {m j : ℕ} (h : m < j) :
    |(-1 - (2 : ℝ) ^ m) / ((2 : ℝ) ^ j - (2 : ℝ) ^ m)| =
      (1 + (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ (j - m) * (1 - (1 / 2 : ℝ) ^ (j - m))⁻¹ := by
  obtain ⟨d, rfl⟩ : ∃ d, j = m + (d + 1) := ⟨j - m - 1, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hm : (0 : ℝ) < 2 ^ m := by positivity
  have hd : (1 : ℝ) < 2 ^ (d + 1) := one_lt_pow₀ (by norm_num) (by omega)
  have hsub : (2 : ℝ) ^ (m + (d + 1)) - 2 ^ m = 2 ^ m * (2 ^ (d + 1) - 1) := by
    rw [pow_add]; ring
  have h1 : (0 : ℝ) < 2 ^ (d + 1) - 1 := by linarith
  rw [hsub, abs_div, abs_of_neg (by linarith : (-1 - (2 : ℝ) ^ m) < 0),
    abs_of_pos (mul_pos hm h1), div_pow, div_pow, one_pow, one_pow]
  have h2 : (2 : ℝ) ^ (d + 1) ≠ 0 := by positivity
  have h3 : (2 : ℝ) ^ (d + 1) - 1 ≠ 0 := h1.ne'
  have h4 : (1 : ℝ) - 1 / 2 ^ (d + 1) = (2 ^ (d + 1) - 1) / 2 ^ (d + 1) := by
    field_simp
  rw [h4, inv_div]
  field_simp
  ring

/-- The factor of `|c_j|` for a node `m > j`. -/
private lemma factor_high {m j : ℕ} (h : j < m) :
    |(-1 - (2 : ℝ) ^ m) / ((2 : ℝ) ^ j - (2 : ℝ) ^ m)| =
      (1 + (1 / 2 : ℝ) ^ m) * (1 - (1 / 2 : ℝ) ^ (m - j))⁻¹ := by
  obtain ⟨d, rfl⟩ : ∃ d, m = j + (d + 1) := ⟨m - j - 1, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  have hd : (1 : ℝ) < 2 ^ (d + 1) := one_lt_pow₀ (by norm_num) (by omega)
  have hsub : (2 : ℝ) ^ j - 2 ^ (j + (d + 1)) = -(2 ^ j * (2 ^ (d + 1) - 1)) := by
    rw [pow_add]; ring
  have h1 : (0 : ℝ) < 2 ^ (d + 1) - 1 := by linarith
  have hjd : (0 : ℝ) < 2 ^ (j + (d + 1)) := by positivity
  rw [hsub, abs_div, abs_of_neg (by linarith : (-1 - (2 : ℝ) ^ (j + (d + 1))) < 0),
    abs_neg, abs_of_pos (mul_pos hj h1), div_pow, div_pow, one_pow, one_pow]
  have h2 : (2 : ℝ) ^ (d + 1) ≠ 0 := by positivity
  have h3 : (2 : ℝ) ^ (d + 1) - 1 ≠ 0 := h1.ne'
  have h4 : (1 : ℝ) - 1 / 2 ^ (d + 1) = (2 ^ (d + 1) - 1) / 2 ^ (d + 1) := by
    field_simp
  rw [h4, inv_div, pow_add]
  field_simp
  ring

/-- `|c_j| ≤ 16 e² 2^{-j}` (the two convergent products of §46.3). -/
private lemma abs_nodeC_le (J : ℕ) (j : Fin J) :
    |nodeC J j| ≤ 16 * Real.exp 2 * (1 / 2 : ℝ) ^ j.val := by
  set f : ℕ → ℝ := fun m => (-1 - (2 : ℝ) ^ m) / ((2 : ℝ) ^ j.val - (2 : ℝ) ^ m) with hf
  have himg : (Finset.univ.erase j).map Fin.valEmbedding = (Finset.range J).erase j.val := by
    rw [Finset.map_erase, Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
    rfl
  have hsplit : (Finset.range J).erase j.val =
      Finset.range j.val ∪ Finset.Ico (j.val + 1) J := by
    ext m
    have := j.isLt
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range j.val) (Finset.Ico (j.val + 1) J) := by
    rw [Finset.disjoint_left]
    intro m hm hm'
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Ico] at hm'
    omega
  have hprod : |nodeC J j| = (∏ m ∈ Finset.range j.val, |f m|) *
      ∏ m ∈ Finset.Ico (j.val + 1) J, |f m| := by
    have : nodeC J j = ∏ m ∈ (Finset.range J).erase j.val, f m := by
      rw [← himg, Finset.prod_map]
      rfl
    rw [this, Finset.abs_prod, hsplit, Finset.prod_union hdisj]
  have hlow : ∏ m ∈ Finset.range j.val, |f m| =
      (∏ m ∈ Finset.range j.val, (1 + (1 / 2 : ℝ) ^ m)) *
      (∏ m ∈ Finset.range j.val, (1 / 2 : ℝ) ^ (j.val - m)) *
      ∏ m ∈ Finset.range j.val, (1 - (1 / 2 : ℝ) ^ (j.val - m))⁻¹ := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun m hm => factor_low (Finset.mem_range.1 hm)
  have hhigh : ∏ m ∈ Finset.Ico (j.val + 1) J, |f m| =
      (∏ m ∈ Finset.Ico (j.val + 1) J, (1 + (1 / 2 : ℝ) ^ m)) *
      ∏ m ∈ Finset.Ico (j.val + 1) J, (1 - (1 / 2 : ℝ) ^ (m - j.val))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m hm => factor_high ?_
    rw [Finset.mem_Ico] at hm
    omega
  -- the product of the factors `1 + 2^{-m}`
  have hA : (∏ m ∈ Finset.range j.val, (1 + (1 / 2 : ℝ) ^ m)) *
      (∏ m ∈ Finset.Ico (j.val + 1) J, (1 + (1 / 2 : ℝ) ^ m)) ≤ Real.exp 2 := by
    rw [← Finset.prod_union hdisj, ← hsplit]
    calc ∏ m ∈ (Finset.range J).erase j.val, (1 + (1 / 2 : ℝ) ^ m)
        ≤ ∏ m ∈ (Finset.range J).erase j.val, Real.exp ((1 / 2 : ℝ) ^ m) := by
          refine Finset.prod_le_prod₀ (fun m _ => by positivity) fun m _ => ?_
          rw [add_comm]
          exact Real.add_one_le_exp _
      _ = Real.exp (∑ m ∈ (Finset.range J).erase j.val, (1 / 2 : ℝ) ^ m) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp 2 := by
          refine Real.exp_le_exp.2 (le_trans ?_ (sum_geometric_two_le J))
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => by positivity
  -- the powers of two
  have hW : ∏ m ∈ Finset.range j.val, (1 / 2 : ℝ) ^ (j.val - m) ≤ (1 / 2 : ℝ) ^ j.val := by
    calc ∏ m ∈ Finset.range j.val, (1 / 2 : ℝ) ^ (j.val - m)
        ≤ ∏ _m ∈ Finset.range j.val, (1 / 2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun m _ => by positivity) fun m hm => ?_
          rw [Finset.mem_range] at hm
          simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            (show 1 ≤ j.val - m by omega)
      _ = (1 / 2 : ℝ) ^ j.val := by rw [Finset.prod_const, Finset.card_range]
  have hB1 : ∏ m ∈ Finset.range j.val, (1 - (1 / 2 : ℝ) ^ (j.val - m))⁻¹ ≤ 4 := by
    have : ∏ m ∈ Finset.range j.val, (1 - (1 / 2 : ℝ) ^ (j.val - m))⁻¹ =
        ∏ k ∈ Finset.range j.val, (1 - (1 / 2 : ℝ) ^ (k + 1))⁻¹ := by
      rw [← Finset.prod_range_reflect (fun k => (1 - (1 / 2 : ℝ) ^ (k + 1))⁻¹) j.val]
      refine Finset.prod_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      rw [show j.val - 1 - m + 1 = j.val - m by omega]
    rw [this]
    exact (prod_inv_le_four _).2
  have hB2 : ∏ m ∈ Finset.Ico (j.val + 1) J, (1 - (1 / 2 : ℝ) ^ (m - j.val))⁻¹ ≤ 4 := by
    have : ∏ m ∈ Finset.Ico (j.val + 1) J, (1 - (1 / 2 : ℝ) ^ (m - j.val))⁻¹ =
        ∏ k ∈ Finset.range (J - (j.val + 1)), (1 - (1 / 2 : ℝ) ^ (k + 1))⁻¹ := by
      rw [Finset.prod_Ico_eq_prod_range]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [show j.val + 1 + k - j.val = k + 1 by omega]
    rw [this]
    exact (prod_inv_le_four _).2
  have hpos1 : 0 ≤ ∏ m ∈ Finset.range j.val, (1 - (1 / 2 : ℝ) ^ (j.val - m))⁻¹ := by
    refine Finset.prod_nonneg fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [show j.val - m = (j.val - m - 1) + 1 by omega]
    exact (inv_pos.2 (one_sub_half_pow_pos _)).le
  have hpos2 : 0 ≤ ∏ m ∈ Finset.Ico (j.val + 1) J, (1 - (1 / 2 : ℝ) ^ (m - j.val))⁻¹ := by
    refine Finset.prod_nonneg fun m hm => ?_
    rw [Finset.mem_Ico] at hm
    rw [show m - j.val = (m - j.val - 1) + 1 by omega]
    exact (inv_pos.2 (one_sub_half_pow_pos _)).le
  rw [hprod, hlow, hhigh]
  set A1 := ∏ m ∈ Finset.range j.val, (1 + (1 / 2 : ℝ) ^ m)
  set A2 := ∏ m ∈ Finset.Ico (j.val + 1) J, (1 + (1 / 2 : ℝ) ^ m)
  set W := ∏ m ∈ Finset.range j.val, (1 / 2 : ℝ) ^ (j.val - m)
  set B1 := ∏ m ∈ Finset.range j.val, (1 - (1 / 2 : ℝ) ^ (j.val - m))⁻¹
  set B2 := ∏ m ∈ Finset.Ico (j.val + 1) J, (1 - (1 / 2 : ℝ) ^ (m - j.val))⁻¹
  have hW0 : 0 ≤ W := Finset.prod_nonneg fun m _ => by positivity
  calc A1 * W * B1 * (A2 * B2) = (A1 * A2) * W * (B1 * B2) := by ring
    _ ≤ Real.exp 2 * (1 / 2 : ℝ) ^ j.val * (4 * 4) :=
        mul_le_mul (mul_le_mul hA hW hW0 (Real.exp_pos 2).le)
          (mul_le_mul hB1 hB2 hpos2 (by norm_num)) (mul_nonneg hpos1 hpos2) (by positivity)
    _ = 16 * Real.exp 2 * (1 / 2 : ℝ) ^ j.val := by ring

/-- `Σ |c_j|` is bounded by an absolute constant. -/
theorem nodeC_abs : ∃ C : ℝ, 1 ≤ C ∧ ∀ J : ℕ, ∑ j : Fin J, |nodeC J j| ≤ C := by
  refine ⟨32 * Real.exp 2, ?_, fun J => ?_⟩
  · have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  · calc ∑ j : Fin J, |nodeC J j|
        ≤ ∑ j : Fin J, 16 * Real.exp 2 * (1 / 2 : ℝ) ^ j.val :=
          Finset.sum_le_sum fun j _ => abs_nodeC_le J j
      _ = 16 * Real.exp 2 * ∑ i ∈ Finset.range J, (1 / 2 : ℝ) ^ i := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ i)]
      _ ≤ 16 * Real.exp 2 * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le J) (by positivity)
      _ = 32 * Real.exp 2 := by ring

/-- For `u ≥ e²` the step satisfies `0 < s` and `e^{-i}/4 ≤ s ≤ e^{-i}`, and `i ≥ 1` (§46.1). -/
private lemma expS_bounds {u : ℝ} (hu : Real.exp 2 ≤ u) :
    1 ≤ expI u ∧ 0 < expS u ∧ Real.exp (-expI u) / 4 ≤ expS u ∧ expS u ≤ Real.exp (-expI u) := by
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos 2) hu
  have hu1 : 1 ≤ u := le_trans (Real.one_le_exp (by norm_num)) hu
  have hL : 2 ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos 2) hu
    rwa [Real.log_exp] at this
  have hL0 : 0 < Real.log u := by linarith
  have hP : 1 ≤ expP u := Real.one_le_rpow hu1 (by norm_num)
  have hLP : Real.log u ≤ expP u / 0.9 := Real.log_le_rpow_div hu0.le (by norm_num)
  have hLP' : Real.log u * 0.9 ≤ expP u := (le_div_iff₀ (by norm_num)).1 hLP
  have hi1 : 1 ≤ expI u := by
    rw [expI, le_div_iff₀ hL0]
    linarith
  have hi2 : expI u ≤ 16 * expP u := by
    rw [expI, div_le_iff₀ hL0]
    nlinarith [mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ 16 * expP u)]
  refine ⟨hi1, ?_⟩
  have he1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have ha : Real.exp (-expI u) ≤ 1 / 2 :=
    le_trans (Real.exp_le_exp.2 (by linarith)) he1
  have ha0 : 0 < Real.exp (-expI u) := Real.exp_pos _
  -- `b = e^{-32P}` is at most `a/2`, where `a = e^{-i}`
  have hb : Real.exp (-(32 * expP u)) ≤ Real.exp (-expI u) / 2 := by
    have h1 : Real.exp (-(32 * expP u)) ≤ Real.exp (-expI u) * Real.exp (-1) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left he1 ha0.le
    linarith
  have hb0 : 0 < Real.exp (-(32 * expP u)) := Real.exp_pos _
  set a := Real.exp (-expI u) with haa
  set b := Real.exp (-(32 * expP u)) with hbb
  have hb1 : 0 < 1 - b := by linarith
  have hq : 0 < (1 - a) / (1 - b) := div_pos (by linarith) hb1
  have hs : expS u = -(Real.log ((1 - a) / (1 - b)) / 2) := rfl
  have hup : Real.log ((1 - a) / (1 - b)) ≤ -(a / 2) := by
    have h := Real.log_le_sub_one_of_pos hq
    have h2 : (1 - a) / (1 - b) ≤ 1 - a / 2 := by
      rw [div_le_iff₀ hb1]
      nlinarith [mul_nonneg ha0.le hb0.le]
    linarith
  have hlow : -(2 * a) ≤ Real.log ((1 - a) / (1 - b)) := by
    have h := Real.one_sub_inv_le_log_of_pos hq
    have h2 : ((1 - a) / (1 - b))⁻¹ ≤ 1 + 2 * a := by
      rw [inv_div, div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left ha ha0.le]
    linarith
  rw [hs]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The scales of §46.1: `s > 0`, `log (1/s) = i + O(1)`, `J = O_D(log u)`, and the largest time is
`e^{-i + O_D(log u)}`. -/
theorem exposure_scales (D : ℝ) (hD : 0 < D) : ∃ C u₀ : ℝ, 0 < C ∧ ∀ u : ℝ, u₀ ≤ u →
    0 < expS u ∧ |Real.log (1 / expS u) - expI u| ≤ C ∧ 1 ≤ expJ D u ∧
      (expJ D u : ℝ) ≤ C * Real.log u ∧
      expS u * 2 ^ expJ D u ≤ Real.exp (-expI u + C * Real.log u) := by
  set a : ℝ := 10 * (D + 1) / 32 with haa
  have ha : 0 < a := by positivity
  refine ⟨a + 2, Real.exp 2, by linarith, fun u hu => ?_⟩
  obtain ⟨hi1, hs0, hslow, hsup⟩ := expS_bounds hu
  have hu1 : 1 ≤ u := le_trans (Real.one_le_exp (by norm_num)) hu
  have hL : 2 ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos 2) hu
    rwa [Real.log_exp] at this
  have hP : 1 ≤ expP u := Real.one_le_rpow hu1 (by norm_num)
  have hi0 : 0 < expI u := by linarith
  have hΛeq : Real.log (1 / expS u) = -Real.log (expS u) := by rw [one_div, Real.log_inv]
  -- `i ≤ Λ ≤ i + log 4`
  have hΛlow : expI u ≤ Real.log (1 / expS u) := by
    have := Real.log_le_log hs0 hsup
    rw [Real.log_exp] at this
    rw [hΛeq]; linarith
  have hΛup : Real.log (1 / expS u) ≤ expI u + 2 := by
    have := Real.log_le_log (by positivity) hslow
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at this
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      push_cast
      linarith
    rw [hΛeq]; linarith
  have hΛ0 : 0 < Real.log (1 / expS u) := lt_of_lt_of_le hi0 hΛlow
  have hnum : 0 < 10 * (D + 1) * expP u :=
    mul_pos (by positivity) (by linarith)
  have harg : 0 < 10 * (D + 1) * expP u / Real.log (1 / expS u) := div_pos hnum hΛ0
  have hJ1 : 1 ≤ expJ D u := Nat.one_le_ceil_iff.2 harg
  have hPi : 10 * (D + 1) * expP u / expI u = a * Real.log u := by
    have h1 : expP u ≠ 0 := by positivity
    have h2 : Real.log u ≠ 0 := by positivity
    rw [expI, haa]
    field_simp
  have hJ2 : (expJ D u : ℝ) ≤ a * Real.log u + 1 := by
    have h1 : (expJ D u : ℝ) < 10 * (D + 1) * expP u / Real.log (1 / expS u) + 1 :=
      Nat.ceil_lt_add_one harg.le
    have h2 : 10 * (D + 1) * expP u / Real.log (1 / expS u) ≤ a * Real.log u := by
      rw [← hPi]
      exact div_le_div_of_nonneg_left hnum.le hi0 hΛlow
    linarith
  have hJ3 : (expJ D u : ℝ) ≤ (a + 2) * Real.log u := by
    nlinarith
  refine ⟨hs0, ?_, hJ1, hJ3, ?_⟩
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · have h2 : (2 : ℝ) ^ expJ D u ≤ Real.exp (expJ D u) := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]) (expJ D u)
      rwa [← Real.exp_natCast_mul, mul_one] at h
    calc expS u * 2 ^ expJ D u
        ≤ Real.exp (-expI u) * Real.exp (expJ D u) :=
          mul_le_mul hsup h2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (-expI u + expJ D u) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-expI u + (a + 2) * Real.log u) := Real.exp_le_exp.2 (by linarith)

end AndersonEdge.Exposure
