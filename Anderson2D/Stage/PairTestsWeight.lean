module

public import Anderson2D.Stage.UnitFrame
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The pair weights of the pair tests

The weights of the pair tests (14.18) [wa:pair] of §14.9 of Proposition 8 [wa:prop]: the weight
`w₁`, the factors `H₁ = 1 + w₁` and `L₁`, the split of `w₁` over the cells (the display after
(14.21) [wa:sum]), the comparison of the powers of `H₁` with the moments of the fourth column
tests, the change of the weights in time, the exponents of the interpolation, the choice of the
constants, the capacity `A₀`, and the sum over the cells.

One weight serves both tests of §14.9. It is `(δ₁r)^k exp((δ₁ζr)^b)`, without `ζ` in the polynomial
factor: at `ζ = 0` it is the polynomial weight, and for `0 ≤ ζ ≤ 1` it dominates the exponential
weight. Its sums over the cells are bounded uniformly in `ζ`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-! ### The weights `w₁`, `H₁`, `L₁` -/

/-- The weight `(δ₁r)^k exp((δ₁ζr)^b)` of the pair tests of §14.9. -/
def pair_W (δ ζ b : ℝ) (k : ℕ) (r : ℝ) : ℝ := (δ * r) ^ k * Real.exp ((δ * ζ * r) ^ b)

/-- `H₁ = 1 + w₁` of §14.9. -/
def pair_H (δ ζ b : ℝ) (k : ℕ) (r : ℝ) : ℝ := 1 + pair_W δ ζ b k r

/-- `L₁(r) = (1 + r) exp(σ(δ₁ζr)^b)` of (14.21) [wa:sum]. -/
def pair_L (δ ζ b σ r : ℝ) : ℝ := (1 + r) * Real.exp (σ * (δ * ζ * r) ^ b)

/-- `σ_b = 2^b − 1`, the cost of adding a shorter length in the exponent `r^b`. -/
def pair_sig (b : ℝ) : ℝ := 2 ^ b - 1

/-- `0 < σ_b < 1` for `0 < b < 1`. -/
theorem pair_sig_bounds {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    0 < pair_sig b ∧ pair_sig b < 1 := by
  unfold pair_sig
  have h1 : (1 : ℝ) < 2 ^ b := Real.one_lt_rpow (by norm_num) hb
  have h2 : (2 : ℝ) ^ b < 2 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hb1
  rw [Real.rpow_one] at h2
  constructor <;> linarith

section Weight

variable {δ ζ b σ : ℝ} {k : ℕ} {r t : ℝ}

/-- `w₁ ≥ 0`. -/
theorem pair_W_nonneg (hδ : 0 ≤ δ) (hr : 0 ≤ r) : 0 ≤ pair_W δ ζ b k r := by
  unfold pair_W; positivity

/-- `H₁ ≥ 1`. -/
theorem pair_one_le_H (hδ : 0 ≤ δ) (hr : 0 ≤ r) : 1 ≤ pair_H δ ζ b k r := by
  unfold pair_H; linarith [pair_W_nonneg (ζ := ζ) (b := b) (k := k) hδ hr]

/-- `w₁ ≤ H₁`. -/
theorem pair_W_le_H : pair_W δ ζ b k r ≤ pair_H δ ζ b k r := by
  unfold pair_H; linarith

/-- `L₁ ≥ 1`, and even `L₁ ≥ 1 + r`. -/
theorem pair_add_le_L (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hσ : 0 ≤ σ) (hr : 0 ≤ r) :
    1 + r ≤ pair_L δ ζ b σ r := by
  unfold pair_L
  have h1 : 1 ≤ Real.exp (σ * (δ * ζ * r) ^ b) := Real.one_le_exp (by positivity)
  nlinarith

/-- The weight is monotone in the distance. -/
theorem pair_W_mono (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hb : 0 ≤ b) (ht : 0 ≤ t) (htr : t ≤ r) :
    pair_W δ ζ b k t ≤ pair_W δ ζ b k r := by
  have hp : (δ * t) ^ k ≤ (δ * r) ^ k :=
    pow_le_pow_left₀ (mul_nonneg hδ ht) (mul_le_mul_of_nonneg_left htr hδ) k
  have he : Real.exp ((δ * ζ * t) ^ b) ≤ Real.exp ((δ * ζ * r) ^ b) := by gcongr
  exact mul_le_mul hp he (Real.exp_pos _).le (pow_nonneg (mul_nonneg hδ (ht.trans htr)) k)

/-- At `ζ = 0` the weight is the polynomial weight of §14.9. -/
theorem pair_W_zero (hb : b ≠ 0) : pair_W δ 0 b k = pairWeightP δ k := by
  funext r
  simp [pair_W, pairWeightP, Real.zero_rpow hb]

/-- For `0 ≤ ζ ≤ 1` the weight dominates the exponential weight of §14.9. -/
theorem pair_weightE_le (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hr : 0 ≤ r) :
    pairWeightE δ ζ b k r ≤ pair_W δ ζ b k r := by
  unfold pairWeightE pair_W
  have h1 : δ * ζ * r ≤ δ * r := by
    have := mul_le_mul_of_nonneg_left hζ1 (mul_nonneg hδ hr)
    linarith
  gcongr

/-! ### The split over two and three legs -/

/-- Adding a shorter length `t ≤ r` costs at most `(2^b − 1)t^b` in the exponent. -/
theorem pair_rpow_add (hb : 0 < b) (hb1 : b ≤ 1) (ht : 0 ≤ t) (htr : t ≤ r) :
    (r + t) ^ b ≤ r ^ b + pair_sig b * t ^ b := by
  rcases ht.eq_or_lt with h0 | h0
  · subst h0; simp [Real.zero_rpow hb.ne']
  have hr : 0 < r := h0.trans_le htr
  have hc := Real.concaveOn_rpow hb.le hb1
  have hl0 : 0 ≤ t / r := by positivity
  have hl1 : 0 ≤ 1 - t / r := by rw [sub_nonneg, div_le_one hr]; exact htr
  have h1 := hc.2 (x := t) ht (y := r + t) (by simp only [Set.mem_Ici]; linarith) hl0 hl1 (by ring)
  have h2 := hc.2 (x := t) ht (y := r + t) (by simp only [Set.mem_Ici]; linarith) hl1 hl0 (by ring)
  have e1 : t / r * t + (1 - t / r) * (r + t) = r := by field_simp; ring
  have e2 : (1 - t / r) * t + t / r * (r + t) = 2 * t := by field_simp; ring
  simp only [smul_eq_mul] at h1 h2
  rw [e1] at h1
  rw [e2, Real.mul_rpow (by norm_num) ht] at h2
  unfold pair_sig
  nlinarith

/-- `(1 + x)^k ≤ 1 + 3^k x` for `0 ≤ x ≤ 2`. -/
theorem pair_one_add_pow (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 2) :
    (1 + x) ^ k ≤ 1 + 3 ^ k * x := by
  have h : (1 + x) ^ k ≤ 1 + (3 ^ k - 1) / 2 * x := by
    induction k with
    | zero => simp
    | succ n ih =>
      have h3 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
      have h4 : 0 ≤ ((3 : ℝ) ^ n - 1) / 2 * x * (2 - x) :=
        mul_nonneg (mul_nonneg (by linarith) hx) (by linarith)
      calc (1 + x) ^ (n + 1) = (1 + x) ^ n * (1 + x) := pow_succ _ _
        _ ≤ (1 + (3 ^ n - 1) / 2 * x) * (1 + x) := by gcongr
        _ ≤ 1 + (3 ^ (n + 1) - 1) / 2 * x := by rw [pow_succ]; nlinarith
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  nlinarith

/-- `w₁(r) ≤ eδ₁ r H₁(r)`. -/
theorem pair_W_le_mul (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hb : 0 ≤ b) (hk : 1 ≤ k)
    (hr : 0 ≤ r) : pair_W δ ζ b k r ≤ Real.exp 1 * (δ * r) * pair_H δ ζ b k r := by
  have hx : 0 ≤ δ * r := mul_nonneg hδ hr
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hW : 0 ≤ pair_W δ ζ b k r := pair_W_nonneg hδ hr
  rcases le_total (δ * r) 1 with h | h
  · have h1 : δ * ζ * r ≤ 1 := by nlinarith
    have h2 : (δ * ζ * r) ^ b ≤ 1 := Real.rpow_le_one (by positivity) h1 hb
    have h3 : (δ * r) ^ k ≤ δ * r := by
      simpa using pow_le_pow_of_le_one hx h hk
    have h4 : pair_W δ ζ b k r ≤ (δ * r) * Real.exp 1 := by
      unfold pair_W
      exact mul_le_mul h3 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le hx
    have h5 : (δ * r) * Real.exp 1 * 1 ≤ (δ * r) * Real.exp 1 * pair_H δ ζ b k r :=
      mul_le_mul_of_nonneg_left (pair_one_le_H hδ hr) (by positivity)
    linarith
  · have h1 : 1 ≤ Real.exp 1 * (δ * r) := by nlinarith
    have h2 : 1 * pair_W δ ζ b k r ≤ Real.exp 1 * (δ * r) * pair_H δ ζ b k r :=
      mul_le_mul h1 pair_W_le_H hW (by linarith)
    linarith

/-- The constant `e(1 + e)(1 + d')` of the split of `w₁` over the cells. -/
def pair_C (d' : ℝ) : ℝ := Real.exp 1 * (1 + Real.exp 1) * (1 + d')

/-- The split with the longer leg first: for `t ≤ r`,
`w₁(r + t + d') ≤ C(d') H₁(r) L₁(t)`. -/
private theorem pair_split_aux {d' : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) (hσ0 : 0 ≤ σ) (hσ : pair_sig b ≤ σ) (hk : 1 ≤ k)
    (hkδ : (3 : ℝ) ^ k * δ ≤ 1) (hd : 0 ≤ d') (hdδ : 3 * d' * δ ≤ 1) (ht : 0 ≤ t) (htr : t ≤ r) :
    pair_W δ ζ b k (r + t + d') ≤
      pair_C d' * (pair_H δ ζ b k r * pair_L δ ζ b σ t) := by
  have hr : 0 ≤ r := ht.trans htr
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hH : 1 ≤ pair_H δ ζ b k r := pair_one_le_H hδ hr
  have hL : 1 ≤ pair_L δ ζ b σ t := by linarith [pair_add_le_L (b := b) hδ hζ hσ0 ht]
  have hHL : 1 ≤ pair_H δ ζ b k r * pair_L δ ζ b σ t := by nlinarith
  rcases le_total r d' with h | h
  · have hs : δ * (r + t + d') ≤ 1 := by nlinarith
    have hs0 : 0 ≤ δ * (r + t + d') := by positivity
    have h1 : δ * ζ * (r + t + d') ≤ 1 := by nlinarith
    have h2 : (δ * ζ * (r + t + d')) ^ b ≤ 1 := Real.rpow_le_one (by positivity) h1 hb.le
    have h3 : pair_W δ ζ b k (r + t + d') ≤ 1 * Real.exp 1 := by
      unfold pair_W
      exact mul_le_mul (pow_le_one₀ hs0 hs) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (by norm_num)
    have h4 : Real.exp 1 ≤ pair_C d' := by
      unfold pair_C
      have : 1 ≤ (1 + Real.exp 1) * (1 + d') := by nlinarith
      nlinarith [Real.exp_pos 1]
    have h5 : 0 ≤ pair_C d' := by linarith
    nlinarith
  · rcases hr.eq_or_lt with h0 | h0
    · have hd0 : d' = 0 := le_antisymm (by linarith) hd
      have ht0 : t = 0 := le_antisymm (by linarith) ht
      have hW0 : pair_W δ ζ b k (r + t + d') = 0 := by
        have hk0 : k ≠ 0 := by omega
        rw [← h0, ht0, hd0]
        simp [pair_W, hk0]
      rw [hW0]
      have : 0 ≤ pair_C d' := by unfold pair_C; positivity
      positivity
    have hu0 : 0 ≤ (t + d') / r := by positivity
    have hu2 : (t + d') / r ≤ 2 := by rw [div_le_iff₀ h0]; linarith
    -- the polynomial factor
    have hp : (δ * (r + t + d')) ^ k ≤ (δ * r) ^ k * (1 + 3 ^ k * ((t + d') / r)) := by
      have e : δ * (r + t + d') = δ * r * (1 + (t + d') / r) := by field_simp; ring
      rw [e, mul_pow]
      exact mul_le_mul_of_nonneg_left (pair_one_add_pow k hu0 hu2) (by positivity)
    -- the exponential factor
    have hx : (δ * ζ * (r + t + d')) ^ b ≤ (δ * ζ * r) ^ b + σ * (δ * ζ * t) ^ b + 1 := by
      have e : δ * ζ * (r + t + d') = δ * ζ * r + δ * ζ * t + δ * ζ * d' := by ring
      have h1 : (δ * ζ * r + δ * ζ * t + δ * ζ * d') ^ b ≤
          (δ * ζ * r + δ * ζ * t) ^ b + (δ * ζ * d') ^ b := by
        have := NNReal.rpow_add_le_add_rpow (⟨δ * ζ * r + δ * ζ * t, by positivity⟩ : NNReal)
          ⟨δ * ζ * d', by positivity⟩ hb.le hb1
        exact_mod_cast this
      have h2 := pair_rpow_add (b := b) (r := δ * ζ * r) (t := δ * ζ * t) hb hb1
        (by positivity) (mul_le_mul_of_nonneg_left htr (by positivity))
      have h3 : δ * ζ * d' ≤ 1 := by nlinarith [mul_nonneg hd hδ]
      have h4 : (δ * ζ * d') ^ b ≤ 1 := Real.rpow_le_one (by positivity) h3 hb.le
      have h5 : pair_sig b * (δ * ζ * t) ^ b ≤ σ * (δ * ζ * t) ^ b :=
        mul_le_mul_of_nonneg_right hσ (by positivity)
      rw [e]; linarith
    have hW : pair_W δ ζ b k (r + t + d') ≤
        pair_W δ ζ b k r * (1 + 3 ^ k * ((t + d') / r)) *
          (Real.exp (σ * (δ * ζ * t) ^ b) * Real.exp 1) := by
      calc pair_W δ ζ b k (r + t + d')
          ≤ (δ * r) ^ k * (1 + 3 ^ k * ((t + d') / r)) *
              Real.exp ((δ * ζ * r) ^ b + σ * (δ * ζ * t) ^ b + 1) := by
            unfold pair_W
            exact mul_le_mul hp (Real.exp_le_exp.2 hx) (Real.exp_pos _).le (by positivity)
        _ = _ := by unfold pair_W; rw [Real.exp_add, Real.exp_add]; ring
    have hW2 : pair_W δ ζ b k r * (1 + 3 ^ k * ((t + d') / r)) ≤
        pair_H δ ζ b k r * ((1 + Real.exp 1) * (1 + d') * (1 + t)) := by
      have h1 := pair_W_le_mul (ζ := ζ) (b := b) hδ hζ hζ1 hb.le hk hr
      have h2 : pair_W δ ζ b k r * (3 ^ k * ((t + d') / r)) ≤
          Real.exp 1 * (t + d') * pair_H δ ζ b k r := by
        calc pair_W δ ζ b k r * (3 ^ k * ((t + d') / r))
            ≤ Real.exp 1 * (δ * r) * pair_H δ ζ b k r * (3 ^ k * ((t + d') / r)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (3 ^ k * δ) * (Real.exp 1 * (t + d') * pair_H δ ζ b k r) := by field_simp
          _ ≤ 1 * (Real.exp 1 * (t + d') * pair_H δ ζ b k r) :=
              mul_le_mul_of_nonneg_right hkδ (by positivity)
          _ = _ := one_mul _
      have h3 : pair_W δ ζ b k r ≤ pair_H δ ζ b k r := pair_W_le_H
      have h4 : 1 + Real.exp 1 * (t + d') ≤ (1 + Real.exp 1) * (1 + d') * (1 + t) := by
        nlinarith [mul_nonneg hd ht, Real.exp_pos 1, mul_nonneg (Real.exp_pos 1).le
          (mul_nonneg hd ht)]
      calc pair_W δ ζ b k r * (1 + 3 ^ k * ((t + d') / r))
          = pair_W δ ζ b k r + pair_W δ ζ b k r * (3 ^ k * ((t + d') / r)) := by ring
        _ ≤ pair_H δ ζ b k r * (1 + Real.exp 1 * (t + d')) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by linarith)
    calc pair_W δ ζ b k (r + t + d')
        ≤ _ := hW
      _ ≤ pair_H δ ζ b k r * ((1 + Real.exp 1) * (1 + d') * (1 + t)) *
            (Real.exp (σ * (δ * ζ * t) ^ b) * Real.exp 1) :=
          mul_le_mul_of_nonneg_right hW2 (by positivity)
      _ = _ := by unfold pair_C pair_L; ring

/-- The split of `w₁` over the cells, §14.9, the display after (14.21) [wa:sum]:
`w₁(r + t + d') ≤ C(d')(H₁(r)L₁(t) + H₁(t)L₁(r))` when `3^kδ₁ ≤ 1` and `3d'δ₁ ≤ 1`. The constant
does not depend on `k`, `δ₁`, `ζ`. -/
theorem pair_split {d' : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) (hσ0 : 0 ≤ σ) (hσ : pair_sig b ≤ σ) (hk : 1 ≤ k)
    (hkδ : (3 : ℝ) ^ k * δ ≤ 1) (hd : 0 ≤ d') (hdδ : 3 * d' * δ ≤ 1) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    pair_W δ ζ b k (r + t + d') ≤ pair_C d' *
      (pair_H δ ζ b k r * pair_L δ ζ b σ t +
        pair_H δ ζ b k t * pair_L δ ζ b σ r) := by
  have hC : 0 ≤ pair_C d' := by unfold pair_C; positivity
  have h1 : 0 ≤ pair_H δ ζ b k r * pair_L δ ζ b σ t :=
    mul_nonneg (by linarith [pair_one_le_H (ζ := ζ) (b := b) (k := k) hδ hr])
      (by linarith [pair_add_le_L (b := b) hδ hζ hσ0 ht])
  have h2 : 0 ≤ pair_H δ ζ b k t * pair_L δ ζ b σ r :=
    mul_nonneg (by linarith [pair_one_le_H (ζ := ζ) (b := b) (k := k) hδ ht])
      (by linarith [pair_add_le_L (b := b) hδ hζ hσ0 hr])
  rcases le_total t r with h | h
  · refine (pair_split_aux hb hb1 hδ hζ hζ1 hσ0 hσ hk hkδ hd hdδ ht h).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  · rw [add_comm r t]
    refine (pair_split_aux hb hb1 hδ hζ hζ1 hσ0 hσ hk hkδ hd hdδ hr h).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hC

/-- The split for `H₁ = 1 + w₁`. -/
theorem pair_split_H {d' : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) (hσ0 : 0 ≤ σ) (hσ : pair_sig b ≤ σ) (hk : 1 ≤ k)
    (hkδ : (3 : ℝ) ^ k * δ ≤ 1) (hd : 0 ≤ d') (hdδ : 3 * d' * δ ≤ 1) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    pair_H δ ζ b k (r + t + d') ≤ (pair_C d' + 1) *
      (pair_H δ ζ b k r * pair_L δ ζ b σ t +
        pair_H δ ζ b k t * pair_L δ ζ b σ r) := by
  have h := pair_split (σ := σ) hb hb1 hδ hζ hζ1 hσ0 hσ hk hkδ hd hdδ hr ht
  have h1 := pair_one_le_H (ζ := ζ) (b := b) (k := k) hδ hr
  have h2 := pair_add_le_L (b := b) (σ := σ) hδ hζ hσ0 ht
  have h3 := pair_one_le_H (ζ := ζ) (b := b) (k := k) hδ ht
  have h4 := pair_add_le_L (b := b) (σ := σ) hδ hζ hσ0 hr
  have h5 : 1 ≤ pair_H δ ζ b k r * pair_L δ ζ b σ t := by nlinarith
  have h6 : 0 ≤ pair_H δ ζ b k t * pair_L δ ζ b σ r :=
    mul_nonneg (by linarith) (by linarith)
  unfold pair_H at h h5 h6 ⊢
  linarith

/-- `L₁` is submultiplicative: `L₁(r + t + d') ≤ e(1 + d')L₁(r)L₁(t)` for `σ ≤ 1`. -/
theorem pair_L_add {d' : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hd : 0 ≤ d') (hdδ : 3 * d' * δ ≤ 1) (hr : 0 ≤ r)
    (ht : 0 ≤ t) : pair_L δ ζ b σ (r + t + d') ≤
      Real.exp 1 * (1 + d') * (pair_L δ ζ b σ r * pair_L δ ζ b σ t) := by
  have hx : (δ * ζ * (r + t + d')) ^ b ≤ (δ * ζ * r) ^ b + (δ * ζ * t) ^ b + 1 := by
    have e : δ * ζ * (r + t + d') = δ * ζ * r + δ * ζ * t + δ * ζ * d' := by ring
    have h1 : (δ * ζ * r + δ * ζ * t + δ * ζ * d') ^ b ≤
        (δ * ζ * r + δ * ζ * t) ^ b + (δ * ζ * d') ^ b := by
      have := NNReal.rpow_add_le_add_rpow (⟨δ * ζ * r + δ * ζ * t, by positivity⟩ : NNReal)
        ⟨δ * ζ * d', by positivity⟩ hb.le hb1
      exact_mod_cast this
    have h2 : (δ * ζ * r + δ * ζ * t) ^ b ≤ (δ * ζ * r) ^ b + (δ * ζ * t) ^ b := by
      have := NNReal.rpow_add_le_add_rpow (⟨δ * ζ * r, by positivity⟩ : NNReal)
        ⟨δ * ζ * t, by positivity⟩ hb.le hb1
      exact_mod_cast this
    have h3 : δ * ζ * d' ≤ 1 := by nlinarith [mul_nonneg hd hδ]
    have h4 : (δ * ζ * d') ^ b ≤ 1 := Real.rpow_le_one (by positivity) h3 hb.le
    rw [e]; linarith
  have h1 : Real.exp (σ * (δ * ζ * (r + t + d')) ^ b) ≤
      Real.exp (σ * (δ * ζ * r) ^ b) * Real.exp (σ * (δ * ζ * t) ^ b) * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hx hσ0
    linarith
  have h2 : 1 + (r + t + d') ≤ (1 + d') * ((1 + r) * (1 + t)) := by
    nlinarith [mul_nonneg hr ht, mul_nonneg hd hr, mul_nonneg hd ht,
      mul_nonneg hd (mul_nonneg hr ht)]
  unfold pair_L
  calc (1 + (r + t + d')) * Real.exp (σ * (δ * ζ * (r + t + d')) ^ b)
      ≤ (1 + d') * ((1 + r) * (1 + t)) *
          (Real.exp (σ * (δ * ζ * r) ^ b) * Real.exp (σ * (δ * ζ * t) ^ b) * Real.exp 1) :=
        mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- The split of `H₁` over three legs with two cell diameters, for the drift
`D_sC𝒱CD_s` of (14.19) [wa:bounds]: the full weight sits on one leg and `L₁` on the other two. -/
theorem pair_split_three {d' q : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hσ : pair_sig b ≤ σ) (hk : 1 ≤ k)
    (hkδ : (3 : ℝ) ^ k * δ ≤ 1) (hd : 0 ≤ d') (hdδ : 3 * d' * δ ≤ 1) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (ht : 0 ≤ t) :
    pair_H δ ζ b k (r + q + d' + t + d') ≤ (pair_C d' + 1) ^ 2 *
      (pair_H δ ζ b k r * pair_L δ ζ b σ q * pair_L δ ζ b σ t +
        pair_L δ ζ b σ r * pair_H δ ζ b k q * pair_L δ ζ b σ t +
        pair_L δ ζ b σ r * pair_L δ ζ b σ q * pair_H δ ζ b k t) := by
  have h1 := pair_split_H (σ := σ) (r := r + q + d') (t := t) hb hb1 hδ hζ hζ1 hσ0 hσ hk hkδ
    hd hdδ (by positivity) ht
  have h2 := pair_split_H (σ := σ) (r := r) (t := q) hb hb1 hδ hζ hζ1 hσ0 hσ hk hkδ
    hd hdδ hr hq
  have h3 := pair_L_add (r := r) (t := q) hb hb1 hδ hζ hζ1 hσ0 hσ1 hd hdδ hr hq
  have hLt := pair_add_le_L (b := b) (σ := σ) hδ hζ hσ0 ht
  have hLr := pair_add_le_L (b := b) (σ := σ) hδ hζ hσ0 hr
  have hLq := pair_add_le_L (b := b) (σ := σ) hδ hζ hσ0 hq
  have hHt := pair_one_le_H (ζ := ζ) (b := b) (k := k) hδ ht
  have hC1 : Real.exp 1 * (1 + d') ≤ pair_C d' + 1 := by
    unfold pair_C
    have : 0 ≤ Real.exp 1 * Real.exp 1 * (1 + d') := by positivity
    linarith
  have hC0 : 0 ≤ pair_C d' + 1 := by unfold pair_C; positivity
  set c := pair_C d' + 1
  set Hr := pair_H δ ζ b k r
  set Hq := pair_H δ ζ b k q
  set Ht := pair_H δ ζ b k t
  set Lr := pair_L δ ζ b σ r
  set Lq := pair_L δ ζ b σ q
  set Lt := pair_L δ ζ b σ t
  have hLt0 : 0 ≤ Lt := by linarith
  have hLrq : 0 ≤ Lr * Lq := mul_nonneg (by linarith) (by linarith)
  calc pair_H δ ζ b k (r + q + d' + t + d')
      ≤ c * (pair_H δ ζ b k (r + q + d') * Lt + Ht * pair_L δ ζ b σ (r + q + d')) := h1
    _ ≤ c * (c * (Hr * Lq + Hq * Lr) * Lt + Ht * (c * (Lr * Lq))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC0
        · exact mul_le_mul_of_nonneg_right h2 hLt0
        · exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right hC1 hLrq))
            (by linarith)
    _ = _ := by ring

/-! ### Decay of the weights and the interpolated blocks -/

/-- `1 + r ≤ (2/δ)max(1, δr)` in the form used for `δ ≤ 1 ≤ δr`. -/
private theorem pair_one_add_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : 1 ≤ δ * r) :
    1 + r ≤ 2 / δ * (δ * r) := by
  have hr : 1 ≤ r := by
    by_contra hc
    push Not at hc
    nlinarith
  have : 2 / δ * (δ * r) = 2 * r := by field_simp
  rw [this]; linarith

/-- Powers of `1 + r` and an exponential of rate `σ ≤ θ` are absorbed by `H₁^θ` when `p ≤ θk`,
with a constant that depends on `δ₁` and `p` only: `ζ` does not enter. -/
theorem pair_decay {θ : ℝ} {p : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hb : 0 ≤ b) (hσθ : σ ≤ θ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hp : (p : ℝ) ≤ θ * k) (hr : 0 ≤ r) :
    (1 + r) ^ p * Real.exp (σ * (δ * ζ * r) ^ b) ≤
      (2 / δ) ^ p * Real.exp 1 * pair_H δ ζ b k r ^ θ := by
  have hH := pair_one_le_H (ζ := ζ) (b := b) (k := k) hδ.le hr
  have hHθ : 1 ≤ pair_H δ ζ b k r ^ θ := Real.one_le_rpow hH hθ
  have hx0 : 0 ≤ (δ * ζ * r) ^ b := by positivity
  have hexp : Real.exp (σ * (δ * ζ * r) ^ b) ≤ Real.exp (θ * (δ * ζ * r) ^ b) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hσθ hx0)
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  rcases le_total (δ * r) 1 with h | h
  · have h1 : δ * ζ * r ≤ 1 := by nlinarith [mul_nonneg hδ.le hr]
    have h2 : (δ * ζ * r) ^ b ≤ 1 := Real.rpow_le_one (by positivity) h1 hb
    have h3 : 1 + r ≤ 2 / δ := by rw [le_div_iff₀ hδ]; nlinarith
    have h4 : Real.exp (σ * (δ * ζ * r) ^ b) ≤ Real.exp 1 :=
      hexp.trans (Real.exp_le_exp.2 (by nlinarith))
    calc (1 + r) ^ p * Real.exp (σ * (δ * ζ * r) ^ b) ≤ (2 / δ) ^ p * Real.exp 1 := by
          gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hHθ
  · have h1 : (1 + r) ^ p ≤ (2 / δ) ^ p * (δ * r) ^ (θ * k) := by
      calc (1 + r) ^ p ≤ (2 / δ * (δ * r)) ^ p :=
            pow_le_pow_left₀ (by linarith) (pair_one_add_le hδ hδ1 h) p
        _ = (2 / δ) ^ p * (δ * r) ^ (p : ℝ) := by rw [mul_pow, Real.rpow_natCast]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h hp) (by positivity)
    have h2 : (δ * r) ^ (θ * k) * Real.exp (θ * (δ * ζ * r) ^ b) = pair_W δ ζ b k r ^ θ := by
      unfold pair_W
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      congr 2 <;> ring
    have h3 : pair_W δ ζ b k r ^ θ ≤ pair_H δ ζ b k r ^ θ :=
      Real.rpow_le_rpow (pair_W_nonneg hδ.le hr) pair_W_le_H hθ
    calc (1 + r) ^ p * Real.exp (σ * (δ * ζ * r) ^ b)
        ≤ (2 / δ) ^ p * (δ * r) ^ (θ * k) * Real.exp (θ * (δ * ζ * r) ^ b) := by gcongr
      _ = (2 / δ) ^ p * pair_W δ ζ b k r ^ θ := by rw [mul_assoc, h2]
      _ ≤ (2 / δ) ^ p * Real.exp 1 * pair_H δ ζ b k r ^ θ := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [Real.rpow_nonneg (pair_W_nonneg (ζ := ζ) (b := b) (k := k) hδ.le hr) θ]

/-- `(1 + r)^p L₁(r) ≤ (2/δ)^{p+1} e H₁(r)^θ` for `σ ≤ θ ≤ 1` and `p + 1 ≤ θk`. -/
theorem pair_L_decay {θ : ℝ} {p : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hb : 0 ≤ b) (hσθ : σ ≤ θ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hp : (p : ℝ) + 1 ≤ θ * k)
    (hr : 0 ≤ r) :
    (1 + r) ^ p * pair_L δ ζ b σ r ≤
      (2 / δ) ^ (p + 1) * Real.exp 1 * pair_H δ ζ b k r ^ θ := by
  have h := pair_decay (k := k) (σ := σ) (p := p + 1) hδ hδ1 hζ hζ1 hb hσθ hθ hθ1
    (by push_cast; exact hp) hr
  unfold pair_L
  rwa [← mul_assoc, ← pow_succ]

/-- Interpolation of the two bounds (14.18) [wa:pair] on one block at the fraction `θ`: if
`N ≤ A²` and `w₁N ≤ A^{2.2}` with `A ≥ 1`, then `N H₁^θ ≤ 2A^{2 + .2θ}`. -/
theorem pair_interp {θ N A w : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hN : 0 ≤ N) (hA : 1 ≤ A)
    (hw : 0 ≤ w) (h1 : N ≤ A ^ 2) (h2 : w * N ≤ A ^ (2.2 : ℝ)) :
    N * (1 + w) ^ θ ≤ 2 * A ^ (2 + 0.2 * θ) := by
  have hA0 : 0 < A := by linarith
  have h1' : N ≤ A ^ (2 : ℝ) := by rwa [Real.rpow_ofNat]
  have h3 : A ^ (2 : ℝ) ≤ A ^ (2.2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have h4 : N * (1 + w) ≤ 2 * A ^ (2.2 : ℝ) := by
    calc N * (1 + w) = N + w * N := by ring
      _ ≤ A ^ (2.2 : ℝ) + A ^ (2.2 : ℝ) := add_le_add (h1'.trans h3) h2
      _ = _ := (two_mul _).symm
  have hs : N * (1 + w) ^ θ = N ^ (1 - θ) * (N * (1 + w)) ^ θ := by
    rw [Real.mul_rpow hN (by linarith)]
    rcases hN.eq_or_lt with h0 | h0
    · subst h0
      rcases hθ.eq_or_lt with h5 | h5
      · subst h5; simp
      · rw [Real.zero_rpow h5.ne']; simp
    · rw [← mul_assoc, ← Real.rpow_add h0]; simp
  rw [hs]
  calc N ^ (1 - θ) * (N * (1 + w)) ^ θ
      ≤ (A ^ (2 : ℝ)) ^ (1 - θ) * (2 * A ^ (2.2 : ℝ)) ^ θ :=
        mul_le_mul (Real.rpow_le_rpow hN h1' (by linarith))
          (Real.rpow_le_rpow (by positivity) h4 hθ) (by positivity) (by positivity)
    _ = (2 : ℝ) ^ θ * A ^ (2 + 0.2 * θ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hA0.le,
          ← Real.rpow_mul hA0.le, mul_left_comm, ← Real.rpow_add hA0]
        congr 2; ring
    _ ≤ 2 * A ^ (2 + 0.2 * θ) := by
        have : (2 : ℝ) ^ θ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
        rw [Real.rpow_one] at this
        exact mul_le_mul_of_nonneg_right this (by positivity)

/-- The mean part of the first bound of (14.21) [wa:sum] on one cell at distance `r`: with
`N ≤ A²`, `w₁(r)N ≤ A^{2.2}`, `σ ≤ θ ≤ 1` and `3 ≤ θk`,
`(L₁(r)N)² ≤ 4e²(2/δ₁)⁶A^{4 + .4θ}(1 + r)^{−4}`. The constant does not depend on `ζ`. -/
theorem pair_cell_mean {θ N A : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hb : 0 ≤ b) (hσ0 : 0 ≤ σ) (hσθ : σ ≤ θ) (hθ1 : θ ≤ 1) (hk : 3 ≤ θ * k) (hr : 0 ≤ r)
    (hN : 0 ≤ N) (hA : 1 ≤ A) (h1 : N ≤ A ^ 2)
    (h2 : pair_W δ ζ b k r * N ≤ A ^ (2.2 : ℝ)) :
    (pair_L δ ζ b σ r * N) ^ 2 ≤
      4 * Real.exp 1 ^ 2 * (2 / δ) ^ 6 * A ^ (4 + 0.4 * θ) / (1 + r) ^ 4 := by
  have hθ : 0 ≤ θ := hσ0.trans hσθ
  have hA0 : 0 < A := by linarith
  have hL0 : 0 ≤ pair_L δ ζ b σ r := by
    linarith [pair_add_le_L (b := b) hδ.le hζ hσ0 hr]
  have hd := pair_L_decay (k := k) (p := 2) hδ hδ1 hζ hζ1 hb hσθ hθ hθ1
    (by push_cast; linarith) hr
  have hi := pair_interp hθ hθ1 hN hA (pair_W_nonneg hδ.le hr) h1 h2
  have h3 : (1 + r) ^ 2 * (pair_L δ ζ b σ r * N) ≤
      (2 / δ) ^ 3 * Real.exp 1 * (2 * A ^ (2 + 0.2 * θ)) := by
    calc (1 + r) ^ 2 * (pair_L δ ζ b σ r * N)
        = ((1 + r) ^ 2 * pair_L δ ζ b σ r) * N := by ring
      _ ≤ ((2 / δ) ^ 3 * Real.exp 1 * pair_H δ ζ b k r ^ θ) * N :=
          mul_le_mul_of_nonneg_right hd hN
      _ = (2 / δ) ^ 3 * Real.exp 1 * (N * (1 + pair_W δ ζ b k r) ^ θ) := by
          unfold pair_H; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  have h5 : (A ^ (2 + 0.2 * θ)) ^ 2 = A ^ (4 + 0.4 * θ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]; congr 1; push_cast; ring
  rw [le_div_iff₀ (by positivity)]
  calc (pair_L δ ζ b σ r * N) ^ 2 * (1 + r) ^ 4
      = ((1 + r) ^ 2 * (pair_L δ ζ b σ r * N)) ^ 2 := by ring
    _ ≤ _ := h4
    _ = 4 * Real.exp 1 ^ 2 * (2 / δ) ^ 6 * (A ^ (2 + 0.2 * θ)) ^ 2 := by ring
    _ = _ := by rw [h5]

/-! ### Powers of the weights against the fourth column tests -/

/-- An exponential of small rate is bounded by the fourth power of the row weight of (14.12)
[wa:decline]: `exp(Q(δζr)^b) ≤ e^{4τ}(1 + w(r)⁴)` when `Qδ^b ≤ 4τδ_R^b`. The ramp `ζ` is the same
on both sides. -/
theorem pair_exp_le_rowWt {δR τ Q : ℝ} (hδ : 0 ≤ δ) (hδR : 0 < δR) (hζ : 0 ≤ ζ) (hb : 0 ≤ b)
    (hτ : 0 ≤ τ) (hQ : Q * δ ^ b ≤ 4 * τ * δR ^ b) (hr : 0 ≤ r) :
    Real.exp (Q * (δ * ζ * r) ^ b) ≤ Real.exp (4 * τ) * (1 + rowWt δR ζ b τ r ^ 4) := by
  have h1 : Q * (δ * ζ * r) ^ b ≤ 4 * τ * (δR * ζ * r) ^ b := by
    rw [mul_assoc δ, mul_assoc δR, Real.mul_rpow hδ (by positivity),
      Real.mul_rpow hδR.le (by positivity)]
    have := mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ (ζ * r) ^ b)
    linarith
  have hy : 0 ≤ δR * ζ * r := by positivity
  have hw : 0 ≤ rowWt δR ζ b τ r ^ 4 := by unfold rowWt rowH; positivity
  have hτ1 : 1 ≤ Real.exp (4 * τ) := Real.one_le_exp (by positivity)
  rcases le_total (δR * ζ * r) 1 with h | h
  · have h2 : (δR * ζ * r) ^ b ≤ 1 := Real.rpow_le_one hy h hb
    calc Real.exp (Q * (δ * ζ * r) ^ b) ≤ Real.exp (4 * τ) :=
          Real.exp_le_exp.2 (h1.trans (by nlinarith))
      _ ≤ _ := le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)
  · have h2 : Real.exp (4 * τ * (δR * ζ * r) ^ b) ≤ rowWt δR ζ b τ r ^ 4 := by
      unfold rowWt rowH
      rw [mul_pow, ← Real.exp_mul, ← Real.exp_natCast_mul]
      have h3 : (1 : ℝ) ≤ ((δR * ζ * r) ^ 400) ^ 4 := one_le_pow₀ (one_le_pow₀ h)
      refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left (Real.exp_pos _).le h3)
      congr 1; push_cast; ring
    calc Real.exp (Q * (δ * ζ * r) ^ b) ≤ rowWt δR ζ b τ r ^ 4 :=
          (Real.exp_le_exp.2 h1).trans h2
      _ ≤ _ := by nlinarith

/-- A polynomial of degree `M < N` times an exponential of small rate is bounded by the tests of
§14.8 at order `N` and of (14.12) [wa:decline], with constants that do not depend on `ζ`:
`(1 + r)^M exp(Q(δζr)^b) ≤ C(1 + (δ_l r)^N + w(r)⁴)` for `δ ≤ δ_*`. -/
theorem pair_poly_exp_le {δR τ δl Q : ℝ} {M N : ℕ} (hMN : M < N) (hδR : 0 < δR)
    (hδl : 0 < δl) (hδl1 : δl ≤ 1) (hb : 0 < b) (hτ : 0 < τ) (hQ : 0 ≤ Q) :
    ∃ δs C : ℝ, 0 < δs ∧ 0 < C ∧ ∀ δ ζ r : ℝ, 0 ≤ δ → δ ≤ δs → 0 ≤ ζ → 0 ≤ r →
      (1 + r) ^ M * Real.exp (Q * (δ * ζ * r) ^ b) ≤
        C * (1 + (δl * r) ^ N + rowWt δR ζ b τ r ^ 4) := by
  set q : ℝ := Q * (M + 1) with hq
  have hq0 : 0 ≤ q := by positivity
  set δs : ℝ := δR * (4 * τ / (q + 1)) ^ (1 / b) with hδs
  refine ⟨δs, (2 / δl) ^ N + Real.exp (4 * τ), by positivity, by positivity, ?_⟩
  intro δ ζ r hδ hδδ hζ hr
  have hw : 0 ≤ rowWt δR ζ b τ r ^ 4 := by unfold rowWt rowH; positivity
  have hx : 0 ≤ (δ * ζ * r) ^ b := by positivity
  have hrate : q * δ ^ b ≤ 4 * τ * δR ^ b := by
    have h1 : δ ^ b ≤ δs ^ b := Real.rpow_le_rpow hδ hδδ hb.le
    have h2 : δs ^ b = δR ^ b * (4 * τ / (q + 1)) := by
      rw [hδs, Real.mul_rpow hδR.le (by positivity), ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hb.ne', Real.rpow_one]
    have h3 : q * (4 * τ / (q + 1)) ≤ 4 * τ := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
    calc q * δ ^ b ≤ q * (δR ^ b * (4 * τ / (q + 1))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2.le) hq0
      _ = δR ^ b * (q * (4 * τ / (q + 1))) := by ring
      _ ≤ δR ^ b * (4 * τ) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have hlr : 0 ≤ (δl * r) ^ N := by positivity
  have hN : (1 + r) ^ N ≤ (2 / δl) ^ N * (1 + (δl * r) ^ N) := by
    rcases le_total (δl * r) 1 with h | h
    · have h3 : 1 + r ≤ 2 / δl := by rw [le_div_iff₀ hδl]; nlinarith
      calc (1 + r) ^ N ≤ (2 / δl) ^ N := pow_le_pow_left₀ (by linarith) h3 N
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
    · calc (1 + r) ^ N ≤ (2 / δl * (δl * r)) ^ N :=
            pow_le_pow_left₀ (by linarith) (pair_one_add_le hδl hδl1 h) N
        _ = (2 / δl) ^ N * (δl * r) ^ N := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rcases le_total (Real.exp (Q * (δ * ζ * r) ^ b)) (1 + r) with h | h
  · have h1 : (1 + r) ^ M * Real.exp (Q * (δ * ζ * r) ^ b) ≤ (1 + r) ^ N := by
      calc (1 + r) ^ M * Real.exp (Q * (δ * ζ * r) ^ b) ≤ (1 + r) ^ M * (1 + r) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = (1 + r) ^ (M + 1) := (pow_succ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ (by linarith) hMN
    have h2 : 0 ≤ (2 / δl) ^ N * rowWt δR ζ b τ r ^ 4 := by positivity
    have h3 : 0 ≤ Real.exp (4 * τ) * (1 + (δl * r) ^ N + rowWt δR ζ b τ r ^ 4) := by positivity
    linarith
  · have h1 : (1 + r) ^ M * Real.exp (Q * (δ * ζ * r) ^ b) ≤ Real.exp (q * (δ * ζ * r) ^ b) := by
      calc (1 + r) ^ M * Real.exp (Q * (δ * ζ * r) ^ b)
          ≤ Real.exp (Q * (δ * ζ * r) ^ b) ^ M * Real.exp (Q * (δ * ζ * r) ^ b) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h M) (Real.exp_pos _).le
        _ = Real.exp (q * (δ * ζ * r) ^ b) := by
            rw [← pow_succ, ← Real.exp_natCast_mul]; congr 1; rw [hq]; push_cast; ring
    have h2 := pair_exp_le_rowWt (ζ := ζ) hδ hδR hζ hb.le hτ.le hrate hr
    have h3 : 0 ≤ (2 / δl) ^ N * (1 + (δl * r) ^ N + rowWt δR ζ b τ r ^ 4) := by positivity
    have h4 : 0 ≤ Real.exp (4 * τ) * (δl * r) ^ N := by positivity
    linarith

/-- The powers `H₁^p` of §14.9 are bounded by the tests of §14.8 at order `4l' > pk` and of (14.12)
[wa:decline], for `δ₁ ≤ δ_*`, with a constant that does not depend on `δ₁` and `ζ`. -/
theorem pair_H_pow_le {δR τ δl : ℝ} {p N : ℕ} (hN : p * k < N) (hδR : 0 < δR)
    (hδl : 0 < δl) (hδl1 : δl ≤ 1) (hb : 0 < b) (hτ : 0 < τ) :
    ∃ δs C : ℝ, 0 < δs ∧ 0 < C ∧ ∀ δ ζ r : ℝ, 0 ≤ δ → δ ≤ δs → 0 ≤ ζ → 0 ≤ r →
      pair_H δ ζ b k r ^ p ≤ C * (1 + (δl * r) ^ N + rowWt δR ζ b τ r ^ 4) := by
  obtain ⟨δs, C, hδs, hC, h⟩ := pair_poly_exp_le (Q := p) hN hδR hδl hδl1 hb hτ
    (Nat.cast_nonneg p)
  refine ⟨min δs 1, 2 ^ p * C, by positivity, by positivity, ?_⟩
  intro δ ζ r hδ hδδ hζ hr
  have hδ1 : δ ≤ 1 := hδδ.trans (min_le_right _ _)
  have h1 := h δ ζ r hδ (hδδ.trans (min_le_left _ _)) hζ hr
  have hx : 0 ≤ (δ * ζ * r) ^ b := by positivity
  have h2 : pair_H δ ζ b k r ≤ 2 * ((1 + r) ^ k * Real.exp ((δ * ζ * r) ^ b)) := by
    have h3 : (δ * r) ^ k ≤ (1 + r) ^ k := pow_le_pow_left₀ (by positivity) (by nlinarith) k
    have h4 : 1 ≤ (1 + r) ^ k := one_le_pow₀ (by linarith)
    have h5 : 1 ≤ Real.exp ((δ * ζ * r) ^ b) := Real.one_le_exp hx
    unfold pair_H pair_W
    nlinarith [mul_le_mul_of_nonneg_right h3 (Real.exp_pos ((δ * ζ * r) ^ b)).le]
  calc pair_H δ ζ b k r ^ p
      ≤ (2 * ((1 + r) ^ k * Real.exp ((δ * ζ * r) ^ b))) ^ p :=
        pow_le_pow_left₀ (by linarith [pair_one_le_H (ζ := ζ) (b := b) (k := k) hδ hr]) h2 p
    _ = 2 ^ p * ((1 + r) ^ (p * k) * Real.exp (p * (δ * ζ * r) ^ b)) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_natCast_mul, mul_comm k p]
    _ ≤ 2 ^ p * (C * (1 + (δl * r) ^ N + rowWt δR ζ b τ r ^ 4)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- The low moment of the first bound of (14.21) [wa:sum]: for every `η > 0` and `δ₁ ≤ δ_*`,
`(1 + r)⁸ exp(4(δ₁ζr)^b) ≤ 2(1 + r)⁸ + η(1 + (δ_l r)^{400} + w(r)⁴)`. So the moment with the
exponential factor is at most twice the polynomial moment plus a small multiple of the tests. -/
theorem pair_low_moment {δR τ δl η : ℝ} (hδR : 0 < δR) (hδl : 0 < δl) (hδl1 : δl ≤ 1)
    (hb : 0 < b) (hτ : 0 < τ) (hη : 0 < η) :
    ∃ δs : ℝ, 0 < δs ∧ ∀ δ ζ r : ℝ, 0 ≤ δ → δ ≤ δs → 0 ≤ ζ → ζ ≤ 1 → 0 ≤ r →
      (1 + r) ^ 8 * Real.exp (4 * (δ * ζ * r) ^ b) ≤
        2 * (1 + r) ^ 8 + η * (1 + (δl * r) ^ 400 + rowWt δR ζ b τ r ^ 4) := by
  obtain ⟨δs, C, hδs, hC, h⟩ := pair_poly_exp_le (M := 9) (N := 400) (Q := 4) (by norm_num)
    hδR hδl hδl1 hb hτ (by norm_num)
  set x₀ : ℝ := (1 / 8 : ℝ) ^ (1 / b) with hx₀
  have hx0 : 0 < x₀ := by positivity
  refine ⟨min δs (η * x₀ / C), by positivity, ?_⟩
  intro δ ζ r hδ hδδ hζ hζ1 hr
  have h1 := h δ ζ r hδ (hδδ.trans (min_le_left _ _)) hζ hr
  have hδ2 : δ * C ≤ η * x₀ := by
    have := hδδ.trans (min_le_right _ _)
    rwa [le_div_iff₀ hC] at this
  set T : ℝ := 1 + (δl * r) ^ 400 + rowWt δR ζ b τ r ^ 4 with hT
  have hT0 : 0 ≤ T := by
    have : 0 ≤ rowWt δR ζ b τ r ^ 4 := by unfold rowWt rowH; positivity
    positivity
  have h8 : 0 ≤ (1 + r) ^ 8 := by positivity
  rcases le_total (δ * ζ * r) x₀ with hx | hx
  · have h2 : (δ * ζ * r) ^ b ≤ 1 / 8 := by
      calc (δ * ζ * r) ^ b ≤ x₀ ^ b := Real.rpow_le_rpow (by positivity) hx hb.le
        _ = 1 / 8 := by
            rw [hx₀, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hb.ne', Real.rpow_one]
    have h3 : Real.exp (4 * (δ * ζ * r) ^ b) ≤ 2 := by
      have h4 : Real.exp (4 * (δ * ζ * r) ^ b) ≤ Real.exp (Real.log 2) :=
        Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])
      rwa [Real.exp_log (by norm_num)] at h4
    have h5 := mul_le_mul_of_nonneg_left h3 h8
    have h6 : 0 ≤ η * T := by positivity
    linarith
  · have h2 : x₀ ≤ δ * (1 + r) := by
      have : δ * ζ * r ≤ δ * r := by
        have := mul_le_mul_of_nonneg_left hζ1 (mul_nonneg hδ hr); linarith
      linarith
    have h3 : x₀ * ((1 + r) ^ 8 * Real.exp (4 * (δ * ζ * r) ^ b)) ≤ x₀ * (η * T) := by
      calc x₀ * ((1 + r) ^ 8 * Real.exp (4 * (δ * ζ * r) ^ b))
          ≤ δ * (1 + r) * ((1 + r) ^ 8 * Real.exp (4 * (δ * ζ * r) ^ b)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = δ * ((1 + r) ^ 9 * Real.exp (4 * (δ * ζ * r) ^ b)) := by ring
        _ ≤ δ * (C * T) := mul_le_mul_of_nonneg_left h1 hδ
        _ = δ * C * T := by ring
        _ ≤ η * x₀ * T := mul_le_mul_of_nonneg_right hδ2 hT0
        _ = _ := by ring
    have h4 := le_of_mul_le_mul_left h3 hx0
    linarith

/-- The fourth power of `(1 + r)L₁(r)` for `σ ≤ 1`, the integrand of the low moment. -/
theorem pair_L_pow_four (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hσ1 : σ ≤ 1) (hr : 0 ≤ r) :
    ((1 + r) * pair_L δ ζ b σ r) ^ 4 ≤ (1 + r) ^ 8 * Real.exp (4 * (δ * ζ * r) ^ b) := by
  have hx : 0 ≤ (δ * ζ * r) ^ b := by positivity
  have h1 : Real.exp (σ * (δ * ζ * r) ^ b) ^ 4 ≤ Real.exp (4 * (δ * ζ * r) ^ b) := by
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by push_cast; nlinarith)
  unfold pair_L
  calc ((1 + r) * ((1 + r) * Real.exp (σ * (δ * ζ * r) ^ b))) ^ 4
      = (1 + r) ^ 8 * Real.exp (σ * (δ * ζ * r) ^ b) ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The powers of the weight against an exponential of a given rate `q`, for the joins (15.5)
[co:weighted]: `H₁(r)^p ≤ C exp(qr^b)` for `δ₁ ≤ δ_*` and `0 ≤ ζ ≤ 1`. -/
theorem pair_H_pow_le_exp {q : ℝ} (p k : ℕ) (hb : 0 < b) (hq : 0 < q) :
    ∃ δs C : ℝ, 0 < δs ∧ 0 < C ∧ ∀ δ ζ r : ℝ, 0 ≤ δ → δ ≤ δs → 0 ≤ ζ → ζ ≤ 1 → 0 ≤ r →
      pair_H δ ζ b k r ^ p ≤ C * Real.exp (q * r ^ b) := by
  -- the polynomial factor
  have hpoly : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ (p * k) ≤
      C₁ * Real.exp (q / 2 * r ^ b) := by
    obtain ⟨n, hn⟩ := exists_nat_ge (((p * k : ℕ) : ℝ) / b)
    have hn' : ((p * k : ℕ) : ℝ) ≤ b * (n + 1) := by
      rw [div_le_iff₀ hb] at hn; nlinarith
    set c : ℝ := q / (2 * (n + 1)) with hc
    have hc0 : 0 < c := by positivity
    refine ⟨2 ^ (p * k) * (1 + 1 / c) ^ (n + 1), by positivity, fun r hr => ?_⟩
    have hy : 0 ≤ r ^ b := by positivity
    have h1 : (1 + r) ^ (p * k) ≤ 2 ^ (p * k) * (1 + r ^ b) ^ (n + 1) := by
      rcases le_total r 1 with h | h
      · calc (1 + r) ^ (p * k) ≤ 2 ^ (p * k) := pow_le_pow_left₀ (by linarith) (by linarith) _
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
      · calc (1 + r) ^ (p * k) ≤ (2 * r) ^ (p * k) :=
              pow_le_pow_left₀ (by linarith) (by linarith) _
          _ = 2 ^ (p * k) * r ^ ((p * k : ℕ) : ℝ) := by rw [mul_pow, Real.rpow_natCast]
          _ ≤ 2 ^ (p * k) * r ^ (b * (n + 1)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h hn') (by positivity)
          _ = 2 ^ (p * k) * (r ^ b) ^ (n + 1) := by
              rw [Real.rpow_mul hr, ← Real.rpow_natCast (r ^ b)]; push_cast; rfl
          _ ≤ _ := by gcongr; linarith
    have h2 : 1 + r ^ b ≤ (1 + 1 / c) * Real.exp (c * r ^ b) := by
      have h3 := Real.add_one_le_exp (c * r ^ b)
      have h4 : (1 + 1 / c) * (c * r ^ b + 1) = 1 + r ^ b + (c * r ^ b + 1 / c) := by
        field_simp; ring
      have h5 : 0 ≤ c * r ^ b + 1 / c := by positivity
      have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 + 1 / c)
      linarith
    calc (1 + r) ^ (p * k) ≤ 2 ^ (p * k) * (1 + r ^ b) ^ (n + 1) := h1
      _ ≤ 2 ^ (p * k) * ((1 + 1 / c) * Real.exp (c * r ^ b)) ^ (n + 1) := by gcongr
      _ = 2 ^ (p * k) * (1 + 1 / c) ^ (n + 1) * Real.exp (q / 2 * r ^ b) := by
          rw [mul_pow, ← Real.exp_natCast_mul, ← mul_assoc]
          congr 2; rw [hc]; push_cast; field_simp
  obtain ⟨C₁, hC₁, hp⟩ := hpoly
  refine ⟨min 1 ((q / (2 * (p + 1))) ^ (1 / b)), 2 ^ p * C₁, by positivity, by positivity, ?_⟩
  intro δ ζ r hδ hδδ hζ hζ1 hr
  have hδ1 : δ ≤ 1 := hδδ.trans (min_le_left _ _)
  have hy : 0 ≤ r ^ b := by positivity
  have hrate : p * (δ * ζ * r) ^ b ≤ q / 2 * r ^ b := by
    have h1 : δ ^ b ≤ q / (2 * (p + 1)) := by
      calc δ ^ b ≤ ((q / (2 * (p + 1))) ^ (1 / b)) ^ b :=
            Real.rpow_le_rpow hδ (hδδ.trans (min_le_right _ _)) hb.le
        _ = _ := by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hb.ne', Real.rpow_one]
    have h2 : (δ * ζ * r) ^ b ≤ δ ^ b * r ^ b := by
      rw [← Real.mul_rpow hδ hr]
      refine Real.rpow_le_rpow (by positivity) ?_ hb.le
      have := mul_le_mul_of_nonneg_left hζ1 (mul_nonneg hδ hr); linarith
    have h3 : (p : ℝ) * (q / (2 * (p + 1))) ≤ q / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    calc p * (δ * ζ * r) ^ b ≤ p * (q / (2 * (p + 1)) * r ^ b) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h1 hy)) hp0
      _ = p * (q / (2 * (p + 1))) * r ^ b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 hy
  have h2 : pair_H δ ζ b k r ≤ 2 * ((1 + r) ^ k * Real.exp ((δ * ζ * r) ^ b)) := by
    have h3 : (δ * r) ^ k ≤ (1 + r) ^ k := pow_le_pow_left₀ (by positivity) (by nlinarith) k
    have h4 : 1 ≤ (1 + r) ^ k := one_le_pow₀ (by linarith)
    have h5 : 1 ≤ Real.exp ((δ * ζ * r) ^ b) := Real.one_le_exp (by positivity)
    unfold pair_H pair_W
    nlinarith [mul_le_mul_of_nonneg_right h3 (Real.exp_pos ((δ * ζ * r) ^ b)).le]
  calc pair_H δ ζ b k r ^ p
      ≤ (2 * ((1 + r) ^ k * Real.exp ((δ * ζ * r) ^ b))) ^ p :=
        pow_le_pow_left₀ (by linarith [pair_one_le_H (ζ := ζ) (b := b) (k := k) hδ hr]) h2 p
    _ = 2 ^ p * ((1 + r) ^ (p * k) * Real.exp (p * (δ * ζ * r) ^ b)) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_natCast_mul, mul_comm k p]
    _ ≤ 2 ^ p * (C₁ * Real.exp (q / 2 * r ^ b) * Real.exp (q / 2 * r ^ b)) := by
        gcongr
        exact hp r hr
    _ = 2 ^ p * C₁ * Real.exp (q * r ^ b) := by
        rw [mul_assoc C₁, ← Real.exp_add]
        rw [show q / 2 * r ^ b + q / 2 * r ^ b = q * r ^ b by ring]; ring

/-! ### The weights in time -/

/-- The decline of the weight: if the distances shrink by the factor `a ≤ 1` and the ramp grows from
`ζ` to `ζ'` with `ζ'a ≤ ζ`, the weight gains the factor `a^k`. -/
theorem pair_W_scale {a ζ' : ℝ} (hδ : 0 ≤ δ) (hζ' : 0 ≤ ζ') (hb : 0 ≤ b) (ha : 0 ≤ a)
    (haζ : ζ' * a ≤ ζ) (hr : 0 ≤ r) :
    pair_W δ ζ' b k (a * r) ≤ a ^ k * pair_W δ ζ b k r := by
  unfold pair_W
  have h1 : δ * ζ' * (a * r) ≤ δ * ζ * r := by
    have := mul_le_mul_of_nonneg_left haζ (mul_nonneg hδ hr); linarith
  calc (δ * (a * r)) ^ k * Real.exp ((δ * ζ' * (a * r)) ^ b)
      ≤ (δ * (a * r)) ^ k * Real.exp ((δ * ζ * r) ^ b) := by gcongr
    _ = _ := by rw [show δ * (a * r) = a * (δ * r) by ring, mul_pow]; ring

/-- The cost of the next mesh point: if the distances shrink by the factor `a` and the ramp does not
decrease, `w₁` at the earlier time is at most `a^{−k}exp((1 − a^b)(δ₁ζr)^b)` times `w₁` at the later
one. -/
theorem pair_W_unscale {a ζ' : ℝ} (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hζ' : ζ ≤ ζ') (hb : 0 ≤ b)
    (ha : 0 < a) (hr : 0 ≤ r) :
    pair_W δ ζ b k r ≤ (a ^ k)⁻¹ * Real.exp ((1 - a ^ b) * (δ * ζ * r) ^ b) *
      pair_W δ ζ' b k (a * r) := by
  unfold pair_W
  have h1 : a ^ b * (δ * ζ * r) ^ b ≤ (δ * ζ' * (a * r)) ^ b := by
    rw [← Real.mul_rpow ha.le (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hb
    have := mul_le_mul_of_nonneg_left hζ' (mul_nonneg (mul_nonneg hδ hr) ha.le); linarith
  have h2 : Real.exp ((δ * ζ * r) ^ b) ≤
      Real.exp ((1 - a ^ b) * (δ * ζ * r) ^ b) * Real.exp ((δ * ζ' * (a * r)) ^ b) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  calc (δ * r) ^ k * Real.exp ((δ * ζ * r) ^ b)
      ≤ (δ * r) ^ k * (Real.exp ((1 - a ^ b) * (δ * ζ * r) ^ b) *
          Real.exp ((δ * ζ' * (a * r)) ^ b)) := by gcongr
    _ = _ := by
        have h3 : (a ^ k)⁻¹ * a ^ k = 1 := inv_mul_cancel₀ (by positivity)
        rw [show δ * (a * r) = a * (δ * r) by ring, mul_pow a]
        linear_combination (-(Real.exp ((1 - a ^ b) * (δ * ζ * r) ^ b) * (δ * r) ^ k *
          Real.exp ((δ * ζ' * (a * r)) ^ b))) * h3

end Weight

/-- The ramp of §14.5: `0 < ζ(s) ≤ 1`. -/
theorem pair_zeta_mem {ζm : ℝ} (hζ : 0 < ζm) (s₁ s : ℝ) :
    0 < zetaRamp ζm s₁ s ∧ zetaRamp ζm s₁ s ≤ 1 := by
  unfold zetaRamp
  exact ⟨lt_min one_pos (by positivity), min_le_left _ _⟩

/-- The ramp of §14.5 does not decrease and grows at rate at most `1/16`. -/
theorem pair_zeta_rate {ζm : ℝ} (hζ : 0 ≤ ζm) (s₁ : ℝ) {u s : ℝ} (hus : u ≤ s) :
    zetaRamp ζm s₁ u ≤ zetaRamp ζm s₁ s ∧
      zetaRamp ζm s₁ s ≤ Real.exp ((s - u) / 16) * zetaRamp ζm s₁ u := by
  unfold zetaRamp
  constructor
  · gcongr
  · have h1 : 1 ≤ Real.exp ((s - u) / 16) := Real.one_le_exp (by linarith)
    rcases min_choice 1 (ζm * Real.exp ((u - s₁) / 16)) with h | h
    · rw [h, mul_one]; exact (min_le_left _ _).trans h1
    · rw [h]
      refine (min_le_right _ _).trans (le_of_eq ?_)
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- The decline over the time `s − u`: with distances declining at rate `1/2` and the ramp of §14.5,
`w₁` gains at least `e^{−k(s − u)/2}`. -/
theorem pair_W_decline {δ b ζm s₁ u s r : ℝ} {k : ℕ} (hδ : 0 ≤ δ) (hζ : 0 ≤ ζm) (hb : 0 ≤ b)
    (hus : u ≤ s) (hr : 0 ≤ r) :
    pair_W δ (zetaRamp ζm s₁ s) b k (Real.exp (-(s - u) / 2) * r) ≤
      Real.exp (-(k * (s - u) / 2)) * pair_W δ (zetaRamp ζm s₁ u) b k r := by
  have hz : ∀ x, 0 ≤ zetaRamp ζm s₁ x := fun x => by unfold zetaRamp; positivity
  have h1 : zetaRamp ζm s₁ s * Real.exp (-(s - u) / 2) ≤ zetaRamp ζm s₁ u := by
    calc zetaRamp ζm s₁ s * Real.exp (-(s - u) / 2)
        ≤ Real.exp ((s - u) / 16) * zetaRamp ζm s₁ u * Real.exp (-(s - u) / 2) :=
          mul_le_mul_of_nonneg_right (pair_zeta_rate hζ s₁ hus).2 (Real.exp_pos _).le
      _ = Real.exp (-(7 * (s - u) / 16)) * zetaRamp ζm s₁ u := by
          rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ 1 * zetaRamp ζm s₁ u :=
          mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by linarith)) (hz u)
      _ = _ := one_mul _
  refine (pair_W_scale hδ (hz s) hb (Real.exp_pos _).le h1 hr).trans (le_of_eq ?_)
  rw [← Real.exp_natCast_mul]; congr 2; ring

/-! ### The exponents and the choice of the constants -/

/-- The exponents of §14.9: the interpolation fraction `θ` and the exponent `μ` of the sample size
`m = ⌊K/A₀^μ⌋`, against the cost `σ` of the shorter leg in the exponent. -/
structure Pair_Exp (σ θ μ : ℝ) : Prop where
  /-- `σ ≥ 0`. -/
  sig_nonneg : 0 ≤ σ
  /-- The exponential of the shorter leg is summed against `H₁^{−2θ}`. -/
  sig_le : σ ≤ θ
  /-- `θ ≥ .1`, so that `θk ≥ 20` for `k ≥ 200`. -/
  fraction : 0.1 ≤ θ
  /-- `θ < 1`. -/
  fraction_lt : θ < 1
  /-- The floor absorbs the constant of the mean part of the first bound of (14.21) [wa:sum]. -/
  mean : 4 + 0.4 * θ < μ
  /-- The floor absorbs the constant of the second bound of (14.21) [wa:sum]. -/
  sup : μ < 4.4

/-- The exponents `θ = (1 + σ_b)/2`, `μ = 4 + .2(1 + θ)` for the exponential weight, for every
`0 < b < 1`. -/
theorem pair_exp_gen {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    Pair_Exp (pair_sig b) ((1 + pair_sig b) / 2)
      (4 + 0.2 * (1 + (1 + pair_sig b) / 2)) := by
  obtain ⟨h0, h1⟩ := pair_sig_bounds hb hb1
  constructor <;> linarith

/-- The powers of `K` for `A₀ ≤ C K^{.17}`: the sample size `K/A₀^μ` keeps an exponent above `.252`,
and the product error `A₀^{2μ − 4}/K` has an exponent above `.184`; `θk ≥ 20` for `k ≥ 200`. -/
theorem Pair_Exp.pair_rows {σ θ μ : ℝ} (E : Pair_Exp σ θ μ) :
    4 < μ ∧ 0.252 < 1 - 0.17 * μ ∧ 0.184 < 1 - 0.17 * (2 * μ - 4) ∧
      ∀ k : ℕ, 200 ≤ k → 20 ≤ θ * k := by
  have h1 := E.fraction
  have h2 := E.mean
  have h3 := E.sup
  refine ⟨by linarith, by linarith, by linarith, fun k hk => ?_⟩
  have : (200 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- A power absorbs a constant and a logarithm: for `e > 0` there is `B₀ ≥ 1` with
`C(1 + log x) ≤ x^e` for `x ≥ B₀`. -/
theorem pair_floor_log (C : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ x : ℝ, B₀ ≤ x → C * (1 + Real.log x) ≤ x ^ e := by
  have h1 : (fun x : ℝ => C * (1 + Real.log x)) =o[Filter.atTop] fun x => x ^ e := by
    refine Asymptotics.IsLittleO.const_mul_left ?_ C
    refine Asymptotics.IsLittleO.add ?_ (isLittleO_log_rpow_atTop he)
    exact Asymptotics.isLittleO_const_left.2
      (Or.inr (Filter.tendsto_abs_atTop_atTop.comp (tendsto_rpow_atTop he)))
  have h2 := h1.bound (one_pos)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 h2
  refine ⟨max B 1, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : 0 ≤ x := by linarith [(le_max_right B 1).trans hx]
  have h3 := hB x ((le_max_left _ _).trans hx)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx1 e)] at h3
  exact (le_abs_self _).trans h3

/-- The choice of the floor `B'₀` of §14.9 after all other constants: for `A₀ ≥ B'₀` it absorbs the
constant `C` in the two bounds of (14.21) [wa:sum] and in the global entropy
`K/A₀⁴ ≥ C(1 + log A₀)K/A₀^μ`. -/
theorem Pair_Exp.pair_floor {σ θ μ : ℝ} (E : Pair_Exp σ θ μ) (C : ℝ) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ A : ℝ, B₀ ≤ A →
      C * A ^ (4 + 0.4 * θ) ≤ A ^ μ ∧ C * A ^ μ ≤ A ^ (4.4 : ℝ) ∧
        C * (1 + Real.log A) * A ^ (4 : ℝ) ≤ A ^ μ := by
  have h4 := E.pair_rows.1
  have key : ∀ p q : ℝ, p < q → ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ A : ℝ, B₀ ≤ A →
      |C| * (1 + Real.log A) * A ^ p ≤ A ^ q := by
    intro p q hpq
    obtain ⟨B, hB1, hB⟩ := pair_floor_log |C| (sub_pos.2 hpq)
    refine ⟨B, hB1, fun A hA => ?_⟩
    have hA0 : 0 < A := by linarith
    calc |C| * (1 + Real.log A) * A ^ p ≤ A ^ (q - p) * A ^ p :=
          mul_le_mul_of_nonneg_right (hB A hA) (by positivity)
      _ = A ^ q := by rw [← Real.rpow_add hA0]; congr 1; ring
  obtain ⟨B₁, h1, H1⟩ := key _ _ E.mean
  obtain ⟨B₂, h2, H2⟩ := key _ _ E.sup
  obtain ⟨B₃, h3, H3⟩ := key _ _ h4
  refine ⟨max B₁ (max B₂ B₃), h1.trans (le_max_left _ _), fun A hA => ?_⟩
  have hA1 : 1 ≤ A := h1.trans ((le_max_left _ _).trans hA)
  have hlog : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hC : C ≤ |C| * (1 + Real.log A) := by nlinarith [le_abs_self C, abs_nonneg C]
  have hC' : C * (1 + Real.log A) ≤ |C| * (1 + Real.log A) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  have hp : ∀ x : ℝ, 0 ≤ A ^ x := fun x => by positivity
  exact ⟨(mul_le_mul_of_nonneg_right hC (hp _)).trans (H1 A ((le_max_left _ _).trans hA)),
    (mul_le_mul_of_nonneg_right hC (hp _)).trans
      (H2 A ((le_max_left _ _).trans ((le_max_right _ _).trans hA))),
    (mul_le_mul_of_nonneg_right hC' (hp _)).trans
      (H3 A ((le_max_right _ _).trans ((le_max_right _ _).trans hA)))⟩

/-- The choice of `δ₁` of §14.9 after `k`: `δ₁ ≤ δ_*`, `3^kδ₁ ≤ 1`, `3d'δ₁ ≤ 1` and
`δ₁^b ≤ q`. -/
theorem pair_choose_delta (k : ℕ) {d' b q δs : ℝ} (hd : 0 ≤ d') (hb : 0 < b) (hq : 0 < q)
    (hδs : 0 < δs) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ δs ∧ (3 : ℝ) ^ k * δ ≤ 1 ∧ 3 * d' * δ ≤ 1 ∧ δ ^ b ≤ q := by
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  set δ : ℝ := min δs (min ((3 : ℝ) ^ k)⁻¹ (min (3 * d' + 1)⁻¹ (q ^ (1 / b)))) with hδ
  have hpos : 0 < δ := by positivity
  have h1 : δ ≤ ((3 : ℝ) ^ k)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : δ ≤ (3 * d' + 1)⁻¹ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : δ ≤ q ^ (1 / b) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h5 : (3 * d' + 1) * δ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * d' + 1)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  refine ⟨δ, hpos, by nlinarith [mul_nonneg hd hpos.le], min_le_left _ _, ?_, by linarith, ?_⟩
  · have := mul_le_mul_of_nonneg_left h1 h3.le
    rwa [mul_inv_cancel₀ h3.ne'] at this
  · calc δ ^ b ≤ (q ^ (1 / b)) ^ b := Real.rpow_le_rpow hpos.le h4 hb.le
      _ = q := by rw [← Real.rpow_mul hq.le, one_div_mul_cancel hb.ne', Real.rpow_one]

/-! ### The capacity `A₀` -/

section Cap

variable {B0' K i j u s : ℝ}

/-- `A₀ ≥ B'₀`. -/
theorem pair_floor_le_cap (hB : 0 ≤ B0') (hK : 0 ≤ K) : B0' ≤ pairCap B0' K i j s := by
  unfold pairCap
  have h1 : 0 ≤ K ^ (0.17 : ℝ) * Real.exp (-(0.009 * (s - j))) := by positivity
  have h2 : 1 ≤ max 1 (16 * Real.exp (-(0.0005 * (s - i)))) := le_max_left _ _
  nlinarith

/-- `A₀` does not increase, and `−(log A₀)' ≤ .0095` in integrated form. -/
theorem pair_cap_rate (hB : 0 ≤ B0') (hK : 0 ≤ K) (hus : u ≤ s) :
    pairCap B0' K i j s ≤ pairCap B0' K i j u ∧
      pairCap B0' K i j u ≤ Real.exp (0.0095 * (s - u)) * pairCap B0' K i j s := by
  have hKp : 0 ≤ K ^ (0.17 : ℝ) := by positivity
  unfold pairCap
  constructor
  · gcongr
  · have h1 : max 1 (16 * Real.exp (-(0.0005 * (u - i)))) ≤
        Real.exp (0.0005 * (s - u)) * max 1 (16 * Real.exp (-(0.0005 * (s - i)))) := by
      have he : 1 ≤ Real.exp (0.0005 * (s - u)) := Real.one_le_exp (by nlinarith)
      refine max_le ?_ ?_
      · nlinarith [le_max_left (1 : ℝ) (16 * Real.exp (-(0.0005 * (s - i))))]
      · calc 16 * Real.exp (-(0.0005 * (u - i)))
            = Real.exp (0.0005 * (s - u)) * (16 * Real.exp (-(0.0005 * (s - i)))) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le
    have h2 : B0' + K ^ (0.17 : ℝ) * Real.exp (-(0.009 * (u - j))) ≤
        Real.exp (0.009 * (s - u)) * (B0' + K ^ (0.17 : ℝ) * Real.exp (-(0.009 * (s - j)))) := by
      have he : 1 ≤ Real.exp (0.009 * (s - u)) := Real.one_le_exp (by nlinarith)
      have e : Real.exp (-(0.009 * (u - j))) =
          Real.exp (0.009 * (s - u)) * Real.exp (-(0.009 * (s - j))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e]; nlinarith
    calc _ ≤ Real.exp (0.0005 * (s - u)) * max 1 (16 * Real.exp (-(0.0005 * (s - i)))) *
          (Real.exp (0.009 * (s - u)) *
            (B0' + K ^ (0.17 : ℝ) * Real.exp (-(0.009 * (s - j))))) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = Real.exp (0.0005 * (s - u)) * Real.exp (0.009 * (s - u)) *
          (max 1 (16 * Real.exp (-(0.0005 * (s - i)))) *
            (B0' + K ^ (0.17 : ℝ) * Real.exp (-(0.009 * (s - j))))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- `A₀ ≤ 16(B'₀ + 1)K^{.17}` from the stage start on, for `K ≥ 1`. -/
theorem pair_cap_le (hB : 0 ≤ B0') (hK : 1 ≤ K) (hi : i ≤ s) (hj : j ≤ s) :
    pairCap B0' K i j s ≤ 16 * (B0' + 1) * K ^ (0.17 : ℝ) := by
  have hK1 : 1 ≤ K ^ (0.17 : ℝ) := Real.one_le_rpow hK (by norm_num)
  have h1 : max 1 (16 * Real.exp (-(0.0005 * (s - i)))) ≤ 16 := by
    have : Real.exp (-(0.0005 * (s - i))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    exact max_le (by norm_num) (by linarith)
  have h2 : Real.exp (-(0.009 * (s - j))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  unfold pairCap
  calc _ ≤ 16 * (B0' + K ^ (0.17 : ℝ) * 1) := by gcongr
    _ ≤ _ := by nlinarith

/-- At a stage end the first factor of `A₀` is one, for stages of length at least
`2000 log 16`. -/
theorem pair_cap_end (h : 2000 * Real.log 16 ≤ s - i) :
    pairCap B0' K i j s = B0' + K ^ (0.17 : ℝ) * Real.exp (-(0.009 * (s - j))) := by
  unfold pairCap
  rw [max_eq_left, one_mul]
  calc 16 * Real.exp (-(0.0005 * (s - i)))
      ≤ 16 * Real.exp (-Real.log 16) := by gcongr; linarith
    _ = 1 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- At a stage start the first factor of `A₀` is `16`. -/
theorem pair_cap_start :
    pairCap B0' K s j s = 16 * (B0' + K ^ (0.17 : ℝ) * Real.exp (-(0.009 * (s - j)))) := by
  unfold pairCap
  rw [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one, max_eq_right (by norm_num)]

end Cap

/-! ### Distances between cells, and the sum over the cells -/

section Geometry

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem pair_torusDist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist]
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

/-- The cyclic distance to zero of a sum. -/
private theorem pair_cyclic_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  have key : ∀ x y : ZMod l, min (x + y).val (-(x + y)).val ≤
      min x.val (-x).val + min y.val (-y).val := by
    intro x y
    have h1 := ZMod.val_add_le x y
    have h2 := ZMod.val_add_le (-x) (-y)
    have e2 : -(x + y) = -x + -y := by ring
    have h3 : (x + y).val ≤ l := (ZMod.val_lt _).le
    have hneg : ∀ z : ZMod l, z ≠ 0 → (-z).val = l - z.val := fun z hz => by
      have : NeZero z := ⟨hz⟩
      exact ZMod.val_neg_of_ne_zero z
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    by_cases hxy : x + y = 0
    · rw [hxy]; simp
    have ex := hneg x hx
    have ey := hneg y hy
    have exy := hneg _ hxy
    have lx := ZMod.val_lt x
    have ly := ZMod.val_lt y
    have lxy := ZMod.val_lt (x + y)
    have hv : (x + y).val = (x.val + y.val) % l := ZMod.val_add x y
    rcases lt_or_ge (x.val + y.val) l with h | h
    · rw [Nat.mod_eq_of_lt h] at hv
      omega
    · have : (x.val + y.val) % l = x.val + y.val - l := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      rw [this] at hv
      omega
  have h := key (a - b) (b - c)
  simp only [cyclicDist]
  have e1 : a - b + (b - c) = a - c := by ring
  rw [e1, neg_sub, neg_sub, neg_sub] at h
  exact h

/-- The triangle inequality for the torus distance. -/
private theorem pair_torusDist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := pair_cyclic_triangle x.1 y.1 z.1
  have h2 := pair_cyclic_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

variable (d : RespData l)

/-- The scaled distance is nonnegative. -/
theorem pair_rho_nonneg (x y : Site l) : 0 ≤ d.rho x y := by
  unfold RespData.rho; positivity

/-- The scaled distance is symmetric. -/
theorem pair_rho_comm (x y : Site l) : d.rho x y = d.rho y x := by
  unfold RespData.rho; rw [pair_torusDist_comm]

/-- The triangle inequality for the scaled distance. -/
theorem pair_rho_triangle (x y z : Site l) : d.rho x z ≤ d.rho x y + d.rho y z := by
  unfold RespData.rho
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact_mod_cast pair_torusDist_triangle x y z

/-- The distance from a site to a nonempty set is attained. -/
private theorem pair_rhoSet_attained {I : Finset (Site l)} (hI : I.Nonempty) (z : Site l) :
    ∃ x ∈ I, rhoSet d z I = d.rho z x := by
  have hne : ((fun x => d.rho z x) '' (I : Set (Site l))).Nonempty :=
    (Finset.coe_nonempty.2 hI).image _
  obtain ⟨x, hx, h⟩ := hne.csInf_mem ((Finset.finite_toSet I).image _)
  exact ⟨x, hx, h.symm⟩

/-- The distance from a site to a set is at most the distance to each of its points. -/
private theorem pair_rhoSet_le {I : Finset (Site l)} {x : Site l} (hx : x ∈ I) (z : Site l) :
    rhoSet d z I ≤ d.rho z x :=
  csInf_le ((Finset.finite_toSet I).image _).bddBelow ⟨x, hx, rfl⟩

/-- `ρ_{IJ} ≤ ρ_{xz}` for `x ∈ I`, `z ∈ J`. -/
theorem pair_rhoPair_le {I J : Finset (Site l)} {x z : Site l} (hx : x ∈ I) (hz : z ∈ J) :
    rhoPair d I J ≤ d.rho x z := by
  refine (csInf_le ((Finset.finite_toSet J).image _).bddBelow ⟨z, hz, rfl⟩).trans ?_
  rw [pair_rho_comm]
  exact pair_rhoSet_le d hx z

/-- `ρ_{IJ}` is attained for nonempty sets. -/
theorem pair_rhoPair_attained {I J : Finset (Site l)} (hI : I.Nonempty) (hJ : J.Nonempty) :
    ∃ x ∈ I, ∃ z ∈ J, rhoPair d I J = d.rho x z := by
  have hne : ((fun z => rhoSet d z I) '' (J : Set (Site l))).Nonempty :=
    (Finset.coe_nonempty.2 hJ).image _
  obtain ⟨z, hz, h⟩ := hne.csInf_mem ((Finset.finite_toSet J).image _)
  obtain ⟨x, hx, h2⟩ := pair_rhoSet_attained d hI z
  refine ⟨x, hx, z, hz, ?_⟩
  rw [pair_rho_comm, ← h2]
  exact h.symm

/-- `ρ_{IJ} = 0` when one of the two sets is empty. -/
theorem pair_rhoPair_empty {I J : Finset (Site l)} (h : I = ∅ ∨ J = ∅) :
    rhoPair d I J = 0 := by
  rcases h with h | h
  · subst h
    unfold rhoPair rhoSet
    rcases J.eq_empty_or_nonempty with hJ | hJ
    · subst hJ; simp
    · have : ((fun z : Site l => sInf ((fun z' => d.rho z z') '' ((∅ : Finset (Site l)) :
          Set (Site l)))) '' (J : Set (Site l))) = {0} := by
        simp only [Finset.coe_empty, Set.image_empty, Real.sInf_empty]
        exact (Finset.coe_nonempty.2 hJ).image_const 0
      rw [this, csInf_singleton]
  · subst h; simp [rhoPair]

/-- `ρ_{IJ} ≥ 0`. -/
theorem pair_rhoPair_nonneg (I J : Finset (Site l)) : 0 ≤ rhoPair d I J := by
  rcases I.eq_empty_or_nonempty with hI | hI
  · exact (pair_rhoPair_empty d (Or.inl hI)).ge
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · exact (pair_rhoPair_empty d (Or.inr hJ)).ge
  obtain ⟨x, -, z, -, h⟩ := pair_rhoPair_attained d hI hJ
  rw [h]; exact pair_rho_nonneg d x z

/-- `ρ_{IJ} = ρ_{JI}`. -/
theorem pair_rhoPair_comm (I J : Finset (Site l)) : rhoPair d I J = rhoPair d J I := by
  have key : ∀ I J : Finset (Site l), I.Nonempty → J.Nonempty → rhoPair d I J ≤ rhoPair d J I := by
    intro I J hI hJ
    obtain ⟨x, hx, z, hz, h⟩ := pair_rhoPair_attained d hJ hI
    rw [h, pair_rho_comm]
    exact pair_rhoPair_le d hz hx
  rcases I.eq_empty_or_nonempty with hI | hI
  · rw [pair_rhoPair_empty d (Or.inl hI), pair_rhoPair_empty d (Or.inr hI)]
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · rw [pair_rhoPair_empty d (Or.inr hJ), pair_rhoPair_empty d (Or.inl hJ)]
  exact le_antisymm (key I J hI hJ) (key J I hJ hI)

/-- The distance increases on restriction to nonempty subsets (§14.9, the admission of new
rectangles). -/
theorem pair_rhoPair_anti {I I' J J' : Finset (Site l)} (hI : I' ⊆ I) (hJ : J' ⊆ J)
    (hI' : I'.Nonempty) (hJ' : J'.Nonempty) : rhoPair d I J ≤ rhoPair d I' J' := by
  obtain ⟨x, hx, z, hz, h⟩ := pair_rhoPair_attained d hI' hJ'
  rw [h]; exact pair_rhoPair_le d (hI hx) (hJ hz)

/-- `ρ_{IJ} ≤ ρ_{IL} + ρ_{LJ} + d'` for a nonempty set `L` of scaled diameter at most `d'`. -/
theorem pair_rhoPair_triangle {I J L : Finset (Site l)} {d' : ℝ} (hL : L.Nonempty)
    (hd : 0 ≤ d') (hdiam : ∀ x ∈ L, ∀ z ∈ L, d.rho x z ≤ d') :
    rhoPair d I J ≤ rhoPair d I L + rhoPair d L J + d' := by
  have h0 := pair_rhoPair_nonneg d I L
  have h1 := pair_rhoPair_nonneg d L J
  rcases I.eq_empty_or_nonempty with hI | hI
  · rw [pair_rhoPair_empty d (Or.inl hI)]; positivity
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · rw [pair_rhoPair_empty d (Or.inr hJ)]; positivity
  obtain ⟨x, hx, y, hy, h2⟩ := pair_rhoPair_attained d hI hL
  obtain ⟨y', hy', z, hz, h3⟩ := pair_rhoPair_attained d hL hJ
  have h4 := pair_rho_triangle d x y z
  have h5 := pair_rho_triangle d y y' z
  have h6 := hdiam y hy y' hy'
  have h7 := pair_rhoPair_le d hx hz
  linarith

omit [NeZero l] in
/-- Two points of an arc of length `a` have cyclic distance at most `a`. -/
private theorem pair_arc (x : ZMod l) {a m n : ℕ} (hm : m < a) (hn : n < a) :
    cyclicDist (x + (m : ZMod l)) (x + (n : ZMod l)) ≤ a := by
  have key : ∀ m n : ℕ, m ≤ n → n < a →
      ((x + (n : ZMod l)) - (x + (m : ZMod l))).val ≤ a := by
    intro m n hmn hn
    have e : (x + (n : ZMod l)) - (x + (m : ZMod l)) = ((n - m : ℕ) : ZMod l) := by
      rw [Nat.cast_sub hmn]; ring
    rw [e, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  unfold cyclicDist
  rcases le_total m n with h | h
  · exact (min_le_right _ _).trans (key m n h hn)
  · exact (min_le_left _ _).trans (key n m h hm)

/-- A rectangle of sides at most `ℓ_s` has scaled diameter at most one. -/
theorem pair_rect_diam (hh : 0 < d.h) (x₀ : Site l) {a b : ℕ}
    (ha : (a : ℝ) ≤ 1 / Real.sqrt d.h) (hb : (b : ℝ) ≤ 1 / Real.sqrt d.h) :
    ∀ x ∈ rect x₀ a b, ∀ z ∈ rect x₀ a b, d.rho x z ≤ 1 := by
  intro x hx z hz
  simp only [rect, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx hz
  obtain ⟨p, ⟨hp1, hp2⟩, rfl⟩ := hx
  obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hz
  have h1 := pair_arc x₀.1 hp1 hq1
  have h2 := pair_arc x₀.2 hp2 hq2
  have h3 : torusDist (x₀ + ((p.1 : ZMod l), (p.2 : ZMod l)))
      (x₀ + ((q.1 : ZMod l), (q.2 : ZMod l))) ≤ max a b := max_le_max h1 h2
  have h4 : ((max a b : ℕ) : ℝ) ≤ 1 / Real.sqrt d.h := by
    rw [Nat.cast_max]; exact max_le ha hb
  have h5 : (torusDist (x₀ + ((p.1 : ZMod l), (p.2 : ZMod l)))
      (x₀ + ((q.1 : ZMod l), (q.2 : ZMod l))) : ℝ) ≤ 1 / Real.sqrt d.h :=
    (by exact_mod_cast h3 : _ ≤ ((max a b : ℕ) : ℝ)).trans h4
  unfold RespData.rho
  rwa [le_div_iff₀ (Real.sqrt_pos.2 hh)] at h5

/-- The cell of the index `i` as a set of sites. -/
def pair_cell {κ : Type*} (cell : Site l → κ) (i : κ) : Finset (Site l) := by
  classical
  exact Finset.univ.filter fun x => cell x = i

/-- Membership in a cell. -/
theorem pair_mem_cell {κ : Type*} {cell : Site l → κ} {i : κ} {x : Site l} :
    x ∈ pair_cell cell i ↔ cell x = i := by
  simp [pair_cell]

/-- `Σ_{n<N} (n + 1)^{−2} ≤ 2`. -/
private theorem pair_sum_inv_sq (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 := by
  simp only [one_div]
  have h : ∑ n ∈ Finset.range N, (((n : ℝ) + 1) ^ 2)⁻¹ ≤ 2 - 1 / (N : ℝ) := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; norm_num
      have hm : (0 : ℝ) < m := by exact_mod_cast h0
      have h1 : (((m : ℝ) + 1) ^ 2)⁻¹ ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
        rw [div_sub_div _ _ hm.ne' (by positivity), ← one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      linarith
  have h2 : 0 ≤ 1 / (N : ℝ) := by positivity
  linarith

/-- At most `C_c(n + 3)²` cells of the geometry of §15.1 have distance less than `n + 1` to a set of
scaled diameter at most one. -/
private theorem pair_cell_count {κ : Type*} [DecidableEq κ] {cell : Site l → κ} {Cc : ℝ}
    (hG : CellGeom d cell Cc) (hh : 0 < d.h) {I : Finset (Site l)} (hI : I.Nonempty)
    (hdiam : ∀ x ∈ I, ∀ z ∈ I, d.rho x z ≤ 1) (n : ℕ) :
    (((Finset.univ.image cell).filter
      fun i => rhoPair d I (pair_cell cell i) < (n : ℝ) + 1).card : ℝ) ≤
        Cc * ((n : ℝ) + 3) ^ 2 := by
  classical
  have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  obtain ⟨x₀, hx₀⟩ := hI
  have hsub : ((Finset.univ.image cell).filter
      fun i => rhoPair d I (pair_cell cell i) < (n : ℝ) + 1) ⊆
      (Finset.univ.filter fun z => (torusDist x₀ z : ℝ) ≤ ((n : ℝ) + 2) / Real.sqrt d.h).image
        cell := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_image] at hi
    obtain ⟨⟨z₀, -, hz₀⟩, hlt⟩ := hi
    obtain ⟨x, hx, z, hz, h⟩ := pair_rhoPair_attained d ⟨x₀, hx₀⟩
      ⟨z₀, pair_mem_cell.2 hz₀⟩
    rw [Finset.mem_image]
    refine ⟨z, ?_, pair_mem_cell.1 hz⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 := pair_rho_triangle d x₀ x z
    have h2 := hdiam x₀ hx₀ x hx
    rw [h] at hlt
    have h3 : d.rho x₀ z ≤ (n : ℝ) + 2 := by linarith
    rw [le_div_iff₀ hs]
    exact h3
  have hcard := hG.2 x₀ ((n : ℝ) + 2) (by positivity)
  calc (((Finset.univ.image cell).filter
        fun i => rhoPair d I (pair_cell cell i) < (n : ℝ) + 1).card : ℝ)
      ≤ (((Finset.univ.filter fun z => (torusDist x₀ z : ℝ) ≤
          ((n : ℝ) + 2) / Real.sqrt d.h).image cell).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ Cc * (1 + ((n : ℝ) + 2)) ^ 2 := by convert hcard
    _ = _ := by ring

/-- The sum over the cells of §14.9: for a nonempty set `I` of scaled diameter at most one,
`Σ_L (1 + ρ_{IL})^{−4} ≤ 18C_c`. -/
theorem pair_cell_sum {κ : Type*} [DecidableEq κ] {cell : Site l → κ} {Cc : ℝ}
    (hCc : 0 ≤ Cc) (hG : CellGeom d cell Cc) (hh : 0 < d.h) {I : Finset (Site l)}
    (hI : I.Nonempty) (hdiam : ∀ x ∈ I, ∀ z ∈ I, d.rho x z ≤ 1) :
    ∑ i ∈ Finset.univ.image cell, 1 / (1 + rhoPair d I (pair_cell cell i)) ^ 4 ≤
      18 * Cc := by
  simp only [one_div]
  classical
  set S := Finset.univ.image cell with hS
  set f : κ → ℕ := fun i => ⌊rhoPair d I (pair_cell cell i)⌋₊ with hf
  set N : ℕ := S.sup f + 1 with hN
  have hmaps : ∀ i ∈ S, f i ∈ Finset.range N := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hi))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ n ∈ Finset.range N, ∑ i ∈ S.filter (fun i => f i = n),
      ((1 + rhoPair d I (pair_cell cell i)) ^ 4)⁻¹ ≤ 9 * Cc * (((n : ℝ) + 1) ^ 2)⁻¹ := by
    intro n _
    have hterm : ∀ i ∈ S.filter (fun i => f i = n),
        ((1 + rhoPair d I (pair_cell cell i)) ^ 4)⁻¹ ≤ (((n : ℝ) + 1) ^ 4)⁻¹ := by
      intro i hi
      have h1 : (n : ℝ) ≤ rhoPair d I (pair_cell cell i) := by
        rw [← (Finset.mem_filter.1 hi).2]
        exact Nat.floor_le (pair_rhoPair_nonneg d _ _)
      gcongr ?_⁻¹
      exact pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hcard : ((S.filter (fun i => f i = n)).card : ℝ) ≤ Cc * ((n : ℝ) + 3) ^ 2 := by
      refine le_trans ?_ (pair_cell_count d hG hh hI hdiam n)
      refine Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      rw [← hi.2]
      exact Nat.lt_floor_add_one _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc _ ≤ ((S.filter (fun i => f i = n)).card : ℝ) * (((n : ℝ) + 1) ^ 4)⁻¹ := by
          rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ hterm
      _ ≤ Cc * ((n : ℝ) + 3) ^ 2 * (((n : ℝ) + 1) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ Cc * (9 * ((n : ℝ) + 1) ^ 2) * (((n : ℝ) + 1) ^ 4)⁻¹ := by
          have : ((n : ℝ) + 3) ^ 2 ≤ 9 * ((n : ℝ) + 1) ^ 2 := by nlinarith
          gcongr
      _ = _ := by field_simp
  calc _ ≤ ∑ n ∈ Finset.range N, 9 * Cc * (((n : ℝ) + 1) ^ 2)⁻¹ := Finset.sum_le_sum hfib
    _ = 9 * Cc * ∑ n ∈ Finset.range N, (((n : ℝ) + 1) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ 9 * Cc * 2 := by
        have h := pair_sum_inv_sq N
        simp only [one_div] at h
        exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The pair line (14.18) [wa:pair] is monotone in the weight. -/
theorem pair_line_mono {w₁ w₂ : ℝ → ℝ} {A0 : ℝ} (hh : 0 ≤ d.h)
    (hw0 : ∀ r, 0 ≤ r → 0 ≤ w₁ r) (hw : ∀ r, 0 ≤ r → w₁ r ≤ w₂ r) (h : PairLine d w₂ A0) :
    PairLine d w₁ A0 := by
  refine ⟨h.1, fun x₀ y₀ a b a' b' ha hb ha' hb' v => ?_⟩
  have hρ := pair_rhoPair_nonneg d (rect x₀ a b) (rect y₀ a' b')
  refine le_trans ?_ (h.2 x₀ y₀ a b a' b' ha hb ha' hb' v)
  have h2 := hw _ hρ
  have h3 := hw0 _ hρ
  have hc : ∀ x, 0 ≤ d.mass x := fun x => mul_nonneg hh (sq_nonneg _)
  unfold wNorm
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => mul_nonneg
    (Real.rpow_nonneg (hc x) _) (by positivity)) (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num))
    (Real.rpow_nonneg (hc x) _)
  rw [smul_mulVec, smul_mulVec, Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h3, Real.norm_of_nonneg (h3.trans h2)]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- The pair line for the weight of the pair tests gives the pair line for the exponential weight of
§14.9, for every ramp `0 ≤ ζ ≤ 1`. -/
theorem pair_lineE {δ ζ b A0 : ℝ} {k : ℕ} (hh : 0 ≤ d.h) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) (h : PairLine d (pair_W δ ζ b k) A0) :
    PairLine d (pairWeightE δ ζ b k) A0 :=
  pair_line_mono d hh (fun r hr => by unfold pairWeightE; positivity)
    (fun r hr => pair_weightE_le hδ hζ hζ1 hr) h

/-- The pair line for the weight of the pair tests at `ζ = 0` is the one for the polynomial
weight. -/
theorem pair_lineP {δ b A0 : ℝ} {k : ℕ} (hb : b ≠ 0) :
    PairLine d (pair_W δ 0 b k) A0 ↔ PairLine d (pairWeightP δ k) A0 := by
  rw [pair_W_zero hb]

end Geometry

end Anderson2D.Stage
