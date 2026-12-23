module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Stage indices, widths and the accumulated excess

The top and start indices of (45.4), the stage width of (45.13), the stage excess `ℛ(a, H)` of
(45.11) with `ν = 1/16`, the linear recursion of the accumulated excess, and the parameter rows
of Section 45.3: the final stage reaches the top index, the accumulated excess is small, and the
stage widths sum to `O(K)`.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace Anderson2D.Transmission

/-- `ℬ = exp((log K)^4)` (Section 41 [sec:variation]). -/
def boxScale (K : ℝ) : ℝ := Real.exp (Real.log K ^ 4)

/-- `n_top = ⌊T/(3 log 2)⌋` of (45.4) [eq:FA2]. -/
def topIndex (T : ℝ) : ℕ := ⌊T / (3 * Real.log 2)⌋₊

/-- `n_in = ⌈C_start K⌉` of Section 45.1.2 [step:FA2] with `C_start = 3`. -/
def startIndex (K : ℝ) : ℕ := ⌈3 * K⌉₊

/-- The stage width of (45.13) [eq:FA6]: `⌈5h^3 + C_0 U D_H (1 + log_+(K/H))⌉` with
`h = log ℬ = (log K)^4` and `D_H = √(KH)` of (45.12) [ph:halve]. -/
def stageWidth (C0 U K H : ℝ) : ℕ :=
  ⌈5 * (Real.log K ^ 4) ^ 3 + C0 * U * Real.sqrt (K * H) * (1 + max 0 (Real.log (K / H)))⌉₊

/-- `ℛ(a, H)` of (45.11) [eq:FL2] with `ν = 1/16`: the maximum of `Exc(k, min(T, 16(k - a)), H)`
over `a ≤ k ≤ n_top`, together with `0`, the value of the empty maximum. -/
def stageExcess (Exc : ℕ → ℝ → ℝ → ℝ) (ntop : ℕ) (T : ℝ) (a : ℕ) (H : ℝ) : ℝ :=
  (insert 0 ((Finset.Icc a ntop).image
    fun k => Exc k (min T (16 * ((k - a : ℕ) : ℝ))) H)).max' (Finset.insert_nonempty _ _)

/-- Each term of (45.11) [eq:FL2] is at most `ℛ(a, H)`. -/
theorem le_stageExcess {Exc : ℕ → ℝ → ℝ → ℝ} {ntop : ℕ} {T : ℝ} {a k : ℕ} {H : ℝ}
    (hak : a ≤ k) (hk : k ≤ ntop) :
    Exc k (min T (16 * ((k - a : ℕ) : ℝ))) H ≤ stageExcess Exc ntop T a H := by
  unfold stageExcess
  apply Finset.le_max'
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨hak, hk⟩)

/-- `ℛ(a, H) ≤ b` once every term of (45.11) [eq:FL2] is at most `b ≥ 0`. -/
theorem stageExcess_le {Exc : ℕ → ℝ → ℝ → ℝ} {ntop : ℕ} {T : ℝ} {a : ℕ} {H b : ℝ}
    (hb : 0 ≤ b) (h : ∀ k, a ≤ k → k ≤ ntop → Exc k (min T (16 * ((k - a : ℕ) : ℝ))) H ≤ b) :
    stageExcess Exc ntop T a H ≤ b := by
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact hb
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    exact h k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2

/-- The accumulated excess of Section 45.3 [sec:Sum]: if `r_0 ≤ e` and `r_{j+1} ≤ L r_j + b` for
`j < J`, with `0 ≤ L`, then `r_J ≤ L^J e + b Σ_{i<J} L^i`. -/
theorem excess_recursion {L b e : ℝ} (hL : 0 ≤ L) (r : ℕ → ℝ) (J : ℕ) (h0 : r 0 ≤ e)
    (hstep : ∀ j < J, r (j + 1) ≤ L * r j + b) :
    r J ≤ L ^ J * e + b * ∑ i ∈ Finset.range J, L ^ i := by
  induction J with
  | zero => simpa using h0
  | succ J ih =>
    have ih' := ih (fun j hj => hstep j (by omega))
    have h := hstep J (by omega)
    have hs : ∑ i ∈ Finset.range (J + 1), L ^ i = L * (∑ i ∈ Finset.range J, L ^ i) + 1 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ, pow_zero]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    calc r (J + 1) ≤ L * r J + b := h
      _ ≤ L * (L ^ J * e + b * ∑ i ∈ Finset.range J, L ^ i) + b := by gcongr
      _ = L ^ (J + 1) * e + b * ∑ i ∈ Finset.range (J + 1), L ^ i := by rw [hs]; ring

/-- Row I-c of the parameter table: if `C_sum + 5 ≤ C_T (1/(3 log 2) - 1/16)` and `K ≥ 1`, then
`n_in + C_sum K + T/16 ≤ n_top` at `T = C_T K`, so a final stage index `a_J ≤ n_in + C_sum K`
reaches `n_top` at time `T` (Section 45.3 [sec:Sum], `ν = 1/16`). -/
theorem startIndex_add_le_topIndex {CT Csum K : ℝ} (hK : 1 ≤ K)
    (hCT : Csum + 5 ≤ CT * (1 / (3 * Real.log 2) - 1 / 16)) :
    (startIndex K : ℝ) + Csum * K + CT * K / 16 ≤ topIndex (CT * K) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (startIndex K : ℝ) < 3 * K + 1 := Nat.ceil_lt_add_one (by linarith)
  have h2 : CT * K / (3 * Real.log 2) - 1 < topIndex (CT * K) := Nat.sub_one_lt_floor _
  have h3 : CT * K / (3 * Real.log 2) =
      CT * (1 / (3 * Real.log 2) - 1 / 16) * K + CT * K / 16 := by
    field_simp
    ring
  have h4 : (Csum + 5) * K ≤ CT * (1 / (3 * Real.log 2) - 1 / 16) * K :=
    mul_le_mul_of_nonneg_right hCT (by linarith)
  nlinarith

/-- Row I-d of the parameter table: for fixed `A`, `A (1 + log K)^2 ≤ (log K)^4` for all large
`K`. With `J ≤ A₁ (1 + log K)` stages this gives `K^{10J} · 16/ε₀ ≤ ℬ`, the smallness of the
accumulated excess `exp(O((log K)^2)) ℬ^{-1}` in Section 45.3 [sec:Sum]. -/
theorem accumulated_excess_eventually (A : ℝ) :
    ∀ᶠ K in atTop, A * (1 + Real.log K) ^ 2 ≤ Real.log K ^ 4 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (4 * |A|))] with K hK
  have hx1 : 1 ≤ Real.log K := le_trans (le_max_left _ _) hK
  have hxA : 4 * |A| ≤ Real.log K := le_trans (le_max_right _ _) hK
  have h1 : (1 + Real.log K) ^ 2 ≤ 4 * Real.log K ^ 2 := by nlinarith
  have h2 : A * (1 + Real.log K) ^ 2 ≤ |A| * (4 * Real.log K ^ 2) :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self A) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg A))
  have h3 : |A| * (4 * Real.log K ^ 2) ≤ Real.log K * Real.log K ^ 2 := by
    nlinarith [sq_nonneg (Real.log K)]
  have h4 : Real.log K * Real.log K ^ 2 ≤ Real.log K ^ 4 := by nlinarith [sq_nonneg (Real.log K)]
  linarith

/-- Row I-b of the parameter table: the stages `j < J` of Section 45.3 [sec:Sum], with heights
`H_j = 2^{-j} H_0`, `H_0 = 2 C_pad K` and input heights at least `H_fin`, have total width at
most `C_sum K` for all large `K`. -/
theorem stageWidth_sum_le {Cpad C0 U Hfin : ℝ} (hCpad : 0 < Cpad) (hC0 : 0 < C0) (hU : 0 < U)
    (hHfin : 0 < Hfin) :
    ∃ Csum : ℝ, 0 < Csum ∧ ∀ᶠ K in atTop, ∀ J : ℕ,
      (∀ j < J, Hfin ≤ 2 * Cpad * K / 2 ^ j) →
      (∑ j ∈ Finset.range J, (stageWidth C0 U K (2 * Cpad * K / 2 ^ j) : ℝ)) ≤ Csum * K := by
  set l : ℝ := max 0 (Real.log (2 * Cpad)⁻¹) with hl
  set c : ℝ := C0 * U * Real.sqrt (2 * Cpad) * (1 + l) with hc
  set A : ℝ := 1 + (1 + |Real.log (2 * Cpad / Hfin)|) / Real.log 2 with hA
  set r : ℝ := Real.sqrt 2 / 2 with hr
  have hl0 : 0 ≤ l := le_max_left _ _
  have hc0 : 0 ≤ c := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hA0 : 0 < A := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ^ 2 = 1 / 2 := by
    rw [hr, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hr1 : r ≤ 7072 / 10000 := by nlinarith
  -- the partial sums of `(1 + j) r^j` are at most `(1 - r)^{-2} ≤ 12`
  have hgeo : ∀ J : ℕ, ∑ j ∈ Finset.range J, (1 + (j : ℝ)) * r ^ j ≤ 12 := by
    intro J
    have hid : ∀ n : ℕ, (1 - r) ^ 2 * ∑ j ∈ Finset.range n, (1 + (j : ℝ)) * r ^ j =
        1 - r ^ n * (1 + n * (1 - r)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        push_cast
        ring
    have h1 : (1 - r) ^ 2 * ∑ j ∈ Finset.range J, (1 + (j : ℝ)) * r ^ j ≤ 1 := by
      rw [hid J]
      have : 0 ≤ r ^ J * (1 + J * (1 - r)) :=
        mul_nonneg (pow_nonneg hr0 _)
          (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (by linarith)))
      linarith
    have h2 : 1 / 12 ≤ (1 - r) ^ 2 := by nlinarith
    have h3 : 0 ≤ ∑ j ∈ Finset.range J, (1 + (j : ℝ)) * r ^ j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (pow_nonneg hr0 _)
    nlinarith [mul_le_mul_of_nonneg_right h2 h3]
  refine ⟨12 * c + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (12 * A * (Nat.factorial 14 : ℝ)))]
    with K hK1 hKx J hJ
  have hK0 : 0 < K := by linarith
  have hx1 : 1 ≤ Real.log K := le_trans (le_max_left _ _) hKx
  have hxA : 12 * A * (Nat.factorial 14 : ℝ) ≤ Real.log K := le_trans (le_max_right _ _) hKx
  -- the number of stages is `O(1 + log K)`
  have hJA : (J : ℝ) ≤ A * (1 + Real.log K) := by
    rcases Nat.eq_zero_or_pos J with h0 | hpos
    · rw [h0, Nat.cast_zero]
      exact mul_nonneg hA0.le (by linarith)
    · have h := hJ (J - 1) (by omega)
      rw [le_div_iff₀ (by positivity)] at h
      have h' : (2 : ℝ) ^ (J - 1) ≤ 2 * Cpad / Hfin * K := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hHfin, mul_comm]
        exact h
      have hlog := Real.log_le_log (by positivity) h'
      rw [Real.log_pow, Real.log_mul (by positivity) hK0.ne', Nat.cast_sub (by omega : 1 ≤ J),
        Nat.cast_one] at hlog
      have hm := le_abs_self (Real.log (2 * Cpad / Hfin))
      have h4 : (J : ℝ) - 1 ≤ (Real.log K + |Real.log (2 * Cpad / Hfin)|) / Real.log 2 := by
        rw [le_div_iff₀ hl2]
        linarith
      have h5 : (Real.log K + |Real.log (2 * Cpad / Hfin)|) / Real.log 2 ≤
          (1 + |Real.log (2 * Cpad / Hfin)|) / Real.log 2 * (1 + Real.log K) := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hl2.le
        nlinarith [mul_nonneg (abs_nonneg (Real.log (2 * Cpad / Hfin))) (zero_le_one.trans hx1)]
      have h6 : A * (1 + Real.log K) = 1 + Real.log K +
          (1 + |Real.log (2 * Cpad / Hfin)|) / Real.log 2 * (1 + Real.log K) := by
        rw [hA]
        ring
      linarith
  -- the polylogarithmic part is at most `K`
  have hpoly : (J : ℝ) * (5 * (Real.log K ^ 4) ^ 3 + 1) ≤ K := by
    have h12 : (1 : ℝ) ≤ Real.log K ^ 12 := one_le_pow₀ hx1
    have h1 : (J : ℝ) * (5 * (Real.log K ^ 4) ^ 3 + 1) ≤ 12 * A * Real.log K ^ 13 := by
      have h2 : (J : ℝ) ≤ A * (2 * Real.log K) :=
        le_trans hJA (mul_le_mul_of_nonneg_left (by linarith) hA0.le)
      have h3 : 5 * (Real.log K ^ 4) ^ 3 + 1 ≤ 6 * Real.log K ^ 12 := by
        rw [← pow_mul]
        norm_num
        linarith
      calc (J : ℝ) * (5 * (Real.log K ^ 4) ^ 3 + 1)
          ≤ (A * (2 * Real.log K)) * (6 * Real.log K ^ 12) :=
            mul_le_mul h2 h3 (by positivity) (mul_nonneg hA0.le (by linarith))
        _ = 12 * A * Real.log K ^ 13 := by ring
    have h4 : 12 * A * Real.log K ^ 13 ≤ Real.log K ^ 14 / (Nat.factorial 14 : ℝ) := by
      rw [le_div_iff₀ (by positivity), pow_succ' (Real.log K) 13]
      calc 12 * A * Real.log K ^ 13 * (Nat.factorial 14 : ℝ)
          = 12 * A * (Nat.factorial 14 : ℝ) * Real.log K ^ 13 := by ring
        _ ≤ Real.log K * Real.log K ^ 13 :=
            mul_le_mul_of_nonneg_right hxA (pow_nonneg (by linarith) _)
    have h5 := Real.pow_div_factorial_le_exp (Real.log K) (by linarith) 14
    rw [Real.exp_log hK0] at h5
    linarith
  -- the width of one stage
  have hwidth : ∀ j : ℕ, (stageWidth C0 U K (2 * Cpad * K / 2 ^ j) : ℝ) ≤
      (5 * (Real.log K ^ 4) ^ 3 + 1) + c * K * ((1 + (j : ℝ)) * r ^ j) := by
    intro j
    have hs : Real.sqrt (K * (2 * Cpad * K / 2 ^ j)) = K * Real.sqrt (2 * Cpad) * r ^ j := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      have h1 : r ^ j * r ^ j = 1 / 2 ^ j := by
        rw [← mul_pow, ← sq, hr2, div_pow, one_pow]
      have h2 : Real.sqrt (2 * Cpad) * Real.sqrt (2 * Cpad) = 2 * Cpad :=
        Real.mul_self_sqrt (by positivity)
      calc K * (2 * Cpad * K / 2 ^ j) = K * K * (2 * Cpad) * (1 / 2 ^ j) := by ring
        _ = K * K * (Real.sqrt (2 * Cpad) * Real.sqrt (2 * Cpad)) * (r ^ j * r ^ j) := by
            rw [h1, h2]
        _ = K * Real.sqrt (2 * Cpad) * r ^ j * (K * Real.sqrt (2 * Cpad) * r ^ j) := by ring
    have hlg : 1 + max 0 (Real.log (K / (2 * Cpad * K / 2 ^ j))) ≤ (1 + l) * (1 + (j : ℝ)) := by
      have h1 : K / (2 * Cpad * K / 2 ^ j) = (2 * Cpad)⁻¹ * 2 ^ j := by
        field_simp
      have h2 : Real.log (K / (2 * Cpad * K / 2 ^ j)) =
          Real.log (2 * Cpad)⁻¹ + (j : ℝ) * Real.log 2 := by
        rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h3 : max 0 (Real.log (K / (2 * Cpad * K / 2 ^ j))) ≤ l + (j : ℝ) := by
        refine max_le (add_nonneg hl0 (Nat.cast_nonneg _)) ?_
        rw [h2]
        exact add_le_add (le_max_right _ _)
          (mul_le_of_le_one_right (Nat.cast_nonneg _) hl2')
      nlinarith [mul_nonneg hl0 (Nat.cast_nonneg (α := ℝ) j)]
    have harg : C0 * U * Real.sqrt (K * (2 * Cpad * K / 2 ^ j)) *
        (1 + max 0 (Real.log (K / (2 * Cpad * K / 2 ^ j)))) ≤
        c * K * ((1 + (j : ℝ)) * r ^ j) := by
      rw [hs]
      calc C0 * U * (K * Real.sqrt (2 * Cpad) * r ^ j) *
            (1 + max 0 (Real.log (K / (2 * Cpad * K / 2 ^ j))))
          ≤ C0 * U * (K * Real.sqrt (2 * Cpad) * r ^ j) * ((1 + l) * (1 + (j : ℝ))) :=
            mul_le_mul_of_nonneg_left hlg (by positivity)
        _ = c * K * ((1 + (j : ℝ)) * r ^ j) := by
            rw [hc]
            ring
    unfold stageWidth
    refine le_trans (Nat.ceil_lt_add_one ?_).le (by linarith)
    have : 0 ≤ 1 + max 0 (Real.log (K / (2 * Cpad * K / 2 ^ j))) :=
      add_nonneg zero_le_one (le_max_left _ _)
    positivity
  calc ∑ j ∈ Finset.range J, (stageWidth C0 U K (2 * Cpad * K / 2 ^ j) : ℝ)
      ≤ ∑ j ∈ Finset.range J,
          ((5 * (Real.log K ^ 4) ^ 3 + 1) + c * K * ((1 + (j : ℝ)) * r ^ j)) :=
        Finset.sum_le_sum fun j _ => hwidth j
    _ = (J : ℝ) * (5 * (Real.log K ^ 4) ^ 3 + 1) +
          c * K * ∑ j ∈ Finset.range J, (1 + (j : ℝ)) * r ^ j := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.mul_sum]
    _ ≤ K + c * K * 12 :=
        add_le_add hpoly (mul_le_mul_of_nonneg_left (hgeo J) (mul_nonneg hc0 hK0.le))
    _ = (12 * c + 1) * K := by ring

end Anderson2D.Transmission
