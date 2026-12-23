module

public import Anderson2D.Free.Hls

/-!
# The block bound of the free kernel

The blocks `P_k` about a centre `u` (pairs of annuli in the crossing coordinates grouped by the sum
of their indices) and the bound `‖P_j A_* P_k‖_{4/3→4} ≲ (1 + |j − k|)2^{−|j−k|/4}` of the proof
of Lemma 6.
-/

@[expose] public section

open scoped Real
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Free

/-- The block index `⌊log₂⟨j(y) − j(u)⟩⌋ + ⌊log₂⟨n(y) − n(u)⟩⌋` of a site `y` about the centre
`u` in the proof of Lemma 6 [fr:real]: the sum of the indices of its pair of annuli. -/
def crossBlock (L : ℕ) [NeZero L] (u y : Site L) : ℕ :=
  Nat.log 2 (1 + cyclicDist (y.1 + y.2) (u.1 + u.2)) +
    Nat.log 2 (1 + cyclicDist (y.1 - y.2) (u.1 - u.2))

/-- The indicator of the block `{y : crossBlock L u y = k}`, the projection `P_k` in the proof
of Lemma 6 [fr:real]. -/
def crossBlockInd (L : ℕ) [NeZero L] (u : Site L) (k : ℕ) : Site L → ℝ :=
  fun y => if crossBlock L u y = k then 1 else 0

open Finset

/-! ### Annuli on one cycle -/

/-- The index `⌊log₂⟨J − c⟩⌋` of the dyadic annulus about the centre `c` of the cycle that
contains `J`, in the proof of Lemma 6 [fr:real]. -/
def block_ann {L : ℕ} (c J : ZMod L) : ℕ := Nat.log 2 (1 + cyclicDist J c)

/-- The one-cycle kernel `⟨J − K⟩^{−1/2}` restricted to the pairs whose annulus indices about `c`
differ by `d`, in the proof of Lemma 6 [fr:real]. -/
def block_diffKer {L : ℕ} (c : ZMod L) (d : ℤ) (J K : ZMod L) : ℝ :=
  if (block_ann c J : ℤ) - block_ann c K = d then (1 + (cyclicDist J K : ℝ)) ^ (-(1 / 2 : ℝ))
  else 0

section Cycle

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- The cyclic distance is symmetric. -/
private lemma block_cyc_comm (a b : ZMod L) : cyclicDist a b = cyclicDist b a := by
  unfold cyclicDist; exact min_comm _ _

/-- The cyclic distance as the absolute value of the least residue. -/
private lemma block_cyc_eq_natAbs (x y : ZMod L) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The triangle inequality for the cyclic distance. -/
private lemma block_cyc_triangle (a b c : ZMod L) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [block_cyc_eq_natAbs, block_cyc_eq_natAbs, block_cyc_eq_natAbs,
    show a - c = (a - b) + (b - c) by ring]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

omit [NeZero L] in
/-- The annulus index brackets the distance: `2^a ≤ ⟨J − c⟩ < 2^{a+1}`. -/
private lemma block_ann_bounds (c J : ZMod L) :
    2 ^ block_ann c J ≤ 1 + cyclicDist J c ∧ 1 + cyclicDist J c < 2 ^ (block_ann c J + 1) :=
  ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩

/-- The annulus of index `n` has at most `4·2^n` points. -/
private lemma block_card_ann (c : ZMod L) (n : ℕ) :
    (#(univ.filter fun J : ZMod L => block_ann c J = n) : ℝ) ≤ 4 * 2 ^ n := by
  classical
  set B : ℕ := 2 ^ (n + 1) with hB
  have hsub : (univ.filter fun J : ZMod L => block_ann c J = n) ⊆
      (univ.filter fun J : ZMod L => (J - c).val < B) ∪
        (univ.filter fun J : ZMod L => (c - J).val < B) := by
    intro J hJ
    have hJ' := (mem_filter.1 hJ).2
    have h2 := (block_ann_bounds c J).2
    rw [hJ'] at h2
    simp only [mem_union, mem_filter, mem_univ, true_and]
    have hmin : min (J - c).val (c - J).val < B := by
      have : cyclicDist J c = min (J - c).val (c - J).val := rfl
      omega
    rcases min_choice (J - c).val (c - J).val with h | h <;> rw [h] at hmin
    · exact Or.inl hmin
    · exact Or.inr hmin
  have hc1 : #(univ.filter fun J : ZMod L => (J - c).val < B) ≤ #(range B) := by
    refine card_le_card_of_injOn (fun J => (J - c).val) (fun J hJ => ?_) (fun J _ J' _ h => ?_)
    · simpa using (mem_filter.1 hJ).2
    · have := ZMod.val_injective L h
      simpa using this
  have hc2 : #(univ.filter fun J : ZMod L => (c - J).val < B) ≤ #(range B) := by
    refine card_le_card_of_injOn (fun J => (c - J).val) (fun J hJ => ?_) (fun J _ J' _ h => ?_)
    · simpa using (mem_filter.1 hJ).2
    · have := ZMod.val_injective L h
      simpa using this
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at hc1 hc2
  have : #(univ.filter fun J : ZMod L => block_ann c J = n) ≤ 2 * 2 ^ (n + 1) := by omega
  calc (#(univ.filter fun J : ZMod L => block_ann c J = n) : ℝ) ≤ ((2 * 2 ^ (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast this
    _ = 4 * 2 ^ n := by push_cast; ring

/-- On a set of points with one common annulus index `n`, `Σ 2^{−n} ≤ 4`. -/
private lemma block_sum_half_le (c : ZMod L) (s : Finset (ZMod L))
    (hs : ∀ J ∈ s, ∀ J' ∈ s, block_ann c J = block_ann c J') :
    ∑ J ∈ s, (1 / 2 : ℝ) ^ block_ann c J ≤ 4 := by
  classical
  rcases s.eq_empty_or_nonempty with h | ⟨J₀, hJ₀⟩
  · simp [h]
  set n := block_ann c J₀ with hn
  have hsub : s ⊆ univ.filter fun J : ZMod L => block_ann c J = n := fun J hJ => by
    simpa using hs J hJ J₀ hJ₀
  have e : ∑ J ∈ s, (1 / 2 : ℝ) ^ block_ann c J = #s * (1 / 2 : ℝ) ^ n := by
    rw [sum_congr rfl fun J hJ => by rw [hs J hJ J₀ hJ₀], sum_const, nsmul_eq_mul]
  rw [e]
  have h1 : (#s : ℝ) ≤ 4 * 2 ^ n := (Nat.cast_le.2 (card_le_card hsub)).trans (block_card_ann c n)
  calc (#s : ℝ) * (1 / 2 : ℝ) ^ n ≤ 4 * 2 ^ n * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 4 := by rw [mul_assoc, ← mul_pow]; norm_num

/-- Off the near diagonal the kernel is small: if the annulus indices `a, a'` of `J, K` differ by
at least `3`, then `(⟨J − K⟩^{−1/2})⁴ ≤ 4·2^{−a}2^{−a'}2^{−|a−a'|}`. -/
private lemma block_far (c J K : ZMod L)
    (h3 : 3 ≤ |(block_ann c J : ℤ) - block_ann c K|) :
    ((1 + (cyclicDist J K : ℝ)) ^ (-(1 / 2 : ℝ))) ^ (4 : ℝ) ≤
      4 * (1 / 2 : ℝ) ^ block_ann c J * (1 / 2 : ℝ) ^ block_ann c K *
        (1 / 2 : ℝ) ^ ((block_ann c J : ℤ) - block_ann c K).natAbs := by
  set a := block_ann c J with ha
  set a' := block_ann c K with ha'
  obtain ⟨hJ1, hJ2⟩ := block_ann_bounds c J
  obtain ⟨hK1, hK2⟩ := block_ann_bounds c K
  rw [← ha] at hJ1 hJ2
  rw [← ha'] at hK1 hK2
  have t1 := block_cyc_triangle J K c
  have t2 := block_cyc_triangle K J c
  rw [block_cyc_comm K J] at t2
  -- `2^M ≤ 2⟨J − K⟩` with `M = max a a'`, and `a + a' + |a − a'| = 2M`
  obtain ⟨M, hM, hsum⟩ : ∃ M : ℕ, 2 ^ M ≤ 2 * (1 + cyclicDist J K) ∧
      a + a' + ((a : ℤ) - a').natAbs = 2 * M := by
    rcases le_total a' a with h | h
    · have h3' : a' + 3 ≤ a := by
        rcases abs_cases ((a : ℤ) - a') with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
      have hp : 2 ^ (a' + 1) * 4 ≤ 2 ^ a :=
        calc 2 ^ (a' + 1) * 4 = 2 ^ (a' + 3) := by ring
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h3'
      exact ⟨a, by omega, by omega⟩
    · have h3' : a + 3 ≤ a' := by
        rcases abs_cases ((a : ℤ) - a') with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
      have hp : 2 ^ (a + 1) * 4 ≤ 2 ^ a' :=
        calc 2 ^ (a + 1) * 4 = 2 ^ (a + 3) := by ring
          _ ≤ 2 ^ a' := Nat.pow_le_pow_right (by norm_num) h3'
      exact ⟨a', by omega, by omega⟩
  have hM' : (2 : ℝ) ^ M ≤ 2 * (1 + (cyclicDist J K : ℝ)) := by exact_mod_cast hM
  have e : 4 * (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a' * (1 / 2 : ℝ) ^ ((a : ℤ) - a').natAbs =
      4 * ((2 : ℝ) ^ M) ⁻¹ ^ 2 := by
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, ← add_assoc, hsum, inv_pow, ← pow_mul,
      one_div, inv_pow, mul_comm M 2]
  rw [← Real.rpow_mul (by positivity), show -(1 / 2 : ℝ) * 4 = -(2 : ℕ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [e, inv_pow, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h0 : (0 : ℝ) ≤ 2 ^ M := by positivity
  nlinarith [h0, hM']

omit [NeZero L] in
/-- The block kernel is nonnegative. -/
private lemma block_diffKer_nonneg (c : ZMod L) (d : ℤ) (J K : ZMod L) :
    0 ≤ block_diffKer c d J K := by
  unfold block_diffKer; split_ifs <;> positivity

omit [NeZero L] in
/-- The block kernel is at most the one-cycle kernel `⟨J − K⟩^{−1/2}`. -/
private lemma block_diffKer_le (c : ZMod L) (d : ℤ) (J K : ZMod L) :
    block_diffKer c d J K ≤ (1 + (cyclicDist J K : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  unfold block_diffKer; split_ifs <;> first | exact le_rfl | positivity

/-- The off-diagonal one-dimensional blocks: for `|d| ≥ 3` the kernel of the pairs of annuli
whose indices differ by `d` maps `ℓ^{4/3} → ℓ⁴` with constant `64·2^{−|d|}` in fourth powers. -/
private lemma block_off (c : ZMod L) (d : ℤ) (hd : 3 ≤ |d|) (g : ZMod L → ℝ)
    (hg : ∀ x, 0 ≤ g x) :
    ∑ J, (∑ K, block_diffKer c d J K * g K) ^ (4 : ℝ) ≤
      64 * (1 / 2 : ℝ) ^ d.natAbs * (∑ K, g K ^ (4 / 3 : ℝ)) ^ 3 := by
  classical
  set W : ℝ := ∑ K, g K ^ (4 / 3 : ℝ) with hW
  have hg43 : ∀ K, 0 ≤ g K ^ (4 / 3 : ℝ) := fun K => Real.rpow_nonneg (hg K) _
  have hW0 : 0 ≤ W := sum_nonneg fun K _ => hg43 K
  set sJ : ZMod L → Finset (ZMod L) := fun J =>
    univ.filter fun K => (block_ann c J : ℤ) - block_ann c K = d with hsJ
  set S : ZMod L → ℝ := fun J => ∑ K ∈ sJ J, g K ^ (4 / 3 : ℝ) with hS
  have hS0 : ∀ J, 0 ≤ S J := fun J => sum_nonneg fun K _ => hg43 K
  have hSW : ∀ J, S J ≤ W := fun J =>
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun K _ _ => hg43 K
  set κ : ZMod L → ZMod L → ℝ := fun J K => (1 + (cyclicDist J K : ℝ)) ^ (-(1 / 2 : ℝ)) with hκ
  have hκ0 : ∀ J K, 0 ≤ κ J K := fun J K => by simp only [hκ]; positivity
  -- the row sum is a sum over `sJ J`
  have hrow : ∀ J, ∑ K, block_diffKer c d J K * g K = ∑ K ∈ sJ J, κ J K * g K := fun J => by
    rw [hsJ, sum_filter]
    refine sum_congr rfl fun K _ => ?_
    unfold block_diffKer
    split_ifs <;> simp [hκ]
  -- the fourth powers of the kernel on `sJ J`
  have hκ4 : ∀ J, ∑ K ∈ sJ J, κ J K ^ (4 : ℝ) ≤
      16 * (1 / 2 : ℝ) ^ block_ann c J * (1 / 2 : ℝ) ^ d.natAbs := by
    intro J
    have hpt : ∀ K ∈ sJ J, κ J K ^ (4 : ℝ) ≤
        4 * (1 / 2 : ℝ) ^ block_ann c J * (1 / 2 : ℝ) ^ d.natAbs *
          (1 / 2 : ℝ) ^ block_ann c K := by
      intro K hK
      have hK' : (block_ann c J : ℤ) - block_ann c K = d := (mem_filter.1 hK).2
      have h := block_far c J K (by rw [hK']; exact hd)
      rw [hK'] at h
      exact h.trans_eq (by ring)
    calc _ ≤ ∑ K ∈ sJ J, 4 * (1 / 2 : ℝ) ^ block_ann c J * (1 / 2 : ℝ) ^ d.natAbs *
          (1 / 2 : ℝ) ^ block_ann c K := sum_le_sum hpt
      _ = 4 * (1 / 2 : ℝ) ^ block_ann c J * (1 / 2 : ℝ) ^ d.natAbs *
          ∑ K ∈ sJ J, (1 / 2 : ℝ) ^ block_ann c K := by rw [mul_sum]
      _ ≤ 4 * (1 / 2 : ℝ) ^ block_ann c J * (1 / 2 : ℝ) ^ d.natAbs * 4 := by
          refine mul_le_mul_of_nonneg_left (block_sum_half_le c _ fun K hK K' hK' => ?_)
            (by positivity)
          have h1 := (mem_filter.1 hK).2
          have h2 := (mem_filter.1 hK').2
          omega
      _ = _ := by ring
  -- Hölder on each row
  have hrow4 : ∀ J, (∑ K, block_diffKer c d J K * g K) ^ (4 : ℝ) ≤
      16 * (1 / 2 : ℝ) ^ d.natAbs * W ^ 2 * ((1 / 2 : ℝ) ^ block_ann c J * S J) := by
    intro J
    rw [hrow J]
    have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (sJ J)
      (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩ : (4 : ℝ).HolderConjugate (4 / 3))
      (fun K _ => hκ0 J K) (fun K _ => hg K)
    have hA0 : 0 ≤ ∑ K ∈ sJ J, κ J K ^ (4 : ℝ) :=
      sum_nonneg fun K _ => Real.rpow_nonneg (hκ0 J K) _
    have hx0 : 0 ≤ ∑ K ∈ sJ J, κ J K * g K := sum_nonneg fun K _ => mul_nonneg (hκ0 J K) (hg K)
    have h4 := Real.rpow_le_rpow hx0 hH (by norm_num : (0 : ℝ) ≤ 4)
    rw [Real.mul_rpow (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg (hS0 J) _), ← Real.rpow_mul hA0,
      ← Real.rpow_mul (hS0 J), show (1 / 4 : ℝ) * 4 = 1 by norm_num,
      show (1 / (4 / 3) : ℝ) * 4 = (3 : ℕ) by norm_num, Real.rpow_one, Real.rpow_natCast] at h4
    refine h4.trans ?_
    have hS3 : S J ^ 3 ≤ W ^ 2 * S J := by
      have := hS0 J; have := hSW J
      nlinarith [mul_nonneg (hS0 J) (hS0 J), mul_le_mul (hSW J) (hSW J) (hS0 J) hW0]
    calc (∑ K ∈ sJ J, κ J K ^ (4 : ℝ)) * S J ^ 3
        ≤ (16 * (1 / 2 : ℝ) ^ block_ann c J * (1 / 2 : ℝ) ^ d.natAbs) * (W ^ 2 * S J) :=
          mul_le_mul (hκ4 J) hS3 (pow_nonneg (hS0 J) 3) (by positivity)
      _ = _ := by ring
  -- sum over `J`, exchange the sums, and use `Σ_{J} 2^{−a(J)} ≤ 4` on each column
  calc _ ≤ ∑ J, 16 * (1 / 2 : ℝ) ^ d.natAbs * W ^ 2 * ((1 / 2 : ℝ) ^ block_ann c J * S J) :=
        sum_le_sum fun J _ => hrow4 J
    _ = 16 * (1 / 2 : ℝ) ^ d.natAbs * W ^ 2 *
        ∑ K, g K ^ (4 / 3 : ℝ) * ∑ J ∈ univ.filter (fun J =>
          (block_ann c J : ℤ) - block_ann c K = d), (1 / 2 : ℝ) ^ block_ann c J := by
        rw [← mul_sum]
        congr 1
        simp only [hS, hsJ, mul_sum, sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun K _ => sum_congr rfl fun J _ => ?_
        split_ifs <;> ring
    _ ≤ 16 * (1 / 2 : ℝ) ^ d.natAbs * W ^ 2 * ∑ K, g K ^ (4 / 3 : ℝ) * 4 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun K _ =>
          mul_le_mul_of_nonneg_left (block_sum_half_le c _ fun J hJ J' hJ' => ?_) (hg43 K))
          (by positivity)
        have h1 := (mem_filter.1 hJ).2
        have h2 := (mem_filter.1 hJ').2
        omega
    _ = _ := by rw [← sum_mul, ← hW]; ring

end Cycle

/-- `ρ = 2^{−1/4}` has `0 < ρ < 1` and `ρ⁴ = 1/2`. -/
private lemma block_rho : 0 < (2 : ℝ) ^ (-(1 / 4 : ℝ)) ∧ (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 ∧
    ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 = 1 / 2 := by
  refine ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- The one-dimensional blocks: the kernel of the pairs of annuli about `c` whose indices differ
by `d` maps `ℓ^{4/3} → ℓ⁴` with norm at most `a·2^{−|d|/4}`, uniformly in `L` and `c`
(in fourth powers). -/
private lemma block_oneDim : ∃ a : ℝ, 0 ≤ a ∧ ∀ (L : ℕ) [NeZero L] (c : ZMod L) (d : ℤ)
    (g : ZMod L → ℝ), (∀ x, 0 ≤ g x) →
    ∑ J, (∑ K, block_diffKer c d J K * g K) ^ (4 : ℝ) ≤
      (a * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ d.natAbs) ^ (4 : ℝ) *
        (∑ K, g K ^ (4 / 3 : ℝ)) ^ ((4 : ℝ) / (4 / 3)) := by
  obtain ⟨Cc, hCc, hcyc⟩ := hls_cyc (p := 4 / 3) (q := 4) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨-, -, hρ4⟩ := block_rho
  set A : ℝ := 64 + 4 * Cc with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A ^ (1 / 4 : ℝ), Real.rpow_nonneg hA0 _, fun L _ c d g hg => ?_⟩
  have e4 : (A ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ d.natAbs) ^ (4 : ℝ) =
      A * (1 / 2 : ℝ) ^ d.natAbs := by
    rw [Real.rpow_ofNat, mul_pow, ← pow_mul, mul_comm d.natAbs 4, pow_mul, hρ4,
      ← Real.rpow_natCast, ← Real.rpow_mul hA0]
    norm_num
  have e3 : (∑ K, g K ^ (4 / 3 : ℝ)) ^ ((4 : ℝ) / (4 / 3)) = (∑ K, g K ^ (4 / 3 : ℝ)) ^ 3 := by
    rw [show (4 : ℝ) / (4 / 3) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hW0 : 0 ≤ ∑ K, g K ^ (4 / 3 : ℝ) := Finset.sum_nonneg fun K _ => Real.rpow_nonneg (hg K) _
  rw [e4, e3]
  rcases le_or_gt 3 |d| with hd | hd
  · refine (block_off c d hd g hg).trans ?_
    gcongr
    linarith
  · have hn : d.natAbs ≤ 2 := by
      have := abs_lt.1 hd
      omega
    have hhalf : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ d.natAbs :=
      calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        _ ≤ (1 / 2 : ℝ) ^ d.natAbs := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have h := hcyc L g hg
    rw [show (-(1 + 1 / 4 - 1 / (4 / 3)) : ℝ) = -(1 / 2) by norm_num, e3] at h
    calc _ ≤ ∑ J, (∑ K, (1 + (cyclicDist J K : ℝ)) ^ (-(1 / 2 : ℝ)) * g K) ^ (4 : ℝ) :=
          Finset.sum_le_sum fun J _ => Real.rpow_le_rpow
            (Finset.sum_nonneg fun K _ => mul_nonneg (block_diffKer_nonneg c d J K) (hg K))
            (Finset.sum_le_sum fun K _ => mul_le_mul_of_nonneg_right
              (block_diffKer_le c d J K) (hg K)) (by norm_num)
      _ ≤ Cc * (∑ K, g K ^ (4 / 3 : ℝ)) ^ 3 := h
      _ ≤ A * (1 / 2 : ℝ) ^ d.natAbs * (∑ K, g K ^ (4 / 3 : ℝ)) ^ 3 := by
          gcongr
          nlinarith

/-! ### The sum over the differences of the annulus indices -/

/-- Geometric partial sums: `Σ_{n<K} ρ^{n ∸ M} + ρ^{K ∸ M}/(1 − ρ) = min(K, M) + 1/(1 − ρ)`. -/
private lemma block_geom_eq {ρ : ℝ} (hρ1 : ρ < 1) (M K : ℕ) :
    (∑ n ∈ range K, ρ ^ (n - M)) + ρ ^ (K - M) / (1 - ρ) = (min K M : ℕ) + 1 / (1 - ρ) := by
  have h1 : (1 - ρ) ≠ 0 := by linarith
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    rcases lt_or_ge K M with h | h
    · have e1 : K - M = 0 := by omega
      have e2 : K + 1 - M = 0 := by omega
      rw [e1, min_eq_left h.le] at ih
      rw [e1, e2, min_eq_left (by omega : K + 1 ≤ M)]
      push_cast
      linarith
    · have e2 : K + 1 - M = (K - M) + 1 := by omega
      rw [min_eq_right h] at ih
      rw [min_eq_right (by omega : M ≤ K + 1), e2]
      have key : ρ ^ (K - M) + ρ ^ (K - M + 1) / (1 - ρ) = ρ ^ (K - M) / (1 - ρ) := by
        field_simp
        ring
      linarith

/-- `Σ_{n ∈ S} ρ^{n ∸ M} ≤ M + 1/(1 − ρ)` for every finite set `S` of naturals. -/
private lemma block_sum_nat_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (M : ℕ) (S : Finset ℕ) :
    ∑ n ∈ S, ρ ^ (n - M) ≤ M + 1 / (1 - ρ) := by
  have hsub := Finset.subset_range_sup_succ S
  set K := (S.sup id).succ
  have e := block_geom_eq hρ1 M K
  have h0 : 0 ≤ ρ ^ (K - M) / (1 - ρ) := div_nonneg (pow_nonneg hρ0 _) (by linarith)
  have hmin : ((min K M : ℕ) : ℝ) ≤ M := by exact_mod_cast min_le_right K M
  calc _ ≤ ∑ n ∈ range K, ρ ^ (n - M) :=
        sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => pow_nonneg hρ0 _
    _ ≤ _ := by linarith

/-- `Σ_{d ∈ D} ρ^{|d| ∸ M} ≤ 2(M + 1/(1 − ρ))` for every finite set `D` of integers. -/
private lemma block_sum_int_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (M : ℕ) (D : Finset ℤ) :
    ∑ d ∈ D, ρ ^ (d.natAbs - M) ≤ 2 * (M + 1 / (1 - ρ)) := by
  classical
  rw [← sum_filter_add_sum_filter_not D (fun d => 0 ≤ d)]
  have hpos : ∑ d ∈ D.filter (fun d => 0 ≤ d), ρ ^ (d.natAbs - M) =
      ∑ n ∈ (D.filter (fun d => 0 ≤ d)).image Int.natAbs, ρ ^ (n - M) := by
    rw [sum_image]
    intro x hx y hy h
    have := (mem_filter.1 hx).2; have := (mem_filter.1 hy).2
    omega
  have hneg : ∑ d ∈ D.filter (fun d => ¬ 0 ≤ d), ρ ^ (d.natAbs - M) =
      ∑ n ∈ (D.filter (fun d => ¬ 0 ≤ d)).image Int.natAbs, ρ ^ (n - M) := by
    rw [sum_image]
    intro x hx y hy h
    have := (mem_filter.1 hx).2; have := (mem_filter.1 hy).2
    omega
  rw [hpos, hneg]
  linarith [block_sum_nat_le hρ0 hρ1 M ((D.filter (fun d => 0 ≤ d)).image Int.natAbs),
    block_sum_nat_le hρ0 hρ1 M ((D.filter (fun d => ¬ 0 ≤ d)).image Int.natAbs)]

/-- The sum over the differences: `Σ_{d ∈ D} ρ^{|d|}ρ^{|m−d|} ≤ 2(|m| + 1/(1 − ρ))ρ^{|m|}` for
every finite set `D` of integers. -/
private lemma block_sum_conv {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℤ) (D : Finset ℤ) :
    ∑ d ∈ D, ρ ^ d.natAbs * ρ ^ (m - d).natAbs ≤
      2 * (m.natAbs + 1 / (1 - ρ)) * ρ ^ m.natAbs := by
  have hpt : ∀ d ∈ D, ρ ^ d.natAbs * ρ ^ (m - d).natAbs ≤
      ρ ^ m.natAbs * ρ ^ (d.natAbs - m.natAbs) := fun d _ => by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
  calc _ ≤ ∑ d ∈ D, ρ ^ m.natAbs * ρ ^ (d.natAbs - m.natAbs) := sum_le_sum hpt
    _ = ρ ^ m.natAbs * ∑ d ∈ D, ρ ^ (d.natAbs - m.natAbs) := by rw [mul_sum]
    _ ≤ ρ ^ m.natAbs * (2 * (m.natAbs + 1 / (1 - ρ))) :=
        mul_le_mul_of_nonneg_left (block_sum_int_le hρ0 hρ1 _ D) (pow_nonneg hρ0 _)
    _ = _ := by ring

/-! ### The blocks on the product of two cycles -/

/-- Minkowski's inequality for a finite sum of nonnegative functions in `ℓ^r`, `r ≥ 1`. -/
private lemma block_minkowski {ι κ : Type*} (s : Finset ι) (t : Finset κ) (u : κ → ι → ℝ)
    (hu : ∀ k i, 0 ≤ u k i) {r : ℝ} (hr : 1 ≤ r) :
    (∑ i ∈ s, (∑ k ∈ t, u k i) ^ r) ^ (1 / r) ≤ ∑ k ∈ t, (∑ i ∈ s, u k i ^ r) ^ (1 / r) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    rw [Real.zero_rpow (by linarith), sum_const_zero, Real.zero_rpow (by positivity)]
  | insert a t ha ih =>
    simp only [sum_insert ha]
    refine (Real.Lp_add_le_of_nonneg s hr (fun i _ => hu a i)
      (fun i _ => sum_nonneg fun k _ => hu k i)).trans ?_
    exact add_le_add le_rfl ih

/-- The block bound on the product of the two cycles of crossing coordinates, in counting
measure and fourth powers: the kernel `[s(v) = j][s(v') = k]⟨v₁ − v₁'⟩^{−1/2}⟨v₂ − v₂'⟩^{−1/2}`,
`s(v)` the sum of the annulus indices about `(c₁, c₂)`, maps `ℓ^{4/3} → ℓ⁴` with norm at most
`B(1 + |j − k|)2^{−|j−k|/4}`. -/
private lemma block_pairs : ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : ℕ) [NeZero L] (c₁ c₂ : ZMod L) (j k : ℕ)
    (G : ZMod L × ZMod L → ℝ), (∀ w, 0 ≤ G w) →
    ∑ v : ZMod L × ZMod L, (∑ v' : ZMod L × ZMod L,
      (if block_ann c₁ v.1 + block_ann c₂ v.2 = j then (1 : ℝ) else 0) *
        (if block_ann c₁ v'.1 + block_ann c₂ v'.2 = k then (1 : ℝ) else 0) *
        ((1 + (cyclicDist v.1 v'.1 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          (1 + (cyclicDist v.2 v'.2 : ℝ)) ^ (-(1 / 2 : ℝ))) * G v') ^ (4 : ℝ) ≤
      (B * (1 + (((j : ℤ) - k).natAbs : ℝ)) * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ ((j : ℤ) - k).natAbs)
        ^ (4 : ℝ) * (∑ w, G w ^ (4 / 3 : ℝ)) ^ ((4 : ℝ) / (4 / 3)) := by
  classical
  obtain ⟨a, ha, h1⟩ := block_oneDim
  obtain ⟨hρ0, hρ1, -⟩ := block_rho
  set ρ : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ)) with hρ
  have hcs : 0 ≤ 1 / (1 - ρ) := div_nonneg zero_le_one (by linarith)
  refine ⟨a ^ 2 * (2 * (1 + 1 / (1 - ρ))), by positivity, fun L _ c₁ c₂ j k G hG => ?_⟩
  set m : ℤ := (j : ℤ) - k with hm
  set M : ℕ := m.natAbs with hM
  set D : Finset ℤ := univ.image
    (fun p : ZMod L × ZMod L => (block_ann c₁ p.1 : ℤ) - block_ann c₁ p.2) with hD
  set Y : ℝ := (∑ w, G w ^ (4 / 3 : ℝ)) ^ ((4 : ℝ) / (4 / 3)) with hY
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (sum_nonneg fun w _ => Real.rpow_nonneg (hG w) _) _
  set T : ℤ → ZMod L × ZMod L → ℝ := fun d v => ∑ v' : ZMod L × ZMod L,
    block_diffKer c₁ d v.1 v'.1 * block_diffKer c₂ (m - d) v.2 v'.2 * G v' with hT
  have hT0 : ∀ d v, 0 ≤ T d v := fun d v => sum_nonneg fun v' _ =>
    mul_nonneg (mul_nonneg (block_diffKer_nonneg _ _ _ _) (block_diffKer_nonneg _ _ _ _)) (hG v')
  set kk : ZMod L × ZMod L → ZMod L × ZMod L → ℝ := fun v v' =>
    (if block_ann c₁ v.1 + block_ann c₂ v.2 = j then (1 : ℝ) else 0) *
      (if block_ann c₁ v'.1 + block_ann c₂ v'.2 = k then (1 : ℝ) else 0) *
      ((1 + (cyclicDist v.1 v'.1 : ℝ)) ^ (-(1 / 2 : ℝ)) *
        (1 + (cyclicDist v.2 v'.2 : ℝ)) ^ (-(1 / 2 : ℝ))) with hkk
  have hkk0 : ∀ v v', 0 ≤ kk v v' := fun v v' => by
    simp only [hkk]; split_ifs <;> positivity
  -- the kernel is dominated by the sum over the differences `d` of the tensor blocks
  have hdomk : ∀ v v', kk v v' ≤
      ∑ d ∈ D, block_diffKer c₁ d v.1 v'.1 * block_diffKer c₂ (m - d) v.2 v'.2 := by
    intro v v'
    by_cases hj : block_ann c₁ v.1 + block_ann c₂ v.2 = j
    · by_cases hk : block_ann c₁ v'.1 + block_ann c₂ v'.2 = k
      · have hmem : (block_ann c₁ v.1 : ℤ) - block_ann c₁ v'.1 ∈ D :=
          mem_image_of_mem _ (mem_univ (v.1, v'.1))
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun d =>
          block_diffKer c₁ d v.1 v'.1 * block_diffKer c₂ (m - d) v.2 v'.2)
          (fun d _ => mul_nonneg (block_diffKer_nonneg _ _ _ _) (block_diffKer_nonneg _ _ _ _))
          hmem)
        have hc2 : (block_ann c₂ v.2 : ℤ) - block_ann c₂ v'.2 =
            m - ((block_ann c₁ v.1 : ℤ) - block_ann c₁ v'.1) := by omega
        simp [hkk, block_diffKer, hj, hk, hc2]
      · simp only [hkk, hk, ite_false, mul_zero, zero_mul]
        exact sum_nonneg fun d _ =>
          mul_nonneg (block_diffKer_nonneg _ _ _ _) (block_diffKer_nonneg _ _ _ _)
    · simp only [hkk, hj, ite_false, zero_mul]
      exact sum_nonneg fun d _ =>
        mul_nonneg (block_diffKer_nonneg _ _ _ _) (block_diffKer_nonneg _ _ _ _)
  have hdom : ∀ v, ∑ v', kk v v' * G v' ≤ ∑ d ∈ D, T d v := by
    intro v
    calc _ ≤ ∑ v', (∑ d ∈ D, block_diffKer c₁ d v.1 v'.1 * block_diffKer c₂ (m - d) v.2 v'.2) *
          G v' := sum_le_sum fun v' _ => mul_le_mul_of_nonneg_right (hdomk v v') (hG v')
      _ = _ := by
          simp only [hT, sum_mul]
          rw [sum_comm]
  -- each tensor block
  have hten : ∀ d, (∑ v, T d v ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) ≤
      a ^ 2 * (ρ ^ d.natAbs * ρ ^ (m - d).natAbs) * Y ^ (1 / (4 : ℝ)) := by
    intro d
    have h := hls_tensor (block_diffKer c₁ d) (block_diffKer c₂ (m - d))
      (block_diffKer_nonneg c₁ d) (p := 4 / 3) (q := 4) (by norm_num) (by norm_num)
      (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
      (h1 L c₁ d) (h1 L c₂ (m - d)) G hG
    have e : (a * ρ ^ (m - d).natAbs) ^ (4 : ℝ) * (a * ρ ^ d.natAbs) ^ (4 : ℝ) =
        (a ^ 2 * (ρ ^ d.natAbs * ρ ^ (m - d).natAbs)) ^ (4 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      ring
    rw [e] at h
    have hX0 : 0 ≤ a ^ 2 * (ρ ^ d.natAbs * ρ ^ (m - d).natAbs) := by positivity
    refine (Real.rpow_le_rpow (sum_nonneg fun v _ => Real.rpow_nonneg (hT0 d v) _) h
      (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hX0 _) hY0, ← Real.rpow_mul hX0,
      show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]
  -- Minkowski over `d`, then the sum over the differences
  set Q : ℝ := ∑ v, (∑ d ∈ D, T d v) ^ (4 : ℝ) with hQ
  have hQ0 : 0 ≤ Q := sum_nonneg fun v _ => Real.rpow_nonneg (sum_nonneg fun d _ => hT0 d v) _
  set R : ℝ := a ^ 2 * (2 * (1 + 1 / (1 - ρ))) * (1 + (M : ℝ)) * ρ ^ M * Y ^ (1 / (4 : ℝ))
    with hR
  have hR0 : 0 ≤ R := by positivity
  have hQR : Q ^ (1 / (4 : ℝ)) ≤ R := by
    refine (block_minkowski univ D T hT0 (by norm_num : (1 : ℝ) ≤ 4)).trans ?_
    calc _ ≤ ∑ d ∈ D, a ^ 2 * (ρ ^ d.natAbs * ρ ^ (m - d).natAbs) * Y ^ (1 / (4 : ℝ)) :=
          sum_le_sum fun d _ => hten d
      _ = a ^ 2 * Y ^ (1 / (4 : ℝ)) * ∑ d ∈ D, ρ ^ d.natAbs * ρ ^ (m - d).natAbs := by
          rw [mul_sum]; exact sum_congr rfl fun d _ => by ring
      _ ≤ a ^ 2 * Y ^ (1 / (4 : ℝ)) * (2 * (M + 1 / (1 - ρ)) * ρ ^ M) :=
          mul_le_mul_of_nonneg_left (block_sum_conv hρ0.le hρ1 m D) (by positivity)
      _ ≤ R := by
          rw [hR]
          have hρM : 0 ≤ ρ ^ M := pow_nonneg hρ0.le _
          have hY4 : 0 ≤ Y ^ (1 / (4 : ℝ)) := Real.rpow_nonneg hY0 _
          have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
          have : (M : ℝ) + 1 / (1 - ρ) ≤ (1 + 1 / (1 - ρ)) * (1 + M) := by nlinarith
          calc a ^ 2 * Y ^ (1 / (4 : ℝ)) * (2 * (M + 1 / (1 - ρ)) * ρ ^ M)
              = (a ^ 2 * Y ^ (1 / (4 : ℝ)) * 2 * ρ ^ M) * (M + 1 / (1 - ρ)) := by ring
            _ ≤ (a ^ 2 * Y ^ (1 / (4 : ℝ)) * 2 * ρ ^ M) * ((1 + 1 / (1 - ρ)) * (1 + M)) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by ring
  have hQ4 : Q ≤ R ^ (4 : ℝ) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hQ0 _) hQR (by norm_num : (0 : ℝ) ≤ 4)
    rwa [← Real.rpow_mul hQ0, show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one] at this
  have hR4 : R ^ (4 : ℝ) = (a ^ 2 * (2 * (1 + 1 / (1 - ρ))) * (1 + (M : ℝ)) * ρ ^ M) ^ (4 : ℝ) *
      Y := by
    rw [hR, Real.mul_rpow (by positivity) (Real.rpow_nonneg hY0 _), ← Real.rpow_mul hY0,
      show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one]
  calc _ ≤ Q := sum_le_sum fun v _ => Real.rpow_le_rpow
        (sum_nonneg fun v' _ => mul_nonneg (hkk0 v v') (hG v')) (hdom v) (by norm_num)
    _ ≤ R ^ (4 : ℝ) := hQ4
    _ = _ := hR4

/-! ### The block bound -/

/-- The block bound in the proof of Lemma 6 [fr:real]: about every centre `u`, the blocks
`P_j A_* P_k` map `L^{4/3}(μ) → L⁴(μ)` with norm at most `C(1 + |j − k|)2^{−|j−k|/4}`, for every
`z` with `0 < η`, `|α| + η ≤ r₀` and `η²L ≥ 1`. -/
theorem freeKernel_map_block : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (z : ℂ), 0 < z.im → |z.re| + z.im ≤ r₀ → 1 ≤ z.im ^ 2 * L →
    ∀ (u : Site L) (j k : ℕ),
      MuBounded L z.im (4 / 3) 4 (C * (1 + |(j : ℝ) - k|) * (2 : ℝ) ^ (-(|(j : ℝ) - k| / 4)))
        (weightedKernel L (crossBlockInd L u j) (crossBlockInd L u k) (freeKernel L z)) := by
  classical
  obtain ⟨r₀, C₀, hr₀, hC₀, hprof⟩ := colProfile_le
  obtain ⟨B, hB, hpairs⟩ := block_pairs
  set P : ℝ := (2 : ℝ) ^ ((4 / 3 : ℝ) - 1) with hP
  have hP0 : 0 ≤ P := by positivity
  set E : ℝ := (2 * P ^ ((4 : ℝ) / (4 / 3))) ^ (1 / (4 : ℝ)) with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨r₀, C₀ * E * B + 1, hr₀, by positivity, fun L _ z hz hr hL u j k => ?_⟩
  set η : ℝ := z.im with hη
  have hcw : ∀ x y : Site L, 0 < crossWeight L x y := fun x y => by
    unfold crossWeight; positivity
  have hR0 : 0 < kernelRatio z := div_pos (by positivity) hz
  have hF : ∀ y w : Site L,
      ‖freeKernel L z y w‖ ≤ C₀ * (η * crossWeight L y w) ^ (-(1 / 2 : ℝ)) := by
    intro y w
    have h1 := (hprof L z hz hr hL w).1 y
    have h2 := (convProfile_bounds (kernelRatio z) hR0 (η * crossWeight L y w)
      (mul_pos hz (hcw y w)) (1 / 2) ⟨by norm_num, by norm_num⟩).2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC₀.le)
  set c₁ : ZMod L := u.1 + u.2 with hc₁
  set c₂ : ZMod L := u.1 - u.2 with hc₂
  set m : ℤ := (j : ℤ) - k with hm
  set M : ℕ := m.natAbs with hM
  set ρ : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ)) with hρ
  set X : ℝ := B * (1 + (M : ℝ)) * ρ ^ M with hX
  have hX0 : 0 ≤ X := by positivity
  set kt : ZMod L × ZMod L → ZMod L × ZMod L → ℝ := fun v v' =>
    (if block_ann c₁ v.1 + block_ann c₂ v.2 = j then (1 : ℝ) else 0) *
      (if block_ann c₁ v'.1 + block_ann c₂ v'.2 = k then (1 : ℝ) else 0) *
      ((1 + (cyclicDist v.1 v'.1 : ℝ)) ^ (-(1 / 2 : ℝ)) *
        (1 + (cyclicDist v.2 v'.2 : ℝ)) ^ (-(1 / 2 : ℝ))) with hkt
  have hkt0 : ∀ v v', 0 ≤ kt v v' := fun v v' => by
    simp only [hkt]; split_ifs <;> positivity
  set kS : Site L → Site L → ℝ := fun y w => kt (hls_crossPt y) (hls_crossPt w) with hkS
  -- the pointwise majorant
  have hKk : ∀ y w, ‖weightedKernel L (crossBlockInd L u j) (crossBlockInd L u k)
      (freeKernel L z) y w‖ ≤ (C₀ * η ^ (-(1 / 2 : ℝ))) * kS y w := by
    intro y w
    have e : (η * crossWeight L y w) ^ (-(1 / 2 : ℝ)) = η ^ (-(1 / 2 : ℝ)) *
        ((1 + (cyclicDist (y.1 + y.2) (w.1 + w.2) : ℝ)) ^ (-(1 / 2 : ℝ)) *
          (1 + (cyclicDist (y.1 - y.2) (w.1 - w.2) : ℝ)) ^ (-(1 / 2 : ℝ))) := by
      rw [crossWeight, Real.mul_rpow hz.le (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    have hFe := hF y w
    rw [e] at hFe
    have hind0 : ∀ (i : ℕ) (x : Site L), 0 ≤ crossBlockInd L u i x := fun i x => by
      unfold crossBlockInd; split_ifs <;> norm_num
    have hkSe : kS y w = crossBlockInd L u j y * crossBlockInd L u k w *
        ((1 + (cyclicDist (y.1 + y.2) (w.1 + w.2) : ℝ)) ^ (-(1 / 2 : ℝ)) *
          (1 + (cyclicDist (y.1 - y.2) (w.1 - w.2) : ℝ)) ^ (-(1 / 2 : ℝ))) := rfl
    rw [hkSe]
    simp only [weightedKernel, Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hind0 _ _)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFe (hind0 j y))
      (hind0 k w)).trans_eq ?_
    ring
  -- the counting bound through the push-forward to the crossing coordinates
  have hbd : ∀ F : Site L → ℝ, (∀ y, 0 ≤ F y) →
      ∑ y, (∑ w, kS y w * F w) ^ (4 : ℝ) ≤
        (2 * P ^ ((4 : ℝ) / (4 / 3)) * X ^ (4 : ℝ)) *
          (∑ y, F y ^ (4 / 3 : ℝ)) ^ ((4 : ℝ) / (4 / 3)) := by
    intro F hF0
    set G : ZMod L × ZMod L → ℝ := fun v =>
      ∑ y ∈ Finset.univ.filter (fun y : Site L => hls_crossPt y = v), F y with hG
    have hG0 : ∀ v, 0 ≤ G v := fun v => Finset.sum_nonneg fun y _ => hF0 y
    set TG : ZMod L × ZMod L → ℝ := fun v => ∑ v', kt v v' * G v' with hTG
    have hTG0 : ∀ v, 0 ≤ TG v := fun v => Finset.sum_nonneg fun v' _ =>
      mul_nonneg (hkt0 v v') (hG0 v')
    have hpt : ∀ y : Site L, ∑ w, kS y w * F w = TG (hls_crossPt y) := fun y =>
      hls_sum_cross_push (kt (hls_crossPt y)) F
    simp only [hpt]
    have hW0 : 0 ≤ ∑ y, F y ^ (4 / 3 : ℝ) :=
      Finset.sum_nonneg fun y _ => Real.rpow_nonneg (hF0 y) _
    calc _ ≤ 2 * ∑ v, TG v ^ (4 : ℝ) :=
          hls_sum_cross_le (fun v => TG v ^ (4 : ℝ)) (fun v => Real.rpow_nonneg (hTG0 v) _)
      _ ≤ 2 * (X ^ (4 : ℝ) * (∑ v, G v ^ (4 / 3 : ℝ)) ^ ((4 : ℝ) / (4 / 3))) :=
          mul_le_mul_of_nonneg_left (hpairs L c₁ c₂ j k G hG0) (by norm_num)
      _ ≤ 2 * (X ^ (4 : ℝ) * (P * ∑ y, F y ^ (4 / 3 : ℝ)) ^ ((4 : ℝ) / (4 / 3))) := by
          gcongr
          · exact Finset.sum_nonneg fun v _ => Real.rpow_nonneg (hG0 v) _
          · exact hls_sum_push_rpow_le F hF0 (by norm_num)
      _ = _ := by
          rw [Real.mul_rpow hP0 hW0]
          ring
  have h := hls_muBounded_of_count (p := 4 / 3) (q := 4) (by norm_num) (by norm_num) hz
    (by positivity : 0 ≤ C₀ * η ^ (-(1 / 2 : ℝ))) (by positivity) _ kS
    (fun y w => hkt0 _ _) hKk hbd
  refine hls_muBounded_mono hz.le h ?_
  -- the constant: `η^{−1/2}·η^{1/2} = 1` and `D^{1/4} = E·X`
  have e1 : C₀ * η ^ (-(1 / 2 : ℝ)) * η ^ (1 + 1 / (4 : ℝ) - 1 / (4 / 3)) = C₀ := by
    rw [mul_assoc, ← Real.rpow_add hz, show -(1 / 2 : ℝ) + (1 + 1 / 4 - 1 / (4 / 3)) = 0 by
      norm_num, Real.rpow_zero, mul_one]
  have e2 : (2 * P ^ ((4 : ℝ) / (4 / 3)) * X ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) = E * X := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hX0 _), ← Real.rpow_mul hX0,
      show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]
  have e3 : ((M : ℕ) : ℝ) = |(j : ℝ) - k| := by
    rw [hM, Nat.cast_natAbs, Int.cast_abs, hm]
    push_cast
    rfl
  have e4 : ρ ^ M = (2 : ℝ) ^ (-(|(j : ℝ) - k| / 4)) := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), e3]
    congr 1
    ring
  rw [e1, e2, hX, e3, e4]
  have h2 : 0 ≤ (1 + |(j : ℝ) - k|) * (2 : ℝ) ^ (-(|(j : ℝ) - k| / 4)) := by positivity
  nlinarith [mul_nonneg (mul_nonneg hC₀.le hE0) hB]

end Anderson2D.Free
