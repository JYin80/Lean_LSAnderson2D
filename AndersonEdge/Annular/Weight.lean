module

public import AndersonEdge.Form.Grid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Weights on the frequencies of a square

The counting property of the weights of §21.2 [sub:propagate-2], the sums (21.3) [eq:W27] that
follow from it, and the weighted norm of §21.2.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Annular

open Anderson2D.Fourier (phase)

variable {N : ℕ} [NeZero N]

/-- The counting property of the weights of §21.2 [sub:propagate-2] on a square of scaled side `R`:
the least value is of order `1/R` at least, and at most `A R² min(s, s²)` modes have weight at most
`s`. -/
structure CountWeight (A R : ℝ) (w : Site N → ℝ) : Prop where
  /-- The lower bound of the weight. -/
  lower : ∀ k, (A * R)⁻¹ ≤ w k
  /-- The number of modes below a level. -/
  count : ∀ s : ℝ, 0 < s →
    ((Finset.univ.filter fun k => w k ≤ s).card : ℝ) ≤ A * R ^ 2 * min s (s ^ 2)

/-- The periodic weight `w = 1 + ρ` of §21.3 [sub:propagate-3], `ρ` the symbol of `L` on the square
of scaled side `R`. -/
def perW (R : ℝ) (k : Site N) : ℝ := 1 + gridSymbol k / R ^ 2

/-- The squared norm `‖f‖_X² = Σ_k w(k) |f̂(k)|²` of §21.2 [sub:propagate-2], in the basis
`R⁻¹ e^{ik·x}`. -/
def wForm (R : ℝ) (w : Site N → ℝ) (f : Site N → ℂ) : ℝ :=
  R ^ 2 * ∑ k, w k * ‖gridHat f k‖ ^ 2

/-- The multiplication form of `B` is at most `a` from the space of weight `w` to its dual, with
mass `h²` per site (§21.3 [sub:propagate-3]). -/
def FormLe (h : ℝ) (w : Site N → ℝ) (B : Site N → ℝ) (a : ℝ) : Prop :=
  ∀ f g : Site N → ℂ, ‖(h : ℂ) ^ 2 * ∑ x, star (f x) * ((B x : ℝ) : ℂ) * g x‖ ≤
    a * (Real.sqrt (wForm (h * N) w f) * Real.sqrt (wForm (h * N) w g))

omit [NeZero N] in
/-- The periodic weight is at least one. -/
private lemma weight_one_le_perW (R : ℝ) (k : Site N) : 1 ≤ perW R k := by
  unfold perW
  have h0 : 0 ≤ gridSymbol k := by
    unfold gridSymbol
    positivity
  have h1 : 0 ≤ gridSymbol k / R ^ 2 := by positivity
  linarith

/-- The counting property of the periodic weight with `A = 9/4` (§21.3 [sub:propagate-3]). -/
private lemma weight_periodic_count {R : ℝ} (hR : 1 ≤ R) :
    CountWeight (9 / 4) R (perW R : Site N → ℝ) := by
  have hR0 : 0 < R := by linarith
  refine ⟨fun k => (inv_le_one_of_one_le₀ (by linarith)).trans (weight_one_le_perW R k),
    fun s hs => ?_⟩
  rcases lt_or_ge s 1 with h1 | h1
  · have : (Finset.univ.filter fun k : Site N => perW R k ≤ s) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ =>
        not_le.mpr (h1.trans_le (weight_one_le_perW R k))
    rw [this]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  set J : ℕ := ⌊R * Real.sqrt s / 4⌋₊ with hJ
  have hs1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr h1
  have hRs : 1 ≤ R * Real.sqrt s := one_le_mul_of_one_le_of_one_le hR hs1
  have hsub : (Finset.univ.filter fun k : Site N => perW R k ≤ s) ⊆
      Finset.univ.filter fun k : Site N => (k.1.valMinAbs, k.2.valMinAbs) ∈
        Finset.Icc (-(J : ℤ)) J ×ˢ Finset.Icc (-(J : ℤ)) J := by
    intro k hk
    have hk := (Finset.mem_filter.mp hk).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hb := (gridSymbol_bounds k).1
    have h2 : gridSymbol k ≤ s * R ^ 2 := by
      have : gridSymbol k / R ^ 2 ≤ s := by
        unfold perW at hk
        linarith
      rwa [div_le_iff₀ (by positivity)] at this
    have hcoord : ∀ z : ℤ, 16 * (z : ℝ) ^ 2 ≤ s * R ^ 2 → z ∈ Finset.Icc (-(J : ℤ)) J := by
      intro z hz
      have h3 : |(z : ℝ)| ≤ R * Real.sqrt s / 4 := by
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        rw [div_pow, mul_pow, Real.sq_sqrt hs.le]
        nlinarith
      have h4 : z.natAbs ≤ J := Nat.le_floor (by rwa [Nat.cast_natAbs, Int.cast_abs])
      rw [Finset.mem_Icc]
      omega
    unfold freqSq at hb
    exact Finset.mem_product.mpr ⟨hcoord _ (by nlinarith [sq_nonneg (k.2.valMinAbs : ℝ)]),
      hcoord _ (by nlinarith [sq_nonneg (k.1.valMinAbs : ℝ)])⟩
  have hcard : (Finset.univ.filter fun k : Site N => perW R k ≤ s).card ≤ (2 * J + 1) ^ 2 := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_le_card_of_injOn
      (fun k : Site N => (k.1.valMinAbs, k.2.valMinAbs))
      (fun k hk => (Finset.mem_filter.mp hk).2) ?_).trans (le_of_eq ?_))
    · intro a _ b _ h
      rw [Prod.mk.injEq] at h
      exact Prod.ext (ZMod.injective_valMinAbs h.1) (ZMod.injective_valMinAbs h.2)
    · have h : (Finset.Icc (-(J : ℤ)) J).card = 2 * J + 1 := by
        rw [Int.card_Icc]
        omega
      rw [Finset.card_product, h, sq]
  have hJ' : (J : ℝ) ≤ R * Real.sqrt s / 4 := Nat.floor_le (by positivity)
  have hmin : min s (s ^ 2) = s := min_eq_left (by nlinarith)
  rw [hmin]
  calc ((Finset.univ.filter fun k : Site N => perW R k ≤ s).card : ℝ)
      ≤ (2 * J + 1) ^ 2 := by exact_mod_cast hcard
    _ ≤ (3 / 2 * (R * Real.sqrt s)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        linarith
    _ = 9 / 4 * R ^ 2 * s := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hs.le]
        ring

/-- The periodic weight has the counting property, on every square of scaled side at least one
(§21.3 [sub:propagate-3]). -/
theorem countWeight_periodic : ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ) [NeZero N] (R : ℝ), 1 ≤ R →
    CountWeight A R (perW R : Site N → ℝ) :=
  ⟨9 / 4, by norm_num, fun _ _ _ hR => weight_periodic_count hR⟩

/-! ### Sums over dyadic shells -/

/-- A weight with the counting property is positive. -/
private lemma weight_pos {A R : ℝ} (hA : 0 < A) (hR : 1 ≤ R) {w : Site N → ℝ}
    (h : CountWeight A R w) (k : Site N) : 0 < w k :=
  lt_of_lt_of_le (inv_pos.mpr (mul_pos hA (lt_of_lt_of_le one_pos hR))) (h.lower k)

/-- A sum over modes split into the shells `b ^ n ≤ x k < b ^ (n + 1)`, `n < M`: on the shell `n`
the weight is at most `s n` and the term at most `c n`. -/
private lemma weight_shells {A R : ℝ} {w : Site N → ℝ} (h : CountWeight A R w) {b : ℝ}
    (hb : 1 < b) (S : Finset (Site N)) (f x : Site N → ℝ) (hx : ∀ k ∈ S, 1 ≤ x k) (s c : ℕ → ℝ)
    (hs : ∀ n, 0 < s n) (hc : ∀ n, 0 ≤ c n)
    (hshell : ∀ k ∈ S, ∀ n : ℕ, b ^ n ≤ x k → x k < b ^ (n + 1) → w k ≤ s n ∧ f k ≤ c n)
    (M : ℕ) (hM : ∀ k ∈ S, ∀ n : ℕ, b ^ n ≤ x k → n < M) :
    ∑ k ∈ S, f k ≤ ∑ n ∈ Finset.range M, A * R ^ 2 * min (s n) (s n ^ 2) * c n := by
  have hex : ∀ k, ∃ n : ℕ, k ∈ S → b ^ n ≤ x k ∧ x k < b ^ (n + 1) := by
    intro k
    by_cases hk : k ∈ S
    · obtain ⟨n, hn⟩ := exists_nat_pow_near (hx k hk) hb
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose lvl hlvl using hex
  have hmaps : ∀ k ∈ S, lvl k ∈ Finset.range M := fun k hk =>
    Finset.mem_range.mpr (hM k hk _ (hlvl k hk).1)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun n _ => ?_
  have hmem : ∀ k ∈ S.filter (fun k => lvl k = n), w k ≤ s n ∧ f k ≤ c n := by
    intro k hk
    obtain ⟨hkS, rfl⟩ := Finset.mem_filter.mp hk
    exact hshell k hkS _ (hlvl k hkS).1 (hlvl k hkS).2
  have hcard : ((S.filter fun k => lvl k = n).card : ℝ) ≤ A * R ^ 2 * min (s n) (s n ^ 2) := by
    refine le_trans ?_ (h.count (s n) (hs n))
    exact_mod_cast Finset.card_le_card fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem k hk).1⟩
  refine (Finset.sum_le_card_nsmul _ _ _ fun k hk => (hmem k hk).2).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (hc n)

/-- Finitely many values occupy finitely many shells. -/
private lemma weight_levels {b : ℝ} (hb : 1 < b) (x : Site N → ℝ) :
    ∃ M : ℕ, ∀ k, ∀ n : ℕ, b ^ n ≤ x k → n < M := by
  have hex : ∀ k, ∃ m : ℕ, x k < b ^ m := fun k => pow_unbounded_of_one_lt (x k) hb
  choose m hm using hex
  refine ⟨Finset.univ.sup m, fun k n hn => ?_⟩
  exact lt_of_lt_of_le ((pow_lt_pow_iff_right₀ hb).mp (hn.trans_lt (hm k)))
    (Finset.le_sup (Finset.mem_univ k))

/-- The shell sum when the shell `n` costs at most `K (1/2)ⁿ`. -/
private lemma weight_series {A R : ℝ} {w : Site N → ℝ} (h : CountWeight A R w) {b : ℝ}
    (hb : 1 < b) (S : Finset (Site N)) (f x : Site N → ℝ) (hx : ∀ k ∈ S, 1 ≤ x k) (s c : ℕ → ℝ)
    (hs : ∀ n, 0 < s n) (hc : ∀ n, 0 ≤ c n)
    (hshell : ∀ k ∈ S, ∀ n : ℕ, b ^ n ≤ x k → x k < b ^ (n + 1) → w k ≤ s n ∧ f k ≤ c n)
    {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ n, A * R ^ 2 * min (s n) (s n ^ 2) * c n ≤ K * (1 / 2) ^ n) :
    ∑ k ∈ S, f k ≤ 2 * K := by
  obtain ⟨M, hM⟩ := weight_levels hb x
  refine (weight_shells h hb S f x hx s c hs hc hshell M fun k _ => hM k).trans ?_
  refine (Finset.sum_le_sum fun n _ => hT n).trans ?_
  rw [← Finset.mul_sum, mul_comm 2 K]
  exact mul_le_mul_of_nonneg_left (sum_geometric_two_le M) hK

/-! ### The sums (21.3) -/

/-- (21.3) [eq:W27], first bound, through any level `t ≥ 1`. -/
theorem sum_inv_le {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (R : ℝ)
    (w : Site N → ℝ), 1 ≤ R → CountWeight A R w → ∀ t : ℝ, 1 ≤ t →
      ∑ k with w k ≤ t, (w k)⁻¹ ≤ C * R ^ 2 * (1 + Real.log t) := by
  refine ⟨6 * A, by positivity, fun N _ R w hR h t ht => ?_⟩
  have hw : ∀ k, 0 < w k := weight_pos hA hR h
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK : 0 ≤ 2 * (A * R ^ 2) := by positivity
  set S := Finset.univ.filter fun k => w k ≤ t with hS
  rw [← Finset.sum_filter_add_sum_filter_not S (fun k => w k ≤ 1)]
  have low : ∑ k ∈ S with w k ≤ 1, (w k)⁻¹ ≤ 2 * (2 * (A * R ^ 2)) := by
    refine weight_series h one_lt_two _ (fun k => (w k)⁻¹) (fun k => (w k)⁻¹)
      (fun k hk => (one_le_inv₀ (hw k)).mpr (Finset.mem_filter.mp hk).2)
      (fun n => (1 / 2) ^ n) (fun n => 2 ^ (n + 1)) (fun n => by positivity)
      (fun n => by positivity) (fun k _ n h1 h2 => ⟨?_, h2.le⟩) hK (fun n => ?_)
    · rw [one_div, inv_pow]
      exact (le_inv_comm₀ (pow_pos two_pos n) (hw k)).mp h1
    · calc A * R ^ 2 * min ((1 / 2) ^ n) (((1 / 2) ^ n) ^ 2) * 2 ^ (n + 1)
          ≤ A * R ^ 2 * ((1 / 2) ^ n) ^ 2 * 2 ^ (n + 1) := by
            gcongr
            exact min_le_right _ _
        _ = 2 * (A * R ^ 2) * (1 / 2) ^ n := by
            rw [pow_succ, one_div, inv_pow]
            field_simp
            ring
  have high : ∑ k ∈ S with ¬ w k ≤ 1, (w k)⁻¹ ≤
      2 * (A * R ^ 2) * (Real.log t / Real.log 2 + 1) := by
    refine (weight_shells h one_lt_two _ (fun k => (w k)⁻¹) w
      (fun k hk => (not_le.mp (Finset.mem_filter.mp hk).2).le)
      (fun n => 2 ^ (n + 1)) (fun n => (1 / 2) ^ n) (fun n => by positivity)
      (fun n => by positivity) (fun k _ n h1 h2 => ⟨h2.le, ?_⟩)
      (⌊Real.log t / Real.log 2⌋₊ + 1) (fun k hk n hn => ?_)).trans ?_
    · rw [one_div, inv_pow]
      exact inv_anti₀ (pow_pos two_pos n) h1
    · have hkt : w k ≤ t := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
      have h3 : (n : ℝ) * Real.log 2 ≤ Real.log t := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (hn.trans hkt)
      exact Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hlog2).mpr h3))
    · have hterm : ∀ n ∈ Finset.range (⌊Real.log t / Real.log 2⌋₊ + 1),
          A * R ^ 2 * min (2 ^ (n + 1)) ((2 ^ (n + 1)) ^ 2) * (1 / 2) ^ n ≤ 2 * (A * R ^ 2) := by
        intro n _
        calc A * R ^ 2 * min (2 ^ (n + 1)) ((2 ^ (n + 1)) ^ 2) * (1 / 2) ^ n
            ≤ A * R ^ 2 * 2 ^ (n + 1) * (1 / 2) ^ n := by
              gcongr
              exact min_le_left _ _
          _ = 2 * (A * R ^ 2) := by
              rw [pow_succ, one_div, inv_pow]
              field_simp
              ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hK
      have h4 := Nat.floor_le (div_nonneg hlog hlog2.le)
      push_cast
      linarith
  have hlogs : Real.log t / Real.log 2 ≤ 3 * Real.log t := by
    have h3 : 1 - (2 : ℝ)⁻¹ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos two_pos
    rw [div_le_iff₀ hlog2]
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left (add_le_add_left hlogs 1) hK
  linarith

/-- The norm `‖1/w‖_{3/2}` with mass `R⁻²` per frequency is bounded, before (21.7)
[eq:wickglobal]. -/
theorem sum_threeHalves_le {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (R : ℝ)
    (w : Site N → ℝ), 1 ≤ R → CountWeight A R w →
      ∑ k, w k ^ (-(3 / 2) : ℝ) ≤ C * R ^ 2 := by
  refine ⟨24 * A, by positivity, fun N _ R w hR h => ?_⟩
  have hw : ∀ k, 0 < w k := weight_pos hA hR h
  have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h4n : ∀ n : ℕ, ((4 : ℝ) ^ n) ^ (3 / 2 : ℝ) = 8 ^ n := fun n => by
    rw [← Real.rpow_pow_comm (by norm_num), h4]
  have hf : ∀ k, w k ^ (-(3 / 2) : ℝ) = (w k)⁻¹ ^ (3 / 2 : ℝ) := fun k => by
    rw [Real.rpow_neg (hw k).le, Real.inv_rpow (hw k).le]
  have h14 : (1 : ℝ) < 4 := by norm_num
  have low : ∑ k with w k ≤ 1, w k ^ (-(3 / 2) : ℝ) ≤ 2 * (8 * (A * R ^ 2)) := by
    refine weight_series h h14 _ (fun k => w k ^ (-(3 / 2) : ℝ)) (fun k => (w k)⁻¹)
      (fun k hk => (one_le_inv₀ (hw k)).mpr (Finset.mem_filter.mp hk).2)
      (fun n => (1 / 4) ^ n) (fun n => 8 ^ (n + 1)) (fun n => by positivity)
      (fun n => by positivity) (fun k _ n h1 h2 => ⟨?_, ?_⟩) (by positivity) (fun n => ?_)
    · rw [one_div, inv_pow]
      exact (le_inv_comm₀ (pow_pos (by norm_num) n) (hw k)).mp h1
    · rw [hf, ← h4n]
      exact Real.rpow_le_rpow (inv_nonneg.mpr (hw k).le) h2.le (by norm_num)
    · calc A * R ^ 2 * min ((1 / 4) ^ n) (((1 / 4) ^ n) ^ 2) * 8 ^ (n + 1)
          ≤ A * R ^ 2 * ((1 / 4) ^ n) ^ 2 * 8 ^ (n + 1) := by
            gcongr
            exact min_le_right _ _
        _ = 8 * (A * R ^ 2) * (1 / 2) ^ n := by
            have e : ((1 / 4 : ℝ) ^ n) ^ 2 * 8 ^ n = (1 / 2) ^ n := by
              rw [← pow_mul, mul_comm n, pow_mul, ← mul_pow]
              norm_num
            rw [pow_succ, ← e]
            ring
  have high : ∑ k with ¬ w k ≤ 1, w k ^ (-(3 / 2) : ℝ) ≤ 2 * (4 * (A * R ^ 2)) := by
    refine weight_series h h14 _ (fun k => w k ^ (-(3 / 2) : ℝ)) w
      (fun k hk => (not_le.mp (Finset.mem_filter.mp hk).2).le)
      (fun n => 4 ^ (n + 1)) (fun n => (1 / 8) ^ n) (fun n => by positivity)
      (fun n => by positivity) (fun k _ n h1 h2 => ⟨h2.le, ?_⟩) (by positivity) (fun n => ?_)
    · rw [hf, one_div, inv_pow, ← h4n, ← Real.inv_rpow (by positivity)]
      exact Real.rpow_le_rpow (inv_nonneg.mpr (hw k).le)
        (inv_anti₀ (pow_pos (by norm_num) n) h1) (by norm_num)
    · calc A * R ^ 2 * min (4 ^ (n + 1)) ((4 ^ (n + 1)) ^ 2) * (1 / 8) ^ n
          ≤ A * R ^ 2 * 4 ^ (n + 1) * (1 / 8) ^ n := by
            gcongr
            exact min_le_left _ _
        _ = 4 * (A * R ^ 2) * (1 / 2) ^ n := by
            have e : (4 : ℝ) ^ n * (1 / 8) ^ n = (1 / 2) ^ n := by
              rw [← mul_pow]
              norm_num
            rw [pow_succ, ← e]
            ring
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => w k ≤ 1)]
  linarith

/-- (21.3) [eq:W27], second bound, for every power `q ≥ 3`; and the bound `O(R²)` of
§45.2 [sub:packet-2] for a weight at least one. -/
theorem sum_pow_le {A : ℝ} (hA : 0 < A) (q : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (R : ℝ)
    (w : Site N → ℝ), 1 ≤ R → CountWeight A R w →
      (3 ≤ q → ∑ k, (w k ^ q)⁻¹ ≤ C * R ^ q) ∧
      (2 ≤ q → (∀ k, 1 ≤ w k) → ∑ k, (w k ^ q)⁻¹ ≤ C * R ^ 2) := by
  refine ⟨8 * A ^ (q - 1) + 4 * A, by positivity, fun N _ R w hR h => ⟨fun hq => ?_,
    fun hq hw1 => ?_⟩⟩
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 3 := ⟨q - 3, by omega⟩
    have hw : ∀ k, 0 < w k := weight_pos hA hR h
    have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
    have hAR : 0 < A * R := mul_pos hA hR0
    have key : ∑ k, (w k ^ (p + 3))⁻¹ ≤ 2 * (4 * A ^ (p + 2) * R ^ (p + 3)) := by
      refine weight_series h one_lt_two _ (fun k => (w k ^ (p + 3))⁻¹) (fun k => A * R * w k)
        (fun k _ => ?_) (fun n => 2 ^ (n + 1) / (A * R)) (fun n => (A * R / 2 ^ n) ^ (p + 3))
        (fun n => by positivity) (fun n => by positivity) (fun k _ n h1 h2 => ⟨?_, ?_⟩)
        (by positivity) (fun n => ?_)
      · exact (inv_le_iff_one_le_mul₀' hAR).mp (h.lower k)
      · rw [le_div_iff₀ hAR, mul_comm]
        exact h2.le
      · have h3 : 2 ^ n / (A * R) ≤ w k := by
          rw [div_le_iff₀ hAR, mul_comm (w k)]
          exact h1
        have h6 := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h3 (p + 3))
        rwa [← inv_pow (2 ^ n / (A * R)), inv_div] at h6
      · calc A * R ^ 2 * min (2 ^ (n + 1) / (A * R)) ((2 ^ (n + 1) / (A * R)) ^ 2) *
              (A * R / 2 ^ n) ^ (p + 3)
            ≤ A * R ^ 2 * (2 ^ (n + 1) / (A * R)) ^ 2 * (A * R / 2 ^ n) ^ (p + 3) := by
              gcongr
              exact min_le_right _ _
          _ = 4 * A ^ (p + 2) * R ^ (p + 3) * ((1 / 2) ^ n * ((1 / 2) ^ n) ^ p) := by
              have ht : (2 : ℝ) ^ n ≠ 0 := by positivity
              have hA' : A ≠ 0 := hA.ne'
              have hR' : R ≠ 0 := hR0.ne'
              rw [pow_succ (2 : ℝ) n, one_div, inv_pow]
              generalize (2 : ℝ) ^ n = t at ht ⊢
              rw [pow_add (A * R / t), div_pow (A * R) t p, mul_pow A R p, inv_pow]
              field_simp
              ring
          _ ≤ 4 * A ^ (p + 2) * R ^ (p + 3) * (1 / 2) ^ n := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_of_le_one_right (by positivity)
                (pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
    have e : p + 3 - 1 = p + 2 := by omega
    have h7 : 0 ≤ A * R ^ (p + 3) := by positivity
    rw [e]
    linarith
  · have hsum : ∑ k, (w k ^ q)⁻¹ ≤ 2 * (2 * (A * R ^ 2)) := by
      refine weight_series h one_lt_two _ (fun k => (w k ^ q)⁻¹) w (fun k _ => hw1 k)
        (fun n => 2 ^ (n + 1)) (fun n => (1 / 4) ^ n) (fun n => by positivity)
        (fun n => by positivity) (fun k _ n h1 h2 => ⟨h2.le, ?_⟩) (by positivity) (fun n => ?_)
      · have h3 : (4 : ℝ) ^ n ≤ w k ^ q := by
          have h4 : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
          rw [← h4]
          exact (pow_le_pow_left₀ (by positivity) h1 2).trans (pow_le_pow_right₀ (hw1 k) hq)
        rw [one_div, inv_pow]
        exact inv_anti₀ (by positivity) h3
      · calc A * R ^ 2 * min (2 ^ (n + 1)) ((2 ^ (n + 1)) ^ 2) * (1 / 4) ^ n
            ≤ A * R ^ 2 * 2 ^ (n + 1) * (1 / 4) ^ n := by
              gcongr
              exact min_le_left _ _
          _ = 2 * (A * R ^ 2) * (1 / 2) ^ n := by
              have e : (2 : ℝ) ^ n * (1 / 4) ^ n = (1 / 2) ^ n := by
                rw [← mul_pow]
                norm_num
              rw [pow_succ, ← e]
              ring
    have h7 : 0 ≤ 8 * A ^ (q - 1) * R ^ 2 := by positivity
    linarith

/-! ### The weighted norm -/

/-- For the periodic weight the norm is the discrete `H¹` norm (§21.2 [sub:propagate-2]). -/
theorem wForm_periodic {h : ℝ} (hh : 0 < h) (f : Site N → ℂ) :
    wForm (h * N) (perW (h * N)) f = h ^ 2 * (∑ x, ‖f x‖ ^ 2) + gridEnergy f := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have e : ∀ k : Site N, perW (h * N) k * ‖gridHat f k‖ ^ 2 =
      ‖gridHat f k‖ ^ 2 + ((h * N) ^ 2)⁻¹ * (gridSymbol k * ‖gridHat f k‖ ^ 2) := fun k => by
    unfold perW
    field_simp
  rw [wForm, Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, ← Finset.mul_sum,
    gridHat_parseval, gridSymbol_energy, gridMass]
  field_simp

/-- Parseval for a pairing on the grid. -/
private lemma weight_pairing (f g : Site N → ℂ) :
    ∑ x, star (f x) * g x = (N : ℂ) ^ 2 * ∑ k, star (gridHat f k) * gridHat g k := by
  have hN : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hf : ∀ k, (N : ℂ) ^ 2 * star (gridHat f k) = ∑ x, star (f x) * phase N k x := by
    intro k
    rw [gridHat, star_mul', star_inv₀, star_pow, star_natCast, mul_inv_cancel_left₀ hN, star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_mul', star_star, mul_comm]
  calc ∑ x, star (f x) * g x = ∑ x, ∑ k, gridHat g k * (star (f x) * phase N k x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← gridHat_inversion g x, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k, gridHat g k * ((N : ℂ) ^ 2 * star (gridHat f k)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [hf, Finset.mul_sum]
    _ = (N : ℂ) ^ 2 * ∑ k, star (gridHat f k) * gridHat g k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

/-- The space of weight `1/w` is the dual (§21.2 [sub:propagate-2]). -/
theorem wForm_duality {h : ℝ} (hh : 0 < h) {w : Site N → ℝ} (hw : ∀ k, 0 < w k)
    (f g : Site N → ℂ) : ‖(h : ℂ) ^ 2 * ∑ x, star (f x) * g x‖ ≤
      Real.sqrt (wForm (h * N) w f) * Real.sqrt (wForm (h * N) (fun k => (w k)⁻¹) g) := by
  have e : (h : ℂ) ^ 2 * ∑ x, star (f x) * g x =
      ((h * N : ℝ) : ℂ) ^ 2 * ∑ k, star (gridHat f k) * gridHat g k := by
    rw [weight_pairing]
    push_cast
    ring
  rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsum : ‖∑ k, star (gridHat f k) * gridHat g k‖ ≤
      ∑ k, (Real.sqrt (w k) * ‖gridHat f k‖) * (‖gridHat g k‖ / Real.sqrt (w k)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
    have h0 : Real.sqrt (w k) ≠ 0 := (Real.sqrt_pos.mpr (hw k)).ne'
    rw [norm_mul, norm_star]
    field_simp
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun k => Real.sqrt (w k) * ‖gridHat f k‖) (fun k => ‖gridHat g k‖ / Real.sqrt (w k))
  have e1 : ∀ k, (Real.sqrt (w k) * ‖gridHat f k‖) ^ 2 = w k * ‖gridHat f k‖ ^ 2 := fun k => by
    rw [mul_pow, Real.sq_sqrt (hw k).le]
  have e2 : ∀ k, (‖gridHat g k‖ / Real.sqrt (w k)) ^ 2 = (w k)⁻¹ * ‖gridHat g k‖ ^ 2 := fun k => by
    rw [div_pow, Real.sq_sqrt (hw k).le, div_eq_inv_mul]
  simp only [e1, e2] at hcs
  have hR : 0 ≤ h * N := mul_nonneg hh.le (Nat.cast_nonneg N)
  unfold wForm
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR]
  refine (mul_le_mul_of_nonneg_left (hsum.trans hcs) (sq_nonneg _)).trans (le_of_eq ?_)
  ring

end AndersonEdge.Annular
