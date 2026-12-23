module

public import Anderson2D.Free.Kernel
public import Mathlib.Analysis.SumIntegralComparisons

/-!
# Moments of the free kernel and the low set

The set `Ω_u(T) = {ρ_u ≤ T}` and its size, and the moment bounds (12.4) on the torus (master form)
and at the free root of Lemma 2.
-/

@[expose] public section

open scoped Real
open Filter Topology MeasureTheory
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Free

/-! ### Counting sites with a given weight -/

/-- In `ℤ/L` the equation `a + a = c` has at most two solutions. -/
private lemma moments_card_double (L : ℕ) [NeZero L] (c : ZMod L) :
    (Finset.univ.filter fun a : ZMod L => a + a = c).card ≤ 2 := by
  rcases (Finset.univ.filter fun a : ZMod L => a + a = c).eq_empty_or_nonempty with h | ⟨a₀, ha₀⟩
  · simp [h]
  have h0 : a₀ + a₀ = c := (Finset.mem_filter.1 ha₀).2
  refine (Finset.card_le_card (t := {a₀, a₀ + ((L / 2 : ℕ) : ZMod L)}) fun a ha => ?_).trans
    Finset.card_le_two
  have h1 : a + a = c := (Finset.mem_filter.1 ha).2
  have h2 : -(a - a₀) = a - a₀ := by
    rw [neg_eq_iff_add_eq_zero]
    linear_combination h1 - h0
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases (ZMod.neg_eq_self_iff _).1 h2 with h3 | h3
  · exact Or.inl (sub_eq_zero.1 h3)
  · refine Or.inr ?_
    have h4 : (a - a₀).val = L / 2 := by omega
    rw [← h4, ZMod.natCast_zmod_val]
    ring

/-- At most two sites have given values of `j(x−u)` and `n(x−u)`. -/
private lemma moments_card_line (L : ℕ) [NeZero L] (u : Site L) (s t : ZMod L) :
    (Finset.univ.filter fun x : Site L =>
      (x.1 + x.2) - (u.1 + u.2) = s ∧ (x.1 - x.2) - (u.1 - u.2) = t).card ≤ 2 := by
  refine le_trans (Finset.card_le_card_of_injOn Prod.fst (t := Finset.univ.filter
    fun a : ZMod L => a + a = s + t + (u.1 + u.1)) (fun x hx => ?_) (fun x hx y hy h => ?_))
    (moments_card_double L _)
  · have h := (Finset.mem_filter.1 hx).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    linear_combination h.1 + h.2
  · have hx' := (Finset.mem_filter.1 hx).2
    have hy' := (Finset.mem_filter.1 hy).2
    refine Prod.ext h ?_
    linear_combination hx'.1 - hy'.1 - h

/-- A difference at cyclic distance `k` from zero is `k` or `−k`. -/
private lemma moments_cyclicDist_cases {L : ℕ} [NeZero L] (a b : ZMod L) (k : ℕ)
    (h : cyclicDist a b = k) : a - b = (k : ZMod L) ∨ a - b = -(k : ZMod L) := by
  unfold cyclicDist at h
  rcases min_choice (a - b).val (b - a).val with h' | h'
  · left
    rw [← h, h', ZMod.natCast_zmod_val]
  · right
    rw [← h, h', ZMod.natCast_zmod_val, neg_sub]

/-- A sum over sites of a nonnegative function of `⟨j⟩⟨n⟩` is at most eight times its sum over
the pairs of values `(a, b)` of `(⟨j⟩, ⟨n⟩)`. -/
private lemma moments_sum_sites_le (L : ℕ) [NeZero L] (u : Site L) (g : ℝ → ℝ)
    (hg : ∀ s, 0 ≤ g s) :
    ∑ x : Site L, g (crossWeight L x u) ≤
      8 * ∑ a ∈ Finset.Icc 1 (L + 1), ∑ b ∈ Finset.Icc 1 (L + 1), g ((a : ℝ) * b) := by
  set f : Site L → ℕ × ℕ := fun x =>
    (1 + cyclicDist (x.1 + x.2) (u.1 + u.2), 1 + cyclicDist (x.1 - x.2) (u.1 - u.2)) with hf
  have hw : ∀ x, crossWeight L x u = ((f x).1 : ℝ) * (f x).2 := fun x => by
    simp only [crossWeight, hf, Nat.cast_add, Nat.cast_one]
  have hd : ∀ a b : ZMod L, cyclicDist a b ≤ L := fun a b =>
    (min_le_left _ _).trans (ZMod.val_lt (a - b)).le
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Site L)),
      f x ∈ Finset.Icc 1 (L + 1) ×ˢ Finset.Icc 1 (L + 1) := fun x _ => by
    have h1 := hd (x.1 + x.2) (u.1 + u.2)
    have h2 := hd (x.1 - x.2) (u.1 - u.2)
    simp only [hf, Finset.mem_product, Finset.mem_Icc]
    omega
  rw [← Finset.sum_product', Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun p _ => ?_
  have hfib : (Finset.univ.filter fun x => f x = p).card ≤ 8 := by
    set k : ZMod L := ((p.1 - 1 : ℕ) : ZMod L)
    set l : ZMod L := ((p.2 - 1 : ℕ) : ZMod L)
    have hsub : (Finset.univ.filter fun x => f x = p) ⊆
        (({k, -k} : Finset (ZMod L)) ×ˢ ({l, -l} : Finset (ZMod L))).biUnion fun q =>
          Finset.univ.filter fun x : Site L =>
            (x.1 + x.2) - (u.1 + u.2) = q.1 ∧ (x.1 - x.2) - (u.1 - u.2) = q.2 := by
      intro x hx
      have h := (Finset.mem_filter.1 hx).2
      have h1 : cyclicDist (x.1 + x.2) (u.1 + u.2) = p.1 - 1 := by
        have := congrArg Prod.fst h
        simp only [hf] at this
        omega
      have h2 : cyclicDist (x.1 - x.2) (u.1 - u.2) = p.2 - 1 := by
        have := congrArg Prod.snd h
        simp only [hf] at this
        omega
      rw [Finset.mem_biUnion]
      refine ⟨(x.1 + x.2 - (u.1 + u.2), x.1 - x.2 - (u.1 - u.2)), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨moments_cyclicDist_cases _ _ _ h1, moments_cyclicDist_cases _ _ _ h2⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_biUnion_le_card_mul _ _ 2
      fun q _ => moments_card_line L u q.1 q.2).trans ?_
    have h2 : ∀ c : ZMod L, ({c, -c} : Finset (ZMod L)).card ≤ 2 := fun c => Finset.card_le_two
    rw [Finset.card_product]
    exact Nat.mul_le_mul_right 2 (Nat.mul_le_mul (h2 k) (h2 l))
  calc ∑ x with f x = p, g (crossWeight L x u)
      = ∑ x with f x = p, g ((p.1 : ℝ) * p.2) :=
        Finset.sum_congr rfl fun x hx => by rw [hw, (Finset.mem_filter.1 hx).2]
    _ = ((Finset.univ.filter fun x => f x = p).card : ℝ) * g ((p.1 : ℝ) * p.2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 8 * g ((p.1 : ℝ) * p.2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hfib) (hg _)

/-! ### Sums over the integers -/

/-- An antitone function summed over `m ≤ b ≤ M` is at most its first term plus its integral. -/
private lemma moments_sum_le_integral (f : ℝ → ℝ) (m M : ℕ) (h : m ≤ M)
    (hf : AntitoneOn f (Set.Icc (m : ℝ) M)) :
    ∑ b ∈ Finset.Icc m M, f b ≤ f m + ∫ t in (m : ℝ)..M, f t := by
  have h1 := hf.sum_le_integral_Ico h
  have h2 : m < M + 1 := by omega
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot h2,
    ← Finset.sum_Ico_add' (fun k : ℕ => f k) m M 1]
  exact add_le_add le_rfl h1

/-- `Σ_{x ≤ b ≤ y} 1/b ≤ 1 + log (y/x)`. -/
private lemma moments_sum_inv (N : ℕ) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    ∑ b ∈ (Finset.Icc 1 N).filter (fun b : ℕ => x ≤ b ∧ (b : ℝ) ≤ y), (b : ℝ)⁻¹ ≤
      1 + Real.log (y / x) := by
  have hy : 0 ≤ y := hx.le.trans hxy
  set m := ⌈x⌉₊ with hm
  set M := ⌊y⌋₊ with hM
  have hm1 : 1 ≤ m := Nat.one_le_ceil_iff.2 hx
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  have hsub : (Finset.Icc 1 N).filter (fun b : ℕ => x ≤ b ∧ (b : ℝ) ≤ y) ⊆ Finset.Icc m M := by
    intro b hb
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hb
    exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 h1, Nat.le_floor h2⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => by positivity).trans ?_
  have hlog : 0 ≤ Real.log (y / x) := Real.log_nonneg ((one_le_div hx).2 hxy)
  rcases le_or_gt m M with h | h
  swap
  · rw [Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]
    linarith
  have hMR : (0 : ℝ) < M := by exact_mod_cast lt_of_lt_of_le hm1 h
  have hanti : AntitoneOn (fun t : ℝ => t⁻¹) (Set.Icc (m : ℝ) M) := fun a ha b _ hab =>
    inv_anti₀ (hmR.trans_le ha.1) hab
  refine (moments_sum_le_integral (fun t => t⁻¹) m M h hanti).trans ?_
  rw [integral_inv_of_pos hmR hMR]
  refine add_le_add (inv_le_one_of_one_le₀ (by exact_mod_cast hm1)) ?_
  refine Real.log_le_log (div_pos hMR hmR) ?_
  exact div_le_div₀ hy (Nat.floor_le hy) hx (Nat.le_ceil x)

/-- `Σ_{b ≥ y} b^{−s} ≤ (s/(s−1)) y^{1−s}` for `s > 1` and `y > 0`. -/
private lemma moments_sum_rpow_tail (N : ℕ) (s y : ℝ) (hs : 1 < s) (hy : 0 < y) :
    ∑ b ∈ (Finset.Icc 1 N).filter (fun b : ℕ => y ≤ b), (b : ℝ) ^ (-s) ≤
      s / (s - 1) * y ^ (1 - s) := by
  set m := ⌈y⌉₊ with hm
  have hm1 : 1 ≤ m := Nat.one_le_ceil_iff.2 hy
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  have hs1 : 0 < s - 1 := sub_pos.2 hs
  have hsub : (Finset.Icc 1 N).filter (fun b : ℕ => y ≤ b) ⊆ Finset.Icc m N := by
    intro b hb
    obtain ⟨h0, h1⟩ := Finset.mem_filter.1 hb
    exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 h1, (Finset.mem_Icc.1 h0).2⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => by positivity).trans ?_
  rcases le_or_gt m N with h | h
  swap
  · rw [Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]
    exact mul_nonneg (div_nonneg (by linarith) hs1.le) (Real.rpow_nonneg hy.le _)
  have hNR : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le hm1 h
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-s)) (Set.Icc (m : ℝ) N) := fun a ha b _ hab =>
    Real.rpow_le_rpow_of_nonpos (hmR.trans_le ha.1) hab (by linarith)
  refine (moments_sum_le_integral (fun t => t ^ (-s)) m N h hanti).trans ?_
  have h0 : (0 : ℝ) ∉ Set.uIcc (m : ℝ) N := by
    rw [Set.uIcc_of_le (by exact_mod_cast h)]
    exact fun hc => absurd hc.1 (not_le.2 hmR)
  have hne : -s ≠ -1 := fun hc => by linarith
  rw [integral_rpow (Or.inr ⟨hne, h0⟩)]
  have e : -s + 1 = 1 - s := by ring
  rw [e]
  have h1 : (m : ℝ) ^ (-s) ≤ (m : ℝ) ^ (1 - s) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)
  have h2 : ((N : ℝ) ^ (1 - s) - (m : ℝ) ^ (1 - s)) / (1 - s) ≤ (m : ℝ) ^ (1 - s) / (s - 1) := by
    have e2 : ((N : ℝ) ^ (1 - s) - (m : ℝ) ^ (1 - s)) / (1 - s) =
        ((m : ℝ) ^ (1 - s) - (N : ℝ) ^ (1 - s)) / (s - 1) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [e2]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hNR.le _)) hs1.le
  have h3 : (m : ℝ) ^ (1 - s) ≤ y ^ (1 - s) :=
    Real.rpow_le_rpow_of_nonpos hy (Nat.le_ceil y) (by linarith)
  calc _ ≤ (m : ℝ) ^ (1 - s) + (m : ℝ) ^ (1 - s) / (s - 1) := add_le_add h1 h2
    _ = s / (s - 1) * (m : ℝ) ^ (1 - s) := by
        field_simp
        ring
    _ ≤ s / (s - 1) * y ^ (1 - s) :=
        mul_le_mul_of_nonneg_left h3 (div_nonneg (by linarith) hs1.le)

/-- `Σ_{b ≤ n} b^{−1/2} ≤ 2√n`. -/
private lemma moments_sum_inv_sqrt (n : ℕ) :
    ∑ b ∈ Finset.Icc 1 n, (Real.sqrt b)⁻¹ ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    refine (add_le_add ih le_rfl).trans ?_
    set p : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ) with hp
    set q : ℝ := Real.sqrt (n : ℝ) with hq
    have hp0 : 0 < p := Real.sqrt_pos.2 (by positivity)
    have hp2 : p ^ 2 = q ^ 2 + 1 := by
      rw [hp, hq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Nat.cast_add,
        Nat.cast_one]
    have h : p⁻¹ ≤ 2 * p - 2 * q := by
      rw [inv_eq_one_div, div_le_iff₀ hp0]
      nlinarith [sq_nonneg (p - q)]
    linarith

/-! ### Sums over pairs -/

/-- `Σ_{ab ≤ S} (S/(ab))^{1/2} ≤ 2S(1 + log S)` for `S ≥ 1`. -/
private lemma moments_pairs_head (N : ℕ) (S : ℝ) (hS : 1 ≤ S) :
    ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        (if (a : ℝ) * b ≤ S then Real.sqrt (S / ((a : ℝ) * b)) else 0) ≤
      2 * S * (1 + Real.log S) := by
  have hS0 : 0 < S := one_pos.trans_le hS
  have hin : ∀ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
      (if (a : ℝ) * b ≤ S then Real.sqrt (S / ((a : ℝ) * b)) else 0) ≤
      if 1 ≤ (a : ℝ) ∧ (a : ℝ) ≤ S then 2 * S * (a : ℝ)⁻¹ else 0 := by
    intro a ha
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.1 ha).1
    have ha0 : (0 : ℝ) < a := one_pos.trans_le ha1
    rw [← Finset.sum_filter]
    split_ifs with h
    swap
    · have haS : S < a := not_le.1 fun hc => h ⟨ha1, hc⟩
      rw [Finset.filter_false_of_mem, Finset.sum_empty]
      intro b hb
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (Finset.mem_Icc.1 hb).1
      exact not_le.2 (haS.trans_le (le_mul_of_one_le_right ha0.le hb1))
    have hsub : (Finset.Icc 1 N).filter (fun b : ℕ => (a : ℝ) * b ≤ S) ⊆
        Finset.Icc 1 ⌊S / a⌋₊ := by
      intro b hb
      obtain ⟨h0, h1⟩ := Finset.mem_filter.1 hb
      refine Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 h0).1, Nat.le_floor ?_⟩
      rw [le_div_iff₀ ha0, mul_comm]
      exact h1
    have hterm : ∀ b : ℕ, Real.sqrt (S / ((a : ℝ) * b)) =
        Real.sqrt (S / a) * (Real.sqrt b)⁻¹ := fun b => by
      rw [← div_div, Real.sqrt_div (div_nonneg hS0.le ha0.le), div_eq_mul_inv]
    have hsum : ∑ b ∈ (Finset.Icc 1 N).filter (fun b : ℕ => (a : ℝ) * b ≤ S),
        (Real.sqrt b)⁻¹ ≤ 2 * Real.sqrt (S / a) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => by positivity).trans
        ((moments_sum_inv_sqrt _).trans ?_)
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (Nat.floor_le (div_nonneg hS0.le ha0.le))) zero_le_two
    simp only [hterm]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)).trans_eq ?_
    rw [mul_left_comm, Real.mul_self_sqrt (div_nonneg hS0.le ha0.le)]
    ring
  refine (Finset.sum_le_sum hin).trans ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (by simpa using moments_sum_inv N 1 S one_pos hS)
    (by positivity)

/-- `Σ_{S < ab ≤ T} S/(ab) ≤ S(1 + log T)(1 + log (T/S))` for `1 ≤ S ≤ T`. -/
private lemma moments_pairs_mid (N : ℕ) (S T : ℝ) (hS : 1 ≤ S) (hST : S ≤ T) :
    ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        (if S < (a : ℝ) * b ∧ (a : ℝ) * b ≤ T then S / ((a : ℝ) * b) else 0) ≤
      S * (1 + Real.log T) * (1 + Real.log (T / S)) := by
  have hS0 : 0 < S := one_pos.trans_le hS
  have hT : 1 ≤ T := hS.trans hST
  have hT0 : 0 < T := one_pos.trans_le hT
  have hℓ : 0 ≤ 1 + Real.log (T / S) :=
    add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hS0).2 hST))
  have hin : ∀ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
      (if S < (a : ℝ) * b ∧ (a : ℝ) * b ≤ T then S / ((a : ℝ) * b) else 0) ≤
      if 1 ≤ (a : ℝ) ∧ (a : ℝ) ≤ T then S * (1 + Real.log (T / S)) * (a : ℝ)⁻¹ else 0 := by
    intro a ha
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.1 ha).1
    have ha0 : (0 : ℝ) < a := one_pos.trans_le ha1
    rw [← Finset.sum_filter]
    split_ifs with h
    swap
    · have haT : T < a := not_le.1 fun hc => h ⟨ha1, hc⟩
      rw [Finset.filter_false_of_mem, Finset.sum_empty]
      intro b hb hc
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (Finset.mem_Icc.1 hb).1
      exact not_le.2 (haT.trans_le (le_mul_of_one_le_right ha0.le hb1)) hc.2
    have hsub : (Finset.Icc 1 N).filter (fun b : ℕ => S < (a : ℝ) * b ∧ (a : ℝ) * b ≤ T) ⊆
        (Finset.Icc 1 N).filter (fun b : ℕ => S / a ≤ b ∧ (b : ℝ) ≤ T / a) := by
      intro b hb
      obtain ⟨h0, h1, h2⟩ := Finset.mem_filter.1 hb
      refine Finset.mem_filter.2 ⟨h0, ?_, ?_⟩
      · rw [div_le_iff₀ ha0, mul_comm]
        exact h1.le
      · rw [le_div_iff₀ ha0, mul_comm]
        exact h2
    have hsum : ∑ b ∈ (Finset.Icc 1 N).filter
        (fun b : ℕ => S < (a : ℝ) * b ∧ (a : ℝ) * b ≤ T), (b : ℝ)⁻¹ ≤
        1 + Real.log (T / S) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => by positivity).trans
        ((moments_sum_inv N _ _ (div_pos hS0 ha0)
          (div_le_div_of_nonneg_right hST ha0.le)).trans_eq ?_)
      rw [div_div_div_cancel_right₀ ha0.ne']
    have hterm : ∀ b : ℕ, S / ((a : ℝ) * b) = S / a * (b : ℝ)⁻¹ := fun b => by
      rw [← div_div, div_eq_mul_inv]
    simp only [hterm]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hsum (div_nonneg hS0.le ha0.le)).trans_eq ?_
    ring
  refine (Finset.sum_le_sum hin).trans ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have h := moments_sum_inv N 1 T one_pos hT
  rw [div_one] at h
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg hS0.le hℓ)).trans_eq ?_
  ring

/-- `Σ_{ab > S} (S/(ab))^s ≤ c(c + 1) S(1 + log S)`, `c = s/(s−1)`, for `s > 1` and
`S ≥ 1`. -/
private lemma moments_pairs_tail (N : ℕ) (s S : ℝ) (hs : 1 < s) (hS : 1 ≤ S) :
    ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        (if S < (a : ℝ) * b then (S / ((a : ℝ) * b)) ^ s else 0) ≤
      s / (s - 1) * (s / (s - 1) + 1) * (S * (1 + Real.log S)) := by
  have hS0 : 0 < S := one_pos.trans_le hS
  set c : ℝ := s / (s - 1) with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) (by linarith)
  have hin : ∀ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
      (if S < (a : ℝ) * b then (S / ((a : ℝ) * b)) ^ s else 0) ≤
      c * (if 1 ≤ (a : ℝ) ∧ (a : ℝ) ≤ S then S * (a : ℝ)⁻¹ else 0) +
        c * (if S ≤ (a : ℝ) then S ^ s * (a : ℝ) ^ (-s) else 0) := by
    intro a ha
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.1 ha).1
    have ha0 : (0 : ℝ) < a := one_pos.trans_le ha1
    have hx : 0 < S / a := div_pos hS0 ha0
    set y : ℝ := max 1 (S / a) with hy
    have hy0 : 0 < y := one_pos.trans_le (le_max_left _ _)
    have hsub : (Finset.Icc 1 N).filter (fun b : ℕ => S < (a : ℝ) * b) ⊆
        (Finset.Icc 1 N).filter (fun b : ℕ => y ≤ b) := by
      intro b hb
      obtain ⟨h0, h1⟩ := Finset.mem_filter.1 hb
      refine Finset.mem_filter.2 ⟨h0, max_le (by exact_mod_cast (Finset.mem_Icc.1 h0).1) ?_⟩
      rw [div_le_iff₀ ha0, mul_comm]
      exact h1.le
    have hterm : ∀ b : ℕ, (S / ((a : ℝ) * b)) ^ s = (S / a) ^ s * (b : ℝ) ^ (-s) := fun b => by
      rw [← div_div, Real.div_rpow hx.le (Nat.cast_nonneg b), Real.rpow_neg (Nat.cast_nonneg b),
        div_eq_mul_inv]
    have hsum : ∑ b ∈ (Finset.Icc 1 N).filter (fun b : ℕ => S < (a : ℝ) * b),
        (b : ℝ) ^ (-s) ≤ c * y ^ (1 - s) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => by positivity).trans
        (moments_sum_rpow_tail N s y hs hy0)
    have hmain : ∑ b ∈ Finset.Icc 1 N,
        (if S < (a : ℝ) * b then (S / ((a : ℝ) * b)) ^ s else 0) ≤
        c * ((S / a) ^ s * y ^ (1 - s)) := by
      rw [← Finset.sum_filter]
      simp only [hterm]
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hx.le _)).trans_eq ?_
      ring
    have hn1 : 0 ≤ c * (if 1 ≤ (a : ℝ) ∧ (a : ℝ) ≤ S then S * (a : ℝ)⁻¹ else 0) := by
      refine mul_nonneg hc0 ?_
      split_ifs
      · positivity
      · exact le_rfl
    have hn2 : 0 ≤ c * (if S ≤ (a : ℝ) then S ^ s * (a : ℝ) ^ (-s) else 0) := by
      refine mul_nonneg hc0 ?_
      split_ifs
      · positivity
      · exact le_rfl
    refine hmain.trans ?_
    rcases le_or_gt (a : ℝ) S with h | h
    · have hy1 : y = S / a := max_eq_right ((one_le_div ha0).2 h)
      have e : (S / a) ^ s * y ^ (1 - s) = S * (a : ℝ)⁻¹ := by
        rw [hy1, ← Real.rpow_add hx, add_sub_cancel, Real.rpow_one, div_eq_mul_inv]
      rw [e]
      rw [ite_eq_left (show 1 ≤ (a : ℝ) ∧ (a : ℝ) ≤ S from ⟨ha1, h⟩)]
      exact le_add_of_nonneg_right hn2
    · have hy1 : y = 1 := max_eq_left ((div_le_one ha0).2 h.le)
      have e : (S / a) ^ s * y ^ (1 - s) = S ^ s * (a : ℝ) ^ (-s) := by
        rw [hy1, Real.one_rpow, mul_one, Real.div_rpow hS0.le ha0.le, Real.rpow_neg ha0.le,
          div_eq_mul_inv]
      rw [e, ite_eq_left h.le]
      exact le_add_of_nonneg_left hn1
  refine (Finset.sum_le_sum hin).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter,
    ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := moments_sum_inv N 1 S one_pos hS
  rw [div_one] at h1
  have h2 := moments_sum_rpow_tail N s S hs hS0
  have hlog : 0 ≤ Real.log S := Real.log_nonneg hS
  have e : S ^ s * (c * S ^ (1 - s)) = c * S := by
    rw [mul_left_comm, ← Real.rpow_add hS0, add_sub_cancel, Real.rpow_one]
  have h3 := (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hS0.le s)).trans_eq e
  have h4 := mul_le_mul_of_nonneg_left h1 hS0.le
  refine (add_le_add (mul_le_mul_of_nonneg_left h4 hc0)
    (mul_le_mul_of_nonneg_left h3 hc0)).trans ?_
  have h5 : 0 ≤ c * c * (S * Real.log S) := mul_nonneg (mul_nonneg hc0 hc0) (mul_nonneg hS0.le hlog)
  linear_combination h5

/-! ### The profile of (12.3) as a function of the weight -/

/-- `(1 + log y)^n ≤ (2n + 1)^n √y` for `y ≥ 1` and `n ≠ 0`. -/
private lemma moments_log_pow_le (n : ℕ) (hn : n ≠ 0) (y : ℝ) (hy : 1 ≤ y) :
    (1 + Real.log y) ^ n ≤ (2 * n + 1 : ℝ) ^ n * Real.sqrt y := by
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hn0 : (0 : ℝ) < n := by positivity
  set ε : ℝ := (2 * n : ℝ)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  set w : ℝ := y ^ ε with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hy hε0.le
  have h1 : 1 + Real.log y ≤ (2 * n + 1 : ℝ) * w := by
    have h := Real.log_le_rpow_div hy0 hε0
    have e : y ^ ε / ε = 2 * n * w := by
      rw [← hw, hε, div_inv_eq_mul, mul_comm]
    rw [e] at h
    linear_combination h + hw1
  have h2 : w ^ n = Real.sqrt y := by
    have e : ε * n = 1 / 2 := by
      rw [hε]
      field_simp
    rw [hw, ← Real.rpow_mul_natCast hy0, e, Real.sqrt_eq_rpow]
  refine (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hy)) h1 n).trans_eq ?_
  rw [mul_pow, h2]

/-- With `t = ηw`: below `t = 1/𝓡` the profile satisfies `Π^n ≤ 25^{12} (1/(𝓡t))^{1/2}` for the
two powers used, and above it `Π⁴ ≤ 1/(𝓡t)`. -/
private lemma moments_profile_bounds (R η w : ℝ) (hR : 1 ≤ R) (hη : 0 < η) (hw : 0 < w) :
    (w ≤ 1 / (R * η) →
        kernelProfile R (η * w) ^ 4 ≤ 17 ^ 8 * Real.sqrt (1 / (R * η) / w) ∧
        kernelProfile R (η * w) ^ 6 ≤ 25 ^ 12 * Real.sqrt (1 / (R * η) / w)) ∧
      (1 / (R * η) < w → kernelProfile R (η * w) ^ 4 ≤ 1 / (R * η) / w) := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have ht : 0 < η * w := mul_pos hη hw
  have hRt : 0 < R * (η * w) := mul_pos hR0 ht
  have e : 1 / (R * η) / w = (R * (η * w))⁻¹ := by
    rw [div_div, one_div, mul_assoc]
  have hiff : w ≤ 1 / (R * η) ↔ R * (η * w) ≤ 1 := by
    rw [le_div_iff₀ (mul_pos hR0 hη), mul_comm, mul_assoc]
  constructor
  · intro h
    have h1 := hiff.1 h
    have hy : 1 ≤ 1 / (R * (η * w)) := (one_le_div hRt).2 h1
    have hP : kernelProfile R (η * w) = (1 + Real.log (1 / (R * (η * w)))) ^ 2 := by
      unfold kernelProfile
      rw [ite_eq_left h1]
    rw [e, hP, inv_eq_one_div, ← pow_mul, ← pow_mul]
    have h8 := moments_log_pow_le 8 (by norm_num) _ hy
    have h12 := moments_log_pow_le 12 (by norm_num) _ hy
    have c8 : (2 * ((8 : ℕ) : ℝ) + 1) = 17 := by norm_num
    have c12 : (2 * ((12 : ℕ) : ℝ) + 1) = 25 := by norm_num
    rw [c8] at h8
    rw [c12] at h12
    exact ⟨h8, h12⟩
  · intro h
    have h1 : ¬ R * (η * w) ≤ 1 := fun hc => not_le.2 h (hiff.2 hc)
    rw [e]
    unfold kernelProfile
    rw [ite_eq_right h1]
    split_ifs with h2
    · rw [← Real.rpow_mul_natCast hRt.le]
      have e4 : -(1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -1 := by norm_num
      rw [e4, Real.rpow_neg_one]
    · have hRw : R ≤ η * w := (not_le.1 h2).le
      have hs : Real.sqrt R ^ 4 = R ^ 2 := by
        rw [show Real.sqrt R ^ 4 = (Real.sqrt R ^ 2) ^ 2 by ring, Real.sq_sqrt hR0.le]
      have h3 : R ^ 3 ≤ (η * w) ^ 3 := pow_le_pow_left₀ hR0.le hRw 3
      have ht3 : 0 < (η * w) ^ 3 := pow_pos ht 3
      rw [div_pow, hs, inv_eq_one_div, div_le_div_iff₀ (pow_pos ht 4) hRt]
      linear_combination (η * w) * h3

/-- The fourth power of the profile as a sum of one function of the weight for each of the three
ranges of (12.3) [fr:point]. -/
private lemma moments_profile_four (R η w : ℝ) (hR : 1 ≤ R) (hη : 0 < η) (hw : 0 < w) :
    kernelProfile R (η * w) ^ 4 ≤
      17 ^ 8 * (if w ≤ 1 / (R * η) then Real.sqrt (1 / (R * η) / w) else 0) +
        (if 1 / (R * η) < w ∧ w ≤ R / η then 1 / (R * η) / w else 0) +
        (R ^ 2)⁻¹ * (if R / η < w then (R / η / w) ^ (4 : ℝ) else 0) := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have h := moments_profile_bounds R η w hR hη hw
  have hn1 : (0 : ℝ) ≤ 17 ^ 8 * (if w ≤ 1 / (R * η) then Real.sqrt (1 / (R * η) / w) else 0) := by
    refine mul_nonneg (by positivity) ?_
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  have hn2 : (0 : ℝ) ≤ if 1 / (R * η) < w ∧ w ≤ R / η then 1 / (R * η) / w else 0 := by
    split_ifs
    · positivity
    · exact le_rfl
  have hn3 : (0 : ℝ) ≤ (R ^ 2)⁻¹ * (if R / η < w then (R / η / w) ^ (4 : ℝ) else 0) := by
    refine mul_nonneg (by positivity) ?_
    split_ifs
    · positivity
    · exact le_rfl
  rcases le_or_gt w (1 / (R * η)) with h1 | h1
  · rw [ite_eq_left h1] at hn1 ⊢
    exact ((h.1 h1).1.trans (le_add_of_nonneg_right hn2)).trans (le_add_of_nonneg_right hn3)
  rcases le_or_gt w (R / η) with h2 | h2
  · rw [ite_eq_left (show 1 / (R * η) < w ∧ w ≤ R / η from ⟨h1, h2⟩)] at hn2 ⊢
    exact ((h.2 h1).trans (le_add_of_nonneg_left hn1)).trans (le_add_of_nonneg_right hn3)
  have h3 : R < η * w := by
    rw [mul_comm]
    exact (div_lt_iff₀ hη).1 h2
  have ht : 0 < η * w := mul_pos hη hw
  have h4 : ¬ R * (η * w) ≤ 1 := not_le.2 (by
    have := (div_lt_iff₀ (mul_pos hR0 hη)).1 h1
    linear_combination this)
  have hP : kernelProfile R (η * w) ^ 4 = (R ^ 2)⁻¹ * (R / η / w) ^ (4 : ℝ) := by
    unfold kernelProfile
    have h4' : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [ite_eq_right h4, ite_eq_right (not_le.2 h3), h4', Real.rpow_natCast, div_pow,
      show Real.sqrt R ^ 4 = (Real.sqrt R ^ 2) ^ 2 by ring, Real.sq_sqrt hR0.le]
    field_simp
  rw [ite_eq_left h2, hP]
  exact le_add_of_nonneg_left (add_nonneg hn1 hn2)

/-- The sixth power of the profile as a sum of one function of the weight below `t = 1/𝓡` and
one above it. -/
private lemma moments_profile_six (R η w : ℝ) (hR : 1 ≤ R) (hη : 0 < η) (hw : 0 < w) :
    kernelProfile R (η * w) ^ 6 ≤
      25 ^ 12 * (if w ≤ 1 / (R * η) then Real.sqrt (1 / (R * η) / w) else 0) +
        (if 1 / (R * η) < w then (1 / (R * η) / w) ^ (3 / 2 : ℝ) else 0) := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have h := moments_profile_bounds R η w hR hη hw
  rcases le_or_gt w (1 / (R * η)) with h1 | h1
  · rw [ite_eq_left h1, ite_eq_right (not_lt.2 h1), add_zero]
    exact (h.1 h1).2
  rw [ite_eq_right (not_le.2 h1), ite_eq_left h1, mul_zero, zero_add]
  have h4 := h.2 h1
  have hP : 0 ≤ kernelProfile R (η * w) := by
    have ht : 0 < η * w := mul_pos hη hw
    unfold kernelProfile
    split_ifs
    · positivity
    · exact Real.rpow_nonneg (mul_pos hR0 ht).le _
    · exact div_nonneg (Real.sqrt_nonneg _) ht.le
  have e : (kernelProfile R (η * w) ^ 4) ^ (3 / 2 : ℝ) = kernelProfile R (η * w) ^ 6 := by
    rw [← Real.rpow_natCast_mul hP]
    have e6 : ((4 : ℕ) : ℝ) * (3 / 2) = ((6 : ℕ) : ℝ) := by norm_num
    rw [e6, Real.rpow_natCast]
  rw [← e]
  exact Real.rpow_le_rpow (pow_nonneg hP 4) h4 (by norm_num)

/-! ### The low set and the moment bounds -/

/-- The weight `⟨j(x−u)⟩⟨n(x−u)⟩` is at least one. -/
private lemma moments_one_le_crossWeight (L : ℕ) [NeZero L] (x u : Site L) :
    1 ≤ crossWeight L x u :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- The set `Ω_u(T) = {ρ_u ≤ T}` of Lemma 5 [fr:conv]. -/
def lowSet (L : ℕ) [NeZero L] (z : ℂ) (u : Site L) (T : ℝ) : Finset (Site L) :=
  Finset.univ.filter fun x => z.im * crossWeight L x u ≤ T

/-- The shell count of Lemma 5 [fr:conv] for every `z` with `0 < η`, `|α| + η ≤ r₀` and
`η²L ≥ 1`: `η·|Ω_u(T)| ≤ C·T·(1 + |log η| + log T)` at every level `T ≥ 1`. -/
theorem lowSet_card_le : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (z : ℂ), 0 < z.im → |z.re| + z.im ≤ r₀ → 1 ≤ z.im ^ 2 * L →
    ∀ (u : Site L) (T : ℝ), 1 ≤ T →
      z.im * (lowSet L z u T).card ≤ C * T * (1 + |Real.log z.im| + Real.log T) := by
  refine ⟨1, 16, one_pos, by norm_num, fun L _ z hz _ _ u T hT => ?_⟩
  have hT0 : 0 < T := one_pos.trans_le hT
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
  have habs := abs_nonneg (Real.log z.im)
  have hrhs : 0 ≤ 16 * T * (1 + |Real.log z.im| + Real.log T) :=
    mul_nonneg (by positivity) (by linarith)
  have hmem : ∀ x : Site L, z.im * crossWeight L x u ≤ T ↔ crossWeight L x u ≤ T / z.im :=
    fun x => by rw [le_div_iff₀ hz, mul_comm]
  rcases le_or_gt 1 (T / z.im) with hS | hS
  swap
  · have he : lowSet L z u T = ∅ := by
      refine Finset.filter_false_of_mem fun x _ hc => ?_
      exact not_le.2 hS ((moments_one_le_crossWeight L x u).trans ((hmem x).1 hc))
    rw [he, Finset.card_empty, Nat.cast_zero, mul_zero]
    exact hrhs
  set S := T / z.im with hSdef
  have hS0 : 0 < S := one_pos.trans_le hS
  set g : ℝ → ℝ := fun s => if s ≤ S then Real.sqrt (S / s) else 0 with hg
  have hg0 : ∀ s, 0 ≤ g s := fun s => by
    simp only [hg]
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  have hcard : ((lowSet L z u T).card : ℝ) ≤ ∑ x : Site L, g (crossWeight L x u) := by
    rw [lowSet, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with h
    · have hw := (hmem x).1 h
      have hw0 : 0 < crossWeight L x u := one_pos.trans_le (moments_one_le_crossWeight L x u)
      simp only [hg, ite_eq_left hw, Nat.cast_one]
      exact Real.one_le_sqrt.2 ((one_le_div hw0).2 hw)
    · rw [Nat.cast_zero]
      exact hg0 _
  have hsum := (moments_sum_sites_le L u g hg0).trans (mul_le_mul_of_nonneg_left
    (moments_pairs_head (L + 1) S hS) (by norm_num : (0 : ℝ) ≤ 8))
  have hlogS : Real.log S ≤ Real.log T + |Real.log z.im| := by
    rw [hSdef, Real.log_div hT0.ne' hz.ne', sub_eq_add_neg]
    exact add_le_add le_rfl (neg_le_abs _)
  have hηS : z.im * S = T := by
    rw [hSdef, mul_div_cancel₀ _ hz.ne']
  calc z.im * ((lowSet L z u T).card : ℝ) ≤ z.im * (8 * (2 * S * (1 + Real.log S))) :=
        mul_le_mul_of_nonneg_left (hcard.trans hsum) hz.le
    _ = 16 * (z.im * S) * (1 + Real.log S) := by ring
    _ ≤ 16 * T * (1 + |Real.log z.im| + Real.log T) := by
        rw [hηS]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- (12.4) [fr:mom] of Lemma 4 [fr:kernel] for every `z` with `0 < η`, `|α| + η ≤ r₀` and
`η²L ≥ 1`, with `1 + |log η|` in place of `Y`. -/
theorem freeKernel_moments_le : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (z : ℂ), 0 < z.im → |z.re| + z.im ≤ r₀ → 1 ≤ z.im ^ 2 * L →
    ∀ u : Site L,
      z.im * ∑ x : Site L, ‖freeKernel L z x u‖ ^ 4 ≤
        C * (1 + |Real.log z.im|) * (1 + Real.log (kernelRatio z)) / kernelRatio z ∧
      z.im * ∑ x : Site L, ‖freeKernel L z x u‖ ^ 6 ≤
        C * (1 + |Real.log z.im|) / kernelRatio z := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hpt⟩ := freeKernel_le_kernelProfile
  set K4 : ℝ := 8 * (2 * 17 ^ 8 + 12) with hK4
  set K6 : ℝ := 8 * (2 * 25 ^ 12 + 12) with hK6
  have hK40 : 0 < K4 := by positivity
  have hK60 : 0 < K6 := by positivity
  refine ⟨min r₁ 1, C₁ ^ 4 * K4 + C₁ ^ 6 * K6, lt_min hr₁ one_pos, by positivity,
    fun L _ z hz hr hL u => ?_⟩
  have hr1 : |z.re| + z.im ≤ r₁ := hr.trans (min_le_left _ _)
  have hr2 : |z.re| + z.im ≤ 1 := hr.trans (min_le_right _ _)
  have hz1 : z.im ≤ 1 := by linarith [abs_nonneg z.re]
  have hF := fun x : Site L => hpt L z hz hr1 hL x u
  set η := z.im with hη
  set R := kernelRatio z with hR
  have hR1 : 1 ≤ R := by
    rw [hR, kernelRatio, ← hη, one_le_div hz]
    linarith [abs_nonneg z.re]
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hRη : R * η ≤ 1 := by
    rw [hR, kernelRatio, ← hη, div_mul_cancel₀ _ hz.ne']
    exact hr2
  set Λ := 1 + |Real.log η| with hΛ
  set ℓ := 1 + Real.log R with hℓ
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR1
  have habs : |Real.log η| = -Real.log η := abs_of_nonpos (Real.log_nonpos hz.le hz1)
  have hlogRη : Real.log R ≤ -Real.log η := by
    have h := Real.log_nonpos (mul_pos hR0 hz).le hRη
    rw [Real.log_mul hR0.ne' hz.ne'] at h
    linarith
  have hΛ1 : 1 ≤ Λ := le_add_of_nonneg_right (abs_nonneg _)
  have hℓ1 : 1 ≤ ℓ := le_add_of_nonneg_right hlogR
  set S := 1 / (R * η) with hS
  set T := R / η with hT
  have hS1 : 1 ≤ S := (one_le_div (mul_pos hR0 hz)).2 hRη
  have hST : S ≤ T := by
    rw [hS, hT, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one hR0).2 hR1 |>.trans hR1) hz.le
  have hT1 : 1 ≤ T := hS1.trans hST
  have hηS : η * S = R⁻¹ := by
    rw [hS]
    field_simp
  have hηT : η * T = R := by
    rw [hT, mul_div_cancel₀ _ hz.ne']
  have hlogS : Real.log S = -Real.log R - Real.log η := by
    rw [hS, one_div, Real.log_inv, Real.log_mul hR0.ne' hz.ne']
    ring
  have hlogT : Real.log T = Real.log R - Real.log η := by
    rw [hT, Real.log_div hR0.ne' hz.ne']
  have hlogTS : Real.log (T / S) = 2 * Real.log R := by
    rw [Real.log_div (one_pos.trans_le hT1).ne' (one_pos.trans_le hS1).ne', hlogS, hlogT]
    ring
  have hS2 : 1 + Real.log S ≤ Λ := by
    rw [hΛ, habs, hlogS]
    linarith
  have hT2 : 1 + Real.log T ≤ 2 * Λ := by
    rw [hΛ, habs, hlogT]
    linarith
  have hTS2 : 1 + Real.log (T / S) ≤ 2 * ℓ := by
    rw [hℓ, hlogTS]
    linarith
  have hS3 : 0 ≤ 1 + Real.log S := add_nonneg zero_le_one (Real.log_nonneg hS1)
  have hT3 : 0 ≤ 1 + Real.log T := add_nonneg zero_le_one (Real.log_nonneg hT1)
  have hTS3 : 0 ≤ 1 + Real.log (T / S) := by
    rw [hlogTS]
    linarith
  have hw0 : ∀ x : Site L, 0 < crossWeight L x u := fun x =>
    one_pos.trans_le (moments_one_le_crossWeight L x u)
  -- the three weight functions
  set gA : ℝ → ℝ := fun s => if s ≤ S then Real.sqrt (S / s) else 0 with hgA
  set gB : ℝ → ℝ := fun s => if S < s ∧ s ≤ T then S / s else 0 with hgB
  set gC : ℝ → ℝ := fun s => if T < s then (T / s) ^ (4 : ℝ) else 0 with hgC
  set gD : ℝ → ℝ := fun s => if S < s then (S / s) ^ (3 / 2 : ℝ) else 0 with hgD
  have hgA0 : ∀ s, 0 ≤ gA s := fun s => by
    simp only [hgA]
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  have hgB0 : ∀ s, 0 ≤ gB s := fun s => by
    simp only [hgB]
    split_ifs with h
    · exact div_nonneg (zero_le_one.trans hS1) ((zero_le_one.trans hS1).trans h.1.le)
    · exact le_rfl
  have hgC0 : ∀ s, 0 ≤ gC s := fun s => by
    simp only [hgC]
    split_ifs with h
    · exact Real.rpow_nonneg (div_nonneg (zero_le_one.trans hT1)
        ((zero_le_one.trans hT1).trans h.le)) _
    · exact le_rfl
  have hgD0 : ∀ s, 0 ≤ gD s := fun s => by
    simp only [hgD]
    split_ifs with h
    · exact Real.rpow_nonneg (div_nonneg (zero_le_one.trans hS1)
        ((zero_le_one.trans hS1).trans h.le)) _
    · exact le_rfl
  have hA := moments_pairs_head (L + 1) S hS1
  have hB := moments_pairs_mid (L + 1) S T hS1 hST
  have hC := moments_pairs_tail (L + 1) 4 T (by norm_num) hT1
  have hD := moments_pairs_tail (L + 1) (3 / 2) S (by norm_num) hS1
  have c4 : (4 : ℝ) / (4 - 1) * (4 / (4 - 1) + 1) ≤ 4 := by norm_num
  have c6 : (3 / 2 : ℝ) / (3 / 2 - 1) * (3 / 2 / (3 / 2 - 1) + 1) = 12 := by norm_num
  replace hC := hC.trans (mul_le_mul_of_nonneg_right c4 (mul_nonneg (zero_le_one.trans hT1) hT3))
  rw [c6] at hD
  constructor
  · set g : ℝ → ℝ := fun s => 17 ^ 8 * gA s + gB s + (R ^ 2)⁻¹ * gC s with hg
    have hg0 : ∀ s, 0 ≤ g s := fun s =>
      add_nonneg (add_nonneg (mul_nonneg (by positivity) (hgA0 s)) (hgB0 s))
        (mul_nonneg (by positivity) (hgC0 s))
    have hpt4 : ∀ x : Site L, ‖freeKernel L z x u‖ ^ 4 ≤ C₁ ^ 4 * g (crossWeight L x u) := by
      intro x
      refine (pow_le_pow_left₀ (norm_nonneg _) (hF x) 4).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (moments_profile_four R η _ hR1 hz (hw0 x))
        (by positivity)
    have hsum : ∑ x : Site L, g (crossWeight L x u) ≤
        8 * (17 ^ 8 * (2 * S * (1 + Real.log S)) +
          S * (1 + Real.log T) * (1 + Real.log (T / S)) +
          (R ^ 2)⁻¹ * (4 * (T * (1 + Real.log T)))) := by
      refine (moments_sum_sites_le L u g hg0).trans
        (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      simp only [hg, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity)) hB)
        (mul_le_mul_of_nonneg_left hC (by positivity))
    have hbr : 2 * 17 ^ 8 * (1 + Real.log S) + (1 + Real.log T) * (1 + Real.log (T / S)) +
        4 * (1 + Real.log T) ≤ (2 * 17 ^ 8 + 12) * (Λ * ℓ) := by
      have h1 : 1 + Real.log S ≤ Λ * ℓ :=
        hS2.trans (le_mul_of_one_le_right (zero_le_one.trans hΛ1) hℓ1)
      have h2 : (1 + Real.log T) * (1 + Real.log (T / S)) ≤ 2 * Λ * (2 * ℓ) :=
        mul_le_mul hT2 hTS2 hTS3 (by positivity)
      have h3 : 1 + Real.log T ≤ 2 * (Λ * ℓ) := by
        refine hT2.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        exact le_mul_of_one_le_right (zero_le_one.trans hΛ1) hℓ1
      linear_combination (2 * 17 ^ 8 : ℝ) * h1 + h2 + 4 * h3
    calc η * ∑ x : Site L, ‖freeKernel L z x u‖ ^ 4
        ≤ η * (C₁ ^ 4 * (8 * (17 ^ 8 * (2 * S * (1 + Real.log S)) +
            S * (1 + Real.log T) * (1 + Real.log (T / S)) +
            (R ^ 2)⁻¹ * (4 * (T * (1 + Real.log T)))))) := by
          refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun x _ => hpt4 x).trans ?_) hz.le
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C₁ ^ 4 * 8 * (2 * 17 ^ 8 * (η * S) * (1 + Real.log S) +
            (η * S) * ((1 + Real.log T) * (1 + Real.log (T / S))) +
            (R ^ 2)⁻¹ * (η * T) * (4 * (1 + Real.log T))) := by ring
      _ = C₁ ^ 4 * 8 * R⁻¹ * (2 * 17 ^ 8 * (1 + Real.log S) +
            (1 + Real.log T) * (1 + Real.log (T / S)) + 4 * (1 + Real.log T)) := by
          have e : (R ^ 2)⁻¹ * R = R⁻¹ := by
            field_simp
          rw [hηS, hηT, e]
          ring
      _ ≤ C₁ ^ 4 * 8 * R⁻¹ * ((2 * 17 ^ 8 + 12) * (Λ * ℓ)) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = C₁ ^ 4 * K4 * Λ * ℓ / R := by
          rw [hK4]
          ring
      _ ≤ (C₁ ^ 4 * K4 + C₁ ^ 6 * K6) * Λ * ℓ / R := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  · set g : ℝ → ℝ := fun s => 25 ^ 12 * gA s + gD s with hg
    have hg0 : ∀ s, 0 ≤ g s := fun s =>
      add_nonneg (mul_nonneg (by positivity) (hgA0 s)) (hgD0 s)
    have hpt6 : ∀ x : Site L, ‖freeKernel L z x u‖ ^ 6 ≤ C₁ ^ 6 * g (crossWeight L x u) := by
      intro x
      refine (pow_le_pow_left₀ (norm_nonneg _) (hF x) 6).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (moments_profile_six R η _ hR1 hz (hw0 x))
        (by positivity)
    have hsum : ∑ x : Site L, g (crossWeight L x u) ≤
        8 * (25 ^ 12 * (2 * S * (1 + Real.log S)) + 12 * (S * (1 + Real.log S))) := by
      refine (moments_sum_sites_le L u g hg0).trans
        (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      simp only [hg, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hA (by positivity)) hD
    calc η * ∑ x : Site L, ‖freeKernel L z x u‖ ^ 6
        ≤ η * (C₁ ^ 6 * (8 * (25 ^ 12 * (2 * S * (1 + Real.log S)) +
            12 * (S * (1 + Real.log S))))) := by
          refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun x _ => hpt6 x).trans ?_) hz.le
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C₁ ^ 6 * K6 * (η * S) * (1 + Real.log S) := by
          rw [hK6]
          ring
      _ ≤ C₁ ^ 6 * K6 * R⁻¹ * Λ := by
          rw [hηS]
          exact mul_le_mul_of_nonneg_left hS2 (by positivity)
      _ = C₁ ^ 6 * K6 * Λ / R := by ring
      _ ≤ (C₁ ^ 4 * K4 + C₁ ^ 6 * K6) * Λ / R := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)

/-- (12.4) [fr:mom] of Lemma 4 [fr:kernel] at the free root of Lemma 2 [fr:root], window
`|E| ≤ 𝔪^{−a}`, `L ≥ 𝔪⁴`: `η Σ|F|² = Y`, `η Σ|F|⁴ ≤ CY(1 + log 𝓡)/𝓡`, `η Σ|F|⁶ ≤ CY/𝓡`,
and `Y⁻³ η Σ|F|⁴ ≤ C(1 + log 𝓡)/(𝓡Y²)`. -/
theorem freeKernel_moments (a : ℝ) (ha : 0 < a) : ∃ C 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-a) → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m →
      let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
      let R : ℝ := kernelRatio z
      ∀ u : Site L,
        z.im * ∑ x : Site L, ‖freeKernel L z x u‖ ^ 2 = m.im ∧
        z.im * ∑ x : Site L, ‖freeKernel L z x u‖ ^ 4 ≤ C * m.im * (1 + Real.log R) / R ∧
        z.im * ∑ x : Site L, ‖freeKernel L z x u‖ ^ 6 ≤ C * m.im / R ∧
        (m.im ^ 3)⁻¹ * (z.im * ∑ x : Site L, ‖freeKernel L z x u‖ ^ 4) ≤
          C * (1 + Real.log R) / (R * m.im ^ 2) := by
  obtain ⟨r₀, CM, hr₀, hCM, hM⟩ := freeKernel_moments_le
  obtain ⟨Ca, hCa, hW⟩ := freeRoot_window a ha
  obtain ⟨𝔪₀, h𝔪₀⟩ := hW r₀ hr₀
  refine ⟨CM * Ca, 𝔪₀, mul_pos hCM hCa, fun 𝔪 h𝔪 L _ hL E hE m hm => ?_⟩
  intro z R u
  obtain ⟨hη, hr, hL2, hΛ⟩ := h𝔪₀ 𝔪 h𝔪 L hL E hE m hm
  have hY : 0 < m.im :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hΛ) hCa.le
  have hR1 : 1 ≤ R := by
    change 1 ≤ (|z.re| + z.im) / z.im
    rw [one_le_div hη]
    linarith [abs_nonneg z.re]
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hℓ : 0 ≤ 1 + Real.log R := add_nonneg zero_le_one (Real.log_nonneg hR1)
  have h2 : z.im * ∑ x : Site L, ‖freeKernel L z x u‖ ^ 2 = m.im := by
    rw [freeKernel_ward, freeKernel_diag]
    exact (congrArg Complex.im hm.2).symm
  obtain ⟨h4, h6⟩ := hM L z hη hr hL2 u
  have hC : CM * (1 + |Real.log z.im|) ≤ CM * Ca * m.im := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hΛ hCM.le
  have h4' : z.im * ∑ x : Site L, ‖freeKernel L z x u‖ ^ 4 ≤
      CM * Ca * m.im * (1 + Real.log R) / R :=
    h4.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hℓ) hR0.le)
  have h6' : z.im * ∑ x : Site L, ‖freeKernel L z x u‖ ^ 6 ≤ CM * Ca * m.im / R :=
    h6.trans (div_le_div_of_nonneg_right hC hR0.le)
  refine ⟨h2, h4', h6', ?_⟩
  refine (mul_le_mul_of_nonneg_left h4' (inv_nonneg.2 (pow_nonneg hY.le 3))).trans_eq ?_
  field_simp

end Anderson2D.Free
