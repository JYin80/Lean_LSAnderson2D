module

public import AndersonEdge.Form.Grid
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Lattice Fourier sums

The convolution sums and the increment sum of §3.2 [ext:2.2], uniform in the mesh.
-/

@[expose] public section

open Anderson2D.Fourier

noncomputable section

namespace AndersonEdge

/-! ### Square shells of frequencies -/

/-- The shell index of a frequency `k`: the larger absolute value of its two representatives of
least absolute value, §3.1 [ext:2.1]. -/
def lattice_shell {N : ℕ} (k : Site N) : ℕ := max k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs

/-- The square of the absolute value of an integer, as a real number. -/
private lemma latticeSq_natAbs (z : ℤ) : (z.natAbs : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- On the shell `j` one has `j² ≤ |k|² ≤ 2j²`. -/
private lemma lattice_shell_bounds {N : ℕ} (k : Site N) :
    (lattice_shell k : ℝ) ^ 2 ≤ freqSq k ∧ freqSq k ≤ 2 * (lattice_shell k : ℝ) ^ 2 := by
  have h1 := latticeSq_natAbs k.1.valMinAbs
  have h2 := latticeSq_natAbs k.2.valMinAbs
  unfold freqSq lattice_shell
  rw [← h1, ← h2, Nat.cast_max]
  rcases le_total (k.1.valMinAbs.natAbs : ℝ) (k.2.valMinAbs.natAbs : ℝ) with h | h
  · rw [max_eq_right h]
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    constructor <;> nlinarith [sq_nonneg (k.1.valMinAbs.natAbs : ℝ)]
  · rw [max_eq_left h]
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    constructor <;> nlinarith [sq_nonneg (k.2.valMinAbs.natAbs : ℝ)]

/-- Both representatives are bounded by the shell index. -/
private lemma lattice_shell_mem_Icc {N : ℕ} {k : Site N} {J : ℕ} (h : lattice_shell k ≤ J) :
    (k.1.valMinAbs, k.2.valMinAbs) ∈
      Finset.Icc (-(J : ℤ)) J ×ˢ Finset.Icc (-(J : ℤ)) J := by
  unfold lattice_shell at h
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  omega

/-- A frequency is determined by its two representatives. -/
private lemma lattice_shell_injective {N : ℕ} :
    Function.Injective fun k : Site N => (k.1.valMinAbs, k.2.valMinAbs) := by
  intro a b h
  rw [Prod.mk.injEq] at h
  exact Prod.ext (ZMod.injective_valMinAbs h.1) (ZMod.injective_valMinAbs h.2)

/-- The square of side `2J + 1` contains at most `(2J + 1)²` frequencies. -/
private lemma lattice_shell_card_le {N : ℕ} [NeZero N] (J : ℕ) :
    (Finset.univ.filter fun k : Site N => lattice_shell k ≤ J).card ≤ (2 * J + 1) ^ 2 := by
  refine (Finset.card_le_card_of_injOn (t := Finset.Icc (-(J : ℤ)) J ×ˢ Finset.Icc (-(J : ℤ)) J)
    (fun k : Site N => (k.1.valMinAbs, k.2.valMinAbs))
    (fun k hk => lattice_shell_mem_Icc (Finset.mem_filter.mp hk).2)
    lattice_shell_injective.injOn).trans (le_of_eq ?_)
  have h : (Finset.Icc (-(J : ℤ)) J).card = 2 * J + 1 := by
    rw [Int.card_Icc]
    omega
  rw [Finset.card_product, h, sq]

/-- The shell `j ≥ 1` has at most `8j` frequencies. -/
private lemma lattice_shell_card_eq_le {N : ℕ} [NeZero N] {j : ℕ} (hj : 1 ≤ j) :
    (Finset.univ.filter fun k : Site N => lattice_shell k = j).card ≤ 8 * j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  set A := Finset.Icc (-((i + 1 : ℕ) : ℤ)) (i + 1 : ℕ) with hA
  set B := Finset.Icc (-(i : ℤ)) i with hB
  have hAc : A.card = 2 * i + 3 := by
    rw [hA, Int.card_Icc]
    omega
  have hBc : B.card = 2 * i + 1 := by
    rw [hB, Int.card_Icc]
    omega
  have hsub : B ×ˢ B ⊆ A ×ˢ A := by
    refine Finset.product_subset_product ?_ ?_ <;>
      exact Finset.Icc_subset_Icc (by omega) (by omega)
  have hmaps : ∀ k ∈ Finset.univ.filter fun k : Site N => lattice_shell k = i + 1,
      (k.1.valMinAbs, k.2.valMinAbs) ∈ (A ×ˢ A) \ (B ×ˢ B) := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).2
    refine Finset.mem_sdiff.mpr ⟨lattice_shell_mem_Icc h.le, fun hmem => ?_⟩
    rw [Finset.mem_product, hB, Finset.mem_Icc, Finset.mem_Icc] at hmem
    unfold lattice_shell at h
    omega
  refine (Finset.card_le_card_of_injOn _ hmaps lattice_shell_injective.injOn).trans (le_of_eq ?_)
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_product, Finset.card_product, hAc, hBc]
  have e : (2 * i + 3) * (2 * i + 3) = (2 * i + 1) * (2 * i + 1) + 8 * (i + 1) := by ring
  omega

/-- A sum over frequencies of a function bounded on each shell. -/
private lemma lattice_shell_sum_le {N : ℕ} [NeZero N] (S : Finset (Site N)) (T : Finset ℕ)
    (g : ℕ → ℝ) (f : Site N → ℝ) (hg : ∀ j ∈ T, 0 ≤ g j) (hT : ∀ k ∈ S, lattice_shell k ∈ T)
    (hf : ∀ k ∈ S, f k ≤ g (lattice_shell k)) :
    ∑ k ∈ S, f k ≤ ∑ j ∈ T, (if j = 0 then 1 else 8 * (j : ℝ)) * g j := by
  refine (Finset.sum_le_sum hf).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to' hT g]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg j hj)
  have hsub : (S.filter fun k => lattice_shell k = j).card ≤
      (Finset.univ.filter fun k : Site N => lattice_shell k = j).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
  split_ifs with h
  · have h0 : (Finset.univ.filter fun k : Site N => lattice_shell k = j).card ≤ 1 := by
      refine (Finset.card_le_card fun k hk => ?_).trans (lattice_shell_card_le (N := N) 0)
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, (hk.2.trans h).le⟩
    exact_mod_cast hsub.trans h0
  · exact_mod_cast hsub.trans (lattice_shell_card_eq_le (N := N) (Nat.pos_of_ne_zero h))

/-- The shell index is at most the side of the grid. -/
private lemma lattice_shell_le {N : ℕ} [NeZero N] (k : Site N) : lattice_shell k ≤ N :=
  max_le ((ZMod.natAbs_valMinAbs_le k.1).trans (Nat.div_le_self _ _))
    ((ZMod.natAbs_valMinAbs_le k.2).trans (Nat.div_le_self _ _))

/-- The sum over the shells `0, …, J`, with the shell `0` separated. -/
private lemma lattice_shell_sum_disc {N : ℕ} [NeZero N] (S : Finset (Site N)) (J : ℕ)
    (g : ℕ → ℝ) (f : Site N → ℝ) (hg : ∀ j, 0 ≤ g j) (hT : ∀ k ∈ S, lattice_shell k ≤ J)
    (hf : ∀ k ∈ S, f k ≤ g (lattice_shell k)) :
    ∑ k ∈ S, f k ≤ g 0 + ∑ j ∈ Finset.Ioc 0 J, 8 * (j : ℝ) * g j := by
  have hmem : ∀ k ∈ S, lattice_shell k ∈ insert 0 (Finset.Ioc 0 J) := by
    intro k hk
    have := hT k hk
    rw [Finset.mem_insert, Finset.mem_Ioc]
    omega
  refine (lattice_shell_sum_le S _ g f (fun j _ => hg j) hmem hf).trans (le_of_eq ?_)
  rw [Finset.sum_insert (by simp), ite_eq_left rfl, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ite_eq_right (Finset.mem_Ioc.mp hj).1.ne']

/-! ### One-dimensional series -/

/-- `Σ_{j ≤ J} j^{-1/2} ≤ 2 √J`. -/
private lemma latticeSeries_inv_sqrt (J : ℕ) :
    ∑ j ∈ Finset.Ioc 0 J, (Real.sqrt j)⁻¹ ≤ 2 * Real.sqrt J := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le _)]
    have key : (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤
        2 * Real.sqrt ((n : ℝ) + 1) - 2 * Real.sqrt n := by
      have h2 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have ha := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
      have hb := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
      rw [inv_eq_one_div, div_le_iff₀ h2]
      nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n)]
    push_cast
    linarith

/-- `Σ_{j ≤ J} j^{-1-θ} ≤ 1 + 1/θ`, by comparison with the integral. -/
private lemma latticeSeries_rpow {θ : ℝ} (hθ : 0 < θ) (J : ℕ) :
    ∑ j ∈ Finset.Ioc 0 J, (j : ℝ) ^ (-(1 + θ)) ≤ 1 + 1 / θ := by
  have hshift : ∀ n : ℕ, ∑ j ∈ Finset.Ioc 0 (n + 1), (j : ℝ) ^ (-(1 + θ)) =
      1 + ∑ i ∈ Finset.range n, (1 + ((i + 1 : ℕ) : ℝ)) ^ (-(1 + θ)) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le _), ih, Finset.sum_range_succ, add_assoc]
      congr 3
      push_cast
      ring
  cases J with
  | zero =>
    rw [Finset.Ioc_self, Finset.sum_empty]
    positivity
  | succ n =>
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-(1 + θ))) (Set.Icc 1 (1 + (n : ℝ))) := by
      intro a ha b _ hab
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos ha.1) hab (by linarith)
    have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (1 + (n : ℝ)) :=
      Set.notMem_uIcc_of_lt one_pos (by positivity)
    have hint : ∫ x in (1 : ℝ)..1 + (n : ℝ), x ^ (-(1 + θ)) ≤ 1 / θ := by
      have hr : -(1 + θ) ≠ -1 := by
        intro h
        linarith
      rw [integral_rpow (Or.inr ⟨hr, h0⟩), Real.one_rpow,
        show -(1 + θ) + 1 = -θ by ring, div_neg, ← neg_div, neg_sub]
      exact (div_le_div_iff_of_pos_right hθ).mpr
        (sub_le_self 1 (Real.rpow_nonneg (by positivity) _))
    rw [hshift]
    have hsum := hanti.sum_le_integral
    linarith

/-- A tail sum bounded by a telescoping majorant. -/
private lemma latticeSeries_tail (f g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (m J : ℕ)
    (hf : ∀ j, m ≤ j → f j ≤ g j - g (j + 1)) : ∑ j ∈ Finset.Ico m J, f j ≤ g m := by
  rcases le_total m J with h | h
  · have key : ∑ j ∈ Finset.Ico m J, f j ≤ g m - g J := by
      induction J, h using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [Finset.sum_Ico_succ_top hn]
        linarith [hf n hn]
    linarith [hg J]
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
    exact hg m

/-! ### The frequency torus -/

/-- The quasi-triangle inequality for `|k|²` in one coordinate, differences modulo `N`. -/
private lemma latticeFreq_coord {N : ℕ} (a b : ZMod N) :
    ((a + b).valMinAbs : ℝ) ^ 2 ≤ 2 * (a.valMinAbs : ℝ) ^ 2 + 2 * (b.valMinAbs : ℝ) ^ 2 := by
  have h : (((a + b).valMinAbs.natAbs : ℕ) : ℝ) ≤ (a.valMinAbs + b.valMinAbs).natAbs := by
    exact_mod_cast ZMod.natAbs_valMinAbs_add_le a b
  have h' := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  rw [latticeSq_natAbs, latticeSq_natAbs, Int.cast_add] at h'
  nlinarith [sq_nonneg ((a.valMinAbs : ℝ) - (b.valMinAbs : ℝ))]

/-- `|a + b|² ≤ 2|a|² + 2|b|²` on the frequency torus. -/
private lemma latticeFreq_add_le {N : ℕ} (a b : Site N) :
    freqSq (a + b) ≤ 2 * freqSq a + 2 * freqSq b := by
  have h1 := latticeFreq_coord a.1 b.1
  have h2 := latticeFreq_coord a.2 b.2
  simp only [freqSq, Prod.fst_add, Prod.snd_add]
  linarith

/-- `|-a| = |a|` on the frequency torus. -/
private lemma latticeFreq_neg {N : ℕ} (a : Site N) : freqSq (-a) = freqSq a := by
  have h : ∀ z : ZMod N, ((-z).valMinAbs : ℝ) ^ 2 = (z.valMinAbs : ℝ) ^ 2 := by
    intro z
    rw [← latticeSq_natAbs, ZMod.natAbs_valMinAbs_neg, latticeSq_natAbs]
  simp only [freqSq, Prod.fst_neg, Prod.snd_neg, h]

/-- `|k|² ≥ 0`. -/
private lemma latticeFreq_nonneg {N : ℕ} (k : Site N) : 0 ≤ freqSq k := by
  unfold freqSq
  positivity

/-! ### The convolution sums -/

/-- A weight `⟨·⟩^{-2s}` at a frequency of size comparable to `|k|` or larger. -/
private lemma latticeConv_weight {s a b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hb : 0 ≤ b)
    (h : (1 + b) / 4 ≤ 1 + a) : (1 + a) ^ (-s) ≤ 4 * (1 + b) ^ (-s) := by
  have hb' : (0 : ℝ) < 1 + b := by linarith
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h (neg_nonpos.mpr hs0)).trans ?_
  rw [Real.div_rpow hb'.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
    div_inv_eq_mul, mul_comm (4 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hb'.le _)
  calc (4 : ℝ) ^ s ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
    _ = 4 := Real.rpow_one 4

/-- The splitting of the convolution by the sizes of `|q|` and `|k - q|`: near `q = 0`, near
`q = k`, the range `|q| ≤ 2|k|`, and the far range. -/
private lemma latticeConv_split {N : ℕ} [NeZero N] {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (k : Site N) :
    ∑ q : Site N, (1 + freqSq q) ^ (-s) * (1 + freqSq (k - q)) ^ (-s) ≤
      2 * (4 * (1 + freqSq k) ^ (-s)) *
          (∑ q ∈ Finset.univ.filter (fun q : Site N => freqSq q ≤ freqSq k / 4),
            (1 + freqSq q) ^ (-s))
        + (Finset.univ.filter (fun q : Site N => freqSq q ≤ 4 * freqSq k)).card *
            (4 * (1 + freqSq k) ^ (-s)) ^ 2
        + 4 * ∑ q ∈ Finset.univ.filter (fun q : Site N => 4 * freqSq k < freqSq q),
            ((1 + freqSq q) ^ (-s)) ^ 2 := by
  have hk := latticeFreq_nonneg k
  set W := (1 + freqSq k) ^ (-s) with hW
  set w : Site N → ℝ := fun q => (1 + freqSq q) ^ (-s) with hw
  have hW0 : 0 ≤ W := Real.rpow_nonneg (by linarith) _
  have hw0 : ∀ q, 0 ≤ w q := fun q => Real.rpow_nonneg (by linarith [latticeFreq_nonneg q]) _
  have hnear : ∀ q : Site N, (1 + freqSq k) / 4 ≤ 1 + freqSq q → w q ≤ 4 * W := fun q hq =>
    latticeConv_weight hs0 hs1 hk hq
  have hpt : ∀ q : Site N, w q * w (k - q) ≤
      (if freqSq q ≤ freqSq k / 4 then 4 * W * w q else 0)
      + (if freqSq (k - q) ≤ freqSq k / 4 then 4 * W * w (k - q) else 0)
      + (if freqSq q ≤ 4 * freqSq k then (4 * W) ^ 2 else 0)
      + (if 4 * freqSq k < freqSq q then 4 * w q ^ 2 else 0) := by
    intro q
    have hsum : freqSq k ≤ 2 * freqSq q + 2 * freqSq (k - q) := by
      have h := latticeFreq_add_le q (k - q)
      rwa [add_sub_cancel] at h
    have hfar : freqSq q ≤ 2 * freqSq k + 2 * freqSq (k - q) := by
      have h := latticeFreq_add_le k (-(k - q))
      rwa [latticeFreq_neg, neg_sub, add_sub_cancel] at h
    have t1 : 0 ≤ (if freqSq q ≤ freqSq k / 4 then 4 * W * w q else 0) := by
      split_ifs
      exacts [mul_nonneg (by linarith) (hw0 _), le_rfl]
    have t2 : 0 ≤ (if freqSq (k - q) ≤ freqSq k / 4 then 4 * W * w (k - q) else 0) := by
      split_ifs
      exacts [mul_nonneg (by linarith) (hw0 _), le_rfl]
    have t3 : 0 ≤ (if freqSq q ≤ 4 * freqSq k then (4 * W) ^ 2 else 0) := by
      split_ifs
      exacts [sq_nonneg _, le_rfl]
    have t4 : 0 ≤ (if 4 * freqSq k < freqSq q then 4 * w q ^ 2 else 0) := by
      split_ifs
      exacts [mul_nonneg (by norm_num) (sq_nonneg _), le_rfl]
    by_cases hA : freqSq q ≤ freqSq k / 4
    · have h1 : w (k - q) ≤ 4 * W := hnear _ (by linarith)
      have h2 : w q * w (k - q) ≤ 4 * W * w q := by
        rw [mul_comm (4 * W)]
        exact mul_le_mul_of_nonneg_left h1 (hw0 _)
      rw [ite_eq_left hA]
      linarith
    by_cases hB : freqSq (k - q) ≤ freqSq k / 4
    · have h1 : w q ≤ 4 * W := hnear _ (by linarith)
      have h2 : w q * w (k - q) ≤ 4 * W * w (k - q) :=
        mul_le_mul_of_nonneg_right h1 (hw0 _)
      rw [ite_eq_left hB]
      linarith
    push Not at hA hB
    by_cases hM : freqSq q ≤ 4 * freqSq k
    · have h1 : w q ≤ 4 * W := hnear _ (by linarith)
      have h2 : w (k - q) ≤ 4 * W := hnear _ (by linarith)
      have h3 : w q * w (k - q) ≤ (4 * W) ^ 2 := by
        rw [sq]
        exact mul_le_mul h1 h2 (hw0 _) (by linarith)
      rw [ite_eq_left hM]
      linarith
    push Not at hM
    have h1 : w (k - q) ≤ 4 * w q :=
      latticeConv_weight hs0 hs1 (latticeFreq_nonneg q)
        (by linarith [latticeFreq_nonneg q])
    have h2 : w q * w (k - q) ≤ 4 * w q ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (hw0 q)
      nlinarith
    rw [ite_eq_left hM]
    linarith
  have hrefl : ∑ q : Site N,
        (if freqSq (k - q) ≤ freqSq k / 4 then 4 * W * w (k - q) else 0) =
      ∑ q : Site N, (if freqSq q ≤ freqSq k / 4 then 4 * W * w q else 0) :=
    Equiv.sum_comp (Equiv.subLeft k)
      fun q : Site N => if freqSq q ≤ freqSq k / 4 then 4 * W * w q else 0
  refine (Finset.sum_le_sum fun q _ => hpt q).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hrefl]
  simp only [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The number of frequencies with `|q| ≤ 2|k|` is at most `32 ⟨k⟩²`. -/
private lemma latticeConv_card {N : ℕ} [NeZero N] (k : Site N) :
    ((Finset.univ.filter (fun q : Site N => freqSq q ≤ 4 * freqSq k)).card : ℝ) ≤
      32 * (1 + freqSq k) := by
  have hk := latticeFreq_nonneg k
  set K := Real.sqrt (freqSq k) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hK2 : K ^ 2 = freqSq k := Real.sq_sqrt hk
  set J := ⌊2 * K⌋₊ with hJ
  have hJK : (J : ℝ) ≤ 2 * K := Nat.floor_le (by positivity)
  have hsub : Finset.univ.filter (fun q : Site N => freqSq q ≤ 4 * freqSq k) ⊆
      Finset.univ.filter (fun q : Site N => lattice_shell q ≤ J) := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    refine ⟨hq.1, Nat.le_floor ?_⟩
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc (lattice_shell q : ℝ) ^ 2 ≤ freqSq q := (lattice_shell_bounds q).1
      _ ≤ 4 * freqSq k := hq.2
      _ = (2 * K) ^ 2 := by rw [← hK2]; ring
  have h : ((Finset.univ.filter (fun q : Site N => freqSq q ≤ 4 * freqSq k)).card : ℝ) ≤
      (2 * (J : ℝ) + 1) ^ 2 := by
    exact_mod_cast (Finset.card_le_card hsub).trans (lattice_shell_card_le J)
  refine h.trans ?_
  have h' : (2 * (J : ℝ) + 1) ^ 2 ≤ (4 * K + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine h'.trans ?_
  rw [← hK2]
  nlinarith [sq_nonneg (4 * K - 1)]

/-- The near range `|q| ≤ |k|/2` with a shell majorant `g`. -/
private lemma latticeConv_near {N : ℕ} [NeZero N] (k : Site N) (g : ℕ → ℝ) (f : Site N → ℝ)
    (hg : ∀ j, 0 ≤ g j) (hf : ∀ q : Site N, f q ≤ g (lattice_shell q)) :
    ∃ J : ℕ, (J : ℝ) ≤ Real.sqrt (freqSq k) ∧
      ∑ q ∈ Finset.univ.filter (fun q : Site N => freqSq q ≤ freqSq k / 4), f q ≤
        g 0 + ∑ j ∈ Finset.Ioc 0 J, 8 * (j : ℝ) * g j := by
  have hk := latticeFreq_nonneg k
  set K := Real.sqrt (freqSq k) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hK2 : K ^ 2 = freqSq k := Real.sq_sqrt hk
  refine ⟨⌊K / 2⌋₊, (Nat.floor_le (by positivity)).trans (by linarith), ?_⟩
  refine lattice_shell_sum_disc _ _ g f hg (fun q hq => ?_) (fun q _ => hf q)
  refine Nat.le_floor ?_
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  calc (lattice_shell q : ℝ) ^ 2 ≤ freqSq q := (lattice_shell_bounds q).1
    _ ≤ freqSq k / 4 := (Finset.mem_filter.mp hq).2
    _ = (K / 2) ^ 2 := by rw [← hK2]; ring

/-- The far range `|q| > 2|k|` with a shell majorant that telescopes. -/
private lemma latticeConv_far {N : ℕ} [NeZero N] (k : Site N) (g h : ℕ → ℝ) (f : Site N → ℝ)
    (hg : ∀ j, 0 ≤ g j) (hh : ∀ j, 0 ≤ h j) (hf : ∀ q : Site N, f q ≤ g (lattice_shell q))
    (htel : ∀ j : ℕ, 1 ≤ j → 8 * (j : ℝ) * g j ≤ h j - h (j + 1)) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 * freqSq k < (m : ℝ) ^ 2 ∧
      ∑ q ∈ Finset.univ.filter (fun q : Site N => 4 * freqSq k < freqSq q), f q ≤ h m := by
  have hk := latticeFreq_nonneg k
  set L := Real.sqrt (2 * freqSq k) with hL
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L ^ 2 = 2 * freqSq k := Real.sq_sqrt (by linarith)
  set m := ⌊L⌋₊ + 1 with hm
  have hLm : L < (m : ℝ) := by
    rw [hm]
    push_cast
    exact Nat.lt_floor_add_one L
  refine ⟨m, by omega, ?_, ?_⟩
  · rw [← hL2]
    exact pow_lt_pow_left₀ hLm hL0 two_ne_zero
  have hT : ∀ q ∈ Finset.univ.filter (fun q : Site N => 4 * freqSq k < freqSq q),
      lattice_shell q ∈ Finset.Ico m (N + 1) := by
    intro q hq
    have h1 := (Finset.mem_filter.mp hq).2
    have h2 := (lattice_shell_bounds q).2
    have h3 : L < (lattice_shell q : ℝ) := by
      have h4 : L ^ 2 < (lattice_shell q : ℝ) ^ 2 := by linarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h4
    have h5 : ⌊L⌋₊ < lattice_shell q := (Nat.floor_lt hL0).mpr h3
    have h6 := lattice_shell_le q
    rw [Finset.mem_Ico]
    omega
  refine (lattice_shell_sum_le _ _ g f (fun j _ => hg j) hT (fun q _ => hf q)).trans ?_
  refine latticeSeries_tail _ h hh m (N + 1) fun j hj => ?_
  have hj1 : 1 ≤ j := by omega
  rw [ite_eq_right (by omega : j ≠ 0)]
  exact htel j hj1

/-- The sum of `⟨q⟩⁻²` over `|q| ≤ |k|/2` is logarithmic. -/
private lemma latticeConv_near_two {N : ℕ} [NeZero N] (k : Site N) :
    ∑ q ∈ Finset.univ.filter (fun q : Site N => freqSq q ≤ freqSq k / 4),
        (1 + freqSq q) ^ (-1 : ℝ) ≤ 22 * Real.log (2 + Real.sqrt (freqSq k)) := by
  set g : ℕ → ℝ := fun j => (1 + (j : ℝ) ^ 2)⁻¹ with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => by positivity
  have hf : ∀ q : Site N, (1 + freqSq q) ^ (-1 : ℝ) ≤ g (lattice_shell q) := by
    intro q
    rw [Real.rpow_neg_one]
    exact inv_anti₀ (by positivity) (by linarith [(lattice_shell_bounds q).1])
  obtain ⟨J, hJ, h⟩ := latticeConv_near k g _ hg0 hf
  refine h.trans ?_
  set K := Real.sqrt (freqSq k)
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hterm : ∀ j ∈ Finset.Ioc 0 J, 8 * (j : ℝ) * g j ≤ 8 * ((j : ℝ))⁻¹ := by
    intro j hj
    have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hj).1
    have h1 : g j ≤ ((j : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hharm : ∑ j ∈ Finset.Ioc 0 J, ((j : ℝ))⁻¹ ≤ 1 + Real.log J := by
    have e : ∑ j ∈ Finset.Ioc 0 J, ((j : ℝ))⁻¹ = (harmonic J : ℝ) := by
      rw [harmonic_eq_sum_Icc, ← Finset.Icc_add_one_left_eq_Ioc]
      push_cast
      rfl
    rw [e]
    exact harmonic_le_one_add_log J
  have hlogJ : Real.log J ≤ Real.log (2 + K) := by
    rcases Nat.eq_zero_or_pos J with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by linarith)
    · exact Real.log_le_log (Nat.cast_pos.mpr h0) (by linarith)
  have hlog2 : Real.log 2 ≤ Real.log (2 + K) := Real.log_le_log two_pos (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hg00 : g 0 = 1 := by simp [hg]
  rw [hg00]
  linarith

/-- The sum of `⟨q⟩^{-3/2}` over `|q| ≤ |k|/2` is at most a multiple of `⟨k⟩^{1/2}`. -/
private lemma latticeConv_near_threeHalves {N : ℕ} [NeZero N] (k : Site N) :
    ∑ q ∈ Finset.univ.filter (fun q : Site N => freqSq q ≤ freqSq k / 4),
        (1 + freqSq q) ^ (-(3 / 4) : ℝ) ≤ 17 * (1 + freqSq k) ^ (1 / 4 : ℝ) := by
  have hk := latticeFreq_nonneg k
  set g : ℕ → ℝ := fun j => (1 + (j : ℝ) ^ 2) ^ (-(3 / 4) : ℝ) with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => Real.rpow_nonneg (by positivity) _
  have hf : ∀ q : Site N, (1 + freqSq q) ^ (-(3 / 4) : ℝ) ≤ g (lattice_shell q) := fun q =>
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [(lattice_shell_bounds q).1]) (by norm_num)
  obtain ⟨J, hJ, h⟩ := latticeConv_near k g _ hg0 hf
  refine h.trans ?_
  have hterm : ∀ j ∈ Finset.Ioc 0 J, 8 * (j : ℝ) * g j ≤ 8 * (Real.sqrt j)⁻¹ := by
    intro j hj
    have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hj).1
    have h1 : g j ≤ (j : ℝ) ^ (-(3 / 2) : ℝ) := by
      have h2 : g j ≤ ((j : ℝ) ^ 2) ^ (-(3 / 4) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      rw [← Real.rpow_natCast_mul hj0.le] at h2
      norm_num at h2 ⊢
      exact h2
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_neg hj0.le]
    congr 1
    nth_rewrite 1 [← Real.rpow_one (j : ℝ)]
    rw [← Real.rpow_add hj0]
    norm_num
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hseries := latticeSeries_inv_sqrt J
  have hquarter : Real.sqrt J ≤ (1 + freqSq k) ^ (1 / 4 : ℝ) := by
    have h1 : Real.sqrt J ≤ Real.sqrt (Real.sqrt (1 + freqSq k)) :=
      Real.sqrt_le_sqrt (hJ.trans (Real.sqrt_le_sqrt (by linarith)))
    rwa [Real.sqrt_eq_rpow (Real.sqrt _), Real.sqrt_eq_rpow (1 + freqSq k),
      ← Real.rpow_mul (by linarith), show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at h1
  have hone : (1 : ℝ) ≤ (1 + freqSq k) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hg00 : g 0 = 1 := by simp [hg]
  rw [hg00]
  linarith

/-- The sum of `⟨q⟩⁻⁴` over `|q| > 2|k|`. -/
private lemma latticeConv_far_two {N : ℕ} [NeZero N] (k : Site N) :
    ∑ q ∈ Finset.univ.filter (fun q : Site N => 4 * freqSq k < freqSq q),
        ((1 + freqSq q) ^ (-1 : ℝ)) ^ 2 ≤ 10 * (1 + freqSq k) ^ (-1 : ℝ) := by
  have hk := latticeFreq_nonneg k
  set g : ℕ → ℝ := fun j => ((1 + (j : ℝ) ^ 2)⁻¹) ^ 2 with hg
  set h : ℕ → ℝ := fun j => 5 / (1 + ((j : ℝ) - 1 / 2) ^ 2) with hh
  have hf : ∀ q : Site N, ((1 + freqSq q) ^ (-1 : ℝ)) ^ 2 ≤ g (lattice_shell q) := by
    intro q
    have hq := latticeFreq_nonneg q
    rw [Real.rpow_neg_one]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith))
      (inv_anti₀ (by positivity) (by linarith [(lattice_shell_bounds q).1])) 2
  have htel : ∀ j : ℕ, 1 ≤ j → 8 * (j : ℝ) * g j ≤ h j - h (j + 1) := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hj2 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ hj1
    simp only [hg, hh, Nat.cast_add, Nat.cast_one]
    have ha : (0 : ℝ) < 1 + ((j : ℝ) - 1 / 2) ^ 2 := by positivity
    have hb : (0 : ℝ) < 1 + ((j : ℝ) + 1 - 1 / 2) ^ 2 := by positivity
    have hc : (0 : ℝ) < (1 + (j : ℝ) ^ 2) ^ 2 := by positivity
    rw [div_sub_div _ _ ha.ne' hb.ne', inv_pow, ← div_eq_mul_inv,
      div_le_div_iff₀ hc (mul_pos ha hb)]
    have key : 8 * ((1 + ((j : ℝ) - 1 / 2) ^ 2) * (1 + ((j : ℝ) + 1 - 1 / 2) ^ 2)) ≤
        10 * (1 + (j : ℝ) ^ 2) ^ 2 := by
      nlinarith
    have := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ j by positivity)
    nlinarith
  obtain ⟨m, hm1, hm2, hsum⟩ := latticeConv_far k g h _ (fun j => sq_nonneg _)
    (fun j => by positivity) hf htel
  refine hsum.trans ?_
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hquarter : (m : ℝ) ^ 2 / 4 ≤ ((m : ℝ) - 1 / 2) ^ 2 := by
    nlinarith
  rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  simp only [hh]
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  linarith

/-- The sum of `⟨q⟩⁻³` over `|q| > 2|k|`. -/
private lemma latticeConv_far_threeHalves {N : ℕ} [NeZero N] (k : Site N) :
    ∑ q ∈ Finset.univ.filter (fun q : Site N => 4 * freqSq k < freqSq q),
        ((1 + freqSq q) ^ (-(3 / 4) : ℝ)) ^ 2 ≤ 17 * (1 + freqSq k) ^ (-(1 / 2) : ℝ) := by
  have hk := latticeFreq_nonneg k
  have hpow : ∀ x : ℝ, 0 < x → (x ^ (-(3 / 4) : ℝ)) ^ 2 = (Real.sqrt x ^ 3)⁻¹ := by
    intro x hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le,
      ← Real.rpow_neg hx.le]
    norm_num
  set g : ℕ → ℝ := fun j => (Real.sqrt (1 + (j : ℝ) ^ 2) ^ 3)⁻¹ with hg
  set h : ℕ → ℝ := fun j => 12 / Real.sqrt (1 + ((j : ℝ) - 1 / 2) ^ 2) with hh
  have hf : ∀ q : Site N, ((1 + freqSq q) ^ (-(3 / 4) : ℝ)) ^ 2 ≤ g (lattice_shell q) := by
    intro q
    have hq := latticeFreq_nonneg q
    rw [hpow _ (by linarith)]
    refine inv_anti₀ (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3) ?_
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (by linarith [(lattice_shell_bounds q).1])) 3
  have htel : ∀ j : ℕ, 1 ≤ j → 8 * (j : ℝ) * g j ≤ h j - h (j + 1) := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hj2 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ hj1
    simp only [hg, hh, Nat.cast_add, Nat.cast_one]
    set a := Real.sqrt (1 + ((j : ℝ) - 1 / 2) ^ 2) with haa
    set b := Real.sqrt (1 + ((j : ℝ) + 1 - 1 / 2) ^ 2) with hbb
    set c := Real.sqrt (1 + (j : ℝ) ^ 2) with hcc
    have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have ha2 : a ^ 2 = 1 + ((j : ℝ) - 1 / 2) ^ 2 := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = 1 + ((j : ℝ) + 1 - 1 / 2) ^ 2 := Real.sq_sqrt (by positivity)
    have hc2 : c ^ 2 = 1 + (j : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
    have hdiff : (b - a) * (a + b) = 2 * j := by linear_combination hb2 - ha2
    have hab : a * b ≤ 5 / 4 * c ^ 2 := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, mul_pow, ha2, hb2, hc2]
      nlinarith
    have hsum : a + b ≤ 11 / 5 * c := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
      refine h2.trans ?_
      rw [mul_pow, ha2, hb2, hc2]
      nlinarith
    have hprod : a * b * (a + b) ≤ 3 * c ^ 3 := by
      have h1 := mul_le_mul hab hsum (by positivity) (by positivity)
      have h2 : (0 : ℝ) ≤ c ^ 3 := by positivity
      nlinarith
    have hR : 12 / a - 12 / b = 12 * (2 * (j : ℝ)) / (a * b * (a + b)) := by
      have hab0 : a + b ≠ 0 := by positivity
      rw [← hdiff]
      field_simp
    rw [hR, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 8 * j by positivity)
    linarith
  obtain ⟨m, hm1, hm2, hsum⟩ := latticeConv_far k g h _ (fun j => by positivity)
    (fun j => by positivity) hf htel
  refine hsum.trans ?_
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hquarter : (m : ℝ) ^ 2 / 4 ≤ ((m : ℝ) - 1 / 2) ^ 2 := by
    nlinarith
  have hx : (0 : ℝ) < 1 + freqSq k := by linarith
  rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  simp only [hh]
  have hs : 0 < Real.sqrt (1 + freqSq k) := Real.sqrt_pos.mpr hx
  have ha : 0 < Real.sqrt (1 + ((m : ℝ) - 1 / 2) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ ha hs]
  have h1 : Real.sqrt (1 + freqSq k) ≤
      17 / 12 * Real.sqrt (1 + ((m : ℝ) - 1 / 2) ^ 2) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt (by positivity)]
    nlinarith
  linarith

/-- The convolution in (3.9) [gauge:wick]. -/
theorem latticeConv_two : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (k : Site N),
    ∑ q : Site N, 1 / ((1 + freqSq q) * (1 + freqSq (k - q))) ≤
      C * Real.log (2 + Real.sqrt (freqSq k)) / (1 + freqSq k) := by
  refine ⟨2000, by norm_num, fun N _ k => ?_⟩
  have hk := latticeFreq_nonneg k
  have hsplit := latticeConv_split (s := 1) zero_le_one le_rfl k
  have hnear := latticeConv_near_two k
  have hfar := latticeConv_far_two k
  have hcard := latticeConv_card k
  have e : ∑ q : Site N, 1 / ((1 + freqSq q) * (1 + freqSq (k - q))) =
      ∑ q : Site N, (1 + freqSq q) ^ (-1 : ℝ) * (1 + freqSq (k - q)) ^ (-1 : ℝ) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Real.rpow_neg_one, Real.rpow_neg_one, one_div, mul_inv]
  rw [e]
  refine hsplit.trans ?_
  set x := 1 + freqSq k with hx
  have hx0 : 0 < x := by linarith
  set W := x ^ (-1 : ℝ) with hW
  have hW0 : 0 ≤ W := Real.rpow_nonneg hx0.le _
  have hWx : W * x = 1 := by
    rw [hW, Real.rpow_neg_one, inv_mul_cancel₀ hx0.ne']
  set ℓ := Real.log (2 + Real.sqrt (freqSq k)) with hℓ
  have hℓ2 : Real.log 2 ≤ ℓ :=
    Real.log_le_log two_pos (by linarith [Real.sqrt_nonneg (freqSq k)])
  have hℓ1 : 1 ≤ 2 * ℓ := by linarith [Real.log_two_gt_d9]
  have hR : 2000 * ℓ / x = 2000 * ℓ * W := by
    rw [hW, Real.rpow_neg_one, div_eq_mul_inv]
  rw [hR]
  have h1 := mul_le_mul_of_nonneg_left hnear (show 0 ≤ 2 * (4 * W) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg (4 * W))
  have h3 : 32 * x * (4 * W) ^ 2 = 512 * W := by
    linear_combination (512 * W) * hWx
  have h4 := mul_le_mul_of_nonneg_left hℓ1 hW0
  have h5 : 0 ≤ W * ℓ := mul_nonneg hW0 (by linarith)
  linarith

/-- The convolution with exponents `3/2` in the proof of Lemma 12 [gauge:product]. -/
theorem latticeConv_threeHalves : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (k : Site N),
    ∑ q : Site N, (1 + freqSq q) ^ (-(3 / 4) : ℝ) * (1 + freqSq (k - q)) ^ (-(3 / 4) : ℝ) ≤
      C * (1 + freqSq k) ^ (-(1 / 2) : ℝ) := by
  refine ⟨1000, by norm_num, fun N _ k => ?_⟩
  have hk := latticeFreq_nonneg k
  have hsplit := latticeConv_split (s := 3 / 4) (by norm_num) (by norm_num) k
  have hnear := latticeConv_near_threeHalves k
  have hfar := latticeConv_far_threeHalves k
  have hcard := latticeConv_card k
  refine hsplit.trans ?_
  set x := 1 + freqSq k with hx
  have hx0 : 0 < x := by linarith
  set W := x ^ (-(3 / 4) : ℝ) with hW
  set V := x ^ (-(1 / 2) : ℝ) with hV
  have hW0 : 0 ≤ W := Real.rpow_nonneg hx0.le _
  have hV0 : 0 ≤ V := Real.rpow_nonneg hx0.le _
  have hWq : W * x ^ (1 / 4 : ℝ) = V := by
    rw [hW, hV, ← Real.rpow_add hx0]
    norm_num
  have hWx : W ^ 2 * x = V := by
    rw [hW, hV, sq, ← Real.rpow_add hx0, ← Real.rpow_add_one hx0.ne']
    norm_num
  have h1 := mul_le_mul_of_nonneg_left hnear (show 0 ≤ 2 * (4 * W) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg (4 * W))
  have h3 : 2 * (4 * W) * (17 * x ^ (1 / 4 : ℝ)) = 136 * V := by
    linear_combination 136 * hWq
  have h4 : 32 * x * (4 * W) ^ 2 = 512 * V := by
    linear_combination 512 * hWx
  linarith

/-! ### Weighted sums -/

/-- Summability of `⟨k⟩^{-2-2θ} log(2 + |k|)`, used after (3.9) [gauge:wick]. -/
theorem latticeSum_log {θ : ℝ} (hθ : 0 < θ) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N],
    ∑ k : Site N, (1 + freqSq k) ^ (-(1 + θ)) * Real.log (2 + Real.sqrt (freqSq k)) ≤ C := by
  set A := Real.log 4 + 1 / θ with hA
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hθ' : (0 : ℝ) < 1 / θ := one_div_pos.mpr hθ
  have hA0 : 0 < A := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 + 8 * A * (1 + 1 / θ), ?_, fun N _ => ?_⟩
  · have : 0 < 8 * A * (1 + 1 / θ) := mul_pos (by linarith) (by linarith)
    linarith
  set g : ℕ → ℝ := fun j => if j = 0 then Real.log 2 else A * (j : ℝ) ^ (-(2 + θ)) with hg
  have hg0 : ∀ j, 0 ≤ g j := by
    intro j
    simp only [hg]
    split_ifs
    exacts [hlog2.le, mul_nonneg hA0.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hf : ∀ k : Site N,
      (1 + freqSq k) ^ (-(1 + θ)) * Real.log (2 + Real.sqrt (freqSq k)) ≤
        g (lattice_shell k) := by
    intro k
    obtain ⟨h1, h2⟩ := lattice_shell_bounds k
    have hk := latticeFreq_nonneg k
    simp only [hg]
    set j := lattice_shell k
    split_ifs with h
    · rw [h, Nat.cast_zero] at h2
      have h0 : freqSq k = 0 := le_antisymm (by linarith) hk
      simp [h0]
    · have hj : (1 : ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero h
      have hj0 : (0 : ℝ) < j := by linarith
      have hw : (1 + freqSq k) ^ (-(1 + θ)) ≤ (j : ℝ) ^ (-(2 + 2 * θ)) := by
        refine (Real.rpow_le_rpow_of_nonpos (pow_pos hj0 2) (by linarith)
          (by linarith)).trans (le_of_eq ?_)
        rw [← Real.rpow_natCast_mul hj0.le]
        congr 1
        push_cast
        ring
      have hsqrt : Real.sqrt (freqSq k) ≤ 2 * j := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [Real.sq_sqrt hk]
        nlinarith
      have hlog : Real.log (2 + Real.sqrt (freqSq k)) ≤ A * (j : ℝ) ^ θ := by
        have h3 : Real.log (2 + Real.sqrt (freqSq k)) ≤ Real.log 4 + Real.log j := by
          rw [← Real.log_mul (by norm_num) hj0.ne']
          exact Real.log_le_log (by positivity) (by linarith)
        have h4 := Real.log_le_rpow_div hj0.le hθ
        have h5 : 1 ≤ (j : ℝ) ^ θ := Real.one_le_rpow hj hθ.le
        have h6 := le_mul_of_one_le_right hlog4 h5
        have e : A * (j : ℝ) ^ θ = Real.log 4 * (j : ℝ) ^ θ + (j : ℝ) ^ θ / θ := by
          rw [hA]
          ring
        linarith
      have hl0 : 0 ≤ Real.log (2 + Real.sqrt (freqSq k)) :=
        Real.log_nonneg (by linarith [Real.sqrt_nonneg (freqSq k)])
      refine (mul_le_mul hw hlog hl0 (Real.rpow_nonneg hj0.le _)).trans (le_of_eq ?_)
      rw [mul_left_comm, ← Real.rpow_add hj0]
      congr 2
      ring
  refine (lattice_shell_sum_disc _ N g _ hg0 (fun k _ => lattice_shell_le k)
    (fun k _ => hf k)).trans ?_
  have hterm : ∀ j ∈ Finset.Ioc 0 N,
      8 * (j : ℝ) * g j = 8 * A * (j : ℝ) ^ (-(1 + θ)) := by
    intro j hj
    have hj1 := (Finset.mem_Ioc.mp hj).1
    have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
    simp only [hg, ite_eq_right hj1.ne']
    rw [show -(1 + θ) = -(2 + θ) + 1 by ring, Real.rpow_add_one hj0.ne']
    ring
  have hg00 : g 0 = Real.log 2 := by simp [hg]
  rw [hg00, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left (latticeSeries_rpow hθ N)
    (show 0 ≤ 8 * A by linarith)
  linarith

/-! ### The increment sum -/

/-- The representative of a difference has the size of the periodic distance. -/
private lemma latticeDist_valMinAbs {N : ℕ} [NeZero N] (a b : ZMod N) :
    (a - b).valMinAbs.natAbs = cyclicDist a b := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, show b - a = -(a - b) by ring, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- `|e_k(x) - e_k(y)| ≤ min(2, 13 j r)` for `k` on the shell `j` and `x`, `y` at distance `r`. -/
private lemma latticePhase_sub_le {N : ℕ} [NeZero N] (k x y : Site N) :
    ‖phase N k x - phase N k y‖ ≤ 2 ∧
      ‖phase N k x - phase N k y‖ ≤ 13 * (lattice_shell k : ℝ) * gridDist x y := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set z : ℤ := k.1.valMinAbs * (x.1 - y.1).valMinAbs + k.2.valMinAbs * (x.2 - y.2).valMinAbs
    with hz
  set θ : ℝ := 2 * Real.pi * z / N with hθ
  have hchar : ∀ u : Site N, ‖phase N k u‖ = 1 := by
    intro u
    simp only [phase, norm_mul, AddChar.norm_apply, mul_one]
  have hadd : ∀ u v : Site N, phase N k (u + v) = phase N k u * phase N k v := by
    intro u v
    simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
    ring
  have hmul : phase N k x = phase N k y * phase N k (x - y) := by
    rw [← hadd, add_sub_cancel]
  have hexp : phase N k (x - y) = Complex.exp (Complex.I * (θ : ℂ)) := by
    have hcast : k.1 * (x.1 - y.1) + k.2 * (x.2 - y.2) = (z : ZMod N) := by
      rw [hz]
      push_cast [ZMod.coe_valMinAbs]
      ring
    rw [phase, Prod.fst_sub, Prod.snd_sub, ← AddChar.map_add_eq_mul, hcast, ZMod.stdAddChar_coe]
    congr 1
    rw [hθ]
    push_cast
    ring
  have hnorm : ‖phase N k x - phase N k y‖ = ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := by
    rw [hmul, hexp, ← mul_sub_one, norm_mul, hchar, one_mul]
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [hchar, hchar]
    norm_num
  rw [hnorm]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  have hd1 : (x.1 - y.1).valMinAbs.natAbs ≤ torusDist x y := by
    rw [latticeDist_valMinAbs]
    exact le_max_left _ _
  have hd2 : (x.2 - y.2).valMinAbs.natAbs ≤ torusDist x y := by
    rw [latticeDist_valMinAbs]
    exact le_max_right _ _
  have hzle : z.natAbs ≤ 2 * lattice_shell k * torusDist x y := by
    have h1 : (k.1.valMinAbs * (x.1 - y.1).valMinAbs).natAbs ≤
        lattice_shell k * torusDist x y := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (le_max_left _ _) hd1
    have h2 : (k.2.valMinAbs * (x.2 - y.2).valMinAbs).natAbs ≤
        lattice_shell k * torusDist x y := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (le_max_right _ _) hd2
    rw [hz, two_mul, add_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 h2)
  have hzr : |(z : ℝ)| ≤ 2 * lattice_shell k * torusDist x y := by
    have h : (z.natAbs : ℝ) ≤ ((2 * lattice_shell k * torusDist x y : ℕ) : ℝ) := by
      exact_mod_cast hzle
    rw [Nat.cast_natAbs, Int.cast_abs] at h
    exact_mod_cast h
  have hθabs : ‖θ‖ = 2 * Real.pi * |(z : ℝ)| / N := by
    rw [Real.norm_eq_abs, hθ, abs_div, abs_mul, abs_of_pos Real.two_pi_pos,
      abs_of_pos hN]
  rw [hθabs, gridDist, mul_div_assoc', div_le_div_iff_of_pos_right hN]
  have hpi : Real.pi ≤ 3.15 := Real.pi_lt_d2.le
  have h1 := mul_le_mul_of_nonneg_left hzr Real.two_pi_pos.le
  have h2 : (0 : ℝ) ≤ lattice_shell k * torusDist x y := by positivity
  have h3 := mul_le_mul_of_nonneg_right hpi h2
  linarith

/-- The increment variance in the proof of Lemma 11 [gauge:fields], at distance `r`:
`Σ ⟨k⟩⁻⁴ |e_k(x) - e_k(y)|² ≤ C r^{7/4}`. -/
theorem latticeSum_increment : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (x y : Site N),
    ∑ k : Site N, ((1 + freqSq k) ^ 2)⁻¹ * ‖phase N k x - phase N k y‖ ^ 2 ≤
      C * gridDist x y ^ (7 / 4 : ℝ) := by
  refine ⟨30000, by norm_num, fun N _ x y => ?_⟩
  set r := gridDist x y with hr
  have hr0 : 0 ≤ r := by
    rw [hr, gridDist]
    positivity
  set R := r ^ (7 / 4 : ℝ) with hR
  have hR0 : 0 ≤ R := Real.rpow_nonneg hr0 _
  set g : ℕ → ℝ := fun j => 676 * R * ((j : ℝ) ^ (7 / 4 : ℝ) * ((j : ℝ) ^ 4)⁻¹) with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => by
    have : (0 : ℝ) ≤ (j : ℝ) ^ (7 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    positivity
  have hf : ∀ k : Site N, ((1 + freqSq k) ^ 2)⁻¹ * ‖phase N k x - phase N k y‖ ^ 2 ≤
      g (lattice_shell k) := by
    intro k
    obtain ⟨h2, ht⟩ := latticePhase_sub_le k x y
    rw [← hr] at ht
    have hsq := (lattice_shell_bounds k).1
    have hk := latticeFreq_nonneg k
    simp only [hg]
    set j := lattice_shell k
    set d := ‖phase N k x - phase N k y‖ with hd
    have hd0 : 0 ≤ d := norm_nonneg _
    rcases Nat.eq_zero_or_pos j with hj | hj
    · have hd' : d = 0 := by
        rw [hj, Nat.cast_zero, mul_zero, zero_mul] at ht
        exact le_antisymm ht hd0
      have h74 : (7 / 4 : ℝ) ≠ 0 := by norm_num
      simp [hd', hj, Real.zero_rpow h74]
    have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    set t := 13 * (j : ℝ) * r with htdef
    have ht0 : 0 ≤ t := by positivity
    have hdt : d ^ 2 ≤ 4 * t ^ (7 / 4 : ℝ) := by
      rcases le_total t 1 with h1 | h1
      · have h3 : d ^ 2 ≤ t ^ (2 : ℝ) := by
          rw [Real.rpow_two]
          exact pow_le_pow_left₀ hd0 ht 2
        have h4 : t ^ (2 : ℝ) ≤ t ^ (7 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' ht0 h1 (by norm_num) (by norm_num)
        have h5 : 0 ≤ t ^ (7 / 4 : ℝ) := Real.rpow_nonneg ht0 _
        linarith
      · have h3 : d ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hd0 h2 2
        have h4 : 1 ≤ t ^ (7 / 4 : ℝ) := Real.one_le_rpow h1 (by norm_num)
        linarith
    have htpow : t ^ (7 / 4 : ℝ) ≤ 169 * ((j : ℝ) ^ (7 / 4 : ℝ) * R) := by
      have h13 : (13 : ℝ) ^ (7 / 4 : ℝ) ≤ 169 := by
        calc (13 : ℝ) ^ (7 / 4 : ℝ) ≤ (13 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 169 := by
              rw [Real.rpow_two]
              norm_num
      rw [htdef, Real.mul_rpow (by positivity) hr0, Real.mul_rpow (by norm_num) hj0.le, ← hR,
        mul_assoc]
      exact mul_le_mul_of_nonneg_right h13
        (mul_nonneg (Real.rpow_nonneg hj0.le _) hR0)
    have hw : ((1 + freqSq k) ^ 2)⁻¹ ≤ ((j : ℝ) ^ 4)⁻¹ := by
      refine inv_anti₀ (pow_pos hj0 4) ?_
      rw [show (j : ℝ) ^ 4 = ((j : ℝ) ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) (by linarith) 2
    have hd2 : d ^ 2 ≤ 676 * R * (j : ℝ) ^ (7 / 4 : ℝ) := by linarith
    refine (mul_le_mul hw hd2 (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  refine (lattice_shell_sum_disc _ N g _ hg0 (fun k _ => lattice_shell_le k)
    (fun k _ => hf k)).trans ?_
  have hterm : ∀ j ∈ Finset.Ioc 0 N,
      8 * (j : ℝ) * g j = 5408 * R * (j : ℝ) ^ (-(1 + 1 / 4) : ℝ) := by
    intro j hj
    have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hj).1
    have e : (j : ℝ) * ((j : ℝ) ^ (7 / 4 : ℝ) * ((j : ℝ) ^ 4)⁻¹) =
        (j : ℝ) ^ (-(1 + 1 / 4) : ℝ) := by
      rw [← Real.rpow_natCast (j : ℝ) 4, ← Real.rpow_neg hj0.le, ← Real.rpow_add hj0]
      nth_rewrite 1 [← Real.rpow_one (j : ℝ)]
      rw [← Real.rpow_add hj0]
      norm_num
    simp only [hg]
    rw [← e]
    ring
  have hg00 : g 0 = 0 := by
    have h74 : (7 / 4 : ℝ) ≠ 0 := by norm_num
    simp [hg, Real.zero_rpow h74]
  rw [hg00, Finset.sum_congr rfl hterm, ← Finset.mul_sum, zero_add]
  have h5 := latticeSeries_rpow (θ := 1 / 4) (by norm_num) N
  have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 5408 * R by positivity)
  linarith

end AndersonEdge
