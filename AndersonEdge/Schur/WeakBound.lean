module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The weak bound for finite sums of simple poles

The Hilbert-valued weak `(1,1)` bound of §4.3 [ext:3.3] and the fractional moments it gives on
sets of finite length.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

/-! ### Nonnegative residues: the level set is a union of intervals -/

/-- A continuous real function with values of opposite signs at `a ≤ b` vanishes in between. -/
private theorem poles_exists_zero {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h : f a * f b < 0) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact intermediate_value_Ioo' hab hf.continuousOn ⟨h2, h1⟩
  · exact intermediate_value_Ioo hab hf.continuousOn ⟨h1, h2⟩

/-- The equation `∑ B l / (t - s l) = η` after clearing the denominators. -/
private theorem poles_cleared {ι : Type*} [Fintype ι] [DecidableEq ι] (s B : ι → ℝ) (η : ℝ)
    {t : ℝ} (ht : ∀ k, t - s k ≠ 0) :
    η * (∏ k, (t - s k)) - ∑ l, B l * ∏ k ∈ Finset.univ.erase l, (t - s k) =
      (∏ k, (t - s k)) * (η - ∑ l, B l / (t - s l)) := by
  rw [mul_sub, Finset.mul_sum, mul_comm η]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_prod_erase _ (fun k => t - s k) (Finset.mem_univ l)]
  have := ht l
  field_simp

/-- For increasing poles with positive residues, the cleared equation has a root to the right of
each pole and to the left of all later poles. -/
private theorem poles_roots {n : ℕ} {s B : Fin n → ℝ} (hs : StrictMono s) (hB : ∀ i, 0 < B i)
    {η : ℝ} (hη : 0 < η) :
    ∃ x : Fin n → ℝ, (∀ i, s i < x i ∧ ∀ j, i < j → x i < s j) ∧
      ∀ i, η * (∏ k, (x i - s k)) - ∑ l, B l * ∏ k ∈ Finset.univ.erase l, (x i - s k) = 0 := by
  set q : ℝ → ℝ := fun t =>
    η * (∏ k, (t - s k)) - ∑ l, B l * ∏ k ∈ Finset.univ.erase l, (t - s k) with hq
  have hqc : Continuous q := by fun_prop
  have hqs : ∀ i, q (s i) = -(B i * ∏ k ∈ Finset.univ.erase i, (s i - s k)) := by
    intro i
    have h1 : ∏ k, (s i - s k) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    have h2 : ∑ l, B l * ∏ k ∈ Finset.univ.erase l, (s i - s k) =
        B i * ∏ k ∈ Finset.univ.erase i, (s i - s k) := by
      refine Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hl.symm, Finset.mem_univ i⟩) (sub_self _),
        mul_zero]
    simp only [hq, h1, h2, mul_zero, zero_sub]
  have key : ∀ i, ∃ x, q x = 0 ∧ s i < x ∧ ∀ j, i < j → x < s j := by
    intro i
    by_cases hi : (i : ℕ) + 1 < n
    · set j : Fin n := ⟨i + 1, hi⟩ with hj
      have hij : i < j := Fin.lt_def.2 (Nat.lt_succ_self _)
      have hsij : s i < s j := hs hij
      have hT : 0 < ∏ k ∈ (Finset.univ.erase i).erase j, (s i - s k) * (s j - s k) := by
        refine Finset.prod_pos fun k hk => ?_
        obtain ⟨hkj, hk'⟩ := Finset.mem_erase.1 hk
        rcases lt_or_gt_of_ne (Finset.mem_erase.1 hk').1 with h | h
        · exact mul_pos (sub_pos.2 (hs h)) (sub_pos.2 ((hs h).trans hsij))
        · have hjk : j < k := lt_of_le_of_ne (Fin.le_def.2 (Nat.succ_le_of_lt h)) hkj.symm
          exact mul_pos_of_neg_of_neg (sub_neg.2 (hs h)) (sub_neg.2 (hs hjk))
      have hsign : q (s i) * q (s j) < 0 := by
        have e1 : ∏ k ∈ Finset.univ.erase i, (s i - s k) =
            (s i - s j) * ∏ k ∈ (Finset.univ.erase i).erase j, (s i - s k) :=
          (Finset.mul_prod_erase _ (fun k => s i - s k)
            (Finset.mem_erase.2 ⟨hij.ne', Finset.mem_univ j⟩)).symm
        have e2 : ∏ k ∈ Finset.univ.erase j, (s j - s k) =
            (s j - s i) * ∏ k ∈ (Finset.univ.erase i).erase j, (s j - s k) := by
          rw [Finset.erase_right_comm]
          exact (Finset.mul_prod_erase _ (fun k => s j - s k)
            (Finset.mem_erase.2 ⟨hij.ne, Finset.mem_univ i⟩)).symm
        have e3 : q (s i) * q (s j) = -((s j - s i) ^ 2 * (B i * B j *
            ∏ k ∈ (Finset.univ.erase i).erase j, (s i - s k) * (s j - s k))) := by
          rw [hqs, hqs, e1, e2, Finset.prod_mul_distrib]; ring
        rw [e3, neg_lt_zero]
        exact mul_pos (pow_pos (sub_pos.2 hsij) 2) (mul_pos (mul_pos (hB i) (hB j)) hT)
      obtain ⟨x, hx, hx0⟩ := poles_exists_zero hqc hsij.le hsign
      refine ⟨x, hx0, hx.1, fun k hk => hx.2.trans_le (hs.monotone ?_)⟩
      exact Fin.le_def.2 (Nat.succ_le_of_lt hk)
    · have hlast : ∀ k : Fin n, k ≤ i := fun k => Fin.le_def.2 (by omega)
      set S := ∑ l, B l with hS
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => (hB l).le
      set M := s i + S / η + 1 with hM
      have hiM : s i < M := by
        have := div_nonneg hS0 hη.le
        linarith
      have hM0 : ∀ k, 0 < M - s k := fun k => by
        have := hs.monotone (hlast k)
        linarith
      have h1 : ∑ l, B l / (M - s l) ≤ S / (M - s i) := by
        rw [hS, Finset.sum_div]
        refine Finset.sum_le_sum fun l _ => div_le_div_of_nonneg_left (hB l).le (hM0 i) ?_
        have := hs.monotone (hlast l)
        linarith
      have h2 : S / (M - s i) < η := by
        have e : M - s i = S / η + 1 := by rw [hM]; ring
        rw [div_lt_iff₀ (hM0 i), e, mul_add, mul_div_cancel₀ _ hη.ne']
        linarith
      have hqM : 0 < q M := by
        have e : q M = (∏ k, (M - s k)) * (η - ∑ l, B l / (M - s l)) :=
          poles_cleared s B η fun k => (hM0 k).ne'
        rw [e]
        exact mul_pos (Finset.prod_pos fun k _ => hM0 k) (sub_pos.2 (h1.trans_lt h2))
      have hqi : q (s i) < 0 := by
        rw [hqs, neg_lt_zero]
        refine mul_pos (hB i) (Finset.prod_pos fun k hk => sub_pos.2 (hs ?_))
        exact lt_of_le_of_ne (hlast k) (Finset.mem_erase.1 hk).1
      obtain ⟨x, hx, hx0⟩ := poles_exists_zero hqc hiM.le (mul_neg_of_neg_of_pos hqi hqM)
      exact ⟨x, hx0, hx.1, fun k hk => absurd (hlast k) (not_le.2 hk)⟩
  choose x hx0 hx1 hx2 using key
  exact ⟨x, fun i => ⟨hx1 i, hx2 i⟩, hx0⟩

/-- `n` distinct roots factor the cleared polynomial, and the next-to-leading coefficient gives
their sum. -/
private theorem poles_vieta {n : ℕ} (hn : 0 < n) {s B x : Fin n → ℝ} {η : ℝ} (hη : η ≠ 0)
    (hx : Function.Injective x)
    (h0 : ∀ i, η * (∏ k, (x i - s k)) - ∑ l, B l * ∏ k ∈ Finset.univ.erase l, (x i - s k) = 0) :
    (∀ t, η * (∏ k, (t - s k)) - ∑ l, B l * ∏ k ∈ Finset.univ.erase l, (t - s k) =
      η * ∏ k, (t - x k)) ∧ ∑ i, (x i - s i) = η⁻¹ * ∑ i, B i := by
  set P : (Fin n → ℝ) → Polynomial ℝ := fun y => ∏ k, (Polynomial.X - Polynomial.C (y k)) with hP
  set E : Fin n → Polynomial ℝ := fun l =>
    ∏ k ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (s k)) with hE
  set R := Polynomial.C η * P s - (∑ l, Polynomial.C (B l) * E l) - Polynomial.C η * P x with hR
  have hPm : ∀ y, (P y).Monic := fun y => Polynomial.monic_prod_X_sub_C _ _
  have hPd : ∀ y, (P y).natDegree = n := fun y => by
    simp only [hP]
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  have hEm : ∀ l, (E l).Monic := fun l => Polynomial.monic_prod_X_sub_C _ _
  have hEd : ∀ l, (E l).natDegree = n - 1 := fun l => by
    simp only [hE]
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  have hdeg : ∀ (c : ℝ) (p : Polynomial ℝ), (Polynomial.C c * p).degree ≤ p.degree := by
    intro c p
    rw [← Polynomial.smul_eq_C_mul]
    exact Polynomial.degree_smul_le _ _
  have hRd : R.degree < n := by
    have e : R = Polynomial.C η * (P s - P x) - ∑ l, Polynomial.C (B l) * E l := by
      rw [hR]; ring
    rw [e]
    refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · have hds : (P s).degree = n := by
        rw [Polynomial.degree_eq_natDegree (hPm s).ne_zero, hPd]
      have hdx : (P x).degree = n := by
        rw [Polynomial.degree_eq_natDegree (hPm x).ne_zero, hPd]
      refine (hdeg _ _).trans_lt (hds ▸ Polynomial.degree_sub_lt_left (hds.trans hdx.symm)
        (hPm s).ne_zero ?_)
      rw [(hPm s).leadingCoeff, (hPm x).leadingCoeff]
    · refine (Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun l _ => ?_)
      refine (hdeg _ _).trans_lt (Polynomial.degree_le_natDegree.trans_lt ?_)
      rw [hEd]
      exact Nat.cast_lt.2 (by omega)
  have hR0 : R = 0 := by
    by_contra h
    refine h (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero R hx (fun i => ?_) ?_)
    · have hz : ∏ k, (x i - x k) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
      simp only [hR, hP, hE, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_X, hz, mul_zero,
        sub_zero, h0 i]
    · rw [Fintype.card_fin]
      exact (Polynomial.natDegree_lt_iff_degree_lt h).2 hRd
  constructor
  · intro t
    have := congrArg (Polynomial.eval t) hR0
    simp only [hR, hP, hE, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_X,
      Polynomial.eval_zero] at this
    linarith
  · have hPc : ∀ y, (P y).coeff (n - 1) = -∑ k, y k := fun y => by
      have := Polynomial.prod_X_sub_C_coeff_card_pred Finset.univ y
        (by rwa [Finset.card_univ, Fintype.card_fin])
      rwa [Finset.card_univ, Fintype.card_fin] at this
    have hEc : ∀ l, (E l).coeff (n - 1) = 1 := fun l => by
      rw [← hEd l]
      exact (hEm l).coeff_natDegree
    have := congrArg (fun p : Polynomial ℝ => p.coeff (n - 1)) hR0
    simp only [hR, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
      Polynomial.coeff_zero, hPc, hEc, mul_one] at this
    rw [Finset.sum_sub_distrib, eq_inv_mul_iff_mul_eq₀ hη]
    linarith

/-- The identity for distinct poles in increasing order with positive residues. -/
private theorem poles_volume_sorted {n : ℕ} {s B : Fin n → ℝ} (hs : StrictMono s)
    (hB : ∀ i, 0 < B i) {η : ℝ} (hη : 0 < η) :
    volume {t : ℝ | η < ∑ i, B i / (t - s i)} = ENNReal.ofReal (η⁻¹ * ∑ i, B i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [not_lt.2 hη.le]
  obtain ⟨x, hx, h0⟩ := poles_roots hs hB hη
  have hxm : StrictMono x := fun i j hij => ((hx i).2 j hij).trans (hx j).1
  obtain ⟨hid, hsum⟩ := poles_vieta hn hη.ne' hxm.injective h0
  have hset : {t : ℝ | η < ∑ i, B i / (t - s i)} \ Set.range s = ⋃ i, Set.Ioo (s i) (x i) := by
    ext t
    have hpole : ∀ i, t ∈ Set.Ioo (s i) (x i) → t ∉ Set.range s := by
      rintro i hi ⟨k, rfl⟩
      exact lt_asymm ((hx i).2 k (hs.lt_iff_lt.1 hi.1)) hi.2
    have hiff : t ∉ Set.range s →
        (η < ∑ i, B i / (t - s i) ↔ ∏ i, (t - x i) / (t - s i) < 0) := by
      intro ht
      have ht' : ∀ k, t - s k ≠ 0 := fun k => sub_ne_zero.2 fun h => ht ⟨k, h.symm⟩
      have hP : ∏ k, (t - s k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => ht' k
      have e : η - ∑ i, B i / (t - s i) = η * ∏ i, (t - x i) / (t - s i) := by
        rw [Finset.prod_div_distrib, mul_div_assoc', eq_div_iff hP, mul_comm,
          ← poles_cleared s B η ht', hid]
      rw [← sub_neg, e]
      exact ⟨fun h => neg_of_mul_neg_right h hη.le, fun h => mul_neg_of_pos_of_neg hη h⟩
    constructor
    · rintro ⟨h, ht⟩
      rw [Set.mem_ofPred_eq, hiff ht] at h
      obtain ⟨i, hi⟩ : ∃ i, (t - x i) / (t - s i) < 0 := by
        by_contra hc
        push Not at hc
        exact h.not_ge (Finset.prod_nonneg fun i _ => hc i)
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      have := (hx i).1
      rcases div_neg_iff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso; linarith
      · exact ⟨sub_pos.1 h2, sub_neg.1 h1⟩
    · rw [Set.mem_iUnion]
      rintro ⟨j, hj⟩
      have ht := hpole j hj
      refine ⟨(hiff ht).2 ?_, ht⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      refine mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.2 hj.2) (sub_pos.2 hj.1))
        (Finset.prod_pos fun i hi => ?_)
      have h2 := (hx i).1
      rcases lt_or_gt_of_ne (Finset.mem_erase.1 hi).1 with h | h
      · have h1 := (hx i).2 j h
        have := hj.1
        exact div_pos (by linarith) (by linarith)
      · have h1 := (hx j).2 i h
        have := hj.2
        exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hdisj : Pairwise (Function.onFun Disjoint fun i => Set.Ioo (s i) (x i)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Set.disjoint_left.2 fun t hi hj => lt_asymm (hi.2.trans ((hx i).2 j h)) hj.1
    · exact Set.disjoint_left.2 fun t hi hj => lt_asymm (hj.2.trans ((hx j).2 i h)) hi.1
  rw [← measure_sdiff_null ((Set.finite_range s).measure_zero volume), hset,
    measure_iUnion hdisj fun _ => measurableSet_Ioo, tsum_fintype]
  simp only [Real.volume_Ioo]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.2 (hx i).1.le, hsum]

/-- The scalar case with nonnegative residues, where the bound is an identity. -/
theorem poles_volume_eq {ι : Type*} [Fintype ι] {b : ι → ℝ} (hb : ∀ j, 0 ≤ b j) (u : ι → ℝ)
    {η : ℝ} (hη : 0 < η) :
    volume {t : ℝ | η < ∑ j, b j / (t - u j)} = ENNReal.ofReal (η⁻¹ * ∑ j, b j) := by
  classical
  set J := Finset.univ.filter fun j => 0 < b j with hJ
  set S := J.image u with hS
  set s := S.orderEmbOfFin rfl with hs
  set B : Fin S.card → ℝ := fun i => ∑ j ∈ J.filter (fun j => u j = s i), b j with hB
  have hreindex : ∀ g : ℝ → ℝ, ∑ y ∈ S, g y = ∑ i, g (s i) := fun g => by
    have e : Finset.univ.map s.toEmbedding = S := Finset.map_orderEmbOfFin_univ S rfl
    calc ∑ y ∈ S, g y = ∑ y ∈ Finset.univ.map s.toEmbedding, g y := by rw [e]
      _ = ∑ i, g (s i) := Finset.sum_map _ _ _
  have hfib : ∀ f : ι → ℝ, ∑ j ∈ J, f j = ∑ i, ∑ j ∈ J.filter (fun j => u j = s i), f j := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := u)
      (fun j hj => Finset.mem_image_of_mem u hj), hreindex]
  have hF : ∀ t, ∑ j, b j / (t - u j) = ∑ i, B i / (t - s i) := by
    intro t
    rw [← Finset.sum_filter_of_ne (p := fun j => 0 < b j) fun j _ h =>
      (hb j).lt_of_ne fun h0 => h (by rw [← h0, zero_div]), ← hJ, hfib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hB, Finset.sum_div]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
  have hBsum : ∑ i, B i = ∑ j, b j := by
    rw [← hfib, hJ, Finset.sum_filter_of_ne fun j _ h => (hb j).lt_of_ne' h]
  have hBpos : ∀ i, 0 < B i := by
    intro i
    obtain ⟨j, hj, hju⟩ := Finset.mem_image.1 (S.orderEmbOfFin_mem rfl i)
    exact Finset.sum_pos' (fun k _ => hb k)
      ⟨j, Finset.mem_filter.2 ⟨hj, hju⟩, (Finset.mem_filter.1 hj).2⟩
  simp only [hF, ← hBsum]
  exact poles_volume_sorted s.strictMono hBpos hη

/-! ### Real residues -/

/-- The weak bound for real residues, by splitting their signs and reflecting `t`. -/
private theorem poles_real_weak {ι : Type*} [Fintype ι] (a u : ι → ℝ) {η : ℝ} (hη : 0 < η) :
    volume {t : ℝ | η < |∑ j, a j / (t - u j)|} ≤
      ENNReal.ofReal (4 * η⁻¹ * ∑ j, |a j|) := by
  have hpos : ∀ b : ι → ℝ, (∀ j, 0 ≤ b j) →
      volume {t : ℝ | η / 2 < |∑ j, b j / (t - u j)|} ≤
        ENNReal.ofReal (4 * η⁻¹ * ∑ j, b j) := by
    intro b hb
    have hb0 : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => hb j
    have h1 := poles_volume_eq hb u (half_pos hη)
    have h2 : volume {t : ℝ | η / 2 < -∑ j, b j / (t - u j)} =
        ENNReal.ofReal ((η / 2)⁻¹ * ∑ j, b j) := by
      have e : {t : ℝ | η / 2 < -∑ j, b j / (t - u j)} =
          Neg.neg ⁻¹' {t : ℝ | η / 2 < ∑ j, b j / (t - -u j)} := by
        ext t
        have h : ∀ j, b j / (-t - -u j) = -(b j / (t - u j)) := fun j => by
          rw [← neg_sub', div_neg]
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, h, Finset.sum_neg_distrib]
      rw [e, Measure.measure_preimage_neg]
      exact poles_volume_eq hb (fun j => -u j) (half_pos hη)
    have e : {t : ℝ | η / 2 < |∑ j, b j / (t - u j)|} =
        {t : ℝ | η / 2 < ∑ j, b j / (t - u j)} ∪
          {t : ℝ | η / 2 < -∑ j, b j / (t - u j)} := by
      ext t
      simp only [Set.mem_union, Set.mem_ofPred_eq, lt_abs]
    rw [e]
    refine (measure_union_le _ _).trans ?_
    rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [inv_div]; ring
  have hsub : {t : ℝ | η < |∑ j, a j / (t - u j)|} ⊆
      {t : ℝ | η / 2 < |∑ j, max (a j) 0 / (t - u j)|} ∪
        {t : ℝ | η / 2 < |∑ j, max (-a j) 0 / (t - u j)|} := by
    intro t ht
    have e : ∑ j, a j / (t - u j) =
        (∑ j, max (a j) 0 / (t - u j)) - ∑ j, max (-a j) 0 / (t - u j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← sub_div, max_zero_sub_max_neg_zero_eq_self]
    by_contra h
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt, not_lt] at h
    rw [Set.mem_ofPred_eq, e] at ht
    linarith [abs_sub (∑ j, max (a j) 0 / (t - u j)) (∑ j, max (-a j) 0 / (t - u j)), h.1, h.2]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (hpos _ fun j => le_max_right _ _)
    (hpos _ fun j => le_max_right _ _)).trans ?_
  have h1 : 0 ≤ ∑ j, max (a j) 0 := Finset.sum_nonneg fun j _ => le_max_right _ _
  have h2 : 0 ≤ ∑ j, max (-a j) 0 := Finset.sum_nonneg fun j _ => le_max_right _ _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add, ← Finset.sum_add_distrib]
  refine le_of_eq (congrArg _ (congrArg _ (Finset.sum_congr rfl fun j _ => ?_)))
  exact max_zero_add_max_neg_zero_eq_abs_self _

/-- The moments for real residues: the layer-cake formula split at the level `4A/ℓ`. -/
private theorem poles_real_moment {ι : Type*} [Fintype ι] (a u : ι → ℝ) {q : ℝ} (hq : 0 < q)
    (hq' : q < 1) (I : Set ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hI : volume I ≤ ENNReal.ofReal ℓ) :
    ∫⁻ t in I, ENNReal.ofReal (|∑ j, a j / (t - u j)| ^ q) ≤
      ENNReal.ofReal (4 ^ q / (1 - q) * ℓ ^ (1 - q) * (∑ j, |a j|) ^ q) := by
  set A := ∑ j, |a j| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
  rcases hℓ.eq_or_lt with hℓ0 | hℓ0
  · have h : volume I = 0 := by simpa [← hℓ0] using hI
    rw [setLIntegral_measure_zero _ _ h]
    exact zero_le
  rcases hA0.eq_or_lt with hA1 | hA1
  · have ha : ∀ j, a j = 0 := fun j => abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => abs_nonneg (a j)).1 hA1.symm j (Finset.mem_univ j))
    simp [ha, Real.zero_rpow hq.ne']
  set t₀ := 4 * A / ℓ with ht₀
  have ht₀0 : 0 < t₀ := by positivity
  have hq1 : 0 < 1 - q := by linarith
  have hf : Measurable fun t : ℝ => |∑ j, a j / (t - u j)| := by fun_prop
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul _
      (Filter.Eventually.of_forall fun t => abs_nonneg _) hf.aemeasurable hq,
    ← Set.Ioc_union_Ioi_eq_Ioi ht₀0.le,
    lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
  have h1 : ∫⁻ l in Set.Ioc 0 t₀, (volume.restrict I) {t | l < |∑ j, a j / (t - u j)|} *
      ENNReal.ofReal (l ^ (q - 1)) ≤ ENNReal.ofReal (ℓ * (t₀ ^ q / q)) := by
    have hint : IntegrableOn (fun l : ℝ => l ^ (q - 1)) (Set.Ioc 0 t₀) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀0.le).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have hv : ∫ l in Set.Ioc 0 t₀, l ^ (q - 1) = t₀ ^ q / q := by
      rw [← intervalIntegral.integral_of_le ht₀0.le, integral_rpow (Or.inl (by linarith)),
        sub_add_cancel, Real.zero_rpow hq.ne', sub_zero]
    rw [ENNReal.ofReal_mul hℓ, ← hv, ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun l hl => Real.rpow_nonneg hl.1.le _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun l => mul_le_mul' ?_ le_rfl
    exact (measure_mono (Set.subset_univ _)).trans
      ((Measure.restrict_apply_univ I).le.trans hI)
  have h2 : ∫⁻ l in Set.Ioi t₀, (volume.restrict I) {t | l < |∑ j, a j / (t - u j)|} *
      ENNReal.ofReal (l ^ (q - 1)) ≤ ENNReal.ofReal (4 * A * (t₀ ^ (q - 1) / (1 - q))) := by
    have hint : IntegrableOn (fun l : ℝ => l ^ (q - 2)) (Set.Ioi t₀) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) ht₀0
    have hv : ∫ l in Set.Ioi t₀, l ^ (q - 2) = t₀ ^ (q - 1) / (1 - q) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) ht₀0, show q - 2 + 1 = q - 1 by ring,
        show 1 - q = -(q - 1) by ring, div_neg, neg_div]
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * A), ← hv,
      ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioi fun l hl =>
          Real.rpow_nonneg (ht₀0.trans hl).le _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono (by fun_prop) fun l hl => ?_
    have hl0 : 0 < l := ht₀0.trans hl
    refine (mul_le_mul' ((Measure.restrict_le_self _).trans (poles_real_weak a u hl0))
      le_rfl).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      show q - 2 = q - 1 - 1 by ring, Real.rpow_sub_one hl0.ne' (q - 1), ← hA]
    congr 1
    ring
  refine (mul_le_mul' le_rfl (add_le_add h1 h2)).trans (le_of_eq ?_)
  have h3 : 0 ≤ ℓ * (t₀ ^ q / q) := by positivity
  have h4 : 0 ≤ 4 * A * (t₀ ^ (q - 1) / (1 - q)) :=
    mul_nonneg (by positivity) (div_nonneg (by positivity) hq1.le)
  rw [← ENNReal.ofReal_add h3 h4, ← ENNReal.ofReal_mul hq.le]
  congr 1
  have e1 : 4 * A = ℓ * t₀ := by rw [ht₀]; field_simp
  have e2 : t₀ ^ (q - 1) = t₀ ^ q / t₀ := Real.rpow_sub_one ht₀0.ne' q
  have e3 : ℓ * t₀ ^ q = 4 ^ q * ℓ ^ (1 - q) * A ^ q := by
    rw [ht₀, Real.div_rpow (by positivity) hℓ, Real.mul_rpow (by norm_num) hA0,
      Real.rpow_sub hℓ0, Real.rpow_one]
    field_simp
  have e4 : q * (ℓ * (t₀ ^ q / q) + ℓ * t₀ * (t₀ ^ q / t₀ / (1 - q))) =
      ℓ * t₀ ^ q / (1 - q) := by
    field_simp
    ring
  rw [e2, e1, e4, e3]
  ring

/-! ### Gaussian averages -/

/-- The absolute moments of order at most one of a standard normal variable are positive. -/
private theorem poles_gauss_const {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) :
    0 < (∫⁻ x, ENNReal.ofReal (|x| ^ q) ∂gaussianReal 0 1).toReal := by
  refine ENNReal.toReal_pos (pos_iff_ne_zero.1 ?_) (ne_of_lt ?_)
  · rw [lintegral_pos_iff_support (by fun_prop)]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have h0 : gaussianReal 0 1 ({0}ᶜ) = 1 := by
      rw [prob_compl_eq_one_sub (measurableSet_singleton 0), measure_singleton, tsub_zero]
    refine lt_of_lt_of_le (h0 ▸ zero_lt_one) (measure_mono fun x hx => ?_)
    rw [Function.mem_support]
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (abs_pos.2 hx) _)).ne'
  · have hi : Integrable (fun x : ℝ => 1 + |x|) (gaussianReal 0 1) :=
      (integrable_const 1).add ((memLp_id_gaussianReal 1).integrable (by simp)).abs
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_).trans_lt hi.lintegral_lt_top
    rcases le_total |x| 1 with h | h
    · have := Real.rpow_le_one (abs_nonneg x) h hq.le
      linarith [abs_nonneg x]
    · have := Real.rpow_le_rpow_of_exponent_le h hq'
      rw [Real.rpow_one] at this
      linarith

/-- The moment of `⟪v, g⟫` for a standard Gaussian vector `g`. -/
private theorem poles_gauss_moment {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (v : V) {q : ℝ} :
    ∫⁻ g, ENNReal.ofReal (|⟪v, g⟫| ^ q) ∂stdGaussian V =
      ENNReal.ofReal (‖v‖ ^ q) * ∫⁻ x, ENNReal.ofReal (|x| ^ q) ∂gaussianReal 0 1 := by
  have h : (stdGaussian V).map (innerSL ℝ v) = (gaussianReal 0 1).map (‖v‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, gaussianReal_map_const_mul, mul_zero, mul_one,
      innerSL_apply_norm]
    congr 1
    exact Real.toNNReal_of_nonneg (sq_nonneg _)
  have hm : Measurable fun y : ℝ => ENNReal.ofReal (|y| ^ q) := by fun_prop
  calc ∫⁻ g, ENNReal.ofReal (|⟪v, g⟫| ^ q) ∂stdGaussian V
      = ∫⁻ y, ENNReal.ofReal (|y| ^ q) ∂(stdGaussian V).map (innerSL ℝ v) :=
        (lintegral_map hm (innerSL ℝ v).continuous.measurable).symm
    _ = ∫⁻ x, ENNReal.ofReal (|‖v‖ * x| ^ q) ∂gaussianReal 0 1 := by
        rw [h, lintegral_map hm (measurable_const_mul _)]
    _ = _ := by
        rw [← lintegral_const_mul _ hm]
        refine lintegral_congr fun x => ?_
        rw [abs_mul, abs_norm, Real.mul_rpow (norm_nonneg _) (abs_nonneg _),
          ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]

/-- Jensen's inequality for the concave power `q` on a probability space. -/
private theorem poles_jensen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) {q : ℝ} (hq : 0 < q)
    (hq' : q < 1) : ∫⁻ ω, f ω ^ q ∂μ ≤ (∫⁻ ω, f ω ∂μ) ^ q := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (Real.HolderConjugate.inv_inv hq (sub_pos.2 hq') (add_sub_cancel q 1))
    (hf.pow_const q) (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simpa [← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne'] using h

/-! ### Values in a Hilbert space -/

/-- The moment bound in finite dimension, with its constant, by averaging the real case applied to
`⟪F t, g⟫` over a standard Gaussian vector `g`. -/
private theorem poles_moment_fin {q : ℝ} (hq : 0 < q) (hq' : q < 1) {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] (b : ι → V) (u : ι → ℝ) (I : Set ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hI : volume I ≤ ENNReal.ofReal ℓ) :
    ∫⁻ t in I, ENNReal.ofReal (‖∑ j, (t - u j)⁻¹ • b j‖ ^ q) ≤
      ENNReal.ofReal (4 ^ q / (1 - q) *
        (∫⁻ x, ENNReal.ofReal |x| ∂gaussianReal 0 1).toReal ^ q /
        (∫⁻ x, ENNReal.ofReal (|x| ^ q) ∂gaussianReal 0 1).toReal *
        ℓ ^ (1 - q) * (∑ j, ‖b j‖) ^ q) := by
  have hr := poles_gauss_const hq hq'.le
  have hs : 0 < (∫⁻ x, ENNReal.ofReal |x| ∂gaussianReal 0 1).toReal := by
    simpa only [Real.rpow_one] using poles_gauss_const one_pos le_rfl
  set A := ∑ j, ‖b j‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => norm_nonneg _
  set K := 4 ^ q / (1 - q) * ℓ ^ (1 - q) with hK
  have hK0 : 0 ≤ K :=
    mul_nonneg (div_nonneg (by positivity) (by linarith)) (Real.rpow_nonneg hℓ _)
  set F : ℝ → V := fun t => ∑ j, (t - u j)⁻¹ • b j with hF
  have hFm : Measurable F := by fun_prop
  have hg : ∀ g : V, ∫⁻ t in I, ENNReal.ofReal (|⟪F t, g⟫| ^ q) ≤
      ENNReal.ofReal K * ENNReal.ofReal (∑ j, |⟪b j, g⟫|) ^ q := by
    intro g
    have e : ∀ t, ⟪F t, g⟫ = ∑ j, ⟪b j, g⟫ / (t - u j) := fun t => by
      rw [hF, sum_inner]
      exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_left, inv_mul_eq_div]
    simp only [e]
    refine (poles_real_moment _ u hq hq' I hℓ hI).trans_eq ?_
    rw [← hK, ENNReal.ofReal_mul hK0, ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun j _ => abs_nonneg _) hq.le]
  have hJ : ∫⁻ g, ENNReal.ofReal (∑ j, |⟪b j, g⟫|) ^ q ∂stdGaussian V ≤
      ((∫⁻ x, ENNReal.ofReal |x| ∂gaussianReal 0 1) * ENNReal.ofReal A) ^ q := by
    refine (poles_jensen _ (by fun_prop) hq hq').trans (le_of_eq ?_)
    congr 1
    simp only [ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _]
    rw [lintegral_finsetSum _ (by fun_prop), hA,
      ENNReal.ofReal_sum_of_nonneg fun j _ => norm_nonneg _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := poles_gauss_moment (b j) (q := 1)
    simp only [Real.rpow_one] at h
    rw [h, mul_comm]
  have hm : Measurable (Function.uncurry fun (t : ℝ) (g : V) =>
      ENNReal.ofReal (|⟪F t, g⟫| ^ q)) := by fun_prop
  have key : (∫⁻ x, ENNReal.ofReal (|x| ^ q) ∂gaussianReal 0 1) *
      ∫⁻ t in I, ENNReal.ofReal (‖F t‖ ^ q) ≤
      ENNReal.ofReal K *
        ((∫⁻ x, ENNReal.ofReal |x| ∂gaussianReal 0 1) * ENNReal.ofReal A) ^ q := by
    calc _ = ∫⁻ t in I, ∫⁻ g, ENNReal.ofReal (|⟪F t, g⟫| ^ q) ∂stdGaussian V := by
          rw [← lintegral_const_mul _ (by fun_prop)]
          refine lintegral_congr fun t => ?_
          rw [poles_gauss_moment (F t), mul_comm]
      _ = ∫⁻ g, (∫⁻ t in I, ENNReal.ofReal (|⟪F t, g⟫| ^ q)) ∂stdGaussian V :=
          lintegral_lintegral_swap hm.aemeasurable
      _ ≤ ∫⁻ g, ENNReal.ofReal K * ENNReal.ofReal (∑ j, |⟪b j, g⟫|) ^ q ∂stdGaussian V :=
          lintegral_mono hg
      _ = ENNReal.ofReal K * ∫⁻ g, ENNReal.ofReal (∑ j, |⟪b j, g⟫|) ^ q ∂stdGaussian V :=
          lintegral_const_mul _ (by fun_prop)
      _ ≤ _ := mul_le_mul' le_rfl hJ
  have hrtop := (ENNReal.toReal_pos_iff.1 hr).2
  have hstop := (ENNReal.toReal_pos_iff.1 hs).2
  rw [← ENNReal.ofReal_toReal hrtop.ne, ← ENNReal.ofReal_toReal hstop.ne,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hs.le hA0) hq.le,
    ← ENNReal.ofReal_mul hK0] at key
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hr).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_div_of_pos hr] at key
  refine key.trans_eq (congrArg _ ?_)
  rw [Real.mul_rpow hs.le hA0, hK]
  ring

/-- The moment bound with its constant, in any real inner product space: the sum lies in the span
of the residues. -/
private theorem poles_moment_const {q : ℝ} (hq : 0 < q) (hq' : q < 1) {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : ι → E) (u : ι → ℝ) (I : Set ℝ) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hI : volume I ≤ ENNReal.ofReal ℓ) :
    ∫⁻ t in I, ENNReal.ofReal (‖∑ j, (t - u j)⁻¹ • a j‖ ^ q) ≤
      ENNReal.ofReal (4 ^ q / (1 - q) *
        (∫⁻ x, ENNReal.ofReal |x| ∂gaussianReal 0 1).toReal ^ q /
        (∫⁻ x, ENNReal.ofReal (|x| ^ q) ∂gaussianReal 0 1).toReal *
        ℓ ^ (1 - q) * (∑ j, ‖a j‖) ^ q) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range a)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range a)
  let : MeasurableSpace (Submodule.span ℝ (Set.range a)) := borel _
  have : BorelSpace (Submodule.span ℝ (Set.range a)) := ⟨rfl⟩
  let b : ι → Submodule.span ℝ (Set.range a) := fun j =>
    ⟨a j, Submodule.subset_span (Set.mem_range_self j)⟩
  have hnorm : ∀ t, ‖∑ j, (t - u j)⁻¹ • a j‖ = ‖∑ j, (t - u j)⁻¹ • b j‖ := fun t => by
    rw [← Submodule.norm_coe, Submodule.coe_sum]
    rfl
  have hsum : ∑ j, ‖a j‖ = ∑ j, ‖b j‖ := rfl
  simp only [hnorm, hsum]
  exact poles_moment_fin hq hq' b u I hℓ hI

/-- Moments of order `q < 1` over a set of length at most `ℓ`, §4.3 [ext:3.3]. -/
theorem poles_moment_le {q : ℝ} (hq : 0 < q) (hq' : q < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : ι → E)
      (u : ι → ℝ) (I : Set ℝ) (ℓ : ℝ), MeasurableSet I → 0 ≤ ℓ → volume I ≤ ENNReal.ofReal ℓ →
      ∫⁻ t in I, ENNReal.ofReal (‖∑ j, (t - u j)⁻¹ • a j‖ ^ q) ≤
        ENNReal.ofReal (C * ℓ ^ (1 - q) * (∑ j, ‖a j‖) ^ q) := by
  have hr := poles_gauss_const hq hq'.le
  have hs : 0 < (∫⁻ x, ENNReal.ofReal |x| ∂gaussianReal 0 1).toReal := by
    simpa only [Real.rpow_one] using poles_gauss_const one_pos le_rfl
  have h1 : 0 < 1 - q := by linarith
  refine ⟨_, div_pos (mul_pos (div_pos (Real.rpow_pos_of_pos four_pos q) h1)
    (Real.rpow_pos_of_pos hs q)) hr, ?_⟩
  intro ι E _ _ _ a u I ℓ _ hℓ hI
  exact poles_moment_const hq hq' a u I hℓ hI

end AndersonEdge
