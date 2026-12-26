module

public import AndersonEdge.Annular.Weight
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The embedding into the fourth norm

(21.4) [eq:W28] for every weight with the counting property of §21.2 [sub:propagate-2], and its two
dual forms.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Annular

open Anderson2D.Fourier (phase)
open MeasureTheory

/-! ### Trigonometric sums on the grid -/

/-- The characters have modulus one. -/
private lemma embed_phase_norm {N : ℕ} [NeZero N] (k x : Site N) : ‖phase N k x‖ = 1 := by
  rw [phase, norm_mul, AddChar.norm_apply, AddChar.norm_apply, one_mul]

/-- The Fourier coefficients of a trigonometric sum are its coefficients. -/
private lemma embed_hat_sum {N : ℕ} [NeZero N] (a : Site N → ℂ) (k : Site N) :
    gridHat (fun x => ∑ j, a j * phase N j x) k = a k := by
  have horth : ∀ j : Site N, ∑ x, star (phase N k x) * phase N j x =
      if j = k then (N : ℂ) ^ 2 else 0 := by
    intro j
    have h : ∀ x : Site N, star (phase N k x) * phase N j x = phase N (j - k) x := by
      intro x
      have e : star (phase N k x) = phase N (-k) x := by
        simp only [← starRingEnd_apply, phase, map_mul, Prod.fst_neg, Prod.snd_neg, neg_mul,
          AddChar.map_neg_eq_conj]
      rw [e, sub_eq_neg_add]
      simp only [phase, Prod.fst_add, Prod.snd_add, add_mul, AddChar.map_add_eq_mul]
      ring
    simp only [h, Anderson2D.Fourier.phase_sum, sub_eq_zero]
  have hN : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have e : ∑ x, star (phase N k x) * ∑ j, a j * phase N j x = a k * (N : ℂ) ^ 2 := by
    simp only [Finset.mul_sum, mul_left_comm (star _)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  rw [gridHat, e, mul_comm (a k), inv_mul_cancel_left₀ hN]

/-- Parseval for a trigonometric sum. -/
private lemma embed_mass {N : ℕ} [NeZero N] (a : Site N → ℂ) :
    ∑ x, ‖∑ j, a j * phase N j x‖ ^ 2 = (N : ℝ) ^ 2 * ∑ k, ‖a k‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h := gridHat_parseval (N := N) (fun x => ∑ j, a j * phase N j x)
  simp only [embed_hat_sum, gridMass] at h
  rw [h, mul_inv_cancel_left₀ (pow_ne_zero 2 hN)]

/-- Parseval for the pairing of a trigonometric sum with a function. -/
private lemma embed_pairing {N : ℕ} [NeZero N] (a : Site N → ℂ) (f : Site N → ℂ) :
    ∑ x, star (∑ k, a k * phase N k x) * f x = (N : ℂ) ^ 2 * ∑ k, star (a k) * gridHat f k := by
  have hN : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hf : ∀ k, (N : ℂ) ^ 2 * gridHat f k = ∑ x, star (phase N k x) * f x := fun k => by
    rw [gridHat, mul_inv_cancel_left₀ hN]
  calc ∑ x, star (∑ k, a k * phase N k x) * f x
      = ∑ x, ∑ k, star (a k) * (star (phase N k x) * f x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [star_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by rw [star_mul', mul_assoc]
    _ = ∑ k, star (a k) * ((N : ℂ) ^ 2 * gridHat f k) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [hf, Finset.mul_sum]
    _ = (N : ℂ) ^ 2 * ∑ k, star (a k) * gridHat f k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

/-! ### Low frequencies -/

/-- A partial Fourier sum is controlled by the inverse weights over its modes. -/
private lemma embed_low {N : ℕ} [NeZero N] (f : Site N → ℂ) {w : Site N → ℝ} (hw : ∀ k, 0 < w k)
    (S : Finset (Site N)) (x : Site N) :
    ‖∑ k ∈ S, gridHat f k * phase N k x‖ ^ 2 ≤
      (∑ k ∈ S, (w k)⁻¹) * ∑ k, w k * ‖gridHat f k‖ ^ 2 := by
  have h1 : ‖∑ k ∈ S, gridHat f k * phase N k x‖ ≤ ∑ k ∈ S, ‖gridHat f k‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, embed_phase_norm, mul_one]
  have h2 : (∑ k ∈ S, ‖gridHat f k‖) ^ 2 ≤
      (∑ k ∈ S, (w k)⁻¹) * ∑ k ∈ S, w k * ‖gridHat f k‖ ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun k _ => (inv_pos.mpr (hw k)).le)
      (fun k _ => mul_nonneg (hw k).le (sq_nonneg _)) fun k _ => ?_
    rw [inv_mul_cancel_left₀ (hw k).ne']
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun k _ => (inv_pos.mpr (hw k)).le)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
    mul_nonneg (hw k).le (sq_nonneg _)

/-- The inverse weights of a set of `n` modes sum to at most `2 √A R √n`, by the counting property
of §21.2 [sub:propagate-2]. -/
private lemma embed_rank {N : ℕ} [NeZero N] {A R : ℝ} (hA : 0 < A) (hR : 0 < R)
    {w : Site N → ℝ} (h : CountWeight A R w) (S : Finset (Site N)) :
    ∑ k ∈ S, (w k)⁻¹ ≤ 2 * (Real.sqrt A * R) * Real.sqrt S.card := by
  have hw : ∀ k, 0 < w k := fun k => (inv_pos.mpr (mul_pos hA hR)).trans_le (h.lower k)
  induction S using Finset.induction_on_max_value w with
  | empty => simp
  | insert a S ha hmax ih =>
    have hB : 0 < Real.sqrt A * R := mul_pos (Real.sqrt_pos.mpr hA) hR
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hcard : ((S.card + 1 : ℕ) : ℝ) ≤ (Real.sqrt A * R * w a) ^ 2 := by
      have h1 : (insert a S).card ≤ (Finset.univ.filter fun k => w k ≤ w a).card := by
        refine Finset.card_le_card fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact le_rfl
        · exact hmax k hk
      rw [Finset.card_insert_of_notMem ha] at h1
      refine (Nat.cast_le.mpr h1).trans ((h.count (w a) (hw a)).trans ?_)
      rw [mul_pow, mul_pow, Real.sq_sqrt hA.le]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    rw [Nat.cast_add, Nat.cast_one] at hcard ⊢
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hs0 : 0 < Real.sqrt (S.card + 1) := Real.sqrt_pos.mpr (by linarith)
    have hs : Real.sqrt (S.card + 1) ≤ Real.sqrt A * R * w a :=
      (Real.sqrt_le_left (mul_pos hB (hw a)).le).mpr hcard
    have h1 : (w a)⁻¹ ≤ Real.sqrt A * R * (Real.sqrt (S.card + 1))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hs0, inv_mul_le_iff₀ (hw a), mul_comm (w a)]
      exact hs
    have h2 : (Real.sqrt (S.card + 1))⁻¹ + 2 * Real.sqrt S.card ≤
        2 * Real.sqrt (S.card + 1) := by
      have e1 := Real.sq_sqrt hn
      have e2 := Real.sq_sqrt (show (0 : ℝ) ≤ S.card + 1 by linarith)
      have e3 : (Real.sqrt (S.card + 1))⁻¹ ≤
          2 * Real.sqrt (S.card + 1) - 2 * Real.sqrt S.card := by
        rw [inv_le_iff_one_le_mul₀ hs0]
        nlinarith [sq_nonneg (Real.sqrt (S.card + 1) - Real.sqrt S.card)]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hB.le
    linarith

/-- The inverse weights of modes of weight at most `s` sum to at most `2 A R² s`. -/
private lemma embed_inv_sum {N : ℕ} [NeZero N] {A R s : ℝ} (hA : 0 < A) (hR : 0 < R)
    (hs : 0 < s) {w : Site N → ℝ} (h : CountWeight A R w) (S : Finset (Site N))
    (hS : ∀ k ∈ S, w k ≤ s) : ∑ k ∈ S, (w k)⁻¹ ≤ 2 * A * R ^ 2 * s := by
  have hcard : (S.card : ℝ) ≤ (Real.sqrt A * R * s) ^ 2 := by
    have h1 : S.card ≤ (Finset.univ.filter fun k => w k ≤ s).card :=
      Finset.card_le_card fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS k hk⟩
    refine (Nat.cast_le.mpr h1).trans ((h.count s hs).trans ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt hA.le]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have hsqrt : Real.sqrt S.card ≤ Real.sqrt A * R * s :=
    (Real.sqrt_le_left (by positivity)).mpr hcard
  refine (embed_rank hA hR h S).trans ?_
  refine (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans (le_of_eq ?_)
  linear_combination 2 * R ^ 2 * s * Real.sq_sqrt hA.le

/-! ### The integral over the level -/

/-- The fourth norm from the low partial sums: if for every `u > 0` the modes with `c w < u` have
a sum of squared modulus at most `u / 4`, then `Σ |f|⁴` is at most `8 c N² Σ w |f̂|²`. This is the
integral over the level `u` of the bound for the remaining modes. -/
private lemma embed_layer {N : ℕ} [NeZero N] (f : Site N → ℂ) {w : Site N → ℝ}
    (hw : ∀ k, 0 ≤ w k) {c : ℝ} (hc : 0 ≤ c)
    (hlow : ∀ (x : Site N) (u : ℝ), 0 < u →
      ‖∑ k with c * w k < u, gridHat f k * phase N k x‖ ^ 2 ≤ u / 4) :
    ∑ x, ‖f x‖ ^ 4 ≤ 8 * c * ((N : ℝ) ^ 2 * ∑ k, w k * ‖gridHat f k‖ ^ 2) := by
  set M : ℝ := (∑ x, ‖f x‖ ^ 2) + ∑ k, c * w k with hM
  have hcw : ∀ k, 0 ≤ c * w k := fun k => mul_nonneg hc (hw k)
  have hfM : ∀ x, ‖f x‖ ^ 2 ≤ M := fun x =>
    le_add_of_le_of_nonneg
      (Finset.single_le_sum (f := fun x => ‖f x‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ x))
      (Finset.sum_nonneg fun k _ => hcw k)
  have hwM : ∀ k, c * w k ≤ M := fun k =>
    le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.single_le_sum (f := fun k => c * w k) (fun k _ => hcw k) (Finset.mem_univ k))
  set a : ℝ → Site N → ℂ := fun u k => if u ≤ c * w k then gridHat f k else 0 with ha
  set H : ℝ → Site N → ℂ := fun u x => ∑ k, a u k * phase N k x with hH
  have hint : ∀ x, IntervalIntegrable (fun u => 8 * ‖H u x‖ ^ 2) volume 0 M := by
    intro x
    refine (intervalIntegrable_const (c := 8 * (∑ k, ‖gridHat f k‖) ^ 2)).mono_fun' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      refine ((Finset.measurable_sum _ fun k _ => ?_).norm.pow_const 2).const_mul 8
      exact (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
        measurable_const).mul_const _
    · refine Filter.Eventually.of_forall fun u => ?_
      dsimp only
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by norm_num)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, embed_phase_norm, mul_one]
      simp only [ha]
      split_ifs <;> simp
  have hpt : ∀ x, ‖f x‖ ^ 4 ≤ ∫ u in (0 : ℝ)..M, 8 * ‖H u x‖ ^ 2 := by
    intro x
    have h1 : ∫ u in (0 : ℝ)..‖f x‖ ^ 2, 2 * u = ‖f x‖ ^ 4 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    have h2 : ∫ u in (0 : ℝ)..‖f x‖ ^ 2, 2 * u ≤
        ∫ u in (0 : ℝ)..‖f x‖ ^ 2, 8 * ‖H u x‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo (sq_nonneg _)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
        ((hint x).mono_set ?_) fun u hu => ?_
      · rw [Set.uIcc_of_le (sq_nonneg _), Set.uIcc_of_le ((sq_nonneg _).trans (hfM x))]
        exact Set.Icc_subset_Icc_right (hfM x)
      have hsplit : f x = (∑ k with c * w k < u, gridHat f k * phase N k x) + H u x := by
        have e : H u x = ∑ k with ¬ c * w k < u, gridHat f k * phase N k x := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [ha, not_lt, ite_mul, zero_mul]
        rw [e, Finset.sum_filter_add_sum_filter_not, gridHat_inversion]
      have h3 : ‖f x‖ ≤ ‖∑ k with c * w k < u, gridHat f k * phase N k x‖ + ‖H u x‖ :=
        (congrArg norm hsplit).le.trans (norm_add_le _ _)
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      have h5 := hlow x u hu.1
      have h6 := hu.2
      nlinarith [sq_nonneg (‖∑ k with c * w k < u, gridHat f k * phase N k x‖ - ‖H u x‖)]
    refine h1 ▸ h2.trans (intervalIntegral.integral_mono_interval le_rfl (sq_nonneg _) (hfM x)
      (Filter.Eventually.of_forall fun u => ?_) (hint x))
    change (0 : ℝ) ≤ 8 * ‖H u x‖ ^ 2
    positivity
  have hsum : ∀ u, ∑ x, 8 * ‖H u x‖ ^ 2 = ∑ k, {v : ℝ | v ≤ c * w k}.indicator
      (fun _ => 8 * (N : ℝ) ^ 2 * ‖gridHat f k‖ ^ 2) u := by
    intro u
    rw [← Finset.mul_sum, embed_mass, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : u ≤ c * w k
    · rw [Set.indicator_of_mem (show u ∈ {v : ℝ | v ≤ c * w k} from hk)]
      simp [ha, hk]
    · rw [Set.indicator_of_notMem (show u ∉ {v : ℝ | v ≤ c * w k} from hk)]
      simp [ha, hk]
  have hterm : ∀ k, IntervalIntegrable ({v : ℝ | v ≤ c * w k}.indicator
      fun _ => 8 * (N : ℝ) ^ 2 * ‖gridHat f k‖ ^ 2) volume 0 M := by
    intro k
    refine Antitone.intervalIntegrable fun u v huv => ?_
    by_cases hv : v ≤ c * w k
    · rw [Set.indicator_of_mem (show v ∈ {v : ℝ | v ≤ c * w k} from hv),
        Set.indicator_of_mem (show u ∈ {v : ℝ | v ≤ c * w k} from huv.trans hv)]
    · rw [Set.indicator_of_notMem (show v ∉ {v : ℝ | v ≤ c * w k} from hv)]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  calc ∑ x, ‖f x‖ ^ 4 ≤ ∑ x, ∫ u in (0 : ℝ)..M, 8 * ‖H u x‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = ∫ u in (0 : ℝ)..M, ∑ x, 8 * ‖H u x‖ ^ 2 :=
        (intervalIntegral.integral_finsetSum fun x _ => hint x).symm
    _ = ∫ u in (0 : ℝ)..M, ∑ k, {v : ℝ | v ≤ c * w k}.indicator
          (fun _ => 8 * (N : ℝ) ^ 2 * ‖gridHat f k‖ ^ 2) u := by simp only [hsum]
    _ = ∑ k, ∫ u in (0 : ℝ)..M, {v : ℝ | v ≤ c * w k}.indicator
          (fun _ => 8 * (N : ℝ) ^ 2 * ‖gridHat f k‖ ^ 2) u :=
        intervalIntegral.integral_finsetSum fun k _ => hterm k
    _ = ∑ k, c * w k * (8 * (N : ℝ) ^ 2 * ‖gridHat f k‖ ^ 2) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_indicator ⟨hcw k, hwM k⟩, intervalIntegral.integral_const,
          smul_eq_mul, sub_zero]
    _ = 8 * c * ((N : ℝ) ^ 2 * ∑ k, w k * ‖gridHat f k‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

/-! ### The bounds (21.4) and their dual forms -/

/-- (21.4) [eq:W28], first bound, to the fourth power. -/
theorem embed_four {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h : ℝ)
    (w : Site N → ℝ), 0 < h → 1 ≤ h * N → CountWeight A (h * N) w → ∀ f : Site N → ℂ,
      h ^ 2 * ∑ x, ‖f x‖ ^ 4 ≤ C * wForm (h * N) w f ^ 2 := by
  refine ⟨64 * A, by positivity, fun N _ h w hh hR hW f => ?_⟩
  have hR0 : 0 < h * N := lt_of_lt_of_le one_pos hR
  have hw : ∀ k, 0 < w k := fun k => (inv_pos.mpr (mul_pos hA hR0)).trans_le (hW.lower k)
  rw [wForm]
  set S : ℝ := ∑ k, w k * ‖gridHat f k‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (hw k).le (sq_nonneg _)
  have hlow : ∀ (x : Site N) (u : ℝ), 0 < u →
      ‖∑ k with 8 * A * ((h * N) ^ 2 * S) * w k < u, gridHat f k * phase N k x‖ ^ 2 ≤
        u / 4 := by
    intro x u hu
    refine (embed_low f hw _ x).trans ?_
    rw [← hS]
    rcases hS0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      positivity
    have hc : 0 < 8 * A * ((h * N) ^ 2 * S) := by positivity
    have h1 := embed_inv_sum hA hR0 (div_pos hu hc) hW
      (Finset.univ.filter fun k => 8 * A * ((h * N) ^ 2 * S) * w k < u)
      fun k hk => (le_div_iff₀' hc).mpr (Finset.mem_filter.mp hk).2.le
    refine (mul_le_mul_of_nonneg_right h1 hS0).trans (le_of_eq ?_)
    have hh' : h ≠ 0 := hh.ne'
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp
    ring
  have h2 := embed_layer f (fun k => (hw k).le)
    (c := 8 * A * ((h * N) ^ 2 * S)) (by positivity) hlow
  rw [← hS] at h2
  refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg h)).trans (le_of_eq ?_)
  ring

/-- The dual of (21.4) [eq:W28]: the norm of weight `1/w` is at most the norm of exponent `4/3`,
used in §21.5 [sub:propagate-5]. -/
theorem embed_dual {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h : ℝ)
    (w : Site N → ℝ), 0 < h → 1 ≤ h * N → CountWeight A (h * N) w → ∀ f : Site N → ℂ,
      wForm (h * N) (fun k => (w k)⁻¹) f ≤
        C * (h ^ 2 * ∑ x, ‖f x‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC, H⟩ := embed_four hA
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, fun N _ h w hh hR hW f => ?_⟩
  have hR0 : 0 < h * N := lt_of_lt_of_le one_pos hR
  have hw : ∀ k, 0 < w k := fun k => (inv_pos.mpr (mul_pos hA hR0)).trans_le (hW.lower k)
  set a : Site N → ℂ := fun k => (((w k)⁻¹ : ℝ) : ℂ) * gridHat f k with ha
  set g : Site N → ℂ := fun x => ∑ k, a k * phase N k x with hg
  set D := wForm (h * N) (fun k => (w k)⁻¹) f with hD
  have hD0 : 0 ≤ D := mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr (hw k).le) (sq_nonneg _))
  have hgD : wForm (h * N) w g = D := by
    rw [hD, wForm, wForm]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    have hn : ‖a k‖ = (w k)⁻¹ * ‖gridHat f k‖ := by
      rw [ha, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hw k).le)]
    have hk : (w k) ≠ 0 := (hw k).ne'
    rw [hg, embed_hat_sum, hn]
    field_simp
  have hpair : ∑ x, star (g x) * f x =
      (((N : ℝ) ^ 2 * ∑ k, (w k)⁻¹ * ‖gridHat f k‖ ^ 2 : ℝ) : ℂ) := by
    rw [hg, embed_pairing]
    push_cast
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    simp only [ha, star_mul', Complex.star_def, Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal,
      mul_assoc, Complex.conj_mul']
  have hDle : D ≤ h ^ 2 * ∑ x, ‖g x‖ * ‖f x‖ := by
    have h1 : (N : ℝ) ^ 2 * ∑ k, (w k)⁻¹ * ‖gridHat f k‖ ^ 2 ≤ ∑ x, ‖g x‖ * ‖f x‖ := by
      have h0 : 0 ≤ (N : ℝ) ^ 2 * ∑ k, (w k)⁻¹ * ‖gridHat f k‖ ^ 2 :=
        mul_nonneg (sq_nonneg _)
          (Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr (hw k).le) (sq_nonneg _))
      rw [← Real.norm_of_nonneg h0, ← Complex.norm_real, ← hpair]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul, norm_star]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (sq_nonneg h))
    rw [hD, wForm]
    ring
  set X : ℝ := ∑ x, ‖g x‖ ^ 4 with hX
  set Y : ℝ := ∑ x, ‖f x‖ ^ (4 / 3 : ℝ) with hY
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => by positivity
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => by positivity
  have hHol : ∑ x, ‖g x‖ * ‖f x‖ ≤ X ^ ((4 : ℕ) : ℝ)⁻¹ * Y ^ (3 / 4 : ℝ) := by
    have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (p := 4) (q := 4 / 3)
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
      (fun x _ => norm_nonneg (g x)) (fun x _ => norm_nonneg (f x))
    have e1 : ∑ x, ‖g x‖ ^ (4 : ℝ) = X :=
      Finset.sum_congr rfl fun x _ => Real.rpow_natCast ‖g x‖ 4
    have e2 : (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
    have e3 : (1 / (4 / 3) : ℝ) = 3 / 4 := by norm_num
    rwa [e1, e2, e3, ← hY] at h1
  set P : ℝ := h ^ 2 * Y with hP
  have hP0 : 0 ≤ P := mul_nonneg (sq_nonneg _) hY0
  have h4 : D ^ 4 ≤ (h ^ 2 * X) * P ^ 3 := by
    have h1 := pow_le_pow_left₀ hD0
      (hDle.trans (mul_le_mul_of_nonneg_left hHol (sq_nonneg h))) 4
    have e1 : (X ^ ((4 : ℕ) : ℝ)⁻¹) ^ 4 = X := Real.rpow_inv_natCast_pow hX0 four_ne_zero
    have e2 : (Y ^ (3 / 4 : ℝ)) ^ 4 = Y ^ 3 := by
      rw [← Real.rpow_mul_natCast hY0, ← Real.rpow_natCast Y 3]
      norm_num
    rw [mul_pow, mul_pow, e1, e2] at h1
    refine h1.trans (le_of_eq ?_)
    rw [hP]
    ring
  have h5 : D ^ 2 * D ^ 2 ≤ D ^ 2 * (C * P ^ 3) := by
    have h1 : h ^ 2 * X ≤ C * D ^ 2 := hgD ▸ H N h w hh hR hW g
    have h2 := h4.trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg hP0 3))
    linear_combination h2
  have h6 : D ^ 2 ≤ C * P ^ 3 := by
    rcases hD0.eq_or_lt with h0 | h0
    · rw [← h0, zero_pow two_ne_zero]
      exact mul_nonneg hC.le (pow_nonneg hP0 3)
    exact le_of_mul_le_mul_left h5 (pow_pos h0 2)
  have e : (P ^ (3 / 2 : ℝ)) ^ 2 = P ^ 3 := by
    rw [← Real.rpow_mul_natCast hP0, ← Real.rpow_natCast P 3]
    norm_num
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hP0 _)) ?_
  rwa [mul_pow, Real.sq_sqrt hC.le, e]

/-- A potential costs its second norm in the form, by (21.4) [eq:W28]; used for the discrepancy
`z₀` in (21.10) [eq:W32]. -/
theorem embed_potential {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h : ℝ)
    (w : Site N → ℝ), 0 < h → 1 ≤ h * N → CountWeight A (h * N) w → ∀ B : Site N → ℝ,
      FormLe h w B (C * Real.sqrt (h ^ 2 * ∑ x, B x ^ 2)) := by
  obtain ⟨C, hC, H⟩ := embed_four hA
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, fun N _ h w hh hR hW B f g => ?_⟩
  have hR0 : 0 < h * N := lt_of_lt_of_le one_pos hR
  have hw : ∀ k, 0 < w k := fun k => (inv_pos.mpr (mul_pos hA hR0)).trans_le (hW.lower k)
  have hX : ∀ φ : Site N → ℂ, 0 ≤ wForm (h * N) w φ := fun φ => mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun k _ => mul_nonneg (hw k).le (sq_nonneg _))
  have hfour : ∀ φ : Site N → ℂ, h * Real.sqrt (∑ x, ‖φ x‖ ^ 4) ≤
      Real.sqrt C * wForm (h * N) w φ := fun φ => by
    have h1 : Real.sqrt (h ^ 2 * ∑ x, ‖φ x‖ ^ 4) ≤ Real.sqrt C * wForm (h * N) w φ := by
      rw [Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) (hX φ)), mul_pow,
        Real.sq_sqrt hC.le]
      exact H N h w hh hR hW φ
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh.le] at h1
  set F : ℝ := ∑ x, ‖f x‖ ^ 4 with hF
  set G : ℝ := ∑ x, ‖g x‖ ^ 4 with hG
  have hfg : ∑ x, (‖f x‖ * ‖g x‖) ^ 2 ≤ Real.sqrt F * Real.sqrt G := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖f x‖ ^ 2)
      (fun x => ‖g x‖ ^ 2)
    simp only [← pow_mul] at h1
    simp only [mul_pow]
    exact h1
  have h1 : ‖(h : ℂ) ^ 2 * ∑ x, star (f x) * ((B x : ℝ) : ℂ) * g x‖ ≤
      h ^ 2 * (Real.sqrt (∑ x, B x ^ 2) * Real.sqrt (Real.sqrt F * Real.sqrt G)) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h2 : ‖∑ x, star (f x) * ((B x : ℝ) : ℂ) * g x‖ ≤ ∑ x, |B x| * (‖f x‖ * ‖g x‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => le_of_eq ?_)
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
      ring
    have h3 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => |B x|)
      (fun x => ‖f x‖ * ‖g x‖)
    simp only [sq_abs] at h3
    exact h2.trans (h3.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfg)
      (Real.sqrt_nonneg _)))
  have h2 : h * Real.sqrt (Real.sqrt F * Real.sqrt G) ≤
      Real.sqrt C * (Real.sqrt (wForm (h * N) w f) * Real.sqrt (wForm (h * N) w g)) := by
    have e1 : h * Real.sqrt (Real.sqrt F * Real.sqrt G) =
        Real.sqrt ((h * Real.sqrt F) * (h * Real.sqrt G)) := by
      rw [mul_mul_mul_comm, ← sq, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le]
    have e2 : Real.sqrt ((Real.sqrt C * wForm (h * N) w f) * (Real.sqrt C * wForm (h * N) w g)) =
        Real.sqrt C * (Real.sqrt (wForm (h * N) w f) * Real.sqrt (wForm (h * N) w g)) := by
      rw [mul_mul_mul_comm, ← sq, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_mul (hX f)]
    rw [e1, ← e2]
    exact Real.sqrt_le_sqrt (mul_le_mul (hfour f) (hfour g)
      (mul_nonneg hh.le (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (hX f)))
  have e3 : Real.sqrt (h ^ 2 * ∑ x, B x ^ 2) = h * Real.sqrt (∑ x, B x ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh.le]
  refine h1.trans ?_
  rw [e3]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hh.le (Real.sqrt_nonneg (∑ x, B x ^ 2)))
  linear_combination h3

end AndersonEdge.Annular
