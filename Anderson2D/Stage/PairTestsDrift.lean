module

public import Anderson2D.Stage.PairTestsWeight
public import Anderson2D.Stage.CellsJoin

/-!
# The drift in the pair tests

The deterministic part of (14.19) [wa:bounds] of §14.9: the cell blocks of `𝒱` with the full weight,
the weighted drift `C𝒱C` on a pair of rectangles and on a normalized column, the drift without
weight, the frozen coordinates `D_s = R_uR_s^{−1}`, and the two bounds of (14.19) for
`D_sC_sD_s − C_u − Σ Δ D C𝒱C D`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The weighted norms -/

section Norms

variable {c : Site l → ℝ} {p : ℝ}

/-- `‖x‖_{p,c} ≥ 0`. -/
theorem pair_w_nonneg (p : ℝ) (hc : ∀ a, 0 < c a) (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `‖x‖_{p,c}` is monotone in the moduli. -/
theorem pair_w_mono (hp : 0 < p) (hc : ∀ a, 0 < c a) {x y : Site l → ℂ}
    (h : ∀ a, ‖x a‖ ≤ ‖y a‖) : wNorm p c x ≤ wNorm p c y := by
  unfold wNorm
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => mul_nonneg
    (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _))
    (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (h a) hp.le) (Real.rpow_nonneg (hc a).le _))
    (by positivity)

/-- If `|x_a| = t|y_a|`, then `‖x‖_{p,c} = t‖y‖_{p,c}`. -/
theorem pair_w_scale (hp : 0 < p) (hc : ∀ a, 0 < c a) {t : ℝ} (ht : 0 ≤ t) {x y : Site l → ℂ}
    (h : ∀ a, ‖x a‖ = t * ‖y a‖) : wNorm p c x = t * wNorm p c y := by
  unfold wNorm
  have e : ∀ a, c a ^ (1 - p / 2) * ‖x a‖ ^ p = t ^ p * (c a ^ (1 - p / 2) * ‖y a‖ ^ p) :=
    fun a => by rw [h, Real.mul_rpow ht (norm_nonneg _)]; ring
  simp_rw [e]
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg ht _)
    (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)), ← Real.rpow_mul ht, mul_one_div_cancel hp.ne',
    Real.rpow_one]

/-- `‖tx‖_{p,c} = |t|‖x‖_{p,c}`. -/
theorem pair_w_smul (hp : 0 < p) (hc : ∀ a, 0 < c a) (t : ℂ) (x : Site l → ℂ) :
    wNorm p c (t • x) = ‖t‖ * wNorm p c x :=
  pair_w_scale hp hc (norm_nonneg t) fun a => by rw [Pi.smul_apply, smul_eq_mul, norm_mul]

/-- The triangle inequality for `‖·‖_{p,c}`, `p ≥ 1`. -/
theorem pair_w_add (hp : 1 ≤ p) (hc : ∀ a, 0 < c a) (x y : Site l → ℂ) :
    wNorm p c (x + y) ≤ wNorm p c x + wNorm p c y := by
  have hp0 : 0 < p := by linarith
  have e : ∀ z : Site l → ℂ, wNorm p c z =
      (∑ a, (c a ^ (1 / p - 1 / 2) * ‖z a‖) ^ p) ^ (1 / p) := fun z => by
    unfold wNorm
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
    congr 2
    field_simp
  have hk : ∀ (z : Site l → ℂ) a, 0 ≤ c a ^ (1 / p - 1 / 2) * ‖z a‖ := fun z a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)
  rw [e, e, e]
  refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hk _ a) _)
    (Finset.sum_le_sum fun a _ => Real.rpow_le_rpow (hk _ a) ?_ hp0.le) (by positivity))
    (Real.Lp_add_le_of_nonneg Finset.univ hp (fun a _ => hk x a) (fun a _ => hk y a))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (hc a).le _)

/-- The triangle inequality for a finite sum. -/
theorem pair_w_sum (hp : 1 ≤ p) (hc : ∀ a, 0 < c a) {ι : Type*} (s : Finset ι)
    (f : ι → Site l → ℂ) : wNorm p c (∑ i ∈ s, f i) ≤ ∑ i ∈ s, wNorm p c (f i) := by
  classical
  have hp0 : 0 < p := by linarith
  induction s using Finset.induction_on with
  | empty =>
    have h := pair_w_scale (c := c) hp0 hc le_rfl (x := 0) (y := 0) (by simp)
    rw [Finset.sum_empty, Finset.sum_empty]
    exact (h.trans (zero_mul _)).le
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (pair_w_add hp hc _ _).trans (add_le_add le_rfl ih)

/-- `‖x‖²_{2,c} = Σ|x|²`. -/
theorem pair_w_two_sq (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x ^ 2 = ∑ a, ‖x a‖ ^ 2 := by
  have h : wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
    unfold wNorm
    rw [Real.sqrt_eq_rpow]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by norm_num
  rw [h, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)]

/-- `‖x‖⁴_{4,c} = Σ|x|⁴/c`. -/
theorem pair_w_four_pow (hc : ∀ a, 0 < c a) (x : Site l → ℂ) :
    wNorm 4 c x ^ 4 = ∑ a, ‖x a‖ ^ 4 / c a := by
  have h0 : 0 ≤ ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖x a‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  unfold wNorm
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.rpow_neg_one, inv_mul_eq_div]

/-- Hölder's inequality `Σ|x||y| ≤ ‖x‖_{4,c}‖y‖_{4/3,c}`. -/
theorem pair_holder (hc : ∀ a, 0 < c a) (x y : Site l → ℂ) :
    ∑ a, ‖x a‖ * ‖y a‖ ≤ wNorm 4 c x * wNorm (4 / 3) c y := by
  have hpq : (4 : ℝ).HolderConjugate (4 / 3) := by constructor <;> norm_num
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun a => c a ^ (-(1 / 4) : ℝ) * ‖x a‖) (g := fun a => c a ^ (1 / 4 : ℝ) * ‖y a‖)
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
  have e1 : ∀ a, (c a ^ (-(1 / 4) : ℝ) * ‖x a‖) * (c a ^ (1 / 4 : ℝ) * ‖y a‖) =
      ‖x a‖ * ‖y a‖ := fun a => by
    have : c a ^ (-(1 / 4) : ℝ) * c a ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add (hc a)]; norm_num
    linear_combination ‖x a‖ * ‖y a‖ * this
  have e2 : ∀ a, (c a ^ (-(1 / 4) : ℝ) * ‖x a‖) ^ (4 : ℝ) =
      c a ^ (1 - (4 : ℝ) / 2) * ‖x a‖ ^ (4 : ℝ) := fun a => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
    norm_num
  have e3 : ∀ a, (c a ^ (1 / 4 : ℝ) * ‖y a‖) ^ (4 / 3 : ℝ) =
      c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖y a‖ ^ (4 / 3 : ℝ) := fun a => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
    norm_num
  simp only [e1, e2, e3] at h
  exact h

/-- Duality: if `|Σ y_a z_a| ≤ B‖y‖_{4/3,c}` for every `y`, then `‖z‖_{4,c} ≤ B`. -/
theorem pair_dual_four (hc : ∀ a, 0 < c a) (z : Site l → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ y : Site l → ℂ, ‖∑ a, y a * z a‖ ≤ B * wNorm (4 / 3) c y) : wNorm 4 c z ≤ B := by
  set N := wNorm 4 c z with hN
  have hN0 : 0 ≤ N := pair_w_nonneg 4 hc z
  have hN4 : N ^ 4 = ∑ a, ‖z a‖ ^ 4 / c a := pair_w_four_pow hc z
  set y : Site l → ℂ := fun a => ((‖z a‖ ^ 2 / c a : ℝ) : ℂ) * star (z a) with hy
  have h1 : ∑ a, y a * z a = ((N ^ 4 : ℝ) : ℂ) := by
    rw [hN4]; push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hy]
    rw [mul_assoc, Complex.star_def, Complex.conj_mul']
    push_cast; ring
  have hn : ∀ a, ‖y a‖ = ‖z a‖ ^ 3 / c a := fun a => by
    simp only [hy, norm_mul, Complex.norm_real, norm_star]
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hc a).le)]; ring
  have h2 : wNorm (4 / 3) c y = N ^ 3 := by
    have e : ∑ a, c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖y a‖ ^ (4 / 3 : ℝ) = N ^ 4 := by
      rw [hN4]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hca := hc a
      rw [hn, Real.div_rpow (by positivity) hca.le]
      have e1 : (‖z a‖ ^ 3) ^ ((4 : ℝ) / 3) = ‖z a‖ ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      have e2 : c a ^ ((4 : ℝ) / 3) = c a ^ ((1 : ℝ) / 3) * c a := by
        rw [← Real.rpow_add_one hca.ne']; norm_num
      rw [e1, e2, show (1 : ℝ) - 4 / 3 / 2 = 1 / 3 by norm_num]
      have : 0 < c a ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hca _
      field_simp
    unfold wNorm
    rw [e, ← Real.rpow_natCast, ← Real.rpow_mul hN0]
    norm_num
  have h3 := h y
  rw [h1, h2, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
  rcases hN0.eq_or_lt with h0 | h0
  · rwa [← h0]
  · have : N ^ 3 * N ≤ N ^ 3 * B := by linarith [show N ^ 4 = N ^ 3 * N by ring]
    exact le_of_mul_le_mul_left this (by positivity)

/-- The restriction to a set of sites. -/
theorem pair_restr_apply (I : Finset (Site l)) (x : Site l → ℂ) (a : Site l) :
    (restr I *ᵥ x) a = if a ∈ I then x a else 0 := by
  unfold restr
  rw [mulVec_diagonal]
  split_ifs <;> simp

/-- A restriction does not increase `‖·‖_{p,c}`. -/
theorem pair_restr_le (hp : 0 < p) (hc : ∀ a, 0 < c a) (I : Finset (Site l)) (x : Site l → ℂ) :
    wNorm p c (restr I *ᵥ x) ≤ wNorm p c x :=
  pair_w_mono hp hc fun a => by
    rw [pair_restr_apply]; split_ifs
    · exact le_rfl
    · simp

/-- A restriction to a subset does not increase `‖·‖_{p,c}` of a restriction. -/
theorem pair_restr_mono (hp : 0 < p) (hc : ∀ a, 0 < c a) {I I' : Finset (Site l)} (hI : I' ⊆ I)
    (x : Site l → ℂ) : wNorm p c (restr I' *ᵥ x) ≤ wNorm p c (restr I *ᵥ x) :=
  pair_w_mono hp hc fun a => by
    rw [pair_restr_apply, pair_restr_apply]
    by_cases h : a ∈ I'
    · rw [ite_eq_left h, ite_eq_left (hI h)]
    · rw [ite_eq_right h]; simp

/-- Hölder on a set of mass at most `μ`: `‖1_Lx‖_{2} ≤ μ^{1/4}‖x‖_{4,c}`. -/
theorem pair_cell_two (hc : ∀ a, 0 < c a) {L : Finset (Site l)} {μ : ℝ} (hμ : ∑ a ∈ L, c a ≤ μ)
    (x : Site l → ℂ) : wNorm 2 c (restr L *ᵥ x) ≤ μ ^ (1 / 4 : ℝ) * wNorm 4 c x := by
  have hμ0 : 0 ≤ μ := (Finset.sum_nonneg fun a _ => (hc a).le).trans hμ
  have hN := pair_w_nonneg 4 hc x
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [pair_w_two_sq]
  have e1 : ∑ a, ‖(restr L *ᵥ x) a‖ ^ 2 = ∑ a ∈ L, ‖x a‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ L)]
    have h1 : ∑ a ∈ Finset.univ.filter (fun a => ¬ a ∈ L), ‖(restr L *ᵥ x) a‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun a ha => by
        rw [pair_restr_apply, ite_eq_right (Finset.mem_filter.1 ha).2]; simp
    rw [h1, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun a ha => by rw [pair_restr_apply, ite_eq_left ha]
  have h2 : ∑ a ∈ L, ‖x a‖ ^ 2 ≤ Real.sqrt μ * wNorm 4 c x ^ 2 := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt L (fun a => Real.sqrt (c a))
      (fun a => ‖x a‖ ^ 2 / Real.sqrt (c a))
    have e2 : ∀ a, Real.sqrt (c a) * (‖x a‖ ^ 2 / Real.sqrt (c a)) = ‖x a‖ ^ 2 := fun a => by
      have := Real.sqrt_pos.2 (hc a)
      field_simp
    have e3 : ∀ a, (‖x a‖ ^ 2 / Real.sqrt (c a)) ^ 2 = ‖x a‖ ^ 4 / c a := fun a => by
      rw [div_pow, Real.sq_sqrt (hc a).le]; ring
    simp only [e2, e3, Real.sq_sqrt (hc _).le] at h
    refine h.trans (mul_le_mul (Real.sqrt_le_sqrt hμ) ?_ (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
    rw [Real.sqrt_le_left (by positivity), ← pow_mul, pair_w_four_pow hc]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ =>
      div_nonneg (by positivity) (hc a).le
  have e4 : (μ ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt μ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hμ0]; norm_num
  rw [e1, mul_pow, e4]
  exact h2

/-- Hölder on a set of mass at most `μ`: `‖1_Lx‖_{4/3,c} ≤ μ^{1/4}‖1_Lx‖_2`. -/
theorem pair_cell_fourThirds (hc : ∀ a, 0 < c a) {L : Finset (Site l)} {μ : ℝ}
    (hμ : ∑ a ∈ L, c a ≤ μ) (x : Site l → ℂ) :
    wNorm (4 / 3) c (restr L *ᵥ x) ≤ μ ^ (1 / 4 : ℝ) * wNorm 2 c (restr L *ᵥ x) := by
  classical
  have hμ0 : 0 ≤ μ := (Finset.sum_nonneg fun a _ => (hc a).le).trans hμ
  set y := restr L *ᵥ x with hy
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) := by constructor <;> norm_num
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun a => if a ∈ L then c a ^ (1 / 3 : ℝ) else 0) (g := fun a => ‖y a‖ ^ (4 / 3 : ℝ))
    (fun a _ => by split_ifs; exacts [Real.rpow_nonneg (hc a).le _, le_rfl])
    (fun a _ => Real.rpow_nonneg (norm_nonneg _) _)
  have e1 : ∀ a, (if a ∈ L then c a ^ (1 / 3 : ℝ) else 0) * ‖y a‖ ^ (4 / 3 : ℝ) =
      c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖y a‖ ^ (4 / 3 : ℝ) := fun a => by
    by_cases ha : a ∈ L
    · rw [ite_eq_left ha]; norm_num
    · rw [ite_eq_right ha]
      have : y a = 0 := by rw [hy, pair_restr_apply, ite_eq_right ha]
      rw [this, norm_zero, Real.zero_rpow (by norm_num)]; simp
  have e2 : ∑ a, (if a ∈ L then c a ^ (1 / 3 : ℝ) else 0) ^ (3 : ℝ) = ∑ a ∈ L, c a := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ L)]
    have h1 : ∑ a ∈ Finset.univ.filter (fun a => ¬ a ∈ L),
        (if a ∈ L then c a ^ (1 / 3 : ℝ) else 0) ^ (3 : ℝ) = 0 :=
      Finset.sum_eq_zero fun a ha => by
        rw [ite_eq_right (Finset.mem_filter.1 ha).2, Real.zero_rpow (by norm_num)]
    rw [h1, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [ite_eq_left ha, ← Real.rpow_mul (hc a).le]; norm_num
  have e3 : ∀ a, (‖y a‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ‖y a‖ ^ 2 := fun a => by
    rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
  simp only [e1, e2, e3] at h
  have hN := pair_w_nonneg 2 hc y
  have e4 := pair_w_two_sq c y
  have hS : 0 ≤ ∑ a ∈ L, c a := Finset.sum_nonneg fun a _ => (hc a).le
  have h5 : ∑ a, c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖y a‖ ^ (4 / 3 : ℝ) ≤
      μ ^ (1 / 3 : ℝ) * wNorm 2 c y ^ (4 / 3 : ℝ) := by
    refine h.trans (mul_le_mul (Real.rpow_le_rpow hS hμ (by norm_num)) (le_of_eq ?_)
      (by rw [← e4]; positivity) (by positivity))
    rw [← e4, ← Real.rpow_natCast, ← Real.rpow_mul hN]; norm_num
  have h6 := Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => mul_nonneg
    (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) h5
    (by norm_num : (0 : ℝ) ≤ 1 / (4 / 3))
  refine h6.trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hμ0, ← Real.rpow_mul hN]
  norm_num

/-- `MixLe` is monotone in the bound. -/
theorem pair_mix_le {X : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (hc : ∀ a, 0 < c a)
    (h : MixLe c X t) (ht : t ≤ t') : MixLe c X t' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right ht (pair_w_nonneg _ hc x))

/-- The triangle inequality for the mixed norm over a finite sum. -/
theorem pair_mix_sum (hc : ∀ a, 0 < c a) {ι : Type*} (s : Finset ι)
    {X : ι → Matrix (Site l) (Site l) ℂ} {t : ι → ℝ} (h : ∀ i ∈ s, MixLe c (X i) (t i)) :
    MixLe c (∑ i ∈ s, X i) (∑ i ∈ s, t i) := fun x => by
  rw [Matrix.sum_mulVec, Finset.sum_mul]
  exact (pair_w_sum (by norm_num) hc s _).trans (Finset.sum_le_sum fun i hi => h i hi x)

/-- `‖X + Y‖_mix ≤ t + t'`. -/
theorem pair_mix_add (hc : ∀ a, 0 < c a) {X Y : Matrix (Site l) (Site l) ℂ} {t t' : ℝ}
    (h : MixLe c X t) (h' : MixLe c Y t') : MixLe c (X + Y) (t + t') := fun x => by
  rw [Matrix.add_mulVec, add_mul]
  exact (pair_w_add (by norm_num) hc _ _).trans (add_le_add (h x) (h' x))

/-- `‖zX‖_mix ≤ |z|t`. -/
theorem pair_mix_smul (hc : ∀ a, 0 < c a) {X : Matrix (Site l) (Site l) ℂ} {t : ℝ} (z : ℂ)
    (h : MixLe c X t) : MixLe c (z • X) (‖z‖ * t) := fun x => by
  rw [Matrix.smul_mulVec, pair_w_smul (by norm_num) hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)

/-- A bound of `‖1_JX1_I‖_mix` from finite covers of `I` and `J`, §14.9: the admission of new
rectangles splits them into boundedly many smaller pieces. -/
theorem pair_mix_cover (hc : ∀ a, 0 < c a) {ι : Type*} [Fintype ι] {X : Matrix (Site l) (Site l) ℂ}
    {t : ℝ} {I J : Finset (Site l)} {Ip Jp : ι → Finset (Site l)}
    (hI : ∀ x ∈ I, ∃ i, x ∈ Ip i) (hJ : ∀ x ∈ J, ∃ i, x ∈ Jp i)
    (h : ∀ i j, MixLe c (restr (Jp j) * X * restr (Ip i)) t) :
    MixLe c (restr J * X * restr I) ((Fintype.card ι : ℝ) ^ 2 * t) := by
  classical
  choose φ hφ using hI
  choose ψ hψ using hJ
  set Iq : ι → Finset (Site l) := fun i => Finset.univ.filter fun x => ∃ hx : x ∈ I, φ x hx = i
    with hIq
  set Jq : ι → Finset (Site l) := fun i => Finset.univ.filter fun x => ∃ hx : x ∈ J, ψ x hx = i
    with hJq
  have hdec : ∀ (K : Finset (Site l)) (χ : ∀ x ∈ K, ι) (x : Site l → ℂ),
      restr K *ᵥ x = ∑ i, restr (Finset.univ.filter fun x => ∃ hx : x ∈ K, χ x hx = i) *ᵥ x := by
    intro K χ x
    funext a
    rw [Finset.sum_apply]
    simp only [pair_restr_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ha : a ∈ K
    · simp [ha]
    · simp [ha]
  intro x
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hdec J ψ]
  refine (pair_w_sum (by norm_num) hc _ _).trans ?_
  have hx0 := pair_w_nonneg (4 / 3) hc x
  have key : ∀ j, wNorm 4 c (restr (Jq j) *ᵥ (X *ᵥ (restr I *ᵥ x))) ≤
      (Fintype.card ι : ℝ) * (t * wNorm (4 / 3) c x) := by
    intro j
    rw [hdec I φ, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine (pair_w_sum (by norm_num) hc _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
    have hsubJ : Jq j ⊆ Jp j := fun a ha => by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ha).2
      rw [← h2]; exact hψ a h1
    have hsubI : ∀ a ∈ Iq i, a ∈ Ip i := fun a ha => by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ha).2
      rw [← h2]; exact hφ a h1
    have e : restr (Iq i) *ᵥ x = restr (Ip i) *ᵥ (restr (Iq i) *ᵥ x) := by
      funext a
      rw [pair_restr_apply (Ip i), pair_restr_apply]
      by_cases ha : a ∈ Iq i
      · rw [ite_eq_left ha, ite_eq_left (hsubI a ha)]
      · rw [ite_eq_right ha]; simp
    change wNorm 4 c (restr (Jq j) *ᵥ (X *ᵥ (restr (Iq i) *ᵥ x))) ≤ _
    have h1 := h i j (restr (Iq i) *ᵥ x)
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← e] at h1
    have h2 := (pair_restr_mono (by norm_num) hc hsubJ (X *ᵥ (restr (Iq i) *ᵥ x))).trans h1
    have h3 := pair_restr_le (p := 4 / 3) (by norm_num) hc (Iq i) x
    rcases le_or_gt 0 t with ht | ht
    · exact h2.trans (mul_le_mul_of_nonneg_left h3 ht)
    · have h4 : 0 ≤ t * wNorm (4 / 3) c x :=
        (pair_w_nonneg 4 hc _).trans (h i j x)
      have h5 : wNorm (4 / 3) c x = 0 := by nlinarith
      have h6 : wNorm (4 / 3) c (restr (Iq i) *ᵥ x) = 0 :=
        le_antisymm (h3.trans h5.le) (pair_w_nonneg _ hc _)
      rw [h6, mul_zero] at h2
      rw [h5, mul_zero]; exact h2
  calc _ ≤ ∑ _j : ι, (Fintype.card ι : ℝ) * (t * wNorm (4 / 3) c x) :=
        Finset.sum_le_sum fun j _ => key j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Norms

/-! ### The Ward identity and the off-diagonal norms -/

section Ward

variable (d : RespData l)

/-- The Ward identities of a positive solution: `y > 0`, `c > 0`, `C` symmetric,
`C − Cᴴ = 2iCᴴC` and `Σ_b|C_ab|² = Kc_a`. -/
theorem pair_ward (hd : RootState d) :
    (∀ a, 0 < d.y a) ∧ (∀ a, 0 < d.mass a) ∧ (∀ a b, d.C a b = d.C b a) ∧
      d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) ∧
      ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a := by
  obtain ⟨-, hP1, -, -, hmass, -, -⟩ := field_markov d hd
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hsym : ∀ a b, d.C a b = d.C b a := fun a b => by
    have : d.G a b = d.G b a := by
      rw [hG]; exact root_resolvent_symm hH.1 hH.2 hν.1 b a
    simp only [RespData.C, of_apply, this]
    ring
  refine ⟨hy, hmass, hsym, ?_, fun a => ?_⟩
  · have hHs : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
      hH.1.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
    have hGK : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (d.β : ℂ) * d.ν z)) * d.G = 1 := by
      have e : fieldPencil H E d.β d.ν = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
          diagonal (fun z => (d.β : ℂ) * d.ν z) := by
        rw [fieldPencil, ← diagonal_smul]
        rfl
      rw [← e, hG]
      exact mul_nonsing_inv _ hν.1
    have him : ∀ z, ((d.β : ℂ) * d.ν z).im = d.β * d.y z := fun z => Complex.im_ofReal_mul _ _
    have hW := Ward.normalized_resolvent hHs hGK fun z => by
      rw [him]
      exact (mul_pos hβ (hy z)).le
    have hCR : (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) * d.G *
        (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) = d.C := by
      ext a b
      have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
      rw [mul_diagonal, diagonal_mul, him, him, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
      simp only [RespData.C, of_apply]
      push_cast
      linear_combination (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
    simp only [hCR] at hW
    obtain ⟨hcol, -⟩ := hW
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose] at hcol
    ext a b
    rw [Matrix.smul_apply, ← hcol, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · have h1 := hP1 a
    have hma := hmass a
    have e : ∀ b, d.P a b = ‖d.C a b‖ ^ 2 / (d.m * d.mass a) := fun b => by
      have := (hmass b).ne'
      rw [RespData.P, RespData.D]
      field_simp
    simp_rw [e] at h1
    rw [← Finset.sum_div, div_eq_iff (by positivity), one_mul] at h1
    exact h1

variable {d}

/-- `|C_ab|² = Kc_ac_bD_ab`. -/
theorem pair_C_sq (hd : RootState d) (a b : Site l) :
    ‖d.C a b‖ ^ 2 = d.m * d.mass a * (d.mass b * d.D a b) := by
  obtain ⟨-, hc, -⟩ := pair_ward d hd
  have hm := hd.2.1
  have h1 := (hc a).ne'
  have h2 := (hc b).ne'
  rw [RespData.D]
  field_simp

/-- `D` is symmetric and nonnegative. -/
theorem pair_D_symm (hd : RootState d) (a b : Site l) : d.D a b = d.D b a ∧ 0 ≤ d.D a b := by
  obtain ⟨-, hc, hs, -⟩ := pair_ward d hd
  have hm := hd.2.1
  have h1 := hc a
  have h2 := hc b
  unfold RespData.D
  refine ⟨?_, by positivity⟩
  rw [hs a b]; ring

/-- The Ward identity in the mixed norm, §14.9: `‖C‖_mix ≤ A²` gives `‖C‖_{4/3,c→2} ≤ A`. -/
theorem pair_ward_in (hd : RootState d) {A : ℝ} (hA : 0 ≤ A) (h : MixLe d.mass d.C (A ^ 2))
    (x : Site l → ℂ) : wNorm 2 d.mass (d.C *ᵥ x) ≤ A * wNorm (4 / 3) d.mass x := by
  obtain ⟨-, hc, -, hsk, -⟩ := pair_ward d hd
  have hx := pair_w_nonneg (4 / 3) hc x
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [pair_w_two_sq]
  set S := ∑ a, ‖(d.C *ᵥ x) a‖ ^ 2 with hS
  set z := star x ⬝ᵥ (d.C *ᵥ x) with hz
  have hSz : (S : ℂ) = star x ⬝ᵥ ((d.Cᴴ * d.C) *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hS]
    push_cast
    exact Finset.sum_congr rfl fun a _ => by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  have hadj : star x ⬝ᵥ (d.Cᴴ *ᵥ x) = star z := by
    rw [hz, ← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec]
  have him : S = z.im := by
    have e : (2 * Complex.I) * (S : ℂ) = z - star z := by
      rw [hSz, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← hsk, sub_mulVec,
        dotProduct_sub, hadj]
    have e' := congrArg Complex.im e
    simp [Complex.mul_im] at e'
    linarith
  calc S = z.im := him
    _ ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
    _ ≤ ∑ a, ‖(d.C *ᵥ x) a‖ * ‖x a‖ := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => ?_)
        rw [norm_mul, Pi.star_apply, norm_star, mul_comm]
    _ ≤ wNorm 4 d.mass (d.C *ᵥ x) * wNorm (4 / 3) d.mass x := pair_holder hc _ _
    _ ≤ A ^ 2 * wNorm (4 / 3) d.mass x * wNorm (4 / 3) d.mass x :=
        mul_le_mul_of_nonneg_right (h x) hx
    _ = _ := by ring

/-- The dual form, §14.9: `‖C‖_mix ≤ A²` gives `‖C‖_{2→4,c} ≤ A`. -/
theorem pair_ward_out (hd : RootState d) {A : ℝ} (hA : 0 ≤ A) (h : MixLe d.mass d.C (A ^ 2))
    (x : Site l → ℂ) : wNorm 4 d.mass (d.C *ᵥ x) ≤ A * wNorm 2 d.mass x := by
  obtain ⟨-, hc, hs, -⟩ := pair_ward d hd
  have hx := pair_w_nonneg 2 hc x
  refine pair_dual_four hc _ (by positivity) fun y => ?_
  have hT : d.Cᵀ = d.C := by ext a b; rw [transpose_apply, hs]
  have e : ∑ a, y a * (d.C *ᵥ x) a = ∑ a, (d.C *ᵥ y) a * x a := by
    change y ⬝ᵥ (d.C *ᵥ x) = (d.C *ᵥ y) ⬝ᵥ x
    rw [dotProduct_mulVec, ← mulVec_transpose, hT]
  rw [e]
  calc ‖∑ a, (d.C *ᵥ y) a * x a‖ ≤ ∑ a, ‖(d.C *ᵥ y) a‖ * ‖x a‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => norm_mul _ _)
    _ ≤ Real.sqrt (∑ a, ‖(d.C *ᵥ y) a‖ ^ 2) * Real.sqrt (∑ a, ‖x a‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = wNorm 2 d.mass (d.C *ᵥ y) * wNorm 2 d.mass x := by
        rw [← pair_w_two_sq d.mass, ← pair_w_two_sq d.mass, Real.sqrt_sq (pair_w_nonneg 2 hc _),
          Real.sqrt_sq hx]
    _ ≤ A * wNorm (4 / 3) d.mass y * wNorm 2 d.mass x :=
        mul_le_mul_of_nonneg_right (pair_ward_in hd hA h y) hx
    _ = _ := by ring

/-- `‖M‖_{2→2} ≤ t` in the norm `‖·‖_{2,c}`. -/
theorem pair_op_two {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t) (h : OpNormLe M t)
    (hc : ∀ a, 0 < d.mass a) (x : Site l → ℂ) :
    wNorm 2 d.mass (M *ᵥ x) ≤ t * wNorm 2 d.mass x := by
  have hx := pair_w_nonneg 2 hc x
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, pair_w_two_sq, pair_w_two_sq]
  exact h x

/-- The drift without weight, §14.9: with `‖C‖_mix ≤ A²` and `‖𝒱‖ ≤ b₀`,
`‖C𝒱C‖_mix ≤ A²b₀` and `‖C𝒱Ce_x‖_{4,c} ≤ Ab₀√(Kc_x)`. -/
theorem pair_drift_global (hd : RootState d) {A b₀ : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b₀)
    (h : MixLe d.mass d.C (A ^ 2)) (hV : OpNormLe d.Vc b₀) :
    MixLe d.mass (d.C * d.Vc * d.C) (A ^ 2 * b₀) ∧
      ∀ x, wNorm 4 d.mass (fun z => (d.C * d.Vc * d.C) z x) ≤
        A * b₀ * Real.sqrt (d.m * d.mass x) := by
  obtain ⟨-, hc, hs, -, hrow⟩ := pair_ward d hd
  have key : ∀ ψ : Site l → ℂ, wNorm 4 d.mass (d.C *ᵥ (d.Vc *ᵥ ψ)) ≤
      A * (b₀ * wNorm 2 d.mass ψ) := fun ψ =>
    (pair_ward_out hd hA h _).trans (mul_le_mul_of_nonneg_left (pair_op_two hb hV hc ψ) hA)
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    refine (key _).trans ?_
    calc _ ≤ A * (b₀ * (A * wNorm (4 / 3) d.mass x)) := by
          gcongr; exact pair_ward_in hd hA h x
      _ = _ := by ring
  · have e : (fun z => (d.C * d.Vc * d.C) z x) = d.C *ᵥ (d.Vc *ᵥ fun z => d.C z x) := by
      funext z
      rw [mulVec_mulVec, Matrix.mul_apply]; rfl
    have e2 : wNorm 2 d.mass (fun z => d.C z x) = Real.sqrt (d.m * d.mass x) := by
      rw [← hrow x, ← Real.sqrt_sq (pair_w_nonneg 2 hc fun z => d.C z x), pair_w_two_sq]
      congr 1
      exact Finset.sum_congr rfl fun b _ => by rw [hs x b]
    rw [e]
    refine (key _).trans (le_of_eq ?_)
    rw [e2]; ring

end Ward

/-! ### The cells of side at most `ℓ_s` -/

section Cells

/-- The mass of a rectangle of sides at most `ℓ_s` is at most `9/4` when `y ≤ 3/2`. -/
theorem pair_rect_mass (d : RespData l) (hh : 0 < d.h) (hy : ∀ x, 0 ≤ d.y x ∧ d.y x ≤ 3 / 2)
    (x₀ : Site l) {a b : ℕ} (ha : (a : ℝ) ≤ 1 / Real.sqrt d.h)
    (hb : (b : ℝ) ≤ 1 / Real.sqrt d.h) : ∑ x ∈ rect x₀ a b, d.mass x ≤ 9 / 4 := by
  have h1 : ((rect x₀ a b).card : ℝ) ≤ (a : ℝ) * b := by
    have := (Finset.card_image_le (s := Finset.range a ×ˢ Finset.range b)
      (f := fun p : ℕ × ℕ => x₀ + ((p.1 : ZMod l), (p.2 : ZMod l))))
    rw [Finset.card_product, Finset.card_range, Finset.card_range] at this
    exact_mod_cast this
  have h2 : (a : ℝ) * b ≤ 1 / d.h := by
    calc (a : ℝ) * b ≤ 1 / Real.sqrt d.h * (1 / Real.sqrt d.h) := by gcongr
      _ = 1 / d.h := by rw [one_div_mul_one_div, Real.mul_self_sqrt hh.le]
  calc ∑ x ∈ rect x₀ a b, d.mass x ≤ ∑ _x ∈ rect x₀ a b, d.h * (9 / 4) := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ hh.le
        nlinarith [(hy x).1, (hy x).2]
    _ = ((rect x₀ a b).card : ℝ) * (d.h * (9 / 4)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 / d.h * (d.h * (9 / 4)) := by gcongr; exact h1.trans h2
    _ = _ := by field_simp

/-- The cells of §14.9: the geometry of §15.1, and every nonempty cell is a rectangle of sides at
most `ℓ_s`. -/
structure Pair_Cells {κ : Type*} (d : RespData l) (cell : Site l → κ) (Cc : ℝ) : Prop where
  /-- The geometry of §15.1. -/
  geom : CellGeom d cell Cc
  /-- Every nonempty cell is a rectangle of sides at most `ℓ_s`. -/
  rect : ∀ x, ∃ (x₀ : Site l) (a b : ℕ), (a : ℝ) ≤ 1 / Real.sqrt d.h ∧
    (b : ℝ) ≤ 1 / Real.sqrt d.h ∧ pair_cell cell (cell x) = Stage.rect x₀ a b

/-- One arc of the subdivision of a cyclic factor into `p` parts is an interval of at most
`l/p + 1` points. -/
private theorem pair_arc_interval (p : ℕ) (hp : 0 < p) (x : ZMod l) :
    ∃ (lo a : ℕ), (a : ℝ) ≤ l / p + 1 ∧ ∀ y : ZMod l,
      y.val * p / l = x.val * p / l ↔ ∃ j < a, y = (lo : ZMod l) + (j : ZMod l) := by
  classical
  have hl : 0 < l := NeZero.pos l
  set S := (Finset.range l).filter fun n => n * p / l = x.val * p / l with hS
  have hSn : S.Nonempty := ⟨x.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 (ZMod.val_lt x), rfl⟩⟩
  set lo := S.min' hSn
  set hi := S.max' hSn
  have hlo := Finset.mem_filter.1 (S.min'_mem hSn)
  have hhi := Finset.mem_filter.1 (S.max'_mem hSn)
  have hle : lo ≤ hi := S.min'_le _ (S.max'_mem hSn)
  have hhil : hi < l := Finset.mem_range.1 hhi.1
  refine ⟨lo, hi - lo + 1, ?_, fun y => ⟨fun h => ?_, ?_⟩⟩
  · have h1 : (hi - lo) * p < l := by
      have e1 := Nat.div_add_mod (hi * p) l
      have e2 := Nat.mod_lt (hi * p) hl
      have e3 := Nat.div_mul_le_self (lo * p) l
      have e4 : hi * p / l = lo * p / l := hhi.2.trans hlo.2.symm
      rw [e4] at e1
      rw [Nat.sub_mul]
      rw [Nat.mul_comm] at e3
      have : lo * p ≤ hi * p := Nat.mul_le_mul_right p hle
      omega
    have h2 : ((hi - lo : ℕ) : ℝ) * p < l := by exact_mod_cast h1
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have h3 : ((hi - lo : ℕ) : ℝ) ≤ l / p := by rw [le_div_iff₀ hp']; exact h2.le
    push_cast [Nat.cast_add] at h3 ⊢
    linarith
  · have hy : y.val ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (ZMod.val_lt y), h⟩
    have h1 : lo ≤ y.val := S.min'_le _ hy
    have h2 : y.val ≤ hi := S.le_max' _ hy
    refine ⟨y.val - lo, by omega, ?_⟩
    rw [← Nat.cast_add, Nat.add_sub_cancel' h1, ZMod.natCast_zmod_val]
  · rintro ⟨j, hj, rfl⟩
    have h1 : lo + j ≤ hi := by omega
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
    refine le_antisymm ?_ ?_
    · rw [← hhi.2]; exact Nat.div_le_div_right (Nat.mul_le_mul_right p h1)
    · rw [← hlo.2]; exact Nat.div_le_div_right (Nat.mul_le_mul_right p (Nat.le_add_right _ _))

/-- Cells of sides at most `ℓ_s` exist for `24 ≤ ℓ_s ≤ l`, with `C_c = 144`. -/
theorem pair_cells_exist (d : RespData l) (hℓ : 24 ≤ 1 / Real.sqrt d.h)
    (hℓl : 1 / Real.sqrt d.h ≤ l) :
    ∃ p : ℕ, Pair_Cells d (arcCell l p) 144 := by
  have hs0 : 0 < Real.sqrt d.h := by
    rcases (Real.sqrt_nonneg d.h).lt_or_eq with h | h
    · exact h
    · rw [← h] at hℓ; norm_num at hℓ
  set d2 : RespData l := ⟨1, 4 * d.h, 0, fun _ => 0⟩ with hd2
  have hh2 : d2.h = 4 * d.h := by simp [hd2, RespData.h]
  have hs2 : Real.sqrt d2.h = 2 * Real.sqrt d.h := by
    rw [hh2, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hℓ2 : 1 / Real.sqrt d2.h = 1 / Real.sqrt d.h / 2 := by rw [hs2]; field_simp
  have hG := arcCell_geom d2 (by rw [hℓ2]; linarith) (by rw [hℓ2]; linarith)
  set p := ⌈(l : ℝ) * Real.sqrt d2.h⌉₊ with hp
  have hl0 : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have hp0 : 0 < p := Nat.ceil_pos.2 (by rw [hs2]; positivity)
  have hp1 : (l : ℝ) * Real.sqrt d2.h ≤ p := Nat.le_ceil _
  have hside : (l : ℝ) / p + 1 ≤ 1 / Real.sqrt d.h := by
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
    have h1 : (l : ℝ) / p ≤ 1 / Real.sqrt d.h / 2 := by
      rw [← hℓ2, div_le_div_iff₀ hp' (by rw [hs2]; positivity)]; linarith
    linarith
  refine ⟨p, ⟨?_, fun x => ?_⟩⟩
  · unfold CellGeom at hG ⊢
    refine ⟨fun x z hxz => (hG.1 x z hxz).trans ?_, fun x₀ t ht => ?_⟩
    · rw [hs2]
      gcongr
      · norm_num
      · linarith
    · have h := hG.2 x₀ (2 * t) (by positivity)
      have e : 2 * t / Real.sqrt d2.h = t / Real.sqrt d.h := by rw [hs2]; field_simp
      rw [e] at h
      refine h.trans ?_
      nlinarith
  · obtain ⟨lo1, a, ha, h1⟩ := pair_arc_interval p hp0 x.1
    obtain ⟨lo2, b, hb, h2⟩ := pair_arc_interval p hp0 x.2
    refine ⟨((lo1 : ZMod l), (lo2 : ZMod l)), a, b, ha.trans hside, hb.trans hside, ?_⟩
    ext y
    rw [pair_mem_cell]
    simp only [arcCell, Prod.mk.injEq, h1, h2, rect, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨⟨i, hi, e1⟩, j, hj, e2⟩
      exact ⟨i, j, ⟨hi, hj⟩, by ext <;> simp [e1, e2]⟩
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, j, hj, rfl⟩

/-- The resolution of a vector over the cells. -/
theorem pair_cell_decomp {κ : Type*} [DecidableEq κ] (cell : Site l → κ) (x : Site l → ℂ) :
    ∑ i ∈ Finset.univ.image cell, restr (pair_cell cell i) *ᵥ x = x := by
  funext a
  rw [Finset.sum_apply]
  simp only [pair_restr_apply, pair_mem_cell]
  rw [Finset.sum_ite_eq (Finset.univ.image cell) (cell a) fun _ => x a]
  simp

end Cells

/-! ### The parameters of the weight and the states -/

section States

/-- `ρ_xx = 0`. -/
theorem pair_rho_self (d : RespData l) (x : Site l) : d.rho x x = 0 := by
  simp [RespData.rho, torusDist, cyclicDist]

/-- The parameters of the pair weight of §14.9: `δ₁ > 0`, `0 ≤ ζ ≤ 1`, `0 < b < 1`, `k ≥ 5`,
`3^kδ₁ ≤ 1` and `3d'δ₁ ≤ 1` for the cell diameter `d' = 144`. The value `ζ = 0` is the polynomial
weight. -/
structure Pair_Par (δ ζ b : ℝ) (k : ℕ) : Prop where
  /-- `δ₁ > 0`. -/
  δ_pos : 0 < δ
  /-- `ζ ≥ 0`. -/
  ζ_nonneg : 0 ≤ ζ
  /-- `ζ ≤ 1`. -/
  ζ_le : ζ ≤ 1
  /-- `b > 0`. -/
  b_pos : 0 < b
  /-- `b < 1`. -/
  b_lt : b < 1
  /-- `k ≥ 5`. -/
  k_ge : 5 ≤ k
  /-- `3^kδ₁ ≤ 1`. -/
  kδ : (3 : ℝ) ^ k * δ ≤ 1
  /-- `3d'δ₁ ≤ 1` at `d' = 144`. -/
  dδ : 3 * 144 * δ ≤ 1

/-- A state inside a window of §14.9: a positive solution with the gap constant `C₀`, polynomial
sizes in `M`, `1/2 ≤ y ≤ 3/2`, `24 ≤ ℓ_s ≤ l`, the fourth moment
`sup_x∫H₁(ρ_xz)⁵D_xz²dc_z ≤ C_M`, and the pair line (14.18) [wa:pair] for
`W(r) = (δ₁r)^ke^{(δ₁ζr)^b}` with `A ≥ 1`. -/
structure Pair_State (d : RespData l) (C₀ a M δ ζ b : ℝ) (k : ℕ) (CM A : ℝ) : Prop where
  /-- The state is a positive solution. -/
  root : RootState d
  /-- `‖(I − 𝒬)⁻¹‖_{L²(c)} ≤ C₀`. -/
  inv : InvBound d C₀
  /-- `M > 1`. -/
  M_gt : 1 < M
  /-- Polynomial sizes in `M`. -/
  size : PolySize d M a
  /-- `y ≥ 1/2`. -/
  y_ge : ∀ x, 1 / 2 ≤ d.y x
  /-- `y ≤ 3/2`. -/
  y_le : ∀ x, d.y x ≤ 3 / 2
  /-- `ℓ_s ≥ 24`. -/
  ell_ge : 24 ≤ 1 / Real.sqrt d.h
  /-- `ℓ_s ≤ l`. -/
  ell_le : 1 / Real.sqrt d.h ≤ l
  /-- The fourth moment with the weight `H₁⁵`. -/
  moment : ∀ x, ∑ z, d.mass z * pair_H δ ζ b k (d.rho x z) ^ 5 * d.D x z ^ 2 ≤ CM
  /-- The pair line (14.18) [wa:pair]. -/
  line : PairLine d (pair_W δ ζ b k) A
  /-- `A ≥ 1`. -/
  A_ge : 1 ≤ A

variable {d : RespData l} {C₀ a M δ ζ b CM A : ℝ} {k : ℕ}

/-- The pair line is monotone in `A₀`. -/
theorem pair_line_le {w₁ : ℝ → ℝ} {A' : ℝ} (hc : ∀ a, 0 < d.mass a) (hA : 0 ≤ A) (hAA : A ≤ A')
    (h : PairLine d w₁ A) : PairLine d w₁ A' :=
  ⟨pair_mix_le hc h.1 (by gcongr), fun x₀ y₀ a b a' b' h1 h2 h3 h4 =>
    pair_mix_le hc (h.2 x₀ y₀ a b a' b' h1 h2 h3 h4) (Real.rpow_le_rpow hA hAA (by norm_num))⟩

/-- A state with the bound `A` is a state with every larger bound. -/
theorem Pair_State.pair_mono {A' : ℝ} (S : Pair_State d C₀ a M δ ζ b k CM A) (h : A ≤ A') :
    Pair_State d C₀ a M δ ζ b k CM A' :=
  { S with
    line := pair_line_le (pair_ward d S.root).2.1 (by linarith [S.A_ge]) h S.line
    A_ge := S.A_ge.trans h }

/-- The constant of the decay `L₁/H₁ ≤ κ(1+r)^{−4}`. -/
def pair_kap (δ : ℝ) : ℝ := (2 / δ) ^ 5 * Real.exp 1

/-- The elementary consequences: `δ₁ ≤ 1`, `k ≥ 1`, `0 < σ_b < 1`, `κ > 0`. -/
theorem Pair_Par.pair_basic (P : Pair_Par δ ζ b k) :
    δ ≤ 1 ∧ 1 ≤ k ∧ 0 < pair_sig b ∧ pair_sig b < 1 ∧ 0 < pair_kap δ := by
  have h1 := pair_sig_bounds P.b_pos P.b_lt
  have h2 := P.δ_pos
  refine ⟨by linarith [P.dδ], by have := P.k_ge; omega, h1.1, h1.2, by unfold pair_kap; positivity⟩

/-- `L₁(r) ≤ κ(1+r)^{−4}H₁(r)`, §14.9: the shorter legs keep a summable decay. -/
theorem Pair_Par.pair_ratio (P : Pair_Par δ ζ b k) {r : ℝ} (hr : 0 ≤ r) :
    pair_L δ ζ b (pair_sig b) r / pair_H δ ζ b k r ≤ pair_kap δ * (1 / (1 + r) ^ 4) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := P.pair_basic
  have hH := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le hr
  have h := pair_L_decay (k := k) (θ := 1) (p := 4) P.δ_pos h1 P.ζ_nonneg P.ζ_le P.b_pos.le h4.le
    zero_le_one le_rfl (by have := P.k_ge; push_cast; rw [one_mul]; exact_mod_cast this) hr
  rw [Real.rpow_one] at h
  have h0 : (0 : ℝ) < (1 + r) ^ 4 := by positivity
  rw [mul_one_div, div_le_div_iff₀ (by linarith) h0, pair_kap]
  linarith

/-- `L₁ ≥ 1`. -/
theorem Pair_Par.pair_one_le_L (P : Pair_Par δ ζ b k) {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ pair_L δ ζ b (pair_sig b) r := by
  linarith [pair_add_le_L (b := b) P.δ_pos.le P.ζ_nonneg P.pair_basic.2.2.1.le hr]

/-- `1/H₁(r) ≤ κ(1+r)^{−4}`. -/
theorem Pair_Par.pair_inv_H (P : Pair_Par δ ζ b k) {r : ℝ} (hr : 0 ≤ r) :
    1 / pair_H δ ζ b k r ≤ pair_kap δ * (1 / (1 + r) ^ 4) := by
  have hH := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le hr
  exact (div_le_div_of_nonneg_right (P.pair_one_le_L hr) (by linarith)).trans (P.pair_ratio hr)

/-- `H₁` is monotone. -/
theorem Pair_Par.pair_H_mono (P : Pair_Par δ ζ b k) {r t : ℝ} (ht : 0 ≤ t) (h : t ≤ r) :
    pair_H δ ζ b k t ≤ pair_H δ ζ b k r :=
  add_le_add le_rfl (pair_W_mono P.δ_pos.le P.ζ_nonneg P.b_pos.le ht h)

/-- `H₁(0) = 1`. -/
theorem Pair_Par.pair_H_zero (P : Pair_Par δ ζ b k) : pair_H δ ζ b k 0 = 1 := by
  have := P.k_ge
  simp [pair_H, pair_W, zero_pow (show k ≠ 0 by omega)]

/-- `H₁(r + t) ≤ 2κ(C(0) + 1)H₁(r)H₁(t)`. -/
theorem Pair_Par.pair_H_mul (P : Pair_Par δ ζ b k) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    pair_H δ ζ b k (r + t) ≤
      2 * pair_kap δ * (pair_C 0 + 1) * (pair_H δ ζ b k r * pair_H δ ζ b k t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := P.pair_basic
  have h := pair_split_H (d' := 0) P.b_pos P.b_lt.le P.δ_pos.le P.ζ_nonneg P.ζ_le h3.le le_rfl h2
    P.kδ le_rfl (by simp) hr ht
  rw [add_zero] at h
  have key : ∀ {q : ℝ}, 0 ≤ q → pair_L δ ζ b (pair_sig b) q ≤ pair_kap δ * pair_H δ ζ b k q := by
    intro q hq
    have hH := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le hq
    have := P.pair_ratio hq
    rw [div_le_iff₀ (by linarith)] at this
    refine this.trans ?_
    have h6 : 1 / (1 + q) ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
    calc _ ≤ pair_kap δ * 1 * pair_H δ ζ b k q := by gcongr
      _ = _ := by ring
  have hC : 0 ≤ pair_C 0 := by unfold pair_C; positivity
  have hHr := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le hr
  have hHt := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le ht
  refine h.trans ?_
  calc _ ≤ (pair_C 0 + 1) * (pair_H δ ζ b k r * (pair_kap δ * pair_H δ ζ b k t) +
        pair_H δ ζ b k t * (pair_kap δ * pair_H δ ζ b k r)) := by
        gcongr
        · exact key ht
        · exact key hr
    _ = _ := by ring

/-- The size of the fourth moments of a state: `J₀ ≤ C_M` and `h > 0`. -/
theorem Pair_State.pair_J (S : Pair_State d C₀ a M δ ζ b k CM A) (P : Pair_Par δ ζ b k) :
    0 < d.h ∧ d.J 0 ≤ CM ∧ 0 ≤ CM := by
  obtain ⟨hy, hc, -⟩ := pair_ward d S.root
  have hh : 0 < d.h := div_pos S.root.1 S.root.2.1
  have hx : ∀ x, 0 ≤ ∑ b, d.mass b * d.D x b ^ 2 := fun x =>
    Finset.sum_nonneg fun z _ => mul_nonneg (hc z).le (sq_nonneg _)
  have hb : ∀ x, ∑ b, d.mass b * d.D x b ^ 2 ≤ CM := fun x => by
    refine le_trans (Finset.sum_le_sum fun z _ => ?_) (S.moment x)
    have := one_le_pow₀ (n := 5) (pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le
      (pair_rho_nonneg d x z))
    nlinarith [mul_nonneg (hc z).le (sq_nonneg (d.D x z))]
  refine ⟨hh, ?_, (hx 0).trans (hb 0)⟩
  unfold RespData.J
  refine ciSup_le fun x => ?_
  simpa only [mul_zero, pow_zero, mul_one] using hb x

/-- A nonempty cell has diameter at most one in the distance `ρ` and mass at most `9/4`. -/
theorem Pair_State.pair_cell_bounds (S : Pair_State d C₀ a M δ ζ b k CM A)
    {cell : Site l → ℕ × ℕ} (T : Pair_Cells d cell 144) (x : Site l) :
    (∀ u ∈ pair_cell cell (cell x), ∀ z ∈ pair_cell cell (cell x), d.rho u z ≤ 1) ∧
      ∑ z ∈ pair_cell cell (cell x), d.mass z ≤ 9 / 4 := by
  have hh : 0 < d.h := div_pos S.root.1 S.root.2.1
  obtain ⟨x₀, a', b', ha, hb, e⟩ := T.rect x
  rw [e]
  exact ⟨pair_rect_diam d hh x₀ ha hb, pair_rect_mass d hh
    (fun x => ⟨by linarith [S.y_ge x], S.y_le x⟩) x₀ ha hb⟩

/-- `∫(1 + ρ_xz)^{−4}dc_z ≤ 5832`: the geometry of the cells. -/
theorem Pair_State.pair_geom (S : Pair_State d C₀ a M δ ζ b k CM A) (x : Site l) :
    ∑ z, d.mass z * (1 / (1 + d.rho x z) ^ 4) ≤ 5832 := by
  classical
  have hh : 0 < d.h := div_pos S.root.1 S.root.2.1
  obtain ⟨-, hc, -⟩ := pair_ward d S.root
  obtain ⟨p, T⟩ := pair_cells_exist d S.ell_ge S.ell_le
  set cell := arcCell l p
  have hrx : ∀ u ∈ ({x} : Finset (Site l)), ∀ z ∈ ({x} : Finset (Site l)), d.rho u z ≤ 1 := by
    intro u hu z hz
    rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hz, pair_rho_self]
    exact zero_le_one
  have hsum := pair_cell_sum d (by norm_num : (0 : ℝ) ≤ 144) T.geom hh
    (Finset.singleton_nonempty x) hrx
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image cell)
    (g := cell) (fun z _ => Finset.mem_image_of_mem _ (Finset.mem_univ z))]
  calc _ ≤ ∑ i ∈ Finset.univ.image cell,
        9 / 4 * (1 / (1 + rhoPair d {x} (pair_cell cell i)) ^ 4) := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hi
        have h0 := pair_rhoPair_nonneg d {x} (pair_cell cell (cell w))
        have hm := (S.pair_cell_bounds T w).2
        have e : Finset.univ.filter (fun z => cell z = cell w) = pair_cell cell (cell w) := by
          ext z; simp [pair_mem_cell]
        rw [e]
        calc _ ≤ ∑ z ∈ pair_cell cell (cell w),
              d.mass z * (1 / (1 + rhoPair d {x} (pair_cell cell (cell w))) ^ 4) := by
              refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (hc z).le
              have := pair_rhoPair_le d (Finset.mem_singleton_self x) hz
              gcongr
          _ = (∑ z ∈ pair_cell cell (cell w), d.mass z) *
              (1 / (1 + rhoPair d {x} (pair_cell cell (cell w))) ^ 4) := by
              rw [Finset.sum_mul]
          _ ≤ _ := by gcongr
    _ ≤ 9 / 4 * (18 * 144) := by rw [← Finset.mul_sum]; gcongr
    _ = _ := by norm_num

/-- The constant of the weighted second moment. -/
def pair_M2 (δ CM : ℝ) : ℝ := CM + 5832 * pair_kap δ

/-- `∫H₁(ρ_xz)²D_xz dc_z ≤ C`, §14.9: the weighted second moments from the fourth moments. -/
theorem Pair_State.pair_second (S : Pair_State d C₀ a M δ ζ b k CM A) (P : Pair_Par δ ζ b k)
    (x : Site l) :
    ∑ z, d.mass z * (pair_H δ ζ b k (d.rho x z) ^ 2 * d.D x z) ≤ pair_M2 δ CM := by
  obtain ⟨-, hc, -⟩ := pair_ward d S.root
  have hκ := P.pair_basic.2.2.2.2
  calc _ ≤ ∑ z, (d.mass z * pair_H δ ζ b k (d.rho x z) ^ 5 * d.D x z ^ 2 +
        pair_kap δ * (d.mass z * (1 / (1 + d.rho x z) ^ 4))) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have hr := pair_rho_nonneg d x z
        have hH := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le hr
        have hi := P.pair_inv_H hr
        set H := pair_H δ ζ b k (d.rho x z)
        have hD := (pair_D_symm S.root x z).2
        have h1 : H ^ 2 * d.D x z ≤ H ^ 5 * d.D x z ^ 2 + 1 / H := by
          have h2 : 0 ≤ (H ^ 3 * d.D x z - 1) ^ 2 + H ^ 3 * d.D x z := by positivity
          have h3 : H ^ 5 * d.D x z ^ 2 + 1 / H - H ^ 2 * d.D x z =
              ((H ^ 3 * d.D x z - 1) ^ 2 + H ^ 3 * d.D x z) / H := by
            have : H ≠ 0 := by positivity
            field_simp; ring
          have : 0 ≤ ((H ^ 3 * d.D x z - 1) ^ 2 + H ^ 3 * d.D x z) / H := by positivity
          linarith
        have := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl hi)) (hc z).le
        linarith
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, pair_M2]
        have := mul_le_mul_of_nonneg_left (S.pair_geom x) hκ.le
        linarith [S.moment x]

/-- `Σ_z H₁(ρ_xz)²|C_xz|² ≤ C·Kc_x`: the weighted row norms. -/
theorem Pair_State.pair_row (S : Pair_State d C₀ a M δ ζ b k CM A) (P : Pair_Par δ ζ b k)
    (x : Site l) :
    ∑ z, pair_H δ ζ b k (d.rho x z) ^ 2 * ‖d.C z x‖ ^ 2 ≤
      pair_M2 δ CM * (d.m * d.mass x) := by
  obtain ⟨-, hc, hs, -⟩ := pair_ward d S.root
  have hm := S.root.2.1
  have hx := hc x
  calc _ = d.m * d.mass x *
        ∑ z, d.mass z * (pair_H δ ζ b k (d.rho x z) ^ 2 * d.D x z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hs z x, pair_C_sq S.root]; ring
    _ ≤ d.m * d.mass x * pair_M2 δ CM := by gcongr; exact S.pair_second P x
    _ = _ := by ring

end States

/-! ### The cell blocks of `𝒱` -/

section Blocks

/-- §14.9, the `𝒱` blocks: on cells of sides at most `ℓ_s`,
`H₁(ρ_{L'L})‖1_L𝒱1_{L'}‖ ≤ C(1 + log M)/√K`, and `‖𝒱‖ ≤ C(1 + log M)/√K`. The constant depends on
the gap constant, the size exponent, `δ₁` and the fourth moment only. -/
theorem pair_V_block (C₀ a δ CM : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (M ζ b : ℝ) (k : ℕ) (A : ℝ),
      Pair_Par δ ζ b k → Pair_State d C₀ a M δ ζ b k CM A →
      (∀ f : Site l → ℂ, wNorm 2 d.mass (d.Vc *ᵥ f) ≤
        C * (1 + Real.log M) / Real.sqrt d.m * wNorm 2 d.mass f) ∧
      ∀ (cell : Site l → ℕ × ℕ) (u w : Site l) (f : Site l → ℂ),
        pair_H δ ζ b k (rhoPair d (pair_cell cell (cell w)) (pair_cell cell (cell u))) *
          wNorm 2 d.mass (restr (pair_cell cell (cell u)) *ᵥ
            (d.Vc *ᵥ (restr (pair_cell cell (cell w)) *ᵥ f))) ≤
        C * (1 + Real.log M) / Real.sqrt d.m *
          wNorm 2 d.mass (restr (pair_cell cell (cell w)) *ᵥ f) := by
  obtain ⟨C, hC, hW⟩ := warm_inverse C₀ a hC₀ ha
  set q := 2 * pair_kap δ * (pair_C 0 + 1) with hq
  set Aw := 1 + |q| * Real.sqrt |pair_M2 δ CM| with hAw
  have hAw1 : 1 ≤ Aw := by rw [hAw]; nlinarith [abs_nonneg q, Real.sqrt_nonneg |pair_M2 δ CM|]
  refine ⟨(C * Real.sqrt |CM| + C * Aw * Real.sqrt |CM|) + 1, by positivity, ?_⟩
  intro l _ d M ζ b k A P S
  obtain ⟨hy, hc, hs, -, hrow⟩ := pair_ward d S.root
  obtain ⟨hh, hJ, hCM⟩ := S.pair_J P
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := id S.root
  obtain ⟨-, -, -, -, -, hv, hB⟩ := hW l H E M d hH.1 hH.2 hβ hm S.M_gt hν hG S.inv S.size
  have hlog : 0 < Real.log M := Real.log_pos S.M_gt
  have hsm : 0 < Real.sqrt d.m := Real.sqrt_pos.2 hm
  have hsJ : Real.sqrt (d.J 0 / d.m) ≤ Real.sqrt |CM| / Real.sqrt d.m := by
    rw [← Real.sqrt_div' _ hm.le]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hJ.trans (le_abs_self _)) hm.le)
  have hM2 : 0 ≤ pair_M2 δ CM := by
    have := P.pair_basic.2.2.2.2
    unfold pair_M2; positivity
  -- the diagonal part
  have hdiag : ∀ f : Site l → ℂ, wNorm 2 d.mass (diagonal d.v *ᵥ f) ≤
      C * Real.sqrt |CM| * (1 + Real.log M) / Real.sqrt d.m * wNorm 2 d.mass f := by
    intro f
    have ht : 0 ≤ C * Real.sqrt |CM| * (1 + Real.log M) / Real.sqrt d.m := by positivity
    have := pair_w_mono (p := 2) (by norm_num) hc (x := diagonal d.v *ᵥ f)
      (y := ((C * Real.sqrt |CM| * (1 + Real.log M) / Real.sqrt d.m : ℝ) : ℂ) • f) fun z => by
        rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht]
        refine mul_le_mul_of_nonneg_right ((hv z).trans ?_) (norm_nonneg _)
        calc _ ≤ C * (1 + Real.log M) * (Real.sqrt |CM| / Real.sqrt d.m) := by gcongr
          _ = _ := by ring
    refine this.trans (le_of_eq ?_)
    rw [pair_w_smul (by norm_num) hc, Complex.norm_real, Real.norm_of_nonneg ht]
  -- the weighted bound of `𝓑`
  have hBw : ∀ (w : Site l → ℝ), (∀ x, 1 ≤ w x) →
      (∀ x y, w y ≤ q * (w x * pair_H δ ζ b k (d.rho x y))) → ∀ f : Site l → ℂ,
      wNorm 2 d.mass (fun x => (w x : ℂ) * (d.B *ᵥ fun y => f y / w y) x) ≤
        C * Aw * Real.sqrt |CM| * (1 + Real.log M) / Real.sqrt d.m * wNorm 2 d.mass f := by
    intro w hw1 hw f
    have hw0 : ∀ x, 0 < w x := fun x => by linarith [hw1 x]
    have key : ∀ x (g : Site l → ℝ), (∀ y, 0 ≤ g y) →
        (∀ y, g y ≤ q * pair_H δ ζ b k (d.rho x y)) →
        ∑ y, ‖((g y : ℝ) : ℂ) * d.C y x‖ ^ 2 ≤ Aw ^ 2 * (d.m * d.mass x) := by
      intro x g hg0 hg
      have hmx := mul_pos hm (hc x)
      calc _ ≤ ∑ y, q ^ 2 * (pair_H δ ζ b k (d.rho x y) ^ 2 * ‖d.C y x‖ ^ 2) := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg0 y), mul_pow, ← mul_assoc,
              ← mul_pow q]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hg0 y) (hg y) 2)
              (sq_nonneg ‖d.C y x‖)
        _ ≤ q ^ 2 * (pair_M2 δ CM * (d.m * d.mass x)) := by
            rw [← Finset.mul_sum]; gcongr; exact S.pair_row P x
        _ = (|q| * Real.sqrt |pair_M2 δ CM|) ^ 2 * (d.m * d.mass x) := by
            rw [mul_pow |q|, sq_abs, Real.sq_sqrt (abs_nonneg _), abs_of_nonneg hM2]; ring
        _ ≤ _ := by
            gcongr
            rw [hAw]; linarith
    refine (hB w Aw 2 hw0 hAw1 (by norm_num) (fun x => ?_) (fun x => ?_) f).trans ?_
    · refine key x (fun y => w y / w x) (fun y => (div_pos (hw0 y) (hw0 x)).le) fun y => ?_
      rw [div_le_iff₀ (hw0 x)]; linarith [hw x y]
    · refine key x (fun y => w x / w y) (fun y => (div_pos (hw0 x) (hw0 y)).le) fun y => ?_
      rw [div_le_iff₀ (hw0 y), pair_rho_comm d x y]; linarith [hw y x]
    · have hf := pair_w_nonneg 2 hc f
      have h1l : 1 ≤ 1 + Real.log M := by linarith
      calc _ ≤ C * Aw * (Real.sqrt |CM| / Real.sqrt d.m) * wNorm 2 d.mass f := by gcongr
        _ = C * Aw * Real.sqrt |CM| * 1 / Real.sqrt d.m * wNorm 2 d.mass f := by ring
        _ ≤ _ := by gcongr
  have hsum : ∀ f : Site l → ℂ, 0 ≤ (1 + Real.log M) / Real.sqrt d.m * wNorm 2 d.mass f :=
    fun f => mul_nonneg (by positivity) (pair_w_nonneg 2 hc f)
  have hq1 : 1 ≤ q := by
    have h := P.pair_H_mul (r := 0) (t := 0) le_rfl le_rfl
    rw [add_zero, P.pair_H_zero] at h
    rw [hq]; linarith
  refine ⟨fun f => ?_, fun cell u w f => ?_⟩
  · have h1 := hBw (fun _ => 1) (fun _ => le_rfl) (fun x y => by
      have := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le (pair_rho_nonneg d x y)
      nlinarith) f
    simp only [Complex.ofReal_one, one_mul, div_one] at h1
    have e : d.Vc *ᵥ f = diagonal d.v *ᵥ f + d.B *ᵥ f := by rw [RespData.Vc, add_mulVec]
    rw [e]
    refine (pair_w_add (by norm_num) hc _ _).trans ((add_le_add (hdiag f) h1).trans ?_)
    have := hsum f
    calc _ = (C * Real.sqrt |CM| + C * Aw * Real.sqrt |CM|) *
          ((1 + Real.log M) / Real.sqrt d.m * wNorm 2 d.mass f) := by ring
      _ ≤ (C * Real.sqrt |CM| + C * Aw * Real.sqrt |CM| + 1) *
          ((1 + Real.log M) / Real.sqrt d.m * wNorm 2 d.mass f) :=
          mul_le_mul_of_nonneg_right (by linarith) this
      _ = _ := by ring
  · set L := pair_cell cell (cell u) with hL
    set L' := pair_cell cell (cell w) with hL'
    set g := restr L' *ᵥ f with hg
    have hLn : L.Nonempty := ⟨u, pair_mem_cell.2 rfl⟩
    have hLn' : L'.Nonempty := ⟨w, pair_mem_cell.2 rfl⟩
    have hH1 := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le (pair_rhoPair_nonneg d L' L)
    set h0 := pair_H δ ζ b k (rhoPair d L' L) with hh0
    have hg0 : ∀ z, z ∉ L' → g z = 0 := fun z hz => by
      rw [hg, pair_restr_apply, ite_eq_right hz]
    -- the diagonal part
    have hd1 : h0 * wNorm 2 d.mass (restr L *ᵥ (diagonal d.v *ᵥ g)) ≤
        wNorm 2 d.mass (diagonal d.v *ᵥ g) := by
      by_cases hcw : cell u = cell w
      · have hLL : L = L' := by rw [hL, hL', hcw]
        have hr : rhoPair d L' L = 0 := by
          refine le_antisymm ?_ (pair_rhoPair_nonneg d _ _)
          have h1 : w ∈ L' := pair_mem_cell.2 rfl
          exact (pair_rhoPair_le d h1 (hLL ▸ h1)).trans (pair_rho_self d w).le
        rw [hh0, hr, P.pair_H_zero, one_mul]
        exact pair_restr_le (by norm_num) hc _ _
      · have e : restr L *ᵥ (diagonal d.v *ᵥ g) = fun _ => 0 := by
          funext z
          rw [pair_restr_apply]
          split_ifs with hz
          · rw [mulVec_diagonal, hg0 z fun hz' => hcw ?_, mul_zero]
            rw [← pair_mem_cell.1 hz, ← pair_mem_cell.1 hz']
          · rfl
        have e0 : wNorm 2 d.mass (fun _ : Site l => (0 : ℂ)) = 0 := by
          have := pair_w_two_sq d.mass (fun _ : Site l => (0 : ℂ))
          simpa using this
        rw [e, e0, mul_zero]
        exact pair_w_nonneg 2 hc _
    -- the weighted part
    set wt : Site l → ℝ := fun x => pair_H δ ζ b k (rhoPair d {x} L') with hwt
    have hwt1 : ∀ x, 1 ≤ wt x := fun x =>
      pair_one_le_H P.δ_pos.le (pair_rhoPair_nonneg d _ _)
    have hd2 := hBw wt hwt1 (fun x y => by
      have h1 : rhoPair d {y} L' ≤ rhoPair d {x} L' + d.rho x y := by
        have := pair_rhoPair_triangle d (I := {y}) (J := L') (Finset.singleton_nonempty x) le_rfl
          (fun u hu z hz => by
            rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hz, pair_rho_self])
        have h2 := pair_rhoPair_le d (Finset.mem_singleton_self y) (Finset.mem_singleton_self x)
        rw [pair_rho_comm d y x] at h2
        linarith
      exact (P.pair_H_mono (pair_rhoPair_nonneg d _ _) h1).trans
        (P.pair_H_mul (pair_rhoPair_nonneg d _ _) (pair_rho_nonneg d x y))) g
    have e1 : (fun y => g y / (wt y : ℂ)) = g := by
      funext y
      by_cases hz : y ∈ L'
      · have hr : rhoPair d {y} L' = 0 := by
          exact le_antisymm ((pair_rhoPair_le d (Finset.mem_singleton_self y) hz).trans
            (pair_rho_self d y).le) (pair_rhoPair_nonneg d _ _)
        have : wt y = 1 := by simp only [hwt]; rw [hr, P.pair_H_zero]
        rw [this, Complex.ofReal_one, div_one]
      · rw [hg0 y hz, zero_div]
    rw [e1] at hd2
    have hd3 : h0 * wNorm 2 d.mass (restr L *ᵥ (d.B *ᵥ g)) ≤
        wNorm 2 d.mass (fun x => (wt x : ℂ) * (d.B *ᵥ g) x) := by
      have e : h0 * wNorm 2 d.mass (restr L *ᵥ (d.B *ᵥ g)) =
          wNorm 2 d.mass (((h0 : ℝ) : ℂ) • (restr L *ᵥ (d.B *ᵥ g))) := by
        rw [pair_w_smul (by norm_num) hc, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [e]
      refine pair_w_mono (by norm_num) hc fun x => ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ h0),
        Real.norm_of_nonneg (by linarith [hwt1 x] : (0 : ℝ) ≤ wt x), pair_restr_apply]
      split_ifs with hx
      · refine mul_le_mul_of_nonneg_right (P.pair_H_mono (pair_rhoPair_nonneg d _ _) ?_)
          (norm_nonneg _)
        rw [pair_rhoPair_comm d {x} L']
        exact pair_rhoPair_anti d (Finset.Subset.refl _) (Finset.singleton_subset_iff.2 hx) hLn'
          (Finset.singleton_nonempty x)
      · rw [norm_zero, mul_zero]
        exact mul_nonneg (by linarith [hwt1 x]) (norm_nonneg _)
    have e2 : restr L *ᵥ (d.Vc *ᵥ g) =
        restr L *ᵥ (diagonal d.v *ᵥ g) + restr L *ᵥ (d.B *ᵥ g) := by
      rw [RespData.Vc, add_mulVec, mulVec_add]
    rw [e2]
    have h5 := mul_le_mul_of_nonneg_left (pair_w_add (p := 2) (by norm_num) hc
      (restr L *ᵥ (diagonal d.v *ᵥ g)) (restr L *ᵥ (d.B *ᵥ g))) (by linarith : (0 : ℝ) ≤ h0)
    rw [mul_add] at h5
    refine h5.trans ((add_le_add (hd1.trans (hdiag g)) (hd3.trans hd2)).trans ?_)
    have := hsum g
    calc _ = (C * Real.sqrt |CM| + C * Aw * Real.sqrt |CM|) *
          ((1 + Real.log M) / Real.sqrt d.m * wNorm 2 d.mass g) := by ring
      _ ≤ (C * Real.sqrt |CM| + C * Aw * Real.sqrt |CM| + 1) *
          ((1 + Real.log M) / Real.sqrt d.m * wNorm 2 d.mass g) :=
          mul_le_mul_of_nonneg_right (by linarith) this
      _ = _ := by ring

end Blocks

/-! ### The convolution of three decays and the drift of one state -/

section Drift

variable {d : RespData l} {C₀ a M δ ζ b CM A : ℝ} {k : ℕ}

/-- A rectangle of sides at most `tℓ_s`. -/
def Pair_Rect (d : RespData l) (t : ℝ) (I : Finset (Site l)) : Prop :=
  ∃ (x₀ : Site l) (a b : ℕ), (a : ℝ) ≤ t / Real.sqrt d.h ∧ (b : ℝ) ≤ t / Real.sqrt d.h ∧
    I = rect x₀ a b

/-- The restriction is idempotent. -/
theorem pair_restr_idem (I : Finset (Site l)) (x : Site l → ℂ) :
    restr I *ᵥ (restr I *ᵥ x) = restr I *ᵥ x := by
  funext a
  rw [pair_restr_apply, pair_restr_apply]
  split_ifs <;> rfl

/-- The constant of the convolution of three decays. -/
def pair_K3 (δ : ℝ) : ℝ := (pair_C 144 + 1) ^ 2 * (3 * (pair_kap δ * (18 * 144)) ^ 2)

/-- §14.9: the convolution of three decays `H₁^{−1}` over the cells retains `H₁^{−1}`. -/
theorem pair_double_sum (P : Pair_Par δ ζ b k) (hh : 0 < d.h) {cell : Site l → ℕ × ℕ}
    (T : Pair_Cells d cell 144) {I J : Finset (Site l)} (hI : I.Nonempty) (hJ : J.Nonempty)
    (hId : ∀ x ∈ I, ∀ z ∈ I, d.rho x z ≤ 1) (hJd : ∀ x ∈ J, ∀ z ∈ J, d.rho x z ≤ 1) :
    ∑ i ∈ Finset.univ.image cell, ∑ j ∈ Finset.univ.image cell,
      pair_H δ ζ b k (rhoPair d I J) /
        (pair_H δ ζ b k (rhoPair d I (pair_cell cell j)) *
          pair_H δ ζ b k (rhoPair d (pair_cell cell j) (pair_cell cell i)) *
          pair_H δ ζ b k (rhoPair d (pair_cell cell i) J)) ≤ pair_K3 δ := by
  classical
  obtain ⟨h1, h2, h3, h4, h5⟩ := P.pair_basic
  set T0 := Finset.univ.image cell with hT0
  set φ : Finset (Site l) → Finset (Site l) → ℝ := fun U V =>
    pair_kap δ * (1 / (1 + rhoPair d U V) ^ 4) with hφ
  have hφ0 : ∀ U V, 0 ≤ φ U V := fun U V => by
    have := pair_rhoPair_nonneg d U V
    simp only [hφ]; positivity
  have hφc : ∀ U V, φ U V = φ V U := fun U V => by simp only [hφ, pair_rhoPair_comm d U V]
  have hS : ∀ U : Finset (Site l), U.Nonempty → (∀ x ∈ U, ∀ z ∈ U, d.rho x z ≤ 1) →
      ∑ j ∈ T0, φ U (pair_cell cell j) ≤ pair_kap δ * (18 * 144) := fun U hU hd => by
    simp only [hφ]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (pair_cell_sum d (by norm_num) T.geom hh hU hd) h5.le
  have hcell : ∀ i ∈ T0, (pair_cell cell i).Nonempty ∧
      ∀ x ∈ pair_cell cell i, ∀ z ∈ pair_cell cell i, d.rho x z ≤ 1 := fun i hi => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hi
    refine ⟨⟨w, pair_mem_cell.2 rfl⟩, ?_⟩
    obtain ⟨x₀, a', b', ha, hb, e⟩ := T.rect w
    rw [e]
    exact pair_rect_diam d hh x₀ ha hb
  have hS0 : 0 ≤ pair_kap δ * (18 * 144) := by positivity
  set c := (pair_C 144 + 1) ^ 2 with hc
  have hterm : ∀ i ∈ T0, ∀ j ∈ T0, pair_H δ ζ b k (rhoPair d I J) /
        (pair_H δ ζ b k (rhoPair d I (pair_cell cell j)) *
          pair_H δ ζ b k (rhoPair d (pair_cell cell j) (pair_cell cell i)) *
          pair_H δ ζ b k (rhoPair d (pair_cell cell i) J)) ≤
      c * (φ J (pair_cell cell i) * φ (pair_cell cell i) (pair_cell cell j) +
        φ I (pair_cell cell j) * φ J (pair_cell cell i) +
        φ I (pair_cell cell j) * φ (pair_cell cell j) (pair_cell cell i)) := by
    intro i hi j hj
    set Li := pair_cell cell i
    set Lj := pair_cell cell j
    have hr := pair_rhoPair_nonneg d I Lj
    have hq := pair_rhoPair_nonneg d Lj Li
    have ht := pair_rhoPair_nonneg d Li J
    have e1 := pair_rhoPair_triangle d (I := I) (J := J) (hcell j hj).1
      (by norm_num : (0 : ℝ) ≤ 144) fun x hx z hz => ((hcell j hj).2 x hx z hz).trans (by norm_num)
    have e2 := pair_rhoPair_triangle d (I := Lj) (J := J) (hcell i hi).1
      (by norm_num : (0 : ℝ) ≤ 144) fun x hx z hz => ((hcell i hi).2 x hx z hz).trans (by norm_num)
    have e3 := (P.pair_H_mono (pair_rhoPair_nonneg d I J)
      (r := rhoPair d I Lj + rhoPair d Lj Li + 144 + rhoPair d Li J + 144) (by linarith)).trans
      (pair_split_three (d' := 144) P.b_pos P.b_lt.le P.δ_pos.le P.ζ_nonneg P.ζ_le h3.le h4.le
        le_rfl h2 P.kδ (by norm_num) P.dδ hr hq ht)
    have r1 := P.pair_ratio hr
    have r2 := P.pair_ratio hq
    have r3 := P.pair_ratio ht
    rw [hφc J Li, hφc Li Lj]
    change _ / _ ≤ φ I Lj at r1
    change _ / _ ≤ φ Lj Li at r2
    change _ / _ ≤ φ Li J at r3
    have o1 := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le hr
    have o2 := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le hq
    have o3 := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le ht
    have l1 := P.pair_one_le_L hr
    have l2 := P.pair_one_le_L hq
    have l3 := P.pair_one_le_L ht
    set H1 := pair_H δ ζ b k (rhoPair d I Lj)
    set H2 := pair_H δ ζ b k (rhoPair d Lj Li)
    set H3 := pair_H δ ζ b k (rhoPair d Li J)
    set L1 := pair_L δ ζ b (pair_sig b) (rhoPair d I Lj)
    set L2 := pair_L δ ζ b (pair_sig b) (rhoPair d Lj Li)
    set L3 := pair_L δ ζ b (pair_sig b) (rhoPair d Li J)
    have p1 : 0 < H1 := by linarith
    have p2 : 0 < H2 := by linarith
    have p3 : 0 < H3 := by linarith
    have q1 : 0 ≤ L1 / H1 := by positivity
    have q2 : 0 ≤ L2 / H2 := by positivity
    have q3 : 0 ≤ L3 / H3 := by positivity
    calc _ ≤ c * (H1 * L2 * L3 + L1 * H2 * L3 + L1 * L2 * H3) / (H1 * H2 * H3) := by gcongr
      _ = c * (L3 / H3 * (L2 / H2) + L1 / H1 * (L3 / H3) + L1 / H1 * (L2 / H2)) := by
          field_simp
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [pair_K3]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  set S := pair_kap δ * (18 * 144)
  have s1 : ∑ i ∈ T0, φ J (pair_cell cell i) *
      ∑ j ∈ T0, φ (pair_cell cell i) (pair_cell cell j) ≤ S * S :=
    (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (hS _ (hcell i hi).1 (hcell i hi).2) (hφ0 _ _)).trans
      (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hS J hJ hJd) hS0)
  have s2 : ∑ i ∈ T0, ∑ j ∈ T0, φ I (pair_cell cell j) * φ J (pair_cell cell i) ≤ S * S := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    exact mul_le_mul (hS I hI hId) (hS J hJ hJd) (Finset.sum_nonneg fun _ _ => hφ0 _ _) hS0
  have s3 : ∑ i ∈ T0, ∑ j ∈ T0, φ I (pair_cell cell j) *
      φ (pair_cell cell j) (pair_cell cell i) ≤ S * S := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (hS _ (hcell i hi).1 (hcell i hi).2) (hφ0 _ _)).trans
      (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hS I hI hId) hS0)
  calc _ ≤ S * S + S * S + S * S := add_le_add (add_le_add s1 s2) s3
    _ = _ := by ring

/-- `(9/4)^{1/4} ≤ 2`. -/
private theorem pair_nine : (9 / 4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num :
    (1 / 4 : ℝ) ≤ 1 / 2)).trans ?_
  rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
  norm_num

/-- §14.9, one exterior block: `H₁(ρ_IJ)‖1_JC1_I‖_mix ≤ 2A^{2.2}`. -/
theorem Pair_State.pair_block (S : Pair_State d C₀ a M δ ζ b k CM A) (P : Pair_Par δ ζ b k)
    {I J : Finset (Site l)} (hI : Pair_Rect d 1 I) (hJ : Pair_Rect d 1 J) (x : Site l → ℂ) :
    pair_H δ ζ b k (rhoPair d I J) *
        wNorm 4 d.mass (restr J *ᵥ (d.C *ᵥ (restr I *ᵥ x))) ≤
      2 * A ^ (2.2 : ℝ) * wNorm (4 / 3) d.mass (restr I *ᵥ x) := by
  obtain ⟨-, hc, -⟩ := pair_ward d S.root
  obtain ⟨x₀, a₁, b₁, h1, h2, rfl⟩ := hI
  obtain ⟨y₀, a₂, b₂, h3, h4, rfl⟩ := hJ
  set I := rect x₀ a₁ b₁
  set J := rect y₀ a₂ b₂
  set g := restr I *ᵥ x
  have hW := pair_W_nonneg (ζ := ζ) (b := b) (k := k) P.δ_pos.le (pair_rhoPair_nonneg d I J)
  have e1 := S.line.2 x₀ y₀ a₁ b₁ a₂ b₂ h1 h2 h3 h4 g
  rw [smul_mulVec, pair_w_smul (by norm_num) hc, Complex.norm_real, Real.norm_of_nonneg hW,
    Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, pair_restr_idem] at e1
  have e2 := (pair_restr_le (p := 4) (by norm_num) hc J (d.C *ᵥ g)).trans (S.line.1 g)
  have e3 : A ^ 2 ≤ A ^ (2.2 : ℝ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le S.A_ge (by norm_num)
  have e4 := mul_le_mul_of_nonneg_right e3 (pair_w_nonneg (4 / 3) hc g)
  rw [pair_H, add_mul, one_mul]
  linarith

/-- §14.9: `H₁(ρ_IL)‖1_LC1_Ix‖_2 ≤ 4A^{2.2}‖1_Ix‖_{4/3,c}`. -/
theorem Pair_State.pair_block_two (S : Pair_State d C₀ a M δ ζ b k CM A) (P : Pair_Par δ ζ b k)
    {I L : Finset (Site l)} (hI : Pair_Rect d 1 I) (hL : Pair_Rect d 1 L) (x : Site l → ℂ) :
    pair_H δ ζ b k (rhoPair d I L) *
        wNorm 2 d.mass (restr L *ᵥ (d.C *ᵥ (restr I *ᵥ x))) ≤
      4 * A ^ (2.2 : ℝ) * wNorm (4 / 3) d.mass (restr I *ᵥ x) := by
  obtain ⟨-, hc, -⟩ := pair_ward d S.root
  have hh : 0 < d.h := div_pos S.root.1 S.root.2.1
  have hm : ∑ z ∈ L, d.mass z ≤ 9 / 4 := by
    obtain ⟨x₀, a₁, b₁, h1, h2, rfl⟩ := hL
    exact pair_rect_mass d hh (fun x => ⟨by linarith [S.y_ge x], S.y_le x⟩) x₀ h1 h2
  have hH := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le (pair_rhoPair_nonneg d I L)
  have e1 := pair_cell_two hc hm (restr L *ᵥ (d.C *ᵥ (restr I *ᵥ x)))
  rw [pair_restr_idem] at e1
  have hN := pair_w_nonneg 4 hc (restr L *ᵥ (d.C *ᵥ (restr I *ᵥ x)))
  have e2 := S.pair_block P hI hL x
  calc _ ≤ pair_H δ ζ b k (rhoPair d I L) *
        (2 * wNorm 4 d.mass (restr L *ᵥ (d.C *ᵥ (restr I *ᵥ x)))) := by
        gcongr
        exact e1.trans (mul_le_mul_of_nonneg_right pair_nine hN)
    _ ≤ _ := by linarith

/-- §14.9: the block of a normalized column, `H₁(ρ_IL)‖1_LCe_x‖_2 ≤ C√(Kc_x)` for `x ∈ I`. -/
theorem Pair_State.pair_block_col (S : Pair_State d C₀ a M δ ζ b k CM A) (P : Pair_Par δ ζ b k)
    {I L : Finset (Site l)} {x : Site l} (hx : x ∈ I) :
    pair_H δ ζ b k (rhoPair d I L) * wNorm 2 d.mass (restr L *ᵥ fun z => d.C z x) ≤
      Real.sqrt (pair_M2 δ CM) * Real.sqrt (d.m * d.mass x) := by
  obtain ⟨-, hc, -⟩ := pair_ward d S.root
  have hH := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le (pair_rhoPair_nonneg d I L)
  have hmx := mul_pos S.root.2.1 (hc x)
  rw [← Real.sqrt_mul' _ hmx.le]
  refine Real.le_sqrt_of_sq_le ((?_ : _ ≤ _).trans (S.pair_row P x))
  rw [mul_pow, pair_w_two_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [pair_restr_apply]
  split_ifs with hz
  · have := P.pair_H_mono (pair_rhoPair_nonneg d I L) (pair_rhoPair_le d hx hz)
    gcongr
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

/-- §14.9: `H₁(ρ_IJ)‖1_JC𝒱ψ‖_{4,c}` for a vector `ψ` whose cell blocks decay away from `I`. -/
theorem Pair_State.pair_drift_core (S : Pair_State d C₀ a M δ ζ b k CM A)
    (P : Pair_Par δ ζ b k) {v κ : ℝ} (hv : 0 ≤ v) (hκ : 0 ≤ κ)
    (hV : ∀ (cell : Site l → ℕ × ℕ) (u w : Site l) (f : Site l → ℂ),
      pair_H δ ζ b k (rhoPair d (pair_cell cell (cell w)) (pair_cell cell (cell u))) *
        wNorm 2 d.mass (restr (pair_cell cell (cell u)) *ᵥ
          (d.Vc *ᵥ (restr (pair_cell cell (cell w)) *ᵥ f))) ≤
      v * wNorm 2 d.mass (restr (pair_cell cell (cell w)) *ᵥ f))
    {I J : Finset (Site l)} (hIn : I.Nonempty) (hJn : J.Nonempty) (hI : Pair_Rect d 1 I)
    (hJ : Pair_Rect d 1 J) {ψ : Site l → ℂ}
    (hψ : ∀ L, Pair_Rect d 1 L →
      pair_H δ ζ b k (rhoPair d I L) * wNorm 2 d.mass (restr L *ᵥ ψ) ≤ κ) :
    pair_H δ ζ b k (rhoPair d I J) * wNorm 4 d.mass (restr J *ᵥ (d.C *ᵥ (d.Vc *ᵥ ψ))) ≤
      4 * pair_K3 δ * A ^ (2.2 : ℝ) * v * κ := by
  classical
  obtain ⟨-, hc, -⟩ := pair_ward d S.root
  have hh : 0 < d.h := div_pos S.root.1 S.root.2.1
  obtain ⟨p, T⟩ := pair_cells_exist d S.ell_ge S.ell_le
  set cell := arcCell l p
  set T0 := Finset.univ.image cell with hT0
  have hA0 : 0 < A ^ (2.2 : ℝ) := Real.rpow_pos_of_pos (by linarith [S.A_ge]) _
  have hId : ∀ x ∈ I, ∀ z ∈ I, d.rho x z ≤ 1 := by
    obtain ⟨x₀, a₁, b₁, h1, h2, rfl⟩ := hI
    exact pair_rect_diam d hh x₀ h1 h2
  have hJd : ∀ x ∈ J, ∀ z ∈ J, d.rho x z ≤ 1 := by
    obtain ⟨x₀, a₁, b₁, h1, h2, rfl⟩ := hJ
    exact pair_rect_diam d hh x₀ h1 h2
  have hH : ∀ U V, 1 ≤ pair_H δ ζ b k (rhoPair d U V) := fun U V =>
    pair_one_le_H P.δ_pos.le (pair_rhoPair_nonneg d U V)
  have hdec : restr J *ᵥ (d.C *ᵥ (d.Vc *ᵥ ψ)) = ∑ i ∈ T0, ∑ j ∈ T0,
      restr J *ᵥ (d.C *ᵥ (restr (pair_cell cell i) *ᵥ
        (d.Vc *ᵥ (restr (pair_cell cell j) *ᵥ ψ)))) := by
    simp only [← mulVec_sum]
    rw [pair_cell_decomp cell ψ, pair_cell_decomp cell (d.Vc *ᵥ ψ)]
  have hterm : ∀ i ∈ T0, ∀ j ∈ T0, pair_H δ ζ b k (rhoPair d I J) *
      wNorm 4 d.mass (restr J *ᵥ (d.C *ᵥ (restr (pair_cell cell i) *ᵥ
        (d.Vc *ᵥ (restr (pair_cell cell j) *ᵥ ψ))))) ≤
      4 * A ^ (2.2 : ℝ) * v * κ * (pair_H δ ζ b k (rhoPair d I J) /
        (pair_H δ ζ b k (rhoPair d I (pair_cell cell j)) *
          pair_H δ ζ b k (rhoPair d (pair_cell cell j) (pair_cell cell i)) *
          pair_H δ ζ b k (rhoPair d (pair_cell cell i) J))) := by
    intro i hi j hj
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hj
    have hm := (S.pair_cell_bounds T u).2
    have hLi : Pair_Rect d 1 (pair_cell cell (cell u)) := T.rect u
    have hLj : Pair_Rect d 1 (pair_cell cell (cell w)) := T.rect w
    have e1 := S.pair_block P hLi hJ (d.Vc *ᵥ (restr (pair_cell cell (cell w)) *ᵥ ψ))
    have e2 := pair_cell_fourThirds hc hm (d.Vc *ᵥ (restr (pair_cell cell (cell w)) *ᵥ ψ))
    have e3 := hV cell u w ψ
    have e4 := hψ _ hLj
    have o1 := hH I (pair_cell cell (cell w))
    have o2 := hH (pair_cell cell (cell w)) (pair_cell cell (cell u))
    have o3 := hH (pair_cell cell (cell u)) J
    have o4 := hH I J
    set H1 := pair_H δ ζ b k (rhoPair d I (pair_cell cell (cell w)))
    set H2 := pair_H δ ζ b k (rhoPair d (pair_cell cell (cell w)) (pair_cell cell (cell u)))
    set H3 := pair_H δ ζ b k (rhoPair d (pair_cell cell (cell u)) J)
    set H0 := pair_H δ ζ b k (rhoPair d I J)
    set n1 := wNorm 2 d.mass (restr (pair_cell cell (cell w)) *ᵥ ψ)
    set n2 := wNorm 2 d.mass (restr (pair_cell cell (cell u)) *ᵥ
      (d.Vc *ᵥ (restr (pair_cell cell (cell w)) *ᵥ ψ))) with hn2
    set n3 := wNorm (4 / 3) d.mass (restr (pair_cell cell (cell u)) *ᵥ
      (d.Vc *ᵥ (restr (pair_cell cell (cell w)) *ᵥ ψ)))
    set n4 := wNorm 4 d.mass (restr J *ᵥ (d.C *ᵥ (restr (pair_cell cell (cell u)) *ᵥ
        (d.Vc *ᵥ (restr (pair_cell cell (cell w)) *ᵥ ψ)))))
    have p1 : 0 < H1 := by linarith
    have p2 : 0 < H2 := by linarith
    have p3 : 0 < H3 := by linarith
    have hn2' : 0 ≤ n2 := pair_w_nonneg 2 hc _
    have f1 : n1 ≤ κ / H1 := by rw [le_div_iff₀ p1]; linarith
    have f2 : n2 ≤ v * (κ / H1) / H2 := by
      rw [le_div_iff₀ p2]
      calc n2 * H2 = H2 * n2 := mul_comm _ _
        _ ≤ v * n1 := e3
        _ ≤ _ := by gcongr
    have f3 : n3 ≤ 2 * (v * (κ / H1) / H2) :=
      e2.trans (mul_le_mul pair_nine f2 hn2' (by norm_num))
    have f4 : n4 ≤ 2 * A ^ (2.2 : ℝ) * (2 * (v * (κ / H1) / H2)) / H3 := by
      rw [le_div_iff₀ p3]
      calc n4 * H3 = H3 * n4 := mul_comm _ _
        _ ≤ 2 * A ^ (2.2 : ℝ) * n3 := e1
        _ ≤ _ := by gcongr
    calc H0 * n4 ≤ H0 * (2 * A ^ (2.2 : ℝ) * (2 * (v * (κ / H1) / H2)) / H3) := by gcongr
      _ = _ := by field_simp; ring
  have h0 : 0 ≤ pair_H δ ζ b k (rhoPair d I J) := by linarith [hH I J]
  rw [hdec]
  calc _ ≤ pair_H δ ζ b k (rhoPair d I J) * ∑ i ∈ T0, ∑ j ∈ T0,
        wNorm 4 d.mass (restr J *ᵥ (d.C *ᵥ (restr (pair_cell cell i) *ᵥ
          (d.Vc *ᵥ (restr (pair_cell cell j) *ᵥ ψ))))) :=
        mul_le_mul_of_nonneg_left ((pair_w_sum (by norm_num) hc _ _).trans
          (Finset.sum_le_sum fun i _ => pair_w_sum (by norm_num) hc _ _)) h0
    _ ≤ 4 * A ^ (2.2 : ℝ) * v * κ * pair_K3 δ := by
        simp only [Finset.mul_sum]
        refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          hterm i hi j hj).trans ?_
        simp only [← Finset.mul_sum]
        gcongr
        exact pair_double_sum P hh T hIn hJn hId hJd
    _ = _ := by ring

/-- §14.9, the drift `C𝒱C` of one state. Without weight, `‖C𝒱C‖_mix ≤ CA²(1 + log M)/√K` and
`‖C𝒱Ce_x‖_{4,c} ≤ CA(1 + log M)/√K·√(Kc_x)`. For rectangles `I, J` of sides at most `ℓ_s`, the pair
drift with the factor `H₁(ρ_IJ)` costs `CA^{4.4}(1 + log M)/√K`, and on a normalized column at
`x ∈ I` it costs `CA^{2.2}(1 + log M)/√K`. -/
theorem pair_drift (C₀ a δ CM : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (M ζ b : ℝ) (k : ℕ) (A : ℝ),
      Pair_Par δ ζ b k → Pair_State d C₀ a M δ ζ b k CM A →
      MixLe d.mass (d.C * d.Vc * d.C) (C * A ^ 2 * ((1 + Real.log M) / Real.sqrt d.m)) ∧
      (∀ x, wNorm 4 d.mass (fun z => (d.C * d.Vc * d.C) z x) ≤
        C * A * ((1 + Real.log M) / Real.sqrt d.m) * Real.sqrt (d.m * d.mass x)) ∧
      ∀ I J, Pair_Rect d 1 I → Pair_Rect d 1 J →
        MixLe d.mass (((pair_H δ ζ b k (rhoPair d I J) : ℝ) : ℂ) •
          (restr J * (d.C * d.Vc * d.C) * restr I))
          (C * A ^ (4.4 : ℝ) * ((1 + Real.log M) / Real.sqrt d.m)) ∧
        ∀ x ∈ I, pair_H δ ζ b k (rhoPair d I J) *
          wNorm 4 d.mass (restr J *ᵥ fun z => (d.C * d.Vc * d.C) z x) ≤
          C * A ^ (2.2 : ℝ) * ((1 + Real.log M) / Real.sqrt d.m) * Real.sqrt (d.m * d.mass x) := by
  obtain ⟨C, hC, hV⟩ := pair_V_block C₀ a δ CM hC₀ ha
  have hK3 : 0 ≤ pair_K3 δ := by unfold pair_K3; positivity
  refine ⟨C + 16 * pair_K3 δ * C + 4 * pair_K3 δ * C * Real.sqrt (pair_M2 δ CM), by positivity, ?_⟩
  set C' := C + 16 * pair_K3 δ * C + 4 * pair_K3 δ * C * Real.sqrt (pair_M2 δ CM) with hC'
  have c1 : C ≤ C' := by
    have h1 : 0 ≤ 16 * pair_K3 δ * C := by positivity
    have h2 : 0 ≤ 4 * pair_K3 δ * C * Real.sqrt (pair_M2 δ CM) := by positivity
    linarith
  have c2 : 16 * pair_K3 δ * C ≤ C' := by
    have h2 : 0 ≤ 4 * pair_K3 δ * C * Real.sqrt (pair_M2 δ CM) := by positivity
    linarith
  have c3 : 4 * pair_K3 δ * C * Real.sqrt (pair_M2 δ CM) ≤ C' := by
    have h1 : 0 ≤ 16 * pair_K3 δ * C := by positivity
    linarith
  intro l _ d M ζ b k A P S
  obtain ⟨hV1, hV2⟩ := hV l d M ζ b k A P S
  obtain ⟨-, hc, -⟩ := pair_ward d S.root
  have hm := S.root.2.1
  have hA := S.A_ge
  have hA0 : 0 < A := by linarith
  have hlog : 0 < Real.log M := Real.log_pos S.M_gt
  set θ := (1 + Real.log M) / Real.sqrt d.m with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hVop : OpNormLe d.Vc (C * θ) := fun f => by
    have h := hV1 f
    rw [mul_div_assoc] at h
    have := pow_le_pow_left₀ (pair_w_nonneg 2 hc _) h 2
    rwa [mul_pow, pair_w_two_sq, pair_w_two_sq] at this
  obtain ⟨hG1, hG2⟩ := pair_drift_global S.root hA0.le (by positivity) S.line.1 hVop
  refine ⟨pair_mix_le hc hG1 ?_, fun x => (hG2 x).trans ?_, fun I J hI hJ => ?_⟩
  · calc _ = C * A ^ 2 * θ := by ring
      _ ≤ _ := by gcongr
  · calc _ = C * A * θ * Real.sqrt (d.m * d.mass x) := by ring
      _ ≤ _ := by gcongr
  have hV3 : ∀ (cell : Site l → ℕ × ℕ) (u w : Site l) (f : Site l → ℂ),
      pair_H δ ζ b k (rhoPair d (pair_cell cell (cell w)) (pair_cell cell (cell u))) *
        wNorm 2 d.mass (restr (pair_cell cell (cell u)) *ᵥ
          (d.Vc *ᵥ (restr (pair_cell cell (cell w)) *ᵥ f))) ≤
      C * θ * wNorm 2 d.mass (restr (pair_cell cell (cell w)) *ᵥ f) := fun cell u w f => by
    have := hV2 cell u w f
    rwa [mul_div_assoc] at this
  have hH := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le (pair_rhoPair_nonneg d I J)
  have hz : ∀ (K : Finset (Site l)) (x : Site l → ℂ), ¬ K.Nonempty → restr K *ᵥ x = 0 := by
    intro K x hK
    funext a
    rw [pair_restr_apply, ite_eq_right fun h => hK ⟨a, h⟩]; rfl
  have hz4 : wNorm 4 d.mass (0 : Site l → ℂ) = 0 := by
    have := pair_w_scale (p := 4) (by norm_num) hc le_rfl (x := (0 : Site l → ℂ)) (y := 0)
      (by simp)
    rwa [zero_mul] at this
  have hAA : A ^ (2.2 : ℝ) * A ^ (2.2 : ℝ) = A ^ (4.4 : ℝ) := by
    rw [← Real.rpow_add hA0]; norm_num
  constructor
  · intro x
    rw [smul_mulVec, pair_w_smul (by norm_num) hc, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), Matrix.mul_assoc (restr J), ← mulVec_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    have hx0 := pair_w_nonneg (4 / 3) hc x
    have hR : 0 ≤ C' * A ^ (4.4 : ℝ) * θ * wNorm (4 / 3) d.mass x := by positivity
    by_cases hIn : I.Nonempty
    swap
    · rw [hz I x hIn, mulVec_zero, mulVec_zero, mulVec_zero, mulVec_zero, hz4, mul_zero]
      exact hR
    by_cases hJn : J.Nonempty
    swap
    · rw [hz J _ hJn, hz4, mul_zero]; exact hR
    refine (S.pair_drift_core P (κ := 4 * A ^ (2.2 : ℝ) * wNorm (4 / 3) d.mass x)
      (by positivity) (by positivity) hV3 hIn hJn hI hJ fun L hL =>
      (S.pair_block_two P hI hL x).trans (mul_le_mul_of_nonneg_left
        (pair_restr_le (by norm_num) hc I x) (by positivity))).trans ?_
    calc _ = 16 * pair_K3 δ * C * (A ^ (2.2 : ℝ) * A ^ (2.2 : ℝ)) * θ *
          wNorm (4 / 3) d.mass x := by ring
      _ ≤ _ := by rw [hAA]; gcongr
  · intro x hx
    have e : (fun z => (d.C * d.Vc * d.C) z x) = d.C *ᵥ (d.Vc *ᵥ fun z => d.C z x) := by
      funext z
      rw [mulVec_mulVec, Matrix.mul_apply]; rfl
    rw [e]
    by_cases hJn : J.Nonempty
    swap
    · rw [hz J _ hJn, hz4, mul_zero]; positivity
    refine (S.pair_drift_core P (κ := Real.sqrt (pair_M2 δ CM) * Real.sqrt (d.m * d.mass x))
      (by positivity) (by positivity) hV3 ⟨x, hx⟩ hJn hI hJ fun L _ =>
      S.pair_block_col P hx).trans ?_
    calc _ = 4 * pair_K3 δ * C * Real.sqrt (pair_M2 δ CM) * A ^ (2.2 : ℝ) * θ *
          Real.sqrt (d.m * d.mass x) := by ring
      _ ≤ _ := by gcongr

/-- §14.9, the endpoints of a window on a normalized column:
`H₁(ρ_IJ)‖1_JCe_x‖_{4,c} ≤ C_M^{1/4}√(Kc_x)` for `x ∈ I`, and `‖Ce_x‖_{4,c} ≤ C_M^{1/4}√(Kc_x)`. -/
theorem Pair_State.pair_end_col (S : Pair_State d C₀ a M δ ζ b k CM A) (P : Pair_Par δ ζ b k)
    (x : Site l) :
    wNorm 4 d.mass (fun z => d.C z x) ≤ (1 + CM) * Real.sqrt (d.m * d.mass x) ∧
      ∀ I J : Finset (Site l), x ∈ I → pair_H δ ζ b k (rhoPair d I J) *
        wNorm 4 d.mass (restr J *ᵥ fun z => d.C z x) ≤
          (1 + CM) * Real.sqrt (d.m * d.mass x) := by
  obtain ⟨-, hc, hs, -⟩ := pair_ward d S.root
  obtain ⟨-, -, hCM⟩ := S.pair_J P
  have hmx := mul_pos S.root.2.1 (hc x)
  have key : ∀ (H0 : ℝ) (J : Finset (Site l)), 0 ≤ H0 →
      (∀ z ∈ J, H0 ≤ pair_H δ ζ b k (d.rho x z)) →
      H0 * wNorm 4 d.mass (restr J *ᵥ fun z => d.C z x) ≤
        (1 + CM) * Real.sqrt (d.m * d.mass x) := by
    intro H0 J hH0 hJ
    have hN := pair_w_nonneg 4 hc (restr J *ᵥ fun z => d.C z x)
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    have e4 : ((1 + CM) * Real.sqrt (d.m * d.mass x)) ^ 4 =
        (1 + CM) ^ 4 * (d.m * d.mass x) ^ 2 := by
      rw [mul_pow, show Real.sqrt (d.m * d.mass x) ^ 4 = (Real.sqrt (d.m * d.mass x) ^ 2) ^ 2 by
        ring, Real.sq_sqrt hmx.le]
    rw [mul_pow, pair_w_four_pow hc, e4, Finset.mul_sum]
    calc _ ≤ ∑ z, (d.m * d.mass x) ^ 2 *
          (d.mass z * pair_H δ ζ b k (d.rho x z) ^ 5 * d.D x z ^ 2) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have hz := hc z
          have h1 := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le (pair_rho_nonneg d x z)
          have hp : 0 ≤ (d.m * d.mass x) ^ 2 *
              (d.mass z * pair_H δ ζ b k (d.rho x z) ^ 5 * d.D x z ^ 2) := by positivity
          rw [pair_restr_apply]
          split_ifs with hzJ
          · have e : ‖d.C z x‖ ^ 4 / d.mass z = (d.m * d.mass x) ^ 2 *
                (d.mass z * d.D x z ^ 2) := by
              rw [hs z x, show ‖d.C x z‖ ^ 4 = (‖d.C x z‖ ^ 2) ^ 2 by ring, pair_C_sq S.root]
              field_simp
            rw [e]
            have h2 : H0 ^ 4 ≤ pair_H δ ζ b k (d.rho x z) ^ 5 :=
              (pow_le_pow_left₀ hH0 (hJ z hzJ) 4).trans (pow_le_pow_right₀ h1 (by norm_num))
            have h3 : 0 ≤ (d.m * d.mass x) ^ 2 * (d.mass z * d.D x z ^ 2) := by positivity
            nlinarith [mul_le_mul_of_nonneg_right h2 h3]
          · simpa using hp
      _ ≤ (d.m * d.mass x) ^ 2 * CM := by
          rw [← Finset.mul_sum]; gcongr; exact S.moment x
      _ ≤ (d.m * d.mass x) ^ 2 * (1 + CM) ^ 4 := by
          gcongr
          nlinarith [one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ 1 + CM),
            show (1 + CM) ^ 4 = (1 + CM) ^ 3 * (1 + CM) by ring]
      _ = _ := by ring
  refine ⟨?_, fun I J hx => ?_⟩
  · have h := key 1 Finset.univ zero_le_one fun z _ =>
      pair_one_le_H P.δ_pos.le (pair_rho_nonneg d x z)
    have e : (restr Finset.univ *ᵥ fun z => d.C z x) = fun z => d.C z x := by
      funext z
      rw [pair_restr_apply, ite_eq_left (Finset.mem_univ z)]
    rwa [e, one_mul] at h
  · have h1 := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le (pair_rhoPair_nonneg d I J)
    exact key _ J (by linarith) fun z hz =>
      P.pair_H_mono (pair_rhoPair_nonneg d I J) (pair_rhoPair_le d hx hz)

end Drift

/-! ### Rectangles of sides at most `3ℓ_s/2` and the frozen coordinates -/

section Frozen

variable {d d₀ : RespData l} {C₀ a M δ ζ b CM A : ℝ} {k : ℕ}

/-- §14.9: a rectangle of sides at most `3ℓ_s/2` is covered by at most four rectangles of sides at
most `ℓ_s` inside it. -/
theorem pair_rect_split {t : ℝ} {I : Finset (Site l)} (hI : Pair_Rect d t I) (ht : t ≤ 3 / 2)
    (hℓ : 24 ≤ 1 / Real.sqrt d.h) :
    ∃ Ip : Bool × Bool → Finset (Site l), (∀ p, Pair_Rect d 1 (Ip p) ∧ Ip p ⊆ I) ∧
      ∀ x ∈ I, ∃ p, x ∈ Ip p := by
  obtain ⟨x₀, a₁, b₁, h1, h2, rfl⟩ := hI
  set n := ⌊1 / Real.sqrt d.h⌋₊ with hn
  have hℓ0 : 0 ≤ 1 / Real.sqrt d.h := by linarith
  have hn1 : (n : ℝ) ≤ 1 / Real.sqrt d.h := Nat.floor_le hℓ0
  have hn2 : 1 / Real.sqrt d.h < n + 1 := Nat.lt_floor_add_one _
  have hside : ∀ {q : ℕ}, (q : ℝ) ≤ t / Real.sqrt d.h → q ≤ 2 * n := by
    intro q hq
    have : (q : ℝ) ≤ 2 * n := by
      rw [div_eq_mul_one_div] at hq
      nlinarith
    exact_mod_cast this
  have ha := hside h1
  have hb := hside h2
  let lo : Bool → ℕ := fun i => if i then n else 0
  let len : ℕ → Bool → ℕ := fun q i => if i then q - n else min q n
  have hlen : ∀ {q : ℕ}, q ≤ 2 * n → ∀ i, len q i ≤ n := by
    intro q hq i
    cases i
    · exact min_le_right _ _
    · change q - n ≤ n; omega
  have hlo : ∀ q i j, j < len q i → lo i + j < q := by
    intro q i j hj
    cases i
    · change 0 + j < q
      have : j < min q n := hj
      have := min_le_left q n
      omega
    · change n + j < q
      have : j < q - n := hj
      omega
  have hex : ∀ q j, j < q → ∃ i, ∃ j' < len q i, j = lo i + j' := by
    intro q j hj
    by_cases h : j < n
    · exact ⟨false, j, lt_min hj h, by change j = 0 + j; omega⟩
    · exact ⟨true, j - n, by change j - n < q - n; omega, by change j = n + (j - n); omega⟩
  have hn3 : ∀ {q : ℕ}, q ≤ n → (q : ℝ) ≤ 1 / Real.sqrt d.h := fun {q} hq =>
    (show (q : ℝ) ≤ n by exact_mod_cast hq).trans hn1
  refine ⟨fun p => rect (x₀ + ((lo p.1 : ZMod l), (lo p.2 : ZMod l))) (len a₁ p.1) (len b₁ p.2),
    fun p => ⟨⟨_, _, _, hn3 (hlen ha _), hn3 (hlen hb _), rfl⟩, fun x hx => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hi, hj⟩ := Finset.mem_product.1 hij
    refine Finset.mem_image.2 ⟨(lo p.1 + i, lo p.2 + j), Finset.mem_product.2
      ⟨Finset.mem_range.2 (hlo _ _ _ (Finset.mem_range.1 hi)),
        Finset.mem_range.2 (hlo _ _ _ (Finset.mem_range.1 hj))⟩, ?_⟩
    ext <;> simp [add_assoc]
  · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hi, hj⟩ := Finset.mem_product.1 hij
    obtain ⟨p, i', hi', e1⟩ := hex a₁ i (Finset.mem_range.1 hi)
    obtain ⟨q, j', hj', e2⟩ := hex b₁ j (Finset.mem_range.1 hj)
    refine ⟨(p, q), Finset.mem_image.2 ⟨(i', j'), Finset.mem_product.2
      ⟨Finset.mem_range.2 hi', Finset.mem_range.2 hj'⟩, ?_⟩⟩
    subst e1 e2
    ext <;> simp [add_assoc]

/-- The bounds of a matrix `Y` in the mass `c⁰` used in (14.19) [wa:bounds]: `‖Y‖_mix ≤ t₁`,
`‖Ye_x‖_{4,c⁰} ≤ t₂√(Kc⁰_x)`, and for every admissible triple `(I, J, Z)`
`Z‖1_JY1_I‖_mix ≤ t₃` and `Z‖1_JYe_x‖_{4,c⁰} ≤ t₄√(Kc⁰_x)` at `x ∈ I`. -/
def Pair_Bounds (d₀ : RespData l) (adm : Finset (Site l) → Finset (Site l) → ℝ → Prop)
    (Y : Matrix (Site l) (Site l) ℂ) (t₁ t₂ t₃ t₄ : ℝ) : Prop :=
  MixLe d₀.mass Y t₁ ∧
    (∀ x, wNorm 4 d₀.mass (fun z => Y z x) ≤ t₂ * Real.sqrt (d₀.m * d₀.mass x)) ∧
    ∀ I J Z, adm I J Z →
      MixLe d₀.mass ((Z : ℂ) • (restr J * Y * restr I)) t₃ ∧
      ∀ x ∈ I, Z * wNorm 4 d₀.mass (restr J *ᵥ fun z => Y z x) ≤
        t₄ * Real.sqrt (d₀.m * d₀.mass x)

/-- `Pair_Bounds` for a finite sum. -/
theorem pair_bounds_sum (hc : ∀ x, 0 < d₀.mass x)
    {adm : Finset (Site l) → Finset (Site l) → ℝ → Prop} (hadm : ∀ I J Z, adm I J Z → 0 ≤ Z)
    {ι : Type*} (s : Finset ι) {Y : ι → Matrix (Site l) (Site l) ℂ} {t₁ t₂ t₃ t₄ : ι → ℝ}
    (h : ∀ i ∈ s, Pair_Bounds d₀ adm (Y i) (t₁ i) (t₂ i) (t₃ i) (t₄ i)) :
    Pair_Bounds d₀ adm (∑ i ∈ s, Y i) (∑ i ∈ s, t₁ i) (∑ i ∈ s, t₂ i) (∑ i ∈ s, t₃ i)
      (∑ i ∈ s, t₄ i) := by
  have e : ∀ x, (fun z => (∑ i ∈ s, Y i) z x) = ∑ i ∈ s, fun z => Y i z x := fun x => by
    funext z
    rw [Matrix.sum_apply, Finset.sum_apply]
  refine ⟨pair_mix_sum hc s fun i hi => (h i hi).1, fun x => ?_, fun I J Z hZ => ⟨?_, ?_⟩⟩
  · rw [e, Finset.sum_mul]
    exact (pair_w_sum (by norm_num) hc s _).trans
      (Finset.sum_le_sum fun i hi => (h i hi).2.1 x)
  · rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    exact pair_mix_sum hc s fun i hi => ((h i hi).2.2 I J Z hZ).1
  · intro x hx
    rw [e, mulVec_sum, Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_left (pair_w_sum (by norm_num) hc s _) (hadm I J Z hZ)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => ((h i hi).2.2 I J Z hZ).2 x hx

/-- `Pair_Bounds` for a multiple. -/
theorem pair_bounds_smul (hc : ∀ x, 0 < d₀.mass x)
    {adm : Finset (Site l) → Finset (Site l) → ℝ → Prop} {Y : Matrix (Site l) (Site l) ℂ}
    {t₁ t₂ t₃ t₄ : ℝ} (q : ℝ) (h : Pair_Bounds d₀ adm Y t₁ t₂ t₃ t₄) :
    Pair_Bounds d₀ adm ((q : ℂ) • Y) (|q| * t₁) (|q| * t₂) (|q| * t₃) (|q| * t₄) := by
  have hq : ‖(q : ℂ)‖ = |q| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have e : ∀ x, (fun z => ((q : ℂ) • Y) z x) = (q : ℂ) • fun z => Y z x := fun x => by
    funext z; rfl
  refine ⟨hq ▸ pair_mix_smul hc _ h.1, fun x => ?_, fun I J Z hZ => ⟨?_, fun x hx => ?_⟩⟩
  · rw [e, pair_w_smul (by norm_num) hc, hq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2.1 x) (abs_nonneg _)
  · rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]
    exact hq ▸ pair_mix_smul hc _ (h.2.2 I J Z hZ).1
  · rw [e, mulVec_smul, pair_w_smul (by norm_num) hc, hq, mul_assoc |q| t₄]
    calc _ = |q| * (Z * wNorm 4 d₀.mass (restr J *ᵥ fun z => Y z x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((h.2.2 I J Z hZ).2 x hx) (abs_nonneg _)

/-- `Pair_Bounds` is monotone in the bounds. -/
theorem pair_bounds_mono (hc : ∀ x, 0 < d₀.mass x)
    {adm : Finset (Site l) → Finset (Site l) → ℝ → Prop} {Y : Matrix (Site l) (Site l) ℂ}
    {t₁ t₂ t₃ t₄ u₁ u₂ u₃ u₄ : ℝ} (h : Pair_Bounds d₀ adm Y t₁ t₂ t₃ t₄) (h1 : t₁ ≤ u₁)
    (h2 : t₂ ≤ u₂) (h3 : t₃ ≤ u₃) (h4 : t₄ ≤ u₄) : Pair_Bounds d₀ adm Y u₁ u₂ u₃ u₄ :=
  ⟨pair_mix_le hc h.1 h1, fun x => (h.2.1 x).trans
      (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)),
    fun I J Z hZ => ⟨pair_mix_le hc (h.2.2 I J Z hZ).1 h3, fun x hx =>
      ((h.2.2 I J Z hZ).2 x hx).trans (mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _))⟩⟩

/-- The diagonal entry of `D_s = R_uR_s^{−1}`. -/
def pair_ratio (d₀ d : RespData l) (x : Site l) : ℝ :=
  Real.sqrt (d₀.β * d₀.y x) / Real.sqrt (d.β * d.y x)

/-- `cD⁴ = (β₀/β)c⁰` for `D = R_uR_s^{−1}` and equal `𝔪`. -/
theorem pair_ratio_four (h0 : RootState d₀) (h : RootState d) (hm : d₀.m = d.m) (x : Site l) :
    0 < pair_ratio d₀ d x ∧ pair_ratio d₀ d x ^ 2 = d₀.β * d₀.y x / (d.β * d.y x) ∧
      d.mass x * pair_ratio d₀ d x ^ 4 = d₀.β / d.β * d₀.mass x := by
  have hy0 := (pair_ward d₀ h0).1 x
  have hy := (pair_ward d h).1 x
  have hb0 := h0.1
  have hb := h.1
  have hmm := h.2.1
  have e : pair_ratio d₀ d x ^ 2 = d₀.β * d₀.y x / (d.β * d.y x) := by
    rw [pair_ratio, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  refine ⟨by unfold pair_ratio; positivity, e, ?_⟩
  rw [show pair_ratio d₀ d x ^ 4 = (pair_ratio d₀ d x ^ 2) ^ 2 by ring, e, RespData.mass,
    RespData.mass, RespData.h, RespData.h, hm]
  field_simp

/-- The action of `D_s`. -/
theorem pair_ratio_apply (d₀ d : RespData l) (z : Site l → ℂ) (x : Site l) :
    (ratioDiag d₀ d *ᵥ z) x = (pair_ratio d₀ d x : ℂ) * z x := by
  rw [ratioDiag, mulVec_diagonal]; rfl

/-- §14.9, frozen coordinates: `‖D_sz‖_{4,c⁰} = (β₀/β)^{1/4}‖z‖_{4,c}`. -/
theorem pair_freeze_four (h0 : RootState d₀) (h : RootState d) (hm : d₀.m = d.m)
    (z : Site l → ℂ) :
    wNorm 4 d₀.mass (ratioDiag d₀ d *ᵥ z) = (d₀.β / d.β) ^ (1 / 4 : ℝ) * wNorm 4 d.mass z := by
  have hc0 := (pair_ward d₀ h0).2.1
  have hc := (pair_ward d h).2.1
  have hr : 0 < d₀.β / d.β := div_pos h0.1 h.1
  have hN := pair_w_nonneg 4 hc z
  refine (pow_left_inj₀ (pair_w_nonneg 4 hc0 _) (by positivity) (by norm_num : 4 ≠ 0)).1 ?_
  have e : ((d₀.β / d.β) ^ (1 / 4 : ℝ)) ^ 4 = d₀.β / d.β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  rw [mul_pow, e, pair_w_four_pow hc0, pair_w_four_pow hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨p, -, q⟩ := pair_ratio_four h0 h hm x
  have h1 := (hc0 x).ne'
  have h2 := (hc x).ne'
  rw [pair_ratio_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg p.le, mul_pow,
    div_eq_iff h1]
  calc _ = d.mass x * pair_ratio d₀ d x ^ 4 * ‖z x‖ ^ 4 / d.mass x := by field_simp
    _ = _ := by rw [q]; ring

/-- §14.9, frozen coordinates: `‖D_sx‖_{4/3,c} = (β₀/β)^{1/4}‖x‖_{4/3,c⁰}`. -/
theorem pair_freeze_fourThirds (h0 : RootState d₀) (h : RootState d) (hm : d₀.m = d.m)
    (z : Site l → ℂ) :
    wNorm (4 / 3) d.mass (ratioDiag d₀ d *ᵥ z) =
      (d₀.β / d.β) ^ (1 / 4 : ℝ) * wNorm (4 / 3) d₀.mass z := by
  have hc0 := (pair_ward d₀ h0).2.1
  have hc := (pair_ward d h).2.1
  have hr : 0 < d₀.β / d.β := div_pos h0.1 h.1
  have e : ∀ x, d.mass x ^ (1 - (4 / 3 : ℝ) / 2) * ‖(ratioDiag d₀ d *ᵥ z) x‖ ^ (4 / 3 : ℝ) =
      (d₀.β / d.β) ^ (1 / 3 : ℝ) *
        (d₀.mass x ^ (1 - (4 / 3 : ℝ) / 2) * ‖z x‖ ^ (4 / 3 : ℝ)) := fun x => by
    obtain ⟨p, -, q⟩ := pair_ratio_four h0 h hm x
    rw [pair_ratio_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg p.le,
      Real.mul_rpow p.le (norm_nonneg _), show (1 : ℝ) - 4 / 3 / 2 = 1 / 3 by norm_num,
      ← mul_assoc, ← mul_assoc, ← Real.mul_rpow hr.le (hc0 x).le, ← q,
      Real.mul_rpow (hc x).le (by positivity)]
    congr 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul p.le]; norm_num
  unfold wNorm
  simp_rw [e]
  rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun x _ =>
    mul_nonneg (Real.rpow_nonneg (hc0 x).le _) (Real.rpow_nonneg (norm_nonneg _) _)),
    ← Real.rpow_mul hr.le]
  norm_num

/-- `D_u = 1` at the start of the window. -/
theorem pair_ratio_self (h0 : RootState d₀) : ratioDiag d₀ d₀ = 1 := by
  have h : ∀ x, 0 < d₀.β * d₀.y x := fun x => mul_pos h0.1 ((pair_ward d₀ h0).1 x)
  rw [ratioDiag, ← diagonal_one]
  congr 1
  funext x
  rw [div_self (Real.sqrt_pos.2 (h x)).ne', Complex.ofReal_one]

/-- §14.9: the frozen form of the bounds of one state. A matrix `X` with the four bounds in the mass
`c` of the state, for rectangles of sides at most `ℓ_s` and the factor `H₁(ρ_IJ)`, gives the bounds
of `D_sXD_s` in the mass `c⁰` at the factor `48(β₀/β)`, for rectangles of sides at most `3ℓ_s/2` and
every factor `0 ≤ Z ≤ H₁(ρ_IJ)`. -/
theorem Pair_State.pair_freeze (S : Pair_State d C₀ a M δ ζ b k CM A) (P : Pair_Par δ ζ b k)
    (h0 : RootState d₀) (hy0 : ∀ x, 1 / 2 ≤ d₀.y x) (hm : d₀.m = d.m) (hβ : d.β ≤ d₀.β)
    {adm : Finset (Site l) → Finset (Site l) → ℝ → Prop}
    (hadm : ∀ I J Z, adm I J Z → 0 ≤ Z ∧ Pair_Rect d (3 / 2) I ∧ Pair_Rect d (3 / 2) J ∧
      Z ≤ pair_H δ ζ b k (rhoPair d I J))
    {X : Matrix (Site l) (Site l) ℂ} {t₁ t₂ t₃ t₄ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (ht₃ : 0 ≤ t₃) (ht₄ : 0 ≤ t₄) (h1 : MixLe d.mass X t₁)
    (h2 : ∀ x, wNorm 4 d.mass (fun z => X z x) ≤ t₂ * Real.sqrt (d.m * d.mass x))
    (h3 : ∀ I J, Pair_Rect d 1 I → Pair_Rect d 1 J →
      MixLe d.mass (((pair_H δ ζ b k (rhoPair d I J) : ℝ) : ℂ) • (restr J * X * restr I)) t₃ ∧
      ∀ x ∈ I, pair_H δ ζ b k (rhoPair d I J) *
        wNorm 4 d.mass (restr J *ᵥ fun z => X z x) ≤ t₄ * Real.sqrt (d.m * d.mass x)) :
    Pair_Bounds d₀ adm (ratioDiag d₀ d * X * ratioDiag d₀ d) (48 * (d₀.β / d.β) * t₁)
      (48 * (d₀.β / d.β) * t₂) (48 * (d₀.β / d.β) * t₃) (48 * (d₀.β / d.β) * t₄) := by
  classical
  have hc0 := (pair_ward d₀ h0).2.1
  have hc := (pair_ward d S.root).2.1
  have hr1 : 1 ≤ d₀.β / d.β := by rw [le_div_iff₀ S.root.1]; linarith
  set r := d₀.β / d.β with hr
  have hr0 : 0 < r := by linarith
  set ρ := r ^ (1 / 4 : ℝ) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hr0 _
  have hρr : ρ ≤ r := by
    calc ρ ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
      _ = r := Real.rpow_one r
  have hρ2 : ρ * ρ ≤ r := by
    calc ρ * ρ = r ^ (1 / 4 + 1 / 4 : ℝ) := by rw [hρ, ← Real.rpow_add hr0]
      _ ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
      _ = r := Real.rpow_one r
  set D := ratioDiag d₀ d with hD
  -- the mixed norm in frozen coordinates
  have key : ∀ {Y : Matrix (Site l) (Site l) ℂ} {t : ℝ}, 0 ≤ t → MixLe d.mass Y t →
      MixLe d₀.mass (D * Y * D) (r * t) := by
    intro Y t ht hY x
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, pair_freeze_four h0 S.root hm]
    have h5 := hY (D *ᵥ x)
    rw [pair_freeze_fourThirds h0 S.root hm] at h5
    have hx := pair_w_nonneg (4 / 3) hc0 x
    calc _ ≤ ρ * (t * (ρ * wNorm (4 / 3) d₀.mass x)) := by gcongr
      _ = ρ * ρ * (t * wNorm (4 / 3) d₀.mass x) := by ring
      _ ≤ r * (t * wNorm (4 / 3) d₀.mass x) := by gcongr
      _ = _ := by ring
  -- the columns in frozen coordinates
  have hcomm : ∀ (J : Finset (Site l)), restr J * D = D * restr J := fun J => by
    rw [hD, ratioDiag, restr, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext x; ring
  have hDx : ∀ x, pair_ratio d₀ d x * Real.sqrt (d.m * d.mass x) ≤
      3 * Real.sqrt (d₀.m * d₀.mass x) := by
    intro x
    obtain ⟨p, q, -⟩ := pair_ratio_four h0 S.root hm x
    have hmx := mul_pos S.root.2.1 (hc x)
    have hmx0 := mul_pos h0.2.1 (hc0 x)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hmx.le, Real.sq_sqrt hmx0.le, q]
    have y1 := S.y_ge x
    have y2 := S.y_le x
    have y3 := hy0 x
    have b1 := S.root.1
    have b2 := h0.1
    have hmm := S.root.2.1
    have e1 : d₀.β * d₀.y x / (d.β * d.y x) * (d.m * d.mass x) = d₀.β * d₀.y x * d.y x := by
      have : 0 < d.y x := by linarith
      rw [RespData.mass, RespData.h]; field_simp
    have e2 : d₀.m * d₀.mass x = d₀.β * d₀.y x ^ 2 := by
      rw [RespData.mass, RespData.h, hm]; field_simp
    rw [e1, e2]
    have : 0 < d₀.β * d₀.y x := by have : 0 < d₀.y x := by linarith
                                   positivity
    nlinarith
  have keyc : ∀ (J : Finset (Site l)) x, wNorm 4 d₀.mass (restr J *ᵥ fun z => (D * X * D) z x) =
      pair_ratio d₀ d x * (ρ * wNorm 4 d.mass (restr J *ᵥ fun z => X z x)) := by
    intro J x
    have p := (pair_ratio_four h0 S.root hm x).1
    have e : (fun z => (D * X * D) z x) = (pair_ratio d₀ d x : ℂ) • (D *ᵥ fun z => X z x) := by
      funext z
      rw [Pi.smul_apply, hD, pair_ratio_apply, ratioDiag, mul_diagonal, diagonal_mul, smul_eq_mul]
      rw [mul_comm]; rfl
    rw [e, mulVec_smul, mulVec_mulVec, hcomm, ← mulVec_mulVec, pair_w_smul (by norm_num) hc0,
      pair_freeze_four h0 S.root hm, Complex.norm_real, Real.norm_of_nonneg p.le]
  have hcol : ∀ {n t : ℝ} x, 0 ≤ t → n ≤ t * Real.sqrt (d.m * d.mass x) →
      pair_ratio d₀ d x * (ρ * n) ≤ 3 * r * t * Real.sqrt (d₀.m * d₀.mass x) := by
    intro n t x ht hn
    have p := (pair_ratio_four h0 S.root hm x).1
    calc _ ≤ pair_ratio d₀ d x * (r * (t * Real.sqrt (d.m * d.mass x))) := by
          have h7 : ρ * n ≤ r * (t * Real.sqrt (d.m * d.mass x)) :=
            (mul_le_mul_of_nonneg_left hn hρ0.le).trans
              (mul_le_mul_of_nonneg_right hρr (by positivity))
          exact mul_le_mul_of_nonneg_left h7 p.le
      _ = r * t * (pair_ratio d₀ d x * Real.sqrt (d.m * d.mass x)) := by ring
      _ ≤ r * t * (3 * Real.sqrt (d₀.m * d₀.mass x)) :=
          mul_le_mul_of_nonneg_left (hDx x) (by positivity)
      _ = _ := by ring
  have hru : ∀ K : Finset (Site l), ¬ K.Nonempty → restr K = 0 := fun K hK => by
    rw [Finset.not_nonempty_iff_eq_empty.1 hK]; ext i j; simp [restr]
  -- subdivision
  have hsub : ∀ I J Z, adm I J Z → ∀ I' J' : Finset (Site l), I' ⊆ I → J' ⊆ J →
      I'.Nonempty → J'.Nonempty → Z ≤ pair_H δ ζ b k (rhoPair d I' J') :=
    fun I J Z hZ I' J' hI hJ hI' hJ' => (hadm I J Z hZ).2.2.2.trans
      (P.pair_H_mono (pair_rhoPair_nonneg d I J) (pair_rhoPair_anti d hI hJ hI' hJ'))
  refine ⟨pair_mix_le hc0 (key ht₁ h1) ?_, fun x => ?_, fun I J Z hZ => ⟨?_, fun x hx => ?_⟩⟩
  · nlinarith [mul_nonneg hr0.le ht₁]
  · have e := keyc Finset.univ x
    have eu : ∀ v : Site l → ℂ, restr Finset.univ *ᵥ v = v := fun v => by
      funext z; rw [pair_restr_apply, ite_eq_left (Finset.mem_univ z)]
    rw [eu, eu] at e
    rw [e]
    refine (hcol x ht₂ (h2 x)).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    nlinarith [mul_nonneg hr0.le ht₂]
  · obtain ⟨hZ0, hI, hJ, -⟩ := hadm I J Z hZ
    obtain ⟨Ip, hIp, hIc⟩ := pair_rect_split hI le_rfl S.ell_ge
    obtain ⟨Jp, hJp, hJc⟩ := pair_rect_split hJ le_rfl S.ell_ge
    have e1 : MixLe d.mass (restr J * ((Z : ℂ) • X) * restr I)
        ((Fintype.card (Bool × Bool) : ℝ) ^ 2 * t₃) := by
      refine pair_mix_cover hc hIc hJc fun i j x => ?_
      have hx0 := pair_w_nonneg (4 / 3) hc x
      by_cases hIn : (Ip i).Nonempty
      swap
      · rw [hru _ hIn, Matrix.mul_zero, zero_mulVec]
        have := pair_w_scale (p := 4) (by norm_num) hc le_rfl (x := (0 : Site l → ℂ)) (y := 0)
          (by simp)
        rw [zero_mul] at this
        rw [this]; positivity
      by_cases hJn : (Jp j).Nonempty
      swap
      · rw [hru _ hJn, Matrix.zero_mul, Matrix.zero_mul, zero_mulVec]
        have := pair_w_scale (p := 4) (by norm_num) hc le_rfl (x := (0 : Site l → ℂ)) (y := 0)
          (by simp)
        rw [zero_mul] at this
        rw [this]; positivity
      have e2 := (h3 _ _ (hIp i).1 (hJp j).1).1 x
      have e3 := hsub I J Z hZ _ _ (hIp i).2 (hJp j).2 hIn hJn
      have e4 : (0 : ℝ) ≤ pair_H δ ζ b k (rhoPair d (Ip i) (Jp j)) := hZ0.trans e3
      rw [smul_mulVec, pair_w_smul (by norm_num) hc, Complex.norm_real,
        Real.norm_of_nonneg e4] at e2
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, pair_w_smul (by norm_num) hc,
        Complex.norm_real, Real.norm_of_nonneg hZ0]
      exact (mul_le_mul_of_nonneg_right e3 (pair_w_nonneg 4 hc _)).trans e2
    have e2 := key (by positivity) e1
    have e3 : D * (restr J * ((Z : ℂ) • X) * restr I) * D =
        (Z : ℂ) • (restr J * (D * X * D) * restr I) := by
      have : restr J * (D * X * D) * restr I = D * (restr J * X * restr I) * D := by
        calc _ = (restr J * D) * X * (D * restr I) := by simp only [Matrix.mul_assoc]
          _ = (D * restr J) * X * (restr I * D) := by rw [hcomm, hcomm]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e3] at e2
    refine pair_mix_le hc0 e2 ?_
    simp only [Fintype.card_prod, Fintype.card_bool]
    push_cast
    nlinarith [mul_nonneg hr0.le ht₃]
  · obtain ⟨hZ0, hI, hJ, -⟩ := hadm I J Z hZ
    obtain ⟨Ip, hIp, hIc⟩ := pair_rect_split hI le_rfl S.ell_ge
    obtain ⟨Jp, hJp, hJc⟩ := pair_rect_split hJ le_rfl S.ell_ge
    obtain ⟨i, hi⟩ := hIc x hx
    have hmx := mul_pos S.root.2.1 (hc x)
    set v : Site l → ℂ := fun z => X z x with hv
    have e1 : wNorm 4 d.mass (restr J *ᵥ v) ≤ ∑ j, wNorm 4 d.mass (restr (Jp j) *ᵥ v) := by
      choose! ψ hψ using hJc
      have hdec : restr J *ᵥ v =
          ∑ j, restr (J.filter fun z => ψ z = j) *ᵥ v := by
        funext z
        rw [Finset.sum_apply]
        simp only [pair_restr_apply, Finset.mem_filter]
        by_cases hz : z ∈ J
        · simp [hz]
        · simp [hz]
      rw [hdec]
      refine (pair_w_sum (by norm_num) hc _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine pair_restr_mono (by norm_num) hc (fun z hz => ?_) v
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
      exact hz2 ▸ hψ z hz1
    have e2 : Z * wNorm 4 d.mass (restr J *ᵥ v) ≤
        4 * t₄ * Real.sqrt (d.m * d.mass x) := by
      refine (mul_le_mul_of_nonneg_left e1 hZ0).trans ?_
      rw [Finset.mul_sum]
      calc _ ≤ ∑ _j : Bool × Bool, t₄ * Real.sqrt (d.m * d.mass x) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hJn : (Jp j).Nonempty
            · exact (mul_le_mul_of_nonneg_right (hsub I J Z hZ _ _ (hIp i).2 (hJp j).2 ⟨x, hi⟩
                hJn) (pair_w_nonneg 4 hc _)).trans ((h3 _ _ (hIp i).1 (hJp j).1).2 x hi)
            · rw [hru _ hJn, zero_mulVec]
              have := pair_w_scale (p := 4) (by norm_num) hc le_rfl (x := (0 : Site l → ℂ))
                (y := 0) (by simp)
              rw [zero_mul] at this
              rw [this, mul_zero]; positivity
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
              nsmul_eq_mul]
            push_cast; ring
    rw [keyc]
    calc _ = pair_ratio d₀ d x * (ρ * (Z * wNorm 4 d.mass (restr J *ᵥ v))) := by ring
      _ ≤ 3 * r * (4 * t₄) * Real.sqrt (d₀.m * d₀.mass x) := hcol x (by positivity) e2
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          nlinarith [mul_nonneg hr0.le ht₄]

end Frozen

/-! ### The window: the integrated drift and (14.19) [wa:bounds] -/

section Window

/-- The states of a window of §14.9 at `s_0 = u < ⋯ < s_n`: equal `𝔪`, widths `β_u ≥ β_i ≥ β_u/R`,
the weight parameters with the ramp `ζ_i`, and every state satisfies `Pair_State` with the same
`A`. -/
structure Pair_Window (ds : ℕ → RespData l) (n : ℕ) (C₀ a M δ b : ℝ) (ζ : ℕ → ℝ) (k : ℕ)
    (CM A R : ℝ) : Prop where
  /-- The weight parameters. -/
  par : ∀ i ≤ n, Pair_Par δ (ζ i) b k
  /-- The states. -/
  state : ∀ i ≤ n, Pair_State (ds i) C₀ a M δ (ζ i) b k CM A
  /-- The scale `𝔪` is constant. -/
  m_eq : ∀ i ≤ n, (ds 0).m = (ds i).m
  /-- The width decreases. -/
  β_le : ∀ i ≤ n, (ds i).β ≤ (ds 0).β
  /-- The window is short: `β_u ≤ Rβ_i`. -/
  β_ge : ∀ i ≤ n, (ds 0).β ≤ R * (ds i).β

/-- The admissible pairs of a window: `I, J` are rectangles of sides at most `3ℓ_i/2` at every node
(rectangles eligible at the right end of a window of length `100/k`), and `0 ≤ Z ≤ H₁(ρ_IJ)` at
every node. -/
def pair_adm (ds : ℕ → RespData l) (n : ℕ) (δ b : ℝ) (ζ : ℕ → ℝ) (k : ℕ)
    (I J : Finset (Site l)) (Z : ℝ) : Prop :=
  0 ≤ Z ∧ ∀ i ≤ n, Pair_Rect (ds i) (3 / 2) I ∧ Pair_Rect (ds i) (3 / 2) J ∧
    Z ≤ pair_H δ (ζ i) b k (rhoPair (ds i) I J)

/-- The drift `D_sC𝒱CD_s` of §14.9 in frozen coordinates. -/
def pair_dr (d₀ d : RespData l) : Matrix (Site l) (Site l) ℂ :=
  ratioDiag d₀ d * (d.C * d.Vc * d.C) * ratioDiag d₀ d

/-- §14.9, the integrated drift over a window: with `ϑ = (1 + log M)/√K` and `ΣΔ_i ≤ R`,
the global drift costs `CA²ϑ` in the mixed norm and `CAϑ` on a normalized column; the weighted pair
drift costs `CA^{4.4}ϑ`, and `CA^{2.2}ϑ` on a normalized column. -/
theorem pair_window_drift (C₀ a δ CM R : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (ds : ℕ → RespData l) (n : ℕ) (M b : ℝ) (ζ : ℕ → ℝ)
      (k : ℕ) (A : ℝ) (Δ : ℕ → ℝ), Pair_Window ds n C₀ a M δ b ζ k CM A R →
      (∀ i < n, 0 ≤ Δ i) → ∑ i ∈ Finset.range n, Δ i ≤ R →
      Pair_Bounds (ds 0) (pair_adm ds n δ b ζ k)
        (∑ i ∈ Finset.range n, (Δ i : ℂ) • pair_dr (ds 0) (ds i))
        (C * A ^ 2 * ((1 + Real.log M) / Real.sqrt (ds 0).m))
        (C * A * ((1 + Real.log M) / Real.sqrt (ds 0).m))
        (C * A ^ (4.4 : ℝ) * ((1 + Real.log M) / Real.sqrt (ds 0).m))
        (C * A ^ (2.2 : ℝ) * ((1 + Real.log M) / Real.sqrt (ds 0).m)) := by
  obtain ⟨C, hC, h⟩ := pair_drift C₀ a δ CM hC₀ ha
  refine ⟨48 * R * R * C, by positivity, ?_⟩
  intro l _ ds n M b ζ k A Δ W hΔ hΔs
  have S0 := W.state 0 (Nat.zero_le n)
  have hc0 := (pair_ward (ds 0) S0.root).2.1
  have hA0 : 0 < A := by linarith [S0.A_ge]
  have hlog : 0 < Real.log M := Real.log_pos S0.M_gt
  set θ := (1 + Real.log M) / Real.sqrt (ds 0).m with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hone : ∀ i ∈ Finset.range n, Pair_Bounds (ds 0) (pair_adm ds n δ b ζ k)
      ((Δ i : ℂ) • pair_dr (ds 0) (ds i)) (Δ i * (48 * R * (C * A ^ 2 * θ)))
      (Δ i * (48 * R * (C * A * θ))) (Δ i * (48 * R * (C * A ^ (4.4 : ℝ) * θ)))
      (Δ i * (48 * R * (C * A ^ (2.2 : ℝ) * θ))) := by
    intro i hi
    have hin := Finset.mem_range.1 hi
    have hi' : i ≤ n := hin.le
    have S := W.state i hi'
    have P := W.par i hi'
    obtain ⟨g1, g2, g3⟩ := h l (ds i) M (ζ i) b k A P S
    rw [← W.m_eq i hi'] at g1 g3
    have hrR : (ds 0).β / (ds i).β ≤ R := by
      rw [div_le_iff₀ S.root.1]; exact W.β_ge i hi'
    have hB := S.pair_freeze P S0.root S0.y_ge (W.m_eq i hi') (W.β_le i hi')
      (adm := pair_adm ds n δ b ζ k)
      (fun I J Z hZ => ⟨hZ.1, (hZ.2 i hi').1, (hZ.2 i hi').2.1, (hZ.2 i hi').2.2⟩)
      (t₁ := C * A ^ 2 * θ) (t₂ := C * A * θ) (t₃ := C * A ^ (4.4 : ℝ) * θ)
      (t₄ := C * A ^ (2.2 : ℝ) * θ) (by positivity) (by positivity) (by positivity)
      (by positivity) g1 (fun x => by have := g2 x; rw [← W.m_eq i hi'] at this ⊢; exact this)
      (fun I J hI hJ => by have := g3 I J hI hJ; rwa [← W.m_eq i hi'])
    have h1 := pair_bounds_smul hc0 (Δ i) hB
    rw [abs_of_nonneg (hΔ i hin)] at h1
    have hΔi := hΔ i hin
    refine pair_bounds_mono hc0 h1 ?_ ?_ ?_ ?_ <;> gcongr
  have hsum := pair_bounds_sum hc0 (fun I J Z hZ => hZ.1) (Finset.range n) hone
  simp only [← Finset.sum_mul] at hsum
  have hf : ∀ {t : ℝ}, 0 ≤ t → (∑ i ∈ Finset.range n, Δ i) * (48 * R * t) ≤ 48 * R * R * t := by
    intro t ht
    calc _ ≤ R * (48 * R * t) := by gcongr
      _ = _ := by ring
  refine pair_bounds_mono hc0 hsum ((hf (by positivity)).trans_eq (by ring))
    ((hf (by positivity)).trans_eq (by ring)) ((hf (by positivity)).trans_eq (by ring))
    ((hf (by positivity)).trans_eq (by ring))

/-- §14.9, the endpoint `D_sC_sD_s` of a window in the mass `c⁰`: `CA²`, `C`, `CA^{2.2}` and `C` in
the four bounds. -/
theorem pair_window_end {ds : ℕ → RespData l} {n : ℕ} {C₀ a M δ b : ℝ} {ζ : ℕ → ℝ} {k : ℕ}
    {CM A R : ℝ} (W : Pair_Window ds n C₀ a M δ b ζ k CM A R) {i : ℕ} (hi : i ≤ n) :
    Pair_Bounds (ds 0) (pair_adm ds n δ b ζ k)
      (ratioDiag (ds 0) (ds i) * (ds i).C * ratioDiag (ds 0) (ds i))
      (48 * R * A ^ 2) (48 * R * (1 + CM)) (48 * R * (2 * A ^ (2.2 : ℝ))) (48 * R * (1 + CM)) := by
  have S0 := W.state 0 (Nat.zero_le n)
  have hc0 := (pair_ward (ds 0) S0.root).2.1
  have S := W.state i hi
  have P := W.par i hi
  have hc := (pair_ward (ds i) S.root).2.1
  have hA0 : 0 < A := by linarith [S0.A_ge]
  have hCM := (S.pair_J P).2.2
  have hrR : (ds 0).β / (ds i).β ≤ R := by
    rw [div_le_iff₀ S.root.1]; exact W.β_ge i hi
  have hB := S.pair_freeze P S0.root S0.y_ge (W.m_eq i hi) (W.β_le i hi)
    (adm := pair_adm ds n δ b ζ k)
    (fun I J Z hZ => ⟨hZ.1, (hZ.2 i hi).1, (hZ.2 i hi).2.1, (hZ.2 i hi).2.2⟩)
    (X := (ds i).C) (t₁ := A ^ 2) (t₂ := 1 + CM) (t₃ := 2 * A ^ (2.2 : ℝ))
    (t₄ := 1 + CM) (by positivity) (by positivity) (by positivity) (by positivity) S.line.1
    (fun x => (S.pair_end_col P x).1)
    (fun I J hI hJ => ⟨fun x => by
      have h1 := pair_one_le_H (ζ := ζ i) (b := b) (k := k) P.δ_pos.le
        (pair_rhoPair_nonneg (ds i) I J)
      rw [smul_mulVec, pair_w_smul (by norm_num) hc, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      exact (S.pair_block P hI hJ x).trans (mul_le_mul_of_nonneg_left
        (pair_restr_le (by norm_num) hc I x) (by positivity)),
      fun x hx => (S.pair_end_col P x).2 I J hx⟩)
  refine pair_bounds_mono hc0 hB ?_ ?_ ?_ ?_ <;> gcongr

/-- (14.19) [wa:bounds], for the endpoints minus the drift sum of a window: with
`𝓜 = D_nC_nD_n − C_u − Σ_iΔ_iD_iC_i𝒱_iC_iD_i` and `ϑ = (1 + log M)/√K`,
`‖𝓜‖_{mix,c⁰} ≤ CA²(1 + ϑ)` and `‖𝓜e_x‖_{4,c⁰} ≤ C(1 + Aϑ)√(Kc⁰_x)` globally, and for the admissible
pairs `Z‖1_J𝓜1_I‖_{mix,c⁰} ≤ CA^{2.2}(1 + A^{2.2}ϑ)` and
`Z‖1_J𝓜e_x‖_{4,c⁰} ≤ C(1 + A^{2.2}ϑ)√(Kc⁰_x)` at `x ∈ I`. -/
theorem pair_window_bounds (C₀ a δ CM R : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hR : 1 ≤ R)
    (hCM : 0 ≤ CM) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (ds : ℕ → RespData l) (n : ℕ) (M b : ℝ) (ζ : ℕ → ℝ)
      (k : ℕ) (A : ℝ) (Δ : ℕ → ℝ), Pair_Window ds n C₀ a M δ b ζ k CM A R →
      (∀ i < n, 0 ≤ Δ i) → ∑ i ∈ Finset.range n, Δ i ≤ R →
      Pair_Bounds (ds 0) (pair_adm ds n δ b ζ k)
        (ratioDiag (ds 0) (ds n) * (ds n).C * ratioDiag (ds 0) (ds n) - (ds 0).C -
          ∑ i ∈ Finset.range n, (Δ i : ℂ) • pair_dr (ds 0) (ds i))
        (C * A ^ 2 * (1 + (1 + Real.log M) / Real.sqrt (ds 0).m))
        (C * (1 + A * ((1 + Real.log M) / Real.sqrt (ds 0).m)))
        (C * A ^ (2.2 : ℝ) * (1 + A ^ (2.2 : ℝ) * ((1 + Real.log M) / Real.sqrt (ds 0).m)))
        (C * (1 + A ^ (2.2 : ℝ) * ((1 + Real.log M) / Real.sqrt (ds 0).m))) := by
  obtain ⟨C, hC, h⟩ := pair_window_drift C₀ a δ CM R hC₀ ha hR
  refine ⟨C + 192 * R * (1 + CM), by positivity, ?_⟩
  intro l _ ds n M b ζ k A Δ W hΔ hΔs
  have hdr := h l ds n M b ζ k A Δ W hΔ hΔs
  have S0 := W.state 0 (Nat.zero_le n)
  have hc0 := (pair_ward (ds 0) S0.root).2.1
  have hA0 : 0 < A := by linarith [S0.A_ge]
  have hlog : 0 < Real.log M := Real.log_pos S0.M_gt
  have h1 := pair_window_end W le_rfl
  have h2 := pair_window_end W (Nat.zero_le n)
  rw [pair_ratio_self S0.root, Matrix.one_mul, Matrix.mul_one] at h2
  set θ := (1 + Real.log M) / Real.sqrt (ds 0).m with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set Y1 := ratioDiag (ds 0) (ds n) * (ds n).C * ratioDiag (ds 0) (ds n)
  set Y3 := ∑ i ∈ Finset.range n, (Δ i : ℂ) • pair_dr (ds 0) (ds i)
  have h2' := pair_bounds_smul hc0 (-1) h2
  have h3' := pair_bounds_smul hc0 (-1) hdr
  have hsum := pair_bounds_sum hc0 (adm := pair_adm ds n δ b ζ k) (fun I J Z hZ => hZ.1)
    (Finset.univ : Finset (Fin 3))
    (Y := ![Y1, ((-1 : ℝ) : ℂ) • (ds 0).C, ((-1 : ℝ) : ℂ) • Y3])
    (t₁ := ![_, _, _]) (t₂ := ![_, _, _]) (t₃ := ![_, _, _]) (t₄ := ![_, _, _])
    (fun i _ => by
      fin_cases i
      · exact h1
      · exact h2'
      · exact h3')
  have eY : ∑ i, (![Y1, ((-1 : ℝ) : ℂ) • (ds 0).C, ((-1 : ℝ) : ℂ) • Y3] : Fin 3 → _) i =
      Y1 - (ds 0).C - Y3 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    rw [neg_one_smul, neg_one_smul, sub_eq_add_neg, sub_eq_add_neg]
  rw [eY] at hsum
  have hAA : A ^ (4.4 : ℝ) = A ^ (2.2 : ℝ) * A ^ (2.2 : ℝ) := by
    rw [← Real.rpow_add hA0]; norm_num
  have hA2 : 0 < A ^ (2.2 : ℝ) := Real.rpow_pos_of_pos hA0 _
  have hRC : 0 ≤ R * CM := by positivity
  have hR0 : 0 < R := by linarith
  refine pair_bounds_mono hc0 hsum ?_ ?_ ?_ ?_ <;>
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      abs_neg, abs_one, one_mul]
  · have g : (C + 192 * R * (1 + CM)) * A ^ 2 * (1 + θ) -
        (48 * R * A ^ 2 + 48 * R * A ^ 2 + C * A ^ 2 * θ) =
        C * A ^ 2 + 96 * R * A ^ 2 + 192 * (R * CM) * A ^ 2 +
          192 * R * (1 + CM) * A ^ 2 * θ := by ring
    have : 0 ≤ C * A ^ 2 + 96 * R * A ^ 2 + 192 * (R * CM) * A ^ 2 +
          192 * R * (1 + CM) * A ^ 2 * θ := by positivity
    linarith
  · have g : (C + 192 * R * (1 + CM)) * (1 + A * θ) -
        (48 * R * (1 + CM) + 48 * R * (1 + CM) + C * A * θ) =
        C + 96 * R * (1 + CM) + 192 * R * (1 + CM) * (A * θ) := by ring
    have : 0 ≤ C + 96 * R * (1 + CM) + 192 * R * (1 + CM) * (A * θ) := by positivity
    linarith
  · rw [hAA]
    have g : (C + 192 * R * (1 + CM)) * A ^ (2.2 : ℝ) * (1 + A ^ (2.2 : ℝ) * θ) -
        (48 * R * (2 * A ^ (2.2 : ℝ)) + 48 * R * (2 * A ^ (2.2 : ℝ)) +
          C * (A ^ (2.2 : ℝ) * A ^ (2.2 : ℝ)) * θ) =
        C * A ^ (2.2 : ℝ) + 192 * (R * CM) * A ^ (2.2 : ℝ) +
          192 * R * (1 + CM) * A ^ (2.2 : ℝ) * (A ^ (2.2 : ℝ) * θ) := by ring
    have : 0 ≤ C * A ^ (2.2 : ℝ) + 192 * (R * CM) * A ^ (2.2 : ℝ) +
          192 * R * (1 + CM) * A ^ (2.2 : ℝ) * (A ^ (2.2 : ℝ) * θ) := by positivity
    linarith
  · have g : (C + 192 * R * (1 + CM)) * (1 + A ^ (2.2 : ℝ) * θ) -
        (48 * R * (1 + CM) + 48 * R * (1 + CM) + C * A ^ (2.2 : ℝ) * θ) =
        C + 96 * R * (1 + CM) + 192 * R * (1 + CM) * (A ^ (2.2 : ℝ) * θ) := by ring
    have : 0 ≤ C + 96 * R * (1 + CM) + 192 * R * (1 + CM) * (A ^ (2.2 : ℝ) * θ) := by positivity
    linarith

end Window

/-! ### The states of the stopped bundle -/

section Bundle

/-- §14.9: the moments with a power of the pair weight from the fourth moments of §14.8 and the
fourth row of (14.12) [wa:decline]. For `pk < N` there are `δ_s > 0` and `C`, free of the
state and of `ζ ∈ [0, ζ']`, such that for `δ₁ ≤ δ_s` the bound `Q` of `∫D²`, `∫(δ_lρ)^ND²` and
`∫w⁴D²` gives `∫H₁^pD² ≤ CQ`. -/
theorem pair_moment {δR τ δl b : ℝ} {p k N : ℕ} (hN : p * k < N) (hδR : 0 < δR) (hδl : 0 < δl)
    (hδl1 : δl ≤ 1) (hb : 0 < b) (hτ : 0 < τ) :
    ∃ δs C : ℝ, 0 < δs ∧ 0 < C ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (x : Site l)
      (δ ζ ζ' Q : ℝ), (∀ z, 0 ≤ d.mass z) → 0 ≤ δ → δ ≤ δs → 0 ≤ ζ → ζ ≤ ζ' →
      ∑ z, d.mass z * d.D x z ^ 2 ≤ Q →
      ∑ z, d.mass z * (δl * d.rho x z) ^ N * d.D x z ^ 2 ≤ Q →
      ∑ z, d.mass z * rowWt δR ζ' b τ (rDist d 1 x z) ^ 4 * d.D x z ^ 2 ≤ Q →
      ∑ z, d.mass z * pair_H δ ζ b k (d.rho x z) ^ p * d.D x z ^ 2 ≤ C * Q := by
  obtain ⟨δs, C, hδs, hC, h⟩ := pair_H_pow_le (k := k) (δR := δR) (τ := τ) hN hδR hδl hδl1 hb hτ
  refine ⟨δs, 3 * C, hδs, by positivity, ?_⟩
  intro l _ d x δ ζ ζ' Q hc hδ hδs' hζ hζ' h1 h2 h3
  calc _ ≤ ∑ z, C * (d.mass z * d.D x z ^ 2 + d.mass z * (δl * d.rho x z) ^ N * d.D x z ^ 2 +
        d.mass z * rowWt δR ζ' b τ (rDist d 1 x z) ^ 4 * d.D x z ^ 2) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have hr := pair_rho_nonneg d x z
        have e1 : pair_H δ ζ b k (d.rho x z) ≤ pair_H δ ζ' b k (d.rho x z) := by
          unfold pair_H pair_W
          gcongr
        have e0 := pair_one_le_H (ζ := ζ) (b := b) (k := k) hδ hr
        have e2 := (pow_le_pow_left₀ (by linarith) e1 p).trans
          (h δ ζ' (d.rho x z) hδ hδs' (hζ.trans hζ') hr)
        have e3 := mul_le_mul_of_nonneg_left e2 (mul_nonneg (hc z) (sq_nonneg (d.D x z)))
        rw [rDist, div_one]
        linarith
    _ ≤ C * (Q + Q + Q) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        gcongr
    _ = _ := by ring

end Bundle

end Anderson2D.Stage
