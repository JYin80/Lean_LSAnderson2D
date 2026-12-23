module

public import Anderson2D.SiteTest.Scalar
public import Anderson2D.SiteTest.Entropy
public import Anderson2D.SiteTest.Closure

/-!
# The global smoothing

Ward duality for `C` and `C*`, and the bound `‖S‖_{4/3→4} ≲ A²` from `‖S‖_{2→4} ≤ A` and
decaying cell blocks (§7.2.5).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace Anderson2D.Probe


section Aux

variable {l : ℕ} [NeZero l]

/-- `‖x‖_{p,c} ≥ 0`. -/
private theorem gsm_wNorm_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (p : ℝ)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
    (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `‖x‖_{p,c}^p` is the weighted sum. -/
private theorem gsm_wNorm_rpow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {p : ℝ} (hp : 0 < p)
    (x : Site l → ℂ) :
    wNorm p c x ^ p = ∑ a, c a ^ (1 - p / 2) * ‖x a‖ ^ p := by
  have h0 : 0 ≤ ∑ a, c a ^ (1 - p / 2) * ‖x a‖ ^ p :=
    Finset.sum_nonneg fun a _ => mul_nonneg
      (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [wNorm, ← Real.rpow_mul h0, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- `‖x‖_{4,c}⁴ = ∑ |x_a|⁴/c_a`. -/
private theorem gsm_wNorm4_pow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x : Site l → ℂ) :
    wNorm 4 c x ^ 4 = ∑ a, ‖x a‖ ^ 4 / c a := by
  have h := gsm_wNorm_rpow hc (p := 4) (by norm_num) x
  rw [Real.rpow_ofNat] at h
  rw [h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat,
    div_eq_inv_mul]

/-- `‖0‖_{p,c} = 0`. -/
private theorem gsm_wNorm_zero (c : Site l → ℝ) {p : ℝ} (hp : p ≠ 0) :
    wNorm p c (0 : Site l → ℂ) = 0 := by
  simp [wNorm, Real.zero_rpow hp, Real.zero_rpow (inv_ne_zero hp)]

/-- Minkowski for `‖·‖_{4,c}`. -/
private theorem gsm_wNorm4_add {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (u v : Site l → ℂ) :
    wNorm 4 c (u + v) ≤ wNorm 4 c u + wNorm 4 c v := by
  set f : Site l → ℝ := fun a => c a ^ (-(1 / 4 : ℝ)) * ‖u a‖ with hf
  set g : Site l → ℝ := fun a => c a ^ (-(1 / 4 : ℝ)) * ‖v a‖ with hg
  have key : ∀ w : Site l → ℂ, wNorm 4 c w =
      (∑ a, |c a ^ (-(1 / 4 : ℝ)) * ‖w a‖| ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := by
    intro w
    unfold wNorm
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)),
      Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
    norm_num
  have h := Real.Lp_add_le Finset.univ f g (p := 4) (by norm_num)
  rw [key u, key v, key (u + v)]
  refine le_trans ?_ h
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => by positivity)
    (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  have hc0 : 0 ≤ c a ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (hc a).le _
  have e : |f a + g a| = c a ^ (-(1 / 4 : ℝ)) * (‖u a‖ + ‖v a‖) := by
    rw [abs_of_nonneg (by positivity)]
    simp only [hf, hg]
    ring
  rw [e, abs_of_nonneg (mul_nonneg hc0 (norm_nonneg _))]
  refine Real.rpow_le_rpow (mul_nonneg hc0 (norm_nonneg _)) ?_ (by norm_num)
  exact mul_le_mul_of_nonneg_left (by simpa using norm_add_le (u a) (v a)) hc0

/-- Minkowski for finite sums. -/
private theorem gsm_wNorm4_sum {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {ι : Type*}
    (s : Finset ι) (u : ι → Site l → ℂ) :
    wNorm 4 c (∑ i ∈ s, u i) ≤ ∑ i ∈ s, wNorm 4 c (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gsm_wNorm_zero c (show (4 : ℝ) ≠ 0 by norm_num)]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have := gsm_wNorm4_add hc (u i) (∑ x ∈ s, u x)
    linarith

/-- Homogeneity of `‖·‖_{p,c}` for complex scalars. -/
private theorem gsm_wNorm_cmul {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {p : ℝ} (hp : 0 < p)
    (z : ℂ) (x : Site l → ℂ) : wNorm p c (fun a => z * x a) = ‖z‖ * wNorm p c x := by
  unfold wNorm
  have e : ∀ a, c a ^ (1 - p / 2) * ‖z * x a‖ ^ p =
      ‖z‖ ^ p * (c a ^ (1 - p / 2) * ‖x a‖ ^ p) := by
    intro a
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    ring
  simp only [e]
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)),
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Homogeneity of `‖·‖_{p,c}` for positive real scalars. -/
private theorem gsm_wNorm_smul {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {p : ℝ} (hp : 0 < p)
    {t : ℝ} (ht : 0 < t) (x : Site l → ℂ) :
    wNorm p c (fun a => (t : ℂ) * x a) = t * wNorm p c x := by
  rw [gsm_wNorm_cmul hc hp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]

end Aux


section Schur

/-- `∑ t_i³ ≤ (∑ t_i)³` for nonnegative `t`. -/
private theorem gsm_sum_cube {ι : Type*} [Fintype ι] (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ∑ i, t i ^ 3 ≤ (∑ i, t i) ^ 3 := by
  have hT : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => ht i
  calc ∑ i, t i ^ 3 ≤ ∑ i, t i * (∑ j, t j) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : t i ≤ ∑ j, t j := Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)
        have : t i ^ 2 ≤ (∑ j, t j) ^ 2 := pow_le_pow_left₀ (ht i) hi 2
        calc t i ^ 3 = t i * t i ^ 2 := by ring
          _ ≤ t i * (∑ j, t j) ^ 2 := mul_le_mul_of_nonneg_left this (ht i)
    _ = (∑ j, t j) ^ 3 := by rw [← Finset.sum_mul]; ring

/-- The fourth power of a weighted sum (Hölder). -/
private theorem gsm_holder4 {ι : Type*} [Fintype ι] (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, 0 ≤ a i) :
    (∑ i, w i * a i) ^ 4 ≤ (∑ i, w i) ^ 3 * ∑ i, w i * a i ^ 4 := by
  have h := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ (p := 4) (by norm_num) w a hw ha
  have hW : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have hF : 0 ≤ ∑ i, w i * a i ^ (4 : ℝ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (ha i) _)
  have hS : 0 ≤ ∑ i, w i * a i := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ha i)
  have h4 := pow_le_pow_left₀ hS h 4
  rw [mul_pow] at h4
  have e1 : ((∑ i, w i) ^ (1 - (4 : ℝ)⁻¹)) ^ 4 = (∑ i, w i) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hW,
      show (1 - (4 : ℝ)⁻¹) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e2 : ((∑ i, w i * a i ^ (4 : ℝ)) ^ (4 : ℝ)⁻¹) ^ 4 = ∑ i, w i * a i ^ (4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hF,
      show (4 : ℝ)⁻¹ * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have e3 : ∑ i, w i * a i ^ (4 : ℝ) = ∑ i, w i * a i ^ 4 :=
    Finset.sum_congr rfl fun i _ => by rw [Real.rpow_ofNat]
  rw [e1, e2, e3] at h4
  exact h4

/-- The Schur test on `ℓ⁴` with `ℓ^{4/3}` input. -/
private theorem gsm_schur {ι : Type*} [Fintype ι] (b : ι → ι → ℝ) (a : ι → ℝ)
    (hb : ∀ J I, 0 ≤ b J I) (ha : ∀ I, 0 ≤ a I) {B N : ℝ} (hB0 : 0 ≤ B) (hN0 : 0 ≤ N)
    (hrow : ∀ J, ∑ I, b J I ≤ B) (hcol : ∀ I, ∑ J, b J I ≤ B)
    (ha43 : ∑ I, a I ^ (4 / 3 : ℝ) ≤ N ^ (4 / 3 : ℝ)) :
    ∑ J, (∑ I, b J I * a I) ^ 4 ≤ (B * N) ^ 4 := by
  have h1 : ∀ J, (∑ I, b J I * a I) ^ 4 ≤ B ^ 3 * ∑ I, b J I * a I ^ 4 := fun J =>
    (gsm_holder4 (b J) a (hb J) ha).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun I _ => hb J I)
        (hrow J) 3) (Finset.sum_nonneg fun I _ => mul_nonneg (hb J I) (pow_nonneg (ha I) 4)))
  have h2 : ∑ J, ∑ I, b J I * a I ^ 4 ≤ B * ∑ I, a I ^ 4 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol I) (pow_nonneg (ha I) 4)
  have h3 : ∑ I, a I ^ 4 ≤ N ^ 4 := by
    have e : ∀ x : ℝ, 0 ≤ x → x ^ 4 = (x ^ (4 / 3 : ℝ)) ^ 3 := fun x hx => by
      rw [← Real.rpow_natCast (x ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul hx,
        show (4 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc ∑ I, a I ^ 4 = ∑ I, (a I ^ (4 / 3 : ℝ)) ^ 3 :=
          Finset.sum_congr rfl fun I _ => e _ (ha I)
      _ ≤ (∑ I, a I ^ (4 / 3 : ℝ)) ^ 3 :=
          gsm_sum_cube _ fun I => Real.rpow_nonneg (ha I) _
      _ ≤ (N ^ (4 / 3 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun I _ => Real.rpow_nonneg (ha I) _) ha43 3
      _ = N ^ 4 := (e N hN0).symm
  calc ∑ J, (∑ I, b J I * a I) ^ 4 ≤ ∑ J, B ^ 3 * ∑ I, b J I * a I ^ 4 :=
        Finset.sum_le_sum fun J _ => h1 J
    _ = B ^ 3 * ∑ J, ∑ I, b J I * a I ^ 4 := by rw [Finset.mul_sum]
    _ ≤ B ^ 3 * (B * ∑ I, a I ^ 4) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hB0 3)
    _ ≤ B ^ 3 * (B * N ^ 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hB0) (pow_nonneg hB0 3)
    _ = (B * N) ^ 4 := by ring

end Schur


section Split

variable {l : ℕ} [NeZero l]

/-- `‖u‖_{4/3,c}^{4/3} = ∑ c_a^{1/3}|u_a|^{4/3}`. -/
private theorem gsm_wNorm43_rpow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (u : Site l → ℂ) :
    wNorm (4 / 3) c u ^ (4 / 3 : ℝ) = ∑ a, c a ^ (1 / 3 : ℝ) * ‖u a‖ ^ (4 / 3 : ℝ) := by
  rw [gsm_wNorm_rpow hc (by norm_num)]
  refine Finset.sum_congr rfl fun a _ => ?_
  norm_num

/-- The low part of the splitting of §7.2.5 [sc-A9-8]: entries of size at most `T√c_a` have
`∑|u_a|² ≤ T^{2/3}∑ c_a^{1/3}|u_a|^{4/3}`. -/
private theorem gsm_low {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {T : ℝ} (hT : 0 < T)
    {u : Site l → ℂ} (hu : ∀ a, ‖u a‖ ≤ T * Real.sqrt (c a)) :
    ∑ a, ‖u a‖ ^ 2 ≤ T ^ (2 / 3 : ℝ) * ∑ a, c a ^ (1 / 3 : ℝ) * ‖u a‖ ^ (4 / 3 : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : ‖u a‖ ^ (2 / 3 : ℝ) ≤ T ^ (2 / 3 : ℝ) * c a ^ (1 / 3 : ℝ) :=
    calc ‖u a‖ ^ (2 / 3 : ℝ) ≤ (T * Real.sqrt (c a)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) (hu a) (by norm_num)
      _ = T ^ (2 / 3 : ℝ) * Real.sqrt (c a) ^ (2 / 3 : ℝ) :=
          Real.mul_rpow hT.le (Real.sqrt_nonneg _)
      _ = T ^ (2 / 3 : ℝ) * c a ^ (1 / 3 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hc a).le]
          norm_num
  have h2 : ‖u a‖ ^ 2 = ‖u a‖ ^ (4 / 3 : ℝ) * ‖u a‖ ^ (2 / 3 : ℝ) := by
    rcases (norm_nonneg (u a)).eq_or_lt with h0 | h0
    · rw [← h0]
      simp [Real.zero_rpow (show (4 / 3 : ℝ) ≠ 0 by norm_num)]
    · rw [← Real.rpow_add h0, show (4 / 3 + 2 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
  rw [h2]
  have h3 : 0 ≤ ‖u a‖ ^ (4 / 3 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  calc ‖u a‖ ^ (4 / 3 : ℝ) * ‖u a‖ ^ (2 / 3 : ℝ)
      ≤ ‖u a‖ ^ (4 / 3 : ℝ) * (T ^ (2 / 3 : ℝ) * c a ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 h3
    _ = T ^ (2 / 3 : ℝ) * (c a ^ (1 / 3 : ℝ) * ‖u a‖ ^ (4 / 3 : ℝ)) := by ring

/-- The high part of the splitting of §7.2.5 [sc-A9-8]: entries larger than `T√c_a` give
`‖u‖_{b_*,c} ≤ T^{−d/3}‖u‖_{4/3,c}^{1 + d/3}`, using `4/(3b_*) = 1 + d/3`. -/
private theorem gsm_high {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {T : ℝ} (hT : 0 < T)
    {u : Site l → ℂ} (hu : ∀ a, u a ≠ 0 → T * Real.sqrt (c a) < ‖u a‖) :
    wNorm bStar c u ≤ T ^ (-dExp / 3) * wNorm (4 / 3) c u ^ (1 + dExp / 3) := by
  have hb : bStar = 80 / 61 := by norm_num [bStar, dExp]
  have hd : dExp = 1 / 20 := rfl
  rw [hb, hd]
  have hpt : ∀ a, c a ^ (1 - (80 / 61 : ℝ) / 2) * ‖u a‖ ^ (80 / 61 : ℝ) ≤
      T ^ ((80 / 61 : ℝ) - 4 / 3) * (c a ^ (1 / 3 : ℝ) * ‖u a‖ ^ (4 / 3 : ℝ)) := by
    intro a
    by_cases h0 : u a = 0
    · rw [h0]
      simp [Real.zero_rpow (show (80 / 61 : ℝ) ≠ 0 by norm_num),
        Real.zero_rpow (show (4 / 3 : ℝ) ≠ 0 by norm_num)]
    · have hr := hu a h0
      have hca := hc a
      have hs : 0 < T * Real.sqrt (c a) := mul_pos hT (Real.sqrt_pos.2 hca)
      have hr0 : 0 < ‖u a‖ := hs.trans hr
      have h1 : ‖u a‖ ^ ((80 / 61 : ℝ) - 4 / 3) ≤
          T ^ ((80 / 61 : ℝ) - 4 / 3) * c a ^ (((80 / 61 : ℝ) - 4 / 3) / 2) := by
        calc ‖u a‖ ^ ((80 / 61 : ℝ) - 4 / 3) ≤ (T * Real.sqrt (c a)) ^ ((80 / 61 : ℝ) - 4 / 3) :=
              Real.rpow_le_rpow_of_nonpos hs hr.le (by norm_num)
          _ = _ := by
              rw [Real.mul_rpow hT.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
                ← Real.rpow_mul hca.le]
              ring_nf
      have h2 : ‖u a‖ ^ (80 / 61 : ℝ) = ‖u a‖ ^ (4 / 3 : ℝ) * ‖u a‖ ^ ((80 / 61 : ℝ) - 4 / 3) := by
        rw [← Real.rpow_add hr0]
        norm_num
      have h3 : c a ^ (1 - (80 / 61 : ℝ) / 2) * c a ^ (((80 / 61 : ℝ) - 4 / 3) / 2) =
          c a ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hca]
        norm_num
      have h4 : 0 ≤ c a ^ (1 - (80 / 61 : ℝ) / 2) * ‖u a‖ ^ (4 / 3 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg hca.le _) (Real.rpow_nonneg hr0.le _)
      calc c a ^ (1 - (80 / 61 : ℝ) / 2) * ‖u a‖ ^ (80 / 61 : ℝ)
          = (c a ^ (1 - (80 / 61 : ℝ) / 2) * ‖u a‖ ^ (4 / 3 : ℝ)) *
              ‖u a‖ ^ ((80 / 61 : ℝ) - 4 / 3) := by rw [h2]; ring
        _ ≤ (c a ^ (1 - (80 / 61 : ℝ) / 2) * ‖u a‖ ^ (4 / 3 : ℝ)) *
              (T ^ ((80 / 61 : ℝ) - 4 / 3) * c a ^ (((80 / 61 : ℝ) - 4 / 3) / 2)) :=
            mul_le_mul_of_nonneg_left h1 h4
        _ = T ^ ((80 / 61 : ℝ) - 4 / 3) *
              ((c a ^ (1 - (80 / 61 : ℝ) / 2) * c a ^ (((80 / 61 : ℝ) - 4 / 3) / 2)) *
                ‖u a‖ ^ (4 / 3 : ℝ)) := by ring
        _ = _ := by rw [h3]
  have hsum : ∑ a, c a ^ (1 - (80 / 61 : ℝ) / 2) * ‖u a‖ ^ (80 / 61 : ℝ) ≤
      T ^ ((80 / 61 : ℝ) - 4 / 3) * wNorm (4 / 3) c u ^ (4 / 3 : ℝ) := by
    rw [gsm_wNorm43_rpow hc, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hpt a
  have hW := gsm_wNorm_nonneg hc (4 / 3) u
  calc wNorm (80 / 61) c u = (∑ a, c a ^ (1 - (80 / 61 : ℝ) / 2) * ‖u a‖ ^ (80 / 61 : ℝ)) ^
          (1 / (80 / 61 : ℝ)) := rfl
    _ ≤ (T ^ ((80 / 61 : ℝ) - 4 / 3) * wNorm (4 / 3) c u ^ (4 / 3 : ℝ)) ^ (1 / (80 / 61 : ℝ)) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => mul_nonneg
          (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) hsum
          (by norm_num)
    _ = T ^ (-(1 / 20 : ℝ) / 3) * wNorm (4 / 3) c u ^ (1 + (1 / 20 : ℝ) / 3) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hW _),
          ← Real.rpow_mul hT.le, ← Real.rpow_mul hW]
        norm_num

end Split


section Cells

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The cyclic distance is symmetric. -/
private theorem gsm_cyclicDist_comm (x y : ZMod l) : cyclicDist x y = cyclicDist y x := by
  simp only [cyclicDist]
  exact min_comm _ _

/-- The scaled distance is symmetric. -/
private theorem gsm_rho_comm (d : RespData l) (a b : Site l) : d.rho a b = d.rho b a := by
  have h : torusDist a b = torusDist b a := by
    simp only [torusDist, gsm_cyclicDist_comm a.1 b.1, gsm_cyclicDist_comm a.2 b.2]
  simp only [RespData.rho, h]

/-- The scaled distance is nonnegative. -/
private theorem gsm_rho_nonneg (d : RespData l) (a b : Site l) : 0 ≤ d.rho a b :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- Two points of a cyclic arc of length `len` are at cyclic distance at most `len`. -/
private theorem gsm_cyclicDist_arc {a s t : ZMod l} {len : ℕ} (hs : (s - a).val < len)
    (ht : (t - a).val < len) : cyclicDist s t ≤ len := by
  rcases le_total (t - a).val (s - a).val with h | h
  · have e : s - t = (s - a) - (t - a) := by ring
    exact (min_le_left _ _).trans (by rw [e, ZMod.val_sub h]; omega)
  · have e : t - s = (t - a) - (s - a) := by ring
    exact (min_le_right _ _).trans (by rw [e, ZMod.val_sub h]; omega)

/-- The cells of a comparable grid are nonempty. -/
private theorem gsm_cell_nonempty {G : Spatial.CellGrid l} {κm κp ℓ : ℝ}
    (h : G.Comparable κm κp ℓ) (I : Fin G.k₁ × Fin G.k₂) : (cellSet G I).Nonempty := by
  obtain ⟨a₁, len₁, h₁, -, hm₁, -⟩ := h.1 I.1
  obtain ⟨a₂, len₂, h₂, -, hm₂, -⟩ := h.2 I.2
  refine ⟨(a₁, a₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  change (G.cx a₁, G.cy a₂) = I
  refine Prod.ext ?_ ?_
  · exact (hm₁ a₁).2 (by simpa using h₁)
  · exact (hm₂ a₂).2 (by simpa using h₂)

/-- Sites of one cell of a grid comparable to `ℓ = h^{−1/2}` have scaled distance at most `κ₊`. -/
private theorem gsm_cell_diam {G : Spatial.CellGrid l} {κm κp : ℝ} (d : RespData l)
    (hh : 0 < d.h) (h : G.Comparable κm κp (1 / Real.sqrt d.h)) {a b : Site l}
    (hab : G.cell a = G.cell b) : d.rho a b ≤ κp := by
  have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have hab1 : G.cx a.1 = G.cx b.1 := congrArg Prod.fst hab
  have hab2 : G.cy a.2 = G.cy b.2 := congrArg Prod.snd hab
  obtain ⟨a₁, len₁, -, -, hm₁, -, hu₁⟩ := h.1 (G.cx a.1)
  obtain ⟨a₂, len₂, -, -, hm₂, -, hu₂⟩ := h.2 (G.cy a.2)
  have d1 : cyclicDist a.1 b.1 ≤ len₁ :=
    gsm_cyclicDist_arc ((hm₁ a.1).1 rfl) ((hm₁ b.1).1 hab1.symm)
  have d2 : cyclicDist a.2 b.2 ≤ len₂ :=
    gsm_cyclicDist_arc ((hm₂ a.2).1 rfl) ((hm₂ b.2).1 hab2.symm)
  have hd : (torusDist a b : ℝ) ≤ κp * (1 / Real.sqrt d.h) := by
    simp only [torusDist, Nat.cast_max]
    exact max_le ((Nat.cast_le.2 d1).trans hu₁) ((Nat.cast_le.2 d2).trans hu₂)
  calc d.rho a b = (torusDist a b : ℝ) * Real.sqrt d.h := rfl
    _ ≤ κp * (1 / Real.sqrt d.h) * Real.sqrt d.h :=
        mul_le_mul_of_nonneg_right hd hs.le
    _ = κp := by field_simp

/-- The cell distance of the block weights is attained at a pair of sites. -/
private theorem gsm_dist_attained {G : Spatial.CellGrid l} {κm κp ℓ : ℝ}
    (h : G.Comparable κm κp ℓ) (d : RespData l) (I J : Fin G.k₁ × Fin G.k₂) :
    ∃ a b, G.cell a = I ∧ G.cell b = J ∧
      (⨅ a' : {a // G.cell a = I}, ⨅ b' : {b // G.cell b = J}, d.rho a' b') = d.rho a b := by
  obtain ⟨a₀, ha₀⟩ := gsm_cell_nonempty h I
  obtain ⟨b₀, hb₀⟩ := gsm_cell_nonempty h J
  have hI : G.cell a₀ = I := (Finset.mem_filter.1 ha₀).2
  have hJ : G.cell b₀ = J := (Finset.mem_filter.1 hb₀).2
  have : Nonempty {a // G.cell a = I} := ⟨⟨a₀, hI⟩⟩
  have : Nonempty {b // G.cell b = J} := ⟨⟨b₀, hJ⟩⟩
  obtain ⟨⟨a, ha⟩, hA1⟩ := exists_eq_ciInf_of_finite
    (f := fun a' : {a // G.cell a = I} => ⨅ b' : {b // G.cell b = J}, d.rho a' b')
  obtain ⟨⟨b, hb⟩, hb'⟩ := exists_eq_ciInf_of_finite
    (f := fun b' : {b // G.cell b = J} => d.rho a b')
  exact ⟨a, b, ha, hb, by rw [← hA1]; exact hb'.symm⟩

end Cells


section Weights

variable {l : ℕ} [NeZero l]

/-- The block weight `1/max(1, (δD)^k)` is at most `(1 + 1/δ)^k(1 + D)^{−k}`. -/
private theorem gsm_weight_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    1 / max 1 ((δ * D) ^ k) ≤ (1 + 1 / δ) ^ k * (1 + D) ^ (-(k : ℝ)) := by
  have hq0 : 0 < 1 + 1 / δ := by positivity
  have h1D : 0 < 1 + D := by linarith
  set q : ℝ := (1 + D) / (1 + 1 / δ) with hq
  have hqpos : 0 < q := div_pos h1D hq0
  have hqk : q ^ k ≤ max 1 ((δ * D) ^ k) := by
    rcases le_or_gt (δ * D) 1 with h | h
    · refine le_trans ?_ (le_max_left _ _)
      refine pow_le_one₀ hqpos.le ?_
      rw [hq, div_le_one hq0]
      have : D ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
      linarith
    · refine le_trans ?_ (le_max_right _ _)
      refine pow_le_pow_left₀ hqpos.le ?_ k
      rw [hq, div_le_iff₀ hq0]
      have : (δ * D) * (1 + 1 / δ) = δ * D + D := by field_simp
      nlinarith
  calc 1 / max 1 ((δ * D) ^ k) ≤ 1 / q ^ k :=
        one_div_le_one_div_of_le (pow_pos hqpos k) hqk
    _ = (1 + 1 / δ) ^ k * (1 + D) ^ (-(k : ℝ)) := by
        rw [Real.rpow_neg h1D.le, Real.rpow_natCast, hq, div_pow, one_div_div, div_eq_mul_inv]

/-- The packing of the cells of a comparable grid around one cell (7.9) at `α = 1`. -/
private theorem gsm_packing (κm κp b' : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hb : 2 < b') :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (G : Spatial.CellGrid l),
      0 < d.h → G.Comparable κm κp (1 / Real.sqrt d.h) → ∀ J : Fin G.k₁ × Fin G.k₂,
        ∑ I, (⨅ x : {x // G.cell x = I}, (1 + rhoSet d (cellSet G J) x)) ^ (-b') ≤ C := by
  obtain ⟨C, hC, h⟩ := probe_cellPacking κm κp κp b' hκ hb
  refine ⟨C, hC, fun l _ d G hh hG J => ?_⟩
  have hJ := gsm_cell_nonempty hG J
  have := h l d G (cellSet G J) 1 hh hJ one_pos le_rfl hG (fun a ha b hb => by
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    simpa using gsm_cell_diam d hh hG (ha'.trans hb'.symm))
  simpa using this

/-- The block weight of the pair `(I, J)` against the packing sum around `J`. -/
private theorem gsm_weight_row {κm κp ℓ δ : ℝ} {k : ℕ} (hδ : 0 < δ) (d : RespData l)
    (G : Spatial.CellGrid l) (hG : G.Comparable κm κp ℓ) (I J : Fin G.k₁ × Fin G.k₂) :
    1 / max 1 ((δ * ⨅ a : {a // G.cell a = I}, ⨅ b : {b // G.cell b = J}, d.rho a b) ^ k) ≤
      (1 + 1 / δ) ^ k *
        (⨅ x : {x // G.cell x = I}, (1 + rhoSet d (cellSet G J) x)) ^ (-(k : ℝ)) := by
  obtain ⟨a₀, b₀, ha₀, hb₀, hD⟩ := gsm_dist_attained hG d I J
  have hnI : Nonempty {x // G.cell x = I} := ⟨⟨a₀, ha₀⟩⟩
  have hJne := gsm_cell_nonempty hG J
  have hb₀m : b₀ ∈ cellSet G J := Finset.mem_filter.2 ⟨Finset.mem_univ _, hb₀⟩
  have hrs : ∀ x, 0 ≤ rhoSet d (cellSet G J) x := fun x => by
    rw [rhoSet, dite_eq_left hJne]
    exact (Finset.le_inf' _ _ fun b _ => gsm_rho_nonneg d x b)
  obtain ⟨x₀, hx₀⟩ := exists_eq_ciInf_of_finite
    (f := fun x : {x // G.cell x = I} => 1 + rhoSet d (cellSet G J) x)
  have hDpos : 0 < ⨅ x : {x // G.cell x = I}, (1 + rhoSet d (cellSet G J) x) := by
    rw [← hx₀]
    have := hrs x₀
    linarith
  have hDle : (⨅ x : {x // G.cell x = I}, (1 + rhoSet d (cellSet G J) x)) ≤
      1 + (⨅ a : {a // G.cell a = I}, ⨅ b : {b // G.cell b = J}, d.rho a b) := by
    rw [hD]
    refine (ciInf_le (Finite.bddBelow_range _) ⟨a₀, ha₀⟩).trans ?_
    have : rhoSet d (cellSet G J) a₀ ≤ d.rho a₀ b₀ := by
      rw [rhoSet, dite_eq_left hJne]
      exact Finset.inf'_le _ hb₀m
    simp only
    linarith
  have hDn : 0 ≤ ⨅ a : {a // G.cell a = I}, ⨅ b : {b // G.cell b = J}, d.rho a b := by
    rw [hD]; exact gsm_rho_nonneg d a₀ b₀
  refine (gsm_weight_le hδ k hDn).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hDpos hDle (by simp))
    (by positivity)

/-- The block weight of the pair `(I, J)` against the packing sum around `I`. -/
private theorem gsm_weight_col {κm κp ℓ δ : ℝ} {k : ℕ} (hδ : 0 < δ) (d : RespData l)
    (G : Spatial.CellGrid l) (hG : G.Comparable κm κp ℓ) (I J : Fin G.k₁ × Fin G.k₂) :
    1 / max 1 ((δ * ⨅ a : {a // G.cell a = I}, ⨅ b : {b // G.cell b = J}, d.rho a b) ^ k) ≤
      (1 + 1 / δ) ^ k *
        (⨅ x : {x // G.cell x = J}, (1 + rhoSet d (cellSet G I) x)) ^ (-(k : ℝ)) := by
  obtain ⟨a₀, b₀, ha₀, hb₀, hD⟩ := gsm_dist_attained hG d I J
  have hnJ : Nonempty {x // G.cell x = J} := ⟨⟨b₀, hb₀⟩⟩
  have hIne := gsm_cell_nonempty hG I
  have ha₀m : a₀ ∈ cellSet G I := Finset.mem_filter.2 ⟨Finset.mem_univ _, ha₀⟩
  have hrs : ∀ x, 0 ≤ rhoSet d (cellSet G I) x := fun x => by
    rw [rhoSet, dite_eq_left hIne]
    exact (Finset.le_inf' _ _ fun b _ => gsm_rho_nonneg d x b)
  obtain ⟨x₀, hx₀⟩ := exists_eq_ciInf_of_finite
    (f := fun x : {x // G.cell x = J} => 1 + rhoSet d (cellSet G I) x)
  have hDpos : 0 < ⨅ x : {x // G.cell x = J}, (1 + rhoSet d (cellSet G I) x) := by
    rw [← hx₀]
    have := hrs x₀
    linarith
  have hDle : (⨅ x : {x // G.cell x = J}, (1 + rhoSet d (cellSet G I) x)) ≤
      1 + (⨅ a : {a // G.cell a = I}, ⨅ b : {b // G.cell b = J}, d.rho a b) := by
    rw [hD]
    refine (ciInf_le (Finite.bddBelow_range _) ⟨b₀, hb₀⟩).trans ?_
    have : rhoSet d (cellSet G I) b₀ ≤ d.rho a₀ b₀ := by
      rw [rhoSet, dite_eq_left hIne, gsm_rho_comm d a₀ b₀]
      exact Finset.inf'_le _ ha₀m
    simp only
    linarith
  have hDn : 0 ≤ ⨅ a : {a // G.cell a = I}, ⨅ b : {b // G.cell b = J}, d.rho a b := by
    rw [hD]; exact gsm_rho_nonneg d a₀ b₀
  refine (gsm_weight_le hδ k hDn).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hDpos hDle (by simp))
    (by positivity)

/-- The row and column sums of the block weights `b_{ji}` of §7.2.5 [sc-A9-8] are bounded by a
constant of `κ₋, κ₊, δ, k` (for `k > 2`). -/
private theorem gsm_weights (κm κp δ : ℝ) (k : ℕ) (hκ : 0 < κm ∧ κm ≤ κp) (hk : 2 < k)
    (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (G : Spatial.CellGrid l),
      0 < d.h → G.Comparable κm κp (1 / Real.sqrt d.h) →
      (∀ J : Fin G.k₁ × Fin G.k₂, ∑ I : Fin G.k₁ × Fin G.k₂, 1 / max 1 ((δ *
          ⨅ a : {a // G.cell a = I}, ⨅ b : {b // G.cell b = J}, d.rho a b) ^ k) ≤ B) ∧
      (∀ I : Fin G.k₁ × Fin G.k₂, ∑ J : Fin G.k₁ × Fin G.k₂, 1 / max 1 ((δ *
          ⨅ a : {a // G.cell a = I}, ⨅ b : {b // G.cell b = J}, d.rho a b) ^ k) ≤ B) := by
  have hkR : (2 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨C, hC, hpack⟩ := gsm_packing κm κp k hκ hkR
  have hCδ : 0 < (1 + 1 / δ) ^ k := by positivity
  refine ⟨(1 + 1 / δ) ^ k * C, mul_pos hCδ hC, fun l _ d G hh hG => ⟨fun J => ?_, fun I => ?_⟩⟩
  · calc _ ≤ ∑ I : Fin G.k₁ × Fin G.k₂, (1 + 1 / δ) ^ k *
            (⨅ x : {x // G.cell x = I}, (1 + rhoSet d (cellSet G J) x)) ^ (-(k : ℝ)) :=
          Finset.sum_le_sum fun I _ => gsm_weight_row hδ d G hG I J
      _ = (1 + 1 / δ) ^ k * ∑ I : Fin G.k₁ × Fin G.k₂,
            (⨅ x : {x // G.cell x = I}, (1 + rhoSet d (cellSet G J) x)) ^ (-(k : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ (1 + 1 / δ) ^ k * C :=
          mul_le_mul_of_nonneg_left (hpack l d G hh hG J) hCδ.le
  · calc _ ≤ ∑ J : Fin G.k₁ × Fin G.k₂, (1 + 1 / δ) ^ k *
            (⨅ x : {x // G.cell x = J}, (1 + rhoSet d (cellSet G I) x)) ^ (-(k : ℝ)) :=
          Finset.sum_le_sum fun J _ => gsm_weight_col hδ d G hG I J
      _ = (1 + 1 / δ) ^ k * ∑ J : Fin G.k₁ × Fin G.k₂,
            (⨅ x : {x // G.cell x = J}, (1 + rhoSet d (cellSet G I) x)) ^ (-(k : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ (1 + 1 / δ) ^ k * C :=
          mul_le_mul_of_nonneg_left (hpack l d G hh hG I) hCδ.le

end Weights


section Glue

variable {l : ℕ} [NeZero l]

/-- `‖x‖_{2,c}` is the counting norm. -/
private theorem gsm_wNorm_two (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  unfold wNorm
  rw [Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - 2 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_two]

/-- A sum over the sites split along the cells of a grid. -/
private theorem gsm_cell_sum (G : Spatial.CellGrid l) (f : Site l → ℝ) :
    ∑ J : Fin G.k₁ × Fin G.k₂, ∑ a, (if a ∈ cellSet G J then f a else 0) = ∑ a, f a := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [cellSet]

omit [NeZero l] in
/-- The restriction to a cell is zero off the cell. -/
private theorem gsm_restrict_apply (I : Finset (Site l)) (x : Site l → ℂ) (a : Site l) :
    ‖restrictTo I x a‖ = if a ∈ I then ‖x a‖ else 0 := by
  unfold restrictTo
  split_ifs <;> simp

/-- The fourth power of the norm splits along the cells. -/
private theorem gsm_partition {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (G : Spatial.CellGrid l)
    (v : Site l → ℂ) :
    wNorm 4 c v ^ 4 = ∑ J : Fin G.k₁ × Fin G.k₂, wNorm 4 c (restrictTo (cellSet G J) v) ^ 4 := by
  rw [gsm_wNorm4_pow hc, ← gsm_cell_sum G (fun a => ‖v a‖ ^ 4 / c a)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [gsm_wNorm4_pow hc]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [gsm_restrict_apply]
  split_ifs <;> simp

/-- A vector is the sum of its restrictions to the cells. -/
private theorem gsm_decomp (G : Spatial.CellGrid l) (v : Site l → ℂ) :
    v = ∑ I : Fin G.k₁ × Fin G.k₂, restrictTo (cellSet G I) v := by
  funext a
  rw [Finset.sum_apply]
  simp [restrictTo, cellSet]

omit [NeZero l] in
/-- The restriction commutes with finite sums. -/
private theorem gsm_restrict_sum {ι : Type*} (s : Finset ι) (I : Finset (Site l))
    (u : ι → Site l → ℂ) : restrictTo I (∑ i ∈ s, u i) = ∑ i ∈ s, restrictTo I (u i) := by
  funext a
  simp only [restrictTo, Finset.sum_apply]
  split_ifs <;> simp

/-- The sum of the `4/3`-norms of the cell restrictions of a vector dominated by `x`. -/
private theorem gsm_cell43 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (G : Spatial.CellGrid l)
    {x y : Site l → ℂ} (hxy : ∀ a, ‖y a‖ ≤ ‖x a‖) :
    ∑ I : Fin G.k₁ × Fin G.k₂, wNorm (4 / 3) c (restrictTo (cellSet G I) y) ^ (4 / 3 : ℝ) ≤
      wNorm (4 / 3) c x ^ (4 / 3 : ℝ) := by
  rw [gsm_wNorm43_rpow hc x]
  simp only [gsm_wNorm43_rpow hc]
  have h : ∀ (I : Fin G.k₁ × Fin G.k₂) (a : Site l), c a ^ (1 / 3 : ℝ) *
      ‖restrictTo (cellSet G I) y a‖ ^ (4 / 3 : ℝ) =
      if a ∈ cellSet G I then c a ^ (1 / 3 : ℝ) * ‖y a‖ ^ (4 / 3 : ℝ) else 0 := by
    intro I a
    rw [gsm_restrict_apply]
    split_ifs
    · rfl
    · simp [Real.zero_rpow (show (4 / 3 : ℝ) ≠ 0 by norm_num)]
  simp only [h]
  rw [gsm_cell_sum G (fun a => c a ^ (1 / 3 : ℝ) * ‖y a‖ ^ (4 / 3 : ℝ))]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (hxy a) (by norm_num)) (Real.rpow_nonneg (hc a).le _)

end Glue


section Core

variable {l : ℕ} [NeZero l]

/-- The estimate of `‖Sx‖_{4,c}` for `‖x‖_{4/3,c} = 1` in §7.2.5 [sc-A9-8]: the low part by
`‖S‖_{2→4} ≤ A`, the high part by the cell blocks and the Schur test on `ℓ⁴`. -/
private theorem gsm_core {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (G : Spatial.CellGrid l)
    (S : Matrix (Site l) (Site l) ℂ) {A lamOp ε₀ B : ℝ} (hA : 0 < A) (hlam : 0 < lamOp)
    (hε : 0 < ε₀) (hB : 0 ≤ B) (w : Fin G.k₁ × Fin G.k₂ → Fin G.k₁ × Fin G.k₂ → ℝ)
    (hw0 : ∀ J I, 0 ≤ w J I) (hrow : ∀ J, ∑ I, w J I ≤ B) (hcol : ∀ I, ∑ J, w J I ≤ B)
    (hS : ∀ x, wNorm 4 c (S *ᵥ x) ≤ A * wNorm 2 c x)
    (hblk : ∀ (I J : Fin G.k₁ × Fin G.k₂) (x : Site l → ℂ),
      wNorm 4 c (restrictTo (cellSet G J) (S *ᵥ restrictTo (cellSet G I) x)) ≤
        lamOp * A ^ (2 + dExp) * w J I *
          (wNorm bStar c (restrictTo (cellSet G I) x) +
            A ^ (-dExp) * wNorm (4 / 3) c (restrictTo (cellSet G I) x)))
    {x : Site l → ℂ} (hx : wNorm (4 / 3) c x = 1) :
    wNorm 4 c (S *ᵥ x) ≤
      (ε₀ ^ (1 / 3 : ℝ) + B * lamOp * (1 + ε₀ ^ (-dExp / 3))) * A ^ 2 := by
  classical
  set T : ℝ := ε₀ * A ^ 3 with hT
  have hT0 : 0 < T := by positivity
  set H : Finset (Site l) := Finset.univ.filter fun a => T * Real.sqrt (c a) < ‖x a‖ with hH
  set xhi : Site l → ℂ := restrictTo H x with hxhi
  set xlo : Site l → ℂ := x - xhi with hxlo
  have hsplit : S *ᵥ x = S *ᵥ xlo + S *ᵥ xhi := by
    rw [← Matrix.mulVec_add, hxlo, sub_add_cancel]
  -- the low part
  have hlo_pt : ∀ a, ‖xlo a‖ ≤ T * Real.sqrt (c a) := by
    intro a
    simp only [hxlo, hxhi, restrictTo, Pi.sub_apply]
    by_cases ha : a ∈ H
    · simp only [ha, ite_true, sub_self, norm_zero]
      exact mul_nonneg hT0.le (Real.sqrt_nonneg _)
    · simp only [ha, ite_false, sub_zero]
      by_contra hcon
      exact ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hcon⟩)
  have hlo_le : ∀ a, ‖xlo a‖ ≤ ‖x a‖ := by
    intro a
    simp only [hxlo, hxhi, restrictTo, Pi.sub_apply]
    split_ifs <;> simp
  have hlow : wNorm 4 c (S *ᵥ xlo) ≤ ε₀ ^ (1 / 3 : ℝ) * A ^ 2 := by
    refine (hS xlo).trans ?_
    rw [gsm_wNorm_two]
    have h1 := gsm_low hc hT0 hlo_pt
    have h2 : ∑ a, c a ^ (1 / 3 : ℝ) * ‖xlo a‖ ^ (4 / 3 : ℝ) ≤ 1 := by
      calc ∑ a, c a ^ (1 / 3 : ℝ) * ‖xlo a‖ ^ (4 / 3 : ℝ)
          ≤ ∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) (hlo_le a) (by norm_num))
              (Real.rpow_nonneg (hc a).le _)
        _ = wNorm (4 / 3) c x ^ (4 / 3 : ℝ) := (gsm_wNorm43_rpow hc x).symm
        _ = 1 := by rw [hx, Real.one_rpow]
    have h3 : T ^ (2 / 3 : ℝ) = (ε₀ ^ (1 / 3 : ℝ) * A) ^ 2 := by
      rw [hT, Real.mul_rpow hε.le (by positivity), mul_pow,
        ← Real.rpow_natCast (ε₀ ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hε.le,
        ← Real.rpow_natCast A 3, ← Real.rpow_mul hA.le, ← Real.rpow_natCast A 2]
      norm_num
    have h4 : Real.sqrt (∑ a, ‖xlo a‖ ^ 2) ≤ ε₀ ^ (1 / 3 : ℝ) * A := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [← h3]
      calc ∑ a, ‖xlo a‖ ^ 2 ≤ T ^ (2 / 3 : ℝ) * ∑ a, c a ^ (1 / 3 : ℝ) * ‖xlo a‖ ^ (4 / 3 : ℝ) :=
            h1
        _ ≤ T ^ (2 / 3 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hT0.le _)
        _ = T ^ (2 / 3 : ℝ) := mul_one _
    calc A * Real.sqrt (∑ a, ‖xlo a‖ ^ 2) ≤ A * (ε₀ ^ (1 / 3 : ℝ) * A) :=
          mul_le_mul_of_nonneg_left h4 hA.le
      _ = ε₀ ^ (1 / 3 : ℝ) * A ^ 2 := by ring
  -- the high part
  have hhi_le : ∀ a, ‖xhi a‖ ≤ ‖x a‖ := by
    intro a
    simp only [hxhi, restrictTo]
    split_ifs <;> simp
  set K : ℝ := lamOp * A ^ 2 * (1 + ε₀ ^ (-dExp / 3)) with hK
  have hK0 : 0 ≤ K := by positivity
  set a : Fin G.k₁ × Fin G.k₂ → ℝ := fun I => wNorm (4 / 3) c (restrictTo (cellSet G I) xhi)
    with ha
  have ha0 : ∀ I, 0 ≤ a I := fun I => gsm_wNorm_nonneg hc _ _
  have ha43 : ∑ I, a I ^ (4 / 3 : ℝ) ≤ 1 ^ (4 / 3 : ℝ) := by
    rw [← hx]
    exact gsm_cell43 hc G hhi_le
  have ha1 : ∀ I, a I ≤ 1 := by
    intro I
    have h1 : a I ^ (4 / 3 : ℝ) ≤ 1 ^ (4 / 3 : ℝ) :=
      (Finset.single_le_sum (f := fun I => a I ^ (4 / 3 : ℝ))
        (fun I _ => Real.rpow_nonneg (ha0 I) _) (Finset.mem_univ I)).trans ha43
    exact (Real.rpow_le_rpow_iff (ha0 I) zero_le_one (by norm_num)).1 h1
  -- the block bound for the high part
  have hblock : ∀ I J, wNorm 4 c (restrictTo (cellSet G J) (S *ᵥ restrictTo (cellSet G I) xhi)) ≤
      K * (w J I * a I) := by
    intro I J
    have hu : ∀ b, restrictTo (cellSet G I) xhi b ≠ 0 →
        T * Real.sqrt (c b) < ‖restrictTo (cellSet G I) xhi b‖ := by
      intro b hb
      have hbI : b ∈ cellSet G I := by
        by_contra h; exact hb (by simp [restrictTo, h])
      have hbH : b ∈ H := by
        by_contra h; exact hb (by simp [restrictTo, hxhi, h])
      have := (Finset.mem_filter.1 hbH).2
      simpa [restrictTo, hxhi, hbI, hbH] using this
    have h1 := gsm_high hc hT0 hu
    have h2 : a I ^ (1 + dExp / 3) ≤ a I := by
      have hd : (0 : ℝ) ≤ dExp / 3 := by norm_num [dExp]
      calc a I ^ (1 + dExp / 3) = a I * a I ^ (dExp / 3) := by
            rcases (ha0 I).eq_or_lt with h0 | h0
            · rw [← h0, Real.zero_rpow (by norm_num [dExp])]; simp
            · rw [Real.rpow_add h0, Real.rpow_one]
        _ ≤ a I * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one (ha0 I) (ha1 I) hd) (ha0 I)
        _ = a I := mul_one _
    have h3 : T ^ (-dExp / 3) = ε₀ ^ (-dExp / 3) * A ^ (-dExp) := by
      rw [hT, Real.mul_rpow hε.le (by positivity), ← Real.rpow_natCast A 3, ← Real.rpow_mul hA.le]
      congr 2
      push_cast
      ring
    have h4 : wNorm bStar c (restrictTo (cellSet G I) xhi) ≤
        ε₀ ^ (-dExp / 3) * A ^ (-dExp) * a I := by
      rw [← h3]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hT0.le _))
    have h5 := hblk I J xhi
    have h6 : A ^ (2 + dExp) * A ^ (-dExp) = A ^ 2 := by
      rw [← Real.rpow_add hA]
      norm_num
    calc wNorm 4 c (restrictTo (cellSet G J) (S *ᵥ restrictTo (cellSet G I) xhi))
        ≤ lamOp * A ^ (2 + dExp) * w J I *
          (wNorm bStar c (restrictTo (cellSet G I) xhi) + A ^ (-dExp) * a I) := h5
      _ ≤ lamOp * A ^ (2 + dExp) * w J I *
          (ε₀ ^ (-dExp / 3) * A ^ (-dExp) * a I + A ^ (-dExp) * a I) :=
          mul_le_mul_of_nonneg_left (add_le_add h4 le_rfl)
            (mul_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg hA.le _)) (hw0 J I))
      _ = K * (w J I * a I) := by
          rw [hK]
          calc lamOp * A ^ (2 + dExp) * w J I *
              (ε₀ ^ (-dExp / 3) * A ^ (-dExp) * a I + A ^ (-dExp) * a I)
              = lamOp * (A ^ (2 + dExp) * A ^ (-dExp)) * (1 + ε₀ ^ (-dExp / 3)) *
                  (w J I * a I) := by ring
            _ = _ := by rw [h6]
  -- gluing along the cells and the Schur test
  have hglue : wNorm 4 c (S *ᵥ xhi) ≤ K * B := by
    have hdec : ∀ J, restrictTo (cellSet G J) (S *ᵥ xhi) =
        ∑ I, restrictTo (cellSet G J) (S *ᵥ restrictTo (cellSet G I) xhi) := by
      intro J
      conv_lhs => rw [gsm_decomp G xhi, Matrix.mulVec_sum, gsm_restrict_sum]
    have hJ : ∀ J, wNorm 4 c (restrictTo (cellSet G J) (S *ᵥ xhi)) ≤ K * ∑ I, w J I * a I := by
      intro J
      rw [hdec J]
      refine (gsm_wNorm4_sum hc _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun I _ => hblock I J
    have hsch := gsm_schur w a hw0 ha0 hB zero_le_one hrow hcol
      (by simpa using ha43)
    have h4 : wNorm 4 c (S *ᵥ xhi) ^ 4 ≤ (K * B) ^ 4 := by
      rw [gsm_partition hc G]
      calc ∑ J, wNorm 4 c (restrictTo (cellSet G J) (S *ᵥ xhi)) ^ 4
          ≤ ∑ J, (K * ∑ I, w J I * a I) ^ 4 :=
            Finset.sum_le_sum fun J _ =>
              pow_le_pow_left₀ (gsm_wNorm_nonneg hc _ _) (hJ J) 4
        _ = K ^ 4 * ∑ J, (∑ I, w J I * a I) ^ 4 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun J _ => mul_pow _ _ _
        _ ≤ K ^ 4 * (B * 1) ^ 4 :=
            mul_le_mul_of_nonneg_left hsch (pow_nonneg hK0 4)
        _ = (K * B) ^ 4 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hK0 hB) h4
  calc wNorm 4 c (S *ᵥ x) ≤ wNorm 4 c (S *ᵥ xlo) + wNorm 4 c (S *ᵥ xhi) := by
        rw [hsplit]; exact gsm_wNorm4_add hc _ _
    _ ≤ ε₀ ^ (1 / 3 : ℝ) * A ^ 2 + K * B := add_le_add hlow hglue
    _ = (ε₀ ^ (1 / 3 : ℝ) + B * lamOp * (1 + ε₀ ^ (-dExp / 3))) * A ^ 2 := by
        rw [hK]; ring

end Core

/-- `H₀ + diag Z` is Hermitian when `H₀` is real symmetric. -/
private theorem gsm_respHam_herm {l : ℕ} {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- `H₀ + diag Z` has real entries when `H₀` is real symmetric. -/
private theorem gsm_respHam_real {l : ℕ} {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- Ward duality at a state of the root domain of `H₀ + diag Z`, `H₀` real symmetric:
`‖C‖_{4/3→4} ≤ A²` gives `‖S‖_{2→4} ≤ A` for `S = C, C*` (the duality step of §7.2.5
). -/
theorem globalSmoothing_ward' {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (A : ℝ) (hA : 0 ≤ A)
    (hC : ∀ x, wNorm 4 (stateData' H0 E γ p).mass ((stateData' H0 E γ p).C *ᵥ x) ≤
      A ^ 2 * wNorm (4 / 3) (stateData' H0 E γ p).mass x) :
    ∀ S ∈ ({(stateData' H0 E γ p).C, (stateData' H0 E γ p).Cᴴ} :
        Set (Matrix (Site l) (Site l) ℂ)),
      ∀ x, wNorm 4 (stateData' H0 E γ p).mass (S *ᵥ x) ≤
        A * wNorm 2 (stateData' H0 E γ p).mass x := by
  obtain ⟨ν, q, hν⟩ := hp
  have he := (rootField_eq' hH hν hγ).2
  have hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) :=
    he ▸ hν.1
  have hm : 0 < (stateData' H0 E γ p).m := one_div_pos.mpr hγ
  have hβ : 0 < (stateData' H0 E γ p).β := mul_pos hγ (Real.exp_pos _)
  intro S hS x
  exact ((resp_smoothing (gsm_respHam_herm hH p.1) (gsm_respHam_real hH p.1)
    (stateData' H0 E γ p) hm hβ hroot rfl le_rfl hA hC) S hS).1 x

/-- Ward duality at a state of the root domain: `‖C‖_{4/3→4} ≤ A²` gives
`‖S‖_{2→4} ≤ A` for `S = C, C*` (the duality step of §7.2.5). -/
theorem globalSmoothing_ward {l : ℕ} [NeZero l] {E γ : ℝ} (hγ : 0 < γ)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain E γ) (A : ℝ) (hA : 0 ≤ A)
    (hC : ∀ x, wNorm 4 (stateData E γ p).mass ((stateData E γ p).C *ᵥ x) ≤
      A ^ 2 * wNorm (4 / 3) (stateData E γ p).mass x) :
    ∀ S ∈ ({(stateData E γ p).C, (stateData E γ p).Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      ∀ x, wNorm 4 (stateData E γ p).mass (S *ᵥ x) ≤ A * wNorm 2 (stateData E γ p).mass x :=
  globalSmoothing_ward' realSym_hopping hγ hp A hA hC

/-- The global smoothing of §7.2.5: if `‖S‖_{2→4} ≤ A` and the cell blocks satisfy
`‖P_jSP_ix‖_{4,c} ≤ Lb_{ji}Λ(P_ix)`, `b_{ji} = 1/max(1, (δd(i, j))^k)` (value one at distance
zero), `k > 2`, `L = λ_opA^{2+d}`, then
`‖S‖_{4/3→4} ≤ (ε₀^{1/3} + B_{k,δ}λ_op(1 + ε₀^{−d/3}))A²`. -/
theorem probe_globalSmoothing (κm κp δ : ℝ) (k : ℕ) (hκ : 0 < κm ∧ κm ≤ κp) (hk : 2 < k)
    (hδ : 0 < δ) :
    ∃ Bkδ : ℝ, 0 < Bkδ ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (G : Spatial.CellGrid l)
      (S : Matrix (Site l) (Site l) ℂ) (A lamOp ε₀ : ℝ), 0 < d.h → (∀ a, 0 < d.mass a) →
      G.Comparable κm κp (1 / Real.sqrt d.h) → 1 ≤ A → 0 < lamOp → 0 < ε₀ → ε₀ < 1 →
      (∀ x, wNorm 4 d.mass (S *ᵥ x) ≤ A * wNorm 2 d.mass x) →
      (∀ (I J : Fin G.k₁ × Fin G.k₂) (x : Site l → ℂ),
        wNorm 4 d.mass (restrictTo (cellSet G J) (S *ᵥ restrictTo (cellSet G I) x)) ≤
          lamOp * A ^ (2 + dExp) *
            (1 / max 1 ((δ * ⨅ a : {a // G.cell a = I}, ⨅ b : {b // G.cell b = J},
              d.rho a b) ^ k)) *
            (wNorm bStar d.mass (restrictTo (cellSet G I) x) +
              A ^ (-dExp) * wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x))) →
      ∀ x, wNorm 4 d.mass (S *ᵥ x) ≤
        (ε₀ ^ (1 / 3 : ℝ) + Bkδ * lamOp * (1 + ε₀ ^ (-dExp / 3))) * A ^ 2 *
          wNorm (4 / 3) d.mass x := by
  obtain ⟨B, hB, hw⟩ := gsm_weights κm κp δ k hκ hk hδ
  refine ⟨B, hB, fun l _ d G S A lamOp ε₀ hh hmass hG hA hlam hε hε1 hS hblk x => ?_⟩
  obtain ⟨hrow, hcol⟩ := hw l d G hh hG
  have hA0 : 0 < A := by linarith
  set N : ℝ := wNorm (4 / 3) d.mass x with hN
  have hN0 : 0 ≤ N := gsm_wNorm_nonneg hmass _ _
  rcases hN0.eq_or_lt with hz | hpos
  · -- `x = 0`
    have hx0 : x = 0 := by
      have h1 := gsm_wNorm43_rpow hmass x
      rw [← hN, ← hz, Real.zero_rpow (by norm_num)] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_nonneg
        (Real.rpow_nonneg (hmass a).le _) (Real.rpow_nonneg (norm_nonneg _) _))).1 h1.symm
      funext a
      have h3 := h2 a (Finset.mem_univ a)
      have h4 : ‖x a‖ ^ (4 / 3 : ℝ) = 0 :=
        (mul_eq_zero.1 h3).resolve_left (Real.rpow_pos_of_pos (hmass a) _).ne'
      have h5 := (Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)).1 h4
      simpa using h5.1
    rw [hx0, Matrix.mulVec_zero, gsm_wNorm_zero _ (by norm_num), ← hz, mul_zero]
  · -- normalise `‖x‖_{4/3,c} = 1`
    set x' : Site l → ℂ := fun a => ((N⁻¹ : ℝ) : ℂ) * x a with hx'
    have hx'n : wNorm (4 / 3) d.mass x' = 1 := by
      rw [hx', gsm_wNorm_smul hmass (by norm_num) (inv_pos.2 hpos), ← hN, inv_mul_cancel₀ hpos.ne']
    have hcore := gsm_core hmass G S hA0 hlam hε hB.le
      (fun J I => 1 / max 1 ((δ * ⨅ a : {a // G.cell a = I}, ⨅ b : {b // G.cell b = J},
        d.rho a b) ^ k))
      (fun J I => div_nonneg zero_le_one (zero_le_one.trans (le_max_left _ _)))
      hrow hcol hS (fun I J y => hblk I J y) hx'n
    have hSx : S *ᵥ x' = fun a => ((N⁻¹ : ℝ) : ℂ) * (S *ᵥ x) a := by
      have e : x' = ((N⁻¹ : ℝ) : ℂ) • x := rfl
      rw [e, Matrix.mulVec_smul]
      rfl
    rw [hSx, gsm_wNorm_smul hmass (by norm_num) (inv_pos.2 hpos)] at hcore
    have h := mul_le_mul_of_nonneg_left hcore hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h
    calc wNorm 4 d.mass (S *ᵥ x) ≤ N * ((ε₀ ^ (1 / 3 : ℝ) +
        B * lamOp * (1 + ε₀ ^ (-dExp / 3))) * A ^ 2) := h
      _ = _ := by ring

end Anderson2D.Probe
