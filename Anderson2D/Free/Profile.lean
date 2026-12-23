module

public import Anderson2D.Free.Moments
public import Mathlib.Data.Int.Log

/-!
# The column profile of Lemma 5

The profile `p` of (12.6), the column profile `p_u(x) = p(ρ_u(x))`, the norms and integral
operators in `μ = η·counting`, the kernel `F₀ = |F|²`, the bounds on `p`, and the first bounds of
Lemma 5 for the free kernel.
-/

@[expose] public section

open scoped Real
open Filter Topology MeasureTheory
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Free

/-- The profile `p(t)` of (12.6) [fr:profile], with `𝓡 = R`. -/
def convProfile (R t : ℝ) : ℝ :=
  if t ≤ 1 then t ^ (-(1 / 32 : ℝ))
  else max t⁻¹ (min ((R * t) ^ (-(1 / 4 : ℝ))) (Real.sqrt R / t))

/-- The column profile `p_u(x) = p(ρ_u(x))` of §12.3, `ρ_u(x) = η⟨j(x−u)⟩⟨n(x−u)⟩`. -/
def colProfile (L : ℕ) [NeZero L] (z : ℂ) (u : Site L) : Site L → ℝ :=
  fun x => convProfile (kernelRatio z) (z.im * crossWeight L x u)

/-- The norm `‖f‖_{p,μ} = (η Σ_x |f(x)|^p)^{1/p}` of §12.2, `μ = η` times counting measure. -/
def muNorm (L : ℕ) [NeZero L] (η p : ℝ) (f : Site L → ℂ) : ℝ :=
  (η * ∑ x : Site L, ‖f x‖ ^ p) ^ (1 / p)

/-- The integral operator of a kernel `K` in `μ`: `(K f)(x) = η Σ_y K(x, y) f(y)`. -/
def muApply (L : ℕ) [NeZero L] (η : ℝ) (K : Matrix (Site L) (Site L) ℂ) (f : Site L → ℂ) :
    Site L → ℂ :=
  fun x => (η : ℂ) * ∑ y : Site L, K x y * f y

/-- The kernel of the composition of two integral operators in `μ`. -/
def muComp (L : ℕ) [NeZero L] (η : ℝ) (K K' : Matrix (Site L) (Site L) ℂ) :
    Matrix (Site L) (Site L) ℂ :=
  Matrix.of fun x u => (η : ℂ) * ∑ y : Site L, K x y * K' y u

/-- The kernel `|F_xu|²` of `F₀` in §12.2. -/
def kernelSq (L : ℕ) [NeZero L] (z : ℂ) : Matrix (Site L) (Site L) ℂ :=
  Matrix.of fun x u => ((‖freeKernel L z x u‖ ^ 2 : ℝ) : ℂ)

/-! ### The profile (12.6) -/

/-- Below `t = 1` the profile is `t^{−1/32}`. -/
private lemma profile_le_one (R t : ℝ) (h : t ≤ 1) : convProfile R t = t ^ (-(1 / 32 : ℝ)) :=
  ite_eq_left h

/-- Above `t = 1` the profile is the maximum of `t⁻¹` and the smaller of the two other powers. -/
private lemma profile_one_lt (R t : ℝ) (h : 1 < t) :
    convProfile R t = max t⁻¹ (min ((R * t) ^ (-(1 / 4 : ℝ))) (Real.sqrt R / t)) :=
  ite_eq_right (not_le.2 h)

/-- The fourth power of `(𝓡t)^{−1/4}`. -/
private lemma profile_quarter_pow (R t : ℝ) (hR : 0 < R) (ht : 0 < t) :
    ((R * t) ^ (-(1 / 4 : ℝ))) ^ 4 = (R * t)⁻¹ := by
  rw [← Real.rpow_mul_natCast (mul_pos hR ht).le,
    show -(1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]

/-- The bounds on `p` below (12.6) [fr:profile]: `min(t^{−1/32}, t⁻¹) ≤ p(t) ≤ t^{−b}` for
`t > 0`, `𝓡 > 0` and `1/32 ≤ b ≤ 1/2`. -/
theorem convProfile_bounds (R : ℝ) (hR : 0 < R) (t : ℝ) (ht : 0 < t) (b : ℝ)
    (hb : b ∈ Set.Icc (1 / 32 : ℝ) (1 / 2)) :
    min (t ^ (-(1 / 32 : ℝ))) t⁻¹ ≤ convProfile R t ∧ convProfile R t ≤ t ^ (-b) := by
  obtain ⟨hb1, hb2⟩ := hb
  rcases le_or_gt t 1 with h | h
  · rw [profile_le_one R t h]
    exact ⟨min_le_left _ _, Real.rpow_le_rpow_of_exponent_ge ht h (neg_le_neg hb1)⟩
  rw [profile_one_lt R t h]
  refine ⟨(min_le_right _ _).trans (le_max_left _ _), max_le ?_ ?_⟩
  · rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h.le (by linarith)
  set m : ℝ := min ((R * t) ^ (-(1 / 4 : ℝ))) (Real.sqrt R / t) with hm
  have hm0 : 0 ≤ m := le_min (Real.rpow_nonneg (mul_pos hR ht).le _)
    (div_nonneg (Real.sqrt_nonneg _) ht.le)
  have hs : (t ^ (-(1 / 2 : ℝ))) ^ 2 = t⁻¹ := by
    rw [← Real.rpow_mul_natCast ht.le, show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  have h2 : m ≤ t ^ (-(1 / 2 : ℝ)) := by
    refine (pow_le_pow_iff_left₀ hm0 (Real.rpow_nonneg ht.le _) (by norm_num : (6 : ℕ) ≠ 0)).1 ?_
    calc m ^ 6 = m ^ 4 * m ^ 2 := by ring
      _ ≤ ((R * t) ^ (-(1 / 4 : ℝ))) ^ 4 * (Real.sqrt R / t) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hm0 (min_le_left _ _) 4)
          (pow_le_pow_left₀ hm0 (min_le_right _ _) 2) (sq_nonneg _)
          (pow_nonneg (Real.rpow_nonneg (mul_pos hR ht).le _) 4)
      _ = (t⁻¹) ^ 3 := by
        rw [profile_quarter_pow R t hR ht, div_pow, Real.sq_sqrt hR.le]
        field_simp
      _ = (t ^ (-(1 / 2 : ℝ))) ^ 6 := by
        rw [← hs]
        ring
  exact h2.trans (Real.rpow_le_rpow_of_exponent_le h.le (by linarith))

/-- The profile is positive for `t > 0`. -/
private lemma profile_pos (R t : ℝ) (hR : 0 < R) (ht : 0 < t) : 0 < convProfile R t :=
  (lt_min (Real.rpow_pos_of_pos ht _) (inv_pos.2 ht)).trans_le
    (convProfile_bounds R hR t ht (1 / 32) ⟨le_rfl, by norm_num⟩).1

/-! ### The profile dominates the profile of (12.3) -/

/-- `Π(𝓡, t) ≤ 4096 p(t)` for `𝓡 ≥ 1` and `t > 0`, `Π` the profile of (12.3) [fr:point]. -/
private lemma profile_dominates (R t : ℝ) (hR : 1 ≤ R) (ht : 0 < t) :
    kernelProfile R t ≤ 4096 * convProfile R t := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hRt : 0 < R * t := mul_pos hR0 ht
  have hp : 0 ≤ convProfile R t := (profile_pos R t hR0 ht).le
  have hA0 : 0 ≤ (R * t) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hRt.le _
  have hB0 : 0 ≤ Real.sqrt R / t := div_nonneg (Real.sqrt_nonneg _) ht.le
  have hA : ((R * t) ^ (-(1 / 4 : ℝ))) ^ 4 = (R * t)⁻¹ := profile_quarter_pow R t hR0 ht
  have hB : (Real.sqrt R / t) ^ 4 = R ^ 2 / t ^ 4 := by
    rw [div_pow, show Real.sqrt R ^ 4 = (Real.sqrt R ^ 2) ^ 2 by ring, Real.sq_sqrt hR0.le]
  unfold kernelProfile
  split_ifs with h1 h2
  · have ht1 : t ≤ 1 := (le_mul_of_one_le_left ht.le hR).trans h1
    rw [profile_le_one R t ht1]
    set s : ℝ := -Real.log t with hs
    have hs0 : 0 ≤ s := neg_nonneg.2 (Real.log_nonpos ht.le ht1)
    have hlog : Real.log (1 / (R * t)) ≤ s := by
      rw [one_div, Real.log_inv, hs, neg_le_neg_iff]
      exact Real.log_le_log ht (le_mul_of_one_le_left ht.le hR)
    have h0 : 0 ≤ Real.log (1 / (R * t)) := Real.log_nonneg ((one_le_div hRt).2 h1)
    have e : t ^ (-(1 / 32 : ℝ)) = Real.exp (s / 32) := by
      rw [Real.rpow_def_of_pos ht, hs]
      congr 1
      ring
    have h3 : 1 + s ≤ 64 * Real.exp (s / 64) := by
      have := Real.add_one_le_exp (s / 64)
      linarith
    calc (1 + Real.log (1 / (R * t))) ^ 2 ≤ (64 * Real.exp (s / 64)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ = 4096 * t ^ (-(1 / 32 : ℝ)) := by
        rw [e, mul_pow, ← Real.exp_natCast_mul]
        congr 1
        · norm_num
        · congr 1
          push_cast
          ring
  · rcases le_or_gt t 1 with ht1 | ht1
    · have hA1 : (R * t) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (not_le.1 h1).le (by norm_num)
      have hB1 : 1 ≤ convProfile R t := by
        rw [profile_le_one R t ht1]
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by norm_num)
      linarith
    · have hAB : (R * t) ^ (-(1 / 4 : ℝ)) ≤ Real.sqrt R / t := by
        refine (pow_le_pow_iff_left₀ hA0 hB0 (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
        rw [hA, hB, inv_eq_one_div, div_le_div_iff₀ hRt (pow_pos ht 4)]
        have h3 : t ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ ht.le h2 3
        linear_combination t * h3
      have : (R * t) ^ (-(1 / 4 : ℝ)) ≤ convProfile R t := by
        rw [profile_one_lt R t ht1, min_eq_left hAB]
        exact le_max_right _ _
      linarith
  · have hRt' : R < t := not_le.1 h2
    have ht1 : 1 < t := hR.trans_lt hRt'
    have hBA : Real.sqrt R / t ≤ (R * t) ^ (-(1 / 4 : ℝ)) := by
      refine (pow_le_pow_iff_left₀ hB0 hA0 (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
      rw [hA, hB, inv_eq_one_div, div_le_div_iff₀ (pow_pos ht 4) hRt]
      have h3 : R ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hR0.le hRt'.le 3
      linear_combination t * h3
    have : Real.sqrt R / t ≤ convProfile R t := by
      rw [profile_one_lt R t ht1, min_eq_right hBA]
      exact le_max_right _ _
    linarith

/-! ### Counting and summation -/

/-- The shell count of Lemma 5 [fr:conv] at every level `T ≥ η`, including the levels below
one. -/
private lemma profile_count : ∃ r K : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < K ∧
    ∀ (L : ℕ) [NeZero L] (z : ℂ), 0 < z.im → |z.re| + z.im ≤ r → 1 ≤ z.im ^ 2 * L →
    ∀ (u : Site L) (T : ℝ), z.im ≤ T →
      z.im * (lowSet L z u T).card ≤
        K * T * (1 + |Real.log z.im| + max (Real.log T) 0) := by
  obtain ⟨r₀, C, hr₀, hC, h⟩ := lowSet_card_le
  set r : ℝ := min r₀ 1 with hr
  have hr0 : 0 < r := lt_min hr₀ one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrr : r ≤ r₀ := min_le_left _ _
  have hir : 1 ≤ 1 / r := (one_le_div hr0).2 hr1
  have hlr : 0 ≤ Real.log (1 / r) := Real.log_nonneg hir
  set K : ℝ := C * (1 / r) * (1 + Real.log (1 / r)) with hK
  have hCK : C ≤ K := by
    have h1 : 1 ≤ (1 / r) * (1 + Real.log (1 / r)) :=
      one_le_mul_of_one_le_of_one_le hir (le_add_of_nonneg_right hlr)
    calc C = C * 1 := (mul_one _).symm
      _ ≤ C * ((1 / r) * (1 + Real.log (1 / r))) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = K := by rw [hK, mul_assoc]
  refine ⟨r, K, hr0, hr1, hC.trans_le hCK, fun L _ z hz hzr hL u T hηT => ?_⟩
  have hT0 : 0 < T := hz.trans_le hηT
  have habs := abs_nonneg (Real.log z.im)
  rcases le_or_gt 1 T with hT | hT
  · have h1 := h L z hz (hzr.trans hrr) hL u T hT
    have h2 : max (Real.log T) 0 = Real.log T := max_eq_left (Real.log_nonneg hT)
    rw [h2]
    refine h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCK hT0.le) ?_)
    linarith [Real.log_nonneg hT]
  have hηr : z.im ≤ r := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hzr
  have hη1 : z.im ≤ 1 := hηr.trans hr1
  set S : ℝ := T / z.im with hS
  have hS1 : 1 ≤ S := (one_le_div hz).2 hηT
  have hS0 : 0 < S := one_pos.trans_le hS1
  set S' : ℝ := max S (1 / r) with hS'
  have hS'0 : 0 < S' := hS0.trans_le (le_max_left _ _)
  have hS'1 : 1 ≤ S' := hS1.trans (le_max_left _ _)
  have hS'η : S' ≤ 1 / z.im :=
    max_le (div_le_div_of_nonneg_right hT.le hz.le) (one_div_le_one_div_of_le hz hηr)
  set z' : ℂ := ⟨0, 1 / S'⟩ with hz'
  have hz'im : z'.im = 1 / S' := rfl
  have hz'0 : 0 < z'.im := by
    rw [hz'im]
    exact one_div_pos.2 hS'0
  have hz'r : |z'.re| + z'.im ≤ r₀ := by
    have h1 : 1 / S' ≤ r := by
      have := one_div_le_one_div_of_le (one_div_pos.2 hr0) (le_max_right S (1 / r))
      rwa [one_div_one_div] at this
    have h2 : z'.re = 0 := rfl
    rw [h2, abs_zero, zero_add, hz'im]
    exact h1.trans hrr
  have hz'L : 1 ≤ z'.im ^ 2 * L := by
    have h1 : z.im ≤ z'.im := by
      rw [hz'im]
      have := one_div_le_one_div_of_le hS'0 hS'η
      rwa [one_div_one_div] at this
    exact hL.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le h1 2) (Nat.cast_nonneg _))
  have h1 := h L z' hz'0 hz'r hz'L u 1 le_rfl
  have hsub : lowSet L z u T ⊆ lowSet L z' u 1 := by
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h2 : crossWeight L x u ≤ S' := by
      refine le_trans ?_ (le_max_left _ _)
      rw [hS, le_div_iff₀ hz, mul_comm]
      exact hx'
    rw [hz'im, one_div_mul_eq_div, div_le_one hS'0]
    exact h2
  have hcard : ((lowSet L z u T).card : ℝ) ≤ (lowSet L z' u 1).card :=
    Nat.cast_le.2 (Finset.card_le_card hsub)
  have hlogS' : 0 ≤ Real.log S' := Real.log_nonneg hS'1
  have h2 : |Real.log z'.im| = Real.log S' := by
    rw [hz'im, one_div, Real.log_inv, abs_neg, abs_of_nonneg hlogS']
  have h3 : ((lowSet L z' u 1).card : ℝ) ≤ C * S' * (1 + Real.log S') := by
    rw [h2, Real.log_one, add_zero, hz'im, one_div_mul_eq_div, div_le_iff₀ hS'0] at h1
    linear_combination h1
  have h4 : S' ≤ S * (1 / r) :=
    max_le (le_mul_of_one_le_right hS0.le hir) (le_mul_of_one_le_left (one_div_pos.2 hr0).le hS1)
  have hlogS : 0 ≤ Real.log S := Real.log_nonneg hS1
  have h5 : 1 + Real.log S' ≤ (1 + Real.log (1 / r)) * (1 + Real.log S) := by
    have h6 : Real.log S' ≤ Real.log S + Real.log (1 / r) := by
      rw [← Real.log_mul hS0.ne' (one_div_pos.2 hr0).ne']
      exact Real.log_le_log hS'0 h4
    have h7 : 0 ≤ Real.log (1 / r) * Real.log S := mul_nonneg hlr hlogS
    linear_combination h6 + h7
  have h8 : ((lowSet L z u T).card : ℝ) ≤
      C * (S * (1 / r)) * ((1 + Real.log (1 / r)) * (1 + Real.log S)) :=
    hcard.trans (h3.trans (mul_le_mul (mul_le_mul_of_nonneg_left h4 hC.le) h5
      (by linarith) (mul_nonneg hC.le (mul_nonneg hS0.le (one_div_pos.2 hr0).le))))
  have h9 : z.im * S = T := by
    rw [hS, mul_div_cancel₀ _ hz.ne']
  have hlogT : Real.log T ≤ 0 := Real.log_nonpos hT0.le hT.le
  have h10 : 1 + Real.log S = 1 + |Real.log z.im| + max (Real.log T) 0 + Real.log T := by
    rw [hS, Real.log_div hT0.ne' hz.ne', max_eq_right hlogT,
      abs_of_nonpos (Real.log_nonpos hz.le hη1)]
    ring
  have h11 : 1 + Real.log S ≤ 1 + |Real.log z.im| + max (Real.log T) 0 := by
    linarith
  calc z.im * (lowSet L z u T).card
      ≤ z.im * (C * (S * (1 / r)) * ((1 + Real.log (1 / r)) * (1 + Real.log S))) :=
        mul_le_mul_of_nonneg_left h8 hz.le
    _ = K * T * (1 + Real.log S) := by
        rw [hK, ← h9]
        ring
    _ ≤ K * T * (1 + |Real.log z.im| + max (Real.log T) 0) :=
        mul_le_mul_of_nonneg_left h11 (mul_nonneg (hC.le.trans hCK) hT0.le)

/-- A sum over sites is at most the sum over the dyadic shells of `t` of a shell bound times the
number of sites below the upper end of the shell. -/
private lemma profile_shells {ι : Type*} [Fintype ι] (t : ι → ℝ) (g : ι → ℝ) (M : ℤ → ℝ)
    (hg : ∀ x, g x ≤ M (Int.log 2 (t x))) (hM : ∀ k, 0 ≤ M k) :
    ∑ x, g x ≤ ∑ k ∈ Finset.univ.image (fun x => Int.log 2 (t x)),
      M k * (Finset.univ.filter fun x => t x ≤ (2 : ℝ) ^ (k + 1)).card := by
  refine (Finset.sum_le_sum fun x _ => hg x).trans ?_
  rw [Finset.sum_comp M fun x => Int.log 2 (t x)]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card fun x hx => ?_)) (hM k)
  have h := (Finset.mem_filter.1 hx).2
  have h1 := Int.lt_zpow_succ_log_self (R := ℝ) one_lt_two (t x)
  rw [h, Nat.cast_ofNat] at h1
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.le⟩

/-- A finite sum whose terms are bounded by a summable function of an integer label with at most
`N` terms for each label. -/
private lemma profile_sum_le_tsum {ι : Type*} (s : Finset ι) (n : ι → ℕ) (f : ι → ℝ)
    (h : ℕ → ℝ) (N : ℕ) (h0 : ∀ d, 0 ≤ h d) (hs : Summable h)
    (hfib : ∀ d, (s.filter fun i => n i = d).card ≤ N) (hf : ∀ i ∈ s, f i ≤ h (n i)) :
    ∑ i ∈ s, f i ≤ N * ∑' d, h d := by
  refine (Finset.sum_le_sum hf).trans ?_
  rw [Finset.sum_comp h n]
  calc ∑ d ∈ s.image n, (s.filter fun i => n i = d).card • h d
      ≤ ∑ d ∈ s.image n, (N : ℝ) * h d := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hfib d)) (h0 d)
    _ = N * ∑ d ∈ s.image n, h d := (Finset.mul_sum _ _ _).symm
    _ ≤ N * ∑' d, h d :=
        mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun d _ => h0 d) (Nat.cast_nonneg _)

/-- `Σ_d (d + c) r^d` converges for `0 ≤ r < 1`. -/
private lemma profile_summable (c r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable fun d : ℕ => ((d : ℝ) + c) * r ^ d := by
  have h2 : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have h3 := summable_pow_mul_geometric_of_norm_lt_one 1 h2
  have h4 := (summable_geometric_of_lt_one h0 h1).mul_left c
  refine (h3.add h4).congr fun d => ?_
  rw [pow_one]
  ring

/-! ### The norms of the column profile -/

/-- On a dyadic shell `t ≥ a ≥ 1`, `p(t)² ≤ a⁻² + min((a/𝓡)^{1/2}, 𝓡/a)/a`. -/
private lemma profile_sq_le (R a t : ℝ) (hR : 1 ≤ R) (ha : 1 ≤ a) (hat : a ≤ t) :
    convProfile R t ^ 2 ≤ (a⁻¹) ^ 2 + min (Real.sqrt (a / R)) (R / a) / a := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have ha0 : 0 < a := one_pos.trans_le ha
  have ht0 : 0 < t := ha0.trans_le hat
  have hm0 : 0 ≤ min (Real.sqrt (a / R)) (R / a) / a :=
    div_nonneg (le_min (Real.sqrt_nonneg _) (div_nonneg hR0.le ha0.le)) ha0.le
  rcases le_or_gt t 1 with ht | ht
  · have ha1 : a = 1 := le_antisymm (hat.trans ht) ha
    have ht1 : t = 1 := le_antisymm ht (ha.trans hat)
    rw [profile_le_one R t ht, ht1, Real.one_rpow, one_pow]
    calc (1 : ℝ) = (a⁻¹) ^ 2 := by rw [ha1, inv_one, one_pow]
      _ ≤ _ := le_add_of_nonneg_right hm0
  rw [profile_one_lt R t ht]
  set A : ℝ := (R * t) ^ (-(1 / 4 : ℝ)) with hA
  set B : ℝ := Real.sqrt R / t with hB
  have hA0 : 0 ≤ A := Real.rpow_nonneg (mul_pos hR0 ht0).le _
  have hB0 : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _) ht0.le
  have hm : 0 ≤ min A B := le_min hA0 hB0
  have h1 : max t⁻¹ (min A B) ^ 2 ≤ (t⁻¹) ^ 2 + (min A B) ^ 2 := by
    rcases le_total t⁻¹ (min A B) with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have h2 : (t⁻¹) ^ 2 ≤ (a⁻¹) ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.2 ht0.le) (inv_anti₀ ha0 hat) 2
  have h3 : A ^ 2 ≤ Real.sqrt (a / R) / a := by
    refine (pow_le_pow_iff_left₀ (sq_nonneg _) (div_nonneg (Real.sqrt_nonneg _) ha0.le)
      two_ne_zero).1 ?_
    have e1 : (A ^ 2) ^ 2 = (R * t)⁻¹ := by
      rw [← profile_quarter_pow R t hR0 ht0, hA]
      ring
    have e2 : (Real.sqrt (a / R) / a) ^ 2 = (R * a)⁻¹ := by
      rw [div_pow, Real.sq_sqrt (div_nonneg ha0.le hR0.le)]
      field_simp
    rw [e1, e2]
    exact inv_anti₀ (mul_pos hR0 ha0) (mul_le_mul_of_nonneg_left hat hR0.le)
  have h4 : B ^ 2 ≤ R / a / a := by
    rw [hB, div_pow, Real.sq_sqrt hR0.le, div_div, ← sq]
    exact div_le_div_of_nonneg_left hR0.le (pow_pos ha0 2) (pow_le_pow_left₀ ha0.le hat 2)
  have h5 : (min A B) ^ 2 ≤ min (Real.sqrt (a / R)) (R / a) / a := by
    rw [← min_div_div_right ha0.le]
    exact le_min ((pow_le_pow_left₀ hm (min_le_left _ _) 2).trans h3)
      ((pow_le_pow_left₀ hm (min_le_right _ _) 2).trans h4)
  exact h1.trans (add_le_add h2 h5)

/-- `min((2^j/𝓡)^{1/2}, 𝓡/2^j) ≤ 2 (√2/2)^{|j − M|}` for `2^M ≤ 𝓡 ≤ 2^{M+1}`. -/
private lemma profile_min_le (R : ℝ) (hR : 1 ≤ R) (M j : ℕ) (h1 : (2 : ℝ) ^ M ≤ R)
    (h2 : R ≤ (2 : ℝ) ^ (M + 1)) :
    min (Real.sqrt ((2 : ℝ) ^ j / R)) (R / (2 : ℝ) ^ j) ≤
      2 * (Real.sqrt 2 / 2) ^ ((j : ℤ) - M).natAbs := by
  have hR0 : 0 < R := one_pos.trans_le hR
  set ρ : ℝ := Real.sqrt 2 / 2 with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (Real.sqrt_nonneg _) zero_le_two
  have hρ2 : ρ ^ 2 = 1 / 2 := by
    rw [hρ, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hρh : 1 / 2 ≤ ρ := by
    have : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 one_le_two
    rw [hρ]
    linarith
  set d : ℕ := ((j : ℤ) - M).natAbs with hd
  rcases le_or_gt j M with h | h
  · have hM : M = j + d := by omega
    refine (min_le_left _ _).trans ?_
    have h3 : (2 : ℝ) ^ j / R ≤ (ρ ^ d) ^ 2 := by
      have e : (ρ ^ d) ^ 2 = (2 : ℝ) ^ j / (2 : ℝ) ^ M := by
        rw [← pow_mul, mul_comm, pow_mul, hρ2, hM, pow_add, div_pow, one_pow]
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (pow_nonneg zero_le_two _) (pow_pos two_pos _) h1
    refine (Real.sqrt_le_sqrt h3).trans ?_
    rw [Real.sqrt_sq (pow_nonneg hρ0 _)]
    exact le_mul_of_one_le_left (pow_nonneg hρ0 _) one_le_two
  · have hj : j = M + d := by omega
    refine (min_le_right _ _).trans ?_
    have h3 : R / (2 : ℝ) ^ j ≤ 2 * (1 / 2) ^ d := by
      rw [div_le_iff₀ (pow_pos two_pos _)]
      refine h2.trans_eq ?_
      rw [hj, pow_add, pow_add, div_pow, one_pow]
      field_simp
    exact h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hρh d) zero_le_two)

/-- The sum of `p_u² + p_u⁴` in `μ` is `O(1 + |log η|)`: the bounds on `‖p_u‖_{2,μ}` and
`‖p_u‖_{4,μ}` in (12.7) [fr:squared]. -/
private lemma profile_sq_sum : ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (z : ℂ), 0 < z.im → |z.re| + z.im ≤ r → 1 ≤ z.im ^ 2 * L →
    ∀ u : Site L,
      z.im * ∑ x : Site L, (colProfile L z u x ^ 2 + colProfile L z u x ^ 4) ≤
        C * (1 + |Real.log z.im|) := by
  obtain ⟨r, K, hr0, hr1, hK0, hcount⟩ := profile_count
  set ρ : ℝ := Real.sqrt 2 / 2 with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (Real.sqrt_nonneg _) zero_le_two
  have hρ2 : ρ ^ 2 = 1 / 2 := by
    rw [hρ, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hρ1 : ρ < 1 := by
    refine (pow_lt_one_iff_of_nonneg hρ0 two_ne_zero).1 ?_
    rw [hρ2]
    norm_num
  set H1 : ℕ → ℝ := fun j => 2 * Real.sqrt 2 * ρ ^ j with hH1
  set H2 : ℕ → ℝ := fun j => 4 * (((j : ℝ) + 2) * (1 / 2) ^ j) with hH2
  set H3 : ℕ → ℝ := fun d => 8 * (((d : ℝ) + 4) * ρ ^ d) with hH3
  have hH10 : ∀ j, 0 ≤ H1 j := fun j =>
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (pow_nonneg hρ0 _)
  have hH20 : ∀ j, 0 ≤ H2 j := fun j => by
    simp only [hH2]
    positivity
  have hH30 : ∀ d, 0 ≤ H3 d := fun d => by
    have := pow_nonneg hρ0 d
    simp only [hH3]
    positivity
  have hs1 : Summable H1 := (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  have hs2 : Summable H2 := (profile_summable 2 (1 / 2) (by norm_num) (by norm_num)).mul_left 4
  have hs3 : Summable H3 := (profile_summable 4 ρ hρ0 hρ1).mul_left 8
  have hT1 : 0 < ∑' j, H1 j := by
    refine hs1.tsum_pos hH10 0 ?_
    simp only [hH1, pow_zero, mul_one]
    positivity
  have hT2 : 0 ≤ ∑' j, H2 j := tsum_nonneg hH20
  have hT3 : 0 ≤ ∑' d, H3 d := tsum_nonneg hH30
  set C : ℝ := K * ((∑' j, H1 j) + (∑' j, H2 j) + 2 * (∑' d, H3 d)) with hC
  have hC0 : 0 < C := mul_pos hK0 (by linarith)
  refine ⟨r, C, hr0, hr1, hC0, fun L _ z hz hzr hL u => ?_⟩
  set η : ℝ := z.im with hη
  set R : ℝ := kernelRatio z with hR
  set Λ : ℝ := 1 + |Real.log η| with hΛ
  have hΛ1 : 1 ≤ Λ := le_add_of_nonneg_right (abs_nonneg _)
  have hηr : η ≤ r := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hzr
  have hη1 : η ≤ 1 := hηr.trans hr1
  have hR1 : 1 ≤ R := by
    rw [hR, kernelRatio, ← hη, one_le_div hz]
    linarith [abs_nonneg z.re]
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hRη : R ≤ 1 / η := by
    rw [hR, kernelRatio, ← hη]
    exact div_le_div_of_nonneg_right (hzr.trans hr1) hz.le
  have hlogR : Real.log R ≤ |Real.log η| := by
    have h := Real.log_le_log hR0 hRη
    rw [one_div, Real.log_inv] at h
    exact h.trans (neg_le_abs _)
  set M : ℕ := Nat.log 2 ⌊R⌋₊ with hM
  have hfl : ⌊R⌋₊ ≠ 0 := (Nat.floor_pos.2 hR1).ne'
  have hM1 : (2 : ℝ) ^ M ≤ R := by
    have h : 2 ^ M ≤ ⌊R⌋₊ := Nat.pow_log_le_self 2 hfl
    exact_mod_cast (Nat.le_floor_iff hR0.le).1 h
  have hM2 : R ≤ (2 : ℝ) ^ (M + 1) := by
    have h : ⌊R⌋₊ + 1 ≤ 2 ^ (M + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have h' : ((⌊R⌋₊ : ℝ) + 1) ≤ (2 : ℝ) ^ (M + 1) := by exact_mod_cast h
    exact (Nat.lt_floor_add_one R).le.trans h'
  have hMΛ : (M : ℝ) ≤ 2 * Λ := by
    have h := Real.log_le_log (pow_pos two_pos M) hM1
    rw [Real.log_pow] at h
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) M)
    have h4 := abs_nonneg (Real.log η)
    rw [hΛ]
    linarith
  set t : Site L → ℝ := fun x => η * crossWeight L x u with ht
  have htη : ∀ x, η ≤ t x := fun x =>
    le_mul_of_one_le_right hz.le (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have ht0 : ∀ x, 0 < t x := fun x => hz.trans_le (htη x)
  set Q : ℝ → ℝ := fun a => (a⁻¹) ^ 2 + min (Real.sqrt (a / R)) (R / a) / a with hQ
  have hQ0 : ∀ a : ℝ, 0 < a → 0 ≤ Q a := fun a ha =>
    add_nonneg (sq_nonneg _)
      (div_nonneg (le_min (Real.sqrt_nonneg _) (div_nonneg hR0.le ha.le)) ha.le)
  set Mk : ℤ → ℝ := fun k =>
    if k < 0 then 2 * Real.sqrt 2 ^ k.natAbs else 2 * Q ((2 : ℝ) ^ k.toNat) with hMk
  have hMk0 : ∀ k, 0 ≤ Mk k := fun k => by
    simp only [hMk]
    split_ifs
    · exact mul_nonneg zero_le_two (pow_nonneg (Real.sqrt_nonneg _) _)
    · exact mul_nonneg zero_le_two (hQ0 _ (pow_pos two_pos _))
  have hg : ∀ x, colProfile L z u x ^ 2 + colProfile L z u x ^ 4 ≤ Mk (Int.log 2 (t x)) := by
    intro x
    have he : colProfile L z u x = convProfile R (t x) := rfl
    rw [he]
    have hlo := Int.zpow_log_le_self (R := ℝ) one_lt_two (ht0 x)
    have hhi := Int.lt_zpow_succ_log_self (R := ℝ) one_lt_two (t x)
    rw [Nat.cast_ofNat] at hlo hhi
    set k := Int.log 2 (t x)
    simp only [hMk]
    split_ifs with hk
    · have htx1 : t x ≤ 1 := by
        have h1 : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ one_le_two (by omega)
        rw [zpow_zero] at h1
        exact hhi.le.trans h1
      have hb : (t x) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 ^ k.natAbs := by
        have h1 := Real.rpow_le_rpow_of_nonpos (zpow_pos two_pos k) hlo
          (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
        refine h1.trans_eq ?_
        have e : (2 : ℝ) ^ k = ((2 : ℝ) ^ k.natAbs)⁻¹ := by
          rw [← zpow_natCast, ← zpow_neg]
          congr 1
          omega
        rw [e, Real.inv_rpow (pow_nonneg zero_le_two _),
          Real.rpow_neg (pow_nonneg zero_le_two _), inv_inv, ← Real.sqrt_eq_rpow,
          Real.sqrt_eq_iff_eq_sq (pow_nonneg zero_le_two _)
            (pow_nonneg (Real.sqrt_nonneg _) _), ← pow_mul, mul_comm, pow_mul,
          Real.sq_sqrt zero_le_two]
      have hpow : ∀ n : ℕ, n ≤ 16 → convProfile R (t x) ^ n ≤ Real.sqrt 2 ^ k.natAbs := by
        intro n hn
        refine le_trans ?_ hb
        rw [profile_le_one R _ htx1, ← Real.rpow_mul_natCast (ht0 x).le]
        refine Real.rpow_le_rpow_of_exponent_ge (ht0 x) htx1 ?_
        have : (n : ℝ) ≤ 16 := by exact_mod_cast hn
        linarith
      rw [two_mul]
      exact add_le_add (hpow 2 (by norm_num)) (hpow 4 (by norm_num))
    · have hkj : k = (k.toNat : ℤ) := by omega
      have hlo' : (2 : ℝ) ^ k.toNat ≤ t x := by
        rw [← zpow_natCast, ← hkj]
        exact hlo
      have h1a : (1 : ℝ) ≤ (2 : ℝ) ^ k.toNat := one_le_pow₀ one_le_two
      have htx1 : 1 ≤ t x := h1a.trans hlo'
      have hp0 : 0 ≤ convProfile R (t x) := (profile_pos R _ hR0 (ht0 x)).le
      have hp1 : convProfile R (t x) ≤ 1 :=
        (convProfile_bounds R hR0 _ (ht0 x) (1 / 2) ⟨by norm_num, le_rfl⟩).2.trans
          (Real.rpow_le_one_of_one_le_of_nonpos htx1 (by norm_num))
      have h4 : convProfile R (t x) ^ 4 ≤ convProfile R (t x) ^ 2 :=
        pow_le_pow_of_le_one hp0 hp1 (by norm_num)
      have h2 : convProfile R (t x) ^ 2 ≤ Q ((2 : ℝ) ^ k.toNat) :=
        profile_sq_le R _ _ hR1 h1a hlo'
      linarith
  have hsum := profile_shells t _ Mk hg hMk0
  set I : Finset ℤ := Finset.univ.image (fun x => Int.log 2 (t x)) with hI
  have hterm : ∀ k ∈ I, η * (Mk k * (Finset.univ.filter fun x => t x ≤ (2 : ℝ) ^ (k + 1)).card) ≤
      Mk k * (K * (2 : ℝ) ^ (k + 1) * (Λ + max (Real.log ((2 : ℝ) ^ (k + 1))) 0)) := by
    intro k hk
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hk
    have hhi := Int.lt_zpow_succ_log_self (R := ℝ) one_lt_two (t x)
    rw [Nat.cast_ofNat, hx] at hhi
    have h := hcount L z hz hzr hL u ((2 : ℝ) ^ (k + 1)) ((htη x).trans hhi.le)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (hMk0 k)
  have hneg : ∑ k ∈ I.filter (fun k => k < 0),
      Mk k * (K * (2 : ℝ) ^ (k + 1) * (Λ + max (Real.log ((2 : ℝ) ^ (k + 1))) 0)) ≤
      K * Λ * ∑' j, H1 j := by
    have h := profile_sum_le_tsum (I.filter fun k => k < 0) (fun k => k.natAbs - 1)
      (fun k => Mk k * (K * (2 : ℝ) ^ (k + 1) * (Λ + max (Real.log ((2 : ℝ) ^ (k + 1))) 0)))
      (fun j => K * Λ * H1 j) 1
      (fun j => mul_nonneg (mul_nonneg hK0.le (zero_le_one.trans hΛ1)) (hH10 j))
      (hs1.mul_left _) (fun d => ?_) (fun k hk => ?_)
    · rwa [Nat.cast_one, one_mul, tsum_mul_left] at h
    · refine Finset.card_le_one.2 fun a ha b hb => ?_
      simp only [Finset.mem_filter] at ha hb
      omega
    · have hk0 := (Finset.mem_filter.1 hk).2
      set j : ℕ := k.natAbs - 1 with hj
      have e1 : k.natAbs = j + 1 := by omega
      have e2 : (2 : ℝ) ^ (k + 1) = (1 / 2) ^ j := by
        rw [show k + 1 = -(j : ℤ) by omega, zpow_neg, zpow_natCast, one_div, inv_pow]
      have e3 : max (Real.log ((2 : ℝ) ^ (k + 1))) 0 = 0 := by
        refine max_eq_right (Real.log_nonpos (zpow_nonneg zero_le_two _) ?_)
        rw [e2]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      have e4 : Real.sqrt 2 * (1 / 2) = ρ := by rw [hρ]; ring
      simp only [hMk, ite_eq_left hk0, e1, e3, add_zero]
      rw [e2]
      refine le_of_eq ?_
      simp only [hH1]
      rw [← e4, mul_pow, pow_succ]
      ring
  have hpos : ∑ k ∈ I.filter (fun k => ¬ k < 0),
      Mk k * (K * (2 : ℝ) ^ (k + 1) * (Λ + max (Real.log ((2 : ℝ) ^ (k + 1))) 0)) ≤
      K * Λ * (∑' j, H2 j) + K * Λ * (2 * (∑' d, H3 d)) := by
    have hKΛ : 0 ≤ K * Λ := mul_nonneg hK0.le (zero_le_one.trans hΛ1)
    have hsplit : ∀ k ∈ I.filter (fun k => ¬ k < 0),
        Mk k * (K * (2 : ℝ) ^ (k + 1) * (Λ + max (Real.log ((2 : ℝ) ^ (k + 1))) 0)) ≤
        K * Λ * H2 k.toNat + K * Λ * H3 ((k - M).natAbs) := by
      intro k hk
      have hk0 := (Finset.mem_filter.1 hk).2
      set j : ℕ := k.toNat with hj
      have hkj : k = (j : ℤ) := by omega
      have ea : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ j := by
        rw [hkj, ← Nat.cast_add_one, zpow_natCast, pow_succ']
      have hMkk : Mk k = 2 * Q ((2 : ℝ) ^ j) := by
        simp only [hMk, ite_eq_right hk0, ← hj]
      set a : ℝ := (2 : ℝ) ^ j with ha
      have ha0 : 0 < a := pow_pos two_pos _
      set m : ℝ := min (Real.sqrt (a / R)) (R / a) with hm
      have hm0 : 0 ≤ m := le_min (Real.sqrt_nonneg _) (div_nonneg hR0.le ha0.le)
      set d : ℕ := (k - M).natAbs with hd
      have hmd : m ≤ 2 * ρ ^ d := by
        have h := profile_min_le R hR1 M j hM1 hM2
        rw [← hkj] at h
        exact h
      have hlog : max (Real.log ((2 : ℝ) ^ (k + 1))) 0 ≤ (j : ℝ) + 1 := by
        refine max_le ?_ (by positivity)
        rw [ea, ha, ← pow_succ', Real.log_pow, Nat.cast_add_one]
        refine mul_le_of_le_one_right (by positivity) ?_
        have := Real.log_two_lt_d9
        linarith
      have hw1 : Λ + max (Real.log ((2 : ℝ) ^ (k + 1))) 0 ≤ Λ * ((j : ℝ) + 2) := by
        have h := mul_le_mul_of_nonneg_right hΛ1 (show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity)
        linear_combination hlog + h
      have hjd : (j : ℝ) ≤ (M : ℝ) + d := by
        have : j ≤ M + d := by omega
        exact_mod_cast this
      have hw2 : Λ + max (Real.log ((2 : ℝ) ^ (k + 1))) 0 ≤ Λ * ((d : ℝ) + 4) := by
        have h := mul_le_mul_of_nonneg_right hΛ1 (show (0 : ℝ) ≤ (d : ℝ) + 1 by positivity)
        linear_combination hlog + hjd + hMΛ + h
      set w : ℝ := Λ + max (Real.log ((2 : ℝ) ^ (k + 1))) 0 with hw
      have hw0 : 0 ≤ w := add_nonneg (zero_le_one.trans hΛ1) (le_max_right _ _)
      have e : Mk k * (K * (2 : ℝ) ^ (k + 1) * w) = 4 * K * (a⁻¹ * w) + 4 * K * (m * w) := by
        rw [hMkk, ea]
        simp only [hQ, ← hm]
        field_simp
        ring
      have ei : a⁻¹ = (1 / 2 : ℝ) ^ j := by rw [ha, one_div, inv_pow]
      have t1 : a⁻¹ * w ≤ (1 / 2 : ℝ) ^ j * (Λ * ((j : ℝ) + 2)) := by
        rw [ei]
        exact mul_le_mul_of_nonneg_left hw1 (pow_nonneg (by norm_num) _)
      have t2 : m * w ≤ (2 * ρ ^ d) * (Λ * ((d : ℝ) + 4)) :=
        mul_le_mul hmd hw2 hw0 (mul_nonneg zero_le_two (pow_nonneg hρ0 _))
      rw [e]
      have h4K : 0 ≤ 4 * K := mul_nonneg (by norm_num) hK0.le
      refine (add_le_add (mul_le_mul_of_nonneg_left t1 h4K)
        (mul_le_mul_of_nonneg_left t2 h4K)).trans_eq ?_
      simp only [hH2, hH3]
      ring
    refine (Finset.sum_le_sum hsplit).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h := profile_sum_le_tsum (I.filter fun k => ¬ k < 0) (fun k => k.toNat)
        (fun k => K * Λ * H2 k.toNat) (fun j => K * Λ * H2 j) 1
        (fun j => mul_nonneg hKΛ (hH20 j)) (hs2.mul_left _)
        (fun d => Finset.card_le_one.2 fun a ha b hb => by
          simp only [Finset.mem_filter] at ha hb
          omega)
        (fun k _ => le_rfl)
      rwa [Nat.cast_one, one_mul, tsum_mul_left] at h
    · have h := profile_sum_le_tsum (I.filter fun k => ¬ k < 0) (fun k => (k - M).natAbs)
        (fun k => K * Λ * H3 ((k - M).natAbs)) (fun d => K * Λ * H3 d) 2
        (fun d => mul_nonneg hKΛ (hH30 d)) (hs3.mul_left _)
        (fun d => by
          refine (Finset.card_le_card (t := {(M : ℤ) + d, (M : ℤ) - d}) fun a ha => ?_).trans
            Finset.card_le_two
          simp only [Finset.mem_filter] at ha
          rw [Finset.mem_insert, Finset.mem_singleton]
          omega)
        (fun k _ => le_rfl)
      rw [tsum_mul_left, Nat.cast_ofNat] at h
      exact h.trans_eq (by ring)
  calc η * ∑ x : Site L, (colProfile L z u x ^ 2 + colProfile L z u x ^ 4)
      ≤ η * ∑ k ∈ I, Mk k * (Finset.univ.filter fun x => t x ≤ (2 : ℝ) ^ (k + 1)).card :=
        mul_le_mul_of_nonneg_left hsum hz.le
    _ ≤ ∑ k ∈ I,
          Mk k * (K * (2 : ℝ) ^ (k + 1) * (Λ + max (Real.log ((2 : ℝ) ^ (k + 1))) 0)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
    _ ≤ K * Λ * (∑' j, H1 j) + (K * Λ * (∑' j, H2 j) + K * Λ * (2 * (∑' d, H3 d))) := by
        rw [← Finset.sum_filter_add_sum_filter_not I fun k => k < 0]
        exact add_le_add hneg hpos
    _ = C * Λ := by
        rw [hC]
        ring

/-! ### Convolution of two powers of the weight -/

/-- The cyclic distance is the absolute value of the least residue of the difference. -/
private lemma profile_cyclicDist {L : ℕ} [NeZero L] (a b : ZMod L) :
    cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · rw [h, ZMod.val_zero]
    simp
  · rfl

/-- The triangle inequality for the cyclic distance. -/
private lemma profile_triangle {L : ℕ} [NeZero L] (a b c : ZMod L) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  simp only [profile_cyclicDist]
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

/-- The equation `a + a = c` has at most two solutions in `ℤ/L`. -/
private lemma profile_card_double (L : ℕ) [NeZero L] (c : ZMod L) :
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

/-- At most two points of `ℤ/L` are at a given cyclic distance from `a`. -/
private lemma profile_card_dist {L : ℕ} [NeZero L] (a : ZMod L) (d : ℕ) :
    (Finset.univ.filter fun k : ZMod L => cyclicDist a k = d).card ≤ 2 := by
  refine (Finset.card_le_card (t := {a - (d : ZMod L), a + (d : ZMod L)}) fun k hk => ?_).trans
    Finset.card_le_two
  have h := (Finset.mem_filter.1 hk).2
  rw [Finset.mem_insert, Finset.mem_singleton]
  unfold cyclicDist at h
  rcases min_choice (a - k).val (k - a).val with h' | h'
  · left
    have e : ((d : ℕ) : ZMod L) = a - k := by rw [← h, h', ZMod.natCast_zmod_val]
    rw [e]
    ring
  · right
    have e : ((d : ℕ) : ZMod L) = k - a := by rw [← h, h', ZMod.natCast_zmod_val]
    rw [e]
    ring

/-- `Σ_{a ≤ i < b} (i + 1)^{−s} ≤ (b^{1−s} − a^{1−s})/(1 − s)` for `a ≥ 1`, `s ≥ 0`,
`s ≠ 1`. -/
private lemma profile_sum_rpow (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≠ 1) (a b : ℕ) (ha : 1 ≤ a)
    (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (((i + 1 : ℕ)) : ℝ) ^ (-s) ≤
      ((b : ℝ) ^ (1 - s) - (a : ℝ) ^ (1 - s)) / (1 - s) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc (a : ℝ) b) := fun x hx y _ hxy =>
    Real.rpow_le_rpow_of_nonpos (haR.trans_le hx.1) hxy (neg_nonpos.2 hs)
  refine (hanti.sum_le_integral_Ico hab).trans_eq ?_
  have h0 : (0 : ℝ) ∉ Set.uIcc (a : ℝ) b := by
    rw [Set.uIcc_of_le habR]
    exact fun h => absurd h.1 (not_le.2 haR)
  have hne : -s ≠ -1 := fun h => hs1 (by linarith)
  rw [integral_rpow (Or.inr ⟨hne, h0⟩), show -s + 1 = 1 - s by ring]

/-- The one-dimensional convolution of two powers `⟨·⟩^{−17/32}` on `ℤ/L`, uniformly in `L`. -/
private lemma profile_conv_one (L : ℕ) [NeZero L] (a c : ZMod L) :
    ∑ k : ZMod L, (1 + (cyclicDist a k : ℝ)) ^ (-(17 / 32 : ℝ)) *
        (1 + (cyclicDist k c : ℝ)) ^ (-(17 / 32 : ℝ)) ≤
      88 * (1 + (cyclicDist a c : ℝ)) ^ (-(1 / 16 : ℝ)) := by
  set b : ℝ := 17 / 32 with hb
  set D : ℝ := 1 + (cyclicDist a c : ℝ) with hD
  have hD0 : 0 < D := by positivity
  set h : ℕ → ℝ := fun d => (1 + (d : ℝ)) ^ (-b) * (max (1 + (d : ℝ)) (D / 2)) ^ (-b) with hh
  have hb0 : 0 ≤ b := by norm_num [hb]
  have hmax0 : ∀ d : ℕ, 0 < max (1 + (d : ℝ)) (D / 2) := fun d =>
    lt_max_of_lt_left (by positivity)
  have h0 : ∀ d, 0 ≤ h d := fun d =>
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hmax0 d).le _)
  have hpart : ∀ n : ℕ, ∑ d ∈ Finset.range n, h d ≤ 21 * D ^ (-(1 / 16 : ℝ)) := by
    intro n
    set N : ℕ := cyclicDist a c + 1 with hN
    have hND : (N : ℝ) = D := by
      rw [hN, hD, Nat.cast_add_one, add_comm]
    have hN1 : 1 ≤ N := by omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (le_max_left n N)) fun d _ _ => h0 d).trans ?_
    rw [← Finset.sum_range_add_sum_Ico h (le_max_right n N)]
    have hfirst : ∑ d ∈ Finset.range N, h d ≤ 5 * D ^ (-(1 / 16 : ℝ)) := by
      have h1 : ∀ d ∈ Finset.range N, h d ≤ (((d + 1 : ℕ)) : ℝ) ^ (-b) * (D / 2) ^ (-b) := by
        intro d _
        have e : (((d + 1 : ℕ)) : ℝ) = 1 + (d : ℝ) := by rw [Nat.cast_add_one, add_comm]
        rw [e]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_right _ _) (neg_nonpos.2 hb0))
          (Real.rpow_nonneg (by positivity) _)
      have h2 : ∑ d ∈ Finset.range N, (((d + 1 : ℕ)) : ℝ) ^ (-b) ≤ D ^ (1 - b) / (1 - b) := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
        have h3 := profile_sum_rpow b hb0 (by norm_num [hb]) (0 + 1) N le_rfl hN1
        have e1 : (((0 + 1 : ℕ)) : ℝ) = 1 := by norm_num
        rw [e1, Real.one_rpow, hND] at h3
        rw [e1, Real.one_rpow]
        have h4 : (1 : ℝ) ≤ 1 / (1 - b) := by norm_num [hb]
        have h5 : (D ^ (1 - b) - 1) / (1 - b) = D ^ (1 - b) / (1 - b) - 1 / (1 - b) := by ring
        linarith
      have h6 : (D / 2) ^ (-b) ≤ D ^ (-b) * 2 := by
        rw [Real.div_rpow hD0.le zero_le_two, Real.rpow_neg zero_le_two b, div_inv_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hD0.le _)
        have := Real.rpow_le_rpow_of_exponent_le one_le_two (show b ≤ 1 by norm_num [hb])
        rwa [Real.rpow_one] at this
      have h7 : D ^ (1 - b) * D ^ (-b) = D ^ (-(1 / 16 : ℝ)) := by
        rw [← Real.rpow_add hD0]
        congr 1
        norm_num [hb]
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.sum_mul]
      have h8 : 0 ≤ D ^ (1 - b) / (1 - b) :=
        div_nonneg (Real.rpow_nonneg hD0.le _) (by norm_num [hb])
      refine (mul_le_mul h2 h6 (Real.rpow_nonneg (by positivity) _) h8).trans ?_
      have e : D ^ (1 - b) / (1 - b) * (D ^ (-b) * 2) =
          2 / (1 - b) * (D ^ (1 - b) * D ^ (-b)) := by ring
      rw [e, h7]
      exact mul_le_mul_of_nonneg_right (by norm_num [hb]) (Real.rpow_nonneg hD0.le _)
    have hsecond : ∑ d ∈ Finset.Ico N (max n N), h d ≤ 16 * D ^ (-(1 / 16 : ℝ)) := by
      have h1 : ∀ d ∈ Finset.Ico N (max n N), h d ≤ (((d + 1 : ℕ)) : ℝ) ^ (-(2 * b)) := by
        intro d _
        have e : (((d + 1 : ℕ)) : ℝ) = 1 + (d : ℝ) := by rw [Nat.cast_add_one, add_comm]
        have e2 : -(2 * b) = -b + -b := by ring
        rw [e, e2, Real.rpow_add (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_left _ _) (neg_nonpos.2 hb0))
          (Real.rpow_nonneg (by positivity) _)
      refine (Finset.sum_le_sum h1).trans ?_
      refine (profile_sum_rpow (2 * b) (mul_nonneg zero_le_two hb0) (by norm_num [hb]) N
        (max n N) hN1 (le_max_right _ _)).trans ?_
      have e1 : 1 - 2 * b = -(1 / 16 : ℝ) := by norm_num [hb]
      rw [e1, hND]
      have h2 : 0 ≤ (((max n N : ℕ)) : ℝ) ^ (-(1 / 16 : ℝ)) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      rw [div_neg, div_div_eq_mul_div, div_one]
      linarith
    refine (add_le_add hfirst hsecond).trans_eq ?_
    ring
  have hs : Summable h := summable_of_sum_range_le h0 hpart
  have ht : ∑' d, h d ≤ 21 * D ^ (-(1 / 16 : ℝ)) := Real.tsum_le_of_sum_range_le h0 hpart
  have hpt : ∀ k : ZMod L, (1 + (cyclicDist a k : ℝ)) ^ (-b) *
      (1 + (cyclicDist k c : ℝ)) ^ (-b) ≤ h (cyclicDist a k) + h (cyclicDist c k) := by
    intro k
    have hcomm : cyclicDist c k = cyclicDist k c := min_comm _ _
    rw [hcomm]
    have htri := profile_triangle a k c
    set d1 : ℕ := cyclicDist a k with hd1
    set d2 : ℕ := cyclicDist k c with hd2
    have htriR : D ≤ 1 + (d1 : ℝ) + d2 := by
      have : (cyclicDist a c : ℝ) ≤ (d1 : ℝ) + d2 := by exact_mod_cast htri
      rw [hD]
      linarith
    have key : ∀ e f : ℕ, e ≤ f → D ≤ 1 + (e : ℝ) + f →
        (1 + (f : ℝ)) ^ (-b) ≤ (max (1 + (e : ℝ)) (D / 2)) ^ (-b) := by
      intro e f hef hD'
      have hefR : (e : ℝ) ≤ f := by exact_mod_cast hef
      refine Real.rpow_le_rpow_of_nonpos (hmax0 e) (max_le (by linarith) ?_) (neg_nonpos.2 hb0)
      have := Nat.cast_nonneg (α := ℝ) f
      linarith
    rcases le_total d1 d2 with hle | hle
    · refine le_trans ?_ (le_add_of_nonneg_right (h0 d2))
      exact mul_le_mul_of_nonneg_left (key d1 d2 hle htriR) (Real.rpow_nonneg (by positivity) _)
    · refine le_trans ?_ (le_add_of_nonneg_left (h0 d1))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (key d2 d1 hle (by linarith))
        (Real.rpow_nonneg (by positivity) _)
  have hsumd : ∀ e : ZMod L, ∑ k : ZMod L, h (cyclicDist e k) ≤ 2 * ∑' d, h d := fun e => by
    have := profile_sum_le_tsum Finset.univ (fun k => cyclicDist e k)
      (fun k => h (cyclicDist e k)) h 2 h0 hs (profile_card_dist e) (fun k _ => le_rfl)
    rwa [Nat.cast_ofNat] at this
  have hfin : ∑ k : ZMod L, (1 + (cyclicDist a k : ℝ)) ^ (-b) *
      (1 + (cyclicDist k c : ℝ)) ^ (-b) ≤ 2 * (∑' d, h d) + 2 * (∑' d, h d) := by
    refine (Finset.sum_le_sum fun k _ => hpt k).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (hsumd a) (hsumd c)
  have hD1 : 0 ≤ D ^ (-(1 / 16 : ℝ)) := Real.rpow_nonneg hD0.le _
  linarith

/-- A sum over sites of a product of a function of `j = y₁ + y₂` and one of `n = y₁ − y₂` is at
most twice the product of the two sums over `ℤ/L`. -/
private lemma profile_sum_sites (L : ℕ) [NeZero L] (f g : ZMod L → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hg : ∀ n, 0 ≤ g n) :
    ∑ y : Site L, f (y.1 + y.2) * g (y.1 - y.2) ≤ 2 * ((∑ j, f j) * ∑ n, g n) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum, Finset.univ_product_univ,
    ← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Site L)))
      (t := Finset.univ) (g := fun y => (y.1 + y.2, y.1 - y.2)) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun p _ => ?_
  have hcard : (Finset.univ.filter fun y : Site L => (y.1 + y.2, y.1 - y.2) = p).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst (t := Finset.univ.filter
      fun a : ZMod L => a + a = p.1 + p.2) (fun y hy => ?_) (fun x hx y hy h => ?_))
      (profile_card_double L _)
    · have h := (Finset.mem_filter.1 hy).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [← h]
      ring
    · have hx' := (Finset.mem_filter.1 hx).2
      have hy' := (Finset.mem_filter.1 hy).2
      have h1 := congrArg Prod.fst (hx'.trans hy'.symm)
      simp only at h1
      exact Prod.ext h (by linear_combination h1 - h)
  have hsum : ∑ y ∈ Finset.univ.filter (fun y : Site L => (y.1 + y.2, y.1 - y.2) = p),
      f (y.1 + y.2) * g (y.1 - y.2) =
      (Finset.univ.filter fun y : Site L => (y.1 + y.2, y.1 - y.2) = p).card *
        (f p.1 * g p.2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← (Finset.mem_filter.1 hy).2]
  rw [hsum]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (hf _) (hg _))

/-- `Σ_y (w_xy w_yu)^{−17/32} ≤ C w_xu^{−1/16}` for the weight `w = ⟨j⟩⟨n⟩`, uniformly in
`L`. -/
private lemma profile_conv (L : ℕ) [NeZero L] (x u : Site L) :
    ∑ y : Site L, crossWeight L x y ^ (-(17 / 32 : ℝ)) * crossWeight L y u ^ (-(17 / 32 : ℝ)) ≤
      15488 * crossWeight L x u ^ (-(1 / 16 : ℝ)) := by
  set f : ZMod L → ℝ := fun j => (1 + (cyclicDist (x.1 + x.2) j : ℝ)) ^ (-(17 / 32 : ℝ)) *
    (1 + (cyclicDist j (u.1 + u.2) : ℝ)) ^ (-(17 / 32 : ℝ)) with hf
  set g : ZMod L → ℝ := fun n => (1 + (cyclicDist (x.1 - x.2) n : ℝ)) ^ (-(17 / 32 : ℝ)) *
    (1 + (cyclicDist n (u.1 - u.2) : ℝ)) ^ (-(17 / 32 : ℝ)) with hg
  have hf0 : ∀ j, 0 ≤ f j := fun j =>
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  have hg0 : ∀ n, 0 ≤ g n := fun n =>
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  have h0 : ∀ d : ℕ, (0 : ℝ) ≤ 1 + (d : ℝ) := fun d => by positivity
  have he : ∀ y : Site L,
      crossWeight L x y ^ (-(17 / 32 : ℝ)) * crossWeight L y u ^ (-(17 / 32 : ℝ)) =
        f (y.1 + y.2) * g (y.1 - y.2) := fun y => by
    simp only [crossWeight, hf, hg]
    rw [Real.mul_rpow (h0 _) (h0 _), Real.mul_rpow (h0 _) (h0 _)]
    ring
  rw [Finset.sum_congr rfl fun y _ => he y]
  refine (profile_sum_sites L f g hf0 hg0).trans ?_
  have h1 : ∑ j, f j ≤ 88 * (1 + (cyclicDist (x.1 + x.2) (u.1 + u.2) : ℝ)) ^ (-(1 / 16 : ℝ)) :=
    profile_conv_one L _ _
  have h2 : ∑ n, g n ≤ 88 * (1 + (cyclicDist (x.1 - x.2) (u.1 - u.2) : ℝ)) ^ (-(1 / 16 : ℝ)) :=
    profile_conv_one L _ _
  have h3 := mul_le_mul h1 h2 (Finset.sum_nonneg fun n _ => hg0 n)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (h0 _) _))
  refine (mul_le_mul_of_nonneg_left h3 zero_le_two).trans_eq ?_
  rw [crossWeight, Real.mul_rpow (h0 _) (h0 _)]
  ring

/-! ### Clauses (i), (ii), (iv) of Lemma 5 -/

/-- `‖f‖_{n,μ}^n = η Σ_x f(x)^n` for `f ≥ 0`. -/
private lemma profile_muNorm_pow (L : ℕ) [NeZero L] (η : ℝ) (hη : 0 ≤ η) (f : Site L → ℝ)
    (hf : ∀ x, 0 ≤ f x) (n : ℕ) (hn : n ≠ 0) :
    muNorm L η n (fun x => (f x : ℂ)) ^ n = η * ∑ x : Site L, f x ^ n := by
  have h : ∀ x : Site L, ‖(f x : ℂ)‖ ^ (n : ℝ) = f x ^ n := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hf x), Real.rpow_natCast]
  unfold muNorm
  rw [Finset.sum_congr rfl fun x _ => h x, one_div]
  exact Real.rpow_inv_natCast_pow
    (mul_nonneg hη (Finset.sum_nonneg fun x _ => pow_nonneg (hf x) _)) hn

/-- Clauses (i), (ii) and (iv) of Lemma 5 [fr:conv] for every `z` with `0 < η`, `|α| + η ≤ r₀`
and `η²L ≥ 1`, with `Λ = 1 + |log η|` in place of `Y`: `|F_xu| ≤ C·p_u(x)`,
`‖p_u‖²_{2,μ} + ‖p_u‖⁴_{4,μ} ≤ CΛ` and `|F₀p_u²| ≤ C(1 + p_u²)`. -/
theorem colProfile_le : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (z : ℂ), 0 < z.im → |z.re| + z.im ≤ r₀ → 1 ≤ z.im ^ 2 * L →
    ∀ u : Site L,
      let η : ℝ := z.im
      let p : Site L → ℝ := colProfile L z u
      let p2 : Site L → ℂ := fun x => ((p x ^ 2 : ℝ) : ℂ)
      let F₀ : Matrix (Site L) (Site L) ℂ := kernelSq L z
      let Λ : ℝ := 1 + |Real.log η|
      (∀ x : Site L, ‖freeKernel L z x u‖ ≤ C * p x) ∧
      muNorm L η 2 (fun x => (p x : ℂ)) ^ 2 + muNorm L η 4 (fun x => (p x : ℂ)) ^ 4 ≤ C * Λ ∧
      (∀ x : Site L, ‖muApply L η F₀ p2 x‖ ≤ C * (1 + p x ^ 2)) := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hF⟩ := freeKernel_le_kernelProfile
  obtain ⟨r₂, C₂, hr₂, -, hC₂, h2⟩ := profile_sq_sum
  set A : ℝ := 4096 * C₁ with hA
  have hA0 : 0 < A := mul_pos (by norm_num) hC₁
  have hA2 : 0 ≤ A ^ 2 * 15488 := mul_nonneg (sq_nonneg _) (by norm_num)
  refine ⟨min r₁ r₂, A + C₂ + A ^ 2 * 15488, lt_min hr₁ hr₂, by linarith,
    fun L _ z hz hr hL u => ?_⟩
  intro η p p2 F₀ Λ
  have hR1 : 1 ≤ kernelRatio z := by
    rw [kernelRatio, one_le_div hz]
    linarith [abs_nonneg z.re]
  have hR0 : 0 < kernelRatio z := one_pos.trans_le hR1
  have ht : ∀ x y : Site L, 0 < z.im * crossWeight L x y := fun x y =>
    mul_pos hz (mul_pos (by positivity) (by positivity))
  have hF' : ∀ x y : Site L, ‖freeKernel L z x y‖ ≤
      A * convProfile (kernelRatio z) (z.im * crossWeight L x y) := fun x y => by
    refine (hF L z hz (hr.trans (min_le_left _ _)) hL x y).trans ?_
    have h := mul_le_mul_of_nonneg_left (profile_dominates _ _ hR1 (ht x y)) hC₁.le
    refine h.trans_eq ?_
    rw [hA]
    ring
  have hp0 : ∀ x : Site L, 0 ≤ p x := fun x => (profile_pos _ _ hR0 (ht x u)).le
  refine ⟨fun x => ?_, ?_, fun x => ?_⟩
  · exact (hF' x u).trans (mul_le_mul_of_nonneg_right (by linarith) (hp0 x))
  · have e2 : muNorm L η 2 (fun x => (p x : ℂ)) ^ 2 = η * ∑ x : Site L, p x ^ 2 := by
      have := profile_muNorm_pow L η hz.le p hp0 2 two_ne_zero
      rwa [Nat.cast_ofNat] at this
    have e4 : muNorm L η 4 (fun x => (p x : ℂ)) ^ 4 = η * ∑ x : Site L, p x ^ 4 := by
      have := profile_muNorm_pow L η hz.le p hp0 4 four_ne_zero
      rwa [Nat.cast_ofNat] at this
    rw [e2, e4, ← mul_add, ← Finset.sum_add_distrib]
    exact (h2 L z hz (hr.trans (min_le_right _ _)) hL u).trans
      (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg zero_le_one (abs_nonneg _)))
  · have hreal : muApply L η F₀ p2 x =
        ((η * ∑ y : Site L, ‖freeKernel L z x y‖ ^ 2 * p y ^ 2 : ℝ) : ℂ) := by
      simp only [muApply, F₀, kernelSq, p2, Matrix.of_apply]
      push_cast
      rfl
    have hsum0 : 0 ≤ ∑ y : Site L, ‖freeKernel L z x y‖ ^ 2 * p y ^ 2 :=
      Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hz.le hsum0)]
    have hsq : ∀ s y : Site L, convProfile (kernelRatio z) (z.im * crossWeight L s y) ^ 2 ≤
        η ^ (-(17 / 32 : ℝ)) * crossWeight L s y ^ (-(17 / 32 : ℝ)) := fun s y => by
      have h := (convProfile_bounds _ hR0 _ (ht s y) (17 / 64) ⟨by norm_num, by norm_num⟩).2
      refine (pow_le_pow_left₀ (profile_pos _ _ hR0 (ht s y)).le h 2).trans_eq ?_
      rw [← Real.rpow_mul_natCast (ht s y).le,
        show -(17 / 64 : ℝ) * ((2 : ℕ) : ℝ) = -(17 / 32) by norm_num,
        Real.mul_rpow hz.le (pos_of_mul_pos_right (ht s y) hz.le).le]
    have hterm : ∀ y : Site L, ‖freeKernel L z x y‖ ^ 2 * p y ^ 2 ≤
        A ^ 2 * (η ^ (-(17 / 32 : ℝ)) * η ^ (-(17 / 32 : ℝ))) *
          (crossWeight L x y ^ (-(17 / 32 : ℝ)) * crossWeight L y u ^ (-(17 / 32 : ℝ))) := by
      intro y
      have h1 : ‖freeKernel L z x y‖ ^ 2 ≤
          A ^ 2 * (η ^ (-(17 / 32 : ℝ)) * crossWeight L x y ^ (-(17 / 32 : ℝ))) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (hF' x y) 2).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (hsq x y) (sq_nonneg _)
      refine (mul_le_mul h1 (hsq y u) (sq_nonneg _)
        ((sq_nonneg _).trans h1)).trans_eq ?_
      ring
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun y _ => hterm y
    rw [← Finset.mul_sum] at h1
    have hη0 : 0 ≤ A ^ 2 * (η ^ (-(17 / 32 : ℝ)) * η ^ (-(17 / 32 : ℝ))) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hz.le _) (Real.rpow_nonneg hz.le _))
    have h3 := h1.trans (mul_le_mul_of_nonneg_left (profile_conv L x u) hη0)
    have e : η * (η ^ (-(17 / 32 : ℝ)) * η ^ (-(17 / 32 : ℝ))) = η ^ (-(1 / 16 : ℝ)) := by
      rw [← Real.rpow_add hz, ← Real.rpow_one_add' hz.le (by norm_num)]
      congr 1
      norm_num
    set w : ℝ := crossWeight L x u with hw
    have hw0 : 0 < w := pos_of_mul_pos_right (ht x u) hz.le
    have h4 : (η * w) ^ (-(1 / 16 : ℝ)) ≤ 1 + p x ^ 2 := by
      rcases le_or_gt (η * w) 1 with h | h
      · have e2 : p x ^ 2 = (η * w) ^ (-(1 / 16 : ℝ)) := by
          have e3 : p x = (η * w) ^ (-(1 / 32 : ℝ)) := profile_le_one _ _ h
          rw [e3, ← Real.rpow_mul_natCast (ht x u).le]
          congr 1
          norm_num
        rw [e2]
        exact le_add_of_nonneg_left zero_le_one
      · exact (Real.rpow_le_one_of_one_le_of_nonpos h.le (by norm_num)).trans
          (le_add_of_nonneg_right (sq_nonneg _))
    calc η * ∑ y : Site L, ‖freeKernel L z x y‖ ^ 2 * p y ^ 2
        ≤ η * (A ^ 2 * (η ^ (-(17 / 32 : ℝ)) * η ^ (-(17 / 32 : ℝ))) *
            (15488 * w ^ (-(1 / 16 : ℝ)))) := mul_le_mul_of_nonneg_left h3 hz.le
      _ = A ^ 2 * 15488 *
            ((η * (η ^ (-(17 / 32 : ℝ)) * η ^ (-(17 / 32 : ℝ)))) * w ^ (-(1 / 16 : ℝ))) := by
          ring
      _ = A ^ 2 * 15488 * (η * w) ^ (-(1 / 16 : ℝ)) := by
          rw [e, Real.mul_rpow hz.le hw0.le]
      _ ≤ A ^ 2 * 15488 * (1 + p x ^ 2) := mul_le_mul_of_nonneg_left h4 hA2
      _ ≤ (A + C₂ + A ^ 2 * 15488) * (1 + p x ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (add_nonneg zero_le_one (sq_nonneg _))

end Anderson2D.Free
