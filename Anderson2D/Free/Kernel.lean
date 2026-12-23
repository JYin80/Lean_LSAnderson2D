module

public import Anderson2D.Free.KernelPlane
public import Anderson2D.Free.Central

/-!
# Pointwise bound of the free kernel on the torus

The bound (12.3) of Lemma 4 for the free kernel on the torus, from the plane bound by the method
of images, and its form at the free root of Lemma 2 in the energy window.
-/

@[expose] public section

open scoped Real
open Filter Topology MeasureTheory
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Free

/-! ### Cyclic distances and the weight on the torus -/

/-- A cyclic distance is at most the absolute value of any integer representative of the
difference. -/
private lemma kernel_cyclicDist_le {L : ℕ} [NeZero L] (a b : ZMod L) (m : ℤ)
    (h : (m : ZMod L) = a - b) : (cyclicDist a b : ℤ) ≤ |m| := by
  have key : ∀ (c : ZMod L) (n : ℕ), c = (n : ZMod L) → c.val ≤ n := fun c n hc => by
    rw [hc, ZMod.val_natCast]
    exact Nat.mod_le _ _
  have hle : cyclicDist a b ≤ m.natAbs := by
    rcases Int.natAbs_eq m with hm | hm
    · refine (min_le_left _ _).trans (key _ _ ?_)
      rw [← h]
      conv_lhs => rw [hm]
      rw [Int.cast_natCast]
    · refine (min_le_right _ _).trans (key _ _ ?_)
      rw [← neg_sub, ← h]
      conv_lhs => rw [hm]
      rw [Int.cast_neg, neg_neg, Int.cast_natCast]
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hle

/-- `1 ≤ ⟨j(x−u)⟩⟨n(x−u)⟩ ≤ (1 + L)²` on the torus of side `L`. -/
private lemma kernel_crossWeight_bounds (L : ℕ) [NeZero L] (x u : Site L) :
    1 ≤ crossWeight L x u ∧ crossWeight L x u ≤ (1 + (L : ℝ)) ^ 2 := by
  have hd : ∀ a b : ZMod L, (cyclicDist a b : ℝ) ≤ L := fun a b => by
    exact_mod_cast (min_le_left _ _).trans (ZMod.val_lt (a - b)).le
  have h0 : ∀ a b : ZMod L, (0 : ℝ) ≤ cyclicDist a b := fun a b => Nat.cast_nonneg _
  unfold crossWeight
  refine ⟨one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (h0 _ _))
    (le_add_of_nonneg_right (h0 _ _)), ?_⟩
  rw [sq]
  exact mul_le_mul (add_le_add_right (hd _ _) 1) (add_le_add_right (hd _ _) 1)
    (add_nonneg zero_le_one (h0 _ _)) (by positivity)

/-! ### The images other than the nearest one -/

/-- A shift of the representative `|y| ≤ L/2` by `Lk` has absolute value at least `L|k|/2`. -/
private lemma kernel_shift_lower (L : ℕ) (y k : ℤ) (hy : 2 * |y| ≤ (L : ℤ)) :
    (L : ℤ) * |k| ≤ 2 * |y + L * k| := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have h1 : (L : ℤ) ≤ L * |k| :=
    le_mul_of_one_le_right (Int.natCast_nonneg L) (Int.one_le_abs hk)
  have h2 := abs_sub (y + (L : ℤ) * k) y
  rw [add_sub_cancel_left, abs_mul, Nat.abs_cast] at h2
  linarith

/-- The two-sided geometric series `Σ_{n ∈ ℤ} q^{|n|} = (1 + q)/(1 − q)`. -/
private lemma kernel_hasSum_natAbs (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun n : ℤ => q ^ n.natAbs) ((1 + q) / (1 - q)) := by
  have hg := hasSum_geometric_of_lt_one h0 h1
  have hpos : HasSum (fun n : ℕ => q ^ (n : ℤ).natAbs) (1 - q)⁻¹ := by simpa using hg
  have hneg : HasSum (fun n : ℕ => q ^ (-((n : ℤ) + 1)).natAbs) (q * (1 - q)⁻¹) := by
    have e : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
    simp only [e, pow_succ']
    exact hg.mul_left q
  have h := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => q ^ n.natAbs) hpos hneg
  have e : (1 + q) / (1 - q) = (1 - q)⁻¹ + q * (1 - q)⁻¹ := by
    rw [div_eq_mul_inv]
    ring
  rw [e]
  exact h

/-- The images `y + Lk` with `k ≠ 0` of the nearest image `y` contribute at most
`8q/(η(1 − q)²)`, `q = e^{−ηL/32}`, to the sum of the plane kernels over all images. -/
private lemma kernel_norm_le_images (L : ℕ) (z : ℂ) (hz : 0 < z.im) (hz1 : z.im ≤ 1)
    (hL : 0 < L) (y : ℤ × ℤ) (hy1 : 2 * |y.1| ≤ (L : ℤ)) (hy2 : 2 * |y.2| ≤ (L : ℤ)) (a : ℂ)
    (ha : HasSum (fun k : ℤ × ℤ => planeKernel z (y.1 + L * k.1, y.2 + L * k.2)) a) :
    ‖a‖ ≤ ‖planeKernel z y‖ + 8 * Real.exp (-(z.im * L / 32)) /
      (z.im * (1 - Real.exp (-(z.im * L / 32))) ^ 2) := by
  set q : ℝ := Real.exp (-(z.im * L / 32)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]
    have : (0 : ℝ) < L := by exact_mod_cast hL
    have := mul_pos hz this
    linarith
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hS := kernel_hasSum_natAbs q hq0.le hq1
  have hg := hS.mul hS (hS.summable.mul_of_nonneg hS.summable
    (fun _ => pow_nonneg hq0.le _) (fun _ => pow_nonneg hq0.le _))
  have hb := ((hg.sub (hasSum_ite_eq (0 : ℤ × ℤ) (1 : ℝ))).mul_left (2 / z.im)).add
    (hasSum_ite_eq (0 : ℤ × ℤ) ‖planeKernel z y‖)
  refine (ha.norm_le_of_bounded hb fun k => ?_).trans_eq ?_
  · by_cases hk : k = 0
    · subst hk
      simp
    simp only [ite_eq_right hk, sub_zero, add_zero]
    refine (planeKernel_norm_le_exp z hz hz1 _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hpow : ∀ n : ℤ, q ^ n.natAbs = Real.exp (-(z.im * L / 32) * ((|n| : ℤ) : ℝ)) :=
      fun n => by rw [hq, ← Real.exp_natCast_mul, mul_comm, Nat.cast_natAbs]
    rw [hpow, hpow, ← Real.exp_add, Real.exp_le_exp]
    have h1 : (L : ℝ) * ((|k.1| : ℤ) : ℝ) ≤ 2 * ((|y.1 + L * k.1| : ℤ) : ℝ) := by
      exact_mod_cast kernel_shift_lower L y.1 k.1 hy1
    have h2 : (L : ℝ) * ((|k.2| : ℤ) : ℝ) ≤ 2 * ((|y.2 + L * k.2| : ℤ) : ℝ) := by
      exact_mod_cast kernel_shift_lower L y.2 k.2 hy2
    rw [Int.cast_add]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hz.le]
  · field_simp
    ring

/-- Under `η²L ≥ 1` the contribution of the images `k ≠ 0` is `O((1 + L)^{−2})`, uniformly in
`L` and `η`. -/
private lemma kernel_tail_le (L : ℕ) [NeZero L] (η : ℝ) (hη : 0 < η) (hL : 1 ≤ η ^ 2 * L) :
    8 * Real.exp (-(η * L / 32)) / (η * (1 - Real.exp (-(η * L / 32))) ^ 2) *
      (1 + (L : ℝ)) ^ 2 ≤ 32 * 160 ^ 5 / (1 - Real.exp (-(1 / 32))) ^ 2 := by
  set s : ℝ := Real.sqrt L with hs
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hL1
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hs2 : s ^ 2 = L := Real.sq_sqrt (Nat.cast_nonneg _)
  have hηs : 1 ≤ η * s := by
    have h : 1 ≤ (η * s) ^ 2 := by rwa [mul_pow, hs2]
    exact (one_le_sq_iff₀ (by positivity)).1 h
  set q := Real.exp (-(η * L / 32)) with hq
  have hqs : q ≤ Real.exp (-(s / 32)) := by
    rw [hq, Real.exp_le_exp, ← hs2]
    nlinarith [mul_le_mul_of_nonneg_right hηs hs0.le]
  have hq1 : q ≤ Real.exp (-(1 / 32)) := hqs.trans (Real.exp_le_exp.2 (by linarith))
  set δ := 1 - Real.exp (-(1 / 32)) with hδ
  have hδ0 : 0 < δ := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  have hδq : δ ≤ 1 - q := sub_le_sub_left hq1 1
  have h1q : 0 < 1 - q := hδ0.trans_le hδq
  have hηinv : η⁻¹ ≤ s := by
    rw [inv_eq_one_div, div_le_iff₀ hη, mul_comm]
    exact hηs
  have hpow : s ^ 5 * Real.exp (-(s / 32)) ≤ 160 ^ 5 := by
    have h : s / 160 ≤ Real.exp (s / 160) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have h5 := pow_le_pow_left₀ (by positivity) h 5
    have e : ((5 : ℕ) : ℝ) * (s / 160) = s / 32 := by
      push_cast
      ring
    rw [← Real.exp_natCast_mul, e, div_pow, div_le_iff₀ (by positivity)] at h5
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
    exact h5
  have htail : 8 * q / (η * (1 - q) ^ 2) ≤ 8 * Real.exp (-(s / 32)) * s / δ ^ 2 := by
    have e : 8 * q / (η * (1 - q) ^ 2) = 8 * q * η⁻¹ / (1 - q) ^ 2 := by
      field_simp
    rw [e]
    have hq0 : 0 < q := Real.exp_pos _
    gcongr
  have hsq : (1 + (L : ℝ)) ^ 2 ≤ 4 * s ^ 4 := by
    rw [← hs2]
    have h : 1 + s ^ 2 ≤ 2 * s ^ 2 := by nlinarith
    calc (1 + s ^ 2) ^ 2 ≤ (2 * s ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      _ = 4 * s ^ 4 := by ring
  calc _ ≤ 8 * Real.exp (-(s / 32)) * s / δ ^ 2 * (4 * s ^ 4) :=
        mul_le_mul htail hsq (by positivity) (by positivity)
    _ = 32 * (s ^ 5 * Real.exp (-(s / 32))) / δ ^ 2 := by ring
    _ ≤ 32 * 160 ^ 5 / δ ^ 2 := by gcongr

/-- Past `t = 𝓡` the profile of (12.3) [fr:point] is `√𝓡/t ≥ 1/t`. -/
private lemma kernel_inv_le_profile (R T : ℝ) (hR : 1 ≤ R) (hRT : R < T) :
    T⁻¹ ≤ kernelProfile R T := by
  have hT : 1 < T := hR.trans_lt hRT
  have h1 : ¬ R * T ≤ 1 := not_le.2 (hT.trans_le (le_mul_of_one_le_left (by linarith) hR))
  unfold kernelProfile
  rw [ite_eq_right h1, ite_eq_right (not_le.2 hRT), inv_eq_one_div]
  exact div_le_div_of_nonneg_right (Real.one_le_sqrt.2 hR) (by linarith)

/-! ### The pointwise bound on the torus -/

/-- (12.3) [fr:point] of Lemma 4 [fr:kernel] for every `z` with `0 < η`, `|α| + η ≤ r₀` and
`η²L ≥ 1`: `|F_xu| ≤ C·Π(𝓡, ρ_u(x))`. -/
theorem freeKernel_le_kernelProfile : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (z : ℂ), 0 < z.im → |z.re| + z.im ≤ r₀ → 1 ≤ z.im ^ 2 * L →
    ∀ x u : Site L, ‖freeKernel L z x u‖ ≤
      C * kernelProfile (kernelRatio z) (z.im * crossWeight L x u) := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hpl⟩ := planeKernel_point
  set δ : ℝ := 1 - Real.exp (-(1 / 32)) with hδ
  have hδ0 : 0 < δ := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  set K : ℝ := 32 * 160 ^ 5 / δ ^ 2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min r₁ 1, C₁ + K, lt_min hr₁ one_pos, add_pos hC₁ hK0, fun L _ z hz hr hL x u => ?_⟩
  have hr1 : |z.re| + z.im ≤ r₁ := hr.trans (min_le_left _ _)
  have hr2 : |z.re| + z.im ≤ 1 := hr.trans (min_le_right _ _)
  have hz1 : z.im ≤ 1 := by linarith [abs_nonneg z.re]
  set R := kernelRatio z with hR
  have hR1 : 1 ≤ R := by
    rw [hR, kernelRatio, one_le_div hz]
    linarith [abs_nonneg z.re]
  have hRinv : R ≤ z.im⁻¹ := by
    rw [hR, kernelRatio, inv_eq_one_div]
    exact div_le_div_of_nonneg_right hr2 hz.le
  have hcw := kernel_crossWeight_bounds L x u
  set t := z.im * crossWeight L x u with ht
  have ht0 : 0 < t := mul_pos hz (one_pos.trans_le hcw.1)
  -- the nearest image
  set y : ℤ × ℤ := (((x - u).1).valMinAbs, ((x - u).2).valMinAbs) with hy
  have hy1 : 2 * |y.1| ≤ (L : ℤ) := by
    have := ZMod.natAbs_valMinAbs_le (x - u).1
    rw [Int.abs_eq_natAbs]
    simp only [hy]
    omega
  have hy2 : 2 * |y.2| ≤ (L : ℤ) := by
    have := ZMod.natAbs_valMinAbs_le (x - u).2
    rw [Int.abs_eq_natAbs]
    simp only [hy]
    omega
  have hsum : HasSum (fun k : ℤ × ℤ => planeKernel z (y.1 + L * k.1, y.2 + L * k.2))
      (freeKernel L z x u) := by
    have hk : ∀ c : ZMod L, ∃ k : ℤ, c.valMinAbs = (c.val : ℤ) + L * k := fun c => by
      have h : ((c.val : ℤ) : ZMod L) = (c.valMinAbs : ZMod L) := by
        rw [ZMod.coe_valMinAbs, Int.cast_natCast, ZMod.natCast_zmod_val]
      obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
      exact ⟨k, by linarith⟩
    obtain ⟨k₁, hk₁⟩ := hk (x - u).1
    obtain ⟨k₂, hk₂⟩ := hk (x - u).2
    refine ((Equiv.addRight ((k₁, k₂) : ℤ × ℤ)).hasSum_iff.2
      (freeKernel_hasSum_planeKernel L z hz x u)).congr_fun fun k => ?_
    simp only [Function.comp_apply, Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, hy, hk₁, hk₂]
    congr 2 <;> ring
  have hnear : ‖planeKernel z y‖ ≤ C₁ * kernelProfile R t := by
    set A : ℝ := ((1 + |y.1 + y.2| : ℤ) : ℝ) with hA
    set B : ℝ := ((1 + |y.1 - y.2| : ℤ) : ℝ) with hB
    have hA' : 1 + (cyclicDist (x.1 + x.2) (u.1 + u.2) : ℝ) ≤ A := by
      have h : (cyclicDist (x.1 + x.2) (u.1 + u.2) : ℤ) ≤ |y.1 + y.2| := by
        apply kernel_cyclicDist_le
        simp only [hy, Int.cast_add, ZMod.coe_valMinAbs, Prod.fst_sub, Prod.snd_sub]
        ring
      have h' : (cyclicDist (x.1 + x.2) (u.1 + u.2) : ℝ) ≤ ((|y.1 + y.2| : ℤ) : ℝ) := by
        exact_mod_cast h
      rw [hA, Int.cast_add, Int.cast_one]
      linarith
    have hB' : 1 + (cyclicDist (x.1 - x.2) (u.1 - u.2) : ℝ) ≤ B := by
      have h : (cyclicDist (x.1 - x.2) (u.1 - u.2) : ℤ) ≤ |y.1 - y.2| := by
        apply kernel_cyclicDist_le
        simp only [hy, Int.cast_sub, ZMod.coe_valMinAbs, Prod.fst_sub, Prod.snd_sub]
        ring
      have h' : (cyclicDist (x.1 - x.2) (u.1 - u.2) : ℝ) ≤ ((|y.1 - y.2| : ℤ) : ℝ) := by
        exact_mod_cast h
      rw [hB, Int.cast_add, Int.cast_one]
      linarith
    have htp : t ≤ z.im * A * B := by
      rw [ht, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hA' hB' (by positivity) (le_trans (by positivity) hA')) hz.le
    refine (hpl z hz hr1 y).trans (mul_le_mul_of_nonneg_left ?_ hC₁.le)
    exact kernelProfile_antitoneOn R hR1 ht0 (ht0.trans_le htp) htp
  -- the profile is at least `(1 + L)⁻²` on the torus
  have hlow : ((1 + (L : ℝ)) ^ 2)⁻¹ ≤ kernelProfile R t := by
    set T := z.im * (1 + (L : ℝ)) ^ 2 with hT
    have htT : t ≤ T := mul_le_mul_of_nonneg_left hcw.2 hz.le
    have hT0 : 0 < T := ht0.trans_le htT
    have hRT : R < T := by
      refine hRinv.trans_lt ?_
      have h1 : 1 < z.im ^ 2 * (1 + (L : ℝ)) ^ 2 :=
        hL.trans_lt (mul_lt_mul_of_pos_left (by nlinarith [Nat.cast_nonneg (α := ℝ) L])
          (by positivity))
      rw [inv_eq_one_div, div_lt_iff₀ hz, hT]
      linarith
    refine le_trans ?_ (kernelProfile_antitoneOn R hR1 ht0 hT0 htT)
    refine le_trans ?_ (kernel_inv_le_profile R T hR1 hRT)
    exact inv_anti₀ hT0 (mul_le_of_le_one_left (by positivity) hz1)
  have hmain := kernel_norm_le_images L z hz hz1 (Nat.pos_of_ne_zero (NeZero.ne L)) y hy1 hy2
    _ hsum
  have htail := kernel_tail_le L z.im hz hL
  set τ := 8 * Real.exp (-(z.im * L / 32)) / (z.im * (1 - Real.exp (-(z.im * L / 32))) ^ 2)
  have hτ : τ ≤ K * kernelProfile R t := by
    have hL2 : (0 : ℝ) < (1 + L) ^ 2 := by positivity
    have h : τ ≤ K * ((1 + (L : ℝ)) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hL2]
      exact htail
    exact h.trans (mul_le_mul_of_nonneg_left hlow hK0.le)
  rw [add_mul]
  exact hmain.trans (add_le_add hnear hτ)

/-! ### The window of the free root -/

/-- The free root of Lemma 2 [fr:root] in the window `|E| ≤ 𝔪^{−a}`, `L ≥ 𝔪⁴` satisfies
`0 < η`, `|α| + η ≤ r₀`, `η²L ≥ 1` for every `r₀ > 0`, and `1 + |log η| ≤ C_a Y`. -/
theorem freeRoot_window (a : ℝ) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧ ∀ r₀ : ℝ, 0 < r₀ →
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (L : ℕ) [NeZero L], 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-a) → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m →
      let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
      0 < z.im ∧ |z.re| + z.im ≤ r₀ ∧ 1 ≤ z.im ^ 2 * L ∧ 1 + |Real.log z.im| ≤ C * m.im := by
  obtain ⟨a', ha', haa, ha1⟩ : ∃ a' : ℝ, 0 < a' ∧ a' ≤ a ∧ a' ≤ 1 :=
    ⟨min a 1, lt_min ha one_pos, min_le_left _ _, min_le_right _ _⟩
  have hpi : 0 < π := Real.pi_pos
  refine ⟨1 + 4 * π / a', by positivity, fun r₀ hr₀ => ?_⟩
  obtain ⟨𝔪₁, h𝔪₁⟩ := freeRoot_central a ha (1 / 2) (by norm_num)
  have hlim : Tendsto (fun 𝔪 : ℝ => 𝔪 ^ (-a) + 𝔪⁻¹ / 2 +
      3 / (4 * π) * ((Real.log 16 + Real.log 𝔪) / 𝔪)) atTop (𝓝 0) := by
    have h1 := tendsto_rpow_neg_atTop ha
    have h2 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).div_const 2
    have h3 : Tendsto (fun 𝔪 : ℝ => (Real.log 16 + Real.log 𝔪) / 𝔪) atTop (𝓝 0) := by
      have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (Real.log 16)).add
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      rw [mul_zero, add_zero] at h
      refine h.congr fun 𝔪 => ?_
      rw [id, add_div, div_eq_mul_inv (Real.log 16)]
    have h := (h1.add h2).add (h3.const_mul (3 / (4 * π)))
    simpa using h
  have hlog : Tendsto (fun 𝔪 : ℝ => a' * Real.log 𝔪 + Real.log 8) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.const_mul_atTop ha')
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.1 ((eventually_ge_atTop 𝔪₁).and
    ((eventually_ge_atTop (1 : ℝ)).and ((hlog.eventually_ge_atTop (4 * π)).and
      (hlim.eventually (eventually_le_nhds (lt_min hr₀ one_pos))))))
  refine ⟨𝔪₀, fun 𝔪 h𝔪 L _ hL E hE m hm => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h𝔪₀ 𝔪 h𝔪
  intro z
  have hm0 : 0 < 𝔪 := one_pos.trans_le h2
  obtain ⟨-, hY, hre, -⟩ := (h𝔪₁ 𝔪 h1 L hL E hE).2 m hm
  set h := freeHeight E (1 / 𝔪) with hh
  have hsum : |E| + 1 / 𝔪 ≤ 2 * 𝔪 ^ (-a') := by
    have e1 : |E| ≤ 𝔪 ^ (-a') := hE.trans (Real.rpow_le_rpow_of_exponent_le h2 (neg_le_neg haa))
    have e2 : 1 / 𝔪 ≤ 𝔪 ^ (-a') := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le h2 (neg_le_neg ha1)
    linarith
  have hden : 0 < |E| + 1 / 𝔪 := by positivity
  have hlow : a' * Real.log 𝔪 + Real.log 8 ≤ h := by
    have hpw : 0 < 𝔪 ^ (-a') := by positivity
    have e : a' * Real.log 𝔪 + Real.log 8 = Real.log (16 / (2 * 𝔪 ^ (-a'))) := by
      have e16 : Real.log 16 = Real.log 8 + Real.log 2 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) hpw.ne',
        Real.log_rpow hm0, e16]
      ring
    rw [e, hh, freeHeight]
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hden hsum)
  have hup : h ≤ Real.log 16 + Real.log 𝔪 := by
    rw [← Real.log_mul (by norm_num) hm0.ne', hh, freeHeight]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hden]
    have e : 16 * 𝔪 * (1 / 𝔪) = 16 := by field_simp
    nlinarith [mul_nonneg hm0.le (abs_nonneg E)]
  have h4π : 4 * π ≤ h := h3.trans hlow
  rw [abs_le] at hY
  have hY1 : h ≤ 4 * π * m.im := by linarith [hY.1]
  have hY2 : 4 * π * m.im ≤ 3 * h := by linarith [hY.2]
  have hY0 : 1 ≤ m.im := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) (by positivity : 0 < 4 * π)
    linarith
  have hzim : z.im = m.im / 𝔪 := by
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
    ring
  have hγη : 1 / 𝔪 ≤ z.im := by
    rw [hzim]
    exact div_le_div_of_nonneg_right hY0 hm0.le
  have hη0 : 0 < z.im := lt_of_lt_of_le (by positivity) hγη
  have hηle : z.im ≤ 3 / (4 * π) * ((Real.log 16 + Real.log 𝔪) / 𝔪) := by
    rw [hzim]
    have e : m.im ≤ 3 / (4 * π) * (Real.log 16 + Real.log 𝔪) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [hY2, hup]
    have := div_le_div_of_nonneg_right e hm0.le
    rwa [mul_div_assoc] at this
  have hreb : |z.re| ≤ 𝔪 ^ (-a) + 𝔪⁻¹ / 2 := by
    have e : |z.re - E| ≤ 𝔪⁻¹ / 2 := by
      rw [← one_div]
      exact hre
    have := abs_sub_abs_le_abs_sub z.re E
    linarith
  have hsmall : |z.re| + z.im ≤ min r₀ 1 := (add_le_add hreb hηle).trans h4
  have hη1 : z.im ≤ 1 := by
    have := hsmall.trans (min_le_right _ _)
    linarith [abs_nonneg z.re]
  refine ⟨hη0, hsmall.trans (min_le_left _ _), ?_, ?_⟩
  · have e1 : (1 / 𝔪) ^ 2 * 𝔪 ^ 4 = 𝔪 ^ 2 := by field_simp
    calc (1 : ℝ) ≤ 𝔪 ^ 2 := one_le_pow₀ h2
      _ = (1 / 𝔪) ^ 2 * 𝔪 ^ 4 := e1.symm
      _ ≤ z.im ^ 2 * L :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hγη 2) hL (by positivity) (by positivity)
  · have hlogη : |Real.log z.im| ≤ Real.log 𝔪 := by
      rw [abs_of_nonpos (Real.log_nonpos hη0.le hη1), neg_le, ← Real.log_inv, ← one_div]
      exact Real.log_le_log (by positivity) hγη
    have hlm : Real.log 𝔪 ≤ 4 * π / a' * m.im := by
      have h8 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8)
      rw [div_mul_eq_mul_div, le_div_iff₀ ha']
      linarith
    have e : (1 + 4 * π / a') * m.im = m.im + 4 * π / a' * m.im := by ring
    linarith

/-- (12.3) [fr:point] of Lemma 4 [fr:kernel] at the free root of Lemma 2 [fr:root], window
`|E| ≤ 𝔪^{−a}`, `L ≥ 𝔪⁴`; the constant `C` does not depend on `a`. -/
theorem freeKernel_point : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-a) → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m →
      let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
      ∀ x u : Site L, ‖freeKernel L z x u‖ ≤
        C * kernelProfile (kernelRatio z) (z.im * crossWeight L x u) := by
  obtain ⟨r₀, C, hr₀, hC, hM⟩ := freeKernel_le_kernelProfile
  refine ⟨C, hC, fun a ha => ?_⟩
  obtain ⟨_, -, hW⟩ := freeRoot_window a ha
  obtain ⟨𝔪₀, h𝔪₀⟩ := hW r₀ hr₀
  refine ⟨𝔪₀, fun 𝔪 h𝔪 L _ hL E hE m hm => ?_⟩
  intro z x u
  obtain ⟨hη, hr, hL2, -⟩ := h𝔪₀ 𝔪 h𝔪 L hL E hE m hm
  exact hM L z hη hr hL2 x u

end Anderson2D.Free
