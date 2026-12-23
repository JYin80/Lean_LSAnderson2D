module

public import Anderson2D.Free.Gap

/-!
# Lemma 3: the lower bounds and the assembly

For an even side, the multiplier gap `1 − Re P̂₀` is at least `c log(1 + v²)/Y` for
`v ≤ 𝔪^{0.0001}` and at least `c` above; with the uniform gaps and the upper bound this is
Lemma 3.
-/

@[expose] public section

open scoped Real
open Filter Topology

noncomputable section

namespace Anderson2D.Free

open Anderson2D.Fourier

/-! ### The Parseval form of `a₀` -/

/-- `Im (d − z)⁻¹ = Im z · |(d − z)⁻¹|²` for real `d`. -/
private lemma gl_inv_im (d : ℝ) (z : ℂ) :
    (((d : ℂ) - z)⁻¹).im = z.im * Complex.normSq (((d : ℂ) - z)⁻¹) := by
  rw [Complex.normSq_inv, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg,
    div_eq_mul_inv]

/-- At a root of the free equation `γ⟨|(e − z)⁻¹|²⟩_L = 1`, `z = E + γm`. -/
private lemma gl_normalization {L : ℕ} [NeZero L] {E γ : ℝ} (hγ : 0 < γ) {m : ℂ}
    (h : FreeRoot L E γ m) :
    γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      Complex.normSq (((dispersion L k : ℂ) - ((E : ℂ) + γ * m))⁻¹)) = 1 := by
  obtain ⟨hη, hm⟩ := h
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hmpos : 0 < m.im := pos_of_mul_pos_right (hzim ▸ hη) hγ.le
  have hsum : freeGreenAvg L ((E : ℂ) + γ * m) = ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
      ∑ k : Site L, ((dispersion L k : ℂ) - ((E : ℂ) + γ * m))⁻¹ := by
    have hc : ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = ((L : ℂ) ^ 2)⁻¹ := by simp
    rw [hc]; rfl
  have h2 := congrArg Complex.im (hm.trans hsum)
  rw [Complex.im_ofReal_mul, Complex.im_sum,
    Finset.sum_congr rfl fun k _ => gl_inv_im (dispersion L k) ((E : ℂ) + γ * m),
    ← Finset.mul_sum, mul_left_comm, hzim] at h2
  refine mul_left_cancel₀ hmpos.ne' ?_
  linear_combination (-1 : ℝ) * h2

/-- `Re P̂₀(ξ) = γ⟨Re (r \bar{r(· + ξ)})⟩_L` with `r = (e − z)⁻¹`. -/
private lemma gl_freePhat_re (L : ℕ) [NeZero L] (γ : ℝ) (z : ℂ) (ξ : Site L) :
    (freePhat L γ z ξ).re = γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      (((dispersion L k : ℂ) - z)⁻¹ *
        (starRingEnd ℂ) (((dispersion L (k + ξ) : ℂ) - z)⁻¹)).re) := by
  have h : freePhat L γ z ξ = (γ : ℂ) * ((((((L : ℝ) ^ 2)⁻¹ : ℝ)) : ℂ) * ∑ k : Site L,
      ((dispersion L k : ℂ) - z)⁻¹ *
        (starRingEnd ℂ) (((dispersion L (k + ξ) : ℂ) - z)⁻¹)) := by
    have hc : ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = ((L : ℂ) ^ 2)⁻¹ := by simp
    rw [hc]
    simp only [starRingEnd_apply]
    rw [← sum_freeKernel_normSq_phase, freePhat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_mul, mul_assoc]
  rw [h, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]

/-- Parseval: `1 − γ⟨Re (r \bar{r(· + ξ)})⟩_L = (γ/2)⟨|r(· + ξ) − r|²⟩_L` when
`γ⟨|r|²⟩_L = 1`, as in the proof of Lemma 3 [fr:gap]. -/
private lemma gl_parseval {L : ℕ} [NeZero L] (r : Site L → ℂ) {γ : ℝ}
    (hr : γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq (r k)) = 1) (ξ : Site L) :
    1 - γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k, (r k * (starRingEnd ℂ) (r (k + ξ))).re) =
        γ / 2 * (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq (r (k + ξ) - r k)) := by
  have hshift : ∑ k, Complex.normSq (r (k + ξ)) = ∑ k, Complex.normSq (r k) :=
    Fintype.sum_equiv (Equiv.addRight ξ) _ _ fun k => by rw [Equiv.coe_addRight]
  have h1 : ∑ k, Complex.normSq (r (k + ξ) - r k) = 2 * (∑ k, Complex.normSq (r k)) -
      2 * ∑ k, (r k * (starRingEnd ℂ) (r (k + ξ))).re := by
    have hk : ∀ k, Complex.normSq (r (k + ξ) - r k) = Complex.normSq (r (k + ξ)) +
        Complex.normSq (r k) - 2 * (r k * (starRingEnd ℂ) (r (k + ξ))).re := by
      intro k
      have h : (r (k + ξ) * (starRingEnd ℂ) (r k)).re =
          (r k * (starRingEnd ℂ) (r (k + ξ))).re := by
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [Complex.normSq_sub, h]
    simp only [hk, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hshift]
    ring
  rw [h1]; linear_combination (-1 : ℝ) * hr

/-! ### The window -/

/-- The bounds of Lemma 2 [fr:root] used here: for large `𝔪`, `1 ≤ Y ≤ log(16𝔪)` and
`|α| ≤ |E| + γ/2`. -/
private lemma gl_scales : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-(0.003 : ℝ)) → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m →
    100 ≤ 𝔪 ∧ 1 ≤ m.im ∧ m.im ≤ Real.log (16 * 𝔪) ∧
      |((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re| ≤ |E| + 1 / 𝔪 / 2 := by
  obtain ⟨𝔪₁, h₁⟩ := freeRoot_central 0.003 (by norm_num) (1 / 2) (by norm_num)
  refine ⟨max (max 𝔪₁ 100) (Real.exp (16 / 0.003)), fun 𝔪 h𝔪 L _ hL E hE m hm => ?_⟩
  have h1 : 𝔪₁ ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h100 : 100 ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have hexp : Real.exp (16 / 0.003) ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have hm0 : 0 < 𝔪 := by linarith
  have hEγ : 0 < |E| + 1 / 𝔪 := by positivity
  have hlog : 16 / 0.003 ≤ Real.log 𝔪 := by
    rw [← Real.log_exp (16 / 0.003)]
    exact Real.log_le_log (Real.exp_pos _) hexp
  have hγpow : 1 / 𝔪 ≤ 𝔪 ^ (-(0.003 : ℝ)) := by
    have : 1 / 𝔪 = 𝔪 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  set h := freeHeight E (1 / 𝔪) with hh
  have h16 : 16 ≤ h := by
    have h2 : 𝔪 ^ (0.003 : ℝ) ≤ 16 / (|E| + 1 / 𝔪) := by
      rw [le_div_iff₀ hEγ]
      have hmul : 𝔪 ^ (0.003 : ℝ) * 𝔪 ^ (-(0.003 : ℝ)) = 1 := by
        rw [← Real.rpow_add hm0, add_neg_cancel, Real.rpow_zero]
      calc 𝔪 ^ (0.003 : ℝ) * (|E| + 1 / 𝔪)
          ≤ 𝔪 ^ (0.003 : ℝ) * (2 * 𝔪 ^ (-(0.003 : ℝ))) := by gcongr; linarith
        _ = 2 := by rw [mul_left_comm, hmul, mul_one]
        _ ≤ 16 := by norm_num
    have h3 := Real.log_le_log (Real.rpow_pos_of_pos hm0 _) h2
    rw [Real.log_rpow hm0] at h3
    have h4 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.003)).mp hlog
    rw [hh, freeHeight]
    linarith
  obtain ⟨-, hY, hα, -⟩ := (h₁ 𝔪 h1 L hL E hE).2 m hm
  rw [← hh] at hY
  have hY' := abs_le.mp hY
  have hpi2 : 2 ≤ π := Real.two_le_pi
  have hpi4 : π ≤ 4 := Real.pi_le_four
  have hYlow : h ≤ 4 * π * m.im := by nlinarith [hY'.1]
  have hY1 : 1 ≤ m.im := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.mp hc) (by positivity : (0 : ℝ) < 4 * π)
    linarith
  have hYh : m.im ≤ h := by
    have := mul_le_mul_of_nonneg_right hpi2 (by linarith : (0 : ℝ) ≤ m.im)
    nlinarith [hY'.2]
  have hre : |((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re| ≤ |E| + 1 / 𝔪 / 2 := by
    have := abs_sub_abs_le_abs_sub ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re E
    linarith
  have h2 : h ≤ Real.log (16 * 𝔪) := by
    rw [hh, freeHeight]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hEγ]
    have : 16 * 𝔪 * (1 / 𝔪) = 16 := by field_simp
    nlinarith [abs_nonneg E]
  exact ⟨h100, hY1, hYh.trans h2, hre⟩

/-- The window in the variable `t = 𝔪^{0.0001}`: for large `𝔪`, `t ≥ 49`, `1 ≤ Y ≤ 20000 log t`,
`η = Y/𝔪`, `32(|α| + 3η)t² ≤ 9`, `tη ≤ 1`, `ηL ≥ 30` and `L ≥ 4π(7 + t)`. -/
private lemma gl_window : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-(0.003 : ℝ)) → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m →
    0 < 𝔪 ∧ 49 ≤ 𝔪 ^ (0.0001 : ℝ) ∧ 1 ≤ m.im ∧
      m.im ≤ 20000 * Real.log (𝔪 ^ (0.0001 : ℝ)) ∧
      ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * m.im ∧
      32 * (|((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re| +
        3 * ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im) * (𝔪 ^ (0.0001 : ℝ)) ^ 2 ≤ 9 ∧
      𝔪 ^ (0.0001 : ℝ) * ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im ≤ 1 ∧
      30 ≤ ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im * L ∧
      4 * π * (7 + 𝔪 ^ (0.0001 : ℝ)) ≤ L := by
  obtain ⟨𝔪₁, h₁⟩ := gl_scales
  refine ⟨max 𝔪₁ ((49 : ℝ) ^ (10000 : ℝ)), fun 𝔪 h𝔪 L _ hL E hE m hm => ?_⟩
  obtain ⟨h100, hY1, hYlog, hre⟩ := h₁ 𝔪 ((le_max_left _ _).trans h𝔪) L hL E hE m hm
  have hm0 : 0 < 𝔪 := lt_of_lt_of_le (by norm_num) h100
  have ht49' : 49 ≤ 𝔪 ^ (0.0001 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num) ((le_max_right _ _).trans h𝔪)
      (by norm_num : (0 : ℝ) ≤ 0.0001)
    rwa [← Real.rpow_mul (by norm_num), show (10000 : ℝ) * 0.0001 = 1 by norm_num,
      Real.rpow_one] at h
  clear h𝔪 h₁
  have hzim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * m.im := by simp
  obtain ⟨t, ht⟩ : ∃ t, t = 𝔪 ^ (0.0001 : ℝ) := ⟨_, rfl⟩
  rw [← ht, hzim]
  rw [← ht] at ht49'
  have hpow : ∀ n : ℕ, t ^ n = 𝔪 ^ ((0.0001 : ℝ) * n) := fun n => by
    rw [ht, ← Real.rpow_mul_natCast hm0.le]
  have ht49 : 49 ≤ t := ht49'
  have h𝔪t : 𝔪 = t ^ 10000 := by
    rw [hpow, show (0.0001 : ℝ) * ((10000 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hE30 : 𝔪 ^ (-(0.003 : ℝ)) = (t ^ 30)⁻¹ := by
    rw [hpow, Real.rpow_neg hm0.le, show (0.0001 : ℝ) * ((30 : ℕ) : ℝ) = 0.003 by norm_num]
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hlog𝔪 : Real.log 𝔪 = 10000 * Real.log t := by
    rw [h𝔪t, Real.log_pow]; norm_num
  have hlogt' : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
  have hlog16 : Real.log 16 ≤ Real.log t := Real.log_le_log (by norm_num) (by linarith)
  have hlogt0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hY : m.im ≤ 20000 * Real.log t := by
    rw [Real.log_mul (by norm_num) hm0.ne', hlog𝔪] at hYlog; linarith
  set Y := m.im with hYdef
  have hY20 : Y ≤ 20000 * t := by linarith
  -- `𝔪 ≥ 20000 t³¹`
  have hbig31 : 20000 * t ^ 31 ≤ 𝔪 := by
    rw [h𝔪t]
    have h1 : t ^ 36 ≤ t ^ 10000 := pow_le_pow_right₀ ht1 (by norm_num)
    have h2 : (49 : ℝ) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) ht49 5
    have e : t ^ 36 = t ^ 31 * t ^ 5 := by ring
    have h3 : 0 ≤ t ^ 31 := by positivity
    nlinarith
  have ht30 : 0 < t ^ 30 := by positivity
  have hη : 1 / 𝔪 * Y ≤ (t ^ 30)⁻¹ := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm0, inv_mul_eq_div, le_div_iff₀ ht30]
    have e : t ^ 31 = t * t ^ 30 := by ring
    nlinarith
  have hγ : 1 / 𝔪 / 2 ≤ (t ^ 30)⁻¹ := by
    rw [div_div, one_div, inv_le_inv₀ (by positivity) ht30]
    have h1 : t ^ 30 ≤ t ^ 31 := pow_le_pow_right₀ ht1 (by norm_num)
    nlinarith
  have hE' : |E| ≤ (t ^ 30)⁻¹ := hE30 ▸ hE
  have ht28 : 160 * t ^ 2 ≤ 9 * t ^ 30 := by
    have h1 : t ^ 3 ≤ t ^ 30 := pow_le_pow_right₀ ht1 (by norm_num)
    have e : t ^ 3 = t ^ 2 * t := by ring
    nlinarith [sq_nonneg t]
  refine ⟨hm0, ht49, hY1, hY, rfl, ?_, ?_, ?_, ?_⟩
  · have hsum : |((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re| + 3 * (1 / 𝔪 * Y) ≤ 5 * (t ^ 30)⁻¹ := by
      linarith
    calc 32 * (|((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re| + 3 * (1 / 𝔪 * Y)) * t ^ 2
        ≤ 32 * (5 * (t ^ 30)⁻¹) * t ^ 2 := by gcongr
      _ = 160 * t ^ 2 / t ^ 30 := by rw [div_eq_mul_inv]; ring
      _ ≤ 9 := by rw [div_le_iff₀ ht30]; exact ht28
  · calc t * (1 / 𝔪 * Y) ≤ t * (t ^ 30)⁻¹ := by gcongr
      _ = t / t ^ 30 := by rw [div_eq_mul_inv]
      _ ≤ 1 := by
          rw [div_le_one ht30]
          exact (pow_one t).symm.le.trans (pow_le_pow_right₀ ht1 (by norm_num))
  · have hL1 : 𝔪 ^ 3 * 1 ≤ 1 / 𝔪 * Y * L := by
      have e : 𝔪 ^ 4 = 𝔪 * 𝔪 ^ 3 := by ring
      rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, le_div_iff₀ hm0]
      nlinarith [pow_pos hm0 3]
    have h30 : (100 : ℝ) ^ 3 ≤ 𝔪 ^ 3 := pow_le_pow_left₀ (by norm_num) h100 3
    linarith
  · have h1 : t ^ 2 ≤ 𝔪 := by
      rw [h𝔪t]; exact pow_le_pow_right₀ ht1 (by norm_num)
    have h2 : 𝔪 ≤ 𝔪 ^ 4 := by
      have : 1 ≤ 𝔪 ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    nlinarith [Real.pi_le_four]

/-! ### The shift of a grid frequency -/

/-- The periodic distance to `0` is the absolute value of the representative closest to zero. -/
private lemma gl_cyclicDist_zero {L : ℕ} [NeZero L] (j : ZMod L) :
    cyclicDist j 0 = j.valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, sub_zero, zero_sub, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- `|ξ|²` is the squared length of the principal representative of `ξ`. -/
private lemma gl_freqNorm_sq (L : ℕ) [NeZero L] (ξ : Site L) :
    freqNorm L ξ ^ 2 = (2 * π * (ξ.1.valMinAbs : ℝ) / L) ^ 2 +
      (2 * π * (ξ.2.valMinAbs : ℝ) / L) ^ 2 := by
  have hsq : ∀ j : ZMod L, (cyclicDist j 0 : ℝ) ^ 2 = (j.valMinAbs : ℝ) ^ 2 := fun j => by
    rw [gl_cyclicDist_zero, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [freqNorm, mul_pow, Real.sq_sqrt (by positivity), hsq, hsq]
  ring

/-- A shift of the frequency index by `ξ` moves the grid point by the principal representative
of `ξ`, up to periods. -/
private lemma gl_dispersion_add (L : ℕ) [NeZero L] (k ξ : Site L) :
    dispersion L (k + ξ) = symbol (freq L k.1 + 2 * π * (ξ.1.valMinAbs : ℝ) / L,
      freq L k.2 + 2 * π * (ξ.2.valMinAbs : ℝ) / L) := by
  have h : ∀ j s : ZMod L, Real.cos (freq L (j + s)) =
      Real.cos (freq L j + 2 * π * (s.valMinAbs : ℝ) / L) := by
    intro j s
    have hdvd : (L : ℤ) ∣ ((j + s).val : ℤ) - ((j.val : ℤ) + s.valMinAbs) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [ZMod.natCast_zmod_val, sub_self]
    obtain ⟨n, hn⟩ := hdvd
    have hn' : ((j + s).val : ℝ) = (j.val : ℝ) + (s.valMinAbs : ℝ) + (L : ℝ) * (n : ℝ) := by
      have := congrArg (fun t : ℤ => (t : ℝ)) hn
      push_cast at this
      linarith
    have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    have hf : freq L (j + s) =
        (freq L j + 2 * π * (s.valMinAbs : ℝ) / L) + (n : ℝ) * (2 * π) := by
      unfold freq
      rw [hn']
      field_simp
    rw [hf, Real.cos_add_int_mul_two_pi]
  simp only [dispersion, symbol, Prod.fst_add, Prod.snd_add, h]

/-- The angle `2π v/L` of the principal representative `v` lies in `[−π, π]`. -/
private lemma gl_tau_abs {L : ℕ} [NeZero L] (j : ZMod L) :
    |2 * π * (j.valMinAbs : ℝ) / L| ≤ π := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hvL : |(j.valMinAbs : ℝ)| ≤ (L : ℝ) / 2 := by
    have h1 : j.valMinAbs.natAbs ≤ L / 2 := ZMod.natAbs_valMinAbs_le j
    have h2 : ((j.valMinAbs.natAbs : ℕ) : ℝ) ≤ (L : ℝ) / 2 :=
      (Nat.cast_le.mpr h1).trans Nat.cast_div_le
    rwa [Nat.cast_natAbs, Int.cast_abs] at h2
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos hL,
    div_le_iff₀ hL]
  have := mul_le_mul_of_nonneg_left hvL (by positivity : (0 : ℝ) ≤ 2 * π)
  linarith

/-- The grid angle of `−j` is minus that of `j`, up to periods. -/
private lemma gl_cos_freq_neg (L : ℕ) [NeZero L] (j : ZMod L) (t : ℝ) :
    Real.cos (freq L (-j) + t) = Real.cos (-freq L j + t) := by
  have hdvd : (L : ℤ) ∣ ((-j).val : ℤ) + (j.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_zmod_val, neg_add_cancel]
  obtain ⟨n, hn⟩ := hdvd
  have hn' : ((-j).val : ℝ) = -(j.val : ℝ) + (L : ℝ) * (n : ℝ) := by
    have := congrArg (fun t : ℤ => (t : ℝ)) hn
    push_cast at this
    linarith
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hf : freq L (-j) + t = (-freq L j + t) + (n : ℝ) * (2 * π) := by
    unfold freq
    rw [hn']
    field_simp
    ring
  rw [hf, Real.cos_add_int_mul_two_pi]

/-- The symbol is even in each grid angle. -/
private lemma gl_cos_freq_neg0 (L : ℕ) [NeZero L] (j : ZMod L) :
    Real.cos (freq L (-j)) = Real.cos (freq L j) := by
  have h := gl_cos_freq_neg L j 0
  rwa [add_zero, add_zero, Real.cos_neg] at h

/-! ### The pointwise bound and the four sign choices -/

/-- `|(d' − z)⁻¹ − (d − z)⁻¹|² ≥ min(1, (d' − d)²/η²)/(60η²)` when `|d − α| ≤ 2η`. -/
private lemma gl_pair (z : ℂ) (hη : 0 < z.im) (d d' : ℝ) (hd : |d - z.re| ≤ 2 * z.im) :
    min 1 ((d' - d) ^ 2 / z.im ^ 2) / (60 * z.im ^ 2) ≤
      Complex.normSq (((d' : ℂ) - z)⁻¹ - ((d : ℂ) - z)⁻¹) := by
  have hne : ∀ x : ℝ, (x : ℂ) - z ≠ 0 := by
    intro x h
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
    exact hη.ne' this
  have hn : ∀ x : ℝ, Complex.normSq ((x : ℂ) - z) = (x - z.re) ^ 2 + z.im ^ 2 := by
    intro x
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    ring
  have e : ((d' : ℂ) - z)⁻¹ - ((d : ℂ) - z)⁻¹ =
      ((d - d' : ℝ) : ℂ) / (((d' : ℂ) - z) * ((d : ℂ) - z)) := by
    rw [inv_sub_inv (hne d') (hne d)]; push_cast; ring
  rw [e, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal, hn, hn]
  set η := z.im with hηdef
  set α := z.re with hαdef
  have hdα : (d - α) ^ 2 ≤ 4 * η ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at this; nlinarith
  have hd'α : (d' - α) ^ 2 ≤ 2 * (d' - d) ^ 2 + 8 * η ^ 2 := by
    nlinarith [sq_nonneg (d' - d - (d - α))]
  have hη2 : 0 < η ^ 2 := by positivity
  have hP1 : 0 < (d' - α) ^ 2 + η ^ 2 := by positivity
  have hP2 : 0 < (d - α) ^ 2 + η ^ 2 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdd : (d - d') * (d - d') = (d' - d) ^ 2 := by ring
  rw [hdd]
  have hP2' : (d - α) ^ 2 + η ^ 2 ≤ 5 * η ^ 2 := by linarith
  rcases le_total ((d' - d) ^ 2) (η ^ 2) with h | h
  · have hm : min 1 ((d' - d) ^ 2 / η ^ 2) = (d' - d) ^ 2 / η ^ 2 :=
      min_eq_right (by rw [div_le_one hη2]; exact h)
    rw [hm]
    have hP1' : (d' - α) ^ 2 + η ^ 2 ≤ 11 * η ^ 2 := by linarith
    have h1 : ((d' - α) ^ 2 + η ^ 2) * ((d - α) ^ 2 + η ^ 2) ≤ 11 * η ^ 2 * (5 * η ^ 2) :=
      mul_le_mul hP1' hP2' hP2.le (by positivity)
    calc (d' - d) ^ 2 / η ^ 2 * (((d' - α) ^ 2 + η ^ 2) * ((d - α) ^ 2 + η ^ 2))
        ≤ (d' - d) ^ 2 / η ^ 2 * (11 * η ^ 2 * (5 * η ^ 2)) := by gcongr
      _ = (d' - d) ^ 2 * (55 * η ^ 2) := by field_simp; ring
      _ ≤ (d' - d) ^ 2 * (60 * η ^ 2) := by gcongr; norm_num
  · have hm : min 1 ((d' - d) ^ 2 / η ^ 2) = 1 :=
      min_eq_left (by rw [le_div_iff₀ hη2]; linarith)
    rw [hm, one_mul]
    have hP1' : (d' - α) ^ 2 + η ^ 2 ≤ 11 * (d' - d) ^ 2 := by linarith
    calc ((d' - α) ^ 2 + η ^ 2) * ((d - α) ^ 2 + η ^ 2)
        ≤ 11 * (d' - d) ^ 2 * (5 * η ^ 2) := mul_le_mul hP1' hP2' hP2.le (by positivity)
      _ ≤ (d' - d) ^ 2 * (60 * η ^ 2) := by nlinarith [sq_nonneg (d' - d)]

/-- `Σᵢ min(1, xᵢ) ≥ min(1, (x₁ + x₂ + x₃ + x₄)/4)` for nonnegative `xᵢ`. -/
private lemma gl_min_four (x₁ x₂ x₃ x₄ : ℝ) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃)
    (h₄ : 0 ≤ x₄) :
    min 1 ((x₁ + x₂ + x₃ + x₄) / 4) ≤ min 1 x₁ + min 1 x₂ + min 1 x₃ + min 1 x₄ := by
  have m : ∀ x : ℝ, 0 ≤ x → 0 ≤ min 1 x := fun x hx => le_min zero_le_one hx
  have m₁ := m x₁ h₁
  have m₂ := m x₂ h₂
  have m₃ := m x₃ h₃
  have m₄ := m x₄ h₄
  have hle : min 1 ((x₁ + x₂ + x₃ + x₄) / 4) ≤ 1 := min_le_left _ _
  by_cases h : x₁ < 1 ∧ x₂ < 1 ∧ x₃ < 1 ∧ x₄ < 1
  · obtain ⟨a, b, c, d⟩ := h
    rw [min_eq_right a.le, min_eq_right b.le, min_eq_right c.le, min_eq_right d.le]
    exact (min_le_right _ _).trans (by linarith)
  · simp only [not_and_or, not_lt] at h
    rcases h with h | h | h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_left h]; linarith
    · rw [min_eq_left h]; linarith
    · rw [min_eq_left h]; linarith

/-- The four sign choices `(±p₁, ±p₂)`: the squared differences `h(p + ξ) − h(p)` sum to
`16(a² + b₁² + b₂²)`, with the constant coefficient `a` and the two sine coefficients. -/
private lemma gl_four_signs (p₁ p₂ τ₁ τ₂ : ℝ) :
    (2 * Real.cos (p₁ + τ₁) + 2 * Real.cos (p₂ + τ₂) - (2 * Real.cos p₁ + 2 * Real.cos p₂)) ^ 2 +
    (2 * Real.cos (-p₁ + τ₁) + 2 * Real.cos (p₂ + τ₂) - (2 * Real.cos p₁ + 2 * Real.cos p₂)) ^ 2 +
    (2 * Real.cos (p₁ + τ₁) + 2 * Real.cos (-p₂ + τ₂) - (2 * Real.cos p₁ + 2 * Real.cos p₂)) ^ 2 +
    (2 * Real.cos (-p₁ + τ₁) + 2 * Real.cos (-p₂ + τ₂) -
      (2 * Real.cos p₁ + 2 * Real.cos p₂)) ^ 2 =
    16 * ((Real.cos p₁ * (Real.cos τ₁ - 1) + Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
      (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2) := by
  simp only [Real.cos_add, Real.cos_neg, Real.sin_neg]
  ring

/-- The four images `(±a, ±b)` of a grid point in the shell `|e − α| ≤ 2η` give
`Σ |r(k + ξ) − r(k)|² ≥ min(1, 4(a² + b₁² + b₂²)/η²)/(60η²)`. -/
private lemma gl_F_point {L : ℕ} [NeZero L] (z : ℂ) (hη : 0 < z.im) (ξ : Site L) (τ₁ τ₂ : ℝ)
    (hτ₁ : τ₁ = 2 * π * (ξ.1.valMinAbs : ℝ) / L) (hτ₂ : τ₂ = 2 * π * (ξ.2.valMinAbs : ℝ) / L)
    (f : Site L → ℝ) (hf : ∀ k, f k = Complex.normSq
      (((dispersion L (k + ξ) : ℂ) - z)⁻¹ - ((dispersion L k : ℂ) - z)⁻¹))
    (a b : ZMod L)
    (hab : |2 * Real.cos (freq L a) + 2 * Real.cos (freq L b) - z.re| ≤ 2 * z.im) :
    min 1 (4 * ((Real.cos (freq L a) * (Real.cos τ₁ - 1) +
        Real.cos (freq L b) * (Real.cos τ₂ - 1)) ^ 2 +
        (Real.sin (freq L a) * Real.sin τ₁) ^ 2 + (Real.sin (freq L b) * Real.sin τ₂) ^ 2) /
        z.im ^ 2) / (60 * z.im ^ 2) ≤
      f (a, b) + f (-a, b) + f (a, -b) + f (-a, -b) := by
  have hd : ∀ k : Site L, dispersion L (k + ξ) =
      2 * Real.cos (freq L k.1 + τ₁) + 2 * Real.cos (freq L k.2 + τ₂) := by
    intro k; rw [gl_dispersion_add, hτ₁, hτ₂]; rfl
  have h0 : ∀ k : Site L, dispersion L k =
      2 * Real.cos (freq L k.1) + 2 * Real.cos (freq L k.2) := fun k => rfl
  have e1 : f (a, b) = Complex.normSq
      (((((2 * Real.cos (freq L a + τ₁) + 2 * Real.cos (freq L b + τ₂) : ℝ)) : ℂ) - z)⁻¹ -
        (((2 * Real.cos (freq L a) + 2 * Real.cos (freq L b) : ℝ) : ℂ) - z)⁻¹) := by
    rw [hf, hd, h0]
  have e2 : f (-a, b) = Complex.normSq
      (((((2 * Real.cos (-freq L a + τ₁) + 2 * Real.cos (freq L b + τ₂) : ℝ)) : ℂ) - z)⁻¹ -
        (((2 * Real.cos (freq L a) + 2 * Real.cos (freq L b) : ℝ) : ℂ) - z)⁻¹) := by
    rw [hf, hd, h0]; dsimp only; rw [gl_cos_freq_neg, gl_cos_freq_neg0]
  have e3 : f (a, -b) = Complex.normSq
      (((((2 * Real.cos (freq L a + τ₁) + 2 * Real.cos (-freq L b + τ₂) : ℝ)) : ℂ) - z)⁻¹ -
        (((2 * Real.cos (freq L a) + 2 * Real.cos (freq L b) : ℝ) : ℂ) - z)⁻¹) := by
    rw [hf, hd, h0]; dsimp only; rw [gl_cos_freq_neg, gl_cos_freq_neg0]
  have e4 : f (-a, -b) = Complex.normSq
      (((((2 * Real.cos (-freq L a + τ₁) + 2 * Real.cos (-freq L b + τ₂) : ℝ)) : ℂ) - z)⁻¹ -
        (((2 * Real.cos (freq L a) + 2 * Real.cos (freq L b) : ℝ) : ℂ) - z)⁻¹) := by
    rw [hf, hd, h0]; dsimp only
    rw [gl_cos_freq_neg, gl_cos_freq_neg, gl_cos_freq_neg0, gl_cos_freq_neg0]
  rw [e1, e2, e3, e4]
  have i1 := gl_pair z hη _ (2 * Real.cos (freq L a + τ₁) + 2 * Real.cos (freq L b + τ₂)) hab
  have i2 := gl_pair z hη _ (2 * Real.cos (-freq L a + τ₁) + 2 * Real.cos (freq L b + τ₂)) hab
  have i3 := gl_pair z hη _ (2 * Real.cos (freq L a + τ₁) + 2 * Real.cos (-freq L b + τ₂)) hab
  have i4 := gl_pair z hη _
    (2 * Real.cos (-freq L a + τ₁) + 2 * Real.cos (-freq L b + τ₂)) hab
  have hid := gl_four_signs (freq L a) (freq L b) τ₁ τ₂
  have hη2 : 0 < z.im ^ 2 := by positivity
  have hm := gl_min_four _ _ _ _
    (div_nonneg (sq_nonneg (2 * Real.cos (freq L a + τ₁) + 2 * Real.cos (freq L b + τ₂) -
      (2 * Real.cos (freq L a) + 2 * Real.cos (freq L b)))) hη2.le)
    (div_nonneg (sq_nonneg (2 * Real.cos (-freq L a + τ₁) + 2 * Real.cos (freq L b + τ₂) -
      (2 * Real.cos (freq L a) + 2 * Real.cos (freq L b)))) hη2.le)
    (div_nonneg (sq_nonneg (2 * Real.cos (freq L a + τ₁) + 2 * Real.cos (-freq L b + τ₂) -
      (2 * Real.cos (freq L a) + 2 * Real.cos (freq L b)))) hη2.le)
    (div_nonneg (sq_nonneg (2 * Real.cos (-freq L a + τ₁) + 2 * Real.cos (-freq L b + τ₂) -
      (2 * Real.cos (freq L a) + 2 * Real.cos (freq L b)))) hη2.le)
  rw [← add_div, ← add_div, ← add_div, hid] at hm
  have hx : 16 * ((Real.cos (freq L a) * (Real.cos τ₁ - 1) +
      Real.cos (freq L b) * (Real.cos τ₂ - 1)) ^ 2 +
      (Real.sin (freq L a) * Real.sin τ₁) ^ 2 + (Real.sin (freq L b) * Real.sin τ₂) ^ 2) /
      z.im ^ 2 / 4 = 4 * ((Real.cos (freq L a) * (Real.cos τ₁ - 1) +
      Real.cos (freq L b) * (Real.cos τ₂ - 1)) ^ 2 +
      (Real.sin (freq L a) * Real.sin τ₁) ^ 2 + (Real.sin (freq L b) * Real.sin τ₂) ^ 2) /
      z.im ^ 2 := by ring
  rw [hx] at hm
  have h60 : 0 < 60 * z.im ^ 2 := by positivity
  have := div_le_div_of_nonneg_right hm h60.le
  rw [add_div, add_div, add_div] at this
  linarith

/-! ### Counting grid points in a column of the shell -/

/-- `#([⌈a⌉, ⌊b⌋] ∩ ℕ) ≥ b − a − 1` for `a ≥ 0`. -/
private lemma gl_card_Icc (a b : ℝ) (ha : 0 ≤ a) :
    b - a - 1 ≤ ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) := by
  rw [Nat.card_Icc]
  have h1 := Nat.ceil_lt_add_one ha
  have h2 := Nat.lt_floor_add_one b
  rcases le_total ⌈a⌉₊ (⌊b⌋₊ + 1) with h | h
  · rw [Nat.cast_sub h]; push_cast; linarith
  · rw [Nat.sub_eq_zero_of_le h]
    have : ((⌊b⌋₊ + 1 : ℕ) : ℝ) ≤ ⌈a⌉₊ := by exact_mod_cast h
    push_cast at this
    simp only [Nat.cast_zero]
    linarith

set_option maxHeartbeats 1000000 in
-- the arccos interval of one column is closed by many `nlinarith` steps
/-- One column of the shell: for a grid angle `p₁ ∈ (0, 1/2]`, at least `ηL/(40 sin p₁)` grid
angles `p₂` give `A ≤ 2cos p₁ + 2cos p₂ ≤ A + η` and `sin² p₂ ≥ sin² p₁/2`. -/
private lemma gl_column (L : ℕ) (hL0 : 0 < L) (A η ε p₁ : ℝ) (hη : 0 < η) (hp₀ : 0 < p₁)
    (hp₁ : p₁ ≤ 1 / 2) (hA : |A| + η ≤ ε) (hε : 8 * ε ≤ Real.sin p₁ ^ 2)
    (hηL : 30 ≤ η * L) :
    ∃ T : Finset ℕ, η * L / (40 * Real.sin p₁) ≤ T.card ∧ ∀ k ∈ T, k < L ∧
      A ≤ 2 * Real.cos p₁ + 2 * Real.cos (2 * π * k / L) ∧
      2 * Real.cos p₁ + 2 * Real.cos (2 * π * k / L) ≤ A + η ∧
      Real.sin p₁ ^ 2 ≤ 2 * Real.sin (2 * π * k / L) ^ 2 := by
  have hpi : 0 < π := Real.pi_pos
  have hpi4 : π ≤ 4 := Real.pi_le_four
  have hpi2 : 2 ≤ π := Real.two_le_pi
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL0
  have hSpos : 0 < Real.sin p₁ := Real.sin_pos_of_pos_of_lt_pi hp₀ (by linarith)
  have hS1 : Real.sin p₁ ≤ 1 / 2 := (Real.sin_le hp₀.le).trans hp₁
  have hC78 : 7 / 8 ≤ Real.cos p₁ := by
    have := Real.one_sub_sq_div_two_le_cos (x := p₁)
    nlinarith
  have hC1 : Real.cos p₁ ≤ 1 := Real.cos_le_one p₁
  have hSC : Real.sin p₁ ^ 2 + Real.cos p₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq p₁
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cos p₁ := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sin p₁ := ⟨_, rfl⟩
  rw [← hC] at hC78 hC1 hSC ⊢
  rw [← hS] at hSpos hS1 hSC hε ⊢
  have hε0 : 0 ≤ ε := le_trans (by positivity) hA
  have hε1 : ε ≤ 1 / 32 := by nlinarith
  have hAabs := abs_le.mp (show |A| ≤ ε - η by linarith)
  obtain ⟨y, hy⟩ : ∃ y, y = A / 2 - C := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = y + η / 2 := ⟨_, rfl⟩
  have h1C : S ^ 2 / 2 ≤ 1 - C := by nlinarith
  have hy1 : -1 ≤ y := by rw [hy]; linarith [hAabs.1]
  have hy'1 : y' ≤ ε / 2 - C := by rw [hy', hy]; linarith [hAabs.2]
  have hy'0 : y' ≤ 1 := by linarith
  have hyy' : y ≤ y' := by rw [hy']; linarith
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = Real.arccos y' := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = Real.arccos y := ⟨_, rfl⟩
  have hlohi : lo ≤ hi := by rw [hlo, hhi]; exact Real.arccos_le_arccos hyy'
  have hlo0 : 0 ≤ lo := by rw [hlo]; exact Real.arccos_nonneg _
  have hhiπ : hi ≤ π := by rw [hhi]; exact Real.arccos_le_pi _
  have hcoslo : Real.cos lo = y' := by rw [hlo]; exact Real.cos_arccos (by linarith) hy'0
  have hcoshi : Real.cos hi = y := by rw [hhi]; exact Real.cos_arccos hy1 (by linarith)
  have hmem : ∀ x, lo ≤ x → x ≤ hi → y ≤ Real.cos x ∧ Real.cos x ≤ y' := by
    intro x h1 h2
    exact ⟨hcoshi ▸ Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hhiπ h2,
      hcoslo ▸ Real.cos_le_cos_of_nonneg_of_le_pi hlo0 (by linarith) h1⟩
  have hlen : η ≤ 3 * S * (hi - lo) := by
    obtain ⟨mid, hmid⟩ : ∃ mid, mid = (lo + hi) / 2 := ⟨_, rfl⟩
    have hdiff : η / 2 = 2 * Real.sin mid * Real.sin ((hi - lo) / 2) := by
      have h := Real.cos_sub_cos lo hi
      rw [hcoslo, hcoshi, ← hmid] at h
      have e : (lo - hi) / 2 = -((hi - lo) / 2) := by ring
      rw [e, Real.sin_neg] at h
      have e2 : y' - y = η / 2 := by rw [hy']; ring
      linarith
    have hsm0 : 0 ≤ Real.sin mid :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by rw [hmid]; linarith) (by rw [hmid]; linarith)
    have hsl : Real.sin ((hi - lo) / 2) ≤ (hi - lo) / 2 := Real.sin_le (by linarith)
    have h1 : η / 2 ≤ Real.sin mid * (hi - lo) := by
      have := mul_le_mul_of_nonneg_left hsl (by linarith : (0 : ℝ) ≤ 2 * Real.sin mid)
      linarith
    have hcm := hmem mid (by rw [hmid]; linarith) (by rw [hmid]; linarith)
    have hsm2 : Real.sin mid ^ 2 ≤ 2 * S ^ 2 := by
      have h2 := Real.sin_sq_add_cos_sq mid
      have h3 : C - ε / 2 ≤ -Real.cos mid := by linarith [hcm.2]
      have h4 : (C - ε / 2) ^ 2 ≤ Real.cos mid ^ 2 := by
        have := pow_le_pow_left₀ (by linarith) h3 2
        rwa [neg_sq] at this
      nlinarith [mul_le_mul_of_nonneg_right hC1 hε0]
    have h3 : (η / 2) ^ 2 ≤ (Real.sin mid * (hi - lo)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    have h4 : η ^ 2 ≤ (3 * S * (hi - lo)) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hsm2 (sq_nonneg (hi - lo)), sq_nonneg (hi - lo),
        sq_nonneg S]
    by_contra hcon
    push Not at hcon
    have h5 : 0 ≤ 3 * S * (hi - lo) := by
      have : 0 ≤ hi - lo := by linarith
      positivity
    nlinarith
  obtain ⟨a, ha⟩ : ∃ a, a = lo * L / (2 * π) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = hi * L / (2 * π) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; have : 0 ≤ hi := by linarith
                         positivity
  refine ⟨Finset.Icc ⌈a⌉₊ ⌊b⌋₊, ?_, ?_⟩
  · have hc := gl_card_Icc a b ha0
    have h1 : η * L / (6 * π * S) ≤ b - a := by
      rw [div_le_iff₀ (by positivity)]
      have e : (b - a) * (6 * π * S) = 3 * S * (hi - lo) * L := by
        rw [ha, hb]; field_simp; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hlen hLpos.le
    have h2 : η * L / (40 * S) + 1 ≤ η * L / (6 * π * S) := by
      have hX : 60 ≤ η * L / S := by
        rw [le_div_iff₀ hSpos]; nlinarith
      have e1 : η * L / (40 * S) = (η * L / S) / 40 := by ring
      have e2 : η * L / (6 * π * S) = (η * L / S) / (6 * π) := by ring
      rw [e1, e2]
      have : (η * L / S) / 24 ≤ (η * L / S) / (6 * π) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      linarith
    linarith
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : a ≤ k := Nat.ceil_le.mp hk.1
    have hk2 : (k : ℝ) ≤ b := (Nat.le_floor_iff hb0).mp hk.2
    have hx1 : lo ≤ 2 * π * k / L := by
      rw [le_div_iff₀ hLpos]
      rw [ha, div_le_iff₀ (by positivity)] at hk1
      linarith
    have hx2 : 2 * π * k / L ≤ hi := by
      rw [div_le_iff₀ hLpos]
      rw [hb, le_div_iff₀ (by positivity)] at hk2
      linarith
    have hkL : k < L := by
      have h1 : π * (2 * k) ≤ π * L := by
        rw [div_le_iff₀ hLpos] at hx2
        have := mul_le_mul_of_nonneg_right hhiπ hLpos.le
        linarith
      have h2 : 2 * (k : ℝ) ≤ L := le_of_mul_le_mul_left h1 hpi
      have h3 : (k : ℝ) < L := by linarith
      exact_mod_cast h3
    obtain ⟨hc1, hc2⟩ := hmem _ hx1 hx2
    have hc1' : A / 2 - C ≤ Real.cos (2 * π * k / L) := hy ▸ hc1
    have hc2' : Real.cos (2 * π * k / L) ≤ A / 2 - C + η / 2 := by
      rw [hy', hy] at hc2; exact hc2
    have g1 : A ≤ 2 * C + 2 * Real.cos (2 * π * k / L) := by
      have := mul_le_mul_of_nonneg_left hc1' (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [this]
    have g2 : 2 * C + 2 * Real.cos (2 * π * k / L) ≤ A + η := by
      have := mul_le_mul_of_nonneg_left hc2' (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [this]
    refine ⟨hkL, g1, g2, ?_⟩
    have h1 := Real.sin_sq_add_cos_sq (2 * π * k / L)
    have hcabs : Real.cos (2 * π * k / L) ^ 2 ≤ (C + ε / 2) ^ 2 :=
      sq_le_sq' (by linarith only [hc1', hAabs.1, hη])
        (by linarith only [hc2, hy'1, hC78])
    have e : (C + ε / 2) ^ 2 = C ^ 2 + C * ε + ε * ε / 4 := by ring
    have h2 := mul_le_mul_of_nonneg_right hC1 hε0
    have h3 := mul_le_mul_of_nonneg_left hε1 hε0
    linarith only [h1, hcabs, e, h2, h3, hSC, hε, hε0]

/-! ### Sums over the grid -/

/-- `Σ_{j₀ ≤ k < j₁} 1/k ≥ log j₁ − log j₀`. -/
private lemma gl_harmonic (j₀ j₁ : ℕ) (h₀ : 1 ≤ j₀) (h : j₀ ≤ j₁) :
    Real.log j₁ - Real.log j₀ ≤ ∑ k ∈ Finset.Ico j₀ j₁, (1 / (k : ℝ)) := by
  induction j₁, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn]
    have hn0 : (0 : ℝ) < n := by
      have : 1 ≤ n := h₀.trans hn
      exact_mod_cast this
    have h1 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log n ≤ 1 / n := by
      push_cast
      rw [← Real.log_div (by positivity) hn0.ne']
      have := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / n by positivity)
      have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
      linarith
    linarith

/-- A sum over natural representatives `< L` is at most the sum over `ZMod L`. -/
private lemma gl_sum_nat {L : ℕ} [NeZero L] (G : ZMod L → ℝ) (hG : ∀ a, 0 ≤ G a)
    (s : Finset ℕ) (hs : ∀ k ∈ s, k < L) : ∑ k ∈ s, G (k : ZMod L) ≤ ∑ a, G a := by
  rw [← Finset.sum_image (f := G) (g := fun k : ℕ => (k : ZMod L))]
  · exact Finset.sum_le_univ_sum_of_nonneg hG
  · intro x hx y hy hxy
    have := congrArg ZMod.val hxy
    simp only at this
    rwa [ZMod.val_natCast_of_lt (hs x hx), ZMod.val_natCast_of_lt (hs y hy)] at this

/-! ### The shell estimate -/

/-- The shell argument of the proof of Lemma 3 [fr:gap] on the grid. Fix the shell
`A ≤ e(p) ≤ A + η` on the side of `α`, so that `|e − α| ≤ 2η` and `|e| ≥ η`. Sum over the
columns `j₀ ≤ k₁ < j₁` with `p₁ = 2πk₁/L ∈ [2πj₀/L, 1/2]`; each column holds `≳ ηL/sin p₁`
grid points, and at each point one of the four sign choices gives the weight `w₀` (hypothesis
`hQ`). Then `γ w₀ (log j₁ − log j₀) ≤ 153600 η a₀`. -/
private lemma gl_core {L : ℕ} [NeZero L] (z : ℂ) (γ : ℝ) (hγ : 0 < γ) (hη : 0 < z.im)
    (hnorm : γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      Complex.normSq (((dispersion L k : ℂ) - z)⁻¹)) = 1)
    (ξ : Site L) (τ₁ τ₂ : ℝ)
    (hτ₁ : τ₁ = 2 * π * (ξ.1.valMinAbs : ℝ) / L) (hτ₂ : τ₂ = 2 * π * (ξ.2.valMinAbs : ℝ) / L)
    (ε : ℝ) (hε : |z.re| + 3 * z.im ≤ ε) (hηL : 30 ≤ z.im * L)
    (j₀ j₁ : ℕ) (hj₀ : 1 ≤ j₀) (hj : j₀ ≤ j₁) (hP : 32 * ε ≤ (2 * π * j₀ / L) ^ 2)
    (hj₁ : 2 * π * j₁ / L ≤ 1 / 2) (w₀ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : w₀ ≤ 1)
    (hQ : ∀ p₁ p₂ : ℝ, 2 * π * j₀ / L ≤ p₁ → p₁ ≤ 1 / 2 →
      Real.sin p₁ ^ 2 ≤ 2 * Real.sin p₂ ^ 2 →
      z.im ≤ |2 * Real.cos p₁ + 2 * Real.cos p₂| → |2 * Real.cos p₁ + 2 * Real.cos p₂| ≤ ε →
      w₀ * z.im ^ 2 ≤ 4 * ((Real.cos p₁ * (Real.cos τ₁ - 1) +
        Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
        (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2)) :
    γ * w₀ * (Real.log j₁ - Real.log j₀) ≤
      153600 * z.im * (1 - (freePhat L γ z ξ).re) := by
  have hpi : 0 < π := Real.pi_pos
  have hpi4 : π ≤ 4 := Real.pi_le_four
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  obtain ⟨f, hf⟩ : ∃ f : Site L → ℝ, ∀ k, f k = Complex.normSq
      (((dispersion L (k + ξ) : ℂ) - z)⁻¹ - ((dispersion L k : ℂ) - z)⁻¹) := ⟨_, fun k => rfl⟩
  have hf0 : ∀ k, 0 ≤ f k := fun k => by rw [hf]; exact Complex.normSq_nonneg _
  have ha₀ : 1 - (freePhat L γ z ξ).re = γ / 2 * (((L : ℝ) ^ 2)⁻¹ * ∑ k, f k) := by
    have hid := gl_parseval (fun k => ((dispersion L k : ℂ) - z)⁻¹) hnorm ξ
    rw [gl_freePhat_re, hid]
    simp only [hf]
  obtain ⟨F, hF⟩ : ∃ F : Site L → ℝ, ∀ k : Site L,
      F k = f (k.1, k.2) + f (-k.1, k.2) + f (k.1, -k.2) + f (-k.1, -k.2) := ⟨_, fun k => rfl⟩
  have hF0 : ∀ k, 0 ≤ F k := fun k => by
    rw [hF]
    exact add_nonneg (add_nonneg (add_nonneg (hf0 _) (hf0 _)) (hf0 _)) (hf0 _)
  have hsym : ∑ k, F k = 4 * ∑ k, f k := by
    have e0 : ∑ k : Site L, f (k.1, k.2) = ∑ k, f k := rfl
    have e1 : ∑ k : Site L, f (-k.1, k.2) = ∑ k, f k :=
      Fintype.sum_equiv ((Equiv.neg (ZMod L)).prodCongr (Equiv.refl _)) _ _ fun k => rfl
    have e2 : ∑ k : Site L, f (k.1, -k.2) = ∑ k, f k :=
      Fintype.sum_equiv ((Equiv.refl (ZMod L)).prodCongr (Equiv.neg _)) _ _ fun k => rfl
    have e3 : ∑ k : Site L, f (-k.1, -k.2) = ∑ k, f k :=
      Fintype.sum_equiv ((Equiv.neg (ZMod L)).prodCongr (Equiv.neg _)) _ _ fun k => rfl
    simp only [hF, Finset.sum_add_distrib, e0, e1, e2, e3]
    ring
  set η := z.im with hηdef
  set α := z.re with hαdef
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = if 0 ≤ α then α + η else α - 2 * η := ⟨_, rfl⟩
  have hAε : |A| + η ≤ ε := by
    rw [hA]
    split_ifs with hα
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ α + η)]
      rw [abs_of_nonneg hα] at hε; linarith
    · push Not at hα
      rw [abs_of_neg (by linarith : α - 2 * η < 0)]
      rw [abs_of_neg hα] at hε; linarith
  have hshell : ∀ e : ℝ, A ≤ e → e ≤ A + η → |e - α| ≤ 2 * η ∧ η ≤ |e| ∧ |e| ≤ ε := by
    intro e h1 h2
    rw [hA] at h1 h2
    split_ifs at h1 h2 with hα
    · have he : 0 ≤ e := by linarith
      rw [abs_of_nonneg hα] at hε
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [abs_of_nonneg he]; linarith
      · rw [abs_of_nonneg he]; linarith
    · push Not at hα
      have he : e < 0 := by linarith
      rw [abs_of_neg hα] at hε
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [abs_of_neg he]; linarith
      · rw [abs_of_neg he]; linarith
  have hPpos : 0 < 2 * π * j₀ / L := by
    have : (1 : ℝ) ≤ j₀ := by exact_mod_cast hj₀
    positivity
  have hcol : ∀ k₁ ∈ Finset.Ico j₀ j₁,
      η * L / (40 * Real.sin (2 * π * k₁ / L)) * (w₀ / (60 * η ^ 2)) ≤
        ∑ b : ZMod L, F ((k₁ : ZMod L), b) := by
    intro k₁ hk₁
    obtain ⟨hk₁a, hk₁b⟩ := Finset.mem_Ico.mp hk₁
    have hp₀ : 2 * π * j₀ / L ≤ 2 * π * k₁ / L := by
      have : (j₀ : ℝ) ≤ k₁ := by exact_mod_cast hk₁a
      gcongr
    have hp₁ : 2 * π * k₁ / L ≤ 1 / 2 := by
      refine le_trans ?_ hj₁
      have : (k₁ : ℝ) ≤ j₁ := by exact_mod_cast hk₁b.le
      gcongr
    have hk₁L : k₁ < L := by
      by_contra hc
      push Not at hc
      have : (L : ℝ) ≤ k₁ := by exact_mod_cast hc
      have h2 : 2 * π * k₁ / L ≥ 2 * π := by
        rw [ge_iff_le, le_div_iff₀ hLpos]; nlinarith
      linarith [Real.two_le_pi]
    have hfreq₁ : freq L (k₁ : ZMod L) = 2 * π * k₁ / L := by
      unfold freq; rw [ZMod.val_natCast_of_lt hk₁L]
    have hp0 : 0 < 2 * π * (k₁ : ℝ) / L := lt_of_lt_of_le hPpos hp₀
    have hsin : 8 * ε ≤ Real.sin (2 * π * k₁ / L) ^ 2 := by
      have h1 := Real.mul_le_sin hp0.le (by linarith [Real.two_le_pi])
      have h2 : (2 * π * k₁ / L) / 2 ≤ 2 / π * (2 * π * k₁ / L) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpi]; nlinarith
      have h3 := pow_le_pow_left₀ (by positivity) (h2.trans h1) 2
      have h4 := pow_le_pow_left₀ hPpos.le hp₀ 2
      nlinarith
    obtain ⟨T, hTcard, hT⟩ := gl_column L (NeZero.pos L) A η ε _ hη hp0 hp₁ hAε hsin hηL
    have hpt : ∀ k₂ ∈ T, w₀ / (60 * η ^ 2) ≤ F ((k₁ : ZMod L), (k₂ : ZMod L)) := by
      intro k₂ hk₂
      obtain ⟨hk₂L, he₁, he₂, hs⟩ := hT k₂ hk₂
      have hfreq₂ : freq L (k₂ : ZMod L) = 2 * π * k₂ / L := by
        unfold freq; rw [ZMod.val_natCast_of_lt hk₂L]
      obtain ⟨hd, he, heε⟩ := hshell _ he₁ he₂
      have h1 := gl_F_point z hη ξ τ₁ τ₂ hτ₁ hτ₂ f hf (k₁ : ZMod L) (k₂ : ZMod L)
        (by rw [hfreq₁, hfreq₂]; exact hd)
      rw [hfreq₁, hfreq₂] at h1
      have h2 := hQ _ _ hp₀ hp₁ hs he heε
      have hη2 : 0 < η ^ 2 := by positivity
      have h3 : w₀ ≤ min 1 (4 * ((Real.cos (2 * π * k₁ / L) * (Real.cos τ₁ - 1) +
          Real.cos (2 * π * k₂ / L) * (Real.cos τ₂ - 1)) ^ 2 +
          (Real.sin (2 * π * k₁ / L) * Real.sin τ₁) ^ 2 +
          (Real.sin (2 * π * k₂ / L) * Real.sin τ₂) ^ 2) / η ^ 2) :=
        le_min hw₁ (by rw [le_div_iff₀ hη2]; exact h2)
      have h4 := div_le_div_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 60 * η ^ 2)
      rw [hF]
      exact h4.trans h1
    have hw60 : 0 ≤ w₀ / (60 * η ^ 2) := by positivity
    calc η * L / (40 * Real.sin (2 * π * k₁ / L)) * (w₀ / (60 * η ^ 2))
        ≤ (T.card : ℝ) * (w₀ / (60 * η ^ 2)) := mul_le_mul_of_nonneg_right hTcard hw60
      _ = ∑ _k₂ ∈ T, w₀ / (60 * η ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k₂ ∈ T, F ((k₁ : ZMod L), (k₂ : ZMod L)) := Finset.sum_le_sum hpt
      _ ≤ ∑ b : ZMod L, F ((k₁ : ZMod L), b) :=
          gl_sum_nat (fun b => F ((k₁ : ZMod L), b)) (fun b => hF0 _) T
            (fun k hk => (hT k hk).1)
  have hrow : ∀ k₁ ∈ Finset.Ico j₀ j₁, (L : ℝ) ^ 2 * w₀ / (19200 * η) * (1 / (k₁ : ℝ)) ≤
      η * L / (40 * Real.sin (2 * π * k₁ / L)) * (w₀ / (60 * η ^ 2)) := by
    intro k₁ hk₁
    obtain ⟨hk₁a, -⟩ := Finset.mem_Ico.mp hk₁
    have hk0 : (0 : ℝ) < k₁ := by
      have : 1 ≤ k₁ := hj₀.trans hk₁a
      exact_mod_cast this
    have hp0 : 0 < 2 * π * (k₁ : ℝ) / L := by positivity
    have hs0 : 0 < Real.sin (2 * π * k₁ / L) := by
      refine Real.sin_pos_of_pos_of_lt_pi hp0 ?_
      have : 2 * π * (k₁ : ℝ) / L ≤ 2 * π * j₁ / L := by
        have : (k₁ : ℝ) ≤ j₁ := by exact_mod_cast (Finset.mem_Ico.mp hk₁).2.le
        gcongr
      linarith [Real.two_le_pi]
    have hs1 : Real.sin (2 * π * k₁ / L) ≤ 8 * k₁ / L := by
      refine (Real.sin_le hp0.le).trans ?_
      rw [div_le_div_iff_of_pos_right hLpos]; nlinarith
    have e : (L : ℝ) ^ 2 * w₀ / (19200 * η) * (1 / (k₁ : ℝ)) =
        η * L / (40 * (8 * k₁ / L)) * (w₀ / (60 * η ^ 2)) := by
      field_simp; ring
    rw [e]
    have hw : 0 ≤ w₀ / (60 * η ^ 2) := by positivity
    refine mul_le_mul_of_nonneg_right ?_ hw
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hH := gl_harmonic j₀ j₁ hj₀ hj
  have hK : 0 ≤ (L : ℝ) ^ 2 * w₀ / (19200 * η) := by positivity
  have htot : (L : ℝ) ^ 2 * w₀ / (19200 * η) * (Real.log j₁ - Real.log j₀) ≤ ∑ k, F k := by
    calc (L : ℝ) ^ 2 * w₀ / (19200 * η) * (Real.log j₁ - Real.log j₀)
        ≤ (L : ℝ) ^ 2 * w₀ / (19200 * η) * ∑ k₁ ∈ Finset.Ico j₀ j₁, (1 / (k₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hH hK
      _ = ∑ k₁ ∈ Finset.Ico j₀ j₁, (L : ℝ) ^ 2 * w₀ / (19200 * η) * (1 / (k₁ : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k₁ ∈ Finset.Ico j₀ j₁, ∑ b : ZMod L, F ((k₁ : ZMod L), b) :=
          Finset.sum_le_sum fun k₁ hk₁ => (hrow k₁ hk₁).trans (hcol k₁ hk₁)
      _ ≤ ∑ a : ZMod L, ∑ b : ZMod L, F (a, b) := by
          refine gl_sum_nat (fun a => ∑ b, F (a, b))
            (fun a => Finset.sum_nonneg fun b _ => hF0 _) _ fun k hk => ?_
          obtain ⟨-, hk2⟩ := Finset.mem_Ico.mp hk
          by_contra hc
          push Not at hc
          have h1 : (L : ℝ) ≤ j₁ := by exact_mod_cast (hc.trans hk2.le)
          have h2 : 2 * π ≤ 2 * π * j₁ / L := by
            rw [le_div_iff₀ hLpos]; nlinarith
          linarith [Real.two_le_pi]
      _ = ∑ k, F k := (Fintype.sum_prod_type _).symm
  rw [ha₀]
  have hsumf : ∑ k, f k = (∑ k, F k) / 4 := by linarith
  rw [hsumf]
  have e : γ * w₀ * (Real.log j₁ - Real.log j₀) = 153600 * η * (γ / 2 * (((L : ℝ) ^ 2)⁻¹ *
      ((L : ℝ) ^ 2 * w₀ / (19200 * η) * (Real.log j₁ - Real.log j₀) / 4))) := by
    field_simp; ring
  rw [e]
  gcongr

/-! ### The weight of the best sign choice -/

/-- `sin² x ≥ x²/4` for `|x| ≤ π/2`. -/
private lemma gl_sin_sq_ge (x : ℝ) (hx : |x| ≤ π / 2) : x ^ 2 / 4 ≤ Real.sin x ^ 2 := by
  have h1 := Real.mul_le_sin (abs_nonneg x) hx
  have h2 : |x| / 2 ≤ 2 / π * |x| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_le_four, abs_nonneg x]
  have h3 : Real.sin |x| ^ 2 = Real.sin x ^ 2 := by
    rcases abs_choice x with h | h <;> rw [h]
    rw [Real.sin_neg, neg_sq]
  have h4 := pow_le_pow_left₀ (by positivity) (h2.trans h1) 2
  rw [h3, div_pow, sq_abs] at h4
  linarith

/-- The sine coefficients: if `|τ₁|, |τ₂| ≤ π/2`, `0 ≤ p₁ ≤ π/2` and `sin² p₁ ≤ 2 sin² p₂`, then
`4(a² + b₁² + b₂²) ≥ p₁²|τ|²/8`. -/
private lemma gl_caseA (p₁ p₂ τ₁ τ₂ : ℝ) (h0 : 0 ≤ p₁) (hp : p₁ ≤ π / 2)
    (hs : Real.sin p₁ ^ 2 ≤ 2 * Real.sin p₂ ^ 2) (hτ₁ : |τ₁| ≤ π / 2) (hτ₂ : |τ₂| ≤ π / 2) :
    p₁ ^ 2 * (τ₁ ^ 2 + τ₂ ^ 2) / 8 ≤ 4 * ((Real.cos p₁ * (Real.cos τ₁ - 1) +
      Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
      (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2) := by
  have hp1 : p₁ ^ 2 / 4 ≤ Real.sin p₁ ^ 2 := gl_sin_sq_ge p₁ (by rwa [abs_of_nonneg h0])
  have ht1 := gl_sin_sq_ge τ₁ hτ₁
  have ht2 := gl_sin_sq_ge τ₂ hτ₂
  have hb : Real.sin p₁ ^ 2 / 2 * (Real.sin τ₁ ^ 2 + Real.sin τ₂ ^ 2) ≤
      (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2 := by
    rw [mul_pow, mul_pow]
    nlinarith [sq_nonneg (Real.sin τ₁), sq_nonneg (Real.sin τ₂), sq_nonneg (Real.sin p₁),
      mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.sin τ₂))]
  have h2 : p₁ ^ 2 / 4 / 2 * (τ₁ ^ 2 / 4 + τ₂ ^ 2 / 4) ≤
      Real.sin p₁ ^ 2 / 2 * (Real.sin τ₁ ^ 2 + Real.sin τ₂ ^ 2) := by
    gcongr
  have h3 := sq_nonneg (Real.cos p₁ * (Real.cos τ₁ - 1) + Real.cos p₂ * (Real.cos τ₂ - 1))
  have e : p₁ ^ 2 * (τ₁ ^ 2 + τ₂ ^ 2) / 8 = 4 * (p₁ ^ 2 / 4 / 2 * (τ₁ ^ 2 / 4 + τ₂ ^ 2 / 4)) := by
    ring
  rw [e]
  linarith

/-- The constant coefficient `a = C(c₁ − 1) + (e/2 − C)(c₂ − 1)` when `c₁ = cos τ₁`,
`c₂ = cos τ₂` are within `δ` of `±1`, not both near `1`: `η² ≤ 4a²`. -/
private lemma gl_caseB_real (C e c₁ c₂ η δ : ℝ) (hC : 7 / 8 ≤ C) (hC1 : C ≤ 1) (hη : 0 < η)
    (hη1 : η ≤ 1) (he₁ : η ≤ |e|) (he₂ : |e| ≤ 1 / 100) (hδ : 0 ≤ δ) (hδη : δ ≤ η / 4)
    (hc₁' : -1 ≤ c₁) (hc₂ : c₂ ≤ 1) (hc₂' : -1 ≤ c₂)
    (h₁ : c₁ ≤ -(1 - δ) ∨ 1 - δ ≤ c₁) (h₂ : c₂ ≤ -(1 - δ) ∨ 1 - δ ≤ c₂)
    (h : c₁ ≤ -(1 - δ) ∨ c₂ ≤ -(1 - δ)) :
    η ^ 2 ≤ 4 * (C * (c₁ - 1) + (e / 2 - C) * (c₂ - 1)) ^ 2 := by
  have heb := abs_le.mp he₂
  have e0 : C * (c₁ - 1) + (e / 2 - C) * (c₂ - 1) = C * (c₁ - c₂) + e / 2 * (c₂ - 1) := by ring
  suffices hs : η / 2 ≤ |C * (c₁ - c₂) + e / 2 * (c₂ - 1)| by
    rw [e0]
    have := pow_le_pow_left₀ (by positivity) hs 2
    rw [sq_abs] at this
    nlinarith
  have hb1 : e * (1 - c₂) ≤ 1 / 100 * 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 100 - e) (by linarith : (0 : ℝ) ≤ 1 - c₂)]
  have hb2 : -(1 / 100 * 2) ≤ e * (1 - c₂) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ e + 1 / 100) (by linarith : (0 : ℝ) ≤ 1 - c₂)]
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · -- both cosines near `−1`
    have hd1 : C * (c₁ - c₂) ≤ δ := by
      have := mul_le_mul_of_nonneg_left (show c₁ - c₂ ≤ δ by linarith) (by linarith : 0 ≤ C)
      nlinarith
    have hd2 : -δ ≤ C * (c₁ - c₂) := by
      have := mul_le_mul_of_nonneg_left (show -δ ≤ c₁ - c₂ by linarith) (by linarith : 0 ≤ C)
      nlinarith
    rcases le_or_gt 0 e with he | he
    · rw [abs_of_nonneg he] at he₁
      have h3 : e / 2 * (c₂ - 1) ≤ e / 2 * (δ - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h4 : e / 2 * (δ - 2) ≤ η / 2 * (δ - 2) :=
        mul_le_mul_of_nonpos_right (by linarith) (by linarith)
      have h5 : η * δ ≤ δ := by nlinarith
      have hneg : C * (c₁ - c₂) + e / 2 * (c₂ - 1) ≤ -(η / 2) := by nlinarith
      rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_neg he] at he₁
      have h3 : e / 2 * (δ - 2) ≤ e / 2 * (c₂ - 1) :=
        mul_le_mul_of_nonpos_left (by linarith) (by linarith)
      have h4 : -η / 2 * (δ - 2) ≤ e / 2 * (δ - 2) :=
        mul_le_mul_of_nonpos_right (by linarith) (by linarith)
      have h5 : η * δ ≤ δ := by nlinarith
      have hpos : η / 2 ≤ C * (c₁ - c₂) + e / 2 * (c₂ - 1) := by nlinarith
      rw [abs_of_pos (by linarith)]
      exact hpos
  · -- `c₁` near `−1`, `c₂` near `1`
    have h3 : C * (c₁ - c₂) ≤ 7 / 8 * (c₁ - c₂) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C - 7 / 8) (by linarith : (0 : ℝ) ≤ c₂ - c₁)]
    have hneg : C * (c₁ - c₂) + e / 2 * (c₂ - 1) ≤ -1 := by nlinarith
    rw [abs_of_neg (by linarith)]
    linarith
  · -- `c₁` near `1`, `c₂` near `−1`
    have h3 : 7 / 8 * (c₁ - c₂) ≤ C * (c₁ - c₂) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C - 7 / 8) (by linarith : (0 : ℝ) ≤ c₁ - c₂)]
    have hpos : 1 ≤ C * (c₁ - c₂) + e / 2 * (c₂ - 1) := by nlinarith
    rw [abs_of_pos (by linarith)]
    linarith
  · exfalso
    rcases h with h | h <;> linarith

set_option maxHeartbeats 1000000 in
-- the two sign regimes are closed by many `nlinarith` steps
/-- The weight `1` of the best sign choice, uniformly in the shift: if `P ≤ p₁ ≤ 1/2`,
`32ε ≤ P²` and `8η² ≤ P²|τ|²`, then `η² ≤ 4(a² + b₁² + b₂²)` on the shell. -/
private lemma gl_hQ_unif (p₁ p₂ τ₁ τ₂ η ε P : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hP : 0 < P)
    (hPp : P ≤ p₁) (hp : p₁ ≤ 1 / 2) (hs : Real.sin p₁ ^ 2 ≤ 2 * Real.sin p₂ ^ 2)
    (he₁ : η ≤ |2 * Real.cos p₁ + 2 * Real.cos p₂|)
    (he₂ : |2 * Real.cos p₁ + 2 * Real.cos p₂| ≤ ε) (hεP : 32 * ε ≤ P ^ 2) (hηε : 3 * η ≤ ε)
    (hτ₁ : |τ₁| ≤ π) (hτ₂ : |τ₂| ≤ π) (hv : 8 * η ^ 2 ≤ P ^ 2 * (τ₁ ^ 2 + τ₂ ^ 2)) :
    1 * η ^ 2 ≤ 4 * ((Real.cos p₁ * (Real.cos τ₁ - 1) + Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
      (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2) := by
  rw [one_mul]
  have hpi2 : 2 ≤ π := Real.two_le_pi
  have hp0 : 0 ≤ p₁ := hP.le.trans hPp
  have hpπ : p₁ ≤ π / 2 := by linarith
  have hsp : p₁ ^ 2 / 4 ≤ Real.sin p₁ ^ 2 := gl_sin_sq_ge p₁ (by rwa [abs_of_nonneg hp0])
  have hPp2 : P ^ 2 ≤ p₁ ^ 2 := pow_le_pow_left₀ hP.le hPp 2
  have hQa := sq_nonneg (Real.cos p₁ * (Real.cos τ₁ - 1) + Real.cos p₂ * (Real.cos τ₂ - 1))
  have hQb : Real.sin p₁ ^ 2 / 2 * (Real.sin τ₁ ^ 2 + Real.sin τ₂ ^ 2) ≤
      (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2 := by
    rw [mul_pow, mul_pow]
    nlinarith [sq_nonneg (Real.sin τ₁), sq_nonneg (Real.sin τ₂), sq_nonneg (Real.sin p₁),
      mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.sin τ₂))]
  have hQb0 : 0 ≤ (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2 := by
    positivity
  by_cases hA : |τ₁| ≤ π / 2 ∧ |τ₂| ≤ π / 2
  · have h1 := gl_caseA p₁ p₂ τ₁ τ₂ hp0 hpπ hs hA.1 hA.2
    have h2 : P ^ 2 * (τ₁ ^ 2 + τ₂ ^ 2) ≤ p₁ ^ 2 * (τ₁ ^ 2 + τ₂ ^ 2) :=
      mul_le_mul_of_nonneg_right hPp2 (by positivity)
    linarith
  · by_cases hB : 2 * η ^ 2 / P ^ 2 ≤ Real.sin τ₁ ^ 2 + Real.sin τ₂ ^ 2
    · have h1 : p₁ ^ 2 / 8 * (2 * η ^ 2 / P ^ 2) ≤
          Real.sin p₁ ^ 2 / 2 * (Real.sin τ₁ ^ 2 + Real.sin τ₂ ^ 2) :=
        mul_le_mul (by linarith) hB (by positivity) (by positivity)
      have h2 : η ^ 2 / 4 ≤ p₁ ^ 2 / 8 * (2 * η ^ 2 / P ^ 2) := by
        have e : p₁ ^ 2 / 8 * (2 * η ^ 2 / P ^ 2) = (p₁ ^ 2 / P ^ 2) * (η ^ 2 / 4) := by
          field_simp; ring
        rw [e]
        have : 1 ≤ p₁ ^ 2 / P ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
        nlinarith [sq_nonneg η]
      linarith
    · push Not at hB
      obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 * η ^ 2 / P ^ 2 := ⟨_, rfl⟩
      rw [← hδ] at hB
      have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
      have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) he₂
      have hδη : δ ≤ η / 4 := by
        rw [hδ, div_le_iff₀ (by positivity)]
        nlinarith
      have hp2 : p₁ ^ 2 ≤ 1 / 4 := by nlinarith
      have hδ1 : δ ≤ 1 / 10 := by linarith
      have hs₁ : Real.sin τ₁ ^ 2 < δ := by linarith [sq_nonneg (Real.sin τ₂)]
      have hs₂ : Real.sin τ₂ ^ 2 < δ := by linarith [sq_nonneg (Real.sin τ₁)]
      have hcos : ∀ τ : ℝ, |τ| ≤ π → Real.sin τ ^ 2 < δ →
          (|τ| ≤ π / 2 → 1 - δ ≤ Real.cos τ) ∧ (π / 2 < |τ| → Real.cos τ ≤ -(1 - δ)) := by
        intro τ hτ hsτ
        have hc2 : 1 - δ ≤ Real.cos τ ^ 2 := by linarith [Real.sin_sq_add_cos_sq τ]
        have hcabs : Real.cos |τ| = Real.cos τ := Real.cos_abs τ
        have hc1 := Real.cos_le_one τ
        have hc1' := Real.neg_one_le_cos τ
        constructor
        · intro h
          have h0 : 0 ≤ Real.cos τ :=
            hcabs ▸ Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [abs_nonneg τ]) h
          nlinarith
        · intro h
          have h0 : Real.cos τ ≤ 0 :=
            hcabs ▸ Real.cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith)
          nlinarith
      have hc₁ := hcos τ₁ hτ₁ hs₁
      have hc₂ := hcos τ₂ hτ₂ hs₂
      have hC : 7 / 8 ≤ Real.cos p₁ := by
        have := Real.one_sub_sq_div_two_le_cos (x := p₁)
        nlinarith
      have he₂' : |2 * Real.cos p₁ + 2 * Real.cos p₂| ≤ 1 / 100 := by nlinarith
      have key := gl_caseB_real (Real.cos p₁) (2 * Real.cos p₁ + 2 * Real.cos p₂)
        (Real.cos τ₁) (Real.cos τ₂) η δ hC (Real.cos_le_one _) hη hη1 he₁ he₂' hδ0 hδη
        (Real.neg_one_le_cos _) (Real.cos_le_one _) (Real.neg_one_le_cos _)
        (by
          rcases le_or_gt |τ₁| (π / 2) with h | h
          · exact Or.inr (hc₁.1 h)
          · exact Or.inl (hc₁.2 h))
        (by
          rcases le_or_gt |τ₂| (π / 2) with h | h
          · exact Or.inr (hc₂.1 h)
          · exact Or.inl (hc₂.2 h))
        (by
          rcases not_and_or.mp hA with h | h
          · exact Or.inl (hc₁.2 (not_le.mp h))
          · exact Or.inr (hc₂.2 (not_le.mp h)))
      have e : (2 * Real.cos p₁ + 2 * Real.cos p₂) / 2 - Real.cos p₁ = Real.cos p₂ := by ring
      rw [e] at key
      linarith

/-! ### The column ranges -/

/-- The columns `p₁ ∈ [1/4, 1/2]`: with `j₀ = ⌈L/(8π)⌉`, `j₁ = ⌊L/(4π)⌋` and `L ≥ 80π`,
`log j₁ − log j₀ ≥ 1/3`. -/
private lemma gl_index_small (L : ℕ) (hL : 80 * π ≤ L) :
    1 ≤ ⌈(L : ℝ) / (8 * π)⌉₊ ∧ ⌈(L : ℝ) / (8 * π)⌉₊ ≤ ⌊(L : ℝ) / (4 * π)⌋₊ ∧
      1 / 4 ≤ 2 * π * (⌈(L : ℝ) / (8 * π)⌉₊ : ℕ) / L ∧
      2 * π * (⌊(L : ℝ) / (4 * π)⌋₊ : ℕ) / L ≤ 1 / 2 ∧
      1 / 3 ≤ Real.log (⌊(L : ℝ) / (4 * π)⌋₊ : ℕ) - Real.log (⌈(L : ℝ) / (8 * π)⌉₊ : ℕ) := by
  have hpi : 0 < π := Real.pi_pos
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (L : ℝ) / (8 * π) := ⟨_, rfl⟩
  have hX10 : 10 ≤ X := by rw [hX, le_div_iff₀ (by positivity)]; linarith
  have e2 : (L : ℝ) / (4 * π) = 2 * X := by rw [hX]; field_simp; ring
  rw [← hX, e2]
  have h0 := Nat.le_ceil X
  have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X)
  have h2 := Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * X)
  have h3 := Nat.lt_floor_add_one (2 * X)
  have hj0 : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hc0 : (0 : ℝ) < (⌈X⌉₊ : ℕ) := by positivity
  have hlt : ((⌈X⌉₊ : ℕ) : ℝ) < (⌊2 * X⌋₊ : ℕ) := by linarith
  have hL8 : (L : ℝ) = 8 * π * X := by rw [hX]; field_simp
  refine ⟨hj0, by exact_mod_cast hlt.le, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hLpos, hL8]; nlinarith
  · rw [div_le_iff₀ hLpos, hL8]; nlinarith
  · have hf0 : (0 : ℝ) < (⌊2 * X⌋₊ : ℕ) := by linarith
    rw [← Real.log_div hf0.ne' hc0.ne']
    have h4 := Real.one_sub_inv_le_log_of_pos (div_pos hf0 hc0)
    have h5 : ((⌈X⌉₊ : ℕ) : ℝ) / (⌊2 * X⌋₊ : ℕ) ≤ 2 / 3 := by
      rw [div_le_iff₀ hf0]; linarith
    rw [inv_div] at h4
    linarith

/-- The columns `p₁ ∈ [3/u, 1/2]`: with `j₀ = ⌈3L/(2πu)⌉`, `j₁ = ⌊L/(4π)⌋`, `u ≥ 49` and
`L ≥ 4π(7 + u)`, `log j₁ − log j₀ ≥ (log u)/2`. -/
private lemma gl_index (L : ℕ) (u : ℝ) (hu : 49 ≤ u) (hL : 4 * π * (7 + u) ≤ L) :
    1 ≤ ⌈3 * (L : ℝ) / (2 * π * u)⌉₊ ∧ ⌈3 * (L : ℝ) / (2 * π * u)⌉₊ ≤ ⌊(L : ℝ) / (4 * π)⌋₊ ∧
      3 / u ≤ 2 * π * (⌈3 * (L : ℝ) / (2 * π * u)⌉₊ : ℕ) / L ∧
      2 * π * (⌊(L : ℝ) / (4 * π)⌋₊ : ℕ) / L ≤ 1 / 2 ∧
      Real.log u / 2 ≤
        Real.log (⌊(L : ℝ) / (4 * π)⌋₊ : ℕ) - Real.log (⌈3 * (L : ℝ) / (2 * π * u)⌉₊ : ℕ) := by
  have hpi : 0 < π := Real.pi_pos
  have hu0 : 0 < u := by linarith
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (L : ℝ) / (4 * π) := ⟨_, rfl⟩
  have hZ7 : 7 + u ≤ Z := by rw [hZ, le_div_iff₀ (by positivity)]; linarith
  have eX : 3 * (L : ℝ) / (2 * π * u) = 6 * Z / u := by rw [hZ]; field_simp; ring
  have hLZ : (L : ℝ) = 4 * π * Z := by rw [hZ]; field_simp
  rw [← hZ, eX]
  have hX0 : 0 < 6 * Z / u := by
    have : 0 < Z := by linarith
    positivity
  have h0 := Nat.le_ceil (6 * Z / u)
  have h1 := Nat.ceil_lt_add_one hX0.le
  have h2 := Nat.floor_le (by linarith : (0 : ℝ) ≤ Z)
  have h3 := Nat.lt_floor_add_one Z
  have hj0 : 1 ≤ ⌈6 * Z / u⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hX0).ne'
  have hc0 : (0 : ℝ) < (⌈6 * Z / u⌉₊ : ℕ) := by positivity
  have huX : u * (6 * Z / u) = 6 * Z := by field_simp
  have hkey : u * (⌈6 * Z / u⌉₊ : ℕ) < 7 * (⌊Z⌋₊ : ℕ) := by
    have := mul_lt_mul_of_pos_left h1 hu0
    nlinarith
  have hlt : ((⌈6 * Z / u⌉₊ : ℕ) : ℝ) < (⌊Z⌋₊ : ℕ) := by nlinarith
  refine ⟨hj0, by exact_mod_cast hlt.le, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hu0 hLpos, hLZ]
    have := mul_le_mul_of_nonneg_left h0 hu0.le
    nlinarith
  · rw [div_le_iff₀ hLpos, hLZ]; nlinarith
  · have hf0 : (0 : ℝ) < (⌊Z⌋₊ : ℕ) := by linarith
    rw [← Real.log_div hf0.ne' hc0.ne']
    have h4 : u / 7 ≤ ((⌊Z⌋₊ : ℕ) : ℝ) / (⌈6 * Z / u⌉₊ : ℕ) := by
      rw [div_le_div_iff₀ (by norm_num) hc0]; linarith
    have h5 := Real.log_le_log (by positivity) h4
    rw [Real.log_div hu0.ne' (by norm_num)] at h5
    have h6 : Real.log 49 = 2 * Real.log 7 := by
      rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h7 := Real.log_le_log (by norm_num) hu
    linarith

/-! ### The three ranges of `v` -/

/-- The range `v ≤ 49` (inside `v ≤ t`): the columns `p₁ ∈ [1/4, 1/2]` with weight
`v²/2401` give `c log(1 + v²) ≤ Y a₀`. -/
private lemma gl_range_small (L : ℕ) (t v Y a₀ η ε τ₁ τ₂ : ℝ) (ht49 : 49 ≤ t)
    (hη : 0 < η) (hε32 : 32 * ε * t ^ 2 ≤ 9)
    (htη : t * η ≤ 1) (hLt : 4 * π * (7 + t) ≤ L) (hv0 : 0 ≤ v)
    (hττ : τ₁ ^ 2 + τ₂ ^ 2 = v ^ 2 * η ^ 2)
    (hred : ∀ (j₀ j₁ : ℕ) (w₀ : ℝ), 1 ≤ j₀ → j₀ ≤ j₁ → 32 * ε ≤ (2 * π * j₀ / L) ^ 2 →
      2 * π * j₁ / L ≤ 1 / 2 → 0 ≤ w₀ → w₀ ≤ 1 →
      (∀ p₁ p₂ : ℝ, 2 * π * j₀ / L ≤ p₁ → p₁ ≤ 1 / 2 →
        Real.sin p₁ ^ 2 ≤ 2 * Real.sin p₂ ^ 2 →
        η ≤ |2 * Real.cos p₁ + 2 * Real.cos p₂| →
        |2 * Real.cos p₁ + 2 * Real.cos p₂| ≤ ε →
        w₀ * η ^ 2 ≤ 4 * ((Real.cos p₁ * (Real.cos τ₁ - 1) +
          Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
          (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2)) →
      w₀ * (Real.log j₁ - Real.log j₀) ≤ 153600 * Y * a₀)
    (hvt : v ≤ t) (hv49 : v ≤ 49) :
    1 / 6144000000 * Real.log (1 + v ^ 2) ≤ a₀ * Y := by
  have hpi : 0 < π := Real.pi_pos
  have hpi2 : 2 ≤ π := Real.two_le_pi
  have hvη : v * η ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hvt hη.le) htη
  have hvη2 : v ^ 2 * η ^ 2 ≤ 1 := by
    have := pow_le_one₀ (by positivity) hvη (n := 2)
    rwa [mul_pow] at this
  have hτs : |τ₁| ≤ π / 2 ∧ |τ₂| ≤ π / 2 := by
    have h1 : |τ₁| ≤ 1 := (sq_le_one_iff_abs_le_one τ₁).mp (by nlinarith [sq_nonneg τ₂])
    have h2 : |τ₂| ≤ 1 := (sq_le_one_iff_abs_le_one τ₂).mp (by nlinarith [sq_nonneg τ₁])
    constructor <;> linarith
  have hlog1 : Real.log (1 + v ^ 2) ≤ v ^ 2 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + v ^ 2)
    linarith
  have ht2 : 2401 ≤ t ^ 2 := by nlinarith
  obtain ⟨hj₀, hj, hP4, hj₁, hH⟩ := gl_index_small L (by nlinarith)
  have hP : 32 * ε ≤ (2 * π * (⌈(L : ℝ) / (8 * π)⌉₊ : ℕ) / L) ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hP4 2
    nlinarith
  have h := hred _ _ (v ^ 2 / 2401) hj₀ hj hP hj₁ (by positivity) (by nlinarith)
    (fun p₁ p₂ hp₀ hp₁ hs _ _ => by
      have hp14 : 1 / 4 ≤ p₁ := hP4.trans hp₀
      have h1 := gl_caseA p₁ p₂ τ₁ τ₂ (by linarith) (by linarith) hs hτs.1 hτs.2
      rw [hττ] at h1
      have hp16 : 1 / 16 ≤ p₁ ^ 2 := by nlinarith
      have h2 : 1 / 16 * (v ^ 2 * η ^ 2) ≤ p₁ ^ 2 * (v ^ 2 * η ^ 2) :=
        mul_le_mul_of_nonneg_right hp16 (by positivity)
      have h3 : 0 ≤ v ^ 2 * η ^ 2 := by positivity
      linarith)
  have h1 : v ^ 2 / 2401 * (1 / 3) ≤ v ^ 2 / 2401 *
      (Real.log (⌊(L : ℝ) / (4 * π)⌋₊ : ℕ) - Real.log (⌈(L : ℝ) / (8 * π)⌉₊ : ℕ)) :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  have hv2 := sq_nonneg v
  linarith

/-- The range `49 < v ≤ t`: the columns `p₁ ∈ [3/v, 1/2]` with weight `1` give
`c log(1 + v²) ≤ Y a₀`. -/
private lemma gl_range_log (L : ℕ) (t v Y a₀ η ε τ₁ τ₂ : ℝ)
    (hη : 0 < η) (hε0 : 0 ≤ ε) (hε32 : 32 * ε * t ^ 2 ≤ 9)
    (htη : t * η ≤ 1) (hLt : 4 * π * (7 + t) ≤ L) (hv0 : 0 ≤ v)
    (hττ : τ₁ ^ 2 + τ₂ ^ 2 = v ^ 2 * η ^ 2)
    (hred : ∀ (j₀ j₁ : ℕ) (w₀ : ℝ), 1 ≤ j₀ → j₀ ≤ j₁ → 32 * ε ≤ (2 * π * j₀ / L) ^ 2 →
      2 * π * j₁ / L ≤ 1 / 2 → 0 ≤ w₀ → w₀ ≤ 1 →
      (∀ p₁ p₂ : ℝ, 2 * π * j₀ / L ≤ p₁ → p₁ ≤ 1 / 2 →
        Real.sin p₁ ^ 2 ≤ 2 * Real.sin p₂ ^ 2 →
        η ≤ |2 * Real.cos p₁ + 2 * Real.cos p₂| →
        |2 * Real.cos p₁ + 2 * Real.cos p₂| ≤ ε →
        w₀ * η ^ 2 ≤ 4 * ((Real.cos p₁ * (Real.cos τ₁ - 1) +
          Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
          (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2)) →
      w₀ * (Real.log j₁ - Real.log j₀) ≤ 153600 * Y * a₀)
    (hvt : v ≤ t) (hv49 : 49 < v) :
    1 / 6144000000 * Real.log (1 + v ^ 2) ≤ a₀ * Y := by
  have hpi : 0 < π := Real.pi_pos
  have hpi2 : 2 ≤ π := Real.two_le_pi
  have hvη : v * η ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hvt hη.le) htη
  have hvη2 : v ^ 2 * η ^ 2 ≤ 1 := by
    have := pow_le_one₀ (by positivity) hvη (n := 2)
    rwa [mul_pow] at this
  have hτs : |τ₁| ≤ π / 2 ∧ |τ₂| ≤ π / 2 := by
    have h1 : |τ₁| ≤ 1 := (sq_le_one_iff_abs_le_one τ₁).mp (by nlinarith [sq_nonneg τ₂])
    have h2 : |τ₂| ≤ 1 := (sq_le_one_iff_abs_le_one τ₂).mp (by nlinarith [sq_nonneg τ₁])
    constructor <;> linarith
  have hLv : 4 * π * (7 + v) ≤ L := le_trans (by nlinarith) hLt
  obtain ⟨hj₀, hj, hP3, hj₁, hH⟩ := gl_index L v hv49.le hLv
  have hv0' : 0 < v := by linarith
  have hP : 32 * ε ≤ (2 * π * (⌈3 * (L : ℝ) / (2 * π * v)⌉₊ : ℕ) / L) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hP3 2
    have h2 : 32 * ε ≤ (3 / v) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have : v ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hv0 hvt 2
      nlinarith
    linarith
  have h := hred _ _ 1 hj₀ hj hP hj₁ zero_le_one le_rfl
    (fun p₁ p₂ hp₀ hp₁ hs _ _ => by
      have h0 : 3 / v ≤ p₁ := hP3.trans hp₀
      have hp0 : 0 ≤ p₁ := le_trans (by positivity) h0
      have h1 := gl_caseA p₁ p₂ τ₁ τ₂ hp0 (by linarith) hs hτs.1 hτs.2
      rw [hττ] at h1
      have h3 : 3 ≤ p₁ * v := by rwa [div_le_iff₀ hv0'] at h0
      have h4 : 9 ≤ (p₁ * v) ^ 2 := by nlinarith
      have h5 : 9 * η ^ 2 ≤ (p₁ * v) ^ 2 * η ^ 2 :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      have e : p₁ ^ 2 * (v ^ 2 * η ^ 2) / 8 = (p₁ * v) ^ 2 * η ^ 2 / 8 := by ring
      rw [e] at h1
      nlinarith)
  have hlogv : Real.log (1 + v ^ 2) ≤ 3 * Real.log v := by
    have h1 : 1 + v ^ 2 ≤ v ^ 3 := by nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h2
  have hlv : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  linarith

/-- The range `v > t`: the columns `p₁ ∈ [3/t, 1/2]` with weight `1` give `c ≤ a₀`. -/
private lemma gl_range_unif (L : ℕ) (t v Y a₀ η ε τ₁ τ₂ : ℝ) (ht49 : 49 ≤ t) (hY0 : 0 < Y)
    (hη : 0 < η) (hη1 : η ≤ 1) (hηε : 3 * η ≤ ε) (hε32 : 32 * ε * t ^ 2 ≤ 9)
    (hLt : 4 * π * (7 + t) ≤ L)
    (hττ : τ₁ ^ 2 + τ₂ ^ 2 = v ^ 2 * η ^ 2) (hτ₁π : |τ₁| ≤ π) (hτ₂π : |τ₂| ≤ π)
    (hred : ∀ (j₀ j₁ : ℕ) (w₀ : ℝ), 1 ≤ j₀ → j₀ ≤ j₁ → 32 * ε ≤ (2 * π * j₀ / L) ^ 2 →
      2 * π * j₁ / L ≤ 1 / 2 → 0 ≤ w₀ → w₀ ≤ 1 →
      (∀ p₁ p₂ : ℝ, 2 * π * j₀ / L ≤ p₁ → p₁ ≤ 1 / 2 →
        Real.sin p₁ ^ 2 ≤ 2 * Real.sin p₂ ^ 2 →
        η ≤ |2 * Real.cos p₁ + 2 * Real.cos p₂| →
        |2 * Real.cos p₁ + 2 * Real.cos p₂| ≤ ε →
        w₀ * η ^ 2 ≤ 4 * ((Real.cos p₁ * (Real.cos τ₁ - 1) +
          Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
          (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2)) →
      w₀ * (Real.log j₁ - Real.log j₀) ≤ 153600 * Y * a₀)
    (hYlog : Y ≤ 20000 * Real.log t) (hvt : t < v) :
    1 / 6144000000 ≤ a₀ := by
  have hpi : 0 < π := Real.pi_pos
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  obtain ⟨hj₀, hj, hP3, hj₁, hH⟩ := gl_index L t ht49 hLt
  have ht0 : 0 < t := by linarith
  have hPpos : 0 < 2 * π * (⌈3 * (L : ℝ) / (2 * π * t)⌉₊ : ℕ) / L := by
    have : (1 : ℝ) ≤ (⌈3 * (L : ℝ) / (2 * π * t)⌉₊ : ℕ) := by exact_mod_cast hj₀
    have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hLt
    positivity
  have hP : 32 * ε ≤ (2 * π * (⌈3 * (L : ℝ) / (2 * π * t)⌉₊ : ℕ) / L) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hP3 2
    have h2 : 32 * ε ≤ (3 / t) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]; linarith
    linarith
  have h := hred _ _ 1 hj₀ hj hP hj₁ zero_le_one le_rfl
    (fun p₁ p₂ hp₀ hp₁ hs he₁ he₂ => by
      refine gl_hQ_unif p₁ p₂ τ₁ τ₂ η ε _ hη hη1 hPpos hp₀ hp₁ hs he₁ he₂ hP hηε
        hτ₁π hτ₂π ?_
      rw [hττ]
      have h3 : 3 ≤ 2 * π * (⌈3 * (L : ℝ) / (2 * π * t)⌉₊ : ℕ) / L * v := by
        have h4 : 3 / t * t ≤ 2 * π * (⌈3 * (L : ℝ) / (2 * π * t)⌉₊ : ℕ) / L * v :=
          mul_le_mul hP3 hvt.le ht0.le hPpos.le
        rwa [div_mul_cancel₀ _ ht0.ne'] at h4
      have h4 : 9 ≤ (2 * π * (⌈3 * (L : ℝ) / (2 * π * t)⌉₊ : ℕ) / L * v) ^ 2 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ η ^ 2)
      have e : (2 * π * (⌈3 * (L : ℝ) / (2 * π * t)⌉₊ : ℕ) / L) ^ 2 * (v ^ 2 * η ^ 2) =
          (2 * π * (⌈3 * (L : ℝ) / (2 * π * t)⌉₊ : ℕ) / L * v) ^ 2 * η ^ 2 := by ring
      rw [e]
      have hη2 := sq_nonneg η
      linarith)
  have h1 : Real.log t / 2 ≤ 153600 * Y * a₀ := by linarith
  have h2 : 1 / 6144000000 * Y ≤ a₀ * Y := by nlinarith
  exact le_of_mul_le_mul_right h2 hY0

/-! ### Lemma 3 -/

/-- The two lower bounds of (12.2), with the threshold `𝔪^{0.0001}` on `v_ξ`. -/
theorem freeGap_lower : ∃ c 𝔪₀ : ℝ, 0 < c ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-(0.003 : ℝ)) → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m →
    ∀ ξ : Site L,
      let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
      let v : ℝ := freqNorm L ξ / z.im
      (v ≤ 𝔪 ^ (0.0001 : ℝ) →
        c * Real.log (1 + v ^ 2) / m.im ≤ 1 - (freePhat L (1 / 𝔪) z ξ).re) ∧
      (𝔪 ^ (0.0001 : ℝ) < v → c ≤ 1 - (freePhat L (1 / 𝔪) z ξ).re) := by
  obtain ⟨𝔪₀, hwin⟩ := gl_window
  refine ⟨1 / 6144000000, 𝔪₀, by norm_num, fun 𝔪 h𝔪 L _ _ hL E hE m hm ξ => ?_⟩
  intro z v
  obtain ⟨hm0, ht49, hY1, hYlog, hzim, hε32, htη, hηL, hLt⟩ := hwin 𝔪 h𝔪 L hL E hE m hm
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hη : 0 < z.im := hm.1
  have hnorm : 1 / 𝔪 * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      Complex.normSq (((dispersion L k : ℂ) - z)⁻¹)) = 1 := gl_normalization hγ hm
  have hzim' : z.im = 1 / 𝔪 * m.im := hzim
  have hε32' : 32 * (|z.re| + 3 * z.im) * (𝔪 ^ (0.0001 : ℝ)) ^ 2 ≤ 9 := hε32
  have htη' : 𝔪 ^ (0.0001 : ℝ) * z.im ≤ 1 := htη
  have hηL' : 30 ≤ z.im * L := hηL
  have hv : v = freqNorm L ξ / z.im := rfl
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = 1 - (freePhat L (1 / 𝔪) z ξ).re := ⟨_, rfl⟩
  rw [← ha₀]
  clear_value v z
  clear hzim hε32 htη hηL
  obtain ⟨t, ht⟩ : ∃ t, t = 𝔪 ^ (0.0001 : ℝ) := ⟨_, rfl⟩
  rw [← ht] at ht49 hYlog hε32' htη' hLt ⊢
  have hY0 : 0 < m.im := by linarith
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ₁ : ℝ, τ₁ = 2 * π * (ξ.1.valMinAbs : ℝ) / L := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂⟩ : ∃ τ₂ : ℝ, τ₂ = 2 * π * (ξ.2.valMinAbs : ℝ) / L := ⟨_, rfl⟩
  have hfn : freqNorm L ξ ^ 2 = τ₁ ^ 2 + τ₂ ^ 2 := by rw [hτ₁, hτ₂]; exact gl_freqNorm_sq L ξ
  have hτ₁π : |τ₁| ≤ π := by rw [hτ₁]; exact gl_tau_abs ξ.1
  have hτ₂π : |τ₂| ≤ π := by rw [hτ₂]; exact gl_tau_abs ξ.2
  have hfn0 : 0 ≤ freqNorm L ξ := by unfold freqNorm; positivity
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hττ : τ₁ ^ 2 + τ₂ ^ 2 = v ^ 2 * z.im ^ 2 := by
    rw [← hfn, hv, div_pow]; field_simp
  obtain ⟨ε, hε⟩ : ∃ ε, ε = |z.re| + 3 * z.im := ⟨_, rfl⟩
  rw [← hε] at hε32'
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hηε : 3 * z.im ≤ ε := by rw [hε]; linarith [abs_nonneg z.re]
  have hη1 : z.im ≤ 1 := by nlinarith
  have hred : ∀ (j₀ j₁ : ℕ) (w₀ : ℝ), 1 ≤ j₀ → j₀ ≤ j₁ → 32 * ε ≤ (2 * π * j₀ / L) ^ 2 →
      2 * π * j₁ / L ≤ 1 / 2 → 0 ≤ w₀ → w₀ ≤ 1 →
      (∀ p₁ p₂ : ℝ, 2 * π * j₀ / L ≤ p₁ → p₁ ≤ 1 / 2 →
        Real.sin p₁ ^ 2 ≤ 2 * Real.sin p₂ ^ 2 →
        z.im ≤ |2 * Real.cos p₁ + 2 * Real.cos p₂| →
        |2 * Real.cos p₁ + 2 * Real.cos p₂| ≤ ε →
        w₀ * z.im ^ 2 ≤ 4 * ((Real.cos p₁ * (Real.cos τ₁ - 1) +
          Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
          (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2)) →
      w₀ * (Real.log j₁ - Real.log j₀) ≤ 153600 * m.im * a₀ := by
    intro j₀ j₁ w₀ hj₀ hj hP hj₁ hw₀ hw₁ hQ
    have h := gl_core z (1 / 𝔪) hγ hη hnorm ξ τ₁ τ₂ hτ₁ hτ₂ ε (by rw [hε]) hηL' j₀ j₁ hj₀ hj
      hP hj₁ w₀ hw₀ hw₁ hQ
    rw [← ha₀, hzim'] at h
    have h2 : 1 / 𝔪 * (w₀ * (Real.log j₁ - Real.log j₀)) ≤ 1 / 𝔪 * (153600 * m.im * a₀) := by
      linarith
    exact le_of_mul_le_mul_left h2 hγ
  constructor
  · intro hvt
    rw [div_le_iff₀ hY0]
    rcases le_or_gt v 49 with hv49 | hv49
    · exact gl_range_small L t v m.im a₀ z.im ε τ₁ τ₂ ht49 hη hε32' htη' hLt hv0 hττ hred hvt
        hv49
    · exact gl_range_log L t v m.im a₀ z.im ε τ₁ τ₂ hη hε0 hε32' htη' hLt hv0 hττ hred hvt
        hv49
  · intro hvt
    exact gl_range_unif L t v m.im a₀ z.im ε τ₁ τ₂ ht49 hY0 hη hη1 hηε hε32' hLt hττ hτ₁π hτ₂π
      hred hYlog hvt

/-- Lemma 3, (12.2), with `γ = 1/𝔪`, `v = |ξ|/η` and `a₀ = 1 − P̂₀`. -/
theorem freeGap : ∃ c C 𝔪₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-(0.003 : ℝ)) → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m →
    ∀ ξ : Site L,
      let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
      let v : ℝ := freqNorm L ξ / z.im
      let a₀ : ℝ := 1 - (freePhat L (1 / 𝔪) z ξ).re
      c ≤ 1 - (freeQhat L (1 / 𝔪) z ξ).re ∧ c ≤ 1 + (freePhat L (1 / 𝔪) z ξ).re ∧
      a₀ ≤ C * v ^ 2 / m.im ∧
      (v ≤ 𝔪 ^ (0.0001 : ℝ) → c * Real.log (1 + v ^ 2) / m.im ≤ a₀) ∧
      (𝔪 ^ (0.0001 : ℝ) < v → c ≤ a₀) := by
  obtain ⟨c₁, 𝔪₁, hc₁, h₁⟩ := freeGap_uniform
  obtain ⟨C, 𝔪₂, hC, h₂⟩ := freeGap_upper
  obtain ⟨c₃, 𝔪₃, hc₃, h₃⟩ := freeGap_lower
  refine ⟨min c₁ c₃, C, max (max (max 𝔪₁ 𝔪₂) 𝔪₃) 1, lt_min hc₁ hc₃, hC,
    fun 𝔪 h𝔪 L _ hev hL E hE m hm ξ => ?_⟩
  intro z v a₀
  have h𝔪' : max (max 𝔪₁ 𝔪₂) 𝔪₃ ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have k₁ := h₁ 𝔪 ((le_max_left _ _).trans ((le_max_left _ _).trans h𝔪')) L hL E hE m hm ξ
  have k₂ := h₂ 𝔪 ((le_max_right _ _).trans ((le_max_left _ _).trans h𝔪')) L hL E hE m hm ξ
  have k₃ := h₃ 𝔪 ((le_max_right _ _).trans h𝔪') L hev hL E hE m hm ξ
  have hY : 0 < m.im := by
    have h𝔪1 : 1 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
    have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
    have hη : 0 < z.im := hm.1
    have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
    rw [hzim] at hη
    exact pos_of_mul_pos_right hη hγ.le
  refine ⟨(min_le_left _ _).trans k₁.1, (min_le_left _ _).trans k₁.2, k₂, fun hv => ?_,
    fun hv => (min_le_right _ _).trans (k₃.2 hv)⟩
  refine le_trans ?_ (k₃.1 hv)
  have hlog : 0 ≤ Real.log (1 + v ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg v])
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hlog) hY.le

end Anderson2D.Free
