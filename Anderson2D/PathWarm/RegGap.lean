module

public import Anderson2D.PathWarm.Defs
public import Anderson2D.PathWarm.RegRoot
public import Anderson2D.Free.Kernel
public import Anderson2D.Free.Central

/-!
# The free multipliers on the regular part

(19.3) [ts:freq] on `e₀/2 ≤ |E| ≤ 4 − κ/2`: the uniform gaps of the auxiliary multipliers and the
bounds at the original size, with constants uniform on the regular part.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Fourier Anderson2D.Free Anderson2D.Evol

noncomputable section

namespace Anderson2D.PathWarm

open scoped Real

/-! ### The resolvent symbol and the Parseval forms -/

/-- `d − z ≠ 0` for real `d` and `Im z > 0`. -/
private lemma rg_sub_ne (z : ℂ) (hz : 0 < z.im) (d : ℝ) : (d : ℂ) - z ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
  exact hz.ne' this

/-- `Im (d − z)⁻¹ = Im z · |(d − z)⁻¹|²` for real `d`. -/
private lemma rg_inv_im (d : ℝ) (z : ℂ) :
    (((d : ℂ) - z)⁻¹).im = z.im * Complex.normSq (((d : ℂ) - z)⁻¹) := by
  rw [Complex.normSq_inv, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg,
    div_eq_mul_inv]

/-- `|(d − z)⁻¹|² = ((d − α)² + η²)⁻¹` for `z = α + iη` and real `d`. -/
private lemma rg_normSq_inv (d : ℝ) (z : ℂ) :
    Complex.normSq (((d : ℂ) - z)⁻¹) = ((d - z.re) ^ 2 + z.im ^ 2)⁻¹ := by
  rw [Complex.normSq_inv, Complex.normSq_apply]
  simp [sq]

/-- At a root of the free equation `γ⟨|(e − z)⁻¹|²⟩_L = 1`, `z = E + γm`. -/
private lemma rg_normalization {L : ℕ} [NeZero L] {E γ : ℝ} (hγ : 0 < γ) {m : ℂ}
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
    Finset.sum_congr rfl fun k _ => rg_inv_im (dispersion L k) ((E : ℂ) + γ * m),
    ← Finset.mul_sum, mul_left_comm, hzim] at h2
  refine mul_left_cancel₀ hmpos.ne' ?_
  linear_combination (-1 : ℝ) * h2

/-- `Re P̂₀(ξ) = γ⟨Re (r \bar{r(· + ξ)})⟩_L` with `r = (e − z)⁻¹`, the display before (5.5). -/
private lemma rg_freePhat_re (L : ℕ) [NeZero L] (γ : ℝ) (z : ℂ) (ξ : Site L) :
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

/-- `Re Q̂₀(ξ) = γ⟨Re (r r(· + ξ))⟩_L` with `r = (e − z)⁻¹`, the display before (5.5). -/
private lemma rg_freeQhat_re (L : ℕ) [NeZero L] (γ : ℝ) (z : ℂ) (ξ : Site L) :
    (freeQhat L γ z ξ).re = γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      (((dispersion L k : ℂ) - z)⁻¹ * ((dispersion L (k + ξ) : ℂ) - z)⁻¹).re) := by
  have h : freeQhat L γ z ξ = (γ : ℂ) * ((((((L : ℝ) ^ 2)⁻¹ : ℝ)) : ℂ) * ∑ k : Site L,
      ((dispersion L k : ℂ) - z)⁻¹ * ((dispersion L (k + ξ) : ℂ) - z)⁻¹) := by
    have hc : ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = ((L : ℂ) ^ 2)⁻¹ := by simp
    rw [hc, ← sum_freeKernel_sq_phase, freeQhat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc]
  rw [h, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]

/-- The three Parseval forms of (5.5), for a function `r` on the grid with
`γ⟨|r|²⟩_L = 1`. -/
private lemma rg_parseval {L : ℕ} [NeZero L] (r : Site L → ℂ) {γ : ℝ}
    (hr : γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq (r k)) = 1) (ξ : Site L) :
    1 - γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k, (r k * (starRingEnd ℂ) (r (k + ξ))).re) =
        γ / 2 * (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq (r (k + ξ) - r k)) ∧
    1 + γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k, (r k * (starRingEnd ℂ) (r (k + ξ))).re) =
        γ / 2 * (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq (r k + r (k + ξ))) ∧
    1 - γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k, (r k * r (k + ξ)).re) =
        γ / 2 *
          (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq (r k - (starRingEnd ℂ) (r (k + ξ)))) := by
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
  have h2 : ∑ k, Complex.normSq (r k + r (k + ξ)) = 2 * (∑ k, Complex.normSq (r k)) +
      2 * ∑ k, (r k * (starRingEnd ℂ) (r (k + ξ))).re := by
    simp only [Complex.normSq_add, Finset.sum_add_distrib, ← Finset.mul_sum, hshift]
    ring
  have h3 : ∑ k, Complex.normSq (r k - (starRingEnd ℂ) (r (k + ξ))) =
      2 * (∑ k, Complex.normSq (r k)) - 2 * ∑ k, (r k * r (k + ξ)).re := by
    simp only [Complex.normSq_sub, Complex.normSq_conj, Complex.conj_conj,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hshift]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; linear_combination (-1 : ℝ) * hr
  · rw [h2]; linear_combination (-1 : ℝ) * hr
  · rw [h3]; linear_combination (-1 : ℝ) * hr

/-! ### Grid angles and the shift of a frequency -/

/-- The periodic distance to `0` is the absolute value of the representative closest to zero. -/
private lemma rg_cyclicDist_zero {L : ℕ} [NeZero L] (j : ZMod L) :
    cyclicDist j 0 = j.valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, sub_zero, zero_sub, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The square of the periodic distance to `0`. -/
private lemma rg_cyclicDist_sq {L : ℕ} [NeZero L] (j : ZMod L) :
    (cyclicDist j 0 : ℝ) ^ 2 = (j.valMinAbs : ℝ) ^ 2 := by
  rw [rg_cyclicDist_zero, Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- A shift of the frequency index by `ξ` moves the grid point by the principal representative
of `ξ`, up to periods. -/
private lemma rg_dispersion_add (L : ℕ) [NeZero L] (k ξ : Site L) :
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

/-- `|ξ|²` is the squared length of the principal representative of `ξ`. -/
private lemma rg_freqNorm_sq (L : ℕ) [NeZero L] (ξ : Site L) :
    freqNorm L ξ ^ 2 = (2 * π * (ξ.1.valMinAbs : ℝ) / L) ^ 2 +
      (2 * π * (ξ.2.valMinAbs : ℝ) / L) ^ 2 := by
  rw [freqNorm, mul_pow, Real.sq_sqrt (by positivity), rg_cyclicDist_sq, rg_cyclicDist_sq]
  ring

/-- `1 − cos t ≥ 2t²/π²` at the grid point of `j`, in the periodic distance. -/
private lemma rg_one_sub_re_char {L : ℕ} [NeZero L] (j : ZMod L) :
    8 * (cyclicDist j 0 : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ 1 - (ZMod.stdAddChar j : ℂ).re := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  set v : ℤ := j.valMinAbs with hv
  have hj : ((v : ℤ) : ZMod L) = j := ZMod.coe_valMinAbs j
  set t : ℝ := 2 * π * (v : ℝ) / L with ht
  have hre : (ZMod.stdAddChar j : ℂ).re = Real.cos t := by
    have h : (ZMod.stdAddChar j : ℂ) = Complex.exp ((t : ℂ) * Complex.I) := by
      conv_lhs => rw [← hj]
      rw [ZMod.stdAddChar_coe, ht]
      congr 1
      push_cast
      ring
    rw [h, Complex.exp_ofReal_mul_I_re]
  have hvL : |(v : ℝ)| ≤ (L : ℝ) / 2 := by
    have h1 : v.natAbs ≤ L / 2 := ZMod.natAbs_valMinAbs_le j
    have h2 : ((v.natAbs : ℕ) : ℝ) ≤ (L : ℝ) / 2 :=
      (Nat.cast_le.mpr h1).trans Nat.cast_div_le
    rwa [Nat.cast_natAbs, Int.cast_abs] at h2
  have htπ : |t| ≤ π := by
    rw [ht, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      abs_of_pos hL, div_le_iff₀ hL]
    have := mul_le_mul_of_nonneg_left hvL (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  have hcos := Real.cos_le_one_sub_mul_cos_sq htπ
  have e : 2 / π ^ 2 * t ^ 2 = 8 * (cyclicDist j 0 : ℝ) ^ 2 / (L : ℝ) ^ 2 := by
    rw [rg_cyclicDist_sq, ← hv, ht]
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [hre]
  linarith

/-- The two unit frequencies `(1, 0)` and `(0, 1)` have `|ξ| ≤ 2π/L`. -/
private lemma rg_freqNorm_unit (L : ℕ) [NeZero L] :
    freqNorm L ((1, 0) : Site L) ≤ 2 * π / L ∧ freqNorm L ((0, 1) : Site L) ≤ 2 * π / L := by
  have h1 : (cyclicDist (1 : ZMod L) 0 : ℝ) ≤ 1 := by
    have : cyclicDist (1 : ZMod L) 0 ≤ 1 := by
      rw [rg_cyclicDist_zero, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one_eq_one_mod]
      exact (min_le_left _ _).trans (Nat.mod_le _ _)
    exact_mod_cast this
  have h0 : (cyclicDist (0 : ZMod L) 0 : ℝ) = 0 := by
    rw [rg_cyclicDist_zero, ZMod.valMinAbs_zero]; simp
  have h : Real.sqrt ((cyclicDist (1 : ZMod L) 0 : ℝ) ^ 2) ≤ 1 := by
    rw [Real.sqrt_sq (Nat.cast_nonneg _)]; exact h1
  have hpos : 0 ≤ 2 * π / (L : ℝ) := by positivity
  constructor
  · have e : freqNorm L ((1, 0) : Site L) =
        2 * π / L * Real.sqrt ((cyclicDist (1 : ZMod L) 0 : ℝ) ^ 2) := by
      simp only [freqNorm, h0]
      norm_num
    rw [e]
    exact mul_le_of_le_one_right hpos h
  · have e : freqNorm L ((0, 1) : Site L) =
        2 * π / L * Real.sqrt ((cyclicDist (1 : ZMod L) 0 : ℝ) ^ 2) := by
      simp only [freqNorm, h0]
      norm_num
    rw [e]
    exact mul_le_of_le_one_right hpos h

/-- The angle `2π v/L` of the principal representative `v` lies in `[−π, π]`. -/
private lemma rg_tau_abs {L : ℕ} [NeZero L] (j : ZMod L) :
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
private lemma rg_cos_freq_neg (L : ℕ) [NeZero L] (j : ZMod L) (t : ℝ) :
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
private lemma rg_cos_freq_neg0 (L : ℕ) [NeZero L] (j : ZMod L) :
    Real.cos (freq L (-j)) = Real.cos (freq L j) := by
  have h := rg_cos_freq_neg L j 0
  rwa [add_zero, add_zero, Real.cos_neg] at h

/-- The grid angle of a natural number `k < L` is `2πk/L`. -/
private lemma rg_freq_natCast (L : ℕ) [NeZero L] (k : ℕ) (hk : k < L) :
    freq L (k : ZMod L) = 2 * π * k / L := by
  unfold freq; rw [ZMod.val_natCast_of_lt hk]

/-! ### The pointwise bounds and the four sign choices -/

/-- `|(d' − z)⁻¹ − (d − z)⁻¹|² = (d' − d)² |(d' − z)⁻¹|² |(d − z)⁻¹|²` for real `d, d'`. -/
private lemma rg_normSq_sub (z : ℂ) (hη : 0 < z.im) (d d' : ℝ) :
    Complex.normSq (((d' : ℂ) - z)⁻¹ - ((d : ℂ) - z)⁻¹) =
      (d' - d) ^ 2 / (((d' - z.re) ^ 2 + z.im ^ 2) * ((d - z.re) ^ 2 + z.im ^ 2)) := by
  have hn : ∀ x : ℝ, Complex.normSq ((x : ℂ) - z) = (x - z.re) ^ 2 + z.im ^ 2 := by
    intro x
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    ring
  have e : ((d' : ℂ) - z)⁻¹ - ((d : ℂ) - z)⁻¹ =
      ((d - d' : ℝ) : ℂ) / (((d' : ℂ) - z) * ((d : ℂ) - z)) := by
    rw [inv_sub_inv (rg_sub_ne z hη d') (rg_sub_ne z hη d)]; push_cast; ring
  rw [e, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal, hn, hn]
  ring

/-- `|(d' − z)⁻¹ − (d − z)⁻¹|² ≥ min(1, (d' − d)²/η²)/(60η²)` when `|d − α| ≤ 2η`. -/
private lemma rg_pair (z : ℂ) (hη : 0 < z.im) (d d' : ℝ) (hd : |d - z.re| ≤ 2 * z.im) :
    min 1 ((d' - d) ^ 2 / z.im ^ 2) / (60 * z.im ^ 2) ≤
      Complex.normSq (((d' : ℂ) - z)⁻¹ - ((d : ℂ) - z)⁻¹) := by
  rw [rg_normSq_sub z hη]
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
private lemma rg_min_four (x₁ x₂ x₃ x₄ : ℝ) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃)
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

/-- The four sign choices `(±p₁, ±p₂)`: the squared differences `e(p + ξ) − e(p)` sum to
`16(a² + b₁² + b₂²)`, with the constant coefficient `a` and the two sine coefficients. -/
private lemma rg_four_signs (p₁ p₂ τ₁ τ₂ : ℝ) :
    (2 * Real.cos (p₁ + τ₁) + 2 * Real.cos (p₂ + τ₂) - (2 * Real.cos p₁ + 2 * Real.cos p₂)) ^ 2 +
    (2 * Real.cos (-p₁ + τ₁) + 2 * Real.cos (p₂ + τ₂) - (2 * Real.cos p₁ + 2 * Real.cos p₂)) ^ 2 +
    (2 * Real.cos (p₁ + τ₁) + 2 * Real.cos (-p₂ + τ₂) - (2 * Real.cos p₁ + 2 * Real.cos p₂)) ^ 2 +
    (2 * Real.cos (-p₁ + τ₁) + 2 * Real.cos (-p₂ + τ₂) -
      (2 * Real.cos p₁ + 2 * Real.cos p₂)) ^ 2 =
    16 * ((Real.cos p₁ * (Real.cos τ₁ - 1) + Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
      (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2) := by
  simp only [Real.cos_add, Real.cos_neg, Real.sin_neg]
  ring

/-- The four images `(±a, ±b)` of a grid point with `|e − α| ≤ 2η` give
`Σ |r(k + ξ) − r(k)|² ≥ min(1, 4(a² + b₁² + b₂²)/η²)/(60η²)`. -/
private lemma rg_F_point {L : ℕ} [NeZero L] (z : ℂ) (hη : 0 < z.im) (ξ : Site L) (τ₁ τ₂ : ℝ)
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
    intro k; rw [rg_dispersion_add, hτ₁, hτ₂]; rfl
  have h0 : ∀ k : Site L, dispersion L k =
      2 * Real.cos (freq L k.1) + 2 * Real.cos (freq L k.2) := fun k => rfl
  have e1 : f (a, b) = Complex.normSq
      (((((2 * Real.cos (freq L a + τ₁) + 2 * Real.cos (freq L b + τ₂) : ℝ)) : ℂ) - z)⁻¹ -
        (((2 * Real.cos (freq L a) + 2 * Real.cos (freq L b) : ℝ) : ℂ) - z)⁻¹) := by
    rw [hf, hd, h0]
  have e2 : f (-a, b) = Complex.normSq
      (((((2 * Real.cos (-freq L a + τ₁) + 2 * Real.cos (freq L b + τ₂) : ℝ)) : ℂ) - z)⁻¹ -
        (((2 * Real.cos (freq L a) + 2 * Real.cos (freq L b) : ℝ) : ℂ) - z)⁻¹) := by
    rw [hf, hd, h0]; dsimp only; rw [rg_cos_freq_neg, rg_cos_freq_neg0]
  have e3 : f (a, -b) = Complex.normSq
      (((((2 * Real.cos (freq L a + τ₁) + 2 * Real.cos (-freq L b + τ₂) : ℝ)) : ℂ) - z)⁻¹ -
        (((2 * Real.cos (freq L a) + 2 * Real.cos (freq L b) : ℝ) : ℂ) - z)⁻¹) := by
    rw [hf, hd, h0]; dsimp only; rw [rg_cos_freq_neg, rg_cos_freq_neg0]
  have e4 : f (-a, -b) = Complex.normSq
      (((((2 * Real.cos (-freq L a + τ₁) + 2 * Real.cos (-freq L b + τ₂) : ℝ)) : ℂ) - z)⁻¹ -
        (((2 * Real.cos (freq L a) + 2 * Real.cos (freq L b) : ℝ) : ℂ) - z)⁻¹) := by
    rw [hf, hd, h0]; dsimp only
    rw [rg_cos_freq_neg, rg_cos_freq_neg, rg_cos_freq_neg0, rg_cos_freq_neg0]
  rw [e1, e2, e3, e4]
  have i1 := rg_pair z hη _ (2 * Real.cos (freq L a + τ₁) + 2 * Real.cos (freq L b + τ₂)) hab
  have i2 := rg_pair z hη _ (2 * Real.cos (-freq L a + τ₁) + 2 * Real.cos (freq L b + τ₂)) hab
  have i3 := rg_pair z hη _ (2 * Real.cos (freq L a + τ₁) + 2 * Real.cos (-freq L b + τ₂)) hab
  have i4 := rg_pair z hη _
    (2 * Real.cos (-freq L a + τ₁) + 2 * Real.cos (-freq L b + τ₂)) hab
  have hid := rg_four_signs (freq L a) (freq L b) τ₁ τ₂
  have hη2 : 0 < z.im ^ 2 := by positivity
  have hm := rg_min_four _ _ _ _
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

/-- The coefficients of the four sign choices on the regular part: if `cos p₁`, `cos p₂` have the
same sign and modulus at least `c₀`, `sin² pᵢ ≥ σ` and `|τᵢ| ≤ π`, then
`4(a² + b₁² + b₂²) ≥ min(c₀², σ)|τ|²/2`. -/
private lemma rg_Q_lower (p₁ p₂ τ₁ τ₂ c₀ σ : ℝ) (hc₀ : 0 ≤ c₀) (hσ : 0 ≤ σ)
    (h1 : c₀ ≤ |Real.cos p₁|) (h2 : c₀ ≤ |Real.cos p₂|) (h12 : 0 ≤ Real.cos p₁ * Real.cos p₂)
    (hs1 : σ ≤ Real.sin p₁ ^ 2) (hs2 : σ ≤ Real.sin p₂ ^ 2)
    (hτ₁ : |τ₁| ≤ π) (hτ₂ : |τ₂| ≤ π) :
    min (c₀ ^ 2) σ * (τ₁ ^ 2 + τ₂ ^ 2) / 2 ≤ 4 * ((Real.cos p₁ * (Real.cos τ₁ - 1) +
      Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
      (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2) := by
  have hpi := Real.pi_pos
  have hpi4 : π ≤ 4 := Real.pi_le_four
  have hx : ∀ τ : ℝ, |τ| ≤ π → τ ^ 2 / 8 ≤ 1 - Real.cos τ ∧ 0 ≤ 1 - Real.cos τ ∧
      1 - Real.cos τ ≤ 2 ∧ Real.sin τ ^ 2 = (1 - Real.cos τ) * (2 - (1 - Real.cos τ)) := by
    intro τ hτ
    have hc := Real.cos_le_one_sub_mul_cos_sq hτ
    have hπ2 : π ^ 2 ≤ 16 := by nlinarith
    have h8 : τ ^ 2 / 8 ≤ 2 / π ^ 2 * τ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg τ]
    have hs := Real.sin_sq_add_cos_sq τ
    refine ⟨by linarith, by linarith [Real.cos_le_one τ], by linarith [Real.neg_one_le_cos τ],
      by nlinarith⟩
  obtain ⟨hx1, hx10, hx12, hsin1⟩ := hx τ₁ hτ₁
  obtain ⟨hx2, hx20, hx22, hsin2⟩ := hx τ₂ hτ₂
  set x₁ := 1 - Real.cos τ₁ with hx₁
  set x₂ := 1 - Real.cos τ₂ with hx₂
  set c₁ := Real.cos p₁ with hc₁
  set c₂ := Real.cos p₂ with hc₂
  have hA : (c₁ * (Real.cos τ₁ - 1) + c₂ * (Real.cos τ₂ - 1)) ^ 2 = (c₁ * x₁ + c₂ * x₂) ^ 2 := by
    rw [hx₁, hx₂]; ring
  have hc1sq : c₀ ^ 2 ≤ c₁ ^ 2 := by
    rw [← sq_abs c₁]; exact pow_le_pow_left₀ hc₀ h1 2
  have hc2sq : c₀ ^ 2 ≤ c₂ ^ 2 := by
    rw [← sq_abs c₂]; exact pow_le_pow_left₀ hc₀ h2 2
  have hc12 : c₀ ^ 2 ≤ c₁ * c₂ := by
    have : c₀ * c₀ ≤ |c₁| * |c₂| := mul_le_mul h1 h2 hc₀ (abs_nonneg _)
    rw [← abs_mul, abs_of_nonneg h12] at this
    nlinarith
  have hAx : c₀ ^ 2 * (x₁ + x₂) ^ 2 ≤ (c₁ * x₁ + c₂ * x₂) ^ 2 := by
    have e1 := mul_le_mul_of_nonneg_right hc1sq (sq_nonneg x₁)
    have e2 := mul_le_mul_of_nonneg_right hc2sq (sq_nonneg x₂)
    have e3 := mul_le_mul_of_nonneg_right hc12 (mul_nonneg hx10 hx20)
    nlinarith
  have hB1 : σ * (x₁ * (2 - x₁)) ≤ (Real.sin p₁ * Real.sin τ₁) ^ 2 := by
    rw [mul_pow, hsin1]
    exact mul_le_mul_of_nonneg_right hs1 (mul_nonneg hx10 (by linarith))
  have hB2 : σ * (x₂ * (2 - x₂)) ≤ (Real.sin p₂ * Real.sin τ₂) ^ 2 := by
    rw [mul_pow, hsin2]
    exact mul_le_mul_of_nonneg_right hs2 (mul_nonneg hx20 (by linarith))
  set M := min (c₀ ^ 2) σ with hM
  have hM1 : M ≤ c₀ ^ 2 := min_le_left _ _
  have hM2 : M ≤ σ := min_le_right _ _
  have hM0 : 0 ≤ M := le_min (sq_nonneg _) hσ
  have hkey : M * (x₁ + x₂) ≤ (c₁ * x₁ + c₂ * x₂) ^ 2 + (Real.sin p₁ * Real.sin τ₁) ^ 2 +
      (Real.sin p₂ * Real.sin τ₂) ^ 2 := by
    rcases le_total 1 (x₁ + x₂) with h | h
    · have k1 : M * (x₁ + x₂) ≤ c₀ ^ 2 * (x₁ + x₂) :=
        mul_le_mul_of_nonneg_right hM1 (by linarith)
      have k2 : c₀ ^ 2 * (x₁ + x₂) ≤ c₀ ^ 2 * (x₁ + x₂) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      have k3 := sq_nonneg (Real.sin p₁ * Real.sin τ₁)
      have k4 := sq_nonneg (Real.sin p₂ * Real.sin τ₂)
      linarith
    · have k1 : σ * x₁ ≤ σ * (x₁ * (2 - x₁)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hσ
      have k2 : σ * x₂ ≤ σ * (x₂ * (2 - x₂)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hσ
      have k3 : M * (x₁ + x₂) ≤ σ * (x₁ + x₂) := mul_le_mul_of_nonneg_right hM2 (by linarith)
      have k4 := sq_nonneg (c₁ * x₁ + c₂ * x₂)
      linarith
  rw [hA]
  have k : M * (τ₁ ^ 2 + τ₂ ^ 2) / 2 ≤ 4 * (M * (x₁ + x₂)) := by
    have := mul_le_mul_of_nonneg_left (add_le_add hx1 hx2) hM0
    linarith
  linarith

/-! ### Counting grid points in the shell -/

/-- `#([⌈a⌉, ⌊b⌋] ∩ ℕ) ≥ b − a − 1` for `a ≥ 0`. -/
private lemma rg_card_Icc (a b : ℝ) (ha : 0 ≤ a) :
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

/-- A sum over natural representatives `< L` is at most the sum over `ZMod L`. -/
private lemma rg_sum_nat {L : ℕ} [NeZero L] (G : ZMod L → ℝ) (hG : ∀ a, 0 ≤ G a)
    (s : Finset ℕ) (hs : ∀ k ∈ s, k < L) : ∑ k ∈ s, G (k : ZMod L) ≤ ∑ a, G a := by
  rw [← Finset.sum_image (f := G) (g := fun k : ℕ => (k : ZMod L))]
  · exact Finset.sum_le_univ_sum_of_nonneg hG
  · intro x hx y hy hxy
    have := congrArg ZMod.val hxy
    simp only at this
    rwa [ZMod.val_natCast_of_lt (hs x hx), ZMod.val_natCast_of_lt (hs y hy)] at this

/-- Grid angles in an arccos interval: for `−1 ≤ y ≤ y' ≤ 1` and `(y' − y)L ≥ 4π`, at least
`(y' − y)L/(4π)` integers `0 ≤ k < L` have `y ≤ cos(2πk/L) ≤ y'`. -/
private lemma rg_cos_interval (L : ℕ) (hL0 : 0 < L) (y y' : ℝ) (hy : -1 ≤ y) (hyy : y ≤ y')
    (hy' : y' ≤ 1) (hL : 4 * π ≤ (y' - y) * L) :
    ∃ T : Finset ℕ, (y' - y) * L / (4 * π) ≤ T.card ∧ ∀ k ∈ T, k < L ∧
      y ≤ Real.cos (2 * π * k / L) ∧ Real.cos (2 * π * k / L) ≤ y' := by
  have hpi : 0 < π := Real.pi_pos
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL0
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = Real.arccos y' := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = Real.arccos y := ⟨_, rfl⟩
  have hlo0 : 0 ≤ lo := by rw [hlo]; exact Real.arccos_nonneg _
  have hhiπ : hi ≤ π := by rw [hhi]; exact Real.arccos_le_pi _
  have hcoslo : Real.cos lo = y' := by rw [hlo]; exact Real.cos_arccos (by linarith) hy'
  have hcoshi : Real.cos hi = y := by rw [hhi]; exact Real.cos_arccos hy (by linarith)
  have hlohi : lo ≤ hi := by rw [hlo, hhi]; exact Real.arccos_le_arccos hyy
  have hlen : y' - y ≤ hi - lo := by
    have h := Real.abs_cos_sub_cos_le lo hi
    rw [hcoslo, hcoshi, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at h
    linarith
  have hmem : ∀ x, lo ≤ x → x ≤ hi → y ≤ Real.cos x ∧ Real.cos x ≤ y' := by
    intro x h1 h2
    exact ⟨hcoshi ▸ Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hhiπ h2,
      hcoslo ▸ Real.cos_le_cos_of_nonneg_of_le_pi hlo0 (by linarith) h1⟩
  obtain ⟨a, ha⟩ : ∃ a, a = lo * L / (2 * π) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = hi * L / (2 * π) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hhi0 : 0 ≤ hi := by linarith
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  refine ⟨Finset.Icc ⌈a⌉₊ ⌊b⌋₊, ?_, ?_⟩
  · have hc := rg_card_Icc a b ha0
    have h1 : (y' - y) * L / (2 * π) ≤ b - a := by
      have e : b - a = (hi - lo) * L / (2 * π) := by rw [ha, hb]; ring
      rw [e]
      gcongr
    have h2 : (y' - y) * L / (4 * π) + 1 ≤ (y' - y) * L / (2 * π) := by
      have h3 : 1 ≤ (y' - y) * L / (4 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
      have e : (y' - y) * L / (2 * π) = 2 * ((y' - y) * L / (4 * π)) := by field_simp; ring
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
      have h3 : (k : ℝ) < L := by
        have : (0 : ℝ) < L := hLpos
        by_contra hc
        push Not at hc
        have : (L : ℝ) ≤ 0 := by linarith
        linarith
      exact_mod_cast h3
    exact ⟨hkL, hmem _ hx1 hx2⟩

/-- Counting grid points in the shell: take the columns `t − δ ≤ cos p₁ ≤ t + δ` and in each
column the angles `p₂` with `|e(p) − α| ≤ η/2`; if `G ≥ g` at all of these grid points, then
`Σ_k G(k) ≥ δηL²g/(16π²)`. -/
private lemma rg_count {L : ℕ} [NeZero L] (G : Site L → ℝ) (hG : ∀ k, 0 ≤ G k)
    (t δ α η g : ℝ) (hδ : 0 < δ) (hη : 0 < η) (hg : 0 ≤ g)
    (h1 : -1 ≤ t - δ) (h2 : t + δ ≤ 1)
    (h3 : -1 ≤ α / 2 - t - δ - η / 4) (h4 : α / 2 - t + δ + η / 4 ≤ 1)
    (hLδ : 4 * π ≤ 2 * δ * L) (hLη : 8 * π ≤ η * L)
    (hpt : ∀ k₁ k₂ : ℕ, k₁ < L → k₂ < L →
      t - δ ≤ Real.cos (2 * π * k₁ / L) → Real.cos (2 * π * k₁ / L) ≤ t + δ →
      α - η / 2 ≤ 2 * Real.cos (2 * π * k₁ / L) + 2 * Real.cos (2 * π * k₂ / L) →
      2 * Real.cos (2 * π * k₁ / L) + 2 * Real.cos (2 * π * k₂ / L) ≤ α + η / 2 →
      g ≤ G ((k₁ : ZMod L), (k₂ : ZMod L))) :
    δ * η * (L : ℝ) ^ 2 / (16 * π ^ 2) * g ≤ ∑ k, G k := by
  have hpi := Real.pi_pos
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  obtain ⟨T₁, hT₁c, hT₁⟩ := rg_cos_interval L (NeZero.pos L) (t - δ) (t + δ) h1 (by linarith) h2
    (by have e : (t + δ - (t - δ)) * (L : ℝ) = 2 * δ * L := by ring
        linarith)
  have hT₁c' : δ * L / (2 * π) ≤ T₁.card := by
    have e : (t + δ - (t - δ)) * (L : ℝ) / (4 * π) = δ * L / (2 * π) := by field_simp; ring
    linarith
  have hcol : ∀ k₁ ∈ T₁, η * L / (8 * π) * g ≤ ∑ b : ZMod L, G ((k₁ : ZMod L), b) := by
    intro k₁ hk₁
    obtain ⟨hk₁L, hc1, hc2⟩ := hT₁ k₁ hk₁
    set c₁ := Real.cos (2 * π * k₁ / L) with hc₁
    obtain ⟨T₂, hT₂c, hT₂⟩ := rg_cos_interval L (NeZero.pos L) (α / 2 - η / 4 - c₁)
      (α / 2 + η / 4 - c₁) (by linarith) (by linarith) (by linarith)
      (by have e : (α / 2 + η / 4 - c₁ - (α / 2 - η / 4 - c₁)) * (L : ℝ) = η * L / 2 := by ring
          linarith)
    have hT₂c' : η * L / (8 * π) ≤ T₂.card := by
      have e : (α / 2 + η / 4 - c₁ - (α / 2 - η / 4 - c₁)) * (L : ℝ) / (4 * π) =
          η * L / (8 * π) := by field_simp; ring
      linarith
    have hpts : ∀ k₂ ∈ T₂, g ≤ G ((k₁ : ZMod L), (k₂ : ZMod L)) := by
      intro k₂ hk₂
      obtain ⟨hk₂L, hd1, hd2⟩ := hT₂ k₂ hk₂
      exact hpt k₁ k₂ hk₁L hk₂L hc1 hc2 (by linarith) (by linarith)
    calc η * L / (8 * π) * g ≤ (T₂.card : ℝ) * g := mul_le_mul_of_nonneg_right hT₂c' hg
      _ = ∑ _k₂ ∈ T₂, g := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k₂ ∈ T₂, G ((k₁ : ZMod L), (k₂ : ZMod L)) := Finset.sum_le_sum hpts
      _ ≤ ∑ b : ZMod L, G ((k₁ : ZMod L), b) :=
          rg_sum_nat (fun b => G ((k₁ : ZMod L), b)) (fun b => hG _) T₂
            (fun k hk => (hT₂ k hk).1)
  have hK : 0 ≤ η * L / (8 * π) * g := by positivity
  calc δ * η * (L : ℝ) ^ 2 / (16 * π ^ 2) * g = δ * L / (2 * π) * (η * L / (8 * π) * g) := by
        field_simp; ring
    _ ≤ (T₁.card : ℝ) * (η * L / (8 * π) * g) := mul_le_mul_of_nonneg_right hT₁c' hK
    _ = ∑ _k₁ ∈ T₁, η * L / (8 * π) * g := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k₁ ∈ T₁, ∑ b : ZMod L, G ((k₁ : ZMod L), b) := Finset.sum_le_sum hcol
    _ ≤ ∑ a : ZMod L, ∑ b : ZMod L, G (a, b) :=
        rg_sum_nat (fun a => ∑ b, G (a, b)) (fun a => Finset.sum_nonneg fun b _ => hG _) T₁
          (fun k hk => (hT₁ k hk).1)
    _ = ∑ k, G k := (Fintype.sum_prod_type _).symm

/-- The shell on the regular part: for `δ = min(e₀, κ)/64`, `e₀/4 ≤ |α| ≤ 4 − κ/4` and `η ≤ 4δ`,
the cosines `c₁, c₂` of a point with `|c₁ − α/4| ≤ δ` and `|2c₁ + 2c₂ − α| ≤ η/2` have the same
sign, modulus at least `e₀/32` and at most `1 − κ/32`. -/
private lemma rg_shell_cos (e₀ κ α δ η c₁ c₂ : ℝ) (he₀ : 0 < e₀) (hκ : 0 < κ)
    (hδ : δ = min e₀ κ / 64) (hα1 : e₀ / 4 ≤ |α|) (hα2 : |α| ≤ 4 - κ / 4) (hη : 0 < η)
    (hη4 : η ≤ 4 * δ) (h1 : α / 4 - δ ≤ c₁) (h2 : c₁ ≤ α / 4 + δ)
    (h3 : α - η / 2 ≤ 2 * c₁ + 2 * c₂) (h4 : 2 * c₁ + 2 * c₂ ≤ α + η / 2) :
    e₀ / 32 ≤ |c₁| ∧ e₀ / 32 ≤ |c₂| ∧ 0 ≤ c₁ * c₂ ∧ |c₁| ≤ 1 - κ / 32 ∧
      |c₂| ≤ 1 - κ / 32 := by
  have hδe : δ ≤ e₀ / 64 := by rw [hδ]; linarith [min_le_left e₀ κ]
  have hδκ : δ ≤ κ / 64 := by rw [hδ]; linarith [min_le_right e₀ κ]
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hc2a : α / 4 - 2 * δ ≤ c₂ := by linarith
  have hc2b : c₂ ≤ α / 4 + 2 * δ := by linarith
  rcases le_total 0 α with hα | hα
  · rw [abs_of_nonneg hα] at hα1 hα2
    have p1 : 0 < c₁ := by linarith
    have p2 : 0 < c₂ := by linarith
    rw [abs_of_pos p1, abs_of_pos p2]
    refine ⟨by linarith, by linarith, by positivity, by linarith, by linarith⟩
  · rw [abs_of_nonpos hα] at hα1 hα2
    have p1 : c₁ < 0 := by linarith
    have p2 : c₂ < 0 := by linarith
    rw [abs_of_neg p1, abs_of_neg p2]
    refine ⟨by linarith, by linarith, by nlinarith, by linarith, by linarith⟩

/-- `sin² p ≥ κ/32` when `|cos p| ≤ 1 − κ/32` and `0 < κ < 4`. -/
private lemma rg_sin_sq (p κ : ℝ) (hκ : 0 < κ) (hκ4 : κ < 4) (h : |Real.cos p| ≤ 1 - κ / 32) :
    κ / 32 ≤ Real.sin p ^ 2 := by
  have hs := Real.sin_sq_add_cos_sq p
  have hc : Real.cos p ^ 2 ≤ (1 - κ / 32) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith

/-! ### The four estimates at a root of the free equation -/

/-- The two uniform gaps of (19.3) [ts:freq] at a root `m` of the free equation, `z = E + γm`,
`α = Re z`, `η = Im z`, from the shell of the regular part: `1 − Re Q̂₀(ξ) ≥ δ/(50π²Y)` and
`1 + P̂₀(ξ) ≥ δ/(50π²Y)`. -/
private lemma rg_uniform {L : ℕ} [NeZero L] {E γ : ℝ} {m : ℂ} (hγ : 0 < γ)
    (hm : FreeRoot L E γ m) (δ : ℝ) (hδ : 0 < δ)
    (h1 : -1 ≤ ((E : ℂ) + γ * m).re / 4 - δ) (h2 : ((E : ℂ) + γ * m).re / 4 + δ ≤ 1)
    (h3 : -1 ≤ ((E : ℂ) + γ * m).re / 4 - δ - ((E : ℂ) + γ * m).im / 4)
    (h4 : ((E : ℂ) + γ * m).re / 4 + δ + ((E : ℂ) + γ * m).im / 4 ≤ 1)
    (hLδ : 4 * π ≤ 2 * δ * L) (hLη : 8 * π ≤ ((E : ℂ) + γ * m).im * L) (ξ : Site L) :
    δ / (50 * π ^ 2 * m.im) ≤ 1 - (freeQhat L γ ((E : ℂ) + γ * m) ξ).re ∧
      δ / (50 * π ^ 2 * m.im) ≤ 1 + (freePhat L γ ((E : ℂ) + γ * m) ξ).re := by
  have hη : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hY : 0 < m.im := pos_of_mul_pos_right (hzim ▸ hη) hγ.le
  have hpi : 0 < π := Real.pi_pos
  have hnorm := rg_normalization hγ hm
  set z : ℂ := (E : ℂ) + γ * m with hz
  set V : ℝ := ((L : ℝ) ^ 2)⁻¹ with hV
  set r : Site L → ℂ := fun k => ((dispersion L k : ℂ) - z)⁻¹ with hr
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hnorm' : γ * (V * ∑ k, Complex.normSq (r k)) = 1 := hnorm
  have himnn : ∀ k, 0 ≤ (r k).im := by
    intro k
    simp only [hr, rg_inv_im]
    exact mul_nonneg hη.le (Complex.normSq_nonneg _)
  have hcount := rg_count (fun k => (r k).im ^ 2) (fun k => sq_nonneg _) (z.re / 4) δ z.re z.im
    (16 / (25 * z.im ^ 2)) hδ hη (by positivity) h1 h2 (by linarith) (by linarith) hLδ hLη
    (fun k₁ k₂ hk₁ hk₂ _ _ he1 he2 => by
      have hd : dispersion L ((k₁ : ZMod L), (k₂ : ZMod L)) =
          2 * Real.cos (2 * π * k₁ / L) + 2 * Real.cos (2 * π * k₂ / L) := by
        simp only [dispersion, symbol, rg_freq_natCast L k₁ hk₁, rg_freq_natCast L k₂ hk₂]
      simp only [hr]
      rw [hd, rg_inv_im, rg_normSq_inv]
      set d := 2 * Real.cos (2 * π * k₁ / L) + 2 * Real.cos (2 * π * k₂ / L)
      have hdα : (d - z.re) ^ 2 ≤ z.im ^ 2 / 4 := by
        have : |d - z.re| ≤ z.im / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have := pow_le_pow_left₀ (abs_nonneg _) this 2
        rw [sq_abs] at this; linarith
      have hlow : 4 / (5 * z.im) ≤ z.im * ((d - z.re) ^ 2 + z.im ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have := pow_le_pow_left₀ (by positivity) hlow 2
      have e : (4 / (5 * z.im)) ^ 2 = 16 / (25 * z.im ^ 2) := by field_simp; ring
      linarith)
  have hmain : δ / (50 * π ^ 2 * m.im) ≤ γ / 2 * (V * ∑ k, (r k).im ^ 2) := by
    have e : δ / (50 * π ^ 2 * m.im) = γ / 2 * (V *
        (δ * z.im * (L : ℝ) ^ 2 / (16 * π ^ 2) * (16 / (25 * z.im ^ 2)))) := by
      rw [hV, hzim]
      field_simp
      ring
    rw [e]
    gcongr
  have hsq : ∀ (w : ℂ) (t : ℝ), 0 ≤ t → t ≤ |w.im| → t ^ 2 ≤ Complex.normSq w := by
    intro w t ht htw
    have h1 := pow_le_pow_left₀ ht htw 2
    rw [sq_abs] at h1
    rw [Complex.normSq_apply]
    nlinarith [mul_self_nonneg w.re]
  have hlow : ∀ f : Site L → ℂ, (∀ k, (r k).im ≤ |(f k).im|) →
      δ / (50 * π ^ 2 * m.im) ≤ γ / 2 * (V * ∑ k, Complex.normSq (f k)) := by
    intro f hf
    refine hmain.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
    exact hsq _ _ (himnn k) (hf k)
  obtain ⟨-, hP, hQ⟩ := rg_parseval r hnorm' ξ
  constructor
  · rw [rg_freeQhat_re]
    change _ ≤ 1 - γ * (V * ∑ k, (r k * r (k + ξ)).re)
    rw [hQ]
    refine hlow _ fun k => ?_
    refine le_trans ?_ (le_abs_self _)
    rw [Complex.sub_im, Complex.conj_im, sub_neg_eq_add]
    linarith [himnn (k + ξ)]
  · rw [rg_freePhat_re]
    change _ ≤ 1 + γ * (V * ∑ k, (r k * (starRingEnd ℂ) (r (k + ξ))).re)
    rw [hP]
    refine hlow _ fun k => ?_
    refine le_trans ?_ (le_abs_self _)
    rw [Complex.add_im]
    linarith [himnn (k + ξ)]

/-- The lower bound of (19.3) [ts:freq] at a root `m` of the free equation, `z = E + γm`, from
the shell of the regular part and the four sign choices: if the shell points have cosines of
one sign with `|cos pᵢ| ≥ c₀` and `sin² pᵢ ≥ σ`, then with `v = |ξ|/η` and `M = min(c₀², σ) ≤ 2`,
`a₀(ξ) ≥ δM min(1, v²)/(15360π²Y)`. -/
private lemma rg_lower {L : ℕ} [NeZero L] {E γ : ℝ} {m : ℂ} (hγ : 0 < γ)
    (hm : FreeRoot L E γ m) (δ c₀ σ : ℝ) (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) (hσ : 0 ≤ σ)
    (hM2 : min (c₀ ^ 2) σ ≤ 2)
    (h1 : -1 ≤ ((E : ℂ) + γ * m).re / 4 - δ) (h2 : ((E : ℂ) + γ * m).re / 4 + δ ≤ 1)
    (h3 : -1 ≤ ((E : ℂ) + γ * m).re / 4 - δ - ((E : ℂ) + γ * m).im / 4)
    (h4 : ((E : ℂ) + γ * m).re / 4 + δ + ((E : ℂ) + γ * m).im / 4 ≤ 1)
    (hLδ : 4 * π ≤ 2 * δ * L) (hLη : 8 * π ≤ ((E : ℂ) + γ * m).im * L)
    (hcos : ∀ p₁ p₂ : ℝ, ((E : ℂ) + γ * m).re / 4 - δ ≤ Real.cos p₁ →
      Real.cos p₁ ≤ ((E : ℂ) + γ * m).re / 4 + δ →
      ((E : ℂ) + γ * m).re - ((E : ℂ) + γ * m).im / 2 ≤ 2 * Real.cos p₁ + 2 * Real.cos p₂ →
      2 * Real.cos p₁ + 2 * Real.cos p₂ ≤ ((E : ℂ) + γ * m).re + ((E : ℂ) + γ * m).im / 2 →
      c₀ ≤ |Real.cos p₁| ∧ c₀ ≤ |Real.cos p₂| ∧ 0 ≤ Real.cos p₁ * Real.cos p₂ ∧
        σ ≤ Real.sin p₁ ^ 2 ∧ σ ≤ Real.sin p₂ ^ 2)
    (ξ : Site L) :
    δ * min (c₀ ^ 2) σ / (15360 * π ^ 2) *
        min 1 ((freqNorm L ξ / ((E : ℂ) + γ * m).im) ^ 2) / m.im ≤
      1 - (freePhat L γ ((E : ℂ) + γ * m) ξ).re := by
  have hη : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hY0 : 0 < m.im := pos_of_mul_pos_right (hzim ▸ hη) hγ.le
  have hnorm := rg_normalization hγ hm
  have hpi : 0 < π := Real.pi_pos
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  obtain ⟨z, hz⟩ : ∃ z, z = (E : ℂ) + γ * m := ⟨_, rfl⟩
  rw [← hz] at hη hzim hnorm h1 h2 h3 h4 hLη hcos ⊢
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ₁ : ℝ, τ₁ = 2 * π * (ξ.1.valMinAbs : ℝ) / L := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂⟩ : ∃ τ₂ : ℝ, τ₂ = 2 * π * (ξ.2.valMinAbs : ℝ) / L := ⟨_, rfl⟩
  have hfn : freqNorm L ξ ^ 2 = τ₁ ^ 2 + τ₂ ^ 2 := by rw [hτ₁, hτ₂]; exact rg_freqNorm_sq L ξ
  have hτ₁π : |τ₁| ≤ π := by rw [hτ₁]; exact rg_tau_abs ξ.1
  have hτ₂π : |τ₂| ≤ π := by rw [hτ₂]; exact rg_tau_abs ξ.2
  set M := min (c₀ ^ 2) σ with hM
  have hM0 : 0 ≤ M := le_min (sq_nonneg _) hσ
  set v := freqNorm L ξ / z.im with hv
  have hττ : τ₁ ^ 2 + τ₂ ^ 2 = v ^ 2 * z.im ^ 2 := by
    rw [← hfn, hv, div_pow]; field_simp
  set w₀ := min 1 (M * v ^ 2 / 2) with hw₀
  have hw₀0 : 0 ≤ w₀ := le_min zero_le_one (by positivity)
  obtain ⟨f, hf⟩ : ∃ f : Site L → ℝ, ∀ k, f k = Complex.normSq
      (((dispersion L (k + ξ) : ℂ) - z)⁻¹ - ((dispersion L k : ℂ) - z)⁻¹) := ⟨_, fun k => rfl⟩
  have hf0 : ∀ k, 0 ≤ f k := fun k => by rw [hf]; exact Complex.normSq_nonneg _
  have ha₀ : 1 - (freePhat L γ z ξ).re = γ / 2 * (((L : ℝ) ^ 2)⁻¹ * ∑ k, f k) := by
    have hid := (rg_parseval (fun k => ((dispersion L k : ℂ) - z)⁻¹) hnorm ξ).1
    rw [rg_freePhat_re, hid]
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
  have hcount := rg_count F hF0 (z.re / 4) δ z.re z.im (w₀ / (60 * z.im ^ 2)) hδ hη
    (by positivity) h1 h2 (by linarith) (by linarith) hLδ hLη
    (fun k₁ k₂ hk₁ hk₂ hc1 hc2 he1 he2 => by
      have hf₁ := rg_freq_natCast L k₁ hk₁
      have hf₂ := rg_freq_natCast L k₂ hk₂
      have hab : |2 * Real.cos (freq L (k₁ : ZMod L)) + 2 * Real.cos (freq L (k₂ : ZMod L)) -
          z.re| ≤ 2 * z.im := by
        rw [hf₁, hf₂, abs_le]; constructor <;> linarith
      have hpt := rg_F_point z hη ξ τ₁ τ₂ hτ₁ hτ₂ f hf (k₁ : ZMod L) (k₂ : ZMod L) hab
      rw [hf₁, hf₂] at hpt
      obtain ⟨q1, q2, q3, q4, q5⟩ := hcos _ _ hc1 hc2 he1 he2
      have hQ := rg_Q_lower _ _ τ₁ τ₂ c₀ σ hc₀ hσ q1 q2 q3 q4 q5 hτ₁π hτ₂π
      have hη2 : 0 < z.im ^ 2 := by positivity
      have hw : w₀ ≤ min 1 (4 * ((Real.cos (2 * π * k₁ / L) * (Real.cos τ₁ - 1) +
          Real.cos (2 * π * k₂ / L) * (Real.cos τ₂ - 1)) ^ 2 +
          (Real.sin (2 * π * k₁ / L) * Real.sin τ₁) ^ 2 +
          (Real.sin (2 * π * k₂ / L) * Real.sin τ₂) ^ 2) / z.im ^ 2) := by
        refine le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)
        rw [le_div_iff₀ hη2]
        rw [hττ] at hQ
        nlinarith
      have h5 := div_le_div_of_nonneg_right hw (by positivity : (0 : ℝ) ≤ 60 * z.im ^ 2)
      rw [hF]
      exact h5.trans hpt)
  have hwmin : M / 2 * min 1 (v ^ 2) ≤ w₀ := by
    refine le_min ?_ ?_
    · have k1 : min 1 (v ^ 2) ≤ 1 := min_le_left _ _
      have k2 : 0 ≤ min 1 (v ^ 2) := le_min zero_le_one (sq_nonneg _)
      nlinarith
    · have k1 : min 1 (v ^ 2) ≤ v ^ 2 := min_le_right _ _
      have := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ M / 2)
      linarith
  rw [ha₀]
  have hsumf : ∑ k, f k = (∑ k, F k) / 4 := by linarith
  rw [hsumf]
  have e : δ * M / (15360 * π ^ 2) * min 1 (v ^ 2) / m.im =
      γ / 2 * (((L : ℝ) ^ 2)⁻¹ * (δ * z.im * (L : ℝ) ^ 2 / (16 * π ^ 2) *
        ((M / 2 * min 1 (v ^ 2)) / (60 * z.im ^ 2)) / 4)) := by
    rw [hzim]
    field_simp
    ring
  have hc2 : δ * z.im * (L : ℝ) ^ 2 / (16 * π ^ 2) * ((M / 2 * min 1 (v ^ 2)) / (60 * z.im ^ 2)) ≤
      ∑ k, F k := le_trans (by gcongr) hcount
  rw [e]
  gcongr

/-- The upper bound `a₀(ξ) ≤ 4v²` of (19.3) [ts:freq], `v = |ξ|/η`, at a root `m` of the free
equation, `z = E + γm`, from (5.5) and `γ⟨|r|²⟩_L = 1`. -/
private lemma rg_upper {L : ℕ} [NeZero L] {E γ : ℝ} {m : ℂ} (hγ : 0 < γ)
    (hm : FreeRoot L E γ m) (ξ : Site L) :
    1 - (freePhat L γ ((E : ℂ) + γ * m) ξ).re ≤
      4 * (freqNorm L ξ / ((E : ℂ) + γ * m).im) ^ 2 := by
  have hη : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hnorm := rg_normalization hγ hm
  obtain ⟨z, hz⟩ : ∃ z, z = (E : ℂ) + γ * m := ⟨_, rfl⟩
  rw [← hz] at hη hnorm ⊢
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ₁ : ℝ, τ₁ = 2 * π * (ξ.1.valMinAbs : ℝ) / L := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂⟩ : ∃ τ₂ : ℝ, τ₂ = 2 * π * (ξ.2.valMinAbs : ℝ) / L := ⟨_, rfl⟩
  have hfn : freqNorm L ξ ^ 2 = τ₁ ^ 2 + τ₂ ^ 2 := by rw [hτ₁, hτ₂]; exact rg_freqNorm_sq L ξ
  have hid := (rg_parseval (fun k => ((dispersion L k : ℂ) - z)⁻¹) hnorm ξ).1
  rw [rg_freePhat_re, hid]
  have hη2 : 0 < z.im ^ 2 := by positivity
  have hk : ∀ k : Site L, Complex.normSq
      (((dispersion L (k + ξ) : ℂ) - z)⁻¹ - ((dispersion L k : ℂ) - z)⁻¹) ≤
      8 * (τ₁ ^ 2 + τ₂ ^ 2) / z.im ^ 2 * Complex.normSq (((dispersion L k : ℂ) - z)⁻¹) := by
    intro k
    rw [rg_normSq_sub z hη, rg_normSq_inv]
    obtain ⟨d, hd⟩ : ∃ d, d = dispersion L k := ⟨_, rfl⟩
    obtain ⟨d', hd'⟩ : ∃ d', d' = dispersion L (k + ξ) := ⟨_, rfl⟩
    rw [← hd, ← hd']
    have hdd : (d' - d) ^ 2 ≤ 8 * (τ₁ ^ 2 + τ₂ ^ 2) := by
      have e1 : d' = 2 * Real.cos (freq L k.1 + τ₁) + 2 * Real.cos (freq L k.2 + τ₂) := by
        rw [hd', rg_dispersion_add, ← hτ₁, ← hτ₂]; rfl
      have e0 : d = 2 * Real.cos (freq L k.1) + 2 * Real.cos (freq L k.2) := hd
      have c1 := Real.abs_cos_sub_cos_le (freq L k.1 + τ₁) (freq L k.1)
      have c2 := Real.abs_cos_sub_cos_le (freq L k.2 + τ₂) (freq L k.2)
      rw [add_sub_cancel_left] at c1 c2
      set a := Real.cos (freq L k.1 + τ₁) - Real.cos (freq L k.1)
      set b := Real.cos (freq L k.2 + τ₂) - Real.cos (freq L k.2)
      have ha2 : a ^ 2 ≤ τ₁ ^ 2 := by rw [← sq_abs a, ← sq_abs τ₁]; gcongr
      have hb2 : b ^ 2 ≤ τ₂ ^ 2 := by rw [← sq_abs b, ← sq_abs τ₂]; gcongr
      have e : d' - d = 2 * a + 2 * b := by rw [e1, e0]; ring
      rw [e]
      nlinarith [sq_nonneg (a - b)]
    have hP1 : z.im ^ 2 ≤ (d' - z.re) ^ 2 + z.im ^ 2 := by nlinarith [sq_nonneg (d' - z.re)]
    have hP2 : 0 < (d - z.re) ^ 2 + z.im ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity)]
    calc (d' - d) ^ 2 ≤ 8 * (τ₁ ^ 2 + τ₂ ^ 2) := hdd
      _ = 8 * (τ₁ ^ 2 + τ₂ ^ 2) / z.im ^ 2 * ((d - z.re) ^ 2 + z.im ^ 2)⁻¹ *
          (z.im ^ 2 * ((d - z.re) ^ 2 + z.im ^ 2)) := by field_simp
      _ ≤ 8 * (τ₁ ^ 2 + τ₂ ^ 2) / z.im ^ 2 * ((d - z.re) ^ 2 + z.im ^ 2)⁻¹ *
          (((d' - z.re) ^ 2 + z.im ^ 2) * ((d - z.re) ^ 2 + z.im ^ 2)) := by
          gcongr
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
  rw [← Finset.mul_sum] at hsum
  have hL : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹ := by positivity
  calc γ / 2 * (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq
        (((dispersion L (k + ξ) : ℂ) - z)⁻¹ - ((dispersion L k : ℂ) - z)⁻¹))
      ≤ γ / 2 * (((L : ℝ) ^ 2)⁻¹ * (8 * (τ₁ ^ 2 + τ₂ ^ 2) / z.im ^ 2 *
          ∑ k, Complex.normSq (((dispersion L k : ℂ) - z)⁻¹))) := by gcongr
    _ = 4 * (τ₁ ^ 2 + τ₂ ^ 2) / z.im ^ 2 * (γ * (((L : ℝ) ^ 2)⁻¹ *
          ∑ k, Complex.normSq (((dispersion L k : ℂ) - z)⁻¹))) := by ring
    _ = 4 * (freqNorm L ξ / z.im) ^ 2 := by rw [hnorm, div_pow, hfn]; ring

/-- The second moment of (19.3) [ts:freq]: at a root `m` of the free equation, `z = E + γm`, the
shortest lift has `Σ_x γ|F_{0x}|²|x|² ≤ 4π²/η²`. -/
private lemma rg_moment {L : ℕ} [NeZero L] {E γ : ℝ} {m : ℂ} (hγ : 0 < γ)
    (hm : FreeRoot L E γ m) :
    ∑ x : Site L, γ * ‖freeKernel L ((E : ℂ) + γ * m) 0 x‖ ^ 2 *
        ((cyclicDist x.1 0 : ℝ) ^ 2 + (cyclicDist x.2 0 : ℝ) ^ 2) ≤
      4 * π ^ 2 / ((E : ℂ) + γ * m).im ^ 2 := by
  have hη : 0 < ((E : ℂ) + γ * m).im := hm.1
  have hup := rg_upper hγ hm
  have hnorm := rg_normalization hγ hm
  set z : ℂ := (E : ℂ) + γ * m with hz
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  set P : Site L → ℝ := fun x => γ * ‖freeKernel L z 0 x‖ ^ 2 with hP
  have hP0 : ∀ x, 0 ≤ P x := fun x => by positivity
  have hre : ∀ ξ : Site L, (freePhat L γ z ξ).re = ∑ x, P x * (phase L ξ x).re := by
    intro ξ
    rw [freePhat, Complex.re_sum]
    exact Finset.sum_congr rfl fun x _ => Complex.re_ofReal_mul _ _
  have hmass : ∑ x, P x = 1 := by
    have h0 : ∀ x : Site L, (phase L 0 x).re = 1 := fun x => by simp [phase]
    have h1 := hre 0
    simp only [h0, mul_one] at h1
    rw [← h1, rg_freePhat_re]
    have h2 : ∀ k : Site L, (((dispersion L k : ℂ) - z)⁻¹ *
        (starRingEnd ℂ) (((dispersion L (k + 0) : ℂ) - z)⁻¹)).re =
        Complex.normSq (((dispersion L k : ℂ) - z)⁻¹) := by
      intro k
      rw [add_zero, Complex.mul_conj, Complex.ofReal_re]
    simp only [h2]
    exact hnorm
  have hcoord : ∀ (ξ : Site L) (d : Site L → ℕ),
      (∀ x, 8 * (d x : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ 1 - (phase L ξ x).re) →
      freqNorm L ξ ≤ 2 * π / L →
      ∑ x, P x * (d x : ℝ) ^ 2 ≤ 2 * π ^ 2 / z.im ^ 2 := by
    intro ξ d hd hξ
    have h1 : 1 - (freePhat L γ z ξ).re ≤ 4 * (freqNorm L ξ / z.im) ^ 2 := hup ξ
    have h2 : 8 / (L : ℝ) ^ 2 * ∑ x, P x * (d x : ℝ) ^ 2 ≤
        1 - (freePhat L γ z ξ).re := by
      rw [hre, ← hmass, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h3 := mul_le_mul_of_nonneg_left (hd x) (hP0 x)
      calc 8 / (L : ℝ) ^ 2 * (P x * (d x : ℝ) ^ 2)
          = P x * (8 * (d x : ℝ) ^ 2 / (L : ℝ) ^ 2) := by ring
        _ ≤ P x * (1 - (phase L ξ x).re) := h3
        _ = P x - P x * (phase L ξ x).re := by ring
    have h4 : 4 * (freqNorm L ξ / z.im) ^ 2 ≤ 4 * (2 * π / L / z.im) ^ 2 := by
      have h5 : 0 ≤ freqNorm L ξ := by unfold freqNorm; positivity
      gcongr
    have h6 := h2.trans (h1.trans h4)
    have e : 4 * (2 * π / L / z.im) ^ 2 = 8 / (L : ℝ) ^ 2 * (2 * π ^ 2 / z.im ^ 2) := by
      have h7 := hη.ne'
      have h9 := hLpos.ne'
      field_simp
      ring
    rw [e] at h6
    exact le_of_mul_le_mul_left h6 (by positivity)
  have h1 := hcoord (1, 0) (fun x => cyclicDist x.1 0) (fun x => by
    have e : phase L (1, 0) x = ZMod.stdAddChar x.1 := by
      simp only [phase, one_mul, zero_mul, AddChar.map_zero_eq_one, mul_one]
    rw [e]; exact rg_one_sub_re_char x.1) (rg_freqNorm_unit L).1
  have h2 := hcoord (0, 1) (fun x => cyclicDist x.2 0) (fun x => by
    have e : phase L (0, 1) x = ZMod.stdAddChar x.2 := by
      simp only [phase, one_mul, zero_mul, AddChar.map_zero_eq_one]
    rw [e]; exact rg_one_sub_re_char x.2) (rg_freqNorm_unit L).2
  have e : 4 * π ^ 2 / z.im ^ 2 = 2 * π ^ 2 / z.im ^ 2 + 2 * π ^ 2 / z.im ^ 2 := by ring
  have e2 : ∑ x : Site L, γ * ‖freeKernel L z 0 x‖ ^ 2 *
      ((cyclicDist x.1 0 : ℝ) ^ 2 + (cyclicDist x.2 0 : ℝ) ^ 2) =
      (∑ x, P x * (cyclicDist x.1 0 : ℝ) ^ 2) + ∑ x, P x * (cyclicDist x.2 0 : ℝ) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => mul_add _ _ _
  rw [e, e2]
  exact add_le_add h1 h2

/-- The height on the regular part: `h(E) ≤ 1 + log₊(2/e₀)` for `|E| ≥ e₀/2` and `𝔪 > 0`. -/
private lemma rg_heightFn_le {e₀ 𝔪 E : ℝ} (he₀ : 0 < e₀) (hm0 : 0 < 𝔪) (hE : e₀ / 2 ≤ |E|) :
    heightFn 𝔪 E ≤ 1 + max 0 (Real.log (2 / e₀)) := by
  rw [heightFn]
  have k : Real.log (1 / (|E| + 1 / 𝔪)) ≤ Real.log (2 / e₀) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) he₀]
    have : 0 < 1 / 𝔪 := by positivity
    linarith
  linarith [max_le_max (le_refl (0 : ℝ)) k]

/-! ### The theorem -/

/-- §19.1, regular part: the multipliers satisfy (19.3) [ts:freq] at every size. -/
theorem reg_gap (κ e₀ : ℝ) (hκ : 0 < κ ∧ κ < 4) (he₀ : 0 < e₀) :
    ∃ c C 𝔪₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, e₀ / 2 ≤ |E| → |E| ≤ 4 - κ / 2 →
      ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsGapAux L 𝔪 E m c ∧ TsGapOrig L 𝔪 E m c C := by
  obtain ⟨hκ0, hκ4⟩ := hκ
  have hpi : 0 < π := Real.pi_pos
  have hpi3 : 3 < π := Real.pi_gt_three
  obtain ⟨cr, Cr, 𝔪r, hcr, hCr, hroot⟩ := reg_root κ e₀ ⟨hκ0, hκ4⟩ he₀
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = 1 + max 0 (Real.log (2 / e₀)) := ⟨_, rfl⟩
  have hH1 : 1 ≤ H := by rw [hH]; linarith [le_max_left 0 (Real.log (2 / e₀))]
  obtain ⟨CY, hCY⟩ : ∃ CY : ℝ, CY = Cr * H := ⟨_, rfl⟩
  have hCY0 : 0 < CY := by rw [hCY]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min e₀ κ / 64 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδe : δ ≤ e₀ / 64 := by rw [hδ]; linarith [min_le_left e₀ κ]
  have hδκ : δ ≤ κ / 64 := by rw [hδ]; linarith [min_le_right e₀ κ]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = min ((e₀ / 32) ^ 2) (κ / 32) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have hM2 : M ≤ 2 := by rw [hM]; linarith [min_le_right ((e₀ / 32) ^ 2) (κ / 32)]
  obtain ⟨cA, hcA⟩ : ∃ cA : ℝ, cA = δ / (50 * π ^ 2 * CY) := ⟨_, rfl⟩
  obtain ⟨cB, hcB⟩ : ∃ cB : ℝ, cB = δ * M / (15360 * π ^ 2) := ⟨_, rfl⟩
  have hcA0 : 0 < cA := by rw [hcA]; positivity
  have hcB0 : 0 < cB := by rw [hcB]; positivity
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = min e₀ κ := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; exact lt_min he₀ hκ0
  refine ⟨min cA (min cB (cB / CY)), 4 * π ^ 2 * CY,
    max (max 𝔪r 1) (max (4 * Cr / μ) (max (CY / δ) (max (CY ^ 4) (max (8 * π / cr)
      (2 * π / δ))))),
    lt_min hcA0 (lt_min hcB0 (by positivity)), by positivity, ?_⟩
  intro 𝔪 h𝔪 L _ hLe hL4 E hE1 hE2 m hm
  have hm_r : 𝔪r ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have hm1 : 1 ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have hm2 : 4 * Cr / μ ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have hm3 : CY / δ ≤ 𝔪 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) h𝔪
  have hm4 : CY ^ 4 ≤ 𝔪 := le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) h𝔪
  have hm5 : 8 * π / cr ≤ 𝔪 := le_trans (le_trans (le_trans (le_trans (le_trans
    (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
    (le_max_right _ _)) h𝔪
  have hm6 : 2 * π / δ ≤ 𝔪 := le_trans (le_trans (le_trans (le_trans (le_trans
    (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
    (le_max_right _ _)) h𝔪
  have hm0 : 0 < 𝔪 := by linarith
  have hγ0 : (0 : ℝ) < 1 / 𝔪 := by positivity
  -- the root bounds of (19.2)
  obtain ⟨-, hR1, hR2, -, hR4, -, -⟩ := (hroot 𝔪 hm_r L hLe hL4 E hE1 hE2).2 m hm
  have hh1 := Defs_one_le_heightFn 𝔪 E
  have hhH : heightFn 𝔪 E ≤ H := hH ▸ rg_heightFn_le he₀ hm0 hE1
  have hYlo : cr ≤ m.im := by
    have := mul_le_mul_of_nonneg_left hh1 hcr.le
    linarith
  have hYhi : m.im ≤ CY := by
    have := mul_le_mul_of_nonneg_left hhH hCr.le
    rw [hCY]; linarith
  have hY0 : 0 < m.im := by linarith
  have hzeq : freeZ 𝔪 E m = (E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m := rfl
  have hηim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = m.im / 𝔪 := Defs_freeZ_im 𝔪 E m
  set z : ℂ := (E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m with hz
  have hη0 : 0 < z.im := hm.1
  -- the scales: `|α − E| ≤ C/𝔪 ≤ μ/4`, `η ≤ δ`, `ηL ≥ 8π`, `δL ≥ 2π`
  have hαE : |z.re - E| ≤ μ / 4 := by
    refine hR4.trans ?_
    rw [div_le_iff₀ hm0]
    rw [div_le_iff₀ hμ0] at hm2
    linarith
  have hμe : μ ≤ e₀ := by rw [hμ]; exact min_le_left _ _
  have hμκ : μ ≤ κ := by rw [hμ]; exact min_le_right _ _
  have hα1 : e₀ / 4 ≤ |z.re| := by
    have := abs_sub_abs_le_abs_sub E z.re
    rw [abs_sub_comm] at this
    linarith
  have hα2 : |z.re| ≤ 4 - κ / 4 := by
    have := abs_sub_abs_le_abs_sub z.re E
    linarith
  have hηδ : z.im ≤ δ := by
    rw [hηim, div_le_iff₀ hm0]
    rw [div_le_iff₀ hδ0] at hm3
    linarith [mul_comm δ 𝔪]
  have hm𝔪L : 𝔪 ≤ (L : ℝ) := by
    have : 𝔪 ≤ 𝔪 ^ 4 := by
      calc 𝔪 = 𝔪 ^ 1 := (pow_one 𝔪).symm
        _ ≤ 𝔪 ^ 4 := pow_le_pow_right₀ hm1 (by norm_num)
    linarith
  have hLδ : 4 * π ≤ 2 * δ * L := by
    rw [div_le_iff₀ hδ0] at hm6
    have := mul_le_mul_of_nonneg_left hm𝔪L hδ0.le
    linarith [mul_comm δ 𝔪]
  have hLη : 8 * π ≤ z.im * L := by
    rw [div_le_iff₀ hcr] at hm5
    have h𝔪3 : 𝔪 * 𝔪 ≤ (L : ℝ) := by
      have : 𝔪 * 𝔪 ≤ 𝔪 ^ 4 := by
        have : 𝔪 * 𝔪 = 𝔪 ^ 2 := by ring
        rw [this]; exact pow_le_pow_right₀ hm1 (by norm_num)
      linarith
    have k1 : cr / 𝔪 ≤ z.im := by
      rw [hηim]; exact div_le_div_of_nonneg_right hYlo hm0.le
    have k2 : cr / 𝔪 * (𝔪 * 𝔪) ≤ z.im * L :=
      mul_le_mul k1 h𝔪3 (by positivity) hη0.le
    have e : cr / 𝔪 * (𝔪 * 𝔪) = cr * 𝔪 := by field_simp
    linarith
  -- the shell conditions
  have hδμ : δ = μ / 64 := by rw [hδ, hμ]
  have hshell1 : -1 ≤ z.re / 4 - δ := by
    have := neg_abs_le z.re; linarith
  have hshell2 : z.re / 4 + δ ≤ 1 := by
    have := le_abs_self z.re; linarith
  have hshell3 : -1 ≤ z.re / 4 - δ - z.im / 4 := by
    have := neg_abs_le z.re; linarith
  have hshell4 : z.re / 4 + δ + z.im / 4 ≤ 1 := by
    have := le_abs_self z.re; linarith
  have hcos : ∀ p₁ p₂ : ℝ, z.re / 4 - δ ≤ Real.cos p₁ → Real.cos p₁ ≤ z.re / 4 + δ →
      z.re - z.im / 2 ≤ 2 * Real.cos p₁ + 2 * Real.cos p₂ →
      2 * Real.cos p₁ + 2 * Real.cos p₂ ≤ z.re + z.im / 2 →
      e₀ / 32 ≤ |Real.cos p₁| ∧ e₀ / 32 ≤ |Real.cos p₂| ∧ 0 ≤ Real.cos p₁ * Real.cos p₂ ∧
        κ / 32 ≤ Real.sin p₁ ^ 2 ∧ κ / 32 ≤ Real.sin p₂ ^ 2 := by
    intro p₁ p₂ c1 c2 c3 c4
    obtain ⟨k1, k2, k3, k4, k5⟩ := rg_shell_cos e₀ κ z.re δ z.im _ _ he₀ hκ0 hδ hα1 hα2 hη0
      (by linarith) c1 c2 c3 c4
    exact ⟨k1, k2, k3, rg_sin_sq p₁ κ hκ0 hκ4 k4, rg_sin_sq p₂ κ hκ0 hκ4 k5⟩
  have hMdef : min ((e₀ / 32) ^ 2) (κ / 32) = M := hM.symm
  refine ⟨fun ξ => ?_, ?_⟩
  · -- the two uniform gaps
    obtain ⟨g1, g2⟩ := rg_uniform hγ0 hm δ hδ0 hshell1 hshell2 hshell3 hshell4 hLδ hLη ξ
    have hc : min cA (min cB (cB / CY)) ≤ δ / (50 * π ^ 2 * m.im) := by
      refine (min_le_left _ _).trans ?_
      rw [hcA]
      exact div_le_div_of_nonneg_left hδ0.le (by positivity)
        (mul_le_mul_of_nonneg_left hYhi (by positivity))
    exact ⟨hc.trans g1, hc.trans g2⟩
  · unfold TsGapOrig
    refine ⟨fun ξ => ?_, ?_⟩
    · dsimp only
      rw [hzeq]
      have hlow := rg_lower hγ0 hm δ (e₀ / 32) (κ / 32) hδ0 (by positivity) (by positivity)
        (hMdef ▸ hM2) hshell1 hshell2 hshell3 hshell4 hLδ hLη hcos ξ
      rw [hMdef, ← hcB] at hlow
      have hup := rg_upper hγ0 hm ξ
      obtain ⟨v, hv⟩ : ∃ v, v = freqNorm L ξ / z.im := ⟨_, rfl⟩
      obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = 1 - (freePhat L (1 / 𝔪) z ξ).re := ⟨_, rfl⟩
      rw [← hv, ← ha₀] at hlow hup
      rw [← hv, ← ha₀]
      have hv0 : 0 ≤ v := by
        rw [hv]
        have : 0 ≤ freqNorm L ξ := by unfold freqNorm; positivity
        positivity
      have hmin0 : 0 ≤ min 1 (v ^ 2) := le_min zero_le_one (sq_nonneg v)
      refine ⟨fun h34 => ?_, ?_, ?_⟩
      · -- above `𝔪^{−3/4}` the variable `v` is at least one
        have hq : 𝔪 ^ (-(3 / 4) : ℝ) * 𝔪 = 𝔪 ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add_one hm0.ne']; norm_num
        have hCYq : CY ≤ 𝔪 ^ (1 / 4 : ℝ) := by
          have h1 : (CY ^ 4) ^ (1 / 4 : ℝ) ≤ 𝔪 ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hm4 (by norm_num)
          have h2 : (CY ^ 4) ^ (1 / 4 : ℝ) = CY := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hCY0.le]; norm_num
          linarith
        have hv1 : 1 ≤ v := by
          rw [hv, le_div_iff₀ hη0, one_mul, hηim, div_le_iff₀ hm0]
          have := mul_le_mul_of_nonneg_right h34 hm0.le
          linarith
        have hmin1 : min 1 (v ^ 2) = 1 := min_eq_left (one_le_pow₀ hv1)
        rw [hmin1, mul_one] at hlow
        have k1 : min cA (min cB (cB / CY)) ≤ cB / CY :=
          (min_le_right _ _).trans (min_le_right _ _)
        have k2 : cB / CY ≤ cB / m.im := div_le_div_of_nonneg_left hcB0.le hY0 hYhi
        linarith
      · have k1 : min cA (min cB (cB / CY)) ≤ cB := (min_le_right _ _).trans (min_le_left _ _)
        have k2 : min cA (min cB (cB / CY)) * min 1 (v ^ 2) / m.im ≤
            cB * min 1 (v ^ 2) / m.im := by gcongr
        linarith
      · have k1 : 4 * v ^ 2 ≤ 4 * π ^ 2 * CY * v ^ 2 / m.im := by
          rw [le_div_iff₀ hY0]
          have hπ2 : 1 ≤ π ^ 2 := one_le_pow₀ (by linarith)
          calc 4 * v ^ 2 * m.im ≤ 4 * v ^ 2 * CY := by gcongr
            _ = 1 * (4 * CY * v ^ 2) := by ring
            _ ≤ π ^ 2 * (4 * CY * v ^ 2) := by gcongr
            _ = 4 * π ^ 2 * CY * v ^ 2 := by ring
        linarith
    · -- the second moment
      have hmom := rg_moment hγ0 hm
      change freeStepVar L (1 / 𝔪) z ≤ 4 * π ^ 2 * CY / (m.im * z.im ^ 2)
      unfold freeStepVar
      refine hmom.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 4 * π ^ 2 * (m.im * z.im ^ 2) = (4 * π ^ 2 * z.im ^ 2) * m.im := by ring
        _ ≤ (4 * π ^ 2 * z.im ^ 2) * CY := by gcongr
        _ = 4 * π ^ 2 * CY * z.im ^ 2 := by ring

end Anderson2D.PathWarm
