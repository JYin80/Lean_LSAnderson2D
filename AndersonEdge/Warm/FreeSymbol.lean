module

public import AndersonEdge.Warm.FreeRoot

/-!
# The free multipliers at the edge, (17.4) [eq:W4]
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

/-! ### The resolvent symbol and the Parseval forms -/

/-- `d − z ≠ 0` for real `d` and `Im z > 0`. -/
private lemma freeSymbol_sub_ne (z : ℂ) (hz : 0 < z.im) (d : ℝ) : (d : ℂ) - z ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
  exact hz.ne' this

/-- `Im (d − z)⁻¹ = Im z · |(d − z)⁻¹|²` for real `d`. -/
private lemma freeSymbol_inv_im (d : ℝ) (z : ℂ) :
    (((d : ℂ) - z)⁻¹).im = z.im * Complex.normSq (((d : ℂ) - z)⁻¹) := by
  rw [Complex.normSq_inv, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg,
    div_eq_mul_inv]

/-- `|(d − z)⁻¹|² = ((d − α)² + η²)⁻¹` for `z = α + iη` and real `d`. -/
private lemma freeSymbol_normSq_inv (d : ℝ) (z : ℂ) :
    Complex.normSq (((d : ℂ) - z)⁻¹) = ((d - z.re) ^ 2 + z.im ^ 2)⁻¹ := by
  rw [Complex.normSq_inv, Complex.normSq_apply]
  simp [sq]

/-- At a root of the free equation `γ⟨|(e − z)⁻¹|²⟩_L = 1`, `z = E + γm`. -/
private lemma freeSymbol_normalization {L : ℕ} [NeZero L] {E γ : ℝ} (hγ : 0 < γ) {m : ℂ}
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
    Finset.sum_congr rfl fun k _ => freeSymbol_inv_im (dispersion L k) ((E : ℂ) + γ * m),
    ← Finset.mul_sum, mul_left_comm, hzim] at h2
  refine mul_left_cancel₀ hmpos.ne' ?_
  linear_combination (-1 : ℝ) * h2

/-- `Re P̂₀(ξ) = γ⟨Re (r \bar{r(· + ξ)})⟩_L` with `r = (e − z)⁻¹`. -/
private lemma freeSymbol_freePhat_re (L : ℕ) [NeZero L] (γ : ℝ) (z : ℂ) (ξ : Site L) :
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

/-- `Re Q̂₀(ξ) = γ⟨Re (r r(· + ξ))⟩_L` with `r = (e − z)⁻¹`. -/
private lemma freeSymbol_freeQhat_re (L : ℕ) [NeZero L] (γ : ℝ) (z : ℂ) (ξ : Site L) :
    (freeQhat L γ z ξ).re = γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      (((dispersion L k : ℂ) - z)⁻¹ * ((dispersion L (k + ξ) : ℂ) - z)⁻¹).re) := by
  have h : freeQhat L γ z ξ = (γ : ℂ) * ((((((L : ℝ) ^ 2)⁻¹ : ℝ)) : ℂ) * ∑ k : Site L,
      ((dispersion L k : ℂ) - z)⁻¹ * ((dispersion L (k + ξ) : ℂ) - z)⁻¹) := by
    have hc : ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = ((L : ℂ) ^ 2)⁻¹ := by simp
    rw [hc, ← sum_freeKernel_sq_phase, freeQhat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc]
  rw [h, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]

/-- The three Parseval forms of the free multipliers, for a function `r` on the grid with
`γ⟨|r|²⟩_L = 1`. -/
private lemma freeSymbol_parseval {L : ℕ} [NeZero L] (r : Site L → ℂ) {γ : ℝ}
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
private lemma freeSymbol_cyclicDist_zero {L : ℕ} [NeZero L] (j : ZMod L) :
    cyclicDist j 0 = j.valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, sub_zero, zero_sub, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The square of the periodic distance to `0`. -/
private lemma freeSymbol_cyclicDist_sq {L : ℕ} [NeZero L] (j : ZMod L) :
    (cyclicDist j 0 : ℝ) ^ 2 = (j.valMinAbs : ℝ) ^ 2 := by
  rw [freeSymbol_cyclicDist_zero, Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- A shift of the frequency index by `ξ` moves the grid point by the principal representative
of `ξ`, up to periods. -/
private lemma freeSymbol_dispersion_add (L : ℕ) [NeZero L] (k ξ : Site L) :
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
private lemma freeSymbol_freqNorm_sq (L : ℕ) [NeZero L] (ξ : Site L) :
    freqNorm L ξ ^ 2 = (2 * π * (ξ.1.valMinAbs : ℝ) / L) ^ 2 +
      (2 * π * (ξ.2.valMinAbs : ℝ) / L) ^ 2 := by
  rw [freqNorm, mul_pow, Real.sq_sqrt (by positivity), freeSymbol_cyclicDist_sq,
    freeSymbol_cyclicDist_sq]
  ring

/-- `1 − cos t ≥ 2t²/π²` at the grid point of `j`, in the periodic distance. -/
private lemma freeSymbol_one_sub_re_char {L : ℕ} [NeZero L] (j : ZMod L) :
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
    rw [freeSymbol_cyclicDist_sq, ← hv, ht]
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [hre]
  linarith

/-- The two unit frequencies `(1, 0)` and `(0, 1)` have `|ξ| ≤ 2π/L`. -/
private lemma freeSymbol_freqNorm_unit (L : ℕ) [NeZero L] :
    freqNorm L ((1, 0) : Site L) ≤ 2 * π / L ∧ freqNorm L ((0, 1) : Site L) ≤ 2 * π / L := by
  have h1 : (cyclicDist (1 : ZMod L) 0 : ℝ) ≤ 1 := by
    have : cyclicDist (1 : ZMod L) 0 ≤ 1 := by
      rw [freeSymbol_cyclicDist_zero, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one_eq_one_mod]
      exact (min_le_left _ _).trans (Nat.mod_le _ _)
    exact_mod_cast this
  have h0 : (cyclicDist (0 : ZMod L) 0 : ℝ) = 0 := by
    rw [freeSymbol_cyclicDist_zero, ZMod.valMinAbs_zero]; simp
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
private lemma freeSymbol_tau_abs {L : ℕ} [NeZero L] (j : ZMod L) :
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
private lemma freeSymbol_cos_freq_neg (L : ℕ) [NeZero L] (j : ZMod L) (t : ℝ) :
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
private lemma freeSymbol_cos_freq_neg0 (L : ℕ) [NeZero L] (j : ZMod L) :
    Real.cos (freq L (-j)) = Real.cos (freq L j) := by
  have h := freeSymbol_cos_freq_neg L j 0
  rwa [add_zero, add_zero, Real.cos_neg] at h

/-- `|(d' − z)⁻¹ − (d − z)⁻¹|² = (d' − d)² |(d' − z)⁻¹|² |(d − z)⁻¹|²` for real `d, d'`. -/
private lemma freeSymbol_normSq_sub (z : ℂ) (hη : 0 < z.im) (d d' : ℝ) :
    Complex.normSq (((d' : ℂ) - z)⁻¹ - ((d : ℂ) - z)⁻¹) =
      (d' - d) ^ 2 / (((d' - z.re) ^ 2 + z.im ^ 2) * ((d - z.re) ^ 2 + z.im ^ 2)) := by
  have hn : ∀ x : ℝ, Complex.normSq ((x : ℂ) - z) = (x - z.re) ^ 2 + z.im ^ 2 := by
    intro x
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    ring
  have e : ((d' : ℂ) - z)⁻¹ - ((d : ℂ) - z)⁻¹ =
      ((d - d' : ℝ) : ℂ) / (((d' : ℂ) - z) * ((d : ℂ) - z)) := by
    rw [inv_sub_inv (freeSymbol_sub_ne z hη d') (freeSymbol_sub_ne z hη d)]; push_cast; ring
  rw [e, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal, hn, hn]
  ring

/-- `|(d' − z)⁻¹ − (d − z)⁻¹|² ≥ min(1, (d' − d)²/η²)/(60η²)` when `|d − α| ≤ 2η`. -/
private lemma freeSymbol_pair (z : ℂ) (hη : 0 < z.im) (d d' : ℝ) (hd : |d - z.re| ≤ 2 * z.im) :
    min 1 ((d' - d) ^ 2 / z.im ^ 2) / (60 * z.im ^ 2) ≤
      Complex.normSq (((d' : ℂ) - z)⁻¹ - ((d : ℂ) - z)⁻¹) := by
  rw [freeSymbol_normSq_sub z hη]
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

/-- The four sign choices `(±p₁, ±p₂)`: the squared differences `e(p + ξ) − e(p)` sum to
`16(a² + b₁² + b₂²)`, with the constant coefficient `a` and the two sine coefficients. -/
private lemma freeSymbol_four_signs (p₁ p₂ τ₁ τ₂ : ℝ) :
    (2 * Real.cos (p₁ + τ₁) + 2 * Real.cos (p₂ + τ₂) - (2 * Real.cos p₁ + 2 * Real.cos p₂)) ^ 2 +
    (2 * Real.cos (-p₁ + τ₁) + 2 * Real.cos (p₂ + τ₂) - (2 * Real.cos p₁ + 2 * Real.cos p₂)) ^ 2 +
    (2 * Real.cos (p₁ + τ₁) + 2 * Real.cos (-p₂ + τ₂) - (2 * Real.cos p₁ + 2 * Real.cos p₂)) ^ 2 +
    (2 * Real.cos (-p₁ + τ₁) + 2 * Real.cos (-p₂ + τ₂) -
      (2 * Real.cos p₁ + 2 * Real.cos p₂)) ^ 2 =
    16 * ((Real.cos p₁ * (Real.cos τ₁ - 1) + Real.cos p₂ * (Real.cos τ₂ - 1)) ^ 2 +
      (Real.sin p₁ * Real.sin τ₁) ^ 2 + (Real.sin p₂ * Real.sin τ₂) ^ 2) := by
  simp only [Real.cos_add, Real.cos_neg, Real.sin_neg]
  ring

/-! ### The eight symmetries of the dispersion -/

/-- `Σ min(1, xᵢ) ≥ min(1, Σ xᵢ)` for two nonnegative terms. -/
private lemma freeSymbol_min_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min 1 (x + y) ≤ min 1 x + min 1 y := by
  have h1 : 0 ≤ min 1 x := le_min zero_le_one hx
  have h2 : 0 ≤ min 1 y := le_min zero_le_one hy
  rcases le_total 1 x with h | h
  · rw [min_eq_left h]; linarith [min_le_left 1 (x + y)]
  rcases le_total 1 y with h' | h'
  · rw [min_eq_left h']; linarith [min_le_left 1 (x + y)]
  · rw [min_eq_right h, min_eq_right h']; exact min_le_right _ _

/-- The sum of a function over the eight images `(±a, ±b)`, `(±b, ±a)` of a grid point. -/
def freeSymbol_orb {L : ℕ} (F : Site L → ℝ) (k : Site L) : ℝ :=
  (((F (k.1, k.2) + F (-k.1, k.2)) + (F (k.1, -k.2) + F (-k.1, -k.2))) +
    ((F (k.2, k.1) + F (-k.2, k.1)) + (F (k.2, -k.1) + F (-k.2, -k.1))))

/-- The eight symmetries preserve the sum over the grid. -/
private lemma freeSymbol_sum_orb {L : ℕ} [NeZero L] (F : Site L → ℝ) :
    ∑ k, freeSymbol_orb F k = 8 * ∑ k, F k := by
  have e : ∀ σ : Site L ≃ Site L, ∑ k, F (σ k) = ∑ k, F k := fun σ => Equiv.sum_comp σ F
  let n : ZMod L ≃ ZMod L := Equiv.neg _
  let i : ZMod L ≃ ZMod L := Equiv.refl _
  have h1 : ∑ k : Site L, F (k.1, k.2) = ∑ k, F k := rfl
  have h2 : ∑ k : Site L, F (-k.1, k.2) = ∑ k, F k := e (n.prodCongr i)
  have h3 : ∑ k : Site L, F (k.1, -k.2) = ∑ k, F k := e (i.prodCongr n)
  have h4 : ∑ k : Site L, F (-k.1, -k.2) = ∑ k, F k := e (n.prodCongr n)
  have h5 : ∑ k : Site L, F (k.2, k.1) = ∑ k, F k := e (Equiv.prodComm _ _)
  have h6 : ∑ k : Site L, F (-k.2, k.1) = ∑ k, F k :=
    e ((Equiv.prodComm _ _).trans (n.prodCongr i))
  have h7 : ∑ k : Site L, F (k.2, -k.1) = ∑ k, F k :=
    e ((Equiv.prodComm _ _).trans (i.prodCongr n))
  have h8 : ∑ k : Site L, F (-k.2, -k.1) = ∑ k, F k :=
    e ((Equiv.prodComm _ _).trans (n.prodCongr n))
  simp only [freeSymbol_orb, Finset.sum_add_distrib, h1, h2, h3, h4, h5, h6, h7, h8]
  ring

/-- The lower bound of the squared differences over the eight symmetries: with `cᵢ = cos pᵢ`,
`wᵢ = 1 − cos τᵢ` and `Ω = 4 − 2c₁ − 2c₂ ∈ [h/2, 3]`. -/
private lemma freeSymbol_bracket {c₁ c₂ w₁ w₂ h : ℝ} (hc₁ : c₁ ≤ 1) (hc₂ : c₂ ≤ 1)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₁' : w₁ ≤ 2) (hw₂' : w₂ ≤ 2) (hh : 0 ≤ h) (hh2 : h ≤ 2)
    (hlo : h ≤ 2 * (4 - 2 * c₁ - 2 * c₂)) (hhi : 4 - 2 * c₁ - 2 * c₂ ≤ 3) :
    h * (w₁ + w₂) / 16 ≤ (c₁ * w₁ + c₂ * w₂) ^ 2 + (c₂ * w₁ + c₁ * w₂) ^ 2 +
      (2 - c₁ ^ 2 - c₂ ^ 2) * (w₁ * (2 - w₁) + w₂ * (2 - w₂)) := by
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = 4 - 2 * c₁ - 2 * c₂ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = w₁ + w₂ := ⟨_, rfl⟩
  rw [← hΩ] at hlo hhi
  have hW0 : 0 ≤ W := by rw [hW]; linarith
  have hS : Ω / 4 ≤ 2 - c₁ ^ 2 - c₂ ^ 2 := by
    have h1 : 0 ≤ (1 - c₁) * (1 - c₂) := mul_nonneg (by linarith) (by linarith)
    have h2 : 2 - c₁ ^ 2 - c₂ ^ 2 = Ω - Ω ^ 2 / 4 + 2 * ((1 - c₁) * (1 - c₂)) := by rw [hΩ]; ring
    have h3 : 0 ≤ Ω * (3 - Ω) := mul_nonneg (by linarith) (by linarith)
    rw [h2]
    linarith [show Ω * (3 - Ω) = 3 * Ω - Ω ^ 2 by ring]
  have hS0 : 0 ≤ 2 - c₁ ^ 2 - c₂ ^ 2 := le_trans (by linarith) hS
  have hT1 : 0 ≤ w₁ * (2 - w₁) := mul_nonneg hw₁ (by linarith)
  have hT2 : 0 ≤ w₂ * (2 - w₂) := mul_nonneg hw₂ (by linarith)
  have hA : W ^ 2 / 8 ≤ (c₁ * w₁ + c₂ * w₂) ^ 2 + (c₂ * w₁ + c₁ * w₂) ^ 2 := by
    have h1 : (c₁ * w₁ + c₂ * w₂) + (c₂ * w₁ + c₁ * w₂) = (2 - Ω / 2) * W := by
      rw [hΩ, hW]; ring
    have h2 : 1 / 2 * W ≤ (2 - Ω / 2) * W := mul_le_mul_of_nonneg_right (by linarith) hW0
    have h3 : (1 / 2 * W) ^ 2 ≤ ((2 - Ω / 2) * W) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    rw [← h1] at h3
    nlinarith [sq_nonneg ((c₁ * w₁ + c₂ * w₂) - (c₂ * w₁ + c₁ * w₂))]
  rw [← hW]
  by_cases hc : w₁ ≤ 1 ∧ w₂ ≤ 1
  · have hT : W ≤ w₁ * (2 - w₁) + w₂ * (2 - w₂) := by
      rw [hW]; nlinarith [mul_nonneg hw₁ (sub_nonneg.2 hc.1), mul_nonneg hw₂ (sub_nonneg.2 hc.2)]
    have h1 := mul_le_mul hS hT hW0 hS0
    have h2 : h * W ≤ 2 * Ω * W := mul_le_mul_of_nonneg_right hlo hW0
    nlinarith [mul_nonneg hh hW0, sq_nonneg W]
  · have hW1 : 1 ≤ W := by
      rw [not_and_or, not_le, not_le] at hc
      rcases hc with hc | hc <;> linarith
    have h1 : 0 ≤ (2 - c₁ ^ 2 - c₂ ^ 2) * (w₁ * (2 - w₁) + w₂ * (2 - w₂)) :=
      mul_nonneg hS0 (add_nonneg hT1 hT2)
    have h2 : h * W ≤ 2 * W := mul_le_mul_of_nonneg_right hh2 hW0
    nlinarith

/-- The dispersion at a shifted grid point. -/
private lemma freeSymbol_shift {L : ℕ} [NeZero L] {ξ : Site L} {τ₁ τ₂ : ℝ}
    (hτ₁ : τ₁ = 2 * π * (ξ.1.valMinAbs : ℝ) / L) (hτ₂ : τ₂ = 2 * π * (ξ.2.valMinAbs : ℝ) / L)
    (a b : ZMod L) : dispersion L ((a, b) + ξ) =
      2 * Real.cos (freq L a + τ₁) + 2 * Real.cos (freq L b + τ₂) := by
  rw [freeSymbol_dispersion_add, hτ₁, hτ₂]; rfl

/-- `1 − cos τ ≥ 2τ²/π²` for `|τ| ≤ π`. -/
private lemma freeSymbol_one_sub_cos {τ : ℝ} (h : |τ| ≤ π) :
    2 / π ^ 2 * τ ^ 2 ≤ 1 - Real.cos τ := by
  linarith [Real.cos_le_one_sub_mul_cos_sq h]

/-- Over the eight images of a grid point with `4 − e ∈ [h/2, 3]` the squared differences
`(e(k + ξ) − e(k))²` sum to at least `2h|ξ|²/π²`. -/
private lemma freeSymbol_orb_sq {L : ℕ} [NeZero L] (ξ k : Site L) {h : ℝ} (hh : 0 ≤ h)
    (hh2 : h ≤ 2) (hlo : h ≤ 2 * (4 - dispersion L k)) (hhi : 4 - dispersion L k ≤ 3) :
    2 * h * freqNorm L ξ ^ 2 / π ^ 2 ≤
      freeSymbol_orb (fun k => (dispersion L (k + ξ) - dispersion L k) ^ 2) k := by
  obtain ⟨a, b⟩ := k
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ₁ : ℝ, τ₁ = 2 * π * (ξ.1.valMinAbs : ℝ) / L := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂⟩ : ∃ τ₂ : ℝ, τ₂ = 2 * π * (ξ.2.valMinAbs : ℝ) / L := ⟨_, rfl⟩
  have hfn : freqNorm L ξ ^ 2 = τ₁ ^ 2 + τ₂ ^ 2 := by
    rw [hτ₁, hτ₂]; exact freeSymbol_freqNorm_sq L ξ
  have hτ₁π : |τ₁| ≤ π := by rw [hτ₁]; exact freeSymbol_tau_abs ξ.1
  have hτ₂π : |τ₂| ≤ π := by rw [hτ₂]; exact freeSymbol_tau_abs ξ.2
  have h0 : ∀ a b : ZMod L, dispersion L (a, b) =
      2 * Real.cos (freq L a) + 2 * Real.cos (freq L b) := fun a b => rfl
  simp only [h0] at hlo hhi
  have w1 := freeSymbol_one_sub_cos hτ₁π
  have w2 := freeSymbol_one_sub_cos hτ₂π
  have hbr := freeSymbol_bracket (c₁ := Real.cos (freq L a)) (c₂ := Real.cos (freq L b))
    (w₁ := 1 - Real.cos τ₁) (w₂ := 1 - Real.cos τ₂) (h := h) (Real.cos_le_one _)
    (Real.cos_le_one _) (by linarith [Real.cos_le_one τ₁]) (by linarith [Real.cos_le_one τ₂])
    (by linarith [Real.neg_one_le_cos τ₁]) (by linarith [Real.neg_one_le_cos τ₂]) hh hh2
    (by linarith) (by linarith)
  have i1 := freeSymbol_four_signs (freq L a) (freq L b) τ₁ τ₂
  have i2 := freeSymbol_four_signs (freq L b) (freq L a) τ₁ τ₂
  simp only [freeSymbol_orb, freeSymbol_shift hτ₁ hτ₂, h0, freeSymbol_cos_freq_neg,
    freeSymbol_cos_freq_neg0]
  have s1 := Real.sin_sq_add_cos_sq (freq L a)
  have s2 := Real.sin_sq_add_cos_sq (freq L b)
  have s3 := Real.sin_sq_add_cos_sq τ₁
  have s4 := Real.sin_sq_add_cos_sq τ₂
  have hW : h * (2 / π ^ 2 * τ₁ ^ 2 + 2 / π ^ 2 * τ₂ ^ 2) ≤
      h * ((1 - Real.cos τ₁) + (1 - Real.cos τ₂)) := mul_le_mul_of_nonneg_left (by linarith) hh
  have e1 : 2 * h * freqNorm L ξ ^ 2 / π ^ 2 =
      h * (2 / π ^ 2 * τ₁ ^ 2 + 2 / π ^ 2 * τ₂ ^ 2) := by rw [hfn]; ring
  have e2 : (2 - Real.cos (freq L a) ^ 2 - Real.cos (freq L b) ^ 2) *
      ((1 - Real.cos τ₁) * (2 - (1 - Real.cos τ₁)) + (1 - Real.cos τ₂) * (2 - (1 - Real.cos τ₂))) =
      (Real.sin (freq L a) * Real.sin τ₁) ^ 2 + (Real.sin (freq L b) * Real.sin τ₂) ^ 2 +
      ((Real.sin (freq L b) * Real.sin τ₁) ^ 2 + (Real.sin (freq L a) * Real.sin τ₂) ^ 2) := by
    have f1 : Real.sin (freq L a) ^ 2 = 1 - Real.cos (freq L a) ^ 2 := by linarith
    have f2 : Real.sin (freq L b) ^ 2 = 1 - Real.cos (freq L b) ^ 2 := by linarith
    have f3 : Real.sin τ₁ ^ 2 = 1 - Real.cos τ₁ ^ 2 := by linarith
    have f4 : Real.sin τ₂ ^ 2 = 1 - Real.cos τ₂ ^ 2 := by linarith
    simp only [mul_pow, f1, f2, f3, f4]
    ring
  rw [e1]
  rw [e2] at hbr
  refine hW.trans ?_
  linarith

/-! ### The bounds at a root with given scales -/

/-- The lower bound of `Σ|r(k + ξ) − r(k)|²` over the eight images of one grid point, in terms of
`(Im r)²`, for `4η ≤ h = 4 − α ≤ 2`. -/
private lemma freeSymbol_orb_lower {L : ℕ} [NeZero L] {z : ℂ} (hη : 0 < z.im)
    (hηh : 4 * z.im ≤ 4 - z.re) (hh2 : 4 - z.re ≤ 2) (ξ k : Site L) :
    min 1 (2 * (4 - z.re) * freqNorm L ξ ^ 2 / π ^ 2 / z.im ^ 2) / 60 *
        ((((dispersion L k : ℂ) - z)⁻¹).im ^ 2 -
          Complex.normSq (((dispersion L k : ℂ) - z)⁻¹) / 5) ≤
      freeSymbol_orb (fun k => Complex.normSq
        (((dispersion L (k + ξ) : ℂ) - z)⁻¹ - ((dispersion L k : ℂ) - z)⁻¹)) k := by
  have hη2 : 0 < z.im ^ 2 := by positivity
  have hh : 0 ≤ 4 - z.re := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min 1 (2 * (4 - z.re) * freqNorm L ξ ^ 2 / π ^ 2 / z.im ^ 2) :=
    ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact le_min zero_le_one (by positivity)
  rw [← hκ, freeSymbol_inv_im, freeSymbol_normSq_inv]
  obtain ⟨D, hD⟩ : ∃ D, D = (dispersion L k - z.re) ^ 2 + z.im ^ 2 := ⟨_, rfl⟩
  have hD1 : z.im ^ 2 ≤ D := by rw [hD]; linarith [sq_nonneg (dispersion L k - z.re)]
  have hD0 : 0 < D := hη2.trans_le hD1
  rw [← hD]
  have hn1 : z.im ^ 2 * D⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hD0]; exact hD1
  have hn0 : 0 < D⁻¹ := inv_pos.2 hD0
  by_cases hS : |dispersion L k - z.re| ≤ 2 * z.im
  · -- on the shell
    have hS' := abs_le.1 hS
    have hsq := freeSymbol_orb_sq ξ k hh hh2 (by linarith) (by linarith)
    have hinv : ∀ a b : ZMod L, (a, b) = k ∨ (-a, b) = k ∨ (a, -b) = k ∨ (-a, -b) = k ∨
        (b, a) = k ∨ (b, -a) = k ∨ (-b, a) = k ∨ (-b, -a) = k →
        dispersion L (a, b) = dispersion L k := by
      have h0 : ∀ a b : ZMod L, dispersion L (a, b) =
        2 * Real.cos (freq L a) + 2 * Real.cos (freq L b) := fun a b => rfl
      rintro a b (h | h | h | h | h | h | h | h) <;> rw [← h] <;>
        simp only [h0, freeSymbol_cos_freq_neg0] <;> ring
    have hF : ∀ k' : Site L, dispersion L k' = dispersion L k →
        min 1 ((dispersion L (k' + ξ) - dispersion L k') ^ 2 / z.im ^ 2) / (60 * z.im ^ 2) ≤
        Complex.normSq (((dispersion L (k' + ξ) : ℂ) - z)⁻¹ - ((dispersion L k' : ℂ) - z)⁻¹) :=
      fun k' hk' => freeSymbol_pair z hη _ _ (by rw [hk']; exact hS)
    obtain ⟨a, b⟩ := k
    have k1 := hF (a, b) rfl
    have k2 := hF (-a, b) (hinv _ _ (by simp))
    have k3 := hF (a, -b) (hinv _ _ (by simp))
    have k4 := hF (-a, -b) (hinv _ _ (by simp))
    have k5 := hF (b, a) (hinv _ _ (by simp))
    have k6 := hF (-b, a) (hinv _ _ (by simp))
    have k7 := hF (b, -a) (hinv _ _ (by simp))
    have k8 := hF (-b, -a) (hinv _ _ (by simp))
    have hm : κ ≤ freeSymbol_orb
        (fun k => min 1 ((dispersion L (k + ξ) - dispersion L k) ^ 2 / z.im ^ 2)) (a, b) := by
      rw [hκ]
      refine (min_le_min_left 1 (div_le_div_of_nonneg_right hsq hη2.le)).trans ?_
      simp only [freeSymbol_orb, add_div]
      have p : ∀ x : ℝ, 0 ≤ x ^ 2 / z.im ^ 2 := fun x => by positivity
      refine (freeSymbol_min_add ?_ ?_).trans (add_le_add ?_ ?_)
      · exact add_nonneg (add_nonneg (p _) (p _)) (add_nonneg (p _) (p _))
      · exact add_nonneg (add_nonneg (p _) (p _)) (add_nonneg (p _) (p _))
      all_goals
        refine (freeSymbol_min_add (add_nonneg (p _) (p _)) (add_nonneg (p _) (p _))).trans
          (add_le_add ?_ ?_)
        · exact freeSymbol_min_add (p _) (p _)
        · exact freeSymbol_min_add (p _) (p _)
    have hm' := div_le_div_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ 60 * z.im ^ 2)
    have hl : κ / 60 * ((z.im * D⁻¹) ^ 2 - D⁻¹ / 5) ≤ κ / (60 * z.im ^ 2) := by
      have h1 : (z.im * D⁻¹) ^ 2 ≤ (z.im ^ 2)⁻¹ := by
        rw [← div_le_one₀ (inv_pos.2 hη2), div_inv_eq_mul]
        calc (z.im * D⁻¹) ^ 2 * z.im ^ 2 = (z.im ^ 2 * D⁻¹) ^ 2 := by ring
          _ ≤ 1 := pow_le_one₀ (by positivity) hn1
      calc κ / 60 * ((z.im * D⁻¹) ^ 2 - D⁻¹ / 5) ≤ κ / 60 * (z.im ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = κ / (60 * z.im ^ 2) := by field_simp
    refine hl.trans (hm'.trans ?_)
    simp only [freeSymbol_orb, add_div] at *
    linarith
  · -- off the shell
    have h1 : 5 * z.im ^ 2 ≤ D := by
      rw [hD]
      have h2 := pow_le_pow_left₀ (by positivity) (not_le.1 hS).le 2
      rw [sq_abs] at h2
      linarith [show (2 * z.im) ^ 2 = 4 * z.im ^ 2 by ring]
    have h2 : z.im ^ 2 * D⁻¹ ≤ 1 / 5 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hD0]; linarith
    have h3 : (z.im * D⁻¹) ^ 2 - D⁻¹ / 5 ≤ 0 := by
      have := mul_le_mul_of_nonneg_right h2 hn0.le
      linarith [show (z.im * D⁻¹) ^ 2 = z.im ^ 2 * D⁻¹ * D⁻¹ by ring]
    refine (mul_nonpos_of_nonneg_of_nonpos (by positivity) h3).trans ?_
    simp only [freeSymbol_orb]
    have p : ∀ w : ℂ, 0 ≤ Complex.normSq w := Complex.normSq_nonneg
    exact add_nonneg (add_nonneg (add_nonneg (p _) (p _)) (add_nonneg (p _) (p _)))
      (add_nonneg (add_nonneg (p _) (p _)) (add_nonneg (p _) (p _)))

/-- The mass of `(Im r)²`: `γ⟨(Im r)²⟩ = (1 − Re Q̂₀(0))/2` when `γ⟨|r|²⟩ = 1` (§17.2). -/
private lemma freeSymbol_im_mass {L : ℕ} [NeZero L] {γ : ℝ} {z : ℂ}
    (hn : γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      Complex.normSq (((dispersion L k : ℂ) - z)⁻¹)) = 1) :
    γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L, (((dispersion L k : ℂ) - z)⁻¹).im ^ 2) =
      (1 - (freeQhat L γ z 0).re) / 2 := by
  have h1 : ∀ k : Site L, (((dispersion L k : ℂ) - z)⁻¹).im ^ 2 =
      Complex.normSq (((dispersion L k : ℂ) - z)⁻¹) / 2 -
        (((dispersion L k : ℂ) - z)⁻¹ * ((dispersion L (k + 0) : ℂ) - z)⁻¹).re / 2 := by
    intro k
    rw [add_zero, Complex.mul_re, Complex.normSq_apply]
    ring
  rw [freeSymbol_freeQhat_re]
  simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_div]
  linear_combination (1 / 2 : ℝ) * hn

/-- The gaps at a root with `Re Q̂₀(0) ≤ 1/10`: both are at least `γ⟨(Im r)²⟩ ≥ 9/20`. -/
private lemma freeSymbol_gap_of {L : ℕ} [NeZero L] {γ : ℝ} {z : ℂ} (hγ : 0 < γ) (hη : 0 < z.im)
    (hn : γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      Complex.normSq (((dispersion L k : ℂ) - z)⁻¹)) = 1)
    (hq : (freeQhat L γ z 0).re ≤ 1 / 10) (ξ : Site L) :
    1 / 4 ≤ 1 - (freeQhat L γ z ξ).re ∧ 1 / 4 ≤ 1 + (freePhat L γ z ξ).re := by
  have hmass := freeSymbol_im_mass hn
  obtain ⟨-, hP, hQ⟩ := freeSymbol_parseval (fun k => ((dispersion L k : ℂ) - z)⁻¹) hn ξ
  rw [freeSymbol_freeQhat_re, freeSymbol_freePhat_re, hP, hQ]
  obtain ⟨r, hr⟩ : ∃ r : Site L → ℂ, r = fun k => ((dispersion L k : ℂ) - z)⁻¹ := ⟨_, rfl⟩
  have hr0 : ∀ k, 0 ≤ (r k).im := fun k => by
    rw [hr]; simp only [freeSymbol_inv_im]; exact mul_nonneg hη.le (Complex.normSq_nonneg _)
  have hrk : ∀ k, ((dispersion L k : ℂ) - z)⁻¹ = r k := fun k => by rw [hr]
  simp only [hrk] at hmass ⊢
  have hshift : ∑ k, (r (k + ξ)).im ^ 2 = ∑ k, (r k).im ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight ξ) _ _ fun k => by rw [Equiv.coe_addRight]
  have key : ∀ g : Site L → ℂ, (∀ k, (r k).im ^ 2 + (r (k + ξ)).im ^ 2 ≤ Complex.normSq (g k)) →
      1 / 4 ≤ γ / 2 * (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq (g k)) := by
    intro g hg
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hg k
    rw [Finset.sum_add_distrib, hshift] at h1
    have hc : 0 ≤ γ / 2 * ((L : ℝ) ^ 2)⁻¹ := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hc
    linarith
  have hsq : ∀ (w : ℂ) (a b : ℝ), 0 ≤ a → 0 ≤ b → w.im = a + b →
      a ^ 2 + b ^ 2 ≤ Complex.normSq w := fun w a b ha hb hw => by
    rw [Complex.normSq_apply, hw]
    nlinarith [mul_nonneg ha hb, mul_self_nonneg w.re]
  constructor
  · exact key (fun k => r k - (starRingEnd ℂ) (r (k + ξ))) fun k =>
      hsq _ _ _ (hr0 k) (hr0 _) (by simp)
  · exact key (fun k => r k + r (k + ξ)) fun k => hsq _ _ _ (hr0 k) (hr0 _) (by simp)

/-- The lower bound `a₀(ξ) ≥ min(1, 2h|ξ|²/(π²η²))/3840` at a root, `h = 4 − Re z₀`. -/
private lemma freeSymbol_lower_of {L : ℕ} [NeZero L] {γ : ℝ} {z : ℂ} (hγ : 0 < γ)
    (hη : 0 < z.im) (hηh : 4 * z.im ≤ 4 - z.re) (hh2 : 4 - z.re ≤ 2)
    (hn : γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      Complex.normSq (((dispersion L k : ℂ) - z)⁻¹)) = 1)
    (hq : (freeQhat L γ z 0).re ≤ 1 / 10) (ξ : Site L) :
    min 1 (2 * (4 - z.re) * freqNorm L ξ ^ 2 / π ^ 2 / z.im ^ 2) / 3840 ≤
      1 - (freePhat L γ z ξ).re := by
  have hmass := freeSymbol_im_mass hn
  have hP := (freeSymbol_parseval (fun k => ((dispersion L k : ℂ) - z)⁻¹) hn ξ).1
  rw [freeSymbol_freePhat_re, hP]
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    freeSymbol_orb_lower (L := L) hη hηh hh2 ξ k
  rw [freeSymbol_sum_orb, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div] at h1
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min 1 (2 * (4 - z.re) * freqNorm L ξ ^ 2 / π ^ 2 / z.im ^ 2) :=
    ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    have hh : 0 ≤ 4 - z.re := by linarith
    rw [hκ]; exact le_min zero_le_one (by positivity)
  rw [← hκ] at h1 ⊢
  have hc : 0 ≤ γ * ((L : ℝ) ^ 2)⁻¹ := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hc
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ k : Site L, (((dispersion L k : ℂ) - z)⁻¹).im ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ k : Site L, Complex.normSq (((dispersion L k : ℂ) - z)⁻¹) :=
    ⟨_, rfl⟩
  rw [← hA, ← hN] at h2
  rw [← hA] at hmass
  rw [← hN] at hn
  have h3 : γ * ((L : ℝ) ^ 2)⁻¹ * (κ / 60 * (A - N / 5)) =
      κ / 60 * ((1 - (freeQhat L γ z 0).re) / 2 - 1 / 5) := by
    rw [← hmass]
    linear_combination (-(κ / 300) : ℝ) * hn
  rw [h3] at h2
  have h4 : κ / 60 * (1 / 4) ≤ κ / 60 * ((1 - (freeQhat L γ z 0).re) / 2 - 1 / 5) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- `(e(k + ξ) − e(k))² ≤ 8|ξ|²(4 − e(k)) + 2|ξ|⁴`. -/
private lemma freeSymbol_diff_sq {L : ℕ} [NeZero L] (ξ k : Site L) :
    (dispersion L (k + ξ) - dispersion L k) ^ 2 ≤
      8 * freqNorm L ξ ^ 2 * (4 - dispersion L k) + 2 * (freqNorm L ξ ^ 2) ^ 2 := by
  obtain ⟨a, b⟩ := k
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ₁ : ℝ, τ₁ = 2 * π * (ξ.1.valMinAbs : ℝ) / L := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂⟩ : ∃ τ₂ : ℝ, τ₂ = 2 * π * (ξ.2.valMinAbs : ℝ) / L := ⟨_, rfl⟩
  have hfn : freqNorm L ξ ^ 2 = τ₁ ^ 2 + τ₂ ^ 2 := by
    rw [hτ₁, hτ₂]; exact freeSymbol_freqNorm_sq L ξ
  have h0 : dispersion L (a, b) = 2 * Real.cos (freq L a) + 2 * Real.cos (freq L b) := rfl
  rw [freeSymbol_shift hτ₁ hτ₂, h0, hfn, Real.cos_add, Real.cos_add]
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = Real.cos (freq L a) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = Real.cos (freq L b) := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ c, c = Real.sin (freq L a) := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ c, c = Real.sin (freq L b) := ⟨_, rfl⟩
  have e1 : s₁ ^ 2 + c₁ ^ 2 = 1 := by rw [hs₁, hc₁]; exact Real.sin_sq_add_cos_sq _
  have e2 : s₂ ^ 2 + c₂ ^ 2 = 1 := by rw [hs₂, hc₂]; exact Real.sin_sq_add_cos_sq _
  have b1 : |c₁| ≤ 1 := by rw [hc₁]; exact Real.abs_cos_le_one _
  have b2 : |c₂| ≤ 1 := by rw [hc₂]; exact Real.abs_cos_le_one _
  rw [← hc₁, ← hc₂, ← hs₁, ← hs₂]
  have t1 : Real.sin τ₁ ^ 2 ≤ τ₁ ^ 2 := by
    rw [← sq_abs (Real.sin τ₁), ← sq_abs τ₁]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have t2 : Real.sin τ₂ ^ 2 ≤ τ₂ ^ 2 := by
    rw [← sq_abs (Real.sin τ₂), ← sq_abs τ₂]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * s₁ * Real.sin τ₁ + 2 * s₂ * Real.sin τ₂ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * c₁ * (1 - Real.cos τ₁) + 2 * c₂ * (1 - Real.cos τ₂) := ⟨_, rfl⟩
  have hAB : 2 * (c₁ * Real.cos τ₁ - s₁ * Real.sin τ₁) +
      2 * (c₂ * Real.cos τ₂ - s₂ * Real.sin τ₂) - (2 * c₁ + 2 * c₂) = -(A + B) := by
    rw [hA, hB]; ring
  have hA2 : A ^ 2 ≤ 4 * (τ₁ ^ 2 + τ₂ ^ 2) * (4 - (2 * c₁ + 2 * c₂)) := by
    have h1 : A ^ 2 ≤ 4 * (s₁ ^ 2 + s₂ ^ 2) * (Real.sin τ₁ ^ 2 + Real.sin τ₂ ^ 2) := by
      rw [hA]; nlinarith [sq_nonneg (s₁ * Real.sin τ₂ - s₂ * Real.sin τ₁)]
    have h2 : s₁ ^ 2 + s₂ ^ 2 ≤ 4 - (2 * c₁ + 2 * c₂) := by
      nlinarith [sq_nonneg (1 - c₁), sq_nonneg (1 - c₂)]
    calc A ^ 2 ≤ 4 * (s₁ ^ 2 + s₂ ^ 2) * (Real.sin τ₁ ^ 2 + Real.sin τ₂ ^ 2) := h1
      _ ≤ 4 * (4 - (2 * c₁ + 2 * c₂)) * (τ₁ ^ 2 + τ₂ ^ 2) :=
          mul_le_mul (by linarith) (by linarith) (by positivity)
            (by nlinarith [sq_nonneg s₁, sq_nonneg s₂])
      _ = _ := by ring
  have hB2 : B ^ 2 ≤ (τ₁ ^ 2 + τ₂ ^ 2) ^ 2 := by
    have g : ∀ c τ : ℝ, |c| ≤ 1 → |2 * c * (1 - Real.cos τ)| ≤ τ ^ 2 := fun c τ hc => by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := τ)
      have h2 : 0 ≤ 1 - Real.cos τ := by linarith [Real.cos_le_one τ]
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg h2]
      calc 2 * |c| * (1 - Real.cos τ) ≤ 2 * 1 * (1 - Real.cos τ) := by gcongr
        _ ≤ τ ^ 2 := by linarith
    have h1 : |B| ≤ τ₁ ^ 2 + τ₂ ^ 2 := by
      rw [hB]; exact (abs_add_le _ _).trans (add_le_add (g _ _ b1) (g _ _ b2))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [hAB]
  nlinarith [sq_nonneg (A - B)]

/-- The bound of one difference `|r(k + ξ) − r(k)|²` in the range `|ξ|² ≤ s/200`, where
`sh ≤ η²`, `4η ≤ h = 4 − α`; `Ω = 4 − d`. -/
private lemma freeSymbol_pair_upper {α η d d' x s : ℝ} (hη : 0 < η) (hηh : 4 * η ≤ 4 - α)
    (hd : d ≤ 4) (hx : 0 ≤ x) (hs : s * (4 - α) ≤ η ^ 2) (hxs : x ≤ s / 200)
    (hδ : (d' - d) ^ 2 ≤ 8 * x * (4 - d) + 2 * x ^ 2) :
    (d' - d) ^ 2 / (((d' - α) ^ 2 + η ^ 2) * ((d - α) ^ 2 + η ^ 2)) ≤
      136 * x * (4 - α) / η ^ 2 * ((d - α) ^ 2 + η ^ 2)⁻¹ := by
  obtain ⟨h, hh⟩ : ∃ h, h = 4 - α := ⟨_, rfl⟩
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = 4 - d := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (d - α) ^ 2 + η ^ 2 := ⟨_, rfl⟩
  have hdα : (d - α) ^ 2 = (Ω - h) ^ 2 := by rw [hΩ, hh]; ring
  rw [← hh] at hηh hs ⊢
  rw [← hΩ] at hδ
  rw [← hD]
  have hh0 : 0 < h := by linarith
  have hΩ0 : 0 ≤ Ω := by linarith
  have hη2 : 0 < η ^ 2 := by positivity
  have hD1 : η ^ 2 ≤ D := by rw [hD]; linarith [sq_nonneg (d - α)]
  have hD0 : 0 < D := hη2.trans_le hD1
  have hxh : 200 * (x * h) ≤ η ^ 2 :=
    le_trans (by nlinarith [mul_le_mul_of_nonneg_right hxs hh0.le]) hs
  have hηh2 : 16 * η ^ 2 ≤ h ^ 2 := by nlinarith
  have hxh' : 3200 * x ≤ h := by
    have h1 : 3200 * x * h ≤ h * h := by nlinarith
    exact le_of_mul_le_mul_right h1 hh0
  have hx2 : x ^ 2 ≤ x * h / 3200 := by nlinarith
  -- `4δ² ≤ D`
  have h4 : 4 * (d' - d) ^ 2 ≤ D ∧ Ω * η ^ 2 ≤ 4 * h * D := by
    rcases le_total Ω (4 * h) with hc | hc
    · refine ⟨?_, ?_⟩
      · have h1 : x * Ω ≤ x * (4 * h) := mul_le_mul_of_nonneg_left hc hx
        nlinarith
      · exact mul_le_mul hc hD1 hη2.le (by positivity)
    · have h1 : (3 / 4 * Ω) ^ 2 ≤ D := by
        rw [hD, hdα]
        have := pow_le_pow_left₀ (by positivity) (by linarith : 3 / 4 * Ω ≤ Ω - h) 2
        linarith
      refine ⟨?_, ?_⟩
      · have h2 : 3200 * (x * Ω) ≤ h * Ω := by nlinarith
        have h3 : h * Ω ≤ Ω * Ω / 4 := by nlinarith
        have h5 : x * h ≤ x * Ω := mul_le_mul_of_nonneg_left (by linarith) hx
        nlinarith
      · have h2 : 16 * η ^ 2 ≤ h * h := by linarith [sq h]
        have h3 : h * Ω * Ω ≤ 2 * h * D := by nlinarith [mul_le_mul_of_nonneg_left h1 hh0.le]
        have h5 : Ω * (16 * η ^ 2) ≤ Ω * (h * h) := mul_le_mul_of_nonneg_left h2 hΩ0
        have h6 : h * Ω * h ≤ h * Ω * Ω :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h7 : 0 ≤ h * D := by positivity
        linarith [show Ω * (h * h) = h * Ω * h by ring]
  obtain ⟨h4, h5⟩ := h4
  have hD' : D / 4 ≤ (d' - α) ^ 2 + η ^ 2 := by
    nlinarith [sq_nonneg ((d - α) + 2 * (d' - d)), sq_nonneg (d - α)]
  have hD'0 : 0 < (d' - α) ^ 2 + η ^ 2 := by positivity
  rw [← div_div, div_eq_mul_inv _ D]
  refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 hD0).le
  rw [div_le_div_iff₀ hD'0 hη2]
  have h6 : x * (Ω * η ^ 2) ≤ x * (4 * h * D) := mul_le_mul_of_nonneg_left h5 hx
  have h7 : x ^ 2 * η ^ 2 ≤ x * h * D :=
    mul_le_mul (hx2.trans (by linarith [mul_nonneg hx hh0.le])) hD1 hη2.le (by positivity)
  have h8 : 136 * x * h * (D / 4) ≤ 136 * x * h * ((d' - α) ^ 2 + η ^ 2) :=
    mul_le_mul_of_nonneg_left hD' (by positivity)
  have h9 := mul_le_mul_of_nonneg_right hδ hη2.le
  linarith

/-- The upper bound `a₀(ξ) ≤ 400|ξ|²/s` at a root, for every `s > 0` with `s(4 − Re z₀) ≤ η²`. -/
private lemma freeSymbol_upper_of {L : ℕ} [NeZero L] {γ s : ℝ} {z : ℂ} (hγ : 0 < γ)
    (hη : 0 < z.im) (hηh : 4 * z.im ≤ 4 - z.re) (hs0 : 0 < s) (hs : s * (4 - z.re) ≤ z.im ^ 2)
    (hn : γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      Complex.normSq (((dispersion L k : ℂ) - z)⁻¹)) = 1) (ξ : Site L) :
    1 - (freePhat L γ z ξ).re ≤ 400 * freqNorm L ξ ^ 2 / s := by
  obtain ⟨h1, h2, -⟩ := freeSymbol_parseval (fun k => ((dispersion L k : ℂ) - z)⁻¹) hn ξ
  rw [← freeSymbol_freePhat_re] at h1 h2
  rcases le_total (freqNorm L ξ ^ 2) (s / 200) with hc | hc
  · have hk : ∀ k : Site L, Complex.normSq
        (((dispersion L (k + ξ) : ℂ) - z)⁻¹ - ((dispersion L k : ℂ) - z)⁻¹) ≤
        136 * freqNorm L ξ ^ 2 * (4 - z.re) / z.im ^ 2 *
          Complex.normSq (((dispersion L k : ℂ) - z)⁻¹) := fun k => by
      have hd : dispersion L k ≤ 4 := by
        change 2 * Real.cos _ + 2 * Real.cos _ ≤ 4
        linarith [Real.cos_le_one (freq L k.1), Real.cos_le_one (freq L k.2)]
      rw [freeSymbol_normSq_sub z hη, freeSymbol_normSq_inv]
      exact freeSymbol_pair_upper hη hηh hd (sq_nonneg _) hs hc (freeSymbol_diff_sq ξ k)
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
    rw [← Finset.mul_sum] at hsum
    have hA := mul_le_mul_of_nonneg_left hsum
      (by positivity : 0 ≤ γ / 2 * ((L : ℝ) ^ 2)⁻¹)
    have hB : (4 - z.re) / z.im ^ 2 ≤ 1 / s := by
      rw [div_le_div_iff₀ (by positivity) hs0]; linarith
    have hC := mul_le_mul_of_nonneg_left hB
      (by positivity : 0 ≤ 68 * freqNorm L ξ ^ 2)
    have hE : 0 ≤ freqNorm L ξ ^ 2 / s := by positivity
    calc 1 - (freePhat L γ z ξ).re ≤ γ / 2 * ((L : ℝ) ^ 2)⁻¹ *
          (136 * freqNorm L ξ ^ 2 * (4 - z.re) / z.im ^ 2 *
            ∑ k : Site L, Complex.normSq (((dispersion L k : ℂ) - z)⁻¹)) := by
          rw [h1]; linarith
      _ = 68 * freqNorm L ξ ^ 2 * ((4 - z.re) / z.im ^ 2) := by
          linear_combination (68 * freqNorm L ξ ^ 2 * ((4 - z.re) / z.im ^ 2)) * hn
      _ ≤ 68 * freqNorm L ξ ^ 2 * (1 / s) := hC
      _ = 68 * (freqNorm L ξ ^ 2 / s) := by ring
      _ ≤ 400 * (freqNorm L ξ ^ 2 / s) := by linarith
      _ = _ := by ring
  · have h3 : 0 ≤ 1 + (freePhat L γ z ξ).re := by
      rw [h2]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))
    have h4 : 2 ≤ 400 * freqNorm L ξ ^ 2 / s := by
      rw [le_div_iff₀ hs0]; linarith
    linarith

/-- The second moment of a step from the upper bound at the two unit frequencies: if
`a₀(ξ) ≤ C|ξ|²/s` at every `ξ`, then `Σ_x γ|F_{0x}|²|x|² ≤ 10C/s`. -/
private lemma freeSymbol_moment {L : ℕ} [NeZero L] {γ s C : ℝ} {z : ℂ} (hγ : 0 < γ) (hs : 0 < s)
    (hC : 0 ≤ C) (hn : γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      Complex.normSq (((dispersion L k : ℂ) - z)⁻¹)) = 1)
    (hup : ∀ ξ : Site L, 1 - (freePhat L γ z ξ).re ≤ C * freqNorm L ξ ^ 2 / s) :
    freeStepVar L γ z ≤ 10 * C / s := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  obtain ⟨P, hP⟩ : ∃ P : Site L → ℝ, P = fun x => γ * ‖freeKernel L z 0 x‖ ^ 2 := ⟨_, rfl⟩
  have hP0 : ∀ x, 0 ≤ P x := fun x => by rw [hP]; positivity
  have hre : ∀ ξ : Site L, (freePhat L γ z ξ).re = ∑ x, P x * (phase L ξ x).re := by
    intro ξ
    rw [freePhat, Complex.re_sum, hP]
    exact Finset.sum_congr rfl fun x _ => Complex.re_ofReal_mul _ _
  have hmass : ∑ x, P x = 1 := by
    have h0 : ∀ x : Site L, (phase L 0 x).re = 1 := fun x => by simp [phase]
    have h1 := hre 0
    simp only [h0, mul_one] at h1
    rw [← h1, freeSymbol_freePhat_re]
    have h2 : ∀ k : Site L, (((dispersion L k : ℂ) - z)⁻¹ *
        (starRingEnd ℂ) (((dispersion L (k + 0) : ℂ) - z)⁻¹)).re =
        Complex.normSq (((dispersion L k : ℂ) - z)⁻¹) := by
      intro k
      rw [add_zero, Complex.mul_conj, Complex.ofReal_re]
    simp only [h2]
    exact hn
  have hcoord : ∀ (ξ : Site L) (d : Site L → ℕ),
      (∀ x, 8 * (d x : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ 1 - (phase L ξ x).re) →
      freqNorm L ξ ≤ 2 * π / L →
      ∑ x, P x * (d x : ℝ) ^ 2 ≤ 5 * C / s := by
    intro ξ d hd hξ
    have h2 : 8 / (L : ℝ) ^ 2 * ∑ x, P x * (d x : ℝ) ^ 2 ≤
        1 - (freePhat L γ z ξ).re := by
      rw [hre, ← hmass, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h3 := mul_le_mul_of_nonneg_left (hd x) (hP0 x)
      calc 8 / (L : ℝ) ^ 2 * (P x * (d x : ℝ) ^ 2)
          = P x * (8 * (d x : ℝ) ^ 2 / (L : ℝ) ^ 2) := by ring
        _ ≤ P x * (1 - (phase L ξ x).re) := h3
        _ = P x - P x * (phase L ξ x).re := by ring
    have h4 : C * freqNorm L ξ ^ 2 / s ≤ C * (2 * π / L) ^ 2 / s := by
      have h5 : 0 ≤ freqNorm L ξ := by unfold freqNorm; positivity
      gcongr
    have hπ : π ^ 2 ≤ 10 := by nlinarith [Real.pi_gt_three, Real.pi_lt_d2]
    have e : C * (2 * π / L) ^ 2 / s = 8 / (L : ℝ) ^ 2 * (π ^ 2 * (C / s) / 2) := by
      field_simp
      ring
    have h6 := h2.trans ((hup ξ).trans (h4.trans_eq e))
    refine (le_of_mul_le_mul_left h6 (by positivity)).trans ?_
    have h7 := mul_le_mul_of_nonneg_right hπ (by positivity : 0 ≤ C / s)
    linarith [show 5 * C / s = 10 * (C / s) / 2 by ring]
  have h1 := hcoord (1, 0) (fun x => cyclicDist x.1 0) (fun x => by
    have e : phase L (1, 0) x = ZMod.stdAddChar x.1 := by
      simp only [phase, one_mul, zero_mul, AddChar.map_zero_eq_one, mul_one]
    rw [e]; exact freeSymbol_one_sub_re_char x.1) (freeSymbol_freqNorm_unit L).1
  have h2 := hcoord (0, 1) (fun x => cyclicDist x.2 0) (fun x => by
    have e : phase L (0, 1) x = ZMod.stdAddChar x.2 := by
      simp only [phase, one_mul, zero_mul, AddChar.map_zero_eq_one]
    rw [e]; exact freeSymbol_one_sub_re_char x.2) (freeSymbol_freqNorm_unit L).2
  have e : 10 * C / s = 5 * C / s + 5 * C / s := by ring
  have e2 : freeStepVar L γ z =
      (∑ x, P x * (cyclicDist x.1 0 : ℝ) ^ 2) + ∑ x, P x * (cyclicDist x.2 0 : ℝ) ^ 2 := by
    rw [freeStepVar, ← Finset.sum_add_distrib, hP]
    exact Finset.sum_congr rfl fun x _ => mul_add _ _ _
  rw [e, e2]
  exact add_le_add h1 h2

/-! ### The scales at the edge -/

/-- The free root of §17.2 with the relations between the scales `γ`, `Y`, `h = 4 − Re z₀` and
`Re Q̂₀(0) ≤ 1/10`, at every root. -/
private lemma freeSymbol_point (B B₀ : ℝ) (hB : 0 < B) (hB₀ : 40 < B₀) :
    ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧ ∀ᶠ u : ℝ in atTop,
    ∀ M T d : ℝ, EdgeParams B d₀ u M T d → ∀ (l : ℕ) [NeZero l], Even l →
    u ^ 63 ≤ edgeVar M T * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    4 ≤ u ∧ 0 < edgeVar M T ∧ edgeVar M T * u ≤ 1 ∧
    ∃ m : ℂ, FreeRoot l (4 - d) (edgeVar M T) m ∧ 1 / 8 ≤ m.im ∧ m.im ≤ 1 / 2 ∧
      |m.re| ≤ C * (2 + Real.log u) ∧
      edgeVar M T * u / 2 ≤ 4 - (freeZ (edgeVar M T) (4 - d) m).re ∧
      4 - (freeZ (edgeVar M T) (4 - d) m).re ≤ 2 * (edgeVar M T * u) ∧
      (freeQhat l (edgeVar M T) (freeZ (edgeVar M T) (4 - d) m) 0).re ≤ 1 / 10 := by
  obtain ⟨d₁, C₁, hd₁, hd₁8, hC₁, h₁⟩ := edgeFree_root B B₀ hB hB₀
  obtain ⟨d₂, C₂, hd₂, hC₂, h₂⟩ := edgeFree_deriv B B₀ hB hB₀
  refine ⟨min d₁ d₂, C₁, lt_min hd₁ hd₂, hC₁, ?_⟩
  filter_upwards [h₁, h₂, edgeParams_facts B hB, eventually_ge_atTop (4 : ℝ),
    eventually_ge_atTop (10 * C₂)] with u hr hder hfacts hu4 huC M T d hP l _ heven hlow hup
  have hP₁ : EdgeParams B d₁ u M T d :=
    ⟨hP.1, hP.2.1, hP.2.2.1.trans (min_le_left _ _), hP.2.2.2⟩
  have hP₂ : EdgeParams B d₂ u M T d :=
    ⟨hP.1, hP.2.1, hP.2.2.1.trans (min_le_right _ _), hP.2.2.2⟩
  have hP8 : EdgeParams B (1 / 8) u M T d :=
    ⟨hP.1, hP.2.1, hP₁.2.2.1.trans hd₁8, hP.2.2.2⟩
  have hu0 : 0 < u := by linarith
  obtain ⟨-, hγ, hγu, -, -⟩ := hfacts M T d hP8
  obtain ⟨m, hm, h1, h2, h3, h4, h5⟩ := hr M T d hP₁ l heven hlow hup
  refine ⟨hu4, hγ, hγu, m, hm, h1, h2, h3, h4, h5, ?_⟩
  have h6 := hder M T d hP₂ l heven hlow hup m hm 0 le_rfl (div_nonneg hu0.le hP.1.le)
  have hz : 0 < (freeZ (edgeVar M T) (4 - d) m).im := hm.1
  rw [Complex.ofReal_zero, zero_mul, add_zero, ← freeQhat_zero_eq_deriv l _ _ hz] at h6
  refine (Complex.re_le_norm _).trans (h6.trans ?_)
  rw [div_le_div_iff₀ hu0 (by norm_num)]
  linarith

/-- The relations between `η = γY`, `h = 4 − Re z₀` and `h₀ = Y³γ/u`: `4η ≤ h ≤ 2` and
`η²/16 ≤ h₀h ≤ η²`. -/
private lemma freeSymbol_scales {u γ E : ℝ} {m : ℂ} (hu : 4 ≤ u) (hγ : 0 < γ) (hγu : γ * u ≤ 1)
    (h1 : 1 / 8 ≤ m.im) (h2 : m.im ≤ 1 / 2) (h3 : γ * u / 2 ≤ 4 - (freeZ γ E m).re)
    (h4 : 4 - (freeZ γ E m).re ≤ 2 * (γ * u)) :
    0 < (freeZ γ E m).im ∧ 4 * (freeZ γ E m).im ≤ 4 - (freeZ γ E m).re ∧
      4 - (freeZ γ E m).re ≤ 2 ∧ 0 < symScale u γ m ∧
      symScale u γ m * (4 - (freeZ γ E m).re) ≤ (freeZ γ E m).im ^ 2 ∧
      (freeZ γ E m).im ^ 2 ≤ 16 * (symScale u γ m * (4 - (freeZ γ E m).re)) := by
  have hu0 : 0 < u := by linarith
  have hY : 0 < m.im := by linarith
  have hη : (freeZ γ E m).im = γ * m.im := by simp [freeZ]
  have hs : 0 < symScale u γ m := by unfold symScale; positivity
  have e1 : symScale u γ m * (γ * u) = m.im * (γ * m.im) ^ 2 := by
    unfold symScale; field_simp
  have hsq : 0 ≤ (γ * m.im) ^ 2 := sq_nonneg _
  rw [hη]
  refine ⟨by positivity, ?_, by linarith, hs, ?_, ?_⟩
  · have a1 : γ * m.im ≤ γ * (1 / 2) := mul_le_mul_of_nonneg_left h2 hγ.le
    have a2 : γ * 4 ≤ γ * u := mul_le_mul_of_nonneg_left hu hγ.le
    linarith
  · have a1 := mul_le_mul_of_nonneg_left h4 hs.le
    have a2 := mul_le_mul_of_nonneg_right h2 hsq
    linarith
  · have a1 := mul_le_mul_of_nonneg_left h3 hs.le
    have a2 := mul_le_mul_of_nonneg_right h1 hsq
    linarith

/-- The four bounds of (17.4) [eq:W4] with explicit constants, at a root with the relations of the
scales. -/
private lemma freeSymbol_bounds {L : ℕ} [NeZero L] {u γ E : ℝ} {m : ℂ} (hu : 4 ≤ u) (hγ : 0 < γ)
    (hγu : γ * u ≤ 1) (hm : FreeRoot L E γ m) (h1 : 1 / 8 ≤ m.im) (h2 : m.im ≤ 1 / 2)
    (h3 : γ * u / 2 ≤ 4 - (freeZ γ E m).re) (h4 : 4 - (freeZ γ E m).re ≤ 2 * (γ * u))
    (h5 : (freeQhat L γ (freeZ γ E m) 0).re ≤ 1 / 10) :
    (∀ ξ : Site L, 1 / 4 ≤ 1 - (freeQhat L γ (freeZ γ E m) ξ).re ∧
      1 / 4 ≤ 1 + (freePhat L γ (freeZ γ E m) ξ).re) ∧
    (∀ ξ : Site L, 1 / 307200 * min (1 / m.im) (freqNorm L ξ ^ 2 / symScale u γ m) ≤
      1 - (freePhat L γ (freeZ γ E m) ξ).re) ∧
    (∀ ξ : Site L, 1 - (freePhat L γ (freeZ γ E m) ξ).re ≤
      4000 * freqNorm L ξ ^ 2 / symScale u γ m) ∧
    freeStepVar L γ (freeZ γ E m) ≤ 4000 / symScale u γ m := by
  obtain ⟨hη, hηh, hh2, hs, hs1, hs2⟩ := freeSymbol_scales hu hγ hγu h1 h2 h3 h4
  have hn := freeSymbol_normalization hγ hm
  have hY : 0 < m.im := by linarith
  change γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      Complex.normSq (((dispersion L k : ℂ) - freeZ γ E m)⁻¹)) = 1 at hn
  have hup := freeSymbol_upper_of hγ hη hηh hs hs1 hn
  refine ⟨freeSymbol_gap_of hγ hη hn h5, fun ξ => ?_, fun ξ => (hup ξ).trans ?_, ?_⟩
  · refine le_trans ?_ (freeSymbol_lower_of hγ hη hηh hh2 hn h5 ξ)
    obtain ⟨s, hsdef⟩ : ∃ s, s = symScale u γ m := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = freeZ γ E m := ⟨_, rfl⟩
    rw [← hsdef] at hs hs1 hs2 ⊢
    rw [← hz] at hη hηh hh2 hs1 hs2 ⊢
    have ht : 0 ≤ freqNorm L ξ ^ 2 := sq_nonneg _
    have hπ : π ^ 2 ≤ 10 := by nlinarith [Real.pi_gt_three, Real.pi_lt_d2]
    have hX : freqNorm L ξ ^ 2 / s / 80 ≤
        2 * (4 - z.re) * freqNorm L ξ ^ 2 / π ^ 2 / z.im ^ 2 := by
      rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have a1 : π ^ 2 * z.im ^ 2 ≤ 10 * (16 * (s * (4 - z.re))) :=
        mul_le_mul hπ hs2 (sq_nonneg _) (by norm_num)
      have a2 := mul_le_mul_of_nonneg_left a1 ht
      linarith
    rw [le_div_iff₀ (by norm_num)]
    refine le_min ?_ ?_
    · have a1 : 1 / m.im ≤ 8 := by rw [div_le_iff₀ hY]; linarith
      linarith [min_le_left (1 / m.im) (freqNorm L ξ ^ 2 / s)]
    · linarith [min_le_right (1 / m.im) (freqNorm L ξ ^ 2 / s)]
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hs.le
  · have := freeSymbol_moment hγ hs (by norm_num) hn hup
    norm_num at this
    exact this

/-! ### The multipliers at the edge -/

/-- The free data of §17.2 with (17.4) [eq:W4]: the free root with `1/8 ≤ Y ≤ 1/2`, the root bounds,
and the multipliers and the second moment of a step. -/
theorem edgeFree_symbol (B B₀ : ℝ) (hB : 0 < B) (hB₀ : 40 < B₀) :
    ∃ d₀ c₀ C₀ cf Cf : ℝ, 0 < d₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧ 0 < cf ∧ 0 < Cf ∧ ∀ᶠ u : ℝ in atTop,
    ∀ M T d : ℝ, EdgeParams B d₀ u M T d → ∀ (l : ℕ) [NeZero l], Even l →
    u ^ 63 ≤ edgeVar M T * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∃ m : ℂ, FreeRoot l (4 - d) (edgeVar M T) m ∧ 1 / 8 ≤ m.im ∧ m.im ≤ 1 / 2 ∧
      RootPt c₀ C₀ u m ∧ FrameSymbol l u (edgeVar M T) (4 - d) m cf Cf := by
  obtain ⟨d₀, C, hd₀, hC, h⟩ := freeSymbol_point B B₀ hB hB₀
  refine ⟨d₀, 1 / 8, max C (1 / 4), 1 / 307200, 4000, hd₀, by norm_num,
    lt_max_of_lt_left hC, by norm_num, by norm_num, ?_⟩
  filter_upwards [h] with u hu M T d hP l _ heven hlow hup
  obtain ⟨hu4, hγ, hγu, m, hm, h1, h2, h2', h3, h4, h5⟩ := hu M T d hP l heven hlow hup
  obtain ⟨b1, b2, b3, b4⟩ := freeSymbol_bounds hu4 hγ hγu hm h1 h2 h3 h4 h5
  have hu0 : 0 < u := by linarith
  have hY : 0 < m.im := by linarith
  have hlog : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  refine ⟨m, hm, h1, h2, ⟨h1, ?_, h2'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by linarith))⟩, fun ξ => ⟨le_trans (by norm_num) (b1 ξ).1, le_trans (by norm_num) (b1 ξ).2,
    b2 ξ, b3 ξ, fun ht => ?_⟩, b4⟩
  · have a1 := mul_le_mul (le_max_right C (1 / 4)) (by linarith : (2 : ℝ) ≤ 2 + Real.log u)
      (by norm_num) (hC.le.trans (le_max_left _ _))
    linarith
  · -- on `|ξ| ≥ u^{−3/4}` the minimum is `1/Y ≥ 2`
    refine le_trans ?_ (b2 ξ)
    have hs : 0 < symScale u (edgeVar M T) m := by unfold symScale; positivity
    have hs8 : symScale u (edgeVar M T) m * u ^ 2 ≤ 1 / 8 := by
      have e : symScale u (edgeVar M T) m * u ^ 2 = m.im ^ 3 * (edgeVar M T * u) := by
        unfold symScale; field_simp
      rw [e]
      have a1 : m.im ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hY.le h2 3
      calc m.im ^ 3 * (edgeVar M T * u) ≤ (1 / 2) ^ 3 * 1 :=
            mul_le_mul a1 hγu (by positivity) (by positivity)
        _ = 1 / 8 := by norm_num
    have ht2 : 1 ≤ freqNorm l ξ ^ 2 * u ^ 2 := by
      have a1 : u⁻¹ ≤ freqNorm l ξ := by
        refine le_trans ?_ ht
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have a2 : 1 ≤ freqNorm l ξ * u := by
        have := mul_le_mul_of_nonneg_right a1 hu0.le
        rwa [inv_mul_cancel₀ hu0.ne'] at this
      rw [← mul_pow]
      exact one_le_pow₀ a2
    have h8 : 1 ≤ freqNorm l ξ ^ 2 / symScale u (edgeVar M T) m := by
      rw [le_div_iff₀ hs, one_mul]
      have : symScale u (edgeVar M T) m * u ^ 2 ≤ freqNorm l ξ ^ 2 * u ^ 2 := by linarith
      exact le_of_mul_le_mul_right this (by positivity)
    have h9 : 1 ≤ 1 / m.im := by rw [le_div_iff₀ hY]; linarith
    have := le_min h9 h8
    linarith

end AndersonEdge
