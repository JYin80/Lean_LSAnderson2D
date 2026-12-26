module

public import AndersonEdge.Form.Chain
public import AndersonEdge.Support.Band
public import AndersonEdge.Mesh.Folding

/-!
# The high part of the gauge field

The remainder `Y_b` of the massive field above the frequency `m` is small in `C^{3/4}`, uniformly in
the grid, §71.2 [ss:support:2]: the pointwise variance is `O(m^{-2})`, the increments keep a power
of the distance, and the Gaussian net sum of §8.3 [ss:proxy:3] applies.
-/

@[expose] public section

open Anderson2D.Fourier MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {N : ℕ} [NeZero N]

/-- The low (`b = true`) or high (`b = false`) part of `massField r V`. -/
def massBand (m : ℕ) (b : Bool) (r : ℝ) (V : Site N → ℝ) : Site N → ℝ :=
  gridMult (bandMult m b fun k => ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ)) V

/-! ### Frequencies and coefficients -/

/-- The periodic distance of a frequency from zero is its maximum norm, §3.1 [ext:2.1]. -/
private lemma high_torusDist (k : Site N) : torusDist k 0 = lattice_shell k := by
  have hc : ∀ a : ZMod N, cyclicDist a 0 = a.valMinAbs.natAbs := by
    intro a
    rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, sub_zero, zero_sub, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  unfold torusDist lattice_shell
  rw [Prod.fst_zero, Prod.snd_zero, hc, hc]

omit [NeZero N] in
/-- The squared length and the maximum norm of a frequency are even, §3.1 [ext:2.1]. -/
private lemma high_freq_even (k : Site N) :
    freqSq (-k) = freqSq k ∧ lattice_shell (-k) = lattice_shell k := by
  have h : ∀ a : ZMod N, ((-a).valMinAbs : ℝ) ^ 2 = (a.valMinAbs : ℝ) ^ 2 := by
    intro a
    have h2 : (-a).valMinAbs ^ 2 = a.valMinAbs ^ 2 := by
      rw [← Int.natAbs_sq, ZMod.natAbs_valMinAbs_neg, Int.natAbs_sq]
    exact_mod_cast h2
  constructor
  · simp only [freqSq, Prod.fst_neg, Prod.snd_neg, h]
  · simp only [lattice_shell, Prod.fst_neg, Prod.snd_neg, ZMod.natAbs_valMinAbs_neg]

/-- The high part of the multiplier is at most `r⟨k⟩⁻²`, §71.2 [ss:support:2]. -/
private lemma high_mult_le {r : ℝ} (hr : 1 ≤ r) (m : ℕ) (k : Site N) :
    ‖bandMult m false (fun k => ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ)) k‖ ≤
      r * (1 + freqSq k)⁻¹ := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hf : 0 ≤ freqSq k := by
    unfold freqSq
    positivity
  have h16 := (gridSymbol_bounds k).1
  have hρ : 0 ≤ gridSymbol k := by linarith
  unfold bandMult
  split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hr0
    nlinarith
  · rw [norm_zero]
    positivity

/-- Parseval for the characters, in the normalization of the noise `ξ = N V`, §3.1 [ext:2.1]. -/
private lemma high_parseval (g : Site N → ℂ) :
    ∑ y : Site N, ‖(N : ℂ)⁻¹ * ∑ k, g k * phase N k (-y)‖ ^ 2 = ∑ k, ‖g k‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h := sum_norm_sq_fourier (L := N) g 0
  have h1 : ∀ y : Site N, ‖(N : ℂ)⁻¹ * ∑ k, g k * phase N k (-y)‖ ^ 2 =
      (N : ℝ) ^ 2 * ‖((N : ℂ) ^ 2)⁻¹ * ∑ k, phase N k (0 - y) * g k‖ ^ 2 := by
    intro y
    have h2 : ∑ k, phase N k (0 - y) * g k = ∑ k, g k * phase N k (-y) :=
      Finset.sum_congr rfl fun k _ => by rw [zero_sub, mul_comm]
    rw [h2, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, Complex.norm_natCast]
    field_simp
  rw [Finset.sum_congr rfl fun y _ => h1 y, ← Finset.mul_sum, h]
  field_simp

/-- A field with a multiplier at a site is a real linear form in the noise, and the squares of its
coefficients sum to at most the squares of the multiplier, proof of Lemma 11 [gauge:fields]. -/
private lemma high_linear (a : Site N → ℂ) (x : Site N) :
    ∃ c : Site N → ℝ, (∀ V, gridMult a V x = ∑ y, c y * V y) ∧
      ∑ y, c y ^ 2 ≤ ∑ q, ‖a q‖ ^ 2 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine ⟨fun y => ((N : ℂ)⁻¹ * ∑ q, a q * phase N q x * phase N q (-y)).re, fun V => ?_, ?_⟩
  · have h : ∑ k, a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k * phase N k x =
        ∑ y, (N : ℂ)⁻¹ * (∑ q, a q * phase N q x * phase N q (-y)) * (V y : ℂ) := by
      have h1 : ∀ k, a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k * phase N k x =
          ∑ y, (N : ℂ)⁻¹ * (a k * phase N k x * phase N k (-y)) * (V y : ℂ) := by
        intro k
        simp only [gridHat, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hs : star (phase N k y) = phase N k (-y) := by
          simp only [← starRingEnd_apply, phase, map_mul, Prod.fst_neg, Prod.snd_neg, mul_neg,
            AddChar.map_neg_eq_conj]
        rw [hs]
        push_cast
        field_simp
      rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
      simp only [Finset.mul_sum, Finset.sum_mul]
    rw [gridMult, h, Complex.re_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [Complex.re_mul_ofReal]
  · refine (Finset.sum_le_sum fun y _ => ?_).trans_eq
      ((high_parseval fun q => a q * phase N q x).trans ?_)
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    · refine Finset.sum_congr rfl fun q _ => ?_
      have h1 : ‖phase N q x‖ = 1 := by
        simp only [phase, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
      rw [norm_mul, h1, mul_one]

/-- The high field at a site is a measurable function of the noise. -/
private lemma high_measurable (m : ℕ) (r : ℝ) (x : Site N) :
    Measurable fun V : Site N → ℝ => massBand m false r V x := by
  unfold massBand gridMult gridHat
  fun_prop

/-- The minimum of two nonnegative numbers is at most their weighted geometric mean with the
weights `1/8` and `7/8`. -/
private lemma high_min_interp {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    min s t ≤ s ^ (1 / 8 : ℝ) * t ^ (7 / 8 : ℝ) := by
  have h0 : 0 ≤ min s t := le_min hs ht
  calc min s t = min s t ^ (1 / 8 : ℝ) * min s t ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_add_of_nonneg h0 (by norm_num) (by norm_num)]
        norm_num
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow h0 (min_le_left _ _) (by norm_num))
        (Real.rpow_le_rpow h0 (min_le_right _ _) (by norm_num)) (Real.rpow_nonneg h0 _)
        (Real.rpow_nonneg hs _)

/-! ### The estimates -/

/-- The sum of the squared multiplier over the high frequencies. -/
theorem highFreq_sum : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (m : ℕ), 1 ≤ m →
    ∑ k : Site N with m < torusDist k 0, 1 / (1 + freqSq k) ^ 2 ≤ C / (m : ℝ) ^ 2 := by
  obtain ⟨C, hC, H⟩ := latticeConv_tail
  refine ⟨C, hC, fun N _ m hm => ?_⟩
  have h0 : lattice_shell (0 : Site N) = 0 := by simp [lattice_shell]
  refine le_of_eq_of_le (Finset.sum_congr (Finset.filter_congr fun q _ => ?_) fun q _ => ?_)
    (H N m 0 hm (by simp [h0]))
  · rw [high_torusDist, zero_sub, (high_freq_even q).2, max_self]
  · rw [zero_sub, (high_freq_even q).1, sq]

/-- The pointwise moments of the high part, §71.2 [ss:support:2]. -/
theorem high_point : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (m : ℕ) (r : ℝ), 1 ≤ m → 1 ≤ r →
    ∀ p : ℝ, 1 ≤ p → ∀ x : Site N, eLpNorm (fun V => massBand m false r V x) (ENNReal.ofReal p)
      (noiseLaw N) ≤ ENNReal.ofReal (C * r * Real.sqrt p / m) := by
  obtain ⟨C, hC, H⟩ := highFreq_sum
  refine ⟨2 * Real.sqrt C, by positivity, fun N _ m r hm hr p hp x => ?_⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  obtain ⟨c, hc, hsq⟩ :=
    high_linear (bandMult m false fun k => ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ)) x
  have e : (fun V => massBand m false r V x) = fun V => ∑ y, c y * V y := funext fun V => by
    unfold massBand
    exact hc V
  rw [e]
  refine (gaussLinear_eLpNorm_le c hp).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : ∑ y, c y ^ 2 ≤ (r * Real.sqrt C / m) ^ 2 := by
    have h2 : ∀ q : Site N,
        ‖bandMult m false (fun k => ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ)) q‖ ^ 2 ≤
          if m < torusDist q 0 then r ^ 2 * (1 / (1 + freqSq q) ^ 2) else 0 := by
      intro q
      split_ifs with h
      · refine (pow_le_pow_left₀ (norm_nonneg _) (high_mult_le hr m q) 2).trans_eq ?_
        rw [mul_pow, inv_pow, one_div]
      · have h0 : bandMult m false (fun k => ((r / (r ^ 2 + gridSymbol k) : ℝ) : ℂ)) q = 0 := by
          unfold bandMult
          simp [not_lt.mp h]
        rw [h0, norm_zero, zero_pow two_ne_zero]
    refine hsq.trans ((Finset.sum_le_sum fun q _ => h2 q).trans ?_)
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (H N m hm) (sq_nonneg r)).trans_eq ?_
    rw [div_pow, mul_pow, Real.sq_sqrt hC.le, mul_div_assoc]
  have h3 : Real.sqrt (∑ y, c y ^ 2) ≤ r * Real.sqrt C / m :=
    (Real.sqrt_le_left (by positivity)).mpr h1
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  ring

/-- The increments of the high part: a gain in `m` at the exponent `49/64 > 3/4`, by interpolation
between the pointwise bound and the bound with the exponent `7/8`. -/
theorem high_diff : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (m : ℕ) (r : ℝ), 1 ≤ m → 1 ≤ r →
    ∀ p : ℝ, 1 ≤ p → ∀ x y : Site N,
      eLpNorm (fun V => massBand m false r V x - massBand m false r V y) (ENNReal.ofReal p)
        (noiseLaw N) ≤ ENNReal.ofReal (C * r * (m : ℝ) ^ (-(1 / 8) : ℝ) * Real.sqrt p *
          gridDist x y ^ (49 / 64 : ℝ)) := by
  obtain ⟨C₁, hC₁, H1⟩ := high_point
  obtain ⟨C₂, hC₂, H2⟩ := gridMult_eLpNorm_le
  refine ⟨2 * C₁ + C₂, by positivity, fun N _ m r hm hr p hp x y => ?_⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : 0 ≤ gridDist x y := by
    unfold gridDist
    positivity
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have a1 : eLpNorm (fun V => massBand m false r V x - massBand m false r V y) (ENNReal.ofReal p)
      (noiseLaw N) ≤ ENNReal.ofReal ((2 * C₁ + C₂) * r * Real.sqrt p * (m : ℝ)⁻¹) := by
    refine (eLpNorm_sub_le hp1).trans ?_
    refine (add_le_add (H1 N m r hm hr p hp x) (H1 N m r hm hr p hp y)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ C₂ * r * Real.sqrt p * (m : ℝ)⁻¹ := by positivity
    rw [div_eq_mul_inv]
    linear_combination this
  have a2 : eLpNorm (fun V => massBand m false r V x - massBand m false r V y) (ENNReal.ofReal p)
      (noiseLaw N) ≤ ENNReal.ofReal ((2 * C₁ + C₂) * r * Real.sqrt p *
        gridDist x y ^ (7 / 8 : ℝ)) := by
    refine (H2 N _ r (high_mult_le hr m) p hp x y).2.trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ 2 * C₁ * r * Real.sqrt p * gridDist x y ^ (7 / 8 : ℝ) := by positivity
    linear_combination this
  have a3 := le_min a1 a2
  rw [← ENNReal.ofReal_min, ← mul_min_of_nonneg _ _ (by positivity)] at a3
  refine a3.trans (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_left (high_min_interp (by positivity) (by positivity))
    (by positivity)).trans_eq ?_
  have e1 : ((m : ℝ)⁻¹) ^ (1 / 8 : ℝ) = (m : ℝ) ^ (-(1 / 8) : ℝ) := by
    rw [Real.inv_rpow hm0.le, ← Real.rpow_neg hm0.le]
  have e2 : (gridDist x y ^ (7 / 8 : ℝ)) ^ (7 / 8 : ℝ) = gridDist x y ^ (49 / 64 : ℝ) := by
    rw [← Real.rpow_mul hd]
    norm_num
  rw [e1, e2]
  ring

/-- The norm of `Y_b` in `C^{3/4}` tends to zero in mean as `m → ∞`, uniformly in the grid,
§71.2 [ss:support:2]. -/
theorem high_holder : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (m : ℕ) (r : ℝ), 1 ≤ m → 1 ≤ r →
    ∫⁻ V, ENNReal.ofReal (holderNorm (3 / 4) (massBand m false r V)) ∂noiseLaw N ≤
      ENNReal.ofReal (C * r * (m : ℝ) ^ (-(1 / 8) : ℝ)) := by
  obtain ⟨C₁, hC₁, H1⟩ := high_point
  obtain ⟨C₂, hC₂, H2⟩ := high_diff
  obtain ⟨C, hC, H⟩ := holderSemi_eLpNorm_le (α := 3 / 4) (α' := 49 / 64) (by norm_num)
    (by norm_num)
  refine ⟨2 * C₁ + 4 * C * C₂, by positivity, fun N _ m r hm hr => ?_⟩
  have : IsProbabilityMeasure (noiseLaw N) := by
    unfold noiseLaw
    infer_instance
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set q := (m : ℝ) ^ (-(1 / 8) : ℝ) with hq
  have hq0 : 0 < q := by positivity
  have hmq : (m : ℝ)⁻¹ ≤ q := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hm0 (by norm_num)
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have gm : ∀ x : Site N, Measurable fun V : Site N → ℝ => massBand m false r V x :=
    high_measurable m r
  have sm : Measurable fun V : Site N → ℝ => holderSemi (3 / 4) (massBand m false r V) := by
    unfold holderSemi
    exact Measurable.iSup fun p => ((gm p.1).sub (gm p.2)).norm.div_const _
  have semi0 : ∀ V : Site N → ℝ, 0 ≤ holderSemi (3 / 4) (massBand m false r V) := fun V =>
    (holderNorm_bounds (α := 3 / 4) (by norm_num) (massBand m false r V) 0 0).2.2.1
  -- the value at one site
  have p1 : ∫⁻ V, ENNReal.ofReal |massBand m false r V 0| ∂noiseLaw N ≤
      ENNReal.ofReal (2 * C₁ * r * q) := by
    have h := H1 N m r hm hr 2 (by norm_num) 0
    have h' := (eLpNorm_le_eLpNorm_of_exponent_le (μ := noiseLaw N) (p := 1)
      (q := ENNReal.ofReal 2) (f := fun V => massBand m false r V 0) (by simp)).trans h
    rw [eLpNorm_one_eq_lintegral_eNorm (gm 0).aestronglyMeasurable] at h'
    refine (le_of_eq (lintegral_congr fun V => ?_)).trans (h'.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [Real.eNorm_eq_ofReal_abs]
    · rw [div_eq_mul_inv]
      calc C₁ * r * Real.sqrt 2 * (m : ℝ)⁻¹ ≤ C₁ * r * 2 * q := by gcongr
        _ = 2 * C₁ * r * q := by ring
  -- the seminorm
  have p2 : ∫⁻ V, ENNReal.ofReal (holderSemi (3 / 4) (massBand m false r V)) ∂noiseLaw N ≤
      ENNReal.ofReal (2 * C * C₂ * r * q) := by
    have h := H N (noiseLaw N) (fun x V => massBand m false r V x) (C₂ * r * q) (by positivity)
      (fun p hp x y => (H2 N m r hm hr p (by linarith) x y).trans_eq
        (congrArg ENNReal.ofReal (by rw [← hq]))) 2 le_rfl
    have h' := (eLpNorm_le_eLpNorm_of_exponent_le (μ := noiseLaw N) (p := 1)
      (q := ENNReal.ofReal 2)
      (f := fun V => holderSemi (3 / 4) (massBand m false r V)) (by simp)).trans h
    rw [eLpNorm_one_eq_lintegral_eNorm sm.aestronglyMeasurable] at h'
    refine (le_of_eq (lintegral_congr fun V => ?_)).trans (h'.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (semi0 V)]
    · calc C * (C₂ * r * q) * Real.sqrt 2 ≤ C * (C₂ * r * q) * 2 := by gcongr
        _ = 2 * C * C₂ * r * q := by ring
  have hpt : ∀ V : Site N → ℝ, ENNReal.ofReal (holderNorm (3 / 4) (massBand m false r V)) ≤
      ENNReal.ofReal |massBand m false r V 0| +
        ENNReal.ofReal 2 * ENNReal.ofReal (holderSemi (3 / 4) (massBand m false r V)) := fun V => by
    have s0 := semi0 V
    rw [← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (holderNorm_le_point (by norm_num) _ 0)
  have am : Measurable fun V : Site N → ℝ => ENNReal.ofReal |massBand m false r V 0| := by
    simpa only [Real.norm_eq_abs] using (gm 0).norm.ennreal_ofReal
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left am, lintegral_const_mul _ sm.ennreal_ofReal]
  refine (add_le_add p1 (mul_le_mul_right p2 _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact congrArg ENNReal.ofReal (by ring)

end AndersonEdge
