module

public import AndersonEdge.Form.Chain
public import AndersonEdge.Form.Gauss
public import AndersonEdge.Form.Lattice

/-!
# The Gaussian fields of §3.2

Moments of linear and quadratic fields with a decaying multiplier, uniform in the mesh, and
Lemma 11 [gauge:fields].
-/

@[expose] public section

open MeasureTheory Anderson2D.Fourier

noncomputable section

namespace AndersonEdge

/-! ### Characters of the grid -/

/-- The characters of the grid have modulus one, §3.1 [ext:2.1]. -/
private lemma fields_norm_phase {N : ℕ} [NeZero N] (k x : Site N) : ‖phase N k x‖ = 1 := by
  simp only [phase, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]

/-- Reflecting the site conjugates a character, §3.1 [ext:2.1]. -/
private lemma fields_phase_neg_site {N : ℕ} [NeZero N] (k x : Site N) :
    phase N k (-x) = (starRingEnd ℂ) (phase N k x) := by
  simp only [phase, map_mul, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj]

/-- Reflecting the frequency conjugates a character, §3.1 [ext:2.1]. -/
private lemma fields_phase_neg_freq {N : ℕ} [NeZero N] (k x : Site N) :
    phase N (-k) x = (starRingEnd ℂ) (phase N k x) := by
  simp only [phase, map_mul, Prod.fst_neg, Prod.snd_neg, neg_mul, AddChar.map_neg_eq_conj]

/-- A character is multiplicative in the site, §3.1 [ext:2.1]. -/
private lemma fields_phase_add_site {N : ℕ} [NeZero N] (k x y : Site N) :
    phase N k (x + y) = phase N k x * phase N k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

/-- A character is multiplicative in the frequency, §3.1 [ext:2.1]. -/
private lemma fields_phase_add_freq {N : ℕ} [NeZero N] (k l x : Site N) :
    phase N (k + l) x = phase N k x * phase N l x := by
  simp only [phase, Prod.fst_add, Prod.snd_add, add_mul, AddChar.map_add_eq_mul]
  ring

/-- The squared length of a frequency is nonnegative, §3.1 [ext:2.1]. -/
private lemma fields_freqSq_nonneg {N : ℕ} (k : Site N) : 0 ≤ freqSq k := by
  unfold freqSq; positivity

/-- The squared length of a frequency is even, §3.1 [ext:2.1]. -/
private lemma fields_freqSq_neg {N : ℕ} (k : Site N) : freqSq (-k) = freqSq k := by
  have h : ∀ a : ZMod N, ((-a).valMinAbs : ℝ) ^ 2 = (a.valMinAbs : ℝ) ^ 2 := by
    intro a
    have h2 : (-a).valMinAbs ^ 2 = a.valMinAbs ^ 2 := by
      rw [← Int.natAbs_sq, ZMod.natAbs_valMinAbs_neg, Int.natAbs_sq]
    exact_mod_cast h2
  simp only [freqSq, Prod.fst_neg, Prod.snd_neg, h]

/-! ### The noise coefficients of a field -/

/-- Parseval for the characters, in the normalization of the noise `ξ = N V`, §3.1 [ext:2.1]. -/
private lemma fields_parseval {N : ℕ} [NeZero N] (g : Site N → ℂ) :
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

/-- The field with multiplier `a` is a linear form in the noise with real coefficients, whose
Fourier multiplier is the Hermitian part of `a`, proof of Lemma 11 [gauge:fields]. -/
private lemma fields_repr {N : ℕ} [NeZero N] (a : Site N → ℂ) :
    ∃ c : Site N → Site N → ℝ, (∀ V x, gridMult a V x = ∑ y, c x y * V y) ∧
      ∀ x y, (c x y : ℂ) = (N : ℂ)⁻¹ *
        ∑ q, (a q + (starRingEnd ℂ) (a (-q))) / 2 * phase N q x * phase N q (-y) := by
  set w : Site N → Site N → ℂ := fun x y =>
    (N : ℂ)⁻¹ * ∑ q, a q * phase N q x * phase N q (-y) with hw
  refine ⟨fun x y => (w x y).re, fun V x => ?_, fun x y => ?_⟩
  · have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have h : ∑ k, a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k * phase N k x =
        ∑ y, w x y * (V y : ℂ) := by
      have h1 : ∀ k, a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k * phase N k x =
          ∑ y, (N : ℂ)⁻¹ * (a k * phase N k x * phase N k (-y)) * (V y : ℂ) := by
        intro k
        simp only [gridHat, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← starRingEnd_apply, ← fields_phase_neg_site]
        push_cast
        field_simp
      rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
      simp only [hw, Finset.mul_sum, Finset.sum_mul]
    rw [gridMult, h, Complex.re_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [Complex.re_mul_ofReal]
  · have hc : (starRingEnd ℂ) (w x y) =
        (N : ℂ)⁻¹ * ∑ q, (starRingEnd ℂ) (a (-q)) * phase N q x * phase N q (-y) := by
      simp only [hw, map_mul, map_inv₀, map_natCast, map_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.neg (Site N)) _ _ fun q => ?_
      simp only [Equiv.neg_apply, neg_neg, fields_phase_neg_freq]
    rw [Complex.re_eq_add_conj, hc]
    simp only [hw]
    rw [← mul_add, ← Finset.sum_add_distrib, mul_div_assoc, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by ring

/-- The square sums of the coefficients and of their increments, by Parseval, proof of
Lemma 11 [gauge:fields]. -/
private lemma fields_sq_coeff {N : ℕ} [NeZero N] (β : Site N → ℂ) (c : Site N → Site N → ℝ)
    (hc : ∀ x y, (c x y : ℂ) = (N : ℂ)⁻¹ * ∑ q, β q * phase N q x * phase N q (-y)) :
    (∀ x, ∑ y, c x y ^ 2 = ∑ q, ‖β q‖ ^ 2) ∧
      ∀ x z, ∑ y, (c x y - c z y) ^ 2 = ∑ q, ‖β q‖ ^ 2 * ‖phase N q x - phase N q z‖ ^ 2 := by
  have hsq : ∀ r : ℝ, r ^ 2 = ‖(r : ℂ)‖ ^ 2 := fun r => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  constructor
  · intro x
    have h : ∀ y, c x y ^ 2 =
        ‖(N : ℂ)⁻¹ * ∑ q, (β q * phase N q x) * phase N q (-y)‖ ^ 2 := fun y => by
      rw [hsq, hc]
    rw [Finset.sum_congr rfl fun y _ => h y, fields_parseval]
    simp only [norm_mul, fields_norm_phase, mul_one]
  · intro x z
    have h : ∀ y, (c x y - c z y) ^ 2 =
        ‖(N : ℂ)⁻¹ * ∑ q, (β q * (phase N q x - phase N q z)) * phase N q (-y)‖ ^ 2 := by
      intro y
      rw [hsq]
      congr 2
      push_cast
      rw [hc, hc, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [Finset.sum_congr rfl fun y _ => h y, fields_parseval]
    simp only [norm_mul, mul_pow]

/-- The Hermitian part of a multiplier obeys every even bound of the multiplier, proof of
Lemma 11 [gauge:fields]. -/
private lemma fields_herm_le {N : ℕ} (a : Site N → ℂ) (M : ℝ → ℝ)
    (ha : ∀ k, ‖a k‖ ≤ M (freqSq k)) (q : Site N) :
    ‖(a q + (starRingEnd ℂ) (a (-q))) / 2‖ ≤ M (freqSq q) := by
  have h1 := ha q
  have h2 := ha (-q)
  rw [fields_freqSq_neg] at h2
  rw [norm_div, Complex.norm_two, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  rw [RCLike.norm_conj]
  linarith

/-! ### Moments of linear forms in the noise -/

/-- The `L^p` norm of a linear form in the noise, proof of Lemma 11 [gauge:fields]. -/
private lemma fields_linear_le {N : ℕ} [NeZero N] (d : Site N → ℝ) {p : ℝ} (hp : 1 ≤ p) {B : ℝ}
    (hB : 0 ≤ B) (hd : ∑ y, d y ^ 2 ≤ B ^ 2) :
    eLpNorm (fun V => ∑ y, d y * V y) (ENNReal.ofReal p) (noiseLaw N) ≤
      ENNReal.ofReal (2 * Real.sqrt p * B) := by
  refine (gaussLinear_eLpNorm_le d hp).trans (ENNReal.ofReal_le_ofReal ?_)
  have h : Real.sqrt (∑ y, d y ^ 2) ≤ B := (Real.sqrt_le_left hB).mpr hd
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- A linear form in the noise is square integrable, proof of Lemma 11 [gauge:fields]. -/
private lemma fields_linear_memLp {N : ℕ} [NeZero N] (d : Site N → ℝ) :
    MemLp (fun V => ∑ y, d y * V y) 2 (noiseLaw N) := by
  refine memLp_finsetSum _ fun y _ => MemLp.const_mul ?_ (d y)
  exact (ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) y)

/-- The second moment of a linear form in the noise, (3.4) [gauge:counter]. -/
private lemma fields_linear_sq {N : ℕ} [NeZero N] (d : Site N → ℝ) :
    ∫ V, (∑ y, d y * V y) ^ 2 ∂noiseLaw N = ∑ y, d y ^ 2 := by
  have hX : ∀ y : Site N, MemLp (fun t : ℝ => d y * t) 2 (ProbabilityTheory.gaussianReal 0 1) :=
    fun y => (ProbabilityTheory.memLp_id_gaussianReal 2).const_mul (d y)
  have hv := ProbabilityTheory.variance_sum_pi
    (μ := fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) hX
  have hmean : ∫ V, (∑ y, d y * V y) ∂noiseLaw N = 0 := by
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun y _ => ?_
      have h0 : ∫ V, V y ∂noiseLaw N = 0 :=
        (integral_comp_eval (μ := fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) (i := y)
          aestronglyMeasurable_id).trans ProbabilityTheory.integral_id_gaussianReal
      rw [integral_const_mul, h0, mul_zero]
    · intro y _
      refine Integrable.const_mul ?_ (d y)
      exact ((ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
        (measurePreserving_eval (fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) y)
        ).integrable one_le_two
  rw [← ProbabilityTheory.variance_of_integral_eq_zero
    (fields_linear_memLp d).aestronglyMeasurable.aemeasurable hmean]
  have e : (fun V : Site N → ℝ => ∑ y, d y * V y) = ∑ y, fun V : Site N → ℝ => d y * V y := by
    funext V
    rw [Finset.sum_apply]
  rw [e]
  refine hv.trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_fun_id_gaussianReal,
    NNReal.coe_one, mul_one]

/-- The mean square of a field with a Hermitian multiplier, (3.4) [gauge:counter]. -/
private lemma fields_sq_mean {N : ℕ} [NeZero N] (a : Site N → ℂ)
    (ha : ∀ q, (starRingEnd ℂ) (a (-q)) = a q) (x : Site N) :
    ∫ V, gridMult a V x ^ 2 ∂noiseLaw N = ∑ q, ‖a q‖ ^ 2 := by
  obtain ⟨c, hV, hc⟩ := fields_repr a
  have hc' : ∀ x y, (c x y : ℂ) = (N : ℂ)⁻¹ * ∑ q, a q * phase N q x * phase N q (-y) := by
    intro x y
    rw [hc]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ha q, add_self_div_two]
  simp only [hV]
  rw [fields_linear_sq, (fields_sq_coeff a c hc').1 x]

/-- The field with multiplier `a` at a site is a measurable function of the noise, proof of
Lemma 11 [gauge:fields]. -/
private lemma fields_measurable_mult {N : ℕ} [NeZero N] (a : Site N → ℂ) (x : Site N) :
    Measurable fun V => gridMult a V x := by
  unfold gridMult gridHat
  fun_prop

/-! ### Linear fields -/

/-- The sum of `⟨k⟩⁻⁴` over the frequencies is bounded uniformly in the mesh, proof of
Lemma 11 [gauge:fields]. -/
private lemma fields_sum_four : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N],
    (∀ k : Site N, (1 + freqSq k) ^ 2 ≠ 0) ∧ ∑ k : Site N, ((1 + freqSq k) ^ 2)⁻¹ ≤ C := by
  obtain ⟨C, hC, h⟩ := latticeSum_log (θ := 1) one_pos
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C / Real.log 2, div_pos hC hl, fun N _ => ⟨fun k => ?_, ?_⟩⟩
  · have hk := fields_freqSq_nonneg k
    positivity
  rw [le_div_iff₀ hl, Finset.sum_mul]
  refine (Finset.sum_le_sum fun k _ => ?_).trans (h N)
  have hk := fields_freqSq_nonneg k
  have e : ((1 + freqSq k) ^ 2)⁻¹ = (1 + freqSq k) ^ (-(1 + 1) : ℝ) := by
    rw [Real.rpow_neg (by positivity), one_add_one_eq_two, Real.rpow_two]
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  exact Real.log_le_log two_pos (le_add_of_nonneg_right (Real.sqrt_nonneg _))

/-- A field with multiplier at most `A⟨k⟩⁻²` has bounded values and increments of size
`r^{7/8}` in every `L^p`, proof of Lemma 11 [gauge:fields] and of (8.5) [disp:proxy:5]. -/
theorem gridMult_eLpNorm_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (a : Site N → ℂ) (A : ℝ),
    (∀ k, ‖a k‖ ≤ A * (1 + freqSq k)⁻¹) → ∀ p : ℝ, 1 ≤ p → ∀ x y : Site N,
      eLpNorm (fun V => gridMult a V x) (ENNReal.ofReal p) (noiseLaw N) ≤
          ENNReal.ofReal (C * A * Real.sqrt p) ∧
        eLpNorm (fun V => gridMult a V x - gridMult a V y) (ENNReal.ofReal p) (noiseLaw N) ≤
          ENNReal.ofReal (C * A * Real.sqrt p * gridDist x y ^ (7 / 8 : ℝ)) := by
  obtain ⟨C4, hC4, h4⟩ := fields_sum_four
  obtain ⟨Ci, hCi, hi⟩ := latticeSum_increment
  refine ⟨2 * (Real.sqrt C4 + Real.sqrt Ci), by positivity, fun N _ a A ha p hp x y => ?_⟩
  have hA : 0 ≤ A := by
    have h := (norm_nonneg (a 0)).trans (ha 0)
    have h0 : freqSq (0 : Site N) = 0 := by simp [freqSq]
    rw [h0] at h
    simpa using h
  obtain ⟨c, hV, hc⟩ := fields_repr a
  obtain ⟨hsq, hinc⟩ := fields_sq_coeff _ c hc
  have hβ : ∀ q : Site N,
      ‖(a q + (starRingEnd ℂ) (a (-q))) / 2‖ ^ 2 ≤ A ^ 2 * ((1 + freqSq q) ^ 2)⁻¹ := by
    intro q
    have h := fields_herm_le a (fun t => A * (1 + t)⁻¹) ha q
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [mul_pow, inv_pow] at this
  have h1 : ∑ y, c x y ^ 2 ≤ (A * Real.sqrt C4) ^ 2 := by
    rw [hsq, mul_pow, Real.sq_sqrt hC4.le]
    refine (Finset.sum_le_sum fun q _ => hβ q).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h4 N).2 (sq_nonneg A)
  have hr0 : 0 ≤ gridDist x y := by
    unfold gridDist
    positivity
  have h2 : ∑ z, (c x z - c y z) ^ 2 ≤
      (A * Real.sqrt Ci * gridDist x y ^ (7 / 8 : ℝ)) ^ 2 := by
    have e : (gridDist x y ^ (7 / 8 : ℝ)) ^ 2 = gridDist x y ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_mul_natCast hr0]
      norm_num
    rw [hinc, mul_pow, mul_pow, Real.sq_sqrt hCi.le, e, mul_assoc]
    refine (Finset.sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_right (hβ q) (sq_nonneg _)).trans ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hi N x y) (sq_nonneg A)
  have hR : 0 ≤ gridDist x y ^ (7 / 8 : ℝ) := Real.rpow_nonneg hr0 _
  constructor
  · simp only [hV]
    refine (fields_linear_le (c x) hp (by positivity) h1).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ 2 * Real.sqrt Ci * A * Real.sqrt p := by positivity
    linear_combination this
  · have e : (fun V => gridMult a V x - gridMult a V y) =
        fun V => ∑ z, (c x z - c y z) * V z := by
      funext V
      rw [hV, hV, ← Finset.sum_sub_distrib]
      simp only [sub_mul]
    rw [e]
    refine (fields_linear_le _ hp (by positivity) h2).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ 2 * Real.sqrt C4 * A * Real.sqrt p * gridDist x y ^ (7 / 8 : ℝ) := by positivity
    linear_combination this

/-! ### Quadratic fields -/

/-- The centred square of a linear form is a centred quadratic Gaussian polynomial,
(3.9) [gauge:wick]. -/
private lemma fields_sq_sub {N : ℕ} [NeZero N] (d V : Site N → ℝ) :
    (∑ y, d y * V y) ^ 2 - ∑ y, d y ^ 2 =
      ∑ y, ∑ y', d y * d y' * (V y * V y' - if y = y' then 1 else 0) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  · simp [sq]

/-- The Fourier coefficient of a quadratic polynomial family, (3.9) [gauge:wick]. -/
private lemma fields_hat_quad {N : ℕ} [NeZero N] (c : Site N → Site N → ℝ)
    (Δ : Site N → Site N → ℝ) (k : Site N) :
    gridHat (fun x => ((∑ y, ∑ y', c x y * c x y' * Δ y y' : ℝ) : ℂ)) k =
      ∑ y, ∑ y', (((N : ℂ) ^ 2)⁻¹ * ∑ x, star (phase N k x) * ((c x y : ℂ) * c x y')) *
        (Δ y y' : ℂ) := by
  simp only [gridHat, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x _ => by ring

/-- The coefficient matrix of a Fourier coefficient of the square, as a convolution of the
multiplier, (3.9) [gauge:wick]. -/
private lemma fields_kernel {N : ℕ} [NeZero N] (β : Site N → ℂ) (c : Site N → Site N → ℝ)
    (hc : ∀ x y, (c x y : ℂ) = (N : ℂ)⁻¹ * ∑ q, β q * phase N q x * phase N q (-y))
    (k y y' : Site N) :
    ((N : ℂ) ^ 2)⁻¹ * ∑ x, star (phase N k x) * ((c x y : ℂ) * c x y') =
      (N : ℂ)⁻¹ * ((N : ℂ)⁻¹ *
        ∑ q, (β q * β (k - q) * phase N (k - q) (-y')) * phase N q (-y)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have horth : ∀ q q' : Site N, ∑ x, star (phase N k x) * (phase N q x * phase N q' x) =
      if q' = k - q then (N : ℂ) ^ 2 else 0 := by
    intro q q'
    have h : ∀ x, star (phase N k x) * (phase N q x * phase N q' x) =
        phase N (-k + q + q') x := by
      intro x
      rw [fields_phase_add_freq, fields_phase_add_freq, fields_phase_neg_freq,
        starRingEnd_apply, mul_assoc]
    rw [Finset.sum_congr rfl fun x _ => h x, phase_sum]
    have e : -k + q + q' = 0 ↔ q' = k - q := by
      rw [eq_sub_iff_add_eq', add_assoc, neg_add_eq_zero, eq_comm]
    simp only [e]
  have hsum : ∑ x, star (phase N k x) * ((c x y : ℂ) * c x y') =
      (N : ℂ)⁻¹ * (N : ℂ)⁻¹ * ∑ q, ∑ q', β q * β q' * phase N q (-y) * phase N q' (-y') *
        ∑ x, star (phase N k x) * (phase N q x * phase N q' x) := by
    have h : ∀ x, star (phase N k x) * ((c x y : ℂ) * c x y') =
        (N : ℂ)⁻¹ * (N : ℂ)⁻¹ * ∑ q, ∑ q', β q * β q' * phase N q (-y) * phase N q' (-y') *
          (star (phase N k x) * (phase N q x * phase N q' x)) := by
      intro x
      rw [hc, hc, mul_mul_mul_comm, Finset.sum_mul_sum, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q' _ => by ring
    rw [Finset.sum_congr rfl fun x _ => h x, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q' _ => by rw [Finset.mul_sum]
  rw [hsum]
  simp only [horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul]
  have e : ∑ q, β q * β (k - q) * phase N q (-y) * phase N (k - q) (-y') =
      ∑ q, (β q * β (k - q) * phase N (k - q) (-y')) * phase N q (-y) :=
    Finset.sum_congr rfl fun q _ => by ring
  rw [e]
  field_simp

/-- The square sum of the coefficient matrix, the two pairings of (3.9) [gauge:wick]. -/
private lemma fields_kernel_sq {N : ℕ} [NeZero N] (β : Site N → ℂ) (k : Site N)
    (M : Site N → Site N → ℂ)
    (hM : ∀ y y', M y y' = (N : ℂ)⁻¹ * ((N : ℂ)⁻¹ *
      ∑ q, (β q * β (k - q) * phase N (k - q) (-y')) * phase N q (-y))) :
    ∑ y, ∑ y', ‖M y y'‖ ^ 2 = ∑ q, ‖β q‖ ^ 2 * ‖β (k - q)‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h1 : ∀ y', ∑ y, ‖M y y'‖ ^ 2 =
      ((N : ℝ) ^ 2)⁻¹ * ∑ q, ‖β q‖ ^ 2 * ‖β (k - q)‖ ^ 2 := by
    intro y'
    have h2 : ∀ y, ‖M y y'‖ ^ 2 = ((N : ℝ) ^ 2)⁻¹ *
        ‖(N : ℂ)⁻¹ * ∑ q, (β q * β (k - q) * phase N (k - q) (-y')) * phase N q (-y)‖ ^ 2 := by
      intro y
      rw [hM, norm_mul, mul_pow, norm_inv, Complex.norm_natCast, inv_pow]
    rw [Finset.sum_congr rfl fun y _ => h2 y, ← Finset.mul_sum, fields_parseval]
    simp only [norm_mul, fields_norm_phase, mul_one, mul_pow]
  have hcard : (Fintype.card (Site N) : ℝ) = (N : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  rw [Finset.sum_comm, Finset.sum_congr rfl fun y' _ => h1 y', Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hcard, mul_inv_cancel_left₀ (pow_ne_zero 2 hN)]

/-- Moments of a complex quadratic Gaussian polynomial, by its real and imaginary parts, proof of
Lemma 11 [gauge:fields]. -/
private lemma fields_chaos_le {N : ℕ} [NeZero N] (M : Site N → Site N → ℂ)
    (hsym : ∀ y y', M y y' = M y' y) {p : ℝ} (hp : 1 ≤ p) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∑ y, ∑ y', ‖M y y'‖ ^ 2 ≤ B ^ 2) :
    eLpNorm (fun V => ∑ y, ∑ y', M y y' *
        ((V y * V y' - if y = y' then 1 else 0 : ℝ) : ℂ)) (ENNReal.ofReal p) (noiseLaw N) ≤
      ENNReal.ofReal (20 * p * B) := by
  set A1 : Matrix (Site N) (Site N) ℝ := Matrix.of fun y y' => (M y y').re with hA1
  set A2 : Matrix (Site N) (Site N) ℝ := Matrix.of fun y y' => (M y y').im with hA2
  have hs1 : A1.IsSymm := Matrix.IsSymm.ext fun i j => by simp [hA1, hsym i j]
  have hs2 : A2.IsSymm := Matrix.IsSymm.ext fun i j => by simp [hA2, hsym i j]
  have hHS : ∀ A : Matrix (Site N) (Site N) ℝ, (∀ i j, |A i j| ≤ ‖M i j‖) → matrixHS A ≤ B := by
    intro A hA
    refine (Real.sqrt_le_left hB).mpr (le_trans ?_ hM)
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
  have h1 : matrixHS A1 ≤ B := hHS A1 fun i j => Complex.abs_re_le_norm _
  have h2 : matrixHS A2 ≤ B := hHS A2 fun i j => Complex.abs_im_le_norm _
  have hm : ∀ A : Matrix (Site N) (Site N) ℝ,
      Measurable fun V : Site N → ℝ => (gaussChaos A V : ℂ) := by
    intro A
    unfold gaussChaos
    fun_prop
  have hb : ∀ A : Matrix (Site N) (Site N) ℝ, A.IsSymm → matrixHS A ≤ B →
      eLpNorm (fun V => (gaussChaos A V : ℂ)) (ENNReal.ofReal p) (noiseLaw N) ≤
        ENNReal.ofReal (10 * p * B) := by
    intro A hA hAB
    have hr : Measurable (gaussChaos A) := by
      unfold gaussChaos
      fun_prop
    rw [eLpNorm_congr_norm_ae (g := gaussChaos A) (hm A).aestronglyMeasurable
      hr.aestronglyMeasurable (Filter.Eventually.of_forall fun V => Complex.norm_real _)]
    exact (gaussChaos_eLpNorm_le hA hp).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hAB (by linarith)))
  have e : (fun V => ∑ y, ∑ y', M y y' *
      ((V y * V y' - if y = y' then 1 else 0 : ℝ) : ℂ)) =
      (fun V => (gaussChaos A1 V : ℂ)) + Complex.I • fun V => (gaussChaos A2 V : ℂ) := by
    funext V
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gaussChaos, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← Complex.re_add_im (M i j)]
    simp only [hA1, hA2, Matrix.of_apply]
    ring
  rw [e]
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul]
  refine (add_le_add (hb A1 hs1 h1) (hb A2 hs2 h2)).trans (le_of_eq ?_)
  have h0 : 0 ≤ 10 * p * B := mul_nonneg (by linarith) hB
  rw [← ENNReal.ofReal_add h0 h0]
  congr 1
  ring

/-- (3.9) [gauge:wick] and (8.7) [disp:proxy:7]: the Fourier coefficients of the centred square of
a field with multiplier at most `A⟨k⟩⁻¹`, in every `L^p`. -/
theorem gridMult_sq_hat_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (b : Site N → ℂ) (A : ℝ),
    (∀ k, ‖b k‖ ≤ A * (1 + freqSq k) ^ (-(1 / 2) : ℝ)) → ∀ p : ℝ, 1 ≤ p → ∀ k : Site N,
      eLpNorm (fun V => gridHat (fun x => ((gridMult b V x ^ 2 -
          ∫ V', gridMult b V' x ^ 2 ∂noiseLaw N : ℝ) : ℂ)) k)
        (ENNReal.ofReal p) (noiseLaw N) ≤
        ENNReal.ofReal (C * p * A ^ 2 * Real.sqrt
          (Real.log (2 + Real.sqrt (freqSq k)) * (1 + freqSq k)⁻¹)) := by
  obtain ⟨C2, hC2, h2⟩ := latticeConv_two
  refine ⟨20 * Real.sqrt C2, by positivity, fun N _ b A hb p hp k => ?_⟩
  have hA : 0 ≤ A := by
    have h := (norm_nonneg (b 0)).trans (hb 0)
    have h0 : freqSq (0 : Site N) = 0 := by simp [freqSq]
    rw [h0] at h
    simpa using h
  obtain ⟨c, hV, hc⟩ := fields_repr b
  set β : Site N → ℂ := fun q => (b q + (starRingEnd ℂ) (b (-q))) / 2 with hβdef
  set M : Site N → Site N → ℂ := fun y y' =>
    ((N : ℂ) ^ 2)⁻¹ * ∑ x, star (phase N k x) * ((c x y : ℂ) * c x y') with hMdef
  have hexp : (fun V => gridHat (fun x => ((gridMult b V x ^ 2 -
      ∫ V', gridMult b V' x ^ 2 ∂noiseLaw N : ℝ) : ℂ)) k) =
      fun V => ∑ y, ∑ y', M y y' * ((V y * V y' - if y = y' then 1 else 0 : ℝ) : ℂ) := by
    funext V
    have h : ∀ x, gridMult b V x ^ 2 - ∫ V', gridMult b V' x ^ 2 ∂noiseLaw N =
        ∑ y, ∑ y', c x y * c x y' * (V y * V y' - if y = y' then 1 else 0) := by
      intro x
      simp only [hV]
      rw [fields_linear_sq, fields_sq_sub]
    simp only [h]
    exact fields_hat_quad c _ k
  rw [hexp]
  have hsym : ∀ y y', M y y' = M y' y := fun y y' => by
    simp only [hMdef, mul_comm (c _ y : ℂ)]
  have hker := fields_kernel_sq β k M fun y y' => fields_kernel β c hc k y y'
  set L : ℝ := Real.log (2 + Real.sqrt (freqSq k)) * (1 + freqSq k)⁻¹ with hL
  have hL0 : 0 ≤ L := by
    have h1 : 0 ≤ Real.log (2 + Real.sqrt (freqSq k)) :=
      Real.log_nonneg (by linarith [Real.sqrt_nonneg (freqSq k)])
    have h3 := fields_freqSq_nonneg k
    positivity
  have hβ : ∀ q : Site N, ‖β q‖ ^ 2 ≤ A ^ 2 * (1 + freqSq q)⁻¹ := by
    intro q
    have h := fields_herm_le b (fun t => A * (1 + t) ^ (-(1 / 2) : ℝ)) hb q
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    have hq := fields_freqSq_nonneg q
    have e : ((1 + freqSq q) ^ (-(1 / 2) : ℝ)) ^ 2 = (1 + freqSq q)⁻¹ := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num [Real.rpow_neg_one]
    rwa [mul_pow, e] at h'
  have hS : ∑ y, ∑ y', ‖M y y'‖ ^ 2 ≤ (A ^ 2 * Real.sqrt C2 * Real.sqrt L) ^ 2 := by
    rw [hker, mul_pow, mul_pow, Real.sq_sqrt hC2.le, Real.sq_sqrt hL0]
    have hterm : ∀ q : Site N, ‖β q‖ ^ 2 * ‖β (k - q)‖ ^ 2 ≤
        A ^ 4 * (1 / ((1 + freqSq q) * (1 + freqSq (k - q)))) := by
      intro q
      have hq := fields_freqSq_nonneg q
      refine (mul_le_mul (hβ q) (hβ (k - q)) (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [one_div, mul_inv]
      ring
    refine (Finset.sum_le_sum fun q _ => hterm q).trans ?_
    rw [← Finset.mul_sum, ← pow_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((h2 N k).trans (le_of_eq ?_)) (by positivity)
    rw [hL, div_eq_mul_inv, mul_assoc]
  refine (fields_chaos_le M hsym hp (by positivity) hS).trans (le_of_eq ?_)
  congr 1
  ring

/-! ### Directed gradients -/

/-- The squared distance of a character of `ℤ/N` from one, §3.1 [ext:2.1]. -/
private lemma fields_norm_char_sub_one {N : ℕ} [NeZero N] (j : ZMod N) :
    ‖(ZMod.stdAddChar j : ℂ) - 1‖ ^ 2 = 4 * Real.sin (Real.pi * j.val / N) ^ 2 := by
  have h : (ZMod.stdAddChar j : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * j.val / N : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  have harg : 2 * Real.pi * j.val / N / 2 = Real.pi * j.val / N := by ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, harg, Real.norm_eq_abs, sq_abs]
  ring

/-- The symbol `ρ(k)` through the characters at the two unit steps, §3.1 [ext:2.1]. -/
private lemma fields_symbol_steps {N : ℕ} [NeZero N] (k : Site N) :
    (N : ℝ) ^ 2 * (‖phase N k (1, 0) - 1‖ ^ 2 + ‖phase N k (0, 1) - 1‖ ^ 2) = gridSymbol k := by
  have h1 : phase N k (1, 0) = ZMod.stdAddChar k.1 := by
    simp [phase]
  have h2 : phase N k (0, 1) = ZMod.stdAddChar k.2 := by
    simp [phase]
  rw [h1, h2, fields_norm_char_sub_one, fields_norm_char_sub_one, gridSymbol]
  ring

/-- Conjugation keeps the distance from one, §3.1 [ext:2.1]. -/
private lemma fields_norm_conj_sub_one (z : ℂ) : ‖z - 1‖ = ‖(starRingEnd ℂ) z - 1‖ := by
  have h : (starRingEnd ℂ) z - 1 = (starRingEnd ℂ) (z - 1) := by rw [map_sub, map_one]
  rw [h, RCLike.norm_conj]

/-- The distance from one is the same for a step and for its opposite, §3.1 [ext:2.1]. -/
private lemma fields_norm_step_neg {N : ℕ} [NeZero N] (k e : Site N) :
    ‖phase N k (-e) - 1‖ = ‖phase N k e - 1‖ := by
  rw [fields_phase_neg_site, ← fields_norm_conj_sub_one]

/-- The symbol `ρ` is even, §3.1 [ext:2.1]. -/
private lemma fields_symbol_neg {N : ℕ} [NeZero N] (k : Site N) :
    gridSymbol (-k) = gridSymbol k := by
  have h : ∀ u : Site N, ‖phase N (-k) u - 1‖ = ‖phase N k u - 1‖ := fun u => by
    rw [fields_phase_neg_freq, ← fields_norm_conj_sub_one]
  rw [← fields_symbol_steps, ← fields_symbol_steps, h, h]

/-- The symbol `ρ` is nonnegative, §3.1 [ext:2.1]. -/
private lemma fields_symbol_nonneg {N : ℕ} [NeZero N] (k : Site N) : 0 ≤ gridSymbol k := by
  unfold gridSymbol
  positivity

/-- The gradient `N(X_{x+e} - X_x)` is the field with multiplier `N(e_k(e) - 1)/(1 + ρ(k))`,
proof of Lemma 11 [gauge:fields]. -/
private lemma fields_gradient_eq {N : ℕ} [NeZero N] (e : Site N) (V : Site N → ℝ) (x : Site N) :
    N * (gridField V (x + e) - gridField V x) =
      gridMult (fun k => (N : ℂ) * (phase N k e - 1) * ((1 + gridSymbol k : ℝ) : ℂ)⁻¹) V x := by
  simp only [gridField, gridMult]
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib, ← Complex.re_ofReal_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fields_phase_add_site, Complex.ofReal_natCast]
  ring

/-- The multiplier of a directed gradient is at most `⟨k⟩⁻¹`, proof of
Lemma 11 [gauge:fields]. -/
private lemma fields_gradient_le {N : ℕ} [NeZero N] {e : Site N}
    (he : e = (1, 0) ∨ e = -(1, 0) ∨ e = (0, 1) ∨ e = -(0, 1)) (k : Site N) :
    ((1 + gridSymbol k : ℝ) : ℂ) ≠ 0 ∧
      ‖(N : ℂ) * (phase N k e - 1) * ((1 + gridSymbol k : ℝ) : ℂ)⁻¹‖ ≤
        (1 + freqSq k) ^ (-(1 / 2) : ℝ) := by
  have hρ := fields_symbol_nonneg k
  refine ⟨Complex.ofReal_ne_zero.mpr (by positivity), ?_⟩
  have hf := fields_freqSq_nonneg k
  have hfρ : freqSq k ≤ gridSymbol k := by
    have := (gridSymbol_bounds k).1
    linarith
  have h1 : 0 ≤ (N : ℝ) ^ 2 * ‖phase N k (1, 0) - 1‖ ^ 2 := by positivity
  have h2 : 0 ≤ (N : ℝ) ^ 2 * ‖phase N k (0, 1) - 1‖ ^ 2 := by positivity
  have hsq : (N : ℝ) ^ 2 * ‖phase N k e - 1‖ ^ 2 ≤ gridSymbol k := by
    rw [← fields_symbol_steps k, mul_add]
    rcases he with h | h | h | h <;> rw [h]
    · exact le_add_of_nonneg_right h2
    · rw [fields_norm_step_neg]
      exact le_add_of_nonneg_right h2
    · exact le_add_of_nonneg_left h1
    · rw [fields_norm_step_neg]
      exact le_add_of_nonneg_left h1
  have hstep : (N : ℝ) * ‖phase N k e - 1‖ ≤ Real.sqrt (gridSymbol k) :=
    Real.le_sqrt_of_sq_le (by rwa [mul_pow])
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_of_nonneg (by positivity),
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  calc (N : ℝ) * ‖phase N k e - 1‖ * (1 + gridSymbol k)⁻¹
      ≤ Real.sqrt (1 + gridSymbol k) * (1 + gridSymbol k)⁻¹ := by
        refine mul_le_mul_of_nonneg_right
          (hstep.trans (Real.sqrt_le_sqrt (by linarith))) (by positivity)
    _ = (Real.sqrt (1 + gridSymbol k))⁻¹ := by
        rw [← div_eq_mul_inv, Real.sqrt_div_self]
    _ ≤ (Real.sqrt (1 + freqSq k))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by linarith))

/-- The four directed unit steps of the grid, proof of Lemma 11 [gauge:fields]. -/
private lemma fields_step_cases {N : ℕ} (i : Fin 4) :
    let e : Site N := ![(1, 0), -(1, 0), (0, 1), -(0, 1)] i
    e = (1, 0) ∨ e = -(1, 0) ∨ e = (0, 1) ∨ e = -(0, 1) := by
  fin_cases i <;> simp

/-- `Q_x` is half the sum of the squares of the four directed gradients, (3.4)
[gauge:counter]. -/
private lemma fields_quad_eq {N : ℕ} [NeZero N] (V : Site N → ℝ) (x : Site N) :
    gridQuad (gridField V) x = 1 / 2 * ∑ i : Fin 4,
      gridMult (fun k => (N : ℂ) * (phase N k (![(1, 0), -(1, 0), (0, 1), -(0, 1)] i) - 1) *
        ((1 + gridSymbol k : ℝ) : ℂ)⁻¹) V x ^ 2 := by
  simp only [← fields_gradient_eq]
  simp only [gridQuad, nbrSum, Fin.sum_univ_four, Matrix.cons_val, sub_eq_add_neg x]
  ring

/-- The means of the squares of the four directed gradients add up to `2 c_N`,
(3.4) [gauge:counter]. -/
private lemma fields_quad_mean {N : ℕ} [NeZero N] (x : Site N) :
    ∑ i : Fin 4, ∫ V, gridMult (fun k => (N : ℂ) *
        (phase N k (![(1, 0), -(1, 0), (0, 1), -(0, 1)] i) - 1) *
          ((1 + gridSymbol k : ℝ) : ℂ)⁻¹) V x ^ 2 ∂noiseLaw N = 2 * gridCounter N := by
  have hherm : ∀ e q : Site N,
      (starRingEnd ℂ) ((N : ℂ) * (phase N (-q) e - 1) * ((1 + gridSymbol (-q) : ℝ) : ℂ)⁻¹) =
        (N : ℂ) * (phase N q e - 1) * ((1 + gridSymbol q : ℝ) : ℂ)⁻¹ := by
    intro e q
    rw [fields_symbol_neg, fields_phase_neg_freq]
    simp only [map_mul, map_sub, map_one, map_inv₀, map_natCast, Complex.conj_conj,
      Complex.conj_ofReal]
  rw [Finset.sum_congr rfl fun i _ => fields_sq_mean _ (hherm _) x, Finset.sum_comm,
    gridCounter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hρ := fields_symbol_nonneg q
  have hnorm : ∀ e : Site N,
      ‖(N : ℂ) * (phase N q e - 1) * ((1 + gridSymbol q : ℝ) : ℂ)⁻¹‖ ^ 2 =
        (N : ℝ) ^ 2 * ‖phase N q e - 1‖ ^ 2 * ((1 + gridSymbol q) ^ 2)⁻¹ := by
    intro e
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
      Complex.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow]
  simp only [hnorm, Fin.sum_univ_four, Matrix.cons_val, fields_norm_step_neg]
  rw [div_eq_mul_inv]
  linear_combination 2 * ((1 + gridSymbol q) ^ 2)⁻¹ * fields_symbol_steps q

/-- `c_N = E Q_x`, (3.4) [gauge:counter]. -/
theorem gridQuad_mean {N : ℕ} [NeZero N] (x : Site N) :
    ∫ V, gridQuad (gridField V) x ∂noiseLaw N = gridCounter N := by
  have hint : ∀ a : Site N → ℂ, Integrable (fun V => gridMult a V x ^ 2) (noiseLaw N) := by
    intro a
    obtain ⟨c, hV, -⟩ := fields_repr a
    simp only [hV]
    exact (fields_linear_memLp (c x)).integrable_sq
  simp only [fields_quad_eq]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hint _, fields_quad_mean]
  ring

/-! ### The variables of §3.2 -/

/-- (3.8) [gauge:tails], first bound, for `X = Y / σ`. -/
theorem gridField_holder_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (p : ℝ), 2 ≤ p →
    eLpNorm (fun V => holderNorm (3 / 4) (gridField (N := N) V)) (ENNReal.ofReal p) (noiseLaw N) ≤
      ENNReal.ofReal (C * Real.sqrt p) := by
  obtain ⟨C1, hC1, h1⟩ := gridMult_eLpNorm_le
  obtain ⟨Ch, hCh, hh⟩ := holderSemi_eLpNorm_le (α := 3 / 4) (α' := 7 / 8) (by norm_num)
    (by norm_num)
  refine ⟨C1 * (1 + 2 * Ch), by positivity, fun N _ p hp => ?_⟩
  have hp1 : 1 ≤ p := by linarith
  have ha : ∀ k : Site N, ‖((1 + gridSymbol k : ℝ) : ℂ)⁻¹‖ ≤ 1 * (1 + freqSq k)⁻¹ := by
    intro k
    have hρ := fields_symbol_nonneg k
    have hf := fields_freqSq_nonneg k
    have hfρ : freqSq k ≤ gridSymbol k := by
      have := (gridSymbol_bounds k).1
      linarith
    rw [one_mul, norm_inv, Complex.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (by linarith)
  have hfield : ∀ (V : Site N → ℝ) (x : Site N),
      gridField V x = gridMult (fun k => ((1 + gridSymbol k : ℝ) : ℂ)⁻¹) V x := fun _ _ => rfl
  have hprob : IsProbabilityMeasure (noiseLaw N) := by
    unfold noiseLaw
    infer_instance
  have hm : ∀ x : Site N, Measurable fun V => gridField V x := fun x =>
    fields_measurable_mult _ x
  have hsemi : eLpNorm (fun V => holderSemi (3 / 4) fun x : Site N => gridField V x)
      (ENNReal.ofReal p) (noiseLaw N) ≤ ENNReal.ofReal (Ch * C1 * Real.sqrt p) := by
    refine hh N (noiseLaw N) (fun x V => gridField V x) C1 hC1.le (fun q hq x y => ?_) p hp
    have h := (h1 N _ 1 ha q (by linarith) x y).2
    rw [mul_one] at h
    exact h
  have hpoint : eLpNorm (fun V => gridField V (0 : Site N)) (ENNReal.ofReal p) (noiseLaw N) ≤
      ENNReal.ofReal (C1 * Real.sqrt p) := by
    have h := (h1 N _ 1 ha p hp1 0 0).1
    rw [mul_one] at h
    exact h
  have hsm : Measurable fun V => holderSemi (3 / 4) fun x : Site N => gridField V x := by
    unfold holderSemi
    exact Measurable.iSup fun q => (((hm q.1).sub (hm q.2)).norm).div_const _
  have hNm : Measurable fun V => holderNorm (3 / 4) (gridField (N := N) V) := by
    unfold holderNorm
    exact (Measurable.iSup fun x => (hm x).norm).add hsm
  have hle : ∀ V : Site N → ℝ, ‖holderNorm (3 / 4) (gridField V)‖ ≤
      ‖gridField V (0 : Site N)‖ + 2 * holderSemi (3 / 4) (fun x : Site N => gridField V x) := by
    intro V
    have h0 := holderNorm_bounds (α := 3 / 4) (by norm_num) (gridField (N := N) V) 0 0
    rw [Real.norm_of_nonneg ((norm_nonneg _).trans h0.1), Real.norm_eq_abs]
    exact holderNorm_le_point (by norm_num) _ 0
  refine (eLpNorm_mono_real hNm.aestronglyMeasurable hle).trans ?_
  have e : (fun V : Site N → ℝ => ‖gridField V (0 : Site N)‖ +
      2 * holderSemi (3 / 4) (fun x : Site N => gridField V x)) =
      (fun V => ‖gridField V (0 : Site N)‖) +
        (2 : ℝ) • fun V => holderSemi (3 / 4) fun x : Site N => gridField V x := by
    funext V
    simp
  rw [e]
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp1)).trans ?_
  rw [eLpNorm_norm _ (hm 0).aestronglyMeasurable, eLpNorm_const_smul, ← ofReal_norm,
    Real.norm_two]
  refine (add_le_add hpoint (mul_le_mul_right hsemi _)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- (3.8) [gauge:tails], second bound, for `Z = Q - c_N` in `H^{-1/4}`. -/
theorem gridQuad_sobolev_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (p : ℝ), 2 ≤ p →
    eLpNorm (fun V => Real.sqrt (sobSq (-(1 / 4)) fun x : Site N =>
        ((gridQuad (gridField V) x - gridCounter N : ℝ) : ℂ))) (ENNReal.ofReal p) (noiseLaw N) ≤
      ENNReal.ofReal (C * p) := by
  obtain ⟨Cs, hCs, hs⟩ := gridMult_sq_hat_le
  obtain ⟨Cl, hCl, hl⟩ := latticeSum_log (θ := 1 / 4) (by norm_num)
  refine ⟨2 * Cs * Real.sqrt Cl, by positivity, fun N _ p hp => ?_⟩
  have hp1 : 1 ≤ p := by linarith
  -- the four directed gradients and their centred squares
  set b : Fin 4 → Site N → ℂ := fun i k => (N : ℂ) *
    (phase N k (![(1, 0), -(1, 0), (0, 1), -(0, 1)] i) - 1) * ((1 + gridSymbol k : ℝ) : ℂ)⁻¹
    with hbdef
  set S : Fin 4 → (Site N → ℝ) → Site N → ℂ := fun i V x =>
    ((gridMult (b i) V x ^ 2 - ∫ V', gridMult (b i) V' x ^ 2 ∂noiseLaw N : ℝ) : ℂ) with hSdef
  set w : Site N → ℝ := fun k =>
    Real.log (2 + Real.sqrt (freqSq k)) * (1 + freqSq k)⁻¹ with hwdef
  have hw : ∀ k, 0 ≤ w k := by
    intro k
    have h1 : 0 ≤ Real.log (2 + Real.sqrt (freqSq k)) :=
      Real.log_nonneg (by linarith [Real.sqrt_nonneg (freqSq k)])
    have h3 := fields_freqSq_nonneg k
    simp only [hwdef]
    positivity
  have hb : ∀ i k, ‖b i k‖ ≤ 1 * (1 + freqSq k) ^ (-(1 / 2) : ℝ) := fun i k => by
    rw [one_mul]
    exact (fields_gradient_le (fields_step_cases i) k).2
  have hmeas : ∀ (i : Fin 4) (k : Site N), Measurable fun V => gridHat (S i V) k := by
    intro i k
    have h := fun x => fields_measurable_mult (b i) x
    simp only [gridHat, hSdef]
    fun_prop
  have hdec : ∀ (V : Site N → ℝ) (k : Site N),
      gridHat (fun x => ((gridQuad (gridField V) x - gridCounter N : ℝ) : ℂ)) k =
        (1 / 2 : ℂ) * ∑ i, gridHat (S i V) k := by
    intro V k
    have h : ∀ x, ((gridQuad (gridField V) x - gridCounter N : ℝ) : ℂ) =
        (1 / 2 : ℂ) * ∑ i, S i V x := by
      intro x
      have hm : ∑ i, ∫ V', gridMult (b i) V' x ^ 2 ∂noiseLaw N = 2 * gridCounter N :=
        fields_quad_mean x
      have hq : gridQuad (gridField V) x = 1 / 2 * ∑ i, gridMult (b i) V x ^ 2 :=
        fields_quad_eq V x
      simp only [hSdef, ← Complex.ofReal_sum, Finset.sum_sub_distrib, hm, hq]
      push_cast
      ring
    simp only [h, gridHat, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  have hZ : ∀ k : Site N,
      eLpNorm (fun V => gridHat (fun x => ((gridQuad (gridField V) x - gridCounter N : ℝ) : ℂ)) k)
        (ENNReal.ofReal p) (noiseLaw N) ≤
        ENNReal.ofReal (2 * Cs * p * Real.sqrt (w k)) := by
    intro k
    have e : (fun V => gridHat (fun x => ((gridQuad (gridField V) x - gridCounter N : ℝ) : ℂ)) k) =
        (1 / 2 : ℂ) • ∑ i, fun V => gridHat (S i V) k := by
      funext V
      rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hdec]
    have hone : ∀ i, eLpNorm (fun V => gridHat (S i V) k) (ENNReal.ofReal p) (noiseLaw N) ≤
        ENNReal.ofReal (Cs * p * Real.sqrt (w k)) := by
      intro i
      have h := hs N (b i) 1 (hb i) p hp1 k
      rwa [one_pow, mul_one] at h
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [e, eLpNorm_const_smul, ← ofReal_norm, hhalf]
    refine (mul_le_mul_right ((eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp1)).trans
      (Finset.sum_le_sum fun i _ => hone i)) _).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring
  -- the Sobolev norm as a square root of a sum of squares, then Minkowski in `L^{p/2}`
  set u : Site N → (Site N → ℝ) → ℝ := fun k V => (1 + freqSq k) ^ (-(1 / 8) : ℝ) *
    ‖gridHat (fun x => ((gridQuad (gridField V) x - gridCounter N : ℝ) : ℂ)) k‖ with hudef
  have hhm : ∀ k : Site N, Measurable fun V =>
      gridHat (fun x => ((gridQuad (gridField V) x - gridCounter N : ℝ) : ℂ)) k := by
    intro k
    simp only [hdec]
    exact (Finset.measurable_sum _ fun i _ => hmeas i k).const_mul _
  have hum : ∀ k, Measurable (u k) := fun k => (hhm k).norm.const_mul _
  have hsob : (fun V => Real.sqrt (sobSq (-(1 / 4)) fun x : Site N =>
      ((gridQuad (gridField V) x - gridCounter N : ℝ) : ℂ))) =
      fun V => ‖∑ k, u k V ^ 2‖ ^ (1 / 2 : ℝ) := by
    funext V
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _), ← Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hf := fields_freqSq_nonneg k
    have e : ((1 + freqSq k) ^ (-(1 / 8) : ℝ)) ^ 2 = (1 + freqSq k) ^ (-(1 / 4) : ℝ) := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    simp only [hudef, mul_pow, e]
  have hu : ∀ k, eLpNorm (u k) (ENNReal.ofReal p) (noiseLaw N) ≤
      ENNReal.ofReal ((1 + freqSq k) ^ (-(1 / 8) : ℝ) * (2 * Cs * p * Real.sqrt (w k))) := by
    intro k
    have hf := fields_freqSq_nonneg k
    have hw0 : 0 ≤ (1 + freqSq k) ^ (-(1 / 8) : ℝ) := Real.rpow_nonneg (by positivity) _
    have e : u k = (1 + freqSq k) ^ (-(1 / 8) : ℝ) • fun V =>
        ‖gridHat (fun x => ((gridQuad (gridField V) x - gridCounter N : ℝ) : ℂ)) k‖ := rfl
    rw [e, eLpNorm_const_smul, eLpNorm_norm _ (hhm k).aestronglyMeasurable, ← ofReal_norm,
      Real.norm_of_nonneg hw0, ENNReal.ofReal_mul hw0]
    exact mul_le_mul_right (hZ k) _
  have hsq : ∀ k, eLpNorm (fun V => u k V ^ 2) (ENNReal.ofReal (p / 2)) (noiseLaw N) ≤
      ENNReal.ofReal (4 * Cs ^ 2 * p ^ 2 * ((1 + freqSq k) ^ (-(1 + 1 / 4) : ℝ) *
        Real.log (2 + Real.sqrt (freqSq k)))) := by
    intro k
    have hf := fields_freqSq_nonneg k
    have e : (fun V => u k V ^ 2) = fun V => ‖u k V‖ ^ (2 : ℝ) := by
      funext V
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have ep : ENNReal.ofReal (p / 2) * ENNReal.ofReal 2 = ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ p two_ne_zero]
    rw [e, eLpNorm_norm_rpow _ (hum k).aestronglyMeasurable two_pos, ep]
    refine (ENNReal.rpow_le_rpow (hu k) zero_le_two).trans (le_of_eq ?_)
    have hw0 : 0 ≤ (1 + freqSq k) ^ (-(1 / 8) : ℝ) := Real.rpow_nonneg (by positivity) _
    have hsw : 0 ≤ Real.sqrt (w k) := Real.sqrt_nonneg _
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hw0 (mul_nonneg (by positivity) hsw))
      zero_le_two, Real.rpow_two]
    congr 1
    have e1 : ((1 + freqSq k) ^ (-(1 / 8) : ℝ)) ^ 2 = (1 + freqSq k) ^ (-(1 / 4) : ℝ) := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    have e2 : (1 + freqSq k) ^ (-(1 + 1 / 4) : ℝ) =
        (1 + freqSq k) ^ (-(1 / 4) : ℝ) * (1 + freqSq k)⁻¹ := by
      rw [← Real.rpow_neg_one (1 + freqSq k), ← Real.rpow_add (by positivity)]
      norm_num
    rw [mul_pow, mul_pow, e1, Real.sq_sqrt (hw k), e2]
    simp only [hwdef]
    ring
  have hsum : eLpNorm (fun V => ∑ k, u k V ^ 2) (ENNReal.ofReal (p / 2)) (noiseLaw N) ≤
      ENNReal.ofReal (4 * Cs ^ 2 * p ^ 2 * Cl) := by
    have e : (fun V => ∑ k, u k V ^ 2) = ∑ k, fun V => u k V ^ 2 := by
      funext V
      rw [Finset.sum_apply]
    have hq : 1 ≤ ENNReal.ofReal (p / 2) := ENNReal.one_le_ofReal.mpr (by linarith)
    rw [e]
    refine (eLpNorm_sum_le hq).trans ((Finset.sum_le_sum fun k _ => hsq k).trans ?_)
    have hnn : ∀ k : Site N, 0 ≤ 4 * Cs ^ 2 * p ^ 2 * ((1 + freqSq k) ^ (-(1 + 1 / 4) : ℝ) *
        Real.log (2 + Real.sqrt (freqSq k))) := by
      intro k
      have hf := fields_freqSq_nonneg k
      have h1 : 0 ≤ Real.log (2 + Real.sqrt (freqSq k)) :=
        Real.log_nonneg (by linarith [Real.sqrt_nonneg (freqSq k)])
      have h2 : 0 ≤ (1 + freqSq k) ^ (-(1 + 1 / 4) : ℝ) := Real.rpow_nonneg (by positivity) _
      positivity
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k, ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hl N) (by positivity))
  have hSm : Measurable fun V => ∑ k, u k V ^ 2 :=
    Finset.measurable_sum _ fun k _ => (hum k).pow_const 2
  have ep : ENNReal.ofReal p * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (p / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_one_div]
  rw [hsob, eLpNorm_norm_rpow _ hSm.aestronglyMeasurable one_half_pos, ep]
  refine (ENNReal.rpow_le_rpow hsum one_half_pos.le).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) one_half_pos.le, ← Real.sqrt_eq_rpow]
  congr 1
  have e : 4 * Cs ^ 2 * p ^ 2 * Cl = (2 * Cs * p) ^ 2 * Cl := by ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

end AndersonEdge
