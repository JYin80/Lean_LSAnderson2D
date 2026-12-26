module

public import AndersonEdge.Form.Lattice
public import AndersonEdge.Mesh.Folding
public import AndersonEdge.Mesh.Offset
public import AndersonEdge.Support.High

/-!
# The high part of the square of the gradient

The square of the scaled gradient splits into a low part, a high part and the cross terms. The
centered high part tends to zero in `L²(H^{-1/4})` and each high derivative has a bounded second
moment in `H^{-1/4}`, uniformly in the grid, §71.2 [ss:support:2].
-/

@[expose] public section

open Anderson2D.Fourier MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {N : ℕ} [NeZero N]

/-- The four directed unit steps of the grid. -/
def gridDir (i : Fin 4) : Site N := ![(1, 0), -(1, 0), (0, 1), -(0, 1)] i

/-- The low or high part of the scaled difference quotient of `massField r V` in one direction. -/
def gradBand (m : ℕ) (b : Bool) (r : ℝ) (i : Fin 4) (V : Site N → ℝ) : Site N → ℝ :=
  gridMult (bandMult m b (gradSymbol r (gridDir i))) V

/-- `Q_l` (`b = true`) and `Q_b` (`b = false`), §71.2 [ss:support:2]. -/
def quadBand (m : ℕ) (b : Bool) (r : ℝ) (V : Site N → ℝ) (x : Site N) : ℝ :=
  2⁻¹ * ∑ i, gradBand m b r i V x ^ 2

/-- `𝔼 Q_b`. -/
def highCounter (N : ℕ) [NeZero N] (m : ℕ) (r : ℝ) : ℝ :=
  ∑ k : Site N with m < torusDist k 0, gridSymbol k / (r ^ 2 + gridSymbol k) ^ 2

/-! ### Frequencies and characters -/

/-- The periodic distance of a frequency from zero is its maximum norm, §3.1 [ext:2.1]. -/
private lemma chaos_torusDist (k : Site N) : torusDist k 0 = lattice_shell k := by
  have hc : ∀ a : ZMod N, cyclicDist a 0 = a.valMinAbs.natAbs := by
    intro a
    rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, sub_zero, zero_sub, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  unfold torusDist lattice_shell
  rw [Prod.fst_zero, Prod.snd_zero, hc, hc]

/-- The maximum norm of a frequency is even, §71.2 [ss:support:2]. -/
private lemma chaos_dist_neg (k : Site N) : torusDist (-k) 0 = torusDist k 0 := by
  rw [chaos_torusDist, chaos_torusDist]
  simp only [lattice_shell, Prod.fst_neg, Prod.snd_neg, ZMod.natAbs_valMinAbs_neg]

omit [NeZero N] in
/-- The squared length of a frequency is nonnegative, §3.1 [ext:2.1]. -/
private lemma chaos_freq_nonneg (k : Site N) : 0 ≤ freqSq k := by
  unfold freqSq
  positivity

/-- `d² ≤ |k|² ≤ 2d²` for the maximum norm `d` of the frequency `k`, §3.1 [ext:2.1]. -/
private lemma chaos_freq_bounds (k : Site N) :
    (torusDist k 0 : ℝ) ^ 2 ≤ freqSq k ∧ freqSq k ≤ 2 * (torusDist k 0 : ℝ) ^ 2 := by
  have h : ∀ z : ℤ, (z.natAbs : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [chaos_torusDist]
  unfold freqSq lattice_shell
  rw [← h k.1.valMinAbs, ← h k.2.valMinAbs, Nat.cast_max]
  rcases le_total (k.1.valMinAbs.natAbs : ℝ) (k.2.valMinAbs.natAbs : ℝ) with h | h
  · rw [max_eq_right h]
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    constructor <;> nlinarith [sq_nonneg (k.1.valMinAbs.natAbs : ℝ)]
  · rw [max_eq_left h]
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    constructor <;> nlinarith [sq_nonneg (k.2.valMinAbs.natAbs : ℝ)]

/-- There are at most `(2m + 1)²` frequencies outside the high band, §71.2 [ss:support:2]. -/
private lemma chaos_card (m : ℕ) :
    (Finset.univ.filter fun k : Site N => ¬ m < torusDist k 0).card ≤ (2 * m + 1) ^ 2 := by
  refine (Finset.card_le_card_of_injOn (fun k : Site N => (k.1.valMinAbs, k.2.valMinAbs))
    (t := Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m) (fun k hk => ?_) ?_).trans_eq ?_
  · have hk' := not_lt.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2
    rw [chaos_torusDist, lattice_shell, max_le_iff] at hk'
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    dsimp only
    omega
  · intro k _ l _ hkl
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hkl
    exact Prod.ext (ZMod.injective_valMinAbs h1) (ZMod.injective_valMinAbs h2)
  · have e : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
    rw [Finset.card_product, Int.card_Icc, e, sq]

/-- Conjugation of a character reflects the site, §3.1 [ext:2.1]. -/
private lemma chaos_phase_star (k x : Site N) : star (phase N k x) = phase N k (-x) := by
  simp only [← starRingEnd_apply, phase, map_mul, Prod.fst_neg, Prod.snd_neg, mul_neg,
    AddChar.map_neg_eq_conj]

/-- Reflecting the frequency conjugates a character, §3.1 [ext:2.1]. -/
private lemma chaos_phase_neg (k x : Site N) :
    phase N (-k) x = (starRingEnd ℂ) (phase N k x) := by
  simp only [phase, map_mul, Prod.fst_neg, Prod.snd_neg, neg_mul, AddChar.map_neg_eq_conj]

/-- A character is additive in the frequency, §3.1 [ext:2.1]. -/
private lemma chaos_phase_add (k l x : Site N) :
    phase N (k + l) x = phase N k x * phase N l x := by
  simp only [phase, Prod.fst_add, Prod.snd_add, add_mul, AddChar.map_add_eq_mul]
  ring

/-- The characters of the grid have modulus one, §3.1 [ext:2.1]. -/
private lemma chaos_phase_norm (k x : Site N) : ‖phase N k x‖ = 1 := by
  simp only [phase, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]

/-! ### The gradient multiplier -/

omit [NeZero N] in
/-- The symbol of `L_N` is nonnegative, §3.1 [ext:2.1]. -/
private lemma chaos_symbol_nonneg (k : Site N) : 0 ≤ gridSymbol k := by
  unfold gridSymbol
  positivity

/-- The symbol of `L_N` is even, §3.1 [ext:2.1]. -/
private lemma chaos_symbol_neg (k : Site N) : gridSymbol (-k) = gridSymbol k := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : ∀ a : ZMod N, Real.sin (Real.pi * (-a).val / N) = Real.sin (Real.pi * a.val / N) := by
    intro a
    rw [ZMod.neg_val]
    split_ifs with h0
    · simp [h0]
    · rw [Nat.cast_sub (ZMod.val_lt a).le, ← Real.sin_pi_sub (Real.pi * a.val / N)]
      congr 1
      field_simp
  simp only [gridSymbol, Prod.fst_neg, Prod.snd_neg, h]

/-- The squared distance of a character of `ℤ/N` from one, §3.1 [ext:2.1]. -/
private lemma chaos_norm_sub_one (j : ZMod N) :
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

omit [NeZero N] in
/-- The four directed steps are the unit steps and their reflections, §71.2 [ss:support:2]. -/
private lemma chaos_dir (i : Fin 4) : (gridDir i : Site N) = (1, 0) ∨
    (gridDir i : Site N) = -(1, 0) ∨ (gridDir i : Site N) = (0, 1) ∨
      (gridDir i : Site N) = -(0, 1) := by
  fin_cases i <;> simp [gridDir]

/-- Over the four directions the squared gradient multipliers add to `2ρ / (r² + ρ)²`, before
(8.7) [disp:proxy:7]. -/
private lemma chaos_dir_sum {r : ℝ} (hr : 0 < r) (q : Site N) :
    ∑ i, ‖gradSymbol r (gridDir i) q‖ ^ 2 =
      2 * (gridSymbol q / (r ^ 2 + gridSymbol q) ^ 2) := by
  have hρ := chaos_symbol_nonneg q
  have hnorm : ∀ e : Site N, ‖gradSymbol r e q‖ ^ 2 =
      (N : ℝ) ^ 2 * ‖phase N q e - 1‖ ^ 2 * ((r ^ 2 + gridSymbol q) ^ 2)⁻¹ := by
    intro e
    rw [gradSymbol, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
      Complex.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow]
  have hneg : ∀ e : Site N, ‖phase N q (-e) - 1‖ = ‖phase N q e - 1‖ := by
    intro e
    have h : phase N q (-e) - 1 = (starRingEnd ℂ) (phase N q e - 1) := by
      rw [map_sub, map_one, starRingEnd_apply, chaos_phase_star]
    rw [h, RCLike.norm_conj]
  have h1 : phase N q (1, 0) = ZMod.stdAddChar q.1 := by simp [phase]
  have h2 : phase N q (0, 1) = ZMod.stdAddChar q.2 := by simp [phase]
  have e0 : (gridDir 0 : Site N) = (1, 0) := by simp [gridDir]
  have e1 : (gridDir 1 : Site N) = -(1, 0) := by simp [gridDir]
  have e2 : (gridDir 2 : Site N) = (0, 1) := by simp [gridDir]
  have e3 : (gridDir 3 : Site N) = -(0, 1) := by simp [gridDir]
  have hsym : gridSymbol q = (N : ℝ) ^ 2 *
      (‖phase N q (1, 0) - 1‖ ^ 2 + ‖phase N q (0, 1) - 1‖ ^ 2) := by
    rw [h1, h2, chaos_norm_sub_one, chaos_norm_sub_one, gridSymbol]
    ring
  rw [Fin.sum_univ_four, e0, e1, e2, e3, hnorm, hnorm, hnorm, hnorm, hneg, hneg, div_eq_mul_inv]
  linear_combination (-2 * ((r ^ 2 + gridSymbol q) ^ 2)⁻¹) * hsym

/-- The high part of the gradient multiplier is Hermitian, §71.2 [ss:support:2]. -/
private lemma chaos_herm (m : ℕ) (r : ℝ) (e q : Site N) :
    (starRingEnd ℂ) (bandMult m false (gradSymbol r e) (-q)) =
      bandMult m false (gradSymbol r e) q := by
  have h : (starRingEnd ℂ) (gradSymbol r e (-q)) = gradSymbol r e q := by
    rw [gradSymbol, gradSymbol, chaos_symbol_neg, chaos_phase_neg]
    simp only [map_mul, map_sub, map_one, map_inv₀, map_natCast, Complex.conj_conj,
      Complex.conj_ofReal]
  unfold bandMult
  rw [chaos_dist_neg, apply_ite (starRingEnd ℂ), h, map_zero]

omit [NeZero N] in
/-- The squared modulus of the high part of a multiplier, §71.2 [ss:support:2]. -/
private lemma chaos_band_sq (m : ℕ) (a : Site N → ℂ) (q : Site N) :
    ‖bandMult m false a q‖ ^ 2 = if m < torusDist q 0 then ‖a q‖ ^ 2 else 0 := by
  unfold bandMult
  by_cases h : torusDist q 0 ≤ m
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

/-! ### Second moments -/

/-- Parseval for the characters in the normalization of the noise `ξ = N V`, §8.2
[ss:proxy:2]. -/
private lemma chaos_parseval (g : Site N → ℂ) :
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

/-- The second moment of a linear form in the noise, §8.2 [ss:proxy:2]. -/
private lemma chaos_linear_sq (d : Site N → ℝ) :
    Integrable (fun V => (∑ y, d y * V y) ^ 2) (noiseLaw N) ∧
      ∫ V, (∑ y, d y * V y) ^ 2 ∂noiseLaw N = ∑ y, d y ^ 2 := by
  have hmem : MemLp (fun V => ∑ y, d y * V y) 2 (noiseLaw N) := by
    refine memLp_finsetSum _ fun y _ => MemLp.const_mul ?_ (d y)
    exact (ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) y)
  refine ⟨hmem.integrable_sq, ?_⟩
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
    hmem.aestronglyMeasurable.aemeasurable hmean]
  have e : (fun V : Site N → ℝ => ∑ y, d y * V y) = ∑ y, fun V : Site N → ℝ => d y * V y := by
    funext V
    rw [Finset.sum_apply]
  rw [e]
  refine hv.trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_fun_id_gaussianReal,
    NNReal.coe_one, mul_one]

/-- The mean square of a field with a Hermitian multiplier is the square sum of the multiplier,
§8.2 [ss:proxy:2]. -/
private lemma chaos_mult_sq (a : Site N → ℂ) (ha : ∀ q, (starRingEnd ℂ) (a (-q)) = a q)
    (x : Site N) :
    Integrable (fun V => gridMult a V x ^ 2) (noiseLaw N) ∧
      ∫ V, gridMult a V x ^ 2 ∂noiseLaw N = ∑ q, ‖a q‖ ^ 2 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set w : Site N → ℂ := fun y => (N : ℂ)⁻¹ * ∑ q, a q * phase N q x * phase N q (-y) with hw
  have hlin : ∀ V, gridMult a V x = ∑ y, (w y).re * V y := by
    intro V
    have h : ∑ k, a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k * phase N k x =
        ∑ y, w y * (V y : ℂ) := by
      have h1 : ∀ k, a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k * phase N k x =
          ∑ y, (N : ℂ)⁻¹ * (a k * phase N k x * phase N k (-y)) * (V y : ℂ) := by
        intro k
        simp only [gridHat, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [chaos_phase_star]
        push_cast
        field_simp
      rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
      simp only [hw, Finset.mul_sum, Finset.sum_mul]
    rw [gridMult, h, Complex.re_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [Complex.re_mul_ofReal]
  have hreal : ∀ y, (starRingEnd ℂ) (w y) = w y := by
    intro y
    simp only [hw, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg (Site N)) _ _ fun q => ?_
    simp only [Equiv.neg_apply, chaos_phase_neg]
    rw [← ha (-q), neg_neg]
  have hsq : ∑ y, (w y).re ^ 2 = ∑ q, ‖a q‖ ^ 2 := by
    have h : ∀ y, (w y).re ^ 2 = ‖w y‖ ^ 2 := by
      intro y
      conv_rhs => rw [← Complex.conj_eq_iff_re.mp (hreal y)]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl fun y _ => h y]
    refine (chaos_parseval fun q => a q * phase N q x).trans
      (Finset.sum_congr rfl fun q _ => ?_)
    rw [norm_mul, chaos_phase_norm, mul_one]
  simp only [hlin]
  exact ⟨(chaos_linear_sq _).1, (chaos_linear_sq _).2.trans hsq⟩

/-- A standardized Fourier coefficient of the noise has second moment one, §8.2 [ss:proxy:2]. -/
private lemma chaos_noise_sq (k : Site N) :
    ∫⁻ V, ENNReal.ofReal (‖gridHat (fun y => ((N * V y : ℝ) : ℂ)) k‖ ^ 2) ∂noiseLaw N = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set d : Site N → ℂ := fun y => (N : ℂ)⁻¹ * star (phase N k y) with hd
  have hlin : ∀ V : Site N → ℝ,
      gridHat (fun y => ((N * V y : ℝ) : ℂ)) k = ∑ y, d y * (V y : ℂ) := by
    intro V
    rw [gridHat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hd]
    push_cast
    field_simp
  have hsq : ∀ V : Site N → ℝ, ‖gridHat (fun y => ((N * V y : ℝ) : ℂ)) k‖ ^ 2 =
      (∑ y, (d y).re * V y) ^ 2 + (∑ y, (d y).im * V y) ^ 2 := by
    intro V
    rw [hlin, Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum, ← sq, ← sq]
    simp only [Complex.re_mul_ofReal, Complex.im_mul_ofReal]
  have h1 := chaos_linear_sq fun y => (d y).re
  have h2 := chaos_linear_sq fun y => (d y).im
  have hmod : ∀ y, (d y).re ^ 2 + (d y).im ^ 2 = ((N : ℝ) ^ 2)⁻¹ := by
    intro y
    have h : ‖d y‖ ^ 2 = ((N : ℝ) ^ 2)⁻¹ := by
      simp only [hd]
      rw [norm_mul, norm_inv, Complex.norm_natCast, norm_star, chaos_phase_norm, mul_one, inv_pow]
    rw [← h, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hcard : (Fintype.card (Site N) : ℝ) = (N : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq, Nat.cast_mul]
  simp only [hsq]
  rw [← ofReal_integral_eq_lintegral_ofReal (h1.1.fun_add h2.1)
      (Filter.Eventually.of_forall fun V => by positivity),
    integral_add h1.1 h2.1, h1.2, h2.2, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun y _ => hmod y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hcard, mul_inv_cancel₀ (pow_ne_zero 2 hN'), ENNReal.ofReal_one]

/-! ### Fourier coefficients -/

/-- The Fourier coefficient of a finite combination of functions, §3.1 [ext:2.1]. -/
private lemma chaos_hat_sum {ι : Type*} (S : Finset ι) (c : ℂ) (f : ι → Site N → ℂ)
    (k : Site N) :
    gridHat (fun x => ∑ i ∈ S, c * f i x) k = ∑ i ∈ S, c * gridHat (f i) k := by
  simp only [gridHat, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

/-- The Fourier coefficients of a trigonometric sum are its coefficients, §3.1 [ext:2.1]. -/
private lemma chaos_hat_trig (c : Site N → ℂ) (k : Site N) :
    gridHat (fun x => ∑ q, c q * phase N q x) k = c k := by
  have hN : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have horth : ∀ q : Site N, ∑ x, star (phase N k x) * phase N q x =
      if q = k then (N : ℂ) ^ 2 else 0 := by
    intro q
    have h : ∀ x : Site N, star (phase N k x) * phase N q x = phase N (q - k) x := fun x => by
      rw [sub_eq_add_neg, chaos_phase_add, chaos_phase_neg, mul_comm, starRingEnd_apply]
    rw [Finset.sum_congr rfl fun x _ => h x, phase_sum]
    simp only [sub_eq_zero]
  have h : ∑ x, star (phase N k x) * ∑ q, c q * phase N q x =
      ∑ q, c q * ∑ x, star (phase N k x) * phase N q x := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x _ => by ring
  rw [gridHat, h]
  simp only [horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_comm (c k), inv_mul_cancel_left₀ hN]

/-- The Fourier coefficients of a field with a Hermitian multiplier, §8.2 [ss:proxy:2]. -/
private lemma chaos_mult_hat (a : Site N → ℂ) (ha : ∀ q, (starRingEnd ℂ) (a (-q)) = a q)
    (V : Site N → ℝ) (k : Site N) :
    gridHat (fun x => ((gridMult a V x : ℝ) : ℂ)) k =
      a k * gridHat (fun y => ((N * V y : ℝ) : ℂ)) k := by
  have hξneg : ∀ q, (starRingEnd ℂ) (gridHat (fun y => ((N * V y : ℝ) : ℂ)) (-q)) =
      gridHat (fun y => ((N * V y : ℝ) : ℂ)) q := by
    intro q
    unfold gridHat
    rw [map_mul, map_inv₀, map_pow, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, Complex.conj_ofReal, starRingEnd_apply, star_star, chaos_phase_neg,
      starRingEnd_apply]
  set ξ : Site N → ℂ := fun q => gridHat (fun y => ((N * V y : ℝ) : ℂ)) q with hξ
  have hreal : ∀ x, ((gridMult a V x : ℝ) : ℂ) = ∑ q, a q * ξ q * phase N q x := by
    intro x
    refine Complex.conj_eq_iff_re.mp ?_
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.neg (Site N)) _ _ fun q => ?_
    have h1 : (starRingEnd ℂ) (a q) = a (-q) := by
      rw [← ha (-q), neg_neg]
    have h2 : (starRingEnd ℂ) (ξ q) = ξ (-q) := by
      have h := hξneg (-q)
      rw [neg_neg] at h
      exact h
    rw [Equiv.neg_apply, map_mul, map_mul, h1, h2, ← chaos_phase_neg]
  rw [funext hreal]
  exact chaos_hat_trig (fun q => a q * ξ q) k

/-! ### The restricted convolution -/

/-- The restricted convolution of (8.7) [disp:proxy:7] with the output weight `⟨k⟩^{-1/2}`,
summed over the output frequencies, §71.2 [ss:support:2]. -/
private lemma chaos_conv_sum : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (m : ℕ), 1 ≤ m →
    ∑ k : Site N, (1 + freqSq k) ^ (-(1 / 4) : ℝ) *
      ∑ q : Site N with m < torusDist q 0 ∧ m < torusDist (k - q) 0,
        1 / ((1 + freqSq q) * (1 + freqSq (k - q))) ≤ C * (m : ℝ) ^ (-(1 / 4) : ℝ) := by
  obtain ⟨C₁, hC₁, H1⟩ := latticeSum_log (θ := 1 / 8) (by norm_num)
  obtain ⟨C₂, hC₂, H2⟩ := latticeConv_two
  obtain ⟨C₄, hC₄, H4⟩ := latticeConv_tail
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set B : ℝ := 2 * C₄ / Real.log 2 + 2 * C₂ with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B * C₁, by positivity, fun N _ m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hterm : ∀ k : Site N, (1 + freqSq k) ^ (-(1 / 4) : ℝ) *
      (∑ q : Site N with m < torusDist q 0 ∧ m < torusDist (k - q) 0,
        1 / ((1 + freqSq q) * (1 + freqSq (k - q)))) ≤
      B * (m : ℝ) ^ (-(1 / 4) : ℝ) * ((1 + freqSq k) ^ (-(1 + 1 / 8) : ℝ) *
        Real.log (2 + Real.sqrt (freqSq k))) := by
    intro k
    have hf := chaos_freq_nonneg k
    have hsq : ∀ q : Site N, 0 ≤ 1 / ((1 + freqSq q) * (1 + freqSq (k - q))) := fun q => by
      have h1 := chaos_freq_nonneg q
      have h2 := chaos_freq_nonneg (k - q)
      positivity
    have hL : Real.log 2 ≤ Real.log (2 + Real.sqrt (freqSq k)) :=
      Real.log_le_log two_pos (by linarith [Real.sqrt_nonneg (freqSq k)])
    have hL0 : 0 ≤ Real.log (2 + Real.sqrt (freqSq k)) := hl2.le.trans hL
    set L := Real.log (2 + Real.sqrt (freqSq k))
    set x : ℝ := 1 + freqSq k with hx
    have hx0 : 0 < x := by linarith
    set W := (m : ℝ) ^ (-(1 / 4) : ℝ) with hW
    set Z := x ^ (-(1 + 1 / 8) : ℝ) with hZ
    have hW0 : 0 ≤ W := Real.rpow_nonneg hm0.le _
    have hZ0 : 0 ≤ Z := Real.rpow_nonneg hx0.le _
    have hWZ : 0 ≤ W * Z := mul_nonneg hW0 hZ0
    by_cases h : 2 * torusDist k 0 ≤ m
    · have hS : (∑ q : Site N with m < torusDist q 0 ∧ m < torusDist (k - q) 0,
          1 / ((1 + freqSq q) * (1 + freqSq (k - q)))) ≤ C₄ / (m : ℝ) ^ 2 := by
        refine le_trans ?_ (H4 N m k hm (by rwa [← chaos_torusDist]))
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ => hsq q
        rw [Finset.mem_filter] at hq ⊢
        refine ⟨hq.1, ?_⟩
        rw [← chaos_torusDist, ← chaos_torusDist]
        exact lt_max_of_lt_left hq.2.1
      have hxm : x ≤ 2 * (m : ℝ) ^ 2 := by
        have h1 : (2 : ℝ) * torusDist k 0 ≤ m := by exact_mod_cast h
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        have h3 := (chaos_freq_bounds k).2
        have h4 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
        rw [hx]
        nlinarith
      have hx78 : x ^ (7 / 8 : ℝ) ≤ 2 * (m : ℝ) ^ (7 / 4 : ℝ) := by
        refine (Real.rpow_le_rpow hx0.le hxm (by norm_num)).trans ?_
        rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_natCast (m : ℝ) 2,
          ← Real.rpow_mul hm0.le]
        have h2 : (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 := by
          conv_rhs => rw [← Real.rpow_one 2]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        norm_num only
        exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hm0.le _)
      have hpow : x ^ (-(1 / 4) : ℝ) * (C₄ / (m : ℝ) ^ 2) ≤ 2 * C₄ * (W * Z) := by
        have e1 : x ^ (-(1 / 4) : ℝ) = x ^ (7 / 8 : ℝ) * Z := by
          rw [hZ, ← Real.rpow_add hx0]
          norm_num
        have e2 : ((m : ℝ) ^ 2)⁻¹ * (m : ℝ) ^ (7 / 4 : ℝ) = W := by
          rw [hW, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_neg hm0.le, ← Real.rpow_add hm0]
          norm_num
        rw [e1, ← e2]
        have h1 := mul_le_mul_of_nonneg_right hx78
          (show 0 ≤ Z * (C₄ / (m : ℝ) ^ 2) by positivity)
        generalize x ^ (7 / 8 : ℝ) = P at h1 ⊢
        generalize (m : ℝ) ^ (7 / 4 : ℝ) = R at h1 ⊢
        linear_combination h1
      have hfin : 2 * C₄ * (W * Z) ≤ B * W * (Z * L) := by
        have h1 : 2 * C₄ ≤ B * L := by
          have h2 : 2 * C₄ / Real.log 2 * Real.log 2 = 2 * C₄ := div_mul_cancel₀ _ hl2.ne'
          have h3 : 2 * C₄ / Real.log 2 ≤ B := by
            rw [hB]
            linarith
          rw [← h2]
          exact mul_le_mul h3 hL hl2.le hB0.le
        have h4 := mul_le_mul_of_nonneg_right h1 hWZ
        linear_combination h4
      exact (mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hx0.le _)).trans (hpow.trans hfin)
    · have hS : (∑ q : Site N with m < torusDist q 0 ∧ m < torusDist (k - q) 0,
          1 / ((1 + freqSq q) * (1 + freqSq (k - q)))) ≤ C₂ * L / x :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun q _ _ => hsq q).trans (H2 N k)
      have hxm : (m : ℝ) ^ 2 ≤ 4 * x := by
        have h1 : (m : ℝ) ≤ 2 * torusDist k 0 := by exact_mod_cast (not_le.mp h).le
        have h2 := pow_le_pow_left₀ hm0.le h1 2
        have h3 := (chaos_freq_bounds k).1
        rw [hx]
        nlinarith
      have hone : 1 ≤ 2 * W * x ^ (1 / 8 : ℝ) := by
        have h1 : (m : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * x ^ (1 / 8 : ℝ) := by
          have h2 := Real.rpow_le_rpow (by positivity) hxm (show (0 : ℝ) ≤ 1 / 8 by norm_num)
          rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm0.le,
            Real.mul_rpow (by norm_num) hx0.le] at h2
          have h4 : (4 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
            have e : (4 : ℝ) ^ (1 / 8 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) := by
              rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
              norm_num
            rw [e]
            conv_rhs => rw [← Real.rpow_one 2]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
          have h5 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hx0.le (1 / 8 : ℝ))
          norm_num only at h2 h5 ⊢
          exact h2.trans h5
        have h6 : W * (m : ℝ) ^ (1 / 4 : ℝ) = 1 := by
          rw [hW, ← Real.rpow_add hm0]
          norm_num
        have h7 := mul_le_mul_of_nonneg_left h1 hW0
        rw [h6] at h7
        linear_combination h7
      have hpow : x ^ (-(1 / 4) : ℝ) * (C₂ * L / x) ≤ 2 * C₂ * (W * (Z * L)) := by
        have e1 : x ^ (-(1 / 4) : ℝ) * x⁻¹ * x ^ (1 / 8 : ℝ) = Z := by
          rw [hZ, ← Real.rpow_neg_one, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
          norm_num
        have h0 : 0 ≤ x ^ (-(1 / 4) : ℝ) * (C₂ * L / x) :=
          mul_nonneg (Real.rpow_nonneg hx0.le _) (div_nonneg (mul_nonneg hC₂.le hL0) hx0.le)
        have h1 := mul_le_mul_of_nonneg_left hone h0
        rw [← e1]
        rw [div_eq_mul_inv] at h1 ⊢
        linear_combination h1
      have hfin : 2 * C₂ * (W * (Z * L)) ≤ B * W * (Z * L) := by
        have h1 : 2 * C₂ ≤ B := by
          rw [hB]
          have : 0 ≤ 2 * C₄ / Real.log 2 := by positivity
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hW0 (mul_nonneg hZ0 hL0))
        linear_combination h2
      exact (mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hx0.le _)).trans (hpow.trans hfin)
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (H1 N)
    (mul_nonneg hB0.le (Real.rpow_nonneg hm0.le _))).trans_eq ?_
  ring

/-! ### The estimates -/

/-- `Q = Q_l + Q_b + Q_cross`, §71.2 [ss:support:2]. -/
theorem quad_split (m : ℕ) {r : ℝ} (hr : 0 < r) (V : Site N → ℝ) (x : Site N) :
    (r ^ 2)⁻¹ * gridQuad (massField r V) x = quadBand m true r V x + quadBand m false r V x +
      ∑ i, gradBand m true r i V x * gradBand m false r i V x := by
  have e : ∀ i, r⁻¹ * (N * (massField r V (x + gridDir i) - massField r V x)) =
      gradBand m true r i V x + gradBand m false r i V x := fun i =>
    ((massField_gradient hr (chaos_dir i)).2 V x).trans (band_split m _ V x)
  have s : ∀ i, (r ^ 2)⁻¹ * ((N : ℝ) ^ 2 * (massField r V (x + gridDir i) - massField r V x) ^ 2) =
      (gradBand m true r i V x + gradBand m false r i V x) ^ 2 := fun i => by
    rw [← e i]
    ring
  unfold quadBand gridQuad AndersonEdge.nbrSum
  have s0 := s 0
  have s1 := s 1
  have s2 := s 2
  have s3 := s 3
  simp only [gridDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← sub_eq_add_neg]
    at s0 s1 s2 s3
  simp only [Fin.sum_univ_four]
  linear_combination (s0 + s1 + s2 + s3) / 2

/-- The mean of `Q_b` is `highCounter`. -/
theorem highQuad_mean (m : ℕ) {r : ℝ} (hr : 0 < r) (x : Site N) :
    Integrable (fun V => quadBand m false r V x) (noiseLaw N) ∧
      ∫ V, quadBand m false r V x ∂noiseLaw N = highCounter N m r := by
  have hmom := fun i : Fin 4 => chaos_mult_sq (bandMult m false (gradSymbol r (gridDir i)))
    (chaos_herm m r (gridDir i)) x
  have hint : ∀ i, Integrable (fun V => gradBand m false r i V x ^ 2) (noiseLaw N) :=
    fun i => (hmom i).1
  have hval : ∀ i, ∫ V, gradBand m false r i V x ^ 2 ∂noiseLaw N =
      ∑ q, ‖bandMult m false (gradSymbol r (gridDir i)) q‖ ^ 2 := fun i => (hmom i).2
  refine ⟨(integrable_finsetSum _ fun i _ => hint i).const_mul _, ?_⟩
  unfold quadBand
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
  simp only [hval, chaos_band_sq]
  rw [Finset.sum_comm, highCounter, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · rw [chaos_dir_sum hr, inv_mul_cancel_left₀ two_ne_zero]
  · rw [Finset.sum_const_zero, mul_zero]

/-- The centered square `Q_b - 𝔼 Q_b` tends to zero in `L²(H^{-1/4})` as `m → ∞`, uniformly in the
grid, §71.2 [ss:support:2]. -/
theorem highQuad_sob : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (m : ℕ) (r : ℝ), 1 ≤ m → 1 ≤ r →
    ∫⁻ V, ENNReal.ofReal (sobSq (-(1 / 4)) fun x : Site N =>
      ((quadBand m false r V x - highCounter N m r : ℝ) : ℂ)) ∂noiseLaw N ≤
        ENNReal.ofReal (C * (m : ℝ) ^ (-(1 / 4) : ℝ)) := by
  obtain ⟨C₀, hC₀, Hw⟩ := gridMult_mul_hat_le
  obtain ⟨C, hC, Hs⟩ := chaos_conv_sum
  refine ⟨4 * (C₀ * 2) ^ 2 * C, by positivity, fun N _ m r hm hr => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set a : Fin 4 → Site N → ℂ := fun i => bandMult m false (gradSymbol r (gridDir i)) with ha
  set M : Site N → ℝ := fun q =>
    if m < torusDist q 0 then (1 + freqSq q) ^ (-(1 / 2) : ℝ) else 0 with hM
  have haM : ∀ i q, ‖a i q‖ ≤ M q := by
    intro i q
    simp only [ha, hM, bandMult]
    by_cases h : torusDist q 0 ≤ m
    · simp [h, not_lt.mpr h]
    · simp only [h, decide_false, ite_true, not_le.mp h]
      exact (massField_gradient hr0 (chaos_dir i)).1 q
  have hMeven : ∀ q, M (-q) = M q := by
    intro q
    have h : freqSq (-q) = freqSq q := by
      have h1 : ∀ b : ZMod N, ((-b).valMinAbs : ℝ) ^ 2 = (b.valMinAbs : ℝ) ^ 2 := by
        intro b
        have h2 : (-b).valMinAbs ^ 2 = b.valMinAbs ^ 2 := by
          rw [← Int.natAbs_sq, ZMod.natAbs_valMinAbs_neg, Int.natAbs_sq]
        exact_mod_cast h2
      simp only [freqSq, Prod.fst_neg, Prod.snd_neg, h1]
    simp only [hM, chaos_dist_neg, h]
  set z : Fin 4 → (Site N → ℝ) → Site N → ℂ := fun i V k =>
    gridHat (fun x => ((gridMult (a i) V x * gridMult (a i) V x -
      ∫ V', gridMult (a i) V' x * gridMult (a i) V' x ∂noiseLaw N : ℝ) : ℂ)) k with hz
  set S : Site N → ℝ := fun k => ∑ q, M q ^ 2 * M (k - q) ^ 2 with hSdef
  have hS0 : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg fun q _ => by positivity
  have hzm : ∀ i k, Measurable fun V => z i V k := by
    intro i k
    simp only [hz, gridHat, gridMult]
    fun_prop
  have hzsq : ∀ i k, ∫⁻ V, ENNReal.ofReal (‖z i V k‖ ^ 2) ∂noiseLaw N ≤
      ENNReal.ofReal ((C₀ * 2) ^ 2 * S k) := by
    intro i k
    have h := Hw N (a i) (a i) M M (haM i) (haM i) hMeven hMeven 2 one_le_two k
    have h2 : ENNReal.ofReal 2 = ((2 : NNReal) : ℝ≥0∞) := by norm_num
    have h3 := eLpNorm_nnreal_pow_eq_lintegral (μ := noiseLaw N) (p := 2) two_ne_zero
      (hzm i k).aestronglyMeasurable
    rw [h2] at h
    have h4 := ENNReal.rpow_le_rpow h (z := ((2 : NNReal) : ℝ)) (NNReal.coe_nonneg _)
    refine le_of_eq_of_le (Eq.trans (lintegral_congr fun V => ?_) h3.symm) (h4.trans_eq ?_)
    · rw [NNReal.coe_ofNat, ENNReal.rpow_two, ← ofReal_norm,
        ENNReal.ofReal_pow (norm_nonneg _)]
    · rw [NNReal.coe_ofNat, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), mul_pow,
        Real.sq_sqrt (hS0 k)]
  have hF : ∀ V k, gridHat (fun x : Site N =>
      ((quadBand m false r V x - highCounter N m r : ℝ) : ℂ)) k = ∑ i, 2⁻¹ * z i V k := by
    intro V k
    have hx : ∀ x : Site N, ((quadBand m false r V x - highCounter N m r : ℝ) : ℂ) =
        ∑ i, (2⁻¹ : ℂ) * ((gridMult (a i) V x * gridMult (a i) V x -
          ∫ V', gridMult (a i) V' x * gridMult (a i) V' x ∂noiseLaw N : ℝ) : ℂ) := by
      intro x
      have hint : ∀ i, Integrable (fun V' => gridMult (a i) V' x * gridMult (a i) V' x)
          (noiseLaw N) := fun i => by
        simp only [← sq]
        exact (chaos_mult_sq (a i) (chaos_herm m r (gridDir i)) x).1
      have hc : highCounter N m r =
          2⁻¹ * ∑ i, ∫ V', gridMult (a i) V' x * gridMult (a i) V' x ∂noiseLaw N := by
        have h : ∀ V' : Site N → ℝ, quadBand m false r V' x =
            2⁻¹ * ∑ i, gridMult (a i) V' x * gridMult (a i) V' x := by
          intro V'
          simp only [quadBand, gradBand, ha, sq]
        rw [← (highQuad_mean m hr0 x).2]
        simp only [h]
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
      have hq : quadBand m false r V x = 2⁻¹ * ∑ i, gridMult (a i) V x * gridMult (a i) V x := by
        simp only [quadBand, gradBand, ha, sq]
      rw [hq, hc, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.mul_sum]
      push_cast
      ring
    rw [funext hx, chaos_hat_sum]
  have hfour : ∀ w : Fin 4 → ℂ, ‖∑ i, (2⁻¹ : ℂ) * w i‖ ^ 2 ≤ ∑ i, ‖w i‖ ^ 2 := by
    intro w
    have h1 : ‖∑ i, (2⁻¹ : ℂ) * w i‖ ≤ ∑ i, 2⁻¹ * ‖w i‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by
        rw [norm_mul, norm_inv, Complex.norm_two])
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    simp only [Fin.sum_univ_four]
    nlinarith [sq_nonneg (‖w 0‖ - ‖w 1‖), sq_nonneg (‖w 0‖ - ‖w 2‖),
      sq_nonneg (‖w 0‖ - ‖w 3‖), sq_nonneg (‖w 1‖ - ‖w 2‖), sq_nonneg (‖w 1‖ - ‖w 3‖),
      sq_nonneg (‖w 2‖ - ‖w 3‖)]
  set w : Site N → ℝ := fun k => (1 + freqSq k) ^ (-(1 / 4) : ℝ) with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    Real.rpow_nonneg (by linarith [chaos_freq_nonneg k]) _
  have hpt : ∀ V, ENNReal.ofReal (sobSq (-(1 / 4)) fun x : Site N =>
      ((quadBand m false r V x - highCounter N m r : ℝ) : ℂ)) ≤
        ∑ k, ENNReal.ofReal (w k) * ∑ i, ENNReal.ofReal (‖z i V k‖ ^ 2) := by
    intro V
    rw [sobSq, ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hw0 k) (sq_nonneg _)]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [ENNReal.ofReal_mul (hw0 k), hF,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg ‖z i V k‖]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hfour fun i => z i V k)) _
  have hmi : ∀ i k, Measurable fun V => ENNReal.ofReal (‖z i V k‖ ^ 2) := fun i k =>
    ((hzm i k).norm.pow_const 2).ennreal_ofReal
  have hmk : ∀ k, Measurable fun V => ∑ i, ENNReal.ofReal (‖z i V k‖ ^ 2) := fun k =>
    Finset.measurable_fun_sum _ fun i _ => hmi i k
  have hsum : ∀ k, ∫⁻ V, ENNReal.ofReal (w k) * ∑ i, ENNReal.ofReal (‖z i V k‖ ^ 2)
      ∂noiseLaw N ≤ ENNReal.ofReal (w k * (4 * ((C₀ * 2) ^ 2 * S k))) := by
    intro k
    rw [lintegral_const_mul _ (hmk k), lintegral_finsetSum _ fun i _ => hmi i k,
      ENNReal.ofReal_mul (hw0 k)]
    refine mul_le_mul_right ((Finset.sum_le_sum fun i _ => hzsq i k).trans_eq ?_) _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat, Nat.cast_ofNat]
  have hSfil : ∀ k, S k = ∑ q : Site N with m < torusDist q 0 ∧ m < torusDist (k - q) 0,
      1 / ((1 + freqSq q) * (1 + freqSq (k - q))) := by
    intro k
    have hsq : ∀ q : Site N, M q ^ 2 = if m < torusDist q 0 then (1 + freqSq q)⁻¹ else 0 := by
      intro q
      simp only [hM]
      split_ifs
      · have h0 : 0 ≤ 1 + freqSq q := by linarith [chaos_freq_nonneg q]
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0, ← Real.rpow_neg_one]
        norm_num
      · exact zero_pow two_ne_zero
    simp only [hSdef, hsq]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h1 : m < torusDist q 0 <;> by_cases h2 : m < torusDist (k - q) 0 <;>
      simp [h1, h2, mul_comm]
  have htot : ∑ k, w k * (4 * ((C₀ * 2) ^ 2 * S k)) ≤
      4 * (C₀ * 2) ^ 2 * C * (m : ℝ) ^ (-(1 / 4) : ℝ) := by
    have e : ∑ k, w k * (4 * ((C₀ * 2) ^ 2 * S k)) = 4 * (C₀ * 2) ^ 2 * ∑ k, w k * S k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, mul_assoc (4 * (C₀ * 2) ^ 2) C]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [hSfil, hw]
    exact Hs N m hm
  calc _ ≤ ∫⁻ V, ∑ k, ENNReal.ofReal (w k) * ∑ i, ENNReal.ofReal (‖z i V k‖ ^ 2)
        ∂noiseLaw N := lintegral_mono hpt
    _ = ∑ k, ∫⁻ V, ENNReal.ofReal (w k) * ∑ i, ENNReal.ofReal (‖z i V k‖ ^ 2)
        ∂noiseLaw N := lintegral_finsetSum _ fun k _ => (hmk k).const_mul _
    _ ≤ ∑ k, ENNReal.ofReal (w k * (4 * ((C₀ * 2) ^ 2 * S k))) :=
      Finset.sum_le_sum fun k _ => hsum k
    _ = ENNReal.ofReal (∑ k, w k * (4 * ((C₀ * 2) ^ 2 * S k))) :=
      (ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hw0 k)
        (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (hS0 k)))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal htot

/-- Each scaled derivative of `Y_b` has bounded second moment in `H^{-1/4}`,
§71.2 [ss:support:2]. -/
theorem highGrad_sob : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (m : ℕ) (r : ℝ), 1 ≤ r →
    ∀ i, ∫⁻ V, ENNReal.ofReal (sobSq (-(1 / 4)) fun x : Site N =>
      ((gradBand m false r i V x : ℝ) : ℂ)) ∂noiseLaw N ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, H⟩ := latticeSum_log (θ := 1 / 4) (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C / Real.log 2, div_pos hC hl2, fun N _ m r hr i => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set ξ : (Site N → ℝ) → Site N → ℂ := fun V k =>
    gridHat (fun y => ((N * V y : ℝ) : ℂ)) k with hξ
  set w : Site N → ℝ := fun k => (1 + freqSq k) ^ (-(1 + 1 / 4) : ℝ) with hw
  have hx0 : ∀ k : Site N, 0 < 1 + freqSq k := fun k => by linarith [chaos_freq_nonneg k]
  have hw0 : ∀ k, 0 ≤ w k := fun k => Real.rpow_nonneg (hx0 k).le _
  have hterm : ∀ V k, (1 + freqSq k) ^ (-(1 / 4) : ℝ) *
      ‖gridHat (fun x => ((gradBand m false r i V x : ℝ) : ℂ)) k‖ ^ 2 ≤ w k * ‖ξ V k‖ ^ 2 := by
    intro V k
    have h : gridHat (fun x => ((gradBand m false r i V x : ℝ) : ℂ)) k =
        bandMult m false (gradSymbol r (gridDir i)) k * ξ V k :=
      chaos_mult_hat _ (chaos_herm m r (gridDir i)) V k
    have hb : ‖bandMult m false (gradSymbol r (gridDir i)) k‖ ≤
        (1 + freqSq k) ^ (-(1 / 2) : ℝ) := by
      unfold bandMult
      split_ifs
      · exact (massField_gradient hr0 (chaos_dir i)).1 k
      · rw [norm_zero]
        exact Real.rpow_nonneg (hx0 k).le _
    have e : (1 + freqSq k) ^ (-(1 / 4) : ℝ) * ((1 + freqSq k) ^ (-(1 / 2) : ℝ)) ^ 2 =
        w k := by
      rw [hw, ← Real.rpow_natCast ((1 + freqSq k) ^ (-(1 / 2) : ℝ)) 2,
        ← Real.rpow_mul (hx0 k).le, ← Real.rpow_add (hx0 k)]
      norm_num
    rw [h, norm_mul, mul_pow, ← mul_assoc, ← e]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (Real.rpow_nonneg (hx0 k).le _)) (sq_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hpt : ∀ V, ENNReal.ofReal (sobSq (-(1 / 4)) fun x : Site N =>
      ((gradBand m false r i V x : ℝ) : ℂ)) ≤
        ∑ k, ENNReal.ofReal (w k) * ENNReal.ofReal (‖ξ V k‖ ^ 2) := by
    intro V
    rw [sobSq, ENNReal.ofReal_sum_of_nonneg fun k _ =>
      mul_nonneg (Real.rpow_nonneg (hx0 k).le _) (sq_nonneg _)]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← ENNReal.ofReal_mul (hw0 k)]
    exact ENNReal.ofReal_le_ofReal (hterm V k)
  have hm : ∀ k, Measurable fun V => ENNReal.ofReal (‖ξ V k‖ ^ 2) := fun k => by
    refine (Measurable.pow_const (Measurable.norm ?_) 2).ennreal_ofReal
    simp only [hξ, gridHat]
    fun_prop
  have htot : ∑ k, w k ≤ C / Real.log 2 := by
    rw [le_div_iff₀ hl2, Finset.sum_mul]
    refine (Finset.sum_le_sum fun k _ => ?_).trans (H N)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos
      (by linarith [Real.sqrt_nonneg (freqSq k)])) (hw0 k)
  calc _ ≤ ∫⁻ V, ∑ k, ENNReal.ofReal (w k) * ENNReal.ofReal (‖ξ V k‖ ^ 2) ∂noiseLaw N :=
        lintegral_mono hpt
    _ = ∑ k, ∫⁻ V, ENNReal.ofReal (w k) * ENNReal.ofReal (‖ξ V k‖ ^ 2) ∂noiseLaw N :=
      lintegral_finsetSum _ fun k _ => (hm k).const_mul _
    _ = ∑ k, ENNReal.ofReal (w k) := Finset.sum_congr rfl fun k _ => by
      rw [lintegral_const_mul _ (hm k), chaos_noise_sq, mul_one]
    _ = ENNReal.ofReal (∑ k, w k) := (ENNReal.ofReal_sum_of_nonneg fun k _ => hw0 k).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal htot

/-- The low part of the square is quadratic in the low derivatives, §71.2 [ss:support:2]. -/
theorem lowQuad_holder (m : ℕ) (r : ℝ) (V : Site N → ℝ) {t : ℝ}
    (H : ∀ i, holderNorm (3 / 4) (gradBand m true r i V) ≤ t) :
    holderNorm (3 / 4) (quadBand m true r V) ≤ 2 * t ^ 2 := by
  have h0 : ∀ f : Site N → ℝ, 0 ≤ holderNorm (3 / 4) f := fun f =>
    (norm_nonneg _).trans (holderNorm_bounds (by norm_num) f 0 0).1
  have hs : ∀ i, holderNorm (3 / 4) (fun x => gradBand m true r i V x ^ 2) ≤ t ^ 2 := fun i => by
    simp only [sq (gradBand m true r i V _)]
    refine (holderNorm_mul_le _ _).trans ?_
    rw [sq]
    exact mul_le_mul (H i) (H i) (h0 _) ((h0 _).trans (H i))
  have e : quadBand m true r V = fun x => (fun _ => (2⁻¹ : ℝ)) x * (((gradBand m true r 0 V x ^ 2 +
      gradBand m true r 1 V x ^ 2) + gradBand m true r 2 V x ^ 2) +
        gradBand m true r 3 V x ^ 2) := by
    funext x
    simp only [quadBand, Fin.sum_univ_four]
  have hc : holderNorm (3 / 4) (fun _ : Site N => (2⁻¹ : ℝ)) ≤ 2⁻¹ := by
    unfold holderNorm holderSemi
    simp
  rw [e]
  refine (holderNorm_mul_le _ _).trans ?_
  have s1 := (holderNorm_add_le (fun x => gradBand m true r 0 V x ^ 2)
    fun x => gradBand m true r 1 V x ^ 2).2
  have s2 := (holderNorm_add_le (fun x => gradBand m true r 0 V x ^ 2 +
    gradBand m true r 1 V x ^ 2) fun x => gradBand m true r 2 V x ^ 2).2
  have s3 := (holderNorm_add_le (fun x => gradBand m true r 0 V x ^ 2 +
    gradBand m true r 1 V x ^ 2 + gradBand m true r 2 V x ^ 2)
    fun x => gradBand m true r 3 V x ^ 2).2
  have := mul_le_mul hc (s3.trans (by linarith [hs 0, hs 1, hs 2, hs 3] :
    _ ≤ 4 * t ^ 2)) (h0 _) (by norm_num)
  linarith

/-- The offset `c_h - 𝔼 Q_b` is bounded for fixed `m`, §71.2 [ss:support:2]: by
(8.4) [disp:proxy:4] and the finite sum over the low frequencies. -/
theorem highOffset_abs_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (m : ℕ) (h : ℝ), 0 < h →
    1 ≤ N * h → |edgeShift h - highCounter N m (N * h)| ≤
      C * (1 + (N * h) ^ 2) + (2 * m + 1) ^ 2 := by
  obtain ⟨C, hC, H⟩ := meshOffset_abs_le
  refine ⟨2 * C, by positivity, fun N _ m h hh hr => ?_⟩
  have hoff := H N h hh
  set f : Site N → ℝ := fun k =>
    gridSymbol k / (((N : ℝ) * h) ^ 2 + gridSymbol k) ^ 2 with hf
  have hsplit : edgeShift h - highCounter N m (N * h) =
      meshOffset N h + ∑ k : Site N with ¬ m < torusDist k 0, f k := by
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Site N => m < torusDist k 0) f
    unfold meshOffset massCounter highCounter
    simp only [hf] at h1 ⊢
    linear_combination (-1 : ℝ) * h1
  have hr2 : 1 ≤ ((N : ℝ) * h) ^ 2 := one_le_pow₀ hr
  have hf1 : ∀ k, 0 ≤ f k ∧ f k ≤ 1 := by
    intro k
    have hρ := chaos_symbol_nonneg k
    refine ⟨div_nonneg hρ (sq_nonneg _), div_le_one_of_le₀ ?_ (sq_nonneg _)⟩
    have h1 : 1 ≤ ((N : ℝ) * h) ^ 2 + gridSymbol k := by linarith
    have h2 := le_self_pow₀ h1 two_ne_zero
    linarith [sq_nonneg ((N : ℝ) * h)]
  have hlow0 : 0 ≤ ∑ k : Site N with ¬ m < torusDist k 0, f k :=
    Finset.sum_nonneg fun k _ => (hf1 k).1
  have hlow : ∑ k : Site N with ¬ m < torusDist k 0, f k ≤ (2 * (m : ℝ) + 1) ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => (hf1 k).2).trans ?_
    rw [nsmul_eq_mul, mul_one]
    exact_mod_cast chaos_card (N := N) m
  have hlog : |Real.log ((N : ℝ) * h)| ≤ ((N : ℝ) * h) ^ 2 := by
    rw [abs_of_nonneg (Real.log_nonneg hr)]
    have := Real.log_le_sub_one_of_pos (show 0 < (N : ℝ) * h by linarith)
    nlinarith
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hlow0]
  refine add_le_add (hoff.trans ?_) hlow
  have h1 := mul_le_mul_of_nonneg_left hlog hC.le
  linear_combination h1 + hC.le

end AndersonEdge
