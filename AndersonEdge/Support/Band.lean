module

public import AndersonEdge.Form.Fields
public import AndersonEdge.Mesh.Gauge
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Low and high frequencies of a field on a periodic grid

The splitting of the Gaussian Fourier expansion at the maximum norm `m` of the frequency,
§71.2 [ss:support:2]. The two parts are independent, all low coefficients are small with positive
probability, uniformly in the grid, and the fields of the low part are then small in `C^{3/4}`.
-/

@[expose] public section

open Anderson2D.Fourier MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {N : ℕ} [NeZero N]

/-- The standardized Fourier coefficients with frequency of maximum norm at most `m`
(`b = true`) or larger than `m` (`b = false`), §71.2 [ss:support:2]; zero elsewhere. -/
def bandHat (m : ℕ) (b : Bool) (V : Site N → ℝ) (k : Site N) : ℂ :=
  if decide (torusDist k 0 ≤ m) = b then gridHat (fun y => ((N * V y : ℝ) : ℂ)) k else 0

/-- The restriction of a multiplier to the low (`b = true`) or high (`b = false`) frequencies. -/
def bandMult (m : ℕ) (b : Bool) (a : Site N → ℂ) (k : Site N) : ℂ :=
  if decide (torusDist k 0 ≤ m) = b then a k else 0

/-! ### Characters and frequencies -/

/-- The characters of the grid have modulus one, §3.1 [ext:2.1]. -/
private lemma band_norm_phase (k x : Site N) : ‖phase N k x‖ = 1 := by
  simp only [phase, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]

/-- The sum over the sites of a product of two characters, §3.1 [ext:2.1]. -/
private lemma band_sum_mul (k l : Site N) :
    ∑ y, phase N k y * phase N l y = if k + l = 0 then (N : ℂ) ^ 2 else 0 := by
  have h : ∀ y, phase N k y * phase N l y = phase N (k + l) y := fun y => by
    simp only [phase, Prod.fst_add, Prod.snd_add, add_mul, AddChar.map_add_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun y _ => h y, phase_sum]

/-- The orthogonality of two characters, §3.1 [ext:2.1]. -/
private lemma band_sum_mul_star (k l : Site N) :
    ∑ y, phase N k y * star (phase N l y) = if k = l then (N : ℂ) ^ 2 else 0 := by
  have h : ∀ y, star (phase N l y) = phase N (-l) y := fun y => by
    simp only [← starRingEnd_apply, phase, map_mul, Prod.fst_neg, Prod.snd_neg, neg_mul,
      AddChar.map_neg_eq_conj]
  simp only [h]
  rw [band_sum_mul]
  simp only [← sub_eq_add_neg, sub_eq_zero]

omit [NeZero N] in
/-- The maximum norm of a frequency is even, §71.2 [ss:support:2]. -/
private lemma band_dist_neg (k : Site N) : torusDist (-k) 0 = torusDist k 0 := by
  have h : ∀ a : ZMod N, cyclicDist (-a) 0 = cyclicDist a 0 := fun a => by
    unfold cyclicDist
    rw [sub_zero, zero_sub, neg_neg, sub_zero, zero_sub, min_comm]
  unfold torusDist
  rw [Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero, h, h]

/-- The periodic distance is the modulus of the least representative of the difference,
§3.1 [ext:2.1]. -/
private lemma band_cyc (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ← neg_sub x y, ZMod.neg_val, ZMod.valMinAbs_natAbs_eq_min]
  split_ifs with h
  · simp [h]
  · rfl

/-- There are at most `(2 m + 1)²` frequencies of maximum norm at most `m`,
§71.2 [ss:support:2]. -/
private lemma band_card (m : ℕ) :
    (Finset.univ.filter fun k : Site N => torusDist k 0 ≤ m).card ≤ (2 * m + 1) ^ 2 := by
  refine (Finset.card_le_card_of_injOn (fun k : Site N => (k.1.valMinAbs, k.2.valMinAbs))
    (t := Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m) (fun k hk => ?_) ?_).trans_eq ?_
  · have hk' := (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2
    unfold torusDist at hk'
    rw [max_le_iff, band_cyc, band_cyc, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero] at hk'
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    dsimp only
    omega
  · intro k _ l _ hkl
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hkl
    exact Prod.ext (ZMod.injective_valMinAbs h1) (ZMod.injective_valMinAbs h2)
  · have e : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
    rw [Finset.card_product, Int.card_Icc, e, sq]

/-- A coefficient of a band is a linear form in the noise, §71.2 [ss:support:2]. -/
private lemma band_hat_sum (m : ℕ) (b : Bool) (V : Site N → ℝ) (k : Site N) :
    bandHat m b V k = ∑ y, (V y : ℂ) *
      (if decide (torusDist k 0 ≤ m) = b then (N : ℂ)⁻¹ * star (phase N k y) else 0) := by
  unfold bandHat gridHat
  split_ifs
  · have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast
    field_simp
  · simp

/-! ### Linear forms in the noise -/

/-- A linear image of the Gaussian noise is Gaussian, §71.2 [ss:support:2]. -/
private lemma band_gaussian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : (Site N → ℝ) →L[ℝ] E) :
    HasGaussianLaw (fun V => L V) (noiseLaw N) := by
  have hid : HasGaussianLaw (fun (V : Site N → ℝ) y => V y) (noiseLaw N) := by
    refine iIndepFun.hasGaussianLaw (X := fun y (V : Site N → ℝ) => V y) (fun y => ?_)
      (iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id)
    have h : (noiseLaw N).map (fun V => V y) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Site N => gaussianReal 0 1) y).map_eq
    have : IsGaussian ((noiseLaw N).map fun V => V y) := by
      rw [h]
      infer_instance
    exact IsGaussian.hasGaussianLaw (measurable_pi_apply y).aemeasurable
  exact hid.map_fun L

/-- A linear form in the noise is square integrable, §71.2 [ss:support:2]. -/
private lemma band_memLp (c : Site N → ℝ) : MemLp (fun V => ∑ y, c y * V y) 2 (noiseLaw N) :=
  memLp_finsetSum _ fun y _ => MemLp.const_mul
    ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Site N => gaussianReal 0 1) y)) (c y)

/-- A linear form in the noise has mean zero, §71.2 [ss:support:2]. -/
private lemma band_mean (c : Site N → ℝ) : ∫ V, (∑ y, c y * V y) ∂noiseLaw N = 0 := by
  unfold noiseLaw
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun y _ => ?_
    have h0 : ∫ V, V y ∂Measure.pi (fun _ : Site N => gaussianReal 0 1) = 0 :=
      (integral_comp_eval (μ := fun _ : Site N => gaussianReal 0 1) (i := y)
        aestronglyMeasurable_id).trans integral_id_gaussianReal
    rw [integral_const_mul, h0, mul_zero]
  · intro y _
    exact Integrable.const_mul (((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Site N => gaussianReal 0 1) y)).integrable one_le_two) (c y)

/-- The variance of a linear form in the noise, §71.2 [ss:support:2]. -/
private lemma band_var (c : Site N → ℝ) :
    Var[fun V => ∑ y, c y * V y; noiseLaw N] = ∑ y, c y ^ 2 := by
  have h := variance_sum_pi (μ := fun _ : Site N => gaussianReal 0 1) (X := fun y t => c y * t)
    (fun y => (memLp_id_gaussianReal 2).const_mul (c y))
  have e : (fun V : Site N → ℝ => ∑ y, c y * V y) = ∑ y, fun V : Site N → ℝ => c y * V y := by
    funext V
    rw [Finset.sum_apply]
  rw [e]
  refine h.trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [variance_const_mul, variance_fun_id_gaussianReal, NNReal.coe_one, mul_one]

/-- The covariance of two linear forms in the noise, §71.2 [ss:support:2]. -/
private lemma band_cov (c d : Site N → ℝ) :
    cov[fun V => ∑ y, c y * V y, fun V => ∑ y, d y * V y; noiseLaw N] = ∑ y, c y * d y := by
  have hP : IsProbabilityMeasure (noiseLaw N) := by
    unfold noiseLaw
    infer_instance
  have h := variance_fun_add (band_memLp c) (band_memLp d)
  have e : (fun V : Site N → ℝ => (∑ y, c y * V y) + ∑ y, d y * V y) =
      fun V => ∑ y, (c y + d y) * V y := by
    funext V
    simp only [add_mul, Finset.sum_add_distrib]
  have e2 : ∑ y, (c y + d y) ^ 2 = (∑ y, c y ^ 2) + 2 * (∑ y, c y * d y) + (∑ y, d y ^ 2) := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [e, band_var, band_var, band_var, e2] at h
  linarith

/-- Two families of linear forms in the noise with orthogonal coefficients are independent,
§71.2 [ss:support:2]. -/
private lemma band_linear_indep {κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂] (c : κ₁ → Site N → ℝ)
    (d : κ₂ → Site N → ℝ) (h : ∀ i j, ∑ y, c i y * d j y = 0) :
    IndepFun (fun V i => ∑ y, c i y * V y) (fun V j => ∑ y, d j y * V y) (noiseLaw N) := by
  refine HasGaussianLaw.indepFun_of_covariance_eval ?_ fun i j => (band_cov _ _).trans (h i j)
  have := Fintype.ofFinite κ₁
  have := Fintype.ofFinite κ₂
  set L₁ : (Site N → ℝ) →ₗ[ℝ] (κ₁ → ℝ) := LinearMap.pi fun i => ∑ y, c i y • LinearMap.proj y
  set L₂ : (Site N → ℝ) →ₗ[ℝ] (κ₂ → ℝ) := LinearMap.pi fun j => ∑ y, d j y • LinearMap.proj y
  have e : (fun V : Site N → ℝ => ((fun i => ∑ y, c i y * V y), fun j => ∑ y, d j y * V y)) =
      fun V => LinearMap.toContinuousLinearMap (L₁.prod L₂) V := by
    funext V
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_) <;> simp [L₁, L₂]
  rw [e]
  exact band_gaussian _

/-- Orthogonality of the real parts of two rotated characters at frequencies `k ≠ ±l`,
§71.2 [ss:support:2]. -/
private lemma band_re_orth {k l : Site N} (h1 : k ≠ l) (h2 : k + l ≠ 0) (α β : ℂ) :
    ∑ y, (α * star (phase N k y)).re * (β * star (phase N l y)).re = 0 := by
  have e : ∀ z w : ℂ, z.re * w.re = ((z * w).re + (z * star w).re) / 2 := fun z w => by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have s1 : ∑ y, (α * star (phase N k y)) * (β * star (phase N l y)) = 0 := by
    have h : ∑ y, (α * star (phase N k y)) * (β * star (phase N l y)) =
        α * β * star (∑ y, phase N k y * phase N l y) := by
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul']
      ring
    rw [h, band_sum_mul, ite_eq_right h2, star_zero, mul_zero]
  have s2 : ∑ y, (α * star (phase N k y)) * star (β * star (phase N l y)) = 0 := by
    have h : ∑ y, (α * star (phase N k y)) * star (β * star (phase N l y)) =
        α * star β * star (∑ y, phase N k y * star (phase N l y)) := by
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul', star_mul', star_star]
      ring
    rw [h, band_sum_mul_star, ite_eq_right h1, star_zero, mul_zero]
  simp only [e]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum, s1, s2]
  simp

/-! ### The splitting -/

/-- `Y = Y_l + Y_b` for every multiplier, §71.2 [ss:support:2]. -/
theorem band_split (m : ℕ) (a : Site N → ℂ) (V : Site N → ℝ) (x : Site N) :
    gridMult a V x = gridMult (bandMult m true a) V x + gridMult (bandMult m false a) V x := by
  unfold gridMult
  rw [← Complex.add_re, ← Finset.sum_add_distrib]
  refine congrArg Complex.re (Finset.sum_congr rfl fun k _ => ?_)
  unfold bandMult
  by_cases h : torusDist k 0 ≤ m <;> simp [h]

/-- The field of a restricted multiplier reads the coefficients of its band only. -/
theorem band_hat (m : ℕ) (b : Bool) (a : Site N → ℂ) (V : Site N → ℝ) (x : Site N) :
    Measurable (bandHat m b : (Site N → ℝ) → Site N → ℂ) ∧
      gridMult (bandMult m b a) V x = (∑ k, a k * bandHat m b V k * phase N k x).re := by
  refine ⟨Measurable.of_eval fun k => ?_, ?_⟩
  · simp only [band_hat_sum]
    fun_prop
  · unfold gridMult
    refine congrArg Complex.re (Finset.sum_congr rfl fun k _ => ?_)
    unfold bandMult bandHat
    split_ifs <;> simp

/-- The low and the high coefficients of the Gaussian field are independent,
§71.2 [ss:support:2]. -/
theorem band_indep (m : ℕ) : IndepFun (bandHat m true : (Site N → ℝ) → Site N → ℂ)
    (bandHat m false) (noiseLaw N) := by
  set α : Bool → ℂ := fun t => if t then 1 else -Complex.I with hα
  set c : Bool → Site N × Bool → Site N → ℝ := fun b p y =>
    (α p.2 * if decide (torusDist p.1 0 ≤ m) = b then (N : ℂ)⁻¹ * star (phase N p.1 y)
      else 0).re with hc
  have hsum : ∀ b p (V : Site N → ℝ), ∑ y, c b p y * V y = (α p.2 * bandHat m b V p.1).re := by
    intro b p V
    rw [band_hat_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_left_comm, Complex.re_ofReal_mul, mul_comm]
  have horth : ∀ p q, ∑ y, c true p y * c false q y = 0 := by
    intro p q
    by_cases hp : torusDist p.1 0 ≤ m
    swap
    · exact Finset.sum_eq_zero fun y _ => by simp [hc, hp]
    by_cases hq : torusDist q.1 0 ≤ m
    · exact Finset.sum_eq_zero fun y _ => by simp [hc, hq]
    have h1 : p.1 ≠ q.1 := fun h => hq (h ▸ hp)
    have h2 : p.1 + q.1 ≠ 0 := fun h => by
      refine hq ?_
      rw [eq_neg_of_add_eq_zero_right h, band_dist_neg]
      exact hp
    have h := band_re_orth h1 h2 (α p.2 * (N : ℂ)⁻¹) (α q.2 * (N : ℂ)⁻¹)
    simpa only [hc, hp, hq, decide_true, decide_false, ite_true, mul_assoc] using h
  have hmk : Measurable fun (v : Site N × Bool → ℝ) (k : Site N) =>
      (v (k, true) : ℂ) + (v (k, false) : ℂ) * Complex.I := by
    fun_prop
  have hback : ∀ b, (fun (v : Site N × Bool → ℝ) (k : Site N) =>
        (v (k, true) : ℂ) + (v (k, false) : ℂ) * Complex.I) ∘
      (fun V p => ∑ y, c b p y * V y) = (bandHat m b : (Site N → ℝ) → Site N → ℂ) := by
    intro b
    funext V k
    have h1 : ∑ y, c b (k, true) y * V y = (bandHat m b V k).re := by
      rw [hsum]
      simp [hα]
    have h2 : ∑ y, c b (k, false) y * V y = (bandHat m b V k).im := by
      rw [hsum]
      simp [hα]
    simp only [Function.comp_apply, h1, h2, Complex.re_add_im]
  have h := (band_linear_indep (c true) (c false) horth).comp hmk hmk
  rwa [hback, hback] at h

/-- All low coefficients are at most `δ` with positive probability, independent of the grid,
§71.2 [ss:support:2]. -/
theorem band_ball (m : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ p : ℝ, 0 < p ∧ ∀ (N : ℕ) [NeZero N],
    ENNReal.ofReal p ≤ noiseLaw N {V | ∀ k, ‖bandHat m true V k‖ ≤ δ} := by
  set q : ℝ≥0∞ := gaussianReal 0 1 (Set.Icc (-δ) δ) with hq
  have hq1 : q ≤ 1 := prob_le_one
  have hqtop : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hq1
  have hq0 : q ≠ 0 := by
    intro h0
    have h := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) h0
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h
    linarith
  refine ⟨q.toReal ^ ((2 * m + 1) ^ 2), pow_pos (ENNReal.toReal_pos hq0 hqtop) _, fun N _ => ?_⟩
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hqtop]
  have hP : IsProbabilityMeasure (noiseLaw N) := by
    unfold noiseLaw
    infer_instance
  -- the real orthonormal forms `Re X_k - Im X_k`
  set e : Site N → Site N → ℝ := fun k y =>
    (N : ℝ)⁻¹ * ((phase N k y).re + (phase N k y).im) with he
  have horth : ∀ k l, ∑ y, e k y * e l y = if k = l then 1 else 0 := by
    intro k l
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have h : ∀ y, e k y * e l y = ((N : ℝ) ^ 2)⁻¹ *
        ((phase N k y * star (phase N l y)).re + (phase N k y * phase N l y).im) := fun y => by
      simp only [he, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im]
      ring
    have hcast : ((N : ℂ) ^ 2) = (((N : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    have h0 : (if k + l = 0 then (N : ℂ) ^ 2 else 0).im = 0 := by
      split_ifs
      · rw [hcast, Complex.ofReal_im]
      · simp
    rw [Finset.sum_congr rfl fun y _ => h y, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Complex.re_sum, ← Complex.im_sum, band_sum_mul_star, band_sum_mul, h0, add_zero]
    split_ifs
    · rw [hcast, Complex.ofReal_re, inv_mul_cancel₀ (pow_ne_zero 2 hN)]
    · simp
  have hg : HasGaussianLaw (fun (V : Site N → ℝ) k => ∑ y, e k y * V y) (noiseLaw N) := by
    set L : (Site N → ℝ) →ₗ[ℝ] (Site N → ℝ) :=
      LinearMap.pi fun k => ∑ y, e k y • LinearMap.proj y
    have h : (fun (V : Site N → ℝ) k => ∑ y, e k y * V y) =
        fun V => LinearMap.toContinuousLinearMap L V := by
      funext V k
      simp [L]
    rw [h]
    exact band_gaussian _
  have hind : iIndepFun (fun k (V : Site N → ℝ) => ∑ y, e k y * V y) (noiseLaw N) :=
    HasGaussianLaw.iIndepFun_of_covariance_eq_zero hg fun k l hkl =>
      (band_cov _ _).trans ((horth k l).trans (ite_eq_right hkl))
  have hlaw : ∀ k, noiseLaw N ((fun V => ∑ y, e k y * V y) ⁻¹' Set.Icc (-δ) δ) = q := by
    intro k
    have hk : HasGaussianLaw (fun V => ∑ y, e k y * V y) (noiseLaw N) := hg.eval k
    have hvar : ∑ y, e k y ^ 2 = 1 := by
      simp only [sq]
      rw [horth, ite_eq_left rfl]
    have hmap : (noiseLaw N).map (fun V => ∑ y, e k y * V y) = gaussianReal 0 1 := by
      rw [hk.map_eq_gaussianReal, band_mean, band_var, hvar, Real.toNNReal_one]
    rw [hq, ← hmap, Measure.map_apply (by fun_prop) measurableSet_Icc]
  set S := Finset.univ.filter fun k : Site N => torusDist k 0 ≤ m with hS
  have hprod : noiseLaw N (⋂ k ∈ S, (fun V => ∑ y, e k y * V y) ⁻¹' Set.Icc (-δ) δ) =
      q ^ S.card := by
    rw [hind.measure_inter_preimage_eq_mul S (sets := fun _ => Set.Icc (-δ) δ)
      (fun _ _ => measurableSet_Icc), Finset.prod_congr rfl (fun k _ => hlaw k),
      Finset.prod_const]
  calc q ^ ((2 * m + 1) ^ 2) ≤ q ^ S.card := pow_le_pow_right_of_le_one' hq1 (band_card m)
    _ = noiseLaw N (⋂ k ∈ S, (fun V => ∑ y, e k y * V y) ⁻¹' Set.Icc (-δ) δ) := hprod.symm
    _ ≤ _ := by
      refine measure_mono fun V hV k => ?_
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Icc] at hV
      by_cases hk : torusDist k 0 ≤ m
      swap
      · simp [bandHat, hk, hδ.le]
      have hk1 := hV k (by simpa [hS] using hk)
      have hk2 := hV (-k) (by simpa [hS, band_dist_neg] using hk)
      have hX : bandHat m true V k = ∑ y, (V y : ℂ) * ((N : ℂ)⁻¹ * star (phase N k y)) := by
        rw [band_hat_sum]
        simp [hk]
      have hinv : (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
        push_cast
        ring
      have hre : (bandHat m true V k).re = ∑ y, V y * ((N : ℝ)⁻¹ * (phase N k y).re) := by
        rw [hX, Complex.re_sum, hinv]
        simp only [Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
      have him : (bandHat m true V k).im = -∑ y, V y * ((N : ℝ)⁻¹ * (phase N k y).im) := by
        rw [hX, Complex.im_sum, hinv, ← Finset.sum_neg_distrib]
        simp only [Complex.im_ofReal_mul, Complex.star_def, Complex.conj_im, mul_neg]
      have hneg : ∀ y, phase N (-k) y = star (phase N k y) := fun y => by
        simp only [← starRingEnd_apply, phase, map_mul, Prod.fst_neg, Prod.snd_neg, neg_mul,
          AddChar.map_neg_eq_conj]
      have hg1 : ∑ y, e k y * V y = (bandHat m true V k).re - (bandHat m true V k).im := by
        rw [hre, him, sub_neg_eq_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by
          simp only [he]
          ring
      have hg2 : ∑ y, e (-k) y * V y = (bandHat m true V k).re + (bandHat m true V k).im := by
        rw [hre, him, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => by
          simp only [he, hneg, Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
      rw [hg1] at hk1
      rw [hg2] at hk2
      have h1 := sq_le_sq' hk1.1 hk1.2
      have h2 := sq_le_sq' hk2.1 hk2.2
      refine (sq_le_sq₀ (norm_nonneg _) hδ.le).1 ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      linarith

/-! ### The low fields in `C^{3/4}` -/

omit [NeZero N] in
/-- A bound of the increments by `K dist^{3/4}` bounds the Hölder seminorm, §3.2 [ext:2.2]. -/
private lemma band_semi_le {E : Type*} [NormedAddCommGroup E] (f : Site N → E) {K : ℝ}
    (hK : 0 ≤ K) (H : ∀ x y, ‖f x - f y‖ ≤ K * gridDist x y ^ (3 / 4 : ℝ)) :
    holderSemi (3 / 4) f ≤ K := by
  refine ciSup_le fun p => ?_
  have h0 : 0 ≤ gridDist p.1 p.2 ^ (3 / 4 : ℝ) := by
    unfold gridDist
    positivity
  exact div_le_of_le_mul₀ h0 hK (H p.1 p.2)

/-- A character of `ℤ/N` differs from one by at most the product of the two least representatives,
§3.1 [ext:2.1]. -/
private lemma band_char_le (j d : ZMod N) :
    ‖(ZMod.stdAddChar (j * d) : ℂ) - 1‖ ≤
      2 * Real.pi * (j.valMinAbs.natAbs : ℝ) * (d.valMinAbs.natAbs : ℝ) / N := by
  have h : j * d = ((j.valMinAbs * d.valMinAbs : ℤ) : ZMod N) := by
    rw [Int.cast_mul, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
  have e : (ZMod.stdAddChar (j * d) : ℂ) = Complex.exp (Complex.I *
      ((2 * Real.pi * ((j.valMinAbs : ℝ) * (d.valMinAbs : ℝ)) / N : ℝ) : ℂ)) := by
    rw [h, ZMod.stdAddChar_coe]
    refine congrArg Complex.exp ?_
    push_cast
    ring
  rw [e]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_mul, Nat.abs_cast, Nat.cast_natAbs,
    Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, mul_assoc (2 * Real.pi)]

/-- The increment of a character at a low frequency, §71.2 [ss:support:2]. -/
private lemma band_phase_sub {m : ℕ} {k : Site N} (hk : torusDist k 0 ≤ m) (x y : Site N) :
    ‖phase N k x - phase N k y‖ ≤ 4 * Real.pi * m * gridDist x y := by
  have hmul : phase N k x = phase N k y * phase N k (x - y) := by
    have h : ∀ u v : Site N, phase N k (u + v) = phase N k u * phase N k v := fun u v => by
      simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
      ring
    rw [← h, add_sub_cancel]
  have hk' := hk
  unfold torusDist at hk'
  rw [max_le_iff, band_cyc, band_cyc, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero] at hk'
  have hd1 : (x - y).1.valMinAbs.natAbs ≤ torusDist x y := by
    rw [Prod.fst_sub, ← band_cyc]
    exact le_max_left _ _
  have hd2 : (x - y).2.valMinAbs.natAbs ≤ torusDist x y := by
    rw [Prod.snd_sub, ← band_cyc]
    exact le_max_right _ _
  have hchar : ∀ j d : ZMod N, j.valMinAbs.natAbs ≤ m → d.valMinAbs.natAbs ≤ torusDist x y →
      ‖(ZMod.stdAddChar (j * d) : ℂ) - 1‖ ≤ 2 * Real.pi * m * gridDist x y := by
    intro j d hj hd
    refine (band_char_le j d).trans ?_
    have h1 : (j.valMinAbs.natAbs : ℝ) ≤ m := by exact_mod_cast hj
    have h2 : (d.valMinAbs.natAbs : ℝ) ≤ torusDist x y := by exact_mod_cast hd
    unfold gridDist
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (Nat.cast_nonneg _)
      (by positivity)
  have hsplit : ∀ u v : ℂ, ‖u‖ = 1 → ‖u * v - 1‖ ≤ ‖v - 1‖ + ‖u - 1‖ := by
    intro u v hu
    have e : u * v - 1 = u * (v - 1) + (u - 1) := by ring
    rw [e]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, hu, one_mul]
  rw [hmul, ← mul_sub_one, norm_mul, band_norm_phase, one_mul]
  have h1 := hchar _ _ hk'.1 hd1
  have h2 := hchar _ _ hk'.2 hd2
  have h := hsplit (ZMod.stdAddChar (k.1 * (x - y).1)) (ZMod.stdAddChar (k.2 * (x - y).2))
    (by rw [ZMod.stdAddChar_apply, Circle.norm_coe])
  unfold phase
  linarith

/-- The low field of a multiplier bounded by one is small in `C^{3/4}` when the low coefficients are
small, §71.2 [ss:support:2]. -/
theorem band_holder : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (m : ℕ) (a : Site N → ℂ)
    (V : Site N → ℝ) (δ : ℝ), 1 ≤ m → (∀ k, ‖a k‖ ≤ 1) → (∀ k, ‖bandHat m true V k‖ ≤ δ) →
      holderNorm (3 / 4) (gridMult (bandMult m true a) V) ≤ C * m ^ 3 * δ := by
  refine ⟨150, by norm_num, fun N _ m a V δ hm ha hV => ?_⟩
  set S := Finset.univ.filter fun k : Site N => torusDist k 0 ≤ m with hS
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hV 0)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcard : (S.card : ℝ) ≤ 9 * (m : ℝ) ^ 2 := by
    have h : (S.card : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2 := by exact_mod_cast band_card (N := N) m
    nlinarith
  set f := gridMult (bandMult m true a) V with hfdef
  have hf : ∀ x, f x = (∑ k ∈ S, a k * bandHat m true V k * phase N k x).re := by
    intro x
    rw [hfdef, (band_hat m true a V x).2]
    refine congrArg Complex.re (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_).symm
    have h : ¬ torusDist k 0 ≤ m := by simpa [hS] using hk
    simp [bandHat, h]
  have hcoef : ∀ k, ‖a k‖ * ‖bandHat m true V k‖ ≤ δ := fun k =>
    (mul_le_mul (ha k) (hV k) (norm_nonneg _) zero_le_one).trans_eq (one_mul δ)
  have hsup : ∀ x, ‖f x‖ ≤ S.card * δ := by
    intro x
    rw [hf, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
    rw [norm_mul, norm_mul, band_norm_phase, mul_one]
    exact hcoef k
  have hinc : ∀ x y, ‖f x - f y‖ ≤ S.card * δ * (4 * Real.pi * m * gridDist x y) := by
    intro x y
    rw [hf, hf, ← Complex.sub_re, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [mul_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_
    rw [← mul_sub, norm_mul, norm_mul]
    have hk' : torusDist k 0 ≤ m := by simpa [hS] using hk
    exact mul_le_mul (hcoef k) (band_phase_sub hk' x y) (norm_nonneg _) hδ
  have hdist : ∀ x y : Site N, gridDist x y ≤ gridDist x y ^ (3 / 4 : ℝ) := by
    intro x y
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hlt : torusDist x y < N := max_lt ((min_le_left _ _).trans_lt (ZMod.val_lt _))
      ((min_le_left _ _).trans_lt (ZMod.val_lt _))
    refine Real.self_le_rpow_of_le_one (by unfold gridDist; positivity) ?_ (by norm_num)
    unfold gridDist
    rw [div_le_one hN]
    exact_mod_cast hlt.le
  have hsemi : holderSemi (3 / 4) f ≤ S.card * δ * (4 * Real.pi * m) := by
    refine band_semi_le f (by positivity) fun x y => (hinc x y).trans ?_
    rw [← mul_assoc (S.card * δ)]
    exact mul_le_mul_of_nonneg_left (hdist x y) (by positivity)
  have hsupr : (⨆ x, ‖f x‖) ≤ S.card * δ := ciSup_le hsup
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have h1 : (S.card : ℝ) * δ ≤ 9 * (m : ℝ) ^ 3 * δ := by
    refine mul_le_mul_of_nonneg_right (hcard.trans ?_) hδ
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 (by norm_num)) (by norm_num)
  have h2 : (S.card : ℝ) * δ * (4 * Real.pi * m) ≤ 36 * Real.pi * (m : ℝ) ^ 3 * δ := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hδ)
      (by positivity : (0 : ℝ) ≤ 4 * Real.pi * m)
    exact h.trans_eq (by ring)
  have h3 : 36 * Real.pi * (m : ℝ) ^ 3 * δ ≤ 36 * 3.15 * (m : ℝ) ^ 3 * δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpi.le (by norm_num)) (by positivity)) hδ
  have h4 : 0 ≤ (m : ℝ) ^ 3 * δ := by positivity
  unfold holderNorm
  linarith

/-! ### The algebra `C^{3/4}` -/

/-- The triangle inequality in `C^{3/4}`, and the measurability of the norm. -/
theorem holderNorm_add_le (f g : Site N → ℝ) : Measurable (holderNorm (3 / 4) :
    (Site N → ℝ) → ℝ) ∧ holderNorm (3 / 4) (fun x => f x + g x) ≤
      holderNorm (3 / 4) f + holderNorm (3 / 4) g := by
  constructor
  · unfold holderNorm holderSemi
    refine (Measurable.iSup fun x => (measurable_pi_apply x).norm).add
      (Measurable.iSup fun p => ?_)
    exact ((measurable_pi_apply p.1).sub (measurable_pi_apply p.2)).norm.div_const _
  · have hf := fun x y => holderNorm_bounds (α := 3 / 4) (by norm_num) f x y
    have hg := fun x y => holderNorm_bounds (α := 3 / 4) (by norm_num) g x y
    have h1 : (⨆ x, ‖f x + g x‖) ≤ (⨆ x, ‖f x‖) + ⨆ x, ‖g x‖ := ciSup_le fun x =>
      (norm_add_le _ _).trans (add_le_add (le_ciSup (Set.finite_range fun x => ‖f x‖).bddAbove x)
        (le_ciSup (Set.finite_range fun x => ‖g x‖).bddAbove x))
    have h2 : holderSemi (3 / 4) (fun x => f x + g x) ≤
        holderSemi (3 / 4) f + holderSemi (3 / 4) g := by
      refine band_semi_le _ (add_nonneg (hf 0 0).2.2.1 (hg 0 0).2.2.1) fun x y => ?_
      rw [add_mul, add_sub_add_comm]
      exact (norm_add_le _ _).trans (add_le_add (hf x y).2.1 (hg x y).2.1)
    unfold holderNorm
    linarith

/-- `C^{3/4}` is an algebra on the grid. -/
theorem holderNorm_mul_le {E : Type*} [NormedRing E] (f g : Site N → E) :
    holderNorm (3 / 4) (fun x => f x * g x) ≤ holderNorm (3 / 4) f * holderNorm (3 / 4) g := by
  have hf := fun x y => holderNorm_bounds (α := 3 / 4) (by norm_num) f x y
  have hg := fun x y => holderNorm_bounds (α := 3 / 4) (by norm_num) g x y
  set a := ⨆ x, ‖f x‖ with ha
  set b := ⨆ x, ‖g x‖ with hb
  have fa : ∀ x, ‖f x‖ ≤ a := fun x => le_ciSup (Set.finite_range fun x => ‖f x‖).bddAbove x
  have gb : ∀ x, ‖g x‖ ≤ b := fun x => le_ciSup (Set.finite_range fun x => ‖g x‖).bddAbove x
  have a0 : 0 ≤ a := (norm_nonneg _).trans (fa 0)
  have b0 : 0 ≤ b := (norm_nonneg _).trans (gb 0)
  have sf := (hf 0 0).2.2.1
  have sg := (hg 0 0).2.2.1
  have h1 : (⨆ x, ‖f x * g x‖) ≤ a * b := ciSup_le fun x =>
    (norm_mul_le _ _).trans (mul_le_mul (fa x) (gb x) (norm_nonneg _) a0)
  have h2 : holderSemi (3 / 4) (fun x => f x * g x) ≤
      a * holderSemi (3 / 4) g + holderSemi (3 / 4) f * b := by
    refine band_semi_le _ (by positivity) fun x y => ?_
    have h0 : 0 ≤ gridDist x y ^ (3 / 4 : ℝ) := by
      unfold gridDist
      positivity
    have e : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have k1 := (norm_mul_le (f x) (g x - g y)).trans
      (mul_le_mul (fa x) (hg x y).2.1 (norm_nonneg _) a0)
    have k2 := (norm_mul_le (f x - f y) (g y)).trans
      (mul_le_mul (hf x y).2.1 (gb y) (norm_nonneg _) (mul_nonneg sf h0))
    linarith
  unfold holderNorm
  rw [← ha, ← hb]
  nlinarith [mul_nonneg sf sg]

end AndersonEdge
