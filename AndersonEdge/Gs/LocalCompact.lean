module

public import AndersonEdge.Gs.Heat

/-!
# Local compactness in `H¹(ℝ²)`

Weak convergence with bounded energy gives strong convergence on bounded sets.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace AndersonEdge

/-! ### The heat kernel as a probability density

These facts serve the local compactness on the plane used in the proof of Lemma 14 [pt:compact]. -/

/-- Lebesgue measure on the plane is a Haar measure, as used for the translations in the heat
semigroup. -/
private lemma lc_isAddHaarMeasure : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] lc_isAddHaarMeasure

/-- The heat kernel is nonnegative at positive times. -/
private lemma lc_heat_nonneg {t : ℝ} (ht : 0 < t) (x : ℝ × ℝ) : 0 ≤ heat t x := by
  unfold heat
  positivity

/-- The heat kernel is at most its value at the origin. -/
private lemma lc_heat_le {t : ℝ} (ht : 0 < t) (x : ℝ × ℝ) : heat t x ≤ (4 * Real.pi * t)⁻¹ := by
  unfold heat
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x.1, sq_nonneg x.2])
    (by positivity)

/-- The heat kernel is measurable. -/
private lemma lc_heat_measurable (t : ℝ) : Measurable (heat t) := by
  unfold heat
  fun_prop

/-- The heat kernel is a product of two one-dimensional Gaussians. -/
private lemma lc_heat_eq_mul (t : ℝ) (x : ℝ × ℝ) : heat t x = (4 * Real.pi * t)⁻¹ *
    (Real.exp (-(4 * t)⁻¹ * x.1 ^ 2) * Real.exp (-(4 * t)⁻¹ * x.2 ^ 2)) := by
  unfold heat
  rw [← Real.exp_add]
  congr 2
  ring

/-- The second moment of a one-dimensional Gaussian. -/
private lemma lc_gauss_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun s : ℝ => s ^ 2 * Real.exp (-b * s ^ 2)) ∧
      ∫ s : ℝ, s ^ 2 * Real.exp (-b * s ^ 2) = (2 * b)⁻¹ * Real.sqrt (Real.pi / b) := by
  have h2 : Integrable (fun s : ℝ => s ^ 2 * Real.exp (-b * s ^ 2)) := by
    have := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
    simpa only [Real.rpow_two] using this
  refine ⟨h2, ?_⟩
  have hd : ∀ s : ℝ, HasDerivAt (fun s => s * Real.exp (-b * s ^ 2))
      (Real.exp (-b * s ^ 2) - 2 * b * (s ^ 2 * Real.exp (-b * s ^ 2))) s := by
    intro s
    have h := (hasDerivAt_id s).mul (((hasDerivAt_pow 2 s).const_mul (-b)).exp)
    refine h.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((integrable_exp_neg_mul_sq hb).sub (h2.const_mul (2 * b)))
    (integrable_mul_exp_neg_mul_sq hb)
  rw [integral_sub (integrable_exp_neg_mul_sq hb) (h2.const_mul (2 * b)), integral_const_mul,
    integral_gaussian, sub_eq_zero] at h0
  rw [h0, inv_mul_cancel_left₀ (by positivity)]

/-- The heat kernel has integral one. -/
private lemma lc_heat_mass {t : ℝ} (ht : 0 < t) : Integrable (heat t) ∧ ∫ x, heat t x = 1 := by
  have hb : (0 : ℝ) < (4 * t)⁻¹ := by positivity
  have e : heat t = fun x : ℝ × ℝ => (4 * Real.pi * t)⁻¹ *
      (Real.exp (-(4 * t)⁻¹ * x.1 ^ 2) * Real.exp (-(4 * t)⁻¹ * x.2 ^ 2)) :=
    funext (lc_heat_eq_mul t)
  rw [e]
  refine ⟨((integrable_exp_neg_mul_sq hb).mul_prod (integrable_exp_neg_mul_sq hb)).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun s : ℝ => Real.exp (-(4 * t)⁻¹ * s ^ 2))
      (fun s : ℝ => Real.exp (-(4 * t)⁻¹ * s ^ 2)), integral_gaussian,
    Real.mul_self_sqrt (by positivity)]
  field_simp

/-- The second moment of the heat kernel, in the Euclidean length, is `4t`. -/
private lemma lc_heat_moment {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => heat t x * (x.1 ^ 2 + x.2 ^ 2)) ∧
      ∫ x, heat t x * (x.1 ^ 2 + x.2 ^ 2) = 4 * t := by
  have hb : (0 : ℝ) < (4 * t)⁻¹ := by positivity
  set a : ℝ → ℝ := fun s => s ^ 2 * Real.exp (-(4 * t)⁻¹ * s ^ 2) with ha
  set g : ℝ → ℝ := fun s => Real.exp (-(4 * t)⁻¹ * s ^ 2) with hg
  have ia : Integrable a := (lc_gauss_sq hb).1
  have ig : Integrable g := integrable_exp_neg_mul_sq hb
  have va : ∫ s, a s = (2 * (4 * t)⁻¹)⁻¹ * Real.sqrt (Real.pi / (4 * t)⁻¹) := (lc_gauss_sq hb).2
  have vg : ∫ s, g s = Real.sqrt (Real.pi / (4 * t)⁻¹) := integral_gaussian _
  have e : (fun x : ℝ × ℝ => heat t x * (x.1 ^ 2 + x.2 ^ 2)) = fun x : ℝ × ℝ =>
      (4 * Real.pi * t)⁻¹ * (a x.1 * g x.2 + g x.1 * a x.2) := by
    funext x
    rw [lc_heat_eq_mul]
    simp only [ha, hg]
    ring
  have i1 : Integrable (fun x : ℝ × ℝ => a x.1 * g x.2) := ia.mul_prod ig
  have i2 : Integrable (fun x : ℝ × ℝ => g x.1 * a x.2) := ig.mul_prod ia
  rw [e]
  refine ⟨(i1.add i2).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add i1 i2, Measure.volume_eq_prod, integral_prod_mul a g,
    integral_prod_mul g a, va, vg]
  have h : Real.sqrt (Real.pi / (4 * t)⁻¹) * Real.sqrt (Real.pi / (4 * t)⁻¹) =
      Real.pi / (4 * t)⁻¹ := Real.mul_self_sqrt (by positivity)
  rw [mul_assoc, mul_comm (Real.sqrt _) ((2 * (4 * t)⁻¹)⁻¹ * _), mul_assoc, h]
  field_simp
  ring

/-- The measure with density `heat t`, used for the local compactness in the proof of Lemma 14
[pt:compact]. -/
def localCompact_heatLaw (t : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun y => ENNReal.ofReal (heat t y)

/-- The measure with density `heat t` is a probability measure. -/
private lemma lc_prob {t : ℝ} (ht : 0 < t) : IsProbabilityMeasure (localCompact_heatLaw t) := by
  refine ⟨?_⟩
  rw [localCompact_heatLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (lc_heat_mass ht).1
      (Eventually.of_forall (lc_heat_nonneg ht)), (lc_heat_mass ht).2, ENNReal.ofReal_one]

/-- The measure with density `heat t` is bounded by a multiple of Lebesgue measure. -/
private lemma lc_law_le {t : ℝ} (ht : 0 < t) :
    localCompact_heatLaw t ≤ ENNReal.ofReal (4 * Real.pi * t)⁻¹ • volume := by
  rw [localCompact_heatLaw, ← withDensity_const]
  exact withDensity_mono (Eventually.of_forall fun y => ENNReal.ofReal_le_ofReal (lc_heat_le ht y))

/-- The second moment of the measure with density `heat t`. -/
private lemma lc_moment {t : ℝ} (ht : 0 < t) :
    ∫⁻ y, ENNReal.ofReal (y.1 ^ 2 + y.2 ^ 2) ∂localCompact_heatLaw t = ENNReal.ofReal (4 * t) := by
  rw [localCompact_heatLaw, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (lc_heat_measurable t).ennreal_ofReal (Eventually.of_forall fun y => ENNReal.ofReal_lt_top),
    ← (lc_heat_moment ht).2, ofReal_integral_eq_lintegral_ofReal (lc_heat_moment ht).1
      (Eventually.of_forall fun y => mul_nonneg (lc_heat_nonneg ht y) (by positivity))]
  exact lintegral_congr fun y => by
    simp only [Pi.mul_apply, ENNReal.ofReal_mul (lc_heat_nonneg ht y)]

/-! ### Jensen's inequality and the translations, for Lemma 14 [pt:compact] -/

/-- The square of an extended norm, as a real number. -/
private lemma lc_enorm_sq {E : Type*} [SeminormedAddGroup E] (a : E) :
    ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The square of the `L²` seminorm is the integral of the square. -/
private lemma lc_eLpNorm_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {F : α → E} (hF : AEStronglyMeasurable F μ) :
    eLpNorm F 2 μ ^ 2 = ∫⁻ a, ‖F a‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hF
  simpa using h

/-- Jensen's inequality for the square of the norm of a mean. -/
private lemma lc_enorm_integral_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] {F : α → E}
    (hF : AEStronglyMeasurable F μ) : ‖∫ a, F a ∂μ‖ₑ ^ 2 ≤ ∫⁻ a, ‖F a‖ₑ ^ 2 ∂μ := by
  have h1 : ‖∫ a, F a ∂μ‖ₑ ≤ eLpNorm F 2 μ :=
    (eNorm_integral_le_lintegral_eNorm F).trans ((eLpNorm_one_eq_lintegral_eNorm hF).symm.le.trans
      (eLpNorm_le_eLpNorm_of_exponent_le one_le_two))
  exact (pow_le_pow_left' h1 2).trans_eq (lc_eLpNorm_sq hF)

section

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The integral of the square of a function of `L²`. -/
private lemma lc_lintegral_sq {g : ℝ × ℝ → 𝕜} (hg : MemLp g 2) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) := by
  have hi : Integrable fun x => ‖g x‖ ^ 2 :=
    MemLp.integrable_norm_pow (p := 2) (by exact_mod_cast hg) two_ne_zero
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity)]
  exact lintegral_congr fun x => lc_enorm_sq _

/-- The semigroup is a mean of translates. -/
private lemma lc_heatOp_eq {t : ℝ} (ht : 0 < t) (g : ℝ × ℝ → 𝕜) (x : ℝ × ℝ) :
    heatOp t g x = ∫ y, g (x - y) ∂localCompact_heatLaw t := by
  rw [localCompact_heatLaw, integral_withDensity_eq_integral_toReal_smul
    (lc_heat_measurable t).ennreal_ofReal (Eventually.of_forall fun y => ENNReal.ofReal_lt_top),
    heatOp, ← integral_sub_left_eq_self (fun y => heat t (x - y) • g y) volume x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [sub_sub_cancel, ENNReal.toReal_ofReal (lc_heat_nonneg ht y)]

/-- The translation estimate in `L²` for test functions, with the Euclidean length. -/
private lemma lc_translate {φ : ℝ × ℝ → 𝕜} (hφ : IsTest φ) (y : ℝ × ℝ) :
    ∫⁻ x, ‖φ x - φ (x - y)‖ₑ ^ 2 ≤ ENNReal.ofReal (y.1 ^ 2 + y.2 ^ 2) *
      ∫⁻ x, (‖pd (1, 0) φ x‖ₑ ^ 2 + ‖pd (0, 1) φ x‖ₑ ^ 2) := by
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hD : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  have hc1 : Continuous (pd (1, 0) φ) := hD.clm_apply continuous_const
  have hc2 : Continuous (pd (0, 1) φ) := hD.clm_apply continuous_const
  set q : ℝ × ℝ → ℝ≥0∞ := fun z => ‖pd (1, 0) φ z‖ₑ ^ 2 + ‖pd (0, 1) φ z‖ₑ ^ 2 with hq
  have hqc : Continuous q :=
    ((ENNReal.continuous_pow 2).comp hc1.eNorm).add ((ENNReal.continuous_pow 2).comp hc2.eNorm)
  set c := ENNReal.ofReal (y.1 ^ 2 + y.2 ^ 2) with hc
  have hpt : ∀ z, ‖fderiv ℝ φ z y‖ₑ ^ 2 ≤ c * q z := by
    intro z
    have e : fderiv ℝ φ z y = y.1 • pd (1, 0) φ z + y.2 • pd (0, 1) φ z := by
      have hy : y = y.1 • ((1 : ℝ), (0 : ℝ)) + y.2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => arg 2; rw [hy]
      rw [map_add, map_smul, map_smul]
      rfl
    have h1 : ‖fderiv ℝ φ z y‖ ≤ |y.1| * ‖pd (1, 0) φ z‖ + |y.2| * ‖pd (0, 1) φ z‖ := by
      rw [e]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h2 : ‖fderiv ℝ φ z y‖ ^ 2 ≤
        (y.1 ^ 2 + y.2 ^ 2) * (‖pd (1, 0) φ z‖ ^ 2 + ‖pd (0, 1) φ z‖ ^ 2) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      nlinarith [sq_nonneg (|y.1| * ‖pd (0, 1) φ z‖ - |y.2| * ‖pd (1, 0) φ z‖), sq_abs y.1,
        sq_abs y.2]
    simp only [hq, hc, lc_enorm_sq]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2
  have hftc : ∀ x, ‖φ x - φ (x - y)‖ₑ ^ 2 ≤
      ∫⁻ s in Set.Ioc (0 : ℝ) 1, c * q (x - y + s • y) := by
    intro x
    have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => φ (x - y + s • y))
        (fderiv ℝ φ (x - y + s • y) y) s := by
      intro s
      have l : HasDerivAt (fun s : ℝ => x - y + s • y) y s := by
        simpa using ((hasDerivAt_id s).smul_const y).const_add (x - y)
      exact (hd _).hasFDerivAt.comp_hasDerivAt s l
    have hcont : Continuous fun s : ℝ => fderiv ℝ φ (x - y + s • y) y :=
      (hD.comp (by fun_prop : Continuous fun s : ℝ => x - y + s • y)).clm_apply continuous_const
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun s _ => hder s) (hcont.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, add_zero, sub_add_cancel] at hi
    rw [← hi, intervalIntegral.integral_of_le zero_le_one]
    have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    exact (lc_enorm_integral_sq hcont.aestronglyMeasurable).trans (lintegral_mono fun s => hpt _)
  have hm : Measurable (Function.uncurry fun (x : ℝ × ℝ) (s : ℝ) => c * q (x - y + s • y)) :=
    (hqc.measurable.comp
      (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ => p.1 - y + p.2 • y)).const_mul c
  calc ∫⁻ x, ‖φ x - φ (x - y)‖ₑ ^ 2
      ≤ ∫⁻ x, ∫⁻ s in Set.Ioc (0 : ℝ) 1, c * q (x - y + s • y) := lintegral_mono hftc
    _ = ∫⁻ s in Set.Ioc (0 : ℝ) 1, ∫⁻ x, c * q (x - y + s • y) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ _ in Set.Ioc (0 : ℝ) 1, c * ∫⁻ x, q x := by
        refine lintegral_congr fun s => ?_
        have e : ∀ x : ℝ × ℝ, x - y + s • y = x + (s • y - y) := fun x => by abel
        rw [lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
        simp only [e]
        rw [lintegral_add_right_eq_self q (s • y - y)]
    _ = c * ∫⁻ x, q x := by simp

/-- The heat semigroup is close to the identity for small times, for test functions. -/
private lemma lc_close_test {φ : ℝ × ℝ → 𝕜} (hφ : IsTest φ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, ‖φ x - heatOp t φ x‖ₑ ^ 2 ≤ ENNReal.ofReal (4 * t) *
      ∫⁻ x, (‖pd (1, 0) φ x‖ₑ ^ 2 + ‖pd (0, 1) φ x‖ₑ ^ 2) := by
  have := lc_prob ht
  have hφc : Continuous φ := hφ.1.continuous
  obtain ⟨B, hB⟩ := hφ.2.exists_bound_of_continuous hφc
  have hi : ∀ x, Integrable (fun y => φ (x - y)) (localCompact_heatLaw t) := fun x =>
    Integrable.of_bound (hφc.comp (by fun_prop : Continuous fun y => x - y)).aestronglyMeasurable
      B (Eventually.of_forall fun y => hB _)
  have hpt : ∀ x, ‖φ x - heatOp t φ x‖ₑ ^ 2 ≤
      ∫⁻ y, ‖φ x - φ (x - y)‖ₑ ^ 2 ∂localCompact_heatLaw t := by
    intro x
    have e : φ x - heatOp t φ x = ∫ y, (φ x - φ (x - y)) ∂localCompact_heatLaw t := by
      rw [lc_heatOp_eq ht, integral_sub (integrable_const _) (hi x), integral_const]
      simp
    rw [e]
    exact lc_enorm_integral_sq ((integrable_const _).sub (hi x)).aestronglyMeasurable
  have hm : Measurable (Function.uncurry fun x y : ℝ × ℝ => ‖φ x - φ (x - y)‖ₑ ^ 2) :=
    (((hφc.comp continuous_fst).sub
      (hφc.comp (continuous_fst.sub continuous_snd))).eNorm.measurable).pow_const 2
  calc ∫⁻ x, ‖φ x - heatOp t φ x‖ₑ ^ 2
      ≤ ∫⁻ x, ∫⁻ y, ‖φ x - φ (x - y)‖ₑ ^ 2 ∂localCompact_heatLaw t := lintegral_mono hpt
    _ = ∫⁻ y, ∫⁻ x, ‖φ x - φ (x - y)‖ₑ ^ 2 ∂volume ∂localCompact_heatLaw t :=
        lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ y, ENNReal.ofReal (y.1 ^ 2 + y.2 ^ 2) *
          (∫⁻ x, (‖pd (1, 0) φ x‖ₑ ^ 2 + ‖pd (0, 1) φ x‖ₑ ^ 2)) ∂localCompact_heatLaw t :=
        lintegral_mono fun y => lc_translate hφ y
    _ = _ := by rw [lintegral_mul_const _ (by fun_prop), lc_moment ht]

/-! ### The semigroup on `L²`, for Lemma 14 [pt:compact] -/

/-- A translate of the heat kernel is in `L²`. -/
private lemma lc_heat_memLp {t : ℝ} (ht : 0 < t) (x : ℝ × ℝ) :
    MemLp (fun y => heat t (x - y)) 2 := by
  have hm : Measurable fun y => heat t (x - y) :=
    (lc_heat_measurable t).comp (measurable_const.sub measurable_id)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine (((lc_heat_mass ht).1.comp_sub_left x).const_mul (4 * Real.pi * t)⁻¹).mono'
    (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (lc_heat_le ht _) (lc_heat_nonneg ht _)

/-- The semigroup is linear on `L²`. -/
private lemma lc_heatOp_sub {t : ℝ} (ht : 0 < t) {g g' : ℝ × ℝ → 𝕜} (hg : MemLp g 2)
    (hg' : MemLp g' 2) (x : ℝ × ℝ) : heatOp t (g - g') x = heatOp t g x - heatOp t g' x := by
  have hi : ∀ u : ℝ × ℝ → 𝕜, MemLp u 2 → Integrable (fun y => heat t (x - y) • u y) :=
    fun u hu => memLp_one_iff_integrable.1 ((lc_heat_memLp ht x).smul hu)
  simp only [heatOp, Pi.sub_apply, smul_sub]
  exact integral_sub (hi g hg) (hi g' hg')

/-- The semigroup depends only on the almost everywhere class. -/
private lemma lc_heatOp_congr {g g' : ℝ × ℝ → 𝕜} (h : g =ᵐ[volume] g') (t : ℝ) :
    heatOp t g = heatOp t g' :=
  funext fun _ => integral_congr_ae (h.mono fun y hy => by simp only [hy])

/-- The semigroup of a measurable function is measurable. -/
private lemma lc_heatOp_meas {g : ℝ × ℝ → 𝕜} (hg : AEStronglyMeasurable g) (t : ℝ) :
    StronglyMeasurable (heatOp t g) := by
  rw [lc_heatOp_congr hg.ae_eq_mk]
  have h : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => heat t (p.1 - p.2) :=
    (lc_heat_measurable t).comp (measurable_fst.sub measurable_snd)
  exact (h.stronglyMeasurable.smul
    (hg.stronglyMeasurable_mk.comp_measurable measurable_snd)).integral_prod_right'

/-- Jensen's inequality for the semigroup. -/
private lemma lc_enorm_heatOp_sq {g : ℝ × ℝ → 𝕜} (hg : StronglyMeasurable g) {t : ℝ} (ht : 0 < t)
    (x : ℝ × ℝ) : ‖heatOp t g x‖ₑ ^ 2 ≤ ∫⁻ y, ‖g (x - y)‖ₑ ^ 2 ∂localCompact_heatLaw t := by
  have := lc_prob ht
  rw [lc_heatOp_eq ht]
  exact lc_enorm_integral_sq
    (hg.comp_measurable (measurable_const.sub measurable_id)).aestronglyMeasurable

/-- The semigroup does not increase the `L²` norm. -/
private lemma lc_heatOp_eLpNorm_le {g : ℝ × ℝ → 𝕜} (hg : AEStronglyMeasurable g) {t : ℝ}
    (ht : 0 < t) : eLpNorm (heatOp t g) 2 volume ≤ eLpNorm g 2 volume := by
  have := lc_prob ht
  have hg' := hg.stronglyMeasurable_mk
  have hae := hg.ae_eq_mk
  rw [eLpNorm_congr_ae hae, lc_heatOp_congr hae, ← ENNReal.pow_le_pow_left_iff two_ne_zero,
    lc_eLpNorm_sq (lc_heatOp_meas hg'.aestronglyMeasurable t).aestronglyMeasurable,
    lc_eLpNorm_sq hg'.aestronglyMeasurable]
  have hm : Measurable (Function.uncurry fun x y : ℝ × ℝ => ‖hg.mk g (x - y)‖ₑ ^ 2) :=
    ((hg'.comp_measurable (measurable_fst.sub measurable_snd)).eNorm).pow_const 2
  calc ∫⁻ x, ‖heatOp t (hg.mk g) x‖ₑ ^ 2
      ≤ ∫⁻ x, ∫⁻ y, ‖hg.mk g (x - y)‖ₑ ^ 2 ∂localCompact_heatLaw t :=
        lintegral_mono (lc_enorm_heatOp_sq hg' ht)
    _ = ∫⁻ y, ∫⁻ x, ‖hg.mk g (x - y)‖ₑ ^ 2 ∂volume ∂localCompact_heatLaw t :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ _, (∫⁻ x, ‖hg.mk g x‖ₑ ^ 2) ∂localCompact_heatLaw t :=
        lintegral_congr fun y => lintegral_sub_right_eq_self (fun x => ‖hg.mk g x‖ₑ ^ 2) y
    _ = ∫⁻ x, ‖hg.mk g x‖ₑ ^ 2 := by rw [lintegral_const, measure_univ, mul_one]

/-- The semigroup maps `L²` to `L²`. -/
private lemma lc_heatOp_memLp {g : ℝ × ℝ → 𝕜} (hg : MemLp g 2) {t : ℝ} (ht : 0 < t) :
    MemLp (heatOp t g) 2 :=
  (lc_heatOp_eLpNorm_le hg.aestronglyMeasurable ht).trans_lt hg.eLpNorm_lt_top

/-- The semigroup is close to the identity on `H¹` for small times; the form in which it is used
for the local compactness in the proof of Lemma 14 [pt:compact]. -/
private lemma lc_close {f f₁ f₂ : ℝ × ℝ → 𝕜} (h : MemH f f₁ f₂) {t : ℝ} (ht : 0 < t) :
    ∫ x, ‖f x - heatOp t f x‖ ^ 2 ≤ 4 * t * cKin f₁ f₂ := by
  obtain ⟨hf, hf1, hf2, φ, hφ, t0, t1, t2⟩ := h
  have hφ2 : ∀ n, MemLp (φ n) 2 := fun n =>
    (hφ n).1.continuous.memLp_of_hasCompactSupport (hφ n).2
  set K : ℝ≥0∞ := ENNReal.ofReal (4 * t) with hK
  have key : ∀ n, eLpNorm (f - heatOp t f) 2 volume ≤ 2 * eLpNorm (φ n - f) 2 volume +
      (K * ((eLpNorm f₁ 2 volume + eLpNorm (pd (1, 0) (φ n) - f₁) 2 volume) ^ 2 +
        (eLpNorm f₂ 2 volume + eLpNorm (pd (0, 1) (φ n) - f₂) 2 volume) ^ 2)) ^ (2 : ℝ)⁻¹ := by
    intro n
    have hd : ∀ (e : ℝ × ℝ) (g : ℝ × ℝ → 𝕜), eLpNorm (pd e (φ n)) 2 volume ≤
        eLpNorm g 2 volume + eLpNorm (pd e (φ n) - g) 2 volume := by
      intro e g
      conv_lhs => rw [← add_sub_cancel g (pd e (φ n))]
      exact eLpNorm_add_le one_le_two
    have hc : ∀ e, Continuous (pd e (φ n)) := fun e =>
      ((hφ n).1.continuous_fderiv (by simp)).clm_apply continuous_const
    have h2 : eLpNorm (φ n - heatOp t (φ n)) 2 volume ≤
        (K * ((eLpNorm f₁ 2 volume + eLpNorm (pd (1, 0) (φ n) - f₁) 2 volume) ^ 2 +
          (eLpNorm f₂ 2 volume + eLpNorm (pd (0, 1) (φ n) - f₂) 2 volume) ^ 2)) ^ (2 : ℝ)⁻¹ := by
      rw [ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two,
        lc_eLpNorm_sq ((hφ2 n).sub (lc_heatOp_memLp (hφ2 n) ht)).aestronglyMeasurable]
      refine (lc_close_test (hφ n) ht).trans (mul_le_mul_right ?_ _)
      have hm1 : Measurable fun x => ‖pd (1, 0) (φ n) x‖ₑ ^ 2 :=
        (hc (1, 0)).eNorm.measurable.pow_const 2
      rw [lintegral_add_left hm1,
        ← lc_eLpNorm_sq (hc (1, 0)).aestronglyMeasurable,
        ← lc_eLpNorm_sq (hc (0, 1)).aestronglyMeasurable]
      exact add_le_add (pow_le_pow_left' (hd _ _) 2) (pow_le_pow_left' (hd _ _) 2)
    have h3 : eLpNorm (heatOp t (φ n) - heatOp t f) 2 volume ≤ eLpNorm (φ n - f) 2 volume := by
      have e : heatOp t (φ n) - heatOp t f = heatOp t (φ n - f) :=
        funext fun x => (lc_heatOp_sub ht (hφ2 n) hf x).symm
      rw [e]
      exact lc_heatOp_eLpNorm_le ((hφ2 n).sub hf).aestronglyMeasurable ht
    have e : f - heatOp t f =
        (f - φ n) + (φ n - heatOp t (φ n)) + (heatOp t (φ n) - heatOp t f) := by abel
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans
      ((add_le_add (eLpNorm_add_le one_le_two) le_rfl).trans ?_)
    rw [eLpNorm_sub_comm f]
    refine (add_le_add (add_le_add le_rfl h2) h3).trans_eq ?_
    ring
  have lim : Tendsto (fun n => 2 * eLpNorm (φ n - f) 2 volume +
      (K * ((eLpNorm f₁ 2 volume + eLpNorm (pd (1, 0) (φ n) - f₁) 2 volume) ^ 2 +
        (eLpNorm f₂ 2 volume + eLpNorm (pd (0, 1) (φ n) - f₂) 2 volume) ^ 2)) ^ (2 : ℝ)⁻¹)
      atTop (𝓝 (2 * 0 + (K * ((eLpNorm f₁ 2 volume + 0) ^ 2 +
        (eLpNorm f₂ 2 volume + 0) ^ 2)) ^ (2 : ℝ)⁻¹)) :=
    (ENNReal.Tendsto.const_mul t0 (Or.inr (by norm_num))).add
      ((ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.Tendsto.const_mul
        ((ENNReal.Tendsto.pow (tendsto_const_nhds.add t1)).add
          (ENNReal.Tendsto.pow (tendsto_const_nhds.add t2)))
        (Or.inr ENNReal.ofReal_ne_top)))
  have fin := ge_of_tendsto' lim key
  have hsub := hf.sub (lc_heatOp_memLp hf ht)
  rw [mul_zero, zero_add, add_zero, add_zero, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two,
    lc_eLpNorm_sq hsub.aestronglyMeasurable, lc_lintegral_sq hsub,
    lc_eLpNorm_sq hf1.aestronglyMeasurable, lc_eLpNorm_sq hf2.aestronglyMeasurable,
    lc_lintegral_sq hf1, lc_lintegral_sq hf2,
    ← ENNReal.ofReal_add (integral_nonneg fun _ => by positivity)
      (integral_nonneg fun _ => by positivity),
    hK, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (add_nonneg
      (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)))] at fin
  have sq : ∀ u : ℝ × ℝ → 𝕜, MemLp u 2 → Integrable fun x => ‖u x‖ ^ 2 := fun u hu =>
    MemLp.integrable_norm_pow (p := 2) (by exact_mod_cast hu) two_ne_zero
  rw [cKin, integral_add (sq _ hf1) (sq _ hf2)]
  exact fin

/-! ### Local compactness, for Lemma 14 [pt:compact] -/

/-- The semigroup at a fixed time tends to zero at every point along a sequence that tends weakly
to zero. -/
private lemma lc_heatOp_tendsto {r : ℕ → ℝ × ℝ → 𝕜}
    (hw : ∀ g : ℝ × ℝ → 𝕜, MemLp g 2 → Tendsto (fun n => ∫ x, g x * r n x) atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) (x : ℝ × ℝ) : Tendsto (fun n => heatOp t (r n) x) atTop (𝓝 0) := by
  have hg : MemLp (fun y => ((heat t (x - y) : ℝ) : 𝕜)) 2 := (lc_heat_memLp ht x).ofReal
  refine (hw _ hg).congr fun n => ?_
  exact integral_congr_ae (Eventually.of_forall fun y => (RCLike.real_smul_eq_coe_mul _ _).symm)

/-- The semigroup maps `L²` to bounded functions. -/
private lemma lc_heatOp_sq_le {g : ℝ × ℝ → 𝕜} (hg : MemLp g 2) {t : ℝ} (ht : 0 < t)
    (x : ℝ × ℝ) : ‖heatOp t g x‖ ^ 2 ≤ (4 * Real.pi * t)⁻¹ * ∫ y, ‖g y‖ ^ 2 := by
  have h := hg.aestronglyMeasurable
  have e : ∫⁻ y, ‖g y‖ₑ ^ 2 = ∫⁻ y, ‖h.mk g y‖ₑ ^ 2 :=
    lintegral_congr_ae (h.ae_eq_mk.mono fun y hy => by simp only [hy])
  rw [← ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)),
    ← lc_enorm_sq, ENNReal.ofReal_mul (by positivity), ← lc_lintegral_sq hg, e,
    lc_heatOp_congr h.ae_eq_mk]
  refine (lc_enorm_heatOp_sq h.stronglyMeasurable_mk ht x).trans
    ((lintegral_mono' (lc_law_le ht) le_rfl).trans_eq ?_)
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_sub_left_eq_self (fun y => ‖h.mk g y‖ₑ ^ 2) x]

/-- The semigroup of a bounded sequence that tends weakly to zero tends to zero in `L²` of every
set of finite measure. -/
private lemma lc_smooth {r : ℕ → ℝ × ℝ → 𝕜} (hr : ∀ n, MemLp (r n) 2) {C : ℝ}
    (hC : ∀ n, cMass (r n) ≤ C)
    (hw : ∀ g : ℝ × ℝ → 𝕜, MemLp g 2 → Tendsto (fun n => ∫ x, g x * r n x) atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) {B : Set (ℝ × ℝ)} (hB : volume B ≠ ∞) :
    Tendsto (fun n => ∫ x in B, ‖heatOp t (r n) x‖ ^ 2) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hB
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict B)
    (F := fun n x => ‖heatOp t (r n) x‖ ^ 2) (f := fun _ => (0 : ℝ))
    (fun _ => (4 * Real.pi * t)⁻¹ * C)
    (fun n => ((lc_heatOp_meas (hr n).aestronglyMeasurable t).norm.pow 2).aestronglyMeasurable)
    (integrable_const _)
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (lc_heatOp_sq_le (hr n) ht x).trans
        (mul_le_mul_of_nonneg_left (hC n) (by positivity)))
    (Eventually.of_forall fun x => by
      simpa using (lc_heatOp_tendsto hw ht x).norm.pow 2)
  simpa using h

/-- The `L²` norm on a set is split into the error of the semigroup and the smoothed part. -/
private lemma lc_split {r r₁ r₂ : ℝ × ℝ → 𝕜} (h : MemH r r₁ r₂) {t : ℝ} (ht : 0 < t)
    (B : Set (ℝ × ℝ)) : ∫ x in B, ‖r x‖ ^ 2 ≤
      2 * (4 * t * cKin r₁ r₂) + 2 * ∫ x in B, ‖heatOp t r x‖ ^ 2 := by
  have hr := h.1
  have hP := lc_heatOp_memLp hr ht
  have sq : ∀ u : ℝ × ℝ → 𝕜, MemLp u 2 → Integrable fun x => ‖u x‖ ^ 2 := fun u hu =>
    MemLp.integrable_norm_pow (p := 2) (by exact_mod_cast hu) two_ne_zero
  have hd : Integrable fun x => ‖r x - heatOp t r x‖ ^ 2 := sq _ (hr.sub hP)
  have i1 : Integrable (fun x => 2 * ‖r x - heatOp t r x‖ ^ 2) (volume.restrict B) :=
    hd.restrict.const_mul 2
  have i2 : Integrable (fun x => 2 * ‖heatOp t r x‖ ^ 2) (volume.restrict B) :=
    (sq _ hP).restrict.const_mul 2
  calc ∫ x in B, ‖r x‖ ^ 2
      ≤ ∫ x in B, (2 * ‖r x - heatOp t r x‖ ^ 2 + 2 * ‖heatOp t r x‖ ^ 2) := by
        refine integral_mono (sq _ hr).restrict (i1.add i2) fun x => ?_
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (r x) (heatOp t r x)) 2
        nlinarith [sq_nonneg (‖r x - heatOp t r x‖ - ‖heatOp t r x‖)]
    _ = 2 * (∫ x in B, ‖r x - heatOp t r x‖ ^ 2) + 2 * ∫ x in B, ‖heatOp t r x‖ ^ 2 := by
        rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
    _ ≤ _ := by
        gcongr
        exact (setIntegral_le_integral hd (Eventually.of_forall fun x => by positivity)).trans
          (lc_close h ht)

end

section

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A bounded sequence in `H¹` that tends to zero weakly in `L²` tends to zero in `L²` of every
ball. -/
theorem local_compact {r r₁ r₂ : ℕ → ℝ × ℝ → 𝕜} (h : ∀ n, MemH (r n) (r₁ n) (r₂ n)) {C : ℝ}
    (hC : ∀ n, cMass (r n) + cKin (r₁ n) (r₂ n) ≤ C)
    (hw : ∀ g : ℝ × ℝ → 𝕜, MemLp g 2 → Tendsto (fun n => ∫ x, g x * r n x) atTop (𝓝 0)) (R : ℝ) :
    Tendsto (fun n => ∫ x in Metric.closedBall 0 R, ‖r n x‖ ^ 2) atTop (𝓝 0) := by
  have hm0 : ∀ n, 0 ≤ cMass (r n) := fun n => integral_nonneg fun _ => by positivity
  have hk0 : ∀ n, 0 ≤ cKin (r₁ n) (r₂ n) := fun n => integral_nonneg fun _ => by positivity
  have hmass : ∀ n, cMass (r n) ≤ C := fun n => by linarith [hC n, hk0 n]
  have hkin : ∀ n, cKin (r₁ n) (r₂ n) ≤ C := fun n => by linarith [hC n, hm0 n]
  have hC0 : 0 ≤ C := (hm0 0).trans (hmass 0)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (integral_nonneg fun _ => by positivity), fun a ha => ?_⟩
  set t : ℝ := a / (16 * (C + 1)) with htdef
  have ht : 0 < t := by positivity
  have h1 : 8 * t * C ≤ a / 2 := by
    have e : 8 * t * C = a / 2 * (C / (C + 1)) := by
      rw [htdef]
      field_simp
      ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have hs := lc_smooth (fun n => (h n).1) hmass hw ht (B := Metric.closedBall (0 : ℝ × ℝ) R)
    (isCompact_closedBall _ _).measure_lt_top.ne
  filter_upwards [hs.eventually_lt_const (show (0 : ℝ) < a / 4 by positivity)] with n hn
  have h2 := lc_split (h n) ht (Metric.closedBall 0 R)
  have h3 : 4 * t * cKin (r₁ n) (r₂ n) ≤ 4 * t * C :=
    mul_le_mul_of_nonneg_left (hkin n) (by positivity)
  linarith

end

end AndersonEdge
