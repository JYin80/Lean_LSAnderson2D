module

public import AndersonEdge.Form.Gauss
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Moments of centred functions of Gaussian variables

The inequality (75.3) [up:eq3] for functions of finitely many standard Gaussians with values in
`ℓ^r`, its scalar case, and Gaussian integration by parts for bounded functions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The Gaussian product law -/

/-- The law `stdGauss ι` is a probability measure, used for (75.3) [up:eq3]. -/
private lemma gaussMom_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- The law `stdGauss ι` is Gaussian, used for (75.3) [up:eq3]. -/
private lemma gaussMom_isGaussian : IsGaussian (stdGauss ι) := by
  have h : stdGauss ι =
      (stdGaussian (EuclideanSpace ℝ ι)).map (EuclideanSpace.equiv ι ℝ) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id.symm
  rw [h]
  infer_instance

/-- Every linear functional has mean zero under `stdGauss ι`, used for (75.3) [up:eq3]. -/
private lemma gaussMom_mean_zero (L : StrongDual ℝ (ι → ℝ)) : ∫ x, L x ∂stdGauss ι = 0 := by
  classical
  have hL : ∀ x : ι → ℝ, L x = ∑ i, x i * L (Pi.single i 1) := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hmp : ∀ i : ι, MeasurePreserving (Function.eval i) (stdGauss ι) (gaussianReal 0 1) :=
    fun i => measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
  have hint : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hi : ∀ i : ι, Integrable (fun x : ι → ℝ => x i) (stdGauss ι) := fun i =>
    (hmp i).integrable_comp_of_integrable hint
  have h0 : ∀ i : ι, ∫ x, x i ∂stdGauss ι = 0 := by
    intro i
    have h := integral_map (μ := stdGauss ι) (hmp i).measurable.aemeasurable
      (f := fun t : ℝ => t) measurable_id.aestronglyMeasurable
    rw [(hmp i).map_eq, integral_id_gaussianReal] at h
    exact h.symm
  rw [integral_congr_ae (ae_of_all _ hL),
    integral_finsetSum _ fun i _ => (hi i).mul_const _]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_mul_const, h0, zero_mul]

/-- The norm of `‖g‖^q` in `L^{p/q}` is the `q`-th power of the norm of `g` in `L^p`, used for
(75.3) [up:eq3]. -/
private lemma gaussMom_pow {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (g : α → E) (hg : AEStronglyMeasurable g μ) {p q : ℝ} (hp : 0 ≤ p)
    (hq : 0 < q) :
    eLpNorm (fun h => ‖g h‖ ^ q) (ENNReal.ofReal (p / q)) μ =
      eLpNorm g (ENNReal.ofReal p) μ ^ q := by
  rw [eLpNorm_norm_rpow g hg hq, ← ENNReal.ofReal_mul (div_nonneg hp hq.le),
    div_mul_cancel₀ p hq.ne']

/-! ### The scalar Gaussian moment -/

/-- The moment generating function of a real Gaussian linear form, used for (75.3) [up:eq3]. -/
private lemma gaussMom_mgf (b : ι → ℝ) (t : ℝ) :
    ∫ h, Real.exp (t * ∑ i, b i * h i) ∂stdGauss ι = Real.exp (t ^ 2 * (∑ i, b i ^ 2) / 2) := by
  have h1 : ∀ h : ι → ℝ,
      Real.exp (t * ∑ i, b i * h i) = ∏ i, Real.exp (t * b i * h i) := by
    intro h
    rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [mul_assoc]
  have h2 : ∀ i, ∫ x, Real.exp (t * b i * x) ∂gaussianReal 0 1 =
      Real.exp ((t * b i) ^ 2 / 2) := by
    intro i
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (t * b i)
    simpa [mgf] using h
  simp_rw [h1]
  unfold stdGauss
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => Real.exp (t * b i * x))]
  simp_rw [h2]
  rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_div]
  simp_rw [mul_pow]

/-- The pointwise bound `u^p ≤ (√p σ / e)^p (e^{√p s / σ} + e^{-√p s / σ})` with `u = |s|`, used
for (75.3) [up:eq3]. -/
private lemma gaussMom_pointwise (s : ℝ) {p σ : ℝ} (hp : 0 < p) (hσ : 0 < σ) :
    |s| ^ p ≤ (Real.sqrt p * σ) ^ p * Real.exp (-p) *
      (Real.exp (Real.sqrt p / σ * s) + Real.exp (-(Real.sqrt p / σ) * s)) := by
  set t := Real.sqrt p / σ with ht
  have htpos : 0 < t := div_pos (Real.sqrt_pos.2 hp) hσ
  have hpt : p / t = Real.sqrt p * σ := by
    have hsq : Real.sqrt p ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    rw [ht]
    field_simp
    rw [Real.sq_sqrt hp.le]
  set u := |s| * t / p with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 : u ≤ Real.exp (u - 1) := by
    have := Real.add_one_le_exp (u - 1)
    linarith
  have h2 : u ^ p ≤ Real.exp (t * |s|) * Real.exp (-p) := by
    refine (Real.rpow_le_rpow hu0 h1 hp.le).trans (le_of_eq ?_)
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    rw [hu]
    field_simp
    ring
  have h3 : |s| = p / t * u := by
    rw [hu]; field_simp
  have h4 : Real.exp (t * |s|) ≤ Real.exp (t * s) + Real.exp (-t * s) := by
    rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos (-t * s)]
    · rw [h, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t * s)]
  calc |s| ^ p = (p / t) ^ p * u ^ p := by
        conv_lhs => rw [h3]
        exact Real.mul_rpow (by positivity) hu0
    _ ≤ (p / t) ^ p * (Real.exp (t * |s|) * Real.exp (-p)) := by gcongr
    _ ≤ (p / t) ^ p * ((Real.exp (t * s) + Real.exp (-t * s)) * Real.exp (-p)) := by gcongr
    _ = _ := by rw [hpt]; ring

/-- The scalar Gaussian moment with real coefficients, used for (75.3) [up:eq3]. -/
private lemma gaussMom_real (b : ι → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (fun h : ι → ℝ => ∑ i, b i * h i) (ENNReal.ofReal p) (stdGauss ι) ≤
      ENNReal.ofReal (Real.sqrt p * Real.sqrt (∑ i, b i ^ 2)) := by
  have := gaussMom_prob (ι := ι)
  have hp0 : 0 < p := by linarith
  rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (b i)).eq_or_lt with hv | hv
  · have hb : ∀ i, b i = 0 := fun i => by
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (b i)).1 hv.symm i
        (Finset.mem_univ i)
      exact eq_zero_of_pow_eq_zero h
    have h0 : (fun h : ι → ℝ => ∑ i, b i * h i) = 0 := by
      funext h; simp [hb]
    rw [h0, eLpNorm_zero]
    exact zero_le
  set v := ∑ i, b i ^ 2 with hvdef
  set σ := Real.sqrt v with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 hv
  set t := Real.sqrt p / σ with ht
  set S : (ι → ℝ) → ℝ := fun h => ∑ i, b i * h i with hS
  have hSm : Measurable S := by fun_prop
  have htv : t ^ 2 * v / 2 = p / 2 := by
    rw [ht, div_pow, Real.sq_sqrt hp0.le, hσdef, Real.sq_sqrt hv.le]
    field_simp
  have hexp : ∀ c : ℝ, c ^ 2 = t ^ 2 →
      Integrable (fun h => Real.exp (c * S h)) (stdGauss ι) ∧
        ∫ h, Real.exp (c * S h) ∂stdGauss ι = Real.exp (p / 2) := by
    intro c hc
    have h : ∫ h, Real.exp (c * S h) ∂stdGauss ι = Real.exp (p / 2) := by
      rw [hS, gaussMom_mgf, hc, ← hvdef, htv]
    exact ⟨Integrable.of_integral_ne_zero (h ▸ (Real.exp_pos _).ne'), h⟩
  obtain ⟨hi1, he1⟩ := hexp t rfl
  obtain ⟨hi2, he2⟩ := hexp (-t) (neg_sq t)
  set C := (Real.sqrt p * σ) ^ p * Real.exp (-p) with hC
  have hC0 : 0 ≤ C := by positivity
  have hdom : Integrable (fun h => C * (Real.exp (t * S h) + Real.exp (-t * S h))) (stdGauss ι) :=
    (hi1.add hi2).const_mul C
  have hint : ∫⁻ h, ‖S h‖ₑ ^ p ∂stdGauss ι ≤ ENNReal.ofReal ((Real.sqrt p * σ) ^ p) := by
    calc ∫⁻ h, ‖S h‖ₑ ^ p ∂stdGauss ι
        ≤ ∫⁻ h, ENNReal.ofReal (C * (Real.exp (t * S h) + Real.exp (-t * S h))) ∂stdGauss ι := by
          refine lintegral_mono fun h => ?_
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
          exact ENNReal.ofReal_le_ofReal (gaussMom_pointwise (S h) hp0 hσ)
      _ = ENNReal.ofReal
            (∫ h, C * (Real.exp (t * S h) + Real.exp (-t * S h)) ∂stdGauss ι) :=
          (ofReal_integral_eq_lintegral_ofReal hdom (ae_of_all _ fun h => by positivity)).symm
      _ ≤ ENNReal.ofReal ((Real.sqrt p * σ) ^ p) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul, integral_add hi1 hi2, he1, he2, hC]
          have h2 : 2 ≤ Real.exp (p / 2) := by
            have h := Real.add_one_le_exp (p / 2)
            linarith
          have h3 : Real.exp (-p) * (Real.exp (p / 2) + Real.exp (p / 2)) ≤ 1 := by
            have h4 : Real.exp (-p) * Real.exp (p / 2) * Real.exp (p / 2) = 1 := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
              congr 1
              ring
            calc Real.exp (-p) * (Real.exp (p / 2) + Real.exp (p / 2))
                = Real.exp (-p) * Real.exp (p / 2) * 2 := by ring
              _ ≤ Real.exp (-p) * Real.exp (p / 2) * Real.exp (p / 2) := by gcongr
              _ = 1 := h4
          rw [mul_assoc]
          exact mul_le_of_le_one_right (by positivity) h3
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top hSm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  refine (ENNReal.rpow_le_rpow hint (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul
    (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- The scalar Gaussian moment `‖∑ a_i h_i‖_p ≤ √p (∑ |a_i|²)^{1/2}` with complex coefficients,
used in the proof of (75.3) [up:eq3]. -/
theorem gauss_moment_le (a : ι → ℂ) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (fun h : ι → ℝ => ∑ i, a i * (h i : ℂ)) (ENNReal.ofReal p) (stdGauss ι) ≤
      ENNReal.ofReal (Real.sqrt p * Real.sqrt (∑ i, ‖a i‖ ^ 2)) := by
  have hp0 : 0 < p := by linarith
  set f : (ι → ℝ) → ℂ := fun h => ∑ i, a i * (h i : ℂ) with hf
  set X : (ι → ℝ) → ℝ := fun h => ∑ i, (a i).re * h i with hX
  set Y : (ι → ℝ) → ℝ := fun h => ∑ i, (a i).im * h i with hY
  have hfm : Measurable f := by fun_prop
  have hXm : Measurable X := by fun_prop
  have hYm : Measurable Y := by fun_prop
  have hsq : ∀ h, ‖f h‖ ^ (2 : ℝ) = ‖X h‖ ^ (2 : ℝ) + ‖Y h‖ ^ (2 : ℝ) := by
    intro h
    have hre : (f h).re = X h := by simp [hf, hX, Complex.re_sum]
    have him : (f h).im = Y h := by simp [hf, hY, Complex.im_sum]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hreal : ∀ b : ι → ℝ,
      eLpNorm (fun h : ι → ℝ => ∑ i, b i * h i) (ENNReal.ofReal p) (stdGauss ι) ^ (2 : ℝ) ≤
        ENNReal.ofReal (p * ∑ i, b i ^ 2) := by
    intro b
    refine (ENNReal.rpow_le_rpow (gaussMom_real b hp) (by positivity)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), Real.rpow_two, mul_pow,
      Real.sq_sqrt hp0.le, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  have hmain : eLpNorm f (ENNReal.ofReal p) (stdGauss ι) ^ (2 : ℝ) ≤
      ENNReal.ofReal (p * ∑ i, ‖a i‖ ^ 2) := by
    rw [← gaussMom_pow _ f hfm.aestronglyMeasurable hp0.le two_pos]
    have hsum : (fun h => ‖f h‖ ^ (2 : ℝ)) =
        (fun h => ‖X h‖ ^ (2 : ℝ)) + (fun h => ‖Y h‖ ^ (2 : ℝ)) := by
      funext h
      exact hsq h
    rw [hsum]
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.2 (by linarith))).trans ?_
    rw [gaussMom_pow _ X hXm.aestronglyMeasurable hp0.le two_pos,
      gaussMom_pow _ Y hYm.aestronglyMeasurable hp0.le two_pos]
    refine (add_le_add (hreal fun i => (a i).re) (hreal fun i => (a i).im)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add,
      ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [← ENNReal.rpow_le_rpow_iff (z := 2) two_pos]
  refine hmain.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), Real.rpow_two, mul_pow,
    Real.sq_sqrt hp0.le, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

/-! ### The rotation -/

/-- The rotation of two independent copies in the proof of (75.3) [up:eq3] preserves their law, at
every angle. -/
theorem gauss_rotation (θ : ℝ) :
    MeasurePreserving (fun q : (ι → ℝ) × (ι → ℝ) =>
        (Real.cos θ • q.1 + Real.sin θ • q.2, -Real.sin θ • q.1 + Real.cos θ • q.2))
      ((stdGauss ι).prod (stdGauss ι)) ((stdGauss ι).prod (stdGauss ι)) := by
  have := gaussMom_prob (ι := ι)
  have := gaussMom_isGaussian (ι := ι)
  refine ⟨by fun_prop, ?_⟩
  have h := IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero
    (μ := stdGauss ι) gaussMom_mean_zero θ
  have he : (fun q : (ι → ℝ) × (ι → ℝ) =>
      (Real.cos θ • q.1 + Real.sin θ • q.2, -Real.sin θ • q.1 + Real.cos θ • q.2)) =
      ⇑(ContinuousLinearMap.rotation (E := ι → ℝ) θ) := by
    funext q
    rw [ContinuousLinearMap.rotation_apply]
  rw [he]
  exact h

/-! ### The centred bound -/

/-- Jensen's inequality `(∫ u)^p ≤ μ(univ)^{p-1} ∫ u^p`, used for (75.3) [up:eq3]. -/
private lemma gaussMom_jensen {α : Type*} [MeasurableSpace α] (μ : Measure α) {u : α → ℝ≥0∞}
    (hu : AEMeasurable u μ) {p : ℝ} (hp : 1 < p) :
    (∫⁻ x, u x ∂μ) ^ p ≤ μ Set.univ ^ (p - 1) * ∫⁻ x, u x ^ p ∂μ := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hu (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one] at h
  have hp0 : 0 < p := by linarith
  refine (ENNReal.rpow_le_rpow h hp0.le).trans (le_of_eq ?_)
  have h1 : 1 / p * p = 1 := one_div_mul_cancel hp0.ne'
  have h2 : 1 / p.conjExponent * p = p - 1 := by
    have hp1 : p - 1 ≠ 0 := by linarith
    rw [Real.conjExponent]
    field_simp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, h1, h2,
    ENNReal.rpow_one, mul_comm]

/-- The moment of a vector with Gaussian linear components in `ℓ^r`, the conditional step in the
proof of (75.3) [up:eq3]. -/
private lemma gaussMom_lr (a : κ → ι → ℂ) {r p : ℝ} (hr : 2 ≤ r) (hrp : r ≤ p)
    [Fact (1 ≤ ENNReal.ofReal r)] :
    eLpNorm (fun h : ι → ℝ =>
        WithLp.toLp (ENNReal.ofReal r) (fun k => ∑ i, a k i * (h i : ℂ)))
        (ENNReal.ofReal p) (stdGauss ι) ≤
      ENNReal.ofReal (Real.sqrt p *
        (∑ k, Real.sqrt (∑ i, ‖a k i‖ ^ 2) ^ r) ^ (1 / r)) := by
  have hr0 : 0 < r := by linarith
  have hp0 : 0 < p := by linarith
  set v : (ι → ℝ) → PiLp (ENNReal.ofReal r) (fun _ : κ => ℂ) := fun h =>
    WithLp.toLp (ENNReal.ofReal r) (fun k => ∑ i, a k i * (h i : ℂ)) with hv
  set w : κ → (ι → ℝ) → ℂ := fun k h => ∑ i, a k i * (h i : ℂ) with hw
  have hwm : ∀ k, Measurable (w k) := fun k => by fun_prop
  have hvm : AEStronglyMeasurable v (stdGauss ι) := by
    have hc : Continuous v := by
      refine (PiLp.continuous_toLp (ENNReal.ofReal r) (fun _ : κ => ℂ)).comp ?_
      fun_prop
    exact hc.aestronglyMeasurable
  have hrt : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr0.le
  have hnorm : ∀ h, ‖v h‖ ^ r = ∑ k, ‖w k h‖ ^ r := by
    intro h
    rw [PiLp.norm_eq_sum (by rw [hrt]; exact hr0), hrt, one_div,
      Real.rpow_inv_rpow (Finset.sum_nonneg fun k _ => by positivity) hr0.ne']
  set σ : κ → ℝ := fun k => Real.sqrt (∑ i, ‖a k i‖ ^ 2) with hσ
  have hsum0 : 0 ≤ ∑ k, σ k ^ r := Finset.sum_nonneg fun k _ => by positivity
  rw [← ENNReal.rpow_le_rpow_iff (z := r) hr0, ← gaussMom_pow _ v hvm hp0.le hr0]
  have hs : (fun h => ‖v h‖ ^ r) = ∑ k, fun h => ‖w k h‖ ^ r := by
    funext h
    rw [Finset.sum_apply]
    exact hnorm h
  rw [hs]
  refine (eLpNorm_sum_le (ENNReal.one_le_ofReal.2 ((one_le_div hr0).2 hrp))).trans ?_
  have hk : ∀ k, eLpNorm (fun h => ‖w k h‖ ^ r) (ENNReal.ofReal (p / r)) (stdGauss ι) ≤
      ENNReal.ofReal (Real.sqrt p ^ r * σ k ^ r) := by
    intro k
    rw [gaussMom_pow _ (w k) (hwm k).aestronglyMeasurable hp0.le hr0]
    refine (ENNReal.rpow_le_rpow (gauss_moment_le (a k) (hr.trans hrp)) hr0.le).trans
      (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le,
      Real.mul_rpow (by positivity) (by positivity)]
  refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity), ← Finset.mul_sum,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le,
    Real.mul_rpow (by positivity) (by positivity), one_div,
    Real.rpow_inv_rpow hsum0 hr0.ne']

/-- Interpolation along the quarter circle between two independent copies, the first step of the
proof of (75.3) [up:eq3]. -/
private lemma gaussMom_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : (ι → ℝ) → E} (hG : ContDiff ℝ 1 G) {p : ℝ} (hp : 1 < p) :
    ∫⁻ q, ‖G q.1 - G q.2‖ₑ ^ p ∂(stdGauss ι).prod (stdGauss ι) ≤
      ENNReal.ofReal ((Real.pi / 2) ^ p) *
        ∫⁻ q, ‖fderiv ℝ G q.1 q.2‖ₑ ^ p ∂(stdGauss ι).prod (stdGauss ι) := by
  have := gaussMom_prob (ι := ι)
  have hp0 : 0 < p := by linarith
  have hpi : 0 < Real.pi / 2 := by positivity
  set γ := stdGauss ι with hγ
  set T : ℝ → (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) := fun θ q =>
    (Real.cos θ • q.2 + Real.sin θ • q.1, -Real.sin θ • q.2 + Real.cos θ • q.1) with hT
  set D : ℝ → (ι → ℝ) × (ι → ℝ) → E := fun θ q => fderiv ℝ G (T θ q).1 (T θ q).2 with hD
  have hdG : Continuous fun x : (ι → ℝ) × (ι → ℝ) => fderiv ℝ G x.1 x.2 :=
    ((hG.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
  have hTc : Continuous fun z : ℝ × ((ι → ℝ) × (ι → ℝ)) => T z.1 z.2 := by
    simp only [hT]
    fun_prop
  have hDc : Continuous fun z : ℝ × ((ι → ℝ) × (ι → ℝ)) => D z.1 z.2 := hdG.comp hTc
  have hrot : ∀ θ, MeasurePreserving (T θ) (γ.prod γ) (γ.prod γ) := fun θ =>
    (gauss_rotation θ).comp (Measure.measurePreserving_swap (μ := γ) (ν := γ))
  set ν : Measure ℝ := volume.restrict (Set.Ioc 0 (Real.pi / 2)) with hν
  have hνu : ν Set.univ = ENNReal.ofReal (Real.pi / 2) := by
    rw [hν, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  have hftc : ∀ q : (ι → ℝ) × (ι → ℝ), G q.1 - G q.2 = ∫ θ, D θ q ∂ν := by
    intro q
    have hder : ∀ θ : ℝ,
        HasDerivAt (fun θ : ℝ => G (T θ q).1) (D θ q) θ := by
      intro θ
      have h1 : HasDerivAt (fun θ : ℝ => (T θ q).1) (T θ q).2 θ :=
        ((Real.hasDerivAt_cos θ).smul_const q.2).add ((Real.hasDerivAt_sin θ).smul_const q.1)
      exact ((hG.differentiable one_ne_zero) (T θ q).1).hasFDerivAt.comp_hasDerivAt θ h1
    have hc : Continuous fun θ => D θ q := hDc.comp (continuous_id.prodMk continuous_const)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi / 2)
      (fun θ _ => hder θ) (hc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le hpi.le] at h
    rw [hν, h]
    simp [hT]
  have hDm : Measurable fun z : ℝ × ((ι → ℝ) × (ι → ℝ)) => ‖D z.1 z.2‖ₑ ^ p :=
    (ENNReal.continuous_rpow_const.comp (continuous_eNorm.comp hDc)).measurable
  have hpt : ∀ q : (ι → ℝ) × (ι → ℝ), ‖G q.1 - G q.2‖ₑ ^ p ≤
      ENNReal.ofReal (Real.pi / 2) ^ (p - 1) * ∫⁻ θ, ‖D θ q‖ₑ ^ p ∂ν := by
    intro q
    have hc : Continuous fun θ => D θ q := hDc.comp (continuous_id.prodMk continuous_const)
    rw [hftc q, ← hνu]
    refine (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) hp0.le).trans ?_
    exact gaussMom_jensen ν (continuous_eNorm.comp hc).aemeasurable hp
  have hθ : ∀ θ, ∫⁻ q, ‖D θ q‖ₑ ^ p ∂γ.prod γ =
      ∫⁻ q, ‖fderiv ℝ G q.1 q.2‖ₑ ^ p ∂γ.prod γ := by
    intro θ
    have hm : Measurable fun x : (ι → ℝ) × (ι → ℝ) => ‖fderiv ℝ G x.1 x.2‖ₑ ^ p :=
      (ENNReal.continuous_rpow_const.comp (continuous_eNorm.comp hdG)).measurable
    exact (hrot θ).lintegral_comp hm
  calc ∫⁻ q, ‖G q.1 - G q.2‖ₑ ^ p ∂γ.prod γ
      ≤ ∫⁻ q, ENNReal.ofReal (Real.pi / 2) ^ (p - 1) * ∫⁻ θ, ‖D θ q‖ₑ ^ p ∂ν ∂γ.prod γ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (Real.pi / 2) ^ (p - 1) *
          ∫⁻ q, ∫⁻ θ, ‖D θ q‖ₑ ^ p ∂ν ∂γ.prod γ :=
        lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
    _ = ENNReal.ofReal (Real.pi / 2) ^ (p - 1) *
          ∫⁻ θ, ∫⁻ q, ‖D θ q‖ₑ ^ p ∂γ.prod γ ∂ν := by
        rw [lintegral_lintegral_swap]
        exact (hDm.comp measurable_swap).aemeasurable
    _ = ENNReal.ofReal ((Real.pi / 2) ^ p) *
          ∫⁻ q, ‖fderiv ℝ G q.1 q.2‖ₑ ^ p ∂γ.prod γ := by
        simp_rw [hθ]
        rw [lintegral_const, hνu, mul_comm (∫⁻ q, _ ∂_), ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_rpow_of_pos hpi]
        conv_lhs => arg 2; rw [← ENNReal.rpow_one (ENNReal.ofReal (Real.pi / 2))]
        rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hpi).ne' ENNReal.ofReal_ne_top,
          sub_add_cancel]

/-- (75.3) [up:eq3] with the constant `π/2`. No integrability is assumed: the right side may be
infinite. -/
theorem gauss_centered_le [DecidableEq ι] {F : (ι → ℝ) → κ → ℂ} (hF : ContDiff ℝ 1 F) {r p : ℝ}
    (hr : 2 ≤ r) (hrp : r ≤ p) :
    eLpNorm (fun g => (∑ k, ‖F g k - ∫ h, F h k ∂stdGauss ι‖ ^ r) ^ (1 / r))
        (ENNReal.ofReal p) (stdGauss ι) ≤
      ENNReal.ofReal (Real.pi / 2 * Real.sqrt p) *
        eLpNorm (fun g => (∑ k, Real.sqrt (∑ i, ‖fderiv ℝ F g (Pi.single i 1) k‖ ^ 2) ^ r) ^
          (1 / r)) (ENNReal.ofReal p) (stdGauss ι) := by
  have := gaussMom_prob (ι := ι)
  have hr0 : 0 < r := by linarith
  have hp : 2 ≤ p := hr.trans hrp
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 (by linarith)⟩
  have hrt : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr0.le
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  set γ := stdGauss ι with hγ
  set e : (κ → ℂ) ≃L[ℝ] PiLp (ENNReal.ofReal r) (fun _ : κ => ℂ) :=
    (PiLp.continuousLinearEquiv (ENNReal.ofReal r) ℝ (fun _ : κ => ℂ)).symm with he
  set G : (ι → ℝ) → PiLp (ENNReal.ofReal r) (fun _ : κ => ℂ) := fun g => e (F g) with hG
  have hGc : ContDiff ℝ 1 G := e.toContinuousLinearMap.contDiff.comp hF
  have hnorm : ∀ x : PiLp (ENNReal.ofReal r) (fun _ : κ => ℂ),
      ‖x‖ = (∑ k, ‖x k‖ ^ r) ^ (1 / r) := by
    intro x
    rw [PiLp.norm_eq_sum (by rw [hrt]; exact hr0), hrt]
  set Φ : (ι → ℝ) → ℝ := fun g =>
    (∑ k, Real.sqrt (∑ i, ‖fderiv ℝ F g (Pi.single i 1) k‖ ^ 2) ^ r) ^ (1 / r) with hΦ
  have hΦ0 : ∀ g, 0 ≤ Φ g := fun g =>
    Real.rpow_nonneg (Finset.sum_nonneg fun k _ => by positivity) _
  have hΦc : Continuous Φ := by
    have hd : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
    refine (Real.continuous_rpow_const (by positivity)).comp ?_
    refine continuous_finsetSum _ fun k _ => (Real.continuous_rpow_const hr0.le).comp ?_
    refine (continuous_finsetSum _ fun i _ => ?_).sqrt
    exact (((continuous_apply k).comp (hd.clm_apply continuous_const)).norm).pow 2
  rcases eq_or_ne (eLpNorm Φ (ENNReal.ofReal p) γ) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  -- the derivative of `G`, component by component
  have hDG : ∀ x y : ι → ℝ, fderiv ℝ G x y =
      WithLp.toLp (ENNReal.ofReal r)
        (fun k => ∑ i, fderiv ℝ F x (Pi.single i 1) k * (y i : ℂ)) := by
    intro x y
    have h1 : fderiv ℝ G x = e.toContinuousLinearMap.comp (fderiv ℝ F x) :=
      (e.toContinuousLinearMap.hasFDerivAt.comp x
        ((hF.differentiable one_ne_zero) x).hasFDerivAt).fderiv
    have h2 : fderiv ℝ F x y = ∑ i, y i • fderiv ℝ F x (Pi.single i 1) := by
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h1]
    change e (fderiv ℝ F x y) = _
    rw [h2]
    change WithLp.toLp (ENNReal.ofReal r) (∑ i, y i • fderiv ℝ F x (Pi.single i 1)) = _
    congr 1
    funext k
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, Complex.real_smul, mul_comm]
  have hlin : ∀ (μ : Measure (ι → ℝ)) (g : (ι → ℝ) → ℝ), Measurable g → (∀ x, 0 ≤ g x) →
      eLpNorm g (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ENNReal.ofReal (g x) ^ p ∂μ := by
    intro μ g hg h0
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable, hpt, one_div, ENNReal.rpow_inv_rpow hp0.ne']
    exact lintegral_congr fun x => by rw [Real.eNorm_of_nonneg (h0 x)]
  have hcond : ∀ x, ∫⁻ y, ‖fderiv ℝ G x y‖ₑ ^ p ∂γ ≤
      ENNReal.ofReal (Real.sqrt p) ^ p * ENNReal.ofReal (Φ x) ^ p := by
    intro x
    have h := gaussMom_lr (fun k i => fderiv ℝ F x (Pi.single i 1) k) hr hrp
    rw [← funext (hDG x)] at h
    have hm : AEStronglyMeasurable (fun y => fderiv ℝ G x y) γ :=
      (fderiv ℝ G x).continuous.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hm, hpt, one_div,
      ENNReal.rpow_inv_le_iff hp0, ENNReal.ofReal_mul (Real.sqrt_nonneg p),
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at h
    exact h
  set C : ℝ≥0∞ := ENNReal.ofReal (Real.pi / 2 * Real.sqrt p) with hC
  set I : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (Φ x) ^ p ∂γ with hI
  have hIfin : I ≠ ⊤ := by
    rw [hI, ← hlin γ Φ hΦc.measurable hΦ0]
    exact ENNReal.rpow_ne_top_of_nonneg hp0.le hfin
  have htwo : ∫⁻ q, ‖G q.1 - G q.2‖ₑ ^ p ∂γ.prod γ ≤ C ^ p * I := by
    have hdG : Continuous fun q : (ι → ℝ) × (ι → ℝ) => fderiv ℝ G q.1 q.2 :=
      ((hGc.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
    have hm : Measurable fun q : (ι → ℝ) × (ι → ℝ) => ‖fderiv ℝ G q.1 q.2‖ₑ ^ p :=
      (ENNReal.continuous_rpow_const.comp (continuous_eNorm.comp hdG)).measurable
    refine (gaussMom_path hGc hp1).trans ?_
    rw [lintegral_prod _ hm.aemeasurable]
    have hconst : ENNReal.ofReal (Real.sqrt p) ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
    refine (mul_le_mul_right (lintegral_mono hcond) _).trans (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ hconst, ← mul_assoc, hC,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2) hp0.le]
  have hGm : Measurable fun q : (ι → ℝ) × (ι → ℝ) => ‖G q.1 - G q.2‖ₑ ^ p :=
    (ENNReal.continuous_rpow_const.comp (continuous_eNorm.comp
      ((hGc.continuous.comp continuous_fst).sub
        (hGc.continuous.comp continuous_snd)))).measurable
  have hGint : Integrable G γ := by
    have hne : ∫⁻ y, ∫⁻ x, ‖G x - G y‖ₑ ^ p ∂γ ∂γ ≠ ⊤ := by
      rw [← lintegral_prod_symm _ hGm.aemeasurable]
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top) hIfin) htwo
    have hmeas : Measurable fun y => ∫⁻ x, ‖G x - G y‖ₑ ^ p ∂γ :=
      hGm.lintegral_prod_left'
    obtain ⟨y, hy⟩ := (ae_lt_top hmeas hne).exists
    have hsm : AEStronglyMeasurable (fun x => G x - G y) γ :=
      (hGc.continuous.sub continuous_const).aestronglyMeasurable
    have hsub : MemLp (fun x => G x - G y) (ENNReal.ofReal p) γ := by
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hsm, hpt]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hy.ne
    have hadd := hsub.add (memLp_const (G y))
    have hGeq : ((fun x => G x - G y) + fun _ => G y) = G := by
      funext x
      simp
    rw [hGeq] at hadd
    exact hadd.integrable (ENNReal.one_le_ofReal.2 hp1.le)
  set m : PiLp (ENNReal.ofReal r) (fun _ : κ => ℂ) := ∫ h, G h ∂γ with hm
  have hmk : ∀ k, m k = ∫ h, F h k ∂γ := fun k =>
    ((PiLp.proj (𝕜 := ℝ) (ENNReal.ofReal r) (fun _ : κ => ℂ) k).integral_comp_comm hGint).symm
  have hlhs : (fun g => (∑ k, ‖F g k - ∫ h, F h k ∂γ‖ ^ r) ^ (1 / r)) = fun g => ‖G g - m‖ := by
    funext g
    rw [hnorm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hmk]
    rfl
  have hjen : ∀ x, ‖G x - m‖ₑ ^ p ≤ ∫⁻ y, ‖G x - G y‖ₑ ^ p ∂γ := by
    intro x
    have h1 : G x - m = ∫ y, (G x - G y) ∂γ := by
      rw [integral_sub (integrable_const _) hGint, integral_const, probReal_univ, one_smul]
    rw [h1]
    refine (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) hp0.le).trans ?_
    refine (gaussMom_jensen γ ?_ hp1).trans (le_of_eq ?_)
    · exact (continuous_eNorm.comp (continuous_const.sub hGc.continuous)).aemeasurable
    · rw [measure_univ, ENNReal.one_rpow, one_mul]
  have hmain : ∫⁻ x, ‖G x - m‖ₑ ^ p ∂γ ≤ C ^ p * I := by
    refine (lintegral_mono hjen).trans ?_
    rw [← lintegral_prod _ hGm.aemeasurable]
    exact htwo
  have hcm : AEStronglyMeasurable (fun g => G g - m) γ :=
    (hGc.continuous.sub continuous_const).aestronglyMeasurable
  rw [hlhs, eLpNorm_norm _ hcm, ← ENNReal.rpow_le_rpow_iff (z := p) hp0,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hlin γ Φ hΦc.measurable hΦ0, ← hI,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hcm, hpt, one_div,
    ENNReal.rpow_inv_rpow hp0.ne']
  exact hmain

/-- The scalar case of (75.3) [up:eq3]. -/
theorem gauss_centered_scalar [DecidableEq ι] {F : (ι → ℝ) → ℂ} (hF : ContDiff ℝ 1 F) {p : ℝ}
    (hp : 2 ≤ p) :
    eLpNorm (fun g => F g - ∫ h, F h ∂stdGauss ι) (ENNReal.ofReal p) (stdGauss ι) ≤
      ENNReal.ofReal (Real.pi / 2 * Real.sqrt p) *
        eLpNorm (fun g => Real.sqrt (∑ i, ‖fderiv ℝ F g (Pi.single i 1)‖ ^ 2))
          (ENNReal.ofReal p) (stdGauss ι) := by
  have h := gauss_centered_le (κ := Unit) (F := fun g _ => F g) (contDiff_pi.2 fun _ => hF)
    (r := 2) (p := p) le_rfl hp
  have hsq : ∀ x : ℝ, 0 ≤ x → (∑ _k : Unit, x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = x := by
    intro x hx
    rw [Fintype.sum_unique, one_div, Real.rpow_rpow_inv hx two_ne_zero]
  have hd : ∀ g : ι → ℝ, fderiv ℝ (fun g (_ : Unit) => F g) g =
      ContinuousLinearMap.pi fun _ : Unit => fderiv ℝ F g := fun g =>
    fderiv_pi fun _ => (hF.differentiable one_ne_zero) g
  have h1 : (fun g => (∑ _k : Unit, ‖F g - ∫ h, F h ∂stdGauss ι‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) =
      fun g => ‖F g - ∫ h, F h ∂stdGauss ι‖ :=
    funext fun g => hsq _ (norm_nonneg _)
  have h2 : (fun g => (∑ _k : Unit, Real.sqrt (∑ i, ‖fderiv ℝ (fun g (_ : Unit) => F g) g
        (Pi.single i 1) _k‖ ^ 2) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) =
      fun g => Real.sqrt (∑ i, ‖fderiv ℝ F g (Pi.single i 1)‖ ^ 2) := by
    funext g
    rw [hd]
    exact hsq _ (Real.sqrt_nonneg _)
  rw [h1, h2, eLpNorm_norm (fun g => F g - ∫ h, F h ∂stdGauss ι)
    (hF.continuous.sub continuous_const).aestronglyMeasurable] at h
  exact h

/-! ### Integration by parts -/

/-- Replacing one coordinate by an independent standard Gaussian preserves the law, used for the
integration by parts before (75.4) [up:eq4]. -/
private lemma gaussMom_update [DecidableEq ι] (i : ι) :
    MeasurePreserving (fun q : (ι → ℝ) × ℝ => Function.update q.1 i q.2)
      ((stdGauss ι).prod (gaussianReal 0 1)) (stdGauss ι) := by
  have hm : Measurable fun q : (ι → ℝ) × ℝ => Function.update q.1 i q.2 := by
    refine Measurable.of_eval fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simpa using measurable_snd
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm, ?_⟩
  unfold stdGauss
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hpre : (fun q : (ι → ℝ) × ℝ => Function.update q.1 i q.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Function.update s i Set.univ) ×ˢ s i := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h, hi⟩ j
      rcases eq_or_ne j i with rfl | hj
      · simpa using hi
      · simpa [Function.update_of_ne hj] using h j
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi]
  have hrest : ∏ j, gaussianReal 0 1 (Function.update s i Set.univ j) =
      ∏ j ∈ Finset.univ.erase i, gaussianReal 0 1 (s j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      measure_univ, one_mul]
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, mul_comm]
  exact Finset.mul_prod_erase Finset.univ (fun j => gaussianReal 0 1 (s j)) (Finset.mem_univ i)

/-- Integration by parts in one standard Gaussian variable, used before (75.4) [up:eq4]. -/
private lemma gaussMom_stein {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    {K : ℝ} (hK : ∀ t, ‖f t‖ ≤ K) (hK' : ∀ t, ‖f' t‖ ≤ K) :
    ∫ t, (t : ℂ) * f t ∂gaussianReal 0 1 = ∫ t, f' t ∂gaussianReal 0 1 := by
  set φ : ℝ → ℝ := gaussianPDFReal 0 1 with hφ
  have hφe : ∀ t, φ t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * t ^ 2) := by
    intro t
    simp only [hφ, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  have hφd : ∀ t, HasDerivAt φ (-t * φ t) t := by
    intro t
    have h := (((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ))).exp).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹
    rw [show φ = fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * t ^ 2) from
      funext hφe]
    refine h.congr_deriv ?_
    push_cast
    ring
  have hφi : Integrable φ := integrable_gaussianPDFReal 0 1
  have htφ : Integrable fun t => t * φ t := by
    have h := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹
    refine h.congr (ae_of_all _ fun t => ?_)
    simp only [hφe]
    ring
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφd t).continuousAt
  have h1 : Integrable fun t => φ t • f' t :=
    hφi.smul_bdd K hf'.aestronglyMeasurable (ae_of_all _ hK')
  have h2 : Integrable fun t => (t * φ t) • f t :=
    htφ.smul_bdd K hfc.aestronglyMeasurable (ae_of_all _ hK)
  have h3 : Integrable fun t => φ t • f t :=
    hφi.smul_bdd K hfc.aestronglyMeasurable (ae_of_all _ hK)
  have hu : ∀ t, HasDerivAt (fun t => φ t • f t) (φ t • f' t - (t * φ t) • f t) t := by
    intro t
    refine ((hφd t).smul (hf t)).congr_deriv ?_
    rw [neg_mul, neg_smul, sub_eq_add_neg]
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hu (h1.sub h2) h3
  rw [integral_sub h1 h2, sub_eq_zero] at h0
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero, ← hφ, h0]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

/-- Gaussian integration by parts `E[V_i F] = E[∂_i F]` for a bounded function with a bounded
derivative, before (75.4) [up:eq4]. -/
theorem gauss_ibp [DecidableEq ι] {F : (ι → ℝ) → ℂ} (hF : ContDiff ℝ 1 F) {K : ℝ}
    (hK : ∀ g, ‖F g‖ ≤ K) (hK' : ∀ g, ‖fderiv ℝ F g‖ ≤ K) (i : ι) :
    ∫ g, (g i : ℂ) * F g ∂stdGauss ι = ∫ g, fderiv ℝ F g (Pi.single i 1) ∂stdGauss ι := by
  have := gaussMom_prob (ι := ι)
  have hmp := gaussMom_update i
  set γ := stdGauss ι with hγ
  set D : (ι → ℝ) → ℂ := fun g => fderiv ℝ F g (Pi.single i 1) with hD
  have hDc : Continuous D :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDK : ∀ g, ‖D g‖ ≤ K := by
    intro g
    refine ((fderiv ℝ F g).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one]
    exact hK' g
  have hUc : Continuous fun q : (ι → ℝ) × ℝ => Function.update q.1 i q.2 := by
    exact continuous_fst.update i continuous_snd
  have htr : ∀ h : (ι → ℝ) → ℂ, Continuous h →
      ∫ g, h g ∂γ = ∫ q, h (Function.update q.1 i q.2) ∂γ.prod (gaussianReal 0 1) := by
    intro h hh
    have h' := integral_map (μ := γ.prod (gaussianReal 0 1)) hmp.measurable.aemeasurable
      (f := h) hh.aestronglyMeasurable
    rwa [hmp.map_eq] at h'
  have hint : Integrable (fun t : ℝ => ‖t‖) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
  have hgc : Continuous fun g : ι → ℝ => (g i : ℂ) * F g :=
    (Complex.continuous_ofReal.comp (continuous_apply i)).mul hF.continuous
  have h1 : Integrable (fun q : (ι → ℝ) × ℝ => (q.2 : ℂ) * F (Function.update q.1 i q.2))
      (γ.prod (gaussianReal 0 1)) := by
    have hb : Integrable (fun q : (ι → ℝ) × ℝ => K * ‖q.2‖) (γ.prod (gaussianReal 0 1)) :=
      (hint.comp_snd γ).const_mul K
    refine hb.mono' ?_ (ae_of_all _ fun q => ?_)
    · exact ((Complex.continuous_ofReal.comp continuous_snd).mul
        (hF.continuous.comp hUc)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, mul_comm K]
      exact mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)
  have h2 : Integrable (fun q : (ι → ℝ) × ℝ => D (Function.update q.1 i q.2))
      (γ.prod (gaussianReal 0 1)) :=
    Integrable.of_bound (hDc.comp hUc).aestronglyMeasurable K (ae_of_all _ fun q => hDK _)
  have hstein : ∀ x : ι → ℝ,
      ∫ t, (t : ℂ) * F (Function.update x i t) ∂gaussianReal 0 1 =
        ∫ t, D (Function.update x i t) ∂gaussianReal 0 1 := by
    intro x
    have hUx : Continuous fun t : ℝ => Function.update x i t :=
      hUc.comp (continuous_const.prodMk continuous_id)
    refine gaussMom_stein (f := fun t => F (Function.update x i t)) (K := K) (fun t => ?_)
      (hDc.comp hUx) (fun t => hK _) (fun t => hDK _)
    exact ((hF.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_update x i t)
  calc ∫ g, (g i : ℂ) * F g ∂γ
      = ∫ q, (q.2 : ℂ) * F (Function.update q.1 i q.2) ∂γ.prod (gaussianReal 0 1) := by
        rw [htr _ hgc]
        simp only [Function.update_self]
    _ = ∫ x, ∫ t, (t : ℂ) * F (Function.update x i t) ∂gaussianReal 0 1 ∂γ :=
        integral_prod _ h1
    _ = ∫ x, ∫ t, D (Function.update x i t) ∂gaussianReal 0 1 ∂γ :=
        integral_congr_ae (ae_of_all _ hstein)
    _ = ∫ q, D (Function.update q.1 i q.2) ∂γ.prod (gaussianReal 0 1) :=
        (integral_prod _ h2).symm
    _ = ∫ g, D g ∂γ := (htr D hDc).symm

end AndersonEdge
