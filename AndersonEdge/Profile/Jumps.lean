module

public import AndersonEdge.MainDefs
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Pareto

/-!
# Truncated jumps

The law of the Poisson jumps larger than `ε` of intensity `a x⁻² dx`, compensated through one, with
the drift of §9.3 [ss:density:3], and the exponent `a t log t`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- The drift integral `∫₀^∞ (e^{-x} - 1 + x 1_{x ≤ 1}) x⁻² dx` of §9.3 [ss:density:3]. -/
def jumpDrift : ℝ := ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) - 1 + if x ≤ 1 then x else 0) / x ^ 2

/-- The sum of a Poisson number of mean `r` of independent variables with the tail `ε / x` for
`x ≥ ε`, §9.3 [ss:density:3]. -/
def jumpSum (r : ℝ≥0) (ε : ℝ) : Measure ℝ :=
  ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => paretoMeasure ε 1)).map fun p =>
    ∑ i ∈ Finset.range p.1, p.2 i

/-- The law of the jumps larger than `ε`, compensated through one, with the drift of
§9.3 [ss:density:3]. -/
def jumpApprox (ε : ℝ) : Measure ℝ :=
  (jumpSum (1 / (4 * Real.pi * ε)).toNNReal ε).map fun z =>
    z + 1 / (4 * Real.pi) * (jumpDrift + Real.log ε)

/-- The sum of the first `n` terms is measurable jointly in `n` and the terms. -/
private lemma jumps_measurable_sum :
    Measurable fun p : ℕ × (ℕ → ℝ) => ∑ i ∈ Finset.range p.1, p.2 i := by
  refine measurable_from_prod_countable_right fun n => ?_
  simp only
  exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i

/-- The Poisson sum is a probability measure for `ε > 0`. -/
private lemma jumps_prob_sum {ε : ℝ} (hε : 0 < ε) (r : ℝ≥0) :
    IsProbabilityMeasure (jumpSum r ε) := by
  have : IsProbabilityMeasure (paretoMeasure ε 1) := isProbabilityMeasure_paretoMeasure hε one_pos
  exact (Measure.isProbabilityMeasure_map_iff jumps_measurable_sum.aemeasurable).2 inferInstance

/-- Integrals against the Pareto measure of shape one. -/
private lemma jumps_pareto_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε : ℝ}
    (hε : 0 < ε) (g : ℝ → E) :
    ∫ x, g x ∂paretoMeasure ε 1 = ∫ x in Set.Ioi ε, (ε / x ^ 2) • g x := by
  have hm : Measurable (paretoPDF ε 1) := (measurable_paretoPDFReal ε 1).ennreal_ofReal
  rw [paretoMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases h : ε ≤ x
  · have hx : 0 < x := hε.trans_le h
    have hv : 1 * ε ^ (1 : ℝ) * x ^ (-((1 : ℝ) + 1)) = ε / x ^ 2 := by
      rw [Real.rpow_one, Real.rpow_neg hx.le, one_add_one_eq_two, Real.rpow_two, one_mul,
        div_eq_mul_inv]
    simp only [Set.indicator_of_mem (Set.mem_Ici.2 h), paretoPDF_of_le h, hv]
    rw [ENNReal.toReal_ofReal (by positivity)]
  · have h' : x ∉ Set.Ici ε := h
    simp only [Set.indicator_of_notMem h', paretoPDF_of_lt (not_le.1 h), ENNReal.toReal_zero,
      zero_smul]

/-- A Pareto variable of positive scale is nonnegative. -/
private lemma jumps_ae_nonneg {ε : ℝ} (hε : 0 < ε) : ∀ᵐ x ∂paretoMeasure ε 1, 0 ≤ x := by
  have hm : Measurable (paretoPDF ε 1) := (measurable_paretoPDFReal ε 1).ennreal_ofReal
  rw [paretoMeasure, ae_withDensity_iff hm]
  refine ae_of_all _ fun x hx => ?_
  by_contra h
  exact hx (paretoPDF_of_lt (by linarith))

/-- The exponential with a rate in the closed left half plane is bounded on `[0, ∞)`. -/
private lemma jumps_norm_exp_le {c : ℂ} (hc : c.re ≤ 0) {z : ℝ} (hz : 0 ≤ z) :
    ‖Complex.exp (c * z)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.re_mul_ofReal]
  exact mul_nonpos_of_nonpos_of_nonneg hc hz

/-- The exponential transform of the Poisson sum, by conditioning on the number of terms. -/
private lemma jumps_sum_exp {ε : ℝ} (hε : 0 < ε) (r : ℝ≥0) {c : ℂ} (hc : c.re ≤ 0) :
    Integrable (fun z : ℝ => Complex.exp (c * z)) (jumpSum r ε) ∧
      ∫ z : ℝ, Complex.exp (c * z) ∂jumpSum r ε =
        Complex.exp (((r : ℝ) : ℂ) * (∫ x : ℝ, Complex.exp (c * x) ∂paretoMeasure ε 1 - 1)) := by
  have : IsProbabilityMeasure (paretoMeasure ε 1) := isProbabilityMeasure_paretoMeasure hε one_pos
  have hm : Measurable fun z : ℝ => Complex.exp (c * z) := by fun_prop
  have hae : ∀ᵐ p ∂(poissonMeasure r).prod
      (Measure.infinitePi fun _ : ℕ => paretoMeasure ε 1), ∀ i, 0 ≤ p.2 i :=
    Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 fun i =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => paretoMeasure ε 1)
        i).quasiMeasurePreserving.ae (jumps_ae_nonneg hε))
  have hint : Integrable (fun p : ℕ × (ℕ → ℝ) =>
      Complex.exp (c * ((∑ i ∈ Finset.range p.1, p.2 i : ℝ) : ℂ)))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => paretoMeasure ε 1)) :=
    Integrable.of_bound (hm.comp jumps_measurable_sum).aestronglyMeasurable 1
      (hae.mono fun p hp => jumps_norm_exp_le hc (Finset.sum_nonneg fun i _ => hp i))
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable
    jumps_measurable_sum.aemeasurable).2 hint, ?_⟩
  rw [jumpSum, integral_map jumps_measurable_sum.aemeasurable hm.aestronglyMeasurable,
    integral_prod _ hint]
  have h1 : ∀ n : ℕ, ∫ ω, Complex.exp (c * ((∑ i ∈ Finset.range n, ω i : ℝ) : ℂ))
      ∂(Measure.infinitePi fun _ : ℕ => paretoMeasure ε 1) =
      (∫ x : ℝ, Complex.exp (c * x) ∂paretoMeasure ε 1) ^ n := by
    intro n
    have hf : Measurable fun y : Finset.range n → ℝ => ∏ i, Complex.exp (c * y i) := by
      fun_prop
    have h2 := integral_restrict_infinitePi (fun _ : ℕ => paretoMeasure ε 1)
      (s := Finset.range n) hf.aestronglyMeasurable
    rw [integral_fintype_prod_eq_pow (fun x : ℝ => Complex.exp (c * x)), Fintype.card_coe,
      Finset.card_range] at h2
    rw [← h2]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Finset.restrict]
    rw [Finset.prod_coe_sort (Finset.range n) fun i => Complex.exp (c * ω i), ← Complex.exp_sum,
      Complex.ofReal_sum, Finset.mul_sum]
  simp only [h1]
  rw [integral_poissonMeasure]
  generalize (∫ x : ℝ, Complex.exp (c * x) ∂paretoMeasure ε 1) = φ
  have h3 := (NormedSpace.expSeries_div_hasSum_exp (((r : ℝ) : ℂ) * φ)).mul_left
    (Complex.exp (-((r : ℝ) : ℂ)))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add] at h3
  rw [show ((r : ℝ) : ℂ) * (φ - 1) = -((r : ℝ) : ℂ) + ((r : ℝ) : ℂ) * φ by ring, ← h3.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [Complex.real_smul]
  push_cast
  ring

/-- The integral of `x⁻²` over `(ε, ∞)`. -/
private lemma jumps_inv_sq {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Ioi ε) ∧ ∫ x in Set.Ioi ε, (x ^ 2)⁻¹ = ε⁻¹ := by
  have h : Set.EqOn (fun x : ℝ => x ^ (-2 : ℝ)) (fun x => (x ^ 2)⁻¹) (Set.Ioi ε) := fun x hx => by
    have : 0 < x := hε.trans hx
    simp only [Real.rpow_neg this.le, Real.rpow_two]
  refine ⟨(integrableOn_Ioi_rpow_of_lt (by norm_num) hε).congr_fun h measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi h, integral_Ioi_rpow_of_lt (by norm_num) hε,
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, neg_div_neg_eq, div_one]

/-- The integral of `x⁻¹` over `(a, b]`. -/
private lemma jumps_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc a b) ∧
      ∫ x in Set.Ioc a b, x⁻¹ = Real.log (b / a) := by
  refine ⟨?_, ?_⟩
  · have h : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc a b) :=
      continuousOn_id.inv₀ fun x hx => (ha.trans_le hx.1).ne'
    exact h.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  · rw [← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

/-- The compensator: the integral of `x⁻¹` over `(ε, 1]` is `-log ε`. -/
private lemma jumps_compensator {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    IntegrableOn (fun x : ℝ => if x ≤ 1 then x⁻¹ else 0) (Set.Ioi ε) ∧
      ∫ x in Set.Ioi ε, (if x ≤ 1 then x⁻¹ else 0 : ℝ) = -Real.log ε := by
  have e : (fun x : ℝ => if x ≤ 1 then x⁻¹ else 0) = (Set.Iic 1).indicator fun x => x⁻¹ := by
    funext x
    simp only [Set.indicator_apply, Set.mem_Iic]
  obtain ⟨hi, hv⟩ := jumps_inv hε hε'
  rw [e]
  refine ⟨(integrable_indicator_iff measurableSet_Iic).2 ?_, ?_⟩
  · rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
    exact hi
  · rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, hv, one_div, Real.log_inv]

/-- The compensated exponential integrand is integrable on `(0, ∞)`. -/
private lemma jumps_integrable {c : ℂ} (hc : c.re ≤ 0) :
    IntegrableOn (fun x : ℝ => (Complex.exp (c * x) - 1 - if x ≤ 1 then c * x else 0) /
      ((x ^ 2 : ℝ) : ℂ)) (Set.Ioi 0) := by
  have hm : Measurable fun x : ℝ => (Complex.exp (c * x) - 1 - if x ≤ 1 then c * x else 0) /
      ((x ^ 2 : ℝ) : ℂ) := by
    refine Measurable.div ?_ (by fun_prop)
    exact (by fun_prop : Measurable fun x : ℝ => Complex.exp (c * x) - 1).sub
      (Measurable.ite measurableSet_Iic (by fun_prop) measurable_const)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.of_bound hm.aestronglyMeasurable (‖c‖ ^ 2 * Real.exp ‖c‖) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (c * x) 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      div_one] at h
    rw [ite_eq_left hx.2, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      div_le_iff₀ (by positivity), sub_sub]
    refine h.trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le, mul_pow, mul_right_comm]
    have : Real.exp (‖c‖ * x) ≤ Real.exp ‖c‖ :=
      Real.exp_le_exp.2 (mul_le_of_le_one_right (norm_nonneg c) hx.2)
    gcongr
  · have h2 : IntegrableOn (fun x : ℝ => 2 * (x ^ 2)⁻¹) (Set.Ioi 1) :=
      (jumps_inv_sq one_pos).1.const_mul 2
    refine Integrable.mono' h2 hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
    have hx1 : (1 : ℝ) < x := hx
    rw [ite_eq_right (not_le.2 hx1), sub_zero, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [jumps_norm_exp_le hc (z := x) (by linarith)]

/-- The compensated integral over `(ε, ∞)`, term by term. -/
private lemma jumps_split {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) {c : ℂ} (hc : c.re ≤ 0) :
    ∫ x in Set.Ioi ε, (Complex.exp (c * x) - 1 - if x ≤ 1 then c * x else 0) /
        ((x ^ 2 : ℝ) : ℂ) =
      (∫ x in Set.Ioi ε, Complex.exp (c * x) / ((x ^ 2 : ℝ) : ℂ)) - ((ε⁻¹ : ℝ) : ℂ) +
        c * (Real.log ε : ℂ) := by
  have hE : IntegrableOn (fun x : ℝ => Complex.exp (c * x) / ((x ^ 2 : ℝ) : ℂ)) (Set.Ioi ε) := by
    refine Integrable.mono' (jumps_inv_sq hε).1
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
    have hx0 : 0 < x := hε.trans hx
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (jumps_norm_exp_le hc hx0.le)
  have hI : IntegrableOn (fun x : ℝ => (((x ^ 2)⁻¹ : ℝ) : ℂ)) (Set.Ioi ε) :=
    (jumps_inv_sq hε).1.ofReal
  have hL : IntegrableOn (fun x : ℝ => c * ((if x ≤ 1 then x⁻¹ else 0 : ℝ) : ℂ))
      (Set.Ioi ε) := (jumps_compensator hε hε').1.ofReal.const_mul c
  have h : Set.EqOn (fun x : ℝ => (Complex.exp (c * x) - 1 - if x ≤ 1 then c * x else 0) /
        ((x ^ 2 : ℝ) : ℂ))
      (fun x : ℝ => Complex.exp (c * x) / ((x ^ 2 : ℝ) : ℂ) - (((x ^ 2)⁻¹ : ℝ) : ℂ) -
        c * ((if x ≤ 1 then x⁻¹ else 0 : ℝ) : ℂ)) (Set.Ioi ε) := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (hε.trans hx).ne'
    simp only
    split_ifs <;> push_cast <;> field_simp
    ring
  have hEI : IntegrableOn (fun x : ℝ => Complex.exp (c * x) / ((x ^ 2 : ℝ) : ℂ) -
      (((x ^ 2)⁻¹ : ℝ) : ℂ)) (Set.Ioi ε) := hE.sub hI
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_sub hEI hL, integral_sub hE hI,
    integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, (jumps_inv_sq hε).2,
    (jumps_compensator hε hε').2]
  push_cast
  ring

/-- The exponential transform of the truncated jumps. -/
private lemma jumps_approx_exp {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) {c : ℂ} (hc : c.re ≤ 0) :
    Integrable (fun z : ℝ => Complex.exp (c * z)) (jumpApprox ε) ∧
      ∫ z : ℝ, Complex.exp (c * z) ∂jumpApprox ε =
        Complex.exp (((1 / (4 * Real.pi) : ℝ) : ℂ) *
          ((∫ x in Set.Ioi ε, (Complex.exp (c * x) - 1 - if x ≤ 1 then c * x else 0) /
            ((x ^ 2 : ℝ) : ℂ)) + c * (jumpDrift : ℂ))) := by
  have hr : (((1 / (4 * Real.pi * ε)).toNNReal : ℝ≥0) : ℝ) = 1 / (4 * Real.pi * ε) :=
    Real.coe_toNNReal _ (by positivity)
  obtain ⟨hi, h⟩ := jumps_sum_exp hε (1 / (4 * Real.pi * ε)).toNNReal hc
  have h1 : ∀ z : ℝ,
      Complex.exp (c * ((z + 1 / (4 * Real.pi) * (jumpDrift + Real.log ε) : ℝ) : ℂ)) =
        Complex.exp (c * ((1 / (4 * Real.pi) * (jumpDrift + Real.log ε) : ℝ) : ℂ)) *
          Complex.exp (c * z) := fun z => by
    rw [← Complex.exp_add, Complex.ofReal_add, mul_add, add_comm]
  have hs : Measurable fun z : ℝ => z + 1 / (4 * Real.pi) * (jumpDrift + Real.log ε) := by
    fun_prop
  have hm : Measurable fun z : ℝ => Complex.exp (c * z) := by fun_prop
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hs.aemeasurable).2 ?_, ?_⟩
  · simp only [Function.comp_def, h1]
    exact hi.const_mul _
  · rw [jumpApprox, integral_map hs.aemeasurable hm.aestronglyMeasurable]
    simp only [h1]
    rw [integral_const_mul, h, jumps_pareto_integral hε, ← Complex.exp_add]
    refine congrArg Complex.exp ?_
    have h2 : ∫ x in Set.Ioi ε, (ε / x ^ 2) • Complex.exp (c * x) =
        (ε : ℂ) * ∫ x in Set.Ioi ε, Complex.exp (c * x) / ((x ^ 2 : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Complex.real_smul]
      push_cast
      ring
    rw [h2, jumps_split hε hε' hc, hr]
    generalize (∫ x in Set.Ioi ε, Complex.exp (c * x) / ((x ^ 2 : ℝ) : ℂ)) = J
    have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    ring

/-- The real integrand of the Laplace exponent as a complex exponential integrand. -/
private lemma jumps_ofReal (t x : ℝ) :
    (((Real.exp (-(t * x)) - 1 + if x ≤ 1 then t * x else 0) / x ^ 2 : ℝ) : ℂ) =
      (Complex.exp (-(t : ℂ) * x) - 1 - if x ≤ 1 then -(t : ℂ) * x else 0) /
        ((x ^ 2 : ℝ) : ℂ) := by
  split_ifs <;> push_cast <;> ring_nf

/-- The law of the truncated jumps is a probability measure. -/
theorem jumpApprox_prob {ε : ℝ} (hε : 0 < ε) (r : ℝ≥0) :
    IsProbabilityMeasure (jumpSum r ε) ∧ IsProbabilityMeasure (jumpApprox ε) := by
  refine ⟨jumps_prob_sum hε r, ?_⟩
  have := jumps_prob_sum hε (1 / (4 * Real.pi * ε)).toNNReal
  have hs : Measurable fun z : ℝ => z + 1 / (4 * Real.pi) * (jumpDrift + Real.log ε) := by
    fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 this

/-- The characteristic function of the truncated jumps, §9.3 [ss:density:3]. -/
theorem jumpApprox_charFun {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (θ : ℝ) :
    charFun (jumpApprox ε) θ = Complex.exp (((1 / (4 * Real.pi) : ℝ) : ℂ) *
      ((∫ x in Set.Ioi ε, (Complex.exp ((θ * x : ℝ) * Complex.I) - 1 -
          if x ≤ 1 then ((θ * x : ℝ) : ℂ) * Complex.I else 0) / ((x ^ 2 : ℝ) : ℂ)) +
        ((θ * jumpDrift : ℝ) : ℂ) * Complex.I)) := by
  obtain ⟨-, h⟩ := jumps_approx_exp hε hε' (c := (θ : ℂ) * Complex.I) (by simp)
  have he : ∀ x : ℝ, (θ : ℂ) * Complex.I * x = ((θ * x : ℝ) : ℂ) * Complex.I := fun x => by
    rw [Complex.ofReal_mul, mul_right_comm]
  have h0 : ∀ x : ℝ, (θ : ℂ) * x * Complex.I = (θ : ℂ) * Complex.I * x := fun x =>
    mul_right_comm _ _ _
  rw [charFun_apply_real]
  simp only [h0]
  rw [h]
  simp only [he]

/-- The transform of the truncated jumps at `t > 0`, §9.3 [ss:density:3]. -/
theorem jumpApprox_laplace {ε t : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (ht : 0 < t) :
    Integrable (fun z => Real.exp (-(t * z))) (jumpApprox ε) ∧
      ∫ z, Real.exp (-(t * z)) ∂jumpApprox ε = Real.exp (1 / (4 * Real.pi) *
        ((∫ x in Set.Ioi ε, (Real.exp (-(t * x)) - 1 + if x ≤ 1 then t * x else 0) / x ^ 2) -
          t * jumpDrift)) := by
  obtain ⟨hi, h⟩ := jumps_approx_exp hε hε' (c := -(t : ℂ)) (by simpa using ht.le)
  have he : ∀ z : ℝ, Complex.exp (-(t : ℂ) * z) = ((Real.exp (-(t * z)) : ℝ) : ℂ) := fun z => by
    rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul]
  refine ⟨hi.norm.congr (ae_of_all _ fun z => ?_), Complex.ofReal_injective ?_⟩
  · simp only [he, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  · rw [← integral_complex_ofReal]
    simp only [← he]
    rw [h, Complex.ofReal_exp]
    refine congrArg Complex.exp ?_
    simp only [← jumps_ofReal, integral_complex_ofReal]
    generalize (∫ x in Set.Ioi ε,
      (Real.exp (-(t * x)) - 1 + if x ≤ 1 then t * x else 0) / x ^ 2) = J
    push_cast
    ring

/-- The two exponents are absolutely convergent integrals on `(0, ∞)`, §9.3 [ss:density:3]. -/
theorem jump_integrable (t : ℝ) (ht : 0 ≤ t) (θ : ℝ) :
    IntegrableOn (fun x : ℝ => (Real.exp (-(t * x)) - 1 + if x ≤ 1 then t * x else 0) / x ^ 2)
        (Set.Ioi 0) ∧
      IntegrableOn (fun x : ℝ => (Complex.exp ((θ * x : ℝ) * Complex.I) - 1 -
        if x ≤ 1 then ((θ * x : ℝ) : ℂ) * Complex.I else 0) / ((x ^ 2 : ℝ) : ℂ)) (Set.Ioi 0) := by
  constructor
  · have h := (jumps_integrable (c := -(t : ℂ)) (by simpa using ht)).re
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [← jumps_ofReal, RCLike.re_to_complex, Complex.ofReal_re]
  · have h := jumps_integrable (c := (θ : ℂ) * Complex.I) (by simp)
    have he : ∀ x : ℝ, (θ : ℂ) * Complex.I * x = ((θ * x : ℝ) : ℂ) * Complex.I := fun x => by
      rw [Complex.ofReal_mul, mul_right_comm]
    simpa only [he] using h

/-- The Laplace exponent after the drift is `t log t`, by the substitution `y = tx`,
§9.3 [ss:density:3]. -/
theorem jump_exponent {t : ℝ} (ht : 0 < t) :
    (∫ x in Set.Ioi (0 : ℝ), (Real.exp (-(t * x)) - 1 + if x ≤ 1 then t * x else 0) / x ^ 2) -
      t * jumpDrift = t * Real.log t := by
  set g : ℝ → ℝ := fun y => (Real.exp (-y) - 1 + if y ≤ t then y else 0) / y ^ 2 with hg
  set g1 : ℝ → ℝ := fun y => (Real.exp (-y) - 1 + if y ≤ 1 then y else 0) / y ^ 2 with hg1
  have h1 : ∫ x in Set.Ioi (0 : ℝ),
      (Real.exp (-(t * x)) - 1 + if x ≤ 1 then t * x else 0) / x ^ 2 =
      t * ∫ y in Set.Ioi (0 : ℝ), g y := by
    have e : ∀ x : ℝ, (Real.exp (-(t * x)) - 1 + if x ≤ 1 then t * x else 0) / x ^ 2 =
        t ^ 2 * g (t * x) := fun x => by
      have hi : t * x ≤ t ↔ x ≤ 1 := mul_le_iff_le_one_right ht
      simp only [hg, hi]
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · field_simp
    simp only [e]
    rw [integral_const_mul, integral_comp_mul_left_Ioi g 0 ht, mul_zero, smul_eq_mul]
    field_simp
  have hint : IntegrableOn g1 (Set.Ioi 0) := by
    have h := (jump_integrable 1 zero_le_one 0).1
    simpa only [one_mul] using h
  have key : ∀ a b : ℝ, 0 < a → a ≤ b →
      IntegrableOn ((Set.Ioc a b).indicator fun y : ℝ => y⁻¹) (Set.Ioi 0) ∧
        ∫ y in Set.Ioi (0 : ℝ), (Set.Ioc a b).indicator (fun y : ℝ => y⁻¹) y =
          Real.log (b / a) := by
    intro a b ha hab
    obtain ⟨hi, hv⟩ := jumps_inv ha hab
    have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := fun y hy => ha.trans hy.1
    refine ⟨(hi.integrable_indicator measurableSet_Ioc).integrableOn, ?_⟩
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub, hv]
  have hD : ∫ y in Set.Ioi (0 : ℝ), g1 y = jumpDrift := by rw [jumpDrift]
  have h2 : ∫ y in Set.Ioi (0 : ℝ), g y = jumpDrift + Real.log t := by
    rcases le_total 1 t with h | h
    · obtain ⟨hk, hv⟩ := key 1 t one_pos h
      have e : Set.EqOn g (fun y => g1 y + (Set.Ioc 1 t).indicator (fun y : ℝ => y⁻¹) y)
          (Set.Ioi 0) := by
        intro y hy
        have hy0 : y ≠ 0 := ne_of_gt hy
        simp only [hg, hg1]
        by_cases ha : y ≤ 1
        · have hn : y ∉ Set.Ioc 1 t := fun hm => not_lt.2 ha hm.1
          rw [ite_eq_left ha, ite_eq_left (ha.trans h), Set.indicator_of_notMem hn, add_zero]
        · by_cases hb : y ≤ t
          · have hm : y ∈ Set.Ioc 1 t := ⟨not_le.1 ha, hb⟩
            rw [ite_eq_left hb, ite_eq_right ha, Set.indicator_of_mem hm]
            field_simp
            ring
          · have hn : y ∉ Set.Ioc 1 t := fun hm => hb hm.2
            simp only [ite_eq_right hb, ite_eq_right ha, Set.indicator_of_notMem hn, add_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi e, integral_add hint hk, hD, hv, div_one]
    · obtain ⟨hk, hv⟩ := key t 1 ht h
      have e : Set.EqOn g (fun y => g1 y - (Set.Ioc t 1).indicator (fun y : ℝ => y⁻¹) y)
          (Set.Ioi 0) := by
        intro y hy
        have hy0 : y ≠ 0 := ne_of_gt hy
        simp only [hg, hg1]
        by_cases ha : y ≤ t
        · have hn : y ∉ Set.Ioc t 1 := fun hm => not_lt.2 ha hm.1
          rw [ite_eq_left ha, ite_eq_left (ha.trans h), Set.indicator_of_notMem hn, sub_zero]
        · by_cases hb : y ≤ 1
          · have hm : y ∈ Set.Ioc t 1 := ⟨not_le.1 ha, hb⟩
            rw [ite_eq_right ha, ite_eq_left hb, Set.indicator_of_mem hm]
            field_simp
            ring
          · have hn : y ∉ Set.Ioc t 1 := fun hm => hb hm.2
            rw [ite_eq_right ha, ite_eq_right hb, Set.indicator_of_notMem hn, sub_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi e, integral_sub hint hk, hD, hv, one_div,
        Real.log_inv, sub_neg_eq_add]
  rw [h1, h2]
  ring

end AndersonEdge
