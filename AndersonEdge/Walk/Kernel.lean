module

public import AndersonEdge.Walk.Basic
public import Mathlib.Analysis.SumIntegralComparisons

/-!
# The return probability

The Fourier representation of the walk of §9 [density], `p_T(0) = a/T + O(T⁻²)` with `a = 1/(4π)`,
and the supremum of the kernel on the plane and on a torus.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- The Fourier integral of one coordinate of the walk, with the symbol `2(1 - cos θ)`,
§9.3 [ss:density:3]. -/
def walkLine (T : ℝ) (n : ℤ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
    Real.cos (n * θ) * Real.exp (-(2 * T * (1 - Real.cos θ)))

/-! ### The transform of the position -/

/-- The mean over one uniform step of the walk. -/
private lemma step_mean (f : Fin 4 → ℂ) :
    ∫ e, f e ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)) =
      (f 0 + f 1 + f 2 + f 3) / 4 := by
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have h : ∀ e : Fin 4,
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))).real {e} = 1 / 4 := fun e => by
    rw [measureReal_def, ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
    simp
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_four]
  simp only [h, Complex.real_smul]
  push_cast
  ring

/-- The mean of a product over the first `m` steps of the walk: the steps are independent. -/
private lemma steps_mean (g : Fin 4 → ℂ) (m : ℕ) :
    ∫ ξ : ℕ → Fin 4, ∏ i ∈ Finset.range m, g (ξ i)
        ∂Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) =
      (∫ e, g e ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) ^ m := by
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have h := integral_restrict_infinitePi
    (μ := fun _ : ℕ => ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)))
    (s := Finset.range m) (f := fun y => ∏ i : Finset.range m, g (y i))
    (measurable_of_countable _).aestronglyMeasurable
  rw [integral_fintype_prod_eq_prod (fun (_ : Finset.range m) e => g e), Finset.prod_const,
    Finset.card_univ, Fintype.card_coe, Finset.card_range] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  exact (Finset.prod_coe_sort (Finset.range m) fun i => g (ξ i)).symm

/-- The mean of a product over the jumps of a function of the step, §9.2 [ss:density:2]: a Poisson
number of mean `4T` of independent factors. -/
private lemma jumps_mean (T : ℝ≥0) (g : Fin 4 → ℂ) (hg : ∀ e, ‖g e‖ ≤ 1) :
    ∫ w, ∏ i ∈ Finset.range w.1, g (w.2.2 i) ∂walkLaw T =
      Complex.exp (4 * T * ((∫ e, g e ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) - 1))
    := by
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have := walkLaw_prob T
  have hm : Measurable fun w : WalkSample => ∏ i ∈ Finset.range w.1, g (w.2.2 i) := by
    refine measurable_from_prod_countable_right fun n => ?_
    have hi : ∀ i ∈ Finset.range n,
        Measurable fun x : (ℕ → unitInterval) × (ℕ → Fin 4) => g (x.2 i) := fun i _ =>
      (measurable_of_countable g).comp
        ((measurable_pi_apply (X := fun _ : ℕ => Fin 4) i).comp measurable_snd)
    exact Finset.measurable_fun_prod _ hi
  have hi : Integrable (fun w : WalkSample => ∏ i ∈ Finset.range w.1, g (w.2.2 i))
      (walkLaw T) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun w => ?_)
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hg _
  unfold walkLaw at hi ⊢
  rw [integral_prod _ hi]
  have hin : ∀ n : ℕ, ∫ x, ∏ i ∈ Finset.range n, g (x.2 i)
      ∂((Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)).prod
        (Measure.infinitePi fun _ : ℕ => ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)))) =
      (∫ e, g e ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) ^ n := fun n => by
    rw [integral_fun_snd (fun ξ : ℕ → Fin 4 => ∏ i ∈ Finset.range n, g (ξ i)), probReal_univ,
      one_smul, steps_mean]
  simp only [hin]
  rw [ProbabilityTheory.integral_poissonMeasure]
  generalize (∫ e, g e ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) = a
  have hs := (NormedSpace.expSeries_div_hasSum_exp (4 * T * a : ℂ)).mul_left
    (Complex.exp (-(4 * T)))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add] at hs
  rw [show (4 * T * (a - 1) : ℂ) = -(4 * T) + 4 * T * a by ring, ← hs.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [Complex.real_smul]
  push_cast
  rw [mul_pow _ a]
  ring

/-- The position at the final time is the sum of all steps. -/
private lemma pos_final (T : ℝ≥0) (w : WalkSample) :
    walkPos T w T = ∑ i ∈ Finset.range w.1, unitStep (w.2.2 i) := by
  have hle : ∀ i, (T : ℝ) * (w.2.1 i : ℝ) ≤ T := fun i =>
    mul_le_of_le_one_right T.property (w.2.1 i).property.2
  simp only [walkPos, hle, ite_true]

/-- The transform of the position at the final time, §9.3 [ss:density:3]: it factorizes over the two
coordinates, each with the symbol `2(1 - cos θ)`. -/
private lemma pos_transform (T : ℝ≥0) (s t : ℝ) :
    ∫ w, Complex.exp (Complex.I * ((s : ℂ) * ((walkPos T w T).1 : ℂ) +
        (t : ℂ) * ((walkPos T w T).2 : ℂ))) ∂walkLaw T =
      (Real.exp (-(2 * T * (1 - Real.cos s))) : ℂ) *
        (Real.exp (-(2 * T * (1 - Real.cos t))) : ℂ) := by
  set g : Fin 4 → ℂ := fun e => Complex.exp (Complex.I *
    ((s : ℂ) * ((unitStep e).1 : ℂ) + (t : ℂ) * ((unitStep e).2 : ℂ))) with hgdef
  have hg : ∀ e, ‖g e‖ ≤ 1 := fun e => by
    have h : (s : ℂ) * ((unitStep e).1 : ℂ) + (t : ℂ) * ((unitStep e).2 : ℂ) =
        ((s * (unitStep e).1 + t * (unitStep e).2 : ℝ) : ℂ) := by push_cast; ring
    simp only [hgdef, h, Complex.norm_exp_I_mul_ofReal, le_refl]
  have hw : ∀ w : WalkSample, Complex.exp (Complex.I * ((s : ℂ) * ((walkPos T w T).1 : ℂ) +
      (t : ℂ) * ((walkPos T w T).2 : ℂ))) = ∏ i ∈ Finset.range w.1, g (w.2.2 i) := fun w => by
    rw [pos_final, Prod.fst_sum, Prod.snd_sum]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Complex.exp_sum]
  simp only [hw]
  rw [jumps_mean T g hg, step_mean]
  have h0 : unitStep 0 = (1, 0) := by decide
  have h1 : unitStep 1 = (-1, 0) := by decide
  have h2 : unitStep 2 = (0, 1) := by decide
  have h3 : unitStep 3 = (0, -1) := by decide
  have hcos : ∀ u : ℝ, Complex.exp (Complex.I * u) + Complex.exp (Complex.I * -u) =
      2 * (Real.cos u : ℂ) := fun u => by
    rw [Complex.ofReal_cos, Complex.two_cos, mul_comm (u : ℂ), mul_neg, neg_mul,
      mul_comm (u : ℂ)]
  have e : g 0 + g 1 + g 2 + g 3 = 2 * (Real.cos s : ℂ) + 2 * (Real.cos t : ℂ) := by
    rw [← hcos, ← hcos]
    simp only [hgdef, h0, h1, h2, h3, Int.cast_one, Int.cast_neg, Int.cast_zero, mul_one,
      mul_zero, add_zero, zero_add, mul_neg]
    ring
  rw [e, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  push_cast
  ring

/-- A character in one coordinate has modulus one. -/
private lemma phase_norm (s : ℝ) (k : ℤ) : ‖Complex.exp (Complex.I * ((s : ℂ) * (k : ℂ)))‖ = 1 := by
  rw [show (s : ℂ) * (k : ℂ) = ((s * k : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal]

/-- The mean of the position against a finite measure of frequencies in each coordinate, about the
site `x`, §9.2 [ss:density:2]. -/
private lemma freq_mean (T : ℝ≥0) (x : Plane) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∫ w, (∫ s : ℝ, Complex.exp (Complex.I * ((s : ℂ) *
          (((walkPos T w T).1 - x.1 : ℤ) : ℂ))) ∂ν) *
        (∫ t : ℝ, Complex.exp (Complex.I * ((t : ℂ) *
          (((walkPos T w T).2 - x.2 : ℤ) : ℂ))) ∂ν) ∂walkLaw T =
      (∫ s : ℝ, Complex.exp (-(Complex.I * ((s : ℂ) * (x.1 : ℂ)))) *
          (Real.exp (-(2 * T * (1 - Real.cos s))) : ℂ) ∂ν) *
        (∫ t : ℝ, Complex.exp (-(Complex.I * ((t : ℂ) * (x.2 : ℂ)))) *
          (Real.exp (-(2 * T * (1 - Real.cos t))) : ℂ) ∂ν) := by
  have := walkLaw_prob T
  have hX1 : Measurable fun w : WalkSample => (((walkPos T w T).1 - x.1 : ℤ) : ℂ) :=
    (measurable_of_countable fun z : Plane => ((z.1 - x.1 : ℤ) : ℂ)).comp
      ((walk_measurable Space.plane T).1 T)
  have hX2 : Measurable fun w : WalkSample => (((walkPos T w T).2 - x.2 : ℤ) : ℂ) :=
    (measurable_of_countable fun z : Plane => ((z.2 - x.2 : ℤ) : ℂ)).comp
      ((walk_measurable Space.plane T).1 T)
  simp only [← integral_prod_mul]
  rw [integral_integral_swap]
  · refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have e : ∀ w : WalkSample,
        Complex.exp (Complex.I * ((p.1 : ℂ) * (((walkPos T w T).1 - x.1 : ℤ) : ℂ))) *
          Complex.exp (Complex.I * ((p.2 : ℂ) * (((walkPos T w T).2 - x.2 : ℤ) : ℂ))) =
        Complex.exp (-(Complex.I * ((p.1 : ℂ) * (x.1 : ℂ))) +
            -(Complex.I * ((p.2 : ℂ) * (x.2 : ℂ)))) *
          Complex.exp (Complex.I * ((p.1 : ℂ) * ((walkPos T w T).1 : ℂ) +
            (p.2 : ℂ) * ((walkPos T w T).2 : ℂ))) := fun w => by
      rw [← Complex.exp_add, ← Complex.exp_add]
      refine congrArg Complex.exp ?_
      push_cast
      ring
    simp only [e]
    rw [integral_const_mul, pos_transform, Complex.exp_add]
    ring
  · refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (ae_of_all _ fun q => ?_)
    · have a1 := hX1.comp (measurable_fst : Measurable (Prod.fst : WalkSample × ℝ × ℝ → _))
      have a2 := hX2.comp (measurable_fst : Measurable (Prod.fst : WalkSample × ℝ × ℝ → _))
      have b1 : Measurable fun q : WalkSample × ℝ × ℝ => (q.2.1 : ℂ) := by fun_prop
      have b2 : Measurable fun q : WalkSample × ℝ × ℝ => (q.2.2 : ℂ) := by fun_prop
      exact (Complex.measurable_exp.comp ((b1.mul a1).const_mul Complex.I)).mul
        (Complex.measurable_exp.comp ((b2.mul a2).const_mul Complex.I))
    · simp only [Function.uncurry, norm_mul, phase_norm, mul_one, le_refl]

/-! ### The plane -/

/-- The characters of the circle are orthogonal. -/
private lemma angle_orth (k : ℤ) :
    ∫ s : ℝ, Complex.exp (Complex.I * ((s : ℂ) * (k : ℂ)))
        ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← intervalIntegral.integral_of_le hπ]
  split_ifs with h
  · subst h
    simp only [Int.cast_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, Complex.real_smul, mul_one]
    push_cast
    ring
  · have hc : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 h)
    have e : ∀ s : ℝ, Complex.I * ((s : ℂ) * (k : ℂ)) = Complex.I * (k : ℂ) * (s : ℂ) :=
      fun s => by ring
    simp only [e]
    have h2 : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨k, by push_cast; ring⟩
    rw [integral_exp_mul_complex hc, h2, sub_self, zero_div]

/-- The Fourier coefficient of the symbol over the angles is `2π` times `walkLine`: the sine part is
odd. -/
private lemma angle_coeff (T : ℝ) (n : ℤ) :
    ∫ s : ℝ, Complex.exp (-(Complex.I * ((s : ℂ) * (n : ℂ)))) *
          (Real.exp (-(2 * T * (1 - Real.cos s))) : ℂ)
        ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi) =
      ((2 * Real.pi * walkLine T n : ℝ) : ℂ) := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← intervalIntegral.integral_of_le hπ]
  set F : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * ((s : ℂ) * (n : ℂ)))) *
    (Real.exp (-(2 * T * (1 - Real.cos s))) : ℂ) with hF
  have hFc : Continuous F := by rw [hF]; fun_prop
  have hFn : Continuous fun s => F (-s) := hFc.comp continuous_neg
  have h1 : ∫ s in (-Real.pi)..Real.pi, F (-s) = ∫ s in (-Real.pi)..Real.pi, F s := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have h2 : ∀ s : ℝ, F s + F (-s) =
      2 * ((Real.cos (n * s) * Real.exp (-(2 * T * (1 - Real.cos s))) : ℝ) : ℂ) := fun s => by
    have hc := Complex.two_cos ((n : ℂ) * (s : ℂ))
    have a1 : -(Complex.I * ((s : ℂ) * (n : ℂ))) = -((n : ℂ) * (s : ℂ)) * Complex.I := by ring
    have a2 : -(Complex.I * (((-s : ℝ) : ℂ) * (n : ℂ))) = (n : ℂ) * (s : ℂ) * Complex.I := by
      push_cast; ring
    simp only [hF, Real.cos_neg]
    rw [a1, a2, Complex.ofReal_mul, Complex.ofReal_cos (n * s), Complex.ofReal_mul,
      Complex.ofReal_intCast]
    linear_combination -(Real.exp (-(2 * T * (1 - Real.cos s))) : ℂ) * hc
  have h3 := intervalIntegral.integral_add (μ := volume)
    (hFc.intervalIntegrable (-Real.pi) Real.pi) (hFn.intervalIntegrable (-Real.pi) Real.pi)
  simp only [h2] at h3
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, h1] at h3
  have h4 : 2 * Real.pi * walkLine T n = ∫ s in (-Real.pi)..Real.pi,
      Real.cos (n * s) * Real.exp (-(2 * T * (1 - Real.cos s))) := by
    rw [walkLine, mul_inv_cancel_left₀ (by positivity)]
  rw [h4]
  linear_combination -(1 / 2 : ℂ) * h3

/-- The Fourier representation of the transition probability; the two coordinates are independent,
§9.3 [ss:density:3]. -/
theorem walkProb_fourier (T : ℝ≥0) (x : Plane) :
    walkProb T x = walkLine T x.1 * walkLine T x.2 := by
  have := walkLaw_prob T
  have h := freq_mean T x (volume.restrict (Set.Ioc (-Real.pi) Real.pi))
  rw [angle_coeff, angle_coeff] at h
  simp only [angle_orth] at h
  have hE : MeasurableSet {w | walkPos T w T = x} :=
    (walk_measurable Space.plane T).1 T (measurableSet_singleton x)
  have hl : ∀ w : WalkSample,
      (if (walkPos T w T).1 - x.1 = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) *
        (if (walkPos T w T).2 - x.2 = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) =
      {w | walkPos T w T = x}.indicator (fun _ => (((2 * Real.pi) ^ 2 : ℝ) : ℂ)) w := fun w => by
    have hiff : walkPos T w T = x ↔
        (walkPos T w T).1 - x.1 = 0 ∧ (walkPos T w T).2 - x.2 = 0 := by
      rw [sub_eq_zero, sub_eq_zero, Prod.ext_iff]
    by_cases hw : walkPos T w T = x
    · have h1 := hiff.1 hw
      rw [Set.indicator_of_mem (show w ∈ {w | walkPos T w T = x} from hw), ite_eq_left h1.1,
        ite_eq_left h1.2]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (show w ∉ {w | walkPos T w T = x} from hw)]
      rcases not_and_or.1 (mt hiff.2 hw) with h1 | h1
      · rw [ite_eq_right h1, zero_mul]
      · rw [ite_eq_right h1, mul_zero]
  simp only [hl] at h
  rw [integral_indicator_const _ hE, Complex.real_smul] at h
  have h' : (walkLaw T).real {w | walkPos T w T = x} * (2 * Real.pi) ^ 2 =
      (2 * Real.pi * walkLine T x.1) * (2 * Real.pi * walkLine T x.2) := by
    exact_mod_cast h
  have hπ : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
  rw [walkProb, ← measureReal_def]
  refine mul_right_cancel₀ hπ ?_
  rw [h']
  ring

/-! ### Gaussian bounds of one coordinate -/

/-- The symbol is at least `4θ²/π²` on the frequency interval. -/
private lemma symbol_lower {θ : ℝ} (h : |θ| ≤ Real.pi) :
    4 / Real.pi ^ 2 * θ ^ 2 ≤ 2 * (1 - Real.cos θ) := by
  have h1 := Real.cos_le_one_sub_mul_cos_sq h
  have e : 4 / Real.pi ^ 2 * θ ^ 2 = 2 * (2 / Real.pi ^ 2 * θ ^ 2) := by ring
  linarith

/-- The symbol differs from `θ²` by at most `θ⁴`, from above. -/
private lemma symbol_error (θ : ℝ) : θ ^ 2 - 2 * (1 - Real.cos θ) ≤ θ ^ 4 := by
  by_cases h : |θ| ≤ 1
  · have h1 := (abs_le.1 (Real.cos_bound h)).2
    have e : |θ| ^ 4 = θ ^ 4 := Even.pow_abs ⟨2, rfl⟩ θ
    have h2 : 0 ≤ θ ^ 4 := by positivity
    rw [e] at h1
    linarith
  · have h1 : 1 ≤ θ ^ 2 := by
      have : 1 < |θ| := lt_of_not_ge h
      nlinarith [sq_abs θ]
    have h2 := Real.cos_le_one θ
    nlinarith

/-- The integral of one coordinate at the origin. -/
private lemma line_zero (T : ℝ) : walkLine T 0 = (2 * Real.pi)⁻¹ *
    ∫ θ in (-Real.pi)..Real.pi, Real.exp (-(2 * T * (1 - Real.cos θ))) := by
  simp only [walkLine, Int.cast_zero, zero_mul, Real.cos_zero, one_mul]

/-- The return probability of one coordinate is positive. -/
private lemma line_pos (T : ℝ) : 0 < walkLine T 0 := by
  rw [line_zero]
  refine mul_pos (by positivity) (intervalIntegral.intervalIntegral_pos_of_pos_on ?_
    (fun _ _ => Real.exp_pos _) (by linarith [Real.pi_pos]))
  exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- One coordinate is largest at the origin. -/
private lemma line_abs (T : ℝ) (n : ℤ) : |walkLine T n| ≤ walkLine T 0 := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [line_zero, walkLine, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  refine mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs hπ).trans
    (intervalIntegral.integral_mono_on hπ ?_ ?_ fun θ _ => ?_)) (by positivity)
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- The return probability of one coordinate is at most `T^{-1/2}`, by the Gaussian bound. -/
private lemma line_le {T : ℝ} (hT : 0 < T) : walkLine T 0 ≤ (Real.sqrt T)⁻¹ := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hb : 0 < 4 * T / Real.pi ^ 2 := by positivity
  have hg := integrable_exp_neg_mul_sq hb
  have h1 : ∫ θ in (-Real.pi)..Real.pi, Real.exp (-(2 * T * (1 - Real.cos θ))) ≤
      Real.sqrt (Real.pi / (4 * T / Real.pi ^ 2)) := by
    rw [intervalIntegral.integral_of_le hπ, ← integral_gaussian]
    refine (setIntegral_mono_on ?_ hg.integrableOn measurableSet_Ioc fun θ hθ => ?_).trans
      (setIntegral_le_integral hg (ae_of_all _ fun _ => (Real.exp_pos _).le))
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
    · have h2 := mul_le_mul_of_nonneg_left (symbol_lower (abs_le.2 ⟨hθ.1.le, hθ.2⟩)) hT.le
      have e : 4 * T / Real.pi ^ 2 * θ ^ 2 = T * (4 / Real.pi ^ 2 * θ ^ 2) := by ring
      exact Real.exp_le_exp.2 (by linarith)
  have h3 : Real.sqrt (Real.pi / (4 * T / Real.pi ^ 2)) ≤ 2 * Real.pi * (Real.sqrt T)⁻¹ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e1 : Real.pi / (4 * T / Real.pi ^ 2) = Real.pi ^ 2 * T⁻¹ * (Real.pi / 4) := by
      field_simp
    have e2 : (2 * Real.pi * (Real.sqrt T)⁻¹) ^ 2 = Real.pi ^ 2 * T⁻¹ * 4 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hT.le]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.pi_le_four]) (by positivity)
  rw [line_zero, inv_mul_le_iff₀ (by positivity)]
  exact h1.trans h3

/-- The difference between the integrand on the frequency interval and the Gaussian on the line. -/
private lemma gauss_diff {T : ℝ} (hT : 1 ≤ T) (θ : ℝ) :
    |(Set.Ioc (-Real.pi) Real.pi).indicator
        (fun θ => Real.exp (-(2 * T * (1 - Real.cos θ)))) θ - Real.exp (-T * θ ^ 2)| ≤
      Real.pi ^ 4 / 2 / T * Real.exp (-(2 * T / Real.pi ^ 2) * θ ^ 2) := by
  have hT0 : 0 < T := by linarith
  have hπ2 := Real.two_le_pi
  have hπ4 : 1 ≤ Real.pi ^ 4 / 2 := by
    have := pow_le_pow_left₀ (by norm_num) hπ2 4
    linarith
  by_cases h : θ ∈ Set.Ioc (-Real.pi) Real.pi
  · rw [Set.indicator_of_mem h]
    have hθ : |θ| ≤ Real.pi := abs_le.2 ⟨h.1.le, h.2⟩
    set q := 2 * (1 - Real.cos θ) with hq
    have hq0 : 2 * T * (1 - Real.cos θ) = T * q := by rw [hq]; ring
    set u := T * (θ ^ 2 - q) with hu
    set y := 4 * T / Real.pi ^ 2 * θ ^ 2 with hy
    have hu0 : 0 ≤ u := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
      exact mul_nonneg hT0.le (by rw [hq]; linarith)
    have hu1 : u ≤ T * θ ^ 4 := mul_le_mul_of_nonneg_left (symbol_error θ) hT0.le
    have hsplit : Real.exp (-T * θ ^ 2) = Real.exp (-(T * q)) * Real.exp (-u) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by rw [hu]; ring)
    have hyq : Real.exp (-(T * q)) ≤ Real.exp (-y) := by
      have h1 := mul_le_mul_of_nonneg_left (symbol_lower hθ) hT0.le
      have e : y = T * (4 / Real.pi ^ 2 * θ ^ 2) := by rw [hy]; ring
      exact Real.exp_le_exp.2 (by linarith)
    have h1u : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
    have h2u : 0 ≤ 1 - Real.exp (-u) := by
      have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have hy0 : 0 ≤ y := by positivity
    have hy2 : y ^ 2 ≤ 8 * Real.exp (y / 2) := by
      have h1 := Real.quadratic_le_exp_of_nonneg (x := y / 2) (by linarith)
      nlinarith
    have hTθ : T * θ ^ 4 = Real.pi ^ 4 * y ^ 2 / (16 * T) := by
      rw [hy]; field_simp; ring
    have hexp : Real.exp (y / 2) * Real.exp (-y) =
        Real.exp (-(2 * T / Real.pi ^ 2) * θ ^ 2) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by rw [hy]; ring)
    rw [hq0, hsplit, ← mul_one_sub, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h2u)]
    calc Real.exp (-(T * q)) * (1 - Real.exp (-u))
        ≤ Real.exp (-y) * (T * θ ^ 4) :=
          mul_le_mul hyq (h1u.trans hu1) h2u (Real.exp_pos _).le
      _ = Real.pi ^ 4 / (16 * T) * (y ^ 2 * Real.exp (-y)) := by rw [hTθ]; ring
      _ ≤ Real.pi ^ 4 / (16 * T) * (8 * Real.exp (y / 2) * Real.exp (-y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy2 (Real.exp_pos _).le)
            (by positivity)
      _ = Real.pi ^ 4 / 2 / T * Real.exp (-(2 * T / Real.pi ^ 2) * θ ^ 2) := by
          rw [← hexp]; ring
  · rw [Set.indicator_of_notMem h, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hθ : Real.pi ^ 2 ≤ θ ^ 2 := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at h
      rcases h with h | h
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    have h9 : 4 ≤ θ ^ 2 := by nlinarith
    have hsplit : Real.exp (-T * θ ^ 2) =
        Real.exp (-(T * θ ^ 2 / 2)) * Real.exp (-(T * θ ^ 2 / 2)) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have h1 : Real.exp (-(T * θ ^ 2 / 2)) ≤ T⁻¹ := by
      have h2 : T ≤ T * θ ^ 2 / 2 := by nlinarith
      refine (Real.exp_le_exp.2 (neg_le_neg h2)).trans ?_
      rw [Real.exp_neg]
      exact inv_anti₀ hT0 (by linarith [Real.add_one_le_exp T])
    have h2 : Real.exp (-(T * θ ^ 2 / 2)) ≤ Real.exp (-(2 * T / Real.pi ^ 2) * θ ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      have h3 : 2 * T / Real.pi ^ 2 ≤ T / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : 4 ≤ Real.pi ^ 2 := by nlinarith
        nlinarith
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg θ)
      linarith
    rw [hsplit, div_eq_mul_inv]
    refine mul_le_mul (h1.trans ?_) h2 (Real.exp_pos _).le (by positivity)
    exact le_mul_of_one_le_left (inv_nonneg.2 hT0.le) hπ4

/-- One coordinate at the origin is `(4πT)^{-1/2}` up to `O(T^{-3/2})`, §9.3 [ss:density:3]. -/
private lemma line_gauss {T : ℝ} (hT : 1 ≤ T) :
    |walkLine T 0 - (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / T)| ≤
      (2 * Real.pi)⁻¹ * (Real.pi ^ 4 / 2) * Real.sqrt (Real.pi / (2 / Real.pi ^ 2)) /
        (T * Real.sqrt T) := by
  have hT0 : 0 < T := by linarith
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hb : 0 < 2 * T / Real.pi ^ 2 := by positivity
  have hG := integrable_exp_neg_mul_sq hT0
  have hI : Integrable ((Set.Ioc (-Real.pi) Real.pi).indicator
      (fun θ => Real.exp (-(2 * T * (1 - Real.cos θ))))) :=
    (integrable_indicator_iff measurableSet_Ioc).2
      ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self)
  have h1 := norm_integral_le_of_norm_le
    ((integrable_exp_neg_mul_sq hb).const_mul (Real.pi ^ 4 / 2 / T))
    (ae_of_all volume fun θ => (Real.norm_eq_abs _).trans_le (gauss_diff hT θ))
  rw [integral_sub hI hG, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hπ, integral_const_mul, integral_gaussian,
    integral_gaussian, Real.norm_eq_abs] at h1
  have e : Real.sqrt (Real.pi / (2 * T / Real.pi ^ 2)) =
      Real.sqrt (Real.pi / (2 / Real.pi ^ 2)) / Real.sqrt T := by
    rw [← Real.sqrt_div (by positivity)]
    exact congrArg Real.sqrt (by field_simp)
  rw [e] at h1
  rw [line_zero, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  ring

/-! ### The return probability -/

/-- `p_T(0) = a/T + O(T⁻²)` with `a = 1/(4π)`, §9.3 [ss:density:3]. -/
theorem walkProb_zero : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ≥0, 1 ≤ T →
    |walkProb T 0 - 1 / (4 * Real.pi) / T| ≤ C / T ^ 2 := by
  set D := (2 * Real.pi)⁻¹ * (Real.pi ^ 4 / 2) * Real.sqrt (Real.pi / (2 / Real.pi ^ 2)) with hD
  have hD0 : 0 < D := by
    have : 0 < Real.sqrt (Real.pi / (2 / Real.pi ^ 2)) := Real.sqrt_pos.2 (by positivity)
    positivity
  refine ⟨2 * D, by positivity, fun T hT => ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
  have hss : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT0.le
  set G := (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / T) with hG
  have hG2 : G * G = 1 / (4 * Real.pi) / T := by
    have h1 : Real.sqrt (Real.pi / T) * Real.sqrt (Real.pi / T) = Real.pi / T :=
      Real.mul_self_sqrt (by positivity)
    have h2 : G * G = (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ *
        (Real.sqrt (Real.pi / T) * Real.sqrt (Real.pi / T)) := by rw [hG]; ring
    rw [h2, h1]
    field_simp
    ring
  have hG0 : 0 ≤ G := by positivity
  have hG1 : G ≤ (Real.sqrt T)⁻¹ := by
    rw [hG, Real.sqrt_div Real.pi_pos.le, div_eq_mul_inv, ← mul_assoc]
    refine mul_le_of_le_one_left (inv_nonneg.2 hs.le) ?_
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.two_le_pi]
  have hL0 := (line_pos T).le
  have hL1 := line_le hT0
  have hdiff : |walkLine T 0 - G| ≤ D / (T * Real.sqrt T) := line_gauss hT1
  have hsum : |walkLine T 0 + G| ≤ 2 * (Real.sqrt T)⁻¹ := by
    rw [abs_of_nonneg (add_nonneg hL0 hG0)]
    linarith
  have h0 : walkProb T 0 = walkLine T 0 * walkLine T 0 := by
    rw [walkProb_fourier, Prod.fst_zero, Prod.snd_zero]
  have e : walkProb T 0 - 1 / (4 * Real.pi) / T =
      (walkLine T 0 - G) * (walkLine T 0 + G) := by
    rw [h0, ← hG2]; ring
  rw [e, abs_mul]
  refine (mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have e2 : D / (T * Real.sqrt T) * (2 * (Real.sqrt T)⁻¹) =
      2 * D / (T * (Real.sqrt T * Real.sqrt T)) := by ring
  rw [e2, hss, sq]

/-- The supremum of the kernel on the plane, §9.2 [ss:density:2], and the positivity of the return
probability. -/
theorem walkProb_le : (∀ T : ℝ≥0, 0 < walkProb T 0) ∧ ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ≥0) (x : Plane),
    walkProb T x ≤ C / (1 + T) := by
  refine ⟨fun T => ?_, 2, two_pos, fun T x => ?_⟩
  · rw [walkProb_fourier, Prod.fst_zero, Prod.snd_zero]
    exact mul_pos (line_pos T) (line_pos T)
  have hT0 : (0 : ℝ) ≤ T := T.property
  rw [le_div_iff₀ (by linarith)]
  by_cases hT : (T : ℝ) < 1
  · have := walkLaw_prob T
    have h1 : walkProb T x ≤ 1 := by
      rw [walkProb, ← measureReal_def]; exact measureReal_le_one
    have h2 : 0 ≤ walkProb T x := ENNReal.toReal_nonneg
    nlinarith
  · have hT1 : (1 : ℝ) ≤ T := le_of_not_gt hT
    have hTp : (0 : ℝ) < T := by linarith
    have h1 : walkProb T x ≤ walkLine T 0 * walkLine T 0 := by
      rw [walkProb_fourier]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (line_abs _ _) (line_abs _ _) (abs_nonneg _) (line_pos _).le
    have h2 : walkLine T 0 * walkLine T 0 ≤ (T : ℝ)⁻¹ := by
      have h3 := mul_le_mul (line_le hTp) (line_le hTp) (line_pos _).le
        (inv_nonneg.2 (Real.sqrt_nonneg _))
      rwa [← mul_inv, Real.mul_self_sqrt hT0] at h3
    calc walkProb T x * (1 + T) ≤ (T : ℝ)⁻¹ * (2 * T) :=
          mul_le_mul (h1.trans h2) (by linarith) (by linarith) (inv_nonneg.2 hT0)
      _ = 2 := by field_simp

/-! ### The torus -/

/-- The mean against the frequencies `2πk/l`, `k < l`, is the sum over them. -/
private lemma torus_integral (l : ℕ) (g : ℝ → ℂ) :
    ∫ s, g s ∂(∑ k ∈ Finset.range l, Measure.dirac (2 * Real.pi * k / l)) =
      ∑ k ∈ Finset.range l, g (2 * Real.pi * k / l) := by
  rw [integral_finsetSum_measure fun k _ => integrable_dirac (by simp)]
  simp only [integral_dirac]

/-- The characters of the cycle of length `l` are orthogonal. -/
private lemma torus_orth {l : ℕ} (hl : 0 < l) (m : ℤ) :
    ∑ k ∈ Finset.range l, Complex.exp (Complex.I *
        (((2 * Real.pi * k / l : ℝ) : ℂ) * (m : ℂ))) =
      if (l : ℤ) ∣ m then (l : ℂ) else 0 := by
  have hlc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  set z := Complex.exp (2 * Real.pi * Complex.I * m / l) with hz
  have hterm : ∀ k : ℕ, Complex.exp (Complex.I *
      (((2 * Real.pi * k / l : ℝ) : ℂ) * (m : ℂ))) = z ^ k := fun k => by
    rw [hz, ← Complex.exp_natCast_mul]
    refine congrArg Complex.exp ?_
    push_cast
    ring
  simp only [hterm]
  split_ifs with h
  · obtain ⟨n, hn⟩ := h
    have hz1 : z = 1 := by
      rw [hz]
      refine Complex.exp_eq_one_iff.2 ⟨n, ?_⟩
      rw [hn]
      push_cast
      field_simp
    simp only [hz1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hz1 : z ≠ 1 := fun h1 => by
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hz.symm.trans h1)
      refine h ⟨n, ?_⟩
      have h2 : (m : ℂ) = (l : ℂ) * (n : ℂ) := by
        rw [div_eq_iff hlc] at hn
        refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
        rw [hn]; ring
      exact_mod_cast h2
    have hzl : z ^ l = 1 := by
      rw [hz, ← Complex.exp_natCast_mul]
      refine Complex.exp_eq_one_iff.2 ⟨m, ?_⟩
      field_simp
    rw [geom_sum_eq hz1, hzl, sub_self, zero_div]

/-- The sum of the symbol over the frequencies of the cycle of length `l`, §9.2 [ss:density:2]: at
most `1 + l T^{-1/2}`, by the Gaussian bound. -/
private lemma torus_sum_le {T : ℝ} (hT : 0 < T) {l : ℕ} (hl : 0 < l) :
    ∑ k ∈ Finset.range l, Real.exp (-(2 * T * (1 - Real.cos (2 * Real.pi * k / l)))) ≤
      1 + l * (Real.sqrt T)⁻¹ := by
  have hlr : (0 : ℝ) < l := Nat.cast_pos.2 hl
  set b : ℝ := 16 * T / (l : ℝ) ^ 2 with hb
  have hb0 : 0 < b := by positivity
  set f : ℝ → ℝ := fun x => Real.exp (-b * x ^ 2) with hf
  have hhalf : ∀ j : ℕ, 2 * j ≤ l →
      Real.exp (-(2 * T * (1 - Real.cos (2 * Real.pi * j / l)))) ≤ f j := fun j hj => by
    have hj' : (2 : ℝ) * j ≤ l := by exact_mod_cast hj
    have hθ : |2 * Real.pi * j / l| ≤ Real.pi := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hlr]
      nlinarith [Real.pi_pos]
    have h1 := mul_le_mul_of_nonneg_left (symbol_lower hθ) hT.le
    have e : b * (j : ℝ) ^ 2 = T * (4 / Real.pi ^ 2 * (2 * Real.pi * j / l) ^ 2) := by
      rw [hb]; field_simp; ring
    exact Real.exp_le_exp.2 (by linarith)
  have hterm : ∀ k ∈ Finset.range l,
      Real.exp (-(2 * T * (1 - Real.cos (2 * Real.pi * k / l)))) ≤
        f k + f ((l - k : ℕ) : ℝ) := by
    intro k hk
    have hkl : k ≤ l := (Finset.mem_range.1 hk).le
    by_cases h : 2 * k ≤ l
    · exact (hhalf k h).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have h1 := hhalf (l - k) (by omega)
      have e : Real.cos (2 * Real.pi * ((l - k : ℕ) : ℝ) / l) =
          Real.cos (2 * Real.pi * k / l) := by
        rw [← Real.cos_two_pi_sub (2 * Real.pi * k / l), Nat.cast_sub hkl]
        refine congrArg Real.cos ?_
        field_simp
      rw [e] at h1
      exact h1.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hrefl : ∑ k ∈ Finset.range l, f ((l - k : ℕ) : ℝ) =
      ∑ i ∈ Finset.range l, f ((i + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_range_reflect (fun i => f ((i + 1 : ℕ) : ℝ)) l]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkl := Finset.mem_range.1 hk
    have e : l - 1 - k + 1 = l - k := by omega
    rw [e]
  have hfirst : ∑ k ∈ Finset.range l, f k ≤ 1 + ∑ i ∈ Finset.range l, f ((i + 1 : ℕ) : ℝ) := by
    have h1 : ∑ k ∈ Finset.range l, f k ≤ ∑ k ∈ Finset.range (l + 1), f k := by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    have h2 : f ((0 : ℕ) : ℝ) = 1 := by
      simp only [hf, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Real.exp_zero]
    rw [Finset.sum_range_succ', h2, add_comm] at h1
    exact h1
  have hint : ∑ i ∈ Finset.range l, f ((i + 1 : ℕ) : ℝ) ≤ Real.sqrt (Real.pi / b) / 2 := by
    have hanti : AntitoneOn f (Set.Icc 0 (0 + (l : ℝ))) := fun x hx y _ hxy => by
      have h1 := pow_le_pow_left₀ hx.1 hxy 2
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left h1 (by linarith))
    have h1 := hanti.sum_le_integral
    simp only [zero_add] at h1
    refine h1.trans ?_
    rw [intervalIntegral.integral_of_le hlr.le, ← integral_gaussian_Ioi]
    exact setIntegral_mono_set (integrable_exp_neg_mul_sq hb0).integrableOn
      (ae_of_all _ fun _ => (Real.exp_pos _).le) (ae_of_all _ Set.Ioc_subset_Ioi_self)
  have hsqrt : Real.sqrt (Real.pi / b) ≤ l * (Real.sqrt T)⁻¹ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e1 : Real.pi / b = (l : ℝ) ^ 2 * T⁻¹ * (Real.pi / 16) := by
      rw [hb]; field_simp
    have e2 : ((l : ℝ) * (Real.sqrt T)⁻¹) ^ 2 = (l : ℝ) ^ 2 * T⁻¹ * 1 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hT.le, mul_one]
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.pi_le_four]) (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, hrefl]
  linarith

/-- The supremum of the kernel on a torus, `C (T⁻¹ + l⁻²)`, §9.2 [ss:density:2]. -/
theorem walkReturn_le : ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ≥0) (l : ℕ) (hl : 0 < l) (y : Plane), 0 < T →
    walkLaw T {w | (Space.torus l hl).same (walkPos T w T) y} ≤
      ENNReal.ofReal (C * ((T : ℝ)⁻¹ + ((l : ℝ) ^ 2)⁻¹)) := by
  refine ⟨2, two_pos, fun T l hl y hT => ?_⟩
  have := walkLaw_prob T
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hlr : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have h := freq_mean T y (∑ k ∈ Finset.range l, Measure.dirac (2 * Real.pi * k / l))
  simp only [torus_integral, torus_orth hl] at h
  set E := {w | (Space.torus l hl).same (walkPos T w T) y} with hEdef
  have hmem : ∀ w, w ∈ E ↔
      (l : ℤ) ∣ (walkPos T w T).1 - y.1 ∧ (l : ℤ) ∣ (walkPos T w T).2 - y.2 := fun w => by
    have h1 : w ∈ E ↔ ((walkPos T w T).1 : ZMod l) = (y.1 : ZMod l) ∧
        ((walkPos T w T).2 : ZMod l) = (y.2 : ZMod l) := by
      rw [hEdef, Set.mem_ofPred_eq, Space.same]
    rw [h1, ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_eq_intCast_iff_dvd_sub,
      dvd_sub_comm, dvd_sub_comm (b := (walkPos T w T).2)]
  have hE : MeasurableSet E :=
    (walk_measurable Space.plane T).1 T
      (Set.to_countable {z : Plane | (Space.torus l hl).same z y}).measurableSet
  have hl2 : ∀ w : WalkSample,
      (if (l : ℤ) ∣ (walkPos T w T).1 - y.1 then (l : ℂ) else 0) *
        (if (l : ℤ) ∣ (walkPos T w T).2 - y.2 then (l : ℂ) else 0) =
      E.indicator (fun _ => (((l : ℝ) ^ 2 : ℝ) : ℂ)) w := fun w => by
    by_cases hw : w ∈ E
    · have h1 := (hmem w).1 hw
      rw [Set.indicator_of_mem hw, ite_eq_left h1.1, ite_eq_left h1.2]
      push_cast
      ring
    · rw [Set.indicator_of_notMem hw]
      rcases not_and_or.1 (mt (hmem w).2 hw) with h1 | h1
      · rw [ite_eq_right h1, zero_mul]
      · rw [ite_eq_right h1, mul_zero]
  simp only [hl2] at h
  rw [integral_indicator_const _ hE, Complex.real_smul, ← Complex.ofReal_mul] at h
  set S := ∑ k ∈ Finset.range l,
    Real.exp (-(2 * T * (1 - Real.cos (2 * Real.pi * k / l)))) with hS
  have hnorm : ∀ n : ℤ, ‖∑ k ∈ Finset.range l,
      Complex.exp (-(Complex.I * (((2 * Real.pi * k / l : ℝ) : ℂ) * (n : ℂ)))) *
        (Real.exp (-(2 * T * (1 - Real.cos (2 * Real.pi * k / l)))) : ℂ)‖ ≤ S := fun n => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
    have e : -(Complex.I * (((2 * Real.pi * k / l : ℝ) : ℂ) * (n : ℂ))) =
        Complex.I * (((2 * Real.pi * k / l : ℝ) : ℂ) * ((-n : ℤ) : ℂ)) := by
      push_cast; ring
    rw [norm_mul, e, phase_norm, one_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hPS : (walkLaw T).real E * (l : ℝ) ^ 2 ≤ S * S := by
    have h1 := congrArg (fun z : ℂ => ‖z‖) h
    simp only [norm_mul (∑ k ∈ Finset.range l, _)] at h1
    rw [Complex.norm_of_nonneg (mul_nonneg measureReal_nonneg (by positivity))] at h1
    rw [h1]
    exact mul_le_mul (hnorm _) (hnorm _) (norm_nonneg _) hS0
  have hSle : S ≤ 1 + l * (Real.sqrt T)⁻¹ := torus_sum_le hTr hl
  have hu2 : (Real.sqrt T)⁻¹ ^ 2 = (T : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hTr.le]
  have hfinal : (walkLaw T).real E ≤ 2 * ((T : ℝ)⁻¹ + ((l : ℝ) ^ 2)⁻¹) := by
    have h1 : (walkLaw T).real E * (l : ℝ) ^ 2 ≤ (1 + l * (Real.sqrt T)⁻¹) ^ 2 := by
      rw [sq (1 + (l : ℝ) * (Real.sqrt T)⁻¹)]
      exact hPS.trans (mul_le_mul hSle hSle hS0 (hS0.trans hSle))
    have h2 : (1 + (l : ℝ) * (Real.sqrt T)⁻¹) ^ 2 ≤
        2 * ((T : ℝ)⁻¹ + ((l : ℝ) ^ 2)⁻¹) * (l : ℝ) ^ 2 := by
      have e : 2 * ((T : ℝ)⁻¹ + ((l : ℝ) ^ 2)⁻¹) * (l : ℝ) ^ 2 =
          2 * (1 + ((l : ℝ) * (Real.sqrt T)⁻¹) ^ 2) := by
        rw [mul_pow, hu2]; field_simp; ring
      rw [e]
      nlinarith [sq_nonneg (1 - (l : ℝ) * (Real.sqrt T)⁻¹)]
    exact le_of_mul_le_mul_right (h1.trans h2) (by positivity)
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (by positivity)).2 hfinal

/-! ### The ratio of return probabilities -/

/-- `p_{T-r}/p_T = 1 + O((1 + r)/T)` for `r ≤ T/2`, §9.3 [ss:density:3]. -/
theorem walkProb_ratio : ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧ ∀ T r : ℝ≥0, T₀ ≤ T → r ≤ T / 2 →
    |walkProb (T - r) 0 / walkProb T 0 - 1| ≤ C * (1 + r) / T := by
  obtain ⟨C₀, hC₀, h⟩ := walkProb_zero
  set a : ℝ := 1 / (4 * Real.pi) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨4 + 10 * C₀ / a, max 2 (2 * C₀ / a), by positivity,
    le_trans one_le_two (le_max_left _ _), fun T r hT hr => ?_⟩
  have hT2 : (2 : ℝ) ≤ T := (le_max_left _ _).trans hT
  have hTC : 2 * C₀ / a ≤ T := (le_max_right _ _).trans hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hr' : (r : ℝ) ≤ T / 2 := by
    have := NNReal.coe_le_coe.2 hr
    simpa using this
  have hr0 : (0 : ℝ) ≤ r := r.property
  have hrT : r ≤ T := NNReal.coe_le_coe.1 (by linarith)
  have hsub : ((T - r : ℝ≥0) : ℝ) = T - r := NNReal.coe_sub hrT
  set s : ℝ := T - r with hs
  have hs2 : (T : ℝ) / 2 ≤ s := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  have h1 : |walkProb (T - r) 0 - a / s| ≤ C₀ / s ^ 2 := by
    have h2 := h (T - r) (NNReal.coe_le_coe.1 (by rw [NNReal.coe_one, hsub]; linarith))
    rwa [hsub] at h2
  have h2 : |walkProb T 0 - a / T| ≤ C₀ / (T : ℝ) ^ 2 :=
    h T (NNReal.coe_le_coe.1 (by rw [NNReal.coe_one]; linarith))
  set p := walkProb (T - r) 0
  set q := walkProb T 0
  have hqlow : a / (2 * T) ≤ q := by
    have h3 : C₀ / (T : ℝ) ^ 2 ≤ a / (2 * T) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 := (div_le_iff₀ ha0).1 hTC
      nlinarith
    have h5 := (abs_le.1 h2).1
    have e : a / (T : ℝ) = a / (2 * T) + a / (2 * T) := by field_simp; ring
    linarith
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hqlow
  have hs4 : (T : ℝ) ^ 2 ≤ 4 * s ^ 2 := by nlinarith
  have b1 : C₀ / s ^ 2 ≤ 4 * C₀ / (T : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs4 hC₀.le]
  have b2 : |a / s - a / T| ≤ 2 * a * r / (T : ℝ) ^ 2 := by
    have e : a / s - a / T = a * r / (s * T) := by
      rw [div_sub_div _ _ hs0.ne' hT0.ne', hs]; ring
    rw [e, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (T : ℝ) ≤ 2 * s := by linarith
    have h4 : 0 ≤ a * r * T := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h4]
  have hnum : |p - q| ≤ (2 * a * r + 5 * C₀) / (T : ℝ) ^ 2 := by
    have h3 : |p - q| ≤ |p - a / s| + |a / s - a / T| + |q - a / T| := by
      rw [abs_sub_comm q]
      have h4 := abs_sub_le p (a / s) q
      have h5 := abs_sub_le (a / s) (a / T) q
      linarith
    have e : (2 * a * r + 5 * C₀) / (T : ℝ) ^ 2 =
        4 * C₀ / (T : ℝ) ^ 2 + 2 * a * r / (T : ℝ) ^ 2 + C₀ / (T : ℝ) ^ 2 := by ring
    rw [e]
    linarith
  have e1 : p / q - 1 = (p - q) / q := by rw [sub_div, div_self hq0.ne']
  rw [e1, abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
  refine hnum.trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hqlow (by positivity :
      (0 : ℝ) ≤ (4 + 10 * C₀ / a) * (1 + r) / T)))
  have e2 : (4 + 10 * C₀ / a) * (1 + r) / T * (a / (2 * T)) =
      (2 * a * (1 + r) + 5 * C₀ * (1 + r)) / (T : ℝ) ^ 2 := by
    field_simp
    ring
  rw [e2]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h3 : 0 ≤ C₀ * r := mul_nonneg hC₀.le hr0
  nlinarith

end AndersonEdge
