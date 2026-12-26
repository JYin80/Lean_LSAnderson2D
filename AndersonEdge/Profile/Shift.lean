module

public import AndersonEdge.Profile.Jumps
public import AndersonEdge.Profile.Laplace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# The law `Z`

Existence, uniqueness and the modulus of the characteristic function of the law with transform
`e^{at log t}`, `a = 1/(4π)`, §9.3 [ss:density:3].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- `∫₀^∞ s e^{-xs} ds = x⁻²` for `x > 0`. -/
private lemma shift_inv_sq {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s : ℝ => s * Real.exp (-(x * s))) (Set.Ioi 0) ∧
      ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(x * s)) = (x ^ 2)⁻¹ := by
  have hG : Real.Gamma 2 = 1 := by
    have h1 := Real.Gamma_nat_eq_factorial 1
    rwa [Nat.cast_one, one_add_one_eq_two, Nat.factorial_one, Nat.cast_one] at h1
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := x) two_pos hx
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, hG, mul_one,
    one_div, inv_pow] at h
  have h0 : (x ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hx.ne')
  exact ⟨Integrable.of_integral_ne_zero (h ▸ h0), h⟩

/-- `∫₀^∞ (1 - cos x) e^{-sx} dx = 1/s - s/(1+s²)` for `s > 0`. -/
private lemma shift_cos_laplace {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => (1 - Real.cos x) * Real.exp (-(s * x))) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.cos x) * Real.exp (-(s * x)) =
        s⁻¹ - s / (1 + s ^ 2) := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = -(s : ℂ) + Complex.I := ⟨_, rfl⟩
  have hcr : c.re < 0 := by simp [hc, hs]
  have hre : ∀ x : ℝ, (Complex.exp (c * x)).re = Real.cos x * Real.exp (-(s * x)) := fun x => by
    rw [Complex.exp_re, mul_comm (Real.cos x)]
    simp [hc]
  have hC := integrableOn_exp_mul_complex_Ioi hcr 0
  have hCre : IntegrableOn (fun x : ℝ => Real.cos x * Real.exp (-(s * x))) (Set.Ioi 0) :=
    hC.re.congr (ae_of_all _ hre)
  have hE : IntegrableOn (fun x : ℝ => Real.exp (-(s * x))) (Set.Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.2 hs) 0
  have vE : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(s * x)) = s⁻¹ := by
    have h := integral_exp_mul_Ioi (neg_lt_zero.2 hs) 0
    simp only [neg_mul] at h
    rw [h, mul_zero, neg_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  have vC : ∫ x in Set.Ioi (0 : ℝ), Real.cos x * Real.exp (-(s * x)) = s / (1 + s ^ 2) := by
    have h := integral_re hC
    simp only [RCLike.re_to_complex, hre] at h
    rw [h, integral_exp_mul_complex_Ioi hcr, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      Complex.div_re, Complex.normSq_apply]
    simp [hc]
    ring
  have e : ∀ x : ℝ, (1 - Real.cos x) * Real.exp (-(s * x)) =
      Real.exp (-(s * x)) - Real.cos x * Real.exp (-(s * x)) := fun x => by ring
  simp only [e]
  refine ⟨hE.sub hCre, ?_⟩
  rw [integral_sub hE hCre, vE, vC]

/-- `∫₀^∞ (1 - cos x) x⁻² dx = π/2`, §9.3 [ss:density:3]. -/
theorem one_sub_cos_integral :
    IntegrableOn (fun x : ℝ => (1 - Real.cos x) / x ^ 2) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.cos x) / x ^ 2 = Real.pi / 2 := by
  have hc : ∀ x : ℝ, 0 ≤ 1 - Real.cos x := fun x => sub_nonneg.2 (Real.cos_le_one x)
  have hnn : ∀ x : ℝ, 0 ≤ (1 - Real.cos x) / x ^ 2 := fun x => div_nonneg (hc x) (sq_nonneg x)
  have hm : Measurable fun x : ℝ => (1 - Real.cos x) / x ^ 2 := by fun_prop
  have hx : Set.EqOn (fun x : ℝ => ENNReal.ofReal ((1 - Real.cos x) / x ^ 2))
      (fun x => ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - Real.cos x) * (s * Real.exp (-(x * s))))) (Set.Ioi 0) := by
    intro x hx
    have h1 := shift_inv_sq hx
    simp only
    rw [← ofReal_integral_eq_lintegral_ofReal (h1.1.const_mul _)]
    · rw [integral_const_mul, h1.2, div_eq_mul_inv]
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_)
      exact mul_nonneg (hc x) (mul_nonneg (le_of_lt hs) (Real.exp_pos _).le)
  have hs : Set.EqOn (fun s : ℝ => ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - Real.cos x) * (s * Real.exp (-(x * s)))))
      (fun s => ENNReal.ofReal ((1 + s ^ 2)⁻¹)) (Set.Ioi 0) := by
    intro s hs
    have hs0 : 0 < s := hs
    have h1 := shift_cos_laplace hs0
    have e : ∀ x : ℝ, (1 - Real.cos x) * (s * Real.exp (-(x * s))) =
        s * ((1 - Real.cos x) * Real.exp (-(s * x))) := fun x => by
      rw [mul_comm x s]; ring
    simp only [e]
    rw [← ofReal_integral_eq_lintegral_ofReal (h1.1.const_mul s)]
    · rw [integral_const_mul, h1.2]
      refine congrArg ENNReal.ofReal ?_
      have h2 : 1 + s ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    · exact ae_of_all _ fun x => mul_nonneg hs0.le (mul_nonneg (hc x) (Real.exp_pos _).le)
  have key : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.cos x) / x ^ 2) =
      ENNReal.ofReal (Real.pi / 2) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hx, lintegral_lintegral_swap (by fun_prop),
      setLIntegral_congr_fun measurableSet_Ioi hs,
      ← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq.integrableOn
        (ae_of_all _ fun s => by positivity),
      integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (ae_of_all _ hnn)).1
    (key ▸ ENNReal.ofReal_ne_top), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hm.aestronglyMeasurable, key,
    ENNReal.toReal_ofReal (by positivity)]

/-- Integrals over `(ε, ∞)` tend to the integral over `(0, ∞)` as `ε → 0+`. -/
private lemma shift_tendsto_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : IntegrableOn f (Set.Ioi 0)) :
    Tendsto (fun ε : ℝ => ∫ x in Set.Ioi ε, f x) (𝓝[>] 0) (𝓝 (∫ x in Set.Ioi (0 : ℝ), f x)) := by
  have h : Tendsto (fun ε : ℝ => ∫ x in Set.Ioi (0 : ℝ), (Set.Ioi ε).indicator f x) (𝓝[>] 0)
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
      (Eventually.of_forall fun ε => hf.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun ε => ae_of_all _ fun x => norm_indicator_le_norm_self _ _)
      hf.norm ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx)] with ε hε
    exact (Set.indicator_of_mem (Set.mem_Ioi.2 hε) f).symm
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right (le_of_lt hε)]

/-- The characteristic functions of the truncated jumps converge, as `ε → 0+`, to a function which
is continuous at `0` and has modulus `e^{-|θ|/8}`, §9.3 [ss:density:3]. -/
private lemma shift_exponent : ∃ Φ : ℝ → ℂ, ContinuousAt Φ 0 ∧
    (∀ θ : ℝ, Tendsto (fun ε : ℝ => charFun (jumpApprox ε) θ) (𝓝[>] 0) (𝓝 (Φ θ))) ∧
    ∀ θ : ℝ, ‖Φ θ‖ = Real.exp (-(|θ| / 8)) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ → ℂ, g = fun θ x =>
      (Complex.exp ((θ * x : ℝ) * Complex.I) - 1 -
        if x ≤ 1 then ((θ * x : ℝ) : ℂ) * Complex.I else 0) / ((x ^ 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hgi : ∀ θ, IntegrableOn (g θ) (Set.Ioi 0) := fun θ => by
    rw [hg]
    exact (jump_integrable 0 le_rfl θ).2
  refine ⟨fun θ => Complex.exp (((1 / (4 * Real.pi) : ℝ) : ℂ) *
    ((∫ x in Set.Ioi (0 : ℝ), g θ x) + ((θ * jumpDrift : ℝ) : ℂ) * Complex.I)),
    ?_, fun θ => ?_, fun θ => ?_⟩
  · refine Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (ContinuousAt.add ?_ (by fun_prop)))
    refine continuousAt_of_dominated (bound := fun x => if x ≤ 1 then 1 else 2 * x ^ (-2 : ℝ))
      (Eventually.of_forall fun θ => (hgi θ).aestronglyMeasurable) ?_ ?_ ?_
    · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with θ hθ
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hθ
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
      have hx0 : 0 < x := hx
      simp only [hg]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg x),
        div_le_iff₀ (by positivity)]
      split_ifs with h
      · have hn : ‖((θ * x : ℝ) : ℂ) * Complex.I‖ = |θ| * x := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos hx0]
        have hle : |θ| * x ≤ x := mul_le_of_le_one_left hx0.le hθ
        refine (Complex.norm_exp_sub_one_sub_id_le (hn ▸ hle.trans h)).trans ?_
        rw [hn, one_mul]
        exact pow_le_pow_left₀ (by positivity) hle 2
      · have h2 : 2 * x ^ (-2 : ℝ) * x ^ 2 = 2 := by
          rw [Real.rpow_neg hx0.le, Real.rpow_two, inv_mul_cancel_right₀ (pow_ne_zero 2 hx0.ne')]
        rw [sub_zero, h2]
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_exp_ofReal_mul_I, norm_one, one_add_one_eq_two]
    · rw [← IntegrableOn, ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
      refine IntegrableOn.union ?_ ?_
      · refine (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).congr_fun
          (fun x hx => ?_) measurableSet_Ioc
        simp only [ite_eq_left hx.2]
      · have h : IntegrableOn (fun x : ℝ => 2 * x ^ (-2 : ℝ)) (Set.Ioi 1) :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul 2
        refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
        simp only [ite_eq_right (not_le.2 (show (1 : ℝ) < x from hx))]
    · refine ae_of_all _ fun x => ?_
      simp only [hg]
      split_ifs <;> fun_prop
  · have h1 := (Complex.continuous_exp.tendsto _).comp (((shift_tendsto_Ioi (hgi θ)).add_const
      (((θ * jumpDrift : ℝ) : ℂ) * Complex.I)).const_mul (((1 / (4 * Real.pi) : ℝ) : ℂ)))
    refine h1.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
    rw [Function.comp_apply, jumpApprox_charFun hε.1 hε.2 θ, hg]
  · have hre : Set.EqOn (fun x => (g θ x).re)
        (fun x => -((1 - Real.cos (|θ| * x)) / x ^ 2)) (Set.Ioi 0) := by
      intro x hx
      have h0 : (if x ≤ 1 then ((θ * x : ℝ) : ℂ) * Complex.I else 0).re = 0 := by
        split_ifs <;> simp
      have hcos : Real.cos (θ * x) = Real.cos (|θ| * x) := by
        rw [← Real.cos_abs (θ * x), abs_mul, abs_of_pos (show 0 < x from hx)]
      simp only [hg]
      rw [Complex.div_ofReal_re, Complex.sub_re, Complex.sub_re, h0,
        Complex.exp_ofReal_mul_I_re, Complex.one_re, hcos]
      ring
    have hval : ∫ x in Set.Ioi (0 : ℝ), (1 - Real.cos (|θ| * x)) / x ^ 2 =
        |θ| * (Real.pi / 2) := by
      rcases eq_or_ne θ 0 with rfl | hθ
      · simp
      have ha : 0 < |θ| := abs_pos.2 hθ
      have e : ∀ x : ℝ, (1 - Real.cos (|θ| * x)) / x ^ 2 =
          |θ| ^ 2 * ((1 - Real.cos (|θ| * x)) / (|θ| * x) ^ 2) := fun x => by
        rw [mul_pow, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 ha.ne')]
      simp only [e]
      rw [integral_const_mul, integral_comp_mul_left_Ioi
        (fun y => (1 - Real.cos y) / y ^ 2) 0 ha, mul_zero, one_sub_cos_integral.2, smul_eq_mul,
        sq, mul_assoc, mul_inv_cancel_left₀ ha.ne']
    have hI : (∫ x in Set.Ioi (0 : ℝ), g θ x).re = -(|θ| * (Real.pi / 2)) := by
      have h := integral_re (hgi θ)
      simp only [RCLike.re_to_complex] at h
      rw [← h, setIntegral_congr_fun measurableSet_Ioi hre, integral_neg, hval]
    rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.add_re, hI, Complex.re_ofReal_mul,
      Complex.I_re, mul_zero, add_zero]
    refine congrArg Real.exp ?_
    field_simp
    ring

/-- The exponential transform of a weak limit of probability laws, from the convergence of the
transforms at `t` and at `2t`. -/
private lemma shift_limit_transform {μ : ℕ → ProbabilityMeasure ℝ} {Z : ProbabilityMeasure ℝ}
    (hlim : Tendsto μ atTop (𝓝 Z)) {t L L' : ℝ}
    (hi : ∀ n, Integrable (fun z => Real.exp (-(t * z))) (μ n : Measure ℝ))
    (hi' : ∀ n, Integrable (fun z => Real.exp (-(2 * t * z))) (μ n : Measure ℝ))
    (h1 : Tendsto (fun n => ∫ z, Real.exp (-(t * z)) ∂(μ n : Measure ℝ)) atTop (𝓝 L))
    (h2 : Tendsto (fun n => ∫ z, Real.exp (-(2 * t * z)) ∂(μ n : Measure ℝ)) atTop (𝓝 L')) :
    Integrable (fun z => Real.exp (-(t * z))) (Z : Measure ℝ) ∧
      ∫ z, Real.exp (-(t * z)) ∂(Z : Measure ℝ) = L := by
  have hm : Measurable fun z : ℝ => Real.exp (-(t * z)) := by fun_prop
  have hb : ∀ (M : ℕ) (z : ℝ), ‖min (Real.exp (-(t * z))) M‖ ≤ (M : ℝ) := fun M z => by
    rw [Real.norm_of_nonneg (le_min (Real.exp_pos _).le (Nat.cast_nonneg M))]
    exact min_le_right _ _
  have hfint : ∀ (M : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν],
      Integrable (fun z => min (Real.exp (-(t * z))) (M : ℝ)) ν := fun M ν _ =>
    Integrable.of_bound (hm.min measurable_const).aestronglyMeasurable M (ae_of_all _ (hb M))
  have hfm : ∀ M : ℕ, Tendsto (fun n => ∫ z, min (Real.exp (-(t * z))) M ∂(μ n : Measure ℝ))
      atTop (𝓝 (∫ z, min (Real.exp (-(t * z))) M ∂(Z : Measure ℝ))) := fun M =>
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim
      (BoundedContinuousFunction.ofNormedAddCommGroup
        (fun z => min (Real.exp (-(t * z))) M) (by fun_prop) M (hb M))
  have hfZ : ∀ M : ℕ, ∫ z, min (Real.exp (-(t * z))) M ∂(Z : Measure ℝ) ≤ L := fun M =>
    le_of_tendsto_of_tendsto' (hfm M) h1 fun n =>
      integral_mono (hfint M _) (hi n) fun z => min_le_left _ _
  have hL : ∫⁻ z, ENNReal.ofReal (Real.exp (-(t * z))) ∂(Z : Measure ℝ) ≤ ENNReal.ofReal L := by
    have hsup : ∀ z : ℝ, ENNReal.ofReal (Real.exp (-(t * z))) =
        ⨆ M : ℕ, ENNReal.ofReal (min (Real.exp (-(t * z))) M) := fun z => by
      refine le_antisymm ?_ (iSup_le fun M => ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp (-(t * z)))
      exact le_iSup_of_le M (by rw [min_eq_left hM])
    simp only [hsup]
    rw [lintegral_iSup (fun M => (hm.min measurable_const).ennreal_ofReal)
      fun M M' h z => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.2 h))]
    refine iSup_le fun M => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hfint M _)
      (ae_of_all _ fun z => le_min (Real.exp_pos _).le (Nat.cast_nonneg M))]
    exact ENNReal.ofReal_le_ofReal (hfZ M)
  have hZi : Integrable (fun z => Real.exp (-(t * z))) (Z : Measure ℝ) :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (ae_of_all _ fun z => (Real.exp_pos _).le)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL)
  have hL0 : 0 ≤ L := ge_of_tendsto' h1 fun n => integral_nonneg fun z => (Real.exp_pos _).le
  refine ⟨hZi, le_antisymm ?_ ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => (Real.exp_pos _).le)
      hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hL0 hL
  have hge : ∀ M : ℕ,
      L ≤ (∫ z, Real.exp (-(t * z)) ∂(Z : Measure ℝ)) + L' * (1 / ((M : ℝ) + 1)) := by
    intro M
    have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hpt : ∀ z : ℝ, Real.exp (-(t * z)) ≤ min (Real.exp (-(t * z))) ((M + 1 : ℕ) : ℝ) +
        Real.exp (-(2 * t * z)) * (1 / ((M : ℝ) + 1)) := fun z => by
      rw [Nat.cast_add_one]
      rcases le_total (Real.exp (-(t * z))) ((M : ℝ) + 1) with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
      · have h3 : Real.exp (-(2 * t * z)) = Real.exp (-(t * z)) * Real.exp (-(t * z)) := by
          rw [← Real.exp_add]
          refine congrArg Real.exp ?_
          ring
        have h4 : Real.exp (-(t * z)) ≤ Real.exp (-(2 * t * z)) * (1 / ((M : ℝ) + 1)) := by
          rw [h3, mul_one_div, le_div_iff₀ hM]
          exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
        exact h4.trans (le_add_of_nonneg_left (le_min (Real.exp_pos _).le hM.le))
    have h5 : L ≤ (∫ z, min (Real.exp (-(t * z))) ((M + 1 : ℕ) : ℝ) ∂(Z : Measure ℝ)) +
        L' * (1 / ((M : ℝ) + 1)) := by
      refine le_of_tendsto_of_tendsto' h1 ((hfm (M + 1)).add (h2.mul_const _)) fun n => ?_
      rw [← integral_mul_const, ← integral_add (hfint _ _) ((hi' n).mul_const _)]
      exact integral_mono (hi n) ((hfint _ _).add ((hi' n).mul_const _)) hpt
    exact h5.trans (add_le_add (integral_mono (hfint _ _) hZi fun z => min_le_left _ _) le_rfl)
  have h0 : Tendsto (fun M : ℕ => (∫ z, Real.exp (-(t * z)) ∂(Z : Measure ℝ)) +
      L' * (1 / ((M : ℝ) + 1))) atTop (𝓝 (∫ z, Real.exp (-(t * z)) ∂(Z : Measure ℝ))) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul L').const_add
      (∫ z, Real.exp (-(t * z)) ∂(Z : Measure ℝ))
  exact ge_of_tendsto' h0 hge

/-- The truncated jumps converge weakly to a law with the transform `e^{at log t}`,
§9.3 [ss:density:3]. -/
theorem shiftLaw_exists : ∃ Z : ProbabilityMeasure ℝ, IsShiftLaw Z ∧ ∀ θ : ℝ,
    Tendsto (fun ε : ℝ => charFun (jumpApprox ε) θ) (𝓝[>] 0) (𝓝 (charFun (Z : Measure ℝ) θ)) := by
  obtain ⟨Φ, hΦ0, hΦ, -⟩ := shift_exponent
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun n : ℕ => 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have he0 : ∀ n, 0 < e n := fun n => by rw [he]; positivity
  have he1 : ∀ n, e n ≤ 1 := fun n => by
    rw [he]
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have het : Tendsto e atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall he0)
    rw [he]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → ProbabilityMeasure ℝ, ∀ n, (μ n : Measure ℝ) = jumpApprox (e n) :=
    ⟨fun n => ⟨jumpApprox (e n), (jumpApprox_prob (he0 n) 0).2⟩, fun n => by
      rw [ProbabilityMeasure.coe_mk]⟩
  have hchar : ∀ θ : ℝ, Tendsto (fun n => charFun (μ n : Measure ℝ) θ) atTop (𝓝 (Φ θ)) :=
    fun θ => ((hΦ θ).comp het).congr fun n => by rw [Function.comp_apply, hμ]
  have htight : IsTightMeasureSet (Set.range fun n => (μ n : Measure ℝ)) :=
    isTightMeasureSet_of_tendsto_charFun hΦ0 hchar
  have hK : IsCompact (closure (Set.range μ)) := by
    refine isCompact_closure_of_isTightMeasureSet (htight.subset ?_)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨Z, -, φ, hφ, hZ⟩ := hK.tendsto_subseq fun n => subset_closure (Set.mem_range_self n)
  have hZΦ : ∀ θ : ℝ, charFun (Z : Measure ℝ) θ = Φ θ := fun θ =>
    tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hZ θ)
      ((hchar θ).comp hφ.tendsto_atTop)
  have hlim : Tendsto μ atTop (𝓝 Z) :=
    ProbabilityMeasure.tendsto_of_tendsto_charFun fun θ => by
      rw [hZΦ]
      exact hchar θ
  have hlap : ∀ t : ℝ, 0 < t →
      (∀ n, Integrable (fun z => Real.exp (-(t * z))) (μ n : Measure ℝ)) ∧
      Tendsto (fun n => ∫ z, Real.exp (-(t * z)) ∂(μ n : Measure ℝ)) atTop
        (𝓝 (Real.exp (1 / (4 * Real.pi) * t * Real.log t))) := by
    intro t ht
    refine ⟨fun n => by rw [hμ]; exact (jumpApprox_laplace (he0 n) (he1 n) ht).1, ?_⟩
    have h1 := (Real.continuous_exp.tendsto _).comp
      (((shift_tendsto_Ioi (jump_integrable t ht.le 0).1).sub_const
        (t * jumpDrift)).const_mul (1 / (4 * Real.pi)))
    rw [jump_exponent ht, ← mul_assoc] at h1
    refine (h1.comp het).congr fun n => ?_
    rw [hμ, (jumpApprox_laplace (he0 n) (he1 n) ht).2, Function.comp_apply, Function.comp_apply]
  refine ⟨Z, fun t ht => ?_, fun θ => ?_⟩
  · have h1 := hlap t ht
    have h2 := hlap (2 * t) (mul_pos two_pos ht)
    simp only [neg_mul]
    exact shift_limit_transform hlim h1.1 h2.1 h1.2 h2.2
  · rw [hZΦ]
    exact hΦ θ

/-- The law is determined by its transform. -/
theorem shiftLaw_unique {Z Z' : ProbabilityMeasure ℝ} (hZ : IsShiftLaw Z) (hZ' : IsShiftLaw Z') :
    Z = Z' := by
  have key : ∀ {Y : ProbabilityMeasure ℝ}, IsShiftLaw Y → ∀ s : ℝ, s < 0 →
      ∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂(Y : Measure ℝ) =
        ENNReal.ofReal (Real.exp (1 / (4 * Real.pi) * -s * Real.log (-s))) := fun h s hs => by
    obtain ⟨h1, h2⟩ := h (-s) (neg_pos.2 hs)
    simp only [neg_neg] at h1 h2
    rw [← h2, ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  have h : (Z : Measure ℝ) = (Z' : Measure ℝ) := by
    refine measure_ext_of_laplace (show (-1 : ℝ) < 0 by norm_num) fun s _ hs => ?_
    rw [key hZ s hs]
    exact ⟨ENNReal.ofReal_ne_top, (key hZ' s hs).symm⟩
  exact ProbabilityMeasure.toMeasure_injective h

/-- The characteristic function has modulus `e^{-πa|θ|/2} = e^{-|θ|/8}`, §9.3 [ss:density:3]. -/
theorem shiftLaw_charFun {Z : ProbabilityMeasure ℝ} (hZ : IsShiftLaw Z) (θ : ℝ) :
    ‖charFun (Z : Measure ℝ) θ‖ = Real.exp (-(|θ| / 8)) := by
  obtain ⟨Z', hZ', h⟩ := shiftLaw_exists
  obtain ⟨Φ, -, hΦ, hn⟩ := shift_exponent
  rw [shiftLaw_unique hZ hZ', tendsto_nhds_unique (h θ) (hΦ θ), hn]

end AndersonEdge
