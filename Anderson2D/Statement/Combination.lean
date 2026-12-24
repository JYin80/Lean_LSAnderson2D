module

public import Anderson2D.MainDefs
public import Anderson2D.Model.Finite
public import Anderson2D.Spectral.Measurable
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Theorem 1 and its parts

Each finite target and the plane target is an instance of `BulkTheorem`, the statement of
Theorem 1 [thm:bulk] with one set of constants; the fractional-moment and variation clauses
weaken as the rate decreases and the constants increase.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D

/-- Each target is an instance of Theorem 1 [thm:bulk]. -/
theorem targets_of_bulkTheorem (h : BulkTheorem) :
    FractionalTarget ∧ TorusVariationTarget ∧ TorusCountTarget ∧ PlaneTarget := by
  refine ⟨fun κ hκ hκ4 => ?_, fun κ hκ hκ4 => ?_, fun κ a B hκ hκ4 ha hB => ?_,
    fun κ a hκ hκ4 ha => ?_⟩
  · obtain ⟨_, _, c, C, C₀, M₀, -, -, hc, hC, hC₀, hM₀, hM⟩ := h κ 1 1 hκ hκ4 one_pos one_pos
    exact ⟨c, C, C₀, M₀, hc, hC, hC₀, hM₀, fun M hM' v hv l _ x y => (hM M hM').2.1 v hv l x y⟩
  · obtain ⟨_, _, c, C, C₀, M₀, -, -, hc, hC, hC₀, hM₀, hM⟩ := h κ 1 1 hκ hκ4 one_pos one_pos
    exact ⟨c, C, C₀, M₀, hc, hC, hC₀, hM₀, fun M hM' l _ x y J hJ hJκ =>
      (hM M hM').2.2.1 l x y J hJ hJκ⟩
  · obtain ⟨cLow, cHigh, c, C, _, M₀, hl, hlh, hc, hC, -, hM₀, hM⟩ := h κ a B hκ hκ4 ha hB
    exact ⟨cLow, cHigh, c, C, M₀, hl, hlh, hc, hC, hM₀, fun M hM' E hE l _ hlE =>
      (hM M hM').1 E hE l hlE⟩
  · obtain ⟨cLow, cHigh, c, C, C₀, M₀, hl, hlh, hc, hC, hC₀, hM₀, hM⟩ :=
      h κ a 1 hκ hκ4 ha one_pos
    exact ⟨cLow, cHigh, c, C, C₀, M₀, hl, hlh, hc, hC, hC₀, hM₀, fun M hM' =>
      (hM M hM').2.2.2⟩

/-- The scale `M / height` of (2.3) [bulk:scale] is nonnegative for `M ≥ 0`. -/
private theorem combination_scale_nonneg {M : ℝ} (hM : 0 ≤ M) (v : ℝ) : 0 ≤ scale M v :=
  div_nonneg hM (add_nonneg zero_le_one (le_max_right _ _))

/-- The decay factor of (2.6) [bulk:fractional] and (2.7) [bulk:variation] increases when the
rate decreases and the inner constant increases. -/
private theorem combination_decay_le {K d c c' C₀ C₀' : ℝ} (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hc' : 0 ≤ c') (hc : c' ≤ c) (hC₀ : C₀ ≤ C₀') :
    Real.exp (-c * d / Real.exp (C₀ * K)) ≤ Real.exp (-c' * d / Real.exp (C₀' * K)) := by
  rw [Real.exp_le_exp, neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div₀ (mul_nonneg (hc'.trans hc) hd) (mul_le_mul_of_nonneg_right hc hd)
    (Real.exp_pos _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC₀ hK))

/-- `greenBound` weakens as `c` decreases and `C`, `C₀` increase. -/
theorem greenBound_mono {l : ℕ} [NeZero l] {M v c C C₀ c' C' C₀' : ℝ} {x y : Site l}
    (h : greenBound M v c C C₀ x y) (hM : 0 ≤ M) (hc' : 0 ≤ c') (hc : c' ≤ c) (hC : C ≤ C')
    (hC₀ : C₀ ≤ C₀') : greenBound M v c' C' C₀' x y := by
  obtain ⟨hdet, hint, hle⟩ := h
  refine ⟨hdet, hint, hle.trans ?_⟩
  have he := combination_decay_le (combination_scale_nonneg hM v)
    (Nat.cast_nonneg (torusDist x y)) hc' hc hC₀
  have hI : 0 ≤ ∫ ω, greenHalf M v x y ω ∂noiseLaw l :=
    integral_nonneg fun _ => Real.sqrt_nonneg _
  have hCP : 0 ≤ C * Real.sqrt (Real.sqrt M) :=
    nonneg_of_mul_nonneg_left (hI.trans hle) (Real.exp_pos _)
  exact (mul_le_mul_of_nonneg_left he hCP).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
      (Real.exp_pos _).le)

/-- `variationBound` weakens as `c` decreases and `C`, `C₀` increase. -/
theorem variationBound_mono {l : ℕ} [NeZero l] {M c C C₀ c' C' C₀' : ℝ} {J : Set ℝ}
    {x y : Site l} (h : variationBound M c C C₀ J x y) (hM : 0 ≤ M) (hc' : 0 ≤ c')
    (hc : c' ≤ c) (hC : C ≤ C') (hC₀ : C₀ ≤ C₀') : variationBound M c' C' C₀' J x y := by
  obtain ⟨D, V, hD, hV, hae, hDV, hle⟩ := h
  refine ⟨D, V, hD, hV, hae, hDV, hle.trans ?_⟩
  have hd : (0 : ℝ) ≤ torusDist x y := Nat.cast_nonneg _
  set f : ℝ → ℝ := fun v =>
    Real.exp (-c * (torusDist x y : ℝ) / Real.exp (C₀ * scale M v)) with hf
  set f' : ℝ → ℝ := fun v =>
    Real.exp (-c' * (torusDist x y : ℝ) / Real.exp (C₀' * scale M v)) with hf'
  have hff' : ∀ v, f v ≤ f' v := fun v =>
    combination_decay_le (combination_scale_nonneg hM v) hd hc' hc hC₀
  -- `f` is bounded below, so `f'` is at most a constant multiple of `f`
  set m : ℝ := Real.exp (-c * (torusDist x y : ℝ) / Real.exp (min C₀ 0 * M)) with hm
  have hm0 : 0 < m := Real.exp_pos _
  have hmf : ∀ v, m ≤ f v := by
    intro v
    have hK0 := combination_scale_nonneg hM v
    have hKM : scale M v ≤ M := div_le_self hM (le_add_of_nonneg_right (le_max_right _ _))
    have h1 : min C₀ 0 * M ≤ C₀ * scale M v :=
      (mul_le_mul_of_nonpos_left hKM (min_le_right _ _)).trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hK0)
    have hcd : 0 ≤ c * (torusDist x y : ℝ) := mul_nonneg (hc'.trans hc) hd
    rw [hm, hf]
    dsimp only
    rw [Real.exp_le_exp, neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hcd (Real.exp_pos _) (Real.exp_le_exp.2 h1)
  have hf'1 : ∀ v, f' v ≤ 1 := by
    intro v
    refine Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le)
    rw [neg_mul]
    exact neg_nonpos.2 (mul_nonneg hc' hd)
  have hf'f : ∀ v, f' v ≤ m⁻¹ * f v := by
    intro v
    refine (hf'1 v).trans ?_
    rw [← inv_mul_cancel₀ hm0.ne']
    exact mul_le_mul_of_nonneg_left (hmf v) (inv_nonneg.2 hm0.le)
  have hsc : Measurable fun v : ℝ => scale M v := by
    unfold scale height
    fun_prop
  have hfm : Measurable f := by rw [hf]; fun_prop
  have hf'm : Measurable f' := by rw [hf']; fun_prop
  have hf0 : ∀ v, 0 ≤ f v := fun v => (Real.exp_pos _).le
  have hf'0 : ∀ v, 0 ≤ f' v := fun v => (Real.exp_pos _).le
  -- the integrals over `J` are comparable in both directions, integrable or not
  have hcmp : (∫ v in J, f v) ≤ (∫ v in J, f' v) ∧
      (∫ v in J, f' v) ≤ m⁻¹ * ∫ v in J, f v := by
    by_cases hi : IntegrableOn f J
    · have hi' : IntegrableOn f' J := by
        refine Integrable.mono' (hi.const_mul m⁻¹) hf'm.aestronglyMeasurable
          (ae_of_all _ fun v => ?_)
        rw [Real.norm_of_nonneg (hf'0 v)]
        exact hf'f v
      refine ⟨integral_mono hi hi' hff', ?_⟩
      rw [← integral_const_mul]
      exact integral_mono hi' (hi.const_mul _) hf'f
    · have hi' : ¬IntegrableOn f' J := by
        refine fun hi' => hi (Integrable.mono' hi' hfm.aestronglyMeasurable
          (ae_of_all _ fun v => ?_))
        rw [Real.norm_of_nonneg (hf0 v)]
        exact hff' v
      rw [integral_undef (show ¬Integrable f (volume.restrict J) from hi),
        integral_undef (show ¬Integrable f' (volume.restrict J) from hi')]
      simp
  have hV0 : 0 ≤ ∫ ω, V ω ∂noiseLaw l := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae] with ω hω
    obtain ⟨⟨v, U, hvU⟩, hall⟩ := hω
    rw [(hall v U hvU).2.2]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have hI0 : 0 ≤ ∫ v in J, f v := integral_nonneg hf0
  have hs0 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have hmain : C * Real.sqrt M * (∫ v in J, f v) ≤ C' * Real.sqrt M * ∫ v in J, f' v := by
    rcases (mul_nonneg hs0 hI0).lt_or_eq with hpos | hzero
    · have hC0 : 0 ≤ C := by
        refine nonneg_of_mul_nonneg_left ?_ hpos
        rw [← mul_assoc]
        exact hV0.trans hle
      exact (mul_le_mul_of_nonneg_left hcmp.1 (mul_nonneg hC0 hs0)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hs0)
          (integral_nonneg hf'0))
    · have h' : Real.sqrt M * ∫ v in J, f' v = 0 := by
        refine le_antisymm ?_ (mul_nonneg hs0 (integral_nonneg hf'0))
        refine (mul_le_mul_of_nonneg_left hcmp.2 hs0).trans_eq ?_
        rw [mul_left_comm, ← hzero, mul_zero]
      rw [mul_assoc, ← hzero, mul_assoc, h', mul_zero, mul_zero]
  exact hmain

/-! ### A nondegenerate point of the fractional-moment bound

The torus of side two at `M = 4`, energy `0`, and two sites at distance one. -/

/-- Integral of `|u|^{-1/2}` over `[-1, 1]`. -/
private theorem combination_lintegral_abs_inv_sqrt :
    ∫⁻ u in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (Real.sqrt |u|)⁻¹ = 4 := by
  set φ : ℝ → ℝ := (Set.Iic 1).indicator fun x => (Real.sqrt x)⁻¹ with hφ
  have h2 : ∫ x in Set.Ioc (0 : ℝ) 1, (Real.sqrt x)⁻¹ = 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have : ∫ x in (0 : ℝ)..1, (Real.sqrt x)⁻¹ = ∫ x in (0 : ℝ)..1, x ^ (-(1 / 2) : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      rw [Real.rpow_neg hx.1, Real.sqrt_eq_rpow]
    rw [this, integral_rpow (Or.inl (by norm_num))]
    norm_num
  have h4 : ∫ u, φ |u| = 4 := by
    rw [integral_comp_abs, hφ, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, h2]
    norm_num
  have hφ0 : ∀ u, 0 ≤ φ |u| := fun u =>
    Set.indicator_nonneg (fun _ _ => inv_nonneg.2 (Real.sqrt_nonneg _)) _
  have hφi : Integrable fun u => φ |u| := Integrable.of_integral_ne_zero (by rw [h4]; norm_num)
  have h := ofReal_integral_eq_lintegral_ofReal hφi (ae_of_all _ hφ0)
  rw [h4, ENNReal.ofReal_ofNat] at h
  rw [h, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun u => ?_
  by_cases hu : |u| ≤ 1
  · rw [Set.indicator_of_mem (show u ∈ Set.Icc (-1 : ℝ) 1 from abs_le.1 hu), hφ,
      Set.indicator_of_mem (show |u| ∈ Set.Iic (1 : ℝ) from hu)]
  · rw [Set.indicator_of_notMem (show u ∉ Set.Icc (-1 : ℝ) 1 from fun h => hu (abs_le.2 h)), hφ,
      Set.indicator_of_notMem (show |u| ∉ Set.Iic (1 : ℝ) from hu), ENNReal.ofReal_zero]

/-- The standard Gaussian density is at most `1/2`. -/
private theorem combination_gaussian_le_volume :
    gaussianReal 0 1 ≤ ENNReal.ofReal (1 / 2) • volume := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, ← withDensity_const]
  refine withDensity_mono (ae_of_all _ fun x => ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have hs : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := Real.two_le_pi
    rw [NNReal.coe_one]
    nlinarith
  have h1 : (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 / 2 :=
    (inv_anti₀ (by norm_num) hs).trans_eq (by norm_num)
  have h2 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff, NNReal.coe_one]
    nlinarith [sq_nonneg (x - 0)]
  rw [gaussianPDFReal_def]
  exact (mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)).trans_eq (mul_one _)

/-- A uniform one-variable fractional moment of the Gaussian potential at `M = 4`. -/
private theorem combination_lintegral_gaussian (β : ℝ) :
    ∫⁻ g, ENNReal.ofReal (Real.sqrt |g / 2 + β|)⁻¹ ∂gaussianReal 0 1 ≤ 5 := by
  set γ : ℝ := 2 * β with hγ
  set F : ℝ → ENNReal := fun u => ENNReal.ofReal (Real.sqrt |u|)⁻¹ with hF
  have hFm : Measurable F := by rw [hF]; fun_prop
  have hGm : Measurable ((Set.Icc (-1 : ℝ) 1).indicator F) := hFm.indicator measurableSet_Icc
  have h1 : ∫⁻ g, F (g + γ) ∂gaussianReal 0 1 ≤ 1 + ENNReal.ofReal (1 / 2) * 4 := by
    have hsplit : ∀ g, F (g + γ) ≤ 1 + (Set.Icc (-1 : ℝ) 1).indicator F (g + γ) := by
      intro g
      by_cases hg : g + γ ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hg]
        exact le_add_self
      · have : 1 ≤ |g + γ| := by
          by_contra hlt
          exact hg (abs_le.1 (not_le.1 hlt).le)
        refine le_add_right ?_
        refine ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ?_)
        exact Real.one_le_sqrt.2 this
    refine (lintegral_mono hsplit).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
    refine add_le_add le_rfl ?_
    refine (lintegral_mono' combination_gaussian_le_volume le_rfl).trans_eq ?_
    rw [lintegral_smul_measure, lintegral_add_right_eq_self ((Set.Icc (-1 : ℝ) 1).indicator F) γ,
      lintegral_indicator measurableSet_Icc, hF, combination_lintegral_abs_inv_sqrt,
      smul_eq_mul]
  have hrw : ∀ g : ℝ, ENNReal.ofReal (Real.sqrt |g / 2 + β|)⁻¹ =
      ENNReal.ofReal (Real.sqrt 2) * F (g + γ) := by
    intro g
    have : g / 2 + β = (g + γ) / 2 := by rw [hγ]; ring
    rw [hF, this, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), abs_div,
      abs_of_pos (two_pos (α := ℝ)), Real.sqrt_div (abs_nonneg _), inv_div, div_eq_mul_inv]
  have hFγ : Measurable fun g => F (g + γ) := hFm.comp (measurable_add_const γ)
  rw [lintegral_congr hrw, lintegral_const_mul _ hFγ]
  refine (mul_le_mul_right h1 _).trans ?_
  have hs : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  rw [show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by norm_num),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), show (5 : ENNReal) = ENNReal.ofReal 5 by norm_num]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [Real.sqrt_nonneg 2]

/-- One Gaussian coordinate of the noise can be integrated first. -/
private theorem combination_lintegral_coordinate {l : ℕ} [NeZero l] (i : Site l)
    {F : (Site l → ℝ) → ENNReal} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂noiseLaw l =
      ∫⁻ ω, ∫⁻ g, F (Function.update ω i g) ∂gaussianReal 0 1 ∂noiseLaw l := by
  set G : (Site l → ℝ) → ENNReal := fun ω =>
    ∫⁻ g, F (Function.update ω i g) ∂gaussianReal 0 1 with hG
  have hGm : Measurable G :=
    Measurable.lintegral_prod_right'
      (f := fun p : (Site l → ℝ) × ℝ => F (Function.update p.1 i p.2))
      (hF.comp measurable_update')
  have hGu : ∀ ω g, G (Function.update ω i g) = G ω := fun ω g => by
    simp only [hG, Function.update_idem]
  unfold noiseLaw
  rw [lintegral_eq_lmarginal_univ (0 : Site l → ℝ),
    lintegral_eq_lmarginal_univ (0 : Site l → ℝ), ← Finset.insert_erase (Finset.mem_univ i),
    lmarginal_insert' F hF (Finset.notMem_erase _ _),
    lmarginal_insert' G hGm (Finset.notMem_erase _ _)]
  simp only [hGu, lintegral_const, measure_univ, mul_one]
  rfl

/-- A coordinate of the noise almost surely avoids any function of the other coordinates. -/
private theorem combination_ae_ne {l : ℕ} [NeZero l] (i : Site l) {T : (Site l → ℝ) → ℝ}
    (hT : Measurable T) (hTi : ∀ ω g, T (Function.update ω i g) = T ω) :
    ∀ᵐ ω ∂noiseLaw l, ω i ≠ T ω := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hs : MeasurableSet {ω : Site l → ℝ | ω i = T ω} :=
    measurableSet_eq_fun (measurable_pi_apply i) hT
  rw [ae_iff]
  simp only [not_not]
  rw [← lintegral_indicator_one hs,
    combination_lintegral_coordinate i (measurable_one.indicator hs)]
  refine (lintegral_congr fun ω => ?_).trans lintegral_zero
  have h : ∀ g, {ω : Site l → ℝ | ω i = T ω}.indicator (1 : (Site l → ℝ) → ENNReal)
      (Function.update ω i g) = ({T ω} : Set ℝ).indicator 1 g := by
    intro g
    by_cases hg : g = T ω
    · rw [Set.indicator_of_mem (by simp [hTi, hg]), Set.indicator_of_mem (by simpa using hg)]
      rfl
    · rw [Set.indicator_of_notMem (by simpa [hTi] using hg),
        Set.indicator_of_notMem (by simpa using hg)]
  rw [lintegral_congr h, lintegral_indicator_one (measurableSet_singleton _), measure_singleton]

/-- The sum over the four sites of the torus of side two. -/
private theorem combination_sum_site {α : Type*} [AddCommMonoid α] (f : Site 2 → α) :
    ∑ k : Site 2, f k = f (0, 0) + f (0, 1) + (f (1, 0) + f (1, 1)) := by
  rw [Fintype.sum_prod_type]
  exact (Fin.sum_univ_two _).trans
    (congrArg₂ (· + ·) (Fin.sum_univ_two _) (Fin.sum_univ_two _))

/-- Solution of the linear system of the four-cycle for the entry between opposite sites. -/
private theorem combination_cycle_solve {A B E F ua ub ue uf : ℂ} (hB : B ≠ 0) (hF : F ≠ 0)
    (hE : E - (4 / B + 4 / F) ≠ 0) (h1 : A * ua + 2 * ub + 2 * uf = 1)
    (h2 : 2 * ua + B * ub + 2 * ue = 0) (h3 : 2 * ub + E * ue + 2 * uf = 0)
    (h4 : 2 * ua + 2 * ue + F * uf = 0) :
    ue = (4 / B + 4 / F) / (E - (4 / B + 4 / F)) *
      (A - (4 / B + 4 / F + (4 / B + 4 / F) ^ 2 / (E - (4 / B + 4 / F))))⁻¹ := by
  set T : ℂ := 4 / B + 4 / F with hT
  have hub : ub = -2 * (ua + ue) / B := by
    rw [eq_div_iff hB]
    linear_combination h2
  have huf : uf = -2 * (ua + ue) / F := by
    rw [eq_div_iff hF]
    linear_combination h4
  have hsum : 2 * ub + 2 * uf = -T * (ua + ue) := by
    rw [hub, huf, hT]
    ring
  have h1' : (A - T) * ua - T * ue = 1 := by linear_combination h1 - hsum
  have h3' : ue * (E - T) = T * ua := by linear_combination h3 - hsum
  have hue : ue = T / (E - T) * ua := by
    rw [div_mul_eq_mul_div, eq_div_iff hE]
    exact h3'
  have hua : (A - (T + T ^ 2 / (E - T))) * ua = 1 := by
    rw [← h1', hue]
    ring
  rw [inv_eq_of_mul_eq_one_right hua]
  exact hue

/-- Pointwise bound for the entry of the Green function between opposite sites. Here `t` is
the effective hopping between them after the other two sites are removed. -/
private theorem combination_greenHalf_le (ω : Site 2 → ℝ) (t : ℝ)
    (ht : t = 4 / (ω (1, 0) / 2) + 4 / (ω (0, 1) / 2)) (hb : ω (1, 0) ≠ 0)
    (hf : ω (0, 1) ≠ 0) (he : ω (1, 1) ≠ 2 * t) :
    greenHalf 4 0 (0, 0) (1, 1) ω ≤
      Real.sqrt |t| * (Real.sqrt |ω (1, 1) / 2 - t|)⁻¹ *
        (Real.sqrt |ω (0, 0) / 2 - (t + t ^ 2 / (ω (1, 1) / 2 - t))|)⁻¹ := by
  by_cases hdet : IsUnit (pencil 4 0 ω).det
  swap
  · have h0 : greenHalf 4 0 (0, 0) (1, 1) ω = 0 := by
      unfold greenHalf
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet]
      simp
    rw [h0]
    positivity
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hGm : pencil 4 0 ω * (pencil 4 0 ω)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hrow : ∀ z : Site 2, ∑ k, pencil 4 0 ω z k * (pencil 4 0 ω)⁻¹ k (0, 0) =
      (1 : Matrix (Site 2) (Site 2) ℂ) z (0, 0) := fun z => by
    rw [← hGm, Matrix.mul_apply]
  have hP : ∀ z k : Site 2, pencil 4 0 ω z k =
      (if k = z then 0 else if k.1 = z.1 ∨ k.2 = z.2 then 2 else 0) +
        (if z = k then ((ω z / 2 : ℝ) : ℂ) else 0) := by
    intro z k
    simp only [pencil, hamiltonian, Complex.ofReal_zero, zero_smul, sub_zero, Matrix.add_apply,
      Matrix.diagonal_apply, hopping_two_apply, h4]
  have e1 := hrow (0, 0)
  have e2 := hrow (1, 0)
  have e3 := hrow (1, 1)
  have e4 := hrow (0, 1)
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [combination_sum_site, hP, Matrix.one_apply, Prod.mk.injEq, h01, h10, and_true,
    and_false, or_true, true_or, or_self, ite_true, ite_false, zero_add, add_zero,
    zero_mul] at e1 e2 e3 e4
  unfold greenHalf
  set G := (pencil 4 0 ω)⁻¹ with hG
  have hT : ((t : ℝ) : ℂ) =
      4 / ((ω (1, 0) / 2 : ℝ) : ℂ) + 4 / ((ω (0, 1) / 2 : ℝ) : ℂ) := by
    rw [ht]
    push_cast
    ring
  have hB : ((ω (1, 0) / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (div_ne_zero hb two_ne_zero)
  have hF : ((ω (0, 1) / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (div_ne_zero hf two_ne_zero)
  have hE : ((ω (1, 1) / 2 : ℝ) : ℂ) - (4 / ((ω (1, 0) / 2 : ℝ) : ℂ) +
      4 / ((ω (0, 1) / 2 : ℝ) : ℂ)) ≠ 0 := by
    rw [← hT, ← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]
    intro h
    exact he (by linarith)
  have hue := combination_cycle_solve
    (A := ((ω (0, 0) / 2 : ℝ) : ℂ)) (B := ((ω (1, 0) / 2 : ℝ) : ℂ))
    (E := ((ω (1, 1) / 2 : ℝ) : ℂ)) (F := ((ω (0, 1) / 2 : ℝ) : ℂ))
    (ua := G (0, 0) (0, 0)) (ub := G (1, 0) (0, 0)) (ue := G (1, 1) (0, 0))
    (uf := G (0, 1) (0, 0)) hB hF hE (by linear_combination e1) (by linear_combination e2)
    (by linear_combination e3) (by linear_combination e4)
  rw [← hT] at hue
  simp only [← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at hue
  rw [hue, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_inv,
    Real.sqrt_mul (div_nonneg (abs_nonneg _) (abs_nonneg _)), Real.sqrt_div (abs_nonneg _),
    Real.sqrt_inv, div_eq_mul_inv]

/-- The half moment of the Green function entry between opposite sites is at most `500`. -/
private theorem combination_lintegral_greenHalf :
    ∫⁻ ω, ENNReal.ofReal (greenHalf 4 0 (0, 0) (1, 1) ω) ∂noiseLaw 2 ≤ 500 := by
  have : IsProbabilityMeasure (noiseLaw 2) := noiseLaw_isProbabilityMeasure
  -- the effective hopping between the two sites
  set T : (Site 2 → ℝ) → ℝ := fun ω => 4 / (ω (1, 0) / 2) + 4 / (ω (0, 1) / 2) with hTdef
  have hTm : Measurable T := by rw [hTdef]; fun_prop
  have hTa : ∀ ω g, T (Function.update ω (0, 0) g) = T ω := fun ω g => by
    simp only [hTdef]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have hTe : ∀ ω g, T (Function.update ω (1, 1) g) = T ω := fun ω g => by
    simp only [hTdef]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  -- the three factors: the hopping, then the two resonant denominators
  set K : (Site 2 → ℝ) → ENNReal := fun ω => ENNReal.ofReal (Real.sqrt |T ω|) with hK
  set L : (Site 2 → ℝ) → ENNReal := fun ω =>
    ENNReal.ofReal (Real.sqrt |ω (1, 1) / 2 - T ω|)⁻¹ with hL
  set N : (Site 2 → ℝ) → ENNReal := fun ω =>
    ENNReal.ofReal (Real.sqrt |ω (0, 0) / 2 - (T ω + T ω ^ 2 / (ω (1, 1) / 2 - T ω))|)⁻¹ with hN
  have hKm : Measurable K := by rw [hK]; fun_prop
  have hLm : Measurable L := by rw [hL]; fun_prop
  have hNm : Measurable N := by rw [hN]; fun_prop
  have hae : ∀ᵐ ω ∂noiseLaw 2,
      ENNReal.ofReal (greenHalf 4 0 (0, 0) (1, 1) ω) ≤ K ω * L ω * N ω := by
    have h1 := combination_ae_ne (l := 2) (1, 0) (T := fun _ => 0) measurable_const
      (fun _ _ => rfl)
    have h2 := combination_ae_ne (l := 2) (0, 1) (T := fun _ => 0) measurable_const
      (fun _ _ => rfl)
    have h3 := combination_ae_ne (l := 2) (1, 1) (T := fun ω => 2 * T ω) (hTm.const_mul 2)
      (fun ω g => by rw [hTe])
    filter_upwards [h1, h2, h3] with ω hb hf he
    refine (ENNReal.ofReal_le_ofReal (combination_greenHalf_le ω (T ω) rfl hb hf he)).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _)
      (inv_nonneg.2 (Real.sqrt_nonneg _))), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  -- integrate the potential at `(0, 0)`
  have stepA : ∫⁻ ω, K ω * L ω * N ω ∂noiseLaw 2 ≤ 5 * ∫⁻ ω, K ω * L ω ∂noiseLaw 2 := by
    rw [combination_lintegral_coordinate (0, 0) (F := fun ω => K ω * L ω * N ω)
      ((hKm.mul hLm).mul hNm), ← lintegral_const_mul 5 (f := fun ω => K ω * L ω) (hKm.mul hLm)]
    refine lintegral_mono fun ω => ?_
    have hfix : ∀ g, K (Function.update ω (0, 0) g) * L (Function.update ω (0, 0) g) *
        N (Function.update ω (0, 0) g) = (K ω * L ω) *
          ENNReal.ofReal (Real.sqrt |g / 2 + -(T ω + T ω ^ 2 / (ω (1, 1) / 2 - T ω))|)⁻¹ := by
      intro g
      have hne : ((1, 1) : Site 2) ≠ (0, 0) := by decide
      simp only [hK, hL, hN, hTa, Function.update_self, Function.update_of_ne hne,
        ← sub_eq_add_neg]
    rw [lintegral_congr hfix, lintegral_const_mul _ (by fun_prop), mul_comm 5]
    exact mul_le_mul_right (combination_lintegral_gaussian _) _
  -- integrate the potential at `(1, 1)`
  have stepE : ∫⁻ ω, K ω * L ω ∂noiseLaw 2 ≤ 5 * ∫⁻ ω, K ω ∂noiseLaw 2 := by
    rw [combination_lintegral_coordinate (1, 1) (F := fun ω => K ω * L ω) (hKm.mul hLm),
      ← lintegral_const_mul 5 hKm]
    refine lintegral_mono fun ω => ?_
    have hfix : ∀ g, K (Function.update ω (1, 1) g) * L (Function.update ω (1, 1) g) =
        K ω * ENNReal.ofReal (Real.sqrt |g / 2 + -(T ω)|)⁻¹ := by
      intro g
      simp only [hK, hL, hTe, Function.update_self, ← sub_eq_add_neg]
    rw [lintegral_congr hfix, lintegral_const_mul _ (by fun_prop), mul_comm 5]
    exact mul_le_mul_right (combination_lintegral_gaussian _) _
  -- integrate the potentials at the two remaining sites
  have hsite : ∀ i : Site 2,
      ∫⁻ ω, ENNReal.ofReal (Real.sqrt |ω i / 2|)⁻¹ ∂noiseLaw 2 ≤ 5 := by
    intro i
    rw [combination_lintegral_coordinate i (by fun_prop)]
    refine (lintegral_mono (g := fun _ => 5) fun ω => ?_).trans_eq (by simp)
    simpa using combination_lintegral_gaussian 0
  have stepT : ∫⁻ ω, K ω ∂noiseLaw 2 ≤ 20 := by
    have hsqrt : ∀ d : ℝ, Real.sqrt |4 / d| = 2 * (Real.sqrt |d|)⁻¹ := by
      intro d
      rw [abs_div, abs_of_pos (four_pos (α := ℝ)), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two], div_eq_mul_inv]
    have hsub : ∀ a b : ℝ, Real.sqrt |a + b| ≤ Real.sqrt |a| + Real.sqrt |b| := by
      intro a b
      rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      nlinarith [abs_add_le a b, Real.sq_sqrt (abs_nonneg a), Real.sq_sqrt (abs_nonneg b),
        mul_nonneg (Real.sqrt_nonneg |a|) (Real.sqrt_nonneg |b|)]
    have hKle : ∀ ω, K ω ≤ 2 * ENNReal.ofReal (Real.sqrt |ω (1, 0) / 2|)⁻¹ +
        2 * ENNReal.ofReal (Real.sqrt |ω (0, 1) / 2|)⁻¹ := by
      intro ω
      have h := hsub (4 / (ω (1, 0) / 2)) (4 / (ω (0, 1) / 2))
      rw [hsqrt, hsqrt] at h
      refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
      rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (inv_nonneg.2 (Real.sqrt_nonneg _)))
        (mul_nonneg zero_le_two (inv_nonneg.2 (Real.sqrt_nonneg _))),
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    refine (lintegral_mono hKle).trans ?_
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_const_mul _ (by fun_prop)]
    exact (add_le_add (mul_le_mul_right (hsite _) 2)
      (mul_le_mul_right (hsite _) 2)).trans_eq (by norm_num)
  refine (lintegral_mono_ae hae).trans (stepA.trans ?_)
  exact (mul_le_mul_right (stepE.trans (mul_le_mul_right stepT 5)) 5).trans_eq (by norm_num)

/-- The fractional-moment bound holds on the torus of side two, between sites at distance
one, with `c = C₀ = 1` and `C = 1024`. -/
private theorem combination_greenBound_instance :
    greenBound (l := 2) 4 0 1 1024 1 (0, 0) (1, 1) := by
  have hm : Measurable (greenHalf (l := 2) 4 0 (0, 0) (1, 1)) := by
    have hP : Continuous fun ω : Site 2 → ℝ => pencil 4 0 ω := by
      refine continuous_matrix fun i j => ?_
      simp only [pencil, hamiltonian, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply]
      split_ifs <;> fun_prop
    have hdet : Measurable fun ω : Site 2 → ℝ => (pencil 4 0 ω).det := hP.matrix_det.measurable
    have hadj : Measurable fun ω : Site 2 → ℝ => (pencil 4 0 ω).adjugate (1, 1) (0, 0) :=
      (hP.matrix_adjugate.matrix_elem _ _).measurable
    unfold greenHalf
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact ((hdet.inv.mul hadj).norm).sqrt
  have h0 : ∀ ω, 0 ≤ greenHalf (l := 2) 4 0 (0, 0) (1, 1) ω := fun _ => Real.sqrt_nonneg _
  have hle := combination_lintegral_greenHalf
  have hint : Integrable (greenHalf (l := 2) 4 0 (0, 0) (1, 1)) (noiseLaw 2) :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (ae_of_all _ h0)).1
      (ne_top_of_le_ne_top (by simp) hle)
  refine ⟨ae_isUnit_det_pencil (by norm_num) _, hint, ?_⟩
  have h500 : ∫ ω, greenHalf (l := 2) 4 0 (0, 0) (1, 1) ω ∂noiseLaw 2 ≤ 500 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hle)
  refine h500.trans ?_
  have hd : torusDist (l := 2) (0, 0) (1, 1) = 1 := by decide
  have hsM : (7 / 5 : ℝ) ≤ Real.sqrt (Real.sqrt 4) := by
    rw [show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hexp : (10 / 28 : ℝ) ≤
      Real.exp (-1 * ((1 : ℕ) : ℝ) / Real.exp (1 * scale 4 0)) := by
    have h1 : (10 / 28 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    refine h1.trans (Real.exp_le_exp.2 ?_)
    rw [Nat.cast_one, mul_one, neg_div, neg_le_neg_iff]
    refine div_le_self zero_le_one (Real.one_le_exp ?_)
    rw [one_mul]
    exact combination_scale_nonneg (by norm_num) _
  rw [hd]
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hsM (by norm_num)) hexp
    (by norm_num) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  norm_num

/-! ### Instances -/

/- `BulkTheorem` is a hypothesis here; it is proved in `Anderson2D/Statement/Main.lean`. -/
example (h : BulkTheorem) : PlaneTarget := (targets_of_bulkTheorem h).2.2.2

/- Every hypothesis of `greenBound_mono` at one point: side two, `M = 4`, two sites at
distance one, `(c, C, C₀) = (1, 1024, 1)` weakened to `(1/2, 2048, 2)`. -/
example : greenBound (l := 2) 4 0 (1 / 2) 2048 2 (0, 0) (1, 1) :=
  greenBound_mono combination_greenBound_instance (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/- Every hypothesis of `variationBound_mono` at one point: side three, `M = 4`,
`J = [-1, 1]`, neighbouring sites, `(c, C, C₀) = (1, 1, 1)` weakened to `(1/2, 2, 2)`. -/
example : variationBound (l := 3) 4 (1 / 2) 2 2 (Set.Icc (-1) 1) (0, 0) (1, 0) := by
  have h : variationBound (l := 3) 4 1 1 1 (Set.Icc (-1) 1) (0, 0) (1, 0) := by
    have : IsProbabilityMeasure (noiseLaw 3) := noiseLaw_isProbabilityMeasure
    obtain ⟨hD, hV⟩ := torusVariation_integrable (l := 3) (M := 4) (by norm_num)
      (measurableSet_Icc (a := (-1 : ℝ)) (b := 1)) (0, 0) (1, 0)
    have hb : ∀ᵐ ω ∂noiseLaw 3,
        torusOrbitSup 4 (Set.Icc (-1) 1) (0, 0) (1, 0) ω ≤
          torusVariation 4 (Set.Icc (-1) 1) (0, 0) (1, 0) ω ∧
        torusVariation 4 (Set.Icc (-1) 1) (0, 0) (1, 0) ω ≤ 1 := by
      filter_upwards [torusVariation_realizes (l := 3) (M := 4) (by norm_num)
        (Set.Icc (-1) 1) (0, 0) (1, 0)] with ω hω
      obtain ⟨⟨v, U, hvU⟩, hall⟩ := hω
      obtain ⟨-, hDω, hVω⟩ := hall v U hvU
      have := frameVariation_bounds (Set.Icc (-1) 1) v hvU.2.1 (0, 0) (1, 0)
      rw [hDω, hVω]
      exact ⟨this.2.1, this.2.2⟩
    refine ⟨_, _, hD, hV, torusVariation_realizes (by norm_num) _ _ _,
      integral_mono_ae hD hV (hb.mono fun _ h => h.1), ?_⟩
    have hV1 : ∫ ω, torusVariation 4 (Set.Icc (-1) 1) (0, 0) (1, 0) ω ∂noiseLaw 3 ≤ 1 :=
      (integral_mono_ae hV (integrable_const 1) (hb.mono fun _ h => h.2)).trans_eq (by simp)
    refine hV1.trans ?_
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hd : torusDist (l := 3) (0, 0) (1, 0) = 1 := by decide
    have hlow : ∀ v : ℝ, Real.exp (-1) ≤
        Real.exp (-1 * ((torusDist (l := 3) (0, 0) (1, 0) : ℕ) : ℝ) /
          Real.exp (1 * scale 4 v)) := by
      intro v
      rw [hd, Real.exp_le_exp, Nat.cast_one, mul_one, neg_div, neg_le_neg_iff]
      refine div_le_self zero_le_one (Real.one_le_exp ?_)
      rw [one_mul]
      exact combination_scale_nonneg (by norm_num) _
    have hsc : Measurable fun v : ℝ => scale 4 v := by
      unfold scale height
      fun_prop
    have hint : IntegrableOn (fun v => Real.exp
        (-1 * ((torusDist (l := 3) (0, 0) (1, 0) : ℕ) : ℝ) / Real.exp (1 * scale 4 v)))
        (Set.Icc (-1) 1) := by
      have hm : Measurable fun v : ℝ => Real.exp
          (-1 * ((torusDist (l := 3) (0, 0) (1, 0) : ℕ) : ℝ) / Real.exp (1 * scale 4 v)) := by
        fun_prop
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun v => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg
        (by rw [neg_one_mul]; exact neg_nonpos.2 (Nat.cast_nonneg _)) (Real.exp_pos _).le
    have hI := integral_mono (integrable_const (Real.exp (-1))) hint hlow
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at hI
    rw [one_mul, h4]
    have he : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    linarith
  exact variationBound_mono h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end Anderson2D

#print axioms Anderson2D.targets_of_bulkTheorem
#print axioms Anderson2D.greenBound_mono
#print axioms Anderson2D.variationBound_mono
