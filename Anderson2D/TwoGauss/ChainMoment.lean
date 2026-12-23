module

public import Anderson2D.TwoGauss.Multiaffine
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Chain moments of a multiaffine polynomial at a Gaussian point

The moment `E |∂_S F(X) / F(X)|^{1/2} ≤ (C₀ / √σ)^{|S|}` of (31.6) for a multiaffine `F` at a
centred Gaussian vector of variance `σ²`, and the union bound over subsets that follows from it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D.TwoGauss

/-- `∂_∅ F = F`. -/
private lemma partialS_empty_eq {n : ℕ} (a : Finset (Fin n) → ℂ) (z : Fin n → ℂ) :
    partialS a ∅ z = multiaffine a z := by
  simp [partialS, multiaffine]

/-- `∂_S F` does not depend on the coordinates in `S`. -/
private lemma partialS_update_of_mem {n : ℕ} (a : Finset (Fin n) → ℂ) {S : Finset (Fin n)}
    {j : Fin n} (hj : j ∈ S) (z : Fin n → ℂ) (w : ℂ) :
    partialS a S (Function.update z j w) = partialS a S z := by
  unfold partialS
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  have hkj : k ≠ j := by
    rintro rfl
    exact (Finset.mem_sdiff.1 hk).2 hj
  simp [Function.update_of_ne hkj]

/-- Affinity of `∂_S F` in a coordinate `i ∉ S`, with slope `∂_{S ∪ {i}} F`. -/
private lemma partialS_split {n : ℕ} (a : Finset (Fin n) → ℂ) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ S) (z : Fin n → ℂ) :
    partialS a S z =
      partialS a S (Function.update z i 0) + z i * partialS a (insert i S) z := by
  unfold partialS
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hST : S ⊆ T
  · by_cases hiT : i ∈ T
    · have hins : insert i S ⊆ T := Finset.insert_subset hiT hST
      have hdiff : T \ S = insert i (T \ insert i S) := by
        ext k
        by_cases hk : k = i
        · subst hk
          simp [hiT, hi]
        · simp [hk]
      have hnot : i ∉ T \ insert i S := by simp
      have hzero : ∏ k ∈ T \ S, Function.update z i 0 k = 0 :=
        Finset.prod_eq_zero (i := i) (by simp [hiT, hi]) (by simp)
      simp only [hST, hins, ↓reduceIte]
      rw [hzero, hdiff, Finset.prod_insert hnot]
      ring
    · have hins : ¬ insert i S ⊆ T := fun h => hiT (h (Finset.mem_insert_self i S))
      simp only [hST, hins, ↓reduceIte, mul_zero, add_zero]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hki : k ≠ i := by
        rintro rfl
        exact hiT (Finset.mem_sdiff.1 hk).1
      simp [Function.update_of_ne hki]
  · have hins : ¬ insert i S ⊆ T := fun h => hST ((Finset.subset_insert i S).trans h)
    simp only [hST, hins, ↓reduceIte, mul_zero, add_zero]

/-- The complex point of an updated real point. -/
private lemma ofReal_update {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    (fun k => ((Function.update x i t k : ℝ) : ℂ)) =
      Function.update (fun k => (x k : ℂ)) i (t : ℂ) := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [Function.update_of_ne hk]

/-- `∂_S F` at real points does not depend on the coordinates in `S`. -/
private lemma partialS_ofReal_update_of_mem {n : ℕ} (a : Finset (Fin n) → ℂ)
    {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S) (x : Fin n → ℝ) (t : ℝ) :
    partialS a S (fun k => ((Function.update x j t k : ℝ) : ℂ)) =
      partialS a S (fun k => (x k : ℂ)) := by
  rw [ofReal_update]
  exact partialS_update_of_mem a hj _ _

/-- Affinity of `∂_S F` at real points in a coordinate `i ∉ S`. -/
private lemma partialS_ofReal_update {n : ℕ} (a : Finset (Fin n) → ℂ)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (x : Fin n → ℝ) (t : ℝ) :
    partialS a S (fun k => ((Function.update x i t k : ℝ) : ℂ)) =
      partialS a S (fun k => ((Function.update x i 0 k : ℝ) : ℂ)) +
        (t : ℂ) * partialS a (insert i S) (fun k => (x k : ℂ)) := by
  rw [partialS_split a hi, partialS_ofReal_update_of_mem a (Finset.mem_insert_self i S),
    ofReal_update, ofReal_update, Function.update_idem]
  simp

/-- `∂_S F` is continuous at real points. -/
private lemma continuous_partialS {n : ℕ} (a : Finset (Fin n) → ℂ) (S : Finset (Fin n)) :
    Continuous fun x : Fin n → ℝ => partialS a S (fun k => (x k : ℂ)) := by
  unfold partialS
  fun_prop

/-- Measurability of the square root of the modulus of a ratio of two derivatives. -/
private lemma measurable_sqrt_ratio {n : ℕ} (a : Finset (Fin n) → ℂ) (S R : Finset (Fin n)) :
    Measurable fun x : Fin n → ℝ => ENNReal.ofReal
      √‖partialS a S (fun k => (x k : ℂ)) / partialS a R (fun k => (x k : ℂ))‖ :=
  (((continuous_partialS a S).measurable.div
    (continuous_partialS a R).measurable).norm.sqrt).ennreal_ofReal

/-- Integration of one coordinate of a product of probability measures. -/
private lemma lintegral_pi_update {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {f : (Fin n → ℝ) → ENNReal} (hf : Measurable f)
    (i : Fin n) :
    ∫⁻ x, f x ∂Measure.pi μ = ∫⁻ x, ∫⁻ t, f (Function.update x i t) ∂μ i ∂Measure.pi μ := by
  have hg : Measurable fun x => ∫⁻ t, f (Function.update x i t) ∂μ i := by
    have := hf.lmarginal μ (s := {i})
    rwa [lmarginal_singleton] at this
  refine lintegral_eq_of_lmarginal_eq {i} hf hg ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  funext x
  simp [Function.update_idem]

/-- The Gaussian density of variance `σ²` is at most `(√(2πσ²))⁻¹`. -/
private lemma gaussianPDF_le_inv_sqrt {σ : ℝ} (m u : ℝ) :
    gaussianPDF m (σ ^ 2).toNNReal u ≤ ENNReal.ofReal (√(2 * Real.pi * σ ^ 2))⁻¹ := by
  rw [gaussianPDF, gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg σ)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : Real.exp (-(u - m) ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (u - m)]) (by positivity)
  have h2 : 0 ≤ (√(2 * Real.pi * σ ^ 2))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  calc _ ≤ (√(2 * Real.pi * σ ^ 2))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 h2
    _ = _ := mul_one _

/-- The variance `σ²` is nonzero for `σ > 0`. -/
private lemma sq_toNNReal_ne_zero {σ : ℝ} (hσ : 0 < σ) : (σ ^ 2).toNNReal ≠ 0 := by
  rw [Ne, Real.toNNReal_eq_zero, not_le]
  positivity

/-- `∫_{(0, σ]} u^{-1/2} dN(m, σ²) ≤ (√(2πσ²))⁻¹ · 2√σ`. -/
private lemma lintegral_Ioc_rpow_gaussian {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    ∫⁻ u, (Set.Ioc 0 σ).indicator (fun u => ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)))) u
        ∂gaussianReal m (σ ^ 2).toNNReal ≤
      ENNReal.ofReal ((√(2 * Real.pi * σ ^ 2))⁻¹ * (2 * √σ)) := by
  have hmeas : Measurable ((Set.Ioc 0 σ).indicator
      (fun u : ℝ => ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))))) :=
    (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Ioc
  have hint : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 σ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hσ.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hval : ∫ u in Set.Ioc 0 σ, u ^ (-(1 / 2 : ℝ)) = 2 * √σ := by
    rw [← intervalIntegral.integral_of_le hσ.le, integral_rpow (Or.inl (by norm_num)),
      Real.sqrt_eq_rpow]
    norm_num [Real.zero_rpow]
    ring
  rw [gaussianReal_of_var_ne_zero _ (sq_toNNReal_ne_zero hσ),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hmeas]
  calc ∫⁻ u, (gaussianPDF m (σ ^ 2).toNNReal * (Set.Ioc 0 σ).indicator
          (fun u => ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))))) u
      ≤ ∫⁻ u, ENNReal.ofReal (√(2 * Real.pi * σ ^ 2))⁻¹ *
          (Set.Ioc 0 σ).indicator (fun u => ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)))) u :=
        lintegral_mono fun u => mul_le_mul_left (gaussianPDF_le_inv_sqrt m u) _
    _ = ENNReal.ofReal (√(2 * Real.pi * σ ^ 2))⁻¹ *
          ∫⁻ u in Set.Ioc 0 σ, ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) := by
        rw [lintegral_const_mul _ hmeas, lintegral_indicator measurableSet_Ioc]
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => Real.rpow_nonneg hu.1.le _), hval,
          ← ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _))]

/-- The one-dimensional moment `E |X - c|^{-1/2} ≤ 3 σ^{-1/2}` for `X ~ N(0, σ²)` and complex
`c`, as in the proof of (31.6) [low:H:6]. -/
private lemma lintegral_inv_sqrt_gaussian {σ : ℝ} (hσ : 0 < σ) (c : ℂ) :
    ∫⁻ t, ENNReal.ofReal √‖((t : ℂ) - c)⁻¹‖ ∂gaussianReal 0 (σ ^ 2).toNNReal ≤
      ENNReal.ofReal (3 / √σ) := by
  set ψ : ℝ → ENNReal :=
    (Set.Ioc 0 σ).indicator (fun u => ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)))) with hψ
  have hψm : Measurable ψ :=
    (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Ioc
  set φ : ℝ → ENNReal := fun u => ENNReal.ofReal (1 / √σ) + ψ u + ψ (-u) with hφ
  have hφm : Measurable φ := (measurable_const.add hψm).add (hψm.comp measurable_neg)
  have hpt : ∀ t : ℝ, t ≠ c.re → ENNReal.ofReal √‖((t : ℂ) - c)⁻¹‖ ≤ φ (t - c.re) := by
    intro t ht
    have hu : t - c.re ≠ 0 := sub_ne_zero.2 ht
    have hre : |t - c.re| ≤ ‖(t : ℂ) - c‖ := by
      have := Complex.abs_re_le_norm ((t : ℂ) - c)
      simpa using this
    have hupos : 0 < |t - c.re| := abs_pos.2 hu
    have h1 : √‖((t : ℂ) - c)⁻¹‖ ≤ (√|t - c.re|)⁻¹ := by
      rw [norm_inv, Real.sqrt_inv]
      exact inv_anti₀ (Real.sqrt_pos.2 hupos) (Real.sqrt_le_sqrt hre)
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rcases le_or_gt |t - c.re| σ with hle | hlt
    · rcases lt_or_gt_of_ne hu with hneg | hpos
      · have hmem : -(t - c.re) ∈ Set.Ioc 0 σ := by
          rw [abs_of_neg hneg] at hle
          exact ⟨by linarith, hle⟩
        have : ψ (-(t - c.re)) = ENNReal.ofReal ((√|t - c.re|)⁻¹) := by
          rw [hψ, Set.indicator_of_mem hmem, abs_of_neg hneg, Real.sqrt_eq_rpow,
            ← Real.rpow_neg (by linarith)]
        rw [← this]
        exact le_add_self
      · have hmem : t - c.re ∈ Set.Ioc 0 σ := by
          rw [abs_of_pos hpos] at hle
          exact ⟨hpos, hle⟩
        have : ψ (t - c.re) = ENNReal.ofReal ((√|t - c.re|)⁻¹) := by
          rw [hψ, Set.indicator_of_mem hmem, abs_of_pos hpos, Real.sqrt_eq_rpow,
            ← Real.rpow_neg hpos.le]
        rw [← this]
        exact le_add_right le_add_self
    · have : (√|t - c.re|)⁻¹ ≤ 1 / √σ := by
        rw [one_div]
        exact inv_anti₀ (Real.sqrt_pos.2 hσ) (Real.sqrt_le_sqrt hlt.le)
      exact (ENNReal.ofReal_le_ofReal this).trans (le_add_right (le_add_right le_rfl))
  have hae : ∀ᵐ t ∂gaussianReal 0 (σ ^ 2).toNNReal, t ≠ c.re := by
    have := nullSingletonClass_gaussianReal (μ := 0) (sq_toNNReal_ne_zero hσ)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton c.re)] with t ht
    simpa using ht
  have hK : ∀ m : ℝ, ∫⁻ u, ψ u ∂gaussianReal m (σ ^ 2).toNNReal ≤
      ENNReal.ofReal ((√(2 * Real.pi * σ ^ 2))⁻¹ * (2 * √σ)) :=
    fun m => lintegral_Ioc_rpow_gaussian hσ m
  have hs : 0 < √σ := Real.sqrt_pos.2 hσ
  have hpi : 2 ≤ √(2 * Real.pi) :=
    (Real.le_sqrt' (by norm_num)).2 (by nlinarith [Real.two_le_pi])
  have hKval : (√(2 * Real.pi * σ ^ 2))⁻¹ * (2 * √σ) ≤ 1 / √σ := by
    rw [Real.sqrt_mul (by positivity) (σ ^ 2), Real.sqrt_sq hσ.le,
      inv_mul_le_iff₀ (by positivity), mul_one_div, le_div_iff₀ hs]
    nlinarith [Real.mul_self_sqrt hσ.le]
  calc ∫⁻ t, ENNReal.ofReal √‖((t : ℂ) - c)⁻¹‖ ∂gaussianReal 0 (σ ^ 2).toNNReal
      ≤ ∫⁻ t, φ (t - c.re) ∂gaussianReal 0 (σ ^ 2).toNNReal :=
        lintegral_mono_ae (hae.mono fun t ht => hpt t ht)
    _ = ∫⁻ u, φ u ∂gaussianReal (0 - c.re) (σ ^ 2).toNNReal := by
        rw [← gaussianReal_map_sub_const,
          lintegral_map hφm (by fun_prop : Measurable fun x : ℝ => x - c.re)]
    _ = ENNReal.ofReal (1 / √σ) + ∫⁻ u, ψ u ∂gaussianReal (0 - c.re) (σ ^ 2).toNNReal +
          ∫⁻ u, ψ u ∂gaussianReal (-(0 - c.re)) (σ ^ 2).toNNReal := by
        have hψn : Measurable fun u => ψ (-u) := hψm.comp measurable_neg
        have e1 : ∫⁻ u, φ u ∂gaussianReal (0 - c.re) (σ ^ 2).toNNReal =
            ∫⁻ u, (ENNReal.ofReal (1 / √σ) + ψ u) ∂gaussianReal (0 - c.re) (σ ^ 2).toNNReal +
              ∫⁻ u, ψ (-u) ∂gaussianReal (0 - c.re) (σ ^ 2).toNNReal :=
          lintegral_add_right _ hψn
        have e2 : ∫⁻ u, (ENNReal.ofReal (1 / √σ) + ψ u)
              ∂gaussianReal (0 - c.re) (σ ^ 2).toNNReal =
            ∫⁻ _, ENNReal.ofReal (1 / √σ) ∂gaussianReal (0 - c.re) (σ ^ 2).toNNReal +
              ∫⁻ u, ψ u ∂gaussianReal (0 - c.re) (σ ^ 2).toNNReal :=
          lintegral_add_left measurable_const _
        have e3 : ∫⁻ u, ψ (-u) ∂gaussianReal (0 - c.re) (σ ^ 2).toNNReal =
            ∫⁻ u, ψ u ∂gaussianReal (-(0 - c.re)) (σ ^ 2).toNNReal := by
          rw [← gaussianReal_map_neg, lintegral_map hψm measurable_neg]
        rw [e1, e2, e3, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (1 / √σ) + ENNReal.ofReal (1 / √σ) + ENNReal.ofReal (1 / √σ) := by
        gcongr
        · exact (hK _).trans (ENNReal.ofReal_le_ofReal hKval)
        · exact (hK _).trans (ENNReal.ofReal_le_ofReal hKval)
    _ = ENNReal.ofReal (3 / √σ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- The set where `∂_R F` vanishes and `∂_{R ∪ S} F` does not is null, as for "a nonzero
polynomial vanishes on a set of measure zero" after (31.6) [low:H:6]. -/
private lemma measure_partialS_zero {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (a : Finset (Fin n) → ℂ)
    (S : Finset (Fin n)) : ∀ R : Finset (Fin n), Disjoint R S →
      (Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal)
        {x | partialS a R (fun k => (x k : ℂ)) = 0 ∧
          partialS a (R ∪ S) (fun k => (x k : ℂ)) ≠ 0} = 0 := by
  induction S using Finset.induction_on with
  | empty => intro R _; simp
  | insert i S hi ih =>
    intro R hRS
    have hiR : i ∉ R := fun h => Finset.disjoint_left.1 hRS h (Finset.mem_insert_self i S)
    have hRS' : Disjoint (insert i R) S := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hi, hRS.mono_right (Finset.subset_insert i S)⟩
    rw [Finset.union_insert, ← Finset.insert_union]
    set μ := gaussianReal 0 (σ ^ 2).toNNReal
    set B : Set (Fin n → ℝ) := {x | partialS a (insert i R) (fun k => (x k : ℂ)) ≠ 0 ∧
        partialS a R (fun k => (x k : ℂ)) = 0} with hB
    have hBm : MeasurableSet B :=
      ((continuous_partialS a (insert i R)).measurable (measurableSet_singleton 0)).compl.inter
        ((continuous_partialS a R).measurable (measurableSet_singleton 0))
    have hB0 : (Measure.pi fun _ : Fin n => μ) B = 0 := by
      rw [← lintegral_indicator_one hBm, lintegral_pi_update _ (measurable_one.indicator hBm) i]
      have hzero : ∀ x : Fin n → ℝ, ∫⁻ t, B.indicator 1 (Function.update x i t) ∂μ = 0 := by
        intro x
        set G := partialS a (insert i R) (fun k => (x k : ℂ))
        set P0 := partialS a R (fun k => ((Function.update x i 0 k : ℝ) : ℂ))
        have := nullSingletonClass_gaussianReal (μ := 0) (sq_toNNReal_ne_zero hσ)
        have hae : ∀ᵐ t ∂μ, t ≠ (-P0 / G).re := by
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (-P0 / G).re)]
            with t ht
          simpa using ht
        rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
        filter_upwards [hae] with t ht
        rw [Set.indicator_of_notMem]
        rintro ⟨hG, hP⟩
        rw [partialS_ofReal_update_of_mem a (Finset.mem_insert_self i R)] at hG
        rw [partialS_ofReal_update a hiR] at hP
        apply ht
        have : (t : ℂ) = -P0 / G := by
          rw [eq_div_iff hG]
          linear_combination hP
        rw [← this, Complex.ofReal_re]
      simp [hzero]
    refine measure_mono_null ?_ (measure_union_null (ih (insert i R) hRS') hB0)
    intro x ⟨hP, hT⟩
    by_cases hG : partialS a (insert i R) (fun k => (x k : ℂ)) = 0
    · exact Or.inl ⟨hG, hT⟩
    · exact Or.inr ⟨hG, hP⟩

/-- The chain moment `E |∂_{R ∪ S} F / ∂_R F|^{1/2} ≤ (3 / √σ)^{|S|}`, by induction on `|S|`
as in the proof of (31.6) [low:H:6]. -/
private lemma lintegral_sqrt_ratio_le {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (a : Finset (Fin n) → ℂ)
    (S : Finset (Fin n)) : ∀ R : Finset (Fin n), Disjoint R S →
      ∫⁻ x, ENNReal.ofReal √‖partialS a (R ∪ S) (fun k => (x k : ℂ)) /
          partialS a R (fun k => (x k : ℂ))‖
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal) ≤
      ENNReal.ofReal ((3 / √σ) ^ S.card) := by
  induction S using Finset.induction_on with
  | empty =>
    intro R _
    simp only [Finset.union_empty, Finset.card_empty, pow_zero]
    calc _ ≤ ∫⁻ _, (1 : ENNReal)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal) := by
          refine lintegral_mono fun x => ?_
          rw [ENNReal.ofReal_le_one, Real.sqrt_le_one]
          by_cases h : partialS a R (fun k => (x k : ℂ)) = 0
          · simp [h]
          · simp [div_self h]
      _ = _ := by simp
  | insert i S hi ih =>
    intro R hRS
    have hiR : i ∉ R := fun h => Finset.disjoint_left.1 hRS h (Finset.mem_insert_self i S)
    have hRS' : Disjoint (insert i R) S := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hi, hRS.mono_right (Finset.subset_insert i S)⟩
    rw [Finset.union_insert, ← Finset.insert_union]
    set μ := gaussianReal 0 (σ ^ 2).toNNReal
    rw [lintegral_pi_update _ (measurable_sqrt_ratio a _ _) i]
    have hnull := measure_partialS_zero hσ a S (insert i R) hRS'
    have hpt : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ),
        ∫⁻ t, ENNReal.ofReal
            √‖partialS a (insert i R ∪ S) (fun k => ((Function.update x i t k : ℝ) : ℂ)) /
              partialS a R (fun k => ((Function.update x i t k : ℝ) : ℂ))‖ ∂μ ≤
          ENNReal.ofReal (3 / √σ) * ENNReal.ofReal
            √‖partialS a (insert i R ∪ S) (fun k => (x k : ℂ)) /
              partialS a (insert i R) (fun k => (x k : ℂ))‖ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
      set G := partialS a (insert i R) (fun k => (x k : ℂ)) with hGdef
      set T := partialS a (insert i R ∪ S) (fun k => (x k : ℂ)) with hTdef
      set P0 := partialS a R (fun k => ((Function.update x i 0 k : ℝ) : ℂ))
      have hT : ∀ t : ℝ, partialS a (insert i R ∪ S)
          (fun k => ((Function.update x i t k : ℝ) : ℂ)) = T := fun t =>
        partialS_ofReal_update_of_mem a
          (Finset.mem_union_left _ (Finset.mem_insert_self i R)) x t
      have hP : ∀ t : ℝ, partialS a R (fun k => ((Function.update x i t k : ℝ) : ℂ)) =
          P0 + t * G := fun t => partialS_ofReal_update a hiR x t
      simp_rw [hT, hP]
      by_cases hG : G = 0
      · have hT0 : T = 0 := by
          by_contra h
          exact hx ⟨hG, h⟩
        simp [hT0]
      · have hfac : ∀ t : ℝ, ENNReal.ofReal √‖T / (P0 + t * G)‖ =
            ENNReal.ofReal √‖T / G‖ * ENNReal.ofReal √‖((t : ℂ) - -P0 / G)⁻¹‖ := by
          intro t
          have hid : T / (P0 + t * G) = T / G * ((t : ℂ) - -P0 / G)⁻¹ := by
            have e : (t : ℂ) - -P0 / G = (P0 + t * G) / G := by
              rw [eq_div_iff hG, sub_mul, div_mul_cancel₀ _ hG]
              ring
            rw [e, inv_div, div_mul_div_comm, mul_comm T G, mul_div_mul_left _ _ hG]
          rw [hid, norm_mul, Real.sqrt_mul (norm_nonneg _),
            ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        simp_rw [hfac]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
        exact mul_le_mul_left (lintegral_inv_sqrt_gaussian hσ _) _
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (3 / √σ) * ENNReal.ofReal
            √‖partialS a (insert i R ∪ S) (fun k => (x k : ℂ)) /
              partialS a (insert i R) (fun k => (x k : ℂ))‖
            ∂(Measure.pi fun _ : Fin n => μ) := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (3 / √σ) * ∫⁻ x, ENNReal.ofReal
            √‖partialS a (insert i R ∪ S) (fun k => (x k : ℂ)) /
              partialS a (insert i R) (fun k => (x k : ℂ))‖
            ∂(Measure.pi fun _ : Fin n => μ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 / √σ) * ENNReal.ofReal ((3 / √σ) ^ S.card) := by
          gcongr
          exact ih (insert i R) hRS'
      _ = ENNReal.ofReal ((3 / √σ) ^ (insert i S).card) := by
          rw [← ENNReal.ofReal_mul (by positivity), Finset.card_insert_of_notMem hi, pow_succ']

/-- (31.6): the chain moment `E |∂_S F(X) / F(X)|^{1/2} ≤ (C₀ / √σ)^{|S|}`. -/
theorem chain_ratio_moment :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n : ℕ) (σ : ℝ), 0 < σ →
      ∀ (a : Finset (Fin n) → ℂ) (S : Finset (Fin n)),
        ∫⁻ x, ENNReal.ofReal
            √‖partialS a S (fun i => (x i : ℂ)) / multiaffine a (fun i => (x i : ℂ))‖
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal) ≤
        ENNReal.ofReal ((C₀ / √σ) ^ S.card) := by
  refine ⟨3, by norm_num, fun n σ hσ a S => ?_⟩
  have h := lintegral_sqrt_ratio_le hσ a S ∅ (Finset.disjoint_empty_left S)
  simpa only [Finset.empty_union, partialS_empty_eq] using h

/-- Markov's inequality and the union over subsets after (31.6): outside
probability `1/t`, `|∂_S F(X)| ≤ |F(X)| t² (C₁ n⁴ / σ)^{|S|}` for every nonempty `S`. -/
theorem derivative_union_bound :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (n : ℕ) (σ : ℝ), 0 < σ → ∀ (a : Finset (Fin n) → ℂ), a ≠ 0 →
      ∀ t : ℝ, 0 < t →
        (Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal)
            {x | ∃ S : Finset (Fin n), S.Nonempty ∧
              ‖multiaffine a (fun i => (x i : ℂ))‖ * t ^ 2 * (C₁ * n ^ 4 / σ) ^ S.card <
                ‖partialS a S (fun i => (x i : ℂ))‖} ≤
          ENNReal.ofReal (1 / t) := by
  refine ⟨36, by norm_num, fun n σ hσ a _ t ht => ?_⟩
  set μP := Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal with hμP
  set K : ℝ := 36 * n ^ 4 / σ with hK
  set q : ℝ := 1 / (2 * (n : ℝ) ^ 2) with hq
  set f : Finset (Fin n) → (Fin n → ℝ) → ENNReal := fun S x => ENNReal.ofReal
    √‖partialS a S (fun i => (x i : ℂ)) / multiaffine a (fun i => (x i : ℂ))‖ with hf
  set Z : Finset (Fin n) → Set (Fin n → ℝ) := fun S =>
    {x | multiaffine a (fun i => (x i : ℂ)) = 0 ∧ partialS a S (fun i => (x i : ℂ)) ≠ 0}
    with hZ
  set M : Finset (Fin n) → Set (Fin n → ℝ) := fun S =>
    {x | ENNReal.ofReal (t * √K ^ S.card) ≤ f S x} with hM
  have hK0 : 0 ≤ K := by positivity
  have hsub : {x : Fin n → ℝ | ∃ S : Finset (Fin n), S.Nonempty ∧
      ‖multiaffine a (fun i => (x i : ℂ))‖ * t ^ 2 * K ^ S.card <
        ‖partialS a S (fun i => (x i : ℂ))‖} ⊆
      ⋃ S ∈ Finset.univ.filter Finset.Nonempty, (Z S ∪ M S) := by
    rintro x ⟨S, hSne, hlt⟩
    refine Set.mem_iUnion₂.2 ⟨S, by simpa using hSne, ?_⟩
    by_cases hF : multiaffine a (fun i => (x i : ℂ)) = 0
    · refine Or.inl ⟨hF, fun h0 => ?_⟩
      rw [h0, hF] at hlt
      simp at hlt
    · refine Or.inr (ENNReal.ofReal_le_ofReal ?_)
      have hFpos : 0 < ‖multiaffine a (fun i => (x i : ℂ))‖ := norm_pos_iff.2 hF
      have h1 : t ^ 2 * K ^ S.card <
          ‖partialS a S (fun i => (x i : ℂ)) / multiaffine a (fun i => (x i : ℂ))‖ := by
        rw [norm_div, lt_div_iff₀ hFpos]
        linarith [show t ^ 2 * K ^ S.card * ‖multiaffine a (fun i => (x i : ℂ))‖ =
          ‖multiaffine a (fun i => (x i : ℂ))‖ * t ^ 2 * K ^ S.card by ring]
      have h2 : (t * √K ^ S.card) ^ 2 = t ^ 2 * K ^ S.card := by
        rw [mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, Real.sq_sqrt hK0]
      exact ((Real.lt_sqrt (by positivity)).2 (h2 ▸ h1)).le
  have hS : ∀ S ∈ Finset.univ.filter Finset.Nonempty,
      μP (Z S ∪ M S) ≤ ENNReal.ofReal (1 / t * q ^ S.card) := by
    intro S hSmem
    have hSne : S.Nonempty := (Finset.mem_filter.1 hSmem).2
    obtain ⟨j, _⟩ := hSne
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos j)
    have hs : 0 < √σ := Real.sqrt_pos.2 hσ
    have hsqrtK : √K = 6 * n ^ 2 / √σ := by
      rw [hK, Real.sqrt_div' _ hσ.le, show (36 : ℝ) * n ^ 4 = (6 * n ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hpos : 0 < t * √K ^ S.card := by rw [hsqrtK]; positivity
    have hZ0 : μP (Z S) = 0 := by
      have h := measure_partialS_zero hσ a S ∅ (Finset.disjoint_empty_left S)
      simpa only [Finset.empty_union, partialS_empty_eq] using h
    have hfm : Measurable (f S) := by
      have h := measurable_sqrt_ratio a S ∅
      simpa only [partialS_empty_eq] using h
    have hmom : ∫⁻ x, f S x ∂μP ≤ ENNReal.ofReal ((3 / √σ) ^ S.card) := by
      have h := lintegral_sqrt_ratio_le hσ a S ∅ (Finset.disjoint_empty_left S)
      simpa only [Finset.empty_union, partialS_empty_eq] using h
    calc μP (Z S ∪ M S) ≤ μP (Z S) + μP (M S) := measure_union_le _ _
      _ = μP (M S) := by rw [hZ0, zero_add]
      _ ≤ (∫⁻ x, f S x ∂μP) / ENNReal.ofReal (t * √K ^ S.card) :=
          meas_ge_le_lintegral_div hfm.aemeasurable (ENNReal.ofReal_pos.2 hpos).ne'
            ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((3 / √σ) ^ S.card) / ENNReal.ofReal (t * √K ^ S.card) := by
          gcongr
      _ = ENNReal.ofReal ((3 / √σ) ^ S.card / (t * √K ^ S.card)) :=
          (ENNReal.ofReal_div_of_pos hpos).symm
      _ = ENNReal.ofReal (1 / t * q ^ S.card) := by
          congr 1
          have h3 : 3 / √σ = 6 * n ^ 2 / √σ * (1 / (2 * n ^ 2)) := by
            field_simp
            ring
          have hA : (6 * n ^ 2 / √σ) ^ S.card ≠ 0 := by positivity
          rw [hsqrtK, hq, h3, mul_pow, mul_comm t, mul_div_mul_left _ _ hA]
          ring
  have hq0 : 0 ≤ q := by positivity
  have hnq : (n : ℝ) * q ≤ 1 / 2 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
      rw [hq, mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
  have hq1 : q ≤ 1 / 2 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp [hq]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
      nlinarith
  have hall : ∑ S : Finset (Fin n), q ^ S.card = (q + 1) ^ n := by
    have h := Finset.prod_add (fun _ : Fin n => q) (fun _ => (1 : ℝ)) Finset.univ
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one,
      Finset.powerset_univ] at h
    exact h.symm
  have hempty : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.Nonempty),
      q ^ S.card = 1 := by
    rw [show Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.Nonempty) = {∅} by
      ext S
      simp [Finset.not_nonempty_iff_eq_empty]]
    simp
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ Finset.Nonempty
    (fun S : Finset (Fin n) => q ^ S.card)
  have hpow : (q + 1) ^ n ≤ 2 := by
    have h1 : 1 + n * (-q) ≤ (1 + -q) ^ n := one_add_mul_le_pow (by linarith) n
    have h2 : (q + 1) ^ n * (1 + -q) ^ n ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have h3 : 0 ≤ (q + 1) ^ n := by positivity
    nlinarith
  have hsum : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
      1 / t * q ^ S.card ≤ 1 / t := by
    rw [← Finset.mul_sum]
    have : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
        q ^ S.card ≤ 1 := by linarith
    have ht' : 0 ≤ 1 / t := by positivity
    nlinarith
  calc μP {x | ∃ S : Finset (Fin n), S.Nonempty ∧
          ‖multiaffine a (fun i => (x i : ℂ))‖ * t ^ 2 * K ^ S.card <
            ‖partialS a S (fun i => (x i : ℂ))‖}
      ≤ μP (⋃ S ∈ Finset.univ.filter Finset.Nonempty, (Z S ∪ M S)) := measure_mono hsub
    _ ≤ ∑ S ∈ Finset.univ.filter Finset.Nonempty, μP (Z S ∪ M S) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ Finset.univ.filter Finset.Nonempty, ENNReal.ofReal (1 / t * q ^ S.card) :=
        Finset.sum_le_sum hS
    _ = ENNReal.ofReal (∑ S ∈ Finset.univ.filter Finset.Nonempty, 1 / t * q ^ S.card) :=
        (ENNReal.ofReal_sum_of_nonneg fun S _ => by positivity).symm
    _ ≤ ENNReal.ofReal (1 / t) := ENNReal.ofReal_le_ofReal hsum

end Anderson2D.TwoGauss
