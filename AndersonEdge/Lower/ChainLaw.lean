module

public import Anderson2D.TwoGauss.Multiaffine
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Anderson2D.TwoGauss.ChainMoment

/-!
# Derivatives of a multiaffine polynomial under a product law (§40.1)

(40.3) [eq:D14] for every product law whose coordinates have a bounded half moment `sup_z E|x −
z|^{−1/2}`; the uniform law of (39.3) [eq:D10] and the Gaussian law are instances.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Anderson2D.TwoGauss

noncomputable section

namespace AndersonEdge.Lower

/-- The uniform law on `[−a, a]`, the law of one coordinate of `X^{(1)}` in (39.3) [eq:D10]. -/
def intervalLaw (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (2 * a)⁻¹ • volume.restrict (Set.Icc (-a) a)

/-- `E|x − z|^{−1/2} ≤ A` for every complex `z`, §40.1. -/
def HalfMoment (μ : Measure ℝ) (A : ℝ) : Prop :=
  ∀ z : ℂ, ∫⁻ x, (ENNReal.ofReal √‖(x : ℂ) - z‖)⁻¹ ∂μ ≤ ENNReal.ofReal A

/-! ### The uniform law -/

/-- `∫_{−a}^{a} |u|^{−1/2} du ≤ 4√a`. -/
private lemma chainLaw_lintegral_centered_le {a : ℝ} (ha : 0 < a) :
    ∫⁻ u in Set.Icc (-a) a, (ENNReal.ofReal √|u|)⁻¹ ≤ ENNReal.ofReal (4 * √a) := by
  set h : ℝ → ENNReal :=
    (Set.Ioc 0 a).indicator (fun u => ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)))) with hh
  have hhm : Measurable h :=
    (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Ioc
  have hval : ∫⁻ u, h u = ENNReal.ofReal (2 * √a) := by
    have hint : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 a) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have hv : ∫ u in Set.Ioc 0 a, u ^ (-(1 / 2 : ℝ)) = 2 * √a := by
      rw [← intervalIntegral.integral_of_le ha.le, integral_rpow (Or.inl (by norm_num)),
        Real.sqrt_eq_rpow]
      norm_num [Real.zero_rpow]
      ring
    rw [hh, lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => Real.rpow_nonneg hu.1.le _), hv]
  have hpt : ∀ v : ℝ, 0 < v → v ≤ a → (ENNReal.ofReal √v)⁻¹ = h v := by
    intro v hv hva
    have hmem : v ∈ Set.Ioc 0 a := ⟨hv, hva⟩
    rw [hh, Set.indicator_of_mem hmem, ← ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 hv),
      Real.sqrt_eq_rpow, ← Real.rpow_neg hv.le]
  have hae : ∀ᵐ u ∂volume.restrict (Set.Icc (-a) a),
      (ENNReal.ofReal √|u|)⁻¹ ≤ h u + h (-u) := by
    have h0 : ∀ᵐ u ∂volume.restrict (Set.Icc (-a) a), u ≠ (0 : ℝ) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℝ))] with u hu
      simpa using hu
    filter_upwards [h0, ae_restrict_mem measurableSet_Icc] with u hu hmem
    rcases lt_or_gt_of_ne hu with hn | hp
    · rw [abs_of_neg hn, hpt (-u) (by linarith) (by linarith [hmem.1])]
      exact le_add_self
    · rw [abs_of_pos hp, hpt u hp hmem.2]
      exact le_self_add
  have hneg : ∫⁻ u, h (-u) = ∫⁻ u, h u := lintegral_neg_eq_self h
  calc ∫⁻ u in Set.Icc (-a) a, (ENNReal.ofReal √|u|)⁻¹
      ≤ ∫⁻ u in Set.Icc (-a) a, (h u + h (-u)) := lintegral_mono_ae hae
    _ ≤ ∫⁻ u, (h u + h (-u)) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (2 * √a) + ENNReal.ofReal (2 * √a) := by
        rw [lintegral_add_left hhm, hneg, hval]
    _ = ENNReal.ofReal (4 * √a) := by
        have h2 : 4 * √a = 2 * √a + 2 * √a := by ring
        rw [h2, ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Among the intervals of length `2a`, the centred one carries the largest integral of an
antitone function of `|u|`. -/
private lemma chainLaw_lintegral_shift_le (a r : ℝ) {φ : ℝ → ENNReal} (hφ : Antitone φ) :
    ∫⁻ x in Set.Icc (-a) a, φ |x - r| ≤ ∫⁻ u in Set.Icc (-a) a, φ |u| := by
  set g : ℝ → ENNReal := fun u => φ |u| with hg
  have hgm : Measurable g := hφ.measurable.comp measurable_norm
  set S : Set ℝ := Set.Icc (-a - r) (a - r) with hS
  set T : Set ℝ := Set.Icc (-a) a with hT
  have hSm : MeasurableSet S := measurableSet_Icc
  have hTm : MeasurableSet T := measurableSet_Icc
  have hshift : ∫⁻ x in T, g (x - r) = ∫⁻ u in S, g u := by
    rw [← lintegral_indicator hTm, ← lintegral_indicator hSm,
      ← lintegral_sub_right_eq_self (S.indicator g) r]
    refine lintegral_congr fun x => ?_
    have hiff : x - r ∈ S ↔ x ∈ T := by
      simp only [hS, hT, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.2 hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.1 hx)]
  have hvol : volume S = volume T := by
    have h2 : a - r - (-a - r) = a - -a := by ring
    rw [hS, hT, Real.volume_Icc, Real.volume_Icc, h2]
  have hfin : volume (S ∩ T) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono Set.inter_subset_right)
  have hdiff : volume (S \ T) = volume (T \ S) := by
    have h1 := measure_inter_add_sdiff (μ := volume) S hTm
    have h2 := measure_inter_add_sdiff (μ := volume) T hSm
    rw [Set.inter_comm T S, ← hvol, ← h1] at h2
    exact ((ENNReal.add_right_inj hfin).1 h2).symm
  have hout : ∫⁻ u in S \ T, g u ≤ φ a * volume (S \ T) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun u hu => hφ ?_
    by_contra hlt
    have := abs_le.1 (le_of_lt (not_le.1 hlt))
    exact hu.2 ⟨this.1, this.2⟩
  have hin : φ a * volume (T \ S) ≤ ∫⁻ u in T \ S, g u := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono hgm fun u hu => hφ (abs_le.2 ⟨hu.1.1, hu.1.2⟩)
  calc ∫⁻ x in T, g (x - r) = ∫⁻ u in S, g u := hshift
    _ = (∫⁻ u in S ∩ T, g u) + ∫⁻ u in S \ T, g u :=
        (lintegral_inter_add_sdiff g S hTm).symm
    _ ≤ (∫⁻ u in S ∩ T, g u) + ∫⁻ u in T \ S, g u := by
        refine add_le_add le_rfl (hout.trans ?_)
        rw [hdiff]
        exact hin
    _ = ∫⁻ u in T, g u := by
        rw [Set.inter_comm, lintegral_inter_add_sdiff g T hSm]

/-- The uniform law on `[−a, a]` is a probability law with half moment `2/√a`, attained at `z = 0`.
-/
theorem halfMoment_interval {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (intervalLaw a) ∧ HalfMoment (intervalLaw a) (2 / √a) := by
  constructor
  · constructor
    have h2 : a - -a = 2 * a := by ring
    rw [intervalLaw, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, h2,
      smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  · intro z
    have hanti : Antitone fun v : ℝ => (ENNReal.ofReal √v)⁻¹ := fun _ _ h =>
      ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt h))
    have hre : ∀ x : ℝ, (ENNReal.ofReal √‖(x : ℂ) - z‖)⁻¹ ≤
        (ENNReal.ofReal √|x - z.re|)⁻¹ := fun x =>
      hanti (by simpa using Complex.abs_re_le_norm ((x : ℂ) - z))
    have hval : (2 * a)⁻¹ * (4 * √a) = 2 / √a := by
      have hs : √a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
      have ha0 : a ≠ 0 := ha.ne'
      field_simp
      rw [Real.sq_sqrt ha.le]
      ring
    rw [intervalLaw, lintegral_smul_measure, smul_eq_mul, ← hval,
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ (2 * a)⁻¹ by positivity)]
    exact mul_le_mul_right ((lintegral_mono hre).trans
      ((chainLaw_lintegral_shift_le a z.re hanti).trans (chainLaw_lintegral_centered_le ha))) _

/-! ### Derivatives of the polynomial -/

/-- `∂_∅ F = F`. -/
private lemma chainLaw_partialS_empty {n : ℕ} (a : Finset (Fin n) → ℂ) (z : Fin n → ℂ) :
    partialS a ∅ z = multiaffine a z := by
  simp [partialS, multiaffine]

/-- `∂_S F` does not depend on the coordinates in `S`. -/
private lemma chainLaw_partialS_update_mem {n : ℕ} (a : Finset (Fin n) → ℂ)
    {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S) (z : Fin n → ℂ) (w : ℂ) :
    partialS a S (Function.update z j w) = partialS a S z := by
  unfold partialS
  refine Finset.sum_congr rfl fun T _ =>
    congrArg (a T * ·) (Finset.prod_congr rfl fun k hk => ?_)
  have hkj : k ≠ j := by
    rintro rfl
    exact (Finset.mem_sdiff.1 hk).2 hj
  simp [Function.update_of_ne hkj]

/-- `∂_S F` is affine in a coordinate `i ∉ S`, with slope `∂_{S ∪ {i}} F`. -/
private lemma chainLaw_partialS_split {n : ℕ} (a : Finset (Fin n) → ℂ) {S : Finset (Fin n)}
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
      have hprod : ∏ k ∈ T \ S, z k = ∏ k ∈ T \ S, Function.update z i 0 k := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hki : k ≠ i := by
          rintro rfl
          exact hiT (Finset.mem_sdiff.1 hk).1
        simp [Function.update_of_ne hki]
      simp only [hST, hins, ↓reduceIte, mul_zero, add_zero]
      rw [hprod]
  · have hins : ¬ insert i S ⊆ T := fun h => hST ((Finset.subset_insert i S).trans h)
    simp only [hST, hins, ↓reduceIte, mul_zero, add_zero]

/-- The complex point of an updated real point. -/
private lemma chainLaw_ofReal_update {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    (fun k => ((Function.update x i t k : ℝ) : ℂ)) =
      Function.update (fun k => (x k : ℂ)) i (t : ℂ) := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [Function.update_of_ne hk]

/-- `∂_S F` at real points does not depend on the coordinates in `S`. -/
private lemma chainLaw_partialS_real_mem {n : ℕ} (a : Finset (Fin n) → ℂ)
    {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S) (x : Fin n → ℝ) (t : ℝ) :
    partialS a S (fun k => ((Function.update x j t k : ℝ) : ℂ)) =
      partialS a S (fun k => (x k : ℂ)) := by
  rw [chainLaw_ofReal_update]
  exact chainLaw_partialS_update_mem a hj _ _

/-- `∂_S F` at real points is affine in a coordinate `i ∉ S`. -/
private lemma chainLaw_partialS_real_affine {n : ℕ} (a : Finset (Fin n) → ℂ)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (x : Fin n → ℝ) (t : ℝ) :
    partialS a S (fun k => ((Function.update x i t k : ℝ) : ℂ)) =
      partialS a S (fun k => ((Function.update x i 0 k : ℝ) : ℂ)) +
        (t : ℂ) * partialS a (insert i S) (fun k => (x k : ℂ)) := by
  rw [chainLaw_partialS_split a hi, chainLaw_partialS_real_mem a (Finset.mem_insert_self i S),
    chainLaw_ofReal_update, chainLaw_ofReal_update, Function.update_idem]
  simp

/-- `∂_S F` is continuous at real points. -/
private lemma chainLaw_continuous_partialS {n : ℕ} (a : Finset (Fin n) → ℂ)
    (S : Finset (Fin n)) : Continuous fun x : Fin n → ℝ => partialS a S (fun k => (x k : ℂ)) := by
  unfold partialS
  fun_prop

/-- Measurability of the square root of the modulus of a ratio of two derivatives. -/
private lemma chainLaw_measurable_ratio {n : ℕ} (a : Finset (Fin n) → ℂ)
    (S R : Finset (Fin n)) :
    Measurable fun x : Fin n → ℝ => ENNReal.ofReal
      √‖partialS a S (fun k => (x k : ℂ)) / partialS a R (fun k => (x k : ℂ))‖ :=
  (((chainLaw_continuous_partialS a S).measurable.div
    (chainLaw_continuous_partialS a R).measurable).norm.sqrt).ennreal_ofReal

/-! ### Integration of one coordinate -/

/-- Integration of one coordinate of a product of probability laws. -/
private lemma chainLaw_lintegral_update {n : ℕ} (μ : Fin n → Measure ℝ)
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

/-- A law with a bounded half moment has no atoms. -/
private lemma chainLaw_null_singleton {μ : Measure ℝ} {A : ℝ} (hμ : HalfMoment μ A) (c : ℝ) :
    μ {c} = 0 := by
  by_contra hc
  have h1 : ∫⁻ x, ({c} : Set ℝ).indicator (fun _ => (⊤ : ENNReal)) x ∂μ ≤ ENNReal.ofReal A := by
    refine le_trans (lintegral_mono fun x => ?_) (hμ c)
    by_cases hx : x ∈ ({c} : Set ℝ)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      simp
    · simp [Set.indicator_of_notMem hx]
  rw [lintegral_indicator_const (measurableSet_singleton c), ENNReal.top_mul hc, top_le_iff] at h1
  exact ENNReal.ofReal_ne_top h1

/-- The half moment bounds the integral of `|(x − c)⁻¹|^{1/2}`. -/
private lemma chainLaw_lintegral_inv_le {μ : Measure ℝ} {A : ℝ} (hμ : HalfMoment μ A) (c : ℂ) :
    ∫⁻ t, ENNReal.ofReal √‖((t : ℂ) - c)⁻¹‖ ∂μ ≤ ENNReal.ofReal A := by
  refine le_trans (lintegral_mono fun t => ?_) (hμ c)
  by_cases h : (t : ℂ) - c = 0
  · simp [h]
  · rw [norm_inv, Real.sqrt_inv,
      ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 (norm_pos_iff.2 h))]

/-! ### The chain moment -/

/-- The set where `∂_R F` vanishes and `∂_{R ∪ S} F` does not is null for a product of laws
without atoms. -/
private lemma chainLaw_measure_zeros {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (h0 : ∀ i (c : ℝ), μ i {c} = 0)
    (a : Finset (Fin n) → ℂ) (S : Finset (Fin n)) : ∀ R : Finset (Fin n), Disjoint R S →
      Measure.pi μ {x | partialS a R (fun k => (x k : ℂ)) = 0 ∧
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
    set B : Set (Fin n → ℝ) := {x | partialS a (insert i R) (fun k => (x k : ℂ)) ≠ 0 ∧
        partialS a R (fun k => (x k : ℂ)) = 0} with hB
    have hBm : MeasurableSet B :=
      ((chainLaw_continuous_partialS a (insert i R)).measurable
        (measurableSet_singleton 0)).compl.inter
          ((chainLaw_continuous_partialS a R).measurable (measurableSet_singleton 0))
    have hB0 : Measure.pi μ B = 0 := by
      rw [← lintegral_indicator_one hBm,
        chainLaw_lintegral_update _ (measurable_one.indicator hBm) i]
      have hzero : ∀ x : Fin n → ℝ, ∫⁻ t, B.indicator 1 (Function.update x i t) ∂μ i = 0 := by
        intro x
        set G := partialS a (insert i R) (fun k => (x k : ℂ))
        set P0 := partialS a R (fun k => ((Function.update x i 0 k : ℝ) : ℂ))
        have hae : ∀ᵐ t ∂μ i, t ≠ (-P0 / G).re := by
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h0 i (-P0 / G).re)] with t ht
          simpa using ht
        rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
        filter_upwards [hae] with t ht
        rw [Set.indicator_of_notMem]
        rintro ⟨hG, hP⟩
        rw [chainLaw_partialS_real_mem a (Finset.mem_insert_self i R)] at hG
        rw [chainLaw_partialS_real_affine a hiR] at hP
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

/-- `E|∂_{R ∪ S} F / ∂_R F|^{1/2} ≤ A^{|S|}`, by induction on `|S|`. -/
private lemma chainLaw_lintegral_ratio_le {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {A : ℝ} (hA : 0 ≤ A) (hμ : ∀ i, HalfMoment (μ i) A)
    (a : Finset (Fin n) → ℂ) (S : Finset (Fin n)) : ∀ R : Finset (Fin n), Disjoint R S →
      ∫⁻ x, ENNReal.ofReal √‖partialS a (R ∪ S) (fun k => (x k : ℂ)) /
          partialS a R (fun k => (x k : ℂ))‖ ∂Measure.pi μ ≤
        ENNReal.ofReal (A ^ S.card) := by
  induction S using Finset.induction_on with
  | empty =>
    intro R _
    simp only [Finset.union_empty, Finset.card_empty, pow_zero]
    calc _ ≤ ∫⁻ _, (1 : ENNReal) ∂Measure.pi μ := by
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
    rw [chainLaw_lintegral_update _ (chainLaw_measurable_ratio a _ _) i]
    have hnull := chainLaw_measure_zeros μ (fun j => chainLaw_null_singleton (hμ j)) a S
      (insert i R) hRS'
    have hpt : ∀ᵐ x ∂Measure.pi μ,
        ∫⁻ t, ENNReal.ofReal
            √‖partialS a (insert i R ∪ S) (fun k => ((Function.update x i t k : ℝ) : ℂ)) /
              partialS a R (fun k => ((Function.update x i t k : ℝ) : ℂ))‖ ∂μ i ≤
          ENNReal.ofReal A * ENNReal.ofReal
            √‖partialS a (insert i R ∪ S) (fun k => (x k : ℂ)) /
              partialS a (insert i R) (fun k => (x k : ℂ))‖ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
      set G := partialS a (insert i R) (fun k => (x k : ℂ)) with hGdef
      set T := partialS a (insert i R ∪ S) (fun k => (x k : ℂ)) with hTdef
      set P0 := partialS a R (fun k => ((Function.update x i 0 k : ℝ) : ℂ))
      have hT : ∀ t : ℝ, partialS a (insert i R ∪ S)
          (fun k => ((Function.update x i t k : ℝ) : ℂ)) = T := fun t =>
        chainLaw_partialS_real_mem a
          (Finset.mem_union_left _ (Finset.mem_insert_self i R)) x t
      have hP : ∀ t : ℝ, partialS a R (fun k => ((Function.update x i t k : ℝ) : ℂ)) =
          P0 + t * G := fun t => chainLaw_partialS_real_affine a hiR x t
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
        exact mul_le_mul_left (chainLaw_lintegral_inv_le (hμ i) _) _
    calc _ ≤ ∫⁻ x, ENNReal.ofReal A * ENNReal.ofReal
            √‖partialS a (insert i R ∪ S) (fun k => (x k : ℂ)) /
              partialS a (insert i R) (fun k => (x k : ℂ))‖ ∂Measure.pi μ := lintegral_mono_ae hpt
      _ = ENNReal.ofReal A * ∫⁻ x, ENNReal.ofReal
            √‖partialS a (insert i R ∪ S) (fun k => (x k : ℂ)) /
              partialS a (insert i R) (fun k => (x k : ℂ))‖ ∂Measure.pi μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal (A ^ S.card) := by
          gcongr
          exact ih (insert i R) hRS'
      _ = ENNReal.ofReal (A ^ (insert i S).card) := by
          rw [← ENNReal.ofReal_mul hA, Finset.card_insert_of_notMem hi, pow_succ']

/-- Before (40.3) [eq:D14]: `E|∂_SF/F|^{1/2} ≤ A^{|S|}` by successive conditioning. -/
theorem chain_ratio_law {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {A : ℝ}
    (hA : 0 ≤ A) (hμ : ∀ i, HalfMoment (μ i) A) (a : Finset (Fin n) → ℂ) (S : Finset (Fin n)) :
    ∫⁻ x, ENNReal.ofReal
        √‖partialS a S (fun i => (x i : ℂ)) / multiaffine a (fun i => (x i : ℂ))‖
      ∂(Measure.pi μ) ≤ ENNReal.ofReal (A ^ S.card) := by
  have h := chainLaw_lintegral_ratio_le μ hA hμ a S ∅ (Finset.disjoint_empty_left S)
  simpa only [Finset.empty_union, chainLaw_partialS_empty] using h

/-- (40.3) [eq:D14]: outside probability `1/t`, `|∂_SF| ≤ |F|t²(4n⁴A²)^{|S|}` for every nonempty
`S`; for the uniform law `4n⁴A² = 16n⁴/a`. -/
theorem derivative_union_law {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {A : ℝ} (hA : 0 < A) (hμ : ∀ i, HalfMoment (μ i) A) (a : Finset (Fin n) → ℂ) (ha : a ≠ 0)
    {t : ℝ}
    (ht : 0 < t) :
    Measure.pi μ {x | ∃ S : Finset (Fin n), S.Nonempty ∧
        ‖multiaffine a (fun i => (x i : ℂ))‖ * t ^ 2 * (4 * n ^ 4 * A ^ 2) ^ S.card <
          ‖partialS a S (fun i => (x i : ℂ))‖} ≤ ENNReal.ofReal (1 / t) := by
  set K : ℝ := 4 * n ^ 4 * A ^ 2 with hK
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
      Measure.pi μ (Z S ∪ M S) ≤ ENNReal.ofReal (1 / t * q ^ S.card) := by
    intro S hSmem
    have hSne : S.Nonempty := (Finset.mem_filter.1 hSmem).2
    obtain ⟨j, _⟩ := hSne
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos j)
    have hsqrtK : √K = 2 * n ^ 2 * A := by
      have h4 : K = (2 * n ^ 2 * A) ^ 2 := by
        rw [hK]
        ring
      rw [h4, Real.sqrt_sq (by positivity)]
    have hpos : 0 < t * √K ^ S.card := by rw [hsqrtK]; positivity
    have hZ0 : Measure.pi μ (Z S) = 0 := by
      have h := chainLaw_measure_zeros μ (fun i => chainLaw_null_singleton (hμ i)) a S ∅
        (Finset.disjoint_empty_left S)
      simpa only [Finset.empty_union, chainLaw_partialS_empty] using h
    have hfm : Measurable (f S) := by
      have h := chainLaw_measurable_ratio a S ∅
      simpa only [chainLaw_partialS_empty] using h
    have hmom : ∫⁻ x, f S x ∂Measure.pi μ ≤ ENNReal.ofReal (A ^ S.card) :=
      chain_ratio_law μ hA.le hμ a S
    calc Measure.pi μ (Z S ∪ M S)
        ≤ Measure.pi μ (Z S) + Measure.pi μ (M S) := measure_union_le _ _
      _ = Measure.pi μ (M S) := by rw [hZ0, zero_add]
      _ ≤ (∫⁻ x, f S x ∂Measure.pi μ) / ENNReal.ofReal (t * √K ^ S.card) :=
          meas_ge_le_lintegral_div hfm.aemeasurable (ENNReal.ofReal_pos.2 hpos).ne'
            ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (A ^ S.card) / ENNReal.ofReal (t * √K ^ S.card) := by
          gcongr
      _ = ENNReal.ofReal (A ^ S.card / (t * √K ^ S.card)) :=
          (ENNReal.ofReal_div_of_pos hpos).symm
      _ = ENNReal.ofReal (1 / t * q ^ S.card) := by
          have h5 : A ^ S.card / (t * √K ^ S.card) = 1 / t * q ^ S.card := by
            have hA0 : A ≠ 0 := hA.ne'
            have ht0 : t ≠ 0 := ht.ne'
            have hn0 : (n : ℝ) ≠ 0 := hn.ne'
            rw [hsqrtK, hq, mul_pow, div_pow, one_pow]
            field_simp
          rw [h5]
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
    have h6 : Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.Nonempty) = {∅} := by
      ext S
      simp [Finset.not_nonempty_iff_eq_empty]
    rw [h6]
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
  calc Measure.pi μ {x | ∃ S : Finset (Fin n), S.Nonempty ∧
          ‖multiaffine a (fun i => (x i : ℂ))‖ * t ^ 2 * K ^ S.card <
            ‖partialS a S (fun i => (x i : ℂ))‖}
      ≤ Measure.pi μ (⋃ S ∈ Finset.univ.filter Finset.Nonempty, (Z S ∪ M S)) :=
        measure_mono hsub
    _ ≤ ∑ S ∈ Finset.univ.filter Finset.Nonempty, Measure.pi μ (Z S ∪ M S) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ Finset.univ.filter Finset.Nonempty, ENNReal.ofReal (1 / t * q ^ S.card) :=
        Finset.sum_le_sum hS
    _ = ENNReal.ofReal (∑ S ∈ Finset.univ.filter Finset.Nonempty, 1 / t * q ^ S.card) :=
        (ENNReal.ofReal_sum_of_nonneg fun S _ => by positivity).symm
    _ ≤ ENNReal.ofReal (1 / t) := ENNReal.ofReal_le_ofReal hsum

end AndersonEdge.Lower
