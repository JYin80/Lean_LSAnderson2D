module

public import AndersonEdge.Profile.Density

/-!
# The first correction on the inner side

The tail `a/x` of the jumps greater than one, of `Z` and of `Z - Y`, and (9.2) [disp:density:2],
§9.3 [ss:density:3].
-/

@[expose] public section

open MeasureTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open ProbabilityTheory

/-- A function which for every `δ` in `(0, 1)` lies eventually between two functions, whose limits
tend to `r` as `δ → 0`, tends to `r`. -/
private lemma tail_squeeze {f : ℝ → ℝ} {r : ℝ} {lo up : ℝ → ℝ → ℝ} {L U : ℝ → ℝ}
    (hL : Tendsto L (𝓝[>] 0) (𝓝 r)) (hU : Tendsto U (𝓝[>] 0) (𝓝 r))
    (h : ∀ δ, 0 < δ → δ < 1 → ∀ᶠ x in atTop, lo δ x ≤ f x ∧ f x ≤ up δ x)
    (hlo : ∀ δ, 0 < δ → δ < 1 → Tendsto (lo δ) atTop (𝓝 (L δ)))
    (hup : ∀ δ, 0 < δ → δ < 1 → Tendsto (up δ) atTop (𝓝 (U δ))) :
    Tendsto f atTop (𝓝 r) := by
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨δ, h1, h2⟩ := ((hL.eventually (eventually_gt_nhds hb)).and hδ).exists
    filter_upwards [(hlo δ h2.1 h2.2).eventually (eventually_gt_nhds h1), h δ h2.1 h2.2]
      with x hx hx'
    exact hx.trans_le hx'.1
  · obtain ⟨δ, h1, h2⟩ := ((hU.eventually (eventually_lt_nhds hb)).and hδ).exists
    filter_upwards [(hup δ h2.1 h2.2).eventually (eventually_lt_nhds h1), h δ h2.1 h2.2]
      with x hx hx'
    exact hx'.2.trans_lt hx

/-- The Pareto law of scale and shape one has the tail at most `1/t` for `t > 0`, with equality for
`t ≥ 1`. -/
private lemma tail_pareto_real {t : ℝ} (ht : 0 < t) :
    (paretoMeasure 1 1).real (Set.Ioi t) ≤ 1 / t ∧
      (1 ≤ t → (paretoMeasure 1 1).real (Set.Ioi t) = 1 / t) := by
  have : IsProbabilityMeasure (paretoMeasure 1 1) :=
    isProbabilityMeasure_paretoMeasure one_pos one_pos
  have h1 : 1 ≤ t → (paretoMeasure 1 1).real (Set.Ioi t) = 1 / t := fun h => by
    have h2 : paretoMeasure 1 1 (Set.Ioi t) = ENNReal.ofReal (1 / t) := by
      rw [paretoMeasure, withDensity_apply _ measurableSet_Ioi, setLIntegral_congr_fun
        (g := fun y => ENNReal.ofReal (y ^ (-2 : ℝ))) measurableSet_Ioi (fun y hy => by
          have : (1 : ℝ) ≤ y := h.trans (le_of_lt hy)
          rw [paretoPDF_of_le this, Real.one_rpow, one_mul, one_mul, one_add_one_eq_two]),
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) ht)
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy =>
            Real.rpow_nonneg (ht.le.trans (le_of_lt hy)) _)),
        integral_Ioi_rpow_of_lt (by norm_num) ht, show (-2 : ℝ) + 1 = -1 by norm_num,
        Real.rpow_neg_one, neg_div_neg_eq, div_one, one_div]
    rw [measureReal_def, h2, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨?_, h1⟩
  rcases le_total 1 t with h | h
  · exact (h1 h).le
  · exact measureReal_le_one.trans ((one_le_div ht).2 h)

/-- Each of the independent terms has the law of scale and shape one. -/
private lemma tail_eval (t : ℝ) (i : ℕ) :
    (Measure.infinitePi fun _ : ℕ => paretoMeasure 1 1).real {ω | t < ω i} =
      (paretoMeasure 1 1).real (Set.Ioi t) := by
  have : IsProbabilityMeasure (paretoMeasure 1 1) :=
    isProbabilityMeasure_paretoMeasure one_pos one_pos
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => paretoMeasure 1 1) i).measureReal_preimage
    measurableSet_Ioi.nullMeasurableSet

/-- Two different terms both exceed `t > 0` with probability at most `1/t²`. -/
private lemma tail_pair {t : ℝ} (ht : 0 < t) {i j : ℕ} (hij : i ≠ j) :
    (Measure.infinitePi fun _ : ℕ => paretoMeasure 1 1).real {ω | t < ω i ∧ t < ω j} ≤
      1 / t * (1 / t) := by
  have : IsProbabilityMeasure (paretoMeasure 1 1) :=
    isProbabilityMeasure_paretoMeasure one_pos one_pos
  have hs : {ω : ℕ → ℝ | t < ω i ∧ t < ω j} =
      Set.pi (({i, j} : Finset ℕ) : Set ℕ) fun _ => Set.Ioi t := by
    ext ω
    simp
  have h1 := (tail_pareto_real ht).1
  rw [hs, measureReal_def, Measure.infinitePi_pi _ fun _ _ => measurableSet_Ioi,
    Finset.prod_pair hij, ENNReal.toReal_mul, ← measureReal_def]
  exact mul_le_mul h1 h1 measureReal_nonneg (by positivity)

/-- The domination `x P(ξ₁ + ⋯ + ξₙ > x) ≤ n²`: one term exceeds `x/n`, §9.3 [ss:density:3]. -/
private lemma tail_dom (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x * (Measure.infinitePi fun _ : ℕ => paretoMeasure 1 1).real
      {ω | x < ∑ i ∈ Finset.range n, ω i} ≤ (n : ℝ) ^ 2 := by
  have : IsProbabilityMeasure (paretoMeasure 1 1) :=
    isProbabilityMeasure_paretoMeasure one_pos one_pos
  have hsub : {ω : ℕ → ℝ | x < ∑ i ∈ Finset.range n, ω i} ⊆
      ⋃ i ∈ Finset.range n, {ω | x / n < ω i} := by
    intro ω hω
    by_contra h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at h
    have h1 := Finset.sum_le_card_nsmul (Finset.range n) ω (x / n) h
    rw [Finset.card_range, nsmul_eq_mul] at h1
    have h2 : (n : ℝ) * (x / n) ≤ x := by
      rcases eq_or_ne n 0 with rfl | hn
      · simpa using hx.le
      · rw [mul_div_cancel₀ x (Nat.cast_ne_zero.2 hn)]
    exact absurd hω (not_lt.2 (h1.trans h2))
  have h3 : (Measure.infinitePi fun _ : ℕ => paretoMeasure 1 1).real
      {ω | x < ∑ i ∈ Finset.range n, ω i} ≤ ∑ _i ∈ Finset.range n, 1 / (x / n) := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine Finset.sum_le_sum fun i hi =>
      (tail_eval _ i).trans_le (tail_pareto_real (div_pos hx ?_)).1
    exact Nat.cast_pos.2 (Nat.zero_lt_of_lt (Finset.mem_range.1 hi))
  refine (mul_le_mul_of_nonneg_left h3 hx.le).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div_div]
  field_simp

/-- The tail of the sum of `n` terms, `x P(ξ₁ + ⋯ + ξₙ > x) → n`, §9.3 [ss:density:3]. -/
private lemma tail_fixed (n : ℕ) :
    Tendsto (fun x : ℝ => x * (Measure.infinitePi fun _ : ℕ => paretoMeasure 1 1).real
      {ω | x < ∑ i ∈ Finset.range n, ω i}) atTop (𝓝 n) := by
  have : IsProbabilityMeasure (paretoMeasure 1 1) :=
    isProbabilityMeasure_paretoMeasure one_pos one_pos
  set π : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => paretoMeasure 1 1 with hπ
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hae : ∀ᵐ ω ∂π, ∀ i, 0 ≤ ω i := by
    have h0 : ∀ᵐ y ∂paretoMeasure 1 1, 0 ≤ y := by
      have hm : Measurable (paretoPDF 1 1) := (measurable_paretoPDFReal 1 1).ennreal_ofReal
      rw [paretoMeasure, ae_withDensity_iff hm]
      refine ae_of_all _ fun y hy => ?_
      by_contra h
      exact hy (paretoPDF_of_lt (by linarith))
    exact ae_all_iff.2 fun i =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => paretoMeasure 1 1)
        i).quasiMeasurePreserving.ae h0
  have hlow : ∀ x : ℝ, 1 ≤ x → ∑ k ∈ Finset.range n, (1 - 1 / x) ^ k ≤
      x * π.real {ω | x < ∑ i ∈ Finset.range n, ω i} := by
    intro x hx
    have hx0 : 0 < x := one_pos.trans_le hx
    set B : Set (ℕ → ℝ) := Set.pi (Finset.range n : Set ℕ) fun _ => Set.Iic x with hB
    have hBm : MeasurableSet B :=
      MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_Iic
    have h1 : π.real B = (1 - 1 / x) ^ n := by
      have h2 : (paretoMeasure 1 1).real (Set.Iic x) = 1 - 1 / x := by
        rw [← Set.compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
          (tail_pareto_real hx0).2 hx]
      rw [measureReal_def, hB, hπ, Measure.infinitePi_pi _ fun _ _ => measurableSet_Iic,
        Finset.prod_const, Finset.card_range, ENNReal.toReal_pow, ← measureReal_def, h2]
    have h3 : π.real Bᶜ ≤ π.real {ω | x < ∑ i ∈ Finset.range n, ω i} := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hae] with ω hω
      intro h
      have h' : ω ∉ B := h
      simp only [hB, Set.mem_pi, Finset.coe_range, Set.mem_Iio, Set.mem_Iic, not_forall,
        not_le] at h'
      obtain ⟨i, hi, hlt⟩ := h'
      exact hlt.trans_le (Finset.single_le_sum (fun j _ => hω j) (Finset.mem_range.2 hi))
    rw [probReal_compl_eq_one_sub hBm, h1] at h3
    have h4 := mul_neg_geom_sum (1 - 1 / x) n
    rw [sub_sub_cancel] at h4
    have h5 : ∑ k ∈ Finset.range n, (1 - 1 / x) ^ k = x * (1 - (1 - 1 / x) ^ n) := by
      rw [← h4, ← mul_assoc, mul_one_div_cancel hx0.ne', one_mul]
    rw [h5]
    exact mul_le_mul_of_nonneg_left h3 hx0.le
  have hupp : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ x : ℝ, 0 < x →
      x * π.real {ω | x < ∑ i ∈ Finset.range n, ω i} ≤
        n / (1 - δ) + (n : ℝ) ^ 4 / δ ^ 2 * x⁻¹ := by
    intro δ hδ hδ1 x hx
    have h1δ : 0 < 1 - δ := sub_pos.2 hδ1
    set A : Set (ℕ → ℝ) := ⋃ i ∈ Finset.range n, {ω | (1 - δ) * x < ω i} with hA
    set C : Set (ℕ → ℝ) := ⋃ i ∈ Finset.range n, ⋃ j ∈ (Finset.range n).erase i,
      {ω | δ * x / n < ω i ∧ δ * x / n < ω j} with hC
    have hsub : {ω : ℕ → ℝ | x < ∑ i ∈ Finset.range n, ω i} ⊆ A ∪ C := by
      intro ω hω
      have hω' : x < ∑ i ∈ Finset.range n, ω i := hω
      by_contra h
      rw [Set.mem_union, not_or] at h
      obtain ⟨hnA, hnC⟩ := h
      simp only [hA, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnA
      simp only [hC, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnC
      refine absurd hω' (not_lt.2 ?_)
      rcases eq_or_ne n 0 with hn | hn
      · simpa [hn] using hx.le
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have hq : (n : ℝ) * (δ * x / n) = δ * x := mul_div_cancel₀ _ hn'.ne'
      have hq0 : 0 ≤ δ * x / n := by positivity
      by_cases hbig : ∃ i ∈ Finset.range n, δ * x / n < ω i
      · obtain ⟨i, hi, hlt⟩ := hbig
        have h1 := Finset.sum_le_card_nsmul ((Finset.range n).erase i) ω (δ * x / n)
          fun j hj => hnC i hi j hj hlt
        rw [nsmul_eq_mul] at h1
        have h2 : (((Finset.range n).erase i).card : ℝ) * (δ * x / n) ≤ δ * x := by
          refine le_trans (mul_le_mul_of_nonneg_right ?_ hq0) hq.le
          exact_mod_cast (Finset.card_erase_le).trans (Finset.card_range n).le
        rw [← Finset.add_sum_erase _ _ hi]
        linarith [hnA i hi]
      · have h1 := Finset.sum_le_card_nsmul (Finset.range n) ω (δ * x / n)
          fun j hj => not_lt.1 fun h => hbig ⟨j, hj, h⟩
        rw [Finset.card_range, nsmul_eq_mul, hq] at h1
        exact h1.trans (mul_le_of_le_one_left hx.le hδ1.le)
    have hbA : π.real A ≤ n * (1 / ((1 - δ) * x)) := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ =>
        (tail_eval _ i).trans_le (tail_pareto_real (mul_pos h1δ hx)).1).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hbC : π.real C ≤ n * (n * (1 / (δ * x / n) * (1 / (δ * x / n)))) := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      have h1 : ∀ i ∈ Finset.range n,
          π.real (⋃ j ∈ (Finset.range n).erase i,
            {ω | δ * x / n < ω i ∧ δ * x / n < ω j}) ≤
          (n : ℝ) * (1 / (δ * x / n) * (1 / (δ * x / n))) := by
        intro i hi
        have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.zero_lt_of_lt (Finset.mem_range.1 hi))
        have hq : 0 < δ * x / n := by positivity
        refine (measureReal_biUnion_finset_le _ _).trans ?_
        refine (Finset.sum_le_sum fun j hj =>
          tail_pair hq (Finset.ne_of_mem_erase hj).symm).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_erase_le).trans (Finset.card_range n).le
      refine (Finset.sum_le_sum h1).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h6 := (measureReal_mono (μ := π) hsub).trans
      ((measureReal_union_le A C).trans (add_le_add hbA hbC))
    refine (mul_le_mul_of_nonneg_left h6 hx.le).trans_eq ?_
    rcases eq_or_ne n 0 with hn | hn
    · simp [hn]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have hx' := hx.ne'
    have hδ' := hδ.ne'
    have h1δ' := h1δ.ne'
    field_simp
  refine tail_squeeze (lo := fun _ x => ∑ k ∈ Finset.range n, (1 - 1 / x) ^ k)
    (up := fun δ x => n / (1 - δ) + (n : ℝ) ^ 4 / δ ^ 2 * x⁻¹)
    (L := fun _ => (n : ℝ)) (U := fun δ => (n : ℝ) / (1 - δ)) tendsto_const_nhds ?_ ?_ ?_ ?_
  · have h : ContinuousAt (fun δ : ℝ => (n : ℝ) / (1 - δ)) 0 :=
      continuousAt_const.div (by fun_prop) (by norm_num)
    have h' := h.tendsto
    rw [sub_zero, div_one] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  · intro δ hδ hδ1
    filter_upwards [eventually_ge_atTop 1] with x hx
    exact ⟨hlow x hx, hupp δ hδ hδ1 x (one_pos.trans_le hx)⟩
  · intro _ _ _
    have h : Tendsto (fun x : ℝ => 1 - 1 / x) atTop (𝓝 1) := by
      simpa only [one_div, sub_zero] using tendsto_inv_atTop_zero.const_sub (1 : ℝ)
    have h' := tendsto_finsetSum (Finset.range n) fun k _ => h.pow k
    simpa only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using h'
  · intro δ _ _
    have h := (tendsto_inv_atTop_zero.const_mul ((n : ℝ) ^ 4 / δ ^ 2)).const_add
      ((n : ℝ) / (1 - δ))
    rwa [mul_zero, add_zero] at h

/-- The sum of the first `n` terms is measurable jointly in `n` and the terms. -/
private lemma tail_measurable_sum :
    Measurable fun p : ℕ × (ℕ → ℝ) => ∑ i ∈ Finset.range p.1, p.2 i := by
  refine measurable_from_prod_countable_right fun n => ?_
  simp only
  exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i

/-- The mean of the number of terms and the summability of its second moment. -/
private lemma tail_poisson (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure r) ∧
      ∫ n : ℕ, (n : ℝ) ∂poissonMeasure r = r := by
  constructor
  · rw [integrable_poissonMeasure_iff]
    have hs := (Real.summable_pow_div_factorial (4 * (r : ℝ))).mul_left (Real.exp (-r))
    refine hs.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    have h1 : (n : ℝ) ^ 2 ≤ 4 ^ n := by
      have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
      refine (pow_le_pow_left₀ (Nat.cast_nonneg n) h2 2).trans_eq ?_
      rw [← pow_mul, mul_comm n, pow_mul]
      norm_num
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_div_assoc, mul_div_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [mul_comm ((4 : ℝ) ^ n)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · have h : HasSum (fun n : ℕ => Real.exp (-r) * (r : ℝ) ^ n / n.factorial * n) r := by
      have h0 := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
      rw [mul_one] at h0
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
      refine h0.congr_fun fun n => ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [integral_poissonMeasure]
    simp only [smul_eq_mul]
    exact h.tsum_eq

/-- The tail of a Poisson sum of mean number `r` of variables with the tail `1/x` is `r/x`,
§9.3 [ss:density:3]. -/
theorem jumpSum_tail (r : ℝ≥0) :
    Tendsto (fun x : ℝ => x * (jumpSum r 1 (Set.Ioi x)).toReal) atTop (𝓝 r) := by
  have : IsProbabilityMeasure (paretoMeasure 1 1) :=
    isProbabilityMeasure_paretoMeasure one_pos one_pos
  set π : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => paretoMeasure 1 1 with hπ
  have key : ∀ x : ℝ, x * (jumpSum r 1 (Set.Ioi x)).toReal =
      ∫ n : ℕ, x * π.real {ω | x < ∑ i ∈ Finset.range n, ω i} ∂poissonMeasure r := by
    intro x
    have h1 : jumpSum r 1 (Set.Ioi x) =
        ∫⁻ n : ℕ, π {ω | x < ∑ i ∈ Finset.range n, ω i} ∂poissonMeasure r := by
      rw [jumpSum, Measure.map_apply tail_measurable_sum measurableSet_Ioi,
        Measure.prod_apply (tail_measurable_sum measurableSet_Ioi)]
      rfl
    rw [integral_const_mul, h1]
    simp only [measureReal_def]
    rw [integral_toReal (Measurable.of_discrete).aemeasurable
      (ae_of_all _ fun n => measure_lt_top _ _)]
  simp only [key]
  rw [← (tail_poisson r).2]
  refine tendsto_integral_filter_of_dominated_convergence (fun n : ℕ => (n : ℝ) ^ 2)
    (Eventually.of_forall fun x => (Measurable.of_discrete).aestronglyMeasurable) ?_
    (tail_poisson r).1 (ae_of_all _ fun n => tail_fixed n)
  filter_upwards [eventually_gt_atTop 0] with x hx
  refine ae_of_all _ fun n => ?_
  rw [Real.norm_of_nonneg (mul_nonneg hx.le measureReal_nonneg)]
  exact tail_dom n hx

/-- An independent variable with a finite first absolute moment does not change a tail `r/x`,
§9.3 [ss:density:3]. -/
theorem tail_add {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {r : ℝ}
    (hμ : Tendsto (fun x : ℝ => x * (μ (Set.Ioi x)).toReal) atTop (𝓝 r))
    (hν : Integrable (fun y : ℝ => y) ν) :
    Tendsto (fun x : ℝ => x * ((μ.prod ν) {p | x < p.1 + p.2}).toReal) atTop (𝓝 r) := by
  have hg : ∀ c : ℝ, 0 < c →
      Tendsto (fun x : ℝ => x * μ.real (Set.Ioi (c * x))) atTop (𝓝 (r / c)) := by
    intro c hc
    refine ((hμ.comp (tendsto_id.const_mul_atTop hc)).div_const c).congr fun x => ?_
    simp only [Function.comp_apply, id_eq, measureReal_def]
    field_simp
  have htail : ∀ c : ℝ, 0 < c →
      Tendsto (fun x : ℝ => x * ν.real {y | c * x < |y|}) atTop (𝓝 0) := by
    intro c hc
    have hm : ∀ x : ℝ, MeasurableSet {y : ℝ | c * x < |y|} := fun x =>
      measurableSet_lt measurable_const (by fun_prop)
    have h1 : Tendsto (fun x : ℝ => ∫ y, {y : ℝ | c * x < |y|}.indicator (fun y => |y|) y ∂ν)
        atTop (𝓝 (∫ _, (0 : ℝ) ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun y => |y|)
        (Eventually.of_forall fun x => hν.abs.aestronglyMeasurable.indicator (hm x))
        (Eventually.of_forall fun x => ae_of_all _ fun y => ?_) hν.abs
        (ae_of_all _ fun y => ?_)
      · exact (norm_indicator_le_norm_self _ _).trans_eq (by rw [Real.norm_eq_abs, abs_abs])
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (|y| / c)] with x hx
        have h : y ∉ {y : ℝ | c * x < |y|} := by
          rw [div_le_iff₀' hc] at hx
          exact not_lt.2 hx
        rw [Set.indicator_of_notMem h]
    rw [integral_zero] at h1
    have h2 := h1.const_mul c⁻¹
    rw [mul_zero] at h2
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_ge_atTop 0] with x hx
      exact mul_nonneg hx measureReal_nonneg
    · filter_upwards [eventually_ge_atTop 0] with x hx
      rw [le_inv_mul_iff₀ hc, ← mul_assoc, mul_comm, ← smul_eq_mul, ← integral_indicator_const _
        (hm x)]
      refine integral_mono ((integrable_const _).indicator (hm x)) (hν.abs.indicator (hm x))
        fun y => ?_
      exact Set.indicator_le_indicator' fun hy => le_of_lt hy
  have htail0 : ∀ c : ℝ, 0 < c →
      Tendsto (fun x : ℝ => ν.real {y | c * x < |y|}) atTop (𝓝 0) := by
    intro c hc
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (htail c hc)
    filter_upwards [eventually_ge_atTop 1] with x hx
    exact le_mul_of_one_le_left measureReal_nonneg hx
  have hlim : ∀ s : ℝ → ℝ, ContinuousAt s 0 → s 0 = 1 →
      Tendsto (fun δ => r / s δ) (𝓝[>] 0) (𝓝 r) := by
    intro s hs hs0
    have h := (continuousAt_const (y := r)).div hs (by rw [hs0]; exact one_ne_zero)
    have h' := h.tendsto
    rw [Pi.div_apply, hs0, div_one] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  refine tail_squeeze
    (lo := fun δ x => x * μ.real (Set.Ioi ((1 + δ) * x)) * (1 - ν.real {y | δ * x < |y|}))
    (up := fun δ x => x * μ.real (Set.Ioi ((1 - δ) * x)) + x * ν.real {y | δ * x < |y|})
    (L := fun δ => r / (1 + δ)) (U := fun δ => r / (1 - δ))
    (hlim _ (by fun_prop) (add_zero 1)) (hlim _ (by fun_prop) (sub_zero 1)) ?_ ?_ ?_
  · intro δ hδ hδ1
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hm : MeasurableSet {y : ℝ | δ * x < |y|} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [← measureReal_def]
    constructor
    · rw [mul_assoc, ← probReal_compl_eq_one_sub hm, ← measureReal_prod_prod]
      refine mul_le_mul_of_nonneg_left (measureReal_mono fun p hp => ?_) hx.le
      obtain ⟨h1, h2⟩ := hp
      have h1' : (1 + δ) * x < p.1 := h1
      have h2' : |p.2| ≤ δ * x := not_lt.1 h2
      change x < p.1 + p.2
      linarith [(abs_le.1 h2').1]
    · rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hx.le
      have hsub : {p : ℝ × ℝ | x < p.1 + p.2} ⊆
          Set.Ioi ((1 - δ) * x) ×ˢ Set.univ ∪ Set.univ ×ˢ {y : ℝ | δ * x < |y|} := by
        intro p hp
        have hp' : x < p.1 + p.2 := hp
        by_cases h1 : (1 - δ) * x < p.1
        · exact Or.inl ⟨h1, Set.mem_univ _⟩
        · refine Or.inr ⟨Set.mem_univ _, ?_⟩
          change δ * x < |p.2|
          linarith [le_abs_self p.2, not_lt.1 h1]
      refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq ?_)
      rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ, mul_one,
        one_mul]
  · intro δ hδ _
    have h := (hg (1 + δ) (by linarith)).mul ((htail0 δ hδ).const_sub 1)
    rwa [sub_zero, mul_one] at h
  · intro δ hδ hδ1
    have h := (hg (1 - δ) (sub_pos.2 hδ1)).add (htail δ hδ)
    rwa [add_zero] at h

/-- The characteristic function of the sum of a Poisson number of mean `r` of independent variables
with the law `μ`. -/
private lemma tail_sum_charFun (r : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ] (θ : ℝ) :
    charFun (((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => μ)).map
        fun p => ∑ i ∈ Finset.range p.1, p.2 i) θ =
      Complex.exp (((r : ℝ) : ℂ) * (charFun μ θ - 1)) := by
  have hm : Measurable fun z : ℝ => Complex.exp ((θ : ℂ) * z * Complex.I) := by fun_prop
  have hint : Integrable (fun p : ℕ × (ℕ → ℝ) =>
      Complex.exp ((θ : ℂ) * ((∑ i ∈ Finset.range p.1, p.2 i : ℝ) : ℂ) * Complex.I))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => μ)) :=
    Integrable.of_bound (hm.comp tail_measurable_sum).aestronglyMeasurable 1
      (ae_of_all _ fun p => by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have h1 : ∀ n : ℕ,
      ∫ ω, Complex.exp ((θ : ℂ) * ((∑ i ∈ Finset.range n, ω i : ℝ) : ℂ) * Complex.I)
        ∂(Measure.infinitePi fun _ : ℕ => μ) = charFun μ θ ^ n := by
    intro n
    have hf : Measurable fun y : Finset.range n → ℝ =>
        ∏ i, Complex.exp ((θ : ℂ) * y i * Complex.I) := by
      fun_prop
    have h2 := integral_restrict_infinitePi (fun _ : ℕ => μ) (s := Finset.range n)
      hf.aestronglyMeasurable
    rw [integral_fintype_prod_eq_pow (fun x : ℝ => Complex.exp ((θ : ℂ) * x * Complex.I)),
      Fintype.card_coe, Finset.card_range] at h2
    rw [charFun_apply_real, ← h2]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Finset.restrict]
    rw [Finset.prod_coe_sort (Finset.range n) fun i => Complex.exp ((θ : ℂ) * ω i * Complex.I),
      ← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  rw [charFun_apply_real, integral_map tail_measurable_sum.aemeasurable hm.aestronglyMeasurable,
    integral_prod _ hint]
  simp only [h1]
  rw [integral_poissonMeasure]
  generalize charFun μ θ = φ
  have h3 := (NormedSpace.expSeries_div_hasSum_exp (((r : ℝ) : ℂ) * φ)).mul_left
    (Complex.exp (-((r : ℝ) : ℂ)))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add] at h3
  rw [show ((r : ℝ) : ℂ) * (φ - 1) = -((r : ℝ) : ℂ) + ((r : ℝ) : ℂ) * φ by ring, ← h3.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [Complex.real_smul]
  push_cast
  ring

/-- Integrals against the Pareto measure of shape one. -/
private lemma tail_pareto_integral {ε : ℝ} (hε : 0 < ε) (g : ℝ → ℂ) :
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

/-- The compensated integrand is integrable on `(0, 1]`, and its integral is at most `θ²` for
`|θ| ≤ 1`. -/
private lemma tail_compensated (θ : ℝ) :
    IntegrableOn (fun x : ℝ => (Complex.exp ((θ * x : ℝ) * Complex.I) - 1 -
        ((θ * x : ℝ) : ℂ) * Complex.I) / ((x ^ 2 : ℝ) : ℂ)) (Set.Ioc 0 1) ∧
      (|θ| ≤ 1 → ‖∫ x in Set.Ioc (0 : ℝ) 1, (Complex.exp ((θ * x : ℝ) * Complex.I) - 1 -
        ((θ * x : ℝ) : ℂ) * Complex.I) / ((x ^ 2 : ℝ) : ℂ)‖ ≤ θ ^ 2) := by
  constructor
  · refine (((jump_integrable 0 le_rfl θ).2).mono_set Set.Ioc_subset_Ioi_self).congr_fun
      (fun x hx => ?_) measurableSet_Ioc
    simp only [ite_eq_left hx.2]
  · intro hθ
    refine (norm_setIntegral_le_of_norm_le_const (C := θ ^ 2) measure_Ioc_lt_top
      fun x hx => ?_).trans_eq ?_
    · have hx0 : 0 < x := hx.1
      have hn : ‖((θ * x : ℝ) : ℂ) * Complex.I‖ = |θ| * x := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos hx0]
      have hle : |θ| * x ≤ 1 := (mul_le_mul hθ hx.2 hx0.le zero_le_one).trans_eq (one_mul 1)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg x),
        div_le_iff₀ (by positivity)]
      refine (Complex.norm_exp_sub_one_sub_id_le (hn ▸ hle)).trans_eq ?_
      rw [hn, mul_pow, sq_abs]
    · rw [Real.volume_real_Ioc_of_le zero_le_one, sub_zero, mul_one]

/-- The compensated jumps in `(ε, 1]`, with the drift, have a law with the exponent
`a (∫_(ε,1] (e^{iθx} - 1 - iθx) x⁻² dx + iθD)`, §9.3 [ss:density:3]. -/
private lemma tail_small {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ μ : ProbabilityMeasure ℝ, ∀ θ : ℝ, charFun (μ : Measure ℝ) θ =
      Complex.exp (((1 / (4 * Real.pi) : ℝ) : ℂ) *
        ((∫ x in Set.Ioc ε 1, (Complex.exp ((θ * x : ℝ) * Complex.I) - 1 -
          ((θ * x : ℝ) : ℂ) * Complex.I) / ((x ^ 2 : ℝ) : ℂ)) +
            ((θ * jumpDrift : ℝ) : ℂ) * Complex.I)) := by
  set a : ℝ := 1 / (4 * Real.pi) with ha
  have ha0 : 0 < a := by positivity
  set f : ℝ → ℝ := fun x => if x ≤ 1 then x else 0 with hf
  have hfm : Measurable f := Measurable.ite measurableSet_Iic measurable_id measurable_const
  set c : ℝ := a * (jumpDrift + Real.log ε) with hc
  set r : ℝ≥0 := (a / ε).toNNReal with hr
  have hrv : (r : ℝ) = a / ε := Real.coe_toNNReal _ (by positivity)
  have : IsProbabilityMeasure (paretoMeasure ε 1) := isProbabilityMeasure_paretoMeasure hε one_pos
  set m : Measure ℝ := (paretoMeasure ε 1).map f with hm
  have : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff hfm.aemeasurable).2 this
  set P : Measure ℝ := ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => m)).map
    fun p => ∑ i ∈ Finset.range p.1, p.2 i with hP
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff tail_measurable_sum.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map (· + c)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine ⟨⟨P.map (· + c), this⟩, fun θ => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun x => (Complex.exp ((θ * x : ℝ) * Complex.I) - 1 -
      ((θ * x : ℝ) : ℂ) * Complex.I) / ((x ^ 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hgi : IntegrableOn g (Set.Ioc ε 1) := by
    rw [hg]
    exact (tail_compensated θ).1.mono_set (Set.Ioc_subset_Ioc_left hε.le)
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc ε 1) ∧
      ∫ x in Set.Ioc ε 1, x⁻¹ = -Real.log ε := by
    constructor
    · have h : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc ε 1) :=
        continuousOn_id.inv₀ fun x hx => (hε.trans_le hx.1).ne'
      exact h.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · rw [← intervalIntegral.integral_of_le hε', integral_inv_of_pos hε one_pos, one_div,
        Real.log_inv]
  have hdiff : charFun m θ - 1 = (ε : ℂ) *
      ((∫ x in Set.Ioc ε 1, g x) + ((θ : ℂ) * Complex.I) * ((-Real.log ε : ℝ) : ℂ)) := by
    have hfθ : Measurable fun x : ℝ => Complex.exp ((θ : ℂ) * f x * Complex.I) := by fun_prop
    have h1 : charFun m θ - 1 =
        ∫ x, (Complex.exp ((θ : ℂ) * f x * Complex.I) - 1) ∂paretoMeasure ε 1 := by
      have hi : Integrable (fun x : ℝ => Complex.exp ((θ : ℂ) * f x * Complex.I))
          (paretoMeasure ε 1) :=
        Integrable.of_bound hfθ.aestronglyMeasurable 1
          (ae_of_all _ fun x => by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
      rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
        charFun_apply_real, hm,
        integral_map hfm.aemeasurable (by fun_prop)]
    have h2 : Set.EqOn (fun x : ℝ => (ε / x ^ 2) • (Complex.exp ((θ : ℂ) * f x * Complex.I) - 1))
        ((Set.Iic 1).indicator fun x =>
          (ε : ℂ) * (g x + ((θ : ℂ) * Complex.I) * ((x⁻¹ : ℝ) : ℂ))) (Set.Ioi ε) := by
      intro x hx
      have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (hε.trans hx).ne'
      by_cases h : x ≤ 1
      · have hfx : f x = x := by simp only [hf, ite_eq_left h]
        simp only [Set.indicator_of_mem (Set.mem_Iic.2 h), hfx, hg, Complex.real_smul]
        push_cast
        field_simp
        ring
      · have hfx : f x = 0 := by simp only [hf, ite_eq_right h]
        have h' : x ∉ Set.Iic (1 : ℝ) := h
        simp only [Set.indicator_of_notMem h', hfx, Complex.ofReal_zero, mul_zero, zero_mul,
          Complex.exp_zero, sub_self, smul_zero]
    have hinvC : IntegrableOn (fun x : ℝ => ((θ : ℂ) * Complex.I) * ((x⁻¹ : ℝ) : ℂ))
        (Set.Ioc ε 1) := hinv.1.ofReal.const_mul _
    rw [h1, tail_pareto_integral hε, setIntegral_congr_fun measurableSet_Ioi h2,
      setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, integral_const_mul,
      integral_add hgi hinvC, integral_const_mul, integral_complex_ofReal, hinv.2]
  rw [ProbabilityMeasure.coe_mk, charFun_map_add_const, hP, tail_sum_charFun, hdiff, hrv,
    ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hin : inner ℝ c θ = c * θ := by rw [Real.inner_apply]
  have hgr : (∫ x in Set.Ioc ε 1, (Complex.exp ((θ * x : ℝ) * Complex.I) - 1 -
      ((θ * x : ℝ) : ℂ) * Complex.I) / ((x ^ 2 : ℝ) : ℂ)) = ∫ x in Set.Ioc ε 1, g x := by
    rw [hg]
  rw [hin, hgr, hc]
  generalize (∫ x in Set.Ioc ε 1, g x) = G
  push_cast
  field_simp
  ring

/-- The part of `Z` besides the jumps greater than one: a law with a finite second moment whose
characteristic function, times that of the large jumps, is the limit of those of the truncated
jumps, §9.3 [ss:density:3]. -/
private lemma tail_remainder : ∃ N : ProbabilityMeasure ℝ,
    Integrable (fun y : ℝ => y ^ 2) (N : Measure ℝ) ∧ ∀ θ : ℝ,
      Tendsto (fun ε : ℝ => charFun (jumpApprox ε) θ) (𝓝[>] 0)
        (𝓝 (charFun (jumpSum (1 / (4 * Real.pi)).toNNReal 1) θ * charFun (N : Measure ℝ) θ)) := by
  set a : ℝ := 1 / (4 * Real.pi) with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℂ, F = fun θ x => (Complex.exp ((θ * x : ℝ) * Complex.I) - 1 -
      ((θ * x : ℝ) : ℂ) * Complex.I) / ((x ^ 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hFi : ∀ θ, IntegrableOn (F θ) (Set.Ioc 0 1) := fun θ => by
    rw [hF]
    exact (tail_compensated θ).1
  have hFn : ∀ θ : ℝ, |θ| ≤ 1 → ‖∫ x in Set.Ioc (0 : ℝ) 1, F θ x‖ ≤ θ ^ 2 := fun θ => by
    rw [hF]
    exact (tail_compensated θ).2
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℂ, W = fun θ => (a : ℂ) *
      ((∫ x in Set.Ioc (0 : ℝ) 1, F θ x) + ((θ * jumpDrift : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  have hnear : ∀ᶠ θ : ℝ in 𝓝 0, |θ| ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with θ hθ
    rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at hθ
  have hWn : ∀ θ : ℝ, |θ| ≤ 1 → ‖W θ‖ ≤ a * (1 + |jumpDrift|) * |θ| := by
    intro θ hθ
    have h1 : θ ^ 2 ≤ |θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg θ) hθ
    have h2 : ‖((θ * jumpDrift : ℝ) : ℂ) * Complex.I‖ = |jumpDrift| * |θ| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        mul_comm]
    simp only [hW]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) ha0.le
    rw [h2, add_mul, one_mul]
    exact add_le_add ((hFn θ hθ).trans h1) le_rfl
  have hW0 : Tendsto W (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun θ : ℝ => a * (1 + |jumpDrift|) * |θ|) (𝓝 0) (𝓝 0) := by
      have := (continuous_abs.tendsto (0 : ℝ)).const_mul (a * (1 + |jumpDrift|))
      rwa [abs_zero, mul_zero] at this
    exact squeeze_zero_norm' (hnear.mono hWn) h
  have hW00 : W 0 = 0 := by
    have h := hWn 0 (by simp)
    rwa [abs_zero, mul_zero, norm_le_zero_iff] at h
  -- the laws of the compensated jumps above `1/(n+1)`
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun n : ℕ => 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have he0 : ∀ n, 0 < e n := fun n => by rw [he]; positivity
  have he1 : ∀ n, e n ≤ 1 := fun n => by
    rw [he]
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have het : Tendsto e atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall he0)
    rw [he]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hG : ∀ θ : ℝ, Tendsto (fun ε : ℝ => ∫ x in Set.Ioc ε 1, F θ x) (𝓝[>] 0)
      (𝓝 (∫ x in Set.Ioc (0 : ℝ) 1, F θ x)) := by
    intro θ
    have h : Tendsto (fun ε : ℝ => ∫ x in Set.Ioc (0 : ℝ) 1, (Set.Ioi ε).indicator (F θ) x)
        (𝓝[>] 0) (𝓝 (∫ x in Set.Ioc (0 : ℝ) 1, F θ x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F θ x‖)
        (Eventually.of_forall fun ε => (hFi θ).aestronglyMeasurable.indicator measurableSet_Ioi)
        (Eventually.of_forall fun ε => ae_of_all _ fun x => norm_indicator_le_norm_self _ _)
        (hFi θ).norm ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx.1)] with ε hε
      exact (Set.indicator_of_mem (Set.mem_Ioi.2 hε) (F θ)).symm
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioc_inter_Ioi, max_eq_right (le_of_lt hε)]
  have hψ : ∀ θ : ℝ, Tendsto (fun ε : ℝ => Complex.exp ((a : ℂ) *
      ((∫ x in Set.Ioc ε 1, F θ x) + ((θ * jumpDrift : ℝ) : ℂ) * Complex.I))) (𝓝[>] 0)
      (𝓝 (Complex.exp (W θ))) := by
    intro θ
    rw [hW]
    exact (Complex.continuous_exp.tendsto _).comp (((hG θ).add_const _).const_mul _)
  have hsmall : ∀ n, ∃ μ : ProbabilityMeasure ℝ, ∀ θ : ℝ, charFun (μ : Measure ℝ) θ =
      Complex.exp ((a : ℂ) * ((∫ x in Set.Ioc (e n) 1, F θ x) +
        ((θ * jumpDrift : ℝ) : ℂ) * Complex.I)) := fun n => by
    rw [hF]
    exact tail_small (he0 n) (he1 n)
  choose μ hμ using hsmall
  have hchar : ∀ θ : ℝ, Tendsto (fun n => charFun (μ n : Measure ℝ) θ) atTop
      (𝓝 (Complex.exp (W θ))) :=
    fun θ => ((hψ θ).comp het).congr fun n => by rw [Function.comp_apply, hμ]
  have hc0 : ContinuousAt (fun θ => Complex.exp (W θ)) 0 := by
    refine Complex.continuous_exp.continuousAt.comp ?_
    rw [ContinuousAt, hW00]
    exact hW0
  have htight : IsTightMeasureSet (Set.range fun n => (μ n : Measure ℝ)) :=
    isTightMeasureSet_of_tendsto_charFun hc0 hchar
  have hK : IsCompact (closure (Set.range μ)) := by
    refine isCompact_closure_of_isTightMeasureSet (htight.subset ?_)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨N, -, φ, hφ, hN⟩ := hK.tendsto_subseq fun n => subset_closure (Set.mem_range_self n)
  have hNc : ∀ θ : ℝ, charFun (N : Measure ℝ) θ = Complex.exp (W θ) := fun θ =>
    tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hN θ)
      ((hchar θ).comp hφ.tendsto_atTop)
  refine ⟨N, ?_, fun θ => ?_⟩
  · -- the second moment, by Fatou's lemma from `1 - Re ψ(θ) = O(θ²)`
    set C : ℝ := a + (a * (1 + |jumpDrift|)) ^ 2 with hC
    have hpt : ∀ y : ℝ,
        Tendsto (fun n => (2 - 2 * Real.cos (e n * y)) / e n ^ 2) atTop (𝓝 (y ^ 2)) := by
      intro y
      have he' : Tendsto e atTop (𝓝 0) := het.mono_right nhdsWithin_le_nhds
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (g := fun n =>
        5 / 48 * y ^ 4 * e n ^ 2) (Eventually.of_forall fun n => norm_nonneg _) ?_ ?_)
      · have hsm : ∀ᶠ n in atTop, |e n * y| ≤ 1 := by
          have h := (he'.mul_const y).abs
          rw [zero_mul, abs_zero] at h
          exact h.eventually (eventually_le_nhds one_pos)
        filter_upwards [hsm] with n hn
        have hb := Real.cos_bound hn
        have h4 : |e n * y| ^ 4 = (e n * y) ^ 4 := Even.pow_abs (by decide) _
        have he2 : 0 < e n ^ 2 := pow_pos (he0 n) 2
        have h5 : (2 - 2 * Real.cos (e n * y)) / e n ^ 2 - y ^ 2 =
            -(2 * (Real.cos (e n * y) - (1 - (e n * y) ^ 2 / 2))) / e n ^ 2 := by
          have := (he0 n).ne'
          field_simp
          ring
        rw [h5, Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos he2, abs_two,
          div_le_iff₀ he2]
        rw [h4] at hb
        nlinarith [hb]
      · have h := (he'.pow 2).const_mul (5 / 48 * y ^ 4)
        rwa [zero_pow two_ne_zero, mul_zero] at h
    have hbd : ∀ᶠ n in atTop, ∫⁻ y, ENNReal.ofReal ((2 - 2 * Real.cos (e n * y)) / e n ^ 2)
        ∂(N : Measure ℝ) ≤ ENNReal.ofReal (2 * C) := by
      have he' : Tendsto e atTop (𝓝 0) := het.mono_right nhdsWithin_le_nhds
      have h1 : ∀ᶠ n in atTop, ‖W (e n)‖ ≤ 1 := by
        have h := (hW0.comp he').norm
        rw [norm_zero] at h
        exact h.eventually (eventually_le_nhds one_pos)
      filter_upwards [h1] with n hn
      set t : ℝ := e n with ht
      have ht1 : |t| ≤ 1 := by rw [abs_of_pos (he0 n)]; exact he1 n
      have hcos : Integrable (fun y : ℝ => Real.cos (t * y)) (N : Measure ℝ) :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => Real.abs_cos_le_one _)
      have hre : ∫ y, Real.cos (t * y) ∂(N : Measure ℝ) = (Complex.exp (W t)).re := by
        have hi : Integrable (fun y : ℝ => Complex.exp ((t : ℂ) * y * Complex.I))
            (N : Measure ℝ) :=
          Integrable.of_bound (by fun_prop) 1
            (ae_of_all _ fun y => by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
        have h := integral_re hi
        simp only [RCLike.re_to_complex] at h
        rw [← hNc, charFun_apply_real, ← h]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have hbound : 1 - (Complex.exp (W t)).re ≤ C * t ^ 2 := by
        have h2 := Complex.norm_exp_sub_one_sub_id_le hn
        have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2)).1
        rw [Complex.sub_re, Complex.sub_re, Complex.one_re] at h3
        have h4 : -(a * t ^ 2) ≤ (W t).re := by
          have h5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (hFn t ht1))).1
          simp only [hW]
          rw [Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re,
            mul_zero, add_zero]
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left h5 ha0.le
        have h6 : ‖W t‖ ^ 2 ≤ (a * (1 + |jumpDrift|)) ^ 2 * t ^ 2 := by
          rw [← sq_abs t, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hWn t ht1) 2
        rw [hC, add_mul]
        linarith
      have hi : Integrable (fun y : ℝ => (2 - 2 * Real.cos (t * y)) / t ^ 2) (N : Measure ℝ) :=
        ((integrable_const 2).sub (hcos.const_mul 2)).div_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y =>
        div_nonneg (by linarith [Real.cos_le_one (t * y)]) (sq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_div, integral_sub (integrable_const 2) (hcos.const_mul 2), integral_const,
        probReal_univ, one_smul, integral_const_mul, hre, div_le_iff₀ (pow_pos (he0 n) 2),
        ← ht]
      linarith
    have hfin : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(N : Measure ℝ) ≤ ENNReal.ofReal (2 * C) := by
      have hlim : ∀ y : ℝ, ENNReal.ofReal (y ^ 2) =
          liminf (fun n => ENNReal.ofReal ((2 - 2 * Real.cos (e n * y)) / e n ^ 2)) atTop :=
        fun y => ((ENNReal.continuous_ofReal.tendsto _).comp (hpt y)).liminf_eq.symm
      simp only [hlim]
      exact (lintegral_liminf_le fun n => by fun_prop).trans
        (liminf_le_of_frequently_le' hbd.frequently)
    exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun y => sq_nonneg y)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin)
  · have : IsProbabilityMeasure (jumpSum a.toNNReal 1) := (jumpApprox_prob one_pos _).1
    have h1 : jumpApprox 1 = (jumpSum a.toNNReal 1).map (· + a * jumpDrift) := by
      simp only [jumpApprox, mul_one, Real.log_one, add_zero, ha]
    have h2 : charFun (jumpApprox 1) θ = charFun (jumpSum a.toNNReal 1) θ *
        Complex.exp (((a * jumpDrift * θ : ℝ) : ℂ) * Complex.I) := by
      rw [h1, charFun_map_add_const, Real.inner_apply]
    have h3 : ∀ ε : ℝ, ε ∈ Set.Ioc (0 : ℝ) 1 → charFun (jumpApprox ε) θ =
        charFun (jumpSum a.toNNReal 1) θ * Complex.exp ((a : ℂ) *
          ((∫ x in Set.Ioc ε 1, F θ x) + ((θ * jumpDrift : ℝ) : ℂ) * Complex.I)) := by
      intro ε hε
      obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun x => (Complex.exp ((θ * x : ℝ) * Complex.I) - 1 -
          if x ≤ 1 then ((θ * x : ℝ) : ℂ) * Complex.I else 0) / ((x ^ 2 : ℝ) : ℂ) := ⟨_, rfl⟩
      have hgi : IntegrableOn g (Set.Ioi 0) := by
        rw [hg]
        exact (jump_integrable 0 le_rfl θ).2
      have hsplit : ∫ x in Set.Ioi ε, g x =
          (∫ x in Set.Ioc ε 1, F θ x) + ∫ x in Set.Ioi (1 : ℝ), g x := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi hε.2, setIntegral_union Set.Ioc_disjoint_Ioi_same
          measurableSet_Ioi (hgi.mono_set (Set.Ioc_subset_Ioi_self.trans
            (Set.Ioi_subset_Ioi hε.1.le))) (hgi.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
        refine congrArg₂ _ (setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_) rfl
        simp only [hg, hF, ite_eq_left hx.2]
      have hcf : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → charFun (jumpApprox δ) θ =
          Complex.exp ((a : ℂ) * ((∫ x in Set.Ioi δ, g x) +
            ((θ * jumpDrift : ℝ) : ℂ) * Complex.I)) := fun δ hδ hδ1 => by
        rw [hg]
        exact jumpApprox_charFun hδ hδ1 θ
      have h4 : charFun (jumpApprox ε) θ = charFun (jumpApprox 1) θ *
          Complex.exp ((a : ℂ) * ∫ x in Set.Ioc ε 1, F θ x) := by
        rw [hcf ε hε.1 hε.2, hcf 1 one_pos le_rfl, hsplit, ← Complex.exp_add]
        refine congrArg Complex.exp ?_
        ring
      rw [h4, h2, mul_assoc, ← Complex.exp_add]
      refine congrArg (fun z => _ * Complex.exp z) ?_
      push_cast
      ring
    rw [hNc]
    refine ((hψ θ).const_mul _).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
    exact (h3 ε hε).symm

/-- `Z` is the sum of its jumps greater than one, with a Poisson number of mean `a`, and an
independent variable with a finite second moment, §9.3 [ss:density:3]. -/
theorem shiftLaw_split {Z : ProbabilityMeasure ℝ} (hZ : IsShiftLaw Z) :
    ∃ N : ProbabilityMeasure ℝ, Integrable (fun y : ℝ => y ^ 2) (N : Measure ℝ) ∧
      (Z : Measure ℝ) = ((jumpSum (1 / (4 * Real.pi)).toNNReal 1).prod (N : Measure ℝ)).map
        fun p => p.1 + p.2 := by
  obtain ⟨N, hN, hlim⟩ := tail_remainder
  refine ⟨N, hN, ?_⟩
  obtain ⟨Z', hZ', h⟩ := shiftLaw_exists
  obtain rfl := shiftLaw_unique hZ hZ'
  have : IsProbabilityMeasure (jumpSum (1 / (4 * Real.pi)).toNNReal 1) :=
    (jumpApprox_prob one_pos _).1
  have hconv : (Z : Measure ℝ) =
      jumpSum (1 / (4 * Real.pi)).toNNReal 1 ∗ (N : Measure ℝ) := by
    refine Measure.ext_of_charFun (funext fun θ => ?_)
    rw [charFun_conv]
    exact tendsto_nhds_unique (h θ) (hlim θ)
  rw [hconv, Measure.conv]

/-- `P(Z - Y > x) ∼ a/x` for every independent `Y` with a finite first absolute moment,
§9.3 [ss:density:3]. -/
theorem shiftLaw_sub_tail {Z Y : ProbabilityMeasure ℝ} (hZ : IsShiftLaw Z)
    (hY : Integrable (fun y : ℝ => y) (Y : Measure ℝ)) :
    Tendsto (fun x : ℝ => x * (((Z : Measure ℝ).prod (Y : Measure ℝ)) {p | x < p.1 - p.2}).toReal)
      atTop (𝓝 (1 / (4 * Real.pi))) := by
  obtain ⟨N, hN, hsplit⟩ := shiftLaw_split hZ
  have hN1 : Integrable (fun y : ℝ => y) (N : Measure ℝ) :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).2 hN).integrable one_le_two
  set J : Measure ℝ := jumpSum (1 / (4 * Real.pi)).toNNReal 1 with hJ
  have : IsProbabilityMeasure J := (jumpApprox_prob one_pos _).1
  set M : Measure ℝ := (Y : Measure ℝ).map Neg.neg with hM
  have : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hM1 : Integrable (fun y : ℝ => y) M :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 hY.neg
  have hsum : Integrable (fun y : ℝ => y) ((N : Measure ℝ) ∗ M) := by
    rw [Measure.conv]
    refine (integrable_map_measure (by fun_prop) (by fun_prop)).2 ?_
    exact (hN1.comp_fst M).add (hM1.comp_snd (N : Measure ℝ))
  have hJt := jumpSum_tail (1 / (4 * Real.pi)).toNNReal
  rw [← hJ, Real.coe_toNNReal (1 / (4 * Real.pi)) (by positivity)] at hJt
  refine (tail_add hJt hsum).congr fun x => ?_
  have hIoi : ∀ μ ν : Measure ℝ, [SFinite μ] → [SFinite ν] →
      (μ.prod ν) {p | x < p.1 + p.2} = (μ ∗ ν) (Set.Ioi x) := fun μ ν _ _ => by
    rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    rfl
  have hsub : ((Z : Measure ℝ).prod (Y : Measure ℝ)) {p | x < p.1 - p.2} =
      ((Z : Measure ℝ) ∗ M) (Set.Ioi x) := by
    have hmap : (Z : Measure ℝ).prod M =
        ((Z : Measure ℝ).prod (Y : Measure ℝ)).map (Prod.map id Neg.neg) := by
      have h := Measure.map_prod_map (Z : Measure ℝ) (Y : Measure ℝ) measurable_id measurable_neg
      rwa [Measure.map_id] at h
    rw [← hIoi, hmap, Measure.map_apply (by fun_prop)
      (measurableSet_lt measurable_const (by fun_prop))]
    refine congrArg _ (Set.ext fun p => ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_fst, Prod.map_snd, id_eq,
      sub_eq_add_neg]
  have hassoc : (Z : Measure ℝ) ∗ M = J ∗ ((N : Measure ℝ) ∗ M) := by
    have h : (Z : Measure ℝ) = J ∗ (N : Measure ℝ) := by rw [hsplit, Measure.conv]
    rw [h, Measure.conv_assoc]
  rw [hIoi, hsub, hassoc]

/-- (9.2) [disp:density:2]: `ρ(v) = a - a²/v + o(1/v)`, for every `Y` with a finite first absolute
moment. -/
theorem edgeProfile_expand {Z Y : ProbabilityMeasure ℝ} (hZ : IsShiftLaw Z)
    (hY : Integrable (fun y : ℝ => y) (Y : Measure ℝ)) :
    (fun v => edgeProfile Z Y v - (1 / (4 * Real.pi) - (1 / (4 * Real.pi)) ^ 2 / v)) =o[atTop]
      (fun v => v⁻¹) := by
  have h1 := shiftLaw_sub_tail hZ hY
  have key : ∀ v : ℝ, edgeProfile Z Y v = 1 / (4 * Real.pi) - 1 / (4 * Real.pi) *
      (((Z : Measure ℝ).prod (Y : Measure ℝ)) {p | v < p.1 - p.2}).toReal := fun v => by
    have hm : MeasurableSet {p : ℝ × ℝ | v < p.1 - p.2} :=
      measurableSet_lt measurable_const (by fun_prop)
    have h2 : {p : ℝ × ℝ | p.1 - p.2 ≤ v} = {p : ℝ × ℝ | v < p.1 - p.2}ᶜ := by
      ext p
      simp
    rw [edgeProfile, h2, ← measureReal_def, probReal_compl_eq_one_sub hm, measureReal_def]
    ring
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop 0] with v hv h
    exact absurd h (inv_pos.2 hv).ne')]
  have h3 := (h1.const_sub (1 / (4 * Real.pi))).const_mul (1 / (4 * Real.pi))
  rw [sub_self, mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with v hv
  rw [key]
  field_simp
  ring

end AndersonEdge
