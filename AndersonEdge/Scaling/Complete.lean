module

public import AndersonEdge.Volume.Distance
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Limits of finite measures in the bounded-Lipschitz distance

"The bounded-Lipschitz comparisons with bounded masses give a unique weak limit",
§69.5 [ss:limit:5], for a sequence of finite measures on any complete separable metric space. Every
Polish space has such a metric.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace AndersonEdge

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The constant one is a test. -/
private theorem finite_one_test {X : Type*} [MetricSpace X] : IsBLTest fun _ : X => (1 : ℝ) :=
  ⟨fun _ => by norm_num, (LipschitzWith.const (1 : ℝ)).weaken zero_le_one⟩

/-- A test is integrable for a finite measure. -/
private theorem finite_integrable {G : E → ℝ} (hG : IsBLTest G) (μ : Measure E)
    [IsFiniteMeasure μ] : Integrable G μ :=
  Integrable.of_bound hG.lip.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hG.bound x)

/-- A bounded Lipschitz function is a positive multiple of a test. -/
private theorem finite_scale {X : Type*} [MetricSpace X] {f : X → ℝ} {B : ℝ} {L : NNReal}
    (hB : ∀ x, |f x| ≤ B) (hL : LipschitzWith L f) :
    ∃ a : ℝ, 0 < a ∧ IsBLTest fun x => a⁻¹ * f x := by
  set a : ℝ := |B| + L + 1 with ha
  have h0 : 0 < a := by positivity
  refine ⟨a, h0, fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · rw [abs_mul, abs_of_pos (inv_pos.2 h0), inv_mul_le_one₀ h0]
    have := hB x
    have := le_abs_self B
    have := L.coe_nonneg
    linarith
  · rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 h0), ← Real.dist_eq,
      NNReal.coe_one, one_mul, inv_mul_le_iff₀ h0]
    refine (hL.dist_le_mul x y).trans ?_
    gcongr
    have := abs_nonneg B
    linarith

/-- The mass is the integral of the constant one. -/
private theorem finite_mass_eq {X : Type*} [MeasurableSpace X] (μ : FiniteMeasure X) :
    (μ.mass : ℝ) = ∫ _, (1 : ℝ) ∂(μ : Measure X) := by
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def, ← μ.ennreal_mass, ENNReal.coe_toReal]

/-- The integral for the normalized measure. -/
private theorem finite_integral_normalize {X : Type*} [MeasurableSpace X] [Nonempty X]
    {ρ : FiniteMeasure X} (hρ : ρ ≠ 0) (f : X → ℝ) :
    ∫ x, f x ∂(ρ.normalize : Measure X) = (ρ.mass : ℝ)⁻¹ * ∫ x, f x ∂(ρ : Measure X) := by
  rw [ρ.toMeasure_normalize_eq_of_ne_zero hρ, integral_smul_nnreal_measure, NNReal.smul_def,
    NNReal.coe_inv, smul_eq_mul]

/-- Weak convergence of finite measures is convergence of the integrals of the tests of the
bounded-Lipschitz distance, §69.5 [ss:limit:5]. -/
theorem finite_tendsto_iff {μ : ℕ → FiniteMeasure E} {ν : FiniteMeasure E} :
    Tendsto μ atTop (𝓝 ν) ↔ ∀ G : E → ℝ, IsBLTest G →
      Tendsto (fun i => ∫ x, G x ∂(μ i : Measure E)) atTop (𝓝 (∫ x, G x ∂(ν : Measure E))) := by
  constructor
  · intro h G hG
    exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h
      (BoundedContinuousFunction.ofNormedAddCommGroup G hG.lip.continuous 1 hG.bound)
  intro h
  have hm : Tendsto (fun i => (μ i).mass) atTop (𝓝 ν.mass) := by
    rw [← NNReal.tendsto_coe]
    simp only [finite_mass_eq]
    exact h _ finite_one_test
  by_cases h0 : ν = 0
  · subst h0
    rw [FiniteMeasure.zero_mass] at hm
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hm
  have hmν : ν.mass ≠ 0 := ν.mass_ne_zero_iff.2 h0
  have hne : Nonempty E := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    refine h0 (FiniteMeasure.toMeasure_injective ?_)
    rw [FiniteMeasure.toMeasure_zero]
    exact Measure.eq_zero_of_isEmpty _
  refine FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass ?_ hm
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  intro f ⟨C, hC⟩ ⟨L, hL⟩
  obtain ⟨x₀⟩ := hne
  have : Nonempty E := ⟨x₀⟩
  have hB : ∀ x, |f x| ≤ |f x₀| + C := fun x => by
    have h1 := hC x x₀
    rw [Real.dist_eq] at h1
    have := abs_sub_abs_le_abs_sub (f x) (f x₀)
    linarith
  obtain ⟨a, ha, hG⟩ := finite_scale hB hL
  have h1 : Tendsto (fun i => ∫ x, f x ∂(μ i : Measure E)) atTop
      (𝓝 (∫ x, f x ∂(ν : Measure E))) := by
    have h2 := (h _ hG).const_mul a
    simp only [integral_const_mul, mul_inv_cancel_left₀ ha.ne'] at h2
    exact h2
  rw [finite_integral_normalize h0]
  have h3 : ∀ᶠ i in atTop, μ i ≠ 0 := by
    filter_upwards [hm.eventually_ne hmν] with i hi
    exact (μ i).mass_ne_zero_iff.1 hi
  refine Tendsto.congr' (h3.mono fun i hi => (finite_integral_normalize hi f).symm) ?_
  exact ((NNReal.tendsto_coe.2 hm).inv₀ (by exact_mod_cast hmν)).mul h1

/-- The distance to a set, cut at a level `t ≤ 1`, is a test. -/
private theorem finite_dist_test {X : Type*} [MetricSpace X] (K : Set X) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ 1) : IsBLTest fun x => min (Metric.infDist x K) t :=
  ⟨fun x => by
      rw [abs_of_nonneg (le_min Metric.infDist_nonneg ht0)]
      exact (min_le_right _ _).trans ht,
    (Metric.lipschitz_infDist_pt K).min_const t⟩

/-- A Cauchy sequence in the bounded-Lipschitz distance is almost carried by the neighbourhoods of
one compact set, §69.5 [ss:limit:5]. -/
private theorem finite_cauchy_near [Nonempty E] [CompleteSpace E] [SecondCountableTopology E]
    {μ : ℕ → FiniteMeasure E}
    (h : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j → ∀ G : E → ℝ, IsBLTest G →
      |∫ x, G x ∂(μ i : Measure E) - ∫ x, G x ∂(μ j : Measure E)| ≤ ε) {t δ : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (hδ : 0 < δ) : ∃ K : Set E, IsCompact K ∧ K.Nonempty ∧ ∀ i,
      (μ i : Measure E) {x | t ≤ Metric.infDist x K} ≤ ENNReal.ofReal (2 * δ) := by
  obtain ⟨N, hN⟩ := h (t * δ) (by positivity)
  have hK : ∀ j, ∃ K : Set E, IsCompact K ∧ (μ j : Measure E) Kᶜ ≤ ENNReal.ofReal δ := fun j => by
    obtain ⟨K, h1, h2⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := (μ j : Measure E))) (ENNReal.ofReal δ)
      (ENNReal.ofReal_pos.2 hδ)
    exact ⟨K, h1, h2 _ rfl⟩
  choose K hK1 hK2 using hK
  obtain ⟨x₀⟩ := ‹Nonempty E›
  set Q : Set E := (⋃ j ∈ Finset.range (N + 1), K j) ∪ {x₀} with hQ
  have hQc : IsCompact Q := ((Finset.range (N + 1)).isCompact_biUnion fun j _ => hK1 j).union
    isCompact_singleton
  have hsub : ∀ j ≤ N, Qᶜ ⊆ (K j)ᶜ := fun j hj =>
    Set.compl_subset_compl.2 ((Set.subset_biUnion_of_mem (u := K)
      (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))).trans Set.subset_union_left)
  have hzero : ∀ x, t ≤ Metric.infDist x Q → x ∈ Qᶜ := fun x hx hxQ => by
    rw [Metric.infDist_zero_of_mem hxQ] at hx
    linarith
  refine ⟨Q, hQc, ⟨x₀, Or.inr rfl⟩, fun i => ?_⟩
  by_cases hi : i ≤ N
  · exact (measure_mono fun x hx => hzero x hx).trans ((measure_mono (hsub i hi)).trans
      ((hK2 i).trans (ENNReal.ofReal_le_ofReal (by linarith))))
  have hG := finite_dist_test Q ht.le ht1
  have h1 := (abs_le.1 (hN i (not_le.1 hi).le N le_rfl _ hG)).2
  have h2 : ∫ x, min (Metric.infDist x Q) t ∂(μ N : Measure E) ≤ t * δ := by
    have e : ∫ x, min (Metric.infDist x Q) t ∂(μ N : Measure E) ≤
        ∫ x, Qᶜ.indicator (fun _ => t) x ∂(μ N : Measure E) := by
      refine integral_mono (finite_integrable hG _) ((integrable_const t).indicator
        hQc.isClosed.measurableSet.compl) fun x => ?_
      by_cases hx : x ∈ Q
      · rw [Set.indicator_of_notMem (by simpa using hx)]
        exact (min_le_left _ _).trans (Metric.infDist_zero_of_mem hx).le
      · rw [Set.indicator_of_mem (by simpa using hx)]
        exact min_le_right _ _
    refine e.trans ?_
    rw [integral_indicator_const _ hQc.isClosed.measurableSet.compl, smul_eq_mul, mul_comm]
    gcongr
    exact ENNReal.toReal_le_of_le_ofReal hδ.le ((measure_mono (hsub N le_rfl)).trans (hK2 N))
  have h3 := mul_meas_ge_le_integral_of_nonneg (μ := (μ i : Measure E))
    (ae_of_all _ fun x => le_min Metric.infDist_nonneg ht.le) (finite_integrable hG _) t
  have h4 : (μ i : Measure E).real {x | t ≤ min (Metric.infDist x Q) t} ≤ 2 * δ := by
    have : t * (μ i : Measure E).real {x | t ≤ min (Metric.infDist x Q) t} ≤ t * (2 * δ) := by
      linarith
    exact le_of_mul_le_mul_left this ht
  have h5 : {x | t ≤ min (Metric.infDist x Q) t} = {x | t ≤ Metric.infDist x Q} := by
    ext x
    simp
  rw [h5] at h4
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal h4

/-- A Cauchy sequence in the bounded-Lipschitz distance is tight: one compact set carries all
terms up to `η`, §69.5 [ss:limit:5]. -/
private theorem finite_cauchy_tight [CompleteSpace E] [SecondCountableTopology E]
    {μ : ℕ → FiniteMeasure E}
    (h : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j → ∀ G : E → ℝ, IsBLTest G →
      |∫ x, G x ∂(μ i : Measure E) - ∫ x, G x ∂(μ j : Measure E)| ≤ ε) {η : ℝ} (hη : 0 < η) :
    ∃ K : Set E, IsCompact K ∧ ∀ i, (μ i : Measure E) Kᶜ ≤ ENNReal.ofReal η := by
  rcases isEmpty_or_nonempty E with hE | hE
  · exact ⟨∅, isCompact_empty, fun i => by
      rw [Measure.eq_zero_of_isEmpty (μ i : Measure E)]
      exact zero_le⟩
  have hp : ∀ p : ℕ, 0 < (1 / 2 : ℝ) ^ p := fun p => by positivity
  have h1 := fun p : ℕ => finite_cauchy_near h (hp p) (pow_le_one₀ (by norm_num) (by norm_num))
    (δ := η * (1 / 2) ^ p / 4) (by positivity)
  choose K hK1 hne hK2 using h1
  set Q : Set E := ⋂ p, {x | Metric.infDist x (K p) ≤ (1 / 2 : ℝ) ^ p} with hQ
  have hQcl : IsClosed Q := isClosed_iInter fun p =>
    isClosed_le (Metric.continuous_infDist_pt _) continuous_const
  refine ⟨Q, ?_, fun i => ?_⟩
  · refine TotallyBounded.isCompact_of_isClosed ?_ hQcl
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨p, hp2⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    obtain ⟨F, hF, hF2⟩ := Metric.totallyBounded_iff.1 (hK1 p).totallyBounded (ε / 2)
      (by positivity)
    refine ⟨F, hF, fun x hx => ?_⟩
    have hx1 : Metric.infDist x (K p) < ε / 2 := (Set.mem_iInter.1 hx p).trans_lt hp2
    obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff (hne p)).1 hx1
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 (hF2 hy)
    refine Set.mem_iUnion₂.2 ⟨z, hz, ?_⟩
    rw [Metric.mem_ball] at hyz ⊢
    linarith [dist_triangle x y z]
  · have e : Qᶜ ⊆ ⋃ p, {x | (1 / 2 : ℝ) ^ p ≤ Metric.infDist x (K p)} := by
      intro x hx
      rw [hQ, Set.mem_compl_iff, Set.mem_iInter, not_forall] at hx
      obtain ⟨p, hp⟩ := hx
      exact Set.mem_iUnion.2 ⟨p, Set.mem_ofPred.2 (not_le.1 hp).le⟩
    refine (measure_mono e).trans ((measure_iUnion_le _).trans
      ((tsum_le_tsum fun p => hK2 p i).trans ?_))
    have hs : HasSum (fun p : ℕ => 2 * (η * (1 / 2) ^ p / 4)) η := by
      have := (hasSum_geometric_two).mul_left (η / 2)
      convert this using 1
      · funext p
        ring
      · ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => by positivity) hs.summable, hs.tsum_eq]

/-- **Completeness, §69.5 [ss:limit:5].** A sequence of finite measures on a complete separable
metric space that is Cauchy in the bounded-Lipschitz distance has exactly one weak limit. The masses
are bounded since the constant one is a test. -/
theorem finite_complete [CompleteSpace E] [SecondCountableTopology E] {μ : ℕ → FiniteMeasure E}
    (h : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j → ∀ G : E → ℝ, IsBLTest G →
      |∫ x, G x ∂(μ i : Measure E) - ∫ x, G x ∂(μ j : Measure E)| ≤ ε) :
    ∃! ν : FiniteMeasure E, Tendsto μ atTop (𝓝 ν) := by
  have h1 := fun k : ℕ => finite_cauchy_tight h (η := (1 / 2) ^ k) (by positivity)
  choose K hK1 hK2 using h1
  obtain ⟨N, hN⟩ := h 1 one_pos
  -- the masses are bounded
  obtain ⟨C, hC⟩ : ∃ C : NNReal, ∀ i, N ≤ i → (μ i).mass ≤ C := by
    refine ⟨(μ N).mass + 1, fun i hi => ?_⟩
    have := (abs_le.1 (hN i hi N le_rfl _ finite_one_test)).2
    rw [← finite_mass_eq, ← finite_mass_eq] at this
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  have hu : Tendsto (fun k : ℕ => Real.toNNReal ((1 / 2) ^ k)) atTop (𝓝 0) := by
    have := (continuous_real_toNNReal.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))
    rw [Real.toNNReal_zero] at this
    exact this
  have hcomp := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le C hu hK1
    (Or.inl inferInstance)
  obtain ⟨ν, -, hν⟩ := hcomp.exists_mapClusterPt (f := atTop) (u := μ) (by
    rw [le_principal_iff, mem_map]
    filter_upwards [eventually_ge_atTop N] with i hi
    refine ⟨hC i hi, fun k => ?_⟩
    have := hK2 k i
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact this)
  have hlim : Tendsto μ atTop (𝓝 ν) := by
    refine finite_tendsto_iff.2 fun G hG => ?_
    have hcau : CauchySeq fun i => ∫ x, G x ∂(μ i : Measure E) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨M, hM⟩ := h (ε / 2) (by positivity)
      exact ⟨M, fun i hi => by
        rw [Real.dist_eq]
        linarith [hM i hi M le_rfl G hG]⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
    have hc : Continuous fun ρ : FiniteMeasure E => ∫ x, G x ∂(ρ : Measure E) :=
      continuous_iff_continuousAt.2 fun _ =>
        FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id
          (BoundedContinuousFunction.ofNormedAddCommGroup G hG.lip.continuous 1 hG.bound)
    have h2 : MapClusterPt (∫ x, G x ∂(ν : Measure E)) atTop
        fun i => ∫ x, G x ∂(μ i : Measure E) := hν.continuousAt_comp hc.continuousAt
    have h3 : ∫ x, G x ∂(ν : Measure E) = y := by
      by_contra hne
      exact (h2.neBot.mono (inf_le_inf_left _ hy)).ne (disjoint_nhds_nhds.2 hne).eq_bot
    rw [h3]
    exact hy
  exact ⟨ν, hlim, fun ν' h' => tendsto_nhds_unique h' hlim⟩

/-- "Taking one endpoint to that limit retains the estimate", §69.5 [ss:limit:5]: a bound of the
distance to all later terms is a bound of the distance to the limit. -/
theorem finite_rate {μ : ℕ → FiniteMeasure E} {ν : FiniteMeasure E} (h : Tendsto μ atTop (𝓝 ν))
    (μ' : Measure E) {r : ℝ} (hr : ∀ᶠ j in atTop, ∀ G : E → ℝ, IsBLTest G →
      |∫ x, G x ∂μ' - ∫ x, G x ∂(μ j : Measure E)| ≤ r) {G : E → ℝ} (hG : IsBLTest G) :
    |∫ x, G x ∂μ' - ∫ x, G x ∂(ν : Measure E)| ≤ r :=
  le_of_tendsto (((finite_tendsto_iff.1 h G hG).const_sub _).abs) (hr.mono fun _ hj => hj G hG)

end AndersonEdge
