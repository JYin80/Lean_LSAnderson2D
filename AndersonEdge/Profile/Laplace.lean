module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.Probability.Moments.ComplexMGF

/-!
# Laplace transforms on an interval

Uniqueness from the transform on an open interval, and convergence of measures on the line from the
convergence of their transforms there, by exponential tilting at an interior point,
§9.2 [ss:density:2] and §9.3 [ss:density:3].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace AndersonEdge

/-- The integral against a measure tilted by `e^{cx}`. -/
private lemma laplace_lintegral_tilt (m : Measure ℝ) (c : ℝ) {g φ : ℝ → ℝ≥0∞}
    (hg : Measurable g) (h : ∀ x, ENNReal.ofReal (Real.exp (c * x)) * g x = φ x) :
    ∫⁻ x, g x ∂m.withDensity (fun x => ENNReal.ofReal (Real.exp (c * x))) = ∫⁻ x, φ x ∂m := by
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
  exact lintegral_congr h

/-- The transform at `s` of the measure tilted by `e^{cx}`. -/
private lemma laplace_transform_tilt (m : Measure ℝ) (c s : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (s * x))
        ∂m.withDensity (fun x => ENNReal.ofReal (Real.exp (c * x))) =
      ∫⁻ x, ENNReal.ofReal (Real.exp ((c + s) * x)) ∂m :=
  laplace_lintegral_tilt m c (by fun_prop) fun x => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_mul]

/-- Two measures on the line with finite and equal bilateral transforms on a nonempty open interval
are equal, end of §9.2 [ss:density:2]. -/
theorem measure_ext_of_laplace {μ ν : Measure ℝ} {a b : ℝ} (hab : a < b)
    (h : ∀ t : ℝ, a < t → t < b → ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂μ ≠ ∞ ∧
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂μ = ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂ν) :
    μ = ν := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (a + b) / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (b - a) / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by linarith
  have h0 : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr0⟩
  set w : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (c * x)) with hw
  have key : ∀ s ∈ Set.Ioo (-r) r,
      ∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂μ.withDensity w ≠ ∞ ∧
        ∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂μ.withDensity w =
          ∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂ν.withDensity w := by
    rintro s ⟨h1, h2⟩
    rw [hw, laplace_transform_tilt, laplace_transform_tilt]
    exact h _ (by linarith) (by linarith)
  have hfin : IsFiniteMeasure (μ.withDensity w) ∧ IsFiniteMeasure (ν.withDensity w) := by
    have h1 := key 0 h0
    simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, lintegral_one] at h1
    exact ⟨⟨h1.1.lt_top⟩, ⟨(h1.2 ▸ h1.1).lt_top⟩⟩
  have := hfin.1
  have := hfin.2
  have hint : ∀ (m : Measure ℝ) (s : ℝ), ∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂m ≠ ∞ →
      Integrable (fun x => Real.exp (s * x)) m := fun m s hm =>
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)).2 hm.lt_top⟩
  have hmemμ : Set.Ioo (-r) r ⊆ ProbabilityTheory.integrableExpSet id (μ.withDensity w) :=
    fun s hs => hint _ s (key s hs).1
  have hmemν : Set.Ioo (-r) r ⊆ ProbabilityTheory.integrableExpSet id (ν.withDensity w) :=
    fun s hs => hint _ s ((key s hs).2 ▸ (key s hs).1)
  have hmgf : ∀ s ∈ Set.Ioo (-r) r, ProbabilityTheory.mgf id (μ.withDensity w) s =
      ProbabilityTheory.mgf id (ν.withDensity w) s := by
    intro s hs
    have h1 : ∀ m : Measure ℝ, ProbabilityTheory.mgf id m s =
        (∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂m).toReal := fun m =>
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (by fun_prop)
    rw [h1, h1, (key s hs).2]
  have hU : IsPreconnected (Complex.re ⁻¹' Set.Ioo (-r) r) :=
    ((convex_Ioo (-r) r).linear_preimage Complex.reLm).isPreconnected
  have heq : Set.EqOn (ProbabilityTheory.complexMGF id (μ.withDensity w))
      (ProbabilityTheory.complexMGF id (ν.withDensity w)) (Complex.re ⁻¹' Set.Ioo (-r) r) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (z₀ := 0)
      (ProbabilityTheory.analyticOnNhd_complexMGF.mono
        fun z hz => interior_maximal hmemμ isOpen_Ioo hz)
      (ProbabilityTheory.analyticOnNhd_complexMGF.mono
        fun z hz => interior_maximal hmemν isOpen_Ioo hz)
      hU (by simpa using h0) ?_
    have hreal : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
        ProbabilityTheory.complexMGF id (μ.withDensity w) x =
          ProbabilityTheory.complexMGF id (ν.withDensity w) x := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h0.1 h0.2)] with x hx
      rw [ProbabilityTheory.complexMGF_ofReal, ProbabilityTheory.complexMGF_ofReal, hmgf x hx]
    have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.2
        ⟨(Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun x hx => by simpa using hx⟩
    exact ht.frequently hreal.frequently
  have hchar : charFun (μ.withDensity w) = charFun (ν.withDensity w) := by
    funext θ
    rw [← ProbabilityTheory.complexMGF_id_mul_I, ← ProbabilityTheory.complexMGF_id_mul_I]
    exact heq (by simpa using h0)
  have htilt := Measure.ext_of_charFun hchar
  have back : ∀ m : Measure ℝ,
      (m.withDensity w).withDensity (fun x => ENNReal.ofReal (Real.exp (-c * x))) = m := by
    intro m
    rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
    have h1 : w * (fun x => ENNReal.ofReal (Real.exp (-c * x))) = 1 := funext fun x => by
      rw [Pi.mul_apply, hw, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, Pi.one_apply]
    rw [h1, withDensity_one]
  rw [← back μ, ← back ν, htilt]

/-- Weak convergence tested on the positive part of a continuous function bounded from above. -/
private lemma laplace_tendsto_bounded {ι : Type*} {F : Filter ι} {P : ι → ProbabilityMeasure ℝ}
    {Q : ProbabilityMeasure ℝ} (hlim : Tendsto P F (𝓝 Q)) {g : ℝ → ℝ} (hg : Continuous g) (K : ℝ)
    (hK : ∀ x, g x ≤ K) :
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (g x) ∂(P i : Measure ℝ)) F
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂(Q : Measure ℝ))) := by
  have hle : ∀ x, ((g x).toNNReal : ℝ) ≤ K.toNNReal := fun x =>
    NNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal (hK x))
  refine ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hlim
    (BoundedContinuousFunction.mkOfBound ⟨fun x => (g x).toNNReal,
      continuous_real_toNNReal.comp hg⟩ K.toNNReal fun x y => ?_)
  rw [NNReal.dist_eq]
  exact abs_sub_le_iff.2
    ⟨(sub_le_self _ (NNReal.coe_nonneg (g y).toNNReal)).trans (hle x),
      (sub_le_self _ (NNReal.coe_nonneg (g x).toNNReal)).trans (hle y)⟩

/-- Monotone convergence for real functions that reach their limit. -/
private lemma laplace_lintegral_iSup (m : Measure ℝ) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, Measurable (f n)) (hmono : ∀ x, Monotone fun n => f n x)
    (hle : ∀ n x, f n x ≤ g x) (hex : ∀ x, ∃ n, g x ≤ f n x) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂m = ⨆ n, ∫⁻ x, ENNReal.ofReal (f n x) ∂m := by
  rw [← lintegral_iSup (fun n => (hf n).ennreal_ofReal)
    fun i j hij x => ENNReal.ofReal_le_ofReal (hmono x hij)]
  refine lintegral_congr fun x => le_antisymm ?_
    (iSup_le fun n => ENNReal.ofReal_le_ofReal (hle n x))
  obtain ⟨n, hn⟩ := hex x
  exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal hn)

/-- The transform of a weak limit at `t`, from the bound of the transforms at a larger `t'`. -/
private lemma laplace_limit_transform {ι : Type*} {F : Filter ι} [F.NeBot]
    {P : ι → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ} (hlim : Tendsto P F (𝓝 Q))
    {t t' : ℝ} (ht : 0 < t) (htt' : t < t') {m m' : ℝ≥0∞} (hm' : m' ≠ ∞)
    (h1 : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(P i : Measure ℝ)) F (𝓝 m))
    (h2 : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (Real.exp (t' * x)) ∂(P i : Measure ℝ)) F
      (𝓝 m')) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(Q : Measure ℝ) = m := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ → ℝ, f = fun (n : ℕ) (x : ℝ) => Real.exp (t * min x n) := ⟨_, rfl⟩
  have hcont : ∀ n, Continuous (f n) := fun n => by rw [hf]; fun_prop
  have hle : ∀ (n : ℕ) x, f n x ≤ Real.exp (t * x) := fun n x => by
    rw [hf]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_left _ _) ht.le)
  have htr : ∀ n, Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (f n x) ∂(P i : Measure ℝ)) F
      (𝓝 (∫⁻ x, ENNReal.ofReal (f n x) ∂(Q : Measure ℝ))) := fun n =>
    laplace_tendsto_bounded hlim (hcont n) (Real.exp (t * n)) fun x => by
      rw [hf]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.le)
  have hQ : ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(Q : Measure ℝ) =
      ⨆ n, ∫⁻ x, ENNReal.ofReal (f n x) ∂(Q : Measure ℝ) := by
    refine laplace_lintegral_iSup _ (fun n => (hcont n).measurable) (fun x i j hij => ?_) hle
      fun x => ?_
    · simp only [hf]
      exact Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (min_le_min le_rfl (Nat.cast_le.2 hij)) ht.le)
    · obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n, by simp only [hf, min_eq_left hn, le_refl]⟩
  refine le_antisymm ?_ ?_
  · rw [hQ]
    exact iSup_le fun n => le_of_tendsto_of_tendsto' (htr n) h1 fun i =>
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle n x)
  have htail : ∀ n : ℕ, m ≤ (∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(Q : Measure ℝ)) +
      ENNReal.ofReal (Real.exp (-((t' - t) * n))) * m' := by
    intro n
    have h3 : m ≤ (∫⁻ x, ENNReal.ofReal (f n x) ∂(Q : Measure ℝ)) +
        ENNReal.ofReal (Real.exp (-((t' - t) * n))) * m' := by
      refine le_of_tendsto_of_tendsto' h1
        ((htr n).add (ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top))) fun i => ?_
      have hfm : Measurable fun x => ENNReal.ofReal (f n x) := (hcont n).measurable.ennreal_ofReal
      rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left hfm]
      refine lintegral_mono fun x => ?_
      have hfx : 0 ≤ f n x := by rw [hf]; exact (Real.exp_pos _).le
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add hfx (by positivity),
        ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [hf]
      rcases le_total x n with hx | hx
      · rw [min_eq_left hx]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 (by nlinarith))
    exact h3.trans (add_le_add (hQ ▸ le_iSup (fun k => ∫⁻ x, ENNReal.ofReal (f k x)
      ∂(Q : Measure ℝ)) n) le_rfl)
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-((t' - t) * n))) * m') atTop
      (𝓝 0) := by
    have h4 : Tendsto (fun n : ℕ => Real.exp (-((t' - t) * n))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 htt'))
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h4) (Or.inr hm')
  have h5 := h0.const_add (∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(Q : Measure ℝ))
  rw [add_zero] at h5
  exact ge_of_tendsto' h5 htail

/-- Probability laws with bounded first absolute moments whose transforms converge to finite limits
on an interval `(0, δ)` converge weakly; the limit has these transforms and the same bound of the
first absolute moment, §9.3 [ss:density:3]. -/
theorem exists_limit_of_laplace {ι : Type*} {F : Filter ι} [F.NeBot] {μ : ι → ProbabilityMeasure ℝ}
    {C δ : ℝ} (hδ : 0 < δ)
    (hC : ∀ᶠ i in F, ∫⁻ x, ENNReal.ofReal |x| ∂(μ i : Measure ℝ) ≤ ENNReal.ofReal C)
    {m : ℝ → ℝ≥0∞} (hm : ∀ t : ℝ, 0 < t → t < δ → m t ≠ ∞ ∧
      Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(μ i : Measure ℝ)) F (𝓝 (m t))) :
    ∃ ν : ProbabilityMeasure ℝ, Tendsto μ F (𝓝 ν) ∧
      ∫⁻ x, ENNReal.ofReal |x| ∂(ν : Measure ℝ) ≤ ENNReal.ofReal C ∧
      ∀ t : ℝ, 0 < t → t < δ → ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(ν : Measure ℝ) = m t := by
  obtain ⟨s, hs⟩ : ∃ s : Set ι,
      s = {i | ∫⁻ x, ENNReal.ofReal |x| ∂(μ i : Measure ℝ) ≤ ENNReal.ofReal C} := ⟨_, rfl⟩
  have hsF : s ∈ F := hs ▸ hC
  have htight : IsTightMeasureSet {x : Measure ℝ | ∃ P ∈ μ '' s, (P : Measure ℝ) = x} := by
    refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
    have h0 : Tendsto (fun r : ℝ => ENNReal.ofReal C / ENNReal.ofReal r) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_div (a := ENNReal.ofReal C) ENNReal.tendsto_ofReal_atTop
        (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    refine iSup₂_le fun x hx => ?_
    obtain ⟨P, ⟨i, hi, rfl⟩, rfl⟩ := hx
    have hi' : ∫⁻ x, ENNReal.ofReal |x| ∂(μ i : Measure ℝ) ≤ ENNReal.ofReal C := by
      rw [hs] at hi
      exact hi
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hr)) (Or.inl ENNReal.ofReal_ne_top),
      mul_comm]
    refine le_trans ?_ (le_trans (mul_meas_ge_le_lintegral₀ (μ := (μ i : Measure ℝ))
      (f := fun x => ENNReal.ofReal |x|) (by fun_prop) (ENNReal.ofReal r)) hi')
    refine mul_le_mul_right (measure_mono fun x hx => ?_) _
    exact ENNReal.ofReal_le_ofReal (le_of_lt (by simpa [Real.norm_eq_abs] using hx))
  have hK : IsCompact (closure (μ '' s)) := isCompact_closure_of_isTightMeasureSet htight
  have hmem : ∀ᶠ i in F, μ i ∈ closure (μ '' s) :=
    mem_of_superset hsF fun i hi => subset_closure ⟨i, hi, rfl⟩
  have hclu : ∀ P : ProbabilityMeasure ℝ, MapClusterPt P F μ →
      ∫⁻ x, ENNReal.ofReal |x| ∂(P : Measure ℝ) ≤ ENNReal.ofReal C ∧
        ∀ t : ℝ, 0 < t → t < δ →
          ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(P : Measure ℝ) = m t := by
    intro P hP
    obtain ⟨G, hG⟩ : ∃ G : Filter ι, G = comap μ (𝓝 P) ⊓ F := ⟨_, rfl⟩
    have : G.NeBot := by
      have h1 : (map μ G).NeBot := by
        rw [hG, Filter.push_pull']
        exact hP
      exact h1.of_map
    have hlim : Tendsto μ G (𝓝 P) := hG ▸ tendsto_comap.mono_left inf_le_left
    have hGF : G ≤ F := hG ▸ inf_le_right
    refine ⟨?_, fun t ht htδ => ?_⟩
    · rw [laplace_lintegral_iSup (P : Measure ℝ) (f := fun (n : ℕ) x => min |x| n)
        (g := fun x => |x|) (fun n => by fun_prop)
        (fun x i j hij => min_le_min le_rfl (Nat.cast_le.2 hij)) (fun n x => min_le_left _ _)
        fun x => (exists_nat_ge |x|).imp fun n hn => le_min le_rfl hn]
      refine iSup_le fun n => ?_
      refine le_of_tendsto
        (laplace_tendsto_bounded hlim (by fun_prop) (n : ℝ) fun x => min_le_right _ _) ?_
      filter_upwards [hC.filter_mono hGF] with i hi
      exact le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (min_le_left _ _)) hi
    · have h1 := hm t ht htδ
      have h2 := hm ((t + δ) / 2) (by linarith) (by linarith)
      exact laplace_limit_transform hlim ht (by linarith) h2.1 (h1.2.mono_left hGF)
        (h2.2.mono_left hGF)
  obtain ⟨ν, -, hν⟩ : ∃ ν ∈ closure (μ '' s), ClusterPt ν (map μ F) :=
    hK (le_principal_iff.2 (mem_map.2 hmem))
  refine ⟨ν, hK.tendsto_nhds_of_unique_mapClusterPt hmem fun P _ hP => ?_, hclu ν hν⟩
  apply ProbabilityMeasure.toMeasure_injective
  refine measure_ext_of_laplace hδ fun t ht htδ => ?_
  rw [(hclu P hP).2 t ht htδ, (hclu ν hν).2 t ht htδ]
  exact ⟨(hm t ht htδ).1, rfl⟩

/-- Convergence of the integrals of a continuous function `φ` whose product with `e^{t₀v}`, `t₀`
the midpoint of the interval, is bounded from above. -/
private lemma laplace_tendsto_tilt {ι : Type*} {F : Filter ι} {μ : ι → Measure ℝ}
    {ν : Measure ℝ} {a b : ℝ} (hab : a < b) (h : ∀ t : ℝ, a < t → t < b →
      ∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v))) ∂ν ≠ ∞ ∧
      Tendsto (fun i => ∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v))) ∂μ i) F
        (𝓝 (∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v))) ∂ν)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (K : ℝ) (hK : ∀ v, φ v * Real.exp ((a + b) / 2 * v) ≤ K) :
    Tendsto (fun i => ∫⁻ v, ENNReal.ofReal (φ v) ∂μ i) F (𝓝 (∫⁻ v, ENNReal.ofReal (φ v) ∂ν)) := by
  rcases F.eq_or_neBot with rfl | _
  · exact tendsto_bot
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (a + b) / 2 := ⟨_, rfl⟩
  obtain ⟨η, hη'⟩ : ∃ η : ℝ, η = (b - a) / 4 := ⟨_, rfl⟩
  have hη : 0 < η := by linarith
  set w : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (Real.exp (-c * v)) with hw
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun v => φ v * Real.exp (c * v) := ⟨_, rfl⟩
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hgK : ∀ v, g v ≤ K := fun v => by rw [hg, hc]; exact hK v
  have hφg : ∀ m : Measure ℝ, ∫⁻ v, ENNReal.ofReal (g v) ∂m.withDensity w =
      ∫⁻ v, ENNReal.ofReal (φ v) ∂m := fun m =>
    laplace_lintegral_tilt m (-c) hgc.measurable.ennreal_ofReal fun v => by
      rw [mul_comm, ← ENNReal.ofReal_mul' (Real.exp_pos _).le, hg, mul_assoc, ← Real.exp_add,
        neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
  have hE : ∀ (m : Measure ℝ) (s : ℝ), ∫⁻ v, ENNReal.ofReal (Real.exp (s * v)) ∂m.withDensity w =
      ∫⁻ v, ENNReal.ofReal (Real.exp (-((c - s) * v))) ∂m := fun m s => by
    rw [hw, laplace_transform_tilt]
    refine lintegral_congr fun v => ?_
    rw [show (-c + s) * v = -((c - s) * v) by ring]
  have hconv : ∀ s : ℝ, -η ≤ s → s ≤ η →
      ∫⁻ v, ENNReal.ofReal (Real.exp (s * v)) ∂ν.withDensity w ≠ ∞ ∧
      Tendsto (fun i => ∫⁻ v, ENNReal.ofReal (Real.exp (s * v)) ∂(μ i).withDensity w) F
        (𝓝 (∫⁻ v, ENNReal.ofReal (Real.exp (s * v)) ∂ν.withDensity w)) := fun s h1 h2 => by
    simp only [hE]
    exact h (c - s) (by linarith) (by linarith)
  have hmass : ∀ m : Measure ℝ, ∫⁻ v, ENNReal.ofReal (Real.exp (0 * v)) ∂m = m Set.univ :=
    fun m => by simp
  have hM := hconv 0 (by linarith) hη.le
  simp only [hmass] at hM
  have hbd : ∀ l : Measure ℝ, ∫⁻ v, ENNReal.ofReal (g v) ∂l ≤ ENNReal.ofReal K * l Set.univ :=
    fun l => (lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hgK v)).trans_eq
      (lintegral_const _)
  simp only [← hφg]
  by_cases hM0 : ν.withDensity w Set.univ = 0
  · rw [Measure.measure_univ_eq_zero.1 hM0, lintegral_zero_measure]
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) hM.2
      (Or.inr ENNReal.ofReal_ne_top)
    rw [hM0, mul_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun i => hbd _
  have hgood : ∀ᶠ i in F, (μ i).withDensity w Set.univ ≠ 0 ∧ (μ i).withDensity w Set.univ ≠ ∞ :=
    (hM.2.eventually_ne hM0).and (hM.2.eventually_ne hM.1)
  have hprob : ∀ l : Measure ℝ, l Set.univ ≠ 0 → l Set.univ ≠ ∞ →
      IsProbabilityMeasure ((l Set.univ)⁻¹ • l) := fun l h0 h1 =>
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]⟩
  have hex : ∀ i, ∃ P : ProbabilityMeasure ℝ, (μ i).withDensity w Set.univ ≠ 0 →
      (μ i).withDensity w Set.univ ≠ ∞ →
      (P : Measure ℝ) = ((μ i).withDensity w Set.univ)⁻¹ • (μ i).withDensity w := fun i => by
    by_cases hi : (μ i).withDensity w Set.univ ≠ 0 ∧ (μ i).withDensity w Set.univ ≠ ∞
    · exact ⟨⟨_, hprob _ hi.1 hi.2⟩, fun _ _ => ProbabilityMeasure.coe_mk _ _⟩
    · exact ⟨⟨Measure.dirac 0, inferInstance⟩, fun h0 h1 => absurd ⟨h0, h1⟩ hi⟩
  choose P hP using hex
  obtain ⟨Q, hQ⟩ : ∃ Q : ProbabilityMeasure ℝ,
      (Q : Measure ℝ) = (ν.withDensity w Set.univ)⁻¹ • ν.withDensity w :=
    ⟨⟨_, hprob _ hM0 hM.1⟩, ProbabilityMeasure.coe_mk _ _⟩
  have hQint : ∀ f : ℝ → ℝ≥0∞, ∫⁻ v, f v ∂(Q : Measure ℝ) =
      (ν.withDensity w Set.univ)⁻¹ * ∫⁻ v, f v ∂ν.withDensity w := fun f => by
    rw [hQ, lintegral_smul_measure, smul_eq_mul]
  have hPint : ∀ᶠ i in F, ∀ f : ℝ → ℝ≥0∞, ∫⁻ v, f v ∂(P i : Measure ℝ) =
      ((μ i).withDensity w Set.univ)⁻¹ * ∫⁻ v, f v ∂(μ i).withDensity w :=
    hgood.mono fun i hi f => by rw [hP i hi.1 hi.2, lintegral_smul_measure, smul_eq_mul]
  have hdiv : ∀ s : ℝ, -η ≤ s → s ≤ η →
      ∫⁻ v, ENNReal.ofReal (Real.exp (s * v)) ∂(Q : Measure ℝ) ≠ ∞ ∧
      Tendsto (fun i => ∫⁻ v, ENNReal.ofReal (Real.exp (s * v)) ∂(P i : Measure ℝ)) F
        (𝓝 (∫⁻ v, ENNReal.ofReal (Real.exp (s * v)) ∂(Q : Measure ℝ))) := by
    intro s h1 h2
    rw [hQint]
    refine ⟨ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hM0) (hconv s h1 h2).1, ?_⟩
    refine Tendsto.congr' (hPint.mono fun i hi => (hi _).symm) ?_
    exact ENNReal.Tendsto.mul hM.2.inv
      (Or.inl (ENNReal.inv_ne_zero.2 hM.1)) (hconv s h1 h2).2 (Or.inr (ENNReal.inv_ne_top.2 hM0))
  have habs : ∀ l : Measure ℝ, ∫⁻ v, ENNReal.ofReal |v| ∂l ≤ ENNReal.ofReal η⁻¹ *
      (∫⁻ v, ENNReal.ofReal (Real.exp (η * v)) ∂l +
        ∫⁻ v, ENNReal.ofReal (Real.exp (-η * v)) ∂l) := fun l => by
    rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun v => ?_
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hη.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_inv_mul_iff₀ hη]
    have h1 : η * |v| ≤ Real.exp (η * |v|) := by linarith [Real.add_one_le_exp (η * |v|)]
    refine h1.trans ?_
    rcases abs_cases v with ⟨h2, -⟩ | ⟨h2, -⟩
    · rw [h2]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [h2, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0∞, L = ENNReal.ofReal η⁻¹ *
      (∫⁻ v, ENNReal.ofReal (Real.exp (η * v)) ∂(Q : Measure ℝ) +
        ∫⁻ v, ENNReal.ofReal (Real.exp (-η * v)) ∂(Q : Measure ℝ)) := ⟨_, rfl⟩
  have hηη : -η ≤ η := by linarith
  have hLtop : L ≠ ∞ := hL ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨(hdiv η hηη le_rfl).1, (hdiv (-η) le_rfl hηη).1⟩)
  have hmom : ∀ᶠ i in F,
      ∫⁻ v, ENNReal.ofReal |v| ∂(P i : Measure ℝ) ≤ ENNReal.ofReal (L + 1).toReal := by
    rw [ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨hLtop, ENNReal.one_ne_top⟩)]
    have h1 : Tendsto (fun i => ENNReal.ofReal η⁻¹ *
        (∫⁻ v, ENNReal.ofReal (Real.exp (η * v)) ∂(P i : Measure ℝ) +
          ∫⁻ v, ENNReal.ofReal (Real.exp (-η * v)) ∂(P i : Measure ℝ))) F (𝓝 L) := hL ▸
      ENNReal.Tendsto.const_mul ((hdiv η hηη le_rfl).2.add (hdiv (-η) le_rfl hηη).2)
        (Or.inr ENNReal.ofReal_ne_top)
    filter_upwards [h1.eventually_lt_const (ENNReal.lt_add_right hLtop one_ne_zero)] with i hi
    exact (habs _).trans hi.le
  obtain ⟨Q', hQ'lim, -, hQ'⟩ := exists_limit_of_laplace (F := F) (μ := P) (C := (L + 1).toReal)
    (δ := η) hη hmom (m := fun s => ∫⁻ v, ENNReal.ofReal (Real.exp (s * v)) ∂(Q : Measure ℝ))
    fun s h0 h1 => hdiv s (by linarith) h1.le
  have hQQ : (Q' : Measure ℝ) = (Q : Measure ℝ) :=
    measure_ext_of_laplace hη fun s h0 h1 =>
      ⟨(hQ' s h0 h1).symm ▸ (hdiv s (by linarith) h1.le).1, hQ' s h0 h1⟩
  have hfin := laplace_tendsto_bounded hQ'lim hgc K hgK
  rw [hQQ] at hfin
  have hQfin : ∫⁻ v, ENNReal.ofReal (g v) ∂(Q : Measure ℝ) ≠ ∞ :=
    ((hbd _).trans_lt (by rw [measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)).ne
  have hmul := ENNReal.Tendsto.mul hM.2 (Or.inl hM0) hfin (Or.inr hM.1)
  rw [hQint, ← mul_assoc, ENNReal.mul_inv_cancel hM0 hM.1, one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [hgood, hPint] with i hi hPi
  rw [hPi, ← mul_assoc, ENNReal.mul_inv_cancel hi.1 hi.2, one_mul]

/-- Vague convergence of measures from the convergence of the transforms on an open interval,
§9.2 [ss:density:2]. The measures may have infinite mass. -/
theorem vague_of_laplace {ι : Type*} {F : Filter ι} {μ : ι → Measure ℝ} {ν : Measure ℝ} {a b : ℝ}
    (hab : a < b) (h : ∀ t : ℝ, a < t → t < b →
      ∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v))) ∂ν ≠ ∞ ∧
      Tendsto (fun i => ∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v))) ∂μ i) F
        (𝓝 (∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v))) ∂ν)))
    {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun i => ∫⁻ v, ENNReal.ofReal (f v) ∂μ i) F (𝓝 (∫⁻ v, ENNReal.ofReal (f v) ∂ν)) := by
  have hexp : Continuous fun v => Real.exp ((a + b) / 2 * v) := by fun_prop
  obtain ⟨K, hK⟩ := (hf.mul hexp).bounded_above_of_compact_support hs.mul_right
  exact laplace_tendsto_tilt hab h hf K fun v => (le_abs_self _).trans (hK v)

/-- Convergence of the cumulative masses from the convergence of the transforms on an interval of
positive times, when the limit has no atoms, §9.2 [ss:density:2]. -/
theorem cumulative_of_laplace {ι : Type*} {F : Filter ι} {μ : ι → Measure ℝ} {ν : Measure ℝ}
    (hν : ∀ v : ℝ, ν {v} = 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h : ∀ t : ℝ, a < t → t < b → ∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v))) ∂ν ≠ ∞ ∧
      Tendsto (fun i => ∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v))) ∂μ i) F
        (𝓝 (∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v))) ∂ν))) (v : ℝ) :
    Tendsto (fun i => μ i (Set.Iic v)) F (𝓝 (ν (Set.Iic v))) ∧ ν (Set.Iic v) ≠ ∞ := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (a + b) / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by linarith
  have hfin : ∀ x : ℝ, ν (Set.Iic x) ≠ ∞ := by
    intro x
    have h1 : ν (Set.Iic x) ≤
        ∫⁻ u, ENNReal.ofReal (Real.exp (c * x)) * ENNReal.ofReal (Real.exp (-(c * u))) ∂ν := by
      rw [← lintegral_indicator_one measurableSet_Iic]
      refine lintegral_mono fun u => ?_
      by_cases hu : u ∈ Set.Iic x
      · rw [Set.indicator_of_mem hu, Pi.one_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add]
        have : u ≤ x := hu
        exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by nlinarith))
      · rw [Set.indicator_of_notMem hu]
        exact bot_le
    refine ne_top_of_le_ne_top ?_ h1
    rw [lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h c (by linarith) (by linarith)).1
  refine ⟨?_, hfin v⟩
  obtain ⟨up, hup⟩ : ∃ up : ℕ → ℝ → ℝ,
      up = fun (n : ℕ) (u : ℝ) => max 0 (min 1 (1 + (n + 1) * (v - u))) := ⟨_, rfl⟩
  obtain ⟨lo, hlo⟩ : ∃ lo : ℕ → ℝ → ℝ,
      lo = fun (n : ℕ) (u : ℝ) => max 0 (min 1 ((n + 1) * (v - u))) := ⟨_, rfl⟩
  have hupc : ∀ n, Continuous (up n) := fun n => by rw [hup]; fun_prop
  have hloc : ∀ n, Continuous (lo n) := fun n => by rw [hlo]; fun_prop
  have hup1 : ∀ n u, up n u ≤ 1 := fun n u => by
    rw [hup]
    exact max_le zero_le_one (min_le_left _ _)
  have hlo1 : ∀ n u, lo n u ≤ 1 := fun n u => by
    rw [hlo]
    exact max_le zero_le_one (min_le_left _ _)
  have hup_one : ∀ (n : ℕ) u, u ≤ v → up n u = 1 := fun n u hu => by
    have h1 : (0 : ℝ) ≤ (n + 1) * (v - u) := mul_nonneg (by positivity) (sub_nonneg.2 hu)
    simp only [hup]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hup_zero : ∀ (n : ℕ) u, 1 ≤ (n + 1) * (u - v) → up n u = 0 := fun n u hu => by
    simp only [hup]
    refine max_eq_left (le_trans (min_le_right _ _) ?_)
    linarith
  have hlo_one : ∀ (n : ℕ) u, 1 ≤ (n + 1) * (v - u) → lo n u = 1 := fun n u hu => by
    simp only [hlo]
    rw [min_eq_left hu, max_eq_right zero_le_one]
  have hlo_zero : ∀ (n : ℕ) u, v ≤ u → lo n u = 0 := fun n u hu => by
    have h1 : (n + 1) * (v - u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hu)
    simp only [hlo]
    exact max_eq_left (le_trans (min_le_right _ _) h1)
  have hup_far : ∀ (n : ℕ) u, v + 1 < u → up n u = 0 := fun n u hu =>
    hup_zero n u (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by linarith))
  have hconv : ∀ φ : ℝ → ℝ, Continuous φ → (∀ u, φ u ≤ 1) → (∀ u, v + 1 < u → φ u = 0) →
      Tendsto (fun i => ∫⁻ u, ENNReal.ofReal (φ u) ∂μ i) F
        (𝓝 (∫⁻ u, ENNReal.ofReal (φ u) ∂ν)) := by
    intro φ hφ h1 h0
    refine laplace_tendsto_tilt hab h hφ (Real.exp (c * (v + 1))) fun u => ?_
    rw [← hc]
    rcases le_or_gt u (v + 1) with hu | hu
    · exact (mul_le_of_le_one_left (Real.exp_pos _).le (h1 u)).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu hc0.le))
    · rw [h0 u hu, zero_mul]
      exact (Real.exp_pos _).le
  have hlo_le : ∀ (n : ℕ) (l : Measure ℝ), ∫⁻ u, ENNReal.ofReal (lo n u) ∂l ≤ l (Set.Iic v) := by
    intro n l
    rw [← lintegral_indicator_one measurableSet_Iic]
    refine lintegral_mono fun u => ?_
    by_cases hu : u ∈ Set.Iic v
    · rw [Set.indicator_of_mem hu]
      exact ENNReal.ofReal_le_one.2 (hlo1 n u)
    · rw [hlo_zero n u (le_of_lt (not_le.1 hu)), ENNReal.ofReal_zero]
      exact bot_le
  have hle_up : ∀ (n : ℕ) (l : Measure ℝ), l (Set.Iic v) ≤ ∫⁻ u, ENNReal.ofReal (up n u) ∂l := by
    intro n l
    rw [← lintegral_indicator_one measurableSet_Iic]
    refine lintegral_mono fun u => ?_
    by_cases hu : u ∈ Set.Iic v
    · rw [Set.indicator_of_mem hu, hup_one n u hu, ENNReal.ofReal_one, Pi.one_apply]
    · rw [Set.indicator_of_notMem hu]
      exact bot_le
  have hlarge : ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop, 1 ≤ (n + 1) * d := by
    intro d hd
    obtain ⟨N, hN⟩ := exists_nat_ge d⁻¹
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : d⁻¹ ≤ (n : ℝ) + 1 := hN.trans (le_add_of_le_of_nonneg (Nat.cast_le.2 hn) zero_le_one)
    calc (1 : ℝ) = d⁻¹ * d := (inv_mul_cancel₀ hd.ne').symm
      _ ≤ (n + 1) * d := mul_le_mul_of_nonneg_right h1 hd.le
  have hUlim : Tendsto (fun n => ∫⁻ u, ENNReal.ofReal (up n u) ∂ν) atTop (𝓝 (ν (Set.Iic v))) := by
    rw [← lintegral_indicator_one measurableSet_Iic]
    refine tendsto_lintegral_of_dominated_convergence ((Set.Iic (v + 1)).indicator 1)
      (fun n => (hupc n).measurable.ennreal_ofReal)
      (fun n => Eventually.of_forall fun u => ?_) ?_ (Eventually.of_forall fun u => ?_)
    · dsimp only
      by_cases hu : u ∈ Set.Iic (v + 1)
      · rw [Set.indicator_of_mem hu]
        exact ENNReal.ofReal_le_one.2 (hup1 n u)
      · rw [hup_far n u (not_le.1 hu), ENNReal.ofReal_zero]
        exact bot_le
    · rw [lintegral_indicator_one measurableSet_Iic]
      exact hfin _
    · by_cases hu : u ∈ Set.Iic v
      · rw [Set.indicator_of_mem hu]
        simp only [hup_one _ u hu, ENNReal.ofReal_one, Pi.one_apply]
        exact tendsto_const_nhds
      · rw [Set.indicator_of_notMem hu]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlarge (u - v) (sub_pos.2 (not_le.1 hu))] with n hn
        rw [hup_zero n u hn, ENNReal.ofReal_zero]
  have hLlim : Tendsto (fun n => ∫⁻ u, ENNReal.ofReal (lo n u) ∂ν) atTop (𝓝 (ν (Set.Iic v))) := by
    have hIio : ν (Set.Iio v) = ν (Set.Iic v) := by
      exact measure_congr (Iio_ae_eq_Iic' (hν v))
    rw [← hIio, ← lintegral_indicator_one measurableSet_Iio]
    refine tendsto_lintegral_of_dominated_convergence ((Set.Iic v).indicator 1)
      (fun n => (hloc n).measurable.ennreal_ofReal)
      (fun n => Eventually.of_forall fun u => ?_) ?_ (Eventually.of_forall fun u => ?_)
    · dsimp only
      by_cases hu : u ∈ Set.Iic v
      · rw [Set.indicator_of_mem hu]
        exact ENNReal.ofReal_le_one.2 (hlo1 n u)
      · rw [hlo_zero n u (le_of_lt (not_le.1 hu)), ENNReal.ofReal_zero]
        exact bot_le
    · rw [lintegral_indicator_one measurableSet_Iic]
      exact hfin _
    · by_cases hu : u ∈ Set.Iio v
      · rw [Set.indicator_of_mem hu]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlarge (v - u) (sub_pos.2 hu)] with n hn
        rw [hlo_one n u hn, ENNReal.ofReal_one, Pi.one_apply]
      · rw [Set.indicator_of_notMem hu]
        simp only [hlo_zero _ u (not_lt.1 hu), ENNReal.ofReal_zero]
        exact tendsto_const_nhds
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨n, hn⟩ := (hLlim.eventually_const_lt hx).exists
    have h0 : ∀ u, v + 1 < u → lo n u = 0 := fun u hu => hlo_zero n u (by linarith)
    filter_upwards [(hconv (lo n) (hloc n) (hlo1 n) h0).eventually_const_lt hn] with i hi
    exact hi.trans_le (hlo_le n _)
  · obtain ⟨n, hn⟩ := (hUlim.eventually_lt_const hx).exists
    filter_upwards [(hconv (up n) (hupc n) (hup1 n) (hup_far n)).eventually_lt_const hn]
      with i hi
    exact (hle_up n _).trans_lt hi

end AndersonEdge
