module

public import Anderson2D.Spectral.VariationOpen
public import Anderson2D.Plane.Construct

/-!
# The variation bound on the plane

(2.7) [bulk:variation] on the plane for Borel sets, from the tori, §47 [sp:sec].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D

/-- (2.7) [bulk:variation] on the plane for every Borel `J ⊆ I_κ`. -/
def PlaneVariationTarget : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 4 →
    ∃ c C C₀ M₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < C₀ ∧ 1 < M₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ x y : Plane, ∀ J : Set ℝ, MeasurableSet J → J ⊆ bulk κ →
        planeVariationBound M c C C₀ (spectralKernel M) J x y

/-! ### Measurability in the sample on Borel sets -/

/-- The variation of a Borel set under the plane spectral kernel is measurable in the sample. -/
private theorem variationPlane_measurable_variation (M : ℝ) (x y : Plane) {J : Set ℝ}
    (hJ : MeasurableSet J) : Measurable fun ω => (spectralKernel M ω y x).variation J :=
  (Measure.measurable_coe hJ).comp <| Measurable.measure_of_isPiSystem
    (S := {s : Set ℝ | IsOpen s}) BorelSpace.measurable_eq isPiSystem_isOpen
    (fun _ hs => variationOpen_measurable M x y hs) (variationOpen_measurable M x y isOpen_univ)

/-- The integral of a bounded continuous function over a Borel set against the plane spectral
kernel is measurable in the sample. -/
private theorem variationPlane_measurable_integral (M : ℝ) (x y : Plane)
    (ψ : BoundedContinuousFunction ℝ ℂ) {J : Set ℝ} (hJ : MeasurableSet J) :
    Measurable fun ω => (spectralKernel M ω y x).integral (J.indicator ψ)
      (ContinuousLinearMap.mul ℝ ℂ) := by
  have hψ : ∀ (ω : Plane → ℝ) (s : Set ℝ), MeasurableSet s →
      (spectralKernel M ω y x).Integrable (s.indicator ψ) :=
    fun ω s hs => (ψ.integrable _).indicator hs
  induction J, hJ using MeasurableSpace.induction_on_inter
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_isClosed (α := ℝ)))
      (isPiSystem_isClosed (α := ℝ)) with
  | empty => simp
  | basic F hF =>
    have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have hc : ∀ n : ℕ, Continuous fun v => (((thickenedIndicator (hδ n) F v : NNReal) : ℝ) : ℂ) :=
      fun n => Complex.continuous_ofReal.comp
        (NNReal.continuous_coe.comp (thickenedIndicator (hδ n) F).continuous)
    have h1 : ∀ n v, ‖(((thickenedIndicator (hδ n) F v : NNReal) : ℝ) : ℂ)‖ ≤ 1 := fun n v => by
      rw [Complex.norm_real, NNReal.norm_eq]
      exact_mod_cast thickenedIndicator_le_one (hδ n) F v
    set φ := fun n => BoundedContinuousFunction.ofNormedAddCommGroup _ (hc n) 1 (h1 n)
    refine measurable_of_tendsto_metrizable
      (fun n => construct_measurable_integral M (φ n * ψ) x y) (tendsto_pi_nhds.2 fun ω => ?_)
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => ‖ψ‖)
      (fun n => (φ n * ψ).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
    · refine (norm_mul_le (φ n v) (ψ v)).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) (h1 n v)).trans (ψ.norm_coe_le_norm v)
    · have h2 := tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure hδ
        tendsto_one_div_add_atTop_nhds_zero_nat F) v
      rw [hF.closure_eq] at h2
      have h3 := (((Complex.continuous_ofReal.comp NNReal.continuous_coe).tendsto _).comp
        h2).mul_const (ψ v)
      have h4 : (((F.indicator (fun _ => (1 : NNReal)) v : NNReal) : ℝ) : ℂ) * ψ v =
          F.indicator ψ v := by
        by_cases hv : v ∈ F <;> simp [hv]
      rw [← h4]
      exact h3
  | compl s hs ih =>
    have h : (fun ω => (spectralKernel M ω y x).integral (sᶜ.indicator ψ)
          (ContinuousLinearMap.mul ℝ ℂ)) =
        fun ω => (spectralKernel M ω y x).integral ψ (ContinuousLinearMap.mul ℝ ℂ) -
          (spectralKernel M ω y x).integral (s.indicator ψ) (ContinuousLinearMap.mul ℝ ℂ) := by
      funext ω
      rw [Set.indicator_compl, VectorMeasure.integral_sub (ψ.integrable _) (hψ ω s hs)]
    rw [h]
    exact (construct_measurable_integral M ψ x y).sub ih
  | iUnion f hd hf ih =>
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) ω => ∑ i ∈ Finset.range n, (spectralKernel M ω y x).integral
        ((f i).indicator ψ) (ContinuousLinearMap.mul ℝ ℂ))
      (fun n => Finset.measurable_sum _ fun i _ => ih i) (tendsto_pi_nhds.2 fun ω => ?_)
    have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, (spectralKernel M ω y x).integral
          ((f i).indicator ψ) (ContinuousLinearMap.mul ℝ ℂ) =
        (spectralKernel M ω y x).integral ((⋃ i ∈ Finset.range n, f i).indicator ψ)
          (ContinuousLinearMap.mul ℝ ℂ) := fun n => by
      rw [Finset.indicator_biUnion _ _ (hd.set_pairwise _),
        VectorMeasure.integral_finsetSum _ fun i _ => hψ ω (f i) (hf i)]
    simp only [h]
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => ‖ψ‖)
      (fun n => ψ.continuous.aestronglyMeasurable.indicator
        (Finset.measurableSet_biUnion _ fun i _ => hf i))
      (integrable_const _) (fun n => Eventually.of_forall fun v =>
        (norm_indicator_le_norm_self _ _).trans (ψ.norm_coe_le_norm v))
      (Eventually.of_forall fun v => tendsto_const_nhds.congr' ?_)
    by_cases hv : v ∈ ⋃ i, f i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hv
      filter_upwards [eventually_gt_atTop i] with n hn
      have h1 : v ∈ ⋃ j ∈ Finset.range n, f j := Set.mem_biUnion (Finset.mem_range.2 hn) hi
      rw [Set.indicator_of_mem hv, Set.indicator_of_mem h1]
    · refine Eventually.of_forall fun n => ?_
      have h1 : v ∉ ⋃ j ∈ Finset.range n, f j := fun h2 => by
        obtain ⟨j, -, hj⟩ := Set.mem_iUnion₂.1 h2
        exact hv (Set.mem_iUnion.2 ⟨j, hj⟩)
      exact (Set.indicator_of_notMem hv _).trans (Set.indicator_of_notMem h1 _).symm

/-- The time supremum of `|∫_J e^{-itv} dμ_yx(v)|` is measurable in the sample. -/
private theorem variationPlane_measurable_sup (M : ℝ) (x y : Plane) {J : Set ℝ}
    (hJ : MeasurableSet J) :
    Measurable fun ω => ⨆ t : ℝ, evolutionEntry (spectralKernel M ω) J x y t := by
  have hn : ∀ t v : ℝ, ‖Complex.exp (-Complex.I * t * v)‖ = 1 := fun t v => by
    simp [Complex.norm_exp]
  have hcv : ∀ t : ℝ, Continuous fun v : ℝ => Complex.exp (-Complex.I * t * v) := fun t => by
    fun_prop
  let ψ : ℝ → BoundedContinuousFunction ℝ ℂ := fun t =>
    BoundedContinuousFunction.ofNormedAddCommGroup _ (hcv t) 1 fun v => (hn t v).le
  have he : ∀ (ω : Plane → ℝ) (t : ℝ), evolutionEntry (spectralKernel M ω) J x y t =
      ‖(spectralKernel M ω y x).integral (J.indicator (ψ t))
        (ContinuousLinearMap.mul ℝ ℂ)‖ₑ := fun ω t => by
    rw [VectorMeasure.integral_indicator hJ]
    rfl
  have hc : ∀ ω : Plane → ℝ, Continuous (evolutionEntry (spectralKernel M ω) J x y) := fun ω =>
    (VectorMeasure.continuous_of_dominated (bound := fun _ => (1 : ℝ))
      (fun t => (hcv t).aestronglyMeasurable)
      (fun t => Eventually.of_forall fun v => (hn t v).le) (integrable_const _)
      (Eventually.of_forall fun v => by fun_prop)).eNorm
  have hsup : ∀ ω : Plane → ℝ, ⨆ t : ℝ, evolutionEntry (spectralKernel M ω) J x y t =
      ⨆ q : ℚ, evolutionEntry (spectralKernel M ω) J x y q := fun ω => by
    refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun q => le_iSup _ (q : ℝ))
    exact Rat.denseRange_cast.induction_on (p := fun s : ℝ =>
        evolutionEntry (spectralKernel M ω) J x y s ≤
          ⨆ q : ℚ, evolutionEntry (spectralKernel M ω) J x y q) t
      (isClosed_le (hc ω) continuous_const)
      fun q => le_iSup (fun q : ℚ => evolutionEntry (spectralKernel M ω) J x y q) q
  simp only [hsup]
  refine Measurable.iSup fun q => ?_
  simp only [he]
  exact (variationPlane_measurable_integral M x y (ψ q) hJ).eNorm

/-! ### The two inequalities -/

/-- `|∫_J e^{-itv} dμ_yx(v)| ≤ |μ_yx|(J)`, the first inequality of (2.7) [bulk:variation] at one
sample and one time. -/
private theorem variationPlane_entry_le (μ : Plane → Plane → ComplexMeasure ℝ) {J : Set ℝ}
    (hJ : MeasurableSet J) (x y : Plane) (t : ℝ) :
    evolutionEntry μ J x y t ≤ (μ y x).variation J := by
  have hB : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  have hn : ∀ v : ℝ, ‖Complex.exp (-Complex.I * t * v)‖ₑ = 1 := fun v => by
    rw [← ofReal_norm]
    simp [Complex.norm_exp]
  refine VectorMeasure.eNorm_integral_le_lintegral_eNorm.trans ?_
  simp only [hn, lintegral_one]
  rw [VectorMeasure.variation_restrict hJ, Measure.restrict_apply_univ]
  exact mul_le_of_le_one_left' hB

/-- The scale `K_v` of (2.3) [bulk:scale] is continuous in the energy for `M > 0`. -/
private theorem variationPlane_continuous_scale {M : ℝ} (hM : 0 < M) : Continuous (scale M) := by
  have h0 : ∀ v : ℝ, 0 < |v| + M⁻¹ := fun v =>
    add_pos_of_nonneg_of_pos (abs_nonneg v) (inv_pos.2 hM)
  have h1 : Continuous fun v : ℝ => Real.log (1 / (|v| + M⁻¹)) :=
    (continuous_const.div (continuous_abs.add continuous_const) fun v => (h0 v).ne').log
      fun v => (one_div_pos.2 (h0 v)).ne'
  exact continuous_const.div (continuous_const.add (h1.max continuous_const)) fun v =>
    (add_pos_of_pos_of_nonneg one_pos (le_max_right _ _)).ne'

/-- The second inequality of (2.7) [bulk:variation] on the plane, for Borel `J ⊆ I_κ'`: outer
regularity of the deterministic majorant `e^{-c d/R(v)} dv`, §47 [sp:sec]. -/
private theorem variationPlane_lintegral_le {κ κ' c C C₀ M : ℝ} (hκ : κ < κ') (hM : 0 < M)
    (hT : ∀ (l : ℕ) [NeZero l] (x y : Site l) (J : Set ℝ), MeasurableSet J → J ⊆ bulk κ →
      variationBound M c C C₀ J x y)
    (x y : Plane) {J : Set ℝ} (hJ : MeasurableSet J) (hJκ : J ⊆ bulk κ') :
    ∫⁻ ω, (spectralKernel M ω y x).variation J ∂planeLaw ≤ ENNReal.ofReal (C * Real.sqrt M *
      ∫ v in J, Real.exp (-c * (planeDist x y : ℝ) / Real.exp (C₀ * scale M v))) := by
  set g : ℝ → ℝ := fun v => Real.exp (-c * (planeDist x y : ℝ) / Real.exp (C₀ * scale M v))
    with hg
  have hgc : Continuous g := Real.continuous_exp.comp (continuous_const.div
    (Real.continuous_exp.comp (continuous_const.mul (variationPlane_continuous_scale hM)))
    fun _ => (Real.exp_pos _).ne')
  have hg0 : ∀ v, 0 ≤ g v := fun _ => (Real.exp_pos _).le
  set I : Set ℝ := Set.Ioo (-4 + κ) (4 - κ) with hI
  have hJI : J ⊆ I := fun v hv => by
    obtain ⟨h1, h2⟩ := hJκ hv
    exact ⟨by linarith, by linarith⟩
  have hIκ : I ⊆ bulk κ := Set.Ioo_subset_Icc_self
  have hgI : IntegrableOn g I := hgc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  set ν : Measure ℝ := (volume.restrict I).withDensity fun v => ENNReal.ofReal (g v) with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hgI.hasFiniteIntegral
  have hνs : ∀ s, MeasurableSet s → s ⊆ I → ν s = ENNReal.ofReal (∫ v in s, g v) := by
    intro s hs hsI
    rw [hν, withDensity_apply _ hs, Measure.restrict_restrict_of_subset hsI,
      ofReal_integral_eq_lintegral_ofReal (hgI.mono_set hsI) (Eventually.of_forall hg0)]
  have key : ∀ ε : ℝ, 0 < ε → ∫⁻ ω, (spectralKernel M ω y x).variation J ∂planeLaw ≤
      ENNReal.ofReal (C * Real.sqrt M * ((∫ v in J, g v) + ε)) := by
    intro ε hε
    obtain ⟨U, hJU, hU, hUν⟩ := J.exists_isOpen_lt_add (μ := ν) (measure_ne_top ν J)
      (ENNReal.ofReal_pos.2 hε).ne'
    have hG : IsOpen (U ∩ I) := hU.inter isOpen_Ioo
    have h1 := (planeVariation_lintegral_open hM hT x y hG (Set.inter_subset_right.trans hIκ)).2
    have h2 : ∫ v in U ∩ I, g v ≤ (∫ v in J, g v) + ε := by
      have h3 : ν (U ∩ I) ≤ ν J + ENNReal.ofReal ε :=
        (measure_mono Set.inter_subset_left).trans hUν.le
      have h4 : 0 ≤ ∫ v in J, g v := integral_nonneg hg0
      rwa [hνs _ hG.measurableSet Set.inter_subset_right, hνs J hJ hJI,
        ← ENNReal.ofReal_add h4 hε.le, ENNReal.ofReal_le_ofReal_iff (add_nonneg h4 hε.le)] at h3
    refine (lintegral_mono fun ω => measure_mono (Set.subset_inter hJU hJI)).trans (h1.trans ?_)
    rcases le_total 0 (C * Real.sqrt M) with ha | ha
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 ha)
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha (integral_nonneg hg0))]
      exact zero_le
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (C * Real.sqrt M * ((∫ v in J, g v) + ε)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (C * Real.sqrt M * ∫ v in J, g v))) := by
    refine (Continuous.tendsto' ?_ _ _ ?_).mono_left nhdsWithin_le_nhds
    · exact ENNReal.continuous_ofReal.comp (by fun_prop)
    · rw [add_zero]
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

/-! ### From the tori to the plane -/

/-- §47 [sp:sec]: (2.7) [bulk:variation] on all tori for Borel sets in `I_κ` gives it on the
plane, with the same constants, for Borel sets in `I_κ'`, `κ < κ'`. -/
theorem planeVariation_of_torusBound {κ κ' c C C₀ M : ℝ} (hκ : κ < κ') (hM : 0 < M)
    (hT : ∀ (l : ℕ) [NeZero l] (x y : Site l) (J : Set ℝ), MeasurableSet J → J ⊆ bulk κ →
      variationBound M c C C₀ J x y)
    (x y : Plane) (J : Set ℝ) (hJ : MeasurableSet J) (hJκ : J ⊆ bulk κ') :
    planeVariationBound M c C C₀ (spectralKernel M) J x y :=
  ⟨(variationPlane_measurable_sup M x y hJ).aemeasurable,
    (variationPlane_measurable_variation M x y hJ).aemeasurable,
    lintegral_mono fun ω => iSup_le fun t =>
      variationPlane_entry_le (spectralKernel M ω) hJ x y t,
    variationPlane_lintegral_le hκ hM hT x y hJ hJκ⟩

/-- §47 [sp:sec]: the torus variation clause gives the plane one. -/
theorem planeVariation_of_torus (h : TorusVariationTarget) : PlaneVariationTarget := by
  intro κ hκ hκ4
  obtain ⟨c, C, C₀, M₀, hc, hC, hC₀, hM₀, hT⟩ := h (κ / 2) (by linarith) (by linarith)
  exact ⟨c, C, C₀, M₀, hc, hC, hC₀, hM₀, fun M hM x y J hJ hJκ =>
    planeVariation_of_torusBound (by linarith : κ / 2 < κ) (by linarith) (hT M hM) x y J hJ hJκ⟩

end Anderson2D
