module

public import AndersonEdge.Walk.Kernel

/-!
# The mean of the bridge integral

The bridge probability of equality at two times and `E Y_T = O(1)`, §9.3 [ss:density:3].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-! ### Positions at fixed times -/

/-- The walk starts at `0` for almost every sample, §9.2 [ss:density:2]. -/
private lemma local_start (T : ℝ≥0) : ∀ᵐ w ∂walkLaw T, walkPos T w 0 = 0 := by
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  unfold walkLaw
  rcases eq_or_ne T 0 with hT | hT
  · have h0 : ∀ᵐ n ∂ProbabilityTheory.poissonMeasure (4 * T), n = 0 := by
      refine ae_iff_of_countable.2 fun n hn => ?_
      by_contra h
      apply hn
      rw [ProbabilityTheory.poissonMeasure_singleton, hT]
      simp [zero_pow h]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0] with w hw
    simp [walkPos, hw]
  · have h0 : ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)),
        ∀ i, u i ≠ 0 :=
      ae_all_iff.2 fun i =>
        (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure unitInterval))
          i).quasiMeasurePreserving.ae (Measure.ae_ne volume 0)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae h0)] with w hw
    refine Finset.sum_eq_zero fun i _ => ite_eq_right (not_le.2 ?_)
    exact mul_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hT))
      (unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 (hw i)))

/-- The law of the position at a time `u ≤ T` is the kernel at `u`, §9.2 [ss:density:2]. -/
private lemma local_marginal {T u : ℝ≥0} (hu : u ≤ T) (x : Plane) :
    walkLaw T {w | walkPos T w u = x} = ENNReal.ofReal (walkProb u x) := by
  have hτ : Monotone ![(0 : ℝ≥0), u] := by
    refine Fin.monotone_iff_le_succ.2 fun i => ?_
    fin_cases i
    simp
  have h := walk_increments T hτ (by simpa [Fin.last] using hu) ![x]
  simp only [Fin.forall_fin_one, Fin.prod_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_zero, tsub_zero] at h
  rw [← h]
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [local_start T] with w hw
  simp [hw]

/-- The probability of equal positions at two times together with the return; it depends on the time
difference only, §9.3 [ss:density:3]. -/
theorem walk_meet_prob {T s r : ℝ≥0} (hs : s ≤ r) (hr : r ≤ T) :
    walkLaw T {w | walkPos T w s = walkPos T w r ∧ walkPos T w T = 0} =
      ENNReal.ofReal (walkProb (r - s) 0 * walkProb (T - (r - s)) 0) := by
  have hsT : s ≤ T := hs.trans hr
  have hu : s + (T - r) ≤ T := by
    calc s + (T - r) ≤ r + (T - r) := by gcongr
      _ = T := add_tsub_cancel_of_le hr
  have he : s + (T - r) = T - (r - s) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, NNReal.coe_sub hr, NNReal.coe_sub (tsub_le_self.trans hr),
      NNReal.coe_sub hs]
    ring
  have hm : ∀ t : ℝ, Measurable fun w => walkPos T w t := (walk_measurable Space.plane T).1
  have hd : ∀ (a b : ℝ) (y : Plane), MeasurableSet {w | walkPos T w a - walkPos T w b = y} :=
    fun a b y => ((hm a).sub (hm b)) (measurableSet_singleton y)
  -- the return at the shorter time, split by the position at time `s`
  have h2 : ∑' y : Plane, ENNReal.ofReal (walkProb s y) * ENNReal.ofReal (walkProb (T - r) (-y)) =
      ENNReal.ofReal (walkProb (T - (r - s)) 0) := by
    have hτ : Monotone ![0, s, s + (T - r)] := by
      refine Fin.monotone_iff_le_succ.2 fun i => ?_
      fin_cases i <;> simp
    let G : Plane → Set WalkSample := fun y => {w | walkPos T w s - walkPos T w 0 = y} ∩
      {w | walkPos T w (s + (T - r) : ℝ≥0) - walkPos T w s = -y}
    have hG : ∀ y, walkLaw T (G y) =
        ENNReal.ofReal (walkProb s y) * ENNReal.ofReal (walkProb (T - r) (-y)) := by
      intro y
      have h := walk_increments T hτ (by simpa [Fin.last] using hu) ![y, -y]
      simpa [G, Fin.forall_fin_succ, Fin.prod_univ_two, Set.ofPred_and] using h
    have hdis : Pairwise (Function.onFun Disjoint G) := fun y z hyz =>
      Set.disjoint_left.2 fun w hy hz => hyz (hy.1.symm.trans hz.1)
    have hGm : ∀ y, MeasurableSet (G y) := fun y => (hd _ _ _).inter (hd _ _ _)
    have hU : (⋃ y, G y : Set WalkSample) =ᵐ[walkLaw T]
        {w | walkPos T w (s + (T - r) : ℝ≥0) = 0} := by
      refine Filter.eventuallyEqSet_iff.2 ?_
      filter_upwards [local_start T] with w hw
      simp only [G, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, hw, sub_zero]
      constructor
      · rintro ⟨y, rfl, h⟩
        rwa [sub_eq_iff_eq_add, neg_add_cancel] at h
      · intro h
        exact ⟨_, rfl, by rw [h, zero_sub]⟩
    simp only [← hG]
    rw [← measure_iUnion hdis hGm, measure_congr hU, local_marginal hu, he]
  have hτ : Monotone ![0, s, r, T] := by
    refine Fin.monotone_iff_le_succ.2 fun i => ?_
    fin_cases i
    · simp
    · simpa using hs
    · simpa using hr
  let F : Plane → Set WalkSample := fun y => {w | walkPos T w s - walkPos T w 0 = y} ∩
    ({w | walkPos T w r - walkPos T w s = 0} ∩ {w | walkPos T w T - walkPos T w r = -y})
  have hF : ∀ y, walkLaw T (F y) = ENNReal.ofReal (walkProb (r - s) 0) *
      (ENNReal.ofReal (walkProb s y) * ENNReal.ofReal (walkProb (T - r) (-y))) := by
    intro y
    have h := walk_increments T hτ (by simp [Fin.last]) ![y, 0, -y]
    rw [mul_left_comm, ← mul_assoc (ENNReal.ofReal (walkProb s y))]
    rw [mul_assoc (ENNReal.ofReal (walkProb s y))]
    simpa [F, Fin.forall_fin_succ, Fin.prod_univ_three, Set.ofPred_and, mul_assoc] using h
  have hdis : Pairwise (Function.onFun Disjoint F) := fun y z hyz =>
    Set.disjoint_left.2 fun w hy hz => hyz (hy.1.symm.trans hz.1)
  have hFm : ∀ y, MeasurableSet (F y) := fun y => (hd _ _ _).inter ((hd _ _ _).inter (hd _ _ _))
  have hU : (⋃ y, F y : Set WalkSample) =ᵐ[walkLaw T]
      {w | walkPos T w s = walkPos T w r ∧ walkPos T w T = 0} := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [local_start T] with w hw
    simp only [F, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, hw, sub_zero]
    constructor
    · rintro ⟨y, rfl, h1, h3⟩
      rw [sub_eq_zero] at h1
      rw [h1, sub_eq_iff_eq_add, neg_add_cancel] at h3
      exact ⟨h1.symm, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨_, rfl, by rw [h1, sub_self], by rw [h3, ← h1, zero_sub]⟩
  rw [← measure_congr hU, measure_iUnion hdis hFm]
  simp only [hF]
  rw [ENNReal.tsum_mul_left, h2]
  exact (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm

/-- The bridge law is a probability measure at every length. -/
theorem bridgeLaw_prob (T : ℝ≥0) : IsProbabilityMeasure (bridgeLaw T) := by
  have := walkLaw_prob T
  refine ProbabilityTheory.cond_isProbabilityMeasure fun h => ?_
  have hp : 0 < walkProb T 0 := walkProb_le.1 T
  rw [walkProb, h] at hp
  simp at hp

/-- At a fixed length `Y_T` is measurable and bounded; it is the area of the time set of equal
positions divided by `T` minus `a log T`. -/
theorem bridgeIntegral_bounds (T : ℝ) : Measurable (bridgeIntegral T) ∧ ∀ w : WalkSample,
    bridgeIntegral T w = T⁻¹ * walkMeet Space.plane T w - 1 / (4 * Real.pi) * Real.log T ∧
      (0 < T → -(1 / (4 * Real.pi) * Real.log T) ≤ bridgeIntegral T w ∧
        bridgeIntegral T w ≤ T / 2 - 1 / (4 * Real.pi) * Real.log T) := by
  have he : ∀ w, bridgeIntegral T w =
      T⁻¹ * walkMeet Space.plane T w - 1 / (4 * Real.pi) * Real.log T := fun w => by
    simp only [bridgeIntegral, walkMeet, Space.same]
  refine ⟨?_, fun w => ⟨he w, fun hT => ?_⟩⟩
  · rw [funext he]
    exact ((walk_measurable Space.plane T).2.1.const_mul _).sub_const _
  obtain ⟨h0, h1⟩ := walkMeet_bounds Space.plane hT.le w
  have h2 : 0 ≤ T⁻¹ * walkMeet Space.plane T w := mul_nonneg (inv_nonneg.2 hT.le) h0
  have h3 : T⁻¹ * walkMeet Space.plane T w ≤ T / 2 := by
    rw [inv_mul_le_iff₀ hT]
    linarith
  rw [he w]
  exact ⟨by linarith, by linarith⟩

/-! ### The convolution of return probabilities -/

/-- The return probability is continuous in the time, §9.3 [ss:density:3]. -/
private lemma local_cont : Continuous fun u : ℝ≥0 => walkProb u 0 := by
  have h : Continuous fun T : ℝ => walkLine T 0 := by
    unfold walkLine
    refine continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
    fun_prop
  simp only [walkProb_fourier, Prod.fst_zero, Prod.snd_zero]
  exact (h.comp NNReal.continuous_coe).mul (h.comp NNReal.continuous_coe)

/-- The integrand of the convolution is continuous, §9.3 [ss:density:3]. -/
private lemma local_conv_cont (T : ℝ≥0) :
    Continuous fun u : ℝ => walkProb u.toNNReal 0 * walkProb (T - u.toNNReal) 0 :=
  (local_cont.comp continuous_real_toNNReal).mul
    (local_cont.comp (continuous_const.sub continuous_real_toNNReal))

/-- The integrand of the convolution is symmetric under `u ↦ T - u`, §9.3 [ss:density:3]. -/
private lemma local_conv_symm (T : ℝ≥0) {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ T) :
    walkProb (T - u : ℝ).toNNReal 0 * walkProb (T - (T - u : ℝ).toNNReal) 0 =
      walkProb u.toNNReal 0 * walkProb (T - u.toNNReal) 0 := by
  obtain ⟨v, rfl⟩ : ∃ v : ℝ≥0, (v : ℝ) = u := ⟨u.toNNReal, Real.coe_toNNReal _ h0⟩
  have hv : v ≤ T := NNReal.coe_le_coe.1 hu
  rw [← NNReal.coe_sub hv, Real.toNNReal_coe, Real.toNNReal_coe, tsub_tsub_cancel_of_le hv,
    mul_comm]

/-- The convolution over `[0, T]` is twice the part over `[0, T / 2]`, §9.3 [ss:density:3]. -/
private lemma local_conv_half (T : ℝ≥0) :
    ∫ u in (0 : ℝ)..T, walkProb u.toNNReal 0 * walkProb (T - u.toNNReal) 0 =
      2 * ∫ u in (0 : ℝ)..(T / 2), walkProb u.toNNReal 0 * walkProb (T - u.toNNReal) 0 := by
  have hc := local_conv_cont T
  have hT : (0 : ℝ) ≤ T := T.property
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := (T : ℝ) / 2)
    (fun u : ℝ => walkProb u.toNNReal 0 * walkProb (T - u.toNNReal) 0) (T : ℝ)
  rw [sub_zero, sub_half] at h
  have e : ∫ u in (0 : ℝ)..(T / 2),
        walkProb (T - u : ℝ).toNNReal 0 * walkProb (T - (T - u : ℝ).toNNReal) 0 =
      ∫ u in (0 : ℝ)..(T / 2), walkProb u.toNNReal 0 * walkProb (T - u.toNNReal) 0 := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by positivity)] at hu
    exact local_conv_symm T hu.1 (by linarith [hu.2])
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (T : ℝ) / 2)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), ← h, e, two_mul]

/-- The convolution is symmetric, so the weight `T - u` becomes `T / 2`, §9.3 [ss:density:3]. -/
private lemma local_conv_weight (T : ℝ≥0) :
    ∫ u in (0 : ℝ)..T, (T - u) * (walkProb u.toNNReal 0 * walkProb (T - u.toNNReal) 0) =
      T / 2 * ∫ u in (0 : ℝ)..T, walkProb u.toNNReal 0 * walkProb (T - u.toNNReal) 0 := by
  have hc := local_conv_cont T
  have hT : (0 : ℝ) ≤ T := T.property
  set f : ℝ → ℝ := fun u => walkProb u.toNNReal 0 * walkProb (T - u.toNNReal) 0 with hf
  have h1 : ∫ u in (0 : ℝ)..T, (T - u) * f u = ∫ u in (0 : ℝ)..T, u * f u := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := (T : ℝ))
      (fun u : ℝ => (T - u) * f u) (T : ℝ)
    rw [sub_self, sub_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hT] at hu
    have e : f (T - u) = f u := local_conv_symm T hu.1 hu.2
    simp only [sub_sub_cancel, e]
  have h2 : ∫ u in (0 : ℝ)..T, (T - u) * f u =
      T * (∫ u in (0 : ℝ)..T, f u) - ∫ u in (0 : ℝ)..T, u * f u := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · simp only [sub_mul]
    · exact (continuous_const.mul hc).intervalIntegrable _ _
    · exact (continuous_id.mul hc).intervalIntegrable _ _
  linarith

/-! ### The mean of the bridge integral -/

/-- Integration of a function of the time difference over `0 < s < r < T`: the times with
`r - s = u` have length `T - u`, §9.3 [ss:density:3]. -/
private lemma local_triangle {T : ℝ} {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p in {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < T}, F (p.2 - p.1) =
      ∫⁻ u in Set.Ioc 0 T, ENNReal.ofReal (T - u) * F u := by
  set A := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < T} with hA
  have hAm : MeasurableSet A := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))
  set G : ℝ × ℝ → ℝ≥0∞ := A.indicator fun p => F (p.2 - p.1) with hG
  have hGm : Measurable G := (hF.comp (measurable_snd.sub measurable_fst)).indicator hAm
  have hGm' : Measurable fun q : ℝ × ℝ => G (q.1, q.1 + q.2) :=
    hGm.comp (f := fun q : ℝ × ℝ => (q.1, q.1 + q.2)) (by fun_prop)
  rw [← lintegral_indicator hAm, ← hG, Measure.volume_eq_prod, lintegral_prod G hGm.aemeasurable]
  have h1 : ∀ s : ℝ, ∫⁻ r, G (s, r) = ∫⁻ u, G (s, s + u) := fun s =>
    (lintegral_add_left_eq_self (fun r => G (s, r)) s).symm
  simp only [h1]
  rw [lintegral_lintegral_swap (f := fun s u => G (s, s + u)) hGm'.aemeasurable]
  have h2 : ∀ u : ℝ, ∫⁻ s, G (s, s + u) =
      (Set.Ioc 0 T).indicator (fun u => ENNReal.ofReal (T - u) * F u) u := by
    intro u
    by_cases hu : 0 < u
    · have e : (fun s => G (s, s + u)) = (Set.Ioo 0 (T - u)).indicator fun _ => F u := by
        funext s
        have : (s, s + u) ∈ A ↔ s ∈ Set.Ioo 0 (T - u) := by
          simp only [hA, Set.mem_ofPred_eq, Set.mem_Ioo, lt_add_iff_pos_right, hu, true_and,
            lt_sub_iff_add_lt]
        simp only [hG, Set.indicator_apply, this, add_sub_cancel_left]
      rw [e, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, sub_zero, mul_comm]
      by_cases h : u ≤ T
      · rw [Set.indicator_of_mem (show u ∈ Set.Ioc 0 T from ⟨hu, h⟩)]
      · rw [Set.indicator_of_notMem (show u ∉ Set.Ioc 0 T from fun h' => h h'.2),
          ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
    · have e : ∀ s, G (s, s + u) = 0 := fun s => by
        refine Set.indicator_of_notMem (fun h => hu ?_) _
        have : s < s + u := h.2.1
        linarith
      rw [lintegral_congr e, lintegral_zero,
        Set.indicator_of_notMem (show u ∉ Set.Ioc 0 T from fun h => hu h.1)]
  simp only [h2]
  rw [lintegral_indicator measurableSet_Ioc]

/-- The position is jointly measurable in the time and the sample. -/
private lemma local_pos_joint (T : ℝ) :
    Measurable fun q : ℝ × WalkSample => walkPos T q.2 q.1 := by
  have h : Measurable fun q : ℕ × ℝ × (ℕ → unitInterval) × (ℕ → Fin 4) =>
      walkPos T (q.1, q.2.2) q.2.1 := by
    refine measurable_from_prod_countable_right fun n => ?_
    have hi : ∀ i ∈ Finset.range n, Measurable fun q : ℝ × (ℕ → unitInterval) × (ℕ → Fin 4) =>
        if T * (q.2.1 i : ℝ) ≤ q.1 then unitStep (q.2.2 i) else 0 := fun i _ => by
      have h1 : Measurable fun q : ℝ × (ℕ → unitInterval) × (ℕ → Fin 4) =>
        T * (q.2.1 i : ℝ) := by fun_prop
      have h2 : Measurable fun q : ℝ × (ℕ → unitInterval) × (ℕ → Fin 4) => q.2.2 i := by
        fun_prop
      exact Measurable.ite (measurableSet_le h1 measurable_fst)
        ((measurable_of_countable unitStep).comp h2) measurable_const
    exact Finset.measurable_fun_sum _ hi
  exact h.comp (f := fun q : ℝ × WalkSample => (q.2.1, q.1, q.2.2)) (by fun_prop)

/-- The mean area of the time set of equal positions on the return event, by Tonelli and the
probability at two times, §9.3 [ss:density:3]. -/
private lemma local_meet_mean (T : ℝ≥0) :
    ∫⁻ w in {w | walkPos T w T = 0}, volume {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < T ∧
        walkPos T w p.1 = walkPos T w p.2} ∂walkLaw T =
      ENNReal.ofReal (∫ u in (0 : ℝ)..T, (T - u) *
        (walkProb u.toNNReal 0 * walkProb (T - u.toNNReal) 0)) := by
  have := walkLaw_prob T
  have hT : (0 : ℝ) ≤ T := T.property
  have hc := local_conv_cont T
  set f : ℝ → ℝ := fun u => walkProb u.toNNReal 0 * walkProb (T - u.toNNReal) 0 with hf
  have hf0 : ∀ u, 0 ≤ f u := fun u => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  set A := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < T} with hA
  have hAm : MeasurableSet A := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))
  have hE : MeasurableSet {w | walkPos T w T = 0} :=
    (walk_measurable Space.plane T).1 T (measurableSet_singleton 0)
  set M := {q : WalkSample × ℝ × ℝ | q.2 ∈ A ∧
    walkPos T q.1 q.2.1 = walkPos T q.1 q.2.2 ∧ walkPos T q.1 T = 0} with hM
  have hMm : MeasurableSet M := by
    have h1 : Measurable fun q : WalkSample × ℝ × ℝ => walkPos T q.1 q.2.1 :=
      (local_pos_joint T).comp (f := fun q : WalkSample × ℝ × ℝ => (q.2.1, q.1)) (by fun_prop)
    have h2 : Measurable fun q : WalkSample × ℝ × ℝ => walkPos T q.1 q.2.2 :=
      (local_pos_joint T).comp (f := fun q : WalkSample × ℝ × ℝ => (q.2.2, q.1)) (by fun_prop)
    exact (hAm.preimage measurable_snd).inter
      ((measurableSet_eq_fun h1 h2).inter (hE.preimage measurable_fst))
  have hw : ∀ w, volume (Prod.mk w ⁻¹' M) = {w | walkPos T w T = 0}.indicator
      (fun w => volume {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < T ∧
        walkPos T w p.1 = walkPos T w p.2}) w := by
    intro w
    by_cases h : walkPos T w T = 0
    · rw [Set.indicator_of_mem (show w ∈ {w | walkPos T w T = 0} from h)]
      refine congrArg _ (Set.ext fun p => ?_)
      simp only [hM, hA, Set.mem_preimage, Set.mem_ofPred_eq, h, and_true, and_assoc]
    · rw [Set.indicator_of_notMem (show w ∉ {w | walkPos T w T = 0} from h)]
      exact measure_mono_null (t := ∅) (fun p hp => h hp.2.2) measure_empty
  have hp : ∀ p : ℝ × ℝ, walkLaw T ((fun w => (w, p)) ⁻¹' M) =
      A.indicator (fun p => ENNReal.ofReal (f (p.2 - p.1))) p := by
    intro p
    by_cases h : p ∈ A
    · rw [Set.indicator_of_mem h]
      obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) = p.1 := ⟨p.1.toNNReal, Real.coe_toNNReal _ h.1.le⟩
      obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ) = p.2 :=
        ⟨p.2.toNNReal, Real.coe_toNNReal _ (h.1.trans h.2.1).le⟩
      have hsr : s ≤ r := NNReal.coe_le_coe.1 (by rw [hs, hr]; exact h.2.1.le)
      have hrT : r ≤ T := NNReal.coe_le_coe.1 (by rw [hr]; exact h.2.2.le)
      have hd : (p.2 - p.1).toNNReal = r - s := by
        rw [← hs, ← hr, ← NNReal.coe_sub hsr, Real.toNNReal_coe]
      have e : (fun w => (w, p)) ⁻¹' M =
          {w | walkPos T w s = walkPos T w r ∧ walkPos T w T = 0} := by
        ext w
        simp only [hM, Set.mem_preimage, Set.mem_ofPred_eq, h, true_and, hs, hr]
      rw [e, walk_meet_prob hsr hrT]
      simp only [hf, hd]
    · rw [Set.indicator_of_notMem h]
      exact measure_mono_null (t := ∅) (fun w hw => h hw.1) measure_empty
  have h1 := Measure.prod_apply (μ := walkLaw T) (ν := volume) hMm
  have h2 := Measure.prod_apply_symm (μ := walkLaw T) (ν := volume) hMm
  simp only [hw] at h1
  simp only [hp] at h2
  rw [lintegral_indicator hE] at h1
  rw [lintegral_indicator hAm] at h2
  have hFm : Measurable fun u => ENNReal.ofReal (f u) := hc.measurable.ennreal_ofReal
  rw [← h1, h2, hA, local_triangle hFm, intervalIntegral.integral_of_le hT,
    ofReal_integral_eq_lintegral_ofReal]
  · refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    exact (ENNReal.ofReal_mul (sub_nonneg.2 hu.2)).symm
  · exact (((continuous_const.sub continuous_id).mul hc).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun u hu => mul_nonneg (sub_nonneg.2 hu.2) (hf0 u))

/-- The mean of `Y_T` as the convolution of return probabilities, §9.3 [ss:density:3]. -/
theorem bridgeIntegral_mean {T : ℝ≥0} (hT : 0 < T) :
    ∫ w, bridgeIntegral T w ∂bridgeLaw T = (2 * walkProb T 0)⁻¹ *
      (∫ r in (0 : ℝ)..T, walkProb r.toNNReal 0 * walkProb (T - r.toNNReal) 0) -
        1 / (4 * Real.pi) * Real.log T := by
  have := walkLaw_prob T
  have := bridgeLaw_prob T
  have hTr : (0 : ℝ) < T := NNReal.coe_pos.2 hT
  have hp : 0 < walkProb T 0 := walkProb_le.1 T
  have hmeas : Measurable (walkMeet Space.plane T) := (walk_measurable Space.plane T).2.1
  have hb := walkMeet_bounds Space.plane hTr.le
  have hi : Integrable (walkMeet Space.plane T) (bridgeLaw T) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((T : ℝ) ^ 2 / 2)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (hb w).1]
    exact (hb w).2
  have hmeet : ∫ w, walkMeet Space.plane T w ∂bridgeLaw T = (walkProb T 0)⁻¹ *
      ∫ u in (0 : ℝ)..T, (T - u) * (walkProb u.toNNReal 0 * walkProb (T - u.toNNReal) 0) := by
    have hm : (walkLaw T {w | walkPos T w T = 0}).toReal = walkProb T 0 := by
      simp only [walkProb]
    have hv : ∀ w, ENNReal.ofReal (walkMeet Space.plane T w) =
        volume {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < T ∧
          walkPos T w p.1 = walkPos T w p.2} := by
      intro w
      simp only [walkMeet, Space.same]
      refine ENNReal.ofReal_toReal (ne_top_of_le_ne_top
        (measure_Icc_lt_top (a := ((0, 0) : ℝ × ℝ)) (b := ((T : ℝ), (T : ℝ)))).ne
        (measure_mono fun p hp => ?_))
      exact ⟨⟨hp.1.le, (hp.1.trans hp.2.1).le⟩, ⟨(hp.2.1.trans hp.2.2.1).le, hp.2.2.1.le⟩⟩
    have h0 : 0 ≤ ∫ u in (0 : ℝ)..T,
        (T - u) * (walkProb u.toNNReal 0 * walkProb (T - u.toNNReal) 0) :=
      intervalIntegral.integral_nonneg hTr.le fun u hu => mul_nonneg (sub_nonneg.2 hu.2)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    rw [bridgeLaw, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, hm,
      smul_eq_mul, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => (hb w).1)
        hmeas.aestronglyMeasurable]
    simp only [hv]
    rw [local_meet_mean, ENNReal.toReal_ofReal h0]
  rw [integral_congr_ae (ae_of_all _ fun w => ((bridgeIntegral_bounds T).2 w).1),
    integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, hmeet,
    integral_const, probReal_univ, one_smul, local_conv_weight]
  field_simp

/-! ### The bound of the mean -/

/-- The integral of the return probability is `a log T + O(1)`, §9.3 [ss:density:3]. -/
theorem walkProb_integral : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
    |(∫ r in (0 : ℝ)..T, walkProb r.toNNReal 0) - 1 / (4 * Real.pi) * Real.log T| ≤ C := by
  obtain ⟨C, hC, h⟩ := walkProb_zero
  refine ⟨1 + C, by positivity, fun T hT => ?_⟩
  set a : ℝ := 1 / (4 * Real.pi) with ha
  have hc : Continuous fun r : ℝ => walkProb r.toNNReal 0 :=
    local_cont.comp continuous_real_toNNReal
  have h01 : 0 ≤ ∫ r in (0 : ℝ)..1, walkProb r.toNNReal 0 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => ENNReal.toReal_nonneg
  have h02 : ∫ r in (0 : ℝ)..1, walkProb r.toNNReal 0 ≤ 1 := by
    have h1 : ∀ r : ℝ, walkProb r.toNNReal 0 ≤ 1 := fun r => by
      have := walkLaw_prob r.toNNReal
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    refine (intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
      intervalIntegrable_const fun r _ => h1 r).trans ?_
    simp
  have hne : ∀ r ∈ Set.uIcc 1 T, r ≠ 0 := fun r hr => by
    rw [Set.uIcc_of_le hT] at hr
    exact (lt_of_lt_of_le one_pos hr.1).ne'
  have hinv : IntervalIntegrable (fun r : ℝ => a * r⁻¹) volume 1 T :=
    (continuousOn_const.mul (continuousOn_inv₀.mono hne)).intervalIntegrable
  have hsqi : IntervalIntegrable (fun r : ℝ => C * (r ^ 2)⁻¹) volume 1 T :=
    (continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ fun r hr =>
      pow_ne_zero 2 (hne r hr))).intervalIntegrable
  have hlog : ∫ r in (1 : ℝ)..T, a * r⁻¹ = a * Real.log T := by
    rw [intervalIntegral.integral_const_mul,
      integral_inv_of_pos one_pos (lt_of_lt_of_le one_pos hT), div_one]
  have hsq : ∫ r in (1 : ℝ)..T, C * (r ^ 2)⁻¹ = C * (1 - T⁻¹) := by
    have hd : ∀ r ∈ Set.uIcc 1 T, HasDerivAt (fun r : ℝ => C * -r⁻¹) (C * (r ^ 2)⁻¹) r :=
      fun r hr => by
        have := ((hasDerivAt_inv (hne r hr)).neg).const_mul C
        rwa [neg_neg] at this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hsqi]
    ring
  have herr : |∫ r in (1 : ℝ)..T, (walkProb r.toNNReal 0 - a * r⁻¹)| ≤ C := by
    have h1 : ‖∫ r in (1 : ℝ)..T, (walkProb r.toNNReal 0 - a * r⁻¹)‖ ≤
        ∫ r in (1 : ℝ)..T, C * (r ^ 2)⁻¹ := by
      refine intervalIntegral.norm_integral_le_of_norm_le hT (ae_of_all _ fun r hr => ?_) hsqi
      have hr1 : (1 : ℝ) ≤ r := hr.1.le
      have h2 := h r.toNNReal (Real.one_le_toNNReal.2 hr1)
      rw [Real.coe_toNNReal r (zero_le_one.trans hr1)] at h2
      rw [Real.norm_eq_abs, ← div_eq_mul_inv, ← div_eq_mul_inv]
      exact h2
    rw [Real.norm_eq_abs, hsq] at h1
    refine h1.trans ?_
    have : 0 ≤ T⁻¹ := inv_nonneg.2 (zero_le_one.trans hT)
    nlinarith
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) hinv, hlog] at herr
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  rw [abs_le] at herr ⊢
  exact ⟨by linarith [herr.1], by linarith [herr.2]⟩

/-- `E Y_T = O(1)` under the bridge, §9.3 [ss:density:3]. -/
theorem bridge_mean_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ≥0, 1 ≤ T →
    |∫ w, bridgeIntegral T w ∂bridgeLaw T| ≤ C := by
  obtain ⟨C₁, T₀, hC₁, -, hratio⟩ := walkProb_ratio
  obtain ⟨C₂, hC₂, hle⟩ := walkProb_le.2
  obtain ⟨C₃, hC₃, hint⟩ := walkProb_integral
  set a : ℝ := 1 / (4 * Real.pi) with ha
  have ha0 : 0 < a := by positivity
  set T₁ : ℝ := max T₀ 2 with hT₁def
  have hT₁ : 2 ≤ T₁ := le_max_right _ _
  have hlog₁ : 0 ≤ Real.log T₁ := Real.log_nonneg (by linarith)
  refine ⟨max (C₁ * C₂ / 2 + C₃ + a * Real.log 2) (T₁ / 2 + a * Real.log T₁),
    lt_max_of_lt_right (add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg ha0.le hlog₁)),
    fun T hT => ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have := bridgeLaw_prob T
  rcases le_total (T : ℝ) T₁ with h | h
  · refine le_trans ?_ (le_max_right _ _)
    have hb : ∀ w, ‖bridgeIntegral T w‖ ≤ T₁ / 2 + a * Real.log T₁ := fun w => by
      have h1 := ((bridgeIntegral_bounds T).2 w).2 (by linarith)
      rw [← ha] at h1
      have h2 : a * Real.log T ≤ a * Real.log T₁ :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h) ha0.le
      have h3 : 0 ≤ a * Real.log T := mul_nonneg ha0.le (Real.log_nonneg hT1)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have := norm_integral_le_of_norm_le_const (μ := bridgeLaw T) (ae_of_all _ hb)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  refine le_trans ?_ (le_max_left _ _)
  have hT2 : 2 ≤ (T : ℝ) := hT₁.trans h
  have hp : 0 < walkProb T 0 := walkProb_le.1 T
  rw [bridgeIntegral_mean hT0, ← ha, local_conv_half]
  have hc : Continuous fun r : ℝ => walkProb r.toNNReal 0 :=
    local_cont.comp continuous_real_toNNReal
  have hfc := local_conv_cont T
  have hmain := hint ((T : ℝ) / 2) (by linarith)
  rw [Real.log_div (by linarith) two_ne_zero] at hmain
  -- the ratio of return probabilities up to half of the length
  have herr : |∫ r in (0 : ℝ)..(T / 2), ((walkProb T 0)⁻¹ *
      (walkProb r.toNNReal 0 * walkProb (T - r.toNNReal) 0) - walkProb r.toNNReal 0)| ≤
      C₁ * C₂ / 2 := by
    have h1 : ‖∫ r in (0 : ℝ)..(T / 2), ((walkProb T 0)⁻¹ *
        (walkProb r.toNNReal 0 * walkProb (T - r.toNNReal) 0) - walkProb r.toNNReal 0)‖ ≤
        C₁ * C₂ / T * |(T : ℝ) / 2 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
      rw [Set.uIoc_of_le (by positivity)] at hr
      have hr0 : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1.le
      have hrT : r.toNNReal ≤ T / 2 := NNReal.coe_le_coe.1 (by
        rw [hr0, NNReal.coe_div, NNReal.coe_ofNat]; exact hr.2)
      have hq := hratio T r.toNNReal ((le_max_left _ _).trans h) hrT
      have hu := hle r.toNNReal 0
      rw [hr0] at hq hu
      have e : (walkProb T 0)⁻¹ * (walkProb r.toNNReal 0 * walkProb (T - r.toNNReal) 0) -
          walkProb r.toNNReal 0 =
          walkProb r.toNNReal 0 * (walkProb (T - r.toNNReal) 0 / walkProb T 0 - 1) := by
        ring
      have hr1 : (1 + r) ≠ 0 := by linarith [hr.1]
      have hn : 0 ≤ walkProb r.toNNReal 0 := ENNReal.toReal_nonneg
      rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
      refine (mul_le_mul hu hq (abs_nonneg _) (div_nonneg hC₂.le (by linarith [hr.1]))).trans
        (le_of_eq ?_)
      field_simp
    rw [Real.norm_eq_abs] at h1
    refine h1.trans (le_of_eq ?_)
    rw [sub_zero, abs_of_nonneg (by positivity)]
    have : (T : ℝ) ≠ 0 := by linarith
    field_simp
  rw [intervalIntegral.integral_sub ((hfc.intervalIntegrable _ _).const_mul _)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at herr
  have e : (2 * walkProb T 0)⁻¹ *
      (2 * ∫ r in (0 : ℝ)..(T / 2), walkProb r.toNNReal 0 * walkProb (T - r.toNNReal) 0) =
      (walkProb T 0)⁻¹ *
        ∫ r in (0 : ℝ)..(T / 2), walkProb r.toNNReal 0 * walkProb (T - r.toNNReal) 0 := by
    field_simp
  rw [e]
  have hl : 0 ≤ a * Real.log 2 := mul_nonneg ha0.le (Real.log_nonneg one_le_two)
  rw [mul_sub] at hmain
  rw [abs_le] at herr hmain ⊢
  exact ⟨by linarith [herr.1, hmain.1], by linarith [herr.2, hmain.2]⟩

end AndersonEdge
