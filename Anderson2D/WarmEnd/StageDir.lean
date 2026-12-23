module

public import Anderson2D.WarmEnd.Rates
public import Anderson2D.WarmEnd.Step
public import Anderson2D.Source.StageEst
public import Anderson2D.TwoGauss.Net
public import Mathlib.Probability.CondVar

/-!
# The directions on one stage

(26.7) [low:B:7] and (26.8) [low:B:8] on one stage, given every past event.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists Anderson2D.Return
open Anderson2D.Stage Anderson2D.Regrade

noncomputable section

namespace Anderson2D.RLists

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-! ### Freezing one draw -/

section Put

variable {ι : Type*} {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The draw of the frozen history. -/
private theorem sd_put_draw (s₀ : ∀ k, Ωs k) {κ : ℕ} (hκ : κ < n) (ω : GridSpace ι n Ωs)
    (w : ι → ℝ) : drawAt (stageEst_put s₀ κ ω w) κ = w := by
  simp [drawAt, stageEst_put, hκ]

/-- Freezing twice. -/
private theorem sd_put_put (s₀ : ∀ k, Ωs k) (κ : ℕ) (ω : GridSpace ι n Ωs) (w w' : ι → ℝ) :
    stageEst_put s₀ κ (stageEst_put s₀ κ ω w) w' = stageEst_put s₀ κ ω w' := by
  unfold stageEst_put
  refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun j => ?_) rfl)
  · by_cases h : (k : ℕ) ≤ κ <;> simp [h]
  · by_cases h : (j : ℕ) < κ
    · simp [h]
    · simp [h]

variable [∀ k, MeasurableSpace (Ωs k)]

/-- The frozen history is a measurable function of the history and the draw. -/
private theorem sd_put_meas (s₀ : ∀ k, Ωs k) (κ : ℕ) :
    Measurable fun p : GridSpace ι n Ωs × (ι → ℝ) => stageEst_put s₀ κ p.1 p.2 := by
  refine Measurable.prodMk (Measurable.of_eval fun k => ?_)
    (Measurable.prodMk (Measurable.of_eval fun j => ?_) measurable_const)
  · by_cases h : (k : ℕ) ≤ κ
    · simp only [h, ite_true]
      exact (measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)
    · simp only [h, ite_false]
      exact measurable_const
  · by_cases h : (j : ℕ) < κ
    · simp only [h, ite_true]
      exact (measurable_pi_apply j).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))
    · by_cases h' : (j : ℕ) = κ
      · simp only [h', lt_irrefl, ite_false, ite_true]
        exact measurable_snd
      · simp only [h, ite_false, h']
        exact measurable_const

/-- For a fixed draw the frozen history is measurable for the past. -/
private theorem sd_put_past (s₀ : ∀ k, Ωs k) (κ : ℕ) (w : ι → ℝ) :
    Measurable[gridPast κ] fun ω : GridSpace ι n Ωs => stageEst_put s₀ κ ω w := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast κ
  refine Measurable.prodMk (Measurable.of_eval fun k => ?_)
    (Measurable.prodMk (Measurable.of_eval fun j => ?_) measurable_const)
  · by_cases h : (k : ℕ) ≤ κ
    · simp only [h, ite_true]
      exact Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂_of_le k h le_rfl))
    · simp only [h, ite_false]
      exact measurable_const
  · by_cases h : (j : ℕ) < κ
    · simp only [h, ite_true]
      exact Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le j h le_rfl))
    · by_cases h' : (j : ℕ) = κ
      · simp only [h', lt_irrefl, ite_false, ite_true]
        exact measurable_const
      · simp only [h, ite_false, h']
        exact measurable_const

/-- A function of the past does not see the frozen part. -/
private theorem sd_agree (s₀ : ∀ k, Ωs k) {κ : ℕ} {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] {f : GridSpace ι n Ωs → β} (hf : Measurable[gridPast κ] f)
    (ω : GridSpace ι n Ωs) (w : ι → ℝ) : f (stageEst_put s₀ κ ω w) = f ω := by
  set h : Bool → GridSpace ι n Ωs := fun b => if b then stageEst_put s₀ κ ω w else ω with hh
  have key : @Measurable Bool _ ⊥ (gridPast κ) h := by
    rw [measurable_iff_comap_le]
    simp only [gridPast, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp]
    refine sup_le (iSup₂_le fun k hk => ?_) (iSup₂_le fun j hj => ?_)
    · have e : (fun ω : GridSpace ι n Ωs => ω.1 k) ∘ h = fun _ => ω.1 k := by
        funext b
        cases b <;> simp [hh, stageEst_put, hk]
      rw [e, MeasurableSpace.comap_const]
    · have e : (fun ω : GridSpace ι n Ωs => ω.2.1 j) ∘ h = fun _ => ω.2.1 j := by
        funext b
        cases b <;> simp [hh, stageEst_put, hj]
      rw [e, MeasurableSpace.comap_const]
  have h2 : @Measurable Bool _ ⊥ _ (f ∘ h) := hf.comp key
  have h3 := h2 (measurableSet_singleton (f ω))
  rw [MeasurableSpace.measurableSet_bot_iff] at h3
  have h4 : false ∈ (f ∘ h) ⁻¹' {f ω} := by simp [hh]
  have h5 : true ∈ (f ∘ h) ⁻¹' {f ω} := by
    rcases h3 with h3 | h3
    · rw [h3] at h4
      exact absurd h4 (Set.notMem_empty _)
    · rw [h3]
      trivial
  simpa [hh] using h5

/-- The draws are measurable. -/
private theorem sd_draw_meas (κ : ℕ) :
    Measurable[gridPast (κ + 1)] fun ω : GridSpace ι n Ωs => drawAt ω κ := by
  by_cases h : κ < n
  · simp only [drawAt, h, dite_true]
    exact Measurable.of_comap_le (le_sup_of_le_right
      (le_iSup₂_of_le (⟨κ, h⟩ : Fin n) (Nat.lt_succ_self κ) le_rfl))
  · simp only [drawAt, h, dite_false]
    exact measurable_const

variable [Fintype ι]

private theorem sd_gauss_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

variable (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]

private theorem sd_grid_prob : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by
  have := sd_gauss_prob (ι := ι)
  unfold gridMeasure
  infer_instance

/-- The conditional expectation of a function that does not read the seed after step `κ` is the
integral over the frozen draw. -/
private theorem sd_freeze (s₀ : ∀ k, Ωs k) {κ : ℕ} (hκ : κ < n) {φ : GridSpace ι n Ωs → ℝ}
    (hφ : Measurable φ) (hinv : ∀ ω, φ (stageEst_put s₀ κ ω (drawAt ω κ)) = φ ω)
    (hint : Integrable φ (gridMeasure P)) :
    (gridMeasure P)[φ | gridPast κ] =ᵐ[gridMeasure P]
      fun ω => ∫ w, φ (stageEst_put s₀ κ ω w) ∂stdGauss ι := by
  have e : ∀ ω : GridSpace ι n Ωs, ω.2.1 ⟨κ, hκ⟩ = drawAt ω κ := fun ω => by simp [drawAt, hκ]
  have h := grid_freeze (ι := ι) P ⟨κ, hκ⟩ (fun ω => stageEst_put s₀ κ ω 0)
    (sd_put_past s₀ κ 0) (fun ω w => φ (stageEst_put s₀ κ ω w))
    (hφ.comp (sd_put_meas s₀ κ)) (by
      simp only [sd_put_put, e, hinv]
      exact hint)
  simp only [sd_put_put, e, hinv] at h
  exact h

/-- The integral over the frozen draw is measurable for the past. -/
private theorem sd_freeze_meas (s₀ : ∀ k, Ωs k) (κ : ℕ) {φ : GridSpace ι n Ωs → ℝ}
    (hφ : Measurable φ) :
    Measurable[gridPast κ] fun ω => ∫ w, φ (stageEst_put s₀ κ ω w) ∂stdGauss ι := by
  have := sd_gauss_prob (ι := ι)
  have h1 : StronglyMeasurable fun ω : GridSpace ι n Ωs =>
      ∫ w, φ (stageEst_put s₀ κ ω w) ∂stdGauss ι :=
    ((hφ.comp (sd_put_meas s₀ κ)).stronglyMeasurable).integral_prod_right' (ν := stdGauss ι)
  have h2 := h1.measurable.comp (sd_put_past (ι := ι) s₀ κ 0)
  simp only [Function.comp_def, sd_put_put] at h2
  exact h2

private theorem sd_freezeSet_meas (x : ℝ) : MeasurableSet (gaussFreezeSet (ι := ι) x) := by
  have e : gaussFreezeSet (ι := ι) x = ⋂ y, {w | |w y| ≤ x} := by
    ext w
    simp [gaussFreezeSet]
  rw [e]
  exact MeasurableSet.iInter fun y => measurableSet_le (by fun_prop) measurable_const

/-- On a past event, the draw of step `κ` leaves a set with the factor `P(E)`. -/
private theorem sd_draw_tail {κ : ℕ} (hκ : κ < n) {T : Set (ι → ℝ)} (hT : MeasurableSet T)
    {E : Set (GridSpace ι n Ωs)} (hE : MeasurableSet[gridPast κ] E) :
    (gridMeasure P).real (E ∩ {ω | drawAt ω κ ∈ T}) =
      (stdGauss ι).real T * (gridMeasure P).real E := by
  have := sd_gauss_prob (ι := ι)
  have := sd_grid_prob (ι := ι) P
  have e : ∀ ω : GridSpace ι n Ωs, ω.2.1 ⟨κ, hκ⟩ = drawAt ω κ := fun ω => by simp [drawAt, hκ]
  have hd : Measurable fun ω : GridSpace ι n Ωs => drawAt ω κ :=
    (sd_draw_meas κ).mono (gridPast_le _) le_rfl
  have hEm := gridPast_le κ _ hE
  have hint : Integrable (fun ω : GridSpace ι n Ωs => T.indicator (fun _ => (1 : ℝ)) (drawAt ω κ))
      (gridMeasure P) := (integrable_const (1 : ℝ)).indicator (hd hT)
  have h := grid_freeze (ι := ι) P ⟨κ, hκ⟩ (fun _ => ()) measurable_const
    (fun _ w => T.indicator (fun _ => (1 : ℝ)) w)
    ((measurable_const.indicator hT).comp measurable_snd) (by simpa only [e] using hint)
  simp only [e] at h
  have h1 := setIntegral_condExp (gridPast_le κ) hint hE
  rw [setIntegral_congr_ae hEm (h.mono fun ω hω _ => hω)] at h1
  have e1 : (fun ω : GridSpace ι n Ωs => T.indicator (fun _ => (1 : ℝ)) (drawAt ω κ)) =
      {ω | drawAt ω κ ∈ T}.indicator fun _ => (1 : ℝ) := rfl
  have hS : MeasurableSet {ω : GridSpace ι n Ωs | drawAt ω κ ∈ T} := hd hT
  rw [e1, setIntegral_indicator hS, setIntegral_const, setIntegral_const,
    integral_indicator hT, setIntegral_const] at h1
  simp only [smul_eq_mul, mul_one] at h1
  rw [← h1, mul_comm]

end Put

/-! ### Compensated sums under a past event -/

section Compensated

/-- `e^y ≤ 1 + y + (y²/2)(1 + |y|)` for `|y| ≤ 1`. -/
private theorem sd_exp {y : ℝ} (hy : |y| ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 * (1 + |y|) := by
  have h := (abs_le.1 (Real.exp_bound hy (n := 3) (by norm_num))).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  have h3 : |y| ^ 3 = y ^ 2 * |y| := by rw [pow_succ, sq_abs]
  rw [h3] at h
  have h4 : 0 ≤ y ^ 2 * |y| := by positivity
  norm_num at h
  linarith

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The conditional exponential moment of a bounded centred variable. -/
private theorem sd_mgf [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {b c : ℝ} (hc : 0 ≤ c) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ b)
    (h0 : μ[X | m] =ᵐ[μ] 0) (h2 : μ[fun ω => X ω ^ 2 | m] ≤ᵐ[μ] fun _ => c) (t : ℝ)
    (ht : |t| * (2 * b) < 1) :
    Integrable (fun ω => Real.exp (t * X ω)) μ ∧
      μ[fun ω => Real.exp (t * X ω) | m] ≤ᵐ[μ]
        fun _ => Real.exp (t ^ 2 * c / (2 * (1 - 2 * |t| * b))) := by
  obtain ⟨u, hu⟩ : ∃ u, u = |t| * b := ⟨_, rfl⟩
  have hu1 : u < 1 / 2 := by rw [hu]; linarith
  have htX : ∀ᵐ ω ∂μ, |t * X ω| ≤ u := hb.mono fun ω h => by
    rw [abs_mul, hu]; exact mul_le_mul_of_nonneg_left h (abs_nonneg t)
  have hu0 : 0 ≤ u := by
    obtain ⟨ω, hω⟩ := htX.exists
    exact (abs_nonneg _).trans hω
  have hXi : Integrable X μ :=
    Integrable.of_bound hX b (hb.mono fun ω h => by rwa [Real.norm_eq_abs])
  have hX2 : Integrable (fun ω => X ω ^ 2) μ :=
    Integrable.of_bound (hX.pow 2) (b ^ 2) (hb.mono fun ω h => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2)
  have hei : Integrable (fun ω => Real.exp (t * X ω)) μ :=
    Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul t))
      (Real.exp u) (htX.mono fun ω h => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (abs_le.1 h).2)
  refine ⟨hei, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = t ^ 2 / 2 * (1 + u) := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hdom : (fun ω => Real.exp (t * X ω)) ≤ᵐ[μ] fun ω => 1 + (t * X ω + k * X ω ^ 2) := by
    filter_upwards [htX] with ω h
    refine (sd_exp (h.trans (by linarith))).trans ?_
    have h1 : (t * X ω) ^ 2 / 2 * (1 + |t * X ω|) ≤ (t * X ω) ^ 2 / 2 * (1 + u) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (t * X ω) ^ 2 / 2 * (1 + u) = k * X ω ^ 2 := by rw [hk]; ring
    linarith
  have hsum : Integrable (fun ω => t * X ω + k * X ω ^ 2) μ :=
    (hXi.const_mul t).add (hX2.const_mul k)
  have hE : μ[fun ω => 1 + (t * X ω + k * X ω ^ 2) | m] =ᵐ[μ]
      fun ω => 1 + (t * μ[X | m] ω + k * μ[fun ω => X ω ^ 2 | m] ω) := by
    have e1 := condExp_add (integrable_const (1 : ℝ) (μ := μ)) hsum m
    have e2 := condExp_add (hXi.const_mul t) (hX2.const_mul k) m
    have e3 := condExp_smul (μ := μ) t X m
    have e4 := condExp_smul (μ := μ) k (fun ω => X ω ^ 2) m
    filter_upwards [e1, e2, e3, e4] with ω h1 h2 h3 h4
    change μ[(fun _ => (1 : ℝ)) + (fun ω => t * X ω + k * X ω ^ 2) | m] ω = _
    rw [h1, Pi.add_apply, condExp_const hm]
    congr 1
    change μ[(fun ω => t * X ω) + (fun ω => k * X ω ^ 2) | m] ω = _
    rw [h2, Pi.add_apply]
    congr 1
  filter_upwards [condExp_mono hei ((integrable_const (1 : ℝ)).add hsum) hdom, hE, h0, h2]
    with ω h1 h3 h4 h5
  refine h1.trans ?_
  change μ[fun ω => 1 + (t * X ω + k * X ω ^ 2) | m] ω ≤ _
  rw [h3, h4]
  have h6 : k * c ≤ t ^ 2 * c / (2 * (1 - 2 * |t| * b)) := by
    have hd : 0 < 2 * (1 - 2 * |t| * b) := by linarith
    rw [le_div_iff₀ hd, hk, show 2 * |t| * b = 2 * u by rw [hu]; ring]
    have h7 : (1 + u) * (1 - 2 * u) ≤ 1 := by nlinarith
    have h8 := mul_le_mul_of_nonneg_left h7 (mul_nonneg (sq_nonneg t) hc)
    linarith
  have h7 := mul_le_mul_of_nonneg_left h5 hk0
  have h8 := Real.add_one_le_exp (t ^ 2 * c / (2 * (1 - 2 * |t| * b)))
  simp only [Pi.zero_apply, mul_zero, zero_add]
  linarith

/-- Conditional expectations given a past are the same under the measure conditioned on an event
of that past. -/
private theorem sd_cond [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {E : Set Ω}
    (hE : MeasurableSet[m] E) (hE0 : μ E ≠ 0) {f : Ω → ℝ} (hf : Integrable f μ) :
    (ProbabilityTheory.cond μ E)[f | m] =ᵐ[ProbabilityTheory.cond μ E] μ[f | m] := by
  have := cond_isProbabilityMeasure hE0
  have hint : ∀ {g : Ω → ℝ}, Integrable g μ → Integrable g (ProbabilityTheory.cond μ E) :=
    fun hg => hg.restrict.smul_measure (ENNReal.inv_ne_top.2 hE0)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hint hf)
    (fun s _ _ => (hint integrable_condExp).integrableOn) (fun s hs _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  unfold ProbabilityTheory.cond
  rw [Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
    Measure.restrict_restrict (hm _ hs), setIntegral_condExp hm hf (hs.inter hE)]

/-- A maximal bound for a compensated sum of bounded increments, given an event of the past. -/
private theorem sd_freedman [IsProbabilityMeasure μ] (𝓕 : Filtration ℕ mΩ)
    (ξ : ℕ → Ω → ℝ) (c : ℕ → ℝ) (B : ℝ) (K : ℕ) (hξ : ∀ j, Measurable[𝓕 (j + 1)] (ξ j))
    (hb : ∀ j ω, |ξ j ω| ≤ B) (hc : ∀ j, 0 ≤ c j)
    (hv : ∀ j, μ[fun ω => ξ j ω ^ 2 | 𝓕 j] ≤ᵐ[μ] fun _ => c j) (E : Set Ω)
    (hE : MeasurableSet[𝓕 0] E) (x : ℝ) (hx : 0 ≤ x) :
    μ (E ∩ {ω | ∃ j ≤ K, x ≤ |∑ i ∈ Finset.range j, (ξ i ω - μ[ξ i | 𝓕 i] ω)|}) ≤
      ENNReal.ofReal (2 * Real.exp (-x ^ 2 /
        (2 * ((∑ j ∈ Finset.range K, c j) + 4 * B * x)))) * μ E := by
  by_cases hE0 : μ E = 0
  · rw [hE0, mul_zero]
    exact (measure_mono_null Set.inter_subset_left hE0).le
  have hP := cond_isProbabilityMeasure hE0
  obtain ⟨ν, hν⟩ : ∃ ν, ν = ProbabilityTheory.cond μ E := ⟨_, rfl⟩
  rw [← hν] at hP
  have hac : ν ≪ μ := hν ▸ cond_absolutelyContinuous
  obtain ⟨ω₀, -⟩ : (Set.univ : Set Ω).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := measure_univ (μ := μ)
    rw [h, measure_empty] at this
    exact zero_ne_one this
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0 ω₀)
  have hξ0 : ∀ j, Measurable (ξ j) := fun j => (hξ j).mono (𝓕.le _) le_rfl
  have hξi : ∀ j, Integrable (ξ j) μ := fun j =>
    Integrable.of_bound (hξ0 j).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb j ω)
  have hξi2 : ∀ j, Integrable (fun ω => ξ j ω ^ 2) μ := fun j =>
    Integrable.of_bound ((hξ0 j).pow_const 2).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb j ω) 2)
  have hD : ∀ j, ν[ξ j | 𝓕 j] =ᵐ[ν] μ[ξ j | 𝓕 j] := fun j => by
    rw [hν]; exact sd_cond (𝓕.le j) (𝓕.mono (Nat.zero_le j) _ hE) hE0 (hξi j)
  have hS : ∀ j, ν[fun ω => ξ j ω ^ 2 | 𝓕 j] =ᵐ[ν] μ[fun ω => ξ j ω ^ 2 | 𝓕 j] := fun j => by
    rw [hν]; exact sd_cond (𝓕.le j) (𝓕.mono (Nat.zero_le j) _ hE) hE0 (hξi2 j)
  have hiν : ∀ j, Integrable (ξ j) ν := fun j =>
    Integrable.of_bound (hξ0 j).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb j ω)
  have hDb : ∀ j, ∀ᵐ ω ∂ν, |μ[ξ j | 𝓕 j] ω| ≤ B := fun j => by
    exact hac.ae_le (ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ fun ω => hb j ω))
  have hmem : ∀ j, MemLp (ξ j) 2 ν := fun j =>
    MemLp.of_bound (hξ0 j).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb j ω)
  have hstep : ∀ j, ∀ t : ℝ, |t| * (2 * (2 * B)) < 1 →
      Integrable (fun ω => Real.exp (t * (ξ j ω - μ[ξ j | 𝓕 j] ω))) ν ∧
      ν[fun ω => Real.exp (t * (ξ j ω - μ[ξ j | 𝓕 j] ω)) | 𝓕 j] ≤ᵐ[ν]
        fun _ => Real.exp (t ^ 2 * c j / (2 * (1 - 2 * |t| * (2 * B)))) := by
    intro j t ht
    have hDi : Integrable (μ[ξ j | 𝓕 j]) ν :=
      Integrable.of_bound ((stronglyMeasurable_condExp.mono (𝓕.le j)).aestronglyMeasurable) B
        ((hDb j).mono fun ω h => by rwa [Real.norm_eq_abs])
    refine sd_mgf (𝓕.le j) ((hiν j).sub hDi).aestronglyMeasurable (hc j) ?_ ?_ ?_ t ht
    · filter_upwards [hDb j] with ω h
      exact (abs_sub _ _).trans (by linarith [hb j ω])
    · have h1 := condExp_sub (hiν j) hDi (𝓕 j)
      have h2 : ν[μ[ξ j | 𝓕 j] | 𝓕 j] = μ[ξ j | 𝓕 j] :=
        condExp_of_stronglyMeasurable (𝓕.le j) stronglyMeasurable_condExp hDi
      filter_upwards [h1, hD j] with ω h3 h4
      change ν[ξ j - μ[ξ j | 𝓕 j] | 𝓕 j] ω = 0
      rw [h3, Pi.sub_apply, h2, h4, sub_self]
    · have h1 := condVar_ae_le_condExp_sq (𝓕.le j) (hmem j)
      have h2 : ν[fun ω => (ξ j ω - μ[ξ j | 𝓕 j] ω) ^ 2 | 𝓕 j] =ᵐ[ν] Var[ξ j; ν | 𝓕 j] :=
        condExp_congr_ae ((hD j).mono fun ω h => by
          change (ξ j ω - μ[ξ j | 𝓕 j] ω) ^ 2 = (ξ j ω - ν[ξ j | 𝓕 j] ω) ^ 2
          rw [h])
      filter_upwards [h1, h2, hS j, hac.ae_le (hv j)] with ω h3 h4 h5 h6
      exact h4.le.trans (h3.trans (h5.le.trans h6))
  have hF := freedman_maximal (P := ν) 𝓕
    (fun j ω => ∑ i ∈ Finset.range j, (ξ i ω - μ[ξ i | 𝓕 i] ω)) c (2 * B) K
    (fun j => Finset.measurable_sum _ fun i hi =>
      ((hξ i).mono (𝓕.mono (Finset.mem_range.1 hi)) le_rfl).sub
        ((stronglyMeasurable_condExp.measurable).mono
          (𝓕.mono (Finset.mem_range.1 hi).le) le_rfl))
    (fun ω => by simp) (by positivity) hc
    (fun j _ t ht => by
      simp only [Finset.sum_range_succ, add_sub_cancel_left]
      exact (hstep j t ht).1)
    (fun j _ t ht => by
      simp only [Finset.sum_range_succ, add_sub_cancel_left]
      exact (hstep j t ht).2) x hx
  obtain ⟨Q, hQ⟩ : ∃ Q : Set Ω,
      Q = {ω | ∃ j ≤ K, x ≤ |∑ i ∈ Finset.range j, (ξ i ω - μ[ξ i | 𝓕 i] ω)|} := ⟨_, rfl⟩
  rw [← hQ] at hF ⊢
  have h1 : μ (E ∩ Q) = ν Q * μ E := by
    rw [hν, cond_mul_eq_inter ((𝓕.le 0) _ hE)]
  rw [h1]
  refine mul_le_mul_left ?_ _
  rw [← ofReal_measureReal (μ := ν)]
  refine ENNReal.ofReal_le_ofReal (hF.trans_eq ?_)
  congr 4
  ring

end Compensated

section Tail

/-- The mass of the complement of the freeze set at `v^{−1/12}` is at most `N c v²`. -/
private theorem sd_tail : ∃ c : ℝ, 0 < c ∧ ∀ (ι : Type) [Fintype ι] (v : ℝ), 0 < v →
    (stdGauss ι).real (gaussFreezeSet (ι := ι) (v ^ (-(1 / 12) : ℝ)))ᶜ ≤
      Fintype.card ι * (c * v ^ 2) := by
  refine ⟨2 * (2 ^ 12 * (Nat.factorial 12 : ℝ)), by positivity, ?_⟩
  intro ι _ v hv
  have := sd_gauss_prob (ι := ι)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = v ^ (-(1 / 12) : ℝ) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact Real.rpow_pos_of_pos hv _
  rw [← hx]
  have hsub : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
    · rw [mgf_id_gaussianReal]
      simp
  have hexp : Real.exp (-x ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤
      2 ^ 12 * (Nat.factorial 12 : ℝ) * v ^ 2 := by
    have h1 := Real.pow_div_factorial_le_exp (x := x ^ 2 / 2) (by positivity) 12
    have h2 : x ^ 24 * v ^ 2 = 1 := by
      rw [hx, ← Real.rpow_natCast (v ^ _), ← Real.rpow_mul hv.le, ← Real.rpow_natCast v 2,
        ← Real.rpow_add hv]
      norm_num
    have h3 : (x ^ 2 / 2) ^ 12 = x ^ 24 / 2 ^ 12 := by ring
    rw [h3] at h1
    have h4 : Real.exp (-x ^ 2 / (2 * ((1 : NNReal) : ℝ))) = (Real.exp (x ^ 2 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      push_cast
      ring
    rw [h4]
    refine inv_le_of_inv_le₀ (by positivity) (le_trans (le_of_eq ?_) h1)
    have hv2 : v ^ 2 ≠ 0 := by positivity
    rw [show x ^ 24 = (v ^ 2)⁻¹ from eq_inv_of_mul_eq_one_left h2]
    field_simp
  have hone : ∀ y : ι, (stdGauss ι).real {w | x < |w y|} ≤
      2 * (2 ^ 12 * (Nat.factorial 12 : ℝ)) * v ^ 2 := by
    intro y
    have hmp : MeasurePreserving (fun w : ι → ℝ => w y) (stdGauss ι) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : ι => gaussianReal 0 1) y
    have hT : MeasurableSet {t : ℝ | x < |t|} := measurableSet_lt measurable_const (by fun_prop)
    have h1 : (stdGauss ι).real {w | x < |w y|} = (gaussianReal 0 1).real {t | x < |t|} :=
      hmp.measureReal_preimage hT.nullMeasurableSet
    have h2 : {t : ℝ | x < |t|} ⊆ {t | x ≤ id t} ∪ {t | x ≤ (-id : ℝ → ℝ) t} := by
      intro t ht
      rcases lt_abs.1 (show x < |t| from ht) with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
    rw [h1]
    refine (measureReal_mono h2).trans ((measureReal_union_le _ _).trans ?_)
    have h3 : (gaussianReal 0 1).real {t : ℝ | x ≤ id t} ≤ _ := hsub.measure_ge_le hx0.le
    have h4 : (gaussianReal 0 1).real {t : ℝ | x ≤ (-id : ℝ → ℝ) t} ≤ _ :=
      hsub.neg.measure_ge_le hx0.le
    exact (add_le_add (h3.trans hexp) (h4.trans hexp)).trans_eq (by ring)
  have e : (gaussFreezeSet (ι := ι) x)ᶜ = ⋃ y ∈ (Finset.univ : Finset ι), {w | x < |w y|} := by
    ext w
    simp [gaussFreezeSet]
  rw [e]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun y _ => hone y).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Tail

/-! ### The states of a stage -/

section State

/-- The complex form of `U = RGS`: `UᴴU = Sᵀ(Im G)S`, from the Ward identity
`Gᴴ diag(βy) G = Im G`. -/
private theorem sd_gram {d : RespData l} (hβ : ∀ x, 0 ≤ d.β * d.y x)
    (hW : d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
      (d.G.map Complex.im).map Complex.ofReal) (S : Matrix (Site l) (Fin kk) ℝ) :
    (srcU d S)ᴴ * srcU d S = (srcGram d S).map Complex.ofReal := by
  have hS : (S.map Complex.ofReal)ᴴ = Sᵀ.map Complex.ofReal := by
    ext i j
    simp
  have hm : ∀ {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ),
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
    fun A B => Matrix.map_mul (f := Complex.ofRealHom)
  rw [srcGram, hm, hm, ← hW, ← hS, srcU, conjTranspose_mul, conjTranspose_mul,
    diagonal_conjTranspose]
  have e : diagonal (star fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ)) *
      diagonal (fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ)) =
      diagonal fun x => ((d.β * d.y x : ℝ) : ℂ) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext x
    rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hβ x)]
  rw [← e]
  simp only [Matrix.mul_assoc]

/-- The resolvent of a complex symmetric base is symmetric. -/
private theorem sd_G_symm {H0 : Matrix (Site l) (Site l) ℂ} (hH : H0ᵀ = H0) (E γ Y : ℝ)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (baseData H0 E γ Y p ν).Gᵀ = (baseData H0 E γ Y p ν).G := by
  have hP : (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)ᵀ =
      fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν := by
    simp only [fieldPencil, respHam', transpose_sub, transpose_add, hH, diagonal_transpose,
      transpose_smul, transpose_one]
  simp only [baseData, transpose_smul, transpose_nonsing_inv, hP]

omit [NeZero l] in
/-- A real symmetric matrix is complex symmetric. -/
private theorem sd_realSym {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) : H0ᵀ = H0 := by
  ext a b
  have h := congrFun (congrFun hH.1 a) b
  rw [conjTranspose_apply] at h
  rw [transpose_apply, ← h, Complex.star_def, Complex.conj_eq_iff_im.2 (hH.2 b a)]

/-- The Ward identity at a positive root of (4.2) for a real symmetric base. -/
private theorem sd_ward {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ Y : ℝ}
    (hY : 0 < Y) {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hr : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν) :
    let d := baseData H0 E γ Y p ν
    d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
      (d.G.map Complex.im).map Complex.ofReal := by
  intro d
  set β := remVar γ p.2
  set A := fieldPencil (respHam' H0 p.1) E β ν with hA
  have hAe : A = respHam' H0 p.1 - diagonal (fun x => (E : ℂ) + (β : ℂ) * ν x) := by
    ext i k
    simp only [hA, fieldPencil, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hAG : (respHam' H0 p.1 - diagonal (fun x => (E : ℂ) + (β : ℂ) * ν x)) * A⁻¹ = 1 := by
    rw [← hAe]
    exact Matrix.mul_nonsing_inv A hr.1
  have hherm : (respHam' H0 p.1).IsHermitian :=
    hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (p.1 x)))
  have hw := Anderson2D.Ward.imaginaryPart_sub_diagonal hherm hAG
  have hdG : d.G = ((Y⁻¹ : ℝ) : ℂ) • A⁻¹ := rfl
  have hsymm : d.Gᵀ = d.G := sd_G_symm (sd_realSym hH) E γ Y p ν
  have hAsymm : ∀ a b, A⁻¹ b a = A⁻¹ a b := by
    intro a b
    have h := congrFun (congrFun hsymm a) b
    rw [transpose_apply, hdG, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (inv_pos.2 hY).ne') h
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hd : (fun x => ((d.β * d.y x : ℝ) : ℂ)) =
      fun x => (Y : ℂ) * (((E : ℂ) + (β : ℂ) * ν x).im : ℂ) := by
    funext x
    have h1 : d.β = Y ^ 2 * β := rfl
    have h2 : d.y x = (ν x).im / Y := by
      change (ν x / (Y : ℂ)).im = _
      exact Complex.div_ofReal_im _ _
    have h3 : ((E : ℂ) + (β : ℂ) * ν x).im = β * (ν x).im := by
      simp [Complex.add_im, Complex.mul_im]
    rw [h1, h2, h3]
    push_cast
    field_simp
  have hdiag : diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) =
      (Y : ℂ) • diagonal (fun x => (((E : ℂ) + (β : ℂ) * ν x).im : ℂ)) := by
    rw [hd, ← diagonal_smul]
    rfl
  have hall : d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
      ((Y⁻¹ : ℝ) : ℂ) • star ((Y⁻¹ : ℝ) : ℂ) • (Y : ℂ) •
        (A⁻¹ᴴ * diagonal (fun x => (((E : ℂ) + (β : ℂ) * ν x).im : ℂ)) * A⁻¹) := by
    rw [hdiag, hdG, conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [smul_comm (star ((Y⁻¹ : ℝ) : ℂ)) (Y : ℂ)]
  rw [hall, ← hw, hdG]
  ext a b
  have him : (imaginaryPart A⁻¹ : Matrix (Site l) (Site l) ℂ) a b =
      ((A⁻¹ a b).im : ℂ) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.sub_apply, conjTranspose_apply, hAsymm a b, Complex.star_def, Complex.sub_conj,
      smul_eq_mul, Complex.real_smul]
    push_cast
    linear_combination -((A⁻¹ a b).im : ℂ) * Complex.I_mul_I
  simp only [Matrix.smul_apply, him, map_apply, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.im_ofReal_mul]
  push_cast
  field_simp

/-- `F` and `ℋ` do not see the default root: a state with a positive root comes from a root. -/
private theorem sd_root_of {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} (hY : 0 < Y)
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ} (h : SrcRoot (baseData H0 E γ Y p ν)) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν := by
  obtain ⟨-, -, hy, hν, -, -⟩ := h
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  set A := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν with hA
  have h1 : ∀ x, ν x = A⁻¹ x x := fun x => by
    have h2 := hν x
    simp only [baseData, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv, ← hA] at h2
    rw [div_eq_inv_mul] at h2
    exact mul_left_cancel₀ (inv_ne_zero hYc) h2
  have h2 : ∀ x, 0 < (ν x).im := fun x => by
    have h3 : 0 < (ν x / (Y : ℂ)).im := hy x
    rw [Complex.div_ofReal_im] at h3
    exact (div_pos_iff_of_pos_right hY).1 h3
  refine ⟨?_, h1, h2⟩
  by_contra hdet
  have h3 : A⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit A hdet
  have h4 := h2 0
  rw [h1, h3] at h4
  simp at h4

/-- The fields of a state at a positive root. -/
private theorem sd_root_nu {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (h : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν) (x : Site l) :
    (baseData H0 E γ Y p ν).ν x = (baseData H0 E γ Y p ν).G x x := by
  simp only [baseData, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv]
  rw [div_eq_inv_mul, ← h.2.1 x]

/-- What a successful continuation step gives. -/
private theorem sd_step_spec {H0 : Matrix (Site l) (Site l) ℂ} {E γ ρ : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ} (h : (baseStep H0 E γ ρ p ν₀).isSome) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ((baseStep H0 E γ ρ p ν₀).getD 0) ∧
      ∀ x, ‖(baseStep H0 E γ ρ p ν₀).getD 0 x - ν₀ x‖ ≤ ρ := by
  unfold baseStep at h ⊢
  split_ifs at h ⊢ with h'
  · exact h'.exists.choose_spec
  · simp at h

/-- A state after a successful continuation step: `y ≥ 1/4`, the field is the diagonal of `G`, and
the Ward identity holds. -/
private theorem sd_next {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ ρ Y : ℝ}
    (hY : 0 < Y) (hρ : ρ ≤ 1 / 4 * Y) {p p' : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hy : ∀ x, 1 / 2 ≤ (baseData H0 E γ Y p ν).y x) (hs : (baseStep H0 E γ ρ p' ν).isSome) :
    let d := baseData H0 E γ Y p' ((baseStep H0 E γ ρ p' ν).getD 0)
    (∀ x, 1 / 4 ≤ d.y x) ∧ (∀ x, d.ν x = d.G x x) ∧
      d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
        (d.G.map Complex.im).map Complex.ofReal := by
  obtain ⟨hr1, hr2⟩ := sd_step_spec hs
  generalize (baseStep H0 E γ ρ p' ν).getD 0 = ν' at hr1 hr2 ⊢
  refine ⟨fun x => ?_, sd_root_nu hr1, sd_ward hH hY hr1⟩
  have h1 : 1 / 2 ≤ (ν x / (Y : ℂ)).im := hy x
  change 1 / 4 ≤ (ν' x / (Y : ℂ)).im
  have h5 := (Complex.abs_im_le_norm (ν' x - ν x)).trans (hr2 x)
  rw [Complex.sub_im] at h5
  have h6 := (abs_le.1 h5).1
  rw [Complex.div_ofReal_im, le_div_iff₀ hY] at h1 ⊢
  linarith

/-- The step variance and the times of a step inside the grid. -/
private theorem sd_time {n : ℕ} (g : GridNodes n) (γ : ℝ) {κ : ℕ} (hκ : κ < n) :
    g.stepVarN γ κ = remVar γ (gridTime g κ) - remVar γ (gridTime g (κ + 1)) ∧
      gridTime g κ < gridTime g (κ + 1) := by
  have h1 : gridTime g κ = g.time (Fin.castSucc ⟨κ, hκ⟩) := by
    simp only [gridTime]
    congr 1
    ext
    simp
    omega
  have h2 : gridTime g (κ + 1) = g.time (Fin.succ ⟨κ, hκ⟩) := by
    simp only [gridTime]
    congr 1
    ext
    simp
    omega
  refine ⟨by rw [GridNodes.stepVarN, dite_eq_left hκ, GridNodes.stepVar, h1, h2], ?_⟩
  rw [h1, h2]
  exact g.strictMono Fin.castSucc_lt_succ

end State

/-! ### The states of one stage -/

section Process

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
  (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (j : ℕ)

omit [NeZero l] in
/-- The last join before a node of stage `j` is `j`. -/
private theorem sd_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

variable {k j} in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The states of a stage below its end. -/
private theorem sd_st_data (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) {i : ℕ}
    (hi : i < k (j + 1) - k j) :
    stageRootE E 𝔪 𝔟 ρ m g ℰ k ω (k j + i) = stageEst_run E 𝔪 𝔟 ρ m g ℰ k j ω i ∧
      stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j + i) = stageEst_st E 𝔪 𝔟 ρ m g ℰ k j ω i := by
  have h0 : ¬ k j + i < k 0 := by
    have := hk.monotone (Nat.zero_le j)
    omega
  have hJ : lastJoin k (k j + i) = j := sd_lastJoin hk (by omega) (by omega)
  have h1 : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω (k j + i) = stageEst_run E 𝔪 𝔟 ρ m g ℰ k j ω i := by
    simp only [stageRootE, h0, ↓reduceIte, hJ, Nat.add_sub_cancel_left, stageEst_run]
  refine ⟨h1, ?_⟩
  simp only [stageDataE, h0, ↓reduceIte, hJ, h1, stageEst_st]

variable {k j} in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The last state of a stage. -/
private theorem sd_st_pre (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) :
    stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (j + 1) =
      stageEst_st E 𝔪 𝔟 ρ m g ℰ k j ω (k (j + 1) - k j) := by
  have h : k j + (k (j + 1) - k j) = k (j + 1) := by
    have := hk (Nat.lt_add_one j)
    omega
  simp only [stagePreE, stagePreOfE, stageEst_st, h, stagePreRootE, stageEst_run]

variable {k j} in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The states of a stage of the process are the states `stageEst_st`. -/
private theorem sd_stageDs {κ : Type*} (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : i ≤ k (j + 1) - k j) :
    stageDs E 𝔪 𝔟 ρ m g c k ω j i = stageEst_st E 𝔪 𝔟 ρ m g (stageCorrE' c) k j ω i := by
  unfold stageDs
  split_ifs with h
  · exact (sd_st_data E 𝔪 𝔟 ρ m g (stageCorrE' c) hk ω h).2
  · obtain rfl : i = k (j + 1) - k j := by omega
    exact sd_st_pre E 𝔪 𝔟 ρ m g (stageCorrE' c) hk ω

variable {ℰ k}

/-- The base matrix of a stage is measurable for the past at its start. -/
private theorem sd_base_meas (hk : Monotone k) (hm : ∀ j, Measurable[gridPast (k j)] (ℰ j)) :
    Measurable[gridPast (k j)] fun ω => stageBaseE m.im ℰ ω (j + 1) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j)
  have he : ∀ j'' ∈ Finset.range (j + 1), Measurable (ℰ j'') := fun j'' hj'' =>
    (hm j'').mono (gridPast_mono (hk (by have := Finset.mem_range.1 hj''; omega))) le_rfl
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [stageBaseE, Matrix.add_apply, Matrix.smul_apply, map_apply, Matrix.sum_apply,
    smul_eq_mul]
  exact ((Complex.measurable_ofReal.comp (Finset.measurable_sum _ fun j'' hj'' =>
    (he j'' hj'').eval_matrix)).const_mul _).const_add _

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base matrix of a stage is real symmetric. -/
private theorem sd_base_sym (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : GridSpace (Site l) n Ωs) :
    RealSym (stageBaseE m.im ℰ ω (j + 1)) := by
  have him : ∀ x z, (stageBaseE m.im ℰ ω (j + 1) x z).im = 0 := fun x z => by
    simp [stageBaseE, hopping, apply_ite Complex.im]
  have hsum : (∑ j' ∈ Finset.range (j + 1), ℰ j' ω)ᵀ = ∑ j' ∈ Finset.range (j + 1), ℰ j' ω := by
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun j' _ => (hs j' ω).eq
  have hT : (stageBaseE m.im ℰ ω (j + 1))ᵀ = stageBaseE m.im ℰ ω (j + 1) := by
    simp only [stageBaseE, transpose_add, hopping_transpose_eq, transpose_smul, ← transpose_map,
      hsum]
  refine ⟨?_, him⟩
  ext x z
  rw [conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im.2 (him z x)]
  exact congrFun (congrFun hT x) z

/-- The states of a stage are measurable for the past at their nodes. -/
private theorem sd_st_meas (hk : StrictMono k) (hs : ∀ j ω, (ℰ j ω).IsSymm)
    (hm : ∀ j, Measurable[gridPast (k j)] (ℰ j)) {i : ℕ} (hi : i ≤ k (j + 1) - k j) :
    (i < k (j + 1) - k j → Measurable[gridPast (k j + i)]
      fun ω => (stageEst_run E 𝔪 𝔟 ρ m g ℰ k j ω i).isSome) ∧
    Measurable[gridPast (k j + i)] (fun ω => (stageEst_st E 𝔪 𝔟 ρ m g ℰ k j ω i).G) ∧
    Measurable[gridPast (k j + i)] (fun ω => (stageEst_st E 𝔪 𝔟 ρ m g ℰ k j ω i).ν) := by
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).Φ j ω i := fun j _ => hm j
  have hV : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).V j ω i := fun _ _ =>
    measurable_const
  by_cases h : i < k (j + 1) - k j
  · obtain ⟨h1, h2, h3⟩ := stageData_measurable E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk.monotone hΦ hV
      (k j + i)
    simp only [stageRoot_eq_E, stageData_eq_E, hE,
      (sd_st_data E 𝔪 𝔟 ρ m g ℰ hk _ h).1, (sd_st_data E 𝔪 𝔟 ρ m g ℰ hk _ h).2] at h1 h2 h3
    exact ⟨fun _ => h1, h2, h3⟩
  · obtain rfl : i = k (j + 1) - k j := by omega
    obtain ⟨-, h2, h3⟩ := stagePre_measurable E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk.monotone hΦ hV (j + 1)
    simp only [stagePre_eq_E, hE, sd_st_pre E 𝔪 𝔟 ρ m g ℰ hk] at h2 h3
    have e : k j + (k (j + 1) - k j) = k (j + 1) := by
      have := hk (Nat.lt_add_one j)
      omega
    rw [e]
    exact ⟨fun h' => absurd h' h, h2, h3⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The native diagonal after one step from the past. -/
private theorem sd_gridX_put (s₀ : ∀ k, Ωs k) {κ : ℕ} (hκ : κ < n) (γ : ℝ)
    (ω : GridSpace (Site l) n Ωs) (w : Site l → ℝ) :
    gridX g γ (κ + 1) (stageEst_put s₀ κ ω w) =
      gridX g γ κ ω + Real.sqrt (g.stepVarN γ κ) • w := by
  have h1 := gridX_succ_sub g γ κ hκ (stageEst_put s₀ κ ω w)
  have h2 : gridX g γ κ (stageEst_put s₀ κ ω w) = gridX g γ κ ω := by
    funext x
    unfold gridX
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · simp [stageEst_put, h]
    · rfl
  rw [h2, sub_eq_iff_eq_add'] at h1
  rw [h1]
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sd_put_draw s₀ hκ]

/-- The root at a node of a stage does not see the frozen draw. -/
private theorem sd_run_put (s₀ : ∀ k, Ωs k) (hk : StrictMono k) (hs : ∀ j ω, (ℰ j ω).IsSymm)
    (hm : ∀ j, Measurable[gridPast (k j)] (ℰ j)) (hY : m.im ≠ 0) {i : ℕ}
    (hi : i < k (j + 1) - k j) (ω : GridSpace (Site l) n Ωs) (w : Site l → ℝ) :
    stageEst_run E 𝔪 𝔟 ρ m g ℰ k j (stageEst_put s₀ (k j + i) ω w) i =
      stageEst_run E 𝔪 𝔟 ρ m g ℰ k j ω i := by
  obtain ⟨h1, -, h3⟩ := sd_st_meas E 𝔪 𝔟 ρ m g j hk hs hm hi.le
  have e1 := sd_agree s₀ (h1 hi) ω w
  have e3 := sd_agree s₀ h3 ω w
  have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  have e4 : (stageEst_run E 𝔪 𝔟 ρ m g ℰ k j (stageEst_put s₀ (k j + i) ω w) i).getD 0 =
      (stageEst_run E 𝔪 𝔟 ρ m g ℰ k j ω i).getD 0 := by
    funext x
    have h := congrFun e3 x
    simp only [stageEst_st, baseData] at h
    exact (div_left_inj₀ hYc).1 h
  revert e1 e4
  cases stageEst_run E 𝔪 𝔟 ρ m g ℰ k j (stageEst_put s₀ (k j + i) ω w) i <;>
    cases stageEst_run E 𝔪 𝔟 ρ m g ℰ k j ω i <;> simp

/-- The next state of a stage as a function of the past and the draw. -/
private theorem sd_st_put (s₀ : ∀ k, Ωs k) (hk : StrictMono k) (hs : ∀ j ω, (ℰ j ω).IsSymm)
    (hm : ∀ j, Measurable[gridPast (k j)] (ℰ j)) (hY : m.im ≠ 0) {i : ℕ}
    (hi : i < k (j + 1) - k j) (hn : k j + i < n) (ω : GridSpace (Site l) n Ωs) (w : Site l → ℝ) :
    stageEst_st E 𝔪 𝔟 ρ m g ℰ k j (stageEst_put s₀ (k j + i) ω w) (i + 1) =
      baseData (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) (k j + i) ω + Real.sqrt (g.stepVarN (1 / 𝔪) (k j + i)) • w,
          gridTime g (k j + i + 1))
        (((stageEst_run E 𝔪 𝔟 ρ m g ℰ k j ω i).bind
          (baseStep (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) ρ
            (gridX g (1 / 𝔪) (k j + i) ω + Real.sqrt (g.stepVarN (1 / 𝔪) (k j + i)) • w,
              gridTime g (k j + i + 1)))).getD 0) := by
  have hB : stageBaseE m.im ℰ (stageEst_put s₀ (k j + i) ω w) (j + 1) =
      stageBaseE m.im ℰ ω (j + 1) :=
    sd_agree s₀ ((sd_base_meas m j hk.monotone hm).mono (gridPast_mono (by omega)) le_rfl) ω w
  have hR := sd_run_put E 𝔪 𝔟 ρ m g j s₀ hk hs hm hY hi ω w
  have hX := sd_gridX_put g s₀ hn (1 / 𝔪) ω w
  have hsucc : ∀ ω' : GridSpace (Site l) n Ωs, stageEst_run E 𝔪 𝔟 ρ m g ℰ k j ω' (i + 1) =
      (stageEst_run E 𝔪 𝔟 ρ m g ℰ k j ω' i).bind (baseStep (stageBaseE m.im ℰ ω' (j + 1)) E
        (1 / 𝔪) ρ (gridX g (1 / 𝔪) (k j + i + 1) ω', gridTime g (k j + i + 1))) := fun _ => rfl
  rw [stageEst_st, hsucc, hR, hB, ← add_assoc, hX]

/-- The state at a node depends on the draw of the step before it only. -/
private theorem sd_st_inv (s₀ : ∀ k, Ωs k) (hk : StrictMono k) (hs : ∀ j ω, (ℰ j ω).IsSymm)
    (hm : ∀ j, Measurable[gridPast (k j)] (ℰ j)) (hY : m.im ≠ 0) {i : ℕ}
    (hi : i < k (j + 1) - k j) (hn : k j + i < n) (ω : GridSpace (Site l) n Ωs) :
    stageEst_st E 𝔪 𝔟 ρ m g ℰ k j (stageEst_put s₀ (k j + i) ω (drawAt ω (k j + i))) (i + 1) =
      stageEst_st E 𝔪 𝔟 ρ m g ℰ k j ω (i + 1) := by
  rw [sd_st_put E 𝔪 𝔟 ρ m g j s₀ hk hs hm hY hi hn]
  have hX : gridX g (1 / 𝔪) (k j + i + 1) ω = gridX g (1 / 𝔪) (k j + i) ω +
      Real.sqrt (g.stepVarN (1 / 𝔪) (k j + i)) • drawAt ω (k j + i) := by
    have h1 := gridX_succ_sub g (1 / 𝔪) (k j + i) hn ω
    rw [sub_eq_iff_eq_add'] at h1
    rw [h1]
    rfl
  rw [← hX]
  rfl

end Process

/-! ### From a net to the sphere -/

section Net

/-- A homogeneous continuous function whose bound `s` improves to `A + θs` on the unit ball is at
most `A/(1 − θ)` there. -/
private theorem sd_sup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V → ℝ) (hf : Continuous f) (k : ℕ) (hk : k ≠ 0)
    (hom : ∀ (t : ℝ) x, f (t • x) = t ^ k * f x) (A θ : ℝ) (hθ : θ < 1)
    (h : ∀ s, 0 ≤ s → (∀ x, |f x| ≤ s * ‖x‖ ^ k) → ∀ x, ‖x‖ ≤ 1 → |f x| ≤ A + θ * s) (x : V) :
    |f x| ≤ A / (1 - θ) * ‖x‖ ^ k := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall (0 : V) 1).exists_isMaxOn
    ⟨0, by simp⟩ hf.abs.continuousOn
  rw [mem_closedBall_zero_iff] at hx₀
  have hM : ∀ x, |f x| ≤ |f x₀| * ‖x‖ ^ k := by
    intro x
    by_cases hx : x = 0
    · have h0 : f x = 0 := by
        have := hom 0 x
        rw [zero_smul, zero_pow hk, zero_mul] at this
        rw [hx, this]
      rw [h0, abs_zero]
      positivity
    · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      have h1 : |f (‖x‖⁻¹ • x)| ≤ |f x₀| := hmax (by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
      have h2 : f x = ‖x‖ ^ k * f (‖x‖⁻¹ • x) := by
        rw [← hom, smul_smul, mul_inv_cancel₀ hn, one_smul]
      rw [h2, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h1 := h _ (abs_nonneg _) hM x₀ hx₀
  have h2 : |f x₀| ≤ A / (1 - θ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact (hM x).trans (mul_le_mul_of_nonneg_right h2 (by positivity))

/-- A net of the unit ball of `ℝ^m` of mesh `δ` inside the ball, with at most `(6/δ)^m` points. -/
private theorem sd_net (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin m)), (N.card : ℝ) ≤ (6 / δ) ^ m ∧ (∀ y ∈ N, ‖y‖ ≤ 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ δ := by
  classical
  obtain ⟨N, h1, h2⟩ := TwoGauss.exists_ball_net (E := EuclideanSpace ℝ (Fin m)) 1 (δ / 2)
    (by positivity) (by linarith)
  rw [finrank_euclideanSpace_fin] at h1
  obtain ⟨φ, hφ⟩ : ∃ φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m), ∀ y, ‖φ y‖ ≤ 1 ∧
      ((∃ x, ‖x‖ ≤ 1 ∧ ‖x - y‖ ≤ δ / 2) → ‖φ y - y‖ ≤ δ / 2) := by
    refine ⟨fun y => if h : ∃ x, ‖x‖ ≤ 1 ∧ ‖x - y‖ ≤ δ / 2 then h.choose else 0, fun y => ?_⟩
    by_cases h : ∃ x, ‖x‖ ≤ 1 ∧ ‖x - y‖ ≤ δ / 2
    · simp only [h, dite_true]
      exact ⟨h.choose_spec.1, fun _ => h.choose_spec.2⟩
    · simp only [h, dite_false, norm_zero]
      exact ⟨zero_le_one, fun h' => h'.elim⟩
  refine ⟨N.image φ, ?_, fun y hy => ?_, fun x hx => ?_⟩
  · refine le_trans (by exact_mod_cast Finset.card_image_le) (h1.trans_eq ?_)
    congr 1
    field_simp
    norm_num
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
    exact (hφ z).1
  · obtain ⟨y, hy, hxy⟩ := h2 x hx
    refine ⟨φ y, Finset.mem_image_of_mem _ hy, ?_⟩
    have h3 := (hφ y).2 ⟨x, hx, hxy⟩
    have h4 := norm_sub_le (x - y) (φ y - y)
    rw [sub_sub_sub_cancel_right] at h4
    linarith

/-- `(p + q)⁴ ≤ (1 + δ)³p⁴ + (1 + 1/δ)³q⁴`. -/
private theorem sd_four {p q δ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hδ : 0 < δ) :
    (p + q) ^ 4 ≤ (1 + δ) ^ 3 * p ^ 4 + (1 + 1 / δ) ^ 3 * q ^ 4 := by
  have hc : ConvexOn ℝ (Set.Ici 0) fun x : ℝ => x ^ 4 := convexOn_pow 4
  have h := hc.2 (Set.mem_Ici.2 (show 0 ≤ (1 + δ) * p by positivity))
    (Set.mem_Ici.2 (show 0 ≤ (1 + 1 / δ) * q by positivity))
    (show (0 : ℝ) ≤ 1 / (1 + δ) by positivity) (show (0 : ℝ) ≤ δ / (1 + δ) by positivity)
    (by field_simp)
  simp only [smul_eq_mul] at h
  have e : 1 / (1 + δ) * ((1 + δ) * p) + δ / (1 + δ) * ((1 + 1 / δ) * q) = p + q := by
    field_simp
    ring
  rw [e] at h
  refine h.trans_eq ?_
  field_simp
  ring

variable {m : ℕ}

/-- A quadratic form on `ℝ^m` with `|q| ≤ a` on a net of mesh `δ ≤ 1/20` in the unit ball has
`|q(x)| ≤ 1.5a|x|²`. -/
private theorem sd_quad {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 20)
    (N : Finset (EuclideanSpace ℝ (Fin m))) (hN1 : ∀ y ∈ N, ‖y‖ ≤ 1)
    (hN : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ δ)
    (q : EuclideanSpace ℝ (Fin m) → ℝ) (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hq : Continuous q)
    (hqb : ∀ (s t : ℝ) x y, q (s • x + t • y) = s ^ 2 * q x + 2 * s * t * b x y + t ^ 2 * q y)
    (a : ℝ) (ha : 0 ≤ a) (h : ∀ e ∈ N, |q e| ≤ a) (x : EuclideanSpace ℝ (Fin m)) :
    |q x| ≤ 1.5 * a * ‖x‖ ^ 2 := by
  have hom : ∀ (t : ℝ) x, q (t • x) = t ^ 2 * q x := fun t x => by
    have := hqb t 0 x x
    rw [zero_smul, add_zero] at this
    rw [this]
    ring
  obtain ⟨u, hu⟩ : ∃ u, u = Real.sqrt δ := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.sqrt_pos.2 hδ
  have hu2 : u ^ 2 = δ := by rw [hu]; exact Real.sq_sqrt hδ.le
  refine (sd_sup q hq 2 two_ne_zero hom a (3 * δ) (by linarith) (fun s hs hsq x hx => ?_)
    x).trans ?_
  · obtain ⟨e, heN, he⟩ := hN x hx
    obtain ⟨y, hy⟩ : ∃ y, y = x - e := ⟨_, rfl⟩
    rw [← hy] at he
    have hxe : x = (1 : ℝ) • e + (1 : ℝ) • y := by rw [hy]; simp
    have h1 := hqb 1 1 e y
    rw [← hxe] at h1
    have h2 := hqb u u⁻¹ e y
    have h3 := hqb u (-u⁻¹) e y
    have h4 := hsq (u • e + u⁻¹ • y)
    have h5 := hsq (u • e + (-u⁻¹) • y)
    have h6 : ‖u • e + u⁻¹ • y‖ ^ 2 + ‖u • e + (-u⁻¹) • y‖ ^ 2 =
        2 * (δ * ‖e‖ ^ 2 + δ⁻¹ * ‖y‖ ^ 2) := by
      have := parallelogram_law_with_norm ℝ (u • e) (u⁻¹ • y)
      rw [neg_smul, ← sub_eq_add_neg]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hu0.le, Real.norm_of_nonneg
        (inv_nonneg.2 hu0.le)] at this
      have e1 : (u⁻¹ * ‖y‖) ^ 2 = δ⁻¹ * ‖y‖ ^ 2 := by rw [← hu2]; field_simp
      have e2 : (u * ‖e‖) ^ 2 = δ * ‖e‖ ^ 2 := by rw [← hu2]; ring
      rwa [e1, e2] at this
    have huu : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
    have hyq := hsq y
    have heq := h e heN
    have he2 : ‖e‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hN1 e heN)
    have hy2 : ‖y‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) he 2
    have hy3 : δ⁻¹ * ‖y‖ ^ 2 ≤ δ := by
      rw [inv_mul_le_iff₀ hδ]
      linarith
    have hy4 : δ ^ 2 ≤ δ := by nlinarith
    have k1 : s * (‖u • e + u⁻¹ • y‖ ^ 2 + ‖u • e + (-u⁻¹) • y‖ ^ 2) ≤ s * (4 * δ) := by
      rw [h6]
      refine mul_le_mul_of_nonneg_left ?_ hs
      nlinarith
    have k2 : s * ‖y‖ ^ 2 ≤ s * δ := mul_le_mul_of_nonneg_left (hy2.trans hy4) hs
    have k3 : 2 * u * u⁻¹ * b e y = 2 * b e y := by rw [mul_assoc 2, huu, mul_one]
    have k4 : 2 * u * -u⁻¹ * b e y = -(2 * b e y) := by
      rw [mul_neg, mul_assoc 2, huu, mul_one, neg_mul]
    rw [h2, k3] at h4
    rw [h3, k4, neg_sq] at h5
    rw [abs_le] at h4 h5 hyq heq ⊢
    norm_num at h1
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, hyq.1, hyq.2, heq.1, heq.2]
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- A quartic form on `ℝ^m` with `F ≤ a` on a net of mesh `δ ≤ 1/20` in the unit ball and the
convexity inequality has `F(x) ≤ (1 + 8δ)a|x|⁴`. -/
private theorem sd_quart {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 20)
    (N : Finset (EuclideanSpace ℝ (Fin m)))
    (hN : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ δ)
    (F : EuclideanSpace ℝ (Fin m) → ℝ) (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x)
    (hom : ∀ (t : ℝ) x, F (t • x) = t ^ 4 * F x)
    (hadd : ∀ x y, F (x + y) ≤ (1 + δ) ^ 3 * F x + (1 + 1 / δ) ^ 3 * F y)
    (a : ℝ) (ha : 0 ≤ a) (h : ∀ e ∈ N, F e ≤ a) (x : EuclideanSpace ℝ (Fin m)) :
    F x ≤ (1 + 8 * δ) * a * ‖x‖ ^ 4 := by
  have hd2 : δ ^ 2 ≤ δ / 20 := by nlinarith
  have hd3 : δ ^ 3 ≤ δ / 400 := by nlinarith
  have hcub : (1 + δ) ^ 3 ≤ 1 + 3.2 * δ := by nlinarith
  have hθ : δ * (1 + δ) ^ 3 ≤ 1.16 * δ := by nlinarith
  have hth : δ * (1 + δ) ^ 3 < 1 := by linarith
  refine (le_abs_self _).trans ((sd_sup F hF 4 (by norm_num) hom
    ((1 + δ) ^ 3 * a) (δ * (1 + δ) ^ 3) hth (fun s hs hsF x hx => ?_) x).trans ?_)
  · obtain ⟨e, heN, he⟩ := hN x hx
    have h1 := hadd e (x - e)
    rw [add_sub_cancel] at h1
    have h2 := (le_abs_self _).trans (hsF (x - e))
    have h3 := mul_le_mul_of_nonneg_left (h e heN) (show 0 ≤ (1 + δ) ^ 3 by positivity)
    have hy4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 4) hs
    have h5 := mul_le_mul_of_nonneg_left (h2.trans hy4) (show 0 ≤ (1 + 1 / δ) ^ 3 by positivity)
    have h6 : (1 + 1 / δ) ^ 3 * (s * δ ^ 4) = δ * (1 + δ) ^ 3 * s := by
      field_simp
      ring
    rw [abs_of_nonneg (hF0 x)]
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by linarith)]
    have h1 : (1 + δ) ^ 3 ≤ (1 + 8 * δ) * (1 - δ * (1 + δ) ^ 3) := by
      have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_left hθ 1) (show 0 ≤ 1 + 8 * δ by positivity)
      nlinarith
    calc (1 + δ) ^ 3 * a ≤ (1 + 8 * δ) * (1 - δ * (1 + δ) ^ 3) * a :=
          mul_le_mul_of_nonneg_right h1 ha
      _ = _ := by ring

end Net

/-! ### The stopped compensated sums -/

section Maximal

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The compensated sums of the increments `ψ i` from node `k₀`; a term counts only where the
conditional second moment of `ψ i` is at most `c i`. -/
def stageDir_M (s₀ : ∀ k, Ωs k) (k₀ : ℕ) (ψ : ℕ → GridSpace ι n Ωs → ℝ) (c : ℕ → ℝ)
    (ω : GridSpace ι n Ωs) (i : ℕ) : ℝ :=
  ∑ i' ∈ Finset.range i,
    {ω | ∫ w, ψ i' (stageEst_put s₀ (k₀ + i') ω w) ^ 2 ∂stdGauss ι ≤ c i'}.indicator
      (fun ω => ψ i' ω - ∫ w, ψ i' (stageEst_put s₀ (k₀ + i') ω w) ∂stdGauss ι) ω

/-- The maximal bound of the compensated sums given an event of the past at the first node: the
two factors of (26.7) [low:B:7] for one direction. -/
private theorem sd_max (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (s₀ : ∀ k, Ωs k) {k₀ r : ℕ} (hn : k₀ + r ≤ n) (ψ : ℕ → GridSpace ι n Ωs → ℝ) (c : ℕ → ℝ)
    {B : ℝ} (hψ : ∀ i < r, Measurable[gridPast (k₀ + (i + 1))] (ψ i))
    (hinv : ∀ i < r, ∀ ω, ψ i (stageEst_put s₀ (k₀ + i) ω (drawAt ω (k₀ + i))) = ψ i ω)
    (hb : ∀ i < r, ∀ ω, |ψ i ω| ≤ B) (hB : 0 ≤ B) (hc : ∀ i, 0 ≤ c i)
    {E : Set (GridSpace ι n Ωs)} (hE : MeasurableSet[gridPast k₀] E) {x : ℝ} (hx : 0 ≤ x) :
    gridMeasure P (E ∩ {ω | ∃ i ≤ r, x ≤ |stageDir_M s₀ k₀ ψ c ω i|}) ≤
      ENNReal.ofReal (2 * Real.exp (-x ^ 2 /
        (2 * ((∑ i ∈ Finset.range r, c i) + 4 * B * x)))) * gridMeasure P E := by
  have hprob := sd_grid_prob (ι := ι) P
  have hgp := sd_gauss_prob (ι := ι)
  set μ := gridMeasure (ι := ι) P with hμ
  set ℱ : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace ι n Ωs)) :=
    { seq := fun i => gridPast (k₀ + i)
      mono' := fun i j h => gridPast_mono (by omega)
      le' := fun i => gridPast_le _ } with hℱ
  set D : ℕ → Set (GridSpace ι n Ωs) := fun i =>
    {ω | ∫ w, ψ i (stageEst_put s₀ (k₀ + i) ω w) ^ 2 ∂stdGauss ι ≤ c i} with hD
  set m : ℕ → GridSpace ι n Ωs → ℝ := fun i ω =>
    ∫ w, ψ i (stageEst_put s₀ (k₀ + i) ω w) ∂stdGauss ι with hm
  set ξ : ℕ → GridSpace ι n Ωs → ℝ := fun i => if i < r then (D i).indicator (ψ i) else 0 with hξ
  have hψ0 : ∀ i < r, Measurable (ψ i) := fun i hi => (hψ i hi).mono (gridPast_le _) le_rfl
  have hDm : ∀ i < r, MeasurableSet[gridPast (k₀ + i)] (D i) := fun i hi => by
    have h1 := sd_freeze_meas s₀ (k₀ + i) ((hψ0 i hi).pow_const 2)
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + i)
    exact measurableSet_le h1 measurable_const
  have hDput : ∀ i ω w, stageEst_put s₀ (k₀ + i) ω w ∈ D i ↔ ω ∈ D i := fun i ω w => by
    simp only [hD, Set.mem_ofPred_eq, sd_put_put]
  have hξr : ∀ i < r, ξ i = (D i).indicator (ψ i) := fun i hi => by simp only [hξ, hi, ite_true]
  have hξn : ∀ i, ¬ i < r → ξ i = 0 := fun i hi => by simp only [hξ, hi, ite_false]
  have hξm : ∀ i, Measurable[ℱ (i + 1)] (ξ i) := fun i => by
    by_cases hi : i < r
    · rw [hξr i hi]
      exact Measurable.indicator (hψ i hi) (gridPast_mono (by omega) _ (hDm i hi))
    · rw [hξn i hi]
      exact measurable_const
  have hξb : ∀ i ω, |ξ i ω| ≤ B := fun i ω => by
    by_cases hi : i < r
    · rw [hξr i hi]
      by_cases h : ω ∈ D i
      · rw [Set.indicator_of_mem h]
        exact hb i hi ω
      · rw [Set.indicator_of_notMem h, abs_zero]
        exact hB
    · rw [hξn i hi, Pi.zero_apply, abs_zero]
      exact hB
  have hξ0 : ∀ i, Measurable (ξ i) := fun i => (hξm i).mono (ℱ.le _) le_rfl
  have hξinv : ∀ i < r, ∀ ω, ξ i (stageEst_put s₀ (k₀ + i) ω (drawAt ω (k₀ + i))) = ξ i ω := by
    intro i hi ω
    rw [hξr i hi]
    by_cases h : ω ∈ D i
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hDput i ω _).2 h), hinv i hi]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hDput i ω _).1 h)]
  have hξp : ∀ i < r, ∀ ω w, ξ i (stageEst_put s₀ (k₀ + i) ω w) =
      (D i).indicator (fun _ => ψ i (stageEst_put s₀ (k₀ + i) ω w)) ω := by
    intro i hi ω w
    rw [hξr i hi]
    by_cases h : ω ∈ D i
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hDput i ω _).2 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hDput i ω _).1 h)]
  have hE1 : ∀ i, μ[ξ i | ℱ i] =ᵐ[μ] fun ω => if i < r then (D i).indicator (m i) ω else 0 := by
    intro i
    by_cases hi : i < r
    · have h := sd_freeze P s₀ (show k₀ + i < n by omega) (hξ0 i) (hξinv i hi)
        (Integrable.of_bound (hξ0 i).aestronglyMeasurable B
          (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hξb i ω))
      refine h.trans (ae_of_all _ fun ω => ?_)
      simp only [hi, ite_true, hξp i hi]
      by_cases h : ω ∈ D i
      · simp only [Set.indicator_of_mem h, hm]
      · simp only [Set.indicator_of_notMem h, integral_zero]
    · simp only [hi, ite_false, hξn i hi]
      rw [condExp_zero]
      rfl
  have hE2 : ∀ i, μ[fun ω => ξ i ω ^ 2 | ℱ i] ≤ᵐ[μ] fun _ => c i := by
    intro i
    by_cases hi : i < r
    · have h := sd_freeze P s₀ (show k₀ + i < n by omega) ((hξ0 i).pow_const 2)
        (fun ω => by rw [hξinv i hi])
        (Integrable.of_bound ((hξ0 i).pow_const 2).aestronglyMeasurable (B ^ 2)
          (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hξb i ω) 2))
      filter_upwards [h] with ω h1
      refine h1.trans_le ?_
      simp only [hξp i hi]
      by_cases h : ω ∈ D i
      · simp only [Set.indicator_of_mem h]
        exact h
      · simp only [Set.indicator_of_notMem h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, integral_zero]
        exact hc i
    · simp only [hξn i hi, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rw [condExp_const (ℱ.le i)]
      exact ae_of_all _ fun _ => hc i
  refine le_trans (measure_mono_ae ?_)
    (sd_freedman (μ := μ) ℱ ξ c B r hξm hξb hc hE2 E hE x hx)
  filter_upwards [ae_all_iff.2 hE1] with ω hω h
  obtain ⟨h1, i, hi, h2⟩ := h
  refine ⟨h1, i, hi, h2.trans_eq ?_⟩
  congr 1
  refine Finset.sum_congr rfl fun i' hi' => ?_
  have hi'' : i' < r := (Finset.mem_range.1 hi').trans_le hi
  rw [hω i', hξr i' hi'']
  simp only [hi'', ite_true]
  by_cases h : ω ∈ D i'
  · rw [Set.indicator_of_mem h (ψ i'), Set.indicator_of_mem h (m i')]
    exact Set.indicator_of_mem h (fun ω => ψ i' ω - m i' ω)
  · rw [Set.indicator_of_notMem h (ψ i'), Set.indicator_of_notMem h (m i'), sub_zero]
    exact Set.indicator_of_notMem h (fun ω => ψ i' ω - m i' ω)

end Maximal

/-! ### The forms `A_v` and `F_v` -/

section Forms

/-- The entries of `G` at a positive root with `y ≥ 1/4` are at most `4/β`. -/
private theorem sd_G_le {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 1 / 4 ≤ d.y x)
    (hν : ∀ x, d.ν x = d.G x x)
    (hW : d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
      (d.G.map Complex.im).map Complex.ofReal) (a b : Site l) : ‖d.G a b‖ ≤ 4 / d.β := by
  have hcol : ∀ b, ∑ x, d.β * d.y x * ‖d.G x b‖ ^ 2 = d.y b := by
    intro b
    have h := congrFun (congrFun hW b) b
    rw [Matrix.mul_apply] at h
    simp only [mul_diagonal, conjTranspose_apply, map_apply] at h
    apply Complex.ofReal_injective
    have e : d.y b = (d.G b b).im := by rw [← hν]; rfl
    rw [e, ← h]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    have e2 := Complex.conj_mul' (d.G x b)
    rw [Complex.star_def]
    linear_combination -((d.β : ℂ) * (d.y x : ℂ)) * e2
  have h1 : ∀ a b, d.β * d.y a * ‖d.G a b‖ ^ 2 ≤ d.y b := by
    intro a b
    rw [← hcol b]
    exact Finset.single_le_sum (f := fun x => d.β * d.y x * ‖d.G x b‖ ^ 2) (fun x _ =>
      mul_nonneg (mul_nonneg hβ.le (by linarith [hy x])) (sq_nonneg _)) (Finset.mem_univ a)
  have h2 : ∀ b, d.y b ≤ 4 / d.β := by
    intro b
    have hyb : 0 < d.y b := by linarith [hy b]
    have h3 : d.y b ≤ ‖d.G b b‖ := by
      rw [← hν]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have h5 : d.y b ^ 2 ≤ ‖d.G b b‖ ^ 2 := pow_le_pow_left₀ hyb.le h3 2
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hβ.le hyb.le)
    have h7 : d.y b * (d.β * d.y b ^ 2) ≤ d.y b * 1 := by linarith [h1 b b]
    have h8 : d.β * d.y b ^ 2 ≤ 1 := le_of_mul_le_mul_left h7 hyb
    rw [le_div_iff₀ hβ]
    have h9 := mul_le_mul_of_nonneg_left (hy b) (mul_nonneg hβ.le hyb.le)
    linarith
  have h4 : ‖d.G a b‖ ^ 2 ≤ (4 / d.β) ^ 2 := by
    have h5 := mul_le_mul_of_nonneg_left (hy a) (mul_nonneg hβ.le (sq_nonneg ‖d.G a b‖))
    have h6 := (h1 a b).trans (h2 b)
    have h7 : (4 / d.β) ^ 2 = 4 / d.β * (4 / d.β) := sq _
    rw [h7, mul_comm (4 / d.β) (4 / d.β), ← mul_div_assoc, le_div_iff₀ hβ]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4

/-- `A_v = vᵀSᵀ(Im G)Sv` at a state with the Ward identity. -/
private theorem sd_Rq_gram {d : RespData l} (hβ : ∀ x, 0 ≤ d.β * d.y x)
    (hW : d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
      (d.G.map Complex.im).map Complex.ofReal) (S : Matrix (Site l) (Fin kk) ℝ)
    (v : Fin kk → ℝ) : Rq d (colVec S v) = v ⬝ᵥ (srcGram d S *ᵥ v) := by
  have hS : colVec S v = S.map Complex.ofReal *ᵥ fun j => (v j : ℂ) := by
    funext x
    simp [colVec, mulVec, dotProduct]
  have h := sd_gram hβ hW S
  have h1 : star (srcU d S *ᵥ fun j => (v j : ℂ)) ⬝ᵥ (srcU d S *ᵥ fun j => (v j : ℂ)) =
      ((v ⬝ᵥ (srcGram d S *ᵥ v) : ℝ) : ℂ) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h]
    simp only [dotProduct, mulVec, Pi.star_apply, map_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_sum, Complex.ofReal_mul]
  apply Complex.ofReal_injective
  rw [← h1, hS, Rq, mulVec_mulVec]
  simp only [l2sq, dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun a _ => (Complex.conj_mul' _).symm

/-- For a source with Gram `P` one has `A_v = |Pv|²`. -/
private theorem sd_start {d : RespData l} (hβ : ∀ x, 0 ≤ d.β * d.y x)
    (hW : d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
      (d.G.map Complex.im).map Complex.ofReal) {q : Src l kk} (hP : IsOrthProj q.2)
    (hq : srcGram d q.1 = q.2) (v : Fin kk → ℝ) :
    Rq d (colVec q.1 v) = ∑ j, (q.2 *ᵥ v) j ^ 2 := by
  have h2 : (q.2 *ᵥ v) ⬝ᵥ (q.2 *ᵥ v) = v ⬝ᵥ (q.2 *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP.1.eq, mulVec_mulVec, hP.2, dotProduct_comm]
  rw [sd_Rq_gram hβ hW, hq, ← h2]
  simp only [dotProduct, sq]

omit [NeZero l] in
/-- `|Pv| ≤ |v|`. -/
private theorem sd_contract {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P)
    (v : Fin kk → ℝ) : ∑ j, (P *ᵥ v) j ^ 2 ≤ ∑ j, v j ^ 2 := by
  have h1 : ∑ j, (P *ᵥ v) j ^ 2 = v ⬝ᵥ (P *ᵥ v) := by
    have h : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hP.1.eq, mulVec_mulVec, hP.2, dotProduct_comm]
    simpa only [dotProduct, sq] using h
  have h2 : 0 ≤ ∑ j, (v j - (P *ᵥ v) j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h3 : ∑ j, (v j - (P *ᵥ v) j) ^ 2 =
      (∑ j, v j ^ 2) - 2 * (v ⬝ᵥ (P *ᵥ v)) + ∑ j, (P *ᵥ v) j ^ 2 := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- `F ≥ 0`. -/
private theorem sd_Fq_nonneg {d : RespData l} (hd : ∀ a, 0 ≤ d.mass a) (u : Site l → ℂ) :
    0 ≤ Fq d u :=
  Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hd a)

/-- `A_v` and `F_v` in terms of `u = Gξ`: `A_v = Σβy|u|²` and `F_v = KβΣ|u|⁴`. -/
private theorem sd_forms {d : RespData l} (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (ξ : Site l → ℂ) :
    Rq d ξ = ∑ x, d.β * d.y x * ‖(d.G *ᵥ ξ) x‖ ^ 2 ∧
      Fq d ξ = ∑ x, d.β * d.m * ‖(d.G *ᵥ ξ) x‖ ^ 4 := by
  have h : ∀ x, ‖((Rmat d * d.G) *ᵥ ξ) x‖ = Real.sqrt (d.β * d.y x) * ‖(d.G *ᵥ ξ) x‖ := by
    intro x
    rw [← mulVec_mulVec, Rmat, mulVec_diagonal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hs : ∀ x, Real.sqrt (d.β * d.y x) ^ 2 = d.β * d.y x := fun x =>
    Real.sq_sqrt (mul_pos hβ (hy x)).le
  constructor
  · unfold Rq l2sq
    exact Finset.sum_congr rfl fun x _ => by rw [h, mul_pow, hs]
  · unfold Fq fourthC
    refine Finset.sum_congr rfl fun x _ => ?_
    have h4 : Real.sqrt (d.β * d.y x) ^ 4 = (d.β * d.y x) ^ 2 :=
      (pow_mul _ 2 2).trans (by rw [hs x])
    have := (hy x).ne'
    have := hβ.ne'
    have := hm.ne'
    rw [h, mul_pow, h4, RespData.mass, RespData.h]
    field_simp

omit [NeZero l] in
/-- The difference of two weighted powers. -/
private theorem sd_pow_diff {a a' u u' U δ α A : ℝ} {p : ℕ} (hu : 0 ≤ u) (hu' : 0 ≤ u')
    (hU : u ≤ U) (hU' : u' ≤ U) (hδ : |u' - u| ≤ δ) (hα : |a' - a| ≤ α) (hA : |a'| ≤ A) :
    |a' * u' ^ p - a * u ^ p| ≤ A * (p * U ^ (p - 1) * δ) + α * U ^ p := by
  have hU0 : 0 ≤ U := hu.trans hU
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  have h1 : |u' ^ p - u ^ p| ≤ p * U ^ (p - 1) * δ := by
    have h := abs_pow_sub_pow_le u' u p
    refine h.trans ?_
    have h2 : max |u'| |u| ≤ U := by
      rw [abs_of_nonneg hu, abs_of_nonneg hu']
      exact max_le hU' hU
    have h3 : 0 ≤ max |u'| |u| := (abs_nonneg _).trans (le_max_left _ _)
    calc |u' - u| * p * max |u'| |u| ^ (p - 1) ≤ δ * p * U ^ (p - 1) := by gcongr
      _ = p * U ^ (p - 1) * δ := by ring
  have e : a' * u' ^ p - a * u ^ p = a' * (u' ^ p - u ^ p) + (a' - a) * u ^ p := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu p)]
  have h3 : 0 ≤ A := (abs_nonneg _).trans hA
  have h4 : 0 ≤ α := (abs_nonneg _).trans hα
  gcongr

/-- A step of size `V^{−19}` changes `A_v` and `F_v` by at most `V^{−1}`: `V` bounds the number of
sites and every quantity of the two states. -/
private theorem sd_incr {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ Y V : ℝ}
    (hV : 5 ≤ V) (hcard : ((Fintype.card (Site l) : ℕ) : ℝ) = V) (hγ : 0 < γ) (hY : 0 < Y)
    (hYV : 3 * Y ≤ V) (hYV2 : Y ^ 2 ≤ V) (hYi : 1 / Y ≤ V) (hγi : 1 / γ ≤ V)
    {p p' : (Site l → ℝ) × ℝ} {ν ν' : Site l → ℂ}
    (hb : 0 < remVar γ p.2 ∧ remVar γ p.2 ≤ γ) (hb' : 0 < remVar γ p'.2 ∧ remVar γ p'.2 ≤ γ)
    (hγ1 : γ ≤ 1) (hbV : 4 / (Y ^ 2 * remVar γ p.2) ≤ V) (hbV' : 4 / (Y ^ 2 * remVar γ p'.2) ≤ V)
    (hr : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν)
    (hr' : IsPositiveRoot (respHam' H0 p'.1) E (remVar γ p'.2) ν')
    (hy : ∀ x, 1 / 4 ≤ (baseData H0 E γ Y p ν).y x) (hy2 : ∀ x, (baseData H0 E γ Y p ν).y x ≤ 2)
    (hy' : ∀ x, 1 / 4 ≤ (baseData H0 E γ Y p' ν').y x)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : V ^ 19 * ε ≤ 1) (hZ : ∀ x, |p'.1 x - p.1 x| ≤ ε)
    (hbb : V ^ 2 * |remVar γ p'.2 - remVar γ p.2| ≤ ε) (hνν : ∀ x, ‖ν' x - ν x‖ ≤ ε)
    {ξ : Site l → ℂ} (hξ : ∀ x, ‖ξ x‖ ≤ V) :
    |Rq (baseData H0 E γ Y p' ν') ξ - Rq (baseData H0 E γ Y p ν) ξ| ≤ 1 / V ∧
      |Fq (baseData H0 E γ Y p' ν') ξ - Fq (baseData H0 E γ Y p ν) ξ| ≤ 1 / V := by
  obtain ⟨b, hbdef⟩ : ∃ b, b = remVar γ p.2 := ⟨_, rfl⟩
  obtain ⟨b', hbdef'⟩ : ∃ b', b' = remVar γ p'.2 := ⟨_, rfl⟩
  have hW := sd_ward hH hY hr
  have hW' := sd_ward hH hY hr'
  have hνG := sd_root_nu (Y := Y) hr
  have hνG' := sd_root_nu (Y := Y) hr'
  have hdβ : (baseData H0 E γ Y p ν).β = Y ^ 2 * b := by rw [hbdef]; rfl
  have hdβ' : (baseData H0 E γ Y p' ν').β = Y ^ 2 * b' := by rw [hbdef']; rfl
  have hdm : (baseData H0 E γ Y p ν).m = 1 / (γ * Y) := rfl
  have hdm' : (baseData H0 E γ Y p' ν').m = 1 / (γ * Y) := rfl
  have hdG : (baseData H0 E γ Y p ν).G =
      ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p.1) E b ν)⁻¹ := by rw [hbdef]; rfl
  have hdG' : (baseData H0 E γ Y p' ν').G =
      ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p'.1) E b' ν')⁻¹ := by rw [hbdef']; rfl
  have hyy : ∀ x, |(baseData H0 E γ Y p' ν').y x - (baseData H0 E γ Y p ν).y x| ≤ V * ε := by
    intro x
    change |(ν' x / (Y : ℂ)).im - (ν x / (Y : ℂ)).im| ≤ V * ε
    rw [Complex.div_ofReal_im, Complex.div_ofReal_im, ← sub_div, abs_div, abs_of_pos hY,
      ← Complex.sub_im, div_eq_mul_inv, mul_comm]
    refine mul_le_mul ?_ ((Complex.abs_im_le_norm _).trans (hνν x)) (abs_nonneg _) (by linarith)
    rwa [← one_div]
  rw [← hbdef] at hb hbV hbb hr
  rw [← hbdef'] at hb' hbV' hbb hr'
  generalize baseData H0 E γ Y p ν = d at *
  generalize baseData H0 E γ Y p' ν' = d' at *
  have hV0 : 0 < V := by linarith
  have hβ : 0 < d.β := by rw [hdβ]; exact mul_pos (by positivity) hb.1
  have hβ' : 0 < d'.β := by rw [hdβ']; exact mul_pos (by positivity) hb'.1
  have hg : ∀ a b, ‖d.G a b‖ ≤ V := fun a b =>
    (sd_G_le hβ hy hνG hW a b).trans (by rw [hdβ]; exact hbV)
  have hg' : ∀ a b, ‖d'.G a b‖ ≤ V := fun a b =>
    (sd_G_le hβ' hy' hνG' hW' a b).trans (by rw [hdβ']; exact hbV')
  have hm : 0 < d.m := by rw [hdm]; positivity
  have hm' : 0 < d'.m := by rw [hdm']; positivity
  -- the difference of the pencils
  obtain ⟨A, hA⟩ : ∃ A, A = fieldPencil (respHam' H0 p.1) E b ν := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = fieldPencil (respHam' H0 p'.1) E b' ν' := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Site l → ℂ, e = fun x =>
      ((p.1 x : ℝ) : ℂ) - ((p'.1 x : ℝ) : ℂ) - (b : ℂ) * ν x + (b' : ℂ) * ν' x := ⟨_, rfl⟩
  have hAA : A - A' = diagonal e := by
    ext x z
    by_cases h : x = z
    · subst h
      simp only [hA, hA', he, fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
      ring
    · simp only [hA, hA', fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, diagonal_apply_ne _ h, smul_eq_mul]
      ring
  have hν1 : ∀ x, ‖ν x‖ ≤ V ^ 2 := by
    intro x
    have h1 : ν x = A⁻¹ x x := by rw [hA]; exact hr.2.1 x
    have h2 : A⁻¹ x x = (Y : ℂ) * d.G x x := by
      rw [hdG, ← hA, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hY.ne'), one_mul]
    rw [h1, h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le, sq]
    exact mul_le_mul (by linarith) (hg x x) (norm_nonneg _) hV0.le
  have hee : ∀ x, ‖e x‖ ≤ 3 * ε := by
    intro x
    have h1 : e x = -((p'.1 x - p.1 x : ℝ) : ℂ) + ((b' - b : ℝ) : ℂ) * ν x +
        (b' : ℂ) * (ν' x - ν x) := by
      rw [he]; push_cast; ring
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg hb'.1.le]
    have h2 : |b' - b| * ‖ν x‖ ≤ ε := (mul_le_mul_of_nonneg_left (hν1 x) (abs_nonneg _)).trans
      (by rw [mul_comm]; exact hbb)
    have h3 : b' * ‖ν' x - ν x‖ ≤ 1 * ε :=
      mul_le_mul (hb'.2.trans hγ1) (hνν x) (norm_nonneg _) zero_le_one
    linarith [hZ x]
  have hGG : ∀ a z, ‖d'.G a z - d.G a z‖ ≤ V ^ 4 * ε := by
    intro a z
    have h1 : d'.G - d.G = (Y : ℂ) • (d'.G * diagonal e * d.G) := by
      have hu : IsUnit A.det := by rw [hA]; exact hr.1
      have hu' : IsUnit A'.det := by rw [hA']; exact hr'.1
      have h2 : A'⁻¹ - A⁻¹ = A'⁻¹ * diagonal e * A⁻¹ := by
        rw [← hAA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
          Matrix.nonsing_inv_mul _ hu', Matrix.mul_one, Matrix.one_mul]
      rw [hdG, hdG', ← hA, ← hA', ← smul_sub, h2]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      have := Complex.ofReal_ne_zero.2 hY.ne'
      push_cast
      field_simp
    have h2 := congrFun (congrFun h1 a) z
    rw [Matrix.sub_apply] at h2
    rw [h2, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le,
      Matrix.mul_apply]
    have h3 : ‖∑ x, (d'.G * diagonal e) a x * d.G x z‖ ≤ V * (V * (3 * ε) * V) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (V * (3 * ε) * V)
        fun x _ => ?_).trans_eq ?_)
      · rw [mul_diagonal, norm_mul, norm_mul]
        have := hee x
        have := hg' a x
        have := hg x z
        gcongr
      · rw [nsmul_eq_mul, Finset.card_univ, hcard]
    calc Y * _ ≤ Y * (V * (V * (3 * ε) * V)) := mul_le_mul_of_nonneg_left h3 hY.le
      _ = (3 * Y) * (V ^ 3 * ε) := by ring
      _ ≤ V * (V ^ 3 * ε) := mul_le_mul_of_nonneg_right hYV (by positivity)
      _ = V ^ 4 * ε := by ring
  -- the vector `Gξ`
  have hub : ∀ (M : Matrix (Site l) (Site l) ℂ) (t : ℝ), 0 ≤ t → (∀ a z, ‖M a z‖ ≤ t) → ∀ x,
      ‖(M *ᵥ ξ) x‖ ≤ V ^ 2 * t := by
    intro M t ht hM x
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (t * V) fun z _ => ?_).trans_eq ?_)
    · rw [norm_mul]
      exact mul_le_mul (hM x z) (hξ z) (norm_nonneg _) ht
    · rw [nsmul_eq_mul, Finset.card_univ, hcard]
      ring
  have hu : ∀ x, ‖(d.G *ᵥ ξ) x‖ ≤ V ^ 3 := fun x => (hub d.G V hV0.le hg x).trans_eq (by ring)
  have hu' : ∀ x, ‖(d'.G *ᵥ ξ) x‖ ≤ V ^ 3 := fun x => (hub d'.G V hV0.le hg' x).trans_eq (by ring)
  have huu : ∀ x, |‖(d'.G *ᵥ ξ) x‖ - ‖(d.G *ᵥ ξ) x‖| ≤ V ^ 6 * ε := fun x => by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have h := hub (d'.G - d.G) (V ^ 4 * ε) (by positivity) hGG x
    rw [sub_mulVec, Pi.sub_apply] at h
    exact h.trans_eq (by ring)
  have hy0 : ∀ x, 0 < d.y x := fun x => by linarith [hy x]
  have hy0' : ∀ x, 0 < d'.y x := fun x => by linarith [hy' x]
  have hββ : |d'.β - d.β| ≤ ε := by
    rw [hdβ, hdβ', ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg Y)]
    refine (mul_le_mul_of_nonneg_right (hYV2.trans ?_) (abs_nonneg _)).trans hbb
    nlinarith
  have hβV : d'.β ≤ V := by
    rw [hdβ']
    exact (mul_le_of_le_one_right (sq_nonneg Y) (hb'.2.trans hγ1)).trans hYV2
  have hVε : V * ε ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hε0) hε
    exact le_self_pow₀ (by linarith) (by norm_num)
  have hy3 : ∀ x, d'.y x ≤ 3 := fun x => by linarith [(abs_le.1 (hyy x)).2, hy2 x]
  obtain ⟨hR, hF⟩ := sd_forms hm hβ hy0 ξ
  obtain ⟨hR', hF'⟩ := sd_forms hm' hβ' hy0' ξ
  have hVp : ∀ (c : ℝ) (i : ℕ), 0 ≤ c → c ≤ V → i ≤ 16 → V * (c * (V ^ i * ε)) ≤ 1 / V := by
    intro c i hc hcV hi
    rw [le_div_iff₀ hV0]
    have h1 : V ^ i ≤ V ^ 16 := pow_le_pow_right₀ (by linarith) hi
    calc V * (c * (V ^ i * ε)) * V ≤ V * (V * (V ^ 16 * ε)) * V := by gcongr
      _ = V ^ 19 * ε := by ring
      _ ≤ 1 := hε
  constructor
  · rw [hR, hR', ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      (5 * (V ^ 11 * ε)) fun x _ => ?_).trans ?_)
    · have hw : |d'.β * d'.y x - d.β * d.y x| ≤ 2 * V ^ 2 * ε := by
        have e1 : d'.β * d'.y x - d.β * d.y x =
            d'.β * (d'.y x - d.y x) + (d'.β - d.β) * d.y x := by ring
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hβ', abs_of_pos (hy0 x)]
        have h1 : d'.β * |d'.y x - d.y x| ≤ V * (V * ε) :=
          mul_le_mul hβV (hyy x) (abs_nonneg _) hV0.le
        have h2 : |d'.β - d.β| * d.y x ≤ ε * 2 := mul_le_mul hββ (hy2 x) (hy0 x).le hε0
        have h3 : 2 * ε ≤ V ^ 2 * ε := mul_le_mul_of_nonneg_right (by nlinarith) hε0
        linarith
      have hw' : |d'.β * d'.y x| ≤ V * 3 := by
        rw [abs_of_pos (mul_pos hβ' (hy0' x))]
        exact mul_le_mul hβV (hy3 x) (hy0' x).le hV0.le
      refine (sd_pow_diff (p := 2) (norm_nonneg _) (norm_nonneg _) (hu x) (hu' x) (huu x) hw
        hw').trans ?_
      have h4 : V * 3 * (((2 : ℕ) : ℝ) * (V ^ 3) ^ (2 - 1) * (V ^ 6 * ε)) + 2 * V ^ 2 * ε *
          (V ^ 3) ^ 2 = 6 * (V ^ 10 * ε) + 2 * (V ^ 8 * ε) := by push_cast; ring
      rw [h4]
      have h5 : V ^ 8 * ε ≤ V ^ 10 * ε :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hε0
      have h6 : V ^ 11 * ε = V * (V ^ 10 * ε) := by ring
      have h7 : 5 * (V ^ 10 * ε) ≤ V * (V ^ 10 * ε) :=
        mul_le_mul_of_nonneg_right hV (by positivity)
      rw [h6]
      linarith [show 0 ≤ V ^ 10 * ε by positivity]
    · rw [nsmul_eq_mul, Finset.card_univ, hcard]
      exact hVp 5 11 (by norm_num) hV (by norm_num)
  · rw [hF, hF', ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      (5 * (V ^ 16 * ε)) fun x _ => ?_).trans ?_)
    · have hmY : Y * (Y * d'.m) = Y / γ := by rw [hdm']; field_simp
      have hw : |d'.β * d'.m - d.β * d.m| ≤ ε := by
        rw [hdm, ← hdm', ← sub_mul, hdβ, hdβ', ← mul_sub, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg Y), abs_of_pos hm']
        have e1 : Y ^ 2 * |b' - b| * d'.m = Y / γ * |b' - b| := by rw [← hmY]; ring
        rw [e1]
        refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)).trans hbb
        rw [div_eq_mul_one_div, sq]
        exact mul_le_mul (by linarith) hγi (by positivity) hV0.le
      have hw' : |d'.β * d'.m| ≤ V := by
        rw [abs_of_pos (mul_pos hβ' hm'), hdβ']
        have e1 : Y ^ 2 * b' * d'.m = Y * (b' / γ) := by
          rw [show Y ^ 2 * b' * d'.m = Y * (Y * d'.m) * b' by ring, hmY]; ring
        rw [e1]
        exact (mul_le_of_le_one_right hY.le ((div_le_one hγ).2 hb'.2)).trans (by linarith)
      refine (sd_pow_diff (p := 4) (norm_nonneg _) (norm_nonneg _) (hu x) (hu' x) (huu x) hw
        hw').trans ?_
      have h4 : V * (((4 : ℕ) : ℝ) * (V ^ 3) ^ (4 - 1) * (V ^ 6 * ε)) + ε * (V ^ 3) ^ 4 =
          4 * (V ^ 16 * ε) + V ^ 12 * ε := by push_cast; ring
      rw [h4]
      have h5 : V ^ 12 * ε ≤ V ^ 16 * ε :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hε0
      linarith
    · rw [nsmul_eq_mul, Finset.card_univ, hcard]
      exact hVp 5 16 (by norm_num) hV (by norm_num)

/-- The bilinear form of `‖Mv‖²` on real inputs: `A_{su + tw}` is a quadratic polynomial. -/
private theorem sd_Rq_comb (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) (s t : ℝ)
    (u w : Fin kk → ℝ) :
    Rq d (colVec S (s • u + t • w)) = s ^ 2 * Rq d (colVec S u) + 2 * s * t *
      (∑ a, (star (((Rmat d * d.G) *ᵥ colVec S u) a) * ((Rmat d * d.G) *ᵥ colVec S w) a).re) +
      t ^ 2 * Rq d (colVec S w) := by
  have e : colVec S (s • u + t • w) = (s : ℂ) • colVec S u + (t : ℂ) • colVec S w := by
    funext x
    simp only [colVec, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  unfold Rq l2sq
  rw [e, mulVec_add, mulVec_smul, mulVec_smul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- `F_{tv} = t⁴F_v`. -/
private theorem sd_Fq_smul (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) (t : ℝ)
    (u : Fin kk → ℝ) : Fq d (colVec S (t • u)) = t ^ 4 * Fq d (colVec S u) := by
  have e : colVec S (t • u) = (t : ℂ) • colVec S u := by
    funext x
    simp [colVec, mulVec_smul]
  unfold Fq fourthC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [e, mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, show |t| ^ 4 = t ^ 4 from Even.pow_abs ⟨2, rfl⟩ t, mul_div_assoc]

/-- `F_{u + w} ≤ (1 + δ)³F_u + (1 + 1/δ)³F_w` for nonnegative masses. -/
private theorem sd_Fq_add {d : RespData l} (hd : ∀ a, 0 ≤ d.mass a)
    (S : Matrix (Site l) (Fin kk) ℝ) {δ : ℝ} (hδ : 0 < δ) (u w : Fin kk → ℝ) :
    Fq d (colVec S (u + w)) ≤
      (1 + δ) ^ 3 * Fq d (colVec S u) + (1 + 1 / δ) ^ 3 * Fq d (colVec S w) := by
  have e : colVec S (u + w) = colVec S u + colVec S w := by
    funext x
    simp [colVec, mulVec_add]
  unfold Fq fourthC
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [e, mulVec_add, Pi.add_apply, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (hd a)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4).trans
    (sd_four (norm_nonneg _) (norm_nonneg _) hδ)

/-- `A_v` and `F_v` are continuous in `v`. -/
private theorem sd_cont (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) :
    Continuous (fun u : Fin kk → ℝ => Rq d (colVec S u)) ∧
      Continuous fun u : Fin kk → ℝ => Fq d (colVec S u) := by
  have h1 : Continuous fun u : Fin kk → ℝ => colVec S u :=
    continuous_pi fun a => Complex.continuous_ofReal.comp
      ((continuous_apply a).comp (Continuous.matrix_mulVec continuous_const continuous_id))
  have h2 : ∀ a, Continuous fun u : Fin kk → ℝ => ((Rmat d * d.G) *ᵥ colVec S u) a := fun a =>
    (continuous_apply a).comp (Continuous.matrix_mulVec continuous_const h1)
  exact ⟨continuous_finsetSum _ fun a _ => (h2 a).norm.pow 2,
    continuous_finsetSum _ fun a _ => ((h2 a).norm.pow 4).div_const _⟩

/-- From the net to the sphere, (26.8) [low:B:8]: bounds of `A_v` and `F_v` on a net of the unit
ball give both lines of the test for every `v`. -/
private theorem sd_sphere {d : RespData l} (hd : ∀ a, 0 ≤ d.mass a) {q : Src l kk}
    (hP : IsOrthProj q.2) (hq : q.1 * q.2 = q.1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 20)
    (N : Finset (EuclideanSpace ℝ (Fin kk))) (hN1 : ∀ y ∈ N, ‖y‖ ≤ 1)
    (hN : ∀ x : EuclideanSpace ℝ (Fin kk), ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ δ) {a f : ℝ}
    (ha : 0 ≤ a) (hf : 0 ≤ f) (hf1 : 8 * δ * f ≤ 1)
    (hA : ∀ y ∈ N, |Rq d (colVec q.1 y) - ∑ j, (q.2 *ᵥ y) j ^ 2| ≤ a)
    (hF : ∀ y ∈ N, Fq d (colVec q.1 y) ≤ f) :
    (∀ v : Fin kk → ℝ, |Rq d (colVec q.1 v) - ∑ j, (q.2 *ᵥ v) j ^ 2| ≤
      1.5 * a * ∑ j, (q.2 *ᵥ v) j ^ 2) ∧ DirFourth d (f + 1) q := by
  have hSP : ∀ v : Fin kk → ℝ, colVec q.1 (q.2 *ᵥ v) = colVec q.1 v := fun v => by
    funext x
    simp only [colVec, mulVec_mulVec, hq]
  have hPP : ∀ v : Fin kk → ℝ, q.2 *ᵥ (q.2 *ᵥ v) = q.2 *ᵥ v := fun v => by
    rw [mulVec_mulVec, hP.2]
  have hnorm : ∀ v : Fin kk → ℝ, ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin kk))‖ ^ 2 =
      ∑ j, v j ^ 2 := fun v => by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  have hof : Continuous fun x : EuclideanSpace ℝ (Fin kk) => (x : Fin kk → ℝ) :=
    PiLp.continuous_ofLp 2 _
  obtain ⟨hcR, hcF⟩ := sd_cont d q.1
  constructor
  · have h := sd_quad hδ hδ1 N hN1 hN
      (fun x => Rq d (colVec q.1 x) - ∑ j, (q.2 *ᵥ x) j ^ 2)
      (fun u w => (∑ a, (star (((Rmat d * d.G) *ᵥ colVec q.1 u) a) *
        ((Rmat d * d.G) *ᵥ colVec q.1 w) a).re) - ∑ j, (q.2 *ᵥ u) j * (q.2 *ᵥ w) j)
      ((hcR.comp hof).sub (continuous_finsetSum _ fun j _ => (((continuous_apply j).comp
        (Continuous.matrix_mulVec continuous_const continuous_id)).comp hof).pow 2))
      (fun s t x y => by
        have h1 := sd_Rq_comb d q.1 s t x y
        have h2 : ∑ j, (q.2 *ᵥ (s • (x : Fin kk → ℝ) + t • (y : Fin kk → ℝ))) j ^ 2 =
            (s ^ 2 * ∑ j, (q.2 *ᵥ x) j ^ 2) + (2 * s * t * ∑ j, (q.2 *ᵥ x) j * (q.2 *ᵥ y) j) +
              t ^ 2 * ∑ j, (q.2 *ᵥ y) j ^ 2 := by
          rw [mulVec_add, mulVec_smul, mulVec_smul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        change Rq d (colVec q.1 (s • (x : Fin kk → ℝ) + t • (y : Fin kk → ℝ))) -
          ∑ j, (q.2 *ᵥ (s • (x : Fin kk → ℝ) + t • (y : Fin kk → ℝ))) j ^ 2 = _
        rw [h1, h2]
        ring) a ha hA
    intro v
    have h1 := h (WithLp.toLp 2 (q.2 *ᵥ v))
    rw [hnorm] at h1
    simpa only [hSP, hPP] using h1
  · have h := sd_quart hδ hδ1 N hN (fun x => Fq d (colVec q.1 x)) (hcF.comp hof)
      (fun x => sd_Fq_nonneg hd _) (fun t x => sd_Fq_smul d q.1 t x)
      (fun x y => sd_Fq_add hd q.1 hδ x y) f hf hF
    intro v
    have h1 := h (WithLp.toLp 2 (q.2 *ᵥ v))
    rw [show ∀ r : ℝ, r ^ 4 = (r ^ 2) ^ 2 from fun r => by ring, hnorm] at h1
    simp only [hSP] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    linarith

/-- The weighted norms are nonnegative. -/
private theorem sd_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x : Site l → ℂ) :
    0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `EndState` is monotone in its constant. -/
private theorem sd_end_mono {d : RespData l} {C C' 𝔪 𝔟 : ℝ} (h : C ≤ C') (h𝔟 : 0 < 𝔟)
    (hd : EndState d C 𝔪 𝔟) : EndState d C' 𝔪 𝔟 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hd
  have hc : ∀ a, 0 < d.mass a := fun a =>
    mul_pos (div_pos h1.2.1 h1.1) (pow_pos (h1.2.2.1 a) 2)
  have hmix : ∀ {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ}, s ≤ t → MixLe d.mass M s →
      MixLe d.mass M t := fun hst hM x =>
    (hM x).trans (mul_le_mul_of_nonneg_right hst (sd_wNorm_nonneg _ hc _))
  refine ⟨h1, h2, h3, h4.trans h, hmix h h5, h6, fun w hw x => (h7 w hw x).trans h,
    fun w hw => hmix (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg h𝔟.le _)) (h8 w hw), h9⟩

end Forms

/-! ### One node of a stage -/

section Node

/-- The increments of `A_v` and `F_v` over one step of a stage at a state of the terminal interval:
they are at most `V^{−1}` on the freeze set, and their means and second moments are the rates times
the step length. -/
private theorem sd_node (Cst CY B₀ aρ : ℝ) (hC : 1 ≤ Cst) (hCY : 1 ≤ CY) (hB₀ : 31 ≤ B₀)
    (haρ : 19 ≤ aρ) : ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (kk : ℕ) (E 𝔟 V : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (j : ℕ)
      (q : GridSpace (Site l) n Ωs → Src l kk) (s₀ : ∀ k, Ωs k),
    V = (l : ℝ) ^ 2 → 1 ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    |E| ≤ 4 → 1 / CY ≤ m.im → m.im ≤ CY * Real.log 𝔪 → 5 ≤ V → 3 * m.im ≤ V → m.im ^ 2 ≤ V →
    4 * CY ≤ V → 𝔪 ≤ V → 4 * CY ^ 2 * 𝔪 ^ 61 ≤ V →
    g.mesh ≤ V ^ (-Ag) → StrictMono k → k (j + 1) ≤ n →
    gridTime g (k (j + 1)) ≤ 60 * Real.log 𝔪 → (∀ j ω, (ℰ j ω).IsSymm) →
    (∀ j, Measurable[gridPast (k j)] (ℰ j)) → Measurable[gridPast (k j)] q →
    ∀ i < k (j + 1) - k j, ∀ (ω : GridSpace (Site l) n Ωs) (v : Fin kk → ℝ),
    ∑ x, ((q ω).1 *ᵥ v) x ^ 2 ≤ 𝔪 →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let st := stageEst_st E 𝔪 𝔟 ρ m g ℰ k j
    let A : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω => Rq (st ω i) (colVec (q ω).1 v)
    let F : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω => Fq (st ω i) (colVec (q ω).1 v)
    let δ := gridTime g (k j + i + 1) - gridTime g (k j + i)
    let box : Set (Site l → ℝ) := gaussFreezeSet (g.stepVarN (1 / 𝔪) (k j + i) ^ (-(1 / 12) : ℝ))
    let I : ((Site l → ℝ) → ℝ) → ℝ := fun f => ∫ w, box.indicator f w ∂stdGauss (Site l)
    let nx : (Site l → ℝ) → GridSpace (Site l) n Ωs := fun w => stageEst_put s₀ (k j + i) ω w
    let ξ := realVec ((q ω).1 *ᵥ v)
    EndState (st ω i) Cst 𝔪 𝔟 →
    (∀ w ∈ box, |A (i + 1) (nx w) - A i ω| ≤ 1 / V ∧ |F (i + 1) (nx w) - F i ω| ≤ 1 / V) ∧
    |I (fun w => A (i + 1) (nx w) - A i ω) - δ * rateA (st ω i) ξ| ≤ δ * (1 / V) ∧
    |I (fun w => (A (i + 1) (nx w) - A i ω) ^ 2) - δ * brA (st ω i) ξ| ≤ δ * (1 / V) ∧
    |I (fun w => F (i + 1) (nx w) - F i ω) - δ * rateF (st ω i) ξ| ≤ δ * (1 / V) ∧
    |I (fun w => (F (i + 1) (nx w) - F i ω) ^ 2) - δ * brF (st ω i) ξ| ≤ δ * (1 / V) := by
  obtain ⟨Ag, 𝔪₀, hstep⟩ := dir_step (max Cst CY) B₀ aρ (hC.trans (le_max_left _ _)) hB₀ haρ
  refine ⟨max Ag 48, 𝔪₀, ?_⟩
  intro 𝔪 h𝔪 l _ kk E 𝔟 V m n Ωs _ g ℰ k j q s₀ hVl h𝔪1 h𝔟 h𝔟𝔪 hl hl' hE hY hY' hV5 h3Y hY2 hCYV
    h𝔪V hbig hmesh hk hkn hT hs hm hq i hi ω v hv ρ st A F δ box I nx ξ hst
  have hCY0 : 0 < CY := by linarith
  have hYpos : 0 < m.im := lt_of_lt_of_le (by positivity) hY
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hYi : 1 / m.im ≤ CY := by
    rw [div_le_iff₀ hYpos]
    rwa [div_le_iff₀' hCY0] at hY
  have hκ : k j + i < n := by omega
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hγ1 : 1 / 𝔪 ≤ 1 := (div_le_one h𝔪0).2 h𝔪1
  have hrem : ∀ s, 0 < remVar (1 / 𝔪) s := fun s => mul_pos hγ (Real.exp_pos _)
  -- the root at the node
  have hroot0 := sd_root_of hYpos hst.1
  obtain ⟨ν, hν⟩ : ∃ ν, stageEst_run E 𝔪 𝔟 ρ m g ℰ k j ω i = some ν := by
    cases h : stageEst_run E 𝔪 𝔟 ρ m g ℰ k j ω i with
    | some ν => exact ⟨ν, rfl⟩
    | none =>
      rw [h] at hroot0
      have := hroot0.2.2 0
      simp at this
  rw [hν, Option.getD_some] at hroot0
  have hste : st ω i = baseData (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) (k j + i) ω, gridTime g (k j + i)) ν := by
    change stageEst_st E 𝔪 𝔟 ρ m g ℰ k j ω i = _
    rw [stageEst_st, hν, Option.getD_some]
  obtain ⟨hvr, hlt⟩ := sd_time g (1 / 𝔪) hκ
  have hs' : gridTime g (k j + i + 1) ≤ 60 * Real.log 𝔪 := (bgm_time_mono g (by omega)).trans hT
  have hsym := sd_base_sym m j hs ω
  have hmeshl : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) := by
    rw [← hVl]
    exact hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _)))
  have hstp := hstep 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 l hl hl' (stageBaseE m.im ℰ ω (j + 1)) E m.im hsym hE
    ((one_div_le_one_div_of_le hCY0 (le_max_right _ _)).trans hY)
    (hY'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.log_nonneg h𝔪1)))
    (gridX g (1 / 𝔪) (k j + i) ω) (gridTime g (k j + i)) (gridTime g (k j + i + 1)) ν
    (PathWarm.tsEvent_time_nonneg g _) hlt hs' ((bgm_step_le_mesh g _).trans hmeshl) hroot0
    ((q ω).1 *ᵥ v) hv
  rw [← hste, ← hvr] at hstp
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hstp (sd_end_mono (le_max_left _ _) h𝔟 hst)
  -- the state after the step as a function of the draw
  have hput : ∀ w, st (nx w) (i + 1) =
      baseData (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) (k j + i) ω + Real.sqrt (g.stepVarN (1 / 𝔪) (k j + i)) • w,
          gridTime g (k j + i + 1))
        ((baseStep (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ))
          (gridX g (1 / 𝔪) (k j + i) ω + Real.sqrt (g.stepVarN (1 / 𝔪) (k j + i)) • w,
            gridTime g (k j + i + 1)) ν).getD 0) := fun w => by
    have h := sd_st_put E 𝔪 𝔟 ρ m g j s₀ hk hs hm hYpos.ne' hi hκ ω w
    rw [hν, Option.bind_some] at h
    exact h
  have hqput : ∀ w, q (nx w) = q ω := fun w =>
    Prod.ext (sd_agree s₀ ((hq.mono (gridPast_mono (by omega)) le_rfl).fst) ω w)
      (sd_agree s₀ ((hq.mono (gridPast_mono (by omega)) le_rfl).snd) ω w)
  have hVe : ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) = 1 / V := by
    rw [← hVl, Real.rpow_neg_one, one_div]
  have hA : ∀ w, A (i + 1) (nx w) = Rq (st (nx w) (i + 1)) ξ := fun w => by
    simp only [A, hqput]
    rfl
  have hF : ∀ w, F (i + 1) (nx w) = Fq (st (nx w) (i + 1)) ξ := fun w => by
    simp only [F, hqput]
    rfl
  simp only [← hput, hVe] at hs2 hs3 hs4 hs5
  refine ⟨fun w hw => ?_, ?_, ?_, ?_, ?_⟩
  · have hsw := hs1 w hw
    obtain ⟨hr1, hr2⟩ := sd_step_spec hsw
    have hρ : ρ ≤ V ^ (-(19 : ℝ)) := by
      simp only [ρ, ← hVl]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have hε1 : V ^ (-(19 : ℝ)) ≤ 1 / V := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    have hρY : ρ ≤ 1 / 4 * m.im := by
      have h1 : 1 / V ≤ 1 / (4 * CY) := one_div_le_one_div_of_le (by positivity) hCYV
      have h2 : 1 / (4 * CY) = 1 / 4 * (1 / CY) := by field_simp
      have h3 : 1 / 4 * (1 / CY) ≤ 1 / 4 * m.im := mul_le_mul_of_nonneg_left hY (by norm_num)
      exact (hρ.trans hε1).trans (h1.trans (h2.trans_le h3))
    have hyi := hst.2.1
    rw [hste] at hyi
    obtain ⟨h1, -, -⟩ := sd_next hsym hYpos hρY (fun x => (hyi x).1) hsw
    -- the size of the step
    obtain ⟨u, hu⟩ : ∃ u, u = g.stepVarN (1 / 𝔪) (k j + i) := ⟨_, rfl⟩
    have hu0 : 0 < u := by
      rw [hu, hvr, sub_pos]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hγ
    have hu48 : u ≤ V ^ (-(48 : ℝ)) := by
      have h2 := (bgm_stepVar_le g hγ.le (k j + i)).2
      rw [← hu] at h2
      have h3 : 0 ≤ gridTime g (k j + i + 1) - gridTime g (k j + i) := by linarith
      refine h2.trans ((mul_le_of_le_one_left h3 hγ1).trans ((bgm_step_le_mesh g _).trans
        (hmesh.trans ?_)))
      exact Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_right _ _))
    have hexp : ∀ s, s ≤ 60 * Real.log 𝔪 → 4 / (m.im ^ 2 * remVar (1 / 𝔪) s) ≤ V := by
      intro s hs
      have h2 : Real.exp s ≤ 𝔪 ^ 60 := by
        calc Real.exp s ≤ Real.exp ((60 : ℕ) * Real.log 𝔪) := Real.exp_le_exp.2 (by
              push_cast
              linarith)
          _ = 𝔪 ^ 60 := by rw [Real.exp_natCast_mul, Real.exp_log h𝔪0]
      have h3 : 4 / (m.im ^ 2 * remVar (1 / 𝔪) s) = 4 * (1 / m.im) ^ 2 * (𝔪 * Real.exp s) := by
        have := (Real.exp_pos s).ne'
        have := hYpos.ne'
        rw [remVar, Real.exp_neg]
        field_simp
      rw [h3]
      refine le_trans ?_ hbig
      have h4 : (1 / m.im) ^ 2 ≤ CY ^ 2 := pow_le_pow_left₀ (by positivity) hYi 2
      calc 4 * (1 / m.im) ^ 2 * (𝔪 * Real.exp s) ≤ 4 * CY ^ 2 * (𝔪 * 𝔪 ^ 60) := by gcongr
        _ = 4 * CY ^ 2 * 𝔪 ^ 61 := by ring
    have hle : ∀ s, 0 ≤ s → 0 < remVar (1 / 𝔪) s ∧ remVar (1 / 𝔪) s ≤ 1 / 𝔪 := fun s hs =>
      ⟨hrem s, mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (by linarith))⟩
    rw [hA w, hF w, hput w, show A i ω = Rq (st ω i) ξ from rfl,
      show F i ω = Fq (st ω i) ξ from rfl,
      hste]
    refine sd_incr hsym hV5 (by rw [bgm_card, hVl]) hγ hYpos h3Y hY2
      (hYi.trans (by linarith)) (by rw [one_div_one_div]; exact h𝔪V)
      (p := (gridX g (1 / 𝔪) (k j + i) ω, gridTime g (k j + i)))
      (hle _ (PathWarm.tsEvent_time_nonneg g _)) (hle _ (PathWarm.tsEvent_time_nonneg g _)) hγ1
      (hexp _ (by linarith)) (hexp _ hs') hroot0 hr1 (fun x => by linarith [(hyi x).1])
      (fun x => (hyi x).2) h1 (ε := V ^ (-(19 : ℝ))) (Real.rpow_nonneg hV0.le _) ?_ (fun x => ?_) ?_
      (fun x => (hr2 x).trans hρ) (fun x => ?_)
    · rw [← Real.rpow_natCast, ← Real.rpow_add hV0]
      norm_num
    · change |(gridX g (1 / 𝔪) (k j + i) ω + Real.sqrt (g.stepVarN (1 / 𝔪) (k j + i)) • w) x -
        gridX g (1 / 𝔪) (k j + i) ω x| ≤ _
      rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), ← hu]
      have hwx : |w x| ≤ u ^ (-(1 / 12) : ℝ) := by rw [hu]; exact hw x
      calc Real.sqrt u * |w x| ≤ Real.sqrt u * u ^ (-(1 / 12) : ℝ) :=
            mul_le_mul_of_nonneg_left hwx (Real.sqrt_nonneg _)
        _ = u ^ (5 / 12 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu0]
            norm_num
        _ ≤ (V ^ (-(48 : ℝ))) ^ (5 / 12 : ℝ) := Real.rpow_le_rpow hu0.le hu48 (by norm_num)
        _ = V ^ (-(20 : ℝ)) := by
            rw [← Real.rpow_mul hV0.le]
            norm_num
        _ ≤ V ^ (-(19 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    · change V ^ 2 * |remVar (1 / 𝔪) (gridTime g (k j + i + 1)) -
        remVar (1 / 𝔪) (gridTime g (k j + i))| ≤ _
      rw [abs_sub_comm, ← hvr, ← hu, abs_of_pos hu0]
      calc V ^ 2 * u ≤ V ^ 2 * V ^ (-(48 : ℝ)) := mul_le_mul_of_nonneg_left hu48 (by positivity)
        _ = V ^ (-(46 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hV0]
            norm_num
        _ ≤ V ^ (-(19 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    · change ‖((((q ω).1 *ᵥ v) x : ℝ) : ℂ)‖ ≤ V
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h2 : ((q ω).1 *ᵥ v) x ^ 2 ≤ V := (Finset.single_le_sum
        (f := fun x => ((q ω).1 *ᵥ v) x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans
          (hv.trans h𝔪V)
      refine abs_le_of_sq_le_sq (h2.trans ?_) hV0.le
      nlinarith
  · simp only [hA]
    exact hs2
  · simp only [hA]
    exact hs3
  · simp only [hF]
    exact hs4
  · simp only [hF]
    exact hs5

end Node

/-! ### The scalar bounds -/

section Scalar

/-- The drift of `F_v` before contact, by Young's inequality, with a constant fixed before the
contact level. -/
private theorem sd_young {C κ A F R : ℝ} (hA : A ≤ 3 / 2) (hF : 0 ≤ F) (hC : 0 ≤ C)
    (hκ : κ ≤ 1 / 16)
    (h : R ≤ -F + C * Real.sqrt F * A + κ * F ^ (3 / 4 : ℝ) * Real.sqrt A) :
    R ≤ -(F / 2) + (9 / 4 * C ^ 2 + 1) := by
  have h1 : C * Real.sqrt F * A ≤ F / 4 + 9 / 4 * C ^ 2 := by
    have h2 : C * Real.sqrt F * A ≤ C * Real.sqrt F * (3 / 2) :=
      mul_le_mul_of_nonneg_left hA (mul_nonneg hC (Real.sqrt_nonneg _))
    nlinarith [sq_nonneg (Real.sqrt F / 2 - 3 / 2 * C), Real.sq_sqrt hF]
  have h3 : F ^ (3 / 4 : ℝ) ≤ F + 1 := by
    rcases le_total F 1 with h | h
    · exact (Real.rpow_le_one hF h (by norm_num)).trans (by linarith)
    · have := Real.rpow_le_rpow_of_exponent_le h (show (3 / 4 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at this
      linarith
  have h4 : Real.sqrt A ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have h5 : κ * F ^ (3 / 4 : ℝ) * Real.sqrt A ≤ 1 / 16 * (F + 1) * 2 := by
    have := Real.rpow_nonneg hF (3 / 4)
    gcongr
  linarith

/-- The two recursions of a stage at the nodes: while `A ≤ 3/2` and `F ≤ B` the increments are
martingale increments plus means, the martingales stay in `[−x, x]`, and the bounds (26.8)
[low:B:8] at one node exclude contact at the next. -/
private theorem sd_rec {r : ℕ} {A F MA MF mA mF δ t : ℕ → ℝ} {p x f B C₂ κ T : ℝ}
    (hMA0 : MA 0 = 0) (hMF0 : MF 0 = 0) (hMA : ∀ i ≤ r, |MA i| ≤ x) (hMF : ∀ i ≤ r, |MF i| ≤ x)
    (hA0 : A 0 = p) (hp : p ≤ 1) (hF0 : F 0 ≤ f) (hFn : ∀ i ≤ r, 0 ≤ F i)
    (ht0 : t 0 = 0) (ht : ∀ i, t (i + 1) = t i + δ i) (hδ : ∀ i, 0 ≤ δ i ∧ δ i ≤ 1)
    (htT : ∀ i ≤ r, t i ≤ T) (hκ0 : 0 ≤ κ) (hκ : T * κ ≤ x) (hx : x ≤ 1 / 4) (hC₂ : 0 ≤ C₂)
    (hfB : f ≤ B / 2) (hB : 4 * C₂ + 10 ≤ B)
    (hstep : ∀ i < r, A i ≤ 3 / 2 → F i ≤ B →
      (A (i + 1) = A i + (MA (i + 1) - MA i) + mA i ∧ |mA i| ≤ δ i * κ) ∧
      F (i + 1) = F i + (MF (i + 1) - MF i) + mF i ∧ mF i ≤ δ i * (-(F i / 2) + C₂ + 1)) :
    ∀ i ≤ r, |A i - p| ≤ 2 * x ∧ F i ≤ Real.exp (-(t i / 2)) * f + (2 * C₂ + 5) := by
  have hf : 0 ≤ f := (hFn 0 (Nat.zero_le _)).trans hF0
  have hx0 : 0 ≤ x := (abs_nonneg _).trans (hMA 0 (Nat.zero_le _))
  have hti : ∀ i, 0 ≤ t i := by
    intro i
    induction i with
    | zero => exact ht0.ge
    | succ i ih => rw [ht]; linarith [(hδ i).1]
  have key : ∀ i ≤ r, |A i - p - MA i| ≤ t i * κ ∧
      F i - MF i ≤ Real.exp (-(t i / 2)) * f + (2 * C₂ + 4) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [hA0, hMA0, hMF0, ht0]
      constructor
      · simp
      · simp only [zero_div, neg_zero, Real.exp_zero, one_mul, sub_zero]
        linarith
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hMi := abs_le.1 (hMA i (by omega))
      have hNi := abs_le.1 (hMF i (by omega))
      have h1' := abs_le.1 h1
      have h3 : t i * κ ≤ x := (mul_le_mul_of_nonneg_right (htT i (by omega)) hκ0).trans hκ
      have he : Real.exp (-(t i / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hti i])
      have he' : Real.exp (-(t i / 2)) * f ≤ f := mul_le_of_le_one_left hf he
      obtain ⟨⟨h4, h5⟩, h6, h7⟩ := hstep i (by omega) (by linarith) (by linarith)
      constructor
      · rw [h4, ht]
        have e : A i + (MA (i + 1) - MA i) + mA i - p - MA (i + 1) = (A i - p - MA i) + mA i := by
          ring
        rw [e, add_mul]
        exact (abs_add_le _ _).trans (add_le_add h1 h5)
      · obtain ⟨hd0, hd1⟩ := hδ i
        have h8 : F (i + 1) - MF (i + 1) ≤
            (1 - δ i / 2) * (F i - MF i) + δ i * (C₂ + 2) := by
          rw [h6]
          have h9 : δ i * (-MF i) ≤ δ i * 1 := mul_le_mul_of_nonneg_left (by linarith) hd0
          linarith
        have h10 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - δ i / 2 by linarith)
        have h11 : (1 - δ i / 2) * (Real.exp (-(t i / 2)) * f) ≤
            Real.exp (-(t (i + 1) / 2)) * f := by
          rw [ht, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hf
          have h12 : Real.exp (-((t i + δ i) / 2)) =
              Real.exp (-(δ i / 2)) * Real.exp (-(t i / 2)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [h12]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          linarith [Real.add_one_le_exp (-(δ i / 2))]
        linarith
  intro i hi
  obtain ⟨h1, h2⟩ := key i hi
  have h3 : t i * κ ≤ x := (mul_le_mul_of_nonneg_right (htT i hi) hκ0).trans hκ
  have h1' := abs_le.1 h1
  have hMi := abs_le.1 (hMA i hi)
  have hNi := abs_le.1 (hMF i hi)
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

/-- The size of the scale: `𝔟^α` beats four powers of the logarithm, and `𝔟^{16α} ≤ 𝔪`. -/
private theorem sd_size (K : ℝ) {Ab : ℝ} (hAb : 1 ≤ Ab) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    Real.exp 1 ≤ 𝔪 ∧ ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
      K * Real.log 𝔪 ^ 4 ≤ 𝔟 ^ alExp ∧ (𝔟 ^ alExp) ^ 16 ≤ 𝔪 := by
  have hAb0 : 0 < Ab := by linarith
  have hα : 0 < alExp := by norm_num [alExp]
  have ha : 0 < alExp / Ab := by positivity
  have h1 := (isLittleO_log_rpow_rpow_atTop 4 ha).bound (show 0 < (|K| + 1)⁻¹ by positivity)
  obtain ⟨m₀, h⟩ := Filter.eventually_atTop.1 (h1.and (Filter.eventually_ge_atTop (Real.exp 1)))
  refine ⟨m₀, fun 𝔪 h𝔪 => ?_⟩
  obtain ⟨h2, h3⟩ := h 𝔪 h𝔪
  have h𝔪2 : 2 ≤ 𝔪 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hm0 : 0 < 𝔪 := by linarith
  have hL0 : 0 < Real.log 𝔪 := Real.log_pos (by linarith)
  refine ⟨h3, fun 𝔟 h𝔟 h𝔟1 h𝔟2 => ⟨?_, ?_⟩⟩
  · have hp : 0 < 𝔪 ^ (alExp / Ab) := Real.rpow_pos_of_pos hm0 _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), Real.norm_of_nonneg hp.le,
      inv_mul_eq_div, le_div_iff₀ (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h2
    have h4 : 𝔪 ^ (alExp / Ab) ≤ 𝔟 ^ alExp := by
      calc 𝔪 ^ (alExp / Ab) ≤ (𝔟 ^ Ab) ^ (alExp / Ab) := Real.rpow_le_rpow hm0.le h𝔟2 ha.le
        _ = 𝔟 ^ alExp := by
            rw [← Real.rpow_mul h𝔟.le]
            congr 1
            field_simp
    refine le_trans ?_ h4
    have h5 : 0 ≤ Real.log 𝔪 ^ 4 := by positivity
    nlinarith [le_abs_self K]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le]
    calc 𝔟 ^ (alExp * ((16 : ℕ) : ℝ)) ≤ (𝔪 ^ 2) ^ (alExp * ((16 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow h𝔟.le (by nlinarith) (by norm_num [alExp])
      _ = 𝔪 ^ (2 * (alExp * ((16 : ℕ) : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
          norm_num
      _ ≤ 𝔪 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [alExp])
      _ = 𝔪 := Real.rpow_one _

/-- The failure of the martingale bounds, (26.7) [low:B:7]: the entropy `kΛ` of the net is below
the exponent, and the sum is below every power of `𝔪`. -/
private theorem sd_fail {𝔪 B L₁ D S c : ℝ} {kk : ℕ} (h𝔪 : 1 ≤ 𝔪) (hΛ : 1 ≤ Real.log 𝔪)
    (hL : 1 ≤ L₁) (hD : 0 ≤ D) (hB : 4 * (3 + D) * L₁ * Real.log 𝔪 ^ 4 ≤ B) (hB120 : 120 ≤ B)
    (hB16 : B ^ 16 ≤ 𝔪) (hkk : (kk : ℝ) ≤ 𝔪 / B ^ 9) (hc : c ≤ (120 * B) ^ kk) (hS0 : 0 < S)
    (hS : S ≤ L₁ * B ^ 2 * Real.log 𝔪 / 𝔪) :
    2 * c * (2 * Real.exp (-(1 / B) ^ 2 / (2 * S))) ≤ 1 / 2 * 𝔪 ^ (-D) := by
  obtain ⟨Λ, hΛd⟩ : ∃ Λ, Λ = Real.log 𝔪 := ⟨_, rfl⟩
  rw [← hΛd] at hΛ hB hS
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪e : 𝔪 = Real.exp Λ := by rw [hΛd, Real.exp_log h𝔪0]
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hL0 : 0 < L₁ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 𝔪 / (2 * L₁ * B ^ 4 * Λ) := ⟨_, rfl⟩
  have hZS : Z ≤ (1 / B) ^ 2 / (2 * S) := by
    rw [hZ, le_div_iff₀ (by positivity)]
    calc 𝔪 / (2 * L₁ * B ^ 4 * Λ) * (2 * S) ≤
          𝔪 / (2 * L₁ * B ^ 4 * Λ) * (2 * (L₁ * B ^ 2 * Λ / 𝔪)) := by gcongr
      _ = (1 / B) ^ 2 := by field_simp
  have hc1 : c ≤ Real.exp (kk * Λ) := by
    refine hc.trans ?_
    rw [Real.exp_natCast_mul, ← h𝔪e]
    refine pow_le_pow_left₀ (by positivity) (le_trans ?_ hB16) kk
    have h1 : B ^ 2 ≤ B ^ 16 := pow_le_pow_right₀ hB1 (by norm_num)
    nlinarith
  have hΛ24 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ (by norm_num)
  have hB' : 4 * (3 + D) * L₁ * Λ ^ 2 ≤ B :=
    (mul_le_mul_of_nonneg_left hΛ24 (by positivity)).trans hB
  have hB5 : B ≤ B ^ 5 := le_self_pow₀ hB1 (by norm_num)
  have hent : kk * Λ ≤ Z / 2 := by
    have h1 : kk * Λ ≤ 𝔪 / B ^ 9 * Λ := mul_le_mul_of_nonneg_right hkk hΛ0.le
    refine h1.trans ?_
    rw [hZ, div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 4 * L₁ * Λ ^ 2 ≤ B ^ 5 := by
      refine le_trans ?_ (hB'.trans hB5)
      have h3 : 4 * L₁ * Λ ^ 2 * 1 ≤ 4 * L₁ * Λ ^ 2 * (3 + D) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    calc 𝔪 * Λ * (2 * L₁ * B ^ 4 * Λ * 2) = 𝔪 * B ^ 4 * (4 * L₁ * Λ ^ 2) := by ring
      _ ≤ 𝔪 * B ^ 4 * B ^ 5 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 𝔪 * B ^ 9 := by ring
  have hpow : (3 + D) * Λ ≤ Z / 2 := by
    rw [hZ, div_div, le_div_iff₀ (by positivity)]
    calc (3 + D) * Λ * (2 * L₁ * B ^ 4 * Λ * 2) = 4 * (3 + D) * L₁ * Λ ^ 2 * B ^ 4 := by ring
      _ ≤ B * B ^ 4 := mul_le_mul_of_nonneg_right hB' (by positivity)
      _ = B ^ 5 := by ring
      _ ≤ B ^ 16 := pow_le_pow_right₀ hB1 (by norm_num)
      _ ≤ 𝔪 := hB16
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h1]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 3
  have hm : 𝔪 ^ (-D) = Real.exp (-D * Λ) := by
    rw [Real.rpow_def_of_pos h𝔪0, ← hΛd, mul_comm]
  have h9 : Real.exp (-(1 / B) ^ 2 / (2 * S)) ≤ Real.exp (-Z) :=
    Real.exp_le_exp.2 (by rw [neg_div]; exact neg_le_neg hZS)
  have h10 : Real.exp (kk * Λ) * Real.exp (-Z) * Real.exp 3 ≤ Real.exp (-D * Λ) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  rw [hm]
  have h11 : c * Real.exp (-(1 / B) ^ 2 / (2 * S)) ≤ Real.exp (kk * Λ) * Real.exp (-Z) :=
    mul_le_mul hc1 h9 (Real.exp_pos _).le (Real.exp_pos _).le
  have h12 : 0 ≤ Real.exp (kk * Λ) * Real.exp (-Z) := by positivity
  nlinarith

/-- The constants of a stage: with `Λ⁴` times the sum of all constants below `B = 𝔟^α`, the drift
of `A_v` is below `B^{−1}`, the brackets sum to at most `L₁B²Λ/𝔪`, and the volume `V` dominates. -/
private theorem sd_consts {C CY L₀ cT C₂ DS L₁ K 𝔪 B Y V M κ₀ : ℝ} (hC : 1 ≤ C) (hCY : 1 ≤ CY)
    (hL₀ : 1 ≤ L₀) (hcT : 0 < cT) (hC₂ : 0 ≤ C₂) (hDS : 0 < DS)
    (hL₁ : L₁ = 2 * L₀ * (C * CY) + 2 * L₀ + 4)
    (hK : K = 4 * (3 + DS) * L₁ + 120 + (4 * C₂ + 10) + 8 * (L₀ * cT) + 5 * L₀ +
      C * CY + 4 * CY) (h𝔪1 : 1 ≤ 𝔪) (hΛ : 1 ≤ Real.log 𝔪) (hKB : K * Real.log 𝔪 ^ 4 ≤ B)
    (hB16 : B ^ 16 ≤ 𝔪) (hY0 : 0 < Y) (hY' : Y ≤ CY * Real.log 𝔪) (hV64 : 𝔪 ^ 64 ≤ V)
    (hM : M = 1 / (1 / 𝔪 * Y)) (hκ₀ : κ₀ = C * Real.log 𝔪 ^ 2 / Real.sqrt M) :
    (4 * (3 + DS) * L₁ * Real.log 𝔪 ^ 4 ≤ B ∧ 120 ≤ B ∧ 4 * C₂ + 10 ≤ B ∧ 8 * (L₀ * cT) ≤ B ∧
      4 * CY ≤ B) ∧
    (4 * Y ≤ B ∧ Y ^ 2 ≤ V ∧ 4 * CY ^ 2 * 𝔪 ^ 61 ≤ V ∧ B ≤ V ∧ 𝔪 ≤ V) ∧
    0 ≤ κ₀ ∧ κ₀ ≤ 1 / 16 ∧ 2 * L₀ * (3 / 2 * κ₀ + 1 / V) ≤ 1 / B ∧
    ∀ T ≤ 2 * L₀, T * (C / M * B ^ 2 + 1 / V) + 4 * (1 / V) * (1 / B) ≤
      L₁ * B ^ 2 * Real.log 𝔪 / 𝔪 := by
  have hC0 : 0 < C := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hCCY : 0 < C * CY := by positivity
  have hLC : 0 < L₀ * (C * CY) := by positivity
  have hL₁1 : 1 ≤ L₁ := by rw [hL₁]; linarith
  have hLT : 0 < L₀ * cT := by positivity
  have hDL : 0 < 4 * (3 + DS) * L₁ := by positivity
  have hΛ4 : 1 ≤ Real.log 𝔪 ^ 4 := one_le_pow₀ hΛ
  have hΛ14 : Real.log 𝔪 ≤ Real.log 𝔪 ^ 4 := le_self_pow₀ hΛ (by norm_num)
  have hKs : ∀ a, 0 ≤ a → a ≤ K → a * Real.log 𝔪 ^ 4 ≤ B ∧ a * Real.log 𝔪 ≤ B ∧ a ≤ B :=
    fun a ha haK => by
      have h1 : a * Real.log 𝔪 ^ 4 ≤ B :=
        (mul_le_mul_of_nonneg_right haK (by positivity)).trans hKB
      exact ⟨h1, (mul_le_mul_of_nonneg_left hΛ14 ha).trans h1,
        (le_mul_of_one_le_right ha hΛ4).trans h1⟩
  have hK1 := (hKs _ hDL.le (by rw [hK]; linarith)).1
  have hK2 := (hKs 120 (by norm_num) (by rw [hK]; linarith)).2.2
  have hK3 := (hKs (4 * C₂ + 10) (by linarith) (by rw [hK]; linarith)).2.2
  have hK4 := (hKs (8 * (L₀ * cT)) (by linarith) (by rw [hK]; linarith)).2.2
  have hK5 := (hKs (5 * L₀) (by linarith) (by rw [hK]; linarith)).2.2
  have hK6 := (hKs (C * CY) hCCY.le (by rw [hK]; linarith)).1
  have hK7 := (hKs (4 * CY) (by linarith) (by rw [hK]; linarith)).2
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have h𝔪V : 𝔪 ≤ V := (le_self_pow₀ h𝔪1 (by norm_num)).trans hV64
  have hBi : ∀ i : ℕ, i ≤ 16 → B ^ i ≤ 𝔪 := fun i hi =>
    (pow_le_pow_right₀ hB1 hi).trans hB16
  have hB𝔪 : B ≤ 𝔪 := by simpa using hBi 1 (by norm_num)
  have hV0 : 0 < V := by linarith
  have hYB : 4 * Y ≤ B := by linarith [hK7.1]
  refine ⟨⟨hK1, hK2, hK3, hK4, hK7.2⟩, ⟨hYB, ?_, ?_, hB𝔪.trans h𝔪V, h𝔪V⟩, ?_⟩
  · refine (pow_le_pow_left₀ hY0.le (by linarith : Y ≤ B) 2).trans ?_
    exact (hBi 2 (by norm_num)).trans h𝔪V
  · have h1 : 4 * CY ^ 2 ≤ B ^ 2 := by nlinarith [hK7.2]
    have h2 := h1.trans (hBi 2 (by norm_num))
    calc 4 * CY ^ 2 * 𝔪 ^ 61 ≤ 𝔪 * 𝔪 ^ 61 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 𝔪 ^ 62 := by ring
      _ ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪1 (by norm_num)
      _ ≤ V := hV64
  have hM0 : 0 < M := by rw [hM]; positivity
  have hMi : 1 / M = Y / 𝔪 := by rw [hM]; field_simp
  have hκ₀0 : 0 ≤ κ₀ := by rw [hκ₀]; positivity
  have hκ₀7 : κ₀ ≤ 1 / B ^ 7 := by
    have h1 : κ₀ ^ 2 ≤ (1 / B ^ 7) ^ 2 := by
      have e1 : κ₀ ^ 2 = C ^ 2 * Real.log 𝔪 ^ 4 * (Y / 𝔪) := by
        rw [hκ₀, div_pow, Real.sq_sqrt hM0.le, ← hMi]
        ring
      have h2 : C ^ 2 * Real.log 𝔪 ^ 4 * Y ≤ B ^ 2 := by
        calc C ^ 2 * Real.log 𝔪 ^ 4 * Y ≤ C ^ 2 * Real.log 𝔪 ^ 4 * (CY * Real.log 𝔪) :=
              mul_le_mul_of_nonneg_left hY' (by positivity)
          _ ≤ C ^ 2 * Real.log 𝔪 ^ 4 * (CY * CY * Real.log 𝔪 ^ 4) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have h3 : CY ≤ CY * CY := le_mul_of_one_le_left (by linarith) hCY
              exact mul_le_mul h3 hΛ14 (by linarith) (by positivity)
          _ = (C * CY * Real.log 𝔪 ^ 4) ^ 2 := by ring
          _ ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hK6 2
      rw [e1, ← mul_div_assoc, div_pow, one_pow, div_le_div_iff₀ h𝔪0 (by positivity), one_mul]
      calc C ^ 2 * Real.log 𝔪 ^ 4 * Y * (B ^ 7) ^ 2 ≤ B ^ 2 * (B ^ 7) ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = B ^ 16 := by ring
        _ ≤ 𝔪 := hB16
    exact (pow_le_pow_iff_left₀ hκ₀0 (by positivity) two_ne_zero).1 h1
  have hB2 : 1 / B ^ 7 ≤ 1 / B ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB1 (by norm_num))
  have hB17 : 1 / B ^ 7 ≤ 1 / B :=
    one_div_le_one_div_of_le hB0 (le_self_pow₀ hB1 (by norm_num))
  have hBle : 1 / B ≤ 1 / 120 := one_div_le_one_div_of_le (by norm_num) hK2
  have hVi : 1 / V ≤ 1 / B ^ 2 :=
    one_div_le_one_div_of_le (by positivity) ((hBi 2 (by norm_num)).trans h𝔪V)
  have hVi0 : 0 < 1 / V := by positivity
  refine ⟨hκ₀0, by linarith, ?_, fun T hT => ?_⟩
  · have h1 : 3 / 2 * κ₀ + 1 / V ≤ 5 / 2 * (1 / B ^ 2) := by linarith
    calc 2 * L₀ * (3 / 2 * κ₀ + 1 / V) ≤ 2 * L₀ * (5 / 2 * (1 / B ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 5 * L₀ * (1 / B ^ 2) := by ring
      _ ≤ B * (1 / B ^ 2) := mul_le_mul_of_nonneg_right hK5 (by positivity)
      _ = 1 / B := by field_simp
  · obtain ⟨U, hU⟩ : ∃ U, U = B ^ 2 * Real.log 𝔪 / 𝔪 := ⟨_, rfl⟩
    have hU1 : 1 / V ≤ U := by
      rw [hU]
      have h1 : 1 / V ≤ 1 / 𝔪 := one_div_le_one_div_of_le h𝔪0 h𝔪V
      refine h1.trans (div_le_div_of_nonneg_right ?_ h𝔪0.le)
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB1) hΛ
    have hcvU : C / M * B ^ 2 + 1 / V ≤ (C * CY + 1) * U := by
      have h1 : C / M * B ^ 2 ≤ C * CY * U := by
        rw [hU, div_eq_mul_one_div, hMi]
        calc C * (Y / 𝔪) * B ^ 2 ≤ C * (CY * Real.log 𝔪 / 𝔪) * B ^ 2 := by gcongr
          _ = C * CY * (B ^ 2 * Real.log 𝔪 / 𝔪) := by ring
      linarith
    have h4 : 4 * (1 / V) * (1 / B) ≤ 4 * U := by
      have h5 : 4 * (1 / V) * (1 / B) ≤ 4 * (1 / V) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h6 : T * (C / M * B ^ 2 + 1 / V) ≤ 2 * L₀ * ((C * CY + 1) * U) :=
      mul_le_mul hT hcvU (by positivity) (by positivity)
    have e1 : L₁ * B ^ 2 * Real.log 𝔪 / 𝔪 = L₁ * U := by rw [hU]; ring
    rw [e1, hL₁]
    linarith

end Scalar

/-! ### Bounded increments of a process on the grid -/

section Increments

variable {ι : Type*} {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The increment of `f` over step `i` from node `k₀`, zero off the box of the draw and cut off at
`±b`. -/
def stageDir_inc (k₀ : ℕ) (box : ℕ → Set (ι → ℝ)) (b : ℝ) (f : ℕ → GridSpace ι n Ωs → ℝ) (i : ℕ) :
    GridSpace ι n Ωs → ℝ :=
  {ω | drawAt ω (k₀ + i) ∈ box i}.indicator fun ω => max (-b) (min b (f (i + 1) ω - f i ω))

variable [∀ k, MeasurableSpace (Ωs k)] [Fintype ι]

/-- The cut-off increments of an adapted process: the maximal bound of the compensated sums, and
the increment of the process at a step whose draw is in the box, where the cut-off is inactive and
the second moment is at most `c`. -/
private theorem sd_proc (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (s₀ : ∀ k, Ωs k) {k₀ r : ℕ} (hn : k₀ + r ≤ n) {box : ℕ → Set (ι → ℝ)}
    (hbox : ∀ i, MeasurableSet (box i)) {b : ℝ} (hb : 0 ≤ b) (f : ℕ → GridSpace ι n Ωs → ℝ)
    (hf : ∀ i ≤ r, Measurable[gridPast (k₀ + i)] (f i))
    (hinv : ∀ i < r, ∀ ω, f (i + 1) (stageEst_put s₀ (k₀ + i) ω (drawAt ω (k₀ + i))) = f (i + 1) ω)
    (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i) {x : ℝ} (hx : 0 ≤ x) :
    (∀ E : Set (GridSpace ι n Ωs), MeasurableSet[gridPast k₀] E →
      (gridMeasure P).real
          (E ∩ {ω | ∃ i ≤ r, x ≤ |stageDir_M s₀ k₀ (stageDir_inc k₀ box b f) c ω i|}) ≤
        2 * Real.exp (-x ^ 2 / (2 * ((∑ i ∈ Finset.range r, c i) + 4 * b * x))) *
          (gridMeasure P).real E) ∧
    ∀ ω, ∀ i < r, drawAt ω (k₀ + i) ∈ box i →
      (∀ w ∈ box i, |f (i + 1) (stageEst_put s₀ (k₀ + i) ω w) - f i ω| ≤ b) →
      ∫ w, (box i).indicator (fun w => (f (i + 1) (stageEst_put s₀ (k₀ + i) ω w) - f i ω) ^ 2) w
        ∂stdGauss ι ≤ c i →
      f (i + 1) ω = f i ω + (stageDir_M s₀ k₀ (stageDir_inc k₀ box b f) c ω (i + 1) -
          stageDir_M s₀ k₀ (stageDir_inc k₀ box b f) c ω i) +
        ∫ w, (box i).indicator (fun w => f (i + 1) (stageEst_put s₀ (k₀ + i) ω w) - f i ω) w
          ∂stdGauss ι := by
  have hprob := sd_grid_prob (ι := ι) P
  have hfp : ∀ i ≤ r, ∀ ω w, f i (stageEst_put s₀ (k₀ + i) ω w) = f i ω := fun i hi ω w =>
    sd_agree s₀ (hf i hi) ω w
  have hdp : ∀ i < r, ∀ (ω : GridSpace ι n Ωs) w,
      drawAt (stageEst_put s₀ (k₀ + i) ω w) (k₀ + i) = w := fun i hi ω w =>
    sd_put_draw s₀ (show k₀ + i < n by omega) ω w
  constructor
  · intro E hE
    have h := sd_max P s₀ hn (stageDir_inc k₀ box b f) c (B := b) (fun i hi => ?_)
      (fun i hi ω => ?_) (fun i hi ω => ?_) hb hc hE hx
    · have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top _ _)) h
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    · have h1 := sd_draw_meas (ι := ι) (Ωs := Ωs) (k₀ + i)
      have h2 := hf (i + 1) hi
      have h3 := (hf i hi.le).mono (gridPast_mono (show k₀ + i ≤ k₀ + (i + 1) by omega)) le_rfl
      let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + (i + 1))
      exact Measurable.indicator (measurable_const.max (measurable_const.min (h2.sub h3)))
        (h1 (hbox i))
    · unfold stageDir_inc
      by_cases h : drawAt ω (k₀ + i) ∈ box i
      · rw [Set.indicator_of_mem (show ω ∈ {ω | drawAt ω (k₀ + i) ∈ box i} from h),
          Set.indicator_of_mem (show _ ∈ {ω | drawAt ω (k₀ + i) ∈ box i} by
            rw [Set.mem_ofPred_eq, hdp i hi]; exact h), hinv i hi, hfp i hi.le]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | drawAt ω (k₀ + i) ∈ box i} from h),
          Set.indicator_of_notMem (show _ ∉ {ω | drawAt ω (k₀ + i) ∈ box i} by
            rw [Set.mem_ofPred_eq, hdp i hi]; exact h)]
    · unfold stageDir_inc
      by_cases h : ω ∈ {ω | drawAt ω (k₀ + i) ∈ box i}
      · rw [Set.indicator_of_mem h, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      · rw [Set.indicator_of_notMem h, abs_zero]
        exact hb
  · intro ω i hi hd hbd hc2
    have hcut : ∀ y : ℝ, |y| ≤ b → max (-b) (min b y) = y := fun y hy => by
      rw [min_eq_right (abs_le.1 hy).2, max_eq_right (abs_le.1 hy).1]
    have hput : ∀ w, stageDir_inc k₀ box b f i (stageEst_put s₀ (k₀ + i) ω w) =
        (box i).indicator (fun w => f (i + 1) (stageEst_put s₀ (k₀ + i) ω w) - f i ω) w := by
      intro w
      unfold stageDir_inc
      by_cases h : w ∈ box i
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show _ ∈ {ω | drawAt ω (k₀ + i) ∈ box i}
          by rw [Set.mem_ofPred_eq, hdp i hi]; exact h), hfp i hi.le, hcut _ (hbd w h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem
          (show _ ∉ {ω | drawAt ω (k₀ + i) ∈ box i} by rw [Set.mem_ofPred_eq, hdp i hi]; exact h)]
    have hself : stageDir_inc k₀ box b f i ω = f (i + 1) ω - f i ω := by
      unfold stageDir_inc
      have h := hbd _ hd
      rw [hinv i hi] at h
      rw [Set.indicator_of_mem (show ω ∈ {ω | drawAt ω (k₀ + i) ∈ box i} from hd), hcut _ h]
    have hsq : ∀ w, stageDir_inc k₀ box b f i (stageEst_put s₀ (k₀ + i) ω w) ^ 2 =
        (box i).indicator (fun w => (f (i + 1) (stageEst_put s₀ (k₀ + i) ω w) - f i ω) ^ 2) w := by
      intro w
      rw [hput]
      by_cases h : w ∈ box i
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_pow two_ne_zero]
    have hM : stageDir_M s₀ k₀ (stageDir_inc k₀ box b f) c ω (i + 1) -
        stageDir_M s₀ k₀ (stageDir_inc k₀ box b f) c ω i = stageDir_inc k₀ box b f i ω -
          ∫ w, stageDir_inc k₀ box b f i (stageEst_put s₀ (k₀ + i) ω w) ∂stdGauss ι := by
      unfold stageDir_M
      rw [Finset.sum_range_succ, add_sub_cancel_left, Set.indicator_of_mem]
      rw [Set.mem_ofPred_eq]
      simpa only [hsq] using hc2
    rw [hM, hself]
    simp only [hput]
    ring

end Increments

/-! ### The estimate -/

section Main

/-- `A_v` and `F_v` are measurable in the state and the source. -/
private theorem sd_form_meas {Ω : Type*} [MeasurableSpace Ω] {D : Ω → RespData l}
    {S : Ω → Matrix (Site l) (Fin kk) ℝ} {β m : ℝ} (hβ : ∀ ω, (D ω).β = β) (hm : ∀ ω, (D ω).m = m)
    (hG : Measurable fun ω => (D ω).G) (hν : Measurable fun ω => (D ω).ν) (hS : Measurable S)
    (v : Fin kk → ℝ) : (Measurable fun ω => Rq (D ω) (colVec (S ω) v)) ∧
      Measurable fun ω => Fq (D ω) (colVec (S ω) v) := by
  have hg : ∀ x z, Measurable fun ω => (D ω).G x z := fun x z => hG.eval_matrix
  have hs : ∀ x z, Measurable fun ω => S ω x z := fun x z => hS.eval_matrix
  have hy : ∀ x, Measurable fun ω => (D ω).y x := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
  have hU : ∀ x, Measurable fun ω => ‖((Rmat (D ω) * (D ω).G) *ᵥ colVec (S ω) v) x‖ := fun x => by
    have e : ∀ ω, ((Rmat (D ω) * (D ω).G) *ᵥ colVec (S ω) v) x =
        ((Real.sqrt (β * (D ω).y x) : ℝ) : ℂ) *
          ∑ z, (D ω).G x z * ((∑ j, S ω z j * v j : ℝ) : ℂ) := fun ω => by
      rw [← mulVec_mulVec, Rmat, mulVec_diagonal, hβ]
      rfl
    simp only [e]
    exact ((Complex.measurable_ofReal.comp (((hy x).const_mul β).sqrt)).mul
      (Finset.measurable_sum _ fun z _ => (hg x z).mul (Complex.measurable_ofReal.comp
        (Finset.measurable_sum _ fun j _ => (hs z j).mul_const _)))).norm
  constructor
  · exact Finset.measurable_sum _ fun x _ => (hU x).pow_const 2
  · refine Finset.measurable_sum _ fun x _ => ((hU x).pow_const 4).div ?_
    simp only [RespData.mass, RespData.h, hβ, hm]
    exact ((hy x).pow_const 2).const_mul _

/-- The bounds on a net and on the draws give (26.8) [low:B:8]; the failure is (26.7)
[low:B:7]. -/
private theorem sd_estimate : StageDirStmt := by
  intro Cst hC
  obtain ⟨C, hC1, hrates⟩ := dir_rates Cst hC
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 9 / 4 * C ^ 2 + 1 := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hC0 : 0 < C := by linarith
  refine ⟨2 * C₂ + 6, by linarith, ?_⟩
  intro CY Ab B₀ aρ L₀ DS hCY hAb hB₀ haρ hL₀ hDS
  obtain ⟨Ag₀, m₁, hnode⟩ := sd_node Cst CY B₀ aρ hC hCY hB₀ haρ
  obtain ⟨cT, hcT, htail⟩ := sd_tail
  obtain ⟨L₁, hL₁⟩ : ∃ L₁, L₁ = 2 * L₀ * (C * CY) + 2 * L₀ + 4 := ⟨_, rfl⟩
  have hLC : 0 < L₀ * (C * CY) := by positivity
  have hL₁1 : 1 ≤ L₁ := by rw [hL₁]; linarith
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * (3 + DS) * L₁ + 120 + (4 * C₂ + 10) + 8 * (L₀ * cT) + 5 * L₀ +
    C * CY + 4 * CY := ⟨_, rfl⟩
  obtain ⟨m₂, hsize⟩ := sd_size K hAb
  refine ⟨max Ag₀ (DS + 2), max m₁ m₂, ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr κ c hΦ hV kk j q f Hist hkk hkk' hj hq hf hf' hHist ρ ds
    r hH
  obtain ⟨h𝔟, h𝔟𝔪, h𝔪𝔟, -, hl, hl', hE, hY, hY', -, hmesh, hk, hkN, -, hkT, hlen⟩ := hfr
  obtain ⟨h𝔪e, hsz⟩ := hsize 𝔪 ((le_max_right _ _).trans h𝔪)
  obtain ⟨hKB, hB16⟩ := hsz 𝔟 h𝔟 h𝔟𝔪 h𝔪𝔟
  have h𝔪1 : 1 ≤ 𝔪 := (Real.one_le_exp zero_le_one).trans h𝔪e
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hΛ : 1 ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h𝔪0).2 h𝔪e
  obtain ⟨B, hB⟩ : ∃ B, B = 𝔟 ^ alExp := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; exact Real.rpow_pos_of_pos h𝔟 _
  have hBx : 𝔟 ^ (-alExp) = 1 / B := by rw [hB, Real.rpow_neg h𝔟.le, one_div]
  have hB9 : 𝔟 ^ (-(9e-6 : ℝ)) = 1 / B ^ 9 := by
    rw [hB, ← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le, one_div, ← Real.rpow_neg h𝔟.le]
    congr 1
    norm_num [alExp]
  rw [← hB] at hKB hB16 hf'
  -- the volume
  obtain ⟨V, hVdef⟩ : ∃ V, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have hV64 : 𝔪 ^ 64 ≤ V := by
    rw [hVdef, show 𝔪 ^ 64 = (𝔪 ^ 32) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hl 2
  have hY0 : 0 < m.im := lt_of_lt_of_le (by positivity) hY
  obtain ⟨M, hM⟩ : ∃ M, M = 1 / (1 / 𝔪 * m.im) := ⟨_, rfl⟩
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀, κ₀ = C * Real.log 𝔪 ^ 2 / Real.sqrt M := ⟨_, rfl⟩
  obtain ⟨⟨hK1, hK2, hK3, hK4, hK7⟩, ⟨hYB, hY2, hbig, hBV, h𝔪V⟩, hκ₀0, hκ₀7, hκ₁x, hSle'⟩ :=
    sd_consts hC1 hCY hL₀ hcT hC₂0 hDS hL₁ hK h𝔪1 hΛ hKB hB16 hY0 hY' hV64 hM hκ₀
  have hB1 : 1 ≤ B := by linarith
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hmesh1 : g.mesh ≤ V ^ (-Ag₀) := by
    rw [hVdef] at hV1 ⊢
    exact hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _)))
  have hmesh2 : g.mesh ≤ V ^ (-(DS + 2)) := by
    rw [hVdef] at hV1 ⊢
    exact hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_right _ _)))
  have hmesh3 : g.mesh ≤ 1 := hmesh2.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  -- the stage
  have hkj : k (j + 1) ≤ k N := hk.monotone hj
  have hkjn : k (j + 1) ≤ n := hkj.trans hkN
  have hkjj : k j < k (j + 1) := hk (Nat.lt_add_one j)
  have hkr : k j + r = k (j + 1) := by omega
  have hprob := sd_grid_prob (ι := Site l) P
  let s₀ : ∀ k, Ωs k := fun k => (nonempty_of_isProbabilityMeasure (P k)).some
  have hsE : ∀ j ω, (stageCorrE' c j ω).IsSymm := fun j ω => stageCorrE'_isSymm c j ω
  have hmE : ∀ j, Measurable[gridPast (k j)] (stageCorrE' c j) := fun j =>
    stageCorrE'_measurable k c hΦ hV j
  let st := stageEst_st E 𝔪 𝔟 ρ m g (stageCorrE' c) k j
  have hds : ∀ ω, ∀ i ≤ r, ds ω i = st ω i := fun ω i hi =>
    sd_stageDs E 𝔪 𝔟 ρ m g c hk ω hi
  let δ : ℕ → ℝ := fun i => gridTime g (k j + i + 1) - gridTime g (k j + i)
  let t : ℕ → ℝ := fun i => gridTime g (k j + i) - gridTime g (k j)
  let box : ℕ → Set (Site l → ℝ) := fun i =>
    gaussFreezeSet (g.stepVarN (1 / 𝔪) (k j + i) ^ (-(1 / 12) : ℝ))
  have hbox : ∀ i, MeasurableSet (box i) := fun i => sd_freezeSet_meas _
  have hδ0 : ∀ i, 0 ≤ δ i := fun i => sub_nonneg.2 (bgm_time_mono g (by omega))
  have hδm : ∀ i, δ i ≤ g.mesh := fun i => bgm_step_le_mesh g _
  have hsum : ∑ i ∈ Finset.range r, δ i = t r := by
    have h := Finset.sum_range_sub (fun i => gridTime g (k j + i)) r
    simp only [Nat.add_zero] at h
    exact h
  have htr : t r ≤ 2 * L₀ := by
    have := (hlen j hj).2
    simp only [t, hkr]
    exact this
  have htm : ∀ i ≤ r, t i ≤ 2 * L₀ := fun i hi => le_trans
    (sub_le_sub_right (bgm_time_mono g (by omega)) _) htr
  -- the rates
  have hM0 : 0 < M := by rw [hM]; positivity
  have hstm : ∀ ω i, (st ω i).m = M := fun ω i => hM.symm ▸ rfl
  have hBle : 1 / B ≤ 1 / 120 := one_div_le_one_div_of_le (by norm_num) hK2
  have hVi0 : 0 < 1 / V := by positivity
  have hVi1 : 1 / V ≤ 1 := (div_le_one hV0).2 hV1
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁, κ₁ = 3 / 2 * κ₀ + 1 / V := ⟨_, rfl⟩
  have hκ₁0 : 0 ≤ κ₁ := by rw [hκ₁]; positivity
  rw [← hκ₁] at hκ₁x
  obtain ⟨cv, hcv⟩ : ∃ cv, cv = C / M * B ^ 2 + 1 / V := ⟨_, rfl⟩
  have hcv0 : 0 ≤ cv := by rw [hcv]; positivity
  have hci0 : ∀ i, 0 ≤ δ i * cv := fun i => mul_nonneg (hδ0 i) hcv0
  obtain ⟨S, hS⟩ : ∃ S, S = (∑ i ∈ Finset.range r, δ i * cv) + 4 * (1 / V) * (1 / B) := ⟨_, rfl⟩
  have hS0 : 0 < S := by
    rw [hS]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hci0 i) (by positivity)
  have hSle : S ≤ L₁ * B ^ 2 * Real.log 𝔪 / 𝔪 := by
    rw [hS, ← Finset.sum_mul, hsum, hcv]
    exact hSle' (t r) htr
  -- the net
  have hη0 : (0 : ℝ) < 1 / (20 * B) := by positivity
  have hη1 : 1 / (20 * B) ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨Net, hNc, hN1, hN⟩ := sd_net kk hη0 (hη1.trans (by norm_num))
  have hNc' : (Net.card : ℝ) ≤ (120 * B) ^ kk := by
    refine hNc.trans_eq ?_
    congr 1
    field_simp
    norm_num
  -- the forms along the stage
  let A : EuclideanSpace ℝ (Fin kk) → ℕ → GridSpace (Site l) n Ωs → ℝ := fun y i ω =>
    Rq (st ω i) (colVec (q ω).1 y)
  let F : EuclideanSpace ℝ (Fin kk) → ℕ → GridSpace (Site l) n Ωs → ℝ := fun y i ω =>
    Fq (st ω i) (colVec (q ω).1 y)
  have hqi : ∀ i, Measurable[gridPast (k j + i)] q := fun i =>
    hq.mono (gridPast_mono (by omega)) le_rfl
  have hAFm : ∀ y, ∀ i ≤ r, Measurable[gridPast (k j + i)] (A y i) ∧
      Measurable[gridPast (k j + i)] (F y i) := fun y i hi => by
    have h1 := sd_st_meas E 𝔪 𝔟 ρ m g j hk hsE hmE hi
    have h2 := hqi i
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j + i)
    exact sd_form_meas (β := m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k j + i))) (fun _ => rfl)
      (m := 1 / (1 / 𝔪 * m.im)) (fun _ => rfl) h1.2.1 h1.2.2 h2.fst y
  have hinv : ∀ i < r, ∀ ω, st (stageEst_put s₀ (k j + i) ω (drawAt ω (k j + i))) (i + 1) =
      st ω (i + 1) := fun i hi ω =>
    sd_st_inv E 𝔪 𝔟 ρ m g j s₀ hk hsE hmE hY0.ne' hi (by omega) ω
  have hqput : ∀ i ω w, q (stageEst_put s₀ (k j + i) ω w) = q ω := fun i ω w =>
    Prod.ext (sd_agree s₀ (hqi i).fst ω w) (sd_agree s₀ (hqi i).snd ω w)
  have hprocA := fun y => sd_proc P s₀ (k₀ := k j) (r := r) (by omega) hbox hVi0.le (A y)
    (fun i hi => (hAFm y i hi).1) (fun i hi ω => by simp only [A, hinv i hi, hqput])
    (fun i => δ i * cv) hci0 (x := 1 / B) (by positivity)
  have hprocF := fun y => sd_proc P s₀ (k₀ := k j) (r := r) (by omega) hbox hVi0.le (F y)
    (fun i hi => (hAFm y i hi).2) (fun i hi ω => by simp only [F, hinv i hi, hqput])
    (fun i => δ i * cv) hci0 (x := 1 / B) (by positivity)
  rw [← hS] at hprocA hprocF
  let MA : EuclideanSpace ℝ (Fin kk) → GridSpace (Site l) n Ωs → ℕ → ℝ := fun y =>
    stageDir_M s₀ (k j) (stageDir_inc (k j) box (1 / V) (A y)) fun i => δ i * cv
  let MF : EuclideanSpace ℝ (Fin kk) → GridSpace (Site l) n Ωs → ℕ → ℝ := fun y =>
    stageDir_M s₀ (k j) (stageDir_inc (k j) box (1 / V) (F y)) fun i => δ i * cv
  -- the test off the failure of the martingales and the draws
  have hgood : ∀ ω ∈ Hist, (∀ i ≤ r, EndState (ds ω i) Cst 𝔪 𝔟) →
      (∀ i < r, drawAt ω (k j + i) ∈ box i) → (∀ y ∈ Net, ∀ i ≤ r, |MA y ω i| ≤ 1 / B) →
      (∀ y ∈ Net, ∀ i ≤ r, |MF y ω i| ≤ 1 / B) →
      dirTest 𝔟 (2 * C₂ + 6) f (ds ω) (fun i => gridTime g (k j + i) - gridTime g (k j)) (q ω)
        r := by
    intro ω hω hst hdr hMA hMF
    obtain ⟨hPo, hqq, hgr, hfour, hSn⟩ := hH ω hω
    rw [hds ω 0 (Nat.zero_le _)] at hgr hfour
    have hst' : ∀ i ≤ r, EndState (st ω i) Cst 𝔪 𝔟 := fun i hi => hds ω i hi ▸ hst i hi
    have hmass : ∀ i ≤ r, ∀ a, 0 ≤ (st ω i).mass a := fun i hi a =>
      mul_nonneg (div_nonneg (hst' i hi).1.2.1.le (hst' i hi).1.1.le) (sq_nonneg _)
    have hnet : ∀ y ∈ Net, ∀ i ≤ r, |A y i ω - ∑ j, ((q ω).2 *ᵥ y) j ^ 2| ≤ 2 * (1 / B) ∧
        F y i ω ≤ Real.exp (-(t i / 2)) * f + (2 * C₂ + 5) := by
      intro y hy
      have hy2 : ∑ j, y j ^ 2 ≤ 1 := by
        have h1 := EuclideanSpace.norm_sq_eq y
        have h2 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hN1 y hy)
        rw [h1] at h2
        simpa only [Real.norm_eq_abs, sq_abs] using h2
      have hp1 : ∑ j, ((q ω).2 *ᵥ y) j ^ 2 ≤ 1 := (sd_contract hPo y).trans hy2
      have hp0 : 0 ≤ ∑ j, ((q ω).2 *ᵥ y) j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hSy : ∑ x, ((q ω).1 *ᵥ y) x ^ 2 ≤ 𝔪 :=
        (hSn y).trans (mul_le_of_le_one_right h𝔪0.le hy2)
      have hA00 : A y 0 ω = ∑ j, ((q ω).2 *ᵥ y) j ^ 2 := by
        have h0 := hst' 0 (Nat.zero_le _)
        exact sd_start (fun x => mul_nonneg h0.1.2.1.le (h0.1.2.2.1 x).le)
          (sd_ward (sd_base_sym m j hsE ω) hY0 (sd_root_of hY0 h0.1)) hPo hgr y
      have hF00 : F y 0 ω ≤ f :=
        (hfour y).trans (mul_le_of_le_one_right hf (pow_le_one₀ hp0 hp1))
      refine sd_rec (r := r) (A := fun i => A y i ω) (F := fun i => F y i ω) (MA := MA y ω)
        (MF := MF y ω)
        (mA := fun i => ∫ w, (box i).indicator (fun w =>
          A y (i + 1) (stageEst_put s₀ (k j + i) ω w) - A y i ω) w ∂stdGauss (Site l))
        (mF := fun i => ∫ w, (box i).indicator (fun w =>
          F y (i + 1) (stageEst_put s₀ (k j + i) ω w) - F y i ω) w ∂stdGauss (Site l))
        (δ := δ) (t := t) (B := B) (κ := κ₁) (T := 2 * L₀)
        rfl rfl (hMA y hy) (hMF y hy) hA00 hp1 hF00
        (fun i hi => sd_Fq_nonneg (hmass i hi) _) (sub_self _)
        (fun i => by simp only [t, δ, ← add_assoc]; ring)
        (fun i => ⟨hδ0 i, (hδm i).trans hmesh3⟩) htm hκ₁0 hκ₁x (by linarith) hC₂0 hf' hK3 ?_
      intro i hi hA32 hFB
      have hsti := hst' i hi.le
      have hF0 : 0 ≤ F y i ω := sd_Fq_nonneg (hmass i hi.le) _
      obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := hnode 𝔪 ((le_max_left _ _).trans h𝔪) l kk E 𝔟 V m n Ωs g
        (stageCorrE' c) k j q s₀ hVdef h𝔪1 h𝔟 h𝔟𝔪 hl hl' hE hY hY' (by linarith) (by linarith) hY2
        (by linarith [hK7]) h𝔪V hbig hmesh1 hk hkjn ((bgm_time_mono g hkj).trans_eq hkT) hsE hmE
        hq i hi ω y hSy hsti
      obtain ⟨hr1, hr2, hr3, hr4⟩ := hrates l (st ω i) 𝔪 𝔟 ((q ω).1 *ᵥ y) h𝔪e hsti
      change |rateA (st ω i) (realVec ((q ω).1 *ᵥ y))| ≤ _ * A y i ω at hr1
      change brA (st ω i) (realVec ((q ω).1 *ᵥ y)) ≤ _ * F y i ω at hr2
      change rateF (st ω i) (realVec ((q ω).1 *ᵥ y)) ≤ -F y i ω + _ * Real.sqrt (F y i ω) *
        A y i ω + _ * F y i ω ^ (3 / 4 : ℝ) * Real.sqrt (A y i ω) at hr3
      change brF (st ω i) (realVec ((q ω).1 *ᵥ y)) ≤ _ * F y i ω ^ 2 at hr4
      rw [hstm, ← hκ₀] at hr1 hr3
      rw [hstm] at hr2 hr4
      have hCM : 0 ≤ C / M := by positivity
      have hF2 : F y i ω ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hF0 hFB 2
      have hF1 : F y i ω ≤ B ^ 2 := hFB.trans (le_self_pow₀ hB1 two_ne_zero)
      have hsec : ∀ I R : ℝ, |I - δ i * R| ≤ δ i * (1 / V) → R ≤ C / M * B ^ 2 → I ≤ δ i * cv :=
        fun I R h1 h2 => by
          have h3 := (abs_le.1 h1).2
          have h4 := mul_le_mul_of_nonneg_left h2 (hδ0 i)
          rw [hcv, mul_add]
          linarith
      refine ⟨⟨(hprocA y).2 ω i hi (hdr i hi) (fun w hw => (hn1 w hw).1)
        (hsec _ _ hn3 (hr2.trans (mul_le_mul_of_nonneg_left hF1 hCM))), ?_⟩,
        (hprocF y).2 ω i hi (hdr i hi) (fun w hw => (hn1 w hw).2)
        (hsec _ _ hn5 (hr4.trans (mul_le_mul_of_nonneg_left hF2 hCM))), ?_⟩
      · have h1 : |rateA (st ω i) (realVec ((q ω).1 *ᵥ y))| ≤ 3 / 2 * κ₀ :=
          hr1.trans ((mul_le_mul_of_nonneg_left hA32 hκ₀0).trans_eq (mul_comm _ _))
        have h2 := mul_le_mul_of_nonneg_left h1 (hδ0 i)
        have h3 := abs_sub_abs_le_abs_sub (∫ w, (box i).indicator (fun w =>
          A y (i + 1) (stageEst_put s₀ (k j + i) ω w) - A y i ω) w ∂stdGauss (Site l))
          (δ i * rateA (st ω i) (realVec ((q ω).1 *ᵥ y)))
        rw [abs_mul, abs_of_nonneg (hδ0 i)] at h3
        have h4 := h3.trans hn2
        rw [hκ₁, mul_add]
        linarith
      · have h1 := sd_young hA32 hF0 hC0.le hκ₀7 hr3
        rw [← hC₂] at h1
        have h2 := (abs_le.1 hn4).2
        have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 hVi1) (hδ0 i)
        rw [mul_add] at h3
        linarith
    intro i hi
    have ht0 : 0 ≤ t i := sub_nonneg.2 (bgm_time_mono g (by omega))
    have hef : 0 ≤ Real.exp (-(t i / 2)) * f := mul_nonneg (Real.exp_pos _).le hf
    have hef1 : Real.exp (-(t i / 2)) * f ≤ f :=
      mul_le_of_le_one_left hf (Real.exp_le_one_iff.2 (by linarith))
    obtain ⟨h1, h2⟩ := sd_sphere (hmass i hi) hPo hqq hη0 hη1 Net hN1 hN
      (a := 2 * (1 / B)) (f := Real.exp (-(t i / 2)) * f + (2 * C₂ + 5)) (by positivity)
      (by linarith) (by
        have h3 : Real.exp (-(t i / 2)) * f + (2 * C₂ + 5) ≤ B := by linarith
        have h4 : 8 * (1 / (20 * B)) * B = 2 / 5 := by field_simp; norm_num
        have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8 * (1 / (20 * B)) by positivity)
        linarith) (fun y hy => (hnet y hy i hi).1) (fun y hy => (hnet y hy i hi).2)
    rw [hds ω i hi, hBx]
    refine ⟨fun v => (h1 v).trans_eq (by ring), fun v => (h2 v).trans_eq ?_⟩
    simp only [t]
    ring
  -- the failure
  have hτ : ∀ i < r, (stdGauss (Site l)).real (box i)ᶜ ≤ cT * V ^ (-(DS + 1)) * δ i := by
    intro i hi
    obtain ⟨hv, hlt⟩ := sd_time g (1 / 𝔪) (show k j + i < n by omega)
    have hvpos : 0 < g.stepVarN (1 / 𝔪) (k j + i) := by
      rw [hv, sub_pos]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) (by positivity)
    refine (htail (Site l) _ hvpos).trans ?_
    rw [bgm_card, ← hVdef]
    have hvδ : g.stepVarN (1 / 𝔪) (k j + i) ≤ δ i := by
      refine (bgm_stepVar_le g (by positivity) _).2.trans (mul_le_of_le_one_left (hδ0 i) ?_)
      rw [div_le_iff₀ h𝔪0]
      linarith
    generalize g.stepVarN (1 / 𝔪) (k j + i) = v at hvpos hvδ
    have h1 : v ^ 2 ≤ V ^ (-(DS + 2)) * δ i := by
      rw [sq]
      exact mul_le_mul ((hvδ.trans (hδm i)).trans hmesh2) hvδ hvpos.le
        (Real.rpow_nonneg hV0.le _)
    have h2 : V * V ^ (-(DS + 2)) = V ^ (-(DS + 1)) := by
      conv_lhs => rw [← Real.rpow_one V, ← Real.rpow_mul hV0.le, one_mul, ← Real.rpow_add hV0]
      congr 1
      ring
    calc V * (cT * v ^ 2) ≤ V * (cT * (V ^ (-(DS + 2)) * δ i)) := by gcongr
      _ = cT * (V * V ^ (-(DS + 2))) * δ i := by ring
      _ = cT * V ^ (-(DS + 1)) * δ i := by rw [h2]
  have hτsum : ∑ i ∈ Finset.range r, cT * V ^ (-(DS + 1)) * δ i ≤ 1 / 2 * 𝔪 ^ (-DS) := by
    rw [← Finset.mul_sum, hsum]
    have h1 : V ^ (-(DS + 1)) = V ^ (-DS) * (1 / V) := by
      rw [neg_add, Real.rpow_add hV0, Real.rpow_neg_one, one_div]
    have h2 : V ^ (-DS) ≤ 𝔪 ^ (-DS) :=
      Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪V (by linarith)
    have h3 : 2 * (L₀ * cT) * (1 / V) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hV0]
      linarith
    have h4 : 0 ≤ V ^ (-DS) := Real.rpow_nonneg hV0.le _
    calc cT * V ^ (-(DS + 1)) * t r ≤ cT * V ^ (-(DS + 1)) * (2 * L₀) :=
          mul_le_mul_of_nonneg_left htr (mul_nonneg hcT.le (Real.rpow_nonneg hV0.le _))
      _ = 2 * (L₀ * cT) * (1 / V) * V ^ (-DS) := by rw [h1]; ring
      _ ≤ 1 / 2 * 𝔪 ^ (-DS) := mul_le_mul h3 h2 h4 (by norm_num)
  have hfail := sd_fail (c := (Net.card : ℝ)) h𝔪1 hΛ hL₁1 hDS.le hK1 hK2 hB16
    (hkk'.trans_eq (by rw [hB9, mul_one_div])) hNc' hS0 hSle
  intro Ev hEv
  obtain ⟨p₁, hp₁⟩ : ∃ p₁, p₁ = 2 * Real.exp (-(1 / B) ^ 2 / (2 * S)) := ⟨_, rfl⟩
  rw [← hp₁] at hprocA hprocF hfail
  obtain ⟨QA, hQA⟩ : ∃ QA : EuclideanSpace ℝ (Fin kk) → Set (GridSpace (Site l) n Ωs),
      QA = fun y => Ev ∩ {ω | ∃ i ≤ r, 1 / B ≤ |MA y ω i|} := ⟨_, rfl⟩
  obtain ⟨QF, hQF⟩ : ∃ QF : EuclideanSpace ℝ (Fin kk) → Set (GridSpace (Site l) n Ωs),
      QF = fun y => Ev ∩ {ω | ∃ i ≤ r, 1 / B ≤ |MF y ω i|} := ⟨_, rfl⟩
  obtain ⟨QD, hQD⟩ : ∃ QD : ℕ → Set (GridSpace (Site l) n Ωs),
      QD = fun i => Ev ∩ {ω | drawAt ω (k j + i) ∈ (box i)ᶜ} := ⟨_, rfl⟩
  have hQA1 : ∀ y, (gridMeasure P).real (QA y) ≤ p₁ * (gridMeasure P).real Ev := fun y => by
    rw [hQA]; exact (hprocA y).1 Ev hEv
  have hQF1 : ∀ y, (gridMeasure P).real (QF y) ≤ p₁ * (gridMeasure P).real Ev := fun y => by
    rw [hQF]; exact (hprocF y).1 Ev hEv
  have hQD1 : ∀ i < r, (gridMeasure P).real (QD i) ≤
      cT * V ^ (-(DS + 1)) * δ i * (gridMeasure P).real Ev := fun i hi => by
    have h := sd_draw_tail P (show k j + i < n by omega) (hbox i).compl
      (gridPast_mono (show k j ≤ k j + i by omega) _ hEv)
    rw [hQD]
    exact h.trans_le (mul_le_mul_of_nonneg_right (hτ i hi) measureReal_nonneg)
  have hsub : Ev ∩ (Hist ∩ {ω | (∀ i ≤ r, EndState (ds ω i) Cst 𝔪 𝔟) ∧
      ¬ dirTest 𝔟 (2 * C₂ + 6) f (ds ω) (fun i => gridTime g (k j + i) - gridTime g (k j)) (q ω)
        r}) ⊆ ((⋃ y ∈ Net, QA y) ∪ ⋃ y ∈ Net, QF y) ∪ ⋃ i ∈ Finset.range r, QD i := by
    rintro ω ⟨hωE, hωH, hω1, hω2⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, hQA, hQF, hQD, Finset.mem_range,
      Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_le, Set.mem_compl_iff, not_not] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    exact hω2 (hgood ω hωH hω1 (fun i hi => h3 i hi hωE)
      (fun y hy i hi => (h1 y hy hωE i hi).le) (fun y hy i hi => (h2 y hy hωE i hi).le))
  have hbound : (gridMeasure P).real (((⋃ y ∈ Net, QA y) ∪ ⋃ y ∈ Net, QF y) ∪
      ⋃ i ∈ Finset.range r, QD i) ≤ 𝔪 ^ (-DS) * (gridMeasure P).real Ev := by
    have h1 : (gridMeasure P).real (⋃ y ∈ Net, QA y) ≤
        Net.card * (p₁ * (gridMeasure P).real Ev) :=
      (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun y _ =>
        hQA1 y).trans_eq (nsmul_eq_mul _ _))
    have h2 : (gridMeasure P).real (⋃ y ∈ Net, QF y) ≤
        Net.card * (p₁ * (gridMeasure P).real Ev) :=
      (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun y _ =>
        hQF1 y).trans_eq (nsmul_eq_mul _ _))
    have h3 : (gridMeasure P).real (⋃ i ∈ Finset.range r, QD i) ≤
        1 / 2 * 𝔪 ^ (-DS) * (gridMeasure P).real Ev := by
      refine ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i hi =>
        hQD1 i (Finset.mem_range.1 hi))).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hτsum measureReal_nonneg
    have h4 := mul_le_mul_of_nonneg_right hfail (measureReal_nonneg (μ := gridMeasure P) (s := Ev))
    have h5 := (measureReal_union_le (μ := gridMeasure P) (⋃ y ∈ Net, QA y) (⋃ y ∈ Net, QF y))
    refine (measureReal_union_le _ _).trans ?_
    linarith
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (measure_ne_top _ Ev),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h𝔪0.le _)]
  exact ENNReal.ofReal_le_ofReal hbound

/-- (26.7) [low:B:7], (26.8) [low:B:8] on one stage, given every past event. -/
theorem stage_dir : StageDirStmt := by
  exact sd_estimate

end Main

end Anderson2D.RLists
