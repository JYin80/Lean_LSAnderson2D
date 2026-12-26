module

public import AndersonEdge.Lists.ListStep
public import AndersonEdge.Lists.ListStart
public import AndersonEdge.Stage.StartTransfer
public import Anderson2D.Grid.Freedman
public import Anderson2D.Source.StageEst
public import Mathlib.Probability.CondVar

/-!
# The test of one list on one stage and on the first piece (§20.2 [sub:closure-4])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump

noncomputable section

namespace AndersonEdge

open Anderson2D.Stage hiding baseData

/-- The test of a source on the states `ds 0, …, ds r` of a stage (§20.2 [sub:closure-4]), with
the cuts at `δ = (log u)^{−4}`: `F` stays below the cap and ends below `F_cap/8`, and the cuts lose
at most `C_sk(log u)^{−4}` directions. -/
def listTest {l : ℕ} [NeZero l] {kk : ℕ} (Cs u 𝔟 : ℝ) (ds : ℕ → RespData l) (q : Src l kk)
    (r : ℕ) : Prop :=
  let P := listRun (Real.log u ^ (-4 : ℤ)) ds q.1 q.2
  (∀ i ≤ r, listF (ds i) (q.1 * P i) ≤ listCap kk 𝔟) ∧
    listF (ds r) (q.1 * P r) ≤ listCap kk 𝔟 / 8 ∧
    (q.2.rank : ℝ) - (P r).rank ≤ Cs * kk * Real.log u ^ (-4 : ℤ)

/-! ### Freezing one draw -/

section Put

variable {ι : Type*} {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The draw of the frozen history. -/
private theorem listStage_put_draw (s₀ : ∀ k, Ωs k) {κ : ℕ} (hκ : κ < n) (ω : GridSpace ι n Ωs)
    (w : ι → ℝ) : drawAt (stageEst_put s₀ κ ω w) κ = w := by
  simp [drawAt, stageEst_put, hκ]

/-- Freezing twice. -/
private theorem listStage_put_put (s₀ : ∀ k, Ωs k) (κ : ℕ) (ω : GridSpace ι n Ωs) (w w' : ι → ℝ) :
    stageEst_put s₀ κ (stageEst_put s₀ κ ω w) w' = stageEst_put s₀ κ ω w' := by
  unfold stageEst_put
  refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun j => ?_) rfl)
  · by_cases h : (k : ℕ) ≤ κ <;> simp [h]
  · by_cases h : (j : ℕ) < κ
    · simp [h]
    · simp [h]

variable [∀ k, MeasurableSpace (Ωs k)]

/-- The frozen history is a measurable function of the history and the draw. -/
private theorem listStage_put_meas (s₀ : ∀ k, Ωs k) (κ : ℕ) :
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
private theorem listStage_put_past (s₀ : ∀ k, Ωs k) (κ : ℕ) (w : ι → ℝ) :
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

/-- The draws are measurable. -/
private theorem listStage_draw_meas (κ : ℕ) :
    Measurable[gridPast (κ + 1)] fun ω : GridSpace ι n Ωs => drawAt ω κ := by
  by_cases h : κ < n
  · simp only [drawAt, h, dite_true]
    exact Measurable.of_comap_le (le_sup_of_le_right
      (le_iSup₂_of_le (⟨κ, h⟩ : Fin n) (Nat.lt_succ_self κ) le_rfl))
  · simp only [drawAt, h, dite_false]
    exact measurable_const

variable [Fintype ι]

/-- The standard Gaussian vector is a probability measure. -/
private theorem listStage_gauss_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

variable (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]

/-- The grid measure is a probability measure. -/
private theorem listStage_grid_prob : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by
  have := listStage_gauss_prob (ι := ι)
  unfold gridMeasure
  infer_instance

/-- The conditional expectation of a function that does not read the seed after step `κ` is the
integral over the frozen draw. -/
private theorem listStage_freeze (s₀ : ∀ k, Ωs k) {κ : ℕ} (hκ : κ < n) {φ : GridSpace ι n Ωs → ℝ}
    (hφ : Measurable φ) (hinv : ∀ ω, φ (stageEst_put s₀ κ ω (drawAt ω κ)) = φ ω)
    (hint : Integrable φ (gridMeasure P)) :
    (gridMeasure P)[φ | gridPast κ] =ᵐ[gridMeasure P]
      fun ω => ∫ w, φ (stageEst_put s₀ κ ω w) ∂stdGauss ι := by
  have e : ∀ ω : GridSpace ι n Ωs, ω.2.1 ⟨κ, hκ⟩ = drawAt ω κ := fun ω => by simp [drawAt, hκ]
  have h := grid_freeze (ι := ι) P ⟨κ, hκ⟩ (fun ω => stageEst_put s₀ κ ω 0)
    (listStage_put_past s₀ κ 0) (fun ω w => φ (stageEst_put s₀ κ ω w))
    (hφ.comp (listStage_put_meas s₀ κ)) (by
      simp only [listStage_put_put, e, hinv]
      exact hint)
  simp only [listStage_put_put, e, hinv] at h
  exact h

/-- The integral over the frozen draw is measurable for the past. -/
private theorem listStage_freeze_meas (s₀ : ∀ k, Ωs k) (κ : ℕ) {φ : GridSpace ι n Ωs → ℝ}
    (hφ : Measurable φ) :
    Measurable[gridPast κ] fun ω => ∫ w, φ (stageEst_put s₀ κ ω w) ∂stdGauss ι := by
  have := listStage_gauss_prob (ι := ι)
  have h1 : StronglyMeasurable fun ω : GridSpace ι n Ωs =>
      ∫ w, φ (stageEst_put s₀ κ ω w) ∂stdGauss ι :=
    ((hφ.comp (listStage_put_meas s₀ κ)).stronglyMeasurable).integral_prod_right' (ν := stdGauss ι)
  have h2 := h1.measurable.comp (listStage_put_past (ι := ι) s₀ κ 0)
  simp only [Function.comp_def, listStage_put_put] at h2
  exact h2

/-- The cut set of a draw is Borel. -/
private theorem listStage_freezeSet_meas (x : ℝ) : MeasurableSet (gaussFreezeSet (ι := ι) x) := by
  have e : gaussFreezeSet (ι := ι) x = ⋂ y, {w | |w y| ≤ x} := by
    ext w
    simp [gaussFreezeSet]
  rw [e]
  exact MeasurableSet.iInter fun y => measurableSet_le (by fun_prop) measurable_const

/-- On a past event, the draw of step `κ` leaves a set with the factor `P(E)`. -/
private theorem listStage_draw_tail {κ : ℕ} (hκ : κ < n) {T : Set (ι → ℝ)} (hT : MeasurableSet T)
    {E : Set (GridSpace ι n Ωs)} (hE : MeasurableSet[gridPast κ] E) :
    (gridMeasure P).real (E ∩ {ω | drawAt ω κ ∈ T}) =
      (stdGauss ι).real T * (gridMeasure P).real E := by
  have := listStage_gauss_prob (ι := ι)
  have := listStage_grid_prob (ι := ι) P
  have e : ∀ ω : GridSpace ι n Ωs, ω.2.1 ⟨κ, hκ⟩ = drawAt ω κ := fun ω => by simp [drawAt, hκ]
  have hd : Measurable fun ω : GridSpace ι n Ωs => drawAt ω κ :=
    (listStage_draw_meas κ).mono (gridPast_le _) le_rfl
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
private theorem listStage_exp {y : ℝ} (hy : |y| ≤ 1) :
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
private theorem listStage_mgf [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {X : Ω → ℝ}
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
    refine (listStage_exp (h.trans (by linarith))).trans ?_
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
private theorem listStage_cond [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {E : Set Ω}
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
private theorem listStage_freedman [IsProbabilityMeasure μ] (𝓕 : Filtration ℕ mΩ)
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
    rw [hν]; exact listStage_cond (𝓕.le j) (𝓕.mono (Nat.zero_le j) _ hE) hE0 (hξi j)
  have hS : ∀ j, ν[fun ω => ξ j ω ^ 2 | 𝓕 j] =ᵐ[ν] μ[fun ω => ξ j ω ^ 2 | 𝓕 j] := fun j => by
    rw [hν]; exact listStage_cond (𝓕.le j) (𝓕.mono (Nat.zero_le j) _ hE) hE0 (hξi2 j)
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
    refine listStage_mgf (𝓕.le j) ((hiν j).sub hDi).aestronglyMeasurable (hc j) ?_ ?_ ?_ t ht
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

/-! ### The two compensated sums of a stage -/

section Sums

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
variable (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]

/-- One stopped increment `ξ`, bounded by `B`, with the bounds `D` of its mean and `c` of its square
on the past event `A`: off an event that is small given every past event, the increments on `A` are
at most `D` plus the increments of a sum that stays below `x`. -/
private theorem listStage_sum (s₀ : ∀ k, Ωs k) {k₀ r : ℕ} (hn : k₀ + r ≤ n)
    {ξ : ℕ → GridSpace ι n Ωs → ℝ} {A G : ℕ → Set (GridSpace ι n Ωs)}
    {D : ℕ → GridSpace ι n Ωs → ℝ} {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ i, 0 ≤ c i)
    (hξ : ∀ i < r, Measurable[gridPast (k₀ + (i + 1))] (ξ i))
    (hA : ∀ i < r, MeasurableSet[gridPast (k₀ + i)] (A i))
    (hG : ∀ i < r, MeasurableSet[gridPast (k₀ + (i + 1))] (G i))
    (hξi : ∀ i < r, ∀ ω, ξ i (stageEst_put s₀ (k₀ + i) ω (drawAt ω (k₀ + i))) = ξ i ω)
    (hGi : ∀ i < r, ∀ ω, stageEst_put s₀ (k₀ + i) ω (drawAt ω (k₀ + i)) ∈ G i ↔ ω ∈ G i)
    (hb : ∀ i < r, ∀ ω ∈ G i, |ξ i ω| ≤ B)
    (hD : ∀ i < r, ∀ ω ∈ A i,
      ∫ w, (G i).indicator (ξ i) (stageEst_put s₀ (k₀ + i) ω w) ∂stdGauss ι ≤ D i ω)
    (hV : ∀ i < r, ∀ ω ∈ A i,
      ∫ w, (G i).indicator (fun ω => ξ i ω ^ 2) (stageEst_put s₀ (k₀ + i) ω w) ∂stdGauss ι ≤ c i)
    {x : ℝ} (hx : 0 ≤ x) :
    ∃ Bad : Set (GridSpace ι n Ωs), (∀ E, MeasurableSet[gridPast k₀] E →
        gridMeasure P (E ∩ Bad) ≤ ENNReal.ofReal (2 * Real.exp (-x ^ 2 /
          (2 * ((∑ j ∈ Finset.range r, c j) + 4 * B * x)))) * gridMeasure P E) ∧
      ∀ ω ∉ Bad, ∃ N : ℕ → ℝ, (∀ j ≤ r, |N j| ≤ x) ∧ N 0 = 0 ∧
        ∀ i < r, ω ∈ A i → ω ∈ G i → ξ i ω ≤ D i ω + (N (i + 1) - N i) := by
  classical
  have hprob := listStage_grid_prob (ι := ι) P
  set μ := gridMeasure (ι := ι) P with hμ
  -- the stopped increments
  set η : ℕ → GridSpace ι n Ωs → ℝ := fun i => if i < r then (G i).indicator (ξ i) else 0 with hη
  set ζ : ℕ → GridSpace ι n Ωs → ℝ := fun i => if i < r then (A i).indicator (η i) else 0 with hζ
  have hηr : ∀ i < r, η i = (G i).indicator (ξ i) := fun i hi => by simp only [hη, hi, ite_true]
  have hζr : ∀ i < r, ζ i = (A i).indicator (η i) := fun i hi => by simp only [hζ, hi, ite_true]
  have hζ0 : ∀ i, ¬ i < r → ζ i = 0 := fun i hi => by simp only [hζ, hi, ite_false]
  set ℱ : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace ι n Ωs)) :=
    { seq := fun i => gridPast (k₀ + i)
      mono' := fun i j h => gridPast_mono (by omega)
      le' := fun i => gridPast_le _ } with hℱ
  have hηm : ∀ i < r, Measurable[gridPast (k₀ + (i + 1))] (η i) := fun i hi => by
    rw [hηr i hi]
    exact Measurable.indicator (hξ i hi) (hG i hi)
  have hηb : ∀ i < r, ∀ ω, |η i ω| ≤ B := fun i hi ω => by
    rw [hηr i hi]
    by_cases h : ω ∈ G i
    · rw [Set.indicator_of_mem h]; exact hb i hi ω h
    · rw [Set.indicator_of_notMem h, abs_zero]; exact hB
  have hζm : ∀ i, Measurable[ℱ (i + 1)] (ζ i) := fun i => by
    by_cases hi : i < r
    · rw [hζr i hi]
      exact Measurable.indicator (hηm i hi)
        (gridPast_mono (show k₀ + i ≤ k₀ + (i + 1) by omega) _ (hA i hi))
    · rw [hζ0 i hi]; exact measurable_const
  have hζb : ∀ i ω, |ζ i ω| ≤ B := fun i ω => by
    by_cases hi : i < r
    · rw [hζr i hi]
      by_cases h : ω ∈ A i
      · rw [Set.indicator_of_mem h]; exact hηb i hi ω
      · rw [Set.indicator_of_notMem h, abs_zero]; exact hB
    · rw [hζ0 i hi, Pi.zero_apply, abs_zero]; exact hB
  -- the conditional expectations
  have hfr : ∀ i < r, ∀ φ : ℝ → ℝ, Measurable φ → φ 0 = 0 → (∃ M, ∀ t, |t| ≤ B → |φ t| ≤ M) →
      μ[fun ω => φ (ζ i ω) | ℱ i] =ᵐ[μ] (A i).indicator fun ω =>
        ∫ w, (G i).indicator (fun ω => φ (ξ i ω)) (stageEst_put s₀ (k₀ + i) ω w) ∂stdGauss ι := by
    intro i hi φ hφ hφ0 ⟨M, hM⟩
    have hηm' : Measurable (η i) := (hηm i hi).mono (gridPast_le _) le_rfl
    have hint : Integrable (fun ω => φ (η i ω)) μ :=
      Integrable.of_bound (hφ.comp hηm').aestronglyMeasurable M (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact hM _ (hηb i hi ω))
    have e1 : (fun ω => φ (ζ i ω)) = (A i).indicator fun ω => φ (η i ω) := by
      funext ω
      rw [hζr i hi]
      by_cases h : ω ∈ A i
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, hφ0]
    have e2 : ∀ ω, φ (η i ω) = (G i).indicator (fun ω => φ (ξ i ω)) ω := fun ω => by
      rw [hηr i hi]
      by_cases h : ω ∈ G i
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, hφ0]
    have hinv : ∀ ω, φ (η i (stageEst_put s₀ (k₀ + i) ω (drawAt ω (k₀ + i)))) = φ (η i ω) := by
      intro ω
      rw [e2, e2]
      by_cases h : ω ∈ G i
      · rw [Set.indicator_of_mem ((hGi i hi ω).2 h), Set.indicator_of_mem h, hξi i hi]
      · rw [Set.indicator_of_notMem (mt (hGi i hi ω).1 h), Set.indicator_of_notMem h]
    rw [e1]
    have h1 := condExp_indicator hint (hA i hi)
    have h2 := listStage_freeze P s₀ (show k₀ + i < n by omega) (hφ.comp hηm') hinv hint
    filter_upwards [h1, h2] with ω h3 h4
    change μ[(A i).indicator fun ω => φ (η i ω) | gridPast (k₀ + i)] ω = _
    rw [h3]
    by_cases h : ω ∈ A i
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      refine h4.trans ?_
      simp only [Function.comp_apply, e2]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  have hv : ∀ j, μ[fun ω => ζ j ω ^ 2 | ℱ j] ≤ᵐ[μ] fun _ => c j := by
    intro j
    by_cases hj : j < r
    · filter_upwards [hfr j hj (fun t => t ^ 2) (measurable_id.pow_const 2) (by norm_num)
        ⟨B ^ 2, fun t ht => by
          rw [abs_of_nonneg (sq_nonneg t), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ht 2⟩] with ω h
      rw [h]
      by_cases hω : ω ∈ A j
      · rw [Set.indicator_of_mem hω]; exact hV j hj ω hω
      · rw [Set.indicator_of_notMem hω]; exact hc j
    · have e : (fun ω => ζ j ω ^ 2) = fun _ => (0 : ℝ) := by
        funext ω
        rw [hζ0 j hj]
        simp
      rw [e, condExp_const (ℱ.le j)]
      exact ae_of_all _ fun _ => hc j
  have hm : ∀ i < r, ∀ᵐ ω ∂μ, ω ∈ A i → μ[ζ i | ℱ i] ω ≤ D i ω := by
    intro i hi
    filter_upwards [hfr i hi id measurable_id rfl ⟨B, fun t ht => ht⟩] with ω h hω
    simp only [id] at h
    rw [show μ[ζ i | ℱ i] ω = _ from h, Set.indicator_of_mem hω]
    exact hD i hi ω hω
  set Q : Set (GridSpace ι n Ωs) :=
    {ω | ∃ j ≤ r, x ≤ |∑ i ∈ Finset.range j, (ζ i ω - μ[ζ i | ℱ i] ω)|} with hQ
  set R : Set (GridSpace ι n Ωs) := {ω | ¬ ∀ i < r, ω ∈ A i → μ[ζ i | ℱ i] ω ≤ D i ω} with hR
  have hR0 : μ R = 0 := by
    have h : ∀ᵐ ω ∂μ, ∀ i < r, ω ∈ A i → μ[ζ i | ℱ i] ω ≤ D i ω := by
      rw [ae_all_iff]
      intro i
      by_cases hi : i < r
      · exact (hm i hi).mono fun ω h _ => h
      · exact ae_of_all _ fun ω h => absurd h hi
    exact h
  refine ⟨Q ∪ R, fun E hE => ?_, fun ω hω => ?_⟩
  · have h := listStage_freedman (μ := μ) ℱ ζ c B r hζm hζb hc hv E hE x hx
    refine le_trans ?_ h
    rw [Set.inter_union_distrib_left]
    refine (measure_union_le _ _).trans ?_
    rw [measure_mono_null Set.inter_subset_right hR0, add_zero]
  · rw [Set.mem_union, not_or] at hω
    obtain ⟨h1, h2⟩ := hω
    simp only [hQ, Set.mem_ofPred_eq, not_exists, not_and, not_le] at h1
    simp only [hR, Set.mem_ofPred_eq, not_not] at h2
    refine ⟨fun j => ∑ i ∈ Finset.range j, (ζ i ω - μ[ζ i | ℱ i] ω), fun j hj => (h1 j hj).le,
      by simp, fun i hi hA' hG' => ?_⟩
    have h3 := h2 i hi hA'
    have h4 : ζ i ω = ξ i ω := by
      rw [hζr i hi, Set.indicator_of_mem hA', hηr i hi, Set.indicator_of_mem hG']
    simp only [Finset.sum_range_succ, h4]
    linarith

end Sums

/-! ### The damped recursion and the numerical rows -/

/-- The damped inequality of §20.2 [sub:closure-4] with downward cuts: from `F_{i+1} ≤ (1 − τ_i)F_i
+ τ_ie + (N_{i+1} − N_i) − D_i` and `|N_i − N_0| ≤ a`, the values are at most `e^{−∑τ}F_0 + e + 2a`,
and the cuts cost at most `F_0 + e∑τ + a` in all. -/
theorem listStage_damped {n : ℕ} {F τ D N : ℕ → ℝ} {e a : ℝ} (he : 0 ≤ e)
    (hτ : ∀ i < n, 0 ≤ τ i ∧ τ i ≤ 1) (hD : ∀ i < n, 0 ≤ D i) (hF : ∀ i ≤ n, 0 ≤ F i)
    (hstep : ∀ i < n, F (i + 1) ≤ (1 - τ i) * F i + τ i * e + (N (i + 1) - N i) - D i)
    (hN : ∀ i ≤ n, |N i - N 0| ≤ a) :
    ∀ i ≤ n, F i ≤ Real.exp (-∑ j ∈ Finset.range i, τ j) * F 0 + e + 2 * a ∧
      ∑ j ∈ Finset.range i, D j ≤ F 0 + (e * ∑ j ∈ Finset.range i, τ j) + a := by
  have ha : 0 ≤ a := (abs_nonneg _).trans (hN 0 (Nat.zero_le _))
  have key : ∀ i ≤ n, F i - (N i - N 0) ≤
      Real.exp (-∑ j ∈ Finset.range i, τ j) * F 0 + (e + a) ∧
      (∑ j ∈ Finset.range i, D j) + F i ≤
        F 0 + (e * ∑ j ∈ Finset.range i, τ j) + (N i - N 0) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, neg_zero, Real.exp_zero, sub_self]
      constructor <;> linarith
    | succ i ih =>
      intro hi
      have hi' : i < n := hi
      obtain ⟨h1, h2⟩ := ih hi'.le
      obtain ⟨t0, t1⟩ := hτ i hi'
      have h3 := hstep i hi'
      have h4 := hD i hi'
      have h5 := hF i hi'.le
      have h6 := (abs_le.1 (hN i hi'.le)).1
      have h7 : 1 - τ i ≤ Real.exp (-τ i) := by
        have := Real.add_one_le_exp (-τ i)
        linarith
      have h8 : 0 ≤ Real.exp (-∑ j ∈ Finset.range i, τ j) * F 0 :=
        mul_nonneg (Real.exp_pos _).le (hF 0 (Nat.zero_le _))
      have h9 : Real.exp (-∑ j ∈ Finset.range (i + 1), τ j) * F 0 =
          Real.exp (-τ i) * (Real.exp (-∑ j ∈ Finset.range i, τ j) * F 0) := by
        rw [Finset.sum_range_succ, neg_add, Real.exp_add]
        ring
      have h10 := mul_le_mul_of_nonneg_right h7 h8
      have h11 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - τ i by linarith)
      have h12 := mul_le_mul_of_nonneg_left h6 t0
      have h13 := mul_nonneg t0 h5
      rw [h9]
      simp only [Finset.sum_range_succ]
      constructor
      · nlinarith
      · nlinarith
  intro i hi
  obtain ⟨h1, h2⟩ := key i hi
  have h3 := (abs_le.1 (hN i hi)).2
  have h4 := hF i hi
  constructor <;> linarith

/-- A power of the logarithm is below a positive power of `u`. -/
private theorem listStage_log (K : ℝ) (p : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ u : ℝ in Filter.atTop, K * Real.log u ^ p ≤ u ^ e := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (p : ℝ) he).bound
    (show 0 < (|K| + 1)⁻¹ by positivity)
  filter_upwards [h1, Filter.eventually_ge_atTop 1] with u h2 h3
  have hL : 0 ≤ Real.log u := Real.log_nonneg h3
  have hp : 0 ≤ u ^ e := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _), Real.norm_of_nonneg hp, inv_mul_eq_div,
    le_div_iff₀ (by positivity), Real.rpow_natCast] at h2
  have h4 := mul_le_mul_of_nonneg_right (show K ≤ |K| + 1 by linarith [le_abs_self K])
    (pow_nonneg hL p)
  linarith

/-- Powers of `𝔟` against powers of `u` under `u ≤ 𝔟^{A_b}`. -/
private theorem listStage_pow {u 𝔟 Ab e : ℝ} (hu : 0 < u) (h𝔟 : 0 < 𝔟) (hAb : 1 ≤ Ab)
    (h : u ≤ 𝔟 ^ Ab) (he : 0 ≤ e) : u ^ (e / Ab) ≤ 𝔟 ^ e := by
  have hAb0 : 0 < Ab := by linarith
  calc u ^ (e / Ab) ≤ (𝔟 ^ Ab) ^ (e / Ab) := Real.rpow_le_rpow hu.le h (by positivity)
    _ = 𝔟 ^ e := by
      rw [← Real.rpow_mul h𝔟.le]
      congr 1
      field_simp

/-- The numerical row of the two tests (§20.2 [sub:closure-4]): with the levels `F_cap/64` and
`k(log u)^{−12}/2` and the brackets of (20.2) [eq:W24] on a piece of length `Λ_0log u`, the
exponential bound beats `exp(−k𝔟^{dExp/80000})` with room for a constant. -/
theorem listStage_rate (C Ab Λ₀ : ℝ) (hC : 0 < C) (hAb : 1 ≤ Ab) (hΛ₀ : 0 < Λ₀) : ∃ u₀ : ℝ,
    ∀ u 𝔟 : ℝ, u₀ ≤ u → 0 < 𝔟 → u ≤ 𝔟 ^ Ab → ∀ kk : ℕ, 1 ≤ kk →
    8 * Real.exp (-((listCap kk 𝔟 / 64) ^ 2 /
        (C * Λ₀ * Real.log u * 𝔟 ^ (-(dExp / 20000)) * listCap kk 𝔟))) ≤
      Real.exp (-(kk * 𝔟 ^ (dExp / 80000))) / 2 ∧
    8 * Real.exp (-((kk * Real.log u ^ (-12 : ℤ) / 2) ^ 2 /
        (C * Λ₀ * Real.log u * Real.log u ^ (-8 : ℤ) * listCap kk 𝔟))) ≤
      Real.exp (-(kk * 𝔟 ^ (dExp / 80000))) / 2 := by
  have hAb0 : 0 < Ab := by linarith
  have he : 0 < dExp / 80000 / Ab := by
    have : 0 < dExp := by norm_num [dExp]
    positivity
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1
    ((listStage_log (4 * (4096 * C * Λ₀)) 1 he).and ((listStage_log (4 * (4 * C * Λ₀)) 17 he).and
      (Filter.eventually_ge_atTop (Real.exp 1))))
  refine ⟨u₀, fun u 𝔟 hu h𝔟 hub kk hkk => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hu₀ u hu
  have hu1 : 1 ≤ u := le_trans (Real.one_le_exp zero_le_one) h3
  have hu0 : 0 < u := by linarith
  have hL : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 h3
  have hL0 : 0 < Real.log u := by linarith
  have hk : (1 : ℝ) ≤ kk := by exact_mod_cast hkk
  have hk0 : (0 : ℝ) < kk := by linarith
  obtain ⟨B, hB⟩ : ∃ B, B = 𝔟 ^ (dExp / 80000) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; exact Real.rpow_pos_of_pos h𝔟 _
  have hBu : u ^ (dExp / 80000 / Ab) ≤ B := by
    rw [hB]; exact listStage_pow hu0 h𝔟 hAb hub (by norm_num [dExp])
  have hB1 : 1 ≤ B := (Real.one_le_rpow hu1 he.le).trans hBu
  have e2 : 𝔟 ^ (-(dExp / 40000)) = (B ^ 2)⁻¹ := by
    rw [hB, ← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le, ← Real.rpow_neg h𝔟.le]
    congr 1
    push_cast
    ring
  have e4 : 𝔟 ^ (-(dExp / 20000)) = (B ^ 4)⁻¹ := by
    rw [hB, ← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le, ← Real.rpow_neg h𝔟.le]
    congr 1
    push_cast
    ring
  -- the common end: a ratio at least `4kB` beats `kB + log 16`
  have hend : ∀ X A : ℝ, 0 < A → 4 * A ≤ B → X = kk * B ^ 2 / A →
      8 * Real.exp (-X) ≤ Real.exp (-(kk * B)) / 2 := by
    intro X A hA hAB hX
    have h4 : 4 * (kk * B) ≤ X := by
      rw [hX, le_div_iff₀ hA]
      have := mul_le_mul_of_nonneg_left hAB (mul_pos hk0 hB0).le
      nlinarith
    have h5 : 1 ≤ kk * B := one_le_mul_of_one_le_of_one_le hk hB1
    have h6 : (16 : ℝ) ≤ Real.exp 3 := by
      have h7 := Real.exp_one_gt_d9
      have h8 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h8]
      calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have h7 : Real.exp (-X) ≤ Real.exp (-3) * Real.exp (-(kk * B)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h8 : Real.exp (-3) ≤ 1 / 16 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h6
    have h9 := mul_le_mul_of_nonneg_right h8 (Real.exp_pos (-(kk * B))).le
    linarith
  rw [← hB]
  refine ⟨hend _ (4096 * C * Λ₀ * Real.log u) (by positivity) ?_ ?_,
    hend _ (4 * C * Λ₀ * Real.log u ^ 17) (by positivity) ?_ ?_⟩
  · rw [pow_one] at h1
    linarith
  · rw [listCap, e2, e4]
    field_simp
    norm_num
  · linarith
  · have z1 : Real.log u ^ (-12 : ℤ) = (Real.log u ^ 12)⁻¹ := by
      rw [_root_.zpow_neg]; norm_cast
    have z2 : Real.log u ^ (-8 : ℤ) = (Real.log u ^ 8)⁻¹ := by
      rw [_root_.zpow_neg]; norm_cast
    rw [listCap, e2, z1, z2]
    field_simp
    norm_num

/-- The mass of the draws outside the cut at `v^{−1/12}`, for a step variance `v ≤ V^{−6}`: it is
exponentially small in `V` and linear in `v`. -/
private theorem listStage_tail {ι : Type} [Fintype ι] {v V : ℝ} (hv : 0 < v) (hV : 1 ≤ V)
    (hvV : v ≤ V ^ (-(6 : ℝ))) :
    (stdGauss ι).real (gaussFreezeSet (ι := ι) (v ^ (-(1 / 12) : ℝ)))ᶜ ≤
      Fintype.card ι * (2 * (Real.exp (-(V / 4)) * (4 ^ 6 * 720 * v))) := by
  have := listStage_gauss_prob (ι := ι)
  have hV0 : 0 < V := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = v ^ (-(1 / 12) : ℝ) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact Real.rpow_pos_of_pos hv _
  have hx2 : V ≤ x ^ 2 := by
    have e1 : x ^ 2 = v ^ (-(1 / 6) : ℝ) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hv.le]
      norm_num
    have e2 : (V ^ (-(6 : ℝ))) ^ (-(1 / 6) : ℝ) = V := by
      rw [← Real.rpow_mul hV0.le]
      norm_num
    rw [e1, ← e2]
    exact Real.rpow_le_rpow_of_nonpos hv hvV (by norm_num)
  have hx12 : x ^ 12 * v = 1 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hv.le, ← Real.rpow_add_one hv.ne']
    norm_num
  rw [← hx]
  have hsub : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
    · rw [mgf_id_gaussianReal]
      simp
  have hexp : Real.exp (-x ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤
      Real.exp (-(V / 4)) * (4 ^ 6 * 720 * v) := by
    have h1 := Real.pow_div_factorial_le_exp (x := x ^ 2 / 4) (by positivity) 6
    have h3 : (x ^ 2 / 4) ^ 6 = x ^ 12 / 4 ^ 6 := by ring
    have h4 : Real.exp (-x ^ 2 / (2 * ((1 : NNReal) : ℝ))) =
        Real.exp (-(x ^ 2 / 4)) * (Real.exp (x ^ 2 / 4))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have h5 : (Real.exp (x ^ 2 / 4))⁻¹ ≤ 4 ^ 6 * 720 * v := by
      refine inv_le_of_inv_le₀ (by positivity) (le_trans (le_of_eq ?_) h1)
      have h6 : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [h3, h6, show x ^ 12 = v⁻¹ from eq_inv_of_mul_eq_one_left hx12]
      field_simp
    rw [h4]
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) h5 (by positivity) (Real.exp_pos _).le
  obtain ⟨T, hT⟩ : ∃ T, T = Real.exp (-(V / 4)) * (4 ^ 6 * 720 * v) := ⟨_, rfl⟩
  rw [← hT] at hexp ⊢
  have hone : ∀ y : ι, (stdGauss ι).real {w | x < |w y|} ≤ 2 * T := by
    intro y
    have hmp : MeasurePreserving (fun w : ι → ℝ => w y) (stdGauss ι) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : ι => gaussianReal 0 1) y
    have hT' : MeasurableSet {t : ℝ | x < |t|} := measurableSet_lt measurable_const (by fun_prop)
    have h1 : (stdGauss ι).real {w | x < |w y|} = (gaussianReal 0 1).real {t | x < |t|} :=
      hmp.measureReal_preimage hT'.nullMeasurableSet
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

/-! ### States at positive roots -/

section State

variable {l : ℕ} [NeZero l]

/-- A positive solution with its pencil is a positive solution in the sense of the sources. -/
private theorem listStage_srcRoot {d : RespData l} (hd : RootState d) : SrcRoot d := by
  obtain ⟨hL, hC⟩ := conjPassiveCol_lap d hd
  obtain ⟨hβ, hm, H, E, -, hν, hG⟩ := hd
  refine ⟨hm, hβ, fun x => hν.2.2 x, fun x => ?_, hL, ?_⟩
  · rw [hG]; exact hν.2.1 x
  · rw [hC, Complex.ofReal_one, mul_one]

/-- The hopping matrix with a potential, as a base matrix with a potential. -/
private theorem listStage_ham (Z : Site l → ℝ) : respHam' (hopping l) Z = respHam Z := by
  simp only [respHam', respHam]

/-- The data of §17.2 are the data over the hopping matrix. -/
private theorem listStage_clData (E u γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    clData E u γ Y p ν = baseData (hopping l) E u γ Y p ν := by
  simp only [clData, baseData, listStage_ham]

/-- The data of §17.2 at a positive root are a positive solution. -/
private theorem listStage_clRoot {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < Y)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ)
    (h : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν) : SrcRoot (clData E u γ Y p ν) := by
  rw [← listStage_ham] at h
  obtain ⟨hβ, -, H, E', hH, hr, hG⟩ :=
    passDiagNode_baseRoot Anderson2D.Probe.realSym_hopping hγ hY p ν h
  rw [listStage_clData]
  exact listStage_srcRoot ⟨hβ, div_pos hu hY, H, E', hH, hr, hG⟩

/-- The state does not see the default root: a state with a positive solution comes from a root. -/
private theorem listStage_root_of {H0 : Matrix (Site l) (Site l) ℂ} {E u γ Y : ℝ} (hY : 0 < Y)
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ} (h : SrcRoot (baseData H0 E u γ Y p ν)) :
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

/-- The times of a grid increase. -/
private theorem listStage_time_mono {n : ℕ} (g : GridNodes n) : Monotone (gridTime g) :=
  fun i j h => g.strictMono.monotone (by
    rw [Fin.mk_le_mk]
    exact min_le_min_right n h)

/-- The grid starts at time zero. -/
private theorem listStage_time_zero {n : ℕ} (g : GridNodes n) : gridTime g 0 = 0 := by
  rw [← g.time_zero, gridTime]
  exact congrArg g.time (Fin.ext (Nat.zero_min n))

/-- A step inside the grid takes positive time. -/
private theorem listStage_time_lt {n : ℕ} (g : GridNodes n) {i j : ℕ} (hij : i < j)
    (hj : j ≤ n) : gridTime g i < gridTime g j :=
  g.strictMono (by
    rw [Fin.mk_lt_mk]
    omega)

/-- The quantity `b` is not negative. -/
private theorem listStage_bQty (d : RespData l) : 0 ≤ bQty d :=
  add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sInf_nonneg fun _ h => h.1))
    (Real.iSup_nonneg fun _ => norm_nonneg _)

end State

/-- Powers of `𝔟` below powers of `u` and constants, for the state of a node of the first
piece. -/
private theorem listStage_cleanNum (Ab : ℝ) (hAb : 1 ≤ Ab) : ∃ u₀ : ℝ, ∀ u 𝔟 : ℝ, u₀ ≤ u →
    0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab → 1 ≤ u ∧ 1 ≤ 𝔟 ∧ u ^ (-(0.45 : ℝ)) ≤ 1 / 2 ∧
      u ^ (-(0.99 : ℝ)) + (u ^ (-(0.45 : ℝ))) ^ 2 ≤ 𝔟 ^ (-(dExp / 13)) := by
  have h1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 0.45 by norm_num)).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have h2 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 0.4 by norm_num)).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 ((h1.and h2).and (Filter.eventually_ge_atTop 2))
  refine ⟨u₀, fun u 𝔟 hu h𝔟 h𝔟u hub => ?_⟩
  obtain ⟨⟨h3, h4⟩, h5⟩ := hu₀ u hu
  have hu0 : 0 < u := by linarith
  have h𝔟1 : 1 ≤ 𝔟 := by
    by_contra h
    have := Real.rpow_le_one h𝔟.le (not_le.1 h).le (show 0 ≤ Ab by linarith)
    linarith
  refine ⟨by linarith, h𝔟1, h3, ?_⟩
  have e1 : (u ^ (-(0.45 : ℝ))) ^ 2 = u ^ (-(0.9 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have e2 : u ^ (-(0.99 : ℝ)) ≤ u ^ (-(0.9 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have e3 : u ^ (-(0.9 : ℝ)) = u ^ (-(0.4 : ℝ)) * u ^ (-(0.5 : ℝ)) := by
    rw [← Real.rpow_add hu0]; norm_num
  have e4 : 0 ≤ u ^ (-(0.5 : ℝ)) := Real.rpow_nonneg hu0.le _
  have e5 : (2 * u) ^ (-(dExp / 13)) ≤ 𝔟 ^ (-(dExp / 13)) :=
    Real.rpow_le_rpow_of_nonpos h𝔟 h𝔟u (by norm_num [dExp])
  have e6 : (u ^ 2) ^ (-(dExp / 13)) ≤ (2 * u) ^ (-(dExp / 13)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by nlinarith) (by norm_num [dExp])
  have e7 : u ^ (-(0.5 : ℝ)) ≤ (u ^ 2) ^ (-(dExp / 13)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [dExp])
  rw [e1]
  nlinarith

/-- A node with the bounds of §17.3 [sub:warm-3] has the hypotheses of §19.1 [inw:13.1] with the
bound `J ≤ 𝔟^{.0033}` of the first piece. -/
theorem listStage_cleanState (Ab Ca c₀ : ℝ) (hAb : 1 ≤ Ab) (hCa : 0 < Ca) (hc₀ : 0 < c₀) :
    ∃ C₁ u₀ : ℝ, 1 ≤ C₁ ∧ ∀ u γ 𝔟 : ℝ, u₀ ≤ u → 0 < γ → 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (E ρ : ℝ) (m : ℂ), c₀ ≤ m.im → ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (i : ℕ),
    gridTime g i ≤ dExp * Real.log 𝔟 → EdgeCleanAt E u γ 𝔟 ρ Ca m g ω i →
    ListState (edgeDk E u γ ρ m g ω i) C₁ 𝔟 := by
  obtain ⟨u₀, hu₀⟩ := listStage_cleanNum Ab hAb
  refine ⟨max 1 Ca, u₀, le_max_left _ _, ?_⟩
  intro u γ 𝔟 hu hγ h𝔟 h𝔟u hub l _ E ρ m hY n Ωs _ g ω i hs hclean
  obtain ⟨hu1, h𝔟1, hsm, hnum⟩ := hu₀ u 𝔟 hu h𝔟 h𝔟u hub
  have hu0 : 0 < u := by linarith
  have hY0 : 0 < m.im := hc₀.trans_le hY
  obtain ⟨hsome, hflow, -, -, -⟩ := hclean
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hsome
  have hroot := typicalImproveSteps_rootPath_root E γ ρ m g ω i hν
  have hR : SrcRoot (edgeDk E u γ ρ m g ω i) := by
    rw [edgeDk, hν]
    exact listStage_clRoot hu0 hγ hY0 _ ν hroot
  obtain ⟨hJ, hJK, hb, hdet, hinv, -, -, -⟩ := hflow
  have hbs : 0 ≤ PathWarm.bSum g (edgeDk E u γ ρ m g ω) i := Finset.sum_nonneg fun k' _ =>
    mul_nonneg (sub_nonneg.2 (listStage_time_mono g (Nat.le_succ k'))) (listStage_bQty _)
  have hsup0 : ∀ v : Site l → ℂ, 0 ≤ supNorm v := fun v => Real.iSup_nonneg fun _ => norm_nonneg _
  have hop : opNorm (edgeDk E u γ ρ m g ω i).Vc ≤ u ^ (-(0.45 : ℝ)) := by
    have h1 : opNorm (edgeDk E u γ ρ m g ω i).Vc ≤ bQty (edgeDk E u γ ρ m g ω i) := by
      have h2 := Real.sqrt_nonneg ((edgeDk E u γ ρ m g ω i).J 0 / (edgeDk E u γ ρ m g ω i).m)
      have h3 := hsup0 (edgeDk E u γ ρ m g ω i).v
      rw [bQty]
      linarith
    have := hsup0 fun x => (edgeDk E u γ ρ m g ω i).ν x - m / (m.im : ℂ)
    linarith
  have hop0 : 0 ≤ opNorm (edgeDk E u γ ρ m g ω i).Vc := Real.sInf_nonneg fun _ h => h.1
  refine ⟨hR, fun x => ?_, hdet, fun x => ?_, ?_, Or.inl ?_⟩
  · have h1 : ‖(edgeDk E u γ ρ m g ω i).ν x - m / (m.im : ℂ)‖ ≤ 1 / 2 := by
      have h2 : ‖(edgeDk E u γ ρ m g ω i).ν x - m / (m.im : ℂ)‖ ≤
          supNorm fun x => (edgeDk E u γ ρ m g ω i).ν x - m / (m.im : ℂ) :=
        le_ciSup (f := fun x => ‖(edgeDk E u γ ρ m g ω i).ν x - m / (m.im : ℂ)‖)
          (Set.finite_range _).bddAbove x
      have h3 := listStage_bQty (edgeDk E u γ ρ m g ω i)
      linarith
    have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans h1)
    rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY0.ne'] at h2
    rw [RespData.y]
    constructor <;> linarith [h2.1, h2.2]
  · exact (hinv x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hCa.le (le_max_right _ _) 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · exact (add_le_add hJK (pow_le_pow_left₀ hop0 hop 2)).trans hnum
  · have h1 : Real.exp (7 * gridTime g i) ≤ 𝔟 ^ (0.0001 : ℝ) := by
      rw [Real.rpow_def_of_pos h𝔟]
      refine Real.exp_le_exp.2 ?_
      have h2 := Real.log_nonneg h𝔟1
      have h3 : dExp = 1e-10 := rfl
      rw [h3] at hs
      nlinarith
    calc _ ≤ 𝔟 ^ (0.0032 : ℝ) * 𝔟 ^ (0.0001 : ℝ) :=
          hJ.trans (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h𝔟.le _))
      _ = _ := by rw [← Real.rpow_add h𝔟]; norm_num

/-! ### One step from one state -/

/-- Negative powers of `𝔟` are eventually below any constant under `u ≤ 𝔟^{A_b}`. -/
private theorem listStage_small {Ab e t : ℝ} (hAb : 1 ≤ Ab) (he : 0 < e) (ht : 0 < t) :
    ∀ᶠ u : ℝ in Filter.atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → u ≤ 𝔟 ^ Ab → 𝔟 ^ (-e) ≤ t := by
  have hAb0 : 0 < Ab := by linarith
  filter_upwards [(tendsto_rpow_neg_atTop (show 0 < e / Ab by positivity)).eventually
    (eventually_le_nhds ht), Filter.eventually_gt_atTop 0] with u h1 h2 𝔟 h3 h4
  refine le_trans ?_ h1
  rw [Real.rpow_neg h3.le, Real.rpow_neg h2.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos h2 _) (listStage_pow h2 h3 hAb h4 he.le)

/-- The sizes of §17.1 for one step: `log u ≥ 1`, `𝔟 ≥ 1`, `k ≤ u`, and an inverse volume is far
below the cap. -/
private theorem listStage_size (CL Ab : ℝ) (hCL : 0 < CL) (hAb : 1 ≤ Ab) : ∃ u₀ : ℝ, ∀ u γ 𝔟 : ℝ,
    u₀ ≤ u → 0 < γ → γ * u ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab → ∀ l : ℕ,
    u ^ 63 ≤ γ * (l : ℝ) ^ 2 → ∀ kk : ℕ, 1 ≤ kk → (kk : ℝ) ≤ CL * u * 𝔟 ^ (-(0.04 : ℝ)) →
    2 ≤ u ∧ 1 ≤ Real.log u ∧ 1 ≤ 𝔟 ∧ (kk : ℝ) ≤ u ∧ u ^ 63 ≤ (l : ℝ) ^ 2 ∧ 0 < listCap kk 𝔟 ∧
      ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) ≤ 𝔟 ^ (-(dExp / 20000)) * listCap kk 𝔟 ∧
      ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) ≤ Real.log u ^ (-8 : ℤ) * listCap kk 𝔟 ∧
      ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) ≤ listCap kk 𝔟 := by
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1
    ((listStage_small hAb (show (0 : ℝ) < 0.04 by norm_num) (inv_pos.2 hCL)).and
      (Filter.eventually_ge_atTop (Real.exp 1)))
  refine ⟨u₀, fun u γ 𝔟 hu hγ hγu h𝔟 h𝔟u hub l hl kk hkk hkkL => ?_⟩
  obtain ⟨h1, h2⟩ := hu₀ u hu
  have hu2 : 2 ≤ u := by linarith [Real.exp_one_gt_d9]
  have hu0 : 0 < u := by linarith
  have hL : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 h2
  have hLu : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
  have h𝔟1 : 1 ≤ 𝔟 := by
    by_contra h
    have := Real.rpow_le_one h𝔟.le (not_le.1 h).le (show 0 ≤ Ab by linarith)
    linarith
  have hγ1 : γ ≤ 1 := by nlinarith
  have hV : u ^ 63 ≤ (l : ℝ) ^ 2 := hl.trans (by nlinarith [sq_nonneg (l : ℝ)])
  have hk1 : (1 : ℝ) ≤ kk := by exact_mod_cast hkk
  have hkku : (kk : ℝ) ≤ u := by
    refine hkkL.trans ?_
    calc _ ≤ CL * u * CL⁻¹ := mul_le_mul_of_nonneg_left (h1 𝔟 h𝔟 hub) (by positivity)
      _ = u := by field_simp
  have hVi : ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) ≤ (u ^ 63)⁻¹ := by
    rw [Real.rpow_neg_one]
    exact inv_anti₀ (by positivity) hV
  have hpow : ∀ e : ℝ, 0 ≤ e → e ≤ 1 / 2 → u⁻¹ ≤ 𝔟 ^ (-e) := fun e he he1 => by
    rw [Real.rpow_neg h𝔟.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos h𝔟 _) ?_
    calc 𝔟 ^ e ≤ (u ^ 2) ^ e := Real.rpow_le_rpow h𝔟.le (by nlinarith) he
      _ ≤ (u ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by nlinarith) he1
      _ = u := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
        norm_num
  have hcap : u⁻¹ ≤ listCap kk 𝔟 := by
    have h3 := hpow (dExp / 40000) (by norm_num [dExp]) (by norm_num [dExp])
    have h4 : 0 < 𝔟 ^ (-(dExp / 40000)) := Real.rpow_pos_of_pos h𝔟 _
    rw [listCap]
    nlinarith
  have hui : 0 < u⁻¹ := inv_pos.2 hu0
  have hΛ : (u ^ 8)⁻¹ ≤ Real.log u ^ (-8 : ℤ) := by
    have e : Real.log u ^ (-8 : ℤ) = (Real.log u ^ 8)⁻¹ := by
      rw [_root_.zpow_neg]; norm_cast
    rw [e]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hLu 8)
  have hmono : ∀ p : ℕ, p ≤ 63 → (u ^ 63)⁻¹ ≤ (u ^ p)⁻¹ := fun p hp =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hp)
  refine ⟨hu2, hL, h𝔟1, hkku, hV, hui.trans_le hcap, hVi.trans ((hmono 2 (by norm_num)).trans ?_),
    hVi.trans ((hmono 9 (by norm_num)).trans ?_), hVi.trans ((hmono 1 (by norm_num)).trans ?_)⟩
  · calc (u ^ 2)⁻¹ = u⁻¹ * u⁻¹ := by rw [← mul_inv, sq]
      _ ≤ _ := mul_le_mul (hpow _ (by norm_num [dExp]) (by norm_num [dExp])) hcap hui.le
        (Real.rpow_nonneg h𝔟.le _)
  · calc (u ^ 9)⁻¹ = (u ^ 8)⁻¹ * u⁻¹ := by rw [← mul_inv, ← pow_succ]
      _ ≤ _ := mul_le_mul hΛ hcap hui.le (zpow_nonneg (by linarith) _)
  · rw [pow_one]; exact hcap

/-- One step from a state with the hypotheses of §19.1 [inw:13.1], between the cuts of
§19.2 [inw:13.2] and below the cap: on the cut draws both charges move by at most the inverse
volume, and the four integrals over the cut draws have the bounds of (20.2) [eq:W24]. -/
private theorem listStage_node (C₁ CL c₀ Ab B₀ aρ : ℝ) (hC₁ : 1 ≤ C₁) (hCL : 0 < CL)
    (hc₀ : 0 < c₀) (hAb : 1 ≤ Ab) (hB₀ : 31 ≤ B₀) (haρ : 19 ≤ aρ) :
    ∃ C Ag u₀ : ℝ, 1 ≤ C ∧ ∀ u γ 𝔟 : ℝ, u₀ ≤ u → 0 < γ → γ * u ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * u →
    u ≤ 𝔟 ^ Ab → ∀ (l : ℕ) [NeZero l], u ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E Y : ℝ), RealSym H0 → |E| ≤ 4 → c₀ ≤ Y → Y ≤ 1 →
    ∀ (Z : Site l → ℝ) (s s' : ℝ) (νo : Option (Site l → ℂ)), 0 ≤ s → s < s' →
    s' ≤ 60 * Real.log u → s' - s ≤ ((l : ℝ) ^ 2) ^ (-Ag) →
    ∀ (kk : ℕ) (q : Src l kk), 1 ≤ kk → (kk : ℝ) ≤ CL * u * 𝔟 ^ (-(0.04 : ℝ)) →
    (∀ v : Fin kk → ℝ, ∑ x, (q.1 *ᵥ v) x ^ 2 ≤ u ^ 2 * ∑ j, v j ^ 2) →
    let d := baseData H0 E u γ Y (Z, s) (νo.getD 0)
    let v := remVar γ s - remVar γ s'
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let X : (Site l → ℝ) → RespData l := fun w =>
      baseData H0 E u γ Y (Z + Real.sqrt v • w, s')
        ((νo.bind (baseStep H0 E γ ρ (Z + Real.sqrt v • w, s'))).getD 0)
    let Cut := gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ))
    let I : ((Site l → ℝ) → ℝ) → ℝ := fun f => ∫ w, Cut.indicator f w ∂stdGauss (Site l)
    let e := 2 * (𝔟 ^ (-(dExp / 20000)) * listCap kk 𝔟)
    ListState d C₁ 𝔟 → ListClip d (Real.log u ^ (-4 : ℤ)) q → listF d q.1 ≤ listCap kk 𝔟 →
    (∀ w ∈ Cut, |listF (X w) q.1 - listF d q.1| ≤ ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) ∧
      |srcH (X w) q - srcH d q| ≤ ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) ∧
    I (fun w => listF (X w) q.1 - listF d q.1) ≤ (s' - s) * (-listF d q.1 + e) ∧
    I (fun w => (listF (X w) q.1 - listF d q.1) ^ 2) ≤ (s' - s) * e ∧
    I (fun w => srcH (X w) q - srcH d q) ≤ (s' - s) * (C * listCap kk 𝔟) ∧
    I (fun w => (srcH (X w) q - srcH d q) ^ 2) ≤
      (s' - s) * (C * (Real.log u ^ (-8 : ℤ) * listCap kk 𝔟)) := by
  obtain ⟨Ag, u₁, hmom⟩ := listStep_moments (max C₁ (1 / c₀)) B₀ aρ (le_max_of_le_left hC₁) hB₀ haρ
  obtain ⟨C, u₂, hC, hcap⟩ := listDrift_cap C₁ CL Ab hC₁ hCL hAb
  obtain ⟨u₃, hsize⟩ := listStage_size CL Ab hCL hAb
  refine ⟨C + 1, Ag, max u₁ (max u₂ u₃), by linarith, ?_⟩
  intro u γ 𝔟 hu hγ hγu h𝔟 h𝔟u hub l _ hl hl' H0 E Y hH hE hY hY1 Z s s' νo hs hss hs' hmesh kk q
    hkk hkkL hq d v ρ X Cut I e hst hclip hF
  obtain ⟨hu2, hL, h𝔟1, hkku, -, hcap0, hV1, hV2, hV3⟩ :=
    hsize u γ 𝔟 ((le_max_right _ _).trans ((le_max_right _ _).trans hu)) hγ hγu h𝔟 h𝔟u hub l hl kk
      hkk hkkL
  have hu0 : 0 < u := by linarith
  have hY0 : 0 < Y := hc₀.trans_le hY
  have hroot : IsPositiveRoot (respHam' H0 Z) E (remVar γ s) (νo.getD 0) :=
    listStage_root_of (p := (Z, s)) hY0 hst.1
  obtain ⟨ν, hν⟩ : ∃ ν, νo = some ν := by
    cases hν : νo with
    | none =>
      rw [hν] at hroot
      have h := hroot.2.2 0
      simp at h
    | some ν => exact ⟨ν, rfl⟩
  subst hν
  have hmC : 1 / max C₁ (1 / c₀) ≤ Y := by
    refine le_trans ?_ hY
    rw [one_div_le (lt_max_of_lt_left (by linarith)) hc₀]
    exact le_max_right _ _
  have hm := hmom u γ ((le_max_left _ _).trans hu) hγ hγu l hl hl' H0 E Y hH hE hmC
    (hY1.trans (le_max_of_le_left hC₁)) Z s s' ν hs hss hs' hmesh hroot kk q hkk hkku hclip.1
    hclip.2.1 hq hst.1 hst.2.1 hst.2.2.1
    (fun x => (hst.2.2.2.1 x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (le_max_left _ _) 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    (hst.2.2.2.2.1.trans (Real.rpow_le_one_of_one_le_of_nonpos h𝔟1 (by norm_num [dExp])))
  obtain ⟨m1, m2, m3, m4, m5⟩ := hm
  have hKm : u ≤ d.m := by
    change u ≤ u / Y
    rw [le_div_iff₀ hY0]
    nlinarith
  obtain ⟨c1, c2, c3, c4⟩ := hcap u 𝔟 ((le_max_left _ _).trans ((le_max_right _ _).trans hu)) h𝔟
    h𝔟u hub l kk d q hkk hkkL hKm hst hclip hF
  have hΔ : 0 < s' - s := by linarith
  refine ⟨fun w hw => (m1 w hw).2, ?_, ?_, ?_, ?_⟩
  · have h1 := (abs_le.1 m2).2
    have h2 : (s' - s) * (d.m * driftI d q.1 + ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) ≤
        (s' - s) * (-listF d q.1 + e) :=
      mul_le_mul_of_nonneg_left (by simp only [e]; linarith) hΔ.le
    refine le_trans ?_ h2
    rw [mul_add]
    exact sub_le_iff_le_add'.1 h1
  · have h1 := (abs_le.1 m3).2
    have h2 : (s' - s) * (listBrF d q.1 + ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) ≤ (s' - s) * e :=
      mul_le_mul_of_nonneg_left (by simp only [e]; linarith) hΔ.le
    refine le_trans ?_ h2
    rw [mul_add]
    exact sub_le_iff_le_add'.1 h1
  · have h1 := (abs_le.1 m4).2
    have h2 : (s' - s) * (driftH d q + ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) ≤
        (s' - s) * ((C + 1) * listCap kk 𝔟) := mul_le_mul_of_nonneg_left (by linarith) hΔ.le
    refine le_trans ?_ h2
    rw [mul_add]
    exact sub_le_iff_le_add'.1 h1
  · have h1 := (abs_le.1 m5).2
    have h2 : (s' - s) * (listBrH d q + ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) ≤
        (s' - s) * ((C + 1) * (Real.log u ^ (-8 : ℤ) * listCap kk 𝔟)) :=
      mul_le_mul_of_nonneg_left (by linarith) hΔ.le
    refine le_trans ?_ h2
    rw [mul_add]
    exact sub_le_iff_le_add'.1 h1

/-! ### The charges along one history -/

/-- The recursion of §20.2 [sub:closure-4] along one history: if the uncut increments of `F` and
`H` are at most `Δ(−F + e)` and `Δc_H` plus the increments of two sums below `a_F` and `a_H`, then
`F` stays below the cap, decays, and the cuts lose at most
`(c_H∑Δ + a_H)/δ² + F_cap/4 + e∑Δ + a_F` directions. -/
private theorem listStage_det {l : ℕ} [NeZero l] {kk : ℕ} {ds : ℕ → RespData l}
    {S : Matrix (Site l) (Fin kk) ℝ} {P : Matrix (Fin kk) (Fin kk) ℝ} {δ cap e aF aH cH : ℝ}
    {r : ℕ} {Δ N N' : ℕ → ℝ} (hP : IsOrthProj P) (hSP : S * P = S)
    (hd : ∀ i ≤ r, SrcRoot (ds i)) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hG : srcGram (ds 0) S = P)
    (hF0 : listF (ds 0) S ≤ cap / 4) (he : 0 ≤ e) (hΔ : ∀ i < r, 0 ≤ Δ i ∧ Δ i ≤ 1)
    (hN0 : N 0 = 0) (hN : ∀ j ≤ r, |N j| ≤ aF) (hN0' : N' 0 = 0) (hN' : ∀ j ≤ r, |N' j| ≤ aH)
    (hc : cap / 4 + e + 2 * aF ≤ cap)
    (hstep : ∀ i < r, ListClip (ds i) δ (S * listRun δ ds S P i, listRun δ ds S P i) →
      listF (ds i) (S * listRun δ ds S P i) ≤ cap →
      listF (ds (i + 1)) (S * listRun δ ds S P i) - listF (ds i) (S * listRun δ ds S P i) ≤
          Δ i * (-listF (ds i) (S * listRun δ ds S P i) + e) + (N (i + 1) - N i) ∧
        srcH (ds (i + 1)) (S * listRun δ ds S P i, listRun δ ds S P i) -
            srcH (ds i) (S * listRun δ ds S P i, listRun δ ds S P i) ≤
          Δ i * cH + (N' (i + 1) - N' i)) :
    (∀ i ≤ r, listF (ds i) (S * listRun δ ds S P i) ≤ cap) ∧
      listF (ds r) (S * listRun δ ds S P r) ≤
        Real.exp (-∑ i ∈ Finset.range r, Δ i) * (cap / 4) + e + 2 * aF ∧
      (P.rank : ℝ) - (listRun δ ds S P r).rank ≤
        (cH * (∑ i ∈ Finset.range r, Δ i) + aH) / δ ^ 2 +
          (cap / 4 + e * (∑ i ∈ Finset.range r, Δ i) + aF) := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ → Matrix (Fin kk) (Fin kk) ℝ, R = listRun δ ds S P := ⟨_, rfl⟩
  have hR0 : R 0 = listDel δ (ds 0) S P := by rw [hR]; rfl
  have hRs : ∀ i, R (i + 1) = listDel δ (ds (i + 1)) S (R i) := fun i => by rw [hR]; rfl
  rw [← hR] at hstep ⊢
  -- the projections and the clip
  have hproj : ∀ i ≤ r, IsOrthProj (R i) ∧ ListClip (ds i) δ (S * R i, R i) := by
    intro i
    induction i with
    | zero =>
      intro h
      have h1 := listCharge_del (hd 0 h) S hP hδ hδ1
      rw [← hR0] at h1
      exact ⟨h1.1, h1.1, by rw [Matrix.mul_assoc, h1.1.2], h1.2.2.1, h1.2.2.2.1⟩
    | succ i ih =>
      intro h
      have h1 := listCharge_del (hd (i + 1) h) S (ih (by omega)).1 hδ hδ1
      rw [← hRs] at h1
      exact ⟨h1.1, h1.1, by rw [Matrix.mul_assoc, h1.1.2], h1.2.2.1, h1.2.2.2.1⟩
  have hnn : ∀ d : RespData l, SrcRoot d → ∀ S' : Matrix (Site l) (Fin kk) ℝ, 0 ≤ listF d S' :=
    fun d hd' S' => by
      have h1 : IsOrthProj (1 : Matrix (Fin kk) (Fin kk) ℝ) := ⟨isSymm_one, Matrix.one_mul 1⟩
      have h := (listCharge_mono hd' S' h1 h1 (Matrix.one_mul 1)).1
      rwa [Matrix.mul_one] at h
  have hHnn : ∀ (d : RespData l) (q : Src l kk), 0 ≤ srcH d q := fun d q =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun i => listF (ds i) (S * R i) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, H = fun i => srcH (ds i) (S * R i, R i) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, D = fun i =>
    listF (ds (i + 1)) (S * R i) - listF (ds (i + 1)) (S * R (i + 1)) := ⟨_, rfl⟩
  have hFi : ∀ i, F i = listF (ds i) (S * R i) := fun i => by rw [hF]
  have hHi : ∀ i, H i = srcH (ds i) (S * R i, R i) := fun i => by rw [hH]
  have hDi : ∀ i, D i = listF (ds (i + 1)) (S * R i) - listF (ds (i + 1)) (S * R (i + 1)) :=
    fun i => by rw [hD]
  have hFnn : ∀ i ≤ r, 0 ≤ F i := fun i hi => by rw [hFi]; exact hnn _ (hd i hi) _
  -- the first cut
  have h0 := listCharge_del (hd 0 (Nat.zero_le r)) S hP hδ hδ1
  rw [← hR0] at h0
  obtain ⟨-, -, -, -, h0F, h0H, h0r⟩ := h0
  rw [hSP] at h0F h0H h0r
  rw [← hFi] at h0F h0r
  rw [← hHi] at h0H h0r
  have h0z : srcH (ds 0) (S, P) = 0 := by
    simp only [srcH, hG, sub_self, Matrix.zero_apply]
    simp
  rw [h0z] at h0r
  -- the later cuts
  have hcut : ∀ i < r, 0 ≤ D i ∧ (((R i).rank : ℝ) - (R (i + 1)).rank ≤
      (srcH (ds (i + 1)) (S * R i, R i) - H (i + 1)) / δ ^ 2 + D i) := fun i hi => by
    have h1 := listCharge_del (hd (i + 1) hi) S (hproj i hi.le).1 hδ hδ1
    rw [← hRs] at h1
    obtain ⟨-, -, -, -, h2, -, h3⟩ := h1
    rw [hDi, hHi]
    exact ⟨sub_nonneg.2 h2, h3⟩
  -- the recursion below the cap
  have hrec : ∀ i < r, F i ≤ cap →
      F (i + 1) ≤ (1 - Δ i) * F i + Δ i * e + (N (i + 1) - N i) - D i := fun i hi h => by
    rw [hFi] at h
    have h1 := (hstep i hi (hproj i hi.le).2 h).1
    rw [hDi, hFi (i + 1), hFi i]
    linarith
  have haF : 0 ≤ aF := (abs_nonneg _).trans (hN 0 (Nat.zero_le _))
  have hF4 : F 0 ≤ cap / 4 := h0F.trans hF0
  have hcap0 : 0 ≤ cap := by linarith [hFnn 0 (Nat.zero_le _)]
  have hsum0 : ∀ i ≤ r, 0 ≤ ∑ j ∈ Finset.range i, Δ j := fun i hi =>
    Finset.sum_nonneg fun j hj => (hΔ j ((Finset.mem_range.1 hj).trans_le hi)).1
  have hbelow : ∀ i ≤ r, ∀ j ≤ i, F j ≤ cap := by
    intro i
    induction i with
    | zero =>
      intro _ j hj
      obtain rfl : j = 0 := by omega
      linarith
    | succ i ih =>
      intro hi j hj
      have ih' := ih (by omega)
      have h1 := (listStage_damped (n := i + 1) (F := F) (τ := Δ) (D := D) (N := N) he
        (fun a ha => hΔ a (by omega)) (fun a ha => (hcut a (by omega)).1)
        (fun a ha => hFnn a (by omega)) (fun a ha => hrec a (by omega) (ih' a (by omega)))
        (fun a ha => by rw [hN0, sub_zero]; exact hN a (by omega)) j hj).1
      have h2 : Real.exp (-∑ a ∈ Finset.range j, Δ a) * F 0 ≤ F 0 :=
        mul_le_of_le_one_left (hFnn 0 (Nat.zero_le _))
          (Real.exp_le_one_iff.2 (neg_nonpos.2 (hsum0 j (hj.trans hi))))
      linarith
  have hcapi := hbelow r le_rfl
  obtain ⟨d1, d2⟩ := listStage_damped (n := r) (F := F) (τ := Δ) (D := D) (N := N) he hΔ
    (fun a ha => (hcut a ha).1) hFnn (fun a ha => hrec a ha (hcapi a ha.le))
    (fun a ha => by rw [hN0, sub_zero]; exact hN a ha) r le_rfl
  refine ⟨fun i hi => by rw [← hFi]; exact hcapi i hi, ?_, ?_⟩
  · rw [← hFi]
    have h2 := mul_le_mul_of_nonneg_left hF4 (Real.exp_pos (-∑ a ∈ Finset.range r, Δ a)).le
    linarith
  · -- the lost directions
    have hδ2 : 0 < δ ^ 2 := by positivity
    have key : ∀ i ≤ r, (P.rank : ℝ) - (R i).rank ≤
        (cH * (∑ j ∈ Finset.range i, Δ j) + N' i - H i) / δ ^ 2 +
          (listF (ds 0) S - F 0 + ∑ j ∈ Finset.range i, D j) := by
      intro i
      induction i with
      | zero =>
        intro _
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, hN0']
        exact h0r
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := (hcut i hi).2
        have h3 : listF (ds i) (S * R i) ≤ cap := by rw [← hFi]; exact hcapi i (by omega)
        have h4 := (hstep i hi (hproj i (by omega)).2 h3).2
        rw [← hHi] at h4
        have h5 : (srcH (ds (i + 1)) (S * R i, R i) - H (i + 1)) / δ ^ 2 ≤
            (H i + Δ i * cH + (N' (i + 1) - N' i) - H (i + 1)) / δ ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) hδ2.le
        have h6 : (cH * (∑ j ∈ Finset.range (i + 1), Δ j) + N' (i + 1) - H (i + 1)) / δ ^ 2 =
            (cH * (∑ j ∈ Finset.range i, Δ j) + N' i - H i) / δ ^ 2 +
              (H i + Δ i * cH + (N' (i + 1) - N' i) - H (i + 1)) / δ ^ 2 := by
          rw [Finset.sum_range_succ, ← add_div]
          congr 1
          ring
        rw [h6, Finset.sum_range_succ]
        linarith
    refine (key r le_rfl).trans (add_le_add (div_le_div_of_nonneg_right ?_ hδ2.le) ?_)
    · have h1 := (abs_le.1 (hN' r le_rfl)).2
      have h2 : 0 ≤ H r := by rw [hHi]; exact hHnn _ _
      linarith
    · linarith

/-! ### The fluctuations of the two charges -/

section Core

variable {l : ℕ} [NeZero l] {kk n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- A function of the past does not see the frozen part. -/
private theorem listStage_agree (s₀ : ∀ k, Ωs k) {κ : ℕ} {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] {f : GridSpace (Site l) n Ωs → β} (hf : Measurable[gridPast κ] f)
    (ω : GridSpace (Site l) n Ωs) (w : Site l → ℝ) : f (stageEst_put s₀ κ ω w) = f ω := by
  set h : Bool → GridSpace (Site l) n Ωs := fun b => if b then stageEst_put s₀ κ ω w else ω
    with hh
  have key : @Measurable Bool _ ⊥ (gridPast κ) h := by
    rw [measurable_iff_comap_le]
    simp only [gridPast, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp]
    refine sup_le (iSup₂_le fun k hk => ?_) (iSup₂_le fun j hj => ?_)
    · have e : (fun ω : GridSpace (Site l) n Ωs => ω.1 k) ∘ h = fun _ => ω.1 k := by
        funext b
        cases b <;> simp [hh, stageEst_put, hk]
      rw [e, MeasurableSpace.comap_const]
    · have e : (fun ω : GridSpace (Site l) n Ωs => ω.2.1 j) ∘ h = fun _ => ω.2.1 j := by
        funext b
        cases b <;> simp [hh, stageEst_put, hj]
      rw [e, MeasurableSpace.comap_const]
  have h2 : @Measurable Bool _ ⊥ _ (f ∘ h) := hf.comp key
  have h3 := h2 (measurableSet_singleton (f ω))
  rw [MeasurableSpace.measurableSet_bot_iff] at h3
  have h4 : false ∈ (f ∘ h) ⁻¹' {f ω} := by simp [hh]
  have h5 : true ∈ (f ∘ h) ⁻¹' {f ω} := by
    rcases h3 with h3 | h3
    · rw [h3] at h4; exact absurd h4 (Set.notMem_empty _)
    · rw [h3]; exact Set.mem_univ _
  simpa [hh] using h5

/-- The projections of a source depend on the states up to their node only. -/
private theorem listStage_run_congr (δ : ℝ) {ds ds' : ℕ → RespData l}
    (S : Matrix (Site l) (Fin kk) ℝ) (P : Matrix (Fin kk) (Fin kk) ℝ) {i : ℕ}
    (h : ∀ i' ≤ i, ds' i' = ds i') : listRun δ ds' S P i = listRun δ ds S P i := by
  induction i with
  | zero => simp only [listRun, h 0 le_rfl]
  | succ i ih => simp only [listRun, h (i + 1) le_rfl, ih fun i' hi' => h i' (by omega)]

/-- The fluctuations of `F` and `H` on a run of `r` steps: off a set that is small given every past
event, the uncut increments at the nodes with the step bounds are at most their drift bounds plus
the increments of two sums that stay below `a_F` and `a_H`. -/
private theorem listStage_core (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (s₀ : ∀ k, Ωs k) {k₀ r : ℕ} (hn : k₀ + r ≤ n) {D : GridSpace (Site l) n Ωs → ℕ → RespData l}
    {q : GridSpace (Site l) n Ωs → Src l kk}
    {X : GridSpace (Site l) n Ωs → ℕ → (Site l → ℝ) → RespData l} {δ cap e B bF cH bH aF aH : ℝ}
    {x Δ T : ℕ → ℝ} {St : GridSpace (Site l) n Ωs → ℕ → Prop}
    (hB : 0 ≤ B) (hbF : 0 ≤ bF) (hbH : 0 ≤ bH) (hΔ : ∀ i, 0 ≤ Δ i) (haF : 0 ≤ aF) (haH : 0 ≤ aH)
    (hDput : ∀ i < r, ∀ ω w, ∀ i' ≤ i, D (stageEst_put s₀ (k₀ + i) ω w) i' = D ω i')
    (hqput : ∀ i < r, ∀ ω w, q (stageEst_put s₀ (k₀ + i) ω w) = q ω)
    (hX : ∀ i < r, ∀ ω w, D (stageEst_put s₀ (k₀ + i) ω w) (i + 1) = X ω i w)
    (hX0 : ∀ i < r, ∀ ω, D ω (i + 1) = X ω i (drawAt ω (k₀ + i)))
    (hm : ∀ i ≤ r, ∀ i' ≤ i,
      (Measurable[gridPast (k₀ + i)] fun ω =>
        listF (D ω i) ((q ω).1 * listRun δ (D ω) (q ω).1 (q ω).2 i')) ∧
      Measurable[gridPast (k₀ + i)] fun ω =>
        srcH (D ω i) ((q ω).1 * listRun δ (D ω) (q ω).1 (q ω).2 i',
          listRun δ (D ω) (q ω).1 (q ω).2 i'))
    (hT : ∀ i < r, (stdGauss (Site l)).real (gaussFreezeSet (ι := Site l) (x i))ᶜ ≤ T i)
    (hnode : ∀ ω, ∀ i < r, St ω i →
      let R := listRun δ (D ω) (q ω).1 (q ω).2 i
      let Cut := gaussFreezeSet (ι := Site l) (x i)
      let I : ((Site l → ℝ) → ℝ) → ℝ := fun f => ∫ w, Cut.indicator f w ∂stdGauss (Site l)
      ListClip (D ω i) δ ((q ω).1 * R, R) → listF (D ω i) ((q ω).1 * R) ≤ cap →
      (∀ w ∈ Cut, |listF (X ω i w) ((q ω).1 * R) - listF (D ω i) ((q ω).1 * R)| ≤ B ∧
        |srcH (X ω i w) ((q ω).1 * R, R) - srcH (D ω i) ((q ω).1 * R, R)| ≤ B) ∧
      I (fun w => listF (X ω i w) ((q ω).1 * R) - listF (D ω i) ((q ω).1 * R)) ≤
        Δ i * (-listF (D ω i) ((q ω).1 * R) + e) ∧
      I (fun w => (listF (X ω i w) ((q ω).1 * R) - listF (D ω i) ((q ω).1 * R)) ^ 2) ≤
        Δ i * bF ∧
      I (fun w => srcH (X ω i w) ((q ω).1 * R, R) - srcH (D ω i) ((q ω).1 * R, R)) ≤ Δ i * cH ∧
      I (fun w => (srcH (X ω i w) ((q ω).1 * R, R) - srcH (D ω i) ((q ω).1 * R, R)) ^ 2) ≤
        Δ i * bH) :
    ∃ Bad : Set (GridSpace (Site l) n Ωs), (∀ E, MeasurableSet[gridPast k₀] E →
        gridMeasure P (E ∩ Bad) ≤ (ENNReal.ofReal (2 * Real.exp (-aF ^ 2 /
            (2 * ((∑ j ∈ Finset.range r, Δ j * bF) + 4 * B * aF)))) +
          ENNReal.ofReal (2 * Real.exp (-aH ^ 2 /
            (2 * ((∑ j ∈ Finset.range r, Δ j * bH) + 4 * B * aH)))) +
          ENNReal.ofReal (∑ j ∈ Finset.range r, T j)) * gridMeasure P E) ∧
      ∀ ω ∉ Bad, ∃ N N' : ℕ → ℝ, N 0 = 0 ∧ (∀ j ≤ r, |N j| ≤ aF) ∧ N' 0 = 0 ∧
        (∀ j ≤ r, |N' j| ≤ aH) ∧ ∀ i < r, St ω i →
        ListClip (D ω i) δ ((q ω).1 * listRun δ (D ω) (q ω).1 (q ω).2 i,
          listRun δ (D ω) (q ω).1 (q ω).2 i) →
        listF (D ω i) ((q ω).1 * listRun δ (D ω) (q ω).1 (q ω).2 i) ≤ cap →
        listF (D ω (i + 1)) ((q ω).1 * listRun δ (D ω) (q ω).1 (q ω).2 i) -
            listF (D ω i) ((q ω).1 * listRun δ (D ω) (q ω).1 (q ω).2 i) ≤
          Δ i * (-listF (D ω i) ((q ω).1 * listRun δ (D ω) (q ω).1 (q ω).2 i) + e) +
            (N (i + 1) - N i) ∧
        srcH (D ω (i + 1)) ((q ω).1 * listRun δ (D ω) (q ω).1 (q ω).2 i,
              listRun δ (D ω) (q ω).1 (q ω).2 i) -
            srcH (D ω i) ((q ω).1 * listRun δ (D ω) (q ω).1 (q ω).2 i,
              listRun δ (D ω) (q ω).1 (q ω).2 i) ≤
          Δ i * cH + (N' (i + 1) - N' i) := by
  -- the projection at node `i`, the two charges there and their uncut increments
  obtain ⟨R, hR⟩ : ∃ R : ℕ → GridSpace (Site l) n Ωs → Matrix (Fin kk) (Fin kk) ℝ,
    R = fun i ω => listRun δ (D ω) (q ω).1 (q ω).2 i := ⟨_, rfl⟩
  have hRi : ∀ i ω, listRun δ (D ω) (q ω).1 (q ω).2 i = R i ω := fun i ω => by rw [hR]
  simp only [hRi] at hm hnode ⊢
  have hRput : ∀ i < r, ∀ ω w, R i (stageEst_put s₀ (k₀ + i) ω w) = R i ω := fun i hi ω w => by
    rw [← hRi, ← hRi, hqput i hi]
    exact listStage_run_congr δ _ _ (hDput i hi ω w)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → GridSpace (Site l) n Ωs → ℝ,
    f = fun i ω => listF (D ω i) ((q ω).1 * R i ω) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ → GridSpace (Site l) n Ωs → ℝ,
    h = fun i ω => srcH (D ω i) ((q ω).1 * R i ω, R i ω) := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ → GridSpace (Site l) n Ωs → ℝ,
    ξ = fun i ω => listF (D ω (i + 1)) ((q ω).1 * R i ω) - f i ω := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℕ → GridSpace (Site l) n Ωs → ℝ,
    ζ = fun i ω => srcH (D ω (i + 1)) ((q ω).1 * R i ω, R i ω) - h i ω := ⟨_, rfl⟩
  have hfi : ∀ i ω, listF (D ω i) ((q ω).1 * R i ω) = f i ω := fun i ω => by rw [hf]
  have hhi : ∀ i ω, srcH (D ω i) ((q ω).1 * R i ω, R i ω) = h i ω := fun i ω => by rw [hh]
  have hξi : ∀ i ω, ξ i ω = listF (D ω (i + 1)) ((q ω).1 * R i ω) - f i ω := fun i ω => by
    rw [hξ]
  have hζi : ∀ i ω, ζ i ω = srcH (D ω (i + 1)) ((q ω).1 * R i ω, R i ω) - h i ω := fun i ω => by
    rw [hζ]
  simp only [hfi, hhi] at hnode ⊢
  -- the increments at the frozen history
  have hfput : ∀ i < r, ∀ ω w, f i (stageEst_put s₀ (k₀ + i) ω w) = f i ω := fun i hi ω w => by
    rw [← hfi, ← hfi, hRput i hi, hqput i hi, hDput i hi ω w i le_rfl]
  have hhput : ∀ i < r, ∀ ω w, h i (stageEst_put s₀ (k₀ + i) ω w) = h i ω := fun i hi ω w => by
    rw [← hhi, ← hhi, hRput i hi, hqput i hi, hDput i hi ω w i le_rfl]
  have hξput : ∀ i < r, ∀ ω w, ξ i (stageEst_put s₀ (k₀ + i) ω w) =
      listF (X ω i w) ((q ω).1 * R i ω) - f i ω := fun i hi ω w => by
    rw [hξi, hfput i hi, hRput i hi, hqput i hi, hX i hi]
  have hζput : ∀ i < r, ∀ ω w, ζ i (stageEst_put s₀ (k₀ + i) ω w) =
      srcH (X ω i w) ((q ω).1 * R i ω, R i ω) - h i ω := fun i hi ω w => by
    rw [hζi, hhput i hi, hRput i hi, hqput i hi, hX i hi]
  have hξself : ∀ i < r, ∀ ω, ξ i (stageEst_put s₀ (k₀ + i) ω (drawAt ω (k₀ + i))) = ξ i ω :=
    fun i hi ω => by rw [hξput i hi, hξi, hX0 i hi]
  have hζself : ∀ i < r, ∀ ω, ζ i (stageEst_put s₀ (k₀ + i) ω (drawAt ω (k₀ + i))) = ζ i ω :=
    fun i hi ω => by rw [hζput i hi, hζi, hX0 i hi]
  -- measurability
  have hle : ∀ i, gridPast (ι := Site l) (n := n) (Ωs := Ωs) (k₀ + i) ≤ gridPast (k₀ + (i + 1)) :=
    fun i => gridPast_mono (by omega)
  have hfm : ∀ i ≤ r, Measurable[gridPast (k₀ + i)] (f i) := fun i hi => by
    rw [hf]; exact (hm i hi i le_rfl).1
  have hhm : ∀ i ≤ r, Measurable[gridPast (k₀ + i)] (h i) := fun i hi => by
    rw [hh]; exact (hm i hi i le_rfl).2
  have hξm : ∀ i < r, Measurable[gridPast (k₀ + (i + 1))] (ξ i) := fun i hi => by
    rw [hξ]
    exact (hm (i + 1) hi i (Nat.le_succ i)).1.sub ((hfm i hi.le).mono (hle i) le_rfl)
  have hζm : ∀ i < r, Measurable[gridPast (k₀ + (i + 1))] (ζ i) := fun i hi => by
    rw [hζ]
    exact (hm (i + 1) hi i (Nat.le_succ i)).2.sub ((hhm i hi.le).mono (hle i) le_rfl)
  -- the cut event of one step
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Set (GridSpace (Site l) n Ωs), G = fun i =>
    {ω | drawAt ω (k₀ + i) ∈ gaussFreezeSet (ι := Site l) (x i) ∧ |ξ i ω| ≤ B ∧ |ζ i ω| ≤ B} :=
    ⟨_, rfl⟩
  have hGi : ∀ i ω, ω ∈ G i ↔ drawAt ω (k₀ + i) ∈ gaussFreezeSet (ι := Site l) (x i) ∧
      |ξ i ω| ≤ B ∧ |ζ i ω| ≤ B := fun i ω => by rw [hG]; exact Iff.rfl
  have hGm : ∀ i < r, MeasurableSet[gridPast (k₀ + (i + 1))] (G i) := fun i hi => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + (i + 1))
    have h1 : Measurable fun ω : GridSpace (Site l) n Ωs => drawAt ω (k₀ + i) :=
      listStage_draw_meas (k₀ + i)
    have h2 : MeasurableSet {ω : GridSpace (Site l) n Ωs | |ξ i ω| ≤ B} :=
      measurableSet_le (continuous_abs.measurable.comp (hξm i hi)) measurable_const
    have h3 : MeasurableSet {ω : GridSpace (Site l) n Ωs | |ζ i ω| ≤ B} :=
      measurableSet_le (continuous_abs.measurable.comp (hζm i hi)) measurable_const
    rw [hG]
    exact (h1 (listStage_freezeSet_meas (x i))).inter (h2.inter h3)
  have hGself : ∀ i < r, ∀ ω,
      stageEst_put s₀ (k₀ + i) ω (drawAt ω (k₀ + i)) ∈ G i ↔ ω ∈ G i := fun i hi ω => by
    rw [hGi, hGi, listStage_put_draw s₀ (by omega), hξself i hi, hζself i hi]
  -- the past event with the four bounds
  have hglob : ∀ i, gridPast (ι := Site l) (n := n) (Ωs := Ωs) i ≤
      (inferInstance : MeasurableSpace (GridSpace (Site l) n Ωs)) := gridPast_le
  have hξG : ∀ i < r, Measurable ((G i).indicator (ξ i)) := fun i hi =>
    ((hξm i hi).mono (hglob _) le_rfl).indicator (hglob _ _ (hGm i hi))
  have hξG2 : ∀ i < r, Measurable ((G i).indicator fun ω => ξ i ω ^ 2) := fun i hi =>
    (((hξm i hi).mono (hglob _) le_rfl).pow_const 2).indicator (hglob _ _ (hGm i hi))
  have hζG : ∀ i < r, Measurable ((G i).indicator (ζ i)) := fun i hi =>
    ((hζm i hi).mono (hglob _) le_rfl).indicator (hglob _ _ (hGm i hi))
  have hζG2 : ∀ i < r, Measurable ((G i).indicator fun ω => ζ i ω ^ 2) := fun i hi =>
    (((hζm i hi).mono (hglob _) le_rfl).pow_const 2).indicator (hglob _ _ (hGm i hi))
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set (GridSpace (Site l) n Ωs), A = fun i =>
    {ω | (∫ w, (G i).indicator (ξ i) (stageEst_put s₀ (k₀ + i) ω w) ∂stdGauss (Site l) ≤
        Δ i * (-f i ω + e) ∧
      ∫ w, (G i).indicator (fun ω => ξ i ω ^ 2) (stageEst_put s₀ (k₀ + i) ω w)
        ∂stdGauss (Site l) ≤ Δ i * bF) ∧
      (∫ w, (G i).indicator (ζ i) (stageEst_put s₀ (k₀ + i) ω w) ∂stdGauss (Site l) ≤
        Δ i * cH ∧
      ∫ w, (G i).indicator (fun ω => ζ i ω ^ 2) (stageEst_put s₀ (k₀ + i) ω w)
        ∂stdGauss (Site l) ≤ Δ i * bH)} := ⟨_, rfl⟩
  have hAm : ∀ i < r, MeasurableSet[gridPast (k₀ + i)] (A i) := fun i hi => by
    have m1 := listStage_freeze_meas s₀ (k₀ + i) (hξG i hi)
    have m2 := listStage_freeze_meas s₀ (k₀ + i) (hξG2 i hi)
    have m3 := listStage_freeze_meas s₀ (k₀ + i) (hζG i hi)
    have m4 := listStage_freeze_meas s₀ (k₀ + i) (hζG2 i hi)
    have m5 := hfm i hi.le
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + i)
    rw [hA]
    exact ((measurableSet_le m1 ((m5.neg.add_const e).const_mul (Δ i))).inter
      (measurableSet_le m2 measurable_const)).inter
      ((measurableSet_le m3 measurable_const).inter
        (measurableSet_le m4 measurable_const))
  -- the two sums and the draws outside the cuts
  obtain ⟨Bad₁, hb1, hg1⟩ := listStage_sum P s₀ hn (ξ := ξ) (A := A) (G := G)
    (D := fun i ω => Δ i * (-f i ω + e)) (c := fun i => Δ i * bF) hB
    (fun i => mul_nonneg (hΔ i) hbF) hξm hAm hGm hξself hGself
    (fun i _ ω hω => ((hGi i ω).1 hω).2.1) (fun i _ ω hω => by rw [hA] at hω; exact hω.1.1)
    (fun i _ ω hω => by rw [hA] at hω; exact hω.1.2) haF
  obtain ⟨Bad₂, hb2, hg2⟩ := listStage_sum P s₀ hn (ξ := ζ) (A := A) (G := G)
    (D := fun i _ => Δ i * cH) (c := fun i => Δ i * bH) hB
    (fun i => mul_nonneg (hΔ i) hbH) hζm hAm hGm hζself hGself
    (fun i _ ω hω => ((hGi i ω).1 hω).2.2) (fun i _ ω hω => by rw [hA] at hω; exact hω.2.1)
    (fun i _ ω hω => by rw [hA] at hω; exact hω.2.2) haH
  obtain ⟨Bad₃, hBad₃⟩ : ∃ Bad₃ : Set (GridSpace (Site l) n Ωs), Bad₃ =
    ⋃ i ∈ Finset.range r, {ω | drawAt ω (k₀ + i) ∈ (gaussFreezeSet (ι := Site l) (x i))ᶜ} :=
    ⟨_, rfl⟩
  refine ⟨Bad₁ ∪ Bad₂ ∪ Bad₃, fun E hE => ?_, fun ω hω => ?_⟩
  · have hb3 : gridMeasure P (E ∩ Bad₃) ≤
        ENNReal.ofReal (∑ j ∈ Finset.range r, T j) * gridMeasure P E := by
      rw [hBad₃, Set.inter_iUnion₂, ENNReal.ofReal_sum_of_nonneg fun i hi =>
        measureReal_nonneg.trans (hT i (Finset.mem_range.1 hi)), Finset.sum_mul]
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' := Finset.mem_range.1 hi
      have := listStage_grid_prob (ι := Site l) P
      have h := listStage_draw_tail P (show k₀ + i < n by omega)
        (listStage_freezeSet_meas (x i)).compl (gridPast_mono (Nat.le_add_right k₀ i) _ hE)
      rw [← ofReal_measureReal (μ := gridMeasure P) (s := E ∩ _) (measure_ne_top _ _), h,
        ENNReal.ofReal_mul measureReal_nonneg,
        ofReal_measureReal (μ := gridMeasure P) (measure_ne_top _ _)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hT i hi')) _
    rw [Set.inter_union_distrib_left, Set.inter_union_distrib_left, add_mul, add_mul]
    exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add (hb1 E hE) (hb2 E hE))) hb3)
  · simp only [Set.mem_union, not_or] at hω
    obtain ⟨⟨h1, h2⟩, h3⟩ := hω
    obtain ⟨N, n1, n2, n3⟩ := hg1 ω h1
    obtain ⟨N', n1', n2', n3'⟩ := hg2 ω h2
    refine ⟨N, N', n2, n1, n2', n1', fun i hi hSt hclip hF => ?_⟩
    have hdraw : drawAt ω (k₀ + i) ∈ gaussFreezeSet (ι := Site l) (x i) := by
      by_contra hc
      refine h3 ?_
      rw [hBad₃]
      exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) hc
    obtain ⟨m1, m2, m3, m4, m5⟩ := hnode ω i hi hSt hclip hF
    have hGput : ∀ w, stageEst_put s₀ (k₀ + i) ω w ∈ G i ↔
        w ∈ gaussFreezeSet (ι := Site l) (x i) := fun w => by
      rw [hGi, listStage_put_draw s₀ (by omega), hξput i hi, hζput i hi]
      exact ⟨fun h => h.1, fun h => ⟨h, m1 w h⟩⟩
    have hind : ∀ (φ : GridSpace (Site l) n Ωs → ℝ) (ψ : (Site l → ℝ) → ℝ),
        (∀ w, φ (stageEst_put s₀ (k₀ + i) ω w) = ψ w) → ∀ w,
        (G i).indicator φ (stageEst_put s₀ (k₀ + i) ω w) =
          (gaussFreezeSet (ι := Site l) (x i)).indicator ψ w := fun φ ψ hφ w => by
      by_cases hw : w ∈ gaussFreezeSet (ι := Site l) (x i)
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem ((hGput w).2 hw), hφ]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt (hGput w).1 hw)]
    have hAω : ω ∈ A i := by
      rw [hA]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · simp only [hind _ _ (hξput i hi ω)]; exact m2
      · simp only [hind (fun ω => ξ i ω ^ 2) _ fun w => congrArg (· ^ 2) (hξput i hi ω w)]
        exact m3
      · simp only [hind _ _ (hζput i hi ω)]; exact m4
      · simp only [hind (fun ω => ζ i ω ^ 2) _ fun w => congrArg (· ^ 2) (hζput i hi ω w)]
        exact m5
    have hGω : ω ∈ G i := by
      rw [← hGself i hi]
      exact (hGput _).2 hdraw
    have h4 := n3 i hi hAω hGω
    have h5 := n3' i hi hAω hGω
    rw [hξi] at h4
    rw [hζi] at h5
    exact ⟨h4, h5⟩

end Core

/-! ### The numbers of one run -/

/-- The numbers of §20.2 [sub:closure-4] for a run of length at most `60 log u`: the bracket and
the level of `F` against the cap, the lost directions, and the draws outside the cuts. -/
private theorem listStage_nums (C CL Ab b : ℝ) (hC : 1 ≤ C) (hCL : 0 < CL) (hAb : 1 ≤ Ab) :
    ∃ u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u → 0 < γ → γ * u ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab →
    ∀ l : ℕ, u ^ 63 ≤ γ * (l : ℝ) ^ 2 → ∀ kk : ℕ, 1 ≤ kk →
    (kk : ℝ) ≤ CL * u * 𝔟 ^ (-(0.04 : ℝ)) →
    b ≤ u ∧ 2 ≤ Real.log u ∧ 1 ≤ (l : ℝ) ^ 2 ∧ 𝔟 ^ (-dExp) ≤ 1 / 4 ∧
      𝔟 ^ (-(dExp / 20000)) ≤ 1 / 64 ∧
      ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) ≤ 𝔟 ^ (-(dExp / 20000)) ∧
      ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) * kk ≤ Real.log u ^ (-8 : ℤ) * listCap kk 𝔟 ∧
      C * listCap kk 𝔟 * (60 * Real.log u) ≤
        Real.log u ^ (-8 : ℤ) * (kk * Real.log u ^ (-4 : ℤ) / 2) ∧
      listCap kk 𝔟 * (121 * Real.log u) ≤ kk * Real.log u ^ (-4 : ℤ) ∧
      (l : ℝ) ^ 2 * (2 * (Real.exp (-((l : ℝ) ^ 2 / 4)) * (4 ^ 6 * 720 * (60 * Real.log u)))) ≤
        Real.exp (-(kk * 𝔟 ^ (dExp / 80000))) / 2 := by
  have hd0 : 0 < dExp := by norm_num [dExp]
  have hAb0 : 0 < Ab := by linarith
  have ha : 0 < dExp / 40000 / Ab := by positivity
  obtain ⟨u₁, h₁⟩ := listStage_size CL Ab hCL hAb
  obtain ⟨u₂, h₂⟩ := Filter.eventually_atTop.1
    ((((listStage_small hAb hd0 (show (0 : ℝ) < 1 / 4 by norm_num)).and
      (listStage_small hAb (show 0 < dExp / 20000 by positivity)
        (show (0 : ℝ) < 1 / 64 by norm_num))).and
      ((listStage_log (120 * C) 13 ha).and (listStage_log 121 5 ha))).and
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).eventually
        (eventually_le_nhds (show (0 : ℝ) < 1 / (4 * 8 * (4 ^ 6 * 720 * 60)) by norm_num))).and
      ((Filter.eventually_ge_atTop (Real.exp 2)).and (Filter.eventually_ge_atTop b))))
  refine ⟨max u₁ u₂, fun u γ 𝔟 hu hγ hγu h𝔟 h𝔟u hub l hl kk hkk hkkL => ?_⟩
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5, a6, a7⟩ := h₂ u ((le_max_right _ _).trans hu)
  obtain ⟨hu2, -, h𝔟1, hkku, hV, hcap0, -, -, -⟩ :=
    h₁ u γ 𝔟 ((le_max_left _ _).trans hu) hγ hγu h𝔟 h𝔟u hub l hl kk hkk hkkL
  have hu0 : 0 < u := by linarith
  have hL : 2 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 a6
  have hL0 : 0 < Real.log u := by linarith
  have hLu : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
  have hk1 : (1 : ℝ) ≤ kk := by exact_mod_cast hkk
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := le_trans (one_le_pow₀ (by linarith)) hV
  have hVi : ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) ≤ (u ^ 63)⁻¹ := by
    rw [Real.rpow_neg_one]
    exact inv_anti₀ (by positivity) hV
  have hpow : ∀ e : ℝ, 0 ≤ e → e ≤ 1 / 2 → 𝔟 ^ e ≤ u := fun e he he1 => by
    calc 𝔟 ^ e ≤ (u ^ 2) ^ e := Real.rpow_le_rpow h𝔟.le (by nlinarith) he
      _ ≤ (u ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by nlinarith) he1
      _ = u := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
        norm_num
  have hpow' : ∀ e : ℝ, 0 ≤ e → e ≤ 1 / 2 → u⁻¹ ≤ 𝔟 ^ (-e) := fun e he he1 => by
    rw [Real.rpow_neg h𝔟.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h𝔟 _) (hpow e he he1)
  have hui : 0 < u⁻¹ := inv_pos.2 hu0
  have z4 : Real.log u ^ (-4 : ℤ) = (Real.log u ^ 4)⁻¹ := by
    rw [_root_.zpow_neg]; norm_cast
  have z8 : Real.log u ^ (-8 : ℤ) = (Real.log u ^ 8)⁻¹ := by
    rw [_root_.zpow_neg]; norm_cast
  have hmono : ∀ p : ℕ, p ≤ 63 → (u ^ 63)⁻¹ ≤ (u ^ p)⁻¹ := fun p hp =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hp)
  -- the inverse of the power in the cap
  obtain ⟨A, hA⟩ : ∃ A, A = 𝔟 ^ (dExp / 40000) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; exact Real.rpow_pos_of_pos h𝔟 _
  have hAu : u ^ (dExp / 40000 / Ab) ≤ A := by
    rw [hA]; exact listStage_pow hu0 h𝔟 hAb hub (by positivity)
  have hcapA : listCap kk 𝔟 = kk / A := by
    rw [listCap, Real.rpow_neg h𝔟.le, ← hA, div_eq_mul_inv]
  refine ⟨a7, hL, hV1, a1 𝔟 h𝔟 hub, a2 𝔟 h𝔟 hub, hVi.trans ((hmono 1 (by norm_num)).trans ?_), ?_,
    ?_, ?_, ?_⟩
  · rw [pow_one]
    exact hpow' _ (by positivity) (by norm_num [dExp])
  · have h1 : (u ^ 9)⁻¹ ≤ Real.log u ^ (-8 : ℤ) * 𝔟 ^ (-(dExp / 40000)) := by
      rw [pow_succ, mul_inv, z8]
      exact mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ hL0.le hLu 8))
        (hpow' _ (by positivity) (by norm_num [dExp])) hui.le (by positivity)
    calc _ ≤ Real.log u ^ (-8 : ℤ) * 𝔟 ^ (-(dExp / 40000)) * kk :=
          mul_le_mul_of_nonneg_right ((hVi.trans (hmono 9 (by norm_num))).trans h1) (by linarith)
      _ = _ := by rw [listCap]; ring
  · have h1 := a3.trans hAu
    rw [hcapA, z8, z4]
    have e1 : C * (kk / A) * (60 * Real.log u) = kk * (120 * C * Real.log u ^ 13) /
        (2 * A * Real.log u ^ 12) := by
      field_simp
      ring
    have e2 : (Real.log u ^ 8)⁻¹ * (kk * (Real.log u ^ 4)⁻¹ / 2) =
        kk * A / (2 * A * Real.log u ^ 12) := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by linarith)) (by positivity)
  · have h1 := a4.trans hAu
    rw [hcapA, z4]
    have e1 : kk / A * (121 * Real.log u) = kk * (121 * Real.log u ^ 5) /
        (A * Real.log u ^ 4) := by
      field_simp
    have e2 : kk * (Real.log u ^ 4)⁻¹ = kk * A / (A * Real.log u ^ 4) := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by linarith)) (by positivity)
  · obtain ⟨V, hVdef⟩ : ∃ V, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
    rw [← hVdef] at hV hV1 ⊢
    have h1 : V * Real.exp (-(V / 8)) ≤ 8 := by
      have h2 := Real.add_one_le_exp (V / 8)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have h2 : 𝔟 ^ (dExp / 80000) ≤ u := hpow _ (by positivity) (by norm_num [dExp])
    have h3 : kk * 𝔟 ^ (dExp / 80000) ≤ u * u :=
      mul_le_mul hkku h2 (Real.rpow_nonneg h𝔟.le _) hu0.le
    have h4 : u * u + u ≤ V / 8 := by
      have h5 : u ^ 6 ≤ u ^ 63 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h6 : u ^ 6 = u ^ 2 * u ^ 4 := by ring
      have h7 : (2 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu2 4
      have h8 : u ^ 2 * 16 ≤ u ^ 2 * u ^ 4 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg u)
      nlinarith
    have h5 : Real.exp (-(V / 8)) ≤ Real.exp (-(kk * 𝔟 ^ (dExp / 80000))) * Real.exp (-u) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h6 : Real.exp (-(V / 4)) = Real.exp (-(V / 8)) * Real.exp (-(V / 8)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [pow_one] at a5
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.exp (-(kk * 𝔟 ^ (dExp / 80000))) := ⟨_, rfl⟩
    have hZ0 : 0 < Z := by rw [hZ]; exact Real.exp_pos _
    rw [← hZ] at h5 ⊢
    have h7 : V * Real.exp (-(V / 8)) * Real.exp (-(V / 8)) ≤ 8 * (Z * Real.exp (-u)) :=
      mul_le_mul h1 h5 (Real.exp_pos _).le (by norm_num)
    have h8 : Real.log u * Real.exp (-u) ≤ 1 / (4 * 8 * (4 ^ 6 * 720 * 60)) :=
      (mul_le_mul_of_nonneg_right hLu (Real.exp_pos _).le).trans a5
    calc V * (2 * (Real.exp (-(V / 4)) * (4 ^ 6 * 720 * (60 * Real.log u)))) =
          V * Real.exp (-(V / 8)) * Real.exp (-(V / 8)) *
            (2 * (4 ^ 6 * 720 * 60) * Real.log u) := by rw [h6]; ring
      _ ≤ 8 * (Z * Real.exp (-u)) * (2 * (4 ^ 6 * 720 * 60) * Real.log u) :=
          mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = 2 * 8 * (4 ^ 6 * 720 * 60) * Z * (Real.log u * Real.exp (-u)) := by ring
      _ ≤ 2 * 8 * (4 ^ 6 * 720 * 60) * Z * (1 / (4 * 8 * (4 ^ 6 * 720 * 60))) :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = Z / 2 := by norm_num; ring

/-! ### The test on one run of the base flow -/

section OneRun

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

omit [NeZero l] in
/-- The native diagonal up to the frozen step. -/
private theorem listStage_gridX_le (s₀ : ∀ k, Ωs k) (g : GridNodes n) (γ : ℝ) {κ κ' : ℕ}
    (h : κ' ≤ κ) (ω : GridSpace (Site l) n Ωs) (w : Site l → ℝ) :
    gridX g γ κ' (stageEst_put s₀ κ ω w) = gridX g γ κ' ω := by
  funext x
  unfold gridX
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · have hi' : (i : ℕ) < κ := by omega
    simp [stageEst_put, hi']
  · rfl

/-- The native diagonal after one step of a grid. -/
private theorem listStage_gridX_succ (g : GridNodes n) (γ : ℝ) {κ : ℕ} (hκ : κ < n)
    (ω : GridSpace (Site l) n Ωs) :
    gridX g γ (κ + 1) ω = gridX g γ κ ω +
      Real.sqrt (remVar γ (gridTime g κ) - remVar γ (gridTime g (κ + 1))) • drawAt ω κ := by
  have h1 : gridTime g κ = g.time (Fin.castSucc ⟨κ, hκ⟩) := by
    rw [gridTime]
    exact congrArg g.time (Fin.ext (min_eq_left hκ.le))
  have h2 : gridTime g (κ + 1) = g.time (Fin.succ ⟨κ, hκ⟩) := by
    rw [gridTime]
    exact congrArg g.time (Fin.ext (min_eq_left (Nat.succ_le_of_lt hκ)))
  have hv : g.stepVarN γ κ = remVar γ (gridTime g κ) - remVar γ (gridTime g (κ + 1)) := by
    rw [GridNodes.stepVarN, dite_eq_left hκ, GridNodes.stepVar, h1, h2]
  funext y
  have h := congrFun (gridX_succ_sub g γ κ hκ ω) y
  rw [Pi.sub_apply, hv] at h
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h]
  ring

/-- A source of a list with columns of sum one has `‖Sv‖ ≤ u‖v‖`. -/
private theorem listStage_srcNorm {kk : ℕ} {S₀ : Matrix (Site l) (Fin kk) ℝ} {b u : ℝ}
    {q : Src l kk} (h0 : ∀ x i, 0 ≤ S₀ x i) (h1 : ∀ i, ∑ x, S₀ x i = 1) (hu : 0 < u)
    (hbu : b ≤ u) (hk : (kk : ℝ) ≤ u) (hq : ListSrc S₀ b q) (v : Fin kk → ℝ) :
    ∑ x, (q.1 *ᵥ v) x ^ 2 ≤ u ^ 2 * ∑ j, v j ^ 2 := by
  obtain ⟨-, B, hB, -, hBb⟩ := hq
  obtain ⟨w, hw⟩ : ∃ w, w = B *ᵥ v := ⟨_, rfl⟩
  have h2 := hBb v
  rw [hB, ← mulVec_mulVec, ← hw]
  rw [← hw] at h2
  have hsum : ∀ x, |(S₀ *ᵥ w) x| ≤ ∑ i, S₀ x i * |w i| := fun x => by
    have e : (S₀ *ᵥ w) x = ∑ i, S₀ x i * w i := by simp only [mulVec, dotProduct]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (h0 x i)]
  have hT : ∑ x, |(S₀ *ᵥ w) x| ≤ ∑ i, |w i| := by
    refine (Finset.sum_le_sum fun x _ => hsum x).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, h1, one_mul]
  have hT0 : 0 ≤ ∑ x, |(S₀ *ᵥ w) x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h3 : ∑ x, (S₀ *ᵥ w) x ^ 2 ≤ (∑ x, |(S₀ *ᵥ w) x|) ^ 2 := by
    rw [sq (∑ x, |(S₀ *ᵥ w) x|), Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun x => |(S₀ *ᵥ w) x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)) (abs_nonneg _)
  have h4 : (∑ i, |w i|) ^ 2 ≤ kk * ∑ i, w i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |w i|)
    simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using h
  have h5 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h6 : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ (kk : ℝ) * ∑ i, w i ^ 2 := h3.trans ((pow_le_pow_left₀ hT0 hT 2).trans h4)
    _ ≤ u * ∑ i, w i ^ 2 := mul_le_mul_of_nonneg_right hk h6
    _ ≤ u * (u * ∑ j, v j ^ 2) := mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_right hbu h5)) hu.le
    _ = _ := by ring

/-- The variance of one step is positive and at most its length. -/
private theorem listStage_stepVar {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {κ : ℕ} (hκ : κ < n) :
    0 < remVar γ (gridTime g κ) - remVar γ (gridTime g (κ + 1)) ∧
      remVar γ (gridTime g κ) - remVar γ (gridTime g (κ + 1)) ≤
        gridTime g (κ + 1) - gridTime g κ := by
  have h1 := listStage_time_lt g (Nat.lt_succ_self κ) (Nat.succ_le_of_lt hκ)
  have h0 : 0 ≤ gridTime g κ := by
    rw [← listStage_time_zero g]; exact listStage_time_mono g (Nat.zero_le κ)
  rw [remVar, remVar, ← mul_sub]
  refine ⟨mul_pos hγ (sub_pos.2 (Real.exp_lt_exp.2 (neg_lt_neg h1))), ?_⟩
  have h2 := Real.add_one_le_exp (-(gridTime g (κ + 1) - gridTime g κ))
  have h3 : Real.exp (-gridTime g (κ + 1)) = Real.exp (-gridTime g κ) *
      Real.exp (-(gridTime g (κ + 1) - gridTime g κ)) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : Real.exp (-gridTime g κ) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 h0)
  have h5 := Real.exp_pos (-gridTime g κ)
  have h6 : Real.exp (-gridTime g κ) - Real.exp (-gridTime g (κ + 1)) ≤
      gridTime g (κ + 1) - gridTime g κ := by
    rw [h3]
    nlinarith
  have h7 : 0 ≤ Real.exp (-gridTime g κ) - Real.exp (-gridTime g (κ + 1)) :=
    sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg h1.le))
  nlinarith

/-- An orthogonal projection does not increase the length. -/
private theorem listStage_projNorm {kk : ℕ} {R : Matrix (Fin kk) (Fin kk) ℝ} (hR : IsOrthProj R)
    (w : Fin kk → ℝ) : ∑ j, (R *ᵥ w) j ^ 2 ≤ ∑ j, w j ^ 2 := by
  have e1 : (R *ᵥ w) ⬝ᵥ (R *ᵥ w) = w ⬝ᵥ (R *ᵥ w) := by
    have h : (R *ᵥ w) ⬝ᵥ (R *ᵥ w) = w ⬝ᵥ (Rᵀ *ᵥ (R *ᵥ w)) := by
      rw [dotProduct_mulVec w, vecMul_transpose]
    rw [h, hR.1.eq, mulVec_mulVec, hR.2]
  have e2 : ∑ j, (w j - (R *ᵥ w) j) ^ 2 =
      (∑ j, w j ^ 2) - 2 * (w ⬝ᵥ (R *ᵥ w)) + (R *ᵥ w) ⬝ᵥ (R *ᵥ w) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : 0 ≤ ∑ j, (w j - (R *ᵥ w) j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e4 : ∑ j, (R *ᵥ w) j ^ 2 = (R *ᵥ w) ⬝ᵥ (R *ᵥ w) := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- The exponent of one of the two sums: a bracket `cwF_cap` over a length `L ≤ 60Λ` and the
bound `B` of the increments, against the exponent with the constant `K`. -/
private theorem listStage_expo {K c Λ L w cap a B R : ℝ} (hK : 120 * c + 8 ≤ K) (hc : 0 < c)
    (hΛ : 2 ≤ Λ) (hL : L ≤ 60 * Λ) (hw : 0 < w) (hcap : 0 < cap) (hB : B * a ≤ w * cap)
    (h : 8 * Real.exp (-(a ^ 2 / (K * 1 * Λ * w * cap))) ≤ R / 2) (hL0 : 0 ≤ L) (ha : 0 < a)
    (hB0 : 0 < B) : 2 * Real.exp (-a ^ 2 / (2 * (L * (c * (w * cap)) + 4 * B * a))) ≤ R / 8 := by
  refine le_trans ?_ (show 2 * Real.exp (-(a ^ 2 / (K * 1 * Λ * w * cap))) ≤ R / 8 by linarith)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have hW : 0 < w * cap := mul_pos hw hcap
  have hBa : 0 < B * a := mul_pos hB0 ha
  rw [neg_div, neg_le_neg_iff]
  refine div_le_div_of_nonneg_left (sq_nonneg _) (by
    have : 0 ≤ L * (c * (w * cap)) := by positivity
    linarith) ?_
  have h1 : L * (c * (w * cap)) ≤ 60 * Λ * (c * (w * cap)) :=
    mul_le_mul_of_nonneg_right hL (by positivity)
  have h2 : w * cap ≤ Λ * (w * cap) := le_mul_of_one_le_left hW.le (by linarith)
  have h3 : (120 * c + 8) * (Λ * (w * cap)) ≤ K * (Λ * (w * cap)) :=
    mul_le_mul_of_nonneg_right hK (by positivity)
  have e1 : K * 1 * Λ * w * cap = K * (Λ * (w * cap)) := by ring
  rw [e1]
  linarith

end OneRun

set_option maxHeartbeats 800000 in
-- one declaration carries the numbers, the frozen process and the two sums
/-- The test of one source on one run of the base flow (§19 [sec:primary],
§20.2 [sub:closure-4]): the run starts at node `k₀` and has `r` steps, its length `L` has
`e^{−L} ≤ 1/4`, and the base, the start and the source are known at `k₀`. -/
private theorem listStage_run (C₁ CL c₀ Ab B₀ aρ b : ℝ) (hC₁ : 1 ≤ C₁) (hCL : 0 < CL)
    (hc₀ : 0 < c₀) (hAb : 1 ≤ Ab) (hB₀ : 31 ≤ B₀) (haρ : 19 ≤ aρ) :
    ∃ Ag u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u → 0 < γ → γ * u ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * u →
    u ≤ 𝔟 ^ Ab → ∀ (l : ℕ) [NeZero l], u ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∀ (E Y : ℝ), |E| ≤ 4 → c₀ ≤ Y → Y ≤ 1 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (k₀ r : ℕ),
    g.MeshCond ((l : ℝ) ^ 2) Ag → k₀ + r ≤ n → gridTime g (k₀ + r) ≤ 60 * Real.log u →
    Real.exp (-(gridTime g (k₀ + r) - gridTime g k₀)) ≤ 1 / 4 →
    ∀ (B : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (Ro : GridSpace (Site l) n Ωs → ℕ → Option (Site l → ℂ))
      (D : GridSpace (Site l) n Ωs → ℕ → RespData l) (kk : ℕ)
      (S₀ : Matrix (Site l) (Fin kk) ℝ) (q : GridSpace (Site l) n Ωs → Src l kk)
      (Hist : Set (GridSpace (Site l) n Ωs)), (∀ ω, RealSym (B ω)) →
    (∀ s₀ : ∀ k, Ωs k, ∀ κ, k₀ ≤ κ → ∀ ω w, B (stageEst_put s₀ κ ω w) = B ω) →
    (∀ s₀ : ∀ k, Ωs k, ∀ κ, k₀ ≤ κ → ∀ ω w, q (stageEst_put s₀ κ ω w) = q ω) →
    (∀ s₀ : ∀ k, Ωs k, ∀ i < r, ∀ i' ≤ i, ∀ ω w,
      Ro (stageEst_put s₀ (k₀ + i) ω w) i' = Ro ω i') →
    (∀ ω, ∀ i < r, Ro ω (i + 1) = (Ro ω i).bind (baseStep (B ω) E γ (((l : ℝ) ^ 2) ^ (-aρ))
      (gridX g γ (k₀ + i + 1) ω, gridTime g (k₀ + i + 1)))) →
    (∀ ω, ∀ i ≤ r, D ω i = baseData (B ω) E u γ Y (gridX g γ (k₀ + i) ω, gridTime g (k₀ + i))
      ((Ro ω i).getD 0)) →
    (∀ i ≤ r, ∀ i' ≤ i,
      (Measurable[gridPast (k₀ + i)] fun ω => listF (D ω i)
        ((q ω).1 * listRun (Real.log u ^ (-4 : ℤ)) (D ω) (q ω).1 (q ω).2 i')) ∧
      Measurable[gridPast (k₀ + i)] fun ω => srcH (D ω i)
        ((q ω).1 * listRun (Real.log u ^ (-4 : ℤ)) (D ω) (q ω).1 (q ω).2 i',
          listRun (Real.log u ^ (-4 : ℤ)) (D ω) (q ω).1 (q ω).2 i')) →
    1 ≤ kk → (kk : ℝ) ≤ CL * u * 𝔟 ^ (-(0.04 : ℝ)) → (∀ x i, 0 ≤ S₀ x i) →
    (∀ i, ∑ x, S₀ x i = 1) →
    (∀ ω ∈ Hist, ListSrc S₀ b (q ω) ∧ srcGram (D ω 0) (q ω).1 = (q ω).2 ∧
      listF (D ω 0) (q ω).1 ≤ listCap kk 𝔟 / 4) →
    Return.JointFailureBound (gridMeasure P) (gridPast k₀)
      (Hist ∩ {ω | (∀ i ≤ r, ListState (D ω i) C₁ 𝔟) ∧ ¬ listTest 2 u 𝔟 (D ω) (q ω) r})
      (Real.exp (-(kk * 𝔟 ^ (dExp / 80000)))) := by
  obtain ⟨C, Ag, u₁, hC, hnode⟩ := listStage_node C₁ CL c₀ Ab B₀ aρ hC₁ hCL hc₀ hAb hB₀ haρ
  obtain ⟨u₂, hnum⟩ := listStage_nums C CL Ab b hC hCL hAb
  obtain ⟨u₃, hrate⟩ := listStage_rate (248 + 120 * C + 8) Ab 1 (by linarith) hAb one_pos
  obtain ⟨u₄, hsize⟩ := listStage_size CL Ab hCL hAb
  refine ⟨max Ag 6, max (max u₁ u₂) (max u₃ u₄), ?_⟩
  intro u γ 𝔟 hu hγ hγu h𝔟 h𝔟u hub l _ hl hl' E Y hE hY hY1 n Ωs _ P _ g k₀ r hmesh hn h60 hlen B Ro
    D kk S₀ q Hist hBs hBput hqput hRput hRs hD hm hkk hkkL hS0 hS1 hHist
  have hu1 := (le_max_left u₁ u₂).trans ((le_max_left _ _).trans hu)
  have hu2 := (le_max_right u₁ u₂).trans ((le_max_left _ _).trans hu)
  have hu3 := (le_max_left u₃ u₄).trans ((le_max_right _ _).trans hu)
  have hu4 := (le_max_right u₃ u₄).trans ((le_max_right _ _).trans hu)
  obtain ⟨n1, n2, n3, -, n5, n6, n7, n8, n9, n10⟩ :=
    hnum u γ 𝔟 hu2 hγ hγu h𝔟 h𝔟u hub l hl kk hkk hkkL
  obtain ⟨p1, p2⟩ := hrate u 𝔟 hu3 h𝔟 hub kk hkk
  obtain ⟨s1, -, s3, s4, -, s6, s7, s8, -⟩ := hsize u γ 𝔟 hu4 hγ hγu h𝔟 h𝔟u hub l hl kk hkk hkkL
  have hu0 : 0 < u := by linarith
  have hΛ0 : 0 < Real.log u := by linarith
  have hk1 : (1 : ℝ) ≤ kk := by exact_mod_cast hkk
  have : ∀ k, Nonempty (Ωs k) := fun k => (P k).nonempty_of_neZero
  let s₀ : ∀ k, Ωs k := fun k => Classical.arbitrary _
  -- the names of the numbers
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.log u ^ (-4 : ℤ) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.log u ^ (-8 : ℤ) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 𝔟 ^ (-(dExp / 20000)) := ⟨_, rfl⟩
  obtain ⟨cap, hcap⟩ : ∃ cap, cap = listCap kk 𝔟 := ⟨_, rfl⟩
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, v₁ = ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact zpow_pos hΛ0 _
  have hZ0 : 0 < Z := by rw [hZ]; exact zpow_pos hΛ0 _
  have hε0 : 0 < ε := by rw [hε]; exact Real.rpow_pos_of_pos h𝔟 _
  have hv0 : 0 < v₁ := by rw [hv₁]; exact Real.rpow_pos_of_pos (by linarith) _
  have hδZ : δ ^ 2 = Z := by
    rw [hδ, hZ, ← zpow_natCast, ← _root_.zpow_mul]; norm_num
  have hδ1 : δ ≤ 1 / 2 := by
    have e : δ = (Real.log u ^ 4)⁻¹ := by rw [hδ, _root_.zpow_neg]; norm_cast
    rw [e, one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (2 : ℝ) ≤ 2 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) n2 4
  have z12 : Real.log u ^ (-12 : ℤ) = Z * δ := by
    rw [hδ, hZ, ← zpow_add₀ hΛ0.ne']; norm_num
  rw [← hδ, ← hZ, ← hcap] at n8
  rw [← hδ, ← hcap] at n9
  rw [← hv₁, ← hZ, ← hcap] at n7
  rw [← hv₁, ← hε] at n6
  rw [← hε] at n5
  rw [z12, ← hZ, ← hcap] at p2
  rw [← hε, ← hcap] at p1
  rw [← hcap] at s6
  rw [← hcap] at hHist
  rw [← hδ] at hm
  -- times
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℕ → ℝ, Δ = fun i => gridTime g (k₀ + i + 1) - gridTime g (k₀ + i) :=
    ⟨_, rfl⟩
  have hΔi : ∀ i, Δ i = gridTime g (k₀ + i + 1) - gridTime g (k₀ + i) := fun i => by rw [hΔ]
  have hΔ0 : ∀ i, 0 ≤ Δ i := fun i => by
    rw [hΔi]; exact sub_nonneg.2 (listStage_time_mono g (Nat.le_succ _))
  have hpowV : ∀ a a' : ℝ, a ≤ a' → ((l : ℝ) ^ 2) ^ (-a') ≤ ((l : ℝ) ^ 2) ^ (-a) := fun a a' h =>
    Real.rpow_le_rpow_of_exponent_le n3 (neg_le_neg h)
  have hΔm : ∀ i, Δ i ≤ ((l : ℝ) ^ 2) ^ (-(max Ag 6)) := fun i => by
    rw [hΔi]; exact (bgm_step_le_mesh g (k₀ + i)).trans hmesh
  have hsum : ∀ j, ∑ i ∈ Finset.range j, Δ i = gridTime g (k₀ + j) - gridTime g k₀ := fun j => by
    simp only [hΔi]
    exact Finset.sum_range_sub (fun i => gridTime g (k₀ + i)) j
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ i ∈ Finset.range r, Δ i := ⟨_, rfl⟩
  have ht0 : ∀ i, 0 ≤ gridTime g i := fun i => by
    rw [← listStage_time_zero g]; exact listStage_time_mono g (Nat.zero_le i)
  have hL60 : L ≤ 60 * Real.log u := by rw [hL, hsum]; linarith [ht0 k₀]
  have hL0 : 0 ≤ L := by rw [hL]; exact Finset.sum_nonneg fun i _ => hΔ0 i
  have hLe : Real.exp (-L) ≤ 1 / 4 := by rw [hL, hsum]; exact hlen
  -- the variances
  obtain ⟨vr, hvr⟩ : ∃ vr : ℕ → ℝ, vr = fun i =>
    remVar γ (gridTime g (k₀ + i)) - remVar γ (gridTime g (k₀ + i + 1)) := ⟨_, rfl⟩
  have hvri : ∀ i, vr i = remVar γ (gridTime g (k₀ + i)) - remVar γ (gridTime g (k₀ + i + 1)) :=
    fun i => by rw [hvr]
  have hγ1 : γ ≤ 1 := by nlinarith
  have hvr0 : ∀ i < r, 0 < vr i ∧ vr i ≤ Δ i := fun i hi => by
    rw [hvri, hΔi]
    exact listStage_stepVar g hγ hγ1 (show k₀ + i < n by omega)
  -- the state after a step as a function of the draw
  obtain ⟨X, hX⟩ : ∃ X : GridSpace (Site l) n Ωs → ℕ → (Site l → ℝ) → RespData l,
    X = fun ω i w => baseData (B ω) E u γ Y
      (gridX g γ (k₀ + i) ω + Real.sqrt (vr i) • w, gridTime g (k₀ + i + 1))
      (((Ro ω i).bind (baseStep (B ω) E γ (((l : ℝ) ^ 2) ^ (-aρ))
        (gridX g γ (k₀ + i) ω + Real.sqrt (vr i) • w, gridTime g (k₀ + i + 1)))).getD 0) :=
    ⟨_, rfl⟩
  have hXi : ∀ i < r, ∀ ω, D ω (i + 1) = X ω i (drawAt ω (k₀ + i)) := fun i hi ω => by
    rw [hD ω (i + 1) hi, hRs ω i hi, ← Nat.add_assoc, listStage_gridX_succ g γ (by omega) ω, hX,
      ← hvri]
  have hXput : ∀ i < r, ∀ ω w, D (stageEst_put s₀ (k₀ + i) ω w) (i + 1) = X ω i w :=
    fun i hi ω w => by
      rw [hXi i hi, listStage_put_draw s₀ (by omega), hX]
      simp only [hBput s₀ _ (Nat.le_add_right k₀ i), hRput s₀ i hi i le_rfl,
        listStage_gridX_le s₀ g γ (le_refl (k₀ + i))]
  have hDput : ∀ i < r, ∀ ω w, ∀ i' ≤ i, D (stageEst_put s₀ (k₀ + i) ω w) i' = D ω i' :=
    fun i hi ω w i' hi' => by
      rw [hD _ i' (by omega), hD _ i' (by omega), hBput s₀ _ (Nat.le_add_right k₀ i),
        hRput s₀ i hi i' hi', listStage_gridX_le s₀ g γ (by omega)]
  -- the fluctuations
  have hcapk : cap ≤ kk := by
    rw [hcap, listCap]
    exact mul_le_of_le_one_right (by linarith)
      (Real.rpow_le_one_of_one_le_of_nonpos s3 (by norm_num [dExp]))
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, T = fun i => (l : ℝ) ^ 2 *
    (2 * (Real.exp (-((l : ℝ) ^ 2 / 4)) * (4 ^ 6 * 720 * Δ i))) := ⟨_, rfl⟩
  have hTi : ∀ i < r, (stdGauss (Site l)).real
      (gaussFreezeSet (ι := Site l) (vr i ^ (-(1 / 12) : ℝ)))ᶜ ≤ T i := fun i hi => by
    obtain ⟨a1, a2⟩ := hvr0 i hi
    refine (listStage_tail (ι := Site l) a1 n3
      (a2.trans ((hΔm i).trans (hpowV _ _ (le_max_right _ _))))).trans ?_
    have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      simp [Site, Fintype.card_prod, ZMod.card, sq]
    simp only [hT, hcard]
    gcongr
  obtain ⟨Bad, hBad, hgood⟩ := listStage_core P s₀ hn (D := D) (q := q) (X := X) (δ := δ)
    (cap := cap) (e := 2 * (ε * cap)) (B := v₁) (bF := 2 * (ε * cap)) (cH := C * cap)
    (bH := C * (Z * cap)) (aF := cap / 64) (aH := kk * (Z * δ) / 2)
    (x := fun i => vr i ^ (-(1 / 12) : ℝ)) (Δ := Δ) (T := T)
    (St := fun ω i => ω ∈ Hist ∧ ListState (D ω i) C₁ 𝔟)
    hv0.le (by positivity) (by positivity) hΔ0 (by positivity) (by positivity) hDput
    (fun i _ => hqput s₀ _ (Nat.le_add_right k₀ i)) hXput hXi hm hTi (by
      intro ω i hi hSt R Cut I hclip hF
      obtain ⟨hω, hst⟩ := hSt
      have hsrc := (hHist ω hω).1
      have hqn := listStage_srcNorm hS0 hS1 hu0 n1 s4 hsrc
      have hnorm : ∀ w : Fin kk → ℝ, ∑ x, (((q ω).1 * R) *ᵥ w) x ^ 2 ≤
          u ^ 2 * ∑ j, w j ^ 2 := fun w => by
        rw [← mulVec_mulVec]
        exact (hqn (R *ᵥ w)).trans (mul_le_mul_of_nonneg_left (listStage_projNorm hclip.1 w)
          (sq_nonneg u))
      have hDi := hD ω i hi.le
      have h := hnode u γ 𝔟 hu1 hγ hγu h𝔟 h𝔟u hub l hl hl' (B ω) E Y (hBs ω) hE hY hY1
        (gridX g γ (k₀ + i) ω) (gridTime g (k₀ + i)) (gridTime g (k₀ + i + 1)) (Ro ω i) (ht0 _)
        (listStage_time_lt g (Nat.lt_succ_self _) (by omega))
        ((listStage_time_mono g (by omega)).trans h60)
        (by
          rw [← hΔi]
          exact (hΔm i).trans (hpowV _ _ (le_max_left _ _)))
        kk ((q ω).1 * R, R) hkk hkkL hnorm
      simp only [← hvri, ← hDi, ← hδ, ← hcap, ← hε, ← hZ, ← hv₁, ← hΔi] at h
      rw [hX]
      exact h hst hclip hF)
  -- the exponents
  have hK : 0 < 248 + 120 * C + 8 := by linarith
  have hZ1 : Z ≤ 1 := by
    rw [← hδZ]; exact pow_le_one₀ hδ0.le (by linarith)
  have hexpF := listStage_expo (K := 248 + 120 * C + 8) (c := 2) (Λ := Real.log u) (L := L)
    (w := ε) (cap := cap) (a := cap / 64) (B := v₁) (R := Real.exp (-(kk * 𝔟 ^ (dExp / 80000))))
    (by linarith) (by norm_num) n2 hL60 hε0 s6 (by
      have : v₁ * cap ≤ ε * cap := mul_le_mul_of_nonneg_right n6 s6.le
      nlinarith) p1 hL0 (by positivity) hv0
  have hexpH := listStage_expo (K := 248 + 120 * C + 8) (c := C) (Λ := Real.log u) (L := L)
    (w := Z) (cap := cap) (a := kk * (Z * δ) / 2) (B := v₁)
    (R := Real.exp (-(kk * 𝔟 ^ (dExp / 80000)))) (by linarith) (by linarith) n2 hL60 hZ0 s6 (by
      have h5 : Z * δ ≤ 1 := (mul_le_of_le_one_left hδ0.le hZ1).trans (by linarith)
      have h6 : v₁ * kk * (Z * δ) ≤ v₁ * kk * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
      have h7 : 0 ≤ v₁ * kk * (Z * δ) := by positivity
      have h8 : v₁ * (kk * (Z * δ) / 2) = v₁ * kk * (Z * δ) / 2 := by ring
      rw [h8]
      linarith) p2 hL0 (by positivity) hv0
  rw [hL, Finset.sum_mul] at hexpF hexpH
  have hTsum : ∑ j ∈ Finset.range r, T j ≤ Real.exp (-(kk * 𝔟 ^ (dExp / 80000))) / 2 := by
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL60 (by norm_num))
        (Real.exp_pos _).le) (by norm_num)) (by positivity)) n10)
    rw [hT, hL]
    simp only [Finset.mul_sum]
  -- off the bad set the test holds
  have hdet : ∀ ω ∈ Hist, (∀ i ≤ r, ListState (D ω i) C₁ 𝔟) → ω ∉ Bad →
      listTest 2 u 𝔟 (D ω) (q ω) r := by
    intro ω hω hst hωB
    obtain ⟨N, N', a1, a2, a3, a4, a5⟩ := hgood ω hωB
    obtain ⟨hsrc, hgram, hF0⟩ := hHist ω hω
    have hSP : (q ω).1 * (q ω).2 = (q ω).1 := by
      obtain ⟨-, B', hB', hB2, -⟩ := hsrc
      rw [hB', Matrix.mul_assoc, hB2]
    have hεcap : ε * cap ≤ 1 / 64 * cap := mul_le_mul_of_nonneg_right n5 s6.le
    obtain ⟨b1, b2, b3⟩ := listStage_det (cap := cap) (e := 2 * (ε * cap)) (cH := C * cap)
      hsrc.1 hSP (fun i hi => (hst i hi).1) hδ0 hδ1 hgram hF0 (by positivity)
      (fun i _ => ⟨hΔ0 i, (hΔm i).trans (Real.rpow_le_one_of_one_le_of_nonpos n3
        (neg_nonpos.2 (le_max_of_le_right (by norm_num))))⟩) a1 a2 a3 a4 (by linarith)
      (fun i hi hclip hF => a5 i hi ⟨hω, hst i hi.le⟩ hclip hF)
    rw [← hL] at b2 b3
    unfold listTest
    rw [← hδ, ← hcap]
    refine ⟨b1, b2.trans ?_, b3.trans ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right hLe (show 0 ≤ cap / 4 by positivity)
      linarith
    · rw [hδZ, add_div]
      have h1 : C * cap * L / Z ≤ kk * δ / 2 := by
        rw [div_le_iff₀ hZ0, mul_comm (kk * δ / 2)]
        exact (mul_le_mul_of_nonneg_left hL60 (by positivity)).trans n8
      have h2 : kk * (Z * δ) / 2 / Z = kk * δ / 2 := by field_simp
      have h3 : 2 * (ε * cap) * L ≤ 2 * cap * (60 * Real.log u) := by
        refine mul_le_mul (by linarith) hL60 hL0 (by linarith)
      have h4 : 2 * cap ≤ Real.log u * cap := mul_le_mul_of_nonneg_right n2 s6.le
      rw [h2]
      linarith
  -- the probability
  intro A hA
  have hsub : A ∩ (Hist ∩ {ω | (∀ i ≤ r, ListState (D ω i) C₁ 𝔟) ∧
      ¬ listTest 2 u 𝔟 (D ω) (q ω) r}) ⊆ A ∩ Bad := by
    rintro ω ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_⟩
    by_contra h5
    exact h4 (hdet ω h2 h3 h5)
  refine (measure_mono hsub).trans ((hBad A hA).trans ?_)
  gcongr
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
    (Finset.sum_nonneg fun i hi => measureReal_nonneg.trans (hTi i (Finset.mem_range.1 hi)))]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [Real.exp_pos (-(kk * 𝔟 ^ (dExp / 80000)))]

/-! ### The stage of the warm chain -/

/-- The rank is a Borel function of a matrix. -/
private theorem listStage_rank_meas {kk : ℕ} :
    Measurable fun M : Matrix (Fin kk) (Fin kk) ℝ => (M.rank : ℝ) := by
  have h : Measurable fun M : Matrix (Fin kk) (Fin kk) ℝ => M.rank := by
    refine measurable_of_Ici fun r => ?_
    let T : Matrix (Fin kk) (Fin kk) ℝ →ₗ[ℝ] ((Fin kk → ℝ) →L[ℝ] (Fin kk → ℝ)) :=
      LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Matrix.toLin'.toLinearMap
    have hT : Continuous T := T.continuous_of_finiteDimensional
    have ho := (isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := Fin kk → ℝ) (F := Fin kk → ℝ)
      r).preimage hT
    refine (ho.measurableSet.congr ?_)
    ext M
    have e : (T M : (Fin kk → ℝ) →ₗ[ℝ] (Fin kk → ℝ)) = M.mulVecLin := by
      ext1 i
      ext j
      simp [T]
    rw [Set.mem_preimage, Set.mem_ofPred_eq, e, Set.mem_preimage, Set.mem_Ici,
      ← Matrix.finrank_range_mulVecLin, LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le]
  exact measurable_from_top.comp h

section Congr

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The root of the clean evolution reads the native diagonal up to its node only. -/
private theorem listStage_rootPath_congr (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n)
    {ω ω' : GridSpace (Site l) n Ωs} {i : ℕ} (h : ∀ κ ≤ i, gridX g γ κ ω' = gridX g γ κ ω) :
    rootPath E γ ρ m g ω' i = rootPath E γ ρ m g ω i := by
  induction i with
  | zero => simp only [rootPath, h 0 le_rfl]
  | succ i ih => simp only [rootPath, h (i + 1) le_rfl, ih fun κ hκ => h κ (by omega)]

/-- The run of a base reads the native diagonal up to its node only. -/
private theorem listStage_baseRun_congr (H0 : Matrix (Site l) (Site l) ℂ) (E γ ρ : ℝ)
    (g : GridNodes n) {ω ω' : GridSpace (Site l) n Ωs} (k₀ : ℕ) (ν₀ : Option (Site l → ℂ)) {i : ℕ}
    (h : ∀ κ ≤ k₀ + i, gridX g γ κ ω' = gridX g γ κ ω) :
    baseRun H0 E γ ρ g ω' k₀ ν₀ i = baseRun H0 E γ ρ g ω k₀ ν₀ i := by
  induction i with
  | zero => simp only [baseRun]
  | succ i ih =>
    simp only [baseRun, ih fun κ hκ => h κ (by omega)]
    rw [h (k₀ + i + 1) (by omega)]

variable (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω ω' : GridSpace (Site l) n Ωs} {j : ℕ}

/-- The base of a stage reads the corrections before it only. -/
private theorem listStage_base_congr (Y : ℝ) {J : ℕ} (hE : ∀ j' < J, ℰ j' ω' = ℰ j' ω) :
    stageBaseE Y ℰ ω' J = stageBaseE Y ℰ ω J := by
  simp only [stageBaseE]
  rw [Finset.sum_congr rfl fun j' hj' => hE j' (Finset.mem_range.1 hj')]

/-- The root after a jump reads the correction, the base and the native diagonal at its join. -/
private theorem listStage_post_congr (hE : ∀ j' ≤ j, ℰ j' ω' = ℰ j' ω)
    (hX : gridX g γ (k j) ω' = gridX g γ (k j) ω) (ν : Option (Site l → ℂ)) :
    stagePostE E u γ 𝔟 m g ℰ k ω' j ν = stagePostE E u γ 𝔟 m g ℰ k ω j ν := by
  have h : stagePreOfE E u γ m g ℰ k ω' j ν = stagePreOfE E u γ m g ℰ k ω j ν := by
    simp only [stagePreOfE, hX, listStage_base_congr m.im fun j' hj' => hE j' hj'.le]
  unfold stagePostE
  rw [h, hE j le_rfl]

/-- The roots at the joins read the past at their nodes only. -/
private theorem listStage_pre_congr (hk : StrictMono k) (hE : ∀ j' ≤ j, ℰ j' ω' = ℰ j' ω)
    (hX : ∀ κ ≤ k j, gridX g γ κ ω' = gridX g γ κ ω) :
    ∀ j' ≤ j, stagePreRootE E u γ 𝔟 ρ m g ℰ k ω' j' = stagePreRootE E u γ 𝔟 ρ m g ℰ k ω j' := by
  intro j'
  induction j' with
  | zero =>
    intro h
    simp only [stagePreRootE]
    exact listStage_rootPath_congr E γ ρ m g fun κ hκ => hX κ (hκ.trans (hk.monotone h))
  | succ j' ih =>
    intro h
    have h1 : k (j' + 1) ≤ k j := hk.monotone h
    have h2 : k j' < k (j' + 1) := hk (Nat.lt_succ_self j')
    simp only [stagePreRootE]
    rw [ih (by omega), listStage_base_congr m.im fun j'' hj'' => hE j'' (by omega),
      listStage_post_congr E u γ 𝔟 m g (fun j'' hj'' => hE j'' (by omega)) (hX _ (by omega))]
    exact listStage_baseRun_congr _ E γ ρ g _ _ fun κ hκ => hX κ (by omega)

/-- The root of the run of a stage reads the past at its node only. -/
private theorem listStage_stageRun_congr (hk : StrictMono k) (hE : ∀ j' ≤ j, ℰ j' ω' = ℰ j' ω)
    {i : ℕ} (hX : ∀ κ ≤ k j + i, gridX g γ κ ω' = gridX g γ κ ω) :
    stageRunE E u γ 𝔟 ρ m g ℰ k ω' j (k j + i) = stageRunE E u γ 𝔟 ρ m g ℰ k ω j (k j + i) := by
  simp only [stageRunE, Nat.add_sub_cancel_left]
  rw [listStage_pre_congr E u γ 𝔟 ρ m g hk hE (fun κ hκ => hX κ (by omega)) j le_rfl,
    listStage_base_congr m.im fun j'' hj'' => hE j'' (by omega),
    listStage_post_congr E u γ 𝔟 m g hE (hX _ (by omega))]
  exact listStage_baseRun_congr _ E γ ρ g _ _ hX

variable [∀ k, MeasurableSpace (Ωs k)]

/-- The state `i` of a stage is the state of the run of the stage at the node `k_j + i`. -/
private theorem listStage_edge_run (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) {i : ℕ}
    (hi : i ≤ k (j + 1) - k j) :
    edgeDs E u γ 𝔟 ρ m g ℰ k ω j i = stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j (k j + i) := by
  have h1 : k j ≤ k (j + 1) := (hk (Nat.lt_succ_self j)).le
  rw [edgeDs]
  split_ifs with h
  · rw [stageRunDataE_eq_data E u γ 𝔟 ρ m g ℰ k hk ω j (k j + i) (Nat.le_add_right _ _)
      (by omega)]
  · have e : k j + i = k (j + 1) := by omega
    rw [e, stageRunDataE_eq_pre]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base matrix of a stage is real symmetric. -/
private theorem listStage_base_sym (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : GridSpace (Site l) n Ωs) :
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

end Congr

/-- The test of a source is an event of the past at the end of the run. -/
private theorem listStage_testMeas {Ω : Type*} [MeasurableSpace Ω] {l kk r : ℕ} [NeZero l]
    {Cs u 𝔟 : ℝ} {D : Ω → ℕ → RespData l} {q : Ω → Src l kk}
    (hq : Measurable fun ω => (q ω).2)
    (hF : ∀ i ≤ r, Measurable fun ω => listF (D ω i)
      ((q ω).1 * listRun (Real.log u ^ (-4 : ℤ)) (D ω) (q ω).1 (q ω).2 i))
    (hR : Measurable fun ω => listRun (Real.log u ^ (-4 : ℤ)) (D ω) (q ω).1 (q ω).2 r) :
    MeasurableSet {ω | listTest Cs u 𝔟 (D ω) (q ω) r} := by
  have h1 : MeasurableSet {ω | ∀ i ≤ r, listF (D ω i)
      ((q ω).1 * listRun (Real.log u ^ (-4 : ℤ)) (D ω) (q ω).1 (q ω).2 i) ≤ listCap kk 𝔟} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
      measurableSet_le (hF i hi) measurable_const
  exact h1.inter ((measurableSet_le (hF r le_rfl) measurable_const).inter
    (measurableSet_le ((listStage_rank_meas.comp hq).sub (listStage_rank_meas.comp hR))
      measurable_const))

/-- The additional test of §19 [sec:primary] and §20.2 [sub:closure-4] for one list on one stage: a
source of `S₀` known at the stage start, with Gram the identity on its range and `F ≤ F_cap/4`,
fails `listTest` on states with the hypotheses of §19.1 [inw:13.1] with probability at most
`exp(−k𝔟^{dExp/80000})` given the past. The constant `C_s` and the threshold do not depend on `k`,
on `S₀` or on the correction. -/
theorem listStage_test (C₁ CL c₀ Ab B₀ aρ L₀ b : ℝ) (hC₁ : 1 ≤ C₁) (hCL : 0 < CL) (hc₀ : 0 < c₀)
    (hAb : 1 ≤ Ab) (hB₀ : 31 ≤ B₀) (haρ : 19 ≤ aρ) (hL₀ : 3 ≤ L₀) (hb : 0 < b) :
    ∃ Cs Ag u₀ : ℝ, 0 < Cs ∧ ∀ u γ 𝔟 : ℝ, u₀ ≤ u →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ), |E| ≤ 4 → BasePt Ab B₀ u γ 𝔟 l E m → c₀ ≤ m.im →
    m.im ≤ 1 → ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (N : ℕ)
      (k : ℕ → ℕ), g.MeshCond ((l : ℝ) ^ 2) Ag →
    IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log u) N k →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ, CorrAdapted k ℰ →
    ∀ (kk j : ℕ) (S₀ : Matrix (Site l) (Fin kk) ℝ) (q : GridSpace (Site l) n Ωs → Src l kk)
      (Hist : Set (GridSpace (Site l) n Ωs)), 1 ≤ kk →
    (kk : ℝ) ≤ CL * u * 𝔟 ^ (-(0.04 : ℝ)) → (∀ x i, 0 ≤ S₀ x i) → (∀ i, ∑ x, S₀ x i = 1) → j < N →
    Measurable[gridPast (k j)] q → MeasurableSet[gridPast (k j)] Hist →
    let ds := fun ω => edgeDs E u γ 𝔟 ρ m g ℰ k ω j
    let r := k (j + 1) - k j
    (∀ ω ∈ Hist, ListSrc S₀ b (q ω) ∧ srcGram (ds ω 0) (q ω).1 = (q ω).2 ∧
      listF (ds ω 0) (q ω).1 ≤ listCap kk 𝔟 / 4) →
    MeasurableSet[gridPast (k (j + 1))] {ω | listTest Cs u 𝔟 (ds ω) (q ω) r} ∧
      Return.JointFailureBound (gridMeasure P) (gridPast (k j))
        (Hist ∩ {ω | (∀ i ≤ r, ListState (ds ω i) C₁ 𝔟) ∧ ¬ listTest Cs u 𝔟 (ds ω) (q ω) r})
        (Real.exp (-(kk * 𝔟 ^ (dExp / 80000)))) := by
  obtain ⟨Ag, u₀, hrun⟩ := listStage_run C₁ CL c₀ Ab B₀ aρ b hC₁ hCL hc₀ hAb hB₀ haρ
  refine ⟨2, Ag, u₀, two_pos, ?_⟩
  intro u γ 𝔟 hu l _ E m hE hbase hY hY1 n Ωs _ P _ g N k hmesh hdiv ρ ℰ hℰ kk j S₀ q Hist hkk hkkL
    hS0 hS1 hj hq _ ds r hHist
  obtain ⟨hγ, hγu, h𝔟, h𝔟u, hub, -, hl, hl', -⟩ := hbase
  obtain ⟨hk, hkN, -, hsw, hlen⟩ := hdiv
  have hjj : k j < k (j + 1) := hk (Nat.lt_succ_self j)
  have hjN : k (j + 1) ≤ k N := hk.monotone hj
  have hr : k j + r = k (j + 1) := by omega
  have hmeas := listStep_measurable E u γ 𝔟 ρ (Real.log u ^ (-4 : ℤ)) m g hk hℰ j hq
  refine ⟨?_, ?_⟩
  · have h1 : ∀ i ≤ r, (gridPast (ι := Site l) (n := n) (Ωs := Ωs) (k j + i)) ≤
        gridPast (k (j + 1)) := fun i hi => gridPast_mono (by omega)
    have h2 := fun i (hi : i ≤ r) => ((hmeas i hi).2 i le_rfl).1.mono (h1 i hi) le_rfl
    have h3 := (hmeas r le_rfl).1.mono (h1 r le_rfl) le_rfl
    have h4 := hq.mono (gridPast_mono hjj.le) le_rfl
    exact @listStage_testMeas _ (gridPast (k (j + 1))) _ _ _ _ _ _ _ _ _
      (measurable_snd.comp h4) h2 h3
  · have hagree : ∀ s₀ : ∀ k, Ωs k, ∀ κ, k j ≤ κ → ∀ ω w, ∀ j' ≤ j,
        ℰ j' (stageEst_put s₀ κ ω w) = ℰ j' ω := fun s₀ κ hκ ω w j' hj' =>
      listStage_agree s₀ ((hℰ.2 j').mono (gridPast_mono ((hk.monotone hj').trans hκ)) le_rfl) ω w
    refine hrun u γ 𝔟 hu hγ hγu h𝔟 h𝔟u hub l hl hl' E m.im hE hY hY1 n Ωs P g (k j) r hmesh
      (by omega) ?_ ?_ (fun ω => stageBaseE m.im ℰ ω (j + 1))
      (fun ω i => stageRunE E u γ 𝔟 ρ m g ℰ k ω j (k j + i)) ds kk S₀ q Hist
      (listStage_base_sym m hℰ.1)
      (fun s₀ κ hκ ω w => listStage_base_congr m.im fun j' hj' =>
        hagree s₀ κ hκ ω w j' (Nat.le_of_lt_succ hj'))
      (fun s₀ κ hκ ω w => listStage_agree s₀ (hq.mono (gridPast_mono hκ) le_rfl) ω w)
      (fun s₀ i _ i' hi' ω w => listStage_stageRun_congr E u γ 𝔟 ρ m g hk
        (hagree s₀ _ (Nat.le_add_right _ _) ω w)
        fun κ hκ => listStage_gridX_le s₀ g γ (by omega) ω w)
      (fun ω i _ => stageRunE_succ E u γ 𝔟 ρ m g ℰ k ω j (k j + i) (Nat.le_add_right _ _))
      (fun ω i hi => ?_) (fun i hi i' hi' => (hmeas i hi).2 i' hi') hkk hkkL hS0 hS1 hHist
    · rw [hr, ← hsw]; exact listStage_time_mono g hjN
    · rw [hr, one_div]
      have h1 := (hlen j hj).1
      rw [Real.exp_neg]
      refine inv_anti₀ (by norm_num) ?_
      have h2 := Real.add_one_le_exp (gridTime g (k (j + 1)) - gridTime g (k j))
      linarith
    · exact (listStage_edge_run E u γ 𝔟 ρ m g hk ω hi).trans (by rw [stageRunDataE])

/-! ### The cuts are Borel -/

section Meas

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- The functional calculus of a Hermitian matrix through its eigenvalues. -/
private theorem listStage_cfc_eq {B : Matrix (Fin kk) (Fin kk) ℝ} (hB : B.IsHermitian)
    (g : ℝ → ℝ) : cfc g B = (hB.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ) *
      diagonal (fun i => g (hB.eigenvalues i)) *
        star (hB.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ) := by
  rw [hB.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- The spectral projection of a real matrix on `(-∞, 1)` is Borel. -/
private theorem listStage_meas_below {f : ℝ → ℝ} (h1 : ∀ t < (1 : ℝ), f t = 1)
    (h0 : ∀ t : ℝ, ¬ t < 1 → f t = 0) :
    Measurable fun B : Matrix (Fin kk) (Fin kk) ℝ => cfc f B := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin kk) (Fin kk) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin kk → Fin kk → ℝ))
  refine measurable_of_tendsto_metrizable (f := fun n B => lowProj (1 - 1 / ((n : ℝ) + 1)) B)
    (fun n => (srcOps_measurable 0 0 (1 - 1 / ((n : ℝ) + 1))).2.2) (tendsto_pi_nhds.2 fun B => ?_)
  unfold lowProj
  by_cases hB : B.IsHermitian
  · simp only [listStage_cfc_eq hB]
    have hc : Continuous fun D : Fin kk → ℝ =>
        (hB.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ) * diagonal D *
          star (hB.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ) :=
      (continuous_const.matrix_mul (continuous_id.matrix_diagonal)).matrix_mul continuous_const
    refine (hc.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    by_cases h : hB.eigenvalues i < 1
    · rw [h1 _ h]
      refine tendsto_const_nhds.congr' ?_
      have h2 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [h2.eventually (gt_mem_nhds (sub_pos.2 h))] with n hn
      exact (ite_eq_left (by linarith)).symm
    · rw [h0 _ h]
      refine tendsto_const_nhds.congr fun n => ?_
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact (ite_eq_right (by linarith [not_lt.1 h])).symm
  · have h2 : ∀ g : ℝ → ℝ, cfc g B = 0 := fun g => cfc_apply_of_not_predicate B hB
    simp only [h2]
    exact tendsto_const_nhds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A product of measurable real matrices is measurable. -/
private theorem listStage_meas_mul {α β γ : Type*} [Fintype β] {A : Ω → Matrix α β ℝ}
    {B : Ω → Matrix β γ ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun ω => A ω * B ω := by
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun a _ => (hA.eval_matrix).mul hB.eval_matrix

/-- The source quantities of a state with measurable data and a measurable source are
measurable. -/
private theorem listStage_meas_src {D : Ω → RespData l} (hm : Measurable fun ω => (D ω).m)
    (hβ : Measurable fun ω => (D ω).β) (hG : Measurable fun ω => (D ω).G)
    (hν : Measurable fun ω => (D ω).ν) {S : Ω → Matrix (Site l) (Fin kk) ℝ} (hS : Measurable S) :
    (Measurable fun ω => listF (D ω) (S ω)) ∧ (Measurable fun ω => listPhi (D ω) (S ω)) ∧
      Measurable fun ω => srcGram (D ω) (S ω) := by
  have hy : ∀ x, Measurable fun ω => (D ω).y x := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
  have hU : ∀ x j, Measurable fun ω => srcU (D ω) (S ω) x j := fun x j => by
    have e : (fun ω => srcU (D ω) (S ω) x j) = fun ω =>
        ((Real.sqrt ((D ω).β * (D ω).y x) : ℝ) : ℂ) *
          ∑ z, (D ω).G x z * ((S ω z j : ℝ) : ℂ) := by
      funext ω
      rw [srcU, Matrix.mul_assoc, diagonal_mul, Matrix.mul_apply]
      simp only [map_apply]
    rw [e]
    refine (Complex.measurable_ofReal.comp
      (Real.continuous_sqrt.measurable.comp (hβ.mul (hy x)))).mul ?_
    exact Finset.measurable_sum _ fun z _ =>
      (hG.eval_matrix).mul (Complex.measurable_ofReal.comp hS.eval_matrix)
  have hw : ∀ x, Measurable fun ω => jumpW (D ω) x := fun x => by
    simp only [jumpW]
    exact hβ.mul ((hy x).pow_const 2)
  have hmass : ∀ x, Measurable fun ω => (D ω).mass x := fun x => by
    simp only [RespData.mass, RespData.h]
    exact (hβ.div hm).mul ((hy x).pow_const 2)
  have hphi : ∀ x, Measurable fun ω => srcPhi (D ω) (S ω) x := fun x => by
    simp only [srcPhi]
    exact (Finset.measurable_sum _ fun j _ => (hU x j).norm.pow_const 2).div (hw x)
  refine ⟨?_, ?_, ?_⟩
  · simp only [listF, srcI]
    exact hm.mul (Finset.measurable_sum _ fun x _ => (hmass x).mul ((hphi x).pow_const 2))
  · refine Measurable.of_eval_matrix _ fun i j => ?_
    simp only [listPhi, of_apply]
    exact Finset.measurable_sum _ fun x _ => (hphi x).mul
      (Complex.measurable_re.comp ((continuous_star.measurable.comp (hU x i)).mul (hU x j)))
  · have hT : Measurable fun ω => (S ω)ᵀ :=
      Measurable.of_eval_matrix _ fun x z => hS.eval_matrix
    have hI : Measurable fun ω => (D ω).G.map Complex.im :=
      Measurable.of_eval_matrix _ fun x z => Complex.measurable_im.comp hG.eval_matrix
    exact listStage_meas_mul (listStage_meas_mul hT hI) hS

/-- The two cuts at a state with measurable data are measurable. -/
private theorem listStage_meas_del {D : Ω → RespData l} (hm : Measurable fun ω => (D ω).m)
    (hβ : Measurable fun ω => (D ω).β) (hG : Measurable fun ω => (D ω).G)
    (hν : Measurable fun ω => (D ω).ν) {S : Ω → Matrix (Site l) (Fin kk) ℝ} (hS : Measurable S)
    (δ : ℝ) {P : Ω → Matrix (Fin kk) (Fin kk) ℝ} (hP : Measurable P) :
    Measurable fun ω => listDel δ (D ω) (S ω) (P ω) := by
  have hP1 : Measurable fun ω =>
      srcDel (1 - δ) (1 + δ) (srcGram (D ω) (S ω * P ω)) (P ω) :=
    (srcOps_measurable (1 - δ) (1 + δ) 0).1.comp
      ((listStage_meas_src hm hβ hG hν (listStage_meas_mul hS hP)).2.2.prodMk hP)
  unfold listDel
  exact listStage_meas_mul hP1
    ((listStage_meas_below (fun _ ht => ite_eq_left ht) (fun _ ht => ite_eq_right ht)).comp
      (listStage_meas_src hm hβ hG hν (listStage_meas_mul hS hP1)).2.1)

end Meas

/-! ### The first piece -/

section First

variable {l : ℕ} [NeZero l] {kk n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- One step of the clean evolution is a step of the base flow of the hopping matrix. -/
private theorem listStage_contStep (E γ ρ : ℝ) (p : (Site l → ℝ) × ℝ)
    (ν₀ : Site l → ℂ) : contStep E γ ρ p ν₀ = baseStep (hopping l) E γ ρ p ν₀ := by
  unfold contStep baseStep
  split_ifs with h1 h2 h2
  · exact congrArg some (h1.unique h1.exists.choose_spec (by
      rw [← listStage_ham]
      exact h2.exists.choose_spec))
  · exact absurd (by simpa only [listStage_ham] using h1) h2
  · exact absurd (by simpa only [listStage_ham] using h2) h1
  · rfl

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The native diagonal vanishes at time zero. -/
private theorem listStage_gridX_zero (g : GridNodes n) (γ : ℝ) (ω : GridSpace (Site l) n Ωs) :
    gridX g γ 0 ω = 0 := by
  funext x
  simp [gridX]

/-- The projections and the two charges along the first piece are known at their nodes. -/
private theorem listStage_firstMeas (E u γ ρ δ : ℝ) (m : ℂ) (g : GridNodes n) (q : Src l kk)
    (i : ℕ) :
    (Measurable[gridPast i] fun ω : GridSpace (Site l) n Ωs =>
        listRun δ (fun i => edgeDk E u γ ρ m g ω i) q.1 q.2 i) ∧
      ∀ i' ≤ i, (Measurable[gridPast i] fun ω : GridSpace (Site l) n Ωs =>
        listF (edgeDk E u γ ρ m g ω i)
          (q.1 * listRun δ (fun i => edgeDk E u γ ρ m g ω i) q.1 q.2 i')) ∧
      Measurable[gridPast i] fun ω : GridSpace (Site l) n Ωs =>
        srcH (edgeDk E u γ ρ m g ω i)
          (q.1 * listRun δ (fun i => edgeDk E u γ ρ m g ω i) q.1 q.2 i',
            listRun δ (fun i => edgeDk E u γ ρ m g ω i) q.1 q.2 i') := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
  have hν : ∀ i'' ≤ i, Measurable fun ω : GridSpace (Site l) n Ωs =>
      (rootPath E γ ρ m g ω i'').getD 0 := fun i'' h =>
    (rootPath_measurable E γ ρ m g i'').2.mono (gridPast_mono h) le_rfl
  have hZ : ∀ i'' ≤ i, Measurable fun ω : GridSpace (Site l) n Ωs => gridX g γ i'' ω :=
    fun i'' h => PathWarm.tsEvent_gridX_measurable g γ h
  have hP : ∀ i'' ≤ i, Measurable fun ω : GridSpace (Site l) n Ωs =>
      fieldPencil (respHam (gridX g γ i'' ω)) E (remVar γ (gridTime g i''))
        ((rootPath E γ ρ m g ω i'').getD 0) := fun i'' h => by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [fieldPencil, respHam, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply, smul_eq_mul]
    refine ((measurable_const.add ?_).sub measurable_const).sub (measurable_const.mul ?_)
    · by_cases hab : a = b
      · simp only [hab, ite_true]
        exact Complex.measurable_ofReal.comp ((measurable_pi_apply b).comp (hZ i'' h))
      · simp only [hab, ite_false]
        exact measurable_const
    · by_cases hab : a = b
      · simp only [hab, ite_true]
        exact (measurable_pi_apply b).comp (hν i'' h)
      · simp only [hab, ite_false]
        exact measurable_const
  have hm : ∀ i'' ≤ i, Measurable fun ω : GridSpace (Site l) n Ωs =>
      (edgeDk E u γ ρ m g ω i'').m := fun i'' _ => by
    simp only [edgeDk, clData]
    exact measurable_const
  have hβ : ∀ i'' ≤ i, Measurable fun ω : GridSpace (Site l) n Ωs =>
      (edgeDk E u γ ρ m g ω i'').β := fun i'' _ => by
    simp only [edgeDk, clData]
    exact measurable_const
  have hG : ∀ i'' ≤ i, Measurable fun ω : GridSpace (Site l) n Ωs =>
      (edgeDk E u γ ρ m g ω i'').G := fun i'' h => by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [edgeDk, clData, Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.mul (PathWarm.tsEvent_inv_meas (hP i'' h)).eval_matrix
  have hf : ∀ i'' ≤ i, Measurable fun ω : GridSpace (Site l) n Ωs =>
      (edgeDk E u γ ρ m g ω i'').ν := fun i'' h => by
    simp only [edgeDk, clData]
    exact measurable_pi_iff.mpr fun x => ((measurable_pi_apply x).comp (hν i'' h)).div_const _
  have hrun : ∀ i' ≤ i, Measurable fun ω : GridSpace (Site l) n Ωs =>
      listRun δ (fun i => edgeDk E u γ ρ m g ω i) q.1 q.2 i' := by
    intro i'
    induction i' with
    | zero =>
      intro h
      simp only [listRun]
      exact listStage_meas_del (hm 0 h) (hβ 0 h) (hG 0 h) (hf 0 h) measurable_const δ
        measurable_const
    | succ i' ih =>
      intro h
      simp only [listRun]
      exact listStage_meas_del (hm _ h) (hβ _ h) (hG _ h) (hf _ h) measurable_const δ
        (ih (by omega))
  refine ⟨hrun i le_rfl, fun i' hi' => ⟨?_, ?_⟩⟩
  · exact (listStage_meas_src (hm i le_rfl) (hβ i le_rfl) (hG i le_rfl) (hf i le_rfl)
      (listStage_meas_mul measurable_const (hrun i' hi'))).1
  · have h1 := (listStage_meas_src (hm i le_rfl) (hβ i le_rfl) (hG i le_rfl) (hf i le_rfl)
      (listStage_meas_mul (measurable_const (a := q.1)) (hrun i' hi'))).2.2
    simp only [srcH]
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    exact (h1.eval_matrix.sub (hrun i' hi').eval_matrix).pow_const 2

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- When the clean evolution starts, its state at time zero is the free state of §17.2. -/
private theorem listStage_edge_zero {E u γ ρ : ℝ} {m : ℂ} (g : GridNodes n) (hγ : 0 < γ)
    (hρ : 0 ≤ ρ) (hm : FreeRoot l E γ m) (ω : GridSpace (Site l) n Ωs)
    (h : (rootPath E γ ρ m g ω 0).isSome) :
    edgeDk E u γ ρ m g ω 0 = clData E u γ m.im (0, 0) (fun _ => m) := by
  have hX := listStage_gridX_zero g γ ω
  have ht := listStage_time_zero g
  have hroot := edgeDefs_root_zero (l := l) hγ hm
  have hν : rootPath E γ ρ m g ω 0 = some fun _ => m := by
    rw [rootPath, hX, ht] at h ⊢
    unfold contStep at h ⊢
    split_ifs at h ⊢ with h'
    · exact congrArg some (h'.unique h'.exists.choose_spec ⟨hroot, fun x => by
        rw [sub_self, norm_zero]; exact hρ⟩)
    · simp at h
  rw [edgeDk, hν, hX, ht, Option.getD_some]

end First

/-- The first piece `[0, dExp log 𝔟]` (§19 [sec:primary], §20.2 [sub:closure-4]): for a source of
`S₀` at time zero with Gram the identity and `F ≤ F_cap/4`, the histories with the bounds of
§17.3 [sub:warm-3] at every node up to `k₀` that fail `listTest` have probability at most
`exp(−k𝔟^{dExp/80000})`. -/
theorem listStage_first (Ca CL c₀ Ab B₀ aρ b : ℝ) (hCa : 0 < Ca) (hCL : 0 < CL) (hc₀ : 0 < c₀)
    (hAb : 1 ≤ Ab) (hB₀ : 31 ≤ B₀) (haρ : 19 ≤ aρ) (hb : 0 < b) :
    ∃ Cs Ag u₀ : ℝ, 0 < Cs ∧ ∀ u γ 𝔟 : ℝ, u₀ ≤ u →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ), |E| ≤ 4 → BasePt Ab B₀ u γ 𝔟 l E m → c₀ ≤ m.im →
    m.im ≤ 1 → ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (k₀ : ℕ),
    g.MeshCond ((l : ℝ) ^ 2) Ag → k₀ ≤ n → gridTime g k₀ = dExp * Real.log 𝔟 →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ (kk : ℕ) (S₀ : Matrix (Site l) (Fin kk) ℝ) (q : Src l kk), 1 ≤ kk →
    (kk : ℝ) ≤ CL * u * 𝔟 ^ (-(0.04 : ℝ)) → (∀ x i, 0 ≤ S₀ x i) → (∀ i, ∑ x, S₀ x i = 1) →
    ListSrc S₀ b q →
    srcGram (clData (l := l) E u γ m.im (0, 0) (fun _ => m)) q.1 = q.2 →
    listF (clData (l := l) E u γ m.im (0, 0) (fun _ => m)) q.1 ≤ listCap kk 𝔟 / 4 →
    let Fail : Set (GridSpace (Site l) n Ωs) :=
      {ω | ¬ listTest Cs u 𝔟 (fun i => edgeDk E u γ ρ m g ω i) q k₀}
    MeasurableSet[gridPast k₀] Fail ∧ (gridMeasure P).real
        ({ω | ∀ i ≤ k₀, EdgeCleanAt E u γ 𝔟 ρ Ca m g ω i} ∩ Fail) ≤
      Real.exp (-(kk * 𝔟 ^ (dExp / 80000))) := by
  obtain ⟨C₁, u₁, hC₁, hclean⟩ := listStage_cleanState Ab Ca c₀ hAb hCa hc₀
  obtain ⟨Ag, u₂, hrun⟩ := listStage_run C₁ CL c₀ Ab B₀ aρ b hC₁ hCL hc₀ hAb hB₀ haρ
  obtain ⟨u₃, hnum⟩ := listStage_nums 1 CL Ab b le_rfl hCL hAb
  refine ⟨2, Ag, max u₁ (max u₂ u₃), two_pos, ?_⟩
  intro u γ 𝔟 hu l _ E m hE hbase hY hY1 n Ωs _ P _ g k₀ hmesh hk₀ htime ρ kk S₀ q hkk hkkL hS0 hS1
    hq hgram hF Fail
  obtain ⟨hγ, hγu, h𝔟, h𝔟u, hub, -, hl, hl', hfree⟩ := hbase
  have hu1 := (le_max_left _ _).trans hu
  have hu2 := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hu3 := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  obtain ⟨-, hΛ, hV, hd4, -⟩ := hnum u γ 𝔟 hu3 hγ hγu h𝔟 h𝔟u hub l hl kk hkk hkkL
  have hu0 : 0 < u := by
    by_contra h
    linarith
  have hρ : 0 ≤ ρ := Real.rpow_nonneg (sq_nonneg _) _
  have hmeas := fun i => listStage_firstMeas (Ωs := Ωs) E u γ ρ (Real.log u ^ (-4 : ℤ)) m g q i
  have hlog : dExp * Real.log 𝔟 ≤ 60 * Real.log u := by
    have h1 : Real.log 𝔟 ≤ Real.log 2 + Real.log u := by
      rw [← Real.log_mul two_ne_zero hu0.ne']
      exact Real.log_le_log h𝔟 h𝔟u
    have h2 := Real.log_two_lt_d9
    have h3 : dExp = 1e-10 := rfl
    rw [h3]
    linarith
  have hfail : MeasurableSet[gridPast k₀] Fail := by
    have h1 : ∀ i ≤ k₀, (gridPast (ι := Site l) (n := n) (Ωs := Ωs) i) ≤ gridPast k₀ :=
      fun i hi => gridPast_mono hi
    exact (@listStage_testMeas _ (gridPast k₀) l kk k₀ _ 2 u 𝔟
      (fun ω i => edgeDk E u γ ρ m g ω i) (fun _ => q) measurable_const
      (fun i hi => ((hmeas i).2 i le_rfl).1.mono (h1 i hi) le_rfl) (hmeas k₀).1).compl
  refine ⟨hfail, ?_⟩
  have h := hrun u γ 𝔟 hu2 hγ hγu h𝔟 h𝔟u hub l hl hl' E m.im hE hY hY1 n Ωs P g 0 k₀ hmesh
    (by omega) (by rw [Nat.zero_add, htime]; exact hlog)
    (by
      rw [Nat.zero_add, htime, listStage_time_zero, sub_zero]
      refine le_trans (le_of_eq ?_) hd4
      rw [Real.rpow_def_of_pos h𝔟]
      ring_nf)
    (fun _ => hopping l) (fun ω i => rootPath E γ ρ m g ω i)
    (fun ω i => edgeDk E u γ ρ m g ω i) kk S₀ (fun _ => q)
    {ω | (rootPath E γ ρ m g ω 0).isSome} (fun _ => Anderson2D.Probe.realSym_hopping)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun s₀ i _ i' hi' ω w => listStage_rootPath_congr E γ ρ m g fun κ hκ =>
      listStage_gridX_le s₀ g γ (by omega) ω w)
    (fun ω i _ => by
      simp only [rootPath, Nat.zero_add]
      exact congrArg _ (funext fun ν₀ => listStage_contStep E γ ρ _ ν₀))
    (fun ω i _ => by rw [edgeDk, listStage_clData, Nat.zero_add])
    (fun i _ i' hi' => by
      rw [Nat.zero_add]
      exact (hmeas i).2 i' hi') hkk hkkL hS0 hS1
    (fun ω hω => by
      have e := listStage_edge_zero (u := u) g hγ hρ hfree ω hω
      simp only [e]
      exact ⟨hq, hgram, hF⟩) Set.univ MeasurableSet.univ
  have hprob := listStage_grid_prob (ι := Site l) P
  rw [measure_univ, mul_one, Set.univ_inter] at h
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (le_trans (measure_mono ?_) h)
  rintro ω ⟨h1, h2⟩
  exact ⟨(h1 0 (Nat.zero_le _)).1, fun i hi => hclean u γ 𝔟 hu1 hγ h𝔟 h𝔟u hub l E ρ m hY n Ωs g ω i
    ((listStage_time_mono g hi).trans htime.le) (h1 i hi), h2⟩

end AndersonEdge
