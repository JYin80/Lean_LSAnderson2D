module

public import Anderson2D.Grid.Space
public import Anderson2D.Grid.Scalar
public import Mathlib.Probability.Independence.Integration

/-!
# Conditional Fubini and the grid maximal bound

A Markov bound for the measure of the bad parameter set in a conditional Fubini argument, and the
Gaussian maximal inequality for the grid sums from a node on, uniform in the mesh.

Both are used in the continuation argument of the subsection "Continuation to the absorbing
potential" that gives (40.7) [ct:prob]: the maximal bound controls the potential along a
successful history, and the Fubini–Markov bound controls the measure of failed spectral
parameters.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Grid

noncomputable section

namespace Anderson2D.Native

/-- (B1): if `μ(A ∩ F^z) ≤ εμ(A)` for every `z ∈ I` and `ω₁(I) ≤ 1`, then
`μ(A ∩ {ω₁(F_ω ∩ I) > θ}) ≤ (ε/θ)μ(A)`. -/
theorem fubini_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Set Ω) (hA : MeasurableSet A) (F : Set (Ω × ℝ)) (hF : MeasurableSet F) (I : Set ℝ)
    (hI : MeasurableSet I) (ω₁ : Measure ℝ) [SFinite ω₁] (hω : ω₁ I ≤ 1) (ε θ : ENNReal)
    (hθ : 0 < θ) (hθ' : θ ≠ ⊤) (h : ∀ z ∈ I, μ (A ∩ {ω | (ω, z) ∈ F}) ≤ ε * μ A) :
    μ (A ∩ {ω | θ < ω₁ ({z | (ω, z) ∈ F} ∩ I)}) ≤ ε / θ * μ A := by
  set S : Set (Ω × ℝ) := F ∩ (Set.univ ×ˢ I) with hS
  have hSm : MeasurableSet S := hF.inter (MeasurableSet.univ.prod hI)
  set G : Ω → ENNReal := fun ω => ω₁ ({z | (ω, z) ∈ F} ∩ I) with hG
  have hGeq : ∀ ω, G ω = ω₁ (Prod.mk ω ⁻¹' S) := by
    intro ω
    simp only [hG, hS]
    congr 1
    ext z
    simp
  have hGm : Measurable G := by
    have := measurable_measure_prodMk_left (ν := ω₁) hSm
    rwa [show G = fun ω => ω₁ (Prod.mk ω ⁻¹' S) from funext hGeq]
  set μ' : Measure Ω := μ.restrict A with hμ'
  -- Markov in `ω`
  have hmarkov : θ * μ' {ω | θ ≤ G ω} ≤ ∫⁻ ω, G ω ∂μ' := mul_meas_ge_le_lintegral hGm θ
  have hset : μ (A ∩ {ω | θ < G ω}) ≤ μ' {ω | θ ≤ G ω} := by
    rw [hμ', Measure.restrict_apply' hA, Set.inter_comm]
    exact measure_mono fun ω hω => ⟨show θ ≤ G ω from le_of_lt hω.1, hω.2⟩
  -- Tonelli on `A × I`
  have htonelli : ∫⁻ ω, G ω ∂μ' = ∫⁻ z, μ' ((fun ω => (ω, z)) ⁻¹' S) ∂ω₁ := by
    simp_rw [hGeq]
    rw [← Measure.prod_apply hSm, Measure.prod_apply_symm hSm]
  have hslice : ∫⁻ z, μ' ((fun ω => (ω, z)) ⁻¹' S) ∂ω₁ ≤ ε * μ A * ω₁ I := by
    calc ∫⁻ z, μ' ((fun ω => (ω, z)) ⁻¹' S) ∂ω₁
        ≤ ∫⁻ z, I.indicator (fun _ => ε * μ A) z ∂ω₁ := by
          refine lintegral_mono fun z => ?_
          by_cases hz : z ∈ I
          · rw [Set.indicator_of_mem hz]
            have hpre : (fun ω => (ω, z)) ⁻¹' S = {ω | (ω, z) ∈ F} := by
              ext ω
              simp [hS, hz]
            rw [hpre, hμ', Measure.restrict_apply' hA, Set.inter_comm]
            exact h z hz
          · rw [Set.indicator_of_notMem hz]
            have hpre : (fun ω => (ω, z)) ⁻¹' S = ∅ := by
              ext ω
              simp [hS, hz]
            rw [hpre]
            simp
      _ = ε * μ A * ω₁ I := lintegral_indicator_const hI _
  have hmain : θ * μ (A ∩ {ω | θ < G ω}) ≤ ε * μ A := by
    calc θ * μ (A ∩ {ω | θ < G ω}) ≤ θ * μ' {ω | θ ≤ G ω} := by gcongr
      _ ≤ ∫⁻ ω, G ω ∂μ' := hmarkov
      _ ≤ ε * μ A * ω₁ I := htonelli ▸ hslice
      _ ≤ ε * μ A * 1 := by gcongr
      _ = ε * μ A := mul_one _
  have hdiv : ε / θ * μ A = ε * μ A / θ := by
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc]
  rw [hdiv, ENNReal.le_div_iff_mul_le (Or.inl hθ.ne') (Or.inl hθ'), mul_comm]
  exact hmain


section GridMax

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
  [∀ k, MeasurableSpace (Ωs k)]

/-- Every step variance of the grid is nonnegative, and positive on the steps `m < n`. -/
private theorem fm_stepVarN_pos (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) {m : ℕ} (hm : m < n) :
    0 < g.stepVarN γ m := by
  simp only [GridNodes.stepVarN, hm, dite_true, GridNodes.stepVar, remVar]
  have h : g.time (Fin.castSucc ⟨m, hm⟩) < g.time (Fin.succ ⟨m, hm⟩) :=
    g.strictMono Fin.castSucc_lt_succ
  have h2 := Real.exp_lt_exp.2 (neg_lt_neg h)
  nlinarith

/-- Every step variance of the grid is nonnegative. -/
private theorem fm_stepVarN_nonneg (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    0 ≤ g.stepVarN γ m := by
  by_cases hm : m < n
  · exact (fm_stepVarN_pos g hγ hm).le
  · simp [GridNodes.stepVarN, hm]

omit [Fintype ι] in
/-- The draw of a step before node `k` at a site is measurable for the past at `k`. -/
private theorem fm_measurable_drawAt_past {j k : ℕ} (hjk : j < k) (x : ι) :
    Measurable[gridPast k] fun ω : GridSpace ι n Ωs => drawAt ω j x := by
  by_cases h : j < n
  · have he : (fun ω : GridSpace ι n Ωs => drawAt ω j x) = fun ω => ω.2.1 ⟨j, h⟩ x := by
      funext ω; simp [drawAt, h]
    have hm : Measurable[gridPast k] fun ω : GridSpace ι n Ωs => ω.2.1 ⟨j, h⟩ := by
      rw [measurable_iff_comap_le]
      exact le_sup_of_le_right (le_iSup₂_of_le (⟨j, h⟩ : Fin n) hjk le_rfl)
    rw [he]
    exact (measurable_pi_apply x).comp hm
  · have he : (fun ω : GridSpace ι n Ωs => drawAt ω j x) = fun _ => 0 := by
      funext ω; simp [drawAt, h]
    rw [he]
    exact measurable_const

omit [Fintype ι] in
/-- The draw of a step at a site is measurable for the future at that step. -/
private theorem fm_measurable_drawAt_future (k : ℕ) (x : ι) :
    Measurable[gridFuture k] fun ω : GridSpace ι n Ωs => drawAt ω k x := by
  by_cases h : k < n
  · have he : (fun ω : GridSpace ι n Ωs => drawAt ω k x) = fun ω => ω.2.1 ⟨k, h⟩ x := by
      funext ω; simp [drawAt, h]
    have hm : Measurable[gridFuture k] fun ω : GridSpace ι n Ωs => ω.2.1 ⟨k, h⟩ := by
      rw [measurable_iff_comap_le]
      exact le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) le_rfl le_rfl))
    rw [he]
    exact (measurable_pi_apply x).comp hm
  · have he : (fun ω : GridSpace ι n Ωs => drawAt ω k x) = fun _ => 0 := by
      funext ω; simp [drawAt, h]
    rw [he]
    exact measurable_const

omit [Fintype ι] in
/-- The draw of a step at a site is measurable for the product σ-algebra. -/
private theorem fm_measurable_drawAt (k : ℕ) (x : ι) :
    Measurable fun ω : GridSpace ι n Ωs => drawAt ω k x := by
  by_cases h : k < n
  · have he : (fun ω : GridSpace ι n Ωs => drawAt ω k x) = fun ω => ω.2.1 ⟨k, h⟩ x := by
      funext ω; simp [drawAt, h]
    rw [he]
    exact (measurable_pi_apply x).comp ((measurable_pi_apply (⟨k, h⟩ : Fin n)).comp
      (measurable_fst.comp measurable_snd))
  · have he : (fun ω : GridSpace ι n Ωs => drawAt ω k x) = fun _ => 0 := by
      funext ω; simp [drawAt, h]
    rw [he]
    exact measurable_const

/-- Under the grid law a draw of a step before the last one, at one site, is a standard Gaussian. -/
private theorem fm_law (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {k : ℕ} (hk : k < n) (x : ι) :
    MeasurePreserving (fun ω : GridSpace ι n Ωs => ω.2.1 ⟨k, hk⟩ x) (gridMeasure P)
      (gaussianReal 0 1) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have h1 : MeasurePreserving (fun ω : GridSpace ι n Ωs => ω.2.1 ⟨k, hk⟩) (gridMeasure P)
      (stdGauss ι) :=
    (measurePreserving_eval (fun _ : Fin n => stdGauss ι) ⟨k, hk⟩).comp
      (measurePreserving_fst.comp measurePreserving_snd)
  have h2 : MeasurePreserving (fun w : ι → ℝ => w x) (stdGauss ι) (gaussianReal 0 1) := by
    unfold stdGauss
    exact measurePreserving_eval (fun _ : ι => gaussianReal 0 1) x
  exact h2.comp h1

/-- The exponential martingale of the grid sums from node `k₁` at one site, conditioned on a
past event `A ∈ ℱ_{k₁}`: the event that its level reaches `y > 0` at some node `k₁ ≤ k ≤ n` has
measure at most `y⁻¹ μ(A)`. -/
private theorem fm_ville (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (k₁ : ℕ) (x : ι) (t : ℝ)
    (A : Set (GridSpace ι n Ωs)) (hA : MeasurableSet[gridPast k₁] A) {y : ℝ} (hy : 0 < y) :
    gridMeasure P (A ∩ {ω | ∃ k, k₁ ≤ k ∧ k ≤ n ∧
        y ≤ Real.exp (t * (∑ m ∈ Finset.Ico k₁ k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x) -
          t ^ 2 / 2 * ∑ m ∈ Finset.Ico k₁ k, g.stepVarN γ m)}) ≤
      ENNReal.ofReal (1 / y) * gridMeasure P A := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hv0 := fm_stepVarN_nonneg g hγ
  -- the factors and the exponential process
  let Y : ℕ → GridSpace ι n Ωs → ℝ := fun m ω =>
    Real.exp (t * (Real.sqrt (g.stepVarN γ m) * drawAt ω m x) - t ^ 2 / 2 * g.stepVarN γ m)
  let Z : ℕ → GridSpace ι n Ωs → ℝ := fun k ω => ∏ m ∈ Finset.Ico k₁ k, Y m ω
  have hYpast : ∀ m, Measurable[gridPast (m + 1)] (Y m) := fun m =>
    ((((fm_measurable_drawAt_past (Nat.lt_succ_self m) x).const_mul _).const_mul t).sub
      measurable_const).exp
  have hZm : ∀ k, Measurable[gridPast k] (Z k) := by
    intro k
    refine Finset.measurable_prod _ fun m hm => ?_
    exact (hYpast m).mono (gridPast_mono (Finset.mem_Ico.1 hm).2) le_rfl
  have hYfut : ∀ m, Measurable[gridFuture m] (Y m) := fun m =>
    ((((fm_measurable_drawAt_future m x).const_mul _).const_mul t).sub measurable_const).exp
  have hYfull : ∀ m, Measurable (Y m) := fun m =>
    ((((fm_measurable_drawAt m x).const_mul _).const_mul t).sub measurable_const).exp
  -- each factor is integrable with mean one
  have hY1 : ∀ m, Integrable (Y m) (gridMeasure P) ∧ ∫ ω, Y m ω ∂gridMeasure P = 1 := by
    intro m
    by_cases hm : m < n
    · set a : ℝ := t * Real.sqrt (g.stepVarN γ m) with ha
      set b : ℝ := t ^ 2 / 2 * g.stepVarN γ m with hb
      have hYeq : Y m = fun ω => Real.exp (-b) *
          Real.exp (a * (fun ω : GridSpace ι n Ωs => ω.2.1 ⟨m, hm⟩ x) ω) := by
        funext ω
        simp only [Y, ← Real.exp_add, drawAt, hm, dite_true, ha, hb]
        congr 1
        ring
      have hmp := fm_law P hm x
      have hint0 : Integrable (fun s : ℝ => Real.exp (-b) * Real.exp (a * s))
          (gaussianReal 0 1) := (integrable_exp_mul_gaussianReal a).const_mul _
      have hmeas0 : Measurable fun s : ℝ => Real.exp (-b) * Real.exp (a * s) := by fun_prop
      have hval : ∫ s : ℝ, Real.exp (-b) * Real.exp (a * s) ∂gaussianReal 0 1 = 1 := by
        rw [integral_const_mul]
        have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) a
        have h' : ∫ s : ℝ, Real.exp (a * s) ∂gaussianReal 0 1 = Real.exp (a ^ 2 / 2) := by
          simpa [mgf] using h
        rw [h', ← Real.exp_add]
        have : -b + a ^ 2 / 2 = 0 := by rw [ha, hb, mul_pow, Real.sq_sqrt (hv0 m)]; ring
        rw [this, Real.exp_zero]
      rw [hYeq]
      refine ⟨(hmp.integrable_comp hmeas0.aestronglyMeasurable).2 hint0, ?_⟩
      have hmap := integral_map (μ := gridMeasure P) hmp.measurable.aemeasurable
        (f := fun s : ℝ => Real.exp (-b) * Real.exp (a * s)) hmeas0.aestronglyMeasurable
      rw [hmp.map_eq, hval] at hmap
      exact hmap.symm
    · have h1 : ∀ ω, Y m ω = 1 := by
        intro ω
        have hz : g.stepVarN γ m = 0 := by simp [GridNodes.stepVarN, hm]
        simp [Y, hz]
      have hYe : Y m = fun _ => 1 := funext h1
      rw [hYe]
      exact ⟨integrable_const _, by simp⟩
  -- independence of the next factor from the past
  have hindep : ∀ k, IndepFun (Z k) (Y k) (gridMeasure P) := by
    intro k
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left
      (indep_of_indep_of_le_right (gridFuture_indep P k) (hYfut k).comap_le) (hZm k).comap_le
  have hZsucc : ∀ k, k₁ ≤ k → Z (k + 1) = Z k * Y k := by
    intro k hk
    funext ω
    simp only [Z, Pi.mul_apply]
    exact Finset.prod_Ico_succ_top hk _
  have hZint : ∀ j, Integrable (Z (k₁ + j)) (gridMeasure P) := by
    intro j
    induction j with
    | zero => simp [Z]
    | succ j ih =>
      rw [← add_assoc, hZsucc _ (Nat.le_add_right _ _)]
      exact IndepFun.integrable_mul (hindep _) ih (hY1 _).1
  have hstep : ∀ k, k₁ ≤ k →
      (gridMeasure P)[Z (k + 1) | gridPast k] =ᵐ[gridMeasure P] Z k := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hZk := hZint j
    rw [hZsucc _ (Nat.le_add_right _ _)]
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := gridPast (k₁ + j))
      (hZm _).stronglyMeasurable (IndepFun.integrable_mul (hindep _) hZk (hY1 _).1) (hY1 _).1
    have h2 : (gridMeasure P)[Y (k₁ + j) | gridPast (k₁ + j)] =ᵐ[gridMeasure P]
        fun _ => (gridMeasure P)[Y (k₁ + j)] :=
      condExp_indep_eq (m₁ := MeasurableSpace.comap (Y (k₁ + j)) inferInstance)
        (hYfull _).comap_le (gridPast_le _) (comap_measurable _).stronglyMeasurable
        (Indep.symm (indep_of_indep_of_le_right (gridFuture_indep P (k₁ + j))
          (hYfut _).comap_le))
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [hω1, Pi.mul_apply, hω2, (hY1 _).2, mul_one]
  -- the process restricted to `A`, from node `k₁` on
  let 𝓕 : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace ι n Ωs)) :=
    { seq := fun j => gridPast (k₁ + j)
      mono' := fun i j hij => gridPast_mono (by omega)
      le' := fun j => gridPast_le _ }
  let W : ℕ → GridSpace ι n Ωs → ℝ := fun j => A.indicator (Z (k₁ + j))
  have hAj : ∀ j, MeasurableSet[gridPast (k₁ + j)] A := fun j =>
    gridPast_mono (Nat.le_add_right _ _) A hA
  have hWsup : Supermartingale W 𝓕 (gridMeasure P) := by
    refine supermartingale_nat (fun j => ?_)
      (fun j => (hZint j).indicator (gridPast_le _ A (hAj j))) (fun j => ?_)
    · exact ((hZm (k₁ + j)).indicator (hAj j)).stronglyMeasurable
    · have h := condExp_indicator (m := gridPast (k₁ + j)) (hZint (j + 1)) (hAj j)
      filter_upwards [h, hstep (k₁ + j) (Nat.le_add_right _ _)] with ω h1 h2
      change (gridMeasure P)[A.indicator (Z (k₁ + (j + 1))) | gridPast (k₁ + j)] ω ≤
        A.indicator (Z (k₁ + j)) ω
      rw [h1]
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        exact h2.le
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  have hWnn : ∀ j ω, 0 ≤ W j ω := fun j ω =>
    Set.indicator_nonneg (fun ω _ => Finset.prod_nonneg fun m _ => (Real.exp_pos _).le) ω
  have hville := ville_supermartingale 𝓕 W hWsup hWnn (n - k₁) y hy
  have hW0 : ∫ ω, W 0 ω ∂gridMeasure P = (gridMeasure P).real A := by
    have : W 0 = A.indicator (fun _ => (1 : ℝ)) := by
      funext ω
      simp [W, Z]
    rw [this, integral_indicator_const _ (gridPast_le _ A hA)]
    simp [measureReal_def]
  have hsub : A ∩ {ω | ∃ k, k₁ ≤ k ∧ k ≤ n ∧
        y ≤ Real.exp (t * (∑ m ∈ Finset.Ico k₁ k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x) -
          t ^ 2 / 2 * ∑ m ∈ Finset.Ico k₁ k, g.stepVarN γ m)} ⊆
      {ω | ∃ j ≤ n - k₁, y ≤ W j ω} := by
    rintro ω ⟨hωA, k, hk1, hkn, hk⟩
    refine ⟨k - k₁, by omega, ?_⟩
    have hk' : k₁ + (k - k₁) = k := by omega
    have hZk : Z k ω = Real.exp (t * (∑ m ∈ Finset.Ico k₁ k,
        Real.sqrt (g.stepVarN γ m) * drawAt ω m x) -
          t ^ 2 / 2 * ∑ m ∈ Finset.Ico k₁ k, g.stepVarN γ m) := by
      simp only [Z, Y]
      rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [W, Set.indicator_of_mem hωA]
    rw [hk', hZk]
    exact hk
  calc gridMeasure P (A ∩ {ω | ∃ k, k₁ ≤ k ∧ k ≤ n ∧
        y ≤ Real.exp (t * (∑ m ∈ Finset.Ico k₁ k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x) -
          t ^ 2 / 2 * ∑ m ∈ Finset.Ico k₁ k, g.stepVarN γ m)})
      ≤ gridMeasure P {ω | ∃ j ≤ n - k₁, y ≤ W j ω} := measure_mono hsub
    _ = ENNReal.ofReal ((gridMeasure P).real {ω | ∃ j ≤ n - k₁, y ≤ W j ω}) :=
        (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal ((gridMeasure P).real A / y) :=
        ENNReal.ofReal_le_ofReal (by rw [← hW0]; exact hville)
    _ = ENNReal.ofReal (1 / y) * gridMeasure P A := by
        rw [show (gridMeasure P).real A / y = 1 / y * (gridMeasure P).real A by ring,
          ENNReal.ofReal_mul (by positivity), ofReal_measureReal]

/-- The exponent of the exponential martingale at level `lam` and tilt `s·lam/Vt`, with `s = ±1`. -/
private theorem fm_exponent {lam Vt S V s : ℝ} (hlam : 0 < lam) (hVt : 0 < Vt)
    (hVV : V ≤ Vt) (hs : s = 1 ∨ s = -1) (hS : lam ≤ s * S) :
    lam ^ 2 / (2 * Vt) ≤ s * lam / Vt * S - (s * lam / Vt) ^ 2 / 2 * V := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have e1 : s * lam / Vt * S = lam / Vt * (s * S) := by ring
  have e2 : (s * lam / Vt) ^ 2 = lam ^ 2 / Vt ^ 2 := by rw [div_pow, mul_pow, hs2, one_mul]
  have h1 : lam / Vt * lam ≤ lam / Vt * (s * S) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  have h2 : lam ^ 2 / Vt ^ 2 / 2 * V ≤ lam ^ 2 / Vt ^ 2 / 2 * Vt :=
    mul_le_mul_of_nonneg_left hVV (by positivity)
  have h3 : lam ^ 2 / Vt ^ 2 / 2 * Vt = lam ^ 2 / (2 * Vt) := by field_simp
  have h4 : lam / Vt * lam = lam ^ 2 / Vt := by ring
  have h5 : lam ^ 2 / (2 * Vt) = lam ^ 2 / Vt - lam ^ 2 / (2 * Vt) := by field_simp; ring
  rw [e1, e2]
  linarith

end GridMax

/-- (B2): the grid form of the Brownian maximal inequality, uniform in the mesh. -/
theorem grid_maximal {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (γ : ℝ) (hγ : 0 < γ) (k₁ : ℕ) (A : Set (GridSpace (Site l) n Ωs))
    (hA : MeasurableSet[gridPast k₁] A) (lam : ℝ) (hlam : 0 < lam) :
    gridMeasure P (A ∩ {ω | ∃ k, k₁ ≤ k ∧ k ≤ n ∧ ∃ x, lam ≤
        |∑ m ∈ Finset.Ico k₁ k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x|}) ≤
      ENNReal.ofReal (2 * (l : ℝ) ^ 2 *
        Real.exp (-lam ^ 2 / (2 * ∑ m ∈ Finset.Ico k₁ n, g.stepVarN γ m))) *
        gridMeasure P A := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hv0 := fm_stepVarN_nonneg g hγ
  by_cases hk : k₁ < n
  swap
  · -- no step after `k₁`: the event is empty
    have hempty : A ∩ {ω | ∃ k, k₁ ≤ k ∧ k ≤ n ∧ ∃ x, lam ≤
        |∑ m ∈ Finset.Ico k₁ k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x|} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      obtain ⟨_, k, hk1, hkn, x, hx⟩ := hω
      have hkk : k = k₁ := by omega
      subst hkk
      simp at hx
      linarith
    rw [hempty]
    simp
  set Vt : ℝ := ∑ m ∈ Finset.Ico k₁ n, g.stepVarN γ m with hVt
  have hVtpos : 0 < Vt :=
    Finset.sum_pos' (fun m _ => hv0 m)
      ⟨k₁, Finset.mem_Ico.2 ⟨le_rfl, hk⟩, fm_stepVarN_pos g hγ hk⟩
  set y : ℝ := Real.exp (lam ^ 2 / (2 * Vt)) with hy
  have hypos : 0 < y := Real.exp_pos _
  set sgn : Bool → ℝ := fun b => if b then 1 else -1 with hsgn
  have hsgn' : ∀ b, sgn b = 1 ∨ sgn b = -1 := by
    intro b; cases b <;> simp [hsgn]
  -- the events of one site and one sign
  let E : Site l × Bool → Set (GridSpace (Site l) n Ωs) := fun p => {ω | ∃ k, k₁ ≤ k ∧ k ≤ n ∧
    y ≤ Real.exp (sgn p.2 * lam / Vt * (∑ m ∈ Finset.Ico k₁ k,
        Real.sqrt (g.stepVarN γ m) * drawAt ω m p.1) -
      (sgn p.2 * lam / Vt) ^ 2 / 2 * ∑ m ∈ Finset.Ico k₁ k, g.stepVarN γ m)}
  have hsub : A ∩ {ω | ∃ k, k₁ ≤ k ∧ k ≤ n ∧ ∃ x, lam ≤
        |∑ m ∈ Finset.Ico k₁ k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x|} ⊆
      ⋃ p, A ∩ E p := by
    rintro ω ⟨hωA, k, hk1, hkn, x, hx⟩
    have hVV : ∑ m ∈ Finset.Ico k₁ k, g.stepVarN γ m ≤ Vt :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hkn)
        fun m _ _ => hv0 m
    have hmem : ∃ b : Bool, lam ≤ sgn b * ∑ m ∈ Finset.Ico k₁ k,
        Real.sqrt (g.stepVarN γ m) * drawAt ω m x := by
      rcases le_abs'.1 hx with h | h
      · exact ⟨false, by simp only [hsgn, Bool.false_eq_true, ite_false]; linarith⟩
      · exact ⟨true, by simp only [hsgn, ite_true]; linarith⟩
    obtain ⟨b, hb⟩ := hmem
    refine Set.mem_iUnion.2 ⟨(x, b), hωA, k, hk1, hkn, ?_⟩
    exact Real.exp_le_exp.2 (fm_exponent hlam hVtpos hVV (hsgn' b) hb)
  have hE : ∀ p, gridMeasure P (A ∩ E p) ≤ ENNReal.ofReal (Real.exp (-lam ^ 2 / (2 * Vt))) *
      gridMeasure P A := by
    intro p
    refine (fm_ville P g hγ k₁ p.1 (sgn p.2 * lam / Vt) A hA hypos).trans (le_of_eq ?_)
    rw [hy, one_div, ← Real.exp_neg, neg_div]
  calc gridMeasure P (A ∩ {ω | ∃ k, k₁ ≤ k ∧ k ≤ n ∧ ∃ x, lam ≤
        |∑ m ∈ Finset.Ico k₁ k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x|})
      ≤ gridMeasure P (⋃ p, A ∩ E p) := measure_mono hsub
    _ ≤ ∑ p, gridMeasure P (A ∩ E p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : Site l × Bool, ENNReal.ofReal (Real.exp (-lam ^ 2 / (2 * Vt))) *
          gridMeasure P A := Finset.sum_le_sum fun p _ => hE p
    _ = ENNReal.ofReal (2 * (l : ℝ) ^ 2 * Real.exp (-lam ^ 2 / (2 * Vt))) *
          gridMeasure P A := by
        have hcard : Fintype.card (Site l) = l * l := by
          unfold Site; rw [Fintype.card_prod, ZMod.card]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
          hcard, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          show 2 * (l : ℝ) ^ 2 = ((l * l * 2 : ℕ) : ℝ) by push_cast; ring,
          ENNReal.ofReal_natCast]
        push_cast
        ring

end Anderson2D.Native
