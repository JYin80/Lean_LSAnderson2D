module

public import Anderson2D.Grid.Freeze
public import Mathlib.Probability.Martingale.Basic

/-!
# Scalar maximal inequality on the grid

Ville's inequality for nonnegative supermartingales, and the maximal inequality
`P(∃ k ≤ n, M_k ≥ r) ≤ e^{−r²/(2σ²)}` for a predictable Gaussian sum on the grid whose steps are
frozen by an even indicator, under a deterministic bracket cap `σ²`.

The second inequality is the one-sided scalar form, on the discrete grid, of the exponential
martingale inequality of Section 6.1.2 [sc-A6-4].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

noncomputable section

namespace Anderson2D.Grid

/-- A nonnegative adapted process whose lower integral at time `0` is at most `c` and which does
not increase in mean on past events where it is below `lam` satisfies
`lam · P(∃ j ≤ K, lam ≤ M_j) ≤ c`. -/
private theorem scalar_maximal_lintegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} (K : ℕ) (hM : ∀ n, Measurable[𝓕 n] (M n))
    {c : ℝ≥0∞} (hM1 : ∫⁻ ω, ENNReal.ofReal (M 0 ω) ∂P ≤ c) {lam : ℝ}
    (hstep : ∀ n < K, ∀ A : Set Ω, MeasurableSet[𝓕 n] A → A ⊆ {ω | M n ω < lam} →
      ∫⁻ ω in A, ENNReal.ofReal (M (n + 1) ω) ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (M n ω) ∂P) :
    ENNReal.ofReal lam * P {ω | ∃ j ≤ K, lam ≤ M j ω} ≤ c := by
  have hMmeas : ∀ n, Measurable (M n) := fun n => (hM n).mono (𝓕.le n) le_rfl
  have hBm : ∀ n, MeasurableSet[𝓕 n] {ω | ∀ j < n, M j ω < lam} := by
    intro n
    have : {ω | ∀ j < n, M j ω < lam} = ⋂ j ∈ Finset.range n, {ω | M j ω < lam} := by
      ext ω; simp
    rw [this]
    refine Finset.measurableSet_biInter _ fun j hj => ?_
    have hj' : j ≤ n := (Finset.mem_range.1 hj).le
    exact 𝓕.mono hj' _ ((hM j) measurableSet_Iio)
  have hBm' : ∀ n, MeasurableSet {ω | ∀ j < n, M j ω < lam} := fun n => 𝓕.le n _ (hBm n)
  have hDm : ∀ n, MeasurableSet {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω} := fun n =>
    (hBm' n).inter (measurableSet_le measurable_const (hMmeas n))
  have hsplit : ∀ n, {ω | ∃ j < n + 1, lam ≤ M j ω} = {ω | ∃ j < n, lam ≤ M j ω}
      ∪ {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω} := by
    intro n
    ext ω
    constructor
    · rintro ⟨j, hj, hl⟩
      by_cases h : ∃ j < n, lam ≤ M j ω
      · exact Or.inl h
      · right
        refine ⟨fun i hi => not_le.1 fun hle => h ⟨i, hi, hle⟩, ?_⟩
        have : j = n := by
          by_contra hne
          exact h ⟨j, by omega, hl⟩
        exact this ▸ hl
    · rintro (⟨j, hj, hl⟩ | ⟨_, hl⟩)
      · exact ⟨j, by omega, hl⟩
      · exact ⟨n, by omega, hl⟩
  have hdisj : ∀ n, Disjoint {ω | ∃ j < n, lam ≤ M j ω}
      {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω} := by
    intro n
    rw [Set.disjoint_left]
    rintro ω ⟨j, hj, hl⟩ ⟨h, _⟩
    exact absurd (h j hj) (not_lt.2 hl)
  have hMarkov : ∀ n, ENNReal.ofReal lam * P {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω}
      ≤ ∫⁻ ω in {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω}, ENNReal.ofReal (M n ω) ∂P := by
    intro n
    calc _ = ∫⁻ ω in {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω}, ENNReal.ofReal lam ∂P := by
          rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' (hDm n) fun ω hω => ENNReal.ofReal_le_ofReal hω.2
  -- invariant
  have key : ∀ n ≤ K, ∫⁻ ω in {ω | ∀ j < n, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P
      + ENNReal.ofReal lam * P {ω | ∃ j < n, lam ≤ M j ω} ≤ c := by
    intro n
    induction n with
    | zero => intro _; simpa using hM1
    | succ n ih =>
      intro hn
      have ih' := ih (Nat.le_of_succ_le hn)
      have hB'eq : {ω | ∀ j < n + 1, M j ω < lam}
          = {ω | ∀ j < n, M j ω < lam} ∩ {ω | M n ω < lam} := by
        ext ω
        constructor
        · intro h; exact ⟨fun j hj => h j (by omega), h n (by omega)⟩
        · rintro ⟨h1, h2⟩ j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          exacts [h1 j hj, h2]
      have hBeq : {ω | ∀ j < n, M j ω < lam} = {ω | ∀ j < n + 1, M j ω < lam}
          ∪ {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω} := by
        ext ω
        constructor
        · intro h
          by_cases h2 : M n ω < lam
          · left; rw [hB'eq]; exact ⟨h, h2⟩
          · exact Or.inr ⟨h, not_lt.1 h2⟩
        · rintro (h | ⟨h, _⟩)
          · rw [hB'eq] at h; exact h.1
          · exact h
      have hdisj' : Disjoint {ω | ∀ j < n + 1, M j ω < lam}
          {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω} := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        exact absurd h2.2 (not_le.2 (h1 n (Nat.lt_succ_self n)))
      have h1 : ∫⁻ ω in {ω | ∀ j < n + 1, M j ω < lam}, ENNReal.ofReal (M (n + 1) ω) ∂P
          ≤ ∫⁻ ω in {ω | ∀ j < n + 1, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P := by
        refine hstep n (Nat.lt_of_succ_le hn) _ ?_ ?_
        · rw [hB'eq]
          exact (hBm n).inter ((hM n) measurableSet_Iio)
        · intro ω hω; exact hω n (Nat.lt_succ_self n)
      have h2 : ∫⁻ ω in {ω | ∀ j < n, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P
          = ∫⁻ ω in {ω | ∀ j < n + 1, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P
            + ∫⁻ ω in {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω}, ENNReal.ofReal (M n ω) ∂P := by
        conv_lhs => rw [hBeq]
        rw [lintegral_union (hDm n) hdisj']
      have h4 := measure_union (μ := P) (hdisj n) (hDm n)
      rw [← hsplit n] at h4
      calc ∫⁻ ω in {ω | ∀ j < n + 1, M j ω < lam}, ENNReal.ofReal (M (n + 1) ω) ∂P
            + ENNReal.ofReal lam * P {ω | ∃ j < n + 1, lam ≤ M j ω}
          ≤ ∫⁻ ω in {ω | ∀ j < n + 1, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P
            + (ENNReal.ofReal lam * P {ω | ∃ j < n, lam ≤ M j ω}
              + ∫⁻ ω in {ω | (∀ j < n, M j ω < lam) ∧ lam ≤ M n ω},
                  ENNReal.ofReal (M n ω) ∂P) := by
            rw [h4, mul_add]
            gcongr
            exact hMarkov n
        _ = ∫⁻ ω in {ω | ∀ j < n, M j ω < lam}, ENNReal.ofReal (M n ω) ∂P
            + ENNReal.ofReal lam * P {ω | ∃ j < n, lam ≤ M j ω} := by
            rw [h2]; ring
        _ ≤ c := ih'
  -- the last step
  have hset : {ω | ∃ j ≤ K, lam ≤ M j ω} = {ω | ∃ j < K + 1, lam ≤ M j ω} := by
    ext ω; simp only [Nat.lt_succ_iff]
  have h4 := measure_union (μ := P) (hdisj K) (hDm K)
  rw [← hsplit K] at h4
  have h5 : ∫⁻ ω in {ω | (∀ j < K, M j ω < lam) ∧ lam ≤ M K ω}, ENNReal.ofReal (M K ω) ∂P
      ≤ ∫⁻ ω in {ω | ∀ j < K, M j ω < lam}, ENNReal.ofReal (M K ω) ∂P :=
    lintegral_mono_set fun ω hω => hω.1
  calc ENNReal.ofReal lam * P {ω | ∃ j ≤ K, lam ≤ M j ω}
      = ENNReal.ofReal lam * P {ω | ∃ j < K, lam ≤ M j ω}
        + ENNReal.ofReal lam * P {ω | (∀ j < K, M j ω < lam) ∧ lam ≤ M K ω} := by
        rw [hset, h4, mul_add]
    _ ≤ ENNReal.ofReal lam * P {ω | ∃ j < K, lam ≤ M j ω}
        + ∫⁻ ω in {ω | ∀ j < K, M j ω < lam}, ENNReal.ofReal (M K ω) ∂P := by
        gcongr; exact (hMarkov K).trans h5
    _ ≤ c := by rw [add_comm]; exact key K le_rfl

/-- Ville's inequality for a nonnegative supermartingale over `j ≤ K`. -/
theorem ville_supermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (𝓕 : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ) (hZ : Supermartingale Z 𝓕 P)
    (hnn : ∀ j ω, 0 ≤ Z j ω) (K : ℕ) (y : ℝ) (hy : 0 < y) :
    P.real {ω | ∃ j ≤ K, y ≤ Z j ω} ≤ (∫ ω, Z 0 ω ∂P) / y := by
  have hlin : ∀ n, ∀ A : Set Ω, ∫⁻ ω in A, ENNReal.ofReal (Z n ω) ∂P =
      ENNReal.ofReal (∫ ω in A, Z n ω ∂P) := fun n A =>
    (ofReal_integral_eq_lintegral_ofReal (hZ.integrable n).integrableOn
      (ae_of_all _ (hnn n))).symm
  have h := scalar_maximal_lintegral (P := P) (𝓕 := 𝓕) (M := Z) K
    (fun n => (hZ.stronglyMeasurable n).measurable)
    (c := ENNReal.ofReal (∫ ω, Z 0 ω ∂P)) (by
      rw [← ofReal_integral_eq_lintegral_ofReal (hZ.integrable 0) (ae_of_all _ (hnn 0))])
    (lam := y) (fun n _ A hA _ => by
      rw [hlin, hlin]
      exact ENNReal.ofReal_le_ofReal (hZ.setIntegral_le (Nat.le_succ n) hA))
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hy.le,
    ENNReal.toReal_ofReal (integral_nonneg (hnn 0))] at h2
  rw [le_div_iff₀ hy, mul_comm]
  exact h2

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The standard Gaussian law on `ℝ^ι` is a probability measure. -/
private theorem scalar_stdGauss_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- Every step variance is nonnegative for `γ > 0`. -/
private theorem scalar_stepVarN_nonneg (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (j : ℕ) :
    0 ≤ g.stepVarN γ j := by
  unfold GridNodes.stepVarN
  split_ifs with h
  · unfold GridNodes.stepVar remVar
    have h1 : g.time (Fin.castSucc ⟨j, h⟩) ≤ g.time (Fin.succ ⟨j, h⟩) :=
      g.strictMono.monotone Fin.castSucc_lt_succ.le
    have h2 := Real.exp_le_exp.2 (neg_le_neg h1)
    nlinarith
  · exact le_rfl

omit [Fintype ι] in
/-- The draw of a step before node `k` is measurable for the past at `k`. -/
private theorem scalar_measurable_drawAt {j k : ℕ} (hjk : j < k) :
    Measurable[gridPast k] fun ω : GridSpace ι n Ωs => drawAt ω j := by
  by_cases h : j < n
  · have he : (fun ω : GridSpace ι n Ωs => drawAt ω j) = fun ω => ω.2.1 ⟨j, h⟩ := by
      funext ω; simp [drawAt, h]
    rw [he, measurable_iff_comap_le]
    exact le_sup_of_le_right (le_iSup₂_of_le (⟨j, h⟩ : Fin n) hjk le_rfl)
  · have he : (fun ω : GridSpace ι n Ωs => drawAt ω j) = fun _ => 0 := by
      funext ω; simp [drawAt, h]
    rw [he]; exact measurable_const

/-- The exponential of a linear form under the standard Gaussian law: integrability and value. -/
private theorem scalar_gauss_exp (c : ι → ℝ) :
    Integrable (fun w : ι → ℝ => Real.exp (∑ y, c y * w y)) (stdGauss ι) ∧
      ∫ w, Real.exp (∑ y, c y * w y) ∂stdGauss ι = Real.exp ((∑ y, c y ^ 2) / 2) := by
  have hfun : (fun w : ι → ℝ => Real.exp (∑ y, c y * w y)) =
      fun w => ∏ y, Real.exp (c y * w y) := by
    funext w; exact Real.exp_sum _ _
  rw [hfun]
  unfold stdGauss
  refine ⟨Integrable.fintype_prod (f := fun y x => Real.exp (c y * x))
    fun y => integrable_exp_mul_gaussianReal (c y), ?_⟩
  rw [integral_fintype_prod_eq_prod (fun y (x : ℝ) => Real.exp (c y * x)), Finset.sum_div,
    Real.exp_sum]
  refine Finset.prod_congr rfl fun y _ => ?_
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (c y)
  simpa [mgf] using h

/-- One frozen step: for an even `{0,1}`-valued factor, the exponential moment of the frozen linear
form is at most that of the Gaussian linear form. -/
private theorem scalar_frozen_step (c : ι → ℝ) (χ : (ι → ℝ) → ℝ) (hχm : Measurable χ)
    (hχ01 : ∀ w, χ w = 0 ∨ χ w = 1) (hχeven : ∀ w, χ (-w) = χ w) :
    ∫ w, Real.exp (χ w * ∑ y, c y * w y) ∂stdGauss ι ≤ Real.exp ((∑ y, c y ^ 2) / 2) := by
  obtain ⟨hint, hval⟩ := scalar_gauss_exp c
  set S : Set (ι → ℝ) := {w | χ w = 1} with hSdef
  have hS : MeasurableSet S := hχm (measurableSet_singleton 1)
  have hlin : Measurable fun w : ι → ℝ => ∑ y, c y * w y :=
    Finset.measurable_sum _ fun y _ => (measurable_pi_apply y).const_mul _
  have heq : (fun w => Real.exp (χ w * ∑ y, c y * w y)) =
      fun w => Real.exp (0 + S.indicator (fun w => ∑ y, c y * w y) w) := by
    funext w
    rcases hχ01 w with h | h <;> simp [hSdef, h]
  have h := gauss_symm_freeze_le (ι := ι) Real.exp convexOn_exp Real.continuous_exp 0
    (fun w => ∑ y, c y * w y) hlin (fun w => by simp [Finset.sum_neg_distrib]) S hS
    (fun w => by simp [hSdef, hχeven]) (by simpa using hint)
  rw [← hval, heq]
  simpa using h

/-- The product of `e^{c|g_j(y)|}` over all steps and sites is integrable under the grid law. -/
private theorem scalar_integrable_bound (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (c : ℝ) :
    Integrable (fun ω : GridSpace ι n Ωs => ∏ j : Fin n, ∏ y : ι, Real.exp (c * |ω.2.1 j y|))
      (gridMeasure P) := by
  have : IsProbabilityMeasure (stdGauss ι) := scalar_stdGauss_prob
  have h1 : Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs (X := fun x => x) (integrable_exp_mul_gaussianReal c)
      (integrable_exp_mul_gaussianReal (-c))
  have h2 : Integrable (fun w : ι → ℝ => ∏ y, Real.exp (c * |w y|)) (stdGauss ι) :=
    Integrable.fintype_prod (f := fun _ x => Real.exp (c * |x|)) fun _ => h1
  have h3 : Integrable (fun x : Fin n → ι → ℝ => ∏ j, ∏ y, Real.exp (c * |x j y|))
      (Measure.pi fun _ : Fin n => stdGauss ι) :=
    Integrable.fintype_prod (f := fun _ (w : ι → ℝ) => ∏ y, Real.exp (c * |w y|)) fun _ => h2
  exact (h3.comp_fst (stdGauss ι)).comp_snd (Measure.pi P)

/-- Scalar maximal inequality for a predictable, symmetrically frozen Gaussian sum with a
deterministic bracket cap `σ²`. -/
theorem grid_scalar_maximal (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (a : ℕ → GridSpace ι n Ωs → ι → ℝ)
    (ha : ∀ j, Measurable[gridPast j] (a j)) (χ : ℕ → GridSpace ι n Ωs → (ι → ℝ) → ℝ)
    (hχm : ∀ j, Measurable[MeasurableSpace.comap Prod.fst (gridPast j) ⊔
      MeasurableSpace.comap Prod.snd inferInstance] (Function.uncurry (χ j)))
    (hχ01 : ∀ j ω w, χ j ω w = 0 ∨ χ j ω w = 1) (hχeven : ∀ j ω w, χ j ω (-w) = χ j ω w)
    {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r)
    (hcap : ∀ ω, ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, a j ω y ^ 2 ≤ σ ^ 2) :
    gridMeasure P {ω | ∃ k ≤ n, r ≤ ∑ j ∈ Finset.range k,
        χ j ω (drawAt ω j) * Real.sqrt (g.stepVarN γ j) * ∑ y, a j ω y * drawAt ω j y} ≤
      ENNReal.ofReal (Real.exp (-r ^ 2 / (2 * σ ^ 2))) := by
  have : IsProbabilityMeasure (stdGauss ι) := scalar_stdGauss_prob
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hv0 : ∀ j, 0 ≤ g.stepVarN γ j := scalar_stepVarN_nonneg g hγ
  have hvn : ∀ j, ¬ j < n → g.stepVarN γ j = 0 := fun j hj => by
    simp [GridNodes.stepVarN, hj]
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = r / σ ^ 2 := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := hlam ▸ div_nonneg hr (sq_nonneg _)
  -- the increments, the sum `M`, its bracket `V` and the exponential process `Z`
  let inc : ℕ → GridSpace ι n Ωs → (ι → ℝ) → ℝ := fun j ω w =>
    χ j ω w * Real.sqrt (g.stepVarN γ j) * ∑ y, a j ω y * w y
  let M : ℕ → GridSpace ι n Ωs → ℝ := fun k ω => ∑ j ∈ Finset.range k, inc j ω (drawAt ω j)
  let V : ℕ → GridSpace ι n Ωs → ℝ := fun k ω =>
    ∑ j ∈ Finset.range k, g.stepVarN γ j * ∑ y, a j ω y ^ 2
  let Z : ℕ → GridSpace ι n Ωs → ℝ := fun k ω => Real.exp (lam * M k ω - lam ^ 2 / 2 * V k ω)
  -- measurability for the past
  have hpast : ∀ {j k : ℕ}, j ≤ k → ∀ y, Measurable[gridPast k] fun ω => a j ω y :=
    fun h y => (measurable_pi_apply y).comp ((ha _).mono (gridPast_mono h) le_rfl)
  have hVm : ∀ k m, m ≤ k + 1 → Measurable[gridPast k] (V m) := by
    intro k m hm
    refine Finset.measurable_sum _ fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.1 ((Finset.mem_range.1 hj).trans_le hm)
    exact (Finset.measurable_sum _ fun y _ => (hpast hjk y).pow_const 2).const_mul _
  have hMm : ∀ k, Measurable[gridPast k] (M k) := by
    intro k
    refine Finset.measurable_sum _ fun j hj => ?_
    have hjk : j < k := Finset.mem_range.1 hj
    have hpair : Measurable[gridPast k,
        MeasurableSpace.comap Prod.fst (gridPast j) ⊔
          MeasurableSpace.comap Prod.snd inferInstance]
        fun ω : GridSpace ι n Ωs => (ω, drawAt ω j) :=
      (measurable_id'' (gridPast_mono hjk.le)).prodMk (scalar_measurable_drawAt hjk)
    refine (((hχm j).comp hpair).mul_const _).mul
      (Finset.measurable_sum _ fun y _ => (hpast hjk.le y).mul ?_)
    exact (measurable_pi_apply y).comp (scalar_measurable_drawAt hjk)
  have hZm : ∀ k, Measurable[gridPast k] (Z k) := fun k =>
    (((hMm k).const_mul _).sub ((hVm k k (Nat.le_succ k)).const_mul _)).exp
  -- domination and integrability, from the cap
  have hinc : ∀ j ω w, |inc j ω w| ≤ σ * ∑ y, |w y| := by
    intro j ω w
    have hcoef : ∀ y, Real.sqrt (g.stepVarN γ j) * |a j ω y| ≤ σ := by
      intro y
      by_cases hj : j < n
      · refine (sq_le_sq₀ (by positivity) hσ.le).1 ?_
        rw [mul_pow, Real.sq_sqrt (hv0 j), sq_abs]
        calc g.stepVarN γ j * a j ω y ^ 2 ≤ g.stepVarN γ j * ∑ y, a j ω y ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun y => a j ω y ^ 2)
                (fun y _ => sq_nonneg _) (Finset.mem_univ y)) (hv0 j)
          _ ≤ ∑ i ∈ Finset.range n, g.stepVarN γ i * ∑ y, a i ω y ^ 2 :=
              Finset.single_le_sum (f := fun i => g.stepVarN γ i * ∑ y, a i ω y ^ 2)
                (fun i _ => mul_nonneg (hv0 i) (Finset.sum_nonneg fun y _ => sq_nonneg _))
                (Finset.mem_range.2 hj)
          _ ≤ σ ^ 2 := hcap ω
      · rw [hvn j hj, Real.sqrt_zero, zero_mul]; exact hσ.le
    have hχ1 : |χ j ω w| ≤ 1 := by rcases hχ01 j ω w with h | h <;> simp [h]
    calc |inc j ω w|
        = |χ j ω w| * (Real.sqrt (g.stepVarN γ j) * |∑ y, a j ω y * w y|) := by
          simp only [inc]
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
      _ ≤ 1 * (Real.sqrt (g.stepVarN γ j) * ∑ y, |a j ω y| * |w y|) := by
          refine mul_le_mul hχ1 (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
            (by positivity) zero_le_one
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
      _ ≤ σ * ∑ y, |w y| := by
          rw [one_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ => ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hcoef y) (abs_nonneg _)
  have hdom : ∀ k ω, Z k ω ≤ ∏ j : Fin n, ∏ y : ι, Real.exp (lam * σ * |ω.2.1 j y|) := by
    intro k ω
    simp only [← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    have hzero : ∀ j, ¬ j < n → |inc j ω (drawAt ω j)| = 0 := fun j hj => by
      simp [inc, hvn j hj]
    have hM : M k ω ≤ σ * ∑ j : Fin n, ∑ y, |ω.2.1 j y| := by
      calc M k ω ≤ ∑ j ∈ Finset.range k, |inc j ω (drawAt ω j)| :=
            Finset.sum_le_sum fun j _ => le_abs_self _
        _ ≤ ∑ j ∈ Finset.range (max k n), |inc j ω (drawAt ω j)| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left k n))
              fun j _ _ => abs_nonneg _
        _ = ∑ j ∈ Finset.range n, |inc j ω (drawAt ω j)| :=
            (Finset.sum_subset (Finset.range_mono (le_max_right k n)) fun j _ hj =>
              hzero j (by simpa using hj)).symm
        _ ≤ ∑ j ∈ Finset.range n, σ * ∑ y, |drawAt ω j y| :=
            Finset.sum_le_sum fun j _ => hinc j ω _
        _ = σ * ∑ j : Fin n, ∑ y, |ω.2.1 j y| := by
            rw [← Finset.mul_sum,
              ← Fin.sum_univ_eq_sum_range (fun j => ∑ y, |drawAt ω j y|)]
            simp [drawAt]
    have hV0 : 0 ≤ V k ω := Finset.sum_nonneg fun j _ =>
      mul_nonneg (hv0 j) (Finset.sum_nonneg fun y _ => sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hM hlam0
    have h2 : 0 ≤ lam ^ 2 / 2 * V k ω := mul_nonneg (by positivity) hV0
    simp only [← Finset.mul_sum]
    rw [mul_assoc]
    linarith
  have hZint : ∀ k, Integrable (Z k) (gridMeasure P) := by
    intro k
    refine (scalar_integrable_bound P (lam * σ)).mono'
      ((hZm k).mono (gridPast_le k) le_rfl).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hdom k ω
  -- the supermartingale step
  have hstep : ∀ k, (gridMeasure P)[Z (k + 1) | gridPast k] ≤ᵐ[gridMeasure P] Z k := by
    intro k
    by_cases hk : k < n
    swap
    · have heq : Z (k + 1) = Z k := by
        funext ω
        simp [Z, M, V, inc, Finset.sum_range_succ, hvn k hk]
      rw [heq, condExp_of_stronglyMeasurable (gridPast_le k) (hZm k).stronglyMeasurable
        (hZint k)]
    let f : GridSpace ι n Ωs → (ι → ℝ) → ℝ := fun ω w =>
      Real.exp (lam * (M k ω + inc k ω w) - lam ^ 2 / 2 * V (k + 1) ω)
    have hfZ : (fun ω : GridSpace ι n Ωs => f ω (ω.2.1 ⟨k, hk⟩)) = Z (k + 1) := by
      funext ω
      have hd : drawAt ω k = ω.2.1 ⟨k, hk⟩ := by simp [drawAt, hk]
      simp only [f, Z, M, Finset.sum_range_succ, hd]
    have hfm : Measurable[MeasurableSpace.comap Prod.fst (gridPast k) ⊔
        MeasurableSpace.comap Prod.snd inferInstance] (Function.uncurry f) := by
      let : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
      have hM1 : Measurable fun p : GridSpace ι n Ωs × (ι → ℝ) => M k p.1 :=
        (hMm k).comp measurable_fst
      have hV1 : Measurable fun p : GridSpace ι n Ωs × (ι → ℝ) => V (k + 1) p.1 :=
        (hVm k (k + 1) le_rfl).comp measurable_fst
      have hsum : Measurable fun p : GridSpace ι n Ωs × (ι → ℝ) => ∑ y, a k p.1 y * p.2 y :=
        Finset.measurable_sum _ fun y _ =>
          ((hpast le_rfl y).comp measurable_fst).mul
            ((measurable_pi_apply y).comp measurable_snd)
      have hinc1 : Measurable fun p : GridSpace ι n Ωs × (ι → ℝ) => inc k p.1 p.2 :=
        ((hχm k).mul_const _).mul hsum
      exact (((hM1.add hinc1).const_mul _).sub (hV1.const_mul _)).exp
    have hfr := @grid_freeze ι _ n Ωs _ P _ ⟨k, hk⟩ (GridSpace ι n Ωs) (gridPast k)
      (fun ω => ω) measurable_id f hfm (by rw [hfZ]; exact hZint (k + 1))
    have hG : ∀ ω, ∫ w, f ω w ∂stdGauss ι ≤ Z k ω := by
      intro ω
      obtain ⟨c, hc⟩ : ∃ c : ι → ℝ,
          c = fun y => lam * Real.sqrt (g.stepVarN γ k) * a k ω y := ⟨_, rfl⟩
      have hχw : Measurable (χ k ω) :=
        (hχm k).comp (@measurable_prodMk_left _ _ (gridPast k) _ ω)
      have hfact : ∀ w, f ω w = Real.exp (lam * M k ω - lam ^ 2 / 2 * V (k + 1) ω) *
          Real.exp (χ k ω w * ∑ y, c y * w y) := by
        intro w
        have hlin : ∑ y, c y * w y =
            lam * Real.sqrt (g.stepVarN γ k) * ∑ y, a k ω y * w y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by simp only [hc]; ring
        rw [← Real.exp_add, hlin]
        simp only [f, inc]
        congr 1
        ring
      have hsum : (∑ y, c y ^ 2) / 2 =
          lam ^ 2 / 2 * (g.stepVarN γ k * ∑ y, a k ω y ^ 2) := by
        have h : ∑ y, c y ^ 2 = lam ^ 2 * (g.stepVarN γ k * ∑ y, a k ω y ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [hc]
          rw [mul_pow, mul_pow, Real.sq_sqrt (hv0 k)]
          ring
        rw [h]; ring
      rw [integral_congr_ae (ae_of_all _ hfact), integral_const_mul]
      calc Real.exp (lam * M k ω - lam ^ 2 / 2 * V (k + 1) ω) *
            ∫ w, Real.exp (χ k ω w * ∑ y, c y * w y) ∂stdGauss ι
          ≤ Real.exp (lam * M k ω - lam ^ 2 / 2 * V (k + 1) ω) *
              Real.exp ((∑ y, c y ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left
              (scalar_frozen_step c (χ k ω) hχw (hχ01 k ω) (hχeven k ω)) (Real.exp_pos _).le
        _ = Z k ω := by
            rw [← Real.exp_add, hsum]
            simp only [Z, V, Finset.sum_range_succ]
            congr 1
            ring
    rw [← hfZ]
    filter_upwards [hfr] with ω hω
    exact hω.trans_le (hG ω)
  have hZsup : Supermartingale Z gridFiltration (gridMeasure P) :=
    supermartingale_nat (fun k => (hZm k).stronglyMeasurable) hZint hstep
  -- Ville at the level `e^{r²/(2σ²)}`
  have hville := ville_supermartingale gridFiltration Z hZsup (fun _ _ => (Real.exp_pos _).le) n
    (Real.exp (r ^ 2 / (2 * σ ^ 2))) (Real.exp_pos _)
  have hZ0 : ∫ ω, Z 0 ω ∂gridMeasure P = 1 := by
    simp [Z, M, V]
  have hsub : {ω : GridSpace ι n Ωs | ∃ k ≤ n, r ≤ ∑ j ∈ Finset.range k,
        χ j ω (drawAt ω j) * Real.sqrt (g.stepVarN γ j) * ∑ y, a j ω y * drawAt ω j y} ⊆
      {ω | ∃ j ≤ n, Real.exp (r ^ 2 / (2 * σ ^ 2)) ≤ Z j ω} := by
    rintro ω ⟨k, hk, hr'⟩
    refine ⟨k, hk, Real.exp_le_exp.2 ?_⟩
    have hVk : V k ω ≤ σ ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun j _ _ =>
        mul_nonneg (hv0 j) (Finset.sum_nonneg fun y _ => sq_nonneg _)).trans (hcap ω)
    have hMk : r ≤ M k ω := hr'
    have h1 := mul_le_mul_of_nonneg_left hMk hlam0
    have h2 := mul_le_mul_of_nonneg_left hVk (show (0 : ℝ) ≤ lam ^ 2 / 2 by positivity)
    have h3 : lam * r - lam ^ 2 / 2 * σ ^ 2 = r ^ 2 / (2 * σ ^ 2) := by
      rw [hlam]; field_simp; ring
    linarith
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (hville.trans_eq ?_)
  rw [hZ0, neg_div, Real.exp_neg, one_div]

end Anderson2D.Grid
