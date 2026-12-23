module

public import Anderson2D.Source.Defs
public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Return.Lists
public import Anderson2D.Source.Step
public import Anderson2D.Source.Scalar
public import Anderson2D.Flow.BaseGapMaximal
public import Mathlib.Probability.Moments.SubGaussian

/-!
# The estimate of one stage

(16.9) [pa:stage] and the tests of a later stage, §16.4 of Proposition 12 [pa:prop].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists
open Anderson2D.Fourier (freeKernel)

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-! ### Freezing one draw -/

section Put

variable {ι : Type*} {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The history `ω` up to node `κ` with the draw of step `κ` set to `w`: later seeds are set to
`s₀`, later draws to `0`. -/
def stageEst_put (s₀ : ∀ k, Ωs k) (κ : ℕ) (ω : GridSpace ι n Ωs) (w : ι → ℝ) :
    GridSpace ι n Ωs :=
  (fun k => if (k : ℕ) ≤ κ then ω.1 k else s₀ k,
    fun j => if (j : ℕ) < κ then ω.2.1 j else if (j : ℕ) = κ then w else 0, 0)

/-- The draw of the frozen history. -/
private theorem se_put_draw (s₀ : ∀ k, Ωs k) {κ : ℕ} (hκ : κ < n) (ω : GridSpace ι n Ωs)
    (w : ι → ℝ) : drawAt (stageEst_put s₀ κ ω w) κ = w := by
  simp [drawAt, stageEst_put, hκ]

/-- Freezing twice. -/
private theorem se_put_put (s₀ : ∀ k, Ωs k) (κ : ℕ) (ω : GridSpace ι n Ωs) (w w' : ι → ℝ) :
    stageEst_put s₀ κ (stageEst_put s₀ κ ω w) w' = stageEst_put s₀ κ ω w' := by
  unfold stageEst_put
  refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun j => ?_) rfl)
  · by_cases h : (k : ℕ) ≤ κ <;> simp [h]
  · by_cases h : (j : ℕ) < κ
    · simp [h]
    · simp [h]

variable [∀ k, MeasurableSpace (Ωs k)]

/-- The frozen history is a measurable function of the history and the draw. -/
private theorem se_put_meas (s₀ : ∀ k, Ωs k) (κ : ℕ) :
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
private theorem se_put_past (s₀ : ∀ k, Ωs k) (κ : ℕ) (w : ι → ℝ) :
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
private theorem se_agree (s₀ : ∀ k, Ωs k) {κ : ℕ} {β : Type*} [MeasurableSpace β]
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
private theorem se_draw_meas (κ : ℕ) :
    Measurable[gridPast (κ + 1)] fun ω : GridSpace ι n Ωs => drawAt ω κ := by
  by_cases h : κ < n
  · simp only [drawAt, h, dite_true]
    exact Measurable.of_comap_le (le_sup_of_le_right
      (le_iSup₂_of_le (⟨κ, h⟩ : Fin n) (Nat.lt_succ_self κ) le_rfl))
  · simp only [drawAt, h, dite_false]
    exact measurable_const

variable [Fintype ι]

private theorem se_gauss_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

variable (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]

private theorem se_grid_prob : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by
  have := se_gauss_prob (ι := ι)
  unfold gridMeasure
  infer_instance

/-- The conditional expectation of a function that does not read the seed after step `κ` is the
integral over the frozen draw. -/
private theorem se_freeze (s₀ : ∀ k, Ωs k) {κ : ℕ} (hκ : κ < n) {φ : GridSpace ι n Ωs → ℝ}
    (hφ : Measurable φ) (hinv : ∀ ω, φ (stageEst_put s₀ κ ω (drawAt ω κ)) = φ ω)
    (hint : Integrable φ (gridMeasure P)) :
    (gridMeasure P)[φ | gridPast κ] =ᵐ[gridMeasure P]
      fun ω => ∫ w, φ (stageEst_put s₀ κ ω w) ∂stdGauss ι := by
  have e : ∀ ω : GridSpace ι n Ωs, ω.2.1 ⟨κ, hκ⟩ = drawAt ω κ := fun ω => by simp [drawAt, hκ]
  have h := grid_freeze (ι := ι) P ⟨κ, hκ⟩ (fun ω => stageEst_put s₀ κ ω 0)
    (se_put_past s₀ κ 0) (fun ω w => φ (stageEst_put s₀ κ ω w))
    (hφ.comp (se_put_meas s₀ κ)) (by
      simp only [se_put_put, e, hinv]
      exact hint)
  simp only [se_put_put, e, hinv] at h
  exact h

/-- The integral over the frozen draw is measurable for the past. -/
private theorem se_freeze_meas (s₀ : ∀ k, Ωs k) (κ : ℕ) {φ : GridSpace ι n Ωs → ℝ}
    (hφ : Measurable φ) :
    Measurable[gridPast κ] fun ω => ∫ w, φ (stageEst_put s₀ κ ω w) ∂stdGauss ι := by
  have := se_gauss_prob (ι := ι)
  have h1 : StronglyMeasurable fun ω : GridSpace ι n Ωs =>
      ∫ w, φ (stageEst_put s₀ κ ω w) ∂stdGauss ι :=
    ((hφ.comp (se_put_meas s₀ κ)).stronglyMeasurable).integral_prod_right' (ν := stdGauss ι)
  have h2 := h1.measurable.comp (se_put_past (ι := ι) s₀ κ 0)
  simp only [Function.comp_def, se_put_put] at h2
  exact h2

private theorem se_freezeSet_meas (x : ℝ) : MeasurableSet (gaussFreezeSet (ι := ι) x) := by
  have e : gaussFreezeSet (ι := ι) x = ⋂ y, {w | |w y| ≤ x} := by
    ext w
    simp [gaussFreezeSet]
  rw [e]
  exact MeasurableSet.iInter fun y => measurableSet_le (by fun_prop) measurable_const

/-- On a past event, the draw of step `κ` leaves a set with the factor `P(E)`. -/
private theorem se_draw_tail {κ : ℕ} (hκ : κ < n) {T : Set (ι → ℝ)} (hT : MeasurableSet T)
    {E : Set (GridSpace ι n Ωs)} (hE : MeasurableSet[gridPast κ] E) :
    (gridMeasure P).real (E ∩ {ω | drawAt ω κ ∈ T}) =
      (stdGauss ι).real T * (gridMeasure P).real E := by
  have := se_gauss_prob (ι := ι)
  have := se_grid_prob (ι := ι) P
  have e : ∀ ω : GridSpace ι n Ωs, ω.2.1 ⟨κ, hκ⟩ = drawAt ω κ := fun ω => by simp [drawAt, hκ]
  have hd : Measurable fun ω : GridSpace ι n Ωs => drawAt ω κ :=
    (se_draw_meas κ).mono (gridPast_le _) le_rfl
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

/-! ### The stopped recursion -/

section Stopped

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The histories of a stage that are not stopped before node `i`: at each earlier node the past
condition `D` and the condition `G` on the next node hold. -/
def stageEst_alive {Ω : Type*} (Hist : Set Ω) (r : ℕ) (D G : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => Hist
  | i + 1 => {ω | i < r ∧ ω ∈ stageEst_alive Hist r D G i ∩ D i ∧ ω ∈ G i}

private theorem se_alive_meas {k₀ r : ℕ} {Hist : Set (GridSpace ι n Ωs)}
    {D G : ℕ → Set (GridSpace ι n Ωs)} (hH : MeasurableSet[gridPast k₀] Hist)
    (hD : ∀ i < r, MeasurableSet[gridPast (k₀ + i)] (D i))
    (hG : ∀ i < r, MeasurableSet[gridPast (k₀ + (i + 1))] (G i)) :
    ∀ i, MeasurableSet[gridPast (k₀ + i)] (stageEst_alive Hist r D G i)
  | 0 => hH
  | i + 1 => by
    by_cases h : i < r
    · have e : stageEst_alive Hist r D G (i + 1) = (stageEst_alive Hist r D G i ∩ D i) ∩ G i := by
        ext ω
        simp only [stageEst_alive, h, true_and]
        rfl
      rw [e]
      have hm : gridPast (ι := ι) (n := n) (Ωs := Ωs) (k₀ + i) ≤ gridPast (k₀ + (i + 1)) :=
        gridPast_mono (by omega)
      have h1 := @MeasurableSet.inter _ (gridPast (k₀ + i)) _ _
        (se_alive_meas hH hD hG i) (hD i h)
      exact @MeasurableSet.inter _ (gridPast (k₀ + (i + 1))) _ _ (hm _ h1) (hG i h)
    · have e : stageEst_alive Hist r D G (i + 1) = ∅ := by
        ext ω
        simp only [stageEst_alive, h, false_and]
        rfl
      rw [e]
      exact @MeasurableSet.empty _ (gridPast (k₀ + (i + 1)))

variable (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]

/-- One step of a stopped quantity on a past event `B`. -/
private theorem se_condstep (s₀ : ∀ k, Ωs k) {κ : ℕ} (hκ : κ < n) {φ : GridSpace ι n Ωs → ℝ}
    (hφ : Measurable φ) {M : ℝ} (h0 : ∀ ω, 0 ≤ φ ω) (hM : ∀ ω, φ ω ≤ M)
    (hinv : ∀ ω, φ (stageEst_put s₀ κ ω (drawAt ω κ)) = φ ω)
    {B : Set (GridSpace ι n Ωs)} (hB : MeasurableSet[gridPast κ] B) {R : GridSpace ι n Ωs → ℝ}
    (hR : ∀ ω ∈ B, ∫ w, φ (stageEst_put s₀ κ ω w) ∂stdGauss ι ≤ R ω) :
    (gridMeasure P)[B.indicator φ | gridPast κ] ≤ᵐ[gridMeasure P] B.indicator R := by
  have := se_grid_prob (ι := ι) P
  have hint : Integrable φ (gridMeasure P) :=
    Integrable.of_bound hφ.aestronglyMeasurable M (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (h0 ω)]
      exact hM ω)
  filter_upwards [condExp_indicator hint hB, se_freeze P s₀ hκ hφ hinv hint] with ω h1 h2
  rw [h1]
  by_cases h : ω ∈ B
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, h2]
    exact hR ω h
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]

/-- Markov's inequality on an event. -/
private theorem se_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E : Set Ω} (hE : MeasurableSet E) {X : Ω → ℝ} (h0 : ∀ ω, 0 ≤ X ω) (hi : Integrable X μ)
    {a : ℝ} (ha : 0 < a) : μ.real (E ∩ {ω | a ≤ X ω}) ≤ (∫ ω in E, X ω ∂μ) / a := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ.restrict E) (f := X)
    (ae_of_all _ h0) hi.integrableOn a
  rw [measureReal_restrict_apply' hE, Set.inter_comm] at h
  rw [le_div_iff₀ ha, mul_comm]
  exact h

/-- The two stopped recursions of a stage with the failure of the draws: `X` decays at the rate `ρ`,
`Z` grows at the rate `1`, both up to small terms, as long as the states satisfy `St` and the draws
stay in `frz`. On every past event the probability that all states satisfy `St` and that `X` or `Z`
is large at the end is bounded by Markov's inequality, (16.9) [pa:stage]. -/
private theorem se_stopped (s₀ : ∀ k, Ωs k) {k₀ r : ℕ} (hn : k₀ + r ≤ n)
    {Hist : Set (GridSpace ι n Ωs)} (hH : MeasurableSet[gridPast k₀] Hist)
    {X Z : ℕ → GridSpace ι n Ωs → ℝ} {frz : ℕ → Set (ι → ℝ)} (hfrz : ∀ i, MeasurableSet (frz i))
    {M δ τ : ℕ → ℝ} {St : ℕ → Set (GridSpace ι n Ωs)} {ρ e₁ e₂ f z₀ : ℝ} (hρ : 0 ≤ ρ)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hf : 0 ≤ f) (hz₀ : 0 ≤ z₀)
    (hδ : ∀ i, 0 ≤ δ i ∧ ρ * δ i ≤ 1)
    (hXm : ∀ i ≤ r, Measurable[gridPast (k₀ + i)] (X i))
    (hZm : ∀ i ≤ r, Measurable[gridPast (k₀ + i)] (Z i))
    (hX0 : ∀ ω ∈ Hist, 0 ≤ X 0 ω ∧ X 0 ω ≤ f) (hZ0 : ∀ ω ∈ Hist, 0 ≤ Z 0 ω ∧ Z 0 ω ≤ z₀)
    (hXi : ∀ i < r, ∀ ω, X (i + 1) (stageEst_put s₀ (k₀ + i) ω (drawAt ω (k₀ + i))) = X (i + 1) ω)
    (hZi : ∀ i < r, ∀ ω, Z (i + 1) (stageEst_put s₀ (k₀ + i) ω (drawAt ω (k₀ + i))) = Z (i + 1) ω)
    (hbd : ∀ i < r, ∀ ω ∈ Hist, ω ∈ St i → ∀ w ∈ frz i,
      (0 ≤ X (i + 1) (stageEst_put s₀ (k₀ + i) ω w) ∧
        X (i + 1) (stageEst_put s₀ (k₀ + i) ω w) ≤ M i) ∧
      (0 ≤ Z (i + 1) (stageEst_put s₀ (k₀ + i) ω w) ∧
        Z (i + 1) (stageEst_put s₀ (k₀ + i) ω w) ≤ M i))
    (hsX : ∀ i < r, ∀ ω ∈ Hist, ω ∈ St i →
      ∫ w, (frz i).indicator (fun w => X (i + 1) (stageEst_put s₀ (k₀ + i) ω w)) w ∂stdGauss ι ≤
        (1 - ρ * δ i) * X i ω + δ i * e₁)
    (hsZ : ∀ i < r, ∀ ω ∈ Hist, ω ∈ St i →
      ∫ w, (frz i).indicator (fun w => Z (i + 1) (stageEst_put s₀ (k₀ + i) ω w)) w ∂stdGauss ι ≤
        (1 + δ i) * Z i ω + δ i * e₂)
    (hτ : ∀ i < r, (stdGauss ι).real (frz i)ᶜ ≤ τ i)
    {E : Set (GridSpace ι n Ωs)} (hE : MeasurableSet[gridPast k₀] E) {a u : ℝ} (ha : 0 < a)
    (hu : 0 < u) :
    (gridMeasure P).real (E ∩ {ω | ω ∈ Hist ∧ (∀ i < r, ω ∈ St i) ∧ (a < X r ω ∨ u < Z r ω)}) ≤
      ((Real.exp (-(ρ * ∑ i ∈ Finset.range r, δ i)) * f + e₁ * ∑ i ∈ Finset.range r, δ i) / a +
        Real.exp (∑ i ∈ Finset.range r, δ i) * (z₀ + e₂ * ∑ i ∈ Finset.range r, δ i) / u +
        ∑ i ∈ Finset.range r, τ i) * (gridMeasure P).real E := by
  have hprob := se_grid_prob (ι := ι) P
  have hgp := se_gauss_prob (ι := ι)
  set μ := gridMeasure (ι := ι) P with hμ
  -- the good set of the next node
  set G : ℕ → Set (GridSpace ι n Ωs) := fun i => {ω | drawAt ω (k₀ + i) ∈ frz i ∧
    (0 ≤ X (i + 1) ω ∧ X (i + 1) ω ≤ M i) ∧ (0 ≤ Z (i + 1) ω ∧ Z (i + 1) ω ≤ M i)} with hG
  set D : ℕ → Set (GridSpace ι n Ωs) := fun i => {ω |
    ∫ w, (G i).indicator (X (i + 1)) (stageEst_put s₀ (k₀ + i) ω w) ∂stdGauss ι ≤
        (1 - ρ * δ i) * X i ω + δ i * e₁ ∧
      ∫ w, (G i).indicator (Z (i + 1)) (stageEst_put s₀ (k₀ + i) ω w) ∂stdGauss ι ≤
        (1 + δ i) * Z i ω + δ i * e₂} with hD
  have hGm : ∀ i < r, MeasurableSet[gridPast (k₀ + (i + 1))] (G i) := by
    intro i hi
    have h1 : Measurable[gridPast (k₀ + (i + 1))]
        fun ω : GridSpace ι n Ωs => drawAt ω (k₀ + i) := se_draw_meas (k₀ + i)
    have h2 := hXm (i + 1) hi
    have h3 := hZm (i + 1) hi
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + (i + 1))
    exact (h1 (hfrz i)).inter (((measurableSet_le measurable_const h2).inter
      (measurableSet_le h2 measurable_const)).inter ((measurableSet_le measurable_const h3).inter
      (measurableSet_le h3 measurable_const)))
  have hGm' : ∀ i < r, MeasurableSet (G i) := fun i hi => gridPast_le _ _ (hGm i hi)
  have hXm' : ∀ i ≤ r, Measurable (X i) := fun i hi => (hXm i hi).mono (gridPast_le _) le_rfl
  have hZm' : ∀ i ≤ r, Measurable (Z i) := fun i hi => (hZm i hi).mono (gridPast_le _) le_rfl
  have hφX : ∀ i < r, Measurable ((G i).indicator (X (i + 1))) := fun i hi =>
    (hXm' (i + 1) hi).indicator (hGm' i hi)
  have hφZ : ∀ i < r, Measurable ((G i).indicator (Z (i + 1))) := fun i hi =>
    (hZm' (i + 1) hi).indicator (hGm' i hi)
  have hDm : ∀ i < r, MeasurableSet[gridPast (k₀ + i)] (D i) := by
    intro i hi
    have h1 := se_freeze_meas s₀ (k₀ + i) (hφX i hi)
    have h2 := se_freeze_meas s₀ (k₀ + i) (hφZ i hi)
    have h3 := hXm i hi.le
    have h4 := hZm i hi.le
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + i)
    exact (measurableSet_le h1 ((h3.const_mul _).add_const _)).inter
      (measurableSet_le h2 ((h4.const_mul _).add_const _))
  set A := stageEst_alive Hist r D G with hA
  have hAm := se_alive_meas hH hDm hGm
  have hAsucc : ∀ i < r, A (i + 1) = (A i ∩ D i) ∩ G i := by
    intro i hi
    ext ω
    simp only [hA, stageEst_alive, hi, true_and]
    rfl
  have hAbig : ∀ i, r < i → A i = ∅ := by
    intro i hi
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    ext ω
    simp only [hA, stageEst_alive, show ¬i < r by omega, false_and]
    rfl
  have hAH : ∀ i, A i ⊆ Hist := by
    intro i
    induction i with
    | zero => exact subset_rfl
    | succ i ih => exact fun ω h => ih h.2.1.1
  have hAbd : ∀ i, ∃ C, ∀ ω ∈ A i, (0 ≤ X i ω ∧ X i ω ≤ C) ∧ (0 ≤ Z i ω ∧ Z i ω ≤ C) := by
    intro i
    cases i with
    | zero => exact ⟨max f z₀, fun ω h => ⟨⟨(hX0 ω h).1, (hX0 ω h).2.trans (le_max_left _ _)⟩,
        (hZ0 ω h).1, (hZ0 ω h).2.trans (le_max_right _ _)⟩⟩
    | succ i => exact ⟨M i, fun ω h => h.2.2.2⟩
  -- a stopped quantity
  have hgen : ∀ Y : ℕ → GridSpace ι n Ωs → ℝ, (∀ i ≤ r, Measurable[gridPast (k₀ + i)] (Y i)) →
      (∀ i, ∃ C, ∀ ω ∈ A i, 0 ≤ Y i ω ∧ Y i ω ≤ C) →
      (∀ i ω, 0 ≤ (A i).indicator (Y i) ω) ∧
      (∀ i, StronglyMeasurable[gridPast (k₀ + i)] ((A i).indicator (Y i))) ∧
      ∀ i, Integrable ((A i).indicator (Y i)) μ := by
    intro Y hYm hYb
    have h0 : ∀ i ω, 0 ≤ (A i).indicator (Y i) ω := fun i ω => by
      obtain ⟨C, hC⟩ := hYb i
      exact Set.indicator_nonneg (fun ω h => (hC ω h).1) ω
    have hm : ∀ i, StronglyMeasurable[gridPast (k₀ + i)] ((A i).indicator (Y i)) := by
      intro i
      by_cases hi : i ≤ r
      · exact Measurable.stronglyMeasurable
          (Measurable.indicator (hYm i hi) (hAm i))
      · rw [hAbig i (by omega), Set.indicator_empty]
        exact stronglyMeasurable_const
    refine ⟨h0, hm, fun i => ?_⟩
    obtain ⟨C, hC⟩ := hYb i
    refine Integrable.of_bound ((hm i).mono (gridPast_le _)).aestronglyMeasurable (max C 0)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (h0 i ω)]
    by_cases h : ω ∈ A i
    · rw [Set.indicator_of_mem h]
      exact (hC ω h).2.trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem h]
      exact le_max_right _ _
  obtain ⟨x0, xm, xi⟩ := hgen X hXm fun i => (hAbd i).imp fun C h ω hω => (h ω hω).1
  obtain ⟨z0, zm, zi⟩ := hgen Z hZm fun i => (hAbd i).imp fun C h ω hω => (h ω hω).2
  have hGinv : ∀ i < r, ∀ ω, stageEst_put s₀ (k₀ + i) ω (drawAt ω (k₀ + i)) ∈ G i ↔ ω ∈ G i := by
    intro i hi ω
    simp only [hG, Set.mem_ofPred_eq, hXi i hi, hZi i hi, se_put_draw s₀ (show k₀ + i < n by omega)]
  have hstep : ∀ (Y : ℕ → GridSpace ι n Ωs → ℝ) (R : ℕ → GridSpace ι n Ωs → ℝ) (i : ℕ), i < r →
      (∀ i ≤ r, Measurable[gridPast (k₀ + i)] (Y i)) →
      (∀ ω ∈ G i, 0 ≤ Y (i + 1) ω ∧ Y (i + 1) ω ≤ M i) →
      (∀ ω, Y (i + 1) (stageEst_put s₀ (k₀ + i) ω (drawAt ω (k₀ + i))) = Y (i + 1) ω) →
      (∀ ω ∈ D i, ∫ w, (G i).indicator (Y (i + 1)) (stageEst_put s₀ (k₀ + i) ω w) ∂stdGauss ι ≤
        R i ω) →
      μ[(A (i + 1)).indicator (Y (i + 1)) | gridPast (k₀ + i)] ≤ᵐ[μ]
        (A i ∩ D i).indicator (R i) := by
    intro Y R i hi hYm hYG hYi hYD
    rw [hAsucc i hi, ← Set.indicator_indicator]
    refine se_condstep P s₀ (show k₀ + i < n by omega) (M := max (M i) 0)
      (((hYm (i + 1) hi).mono (gridPast_le _) le_rfl).indicator (hGm' i hi))
      (fun ω => Set.indicator_nonneg (fun ω h => (hYG ω h).1) ω) (fun ω => ?_) (fun ω => ?_)
      (@MeasurableSet.inter _ (gridPast (k₀ + i)) _ _ (hAm i) (hDm i hi)) fun ω h => hYD ω h.2
    · by_cases h : ω ∈ G i
      · rw [Set.indicator_of_mem h]
        exact (hYG ω h).2.trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem h]
        exact le_max_right _ _
    · by_cases h : ω ∈ G i
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hGinv i hi ω).2 h), hYi]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hGinv i hi ω).1 h)]
  set ℱ : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace ι n Ωs)) :=
    { seq := fun i => gridPast (k₀ + i)
      mono' := fun i j h => gridPast_mono (by omega)
      le' := fun i => gridPast_le _ } with hℱ
  set S := ∑ i ∈ Finset.range r, δ i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => (hδ i).1
  have hEm : MeasurableSet E := gridPast_le _ _ hE
  have hstart : ∀ (Y : GridSpace ι n Ωs → ℝ) (y : ℝ), 0 ≤ y → (∀ ω ∈ Hist, 0 ≤ Y ω ∧ Y ω ≤ y) →
      Integrable (Hist.indicator Y) μ → ∫ ω in E, Hist.indicator Y ω ∂μ ≤ y * μ.real E := by
    intro Y y hy hY hYi
    have h1 : ∫ ω in E, Hist.indicator Y ω ∂μ ≤ ∫ _ω in E, y ∂μ := by
      refine integral_mono hYi.integrableOn (integrable_const _) fun ω => ?_
      by_cases h : ω ∈ Hist
      · rw [Set.indicator_of_mem h]
        exact (hY ω h).2
      · rw [Set.indicator_of_notMem h]
        exact hy
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
  have hX1 := super_decay μ ℱ r (fun i => (A i).indicator (X i)) δ ρ e₁ hρ he₁ hδ x0 xm xi
    (fun i hi => by
      refine (hstep X (fun i ω => (1 - ρ * δ i) * X i ω + δ i * e₁) i hi hXm
        (fun ω h => h.2.1) (hXi i hi) fun ω h => h.1).trans (ae_of_all _ fun ω => ?_)
      have h1 : 0 ≤ 1 - ρ * δ i := sub_nonneg.2 (hδ i).2
      have h2 : 0 ≤ δ i * e₁ := mul_nonneg (hδ i).1 he₁
      change _ ≤ (1 - ρ * δ i) * (A i).indicator (X i) ω + δ i * e₁
      by_cases h : ω ∈ A i ∩ D i
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h.1]
      · rw [Set.indicator_of_notMem h]
        exact add_nonneg (mul_nonneg h1 (x0 i ω)) h2) E hE
  have hZ1 := super_growth μ ℱ r (fun i => (A i).indicator (Z i)) (fun _ _ => 1) (fun _ _ => e₂) δ
    0 S (e₂ * S) le_rfl (fun i => (hδ i).1) z0 zm zi (fun _ => stronglyMeasurable_const)
    (fun _ => stronglyMeasurable_const) (fun _ _ => zero_le_one) (fun _ _ => he₂)
    (fun _ => by simp [hS]) (fun _ => by rw [hS, Finset.mul_sum]; simp [mul_comm])
    (fun i hi => by
      refine (hstep Z (fun i ω => (1 + δ i) * Z i ω + δ i * e₂) i hi hZm
        (fun ω h => h.2.2) (hZi i hi) fun ω h => h.2).trans (ae_of_all _ fun ω => ?_)
      have h2 : 0 ≤ δ i * e₂ := mul_nonneg (hδ i).1 he₂
      have h3 : (1 + δ i * 1 - 0 * δ i) = 1 + δ i := by ring
      simp only [h3]
      by_cases h : ω ∈ A i ∩ D i
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h.1]
      · rw [Set.indicator_of_notMem h]
        exact add_nonneg (mul_nonneg (by linarith [(hδ i).1]) (z0 i ω)) h2) E hE
  rw [zero_mul, add_zero] at hZ1
  have hX2 := hstart (X 0) f hf hX0 (xi 0)
  have hZ2 := hstart (Z 0) z₀ hz₀ hZ0 (zi 0)
  have hX3 := se_markov μ hEm (x0 r) (xi r) ha
  have hZ3 := se_markov μ hEm (z0 r) (zi r) hu
  have hA0 : A 0 = Hist := rfl
  simp only [hA0] at hX1 hZ1
  -- the failure event
  set T : ℕ → Set (GridSpace ι n Ωs) := fun i => E ∩ {ω | drawAt ω (k₀ + i) ∈ (frz i)ᶜ} with hT
  have hTi : ∀ i < r, μ.real (T i) ≤ τ i * μ.real E := by
    intro i hi
    have h := se_draw_tail P (show k₀ + i < n by omega) (hfrz i).compl
      (gridPast_mono (show k₀ ≤ k₀ + i by omega) _ hE)
    rw [hT, h]
    exact mul_le_mul_of_nonneg_right (hτ i hi) measureReal_nonneg
  have hsub : E ∩ {ω | ω ∈ Hist ∧ (∀ i < r, ω ∈ St i) ∧ (a < X r ω ∨ u < Z r ω)} ⊆
      ((E ∩ {ω | a ≤ (A r).indicator (X r) ω}) ∪ (E ∩ {ω | u ≤ (A r).indicator (Z r) ω})) ∪
        ⋃ i ∈ Finset.range r, T i := by
    rintro ω ⟨hωE, hωH, hωS, hω⟩
    by_cases hd : ∃ i < r, drawAt ω (k₀ + i) ∈ (frz i)ᶜ
    · obtain ⟨i, hi, hid⟩ := hd
      exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) ⟨hωE, hid⟩)
    · push Not at hd
      have hωA : ∀ i ≤ r, ω ∈ A i := by
        intro i
        induction i with
        | zero => exact fun _ => hωH
        | succ i ih =>
          intro hi
          have hi' : i < r := hi
          have hb := hbd i hi' ω hωH (hωS i hi')
          have hGw : ∀ w, stageEst_put s₀ (k₀ + i) ω w ∈ G i ↔ w ∈ frz i := by
            intro w
            simp only [hG, Set.mem_ofPred_eq, se_put_draw s₀ (show k₀ + i < n by omega)]
            exact ⟨fun h => h.1, fun h => ⟨h, hb w h⟩⟩
          have hind : ∀ Y : GridSpace ι n Ωs → ℝ,
              (fun w => (G i).indicator Y (stageEst_put s₀ (k₀ + i) ω w)) =
              (frz i).indicator fun w => Y (stageEst_put s₀ (k₀ + i) ω w) := by
            intro Y
            funext w
            by_cases h : w ∈ frz i
            · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hGw w).2 h)]
            · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hGw w).1 h)]
          rw [hAsucc i hi']
          refine ⟨⟨ih hi'.le, ?_, ?_⟩, ?_⟩
          · rw [hind]
            exact hsX i hi' ω hωH (hωS i hi')
          · rw [hind]
            exact hsZ i hi' ω hωH (hωS i hi')
          · have h := hd i hi'
            rw [Set.mem_compl_iff, not_not] at h
            exact (hGinv i hi' ω).1 ((hGw _).2 h)
      have hr := hωA r le_rfl
      refine Or.inl (hω.imp (fun h => ⟨hωE, ?_⟩) fun h => ⟨hωE, ?_⟩)
      · rw [Set.mem_ofPred_eq, Set.indicator_of_mem hr]
        exact h.le
      · rw [Set.mem_ofPred_eq, Set.indicator_of_mem hr]
        exact h.le
  have hU : μ.real (⋃ i ∈ Finset.range r, T i) ≤ ∑ i ∈ Finset.range r, τ i * μ.real E :=
    (measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun i hi => hTi i (Finset.mem_range.1 hi))
  rw [← Finset.sum_mul] at hU
  have hm := measureReal_mono (μ := μ) hsub
  have hu1 := measureReal_union_le (μ := μ) ((E ∩ {ω | a ≤ (A r).indicator (X r) ω}) ∪
    (E ∩ {ω | u ≤ (A r).indicator (Z r) ω})) (⋃ i ∈ Finset.range r, T i)
  have hu2 := measureReal_union_le (μ := μ) (E ∩ {ω | a ≤ (A r).indicator (X r) ω})
    (E ∩ {ω | u ≤ (A r).indicator (Z r) ω})
  have hX4 : ∫ ω in E, (A r).indicator (X r) ω ∂μ ≤
      (Real.exp (-(ρ * S)) * f + e₁ * S) * μ.real E := by
    have := mul_le_mul_of_nonneg_left hX2 (Real.exp_pos (-(ρ * S))).le
    linarith
  have hZ4 : ∫ ω in E, (A r).indicator (Z r) ω ∂μ ≤
      Real.exp S * (z₀ + e₂ * S) * μ.real E := by
    have := mul_le_mul_of_nonneg_left hZ2 (Real.exp_pos S).le
    linarith
  have hX5 := div_le_div_of_nonneg_right hX4 ha.le
  have hZ5 := div_le_div_of_nonneg_right hZ4 hu.le
  refine (hm.trans (hu1.trans (add_le_add (hu2.trans (add_le_add (hX3.trans hX5)
    (hZ3.trans hZ5))) hU))).trans (le_of_eq ?_)
  ring

end Stopped

/-! ### The Gram of a source at a state -/

section State

/-- The complex form of `U = RGS`: `UᴴU = Sᵀ(Im G)S`, from the Ward identity
`Gᴴ diag(βy) G = Im G`. -/
private theorem se_gram {d : RespData l} (hβ : ∀ x, 0 ≤ d.β * d.y x)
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

/-- `Σ_x‖U_x‖² = Tr 𝒜`. -/
private theorem se_trace {d : RespData l} (hβ : ∀ x, 0 ≤ d.β * d.y x)
    (hW : d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
      (d.G.map Complex.im).map Complex.ofReal) (S : Matrix (Site l) (Fin kk) ℝ) :
    ∑ x, ∑ j, ‖srcU d S x j‖ ^ 2 = (srcGram d S).trace := by
  have h := congrArg trace (se_gram hβ hW S)
  apply Complex.ofReal_injective
  have e : ((srcGram d S).map Complex.ofReal).trace = ((srcGram d S).trace : ℂ) := by
    simp [trace]
  rw [← e, ← h]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

/-- The resolvent of a complex symmetric base is symmetric. -/
private theorem se_G_symm {H0 : Matrix (Site l) (Site l) ℂ} (hH : H0ᵀ = H0) (E γ Y : ℝ)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (baseData H0 E γ Y p ν).Gᵀ = (baseData H0 E γ Y p ν).G := by
  have hP : (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)ᵀ =
      fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν := by
    simp only [fieldPencil, respHam', transpose_sub, transpose_add, hH, diagonal_transpose,
      transpose_smul, transpose_one]
  simp only [baseData, transpose_smul, transpose_nonsing_inv, hP]

/-- The Gram matrix is symmetric when `G` is. -/
private theorem se_gram_symm {d : RespData l} (hG : d.Gᵀ = d.G) (S : Matrix (Site l) (Fin kk) ℝ) :
    (srcGram d S).IsSymm := by
  have h : (d.G.map Complex.im)ᵀ = d.G.map Complex.im := by
    rw [← transpose_map, hG]
  rw [IsSymm, srcGram, transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]

omit [NeZero l] in
/-- A real symmetric matrix is complex symmetric. -/
private theorem se_realSym {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) : H0ᵀ = H0 := by
  ext a b
  have h := congrFun (congrFun hH.1 a) b
  rw [conjTranspose_apply] at h
  rw [transpose_apply, ← h, Complex.star_def, Complex.conj_eq_iff_im.2 (hH.2 b a)]

/-- The Ward identity at a positive root of (4.2) for a real symmetric base. -/
private theorem se_ward {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ Y : ℝ}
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
  have hsymm : d.Gᵀ = d.G := se_G_symm (se_realSym hH) E γ Y p ν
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

/-- The entries of `G` at a positive root with `y ≥ 1/4` are bounded in terms of `β`. -/
private theorem se_G_le {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 1 / 4 ≤ d.y x)
    (hν : ∀ x, d.ν x = d.G x x)
    (hW : d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
      (d.G.map Complex.im).map Complex.ofReal) (a b : Site l) :
    ‖d.G a b‖ ≤ 1 + 4 * (1 + 1 / d.β) / d.β := by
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
  have h2 : ∀ b, d.β * d.y b ^ 2 ≤ 1 := by
    intro b
    have hyb : 0 < d.y b := by linarith [hy b]
    have h3 : d.y b ≤ ‖d.G b b‖ := by
      rw [← hν]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have h4 := h1 b b
    have h5 : d.y b ^ 2 ≤ ‖d.G b b‖ ^ 2 := pow_le_pow_left₀ hyb.le h3 2
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hβ.le hyb.le)
    have h7 : d.y b * (d.β * d.y b ^ 2) ≤ d.y b * 1 := by linarith
    exact le_of_mul_le_mul_left h7 hyb
  have h3 : d.y b ≤ 1 + 1 / d.β := by
    by_contra h
    push Not at h
    have h4 : 0 < 1 / d.β := by positivity
    have h5 : 1 / d.β < d.y b ^ 2 := by nlinarith
    rw [div_lt_iff₀ hβ] at h5
    linarith [h2 b]
  have h4 : ‖d.G a b‖ ^ 2 ≤ 4 * (1 + 1 / d.β) / d.β := by
    rw [le_div_iff₀ hβ]
    have h5 := mul_le_mul_of_nonneg_left (hy a) (mul_nonneg hβ.le (sq_nonneg ‖d.G a b‖))
    linarith [h1 a b]
  have h5 : 0 ≤ 4 * (1 + 1 / d.β) / d.β := by positivity
  nlinarith [sq_nonneg (‖d.G a b‖ - 1), norm_nonneg (d.G a b)]

/-- `F ≥ 0`. -/
private theorem se_F_nonneg {d : RespData l} (hβ : 0 ≤ d.β) (S : Matrix (Site l) (Fin kk) ℝ) :
    0 ≤ srcF d S :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hβ (sq_nonneg _)))

/-- `ℋ ≥ 0`. -/
private theorem se_H_nonneg (d : RespData l) (q : Src l kk) : 0 ≤ srcH d q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A bound of the Gram entries. -/
private theorem se_gram_le {d : RespData l} {g s : ℝ} (hg : ∀ a b, ‖d.G a b‖ ≤ g)
    {S : Matrix (Site l) (Fin kk) ℝ} (hS : ∀ x j, |S x j| ≤ s) (i j : Fin kk) :
    |srcGram d S i j| ≤ ∑ _a : Site l, (∑ _b : Site l, s * g) * s := by
  have hs : 0 ≤ s := (abs_nonneg _).trans (hS 0 i)
  have hg0 : 0 ≤ g := (norm_nonneg _).trans (hg 0 0)
  simp only [srcGram, Matrix.mul_apply, transpose_apply, map_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  refine mul_le_mul ?_ (hS a j) (abs_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg hs hg0)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hS b i) ((Complex.abs_im_le_norm _).trans (hg b a)) (abs_nonneg _) hs

/-- `F` and `ℋ` are bounded at the states with `y ≥ 1/4` and a given `β`, for sources of bounded
entries. -/
private theorem se_bdd (β s : ℝ) (hβ : 0 < β) (l : ℕ) [NeZero l] (kk : ℕ) (hk : 1 ≤ kk) :
    ∃ M : ℝ, ∀ (d : RespData l) (q : Src l kk), d.β = β → (∀ x, 1 / 4 ≤ d.y x) →
    (∀ x, d.ν x = d.G x x) →
    (d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
      (d.G.map Complex.im).map Complex.ofReal) → (∀ x j, |q.1 x j| ≤ s) →
    (∀ i j, |q.2 i j| ≤ 1) → srcF d q.1 ≤ M ∧ srcH d q ≤ M := by
  obtain ⟨g, hg⟩ : ∃ g, g = 1 + 4 * (1 + 1 / β) / β := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ∑ _a : Site l, (∑ _b : Site l, s * g) * s := ⟨_, rfl⟩
  refine ⟨max ((kk * t) ^ 2 / (kk * (β / 16))) (∑ _i : Fin kk, ∑ _j : Fin kk, (t + 1) ^ 2), ?_⟩
  intro d q hd hy hν hW hS hP
  have hβ' : 0 < d.β := hd ▸ hβ
  have hGe : ∀ a b, ‖d.G a b‖ ≤ g := fun a b => by
    have := se_G_le hβ' hy hν hW a b
    rwa [hd, ← hg] at this
  have hgr := se_gram_le (S := q.1) hGe hS
  simp only [← ht] at hgr
  have hkk : (0 : ℝ) < kk := by exact_mod_cast hk
  refine ⟨le_trans ?_ (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  · have h0 : ∀ x ∈ (Finset.univ : Finset (Site l)), 0 ≤ ∑ j, ‖srcU d q.1 x j‖ ^ 2 := fun x _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∑ x, ∑ j, ‖srcU d q.1 x j‖ ^ 2 ≤ kk * t := by
      rw [se_trace (fun x => mul_nonneg hβ'.le (by linarith [hy x])) hW, trace]
      refine (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hgr i i)).trans_eq ?_
      simp
    have h2 : srcF d q.1 ≤ ∑ x, (∑ j, ‖srcU d q.1 x j‖ ^ 2) ^ 2 / (kk * (β / 16)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
      refine mul_le_mul_of_nonneg_left ?_ hkk.le
      rw [jumpW, hd]
      have h3 : (1 / 4 : ℝ) ^ 2 ≤ d.y x ^ 2 := pow_le_pow_left₀ (by norm_num) (hy x) 2
      nlinarith
    refine h2.trans ?_
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (Finset.sum_sq_le_sq_sum_of_nonneg h0).trans ?_
    exact pow_le_pow_left₀ (Finset.sum_nonneg h0) h1 2
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [Matrix.sub_apply, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    exact (abs_sub _ _).trans (add_le_add (hgr i j) (hP i j))

end State

/-! ### The deletion at a node -/

section Pair

/-- The rank of an idempotent matrix is its trace. -/
private theorem se_rank {M : Matrix (Fin kk) (Fin kk) ℝ} (h : M * M = M) :
    (M.rank : ℝ) = M.trace := by
  have hp : LinearMap.IsProj (LinearMap.range (Matrix.toLin' M)) (Matrix.toLin' M) :=
    ⟨fun x => LinearMap.mem_range_self _ x, by
      rintro x ⟨y, rfl⟩
      rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, h]⟩
  have ht := hp.trace
  rw [Matrix.trace_toLin'_eq] at ht
  rw [ht, Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin]

/-- An orthogonal projection does not increase the square norm. -/
private theorem se_proj_le {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) (v : Fin kk → ℝ) :
    ∑ j, (P *ᵥ v) j ^ 2 ≤ ∑ j, v j ^ 2 := by
  have h0 : ∀ w : Fin kk → ℝ, ∑ j, w j ^ 2 = w ⬝ᵥ w := fun w => by simp only [dotProduct, sq]
  have h1 : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP.1.eq, mulVec_mulVec, hP.2, dotProduct_comm]
  have h2 : 0 ≤ (v - P *ᵥ v) ⬝ᵥ (v - P *ᵥ v) := by
    rw [← h0]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, dotProduct_comm (P *ᵥ v) v] at h2
  rw [h0, h0, h1]
  linarith

/-- The entries of an orthogonal projection are at most `1` in absolute value. -/
private theorem se_proj_entry {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) (i j : Fin kk) :
    |P i j| ≤ 1 := by
  have h1 := se_proj_le hP (Pi.single j 1)
  have h2 : ∑ k, (Pi.single j (1 : ℝ) : Fin kk → ℝ) k ^ 2 = 1 := by
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp
  have h3 : ∀ z, (P *ᵥ Pi.single j 1) z = P z j := fun z => by simp
  rw [h2] at h1
  simp only [h3] at h1
  have h4 := (Finset.single_le_sum (f := fun z => P z j ^ 2) (fun z _ => sq_nonneg _)
    (Finset.mem_univ i)).trans h1
  exact (sq_le_one_iff_abs_le_one _).1 h4

/-- The entries of a source with `‖S‖² ≤ M`, `M ≥ 1`. -/
private theorem se_src_entry {S : Matrix (Site l) (Fin kk) ℝ} {M : ℝ} (hM : 1 ≤ M)
    (hS : ∀ v : Fin kk → ℝ, ∑ x, (S *ᵥ v) x ^ 2 ≤ M * ∑ j, v j ^ 2) (x : Site l) (j : Fin kk) :
    |S x j| ≤ M := by
  have h1 := hS (Pi.single j 1)
  have h2 : ∑ k, (Pi.single j (1 : ℝ) : Fin kk → ℝ) k ^ 2 = 1 := by
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp
  have h3 : ∀ z, (S *ᵥ Pi.single j 1) z = S z j := fun z => by simp
  rw [h2, mul_one] at h1
  simp only [h3] at h1
  have h4 := (Finset.single_le_sum (f := fun z => S z j ^ 2) (fun z _ => sq_nonneg _)
    (Finset.mem_univ x)).trans h1
  refine abs_le_of_sq_le_sq (h4.trans ?_) (by linarith)
  nlinarith

/-- The restriction of a source by a projection keeps the norm bound. -/
private theorem se_src_norm {S : Matrix (Site l) (Fin kk) ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ v : Fin kk → ℝ, ∑ x, (S *ᵥ v) x ^ 2 ≤ M * ∑ j, v j ^ 2)
    {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) (v : Fin kk → ℝ) :
    ∑ x, ((S * P) *ᵥ v) x ^ 2 ≤ M * ∑ j, v j ^ 2 := by
  rw [← mulVec_mulVec]
  exact (hS _).trans (mul_le_mul_of_nonneg_left (se_proj_le hP v) hM)

/-- The Gram of a restricted source. -/
private theorem se_gram_mul (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ)
    (P : Matrix (Fin kk) (Fin kk) ℝ) : srcGram d (S * P) = Pᵀ * srcGram d S * P := by
  simp only [srcGram, transpose_mul, Matrix.mul_assoc]

/-- A projection lowers the row norms of `U`, hence `F`. -/
private theorem se_F_proj {d : RespData l} (hβ : 0 ≤ d.β) (S : Matrix (Site l) (Fin kk) ℝ)
    {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) : srcF d (S * P) ≤ srcF d S := by
  have hU : srcU d (S * P) = srcU d S * P.map Complex.ofReal := by
    have hm : (S * P).map Complex.ofReal = S.map Complex.ofReal * P.map Complex.ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [srcU, srcU, hm, Matrix.mul_assoc _ (S.map Complex.ofReal)]
  have hrow : ∀ x, ∑ j, ‖srcU d (S * P) x j‖ ^ 2 ≤ ∑ j, ‖srcU d S x j‖ ^ 2 := by
    intro x
    have e : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have h1 := se_proj_le hP fun j => (srcU d S x j).re
    have h2 := se_proj_le hP fun j => (srcU d S x j).im
    have hre : ∀ j, (srcU d (S * P) x j).re = (P *ᵥ fun j => (srcU d S x j).re) j := fun j => by
      rw [hU, Matrix.mul_apply, Complex.re_sum, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_apply, Complex.re_mul_ofReal, hP.1.apply j i, mul_comm]
    have him : ∀ j, (srcU d (S * P) x j).im = (P *ᵥ fun j => (srcU d S x j).im) j := fun j => by
      rw [hU, Matrix.mul_apply, Complex.im_sum, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_apply, Complex.im_mul_ofReal, hP.1.apply j i, mul_comm]
    simp only [e, hre, him, Finset.sum_add_distrib]
    exact add_le_add h1 h2
  refine Finset.sum_le_sum fun x _ => ?_
  refine div_le_div_of_nonneg_right ?_
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hβ (sq_nonneg _)))
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hrow x) 2

/-- The deletion at one node: `F` does not increase, `ℋ + θ²·(number deleted)` does not increase,
and the Gram on the directions that are kept is at most `1 + θ`. -/
private theorem se_del {d : RespData l} (hG : d.Gᵀ = d.G) (hβ : 0 ≤ d.β)
    (S : Matrix (Site l) (Fin kk) ℝ) {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) {θ : ℝ}
    (hθ : 0 < θ) :
    let P' := srcDel (1 - θ) (1 + θ) (srcGram d (S * P)) P
    IsOrthProj P' ∧ srcF d (S * P') ≤ srcF d (S * P) ∧
      srcH d (S * P', P') + θ ^ 2 * (P.trace - P'.trace) ≤ srcH d (S * P, P) ∧
      P'.trace ≤ P.trace ∧
      ∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram d (S * P') *ᵥ v) ≤ (1 + θ) * ∑ j, v j ^ 2 := by
  intro P'
  have hA := se_gram_symm hG (S * P)
  have hPA : P * srcGram d (S * P) = srcGram d (S * P) := by
    rw [se_gram_mul, hP.1.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.2]
  obtain ⟨h1, h2, -, h4, h5⟩ := srcDel_spec hA hP hPA (show 1 - θ < 1 by linarith)
    (show 1 < 1 + θ by linarith)
  change IsOrthProj P' at h1
  change P * P' = P' at h2
  have hSP : S * P * P' = S * P' := by rw [Matrix.mul_assoc, h2]
  have hgr : srcGram d (S * P') = P' * srcGram d (S * P) * P' := by
    rw [← hSP, se_gram_mul, h1.1.eq]
  have h6 := h5 θ hθ.le le_rfl le_rfl
  change θ ^ 2 * ((P.rank : ℝ) - P'.rank) + _ ≤ _ at h6
  rw [se_rank hP.2, se_rank h1.2] at h6
  refine ⟨h1, ?_, ?_, ?_, fun v => ?_⟩
  · rw [← hSP]
    exact se_F_proj hβ (S * P) h1
  · simp only [srcH, hgr]
    rw [add_comm]
    exact h6
  · rw [← se_rank hP.2, ← se_rank h1.2]
    have h7 := Matrix.rank_mul_le_left P P'
    rw [h2] at h7
    exact_mod_cast h7
  · rw [hgr]
    exact (h4 v).2.trans (mul_le_mul_of_nonneg_left (se_proj_le h1 v) (by linarith))

end Pair

/-! ### The drift rates at an ordinary state -/

section Rates

/-- Cauchy–Schwarz for the pairing in `L²(c)`. -/
private theorem se_pair_le (c f h : Site l → ℝ) (hc : ∀ x, 0 ≤ c x) :
    ∑ x, c x * f x * h x ≤ fieldNorm 2 c f * fieldNorm 2 c h := by
  have e : ∀ f : Site l → ℝ, fieldNorm 2 c f = Real.sqrt (∑ x, c x * f x ^ 2) := fun f => by
    rw [fieldNorm, Real.sqrt_eq_rpow]
    simp only [Real.rpow_two, sq_abs]
  rw [e, e, ← Real.sqrt_mul (Finset.sum_nonneg fun x _ => mul_nonneg (hc x) (sq_nonneg _))]
  refine Real.le_sqrt_of_sq_le ?_
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (hc x) (sq_nonneg _))
    (fun x _ => mul_nonneg (hc x) (sq_nonneg _)) fun x _ => le_of_eq (by ring)

/-- The scalar inequality behind the rate `.74`: at the factor `1/16` of the smoothing line the
coefficient of `F` is `−1 + 1/8 + .05 + .05`. -/
private theorem se_scalar {C₁ C F μ ε V b : ℝ} (hF : 0 ≤ F) (hμ : 0 ≤ μ)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hb : ε + V ^ 2 + μ ≤ b) :
    -F + F / 8 + 4 * C₁ * Real.sqrt (μ * F) + C * (Real.sqrt ε + V) * Real.sqrt F + C * ε ≤
      -0.74 * F + (80 * C₁ ^ 2 + 10 * C ^ 2 + C) * b := by
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt F := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Real.sqrt μ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = Real.sqrt ε := ⟨_, rfl⟩
  have ha2 : F = a ^ 2 := by rw [ha, Real.sq_sqrt hF]
  have hm2 : μ = m ^ 2 := by rw [hm, Real.sq_sqrt hμ]
  have he2 : ε = e ^ 2 := by rw [he, Real.sq_sqrt hε]
  rw [Real.sqrt_mul hμ, ← ha, ← hm, ← he]
  have h1 : 4 * C₁ * (m * a) ≤ 0.05 * a ^ 2 + 80 * C₁ ^ 2 * m ^ 2 := by
    nlinarith [sq_nonneg (a - 40 * C₁ * m)]
  have h2 : C * (e + V) * a ≤ 0.05 * a ^ 2 + 10 * C ^ 2 * (e ^ 2 + V ^ 2) := by
    nlinarith [sq_nonneg (a - 10 * C * (e + V)), mul_nonneg (sq_nonneg C) (sq_nonneg (e - V))]
  have h3 : 80 * C₁ ^ 2 * m ^ 2 ≤ 80 * C₁ ^ 2 * b :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg V, sq_nonneg e]) (by positivity)
  have h4 : 10 * C ^ 2 * (e ^ 2 + V ^ 2) ≤ 10 * C ^ 2 * b :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg m]) (by positivity)
  have h5 : C * e ^ 2 ≤ C * b :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg m, sq_nonneg V]) hC
  rw [ha2, he2]
  nlinarith [sq_nonneg a]

/-- The two rates of a later stage at an ordinary state: `𝔇F ≤ −.74F + B'b` and
`𝔇ℋ ≤ ℋ + C kk F + C kk b`. The coefficient `.74` does not depend on `C₁`. -/
private theorem se_rates (C₁ : ℝ) (hC₁ : 1 ≤ C₁) : ∃ C B' : ℝ, 0 < C ∧ 0 < B' ∧
    ∀ (l : ℕ) [NeZero l] (kk : ℕ) (d : RespData l) (q : Src l kk) (b : ℝ), 1 ≤ kk →
    SrcState d C₁ b kk → IsOrthProj q.2 → q.1 * q.2 = q.1 →
    (d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
      (d.G.map Complex.im).map Complex.ofReal) →
    (∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram d q.1 *ᵥ v) ≤ 2 * ∑ j, v j ^ 2) →
    driftI d q.1 / (kk / d.m) ≤ -0.74 * srcF d q.1 + B' * b ∧
      driftH d q ≤ srcH d q + C * kk * srcF d q.1 + C * kk * b := by
  obtain ⟨C, hC, hdr⟩ := src_drift C₁ hC₁
  refine ⟨C, 80 * C₁ ^ 2 + 10 * C ^ 2 + C, hC, by positivity, ?_⟩
  intro l _ kk d q b hk hst hP hq hW hA
  obtain ⟨hroot, -, hu, hop, hb, hsm⟩ := hst
  obtain ⟨h1, h2⟩ := hdr l kk d q hk hroot hu hop hP hq hA
  obtain ⟨hm, hβ, hy, -, -, -⟩ := hroot
  have hkk : (0 : ℝ) < kk := by exact_mod_cast hk
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = kk / d.m := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hF0 : 0 ≤ srcF d q.1 := se_F_nonneg hβ.le q.1
  have hI := srcI_eq d q.1 hm.ne' hk
  rw [← hμ] at hI
  have hw : ∀ x, 0 < jumpW d x := fun x => mul_pos hβ (pow_pos (hy x) 2)
  have hmass : ∀ x, d.mass x = jumpW d x / d.m := fun x => by
    rw [RespData.mass, RespData.h, jumpW]; ring
  have hc : ∀ x, 0 ≤ d.mass x := fun x => by rw [hmass]; exact div_nonneg (hw x).le hm.le
  have hJ : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b) (by simp)) (sq_nonneg _)
  have hε : 0 ≤ d.J 0 / d.m := div_nonneg hJ hm.le
  have hV : 0 ≤ opNorm d.Vc := Real.sInf_nonneg fun t ht => ht.1
  set φ := srcPhi d q.1 with hφ
  have hφ0 : ∀ x, 0 ≤ φ x := fun x =>
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hw x).le
  -- the norms of `φ`
  have hn2 : fieldNorm 2 d.mass φ = Real.sqrt (μ * srcF d q.1) := by
    rw [← hI, fieldNorm, Real.sqrt_eq_rpow, srcI]
    simp only [Real.rpow_two, sq_abs, ← hφ]
  have hn1 : fieldNorm 1 d.mass φ ≤ 2 * μ := by
    have e : fieldNorm 1 d.mass φ = (∑ x, ∑ j, ‖srcU d q.1 x j‖ ^ 2) / d.m := by
      rw [fieldNorm, Finset.sum_div]
      simp only [Real.rpow_one, div_one]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [abs_of_nonneg (hφ0 x), hmass, hφ, srcPhi]
      have := (hw x).ne'
      field_simp
    have ht : (srcGram d q.1).trace ≤ 2 * kk := by
      rw [trace]
      have h : ∀ i, (srcGram d q.1).diag i ≤ 2 := fun i => by
        have h3 := hA (Pi.single i 1)
        have h4 : ∑ j, (Pi.single i (1 : ℝ) : Fin kk → ℝ) j ^ 2 = 1 := by
          rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
          simp
        rw [h4] at h3
        simpa using h3
      refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
      simp [mul_comm]
    rw [e, se_trace (fun x => (mul_pos hβ (hy x)).le) hW, hμ, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ht hm.le
  obtain ⟨F, hFe⟩ : ∃ F, F = srcF d q.1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt (μ * F) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact Real.sqrt_nonneg _
  have ha2 : a ^ 2 = μ * F := by rw [ha, Real.sq_sqrt (mul_nonneg hμ0.le (hFe ▸ hF0))]
  rw [← hFe] at hI hn2 hF0 ⊢
  rw [← ha] at hn2
  have hpair : ∑ x, d.mass x * φ x * (pKer d *ᵥ φ) x ≤ a * (C₁ * (2 * μ) + 1 / 16 * a) := by
    refine (se_pair_le d.mass φ (pKer d *ᵥ φ) hc).trans ?_
    rw [hn2]
    refine mul_le_mul_of_nonneg_left ((hsm φ).trans ?_) ha0
    rw [hn2]
    have := mul_le_mul_of_nonneg_left hn1 (show 0 ≤ C₁ by linarith)
    linarith
  constructor
  · rw [← hμ, div_le_iff₀ hμ0]
    have hs : Real.sqrt (μ * srcI d q.1) = μ * Real.sqrt F := by
      rw [hI, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hμ0.le]
    rw [← hμ, hs, hI] at h1
    have h3 := se_scalar (C₁ := C₁) (b := b) hF0 hμ0.le hε hC.le (by rw [hμ]; exact hb)
    rw [← ha] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hμ0.le
    have h5 : a * (1 / 16 * a) = μ * F / 16 := by
      rw [← ha2]
      ring
    linarith
  · have h3 := h2.trans (add_le_add_right (min_le_right _ _) _)
    have h4 : C * d.m * srcI d q.1 = C * kk * F := by
      rw [hI, hμ]
      field_simp
    rw [h4] at h3
    have h5 : C * kk * opNorm d.Vc ^ 2 ≤ C * kk * b :=
      mul_le_mul_of_nonneg_left (by rw [← hμ] at hb; linarith) (by positivity)
    linarith

end Rates

/-! ### The tail of the draws -/

section Tail

/-- The mass of the complement of the freeze set at `v^{−1/12}` is at most `N c v²`. -/
private theorem se_tail : ∃ c : ℝ, 0 < c ∧ ∀ (ι : Type) [Fintype ι] (v : ℝ), 0 < v →
    (stdGauss ι).real (gaussFreezeSet (ι := ι) (v ^ (-(1 / 12) : ℝ)))ᶜ ≤
      Fintype.card ι * (c * v ^ 2) := by
  refine ⟨2 * (2 ^ 12 * (Nat.factorial 12 : ℝ)), by positivity, ?_⟩
  intro ι _ v hv
  have := se_gauss_prob (ι := ι)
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

/-! ### The states of one stage -/

section Process

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
  (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (j : ℕ)

/-- The root of stage `j`, `i` nodes after the join. -/
def stageEst_run (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Option (Site l → ℂ) :=
  baseRun (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) ρ g ω (k j)
    (stagePostE E 𝔪 𝔟 m g ℰ k ω j (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j)) i

/-- The state of stage `j`, `i` nodes after the join; at the last node it is the incoming state of
the next join. -/
def stageEst_st (ω : GridSpace (Site l) n Ωs) (i : ℕ) : RespData l :=
  baseData (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im
    (gridX g (1 / 𝔪) (k j + i) ω, gridTime g (k j + i))
    ((stageEst_run E 𝔪 𝔟 ρ m g ℰ k j ω i).getD 0)

omit [NeZero l] in
/-- The last join before a node of stage `j` is `j`. -/
private theorem se_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

variable {k j} in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The states of a stage below its end. -/
private theorem se_st_data (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) {i : ℕ}
    (hi : i < k (j + 1) - k j) :
    stageRootE E 𝔪 𝔟 ρ m g ℰ k ω (k j + i) = stageEst_run E 𝔪 𝔟 ρ m g ℰ k j ω i ∧
      stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j + i) = stageEst_st E 𝔪 𝔟 ρ m g ℰ k j ω i := by
  have h0 : ¬ k j + i < k 0 := by
    have := hk.monotone (Nat.zero_le j)
    omega
  have hJ : lastJoin k (k j + i) = j := se_lastJoin hk (by omega) (by omega)
  have h1 : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω (k j + i) = stageEst_run E 𝔪 𝔟 ρ m g ℰ k j ω i := by
    simp only [stageRootE, h0, ↓reduceIte, hJ, Nat.add_sub_cancel_left, stageEst_run]
  refine ⟨h1, ?_⟩
  simp only [stageDataE, h0, ↓reduceIte, hJ, h1, stageEst_st]

variable {k j} in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The last state of a stage. -/
private theorem se_st_pre (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) :
    stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (j + 1) =
      stageEst_st E 𝔪 𝔟 ρ m g ℰ k j ω (k (j + 1) - k j) := by
  have h : k j + (k (j + 1) - k j) = k (j + 1) := by
    have := hk (Nat.lt_add_one j)
    omega
  simp only [stagePreE, stagePreOfE, stageEst_st, h, stagePreRootE, stageEst_run]

variable {k j} in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The states of a stage of the process are the states `stageEst_st`. -/
private theorem se_stageDs {κ : Type*} (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : i ≤ k (j + 1) - k j) :
    stageDs E 𝔪 𝔟 ρ m g c k ω j i = stageEst_st E 𝔪 𝔟 ρ m g (stageCorrE' c) k j ω i := by
  unfold stageDs
  split_ifs with h
  · exact (se_st_data E 𝔪 𝔟 ρ m g (stageCorrE' c) hk ω h).2
  · obtain rfl : i = k (j + 1) - k j := by omega
    exact se_st_pre E 𝔪 𝔟 ρ m g (stageCorrE' c) hk ω

variable {ℰ k}

/-- The base matrix of a stage is measurable for the past at its start. -/
private theorem se_base_meas (hk : Monotone k) (hm : ∀ j, Measurable[gridPast (k j)] (ℰ j)) :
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
private theorem se_base_sym (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : GridSpace (Site l) n Ωs) :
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
private theorem se_st_meas (hk : StrictMono k) (hs : ∀ j ω, (ℰ j ω).IsSymm)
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
      (se_st_data E 𝔪 𝔟 ρ m g ℰ hk _ h).1, (se_st_data E 𝔪 𝔟 ρ m g ℰ hk _ h).2] at h1 h2 h3
    exact ⟨fun _ => h1, h2, h3⟩
  · obtain rfl : i = k (j + 1) - k j := by omega
    obtain ⟨-, h2, h3⟩ := stagePre_measurable E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk.monotone hΦ hV (j + 1)
    simp only [stagePre_eq_E, hE, se_st_pre E 𝔪 𝔟 ρ m g ℰ hk] at h2 h3
    have e : k j + (k (j + 1) - k j) = k (j + 1) := by
      have := hk (Nat.lt_add_one j)
      omega
    rw [e]
    exact ⟨fun h' => absurd h' h, h2, h3⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The native diagonal after one step from the past. -/
private theorem se_gridX_put (s₀ : ∀ k, Ωs k) {κ : ℕ} (hκ : κ < n) (γ : ℝ)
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
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, se_put_draw s₀ hκ]

/-- The root at a node of a stage does not see the frozen draw. -/
private theorem se_run_put (s₀ : ∀ k, Ωs k) (hk : StrictMono k) (hs : ∀ j ω, (ℰ j ω).IsSymm)
    (hm : ∀ j, Measurable[gridPast (k j)] (ℰ j)) (hY : m.im ≠ 0) {i : ℕ}
    (hi : i < k (j + 1) - k j) (ω : GridSpace (Site l) n Ωs) (w : Site l → ℝ) :
    stageEst_run E 𝔪 𝔟 ρ m g ℰ k j (stageEst_put s₀ (k j + i) ω w) i =
      stageEst_run E 𝔪 𝔟 ρ m g ℰ k j ω i := by
  obtain ⟨h1, -, h3⟩ := se_st_meas E 𝔪 𝔟 ρ m g j hk hs hm hi.le
  have e1 := se_agree s₀ (h1 hi) ω w
  have e3 := se_agree s₀ h3 ω w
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
private theorem se_st_put (s₀ : ∀ k, Ωs k) (hk : StrictMono k) (hs : ∀ j ω, (ℰ j ω).IsSymm)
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
    se_agree s₀ ((se_base_meas m j hk.monotone hm).mono (gridPast_mono (by omega)) le_rfl) ω w
  have hR := se_run_put E 𝔪 𝔟 ρ m g j s₀ hk hs hm hY hi ω w
  have hX := se_gridX_put g s₀ hn (1 / 𝔪) ω w
  have hsucc : ∀ ω' : GridSpace (Site l) n Ωs, stageEst_run E 𝔪 𝔟 ρ m g ℰ k j ω' (i + 1) =
      (stageEst_run E 𝔪 𝔟 ρ m g ℰ k j ω' i).bind (baseStep (stageBaseE m.im ℰ ω' (j + 1)) E
        (1 / 𝔪) ρ (gridX g (1 / 𝔪) (k j + i + 1) ω', gridTime g (k j + i + 1))) := fun _ => rfl
  rw [stageEst_st, hsucc, hR, hB, ← add_assoc, hX]

/-- The state at a node depends on the draw of the step before it only. -/
private theorem se_st_inv (s₀ : ∀ k, Ωs k) (hk : StrictMono k) (hs : ∀ j ω, (ℰ j ω).IsSymm)
    (hm : ∀ j, Measurable[gridPast (k j)] (ℰ j)) (hY : m.im ≠ 0) {i : ℕ}
    (hi : i < k (j + 1) - k j) (hn : k j + i < n) (ω : GridSpace (Site l) n Ωs) :
    stageEst_st E 𝔪 𝔟 ρ m g ℰ k j (stageEst_put s₀ (k j + i) ω (drawAt ω (k j + i))) (i + 1) =
      stageEst_st E 𝔪 𝔟 ρ m g ℰ k j ω (i + 1) := by
  rw [se_st_put E 𝔪 𝔟 ρ m g j s₀ hk hs hm hY hi hn]
  have hX : gridX g (1 / 𝔪) (k j + i + 1) ω = gridX g (1 / 𝔪) (k j + i) ω +
      Real.sqrt (g.stepVarN (1 / 𝔪) (k j + i)) • drawAt ω (k j + i) := by
    have h1 := gridX_succ_sub g (1 / 𝔪) (k j + i) hn ω
    rw [sub_eq_iff_eq_add'] at h1
    rw [h1]
    rfl
  rw [← hX]
  rfl

end Process

/-! ### The pair along a stage -/

section Along

/-- The facts on the pair along a stage: at every node `P_i` is an orthogonal projection, the number
of directions decreases, and the Gram on the range of `P_i` is at most `1 + θ`. -/
private theorem se_run_inv {ds : ℕ → RespData l} {q : Src l kk} {θ : ℝ} (hθ : 0 < θ)
    (hG : ∀ i, (ds i).Gᵀ = (ds i).G) (hβ : ∀ i, 0 ≤ (ds i).β) (hP : IsOrthProj q.2)
    (hq : q.1 * q.2 = q.1) (hA : srcGram (ds 0) q.1 = q.2) (i : ℕ) :
    let P := srcRun (1 - θ) (1 + θ) ds q
    IsOrthProj (P i) ∧ (P i).trace ≤ q.2.trace ∧ 0 ≤ (P i).trace ∧
      ∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram (ds i) (q.1 * P i) *ᵥ v) ≤ (1 + θ) * ∑ j, v j ^ 2 := by
  intro P
  have hnn : ∀ {M : Matrix (Fin kk) (Fin kk) ℝ}, IsOrthProj M → 0 ≤ M.trace := fun h => by
    rw [← se_rank h.2]
    exact Nat.cast_nonneg _
  induction i with
  | zero =>
    refine ⟨hP, le_rfl, hnn hP, fun v => ?_⟩
    change v ⬝ᵥ (srcGram (ds 0) (q.1 * q.2) *ᵥ v) ≤ _
    have h0 : ∀ w : Fin kk → ℝ, ∑ j, w j ^ 2 = w ⬝ᵥ w := fun w => by simp only [dotProduct, sq]
    have h1 : v ⬝ᵥ (q.2 *ᵥ v) = ∑ j, (q.2 *ᵥ v) j ^ 2 := by
      rw [h0, dotProduct_mulVec (q.2 *ᵥ v), ← mulVec_transpose, hP.1.eq, mulVec_mulVec, hP.2,
        dotProduct_comm]
    rw [hq, hA, h1]
    have h2 := se_proj_le hP v
    have h3 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  | succ i ih =>
    obtain ⟨h1, -, -, h4, h5⟩ := se_del (hG (i + 1)) (hβ (i + 1)) q.1 ih.1 hθ
    exact ⟨h1, h4.trans ih.2.1, hnn h1, h5⟩

/-- The pair along two sequences of states that agree up to `r`. -/
private theorem se_run_congr {ds ds' : ℕ → RespData l} (q : Src l kk) (lo hi : ℝ) {r : ℕ}
    (h : ∀ i ≤ r, ds i = ds' i) : ∀ i ≤ r, srcRun lo hi ds q i = srcRun lo hi ds' q i
  | 0, _ => rfl
  | i + 1, hi' => by
    have ih := se_run_congr q lo hi h i (by omega)
    simp only [srcRun, ih, h (i + 1) hi']

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability of the Gram. -/
private theorem se_gram_meas {D : Ω → RespData l} {S : Ω → Matrix (Site l) (Fin kk) ℝ}
    (hG : Measurable fun ω => (D ω).G) (hS : Measurable S) :
    Measurable fun ω => srcGram (D ω) (S ω) := by
  have hg : ∀ x z, Measurable fun ω => (D ω).G x z := fun x z => hG.eval_matrix
  have hs : ∀ x z, Measurable fun ω => S ω x z := fun x z => hS.eval_matrix
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [srcGram, Matrix.mul_apply, transpose_apply, map_apply]
  exact Finset.measurable_sum _ fun a _ => (Finset.measurable_sum _ fun b _ =>
    (hs b x).mul (Complex.measurable_im.comp (hg b a))).mul (hs a z)

/-- Measurability of `F`. -/
private theorem se_F_meas {D : Ω → RespData l} {S : Ω → Matrix (Site l) (Fin kk) ℝ} {β : ℝ}
    (hβ : ∀ ω, (D ω).β = β) (hG : Measurable fun ω => (D ω).G) (hν : Measurable fun ω => (D ω).ν)
    (hS : Measurable S) : Measurable fun ω => srcF (D ω) (S ω) := by
  have hg : ∀ x z, Measurable fun ω => (D ω).G x z := fun x z => hG.eval_matrix
  have hs : ∀ x z, Measurable fun ω => S ω x z := fun x z => hS.eval_matrix
  have hy : ∀ x, Measurable fun ω => (D ω).y x := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
  have hU : ∀ x j, Measurable fun ω => srcU (D ω) (S ω) x j := fun x j => by
    have e : ∀ ω, srcU (D ω) (S ω) x j = ∑ a, ((Real.sqrt (β * (D ω).y x) : ℝ) : ℂ) *
        (D ω).G x a * (S ω a j : ℂ) := fun ω => by
      rw [srcU, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [diagonal_mul, map_apply, hβ]
    simp only [e]
    exact Finset.measurable_sum _ fun a _ => ((Complex.measurable_ofReal.comp
      (((hy x).const_mul β).sqrt)).mul (hg x a)).mul (Complex.measurable_ofReal.comp (hs a j))
  simp only [srcF, fourth, jumpW, hβ]
  exact Finset.measurable_sum _ fun x _ => ((Finset.measurable_sum _ fun j _ =>
    ((hU x j).norm.pow_const 2)).pow_const 2).div
      ((((hy x).pow_const 2).const_mul β).const_mul (kk : ℝ))

/-- Measurability of `ℋ`. -/
private theorem se_H_meas {D : Ω → RespData l} {q : Ω → Src l kk}
    (hG : Measurable fun ω => (D ω).G) (hq : Measurable q) :
    Measurable fun ω => srcH (D ω) (q ω) := by
  have hg := se_gram_meas hG hq.fst
  simp only [srcH, Matrix.sub_apply]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((hg.eval_matrix (i := i) (j := j)).sub (hq.snd.eval_matrix (i := i) (j := j))).pow_const 2

omit [NeZero l] in
/-- Measurability of a product of matrices. -/
private theorem se_mul_meas {S : Ω → Matrix (Site l) (Fin kk) ℝ}
    {P : Ω → Matrix (Fin kk) (Fin kk) ℝ} (hS : Measurable S) (hP : Measurable P) :
    Measurable fun ω => S ω * P ω := by
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun a _ => (hS.eval_matrix).mul hP.eval_matrix

/-- Measurability of the projections along a stage. -/
private theorem se_run_meas {D : Ω → ℕ → RespData l} {q : Ω → Src l kk} (lo hi : ℝ)
    (hq : Measurable q) : ∀ i, (∀ i' ≤ i, Measurable fun ω => (D ω i').G) →
    Measurable fun ω => srcRun lo hi (D ω) (q ω) i
  | 0, _ => hq.snd
  | i + 1, h => by
    have ih := se_run_meas lo hi hq i fun i' hi' => h i' (by omega)
    exact (srcOps_measurable lo hi 0).1.comp
      ((se_gram_meas (h (i + 1) le_rfl) (se_mul_meas hq.fst ih)).prodMk ih)

end Along

/-! ### One node -/

section Node

/-- `F` and `ℋ` do not see the default root: a state with a positive root comes from a root. -/
private theorem se_root_of {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} (hY : 0 < Y)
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
private theorem se_root_nu {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (h : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν) (x : Site l) :
    (baseData H0 E γ Y p ν).ν x = (baseData H0 E γ Y p ν).G x x := by
  simp only [baseData, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv]
  rw [div_eq_inv_mul, ← h.2.1 x]

/-- What a successful continuation step gives. -/
private theorem se_step_spec {H0 : Matrix (Site l) (Site l) ℂ} {E γ ρ : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ} (h : (baseStep H0 E γ ρ p ν₀).isSome) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ((baseStep H0 E γ ρ p ν₀).getD 0) ∧
      ∀ x, ‖(baseStep H0 E γ ρ p ν₀).getD 0 x - ν₀ x‖ ≤ ρ := by
  unfold baseStep at h ⊢
  split_ifs at h ⊢ with h'
  · exact h'.exists.choose_spec
  · simp at h

/-- `SrcState` is monotone in the constants. -/
private theorem se_state_mono {d : RespData l} {C₁ C₂ b b' : ℝ} (h0 : 0 ≤ C₁) (hC : C₁ ≤ C₂)
    (hb : b ≤ b') (h : SrcState d C₁ b kk) : SrcState d C₂ b' kk := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, lateSteps_opNormLe_mono h4 h0 hC, h5.trans hb, fun f => (h6 f).trans ?_⟩
  have h7 : 0 ≤ fieldNorm 1 d.mass f := by
    refine Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg ?_
      (Real.rpow_nonneg (abs_nonneg _) _)) _
    exact mul_nonneg (div_nonneg h1.2.1.le h1.1.le) (sq_nonneg _)
  have := mul_le_mul_of_nonneg_right hC h7
  linarith

/-- A bound of the truncated mean from the truncated mean of the increment. -/
private theorem se_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) {φ ψ : Ω → ℝ} (hφ : Measurable φ) {M a T e : ℝ}
    (h0 : ∀ w ∈ A, 0 ≤ φ w) (hM : ∀ w ∈ A, φ w ≤ M) (ha : 0 ≤ a)
    (h : |∫ w, A.indicator (fun w => φ w - a) w ∂μ - T| ≤ e) (hψ0 : ∀ w ∈ A, 0 ≤ ψ w)
    (hψ : ∀ w ∈ A, ψ w ≤ φ w) :
    Integrable (A.indicator φ) μ ∧ ∫ w, A.indicator φ w ∂μ ≤ a + T + e ∧
      ∫ w, A.indicator ψ w ∂μ ≤ ∫ w, A.indicator φ w ∂μ := by
  have hi : Integrable (A.indicator φ) μ :=
    Integrable.of_bound (hφ.indicator hA).aestronglyMeasurable |M| (ae_of_all _ fun w => by
      by_cases hw : w ∈ A
      · rw [Set.indicator_of_mem hw, Real.norm_of_nonneg (h0 w hw)]
        exact (hM w hw).trans (le_abs_self M)
      · rw [Set.indicator_of_notMem hw, norm_zero]
        exact abs_nonneg M)
  have hc : Integrable (A.indicator fun _ => a) μ := (integrable_const a).indicator hA
  refine ⟨hi, ?_, ?_⟩
  · have e1 : (fun w => A.indicator (fun w => φ w - a) w) =
        fun w => A.indicator φ w - A.indicator (fun _ => a) w := by
      funext w
      by_cases hw : w ∈ A <;> simp [hw]
    rw [e1, integral_sub hi hc, integral_indicator hA (f := fun _ => a), setIntegral_const,
      smul_eq_mul] at h
    have h1 := (abs_le.1 h).2
    have h2 : μ.real A * a ≤ a := mul_le_of_le_one_left ha measureReal_le_one
    linarith
  · refine integral_mono_of_nonneg (ae_of_all _ fun w => ?_) hi (ae_of_all _ fun w => ?_)
    · exact Set.indicator_nonneg hψ0 w
    · exact Set.indicator_le_indicator' (hψ w)

end Node

/-! ### The size of the scale -/

section Size

/-- For large `𝔪` a negative power beats four powers of the logarithm. -/
private theorem se_size {a K : ℝ} (ha : 0 < a) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    1 ≤ 𝔪 ∧ 1 ≤ Real.log 𝔪 ∧ K * 𝔪 ^ (-a) ≤ Real.log 𝔪 ^ (-4 : ℤ) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop 4 ha).bound (show 0 < (|K| + 1)⁻¹ by positivity)
  obtain ⟨m₀, h⟩ := Filter.eventually_atTop.1 (h1.and (Filter.eventually_ge_atTop (Real.exp 1)))
  refine ⟨m₀, fun 𝔪 h𝔪 => ?_⟩
  obtain ⟨h2, h3⟩ := h 𝔪 h𝔪
  have hm1 : 1 ≤ 𝔪 := le_trans (Real.one_le_exp zero_le_one) h3
  have hm0 : 0 < 𝔪 := by linarith
  have hL : 1 ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le hm0).2 h3
  have hL0 : 0 < Real.log 𝔪 := by linarith
  refine ⟨hm1, hL, ?_⟩
  have hp : 0 < 𝔪 ^ a := Real.rpow_pos_of_pos hm0 a
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), Real.norm_of_nonneg hp.le,
    inv_mul_eq_div, le_div_iff₀ (by positivity)] at h2
  rw [Real.rpow_neg hm0.le, _root_.zpow_neg, ← div_eq_mul_inv, div_le_iff₀ hp, inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  have h4 : Real.log 𝔪 ^ (4 : ℝ) = Real.log 𝔪 ^ (4 : ℤ) := by
    rw [← Real.rpow_intCast]
    norm_num
  rw [h4] at h2
  have h5 : 0 < Real.log 𝔪 ^ (4 : ℤ) := by positivity
  nlinarith [le_abs_self K]

end Size

/-! ### One step of the two quantities -/

section OneStep

/-- The quantity `ℋ + θ²·(number deleted) + c₁kkF` of a stage, for the source `q` at the
projection `P`; its mean bounds the deletions in (16.9) [pa:stage]. -/
def stageEst_Z (θ c₁ : ℝ) (d : RespData l) (q : Src l kk) (P : Matrix (Fin kk) (Fin kk) ℝ) : ℝ :=
  srcH d (q.1 * P, P) + θ ^ 2 * (q.2.trace - P.trace) + c₁ * kk * srcF d (q.1 * P)

/-- One node of a stage: the truncated mean of the two quantities after the step and the deletion,
and their bounds on the freeze set. The states `X w` after the step, before the deletion, have the
increments of the drift rates up to `e`; `E` is the pair after the deletion. -/
private theorem se_node {C B' b c₁ θ δ e M : ℝ} {d : RespData l} {q : Src l kk}
    {P : Matrix (Fin kk) (Fin kk) ℝ} (hC : 0 ≤ C) (hk : 1 ≤ kk) (hβ : 0 ≤ d.β)
    (hc : c₁ = C / 0.74) (hδ : 0 ≤ δ) (hθ : 0 < θ) (hP : IsOrthProj P)
    (hT : P.trace ≤ q.2.trace) (hT' : q.2.trace ≤ kk)
    (hrF : driftI d (q.1 * P) / (kk / d.m) ≤ -0.74 * srcF d (q.1 * P) + B' * b)
    (hrH : driftH d (q.1 * P, P) ≤ srcH d (q.1 * P, P) + C * kk * srcF d (q.1 * P) + C * kk * b)
    {A : Set (Site l → ℝ)} (hA : MeasurableSet A) {X : (Site l → ℝ) → RespData l}
    (hXF : Measurable fun w => srcF (X w) (q.1 * P))
    (hXH : Measurable fun w => srcH (X w) (q.1 * P, P))
    (hXG : ∀ w, (X w).Gᵀ = (X w).G) (hXβ : ∀ w, 0 ≤ (X w).β)
    (hXM : ∀ w ∈ A, srcF (X w) (q.1 * P) ≤ M ∧ srcH (X w) (q.1 * P, P) ≤ M)
    (h1 : |∫ w, A.indicator (fun w => srcF (X w) (q.1 * P) - srcF d (q.1 * P)) w
      ∂stdGauss (Site l) - δ * (driftI d (q.1 * P) / (kk / d.m))| ≤ δ * e)
    (h2 : |∫ w, A.indicator (fun w => srcH (X w) (q.1 * P, P) - srcH d (q.1 * P, P)) w
      ∂stdGauss (Site l) - δ * driftH d (q.1 * P, P)| ≤ δ * e) :
    let P' : (Site l → ℝ) → Matrix (Fin kk) (Fin kk) ℝ := fun w =>
      srcDel (1 - θ) (1 + θ) (srcGram (X w) (q.1 * P)) P
    let Mb := M + θ ^ 2 * kk + c₁ * kk * M
    (∀ w ∈ A, (0 ≤ srcF (X w) (q.1 * P' w) ∧ srcF (X w) (q.1 * P' w) ≤ max M Mb) ∧
      0 ≤ stageEst_Z θ c₁ (X w) q (P' w) ∧ stageEst_Z θ c₁ (X w) q (P' w) ≤ max M Mb) ∧
    ∫ w, A.indicator (fun w => srcF (X w) (q.1 * P' w)) w ∂stdGauss (Site l) ≤
      (1 - 0.74 * δ) * srcF d (q.1 * P) + δ * (B' * b + e) ∧
    ∫ w, A.indicator (fun w => stageEst_Z θ c₁ (X w) q (P' w)) w ∂stdGauss (Site l) ≤
      (1 + δ) * stageEst_Z θ c₁ d q P + δ * (C * kk * b + e + c₁ * kk * (B' * b + e)) := by
  intro P' Mb
  have hgp := se_gauss_prob (ι := Site l)
  have hkk : (0 : ℝ) < kk := by exact_mod_cast hk
  have hc0 : 0 ≤ c₁ := by rw [hc]; positivity
  have hck : 0 ≤ c₁ * kk := by positivity
  have hF0 := se_F_nonneg hβ (q.1 * P)
  have hH0 := se_H_nonneg d (q.1 * P, P)
  have hXF0 : ∀ w S, 0 ≤ srcF (X w) (S : Matrix (Site l) (Fin kk) ℝ) := fun w S =>
    se_F_nonneg (hXβ w) S
  have hdel := fun w => se_del (hXG w) (hXβ w) q.1 hP hθ
  have hPt : 0 ≤ P.trace := by
    rw [← se_rank hP.2]
    exact Nat.cast_nonneg _
  have hT0 : 0 ≤ θ ^ 2 * (q.2.trace - P.trace) := mul_nonneg (sq_nonneg _) (by linarith)
  have hT1 : θ ^ 2 * (q.2.trace - P.trace) ≤ θ ^ 2 * kk :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  -- the pair after the deletion is below the pair before it
  have hZle : ∀ w, stageEst_Z θ c₁ (X w) q (P' w) ≤ srcH (X w) (q.1 * P, P) +
      θ ^ 2 * (q.2.trace - P.trace) + c₁ * kk * srcF (X w) (q.1 * P) := fun w => by
    obtain ⟨-, h3, h4, -, -⟩ := hdel w
    have h5 := mul_le_mul_of_nonneg_left h3 hck
    simp only [stageEst_Z]
    change _ + θ ^ 2 * (P.trace - (P' w).trace) ≤ _ at h4
    change c₁ * kk * srcF (X w) (q.1 * P' w) ≤ _ at h5
    linarith
  have hZ0 : ∀ w, 0 ≤ stageEst_Z θ c₁ (X w) q (P' w) := fun w => by
    have h3 : (P' w).trace ≤ P.trace := (hdel w).2.2.2.1
    exact add_nonneg (add_nonneg (se_H_nonneg _ _) (mul_nonneg (sq_nonneg _) (by linarith)))
      (mul_nonneg hck (hXF0 w _))
  have hZb : ∀ w ∈ A, srcH (X w) (q.1 * P, P) + θ ^ 2 * (q.2.trace - P.trace) +
      c₁ * kk * srcF (X w) (q.1 * P) ≤ Mb := fun w hw => by
    have h5 := mul_le_mul_of_nonneg_left (hXM w hw).1 hck
    have h6 := (hXM w hw).2
    simp only [Mb]
    linarith
  obtain ⟨iF, hF1, hF2⟩ := se_int (stdGauss (Site l)) hA hXF (ψ := fun w => srcF (X w) (q.1 * P' w))
    (fun w _ => hXF0 w _) (fun w hw => (hXM w hw).1) hF0 h1 (fun w _ => hXF0 w _)
    fun w _ => (hdel w).2.1
  obtain ⟨iH, hH1, -⟩ := se_int (stdGauss (Site l)) hA hXH (ψ := fun _ => 0)
    (fun w _ => se_H_nonneg _ _) (fun w hw => (hXM w hw).2) hH0 h2 (fun _ _ => le_rfl)
    fun w _ => se_H_nonneg _ _
  have hrF' := mul_le_mul_of_nonneg_left hrF hδ
  have hrH' := mul_le_mul_of_nonneg_left hrH hδ
  refine ⟨fun w hw => ⟨⟨hXF0 w _, ?_⟩, hZ0 w, ((hZle w).trans (hZb w hw)).trans (le_max_right _ _)⟩,
    ?_, ?_⟩
  · exact ((hdel w).2.1.trans (hXM w hw).1).trans (le_max_left _ _)
  · refine (hF2.trans hF1).trans ?_
    linarith
  · have hi : Integrable (fun w => A.indicator (fun w => srcH (X w) (q.1 * P, P)) w +
        θ ^ 2 * (q.2.trace - P.trace) +
        c₁ * kk * A.indicator (fun w => srcF (X w) (q.1 * P)) w) (stdGauss (Site l)) :=
      (iH.add (integrable_const _)).add (iF.const_mul _)
    have hle : ∫ w, A.indicator (fun w => stageEst_Z θ c₁ (X w) q (P' w)) w ∂stdGauss (Site l) ≤
        ∫ w, A.indicator (fun w => srcH (X w) (q.1 * P, P)) w ∂stdGauss (Site l) +
          θ ^ 2 * (q.2.trace - P.trace) +
          c₁ * kk * ∫ w, A.indicator (fun w => srcF (X w) (q.1 * P)) w ∂stdGauss (Site l) := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun w => Set.indicator_nonneg
        (fun w _ => hZ0 w) w) hi (ae_of_all _ fun w => ?_)).trans_eq ?_
      · by_cases hw : w ∈ A
        · simp only [Set.indicator_of_mem hw]
          exact hZle w
        · simp only [Set.indicator_of_notMem hw]
          linarith
      · have i1 : Integrable (fun w => A.indicator (fun w => srcH (X w) (q.1 * P, P)) w +
            θ ^ 2 * (q.2.trace - P.trace)) (stdGauss (Site l)) := iH.add (integrable_const _)
        rw [integral_add i1 (iF.const_mul _), integral_add iH (integrable_const _),
          integral_const, integral_const_mul]
        simp
    refine hle.trans ?_
    have h3 := mul_le_mul_of_nonneg_left hF1 hck
    have h4 := mul_le_mul_of_nonneg_left hrF' hck
    have h5 : c₁ * kk * (δ * (0.74 * srcF d (q.1 * P))) = δ * (C * kk * srcF d (q.1 * P)) := by
      rw [hc]
      ring
    have h6 : 0 ≤ δ * (θ ^ 2 * (q.2.trace - P.trace)) := mul_nonneg hδ hT0
    have h7 : 0 ≤ δ * (c₁ * kk * srcF d (q.1 * P)) := mul_nonneg hδ (mul_nonneg hck hF0)
    simp only [stageEst_Z]
    linarith

end OneStep

/-! ### One node of the process -/

section StageNode

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A state after a successful continuation step: `y ≥ 1/4`, the field is the diagonal of `G`, and
the Ward identity holds. -/
private theorem se_next {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ ρ Y : ℝ}
    (hY : 0 < Y) (hρ : ρ ≤ 1 / 4 * Y) {p p' : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hy : ∀ x, 1 / 2 ≤ (baseData H0 E γ Y p ν).y x) (hs : (baseStep H0 E γ ρ p' ν).isSome) :
    let d := baseData H0 E γ Y p' ((baseStep H0 E γ ρ p' ν).getD 0)
    (∀ x, 1 / 4 ≤ d.y x) ∧ (∀ x, d.ν x = d.G x x) ∧
      d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
        (d.G.map Complex.im).map Complex.ofReal := by
  obtain ⟨hr1, hr2⟩ := se_step_spec hs
  generalize (baseStep H0 E γ ρ p' ν).getD 0 = ν' at hr1 hr2 ⊢
  refine ⟨fun x => ?_, se_root_nu hr1, se_ward hH hY hr1⟩
  have h1 : 1 / 2 ≤ (ν x / (Y : ℂ)).im := hy x
  change 1 / 4 ≤ (ν' x / (Y : ℂ)).im
  have h5 := (Complex.abs_im_le_norm (ν' x - ν x)).trans (hr2 x)
  rw [Complex.sub_im] at h5
  have h6 := (abs_le.1 h5).1
  rw [Complex.div_ofReal_im, le_div_iff₀ hY] at h1 ⊢
  linarith

/-- `kk ≤ 𝔪` at an ordinary state when `C_Yb ≤ 1`. -/
private theorem se_kk_le {d : RespData l} {C₁ b CY Y 𝔪 : ℝ} (h𝔪 : 0 < 𝔪) (hCY : 0 < CY)
    (hY : 1 / CY ≤ Y) (hb : CY * b ≤ 1) (hm : d.m = 1 / (1 / 𝔪 * Y)) (hst : SrcState d C₁ b kk) :
    (kk : ℝ) ≤ 𝔪 := by
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have h1 : (kk : ℝ) / d.m ≤ b := by
    have h2 := hst.2.2.2.2.1
    have h3 : 0 ≤ d.J 0 / d.m := by
      refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg ?_ (by simp)) (sq_nonneg _)) hst.1.1.le
      exact mul_nonneg (div_nonneg hst.1.2.1.le hst.1.1.le) (sq_nonneg _)
    linarith [sq_nonneg (opNorm d.Vc)]
  have h2 : d.m = 𝔪 / Y := by
    rw [hm]
    field_simp
  rw [h2, div_le_iff₀ (by positivity)] at h1
  have h3 : 1 ≤ CY * Y := by rwa [div_le_iff₀' hCY] at hY
  have h4 : b * (𝔪 / Y) = (b * 𝔪) / Y := by ring
  rw [h4, le_div_iff₀ hY0] at h1
  have h5 : 𝔪 * (CY * b) ≤ 𝔪 * 1 := mul_le_mul_of_nonneg_left hb h𝔪.le
  have h6 : CY * (kk * Y) ≤ CY * (b * 𝔪) := mul_le_mul_of_nonneg_left h1 hCY.le
  have h7 : (kk : ℝ) * 1 ≤ kk * (CY * Y) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  linarith

/-- The step variance and the times of a step inside the grid. -/
private theorem se_time {n : ℕ} (g : GridNodes n) (γ : ℝ) {κ : ℕ} (hκ : κ < n) :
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

/-- The projections of stage `j` along the states `stageEst_st`. -/
def stageEst_P (E 𝔪 𝔟 ρ θ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (j : ℕ)
    (q : GridSpace (Site l) n Ωs → Src l kk) (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    Matrix (Fin kk) (Fin kk) ℝ :=
  srcRun (1 - θ) (1 + θ) (stageEst_st E 𝔪 𝔟 ρ m g ℰ k j ω) (q ω) i

/-- The two estimates of one node of a stage at an ordinary state, with constants that depend on
`C₁, C_Y` only, and the mesh exponent of the step. -/
private theorem se_stage_node (C₁ CY Ab B₀ aρ : ℝ) (hC₁ : 1 ≤ C₁) (hCY : 1 ≤ CY) (hAb : 1 ≤ Ab)
    (hB₀ : 31 ≤ B₀) (haρ : 19 ≤ aρ) : ∃ C B' Ag 𝔪₀ : ℝ, 0 < C ∧ 0 < B' ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (kk : ℕ) (E 𝔟 b θ : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (j : ℕ)
      (q : GridSpace (Site l) n Ωs → Src l kk) (s₀ : ∀ k, Ωs k),
    1 ≤ 𝔪 → 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) → |E| ≤ 4 → 1 / CY ≤ m.im →
    m.im ≤ CY * Real.log 𝔪 → b ≤ 1 → CY * b ≤ 1 → CY * ((l : ℝ) ^ 2) ^ (-aρ) ≤ 1 / 4 →
    g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) → StrictMono k → k (j + 1) ≤ n →
    gridTime g (k (j + 1)) ≤ 60 * Real.log 𝔪 → (∀ j ω, (ℰ j ω).IsSymm) →
    (∀ j, Measurable[gridPast (k j)] (ℰ j)) → Measurable[gridPast (k j)] q → 1 ≤ kk → 0 < θ →
    θ ≤ 1 → ∀ i < k (j + 1) - k j, ∃ M : ℝ, ∀ ω : GridSpace (Site l) n Ωs, IsOrthProj (q ω).2 →
    (q ω).1 * (q ω).2 = (q ω).1 →
    (∀ v : Fin kk → ℝ, ∑ x, ((q ω).1 *ᵥ v) x ^ 2 ≤ 𝔪 * ∑ i, v i ^ 2) →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let st := stageEst_st E 𝔪 𝔟 ρ m g ℰ k j
    let PP := stageEst_P E 𝔪 𝔟 ρ θ m g ℰ k j q
    let F : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω => srcF (st ω i) ((q ω).1 * PP ω i)
    let Z : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω =>
      stageEst_Z θ (C / 0.74) (st ω i) (q ω) (PP ω i)
    let δ := gridTime g (k j + i + 1) - gridTime g (k j + i)
    let A : Set (Site l → ℝ) := gaussFreezeSet (g.stepVarN (1 / 𝔪) (k j + i) ^ (-(1 / 12) : ℝ))
    srcGram (st ω 0) (q ω).1 = (q ω).2 → SrcState (st ω i) C₁ b kk →
    (∀ w ∈ A, (0 ≤ F (i + 1) (stageEst_put s₀ (k j + i) ω w) ∧
        F (i + 1) (stageEst_put s₀ (k j + i) ω w) ≤ M) ∧
      0 ≤ Z (i + 1) (stageEst_put s₀ (k j + i) ω w) ∧
        Z (i + 1) (stageEst_put s₀ (k j + i) ω w) ≤ M) ∧
    ∫ w, A.indicator (fun w => F (i + 1) (stageEst_put s₀ (k j + i) ω w)) w ∂stdGauss (Site l) ≤
      (1 - 0.74 * δ) * F i ω + δ * (B' * b + ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) ∧
    ∫ w, A.indicator (fun w => Z (i + 1) (stageEst_put s₀ (k j + i) ω w)) w ∂stdGauss (Site l) ≤
      (1 + δ) * Z i ω + δ * (C * kk * b + ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) +
        C / 0.74 * kk * (B' * b + ((l : ℝ) ^ 2) ^ (-(1 : ℝ)))) := by
  obtain ⟨C, B', hC, hB', hrate⟩ := se_rates C₁ hC₁
  have hC₂ : 1 ≤ max C₁ CY := hC₁.trans (le_max_left _ _)
  obtain ⟨Ag, 𝔪₀, hstep⟩ := src_step (max C₁ CY) Ab B₀ aρ hC₂ hAb hB₀ haρ
  refine ⟨C, B', Ag, 𝔪₀, hC, hB', ?_⟩
  intro 𝔪 h𝔪 l _ kk E 𝔟 b θ m n Ωs _ g ℰ k j q s₀ h𝔪1 hl hl' hE hY hY' hb1 hbk hρ hmesh hk hkn hT
    hs hm hq hkk hθ hθ1 i hi
  have hCY0 : 0 < CY := by linarith
  have hYpos : 0 < m.im := lt_of_lt_of_le (by positivity) hY
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hκ : k j + i < n := by omega
  have hrem : ∀ s, 0 < remVar (1 / 𝔪) s := fun s => mul_pos (by positivity) (Real.exp_pos _)
  obtain ⟨M, hM⟩ := se_bdd (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k j + i + 1))) 𝔪
    (mul_pos (pow_pos hYpos 2) (hrem _)) l kk hkk
  refine ⟨max M (M + θ ^ 2 * kk + C / 0.74 * kk * M), ?_⟩
  intro ω hP hqq hS ρ st PP F Z δ A hgr hst
  have hsym : ∀ ω i, (st ω i).Gᵀ = (st ω i).G := fun ω i =>
    se_G_symm (se_realSym (se_base_sym m j hs ω)) E (1 / 𝔪) m.im _ _
  have hβ : ∀ ω i, 0 ≤ (st ω i).β := fun ω i => mul_nonneg (sq_nonneg _) (hrem _).le
  obtain ⟨hPi, hPt, hPt0, hform⟩ := se_run_inv hθ (hsym ω) (hβ ω) hP hqq hgr i
  change IsOrthProj (PP ω i) at hPi
  change (PP ω i).trace ≤ _ at hPt
  change ∀ v : Fin kk → ℝ, v ⬝ᵥ (srcGram (st ω i) ((q ω).1 * PP ω i) *ᵥ v) ≤ _ at hform
  -- the root at the node
  have hroot0 := se_root_of hYpos hst.1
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
  -- the source at the node
  have hSn := se_src_norm h𝔪0.le hS hPi
  have hkk𝔪 : (kk : ℝ) ≤ 𝔪 := se_kk_le h𝔪0 hCY0 hY hbk rfl hst
  obtain ⟨hv, hlt⟩ := se_time g (1 / 𝔪) hκ
  have hδ : 0 ≤ δ := by simp only [δ]; linarith
  have hst2 : SrcState (st ω i) (max C₁ CY) 1 kk :=
    se_state_mono (by linarith) (le_max_left _ _) hb1 hst
  have hstp := hstep 𝔪 h𝔪 l hl hl' (stageBaseE m.im ℰ ω (j + 1)) E m.im (se_base_sym m j hs ω) hE
    ((one_div_le_one_div_of_le hCY0 (le_max_right _ _)).trans hY)
    (hY'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.log_nonneg h𝔪1)))
    (gridX g (1 / 𝔪) (k j + i) ω) (gridTime g (k j + i)) (gridTime g (k j + i + 1)) ν
    (PathWarm.tsEvent_time_nonneg g _) hlt ((bgm_time_mono g (by omega)).trans hT)
    ((bgm_step_le_mesh g _).trans hmesh) hroot0 kk ((q ω).1 * PP ω i, PP ω i) 𝔪 hkk hkk𝔪 h𝔪0.le
    le_rfl hPi (by rw [Matrix.mul_assoc, hPi.2]) hSn
  rw [← hste, ← hv] at hstp
  obtain ⟨hs1, hs2, hs3⟩ := hstp hst2
  -- the state after the step as a function of the draw
  have hYne : m.im ≠ 0 := hYpos.ne'
  have hput : ∀ w, st (stageEst_put s₀ (k j + i) ω w) (i + 1) =
      baseData (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) (k j + i) ω + Real.sqrt (g.stepVarN (1 / 𝔪) (k j + i)) • w,
          gridTime g (k j + i + 1))
        ((baseStep (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ))
          (gridX g (1 / 𝔪) (k j + i) ω + Real.sqrt (g.stepVarN (1 / 𝔪) (k j + i)) • w,
            gridTime g (k j + i + 1)) ν).getD 0) := fun w => by
    have h := se_st_put E 𝔪 𝔟 ρ m g j s₀ hk hs hm hYne hi hκ ω w
    rw [hν, Option.bind_some] at h
    exact h
  simp only [← hput] at hs2 hs3
  have hqput : ∀ w, q (stageEst_put s₀ (k j + i) ω w) = q ω := fun w =>
    Prod.ext (se_agree s₀ ((hq.mono (gridPast_mono (by omega)) le_rfl).fst) ω w)
      (se_agree s₀ ((hq.mono (gridPast_mono (by omega)) le_rfl).snd) ω w)
  have hstm : ∀ i' ≤ k (j + 1) - k j, Measurable[gridPast (k j + i')] fun ω => (st ω i').G :=
    fun i' hi' => (se_st_meas E 𝔪 𝔟 ρ m g j hk hs hm hi').2.1
  have hPm : Measurable[gridPast (k j + i)] fun ω => PP ω i := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j + i)
    exact se_run_meas _ _ (hq.mono (gridPast_mono (by omega)) le_rfl) i fun i' hi' =>
      (hstm i' (by omega)).mono (gridPast_mono (by omega)) le_rfl
  have hPput : ∀ w, PP (stageEst_put s₀ (k j + i) ω w) i = PP ω i := fun w =>
    se_agree s₀ hPm ω w
  have hPsucc : ∀ w, PP (stageEst_put s₀ (k j + i) ω w) (i + 1) =
      srcDel (1 - θ) (1 + θ) (srcGram (st (stageEst_put s₀ (k j + i) ω w) (i + 1))
        ((q ω).1 * PP ω i)) (PP ω i) := fun w => by
    rw [← hPput w, ← hqput w]
    rfl
  have hpm : Measurable fun w : Site l → ℝ => stageEst_put s₀ (k j + i) ω w :=
    (se_put_meas s₀ (k j + i)).comp (measurable_const.prodMk measurable_id)
  have hGm := ((se_st_meas E 𝔪 𝔟 ρ m g j hk hs hm (show i + 1 ≤ k (j + 1) - k j by omega)).2.1.mono
    (gridPast_le _) le_rfl).comp hpm
  have hνm := ((se_st_meas E 𝔪 𝔟 ρ m g j hk hs hm (show i + 1 ≤ k (j + 1) - k j by omega)).2.2.mono
    (gridPast_le _) le_rfl).comp hpm
  -- the bounds on the freeze set
  have hρY : ((l : ℝ) ^ 2) ^ (-aρ) ≤ 1 / 4 * m.im := by
    have h5 : 1 ≤ CY * m.im := by rwa [div_le_iff₀' hCY0] at hY
    have h7 := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg (sq_nonneg (l : ℝ)) (-aρ))
    have h8 := mul_le_mul_of_nonneg_right hρ hYpos.le
    linarith
  have hbdd : ∀ w ∈ A, srcF (st (stageEst_put s₀ (k j + i) ω w) (i + 1)) ((q ω).1 * PP ω i) ≤ M ∧
      srcH (st (stageEst_put s₀ (k j + i) ω w) (i + 1)) ((q ω).1 * PP ω i, PP ω i) ≤ M := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := se_next (se_base_sym m j hs ω) hYpos hρY
      (fun x => by rw [← hste]; exact (hst.2.1 x).1) (hs1 w hw)
    rw [← hput w] at h1 h2 h3
    have h4 : (st (stageEst_put s₀ (k j + i) ω w) (i + 1)).β =
        m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k j + i + 1)) := rfl
    have h5 : ∀ x z, |((q ω).1 * PP ω i) x z| ≤ 𝔪 := fun x z => se_src_entry h𝔪1 hSn x z
    exact hM (st (stageEst_put s₀ (k j + i) ω w) (i + 1)) ((q ω).1 * PP ω i, PP ω i) h4 h1 h2 h3 h5
      fun x z => se_proj_entry hPi x z
  obtain ⟨hr1, hr2⟩ := hrate l kk (st ω i) ((q ω).1 * PP ω i, PP ω i) b hkk hst hPi
    (by rw [Matrix.mul_assoc, hPi.2])
    (by rw [hste]; exact se_ward (se_base_sym m j hs ω) hYpos hroot0)
    (fun v => (hform v).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have hrank : (q ω).2.trace ≤ kk := by
    rw [← se_rank hP.2]
    exact_mod_cast (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin kk)
  have key := se_node (e := ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) hC.le hkk (hβ ω i) rfl hδ hθ hPi hPt hrank
    hr1 hr2 (A := A) (se_freezeSet_meas _)
    (X := fun w => st (stageEst_put s₀ (k j + i) ω w) (i + 1))
    (se_F_meas (β := m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k j + i + 1))) (fun _ => rfl) hGm hνm
      measurable_const) (se_H_meas hGm measurable_const) (fun w => hsym _ _) (fun w => hβ _ _) hbdd
    hs2 hs3
  simp only [← hPsucc] at key
  simp only [F, Z, hqput]
  exact key

end StageNode

/-! ### The estimate -/

section Main

/-- The failure sum of a stage: the three Markov terms and the tail of the draws add to `p`. -/
private theorem se_sum {p L₀ D f η B' b e cT c₁ CZ Cs : ℝ} {kk : ℕ} (hp : 0 < p) (hkk : 1 ≤ kk)
    (hL : Real.log (3 / (0.985 * p)) / 0.74 ≤ L₀) (hL0 : 0 < L₀) (hD : L₀ ≤ D) (hD' : D ≤ 2 * L₀)
    (hf : 0 < f) (hB' : 0 < B') (hb : b ≤ η) (he0 : 0 ≤ e) (he : e ≤ η) (hbe : b + e ≤ f)
    (hη : 13 * L₀ * (B' + 1) / p * η ≤ f) (hη' : 12 * cT * L₀ / p * η ≤ 1) (hcT : 0 < cT)
    (hc₁ : 0 ≤ c₁) (hCZ : 0 ≤ CZ) (hb0 : 0 ≤ b)
    (hCs : 3 * Real.exp (2 * L₀) * (c₁ + 2 * L₀ * CZ) / p ≤ Cs) (hCs0 : 0 < Cs) :
    (Real.exp (-(0.74 * D)) * f + (B' * b + e) * D) / (0.985 * f) +
      Real.exp D * (c₁ * kk * f + kk * CZ * (b + e) * D) / (Cs * kk * f) + cT * e * D ≤ p := by
  have hk : (0 : ℝ) < kk := by exact_mod_cast hkk
  -- the decay
  have h1 : Real.exp (-(0.74 * D)) ≤ 0.985 * p / 3 := by
    have h2 : Real.log (3 / (0.985 * p)) ≤ 0.74 * D := by
      rw [div_le_iff₀ (by norm_num)] at hL
      nlinarith
    rw [show 0.985 * p / 3 = (3 / (0.985 * p))⁻¹ by rw [inv_div], Real.exp_neg]
    exact inv_anti₀ (by positivity) ((Real.log_le_iff_le_exp (by positivity)).1 h2)
  have hD0 : 0 < D := by linarith
  have h3 : (B' * b + e) * D ≤ 2 * L₀ * ((B' + 1) * η) := by
    have h4 : B' * b + e ≤ (B' + 1) * η := by nlinarith
    have h5 : 0 ≤ B' * b + e := by positivity
    calc _ ≤ ((B' + 1) * η) * (2 * L₀) := mul_le_mul h4 hD' hD0.le (h5.trans h4)
      _ = _ := by ring
  have h6 : 13 * (L₀ * ((B' + 1) * η)) ≤ f * p := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp] at hη
    linarith
  have t1 : (Real.exp (-(0.74 * D)) * f + (B' * b + e) * D) / (0.985 * f) ≤ p / 3 + p / 6 := by
    rw [div_le_iff₀ (by positivity)]
    have h7 := mul_le_mul_of_nonneg_right h1 hf.le
    nlinarith [mul_pos hf hp]
  -- the deletions
  have t2 : Real.exp D * (c₁ * kk * f + kk * CZ * (b + e) * D) / (Cs * kk * f) ≤ p / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h7 : c₁ * kk * f + kk * CZ * (b + e) * D ≤ kk * f * (c₁ + 2 * L₀ * CZ) := by
      have h8 : (b + e) * D ≤ f * (2 * L₀) := mul_le_mul hbe hD' hD0.le hf.le
      have h9 := mul_le_mul_of_nonneg_left h8 (mul_nonneg hk.le hCZ)
      linarith
    have h8 : Real.exp D ≤ Real.exp (2 * L₀) := Real.exp_le_exp.2 hD'
    have h9 : 0 ≤ c₁ + 2 * L₀ * CZ := by positivity
    have h10 := mul_le_mul h8 h7 (by positivity) (Real.exp_pos _).le
    rw [div_le_iff₀ hp] at hCs
    have h11 := mul_le_mul_of_nonneg_right hCs (mul_pos hk hf).le
    linarith
  -- the draws
  have t3 : cT * e * D ≤ p / 6 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp] at hη'
    have h7 : cT * e * D ≤ cT * η * (2 * L₀) :=
      mul_le_mul (mul_le_mul_of_nonneg_left he hcT.le) hD' hD0.le
        (mul_nonneg hcT.le (he0.trans he))
    linarith
  linarith

set_option maxHeartbeats 400000 in
-- the states of the process are unfolded at many places in one context
/-- The estimate of a stage: the stopped recursions of `F` and `ℋ` at the states of the stage, and
the failure sum. -/
private theorem se_estimate : StageEstStmt := by
  intro p hp
  refine ⟨max 1 (Real.log (3 / (0.985 * p)) / 0.74), le_max_left _ _, ?_⟩
  intro C₁ CY Ab B₀ aρ ab L₀ hC₁ hCY hAb hB₀ haρ hab hL
  have hL1 : 1 ≤ L₀ := (le_max_left _ _).trans hL
  have hL2 := (le_max_right _ _).trans hL
  obtain ⟨C, B', Ag₀, m₁, hC, hB', hnode⟩ := se_stage_node C₁ CY Ab B₀ aρ hC₁ hCY hAb hB₀ haρ
  obtain ⟨cT, hcT, htail⟩ := se_tail
  have hAb0 : 0 < Ab := by linarith
  have ha : 0 < min (ab / Ab) 1 := lt_min (by positivity) one_pos
  set a := min (ab / Ab) 1 with haDef
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = C / 0.74 := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  obtain ⟨CZ, hCZ⟩ : ∃ CZ, CZ = C + c₁ * B' + 1 + c₁ := ⟨_, rfl⟩
  have hCZ0 : 0 < CZ := by rw [hCZ]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * CY + 2 + 13 * L₀ * (B' + 1) / p + 12 * cT * L₀ / p := ⟨_, rfl⟩
  have hK1 : 0 < 13 * L₀ * (B' + 1) / p := by positivity
  have hK2 : 0 < 12 * cT * L₀ / p := by positivity
  obtain ⟨m₂, hsize⟩ := se_size (K := K) ha
  refine ⟨max 1 (3 * Real.exp (2 * L₀) * (c₁ + 2 * L₀ * CZ) / p), max 2 Ag₀, max m₁ m₂,
    le_max_left _ _, ?_⟩
  obtain ⟨Cs, hCs⟩ : ∃ Cs, Cs = max 1 (3 * Real.exp (2 * L₀) * (c₁ + 2 * L₀ * CZ) / p) := ⟨_, rfl⟩
  rw [← hCs]
  have hCs0 : 0 < Cs := by rw [hCs]; exact lt_of_lt_of_le one_pos (le_max_left _ _)
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr κ c hΦ hV kk j q f Hist hkk hj hq hf hf' hHist ρ ds hH
  obtain ⟨h𝔟, -, h𝔪𝔟, -, hl, hl', hE, hY, hY', -, hmesh, hk, hkN, -, hkT, hlen⟩ := hfr
  obtain ⟨h𝔪1, hΛ, hKη⟩ := hsize 𝔪 ((le_max_right _ _).trans h𝔪)
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨η, hη⟩ : ∃ η, η = 𝔪 ^ (-a) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact Real.rpow_pos_of_pos h𝔪0 _
  rw [← hη] at hKη
  have hΛ4 : Real.log 𝔪 ^ (-4 : ℤ) ≤ 1 := by
    rw [_root_.zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ hΛ (by norm_num))
  have hf0 : 0 < f := lt_of_lt_of_le (zpow_pos (by linarith) _) hf
  -- the small quantities
  obtain ⟨V, hVdef⟩ : ∃ V, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have hlV : 𝔪 ≤ V := by
    have h1 : 𝔪 ≤ 𝔪 ^ 32 := le_self_pow₀ h𝔪1 (by norm_num)
    have h2 : 𝔪 ≤ (l : ℝ) := h1.trans hl
    rw [hVdef]
    nlinarith
  have hV1 : 1 ≤ V := h𝔪1.trans hlV
  have hV0 : 0 < V := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = V ^ (-(1 : ℝ)) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact Real.rpow_pos_of_pos hV0 _
  have heη : e ≤ η := by
    rw [he, hη]
    calc V ^ (-(1 : ℝ)) ≤ 𝔪 ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_nonpos h𝔪0 hlV (by norm_num)
      _ ≤ 𝔪 ^ (-a) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (neg_le_neg (min_le_right _ _))
  obtain ⟨b, hb⟩ : ∃ b, b = 𝔟 ^ (-ab) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; exact Real.rpow_pos_of_pos h𝔟 _
  have hbη : b ≤ η := by
    rw [hb, hη]
    calc 𝔟 ^ (-ab) = (𝔟 ^ Ab) ^ (-(ab / Ab)) := by
          rw [← Real.rpow_mul h𝔟.le]
          congr 1
          field_simp
      _ ≤ 𝔪 ^ (-(ab / Ab)) := Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪𝔟 (by
          rw [Left.neg_nonpos_iff]; positivity)
      _ ≤ 𝔪 ^ (-a) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (neg_le_neg (min_le_left _ _))
  have hKs : ∀ x, 0 ≤ x → x ≤ K → x * η ≤ Real.log 𝔪 ^ (-4 : ℤ) := fun x _ hx =>
    (mul_le_mul_of_nonneg_right hx hη0.le).trans hKη
  have hK3 := hKs (4 * CY) (by linarith) (by rw [hK]; linarith)
  have hK4 := hKs 2 (by norm_num) (by rw [hK]; linarith)
  have hK5 := hKs _ hK1.le (by rw [hK]; linarith)
  have hK6 := hKs _ hK2.le (by rw [hK]; linarith)
  have hCYb : CY * b ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by linarith
  have hρe : V ^ (-aρ) ≤ e := by
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hρs : CY * V ^ (-aρ) ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left (hρe.trans heη) (show 0 ≤ CY by linarith)
    linarith
  have hmesh1 : g.mesh ≤ V ^ (-Ag₀) := by
    rw [hVdef] at hV1 ⊢
    exact hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_right _ _)))
  have hmesh2 : g.mesh ≤ e * e := by
    have h1 : e * e = V ^ (-(2 : ℝ)) := by
      rw [he, ← Real.rpow_add hV0]
      norm_num
    rw [h1]
    rw [hVdef] at hV1 ⊢
    exact hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _)))
  -- the stage
  have hkj : k (j + 1) ≤ k N := hk.monotone hj
  have hkjn : k (j + 1) ≤ n := hkj.trans hkN
  have hkjj : k j < k (j + 1) := hk (Nat.lt_add_one j)
  obtain ⟨r, hr⟩ : ∃ r, r = k (j + 1) - k j := ⟨_, rfl⟩
  have hkr : k j + r = k (j + 1) := by omega
  set θ := f ^ (1 / 3 : ℝ) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hf0 _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one hf0.le (by linarith) (by norm_num)
  have hθ3 : θ ^ 2 * θ = f := by
    rw [← pow_succ, hθ, ← Real.rpow_natCast, ← Real.rpow_mul hf0.le]
    norm_num
  have hprob := se_grid_prob (ι := Site l) P
  let s₀ : ∀ k, Ωs k := fun k => (nonempty_of_isProbabilityMeasure (P k)).some
  have hsE : ∀ j ω, (stageCorrE' c j ω).IsSymm := fun j ω => stageCorrE'_isSymm c j ω
  have hmE : ∀ j, Measurable[gridPast (k j)] (stageCorrE' c j) := fun j =>
    stageCorrE'_measurable k c hΦ hV j
  have hYne : m.im ≠ 0 := (lt_of_lt_of_le (by positivity) hY).ne'
  let st := stageEst_st E 𝔪 𝔟 ρ m g (stageCorrE' c) k j
  let PP := stageEst_P E 𝔪 𝔟 ρ θ m g (stageCorrE' c) k j q
  have hds : ∀ ω, ∀ i ≤ r, ds ω i = st ω i := fun ω i hi =>
    se_stageDs E 𝔪 𝔟 ρ m g c hk ω (hr ▸ hi)
  let F : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω => srcF (st ω i) ((q ω).1 * PP ω i)
  let Z : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω => stageEst_Z θ c₁ (st ω i) (q ω) (PP ω i)
  let δ : ℕ → ℝ := fun i => gridTime g (k j + i + 1) - gridTime g (k j + i)
  let frz : ℕ → Set (Site l → ℝ) := fun i =>
    gaussFreezeSet (g.stepVarN (1 / 𝔪) (k j + i) ^ (-(1 / 12) : ℝ))
  let St : ℕ → Set (GridSpace (Site l) n Ωs) := fun i => {ω | SrcState (st ω i) C₁ b kk}
  have hδ0 : ∀ i, 0 ≤ δ i := fun i => sub_nonneg.2 (bgm_time_mono g (by omega))
  have hδe : ∀ i, δ i ≤ e * e := fun i => (bgm_step_le_mesh g _).trans hmesh2
  have he1 : e ≤ 1 := by linarith
  have hsum : ∑ i ∈ Finset.range r, δ i = gridTime g (k (j + 1)) - gridTime g (k j) := by
    have h := Finset.sum_range_sub (fun i => gridTime g (k j + i)) r
    simp only [Nat.add_zero, hkr] at h
    exact h
  -- the facts at one node
  have hex : ∀ i, ∃ M : ℝ, i < r → _ := fun i => by
    by_cases hi : i < r
    · obtain ⟨M, hM⟩ := hnode 𝔪 ((le_max_left _ _).trans h𝔪) l kk E 𝔟 b θ m n Ωs g (stageCorrE' c) k
        j q s₀ h𝔪1 hl hl' hE hY hY' hb1 hCYb (hVdef ▸ hρs) (hVdef ▸ hmesh1) hk hkjn
        ((bgm_time_mono g hkj).trans_eq hkT) hsE hmE hq hkk hθ0 hθ1 i (hr ▸ hi)
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose M hM using hex
  -- measurability
  have hqi : ∀ i, Measurable[gridPast (k j + i)] q := fun i =>
    hq.mono (gridPast_mono (by omega)) le_rfl
  have hstm := fun i (hi : i ≤ r) => se_st_meas E 𝔪 𝔟 ρ m g j hk hsE hmE (hr ▸ hi)
  have hPm : ∀ i ≤ r, Measurable[gridPast (k j + i)] fun ω => PP ω i := fun i hi => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j + i)
    exact se_run_meas _ _ (hqi i) i fun i' hi' =>
      (hstm i' (hi'.trans hi)).2.1.mono (gridPast_mono (by omega)) le_rfl
  have hFm : ∀ i ≤ r, Measurable[gridPast (k j + i)] (F i) := fun i hi => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j + i)
    exact se_F_meas (β := m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k j + i))) (fun _ => rfl)
      (hstm i hi).2.1 (hstm i hi).2.2 (se_mul_meas (hqi i).fst (hPm i hi))
  have hZm : ∀ i ≤ r, Measurable[gridPast (k j + i)] (Z i) := fun i hi => by
    have h1 := hFm i hi
    have h2 := hPm i hi
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j + i)
    have htr : ∀ {A : GridSpace (Site l) n Ωs → Matrix (Fin kk) (Fin kk) ℝ}, Measurable A →
        Measurable fun ω => (A ω).trace := fun hA => by
      simp only [trace, diag_apply]
      exact Finset.measurable_sum _ fun i _ => hA.eval_matrix
    exact ((se_H_meas (hstm i hi).2.1 ((se_mul_meas (hqi i).fst h2).prodMk h2)).add
      (((htr (hqi i).snd).sub (htr h2)).const_mul (θ ^ 2))).add (h1.const_mul (c₁ * kk))
  -- the next node reads the draw of its step only
  have hinv : ∀ i < r, ∀ ω, st (stageEst_put s₀ (k j + i) ω (drawAt ω (k j + i))) (i + 1) =
      st ω (i + 1) := fun i hi ω =>
    se_st_inv E 𝔪 𝔟 ρ m g j s₀ hk hsE hmE hYne (hr ▸ hi) (by omega) ω
  have hqput : ∀ i ω w, q (stageEst_put s₀ (k j + i) ω w) = q ω := fun i ω w =>
    Prod.ext (se_agree s₀ (hqi i).fst ω w) (se_agree s₀ (hqi i).snd ω w)
  have hPinv : ∀ i < r, ∀ ω, PP (stageEst_put s₀ (k j + i) ω (drawAt ω (k j + i))) (i + 1) =
      PP ω (i + 1) := fun i hi ω => by
    have h1 : PP (stageEst_put s₀ (k j + i) ω (drawAt ω (k j + i))) i = PP ω i :=
      se_agree s₀ (hPm i hi.le) ω _
    have h2 : ∀ ω, PP ω (i + 1) =
        srcDel (1 - θ) (1 + θ) (srcGram (st ω (i + 1)) ((q ω).1 * PP ω i)) (PP ω i) := fun _ => rfl
    rw [h2, h2, h1, hqput, hinv i hi]
  have hgr0 : ∀ ω ∈ Hist, srcGram (st ω 0) (q ω).1 = (q ω).2 := fun ω hω => by
    rw [← hds ω 0 (Nat.zero_le _)]
    exact (hH ω hω).2.2.1
  have hF00 : ∀ ω ∈ Hist, 0 ≤ F 0 ω ∧ F 0 ω ≤ f := fun ω hω => by
    obtain ⟨h1, h2, -, h4, -⟩ := hH ω hω
    rw [hds ω 0 (Nat.zero_le _)] at h4
    have e0 : F 0 ω = srcF (st ω 0) (q ω).1 := by
      change srcF (st ω 0) ((q ω).1 * (q ω).2) = _
      rw [h2]
    rw [e0]
    exact ⟨se_F_nonneg (mul_nonneg (sq_nonneg _) (mul_pos (by positivity) (Real.exp_pos _)).le) _,
      h4⟩
  have hkk0 : (0 : ℝ) < kk := by exact_mod_cast hkk
  have hZ00 : ∀ ω ∈ Hist, 0 ≤ Z 0 ω ∧ Z 0 ω ≤ c₁ * kk * f := fun ω hω => by
    have e0 : Z 0 ω = c₁ * kk * F 0 ω := by
      have h1 : srcH (st ω 0) ((q ω).1 * (q ω).2, (q ω).2) = 0 := by
        simp only [srcH, (hH ω hω).2.1, hgr0 ω hω, sub_self, Matrix.zero_apply]
        simp
      change srcH (st ω 0) ((q ω).1 * (q ω).2, (q ω).2) + θ ^ 2 * ((q ω).2.trace - (q ω).2.trace) +
        c₁ * kk * F 0 ω = _
      rw [h1]
      ring
    rw [e0]
    exact ⟨mul_nonneg (by positivity) (hF00 ω hω).1,
      mul_le_mul_of_nonneg_left (hF00 ω hω).2 (by positivity)⟩
  have hτ : ∀ i < r, (stdGauss (Site l)).real (frz i)ᶜ ≤ cT * e * δ i := fun i hi => by
    obtain ⟨hv, hlt⟩ := se_time g (1 / 𝔪) (show k j + i < n by omega)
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
    have hVe : V * e = 1 := by
      rw [he, Real.rpow_neg_one]
      exact mul_inv_cancel₀ hV0.ne'
    have h1 : v ^ 2 ≤ (e * e) * δ i := by
      rw [sq]
      exact mul_le_mul (hvδ.trans (hδe i)) hvδ hvpos.le (by positivity)
    calc V * (cT * v ^ 2) ≤ V * (cT * ((e * e) * δ i)) := by gcongr
      _ = (V * e) * (cT * e * δ i) := by ring
      _ = cT * e * δ i := by rw [hVe, one_mul]
  -- the stopped recursion
  have he' : ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) = e := by rw [he, hVdef]
  have hstep : ∀ i < r, ∀ ω ∈ Hist, ω ∈ St i →
      (∀ w ∈ frz i, (0 ≤ F (i + 1) (stageEst_put s₀ (k j + i) ω w) ∧
          F (i + 1) (stageEst_put s₀ (k j + i) ω w) ≤ M i) ∧
        (0 ≤ Z (i + 1) (stageEst_put s₀ (k j + i) ω w) ∧
          Z (i + 1) (stageEst_put s₀ (k j + i) ω w) ≤ M i)) ∧
      ∫ w, (frz i).indicator (fun w => F (i + 1) (stageEst_put s₀ (k j + i) ω w)) w
        ∂stdGauss (Site l) ≤ (1 - 0.74 * δ i) * F i ω + δ i * (B' * b + e) ∧
      ∫ w, (frz i).indicator (fun w => Z (i + 1) (stageEst_put s₀ (k j + i) ω w)) w
        ∂stdGauss (Site l) ≤ (1 + δ i) * Z i ω +
          δ i * (C * kk * b + e + c₁ * kk * (B' * b + e)) := fun i hi ω hω hst => by
    obtain ⟨h1, h2, -, -, h5⟩ := hH ω hω
    have h := hM i hi ω h1 h2 h5 (hgr0 ω hω) hst
    rw [he', ← hc₁] at h
    exact h
  have he₂ : C * kk * b + e + c₁ * kk * (B' * b + e) ≤ kk * CZ * (b + e) := by
    have hk1 : (1 : ℝ) ≤ kk := by exact_mod_cast hkk
    rw [hCZ]
    have h6 : e ≤ kk * e := le_mul_of_one_le_left he0.le hk1
    have h7 : 0 ≤ kk * (C * e) := by positivity
    have h8 : 0 ≤ kk * (c₁ * B' * e) := by positivity
    have h9 : 0 ≤ kk * ((1 + c₁) * b) := by positivity
    linarith
  have hFinv : ∀ i < r, ∀ ω, F (i + 1) (stageEst_put s₀ (k j + i) ω (drawAt ω (k j + i))) =
      F (i + 1) ω := fun i hi ω => by simp only [F, hPinv i hi, hqput, hinv i hi]
  have hZinv : ∀ i < r, ∀ ω, Z (i + 1) (stageEst_put s₀ (k j + i) ω (drawAt ω (k j + i))) =
      Z (i + 1) ω := fun i hi ω => by simp only [Z, hPinv i hi, hqput, hinv i hi]
  have hδs : ∀ i, 0 ≤ δ i ∧ 0.74 * δ i ≤ 1 := fun i => by
    have h1 := hδe i
    have h2 := hδ0 i
    have h3 : e * e ≤ 1 := (mul_le_of_le_one_left he0.le he1).trans he1
    exact ⟨h2, by linarith⟩
  have hfrz : ∀ i, MeasurableSet (frz i) := fun i => se_freezeSet_meas _
  have hsub : ∀ A : Set (GridSpace (Site l) n Ωs),
      A ∩ (Hist ∩ {ω | (∀ i ≤ k (j + 1) - k j, SrcState (ds ω i) C₁ (𝔟 ^ (-ab)) kk) ∧
        ¬ srcTest Cs f (ds ω) (q ω) (k (j + 1) - k j)}) ⊆
      A ∩ {ω | ω ∈ Hist ∧ (∀ i < r, ω ∈ St i) ∧ (0.985 * f < F r ω ∨ Cs * kk * f < Z r ω)} := by
    rintro A ω ⟨hωA, hωH, hω1, hω2⟩
    rw [← hr] at hω1 hω2
    refine ⟨hωA, hωH, fun i hi => ?_, ?_⟩
    · have h1 := hω1 i hi.le
      rw [hds ω i hi.le, ← hb] at h1
      exact h1
    · obtain ⟨h1, h2, -, -, -⟩ := hH ω hωH
      have hPr : srcRun (1 - θ) (1 + θ) (ds ω) (q ω) r = PP ω r :=
        se_run_congr (q ω) _ _ (hds ω) r le_rfl
      have hinvr := se_run_inv (ds := st ω) hθ0
        (fun i => se_G_symm (se_realSym (se_base_sym m j hsE ω)) E (1 / 𝔪) m.im _ _)
        (fun i => mul_nonneg (sq_nonneg _) (mul_pos (by positivity) (Real.exp_pos _)).le) h1 h2
        (hgr0 ω hωH) r
      have hPo : IsOrthProj (PP ω r) := hinvr.1
      simp only [srcTest, ← hθ, hPr, hds ω r le_rfl, not_and_or, not_le] at hω2
      rcases hω2 with h3 | h3
      · exact Or.inl h3
      · refine Or.inr ?_
        rw [se_rank h1.2, se_rank hPo.2] at h3
        have h4 := mul_lt_mul_of_pos_left h3 (pow_pos hθ0 2)
        have h5 : θ ^ 2 * (Cs * kk * θ) = Cs * kk * f := by rw [← hθ3]; ring
        have h6 : 0 ≤ srcH (st ω r) ((q ω).1 * PP ω r, PP ω r) := se_H_nonneg _ _
        have h7 : 0 ≤ c₁ * kk * srcF (st ω r) ((q ω).1 * PP ω r) := mul_nonneg (by positivity)
          (se_F_nonneg (mul_nonneg (sq_nonneg _) (mul_pos (by positivity)
            (Real.exp_pos _)).le) _)
        rw [h5] at h4
        change Cs * kk * f < srcH (st ω r) ((q ω).1 * PP ω r, PP ω r) +
          θ ^ 2 * ((q ω).2.trace - (PP ω r).trace) + c₁ * kk * srcF (st ω r) ((q ω).1 * PP ω r)
        linarith
  clear_value F Z St frz δ
  intro A hA
  have hbound : (gridMeasure P).real (A ∩ {ω | ω ∈ Hist ∧ (∀ i < r, ω ∈ St i) ∧
      (0.985 * f < F r ω ∨ Cs * kk * f < Z r ω)}) ≤ p * (gridMeasure P).real A := by
    refine (se_stopped P s₀ (k₀ := k j) (r := r) (by omega) hHist (X := F) (Z := Z) (frz := frz)
      hfrz (M := M) (δ := δ) (τ := fun i => cT * e * δ i) (St := St) (ρ := 0.74) (e₁ := B' * b + e)
      (e₂ := kk * CZ * (b + e)) (f := f) (z₀ := c₁ * kk * f) (by norm_num) (by positivity)
      (by positivity) hf0.le (by positivity) hδs hFm hZm hF00 hZ00 hFinv hZinv
      (fun i hi ω hω hst => (hstep i hi ω hω hst).1)
      (fun i hi ω hω hst => (hstep i hi ω hω hst).2.1)
      (fun i hi ω hω hst => (hstep i hi ω hω hst).2.2.trans
        (add_le_add_right (mul_le_mul_of_nonneg_left he₂ (hδ0 i)) _))
      hτ hA (a := 0.985 * f) (u := Cs * kk * f) (by positivity) (by positivity)).trans
      (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    rw [← Finset.mul_sum, hsum]
    obtain ⟨hD1, hD2⟩ := hlen j hj
    exact se_sum hp hkk hL2 (by linarith) hD1 hD2 hf0 hB' hbη he0.le heη (by linarith)
      (hK5.trans hf) (hK6.trans hΛ4) hcT hc₁0.le hCZ0.le hb0.le (hCs ▸ le_max_right _ _) hCs0
  refine (measure_mono (hsub A)).trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (measure_ne_top _ A),
    ← ENNReal.ofReal_mul hp.le]
  exact ENNReal.ofReal_le_ofReal hbound

/-- (16.9) [pa:stage] of Proposition 12 [pa:prop] with the two tests, at every rate. -/
theorem stage_estimate : StageEstStmt := by
  exact se_estimate

end Main

end Anderson2D.Stage
