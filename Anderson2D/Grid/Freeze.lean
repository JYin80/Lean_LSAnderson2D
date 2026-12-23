module

public import Anderson2D.Grid.Space
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Analysis.Convex.Function

/-!
# Freezing one step

Given the past at a node, a function of the past and of the next draw has conditional
expectation equal to the Gaussian integral over the draw; and for a convex function, odd
increments and a symmetric set, replacing the increment by zero off the set does not increase
the Gaussian mean.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Classical

noncomputable section

namespace Anderson2D.Grid

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The standard Gaussian law on `ℝ^ι` is a probability measure. -/
private theorem freeze_stdGauss_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- Integration of one independent variable: if `Z` and `G` are independent and `G` has law `γ`,
then `E[H(Z, G)]` is the expectation of `∫ H(Z, w) dγ(w)`, which is integrable. -/
private theorem freeze_indep_integral {Ω δ W : Type*} [MeasurableSpace Ω] [MeasurableSpace δ]
    [MeasurableSpace W] {μ : Measure Ω} [IsProbabilityMeasure μ] {γ : Measure W}
    [IsProbabilityMeasure γ] {Z : Ω → δ} {G : Ω → W} (hZ : Measurable Z) (hG : Measurable G)
    (hind : IndepFun Z G μ) (hlaw : μ.map G = γ) (H : δ × W → ℝ) (hH : Measurable H)
    (hint : Integrable (fun ω => H (Z ω, G ω)) μ) :
    Integrable (fun ω => ∫ w, H (Z ω, w) ∂γ) μ ∧
      ∫ ω, H (Z ω, G ω) ∂μ = ∫ ω, ∫ w, H (Z ω, w) ∂γ ∂μ := by
  have : IsProbabilityMeasure (μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have hZG : Measurable fun ω => (Z ω, G ω) := hZ.prodMk hG
  have hmap : μ.map (fun ω => (Z ω, G ω)) = (μ.map Z).prod γ := by
    rw [← hlaw]
    exact (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hG.aemeasurable).1 hind
  have hHint : Integrable H ((μ.map Z).prod γ) := by
    rw [← hmap]
    exact (integrable_map_measure hH.aestronglyMeasurable hZG.aemeasurable).2 hint
  have hF : StronglyMeasurable fun z => ∫ w, H (z, w) ∂γ :=
    hH.stronglyMeasurable.integral_prod_right'
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable hZ.aemeasurable).1
    hHint.integral_prod_left, ?_⟩
  calc ∫ ω, H (Z ω, G ω) ∂μ
      = ∫ p, H p ∂(μ.map fun ω => (Z ω, G ω)) :=
        (integral_map hZG.aemeasurable hH.aestronglyMeasurable).symm
    _ = ∫ z, ∫ w, H (z, w) ∂γ ∂(μ.map Z) := by rw [hmap, integral_prod H hHint]
    _ = ∫ ω, ∫ w, H (Z ω, w) ∂γ ∂μ := integral_map hZ.aemeasurable hF.aestronglyMeasurable

section Freeze

variable (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]

/-- L4: freezing one step. -/
theorem grid_freeze (k : Fin n) {β : Type*} [MeasurableSpace β]
    (Y : GridSpace ι n Ωs → β) (hY : Measurable[gridPast k] Y)
    (f : β → (ι → ℝ) → ℝ) (hf : Measurable (Function.uncurry f))
    (hint : Integrable (fun ω => f (Y ω) (ω.2.1 k)) (gridMeasure P)) :
    (gridMeasure P)[fun ω => f (Y ω) (ω.2.1 k) | gridPast k] =ᵐ[gridMeasure P]
      fun ω => ∫ w, f (Y ω) w ∂stdGauss ι := by
  have : IsProbabilityMeasure (stdGauss ι) := freeze_stdGauss_prob
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hm := gridPast_le (ι := ι) (n := n) (Ωs := Ωs) k
  set G : GridSpace ι n Ωs → ι → ℝ := fun ω => ω.2.1 k with hGdef
  have hG : Measurable G :=
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hlaw : (gridMeasure P).map G = stdGauss ι :=
    ((measurePreserving_eval (fun _ : Fin n => stdGauss ι) k).comp
      (measurePreserving_fst.comp measurePreserving_snd)).map_eq
  have hfut : MeasurableSpace.comap G inferInstance ≤ gridFuture k :=
    le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le k le_rfl le_rfl))
  have hind : Indep (gridPast k) (MeasurableSpace.comap G inferInstance) (gridMeasure P) :=
    indep_of_indep_of_le_right (gridFuture_indep P k) hfut
  have hFm : StronglyMeasurable[gridPast k] fun ω => ∫ w, f (Y ω) w ∂stdGauss ι :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := stdGauss ι)).comp_measurable hY
  have hYG : IndepFun Y G (gridMeasure P) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind hY.comap_le
  have hFint : Integrable (fun ω => ∫ w, f (Y ω) w ∂stdGauss ι) (gridMeasure P) :=
    (freeze_indep_integral (hY.mono hm le_rfl) hG hYG hlaw (Function.uncurry f) hf hint).1
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hint (fun s _ _ => hFint.integrableOn)
    (fun s hs _ => ?_) hFm.aestronglyMeasurable).symm
  -- The pair of `Y` and the indicator of `s` is measurable for the past.
  set Z : GridSpace ι n Ωs → β × ℝ := fun ω => (Y ω, s.indicator (fun _ => (1 : ℝ)) ω) with hZdef
  have hZ : Measurable[gridPast k] Z := hY.prodMk (measurable_const.indicator hs)
  have hZG : IndepFun Z G (gridMeasure P) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind hZ.comap_le
  set H : (β × ℝ) × (ι → ℝ) → ℝ := fun p => p.1.2 * f p.1.1 p.2 with hHdef
  have hH : Measurable H :=
    (measurable_snd.comp measurable_fst).mul
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hHZ : (fun ω => H (Z ω, G ω)) = s.indicator (fun ω => f (Y ω) (G ω)) := by
    funext ω
    by_cases h : ω ∈ s <;> simp [hHdef, hZdef, h]
  have hin : (fun ω => ∫ w, H (Z ω, w) ∂stdGauss ι) =
      s.indicator (fun ω => ∫ w, f (Y ω) w ∂stdGauss ι) := by
    funext ω
    by_cases h : ω ∈ s <;> simp [hHdef, hZdef, h]
  have key := (freeze_indep_integral (hZ.mono hm le_rfl) hG hZG hlaw H hH
    (hHZ ▸ hint.indicator (hm _ hs))).2
  rw [hHZ, hin, integral_indicator (hm _ hs), integral_indicator (hm _ hs)] at key
  exact key.symm

end Freeze

/-- Symmetric freeze: for convex `φ`, odd `h` and symmetric `S`, replacing `h` by `0` off `S`
does not increase the Gaussian mean of `φ(y + ·)`. -/
theorem gauss_symm_freeze_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (φ : E → ℝ) (hφ : ConvexOn ℝ Set.univ φ)
    (hφc : Continuous φ) (y : E) (h : (ι → ℝ) → E) (hh : Measurable h)
    (hodd : ∀ w, h (-w) = -h w) (S : Set (ι → ℝ)) (hS : MeasurableSet S)
    (hSs : ∀ w, -w ∈ S ↔ w ∈ S) (hint : Integrable (fun w => φ (y + h w)) (stdGauss ι)) :
    ∫ w, φ (y + S.indicator h w) ∂stdGauss ι ≤ ∫ w, φ (y + h w) ∂stdGauss ι := by
  have : IsProbabilityMeasure (stdGauss ι) := freeze_stdGauss_prob
  have hneg : MeasurePreserving (fun w : ι → ℝ => -w) (stdGauss ι) (stdGauss ι) := by
    have h1 : MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    exact measurePreserving_pi _ _ fun _ => h1
  have hemb : MeasurableEmbedding (fun w : ι → ℝ => -w) :=
    (MeasurableEquiv.neg (ι → ℝ)).measurableEmbedding
  have hint' : Integrable (fun w => φ (y + h (-w))) (stdGauss ι) :=
    hneg.integrable_comp_of_integrable hint
  have hL : (fun w => φ (y + S.indicator h w)) =
      S.piecewise (fun w => φ (y + h w)) (fun _ => φ y) := by
    funext w
    by_cases hw : w ∈ S <;> simp [hw]
  have hpre : (fun w : ι → ℝ => -w) ⁻¹' Sᶜ = Sᶜ := by
    ext w
    simp [hSs w]
  have hrefl : ∫ w in Sᶜ, φ (y + h (-w)) ∂stdGauss ι = ∫ w in Sᶜ, φ (y + h w) ∂stdGauss ι := by
    have := hneg.setIntegral_preimage_emb hemb (fun w => φ (y + h w)) Sᶜ
    rwa [hpre] at this
  have hmid : ∀ w, φ y ≤ 2⁻¹ * φ (y + h w) + 2⁻¹ * φ (y + h (-w)) := by
    intro w
    have hhalf : (0 : ℝ) ≤ 2⁻¹ := by norm_num
    have hc := hφ.2 (Set.mem_univ (y + h w)) (Set.mem_univ (y + h (-w))) hhalf hhalf
      (by norm_num)
    have hy : (2⁻¹ : ℝ) • (y + h w) + (2⁻¹ : ℝ) • (y + h (-w)) = y := by
      rw [hodd]; module
    rwa [hy] at hc
  have hoff : ∫ _ in Sᶜ, φ y ∂stdGauss ι ≤ ∫ w in Sᶜ, φ (y + h w) ∂stdGauss ι := by
    calc ∫ _ in Sᶜ, φ y ∂stdGauss ι
        ≤ ∫ w in Sᶜ, (2⁻¹ * φ (y + h w) + 2⁻¹ * φ (y + h (-w))) ∂stdGauss ι :=
          setIntegral_mono (integrable_const _).integrableOn
            ((hint.const_mul _).add (hint'.const_mul _)).integrableOn hmid
      _ = ∫ w in Sᶜ, φ (y + h w) ∂stdGauss ι := by
          rw [integral_add (hint.const_mul _).integrableOn (hint'.const_mul _).integrableOn,
            integral_const_mul, integral_const_mul, hrefl]
          ring
  rw [hL, integral_piecewise hS hint.integrableOn (integrable_const _).integrableOn,
    ← integral_add_compl hS hint]
  exact add_le_add le_rfl hoff

end Anderson2D.Grid
