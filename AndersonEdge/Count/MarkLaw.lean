module

public import AndersonEdge.Count.Tail

/-!
# The laws of the energy and the radius

The intensity of a mark and the conditional sample mean of (2.5) [eq:counts] are integrals against
two measures on pairs (energy, radius). So the means of real marks are integrals, and a mark may be
replaced by a close one outside a rare event.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AndersonEdge

/-- A mixture of measures is a measure: if every integral against `μ ω` is a.e. measurable in `ω`,
one measure has as integrals the means of the integrals against `μ ω`. It gives the measures behind
(2.4) [eq:intensity] and (2.5) [eq:counts]. -/
private theorem markLaw_mixture {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) (μ : Ω → Measure β)
    (h : ∀ f : β → ℝ≥0∞, Measurable f → AEMeasurable (fun ω => ∫⁻ x, f x ∂μ ω) P) :
    ∃ Λ : Measure β, ∀ f : β → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂Λ = ∫⁻ ω, ∫⁻ x, f x ∂μ ω ∂P := by
  have hs : ∀ s : Set β, MeasurableSet s → AEMeasurable (fun ω => μ ω s) P := fun s hs => by
    simpa only [lintegral_indicator_one hs] using h (s.indicator 1) (measurable_one.indicator hs)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Measure β, ∀ s, MeasurableSet s → Λ s = ∫⁻ ω, μ ω s ∂P :=
    ⟨Measure.ofMeasurable (fun s _ => ∫⁻ ω, μ ω s ∂P) (by simp) fun s hm hd => by
      simp only [measure_iUnion hd hm]
      exact lintegral_tsum fun i => hs _ (hm i), fun s hs => Measure.ofMeasurable_apply s hs⟩
  refine ⟨Λ, fun f hf => Measurable.ennreal_induction
    (motive := fun f => ∫⁻ x, f x ∂Λ = ∫⁻ ω, ∫⁻ x, f x ∂μ ω ∂P) ?_ ?_ ?_ hf⟩
  · intro c s hm
    simp only [lintegral_indicator_const hm]
    rw [lintegral_const_mul'' _ (hs s hm), hΛ s hm]
  · intro f g _ hf _ ihf ihg
    simp only [Pi.add_apply, lintegral_add_left hf]
    rw [lintegral_add_left' (h f hf), ihf, ihg]
  · intro f hf hmono ih
    simp only [lintegral_iSup hf hmono]
    rw [lintegral_iSup' (fun n => h _ (hf n))
      (ae_of_all _ fun ω _ _ hnk => lintegral_mono (hmono hnk))]
    simp only [ih]

/-- Almost every sample on a torus has one measure on pairs (energy, radius) that gives the sum
over states of (2.4) [eq:intensity] for all marks at once. -/
private theorem markLaw_torus_states {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) (J : Set ℝ) :
    ∃ μ : (Site l → ℝ) → Measure (ℝ × ℕ), ∀ᵐ ω ∂noiseLaw l, ∀ m : ℝ → ℕ → ℝ≥0∞,
      torusSum M J (fun e ψ => m e (torusRadius ψ)) ω = ∫⁻ p, m p.1 p.2 ∂μ ω := by
  classical
  have key : ∀ ω : Site l → ℝ, ∃ μ : Measure (ℝ × ℕ), (∃ v U, simpleFrame M ω v U) →
      ∀ m : ℝ → ℕ → ℝ≥0∞,
        torusSum M J (fun e ψ => m e (torusRadius ψ)) ω = ∫⁻ p, m p.1 p.2 ∂μ := by
    intro ω
    by_cases h : ∃ v U, simpleFrame M ω v U
    swap
    · exact ⟨0, fun h' => absurd h' h⟩
    obtain ⟨v, U, hvU⟩ := h
    refine ⟨∑ j, if v j ∈ J then Measure.dirac (v j, torusRadius fun x => U x j) else 0,
      fun _ m => ?_⟩
    rw [torusSum_eq_frame hvU J (g := fun e ψ => m e (torusRadius ψ))
      (fun e ψ c hc => by rw [torusRadius_smul ψ hc]), lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [lintegral_dirac]
    · rw [lintegral_zero_measure]
  choose μ hμ using key
  refine ⟨μ, ?_⟩
  filter_upwards [Anderson2D.ae_exists_simpleFrame hM] with ω hω using hμ ω hω

/-- The integral over `J` of a mark at the atoms of a finite measure on energies is the integral
against one measure on pairs (energy, radius), for the sums over states of (2.4) [eq:intensity]. -/
private theorem markLaw_lintegral_atoms (ν : Measure ℝ) [IsFiniteMeasure ν] (J : Set ℝ)
    {r : ℝ → ℕ} (hr : Measurable r) {m : ℝ → ℕ → ℝ≥0∞}
    (hm : Measurable fun p : ℝ × ℕ => m p.1 p.2) :
    ∫⁻ e in J, (if ν {e} = 0 then 0 else m e (r e)) ∂ν =
      ∫⁻ p, m p.1 p.2 ∂((ν.restrict J).restrict {e | ν {e} ≠ 0}).map fun e => (e, r e) := by
  have hD : MeasurableSet {e : ℝ | ν {e} ≠ 0} := by
    have := Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id
    exact (by simpa [pos_iff_ne_zero] using this : {e : ℝ | ν {e} ≠ 0}.Countable).measurableSet
  rw [lintegral_map (g := fun e => (e, r e)) hm (measurable_id.prodMk hr),
    ← lintegral_indicator hD]
  refine lintegral_congr fun e => ?_
  by_cases h0 : ν {e} = 0
  · rw [ite_eq_left h0, Set.indicator_of_notMem fun h => absurd h0 h]
  · rw [ite_eq_right h0, Set.indicator_of_mem (by exact h0)]

/-- On the plane there is one measure on pairs (energy, radius) for each sample such that, for each
mark, the sum over states of (2.4) [eq:intensity] is almost surely the integral against it. -/
private theorem markLaw_plane_states {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J) :
    ∃ μ : (Plane → ℝ) → Measure (ℝ × ℕ), ∀ m : ℝ → ℕ → ℝ≥0∞, (∀ r, Measurable fun e => m e r) →
      ∀ᵐ ω ∂planeLaw, planeSum M J (fun e ψ => ‖ψ 0‖ₑ ^ 2 * m e (planeRadius ψ)) ω =
        ∫⁻ p, m p.1 p.2 ∂μ ω := by
  refine ⟨fun ω => (((planeKernel M ω 0 0).variation.restrict J).restrict
    {e | (planeKernel M ω 0 0).variation {e} ≠ 0}).map
      fun e => (e, planeRadius (atomVec M ω 0 e)), fun m hm => ?_⟩
  have hm' : Measurable fun p : ℝ × ℕ => m p.1 p.2 := measurable_from_prod_countable_left hm
  filter_upwards [planeSum_eq_lintegral hM 0 hJ (g := fun e ψ => m e (planeRadius ψ))
    (hm'.comp (measurable_fst.prodMk (measurable_planeRadius.comp measurable_snd)))
    fun e ψ c hc => by simp only [planeRadius_smul ψ hc]] with ω hω
  have : IsFiniteMeasure (planeKernel M ω 0 0).variation :=
    Anderson2D.ComplexMeasure.isFiniteMeasure_variation _
  have h1 : Measurable fun e : ℝ => ((ω, e) : (Plane → ℝ) × ℝ) := measurable_prodMk_left
  have h2 := (measurable_atomVec M 0).comp h1
  have hr : Measurable fun e => planeRadius (atomVec M ω 0 e) := measurable_planeRadius.comp h2
  exact hω.trans (markLaw_lintegral_atoms (planeKernel M ω 0 0).variation J hr hm')

/-- A mark that vanishes on `J` has sum zero on a torus, (2.4) [eq:intensity]. -/
private theorem markLaw_torusSum_eq_zero {l : ℕ} [NeZero l] {M : ℝ} {J : Set ℝ}
    {g : ℝ → (Site l → ℂ) → ℝ≥0∞} (h : ∀ e ∈ J, ∀ ψ, g e ψ = 0) (ω : Site l → ℝ) :
    torusSum M J g ω = 0 := by
  simp only [torusSum, tsum_eq_zero_iff, ENNReal.iSup_eq_zero]
  exact fun e ψ hψ => h e hψ.1 ψ

/-- A mark that vanishes on `J` has intensity zero, (2.4) [eq:intensity]. -/
private theorem markLaw_intensity_eq_zero (X : Space) {M : ℝ} {J : Set ℝ} {m : ℝ → ℕ → ℝ≥0∞}
    (h : ∀ e ∈ J, ∀ r, m e r = 0) : X.intensity M J m = 0 := by
  cases X with
  | plane =>
    have h0 : ∀ ω, planeSum M J (fun e ψ => ‖ψ 0‖ₑ ^ 2 * m e (planeRadius ψ)) ω = 0 := fun ω => by
      simp only [planeSum, tsum_eq_zero_iff, ENNReal.iSup_eq_zero]
      exact fun e ψ hψ => by rw [h e hψ.1, mul_zero]
    simp only [Space.intensity, h0, lintegral_zero]
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    simp only [Space.intensity, markLaw_torusSum_eq_zero (g := fun e ψ => m e (torusRadius ψ))
      (fun e he _ => h e he _), lintegral_zero, ENNReal.zero_div]

/-- The intensity (2.4) [eq:intensity] of a mark is its integral against a measure on pairs
(energy, radius), of mass at most `ν(J)`. -/
theorem Space.exists_markLaw (X : Space) {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J) :
    ∃ Λ : Measure (ℝ × ℕ), Λ Set.univ ≤ X.total M J (fun _ => 1) ∧ Λ {p | p.1 ∉ J} = 0 ∧
      ∀ m : ℝ → ℕ → ℝ≥0∞, (∀ r, Measurable fun e => m e r) →
        X.intensity M J m = ∫⁻ p, m p.1 p.2 ∂Λ := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Measure (ℝ × ℕ), ∀ m : ℝ → ℕ → ℝ≥0∞,
      (∀ r, Measurable fun e => m e r) → X.intensity M J m = ∫⁻ p, m p.1 p.2 ∂Λ := by
    have hsec : ∀ f : ℝ × ℕ → ℝ≥0∞, Measurable f → ∀ r, Measurable fun e => f (e, r) :=
      fun f hf r => hf.comp measurable_prodMk_right
    cases X with
    | plane =>
      obtain ⟨μ, hμ⟩ := markLaw_plane_states hM hJ
      obtain ⟨Λ, hΛ⟩ := markLaw_mixture planeLaw μ fun f hf =>
        (Space.plane.meas hM hJ (m := fun e r => f (e, r)) (hsec f hf)).1.congr
          (hμ _ (hsec f hf))
      exact ⟨Λ, fun m hm => (lintegral_congr_ae (hμ m hm)).trans
        (hΛ _ (measurable_from_prod_countable_left hm)).symm⟩
    | torus l hl =>
      have : NeZero l := ⟨hl.ne'⟩
      obtain ⟨μ, hμ⟩ := markLaw_torus_states (l := l) hM J
      obtain ⟨Λ, hΛ⟩ := markLaw_mixture (noiseLaw l) μ fun f hf =>
        ((Space.torus l hl).meas hM hJ (m := fun e r => f (e, r)) (hsec f hf)).1.congr
          (hμ.mono fun ω h => h fun e r => f (e, r))
      refine ⟨((l : ℝ≥0∞) ^ 2)⁻¹ • Λ, fun m hm => ?_⟩
      rw [lintegral_smul_measure, hΛ _ (measurable_from_prod_countable_left hm), smul_eq_mul,
        ← ENNReal.div_eq_inv_mul]
      exact congrArg (· / (l : ℝ≥0∞) ^ 2) (lintegral_congr_ae (hμ.mono fun ω h => h m))
  refine ⟨Λ, ?_, ?_, hΛ⟩
  · have h := hΛ (fun _ _ => 1) fun _ => measurable_const
    rw [lintegral_one] at h
    exact h ▸ X.intensity_le_total hM hJ (w := fun _ => 1) measurable_const
  · have hS : MeasurableSet {p : ℝ × ℕ | p.1 ∉ J} := (hJ.preimage measurable_fst).compl
    rw [← lintegral_indicator_one hS,
      ← hΛ (fun e r => {p : ℝ × ℕ | p.1 ∉ J}.indicator 1 (e, r))
        fun r => (measurable_one.indicator hS).comp measurable_prodMk_right]
    exact markLaw_intensity_eq_zero X fun e he r =>
      Set.indicator_of_notMem (fun h : e ∉ J => h he) _

end AndersonEdge
