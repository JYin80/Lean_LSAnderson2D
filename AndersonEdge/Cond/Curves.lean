module

public import AndersonEdge.Count.MarkLaw
public import AndersonEdge.Curve.Kernel

/-!
# The conditional law of the mass curve

The conditional sample mean of (2.5) [eq:counts] as a probability measure on the marks,
§70.4 [ss:conditional:4], and the radius against the first level of the curve.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- `Λ` is the law of the mark `Ψ` of the state in the conditional sample mean of
(2.5) [eq:counts]: the mean over the states with energy in `J` of one sample, given that there is
one. -/
def IsCondMark (l : ℕ) [NeZero l] {Y : Type*} [MeasurableSpace Y] (M : ℝ) (J : Set ℝ)
    (Ψ : (Site l → ℂ) → Y) (Λ : Measure Y) : Prop :=
  IsProbabilityMeasure Λ ∧ ∀ H : Y → ℝ≥0∞, Measurable H →
    ∫⁻ ω, torusSum (l := l) M J (fun _ ψ => H (Ψ ψ)) ω /
        torusSum (l := l) M J (fun _ _ => 1) ω ∂noiseLaw l =
      noiseLaw l {ω | torusSum (l := l) M J (fun _ _ => 1) ω ≠ 0} * ∫⁻ y, H y ∂Λ

/-- A mixture of measures is a measure: if every integral against `μ ω` is a.e. measurable in `ω`,
one measure has as integrals the means of the integrals against `μ ω`. It gives the measure behind
the conditional sample mean of (2.5) [eq:counts]. -/
private theorem curves_mixture {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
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

/-- Almost every sample has one measure on the marks that gives the sum over states of
(2.4) [eq:intensity] for all functions at once. -/
private theorem curves_states {Y : Type*} [MeasurableSpace Y] {M : ℝ} (hM : 0 < M) (J : Set ℝ)
    {Ψ : (Site l → ℂ) → Y} (hph : ∀ ψ (c : ℂ), ‖c‖ = 1 → Ψ (c • ψ) = Ψ ψ) :
    ∃ μ : (Site l → ℝ) → Measure Y, ∀ᵐ ω ∂noiseLaw l, ∀ H : Y → ℝ≥0∞, Measurable H →
      torusSum M J (fun _ ψ => H (Ψ ψ)) ω = ∫⁻ y, H y ∂μ ω := by
  classical
  have key : ∀ ω : Site l → ℝ, ∃ μ : Measure Y, (∃ v U, Anderson2D.simpleFrame M ω v U) →
      ∀ H : Y → ℝ≥0∞, Measurable H → torusSum M J (fun _ ψ => H (Ψ ψ)) ω = ∫⁻ y, H y ∂μ := by
    intro ω
    by_cases h : ∃ v U, Anderson2D.simpleFrame M ω v U
    swap
    · exact ⟨0, fun h' => absurd h' h⟩
    obtain ⟨v, U, hvU⟩ := h
    refine ⟨∑ j, if v j ∈ J then Measure.dirac (Ψ fun x => U x j) else 0, fun _ H hH => ?_⟩
    rw [torusSum_eq_frame hvU J (g := fun _ ψ => H (Ψ ψ)) (fun _ ψ c hc => by rw [hph ψ c hc]),
      lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [lintegral_dirac' _ hH]
    · rw [lintegral_zero_measure]
  choose μ hμ using key
  refine ⟨μ, ?_⟩
  filter_upwards [Anderson2D.ae_exists_simpleFrame hM] with ω hω using hμ ω hω

/-- A sum over states of a Borel function of a phase-invariant Borel mark is measurable in the
sample, for the sums of (2.4) [eq:intensity]. -/
private theorem curves_meas {Y : Type*} [MeasurableSpace Y] {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) {Ψ : (Site l → ℂ) → Y} (hΨ : Measurable Ψ)
    (hph : ∀ ψ (c : ℂ), ‖c‖ = 1 → Ψ (c • ψ) = Ψ ψ) {H : Y → ℝ≥0∞} (hH : Measurable H) :
    AEMeasurable (torusSum (l := l) M J fun _ ψ => H (Ψ ψ)) (noiseLaw l) :=
  aemeasurable_torusSum hM hJ (g := fun _ ψ => H (Ψ ψ)) (hH.comp (hΨ.comp measurable_snd))
    fun _ ψ c hc => by rw [hph ψ c hc]

/-- The number of states with energy in `J` is finite, the denominator of (2.5) [eq:counts]. -/
private theorem curves_count_ne_top (M : ℝ) (J : Set ℝ) (ω : Site l → ℝ) :
    torusSum (l := l) M J (fun _ _ => 1) ω ≠ ∞ :=
  ne_top_of_le_ne_top (by simp)
    (torusSum_le M J (g := fun _ _ => 1) (C := 1) (fun _ _ => le_rfl) ω)

/-- **The conditional law of a mark**, §70.4 [ss:conditional:4]: for every Borel mark of the state
that does not depend on the phase, the conditional sample mean of (2.5) [eq:counts] is the integral
against one probability measure. -/
theorem exists_condMark {Y : Type*} [MeasurableSpace Y] {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) (hv : 0 < volume J) {Ψ : (Site l → ℂ) → Y} (hΨ : Measurable Ψ)
    (hph : ∀ ψ (c : ℂ), ‖c‖ = 1 → Ψ (c • ψ) = Ψ ψ) :
    ∃ Λ : Measure Y, IsCondMark l M J Ψ Λ := by
  have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
  obtain ⟨μ, hμ⟩ := curves_states (l := l) hM J hph
  set n := torusSum (l := l) M J fun _ _ => 1 with hn
  have hnm : AEMeasurable n (noiseLaw l) := curves_meas hM hJ hΨ hph (H := fun _ => 1)
    measurable_const
  have hm : ∀ {H : Y → ℝ≥0∞}, Measurable H →
      AEMeasurable (fun ω => torusSum M J (fun _ ψ => H (Ψ ψ)) ω / n ω) (noiseLaw l) :=
    fun hH => (curves_meas hM hJ hΨ hph hH).div hnm
  have e : ∀ {H : Y → ℝ≥0∞}, Measurable H → ∀ᵐ ω ∂noiseLaw l,
      torusSum M J (fun _ ψ => H (Ψ ψ)) ω / n ω = ∫⁻ y, H y ∂((n ω)⁻¹ • μ ω) := fun hH =>
    hμ.mono fun ω h => by
      rw [lintegral_smul_measure, h _ hH, smul_eq_mul, ENNReal.div_eq_inv_mul]
  obtain ⟨Λ, hΛ⟩ := curves_mixture (noiseLaw l) (fun ω => (n ω)⁻¹ • μ ω) fun H hH =>
    (hm hH).congr (e hH)
  have hid : ∀ {H : Y → ℝ≥0∞}, Measurable H →
      ∫⁻ ω, torusSum M J (fun _ ψ => H (Ψ ψ)) ω / n ω ∂noiseLaw l = ∫⁻ y, H y ∂Λ := fun hH =>
    (lintegral_congr_ae (e hH)).trans (hΛ _ hH).symm
  have hp0 : noiseLaw l {ω | n ω ≠ 0} ≠ 0 := (noiseLaw_count_pos hM hJ hv).ne'
  have hp1 : noiseLaw l {ω | n ω ≠ 0} ≠ ∞ := measure_ne_top _ _
  have mass : Λ Set.univ = noiseLaw l {ω | n ω ≠ 0} := by
    have h1 : ∀ ω, n ω / n ω = {ω | n ω ≠ 0}.indicator 1 ω := fun ω => by
      by_cases h0 : n ω = 0
      · rw [Set.indicator_of_notMem (fun h => absurd h0 h), h0, ENNReal.zero_div]
      · rw [Set.indicator_of_mem (by exact h0),
          ENNReal.div_self h0 (curves_count_ne_top M J ω), Pi.one_apply]
    rw [← lintegral_one, ← hid (H := fun _ => 1) measurable_const]
    refine (lintegral_congr h1).trans (lintegral_indicator_one₀ ?_)
    exact hnm.nullMeasurableSet_preimage (measurableSet_singleton 0).compl
  refine ⟨(noiseLaw l {ω | n ω ≠ 0})⁻¹ • Λ, ⟨?_⟩, fun H hH => ?_⟩
  · rw [smul_apply, smul_eq_mul, mass, ENNReal.inv_mul_cancel hp0 hp1]
  · rw [hid hH, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hp0 hp1,
      one_mul]

/-- The conditional law of a mark, §70.4 [ss:conditional:4], is unique. -/
private theorem curves_unique {Y : Type*} [MeasurableSpace Y] {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) (hv : 0 < volume J) {Ψ : (Site l → ℂ) → Y} {Λ Λ' : Measure Y}
    (h : IsCondMark l M J Ψ Λ) (h' : IsCondMark l M J Ψ Λ') : Λ = Λ' := by
  have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
  ext S hS
  have e := (h.2 _ (measurable_one.indicator hS)).symm.trans (h'.2 _ (measurable_one.indicator hS))
  rw [lintegral_indicator_one hS, lintegral_indicator_one hS] at e
  exact (ENNReal.mul_right_inj (noiseLaw_count_pos hM hJ hv).ne' (measure_ne_top _ _)).1 e

/-- The mean of a bounded real function under the conditional law of a mark, with the positive and
the negative part of the function as in Theorem 2 [th:law]. -/
theorem condMark_integral {Y : Type*} [MeasurableSpace Y] {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) (hv : 0 < volume J) {Ψ : (Site l → ℂ) → Y} {Λ : Measure Y}
    (h : IsCondMark l M J Ψ Λ) {G : Y → ℝ} (hG : Measurable G) (hb : ∀ y, |G y| ≤ 1) :
    ∫ y, G y ∂Λ = ((∫⁻ ω, torusSum (l := l) M J (fun _ ψ => ENNReal.ofReal (G (Ψ ψ))) ω /
        torusSum (l := l) M J (fun _ _ => 1) ω ∂noiseLaw l).toReal -
      (∫⁻ ω, torusSum (l := l) M J (fun _ ψ => ENNReal.ofReal (-G (Ψ ψ))) ω /
        torusSum (l := l) M J (fun _ _ => 1) ω ∂noiseLaw l).toReal) /
      (noiseLaw l {ω | torusSum (l := l) M J (fun _ _ => 1) ω ≠ 0}).toReal := by
  have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
  have := h.1
  have hP : (noiseLaw l {ω | torusSum (l := l) M J (fun _ _ => 1) ω ≠ 0}).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨(noiseLaw_count_pos hM hJ hv).ne', measure_ne_top _ _⟩
  rw [h.2 (fun y => ENNReal.ofReal (G y)) hG.ennreal_ofReal,
    h.2 (fun y => ENNReal.ofReal (-G y)) hG.neg.ennreal_ofReal, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ← mul_sub, mul_div_cancel_left₀ _ hP,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (Integrable.of_bound hG.aestronglyMeasurable 1 (ae_of_all _ hb))]

/-- **The conditional mean of the radius from the conditional law of the curve**,
§70.4 [ss:conditional:4]: the radius `h r` and the first level of the curve differ by at most
`2 h`. -/
theorem condMean_curve {M h : ℝ} (hM : 0 < M) (hh : 0 < h) {J : Set ℝ} (hJ : MeasurableSet J)
    (hv : 0 < volume J) {Λ : Measure Curve} (hΛ : IsCondMark l M J (torusCurve h) Λ) {φ : ℝ → ℝ}
    (hφ : ∀ x, |φ x| ≤ 1) (hφ' : LipschitzWith 1 φ) :
    |condMean l M J (fun r => φ (h * r)) - ∫ F, φ F.hit ∂Λ| ≤ 2 * h := by
  have hc : ∀ (ψ : Site l → ℂ) (c : ℂ), ‖c‖ = 1 → torusCurve h (c • ψ) = torusCurve h ψ :=
    fun ψ c hc => torusCurve_congr h fun x => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
  have hΨ : Measurable fun ψ : Site l → ℂ => (torusCurve h ψ, torusRadius ψ) :=
    (measurable_torusCurve hh).prodMk measurable_torusRadius
  obtain ⟨Λ', h'⟩ := exists_condMark hM hJ hv hΨ fun ψ c h1 => by
    rw [hc ψ c h1, torusRadius_smul ψ h1]
  have := h'.1
  have e1 : Λ = Λ'.map Prod.fst := by
    refine curves_unique hM hJ hv hΛ ⟨inferInstance,
      fun H hH => ?_⟩
    rw [lintegral_map hH measurable_fst]
    exact h'.2 _ (hH.comp measurable_fst)
  have m1 : Measurable fun y : Curve × ℕ => φ (h * y.2) :=
    (measurable_of_countable fun r : ℕ => φ (h * r)).comp measurable_snd
  have m2 : Measurable fun y : Curve × ℕ => φ y.1.hit :=
    hφ'.continuous.measurable.comp (measurable_curve_hit.comp measurable_fst)
  have e2 : condMean l M J (fun r => φ (h * r)) = ∫ y, φ (h * y.2) ∂Λ' :=
    (condMark_integral hM hJ hv h' m1 fun _ => hφ _).symm
  have e3 : ∫ F, φ F.hit ∂Λ = ∫ y, φ y.1.hit ∂Λ' := by
    rw [e1]
    exact integral_map measurable_fst.aemeasurable
      (hφ'.continuous.measurable.comp measurable_curve_hit).aestronglyMeasurable
  have mB : MeasurableSet {y : Curve × ℕ | |h * y.2 - y.1.hit| ≤ 2 * h} := by
    refine measurableSet_le (continuous_abs.measurable.comp (Measurable.sub ?_ ?_))
      measurable_const
    · exact (measurable_of_countable fun r : ℕ => h * (r : ℝ)).comp measurable_snd
    · exact measurable_curve_hit.comp measurable_fst
  have near : ∀ᵐ y ∂Λ', |h * y.2 - y.1.hit| ≤ 2 * h := by
    have h2 := h'.2 _ (measurable_one.indicator mB.compl)
    have h3 : ∀ ω, torusSum (l := l) M J (fun _ ψ => {y : Curve × ℕ | |h * y.2 - y.1.hit| ≤
        2 * h}ᶜ.indicator (1 : Curve × ℕ → ℝ≥0∞) (torusCurve h ψ, torusRadius ψ)) ω = 0 := by
      intro ω
      simp only [torusSum, tsum_eq_zero_iff, ENNReal.iSup_eq_zero]
      intro e ψ hψ
      obtain ⟨a1, a2⟩ := torusCurve_hit hh hψ.2.2
      have near : |h * (torusRadius ψ : ℝ) - (torusCurve h ψ).hit| ≤ 2 * h :=
        abs_le.2 ⟨by linarith, by linarith⟩
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 near) _
    simp only [h3, ENNReal.zero_div, lintegral_zero, lintegral_indicator_one mB.compl] at h2
    rcases mul_eq_zero.1 h2.symm with h4 | h4
    · exact absurd h4 (noiseLaw_count_pos hM hJ hv).ne'
    · exact ae_iff.2 h4
  have i1 : Integrable (fun y : Curve × ℕ => φ (h * y.2)) Λ' :=
    Integrable.of_bound m1.aestronglyMeasurable 1 (ae_of_all _ fun _ => hφ _)
  have i2 : Integrable (fun y : Curve × ℕ => φ y.1.hit) Λ' :=
    Integrable.of_bound m2.aestronglyMeasurable 1 (ae_of_all _ fun _ => hφ _)
  rw [e2, e3, ← integral_sub i1 i2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 2 * h) (near.mono fun y hy => ?_)).trans_eq
    (by rw [probReal_univ, mul_one])
  have := hφ'.dist_le_mul (h * y.2) y.1.hit
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at this
  exact this.trans hy

end AndersonEdge
