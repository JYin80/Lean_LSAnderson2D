module

public import AndersonEdge.Count.Averaging
public import AndersonEdge.Count.TorusTally

/-!
# Positivity of the denominators

Both denominators of (2.5) [eq:counts] are positive and finite on the plane and on every torus,
sides one and two included, for every Borel set of positive measure.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AndersonEdge

/-- `ν(J) ≤ 1` for `ν` of (2.4) [eq:intensity]. -/
theorem Space.total_le_one (X : Space) (M : ℝ) (J : Set ℝ) : X.total M J (fun _ => 1) ≤ 1 := by
  cases X with
  | plane =>
    have : IsProbabilityMeasure planeLaw := by unfold planeLaw; infer_instance
    have h : ∀ ω, ∫⁻ _ in J, 1 ∂(planeKernel M ω 0 0).variation ≤ 1 := fun ω => by
      rw [setLIntegral_one, planeKernel_eq]
      exact (measure_mono (Set.subset_univ J)).trans_eq (Anderson2D.spectralKernel_diag M ω 0).1
    exact (lintegral_mono h).trans_eq (by rw [lintegral_one, measure_univ])
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
    change (∫⁻ ω, torusSum (l := l) M J (fun _ _ => 1) ω ∂noiseLaw l) / (l : ℝ≥0∞) ^ 2 ≤ 1
    refine ENNReal.div_le_of_le_mul ?_
    refine (lintegral_mono fun ω => torusSum_le M J (g := fun _ _ => 1) (C := 1)
      (fun _ _ => le_rfl) ω).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one, mul_one, one_mul]

/-- The diagonal spectral measure on the plane is a measurable function of the sample,
(2.18) [main:variation]. -/
private theorem positive_plane_meas (M : ℝ) (x : Plane) :
    Measurable fun ω => (planeKernel M ω x x).variation := by
  simp_rw [planeKernel_eq]
  exact Anderson2D.densityMass_measurable_variation M x

/-- Replacing the potential at one site of a torus by an independent standard Gaussian preserves the
law of the sample, as used with the average (13.1) [eq:S8]. -/
private theorem positive_update {l : ℕ} [NeZero l] (x : Site l) :
    MeasurePreserving (fun p : (Site l → ℝ) × ℝ => Function.update p.1 x p.2)
      ((noiseLaw l).prod (ProbabilityTheory.gaussianReal 0 1)) (noiseLaw l) := by
  have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
  have hm : Measurable fun p : (Site l → ℝ) × ℝ => Function.update p.1 x p.2 :=
    measurable_update'
  refine ⟨hm, (Measure.pi_eq fun t ht => ?_).symm⟩
  have hpre : (fun p : (Site l → ℝ) × ℝ => Function.update p.1 x p.2) ⁻¹' Set.univ.pi t =
      Set.univ.pi (Function.update t x Set.univ) ×ˢ t x := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h x⟩
      by_cases hi : i = x
      · subst hi
        simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = x
      · subst hi
        simpa using h2
      · simpa [Function.update_of_ne hi] using h1 i
  have hprod : ∏ i, ProbabilityTheory.gaussianReal 0 1 (Function.update t x Set.univ i) =
      ∏ i ∈ Finset.univ \ {x}, ProbabilityTheory.gaussianReal 0 1 (t i) := by
    simp_rw [Function.apply_update (fun _ => ProbabilityTheory.gaussianReal 0 1) t x Set.univ,
      measure_univ]
    rw [Finset.prod_update_of_mem (Finset.mem_univ x), one_mul]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht), hpre, Measure.prod_prod]
  unfold noiseLaw
  rw [Measure.pi_pi, hprod,
    Finset.prod_eq_prod_sdiff_singleton_mul (Finset.mem_univ x)]

/-- If replacing one coordinate by an independent standard Gaussian preserves the law and the
integral of `f` over the new value is a fixed nonzero number, then `E f > 0`: positivity from the
average (13.1) [eq:S8]. -/
private theorem positive_average {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {R : Ω × ℝ → Ω}
    (hR : MeasurePreserving R (P.prod (ProbabilityTheory.gaussianReal 0 1)) P) {c : ℝ≥0∞}
    (hc : c ≠ 0) (h : ∀ ω, ∫⁻ s : ℝ, f (R (ω, s)) = c) : 0 < ∫⁻ ω, f ω ∂P := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  rw [lintegral_eq_zero_iff' hf] at h0
  have h1 : ∀ᵐ p ∂P.prod (ProbabilityTheory.gaussianReal 0 1), f (R p) = 0 :=
    hR.quasiMeasurePreserving.ae h0
  obtain ⟨ω, hω⟩ := (Measure.ae_ae_of_ae_prod h1).exists
  have h2 : ∀ᵐ s : ℝ, f (R (ω, s)) = 0 :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hω
  exact hc (by rw [← h ω, lintegral_congr_ae h2, lintegral_zero])

/-- The total mass `√M |J|` of the average (13.1) [eq:S8] is nonzero for `M > 0` and `|J| > 0`. -/
private theorem positive_mass {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hv : 0 < volume J) :
    ENNReal.ofReal (Real.sqrt M) * volume J ≠ 0 :=
  mul_ne_zero (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hM)).ne' hv.ne'

/-- `E μ_xx(J) > 0` at every site of the plane, §13.1 [inw:5]. -/
theorem lintegral_planeKernel_pos {M : ℝ} (hM : 0 < M) (x : Plane) {J : Set ℝ}
    (hJ : MeasurableSet J) (hv : 0 < volume J) :
    0 < ∫⁻ ω, (planeKernel M ω x x).variation J ∂planeLaw := by
  have : IsProbabilityMeasure planeLaw := by unfold planeLaw; infer_instance
  exact positive_average
    ((Measure.measurable_coe hJ).comp (positive_plane_meas M x)).aemeasurable
    (Anderson2D.reset_measurePreserving x) (positive_mass hM hv)
    fun ω => averaging_plane_eq hM ω x hJ

/-- The sum over states of (2.4) [eq:intensity] with the weight `|ψ(x)|² w(e)` is a.e.
measurable. -/
private theorem positive_site_meas {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) {w : ℝ → ℝ≥0∞} (hw : Measurable w) (x : Site l) :
    AEMeasurable (torusSum M J fun e ψ => ‖ψ x‖ₑ ^ 2 * w e) (noiseLaw l) :=
  aemeasurable_torusSum hM hJ
    ((((measurable_pi_apply x).comp measurable_snd).eNorm.pow_const 2).mul
      (hw.comp measurable_fst))
    fun e ψ c hc => by
      have h1 : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
      rw [Pi.smul_apply, smul_eq_mul, eNorm_mul, h1, one_mul]

/-- On a torus `∫_J w dν` of (2.4) [eq:intensity] is the mean of the sum over states with the
weight `|ψ(x)|² w(e)`, by `ν_F(J) = l⁻² E n_J(F)`, §2.1 [sec:intro]. -/
private theorem positive_torus_total {l : ℕ} [NeZero l] (hl : 0 < l) {M : ℝ} (hM : 0 < M)
    {J : Set ℝ} (hJ : MeasurableSet J) {w : ℝ → ℝ≥0∞} (hw : Measurable w) (x : Site l) :
    (Space.torus l hl).total M J w =
      ∫⁻ ω, torusSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * w e) ω ∂noiseLaw l :=
  (lintegral_torusSum_site hM hJ (g := fun e _ => w e) (hw.comp measurable_fst)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) x).symm

/-- `ν(J) > 0` for `ν` of (2.4) [eq:intensity], for every Borel set of positive measure. -/
theorem Space.total_pos (X : Space) {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    (hv : 0 < volume J) : 0 < X.total M J fun _ => 1 := by
  cases X with
  | plane =>
    change 0 < ∫⁻ ω, ∫⁻ _ in J, 1 ∂(planeKernel M ω 0 0).variation ∂planeLaw
    simp_rw [setLIntegral_one]
    exact lintegral_planeKernel_pos hM 0 hJ hv
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
    rw [positive_torus_total hl hM hJ measurable_const 0]
    refine positive_average (positive_site_meas hM hJ measurable_const 0) (positive_update 0)
      (positive_mass hM hv) fun ω => ?_
    simp only [mul_one]
    exact averaging_torus_eq hM ω 0 hJ

/-- `P(n_J > 0) > 0` on every torus, for the second ratio of (2.5) [eq:counts]. -/
theorem noiseLaw_count_pos {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) (hv : 0 < volume J) :
    0 < noiseLaw l {ω | torusSum M J (fun _ _ => 1) ω ≠ 0} := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h := Space.total_pos (.torus l (NeZero.pos l)) hM hJ hv
  have h1 : ∀ᵐ ω ∂noiseLaw l, torusSum (l := l) M J (fun _ _ => 1) ω = 0 := ae_iff.2 h0
  change 0 < (∫⁻ ω, torusSum (l := l) M J (fun _ _ => 1) ω ∂noiseLaw l) / (l : ℝ≥0∞) ^ 2 at h
  rw [lintegral_eq_zero_of_ae_eq_zero h1, ENNReal.zero_div] at h
  exact lt_irrefl 0 h

/-- A mixture of measures on the energies is a measure: if every integral against `κ ω` is a.e.
measurable in `ω`, then `E ∫_J w dκ_ω` is the integral of `w` over `J` against one measure, the
form of `ν` in (2.4) [eq:intensity]. -/
private theorem positive_mixture {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (κ : Ω → Measure ℝ)
    (hκ : ∀ w : ℝ → ℝ≥0∞, Measurable w → AEMeasurable (fun ω => ∫⁻ e, w e ∂κ ω) P) :
    ∃ σ : Measure ℝ, ∀ (J : Set ℝ) (w : ℝ → ℝ≥0∞), MeasurableSet J → Measurable w →
      ∫⁻ ω, ∫⁻ e in J, w e ∂κ ω ∂P = ∫⁻ e in J, w e ∂σ := by
  have hs : ∀ B : Set ℝ, MeasurableSet B → AEMeasurable (fun ω => κ ω B) P := fun B hB => by
    simpa only [lintegral_indicator_one hB] using hκ _ (measurable_one.indicator hB)
  let σ : Measure ℝ := Measure.ofMeasurable (fun B _ => ∫⁻ ω, κ ω B ∂P) (by simp)
    fun f hf hd => by
      simp_rw [measure_iUnion hd hf]
      exact lintegral_tsum fun i => hs _ (hf i)
  have h : ∀ w : ℝ → ℝ≥0∞, Measurable w → ∫⁻ e, w e ∂σ = ∫⁻ ω, ∫⁻ e, w e ∂κ ω ∂P := by
    refine Measurable.ennreal_induction
      (motive := fun w : ℝ → ℝ≥0∞ => ∫⁻ e, w e ∂σ = ∫⁻ ω, ∫⁻ e, w e ∂κ ω ∂P)
      (fun c B hB => ?_) (fun f g _ hf _ ihf ihg => ?_) (fun f hf hm ih => ?_)
    · simp_rw [lintegral_indicator_const hB]
      rw [lintegral_const_mul'' _ (hs _ hB), Measure.ofMeasurable_apply _ hB]
    · simp only [Pi.add_apply]
      simp_rw [lintegral_add_left hf]
      rw [lintegral_add_left' (hκ _ hf), ihf, ihg]
    · simp_rw [lintegral_iSup hf hm]
      rw [lintegral_iSup' (fun n => hκ _ (hf n))
        (ae_of_all _ fun ω a b hab => lintegral_mono (hm hab))]
      exact iSup_congr ih
  refine ⟨σ, fun J w hJ hw => ?_⟩
  simp_rw [← lintegral_indicator hJ]
  exact (h _ (hw.indicator hJ)).symm

/-- `ν` of (2.4) [eq:intensity] is a measure, at most `(2π)^(-1/2) λ⁻¹` times Lebesgue measure by
(13.1) [eq:S8]. -/
private theorem positive_intensity (X : Space) {M : ℝ} (hM : 0 < M) :
    ∃ σ : Measure ℝ, (∀ (J : Set ℝ) (w : ℝ → ℝ≥0∞), MeasurableSet J → Measurable w →
      X.total M J w = ∫⁻ e in J, w e ∂σ) ∧ ∀ B : Set ℝ, MeasurableSet B →
        X.total M B (fun _ => 1) ≤
          ENNReal.ofReal (Real.sqrt (M / (2 * Real.pi))) * volume B := by
  cases X with
  | plane =>
    obtain ⟨σ, hσ⟩ := positive_mixture planeLaw (fun ω => (planeKernel M ω 0 0).variation)
      fun w hw => ((Measure.measurable_lintegral hw).comp (positive_plane_meas M 0)).aemeasurable
    refine ⟨σ, hσ, fun B hB => ?_⟩
    change ∫⁻ ω, ∫⁻ _ in B, 1 ∂(planeKernel M ω 0 0).variation ∂planeLaw ≤ _
    simp_rw [setLIntegral_one]
    exact averaging_plane_mean_le hM 0 hB
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    choose κ _ hsum _ using fun ω => averaging_torusMeasure (l := l) M ω 0
    obtain ⟨σ, hσ⟩ := positive_mixture (noiseLaw l) κ fun w hw => by
      have h : (fun ω => ∫⁻ e, w e ∂κ ω) =
          torusSum M Set.univ fun e ψ => ‖ψ 0‖ₑ ^ 2 * w e :=
        funext fun ω => by rw [hsum ω _ w .univ hw, setLIntegral_univ]
      rw [h]
      exact positive_site_meas hM .univ hw 0
    refine ⟨σ, fun J w hJ hw => ?_, fun B hB => ?_⟩
    · rw [positive_torus_total hl hM hJ hw 0, lintegral_congr fun ω => hsum ω J w hJ hw]
      exact hσ J w hJ hw
    · rw [positive_torus_total hl hM hB measurable_const 0]
      simp only [mul_one]
      exact averaging_torus_mean_le hM 0 hB

/-- `ν` of (2.4) [eq:intensity] has a density, at most `(2π)^(-1/2) λ⁻¹` by (13.1) [eq:S8]. -/
theorem Space.exists_density (X : Space) {M : ℝ} (hM : 0 < M) :
    ∃ ρ : ℝ → ℝ≥0∞, Measurable ρ ∧ (∀ e, ρ e ≤ ENNReal.ofReal (Real.sqrt (M / (2 * Real.pi)))) ∧
      ∀ (J : Set ℝ) (w : ℝ → ℝ≥0∞), MeasurableSet J → Measurable w →
        X.total M J w = ∫⁻ e in J, w e * ρ e := by
  obtain ⟨σ, htot, hle⟩ := positive_intensity X hM
  set c := ENNReal.ofReal (Real.sqrt (M / (2 * Real.pi)))
  have hσ : ∀ B : Set ℝ, MeasurableSet B → σ B = X.total M B fun _ => 1 := fun B hB => by
    rw [htot B _ hB measurable_const, setLIntegral_one]
  have : IsFiniteMeasure σ :=
    ⟨by rw [hσ _ .univ]; exact (X.total_le_one M _).trans_lt ENNReal.one_lt_top⟩
  have hac : σ ≪ volume := Measure.AbsolutelyContinuous.mk fun B hB h0 =>
    nonpos_iff_eq_zero.1 ((hσ B hB).trans_le ((hle B hB).trans_eq (by rw [h0, mul_zero])))
  have hwd : volume.withDensity (σ.rnDeriv volume) = σ :=
    Measure.withDensity_rnDeriv_eq σ volume hac
  have hρ : σ.rnDeriv volume ≤ᵐ[volume] fun _ => c := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun B hB _ => ?_
    rw [setLIntegral_const, ← withDensity_apply _ hB, hwd, hσ B hB]
    exact hle B hB
  refine ⟨fun e => min (σ.rnDeriv volume e) c,
    (Measure.measurable_rnDeriv _ _).min measurable_const, fun e => min_le_right _ _,
    fun J w hJ hw => ?_⟩
  rw [htot J w hJ hw]
  conv_lhs => rw [← hwd]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (Measure.measurable_rnDeriv _ _) hw hJ]
  refine setLIntegral_congr_fun_ae hJ (hρ.mono fun e he _ => ?_)
  have he' : σ.rnDeriv volume e ≤ c := he
  simp only [Pi.mul_apply, min_eq_left he']
  exact mul_comm _ _

end AndersonEdge
