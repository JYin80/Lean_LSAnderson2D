module

public import AndersonEdge.Remesh.Test
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Mixtures of measures over a window

The normalized integral over a set of energies of a family of finite measures,
§70.4 [ss:conditional:4]: its integrals, and the bounds that pass from the family to the mixture.
Each bound is relative to a lower bound `z` of the masses, so the length of the window cancels.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {X : Type*} [MeasurableSpace X]

/-- The integral over `I` of the measures `κ_v`, divided by its mass, §70.4 [ss:conditional:4]. -/
def mixLaw (κ : ℝ → Measure X) (I : Set ℝ) : Measure X :=
  (∫⁻ v in I, κ v Set.univ)⁻¹ • Measure.bind (volume.restrict I) κ

/-- A Borel family of measures on a Borel set `I` of positive finite length, with masses between
`z > 0` and `m` on `I`, §70.4 [ss:conditional:4]. -/
structure MixRange (κ : ℝ → Measure X) (I : Set ℝ) (z m : ℝ) : Prop where
  /-- The family is Borel. -/
  meas : Measurable κ
  /-- The window is a Borel set. -/
  set : MeasurableSet I
  /-- The window has positive length. -/
  pos : 0 < volume I
  /-- The window has finite length. -/
  fin : volume I ≠ ∞
  /-- The lower bound is positive. -/
  low_pos : 0 < z
  /-- The masses are at least `z`. -/
  low : ∀ v ∈ I, ENNReal.ofReal z ≤ κ v Set.univ
  /-- The masses are at most `m`. -/
  high : ∀ v ∈ I, κ v Set.univ ≤ ENNReal.ofReal m

/-- The mixture of a nonnegative Borel function, §70.4 [ss:conditional:4]. -/
theorem mixLaw_lintegral {κ : ℝ → Measure X} (hκ : Measurable κ) (I : Set ℝ) {H : X → ℝ≥0∞}
    (hH : Measurable H) : ∫⁻ x, H x ∂mixLaw κ I =
      (∫⁻ v in I, ∫⁻ x, H x ∂κ v) / ∫⁻ v in I, κ v Set.univ := by
  rw [mixLaw, lintegral_smul_measure, Measure.lintegral_bind hκ.aemeasurable hH.aemeasurable,
    smul_eq_mul, ENNReal.div_eq_inv_mul]

/-- The total mass of the family over the window. -/
private theorem mix_mass {κ : ℝ → Measure X} {I : Set ℝ} {z m : ℝ} (K : MixRange κ I z m) :
    ENNReal.ofReal z * volume I ≤ ∫⁻ v in I, κ v Set.univ ∧
      ∫⁻ v in I, κ v Set.univ ≤ ENNReal.ofReal m * volume I ∧
      ∫⁻ v in I, κ v Set.univ ≠ 0 ∧ ∫⁻ v in I, κ v Set.univ ≠ ∞ := by
  have h1 : ENNReal.ofReal z * volume I ≤ ∫⁻ v in I, κ v Set.univ := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' K.set K.low
  have h2 : ∫⁻ v in I, κ v Set.univ ≤ ENNReal.ofReal m * volume I := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' K.set K.high
  have h3 : 0 < ENNReal.ofReal z * volume I :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 K.low_pos).ne' K.pos.ne'
  exact ⟨h1, h2, (h3.trans_le h1).ne',
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top K.fin) h2⟩

/-- The mixture is a probability measure, §70.4 [ss:conditional:4]. -/
theorem mixLaw_prob {κ : ℝ → Measure X} {I : Set ℝ} {z m : ℝ} (K : MixRange κ I z m) :
    IsProbabilityMeasure (mixLaw κ I) := by
  obtain ⟨-, -, h0, h1⟩ := mix_mass K
  refine ⟨?_⟩
  rw [← lintegral_one, mixLaw_lintegral K.meas I measurable_const]
  simp only [lintegral_one]
  exact ENNReal.div_self h0 h1

/-- The integral of a nonnegative function against a measure of the family is measurable in the
energy. -/
private theorem mix_mean_meas {κ : ℝ → Measure X} (hκ : Measurable κ) {H : X → ℝ≥0∞}
    (hH : Measurable H) : Measurable fun v => ∫⁻ x, H x ∂κ v :=
  (Measure.measurable_lintegral hH).comp hκ

/-- A function at most `b` has a positive part of mean at most `b m` against a measure of mass at
most `m`. -/
private theorem mix_mean_le {μ : Measure X} {b m : ℝ} (hb : 0 ≤ b)
    (hm : μ Set.univ ≤ ENNReal.ofReal m) {G : X → ℝ} (hG : ∀ x, G x ≤ b) :
    ∫⁻ x, ENNReal.ofReal (G x) ∂μ ≤ ENNReal.ofReal (b * m) := by
  calc ∫⁻ x, ENNReal.ofReal (G x) ∂μ ≤ ∫⁻ _, ENNReal.ofReal b ∂μ :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hG x)
    _ = ENNReal.ofReal b * μ Set.univ := lintegral_const _
    _ ≤ ENNReal.ofReal b * ENNReal.ofReal m := by gcongr
    _ = _ := (ENNReal.ofReal_mul hb).symm

/-- The real integral over the window of the mean of a nonnegative part. -/
private theorem mix_part {κ : ℝ → Measure X} {I : Set ℝ} (hκ : Measurable κ) (hI : MeasurableSet I)
    (hf : volume I ≠ ∞) {m b : ℝ} (hb : 0 ≤ b)
    (hm : ∀ v ∈ I, κ v Set.univ ≤ ENNReal.ofReal m) {G : X → ℝ} (hG : Measurable G)
    (hGb : ∀ x, G x ≤ b) :
    IntegrableOn (fun v => (∫⁻ x, ENNReal.ofReal (G x) ∂κ v).toReal) I ∧
      ∫ v in I, (∫⁻ x, ENNReal.ofReal (G x) ∂κ v).toReal =
        (∫⁻ v in I, ∫⁻ x, ENNReal.ofReal (G x) ∂κ v).toReal := by
  have h1 := mix_mean_meas hκ hG.ennreal_ofReal
  have h2 : ∫⁻ v in I, ∫⁻ x, ENNReal.ofReal (G x) ∂κ v ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := b * m)) hf) ?_
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hI fun v hv => mix_mean_le hb (hm v hv) hGb
  exact ⟨integrable_toReal_of_lintegral_ne_top h1.aemeasurable h2,
    integral_toReal h1.aemeasurable (ae_lt_top h1 h2)⟩

/-- **The mixture of a bounded real function**, §70.4 [ss:conditional:4]: the integral over the
window of its means, divided by the integral of the masses. -/
theorem mixLaw_integral {κ : ℝ → Measure X} {I : Set ℝ} {z m : ℝ} (K : MixRange κ I z m)
    {G : X → ℝ} (hG : Measurable G) {b : ℝ} (hb : ∀ x, |G x| ≤ b) :
    IntegrableOn (fun v => ∫ x, G x ∂κ v) I ∧
      ∫ x, G x ∂mixLaw κ I = (∫ v in I, ∫ x, G x ∂κ v) / ∫ v in I, (κ v).real Set.univ := by
  have hP := mixLaw_prob K
  have hb0 : 0 ≤ b := by
    obtain ⟨x⟩ : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := measure_univ (μ := mixLaw κ I)
      rw [Set.univ_eq_empty_iff.2 h, measure_empty] at this
      exact zero_ne_one this
    exact (abs_nonneg _).trans (hb x)
  have hfin : ∀ v ∈ I, IsFiniteMeasure (κ v) := fun v hv =>
    ⟨(K.high v hv).trans_lt ENNReal.ofReal_lt_top⟩
  have split : ∀ μ : Measure X, IsFiniteMeasure μ → ∫ x, G x ∂μ =
      (∫⁻ x, ENNReal.ofReal (G x) ∂μ).toReal - (∫⁻ x, ENNReal.ofReal (-G x) ∂μ).toReal :=
    fun μ _ => integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (Integrable.of_bound hG.aestronglyMeasurable b (ae_of_all _ hb))
  obtain ⟨p1, p2⟩ := mix_part K.meas K.set K.fin hb0 K.high hG fun x => (le_abs_self _).trans (hb x)
  obtain ⟨n1, n2⟩ := mix_part K.meas K.set K.fin hb0 K.high hG.neg fun x =>
    (neg_le_abs _).trans (hb x)
  simp only [Pi.neg_apply] at n1 n2
  have e : Set.EqOn (fun v => ∫ x, G x ∂κ v) (fun v => (∫⁻ x, ENNReal.ofReal (G x) ∂κ v).toReal -
      (∫⁻ x, ENNReal.ofReal (-G x) ∂κ v).toReal) I := fun v hv => split _ (hfin v hv)
  have mass : ∫ v in I, (κ v).real Set.univ = (∫⁻ v in I, κ v Set.univ).toReal := by
    have := (mix_part K.meas K.set K.fin zero_le_one K.high (G := fun _ => 1) measurable_const
      fun _ => le_rfl).2
    simpa only [ENNReal.ofReal_one, lintegral_one, measureReal_def] using this
  refine ⟨(p1.sub n1).congr_fun e.symm K.set, ?_⟩
  rw [setIntegral_congr_fun K.set e, integral_sub p1 n1, p2, n2, mass, split _ inferInstance,
    mixLaw_lintegral K.meas I hG.ennreal_ofReal,
    mixLaw_lintegral K.meas I (H := fun x => ENNReal.ofReal (-G x)) hG.neg.ennreal_ofReal,
    ENNReal.toReal_div, ENNReal.toReal_div, ← sub_div]

/-- The integral of the masses over the window is at least `z` times the length. -/
private theorem mix_mass_real {κ : ℝ → Measure X} {I : Set ℝ} {z m : ℝ} (K : MixRange κ I z m) :
    0 < (volume I).toReal ∧ z * (volume I).toReal ≤ (∫⁻ v in I, κ v Set.univ).toReal := by
  obtain ⟨h1, -, -, h3⟩ := mix_mass K
  refine ⟨ENNReal.toReal_pos K.pos.ne' K.fin, ?_⟩
  have := ENNReal.toReal_mono h3 h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal K.low_pos.le] at this

/-- A set of measure at most `e` for every energy of the window has measure at most `e / z` for the
mixture. So (69.7) [disp:limit:7] "applies to the mixture by integration",
§70.4 [ss:conditional:4]. -/
theorem mixLaw_real_le {κ : ℝ → Measure X} {I : Set ℝ} {z m : ℝ} (K : MixRange κ I z m)
    {S : Set X} (hS : MeasurableSet S) {e : ℝ} (he : ∀ v ∈ I, (κ v).real S ≤ e) :
    (mixLaw κ I).real S ≤ e / z := by
  obtain ⟨w0, w1⟩ := mix_mass_real K
  have hz := K.low_pos
  have he0 : 0 ≤ e := by
    obtain ⟨v, hv⟩ := nonempty_of_measure_ne_zero K.pos.ne'
    exact measureReal_nonneg.trans (he v hv)
  have h1 : ∫⁻ v in I, κ v S ≤ ENNReal.ofReal e * volume I := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' K.set fun v hv => ?_
    exact (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((measure_mono (Set.subset_univ S)).trans (K.high v hv))) he0).2 (he v hv)
  have h2 : (∫⁻ v in I, κ v S).toReal ≤ e * (volume I).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top K.fin) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal he0] at this
  have h3 := mixLaw_lintegral K.meas I (measurable_one.indicator hS)
  simp only [lintegral_indicator_one hS] at h3
  rw [measureReal_def, h3, ENNReal.toReal_div]
  calc _ ≤ e * (volume I).toReal / (z * (volume I).toReal) := by gcongr
    _ = e / z := by field_simp

/-- A Borel condition that holds almost surely for every energy of the window holds almost surely
for the mixture, §70.4 [ss:conditional:4]. -/
theorem mixLaw_ae {κ : ℝ → Measure X} {I : Set ℝ} (hκ : Measurable κ) (hI : MeasurableSet I)
    {p : X → Prop} (hp : MeasurableSet {x | p x}) (h : ∀ v ∈ I, ∀ᵐ x ∂κ v, p x) :
    ∀ᵐ x ∂mixLaw κ I, p x := by
  have h1 : ∫⁻ v in I, κ v {x | p x}ᶜ = 0 := by
    refine (setLIntegral_congr_fun hI fun v hv => ?_).trans lintegral_zero
    exact ae_iff.1 (h v hv)
  have h3 := mixLaw_lintegral hκ I (measurable_one.indicator hp.compl)
  simp only [lintegral_indicator_one hp.compl] at h3
  rw [h1, ENNReal.zero_div] at h3
  exact ae_iff.2 h3

/-- The kernels of a torus are a Borel family in the energy, §69.3 [ss:limit:3]: their values on a
Borel set are smooth in the energy. -/
theorem measurable_curveKernel {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) :
    Measurable (curveKernel sg h l) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  let G : Curve → ℝ := S.indicator 1
  have hG : Measurable G := measurable_one.indicator hS
  have hb : ∀ F, |G F| ≤ 1 := fun F => by
    by_cases hF : F ∈ S <;> simp [G, hF]
  have hc : Continuous (kernelMean (l := l) sg h fun _ ψ => G (torusCurve h ψ)) :=
    (kernelMean_frame hsg hh (isMark_curve hh hG) fun _ _ => hb _).1.continuous
  have e : (fun v => curveKernel sg h l v S) = fun v =>
      ENNReal.ofReal (kernelMean (l := l) sg h (fun _ ψ => G (torusCurve h ψ)) v) := by
    funext v
    obtain ⟨hf, hs⟩ := curveKernel_spec (l := l) sg hh v
    have h1 : kernelNu (l := l) sg h v (fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ))) =
        curveKernel sg h l v S := by
      rw [← hs (fun F => ENNReal.ofReal (G F)) hG.ennreal_ofReal, ← lintegral_indicator_one hS]
      refine lintegral_congr fun F => ?_
      by_cases hF : F ∈ S <;> simp [G, hF]
    have h2 : kernelNu (l := l) sg h v (fun _ ψ => ENNReal.ofReal (-G (torusCurve h ψ))) = 0 := by
      rw [← hs (fun F => ENNReal.ofReal (-G F)) hG.neg.ennreal_ofReal]
      refine (lintegral_congr fun F => ?_).trans lintegral_zero
      by_cases hF : F ∈ S <;> simp [G, hF]
    rw [kernelMean, h1, h2, ENNReal.toReal_zero, sub_zero,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [e]
  exact hc.measurable.ennreal_ofReal

variable [MetricSpace X] [BorelSpace X]

/-- **The distance of two mixtures**, §70.4 [ss:conditional:4]: if the measures are within `e` for
every energy of the window and the second masses are at least `z'`, the normalized mixtures are
within `2 e / z'`, for windows of any length. -/
theorem mixLaw_dist {κ κ' : ℝ → Measure X} {I : Set ℝ} {z z' m m' e : ℝ} (K : MixRange κ I z m)
    (K' : MixRange κ' I z' m') (h : ∀ v ∈ I, blDist (κ v) (κ' v) ≤ e) :
    blDist (mixLaw κ I) (mixLaw κ' I) ≤ 2 * e / z' := by
  have := mixLaw_prob K
  have := mixLaw_prob K'
  have hfin : ∀ v ∈ I, IsFiniteMeasure (κ v) := fun v hv =>
    ⟨(K.high v hv).trans_lt ENNReal.ofReal_lt_top⟩
  have hfin' : ∀ v ∈ I, IsFiniteMeasure (κ' v) := fun v hv =>
    ⟨(K'.high v hv).trans_lt ENNReal.ofReal_lt_top⟩
  have near : ∀ G : X → ℝ, IsBLTest G →
      |(∫ v in I, ∫ x, G x ∂κ v) - ∫ v in I, ∫ x, G x ∂κ' v| ≤ e * (volume I).toReal := by
    intro G hG
    have i1 := (mixLaw_integral K hG.lip.continuous.measurable hG.bound).1
    have i2 := (mixLaw_integral K' hG.lip.continuous.measurable hG.bound).1
    rw [← integral_sub i1 i2, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const K.fin.lt_top fun v hv => ?_
    have := hfin v hv
    have := hfin' v hv
    rw [Real.norm_eq_abs]
    exact (blDist_le_iff _ _).1 (h v hv) G hG
  have one : IsBLTest fun _ : X => (1 : ℝ) :=
    ⟨fun _ => by rw [abs_one], (LipschitzWith.const 1).weaken zero_le_one⟩
  have mass : ∀ {κ₀ : ℝ → Measure X} {z₀ m₀ : ℝ}, MixRange κ₀ I z₀ m₀ → 0 < (volume I).toReal ∧
      z₀ * (volume I).toReal ≤ ∫ v in I, ∫ _, (1 : ℝ) ∂κ₀ v := fun {κ₀ z₀ m₀} K₀ => by
    obtain ⟨w0, w1⟩ := mix_mass_real K₀
    refine ⟨w0, w1.trans_eq ?_⟩
    have := (mix_part K₀.meas K₀.set K₀.fin zero_le_one K₀.high (G := fun _ => 1)
      measurable_const fun _ => le_rfl).2
    simp only [ENNReal.ofReal_one, lintegral_one] at this
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_def, this]
  obtain ⟨w0, w1⟩ := mass K
  obtain ⟨-, w2⟩ := mass K'
  have hz := K'.low_pos
  have e0 : 0 ≤ e * (volume I).toReal := (abs_nonneg _).trans (near _ one)
  refine (blDist_le_iff _ _).2 fun G hG => ?_
  have q1 : |∫ x, G x ∂mixLaw κ I| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := mixLaw κ I) (f := G) (C := 1)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hG.bound x)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  have k1 := (mixLaw_integral K hG.lip.continuous.measurable hG.bound).2
  have k2 := (mixLaw_integral K' hG.lip.continuous.measurable hG.bound).2
  have n1 := near G hG
  have n2 := near _ one
  simp only [integral_const, smul_eq_mul, mul_one] at n2 w1 w2
  set N := ∫ v in I, ∫ x, G x ∂κ v
  set N' := ∫ v in I, ∫ x, G x ∂κ' v
  set Z := ∫ v in I, (κ v).real Set.univ
  set Z' := ∫ v in I, (κ' v).real Set.univ
  have Z0 : 0 < Z := (mul_pos K.low_pos w0).trans_le w1
  have Z0' : 0 < Z' := (mul_pos hz w0).trans_le w2
  rw [k1] at q1
  rw [k1, k2]
  have split : N / Z - N' / Z' = (N / Z * (Z' - Z) + (N - N')) / Z' := by
    field_simp
    ring
  have a1 : |N / Z * (Z' - Z)| ≤ 1 * (e * (volume I).toReal) := by
    rw [abs_mul, abs_sub_comm Z' Z]
    exact mul_le_mul q1 n2 (abs_nonneg _) zero_le_one
  rw [split, abs_div, abs_of_pos Z0']
  calc _ ≤ 2 * (e * (volume I).toReal) / (z' * (volume I).toReal) := by
        gcongr
        exact (abs_add_le _ _).trans (by linarith)
    _ = 2 * e / z' := by field_simp

end AndersonEdge
