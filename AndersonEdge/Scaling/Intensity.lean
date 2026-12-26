module

public import AndersonEdge.Scaling.Density
public import AndersonEdge.Strip.Main
public import AndersonEdge.Volume.Value
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Topology.UniformSpace.Dini

/-!
# The radius at bounded energies

The first ratio of Theorem 1 [th:scales] (ii): most states with bounded `v` have scaled radius
between two constants, from the limiting intensity of §69.5 [ss:limit:5].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

open Filter Topology

/-- A test that is at least `1/4` on the curves with first level below `2b`,
§69.3 [ss:limit:3]. -/
def nearTest (b : ℝ) (F : Curve) : ℝ := max (F.fn (2 * b) - 1 / 4) 0

/-- A test that is at least `1/4` on the curves with first level above `b/2`,
§69.3 [ss:limit:3]. -/
def farTest (b : ℝ) (F : Curve) : ℝ := max (3 / 4 - F.fn (b / 2)) 0

/-! ### The two tests -/

/-- A curve of `𝒞` is nondecreasing in the radius, §69.3 [ss:limit:3]. -/
private theorem intensity_curve_mono (F : Curve) {s t : ℝ} (h : s ≤ t) : F.fn s ≤ F.fn t :=
  F.property.1 (ENNReal.ofReal_le_ofReal h)

/-- A curve of `𝒞` has values in `[0, 1]`, §69.3 [ss:limit:3]. -/
private theorem intensity_curve_unit (F : Curve) (t : ℝ) : 0 ≤ F.fn t ∧ F.fn t ≤ 1 := by
  constructor
  · rw [← F.property.2.1]
    exact F.property.1 zero_le
  · rw [← F.property.2.2]
    exact F.property.1 le_top

/-- The two functions of the curve are tests of the bounded-Lipschitz distance with the stated
lower bounds. -/
theorem endTest_spec {b : ℝ} (hb : 0 < b) : IsBLTest (nearTest b) ∧ IsBLTest (farTest b) ∧
    ∀ F : Curve, 0 ≤ nearTest b F ∧ 0 ≤ farTest b F ∧ (F.hit ≤ 2 * b → 1 / 4 ≤ nearTest b F) ∧
      (b / 2 < F.hit → 1 / 4 ≤ farTest b F) := by
  have hd : ∀ (F G : Curve) (t : ℝ), 0 ≤ t → |F.fn t - G.fn t| ≤ dist F G := fun F G t ht =>
    (curve_dist_le_iff F G dist_nonneg).1 le_rfl t ht
  refine ⟨⟨fun F => ?_, LipschitzWith.of_dist_le_mul fun F G => ?_⟩,
    ⟨fun F => ?_, LipschitzWith.of_dist_le_mul fun F G => ?_⟩,
    fun F => ⟨le_max_right _ _, le_max_right _ _, fun h => ?_, fun h => ?_⟩⟩
  · rw [nearTest, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [(intensity_curve_unit F (2 * b)).2]) zero_le_one
  · rw [NNReal.coe_one, one_mul, Real.dist_eq, nearTest, nearTest]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact hd F G _ (by positivity)
  · rw [farTest, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [(intensity_curve_unit F (b / 2)).1]) zero_le_one
  · rw [NNReal.coe_one, one_mul, Real.dist_eq, farTest, farTest]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact hd F G _ (by positivity)
  · have h1 := (curve_hit_le_iff F (a := 2 * b) (by positivity)).1 h
    exact le_max_of_le_left (by linarith)
  · have h1 : F.fn (b / 2) < 1 / 2 := by
      by_contra h2
      exact not_le.2 h ((curve_hit_le_iff F (a := b / 2) (by positivity)).2 (not_lt.1 h2))
    exact le_max_of_le_left (by linarith)

/-! ### The ends of the limiting intensity -/

/-- A test of the bounded-Lipschitz distance is Borel, §69.4 [ss:limit:4]. -/
private theorem intensity_meas {G : Curve → ℝ} (hG : IsBLTest G) : Measurable G :=
  hG.lip.continuous.measurable

/-- A test is integrable for a finite measure on `𝒞`, §69.4 [ss:limit:4]. -/
private theorem intensity_integrable {G : Curve → ℝ} (hG : IsBLTest G) (μ : Measure Curve)
    [IsFiniteMeasure μ] : Integrable G μ :=
  Integrable.of_bound (intensity_meas hG).aestronglyMeasurable 1 (ae_of_all _ fun F => hG.bound F)

/-- A decreasing sequence of tests with limit zero has limiting integrals that are uniformly small
on compact sets of energies, by Dini, §69.5 [ss:limit:5]. -/
private theorem intensity_dini (hL : LastTest) (hP : GrowTest) {G : ℕ → Curve → ℝ}
    (hG : ∀ n, IsBLTest (G n)) (ha : ∀ F, Antitone fun n => G n F)
    (h0 : ∀ F, Tendsto (fun n => G n F) atTop (𝓝 0)) (U : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v : ℝ, |v| ≤ U → limitMean (G n) v ≤ ε := by
  obtain ⟨hf, hs⟩ := limitLaw_spec hL hP
  have h1 : TendstoUniformlyOn (fun n => limitMean (G n)) (fun _ => 0) atTop (Set.Icc (-U) U) := by
    refine Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
      (fun n => (hs _ (hG n)).continuous.continuousOn) (fun v _ n m hnm => ?_)
      continuousOn_const fun v _ => ?_
    · have := hf v
      exact integral_mono (intensity_integrable (hG m) _) (intensity_integrable (hG n) _)
        fun F => ha F hnm
    · have := hf v
      have h2 := tendsto_integral_of_dominated_convergence (μ := limitLaw v) (fun _ => (1 : ℝ))
        (fun n => (intensity_meas (hG n)).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun F => (hG n).bound F) (ae_of_all _ h0)
      rw [integral_zero] at h2
      exact h2
  rw [Metric.tendstoUniformlyOn_iff] at h1
  filter_upwards [h1 ε hε] with n hn v hv
  have := hn v (abs_le.1 hv)
  rw [Real.dist_eq, zero_sub, abs_neg] at this
  exact (le_abs_self _).trans this.le

/-- The limiting intensity has no mass at first levels near zero and near infinity, uniformly on
compact sets of energies: every curve is continuous on `[0, ∞]` from `0` to `1`. -/
theorem limitLaw_ends (hL : LastTest) (hP : GrowTest) (U : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b b' : ℝ, 0 < b ∧ b < b' ∧ ∀ v : ℝ, |v| ≤ U →
      limitMean (nearTest b) v ≤ ε ∧ limitMean (farTest b') v ≤ ε := by
  have n1 := intensity_dini hL hP (G := fun n => nearTest (1 / ((n : ℝ) + 1)))
    (fun n => (endTest_spec (by positivity)).1) (fun F n m hnm => ?_) (fun F => ?_) U hε
  · have n2 := intensity_dini hL hP (G := fun n => farTest ((n : ℝ) + 1))
      (fun n => (endTest_spec (by positivity)).2.1) (fun F n m hnm => ?_) (fun F => ?_) U hε
    · obtain ⟨n, h1, h2, h3⟩ := (n1.and (n2.and (eventually_ge_atTop 1))).exists
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast h3
      refine ⟨1 / ((n : ℝ) + 1), (n : ℝ) + 1, by positivity, ?_, fun v hv => ⟨h1 v hv, h2 v hv⟩⟩
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    · -- the far tests decrease
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      refine max_le_max_right _ (sub_le_sub_left (intensity_curve_mono F ?_) _)
      gcongr
    · -- the far tests tend to zero, since every curve tends to one
      have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (((n : ℝ) + 1) / 2)) atTop (𝓝 ⊤) := by
        refine ENNReal.tendsto_ofReal_atTop.comp ?_
        exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_div_const
          (by norm_num)
      have h2 := (F.val.continuous.tendsto ⊤).comp h1
      rw [F.property.2.2] at h2
      have h3 := (h2.const_sub (3 / 4)).max (tendsto_const_nhds (x := (0 : ℝ)))
      rwa [max_eq_right (by norm_num : (3 / 4 : ℝ) - 1 ≤ 0)] at h3
  · -- the near tests decrease
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    refine max_le_max_right _ (sub_le_sub_right (intensity_curve_mono F ?_) _)
    gcongr
  · -- the near tests tend to zero, since every curve tends to zero at zero
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
      rwa [mul_zero, ENNReal.ofReal_zero] at this
    have h2 := (F.val.continuous.tendsto 0).comp h1
    rw [F.property.2.1] at h2
    have h3 := (h2.sub_const (1 / 4)).max (tendsto_const_nhds (x := (0 : ℝ)))
    rwa [max_eq_right (by norm_num : (0 : ℝ) - 1 / 4 ≤ 0)] at h3

/-! ### Intensities and totals -/

/-- A radius outside `[b/h, b'/h]` is seen by one of the two tests at the first level of the curve,
from `|q(F_f) - h r(f)| ≤ 2h`, §69.3 [ss:limit:3]. -/
private theorem intensity_bad {b b' h r : ℝ} {F : Curve} (hb : 0 < b) (hb' : 0 < b') (h1 : h ≤ b)
    (h2 : h ≤ b' / 3) (h3 : h * r ≤ F.hit + 3 / 2 * h) (h4 : F.hit ≤ h * r + h / 2)
    (hbad : ¬(b ≤ h * r ∧ h * r ≤ b')) : 1 ≤ 4 * nearTest b F + 4 * farTest b' F := by
  obtain ⟨p1, p2, p3, -⟩ := (endTest_spec hb).2.2 F
  obtain ⟨q1, q2, -, q4⟩ := (endTest_spec hb').2.2 F
  rcases not_and_or.1 hbad with h | h
  · have := p3 (by linarith [not_le.1 h])
    linarith
  · have := q4 (by linarith [not_le.1 h])
    linarith

open Classical in
/-- The indicator of (2.4) [eq:intensity] is at most a number that is at least one on the event. -/
private theorem intensity_ind_le {F : ℝ → ℕ → Prop} {e : ℝ} {r : ℕ} {t : ℝ≥0∞}
    (h : F e r → 1 ≤ t) : Space.ind F e r ≤ t := by
  by_cases hF : F e r
  · exact (show Space.ind F e r = 1 from ite_eq_left hF).le.trans (h hF)
  · exact (show Space.ind F e r = 0 from ite_eq_right hF).le.trans zero_le

/-- The sum of the two tests at the curve is a Borel weight, §69.4 [ss:limit:4]. -/
private theorem intensity_weight_meas {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b') :
    Measurable fun F => ENNReal.ofReal (4 * nearTest b F + 4 * farTest b' F) :=
  (((intensity_meas (endTest_spec hb).1).const_mul 4).add
    ((intensity_meas (endTest_spec hb').2.1).const_mul 4)).ennreal_ofReal

/-- On a torus the intensity of the bad radii is at most the integral of the two tests against the
kernel, from (69.4) [disp:limit:4]. -/
private theorem intensity_torus_bad {l : ℕ} [NeZero l] {sg h b b' : ℝ} (hsg : IsEdgeSign sg)
    (hh : 0 < h) (hb : 0 < b) (hb' : 0 < b') (h1 : h ≤ b) (h2 : h ≤ b' / 3) {I : Set ℝ}
    (hI : MeasurableSet I) :
    (Space.torus l (NeZero.pos l)).intensity (invDisorder h) (branchSet sg h I)
        (Space.ind fun _ r => ¬(b ≤ h * r ∧ h * r ≤ b')) ≤
      ENNReal.ofReal (h ^ 2) * ∫⁻ v in I,
        ∫⁻ F, ENNReal.ofReal (4 * nearTest b F + 4 * farTest b' F) ∂curveKernel sg h l v := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have hH := intensity_weight_meas hb hb'
  have e1 := lintegral_kernelNu (l := l) hsg hh hI (isMark_curve (l := l) hh hH)
  simp only [← (curveKernel_spec (l := l) sg hh _).2 _ hH] at e1
  have e2 : h ^ 2 * ((l * h) ^ 2)⁻¹ = ((l : ℝ) ^ 2)⁻¹ := by field_simp
  rw [e1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), e2, Space.intensity,
    ENNReal.div_eq_inv_mul, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow hl0.le, ENNReal.ofReal_natCast]
  refine mul_le_mul_right (lintegral_mono fun ω => tsum_le_tsum fun e => ?_) _
  refine iSup_mono fun ψ => iSup_mono fun hψ => ?_
  refine intensity_ind_le fun hbad => ?_
  obtain ⟨q1, q2⟩ := torusCurve_hit hh hψ.2.2
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (intensity_bad hb hb' h1 h2 q1 q2 hbad)

/-- On the plane the intensity of the bad radii is at most the integral of the two tests against a
kernel with the value formula of the end of §69.4 [ss:limit:4]. -/
private theorem intensity_plane_bad {sg h b b' : ℝ} (hh : 0 < h) (hb : 0 < b) (hb' : 0 < b')
    (h1 : h ≤ b) (h2 : h ≤ b' / 3) {I : Set ℝ} {κ : ℝ → Measure Curve}
    (hv : ∫⁻ v in I, ∫⁻ F, ENNReal.ofReal (4 * nearTest b F + 4 * farTest b' F) ∂κ v =
      ENNReal.ofReal (h ^ 2)⁻¹ * ∫⁻ ω, planeSum (invDisorder h) (branchSet sg h I)
        (fun _ ψ => ‖ψ 0‖ₑ ^ 2 *
          ENNReal.ofReal (4 * nearTest b (planeCurve h ψ) + 4 * farTest b' (planeCurve h ψ)))
        ω ∂planeLaw) :
    Space.plane.intensity (invDisorder h) (branchSet sg h I)
        (Space.ind fun _ r => ¬(b ≤ h * r ∧ h * r ≤ b')) ≤
      ENNReal.ofReal (h ^ 2) * ∫⁻ v in I,
        ∫⁻ F, ENNReal.ofReal (4 * nearTest b F + 4 * farTest b' F) ∂κ v := by
  have hinv : ENNReal.ofReal (h ^ 2) * ENNReal.ofReal (h ^ 2)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [hv, ← mul_assoc, hinv, one_mul, Space.intensity]
  refine lintegral_mono fun ω => tsum_le_tsum fun e => ?_
  refine iSup_mono fun ψ => iSup_mono fun hψ => mul_le_mul_right ?_ _
  refine intensity_ind_le fun hbad => ?_
  obtain ⟨q1, q2⟩ := planeCurve_hit hh hψ.2.2
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (intensity_bad hb hb' h1 h2 q1 q2 hbad)

/-- The measure of a window in `v` at the mesh `h` is that of its physical set, (2.4)
[eq:intensity]. -/
private theorem intensity_window_total {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (X : Space)
    {s : Set ℝ} (hs : MeasurableSet s) :
    edgeTotal X sg h (s.indicator 1) = ENNReal.ofReal (invDisorder h) *
      X.total (invDisorder h) (branchSet sg h s) (fun _ => 1) := by
  rw [edgeTotal]
  refine congrArg (ENNReal.ofReal (invDisorder h) * ·) ?_
  have hJ : MeasurableSet (branchSet sg h s) := (measurableSet_branchSet_iff hsg hh s).2 hs
  have e : ∀ E, (s.indicator 1 (edgeCoord sg h E) : ℝ≥0∞) = (branchSet sg h s).indicator 1 E := by
    intro E
    have h1 : E ∈ branchSet sg h s ↔ edgeCoord sg h E ∈ s := mem_branchSet_iff hsg hh s E
    by_cases hE : E ∈ branchSet sg h s
    · rw [Set.indicator_of_mem hE, Set.indicator_of_mem (h1.1 hE)]
      simp only [Pi.one_apply]
    · rw [Set.indicator_of_notMem hE, Set.indicator_of_notMem fun h => hE (h1.2 h)]
  obtain ⟨ρ, hρ, -, hX⟩ := X.exists_density (M := invDisorder h) (by unfold invDisorder; positivity)
  rw [hX _ _ hJ measurable_const, hX _ _ MeasurableSet.univ (by
    simp only [e]; exact measurable_one.indicator hJ), Measure.restrict_univ,
    ← lintegral_indicator hJ]
  refine lintegral_congr fun E => ?_
  rw [e E]
  by_cases hE : E ∈ branchSet sg h s
  · rw [Set.indicator_of_mem hE, Set.indicator_of_mem hE]
    simp only [Pi.one_apply]
  · rw [Set.indicator_of_notMem hE, Set.indicator_of_notMem hE, zero_mul]

/-- On a torus `ν(J) = h² ∫_I μ(v)(1) dv`, from (69.4) [disp:limit:4]. -/
private theorem intensity_torus_total {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg)
    (hh : 0 < h) {I : Set ℝ} (hI : MeasurableSet I) :
    (Space.torus l (NeZero.pos l)).total (invDisorder h) (branchSet sg h I) (fun _ => 1) =
      ENNReal.ofReal (h ^ 2) * ∫⁻ v in I, curveKernel sg h l v Set.univ := by
  have h1 := curveKernel_total (l := l) hsg hh
    (measurable_one.indicator hI : Measurable (I.indicator (1 : ℝ → ℝ≥0∞)))
  have h2 := intensity_window_total hsg hh (Space.torus l (NeZero.pos l)) hI
  have e : (∫⁻ v, I.indicator (1 : ℝ → ℝ≥0∞) v * curveKernel sg h l v Set.univ) =
      ∫⁻ v in I, curveKernel sg h l v Set.univ := by
    rw [← lintegral_indicator hI]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ I
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, zero_mul]
  have e2 : h ^ 2 * invDisorder h = 1 := by
    unfold invDisorder
    field_simp
  rw [← e, h1, h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), e2, ENNReal.ofReal_one,
    one_mul]

/-- On the plane `ν(J) = h² ∫_I κ(v)(1) dv`, by cutting `I` into windows of length one, on each of
which the plane operator has pure point spectrum, (69.3) [disp:limit:3]. -/
private theorem intensity_plane_total {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {κ : ℝ → Measure Curve} {I : Set ℝ} (hI : MeasurableSet I)
    (hloc : ∀ (v : ℝ) (J : Set ℝ), v ∈ I → MeasurableSet J → J ⊆ Set.Icc (v - 2) (v + 2) →
      PlaneLocalized (invDisorder h) (branchSet sg h J))
    (hv : ∀ J ⊆ I, MeasurableSet J → ∫⁻ v in J, κ v Set.univ = ENNReal.ofReal (h ^ 2)⁻¹ *
      ∫⁻ ω, planeSum (invDisorder h) (branchSet sg h J) (fun _ ψ => ‖ψ 0‖ₑ ^ 2) ω ∂planeLaw) :
    Space.plane.total (invDisorder h) (branchSet sg h I) (fun _ => 1) =
      ENNReal.ofReal (h ^ 2) * ∫⁻ v in I, κ v Set.univ := by
  obtain ⟨μ, hμ, -, -⟩ := edgeTotal_measure Space.plane hsg hh
  have hM1 : ENNReal.ofReal (h ^ 2) * ENNReal.ofReal (invDisorder h) = 1 := by
    have e2 : h ^ 2 * invDisorder h = 1 := by
      unfold invDisorder
      field_simp
    rw [← ENNReal.ofReal_mul (by positivity), e2, ENNReal.ofReal_one]
  have tot : ∀ J : Set ℝ, MeasurableSet J → Space.plane.total (invDisorder h) (branchSet sg h J)
      (fun _ => 1) = ENNReal.ofReal (h ^ 2) * μ J := fun J hJ => by
    have h1 := intensity_window_total hsg hh Space.plane hJ
    rw [hμ _ (measurable_one.indicator hJ), lintegral_indicator_one hJ] at h1
    rw [h1, ← mul_assoc, hM1, one_mul]
  have hh2 : ENNReal.ofReal (h ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [tot I hI]
  refine congrArg (ENNReal.ofReal (h ^ 2) * ·) ?_
  set P : ℤ → Set ℝ := fun k => I ∩ Set.Ico (k : ℝ) (k + 1) with hP
  have hPm : ∀ k, MeasurableSet (P k) := fun k => hI.inter measurableSet_Ico
  have hPd : Pairwise fun i j => Disjoint (P i) (P j) := fun i j hij =>
    (Set.pairwise_disjoint_Ico_intCast ℝ hij).mono Set.inter_subset_right Set.inter_subset_right
  have hPU : I = ⋃ k, P k := by
    rw [hP, ← Set.inter_iUnion, iUnion_Ico_intCast, Set.inter_univ]
  have each : ∀ k, μ (P k) = ∫⁻ v in P k, κ v Set.univ := fun k => by
    rcases (P k).eq_empty_or_nonempty with h0 | ⟨v, hvk⟩
    · rw [h0, measure_empty, Measure.restrict_empty, lintegral_zero_measure]
    have hsub : P k ⊆ Set.Icc (v - 2) (v + 2) := fun w hw => by
      have h1 := hw.2
      have h2 := hvk.2
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have h1 := planeKernel_total hh hsg (hPm k) (hloc v _ hvk.1 (hPm k) hsub)
      (hv _ Set.inter_subset_left (hPm k))
    rw [tot _ (hPm k)] at h1
    exact (ENNReal.mul_right_inj hh2 ENNReal.ofReal_ne_top).1 h1
  calc μ I = ∑' k, μ (P k) := by
        conv_lhs => rw [hPU]
        exact measure_iUnion hPd hPm
    _ = ∑' k, ∫⁻ v in P k, κ v Set.univ := tsum_congr each
    _ = ∫⁻ v in I, κ v Set.univ := by
        conv_rhs => rw [hPU]
        exact (lintegral_iUnion hPm hPd _).symm

/-! ### The ratio -/

/-- The mass of a finite measure on `𝒞` is its integral of the constant `1`, §69.4 [ss:limit:4]. -/
private theorem intensity_mass_real (μ : Measure Curve) [IsFiniteMeasure μ] :
    ENNReal.ofReal (∫ _ : Curve, (1 : ℝ) ∂μ) = μ Set.univ := by
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The end of the argument on the plane and on tori: kernels that are within `ε'` of the limit on
the tests, a limit mass at least `m` and small limit values of the two tests give the ratio `ε`,
§69.5 [ss:limit:5]. -/
private theorem intensity_end {h m ε ε' : ℝ} (hm' : ε' ≤ m / 2) (he : 16 * ε' ≤ ε * (m / 2))
    (hε : 0 < ε) {κ : ℝ → Measure Curve} {I : Set ℝ} {Gn Gf : Curve → ℝ} (hn : IsBLTest Gn)
    (hf : IsBLTest Gf) (hn0 : ∀ F, 0 ≤ Gn F) (hf0 : ∀ F, 0 ≤ Gf F) (hI : MeasurableSet I)
    (hfin : ∀ v ∈ I, IsFiniteMeasure (κ v))
    (hc : ∀ v ∈ I, ∀ G : Curve → ℝ, IsBLTest G → |(∫ F, G F ∂κ v) - limitMean G v| ≤ ε')
    (hmass : ∀ v ∈ I, m ≤ limitMean (fun _ => 1) v)
    (hen : ∀ v ∈ I, limitMean Gn v ≤ ε' ∧ limitMean Gf v ≤ ε') {a t : ℝ≥0∞}
    (ha : a ≤ ENNReal.ofReal (h ^ 2) * ∫⁻ v in I, ∫⁻ F, ENNReal.ofReal (4 * Gn F + 4 * Gf F) ∂κ v)
    (ht : t = ENNReal.ofReal (h ^ 2) * ∫⁻ v in I, κ v Set.univ) : a ≤ ENNReal.ofReal ε * t := by
  refine ha.trans ?_
  rw [ht, mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hI fun v hv => ?_
  have := hfin v hv
  have hone : IsBLTest fun _ : Curve => (1 : ℝ) :=
    ⟨fun _ => abs_one.le, (LipschitzWith.const 1).weaken zero_le_one⟩
  have i1 := intensity_integrable hn (κ v)
  have i2 := intensity_integrable hf (κ v)
  have i3 : Integrable (fun F => 4 * Gn F + 4 * Gf F) (κ v) := (i1.const_mul 4).add (i2.const_mul 4)
  have i4 : ∀ F, 0 ≤ 4 * Gn F + 4 * Gf F := fun F =>
    add_nonneg (mul_nonneg (by norm_num) (hn0 F)) (mul_nonneg (by norm_num) (hf0 F))
  rw [← ofReal_integral_eq_lintegral_ofReal i3 (ae_of_all _ i4), ← intensity_mass_real (κ v),
    ← ENNReal.ofReal_mul hε.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add (i1.const_mul 4) (i2.const_mul 4), integral_const_mul, integral_const_mul]
  have k1 := (abs_le.1 (hc v hv _ hn)).2
  have k2 := (abs_le.1 (hc v hv _ hf)).2
  have k3 := (abs_le.1 (hc v hv _ hone)).1
  have k4 := hmass v hv
  have k5 := hen v hv
  have k6 : m / 2 ≤ ∫ _, (1 : ℝ) ∂κ v := by linarith
  calc _ ≤ 16 * ε' := by linarith [k5.1, k5.2]
    _ ≤ ε * (m / 2) := he
    _ ≤ _ := mul_le_mul_of_nonneg_left k6 hε.le

/-- A size beyond a given bound at which `C R⁻¹` is at most `ε`. -/
private theorem intensity_size (a C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, a ≤ R ∧ 1 ≤ R ∧ C * R ^ (-(1 : ℝ)) ≤ ε := by
  have h : Tendsto (fun R : ℝ => C * R ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop one_pos).const_mul C
  obtain ⟨R, h1, h2⟩ := ((h.eventually_le_const hε).and (eventually_ge_atTop (max a 1))).exists
  exact ⟨R, (le_max_left _ _).trans h2, (le_max_right _ _).trans h2, h1⟩

/-- **The first ratio of Theorem 1 [th:scales] (ii)** at both edges, on the plane and on tori, under
the premises of §65.5 [ss:last-scale:5] and §66.3 [ss:growing:3]. -/
theorem scales_intensity (hL : LastTest) (hP : GrowTest) (U : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b b' : ℝ, 0 < b ∧ b < b' ∧ ∃ lam₀ > (0 : ℝ), ∃ S : ℝ, ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      ∀ sg, IsEdgeSign sg → ∀ I ⊆ Set.Icc (-U) U, ∀ X : Space, X.SideGE (S / lam) →
        MeasurableSet (branchSet sg lam I) → 0 < volume (branchSet sg lam I) →
          X.IntensityTail (invDisorder lam) (branchSet sg lam I)
            (fun _ r => ¬(b ≤ lam * r ∧ lam * r ≤ b')) ε := by
  -- the limit mass is the density, which is increasing and positive
  obtain ⟨ρ, hρ, -⟩ := edgeDensity_unique
  have hρm : Monotone ρ := (edgeDensity_shape hρ).1.monotone
  have hρ0 : ∀ v, 0 < ρ v := fun v => ((edgeDensity_bounds hρ).2.2 v).1
  have hmass : ∀ v, limitMean (fun _ => 1) v = ρ v := fun v => by
    have := (limitLaw_spec hL hP).1 v
    have h1 := limitLaw_mass hL hP hρ v
    rw [← intensity_mass_real (limitLaw v), ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ => zero_le_one) (hρ0 v).le] at h1
    exact h1
  have hm0 : 0 < ρ (-U) := hρ0 _
  -- the error of the tests
  obtain ⟨ε', hε'0, hε'1, hε'2⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ρ (-U) / 2 ∧
      16 * ε' ≤ ε * (ρ (-U) / 2) := by
    refine ⟨min (ρ (-U) / 2) (ε * ρ (-U) / 32), lt_min (by positivity) (by positivity),
      min_le_left _ _, ?_⟩
    have := min_le_right (ρ (-U) / 2) (ε * ρ (-U) / 32)
    linarith
  obtain ⟨b, b', hb, hbb, hends⟩ := limitLaw_ends hL hP U hε'0
  have hb'0 : 0 < b' := hb.trans hbb
  -- the rates to the limit on tori and on the plane, and the strips
  obtain ⟨C₂, hC₂, h1⟩ := limitLaw_rate hL hP
  obtain ⟨A, C, -, -, h1⟩ := h1 0 1
  obtain ⟨C₂', hC₂', h1'⟩ := limitLaw_rate_plane hL hP
  obtain ⟨A', C', -, -, h1'⟩ := h1' 0 1
  obtain ⟨C₀, _, h₀, _, _, hC₀, _, hh₀, _, _, _, hcor⟩ := strip_correlator hL hP
  obtain ⟨C₃, h₃, hC₃, hh₃, hker⟩ := planeKernel_limit hL hP
  obtain ⟨C₄, h₄, hC₄, hh₄, -, hval⟩ := limitKernel_value hL hP
  have hC₀0 : 0 < C₀ := lt_of_lt_of_le (by positivity) hC₀
  have hC₄0 : 0 < C₄ := lt_of_lt_of_le (by positivity) hC₄
  -- the comparison size
  obtain ⟨R, hR1, hR2, hR3⟩ := intensity_size (max (Real.exp (C₂ * (1 + U)))
    (Real.exp (C₂' * (1 + U)))) (max C C') hε'0
  have hR0 : 0 < R := by linarith
  -- the smallness of the mesh
  have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0, (x ≤ R ^ (-A) ∧ x ≤ R ^ (-A')) ∧ (x ≤ h₀ ∧ x ≤ h₃ ∧ x ≤ h₄) ∧
      (x ≤ Real.exp (-(C₀ * (U + 4))) ∧ x ≤ Real.exp (-(C₃ * (U + 4))) ∧
        x ≤ Real.exp (-(C₄ * (U + 4)))) ∧ x ≤ b ∧ x ≤ b' / 3 := by
    have k : ∀ c : ℝ, 0 < c → ∀ᶠ x : ℝ in 𝓝[>] 0, x ≤ c := fun c hc =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hc)
    exact ((k _ (Real.rpow_pos_of_pos hR0 _)).and (k _ (Real.rpow_pos_of_pos hR0 _))).and
      (((k _ hh₀).and ((k _ hh₃).and (k _ hh₄))).and
        (((k _ (Real.exp_pos _)).and ((k _ (Real.exp_pos _)).and (k _ (Real.exp_pos _)))).and
          ((k _ hb).and (k _ (by positivity)))))
  obtain ⟨lam₀, hlam₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hsmall
  refine ⟨b, b', hb, hbb, lam₀, hlam₀, R, fun h hh hhl sg hsg I hIU X hX hJ hJv => ?_⟩
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4, a5⟩, ⟨a6, a7, a8⟩, a9, a10⟩ := hsub ⟨hh, hhl⟩
  have hI := (measurableSet_branchSet_iff hsg hh I).1 hJ
  have hM : 0 < invDisorder h := by
    unfold invDisorder
    positivity
  refine (Space.intensityTail_iff X hM hJ hJv
    (F := fun _ r => ¬(b ≤ h * r ∧ h * r ≤ b')) (fun r => MeasurableSet.const _)).2 ?_
  have hIU' : ∀ v ∈ I, |v| ≤ U := fun v hv => abs_le.2 (hIU hv)
  have hend := fun (κ : ℝ → Measure Curve) hfin hc (a t : ℝ≥0∞) ha ht =>
    intensity_end (h := h) (ε := ε) (κ := κ) (I := I) (a := a) (t := t) hε'1 hε'2 hε
      (endTest_spec hb).1 (endTest_spec hb'0).2.1 (fun F => ((endTest_spec hb).2.2 F).1)
      (fun F => ((endTest_spec hb'0).2.2 F).2.1) hI hfin hc
      (fun v hv => (hρm (hIU hv).1).trans_eq (hmass v).symm) (fun v hv => hends v (hIU' v hv))
      ha ht
  -- the size at the energies of `I`
  have hsize : ∀ c : ℝ, 0 ≤ c → Real.exp (c * (1 + U)) ≤ R → ∀ v ∈ I,
      Real.exp (c * (1 + |v|)) ≤ R := fun c hc hcR v hv => by
    refine (Real.exp_le_exp.2 ?_).trans hcR
    have := hIU' v hv
    gcongr
  cases X with
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    have hside : R ≤ l * h := (div_le_iff₀ hh).1 hX
    refine hend (curveKernel sg h l) (fun v _ => (curveKernel_spec sg hh v).1)
      (fun v hv G hG => ?_) _ _ (intensity_torus_bad hsg hh hb hb'0 a9 a10 hI)
      (intensity_torus_total hsg hh hI)
    have h2 := h1 R v h (hsize C₂ (by linarith) ((le_max_left _ _).trans hR1) v hv) hh a1 sg hsg l
      hside G hG
    simp only [iteratedDeriv_zero, curveMean] at h2
    refine h2.trans (le_trans ?_ hR3)
    gcongr
    exact le_max_left _ _
  | plane =>
    have strip : ∀ c : ℝ, 0 < c → h ≤ Real.exp (-(c * (U + 4))) → ∀ v ∈ I,
        |v| + 3 < c⁻¹ * Real.log (1 / h) := by
      intro c hc hcs v hv
      have h2 := (Real.log_le_iff_le_exp hh).2 hcs
      rw [inv_mul_eq_div, lt_div_iff₀ hc, one_div, Real.log_inv]
      have h3 : (|v| + 3) * c ≤ (U + 3) * c := by
        have := hIU' v hv
        gcongr
      nlinarith
    have hκ := hker h hh a4
    have hI3 : I ⊆ {v | |v| + 3 < C₃⁻¹ * Real.log (1 / h)} := fun v hv => strip C₃ hC₃ a7 v hv
    have hI4 : I ⊆ {v | |v| + 3 < C₄⁻¹ * Real.log (1 / h)} := fun v hv => strip C₄ hC₄0 a8 v hv
    have hv4 := (hval h hh a5).2 sg hsg
    refine hend (limitKernel h) (fun v hv => hκ.finite v (hI3 hv)) (fun v hv G hG => ?_) _ _
      (intensity_plane_bad hh hb hb'0 a9 a10
        (hv4 I hI hI4 _ (intensity_weight_meas hb hb'0)))
      (intensity_plane_total hsg hh hI (fun v J hv hJm hJs => ?_) fun J hJI hJm => ?_)
    · have h2 := h1' R v h (hsize C₂' (by linarith) ((le_max_right _ _).trans hR1) v hv) hh a2 _ _
        hκ (hI3 hv) G hG
      simp only [iteratedDeriv_zero] at h2
      refine h2.trans (le_trans ?_ hR3)
      gcongr
      exact le_max_right _ _
    · exact (hcor h v hh a3 (strip C₀ hC₀0 a6 v hv).le sg hsg J hJm hJs).1
    · have h2 := hv4 J hJm (hJI.trans hI4) (fun _ => 1) measurable_const
      simpa only [lintegral_one, mul_one] using h2

end AndersonEdge
