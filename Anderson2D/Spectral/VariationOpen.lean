module

public import Anderson2D.Plane.Construct
public import Anderson2D.Spectral.Borel
public import Anderson2D.Spectral.Statistics
public import Anderson2D.Spectral.Frame
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The variation bound on open sets of the plane

(2.7) [bulk:variation] passes from the tori to the plane on open sets, §47 [sp:sec].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D

/-! ### The variation of an open set by continuous tests -/

section Tests

/-- The continuous functions on `ℝ` bounded by one that vanish off `G`. -/
def variationOpen_tests (G : Set ℝ) : Set C(ℝ, ℂ) :=
  {f | (∀ v, ‖f v‖ ≤ 1) ∧ ∀ v, v ∉ G → f v = 0}

/-- A test on `G` integrates to at most the variation of `G`. -/
private theorem variationOpen_test_le (μ : ComplexMeasure ℝ) {G : Set ℝ} (hG : IsOpen G)
    {f : C(ℝ, ℂ)} (hf : f ∈ variationOpen_tests G) :
    ‖μ.integral f (ContinuousLinearMap.mul ℝ ℂ)‖ₑ ≤ μ.variation G := by
  have hB : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  calc ‖μ.integral f (ContinuousLinearMap.mul ℝ ℂ)‖ₑ
      ≤ ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ * ∫⁻ v, ‖f v‖ₑ ∂μ.variation :=
        VectorMeasure.eNorm_integral_le_lintegral_eNorm
    _ ≤ 1 * ∫⁻ v, G.indicator (fun _ => (1 : ℝ≥0∞)) v ∂μ.variation := by
        refine mul_le_mul' hB (lintegral_mono fun v => ?_)
        by_cases hv : v ∈ G
        · rw [Set.indicator_of_mem hv, ← ofReal_norm]
          exact ENNReal.ofReal_le_one.2 (hf.1 v)
        · simp [Set.indicator_of_notMem hv, hf.2 v hv]
    _ = μ.variation G := by
        rw [one_mul, lintegral_indicator hG.measurableSet, setLIntegral_const, one_mul]

/-- The retraction `z / max(1, |z|)` onto the unit disc moves `z` closer than twice its distance
to any point of the disc. -/
private theorem variationOpen_retract (z w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖z / ((max 1 ‖z‖ : ℝ) : ℂ)‖ ≤ 1 ∧ ‖z / ((max 1 ‖z‖ : ℝ) : ℂ) - w‖ ≤ 2 * ‖z - w‖ := by
  have hm : 0 < max 1 ‖z‖ := lt_max_of_lt_left one_pos
  have hzw : ‖z‖ - 1 ≤ ‖z - w‖ := by linarith [norm_sub_norm_le z w]
  refine ⟨?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le, div_le_one hm]
    exact le_max_right _ _
  · have h1 : ‖z / ((max 1 ‖z‖ : ℝ) : ℂ) - z‖ = max 1 ‖z‖ - 1 := by
      have h2 : z / ((max 1 ‖z‖ : ℝ) : ℂ) - z = z * (((max 1 ‖z‖)⁻¹ - 1 : ℝ) : ℂ) := by
        push_cast
        ring
      have h3 : (max 1 ‖z‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
      rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
      rcases le_total ‖z‖ 1 with h | h
      · simp [max_eq_left h]
      · rw [max_eq_right h]
        have : ‖z‖ ≠ 0 := by linarith
        field_simp
        ring
    have h4 : max 1 ‖z‖ - 1 ≤ ‖z - w‖ := by
      rcases le_total ‖z‖ 1 with h | h
      · simp [max_eq_left h]
      · rwa [max_eq_right h]
    calc ‖z / ((max 1 ‖z‖ : ℝ) : ℂ) - w‖
        ≤ ‖z / ((max 1 ‖z‖ : ℝ) : ℂ) - z‖ + ‖z - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ‖z - w‖ := by rw [h1]; linarith

/-- A bounded Borel function vanishing off an open `G` is close in `L¹` to a test on `G`. -/
private theorem variationOpen_approx (ν : Measure ℝ) [IsFiniteMeasure ν] {G : Set ℝ}
    (hG : IsOpen G) {g : ℝ → ℂ} (hg : Integrable g ν) (hg1 : ∀ v, ‖g v‖ ≤ 1)
    (hg0 : ∀ v, v ∉ G → g v = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ variationOpen_tests G, ∫ v, ‖f v - g v‖ ∂ν ≤ ε := by
  obtain ⟨φ, -, hφ, hφc, hφi⟩ := hg.exists_hasCompactSupport_integral_sub_le
    (show 0 < ε / 4 by positivity)
  obtain ⟨K, hKG, hK, hKν⟩ := hG.measurableSet.exists_isClosed_sdiff_lt (measure_ne_top ν G)
    (ENNReal.ofReal_pos.2 (show 0 < ε / 2 by positivity)).ne'
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_continuous_zero_one_of_isClosed hG.isClosed_compl hK
    (Set.disjoint_left.2 fun v hv hv' => hv (hKG hv'))
  have hr := fun v => variationOpen_retract (φ v) (g v) (hg1 v)
  have hmc : Continuous fun v => ((max 1 ‖φ v‖ : ℝ) : ℂ) := by fun_prop
  have hfc : Continuous fun v => ((χ v : ℝ) : ℂ) * (φ v / ((max 1 ‖φ v‖ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp χ.continuous).mul (hφc.div hmc fun v =>
      Complex.ofReal_ne_zero.2 (lt_max_of_lt_left one_pos).ne')
  refine ⟨⟨_, hfc⟩, ⟨fun v => ?_, fun v hv => ?_⟩, ?_⟩
  · change ‖((χ v : ℝ) : ℂ) * (φ v / ((max 1 ‖φ v‖ : ℝ) : ℂ))‖ ≤ 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ v).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ v).2).trans (hr v).1
  · change ((χ v : ℝ) : ℂ) * (φ v / ((max 1 ‖φ v‖ : ℝ) : ℂ)) = 0
    rw [hχ0 hv]
    simp
  · have hpt : ∀ v, ‖((χ v : ℝ) : ℂ) * (φ v / ((max 1 ‖φ v‖ : ℝ) : ℂ)) - g v‖ ≤
        2 * ‖g v - φ v‖ + (G \ K).indicator (fun _ => (1 : ℝ)) v := by
      intro v
      by_cases hv : v ∈ G
      · have h1 : ‖((χ v : ℝ) : ℂ) * (φ v / ((max 1 ‖φ v‖ : ℝ) : ℂ)) -
            φ v / ((max 1 ‖φ v‖ : ℝ) : ℂ)‖ ≤ (G \ K).indicator (fun _ => (1 : ℝ)) v := by
          by_cases hvK : v ∈ K
          · rw [hχ1 hvK]
            simp [hvK]
          · rw [Set.indicator_of_mem (show v ∈ G \ K from ⟨hv, hvK⟩), ← sub_one_mul, norm_mul]
            have h2 : ‖((χ v : ℝ) : ℂ) - 1‖ ≤ 1 := by
              rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
                abs_le]
              constructor <;> linarith [(hχ v).1, (hχ v).2]
            exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans (hr v).1
        have h3 := (hr v).2
        rw [norm_sub_rev (φ v)] at h3
        linarith [norm_sub_le_norm_sub_add_norm_sub
          (((χ v : ℝ) : ℂ) * (φ v / ((max 1 ‖φ v‖ : ℝ) : ℂ)))
          (φ v / ((max 1 ‖φ v‖ : ℝ) : ℂ)) (g v)]
      · rw [hχ0 hv, hg0 v hv]
        simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, sub_zero, norm_zero]
        exact add_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have hms : MeasurableSet (G \ K) := hG.measurableSet.diff hK.measurableSet
    have hi1 : Integrable (fun v => 2 * ‖g v - φ v‖) ν := ((hg.sub hφi).norm).const_mul 2
    have hi2 : Integrable ((G \ K).indicator fun _ => (1 : ℝ)) ν :=
      (integrable_const _).indicator hms
    have hKr : ν.real (G \ K) ≤ ε / 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hKν.le
    calc ∫ v, ‖((χ v : ℝ) : ℂ) * (φ v / ((max 1 ‖φ v‖ : ℝ) : ℂ)) - g v‖ ∂ν
        ≤ ∫ v, (2 * ‖g v - φ v‖ + (G \ K).indicator (fun _ => (1 : ℝ)) v) ∂ν :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hi1.add hi2)
            (Eventually.of_forall hpt)
      _ = 2 * ∫ v, ‖g v - φ v‖ ∂ν + ν.real (G \ K) := by
          rw [integral_add hi1 hi2, integral_const_mul, integral_indicator hms, setIntegral_const,
            smul_eq_mul, mul_one]
      _ ≤ ε := by linarith

/-- The variation of an open set is approached by integrals of tests. -/
private theorem variationOpen_exists_test (μ : ComplexMeasure ℝ) {G : Set ℝ} (hG : IsOpen G)
    {a : ℝ≥0∞} (ha : a < μ.variation G) :
    ∃ f ∈ variationOpen_tests G, a < ‖μ.integral f (ContinuousLinearMap.mul ℝ ℂ)‖ₑ := by
  classical
  obtain ⟨P, hPG, hPd, hPm, hPa⟩ := μ.exists_lt_sum_of_lt_variation hG.measurableSet ha
  set s : Set ℝ → ℂ := fun p => star (μ p) / ((‖μ p‖ : ℝ) : ℂ) with hs
  have hs1 : ∀ p, ‖s p‖ ≤ 1 := fun p => by
    rw [hs]
    simp only [norm_div, norm_star, Complex.norm_real, norm_norm]
    exact div_self_le_one _
  have hsμ : ∀ p, s p * μ p = ((‖μ p‖ : ℝ) : ℂ) := fun p => by
    rcases eq_or_ne (μ p) 0 with h | h
    · simp [h]
    · have h' : ((‖μ p‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
      rw [hs]
      simp only [Complex.star_def]
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self h', mul_one]
  set g : ℝ → ℂ := fun v => ∑ p ∈ P, p.indicator (fun _ => s p) v with hg
  have hgi : ∀ p ∈ P, Integrable (p.indicator fun _ => s p) μ.variation := fun p hp =>
    (integrable_const _).indicator (hPm p hp)
  have hgI : Integrable g μ.variation := integrable_finsetSum P hgi
  have hg1 : ∀ v, ‖g v‖ ≤ 1 := fun v => by
    by_cases h : ∃ p ∈ P, v ∈ p
    · obtain ⟨p, hp, hvp⟩ := h
      have h1 : g v = s p := by
        have h2 : g v = p.indicator (fun _ => s p) v :=
          Finset.sum_eq_single_of_mem p hp fun q hq hqp => Set.indicator_of_notMem
            (fun hvq => Set.disjoint_left.1 (hPd hq hp hqp) hvq hvp) _
        rw [h2, Set.indicator_of_mem hvp]
      rw [h1]
      exact hs1 p
    · push Not at h
      have h1 : g v = 0 := Finset.sum_eq_zero fun p hp => Set.indicator_of_notMem (h p hp) _
      simp [h1]
  have hg0 : ∀ v, v ∉ G → g v = 0 := fun v hv =>
    Finset.sum_eq_zero fun p hp => Set.indicator_of_notMem (fun h => hv (hPG p hp h)) _
  have hgint : μ.integral g (ContinuousLinearMap.mul ℝ ℂ) = ((∑ p ∈ P, ‖μ p‖ : ℝ) : ℂ) := by
    rw [hg, VectorMeasure.integral_finsetSum P hgi, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [VectorMeasure.integral_indicator_const _ (hPm p hp), ContinuousLinearMap.mul_apply', hsμ]
  have hPsum : ∑ p ∈ P, ‖μ p‖ₑ = ENNReal.ofReal (∑ p ∈ P, ‖μ p‖) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
    exact Finset.sum_congr rfl fun p _ => (ofReal_norm _).symm
  rw [hPsum] at hPa
  set T := ∑ p ∈ P, ‖μ p‖ with hT
  have haT : a.toReal < T := (ENNReal.lt_ofReal_iff_toReal_lt hPa.ne_top).1 hPa
  obtain ⟨f, hf, hfg⟩ := variationOpen_approx μ.variation hG hgI hg1 hg0
    (show 0 < (T - a.toReal) / 2 by linarith)
  refine ⟨f, hf, ?_⟩
  have hfI : Integrable f μ.variation := Integrable.of_bound f.continuous.aestronglyMeasurable 1
    (Eventually.of_forall hf.1)
  have h1 : ‖μ.integral f (ContinuousLinearMap.mul ℝ ℂ) - ((T : ℝ) : ℂ)‖ ≤
      (T - a.toReal) / 2 := by
    rw [← hgint, ← VectorMeasure.integral_fun_sub hfI hgI]
    refine (VectorMeasure.norm_integral_le_integral_norm).trans (le_trans ?_ hfg)
    exact mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : T ≤ ‖μ.integral f (ContinuousLinearMap.mul ℝ ℂ)‖ + (T - a.toReal) / 2 := by
    have h3 := norm_sub_norm_le ((T : ℝ) : ℂ) (μ.integral f (ContinuousLinearMap.mul ℝ ℂ))
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hT0] at h3
    linarith
  rw [← ofReal_norm, ENNReal.lt_ofReal_iff_toReal_lt hPa.ne_top]
  linarith

/-- The integral of a test depends continuously on the test, for locally uniform convergence. -/
private theorem variationOpen_continuous (μ : ComplexMeasure ℝ) (G : Set ℝ) :
    Continuous fun f : variationOpen_tests G =>
      μ.integral (f : C(ℝ, ℂ)) (ContinuousLinearMap.mul ℝ ℂ) := by
  refine continuous_iff_continuousAt.2 fun f => ?_
  refine VectorMeasure.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (Eventually.of_forall fun h => (h : C(ℝ, ℂ)).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun h => Eventually.of_forall h.property.1) (integrable_const _)
    (Eventually.of_forall fun v => ?_)
  exact ((continuous_eval_const v).comp continuous_subtypeVal).tendsto f

/-- The zero function is a test. -/
instance variationOpen_nonempty (G : Set ℝ) : Nonempty (variationOpen_tests G) :=
  ⟨⟨0, fun v => by simp, fun _ _ => rfl⟩⟩

/-- One countable family of tests computes the variation of `G` for every complex measure. -/
private theorem variationOpen_eq_iSup (μ : ComplexMeasure ℝ) {G : Set ℝ} (hG : IsOpen G) :
    μ.variation G = ⨆ k, ‖μ.integral
      (TopologicalSpace.denseSeq (variationOpen_tests G) k : C(ℝ, ℂ))
        (ContinuousLinearMap.mul ℝ ℂ)‖ₑ := by
  refine le_antisymm (le_of_forall_lt fun a ha => ?_)
    (iSup_le fun k => variationOpen_test_le μ hG (Subtype.prop _))
  obtain ⟨f, hf, haf⟩ := variationOpen_exists_test μ hG ha
  refine haf.trans_le ?_
  refine (TopologicalSpace.denseRange_denseSeq (variationOpen_tests G)).induction_on
    (p := fun h => ‖μ.integral (h : C(ℝ, ℂ)) (ContinuousLinearMap.mul ℝ ℂ)‖ₑ ≤ _) ⟨f, hf⟩
    (isClosed_le (variationOpen_continuous μ G).eNorm continuous_const) fun k => ?_
  exact le_iSup (fun k => ‖μ.integral
      (TopologicalSpace.denseSeq (variationOpen_tests G) k : C(ℝ, ℂ))
        (ContinuousLinearMap.mul ℝ ℂ)‖ₑ) k

end Tests

/-- A test as a bounded continuous function. -/
def variationOpen_bdd {G : Set ℝ} (f : variationOpen_tests G) :
    BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (f : C(ℝ, ℂ)) (f : C(ℝ, ℂ)).continuous 1
    f.property.1

/-- §3 [sec:spectral]: the variation of the plane spectral kernel on an open set is measurable in
the sample. -/
theorem variationOpen_measurable (M : ℝ) (x y : Plane) {G : Set ℝ}
    (hG : IsOpen G) : Measurable fun ω => (spectralKernel M ω y x).variation G := by
  simp only [variationOpen_eq_iSup _ hG]
  exact Measurable.iSup fun k => (construct_measurable_integral M (variationOpen_bdd
    (TopologicalSpace.denseSeq (variationOpen_tests G) k)) x y).eNorm

/-! ### The torus side -/

/-- The wrap-around distance of two integers at distance at most half the side. -/
private theorem variationOpen_cyclicDist {l : ℕ} [NeZero l] {a b : ℤ}
    (h : 2 * (a - b).natAbs ≤ l) :
    cyclicDist (a : ZMod l) (b : ZMod l) = (a - b).natAbs := by
  have hl : 0 < l := NeZero.pos l
  have h1 : ∀ d : ℤ, 0 ≤ d → 2 * d ≤ l → ((d : ZMod l).val : ℤ) = d := fun d hd hdl => by
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt hd (by omega)
  have h2 : ∀ d : ℤ, 0 < d → 2 * d ≤ l → (((-d : ℤ) : ZMod l).val : ℤ) = l - d :=
    fun d hd hdl => by
      rw [ZMod.val_intCast, ← Int.add_emod_right]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      ring
  rw [cyclicDist, ← Int.cast_sub, ← Int.cast_sub]
  rcases lt_trichotomy (a - b) 0 with hd | hd | hd
  · have h3 := h1 (b - a) (by omega) (by omega)
    have h4 := h2 (b - a) (by omega) (by omega)
    rw [neg_sub] at h4
    omega
  · have h3 : b - a = 0 := by omega
    simp [hd, h3]
  · have h3 := h1 (a - b) (by omega) (by omega)
    have h4 := h2 (a - b) (by omega) (by omega)
    rw [neg_sub] at h4
    omega

/-- On a side at least twice the plane distance, the torus distance is the plane distance. -/
theorem variationOpen_torusDist {l : ℕ} [NeZero l] {x y : Plane} (h : 2 * planeDist x y ≤ l) :
    torusDist (torusSite l x) (torusSite l y) = planeDist x y := by
  rw [planeDist] at h
  rw [torusDist, planeDist, torusSite, torusSite, variationOpen_cyclicDist (by omega),
    variationOpen_cyclicDist (by omega)]

/-- The frame integral of a test on `G` is at most the frame variation on `G`. -/
private theorem variationOpen_frame_le {l : ℕ} [NeZero l] {G : Set ℝ} {f : C(ℝ, ℂ)}
    (hf : f ∈ variationOpen_tests G) (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (x y : Site l) : ‖frameIntegral f v U x y‖ ≤ frameVariation G v U x y := by
  classical
  rw [frameIntegral, frameVariation]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  split_ifs with h
  · exact mul_le_of_le_one_left (norm_nonneg _) (hf.1 _)
  · simp [hf.2 _ h]

/-- Lower semicontinuity along the centred tori: the plane variation on an open set is at most the
lower limit of the torus variations. -/
theorem variationOpen_le_liminf {M : ℝ} {ω : Plane → ℝ}
    {v : ∀ n : ℕ, Site (n + 1) → ℝ} {U : ∀ n : ℕ, Matrix (Site (n + 1)) (Site (n + 1)) ℂ}
    (hU : ∀ n, simpleFrame M (planeSquare (n + 1) ω 0) (v n) (U n)) (x y : Plane) {G : Set ℝ}
    (hG : IsOpen G) :
    (spectralKernel M ω y x).variation G ≤ liminf (fun n => ENNReal.ofReal
      (frameVariation G (v n) (U n) (torusSite (n + 1) x) (torusSite (n + 1) y))) atTop := by
  rw [variationOpen_eq_iSup _ hG]
  refine iSup_le fun k => ?_
  set f := TopologicalSpace.denseSeq (variationOpen_tests G) k
  have h := (construct_tendsto_frameIntegral M ω v U (fun n => (hU n).2.1) (fun n => (hU n).2.2)
    (variationOpen_bdd f) x y).eNorm
  refine h.liminf_eq.symm.le.trans (liminf_le_liminf (Eventually.of_forall fun n => ?_))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (variationOpen_frame_le f.property _ _ _ _)

/-- §47 [sp:sec], open sets: the variation on an open `G ⊆ I_κ` is measurable and obeys the
torus bound of (2.7) [bulk:variation]. -/
theorem planeVariation_lintegral_open {κ c C C₀ M : ℝ} (hM : 0 < M)
    (hT : ∀ (l : ℕ) [NeZero l] (x y : Site l) (J : Set ℝ), MeasurableSet J → J ⊆ bulk κ →
      variationBound M c C C₀ J x y)
    (x y : Plane) {G : Set ℝ} (hG : IsOpen G) (hGκ : G ⊆ bulk κ) :
    Measurable (fun ω => (spectralKernel M ω y x).variation G) ∧
      ∫⁻ ω, (spectralKernel M ω y x).variation G ∂planeLaw ≤ ENNReal.ofReal (C * Real.sqrt M *
        ∫ v in G, Real.exp (-c * (planeDist x y : ℝ) / Real.exp (C₀ * scale M v))) := by
  refine ⟨variationOpen_measurable M x y hG, ?_⟩
  choose D V _ hVi hV _ hVle using fun n : ℕ =>
    hT (n + 1) (torusSite (n + 1) x) (torusSite (n + 1) y) G hG.measurableSet hGκ
  have hmp := fun n : ℕ => measurePreserving_planeSquare (n + 1) 0
  -- the torus statistics are nonnegative
  have hV0 : ∀ n, 0 ≤ᵐ[noiseLaw (n + 1)] V n := fun n => by
    filter_upwards [hV n] with ω hω
    obtain ⟨⟨v, U, h⟩, hall⟩ := hω
    rw [(hall v U h).2.2]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp
  -- almost surely the plane variation is at most the lower limit of the torus statistics
  have hpt : ∀ᵐ ω ∂planeLaw, (spectralKernel M ω y x).variation G ≤
      liminf (fun n => ENNReal.ofReal (V n (planeSquare (n + 1) ω 0))) atTop := by
    have h1 : ∀ᵐ ω ∂planeLaw, ∀ n : ℕ, ∃ (v : Site (n + 1) → ℝ)
        (U : Matrix (Site (n + 1)) (Site (n + 1)) ℂ),
          simpleFrame M (planeSquare (n + 1) ω 0) v U :=
      ae_all_iff.2 fun n => (hmp n).quasiMeasurePreserving.ae (ae_exists_simpleFrame hM)
    have h2 := ae_all_iff.2 fun n => (hmp n).quasiMeasurePreserving.ae (hV n)
    filter_upwards [h1, h2] with ω hω1 hω2
    choose v U hU using hω1
    refine (variationOpen_le_liminf hU x y hG).trans_eq ?_
    simp only [fun n => ((hω2 n).2 (v n) (U n) (hU n)).2.2]
  have hm : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal (V n ω)) (noiseLaw (n + 1)) := fun n =>
    (hVi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hm' : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal (V n (planeSquare (n + 1) ω 0)))
      planeLaw := fun n => (hm n).comp_quasiMeasurePreserving (hmp n).quasiMeasurePreserving
  have hint : ∀ n, ∫⁻ ω, ENNReal.ofReal (V n (planeSquare (n + 1) ω 0)) ∂planeLaw =
      ENNReal.ofReal (∫ ω, V n ω ∂noiseLaw (n + 1)) := fun n => by
    rw [ofReal_integral_eq_lintegral_ofReal (hVi n) (hV0 n), ← (hmp n).map_eq,
      lintegral_map' ((hmp n).map_eq ▸ hm n) (hmp n).measurable.aemeasurable]
  calc ∫⁻ ω, (spectralKernel M ω y x).variation G ∂planeLaw
      ≤ ∫⁻ ω, liminf (fun n => ENNReal.ofReal (V n (planeSquare (n + 1) ω 0))) atTop ∂planeLaw :=
        lintegral_mono_ae hpt
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (V n (planeSquare (n + 1) ω 0)) ∂planeLaw) atTop :=
        lintegral_liminf_le' hm'
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (C * Real.sqrt M *
          ∫ v in G, Real.exp (-c * (planeDist x y : ℝ) / Real.exp (C₀ * scale M v)))) atTop := by
        refine liminf_le_liminf ?_
        filter_upwards [eventually_ge_atTop (2 * planeDist x y)] with n hn
        have h := hVle n
        rw [variationOpen_torusDist (hn.trans n.le_succ)] at h
        rw [hint n]
        exact ENNReal.ofReal_le_ofReal h
    _ = _ := liminf_const _

end Anderson2D
