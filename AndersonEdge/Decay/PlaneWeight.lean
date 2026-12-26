module

public import Anderson2D.Plane.Parseval
public import Anderson2D.Spectral.SimplePlane
public import Anderson2D.Spectral.VariationOpen
public import AndersonEdge.Bridge
public import AndersonEdge.Count.Averaging
public import AndersonEdge.Count.TorusTally

/-!
# Passage of block spectral measures to the plane

The plane argument of §4.5 [ext:3.5] with a general density `w` in the energy. It gives
(4.2) [fmm:corr] with a constant density, (2.18) [main:variation] with a decaying one, and
(10.3) [disp:two-cuts:3] with two different constants on and off the window.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The restriction of a torus function to a finite set of the plane, read periodically. -/
def pullOn {l : ℕ} [NeZero l] (ψ : Site l → ℂ) (x : Plane) : ℂ := ψ ((x.1 : ZMod l), (x.2 : ZMod l))

/-- The Hilbert–Schmidt valued measure `P_X 1(H) P_Y`, §4.5 [ext:3.5], for a kernel `μ`. -/
def blockMeasure (μ : Plane → Plane → ComplexMeasure ℝ) (X Y : Finset Plane) :
    VectorMeasure ℝ (EuclideanSpace ℂ (X × Y)) :=
  ∑ p : X × Y, (μ p.1 p.2).mapRange
    (AddMonoidHom.mk' (fun c : ℂ => EuclideanSpace.single p c) fun a b => by
      ext q; by_cases h : q = p <;> simp [h])
    (by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q => ?_)
      by_cases h : q = p
      · subst h; simpa using continuous_id'
      · simpa [h] using continuous_const)

/-- The value of the block measure on a set, entry by entry. -/
theorem blockMeasure_apply (μ : Plane → Plane → ComplexMeasure ℝ) (X Y : Finset Plane) (J : Set ℝ)
    (p : X × Y) : blockMeasure μ X Y J p = μ p.1 p.2 J := by
  classical
  have h : ∀ s : Finset (X × Y), (∑ q ∈ s, (μ q.1 q.2 J • EuclideanSpace.single q (1 : ℂ) :
      EuclideanSpace ℂ (X × Y))) p = ∑ q ∈ s, if p = q then μ q.1 q.2 J else 0 := fun s => by
    simp [Pi.single_apply]
  have h1 : blockMeasure μ X Y J =
      ∑ q : X × Y, (μ q.1 q.2 J • EuclideanSpace.single q (1 : ℂ) : EuclideanSpace ℂ (X × Y)) := by
    rw [blockMeasure, sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [VectorMeasure.mapRange_apply]
    ext i
    by_cases hi : i = q <;> simp [hi]
  rw [h1, h]
  simp

/-- For one site at each end the variation is the scalar one, §4.5 [ext:3.5]. -/
theorem blockMeasure_singleton (μ : Plane → Plane → ComplexMeasure ℝ) (x y : Plane) (J : Set ℝ) :
    (blockMeasure μ {x} {y}).variation J = (μ x y).variation J := by
  have h : ∀ E, ‖blockMeasure μ {x} {y} E‖ₑ = ‖μ x y E‖ₑ := fun E => by
    rw [← ofReal_norm, ← ofReal_norm, EuclideanSpace.norm_eq]
    congr 1
    simp only [blockMeasure_apply]
    rw [Fintype.sum_prod_type, Finset.sum_coe_sort {x} fun a => ∑ b : ({y} : Finset Plane),
      ‖μ a b E‖ ^ 2, Finset.sum_singleton, Finset.sum_coe_sort {y} fun b => ‖μ x b E‖ ^ 2,
      Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)]
  refine congrArg (fun ν : Measure ℝ => ν J) (le_antisymm ?_ ?_)
  · exact VectorMeasure.variation_le_of_forall_eNorm_le fun E _ =>
      (h E).trans_le (VectorMeasure.eNorm_measure_le_variation _ E)
  · exact VectorMeasure.variation_le_of_forall_eNorm_le fun E _ =>
      (h E).symm.trans_le (VectorMeasure.eNorm_measure_le_variation _ E)

/-! ### The variation of an open set by continuous tests with values in a Euclidean space -/

section Tests

variable {ι : Type*} [Fintype ι]

/-- The bilinear pairing `∑ a_p b_p` of two arrays, by which a matrix-valued test acts on a
matrix-valued measure, §4.5 [ext:3.5]. -/
def planeWeight_pair (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι →L[ℝ] ℂ :=
  ∑ p, (ContinuousLinearMap.mul ℝ ℂ).bilinearComp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℂ) p)
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℂ) p)

private theorem planeWeight_pair_apply (a b : EuclideanSpace ℂ ι) :
    planeWeight_pair ι a b = ∑ p, a p * b p := by
  simp [planeWeight_pair]

/-- The Cauchy–Schwarz inequality for the pairing. -/
private theorem planeWeight_pair_le (a b : EuclideanSpace ℂ ι) :
    ‖planeWeight_pair ι a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [planeWeight_pair_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private theorem planeWeight_pair_norm : ‖planeWeight_pair ι‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun a b => by
    rw [one_mul]; exact planeWeight_pair_le a b

/-- The variation of a vector measure is finite when its entries are complex measures. -/
private theorem planeWeight_finite {μ : VectorMeasure ℝ (EuclideanSpace ℂ ι)}
    {m : ι → ComplexMeasure ℝ} (h : ∀ s p, μ s p = m p s) : IsFiniteMeasure μ.variation := by
  have hf : ∀ p, IsFiniteMeasure (m p).variation := fun p =>
    Anderson2D.ComplexMeasure.isFiniteMeasure_variation (m p)
  have h1 : μ.variation ≤ ∑ p, (m p).variation := by
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun E _ => ?_
    have h2 : ‖μ E‖ ≤ ∑ p, ‖m p E‖ := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
      simp only [h]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    rw [sum_apply]
    calc ‖μ E‖ₑ ≤ ENNReal.ofReal (∑ p, ‖m p E‖) := by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h2
      _ = ∑ p, ‖m p E‖ₑ := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
          exact Finset.sum_congr rfl fun p _ => ofReal_norm _
      _ ≤ _ := Finset.sum_le_sum fun p _ => VectorMeasure.eNorm_measure_le_variation _ _
  exact isFiniteMeasure_of_le _ h1

/-- The variation of an entry is at most the variation of the vector measure. -/
private theorem planeWeight_entry_le {μ : VectorMeasure ℝ (EuclideanSpace ℂ ι)}
    {m : ι → ComplexMeasure ℝ} (h : ∀ s p, μ s p = m p s) (p : ι) :
    (m p).variation ≤ μ.variation := by
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun E _ => ?_
  refine le_trans ?_ (VectorMeasure.eNorm_measure_le_variation μ E)
  rw [← h, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le _ p)

/-- The integral of a vector-valued function is the sum of the integrals of its entries. -/
private theorem planeWeight_integral {μ : VectorMeasure ℝ (EuclideanSpace ℂ ι)}
    {m : ι → ComplexMeasure ℝ} (h : ∀ s p, μ s p = m p s) {f : ℝ → EuclideanSpace ℂ ι}
    (hf : Integrable f μ.variation) :
    μ.integral f (planeWeight_pair ι) =
      ∑ p, (m p).integral (fun v => f v p) (ContinuousLinearMap.mul ℝ ℂ) := by
  classical
  have hfin := planeWeight_finite h
  have hfin' : ∀ p, IsFiniteMeasure (m p).variation := fun p =>
    Anderson2D.ComplexMeasure.isFiniteMeasure_variation (m p)
  have hle := planeWeight_entry_le h
  have hI : ∀ {f : ℝ → EuclideanSpace ℂ ι}, Integrable f μ.variation → ∀ p,
      Integrable (fun v => f v p) (m p).variation := fun hf p =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℂ) p).integrable_comp hf).mono_measure (hle p)
  refine Integrable.induction (fun f => μ.integral f (planeWeight_pair ι) =
    ∑ p, (m p).integral (fun v => f v p) (ContinuousLinearMap.mul ℝ ℂ)) ?_ ?_ ?_ ?_ hf
  · intro c s hs _
    rw [VectorMeasure.integral_indicator_const _ hs, planeWeight_pair_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : (fun v => (s.indicator (fun _ => c) v) p) = s.indicator fun _ => c p := by
      ext v; by_cases hv : v ∈ s <;> simp [hv]
    rw [h1, VectorMeasure.integral_indicator_const _ hs, h, ContinuousLinearMap.mul_apply']
  · intro f g _ hf hg h1 h2
    rw [VectorMeasure.integral_add hf hg, h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← VectorMeasure.integral_fun_add (hI hf p) (hI hg p)]
    rfl
  · refine isClosed_eq VectorMeasure.continuous_integral (continuous_finsetSum _ fun p _ => ?_)
    refine LipschitzWith.continuous (K := 1) fun f g => ?_
    refine (VectorMeasure.edist_integral_le_lintegral_edist (hI (L1.integrable_coeFn f) p)
      (hI (L1.integrable_coeFn g) p)).trans ?_
    have hB : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
    rw [L1.edist_def]
    refine mul_le_mul' hB ((lintegral_mono' (hle p) fun v => ?_))
    simp only [edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (f v - g v) p)
  · intro f g hfg _ h1
    rw [← VectorMeasure.integral_congr_ae hfg, h1]
    refine Finset.sum_congr rfl fun p _ => VectorMeasure.integral_congr_ae ?_
    exact (Measure.absolutelyContinuous_of_le (hle p)).ae_le
      (hfg.mono fun v hv => congrArg (fun a : EuclideanSpace ℂ ι => a p) hv)

/-- The continuous matrix-valued tests of norm at most one that vanish off `G`,
§4.5 [ext:3.5]. -/
def planeWeight_tests (ι : Type*) [Fintype ι] (G : Set ℝ) : Set C(ℝ, EuclideanSpace ℂ ι) :=
  {f | (∀ v, ‖f v‖ ≤ 1) ∧ ∀ v, v ∉ G → f v = 0}

/-- A test on `G` integrates to at most the variation of `G`. -/
private theorem planeWeight_test_le (μ : VectorMeasure ℝ (EuclideanSpace ℂ ι)) {G : Set ℝ}
    (hG : IsOpen G) {f : C(ℝ, EuclideanSpace ℂ ι)} (hf : f ∈ planeWeight_tests ι G) :
    ‖μ.integral f (planeWeight_pair ι)‖ₑ ≤ μ.variation G := by
  have hB : ‖planeWeight_pair ι‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 planeWeight_pair_norm
  calc ‖μ.integral f (planeWeight_pair ι)‖ₑ
      ≤ ‖planeWeight_pair ι‖ₑ * ∫⁻ v, ‖f v‖ₑ ∂μ.variation :=
        VectorMeasure.eNorm_integral_le_lintegral_eNorm
    _ ≤ 1 * ∫⁻ v, G.indicator (fun _ => (1 : ℝ≥0∞)) v ∂μ.variation := by
        refine mul_le_mul' hB (lintegral_mono fun v => ?_)
        by_cases hv : v ∈ G
        · rw [Set.indicator_of_mem hv, ← ofReal_norm]
          exact ENNReal.ofReal_le_one.2 (hf.1 v)
        · simp [Set.indicator_of_notMem hv, hf.2 v hv]
    _ = μ.variation G := by
        rw [one_mul, lintegral_indicator hG.measurableSet, setLIntegral_const, one_mul]

/-- The retraction `z / max(1, ‖z‖)` onto the unit ball moves `z` closer than twice its distance
to any point of the ball. -/
private theorem planeWeight_retract (z w : EuclideanSpace ℂ ι) (hw : ‖w‖ ≤ 1) :
    ‖(max 1 ‖z‖)⁻¹ • z‖ ≤ 1 ∧ ‖(max 1 ‖z‖)⁻¹ • z - w‖ ≤ 2 * ‖z - w‖ := by
  have hm : 0 < max 1 ‖z‖ := lt_max_of_lt_left one_pos
  have hzw : ‖z‖ - 1 ≤ ‖z - w‖ := by linarith [norm_sub_norm_le z w]
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm.le), inv_mul_le_one₀ hm]
    exact le_max_right _ _
  · have h1 : ‖(max 1 ‖z‖)⁻¹ • z - z‖ = max 1 ‖z‖ - 1 := by
      have h2 : (max 1 ‖z‖)⁻¹ • z - z = ((max 1 ‖z‖)⁻¹ - 1) • z := by rw [sub_smul, one_smul]
      have h3 : (max 1 ‖z‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
      rw [h2, norm_smul, Real.norm_of_nonpos (by linarith)]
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
    calc ‖(max 1 ‖z‖)⁻¹ • z - w‖
        ≤ ‖(max 1 ‖z‖)⁻¹ • z - z‖ + ‖z - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ‖z - w‖ := by rw [h1]; linarith

/-- A bounded Borel function vanishing off an open `G` is close in `L¹` to a test on `G`. -/
private theorem planeWeight_approx (ν : Measure ℝ) [IsFiniteMeasure ν] {G : Set ℝ}
    (hG : IsOpen G) {g : ℝ → EuclideanSpace ℂ ι} (hg : Integrable g ν) (hg1 : ∀ v, ‖g v‖ ≤ 1)
    (hg0 : ∀ v, v ∉ G → g v = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ planeWeight_tests ι G, ∫ v, ‖f v - g v‖ ∂ν ≤ ε := by
  obtain ⟨φ, -, hφ, hφc, hφi⟩ := hg.exists_hasCompactSupport_integral_sub_le
    (show 0 < ε / 4 by positivity)
  obtain ⟨K, hKG, hK, hKν⟩ := hG.measurableSet.exists_isClosed_sdiff_lt (measure_ne_top ν G)
    (ENNReal.ofReal_pos.2 (show 0 < ε / 2 by positivity)).ne'
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_continuous_zero_one_of_isClosed hG.isClosed_compl hK
    (Set.disjoint_left.2 fun v hv hv' => hv (hKG hv'))
  have hr := fun v => planeWeight_retract (φ v) (g v) (hg1 v)
  have hfc : Continuous fun v => χ v • ((max 1 ‖φ v‖)⁻¹ • φ v) :=
    χ.continuous.smul (((continuous_const.max hφc.norm).inv₀ fun v =>
      (lt_max_of_lt_left one_pos).ne').smul hφc)
  refine ⟨⟨_, hfc⟩, ⟨fun v => ?_, fun v hv => ?_⟩, ?_⟩
  · change ‖χ v • ((max 1 ‖φ v‖)⁻¹ • φ v)‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (hχ v).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ v).2).trans (hr v).1
  · change χ v • ((max 1 ‖φ v‖)⁻¹ • φ v) = 0
    rw [hχ0 hv]
    simp
  · have hpt : ∀ v, ‖χ v • ((max 1 ‖φ v‖)⁻¹ • φ v) - g v‖ ≤
        2 * ‖g v - φ v‖ + (G \ K).indicator (fun _ => (1 : ℝ)) v := by
      intro v
      by_cases hv : v ∈ G
      · have h1 : ‖χ v • ((max 1 ‖φ v‖)⁻¹ • φ v) - (max 1 ‖φ v‖)⁻¹ • φ v‖ ≤
            (G \ K).indicator (fun _ => (1 : ℝ)) v := by
          by_cases hvK : v ∈ K
          · rw [hχ1 hvK]
            simp [hvK]
          · rw [Set.indicator_of_mem (show v ∈ G \ K from ⟨hv, hvK⟩)]
            have h2 : χ v • ((max 1 ‖φ v‖)⁻¹ • φ v) - (max 1 ‖φ v‖)⁻¹ • φ v =
                (χ v - 1) • ((max 1 ‖φ v‖)⁻¹ • φ v) := by rw [sub_smul, one_smul]
            have h3 : ‖χ v - 1‖ ≤ 1 := by
              rw [Real.norm_eq_abs, abs_le]
              constructor <;> linarith [(hχ v).1, (hχ v).2]
            rw [h2, norm_smul]
            exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans (hr v).1
        have h3 := (hr v).2
        rw [norm_sub_rev (φ v)] at h3
        linarith [norm_sub_le_norm_sub_add_norm_sub
          (χ v • ((max 1 ‖φ v‖)⁻¹ • φ v)) ((max 1 ‖φ v‖)⁻¹ • φ v) (g v)]
      · rw [hχ0 hv, hg0 v hv]
        simp only [Pi.zero_apply, zero_smul, sub_zero, norm_zero]
        exact add_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have hms : MeasurableSet (G \ K) := hG.measurableSet.diff hK.measurableSet
    have hi1 : Integrable (fun v => 2 * ‖g v - φ v‖) ν := ((hg.sub hφi).norm).const_mul 2
    have hi2 : Integrable ((G \ K).indicator fun _ => (1 : ℝ)) ν :=
      (integrable_const _).indicator hms
    have hKr : ν.real (G \ K) ≤ ε / 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hKν.le
    calc ∫ v, ‖χ v • ((max 1 ‖φ v‖)⁻¹ • φ v) - g v‖ ∂ν
        ≤ ∫ v, (2 * ‖g v - φ v‖ + (G \ K).indicator (fun _ => (1 : ℝ)) v) ∂ν :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (hi1.add hi2) (Filter.Eventually.of_forall hpt)
      _ = 2 * ∫ v, ‖g v - φ v‖ ∂ν + ν.real (G \ K) := by
          rw [integral_add hi1 hi2, integral_const_mul, integral_indicator hms, setIntegral_const,
            smul_eq_mul, mul_one]
      _ ≤ ε := by linarith

/-- The variation of an open set is approached by integrals of tests. -/
private theorem planeWeight_exists_test (μ : VectorMeasure ℝ (EuclideanSpace ℂ ι))
    [IsFiniteMeasure μ.variation] {G : Set ℝ} (hG : IsOpen G)
    {a : ℝ≥0∞} (ha : a < μ.variation G) :
    ∃ f ∈ planeWeight_tests ι G, a < ‖μ.integral f (planeWeight_pair ι)‖ₑ := by
  classical
  obtain ⟨P, hPG, hPd, hPm, hPa⟩ := μ.exists_lt_sum_of_lt_variation hG.measurableSet ha
  set s : Set ℝ → EuclideanSpace ℂ ι :=
    fun p => ‖μ p‖⁻¹ • WithLp.toLp 2 fun i => star (μ p i) with hs
  have hstar : ∀ p, ‖(WithLp.toLp 2 fun i => star (μ p i) : EuclideanSpace ℂ ι)‖ = ‖μ p‖ :=
    fun p => by simp [EuclideanSpace.norm_eq]
  have hs1 : ∀ p, ‖s p‖ ≤ 1 := fun p => by
    rw [hs]
    simp only [norm_smul, hstar, norm_inv, norm_norm]
    exact inv_mul_le_one
  have hsμ : ∀ p, planeWeight_pair ι (s p) (μ p) = ((‖μ p‖ : ℝ) : ℂ) := fun p => by
    have h1 : planeWeight_pair ι (WithLp.toLp 2 fun i => star (μ p i)) (μ p) =
        ((‖μ p‖ ^ 2 : ℝ) : ℂ) := by
      rw [planeWeight_pair_apply, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.ofReal_pow, ← Complex.conj_mul']
      rfl
    rw [hs]
    simp only [map_smul, smul_apply, h1, Complex.real_smul]
    rw [← Complex.ofReal_mul]
    congr 1
    rcases eq_or_ne ‖μ p‖ 0 with h | h
    · simp [h]
    · field_simp
  set g : ℝ → EuclideanSpace ℂ ι := fun v => ∑ p ∈ P, p.indicator (fun _ => s p) v with hg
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
  have hgint : μ.integral g (planeWeight_pair ι) = ((∑ p ∈ P, ‖μ p‖ : ℝ) : ℂ) := by
    rw [hg, VectorMeasure.integral_finsetSum P hgi, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [VectorMeasure.integral_indicator_const _ (hPm p hp), hsμ]
  have hPsum : ∑ p ∈ P, ‖μ p‖ₑ = ENNReal.ofReal (∑ p ∈ P, ‖μ p‖) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
    exact Finset.sum_congr rfl fun p _ => (ofReal_norm _).symm
  rw [hPsum] at hPa
  set T := ∑ p ∈ P, ‖μ p‖ with hT
  have haT : a.toReal < T := (ENNReal.lt_ofReal_iff_toReal_lt hPa.ne_top).1 hPa
  obtain ⟨f, hf, hfg⟩ := planeWeight_approx μ.variation hG hgI hg1 hg0
    (show 0 < (T - a.toReal) / 2 by linarith)
  refine ⟨f, hf, ?_⟩
  have hfI : Integrable f μ.variation := Integrable.of_bound f.continuous.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hf.1)
  have h1 : ‖μ.integral f (planeWeight_pair ι) - ((T : ℝ) : ℂ)‖ ≤ (T - a.toReal) / 2 := by
    rw [← hgint, ← VectorMeasure.integral_fun_sub hfI hgI]
    refine (VectorMeasure.norm_integral_le_integral_norm).trans (le_trans ?_ hfg)
    exact mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) planeWeight_pair_norm
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : T ≤ ‖μ.integral f (planeWeight_pair ι)‖ + (T - a.toReal) / 2 := by
    have h3 := norm_sub_norm_le ((T : ℝ) : ℂ) (μ.integral f (planeWeight_pair ι))
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hT0] at h3
    linarith
  rw [← ofReal_norm, ENNReal.lt_ofReal_iff_toReal_lt hPa.ne_top]
  linarith

/-- The integral of a test depends continuously on the test, for locally uniform convergence. -/
private theorem planeWeight_continuous (μ : VectorMeasure ℝ (EuclideanSpace ℂ ι))
    [IsFiniteMeasure μ.variation] (G : Set ℝ) :
    Continuous fun f : planeWeight_tests ι G =>
      μ.integral (f : C(ℝ, EuclideanSpace ℂ ι)) (planeWeight_pair ι) := by
  refine continuous_iff_continuousAt.2 fun f => ?_
  refine VectorMeasure.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall fun h =>
      (h : C(ℝ, EuclideanSpace ℂ ι)).continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun h => Filter.Eventually.of_forall h.property.1)
    (integrable_const _) (Filter.Eventually.of_forall fun v => ?_)
  exact ((continuous_eval_const v).comp continuous_subtypeVal).tendsto f

/-- The zero function is a test. -/
instance planeWeight_nonempty (ι : Type*) [Fintype ι] (G : Set ℝ) :
    Nonempty (planeWeight_tests ι G) :=
  ⟨⟨0, fun v => by simp, fun _ _ => rfl⟩⟩

/-- A countable dense family of tests on `G`, §4.5 [ext:3.5]. -/
def planeWeight_seq (ι : Type*) [Fintype ι] (G : Set ℝ) (k : ℕ) : planeWeight_tests ι G :=
  TopologicalSpace.denseSeq (planeWeight_tests ι G) k

/-- One countable family of tests computes the variation of `G` for every measure. -/
private theorem planeWeight_eq_iSup (μ : VectorMeasure ℝ (EuclideanSpace ℂ ι))
    [IsFiniteMeasure μ.variation] {G : Set ℝ} (hG : IsOpen G) :
    μ.variation G = ⨆ k, ‖μ.integral (planeWeight_seq ι G k : C(ℝ, EuclideanSpace ℂ ι))
        (planeWeight_pair ι)‖ₑ := by
  refine le_antisymm (le_of_forall_lt fun a ha => ?_)
    (iSup_le fun k => planeWeight_test_le μ hG (Subtype.prop _))
  obtain ⟨f, hf, haf⟩ := planeWeight_exists_test μ hG ha
  refine haf.trans_le ?_
  refine (TopologicalSpace.denseRange_denseSeq (planeWeight_tests ι G)).induction_on
    (p := fun h => ‖μ.integral (h : C(ℝ, EuclideanSpace ℂ ι)) (planeWeight_pair ι)‖ₑ ≤ _) ⟨f, hf⟩
    (isClosed_le (planeWeight_continuous μ G).eNorm continuous_const) fun k => ?_
  exact le_iSup (fun k => ‖μ.integral (planeWeight_seq ι G k : C(ℝ, EuclideanSpace ℂ ι))
        (planeWeight_pair ι)‖ₑ) k

/-- An entry of a test as a bounded continuous function. -/
def planeWeight_entry {G : Set ℝ} (f : planeWeight_tests ι G) (p : ι) :
    BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun v => (f : C(ℝ, EuclideanSpace ℂ ι)) v p)
    ((PiLp.continuous_apply 2 (fun _ : ι => ℂ) p).comp (f : C(ℝ, EuclideanSpace ℂ ι)).continuous) 1
    fun v => (PiLp.norm_apply_le _ p).trans (f.property.1 v)

/-- The integral of a test is the sum over the entries. -/
private theorem planeWeight_integral_test {μ : VectorMeasure ℝ (EuclideanSpace ℂ ι)}
    {m : ι → ComplexMeasure ℝ} (h : ∀ s p, μ s p = m p s) {G : Set ℝ}
    (f : planeWeight_tests ι G) :
    μ.integral (f : C(ℝ, EuclideanSpace ℂ ι)) (planeWeight_pair ι) =
      ∑ p, (m p).integral (planeWeight_entry f p) (ContinuousLinearMap.mul ℝ ℂ) := by
  have := planeWeight_finite h
  exact planeWeight_integral h (Integrable.of_bound
    (f : C(ℝ, EuclideanSpace ℂ ι)).continuous.aestronglyMeasurable 1
    (Filter.Eventually.of_forall f.property.1))

end Tests

/-! ### The passage to the plane -/

/-- The Hilbert–Schmidt norm of a rank-one block is the product of the two norms. -/
private theorem planeWeight_rankOne (X Y : Finset Plane) (a b : Plane → ℂ) :
    ‖(WithLp.toLp 2 fun p : X × Y => a p.1 * star (b p.2) : EuclideanSpace ℂ (X × Y))‖ =
      Real.sqrt (∑ x ∈ X, ‖a x‖ ^ 2) * Real.sqrt (∑ y ∈ Y, ‖b y‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← Finset.sum_coe_sort X, ← Finset.sum_coe_sort Y, Finset.sum_mul_sum, Fintype.sum_prod_type]
  simp [mul_pow]

/-- The weight `‖P_X ψ‖ ‖P_Y ψ‖` of (4.2) [fmm:corr] on a torus. -/
def planeWeight_weight {l : ℕ} [NeZero l] (X Y : Finset Plane) (_ : ℝ) (ψ : Site l → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (Real.sqrt (∑ x ∈ X, ‖pullOn ψ x‖ ^ 2) * Real.sqrt (∑ y ∈ Y, ‖pullOn ψ y‖ ^ 2))

private theorem planeWeight_weight_phase {l : ℕ} [NeZero l] (X Y : Finset Plane) (e : ℝ)
    (ψ : Site l → ℂ) (c : ℂ) (hc : ‖c‖ = 1) :
    planeWeight_weight X Y e (c • ψ) = planeWeight_weight X Y e ψ := by
  simp [planeWeight_weight, pullOn, hc]

private theorem planeWeight_weight_measurable {l : ℕ} [NeZero l] (X Y : Finset Plane) :
    Measurable fun p : ℝ × (Site l → ℂ) => planeWeight_weight X Y p.1 p.2 := by
  have h : ∀ Z : Finset Plane, Measurable fun p : ℝ × (Site l → ℂ) =>
      Real.sqrt (∑ x ∈ Z, ‖pullOn p.2 x‖ ^ 2) := fun Z =>
    (Finset.measurable_fun_sum _ fun x _ =>
      (((measurable_pi_apply _).comp measurable_snd).norm.pow_const 2)).sqrt
  exact ((h X).mul (h Y)).ennreal_ofReal

/-- On a simple frame the integral of a test on `G` is at most the sum over the states in `G`. -/
private theorem planeWeight_frame_le {l : ℕ} [NeZero l] {M : ℝ} {ω v : Site l → ℝ}
    {U : Matrix (Site l) (Site l) ℂ} (h : simpleFrame M ω v U) (X Y : Finset Plane) {G : Set ℝ}
    (f : planeWeight_tests (X × Y) G) :
    ‖∑ p : X × Y, Anderson2D.frameIntegral (planeWeight_entry f p) v U
        (Anderson2D.torusSite l p.2) (Anderson2D.torusSite l p.1)‖ₑ ≤
      torusSum M G (planeWeight_weight X Y) ω := by
  classical
  rw [torusSum_eq_frame h G (planeWeight_weight_phase X Y)]
  have h1 : ∑ p : X × Y, Anderson2D.frameIntegral (planeWeight_entry f p) v U
      (Anderson2D.torusSite l p.2) (Anderson2D.torusSite l p.1) =
      ∑ j, planeWeight_pair (X × Y) ((f : C(ℝ, EuclideanSpace ℂ (X × Y))) (v j))
        (WithLp.toLp 2 fun p : X × Y => pullOn (fun x => U x j) p.1 *
          star (pullOn (fun x => U x j) p.2)) := by
    simp only [Anderson2D.frameIntegral, planeWeight_pair_apply]
    exact Finset.sum_comm
  rw [h1]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  split_ifs with hj
  · rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((planeWeight_pair_le _ _).trans ?_)
    rw [planeWeight_rankOne]
    exact mul_le_of_le_one_left (by positivity) (f.property.1 _)
  · rw [f.property.2 _ hj]
    simp

/-- The entries of the block measure of `planeKernel` are those of the spectral kernel. -/
private theorem planeWeight_block (M : ℝ) (ω : Plane → ℝ) (X Y : Finset Plane) (s : Set ℝ)
    (p : X × Y) : blockMeasure (planeKernel M ω) X Y s p =
      Anderson2D.spectralKernel M ω p.1 p.2 s := by
  rw [blockMeasure_apply, planeKernel_eq]

private theorem planeWeight_block_finite (M : ℝ) (ω : Plane → ℝ) (X Y : Finset Plane) :
    IsFiniteMeasure (blockMeasure (planeKernel M ω) X Y).variation :=
  planeWeight_finite (m := fun p : X × Y => Anderson2D.spectralKernel M ω p.1 p.2)
    (planeWeight_block M ω X Y)

/-- The variation of the block measure on an open set is measurable in the sample. -/
private theorem planeWeight_measurable_open (M : ℝ) (X Y : Finset Plane) {G : Set ℝ}
    (hG : IsOpen G) : Measurable fun ω => (blockMeasure (planeKernel M ω) X Y).variation G := by
  have := fun ω => planeWeight_block_finite M ω X Y
  simp only [fun ω => planeWeight_eq_iSup (blockMeasure (planeKernel M ω) X Y) hG,
    fun ω k => planeWeight_integral_test (planeWeight_block M ω X Y)
      (planeWeight_seq (X × Y) G k)]
  exact Measurable.iSup fun k => (Finset.measurable_fun_sum _ fun p _ =>
    Anderson2D.construct_measurable_integral M _ _ _).eNorm

/-- The variation of the block measure on a Borel set is measurable in the sample. -/
private theorem planeWeight_measurable (M : ℝ) (X Y : Finset Plane) {J : Set ℝ}
    (hJ : MeasurableSet J) :
    Measurable fun ω => (blockMeasure (planeKernel M ω) X Y).variation J :=
  have := fun ω => planeWeight_block_finite M ω X Y
  (Measure.measurable_coe hJ).comp <| Measurable.measure_of_isPiSystem
    (S := {s : Set ℝ | IsOpen s}) BorelSpace.measurable_eq isPiSystem_isOpen
    (fun _ hs => planeWeight_measurable_open M X Y hs)
    (planeWeight_measurable_open M X Y isOpen_univ)

/-- Lower semicontinuity along the centred tori, §4.5 [ext:3.5]: the variation on an open set is at
most the lower limit of the sums over states. -/
private theorem planeWeight_le_liminf {M : ℝ} {ω : Plane → ℝ}
    (hU : ∀ n : ℕ, ∃ (v : Site (n + 1) → ℝ) (U : Matrix (Site (n + 1)) (Site (n + 1)) ℂ),
      simpleFrame M (Anderson2D.planeSquare (n + 1) ω 0) v U) (X Y : Finset Plane) {G : Set ℝ}
    (hG : IsOpen G) :
    (blockMeasure (planeKernel M ω) X Y).variation G ≤ Filter.liminf (fun n : ℕ =>
      torusSum M G (planeWeight_weight X Y) (Anderson2D.planeSquare (n + 1) ω 0))
        Filter.atTop := by
  have := planeWeight_block_finite M ω X Y
  choose v U hU using hU
  rw [planeWeight_eq_iSup _ hG]
  refine iSup_le fun k => ?_
  rw [planeWeight_integral_test (planeWeight_block M ω X Y)]
  have h := (tendsto_finsetSum Finset.univ fun (p : X × Y) _ =>
    Anderson2D.construct_tendsto_frameIntegral M ω v U (fun n => (hU n).2.1) (fun n => (hU n).2.2)
      (planeWeight_entry (planeWeight_seq (X × Y) G k) p) p.2 p.1).eNorm
  exact h.liminf_eq.symm.le.trans (Filter.liminf_le_liminf
    (Filter.Eventually.of_forall fun n => planeWeight_frame_le (hU n) X Y _))

/-- The passage to the plane on open sets, §4.5 [ext:3.5]. -/
private theorem planeWeight_lintegral_open {M : ℝ} (hM : 0 < M) (X Y : Finset Plane) {G : Set ℝ}
    (hG : IsOpen G) {B : ℝ≥0∞} (l₀ : ℕ)
    (hT : ∀ (l : ℕ) [NeZero l], l₀ ≤ l →
      ∫⁻ ω, torusSum M G (planeWeight_weight X Y) ω ∂noiseLaw l ≤ B) :
    ∫⁻ ω, (blockMeasure (planeKernel M ω) X Y).variation G ∂planeLaw ≤ B := by
  have hmp := fun n : ℕ => Anderson2D.measurePreserving_planeSquare (n + 1) 0
  have hpt : ∀ᵐ ω ∂planeLaw, (blockMeasure (planeKernel M ω) X Y).variation G ≤
      Filter.liminf (fun n : ℕ => torusSum M G (planeWeight_weight X Y)
        (Anderson2D.planeSquare (n + 1) ω 0)) Filter.atTop := by
    have h1 : ∀ᵐ ω ∂planeLaw, ∀ n : ℕ, ∃ (v : Site (n + 1) → ℝ)
        (U : Matrix (Site (n + 1)) (Site (n + 1)) ℂ),
          simpleFrame M (Anderson2D.planeSquare (n + 1) ω 0) v U :=
      ae_all_iff.2 fun n =>
        (hmp n).quasiMeasurePreserving.ae (Anderson2D.ae_exists_simpleFrame hM)
    exact h1.mono fun ω hω => planeWeight_le_liminf hω X Y hG
  have hm : ∀ n : ℕ, AEMeasurable (torusSum M G (planeWeight_weight X Y)) (noiseLaw (n + 1)) :=
    fun n => aemeasurable_torusSum hM hG.measurableSet (planeWeight_weight_measurable X Y)
      (planeWeight_weight_phase X Y)
  have hint : ∀ n : ℕ, ∫⁻ ω, torusSum M G (planeWeight_weight X Y)
      (Anderson2D.planeSquare (n + 1) ω 0) ∂planeLaw =
        ∫⁻ ω, torusSum M G (planeWeight_weight X Y) ω ∂noiseLaw (n + 1) := fun n => by
    have h2 := hm n
    rw [bridge_noiseLaw, ← (hmp n).map_eq] at h2
    have h3 := lintegral_map' h2 (hmp n).measurable.aemeasurable
    rw [(hmp n).map_eq] at h3
    exact h3.symm
  refine (lintegral_mono_ae hpt).trans ((lintegral_liminf_le' fun n =>
    (hm n).comp_quasiMeasurePreserving (hmp n).quasiMeasurePreserving).trans ?_)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ∫⁻ ω, torusSum M G (planeWeight_weight X Y)
      (Anderson2D.planeSquare (n + 1) ω 0) ∂planeLaw ≤ B := by
    filter_upwards [Filter.eventually_ge_atTop l₀] with n hn
    rw [hint n]
    exact hT (n + 1) (hn.trans n.le_succ)
  exact (Filter.liminf_le_liminf hev).trans_eq (Filter.liminf_const B)

/-- An open set is the increasing union of open sets that lie in compact subsets of it. -/
private theorem planeWeight_exhaust {G : Set ℝ} (hG : IsOpen G) :
    ∃ V : ℕ → Set ℝ, Monotone V ∧ (∀ n, IsOpen (V n)) ∧ ⋃ n, V n = G ∧
      ∀ n, ∃ K, IsCompact K ∧ V n ⊆ K ∧ K ⊆ G := by
  have : LocallyCompactSpace G := hG.locallyCompactSpace
  let K := CompactExhaustion.choice G
  refine ⟨fun n => Subtype.val '' interior (K n), fun a b hab => Set.image_mono
    (interior_mono (K.subset hab)), fun n => hG.isOpenMap_subtypeVal _ isOpen_interior, ?_,
    fun n => ⟨Subtype.val '' K n, (K.isCompact n).image continuous_subtypeVal,
      Set.image_mono interior_subset, by rintro _ ⟨x, -, rfl⟩; exact x.property⟩⟩
  refine Set.Subset.antisymm (Set.iUnion_subset fun n => ?_) fun x hx => ?_
  · rintro _ ⟨x, -, rfl⟩
    exact x.property
  · obtain ⟨n, hn⟩ := K.exists_mem ⟨x, hx⟩
    exact Set.mem_iUnion.2 ⟨n + 1, ⟨x, hx⟩, K.subset_interior_succ n hn, rfl⟩

/-- The passage to the plane, §4.5 [ext:3.5]: a density bound on an open energy set `G` for all
large tori gives the same bound for the variation on the plane, for every Borel subset of `G`. -/
theorem blockMeasure_lintegral_le {M : ℝ} (hM : 0 < M) (X Y : Finset Plane) {G : Set ℝ}
    (hG : IsOpen G) {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    (hloc : ∀ K : Set ℝ, IsCompact K → K ⊆ G → ∫⁻ E in K, w E ≠ ∞) (l₀ : ℕ)
    (hT : ∀ (l : ℕ) [NeZero l], l₀ ≤ l → ∀ J : Set ℝ, MeasurableSet J → J ⊆ G →
      ∫⁻ ω, torusSum M J (fun _ (ψ : Site l → ℂ) => ENNReal.ofReal
        (Real.sqrt (∑ x ∈ X, ‖pullOn ψ x‖ ^ 2) * Real.sqrt (∑ y ∈ Y, ‖pullOn ψ y‖ ^ 2))) ω
          ∂noiseLaw l ≤ ∫⁻ E in J, w E) {J : Set ℝ} (hJ : MeasurableSet J) (hJG : J ⊆ G) :
    AEMeasurable (fun ω => (blockMeasure (planeKernel M ω) X Y).variation J) planeLaw ∧
      ∫⁻ ω, (blockMeasure (planeKernel M ω) X Y).variation J ∂planeLaw ≤ ∫⁻ E in J, w E := by
  refine ⟨(planeWeight_measurable M X Y hJ).aemeasurable, ?_⟩
  obtain ⟨V, hVm, hVo, hVU, hVK⟩ := planeWeight_exhaust hG
  have hVG : ∀ n, V n ⊆ G := fun n => hVU ▸ Set.subset_iUnion V n
  -- the bound on the part of `J` in `V n`, by outer regularity of `w dE` on `V n`
  have key : ∀ n, ∫⁻ ω, (blockMeasure (planeKernel M ω) X Y).variation (J ∩ V n) ∂planeLaw ≤
      ∫⁻ E in J, w E := fun n => by
    obtain ⟨K, hK, hVK, hKG⟩ := hVK n
    set ν : Measure ℝ := (volume.restrict (V n)).withDensity w with hν
    have hfin : IsFiniteMeasure ν := isFiniteMeasure_withDensity
      ((lintegral_mono_set hVK).trans_lt (hloc K hK hKG).lt_top).ne
    have hνs : ∀ s, MeasurableSet s → ν (s ∩ V n) = ∫⁻ E in s ∩ V n, w E := fun s hs => by
      have hs' := hs.inter (hVo n).measurableSet
      rw [hν, withDensity_apply _ hs', Measure.restrict_restrict hs', Set.inter_assoc,
        Set.inter_self]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨U, hJU, hU, hUν⟩ := (J ∩ V n).exists_isOpen_lt_add (μ := ν) (measure_ne_top ν _)
      (ENNReal.coe_pos.2 hε).ne'
    have hUV := hU.inter (hVo n)
    calc ∫⁻ ω, (blockMeasure (planeKernel M ω) X Y).variation (J ∩ V n) ∂planeLaw
        ≤ ∫⁻ ω, (blockMeasure (planeKernel M ω) X Y).variation (U ∩ V n) ∂planeLaw :=
          lintegral_mono fun ω => measure_mono (Set.subset_inter hJU Set.inter_subset_right)
      _ ≤ ∫⁻ E in U ∩ V n, w E := planeWeight_lintegral_open hM X Y hUV l₀ fun l _ hl =>
          hT l hl _ hUV.measurableSet (Set.inter_subset_right.trans (hVG n))
      _ = ν (U ∩ V n) := (hνs U hU.measurableSet).symm
      _ ≤ ν (J ∩ V n) + ε := (measure_mono Set.inter_subset_left).trans hUν.le
      _ ≤ (∫⁻ E in J, w E) + ε := by
          rw [hνs J hJ]
          exact add_le_add (lintegral_mono_set Set.inter_subset_left) le_rfl
  have hJV : J = ⋃ n, J ∩ V n := by
    rw [← Set.inter_iUnion, hVU, Set.inter_eq_left.2 hJG]
  have hmono : Monotone fun n => J ∩ V n := fun a b hab => Set.inter_subset_inter_right J (hVm hab)
  have hsup : ∀ ω, (blockMeasure (planeKernel M ω) X Y).variation J =
      ⨆ n, (blockMeasure (planeKernel M ω) X Y).variation (J ∩ V n) := fun ω => by
    conv_lhs => rw [hJV]
    exact hmono.measure_iUnion
  simp only [hsup]
  rw [lintegral_iSup (fun n => planeWeight_measurable M X Y (hJ.inter (hVo n).measurableSet))
    fun a b hab ω => measure_mono (hmono hab)]
  exact iSup_le key

/-- The sum over the eigenvectors is at most the variation of the block measure when the
eigenvalues are simple, end of the plane argument in §4.5 [ext:3.5]. -/
theorem planeSum_block_le {M : ℝ} {ω : Plane → ℝ} {J : Set ℝ} (hJ : MeasurableSet J)
    (hs : SimpleOn M ω J) (X Y : Finset Plane) :
    planeSum M J (fun _ ψ => ENNReal.ofReal
        (Real.sqrt (∑ x ∈ X, ‖ψ x‖ ^ 2) * Real.sqrt (∑ y ∈ Y, ‖ψ y‖ ^ 2))) ω ≤
      (blockMeasure (planeKernel M ω) X Y).variation J := by
  classical
  unfold planeSum
  -- each term is at most the variation of the atom
  have hterm : ∀ e : ℝ, (⨆ (ψ : Plane → ℂ) (_ : e ∈ J ∧ PlaneState M ω e ψ), ENNReal.ofReal
      (Real.sqrt (∑ x ∈ X, ‖ψ x‖ ^ 2) * Real.sqrt (∑ y ∈ Y, ‖ψ y‖ ^ 2))) ≤
      (blockMeasure (planeKernel M ω) X Y).variation (J ∩ {e}) := fun e => by
    refine iSup₂_le fun ψ hψ => ?_
    have hS : SimpleOn M ω {e} := fun e' he' => hs e' (he' ▸ hψ.1)
    have h1 : blockMeasure (planeKernel M ω) X Y {e} =
        WithLp.toLp 2 fun p : X × Y => ψ p.1 * star (ψ p.2) := by
      ext p
      rw [planeWeight_block]
      exact Anderson2D.spectralKernel_atom_eq hS hψ.2.1 hψ.2.2 _ _
    rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hψ.1), ← planeWeight_rankOne, ← h1,
      ofReal_norm]
    exact VectorMeasure.eNorm_measure_le_variation _ _
  refine (tsum_le_tsum hterm).trans ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [← measure_biUnion_finset]
  · exact measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
  · exact fun a _ b _ hab => (Set.disjoint_singleton.2 hab).mono Set.inter_subset_right
      Set.inter_subset_right
  · exact fun e _ => hJ.inter (measurableSet_singleton e)

end AndersonEdge
