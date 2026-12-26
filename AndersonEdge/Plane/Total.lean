module

public import AndersonEdge.Count.Positive
public import AndersonEdge.Decay.PlaneWeight

/-!
# Densities on the plane from densities on tori

The first half of §6.1 [ext:5.1]: at fixed parameters the unmarked intensities on tori of growing
side converge to the intensity on the plane, and bounds by a density pass to the plane for all Borel
sets of energies. No spectral hypothesis on the plane is used.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- The mass of a torus function outside the ball of radius `R` about the origin, for the passage
to the plane in §6.1 [ext:5.1]. -/
def torusTail {l : ℕ} [NeZero l] (R : ℕ) (ψ : Site l → ℂ) : ℝ :=
  ∑ y, if R < torusDist y 0 then ‖ψ y‖ ^ 2 else 0

/-- On a torus `∫_J w dν` of (2.4) [eq:intensity] is the mean of the sum over states with the weight
`|ψ(0)|² w(e)`. -/
private theorem total_torus_origin {l : ℕ} [NeZero l] (hl : 0 < l) {M : ℝ} (hM : 0 < M)
    {J : Set ℝ} (hJ : MeasurableSet J) {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    (Space.torus l hl).total M J w =
      ∫⁻ ω, torusSum M J (fun e ψ => ‖ψ 0‖ₑ ^ 2 * w e) ω ∂noiseLaw l :=
  (lintegral_torusSum_site hM hJ (g := fun e _ => w e) (hw.comp measurable_fst)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) 0).symm

/-- On the plane `ν(J)` of (2.4) [eq:intensity] is the mean of the diagonal spectral measure of `J`
at the origin. -/
private theorem total_plane_variation (M : ℝ) (J : Set ℝ) :
    Space.plane.total M J (fun _ => 1) = ∫⁻ ω, (planeKernel M ω 0 0).variation J ∂planeLaw :=
  lintegral_congr fun _ => setLIntegral_one _

/-- The integral against a complex measure that agrees with a finite positive measure is the
integral against that measure. -/
private theorem total_integral_positive (P : Measure ℝ) [IsFiniteMeasure P] {ν : ComplexMeasure ℝ}
    (hv : ν.variation = P) (h : ∀ s, MeasurableSet s → ν s = ((P s).toReal : ℂ)) (f : ℝ → ℂ) :
    ν.integral f (ContinuousLinearMap.mul ℝ ℂ) = ∫ x, f x ∂P := by
  subst hv
  rw [VectorMeasure.integral_eq_setToFun, MeasureTheory.integral_eq_setToFun]
  refine setToFun_congr_left' _ _ (fun s hs _ => ?_) f
  refine ContinuousLinearMap.ext fun x => ?_
  rw [weightedSMul_apply, Complex.real_smul]
  change x * ν s = _
  rw [h s hs]
  exact mul_comm _ _

/-- The rows of an orthonormal frame are unit vectors. -/
private theorem total_row_unit {l : ℕ} [NeZero l] {U : Matrix (Site l) (Site l) ℂ}
    (hU : U.conjTranspose * U = 1) (x : Site l) : ∑ j, ‖U x j‖ ^ 2 = 1 := by
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.1 hU
  have h := congrFun (congrFun hU' x) x
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h' : ∑ j, ((‖U x j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  exact_mod_cast h'

/-- On a simple frame the sum over states at the origin is the sum over the columns of
`|U_0j|² φ(v_j)`. -/
private theorem total_frame_origin {l : ℕ} [NeZero l] {M : ℝ} {ω v : Site l → ℝ}
    {U : Matrix (Site l) (Site l) ℂ} (h : simpleFrame M ω v U) (φ : ℝ → ℝ≥0) :
    torusSum M Set.univ (fun e ψ => ‖ψ 0‖ₑ ^ 2 * (φ e : ℝ≥0∞)) ω =
      ENNReal.ofReal (∑ j, ‖U 0 j‖ ^ 2 * (φ (v j) : ℝ)) := by
  rw [torusSum_eq_frame h Set.univ (fun e ψ c hc => by
      have h1 : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
      rw [Pi.smul_apply, smul_eq_mul, eNorm_mul, h1, one_mul]),
    ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (sq_nonneg _) (φ (v j)).coe_nonneg]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ite_eq_left (Set.mem_univ _), ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_coe_nnreal]

/-- Along the centred tori of one sample the sums over states at the origin are bounded by `sup φ`
and converge to the integral of `φ` against the diagonal spectral measure of the plane,
§6.1 [ext:5.1]. -/
private theorem total_pointwise {M : ℝ} {ω : Plane → ℝ}
    (hω : ∀ n : ℕ, ∃ (v : Site (n + 1) → ℝ) (U : Matrix (Site (n + 1)) (Site (n + 1)) ℂ),
      simpleFrame M (Anderson2D.planeSquare (n + 1) ω 0) v U)
    (φ : BoundedContinuousFunction ℝ ℝ≥0) :
    (∀ n : ℕ, torusSum M Set.univ (fun e ψ => ‖ψ 0‖ₑ ^ 2 * (φ e : ℝ≥0∞))
        (Anderson2D.planeSquare (n + 1) ω 0) ≤ (nndist φ 0 : ℝ≥0∞)) ∧
      Tendsto (fun n : ℕ => torusSum M Set.univ (fun e ψ => ‖ψ 0‖ₑ ^ 2 * (φ e : ℝ≥0∞))
        (Anderson2D.planeSquare (n + 1) ω 0)) atTop
        (𝓝 (∫⁻ e, (φ e : ℝ≥0∞) ∂(planeKernel M ω 0 0).variation)) := by
  choose v U hU using hω
  have hφ : ∀ e, (φ e : ℝ) ≤ (nndist φ 0 : ℝ) := fun e =>
    NNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound φ e)
  have hsum := fun n : ℕ => total_frame_origin (hU n) φ
  refine ⟨fun n => ?_, ?_⟩
  · rw [hsum n, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hφ (v n j)) (sq_nonneg _)).trans_eq ?_
    rw [← Finset.sum_mul, total_row_unit (hU n).2.1, one_mul]
  · let f : BoundedContinuousFunction ℝ ℂ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun e => ((φ e : ℝ) : ℂ)) (by fun_prop)
        (nndist φ 0 : ℝ) fun e => by
          rw [Complex.norm_real, Real.norm_of_nonneg (φ e).coe_nonneg]
          exact hφ e
    have hlim := Anderson2D.construct_tendsto_frameIntegral M ω v U (fun n => (hU n).2.1)
      (fun n => (hU n).2.2) f 0 0
    have hd := Anderson2D.spectralKernel_diag M ω 0
    set P := (Anderson2D.spectralKernel M ω 0 0).variation with hP
    have : IsProbabilityMeasure P := ⟨hd.1⟩
    have hframe : ∀ n : ℕ, Anderson2D.frameIntegral f (v n) (U n)
        (Anderson2D.torusSite (n + 1) 0) (Anderson2D.torusSite (n + 1) 0) =
          ((∑ j, ‖U n 0 j‖ ^ 2 * (φ (v n j) : ℝ) : ℝ) : ℂ) := fun n => by
      have h0 : Anderson2D.torusSite (n + 1) 0 = 0 :=
        Prod.ext (Int.cast_zero (R := ZMod (n + 1))) (Int.cast_zero (R := ZMod (n + 1)))
      rw [h0, Anderson2D.frameIntegral, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Anderson2D.atomEntry, Complex.star_def, Complex.mul_conj', Complex.ofReal_mul,
        Complex.ofReal_pow, mul_comm]
      rfl
    have hint : (Anderson2D.spectralKernel M ω 0 0).integral f (ContinuousLinearMap.mul ℝ ℂ) =
        ((∫ e, (φ e : ℝ) ∂P : ℝ) : ℂ) := by
      rw [total_integral_positive P hP.symm hd.2, ← integral_complex_ofReal]
      rfl
    rw [hint] at hlim
    simp only [hframe] at hlim
    have hre := (Complex.continuous_re.tendsto _).comp hlim
    simp only [Function.comp_def, Complex.ofReal_re] at hre
    have hi : Integrable (fun e => (φ e : ℝ)) P :=
      Integrable.of_bound (by fun_prop) (nndist φ 0 : ℝ) (Eventually.of_forall fun e => by
        rw [Real.norm_of_nonneg (φ e).coe_nonneg]
        exact hφ e)
    have hval : ENNReal.ofReal (∫ e, (φ e : ℝ) ∂P) = ∫⁻ e, (φ e : ℝ≥0∞) ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun e => (φ e).coe_nonneg)]
      simp only [ENNReal.ofReal_coe_nnreal]
    rw [planeKernel_eq, ← hP, ← hval]
    exact (ENNReal.tendsto_ofReal hre).congr fun n => (hsum n).symm

/-- The intensities `ν_l` of the tori converge weakly to the intensity `ν` of the plane, at a fixed
disorder, §6.1 [ext:5.1]. -/
theorem total_tendsto {M : ℝ} (hM : 0 < M) (φ : BoundedContinuousFunction ℝ ℝ≥0) :
    Tendsto (fun l : ℕ => (Space.torus (l + 1) l.succ_pos).total M Set.univ fun e => φ e) atTop
      (𝓝 (Space.plane.total M Set.univ fun e => φ e)) := by
  have : IsProbabilityMeasure planeLaw := by unfold planeLaw; infer_instance
  have hw : Measurable fun e => (φ e : ℝ≥0∞) := by fun_prop
  have hmp := fun n : ℕ => Anderson2D.measurePreserving_planeSquare (n + 1) 0
  set S : ℕ → (Plane → ℝ) → ℝ≥0∞ := fun n ω =>
    torusSum M Set.univ (fun e ψ => ‖ψ 0‖ₑ ^ 2 * (φ e : ℝ≥0∞))
      (Anderson2D.planeSquare (n + 1) ω 0) with hS
  have hm : ∀ n : ℕ, AEMeasurable (torusSum M Set.univ
      (fun e (ψ : Site (n + 1) → ℂ) => ‖ψ 0‖ₑ ^ 2 * (φ e : ℝ≥0∞))) (noiseLaw (n + 1)) :=
    fun n => aemeasurable_torusSum hM .univ
      ((((measurable_pi_apply 0).comp measurable_snd).eNorm.pow_const 2).mul
        (hw.comp measurable_fst))
      fun e ψ c hc => by
        have h1 : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
        rw [Pi.smul_apply, smul_eq_mul, eNorm_mul, h1, one_mul]
  have hSm : ∀ n, AEMeasurable (S n) planeLaw := fun n => by
    have h := hm n
    rw [bridge_noiseLaw, ← (hmp n).map_eq] at h
    exact h.comp_aemeasurable (hmp n).measurable.aemeasurable
  have htot : ∀ n : ℕ, (Space.torus (n + 1) n.succ_pos).total M Set.univ (fun e => φ e) =
      ∫⁻ ω, S n ω ∂planeLaw := fun n => by
    rw [total_torus_origin n.succ_pos hM .univ hw]
    have h := hm n
    rw [bridge_noiseLaw, ← (hmp n).map_eq] at h
    rw [bridge_noiseLaw, ← (hmp n).map_eq]
    exact lintegral_map' h (hmp n).measurable.aemeasurable
  have hpt : ∀ᵐ ω ∂planeLaw, (∀ n, S n ω ≤ (nndist φ 0 : ℝ≥0∞)) ∧
      Tendsto (fun n => S n ω) atTop
        (𝓝 (∫⁻ e, (φ e : ℝ≥0∞) ∂(planeKernel M ω 0 0).variation)) := by
    have h1 : ∀ᵐ ω ∂planeLaw, ∀ n : ℕ, ∃ (v : Site (n + 1) → ℝ)
        (U : Matrix (Site (n + 1)) (Site (n + 1)) ℂ),
          simpleFrame M (Anderson2D.planeSquare (n + 1) ω 0) v U :=
      ae_all_iff.2 fun n =>
        (hmp n).quasiMeasurePreserving.ae (Anderson2D.ae_exists_simpleFrame hM)
    exact h1.mono fun ω hω => total_pointwise hω φ
  have hlim := tendsto_lintegral_of_dominated_convergence' (fun _ => (nndist φ 0 : ℝ≥0∞)) hSm
    (fun n => hpt.mono fun ω h => h.1 n) (by simp) (hpt.mono fun ω h => h.2)
  have hplane : Space.plane.total M Set.univ (fun e => φ e) =
      ∫⁻ ω, ∫⁻ e, (φ e : ℝ≥0∞) ∂(planeKernel M ω 0 0).variation ∂planeLaw :=
    lintegral_congr fun _ => setLIntegral_univ _
  rw [hplane]
  exact hlim.congr fun n => (htot n).symm

/-- Continuous functions with values in `[0, 1]` that increase to the indicator of an open set of
energies. -/
private theorem total_open_approx {U : Set ℝ} (hU : IsOpen U) :
    ∃ φ : ℕ → BoundedContinuousFunction ℝ ℝ≥0, Monotone (fun n e => (φ n e : ℝ≥0∞)) ∧
      ∀ e, ⨆ n, (φ n e : ℝ≥0∞) = U.indicator 1 e := by
  set d : ℕ → ℝ → ℝ≥0∞ := fun n e => min 1 (n * Metric.infEDist e Uᶜ) with hd
  have hfin : ∀ n e, d n e ≠ ∞ := fun n e =>
    ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
  have hcont : ∀ n, Continuous fun e => (d n e).toNNReal := fun n =>
    ENNReal.continuousOn_toNNReal.comp_continuous (continuous_const.min
      ((ENNReal.continuous_const_mul (ENNReal.natCast_ne_top n)).comp Metric.continuous_infEDist))
      (hfin n)
  have hle : ∀ n e, (d n e).toNNReal ≤ 1 := fun n e => by
    have h := ENNReal.toNNReal_mono ENNReal.one_ne_top (min_le_left 1 (n * Metric.infEDist e Uᶜ))
    exact h.trans_eq ENNReal.toNNReal_one
  let φ : ℕ → BoundedContinuousFunction ℝ ℝ≥0 := fun n =>
    BoundedContinuousFunction.mkOfBound ⟨fun e => (d n e).toNNReal, hcont n⟩ 1 fun x y => by
      change dist (d n x).toNNReal (d n y).toNNReal ≤ 1
      rw [NNReal.dist_eq]
      have hx : ((d n x).toNNReal : ℝ) ≤ 1 := by exact_mod_cast hle n x
      have hy : ((d n y).toNNReal : ℝ) ≤ 1 := by exact_mod_cast hle n y
      exact abs_sub_le_of_nonneg_of_le (NNReal.coe_nonneg _) hx (NNReal.coe_nonneg _) hy
  have hφ : ∀ n e, (φ n e : ℝ≥0∞) = d n e := fun n e => ENNReal.coe_toNNReal (hfin n e)
  refine ⟨φ, fun a b hab e => ?_, fun e => ?_⟩
  · simp only [hφ]
    exact min_le_min le_rfl (mul_le_mul_left (Nat.cast_le.2 hab) _)
  simp only [hφ]
  by_cases he : e ∈ U
  · rw [Set.indicator_of_mem he]
    refine le_antisymm (iSup_le fun n => min_le_left _ _) ?_
    have h0 : Metric.infEDist e Uᶜ ≠ 0 := fun h0 => by
      have h1 := Metric.mem_closure_iff_infEDist_zero.2 h0
      rw [hU.isClosed_compl.closure_eq] at h1
      exact h1 he
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt h0 ENNReal.one_ne_top
    exact le_iSup_of_le n (le_min le_rfl hn.le)
  · rw [Set.indicator_of_notMem he]
    refine le_antisymm (iSup_le fun n => ?_) bot_le
    simp only [hd, Metric.infEDist_zero_of_mem (Set.mem_compl he), mul_zero]
    exact min_le_right _ _

/-- A lower bound by a density `w` on all large tori, for all Borel subsets of an open set of
energies, passes to the plane, §6.1 [ext:5.1]. -/
theorem total_ge_of_tori {M : ℝ} (hM : 0 < M) {G : Set ℝ} (hG : IsOpen G) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) (l₀ : ℕ) (h : ∀ (l : ℕ) (hl : 0 < l), l₀ ≤ l → ∀ J ⊆ G, MeasurableSet J →
      ∫⁻ e in J, w e ≤ (Space.torus l hl).total M J fun _ => 1) {J : Set ℝ} (hJG : J ⊆ G)
    (hJ : MeasurableSet J) : ∫⁻ e in J, w e ≤ Space.plane.total M J fun _ => 1 := by
  obtain ⟨ρ, hρ, -, hρint⟩ := Space.exists_density Space.plane hM
  have hρset : ∀ B, MeasurableSet B → Space.plane.total M B (fun _ => 1) = ∫⁻ e in B, ρ e :=
    fun B hB => by simp only [hρint B _ hB measurable_const, one_mul]
  -- the bound for continuous test functions that vanish off `G`
  have htest : ∀ φ : BoundedContinuousFunction ℝ ℝ≥0, (∀ e ∉ G, φ e = 0) →
      ∫⁻ e, φ e * w e ≤ Space.plane.total M Set.univ fun e => φ e := fun φ hφ => by
    have hwφ : Measurable fun e => (φ e : ℝ≥0∞) := by fun_prop
    refine ge_of_tendsto (total_tendsto hM φ) ?_
    filter_upwards [eventually_ge_atTop l₀] with n hn
    obtain ⟨σ, -, -, hσint⟩ := Space.exists_density (Space.torus (n + 1) n.succ_pos) hM
    have hwσ : w ≤ᵐ[volume.restrict G] σ := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hw fun s hs _ => ?_
      rw [Measure.restrict_restrict hs]
      have hsG := hs.inter hG.measurableSet
      refine (h (n + 1) n.succ_pos (hn.trans n.le_succ) _ Set.inter_subset_right hsG).trans_eq ?_
      simp only [hσint _ _ hsG measurable_const, one_mul]
    have hsupp : (Function.support fun e => (φ e : ℝ≥0∞) * w e) ⊆ G := fun e he => by
      by_contra heG
      exact he (by simp [hφ e heG])
    rw [hσint _ _ .univ hwφ, setLIntegral_univ, ← setLIntegral_eq_of_support_subset hsupp]
    exact (lintegral_mono_ae (hwσ.mono fun e he => mul_le_mul_right he _)).trans
      (setLIntegral_le_lintegral _ _)
  -- the bound on open subsets of `G`
  have hopen : ∀ U : Set ℝ, IsOpen U → U ⊆ G →
      ∫⁻ e in U, w e ≤ Space.plane.total M U fun _ => 1 := fun U hU hUG => by
    obtain ⟨φ, hmono, hsup⟩ := total_open_approx hU
    have hle : ∀ n e, (φ n e : ℝ≥0∞) ≤ U.indicator 1 e := fun n e =>
      (le_iSup (fun n => (φ n e : ℝ≥0∞)) n).trans_eq (hsup e)
    have heq : ∫⁻ e in U, w e = ⨆ n, ∫⁻ e, φ n e * w e := by
      rw [← lintegral_indicator hU.measurableSet, ← lintegral_iSup]
      · refine lintegral_congr fun e => ?_
        rw [← ENNReal.iSup_mul, hsup e]
        by_cases he : e ∈ U <;> simp [he]
      · exact fun n => (by fun_prop : Measurable fun e => (φ n e : ℝ≥0∞)).mul hw
      · exact fun a b hab e => mul_le_mul_left (hmono hab e) _
    rw [heq]
    refine iSup_le fun n => (htest (φ n) fun e he => ?_).trans ?_
    · have h0 := hle n e
      rw [Set.indicator_of_notMem fun hc => he (hUG hc)] at h0
      exact ENNReal.coe_eq_zero.1 (nonpos_iff_eq_zero.1 h0)
    rw [hρint _ _ .univ (by fun_prop), setLIntegral_univ, hρset U hU.measurableSet,
      ← lintegral_indicator hU.measurableSet]
    refine lintegral_mono fun e => (mul_le_mul_left (hle n e) _).trans_eq ?_
    by_cases he : e ∈ U <;> simp [he]
  -- Borel subsets, by outer regularity of `ν`
  set μ : Measure ℝ := volume.withDensity ρ with hμ
  have hμset : ∀ B, MeasurableSet B → Space.plane.total M B (fun _ => 1) = μ B := fun B hB => by
    rw [hρset B hB, hμ, withDensity_apply _ hB]
  have : IsFiniteMeasure μ :=
    ⟨by rw [← hμset _ .univ]; exact (Space.total_le_one _ M _).trans_lt ENNReal.one_lt_top⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨U, hJU, hU, hUμ⟩ :=
    J.exists_isOpen_lt_add (μ := μ) (measure_ne_top μ J) (ENNReal.coe_pos.2 hε).ne'
  have hUG := hU.inter hG
  calc ∫⁻ e in J, w e ≤ ∫⁻ e in U ∩ G, w e := lintegral_mono_set (Set.subset_inter hJU hJG)
    _ ≤ Space.plane.total M (U ∩ G) fun _ => 1 := hopen _ hUG Set.inter_subset_right
    _ = μ (U ∩ G) := hμset _ hUG.measurableSet
    _ ≤ μ J + ε := (measure_mono Set.inter_subset_left).trans hUμ.le
    _ = (Space.plane.total M J fun _ => 1) + ε := by rw [hμset J hJ]

/-- An upper bound by a density `w`, integrable on compact sets, on all large tori, for all Borel
subsets of an open set of energies, passes to the plane, §6.1 [ext:5.1]. -/
theorem total_le_of_tori {M : ℝ} (hM : 0 < M) {G : Set ℝ} (hG : IsOpen G) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) (hloc : ∀ K : Set ℝ, IsCompact K → K ⊆ G → ∫⁻ e in K, w e ≠ ∞) (l₀ : ℕ)
    (h : ∀ (l : ℕ) (hl : 0 < l), l₀ ≤ l → ∀ J ⊆ G, MeasurableSet J →
      (Space.torus l hl).total M J (fun _ => 1) ≤ ∫⁻ e in J, w e) {J : Set ℝ} (hJG : J ⊆ G)
    (hJ : MeasurableSet J) : Space.plane.total M J (fun _ => 1) ≤ ∫⁻ e in J, w e := by
  have hplane := (blockMeasure_lintegral_le hM {0} {0} hG hw hloc l₀
    (fun l _ hl J' hJ' hJ'G => by
      have hl0 : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
      have hweight : (fun (_ : ℝ) (ψ : Site l → ℂ) => ENNReal.ofReal
          (Real.sqrt (∑ x ∈ ({0} : Finset Plane), ‖pullOn ψ x‖ ^ 2) *
            Real.sqrt (∑ y ∈ ({0} : Finset Plane), ‖pullOn ψ y‖ ^ 2))) =
          fun _ ψ => ‖ψ 0‖ₑ ^ 2 * 1 := by
        funext _ ψ
        have h0 : pullOn ψ 0 = ψ 0 := congrArg ψ
          (Prod.ext (Int.cast_zero (R := ZMod l)) (Int.cast_zero (R := ZMod l)))
        rw [Finset.sum_singleton, h0, Real.mul_self_sqrt (sq_nonneg _), mul_one,
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [hweight, ← total_torus_origin hl0 hM hJ' measurable_const]
      exact h l hl0 hl J' hJ'G hJ') hJ hJG).2
  simp only [blockMeasure_singleton] at hplane
  rw [total_plane_variation]
  exact hplane

/-- Two bounds of the density by constants on all large tori, for all Borel subsets of an open set
of energies, pass to the plane, §6.1 [ext:5.1]. -/
theorem total_of_tori {M : ℝ} (hM : 0 < M) {G : Set ℝ} (hG : IsOpen G) {a b : ℝ≥0∞} (hb : b ≠ ∞)
    (l₀ : ℕ) (h : ∀ (l : ℕ) (hl : 0 < l), l₀ ≤ l → ∀ J ⊆ G, MeasurableSet J →
      a * volume J ≤ (Space.torus l hl).total M J (fun _ => 1) ∧
        (Space.torus l hl).total M J (fun _ => 1) ≤ b * volume J) {J : Set ℝ} (hJG : J ⊆ G)
    (hJ : MeasurableSet J) :
    a * volume J ≤ Space.plane.total M J (fun _ => 1) ∧
      Space.plane.total M J (fun _ => 1) ≤ b * volume J := by
  have hc : ∀ (c : ℝ≥0∞) (s : Set ℝ), ∫⁻ _ in s, c = c * volume s := fun c s => by simp
  constructor
  · rw [← hc]
    exact total_ge_of_tori hM hG measurable_const l₀
      (fun l hl hll J' h1 h2 => (hc a J').trans_le (h l hl hll J' h1 h2).1) hJG hJ
  · rw [← hc]
    refine total_le_of_tori hM hG measurable_const (fun K hK _ => ?_) l₀
      (fun l hl hll J' h1 h2 => ((h l hl hll J' h1 h2).2).trans_eq (hc b J').symm) hJG hJ
    rw [hc]
    exact ENNReal.mul_ne_top hb hK.measure_lt_top.ne

end AndersonEdge
