module

public import AndersonEdge.Count.PlaneTally
public import Anderson2D.Statement.Main

/-!
# Intensity, spectral measure and anchored counts

The intensity (2.4) [eq:intensity] of a mark against the full spectral measure, and against the
count of the states whose first maximizer is the origin, §2.1 [sec:intro].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AndersonEdge

/-- A finite measure is the sum of its atoms on `I` exactly if the part of `I` off the atoms is
null, for the pure point assertions of Theorem 1 [th:scales]. -/
private theorem mass_eq_tsum_atoms_iff (ν : Measure ℝ) [IsFiniteMeasure ν] (I : Set ℝ) :
    ν I = ∑' e : I, ν {(e : ℝ)} ↔ ν (I \ {e | ν {e} ≠ 0}) = 0 := by
  have hD : MeasurableSet {e : ℝ | ν {e} ≠ 0} := by
    have := Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id
    exact (by simpa [pos_iff_ne_zero] using this : {e : ℝ | ν {e} ≠ 0}.Countable).measurableSet
  rw [Anderson2D.densityMass_tsum_atoms, ← measure_inter_add_sdiff I hD]
  exact ⟨fun h => (ENNReal.add_right_inj (measure_ne_top _ _)).1 (h.trans (add_zero _).symm),
    fun h => by rw [h, add_zero]⟩

/-- The states in `J` carry at most the full spectral measure, (2.4) [eq:intensity]. No assumption
on the spectral type. -/
theorem Space.intensity_le_total (X : Space) {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    X.intensity M J (fun e _ => w e) ≤ X.total M J w := by
  cases X with
  | torus l hl => exact le_rfl
  | plane =>
    refine lintegral_mono_ae ?_
    filter_upwards [planeSum_eq_lintegral hM 0 hJ (g := fun e _ => w e) (hw.comp measurable_fst)
      fun _ _ _ _ => rfl] with ω hω
    refine hω.le.trans (lintegral_mono fun e => ?_)
    split_ifs
    · exact zero_le
    · exact le_rfl

/-- Under pure point spectrum on `J` the states carry the full spectral measure on `J`,
(2.4) [eq:intensity]. -/
theorem Space.intensity_eq_total {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    (h : ∀ᵐ ω ∂planeLaw, PurePointOn J (planeKernel M ω)) {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    Space.plane.intensity M J (fun e _ => w e) = Space.plane.total M J w := by
  refine lintegral_congr_ae ?_
  filter_upwards [planeSum_eq_lintegral hM 0 hJ (g := fun e _ => w e) (hw.comp measurable_fst)
    fun _ _ _ _ => rfl, h] with ω hω hpp
  have : IsFiniteMeasure (planeKernel M ω 0 0).variation :=
    Anderson2D.ComplexMeasure.isFiniteMeasure_variation _
  refine hω.trans (lintegral_congr_ae ((ae_restrict_iff' hJ).2 ?_))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((mass_eq_tsum_atoms_iff _ _).1 (hpp 0))]
    with e he heJ
  exact ite_eq_right fun h0 => he ⟨heJ, fun h1 => h1 h0⟩

/-- The vectors whose first maximizer is `x`, §2.1 [sec:intro], form a Borel set. -/
private theorem mass_measurableSet_anchored (x : Plane) :
    MeasurableSet {ψ : Plane → ℂ | Anderson2D.AnchoredAtOrigin fun z => ψ (z + x)} := by
  have hn : ∀ z : Plane, Measurable fun ψ : Plane → ℂ => ‖ψ z‖ := fun z =>
    (measurable_pi_apply z).norm
  refine measurableSet_setOfPred.2 (Measurable.and (Measurable.forall fun y => ?_)
    (Measurable.forall fun y => Measurable.imp ?_ measurable_const))
  · exact measurableSet_setOfPred.1 (measurableSet_le (hn _) (hn _))
  · exact measurableSet_setOfPred.1 (measurableSet_eq_fun (hn _) (hn _))

/-- The total variation of `μ_xx` of (2.18) [main:variation] at one energy is jointly Borel. -/
private theorem mass_measurable_variation (M : ℝ) (x : Plane) :
    Measurable fun p : (Plane → ℝ) × ℝ => (planeKernel M p.1 x x).variation {p.2} := by
  have h : ∀ (ω : Plane → ℝ) (e : ℝ), (planeKernel M ω x x).variation {e} =
      ENNReal.ofReal (planeKernel M ω x x {e}).re := fun ω e => by
    rw [planeKernel_eq, (Anderson2D.spectralKernel_diag M ω x).2 _ (measurableSet_singleton e),
      Complex.ofReal_re, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp only [h]
  simp only [planeKernel_eq]
  exact ENNReal.measurable_ofReal.comp (Complex.measurable_re.comp
    ((Anderson2D.reset_measurable_atom M x x).comp measurable_swap))

/-- A vector with its first maximizer at `y`, §2.1 [sec:intro], does not vanish there. -/
private theorem mass_apply_ne_zero {ψ : Plane → ℂ} (h0 : ψ ≠ 0) {y : Plane}
    (h : Anderson2D.AnchoredAtOrigin fun z => ψ (z + y)) : ψ y ≠ 0 := fun hy =>
  h0 (funext fun z => by simpa [hy] using h.1 (z - y))

/-- A unit vector of (2.3) [eq:radius] has total mass one. -/
private theorem mass_tsum_enorm_sq {ψ : Plane → ℂ} (h : IsUnitVec ψ) :
    ∑' y, ‖ψ y‖ₑ ^ 2 = 1 := by
  have hs : Summable fun y => ‖ψ y‖ ^ 2 := by simpa using h.1.summable (by norm_num)
  have e : ∀ y, ‖ψ y‖ₑ ^ 2 = ENNReal.ofReal (‖ψ y‖ ^ 2) := fun y => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs, h.2,
    ENNReal.ofReal_one]

/-- At a simple eigenvalue, the supremum over the unit eigenvectors of a phase-invariant weight of
(2.4) [eq:intensity] is its value at any of them. -/
private theorem mass_iSup_state {M : ℝ} {J : Set ℝ} {ω : Plane → ℝ} {e : ℝ} {ψ : Plane → ℂ}
    (hS : SimpleOn M ω Set.univ) (he : e ∈ J) (hψ : PlaneState M ω e ψ)
    {f : ℝ → (Plane → ℂ) → ℝ≥0∞} (hf : ∀ φ (c : ℂ), ‖c‖ = 1 → f e (c • φ) = f e φ) :
    (⨆ (φ : Plane → ℂ) (_ : e ∈ J ∧ PlaneState M ω e φ), f e φ) = f e ψ := by
  refine le_antisymm (iSup₂_le fun φ hφ => ?_) (le_iSup₂_of_le ψ ⟨he, hψ⟩ le_rfl)
  obtain ⟨c, rfl⟩ := hS e trivial ψ φ hψ.1 hφ.2.1
  refine (hf ψ c ?_).le
  have h1 := hφ.2.2.2
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, tsum_mul_left, hψ.2.2, mul_one] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

/-- If the weights of (2.4) [eq:intensity] add up to `f` at every unit eigenvector, their sums over
states add up to the sum of `f`, when the eigenvalues are simple. -/
private theorem mass_tsum_planeSum {M : ℝ} {J : Set ℝ} {ω : Plane → ℝ}
    (hS : SimpleOn M ω Set.univ) {G : Plane → ℝ → (Plane → ℂ) → ℝ≥0∞}
    {f : ℝ → (Plane → ℂ) → ℝ≥0∞}
    (hG : ∀ y e φ (c : ℂ), ‖c‖ = 1 → G y e (c • φ) = G y e φ)
    (hf : ∀ e φ (c : ℂ), ‖c‖ = 1 → f e (c • φ) = f e φ)
    (hsum : ∀ e ψ, PlaneState M ω e ψ → ∑' y, G y e ψ = f e ψ) :
    ∑' y, planeSum M J (G y) ω = planeSum M J f ω := by
  unfold planeSum
  rw [tsum_comm]
  refine tsum_congr fun e => ?_
  by_cases hex : e ∈ J ∧ ∃ ψ, PlaneState M ω e ψ
  · obtain ⟨he, ψ, hψ⟩ := hex
    simp only [fun y => mass_iSup_state hS he hψ (f := G y) (hG y e)]
    rw [mass_iSup_state hS he hψ (hf e)]
    exact hsum e ψ hψ
  · have h0 : ∀ k : (Plane → ℂ) → ℝ≥0∞,
        (⨆ (ψ : Plane → ℂ) (_ : e ∈ J ∧ PlaneState M ω e ψ), k ψ) = 0 := fun k =>
      nonpos_iff_eq_zero.1 (iSup₂_le fun ψ hψ => absurd ⟨hψ.1, ψ, hψ.2⟩ hex)
    simp only [h0, tsum_zero]

open Classical in
/-- The mass of each state may be sent to its first maximizer, §2.1 [sec:intro], for every Borel
set of energies and every mark. -/
theorem Space.intensity_eq_anchored {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    {m : ℝ → ℕ → ℝ≥0∞} (hm : ∀ r, Measurable fun e => m e r) :
    Space.plane.intensity M J m = ∫⁻ ω, planeSum M J
      (fun e ψ => if Anderson2D.AnchoredAtOrigin ψ then m e (planeRadius ψ) else 0) ω
        ∂planeLaw := by
  -- the weight, per unit mass at `x`, of a state with first maximizer `x` that is seen at `y`
  let g : Plane → Plane → ℝ → (Plane → ℂ) → ℝ≥0∞ := fun x y e χ =>
    if Anderson2D.AnchoredAtOrigin (fun z => χ (z + x)) then
      ‖χ y‖ₑ ^ 2 * (‖χ x‖ₑ ^ 2)⁻¹ * m e (planeRadius χ) else 0
  have hm' : Measurable fun p : ℝ × (Plane → ℂ) => m p.1 (planeRadius p.2) :=
    (measurable_from_prod_countable_left (f := fun p : ℝ × ℕ => m p.1 p.2) hm).comp
      (measurable_fst.prodMk (measurable_planeRadius.comp measurable_snd))
  have hg : ∀ x y, Measurable fun p : ℝ × (Plane → ℂ) => g x y p.1 p.2 := fun x y => by
    have hn : ∀ z : Plane, Measurable fun p : ℝ × (Plane → ℂ) => ‖p.2 z‖ₑ ^ 2 := fun z =>
      ((measurable_pi_apply z).comp measurable_snd).eNorm.pow_const 2
    exact Measurable.ite (measurable_snd (mass_measurableSet_anchored x))
      (((hn y).mul (hn x).inv).mul hm') measurable_const
  have hph : ∀ x y e χ (c : ℂ), ‖c‖ = 1 → g x y e (c • χ) = g x y e χ := fun x y e χ c hc => by
    have h : Anderson2D.AnchoredAtOrigin (fun z => (c • χ) (z + x)) ↔
        Anderson2D.AnchoredAtOrigin fun z => χ (z + x) := by
      simp only [Anderson2D.AnchoredAtOrigin, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
    have he : ∀ z, ‖(c • χ) z‖ₑ = ‖χ z‖ₑ := fun z => by
      rw [← ofReal_norm, ← ofReal_norm, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
    simp only [g, h, he, planeRadius_smul χ hc]
  -- the mass sent from `x` to `y`
  let F : Plane → Plane → (Plane → ℝ) → ℝ≥0∞ := fun x y ω =>
    ∫⁻ e in J, (if (planeKernel M ω x x).variation {e} = 0 then 0
      else g x y e (atomVec M ω x e)) ∂(planeKernel M ω x x).variation
  have hFm : ∀ x y, Measurable (F x y) := fun x y => by
    have hf : Measurable fun p : (Plane → ℝ) × ℝ =>
        if (planeKernel M p.1 x x).variation {p.2} = 0 then 0
        else g x y p.2 (atomVec M p.1 x p.2) :=
      Measurable.ite (mass_measurable_variation M x (measurableSet_singleton 0))
        measurable_const ((hg x y).comp (measurable_snd.prodMk (measurable_atomVec M x)))
    have hκ : Measurable fun ω => (planeKernel M ω x x).variation := by
      simp only [planeKernel_eq]
      exact Anderson2D.densityMass_measurable_variation M x
    let κ : ProbabilityTheory.Kernel (Plane → ℝ) ℝ :=
      ⟨fun ω => (planeKernel M ω x x).variation, hκ⟩
    have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun ω => ⟨by
      change (planeKernel M ω x x).variation Set.univ = 1
      rw [planeKernel_eq]
      exact (Anderson2D.spectralKernel_diag M ω x).1⟩⟩
    let k : (Plane → ℝ) → ℝ → ℝ≥0∞ := fun ω e =>
      if (planeKernel M ω x x).variation {e} = 0 then 0 else g x y e (atomVec M ω x e)
    have h : Measurable fun ω => ∫⁻ e, J.indicator (k ω) e ∂κ ω :=
      Measurable.lintegral_kernel_prod_right (hf.indicator (measurable_snd hJ))
    simp only [lintegral_indicator hJ] at h
    exact h
  have hFc : ∀ x y a ω, F (x + a) (y + a) ω = F x y fun z => ω (z + a) := fun x y a ω => by
    have hk : ∀ u v, planeKernel M (fun z => ω (z + a)) u v = planeKernel M ω (u + a) (v + a) :=
      fun u v => by
        rw [planeKernel_eq, planeKernel_eq]
        exact Anderson2D.spectralKernel_shift M ω a v u
    have hv : ∀ e, atomVec M (fun z => ω (z + a)) x e =
        fun z => atomVec M ω (x + a) e (z + a) := fun e => by
      funext z
      simp only [atomVec, hk]
    have hg' : ∀ e χ, g x y e (fun z => χ (z + a)) = g (x + a) (y + a) e χ := fun e χ => by
      simp only [g, planeRadius_shift, add_assoc]
    simp only [F, hk, hv, hg']
  have hF : ∀ᵐ ω ∂planeLaw, ∀ x y,
      planeSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g x y e ψ) ω = F x y ω :=
    ae_all_iff.2 fun x => ae_all_iff.2 fun y => planeSum_eq_lintegral hM x hJ (hg x y) (hph x y)
  have hwph : ∀ x y z e χ (c : ℂ), ‖c‖ = 1 →
      ‖(c • χ) z‖ₑ ^ 2 * g x y e (c • χ) = ‖χ z‖ₑ ^ 2 * g x y e χ := fun x y z e χ c hc => by
    have he : ‖(c • χ) z‖ₑ = ‖χ z‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
    rw [he, hph x y e χ c hc]
  -- all the mass received at the origin is the mass of the states there
  have hin : ∀ᵐ ω ∂planeLaw,
      planeSum M J (fun e ψ => ‖ψ 0‖ₑ ^ 2 * m e (planeRadius ψ)) ω = ∑' y, F y 0 ω := by
    filter_upwards [hF, Anderson2D.ae_simpleOn_univ hM] with ω hω hS
    simp only [← hω]
    refine (mass_tsum_planeSum hS (fun y e φ c hc => hwph y 0 y e φ c hc)
      (fun e φ c hc => ?_) fun e ψ hψ => ?_).symm
    · have he : ‖(c • φ) 0‖ₑ = ‖φ 0‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
      rw [he, planeRadius_smul φ hc]
    obtain ⟨y₀, hy₀⟩ := Anderson2D.densityMass_exists_anchor hψ.1.1 hψ.1.2.1
    rw [tsum_eq_single y₀]
    · have h0 : ‖ψ y₀‖ₑ ^ 2 ≠ 0 := by simp [mass_apply_ne_zero hψ.1.2.1 hy₀]
      have htop : ‖ψ y₀‖ₑ ^ 2 ≠ ⊤ := by simp
      simp only [g, ite_eq_left hy₀]
      rw [mul_comm (‖ψ 0‖ₑ ^ 2), mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel h0 htop, one_mul]
    · intro y hy
      have : ¬Anderson2D.AnchoredAtOrigin fun z => ψ (z + y) := fun h =>
        hy (Anderson2D.densityMass_anchor_unique one_ne_zero (one_smul ℂ ψ).symm h hy₀)
      simp only [g, ite_eq_right this, mul_zero]
  -- all the mass sent from the origin is the number of states anchored there
  have hout : ∀ᵐ ω ∂planeLaw, ∑' y, F 0 y ω = planeSum M J
      (fun e ψ => if Anderson2D.AnchoredAtOrigin ψ then m e (planeRadius ψ) else 0) ω := by
    filter_upwards [hF, Anderson2D.ae_simpleOn_univ hM] with ω hω hS
    simp only [← hω]
    refine mass_tsum_planeSum hS (fun y e φ c hc => hwph 0 y 0 e φ c hc)
      (fun e φ c hc => ?_) fun e ψ hψ => ?_
    · have h : Anderson2D.AnchoredAtOrigin (c • φ) ↔ Anderson2D.AnchoredAtOrigin φ := by
        simp only [Anderson2D.AnchoredAtOrigin, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
      simp only [h, planeRadius_smul φ hc]
    have h0 : (fun z => ψ (z + 0)) = ψ := by simp
    simp only [g, h0]
    split_ifs with ha
    · have hx : ψ 0 ≠ 0 := mass_apply_ne_zero hψ.1.2.1 (by rwa [h0])
      have hne : ‖ψ 0‖ₑ ^ 2 ≠ 0 := by simp [hx]
      have htop : ‖ψ 0‖ₑ ^ 2 ≠ ⊤ := by simp
      have : ∀ y, ‖ψ 0‖ₑ ^ 2 * (‖ψ y‖ₑ ^ 2 * (‖ψ 0‖ₑ ^ 2)⁻¹ * m e (planeRadius ψ)) =
          ‖ψ y‖ₑ ^ 2 * m e (planeRadius ψ) := fun y => by
        rw [mul_comm (‖ψ y‖ₑ ^ 2), mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hne htop,
          one_mul]
      rw [tsum_congr this, ENNReal.tsum_mul_right, mass_tsum_enorm_sq hψ.2, one_mul]
    · simp
  calc Space.plane.intensity M J m = ∫⁻ ω, ∑' y, F y 0 ω ∂planeLaw := lintegral_congr_ae hin
    _ = ∫⁻ ω, ∑' y, F 0 y ω ∂planeLaw := (Anderson2D.lintegral_tsum_transport hFm hFc).symm
    _ = _ := lintegral_congr_ae hout

/-- For a condition on the energy and the radius, the intensity (2.4) [eq:intensity] is the mean
number of anchored states. -/
theorem Space.intensity_ind_eq_anchoredCount {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) {F : ℝ → ℕ → Prop} (hF : ∀ r, MeasurableSet {e | F e r}) :
    Space.plane.intensity M J (Space.ind F) =
      ∫⁻ ω, Anderson2D.anchoredCount M J (fun e ψ => F e (planeRadius ψ)) ω ∂planeLaw := by
  classical
  rw [Space.intensity_eq_anchored hM hJ (m := Space.ind F) fun r =>
    Measurable.ite (hF r) measurable_const measurable_const]
  refine lintegral_congr fun ω => ?_
  unfold planeSum Anderson2D.anchoredCount
  rw [← ENNReal.tsum_set_one, tsum_subtype _ fun _ => (1 : ℝ≥0∞)]
  refine tsum_congr fun e => ?_
  rw [Set.indicator_apply]
  split_ifs with he
  · obtain ⟨heJ, ψ, h1, h2, h3, h4⟩ := he
    refine le_antisymm (iSup₂_le fun φ _ => ?_) (le_iSup₂_of_le ψ ⟨heJ, h1, h2⟩ ?_)
    · dsimp only [Space.ind]
      split_ifs <;> simp
    · simp [Space.ind, h3, h4]
  · refine nonpos_iff_eq_zero.1 (iSup₂_le fun ψ hψ => ?_)
    dsimp only [Space.ind]
    split_ifs with h1 h2
    · exact absurd ⟨hψ.1, ψ, hψ.2.1, hψ.2.2, h1, h2⟩ he
    · exact le_rfl
    · exact le_rfl

/-- Pure point spectrum passes to subsets, Theorem 1 [th:scales]. -/
theorem PurePointOn.mono {I J : Set ℝ} {μ : Plane → Plane → ComplexMeasure ℝ}
    (h : PurePointOn I μ) (hJ : J ⊆ I) : PurePointOn J μ := fun x => by
  have : IsFiniteMeasure (μ x x).variation :=
    Anderson2D.ComplexMeasure.isFiniteMeasure_variation _
  exact Anderson2D.densityMass_tsum_atoms_mono hJ (h x)

/-- Pure point spectrum passes to unions, as in the proof of Corollary 5 [cor:band]. -/
theorem PurePointOn.union {I J : Set ℝ} {μ : Plane → Plane → ComplexMeasure ℝ}
    (hI : PurePointOn I μ) (hJ : PurePointOn J μ) : PurePointOn (I ∪ J) μ := fun x => by
  have : IsFiniteMeasure (μ x x).variation :=
    Anderson2D.ComplexMeasure.isFiniteMeasure_variation _
  refine (mass_eq_tsum_atoms_iff _ _).2 ?_
  rw [Set.union_sdiff_distrib]
  exact measure_union_null ((mass_eq_tsum_atoms_iff _ _).1 (hI x))
    ((mass_eq_tsum_atoms_iff _ _).1 (hJ x))

end AndersonEdge
