module

public import Anderson2D.Count.DensityMass
public import Anderson2D.Spectral.SimplePlane
public import AndersonEdge.Count.Radius

/-!
# Sums over states on the plane

The unit eigenvector at an atom of a diagonal spectral measure is read off the column of the
spectral kernel. So a sum over states of (2.4) [eq:intensity] is an integral against the spectral
measure, for every Borel set of energies.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AndersonEdge

/-- The unit eigenvector at `e` read off the column at `x` of the spectral kernel of
(2.18) [main:variation]: `y ↦ μ_yx{e} / √(μ_xx{e})`. It is `0` if `e` is not an atom of `μ_xx`. -/
noncomputable def atomVec (M : ℝ) (ω : Plane → ℝ) (x : Plane) (e : ℝ) : Plane → ℂ := fun y =>
  planeKernel M ω y x {e} / (Real.sqrt ((planeKernel M ω x x).variation {e}).toReal : ℂ)

/-- The total variation of `μ_xx` of (2.18) [main:variation] at one energy is the real part of the
atom. -/
private theorem variation_atom (M : ℝ) (ω : Plane → ℝ) (x : Plane) (e : ℝ) :
    (planeKernel M ω x x).variation {e} = ENNReal.ofReal (planeKernel M ω x x {e}).re := by
  rw [planeKernel_eq, (Anderson2D.spectralKernel_diag M ω x).2 _ (measurableSet_singleton e),
    Complex.ofReal_re, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The total variation of `μ_xx` of (2.18) [main:variation] at one energy is jointly Borel in the
sample and the energy. -/
private theorem measurable_variation_atom (M : ℝ) (x : Plane) :
    Measurable fun p : (Plane → ℝ) × ℝ => (planeKernel M p.1 x x).variation {p.2} := by
  simp only [variation_atom]
  simp only [planeKernel_eq]
  exact ENNReal.measurable_ofReal.comp (Complex.measurable_re.comp
    ((Anderson2D.reset_measurable_atom M x x).comp measurable_swap))

/-- The radius (2.3) [eq:radius] on the plane is a Borel function of the vector. -/
theorem measurable_planeRadius : Measurable (planeRadius : (Plane → ℂ) → ℕ) := by
  refine measurable_of_Iic fun k => ?_
  have h : planeRadius ⁻¹' Set.Iic k = {ψ : Plane → ℂ | planeHalfMassWithin ψ k} ∪
      (⋃ m : ℕ, {ψ : Plane → ℂ | planeHalfMassWithin ψ m})ᶜ := by
    ext ψ
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    constructor
    · intro h
      refine or_iff_not_imp_right.2 fun hex => ?_
      exact planeHalfMassWithin_mono (Nat.cast_le.2 h)
        (Nat.sInf_mem (s := {m : ℕ | planeHalfMassWithin ψ m}) (not_not.1 hex))
    · rintro (h | h)
      · exact Nat.sInf_le h
      · have h0 : {m : ℕ | planeHalfMassWithin ψ m} = ∅ :=
          Set.eq_empty_of_forall_notMem fun m hm => h ⟨m, hm⟩
        rw [planeRadius, h0, Nat.sInf_empty]
        exact Nat.zero_le _
  rw [h]
  exact (measurableSet_planeHalfMassWithin _).union
    (MeasurableSet.iUnion fun m : ℕ => measurableSet_planeHalfMassWithin (m : ℝ)).compl

/-- The vector `atomVec` is jointly Borel in the sample and the energy, §13.1 [inw:5]. -/
theorem measurable_atomVec (M : ℝ) (x : Plane) :
    Measurable fun p : (Plane → ℝ) × ℝ => atomVec M p.1 x p.2 := by
  refine Measurable.of_eval fun y => Measurable.div ?_ ?_
  · simp only [planeKernel_eq]
    exact (Anderson2D.reset_measurable_atom M y x).comp measurable_swap
  · exact Complex.measurable_ofReal.comp (measurable_variation_atom M x).ennreal_toReal.sqrt

/-- At a simple eigenvalue, `atomVec` is the unit eigenvector up to a phase, and the atom of `μ_xx`
is the mass at `x`, as in (2.4) [eq:intensity]. -/
theorem atomVec_spec {M : ℝ} {ω : Plane → ℝ} {e : ℝ} {ψ : Plane → ℂ} (hS : SimpleOn M ω {e})
    (hψ : PlaneState M ω e ψ) (x : Plane) :
    (planeKernel M ω x x).variation {e} = ‖ψ x‖ₑ ^ 2 ∧
      (ψ x ≠ 0 → ∃ c : ℂ, ‖c‖ = 1 ∧ atomVec M ω x e = c • ψ) := by
  have hatom : ∀ y, planeKernel M ω y x {e} = ψ y * star (ψ x) := fun y => by
    rw [planeKernel_eq]
    exact Anderson2D.spectralKernel_atom_eq hS hψ.1 hψ.2 x y
  have hvar : (planeKernel M ω x x).variation {e} = ‖ψ x‖ₑ ^ 2 := by
    rw [variation_atom, hatom, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine ⟨hvar, fun h0 => ⟨star (ψ x) / (‖ψ x‖ : ℂ), ?_, ?_⟩⟩
  · rw [norm_div, norm_star, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
  · funext y
    rw [atomVec, hatom, hvar, ENNReal.toReal_pow, toReal_eNorm, Real.sqrt_sq (norm_nonneg _),
      Pi.smul_apply, smul_eq_mul]
    ring

/-- The total variation of the spectral kernel (2.18) [main:variation] on a Borel set is a
measurable function of the sample. -/
theorem measurable_planeKernel_variation (M : ℝ) (x y : Plane) {J : Set ℝ}
    (hJ : MeasurableSet J) : Measurable fun ω => (planeKernel M ω y x).variation J := by
  simp only [planeKernel_eq]
  have h : Measurable fun ω => (Anderson2D.spectralKernel M ω y x).variation :=
    Measurable.measure_of_isPiSystem (BorelSpace.measurable_eq (α := ℝ)) isPiSystem_isOpen
      (fun _ hs => Anderson2D.variationOpen_measurable M x y hs)
      (Anderson2D.variationOpen_measurable M x y isOpen_univ)
  exact (Measure.measurable_coe hJ).comp h

/-- The sum over states in (2.4) [eq:intensity], weighted by the mass at `x`, is an integral over
the atoms of `μ_xx` in `J`. -/
theorem planeSum_eq_lintegral {M : ℝ} (hM : 0 < M) (x : Plane) {J : Set ℝ} (hJ : MeasurableSet J)
    {g : ℝ → (Plane → ℂ) → ℝ≥0∞} (hg : Measurable fun p : ℝ × (Plane → ℂ) => g p.1 p.2)
    (hph : ∀ e ψ (c : ℂ), ‖c‖ = 1 → g e (c • ψ) = g e ψ) :
    ∀ᵐ ω ∂planeLaw, planeSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g e ψ) ω =
      ∫⁻ e in J, (if (planeKernel M ω x x).variation {e} = 0 then 0 else g e (atomVec M ω x e))
        ∂(planeKernel M ω x x).variation := by
  filter_upwards [Anderson2D.ae_simpleOn_univ hM] with ω hω
  set ν := (planeKernel M ω x x).variation with hν
  have : IsFiniteMeasure ν := Anderson2D.ComplexMeasure.isFiniteMeasure_variation _
  let h : ℝ → ℝ≥0∞ := fun e => if ν {e} = 0 then 0 else g e (atomVec M ω x e)
  change _ = ∫⁻ e in J, h e ∂ν
  let D : Set ℝ := {e | ν {e} ≠ 0}
  have hD : D.Countable := by
    simpa [D, pos_iff_ne_zero] using
      Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id
  have key : ∀ e, (⨆ (ψ : Plane → ℂ) (_ : e ∈ J ∧ PlaneState M ω e ψ), ‖ψ x‖ₑ ^ 2 * g e ψ) =
      (J ∩ D).indicator (fun e => h e * ν {e}) e := by
    intro e
    by_cases heJ : e ∈ J
    swap
    · simp [heJ]
    have hterm : ∀ ψ, PlaneState M ω e ψ → ‖ψ x‖ₑ ^ 2 * g e ψ = h e * ν {e} := by
      intro ψ hψ
      obtain ⟨hvar, hphase⟩ := atomVec_spec (fun e' _ => hω e' trivial : SimpleOn M ω {e}) hψ x
      rw [← hν] at hvar
      by_cases h0 : ν {e} = 0
      · rw [← hvar, h0, zero_mul, mul_zero]
      · have hx : ψ x ≠ 0 := fun hx => h0 (by rw [hvar, hx]; simp)
        obtain ⟨c, hc, hc'⟩ := hphase hx
        have hh : h e = g e ψ := by simp only [h, ite_eq_right h0, hc', hph e ψ c hc]
        rw [hh, hvar, mul_comm]
    by_cases h0 : ν {e} = 0
    · rw [Set.indicator_of_notMem (show e ∉ J ∩ D from fun hm => hm.2 h0)]
      refine nonpos_iff_eq_zero.1 (iSup₂_le fun ψ hψ => ?_)
      rw [hterm ψ hψ.2, h0, mul_zero]
    · rw [Set.indicator_of_mem (show e ∈ J ∩ D from ⟨heJ, h0⟩)]
      have h0' : (Anderson2D.spectralKernel M ω x x).variation {e} ≠ 0 := by
        rw [← planeKernel_eq]
        exact h0
      obtain ⟨ψ, h1, h2⟩ := Anderson2D.densityMass_exists_unit_of_atom h0'
      exact le_antisymm (iSup₂_le fun φ hφ => (hterm φ hφ.2).le)
        (le_iSup₂_of_le ψ ⟨heJ, h1, h2⟩ (hterm ψ ⟨h1, h2⟩).ge)
  calc planeSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * g e ψ) ω
      = ∑' e, (J ∩ D).indicator (fun e => h e * ν {e}) e := tsum_congr key
    _ = ∑' e : (J ∩ D : Set ℝ), h e * ν {(e : ℝ)} :=
        (tsum_subtype (J ∩ D) fun e => h e * ν {e}).symm
    _ = ∫⁻ e in J ∩ D, h e ∂ν := (lintegral_countable h (hD.mono Set.inter_subset_right)).symm
    _ = ∫⁻ e in J, h e ∂ν := by
        have hDh : D.indicator h = h :=
          Set.indicator_eq_self.2 fun e he h0 => he (ite_eq_left h0)
        rw [Set.inter_comm, ← setLIntegral_indicator hD.measurableSet, hDh]

/-- The sum over states of (2.4) [eq:intensity] on the plane is a.e. measurable, for every Borel set
of energies and every Borel phase-invariant weight. -/
theorem aemeasurable_planeSum {M : ℝ} (hM : 0 < M) (x : Plane) {J : Set ℝ} (hJ : MeasurableSet J)
    {g : ℝ → (Plane → ℂ) → ℝ≥0∞} (hg : Measurable fun p : ℝ × (Plane → ℂ) => g p.1 p.2)
    (hph : ∀ e ψ (c : ℂ), ‖c‖ = 1 → g e (c • ψ) = g e ψ) :
    AEMeasurable (planeSum M J fun e ψ => ‖ψ x‖ₑ ^ 2 * g e ψ) planeLaw := by
  let h : (Plane → ℝ) → ℝ → ℝ≥0∞ := fun ω e =>
    if (planeKernel M ω x x).variation {e} = 0 then 0 else g e (atomVec M ω x e)
  have hF : Measurable fun p : (Plane → ℝ) × ℝ => h p.1 p.2 :=
    Measurable.ite (measurable_variation_atom M x (measurableSet_singleton 0)) measurable_const
      (hg.comp (measurable_snd.prodMk (measurable_atomVec M x)))
  have hκ : Measurable fun ω => (planeKernel M ω x x).variation := by
    simp only [planeKernel_eq]
    exact Anderson2D.densityMass_measurable_variation M x
  let κ : ProbabilityTheory.Kernel (Plane → ℝ) ℝ :=
    ⟨fun ω => (planeKernel M ω x x).variation, hκ⟩
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun ω => ⟨by
    change (planeKernel M ω x x).variation Set.univ = 1
    rw [planeKernel_eq]
    exact (Anderson2D.spectralKernel_diag M ω x).1⟩⟩
  have hm : Measurable fun ω => ∫⁻ e, J.indicator (h ω) e ∂κ ω :=
    Measurable.lintegral_kernel_prod_right (hF.indicator (measurable_snd hJ))
  refine ⟨_, hm, ?_⟩
  filter_upwards [planeSum_eq_lintegral hM x hJ hg hph] with ω hω
  rw [hω, ← lintegral_indicator hJ]
  rfl

end AndersonEdge
