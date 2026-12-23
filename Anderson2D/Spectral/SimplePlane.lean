module

public import Anderson2D.Spectral.Reset
public import Anderson2D.Plane.Atom
public import Anderson2D.Spectral.VariationOpen
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Simplicity of the plane eigenvalues

Almost surely every eigenvalue of the plane operator is simple, §3 [sec:spectral].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D

/-! ### Atoms of the diagonal spectral measures -/

private theorem simplePlane_isProbabilityMeasure (M : ℝ) (ω : Plane → ℝ) (x : Plane) :
    IsProbabilityMeasure (spectralKernel M ω x x).variation :=
  ⟨(spectralKernel_diag M ω x).1⟩

/-- The diagonal measure and its variation have the same atoms. -/
private theorem simplePlane_variation_singleton {M : ℝ} {ω : Plane → ℝ} {x : Plane} {e : ℝ} :
    (spectralKernel M ω x x).variation {e} ≠ 0 ↔ spectralKernel M ω x x {e} ≠ 0 := by
  have := simplePlane_isProbabilityMeasure M ω x
  rw [(spectralKernel_diag M ω x).2 _ (measurableSet_singleton e), Ne, Ne,
    Complex.ofReal_eq_zero, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)]

/-- A diagonal spectral measure has countably many atoms. -/
private theorem simplePlane_countable_atoms (M : ℝ) (ω : Plane → ℝ) (x : Plane) :
    {e : ℝ | spectralKernel M ω x x {e} ≠ 0}.Countable := by
  have := simplePlane_isProbabilityMeasure M ω x
  have h := Measure.countable_meas_level_set_pos
    (μ := (spectralKernel M ω x x).variation) (g := id) measurable_id
  refine h.mono fun e he => ?_
  simpa [pos_iff_ne_zero] using simplePlane_variation_singleton.2 he

/-- The diagonal spectral measure is a measurable function of the sample. -/
private theorem simplePlane_measurable_variation (M : ℝ) (x : Plane) :
    Measurable fun ω => (spectralKernel M ω x x).variation := by
  have := fun ω => simplePlane_isProbabilityMeasure M ω x
  exact Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq (α := ℝ)) isPiSystem_isOpen
    fun s hs => variationOpen_measurable M x x hs

/-! ### Common atoms after a reset -/

/-- The mass that the spectral measure at `y`, with the potential variable at `x` reset to `0`,
gives to the atoms of the spectral measure at `x`. -/
def simplePlane_commonMass (M : ℝ) (x y : Plane) (ω : Plane → ℝ) : ℝ≥0∞ :=
  (spectralKernel M (Function.update ω x 0) y y).variation
    {e | spectralKernel M ω x x {e} ≠ 0}

/-- The common mass is measurable in the sample. -/
theorem simplePlane_measurable_commonMass (M : ℝ) (x y : Plane) :
    Measurable (simplePlane_commonMass M x y) := by
  have hu : Measurable fun ω : Plane → ℝ => Function.update ω x 0 :=
    measurable_update'.comp (measurable_id.prodMk measurable_const)
  have hD : MeasurableSet {p : (Plane → ℝ) × ℝ | spectralKernel M p.1 x x {p.2} ≠ 0} :=
    ((reset_measurable_atom M x x).comp measurable_swap) (measurableSet_singleton 0).compl
  let κ : ProbabilityTheory.Kernel (Plane → ℝ) ℝ :=
    ⟨fun ω => (spectralKernel M (Function.update ω x 0) y y).variation,
      (simplePlane_measurable_variation M y).comp hu⟩
  have : ProbabilityTheory.IsMarkovKernel κ :=
    ⟨fun ω => simplePlane_isProbabilityMeasure M (Function.update ω x 0) y⟩
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) hD

/-- Almost surely the spectral measure at `x` and the reset spectral measure at `y` have no common
atom, §3 [sec:spectral]. -/
theorem simplePlane_commonMass_ae_eq_zero {M : ℝ} (hM : 0 < M) (x y : Plane) :
    ∀ᵐ ω ∂planeLaw, simplePlane_commonMass M x y ω = 0 := by
  refine reset_ae_of_forall_ae x
    (simplePlane_measurable_commonMass M x y (measurableSet_singleton 0)) fun ω => ?_
  have hc := simplePlane_countable_atoms M (Function.update ω x 0) y
  filter_upwards [(ae_ball_iff hc).2 fun e _ => reset_atom_ae_eq_zero hM ω x e] with s hs
  rw [simplePlane_commonMass, reset_spectralKernel_update,
    measure_null_iff_singleton (simplePlane_countable_atoms M (Function.update ω x s) x)]
  intro e he
  by_contra h
  exact he (hs e (simplePlane_variation_singleton.1 h))

/-! ### Simplicity -/

/-- An eigenvector that vanishes at `x` is an eigenvector for every value of the potential
at `x`. -/
theorem simplePlane_isPlaneEigen_update {M : ℝ} {ω : Plane → ℝ} {e : ℝ} {χ : Plane → ℂ}
    (h : IsPlaneEigen M ω e χ) {x : Plane} (hx : χ x = 0) (s : ℝ) :
    IsPlaneEigen M (Function.update ω x s) e χ := by
  refine ⟨h.1, h.2.1, fun w => ?_⟩
  rw [← h.2.2 w]
  by_cases hw : w = x
  · subst hw
    simp [planeApply, hx]
  · simp [planeApply, Function.update_of_ne hw]

/-- If no spectral measure has an atom in common with a reset one, every eigenvalue is simple. -/
theorem simplePlane_simpleOn {M : ℝ} {ω : Plane → ℝ}
    (h : ∀ x y, simplePlane_commonMass M x y ω = 0) : SimpleOn M ω Set.univ := by
  intro e _ ψ φ hψ hφ
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hψ.2.1
  have hx : ψ x ≠ 0 := hx
  refine ⟨φ x / ψ x, ?_⟩
  by_contra hne
  set s : ℂ := φ x / ψ x with hs
  have hχ : IsPlaneEigen M ω e (φ - s • ψ) := by
    refine ⟨hφ.1.sub (hψ.1.const_smul s), sub_ne_zero.2 hne, fun w => ?_⟩
    have h1 := hφ.2.2 w
    have h2 := hψ.2.2 w
    simp only [planeApply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination h1 - s * h2
  have hχx : (φ - s • ψ) x = 0 := by
    simp [hs, div_mul_cancel₀ _ hx]
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hχ.2.1
  have h1 := atom_ne_zero_of_isPlaneEigen (isSpectralKernel_spectralKernel M ω) hψ hx
  have h2 := atom_ne_zero_of_isPlaneEigen
    (isSpectralKernel_spectralKernel M (Function.update ω x 0))
    (simplePlane_isPlaneEigen_update hχ hχx 0) hy
  exact simplePlane_variation_singleton.2 h2
    (measure_mono_null (Set.singleton_subset_iff.2 h1) (h x y))

/-- Almost surely every eigenvalue of the plane operator is simple. -/
theorem ae_simpleOn_univ {M : ℝ} (hM : 0 < M) : ∀ᵐ ω ∂planeLaw, SimpleOn M ω Set.univ := by
  filter_upwards [ae_all_iff.2 fun x => ae_all_iff.2 fun y =>
    simplePlane_commonMass_ae_eq_zero hM x y] with ω hω
  exact simplePlane_simpleOn hω

end Anderson2D
