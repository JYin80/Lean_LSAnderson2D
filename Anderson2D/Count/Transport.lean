module

public import Anderson2D.MainDefs

/-!
# Mass transport on the plane lattice

The plane law is invariant under translations, and the mean mass sent from the origin equals the
mean mass received there, as used for (3.2) [sp:density].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D

/-- The plane law is invariant under translation of the sample. -/
theorem measurePreserving_planeShift (a : Plane) :
    MeasurePreserving (fun (ω : Plane → ℝ) (z : Plane) => ω (z + a)) planeLaw planeLaw := by
  refine ⟨Measurable.of_eval fun z => measurable_pi_apply (z + a), ?_⟩
  have hshift : (fun (ω : Plane → ℝ) (z : Plane) => ω (z + a)) =
      MeasurableEquiv.piCongrLeft (fun _ : Plane => ℝ) (Equiv.subRight a) := by
    funext ω z
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [hshift]
  exact Measure.infinitePi_map_piCongrLeft (X := fun _ : Plane => ℝ)
    (fun _ : Plane => ProbabilityTheory.gaussianReal 0 1) (Equiv.subRight a)

/-- Mass transport on `ℤ²` under the plane law, for a covariant nonnegative `F`. -/
theorem lintegral_tsum_transport {F : Plane → Plane → (Plane → ℝ) → ℝ≥0∞}
    (hF : ∀ x y, Measurable (F x y))
    (hcov : ∀ x y a ω, F (x + a) (y + a) ω = F x y fun z => ω (z + a)) :
    ∫⁻ ω, ∑' y, F 0 y ω ∂planeLaw = ∫⁻ ω, ∑' y, F y 0 ω ∂planeLaw := by
  have hterm : ∀ y, ∫⁻ ω, F 0 y ω ∂planeLaw = ∫⁻ ω, F (-y) 0 ω ∂planeLaw := by
    intro y
    have hy : F 0 y = fun ω => F (-y) 0 fun z => ω (z + y) := by
      funext ω
      simpa only [neg_add_cancel, zero_add] using hcov (-y) 0 y ω
    rw [hy]
    exact (measurePreserving_planeShift y).lintegral_comp (hF (-y) 0)
  rw [lintegral_tsum fun y => (hF 0 y).aemeasurable,
    lintegral_tsum fun y => (hF y 0).aemeasurable]
  simp_rw [hterm]
  exact (Equiv.neg Plane).tsum_eq fun y => ∫⁻ ω, F y 0 ω ∂planeLaw

end Anderson2D
