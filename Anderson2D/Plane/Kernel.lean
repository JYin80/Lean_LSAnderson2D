module

public import Anderson2D.Plane.Column
public import Anderson2D.Plane.Stieltjes
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-!
# Uniqueness of the spectral kernel

Two spectral kernels of the same plane operator are equal.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ComplexConjugate BoundedContinuousFunction

noncomputable section

namespace Anderson2D

/-- (2a) Uniqueness of the spectral kernel. -/
theorem isSpectralKernel_unique {M : ℝ} {ω : Plane → ℝ}
    {μ μ' : Plane → Plane → ComplexMeasure ℝ}
    (h : IsSpectralKernel M ω μ) (h' : IsSpectralKernel M ω μ') : μ = μ' := by
  funext y x
  refine ComplexMeasure.ext_of_stieltjes fun z hz => ?_
  exact congrFun ((h x z hz).unique hz (h' x z hz)) y

end Anderson2D
