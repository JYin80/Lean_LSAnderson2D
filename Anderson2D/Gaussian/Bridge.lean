module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Sum and bridge of two Gaussian increments

Two independent centered real Gaussian increments `X`, `Y` of variances `a` and `b`, the
first and second pieces of one Gaussian path in variance time: the endpoint `S = X + Y` and the
centered bridge value `X - a / (a + b) · S` are independent, with variances `a + b` and
`a b / (a + b)`; this is the splitting of an increment path used in Sections 27 and 33–34.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace Anderson2D.Gaussian

/-- The joint law of two independent centered Gaussian increments of variances `a`, `b`. -/
def pairLaw (a b : ℝ≥0) : Measure (ℝ × ℝ) := (gaussianReal 0 a).prod (gaussianReal 0 b)

/-- The first coordinate has law `N(0, a)`. -/
private lemma pairLaw_hasLaw_fst (a b : ℝ≥0) :
    HasLaw Prod.fst (gaussianReal 0 a) (pairLaw a b) :=
  ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩

/-- The second coordinate has law `N(0, b)`. -/
private lemma pairLaw_hasLaw_snd (a b : ℝ≥0) :
    HasLaw Prod.snd (gaussianReal 0 b) (pairLaw a b) :=
  ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩

/-- The two coordinates are independent. -/
private lemma pairLaw_indepFun_coord (a b : ℝ≥0) : IndepFun Prod.fst Prod.snd (pairLaw a b) :=
  indepFun_prod (X := id) (Y := id) measurable_id measurable_id

/-- The endpoint has variance `a + b`. -/
theorem pairLaw_map_sum (a b : ℝ≥0) :
    (pairLaw a b).map (fun p => p.1 + p.2) = gaussianReal 0 (a + b) := by
  have h := gaussianReal_add_gaussianReal_of_indepFun (pairLaw_indepFun_coord a b)
    (pairLaw_hasLaw_fst a b) (pairLaw_hasLaw_snd a b)
  rw [add_zero] at h
  exact h

end Anderson2D.Gaussian
