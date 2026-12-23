module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Complex.Basic

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Multiaffine polynomials

A multiaffine polynomial `∑_T a_T ∏_{i ∈ T} z_i` in complex coordinates, its derivatives
`∂_S`, and its expansion along a line, as for `F` and `g` in §31.2.
-/

@[expose] public section

noncomputable section

namespace Anderson2D.TwoGauss

/-- A multiaffine polynomial `∑_T a_T ∏_{i ∈ T} z_i`, as `F` in §31.2. -/
def multiaffine {n : ℕ} (a : Finset (Fin n) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∑ T, a T * ∏ i ∈ T, z i

/-- The derivative `∂_S` of `multiaffine a`, as in (31.6). -/
def partialS {n : ℕ} (a : Finset (Fin n) → ℂ) (S : Finset (Fin n)) (z : Fin n → ℂ) : ℂ :=
  ∑ T with S ⊆ T, a T * ∏ i ∈ T \ S, z i

/-- Taylor expansion of a multiaffine polynomial along a line, as used for `g` in
§31.2. -/
theorem multiaffine_add_smul {n : ℕ} (a : Finset (Fin n) → ℂ) (z y : Fin n → ℂ) (t : ℂ) :
    multiaffine a (z + t • y) = ∑ S, partialS a S z * ∏ i ∈ S, (t * y i) := by
  have hprod : ∀ T : Finset (Fin n), ∏ i ∈ T, (z + t • y) i
      = ∑ S ∈ T.powerset, (∏ i ∈ S, (t * y i)) * ∏ i ∈ T \ S, z i := by
    intro T
    rw [← Finset.prod_add]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [add_comm]
  have hpow : ∀ T : Finset (Fin n), T.powerset = Finset.univ.filter (· ⊆ T) := by
    intro T
    ext S
    simp
  unfold multiaffine partialS
  simp_rw [hprod, hpow, Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
  by_cases h : S ⊆ T <;> simp [h]
  ring

end Anderson2D.TwoGauss
