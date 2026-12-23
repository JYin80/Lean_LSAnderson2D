module

public import Anderson2D.TwoGauss.SingularValues
public import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Singular values, determinants and inverses

`|det M| = ∏ s_i(M)` for a square complex matrix, and the singular values of an inverse are
the reciprocals in reverse order.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.TwoGauss

/-- `|det M| = ∏ s_i(M)` for a square matrix. -/
theorem norm_det_eq_prod_sv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖M.det‖ = ∏ i ∈ Finset.range n, sv M i := by
  have h := (Matrix.toEuclideanLin M).normDet_eq_prod_singularValues
  rw [finrank_euclideanSpace_fin, LinearMap.normDet_eq_norm_det,
    toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin] at h
  exact h

/-- If `M⁻¹ M = 1`, then `M⁻¹` undoes `M` as a map of the Euclidean space. -/
private theorem toEuclideanLin_inv_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : IsUnit M.det) (u : EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanLin M⁻¹ (Matrix.toEuclideanLin M u) = u := by
  simp [Matrix.toLpLin_apply, mulVec_mulVec, nonsing_inv_mul _ hM]

/-- `1 ≤ s_i(M⁻¹) s_{n-1-i}(M)` for `i < n`. -/
private theorem one_le_sv_inv_mul_sv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : IsUnit M.det) (i : ℕ) (hi : i < n) :
    1 ≤ sv M⁻¹ i * sv M (n - 1 - i) := by
  unfold sv
  set f := Matrix.toEuclideanLin M
  set g := Matrix.toEuclideanLin M⁻¹
  obtain ⟨W, hW, hWle⟩ := singularValues_exists_le g i
  obtain ⟨V, hV, hVle⟩ := singularValues_exists_le f (n - 1 - i)
  have hW' : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) ≤
      Module.finrank ℂ (W.comap f) + i := by
    have hker : W.comap f = LinearMap.ker (W.mkQ ∘ₗ f) := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    have h₁ := (W.mkQ ∘ₗ f).finrank_range_add_finrank_ker
    have h₂ := Submodule.finrank_le (LinearMap.range (W.mkQ ∘ₗ f))
    have h₃ := Submodule.finrank_quotient_add_finrank W
    rw [hker]
    omega
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (W.comap f) V
  have hsup := Submodule.finrank_le (W.comap f ⊔ V)
  rw [finrank_euclideanSpace_fin] at hW' hV hsup
  have hne : W.comap f ⊓ V ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have huW : f u ∈ W := (Submodule.mem_inf.mp hu).1
  have huV : u ∈ V := (Submodule.mem_inf.mp hu).2
  have ha := g.singularValues_nonneg i
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hu0)
  calc 1 * ‖u‖ = ‖g (f u)‖ := by rw [one_mul, toEuclideanLin_inv_apply M hM]
    _ ≤ g.singularValues i * ‖f u‖ := hWle _ huW
    _ ≤ g.singularValues i * (f.singularValues (n - 1 - i) * ‖u‖) := by
      gcongr
      exact hVle u huV
    _ = _ := by ring

/-- A finite product of reals that are all at least one equals one only if every factor is
one. -/
private theorem eq_one_of_prod_eq_one {s : Finset ℕ} {a : ℕ → ℝ} (h1 : ∀ i ∈ s, 1 ≤ a i)
    (hprod : ∏ i ∈ s, a i = 1) {j : ℕ} (hj : j ∈ s) : a j = 1 := by
  refine le_antisymm ?_ (h1 j hj)
  have hrest : 1 ≤ ∏ i ∈ s.erase j, a i :=
    Finset.one_le_prod₀ fun i hi => h1 i (Finset.mem_of_mem_erase hi)
  rw [← Finset.mul_prod_erase s a hj] at hprod
  nlinarith [h1 j hj]

/-- The singular values of an inverse are the reciprocals in reverse order. -/
theorem sv_inv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det) (i : ℕ)
    (hi : i < n) :
    sv M⁻¹ i = (sv M (n - 1 - i))⁻¹ := by
  have hprod : ∏ j ∈ Finset.range n, (sv M⁻¹ j * sv M (n - 1 - j)) = 1 := by
    rw [Finset.prod_mul_distrib, Finset.prod_range_reflect (fun j => sv M j) n,
      ← norm_det_eq_prod_sv, ← norm_det_eq_prod_sv, ← norm_mul, ← det_mul,
      nonsing_inv_mul _ hM, det_one, norm_one]
  have h := eq_one_of_prod_eq_one (a := fun j => sv M⁻¹ j * sv M (n - 1 - j))
    (fun j hj => one_le_sv_inv_mul_sv M hM j (Finset.mem_range.mp hj)) hprod
    (Finset.mem_range.mpr hi)
  exact eq_inv_of_mul_eq_one_left h

end Anderson2D.TwoGauss
