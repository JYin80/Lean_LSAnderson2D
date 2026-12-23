module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Finite mass bounds for the two radius tests

These are the deterministic steps of Section 48. For eigenvectors use
`m i x = ‖ψ i x‖ ^ 2`. Each state may choose a different closed ball.
The proofs use only its set of sites, so they hold for arbitrary finite sets.
-/

@[expose] public section

namespace Anderson2D

variable {X ι : Type*} [DecidableEq X]

/-- A uniform bound on good atoms and the volume of the ball control its good mass. -/
theorem good_mass_le_of_atom_bound {m : X → ℝ} {ball bad : Finset X} {a : ℝ}
    (ha : 0 ≤ a) (hatom : ∀ x ∈ ball, x ∉ bad → m x ≤ a) :
    ∑ x ∈ ball \ bad, m x ≤ ball.card * a := by
  calc
    _ ≤ ∑ _x ∈ ball \ bad, a := Finset.sum_le_sum fun x hx ↦
      hatom x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
    _ ≤ ∑ _x ∈ ball, a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ ha
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The inclusive half-mass threshold suffices even at equality. -/
theorem bad_mass_of_half_mass {m : X → ℝ} {ball bad : Finset X}
    (hm : ∀ x, 0 ≤ m x) (hhalf : 1 / 2 ≤ ∑ x ∈ ball, m x)
    (hgood : ∑ x ∈ ball \ bad, m x ≤ 1 / 6) :
    1 / 3 ≤ ∑ x ∈ bad, m x := by
  have hsub : ∑ x ∈ ball ∩ bad, m x ≤ ∑ x ∈ bad, m x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun x _ _ ↦ hm x
  linarith only [hhalf, hgood, hsub, Finset.sum_inter_add_sum_sdiff ball bad m]

omit [DecidableEq X] in
/-- Charge a nonnegative weight to the mass on a fixed set, then enlarge the state sum. -/
theorem weight_le_pair_mass {m : ι → X → ℝ} {w : ι → ℝ} {c : ℝ}
    {selected window : Finset ι} {sites : Finset X}
    (hsub : selected ⊆ window) (hm : ∀ i ∈ window, ∀ x, 0 ≤ m i x)
    (hw : ∀ i ∈ window, 0 ≤ w i) (hc : 0 ≤ c)
    (hcharge : ∀ i ∈ selected, 1 ≤ c * ∑ x ∈ sites, m i x) :
    ∑ i ∈ selected, w i ≤ c * ∑ x ∈ sites, ∑ i ∈ window, w i * m i x := by
  calc
    _ ≤ ∑ i ∈ selected, c * ∑ x ∈ sites, w i * m i x := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [← Finset.mul_sum, mul_left_comm]
      exact le_mul_of_one_le_right (hw i (hsub hi)) (hcharge i hi)
    _ = c * ∑ x ∈ sites, ∑ i ∈ selected, w i * m i x := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) hc
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦
        mul_nonneg (hw i hi) (hm i hi x)

/-- Taking `w i = m i o` gives the pair-mass estimate at the origin in (win:smallmass). -/
theorem smallRadius_mass_le {m : ι → X → ℝ} {w : ι → ℝ}
    {small window : Finset ι} {bad : Finset X}
    (hsub : small ⊆ window) (hm : ∀ i ∈ window, ∀ x, 0 ≤ m i x)
    (hw : ∀ i ∈ window, 0 ≤ w i)
    (hsmall : ∀ i ∈ small, ∃ ball : Finset X,
      1 / 2 ≤ ∑ x ∈ ball, m i x ∧ ∑ x ∈ ball \ bad, m i x ≤ 1 / 6) :
    ∑ i ∈ small, w i ≤ 3 * ∑ x ∈ bad, ∑ i ∈ window, w i * m i x := by
  refine weight_le_pair_mass hsub hm hw (by norm_num) fun i hi ↦ ?_
  obtain ⟨ball, hhalf, hgood⟩ := hsmall i hi
  linarith only [bad_mass_of_half_mass (hm i (hsub hi)) hhalf hgood]

/-- Bessel's row bound on the bad sites gives a deterministic count on a finite torus. -/
theorem smallRadius_count_le {m : ι → X → ℝ} {small window : Finset ι} {bad : Finset X}
    (hsub : small ⊆ window) (hm : ∀ i ∈ window, ∀ x, 0 ≤ m i x)
    (hrow : ∀ x ∈ bad, ∑ i ∈ window, m i x ≤ 1)
    (hsmall : ∀ i ∈ small, ∃ ball : Finset X,
      1 / 2 ≤ ∑ x ∈ ball, m i x ∧ ∑ x ∈ ball \ bad, m i x ≤ 1 / 6) :
    small.card ≤ 3 * bad.card := by
  have h := smallRadius_mass_le (w := fun _ ↦ 1) hsub hm (fun _ _ ↦ zero_le_one) hsmall
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hsum : ∑ x ∈ bad, ∑ i ∈ window, m i x ≤ (bad.card : ℝ) := by
    simpa using Finset.sum_le_sum hrow
  have hcount : (small.card : ℝ) ≤ 3 * bad.card := by linarith only [h, hsum]
  exact_mod_cast hcount

/-- Failure of the closed half-mass test at the origin forces mass into the strict
exterior. Here `sites` is the full finite space and `ball` is the closed ball at `o`. -/
theorem largeRadius_mass_le {m : ι → X → ℝ} {large window : Finset ι}
    {sites ball : Finset X} (o : X) (hball : ball ⊆ sites) (hsub : large ⊆ window)
    (hm : ∀ i ∈ window, ∀ x, 0 ≤ m i x)
    (hnorm : ∀ i ∈ large, ∑ x ∈ sites, m i x = 1)
    (hlarge : ∀ i ∈ large, ∑ x ∈ ball, m i x < 1 / 2) :
    ∑ i ∈ large, m i o ≤ 2 * ∑ x ∈ sites \ ball, ∑ i ∈ window, m i o * m i x := by
  refine weight_le_pair_mass hsub hm (fun i hi ↦ hm i hi o) (by norm_num) fun i hi ↦ ?_
  have htotal := hnorm i hi
  rw [← Finset.sum_sdiff hball] at htotal
  linarith only [htotal, hlarge i hi]

end Anderson2D
