module

public import Anderson2D.MainDefs
public import Anderson2D.BallMass

/-!
# Finite-torus small-radius count in Section 48

The deterministic part of (win:smallmass) applies to each frame separately.
The bad set is common to the window, while the ball center and tested radius
may depend on the eigenvector.
-/

@[expose] public section

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l] {M a E cLow cHigh : ℝ} {ω v : Site l → ℝ}
  {U : Matrix (Site l) (Site l) ℂ}

/-- The closed max-distance ball, with no rounding of the real radius. -/
def torusBall (z : Site l) (r : ℝ) : Finset (Site l) :=
  Finset.univ.filter fun y ↦ (torusDist y z : ℝ) ≤ r

/-- Rewrite the radius test as a sum over a finite ball. -/
theorem halfMassWithin_iff (ψ : Site l → ℂ) (r : ℝ) :
    halfMassWithin ψ r ↔ ∃ z, 1 / 2 ≤ ∑ x ∈ torusBall z r, ‖ψ x‖ ^ 2 := by
  simp only [halfMassWithin, torusBall, Finset.sum_filter]

/-- Completeness of a square orthonormal frame gives unit mass in each row. -/
theorem simpleFrame.row_mass (hf : simpleFrame M ω v U) (x : Site l) :
    ∑ j, ‖U x j‖ ^ 2 = 1 := by
  have h := congrArg (fun A : Matrix (Site l) (Site l) ℂ ↦ A x x)
    (mul_eq_one_comm.mp hf.2.1)
  apply Complex.ofReal_injective
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.star_def, Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_one] using h

/-- The good mass bound is required only on balls witnessing the half-mass test. -/
theorem frameCounts_small_le (hf : simpleFrame M ω v U) (bad : Finset (Site l))
    (hgood : ∀ j, v j ∈ energyWindow M a E → ∀ z : Site l,
      let ball := torusBall z (Real.exp (cLow * scale M (v j)))
      1 / 2 ≤ ∑ x ∈ ball, ‖U x j‖ ^ 2 → ∑ x ∈ ball \ bad, ‖U x j‖ ^ 2 ≤ 1 / 6) :
    (frameCounts M a E cLow cHigh v U).small ≤ 3 * (bad.card : ℝ) := by
  dsimp only [frameCounts, tally]
  norm_cast
  refine smallRadius_count_le (m := fun j x ↦ ‖U x j‖ ^ 2) (Finset.subset_univ _)
    (fun _ _ _ ↦ sq_nonneg _) (fun x _ ↦ (hf.row_mass x).le) ?_
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨hwin, htest⟩ := hj
  obtain ⟨z, hhalf⟩ := (halfMassWithin_iff _ _).mp htest
  exact ⟨_, hhalf, hgood j hwin z hhalf⟩

/-- Section 48 supplies an atom bound on good sites and a volume bound on balls. -/
theorem frameCounts_small_le_of_atom_bound (hf : simpleFrame M ω v U) (bad : Finset (Site l))
    {b : ℝ} (hb : 0 ≤ b)
    (hatom : ∀ j, v j ∈ energyWindow M a E → ∀ x ∉ bad, ‖U x j‖ ^ 2 ≤ b)
    (hvol : ∀ j, v j ∈ energyWindow M a E → ∀ z : Site l,
      (torusBall z (Real.exp (cLow * scale M (v j)))).card * b ≤ 1 / 6) :
    (frameCounts M a E cLow cHigh v U).small ≤ 3 * (bad.card : ℝ) := by
  refine frameCounts_small_le hf bad fun j hj z _ ↦ ?_
  exact (good_mass_le_of_atom_bound hb fun x _ hx ↦ hatom j hj x hx).trans (hvol j hj z)

end Anderson2D
end
