module

public import Anderson2D.Spectral.Simple
public import Anderson2D.Spectral.Frame
public import Anderson2D.Count.Radius

/-!
# Statistics of the torus eigenframe

The counts of (2.5) [bulk:counts] and the time supremum and total variation of (2.7)
[bulk:variation], computed from the eigenframe that Mathlib attaches to the torus Hamiltonian at
every sample; they agree with those of every simple frame, are bounded, and the counts are
monotone in the radius thresholds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-- The three counts of (2.5) [bulk:counts], computed from the eigenvalues and the unitary
eigenvector matrix of the torus Hamiltonian chosen by Mathlib; defined at every sample. -/
def torusCounts (M a E cLow cHigh : ℝ) (ω : Site l → ℝ) : Counts :=
  frameCounts M a E cLow cHigh (hamiltonian_isHermitian M ω).eigenvalues
    ((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ)

/-- The supremum over time of the evolved kernel of (2.7) [bulk:variation] for the eigenframe
chosen by Mathlib. -/
def torusOrbitSup (M : ℝ) (J : Set ℝ) (x y : Site l) (ω : Site l → ℝ) : ℝ :=
  sSup (frameOrbit J (hamiltonian_isHermitian M ω).eigenvalues
    ((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ) x y)

/-- The spectral total variation of (2.7) [bulk:variation] for the eigenframe chosen by
Mathlib. -/
def torusVariation (M : ℝ) (J : Set ℝ) (x y : Site l) (ω : Site l → ℝ) : ℝ :=
  frameVariation J (hamiltonian_isHermitian M ω).eigenvalues
    ((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ) x y

/-- For almost every sample the eigenframe chosen by Mathlib is a simple frame. -/
private theorem statistics_ae_simpleFrame {M : ℝ} (hM : 0 < M) :
    ∀ᵐ ω ∂noiseLaw l, simpleFrame M ω (hamiltonian_isHermitian M ω).eigenvalues
      ((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ) := by
  filter_upwards [(mvPolynomial_ae_eval_ne_zero (simple_discriminant_ne_zero hM) :
    ∀ᵐ ω ∂noiseLaw l, MvPolynomial.eval ω (simple_discriminant l M) ≠ 0)] with ω hω
  exact ⟨(simple_discriminant_eval_ne_zero_iff M ω).1 hω,
    simple_frame_of_injective (hamiltonian_isHermitian M ω)⟩

/-- The counts of the Mathlib eigenframe realize the counts of every simple frame. -/
theorem torusCounts_realizes {M : ℝ} (hM : 0 < M) (a E cLow cHigh : ℝ) :
    realizesCounts (l := l) M a E cLow cHigh (torusCounts M a E cLow cHigh) := by
  filter_upwards [statistics_ae_simpleFrame (l := l) hM] with ω hω
  exact ⟨⟨_, _, hω⟩, fun v U h => frameCounts_eq_of_simpleFrame h hω⟩

/-- The time supremum and the total variation of the Mathlib eigenframe realize those of every
simple frame, in the shape of `variationBound`. -/
theorem torusVariation_realizes {M : ℝ} (hM : 0 < M) (J : Set ℝ) (x y : Site l) :
    ∀ᵐ ω ∂noiseLaw l, (∃ v U, simpleFrame M ω v U) ∧ ∀ v U, simpleFrame M ω v U →
      BddAbove (frameOrbit J v U x y) ∧ torusOrbitSup M J x y ω = sSup (frameOrbit J v U x y) ∧
        torusVariation M J x y ω = frameVariation J v U x y := by
  filter_upwards [statistics_ae_simpleFrame (l := l) hM] with ω hω
  refine ⟨⟨_, _, hω⟩, fun v U h => ⟨(frameOrbit_bddAbove_sSup_le J v U x y).1, ?_, ?_⟩⟩
  · exact congrArg sSup (frameOrbit_eq_of_simpleFrame h hω x y)
  · exact frameVariation_eq_of_simpleFrame h hω x y

/-- A count is nondecreasing in the property counted. -/
private theorem statistics_tally_mono {p q : Site l → Prop} (h : ∀ j, p j → q j) :
    tally p ≤ tally q := by
  classical
  unfold tally
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun j _ hj => h j hj)

/-- A count of sites is at most `l ^ 2`. -/
private theorem statistics_tally_le (p : Site l → Prop) : tally p ≤ (l : ℝ) ^ 2 := by
  classical
  unfold tally
  have h := Finset.card_le_univ (Finset.univ.filter p)
  rw [Fintype.card_prod, ZMod.card, ← sq] at h
  exact_mod_cast h

/-- The counts of any frame satisfy `0 ≤ small, large ≤ total ≤ l²`. -/
theorem frameCounts_bounds (M a E cLow cHigh : ℝ) (v : Site l → ℝ)
    (U : Matrix (Site l) (Site l) ℂ) :
    0 ≤ (frameCounts M a E cLow cHigh v U).small ∧
      (frameCounts M a E cLow cHigh v U).small ≤ (frameCounts M a E cLow cHigh v U).total ∧
      0 ≤ (frameCounts M a E cLow cHigh v U).large ∧
      (frameCounts M a E cLow cHigh v U).large ≤ (frameCounts M a E cLow cHigh v U).total ∧
      (frameCounts M a E cLow cHigh v U).total ≤ (l : ℝ) ^ 2 := by
  refine ⟨Nat.cast_nonneg _, ?_, Nat.cast_nonneg _, ?_, statistics_tally_le _⟩
  · exact statistics_tally_mono fun j h => h.1
  · exact statistics_tally_mono fun j h => h.1

/-- For a frame with orthonormal columns, `0 ≤ sup_t |kernel| ≤ total variation ≤ 1`. -/
theorem frameVariation_bounds (J : Set ℝ) (v : Site l → ℝ) {U : Matrix (Site l) (Site l) ℂ}
    (hU : U.conjTranspose * U = 1) (x y : Site l) :
    0 ≤ sSup (frameOrbit J v U x y) ∧ sSup (frameOrbit J v U x y) ≤ frameVariation J v U x y ∧
      frameVariation J v U x y ≤ 1 := by
  classical
  refine ⟨Real.sSup_nonneg ?_, (frameOrbit_bddAbove_sSup_le J v U x y).2, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact norm_nonneg _
  have hrow : ∀ z, ∑ j, ‖U z j‖ ^ 2 = 1 := by
    intro z
    have h := congrArg (fun A : Matrix (Site l) (Site l) ℂ => A z z) (mul_eq_one_comm.mp hU)
    apply Complex.ofReal_injective
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_one] using h
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖U y j‖) (fun j => ‖U x j‖)
  rw [hrow, hrow, Real.sqrt_one, one_mul] at hCS
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) hCS
  split_ifs
  · rw [atomEntry, norm_mul, norm_star]
  · positivity

/-- The scale `M / height` is nonnegative for `M ≥ 0`. -/
private theorem statistics_scale_nonneg {M : ℝ} (hM : 0 ≤ M) (v : ℝ) : 0 ≤ scale M v :=
  div_nonneg hM (add_nonneg zero_le_one (le_max_right _ _))

/-- The small count is nondecreasing in the lower threshold. -/
theorem frameCounts_small_mono {M : ℝ} (hM : 0 ≤ M) (a E : ℝ) {cLow cLow' : ℝ}
    (hc : cLow ≤ cLow') (cHigh cHigh' : ℝ) (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ) :
    (frameCounts M a E cLow cHigh v U).small ≤ (frameCounts M a E cLow' cHigh' v U).small :=
  statistics_tally_mono fun j h => ⟨h.1, halfMassWithin_mono
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc (statistics_scale_nonneg hM (v j)))) h.2⟩

/-- The large count is nonincreasing in the upper threshold. -/
theorem frameCounts_large_anti {M : ℝ} (hM : 0 ≤ M) (a E cLow cLow' : ℝ) {cHigh cHigh' : ℝ}
    (hc : cHigh ≤ cHigh') (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ) :
    (frameCounts M a E cLow' cHigh' v U).large ≤ (frameCounts M a E cLow cHigh v U).large :=
  statistics_tally_mono fun j h => ⟨h.1, fun h' => h.2 (halfMassWithin_mono
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc (statistics_scale_nonneg hM (v j)))) h')⟩

end Anderson2D
