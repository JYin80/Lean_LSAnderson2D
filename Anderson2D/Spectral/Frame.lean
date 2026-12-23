module

public import Anderson2D.MainDefs
public import Anderson2D.FrameBound

/-!
# Uniqueness of simple frames

A simple frame of the torus Hamiltonian is an orthonormal eigenbasis with distinct eigenvalues.
Two such frames differ by a permutation of the columns and a unit phase on each column, so the
counts, the spectral total variation and the range of the evolved kernel built from a frame do
not depend on the frame. For one frame, every value of the evolved kernel on a spectral set is
at most the total variation on that set: the first inequality of (2.7) [bulk:variation].
-/

@[expose] public section

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l] {M : ℝ} {ω : Site l → ℝ}

/-- Two simple frames differ by a permutation of the columns and a phase on each column. -/
theorem simpleFrame_unique {v v' : Site l → ℝ} {U U' : Matrix (Site l) (Site l) ℂ}
    (h : simpleFrame M ω v U) (h' : simpleFrame M ω v' U') :
    ∃ σ : Equiv.Perm (Site l), ∀ j, v' j = v (σ j) ∧
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, U' x j = c * U x (σ j) := by
  obtain ⟨hv, hU, hH⟩ := h
  obtain ⟨hv', hU', hH'⟩ := h'
  set W := U.conjTranspose * U' with hW
  have hUU : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
  have hUW : U * W = U' := by rw [hW, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  -- `diag v * W = W * diag v'`
  have hcomm : Matrix.diagonal (fun j => (v j : ℂ)) * W =
      W * Matrix.diagonal (fun j => (v' j : ℂ)) := by
    have h1 : U.conjTranspose * hamiltonian M ω * U = Matrix.diagonal (fun j => (v j : ℂ)) := by
      rw [Matrix.mul_assoc, hH, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    calc Matrix.diagonal (fun j => (v j : ℂ)) * W
        = U.conjTranspose * hamiltonian M ω * (U * U.conjTranspose) * U' := by
          rw [← h1, hW]; simp only [Matrix.mul_assoc]
      _ = U.conjTranspose * (hamiltonian M ω * U') := by
          rw [hUU, Matrix.mul_one, Matrix.mul_assoc]
      _ = W * Matrix.diagonal (fun j => (v' j : ℂ)) := by
          rw [hH', ← Matrix.mul_assoc]
  have hentry : ∀ k j, (v k : ℂ) * W k j = W k j * (v' j : ℂ) := by
    intro k j
    have := congrArg (fun A : Matrix (Site l) (Site l) ℂ => A k j) hcomm
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal] using this
  have hzero : ∀ k j, W k j ≠ 0 → v k = v' j := by
    intro k j hk
    have := hentry k j
    rw [mul_comm (W k j)] at this
    exact_mod_cast mul_right_cancel₀ hk this
  -- `Wᴴ W = 1`: unit columns of `W`
  have hWW : W.conjTranspose * W = 1 := by
    rw [← hUW] at hU'
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose,
      hU, Matrix.one_mul] at hU'
    exact hU'
  have hcol : ∀ j, ∑ k, ‖W k j‖ ^ 2 = 1 := by
    intro j
    have h := congrArg (fun A : Matrix (Site l) (Site l) ℂ => A j j) hWW
    apply Complex.ofReal_injective
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_one] using h
  have hex : ∀ j, ∃ k, W k j ≠ 0 := by
    intro j
    by_contra hcon
    push Not at hcon
    have := hcol j
    simp [hcon] at this
  choose s hs using hex
  have huniq : ∀ j k, W k j ≠ 0 → k = s j := by
    intro j k hk
    exact hv ((hzero k j hk).trans (hzero (s j) j (hs j)).symm)
  have hsinj : Function.Injective s := by
    intro j j' hjj
    apply hv'
    rw [← hzero (s j) j (hs j), ← hzero (s j') j' (hs j'), hjj]
  let σ : Equiv.Perm (Site l) := Equiv.ofBijective s (Finite.injective_iff_bijective.mp hsinj)
  refine ⟨σ, fun j => ⟨(hzero (s j) j (hs j)).symm, W (s j) j, ?_, fun x => ?_⟩⟩
  · have h1 := hcol j
    rw [Finset.sum_eq_single (s j) (fun k _ hk => by
      rw [show W k j = 0 from by_contra fun hne => hk (huniq j k hne)]; simp)
      (fun hn => absurd (Finset.mem_univ _) hn)] at h1
    have h2 : ‖W (s j) j‖ ^ 2 = 1 ^ 2 := by rw [h1]; norm_num
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h2
  · have h1 := congrArg (fun A : Matrix (Site l) (Site l) ℂ => A x j) hUW
    simp only [Matrix.mul_apply] at h1
    rw [← h1, Finset.sum_eq_single (s j) (fun k _ hk => by
      rw [show W k j = 0 from by_contra fun hne => hk (huniq j k hne)]; simp)
      (fun hn => absurd (Finset.mem_univ _) hn)]
    simp only [σ, Equiv.ofBijective_apply]
    ring

omit [NeZero l] in
/-- The phase relation preserves each spectral coefficient. -/
private theorem atomEntry_eq_of_phase {U U' : Matrix (Site l) (Site l) ℂ} {j k : Site l} {c : ℂ}
    (hc : ‖c‖ = 1) (hU : ∀ x, U' x j = c * U x k) (x y : Site l) :
    atomEntry U' x y j = atomEntry U x y k := by
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hc]; simp
  simp only [atomEntry, hU, star_mul']
  linear_combination (U y k * star (U x k)) * hcc

/-- A permutation of the columns preserves the count of columns with a property. -/
private theorem tally_comp_perm (σ : Equiv.Perm (Site l)) (p : Site l → Prop) :
    tally (fun j => p (σ j)) = tally p := by
  classical
  simp only [tally]
  congr 1
  exact_mod_cast Finset.card_equiv σ (by simp)

/-- The counts do not depend on the simple frame. -/
theorem frameCounts_eq_of_simpleFrame {a E cLow cHigh : ℝ} {v v' : Site l → ℝ}
    {U U' : Matrix (Site l) (Site l) ℂ} (h : simpleFrame M ω v U) (h' : simpleFrame M ω v' U') :
    frameCounts M a E cLow cHigh v' U' = frameCounts M a E cLow cHigh v U := by
  obtain ⟨σ, hσ⟩ := simpleFrame_unique h h'
  have hmass : ∀ j r, halfMassWithin (fun x => U' x j) r ↔
      halfMassWithin (fun x => U x (σ j)) r := by
    intro j r
    obtain ⟨-, c, hc, hU⟩ := hσ j
    simp only [halfMassWithin, hU, norm_mul, hc, one_mul]
  have hv : ∀ j, v' j = v (σ j) := fun j => (hσ j).1
  simp only [frameCounts, hv, hmass]
  rw [tally_comp_perm σ (fun k => v k ∈ energyWindow M a E),
    tally_comp_perm σ (fun k => v k ∈ energyWindow M a E ∧
      halfMassWithin (fun x => U x k) (Real.exp (cLow * scale M (v k)))),
    tally_comp_perm σ (fun k => v k ∈ energyWindow M a E ∧
      ¬halfMassWithin (fun x => U x k) (Real.exp (cHigh * scale M (v k))))]

/-- The total variation does not depend on the simple frame. -/
theorem frameVariation_eq_of_simpleFrame {J : Set ℝ} {v v' : Site l → ℝ}
    {U U' : Matrix (Site l) (Site l) ℂ} (h : simpleFrame M ω v U) (h' : simpleFrame M ω v' U')
    (x y : Site l) : frameVariation J v' U' x y = frameVariation J v U x y := by
  classical
  obtain ⟨σ, hσ⟩ := simpleFrame_unique h h'
  have hterm : ∀ j, (if v' j ∈ J then ‖atomEntry U' x y j‖ else 0) =
      if v (σ j) ∈ J then ‖atomEntry U x y (σ j)‖ else 0 := by
    intro j
    obtain ⟨hv, c, hc, hU⟩ := hσ j
    rw [hv, atomEntry_eq_of_phase hc hU]
  simp only [frameVariation]
  convert Equiv.sum_comp σ (fun k => if v k ∈ J then ‖atomEntry U x y k‖ else 0) using 2
  convert hterm _

/-- The range of the evolved kernel does not depend on the simple frame. -/
theorem frameOrbit_eq_of_simpleFrame {J : Set ℝ} {v v' : Site l → ℝ}
    {U U' : Matrix (Site l) (Site l) ℂ} (h : simpleFrame M ω v U) (h' : simpleFrame M ω v' U')
    (x y : Site l) : frameOrbit J v' U' x y = frameOrbit J v U x y := by
  classical
  obtain ⟨σ, hσ⟩ := simpleFrame_unique h h'
  simp only [frameOrbit]
  congr 1
  funext t
  congr 1
  convert Equiv.sum_comp σ (fun k => if v k ∈ J then
      Complex.exp (-Complex.I * (t : ℂ) * (v k : ℂ)) * atomEntry U x y k else 0) using 2
  rename_i j _
  obtain ⟨hv, c, hc, hU⟩ := hσ j
  rw [hv, atomEntry_eq_of_phase hc hU]

/-- The evolved kernel is bounded by the total variation, and so is its supremum over time. -/
theorem frameOrbit_bddAbove_sSup_le (J : Set ℝ) (v : Site l → ℝ)
    (U : Matrix (Site l) (Site l) ℂ) (x y : Site l) :
    BddAbove (frameOrbit J v U x y) ∧
      sSup (frameOrbit J v U x y) ≤ frameVariation J v U x y := by
  classical
  have hle : ∀ z ∈ frameOrbit J v U x y, z ≤ frameVariation J v U x y := by
    rintro _ ⟨t, rfl⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs
    · rw [norm_mul, show -Complex.I * (t : ℂ) * (v j : ℂ) = ((-(t * v j) : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    · simp
  exact ⟨⟨_, hle⟩, csSup_le (Set.range_nonempty _) hle⟩

end Anderson2D
