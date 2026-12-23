module

public import Anderson2D.Count.Finite
public import Anderson2D.Count.Interlace
public import Anderson2D.Prob.McDiarmid
public import Anderson2D.Spectral.Measurable

/-!
# Random fractions on the torus

The total count in a window has a lower tail bounded by McDiarmid's inequality, because one
Gaussian coordinate changes it by at most two (rank-one interlacing). With a lower bound
`E n ≥ l² ρ` this gives `E[s/(n ∨ 1)] ≤ 2 E s / E n + exp(−l² ρ² / 8)` for every sub-count
`s ≤ n`, and on tori with `l ≥ e^{BK}` the last term is at most `exp(−e^{BK})`: the random
fractions of (2.5) [bulk:counts].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

noncomputable section

namespace Anderson2D

/-- A real function on a Polish space that agrees with a Borel function along a Borel relation
with a section over every point is Borel (projection of analytic sets). -/
private theorem fraction_measurable_of_graph {Ω Y : Type*} [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y]
    {R : Set (Ω × Y)} {F : Y → ℝ} {f : Ω → ℝ} (hR : MeasurableSet R) (hF : Measurable F)
    (hex : ∀ ω, ∃ y, (ω, y) ∈ R) (hf : ∀ ω y, (ω, y) ∈ R → f ω = F y) : Measurable f := by
  have hA : ∀ B : Set ℝ, MeasurableSet B → AnalyticSet (f ⁻¹' B) := by
    intro B hB
    have himg : Prod.fst '' (R ∩ (Set.univ ×ˢ (F ⁻¹' B))) = f ⁻¹' B := by
      ext ω
      constructor
      · rintro ⟨⟨ω', y⟩, ⟨hy, -, hyB⟩, rfl⟩
        rw [Set.mem_preimage, hf ω' y hy]
        exact hyB
      · intro hωB
        obtain ⟨y, hy⟩ := hex ω
        refine ⟨(ω, y), ⟨hy, Set.mem_univ _, ?_⟩, rfl⟩
        rw [Set.mem_preimage, ← hf ω y hy]
        exact hωB
    rw [← himg]
    exact (hR.inter (MeasurableSet.univ.prod (hF hB))).analyticSet_image measurable_fst
  intro B hB
  obtain ⟨W, hsub, hW, hWm⟩ := (hA B hB).measurablySeparable (hA Bᶜ hB.compl)
    (Set.disjoint_left.mpr fun _ h h' => h' h)
  have heq : f ⁻¹' B = W := Set.Subset.antisymm hsub fun ω h => by
    by_contra hn
    exact Set.disjoint_left.mp hW (show ω ∈ f ⁻¹' Bᶜ from hn) h
  rw [heq]
  exact hWm

section Frames

variable {l : ℕ} [NeZero l]

/-- For every frame of the torus Hamiltonian (orthonormal columns and the eigenvalue equation;
the spectrum need not be simple), the total count of the frame is the number of eigenvalues in
the window counted with multiplicity, as computed from the eigenframe chosen by Mathlib. -/
theorem fraction_total_eq_of_frame {M a E cLow cHigh : ℝ} {ω v : Site l → ℝ}
    {U : Matrix (Site l) (Site l) ℂ} (hU : U.conjTranspose * U = 1)
    (hHU : hamiltonian M ω * U = U * diagonal (fun j => (v j : ℂ))) :
    (frameCounts M a E cLow cHigh v U).total = (torusCounts M a E cLow cHigh ω).total := by
  classical
  set hH := hamiltonian_isHermitian M ω
  have hD : (diagonal fun j => (v j : ℂ)).IsHermitian :=
    isHermitian_diagonal_iff.mpr fun i => Complex.conj_ofReal _
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
  have hHeq : hamiltonian M ω = U * (diagonal (fun j => (v j : ℂ)) * U.conjTranspose) := by
    rw [← Matrix.mul_assoc, ← hHU, Matrix.mul_assoc, hU', Matrix.mul_one]
  have hchar : (hamiltonian M ω).charpoly = (diagonal fun j => (v j : ℂ)).charpoly := by
    rw [hHeq, charpoly_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one]
  have hroots := hH.roots_charpoly_eq_eigenvalues
  rw [hchar, hD.roots_charpoly_eq_eigenvalues] at hroots
  have hmap : Multiset.map hH.eigenvalues Finset.univ.val =
      Multiset.map v Finset.univ.val := by
    rw [← interlace_eigenvalues_diagonal hD v rfl]
    apply Multiset.map_injective (RCLike.ofReal_injective (K := ℂ))
    rw [Multiset.map_map, Multiset.map_map]
    exact hroots.symm
  simp only [frameCounts, torusCounts, tally]
  exact_mod_cast interlace_card_filter_congr hmap.symm (· ∈ energyWindow M a E)

/-- Changing the sample at the site `x` only adds the rank-one diagonal matrix
`(ω' x - ω x) / √M · E_xx` to the torus Hamiltonian. -/
theorem fraction_hamiltonian_update (M : ℝ) {ω ω' : Site l → ℝ} (x : Site l)
    (h : ∀ y, y ≠ x → ω y = ω' y) :
    hamiltonian M ω' = hamiltonian M ω +
      diagonal (Pi.single x ((ω' x / Real.sqrt M - ω x / Real.sqrt M : ℝ) : ℂ)) := by
  simp only [hamiltonian, add_assoc, diagonal_add]
  congr 2
  funext y
  by_cases hy : y = x
  · subst hy
    simp only [Pi.single_eq_same]
    push_cast
    ring
  · rw [Pi.single_eq_of_ne hy, add_zero, h y hy]

/-- Bounded differences of the total count: changing the sample at one site changes the number
of eigenvalues in the window by at most two. -/
theorem fraction_total_sub_le (M a E cLow cHigh : ℝ) (x : Site l) {ω ω' : Site l → ℝ}
    (h : ∀ y, y ≠ x → ω y = ω' y) :
    |(torusCounts M a E cLow cHigh ω).total - (torusCounts M a E cLow cHigh ω').total| ≤ 2 := by
  classical
  have key : ∀ (A B : Matrix (Site l) (Site l) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
      (s : ℝ), B = A + diagonal (Pi.single x (s : ℂ)) →
      |((Finset.univ.filter fun j => hA.eigenvalues j ∈ energyWindow M a E).card : ℤ) -
        ((Finset.univ.filter fun j => hB.eigenvalues j ∈ energyWindow M a E).card : ℤ)| ≤ 2 := by
    intro A B hA hB s hBA
    subst hBA
    convert interlace_card_Icc hA x s hB (E - a / scale M E) (E + a / scale M E) <;> rfl
  have hz := key _ _ (hamiltonian_isHermitian M ω) (hamiltonian_isHermitian M ω') _
    (fraction_hamiltonian_update M x h)
  simp only [torusCounts, frameCounts, tally]
  exact_mod_cast hz

/-- The total count of the eigenframe chosen by Mathlib is a Borel function of the sample: it
agrees with the Borel total count of every frame of the Hamiltonian, and frames form a Borel
relation with a section over every sample. -/
theorem fraction_measurable_total (M a E cLow cHigh : ℝ) :
    Measurable fun ω : Site l → ℝ => (torusCounts M a E cLow cHigh ω).total := by
  classical
  -- A frame is coded by its eigenvalues and the array of its entries, a standard Borel space.
  let κ : (Site l → ℝ) × (Site l × Site l → ℂ) → (Site l → ℝ) × Matrix (Site l) (Site l) ℂ :=
    fun y => (y.1, Matrix.of fun i j => y.2 (i, j))
  have hκ : Measurable κ :=
    measurable_fst.prodMk (Measurable.of_eval_matrix _ fun i j =>
      (measurable_pi_apply (i, j)).comp measurable_snd)
  have hv : ∀ j : Site l, Measurable
      fun p : (Site l → ℝ) × ((Site l → ℝ) × (Site l × Site l → ℂ)) => p.2.1 j :=
    fun j => (measurable_pi_apply j).comp measurable_snd.fst
  have hU : ∀ i j : Site l, Measurable
      fun p : (Site l → ℝ) × ((Site l → ℝ) × (Site l × Site l → ℂ)) => p.2.2 (i, j) :=
    fun i j => (measurable_pi_apply (i, j)).comp measurable_snd.snd
  have hH : ∀ i j : Site l, Measurable
      fun p : (Site l → ℝ) × ((Site l → ℝ) × (Site l × Site l → ℂ)) =>
        hamiltonian M p.1 i j := by
    intro i j
    simp only [hamiltonian, Matrix.add_apply, Matrix.diagonal_apply]
    refine measurable_const.add ?_
    split_ifs
    · exact Complex.measurable_ofReal.comp
        (((measurable_pi_apply i).comp measurable_fst).div_const _)
    · exact measurable_const
  set R : Set ((Site l → ℝ) × ((Site l → ℝ) × (Site l × Site l → ℂ))) :=
    {p | (κ p.2).2.conjTranspose * (κ p.2).2 = 1 ∧
      hamiltonian M p.1 * (κ p.2).2 = (κ p.2).2 * diagonal (fun j => ((κ p.2).1 j : ℂ))}
    with hRdef
  have hR : MeasurableSet R := by
    have h : R = ⋂ i, ⋂ j,
        ({p | ((κ p.2).2.conjTranspose * (κ p.2).2) i j = (1 : Matrix (Site l) (Site l) ℂ) i j} ∩
          {p | (hamiltonian M p.1 * (κ p.2).2) i j =
            ((κ p.2).2 * diagonal (fun j => ((κ p.2).1 j : ℂ))) i j}) := by
      ext p
      simp only [hRdef, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, ← Matrix.ext_iff]
      exact ⟨fun h i j => ⟨h.1 i j, h.2 i j⟩, fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩⟩
    rw [h]
    refine .iInter fun i => .iInter fun j => .inter ?_ ?_
    · refine measurableSet_eq_fun ?_ measurable_const
      simp only [κ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      exact Finset.measurable_sum _ fun k _ =>
        (continuous_star.measurable.comp (hU k i)).mul (hU k j)
    · refine measurableSet_eq_fun ?_ ?_
      · simp only [κ, Matrix.mul_apply, Matrix.of_apply]
        exact Finset.measurable_sum _ fun k _ => (hH i k).mul (hU k j)
      · simp only [κ, Matrix.mul_diagonal, Matrix.of_apply]
        exact (hU i j).mul (Complex.measurable_ofReal.comp (hv j))
  refine fraction_measurable_of_graph (R := R)
    (F := fun y => (frameCounts M a E cLow cHigh (κ y).1 (κ y).2).total) hR
    ((measurable_frameCounts (l := l) M a E cLow cHigh).1.comp hκ) (fun ω => ?_)
    (fun ω y hy => (fraction_total_eq_of_frame hy.1 hy.2).symm)
  exact ⟨((hamiltonian_isHermitian M ω).eigenvalues, fun p =>
      ((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ) p.1 p.2),
    simple_frame_of_injective (hamiltonian_isHermitian M ω)⟩

end Frames

/-- Lower tail of the total count (McDiarmid, oscillation `2` per site): if the mean is at
least `l² ρ` with `ρ ≥ 0`, then `P(n < E n / 2) ≤ exp(-l² ρ² / 8)`. -/
theorem fraction_total_lowerTail_le {l : ℕ} [NeZero l] {M a E cLow cHigh ρ : ℝ}
    {N : (Site l → ℝ) → Counts} (hN : realizesCounts M a E cLow cHigh N)
    (hint : Integrable (fun ω => (N ω).total) (noiseLaw l)) (hρ : 0 ≤ ρ)
    (hmean : (l : ℝ) ^ 2 * ρ ≤ ∫ ω, (N ω).total ∂noiseLaw l) :
    (noiseLaw l).real {ω | (N ω).total < (∫ ω, (N ω).total ∂noiseLaw l) / 2} ≤
      Real.exp (-((l : ℝ) ^ 2 * ρ ^ 2 / 8)) := by
  have hP : IsProbabilityMeasure (noiseLaw l) := noiseLaw_isProbabilityMeasure
  set f : (Site l → ℝ) → ℝ := fun ω => (torusCounts M a E cLow cHigh ω).total with hfdef
  have hae : ∀ᵐ ω ∂noiseLaw l, (N ω).total = f ω := by
    filter_upwards [hN] with ω hω
    obtain ⟨⟨v, U, hvU⟩, hagree⟩ := hω
    rw [hagree v U hvU]
    exact fraction_total_eq_of_frame hvU.2.1 hvU.2.2
  set m := ∫ ω, (N ω).total ∂noiseLaw l with hmdef
  have hm : m = ∫ ω, f ω ∂noiseLaw l := integral_congr_ae hae
  have hl : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  have hm0 : 0 ≤ m := (mul_nonneg hl.le hρ).trans hmean
  have hmc := mcdiarmid_lower (ι := Site l) (ν := gaussianReal 0 1) (f := f)
    (fraction_measurable_total M a E cLow cHigh) (c := fun _ => 2)
    (fun x ω ω' h => fraction_total_sub_le M a E cLow cHigh x h) (t := m / 2) (by positivity)
  change (noiseLaw l).real {ω | f ω ≤ (∫ ω', f ω' ∂noiseLaw l) - m / 2} ≤ _ at hmc
  rw [← hm] at hmc
  have hsum : ∑ i : Site l, (fun _ : Site l => (2 : ℝ)) i ^ 2 = 4 * (l : ℝ) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, card_site, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum] at hmc
  have hset : (noiseLaw l).real {ω | (N ω).total < m / 2} =
      (noiseLaw l).real {ω | f ω < m / 2} := by
    apply measureReal_congr
    filter_upwards [hae] with ω hω
    simp only [hω]
  rw [hset]
  have hexp : -2 * (m / 2) ^ 2 / (4 * (l : ℝ) ^ 2) ≤ -((l : ℝ) ^ 2 * ρ ^ 2 / 8) := by
    have h2 : ((l : ℝ) ^ 2 * ρ) ^ 2 ≤ m ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hl.le hρ) hmean 2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc (noiseLaw l).real {ω | f ω < m / 2}
      ≤ (noiseLaw l).real {ω | f ω ≤ m - m / 2} :=
        measureReal_mono (fun ω (h : f ω < m / 2) => show f ω ≤ m - m / 2 by linarith)
    _ ≤ Real.exp (-2 * (m / 2) ^ 2 / (4 * (l : ℝ) ^ 2)) := hmc
    _ ≤ Real.exp (-((l : ℝ) ^ 2 * ρ ^ 2 / 8)) := Real.exp_le_exp.2 hexp

/-- Random fraction of a sub-count `s` (small or large): `E[s/(n ∨ 1)] ≤ 2 E s / E n +
exp(-l² ρ² / 8)` under the density lower bound `E n ≥ l² ρ`, `ρ > 0`. -/
theorem fraction_le_of_density {l : ℕ} [NeZero l] {M a E cLow cHigh ρ : ℝ}
    {N : (Site l → ℝ) → Counts} (hN : realizesCounts M a E cLow cHigh N)
    (hint : Integrable (fun ω => (N ω).total) (noiseLaw l)) (hρ : 0 < ρ)
    (hmean : (l : ℝ) ^ 2 * ρ ≤ ∫ ω, (N ω).total ∂noiseLaw l)
    {s : (Site l → ℝ) → ℝ} (hs : Integrable s (noiseLaw l))
    (hsn : ∀ᵐ ω ∂noiseLaw l, 0 ≤ s ω ∧ s ω ≤ (N ω).total) :
    (∫ ω, s ω / max (N ω).total 1 ∂noiseLaw l) ≤
      2 * (∫ ω, s ω ∂noiseLaw l) / (∫ ω, (N ω).total ∂noiseLaw l) +
        Real.exp (-((l : ℝ) ^ 2 * ρ ^ 2 / 8)) := by
  have hP : IsProbabilityMeasure (noiseLaw l) := noiseLaw_isProbabilityMeasure
  have hl : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  have hpos : 0 < ∫ ω, (N ω).total ∂noiseLaw l := (mul_pos hl hρ).trans_le hmean
  refine (fraction_le_split (n := fun ω => (N ω).total) hint hs hsn hpos).trans ?_
  exact add_le_add le_rfl (fraction_total_lowerTail_le hN hint hρ.le hmean)

/-- Row F2: under `ρ ≥ c_a h² / M`, `h ≥ 1`, `l ≥ e^{BK}` and `e^{BK} ≥ 8 M² / c_a²`,
the tail term is at most `exp(-e^{BK})`. -/
theorem fraction_exp_le {l : ℕ} {M B K ca h ρ : ℝ} (hM : 0 < M) (hca : 0 < ca) (hh : 1 ≤ h)
    (hρ : ca * h ^ 2 / M ≤ ρ) (hl : Real.exp (B * K) ≤ l)
    (hBK : 8 * M ^ 2 / ca ^ 2 ≤ Real.exp (B * K)) :
    Real.exp (-((l : ℝ) ^ 2 * ρ ^ 2 / 8)) ≤ Real.exp (-Real.exp (B * K)) := by
  rw [Real.exp_le_exp, neg_le_neg_iff]
  set X := Real.exp (B * K) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hq0 : 0 < ca / M := div_pos hca hM
  have hq : ca / M ≤ ρ := le_trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right hca.le (one_le_pow₀ hh)) hM.le) hρ
  have h8 : 8 ≤ X * (ca / M) ^ 2 := by
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < ca ^ 2)).mp hBK
    rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  have hl2 : X ^ 2 ≤ (l : ℝ) ^ 2 := pow_le_pow_left₀ hX0.le hl 2
  have hρ2 : (ca / M) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hq0.le hq 2
  have hprod : X ^ 2 * (ca / M) ^ 2 ≤ (l : ℝ) ^ 2 * ρ ^ 2 :=
    mul_le_mul hl2 hρ2 (by positivity) (by positivity)
  nlinarith

end Anderson2D
