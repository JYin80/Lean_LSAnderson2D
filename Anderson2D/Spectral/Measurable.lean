module

public import Anderson2D.Spectral.Statistics
public import Anderson2D.Spectral.Borel

/-!
# Measurable statistics of the torus

The counts, count fractions, time supremum and total variation of the torus eigenframe are
almost everywhere strongly measurable and integrable, and the finite count clause of (2.5)
[bulk:counts] is monotone in the radius thresholds and in the constants.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-- A statistic of the sample that agrees with a Borel function of every simple frame, wherever
the discriminant of the torus Hamiltonian is nonzero, is a.e. strongly measurable. -/
private theorem measurable_statistic {M : ℝ} (hM : 0 < M)
    {F : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ → ℝ} (hF : Measurable F)
    {f : (Site l → ℝ) → ℝ}
    (hf : ∀ ω, MvPolynomial.eval ω (simple_discriminant l M) ≠ 0 →
      ∀ v U, simpleFrame M ω v U → f ω = F (v, U)) :
    AEStronglyMeasurable f (noiseLaw l) := by
  -- A frame is coded by its eigenvalues and the array of its entries, a standard Borel space.
  let κ : (Site l → ℝ) × (Site l × Site l → ℂ) → (Site l → ℝ) × Matrix (Site l) (Site l) ℂ :=
    fun y => (y.1, Matrix.of fun i j => y.2 (i, j))
  have hκ : Measurable κ :=
    measurable_fst.prodMk (Measurable.of_eval_matrix _ fun i j =>
      (measurable_pi_apply (i, j)).comp measurable_snd)
  refine aestronglyMeasurable_of_measurableSet_graph
    (R := {p : (Site l → ℝ) × ((Site l → ℝ) × (Site l × Site l → ℂ)) |
      simpleFrame M p.1 (κ p.2).1 (κ p.2).2})
    (G := {ω | MvPolynomial.eval ω (simple_discriminant l M) ≠ 0}) (F := F ∘ κ)
    ((measurableSet_simpleFrame M).preimage (measurable_fst.prodMk (hκ.comp measurable_snd)))
    (isOpen_ne.preimage (MvPolynomial.continuous_eval _)).measurableSet (hF.comp hκ)
    (mvPolynomial_ae_eval_ne_zero (simple_discriminant_ne_zero hM)) (fun ω hω => ?_)
    (fun ω hω y hy => hf ω hω _ _ hy)
  exact ⟨((hamiltonian_isHermitian M ω).eigenvalues, fun p =>
      ((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ) p.1 p.2),
    (simple_discriminant_eval_ne_zero_iff M ω).1 hω,
    simple_frame_of_injective (hamiltonian_isHermitian M ω)⟩

/-- Where the discriminant is nonzero, the eigenframe chosen by Mathlib is a simple frame. -/
private theorem measurable_mathlibFrame {M : ℝ} {ω : Site l → ℝ}
    (hω : MvPolynomial.eval ω (simple_discriminant l M) ≠ 0) :
    simpleFrame M ω (hamiltonian_isHermitian M ω).eigenvalues
      ((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ) :=
  ⟨(simple_discriminant_eval_ne_zero_iff M ω).1 hω,
    simple_frame_of_injective (hamiltonian_isHermitian M ω)⟩

/-- The three counts of the Mathlib eigenframe are a.e. strongly measurable. -/
theorem torusCounts_aestronglyMeasurable {M : ℝ} (hM : 0 < M) (a E cLow cHigh : ℝ) :
    AEStronglyMeasurable (fun ω => (torusCounts (l := l) M a E cLow cHigh ω).total)
        (noiseLaw l) ∧
      AEStronglyMeasurable (fun ω => (torusCounts (l := l) M a E cLow cHigh ω).small)
        (noiseLaw l) ∧
      AEStronglyMeasurable (fun ω => (torusCounts (l := l) M a E cLow cHigh ω).large)
        (noiseLaw l) := by
  have hF := measurable_frameCounts (l := l) M a E cLow cHigh
  refine ⟨measurable_statistic hM hF.1 fun ω hω v U h => ?_,
    measurable_statistic hM hF.2.1 fun ω hω v U h => ?_,
    measurable_statistic hM hF.2.2 fun ω hω v U h => ?_⟩
  · exact congrArg Counts.total (frameCounts_eq_of_simpleFrame h (measurable_mathlibFrame hω))
  · exact congrArg Counts.small (frameCounts_eq_of_simpleFrame h (measurable_mathlibFrame hω))
  · exact congrArg Counts.large (frameCounts_eq_of_simpleFrame h (measurable_mathlibFrame hω))

/-- The time supremum and the total variation of the Mathlib eigenframe are a.e. strongly
measurable. -/
theorem torusVariation_aestronglyMeasurable {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) (x y : Site l) :
    AEStronglyMeasurable (torusOrbitSup M J x y) (noiseLaw l) ∧
      AEStronglyMeasurable (torusVariation M J x y) (noiseLaw l) :=
  ⟨measurable_statistic hM (measurable_frameOrbit_sSup hJ x y) fun _ hω _ _ h =>
      congrArg sSup (frameOrbit_eq_of_simpleFrame h (measurable_mathlibFrame hω) x y),
    measurable_statistic hM (measurable_frameVariation hJ x y) fun _ hω _ _ h =>
      frameVariation_eq_of_simpleFrame h (measurable_mathlibFrame hω) x y⟩

/-- The counts and both count fractions of the Mathlib eigenframe are integrable. -/
theorem torusCounts_integrable {M : ℝ} (hM : 0 < M) (a E cLow cHigh : ℝ) :
    Integrable (fun ω => (torusCounts (l := l) M a E cLow cHigh ω).total) (noiseLaw l) ∧
      Integrable (fun ω => (torusCounts (l := l) M a E cLow cHigh ω).small) (noiseLaw l) ∧
      Integrable (fun ω => (torusCounts (l := l) M a E cLow cHigh ω).large) (noiseLaw l) ∧
      Integrable (fun ω => (torusCounts (l := l) M a E cLow cHigh ω).small /
        max (torusCounts (l := l) M a E cLow cHigh ω).total 1) (noiseLaw l) ∧
      Integrable (fun ω => (torusCounts (l := l) M a E cLow cHigh ω).large /
        max (torusCounts (l := l) M a E cLow cHigh ω).total 1) (noiseLaw l) := by
  have : IsProbabilityMeasure (noiseLaw l) := noiseLaw_isProbabilityMeasure
  obtain ⟨ht, hs, hg⟩ := torusCounts_aestronglyMeasurable (l := l) hM a E cLow cHigh
  have hb : ∀ ω : Site l → ℝ,
      0 ≤ (torusCounts M a E cLow cHigh ω).small ∧
      (torusCounts M a E cLow cHigh ω).small ≤ (torusCounts M a E cLow cHigh ω).total ∧
      0 ≤ (torusCounts M a E cLow cHigh ω).large ∧
      (torusCounts M a E cLow cHigh ω).large ≤ (torusCounts M a E cLow cHigh ω).total ∧
      (torusCounts M a E cLow cHigh ω).total ≤ (l : ℝ) ^ 2 :=
    fun ω => frameCounts_bounds M a E cLow cHigh _ _
  have hint : ∀ f : (Site l → ℝ) → ℝ, AEStronglyMeasurable f (noiseLaw l) → ∀ C : ℝ,
      (∀ ω, 0 ≤ f ω) → (∀ ω, f ω ≤ C) → Integrable f (noiseLaw l) :=
    fun f hf C h0 hC => .of_bound hf C <| ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (h0 ω)]
      exact hC ω
  have hfrac : ∀ f : (Site l → ℝ) → ℝ, AEStronglyMeasurable f (noiseLaw l) →
      (∀ ω, 0 ≤ f ω) → (∀ ω, f ω ≤ (torusCounts M a E cLow cHigh ω).total) →
      Integrable (fun ω => f ω / max (torusCounts M a E cLow cHigh ω).total 1) (noiseLaw l) :=
    fun f hf h0 hle => hint _
      (hf.aemeasurable.div (ht.aemeasurable.max aemeasurable_const)).aestronglyMeasurable 1
      (fun ω => div_nonneg (h0 ω) (zero_le_one.trans (le_max_right _ _)))
      (fun ω => div_le_one_of_le₀ ((hle ω).trans (le_max_left _ _))
        (zero_le_one.trans (le_max_right _ _)))
  exact ⟨hint _ ht _ (fun ω => (hb ω).1.trans (hb ω).2.1) (fun ω => (hb ω).2.2.2.2),
    hint _ hs _ (fun ω => (hb ω).1) (fun ω => (hb ω).2.1.trans (hb ω).2.2.2.2),
    hint _ hg _ (fun ω => (hb ω).2.2.1) (fun ω => (hb ω).2.2.2.1.trans (hb ω).2.2.2.2),
    hfrac _ hs (fun ω => (hb ω).1) (fun ω => (hb ω).2.1),
    hfrac _ hg (fun ω => (hb ω).2.2.1) (fun ω => (hb ω).2.2.2.1)⟩

/-- The time supremum and the total variation of the Mathlib eigenframe are integrable. -/
theorem torusVariation_integrable {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    (x y : Site l) :
    Integrable (torusOrbitSup M J x y) (noiseLaw l) ∧
      Integrable (torusVariation M J x y) (noiseLaw l) := by
  have : IsProbabilityMeasure (noiseLaw l) := noiseLaw_isProbabilityMeasure
  obtain ⟨hD, hV⟩ := torusVariation_aestronglyMeasurable hM hJ x y
  have hb : ∀ ω : Site l → ℝ, 0 ≤ torusOrbitSup M J x y ω ∧
      torusOrbitSup M J x y ω ≤ torusVariation M J x y ω ∧ torusVariation M J x y ω ≤ 1 :=
    fun ω => frameVariation_bounds J _
      (simple_frame_of_injective (hamiltonian_isHermitian M ω)).1 x y
  refine ⟨.of_bound hD 1 (ae_of_all _ fun ω => ?_), .of_bound hV 1 (ae_of_all _ fun ω => ?_)⟩
  · rw [Real.norm_of_nonneg (hb ω).1]
    exact (hb ω).2.1.trans (hb ω).2.2
  · rw [Real.norm_of_nonneg ((hb ω).1.trans (hb ω).2.1)]
    exact (hb ω).2.2

/-- Both normalizations of a tail bound survive a pointwise smaller bad count with the same
total count. -/
private theorem measurable_tailBound_mono {n n' bad bad' : (Site l → ℝ) → ℝ} {q : ℝ}
    (hn : ∀ᵐ ω ∂noiseLaw l, n' ω = n ω) (hn0 : ∀ ω, 0 ≤ n' ω)
    (hbad : ∀ᵐ ω ∂noiseLaw l, bad' ω ≤ bad ω)
    (hint : Integrable bad' (noiseLaw l))
    (hfrac : Integrable (fun ω => bad' ω / max (n' ω) 1) (noiseLaw l))
    (h : tailBound n bad q) : tailBound n' bad' q := by
  obtain ⟨hi, hif, hratio, hmean⟩ := h
  refine ⟨hint, hfrac, le_trans ?_ hratio, le_trans ?_ hmean⟩
  · rw [← integral_congr_ae hn]
    exact div_le_div_of_nonneg_right (integral_mono_ae hint hi hbad) (integral_nonneg hn0)
  · refine integral_mono_ae hfrac hif ?_
    filter_upwards [hn, hbad] with ω h1 h2
    rw [h1]
    exact div_le_div_of_nonneg_right h2 (zero_le_one.trans (le_max_right _ _))

/-- The finite count clause of (2.5) [bulk:counts] survives a smaller lower threshold and a
larger upper threshold. -/
theorem countBound_mono_thresholds {M : ℝ} (hM : 0 < M) {a E cLow cHigh cLow' cHigh' c C : ℝ}
    (hlow : cLow' ≤ cLow) (hhigh : cHigh ≤ cHigh') (h : countBound l M a E cLow cHigh c C) :
    countBound l M a E cLow' cHigh' c C := by
  obtain ⟨N, hN, -, hden, hsmall, hlarge⟩ := h
  have hcmp : ∀ᵐ ω ∂noiseLaw l,
      (torusCounts M a E cLow' cHigh' ω).total = (N ω).total ∧
      (torusCounts M a E cLow' cHigh' ω).small ≤ (N ω).small ∧
      (torusCounts M a E cLow' cHigh' ω).large ≤ (N ω).large := by
    filter_upwards [hN, torusCounts_realizes (l := l) hM a E cLow' cHigh'] with ω h1 h2
    obtain ⟨v, U, hvU⟩ := h1.1
    rw [h1.2 v U hvU, h2.2 v U hvU]
    exact ⟨rfl, frameCounts_small_mono hM.le a E hlow cHigh' cHigh v U,
      frameCounts_large_anti hM.le a E cLow cLow' hhigh v U⟩
  obtain ⟨ht, hs, hg, hsf, hgf⟩ := torusCounts_integrable (l := l) hM a E cLow' cHigh'
  have htot := hcmp.mono fun _ h => h.1
  have h0 : ∀ ω : Site l → ℝ, 0 ≤ (torusCounts M a E cLow' cHigh' ω).total := fun ω =>
    have hb := frameCounts_bounds M a E cLow' cHigh' (hamiltonian_isHermitian M ω).eigenvalues
      ((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ)
    hb.1.trans hb.2.1
  refine ⟨torusCounts M a E cLow' cHigh', torusCounts_realizes hM a E cLow' cHigh', ht, ?_,
    measurable_tailBound_mono htot h0 (hcmp.mono fun _ h => h.2.1) hs hsf hsmall,
    measurable_tailBound_mono htot h0 (hcmp.mono fun _ h => h.2.2) hg hgf hlarge⟩
  rw [integral_congr_ae htot]
  exact hden

/-- The finite count clause of (2.5) [bulk:counts] survives a smaller rate `c` and a larger
constant `C`. -/
theorem countBound_mono_constants {M : ℝ} (hM : 0 < M) {a E cLow cHigh c c' C C' : ℝ}
    (hC0 : 0 ≤ C) (hc : c' ≤ c) (hC : C ≤ C') (h : countBound l M a E cLow cHigh c C) :
    countBound l M a E cLow cHigh c' C' := by
  obtain ⟨N, hN, hint, hden, hsmall, hlarge⟩ := h
  have hK : 0 ≤ scale M E :=
    div_nonneg hM.le (add_nonneg zero_le_one (le_max_right _ _))
  have hC' : 0 ≤ C' := hC0.trans hC
  have htail : ∀ {n bad : (Site l → ℝ) → ℝ} {q q' : ℝ}, q ≤ q' → tailBound n bad q →
      tailBound n bad q' :=
    fun hq h => ⟨h.1, h.2.1, h.2.2.1.trans hq, h.2.2.2.trans hq⟩
  refine ⟨N, hN, hint, ⟨le_trans ?_ hden.1, hden.2.trans ?_⟩, htail ?_ hsmall,
    htail ?_ hlarge⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) hM.le
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) hM.le
  · refine mul_le_mul hC (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hC'
    exact mul_le_mul_of_nonneg_right (neg_le_neg hc) hK
  · refine mul_le_mul hC (Real.exp_le_exp.2 (neg_le_neg (Real.exp_le_exp.2 ?_)))
      (Real.exp_pos _).le hC'
    exact mul_le_mul_of_nonneg_right hc hK

end Anderson2D
