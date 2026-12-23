module

public import Anderson2D.MainDefs
public import Anderson2D.FrameBound

/-!
# Expected counts on a finite torus

The integration steps of Section 48 [sec:window] that need no spectral input: the torus has
`l ^ 2` sites; a per-site probability bound `q` on a family of exceptional events, with the
atom and ball-size bounds of the deterministic small-radius count, bounds the expected small
count per site by `3 q`; and the expected random fraction `E[n_*/(n ∨ 1)]` splits into twice
the ratio of expectations and the probability that the total count is below half its mean.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-- The torus `ZMod l × ZMod l` has `l ^ 2` sites. -/
theorem card_site : Fintype.card (Site l) = l ^ 2 := by
  rw [Fintype.card_prod, ZMod.card, sq]

/-- Expected small count per site: if a measurable exceptional event `bad x` of probability at
most `q` is attached to each site, off which every eigenvector in the window has atoms at most
`b`, and every tested ball has at most `1 / (6 b)` sites, then `E n_s / l ^ 2 ≤ 3 q`. -/
theorem count_small_integral_le {M a E cLow cHigh b q : ℝ} {N : (Site l → ℝ) → Counts}
    (hN : realizesCounts M a E cLow cHigh N)
    (hint : Integrable (fun ω => (N ω).small) (noiseLaw l))
    (bad : Site l → Set (Site l → ℝ)) (hbad : ∀ x, MeasurableSet (bad x))
    (hq : ∀ x, (noiseLaw l).real (bad x) ≤ q) (hb : 0 ≤ b)
    (hatom : ∀ᵐ ω ∂noiseLaw l, ∀ v U, simpleFrame M ω v U →
      ∀ j, v j ∈ energyWindow M a E → ∀ x, ω ∉ bad x → ‖U x j‖ ^ 2 ≤ b)
    (hvol : ∀ u ∈ energyWindow M a E, ∀ z : Site l,
      ((torusBall z (Real.exp (cLow * scale M u))).card : ℝ) * b ≤ 1 / 6) :
    (∫ ω, (N ω).small ∂noiseLaw l) / (l : ℝ) ^ 2 ≤ 3 * q := by
  classical
  have : IsProbabilityMeasure (noiseLaw l) := by
    unfold noiseLaw
    infer_instance
  have hmeas : ∀ x, Integrable ((bad x).indicator (1 : (Site l → ℝ) → ℝ)) (noiseLaw l) :=
    fun x => (integrable_const (1 : ℝ)).indicator (hbad x)
  have hae : ∀ᵐ ω ∂noiseLaw l,
      (N ω).small ≤ 3 * ∑ x, (bad x).indicator (1 : (Site l → ℝ) → ℝ) ω := by
    filter_upwards [hN, hatom] with ω hω hat
    obtain ⟨⟨v, U, hf⟩, hagree⟩ := hω
    rw [hagree v U hf]
    have hcount := frameCounts_small_le_of_atom_bound (M := M) (a := a) (E := E)
      (cLow := cLow) (cHigh := cHigh) hf (Finset.univ.filter fun x => ω ∈ bad x) hb
      (fun j hj x hx => hat v U hf j hj x (by simpa using hx))
      (fun j hj z => hvol (v j) hj z)
    refine hcount.trans_eq ?_
    rw [Finset.card_filter]
    simp [Set.indicator_apply]
  have hsum : Integrable
      (fun ω => 3 * ∑ x, (bad x).indicator (1 : (Site l → ℝ) → ℝ) ω) (noiseLaw l) :=
    (integrable_finsetSum _ fun x _ => hmeas x).const_mul 3
  have hle := integral_mono_ae hint hsum hae
  rw [integral_const_mul, integral_finsetSum _ fun x _ => hmeas x] at hle
  have hbound : ∑ x, ∫ ω, (bad x).indicator (1 : (Site l → ℝ) → ℝ) ω ∂noiseLaw l
      ≤ (l : ℝ) ^ 2 * q := by
    calc _ ≤ ∑ _x : Site l, q := Finset.sum_le_sum fun x _ => by
            rw [integral_indicator_one (hbad x)]
            exact hq x
      _ = (l : ℝ) ^ 2 * q := by
            rw [Finset.sum_const, Finset.card_univ, card_site, nsmul_eq_mul, Nat.cast_pow]
  have hl : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  rw [div_le_iff₀ hl]
  linarith

/-- Lower-tail splitting for a random fraction: for integrable `0 ≤ s ≤ n` with positive mean
of `n`, `E[s / (n ∨ 1)] ≤ 2 E s / E n + P(n < E n / 2)`. -/
theorem fraction_le_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n s : Ω → ℝ} (hn : Integrable n μ) (hs : Integrable s μ)
    (hsn : ∀ᵐ ω ∂μ, 0 ≤ s ω ∧ s ω ≤ n ω) (hpos : 0 < ∫ ω, n ω ∂μ) :
    (∫ ω, s ω / max (n ω) 1 ∂μ) ≤
      2 * (∫ ω, s ω ∂μ) / (∫ ω, n ω ∂μ) + μ.real {ω | n ω < (∫ ω, n ω ∂μ) / 2} := by
  set m := ∫ ω, n ω ∂μ
  set A := {ω | n ω < m / 2} with hA
  set T := toMeasurable μ A with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hmax : ∀ ω, (0 : ℝ) < max (n ω) 1 := fun ω => lt_max_of_lt_right one_pos
  have hpt : ∀ᵐ ω ∂μ,
      s ω / max (n ω) 1 ≤ (2 / m) * s ω + T.indicator (1 : Ω → ℝ) ω := by
    filter_upwards [hsn] with ω hω
    by_cases hmem : ω ∈ T
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      have h1 : s ω / max (n ω) 1 ≤ 1 := by
        rw [div_le_one (hmax ω)]
        exact hω.2.trans (le_max_left _ _)
      have h2 : 0 ≤ (2 / m) * s ω := mul_nonneg (div_pos two_pos hpos).le hω.1
      linarith
    · rw [Set.indicator_of_notMem hmem, add_zero]
      have hn2 : m / 2 ≤ n ω := not_lt.mp fun h => hmem (subset_toMeasurable μ A h)
      calc s ω / max (n ω) 1 ≤ s ω / (m / 2) :=
            div_le_div_of_nonneg_left hω.1 (half_pos hpos) (hn2.trans (le_max_left _ _))
        _ = (2 / m) * s ω := by ring
  have hone : Integrable (T.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hTm
  have hR : Integrable (fun ω => (2 / m) * s ω + T.indicator (1 : Ω → ℝ) ω) μ :=
    (hs.const_mul _).add hone
  have hL : Integrable (fun ω => s ω / max (n ω) 1) μ := by
    refine Integrable.mono' hR ?_ ?_
    · exact (hs.aemeasurable.div
        (hn.aemeasurable.max aemeasurable_const)).aestronglyMeasurable
    · filter_upwards [hpt, hsn] with ω h hω
      rw [Real.norm_of_nonneg (div_nonneg hω.1 (hmax ω).le)]
      exact h
  refine (integral_mono_ae hL hR hpt).trans_eq ?_
  rw [integral_add (hs.const_mul _) hone, integral_const_mul, integral_indicator_one hTm, hT,
    measureReal_def, measure_toMeasurable, ← measureReal_def]
  ring

end Anderson2D
end
