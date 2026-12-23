module

public import Anderson2D.TwoGauss.Frozen
public import Anderson2D.TwoGauss.Truncation
public import Anderson2D.TwoGauss.Bordered

/-!
# The measure of a failure section

The probability of a failure section in the two free increments, from (31.4) in the variant
(31.8), §33.6.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.TwoGauss
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Inner

/-- The data frozen at one realization, with the premises of (31.4) in the variant (31.8). -/
def Frozen (ε₀ R : ℝ) (k : ℕ) {N : ℕ} (σ : ℝ) (dS w : Fin N → ℝ) (HH ℓ : ℝ)
    (𝒟 : Finset (Finset (Fin N))) {m : ℕ} (C : Matrix (Fin N) (Fin N) ℂ)
    (B : Matrix (Fin m) (Fin N) ℂ) (𝒰 : Submodule ℂ (EuclideanSpace ℂ (Fin N))) : Prop :=
  Real.posLog (‖C‖ + ‖B‖) ≤ ε₀ * R ∧
  (∃ U : Finset (Fin N) → Matrix (Fin N) (Fin k) ℂ, ∀ D ∈ 𝒟, IsFrame (U D) D ∧
    Real.exp (-ℓ) ≤ sv (B * U D) (k - 1)) ∧
  k * (1 + Real.posLog (‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖)) + ℓ) * logQ σ w ≤ ε₀ * k * R ∧
  ExteriorBudget k C w HH ∧ 300 * Module.finrank ℂ 𝒰 ≤ k ∧ ∀ i, |dS i| + 3 * (σ * R * N) ≤ w i

/-- The cutoffs of the two increments. -/
def secCut (N : ℕ) (σ R : ℝ) : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {p | (∀ i, |p.1 i| ≤ σ * (R * N)) ∧ ∀ i, |p.2 i| ≤ Real.exp (-(20 * R)) * (R * N)}

/-- The failure section of §33.6 as a standalone implication. `Sec` is the section of the event
"`S` is a last component, the pre-test bounds hold and a test fails" in the two free increments.
If at every point `𝔞` of the section inside the cutoffs the data frozen at `𝔞` are admissible for
one family `𝒟` of supports and the section lies in the exceptional set of these data, its
probability is at most `e^{−c_4kR} + 4Ne^{−(RN)²/2}`. The scale `R`, the size `k`, the budget
`HH`, the floor `ℓ` and the family `𝒟` are free. -/
def FailureSectionStmt : Prop :=
  ∃ c₄ ε₀ R₀ : ℝ, ∃ k₀ : ℕ, 0 < c₄ ∧ 0 < ε₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, k₀ ≤ k → ∀ N : ℕ, k ≤ N →
    ∀ (σ : ℝ) (dS w : Fin N → ℝ) (HH ℓ : ℝ) (𝒟 : Finset (Finset (Fin N)))
      (Sec : Set ((Fin N → ℝ) × (Fin N → ℝ))),
    0 < σ → Real.exp (-(20 * R)) ≤ σ → Real.log N ≤ ε₀ * R → Real.log 𝒟.card ≤ ε₀ * k * R →
    Real.posLog (‖rdiag w‖ + ‖rdiag w⁻¹‖) ≤ ε₀ * R → 0 ≤ HH → (HH + 1) * logQ σ w ≤ ε₀ * k * R →
    0 ≤ ℓ →
    (∀ a ∈ Sec ∩ secCut N σ R, ∃ (m : ℕ) (C : Matrix (Fin N) (Fin N) ℂ)
      (B : Matrix (Fin m) (Fin N) ℂ) (𝒰 : Submodule ℂ (EuclideanSpace ℂ (Fin N))),
      Frozen ε₀ R k σ dS w HH ℓ 𝒟 C B 𝒰 ∧
      Sec ∩ secCut N σ R ⊆ witnessSet R C B 𝒟 (dS - a.1 - a.2) 𝒰) →
    twoGaussLaw N σ R Sec ≤
      ENNReal.ofReal (Real.exp (-(c₄ * k * R)) + 4 * N * Real.exp (-((R * N) ^ 2 / 2)))

/-- The failure section, from `twoGauss_frozen` and `coord_tail`. -/
theorem inner_section : FailureSectionStmt := by
  obtain ⟨c, hc, ε, hε, R₀, k₀, H⟩ := twoGauss_frozen
  refine ⟨c, ε, max R₀ 0, k₀, hc, hε, ?_⟩
  intro R hR k hk N hkN σ dS w HH ℓ 𝒟 Sec hσ hσR h1 h2 h4 hH h5 hℓ hsec
  have hR0 : 0 ≤ R := (le_max_right _ _).trans hR
  have hs : 0 ≤ R * N := by positivity
  have hcut : ∀ s : ℝ, MeasurableSet {x : Fin N → ℝ | ¬ ∀ i, |x i| ≤ s} := fun s => by
    have : {x : Fin N → ℝ | ¬ ∀ i, |x i| ≤ s} = ⋃ i, {x | s < |x i|} := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply i))
  have hsq : Real.exp (-(20 * R)) ^ 2 = Real.exp (-(40 * R)) := by
    rw [← Real.exp_natCast_mul]; ring_nf
  have t1 := coord_tail N σ (R * N) hσ hs
  have t2 := coord_tail N (Real.exp (-(20 * R))) (R * N) (Real.exp_pos _) hs
  rw [hsq] at t2
  have htail : twoGaussLaw N σ R (secCut N σ R)ᶜ ≤
      ENNReal.ofReal (4 * N * Real.exp (-((R * N) ^ 2 / 2))) := by
    have hsub : (secCut N σ R)ᶜ ⊆ (Prod.fst ⁻¹' {x | ¬ ∀ i, |x i| ≤ σ * (R * N)}) ∪
        (Prod.snd ⁻¹' {x | ¬ ∀ i, |x i| ≤ Real.exp (-(20 * R)) * (R * N)}) := by
      intro p hp
      by_contra h
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hp h
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    unfold twoGaussLaw
    rw [measurePreserving_fst.measure_preimage (hcut _).nullMeasurableSet,
      measurePreserving_snd.measure_preimage (hcut _).nullMeasurableSet]
    refine (add_le_add t1 t2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmain : twoGaussLaw N σ R (Sec ∩ secCut N σ R) ≤
      ENNReal.ofReal (Real.exp (-(c * k * R))) := by
    rcases (Sec ∩ secCut N σ R).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · rw [h0, measure_empty]; exact bot_le
    obtain ⟨m, C, B, 𝒰, ⟨f1, ⟨U, hU⟩, f6, f7, f8, hw⟩, hsub⟩ := hsec a ha
    refine (measure_mono hsub).trans ?_
    refine H R ((le_max_left _ _).trans hR) k hk N hkN m C B 𝒟 U _ σ w HH ℓ 𝒰 hσ h1 f1 h2
      (fun D hD => (hU D hD).1) (fun i => ?_) h4 hH h5 hℓ (fun D hD => (hU D hD).2) f6 f7 f8
    have a1 := ha.2.1 i
    have a2 := (ha.2.2 i).trans (mul_le_mul_of_nonneg_right hσR hs)
    have h3 := hw i
    have e : |(dS - a.1 - a.2) i| ≤ |dS i| + |a.1 i| + |a.2 i| := by
      simp only [Pi.sub_apply]
      exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    nlinarith
  calc twoGaussLaw N σ R Sec
      ≤ twoGaussLaw N σ R (Sec ∩ secCut N σ R) + twoGaussLaw N σ R (secCut N σ R)ᶜ := by
        refine (measure_mono fun p hp => ?_).trans (measure_union_le _ _)
        by_cases h : p ∈ secCut N σ R
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr h
    _ ≤ _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add hmain htail

end Anderson2D.Inner
