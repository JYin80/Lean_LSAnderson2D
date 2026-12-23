module

public import Anderson2D.Scatter.Mixture

/-!
# The closing terms and the upper energy drift, §37.2.3

The closing terms (37.7) at one deterministic time with an explicit error, the Grönwall form of
the drift, and the upper energy drift in mixture form over the exact clock at real times.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Transmission

section Survivors

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {ncp : ℕ}

/-- The closing terms (37.7) at one deterministic time, with explicit error:
`𝖤 Σ_i (1 − ω_i + p_i + |μ_i|) d_i ≤ (4 + 4C_μ)e^{−T} 𝖤d + ε 𝖤d + (1 + C_μ) D q + D/(n_cp τ)`,
from (37.5), `|μ_i| ≤ C_μ`, `d ≤ D`, and the count event of probability `≥ 1 − q`. -/
theorem closing_terms_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (d om p mu : Ω → ι → ℝ) (G : Set Ω) {T ε Cμ D q τ : ℝ}
    (hG : MeasurableSet G) (hmeas : ∀ i, Measurable (fun w => d w i) ∧
      Measurable (fun w => om w i) ∧ Measurable (fun w => p w i) ∧ Measurable (fun w => mu w i))
    (hd : ∀ w i, 0 ≤ d w i) (hD : ∀ w, ∑ i, d w i ≤ D)
    (hom : ∀ w i, 0 ≤ om w i ∧ om w i ≤ 1) (hp : ∀ w i, 0 ≤ p w i ∧ p w i ≤ 1 / (ncp * τ))
    (hmu : ∀ w i, 0 ≤ mu w i ∧ mu w i ≤ Cμ) (hGω : ∀ w ∈ G, ∀ i, 1 - om w i ≤ 4 * Real.exp (-T))
    (hq : P.real Gᶜ ≤ q)
    (hSC3 : ∫ w, ∑ i, om w i * mu w i * d w i ∂P ≤ ε * ∫ w, ∑ i, d w i ∂P) :
    ∫ w, ∑ i, (1 - om w i + p w i + mu w i) * d w i ∂P ≤
      (4 + 4 * Cμ) * Real.exp (-T) * ∫ w, ∑ i, d w i ∂P + ε * ∫ w, ∑ i, d w i ∂P +
        (1 + Cμ) * D * q + D / (ncp * τ) := by
  classical
  have hCμ : 0 ≤ Cμ := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨w⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    exact (hmu w i).1.trans (hmu w i).2
  have hpc : 0 ≤ 1 / ((ncp : ℝ) * τ) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨w⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    exact (hp w i).1.trans (hp w i).2
  have hD0 : 0 ≤ D := by
    obtain ⟨w⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    exact (Finset.sum_nonneg fun i _ => hd w i).trans (hD w)
  set K : ℝ := 1 / ((ncp : ℝ) * τ) with hK
  have hS0 : ∀ w, 0 ≤ ∑ i, d w i := fun w => Finset.sum_nonneg fun i _ => hd w i
  have hSm : Measurable fun w => ∑ i, d w i :=
    Finset.measurable_sum _ fun i _ => (hmeas i).1
  have hSi : Integrable (fun w => ∑ i, d w i) P :=
    Integrable.of_bound hSm.aestronglyMeasurable D (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hS0 w)]; exact hD w)
  have hMm : Measurable fun w => ∑ i, om w i * mu w i * d w i :=
    Finset.measurable_sum _ fun i _ =>
      (((hmeas i).2.1).mul (hmeas i).2.2.2).mul (hmeas i).1
  have hMle : ∀ w, ∑ i, om w i * mu w i * d w i ≤ Cμ * ∑ i, d w i := by
    intro w
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := hom w i
    have h2 := hmu w i
    have h3 := hd w i
    have : om w i * mu w i ≤ 1 * Cμ :=
      mul_le_mul h1.2 h2.2 h2.1 zero_le_one
    nlinarith
  have hM0 : ∀ w, 0 ≤ ∑ i, om w i * mu w i * d w i := fun w =>
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hom w i).1 (hmu w i).1) (hd w i)
  have hMi : Integrable (fun w => ∑ i, om w i * mu w i * d w i) P :=
    Integrable.mono' (hSi.const_mul Cμ) hMm.aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hM0 w)]; exact hMle w)
  set B : Ω → ℝ := fun w => 4 * (1 + Cμ) * Real.exp (-T) * (∑ i, d w i) +
    (Gᶜ.indicator (fun _ => (1 + Cμ) * D) w + ∑ i, om w i * mu w i * d w i) + D * K with hB
  have hBi : Integrable B P :=
    ((hSi.const_mul _).add (((integrable_const _).indicator hG.compl).add hMi)).add
      (integrable_const _)
  have hFm : Measurable fun w => ∑ i, (1 - om w i + p w i + mu w i) * d w i :=
    Finset.measurable_sum _ fun i _ =>
      ((((measurable_const.sub (hmeas i).2.1).add (hmeas i).2.2.1).add (hmeas i).2.2.2)).mul
        (hmeas i).1
  have hF0 : ∀ w, 0 ≤ ∑ i, (1 - om w i + p w i + mu w i) * d w i := fun w =>
    Finset.sum_nonneg fun i _ => mul_nonneg (by
      have := hom w i; have := hp w i; have := hmu w i; linarith) (hd w i)
  have hFB : ∀ w, ∑ i, (1 - om w i + p w i + mu w i) * d w i ≤ B w := by
    intro w
    have hsplit : ∑ i, (1 - om w i + p w i + mu w i) * d w i =
        (∑ i, (1 - om w i) * (1 + mu w i) * d w i) + (∑ i, om w i * mu w i * d w i) +
          ∑ i, p w i * d w i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hP : ∑ i, p w i * d w i ≤ D * K := by
      calc ∑ i, p w i * d w i ≤ ∑ i, K * d w i :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp w i).2 (hd w i)
        _ = K * ∑ i, d w i := by rw [Finset.mul_sum]
        _ ≤ K * D := mul_le_mul_of_nonneg_left (hD w) hpc
        _ = D * K := mul_comm _ _
    have hT1 : ∑ i, (1 - om w i) * (1 + mu w i) * d w i ≤
        4 * (1 + Cμ) * Real.exp (-T) * (∑ i, d w i) +
          Gᶜ.indicator (fun _ => (1 + Cμ) * D) w := by
      by_cases hw : w ∈ G
      · rw [Set.indicator_of_notMem (by simpa using hw), add_zero, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := hom w i
        have h2 := hmu w i
        have h4 : (1 - om w i) * (1 + mu w i) ≤ 4 * Real.exp (-T) * (1 + Cμ) :=
          mul_le_mul (hGω w hw i) (by linarith [h2.2]) (by linarith [h2.1]) (by
            have := Real.exp_pos (-T); positivity)
        calc (1 - om w i) * (1 + mu w i) * d w i
            ≤ 4 * Real.exp (-T) * (1 + Cμ) * d w i :=
              mul_le_mul_of_nonneg_right h4 (hd w i)
          _ = 4 * (1 + Cμ) * Real.exp (-T) * d w i := by ring
      · rw [Set.indicator_of_mem (by simpa using hw)]
        have hE : 0 ≤ 4 * (1 + Cμ) * Real.exp (-T) * ∑ i, d w i := by
          have := Real.exp_pos (-T)
          have := hS0 w
          positivity
        have : ∑ i, (1 - om w i) * (1 + mu w i) * d w i ≤ (1 + Cμ) * ∑ i, d w i := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := hom w i
          have h2 := hmu w i
          have h4 : (1 - om w i) * (1 + mu w i) ≤ 1 * (1 + Cμ) :=
            mul_le_mul (by linarith [h1.1]) (by linarith [h2.2]) (by linarith [h2.1])
              zero_le_one
          calc (1 - om w i) * (1 + mu w i) * d w i ≤ 1 * (1 + Cμ) * d w i :=
                mul_le_mul_of_nonneg_right h4 (hd w i)
            _ = (1 + Cμ) * d w i := by ring
        have h5 : (1 + Cμ) * ∑ i, d w i ≤ (1 + Cμ) * D :=
          mul_le_mul_of_nonneg_left (hD w) (by linarith)
        linarith
    simp only [hB]
    linarith
  have hFi : Integrable (fun w => ∑ i, (1 - om w i + p w i + mu w i) * d w i) P :=
    Integrable.mono' hBi hFm.aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 w)]; exact hFB w)
  have hmono := integral_mono hFi hBi hFB
  have hBint : ∫ w, B w ∂P = 4 * (1 + Cμ) * Real.exp (-T) * ∫ w, ∑ i, d w i ∂P +
      ((1 + Cμ) * D * P.real Gᶜ + ∫ w, ∑ i, om w i * mu w i * d w i ∂P) + D * K := by
    have hIi : Integrable (fun w => Gᶜ.indicator (fun _ => (1 + Cμ) * D) w) P :=
      (integrable_const _).indicator hG.compl
    have h1 : ∫ w, B w ∂P = ∫ w, (4 * (1 + Cμ) * Real.exp (-T) * (∑ i, d w i) +
        (Gᶜ.indicator (fun _ => (1 + Cμ) * D) w + ∑ i, om w i * mu w i * d w i)) ∂P +
        ∫ _w, D * K ∂P := by
      simp only [hB]
      exact integral_add ((hSi.const_mul _).add (hIi.add hMi)) (integrable_const _)
    have h2 := integral_add (μ := P)
      (f := fun w => 4 * (1 + Cμ) * Real.exp (-T) * ∑ i, d w i)
      (g := fun w => Gᶜ.indicator (fun _ => (1 + Cμ) * D) w + ∑ i, om w i * mu w i * d w i)
      (hSi.const_mul _) (hIi.add hMi)
    have h3 := integral_add (μ := P)
      (f := fun w => Gᶜ.indicator (fun _ => (1 + Cμ) * D) w)
      (g := fun w => ∑ i, om w i * mu w i * d w i) hIi hMi
    rw [h1, h2, h3, integral_const_mul, integral_indicator_const _ hG.compl]
    simp [smul_eq_mul, mul_comm]

  rw [hBint] at hmono
  have hq' : (1 + Cμ) * D * P.real Gᶜ ≤ (1 + Cμ) * D * q :=
    mul_le_mul_of_nonneg_left hq (by positivity)
  have hKD : D * K = D / (ncp * τ) := by rw [hK]; ring
  rw [hKD] at hmono
  have e1 : (4 + 4 * Cμ) * Real.exp (-T) = 4 * (1 + Cμ) * Real.exp (-T) := by ring
  rw [e1]
  linarith

end Survivors

/-- Grönwall form: `f' ≤ 4εf` on `[0, T]` gives `f(s) ≤ e^{4εs} f(0)`. -/
theorem drift_of_deriv {f f' : ℝ → ℝ} {ε T : ℝ}
    (hf : ∀ s ∈ Set.Icc 0 T, HasDerivAt f (f' s) s)
    (hle : ∀ s ∈ Set.Icc 0 T, f' s ≤ 4 * ε * f s) :
    ∀ s ∈ Set.Icc 0 T, f s ≤ Real.exp (4 * ε * s) * f 0 := by
  set g : ℝ → ℝ := fun s => Real.exp (-(4 * ε * s)) * f s with hg
  have hgd : ∀ s ∈ Set.Icc 0 T, HasDerivAt g
      (Real.exp (-(4 * ε * s)) * (f' s - 4 * ε * f s)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => Real.exp (-(4 * ε * s)))
        (Real.exp (-(4 * ε * s)) * -(4 * ε)) s := by
      have := ((hasDerivAt_id s).const_mul (4 * ε)).neg.exp
      simpa using this
    convert h1.mul (hf s hs) using 1
    ring
  have hanti : AntitoneOn g (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · intro s hs; exact (hgd s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hgd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hgd s (interior_subset hs)).deriv]
      have := hle s (interior_subset hs)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  intro s hs
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hs.1.trans hs.2⟩
  have := hanti h0 hs hs.1
  simp only [hg, mul_zero, neg_zero, Real.exp_zero, one_mul] at this
  have he : Real.exp (4 * ε * s) * Real.exp (-(4 * ε * s)) = 1 := by
    rw [← Real.exp_add]; simp
  calc f s = Real.exp (4 * ε * s) * (Real.exp (-(4 * ε * s)) * f s) := by
        rw [← mul_assoc, he, one_mul]
    _ ≤ Real.exp (4 * ε * s) * f 0 := by gcongr

/-- The upper energy drift in mixture form: if the generator of the energy is at most
`4 Σ ω_i|μ_i| d_i` state by state and (37.5) holds at every `s ∈ [0, T]`, then
`f(s) ≤ e^{4εs} f(0)` (Section 37.2.3). -/
theorem energy_drift {m : ℕ} (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    {D R : Finset (Fin m) → (Fin m → ℝ) → ℝ} {Db : ℝ} (hDm : ∀ A, Measurable (D A))
    (hDb : ∀ A y, |D A y| ≤ Db) (hRm : ∀ A, Measurable (R A)) (hRb : ∀ A y, |R A y| ≤ Db)
    (hgen : ∀ A y, Anderson2D.Clock.clockGen ν (fun A y _ => D A y) A y 0 ≤ 4 * R A y)
    {ε T : ℝ} (hSC3 : ∀ s ∈ Set.Icc 0 T, clockMix ν R s ≤ ε * clockMix ν D s) :
    ∀ s ∈ Set.Icc 0 T, clockMix ν D s ≤ Real.exp (4 * ε * s) * clockMix ν D 0 := by
  classical
  set L : Finset (Fin m) → (Fin m → ℝ) → ℝ :=
    fun A y => Anderson2D.Clock.clockGen ν (fun A y _ => D A y) A y 0 with hL
  have hLi : ∀ A, Integrable (L A) (stateLaw ν A) := by
    intro A
    have hint : ∀ a ∈ Aᶜ, Integrable
        (fun y : Fin m → ℝ => ∫ z, (D (insert a A) (Function.update y a z) - D A y) ∂ν a)
        (stateLaw ν A) := by
      intro a _
      have hm : Measurable fun p : (Fin m → ℝ) × ℝ =>
          D (insert a A) (Function.update p.1 a p.2) - D A p.1 :=
        ((hDm _).comp measurable_update').sub ((hDm A).comp measurable_fst)
      refine Integrable.of_bound
        (hm.stronglyMeasurable.integral_prod_right' (ν := ν a)).measurable.aestronglyMeasurable
        (2 * Db) (ae_of_all _ fun y => ?_)
      have hb : ∀ z, ‖D (insert a A) (Function.update y a z) - D A y‖ ≤ 2 * Db := by
        intro z
        rw [Real.norm_eq_abs]
        have h1 := hDb (insert a A) (Function.update y a z)
        have h2 := hDb A y
        calc |D (insert a A) (Function.update y a z) - D A y|
            ≤ |D (insert a A) (Function.update y a z)| + |D A y| := abs_sub _ _
          _ ≤ 2 * Db := by linarith
      have := norm_integral_le_of_norm_le_const (μ := ν a)
        (f := fun z => D (insert a A) (Function.update y a z) - D A y) (C := 2 * Db)
        (ae_of_all _ hb)
      rwa [probReal_univ, mul_one] at this
    simpa only [hL, Anderson2D.Clock.clockGen] using integrable_finsetSum _ hint
  have hRi : ∀ A, Integrable (R A) (stateLaw ν A) := fun A =>
    Integrable.of_bound (hRm A).aestronglyMeasurable Db (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hRb A y)
  have hw : ∀ s, 0 ≤ s → ∀ A : Finset (Fin m), 0 ≤ clockWeight m s A := by
    intro s hs A
    unfold clockWeight
    have : 0 ≤ 1 - Real.exp (-s) := by
      have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs)
      linarith
    positivity
  have hmix : ∀ s ∈ Set.Icc 0 T, clockMix ν L s ≤ 4 * ε * clockMix ν D s := by
    intro s hs
    have h1 : clockMix ν L s ≤ clockMix ν (fun A y => 4 * R A y) s := by
      unfold clockMix
      refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (hw s hs.1 A)
      exact integral_mono (hLi A) ((hRi A).const_mul 4) fun y => hgen A y
    have h2 : clockMix ν (fun A y => 4 * R A y) s = 4 * clockMix ν R s := by
      unfold clockMix
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [integral_const_mul]
      ring
    have := hSC3 s hs
    linarith
  exact drift_of_deriv (f := clockMix ν D) (f' := clockMix ν L)
    (fun s _ => hasDerivAt_clockMix ν hDm hDb s) hmix

end Anderson2D.Transmission
