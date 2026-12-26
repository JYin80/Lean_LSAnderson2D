module

public import AndersonEdge.Current.EdgeEnergy
public import Anderson2D.Native.NativeOut

/-!
# The current on the stopped interval, by the moment of the mixed channels (§52.5, §53.2)

The conclusion of §52.5 for the second moment `E₂(t_f)` on the event that the tests hold at every
node, and the form (53.3) [eq:G108] for the point compression.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Spatial Anderson2D.Native

noncomputable section

namespace AndersonEdge.Current

/-- The conclusion of §52.5: `E 1_𝒢 E₂(t_f) ≤ C u L²` when the elapsed time is at most `32 u`.
`ctEnergy` is `½E₂`, the state has `Y = 1` and `γ = 1/u`, and `s₀ < s₁ ≤ s₂` are the first time,
the time `i` and the end time in the variable `t + X`. At the time `i` the second moment and the
moment of order `k` of the mixed channels are bounded on the start event. -/
theorem edge_stopped (q : ℝ) (k o : ℕ) (C₀ Cn κm κp Ci : ℝ) (hq : 0 ≤ q ∧ q < 1)
    (hk : Even k ∧ 12 ≤ k ∧ 4 * ((1 - q)⁻¹) ^ 2 + 4 < (k : ℝ) / 2) (ho : k + 20 ≤ o)
    (hC : 0 < C₀ ∧ 0 < Cn) (hκ : 0 < κm ∧ κm ≤ κp) (hCi : 0 ≤ Ci) :
    ∃ C u₀ : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (E ε u env Bd s₀ s₁ s₂ AF : ℝ), 0 < ε → 1 ≤ u → u₀ ≤ u → 0 ≤ AF →
      s₂ - s₁ ≤ 32 * u → u ^ 2 * Real.exp s₂ ≤ (L : ℝ) ^ 2 →
    ∀ (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)), Measurable Φ →
      (∀ w x, |(Φ w).1 x| ≤ 1 ∧ 0 ≤ (Φ w).2 x ∧ (Φ w).2 x ≤ 1) →
    ∀ (Pseed : Measure (Site L → ℝ)) [IsProbabilityMeasure Pseed],
    ∀ f : Site L → ℝ, (∀ x y, |f x - f y| ≤ torusDist x y) → ∃ N₀ : ℝ,
    ∀ (n : ℕ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (Ng x : ℝ)
      (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)) [∀ k, IsProbabilityMeasure (P k)]
      (Gr : ℕ → CellGrid L) (A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)),
      GridSizes L (1 / u) g Ng x N₀ AF 60 → k₀ < k₁ → g.time k₀ = s₀ → g.time k₁ = s₁ →
      g.time (Fin.last n) = s₂ → P k₀ = Pseed →
      P k₁ = Measure.pi (fun _ : Site L => unifLaw (1 / 2)) →
      (∀ k, (Gr k).Comparable κm κp (ellAt u (gridTime g k))) →
      MeasurableSet[gridPast k₁] A → (∀ ω ∈ A, ∀ z, |ω.1 k₀ z| ≤ Bd) →
      (∀ ω ∈ A, ctEnergy (ctTwo 1 ε (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω)
        (ctNode 1 E ε (1 / u) g k₀ k₁ Φ ω k₁)) f ≤ Ci * (u * (L : ℝ) ^ 2)) →
      (∀ ω ∈ A, ctJ k (ctNode 1 E ε (1 / u) g k₀ k₁ Φ ω k₁)
        (ctTwo 1 ε (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω)
          (ctNode 1 E ε (1 / u) g k₀ k₁ Φ ω k₁)) ≤ Ci) →
      ∫ ω in edgeGood 1 E ε (1 / u) g k₀ k₁ Φ A q env C₀ Cn o Gr,
          ctEnergy (ctTwo 1 ε (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω)
            (ctNode 1 E ε (1 / u) g k₀ k₁ Φ ω n)) f ∂(gridMeasure P) ≤
        C * (u * (L : ℝ) ^ 2) := by
  obtain ⟨Cst, Ac, K₀, hCst, hAc, H⟩ := edge_energy q k o C₀ Cn κm κp hq hk ho hC hκ
  refine ⟨Ci + Ac * Ci + 32 * Cst + 1, K₀, by positivity, ?_⟩
  intro L _ E ε u env Bd s₀ s₁ s₂ AF hε hu hu₀ hAF hs hvol Φ hΦ hΦb Pseed _ f hf
  have hu0 : 0 < u := by linarith
  have hL : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    nlinarith
  have hγ1 : 1 / u ≤ 1 := by rw [div_le_one hu0]; exact hu
  obtain ⟨N₀, hN⟩ := H L 1 E ε (1 / u) env Bd s₀ s₁ s₂ AF one_pos hε (by positivity) hγ1
    (by rwa [one_div_one_div]) hAF (by rwa [one_div_one_div]) Φ hΦ hΦb Pseed f hf 1 one_pos
  refine ⟨N₀, ?_⟩
  intro n g k₀ k₁ Ng x P _ Gr A hG hk01 h0 h1 h2 hP0 hP1 hGr hA hAB hE hJ
  have hmain := hN n g k₀ k₁ Ng x P Gr A hG hk01 h0 h1 h2 hP0 hP1
    (by simpa only [one_div_one_div] using hGr) hA hAB
  refine hmain.trans ?_
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
    unfold gridMeasure
    infer_instance
  have hstart : ‖∫ ω in A, (ctEnergy (ctTwo 1 ε (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω)
        (ctNode 1 E ε (1 / u) g k₀ k₁ Φ ω k₁)) f +
      Ac * (L : ℝ) ^ 2 * ctJ k (ctNode 1 E ε (1 / u) g k₀ k₁ Φ ω k₁)
        (ctTwo 1 ε (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω)
          (ctNode 1 E ε (1 / u) g k₀ k₁ Φ ω k₁))) ∂(gridMeasure P)‖ ≤
      (Ci * (u * (L : ℝ) ^ 2) + Ac * (L : ℝ) ^ 2 * Ci) * (gridMeasure P).real A := by
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun ω hω => ?_
    have e0 : 0 ≤ ctEnergy (ctTwo 1 ε (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω)
        (ctNode 1 E ε (1 / u) g k₀ k₁ Φ ω k₁)) f := by
      unfold ctEnergy
      positivity
    have j0 : 0 ≤ ctJ k (ctNode 1 E ε (1 / u) g k₀ k₁ Φ ω k₁)
        (ctTwo 1 ε (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω)
          (ctNode 1 E ε (1 / u) g k₀ k₁ Φ ω k₁)) := by
      have hb : 0 ≤ (ctNode 1 E ε (1 / u) g k₀ k₁ Φ ω k₁).β :=
        (mul_pos (one_div_pos.2 hu0) (Real.exp_pos _)).le
      unfold ctJ RespData.rho
      positivity
    rw [Real.norm_of_nonneg (by positivity)]
    exact add_le_add (hE ω hω) (mul_le_mul_of_nonneg_left (hJ ω hω) (by positivity))
  have hA1 : (gridMeasure P).real A ≤ 1 := measureReal_le_one
  have h3 := (le_abs_self _).trans hstart
  have hb0 : 0 ≤ Ci * (u * (L : ℝ) ^ 2) + Ac * (L : ℝ) ^ 2 * Ci := by positivity
  have h4 := h3.trans (mul_le_of_le_one_right hb0 hA1)
  have hLu : (L : ℝ) ^ 2 ≤ u * (L : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) hu
  have h5 : Cst * (L : ℝ) ^ 2 * (s₂ - s₁) ≤ Cst * (L : ℝ) ^ 2 * (32 * u) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have h6 : Ac * (L : ℝ) ^ 2 * Ci ≤ Ac * Ci * (u * (L : ℝ) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hLu (mul_nonneg hAc.le hCi)
    linarith
  calc _ ≤ (Ci * (u * (L : ℝ) ^ 2) + Ac * (L : ℝ) ^ 2 * Ci) + Cst * (L : ℝ) ^ 2 * (s₂ - s₁) + 1 :=
        by linarith
    _ ≤ (Ci + Ac * Ci + 32 * Cst + 1) * (u * (L : ℝ) ^ 2) := by linarith

/-- (53.3) [eq:G108] from the conclusion of §52.5 for the four halved chord coordinates: the
second moment of the point compression `S_f = I + 2i√D G √D` in the torus distance. -/
theorem scatter_of_stopped {L : ℕ} [NeZero L] {E ε u B : ℝ} (hε : 0 < ε) (hu : 0 < u)
    {n : ℕ} (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (hk : k₀ < k₁)
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)) (hΦ : Measurable Φ)
    (hΦb : ∀ w x, 0 ≤ (Φ w).2 x) (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ))
    [∀ k, IsProbabilityMeasure (P k)] (S : Set (GridSpace (Site L) n fun _ => Site L → ℝ))
    (h : ∀ c : Fin 4, ∫ ω in S, ctEnergy (ctTwo 1 ε (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω)
      (ctNode 1 E ε (1 / u) g k₀ k₁ Φ ω n)) (ctChordCoord L c) ∂(gridMeasure P) ≤ B) :
    ∫ ω in S, ∑ x, ∑ y, (torusDist x y : ℝ) ^ 2 *
        ‖ctScat (torusHam L (ctHistPot 1 (1 / u) g k₀ k₁ Φ ω n))
          (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω) E ε
          (remVar (1 / u) (gridTime g n)) y x‖ ^ 2 ∂(gridMeasure P) ≤ 128 * B := by
  have hγ : 0 < 1 / u := one_div_pos.2 hu
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
    unfold gridMeasure
    infer_instance
  have hint : ∀ c : Fin 4, Integrable (fun ω => ctEnergy (ctTwo 1 ε
      (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω) (ctNode 1 E ε (1 / u) g k₀ k₁ Φ ω n))
      (ctChordCoord L c)) ((gridMeasure P).restrict S) := by
    intro c
    obtain ⟨hm, hb⟩ := nativeOut_energy_node 1 E ε (1 / u) one_pos hε hγ g k₀ k₁ hk hΦ hΦb
      (ctChordCoord L c) n
    refine Integrable.of_bound hm.aestronglyMeasurable (energy_Ef (ctChordCoord L c))
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]
    exact (hb ω).2
  have hpt : ∀ ω, ∑ x, ∑ y, (torusDist x y : ℝ) ^ 2 *
      ‖ctScat (torusHam L (ctHistPot 1 (1 / u) g k₀ k₁ Φ ω n))
        (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω) E ε
        (remVar (1 / u) (gridTime g n)) y x‖ ^ 2 ≤
      32 * ∑ c : Fin 4, ctEnergy (ctTwo 1 ε (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω)
        (ctNode 1 E ε (1 / u) g k₀ k₁ Φ ω n)) (ctChordCoord L c) := by
    intro ω
    have h1 := ctScat_chord_le 1 E ε (1 / u) (gridTime g n) (ctHistPot 1 (1 / u) g k₀ k₁ Φ ω n)
      (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω) one_pos hε hγ (fun x => hΦb _ x)
    rw [one_pow, div_one] at h1
    refine le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_) h1
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h2 := chordSq_ge_torusDist x y
    have h3 : (1 : ℝ) ≤ 16 / Real.pi ^ 2 := by
      rw [le_div_iff₀ (pow_pos Real.pi_pos 2)]
      nlinarith [Real.pi_pos, Real.pi_le_four]
    exact (le_mul_of_one_le_left (sq_nonneg _) h3).trans h2
  calc _ ≤ ∫ ω in S, 32 * ∑ c : Fin 4, ctEnergy (ctTwo 1 ε (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω)
        (ctNode 1 E ε (1 / u) g k₀ k₁ Φ ω n)) (ctChordCoord L c) ∂(gridMeasure P) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity)
          ((integrable_finsetSum _ fun c _ => hint c).const_mul _)
          (Filter.Eventually.of_forall hpt)
    _ = 32 * ∑ c : Fin 4, ∫ ω in S, ctEnergy (ctTwo 1 ε (ctHistStr 1 (1 / u) g k₀ k₁ Φ ω)
        (ctNode 1 E ε (1 / u) g k₀ k₁ Φ ω n)) (ctChordCoord L c) ∂(gridMeasure P) := by
        rw [integral_const_mul, integral_finsetSum _ fun c _ => hint c]
    _ ≤ 32 * ∑ _c : Fin 4, B := by gcongr with c; exact h c
    _ = 128 * B := by simp; ring

end AndersonEdge.Current
