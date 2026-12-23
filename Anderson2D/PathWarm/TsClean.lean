module

public import Anderson2D.PathWarm.TsCompare
public import Anderson2D.PathWarm.TsWidthTrials
public import Anderson2D.PathWarm.TsSpatial
public import Anderson2D.PathWarm.TsSmoothSplit
public import Anderson2D.PathWarm.TsSmoothPrim
public import Anderson2D.PathWarm.TsSmoothStart
public import Anderson2D.PathWarm.TsRow
public import Anderson2D.PathWarm.Free

/-!
# Proposition 15

The first proposal through the clean start, Proposition 15 [ts:clean].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- (13.5) [cl:smooth] and the primitive tests on `[s₀/2, s₀]` at `γ = 1/𝔪`: outside
probability `𝔪^{−D_*}`, before the stop of §19.2, the start tests hold, the split (13.5) holds
with `‖𝒯‖ ≤ C_a` at every node in `[s₀/2, s₀]`, and the primitive tests of §13.9 hold at
tolerance `𝔟^{−d/100}` on every window there, for every `C_a ≥ C_t`. -/
theorem ts_smooth (κ c C : ℝ) (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C) :
    ∃ Ct : ℝ, 0 < Ct ∧ ∀ CL DS Ab aρ : ℝ, 7 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∀ jmax : ℕ,
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsFree L 𝔪 𝔟 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    ∀ Ca : ℝ, Ct ≤ Ca →
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | n < tsNodeStop true E 𝔪 𝔟 c ρ m g ω ∧
      ¬ (ω ∈ startTests E 𝔪 𝔟 ρ jmax m g ∧
        (∀ k : ℕ, k ≤ n → dExp * Real.log 𝔟 / 2 ≤ gridTime g k →
          SmoothSplit (tsDk E 𝔪 ρ m g ω k) Ca (𝔟 ^ (-((1e-10 : ℝ) / 4000)))) ∧
        ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n → dExp * Real.log 𝔟 / 2 ≤ gridTime g k₁ →
          LatePrimTests E (1 / 𝔪) ρ (𝔟 ^ (-((1e-10 : ℝ) / 100))) m g ω k₁ k₂)} ≤
      𝔪 ^ (-DS) := by
  obtain ⟨Ct, hCt, hsplit⟩ := tsSmoothSplit_prob κ c C hκ hc hC
  refine ⟨Ct, hCt, ?_⟩
  intro CL DS Ab aρ hCL hDS hAb haρ jmax
  have hDS1 : 0 < DS + 1 := by linarith
  obtain ⟨Ag₁, 𝔪₁, h1⟩ := hsplit CL (DS + 1) Ab aρ hCL hDS1 hAb haρ
  obtain ⟨Ag₂, 𝔪₂, h2⟩ := tsSmoothPrim_prob κ c C hκ hc hC CL (DS + 1) Ab aρ hCL hDS1 hAb haρ
  obtain ⟨Ag₃, 𝔪₃, h3⟩ :=
    tsSmoothStart_prob κ c C hκ hc hC CL (DS + 1) Ab aρ hCL hDS1 hAb haρ jmax
  refine ⟨max (max Ag₁ Ag₂) Ag₃, max (max 𝔪₁ 𝔪₂) (max 𝔪₃ 3), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L _ hL hL7 hLC E hE m hm hTF n Ωs _ P _ g hT hmesh ρ Ca hCa
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨h1𝔪, h2𝔪⟩, h3𝔪, hm3⟩ := h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV : (1 : ℝ) ≤ (L : ℝ) ^ 2 := tsEvent_V1
  have hmo : ∀ A : ℝ, A ≤ max (max Ag₁ Ag₂) Ag₃ → g.MeshCond ((L : ℝ) ^ 2) A :=
    fun A hA => le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV (neg_le_neg hA))
  have e1 := h1 𝔪 𝔟 h1𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L hL hL7 hLC E hE m hm hTF n Ωs P g hT
    (hmo _ ((le_max_left _ _).trans (le_max_left _ _))) Ca hCa
  have e2 := h2 𝔪 𝔟 h2𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L hL hL7 hLC E hE m hm hTF n Ωs P g hT
    (hmo _ ((le_max_right _ _).trans (le_max_left _ _)))
  have e3 := h3 𝔪 𝔟 h3𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L hL hL7 hLC E hE m hm hTF n Ωs P g hT
    (hmo _ (le_max_right _ _))
  have hG : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure; infer_instance
  have hpow : 3 * 𝔪 ^ (-(DS + 1)) ≤ 𝔪 ^ (-DS) := by
    have e : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) * 𝔪⁻¹ := by
      rw [show -(DS + 1) = -DS + (-1) by ring, Real.rpow_add h𝔪0, Real.rpow_neg_one]
    have hinv : 3 * 𝔪⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h𝔪0]
      exact hm3
    rw [e]
    nlinarith [Real.rpow_nonneg h𝔪0.le (-DS)]
  -- the union bound over the three failure events
  have key : ∀ (F F1 F2 F3 : Set (GridSpace (Site L) n Ωs)) (x : ℝ),
      (gridMeasure P).real F1 ≤ x → (gridMeasure P).real F2 ≤ x →
      (gridMeasure P).real F3 ≤ x → F ⊆ F1 ∪ F2 ∪ F3 → (gridMeasure P).real F ≤ 3 * x := by
    intro F F1 F2 F3 x f1 f2 f3 hF
    have hF' : (gridMeasure P).real F ≤ (gridMeasure P).real (F1 ∪ F2 ∪ F3) :=
      measureReal_mono hF
    linarith [measureReal_union_le (μ := gridMeasure P) (F1 ∪ F2) F3,
      measureReal_union_le (μ := gridMeasure P) F1 F2]
  refine (key _ _ _ _ _ e3 e1 e2 ?_).trans hpow
  rintro ω ⟨hstop, hbad⟩
  by_contra hcon
  simp only [Set.mem_union, not_or] at hcon
  obtain ⟨⟨f3, f1⟩, f2⟩ := hcon
  exact hbad ⟨not_not.mp fun h => f3 ⟨hstop, h⟩, not_not.mp fun h => f1 ⟨hstop, h⟩,
    not_not.mp fun h => f2 ⟨hstop, h⟩⟩

/-- Proposition 15 [ts:clean] at `γ = 1/𝔪`: on the window (19.1) [ts:range] the free root
satisfies (19.2) and (19.3) at every trial size, and the successful first proposal on a grid
ending at `s₀ = d log 𝔟` has probability at least `1 − 𝔪^{−D_*}`, uniformly in `E`. -/
theorem ts_clean (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) :
    ∃ c C Ca ϑ : ℝ, 0 < c ∧ 0 < C ∧ 0 < Ca ∧ 0 < ϑ ∧
    ∀ CL DS Ab aρ aS bS CF : ℝ, 7 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ → 0 < aS → 0 < bS →
    bS ≤ 1 → 0 < CF → ∀ jmax : ℕ,
    ∃ Csp Ag 𝔪₀ : ℝ, 0 < Csp ∧
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m →
    TsFree L 𝔪 𝔟 E m c C ∧
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    ∀ Fam : Finset (Site L → ℝ), (∀ F ∈ Fam, LipOne F) →
    distFam (l := L) ⊆ (Fam : Set (Site L → ℝ)) → (Fam.card : ℝ) ≤ (L : ℝ) ^ CF →
    1 - 𝔪 ^ (-DS) ≤ (gridMeasure P).real
      (TsGood (l := L) (Ωs := Ωs) E 𝔪 𝔟 (((L : ℝ) ^ 2) ^ (-aρ)) Ca ϑ aS bS Csp jmax m g
        (Fam : Set (Site L → ℝ))) := by
  obtain ⟨c, C, hc, hC, hfree⟩ := ts_free κ hκ
  obtain ⟨Ca₁, hCa₁, hcmp⟩ := ts_compare κ c C hκ hc hC
  obtain ⟨Ct, -, hsm⟩ := ts_smooth κ c C hκ hc hC
  obtain ⟨Cw, -, hwd⟩ := ts_width κ c C hκ hc hC
  have hCa0 : 0 < max Ca₁ (max Ct Cw) := lt_of_lt_of_le hCa₁ (le_max_left _ _)
  refine ⟨c, C, max Ca₁ (max Ct Cw), dExp / 150, hc, hC, hCa0, by norm_num [dExp], ?_⟩
  intro CL DS Ab aρ aS bS CF hCL hDS hAb haρ haS hbS hbS1 _ jmax
  obtain ⟨Csp, hCsp, hsp⟩ := ts_spatial κ c C aS bS hκ hc hC haS ⟨hbS, hbS1⟩
  obtain ⟨𝔪s, hsp'⟩ := hsp CL Ab hCL hAb
  obtain ⟨jstar, hrow⟩ := ts_row κ c C hκ hc hC CL Ab aρ hCL hAb haρ
  obtain ⟨Agr, 𝔪r, hrow'⟩ :=
    hrow (max Ca₁ (max Ct Cw)) hCa0 (max jmax jstar) (le_max_right _ _)
  have hDS1 : 0 < DS + 1 := by linarith
  obtain ⟨𝔪f, hf⟩ := hfree CL Ab hCL hAb
  obtain ⟨Ag₁, 𝔪₁, h1⟩ := hcmp CL (DS + 1) Ab aρ hCL hDS1 hAb haρ
  obtain ⟨Ag₂, 𝔪₂, h2⟩ := hsm CL (DS + 1) Ab aρ hCL hDS1 hAb haρ (max jmax jstar)
  obtain ⟨Ag₃, 𝔪₃, h3⟩ :=
    tsClean_prob κ c C hκ hc hC CL (DS + 1) Ab aρ hCL hDS1 hAb haρ (max jmax jstar)
  obtain ⟨Ag₄, 𝔪₄, h4⟩ := hwd CL (DS + 1) Ab aρ hCL hDS1 hAb haρ
  refine ⟨Csp, max (max (max Ag₁ Ag₂) (max Ag₃ Ag₄)) Agr,
    max (max (max 𝔪₁ 𝔪₂) (max 𝔪₃ 𝔪₄)) (max (max 𝔪r 𝔪s) (max 𝔪f 4)), hCsp, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L _ hL hL7 hLC E hE m hm
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨h1𝔪, h2𝔪⟩, h3𝔪, h4𝔪⟩, ⟨hr𝔪, hs𝔪⟩, hf𝔪, hm4⟩ := h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hTF : TsFree L 𝔪 𝔟 E m c C :=
    (hf 𝔪 𝔟 hf𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L hL hL7 hLC E hE).2 m hm
  refine ⟨hTF, ?_⟩
  intro n Ωs _ P _ g hT hmesh Fam hLip _ _
  have hV : (1 : ℝ) ≤ (L : ℝ) ^ 2 := tsEvent_V1
  have hmo : ∀ A : ℝ, A ≤ max (max (max Ag₁ Ag₂) (max Ag₃ Ag₄)) Agr →
      g.MeshCond ((L : ℝ) ^ 2) A :=
    fun A hA => le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV (neg_le_neg hA))
  have e1 := h1 𝔪 𝔟 h1𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L hL hL7 hLC E hE m hm hTF n Ωs P g hT
    (hmo _ (by simp only [le_max_iff, le_refl, true_or])) (max Ca₁ (max Ct Cw)) (le_max_left _ _)
  have e2 := h2 𝔪 𝔟 h2𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L hL hL7 hLC E hE m hm hTF n Ωs P g hT
    (hmo _ (by simp only [le_max_iff, le_refl, true_or, or_true]))
    (max Ca₁ (max Ct Cw)) ((le_max_left _ _).trans (le_max_right _ _))
  have e3 := h3 𝔪 𝔟 h3𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L hL hL7 hLC E hE m hm hTF n Ωs P g hT
    (hmo _ (by simp only [le_max_iff, le_refl, true_or, or_true]))
  have e4 := h4 𝔪 𝔟 h4𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L hL hL7 hLC E hE m hm hTF n Ωs P g hT
    (hmo _ (by simp only [le_max_iff, le_refl, true_or, or_true]))
    (max Ca₁ (max Ct Cw)) ((le_max_right _ _).trans (le_max_right _ _))
  have hrw := hrow' 𝔪 𝔟 hr𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L hL hL7 hLC E hE m hm hTF n Ωs g hT
    (hmo _ (by simp only [le_max_iff, le_refl, or_true]))
  have hsp2 := hsp' 𝔪 𝔟 hs𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L hL hL7 hLC E hE m hm hTF
  have hG : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure; infer_instance
  -- the union bound over the four failure events
  have key : ∀ (F1 F2 F3 F4 G : Set (GridSpace (Site L) n Ωs)) (x : ℝ),
      (gridMeasure P).real F1 ≤ x → (gridMeasure P).real F2 ≤ x →
      (gridMeasure P).real F3 ≤ x → (gridMeasure P).real F4 ≤ x →
      (∀ ω, ω ∉ F1 → ω ∉ F2 → ω ∉ F3 → ω ∉ F4 → ω ∈ G) →
      1 - 4 * x ≤ (gridMeasure P).real G := by
    intro F1 F2 F3 F4 G x f1 f2 f3 f4 hGs
    have hsub : Gᶜ ⊆ F1 ∪ F2 ∪ F3 ∪ F4 := by
      intro ω hω
      by_contra h
      simp only [Set.mem_union, not_or] at h
      exact hω (hGs ω h.1.1.1 h.1.1.2 h.1.2 h.2)
    have hu : (gridMeasure P).real (Set.univ : Set (GridSpace (Site L) n Ωs)) ≤
        (gridMeasure P).real G + (gridMeasure P).real Gᶜ := by
      rw [← Set.union_compl_self G]
      exact measureReal_union_le _ _
    have hcu : (gridMeasure P).real Gᶜ ≤ (gridMeasure P).real (F1 ∪ F2 ∪ F3 ∪ F4) :=
      measureReal_mono hsub
    rw [probReal_univ] at hu
    linarith [measureReal_union_le (μ := gridMeasure P) (F1 ∪ F2 ∪ F3) F4,
      measureReal_union_le (μ := gridMeasure P) (F1 ∪ F2) F3,
      measureReal_union_le (μ := gridMeasure P) F1 F2]
  have hpow : 4 * 𝔪 ^ (-(DS + 1)) ≤ 𝔪 ^ (-DS) := by
    have e : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) * 𝔪⁻¹ := by
      rw [show -(DS + 1) = -DS + (-1) by ring, Real.rpow_add h𝔪0, Real.rpow_neg_one]
    have hinv : 4 * 𝔪⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h𝔪0]
      exact hm4
    rw [e]
    nlinarith [Real.rpow_nonneg h𝔪0.le (-DS)]
  refine le_trans (by linarith) (key _ _ _ _ _ _ e1 e2 e3 e4 ?_)
  -- the success event outside the four failure events
  intro ω f1 f2 f3 f4
  simp only [Set.mem_ofPred_eq] at f1 f2 f3 f4
  rw [not_or, not_le, not_exists] at f1
  obtain ⟨hstop, hflow⟩ := f1
  have hflow' : ∀ k : ℕ, k ≤ n → TsFlowAt (tsDk E 𝔪 (((L : ℝ) ^ 2) ^ (-aρ)) m g ω k)
      (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) m (gridTime g k) 𝔪 𝔟
      (max Ca₁ (max Ct Cw)) (bSum g (tsDk E 𝔪 (((L : ℝ) ^ 2) ^ (-aρ)) m g ω) k) :=
    fun k hk => by
      by_contra hbad
      exact hflow k ⟨hk, hbad⟩
  have hX2 := not_not.mp (not_and.mp f2 hstop)
  have hX3 := not_not.mp (not_and.mp f3 hstop)
  have hX4 := not_not.mp (not_and.mp f4 hstop)
  have hnode := ((tsNodeStop_isStopIdx true E 𝔪 𝔟 c (((L : ℝ) ^ 2) ^ (-aρ)) m g).2 ω).1
  have hrow1 := hrw ω hstop hflow' hX2.1 hX2.2.1 hX2.2.2 hX3 1 le_rfl
  have htime : gridTime g n = dExp * Real.log 𝔟 := by
    rw [← hT]
    simp only [gridTime, min_self]
    rfl
  have htime0 : 0 ≤ gridTime g n := by
    unfold gridTime
    rw [← g.time_zero]
    exact g.strictMono.monotone (Fin.zero_le _)
  have hspat := hsp2 (gridX g (1 / 𝔪) n ω, gridTime g n)
    ((rootPath E (1 / 𝔪) (((L : ℝ) ^ 2) ^ (-aρ)) m g ω n).getD 0) htime0 htime.le
    (hnode n hstop).2.1 (Fam : Set (Site L → ℝ)) (fun F hF => hLip F (Finset.mem_coe.mp hF))
    Csp le_rfl
  simp only [TsGood, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨startTests_mono E 𝔪 𝔟 _ (le_max_left jmax jstar) m g hX2.1,
    fun k hk => ⟨(hnode k (lt_of_le_of_lt hk hstop)).1, hflow' k hk⟩, hX2.2.1, hX2.2.2,
    ⟨fun x => ?_, hX4⟩, hspat⟩
  have h1row := hrow1 x
  rwa [pow_one] at h1row

end Anderson2D.PathWarm
