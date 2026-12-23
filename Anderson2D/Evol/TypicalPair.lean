module

public import Anderson2D.Evol.TypicalPairSteps

/-!
# The typical pair (13.28) of §13.6

The expected maxima over the reached nodes of the pair quantities `‖p_o w_x‖²_{2,μ}` and
`‖p_o(𝖠 − A_*)p_x‖²_{HS}` for the coefficients stopped at a translation-invariant stop.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

/-- (13.28) for the stopped solution: in the frame of (13.27), for
every pair `o, x` (also `o = x`), the maxima over the reached nodes `k ≤ k₀` of
`‖p_o w_x‖²_{2,μ}` and of `‖p_o(𝖠 − A_*)p_x‖²_{HS}` have expected sum at most
`C(1 + T₀^{C'}Y^{−1/2}(1 + log T₀)²)`. -/
theorem typ_pair (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL CT aρ : ℝ, 4 ≤ CL → 0 < CT → CT ≤ 7 → 19 ≤ aρ →
    ∃ C C' δ₀ Ar₀ Ag : ℝ, 0 < C ∧ 0 ≤ C' ∧ 0 < δ₀ ∧ 0 ≤ Ar₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let T₀ := m.im ^ δ
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ → (∀ a ω, τ (siteShift a ω) = τ ω) →
    ∀ Ar : ℝ, Ar₀ ≤ Ar → ∀ k₀ ≤ nodeT0 g T₀, ∀ o x : Site l,
    let r := ((l : ℝ) ^ 2) ^ (-Ar)
    let f := fun ω => typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ k₀ (fun ω k =>
        muNorm l z.im 2 (fun j => (colProfile l z o j : ℂ) *
          wCol l z (typData E 𝔪 ρ m g ω k).G x j) ^ 2) ω +
      typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ k₀ (fun ω k => typHS E 𝔪 ρ m g ω k o x) ω
    Integrable f (gridMeasure P) ∧ ∫ ω, f ω ∂(gridMeasure P) ≤
      C * (1 + T₀ ^ C' * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log T₀) ^ 2) := by
  intro CL CT aρ hCL hCT0 hCT haρ
  obtain ⟨C₁, C₁', δ₁, Ar₁, Ag₁, hC₁, hC₁', hδ₁, hAr₁, hAg₁, h₁⟩ :=
    typicalPairSteps_col aE cg Cg haE hcg hCg CL CT aρ hCL hCT0 hCT haρ
  obtain ⟨C₂, C₂', δ₂, Ar₂, Ag₂, hC₂, hC₂', hδ₂, hAr₂, hAg₂, h₂⟩ :=
    typicalPairSteps_hs aE cg Cg haE hcg hCg CL CT aρ hCL hCT0 hCT haρ
  obtain ⟨𝔪y, hYw⟩ := typicalPairSteps_im aE haE
  refine ⟨C₁ + C₂, max C₁' C₂', min δ₁ δ₂, max Ar₁ Ar₂, max Ag₁ Ag₂, by linarith,
    le_max_of_le_left hC₁', lt_min hδ₁ hδ₂, le_max_of_le_left hAr₁, fun δ hδ hδ₀ => ?_⟩
  obtain ⟨𝔪a, ha⟩ := h₁ δ hδ (hδ₀.trans (min_le_left _ _))
  obtain ⟨𝔪b, hb⟩ := h₂ δ hδ (hδ₀.trans (min_le_right _ _))
  refine ⟨max (max 𝔪a 𝔪b) 𝔪y, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ P _ g hT hmesh ρ T₀ τ hτ hτs Ar hAr
    k₀ hk₀ o x r f
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨h𝔪a, h𝔪b⟩, h𝔪y⟩ := h𝔪
  obtain ⟨hY1, -⟩ := hYw 𝔪 h𝔪y l hl E hE m hm
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hmesh₁ : g.MeshCond ((l : ℝ) ^ 2) Ag₁ :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _)))
  have hmesh₂ : g.MeshCond ((l : ℝ) ^ 2) Ag₂ :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_right _ _)))
  obtain ⟨hi₁, hle₁⟩ := ha 𝔪 h𝔪a l hl hlC E hE m hm hgap hlow n Ωs P g hT hmesh₁ τ hτ hτs Ar
    ((le_max_left _ _).trans hAr) k₀ hk₀ o x
  obtain ⟨hi₂, hle₂⟩ := hb 𝔪 h𝔪b l hl hlC E hE m hm hgap hlow n Ωs P g hT hmesh₂ τ hτ hτs Ar
    ((le_max_right _ _).trans hAr) k₀ hk₀ o x
  refine ⟨hi₁.add hi₂, ?_⟩
  have e : ∫ ω, f ω ∂(gridMeasure P) = ∫ ω, typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ k₀ (fun ω k =>
        muNorm l z.im 2 (fun j => (colProfile l z o j : ℂ) *
          wCol l z (typData E 𝔪 ρ m g ω k).G x j) ^ 2) ω ∂(gridMeasure P) +
      ∫ ω, typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ k₀ (fun ω k => typHS E 𝔪 ρ m g ω k o x) ω
        ∂(gridMeasure P) := integral_add hi₁ hi₂
  rw [e]
  have hT₀1 : 1 ≤ T₀ := Real.one_le_rpow hY1 hδ.le
  have hX0 : 0 ≤ m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log T₀) ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)
  have h1 : T₀ ^ C₁' ≤ T₀ ^ max C₁' C₂' :=
    Real.rpow_le_rpow_of_exponent_le hT₀1 (le_max_left _ _)
  have h2 : T₀ ^ C₂' ≤ T₀ ^ max C₁' C₂' :=
    Real.rpow_le_rpow_of_exponent_le hT₀1 (le_max_right _ _)
  have h3 : C₁ * (1 + T₀ ^ C₁' * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log T₀) ^ 2) ≤
      C₁ * (1 + T₀ ^ max C₁' C₂' * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log T₀) ^ 2) := by
    have := mul_le_mul_of_nonneg_right h1 hX0
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    linarith
  have h4 : C₂ * (1 + T₀ ^ C₂' * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log T₀) ^ 2) ≤
      C₂ * (1 + T₀ ^ max C₁' C₂' * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log T₀) ^ 2) := by
    have := mul_le_mul_of_nonneg_right h2 hX0
    refine mul_le_mul_of_nonneg_left ?_ hC₂.le
    linarith
  have hle₁' := hle₁
  have hle₂' := hle₂
  linarith

end Anderson2D.Evol
