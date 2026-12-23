module

public import Anderson2D.Evol.TypicalStop
public import Anderson2D.Evol.TypicalImproveSteps

/-!
# The improvement of the non-column tests of §13.6

The scalar and comparison tests of (13.24) improve to half their levels up to the common stop,
outside probability `𝔪^{−D_*}`, for every stopping index.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

set_option maxHeartbeats 1000000 in
/-- The improvement of the scalar and comparison tests of (13.24) (§13.6, after (13.24)), as
in `typ_improve`: the claim after (13.7) up to `τ' = min(τ, τ₁)`, the steps in the ball, and
the site maxima of the martingale and chaos parts of `ν̃` and `Z'`, each outside probability
`𝔪^{−D_*−1}`, give `typImproved` at every node `k ≤ min(τ', n)`. -/
private theorem typ_improve_main (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL DS CT aρ : ℝ, 4 ≤ CL → 0 < DS → 0 < CT → CT ≤ 7 → 19 ≤ aρ →
    ∃ δ₀ Ag : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let T₀ := m.im ^ δ
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ →
    (gridMeasure P).real {ω | ∃ k ≤ min (min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) n,
      ¬ typImproved E 𝔪 cg ρ m g ω k} ≤ 𝔪 ^ (-DS) := by
  intro CL DS CT aρ hCL hDS hCT0 hCT haρ
  obtain ⟨Ca, -, hcl⟩ := cl_comparison aE cg Cg haE hcg hCg
  obtain ⟨Cs, δcl, Agcl, 𝔪cl, hCs, hδcl, hclc⟩ :=
    hcl CL (DS + 1) CT aρ hCL (by linarith) hCT0 hCT haρ
  obtain ⟨Cb, Ab, 𝔪p, hCb, hAb, hpath⟩ :=
    typicalImproveSteps_pathwise aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Agb, 𝔪b, -, hballp⟩ := typicalImproveSteps_ballProb Cb Ab DS hCb hAb hDS
  obtain ⟨𝔪nm, hnm⟩ := typicalImproveSteps_nuMartProb aE cg Cg CL CT aρ DS haE hcg hCL hCT haρ hDS
  obtain ⟨Anc, 𝔪nc, -, hnc⟩ :=
    typicalImproveSteps_nuChaosProb aE cg Cg CL CT aρ DS haE hcg hCL hCT haρ hDS
  obtain ⟨𝔪zm, hzm⟩ := typicalImproveSteps_zMartProb aE cg Cg CL CT aρ DS haE hcg hCL hCT haρ hDS
  obtain ⟨Azc, 𝔪zc, -, hzc⟩ :=
    typicalImproveSteps_zChaosProb aE cg Cg CL CT aρ DS haE hcg hCL hCT haρ hDS
  obtain ⟨𝔪st, hstop⟩ := typStop_isStopIdx aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨1 / 100, max (max Agcl (2 * Ab + 6)) (max Agb (max Anc Azc)), by norm_num, ?_⟩
  intro δ hδ hδ1
  set cY : ℝ := min aE 1 / (4 * Real.pi) with hcY
  have hcY0 : 0 < cY := by
    have := lt_min haE one_pos
    positivity
  set t₀ : ℝ := min δcl (min 1 cg / (8 * Cs)) with ht₀
  have ht₀0 : 0 < t₀ := lt_min hδcl (by have := lt_min one_pos hcg; positivity)
  obtain ⟨Y₁, -, hY₁⟩ := typicalImproveSteps_eventually (show (-0.4 : ℝ) < 0 by norm_num) (2 / t₀)
  obtain ⟨Y₂, -, hY₂⟩ := typicalImproveSteps_eventually (show (-0.3 : ℝ) < 0 by norm_num)
    (8 / (t₀ ^ 2 * cY))
  obtain ⟨M₁, -, hM₁⟩ := typicalImproveSteps_eventuallyLog
    (show (-(1 / 3) : ℝ) < -(1 / 6) by norm_num) 1
  obtain ⟨M₂, -, hM₂⟩ := typicalImproveSteps_eventually (show (-(1 / 6) : ℝ) < 0 by norm_num)
    (8 / t₀ ^ 2)
  obtain ⟨𝔪y, h𝔪y2, hlarge⟩ := typicalImproveSteps_largeY aE haE (max Y₁ Y₂)
  refine ⟨max (max (max 𝔪cl 𝔪p) (max 𝔪b 𝔪nm)) (max (max 𝔪nc 𝔪zm)
    (max (max 𝔪zc 𝔪st) (max (max M₁ M₂) (max 𝔪y 7)))), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ P _ g hT hmesh ρ T₀ τ hτ
  have h𝔪cl : 𝔪cl ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) h𝔪
  have h𝔪p : 𝔪p ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) h𝔪
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) h𝔪
  have h𝔪nm : 𝔪nm ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) h𝔪
  have h𝔪nc : 𝔪nc ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) h𝔪
  have h𝔪zm : 𝔪zm ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) h𝔪
  have hR : max (max 𝔪zc 𝔪st) (max (max M₁ M₂) (max 𝔪y 7)) ≤ 𝔪 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  have h𝔪zc : 𝔪zc ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have h𝔪st : 𝔪st ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hM₁𝔪 : M₁ ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hR
  have hM₂𝔪 : M₂ ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hR
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hR
  have h𝔪7 : 7 ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hR
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hYY, hY1, -, hlogY, -⟩ := hlarge 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hYY₁ : Y₁ ≤ m.im := le_trans (le_max_left _ _) hYY
  have hYY₂ : Y₂ ≤ m.im := le_trans (le_max_right _ _) hYY
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hmesh' : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(max (max Agcl (2 * Ab + 6)) (max Agb (max Anc Azc))))
    := hmesh
  have hmono : ∀ a, a ≤ max (max Agcl (2 * Ab + 6)) (max Agb (max Anc Azc)) →
      g.mesh ≤ ((l : ℝ) ^ 2) ^ (-a) := fun a ha =>
    hmesh'.trans (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
  have hm1 : g.mesh ≤ 1 := (hmono (2 * Ab + 6) (le_trans (le_max_right _ _) (le_max_left _ _))).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  -- `T₀ = Y^δ`
  have hT1 : 1 ≤ T₀ := Real.one_le_rpow hY1 hδ.le
  have hTpow : ∀ k : ℕ, T₀ ^ k = m.im ^ (δ * k) := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
  have hT4 : T₀ ^ 4 ≤ m.im := by
    rw [hTpow]
    calc m.im ^ (δ * ((4 : ℕ) : ℝ)) ≤ m.im ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY1 (by push_cast; linarith)
      _ = m.im := Real.rpow_one _
  have hT2 : T₀ ^ 2 ≤ m.im ^ (0.02 : ℝ) := by
    rw [hTpow]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by push_cast; linarith)
  have hTlog : Real.log T₀ ≤ Real.log m.im / 100 := by
    have e : Real.log T₀ = δ * Real.log m.im := Real.log_rpow hY0 δ
    rw [e]
    have := Real.log_nonneg hY1
    nlinarith
  -- the common stop
  have hτ₁ : IsStopIdx (ι := Site l) 0 (fun ω => earlyStop (Ωs := Ωs) E 𝔪 cg ρ m g T₀ ω) :=
    (hstop 𝔪 h𝔪st l hl hlC E hE m hm hgap n Ωs g hT T₀ T₀ T₀ T₀ (m.im ^ (0.7 : ℝ))
      (m.im ^ (-0.44 : ℝ)) (m.im ^ (-0.4 : ℝ)) (m.im ^ (-1.3 : ℝ))).2
  have hτ' : IsStopIdx (ι := Site l) 0
      (fun ω => min (τ ω) (earlyStop (Ωs := Ωs) E 𝔪 cg ρ m g T₀ ω)) := by
    intro j
    have e : {ω : GridSpace (Site l) n Ωs | min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω) ≤ j} =
        {ω | τ ω ≤ j} ∪ {ω | earlyStop E 𝔪 cg ρ m g T₀ ω ≤ j} := by
      ext ω
      simp [min_le_iff]
    rw [e]
    exact (hτ j).union (hτ₁ j)
  have htests : ∀ ω j, j < min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω) →
      typTests E 𝔪 cg ρ m g T₀ T₀ T₀ (m.im ^ (0.7 : ℝ)) (m.im ^ (-0.44 : ℝ)) ω j :=
    fun ω j hj => (typStop_prefix E 𝔪 cg ρ m g T₀ T₀ T₀ T₀ (m.im ^ (0.7 : ℝ))
      (m.im ^ (-0.44 : ℝ)) (m.im ^ (-0.4 : ℝ)) (m.im ^ (-1.3 : ℝ)) ω).2.1 j
        (lt_of_lt_of_le hj (min_le_right _ _))
  have hints : ∀ ω, ∀ k ≤ min (min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) n,
      (comparisonInts E (1 / 𝔪) ρ m g ω k).1 ≤ m.im ^ (-0.4 : ℝ) ∧
        (comparisonInts E (1 / 𝔪) ρ m g ω k).2 ≤ m.im ^ (-1.3 : ℝ) :=
    fun ω k hk => (typStop_prefix E 𝔪 cg ρ m g T₀ T₀ T₀ T₀ (m.im ^ (0.7 : ℝ))
      (m.im ^ (-0.44 : ℝ)) (m.im ^ (-0.4 : ℝ)) (m.im ^ (-1.3 : ℝ)) ω).2.2 (by positivity)
        (by positivity) k (hk.trans (min_le_min (min_le_right _ _) le_rfl))
  -- the tolerance of the claim after (13.7)
  have hΔ : m.im ^ (-0.4 : ℝ) + Real.sqrt ((m.im ^ (-1.3 : ℝ) + 𝔪 ^ (-(1 / 3 : ℝ))) *
      Real.log 𝔪) ≤ t₀ := by
    have h1 := hY₁ m.im hYY₁
    rw [Real.rpow_zero] at h1
    have h1' : m.im ^ (-0.4 : ℝ) ≤ t₀ / 2 := by
      rw [div_mul_eq_mul_div, div_le_one ht₀0] at h1
      linarith
    have h2 := hY₂ m.im hYY₂
    rw [Real.rpow_zero] at h2
    have hl0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
    have h2' : m.im ^ (-1.3 : ℝ) * Real.log 𝔪 ≤ t₀ ^ 2 / 8 := by
      have e : m.im ^ (-1.3 : ℝ) * m.im = m.im ^ (-0.3 : ℝ) := by
        rw [← Real.rpow_add_one hY0.ne']; norm_num
      have h3 : m.im ^ (-1.3 : ℝ) * Real.log 𝔪 ≤ m.im ^ (-1.3 : ℝ) * (m.im / cY) :=
        mul_le_mul_of_nonneg_left hlogY (Real.rpow_nonneg hY0.le _)
      have h4 : m.im ^ (-1.3 : ℝ) * (m.im / cY) = m.im ^ (-0.3 : ℝ) / cY := by
        rw [← e]; ring
      have h5 : m.im ^ (-0.3 : ℝ) / cY ≤ t₀ ^ 2 / 8 := by
        rw [div_le_div_iff₀ hcY0 (by norm_num)]
        have h6 : 8 / (t₀ ^ 2 * cY) * m.im ^ (-0.3 : ℝ) * (t₀ ^ 2 * cY) =
            8 * m.im ^ (-0.3 : ℝ) := by
          field_simp
        have h7 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ t₀ ^ 2 * cY)
        nlinarith
      linarith
    have h3' : 𝔪 ^ (-(1 / 3 : ℝ)) * Real.log 𝔪 ≤ t₀ ^ 2 / 8 := by
      have h4 := hM₁ 𝔪 hM₁𝔪
      have h5 := hM₂ 𝔪 hM₂𝔪
      rw [Real.rpow_zero] at h5
      have h6 : 𝔪 ^ (-(1 / 6 : ℝ)) ≤ t₀ ^ 2 / 8 := by
        rw [div_mul_eq_mul_div, div_le_one (by positivity)] at h5
        linarith
      linarith
    have h7 : (m.im ^ (-1.3 : ℝ) + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪 ≤ (t₀ / 2) ^ 2 := by
      nlinarith
    have h8 : Real.sqrt ((m.im ^ (-1.3 : ℝ) + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪) ≤ t₀ / 2 := by
      rw [show t₀ / 2 = Real.sqrt ((t₀ / 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt h7
    linarith
  have hΔcl : m.im ^ (-0.4 : ℝ) + Real.sqrt ((m.im ^ (-1.3 : ℝ) + 𝔪 ^ (-(1 / 3 : ℝ))) *
      Real.log 𝔪) ≤ δcl := hΔ.trans (min_le_left _ _)
  have hCsΔ : Cs * (m.im ^ (-0.4 : ℝ) + Real.sqrt ((m.im ^ (-1.3 : ℝ) + 𝔪 ^ (-(1 / 3 : ℝ))) *
      Real.log 𝔪)) ≤ min 1 cg / 8 := by
    have h1 := hΔ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hΔ0 : 0 < Cs * (m.im ^ (-0.4 : ℝ) + Real.sqrt ((m.im ^ (-1.3 : ℝ) +
      𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪)) := by
    have := Real.sqrt_nonneg ((m.im ^ (-1.3 : ℝ) + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪)
    have := Real.rpow_pos_of_pos hY0 (-0.4 : ℝ)
    positivity
  -- the bad events
  have hB1 := hclc 𝔪 h𝔪cl l hl hlC E hE m hm hgap (m.im ^ (-0.4 : ℝ)) (m.im ^ (-1.3 : ℝ))
    (by positivity) (by positivity) hΔcl n Ωs P g hT
    (hmono Agcl (le_trans (le_max_left _ _) (le_max_left _ _)))
    (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) hτ' hints
  obtain ⟨hB2, hB3⟩ := hballp 𝔪 h𝔪b l hl n Ωs P g
    (hmono Agb (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hB4 := hnm 𝔪 h𝔪nm l hl hlC E hE m hm hgap hlow n Ωs P g hT hm1 ρ rfl T₀ hT1 hT4
    (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) hτ' htests
  have hB5 := hnc 𝔪 h𝔪nc l hl hlC E hE m hm hgap n Ωs P g hT
    (hmono Anc (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)))
    ρ rfl T₀ (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) hτ'
  have hB6 := hzm 𝔪 h𝔪zm l hl hlC E hE m hm hgap hlow n Ωs P g hT hm1 ρ rfl T₀ hT1 hT4 hT2
    (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) hτ' htests
  have hB7 := hzc 𝔪 h𝔪zc l hl hlC E hE m hm hgap n Ωs P g hT
    (hmono Azc (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)))
    ρ rfl T₀ (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) hτ'
  set S1 := {ω : GridSpace (Site l) n Ωs | ∃ k ≤ min (min (τ ω)
      (earlyStop E 𝔪 cg ρ m g T₀ ω)) n,
    let d := clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
      ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)
    let s := gridTime g k
    let Q := analyticQ d.G d.β
    (rootPath E (1 / 𝔪) ρ m g ω k).isNone ∨
      Cs * (m.im ^ (-0.4 : ℝ) + Real.sqrt ((m.im ^ (-1.3 : ℝ) + 𝔪 ^ (-(1 / 3 : ℝ))) *
        Real.log 𝔪)) < supNorm (fun x => d.ν x - m / (m.im : ℂ)) +
        opNorm (Q - refQ (analyticQ (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).G
          (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β) s) ∨
      ¬ (IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ Ca) ∨
      ¬ (LoewnerLe ((1 - Cs * (m.im ^ (-0.4 : ℝ) + Real.sqrt ((m.im ^ (-1.3 : ℝ) +
          𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪))) •
          refL (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).Lap
            ((clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
              (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m) s) d.Lap ∧
        LoewnerLe d.Lap ((1 + Cs * (m.im ^ (-0.4 : ℝ) + Real.sqrt ((m.im ^ (-1.3 : ℝ) +
          𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪))) •
          refL (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).Lap
            ((clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
              (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m) s))} with hS1
  have hB1' : (gridMeasure P).real S1 ≤ 𝔪 ^ (-(DS + 1)) := hB1
  set S2 := {ω : GridSpace (Site l) n Ωs | ∃ k : Fin n,
    1 / Cb * ((l : ℝ) ^ 2) ^ (-Ab) ≤ ‖gridX g (1 / 𝔪) ((k : ℕ) + 1) ω - gridX g (1 / 𝔪) k ω‖ +
      (g.time k.succ - g.time k.castSucc)} with hS2
  set S3 := {ω : GridSpace (Site l) n Ωs | ((l : ℝ) ^ 2) ^ (-Ab - 1) / Cb ≤
    ∑ j ∈ Finset.range n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3} with hS3
  set S4 := {ω : GridSpace (Site l) n Ωs | ∃ c : Site l × Bool, ∃ k ≤ n,
    m.im ^ (-0.3 : ℝ) / 16 ≤ |∑ j ∈ Finset.range k, Real.sqrt (g.stepVarN (1 / 𝔪) j) *
      ∑ y, typicalImproveSteps_nuLin E 𝔪 cg ρ m g
        (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) c j ω y * drawAt ω j y|} with hS4
  set S5 := {ω : GridSpace (Site l) n Ωs | ∃ c : Site l × Bool, ∃ k ≤ n,
    m.im ^ (-0.3 : ℝ) / 16 ≤ |∑ j ∈ Finset.range k, g.stepVarN (1 / 𝔪) j *
      (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
        (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) c j ω *ᵥ drawAt ω j) -
        (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
          (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) c j ω).trace)|} with hS5
  set S6 := {ω : GridSpace (Site l) n Ωs | ∃ i : Site l, ∃ k ≤ n,
    m.im ^ (-0.45 : ℝ) / 8 ≤ |∑ j ∈ Finset.range k, Real.sqrt (g.stepVarN (1 / 𝔪) j) *
      ∑ y, typicalImproveSteps_zLinS E 𝔪 cg ρ m g
        (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) i j ω y * drawAt ω j y|} with hS6
  set S7 := {ω : GridSpace (Site l) n Ωs | ∃ i : Site l, ∃ k ≤ n,
    m.im ^ (-0.45 : ℝ) / 8 ≤ |∑ j ∈ Finset.range k, g.stepVarN (1 / 𝔪) j *
      (drawAt ω j ⬝ᵥ (typicalImproveSteps_zQuadS E 𝔪 cg ρ m g
        (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) i j ω *ᵥ drawAt ω j) -
        (typicalImproveSteps_zQuadS E 𝔪 cg ρ m g
          (fun ω => min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) i j ω).trace)|} with hS7
  -- the pathwise inclusion
  have hsub : {ω | ∃ k ≤ min (min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) n,
      ¬ typImproved E 𝔪 cg ρ m g ω k} ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7 := by
    intro ω hω
    obtain ⟨k, hk, hbad⟩ := hω
    by_contra hout
    simp only [Set.mem_union, not_or] at hout
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hout
    have hgood : ∀ k' ≤ min (min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) n,
        comparisonStep_good E 𝔪 cg ρ m g ω k' := by
      intro k' hk'
      by_contra hng
      apply h1
      refine ⟨k', hk', ?_⟩
      by_contra hc
      simp only [not_or, not_lt, not_not] at hc
      obtain ⟨hc1, hc2, -, hc4⟩ := hc
      have hsome : (rootPath E (1 / 𝔪) ρ m g ω k').isSome = true := by
        cases hr : rootPath E (1 / 𝔪) ρ m g ω k' with
        | none =>
          rw [hr] at hc1
          exact absurd rfl hc1
        | some _ => rfl
      exact hng (typicalImproveSteps_good E 𝔪 cg ρ m g ω k' hΔ0 hCsΔ hsome hc2 hc4.1 hc4.2)
    apply hbad
    refine hpath 𝔪 h𝔪p l hl hlC E hE m hm hgap hlow n Ωs g hT
      (hmono (2 * Ab + 6) (le_trans (le_max_right _ _) (le_max_left _ _))) ρ rfl T₀ hT1 hT4 hT2
      hTlog τ ω k hk (hgood 0 (Nat.zero_le _)) (hgood k hk) ?_ ?_ ?_ ?_ ?_ ?_
    · intro j
      by_contra hj
      exact h2 ⟨j, not_lt.mp hj⟩
    · by_contra hj
      exact h3 (not_lt.mp hj)
    · intro c
      by_contra hj
      exact h4 ⟨c, k, le_trans hk (min_le_right _ _), not_lt.mp hj⟩
    · intro c
      by_contra hj
      exact h5 ⟨c, k, le_trans hk (min_le_right _ _), not_lt.mp hj⟩
    · intro i k' hk'
      by_contra hj
      exact h6 ⟨i, k', le_trans hk' (le_trans hk (min_le_right _ _)), not_lt.mp hj⟩
    · intro i k' hk'
      by_contra hj
      exact h7 ⟨i, k', le_trans hk' (le_trans hk (min_le_right _ _)), not_lt.mp hj⟩
  -- the union bound
  have hunion : (gridMeasure P).real (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7) ≤
      (gridMeasure P).real S1 + (gridMeasure P).real S2 + (gridMeasure P).real S3 +
        (gridMeasure P).real S4 + (gridMeasure P).real S5 + (gridMeasure P).real S6 +
          (gridMeasure P).real S7 := by
    have u6 := measureReal_union_le (μ := gridMeasure P) (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6) S7
    have u5 := measureReal_union_le (μ := gridMeasure P) (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) S6
    have u4 := measureReal_union_le (μ := gridMeasure P) (S1 ∪ S2 ∪ S3 ∪ S4) S5
    have u3 := measureReal_union_le (μ := gridMeasure P) (S1 ∪ S2 ∪ S3) S4
    have u2 := measureReal_union_le (μ := gridMeasure P) (S1 ∪ S2) S3
    have u1 := measureReal_union_le (μ := gridMeasure P) S1 S2
    linarith
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have h7m : 7 * 𝔪 ^ (-(DS + 1)) ≤ 𝔪 ^ (-DS) := by
    have e : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) * 𝔪⁻¹ := by
      rw [show -(DS + 1) = -DS + (-1) by ring, Real.rpow_add h𝔪0, Real.rpow_neg_one]
    rw [e]
    have h1 : 7 * 𝔪⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h𝔪0]; exact h𝔪7
    have h2 := Real.rpow_pos_of_pos h𝔪0 (-DS)
    nlinarith
  calc (gridMeasure P).real {ω | ∃ k ≤ min (min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) n,
        ¬ typImproved E 𝔪 cg ρ m g ω k}
      ≤ (gridMeasure P).real (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7) := measureReal_mono hsub
    _ ≤ _ := hunion
    _ ≤ 7 * 𝔪 ^ (-(DS + 1)) := by linarith
    _ ≤ 𝔪 ^ (-DS) := h7m

/-- The scalar and comparison tests of (13.24) improve (§13.6): in the window and
the low ratio, with `T₀ = Y^δ` for small `δ`, for every stopping index `τ`, outside
probability `𝔪^{−D_*}` every node `k ≤ min(τ, τ₁, n)` is good, has `‖ν̃ − m‖_∞ ≤ Y^{.7}/2`,
`Z'_i ≤ Y^{−.44}/2`, and both sums of (13.7) over the nodes `j ≤ k` within
half their tolerances. -/
theorem typ_improve (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL DS CT aρ : ℝ, 4 ≤ CL → 0 < DS → 0 < CT → CT ≤ 7 → 19 ≤ aρ →
    ∃ δ₀ Ag : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let T₀ := m.im ^ δ
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ →
    (gridMeasure P).real {ω | ∃ k ≤ min (min (τ ω) (earlyStop E 𝔪 cg ρ m g T₀ ω)) n,
      ¬ typImproved E 𝔪 cg ρ m g ω k} ≤ 𝔪 ^ (-DS) :=
  typ_improve_main aE cg Cg haE hcg hCg

end Anderson2D.Evol
