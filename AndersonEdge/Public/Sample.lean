module

public import AndersonEdge.Cond.Inward
public import AndersonEdge.Cond.Narrow
public import AndersonEdge.Cond.Sample

/-!
# The windows of the public statements for the conditional sample mean

The intervals of Theorem 1 [th:scales] (i), (ii) and of Theorem 2 [th:law] are windows of
§70 [conditional], with thresholds chosen before the mesh, the edge, the interval and the side.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- (2.9) [eq:C] of Theorem 2 [th:law] for the conditional sample mean, with a density `ρ` and a
family `P` of laws of the radius. -/
def CondLaw (ρ : ℝ → ℝ) (P : ℝ → ProbabilityMeasure (Set.Ioi (0 : ℝ))) : Prop :=
  ∃ b₀ η L₀ : ℝ, 0 < b₀ ∧ 0 < η ∧ 1 < L₀ ∧ ∀ lam : ℝ, 0 < lam → ∀ sg, IsEdgeSign sg →
    ∀ (l : ℕ) [NeZero l], L₀ ≤ min lam⁻¹ (l * lam) → ∀ I : Set ℝ, I.OrdConnected →
    0 < volume I → volume I ≤ 2 →
    I ⊆ Set.Icc (-(b₀ * Real.log (min lam⁻¹ (l * lam)))) (b₀ * Real.log (min lam⁻¹ (l * lam))) →
    ∀ φ : ℝ → ℝ, (∀ x, |φ x| ≤ 1) → LipschitzWith 1 φ →
      |condMean l (invDisorder lam) (branchSet sg lam I) (fun r => φ (lam * r)) -
        (∫ v in I, ρ v * ∫ x, φ x ∂(P v : Measure (Set.Ioi (0 : ℝ)))) / ∫ v in I, ρ v| ≤
        (min lam⁻¹ (l * lam)) ^ (-η)

/-- The inputs of §70 [conditional] at the two periods for all centers, with
Propositions 15 [pr:lower] and 16 [pr:upper]. -/
theorem sample_full (hLo : LowerStmt) (hUp : UpperStmt) (hL : LastTest) (hG : GrowTest) :
    ∃ h₀ d₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 / 20 ∧ 0 < d₀ ∧ SampleStmt (SampleRange h₀ d₀) := by
  obtain ⟨h₀, d₀, k1, k2, k3, H⟩ := base_full hLo hUp hL hG
  exact ⟨h₀, d₀, k1, k2, k3, sampleStmt_of_base (fun h u hr => ⟨hr.pos, hr.le.trans k2⟩) H⟩

/-- The inputs of §70 [conditional] at the two periods on the logarithmic strip of
Theorem 2 [th:law], from the periodic tests alone. -/
theorem sample_strip (hL : LastTest) (hG : GrowTest) : ∃ b : ℝ, 0 < b ∧ SampleStmt fun h u =>
      0 < h ∧ h ≤ 1 / 20 ∧ |u| + 3 ≤ b * Real.log (1 / h) := by
  obtain ⟨b, k1, H⟩ := base_narrow hL hG
  exact ⟨b, k1, sampleStmt_of_base (fun h u hr => ⟨hr.1, hr.2.1⟩) H⟩

/-- The intervals of Theorem 2 [th:law] for the conditional sample mean are windows of
§70 [conditional]. -/
theorem window_log {b : ℝ} (hb : 0 < b) (HS : SampleStmt fun h u =>
      0 < h ∧ h ≤ 1 / 20 ∧ |u| + 3 ≤ b * Real.log (1 / h)) {β D : ℝ} (hβ : 0 < β)
    (hβ1 : β ≤ 1) : ∃ b₀ L₀ : ℝ, 0 < b₀ ∧ 1 < L₀ ∧ ∀ lam : ℝ, 0 < lam → ∀ sg, IsEdgeSign sg →
      ∀ (l : ℕ) [NeZero l], L₀ ≤ min lam⁻¹ (l * lam) → ∀ I : Set ℝ, I.OrdConnected →
      0 < volume I → volume I ≤ 2 →
      I ⊆ Set.Icc (-(b₀ * Real.log (min lam⁻¹ (l * lam)))) (b₀ * Real.log (min lam⁻¹ (l * lam))) →
      ∃ u w : ℝ, SampleWindow β D sg lam u w I l := by
  obtain ⟨C₀, hC, HS⟩ := HS β D (β / 100) hβ hβ1 (by positivity)
  set b₀ := min (b / 2) (1 / (2 * C₀)) with hb₀
  have hC0 : 0 < C₀ := by linarith
  have hb0 : 0 < b₀ := by positivity
  set E := max (4 * C₀) (max (8 / b) 20) with hE
  have q1 : 4 * C₀ ≤ E := le_max_left _ _
  have q2 : 8 / b ≤ E := (le_max_left _ _).trans (le_max_right _ _)
  have q3 : 20 ≤ E := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨b₀, Real.exp E, hb0, Real.one_lt_exp_iff.2 (by linarith), ?_⟩
  intro lam hlam sg hsg l _ hL I hI h0 h2 hIs
  set L := min lam⁻¹ (l * lam) with hLdef
  have hLp : 0 < L := (Real.exp_pos _).trans_le hL
  have hlog : E ≤ Real.log L := (Real.le_log_iff_exp_le hLp).2 hL
  obtain ⟨u, w, hw, hv, hin, hIw⟩ :=
    window_center hI h0 (ne_top_of_le_ne_top ENNReal.ofNat_ne_top h2)
  have hw2 : w ≤ 2 := by
    rw [hv] at h2
    exact (ENNReal.ofReal_le_ofNat).1 h2
  have hlog0 : 0 ≤ Real.log L := by linarith
  have hu : |u| ≤ b₀ * Real.log L + 1 := by
    have hne : I.Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]; rintro rfl; simp at h0
    obtain ⟨x, hx⟩ := hne
    obtain ⟨a1, a2⟩ := hIw hx
    obtain ⟨a3, a4⟩ := hIs hx
    rw [abs_le]; constructor <;> linarith
  refine ⟨u, w, hsg, HS lam u ⟨hlam, ?_, ?_⟩ sg hsg l ?_, hw, hw2, hin, hIw, hI.measurableSet⟩
  · have h3 : (20 : ℝ) ≤ lam⁻¹ := by
      have := Real.add_one_le_exp E
      linarith [min_le_left lam⁻¹ (l * lam)]
    rw [one_div]; exact (le_inv_comm₀ (by norm_num) hlam).1 h3
  · have h3 : Real.log L ≤ Real.log (1 / lam) := by
      rw [one_div]; exact Real.log_le_log hLp (min_le_left _ _)
    have h4 : 8 ≤ b * Real.log L := by
      calc 8 = b * (8 / b) := by field_simp
        _ ≤ _ := by gcongr; linarith
    calc |u| + 3 ≤ b / 2 * Real.log L + 4 := by
          have : b₀ * Real.log L ≤ b / 2 * Real.log L := by
            gcongr
            exact min_le_left _ _
          linarith
      _ ≤ b * Real.log L := by linarith
      _ ≤ _ := by gcongr
  · refine le_trans ?_ (min_le_right lam⁻¹ (l * lam))
    rw [← Real.le_log_iff_exp_le hLp]
    have h5 : C₀ * (b₀ * Real.log L) ≤ 1 / 2 * Real.log L := by
      calc C₀ * (b₀ * Real.log L) ≤ C₀ * (1 / (2 * C₀) * Real.log L) := by
            gcongr
            exact min_le_right _ _
        _ = _ := by field_simp
    calc C₀ * (1 + |u|) ≤ C₀ * (2 + b₀ * Real.log L) :=
          mul_le_mul_of_nonneg_left (by linarith) hC0.le
      _ = 2 * C₀ + C₀ * (b₀ * Real.log L) := by ring
      _ ≤ _ := by linarith

/-- The intervals of Theorem 1 [th:scales] (ii) of length at most two are windows of
§70 [conditional]; the thresholds of `λ` and of the side depend on `U`. -/
theorem window_bounded {b : ℝ} (hb : 0 < b) (HS : SampleStmt fun h u =>
      0 < h ∧ h ≤ 1 / 20 ∧ |u| + 3 ≤ b * Real.log (1 / h)) {β D : ℝ} (hβ : 0 < β)
    (hβ1 : β ≤ 1) (U : ℝ) : ∃ lam₀ S : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ sg,
      IsEdgeSign sg → ∀ (l : ℕ) [NeZero l], S / lam ≤ l → ∀ I ⊆ Set.Icc (-U) U, I.OrdConnected →
      0 < volume I → volume I ≤ 2 →
      ∃ u w : ℝ, SampleWindow β D sg lam u w I l := by
  obtain ⟨b₀, L₀, hb₀, hL₀, H'⟩ := window_log hb HS hβ hβ1 (D := D)
  set S := max L₀ (Real.exp (U / b₀)) with hS
  have hSp : 0 < S := lt_max_of_lt_right (Real.exp_pos _)
  refine ⟨S⁻¹, S, by positivity, fun lam hlam hlam' sg hsg l _ hl I hI hIo h0 h2 => ?_⟩
  have hL : S ≤ min lam⁻¹ (l * lam) :=
    le_min ((le_inv_comm₀ hlam hSp).1 hlam') ((div_le_iff₀ hlam).1 hl)
  have hlog : U ≤ b₀ * Real.log (min lam⁻¹ (l * lam)) := by
    rw [← div_le_iff₀' hb₀, Real.le_log_iff_exp_le (hSp.trans_le hL)]
    exact (le_max_right _ _).trans hL
  exact H' lam hlam sg hsg l ((le_max_left _ _).trans hL) I hIo h0 h2
    (hI.trans (Set.Icc_subset_Icc (by linarith) hlog))

/-- The intervals of Theorem 1 [th:scales] (i) are windows of §70 [conditional], on every torus of
scaled side at least `e^{B (1 + u)}`. -/
theorem window_edge {h₀ d₀ : ℝ} (hd₀ : 0 < d₀)
    (HS : SampleStmt (SampleRange h₀ d₀)) {β D : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ lam : ℝ, 0 < lam → lam ≤ h₀ → ∀ sg, IsEdgeSign sg → ∀ u : ℝ, 2 ≤ u →
      ∀ I ⊆ Set.Icc (u - 1) (u + 1) ∩ Set.Iic (edgeShift lam + invDisorder lam * d₀),
      I.OrdConnected → 0 < volume I → ∀ (l : ℕ) [NeZero l], Real.exp (B * (1 + u)) / lam ≤ l →
      ∃ v w : ℝ, SampleWindow β D sg lam v w I l := by
  obtain ⟨C₀, hC, HS⟩ := HS β D (β / 100) hβ hβ1 (by positivity)
  refine ⟨2 * C₀, by linarith, ?_⟩
  intro lam hlam hlam' sg hsg u hu I hI hIo' h0 l _ hl
  have hv2 : volume I ≤ ENNReal.ofReal 2 := by
    refine (measure_mono (hI.trans Set.inter_subset_left)).trans ?_
    rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨v, w, hw, hv, hIo, hIw⟩ :=
    window_center hIo' h0 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv2)
  have hw2 : w ≤ 2 := by
    rw [hv] at hv2; exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hv2
  obtain ⟨⟨h3, h4⟩, h5⟩ := hI (hIo (show v ∈ Set.Ioo (v - w / 2) (v + w / 2) by
    constructor <;> linarith))
  have hM : lam ^ 2 * invDisorder lam = 1 := by unfold invDisorder; field_simp
  have h6 : lam ^ 2 * (v - edgeShift lam) ≤ d₀ := by
    have h5' : v - edgeShift lam ≤ invDisorder lam * d₀ := by
      have : v ≤ edgeShift lam + invDisorder lam * d₀ := h5
      linarith
    calc _ ≤ lam ^ 2 * (invDisorder lam * d₀) := by gcongr
      _ = d₀ := by rw [← mul_assoc, hM, one_mul]
  have h7 : 0 ≤ v := by linarith
  refine ⟨v, w, hsg, HS lam v ⟨hlam, hlam', h6, ?_⟩ sg hsg l ?_, hw, hw2, hIo, hIw,
    hIo'.measurableSet⟩
  · have : lam ^ 2 * -v ≤ 0 := by have := sq_nonneg lam; nlinarith
    linarith
  · rw [div_le_iff₀ hlam] at hl
    refine le_trans (Real.exp_le_exp.2 ?_) hl
    rw [abs_of_nonneg h7]
    have : 0 < C₀ := by linarith
    nlinarith

end AndersonEdge
