module

public import AndersonEdge.Decay.Theorem
public import AndersonEdge.Join.Main
public import AndersonEdge.Public.Fraction

/-!
# Theorem 1: the scales of the eigenfunctions

The clauses of Theorem 1 [th:scales], §72 [assembly]: the inward bounds from Propositions
15 [pr:lower] and 16 [pr:upper], the transition bound from the limiting law, and the spectral
statement from the regions of energies.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- **Theorem 1 [th:scales] (i)**, (2.6) [eq:B], both radii and both ratios of (2.5) [eq:counts],
for every margin `d₀` up to some `d₁`. The upper bound has no condition on the side. -/
theorem scales_edge (hLo : LowerStmt) (hUp : UpperStmt) (hL : LastTest) (hG : GrowTest) :
    ∃ d₁ u₀ c C B lam₀ : ℝ, 0 < d₁ ∧ d₁ < 1 ∧ 1 < u₀ ∧ 0 < c ∧ c < C ∧ 0 < B ∧ 0 < lam₀ ∧
      ∀ d₀ ≤ d₁, ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ sg, IsEdgeSign sg → ∀ u : ℝ, u₀ ≤ u →
        u ≤ edgeShift lam + invDisorder lam * d₀ →
        ∀ I ⊆ Set.Icc (u - 1) (u + 1) ∩ Set.Iic (edgeShift lam + invDisorder lam * d₀),
        ∀ X : Space,
          (X.SideGE (Real.exp (B * (1 + u)) / lam) →
            X.BothTail (invDisorder lam) (branchSet sg lam I)
              (fun _ r => lam * r < Real.exp (c * u)) (Real.exp (-c * u))) ∧
          X.BothTail (invDisorder lam) (branchSet sg lam I)
            (fun _ r => Real.exp (C * u) < lam * r) (Real.exp (-Real.exp (c * u))) := by
  obtain ⟨a, l₁, u₁, k₁, ha, ha', hl₁, hk₁, -, -, HA⟩ := acrossBounds_of_lower hLo
  obtain ⟨k₂, u₂, C₄, hk₂, hk₂', hu₂, hC₄, HU⟩ := scales_upper (commonUpper_of hUp hG)
  obtain ⟨h₀, k₃, hh₀, -, hk₃, HS⟩ := sample_full hLo hUp hL hG
  set c₁ := 0.29 * a with hc₁
  have c₁0 : 0 < c₁ := by rw [hc₁]; positivity
  obtain ⟨B₁, u₃, c₂, hB₁, hu₃, hc₂, HE₁⟩ := cond_edge hk₃ HS c₁0
  obtain ⟨B₂, u₄, c₃, hB₂, hu₄, hc₃, HE₂⟩ := cond_edge hk₃ HS one_pos
  set c := min (min c₁ 1) (min c₂ c₃) with hc
  have c0 : 0 < c := by positivity
  have e1 : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : c ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : c ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
  set C := C₄ + 2 * B₂ + 1 with hC
  set B := B₁ + (6 * a + 2) with hB
  refine ⟨min k₁ (min k₂ k₃), max (max u₁ u₂) (max u₃ u₄), c, C, B, min l₁ h₀, by positivity,
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt hk₂',
    hu₂.trans_le ((le_max_right _ _).trans (le_max_left _ _)), c0, by linarith, by positivity,
    by positivity, ?_⟩
  intro d₀ hd lam hlam hle sg hsg u hu hud I hI X
  simp only [max_le_iff] at hu
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hu
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hu0 : 0 < u := by linarith
  have d1 : d₀ ≤ k₁ := hd.trans (min_le_left _ _)
  have d2 : d₀ ≤ k₂ := hd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d3 : d₀ ≤ k₃ := hd.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hI1 : I ⊆ Set.Icc (u - 1) (u + 1) := hI.trans Set.inter_subset_left
  have hI3 : I ⊆ Set.Icc (u - 1) (u + 1) ∩ Set.Iic (edgeShift lam + invDisorder lam * k₃) :=
    fun v hv => ⟨(hI hv).1, (hI hv).2.trans (by gcongr)⟩
  have hvI : 0 < volume (branchSet sg lam I) → 0 < volume I := fun h =>
    pos_of_ne_zero fun h' => by rw [volume_branchSet hsg hlam, h', mul_zero] at h; exact h.ne' rfl
  have hreg : lam ^ 2 * (u - edgeShift lam) ≤ k₁ :=
    (le_inward_iff hlam).1 (hud.trans (by gcongr))
  -- the first ratios
  have low : X.SideGE (Real.exp (B * (1 + u)) / lam) → MeasurableSet (branchSet sg lam I) →
      0 < volume (branchSet sg lam I) → X.IntensityTail (invDisorder lam) (branchSet sg lam I)
        (fun _ r => lam * r < Real.exp (c * u)) (Real.exp (-c₁ * u)) := fun hX hJ hv => by
    have hX' : X.SideGE (3 * Real.exp (6 * (a * (u + 1))) / lam) := by
      cases X with
      | plane => trivial
      | torus l hl =>
        refine le_trans ?_ (show Real.exp (B * (1 + u)) / lam ≤ l from hX)
        gcongr
        calc 3 * Real.exp (6 * (a * (u + 1))) ≤ Real.exp 2 * Real.exp (6 * (a * (u + 1))) := by
              gcongr; linarith [Real.add_one_le_exp 2]
          _ ≤ _ := by
              rw [← Real.exp_add]
              gcongr
              rw [hB]
              have : 0 ≤ B₁ * (1 + u) := by positivity
              nlinarith
    have h1 := HA lam hlam (hle.trans (min_le_left _ _)) sg hsg u g1 hreg I hI1
      ((measurableSet_branchSet_iff hsg hlam I).1 hJ) X hX'
    have hT := (X.intensityTail_iff hM hJ hv (F := fun _ r => lam * r ≤ Real.exp (0.29 * (a * u)))
      fun _ => .const _).2 h1
    refine hT.mono hM hJ (fun _ => .const _) (fun _ _ r hr => ?_) ?_
    · refine hr.le.trans (Real.exp_le_exp.2 ?_)
      calc c * u ≤ c₁ * u := by gcongr
        _ = _ := by rw [hc₁]; ring
    · refine Real.exp_le_exp.2 ?_
      have : 0 < a * u := by positivity
      rw [hc₁]
      nlinarith
  have upp : ∀ c' ≤ (1 : ℝ), MeasurableSet (branchSet sg lam I) →
      0 < volume (branchSet sg lam I) → X.IntensityTail (invDisorder lam) (branchSet sg lam I)
        (fun _ r => Real.exp (C * u) < lam * r) (Real.exp (-Real.exp (c' * u))) :=
    fun c' hc' hJ hv => HU C c' lam sg u (by linarith) hc' hlam hsg g2 (hud.trans (by gcongr)) I
      ((measurableSet_branchSet_iff hsg hlam I).1 hJ) (hvI hv) hI1 X
  refine ⟨fun hX => ⟨fun hJ hv => (low hX hJ hv).mono hM hJ (fun _ => .const _)
    (fun _ _ _ h => h) (Real.exp_le_exp.2 (by nlinarith)), fun hJ hv => ?_⟩,
    upp c e2, fun hJ hv => ?_⟩
  · cases X with
    | plane => trivial
    | torus l hl =>
      have : NeZero l := ⟨hl.ne'⟩
      have hs : Real.exp (B₁ * (1 + u)) / lam ≤ l := by
        refine le_trans ?_ (show Real.exp (B * (1 + u)) / lam ≤ l from hX)
        gcongr
        rw [hB]; linarith
      exact ((HE₁ lam hlam (hle.trans (min_le_right _ _)) sg hsg u g3 I hI3
        ((ordConnected_branchSet_iff hsg hlam I).1 hJ) (hvI hv) l hs _).1
          (low hX hJ.measurableSet hv)).mono (fun _ _ _ h => h)
            (Real.exp_le_exp.2 (by nlinarith))
  · cases X with
    | plane => trivial
    | torus l hl =>
      have : NeZero l := ⟨hl.ne'⟩
      by_cases hs : Real.exp (B₂ * (1 + u)) / lam ≤ l
      · exact ((HE₂ lam hlam (hle.trans (min_le_right _ _)) sg hsg u g4 I hI3
          ((ordConnected_branchSet_iff hsg hlam I).1 hJ) (hvI hv) l hs _).2
            (upp 1 le_rfl hJ.measurableSet hv)).mono (fun _ _ _ h => h)
              (Real.exp_le_exp.2 (neg_le_neg (Real.exp_le_exp.2 (by gcongr))))
      · refine condTail_short hl hM hJ.measurableSet hv hlam ?_ _
        have h1 : l * lam ≤ Real.exp (B₂ * (1 + u)) := ((lt_div_iff₀ hlam).1 (not_le.1 hs)).le
        have h2 : Real.exp (B₂ * (1 + u)) ≤ Real.exp (C * u) := by
          refine Real.exp_le_exp.2 ?_
          have : B₂ ≤ B₂ * u := le_mul_of_one_le_right hB₂.le (by linarith)
          have : 0 ≤ (C₄ + 1) * u := by positivity
          rw [hC]; linarith
        linarith [Real.exp_pos (C * u)]

/-- **Theorem 1 [th:scales] (ii)**, (2.7) [eq:A], both ratios of (2.5) [eq:counts]. -/
theorem scales_second (hL : LastTest) (hG : GrowTest) : ∀ U ε : ℝ, 0 < U → 0 < ε →
    ∃ b b' : ℝ, 0 < b ∧ b < b' ∧ ∃ lam₀ > (0 : ℝ), ∃ S : ℝ, ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      ∀ sg, IsEdgeSign sg → ∀ I ⊆ Set.Icc (-U) U, ∀ X : Space, X.SideGE (S / lam) →
        X.BothTail (invDisorder lam) (branchSet sg lam I)
          (fun _ r => ¬(b ≤ lam * r ∧ lam * r ≤ b')) ε := by
  intro U ε hU hε
  obtain ⟨b₁, b₁', h1, h1', l₁, hl₁, S₁, H₁⟩ := scales_intensity hL hG U hε
  obtain ⟨b₂, b₂', h2, h2', l₂, hl₂, S₂, H₂⟩ := cond_second hL hG U ε hU hε
  refine ⟨min b₁ b₂, max b₁' b₂', lt_min h1 h2,
    lt_of_le_of_lt (min_le_left _ _) (h1'.trans_le (le_max_left _ _)), min l₁ l₂,
    lt_min hl₁ hl₂, max S₁ S₂, ?_⟩
  intro lam hl hll sg hsg I hI X hX
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have side : ∀ S, S ≤ max S₁ S₂ → X.SideGE (S / lam) := fun S hS => by
    cases X with
    | plane => trivial
    | torus l hl' => exact (show S / lam ≤ max S₁ S₂ / lam by gcongr).trans hX
  exact ⟨fun hJ hv => (H₁ lam hl (hll.trans (min_le_left _ _)) sg hsg I hI X
      (side _ (le_max_left _ _)) hJ hv).mono hM hJ (fun _ => .const _)
        (fun _ _ _ h h' => h ⟨(min_le_left _ _).trans h'.1, h'.2.trans (le_max_left _ _)⟩) le_rfl,
    fun hJ hv => (H₂ lam hl (hll.trans (min_le_right _ _)) sg hsg I hI X
      (side _ (le_max_right _ _)) hJ hv).mono
        (fun _ _ _ h h' => h ⟨(min_le_right _ _).trans h'.1, h'.2.trans (le_max_right _ _)⟩)
          le_rfl⟩

/-- **The spectral statement of Theorem 1 [th:scales]** on all energies with `4 - d ≤ |E|`: the
inward and bounded regions, and the exterior by Theorem 8 [main:decay]. -/
theorem scales_localized (hUp : UpperStmt) (hL : LastTest) (hG : GrowTest) :
    ∃ d₁ lam₀ : ℝ, 0 < d₁ ∧ d₁ < 1 ∧ 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      PlaneLocalized (invDisorder lam) {E | 4 - d₁ ≤ |E|} := by
  obtain ⟨d₁, hd, hd', H⟩ := inner_localized (commonUpper_of hUp hG) (boundedUpper_of hL)
  obtain ⟨s₀, hs₀, -⟩ := decay_holds
  obtain ⟨_, _, _, _, hs, HD⟩ := hs₀ 1 one_pos
  obtain ⟨l₁, hl₁, H⟩ := H (s₀ 1)
  have hr := Real.sqrt_pos.2 hs
  refine ⟨d₁, min l₁ (Real.sqrt (s₀ 1))⁻¹, hd, hd', by positivity, fun lam h0 h1 => ?_⟩
  have h2 := (HD lam (s₀ 1) h0 le_rfl (by
    calc lam * Real.sqrt (s₀ 1) ≤ (Real.sqrt (s₀ 1))⁻¹ * Real.sqrt (s₀ 1) := by
          gcongr; exact h1.trans (min_le_right _ _)
      _ = 1 := inv_mul_cancel₀ hr.ne')).2.2
  have h3 := H lam h0 (h1.trans (min_le_left _ _))
  have m : Measurable fun E : ℝ => |E| := measurable_norm
  refine (planeLocalized_union ((measurableSet_le measurable_const m).inter
    (measurableSet_le m measurable_const)) (measurableSet_le measurable_const
      (m.sub_const _)) h3 h2).mono fun E hE => ?_
  rcases le_total |E| (shiftedEdge lam + lam ^ 2 * s₀ 1) with h | h
  · exact .inl ⟨hE, h⟩
  · exact .inr (show 1 * (lam ^ 2 * s₀ 1) ≤ |E| - shiftedEdge lam by linarith)

/-- **Theorem 1 [th:scales]** from Propositions 15 [pr:lower] and 16 [pr:upper] and the two last
periodic tests. -/
theorem scales_of (hLo : LowerStmt) (hUp : UpperStmt) (hL : LastTest) (hG : GrowTest) :
    ScalesTarget := by
  obtain ⟨k₁, u₀, c, C, B, l₁, hk₁, hk₁', hu₀, hc, hC, hB, hl₁, H₁⟩ := scales_edge hLo hUp hL hG
  obtain ⟨k₂, l₂, hk₂, -, hl₂, H₂⟩ := scales_localized hUp hL hG
  exact ⟨min k₁ k₂, u₀, c, C, B, by positivity, (min_le_left _ _).trans_lt hk₁', hu₀, hc, hC, hB,
    ⟨l₁, hl₁, H₁ _ (min_le_left _ _)⟩, scales_second hL hG, rare_scales, l₂, hl₂,
    fun lam h0 h1 => (H₂ lam h0 h1).mono fun E (hE : _ ≤ |E|) =>
      le_trans (sub_le_sub_left (min_le_right _ _) _) hE⟩

end AndersonEdge
