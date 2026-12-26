module

public import AndersonEdge.Shift.GrowPins
public import AndersonEdge.Shift.ScreenMain
public import AndersonEdge.Shift.ScreenSetting

/-!
# The screen at growing shifted energy

The tile with pins of §66.1 in the setting of the screen at the size `u`, with marks of mass and
strength `e^{-100 u^{0.9}}`, and its screen.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Screen Well

/-- The tile with pins of §66.1 in the setting of the screen, §§61.1, 66.1: the mesh and the energy
have exponents at most `(2A + 2) u`, the torus has at most `e^{(C+A+1)u}` sites on a side, and the
fine regime holds at the precision `u²` for every power `B`. -/
theorem grow_setting (A C D' a' W c η a₀ Bch CΘ C₀ B Cs κ₀ : ℝ) (hA : 2 * Real.pi + 1 ≤ A)
    (ha' : 0 ≤ a') (hB : 0 ≤ B) : ∃ u₀ : ℝ, ∀ (a u : ℝ) [NeZero ⌈1 / a⌉₊], u₀ ≤ u → 0 < a →
      2 * Real.pi * u ≤ Real.log (1 / a) → Real.log (1 / a) ≤ A * u + 1 →
    ∀ p : PinTile 100 ⌈1 / a⌉₊,
      let s := growTile a u η a₀ Bch CΘ C₀
      IsGrowTile s u D' a' 42 W c p → ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      (∀ᵐ y ∂ν, |y| ≤ s.R) → ∀ (m : ℕ) [NeZero m], ((100 * m : ℕ) : ℝ) ≤ Real.exp (C * u) →
        TileSetting κ₀ (2 * A + 2) (C + A + 1) 100 D' a' 42 W u (u ^ (-20 : ℝ)) m s p ν ∧
          AuxRegime B Cs u (u ^ (-20 : ℝ)) s.M s.E := by
  have hπ := Real.pi_gt_three
  obtain ⟨u₂, -, H2⟩ := grow_regime A 1 B hA one_pos hB
  refine ⟨max κ₀ (max u₂ (A + 2)), ?_⟩
  intro a u _ hu ha h1 h2 p s hp ν hν hR m _ hm
  simp only [max_le_iff] at hu
  obtain ⟨hu0, hu1, hu3⟩ := hu
  have hpos : 0 < u := by linarith
  obtain ⟨f1, -, -, f4, f5, -⟩ := grow_frame ha hpos h1
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := H2 a u hu1 ha h1 h2
  have hrc : s.rc = ⌈8 * Real.sqrt s.M⌉₊ := f5.symm
  have hsM : Real.sqrt s.M = 1 / a := f4
  have h50 : 50 ≤ Real.sqrt s.M := r1
  have hq : Real.sqrt s.M ≤ ⌈1 / a⌉₊ := by rw [hsM]; exact Nat.le_ceil _
  have hq' : (⌈1 / a⌉₊ : ℝ) ≤ Real.sqrt s.M + 1 := by
    rw [hsM]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hM1 : 1 < s.M := by
    by_contra h
    push Not at h
    have : Real.sqrt s.M ≤ 1 := Real.sqrt_le_one.2 h
    linarith
  refine ⟨⟨hu0, ⟨hM1, r2⟩, ⟨r4, r6⟩, rfl, ?_, ?_, ?_, ?_, hν, hR⟩, ?_⟩
  · rw [hrc]
    exact tile_frame (by linarith) (by linarith) hq (by linarith) r7
  · rw [Nat.cast_mul]
    have h3 : (⌈1 / a⌉₊ : ℝ) ≤ Real.exp ((A + 1) * u) := by
      have h4 : 1 / a ≤ Real.exp (A * u + 1) := (Real.log_le_iff_le_exp (by positivity)).1 h2
      have h5 : (1 : ℝ) ≤ Real.exp (A * u + 1) := Real.one_le_exp (by nlinarith)
      have h6 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h7 : Real.exp (A * u + 1 + 1) ≤ Real.exp ((A + 1) * u) :=
        Real.exp_le_exp.2 (by linarith)
      rw [Real.exp_add (A * u + 1)] at h7
      rw [hsM] at hq'
      nlinarith
    refine (mul_le_mul hm h3 (Nat.cast_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · refine pinLaw_tilePins (hp.law.mono (Real.exp_le_exp.2 (neg_le_neg ?_)) le_rfl)
    gcongr; nlinarith
  · rw [hrc]
    exact tile_net 42 (by linarith) hM1.le hq f1 r7 hp.net.1 hp.net.2
  · refine Or.inr ⟨rfl, u ^ 2, by nlinarith, le_rfl, ?_, ?_, r8⟩
    · change Real.log (a ^ 2)⁻¹ ≤ 13 * u ^ 2
      nlinarith
    · change |4 - meshEnergy a u| * (a ^ 2)⁻¹ ≤ 2 * u ^ 2
      nlinarith

/-- The screen of §66.1 for every tile with pins: the layer profile and the fourth moment with loss
`e^{(2+η) 100 u^{0.9}}` of one layer and additive error `e^{-Du}`, for every law of central shifts
of the class and every side at most `e^{Cu}`. The exceptional exponent and the accuracy come first,
then `Bch`, then `CΘ`, `C₀`, then `W`, then the threshold. -/
theorem grow_screen (A C D η a₀ c : ℝ) (hA : 2 * Real.pi + 1 ≤ A) (hD : 0 < D) (hη : 0 < η) :
    ∃ D₁ a₁ : ℝ, ∀ D' a' : ℝ, D₁ ≤ D' → a₁ ≤ a' → ∀ Bch CΘ C₀ : ℝ, ∃ Ws : ℝ, ∀ W : ℝ, Ws ≤ W →
    ∃ u₀ : ℝ, ∀ (a u : ℝ) [NeZero ⌈1 / a⌉₊], u₀ ≤ u → 0 < a →
      2 * Real.pi * u ≤ Real.log (1 / a) → Real.log (1 / a) ≤ A * u + 1 →
    ∀ p : PinTile 100 ⌈1 / a⌉₊,
      let s := growTile a u η a₀ Bch CΘ C₀
      IsGrowTile s u D' a' 42 W c p → ∀ ν : Measure ℝ, IsCentralShift 3 (u ^ (-C₀)) s.p s.R ν →
        ∀ (m : ℕ) [NeZero m], ((100 * m : ℕ) : ℝ) ≤ Real.exp (C * u) →
          LayerScreen s p.toTile ν m 1 (100 * u ^ (9 / 10 : ℝ)) η (Real.exp (-(D * u))) := by
  have hπ := Real.pi_gt_three
  obtain ⟨D₁, a₁, -, ha₁, H⟩ := tile_screen (2 * A + 2) (C + A + 1) 100 D η (by linarith)
    (by norm_num) hD hη
  refine ⟨D₁, a₁, fun D' a' hD' ha' Bch CΘ C₀ => ?_⟩
  obtain ⟨B₁, H⟩ := H D' a' hD' ha'
  obtain ⟨W₀, H⟩ := H (max B₁ 0) (le_max_left _ _) 0 42 (by norm_num)
  refine ⟨W₀, fun W hW => ?_⟩
  obtain ⟨κ₀, H⟩ := H W hW
  obtain ⟨u₀, HS⟩ := grow_setting A C D' a' W c η a₀ Bch CΘ C₀ (max B₁ 0) 0 (max κ₀ 100) hA
    (ha₁.le.trans ha') (le_max_right _ _)
  refine ⟨u₀, ?_⟩
  intro a u _ hu ha h1 h2 p s hp ν hν m _ hm
  obtain ⟨g1, g2⟩ := HS a u hu ha h1 h2 p hp ν hν.prob hν.support m hm
  exact H u _ 1 100 _ m s p ν { g1 with size := (le_max_left _ _).trans g1.size } g2 rfl
    zero_le_one (by
      have := (le_max_right _ _).trans g1.size
      push_cast; linarith)

end AndersonEdge
