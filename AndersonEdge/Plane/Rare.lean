module

public import AndersonEdge.Count.Branch
public import AndersonEdge.Plane.HalfMass
public import AndersonEdge.Plane.Packet

/-!
# Theorem 6

The rate, the radius and the profile of the states in the exterior continuum regime,
Theorem 6 [main:rare], and the same radius in the scaled coordinate, Theorem 1 [th:scales] (iii).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The intensity parameter `M = λ⁻²` of Theorem 6 [main:rare] is positive for `λ > 0`. -/
private lemma rare_invDisorder_pos {lam : ℝ} (h : 0 < lam) : 0 < invDisorder lam := by
  unfold invDisorder; positivity

/-- A parameter window of §5.3 [ext:4.3] stays a window when the tolerance is enlarged and the two
thresholds are lowered. -/
private lemma rare_window_mono {h₀ τ₀ δ δ' s₀ s₀' S S' sg lam s : ℝ} {J : Set ℝ} {X : Space}
    (h : SpaceWindow h₀ τ₀ δ s₀ S sg lam s J X) (hδ : δ ≤ δ') (hs : s₀' ≤ s₀) (hS : S' ≤ S) :
    SpaceWindow h₀ τ₀ δ' s₀' S' sg lam s J X := by
  have h1 : 0 < lam * Real.sqrt s := mul_pos h.lam_pos (Real.sqrt_pos.2 (by linarith [h.one_le]))
  refine ⟨h.sign, h.lam_pos, h.one_le, hs.trans h.s_ge, h.h_le, h.h_near.trans hδ, h.meas,
    fun E hE => (h.energy E hE).trans (mul_le_mul_of_nonneg_right hδ
      (mul_pos (pow_pos h.lam_pos 2) (by linarith [h.one_le])).le), ?_⟩
  have h2 := h.side
  cases X with
  | plane => trivial
  | torus l hl => exact (div_le_div_of_nonneg_right hS h1.le).trans h2

/-- The profile property of Theorem 6 [main:rare] is monotone in the tolerance. -/
private lemma rare_profile_mono {h ε ε' : ℝ} {q : ℝ × ℝ → ℝ} {g : Plane → ℂ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ ε') (hg : NearProfile h ε q g) : NearProfile h ε' q g := by
  obtain ⟨z, θ, hθ, hb⟩ := hg
  exact ⟨z, θ, hθ, hb.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 h1 2))⟩

/-- The radius clause (2.17) [main:rad] of Theorem 6 [main:rare] from the profile clause on one
space: a unit vector with a lift near the profile has its rescaled radius within `ε` of `ρ`. -/
private lemma rare_far_radius {X : Space} {M sg q ρ ε h γ : ℝ} {J : Set ℝ} {Q : ℝ × ℝ → ℝ}
    (hF : X.FarBound M J sg (NearProfile h γ Q) q)
    (hp : X = Space.plane → ∀ ψ, IsUnitVec ψ → (∃ a, NearProfile h γ Q (planeLift sg a ψ)) →
      |h * planeRadius ψ - ρ| ≤ ε)
    (ht : ∀ l hl, X = Space.torus l hl → haveI : NeZero l := ⟨hl.ne'⟩
      ∀ ψ : Site l → ℂ, ∑ y, ‖ψ y‖ ^ 2 = 1 → (∃ a, NearProfile h γ Q (torusLift sg a ψ)) →
        |h * torusRadius ψ - ρ| ≤ ε) :
    X.intensity M J (Space.ind fun _ r => ε < |h * r - ρ|) ≤
      ENNReal.ofReal q * X.total M J fun _ => 1 := by
  cases X with
  | plane =>
    refine le_trans (lintegral_mono fun ω => ?_) hF.2
    refine tsum_le_tsum fun e => iSup_mono fun ψ => iSup_mono fun hψ => ?_
    dsimp only [Space.ind]
    split_ifs with h1 h2 h2
    · exact absurd (hp rfl ψ hψ.2.2 h2) (not_le.2 h1)
    · rw [mul_one]
    · simp
    · simp
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    refine le_trans (ENNReal.div_le_div_right (lintegral_mono fun ω => ?_) _) hF.2
    refine tsum_le_tsum fun e => iSup_mono fun ψ => iSup_mono fun hψ => ?_
    dsimp only [Space.ind]
    split_ifs with h1 h2 h2
    · exact absurd (ht l hl rfl ψ hψ.2.2 h2) (not_le.2 h1)
    · exact le_rfl
    · exact le_rfl
    · exact bot_le

/-- Theorem 6 [main:rare]. -/
theorem rare_holds : RareTarget := by
  refine ⟨groundState_exists, fun Q hQ ε hε => ?_⟩
  obtain ⟨δ₁, s₁, S₁, hδ₁, hd⟩ := space_density (h₀ := 0) (τ₀ := 1) le_rfl zero_le_one one_pos hε
  obtain ⟨γ₁, m₁, hγ₁, hm₁, hrp⟩ := radius_of_planeLift hQ hε
  obtain ⟨γ₂, m₂, S₂, hγ₂, hm₂, hrt⟩ := radius_of_torusLift hQ hε
  set γ := min ε (min γ₁ γ₂)
  have hγ : 0 < γ := lt_min hε (lt_min hγ₁ hγ₂)
  obtain ⟨c, δ₃, s₃, S₃, hc, hδ₃, hsh⟩ :=
    space_shape (h₀ := 0) (τ₀ := 1) (γ := γ) le_rfl zero_le_one one_pos hγ
  refine ⟨c, hc, min (min δ₁ δ₃) (min (min m₁ m₂) 1),
    lt_min (lt_min hδ₁ hδ₃) (lt_min (lt_min hm₁ hm₂) one_pos), min δ₁ δ₃, lt_min hδ₁ hδ₃,
    max 1 (max s₁ s₃), max S₁ (max S₂ S₃), by positivity, ?_⟩
  intro lam s hl hs hh sg hsg J hJ hv hE X hX
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hh0 : 0 < lam * Real.sqrt s := mul_pos hl (Real.sqrt_pos.2 (by linarith))
  have hM := rare_invDisorder_pos hl
  have hw : SpaceWindow 0 1 (min δ₁ δ₃) (max 1 (max s₁ s₃)) (max S₁ (max S₂ S₃)) sg lam s J X := by
    refine ⟨hsg, hl, hs1, hs, hh.trans ((min_le_right _ _).trans (min_le_right _ _)), ?_, hJ, ?_,
      hX⟩
    · rw [sub_zero, abs_of_pos hh0]; exact hh.trans (min_le_left _ _)
    · intro E h; rw [one_mul]; exact hE E h
  have hn : NearSet 0 1 (lam * Real.sqrt s) γ = NearProfile (lam * Real.sqrt s) γ (normProfile Q) :=
    funext fun g => propext (nearSet_profile hQ _ _ g)
  obtain ⟨d1, d2⟩ := hd sg lam s J X (rare_window_mono hw (min_le_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _))
  have hF := hsh sg lam s J X (rare_window_mono hw (min_le_right _ _)
    ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)))
  rw [hn] at hF
  have hr : meshRate 0 1 = 2 / gnConst := by rw [meshRate, ite_eq_left rfl, mul_one]
  rw [hr, ← neg_mul] at d1 d2
  rw [← neg_mul] at hF
  have g1 : γ ≤ γ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have g2 : γ ≤ γ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have k1 : lam * Real.sqrt s ≤ m₁ :=
    hh.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have k2 : lam * Real.sqrt s ≤ m₂ :=
    hh.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hqc : Continuous (normProfile Q) := by
    have := hQ.1.continuous
    unfold normProfile; fun_prop
  refine ⟨d1, d2, ?_, hF.mono hM hJ (measurableSet_nearProfile _ _ hqc)
    (fun g c hc h => nearProfile_smul g c hc h)
    (fun g h => rare_profile_mono hγ.le (min_le_left _ _) h) le_rfl⟩
  refine (X.intensityTail_iff hM hJ hv
    (F := fun _ r => ε < |lam * Real.sqrt s * r - squareRadius (normProfile Q)|)
    fun r => MeasurableSet.const _).2 ?_
  refine rare_far_radius hF (fun _ ψ hψ ⟨a, ha⟩ =>
    hrp _ hh0 k1 sg ψ hψ ⟨a, rare_profile_mono hγ.le g1 ha⟩) ?_
  rintro l hl0 rfl ψ hψ ⟨a, ha⟩
  have : NeZero l := ⟨hl0.ne'⟩
  refine hrt _ hh0 k2 l ?_ sg ψ hψ ⟨a, rare_profile_mono hγ.le g2 ha⟩
  exact ((le_max_left _ _).trans (le_max_right _ _)).trans ((div_le_iff₀ hh0).1 hX)

/-- The radius in the exterior continuum regime in the scaled coordinate, clause (iii) of
Theorem 1 [th:scales]. -/
theorem rare_scales : (∃ Q, IsGroundState Q) ∧ ∀ Q, IsGroundState Q → ∀ ε > (0 : ℝ),
    ∃ cε > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ s₀ S : ℝ, 0 < s₀ ∧ ∀ lam s : ℝ, 0 < lam →
      s₀ ≤ s → lam * Real.sqrt s ≤ h₀ → ∀ sg, IsEdgeSign sg → ∀ I, MeasurableSet I →
      0 < volume I → (∀ v ∈ I, |v + s| ≤ δ * s) → ∀ X : Space,
      X.SideGE (S / (lam * Real.sqrt s)) →
        X.IntensityTail (invDisorder lam) (branchSet sg lam I)
          (fun _ r => ε < |lam * Real.sqrt s * r - squareRadius (normProfile Q)|)
          (Real.exp (-cε * s)) := by
  refine ⟨rare_holds.1, fun Q hQ ε hε => ?_⟩
  obtain ⟨c, hc, h₀, hh₀, δ, hδ, s₀, S, hs₀, h⟩ := rare_holds.2 Q hQ ε hε
  refine ⟨c, hc, h₀, hh₀, δ, hδ, s₀, S, hs₀, ?_⟩
  intro lam s hl hs hh sg hsg I hI hv hE X hX
  refine (h lam s hl hs hh sg hsg (branchSet sg lam I)
    ((measurableSet_branchSet_iff hsg hl I).2 hI) ?_ ?_ X hX).2.2.1
  · rw [volume_branchSet hsg hl]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hv.ne'
  · rintro _ ⟨v, hvI, rfl⟩
    have h1 : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
    have h2 : sg * branchEnergy sg lam v - (shiftedEdge lam + lam ^ 2 * s) =
        -(lam ^ 2 * (v + s)) := by
      unfold branchEnergy; rw [← mul_assoc, h1]; ring
    rw [h2, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg lam), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hE v hvI) (sq_nonneg lam)

/-- A nondegenerate instance of Theorem 6 [main:rare] at tolerance `1/10`: a positive disorder, the
edge `+1`, a window of positive length and a torus of side at least two, on which the intensity of
the window is positive. -/
example : ∃ (lam : ℝ) (J : Set ℝ) (l : ℕ) (hl : 0 < l), 0 < lam ∧ 0 < volume J ∧ 2 ≤ l ∧
    0 < (Space.torus l hl).total (invDisorder lam) J fun _ => 1 := by
  obtain ⟨Q, hQ⟩ := rare_holds.1
  obtain ⟨c, -, h₀, hh₀, δ, hδ, s₀, S, -, h⟩ := rare_holds.2 Q hQ (1 / 10) (by norm_num)
  set s := max s₀ 1 with hs_def
  set m := min h₀ 1 with hm_def
  have hs : 0 < s := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hm : 0 < m := lt_min hh₀ one_pos
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  set lam := m / Real.sqrt s with hlam_def
  have hlam : 0 < lam := div_pos hm hr
  have hmesh : lam * Real.sqrt s = m := div_mul_cancel₀ _ hr.ne'
  set l := max 2 ⌈S / m⌉₊ with hl_def
  have hl : 0 < l := lt_of_lt_of_le two_pos (le_max_left _ _)
  have hw : 0 < lam ^ 2 * s := mul_pos (pow_pos hlam 2) hs
  set a := shiftedEdge lam + lam ^ 2 * s with ha
  set J := Set.Icc a (a + δ / 2 * (lam ^ 2 * s)) with hJ_def
  have hJ : 0 < volume J := by
    rw [hJ_def, Real.volume_Icc, add_sub_cancel_left]
    exact ENNReal.ofReal_pos.2 (mul_pos (half_pos hδ) hw)
  have hX : (Space.torus l hl).SideGE (S / (lam * Real.sqrt s)) := by
    rw [hmesh]
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  refine ⟨lam, J, l, hl, hlam, hJ, le_max_left _ _, lt_of_lt_of_le (ENNReal.mul_pos
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hJ.ne') (h lam s hlam (le_max_left _ _)
      (hmesh.le.trans (min_le_left _ _)) 1 (Or.inl rfl) J measurableSet_Icc hJ
      (fun E hE => ?_) _ hX).1⟩
  have h1 := hE.1
  have h2 := hE.2
  have h3 := mul_pos hδ hw
  rw [one_mul, abs_le]
  constructor <;> linarith

/-- A nondegenerate instance of clause (iii) of Theorem 1 [th:scales] at tolerance `1/10`: a
positive disorder, the scaled window `[-s, -s + δs/2]` and a torus of side at least two. -/
example : ∃ Q, IsGroundState Q ∧ ∃ c > (0 : ℝ), ∃ (lam s : ℝ) (I : Set ℝ) (l : ℕ) (hl : 0 < l),
    0 < lam ∧ 0 < volume I ∧ 2 ≤ l ∧
      (Space.torus l hl).IntensityTail (invDisorder lam) (branchSet 1 lam I)
        (fun _ r => 1 / 10 < |lam * Real.sqrt s * r - squareRadius (normProfile Q)|)
        (Real.exp (-c * s)) := by
  obtain ⟨Q, hQ⟩ := rare_scales.1
  obtain ⟨c, hc, h₀, hh₀, δ, hδ, s₀, S, -, h⟩ := rare_scales.2 Q hQ (1 / 10) (by norm_num)
  set s := max s₀ 1 with hs_def
  set m := min h₀ 1 with hm_def
  have hs : 0 < s := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hm : 0 < m := lt_min hh₀ one_pos
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  set lam := m / Real.sqrt s with hlam_def
  have hlam : 0 < lam := div_pos hm hr
  have hmesh : lam * Real.sqrt s = m := div_mul_cancel₀ _ hr.ne'
  set l := max 2 ⌈S / m⌉₊ with hl_def
  have hl : 0 < l := lt_of_lt_of_le two_pos (le_max_left _ _)
  have h3 := mul_pos hδ hs
  set I := Set.Icc (-s) (-s + δ * s / 2) with hI_def
  have hI : 0 < volume I := by
    rw [hI_def, Real.volume_Icc, add_sub_cancel_left]
    exact ENNReal.ofReal_pos.2 (half_pos h3)
  have hX : (Space.torus l hl).SideGE (S / (lam * Real.sqrt s)) := by
    rw [hmesh]
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  refine ⟨Q, hQ, c, hc, lam, s, I, l, hl, hlam, hI, le_max_left _ _,
    h lam s hlam (le_max_left _ _) (hmesh.le.trans (min_le_left _ _)) 1 (Or.inl rfl) I
      measurableSet_Icc hI (fun v hv => ?_) _ hX⟩
  have h1 := hv.1
  have h2 := hv.2
  rw [abs_le]
  constructor <;> linarith

end AndersonEdge
