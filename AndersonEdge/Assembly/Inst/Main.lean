module

public import AndersonEdge.Assembly.Main

/-!
# A point for Proposition 15

(L) [eq:lower] at `A₀ = 10`, `J_ref = 1`, `η = 1/10`: one host with `T ≥ 5` on which the failure has
probability at most `e^{−10T}`, and one potential with the four conclusions.
-/

@[expose] public section

open MeasureTheory
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- `lower_holds` at `A₀ = 10`, `J_ref = 1`, `η = 1/10`, for every `u₁`: a host with `u ≥ u₁`,
`T ≥ 5` and `d ≤ 1/2`, the bound of (L) [eq:lower] on it, and a potential on its torus
for which the solution with the four conclusions exists. -/
example (u₁ : ℝ) : ∃ (cs C u T M d : ℝ) (N : ℕ) (_ : NeZero N), 0 < cs ∧ 0 < C ∧ u₁ ≤ u ∧ 5 ≤ T ∧
    HostParams cs 1 (1 / 2) u T M d N ∧
    noiseLaw N {V : Site N → ℝ |
        ¬ LowerGood M u (4 - d) (termVar M T) C (Real.exp (1 / 10 * T)) V} ≤
      ENNReal.ofReal (Real.exp (-(10 * T))) ∧
    ∃ V : Site N → ℝ, LowerGood M u (4 - d) (termVar M T) C (Real.exp (1 / 10 * T)) V := by
  obtain ⟨c₀, hc₀, h⟩ := lower_holds 10 1 le_rfl le_rfl
  obtain ⟨cs, hcs, hcs1, hcs2⟩ : ∃ cs : ℝ, 0 < cs ∧ cs ≤ 1 ∧ cs ≤ c₀ :=
    ⟨min 1 c₀, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨C, hC, h⟩ := h cs hcs hcs2
  obtain ⟨η₁, u₂, hη₁, hη₂, h⟩ := h (1 / 10) (by norm_num)
  obtain ⟨u₃, hHost⟩ := hostParams_exists (c := cs) (J := 1) (η := η₁) (m := 1) hcs
    (by linarith [Real.pi_gt_three]) hη₁ one_pos (by norm_num)
  obtain ⟨u, g₁, g₂, g₃, g₄⟩ : ∃ u : ℝ, u₁ ≤ u ∧ u₂ ≤ u ∧ u₃ ≤ u ∧ 5 / cs ≤ u :=
    ⟨max (max u₁ u₂) (max u₃ (5 / cs)), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨N, hH⟩ := hHost u g₃
  have hT : 5 ≤ cs * u := by rwa [div_le_iff₀ hcs, mul_comm] at g₄
  have hN : NeZero N := ⟨fun h0 => by
    have hs := hH.side
    rw [h0, Nat.cast_zero, mul_zero, Real.log_zero, zero_sub, abs_neg] at hs
    linarith [le_abs_self (5 * (cs * u))]⟩
  have hb := h u _ _ _ N g₂ hH
  refine ⟨cs, C, u, _, _, _, N, hN, hcs, hC, g₁, hT,
    { hH with gap_le := hH.gap_le.trans hη₂, side := hH.side.trans hη₂ }, hb, ?_⟩
  by_contra hc
  have : IsProbabilityMeasure (noiseLaw N) := by unfold noiseLaw; infer_instance
  have hall : {V : Site N → ℝ | ¬ LowerGood (Real.exp (1 * (cs * u))) u
      (4 - (u - 1 * (cs * u) / (4 * Real.pi)) / Real.exp (1 * (cs * u)))
      (termVar (Real.exp (1 * (cs * u))) (cs * u)) C (Real.exp (1 / 10 * (cs * u))) V} = Set.univ :=
    Set.eq_univ_of_forall fun V hV => hc ⟨V, hV⟩
  rw [hall, measure_univ] at hb
  refine absurd hb (not_le.2 ?_)
  rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]
  linarith

end AndersonEdge
