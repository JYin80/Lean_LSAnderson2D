module

public import AndersonEdge.Public.Final

/-!
# Nondegenerate instances of the clauses of Theorem 2

The clauses of Theorem 2 [th:law] at concrete points: the lower edge, the window `[-1/2, 1/2]` with
two different energies at its ends, and the test `max (min x 1) (-1)`, which is not constant. The
conditional sample mean is taken on a torus of odd side and the intensity on the plane; the outer
end at a ground state and a bounded test that is not constant; the positive mass on the interval
`(1, 2)`.
-/

@[expose] public section

-- the file has examples only
set_option linter.privateModule false

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace AndersonEdge.Inst

/-! ### The test and the window -/

/-- The test `max (min x 1) (-1)` is bounded by one. -/
private theorem final_inst_clamp_le (x : ℝ) : |max (min x 1) (-1)| ≤ 1 :=
  abs_le.2 ⟨le_max_right _ _, max_le (min_le_right _ _) (by norm_num)⟩

/-- The test `max (min x 1) (-1)` has Lipschitz constant one. -/
private theorem final_inst_clamp_lip : LipschitzWith 1 fun x : ℝ => max (min x 1) (-1) :=
  (LipschitzWith.id.min_const 1).max_const (-1)

/-- The test is not constant. -/
example : max (min (1 / 2 : ℝ) 1) (-1) = 1 / 2 ∧ max (min (3 : ℝ) 1) (-1) = 1 := by
  constructor <;> norm_num

/-- The window `[-1/2, 1/2]` has positive length at most two. -/
private theorem final_inst_window : 0 < volume (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) ∧
    volume (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) ≤ 2 := by
  rw [Real.volume_Icc]; norm_num

/-- The window lies in the strip `[-b₀ log L, b₀ log L]` once `1/2 ≤ b₀ log L`. -/
private theorem final_inst_strip {s : ℝ} (hs : 1 / 2 ≤ s) :
    Set.Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Set.Icc (-s) s :=
  Set.Icc_subset_Icc (by linarith) hs

/-! ### The points -/

/-- For every strip `b₀ log L` and every threshold `L₀` there is a length `L ≥ L₀` above one whose
strip contains `[-1/2, 1/2]`. -/
private theorem final_inst_length {b₀ : ℝ} (hb : 0 < b₀) (L₀ : ℝ) :
    ∃ L : ℝ, L₀ ≤ L ∧ 1 < L ∧ 1 / 2 ≤ b₀ * Real.log L := by
  refine ⟨max L₀ (Real.exp (1 / (2 * b₀))), le_max_left _ _,
    lt_max_of_lt_right (Real.one_lt_exp_iff.2 (by positivity)), ?_⟩
  have h1 : 1 / (2 * b₀) ≤ Real.log (max L₀ (Real.exp (1 / (2 * b₀)))) := by
    rw [Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (le_max_right _ _))]
    exact le_max_right _ _
  calc (1 / 2 : ℝ) = b₀ * (1 / (2 * b₀)) := by field_simp
    _ ≤ _ := by gcongr

/-- The torus of odd side `2⌈L²⌉ + 1` at the disorder `L⁻¹` has length `L`. -/
private theorem final_inst_torus {L : ℝ} (hL : 1 < L) :
    min (L⁻¹)⁻¹ ((2 * ⌈L ^ 2⌉₊ + 1 : ℕ) * L⁻¹) = L := by
  rw [inv_inv]
  refine min_eq_left ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
  have := Nat.le_ceil (L ^ 2)
  push_cast
  nlinarith [sq_nonneg L]

/-! ### The clauses -/

/-- The conditional sample mean at the lower edge, on a torus of odd side with `L > 1`, for the
window `[-1/2, 1/2]` and the test `max (min x 1) (-1)`. -/
example : ∃ (ρ : ℝ → ℝ) (P : ℝ → ProbabilityMeasure (Set.Ioi (0 : ℝ))), IsEdgeDensity ρ ∧
    ∃ (η lam : ℝ) (l : ℕ) (_ : NeZero l), 0 < η ∧ 0 < lam ∧ Odd l ∧
      1 < min lam⁻¹ (l * lam) ∧
      |condMean l (invDisorder lam) (branchSet (-1) lam (Set.Icc (-(1 / 2)) (1 / 2)))
          (fun r => max (min (lam * r) 1) (-1)) -
        (∫ v in Set.Icc (-(1 / 2) : ℝ) (1 / 2),
            ρ v * ∫ x : Set.Ioi (0 : ℝ), max (min (x : ℝ) 1) (-1)
              ∂(P v : Measure (Set.Ioi (0 : ℝ)))) /
          ∫ v in Set.Icc (-(1 / 2) : ℝ) (1 / 2), ρ v| ≤
        (min lam⁻¹ (l * lam)) ^ (-η) := by
  obtain ⟨ρ, P, hρ, -, -, -, ⟨b₀, η, L₀, hb, hη, -, H⟩, -⟩ := law_holds
  obtain ⟨L, hL0, hL1, hL2⟩ := final_inst_length hb L₀
  have e := final_inst_torus hL1
  have nz : NeZero (2 * ⌈L ^ 2⌉₊ + 1) := ⟨by omega⟩
  have h0 : 0 < L⁻¹ := inv_pos.2 (by linarith)
  exact ⟨ρ, P, hρ, η, L⁻¹, _, nz, hη, h0, ⟨_, rfl⟩, hL1.trans_eq e.symm,
    H _ h0 (-1) (Or.inr rfl) _ (hL0.trans_eq e.symm) _ Set.ordConnected_Icc final_inst_window.1
      final_inst_window.2 (final_inst_strip (hL2.trans_eq (by rw [e])))
      (fun x => max (min x 1) (-1)) final_inst_clamp_le final_inst_clamp_lip⟩

/-- The intensity on the plane at the lower edge with `L = λ⁻¹ > 1`, for the same window and the
same test. -/
example : ∃ (ρ : ℝ → ℝ) (P : ℝ → ProbabilityMeasure (Set.Ioi (0 : ℝ))), IsEdgeDensity ρ ∧
    ∃ (η lam : ℝ), 0 < η ∧ 0 < lam ∧ 1 < lam⁻¹ ∧
      0 < Space.plane.total (invDisorder lam)
        (branchSet (-1) lam (Set.Icc (-(1 / 2)) (1 / 2))) (fun _ => 1) ∧
      |Space.plane.markedMean (invDisorder lam)
            (branchSet (-1) lam (Set.Icc (-(1 / 2)) (1 / 2)))
            (fun r => max (min (lam * r) 1) (-1)) /
          (Space.plane.total (invDisorder lam)
            (branchSet (-1) lam (Set.Icc (-(1 / 2)) (1 / 2))) fun _ => 1).toReal -
        (∫ v in Set.Icc (-(1 / 2) : ℝ) (1 / 2),
            ρ v * ∫ x : Set.Ioi (0 : ℝ), max (min (x : ℝ) 1) (-1)
              ∂(P v : Measure (Set.Ioi (0 : ℝ)))) /
          ∫ v in Set.Icc (-(1 / 2) : ℝ) (1 / 2), ρ v| ≤
        lam⁻¹ ^ (-η) := by
  obtain ⟨ρ, P, hρ, -, -, ⟨b₀, η, L₀, hb, hη, -, H⟩, -⟩ := law_holds
  obtain ⟨L, hL0, hL1, hL2⟩ := final_inst_length hb L₀
  have h0 : 0 < L⁻¹ := inv_pos.2 (by linarith)
  have e : Space.plane.sizeL L⁻¹ = L := inv_inv L
  obtain ⟨-, hpos, hle⟩ := H _ h0 (-1) (Or.inr rfl) Space.plane (hL0.trans_eq e.symm) _
    measurableSet_Icc final_inst_window.1 (final_inst_strip (hL2.trans_eq (by rw [e])))
    (fun x => max (min x 1) (-1)) final_inst_clamp_le final_inst_clamp_lip
  exact ⟨ρ, P, hρ, η, L⁻¹, hη, h0, hL1.trans_eq (inv_inv L).symm, hpos,
    hle.trans_eq (congrArg (fun t => t ^ (-η)) (e.trans (inv_inv L).symm))⟩

/-- The bounded test `min |x| 1`, which is not constant. -/
noncomputable def final_inst_test : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min |x| 1)
    (continuous_abs.min continuous_const) 1 fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg x) zero_le_one)]
      exact min_le_right _ _

/-- The test `final_inst_test` takes two values. -/
example : final_inst_test 0 = 0 ∧ final_inst_test 2 = 1 := by
  constructor <;> norm_num [final_inst_test]

/-- The outer end at a ground state and the test `min |x| 1`, the positive mass of the interval
`(1, 2)` at the energy `0`, the continuity of the family, and the inner bound at an energy
`v ≥ 1`. -/
example : ∃ P : ℝ → ProbabilityMeasure (Set.Ioi (0 : ℝ)), Continuous P ∧
    0 < (P 0 : Measure (Set.Ioi (0 : ℝ))) {x | (x : ℝ) ∈ Set.Ioo 1 2} ∧
    (∃ Q, IsGroundState Q ∧ Tendsto
      (fun s : ℝ => ∫ x, final_inst_test (Real.sqrt s * x) ∂(P (-s) : Measure (Set.Ioi (0 : ℝ))))
      atTop (𝓝 (final_inst_test (squareRadius (normProfile Q))))) ∧
    ∃ v c C : ℝ, 1 ≤ v ∧ 0 < c ∧ c < C ∧ Real.exp (-c * v) < 1 ∧
      1 - Real.exp (-c * v) ≤ ((P v : Measure (Set.Ioi (0 : ℝ)))
        {x | Real.exp (c * v) ≤ x ∧ (x : ℝ) ≤ Real.exp (C * v)}).toReal := by
  obtain ⟨-, P, -, hP, hS, -, -, ⟨⟨Q, hQ⟩, hO⟩, c, C, v₀, hc, hcC, hI⟩ := law_holds
  have h1 : (1 : ℝ) ≤ max v₀ 1 := le_max_right _ _
  refine ⟨P, hP, hS 0 _ (isOpen_Ioo.preimage continuous_subtypeVal)
    ⟨⟨3 / 2, show (0 : ℝ) < 3 / 2 by norm_num⟩, show (3 / 2 : ℝ) ∈ Set.Ioo 1 2 by norm_num⟩,
    ⟨Q, hQ, hO Q hQ final_inst_test⟩, max v₀ 1, c, C, h1, hc, hcC, ?_, hI _ (le_max_left _ _)⟩
  rw [Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (one_pos.trans_le h1)

end AndersonEdge.Inst
