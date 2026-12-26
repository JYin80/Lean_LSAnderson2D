module

public import AndersonEdge.Assembly.LastStep
public import AndersonEdge.Removal.EdgeInputs
public import AndersonEdge.Removal.EdgeReturn

/-!
# The marked decay and Proposition 16

(59.5) [eq:C37] for the Gaussian field at every distance to the edge, and (P) [eq:upper].
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sampling

/-- A cutoff for the central shift of §59.2 [sub:gaussian-2]: `y ↦ max 0 (min 1 (2 − 2|y|))`. -/
private theorem upp_cutoff : ∃ χ : ℝ → ℝ, IsShiftCutoff χ := by
  refine ⟨fun y => max 0 (min 1 (2 - 2 * |y|)), fun y => by simp only [abs_neg], ⟨2, ?_⟩,
    ?_, ?_, ?_⟩
  · have h : LipschitzWith 2 fun y : ℝ => 2 - 2 * |y| := LipschitzWith.of_dist_le_mul fun x y => by
      have e : (2 - 2 * |x|) - (2 - 2 * |y|) = 2 * (|y| - |x|) := by ring
      rw [Real.dist_eq, Real.dist_eq, e, abs_mul, abs_two, NNReal.coe_ofNat, abs_sub_comm x y]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub y x) zero_le_two
    exact (h.const_min 1).const_max 0
  · intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    simp only [abs_of_nonneg ha, abs_of_nonneg hb]
    exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
  · intro y hy
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · intro y hy
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- (59.5) [eq:C37] for the Gaussian field, §§59.1, 59.2, at every power `B₀`: first `C_N` and the
constant of the completed law, then the accuracy of the central map, then the thresholds. -/
theorem marked_decay : MarkedDecay := by
  intro B₀ hB₀
  obtain ⟨χ, hχ⟩ := upp_cutoff
  obtain ⟨d₀, CT, CN, Cout, hd₀, hCT, hCN, hCout, h⟩ := edge_complete hχ B₀ hB₀
  have hπ := Real.pi_gt_three
  have hCN5 : 500 ≤ CN := by linarith
  set a₀ : ℝ := (4 * B₀ + 10) * (4 * Real.pi * CN + 1) with ha₀
  have ha₀1 : 1 < a₀ := by
    have h1 : 1 ≤ 4 * Real.pi * CN + 1 := by nlinarith
    rw [ha₀]; nlinarith
  obtain ⟨Bch, CΘ, C₀, K₁, -, -, h⟩ := h 1 (1 / 2) a₀ one_pos (by norm_num) le_rfl ha₀1
  obtain ⟨K₂, hret⟩ := edge_return hχ B₀ CN Cout a₀ (1 / 2) Bch CΘ C₀ hB₀ hCN5 le_rfl
  refine ⟨Cout + 1, CN, min d₀ 1, max 2 (Real.exp (max (max K₁ K₂) 8)), by linarith, by linarith,
    lt_min hd₀ one_pos, by linarith [le_max_left (2 : ℝ) (Real.exp (max (max K₁ K₂) 8))],
    fun M d hM hd hd' => ?_⟩
  obtain ⟨hM2, hMe⟩ := max_le_iff.1 hM
  have hM1 : 1 < M := by linarith
  have hd1 : d ≤ d₀ := hd'.trans (min_le_left _ _)
  have hd2 : d ≤ 1 := hd'.trans (min_le_right _ _)
  have hE : |4 - d| = 4 - d := abs_of_nonneg (by linarith)
  have hE4 : |4 - d| ≤ 4 := by rw [hE]; linarith
  have hK : max (max K₁ K₂) 8 ≤ edgeScale M (4 - d) :=
    ((Real.le_log_iff_exp_le (by linarith)).2 hMe).trans (edgeU_scales hM1.le hE4).1
  simp only [max_le_iff] at hK
  obtain ⟨⟨hK1, hK2⟩, hK8⟩ := hK
  obtain ⟨P, hP0, hP⟩ := exists_pitch hM1.le
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈Real.exp (CN * edgeScale M (4 - d)) / P⌉₊ := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    have : (0 : ℝ) < P := by exact_mod_cast hP0
    exact Nat.ceil_pos.2 (by positivity)
  have : NeZero P := ⟨hP0.ne'⟩
  have : NeZero m := ⟨hm0.ne'⟩
  obtain ⟨hs1, hs2, hs3, -⟩ := pitch_side hM1 hE4 hCN5 hK8 hP hP0 hm
  obtain ⟨t, ht, n₀, hn⟩ := h M (4 - d) hM1 (by linarith) (by linarith) hK1 P m hP hm
  have hτ1 : edgeTau B₀ (CT * edgeScale M (4 - d)) (P * m) ≤ 1 := by
    refine Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) (add_nonneg ?_ ?_)))
    · exact mul_nonneg (by linarith) (by linarith)
    · have h1 : (1 : ℝ) ≤ ((P * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hP0 hm0
      exact Real.log_nonneg (by nlinarith)
  have hG := hret M (4 - d) hM1 hE4 hK2 P m hP hm t _ (max n₀ 1) ht (Real.exp_pos _) hτ1
    (le_max_right _ _) fun i j => hn (max n₀ 1) i j (le_max_left _ _)
  have hc : ((P * m * 1 : ℕ) : ℝ) = ((P * m : ℕ) : ℝ) := by rw [mul_one]
  refine ⟨P * m * 1, inferInstance, by rwa [mul_one], by rwa [hc], by rwa [hc], fun i j hij => ?_⟩
  rw [hc] at hij ⊢
  refine hG i j ?_
  unfold unitDist
  rwa [Nat.cast_one, div_one]

/-- **Proposition 16 [pr:upper]**, (P) [eq:upper]: both edges and every side. -/
theorem upper_stmt : UpperStmt := upper_of_gates upper_step marked_decay

end AndersonEdge
