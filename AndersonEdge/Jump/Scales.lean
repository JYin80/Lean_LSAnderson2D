module

public import AndersonEdge.Lower.Levels
public import AndersonEdge.Select.Numbers

/-!
# The scale rows of the change

(35.1) [eq:I1] and the relations of §35 [sec:compress]: with the logarithm
`b = C(1 + √i + log u)`, every constant multiple of `b` is at most `L/32` for large `u`.
-/

@[expose] public section

open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The logarithm of the bounds (35.7) [eq:I8] at the time `i`: `b = C(1 + √i + log u)`. -/
def jumpLog (C u : ℝ) : ℝ := C * (1 + √(insertTime u) + Real.log u)

/-- The rows of the scales at a tolerance `η`: `log u ≥ 1`, `√i + log u ≤ ηL`, `60 log u ≤ ηi`,
`i ≤ ηL²`, `L ≤ ηH₀`, `L ≤ ηi`, `i ≤ ηT₁` and `i ≤ ηH_act` for large `u`. -/
private theorem scales_rows {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ u : ℝ, u₀ ≤ u → 1 ≤ Real.log u ∧ √(insertTime u) + Real.log u ≤ η * listCost u ∧
      60 * Real.log u ≤ η * insertTime u ∧ insertTime u ≤ η * listCost u ^ 2 ∧
      listCost u ≤ η * sizeCut u ∧ listCost u ≤ η * insertTime u ∧
      insertTime u ≤ η * ordScale u 1 ∧ insertTime u ≤ η * selAct u := by
  obtain ⟨v, hv⟩ := scaleOrder_eventually 0 hη
  refine ⟨max v 2, le_max_right _ _, fun u hu => ?_⟩
  have S := hv u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := S.size_pos
  have r1 := S.warm_insert
  have r2 := S.insert_list
  have r3 := S.list_insert
  have r4 := S.insert_sq
  have r5 := S.list_size
  have r6 := S.size_var
  have r7 := S.var_first
  have r8 := S.first_floor
  simp only [pow_zero, one_mul] at r1 r2 r3 r4 r5 r6 r7 r8
  have hsq : listCost u ^ 2 = sizeCut u := by
    unfold listCost sizeCut
    rw [← Real.rpow_mul_natCast hu0.le]
    congr 1
    push_cast
    ring
  have hact : actFloor u = selAct u := by
    unfold actFloor selAct scaleD
    rw [← Real.rpow_mul hu0.le]
    norm_num
  have p1 : 0 ≤ sizeCut u := Real.rpow_nonneg hu0.le _
  have p2 : 0 ≤ varCost u := Real.rpow_nonneg hu0.le _
  have p3 : 0 ≤ ordScale u 1 := Real.rpow_nonneg (Real.rpow_nonneg hu0.le _) _
  have p4 : 0 ≤ actFloor u := Real.rpow_nonneg (Real.rpow_nonneg hu0.le _) _
  have q1 : η * sizeCut u ≤ sizeCut u := mul_le_of_le_one_left p1 hη1
  have q2 : η * varCost u ≤ varCost u := mul_le_of_le_one_left p2 hη1
  have hT : insertTime u ≤ η * ordScale u 1 := by
    rw [hsq] at r4
    linarith
  have q3 : η * ordScale u 1 ≤ η * (η * actFloor u) := mul_le_mul_of_nonneg_left r8 hη.le
  have q4 : η * (η * actFloor u) ≤ η * actFloor u :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left p4 hη1) hη.le
  refine ⟨S.one_le_log, r2, r1, r4, r5, r3, hT, ?_⟩
  rw [← hact]
  linarith

/-- (35.1) [eq:I1] with the constants: for `u ≥ u₀(C, C₀)`, `C₀b ≤ L/32`, `L + 2 ≤ H₀`, `L ≥ 3`,
`120 log u + 2 ≤ i ≤ L²`, `Ci ≤ H_act`, `C(1 + i) ≤ T₁`, and `b + 3 ≤ i`, so that the constant of a
bound `e^{1 + i}` does not depend on `C`. -/
theorem jump_scales (C C₀ : ℝ) (hC : 1 ≤ C) (hC₀ : 1 ≤ C₀) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    C₀ * jumpLog C u ≤ listCost u / 32 ∧ listCost u + 2 ≤ sizeCut u ∧ 3 ≤ listCost u ∧
      120 * Real.log u + 2 ≤ insertTime u ∧ insertTime u ≤ listCost u ^ 2 ∧
      C * insertTime u ≤ selAct u ∧ C * (1 + insertTime u) ≤ ordScale u 1 ∧
      jumpLog C u + 3 ≤ insertTime u := by
  have hP : 1 ≤ C * C₀ := one_le_mul_of_one_le_of_one_le hC hC₀
  have hP0 : 0 < 64 * (C * C₀) := by linarith
  have hη : 0 < (64 * (C * C₀))⁻¹ := inv_pos.2 hP0
  have hη64 : (64 * (C * C₀))⁻¹ ≤ 1 / 64 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hηP : 64 * (C * C₀) * (64 * (C * C₀))⁻¹ = 1 := mul_inv_cancel₀ hP0.ne'
  have hηC : 2 * C * (64 * (C * C₀))⁻¹ ≤ 1 := by
    rw [← hηP]
    refine mul_le_mul_of_nonneg_right ?_ hη.le
    have := mul_le_mul_of_nonneg_left hC₀ (show 0 ≤ C by linarith)
    linarith
  obtain ⟨u₀, hu₀, H⟩ := scales_rows hη (by linarith)
  refine ⟨u₀, hu₀, fun u hu => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := H u hu
  generalize (64 * (C * C₀))⁻¹ = η at *
  have hu0 : 0 ≤ u := by linarith
  have hL : 0 ≤ listCost u := Real.rpow_nonneg hu0 _
  have hi : 0 ≤ insertTime u := Real.rpow_nonneg hu0 _
  have hH : 0 ≤ sizeCut u := Real.rpow_nonneg hu0 _
  have hA : 0 ≤ selAct u := Real.rpow_nonneg hu0 _
  have hT : 0 ≤ ordScale u 1 := Real.rpow_nonneg (Real.rpow_nonneg hu0 _) _
  have hs : 0 ≤ √(insertTime u) := Real.sqrt_nonneg _
  have e1 : η * listCost u ≤ 1 / 64 * listCost u := mul_le_mul_of_nonneg_right hη64 hL
  have e2 : η * insertTime u ≤ 1 / 64 * insertTime u := mul_le_mul_of_nonneg_right hη64 hi
  have e3 : η * sizeCut u ≤ 1 / 64 * sizeCut u := mul_le_mul_of_nonneg_right hη64 hH
  have e4 : η * listCost u ^ 2 ≤ 1 / 64 * listCost u ^ 2 :=
    mul_le_mul_of_nonneg_right hη64 (sq_nonneg _)
  have hb0 : 0 ≤ jumpLog C u := by
    unfold jumpLog
    exact mul_nonneg (by linarith) (by linarith)
  have hb : C₀ * jumpLog C u ≤ listCost u / 32 := by
    have k1 : 1 + √(insertTime u) + Real.log u ≤ 2 * (η * listCost u) := by linarith
    have k2 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ C * C₀ by linarith)
    calc C₀ * jumpLog C u = C * C₀ * (1 + √(insertTime u) + Real.log u) := by
          unfold jumpLog
          ring
      _ ≤ C * C₀ * (2 * (η * listCost u)) := k2
      _ = 64 * (C * C₀) * η * (listCost u / 32) := by ring
      _ = listCost u / 32 := by rw [hηP, one_mul]
  have hb1 : jumpLog C u ≤ C₀ * jumpLog C u := le_mul_of_one_le_left hb0 hC₀
  have a1 : 2 * C * insertTime u ≤ ordScale u 1 := by
    have k := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 2 * C by linarith)
    have k' := mul_le_mul_of_nonneg_right hηC hT
    linarith
  have a2 : 2 * C * insertTime u ≤ selAct u := by
    have k := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 2 * C by linarith)
    have k' := mul_le_mul_of_nonneg_right hηC hA
    linarith
  have a3 : 0 ≤ C * insertTime u := mul_nonneg (by linarith) hi
  have a4 : C * 1 ≤ C * insertTime u := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine ⟨hb, by linarith, by linarith, by linarith, ?_, by linarith, by linarith, by linarith⟩
  have := sq_nonneg (listCost u)
  linarith

/-- The unit ball in `ρ` at the elapsed time `r ≤ i + 1` has the scaled radius
`hℓ = ue^{r/2} ≤ e^{100i}`, §35.1 [sub:compress-2]. -/
theorem jump_radius : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u r : ℝ, u₀ ≤ u → r ≤ insertTime u + 1 →
    u * Real.exp (r / 2) ≤ Real.exp (100 * insertTime u) := by
  obtain ⟨u₀, hu₀, H⟩ := jump_scales 1 1 le_rfl le_rfl
  refine ⟨u₀, hu₀, fun u r hu hr => ?_⟩
  obtain ⟨-, -, -, h4, -⟩ := H u hu
  have hu0 : 0 < u := by linarith
  have hl : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  calc u * Real.exp (r / 2) = Real.exp (Real.log u + r / 2) := by
        rw [Real.exp_add, Real.exp_log hu0]
    _ ≤ Real.exp (100 * insertTime u) := Real.exp_le_exp.2 (by linarith)

end AndersonEdge
