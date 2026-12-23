module

public import Anderson2D.Assign.Defs
public import Anderson2D.Host.Cost

/-!
# The average test

(27.7) [low:C:7] and (28.7) [low:M:7]: the average of the squared displacements over a family.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

section Average

variable {I : Type} [Fintype I]

/-- One member of the average of its level is at most `Ψ`, because all summands are
nonnegative. -/
private lemma average_term_le (lev : I → ℕ) (Fv : I → ℝ) (i : I) :
    ((Finset.univ.filter fun i' => lev i' = lev i).card : ℝ)⁻¹ * Real.exp (Fv i / 8) ≤
      psi lev Fv := by
  classical
  unfold psi
  refine le_trans ?_ (Finset.single_le_sum (fun r _ => by positivity)
    (Finset.mem_image_of_mem lev (Finset.mem_univ i)))
  refine mul_le_mul (le_of_eq (by congr)) ?_ (Real.exp_pos _).le (by positivity)
  exact Finset.single_le_sum (f := fun i' => Real.exp (Fv i' / 8))
    (fun _ _ => (Real.exp_pos _).le) (by simp)

/-- `Ψ` is positive for a nonempty family. -/
private lemma average_psi_pos [Nonempty I] (lev : I → ℕ) (Fv : I → ℝ) : 0 < psi lev Fv := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  refine lt_of_lt_of_le (mul_pos (inv_pos.2 ?_) (Real.exp_pos _)) (average_term_le lev Fv i)
  exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, by simp⟩)

/-- `Ψ` of the zero cost is the number of levels. -/
private lemma average_psi_zero (lev : I → ℕ) :
    psi lev (fun _ => 0) = (Finset.univ.image lev).card := by
  classical
  unfold psi
  rw [Finset.cast_card]
  refine Finset.sum_congr (by congr) fun r hr => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
  simp only [zero_div, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨i, by simp⟩))

/-- Markov's inequality for the average test. -/
theorem average_markov {ι : Type} [Fintype ι] [Nonempty I] (lev : I → ℕ) (Fv : I → ℝ)
    (σ : I → Measure (ι → ℝ)) (hσ : ∀ i, σ i ≤ stdGauss ι)
    (hm : ∀ i, ENNReal.ofReal (1 / 2) ≤ σ i Set.univ) (C₂ : ℝ) (hC : 0 < C₂) :
    (stdGauss ι).real {z | C₂ * psi lev Fv < psi lev fun i => Fv i + Host.cost (σ i) z} ≤
      Host.costConst (1 / 2) / C₂ := by
  classical
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hb : ∀ i, Integrable (fun z => Real.exp (Host.cost (σ i) z / 8)) (stdGauss ι) ∧
      ∫ z, Real.exp (Host.cost (σ i) z / 8) ∂stdGauss ι ≤ Host.costConst (1 / 2) := fun i => by
    obtain ⟨-, -, h3, h4⟩ := Host.gaussCost_bound (σ i) (hσ i) (1 / 2)
      ⟨by norm_num, by norm_num⟩ (hm i)
    exact ⟨h3, h4⟩
  have hsplit : ∀ i z, Real.exp ((Fv i + Host.cost (σ i) z) / 8) =
      Real.exp (Fv i / 8) * Real.exp (Host.cost (σ i) z / 8) := fun i z => by
    rw [← Real.exp_add, add_div]
  have hterm : ∀ i, Integrable (fun z => Real.exp ((Fv i + Host.cost (σ i) z) / 8))
      (stdGauss ι) := fun i => by
    simp_rw [hsplit]
    exact (hb i).1.const_mul _
  have hint : Integrable (fun z => psi lev fun i => Fv i + Host.cost (σ i) z) (stdGauss ι) := by
    unfold psi
    exact integrable_finsetSum _ fun r _ => (integrable_finsetSum _ fun i _ => hterm i).const_mul _
  have hle : ∫ z, (psi lev fun i => Fv i + Host.cost (σ i) z) ∂stdGauss ι ≤
      Host.costConst (1 / 2) * psi lev Fv := by
    unfold psi
    rw [integral_finsetSum _ fun r _ => (integrable_finsetSum _ fun i _ => hterm i).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hterm i,
      mul_left_comm (Host.costConst (1 / 2)), Finset.mul_sum _ _ (Host.costConst (1 / 2))]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    simp_rw [hsplit]
    rw [integral_const_mul, mul_comm (Host.costConst (1 / 2))]
    exact mul_le_mul_of_nonneg_left (hb i).2 (Real.exp_pos _).le
  have hpos : 0 < psi lev Fv := average_psi_pos lev Fv
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := stdGauss ι)
    (ae_of_all _ fun z => (average_psi_pos lev fun i => Fv i + Host.cost (σ i) z).le) hint
    (C₂ * psi lev Fv)
  have hsub : (stdGauss ι).real
        {z | C₂ * psi lev Fv < psi lev fun i => Fv i + Host.cost (σ i) z} ≤
      (stdGauss ι).real
        {z | C₂ * psi lev Fv ≤ psi lev fun i => Fv i + Host.cost (σ i) z} :=
    measureReal_mono (fun z (hz : _ < _) => hz.le) (measure_ne_top _ _)
  refine hsub.trans ?_
  rw [le_div_iff₀ hC]
  refine le_of_mul_le_mul_right ?_ hpos
  calc _ = C₂ * psi lev Fv * (stdGauss ι).real
          {z | C₂ * psi lev Fv ≤ psi lev fun i => Fv i + Host.cost (σ i) z} := by ring
    _ ≤ _ := hmk.trans hle

/-- The logarithmic bound (27.7) [low:C:7] on the success of the tests of `m` stages. -/
theorem average_cost [Nonempty I] (lev : I → ℕ) (Fv : ℕ → I → ℝ) (h0 : ∀ i, Fv 0 i = 0) (C₂ : ℝ)
    (hC : 1 ≤ C₂) (m : ℕ) (h : ∀ j < m, psi lev (Fv (j + 1)) ≤ C₂ * psi lev (Fv j)) (i : I) :
    Fv m i / 8 ≤ Real.log (Nat.card {i' // lev i' = lev i}) +
      Real.log (Nat.card (Set.range lev)) + m * Real.log C₂ := by
  classical
  have hC0 : 0 < C₂ := zero_lt_one.trans_le hC
  have hn : Nat.card {i' // lev i' = lev i} =
      (Finset.univ.filter fun i' => lev i' = lev i).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hL : Nat.card (Set.range lev) = (Finset.univ.image lev).card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card', Set.toFinset_range]
  rw [hn, hL]
  have hnpos : (0 : ℝ) < (Finset.univ.filter fun i' => lev i' = lev i).card :=
    Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, by simp⟩)
  have hLpos : (0 : ℝ) < (Finset.univ.image lev).card :=
    Nat.cast_pos.2 (Finset.card_pos.2 ⟨lev i, Finset.mem_image_of_mem lev (Finset.mem_univ i)⟩)
  have hstart : psi lev (Fv 0) = (Finset.univ.image lev).card := by
    rw [show Fv 0 = fun _ => 0 from funext h0, average_psi_zero]
  have hpow : ∀ j ≤ m, psi lev (Fv j) ≤ C₂ ^ j * (Finset.univ.image lev).card := by
    intro j
    induction j with
    | zero => intro _; rw [hstart, pow_zero, one_mul]
    | succ j ih =>
      intro hj
      calc psi lev (Fv (j + 1)) ≤ C₂ * psi lev (Fv j) := h j (by omega)
        _ ≤ C₂ * (C₂ ^ j * (Finset.univ.image lev).card) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) hC0.le
        _ = C₂ ^ (j + 1) * (Finset.univ.image lev).card := by ring
  have hkey := (average_term_le lev (Fv m) i).trans (hpow m le_rfl)
  rw [inv_mul_le_iff₀ hnpos] at hkey
  have hlog := Real.log_le_log (Real.exp_pos _) hkey
  rw [Real.log_exp, Real.log_mul hnpos.ne' (mul_pos (pow_pos hC0 _) hLpos).ne',
    Real.log_mul (pow_pos hC0 _).ne' hLpos.ne', Real.log_pow] at hlog
  linarith

end Average

end Anderson2D.Assign
