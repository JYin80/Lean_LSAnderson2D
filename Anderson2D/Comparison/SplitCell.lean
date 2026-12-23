module

public import Anderson2D.Comparison.MaskLaw
public import Anderson2D.Variation.Experiment
public import Anderson2D.Sampling.Exposed
public import Anderson2D.Transmission.Resonant.Resonance
public import Anderson2D.Boundary.ShellMatrix
public import Anderson2D.Boundary.Transmission
public import Anderson2D.Scatter.Matrix

/-!
# The matched splitting of a cell choice

The cell choice with `n` ordinary copies of strength `σ(1 − τ)/n` and the residual `στ` of
§37.2.1, Proposition 26 with the height fixed by `(M, E)` before the root strengths, and
Proposition 27 [ph:small] for the matched splitting (the copy count fixed before the splitting).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
open Anderson2D.Sampling Anderson2D.Variation

noncomputable section

namespace Anderson2D.Comparison

/-- The cell choice with the profile of `cc` and the root strengths of §37.2.1: `n` ordinary
copies of strength `σ(1 - τ)/n` and the residual `στ`. -/
def splitCell {L : ℕ} (cc : CellChoice L) (σ τ : ℝ) (n : ℕ) : CellChoice L where
  fr := cc.fr
  v₀ := cc.v₀
  E := cc.E
  n := n + 1
  b := fun k => (copyStrengths σ τ n k).toNNReal

/-- Proposition 26 with the height `Y` fixed by `(M, E)` before the root strengths. -/
def CtBudgetOut' (χ : ℝ → ℝ) (κ C₀ C c D₁ D₂ Db cκ Cκ : ℝ) : Prop :=
  ∃ Cin Cbox : ℝ, 0 < Cin ∧ 0 < Cbox ∧ ∀ CN Cb' A₀ : ℝ, 0 < Cb' → Cb' < CN → 0 < A₀ →
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ cc₀ : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc₀ →
    ∃ Y : ℝ, cκ ≤ Y ∧ Y ≤ Cκ * Real.log M ∧ cκ * height M cc₀.E ≤ Y ∧
      Y ≤ Cκ * height M cc₀.E ∧
    ∀ cc : CellChoice (cellSide M), cc.E = cc₀.E → CellAdmissible κ C₀ C c M cc →
    ∀ (N : ℕ) [NeZero N], N = refSide M CN (trialMass M / Y) → ∀ c₀ : Site N,
    BudgetHyp (stdExposed χ M D₁ D₂ Db cc N c₀ fun _ => Measure.dirac (1, 0))
      (fun w => scatMatrix (torusHam N w.1) w.2 cc.E 0) Cin Cbox (trialMass M / Y) A₀
      (Real.log M) ⌈Real.exp (Cb' * (trialMass M / Y))⌉₊

/-- Proposition 27 with (41.1) for the matched splitting: the copy count `n₀` is fixed by the
profile, `Y`, `N` and the translate, and (41.1) holds at every `n ≥ n₀` for the cell law with
`n` ordinary copies. -/
def SmallEnergySplit : Prop :=
  ∀ χ : ℝ → ℝ, IsShiftCutoff χ → ∀ κ C₀ C c D₁ Db C₀' C₁ : ℝ, ∀ L₁ : ℕ,
    0 < κ → κ < 4 → 0 ≤ C₀ → 0 < C → 0 < c → C₀ + 5 < D₁ → 4 ≤ Db → 5 * Db + 3 ≤ C₀' →
    2 * C₀ + D₁ + 4 ≤ C₀' → ShellPathHyp (1 / 100) C₀' (κ / 4) 6 C₁ L₁ →
    ∃ D₂₀ : ℝ, 2 * C₀ + 5 ≤ D₂₀ ∧ ∀ D₂ : ℝ, D₂₀ ≤ D₂ →
    ∀ cY BY : ℝ, 0 < cY → 0 < BY → ∀ Cin Cbox : ℝ, 0 < Cin → 0 < Cbox →
    ∀ ε₀ : ℝ, 0 < ε₀ → ∃ CT : ℝ, 1 ≤ CT ∧ ∃ CN₀ : ℝ, 100 * (4 + CT) ≤ CN₀ ∧ 1 + 1 ≤ CN₀ ∧
    ∀ CN : ℝ, CN₀ ≤ CN → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
    ∀ Y : ℝ, cY ≤ Y → Y ≤ BY * Real.log M →
    ∀ (N : ℕ) [NeZero N], N = refSide M CN (trialMass M / Y) → ∀ c₀ : Site N,
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n →
    BudgetHyp (stdExposed χ M D₁ D₂ Db
        (splitCell cc (markProb M) (Real.exp (-passTime M CT CN (trialMass M / Y))) n) N c₀
        fun _ => Measure.dirac (1, 0))
      (fun w => scatMatrix (torusHam N w.1) w.2 cc.E 0) Cin Cbox (trialMass M / Y) 201
      (Real.log M) ⌈Real.exp (trialMass M / Y)⌉₊ →
    TerminalHyp (Experiment.mk χ M D₁ D₂ Db
        (splitCell cc (markProb M) (Real.exp (-passTime M CT CN (trialMass M / Y))) n) N c₀ n
        (Real.exp (-passTime M CT CN (trialMass M / Y))))
      (CT * (trialMass M / Y)) ε₀

/-- Lemma 25 at every bulk energy as an admissible cell choice with that energy. -/
theorem cellChoice_exists (κ : ℝ) (hκ : 0 < κ) :
    ∃ C c M₁ : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ M : ℝ, M₁ ≤ M → ∀ E : ℝ, |E| ≤ 4 - κ / 2 →
      ∃ cc : CellChoice (cellSide M), cc.E = E ∧ CellAdmissible κ C C c M cc := by
  obtain ⟨C, c, M₀, hC, hc, hres⟩ := resonance κ hκ
  refine ⟨C, c, max (max M₀ 1) (C ^ (200 / 3 : ℝ)), hC, hc, fun M hM E hE => ?_⟩
  have hM₀ : M₀ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMC : C ^ (200 / 3 : ℝ) ≤ M := (le_max_right _ _).trans hM
  obtain ⟨v, a, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hres M hM₀ E hE
  have hC0 : 0 < C := by linarith
  have hCM : C * M ^ (-(3 / 200) : ℝ) ≤ 1 := by
    have h9 : M ^ (-(3 / 200) : ℝ) ≤ (C ^ (200 / 3 : ℝ)) ^ (-(3 / 200) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hC0 _) hMC (by norm_num)
    rw [← Real.rpow_mul hC0.le, show (200 / 3 : ℝ) * (-(3 / 200)) = -1 by norm_num,
      Real.rpow_neg_one] at h9
    calc C * M ^ (-(3 / 200) : ℝ) ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left h9 hC0.le
      _ = 1 := mul_inv_cancel₀ hC0.ne'
  have hpot : ∀ x, |v x| ≤ 1 := fun x => by
    have hvx : v x ^ 2 ≤ 1 := by
      calc v x ^ 2 ≤ ∑ y, v y ^ 2 :=
            Finset.single_le_sum (f := fun y => v y ^ 2) (fun y _ => sq_nonneg _)
              (Finset.mem_univ x)
        _ ≤ calRoot (cellSide M) v E ^ 2 + ∑ y, v y ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
        _ ≤ C * M ^ (-(3 / 200) : ℝ) := h5
        _ ≤ 1 := hCM
    exact (sq_le_one_iff_abs_le_one _).1 hvx
  refine ⟨⟨exFrame, v, E, 1, fun _ => (markProb M).toNNReal⟩, rfl,
    ⟨hE, ⟨a, ⟨h2, h1, hpot, h3, h4, h8⟩⟩, h5, h6, h7, ?_⟩⟩
  simp only [Finset.univ_unique, Finset.sum_singleton]
  exact Real.coe_toNNReal _ (Real.exp_pos _).le

/-- The splitting of §37.2.1 keeps admissibility for `τ ∈ [0, 1]` and `n ≥ 1`. -/
theorem splitCell_admissible {κ C₀ C c M τ : ℝ} {cc : CellChoice (cellSide M)}
    (h : CellAdmissible κ C₀ C c M cc) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    CellAdmissible κ C₀ C c M (splitCell cc (markProb M) τ n) where
  energy := h.energy
  data := h.data
  cost := h.cost
  resp_lower := h.resp_lower
  resp_upper := h.resp_upper
  strengths := by
    have hσ : 0 ≤ markProb M := (Real.exp_pos _).le
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    change ∑ k : Fin (n + 1), ((copyStrengths (markProb M) τ n k).toNNReal : ℝ) = markProb M
    rw [Fin.sum_univ_castSucc]
    have h1 : ∀ i : Fin n, ((copyStrengths (markProb M) τ n
        ((Fin.castSucc i : Fin (n + 1)) : ℕ)).toNNReal : ℝ) = markProb M * (1 - τ) / n := by
      intro i
      have he : copyStrengths (markProb M) τ n ((Fin.castSucc i : Fin (n + 1)) : ℕ) =
          markProb M * (1 - τ) / n := by
        simp [copyStrengths, i.isLt]
      rw [he, Real.coe_toNNReal _
        (div_nonneg (mul_nonneg hσ (by linarith)) (Nat.cast_nonneg _))]
    have h2 : ((copyStrengths (markProb M) τ n ((Fin.last n : Fin (n + 1)) : ℕ)).toNNReal : ℝ) =
        markProb M * τ := by
      have he : copyStrengths (markProb M) τ n ((Fin.last n : Fin (n + 1)) : ℕ) =
          markProb M * τ := by
        simp [copyStrengths]
      rw [he, Real.coe_toNNReal _ (mul_nonneg hσ hτ0)]
    rw [Finset.sum_congr rfl fun i _ => h1 i, h2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

/-- The split cell choice has the root strengths `CopySplit σ τ n`. -/
theorem splitCell_copySplit {L : ℕ} (cc : CellChoice L) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (n : ℕ) : CopySplit σ τ n (splitCell cc σ τ n) := by
  refine ⟨rfl, fun k => ?_⟩
  change ((copyStrengths σ τ n k).toNNReal : ℝ) = copyStrengths σ τ n k
  apply Real.coe_toNNReal
  unfold copyStrengths
  split_ifs
  · exact div_nonneg (mul_nonneg hσ (by linarith)) (Nat.cast_nonneg _)
  · exact mul_nonneg hσ hτ0

end Anderson2D.Comparison
