module

public import AndersonEdge.Centers.Boxes

/-!
# The weights and the moved sites

§36.2 [inw:30.2]: twice the absolute signed sum on a box plus a floor, and the rows and columns of
the moved sites in the weighted matrix.
-/

@[expose] public section

open Finset Matrix
open AndersonEdge.Packet AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l : ℕ} {κ ι : Type}

/-- The weight `w_j = 2|∑_{x ∈ j} d_x| + e^{−J₀/2}` of a box, §36.2 [inw:30.2]. It reads the
diagonal and the box, not the site in the box. -/
def centerWeight (B : BoxFam l ι) (J₀ : ℝ) (d : Site l → ℝ) (j : ι) : ℝ :=
  2 * |B.sum d j| + Real.exp (-(J₀ / 2))

/-- The floor of the weights, §36.2 [inw:30.2], and the bound `|∑_{x ∈ j} d_x| + 5σ ≤ w_j` that
§40 [inw:34] reads for the real shifts. -/
theorem centerWeight_low (B : BoxFam l ι) {J₀ : ℝ} (hJ : 0 ≤ J₀) (d : Site l → ℝ) (j : ι) :
    Real.exp (-(J₀ / 2)) ≤ centerWeight B J₀ d j ∧ 0 < centerWeight B J₀ d j ∧
      Real.posLog (centerWeight B J₀ d j)⁻¹ ≤ J₀ / 2 ∧ |B.sum d j| ≤ centerWeight B J₀ d j / 2 ∧
      ∀ σ : ℝ, 5 * σ ≤ Real.exp (-(J₀ / 2)) → |B.sum d j| + 5 * σ ≤ centerWeight B J₀ d j := by
  have hf : 0 < Real.exp (-(J₀ / 2)) := Real.exp_pos _
  have hs : 0 ≤ |B.sum d j| := abs_nonneg _
  have hw : Real.exp (-(J₀ / 2)) ≤ centerWeight B J₀ d j := by
    unfold centerWeight; linarith
  have hw0 : 0 < centerWeight B J₀ d j := hf.trans_le hw
  refine ⟨hw, hw0, ?_, ?_, fun σ hσ => ?_⟩
  · have h1 := Real.log_le_log hf hw
    rw [Real.log_exp] at h1
    rw [Real.posLog_def]
    refine max_le (show (0 : ℝ) ≤ J₀ / 2 by linarith) ?_
    change Real.log (centerWeight B J₀ d j)⁻¹ ≤ J₀ / 2
    rw [Real.log_inv]
    linarith
  · unfold centerWeight; linarith
  · unfold centerWeight; linarith

variable [NeZero l]

/-- The sum and the maximum of the weights, §36.2 [inw:30.2]. -/
theorem centerWeight_sum {h Lc H₀ J₀ : ℝ} {A : BoxFam l κ} [Fintype ι] {B : BoxFam l ι}
    (hB : CenterBoxes h Lc H₀ A B) (d : Site l → ℝ) (S : Finset ι) :
    ∑ j ∈ S, centerWeight B J₀ d j ≤ (2 * ∑ x, |d x|) + S.card * Real.exp (-(J₀ / 2)) ∧
      ∀ Cq : ℝ, 0 < h → 2 ≤ Lc → 0 ≤ Cq → LocalDiag h Cq d → h < Real.exp (-H₀) →
        ∀ j, centerWeight B J₀ d j ≤ 4 * √Cq * Real.exp (-Lc) + Real.exp (-(J₀ / 2)) := by
  refine ⟨?_, fun Cq hh hL hC hloc hfine j => ?_⟩
  · have h1 : ∑ j ∈ S, |B.sum d j| ≤ ∑ x, |d x| :=
      (sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans (boxes_sum hB d).1
    unfold centerWeight
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    linarith
  · have h1 := (boxes_sum hB d).2 Cq hh hL hC hloc hfine j
    unfold centerWeight
    linarith

end AndersonEdge
