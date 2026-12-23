module

public import Anderson2D.Variation.Closure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# The triangle excess and the signed linear term, §41.1.4–§41.1.5

The triangle excess (41.7) of the logarithmic weights for a symmetric nonnegative array, the row
energy, row centroid and centroid ratio of vector data, and the bound of §41.1.5 on the signed
linear term `U₀ = B[ωμ]B`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

section Triangle

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `q log₊(a/h(q)) ≤ a` for `q > 0` and `0 ≤ a ≤ 1`, with `h(q) = q/(1+q)`: the single-entry
bound `q_ij log₊(h_ik/h_ij) ≤ C h_ik` of (41.7) [eq:H-ratio], with `C = 1`. -/
private theorem tri_key {q a : ℝ} (hq : 0 < q) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    q * Real.posLog (a / (q / (1 + q))) ≤ a := by
  have h1 : a / (q / (1 + q)) = a * (1 + q) / q := by field_simp
  rw [h1]
  have hy0 : 0 ≤ a * (1 + q) / q := by positivity
  by_cases hy : a * (1 + q) / q ≤ 1
  · have h0 : Real.posLog (a * (1 + q) / q) = 0 :=
      (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg hy0]; exact hy)
    rw [h0, mul_zero]
    exact ha0
  · push Not at hy
    have hlog : Real.posLog (a * (1 + q) / q) = Real.log (a * (1 + q) / q) :=
      Real.posLog_eq_log (by rw [abs_of_nonneg hy0]; exact hy.le)
    rw [hlog]
    have hpos : 0 < a * (1 + q) / q := lt_trans one_pos hy
    have hl := Real.log_le_sub_one_of_pos hpos
    have e : q * (a * (1 + q) / q - 1) = a * (1 + q) - q := by field_simp
    calc q * Real.log (a * (1 + q) / q) ≤ q * (a * (1 + q) / q - 1) :=
          mul_le_mul_of_nonneg_left hl hq.le
      _ = a * (1 + q) - q := e
      _ ≤ a := by nlinarith

section Rows

variable {W : ι → ι → ℝ}

omit [DecidableEq ι] in
private theorem tri_alpha_nonneg (hW : ∀ i k, 0 ≤ W i k) (i : ι) : 0 ≤ wAlpha W i :=
  Finset.sum_nonneg fun k _ => hW i k

omit [DecidableEq ι] in
private theorem tri_le_alpha (hW : ∀ i k, 0 ≤ W i k) (i k : ι) : W i k ≤ wAlpha W i :=
  Finset.single_le_sum (f := fun k => W i k) (fun k _ => hW i k) (Finset.mem_univ k)

omit [DecidableEq ι] in
private theorem tri_q_nonneg (hW : ∀ i k, 0 ≤ W i k) (i k : ι) : 0 ≤ wQ W i k :=
  div_nonneg (hW i k) (mul_nonneg (tri_alpha_nonneg hW i) (tri_alpha_nonneg hW k))

omit [DecidableEq ι] in
private theorem tri_h_nonneg (hW : ∀ i k, 0 ≤ W i k) (i k : ι) : 0 ≤ wH W i k :=
  div_nonneg (tri_q_nonneg hW i k) (by linarith [tri_q_nonneg hW i k])

omit [DecidableEq ι] in
private theorem tri_h_le_one (hW : ∀ i k, 0 ≤ W i k) (i k : ι) : wH W i k ≤ 1 := by
  have h0 := tri_q_nonneg hW i k
  unfold wH
  rw [div_le_one (by linarith)]
  linarith

omit [DecidableEq ι] in
/-- `α_i α_k h_ik ≤ W_ik`, used in (41.7). -/
private theorem tri_alpha_h_le (hW : ∀ i k, 0 ≤ W i k) (i k : ι) :
    wAlpha W i * wAlpha W k * wH W i k ≤ W i k := by
  have h0 := tri_q_nonneg hW i k
  have hh : wH W i k ≤ wQ W i k := by
    unfold wH
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hA := tri_alpha_nonneg hW i
  have hB := tri_alpha_nonneg hW k
  have hq : wAlpha W i * wAlpha W k * wQ W i k ≤ W i k := by
    by_cases hz : wAlpha W i * wAlpha W k = 0
    · rw [hz, zero_mul]; exact hW i k
    · unfold wQ
      rw [mul_div_cancel₀ _ hz]
  calc wAlpha W i * wAlpha W k * wH W i k ≤ wAlpha W i * wAlpha W k * wQ W i k :=
        mul_le_mul_of_nonneg_left hh (mul_nonneg hA hB)
    _ ≤ W i k := hq

omit [DecidableEq ι] in
/-- `Σ_j α_j q_jk ≤ 1` for a symmetric nonnegative array (the identity `Σ_j α_j q_jk = 1`
of (41.7) [eq:H-ratio] when `α_k > 0`). -/
private theorem tri_sum_alpha_q (hW : ∀ i k, 0 ≤ W i k) (hsym : ∀ i k, W i k = W k i) (k : ι) :
    ∑ j, wAlpha W j * wQ W j k ≤ 1 := by
  have hterm : ∀ j, wAlpha W j * wQ W j k = W j k / wAlpha W k := by
    intro j
    by_cases hj : wAlpha W j = 0
    · have : W j k = 0 :=
        le_antisymm (hj ▸ tri_le_alpha hW j k) (hW j k)
      rw [hj, this]; simp
    · unfold wQ
      rw [← mul_div_assoc, mul_div_mul_left _ _ hj]
  simp_rw [hterm]
  rw [← Finset.sum_div]
  have hs : ∑ j, W j k = wAlpha W k := by
    unfold wAlpha
    exact Finset.sum_congr rfl fun j _ => hsym j k
  rw [hs]
  by_cases hk : wAlpha W k = 0
  · rw [hk]; simp
  · rw [div_self hk]

omit [DecidableEq ι] in
private theorem tri_q_symm (hsym : ∀ i k, W i k = W k i) (i k : ι) : wQ W i k = wQ W k i := by
  unfold wQ
  rw [hsym i k, mul_comm]

omit [DecidableEq ι] in
/-- The pointwise bound behind (41.7) [eq:H-ratio] for one triple `(j, i, k)`. -/
private theorem tri_term (hW : ∀ i k, 0 ≤ W i k) (hsym : ∀ i k, W i k = W k i)
    {w : ι → ι → ℝ} (hw : ∀ i k, 0 ≤ w i k) (j i k : ι) :
    wAlpha W j * wP W j i * wP W j k * w i k *
        (Real.posLog (wH W i k / wH W i j) + Real.posLog (wH W i k / wH W j k)) ≤
      w i k * (wAlpha W i * wAlpha W k * wH W i k) *
        (wAlpha W j * wQ W j k + wAlpha W j * wQ W i j) := by
  have hAi := tri_alpha_nonneg hW i
  have hAj := tri_alpha_nonneg hW j
  have hAk := tri_alpha_nonneg hW k
  have hrhs : 0 ≤ w i k * (wAlpha W i * wAlpha W k * wH W i k) *
      (wAlpha W j * wQ W j k + wAlpha W j * wQ W i j) := by
    have := tri_h_nonneg hW i k
    have := tri_q_nonneg hW j k
    have := tri_q_nonneg hW i j
    have := hw i k
    positivity
  by_cases hz : W j i = 0 ∨ W j k = 0
  · have hc : wP W j i * wP W j k = 0 := by
      rcases hz with hz | hz
      · simp [wP, hz]
      · simp [wP, hz]
    have : wAlpha W j * wP W j i * wP W j k * w i k *
        (Real.posLog (wH W i k / wH W i j) + Real.posLog (wH W i k / wH W j k)) = 0 := by
      calc _ = wAlpha W j * (wP W j i * wP W j k) * w i k *
            (Real.posLog (wH W i k / wH W i j) + Real.posLog (wH W i k / wH W j k)) := by ring
        _ = 0 := by rw [hc]; ring
    rw [this]; exact hrhs
  · push Not at hz
    have hji : 0 < W j i := lt_of_le_of_ne (hW j i) (Ne.symm hz.1)
    have hjk : 0 < W j k := lt_of_le_of_ne (hW j k) (Ne.symm hz.2)
    have hAj' : 0 < wAlpha W j := lt_of_lt_of_le hji (tri_le_alpha hW j i)
    have hAi' : 0 < wAlpha W i := lt_of_lt_of_le (by rw [hsym i j]; exact hji)
      (tri_le_alpha hW i j)
    have hAk' : 0 < wAlpha W k := lt_of_lt_of_le (by rw [hsym k j]; exact hjk)
      (tri_le_alpha hW k j)
    have hqij : 0 < wQ W i j := by
      unfold wQ
      exact div_pos (by rw [hsym i j]; exact hji) (mul_pos hAi' hAj')
    have hqjk : 0 < wQ W j k := by
      unfold wQ
      exact div_pos hjk (mul_pos hAj' hAk')
    have hcoef : wAlpha W j * wP W j i * wP W j k =
        wAlpha W i * wAlpha W j * wAlpha W k * wQ W i j * wQ W j k := by
      unfold wP wQ
      rw [hsym j i]
      field_simp
    have e1 := tri_key hqij (tri_h_nonneg hW i k) (tri_h_le_one hW i k)
    have e2 := tri_key hqjk (tri_h_nonneg hW i k) (tri_h_le_one hW i k)
    have hH1 : wH W i j = wQ W i j / (1 + wQ W i j) := rfl
    have hH2 : wH W j k = wQ W j k / (1 + wQ W j k) := rfl
    rw [← hH1] at e1
    rw [← hH2] at e2
    have hL1 := Real.posLog_nonneg (x := wH W i k / wH W i j)
    have hL2 := Real.posLog_nonneg (x := wH W i k / wH W j k)
    have hh := tri_h_nonneg hW i k
    have hwik := hw i k
    set L1 := Real.posLog (wH W i k / wH W i j)
    set L2 := Real.posLog (wH W i k / wH W j k)
    set qij := wQ W i j
    set qjk := wQ W j k
    set h := wH W i k
    have hc0 : 0 ≤ wAlpha W i * wAlpha W j * wAlpha W k * w i k := by positivity
    calc wAlpha W j * wP W j i * wP W j k * w i k * (L1 + L2)
        = (wAlpha W i * wAlpha W j * wAlpha W k * w i k) *
            (qjk * (qij * L1) + qij * (qjk * L2)) := by rw [hcoef]; ring
      _ ≤ (wAlpha W i * wAlpha W j * wAlpha W k * w i k) * (qjk * h + qij * h) := by
          apply mul_le_mul_of_nonneg_left _ hc0
          have := mul_le_mul_of_nonneg_left e1 hqjk.le
          have := mul_le_mul_of_nonneg_left e2 hqij.le
          linarith
      _ = _ := by ring

end Rows

/-- (41.7): for any symmetric `W ≥ 0` and any `w ≥ 0`,
`Σ_{jik} α_j P_ji P_jk w_ik (log₊(h_ik/h_ij) + log₊(h_ik/h_jk)) ≤ C Σ_ik W_ik w_ik`. -/
theorem triangle_excess :
    ∃ C : ℝ, 0 < C ∧ ∀ (W w : ι → ι → ℝ), (∀ i k, 0 ≤ W i k) → (∀ i k, W i k = W k i) →
      (∀ i k, 0 ≤ w i k) →
      ∑ j, ∑ i, ∑ k, wAlpha W j * wP W j i * wP W j k * w i k *
          (Real.posLog (wH W i k / wH W i j) + Real.posLog (wH W i k / wH W j k)) ≤
        C * ∑ i, ∑ k, W i k * w i k := by
  refine ⟨2, two_pos, fun W w hW hsym hw => ?_⟩
  have hs1 := tri_sum_alpha_q hW hsym
  have hs2 : ∀ i, ∑ j, wAlpha W j * wQ W i j ≤ 1 := fun i => by
    simp_rw [tri_q_symm hsym i]
    exact hs1 i
  calc ∑ j, ∑ i, ∑ k, wAlpha W j * wP W j i * wP W j k * w i k *
          (Real.posLog (wH W i k / wH W i j) + Real.posLog (wH W i k / wH W j k))
      ≤ ∑ j, ∑ i, ∑ k, w i k * (wAlpha W i * wAlpha W k * wH W i k) *
          (wAlpha W j * wQ W j k + wAlpha W j * wQ W i j) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          tri_term hW hsym hw j i k
    _ = ∑ i, ∑ k, w i k * (wAlpha W i * wAlpha W k * wH W i k) *
          ((∑ j, wAlpha W j * wQ W j k) + (∑ j, wAlpha W j * wQ W i j)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, W i k * w i k * 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        have h1 := hs1 k
        have h2 := hs2 i
        have hwk := hw i k
        have hh := tri_alpha_h_le hW i k
        have hA : 0 ≤ w i k * (wAlpha W i * wAlpha W k * wH W i k) :=
          mul_nonneg hwk (mul_nonneg (mul_nonneg (tri_alpha_nonneg hW i) (tri_alpha_nonneg hW k))
            (tri_h_nonneg hW i k))
        calc w i k * (wAlpha W i * wAlpha W k * wH W i k) *
              ((∑ j, wAlpha W j * wQ W j k) + (∑ j, wAlpha W j * wQ W i j))
            ≤ (w i k * (wAlpha W i * wAlpha W k * wH W i k)) * 2 :=
              mul_le_mul_of_nonneg_left (by linarith) hA
          _ ≤ (w i k * W i k) * 2 := by
              have := mul_le_mul_of_nonneg_left hh hwk
              linarith
          _ = W i k * w i k * 2 := by ring
    _ = 2 * ∑ i, ∑ k, W i k * w i k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The row energy `d_j = Σ_k W_jk |X_j − X_k|²` of vector data. -/
def rowEn (W : ι → ι → ℝ) (X : ι → F) (j : ι) : ℝ := ∑ k, W j k * ‖X j - X k‖ ^ 2

/-- The row centroid `D_j = Σ_k W_jk (X_k − X_j)`. -/
def rowCent (W : ι → ι → ℝ) (X : ι → F) (j : ι) : F := ∑ k, W j k • (X k - X j)

/-- `Z_j = |D_j|²/α_j`. -/
def rowZ (W : ι → ι → ℝ) (X : ι → F) (j : ι) : ℝ := ‖rowCent W X j‖ ^ 2 / wAlpha W j

end Triangle

end Anderson2D.Variation
