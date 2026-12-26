module

public import Anderson2D.TwoGauss.Bordered
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# The centered budget of the exterior products (§40)

The estimate (38.2) [eq:D11] as a hypothesis on the compressed matrix `C`, the weights `w` and the
real scalar `g`, and the bound of the bordered determinants of §40.1.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator
open Anderson2D.TwoGauss

noncomputable section

namespace AndersonEdge.Lower

/-- (38.2) [eq:D11] at the realization: for every complex diagonal `D₀ = diag(v/w)` with entries of
modulus at most `4` and every `j ≤ k`, the product of the first `n − j` singular values of `I +
diag(v/w)W^{1/2}CW^{1/2}`, times `e^{−Re(g∑v_i)}`, is at most `e^H`. The scalar `g` is the same for
every order `j`. -/
def CenteredBudget {n : ℕ} (k : ℕ) (C : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℝ)
    (g H : ℝ) : Prop :=
  ∀ D₀ : Fin n → ℂ, (∀ i, ‖D₀ i‖ ≤ 4) → ∀ j ≤ k,
    Real.exp (-(g * ∑ i, (D₀ i).re * w i)) *
      ∏ i ∈ Finset.range (n - j), sv (1 + diagonal D₀ * weightA w C) i ≤ Real.exp H

/-- `1 + log n + log⁺(‖W‖/σ) + log⁺(|g|∑w_i)`: the logarithm per power in the retained terms of the
Taylor expansion of §40.1. -/
def centeredQ {n : ℕ} (σ : ℝ) (w : Fin n → ℝ) (g : ℝ) : ℝ :=
  1 + Real.log n + Real.posLog (‖rdiag w‖ / σ) + Real.posLog (|g| * ∑ i, w i)

/-- Singular values are nonnegative. -/
private theorem centeredBudget_sv_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (i : ℕ) :
    0 ≤ sv M i :=
  (Matrix.toEuclideanLin M).singularValues_nonneg i

/-- A matrix with orthonormal columns has operator norm at most one. -/
private theorem centeredBudget_norm_frame_le {n j : ℕ} (U : Matrix (Fin n) (Fin j) ℂ)
    (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self U
  rw [hU] at h
  have h1 : ‖(1 : Matrix (Fin j) (Fin j) ℂ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  nlinarith [norm_nonneg U]

/-- `|det [[K, U], [-Y, 0]]| ≤ ∏_{i < n - j} s_i(K) · (‖U‖ ‖Y‖)^j` for invertible `K`. -/
private theorem centeredBudget_det_le_of_isUnit {n j : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin n) (Fin j) ℂ) (Y : Matrix (Fin j) (Fin n) ℂ) (hj : j ≤ n)
    (hK : IsUnit K.det) :
    ‖(bordered K U Y).det‖ ≤
      (∏ i ∈ Finset.range (n - j), sv K i) * (‖U‖ * ‖Y‖) ^ j := by
  rw [bordered_det_eq_schur K U Y hK, norm_mul]
  have hS : ‖(Y * K⁻¹ * U).det‖ ≤
      (‖Y‖ * ‖U‖) ^ j * ∏ i ∈ Finset.range j, (sv K (n - 1 - i))⁻¹ := by
    rw [norm_det_eq_prod_sv]
    calc ∏ i ∈ Finset.range j, sv (Y * K⁻¹ * U) i
        ≤ ∏ i ∈ Finset.range j, (‖Y‖ * ‖U‖ * sv K⁻¹ i) :=
          Finset.prod_le_prod₀ (fun i _ => centeredBudget_sv_nonneg _ _)
            fun i _ => sv_mul_mul_le Y K⁻¹ U i
      _ = (‖Y‖ * ‖U‖) ^ j * ∏ i ∈ Finset.range j, sv K⁻¹ i := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ = (‖Y‖ * ‖U‖) ^ j * ∏ i ∈ Finset.range j, (sv K (n - 1 - i))⁻¹ := by
          refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
          rw [Finset.mem_range] at hi
          exact sv_inv K hK i (by omega)
  have hsplit : ‖K.det‖ = (∏ i ∈ Finset.range (n - j), sv K i) *
      ∏ i ∈ Finset.range j, sv K (n - 1 - i) := by
    rw [norm_det_eq_prod_sv, ← Finset.prod_range_mul_prod_Ico _ (Nat.sub_le n j),
      Finset.prod_Ico_eq_prod_range, Nat.sub_sub_self hj,
      ← Finset.prod_range_reflect (fun i => sv K (n - j + i)) j]
    refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have e : n - j + (j - 1 - i) = n - 1 - i := by omega
    rw [e]
  have hne : ∏ i ∈ Finset.range j, sv K (n - 1 - i) ≠ 0 := by
    have h0 : ‖K.det‖ ≠ 0 := norm_ne_zero_iff.2 hK.ne_zero
    rw [hsplit] at h0
    exact right_ne_zero_of_mul h0
  calc ‖K.det‖ * ‖(Y * K⁻¹ * U).det‖
      ≤ ‖K.det‖ * ((‖Y‖ * ‖U‖) ^ j * ∏ i ∈ Finset.range j, (sv K (n - 1 - i))⁻¹) :=
        mul_le_mul_of_nonneg_left hS (norm_nonneg _)
    _ = (∏ i ∈ Finset.range (n - j), sv K i) * (‖U‖ * ‖Y‖) ^ j := by
        rw [hsplit, Finset.prod_inv_distrib]
        field_simp

/-- `|det [[K, U], [-Y, 0]]| ≤ ∏_{i < n - j} s_i(K) · (‖U‖ ‖Y‖)^j` for every square `K`, by the
perturbation `K + tI`, `t → 0+`. -/
private theorem centeredBudget_det_le {n j : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin n) (Fin j) ℂ) (Y : Matrix (Fin j) (Fin n) ℂ) (hj : j ≤ n) :
    ‖(bordered K U Y).det‖ ≤
      (∏ i ∈ Finset.range (n - j), sv K i) * (‖U‖ * ‖Y‖) ^ j := by
  set P : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => K + diagonal fun _ => (t : ℂ)
  set f : ℝ → ℝ := fun t => ‖(bordered (P t) U Y).det‖
  set g : ℝ → ℝ := fun t => (∏ i ∈ Finset.range (n - j), (sv K i + t)) * (‖U‖ * ‖Y‖) ^ j
  have hP : ∀ t : ℝ, (P t).det = (charpoly (-K)).eval (t : ℂ) := by
    intro t
    rw [eval_charpoly, scalar_apply, sub_neg_eq_add, add_comm]
  have hfin : {t : ℝ | (P t).det = 0}.Finite := by
    have h := Polynomial.finite_setOfPred_isRoot (charpoly_monic (-K)).ne_zero
    have h2 := h.preimage (f := fun t : ℝ => (t : ℂ)) Complex.ofReal_injective.injOn
    refine h2.subset fun t ht => ?_
    simp only [Set.mem_ofPred_eq, hP] at ht
    simpa using ht
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f t ≤ g t := by
    have hT : ({t : ℝ | (P t).det = 0} \ {0})ᶜ ∈ nhds (0 : ℝ) :=
      (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hT, self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0 : ℝ) < t := ht0
    have hu : IsUnit (P t).det := by
      refine isUnit_iff_ne_zero.2 fun h => ht ⟨h, ?_⟩
      simp only [Set.mem_singleton_iff]
      exact ht0'.ne'
    refine (centeredBudget_det_le_of_isUnit (P t) U Y hj hu).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine Finset.prod_le_prod₀ (fun i _ => centeredBudget_sv_nonneg _ _) fun i _ => ?_
    have h1 := sv_add_le K (diagonal fun _ => (t : ℂ)) i 0
    rw [add_zero, sv_zero_eq_norm] at h1
    have h2 : ‖(diagonal fun _ => (t : ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ ≤ t := by
      rw [l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg ht0'.le).2 fun _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0']
    linarith
  have hfc : Continuous f := by
    refine Continuous.norm (Continuous.matrix_det (Continuous.matrix_fromBlocks ?_
      continuous_const continuous_const continuous_const))
    exact continuous_const.add
      (Continuous.matrix_diagonal (continuous_pi fun _ => Complex.continuous_ofReal))
  have hgc : Continuous g := by
    refine Continuous.mul ?_ continuous_const
    exact continuous_finsetProd _ fun i _ => continuous_const.add continuous_id
  have hlim := le_of_tendsto_of_tendsto ((hfc.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((hgc.tendsto 0).mono_left nhdsWithin_le_nhds) hev
  simpa [f, g, P] using hlim

/-- Without the scalar the centered budget is `ExteriorBudget`; a centered budget is
nonnegative, by the value at `v = 0`. -/
theorem centeredBudget_zero {n k : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℝ) (H : ℝ) :
    (CenteredBudget k C w 0 H ↔ ExteriorBudget k C w H) ∧
      ∀ g : ℝ, CenteredBudget k C w g H → 0 ≤ H := by
  refine ⟨by simp only [CenteredBudget, ExteriorBudget, zero_mul, neg_zero, Real.exp_zero, one_mul],
    fun g hH => ?_⟩
  have h := hH (fun _ => 0) (fun _ => by simp) 0 (Nat.zero_le k)
  simp only [Complex.zero_re, zero_mul, Finset.sum_const_zero, mul_zero, neg_zero, Real.exp_zero,
    one_mul, Nat.sub_zero, diagonal_zero, add_zero] at h
  rw [← norm_det_eq_prod_sv, det_one, norm_one] at h
  exact Real.one_le_exp_iff.1 h

/-- §40.1: with orthonormal frames of order `j ≤ k` the normalized bordered determinant is at most
`e^H(‖BW^{1/2}‖‖W^{−1/2}‖)^j` on the polydisk `|v_i| ≤ 4w_i`. -/
theorem bordered_centered_le {n m k j : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) (w : Fin n → ℝ) (g H : ℝ) (hw : ∀ i, 0 < w i)
    (hH : CenteredBudget k C w g H) (hj : j ≤ k) (v : Fin n → ℂ) (hv : ∀ i, ‖v i‖ ≤ 4 * w i)
    (U' : Matrix (Fin n) (Fin j) ℂ) (V' : Matrix (Fin m) (Fin j) ℂ) (hU : U'ᴴ * U' = 1)
    (hV : V'ᴴ * V' = 1) :
    Real.exp (-(g * ∑ i, (v i).re)) *
        ‖(bordered (1 + diagonal v * C) U' (V'ᴴ * B)).det‖ ≤
      Real.exp H * (‖B * rdiag (fun i => √(w i))‖ * ‖rdiag (fun i => (√(w i))⁻¹)‖) ^ j := by
  set S := rdiag (fun i => √(w i))
  set S' := rdiag (fun i => (√(w i))⁻¹)
  have hjn : j ≤ n := by
    have h := rank_mul_le_right U'ᴴ U'
    rw [hU, rank_one, Fintype.card_fin] at h
    exact h.trans ((rank_le_card_height U').trans (by simp))
  have hsq : ∀ i, (√(w i) : ℂ) ≠ 0 := fun i =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hw i)).ne'
  have hSS' : S * S' = 1 := by
    simp only [S, S', rdiag, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun i => ?_)
    rw [Complex.ofReal_inv, mul_inv_cancel₀ (hsq i)]
  set D₀ : Fin n → ℂ := fun i => v i / (w i : ℂ)
  have hD₀ : ∀ i, ‖D₀ i‖ ≤ 4 := by
    intro i
    simp only [D₀, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw i)]
    rw [div_le_iff₀ (hw i)]
    exact hv i
  have hsum : ∑ i, (D₀ i).re * w i = ∑ i, (v i).re := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [D₀, Complex.div_ofReal_re]
    exact div_mul_cancel₀ _ (hw i).ne'
  set K := 1 + diagonal D₀ * weightA w C
  have hdiag : S * diagonal D₀ * S = diagonal v := by
    simp only [S, rdiag, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i => ?_)
    have hw' : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hw i).ne'
    have hs : (√(w i) : ℂ) * (√(w i) : ℂ) = w i := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw i).le]
    simp only [D₀]
    field_simp
    linear_combination (v i) * hs
  have hK : S * K * S' = 1 + diagonal v * C := by
    have h : S * K * S' = S * S' + (S * diagonal D₀ * S) * C * (S * S') := by
      simp only [K, weightA]
      noncomm_ring
    rw [h, hSS', hdiag, Matrix.mul_one]
  have hfac : bordered (1 + diagonal v * C) U' (V'ᴴ * B) =
      fromBlocks S 0 0 1 * bordered K (S' * U') (V'ᴴ * B * S) * fromBlocks S' 0 0 1 := by
    simp only [bordered, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul]
    rw [← hK, ← Matrix.mul_assoc S S' U', hSS', Matrix.one_mul, Matrix.mul_assoc (V'ᴴ * B) S S',
      hSS', Matrix.mul_one]
  have hdet : (bordered (1 + diagonal v * C) U' (V'ᴴ * B)).det =
      (bordered K (S' * U') (V'ᴴ * B * S)).det := by
    rw [hfac, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one,
      mul_one, mul_one, mul_comm S.det, mul_assoc, ← det_mul, hSS', det_one, mul_one]
  have hU1 : ‖S' * U'‖ ≤ ‖S'‖ := by
    calc ‖S' * U'‖ ≤ ‖S'‖ * ‖U'‖ := l2_opNorm_mul _ _
      _ ≤ ‖S'‖ * 1 :=
          mul_le_mul_of_nonneg_left (centeredBudget_norm_frame_le U' hU) (norm_nonneg _)
      _ = ‖S'‖ := mul_one _
  have hY1 : ‖V'ᴴ * B * S‖ ≤ ‖B * S‖ := by
    calc ‖V'ᴴ * B * S‖ = ‖V'ᴴ * (B * S)‖ := by rw [Matrix.mul_assoc]
      _ ≤ ‖V'ᴴ‖ * ‖B * S‖ := l2_opNorm_mul _ _
      _ ≤ 1 * ‖B * S‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [l2_opNorm_conjTranspose]
          exact centeredBudget_norm_frame_le V' hV
      _ = ‖B * S‖ := one_mul _
  have hbud := hH D₀ hD₀ j hj
  rw [hsum] at hbud
  have hpow : (‖S' * U'‖ * ‖V'ᴴ * B * S‖) ^ j ≤ (‖B * S‖ * ‖S'‖) ^ j := by
    refine pow_le_pow_left₀ (by positivity) ?_ j
    rw [mul_comm (‖B * S‖)]
    exact mul_le_mul hU1 hY1 (norm_nonneg _) (norm_nonneg _)
  rw [hdet]
  calc Real.exp (-(g * ∑ i, (v i).re)) * ‖(bordered K (S' * U') (V'ᴴ * B * S)).det‖
      ≤ Real.exp (-(g * ∑ i, (v i).re)) *
          ((∏ i ∈ Finset.range (n - j), sv K i) * (‖S' * U'‖ * ‖V'ᴴ * B * S‖) ^ j) :=
        mul_le_mul_of_nonneg_left (centeredBudget_det_le K _ _ hjn) (Real.exp_pos _).le
    _ = (Real.exp (-(g * ∑ i, (v i).re)) * ∏ i ∈ Finset.range (n - j), sv K i) *
          (‖S' * U'‖ * ‖V'ᴴ * B * S‖) ^ j := (mul_assoc _ _ _).symm
    _ ≤ Real.exp H * (‖B * S‖ * ‖S'‖) ^ j :=
        mul_le_mul hbud hpow (by positivity) (Real.exp_pos H).le

/-- §40.1, the unbordered case: `|e^{−g∑v_i} det(I + diag(v)C)| ≤ e^H` for `|v_i| ≤ 4w_i`. -/
theorem det_centered_le {n k : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℝ) (g H : ℝ)
    (hw : ∀ i, 0 < w i) (hH : CenteredBudget k C w g H) (v : Fin n → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ 4 * w i) :
    Real.exp (-(g * ∑ i, (v i).re)) * ‖(1 + diagonal v * C).det‖ ≤ Real.exp H := by
  have h := bordered_centered_le (m := 0) (j := 0) C 0 w g H hw hH (Nat.zero_le k) v hv 0 0
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hY : -((0 : Matrix (Fin 0) (Fin 0) ℂ)ᴴ * (0 : Matrix (Fin 0) (Fin n) ℂ)) = 0 :=
    Subsingleton.elim _ _
  rwa [bordered, hY, det_fromBlocks_zero₂₁, det_isEmpty (n := Fin 0), mul_one, pow_zero,
    mul_one] at h

end AndersonEdge.Lower
