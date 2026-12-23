module

public import Anderson2D.TwoGauss.SvDet
public import Anderson2D.TwoGauss.Multiaffine
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Bordered determinants

The weighted matrix `A = W^{1/2} C W^{1/2}`, the exterior-product budget (31.8), the bordered
matrix of §31.2, the bound (31.5) on bordered determinants, the sum form of the budget, and the
multiaffinity of the bordered determinant in the diagonal shift.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.TwoGauss

/-- `A = W^{1/2} C W^{1/2}` of §31.2, with `W = diag w`. -/
def weightA {n : ℕ} (w : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  rdiag (fun i => √(w i)) * C * rdiag (fun i => √(w i))

/-- The exterior-product budget (31.8): for every complex diagonal `D₀` with
entries of modulus at most four and every `j ≤ k`, the product of the first `n - j` singular
values of `I + D₀ A` is at most `exp H`. -/
def ExteriorBudget {n : ℕ} (k : ℕ) (C : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℝ) (H : ℝ) :
    Prop :=
  ∀ D₀ : Fin n → ℂ, (∀ i, ‖D₀ i‖ ≤ 4) → ∀ j ≤ k,
    (∏ i ∈ Finset.range (n - j), sv (1 + diagonal D₀ * weightA w C) i) ≤ Real.exp H

/-- The bordered matrix `[[M, U], [-Y, 0]]` of §31.2. -/
def bordered {n j : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (U : Matrix (Fin n) (Fin j) ℂ)
    (Y : Matrix (Fin j) (Fin n) ℂ) : Matrix (Fin n ⊕ Fin j) (Fin n ⊕ Fin j) ℂ :=
  fromBlocks M U (-Y) 0

/-- Singular values are nonnegative. -/
private theorem sv_nonneg' {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (i : ℕ) : 0 ≤ sv M i :=
  (Matrix.toEuclideanLin M).singularValues_nonneg i

/-- The identity matrix has operator norm at most one. -/
private theorem norm_one_le' {n : ℕ} : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp

/-- A complex diagonal matrix with entries of modulus at most `r` has norm at most `r`. -/
private theorem norm_diagonal_le' {n : ℕ} (D : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hD : ∀ i, ‖D i‖ ≤ r) : ‖(diagonal D : Matrix (Fin n) (Fin n) ℂ)‖ ≤ r := by
  rw [l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hr).2 hD

/-- A matrix with orthonormal columns has norm at most one. -/
private theorem norm_le_one_of_isometry' {n j : ℕ} (U : Matrix (Fin n) (Fin j) ℂ)
    (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self U
  rw [hU] at h
  have h1 := norm_one_le' (n := j)
  nlinarith [norm_nonneg U]

/-- Weyl's inequality for the shift: `s_i(I + D A) ≤ 1 + 4 s_i(A)` when `|D_l| ≤ 4`. -/
private theorem sv_one_add_le' {n : ℕ} (D : Fin n → ℂ) (hD : ∀ i, ‖D i‖ ≤ 4)
    (A : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) :
    sv (1 + diagonal D * A) i ≤ 1 + 4 * sv A i := by
  have h1 := sv_add_le (1 : Matrix (Fin n) (Fin n) ℂ) (diagonal D * A) 0 i
  rw [zero_add, sv_zero_eq_norm] at h1
  have h2 := sv_mul_mul_le (diagonal D) A (1 : Matrix (Fin n) (Fin n) ℂ) i
  rw [Matrix.mul_one] at h2
  have hDn := norm_diagonal_le' D (by norm_num) hD
  have hs := sv_nonneg' A i
  calc sv (1 + diagonal D * A) i
      ≤ ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ + sv (diagonal D * A) i := h1
    _ ≤ 1 + ‖(diagonal D : Matrix (Fin n) (Fin n) ℂ)‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ *
          sv A i := add_le_add norm_one_le' h2
    _ ≤ 1 + 4 * 1 * sv A i := by gcongr; exact norm_one_le'
    _ = 1 + 4 * sv A i := by ring

/-- The sum form of (31.2), line 3, implies (31.8) for every `k`. -/
theorem exteriorBudget_of_sumLog {n : ℕ} (k : ℕ) (C : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℝ) :
    ExteriorBudget k C w (∑ i : Fin n, Real.log (1 + 4 * sv (weightA w C) i)) := by
  intro D₀ hD j _
  set A := weightA w C
  have hpos : ∀ i, 0 < 1 + 4 * sv A i := fun i => by have := sv_nonneg' A i; linarith
  rw [Real.exp_sum]
  simp_rw [Real.exp_log (hpos _)]
  rw [Fin.prod_univ_eq_prod_range (fun i => 1 + 4 * sv A i),
    ← Finset.prod_range_mul_prod_Ico _ (Nat.sub_le n j)]
  have hone : 1 ≤ ∏ i ∈ Finset.Ico (n - j) n, (1 + 4 * sv A i) :=
    Finset.one_le_prod₀ fun i _ => by have := sv_nonneg' A i; linarith
  have hnn : 0 ≤ ∏ i ∈ Finset.range (n - j), (1 + 4 * sv A i) :=
    Finset.prod_nonneg fun i _ => (hpos i).le
  calc ∏ i ∈ Finset.range (n - j), sv (1 + diagonal D₀ * A) i
      ≤ ∏ i ∈ Finset.range (n - j), (1 + 4 * sv A i) :=
        Finset.prod_le_prod₀ (fun i _ => sv_nonneg' _ _) fun i _ => sv_one_add_le' D₀ hD A i
    _ ≤ _ := le_mul_of_one_le_right hnn hone

/-- A product of affine functions of distinct coordinates is multiaffine. -/
private theorem multiaffine_prod' {n : ℕ} (α β : Fin n → ℂ) :
    ∃ a : Finset (Fin n) → ℂ, ∀ z : Fin n → ℂ, ∏ i, (z i * β i + α i) = multiaffine a z := by
  refine ⟨fun T => (∏ i ∈ T, β i) * ∏ i ∈ Finset.univ \ T, α i, fun z => ?_⟩
  rw [Finset.prod_add, Finset.powerset_univ, multiaffine]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- A linear combination of multiaffine polynomials is multiaffine. -/
private theorem multiaffine_sum' {n : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (a : ι → Finset (Fin n) → ℂ) (z : Fin n → ℂ) :
    ∑ s, c s * multiaffine (a s) z = multiaffine (fun T => ∑ s, c s * a s T) z := by
  simp only [multiaffine, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The bordered determinant of §31.2 is multiaffine in the diagonal shift. -/
theorem det_bordered_multiaffine {n j : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin n) (Fin j) ℂ) (Y : Matrix (Fin j) (Fin n) ℂ) :
    ∃ a : Finset (Fin n) → ℂ, ∀ z : Fin n → ℂ,
      (bordered (1 + diagonal z * C) U Y).det = multiaffine a z := by
  set N : Matrix (Fin n ⊕ Fin j) (Fin n ⊕ Fin j) ℂ := fromBlocks 1 U (-Y) 0
  set E : Matrix (Fin n ⊕ Fin j) (Fin n ⊕ Fin j) ℂ := fromBlocks C 0 0 0
  have hl : ∀ z i c, bordered (1 + diagonal z * C) U Y (Sum.inl i) c =
      z i * E (Sum.inl i) c + N (Sum.inl i) c := by
    intro z i c
    rcases c with k | l
    · simp [bordered, N, E, diagonal_mul, add_comm]
    · simp [bordered, N, E]
  have hr : ∀ z l c, bordered (1 + diagonal z * C) U Y (Sum.inr l) c = N (Sum.inr l) c := by
    intro z l c
    rcases c with k | l'
    · simp [bordered, N]
    · simp [bordered, N]
  choose a ha using fun σ : Equiv.Perm (Fin n ⊕ Fin j) =>
    multiaffine_prod' (fun i => N (Sum.inl i) (σ.symm (Sum.inl i)))
      (fun i => E (Sum.inl i) (σ.symm (Sum.inl i)))
  refine ⟨fun T => ∑ σ : Equiv.Perm (Fin n ⊕ Fin j),
    ((Equiv.Perm.sign σ : ℤ) * ∏ l, N (Sum.inr l) (σ.symm (Sum.inr l)) : ℂ) * a σ T,
    fun z => ?_⟩
  rw [← multiaffine_sum', det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : ∏ p, bordered (1 + diagonal z * C) U Y (σ p) p =
      ∏ q, bordered (1 + diagonal z * C) U Y q (σ.symm q) := by
    rw [← Equiv.prod_comp σ (fun q => bordered (1 + diagonal z * C) U Y q (σ.symm q))]
    simp
  rw [hprod, Fintype.prod_sum_type, ← ha σ z]
  simp only [hl, hr]
  ring

/-- Schur complement form of the bordered determinant of §31.2: for invertible `M`,
`det [[M, U], [-Y, 0]] = det M · det (Y M⁻¹ U)`. -/
theorem bordered_det_eq_schur {n j : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin n) (Fin j) ℂ) (Y : Matrix (Fin j) (Fin n) ℂ) (hM : IsUnit M.det) :
    (bordered M U Y).det = M.det * (Y * M⁻¹ * U).det := by
  let := M.invertibleOfIsUnitDet hM
  rw [bordered, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  simp [Matrix.neg_mul]

/-- (31.5) for an invertible diagonal block, without weights:
`|det [[K, U], [-Y, 0]]| ≤ ∏_{i < n - j} s_i(K) · (‖U‖ ‖Y‖)^j`. -/
private theorem norm_det_bordered_le_of_isUnit {n j : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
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
          Finset.prod_le_prod₀ (fun i _ => sv_nonneg' _ _) fun i _ => sv_mul_mul_le Y K⁻¹ U i
      _ = (‖Y‖ * ‖U‖) ^ j * ∏ i ∈ Finset.range j, sv K⁻¹ i := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ = (‖Y‖ * ‖U‖) ^ j * ∏ i ∈ Finset.range j, (sv K (n - 1 - i))⁻¹ := by
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          exact sv_inv K hK i (by omega)
  have hsplit : ‖K.det‖ = (∏ i ∈ Finset.range (n - j), sv K i) *
      ∏ i ∈ Finset.range j, sv K (n - 1 - i) := by
    rw [norm_det_eq_prod_sv, ← Finset.prod_range_mul_prod_Ico _ (Nat.sub_le n j),
      Finset.prod_Ico_eq_prod_range, Nat.sub_sub_self hj,
      ← Finset.prod_range_reflect (fun i => sv K (n - j + i)) j]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    congr 1
    omega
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

/-- (31.5) without weights: `|det [[K, U], [-Y, 0]]| ≤ ∏_{i < n - j} s_i(K) · (‖U‖ ‖Y‖)^j`
for every square `K`. -/
private theorem norm_det_bordered_le {n j : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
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
    refine (norm_det_bordered_le_of_isUnit (P t) U Y hj hu).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine Finset.prod_le_prod₀ (fun i _ => sv_nonneg' _ _) fun i _ => ?_
    have h1 := sv_add_le K (diagonal fun _ => (t : ℂ)) i 0
    rw [add_zero, sv_zero_eq_norm] at h1
    have h2 : ‖(diagonal fun _ => (t : ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ ≤ t :=
      norm_diagonal_le' _ ht0'.le fun _ => by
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

/-- (31.5): under (31.8), a bordered determinant of order `j ≤ k` with
orthonormal frames and a diagonal shift `|v_i| ≤ 4 w_i` has modulus at most
`e^H (‖B W^{1/2}‖ ‖W^{-1/2}‖)^j`. -/
theorem bordered_det_le {n m k j : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) (w : Fin n → ℝ) (H : ℝ) (hw : ∀ i, 0 < w i)
    (hH : ExteriorBudget k C w H) (hj : j ≤ k) (v : Fin n → ℂ) (hv : ∀ i, ‖v i‖ ≤ 4 * w i)
    (U' : Matrix (Fin n) (Fin j) ℂ) (V' : Matrix (Fin m) (Fin j) ℂ) (hU : U'ᴴ * U' = 1)
    (hV : V'ᴴ * V' = 1) :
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
    congr 1
    funext i
    rw [Complex.ofReal_inv, mul_inv_cancel₀ (hsq i)]
  set D₀ : Fin n → ℂ := fun i => v i / (w i : ℂ)
  have hD₀ : ∀ i, ‖D₀ i‖ ≤ 4 := by
    intro i
    simp only [D₀, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw i)]
    rw [div_le_iff₀ (hw i)]
    exact hv i
  set K := 1 + diagonal D₀ * weightA w C
  have hdiag : S * diagonal D₀ * S = diagonal v := by
    simp only [S, rdiag, diagonal_mul_diagonal]
    congr 1
    funext i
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
      _ ≤ ‖S'‖ * 1 := mul_le_mul_of_nonneg_left (norm_le_one_of_isometry' U' hU) (norm_nonneg _)
      _ = ‖S'‖ := mul_one _
  have hY1 : ‖V'ᴴ * B * S‖ ≤ ‖B * S‖ := by
    calc ‖V'ᴴ * B * S‖ = ‖V'ᴴ * (B * S)‖ := by rw [Matrix.mul_assoc]
      _ ≤ ‖V'ᴴ‖ * ‖B * S‖ := l2_opNorm_mul _ _
      _ ≤ 1 * ‖B * S‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [l2_opNorm_conjTranspose]
          exact norm_le_one_of_isometry' V' hV
      _ = ‖B * S‖ := one_mul _
  rw [hdet]
  refine (norm_det_bordered_le K (S' * U') (V'ᴴ * B * S) hjn).trans ?_
  refine mul_le_mul (hH D₀ hD₀ j hj) ?_ (by positivity) (Real.exp_pos H).le
  refine pow_le_pow_left₀ (by positivity) ?_ j
  rw [mul_comm (‖B * S‖)]
  exact mul_le_mul hU1 hY1 (norm_nonneg _) (norm_nonneg _)

end Anderson2D.TwoGauss
