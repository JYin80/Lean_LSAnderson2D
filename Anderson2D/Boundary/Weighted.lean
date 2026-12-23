module

public import Anderson2D.Boundary.Slope
public import Anderson2D.Boundary.Tests
public import Anderson2D.Boundary.NullSet
public import Anderson2D.Boundary.ShiftTrace

/-!
# The weighted estimate (38.1), §38.1

All eight tests pass on most of the corner weight (38.7), restoring the common shift (38.15),
and the weighted estimate (38.1) for every number of singles, exterior, source and plane bases.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

open Anderson2D.Transmission Anderson2D.Transmission.Resonant

/-! ### Euclidean norms and quadratic forms -/

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem weighted_norm_sq (v : ι → ℂ) : slope_Norm v ^ 2 = vecSq v := by
  unfold slope_Norm vecSq
  rw [EuclideanSpace.norm_sq_eq]

omit [DecidableEq ι] in
private theorem weighted_norm_nonneg (v : ι → ℂ) : 0 ≤ slope_Norm v := norm_nonneg _

omit [DecidableEq ι] in
private theorem weighted_vecSq_nonneg (v : ι → ℂ) : 0 ≤ vecSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
private theorem weighted_norm_add (v w : ι → ℂ) :
    slope_Norm (v + w) ≤ slope_Norm v + slope_Norm w := by
  unfold slope_Norm
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

omit [DecidableEq ι] in
private theorem weighted_norm_sub (v w : ι → ℂ) :
    slope_Norm (v - w) ≤ slope_Norm v + slope_Norm w := by
  unfold slope_Norm
  rw [WithLp.toLp_sub]
  exact norm_sub_le _ _

omit [DecidableEq ι] in
private theorem weighted_norm_smul (c : ℂ) (v : ι → ℂ) :
    slope_Norm (c • v) = ‖c‖ * slope_Norm v := by
  unfold slope_Norm
  rw [WithLp.toLp_smul, norm_smul]

omit [DecidableEq ι] in
private theorem weighted_norm_star (v : ι → ℂ) : slope_Norm (star v) = slope_Norm v := by
  have h1 := weighted_norm_sq (star v)
  have h2 := weighted_norm_sq v
  have h3 : vecSq (star v) = vecSq v := by
    unfold vecSq
    exact Finset.sum_congr rfl fun i _ => by simp
  rw [h3, ← h2] at h1
  exact (pow_left_inj₀ (weighted_norm_nonneg _) (weighted_norm_nonneg _) two_ne_zero).mp h1

omit [DecidableEq ι] in
private theorem weighted_vecSq_eq_zero {v : ι → ℂ} (h : vecSq v = 0) : v = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖v i‖).mp h
  funext i
  have h2 := h1 i (Finset.mem_univ i)
  simpa using h2

omit [DecidableEq ι] in
/-- Cauchy–Schwarz for the bilinear dot product. -/
private theorem weighted_dot_le (v w : ι → ℂ) : ‖v ⬝ᵥ w‖ ≤ slope_Norm v * slope_Norm w := by
  have h1 : ‖v ⬝ᵥ w‖ ≤ ∑ i, ‖v i‖ * ‖w i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖w i‖)
  have hv : ∑ i, ‖v i‖ ^ 2 = slope_Norm v ^ 2 := (weighted_norm_sq v).symm
  have hw : ∑ i, ‖w i‖ ^ 2 = slope_Norm w ^ 2 := (weighted_norm_sq w).symm
  rw [hv, hw, ← mul_pow] at h2
  have h0 : 0 ≤ ∑ i, ‖v i‖ * ‖w i‖ := Finset.sum_nonneg fun i _ => by positivity
  have h3 : ∑ i, ‖v i‖ * ‖w i‖ ≤ slope_Norm v * slope_Norm w :=
    (pow_le_pow_iff_left₀ h0 (mul_nonneg (weighted_norm_nonneg _) (weighted_norm_nonneg _))
      two_ne_zero).mp h2
  exact h1.trans h3

omit [DecidableEq ι] in
private theorem weighted_resOpLe_iff {A : Matrix ι ι ℂ} {t : ℝ} (ht : 0 ≤ t) :
    resOpLe A t ↔ ∀ v, slope_Norm (A *ᵥ v) ≤ t * slope_Norm v := by
  refine forall_congr' fun v => ?_
  have e1 : ∑ i, ‖(A *ᵥ v) i‖ ^ 2 = slope_Norm (A *ᵥ v) ^ 2 := (weighted_norm_sq _).symm
  have e2 : ∑ i, ‖v i‖ ^ 2 = slope_Norm v ^ 2 := (weighted_norm_sq _).symm
  rw [e1, e2, ← mul_pow]
  exact pow_le_pow_iff_left₀ (weighted_norm_nonneg _) (mul_nonneg ht (weighted_norm_nonneg _))
    two_ne_zero

omit [DecidableEq ι] in
/-- `v* v = ‖v‖²`. -/
private theorem weighted_star_dot_self (v : ι → ℂ) : star v ⬝ᵥ v = (vecSq v : ℂ) := by
  simp only [dotProduct, vecSq, Pi.star_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Complex.star_def, Complex.conj_mul']
    push_cast
    ring

omit [DecidableEq ι] in
/-- `v* (P w) = (P v)* w` for a Hermitian `P`. -/
private theorem weighted_star_herm {P : Matrix ι ι ℂ} (hPh : Pᴴ = P) (v w : ι → ℂ) :
    star v ⬝ᵥ (P *ᵥ w) = star (P *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.star_mulVec, hPh, Matrix.dotProduct_mulVec]

omit [DecidableEq ι] in
/-- For a Hermitian idempotent `P`: `v* P v = ‖P v‖²`. -/
private theorem weighted_star_proj {P : Matrix ι ι ℂ} (hPh : Pᴴ = P) (hPP : P * P = P)
    (v : ι → ℂ) : star v ⬝ᵥ (P *ᵥ v) = (vecSq (P *ᵥ v) : ℂ) := by
  have e : P *ᵥ (P *ᵥ v) = P *ᵥ v := by rw [Matrix.mulVec_mulVec, hPP]
  calc star v ⬝ᵥ (P *ᵥ v) = star v ⬝ᵥ (P *ᵥ (P *ᵥ v)) := by rw [e]
    _ = star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := weighted_star_herm hPh v (P *ᵥ v)
    _ = _ := weighted_star_dot_self _

omit [DecidableEq ι] in
/-- A Hermitian idempotent does not increase the norm. -/
private theorem weighted_proj_norm {P : Matrix ι ι ℂ} (hPh : Pᴴ = P) (hPP : P * P = P)
    (v : ι → ℂ) : slope_Norm (P *ᵥ v) ≤ slope_Norm v := by
  have h1 := weighted_star_proj hPh hPP v
  have h2 := weighted_dot_le (star v) (P *ᵥ v)
  rw [h1, weighted_norm_star, Complex.norm_real, Real.norm_of_nonneg (weighted_vecSq_nonneg _),
    ← weighted_norm_sq] at h2
  have h0 := weighted_norm_nonneg (P *ᵥ v)
  have h3 := weighted_norm_nonneg v
  rcases h0.eq_or_lt with h | h
  · rw [← h]; exact h3
  · nlinarith

/-- The quadratic form of a real diagonal matrix is real. -/
private theorem weighted_dot_diag (d : ι → ℝ) (x : ι → ℂ) :
    star x ⬝ᵥ (Matrix.diagonal (fun p => (d p : ℂ)) *ᵥ x) =
      ((∑ p, d p * ‖x p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.star_def, show (starRingEnd ℂ) (x p) * ((d p : ℂ) * x p) =
    (d p : ℂ) * ((starRingEnd ℂ) (x p) * x p) by ring, Complex.conj_mul']
  push_cast
  ring

/-- Absorption `a > 0` on `P` and no null vector in `ker P` give invertibility. -/
private theorem weighted_unit_of_absorbs {A P : Matrix ι ι ℂ} {a : ℝ} (ha : 0 < a)
    (habs : AbsorbsOn A P a) (hker : ∀ v, P *ᵥ v = 0 → A *ᵥ v = 0 → v = 0) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := habs v
  rw [hAv, dotProduct_zero, Complex.zero_im, neg_zero] at h1
  have h2 : vecSq (P *ᵥ v) ≤ 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_pos ha hc]
  exact hv (hker v (weighted_vecSq_eq_zero (le_antisymm h2 (weighted_vecSq_nonneg _))) hAv)

/-- With absorption `a` on `P`: `a ‖P A⁻¹ e_j‖² ≤ Im (A⁻¹)_{jj}`, §38.1.2 [step:I2]. -/
private theorem weighted_im_diag {A P : Matrix ι ι ℂ} {a : ℝ} (hA : IsUnit A.det)
    (habs : AbsorbsOn A P a) (j : ι) :
    a * vecSq (P *ᵥ (A⁻¹ *ᵥ Pi.single j 1)) ≤ (A⁻¹ j j).im := by
  have h := habs (A⁻¹ *ᵥ Pi.single j 1)
  have e1 : A *ᵥ (A⁻¹ *ᵥ Pi.single j 1) = Pi.single j 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  have e2 : star (A⁻¹ *ᵥ Pi.single j 1) ⬝ᵥ Pi.single j 1 = star (A⁻¹ j j) := by
    rw [dotProduct_single, mul_one, Pi.star_apply, Matrix.mulVec_single_one]
    rfl
  rw [e1, e2, Complex.star_def, Complex.conj_im, neg_neg] at h
  exact h

/-- Cauchy–Schwarz over the columns: for `p` supported on `S`,
`‖M p‖² ≤ ‖p‖² Σ_{k ∈ S} ‖M e_k‖²`. -/
private theorem weighted_cs (M : Matrix ι ι ℂ) (S : Finset ι) (p : ι → ℂ)
    (hp : ∀ k ∉ S, p k = 0) :
    vecSq (M *ᵥ p) ≤ vecSq p * ∑ k ∈ S, vecSq (M *ᵥ Pi.single k 1) := by
  have hrow : ∀ l, (M *ᵥ p) l = ∑ k ∈ S, p k * M l k := by
    intro l
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => by rw [hp k hk, mul_zero])]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hcol : ∀ k, vecSq (M *ᵥ Pi.single k 1) = ∑ l, ‖M l k‖ ^ 2 := by
    intro k
    rw [Matrix.mulVec_single_one]
    rfl
  have hpS : ∑ k ∈ S, ‖p k‖ ^ 2 ≤ vecSq p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
  calc vecSq (M *ᵥ p) = ∑ l, ‖∑ k ∈ S, p k * M l k‖ ^ 2 := by simp only [vecSq, hrow]
    _ ≤ ∑ l, (∑ k ∈ S, ‖p k‖ ^ 2) * ∑ k ∈ S, ‖M l k‖ ^ 2 := by
        refine Finset.sum_le_sum fun l _ => ?_
        refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _))) 2).trans ?_
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ k ∈ S, ‖p k‖ ^ 2) * ∑ k ∈ S, vecSq (M *ᵥ Pi.single k 1) := by
        rw [← Finset.mul_sum]
        simp only [hcol]
        rw [Finset.sum_comm]
    _ ≤ vecSq p * ∑ k ∈ S, vecSq (M *ᵥ Pi.single k 1) :=
        mul_le_mul_of_nonneg_right hpS (Finset.sum_nonneg fun _ _ => weighted_vecSq_nonneg _)

/-- `Im Tr(X diag(e)) = Σ_j e_j Im X_{jj}` for real `e`. -/
private theorem weighted_trace_diag (X : Matrix ι ι ℂ) (e : ι → ℝ) :
    (Matrix.trace (X * Matrix.diagonal fun p => (e p : ℂ))).im = ∑ j, e j * (X j j).im := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, mul_comm]

end Generic

/-! ### The determinant in a partial shift, §38.1.2 [step:I2] -/

section Shift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The polynomial `det(A + X E)` evaluates to `det(A + x E)`. -/
private theorem weighted_eval_det (A E : Matrix ι ι ℂ) (x : ℂ) :
    (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C).det.eval x =
      (A + x • E).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

/-- Jacobi's formula through the roots: for `det(A + c E) ≠ 0`,
`Tr((A + c E)⁻¹ E) = Σ_z 1/(c - z)` over the roots `z` of `det(A + X E)`, §38.1.2 [step:I2]. -/
private theorem weighted_trace_inv {A E : Matrix ι ι ℂ} {c : ℂ} (hc : (A + c • E).det ≠ 0) :
    Matrix.trace ((A + c • E)⁻¹ * E) =
      ((A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C).det.roots.map
        fun z => 1 / (c - z)).sum := by
  set P := (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C).det
    with hP
  set B := A + c • E with hB
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hc
  have hev : P.eval c = B.det := weighted_eval_det A E c
  have hcomp : P.comp (Polynomial.X + Polynomial.C c) =
      (B.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C).det := by
    rw [hP]
    change Polynomial.compRingHom (Polynomial.X + Polynomial.C c) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [hB]
    ring
  have hfac : (B.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C).det =
      Polynomial.C B.det *
        (1 + (Polynomial.X : Polynomial ℂ) • (B⁻¹ * E).map Polynomial.C).det := by
    have h1 : Polynomial.C B.det = (B.map Polynomial.C).det := by
      rw [RingHom.map_det]
      rfl
    rw [h1, ← Matrix.det_mul]
    congr 1
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv B hu, Matrix.one_mul]
  have hder : (P.derivative).eval c = B.det * Matrix.trace (B⁻¹ * E) := by
    have h1 := congrArg (fun p => (Polynomial.derivative p).eval 0) hcomp
    simp only [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, one_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add] at h1
    rw [h1, hfac, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Matrix.derivative_det_one_add_X_smul]
  have hsplit := (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero
    (x := c) (by rw [hev]; exact hc)
  rw [← hsplit, hder, hev, mul_div_cancel_left₀ _ hc]

/-- A root `z` of `det(A + X diag(e))` has `Im z ≥ 0` when `A` is passive and `e ≥ 0`. -/
private theorem weighted_root_im {A : Matrix ι ι ℂ} (hA : IsPassive A) {e : ι → ℝ}
    (he : ∀ p, 0 ≤ e p) {z : ℂ}
    (hz : z ∈ (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) •
      (Matrix.diagonal fun p => (e p : ℂ)).map Polynomial.C).det.roots) : 0 ≤ z.im := by
  set E := Matrix.diagonal fun p => (e p : ℂ) with hE
  obtain ⟨hP0, hroot⟩ := Polynomial.mem_roots'.mp hz
  have h0 : (A + z • E).det = 0 := by rw [← weighted_eval_det]; exact hroot
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  rw [Matrix.add_mulVec, Matrix.smul_mulVec] at hAv
  have hAv' : A *ᵥ v = -(z • (E *ᵥ v)) := eq_neg_of_add_eq_zero_left hAv
  have hq := weighted_dot_diag e v
  set r := ∑ p, e p * ‖v p‖ ^ 2 with hr
  have key := hA v
  rw [hAv', dotProduct_neg, dotProduct_smul, smul_eq_mul, hq] at key
  simp only [Complex.neg_im, neg_neg, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero] at key
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun p _ => mul_nonneg (he p) (sq_nonneg _)
  by_contra hneg
  push Not at hneg
  have hr1 : r = 0 := by nlinarith
  have hEv : E *ᵥ v = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      fun p _ => mul_nonneg (he p) (sq_nonneg ‖v p‖)).mp hr1
    funext p
    have hp := h p (Finset.mem_univ p)
    rw [hE, Matrix.mulVec_diagonal, Pi.zero_apply]
    rcases mul_eq_zero.mp hp with h1 | h1
    · simp [h1]
    · simp [norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)]
  apply hP0
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_zero, weighted_eval_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, hv, ?_⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, hEv, smul_zero, add_zero, hAv', hEv, smul_zero,
    neg_zero]

/-- `deg det(A + X diag(e)) ≤ #{p : e p ≠ 0}`. -/
private theorem weighted_natDegree_le (A : Matrix ι ι ℂ) (e : ι → ℝ) :
    (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) •
      (Matrix.diagonal fun p => (e p : ℂ)).map Polynomial.C).det.natDegree ≤
      ∑ p, if e p = 0 then 0 else 1 := by
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply]
  by_cases he : e i = 0
  · have h : (if σ i = i then ((e (σ i) : ℝ) : ℂ) else 0) = 0 := by
      split_ifs with h
      · rw [h, he, Complex.ofReal_zero]
      · rfl
    rw [h, Polynomial.C_0, mul_zero, add_zero, Polynomial.natDegree_C]
    exact Nat.zero_le _
  · simp only [he, ↓reduceIte]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_C]
      exact Nat.zero_le _
    · exact Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_X, Polynomial.natDegree_C])

end Shift

/-! ### The Cauchy integral, §38.1.2 [step:I2] -/

/-- `Im (1/(y − z)) = Im z / ((y − Re z)² + (Im z)²)` for real `y`. -/
private theorem weighted_im_inv_sub (z : ℂ) (y : ℝ) :
    (1 / ((y : ℂ) - z)).im = z.im * ((y - z.re) ^ 2 + z.im ^ 2)⁻¹ := by
  rw [one_div, Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.sub_re, Complex.ofReal_re, zero_sub,
    neg_neg, div_eq_mul_inv]
  congr 2
  ring

/-- The Cauchy integral `∫ Im (1/(y − z)) dy ≤ π` for `Im z ≥ 0`. -/
private theorem weighted_cauchy_le {z : ℂ} (hz : 0 ≤ z.im) :
    ∫⁻ y : ℝ, ENNReal.ofReal (1 / ((y : ℂ) - z)).im ≤ ENNReal.ofReal Real.pi := by
  simp only [weighted_im_inv_sub]
  set a := z.re
  set b := z.im
  rcases hz.lt_or_eq with hb | hb
  · have hfun : (fun y : ℝ => b * ((y - a) ^ 2 + b ^ 2)⁻¹) =
        fun y : ℝ => b⁻¹ * (fun x : ℝ => (1 + (x / b) ^ 2)⁻¹) (y - a) := by
      funext y
      have : 0 < (y - a) ^ 2 + b ^ 2 := by positivity
      field_simp
      ring
    have hint : Integrable (fun y : ℝ => b * ((y - a) ^ 2 + b ^ 2)⁻¹) := by
      rw [hfun]
      exact ((integrable_inv_one_add_sq.comp_div hb.ne').comp_sub_right a).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => by positivity), hfun,
      integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => (1 + (x / b) ^ 2)⁻¹) a,
      Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹), integral_univ_inv_one_add_sq,
      abs_of_pos hb, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  · simp [← hb]

/-- `ofReal (Im Σ f) ≤ Σ g` when `ofReal (Im f z) ≤ g z` on the multiset. -/
private theorem weighted_ofReal_sum_le (s : Multiset ℂ) (f : ℂ → ℂ) (g : ℂ → ℝ≥0∞)
    (h : ∀ z ∈ s, ENNReal.ofReal (f z).im ≤ g z) :
    ENNReal.ofReal ((s.map f).sum.im) ≤ (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
    exact ENNReal.ofReal_add_le.trans (add_le_add (h a (Multiset.mem_cons_self a t))
      (ih fun z hz => h z (Multiset.mem_cons_of_mem hz)))

/-- A multiset sum of measurable functions is measurable, and its lower integral is the sum of
the lower integrals. -/
private theorem weighted_lintegral_sum (s : Multiset ℂ) (F : ℂ → ℝ → ℝ≥0∞)
    (hF : ∀ z, Measurable (F z)) :
    Measurable (fun y => (s.map fun z => F z y).sum) ∧
      ∫⁻ y, (s.map fun z => F z y).sum = (s.map fun z => ∫⁻ y, F z y).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ⟨(hF a).add ih.1, by rw [lintegral_add_left (hF a), ih.2]⟩

/-! ### The shifted trace bound on a coordinate block, (38.3) [eq:I3] -/

section Block

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- (38.3) [eq:I3] with the shift acting on the block where `e ≠ 0`: if `f s ≤ Im Tr((A + s E)⁻¹ E)`
wherever `A + s E` is invertible and `f s ≤ 0` elsewhere, with `E = diag(e)`, `e ≥ 0` and `A`
passive, then `∫ f⁺ ≤ π #{p : e p ≠ 0}`, through a measurable majorant. -/
private theorem weighted_block_trace {A : Matrix ι ι ℂ} (hA : IsPassive A) {e : ι → ℝ}
    (he : ∀ p, 0 ≤ e p) (f : ℝ → ℝ)
    (hf : ∀ s : ℝ, IsUnit (A + (s : ℂ) • Matrix.diagonal (fun p => (e p : ℂ))).det →
      f s ≤ (Matrix.trace ((A + (s : ℂ) • Matrix.diagonal (fun p => (e p : ℂ)))⁻¹ *
        Matrix.diagonal (fun p => (e p : ℂ)))).im)
    (hf0 : ∀ s : ℝ, ¬ IsUnit (A + (s : ℂ) • Matrix.diagonal (fun p => (e p : ℂ))).det →
      f s ≤ 0) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ s, ENNReal.ofReal (f s) ≤ g s) ∧
      ∫⁻ s, g s ≤ ENNReal.ofReal (Real.pi * ∑ p, if e p = 0 then 0 else 1) := by
  set E := Matrix.diagonal fun p => (e p : ℂ) with hE
  set P := (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C).det
    with hP
  set F : ℂ → ℝ → ℝ≥0∞ := fun z y => ENNReal.ofReal (1 / ((y : ℂ) - z)).im with hF
  have hFm : ∀ z, Measurable (F z) := fun z => by
    simp only [hF, weighted_im_inv_sub]
    fun_prop
  obtain ⟨hgm, hgi⟩ := weighted_lintegral_sum P.roots F hFm
  refine ⟨fun s => (P.roots.map fun z => F z s).sum, hgm, fun s => ?_, ?_⟩
  · by_cases hu : IsUnit (A + (s : ℂ) • E).det
    · refine (ENNReal.ofReal_le_ofReal (hf s hu)).trans ?_
      rw [weighted_trace_inv (isUnit_iff_ne_zero.mp hu)]
      exact weighted_ofReal_sum_le _ _ _ fun z _ => le_rfl
    · rw [ENNReal.ofReal_of_nonpos (hf0 s hu)]
      exact zero_le
  · rw [hgi]
    calc (P.roots.map fun z => ∫⁻ y, F z y).sum
        ≤ Multiset.card (P.roots.map fun z => ∫⁻ y, F z y) • ENNReal.ofReal Real.pi := by
          refine Multiset.sum_le_card_nsmul _ _ fun x hx => ?_
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
          exact weighted_cauchy_le (weighted_root_im hA he hz)
      _ ≤ (∑ p, if e p = 0 then 0 else 1 : ℕ) • ENNReal.ofReal Real.pi := by
          rw [Multiset.card_map]
          exact nsmul_le_nsmul_left zero_le
            ((Polynomial.card_roots' _).trans (weighted_natDegree_le A e))
      _ = ENNReal.ofReal (Real.pi * ∑ p, if e p = 0 then 0 else 1) := by
          rw [nsmul_eq_mul, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le]
          congr 1
          rw [← ENNReal.ofReal_natCast]
          congr 1
          push_cast
          rfl

end Block

/-! ### Absorption of the boundary matrices -/

section AbsGen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `-Im v*(M - i c P) v = -Im v* M v + c ‖P v‖²` for a Hermitian idempotent `P`. -/
private theorem weighted_im_sub {P : Matrix ι ι ℂ} (hPh : Pᴴ = P) (hPP : P * P = P)
    (M : Matrix ι ι ℂ) (c : ℝ) (v : ι → ℂ) :
    -(star v ⬝ᵥ ((M - (Complex.I * c) • P) *ᵥ v)).im =
      -(star v ⬝ᵥ (M *ᵥ v)).im + c * vecSq (P *ᵥ v) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    weighted_star_proj hPh hPP, smul_eq_mul]
  simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

end AbsGen

section Layer

variable {m : ℕ}

/-- The rows of `Π` at the singles are coordinate rows. -/
private theorem weighted_proj_inl (fr : LayerFrame) (i : Fin m) (q : LayerIdx m) :
    layerProj fr (Sum.inl i) q = if q = Sum.inl i then 1 else 0 := by
  rcases q with i' | ⟨ν, a⟩
  · by_cases h : i' = i
    · subst h
      simp [layerProj, layerBasis, Fintype.sum_sum_type]
    · have h' : i ≠ i' := Ne.symm h
      simp [layerProj, layerBasis, Fintype.sum_sum_type, h, h']
  · simp [layerProj, layerBasis, Fintype.sum_sum_type]

private theorem weighted_proj_transpose (fr : LayerFrame) :
    (layerProj (m := m) fr)ᵀ = layerProj fr := by
  ext p q
  simp only [layerProj, Matrix.transpose_apply]
  congr 1
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

private theorem weighted_proj_herm (fr : LayerFrame) :
    (layerProj (m := m) fr)ᴴ = layerProj fr := by
  ext p q
  simp only [layerProj, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofReal]
  congr 1
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- The columns of `Π` at the singles are coordinate columns. -/
private theorem weighted_proj_inl' (fr : LayerFrame) (i : Fin m) (p : LayerIdx m) :
    layerProj fr p (Sum.inl i) = if p = Sum.inl i then 1 else 0 := by
  have h := congrFun (congrFun (weighted_proj_transpose (m := m) fr) (Sum.inl i)) p
  rw [Matrix.transpose_apply] at h
  rw [h, weighted_proj_inl]

/-- The complex lift of the adapted basis is orthogonal. -/
private theorem weighted_basis (fr : LayerFrame) :
    ((layerBasis (m := m) fr).map fun t : ℝ => (t : ℂ))ᵀ *
        (layerBasis (m := m) fr).map (fun t : ℝ => (t : ℂ)) = 1 ∧
      (layerBasis (m := m) fr).map (fun t : ℝ => (t : ℂ)) *
        ((layerBasis (m := m) fr).map fun t : ℝ => (t : ℂ))ᵀ = 1 := by
  obtain ⟨h1, h2⟩ := layerBasis_orthogonal (m := m) fr
  refine ⟨?_, ?_⟩
  · ext c c'
    have := congrArg (fun r : ℝ => (r : ℂ)) (congrFun (congrFun h1 c) c')
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
    push_cast at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply]
    rw [this]
    split_ifs <;> simp
  · ext p q
    have := congrArg (fun r : ℝ => (r : ℂ)) (congrFun (congrFun h2 p) q)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
    push_cast at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply]
    rw [this]
    split_ifs <;> simp

/-- `Π = O E₁ Oᵀ`, with `E₁` the projection onto the retained coordinates. -/
private theorem weighted_proj_eq (fr : LayerFrame) :
    layerProj (m := m) fr = (layerBasis (m := m) fr).map (fun t : ℝ => (t : ℂ)) *
      Matrix.fromBlocks (1 : Matrix (RetIdx m) (RetIdx m) ℂ) 0 0 (0 : Matrix (Fin 4) (Fin 4) ℂ) *
      ((layerBasis (m := m) fr).map fun t : ℝ => (t : ℂ))ᵀ := by
  ext p q
  simp [layerProj, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private theorem weighted_proj_idem (fr : LayerFrame) :
    layerProj (m := m) fr * layerProj fr = layerProj fr := by
  obtain ⟨h1, -⟩ := weighted_basis (m := m) fr
  set O := (layerBasis (m := m) fr).map fun t : ℝ => (t : ℂ)
  set E := Matrix.fromBlocks (1 : Matrix (RetIdx m) (RetIdx m) ℂ) 0 0
    (0 : Matrix (Fin 4) (Fin 4) ℂ)
  have hE : E * E = E := by simp [E, Matrix.fromBlocks_multiply]
  rw [weighted_proj_eq]
  have e : O * E * Oᵀ * (O * E * Oᵀ) = O * (E * (Oᵀ * O) * E) * Oᵀ := by
    simp only [Matrix.mul_assoc]
  rw [e, h1, Matrix.mul_one, hE]

/-- `singleProj` is the real diagonal matrix of the singles. -/
private theorem weighted_single_eq :
    (singleProj : Matrix (LayerIdx m) (LayerIdx m) ℂ) =
      Matrix.diagonal fun p => ((Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) p : ℝ) : ℂ) := by
  unfold singleProj
  congr 1
  funext p
  rcases p with i | c <;> simp

private theorem weighted_single_herm : (singleProj : Matrix (LayerIdx m) (LayerIdx m) ℂ)ᴴ =
    singleProj := by
  rw [weighted_single_eq, Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  simp [Complex.conj_ofReal]

private theorem weighted_single_transpose :
    (singleProj : Matrix (LayerIdx m) (LayerIdx m) ℂ)ᵀ = singleProj :=
  Matrix.diagonal_transpose _

private theorem weighted_single_idem :
    (singleProj : Matrix (LayerIdx m) (LayerIdx m) ℂ) * singleProj = singleProj := by
  rw [weighted_single_eq, Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  rcases p with i | c <;> simp

private theorem weighted_single_apply_inl (v : LayerIdx m → ℂ) (i : Fin m) :
    (singleProj *ᵥ v) (Sum.inl i) = v (Sum.inl i) := by
  simp [singleProj, Matrix.mulVec_diagonal]

private theorem weighted_single_apply_inr (v : LayerIdx m → ℂ) (c : Fin 4 × Fin 3) :
    (singleProj *ᵥ v) (Sum.inr c) = 0 := by
  simp [singleProj, Matrix.mulVec_diagonal]

private theorem weighted_proj_single (fr : LayerFrame) :
    layerProj (m := m) fr * singleProj = singleProj := by
  ext p q
  rcases q with i | c
  · simp only [singleProj, Matrix.mul_diagonal, Sum.elim_inl, mul_one, Matrix.diagonal_apply,
      weighted_proj_inl']
    split_ifs with h
    · subst h
      simp
    · rfl
  · simp only [singleProj, Matrix.mul_diagonal, Sum.elim_inr, mul_zero, Matrix.diagonal_apply]
    split_ifs with h
    · subst h
      simp
    · rfl

private theorem weighted_single_proj (fr : LayerFrame) :
    singleProj * layerProj (m := m) fr = singleProj := by
  have h := congrArg Matrix.transpose (weighted_proj_single (m := m) fr)
  rwa [Matrix.transpose_mul, weighted_proj_transpose, weighted_single_transpose] at h

private theorem weighted_plane_herm (fr : LayerFrame) :
    (planeProj (m := m) fr)ᴴ = planeProj fr := by
  rw [planeProj, Matrix.conjTranspose_sub, weighted_proj_herm, weighted_single_herm]

private theorem weighted_plane_transpose (fr : LayerFrame) :
    (planeProj (m := m) fr)ᵀ = planeProj fr := by
  rw [planeProj, Matrix.transpose_sub, weighted_proj_transpose, weighted_single_transpose]

private theorem weighted_plane_idem (fr : LayerFrame) :
    planeProj (m := m) fr * planeProj fr = planeProj fr := by
  rw [planeProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, weighted_proj_idem,
    weighted_proj_single, weighted_single_proj, weighted_single_idem]
  abel

/-- `Π v = Π₀ v + Q v`. -/
private theorem weighted_proj_split (fr : LayerFrame) (v : LayerIdx m → ℂ) :
    layerProj fr *ᵥ v = singleProj *ᵥ v + planeProj fr *ᵥ v := by
  rw [planeProj, Matrix.sub_mulVec]
  abel

/-- `H + x Π₀ = T + D` with `D` real diagonal. -/
private theorem weighted_ham_diag (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (u : Fin 4 × Fin 3 → ℝ) (x : ℝ) :
    cornerHam T fr u + (x : ℂ) • singleProj = T + Matrix.diagonal (fun p => ((cornerDiag fr u p +
      x * Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) p : ℝ) : ℂ)) := by
  ext p q
  by_cases hpq : p = q
  · subst hpq
    rcases p with i | ⟨ν, a⟩
    · simp [cornerHam, singleProj]
      ring
    · simp [cornerHam, singleProj]
  · simp [cornerHam, singleProj, hpq]

/-- The real diagonal of `H + x Π₀` does not change `Im v* (·) v`. -/
private theorem weighted_im_ham (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (u : Fin 4 × Fin 3 → ℝ) (x : ℝ) (v : LayerIdx m → ℂ) :
    (star v ⬝ᵥ ((cornerHam T fr u + (x : ℂ) • singleProj) *ᵥ v)).im =
      (star v ⬝ᵥ (T *ᵥ v)).im := by
  rw [weighted_ham_diag, Matrix.add_mulVec, dotProduct_add, Complex.add_im, weighted_dot_diag,
    Complex.ofReal_im, add_zero]

/-- `H + x Π₀` is symmetric. -/
private theorem weighted_ham_transpose {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hT : Tᵀ = T)
    (fr : LayerFrame) (u : Fin 4 × Fin 3 → ℝ) (x : ℝ) :
    (cornerHam T fr u + (x : ℂ) • singleProj)ᵀ = cornerHam T fr u + (x : ℂ) • singleProj := by
  rw [weighted_ham_diag, Matrix.transpose_add, hT, Matrix.diagonal_transpose]

/-- `H_x = H + x Π₀` on the layer. -/
private theorem weighted_layerHam (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (ω : LayerVar → ℝ) :
    layerHam T fr ω = cornerHam T fr (fun c => ω (some c)) + ((ω none : ℝ) : ℂ) • singleProj :=
  rfl

/-- A vector annihilated by `Π` and by `H_x` vanishes when the missing compression of `H_x` is
invertible, §38.1.2 [step:I2]. -/
private theorem weighted_miss (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (ω : LayerVar → ℝ) (hU : IsUnit (layerAdapted T fr ω).toBlocks₂₂.det) (v : LayerIdx m → ℂ)
    (hP0 : layerProj fr *ᵥ v = 0) (hH : layerHam T fr ω *ᵥ v = 0) : v = 0 := by
  obtain ⟨h1, h2⟩ := weighted_basis (m := m) fr
  set O := (layerBasis (m := m) fr).map fun t : ℝ => (t : ℂ) with hO
  set E := Matrix.fromBlocks (1 : Matrix (RetIdx m) (RetIdx m) ℂ) 0 0
    (0 : Matrix (Fin 4) (Fin 4) ℂ) with hE
  set w := Oᵀ *ᵥ v with hw
  have hv : v = O *ᵥ w := by rw [hw, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have hEw : E *ᵥ w = 0 := by
    have e1 : layerProj fr *ᵥ v = O *ᵥ (E *ᵥ w) := by
      rw [weighted_proj_eq, hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have e2 : ∀ z, z = Oᵀ *ᵥ (O *ᵥ z) := fun z => by
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    rw [e2 (E *ᵥ w), ← e1, hP0, Matrix.mulVec_zero]
  have hw1 : ∀ c, w (Sum.inl c) = 0 := by
    intro c
    have := congrFun hEw (Sum.inl c)
    simpa [hE, Matrix.fromBlocks_mulVec] using this
  have hMw : layerAdapted T fr ω *ᵥ w = 0 := by
    rw [layerAdapted, ← hO, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hv, hH,
      Matrix.mulVec_zero]
  have hblk : (layerAdapted T fr ω).toBlocks₂₂ *ᵥ (fun d => w (Sum.inr d)) = 0 := by
    funext d
    have := congrFun hMw (Sum.inr d)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hw1, mul_zero,
      Finset.sum_const_zero, zero_add, Pi.zero_apply] at this
    simpa [Matrix.mulVec, dotProduct, Matrix.toBlocks₂₂] using this
  have hw2 := Matrix.eq_zero_of_mulVec_eq_zero (isUnit_iff_ne_zero.mp hU) hblk
  have hw0 : w = 0 := by
    funext q
    rcases q with c | d
    · exact hw1 c
    · exact congrFun hw2 d
  rw [hv, hw0, Matrix.mulVec_zero]

/-- A vector annihilated by `Π₀` and by `M` vanishes when the corner block of `M` is
invertible. -/
private theorem weighted_corner (M : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (hU : IsUnit (M.submatrix Sum.inr Sum.inr).det) (v : LayerIdx m → ℂ)
    (h0 : singleProj *ᵥ v = 0) (hM : M *ᵥ v = 0) : v = 0 := by
  have hv1 : ∀ i, v (Sum.inl i) = 0 := by
    intro i
    rw [← weighted_single_apply_inl v i, h0, Pi.zero_apply]
  have hblk : M.submatrix Sum.inr Sum.inr *ᵥ (fun d => v (Sum.inr d)) = 0 := by
    funext d
    have := congrFun hM (Sum.inr d)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hv1, mul_zero,
      Finset.sum_const_zero, zero_add, Pi.zero_apply] at this
    simpa [Matrix.mulVec, dotProduct] using this
  have hv2 := Matrix.eq_zero_of_mulVec_eq_zero (isUnit_iff_ne_zero.mp hU) hblk
  funext q
  rcases q with c | d
  · exact hv1 c
  · exact congrFun hv2 d

end Layer

/-! ### Measurability -/

section Meas

variable {m : ℕ}

/-- On the set where `A` is invertible, `A⁻¹` is continuous. -/
private theorem weighted_inv_contOn {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : X → Matrix ι ι ℂ} (hA : Continuous A) :
    ContinuousOn (fun x => (A x)⁻¹) {x | (A x).det ≠ 0} := by
  refine ((hA.matrix_det.continuousOn.inv₀ fun x hx => hx).smul
    hA.matrix_adjugate.continuousOn).congr fun x _ => ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rfl

private theorem weighted_meas_inv {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι] {A : X → Matrix ι ι ℂ}
    (hA : Continuous A) {Φ : Matrix ι ι ℂ → ℝ} (hΦ : Continuous Φ) :
    Measurable fun x => Φ (A x)⁻¹ := by
  classical
  set U := {x | (A x).det ≠ 0} with hUdef
  have hU : IsOpen U := isOpen_ne_fun hA.matrix_det continuous_const
  have e : (fun x => Φ (A x)⁻¹) = U.piecewise (fun x => Φ (A x)⁻¹) (fun _ => Φ 0) := by
    funext x
    by_cases hx : x ∈ U
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      have : ¬ IsUnit (A x).det := by
        rw [isUnit_iff_ne_zero]
        exact hx
      rw [nonsing_inv_apply_not_isUnit _ this]
  rw [e]
  exact ContinuousOn.measurable_piecewise (hΦ.comp_continuousOn (weighted_inv_contOn hA))
    continuousOn_const hU.measurableSet

private theorem weighted_cornerHam_cont (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) : Continuous fun u => cornerHam T fr u := by
  unfold cornerHam
  refine continuous_const.add (Continuous.matrix_diagonal (continuous_pi fun p => ?_))
  refine Complex.continuous_ofReal.comp ?_
  rcases p with i | ⟨μ, a⟩
  · simp only [cornerDiag, Sum.elim_inl]
    exact continuous_const
  · simp only [cornerDiag, Sum.elim_inr]
    fun_prop

private theorem weighted_layerHam_cont (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) : Continuous fun ω : LayerVar → ℝ => layerHam T fr ω := by
  unfold layerHam
  exact ((weighted_cornerHam_cont T fr).comp (continuous_pi fun c => continuous_apply (some c))).add
    ((Complex.continuous_ofReal.comp (continuous_apply none)).smul continuous_const)

private theorem weighted_vecSq_cont {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {f : X → ι → ℂ} (hf : Continuous f) : Continuous fun x => vecSq (f x) := by
  unfold vecSq
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hf).norm.pow 2

private theorem weighted_cornerWeight_meas (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) (k : LayerIdx m → ℂ) : Measurable fun u => cornerWeight T fr k u := by
  have h1 : Continuous fun u => cornerHam T fr u - Complex.I • layerProj fr :=
    (weighted_cornerHam_cont T fr).sub continuous_const
  have h2 : Continuous fun R : Matrix (LayerIdx m) (LayerIdx m) ℂ =>
      vecSq (layerProj fr *ᵥ (R *ᵥ k)) :=
    weighted_vecSq_cont (continuous_const.matrix_mulVec
      (continuous_id.matrix_mulVec continuous_const))
  exact weighted_meas_inv h1 h2

private theorem weighted_layerWeight_meas (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) (k : LayerIdx m → ℂ) : Measurable fun ω => layerWeight T fr k ω := by
  have h1 : Continuous fun ω => layerHam T fr ω - Complex.I • layerProj fr :=
    (weighted_layerHam_cont T fr).sub continuous_const
  have h2 : Continuous fun R : Matrix (LayerIdx m) (LayerIdx m) ℂ =>
      vecSq (layerProj fr *ᵥ (R *ᵥ k)) :=
    weighted_vecSq_cont (continuous_const.matrix_mulVec
      (continuous_id.matrix_mulVec continuous_const))
  exact weighted_meas_inv h1 h2

private theorem weighted_pass_meas (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (η : ℝ) : MeasurableSet {u | TestsPass T fr u η} := by
  have h1 : Continuous fun u => cornerHam T fr u - Complex.I • singleProj -
      (Complex.I * η) • planeProj fr :=
    ((weighted_cornerHam_cont T fr).sub continuous_const).sub continuous_const
  have hfail : ∀ ν j, MeasurableSet {u | TestFails T fr u η ν j} := by
    intro ν j
    have h2 : Continuous fun R : Matrix (LayerIdx m) (LayerIdx m) ℂ =>
        η * (testVec fr ν j ⬝ᵥ (R *ᵥ testVec fr ν j)).im :=
      continuous_const.mul (Complex.continuous_im.comp
        (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)))
    exact measurableSet_le measurable_const (weighted_meas_inv h1 h2)
  have e : {u | TestsPass T fr u η} = ⋂ ν, ⋂ j, {u | TestFails T fr u η ν j}ᶜ := by
    ext u
    simp [TestsPass]
  rw [e]
  exact MeasurableSet.iInter fun ν => MeasurableSet.iInter fun j => (hfail ν j).compl

/-- The event `‖Π H_x⁻¹ Π‖ ≤ t` with `H_x` invertible is measurable. -/
private theorem weighted_projInvLe_meas (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) (t : ℝ) : MeasurableSet {ω : LayerVar → ℝ | ProjInvLe T fr ω t} := by
  have hc := weighted_layerHam_cont (m := m) T fr
  set U := {ω : LayerVar → ℝ | (layerHam T fr ω).det ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne_fun hc.matrix_det continuous_const
  set C := {N : Matrix (LayerIdx m) (LayerIdx m) ℂ | resOpLe N t} with hC
  have hCc : IsClosed C := by
    have e : C = ⋂ u : LayerIdx m → ℂ,
        {N : Matrix (LayerIdx m) (LayerIdx m) ℂ |
          ∑ i, ‖(N *ᵥ u) i‖ ^ 2 ≤ t ^ 2 * ∑ i, ‖u i‖ ^ 2} := by
      ext N
      simp [hC, resOpLe]
    rw [e]
    exact isClosed_iInter fun u => isClosed_le (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)).norm.pow 2)
      continuous_const
  set F := fun ω : LayerVar → ℝ => layerProj fr * (layerHam T fr ω)⁻¹ * layerProj fr with hF
  have hFc : ContinuousOn F U := by
    have hg : Continuous fun R : Matrix (LayerIdx m) (LayerIdx m) ℂ =>
        layerProj fr * R * layerProj fr :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact hg.comp_continuousOn (weighted_inv_contOn hc)
  have hO := hFc.isOpen_inter_preimage hUo hCc.isOpen_compl
  have e : {ω : LayerVar → ℝ | ProjInvLe T fr ω t} = U \ (U ∩ F ⁻¹' Cᶜ) := by
    ext ω
    simp only [ProjInvLe, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_compl_iff, hU, hC, hF, isUnit_iff_ne_zero]
    tauto
  rw [e]
  exact hUo.measurableSet.diff hO.measurableSet

end Meas

/-! ### The corner weight is integrable on the box, (38.3) [eq:I3] -/

section Integrable

variable {m : ℕ}

/-- `H + x Π₀ - iΠ` absorbs `1` on `Π`. -/
private theorem weighted_absorb_proj {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hP : IsPassive T)
    (fr : LayerFrame) (u : Fin 4 × Fin 3 → ℝ) (x : ℝ) :
    AbsorbsOn (cornerHam T fr u + (x : ℂ) • singleProj - Complex.I • layerProj fr)
      (layerProj fr) 1 := by
  intro v
  have h := weighted_im_sub (weighted_proj_herm fr) (weighted_proj_idem fr)
    (cornerHam T fr u + (x : ℂ) • singleProj) 1 v
  rw [Complex.ofReal_one, mul_one] at h
  rw [h, weighted_im_ham]
  linarith [hP v]

/-- `H - iΠ` absorbs `1` on `Π`. -/
private theorem weighted_absorb_corner {T : Matrix (LayerIdx m) (LayerIdx m) ℂ}
    (hP : IsPassive T) (fr : LayerFrame) (u : Fin 4 × Fin 3 → ℝ) :
    AbsorbsOn (cornerHam T fr u - Complex.I • layerProj fr) (layerProj fr) 1 := by
  have h := weighted_absorb_proj hP fr u 0
  rwa [Complex.ofReal_zero, zero_smul, add_zero] at h

/-- The shift `s` of the triple `ν` enters the corner Hamiltonian as `s I_ν`. -/
private theorem weighted_cornerHam_update (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) (u : Fin 4 × Fin 3 → ℝ) (ν : Fin 4) (s : ℝ) :
    cornerHam T fr (Function.update u (ν, 0) s) =
      cornerHam T fr (Function.update u (ν, 0) 0) + (s : ℂ) • Matrix.diagonal fun p =>
        ((Sum.elim (fun _ => (0 : ℝ)) (fun c : Fin 4 × Fin 3 => if c.1 = ν then 1 else 0) p :
          ℝ) : ℂ) := by
  simp only [cornerHam, add_assoc, ← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 2
  funext p
  rcases p with i | ⟨ν', a⟩
  · simp [cornerDiag]
  · simp [cornerDiag, Function.update_apply]
    split_ifs
    · simp_all
      ring
    · simp_all

/-- `Im Tr((H - iΠ)⁻¹ I_ν) ≥ 0`. -/
private theorem weighted_tr_nonneg {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hP : IsPassive T)
    (fr : LayerFrame) (u : Fin 4 × Fin 3 → ℝ) (ν : Fin 4) :
    0 ≤ (Matrix.trace ((cornerHam T fr u - Complex.I • layerProj fr)⁻¹ * Matrix.diagonal fun p =>
      ((Sum.elim (fun _ => (0 : ℝ)) (fun c : Fin 4 × Fin 3 => if c.1 = ν then 1 else 0) p :
        ℝ) : ℂ))).im := by
  set A := cornerHam T fr u - Complex.I • layerProj fr with hA
  rw [weighted_trace_diag]
  refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ ?_
  · rcases p with i | c
    · simp
    · simp only [Sum.elim_inr]
      split_ifs <;> norm_num
  · by_cases hu : IsUnit A.det
    · have h := weighted_im_diag hu (weighted_absorb_corner hP fr u) p
      linarith [weighted_vecSq_nonneg (layerProj fr *ᵥ (A⁻¹ *ᵥ Pi.single p 1))]
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ hu]
      simp

/-- `ρ₀ ≤ ‖k‖² (m + Σ_ν Im Tr((H - iΠ)⁻¹ I_ν))`, §38.1.2 [step:I2]. -/
private theorem weighted_weight_le {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hP : IsPassive T)
    (fr : LayerFrame) (k : LayerIdx m → ℂ) (u : Fin 4 × Fin 3 → ℝ) :
    cornerWeight T fr k u ≤ vecSq k * (m + ∑ ν : Fin 4,
      (Matrix.trace ((cornerHam T fr u - Complex.I • layerProj fr)⁻¹ * Matrix.diagonal fun p =>
        ((Sum.elim (fun _ => (0 : ℝ)) (fun c : Fin 4 × Fin 3 => if c.1 = ν then 1 else 0) p :
          ℝ) : ℂ))).im) := by
  set A := cornerHam T fr u - Complex.I • layerProj fr with hA
  have hk0 := weighted_vecSq_nonneg k
  by_cases hu : IsUnit A.det
  · have habs := weighted_absorb_corner hP fr u
    rw [← hA] at habs
    -- Cauchy–Schwarz over the columns and the diagonal entries of the inverse
    have h1 : cornerWeight T fr k u ≤
        vecSq k * ∑ j ∈ Finset.univ, vecSq ((layerProj fr * A⁻¹) *ᵥ Pi.single j 1) := by
      have := weighted_cs (layerProj fr * A⁻¹) Finset.univ k (fun j hj => absurd
        (Finset.mem_univ j) hj)
      rw [← Matrix.mulVec_mulVec] at this
      exact this
    have h2 : ∀ j, vecSq ((layerProj fr * A⁻¹) *ᵥ Pi.single j 1) ≤ (A⁻¹ j j).im := by
      intro j
      have := weighted_im_diag hu habs j
      rw [one_mul, Matrix.mulVec_mulVec] at this
      exact this
    -- the singles: `Im (A⁻¹)_{ii} ≤ 1`
    have h3 : ∀ i : Fin m, (A⁻¹ (Sum.inl i) (Sum.inl i)).im ≤ 1 := by
      intro i
      have hd := weighted_im_diag hu habs (Sum.inl i)
      rw [one_mul] at hd
      set g := A⁻¹ *ᵥ Pi.single (Sum.inl i) 1 with hg
      have hgi : g (Sum.inl i) = A⁻¹ (Sum.inl i) (Sum.inl i) := by
        rw [hg, Matrix.mulVec_single_one]
        rfl
      have hPg : (layerProj fr *ᵥ g) (Sum.inl i) = g (Sum.inl i) := by
        simp [Matrix.mulVec, dotProduct, weighted_proj_inl]
      have h4 : ‖g (Sum.inl i)‖ ^ 2 ≤ vecSq (layerProj fr *ᵥ g) := by
        rw [← hPg]
        exact Finset.single_le_sum (f := fun q => ‖(layerProj fr *ᵥ g) q‖ ^ 2)
          (fun q _ => sq_nonneg _) (Finset.mem_univ _)
      rw [hgi] at h4
      have h5 := Complex.im_le_norm (A⁻¹ (Sum.inl i) (Sum.inl i))
      nlinarith [norm_nonneg (A⁻¹ (Sum.inl i) (Sum.inl i))]
    -- the triples: `Σ_{(ν,a)} Im (A⁻¹)_{(ν,a)(ν,a)} = Σ_ν Im Tr(A⁻¹ I_ν)`
    have h5 : ∑ c : Fin 4 × Fin 3, (A⁻¹ (Sum.inr c) (Sum.inr c)).im = ∑ ν : Fin 4,
        (Matrix.trace (A⁻¹ * Matrix.diagonal fun p =>
          ((Sum.elim (fun _ => (0 : ℝ)) (fun c : Fin 4 × Fin 3 => if c.1 = ν then 1 else 0) p :
            ℝ) : ℂ))).im := by
      simp only [weighted_trace_diag, Fintype.sum_sum_type, Sum.elim_inl, zero_mul,
        Finset.sum_const_zero, zero_add, Sum.elim_inr, ite_mul, one_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_ite_eq]; simp
    have h6 : ∑ j, (A⁻¹ j j).im ≤ m + ∑ ν : Fin 4,
        (Matrix.trace (A⁻¹ * Matrix.diagonal fun p =>
          ((Sum.elim (fun _ => (0 : ℝ)) (fun c : Fin 4 × Fin 3 => if c.1 = ν then 1 else 0) p :
            ℝ) : ℂ))).im := by
      rw [Fintype.sum_sum_type, h5]
      have : ∑ i : Fin m, (A⁻¹ (Sum.inl i) (Sum.inl i)).im ≤ m := by
        calc ∑ i : Fin m, (A⁻¹ (Sum.inl i) (Sum.inl i)).im ≤ ∑ _i : Fin m, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => h3 i
          _ = m := by simp
      linarith
    calc cornerWeight T fr k u
        ≤ vecSq k * ∑ j ∈ Finset.univ, vecSq ((layerProj fr * A⁻¹) *ᵥ Pi.single j 1) := h1
      _ ≤ vecSq k * ∑ j, (A⁻¹ j j).im :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h2 j) hk0
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 hk0
  · have h0 : cornerWeight T fr k u = 0 := by
      simp only [cornerWeight]
      rw [← hA, Matrix.nonsing_inv_apply_not_isUnit _ hu]
      simp [vecSq]
    rw [h0]
    refine mul_nonneg hk0 (add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun ν _ => ?_))
    rw [← hA] at *
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hu]
    simp

end Integrable

section Integrable2

variable {m : ℕ}

/-- (38.3) [eq:I3] on the triple `ν`: `∫ Im Tr((H - iΠ)⁻¹ I_ν) ds_ν ≤ 3π`. -/
private theorem weighted_line_int {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hP : IsPassive T)
    (fr : LayerFrame) (u : Fin 4 × Fin 3 → ℝ) (ν : Fin 4) :
    ∫⁻ y : ℝ, ENNReal.ofReal (Matrix.trace ((cornerHam T fr (Function.update u (ν, 0) y) -
      Complex.I • layerProj fr)⁻¹ * Matrix.diagonal fun p =>
        ((Sum.elim (fun _ => (0 : ℝ)) (fun c : Fin 4 × Fin 3 => if c.1 = ν then 1 else 0) p :
          ℝ) : ℂ))).im ≤ ENNReal.ofReal (3 * Real.pi) := by
  set e : LayerIdx m → ℝ := fun p =>
    Sum.elim (fun _ => (0 : ℝ)) (fun c : Fin 4 × Fin 3 => if c.1 = ν then 1 else 0) p with he
  set E := Matrix.diagonal fun p => ((e p : ℝ) : ℂ) with hE
  set A := cornerHam T fr (Function.update u (ν, 0) 0) - Complex.I • layerProj fr with hA
  have hAs : ∀ s : ℝ, cornerHam T fr (Function.update u (ν, 0) s) - Complex.I • layerProj fr =
      A + (s : ℂ) • E := by
    intro s
    rw [hA, weighted_cornerHam_update T fr u ν s]
    abel
  have hA0 : IsPassive A := fun v => by
    have := weighted_absorb_corner hP fr (Function.update u (ν, 0) 0) v
    linarith [weighted_vecSq_nonneg (layerProj fr *ᵥ v)]
  have he0 : ∀ p, 0 ≤ e p := by
    intro p
    rcases p with i | c
    · simp [he]
    · simp only [he, Sum.elim_inr]
      split_ifs <;> norm_num
  obtain ⟨g, -, hfg, hgi⟩ := weighted_block_trace hA0 he0
    (fun s => (Matrix.trace ((A + (s : ℂ) • E)⁻¹ * E)).im) (fun s _ => le_rfl)
    (fun s hs => by
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hs]
      simp)
  have hc : (Finset.univ.filter fun x : Fin 4 × Fin 3 => x.1 = ν).card = 3 := by
    fin_cases ν <;> decide
  have h3 : (∑ p, if e p = 0 then (0 : ℝ) else 1) = 3 := by
    simp [he, Fintype.sum_sum_type, hc]
  rw [h3, mul_comm] at hgi
  calc ∫⁻ y : ℝ, ENNReal.ofReal (Matrix.trace ((cornerHam T fr (Function.update u (ν, 0) y) -
          Complex.I • layerProj fr)⁻¹ * E)).im
        = ∫⁻ y : ℝ, ENNReal.ofReal (Matrix.trace ((A + (y : ℂ) • E)⁻¹ * E)).im := by
          congr 1
          funext y
          rw [hAs y]
    _ ≤ ∫⁻ y, g y := lintegral_mono hfg
    _ ≤ _ := hgi

/-- The box condition along the line through `x` in the direction `i`. -/
private theorem weighted_box_update {h : ℝ} (hh : 0 ≤ h) (x : Fin 4 × Fin 3 → ℝ)
    (i : Fin 4 × Fin 3) (y : ℝ) :
    Function.update x i y ∈ cornerBox h ↔
      Function.update x i 0 ∈ cornerBox h ∧ y ∈ Set.Icc (-h) h := by
  simp only [cornerBox, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro H
    refine ⟨fun j => ?_, by simpa using H i⟩
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, Set.mem_Icc]
      constructor <;> linarith
    · simpa [Function.update_of_ne hj] using H j
  · rintro ⟨H, hy⟩ j
    by_cases hj : j = i
    · subst hj
      simpa using hy
    · simpa [Function.update_of_ne hj] using H j

private theorem weighted_box_meas (h : ℝ) : MeasurableSet (cornerBox h) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

private theorem weighted_box_vol (h : ℝ) :
    volume (cornerBox h) = ENNReal.ofReal (2 * h) ^ 12 := by
  rw [cornerBox, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin]
  congr 1
  ring_nf

/-- A bound on every line in the direction `i` bounds the integral over the box. -/
private theorem weighted_box_int {h : ℝ} (hh : 0 < h) (i : Fin 4 × Fin 3)
    {F : (Fin 4 × Fin 3 → ℝ) → ℝ≥0∞} (hF : Measurable F) {K : ℝ≥0∞}
    (hK : ∀ x, ∫⁻ y, F (Function.update x i y) ≤ K) :
    ∫⁻ u in cornerBox h, F u ≤ K / ENNReal.ofReal (2 * h) * volume (cornerBox h) := by
  have hbm := weighted_box_meas h
  set c := K / ENNReal.ofReal (2 * h) with hc
  have h2h : ENNReal.ofReal (2 * h) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  rw [← lintegral_indicator hbm, ← lintegral_indicator_const hbm c, volume_pi]
  refine lintegral_le_of_lmarginal_le {i} (hF.indicator hbm) (measurable_const.indicator hbm) ?_
  intro x
  rw [lmarginal_singleton, lmarginal_singleton]
  by_cases hx : Function.update x i 0 ∈ cornerBox h
  · have e1 : ∀ y, (cornerBox h).indicator F (Function.update x i y) =
        (Set.Icc (-h) h).indicator (fun y => F (Function.update x i y)) y := by
      intro y
      by_cases hy : y ∈ Set.Icc (-h) h
      · rw [Set.indicator_of_mem ((weighted_box_update hh.le x i y).mpr ⟨hx, hy⟩),
          Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (fun hm => hy ((weighted_box_update hh.le x i y).mp hm).2),
          Set.indicator_of_notMem hy]
    have e2 : ∀ y, (cornerBox h).indicator (fun _ => c) (Function.update x i y) =
        (Set.Icc (-h) h).indicator (fun _ => c) y := by
      intro y
      by_cases hy : y ∈ Set.Icc (-h) h
      · rw [Set.indicator_of_mem ((weighted_box_update hh.le x i y).mpr ⟨hx, hy⟩),
          Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (fun hm => hy ((weighted_box_update hh.le x i y).mp hm).2),
          Set.indicator_of_notMem hy]
    simp_rw [e1, e2]
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
    calc ∫⁻ y, (Set.Icc (-h) h).indicator (fun y => F (Function.update x i y)) y
        ≤ ∫⁻ y, F (Function.update x i y) := lintegral_mono (Set.indicator_le_self _ _)
      _ ≤ K := hK x
      _ = c * ENNReal.ofReal (h - -h) := by
          rw [show h - -h = 2 * h by ring, hc]
          exact (ENNReal.div_mul_cancel h2h ENNReal.ofReal_ne_top).symm
  · have e1 : ∀ y, (cornerBox h).indicator F (Function.update x i y) = 0 := fun y =>
      Set.indicator_of_notMem (fun hm => hx ((weighted_box_update hh.le x i y).mp hm).1) _
    simp_rw [e1]
    simp

/-- The corner weight has finite integral over the box, §38.1.2 [step:I2]. -/
private theorem weighted_int_finite {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hP : IsPassive T)
    (fr : LayerFrame) (k : LayerIdx m → ℂ) {h : ℝ} (hh : 0 < h) :
    ∫⁻ u in cornerBox h, ENNReal.ofReal (cornerWeight T fr k u) ≠ ∞ := by
  have hvol : volume (cornerBox h) ≠ ∞ := by
    rw [weighted_box_vol h]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have h2h : ENNReal.ofReal (2 * h) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have hfm : ∀ ν : Fin 4, Measurable fun u => ENNReal.ofReal (Matrix.trace
      ((cornerHam T fr u - Complex.I • layerProj fr)⁻¹ * Matrix.diagonal fun p =>
        ((Sum.elim (fun _ => (0 : ℝ)) (fun c : Fin 4 × Fin 3 => if c.1 = ν then 1 else 0) p :
          ℝ) : ℂ))).im := fun ν =>
    ENNReal.measurable_ofReal.comp (weighted_meas_inv
      ((weighted_cornerHam_cont T fr).sub continuous_const)
      (Complex.continuous_im.comp (continuous_id.matrix_mul continuous_const).matrix_trace))
  have hfin : ∀ ν : Fin 4, ∫⁻ u in cornerBox h, ENNReal.ofReal (Matrix.trace
      ((cornerHam T fr u - Complex.I • layerProj fr)⁻¹ * Matrix.diagonal fun p =>
        ((Sum.elim (fun _ => (0 : ℝ)) (fun c : Fin 4 × Fin 3 => if c.1 = ν then 1 else 0) p :
          ℝ) : ℂ))).im ≠ ∞ := by
    intro ν
    refine ne_top_of_le_ne_top ?_ (weighted_box_int hh (ν, 0) (hfm ν)
      (fun x => weighted_line_int hP fr x ν))
    exact ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.ofReal_ne_top h2h) hvol
  have hpt : ∀ u, ENNReal.ofReal (cornerWeight T fr k u) ≤ ENNReal.ofReal (vecSq k) *
      ((m : ℝ≥0∞) + ∑ ν : Fin 4, ENNReal.ofReal (Matrix.trace
        ((cornerHam T fr u - Complex.I • layerProj fr)⁻¹ * Matrix.diagonal fun p =>
          ((Sum.elim (fun _ => (0 : ℝ)) (fun c : Fin 4 × Fin 3 => if c.1 = ν then 1 else 0) p :
            ℝ) : ℂ))).im) := by
    intro u
    refine (ENNReal.ofReal_le_ofReal (weighted_weight_le hP fr k u)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (weighted_vecSq_nonneg k), ENNReal.ofReal_add (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun ν _ => weighted_tr_nonneg hP fr u ν),
      ENNReal.ofReal_sum_of_nonneg (fun ν _ => weighted_tr_nonneg hP fr u ν),
      ENNReal.ofReal_natCast]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
    lintegral_finsetSum _ (fun ν _ => hfm ν), lintegral_const]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_, ?_⟩)
  · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hvol
  · exact ENNReal.sum_ne_top.mpr fun ν _ => hfin ν

end Integrable2

/-! ### All eight tests pass on most of the weight, (38.7) [eq:I7] -/

/-- (38.7) with the slope constant `c₁ ≤ 1`. -/
private theorem weighted_tests :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ (m : ℕ) (fr : LayerFrame) (h : ℝ), 0 < h → h ≤ 1 →
      ∀ T : Matrix (LayerIdx m) (LayerIdx m) ℂ, Tᵀ = T → IsPassive T →
      ∀ k : LayerIdx m → ℂ,
        ENNReal.ofReal (3 / 4) * ∫⁻ u in cornerBox h, ENNReal.ofReal (cornerWeight T fr k u) ≤
          ∫⁻ u in cornerBox h ∩ {u | TestsPass T fr u (c₁ * h ^ 4)},
            ENNReal.ofReal (cornerWeight T fr k u) := by
  obtain ⟨C, ϑ₀, hC, hϑ₀, H⟩ := test_weight_bound
  set δ := min 1 (1 / (64 * C)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδC : C * δ ≤ 1 / 64 := by
    have : δ ≤ 1 / (64 * C) := min_le_right _ _
    calc C * δ ≤ C * (1 / (64 * C)) := mul_le_mul_of_nonneg_left this hC.le
      _ = 1 / 64 := by field_simp
  set ϑ := min ϑ₀ δ with hϑ
  have hϑ0 : 0 < ϑ := lt_min hϑ₀ hδ0
  have hϑϑ : ϑ ≤ ϑ₀ := min_le_left _ _
  have hϑδ : ϑ ≤ δ := min_le_right _ _
  refine ⟨δ * ϑ ^ 2, by positivity, ?_, ?_⟩
  · have hϑ1 : ϑ ≤ 1 := hϑδ.trans hδ1
    calc δ * ϑ ^ 2 ≤ 1 * 1 ^ 2 := by gcongr
      _ = 1 := by norm_num
  intro m fr h hh hh1 T hT hP k
  set ρ : (Fin 4 × Fin 3 → ℝ) → ℝ≥0∞ := fun u => ENNReal.ofReal (cornerWeight T fr k u) with hρ
  set I := ∫⁻ u in cornerBox h, ρ u with hI
  have hIfin : I ≠ ∞ := weighted_int_finite hP fr k hh
  set G := cornerBox h ∩ {u | TestsPass T fr u (δ * ϑ ^ 2 * h ^ 4)} with hG
  set F : Fin 4 × Fin 2 → Set (Fin 4 × Fin 3 → ℝ) := fun p =>
    cornerBox h ∩ {u | TestFails T fr u (δ * ϑ ^ 2 * h ^ 4) p.1 p.2} with hF
  have hbad : ∀ p, ∫⁻ u in F p, ρ u ≤ ENNReal.ofReal (1 / 32) * I := by
    intro p
    refine (H ϑ δ hϑ0 hϑϑ hδ0 hδ1 m fr h hh hh1 T hT hP k p.1 p.2).trans ?_
    gcongr
    nlinarith
  have hsub : cornerBox h ⊆ G ∪ ⋃ p, F p := by
    intro u hu
    by_cases hg : TestsPass T fr u (δ * ϑ ^ 2 * h ^ 4)
    · exact Or.inl ⟨hu, hg⟩
    · right
      simp only [TestsPass, not_forall, not_not] at hg
      obtain ⟨ν, j, hj⟩ := hg
      exact Set.mem_iUnion.mpr ⟨(ν, j), hu, hj⟩
  have h8 : ((8 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 32) = ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hmain : I ≤ (∫⁻ u in G, ρ u) + ENNReal.ofReal (1 / 4) * I := by
    calc I ≤ ∫⁻ u in G ∪ ⋃ p, F p, ρ u := lintegral_mono_set hsub
      _ ≤ (∫⁻ u in G, ρ u) + ∫⁻ u in ⋃ p, F p, ρ u := lintegral_union_le _ _ _
      _ ≤ (∫⁻ u in G, ρ u) + ∑' p, ∫⁻ u in F p, ρ u := by
          gcongr
          exact lintegral_iUnion_le _ _
      _ ≤ (∫⁻ u in G, ρ u) + ∑ _p : Fin 4 × Fin 2, ENNReal.ofReal (1 / 32) * I := by
          rw [tsum_fintype]
          gcongr with p
          exact hbad p
      _ = (∫⁻ u in G, ρ u) + ENNReal.ofReal (1 / 4) * I := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
          norm_num
          rw [← h8]
          norm_num
  have hsplit : I = ENNReal.ofReal (3 / 4) * I + ENNReal.ofReal (1 / 4) * I := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hfin2 : ENNReal.ofReal (1 / 4) * I ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIfin
  exact ENNReal.le_of_add_le_add_right hfin2 (hsplit.symm.le.trans hmain)

/-- (38.7): with `η = c₁ h⁴`, `E[ρ₀ 1_𝒢] ≥ (3/4) E ρ₀` over the corners. -/
theorem tests_weight :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (m : ℕ) (fr : LayerFrame) (h : ℝ), 0 < h → h ≤ 1 →
      ∀ T : Matrix (LayerIdx m) (LayerIdx m) ℂ, Tᵀ = T → IsPassive T →
      ∀ k : LayerIdx m → ℂ,
        ENNReal.ofReal (3 / 4) * ∫⁻ u in cornerBox h, ENNReal.ofReal (cornerWeight T fr k u) ≤
          ∫⁻ u in cornerBox h ∩ {u | TestsPass T fr u (c₁ * h ^ 4)},
            ENNReal.ofReal (cornerWeight T fr k u) := by
  obtain ⟨c₁, hc₁, -, H⟩ := weighted_tests
  exact ⟨c₁, hc₁, H⟩

/-! ### Restoring the common shift, §38.1.4 [step:I4] -/

section Restore

variable {m : ℕ}

/-- (38.15) [eq:I15]: on `𝒢`, the blocks of `G_* = (H - iΠ₀)⁻¹` satisfy
`‖Π₀ G_* Π‖, ‖Π G_* Π₀‖ ≤ 2 η^{-1/2}` and `‖Π G_* Π‖ ≤ 4 η⁻¹`. -/
private theorem weighted_blocks {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hT : Tᵀ = T)
    (hP : IsPassive T) (fr : LayerFrame) (u : Fin 4 × Fin 3 → ℝ) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (hpass : TestsPass T fr u η)
    (hG : IsUnit (cornerHam T fr u - Complex.I • singleProj -
      (Complex.I * η) • planeProj fr).det)
    (hG' : IsUnit (cornerHam T fr u - Complex.I • singleProj).det) :
    (∀ w, slope_Norm (singleProj *ᵥ ((cornerHam T fr u - Complex.I • singleProj)⁻¹ *ᵥ
        (layerProj fr *ᵥ w))) ≤ 2 / Real.sqrt η * slope_Norm w) ∧
      (∀ w, slope_Norm (layerProj fr *ᵥ ((cornerHam T fr u - Complex.I • singleProj)⁻¹ *ᵥ
        (singleProj *ᵥ w))) ≤ 2 / Real.sqrt η * slope_Norm w) ∧
      (∀ w, slope_Norm (layerProj fr *ᵥ ((cornerHam T fr u - Complex.I • singleProj)⁻¹ *ᵥ
        (layerProj fr *ᵥ w))) ≤ 4 / η * slope_Norm w) := by
  set A := cornerHam T fr u - Complex.I • singleProj with hA
  set P₀ : Matrix (LayerIdx m) (LayerIdx m) ℂ := singleProj with hP₀
  set Q := planeProj (m := m) fr with hQ
  set σ := Real.sqrt η with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr hη
  have hσ2 : σ ^ 2 = η := Real.sq_sqrt hη.le
  have hσ1 : σ ≤ 1 := by
    rw [hσ, Real.sqrt_le_one]
    exact hη1
  have hησ : η ≤ σ := by nlinarith
  have hs1 : 1 ≤ 1 / σ := by rw [le_div_iff₀ hσ0]; linarith
  have hsη : 1 / σ ≤ 1 / η := one_div_le_one_div_of_le hη hησ
  have hss : 1 / σ * (1 / σ) = 1 / η := by rw [← hσ2]; field_simp
  have hP₀h : P₀ᴴ = P₀ := weighted_single_herm
  have hP₀i : P₀ * P₀ = P₀ := weighted_single_idem
  have hQh : Qᴴ = Q := weighted_plane_herm fr
  have hQi : Q * Q = Q := weighted_plane_idem fr
  -- absorption of `A` on `Π₀`
  have habs : ∀ g, vecSq (P₀ *ᵥ g) ≤ -(star g ⬝ᵥ (A *ᵥ g)).im := by
    intro g
    have h := weighted_im_sub hP₀h hP₀i (cornerHam T fr u) 1 g
    rw [Complex.ofReal_one, mul_one] at h
    rw [hA, h]
    have h2 := weighted_im_ham T fr u 0 g
    rw [Complex.ofReal_zero, zero_smul, add_zero] at h2
    rw [h2]
    linarith [hP g]
  have hsolve : ∀ z, A *ᵥ (A⁻¹ *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hG', Matrix.one_mulVec]
  -- `‖Π₀ g‖² ≤ |g* z|` for `g = A⁻¹ z`
  have hkey : ∀ z, vecSq (P₀ *ᵥ (A⁻¹ *ᵥ z)) ≤ ‖star (A⁻¹ *ᵥ z) ⬝ᵥ z‖ := by
    intro z
    have h := habs (A⁻¹ *ᵥ z)
    rw [hsolve] at h
    exact h.trans ((neg_le_abs _).trans (Complex.abs_im_le_norm _))
  have hcomp := test_complement fr T hT hP u hη hη1 hG hG' hpass
  rw [weighted_resOpLe_iff (by positivity)] at hcomp
  -- (R1) `‖Π₀ G_* Π₀ w‖ ≤ ‖w‖`
  have hR1 : ∀ w, slope_Norm (P₀ *ᵥ (A⁻¹ *ᵥ (P₀ *ᵥ w))) ≤ slope_Norm w := by
    intro w
    have h := hkey (P₀ *ᵥ w)
    rw [weighted_star_herm hP₀h, ← weighted_norm_sq] at h
    have h2 := (weighted_dot_le (star (P₀ *ᵥ (A⁻¹ *ᵥ (P₀ *ᵥ w)))) w).trans_eq'
      rfl
    rw [weighted_norm_star] at h2
    have h3 := h.trans h2
    have h0 := weighted_norm_nonneg (P₀ *ᵥ (A⁻¹ *ᵥ (P₀ *ᵥ w)))
    have h4 := weighted_norm_nonneg w
    rcases h0.eq_or_lt with h5 | h5
    · rw [← h5]; exact h4
    · nlinarith
  -- (R2) `‖Π₀ G_* Q w‖ ≤ η^{-1/2} ‖w‖`
  have hR2 : ∀ w, slope_Norm (P₀ *ᵥ (A⁻¹ *ᵥ (Q *ᵥ w))) ≤ 1 / σ * slope_Norm w := by
    intro w
    have h := hkey (Q *ᵥ w)
    rw [weighted_star_herm hQh, ← weighted_norm_sq] at h
    have h2 := weighted_dot_le (star (Q *ᵥ (A⁻¹ *ᵥ (Q *ᵥ w)))) w
    rw [weighted_norm_star] at h2
    have h3 := hcomp w
    have h3' : slope_Norm ((planeProj fr * A⁻¹ * planeProj fr) *ᵥ w) =
        slope_Norm (Q *ᵥ (A⁻¹ *ᵥ (Q *ᵥ w))) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [h3'] at h3
    have h4 : slope_Norm (P₀ *ᵥ (A⁻¹ *ᵥ (Q *ᵥ w))) ^ 2 ≤ (1 / σ * slope_Norm w) ^ 2 := by
      have h5 := weighted_norm_nonneg w
      calc _ ≤ slope_Norm (Q *ᵥ (A⁻¹ *ᵥ (Q *ᵥ w))) * slope_Norm w := h.trans h2
        _ ≤ η⁻¹ * slope_Norm w * slope_Norm w := mul_le_mul_of_nonneg_right h3 h5
        _ = (1 / σ * slope_Norm w) ^ 2 := by
            rw [mul_pow, ← one_div, ← hss]
            ring
    exact (pow_le_pow_iff_left₀ (weighted_norm_nonneg _)
      (mul_nonneg (by positivity) (weighted_norm_nonneg _)) two_ne_zero).mp h4
  -- (R3) `‖Q G_* Π₀ w‖ ≤ η^{-1/2} ‖w‖`, by `G_*ᵀ = G_*`
  have hAt : Aᵀ = A := by
    have h := weighted_ham_transpose hT fr u 0
    rw [Complex.ofReal_zero, zero_smul, add_zero] at h
    rw [hA, Matrix.transpose_sub, h, Matrix.transpose_smul, weighted_single_transpose]
  have hGt : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAt]
  have hR3 : ∀ w, slope_Norm (Q *ᵥ (A⁻¹ *ᵥ (P₀ *ᵥ w))) ≤ 1 / σ * slope_Norm w := by
    intro w
    set p := Q *ᵥ (A⁻¹ *ᵥ (P₀ *ᵥ w)) with hp
    have hMt : (Q * A⁻¹ * P₀)ᵀ = P₀ * A⁻¹ * Q := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hGt, weighted_plane_transpose,
        weighted_single_transpose, Matrix.mul_assoc]
    have hpM : p = (Q * A⁻¹ * P₀) *ᵥ w := by
      rw [hp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have e1 : star p ⬝ᵥ p = ((P₀ * A⁻¹ * Q) *ᵥ star p) ⬝ᵥ w := by
      calc star p ⬝ᵥ p = star p ⬝ᵥ ((Q * A⁻¹ * P₀) *ᵥ w) := by rw [← hpM]
        _ = (star p ᵥ* (Q * A⁻¹ * P₀)) ⬝ᵥ w := Matrix.dotProduct_mulVec _ _ _
        _ = _ := by rw [← hMt, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    have e2 : (P₀ * A⁻¹ * Q) *ᵥ star p = P₀ *ᵥ (A⁻¹ *ᵥ (Q *ᵥ star p)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have h1 : slope_Norm p ^ 2 ≤ 1 / σ * slope_Norm p * slope_Norm w := by
      have e0 : vecSq p = ‖star p ⬝ᵥ p‖ := by
        rw [weighted_star_dot_self, Complex.norm_real,
          Real.norm_of_nonneg (weighted_vecSq_nonneg _)]
      rw [weighted_norm_sq, e0, e1, e2]
      refine (weighted_dot_le _ _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (weighted_norm_nonneg w)
      rw [← weighted_norm_star p]
      exact hR2 (star p)
    have h0 := weighted_norm_nonneg p
    rcases h0.eq_or_lt with h5 | h5
    · rw [← h5]
      exact mul_nonneg (by positivity) (weighted_norm_nonneg w)
    · nlinarith
  -- (R4) `‖Q G_* Q w‖ ≤ η⁻¹ ‖w‖`
  have hR4 : ∀ w, slope_Norm (Q *ᵥ (A⁻¹ *ᵥ (Q *ᵥ w))) ≤ 1 / η * slope_Norm w := by
    intro w
    have h3 := hcomp w
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h3
    rwa [one_div]
  have hsplit : ∀ v, layerProj fr *ᵥ v = P₀ *ᵥ v + Q *ᵥ v := weighted_proj_split fr
  have hP₀n : ∀ v, slope_Norm (P₀ *ᵥ v) ≤ slope_Norm v := weighted_proj_norm hP₀h hP₀i
  have hQn : ∀ v, slope_Norm (Q *ᵥ v) ≤ slope_Norm v := weighted_proj_norm hQh hQi
  -- the three blocks
  have hB1 : ∀ w, slope_Norm (P₀ *ᵥ (A⁻¹ *ᵥ (layerProj fr *ᵥ w))) ≤ 2 / σ * slope_Norm w := by
    intro w
    rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_add]
    refine (weighted_norm_add _ _).trans ?_
    have h1 := hR1 w
    have h2 := hR2 w
    have h0 := weighted_norm_nonneg w
    have h3 : slope_Norm w ≤ 1 / σ * slope_Norm w := le_mul_of_one_le_left h0 hs1
    have h4 : 2 / σ * slope_Norm w = 1 / σ * slope_Norm w + 1 / σ * slope_Norm w := by ring
    linarith
  have hB2 : ∀ w, slope_Norm (layerProj fr *ᵥ (A⁻¹ *ᵥ (P₀ *ᵥ w))) ≤ 2 / σ * slope_Norm w := by
    intro w
    rw [hsplit]
    refine (weighted_norm_add _ _).trans ?_
    have h1 := hR1 w
    have h2 := hR3 w
    have h0 := weighted_norm_nonneg w
    have h3 : slope_Norm w ≤ 1 / σ * slope_Norm w := le_mul_of_one_le_left h0 hs1
    have h4 : 2 / σ * slope_Norm w = 1 / σ * slope_Norm w + 1 / σ * slope_Norm w := by ring
    linarith
  refine ⟨hB1, hB2, fun w => ?_⟩
  rw [hsplit (A⁻¹ *ᵥ (layerProj fr *ᵥ w))]
  refine (weighted_norm_add _ _).trans ?_
  have h1 := hB1 w
  have h2 : slope_Norm (Q *ᵥ (A⁻¹ *ᵥ (layerProj fr *ᵥ w))) ≤
      1 / σ * slope_Norm w + 1 / η * slope_Norm w := by
    rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_add]
    exact (weighted_norm_add _ _).trans (add_le_add (hR3 w) (hR4 w))
  have h0 := weighted_norm_nonneg w
  have h3 : 2 / σ ≤ 2 / η := by
    rw [div_eq_mul_one_div 2 σ, div_eq_mul_one_div 2 η]
    linarith
  have h4 : 4 / η = 2 / η + 1 / η + 1 / η := by ring
  rw [h4]
  have h5 : 2 / σ * slope_Norm w ≤ 2 / η * slope_Norm w := mul_le_mul_of_nonneg_right h3 h0
  have h6 : 1 / σ * slope_Norm w ≤ 1 / η * slope_Norm w := mul_le_mul_of_nonneg_right hsη h0
  nlinarith

end Restore

section Restore2

variable {m : ℕ}

/-- The singles block of `H + x Π₀ - iαΠ₀` controls the failure of `‖Π₀ H_x⁻¹ Π₀‖ ≤ α⁻¹`:
if `H_x` is singular or that bound fails, then `Im Tr((H_x - iαΠ₀)⁻¹ Π₀) ≥ 1/(4α)`,
§38.1.4 [step:I4]. -/
private theorem weighted_fail_trace {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hP : IsPassive T)
    (fr : LayerFrame) (u : Fin 4 × Fin 3 → ℝ)
    (hcorner : IsUnit ((cornerHam T fr u).submatrix Sum.inr Sum.inr).det) {α : ℝ}
    (hα : 0 < α) (x : ℝ)
    (hfail : ¬ (IsUnit (cornerHam T fr u + (x : ℂ) • singleProj).det ∧
      resOpLe (singleProj * (cornerHam T fr u + (x : ℂ) • singleProj)⁻¹ * singleProj) α⁻¹)) :
    1 / (4 * α) ≤ (Matrix.trace ((cornerHam T fr u + (x : ℂ) • singleProj -
      (Complex.I * α) • singleProj)⁻¹ * singleProj)).im := by
  set Hx := cornerHam T fr u + (x : ℂ) • singleProj with hHx
  set P₀ : Matrix (LayerIdx m) (LayerIdx m) ℂ := singleProj with hP₀
  set B := Hx - (Complex.I * α) • P₀ with hB
  have hP₀h : P₀ᴴ = P₀ := weighted_single_herm
  have hP₀i : P₀ * P₀ = P₀ := weighted_single_idem
  have hPP : ∀ q, P₀ *ᵥ (P₀ *ᵥ q) = P₀ *ᵥ q := fun q => by rw [Matrix.mulVec_mulVec, hP₀i]
  have hcx : IsUnit (Hx.submatrix Sum.inr Sum.inr).det := by
    have e : Hx.submatrix Sum.inr Sum.inr = (cornerHam T fr u).submatrix Sum.inr Sum.inr := by
      ext a b
      simp [hHx, hP₀, singleProj, Matrix.diagonal_apply]
    rw [e]
    exact hcorner
  have hBabs : AbsorbsOn B P₀ α := by
    intro v
    rw [hB, weighted_im_sub hP₀h hP₀i, hHx, weighted_im_ham]
    linarith [hP v]
  have hBu : IsUnit B.det := by
    refine weighted_unit_of_absorbs hα hBabs fun v h0 hv => ?_
    refine weighted_corner Hx hcx v h0 ?_
    rw [hB, Matrix.sub_mulVec, Matrix.smul_mulVec, h0, smul_zero, sub_zero] at hv
    exact hv
  -- a vector `y` with `H_x y ∈ ran Π₀` and `‖H_x y‖ < α ‖Π₀ y‖`
  obtain ⟨y, hy0, hyα⟩ : ∃ y, P₀ *ᵥ (Hx *ᵥ y) = Hx *ᵥ y ∧
      slope_Norm (Hx *ᵥ y) < α * slope_Norm (P₀ *ᵥ y) := by
    by_cases hu : IsUnit Hx.det
    · have hr : ¬ resOpLe (P₀ * Hx⁻¹ * P₀) α⁻¹ := fun h => hfail ⟨hu, h⟩
      rw [weighted_resOpLe_iff (by positivity)] at hr
      push Not at hr
      obtain ⟨w, hw⟩ := hr
      have hinvR : ∀ q, Hx *ᵥ (Hx⁻¹ *ᵥ q) = q := fun q => by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Hx hu, Matrix.one_mulVec]
      have e : (P₀ * Hx⁻¹ * P₀) *ᵥ w = P₀ *ᵥ (Hx⁻¹ *ᵥ (P₀ *ᵥ w)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [e] at hw
      refine ⟨Hx⁻¹ *ᵥ (P₀ *ᵥ w), ?_, ?_⟩
      · rw [hinvR, hPP]
      · rw [hinvR]
        have h1 := weighted_proj_norm hP₀h hP₀i w
        have h2 : slope_Norm w < α * slope_Norm (P₀ *ᵥ (Hx⁻¹ *ᵥ (P₀ *ᵥ w))) := by
          have := mul_lt_mul_of_pos_left hw hα
          rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at this
        linarith
    · have h0 : Hx.det = 0 := by rwa [isUnit_iff_ne_zero, not_not] at hu
      obtain ⟨y, hy, hHy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      refine ⟨y, by rw [hHy, Matrix.mulVec_zero], ?_⟩
      rw [hHy]
      have hPy : P₀ *ᵥ y ≠ 0 := fun h => hy (weighted_corner Hx hcx y h hHy)
      have hpos : 0 < slope_Norm (P₀ *ᵥ y) := by
        rcases (weighted_norm_nonneg (P₀ *ᵥ y)).eq_or_lt with h | h
        · exfalso
          apply hPy
          apply weighted_vecSq_eq_zero
          rw [← weighted_norm_sq, ← h]
          norm_num
        · exact h
      have : slope_Norm (0 : LayerIdx m → ℂ) = 0 := by
        unfold slope_Norm
        simp
      rw [this]
      positivity
  set p := B *ᵥ y with hp
  have hBp : B⁻¹ *ᵥ p = y := by
    rw [hp, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hBu, Matrix.one_mulVec]
  have hpe : p = Hx *ᵥ y - (Complex.I * α) • (P₀ *ᵥ y) := by
    rw [hp, hB, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hPp : P₀ *ᵥ p = p := by
    rw [hpe, Matrix.mulVec_sub, Matrix.mulVec_smul, hy0, hPP]
  have hpn : slope_Norm p < 2 * α * slope_Norm (P₀ *ᵥ y) := by
    rw [hpe]
    refine (weighted_norm_sub _ _).trans_lt ?_
    rw [weighted_norm_smul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hα.le, one_mul]
    linarith
  have hy0' : 0 < slope_Norm (P₀ *ᵥ y) := by
    have := weighted_norm_nonneg (Hx *ᵥ y)
    by_contra hc
    push Not at hc
    nlinarith
  -- the singles as a finset
  set S : Finset (LayerIdx m) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ with hS
  have hpS : ∀ k ∉ S, p k = 0 := by
    intro k hk
    rcases k with i | c
    · exact absurd (Finset.mem_map_of_mem _ (Finset.mem_univ i)) hk
    · rw [← hPp, hP₀, weighted_single_apply_inr]
  have hcs := weighted_cs (P₀ * B⁻¹) S p hpS
  rw [← Matrix.mulVec_mulVec, hBp] at hcs
  have hdiag : ∀ k, α * vecSq ((P₀ * B⁻¹) *ᵥ Pi.single k 1) ≤ (B⁻¹ k k).im := by
    intro k
    rw [← Matrix.mulVec_mulVec]
    exact weighted_im_diag hBu hBabs k
  have htr : (Matrix.trace (B⁻¹ * P₀)).im = ∑ k ∈ S, (B⁻¹ k k).im := by
    rw [hP₀, weighted_single_eq, weighted_trace_diag, hS, Finset.sum_map,
      Fintype.sum_sum_type]
    simp
  rw [htr]
  have hsum : α * ∑ k ∈ S, vecSq ((P₀ * B⁻¹) *ᵥ Pi.single k 1) ≤ ∑ k ∈ S, (B⁻¹ k k).im := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hdiag k
  set Sg := ∑ k ∈ S, vecSq ((P₀ * B⁻¹) *ᵥ Pi.single k 1) with hSg
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun _ _ => weighted_vecSq_nonneg _
  -- `‖Π₀ y‖² ≤ ‖p‖² Sg < 4α² ‖Π₀ y‖² Sg`
  have h1 : vecSq (P₀ *ᵥ y) ≤ vecSq p * Sg := hcs
  have h2 : vecSq p ≤ 4 * α ^ 2 * vecSq (P₀ *ᵥ y) := by
    rw [← weighted_norm_sq, ← weighted_norm_sq]
    have := weighted_norm_nonneg p
    nlinarith
  have h3 : vecSq (P₀ *ᵥ y) ≤ 4 * α ^ 2 * vecSq (P₀ *ᵥ y) * Sg :=
    h1.trans (mul_le_mul_of_nonneg_right h2 hSg0)
  have h4 : 0 < vecSq (P₀ *ᵥ y) := by
    rw [← weighted_norm_sq]
    positivity
  have h5 : 1 ≤ 4 * α ^ 2 * Sg := by
    by_contra hc
    push Not at hc
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- §38.1.4 with (38.15): on `𝒢`, at least half of the common shifts
`x ∈ [-h, h]` give `‖Π H_x⁻¹ Π‖ ≤ C (1 + m)/(η h)`. -/
theorem restore_shift :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (fr : LayerFrame) (h η : ℝ), 0 < h → h ≤ 1 → 0 < η → η ≤ 1 →
      ∀ T : Matrix (LayerIdx m) (LayerIdx m) ℂ, Tᵀ = T → IsPassive T →
      ∀ u : Fin 4 × Fin 3 → ℝ, TestsPass T fr u η →
        IsUnit (cornerHam T fr u - Complex.I • singleProj -
          (Complex.I * η) • planeProj fr).det →
        IsUnit (cornerHam T fr u - Complex.I • singleProj).det →
        IsUnit ((cornerHam T fr u).submatrix Sum.inr Sum.inr).det →
        ENNReal.ofReal h ≤ volume {x ∈ Set.Icc (-h) h |
          IsUnit (cornerHam T fr u + (x : ℂ) • singleProj).det ∧
          resOpLe (layerProj fr * (cornerHam T fr u + (x : ℂ) • singleProj)⁻¹ * layerProj fr)
            (C * (1 + m) / (η * h))} := by
  refine ⟨600, by norm_num, ?_⟩
  intro m fr h η hh hh1 hη hη1 T hT hP u hpass hG hG' hcorner
  set H := cornerHam T fr u with hH
  set P₀ : Matrix (LayerIdx m) (LayerIdx m) ℂ := singleProj with hP₀
  set α := h / (8 * Real.pi * (1 + m)) with hα
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hα0 : 0 < α := by positivity
  have hαinv : α⁻¹ = 8 * Real.pi * (1 + m) / h := by rw [hα, inv_div]
  obtain ⟨hB1, hB2, hB3⟩ := weighted_blocks hT hP fr u hη hη1 hpass hG hG'
  set S := {x : ℝ | IsUnit (H + (x : ℂ) • P₀).det ∧
    resOpLe (P₀ * (H + (x : ℂ) • P₀)⁻¹ * P₀) α⁻¹} with hS
  -- on `S ∩ [-h, h]` the bound holds
  have hgood : Set.Icc (-h) h ∩ S ⊆ {x ∈ Set.Icc (-h) h |
      IsUnit (H + (x : ℂ) • P₀).det ∧
      resOpLe (layerProj fr * (H + (x : ℂ) • P₀)⁻¹ * layerProj fr)
        (600 * (1 + m) / (η * h))} := by
    rintro x ⟨hx, hxu, hxr⟩
    refine ⟨hx, hxu, ?_⟩
    have ht : 0 ≤ 600 * (1 + (m : ℝ)) / (η * h) := by positivity
    rw [weighted_resOpLe_iff ht]
    rw [weighted_resOpLe_iff (by positivity)] at hxr
    intro v
    set Hx := H + (x : ℂ) • P₀ with hHx
    set A := H - Complex.I • P₀ with hA
    set w := layerProj fr *ᵥ v with hw
    set y := Hx⁻¹ *ᵥ w with hy
    set z := A⁻¹ *ᵥ w with hz
    have hHxA : Hx = A + ((x : ℂ) + Complex.I) • P₀ := by
      rw [hHx, hA, add_smul]
      abel
    have hHy : Hx *ᵥ y = w := by
      rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Hx hxu, Matrix.one_mulVec]
    have hAz : A *ᵥ z = w := by
      rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hG', Matrix.one_mulVec]
    have hAL : ∀ q, A⁻¹ *ᵥ (A *ᵥ q) = q := fun q => by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hG', Matrix.one_mulVec]
    have hHL : ∀ q, Hx⁻¹ *ᵥ (Hx *ᵥ q) = q := fun q => by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Hx hxu, Matrix.one_mulVec]
    have hPP : ∀ q, P₀ *ᵥ (P₀ *ᵥ q) = P₀ *ᵥ q := fun q => by
      rw [Matrix.mulVec_mulVec, weighted_single_idem]
    -- `y = z - (x + i) G_* Π₀ y`
    have e1 : y = z - ((x : ℂ) + Complex.I) • (A⁻¹ *ᵥ (P₀ *ᵥ y)) := by
      have h1 : A *ᵥ y = w - ((x : ℂ) + Complex.I) • (P₀ *ᵥ y) := by
        rw [← hHy, hHxA, Matrix.add_mulVec, Matrix.smul_mulVec]
        abel
      calc y = A⁻¹ *ᵥ (A *ᵥ y) := (hAL y).symm
        _ = A⁻¹ *ᵥ (w - ((x : ℂ) + Complex.I) • (P₀ *ᵥ y)) := by rw [h1]
        _ = _ := by rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    -- `Π₀ y = Π₀ z - (x + i) Π₀ H_x⁻¹ Π₀ (Π₀ z)`
    have e2 : P₀ *ᵥ y = P₀ *ᵥ z - ((x : ℂ) + Complex.I) •
        ((P₀ * Hx⁻¹ * P₀) *ᵥ (P₀ *ᵥ z)) := by
      have h1 : Hx *ᵥ z = w + ((x : ℂ) + Complex.I) • (P₀ *ᵥ z) := by
        rw [hHxA, Matrix.add_mulVec, Matrix.smul_mulVec, hAz]
      have h2 : z = y + ((x : ℂ) + Complex.I) • (Hx⁻¹ *ᵥ (P₀ *ᵥ z)) := by
        calc z = Hx⁻¹ *ᵥ (Hx *ᵥ z) := (hHL z).symm
          _ = Hx⁻¹ *ᵥ (w + ((x : ℂ) + Complex.I) • (P₀ *ᵥ z)) := by rw [h1]
          _ = _ := by rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      have h4 : (P₀ * Hx⁻¹ * P₀) *ᵥ (P₀ *ᵥ z) = P₀ *ᵥ (Hx⁻¹ *ᵥ (P₀ *ᵥ z)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPP]
      rw [h4]
      have h5 : P₀ *ᵥ z = P₀ *ᵥ y + ((x : ℂ) + Complex.I) • (P₀ *ᵥ (Hx⁻¹ *ᵥ (P₀ *ᵥ z))) := by
        conv_lhs => rw [h2]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [eq_sub_iff_add_eq]
      exact h5.symm
    -- `Π y = Π z - (x + i) Π G_* Π₀ (Π₀ y)`
    have e3 : layerProj fr *ᵥ y = layerProj fr *ᵥ z - ((x : ℂ) + Complex.I) •
        (layerProj fr *ᵥ (A⁻¹ *ᵥ (P₀ *ᵥ (P₀ *ᵥ y)))) := by
      conv_lhs => rw [e1]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hPP]
    -- the norms
    set N := slope_Norm v with hN
    have hN0 : 0 ≤ N := weighted_norm_nonneg v
    set σ := Real.sqrt η with hσ
    have hσ0 : 0 < σ := Real.sqrt_pos.mpr hη
    have hσ2 : σ ^ 2 = η := Real.sq_sqrt hη.le
    have hκ : ‖(x : ℂ) + Complex.I‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]
      have : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      linarith
    set κ := ‖(x : ℂ) + Complex.I‖ with hκdef
    have hκ0 : 0 ≤ κ := norm_nonneg _
    have hz1 : slope_Norm (P₀ *ᵥ z) ≤ 2 / σ * N := hB1 v
    have hz2 : slope_Norm (layerProj fr *ᵥ z) ≤ 4 / η * N := hB3 v
    have hy1 : slope_Norm (P₀ *ᵥ y) ≤ (1 + κ * α⁻¹) * (2 / σ * N) := by
      rw [e2]
      refine (weighted_norm_sub _ _).trans ?_
      rw [weighted_norm_smul]
      have h1 := hxr (P₀ *ᵥ z)
      have h2 : κ * slope_Norm ((P₀ * Hx⁻¹ * P₀) *ᵥ (P₀ *ᵥ z)) ≤
          κ * (α⁻¹ * slope_Norm (P₀ *ᵥ z)) := mul_le_mul_of_nonneg_left h1 hκ0
      have h3 : 0 ≤ slope_Norm (P₀ *ᵥ z) := weighted_norm_nonneg _
      have h4 : 0 ≤ 1 + κ * α⁻¹ := by positivity
      nlinarith
    have hy2 : slope_Norm (layerProj fr *ᵥ y) ≤
        4 / η * N + κ * (2 / σ * slope_Norm (P₀ *ᵥ y)) := by
      rw [e3]
      refine (weighted_norm_sub _ _).trans (add_le_add hz2 ?_)
      rw [weighted_norm_smul]
      exact mul_le_mul_of_nonneg_left (hB2 (P₀ *ᵥ y)) hκ0
    have hss : 2 / σ * (2 / σ) = 4 / η := by rw [← hσ2]; field_simp; ring
    have hfin : slope_Norm (layerProj fr *ᵥ y) ≤ (12 + 16 * α⁻¹) / η * N := by
      have h1 : κ * (2 / σ * slope_Norm (P₀ *ᵥ y)) ≤
          2 * (2 / σ * ((1 + 2 * α⁻¹) * (2 / σ * N))) := by
        have hs0 : 0 ≤ 2 / σ := by positivity
        have h2 : slope_Norm (P₀ *ᵥ y) ≤ (1 + 2 * α⁻¹) * (2 / σ * N) := by
          refine hy1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          have : κ * α⁻¹ ≤ 2 * α⁻¹ := mul_le_mul_of_nonneg_right hκ (by positivity)
          linarith
        have h3 : 0 ≤ 2 / σ * slope_Norm (P₀ *ᵥ y) :=
          mul_nonneg hs0 (weighted_norm_nonneg _)
        calc κ * (2 / σ * slope_Norm (P₀ *ᵥ y)) ≤ 2 * (2 / σ * slope_Norm (P₀ *ᵥ y)) :=
              mul_le_mul_of_nonneg_right hκ h3
          _ ≤ _ := by gcongr
      have h4 : 2 * (2 / σ * ((1 + 2 * α⁻¹) * (2 / σ * N))) =
          (8 + 16 * α⁻¹) / η * N := by
        rw [show 2 * (2 / σ * ((1 + 2 * α⁻¹) * (2 / σ * N))) =
          2 * (1 + 2 * α⁻¹) * N * (2 / σ * (2 / σ)) by ring, hss]
        ring
      have h5 : (12 + 16 * α⁻¹) / η * N = 4 / η * N + (8 + 16 * α⁻¹) / η * N := by ring
      linarith
    have hconst : (12 + 16 * α⁻¹) / η ≤ 600 * (1 + m) / (η * h) := by
      rw [hαinv, div_le_div_iff₀ hη (by positivity)]
      have hpi : Real.pi ≤ 4 := Real.pi_le_four
      have hh' : h * h ≤ h := by nlinarith
      field_simp
      nlinarith [Real.pi_pos]
    calc slope_Norm ((layerProj fr * Hx⁻¹ * layerProj fr) *ᵥ v)
        = slope_Norm (layerProj fr *ᵥ y) := by
          rw [hy, hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ ≤ (12 + 16 * α⁻¹) / η * N := hfin
      _ ≤ 600 * (1 + m) / (η * h) * N := mul_le_mul_of_nonneg_right hconst hN0
  -- the failing shifts have length at most `h/2`
  have hbad : volume Sᶜ ≤ ENNReal.ofReal (h / 2) := by
    set e : LayerIdx m → ℝ := fun p => Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) p with he
    set E := Matrix.diagonal fun p => ((e p : ℝ) : ℂ) with hE
    have hEP : E = P₀ := weighted_single_eq.symm
    set A := H - (Complex.I * α) • P₀ with hA
    have hA0 : IsPassive A := by
      intro v
      have h := weighted_im_sub weighted_single_herm weighted_single_idem H α v
      have h2 := weighted_im_ham T fr u 0 v
      rw [Complex.ofReal_zero, zero_smul, add_zero] at h2
      rw [hA, h, h2]
      have := weighted_vecSq_nonneg (P₀ *ᵥ v)
      nlinarith [hP v]
    have he0 : ∀ p, 0 ≤ e p := by
      intro p
      rcases p with i | c <;> simp [he]
    obtain ⟨g, hgm, hfg, hgi⟩ := weighted_block_trace hA0 he0
      (fun s => (Matrix.trace ((A + (s : ℂ) • E)⁻¹ * E)).im) (fun s _ => le_rfl)
      (fun s hs => by
        rw [Matrix.nonsing_inv_apply_not_isUnit _ hs]
        simp)
    have hcard : (∑ p, if e p = 0 then (0 : ℝ) else 1) = m := by
      simp [he, Fintype.sum_sum_type]
    rw [hcard] at hgi
    have hsub : Sᶜ ⊆ {x | ENNReal.ofReal (1 / (4 * α)) ≤ g x} := by
      intro x hx
      have hx' : ¬ (IsUnit (H + (x : ℂ) • P₀).det ∧
          resOpLe (P₀ * (H + (x : ℂ) • P₀)⁻¹ * P₀) α⁻¹) := hx
      have h1 := weighted_fail_trace hP fr u hcorner hα0 x hx'
      have h2 : A + (x : ℂ) • E = H + (x : ℂ) • P₀ - (Complex.I * α) • P₀ := by
        rw [hA, hEP]
        abel
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hfg x)
      rw [h2, hEP]
      exact h1
    have hε : ENNReal.ofReal (1 / (4 * α)) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    calc volume Sᶜ ≤ volume {x | ENNReal.ofReal (1 / (4 * α)) ≤ g x} := measure_mono hsub
      _ ≤ (∫⁻ x, g x) / ENNReal.ofReal (1 / (4 * α)) :=
          meas_ge_le_lintegral_div hgm.aemeasurable hε ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.pi * m) / ENNReal.ofReal (1 / (4 * α)) := by gcongr
      _ = ENNReal.ofReal (4 * α * Real.pi * m) := by
          rw [← ENNReal.ofReal_div_of_pos (by positivity)]
          congr 1
          field_simp
      _ ≤ ENNReal.ofReal (h / 2) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hα]
          have hpi := Real.pi_pos
          rw [show 4 * (h / (8 * Real.pi * (1 + m))) * Real.pi * m = h / 2 * (m / (1 + m)) by
            field_simp; ring]
          have : (m : ℝ) / (1 + m) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
          nlinarith
  -- the good shifts in `[-h, h]` have length at least `h`
  have hIcc : ENNReal.ofReal (2 * h) ≤ volume (Set.Icc (-h) h ∩ S) + ENNReal.ofReal (h / 2) := by
    calc ENNReal.ofReal (2 * h) = volume (Set.Icc (-h) h) := by
          rw [Real.volume_Icc]
          congr 1
          ring
      _ ≤ volume ((Set.Icc (-h) h ∩ S) ∪ Sᶜ) := by
          refine measure_mono fun x hx => ?_
          by_cases hxS : x ∈ S
          · exact Or.inl ⟨hx, hxS⟩
          · exact Or.inr hxS
      _ ≤ volume (Set.Icc (-h) h ∩ S) + volume Sᶜ := measure_union_le _ _
      _ ≤ _ := by gcongr
  have hge : ENNReal.ofReal h ≤ volume (Set.Icc (-h) h ∩ S) := by
    have h1 : ENNReal.ofReal (2 * h) - ENNReal.ofReal (h / 2) ≤ volume (Set.Icc (-h) h ∩ S) :=
      tsub_le_iff_right.mpr hIcc
    rw [← ENNReal.ofReal_sub _ (by positivity)] at h1
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
    linarith
  exact hge.trans (measure_mono hgood)

end Restore2

/-! ### The weighted estimate (38.1) [eq:I1] -/

section Estimate

variable {m : ℕ}

/-- The variables `ω` of the layer as the twelve corner uniforms and the common shift. -/
private theorem weighted_map :
    (volume : Measure ((Fin 4 × Fin 3 → ℝ) × ℝ)).map
      (MeasurableEquiv.piOptionEquivProd fun _ : LayerVar => ℝ).symm =
      (volume : Measure (LayerVar → ℝ)) := by
  rw [Measure.volume_eq_prod, volume_pi, volume_pi]
  exact Measure.pi_map_piOptionEquivProd fun _ => volume

/-- (38.2) [eq:I2]: `ρ_x` and `ρ₀` agree within the factor `4` for `|x| ≤ 1`. -/
private theorem weighted_compare_pt {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hP : IsPassive T)
    (fr : LayerFrame) (k : LayerIdx m → ℂ) (ω : LayerVar → ℝ) (hx : |ω none| ≤ 1)
    (hU : IsUnit (layerAdapted T fr ω).toBlocks₂₂.det) :
    layerWeight T fr k ω ≤ 4 * cornerWeight T fr k (fun c => ω (some c)) ∧
      cornerWeight T fr k (fun c => ω (some c)) ≤ 4 * layerWeight T fr k ω := by
  set u : Fin 4 × Fin 3 → ℝ := fun c => ω (some c) with hu
  set x := ω none with hxdef
  set A₁ := cornerHam T fr u - Complex.I • layerProj fr with hA₁
  set A₂ := layerHam T fr ω - Complex.I • layerProj fr with hA₂
  have hL : layerHam T fr ω = cornerHam T fr u + (x : ℂ) • singleProj := rfl
  have hsing : ∀ v : LayerIdx m → ℂ, layerProj fr *ᵥ v = 0 → singleProj *ᵥ v = 0 := by
    intro v h0
    rw [← weighted_single_proj fr, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have habs₁ : AbsorbsOn A₁ (layerProj fr) 1 := weighted_absorb_corner hP fr u
  have habs₂ : AbsorbsOn A₂ (layerProj fr) 1 := by
    rw [hA₂, hL]
    exact weighted_absorb_proj hP fr u x
  have h₂ : IsUnit A₂.det := by
    refine weighted_unit_of_absorbs one_pos habs₂ fun v h0 hv => ?_
    refine weighted_miss T fr ω hU v h0 ?_
    rwa [hA₂, Matrix.sub_mulVec, Matrix.smul_mulVec, h0, smul_zero, sub_zero] at hv
  have h₁ : IsUnit A₁.det := by
    refine weighted_unit_of_absorbs one_pos habs₁ fun v h0 hv => ?_
    refine weighted_miss T fr ω hU v h0 ?_
    rw [hA₁, Matrix.sub_mulVec, Matrix.smul_mulVec, h0, smul_zero, sub_zero] at hv
    rw [hL, Matrix.add_mulVec, hv, Matrix.smul_mulVec, hsing v h0, smul_zero, add_zero]
  have hdiff : A₂ - A₁ = layerProj fr * ((x : ℂ) • singleProj) * layerProj fr := by
    rw [Matrix.mul_smul, Matrix.smul_mul, weighted_proj_single, weighted_single_proj, hA₂, hA₁,
      hL]
    abel
  have hΔ : resOpLe ((x : ℂ) • (singleProj : Matrix (LayerIdx m) (LayerIdx m) ℂ)) |x| := by
    rw [weighted_resOpLe_iff (abs_nonneg x)]
    intro v
    rw [Matrix.smul_mulVec, weighted_norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (weighted_proj_norm weighted_single_herm weighted_single_idem v) (abs_nonneg x)
  obtain ⟨c1, c2⟩ := weight_compare (abs_nonneg x) (weighted_proj_idem fr) (weighted_proj_herm fr)
    h₁ h₂ habs₁ habs₂ hdiff hΔ k
  have h4 : (1 + |x|) ^ 2 ≤ 4 := by nlinarith [abs_nonneg x]
  have n1 := weighted_vecSq_nonneg (layerProj fr *ᵥ (A₁⁻¹ *ᵥ k))
  have n2 := weighted_vecSq_nonneg (layerProj fr *ᵥ (A₂⁻¹ *ᵥ k))
  constructor
  · change vecSq (layerProj fr *ᵥ (A₂⁻¹ *ᵥ k)) ≤ 4 * vecSq (layerProj fr *ᵥ (A₁⁻¹ *ᵥ k))
    nlinarith
  · change vecSq (layerProj fr *ᵥ (A₁⁻¹ *ᵥ k)) ≤ 4 * vecSq (layerProj fr *ᵥ (A₂⁻¹ *ᵥ k))
    nlinarith

/-- `vecSq (v + w) ≤ 2 vecSq v + 2 vecSq w`. -/
private theorem weighted_vecSq_add {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    vecSq (v + w) ≤ 2 * vecSq v + 2 * vecSq w := by
  rw [← weighted_norm_sq, ← weighted_norm_sq, ← weighted_norm_sq]
  have h := weighted_norm_add v w
  have h0 := weighted_norm_nonneg (v + w)
  nlinarith [sq_nonneg (slope_Norm v - slope_Norm w)]

/-- The corner block of `H_x` does not depend on the common shift `x`. -/
private theorem weighted_corner_block (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame)
    (u : Fin 4 × Fin 3 → ℝ) (x : ℝ) :
    (cornerHam T fr u + (x : ℂ) • singleProj).submatrix Sum.inr Sum.inr =
      (cornerHam T fr u).submatrix Sum.inr Sum.inr := by
  ext a b
  simp [singleProj, Matrix.diagonal_apply]

/-- The two invertibility conditions of `restore_shift` on `G_η` and `G_*` hold where the
corner block of `H` is invertible, §38.1.4 [step:I4]. -/
private theorem weighted_units {T : Matrix (LayerIdx m) (LayerIdx m) ℂ} (hP : IsPassive T)
    (fr : LayerFrame) (u : Fin 4 × Fin 3 → ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : IsUnit ((cornerHam T fr u).submatrix Sum.inr Sum.inr).det) :
    IsUnit (cornerHam T fr u - Complex.I • singleProj -
        (Complex.I * η) • planeProj fr).det ∧
      IsUnit (cornerHam T fr u - Complex.I • singleProj).det := by
  set H := cornerHam T fr u with hH
  have hsing : ∀ v : LayerIdx m → ℂ, layerProj fr *ᵥ v = 0 → singleProj *ᵥ v = 0 := by
    intro v h0
    rw [← weighted_single_proj fr, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have hplane : ∀ v : LayerIdx m → ℂ, layerProj fr *ᵥ v = 0 → planeProj fr *ᵥ v = 0 := by
    intro v h0
    rw [planeProj, Matrix.sub_mulVec, h0, hsing v h0, sub_zero]
  have hImH : ∀ v : LayerIdx m → ℂ, (star v ⬝ᵥ (H *ᵥ v)).im = (star v ⬝ᵥ (T *ᵥ v)).im := by
    intro v
    have h2 := weighted_im_ham T fr u 0 v
    rwa [Complex.ofReal_zero, zero_smul, add_zero] at h2
  refine ⟨?_, ?_⟩
  · have habs : AbsorbsOn (H - Complex.I • singleProj - (Complex.I * η) • planeProj fr)
        (layerProj fr) (η / 2) := by
      intro v
      have h1 := weighted_im_sub (weighted_plane_herm fr) (weighted_plane_idem fr)
        (H - Complex.I • singleProj) η v
      have h2 := weighted_im_sub weighted_single_herm weighted_single_idem H 1 v
      rw [Complex.ofReal_one, mul_one] at h2
      rw [h1, h2, hImH]
      have h3 := weighted_vecSq_add (singleProj *ᵥ v) (planeProj fr *ᵥ v)
      rw [← weighted_proj_split] at h3
      have h4 := weighted_vecSq_nonneg (singleProj *ᵥ v)
      have h5 := weighted_vecSq_nonneg (planeProj fr *ᵥ v)
      have h6 := hP v
      nlinarith
    refine weighted_unit_of_absorbs (by positivity) habs fun v h0 hv => ?_
    refine weighted_corner H hc v (hsing v h0) ?_
    rwa [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      hsing v h0, hplane v h0, smul_zero, smul_zero, sub_zero, sub_zero] at hv
  · have habs : AbsorbsOn (H - Complex.I • singleProj) singleProj 1 := by
      intro v
      have h2 := weighted_im_sub weighted_single_herm weighted_single_idem H 1 v
      rw [Complex.ofReal_one, mul_one] at h2
      rw [h2, hImH]
      linarith [hP v]
    refine weighted_unit_of_absorbs one_pos habs fun v h0 hv => ?_
    refine weighted_corner H hc v h0 ?_
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, h0, smul_zero, sub_zero] at hv

end Estimate

/-- (38.1), the weighted estimate, for every number of singles, every exterior,
every source and every choice of plane bases. -/
theorem weighted_estimate :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (m : ℕ) (fr : LayerFrame) (h : ℝ), 0 < h → h ≤ 1 →
      ∀ T : Matrix (LayerIdx m) (LayerIdx m) ℂ, Tᵀ = T → IsPassive T →
      ∀ k : LayerIdx m → ℂ,
        ENNReal.ofReal c * ∫⁻ ω in layerBox h, ENNReal.ofReal (layerWeight T fr k ω) ≤
          ∫⁻ ω in layerBox h ∩ {ω | ProjInvLe T fr ω (C * (1 + m) / h ^ 5)},
            ENNReal.ofReal (layerWeight T fr k ω) := by
  obtain ⟨c₁, hc₁, hc₁1, Htw⟩ := weighted_tests
  obtain ⟨Cr, hCr, Hrs⟩ := restore_shift
  refine ⟨Cr / c₁, 1 / 64, by positivity, by norm_num, ?_⟩
  intro m fr h hh hh1 T hT hP k
  have hη : 0 < c₁ * h ^ 4 := by positivity
  have hη1 : c₁ * h ^ 4 ≤ 1 := by
    have : h ^ 4 ≤ 1 := pow_le_one₀ hh.le hh1
    calc c₁ * h ^ 4 ≤ 1 * 1 := mul_le_mul hc₁1 this (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hthr : Cr / c₁ * (1 + (m : ℝ)) / h ^ 5 = Cr * (1 + m) / (c₁ * h ^ 4 * h) := by
    field_simp
  rw [hthr]
  set η := c₁ * h ^ 4 with hηdef
  set Φ := (MeasurableEquiv.piOptionEquivProd fun _ : LayerVar => ℝ).symm with hΦ
  set ρ : (LayerVar → ℝ) → ℝ≥0∞ := fun ω => ENNReal.ofReal (layerWeight T fr k ω) with hρ
  set ρ₀ : (Fin 4 × Fin 3 → ℝ) → ℝ≥0∞ := fun u => ENNReal.ofReal (cornerWeight T fr k u)
    with hρ₀
  have hρm : Measurable ρ := ENNReal.measurable_ofReal.comp (weighted_layerWeight_meas T fr k)
  have hρ₀m : Measurable ρ₀ :=
    ENNReal.measurable_ofReal.comp (weighted_cornerWeight_meas T fr k)
  set I := ∫⁻ u in cornerBox h, ρ₀ u with hI
  set E := {ω | ProjInvLe T fr ω (Cr * (1 + m) / (η * h))} with hE
  have hEm : MeasurableSet E := weighted_projInvLe_meas T fr _
  have hLm : MeasurableSet (layerBox h) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hBm := weighted_box_meas h
  have hmem : ∀ u x, Φ (u, x) ∈ layerBox h ↔ u ∈ cornerBox h ∧ x ∈ Set.Icc (-h) h := by
    intro u x
    constructor
    · intro H
      exact ⟨fun c _ => H (some c) (Set.mem_univ _), H none (Set.mem_univ _)⟩
    · rintro ⟨H1, H2⟩ i -
      rcases i with _ | c
      · exact H2
      · exact H1 c (Set.mem_univ _)
  have htrans : ∀ f : (LayerVar → ℝ) → ℝ≥0∞,
      ∫⁻ ω, f ω = ∫⁻ p, f (Φ p) ∂(volume.prod volume) := by
    intro f
    rw [← weighted_map, lintegral_map_equiv]
    rfl
  have hae : ∀ᵐ p ∂((volume : Measure (Fin 4 × Fin 3 → ℝ)).prod (volume : Measure ℝ)),
      IsUnit (layerHam T fr (Φ p)).det ∧
        IsUnit ((layerHam T fr (Φ p)).submatrix Sum.inr Sum.inr).det ∧
        IsUnit (layerAdapted T fr (Φ p)).toBlocks₂₂.det := by
    rw [← Measure.volume_eq_prod]
    exact ae_of_ae_map Φ.measurable.aemeasurable (by rw [weighted_map]; exact ae_layer_unit fr T)
  have hae2 := Measure.ae_ae_of_ae_prod hae
  -- the upper bound `∫ ρ ≤ 4 (2h) ∫ ρ₀`
  have hup : ∫⁻ ω in layerBox h, ρ ω ≤ ENNReal.ofReal 4 * I * ENNReal.ofReal (2 * h) := by
    rw [← lintegral_indicator hLm, htrans]
    calc ∫⁻ p, (layerBox h).indicator ρ (Φ p) ∂(volume.prod volume)
        ≤ ∫⁻ p, (fun u => ENNReal.ofReal 4 * (cornerBox h).indicator ρ₀ u) p.1 *
            (Set.Icc (-h) h).indicator 1 p.2 ∂(volume.prod volume) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with p hp
          obtain ⟨u, x⟩ := p
          by_cases hb : Φ (u, x) ∈ layerBox h
          · obtain ⟨hu, hx⟩ := (hmem u x).mp hb
            rw [Set.indicator_of_mem hb, Set.indicator_of_mem hu, Set.indicator_of_mem hx,
              Pi.one_apply, mul_one, ← ENNReal.ofReal_mul (by norm_num)]
            have hx1 : |Φ (u, x) none| ≤ 1 := by
              change |x| ≤ 1
              exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
            exact ENNReal.ofReal_le_ofReal (weighted_compare_pt hP fr k (Φ (u, x)) hx1 hp.2.2).1
          · rw [Set.indicator_of_notMem hb]
            exact bot_le
      _ = (∫⁻ u, ENNReal.ofReal 4 * (cornerBox h).indicator ρ₀ u) *
            ∫⁻ x, (Set.Icc (-h) h).indicator 1 x :=
          lintegral_prod_mul (measurable_const.mul (hρ₀m.indicator hBm)).aemeasurable
            (measurable_const.indicator measurableSet_Icc).aemeasurable
      _ = ENNReal.ofReal 4 * I * ENNReal.ofReal (2 * h) := by
          rw [lintegral_const_mul _ (hρ₀m.indicator hBm), lintegral_indicator hBm,
            lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
          congr 2
          ring
  -- the lower bound `∫_{E} ρ ≥ (1/4) h (3/4) ∫ ρ₀`
  have hG : MeasurableSet (cornerBox h ∩ {u | TestsPass T fr u η}) :=
    hBm.inter (weighted_pass_meas T fr η)
  have hlow : ENNReal.ofReal (1 / 4) * ENNReal.ofReal h * (ENNReal.ofReal (3 / 4) * I) ≤
      ∫⁻ ω in layerBox h ∩ E, ρ ω := by
    rw [← lintegral_indicator (hLm.inter hEm), htrans,
      lintegral_prod (fun p => (layerBox h ∩ E).indicator ρ (Φ p))
        ((hρm.indicator (hLm.inter hEm)).comp Φ.measurable).aemeasurable]
    calc ENNReal.ofReal (1 / 4) * ENNReal.ofReal h * (ENNReal.ofReal (3 / 4) * I)
        ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal h *
            ∫⁻ u in cornerBox h ∩ {u | TestsPass T fr u η}, ρ₀ u := by
          gcongr
          exact Htw m fr h hh hh1 T hT hP k
      _ = ∫⁻ u, (cornerBox h ∩ {u | TestsPass T fr u η}).indicator
            (fun u => ENNReal.ofReal (1 / 4) * ENNReal.ofReal h * ρ₀ u) u := by
          rw [lintegral_indicator hG, lintegral_const_mul _ hρ₀m]
      _ ≤ ∫⁻ u, ∫⁻ x, (layerBox h ∩ E).indicator ρ (Φ (u, x)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae2] with u hu
          by_cases hug : u ∈ cornerBox h ∩ {u | TestsPass T fr u η}
          · rw [Set.indicator_of_mem hug]
            obtain ⟨x0, hx0⟩ := hu.exists
            have g3 : IsUnit ((cornerHam T fr u).submatrix Sum.inr Sum.inr).det := by
              have h := hx0.2.1
              rwa [weighted_layerHam, weighted_corner_block] at h
            obtain ⟨g1, g2⟩ := weighted_units hP fr u hη hη1 g3
            have hres := Hrs m fr h η hh hh1 hη hη1 T hT hP u hug.2 g1 g2 g3
            set Su := {x ∈ Set.Icc (-h) h |
              IsUnit (cornerHam T fr u + (x : ℂ) • singleProj).det ∧
              resOpLe (layerProj fr * (cornerHam T fr u + (x : ℂ) • singleProj)⁻¹ *
                layerProj fr) (Cr * (1 + m) / (η * h))} with hSu
            have hSm : MeasurableSet Su :=
              measurableSet_Icc.inter (hEm.preimage (Φ.measurable.comp measurable_prodMk_left))
            calc ENNReal.ofReal (1 / 4) * ENNReal.ofReal h * ρ₀ u
                ≤ ENNReal.ofReal (1 / 4) * ρ₀ u * volume Su := by
                  rw [mul_right_comm]
                  gcongr
              _ = ∫⁻ x, Su.indicator (fun _ => ENNReal.ofReal (1 / 4) * ρ₀ u) x :=
                  (lintegral_indicator_const hSm _).symm
              _ ≤ ∫⁻ x, (layerBox h ∩ E).indicator ρ (Φ (u, x)) := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [hu] with x hx
                  by_cases hxs : x ∈ Su
                  · have hin : Φ (u, x) ∈ layerBox h ∩ E :=
                      ⟨(hmem u x).mpr ⟨hug.1, hxs.1⟩, hxs.2⟩
                    rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hin,
                      ← ENNReal.ofReal_mul (by norm_num)]
                    have hx1 : |Φ (u, x) none| ≤ 1 := by
                      change |x| ≤ 1
                      exact abs_le.mpr ⟨by linarith [hxs.1.1], by linarith [hxs.1.2]⟩
                    have hc := (weighted_compare_pt hP fr k (Φ (u, x)) hx1 hx.2.2).2
                    refine ENNReal.ofReal_le_ofReal ?_
                    have : cornerWeight T fr k u ≤ 4 * layerWeight T fr k (Φ (u, x)) := hc
                    linarith
                  · rw [Set.indicator_of_notMem hxs]
                    exact bot_le
          · rw [Set.indicator_of_notMem hug]
            exact bot_le
  have hcmp : ENNReal.ofReal (1 / 64) * ENNReal.ofReal 4 * ENNReal.ofReal (2 * h) ≤
      ENNReal.ofReal (1 / 4) * ENNReal.ofReal h * ENNReal.ofReal (3 / 4) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  calc ENNReal.ofReal (1 / 64) * ∫⁻ ω in layerBox h, ρ ω
      ≤ ENNReal.ofReal (1 / 64) * (ENNReal.ofReal 4 * I * ENNReal.ofReal (2 * h)) := by
        gcongr
    _ = ENNReal.ofReal (1 / 64) * ENNReal.ofReal 4 * ENNReal.ofReal (2 * h) * I := by ring
    _ ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal h * ENNReal.ofReal (3 / 4) * I := by gcongr
    _ = ENNReal.ofReal (1 / 4) * ENNReal.ofReal h * (ENNReal.ofReal (3 / 4) * I) := by ring
    _ ≤ ∫⁻ ω in layerBox h ∩ E, ρ ω := hlow

end Anderson2D.Boundary
