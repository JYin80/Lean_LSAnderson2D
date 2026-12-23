module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The compression inequality for the power 3/2

For a positive semidefinite real matrix `A` and a coordinate restriction `π`,
`(πAπ*)^{3/2} ⪯ πA^{3/2}π*` (operator convexity of `t^{3/2}` in the form used for (15.7)).
-/

@[expose] public section

open Matrix

noncomputable section

namespace Anderson2D.CommonJump

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a positive semidefinite real matrix `A` and a function `f` that is nonnegative on
`[0, ∞)`, the matrix `f(A)` is positive semidefinite. -/
private theorem posSemidef_cfc_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → 0 ≤ f t) :
    (cfc f A).PosSemidef := by
  open scoped MatrixOrder in
  exact Matrix.nonneg_iff_posSemidef.1
    (cfc_nonneg fun x hx => hf x (spectrum_nonneg_of_nonneg hA.nonneg hx))

/-- The spectrum of a positive semidefinite real matrix lies in `[0, ∞)`. -/
private theorem spectrum_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {x : ℝ} (hx : x ∈ spectrum ℝ A) : 0 ≤ x := by
  open scoped MatrixOrder in
  exact spectrum_nonneg_of_nonneg hA.nonneg hx

/-- The square root `√A` of a positive semidefinite real matrix `A` is positive semidefinite
and `√A * √A = A`. -/
private theorem cfc_sqrt_spec {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) :
    (cfc Real.sqrt A).PosSemidef ∧ cfc Real.sqrt A * cfc Real.sqrt A = A := by
  refine ⟨posSemidef_cfc_of_nonneg hA fun t _ => Real.sqrt_nonneg t, ?_⟩
  rw [← cfc_mul Real.sqrt Real.sqrt A]
  conv_rhs => rw [← cfc_id' ℝ A hA.1.isSelfAdjoint]
  exact cfc_congr fun x hx => Real.mul_self_sqrt (spectrum_nonneg_of_posSemidef hA hx)

/-- Operator monotonicity of the square root: for positive semidefinite real matrices `S`, `T`
with `S² ⪯ T²`, one has `S ⪯ T`. -/
private theorem posSemidef_sub_of_mul_self {n : Type*} [Fintype n]
    {S T : Matrix n n ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef)
    (h : (T * T - S * S).PosSemidef) : (T - S).PosSemidef := by
  classical
  have hD : (T - S).IsHermitian := hT.1.sub hS.1
  rw [hD.posSemidef_iff_eigenvalues_nonneg]
  intro i
  by_contra hneg
  have hμ : hD.eigenvalues i < 0 := lt_of_not_ge hneg
  set w : n → ℝ := ⇑(hD.eigenvectorBasis i) with hw_def
  set μ := hD.eigenvalues i
  have hw : (T - S) *ᵥ w = μ • w := hD.mulVec_eigenvectorBasis i
  have hTt : Tᵀ = T := by simpa [conjTranspose_eq_transpose_of_trivial] using hT.1.eq
  have hSt : Sᵀ = S := by simpa [conjTranspose_eq_transpose_of_trivial] using hS.1.eq
  have h1 : 0 ≤ w ⬝ᵥ ((T * T - S * S) *ᵥ w) := by
    simpa using h.dotProduct_mulVec_nonneg w
  have h2 : 0 ≤ w ⬝ᵥ (T *ᵥ w) := by simpa using hT.dotProduct_mulVec_nonneg w
  have h3 : 0 ≤ w ⬝ᵥ (S *ᵥ w) := by simpa using hS.dotProduct_mulVec_nonneg w
  have hsq : ∀ M : Matrix n n ℝ, Mᵀ = M →
      w ⬝ᵥ ((M * M) *ᵥ w) = (M *ᵥ w) ⬝ᵥ (M *ᵥ w) := by
    intro M hM
    conv_lhs => rw [← mulVec_mulVec, dotProduct_mulVec, ← hM, vecMul_transpose, hM]
  have hab : T *ᵥ w = S *ᵥ w + μ • w := by
    rw [← hw, sub_mulVec]; abel
  have e1 : w ⬝ᵥ ((T * T - S * S) *ᵥ w) =
      μ * (w ⬝ᵥ (T *ᵥ w) + w ⬝ᵥ (S *ᵥ w)) := by
    rw [sub_mulVec, dotProduct_sub, hsq T hTt, hsq S hSt, hab]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (S *ᵥ w) w]
    ring
  have e2 : w ⬝ᵥ (T *ᵥ w) - w ⬝ᵥ (S *ᵥ w) = μ * (w ⬝ᵥ w) := by
    rw [← dotProduct_sub, ← sub_mulVec, hw, dotProduct_smul, smul_eq_mul]
  have hw0 : w ≠ 0 := by
    intro h0
    apply hD.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    simpa [hw_def] using congrFun h0 j
  have hww : 0 < w ⬝ᵥ w := by
    simpa using (dotProduct_star_self_pos_iff (v := w)).2 hw0
  have hsum : w ⬝ᵥ (T *ᵥ w) + w ⬝ᵥ (S *ᵥ w) ≤ 0 := by nlinarith
  have : μ * (w ⬝ᵥ w) < 0 := mul_neg_of_neg_of_pos hμ hww
  linarith

/-- The compression inequality used in (15.7) [co:diag] (`Z_i² ⪯ π_i |C|^{1.47} π_i^*`):
for a positive semidefinite `A` and a coordinate restriction `e`,
`(π A π^*)^{3/2} ⪯ π A^{3/2} π^*`. -/
theorem compression_le {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (e : κ ↪ ι) (u : κ → ℝ) :
    u ⬝ᵥ (cfc (fun t : ℝ => t ^ (3 / 2 : ℝ)) (A.submatrix e e) *ᵥ u) ≤
      u ⬝ᵥ ((cfc (fun t : ℝ => t ^ (3 / 2 : ℝ)) A).submatrix e e *ᵥ u) := by
  set B := A.submatrix e e with hB_def
  set P : Matrix ι κ ℝ := (1 : Matrix ι ι ℝ).submatrix id e with hP_def
  have hsub : ∀ M : Matrix ι ι ℝ, Pᵀ * M * P = M.submatrix e e := by
    intro M
    ext k l
    simp [hP_def, Matrix.mul_apply, Matrix.one_apply]
  have hPP : Pᵀ * P = 1 := by
    simpa using hsub 1
  obtain ⟨hR, hRR⟩ := cfc_sqrt_spec hA
  set R := cfc Real.sqrt A with hR_def
  have hRt : Rᵀ = R := by simpa [conjTranspose_eq_transpose_of_trivial] using hR.1.eq
  set V := R * P with hV_def
  have hVV : Vᵀ * V = B := by
    calc Vᵀ * V = Pᵀ * (R * R) * P := by
          rw [hV_def, transpose_mul, hRt]
          simp only [Matrix.mul_assoc]
      _ = B := by rw [hRR, hsub]
  set W := V * Vᵀ with hW_def
  have hW : W.PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose V
  obtain ⟨hS, hSS⟩ := cfc_sqrt_spec hW
  set S := cfc Real.sqrt W with hS_def
  have hAW : (A - W).PosSemidef := by
    set Q := 1 - P * Pᵀ with hQ_def
    have hQt : Qᵀ = Q := by simp [hQ_def, transpose_sub, transpose_mul]
    have hQQ : Q * Q = Q := by
      have : P * Pᵀ * (P * Pᵀ) = P * Pᵀ := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, hPP, Matrix.one_mul]
      rw [hQ_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, this]
      simp
    have hEq : A - W = (Q * R)ᵀ * (Q * R) := by
      rw [transpose_mul, hRt, hQt, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQQ, hW_def, hV_def,
        transpose_mul, hRt, hQ_def, ← hRR]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [hEq]
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self (Q * R)
  have hRS : (R - S).PosSemidef :=
    posSemidef_sub_of_mul_self hS hR (by rw [hRR, hSS]; exact hAW)
  set X := Vᵀ * S * V with hX_def
  have hX : X.PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same V
  have hBpsd : B.PosSemidef := hA.submatrix e
  set Y := cfc (fun t : ℝ => t ^ (3 / 2 : ℝ)) B with hY_def
  have hcont : Continuous fun t : ℝ => t ^ (3 / 2 : ℝ) :=
    Real.continuous_rpow_const (by norm_num)
  have h32 : ∀ t : ℝ, 0 ≤ t → t ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ) = t * t * t := by
    intro t ht
    rw [← Real.rpow_add' ht (by norm_num)]
    norm_num
    ring
  have hY : Y.PosSemidef :=
    posSemidef_cfc_of_nonneg hBpsd fun t ht => Real.rpow_nonneg ht _
  have hYY : Y * Y = B * B * B := by
    rw [hY_def, ← cfc_mul _ _ B hcont.continuousOn hcont.continuousOn]
    have hid : cfc (fun x : ℝ => x) B = B := cfc_id' ℝ B hBpsd.1.isSelfAdjoint
    conv_rhs => rw [← hid, ← cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) B,
      ← cfc_mul (fun x : ℝ => x * x) (fun x : ℝ => x) B]
    exact cfc_congr fun x hx => h32 x (spectrum_nonneg_of_posSemidef hBpsd hx)
  have hXX : X * X = B * B * B := by
    have h1 : X * X = Vᵀ * (S * S) * (S * S) * V := by
      have hSW : S * W = W * S := by rw [← hSS, Matrix.mul_assoc]
      have : X * X = Vᵀ * (S * W * S) * V := by
        simp only [hX_def, hW_def, Matrix.mul_assoc]
      rw [this, hSW, ← hSS]
      simp only [Matrix.mul_assoc]
    rw [h1, hSS, ← hVV, hW_def]
    simp only [Matrix.mul_assoc]
  have hXY : (X - Y).PosSemidef :=
    posSemidef_sub_of_mul_self hY hX (by rw [hXX, hYY, sub_self]; exact PosSemidef.zero)
  have hR3 : cfc (fun t : ℝ => t ^ (3 / 2 : ℝ)) A = R * R * R := by
    rw [hR_def, ← cfc_mul Real.sqrt Real.sqrt A, ← cfc_mul (fun x => √x * √x) Real.sqrt A]
    refine cfc_congr fun x hx => ?_
    have hx0 := spectrum_nonneg_of_posSemidef hA hx
    rw [Real.mul_self_sqrt hx0, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx0 (by norm_num)]
    norm_num
  have hquad : ∀ M : Matrix ι ι ℝ,
      u ⬝ᵥ ((Vᵀ * M * V) *ᵥ u) = (V *ᵥ u) ⬝ᵥ (M *ᵥ (V *ᵥ u)) := by
    intro M
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have key1 : u ⬝ᵥ (Y *ᵥ u) ≤ u ⬝ᵥ (X *ᵥ u) := by
    have := hXY.dotProduct_mulVec_nonneg u
    simp only [star_trivial, sub_mulVec, dotProduct_sub] at this
    linarith
  have key2 : u ⬝ᵥ (X *ᵥ u) ≤ u ⬝ᵥ ((Vᵀ * R * V) *ᵥ u) := by
    have := hRS.dotProduct_mulVec_nonneg (V *ᵥ u)
    simp only [star_trivial, sub_mulVec, dotProduct_sub] at this
    rw [hX_def, hquad, hquad]
    linarith
  have key3 : Vᵀ * R * V = (cfc (fun t : ℝ => t ^ (3 / 2 : ℝ)) A).submatrix e e := by
    rw [hR3, ← hsub, hV_def, transpose_mul, hRt]
    simp only [Matrix.mul_assoc]
  rw [← key3]
  exact key1.trans key2

end Anderson2D.CommonJump
