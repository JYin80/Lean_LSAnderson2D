module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite-dimensional Ward identities for Section 4

Here `ℑ` is the operator imaginary part. In the field equation, absorb the real
energy into the Hermitian matrix `H` and set `d x = β * ν x`. The identities
hold for arbitrary complex diagonal shifts, before imposing self-consistency.
-/

@[expose] public section

namespace Anderson2D.Ward

open Matrix
open scoped ComplexStarModule

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A G H : Matrix ι ι ℂ} {d : ι → ℂ}

/-- The adjoint resolvent identity requires only a right inverse. -/
theorem sub_conjTranspose (hAG : A * G = 1) :
    G - Gᴴ = Gᴴ * (Aᴴ - A) * G := by
  have hstar : Gᴴ * Aᴴ = 1 := by
    rw [← conjTranspose_mul, hAG, conjTranspose_one]
  rw [mul_sub, sub_mul, hstar, one_mul, mul_assoc, hAG, mul_one]

/-- Ward identity with an arbitrary absorption operator. -/
theorem imaginaryPart_resolvent (hAG : A * G = 1) :
    (ℑ G : Matrix ι ι ℂ) = Gᴴ * (-(ℑ A : Matrix ι ι ℂ)) * G := by
  rw [imaginaryPart_apply_coe, imaginaryPart_apply_coe, star_eq_conjTranspose,
    star_eq_conjTranspose, sub_conjTranspose hAG, ← smul_neg, ← smul_neg, neg_sub,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]

/-- Moving the adjoint to the right gives the row version, without symmetry of `G`. -/
theorem imaginaryPart_resolvent_row (hAG : A * G = 1) :
    (ℑ G : Matrix ι ι ℂ) = G * (-(ℑ A : Matrix ι ι ℂ)) * Gᴴ := by
  have h : (-Aᴴ) * (-Gᴴ) = 1 := by
    rw [neg_mul_neg, ← conjTranspose_mul, mul_eq_one_comm.mp hAG, conjTranspose_one]
  have flip (M : Matrix ι ι ℂ) : (ℑ (-Mᴴ) : Matrix ι ι ℂ) = (ℑ M : Matrix ι ι ℂ) := by
    rw [imaginaryPart_apply_coe, imaginaryPart_apply_coe, star_neg, star_eq_conjTranspose,
      star_eq_conjTranspose, conjTranspose_conjTranspose, neg_sub_neg]
  simpa only [flip, conjTranspose_neg, conjTranspose_conjTranspose, neg_mul, mul_neg, neg_neg]
    using imaginaryPart_resolvent h

private theorem scalar_im (z : ℂ) :
    -Complex.I • (2 : ℝ)⁻¹ • (z - star z) = (z.im : ℂ) := by
  rw [Complex.star_def, Complex.sub_conj, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, ← mul_assoc, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    one_mul, smul_eq_mul, mul_left_comm, neg_mul, Complex.I_mul_I, neg_neg, mul_one]

omit [Fintype ι] [DecidableEq ι] in
/-- On the diagonal the operator imaginary part agrees with the scalar one. -/
theorem imaginaryPart_diag (G : Matrix ι ι ℂ) (x : ι) :
    (ℑ G : Matrix ι ι ℂ) x x = ((G x x).im : ℂ) := by
  rw [imaginaryPart_apply_coe, star_eq_conjTranspose, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.sub_apply, conjTranspose_apply, scalar_im]

omit [Fintype ι] in
/-- A diagonal shift of a Hermitian matrix gives diagonal absorption. -/
theorem absorption_diagonal (hH : H.IsHermitian) (d : ι → ℂ) :
    -(ℑ (H - diagonal d) : Matrix ι ι ℂ) = diagonal fun z ↦ ((d z).im : ℂ) := by
  rw [map_sub, hH.isSelfAdjoint.imaginaryPart, zero_sub, (selfAdjoint _).coe_neg,
    neg_neg, imaginaryPart_apply_coe, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_sub, ← diagonal_smul, ← diagonal_smul]
  congr 1
  funext z
  exact scalar_im (d z)

/-- Section 4, `Im G = Gᴴ R² G`, with the weights given by `Im d`. -/
theorem imaginaryPart_sub_diagonal (hH : H.IsHermitian) (hG : (H - diagonal d) * G = 1) :
    (ℑ G : Matrix ι ι ℂ) = Gᴴ * diagonal (fun z ↦ ((d z).im : ℂ)) * G := by
  rw [imaginaryPart_resolvent hG, absorption_diagonal hH]

/-- The squared column norm with absorption weights equals the diagonal imaginary part. -/
theorem weighted_column (hH : H.IsHermitian) (hG : (H - diagonal d) * G = 1) (x : ι) :
    (G x x).im = ∑ z, (d z).im * ‖G z x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← imaginaryPart_diag, imaginaryPart_sub_diagonal hH hG, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [mul_diagonal, conjTranspose_apply, Complex.star_def, mul_comm _ ((d z).im : ℂ),
    mul_assoc, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]

/-- The corresponding row norm also needs no symmetry of the resolvent. -/
theorem weighted_row (hH : H.IsHermitian) (hG : (H - diagonal d) * G = 1) (x : ι) :
    (G x x).im = ∑ z, (d z).im * ‖G x z‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← imaginaryPart_diag, imaginaryPart_resolvent_row hG, absorption_diagonal hH,
    Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [mul_diagonal, conjTranspose_apply, Complex.star_def, mul_comm _ ((d z).im : ℂ),
    mul_assoc, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]

/-- Section 4, the normalized resolvent is normal with `Im C = Cᴴ C`.
The weights may vanish because this proof never inverts `R`. -/
theorem normalized_resolvent (hH : H.IsHermitian) (hG : (H - diagonal d) * G = 1)
    (hd : ∀ z, 0 ≤ (d z).im) :
    let R := diagonal fun z ↦ (Real.sqrt (d z).im : ℂ)
    let C := R * G * R
    (ℑ C : Matrix ι ι ℂ) = Cᴴ * C ∧ IsStarNormal C := by
  intro R C
  have hR : Rᴴ = R := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro z
    exact Complex.conj_ofReal _
  have hsq : R * R = diagonal (fun z ↦ ((d z).im : ℂ)) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext z
    exact (Complex.ofReal_mul _ _).symm.trans (congrArg Complex.ofReal (Real.mul_self_sqrt (hd z)))
  have hstar : Cᴴ = R * Gᴴ * R := by
    unfold C
    rw [conjTranspose_mul, conjTranspose_mul, hR, mul_assoc]
  have him : (ℑ C : Matrix ι ι ℂ) = R * (ℑ G : Matrix ι ι ℂ) * R := by
    rw [imaginaryPart_apply_coe, imaginaryPart_apply_coe, star_eq_conjTranspose,
      star_eq_conjTranspose, hstar, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, mul_sub, sub_mul]
  have hcol : (ℑ C : Matrix ι ι ℂ) = Cᴴ * C := by
    rw [him, imaginaryPart_sub_diagonal hH hG, ← hsq, hstar]
    simp only [C, mul_assoc]
  have hrow : (ℑ C : Matrix ι ι ℂ) = C * Cᴴ := by
    rw [him, imaginaryPart_resolvent_row hG, absorption_diagonal hH, ← hsq, hstar]
    simp only [C, mul_assoc]
  exact ⟨hcol, ⟨hcol.symm.trans hrow⟩⟩

end Anderson2D.Ward
