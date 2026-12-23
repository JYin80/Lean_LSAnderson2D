module

public import Anderson2D.Ward

/-!
# Identities of the implicit field

The deterministic identities stated after (4.2) [eq:field] in Section 4: for a real symmetric
matrix `H`, a real energy `E`, a width `β > 0` and a solution `G = (H - E - β[ν])⁻¹` of the
diagonal equation `ν_x = G_xx` with `y_x = Im ν_x > 0`, the kernel
`P_xz = β |G_xz|² y_z / y_x` is a Markov kernel reversible with respect to `c_x = h y_x²`,
the normalized resolvent `C = R G R` with `R = [√(β y)]` is normal with `Im C = C* C`, and
`|C_xz|² = 𝔪 c_x P_xz` when `𝔪 h = β`.
-/

@[expose] public section

open Matrix
open scoped ComplexStarModule

noncomputable section

namespace Anderson2D.Flow

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H G : Matrix ι ι ℂ} {E β : ℝ} {ν : ι → ℂ}

/-- The kernel `P_xz = β |G_xz|² y_z / y_x` of (4.2) with `y = Im ν`. -/
def fieldKernel (β : ℝ) (G : Matrix ι ι ℂ) (ν : ι → ℂ) (x z : ι) : ℝ :=
  β * ‖G x z‖ ^ 2 * (ν z).im / (ν x).im

omit [Fintype ι] in
/-- A real energy shift preserves Hermiticity. -/
private theorem field_shift_isHermitian (hH : H.IsHermitian) (E : ℝ) :
    (H - (E : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian :=
  hH.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))

/-- The field equation `(H - E - β[ν]) G = 1` with `ν_x = G_xx`. -/
theorem fieldKernel_row_sum (hH : H.IsHermitian)
    (hG : (H - (E : ℂ) • (1 : Matrix ι ι ℂ) - diagonal (fun z => (β : ℂ) * ν z)) * G = 1)
    (hν : ∀ x, G x x = ν x) (hy : ∀ x, 0 < (ν x).im) (x : ι) :
    ∑ z, fieldKernel β G ν x z = 1 := by
  have h := Ward.weighted_row (field_shift_isHermitian hH E) hG x
  rw [hν x] at h
  simp only [fieldKernel, div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_eq_one₀ (hy x).ne', h]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Complex.im_ofReal_mul]
  ring

/-- For a symmetric `H` the resolvent of the field equation is symmetric. -/
theorem field_transpose_eq (hS : Hᵀ = H)
    (hG : (H - (E : ℂ) • (1 : Matrix ι ι ℂ) - diagonal (fun z => (β : ℂ) * ν z)) * G = 1) :
    Gᵀ = G := by
  have hleft := mul_eq_one_comm.mp hG
  have hright := congrArg Matrix.transpose hleft
  rw [transpose_mul, transpose_one, transpose_sub, transpose_sub, transpose_smul,
    transpose_one, diagonal_transpose, hS] at hright
  exact (left_inv_eq_right_inv hleft hright).symm

/-- The identity `|C_xz|² = 𝔪 c_x P_xz` behind (4.3) [eq:form], when `𝔪 h = β`. -/
theorem field_entry_sq (hβ : 0 ≤ β) (hy : ∀ x, 0 < (ν x).im) {m h : ℝ} (hmh : m * h = β)
    (x z : ι) :
    ‖((diagonal fun z => (Real.sqrt (β * (ν z).im) : ℂ)) * G *
        (diagonal fun z => (Real.sqrt (β * (ν z).im) : ℂ))) x z‖ ^ 2 =
      m * (h * (ν x).im ^ 2) * fieldKernel β G ν x z := by
  have hx := (hy x).ne'
  rw [mul_diagonal, diagonal_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.sq_sqrt (mul_nonneg hβ (hy x).le), Real.sq_sqrt (mul_nonneg hβ (hy z).le),
    fieldKernel, ← mul_assoc m h, hmh]
  field_simp

end Anderson2D.Flow
