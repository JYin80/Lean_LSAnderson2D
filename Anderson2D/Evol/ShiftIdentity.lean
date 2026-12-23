module

public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The shift identity (13.32)

The exact matrix identity of §13.7 that compares the response at the shifted diagonal with the
real-shift kernel `A_h = (A_*⁻¹ + diag h)⁻¹`.
-/

@[expose] public section

open Matrix

noncomputable section

namespace Anderson2D.Evol

/-- The exact identity (13.32):
`𝖠 − A_h = (I − 𝖠 diag h)E_*(I − diag h A_h) + 𝖠 diag q 𝖡(I − diag h A_h)` with
`E_* = 𝖡 − A_*`, from `𝖠⁻¹ = 𝖡⁻¹ + diag (h − q)` and `A_h = (A_*⁻¹ + diag h)⁻¹`. -/
theorem cl_shift {ι : Type*} [Fintype ι] [DecidableEq ι] (A B As : Matrix ι ι ℂ) (h q : ι → ℂ)
    (hA : IsUnit A.det) (hB : IsUnit B.det) (hAs : IsUnit As.det)
    (hAB : A⁻¹ = B⁻¹ + diagonal (h - q)) (hAh : IsUnit (As⁻¹ + diagonal h).det) :
    A - (As⁻¹ + diagonal h)⁻¹ =
      (1 - A * diagonal h) * (B - As) * (1 - diagonal h * (As⁻¹ + diagonal h)⁻¹) +
        A * diagonal q * B * (1 - diagonal h * (As⁻¹ + diagonal h)⁻¹) := by
  have hSA : (As⁻¹ + diagonal h) * (As⁻¹ + diagonal h)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hAh
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hA
  have hBB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ hB
  have hAsAs : As * As⁻¹ = 1 := Matrix.mul_nonsing_inv _ hAs
  set Ah := (As⁻¹ + diagonal h)⁻¹ with hAhdef
  have hD : diagonal h = A⁻¹ - B⁻¹ + diagonal q := by
    have : diagonal (h - q) = diagonal h - diagonal q := (Matrix.diagonal_sub h q).symm
    rw [this] at hAB
    rw [hAB]; abel
  have h1 : (1 : Matrix ι ι ℂ) - diagonal h * Ah = As⁻¹ * Ah := by
    have : As⁻¹ * Ah + diagonal h * Ah = 1 := by rw [← add_mul]; exact hSA
    rw [← this]; abel
  have h2 : (1 - A * diagonal h) * B + A * diagonal q * B = A := by
    rw [hD]
    simp only [mul_add, mul_sub, add_mul, sub_mul, one_mul, mul_assoc, hAA, hBB, mul_one]
    abel
  have h3 : (A - (1 - A * diagonal h) * As) * As⁻¹ * Ah = A - Ah := by
    have e : (A - (1 - A * diagonal h) * As) * As⁻¹ = A * (As⁻¹ + diagonal h) - 1 := by
      simp only [mul_add, sub_mul, one_mul, mul_assoc, hAsAs, mul_one]
      abel
    rw [e, sub_mul, mul_assoc, hSA]
    simp
  rw [h1]
  have e2 : (1 - A * diagonal h) * (B - As) * (As⁻¹ * Ah) + A * diagonal q * B * (As⁻¹ * Ah) =
      ((1 - A * diagonal h) * B + A * diagonal q * B - (1 - A * diagonal h) * As) * As⁻¹ * Ah := by
    noncomm_ring
  rw [e2, h2, h3]

end Anderson2D.Evol
