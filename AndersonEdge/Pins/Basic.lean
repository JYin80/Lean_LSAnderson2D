module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Real pins and the compression to reading columns

The laws of the real pins and multiaffine functions, §48.1 [sub:fractional-1]; a complex symmetric
matrix with a positive height, rank-one terms with real columns, and the compression of the inverse,
§48.2 [sub:fractional-2].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Pins

open Matrix MeasureTheory
open scoped ComplexOrder

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- `Q` is affine in each complex variable: a multiaffine polynomial. -/
def MultiAffine (Q : (ι → ℂ) → ℂ) : Prop :=
  ∀ (z : ι → ℂ) (i : ι) (s : ℂ), Q (Function.update z i s) =
    (1 - s) * Q (Function.update z i 0) + s * Q (Function.update z i 1)

/-- Real pins as complex coefficients. -/
def pinC (t : ι → ℝ) : ι → ℂ := fun j => (t j : ℂ)

/-- The uniform law on `[a, b]`. -/
def pinLaw (a b : ℝ) : Measure ℝ := (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)

/-- The law of independent pins, uniform on the intervals `[a_j, b_j]`. -/
def boxLaw (a b : ι → ℝ) : Measure (ι → ℝ) := Measure.pi fun j => pinLaw (a j) (b j)

/-- The intervals contain `[-w/2, w/2]` and lie in `[-2w, 2w]`, §48.1 [sub:fractional-1]. -/
structure PinBox (w : ℝ) (a b : ι → ℝ) : Prop where
  /-- The amplitude is positive. -/
  pos : 0 < w
  /-- The left ends. -/
  left : ∀ j, -(2 * w) ≤ a j ∧ a j ≤ -(w / 2)
  /-- The right ends. -/
  right : ∀ j, w / 2 ≤ b j ∧ b j ≤ 2 * w

/-- A complex symmetric matrix with `-Im A ⪰ ε`. -/
structure HasHeight (ε : ℝ) (A : Matrix V V ℂ) : Prop where
  /-- The matrix is symmetric. -/
  symm : Aᵀ = A
  /-- The dissipation. -/
  height : ((2 * Complex.I)⁻¹ • (Aᴴ - A) - (ε : ℂ) • (1 : Matrix V V ℂ)).PosSemidef

/-- Real columns as a complex matrix. -/
def colC (J : Matrix V ι ℝ) : Matrix V ι ℂ := J.map fun x => (x : ℂ)

/-- `A + J diag(z) Jᵀ`. -/
def arrA (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ) : Matrix V V ℂ :=
  A + colC J * diagonal z * (colC J)ᵀ

/-- The inverse with the coefficients `z`. -/
def arrG (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ) : Matrix V V ℂ := (arrA A J z)⁻¹

/-- `Y = Jᵀ G J`, §48.2 [sub:fractional-2]. -/
def arrY (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ) : Matrix ι ι ℂ :=
  (colC J)ᵀ * arrG A J z * colC J

/-- The reading `gᵀ G q` of the response to the source `q`. -/
def arrV (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ) (q : V → ℂ) (g : V → ℝ) : ℂ :=
  (fun x => (g x : ℂ)) ⬝ᵥ (arrG A J z *ᵥ q)

/-- The readings of the response at all columns. -/
def arrR (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ) (q : V → ℂ) : ι → ℂ :=
  fun j => arrV A J z q fun x => J x j

/-- The entry `gᵀ G J_j`. -/
def arrE (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ) (g : V → ℝ) (j : ι) : ℂ :=
  arrV A J z (fun x => (J x j : ℂ)) g

/-- `D₀`, the determinant of the pencil. -/
def arrD (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ) : ℂ := (arrA A J z).det

/-- The bordered determinant `D₀ gᵀ G q`. -/
def arrB (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ) (q : V → ℂ) (g : V → ℝ) : ℂ :=
  (fun x => (g x : ℂ)) ⬝ᵥ ((arrA A J z).adjugate *ᵥ q)

/-- The real pins `t` with the additional damping `-i a` at the columns in `S`. -/
def dampAt (t : ι → ℝ) (a : ℝ) (S : Finset ι) : ι → ℂ :=
  fun j => (t j : ℂ) - if j ∈ S then (a : ℂ) * Complex.I else 0

/-- The block of a matrix on two sets of columns. -/
def blkOn (Y : Matrix ι ι ℂ) (P Q : Finset ι) : Matrix P Q ℂ :=
  Y.submatrix Subtype.val Subtype.val

end AndersonEdge.Pins
