module

public import AndersonEdge.Response.Objects

/-!
# Sums over the columns of a map

The notation of §37.1 [sub:discard-1]: the sums `N_l(X)`, `S_l(X)` of the outputs over the columns
of a real map, the root of the fourth power with a floor proportional to the first norm, the pairing
`A_l(Y, X)`, and the tested variables of §§37.2 and 37.3. The type of the columns is arbitrary.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

section Def

variable {l : ℕ} [NeZero l] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The column `x_i` of a real map as a complex vector, §37.1 [sub:discard-1]. -/
def colC (X : Matrix (Site l) ι ℝ) (i : ι) : Site l → ℂ := fun y => ((X y i : ℝ) : ℂ)

/-- `∑_i‖x_i‖₁²`, the bound on the columns before (37.5) [eq:L26]. -/
def firstSq (X : Matrix (Site l) ι ℝ) : ℝ := ∑ i, (∑ y, |X y i|) ^ 2

/-- `N_j(X) = ∑_i‖R∂^jGx_i‖₂²`, §37.1 [sub:discard-1]. -/
def sumN (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (X : Matrix (Site l) ι ℝ) : ℝ :=
  ∑ i, outN d φ j false (colC X i)

/-- `S_j(X) = ∑_i‖R∂^jGx_i‖²_{4,c}`, §37.1 [sub:discard-1]. -/
def sumS (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (X : Matrix (Site l) ι ℝ) : ℝ :=
  ∑ i, √(outF d φ j false (colC X i))

/-- `S_j(X)` with the root `√(f + ε_i²)` of the end of the proof of (37.1) [eq:L22], for the floor
`ε_i = e‖x_i‖₁²`. -/
def sumSe (e : ℝ) (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (X : Matrix (Site l) ι ℝ) : ℝ :=
  ∑ i, √(outF d φ j false (colC X i) + (e * (∑ y, |X y i|) ^ 2) ^ 2)

/-- `A_j(Y, X) = Yᵗ∂^jGX` of (37.2) [eq:L23]. -/
def pairMat (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (Y : Matrix (Site l) κ ℝ)
    (X : Matrix (Site l) ι ℝ) : Matrix κ ι ℂ :=
  Matrix.of fun k i => srcPair d φ j false (colC Y k) (colC X i)

/-- `XᵗGX`; its increment is `Z(t) = Xᵗ(G_t − G_s)X` of (37.4) [eq:L25]. -/
def gramMat (d : RespData l) (X : Matrix (Site l) ι ℝ) : Matrix ι ι ℂ :=
  pairMat d (fun _ => 0) 0 X X

/-- `N₀(X) + S₀(X)` of (37.3) [eq:L24]; the coordinate does not enter at order zero. -/
def zeroOut (d : RespData l) (X : Matrix (Site l) ι ℝ) : ℝ :=
  sumN d (fun _ => 0) 0 X + sumS d (fun _ => 0) 0 X

/-- `S₀/B`, `B = N₀ + h`, of §37.2 [sub:discard-2], with the floor `e`. -/
def ratioS (e h : ℝ) (X : Matrix (Site l) ι ℝ) (d : RespData l) : ℝ :=
  sumSe e d (fun _ => 0) 0 X / (sumN d (fun _ => 0) 0 X + h)

/-- `log B`, `B = N₀ + h`, of §37.2 [sub:discard-2]. -/
def logN (h : ℝ) (X : Matrix (Site l) ι ℝ) (d : RespData l) : ℝ :=
  Real.log (sumN d (fun _ => 0) 0 X + h)

/-- `Ψ = ∑_i(|z_i|² + f_{0i})^{1/2}` of §37.2 [sub:discard-2] with the floor `e`, for
`z_i = x_iᵗGx_i − A_{ii}`; in the proof `A = XᵗG_sX`. -/
def diagRoot (e : ℝ) (X : Matrix (Site l) ι ℝ) (A : Matrix ι ι ℂ) (d : RespData l) : ℝ :=
  ∑ i, √(‖gramMat d X i i - A i i‖ ^ 2 + outF d (fun _ => 0) 0 false (colC X i) +
    (e * (∑ y, |X y i|) ^ 2) ^ 2)

/-- `(‖XᵗGX − A‖²_HS + τ²)^{1/2}` of §37.2 [sub:discard-2]; in the proof `A = XᵗG_sX`. -/
def hsRoot (τ : ℝ) (X : Matrix (Site l) ι ℝ) (A : Matrix ι ι ℂ) (d : RespData l) : ℝ :=
  √(hsSq (gramMat d X - A) + τ ^ 2)

/-- The comparison function `H = κ₀(uβ_s)^λ + h` of §37.3 [sub:discard-3] as a function of the
state; `(uβ_s)^λ = e^{−λ(s+X)}`. -/
def compH (κ₀ lam h : ℝ) (d : RespData l) : ℝ := regOf κ₀ lam d + h

end Def

section Rules

variable {l : ℕ} [NeZero l] {ι κ : Type} [Fintype ι] [Fintype κ]
variable {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}

/-! ### Entries of the commutators and real columns -/

/-- `(∂^jM)_xz = (w_x − w_z)^j M_xz`. -/
private theorem objects_iter_apply (w : Site l → ℝ) (j : ℕ) (M : Matrix (Site l) (Site l) ℂ)
    (x z : Site l) : derIter w j M x z = ((w x - w z : ℝ) : ℂ) ^ j * M x z := by
  induction j with
  | zero => simp [derIter]
  | succ j ih =>
    have e : derIter w (j + 1) M = der w (derIter w j M) :=
      Function.iterate_succ_apply' (der w) j M
    rw [e]
    simp only [der, diagR, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

/-- At order zero the coordinate does not enter. -/
private theorem objects_der_zero (d : RespData l) (φ ψ : Site l → ℝ) (rev : Bool) :
    srcDer d φ 0 rev = srcDer d ψ 0 rev := by
  ext x z
  simp only [srcDer, objects_iter_apply, pow_zero]

/-- The outputs of order zero do not depend on the coordinate. -/
private theorem objects_out_zero (d : RespData l) (φ ψ : Site l → ℝ) (rev : Bool)
    (ξ : Site l → ℂ) : srcOut d φ 0 rev ξ = srcOut d ψ 0 rev ξ := by
  unfold srcOut
  rw [objects_der_zero d φ ψ]

/-- The resolvent is symmetric at a state. -/
private theorem objects_symm (hd : StatePt H E d) (x z : Site l) : d.G z x = d.G x z := by
  obtain ⟨hH, -, -, hroot, hG⟩ := hd
  rw [hG]
  exact root_resolvent_symm hH.1 hH.2 hroot.1 x z

/-- `∂^j(G*)` is the conjugate of `∂^jG`. -/
private theorem objects_der_rev (hd : StatePt H E d) (φ : Site l → ℝ) (j : ℕ) (x z : Site l) :
    srcDer d φ j true x z = star (srcDer d φ j false x z) := by
  simp only [srcDer, Bool.false_eq_true, ↓reduceIte, objects_iter_apply, conjTranspose_apply]
  rw [objects_symm hd x z, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]

omit [NeZero l] [Fintype ι] in
/-- A column of a real map is a real vector. -/
private theorem objects_star_col (X : Matrix (Site l) ι ℝ) (i : ι) :
    star (colC X i) = colC X i := by
  funext y
  simp [colC]

/-- `∂^j(G*)x` is the conjugate of `∂^jGx` for a real column. -/
private theorem objects_mulVec_rev {ι : Type} (hd : StatePt H E d) (φ : Site l → ℝ) (j : ℕ)
    (X : Matrix (Site l) ι ℝ) (i : ι) :
    srcDer d φ j true *ᵥ colC X i = star (srcDer d φ j false *ᵥ colC X i) := by
  funext x
  simp only [mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', objects_der_rev hd]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Pi.star_apply (colC X i) y, objects_star_col]

/-- The outputs of a real column have the same moduli in both orientations. -/
private theorem objects_out_norm {ι : Type} (hd : StatePt H E d) (φ : Site l → ℝ) (j : ℕ)
    (X : Matrix (Site l) ι ℝ) (i : ι) (x : Site l) :
    ‖srcOut d φ j true (colC X i) x‖ = ‖srcOut d φ j false (colC X i) x‖ := by
  unfold srcOut Rmat
  rw [← mulVec_mulVec, ← mulVec_mulVec, objects_mulVec_rev hd, mulVec_diagonal, mulVec_diagonal,
    norm_mul, norm_mul, Pi.star_apply, norm_star]

/-! ### The columns of a map -/

/-- The entries of `RGW` are the outputs of order zero of the columns. -/
private theorem objects_outMat (d : RespData l) (φ : Site l → ℝ) {n : ℕ}
    (W : Matrix (Site l) (Fin n) ℝ) (x : Site l) (i : Fin n) :
    outMat d W x i = srcOut d φ 0 false (colC W i) x := by
  have h : srcDer d φ 0 false = d.G := by
    ext x z
    simp only [srcDer, Bool.false_eq_true, ↓reduceIte, objects_iter_apply, pow_zero, one_mul]
  unfold outMat srcOut
  rw [h, Matrix.mul_apply]
  simp only [mulVec, dotProduct, toC, Matrix.map_apply, colC]

/-- `‖RGx_i‖₂² = x_iᵗ(Im G)x_i` for one column. -/
private theorem objects_outN_zero {ι : Type} (hd : StatePt H E d) (φ : Site l → ℝ)
    (X : Matrix (Site l) ι ℝ) (i : ι) :
    outN d φ 0 false (colC X i) = (Xᵀ * d.G.map Complex.im * X) i i := by
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Site l) (Fin 1) ℝ, ∀ y k, W y k = X y i :=
    ⟨fun y _ => X y i, fun _ _ => rfl⟩
  have hc : colC W 0 = colC X i := funext fun y => by simp only [colC, hW]
  have h := congrFun (congrFun (outMat_gram hd W).1 0) 0
  have h1 : ((outMat d W)ᴴ * outMat d W) 0 0 = ((outN d φ 0 false (colC X i) : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, objects_outMat d φ, hc, outN, l2sq]
    push_cast
    exact Finset.sum_congr rfl fun a _ => by rw [Complex.star_def, Complex.conj_mul']
  have h2 : (Wᵀ * d.G.map Complex.im * W) 0 0 = (Xᵀ * d.G.map Complex.im * X) i i := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hW]
  rw [h1, toC, Matrix.map_apply, h2] at h
  exact_mod_cast h

/-! ### Sums of squares -/

/-- `F_j ≥ 0` for every record. -/
private theorem objects_outF_nonneg (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) : 0 ≤ outF d φ j rev ξ := by
  unfold outF
  exact Even.pow_nonneg (by decide) _

/-! ### The rules -/

/-- For real columns the outputs `N_j`, `f_j` are equal in both orientations, §37.1
[sub:discard-1]. -/
theorem sum_orient {ι : Type} (hd : StatePt H E d) (φ : Site l → ℝ) (j : ℕ)
    (X : Matrix (Site l) ι ℝ) (i : ι) : outN d φ j true (colC X i) = outN d φ j false (colC X i) ∧
      outF d φ j true (colC X i) = outF d φ j false (colC X i) := by
  constructor
  · simp only [outN, l2sq, objects_out_norm hd]
  · simp only [outF, wNorm, objects_out_norm hd]

/-- `N₀ = Tr(Xᵗ(Im G)X)`, and for columns numbered by `Fin n` it is the square of the
Hilbert–Schmidt norm in (37.5) [eq:L26]. -/
theorem sumN_zero (hd : StatePt H E d) (φ : Site l → ℝ) (X : Matrix (Site l) ι ℝ) :
    sumN d φ 0 X = (Xᵀ * d.G.map Complex.im * X).trace ∧
      ∀ (n : ℕ) (W : Matrix (Site l) (Fin n) ℝ), sumN d φ 0 W = hsSq (outMat d W) := by
  constructor
  · unfold sumN Matrix.trace
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [objects_outN_zero hd, diag_apply]
  · intro n W
    unfold sumN hsSq outN l2sq
    rw [Finset.sum_comm]
    simp only [objects_outMat d φ]

/-- The coordinate does not enter at order zero, for every record of data: `N₀ + S₀` of (37.3)
[eq:L24] is the term of order zero along each of the four chords of §37.3 [sub:discard-3]. -/
theorem zeroOut_coord (d : RespData l) (φ : Site l → ℝ) (X : Matrix (Site l) ι ℝ) :
    zeroOut d X = sumN d φ 0 X + sumS d φ 0 X := by
  simp only [zeroOut, sumN, sumS, outN, outF, objects_out_zero d (fun _ => 0) φ]

/-- The floors have the total `e∑_i‖x_i‖₁²`, whatever the number of columns: `0 ≤ N_j`,
`0 ≤ S_j ≤ S_j^e ≤ S_j + e∑_i‖x_i‖₁²`, §37.1 [sub:discard-1]. -/
theorem sumSe_bounds (d : RespData l) (φ : Site l → ℝ) (j : ℕ) {e : ℝ} (he : 0 ≤ e)
    (X : Matrix (Site l) ι ℝ) : 0 ≤ sumN d φ j X ∧ 0 ≤ sumS d φ j X ∧
      sumS d φ j X ≤ sumSe e d φ j X ∧
      sumSe e d φ j X ≤ sumS d φ j X + e * firstSq X := by
  have hy : ∀ i, 0 ≤ e * (∑ y, |X y i|) ^ 2 := fun i => mul_nonneg he (sq_nonneg _)
  have hf : ∀ i, 0 ≤ outF d φ j false (colC X i) := fun i => objects_outF_nonneg d φ j false _
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => sq_nonneg _,
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _,
    Finset.sum_le_sum fun i _ => Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)), ?_⟩
  unfold sumSe sumS firstSq
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (hy i), ?_⟩
  rw [add_sq, Real.sq_sqrt (hf i)]
  linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg
    (outF d φ j false (colC X i)))) (hy i)]

end Rules

end AndersonEdge
