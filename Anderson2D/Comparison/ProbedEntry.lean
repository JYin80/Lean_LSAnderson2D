module

public import Anderson2D.Comparison.MaskLaw
public import Anderson2D.Transmission.ProbeRemoval

/-!
# The determinant identity of the two probes

Almost surely the probed entry `2iγ F_{ij} / det(1 - iγF)` is the scattering entry of the physical
torus with the two probes (Section 46.2 [step:KC5], "Removing the probes"). The proof compresses
`(H_N - E - iγΠ)⁻¹` to the two probe sites by the matrix determinant lemma and the resolvent
identity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter
open scoped ENNReal NNReal

noncomputable section

set_option synthInstance.maxSize 256

namespace Anderson2D.Comparison

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary
  Anderson2D.Sampling

/-! ### Compression to two indices -/

section Compression

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Compressing a matrix with the `n × 2` matrix of the two coordinate vectors `e_{p 0}`, `e_{p 1}`
reads off its `2 × 2` block at `p 0, p 1`. -/
private lemma probedEntry_compress (p : Fin 2 → n) (A : Matrix n n ℂ) :
    (Matrix.of fun (x : n) (a : Fin 2) => if x = p a then (1 : ℂ) else 0)ᵀ * A *
      (Matrix.of fun (x : n) (a : Fin 2) => if x = p a then (1 : ℂ) else 0) =
    Matrix.of fun a b => A (p a) (p b) := by
  ext a b
  simp [Matrix.mul_apply, ite_mul]

omit [Fintype n] in
/-- For distinct indices, the two coordinate projections add up to the diagonal indicator of
`{p 0, p 1}`. -/
private lemma probedEntry_proj (p : Fin 2 → n) (hp : p 0 ≠ p 1) :
    (Matrix.of fun (x : n) (a : Fin 2) => if x = p a then (1 : ℂ) else 0) *
      (Matrix.of fun (x : n) (a : Fin 2) => if x = p a then (1 : ℂ) else 0)ᵀ =
    Matrix.diagonal fun x => if x = p 0 ∨ x = p 1 then (1 : ℂ) else 0 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    Matrix.diagonal_apply]
  by_cases h0 : x = p 0 <;> by_cases h1 : x = p 1 <;> by_cases h2 : y = p 0 <;>
    by_cases h3 : y = p 1 <;> simp_all [eq_comm]

/-- The Woodbury step for a rank-two perturbation: if `A` and `1 - cF` are invertible, `F` the
compression of `A⁻¹`, then the compression of `(A - c P Pᵀ)⁻¹` is `(1 - cF)⁻¹ F`. -/
private lemma probedEntry_woodbury (A : Matrix n n ℂ) (P : Matrix n (Fin 2) ℂ) (c : ℂ)
    (hA : IsUnit A.det) (hK : IsUnit (1 - c • (Pᵀ * A⁻¹ * P)).det) :
    Pᵀ * (A - c • (P * Pᵀ))⁻¹ * P = (1 - c • (Pᵀ * A⁻¹ * P))⁻¹ * (Pᵀ * A⁻¹ * P) := by
  have hdet : (A - c • (P * Pᵀ)).det = A.det * (1 - c • (Pᵀ * A⁻¹ * P)).det := by
    have h := Matrix.det_add_mul (A := A) P (-c • Pᵀ) hA
    rw [show A - c • (P * Pᵀ) = A + P * (-c • Pᵀ) by
      rw [Matrix.mul_smul, neg_smul, sub_eq_add_neg]]
    rw [h, Matrix.smul_mul, Matrix.smul_mul, neg_smul, ← sub_eq_add_neg]
  have hB : IsUnit (A - c • (P * Pᵀ)).det := by rw [hdet]; exact hA.mul hK
  set G := (A - c • (P * Pᵀ))⁻¹ with hG
  have hBG : (A - c • (P * Pᵀ)) * G = 1 := Matrix.mul_nonsing_inv _ hB
  have hAG : A * G = 1 + c • (P * Pᵀ * G) := by
    rw [Matrix.sub_mul, Matrix.smul_mul] at hBG
    rw [← hBG]; abel
  have hG' : G = A⁻¹ + c • (A⁻¹ * P * (Pᵀ * G)) := by
    have h1 : A⁻¹ * (A * G) = G := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]
    calc G = A⁻¹ * (A * G) := h1.symm
      _ = A⁻¹ + c • (A⁻¹ * P * (Pᵀ * G)) := by
        rw [hAG, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, Matrix.mul_assoc _ Pᵀ G]
  set F := Pᵀ * A⁻¹ * P with hF
  set X := Pᵀ * G * P with hX
  have hXF : (1 - c • F) * X = F := by
    have : X = F + c • (F * X) := by
      conv_lhs => rw [hX, hG']
      simp only [hF, hX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sub_eq_iff_eq_add]
    exact this
  calc X = (1 - c • F)⁻¹ * ((1 - c • F) * X) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hK, Matrix.one_mul]
    _ = _ := by rw [hXF]

end Compression

/-! ### The probe determinant -/

/-- The `2 × 2` block of the inverse of the pencil is Hermitian. -/
private lemma probedEntry_pairBlock_isHermitian (M E : ℝ) {N : ℕ} [NeZero N] (x y : Site N)
    (ω : Site N → ℝ) : (pairBlock M E x y ω).IsHermitian := by
  have h : (pencil M E ω).IsHermitian :=
    (hamiltonian_isHermitian M ω).sub
      (Matrix.isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  exact h.inv.submatrix ![x, y]

/-- For a Hermitian `2 × 2` block and real `γ`, `1 - iγF` is invertible, since its determinant has
modulus at least one. -/
private lemma probedEntry_det_ne {F : Matrix (Fin 2) (Fin 2) ℂ} (hF : F.IsHermitian) (γ : ℝ) :
    (1 - (Complex.I * γ) • F).det ≠ 0 := by
  have h00 : (F 0 0).im = 0 := Complex.conj_eq_iff_im.1 (hF.apply 0 0)
  have h11 : (F 1 1).im = 0 := Complex.conj_eq_iff_im.1 (hF.apply 1 1)
  have h10 : F 1 0 = starRingEnd ℂ (F 0 1) := (hF.apply 1 0).symm
  set a := (F 0 0).re with ha
  set d := (F 1 1).re with hd
  set p := (F 0 1).re with hp
  set q := (F 0 1).im with hq
  have hdet : (1 - (Complex.I * γ) • F).det =
      ((1 - γ ^ 2 * (a * d - (p ^ 2 + q ^ 2)) : ℝ) : ℂ) -
        ((γ * (a + d) : ℝ) : ℂ) * Complex.I := by
    rw [Matrix.det_fin_two]
    apply Complex.ext <;>
      simp [Matrix.sub_apply, Matrix.smul_apply, h10, h00, h11, ← ha, ← hd, ← hp, ← hq,
        -Complex.ofReal_pow] <;> ring
  have hsq : ‖(1 - (Complex.I * γ) • F).det‖ ^ 2 =
      (1 - γ ^ 2 * (a * d - (p ^ 2 + q ^ 2))) ^ 2 + (γ * (a + d)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hdet]
    simp [-Complex.ofReal_pow]
    ring
  have hid : (1 - γ ^ 2 * (a * d - (p ^ 2 + q ^ 2))) ^ 2 + (γ * (a + d)) ^ 2 =
      1 + (γ * a) ^ 2 + (γ * d) ^ 2 + 2 * (γ * p) ^ 2 + 2 * (γ * q) ^ 2 +
        (γ ^ 2 * (a * d - (p ^ 2 + q ^ 2))) ^ 2 := by ring
  have h1 : 1 ≤ ‖(1 - (Complex.I * γ) • F).det‖ := by
    refine (one_le_sq_iff₀ (norm_nonneg _)).1 ?_
    rw [hsq, hid]
    nlinarith [sq_nonneg (γ * a), sq_nonneg (γ * d), sq_nonneg (γ * p), sq_nonneg (γ * q),
      sq_nonneg (γ ^ 2 * (a * d - (p ^ 2 + q ^ 2)))]
  intro h0
  rw [h0, norm_zero] at h1
  exact absurd h1 (by norm_num)

/-! ### The determinant identity -/

/-- The determinant identity of §46.2: almost surely the probed entry
`2iγ F_{ij} / det(1 - iγF)` is the scattering entry `S^γ_{ij}` of the physical torus. -/
theorem probedEntry_eq (M E γ : ℝ) (hM : 0 < M) (hγ : 0 ≤ γ) (N : ℕ) [NeZero N]
    (i j : Site N) (hij : i ≠ j) :
    ∀ᵐ ω ∂noiseLaw N, probedEntry M E γ i j ω =
      scatMatrix (torusHam N fun x => ω x / Real.sqrt M) (probeVec i j γ) E 0 i j := by
  filter_upwards [ae_isUnit_det_pencil (l := N) hM E] with ω hA
  set P : Matrix (Site N) (Fin 2) ℂ :=
    Matrix.of fun x a => if x = ![i, j] a then (1 : ℂ) else 0 with hP
  have hp : (![i, j] : Fin 2 → Site N) 0 ≠ ![i, j] 1 := by simpa using hij
  have hPP : P * Pᵀ = Matrix.diagonal fun x => if x = i ∨ x = j then (1 : ℂ) else 0 := by
    exact probedEntry_proj ![i, j] hp
  have hre : ∀ x y : Site N, (((hopping N x y).re : ℝ) : ℂ) = hopping N x y := fun x y => by
    have him : (hopping N x y).im = 0 := by
      simp only [hopping, Matrix.of_apply, Complex.add_im, apply_ite Complex.im, Complex.one_im,
        Complex.zero_im, ite_self, add_zero]
    exact Complex.ext (by simp) (by simp [him])
  have harg : scatArg (torusHam N fun x => ω x / Real.sqrt M) (probeVec i j γ) E 0 =
      pencil M E ω - (Complex.I * γ) • (P * Pᵀ) := by
    rw [hPP]
    ext x y
    by_cases hxy : x = y
    · subst hxy
      by_cases hx : x = i ∨ x = j
      · simp [scatArg, pencil, hamiltonian, torusHam, probeVec, hre, hx]
      · simp [scatArg, pencil, hamiltonian, torusHam, probeVec, hre, hx]
    · simp [scatArg, pencil, hamiltonian, torusHam, probeVec, hre, hxy]
  have hF : Pᵀ * (pencil M E ω)⁻¹ * P = pairBlock M E i j ω :=
    probedEntry_compress ![i, j] (pencil M E ω)⁻¹
  have hK : IsUnit (1 - (Complex.I * γ) • (Pᵀ * (pencil M E ω)⁻¹ * P)).det := by
    rw [hF, isUnit_iff_ne_zero]
    exact probedEntry_det_ne (probedEntry_pairBlock_isHermitian M E i j ω) γ
  have hW := probedEntry_woodbury (pencil M E ω) P (Complex.I * γ) hA hK
  rw [← harg, hF] at hW
  have h01 := congrFun (congrFun hW 0) 1
  rw [probedEntry_compress, probe_identity] at h01
  have hsq : ((Real.sqrt γ : ℝ) : ℂ) * ((Real.sqrt γ : ℝ) : ℂ) = γ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ]
  have hS : scatMatrix (torusHam N fun x => ω x / Real.sqrt M) (probeVec i j γ) E 0 i j =
      2 * Complex.I * γ *
        (scatArg (torusHam N fun x => ω x / Real.sqrt M) (probeVec i j γ) E 0)⁻¹ i j := by
    simp only [scatMatrix, scatResolvent_eq, Matrix.add_apply, Matrix.one_apply_ne hij,
      Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, probeVec, smul_eq_mul]
    simp only [true_or, or_true, ite_true, zero_add]
    generalize (scatArg (torusHam N fun x => ω x / Real.sqrt M) (probeVec i j γ) E 0)⁻¹ i j = g
    linear_combination (2 * Complex.I * g) * hsq
  have h01' : (scatArg (torusHam N fun x => ω x / Real.sqrt M) (probeVec i j γ) E 0)⁻¹ i j =
      pairBlock M E i j ω 0 1 / (1 - (Complex.I * γ) • pairBlock M E i j ω).det := h01
  rw [hS, h01', probedEntry]
  ring

end Anderson2D.Comparison
