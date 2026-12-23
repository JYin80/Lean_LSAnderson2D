module

public import Anderson2D.Stage.StepBundle
public import Anderson2D.Evol.PassiveTools

/-!
# The deterministic layer of the passive diagonals

The passive matrices `C_ω = (L − iω)⁻¹` and `N_ω = Im C_ω = ω(L² + ω²)⁻¹` of §14.2 of Proposition 8
[wa:prop] for a Hermitian `L`, with every bound an explicit hypothesis:
* the spectral form of the diagonal entries of `N_ω` and of `C²`;
* the monotonicity of `p_{ω,x}/ω`, the bounds `p_{ω,x} ≤ ω` and `p_{ω,x} ≤ 1/(ωKc_x)`, the bound
  `p_{ω,x}/ω ≤ .85` from `(N_1²)_{xx} ≥ .2Kc_x`, and the interpolation at cost two between dyadic
  widths;
* the `2 → 4` bounds of `C_ω` and the fourth column norm of `C_ωe_x` by dyadic steps of
  `C_b − C_l = i(b − l)C_lC_b`;
* the discrete comparison of `F = max_x(p_{ω,x} + .01)` (eq-B9-9-354) with its closing numbers.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-! ### Matrices diagonal in a unitary basis -/

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A Hermitian matrix is `U diag(λ) U*` for a unitary `U` and real `λ`. -/
theorem passDiagBase_spec (R : Matrix n n ℂ) (hR : R.IsHermitian) :
    ∃ U : Matrix n n ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ ∃ lam : n → ℝ,
      R = U * diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
  refine ⟨(hR.eigenvectorUnitary : Matrix n n ℂ), ?_, ?_, hR.eigenvalues, ?_⟩
  · exact Unitary.coe_mul_star_self hR.eigenvectorUnitary
  · exact Unitary.coe_star_mul_self hR.eigenvectorUnitary
  · conv_lhs => rw [hR.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Function.comp_def]
    rfl

/-- The diagonal entries of `U diag(f) U*` are `Σ_k f_k |U_{xk}|²`. -/
theorem passDiagBase_diag_entry (U : Matrix n n ℂ) (f : n → ℂ) (x : n) :
    (U * diagonal f * Uᴴ) x x = ∑ k, f k * (((‖U x k‖ ^ 2 : ℝ)) : ℂ) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_diagonal, conjTranspose_apply, Complex.star_def, mul_right_comm, Complex.mul_conj']
  push_cast
  ring

/-- The rows of a unitary matrix have unit Euclidean norm. -/
theorem passDiagBase_row_norm (U : Matrix n n ℂ) (hU : U * Uᴴ = 1) (x : n) :
    ∑ k, ‖U x k‖ ^ 2 = 1 := by
  have h : ((∑ k, ‖U x k‖ ^ 2 : ℝ) : ℂ) = (U * Uᴴ) x x := by
    rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj']
  rw [hU, Matrix.one_apply_eq] at h
  exact_mod_cast h

/-- Products of matrices diagonal in the same unitary basis. -/
theorem passDiagBase_udiag_mul (U : Matrix n n ℂ) (hU' : Uᴴ * U = 1) (f g : n → ℂ) :
    (U * diagonal f * Uᴴ) * (U * diagonal g * Uᴴ) = U * diagonal (fun k => f k * g k) * Uᴴ := by
  calc (U * diagonal f * Uᴴ) * (U * diagonal g * Uᴴ)
      = U * diagonal f * (Uᴴ * U) * diagonal g * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal f * diagonal g) * Uᴴ := by
        rw [hU', Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [diagonal_mul_diagonal]

/-- The conjugate transpose of a matrix diagonal in a unitary basis. -/
theorem passDiagBase_udiag_conj (U : Matrix n n ℂ) (f : n → ℂ) :
    (U * diagonal f * Uᴴ)ᴴ = U * diagonal (fun k => star (f k)) * Uᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    Matrix.mul_assoc]
  rfl

/-- A scalar matrix is diagonal in every unitary basis. -/
theorem passDiagBase_udiag_const (U : Matrix n n ℂ) (hU : U * Uᴴ = 1) (z : ℂ) :
    z • (1 : Matrix n n ℂ) = U * diagonal (fun _ => z) * Uᴴ := by
  rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]

/-- Linear combinations of matrices diagonal in the same unitary basis. -/
theorem passDiagBase_udiag_sub (U : Matrix n n ℂ) (f g : n → ℂ) :
    U * diagonal f * Uᴴ - U * diagonal g * Uᴴ = U * diagonal (fun k => f k - g k) * Uᴴ := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Sums of matrices diagonal in the same unitary basis. -/
theorem passDiagBase_udiag_add (U : Matrix n n ℂ) (f g : n → ℂ) :
    U * diagonal f * Uᴴ + U * diagonal g * Uᴴ = U * diagonal (fun k => f k + g k) * Uᴴ := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

/-- Scalar multiples of a matrix diagonal in a unitary basis. -/
theorem passDiagBase_udiag_smul (U : Matrix n n ℂ) (c : ℂ) (f : n → ℂ) :
    c • (U * diagonal f * Uᴴ) = U * diagonal (fun k => c * f k) * Uᴴ := by
  have e : (fun k => c * f k) = c • f := rfl
  rw [e, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- The inverse of `R − z` for `R = U diag(λ) U*` and `λ_k ≠ z`: a right inverse in the same unitary
basis. -/
theorem passDiagBase_resolvent_mul (R U : Matrix n n ℂ) (lam : n → ℝ) (hU : U * Uᴴ = 1)
    (hU' : Uᴴ * U = 1) (hR : R = U * diagonal (fun k => (lam k : ℂ)) * Uᴴ) (z : ℂ)
    (hz : ∀ k, (lam k : ℂ) - z ≠ 0) :
    (R - z • (1 : Matrix n n ℂ)) * (U * diagonal (fun k => ((lam k : ℂ) - z)⁻¹) * Uᴴ) = 1 := by
  rw [hR, passDiagBase_udiag_const U hU z, passDiagBase_udiag_sub, passDiagBase_udiag_mul U hU']
  have : (fun k => ((lam k : ℂ) - z) * ((lam k : ℂ) - z)⁻¹) = fun _ => (1 : ℂ) :=
    funext fun k => mul_inv_cancel₀ (hz k)
  rw [this, diagonal_one, Matrix.mul_one, hU]

/-- `R − z` is invertible, with the explicit inverse. -/
theorem passDiagBase_resolvent (R U : Matrix n n ℂ) (lam : n → ℝ) (hU : U * Uᴴ = 1)
    (hU' : Uᴴ * U = 1) (hR : R = U * diagonal (fun k => (lam k : ℂ)) * Uᴴ) (z : ℂ)
    (hz : ∀ k, (lam k : ℂ) - z ≠ 0) :
    IsUnit (R - z • (1 : Matrix n n ℂ)).det ∧
      (R - z • (1 : Matrix n n ℂ))⁻¹ = U * diagonal (fun k => ((lam k : ℂ) - z)⁻¹) * Uᴴ := by
  have h := passDiagBase_resolvent_mul R U lam hU hU' hR z hz
  exact ⟨Matrix.isUnit_det_of_right_inverse h, Matrix.inv_eq_right_inv h⟩

end Spectral

/-! ### The passive matrices of a Hermitian `L` -/

section Passive

variable {l : ℕ} [NeZero l]

/-- For `λ` real and `w > 0`, `(λ − iw)⁻¹` has conjugate `(λ + iw)⁻¹`, and the scalar identities
`(2i)⁻¹((λ − iw)⁻¹ − (λ + iw)⁻¹) = w/(λ² + w²)` and `|λ − iw|⁻² = 1/(λ² + w²)`. -/
theorem passDiagBase_scalar (lam w : ℝ) (hw : 0 < w) :
    (2 * Complex.I)⁻¹ * (((lam : ℂ) - Complex.I * w)⁻¹ - star (((lam : ℂ) - Complex.I * w)⁻¹)) =
        ((w / (lam ^ 2 + w ^ 2) : ℝ) : ℂ) ∧
      star (((lam : ℂ) - Complex.I * w)⁻¹) * ((lam : ℂ) - Complex.I * w)⁻¹ =
        ((1 / (lam ^ 2 + w ^ 2) : ℝ) : ℂ) := by
  have hpos : 0 < lam ^ 2 + w ^ 2 := by positivity
  have h1 : (lam : ℂ) - Complex.I * w ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    exact hw.ne' (by simpa using this)
  have h2 : (lam : ℂ) + Complex.I * w ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    exact hw.ne' (by simpa using this)
  have hst : star (((lam : ℂ) - Complex.I * w)⁻¹) = ((lam : ℂ) + Complex.I * w)⁻¹ := by
    rw [star_inv₀, Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]
    ring_nf
  have hq : ((lam : ℂ) - Complex.I * w) * ((lam : ℂ) + Complex.I * w) =
      ((lam ^ 2 + w ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hqne : ((lam ^ 2 + w ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [hst]
  have hb : ((lam : ℂ) + Complex.I * w) - ((lam : ℂ) - Complex.I * w) = 2 * Complex.I * w := by
    ring
  constructor
  · rw [inv_sub_inv h1 h2, hb, hq]
    push_cast at hqne ⊢
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp
  · rw [← mul_inv, mul_comm, hq]
    push_cast
    rw [one_div]

/-- The spectral form of the passive matrices: for a Hermitian `R` and `C = (R − i)⁻¹`, in a
unitary basis diagonalizing `R` with eigenvalues `λ_k`, for every `w > 0` one has
`C_w = U diag((λ_k − iw)⁻¹) U*`,
`N_w = U diag(w/(λ_k² + w²)) U*` and the Ward identity `N_w = w C_w* C_w`. -/
theorem passDiagBase_passive (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) :
    ∃ (U : Matrix (Site l) (Site l) ℂ) (lam : Site l → ℝ), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      C = U * diagonal (fun k => ((lam k : ℂ) - Complex.I)⁻¹) * Uᴴ ∧
      C⁻¹ = R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) ∧
      ∀ w : ℝ, 0 < w →
        passiveC C w = U * diagonal (fun k => ((lam k : ℂ) - Complex.I * w)⁻¹) * Uᴴ ∧
        passiveN C w = U * diagonal (fun k => ((w / (lam k ^ 2 + w ^ 2) : ℝ) : ℂ)) * Uᴴ ∧
        passiveN C w = (w : ℂ) • ((passiveC C w)ᴴ * passiveC C w) ∧
        passiveN C w = (w : ℂ) • (passiveC C w * (passiveC C w)ᴴ) := by
  obtain ⟨U, hU, hU', lam, hRU⟩ := passDiagBase_spec R hR
  have hne : ∀ (z : ℂ), z.im ≠ 0 → ∀ k, (lam k : ℂ) - z ≠ 0 := by
    intro z hz k h
    apply hz
    have := congrArg Complex.im h
    simpa using this
  obtain ⟨hdet, hinv⟩ := passDiagBase_resolvent R U lam hU hU' hRU Complex.I
    (hne _ (by simp))
  have hCi : C⁻¹ = R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [hC, Matrix.nonsing_inv_nonsing_inv _ hdet]
  refine ⟨U, lam, hU, hU', by rw [hC, hinv], hCi, fun w hw => ?_⟩
  have hCw : passiveC C w = U * diagonal (fun k => ((lam k : ℂ) - Complex.I * w)⁻¹) * Uᴴ := by
    have e : C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
        R - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) := by
      rw [hCi, sub_sub, ← add_smul]
      congr 2
      push_cast
      ring
    rw [passiveC, e]
    exact (passDiagBase_resolvent R U lam hU hU' hRU _ (hne _ (by simpa using hw.ne'))).2
  have hsc := fun k => passDiagBase_scalar (lam k) w hw
  have hN : passiveN C w = U * diagonal (fun k => ((w / (lam k ^ 2 + w ^ 2) : ℝ) : ℂ)) * Uᴴ := by
    rw [passiveN, hCw, passDiagBase_udiag_conj, passDiagBase_udiag_sub, passDiagBase_udiag_smul]
    congr 3
    funext k
    exact (hsc k).1
  refine ⟨hCw, hN, ?_, ?_⟩
  · rw [hN, hCw, passDiagBase_udiag_conj, passDiagBase_udiag_mul U hU', passDiagBase_udiag_smul]
    congr 3
    funext k
    rw [(hsc k).2]
    push_cast
    field_simp
  · rw [hN, hCw, passDiagBase_udiag_conj, passDiagBase_udiag_mul U hU', passDiagBase_udiag_smul]
    congr 3
    funext k
    have h2 : (((lam k : ℂ) - Complex.I * w)⁻¹) * star (((lam k : ℂ) - Complex.I * w)⁻¹) =
        ((1 / (lam k ^ 2 + w ^ 2) : ℝ) : ℂ) := by
      rw [mul_comm]
      exact (hsc k).2
    rw [h2]
    push_cast
    field_simp

/-- The real part of the diagonal entries of `U diag(f) U*` for real `f`. -/
theorem passDiagBase_diag_entry_re {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (f : n → ℝ) (x : n) :
    ((U * diagonal (fun k => (f k : ℂ)) * Uᴴ) x x).re = ∑ k, f k * ‖U x k‖ ^ 2 := by
  rw [passDiagBase_diag_entry, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- The scalar identity `Re (λ − i)⁻² = 1/(λ² + 1) − 2/(λ² + 1)²`. -/
theorem passDiagBase_re_inv_sq (lam : ℝ) :
    ((((lam : ℂ) - Complex.I)⁻¹) ^ 2).re = 1 / (lam ^ 2 + 1) - 2 * (1 / (lam ^ 2 + 1)) ^ 2 := by
  have hpos : 0 < lam ^ 2 + 1 := by positivity
  simp only [sq, Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  field_simp
  ring

/-- The diagonal entries of the passive matrices of a Hermitian `L` (§14.2): with the weights
`wt x k = |U_{xk}|²` of a unitary basis `U` diagonalizing `L` with eigenvalues `λ_k`, the weights
are nonnegative with sum one, `(N_w)_{xx} = Σ_k wt x k · w/(λ_k² + w²)` for every `w > 0`,
`(N_1²)_{xx} = Σ_k wt x k · (1/(λ_k² + 1))²`, `(N_w)_{xx} = w Σ_z |(C_w)_{zx}|²` (column) and
`(N_w)_{xx} = w Σ_z |(C_w)_{xz}|²` (row), and `Re (C²)_{xx} = Σ_k wt x k · Re (λ_k − i)⁻²`. -/
theorem passDiagBase_entries (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) :
    ∃ (lam : Site l → ℝ) (wt : Site l → Site l → ℝ), (∀ x k, 0 ≤ wt x k) ∧
      (∀ x, ∑ k, wt x k = 1) ∧
      (∀ w : ℝ, 0 < w → ∀ x, (passiveN C w x x).re = ∑ k, w / (lam k ^ 2 + w ^ 2) * wt x k) ∧
      (∀ x, ((passiveN C 1 * passiveN C 1) x x).re = ∑ k, (1 / (lam k ^ 2 + 1)) ^ 2 * wt x k) ∧
      (∀ w : ℝ, 0 < w → ∀ x, (passiveN C w x x).re = w * ∑ z, ‖passiveC C w z x‖ ^ 2) ∧
      (∀ w : ℝ, 0 < w → ∀ x, (passiveN C w x x).re = w * ∑ z, ‖passiveC C w x z‖ ^ 2) ∧
      (∀ x, ((C * C) x x).re =
        ∑ k, (1 / (lam k ^ 2 + 1) - 2 * (1 / (lam k ^ 2 + 1)) ^ 2) * wt x k) := by
  obtain ⟨U, lam, hU, hU', hCs, -, hw⟩ := passDiagBase_passive R hR C hC
  refine ⟨lam, fun x k => ‖U x k‖ ^ 2, fun x k => by positivity,
    fun x => passDiagBase_row_norm U hU x, fun w hwp x => ?_, fun x => ?_, fun w hwp x => ?_,
    fun w hwp x => ?_, fun x => ?_⟩
  · rw [(hw w hwp).2.1]
    exact passDiagBase_diag_entry_re U _ x
  · have e : passiveN C 1 * passiveN C 1 =
        U * diagonal (fun k => (((1 / (lam k ^ 2 + 1)) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      rw [(hw 1 one_pos).2.1, passDiagBase_udiag_mul U hU']
      congr 3
      funext k
      push_cast
      ring_nf
    rw [e]
    exact passDiagBase_diag_entry_re U (fun k => (1 / (lam k ^ 2 + 1)) ^ 2) x
  · rw [(hw w hwp).2.2.1]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, conjTranspose_apply,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  · rw [(hw w hwp).2.2.2]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, conjTranspose_apply,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  · have hCC : C * C = U * diagonal (fun k => (((lam k : ℂ) - Complex.I)⁻¹) ^ 2) * Uᴴ := by
      conv_lhs => rw [hCs]
      rw [passDiagBase_udiag_mul U hU']
      congr 3
      funext k
      rw [sq]
    rw [hCC, passDiagBase_diag_entry, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_mul_ofReal, passDiagBase_re_inv_sq]

end Passive

/-! ### The scalar bounds on the passive diagonals -/

section Scalar

variable {l : ℕ} [NeZero l]

/-- `(N_w)_{xx} ≥ 0` for `w > 0`. -/
theorem passDiagBase_nonneg (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) {w : ℝ} (hw : 0 < w)
    (x : Site l) : 0 ≤ (passiveN C w x x).re := by
  obtain ⟨lam, wt, h0, -, hN, -, -, -, -⟩ := passDiagBase_entries R hR C hC
  rw [hN w hw x]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg hw.le (by positivity)) (h0 x k)

/-- §14.2: `N_ω/ω` decreases in positive order, so `p_{ω,x}/ω` decreases in `ω`. -/
theorem passDiagBase_ratio_anti (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) {w w' : ℝ} (hw : 0 < w)
    (hww : w ≤ w') (x : Site l) :
    (passiveN C w' x x).re / w' ≤ (passiveN C w x x).re / w := by
  obtain ⟨lam, wt, h0, -, hN, -, -, -, -⟩ := passDiagBase_entries R hR C hC
  have hw' : 0 < w' := hw.trans_le hww
  rw [hN w hw x, hN w' hw' x, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_le_sum fun k _ => ?_
  have e : ∀ v : ℝ, 0 < v → v / (lam k ^ 2 + v ^ 2) * wt x k / v = wt x k / (lam k ^ 2 + v ^ 2) :=
    fun v hv => by
      have : 0 < lam k ^ 2 + v ^ 2 := by positivity
      field_simp
  rw [e w hw, e w' hw']
  exact div_le_div_of_nonneg_left (h0 x k) (by positivity) (by nlinarith)

/-- §14.2: `p_{ω,x} ≤ ω p_{1,x}` for `ω ≥ 1`, in the form `(N_ω)_{xx} ≤ ω (N_1)_{xx}`. -/
theorem passDiagBase_le_width (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) {w : ℝ} (hw : 1 ≤ w)
    (x : Site l) : (passiveN C w x x).re ≤ w * (passiveN C 1 x x).re := by
  have h := passDiagBase_ratio_anti R hR C hC one_pos hw x
  have hw0 : 0 < w := one_pos.trans_le hw
  rw [div_one, div_le_iff₀ hw0] at h
  linarith

/-- §14.2: `N_ω ⪯ I/ω`, in the form `(N_ω)_{xx} ≤ 1/ω`. -/
theorem passDiagBase_large (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) {w : ℝ} (hw : 0 < w)
    (x : Site l) : (passiveN C w x x).re ≤ 1 / w := by
  obtain ⟨lam, wt, h0, h1, hN, -, -, -, -⟩ := passDiagBase_entries R hR C hC
  rw [hN w hw x]
  calc ∑ k, w / (lam k ^ 2 + w ^ 2) * wt x k ≤ ∑ k, (1 / w) * wt x k := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (h0 x k)
        rw [div_le_div_iff₀ (by positivity) hw]
        nlinarith [sq_nonneg (lam k)]
    _ = 1 / w := by rw [← Finset.mul_sum, h1 x, mul_one]

/-- §14.2: with `(N_1²)_{xx} ≥ .2 (N_1)_{xx}`, one has `(N_2)_{xx}/2 ≤ .85 (N_1)_{xx}`, from
`N_2/2 = N_1(I + 3N_1)⁻¹ ⪯ N_1 − ¾N_1²`. -/
theorem passDiagBase_half (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (x : Site l)
    (h2 : 0.2 * (passiveN C 1 x x).re ≤ ((passiveN C 1 * passiveN C 1) x x).re) :
    (passiveN C 2 x x).re / 2 ≤ 0.85 * (passiveN C 1 x x).re := by
  obtain ⟨lam, wt, h0, h1, hN, hN2, -, -, -⟩ := passDiagBase_entries R hR C hC
  have hA : (passiveN C 1 x x).re = ∑ k, 1 / (lam k ^ 2 + 1) * wt x k := by
    rw [hN 1 one_pos x]
    simp only [one_pow]
  rw [hA, hN2 x] at h2
  rw [hA, hN 2 two_pos x, Finset.sum_div]
  have key : ∀ k, 2 / (lam k ^ 2 + 2 ^ 2) * wt x k / 2 ≤
      (1 / (lam k ^ 2 + 1) - 3 / 4 * (1 / (lam k ^ 2 + 1)) ^ 2) * wt x k := by
    intro k
    have hu : 1 ≤ lam k ^ 2 + 1 := by nlinarith [sq_nonneg (lam k)]
    have hu0 : 0 < lam k ^ 2 + 1 := by linarith
    have hv : 0 < lam k ^ 2 + 2 ^ 2 := by positivity
    have : 2 / (lam k ^ 2 + 2 ^ 2) / 2 ≤
        1 / (lam k ^ 2 + 1) - 3 / 4 * (1 / (lam k ^ 2 + 1)) ^ 2 := by
      rw [div_div, div_le_iff₀ (by positivity)]
      have e : (1 / (lam k ^ 2 + 1) - 3 / 4 * (1 / (lam k ^ 2 + 1)) ^ 2) =
          (lam k ^ 2 + 1 - 3 / 4) / (lam k ^ 2 + 1) ^ 2 := by
        field_simp
      rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (lam k), mul_nonneg (sq_nonneg (lam k)) (sq_nonneg (lam k))]
    calc 2 / (lam k ^ 2 + 2 ^ 2) * wt x k / 2 = 2 / (lam k ^ 2 + 2 ^ 2) / 2 * wt x k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (h0 x k)
  calc ∑ k, 2 / (lam k ^ 2 + 2 ^ 2) * wt x k / 2
      ≤ ∑ k, (1 / (lam k ^ 2 + 1) - 3 / 4 * (1 / (lam k ^ 2 + 1)) ^ 2) * wt x k :=
        Finset.sum_le_sum fun k _ => key k
    _ = (∑ k, 1 / (lam k ^ 2 + 1) * wt x k) -
          3 / 4 * ∑ k, (1 / (lam k ^ 2 + 1)) ^ 2 * wt x k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ _ := by linarith

/-- §14.2: `F(s')/ω(s') ≤ .86` for `F = max_x(p_{ω,x} + .01)` and `ω ≥ 2`, from `p_{1,x} = 1` and
`(N_1²)_{xx}/(Kc_x) ≥ .2`. -/
theorem passDiagBase_F_ratio (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (a : Site l → ℝ) (x : Site l)
    (ha : 0 < a x) (hp1 : (passiveN C 1 x x).re = a x)
    (h2 : 0.2 * a x ≤ ((passiveN C 1 * passiveN C 1) x x).re) {w : ℝ} (hw : 2 ≤ w) :
    ((passiveN C w x x).re / a x + 0.01) / w ≤ 0.86 := by
  have hw0 : 0 < w := by linarith
  have hh := passDiagBase_half R hR C hC x (by rw [hp1]; exact h2)
  have hanti := passDiagBase_ratio_anti R hR C hC two_pos hw x
  rw [hp1] at hh
  have h3 : (passiveN C w x x).re / a x ≤ 0.85 * w := by
    rw [div_le_iff₀ ha]
    have : (passiveN C w x x).re / w ≤ 0.85 * a x := hanti.trans hh
    rw [div_le_iff₀ hw0] at this
    nlinarith
  rw [div_le_iff₀ hw0]
  linarith

/-- §14.2: `p_{ω,x} ≤ ω` for `ω ≥ 1`, from `p_{1,x} = 1`. -/
theorem passDiagBase_p_le_width (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (a : Site l → ℝ) (x : Site l)
    (ha : 0 < a x) (hp1 : (passiveN C 1 x x).re = a x) {w : ℝ} (hw : 1 ≤ w) :
    (passiveN C w x x).re / a x ≤ w := by
  rw [div_le_iff₀ ha]
  have := passDiagBase_le_width R hR C hC hw x
  rw [hp1] at this
  linarith

/-- §14.2: `p_{ω,x} ≤ 1/(ω a_x)` for `a_x = Kc_x`, from `N_ω ⪯ I/ω`. -/
theorem passDiagBase_p_large (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (a : Site l → ℝ) (x : Site l)
    (ha : 0 < a x) {w : ℝ} (hw : 0 < w) :
    (passiveN C w x x).re / a x ≤ 1 / (w * a x) := by
  rw [div_le_div_iff₀ ha (by positivity)]
  have := passDiagBase_large R hR C hC hw x
  rw [le_div_iff₀ hw] at this
  nlinarith

/-- The interpolation of §14.2 between widths `ω₁ ≤ ω ≤ 2ω₁`:
`(N_ω)_{xx} ≤ 2(N_{ω₁})_{xx}`, the cost two. -/
theorem passDiagBase_interp (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) {w₁ w : ℝ} (h1 : 0 < w₁)
    (hle : w₁ ≤ w) (h2 : w ≤ 2 * w₁) (x : Site l) :
    (passiveN C w x x).re ≤ 2 * (passiveN C w₁ x x).re := by
  have hw : 0 < w := h1.trans_le hle
  have hanti := passDiagBase_ratio_anti R hR C hC h1 hle x
  have hnn := passDiagBase_nonneg R hR C hC h1 x
  rw [div_le_div_iff₀ hw h1] at hanti
  nlinarith

/-- The dyadic cover: a real `v` with `2^{e₀} ≤ v < 2^{e₁+1}` lies in `[2^e, 2^{e+1})` for some
integer `e₀ ≤ e ≤ e₁`. -/
theorem passDiagBase_dyadic_cover (e0 e1 : ℤ) {v : ℝ} (h0 : (2 : ℝ) ^ e0 ≤ v)
    (h1 : v < (2 : ℝ) ^ (e1 + 1)) :
    ∃ e : ℤ, e0 ≤ e ∧ e ≤ e1 ∧ (2 : ℝ) ^ e ≤ v ∧ v < (2 : ℝ) ^ (e + 1) := by
  have hv : 0 < v := (zpow_pos (by norm_num) e0).trans_le h0
  have hb : 1 < (2 : ℕ) := by norm_num
  refine ⟨Int.log 2 v, ?_, ?_, ?_, ?_⟩
  · have := (Int.zpow_le_iff_le_log hb hv).1 (by simpa using h0)
    exact this
  · by_contra hcon
    push Not at hcon
    have h2 : (2 : ℝ) ^ (e1 + 1) ≤ (2 : ℝ) ^ Int.log 2 v :=
      zpow_le_zpow_right₀ (by norm_num) hcon
    have h3 := Int.zpow_log_le_self (R := ℝ) hb hv
    simp only [Nat.cast_ofNat] at h3
    linarith
  · have h3 := Int.zpow_log_le_self (R := ℝ) hb hv
    simpa using h3
  · have h3 := Int.lt_zpow_succ_log_self (R := ℝ) hb v
    simpa using h3

/-- §14.2: the passive diagonal at every width `ω ≥ 1` from the dyadic grid. With `a_x = Kc_x`,
`p_{1,x} = 1`, a bound `p_{ω₁,x} ≤ P` at the widths `ω₁ = 1 + 2^e/β` for `e₀ ≤ e ≤ e₁`, `2^{e₀} ≤ β`
(so that below the grid `ω < 2`) and `1/(ω₂ a_x) ≤ Q` at the first width `ω₂ = 1 + 2^{e₁+1}/β`
beyond the grid, one has `p_{ω,x} ≤ max(2, 2P, Q)` at every real width `ω ≥ 1`. -/
theorem passDiagBase_all_widths (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (a : Site l → ℝ) (x : Site l)
    (ha : 0 < a x) (hp1 : (passiveN C 1 x x).re = a x) (β P Q : ℝ) (e0 e1 : ℤ) (hβ : 0 < β)
    (he0 : (2 : ℝ) ^ e0 ≤ β)
    (hgrid : ∀ e : ℤ, e0 ≤ e → e ≤ e1 → (passiveN C (1 + (2 : ℝ) ^ e / β) x x).re / a x ≤ P)
    (hQ : 1 / ((1 + (2 : ℝ) ^ (e1 + 1) / β) * a x) ≤ Q) {w : ℝ} (hw : 1 ≤ w) :
    (passiveN C w x x).re / a x ≤ max (max 2 (2 * P)) Q := by
  have hw0 : 0 < w := one_pos.trans_le hw
  have hpos : ∀ e : ℤ, 0 < (2 : ℝ) ^ e := fun e => zpow_pos (by norm_num) e
  set v : ℝ := (w - 1) * β with hv
  have hv0 : 0 ≤ v := mul_nonneg (by linarith) hβ.le
  have hwv : w = 1 + v / β := by
    rw [hv]
    field_simp
    ring
  rcases lt_or_ge v ((2 : ℝ) ^ e0) with hA | hA
  · -- below the grid: `ω < 2`
    have hw2 : w < 2 := by
      have : v / β < 1 := by
        rw [div_lt_one hβ]
        exact hA.trans_le he0
      linarith
    have := passDiagBase_p_le_width R hR C hC a x ha hp1 hw
    exact this.trans (hw2.le.trans ((le_max_left _ _).trans (le_max_left _ _)))
  rcases lt_or_ge v ((2 : ℝ) ^ (e1 + 1)) with hB | hB
  · -- inside the grid: interpolation between dyadic neighbours
    obtain ⟨e, he0', he1', hlo, hhi⟩ := passDiagBase_dyadic_cover e0 e1 hA hB
    set w₁ : ℝ := 1 + (2 : ℝ) ^ e / β with hw₁
    have hw₁0 : 0 < w₁ := by have := hpos e; positivity
    have hw₁w : w₁ ≤ w := by
      rw [hwv, hw₁]
      have : (2 : ℝ) ^ e / β ≤ v / β := div_le_div_of_nonneg_right hlo hβ.le
      linarith
    have hww₁ : w ≤ 2 * w₁ := by
      rw [hwv, hw₁]
      have h2e : (2 : ℝ) ^ (e + 1) = 2 * (2 : ℝ) ^ e := by
        rw [zpow_add_one₀ (by norm_num)]
        ring
      have : v / β ≤ 2 * (2 : ℝ) ^ e / β := by
        rw [← h2e]
        exact div_le_div_of_nonneg_right hhi.le hβ.le
      have h3 : 0 ≤ (2 : ℝ) ^ e / β := (div_pos (hpos e) hβ).le
      have h4 : 2 * (2 : ℝ) ^ e / β = 2 * ((2 : ℝ) ^ e / β) := by ring
      linarith
    have hi := passDiagBase_interp R hR C hC hw₁0 hw₁w hww₁ x
    have hP := hgrid e he0' he1'
    rw [← hw₁] at hP
    have : (passiveN C w x x).re / a x ≤ 2 * P := by
      rw [div_le_iff₀ ha]
      rw [div_le_iff₀ ha] at hP
      nlinarith
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  · -- beyond the grid: `N_ω ⪯ I/ω`
    set w₂ : ℝ := 1 + (2 : ℝ) ^ (e1 + 1) / β with hw₂
    have hw₂w : w₂ ≤ w := by
      rw [hwv, hw₂]
      have : (2 : ℝ) ^ (e1 + 1) / β ≤ v / β := div_le_div_of_nonneg_right hB hβ.le
      linarith
    have hw₂0 : 0 < w₂ := by have := hpos (e1 + 1); positivity
    have h1 := passDiagBase_p_large R hR C hC a x ha hw0
    have h2 : 1 / (w * a x) ≤ 1 / (w₂ * a x) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hw₂w ha.le)
    exact (h1.trans (h2.trans hQ)).trans (le_max_right _ _)

/-- §14.2: `Re (C²)_{xx} = (N_1)_{xx} − 2(N_1²)_{xx}`, from `C = (L − i)⁻¹`, `N_1 = (L² + 1)⁻¹`. -/
theorem passDiagBase_C_sq (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (x : Site l) :
    ((C * C) x x).re = (passiveN C 1 x x).re - 2 * ((passiveN C 1 * passiveN C 1) x x).re := by
  obtain ⟨lam, wt, h0, h1, hN, hN2, -, -, hCC⟩ := passDiagBase_entries R hR C hC
  rw [hCC x, hN 1 one_pos x, hN2 x, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [one_pow]
  ring

/-- §14.2: `(N_1²)_{xx}/(Kc_x) = (1 − Re(𝒬1)_x)/2 ≥ .2`: with `p_{1,x} = 1` and
`Re (C²)_{xx} ≤ .6 Kc_x` (that is `Re(𝒬1)_x ≤ .6`), `(N_1²)_{xx} ≥ .2 Kc_x`. -/
theorem passDiagBase_N1sq_lower (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (a : Site l → ℝ) (x : Site l)
    (hp1 : (passiveN C 1 x x).re = a x) (hQ : ((C * C) x x).re ≤ 0.6 * a x) :
    0.2 * a x ≤ ((passiveN C 1 * passiveN C 1) x x).re := by
  have := passDiagBase_C_sq R hR C hC x
  rw [hp1] at this
  linarith

end Scalar

/-! ### The discrete comparison -/

section Comparison

/-- The Riemann step of the comparison of §14.2: `(b − a)/(b√b) ≤ 2(1/√a − 1/√b)` for
`0 < a ≤ b`, the bound `∫_a^b ω^{−3/2} dω` of a left-end value. -/
theorem passDiagBase_riemann_basic {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / (b * Real.sqrt b) ≤ 2 * (1 / Real.sqrt a - 1 / Real.sqrt b) := by
  have hb : 0 < b := ha.trans_le hab
  have hα : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hβ : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hαβ : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  set α := Real.sqrt a with hαdef
  set β := Real.sqrt b with hβdef
  have ea : a = α ^ 2 := (Real.sq_sqrt ha.le).symm
  have eb : b = β ^ 2 := (Real.sq_sqrt hb.le).symm
  have e : 2 * (1 / α - 1 / β) = 2 * (β - α) / (α * β) := by field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [ea, eb]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (β - α)) hβ.le) (by positivity : 0 ≤ 2 * β + α)]

/-- One step of the Riemann comparison: widths `a ≤ b` with `b ≥ a + h(a − 1)` and `b ≤ e^H a`
(the dyadic shift `ω − 1` grows by `e^h`) give
`h(a − 1)/(a√a) ≤ 2e^{3H/2}(1/√a − 1/√b)`. -/
theorem passDiagBase_riemann_step {a b h H : ℝ} (ha : 1 ≤ a) (hh : 0 ≤ h)
    (hstep : a + h * (a - 1) ≤ b) (hup : b ≤ Real.exp H * a) :
    h * (a - 1) / (a * Real.sqrt a) ≤
      2 * Real.exp (3 * H / 2) * (1 / Real.sqrt a - 1 / Real.sqrt b) := by
  have ha0 : 0 < a := one_pos.trans_le ha
  have hab : a ≤ b := by nlinarith [mul_nonneg hh (sub_nonneg.2 ha)]
  have hb0 : 0 < b := ha0.trans_le hab
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hE : 0 < Real.exp (3 * H / 2) := Real.exp_pos _
  have h1 : h * (a - 1) / (a * Real.sqrt a) ≤ (b - a) / (a * Real.sqrt a) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  -- `b√b ≤ e^{3H/2} a√a`
  have h2 : b * Real.sqrt b ≤ Real.exp (3 * H / 2) * (a * Real.sqrt a) := by
    have hsq : (b * Real.sqrt b) ^ 2 ≤ (Real.exp (3 * H / 2) * (a * Real.sqrt a)) ^ 2 := by
      have e1 : (b * Real.sqrt b) ^ 2 = b ^ 3 := by
        rw [mul_pow, Real.sq_sqrt hb0.le]
        ring
      have e2 : (Real.exp (3 * H / 2) * (a * Real.sqrt a)) ^ 2 = Real.exp (3 * H) * a ^ 3 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt ha0.le, ← Real.exp_natCast_mul]
        push_cast
        ring_nf
      have e3 : Real.exp (3 * H) = Real.exp H ^ 3 := by
        rw [← Real.exp_natCast_mul]
        push_cast
        ring_nf
      rw [e1, e2, e3, ← mul_pow]
      exact pow_le_pow_left₀ hb0.le (by linarith) 3
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 hsq
  have h3 : (b - a) / (a * Real.sqrt a) ≤ Real.exp (3 * H / 2) * ((b - a) / (b * Real.sqrt b)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ b - a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 this]
  have h4 := passDiagBase_riemann_basic ha0 hab
  calc h * (a - 1) / (a * Real.sqrt a) ≤ (b - a) / (a * Real.sqrt a) := h1
    _ ≤ Real.exp (3 * H / 2) * ((b - a) / (b * Real.sqrt b)) := h3
    _ ≤ Real.exp (3 * H / 2) * (2 * (1 / Real.sqrt a - 1 / Real.sqrt b)) :=
        mul_le_mul_of_nonneg_left h4 hE.le
    _ = _ := by ring

/-- The Riemann sum of §14.2: for widths `ω_j ≥ 1` with `ω_{j+1} ≥ ω_j + h_j(ω_j − 1)` and
`ω_{j+1} ≤ e^H ω_j`, `Σ_{j<i} h_j(ω_j − 1)ω_j^{−3/2} ≤ 2e^{3H/2}(ω_0^{−1/2} − ω_i^{−1/2})`. -/
theorem passDiagBase_riemann (ω h : ℕ → ℝ) (H : ℝ) (hω : ∀ j, 1 ≤ ω j) (hh : ∀ j, 0 ≤ h j)
    (hstep : ∀ j, ω j + h j * (ω j - 1) ≤ ω (j + 1)) (hup : ∀ j, ω (j + 1) ≤ Real.exp H * ω j)
    (i : ℕ) :
    ∑ j ∈ Finset.range i, h j * (ω j - 1) / (ω j * Real.sqrt (ω j)) ≤
      2 * Real.exp (3 * H / 2) * (1 / Real.sqrt (ω 0) - 1 / Real.sqrt (ω i)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have := passDiagBase_riemann_step (hω i) (hh i) (hstep i) (hup i)
    nlinarith

/-- The closing of the provisional bound of §14.2 (eq-B9-9-354): a sequence `F_i` with
`F_i ≤ F_0 e^δ exp(Σ_{j<i} c_j √F_j)` for `i ≤ n`, drift coefficients `c_j ≥ 0` and
`(√(F_0e^δ)/2)Σ_{j<i} c_j ≤ θ < 1` satisfies `F_i ≤ F_0 e^δ/(1 − θ)²`. This is the integration of
the derivative of `D^{−1/2}`. -/
theorem passDiagBase_comparison (F c : ℕ → ℝ) (δ θ : ℝ) (n : ℕ) (hF0 : 0 ≤ F 0)
    (hc : ∀ j, 0 ≤ c j)
    (hF : ∀ i ≤ n, F i ≤ F 0 * Real.exp δ * Real.exp (∑ j ∈ Finset.range i, c j * Real.sqrt (F j)))
    (hθ : ∀ i ≤ n, Real.sqrt (F 0 * Real.exp δ) / 2 * ∑ j ∈ Finset.range i, c j ≤ θ)
    (hθ1 : θ < 1) (i : ℕ) (hi : i ≤ n) :
    F i ≤ F 0 * Real.exp δ / (1 - θ) ^ 2 := by
  set K : ℝ := F 0 * Real.exp δ with hK
  have hK0 : 0 ≤ K := mul_nonneg hF0 (Real.exp_pos _).le
  set κ : ℝ := Real.sqrt K with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hκsq : κ ^ 2 = K := Real.sq_sqrt hK0
  set S : ℕ → ℝ := fun i => ∑ j ∈ Finset.range i, c j * Real.sqrt (F j) with hS
  have hsqrt : ∀ i ≤ n, Real.sqrt (F i) ≤ κ * Real.exp (S i / 2) := by
    intro i hi
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, hκsq, ← Real.exp_natCast_mul]
    push_cast
    have : (2 : ℝ) * (S i / 2) = S i := by ring
    rw [this]
    exact hF i hi
  have key : ∀ i ≤ n, 1 - κ / 2 * ∑ j ∈ Finset.range i, c j ≤ Real.exp (-(S i / 2)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [hS]
    | succ i ih =>
      intro hi1
      have hi : i ≤ n := Nat.le_of_succ_le hi1
      have ih' := ih hi
      have hSsucc : S (i + 1) = S i + c i * Real.sqrt (F i) := by
        simp only [hS, Finset.sum_range_succ]
      have h1 : c i * Real.sqrt (F i) ≤ c i * (κ * Real.exp (S i / 2)) :=
        mul_le_mul_of_nonneg_left (hsqrt i hi) (hc i)
      have hu : 0 < Real.exp (-(S i / 2)) := Real.exp_pos _
      have h2 : Real.exp (-(S (i + 1) / 2)) =
          Real.exp (-(S i / 2)) * Real.exp (-(c i * Real.sqrt (F i) / 2)) := by
        rw [← Real.exp_add, hSsucc]
        congr 1
        ring
      have h3 : -(c i * Real.sqrt (F i) / 2) + 1 ≤ Real.exp (-(c i * Real.sqrt (F i) / 2)) :=
        Real.add_one_le_exp _
      have h4 : Real.exp (-(S i / 2)) * Real.exp (S i / 2) = 1 := by
        rw [← Real.exp_add]
        simp
      have h5 : Real.exp (-(S i / 2)) * (-(c i * Real.sqrt (F i) / 2) + 1) ≤
          Real.exp (-(S (i + 1) / 2)) := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left h3 hu.le
      have h6 : Real.exp (-(S i / 2)) * (c i * Real.sqrt (F i)) ≤
          Real.exp (-(S i / 2)) * (c i * (κ * Real.exp (S i / 2))) :=
        mul_le_mul_of_nonneg_left h1 hu.le
      have h7 : Real.exp (-(S i / 2)) * (c i * (κ * Real.exp (S i / 2))) = c i * κ := by
        calc _ = c i * κ * (Real.exp (-(S i / 2)) * Real.exp (S i / 2)) := by ring
          _ = c i * κ := by rw [h4, mul_one]
      rw [Finset.sum_range_succ]
      nlinarith
  have hu : 1 - θ ≤ Real.exp (-(S i / 2)) := by
    have := key i hi
    have h := hθ i hi
    linarith
  have hθ0 : 0 < 1 - θ := by linarith
  have hexp : Real.exp (S i) ≤ (1 / (1 - θ)) ^ 2 := by
    have e1 : Real.exp (S i) = (Real.exp (S i / 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      push_cast
      ring_nf
    have e2 : Real.exp (S i / 2) = (Real.exp (-(S i / 2)))⁻¹ := by
      rw [← Real.exp_neg, neg_neg]
    rw [e1, e2]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [one_div]
    exact inv_anti₀ hθ0 hu
  calc F i ≤ K * Real.exp (S i) := hF i hi
    _ ≤ K * (1 / (1 - θ)) ^ 2 := mul_le_mul_of_nonneg_left hexp hK0
    _ = K / (1 - θ) ^ 2 := by
        rw [div_pow, one_pow, mul_one_div]

/-- The closing of the provisional bound of §14.2 along the grid: for widths `ω_j ≥ 1` with
`ω_{j+1} ≥ ω_j + h_j(ω_j − 1)` and `ω_{j+1} ≤ e^H ω_j`, and `F_i ≤ F_0 e^δ exp(Σ_{j<i} c_j √F_j)`
with `c_j = h_j(ω_j − 1)ω_j^{−3/2}`, the condition `√(F_0e^δ/ω_0)·e^{3H/2} ≤ θ < 1` gives
`F_i ≤ F_0 e^δ/(1 − θ)²`. -/
theorem passDiagBase_close (ω h F : ℕ → ℝ) (H δ θ : ℝ) (n : ℕ) (hF0 : 0 ≤ F 0)
    (hω : ∀ j, 1 ≤ ω j) (hh : ∀ j, 0 ≤ h j)
    (hstep : ∀ j, ω j + h j * (ω j - 1) ≤ ω (j + 1)) (hup : ∀ j, ω (j + 1) ≤ Real.exp H * ω j)
    (hF : ∀ i ≤ n, F i ≤ F 0 * Real.exp δ * Real.exp (∑ j ∈ Finset.range i,
      h j * (ω j - 1) / (ω j * Real.sqrt (ω j)) * Real.sqrt (F j)))
    (hθ : Real.sqrt (F 0 * Real.exp δ / ω 0) * Real.exp (3 * H / 2) ≤ θ) (hθ1 : θ < 1)
    (i : ℕ) (hi : i ≤ n) : F i ≤ F 0 * Real.exp δ / (1 - θ) ^ 2 := by
  have hω0 : 0 < ω 0 := one_pos.trans_le (hω 0)
  refine passDiagBase_comparison F (fun j => h j * (ω j - 1) / (ω j * Real.sqrt (ω j))) δ θ n hF0
    (fun j => ?_) hF (fun k _ => ?_) hθ1 i hi
  · have : 0 < ω j * Real.sqrt (ω j) := by
      have := one_pos.trans_le (hω j)
      positivity
    exact div_nonneg (mul_nonneg (hh j) (by linarith [hω j])) this.le
  · have hr := passDiagBase_riemann ω h H hω hh hstep hup k
    have hs0 : 0 < Real.sqrt (ω 0) := Real.sqrt_pos.mpr hω0
    have hE : 0 < Real.exp (3 * H / 2) := Real.exp_pos _
    have hk : 0 ≤ 1 / Real.sqrt (ω k) := by positivity
    have hsum : ∑ j ∈ Finset.range k, h j * (ω j - 1) / (ω j * Real.sqrt (ω j)) ≤
        2 * Real.exp (3 * H / 2) / Real.sqrt (ω 0) := by
      refine hr.trans ?_
      have : 2 * Real.exp (3 * H / 2) * (1 / Real.sqrt (ω 0) - 1 / Real.sqrt (ω k)) ≤
          2 * Real.exp (3 * H / 2) * (1 / Real.sqrt (ω 0)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [mul_one_div] at this
      exact this
    have hq : Real.sqrt (F 0 * Real.exp δ / ω 0) = Real.sqrt (F 0 * Real.exp δ) / Real.sqrt (ω 0) :=
      Real.sqrt_div' _ hω0.le
    calc Real.sqrt (F 0 * Real.exp δ) / 2 *
          ∑ j ∈ Finset.range k, h j * (ω j - 1) / (ω j * Real.sqrt (ω j))
        ≤ Real.sqrt (F 0 * Real.exp δ) / 2 * (2 * Real.exp (3 * H / 2) / Real.sqrt (ω 0)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Real.sqrt (F 0 * Real.exp δ / ω 0) * Real.exp (3 * H / 2) := by
          rw [hq]
          field_simp
      _ ≤ θ := hθ

/-- The numerical closing of §14.2: with `F_0/ω_0 ≤ .86`, `0 ≤ δ ≤ .01` and the mesh `H ≤ 10⁻⁶`,
`F_i ≤ 220 F_0`. -/
theorem passDiagBase_close_numeric (ω h F : ℕ → ℝ) (H δ : ℝ) (n : ℕ) (hF0 : 0 ≤ F 0)
    (hω : ∀ j, 1 ≤ ω j) (hh : ∀ j, 0 ≤ h j)
    (hstep : ∀ j, ω j + h j * (ω j - 1) ≤ ω (j + 1)) (hup : ∀ j, ω (j + 1) ≤ Real.exp H * ω j)
    (hH0 : 0 ≤ H) (hH : H ≤ 1 / 1000000) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 100)
    (hρ : F 0 / ω 0 ≤ 0.86)
    (hF : ∀ i ≤ n, F i ≤ F 0 * Real.exp δ * Real.exp (∑ j ∈ Finset.range i,
      h j * (ω j - 1) / (ω j * Real.sqrt (ω j)) * Real.sqrt (F j)))
    (i : ℕ) (hi : i ≤ n) : F i ≤ 220 * F 0 := by
  have hω0 : 0 < ω 0 := one_pos.trans_le (hω 0)
  have hθ : Real.sqrt (F 0 * Real.exp δ / ω 0) * Real.exp (3 * H / 2) ≤ 0.9322 := by
    have hX : F 0 * Real.exp δ / ω 0 ≤ 0.86 * Real.exp δ := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hρ (Real.exp_pos _).le
    have hexp : Real.exp (δ + 3 * H) ≤ 1 / (1 - (δ + 3 * H)) := by
      exact Real.exp_bound_div_one_sub_of_interval (add_nonneg hδ0 (by linarith)) (by linarith)
    have hnum : 0.86 * (1 / (1 - (δ + 3 * H))) ≤ 0.9322 ^ 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    have hsq : (Real.sqrt (F 0 * Real.exp δ / ω 0) * Real.exp (3 * H / 2)) ^ 2 ≤ 0.9322 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
      push_cast
      have e : (2 : ℝ) * (3 * H / 2) = 3 * H := by ring
      rw [e]
      calc F 0 * Real.exp δ / ω 0 * Real.exp (3 * H) ≤ 0.86 * Real.exp δ * Real.exp (3 * H) :=
            mul_le_mul_of_nonneg_right hX (Real.exp_pos _).le
        _ = 0.86 * Real.exp (δ + 3 * H) := by rw [mul_assoc, ← Real.exp_add]
        _ ≤ 0.86 * (1 / (1 - (δ + 3 * H))) := mul_le_mul_of_nonneg_left hexp (by norm_num)
        _ ≤ 0.9322 ^ 2 := hnum
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)).1 hsq
  have h := passDiagBase_close ω h F H δ 0.9322 n hF0 hω hh hstep hup hF hθ (by norm_num) i hi
  refine h.trans ?_
  have he : Real.exp δ ≤ 1 / (1 - δ) := by
    exact Real.exp_bound_div_one_sub_of_interval hδ0 (by linarith)
  rw [div_le_iff₀ (by norm_num)]
  calc F 0 * Real.exp δ ≤ F 0 * (1 / (1 - δ)) := mul_le_mul_of_nonneg_left he hF0
    _ ≤ F 0 * (1 / (1 - 1 / 100)) := by
        refine mul_le_mul_of_nonneg_left ?_ hF0
        gcongr
    _ ≤ 220 * F 0 * (1 - 0.9322) ^ 2 := by norm_num; nlinarith

end Comparison

/-! ### The weighted norms `‖·‖_{4,c}` and `‖·‖_{2,c}` -/

section WNorm

variable {l : ℕ} [NeZero l]

/-- `1 ≤ 4` in `ℝ≥0∞`, for the `ℓ⁴` norm. -/
private theorem passDiagBase_fact_four : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩

attribute [local instance] passDiagBase_fact_four

/-- `‖v‖_{2,c}² = Σ_a |v_a|²`, the Euclidean norm. -/
theorem passDiagBase_w2_sq (c : Site l → ℝ) (v : Site l → ℂ) :
    wNorm 2 c v ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  unfold wNorm
  have e : ∀ a, c a ^ (1 - (2 : ℝ) / 2) * ‖v a‖ ^ (2 : ℝ) = ‖v a‖ ^ 2 := fun a => by
    norm_num
  simp only [e]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun a _ => by positivity)]
  norm_num

/-- `‖v‖_{4,c}⁴ = Σ_a |v_a|⁴/c_a`. -/
theorem passDiagBase_w4_pow (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    wNorm 4 c v ^ 4 = ∑ a, ‖v a‖ ^ 4 / c a := by
  unfold wNorm
  have e : ∀ a, c a ^ (1 - (4 : ℝ) / 2) * ‖v a‖ ^ (4 : ℝ) = ‖v a‖ ^ 4 / c a := fun a => by
    rw [show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one,
      show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  simp only [e]
  have hS : 0 ≤ ∑ a, ‖v a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

/-- The weighted norms are nonnegative for positive weights. -/
theorem passDiagBase_wNorm_nonneg (p : ℝ) (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (v : Site l → ℂ) : 0 ≤ wNorm p c v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `‖v‖_{4,c}` is the `ℓ⁴` norm of the vector `c^{−1/4}v`. -/
theorem passDiagBase_w4_eq_norm (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    wNorm 4 c v =
      ‖(WithLp.toLp 4 (fun a => (((c a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * v a)) :
        PiLp 4 fun _ : Site l => ℂ)‖ := by
  rw [PiLp.norm_eq_sum (by norm_num)]
  have h4 : (4 : ENNReal).toReal = 4 := by norm_num
  simp only [h4]
  unfold wNorm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hc a).le _),
    Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
  norm_num

/-- Minkowski's inequality for `‖·‖_{4,c}`. -/
theorem passDiagBase_w4_add (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (u v : Site l → ℂ) :
    wNorm 4 c (u + v) ≤ wNorm 4 c u + wNorm 4 c v := by
  rw [passDiagBase_w4_eq_norm c hc, passDiagBase_w4_eq_norm c hc, passDiagBase_w4_eq_norm c hc]
  have e : (WithLp.toLp 4 (fun a => (((c a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (u + v) a)) :
        PiLp 4 fun _ : Site l => ℂ) =
      WithLp.toLp 4 (fun a => (((c a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u a)) +
        WithLp.toLp 4 (fun a => (((c a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * v a)) := by
    ext a
    simp [mul_add]
  rw [e]
  exact norm_add_le _ _

/-- Homogeneity of `‖·‖_{4,c}`. -/
theorem passDiagBase_w4_smul (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (t : ℂ) (v : Site l → ℂ) :
    wNorm 4 c (t • v) = ‖t‖ * wNorm 4 c v := by
  rw [passDiagBase_w4_eq_norm c hc, passDiagBase_w4_eq_norm c hc]
  have e : (WithLp.toLp 4 (fun a => (((c a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (t • v) a)) :
        PiLp 4 fun _ : Site l => ℂ) =
      t • WithLp.toLp 4 (fun a => (((c a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * v a)) := by
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul]
    ring
  rw [e, norm_smul]

/-- A pointwise bound `|u_a|² ≤ M² c_a` gives `‖u‖_{4,c}² ≤ M ‖u‖_{2,c}`: Hölder with the supremum
norm `‖u‖_{∞,c}`. -/
theorem passDiagBase_w4_holder (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (u : Site l → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ a, ‖u a‖ ^ 2 ≤ M ^ 2 * c a) :
    wNorm 4 c u ^ 2 ≤ M * wNorm 2 c u := by
  have h2 := passDiagBase_w2_sq c u
  have h4 := passDiagBase_w4_pow c hc u
  have hn4 := passDiagBase_wNorm_nonneg 4 c hc u
  have hn2 := passDiagBase_wNorm_nonneg 2 c hc u
  have hsum : wNorm 4 c u ^ 4 ≤ M ^ 2 * wNorm 2 c u ^ 2 := by
    rw [h4, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [div_le_iff₀ (hc a)]
    calc ‖u a‖ ^ 4 = ‖u a‖ ^ 2 * ‖u a‖ ^ 2 := by ring
      _ ≤ M ^ 2 * c a * ‖u a‖ ^ 2 := mul_le_mul_of_nonneg_right (h a) (sq_nonneg _)
      _ = M ^ 2 * ‖u a‖ ^ 2 * c a := by ring
  have : (wNorm 4 c u ^ 2) ^ 2 ≤ (M * wNorm 2 c u) ^ 2 := by
    calc (wNorm 4 c u ^ 2) ^ 2 = wNorm 4 c u ^ 4 := by ring
      _ ≤ M ^ 2 * wNorm 2 c u ^ 2 := hsum
      _ = (M * wNorm 2 c u) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 this

end WNorm

/-! ### The Euclidean norm of matrices diagonal in a unitary basis -/

section L2

/-- A unitary matrix preserves the Euclidean norm. -/
theorem passDiagBase_unitary_norm {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU' : Uᴴ * U = 1) (y : n → ℂ) : ∑ a, ‖(U *ᵥ y) a‖ ^ 2 = ∑ a, ‖y a‖ ^ 2 := by
  have key : ∀ v : n → ℂ, ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
    intro v
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  have h : star (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = star y ⬝ᵥ y := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU',
      Matrix.one_mulVec]
  have h2 := key (U *ᵥ y)
  rw [h, ← key y] at h2
  exact_mod_cast h2

/-- A matrix `U diag(f) U*` with `|f_k| ≤ r` is an `ℓ²` contraction up to `r`. -/
theorem passDiagBase_udiag_l2 {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) (f : n → ℂ) {r : ℝ} (hf : ∀ k, ‖f k‖ ≤ r)
    (v : n → ℂ) :
    ∑ a, ‖((U * diagonal f * Uᴴ) *ᵥ v) a‖ ^ 2 ≤ r ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
  have e : (U * diagonal f * Uᴴ) *ᵥ v = U *ᵥ (diagonal f *ᵥ (Uᴴ *ᵥ v)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [e, passDiagBase_unitary_norm U hU']
  have h1 : ∑ a, ‖(diagonal f *ᵥ (Uᴴ *ᵥ v)) a‖ ^ 2 ≤ ∑ a, r ^ 2 * ‖(Uᴴ *ᵥ v) a‖ ^ 2 := by
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf a) 2) (sq_nonneg _)
  have hUH : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hU
  rw [← Finset.mul_sum, passDiagBase_unitary_norm Uᴴ hUH] at h1
  exact h1

/-- `|λ − iw|² = λ² + w²`. -/
theorem passDiagBase_norm_sq (lam w : ℝ) :
    ‖(lam : ℂ) - Complex.I * (w : ℂ)‖ ^ 2 = lam ^ 2 + w ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

variable {l : ℕ} [NeZero l]

/-- `C_w = (L − iw)⁻¹ = CΘ` for `w ≥ 1`, where `Θ = (L − i)(L − iw)⁻¹` is an `ℓ²` contraction (the
spectral factorization through `C` of §14.2). -/
theorem passDiagBase_theta (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) {w : ℝ} (hw : 1 ≤ w) :
    ∃ Θ : Matrix (Site l) (Site l) ℂ, (∀ v : Site l → ℂ, ∑ a, ‖(Θ *ᵥ v) a‖ ^ 2 ≤ ∑ a, ‖v a‖ ^ 2) ∧
      passiveC C w = C * Θ := by
  obtain ⟨U, lam, hU, hU', hCs, -, hw'⟩ := passDiagBase_passive R hR C hC
  have hw0 : 0 < w := one_pos.trans_le hw
  refine ⟨U * diagonal (fun k => ((lam k : ℂ) - Complex.I) / ((lam k : ℂ) - Complex.I * w)) * Uᴴ,
    fun v => ?_, ?_⟩
  · have := passDiagBase_udiag_l2 U hU hU' (fun k => ((lam k : ℂ) - Complex.I) /
      ((lam k : ℂ) - Complex.I * w)) (r := 1) (fun k => ?_) v
    · simpa using this
    · have h1 := passDiagBase_norm_sq (lam k) 1
      have h2 := passDiagBase_norm_sq (lam k) w
      simp only [Complex.ofReal_one, mul_one] at h1
      rw [norm_div, div_le_one (by
        refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
        have : ‖(lam k : ℂ) - Complex.I * w‖ ^ 2 = 0 := by rw [← h]; ring
        rw [h2] at this
        nlinarith [sq_nonneg (lam k)])]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
      rw [h1, h2]
      nlinarith
  · rw [(hw' w hw0).1, hCs, passDiagBase_udiag_mul U hU']
    congr 3
    funext k
    have hne : (lam k : ℂ) - Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
    rw [inv_mul_eq_div]
    field_simp

end L2

/-! ### The `2 → 4` bounds and the fourth column norm -/

section Fourth

variable {l : ℕ} [NeZero l]

/-- `‖u‖_{2,c} ≤ r‖v‖_{2,c}` from the corresponding bound of the squares. -/
theorem passDiagBase_w2_le (c : Site l → ℝ) (hc : ∀ a, 0 < c a) {u v : Site l → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (h : ∑ a, ‖u a‖ ^ 2 ≤ r ^ 2 * ∑ a, ‖v a‖ ^ 2) :
    wNorm 2 c u ≤ r * wNorm 2 c v := by
  have hu := passDiagBase_wNorm_nonneg 2 c hc u
  have hv := passDiagBase_wNorm_nonneg 2 c hc v
  have : wNorm 2 c u ^ 2 ≤ (r * wNorm 2 c v) ^ 2 := by
    rw [passDiagBase_w2_sq, mul_pow, passDiagBase_w2_sq]
    exact h
  exact (pow_le_pow_iff_left₀ hu (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 this

/-- §14.2, the `2 → 4` bound at width one carries to every width `ω ≥ 1` by the spectral
factorization through `C`: `‖C_ω‖_{2→4,c} ≤ A` whenever `‖C‖_{2→4,c} ≤ A`. -/
theorem passDiagBase_op24_one (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (c : Site l → ℝ)
    (hc : ∀ a, 0 < c a) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ v, wNorm 4 c (C *ᵥ v) ≤ A * wNorm 2 c v)
    {w : ℝ} (hw : 1 ≤ w) (v : Site l → ℂ) :
    wNorm 4 c (passiveC C w *ᵥ v) ≤ A * wNorm 2 c v := by
  obtain ⟨Θ, hΘ, hCΘ⟩ := passDiagBase_theta R hR C hC hw
  rw [hCΘ, ← Matrix.mulVec_mulVec]
  refine (hA _).trans (mul_le_mul_of_nonneg_left ?_ hA0)
  have := passDiagBase_w2_le c hc (u := Θ *ᵥ v) (v := v) (r := 1) zero_le_one
    (by rw [one_pow, one_mul]; exact hΘ v)
  rwa [one_mul] at this

/-- §14.2, the `2 → 4` bound from the diagonal: if `(N_ω)_{xx} ≤ P K c_x` for every `x`, then
`‖C_ω‖⁴_{2→4,c} ≤ K P ω^{−3}`, that is the interpolation of the Hilbert contraction `1/ω` with the
`2 → ∞, c` bound `√(KP/ω)`. -/
theorem passDiagBase_op24_two (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (c : Site l → ℝ)
    (hc : ∀ a, 0 < c a) (K P : ℝ) (hK : 0 ≤ K) (hP0 : 0 ≤ P) {w : ℝ} (hw : 0 < w)
    (hP : ∀ x, (passiveN C w x x).re ≤ P * (K * c x)) (v : Site l → ℂ) :
    wNorm 4 c (passiveC C w *ᵥ v) ^ 4 ≤ K * P / w ^ 3 * wNorm 2 c v ^ 4 := by
  obtain ⟨U, lam, hU, hU', hCs, -, hw'⟩ := passDiagBase_passive R hR C hC
  obtain ⟨-, -, -, -, -, -, -, hrow, -⟩ := passDiagBase_entries R hR C hC
  set u : Site l → ℂ := passiveC C w *ᵥ v with hu
  -- the Hilbert contraction
  have hu2 : wNorm 2 c u ≤ (1 / w) * wNorm 2 c v := by
    refine passDiagBase_w2_le c hc (by positivity) ?_
    rw [hu, (hw' w hw).1]
    refine passDiagBase_udiag_l2 U hU hU' _ (r := 1 / w) (fun k => ?_) v
    have h2 := passDiagBase_norm_sq (lam k) w
    rw [norm_inv, ← one_div]
    refine one_div_le_one_div_of_le hw ?_
    refine (pow_le_pow_iff_left₀ hw.le (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
    rw [h2]
    nlinarith [sq_nonneg (lam k)]
  -- the row bound
  have hpt : ∀ a, ‖u a‖ ^ 2 ≤ (K * P * wNorm 2 c v ^ 2 / w) * c a := by
    intro a
    have h1 : ‖u a‖ ≤ ∑ b, ‖passiveC C w a b‖ * ‖v b‖ := by
      rw [hu, Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul]
    have h2 : (∑ b, ‖passiveC C w a b‖ * ‖v b‖) ^ 2 ≤
        (∑ b, ‖passiveC C w a b‖ ^ 2) * ∑ b, ‖v b‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h3 : ∑ b, ‖passiveC C w a b‖ ^ 2 = (passiveN C w a a).re / w := by
      rw [hrow w hw a, mul_div_cancel_left₀ _ hw.ne']
    have h4 : (passiveN C w a a).re / w ≤ P * (K * c a) / w :=
      div_le_div_of_nonneg_right (hP a) hw.le
    calc ‖u a‖ ^ 2 ≤ (∑ b, ‖passiveC C w a b‖ * ‖v b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ b, ‖passiveC C w a b‖ ^ 2) * ∑ b, ‖v b‖ ^ 2 := h2
      _ ≤ (P * (K * c a) / w) * wNorm 2 c v ^ 2 := by
          rw [h3, passDiagBase_w2_sq]
          exact mul_le_mul_of_nonneg_right h4 (Finset.sum_nonneg fun b _ => sq_nonneg _)
      _ = (K * P * wNorm 2 c v ^ 2 / w) * c a := by ring
  set M : ℝ := Real.sqrt (K * P * wNorm 2 c v ^ 2 / w) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hMsq : M ^ 2 = K * P * wNorm 2 c v ^ 2 / w :=
    Real.sq_sqrt (by positivity)
  have hH := passDiagBase_w4_holder c hc u hM0 (fun a => by rw [hMsq]; exact hpt a)
  have hn2 := passDiagBase_wNorm_nonneg 2 c hc u
  have hn4 := passDiagBase_wNorm_nonneg 4 c hc u
  have h5 : wNorm 4 c u ^ 2 ≤ M * ((1 / w) * wNorm 2 c v) :=
    hH.trans (mul_le_mul_of_nonneg_left hu2 hM0)
  have h6 : (wNorm 4 c u ^ 2) ^ 2 ≤ (M * ((1 / w) * wNorm 2 c v)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h5 2
  calc wNorm 4 c u ^ 4 = (wNorm 4 c u ^ 2) ^ 2 := by ring
    _ ≤ (M * ((1 / w) * wNorm 2 c v)) ^ 2 := h6
    _ = M ^ 2 * ((1 / w) ^ 2 * wNorm 2 c v ^ 2) := by ring
    _ = K * P / w ^ 3 * wNorm 2 c v ^ 4 := by
        rw [hMsq]
        field_simp

/-- The resolvent identity `C_b − C_l = i(b − l)C_lC_b` of §14.2. -/
theorem passDiagBase_resolvent_id (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) {l' b : ℝ} (hl : 0 < l')
    (hb : 0 < b) :
    passiveC C b = passiveC C l' + (Complex.I * ((b - l' : ℝ) : ℂ)) •
      (passiveC C l' * passiveC C b) := by
  obtain ⟨U, lam, hU, hU', -, -, hw'⟩ := passDiagBase_passive R hR C hC
  rw [(hw' b hb).1, (hw' l' hl).1, passDiagBase_udiag_mul U hU', passDiagBase_udiag_smul,
    passDiagBase_udiag_add]
  congr 3
  funext k
  have hne : ∀ w : ℝ, w ≠ 0 → (lam k : ℂ) - Complex.I * w ≠ 0 := by
    intro w hw h
    have := congrArg Complex.im h
    exact hw (by simpa using this)
  have ha := hne l' hl.ne'
  have hd := hne b hb.ne'
  push_cast
  field_simp
  ring

/-- The column of a matrix is its action on the basis vector. -/
theorem passDiagBase_col_eq (M : Matrix (Site l) (Site l) ℂ) (x : Site l) :
    (fun z => M z x) = M *ᵥ Pi.single x 1 := by
  funext z
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The Ward identity for the columns of `C_ω`: `‖C_ω e_x‖²_{2} = (N_ω)_{xx}/ω`. -/
theorem passDiagBase_col_w2 (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (c : Site l → ℝ) {w : ℝ}
    (hw : 0 < w) (x : Site l) :
    wNorm 2 c (fun z => passiveC C w z x) ^ 2 = (passiveN C w x x).re / w := by
  obtain ⟨-, -, -, -, -, -, hcol, -, -⟩ := passDiagBase_entries R hR C hC
  rw [passDiagBase_w2_sq, hcol w hw x, mul_div_cancel_left₀ _ hw.ne']

/-- One dyadic step of the fourth column norm of §14.2: for `0 < l ≤ b`, if `‖C_l‖_{2→4,c} ≤ α`,
then `‖C_be_x‖_{4,c} ≤ ‖C_le_x‖_{4,c} + (b − l)α‖C_be_x‖_{2}`, by `C_b − C_l = i(b − l)C_lC_b`. -/
theorem passDiagBase_col_step (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (c : Site l → ℝ)
    (hc : ∀ a, 0 < c a) {l' b α : ℝ} (hl : 0 < l') (hlb : l' ≤ b)
    (hα : ∀ v, wNorm 4 c (passiveC C l' *ᵥ v) ≤ α * wNorm 2 c v) (x : Site l) :
    wNorm 4 c (fun z => passiveC C b z x) ≤ wNorm 4 c (fun z => passiveC C l' z x) +
      (b - l') * (α * wNorm 2 c (fun z => passiveC C b z x)) := by
  have hb : 0 < b := hl.trans_le hlb
  have hid := passDiagBase_resolvent_id R hR C hC hl hb
  have e : (fun z => passiveC C b z x) = (fun z => passiveC C l' z x) +
      (Complex.I * ((b - l' : ℝ) : ℂ)) • (passiveC C l' *ᵥ (fun z => passiveC C b z x)) := by
    rw [passDiagBase_col_eq, passDiagBase_col_eq]
    conv_lhs => rw [hid]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  have hnorm : ‖Complex.I * ((b - l' : ℝ) : ℂ)‖ = b - l' := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  calc wNorm 4 c (fun z => passiveC C b z x)
      = wNorm 4 c ((fun z => passiveC C l' z x) +
          (Complex.I * ((b - l' : ℝ) : ℂ)) • (passiveC C l' *ᵥ (fun z => passiveC C b z x))) := by
        rw [← e]
    _ ≤ wNorm 4 c (fun z => passiveC C l' z x) +
          wNorm 4 c ((Complex.I * ((b - l' : ℝ) : ℂ)) •
            (passiveC C l' *ᵥ (fun z => passiveC C b z x))) :=
        passDiagBase_w4_add c hc _ _
    _ = wNorm 4 c (fun z => passiveC C l' z x) +
          (b - l') * wNorm 4 c (passiveC C l' *ᵥ (fun z => passiveC C b z x)) := by
        rw [passDiagBase_w4_smul c hc, hnorm]
    _ ≤ _ := by
        gcongr
        exact hα _

/-- The dyadic summation of §14.2: `u 1 ≤ u₁` and a step `u b ≤ u 2^j + s₀ r^j` for
`b ∈ [2^j, 2^{j+1}]` with `0 ≤ r < 1` give `u ω ≤ u₁ + s₀/(1 − r)` for every `ω ≥ 1`. -/
theorem passDiagBase_dyadic_sum (u : ℝ → ℝ) (u₁ s₀ r : ℝ) (hs₀ : 0 ≤ s₀) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (h1 : u 1 ≤ u₁)
    (hrec : ∀ j : ℕ, ∀ b : ℝ, (2 : ℝ) ^ j ≤ b → b ≤ (2 : ℝ) ^ (j + 1) →
      u b ≤ u ((2 : ℝ) ^ j) + s₀ * r ^ j) (ω : ℝ) (hω : 1 ≤ ω) :
    u ω ≤ u₁ + s₀ / (1 - r) := by
  have hgeo : ∀ j : ℕ, ∑ i ∈ Finset.range j, r ^ i ≤ 1 / (1 - r) := by
    intro j
    have h1r : 0 < 1 - r := by linarith
    rw [geom_sum_eq hr1.ne, show (r ^ j - 1) / (r - 1) = (1 - r ^ j) / (1 - r) by
      rw [div_eq_div_iff (sub_ne_zero.2 hr1.ne) h1r.ne']
      ring]
    exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hr0 j]) h1r.le
  have key : ∀ j : ℕ, ∀ b : ℝ, 1 ≤ b → b ≤ (2 : ℝ) ^ j →
      u b ≤ u₁ + s₀ * ∑ i ∈ Finset.range j, r ^ i := by
    intro j
    induction j with
    | zero =>
      intro b hb1 hb2
      have : b = 1 := by simpa using le_antisymm hb2 hb1
      subst this
      simpa using h1
    | succ j ih =>
      intro b hb1 hb2
      rcases le_or_gt b ((2 : ℝ) ^ j) with h | h
      · refine (ih b hb1 h).trans ?_
        rw [Finset.sum_range_succ]
        have : 0 ≤ s₀ * r ^ j := mul_nonneg hs₀ (pow_nonneg hr0 j)
        linarith
      · have hj := ih ((2 : ℝ) ^ j) (one_le_pow₀ (by norm_num)) le_rfl
        have := hrec j b h.le hb2
        rw [Finset.sum_range_succ]
        linarith
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ω (by norm_num : (1 : ℝ) < 2)
  refine (key j ω hω hj.le).trans ?_
  have := hgeo j
  have h2 : s₀ * ∑ i ∈ Finset.range j, r ^ i ≤ s₀ * (1 / (1 - r)) :=
    mul_le_mul_of_nonneg_left this hs₀
  rw [mul_one_div] at h2
  linarith

/-- The fourth column bound of §14.2 by dyadic steps. At a site `x` with `a = Kc_x`,
`(N_ω)_{xx} ≤ P a` at every width `ω ≥ 1`, `‖C_{2^j}‖_{2→4,c} ≤ α_j` and a step cost
`2^jα_j√(P/2^j) ≤ s₀r^j` with `r < 1`, a width-one bound `‖C_1e_x‖_{4,c} ≤ A₁√a` gives
`‖C_ωe_x‖_{4,c} ≤ (A₁ + s₀/(1 − r))√a` for every width `ω ≥ 1`. -/
theorem passDiagBase_fourth (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (c : Site l → ℝ)
    (hc : ∀ a, 0 < c a) (x : Site l) (a P : ℝ) (ha : 0 < a) (hP0 : 0 ≤ P)
    (hP : ∀ w : ℝ, 1 ≤ w → (passiveN C w x x).re ≤ P * a) (α : ℕ → ℝ) (hα0 : ∀ j, 0 ≤ α j)
    (hα : ∀ (j : ℕ) (v : Site l → ℂ),
      wNorm 4 c (passiveC C ((2 : ℝ) ^ j) *ᵥ v) ≤ α j * wNorm 2 c v)
    (A₁ s₀ r : ℝ) (hs₀ : 0 ≤ s₀) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hs : ∀ j : ℕ, (2 : ℝ) ^ j * (α j * Real.sqrt (P / 2 ^ j)) ≤ s₀ * r ^ j)
    (hbase : wNorm 4 c (fun z => passiveC C 1 z x) ≤ A₁ * Real.sqrt a) {w : ℝ} (hw : 1 ≤ w) :
    wNorm 4 c (fun z => passiveC C w z x) ≤ (A₁ + s₀ / (1 - r)) * Real.sqrt a := by
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have := passDiagBase_dyadic_sum (fun w => wNorm 4 c (fun z => passiveC C w z x))
    (A₁ * Real.sqrt a) (s₀ * Real.sqrt a) r (mul_nonneg hs₀ hsa) hr0 hr1 hbase ?_ w hw
  · refine this.trans (le_of_eq ?_)
    ring
  intro j b hlo hhi
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  have hb : 1 ≤ b := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hlo
  have hb0 : 0 < b := one_pos.trans_le hb
  have hstep := passDiagBase_col_step R hR C hC c hc hj hlo (hα j) x
  have hw2 : wNorm 2 c (fun z => passiveC C b z x) ≤ Real.sqrt (P * a / 2 ^ j) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [passDiagBase_col_w2 R hR C hC c hb0 x]
    calc (passiveN C b x x).re / b ≤ P * a / b := div_le_div_of_nonneg_right (hP b hb) hb0.le
      _ ≤ P * a / 2 ^ j := div_le_div_of_nonneg_left (mul_nonneg hP0 ha.le) hj hlo
  have hw20 := passDiagBase_wNorm_nonneg 2 c hc (fun z => passiveC C b z x)
  have hbl : b - 2 ^ j ≤ 2 ^ j := by
    have : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
    linarith
  have hbl0 : 0 ≤ b - 2 ^ j := by linarith
  have hsq : Real.sqrt (P * a / 2 ^ j) = Real.sqrt a * Real.sqrt (P / 2 ^ j) := by
    rw [show P * a / 2 ^ j = a * (P / 2 ^ j) by ring, Real.sqrt_mul ha.le]
  refine hstep.trans ?_
  have h1 : (b - 2 ^ j) * (α j * wNorm 2 c (fun z => passiveC C b z x)) ≤
      2 ^ j * (α j * (Real.sqrt a * Real.sqrt (P / 2 ^ j))) := by
    rw [← hsq]
    exact mul_le_mul hbl (mul_le_mul_of_nonneg_left hw2 (hα0 j))
      (mul_nonneg (hα0 j) hw20) hj.le
  have h2 : 2 ^ j * (α j * (Real.sqrt a * Real.sqrt (P / 2 ^ j))) =
      Real.sqrt a * (2 ^ j * (α j * Real.sqrt (P / 2 ^ j))) := by ring
  have h3 : Real.sqrt a * (2 ^ j * (α j * Real.sqrt (P / 2 ^ j))) ≤
      Real.sqrt a * (s₀ * r ^ j) := mul_le_mul_of_nonneg_left (hs j) hsa
  have h4 : s₀ * Real.sqrt a * r ^ j = Real.sqrt a * (s₀ * r ^ j) := by ring
  calc _ ≤ wNorm 4 c (fun z => passiveC C ((2 : ℝ) ^ j) z x) +
        2 ^ j * (α j * (Real.sqrt a * Real.sqrt (P / 2 ^ j))) := add_le_add_right h1 _
    _ ≤ _ := by rw [h2, h4]; exact add_le_add_right h3 _

/-- A positive `r` with `r^{10} = 1/2` (that is `2^{−1/10}`) is below `14/15`, so
`1/(1 − r) ≤ 15`. -/
theorem passDiagBase_root_ten {r : ℝ} (hr0 : 0 < r) (hr : r ^ 10 = 1 / 2) :
    r < 1 ∧ 1 / (1 - r) ≤ 15 := by
  have h14 : r ≤ 14 / 15 := by
    by_contra h
    push Not at h
    have : (14 / 15 : ℝ) ^ 10 < r ^ 10 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [hr] at this
    norm_num at this
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The fourth column bound of §14.2 with the weights `.2` on the width-one `2 → 4` bound `A` and
`.8` on the bound `√[4]{KP}ω^{−3/4}` from the diagonal: with `(N_ω)_{yy} ≤ PKc_y` at every site and
width, `‖C e_x‖_{4,c} ≤ A₁√(Kc_x)` and `r^{10} = 1/2`, one has
`‖C_ωe_x‖_{4,c} ≤ (A₁ + (AKP)^{1/5}√P/(1 − r))√(Kc_x)` for every width `ω ≥ 1`. -/
theorem passDiagBase_fourth_concrete (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (c : Site l → ℝ)
    (hc : ∀ a, 0 < c a) (K P A : ℝ) (hK : 0 ≤ K) (hP0 : 0 ≤ P) (hA0 : 0 ≤ A)
    (hP : ∀ w : ℝ, 1 ≤ w → ∀ y, (passiveN C w y y).re ≤ P * (K * c y))
    (hA : ∀ v, wNorm 4 c (C *ᵥ v) ≤ A * wNorm 2 c v) (r : ℝ) (hr0 : 0 < r) (hr : r ^ 10 = 1 / 2)
    (x : Site l) (hKx : 0 < K * c x) (A₁ : ℝ)
    (hbase : wNorm 4 c (fun z => passiveC C 1 z x) ≤ A₁ * Real.sqrt (K * c x)) {w : ℝ}
    (hw : 1 ≤ w) :
    wNorm 4 c (fun z => passiveC C w z x) ≤
      (A₁ + (A * K * P) ^ (1 / 5 : ℝ) * Real.sqrt P / (1 - r)) * Real.sqrt (K * c x) := by
  obtain ⟨hr1, -⟩ := passDiagBase_root_ten hr0 hr
  set κ : ℝ := (A * K * P) ^ (1 / 5 : ℝ) with hκ
  have hAKP : 0 ≤ A * K * P := mul_nonneg (mul_nonneg hA0 hK) hP0
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg hAKP _
  have hκ5 : κ ^ 5 = A * K * P := by
    rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul hAKP]
    norm_num
  have hr6 : 0 < r ^ 6 := by positivity
  have hα : ∀ (j : ℕ) (v : Site l → ℂ), wNorm 4 c (passiveC C ((2 : ℝ) ^ j) *ᵥ v) ≤
      (κ * (r ^ 6) ^ j) * wNorm 2 c v := by
    intro j v
    have hj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hj0 : (0 : ℝ) < 2 ^ j := by positivity
    set X := wNorm 4 c (passiveC C ((2 : ℝ) ^ j) *ᵥ v) with hX
    set W := wNorm 2 c v with hW
    have hX0 : 0 ≤ X := passDiagBase_wNorm_nonneg 4 c hc _
    have hW0 : 0 ≤ W := passDiagBase_wNorm_nonneg 2 c hc _
    have h1 : X ≤ A * W := passDiagBase_op24_one R hR C hC c hc hA0 hA hj v
    have h4 : X ^ 4 ≤ K * P / ((2 : ℝ) ^ j) ^ 3 * W ^ 4 :=
      passDiagBase_op24_two R hR C hC c hc K P hK hP0 hj0 (hP _ hj) v
    have h8 : 1 / ((2 : ℝ) ^ j) ^ 3 = ((r ^ 6) ^ j) ^ 5 := by
      have : ((2 : ℝ) ^ j) ^ 3 = (8 : ℝ) ^ j := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have h30 : (r ^ 6) ^ 5 = 1 / 8 := by
        rw [← pow_mul, show 6 * 5 = 10 * 3 by norm_num, pow_mul, hr]
        norm_num
      rw [this, ← pow_mul, mul_comm, pow_mul, h30, one_div, one_div, inv_pow]
    have h5 : X ^ 5 ≤ (κ * (r ^ 6) ^ j * W) ^ 5 := by
      calc X ^ 5 = X * X ^ 4 := by ring
        _ ≤ (A * W) * (K * P / ((2 : ℝ) ^ j) ^ 3 * W ^ 4) :=
            mul_le_mul h1 h4 (by positivity) (mul_nonneg hA0 hW0)
        _ = A * K * P * (1 / ((2 : ℝ) ^ j) ^ 3) * W ^ 5 := by ring
        _ = (κ * (r ^ 6) ^ j * W) ^ 5 := by rw [h8, mul_pow, mul_pow, hκ5]
    exact (pow_le_pow_iff_left₀ hX0 (by positivity) (by norm_num : (5 : ℕ) ≠ 0)).1 h5
  have hs : ∀ j : ℕ, (2 : ℝ) ^ j * ((κ * (r ^ 6) ^ j) * Real.sqrt (P / 2 ^ j)) ≤
      (κ * Real.sqrt P) * r ^ j := by
    intro j
    have h2 : (2 : ℝ) = ((r ^ 5)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul, show 5 * 2 = 10 by norm_num, hr]
      norm_num
    have hsq : Real.sqrt ((2 : ℝ) ^ j) = ((r ^ 5)⁻¹) ^ j := by
      conv_lhs => rw [h2, ← pow_mul, mul_comm, pow_mul]
      exact Real.sqrt_sq (by positivity)
    rw [Real.sqrt_div hP0, hsq]
    have h2j : (2 : ℝ) ^ j = ((r ^ 5)⁻¹) ^ j * ((r ^ 5)⁻¹) ^ j := by
      rw [← mul_pow]
      congr 1
      rw [← sq, ← h2]
    have hθpos : 0 < ((r ^ 5)⁻¹) ^ j := by positivity
    have e : ((r ^ 5)⁻¹) ^ j * (r ^ 6) ^ j = r ^ j := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [h2j]
    generalize ((r ^ 5)⁻¹) ^ j = θj at hθpos e ⊢
    refine le_of_eq ?_
    rw [← e]
    field_simp
  have key := passDiagBase_fourth R hR C hC c hc x (K * c x) P hKx hP0
    (fun w' hw' => hP w' hw' x) (fun j => κ * (r ^ 6) ^ j)
    (fun j => mul_nonneg hκ0 (by positivity)) hα A₁ (κ * Real.sqrt P) r
    (mul_nonneg hκ0 (Real.sqrt_nonneg _)) hr0.le hr1 hs hbase hw
  refine key.trans (le_of_eq ?_)
  ring

end Fourth

end Anderson2D.Stage
