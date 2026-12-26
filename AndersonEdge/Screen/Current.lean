module

public import AndersonEdge.Screen.Basic

/-!
# The two tests and the current

The absorbed power of the two tests of §51.1 [sub:screen-1], the squared entries of the scattering
matrix, the current across a cut, and the translations of the torus, §51.3 [sub:screen-3].
-/

@[expose] public section

open Matrix Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary

noncomputable section

namespace AndersonEdge.Screen

variable {N : ℕ} [NeZero N]

/-! ### The entries of the operator -/

/-- The steps of the torus are invariant under a translation. -/
private lemma current_hopping_shift (o x y : Site N) :
    Anderson2D.hopping N (x + o) (y + o) = Anderson2D.hopping N x y := by
  have h1 : ∀ d : Site N, y + o = x + o + d ↔ y = x + d := fun d => by
    rw [add_right_comm, add_left_inj]
  have h2 : ∀ d : Site N, y + o = x + o - d ↔ y = x - d := fun d => by
    rw [add_sub_right_comm, add_left_inj]
  simp only [Anderson2D.hopping, Matrix.of_apply, h1, h2]

/-- The steps of the torus are symmetric. -/
private lemma current_hopping_symm (x y : Site N) :
    Anderson2D.hopping N x y = Anderson2D.hopping N y x := by
  have h1 : ∀ d : Site N, x = y + d ↔ y = x - d := fun d => by
    rw [eq_sub_iff_add_eq, eq_comm]
  have h2 : ∀ d : Site N, x = y - d ↔ y = x + d := fun d => by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp only [Anderson2D.hopping, Matrix.of_apply, h1, h2]
  ring

/-- The entries of `A = H - E - i diag(a)`. -/
private lemma current_arg_apply (E : ℝ) (v a : Site N → ℝ) (x y : Site N) :
    scatArg (torusHam N v) a E 0 x y =
      Anderson2D.hopping N x y + if x = y then (v x : ℂ) - E - Complex.I * a x else 0 := by
  have hre : ((Anderson2D.hopping N x y).re : ℂ) = Anderson2D.hopping N x y := by
    simp only [Anderson2D.hopping, Matrix.of_apply]
    split_ifs <;> simp
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Complex.ofReal_add,
    Complex.ofReal_zero, mul_zero, zero_smul, Matrix.zero_apply, sub_zero, hre, smul_eq_mul]
  split_ifs <;> simp
  ring

/-- `A` is symmetric. -/
private lemma current_arg_transpose (E : ℝ) (v a : Site N → ℝ) :
    (scatArg (torusHam N v) a E 0)ᵀ = scatArg (torusHam N v) a E 0 := by
  ext x y
  rw [Matrix.transpose_apply, current_arg_apply, current_arg_apply, current_hopping_symm]
  by_cases h : x = y
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- `A` applied to a vector: the four neighbours and the diagonal. -/
private lemma current_mulVec (E : ℝ) (v a : Site N → ℝ) (s : Site N → ℂ) (x : Site N) :
    (scatArg (torusHam N v) a E 0 *ᵥ s) x =
      s (x + (1, 0)) + s (x - (1, 0)) + s (x + (0, 1)) + s (x - (0, 1)) +
        ((v x : ℂ) - E - Complex.I * a x) * s x := by
  simp only [Matrix.mulVec, dotProduct, current_arg_apply, Anderson2D.hopping, Matrix.of_apply,
    add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The equation of the source column, `A s = √a_{x₀} e_{x₀}`. -/
private lemma current_source {E : ℝ} {v a : Site N → ℝ} (x₀ x : Site N)
    (hu : IsUnit (scatArg (torusHam N v) a E 0).det) :
    (scatArg (torusHam N v) a E 0 *ᵥ srcCol E v a x₀) x =
      if x = x₀ then (Real.sqrt (a x₀) : ℂ) else 0 := by
  have e : (scatArg (torusHam N v) a E 0 *ᵥ srcCol E v a x₀) x = (Real.sqrt (a x₀) : ℂ) *
      (scatArg (torusHam N v) a E 0 * (scatArg (torusHam N v) a E 0)⁻¹) x x₀ := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct, srcCol, scatResolvent_eq]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e, Matrix.mul_nonsing_inv _ hu, Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-! ### Summation by parts -/

/-- Summation by parts over the two steps `±d`. -/
private lemma current_fold (χ : Site N → ℝ) (s : Site N → ℂ) (d : Site N) :
    (∑ x, χ x * (star (s x) * s (x + d)).im) + ∑ x, χ x * (star (s x) * s (x - d)).im =
      ∑ x, (χ x - χ (x + d)) * (star (s x) * s (x + d)).im := by
  have h : (∑ x, χ x * (star (s x) * s (x - d)).im) =
      ∑ x, -(χ (x + d) * (star (s x) * s (x + d)).im) := by
    refine (Fintype.sum_equiv (Equiv.addRight d) _ _ fun x => ?_).symm
    simp only [Equiv.coe_addRight, add_sub_cancel_right, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The equation of the source column tested against `χ s`: the power absorbed with the weight `χ`
is the current across `χ` minus the source term, §51.3 [sub:screen-3]. -/
private lemma current_identity {E : ℝ} {v a : Site N → ℝ} {x₀ : Site N}
    (hu : IsUnit (scatArg (torusHam N v) a E 0).det) (χ : Site N → ℝ) :
    (∑ y, χ y * (a y * ‖srcCol E v a x₀ y‖ ^ 2)) =
      bondCur (fun x => χ x - χ (x + (1, 0))) (fun x => χ x - χ (x + (0, 1)))
        (srcCol E v a x₀) -
      χ x₀ * (Real.sqrt (a x₀) * (star (srcCol E v a x₀ x₀)).im) := by
  set s := srcCol E v a x₀ with hs
  have h : ∀ x, a x * ‖s x‖ ^ 2 =
      (star (s x) * s (x + (1, 0))).im + (star (s x) * s (x - (1, 0))).im +
        (star (s x) * s (x + (0, 1))).im + (star (s x) * s (x - (0, 1))).im -
        if x = x₀ then Real.sqrt (a x₀) * (star (s x₀)).im else 0 := by
    intro x
    have e := congrArg (fun z => (star (s x) * z).im) (current_mulVec E v a s x)
    simp only [mul_add, Complex.add_im] at e
    have hd : (star (s x) * (((v x : ℂ) - E - Complex.I * a x) * s x)).im =
        -(a x * ‖s x‖ ^ 2) := by
      rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      simp [Complex.mul_im, -Complex.ofReal_pow]
    have hsrc : (star (s x) * (scatArg (torusHam N v) a E 0 *ᵥ s) x).im =
        if x = x₀ then Real.sqrt (a x₀) * (star (s x₀)).im else 0 := by
      rw [hs, current_source x₀ x hu, ← hs]
      split_ifs with hx
      · rw [hx, mul_comm, Complex.im_ofReal_mul]
      · rw [mul_zero, Complex.zero_im]
    rw [hsrc, hd] at e
    linarith
  simp only [h, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold bondCur
  rw [Finset.sum_add_distrib, ← current_fold χ s (1, 0), ← current_fold χ s (0, 1)]
  ring

/-! ### The two tests -/

/-- The total absorbed power is at most one, §51.1 [sub:screen-1]. -/
theorem absorbed_le_one (E : ℝ) (v : Site N → ℝ) {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x)
    (x₀ : Site N) : (∑ y, a y * ‖srcCol E v a x₀ y‖ ^ 2) ≤ 1 := by
  by_cases hu : IsUnit (scatArg (torusHam N v) a E 0).det
  · have h := current_identity (x₀ := x₀) hu (fun _ => (1 : ℝ))
    simp only [one_mul, sub_self] at h
    have h0 : bondCur (fun _ : Site N => (0 : ℝ)) (fun _ => 0) (srcCol E v a x₀) = 0 := by
      simp [bondCur]
    rw [h0, zero_sub] at h
    set s := srcCol E v a x₀
    have h1 : (∑ y, a y * ‖s y‖ ^ 2) ≤ Real.sqrt (a x₀) * ‖s x₀‖ := by
      rw [h, Complex.star_def, Complex.conj_im, mul_neg, neg_neg]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_im_le_norm _))
        (Real.sqrt_nonneg _)
    have h2 : (Real.sqrt (a x₀) * ‖s x₀‖) ^ 2 ≤ ∑ y, a y * ‖s y‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (ha x₀)]
      exact Finset.single_le_sum (f := fun y => a y * ‖s y‖ ^ 2)
        (fun y _ => mul_nonneg (ha y) (sq_nonneg _)) (Finset.mem_univ x₀)
    have ht : Real.sqrt (a x₀) * ‖s x₀‖ ≤ 1 := by
      by_contra hc
      nlinarith [h1, h2, mul_self_nonneg (Real.sqrt (a x₀) * ‖s x₀‖ - 1)]
    exact h1.trans ht
  · have h0 : ∀ y, srcCol E v a x₀ y = 0 := fun y => by
      simp [srcCol, scatResolvent_eq, Matrix.nonsing_inv_apply_not_isUnit _ hu]
    simp [h0]

/-- Off the diagonal the squared entries are four times the absorbed powers. -/
theorem entry_sq (E : ℝ) (v : Site N → ℝ) {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) {x₀ y : Site N}
    (h : y ≠ x₀) :
    ‖scatMatrix (torusHam N v) a E 0 y x₀‖ ^ 2 = 4 * (a y * ‖srcCol E v a x₀ y‖ ^ 2) := by
  have hS : scatMatrix (torusHam N v) a E 0 y x₀ =
      2 * Complex.I * ((Real.sqrt (a y) : ℝ) : ℂ) * srcCol E v a x₀ y := by
    simp only [scatMatrix, Matrix.add_apply, Matrix.one_apply_ne h, zero_add, Matrix.smul_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul, srcCol]
    ring
  rw [hS, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one, mul_pow, mul_pow, Real.sq_sqrt (ha y)]
  norm_num
  ring

/-- Two unit probes: the squared entry of the inverse is at most the power absorbed at the second
probe. -/
theorem probe_sq (E : ℝ) (v : Site N → ℝ) {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) {x₀ y₀ : Site N}
    (hx : 1 ≤ a x₀) (hy : 1 ≤ a y₀) :
    ‖scatResolvent (torusHam N v) a E 0 x₀ y₀‖ ^ 2 ≤ a y₀ * ‖srcCol E v a x₀ y₀‖ ^ 2 := by
  have hT : ((scatArg (torusHam N v) a E 0)⁻¹)ᵀ = (scatArg (torusHam N v) a E 0)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, current_arg_transpose]
  have hG : scatResolvent (torusHam N v) a E 0 x₀ y₀ =
      scatResolvent (torusHam N v) a E 0 y₀ x₀ := by
    rw [scatResolvent_eq]
    exact congrFun (congrFun hT y₀) x₀
  rw [hG, srcCol, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (ha x₀), ← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hy hx)

/-! ### The current -/

/-- The current across a cut `χ` which is zero at the source is the power absorbed with the weight
`χ`, §51.3 [sub:screen-3]. -/
theorem far_current {E : ℝ} {v a : Site N → ℝ} {x₀ : Site N}
    (hu : IsUnit (scatArg (torusHam N v) a E 0).det) {χ : Site N → ℝ} (hχ : χ x₀ = 0) :
    (∑ y, χ y * (a y * ‖srcCol E v a x₀ y‖ ^ 2)) =
      bondCur (fun x => χ x - χ (x + (1, 0))) (fun x => χ x - χ (x + (0, 1)))
        (srcCol E v a x₀) := by
  have h := current_identity (x₀ := x₀) hu χ
  rw [hχ, zero_mul, sub_zero] at h
  exact h

/-- A piece of a cut with weights at most one. -/
theorem bondCur_le {β₁ β₂ : Site N → ℝ} (h : ∀ x, |β₁ x| ≤ 1 ∧ |β₂ x| ≤ 1) (v : Site N → ℂ) :
    |bondCur β₁ β₂ v| ≤ 2 * vecSq v := by
  have hb : ∀ (β : ℝ) (z w : ℂ), |β| ≤ 1 →
      |β * (star z * w).im| ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
    intro β z w hβ
    rw [abs_mul]
    have h1 : |(star z * w).im| ≤ ‖z‖ * ‖w‖ := by
      refine (Complex.abs_im_le_norm _).trans_eq ?_
      rw [norm_mul, norm_star]
    have h2 : ‖z‖ * ‖w‖ ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hβ).trans (h1.trans h2)
  have hs : ∀ d : Site N, ∑ x, ‖v (x + d)‖ ^ 2 = vecSq v := fun d =>
    Equiv.sum_comp (Equiv.addRight d) fun x => ‖v x‖ ^ 2
  have key : ∀ x, |β₁ x * (star (v x) * v (x + (1, 0))).im +
        β₂ x * (star (v x) * v (x + (0, 1))).im| ≤
      (‖v x‖ ^ 2 + ‖v (x + (1, 0))‖ ^ 2) / 2 + (‖v x‖ ^ 2 + ‖v (x + (0, 1))‖ ^ 2) / 2 :=
    fun x => (abs_add_le _ _).trans (add_le_add (hb _ _ _ (h x).1) (hb _ _ _ (h x).2))
  unfold bondCur
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => key x).trans_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hs, hs]
  unfold vecSq
  ring

/-! ### Translations of the torus -/

/-- The Euclidean norm is invariant under a permutation of the sites. -/
private lemma current_vlen_comp (e : Equiv.Perm (Site N)) (x : Site N → ℂ) :
    Chart.vlen (x ∘ e) = Chart.vlen x :=
  congrArg Real.sqrt (Equiv.sum_comp e fun i => ‖x i‖ ^ 2)

/-- The operator bound is invariant under a simultaneous permutation of rows and columns. -/
private lemma current_opLe_submatrix (e : Equiv.Perm (Site N)) (M : Matrix (Site N) (Site N) ℂ)
    (R : ℝ) : Chart.OpLe (M.submatrix e e) R ↔ Chart.OpLe M R := by
  have h : ∀ x : Site N → ℂ,
      Chart.vlen (M.submatrix e e *ᵥ x) = Chart.vlen (M *ᵥ (x ∘ e.symm)) := fun x => by
    rw [Matrix.submatrix_mulVec_equiv]
    exact current_vlen_comp e _
  constructor
  · intro hM x
    have h1 : (x ∘ e) ∘ e.symm = x := by
      rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    have h2 := hM (x ∘ e)
    rwa [h, h1, current_vlen_comp] at h2
  · intro hM x
    rw [h, ← current_vlen_comp e.symm x]
    exact hM _

/-- Translation of the torus: the site `o` is moved to `0`. -/
theorem srcCol_shift (E : ℝ) (v a : Site N → ℝ) (x₀ o y : Site N) (β₁ β₂ : Site N → ℝ) (R : ℝ) :
    srcCol E (fun x => v (x + o)) (fun x => a (x + o)) (x₀ - o) y = srcCol E v a x₀ (y + o) ∧
      bondCur (fun x => β₁ (x + o)) (fun x => β₂ (x + o))
        (srcCol E (fun x => v (x + o)) (fun x => a (x + o)) (x₀ - o)) =
          bondCur β₁ β₂ (srcCol E v a x₀) ∧
      (HasCap E R (fun x => v (x + o)) (fun x => a (x + o)) ↔ HasCap E R v a) := by
  have hA : scatArg (torusHam N fun x => v (x + o)) (fun x => a (x + o)) E 0 =
      (scatArg (torusHam N v) a E 0).submatrix (Equiv.addRight o) (Equiv.addRight o) := by
    ext x z
    simp only [Matrix.submatrix_apply, Equiv.coe_addRight, current_arg_apply,
      current_hopping_shift, add_left_inj]
  have hG : scatResolvent (torusHam N fun x => v (x + o)) (fun x => a (x + o)) E 0 =
      (scatResolvent (torusHam N v) a E 0).submatrix (Equiv.addRight o) (Equiv.addRight o) := by
    rw [scatResolvent_eq, scatResolvent_eq, hA, Matrix.inv_submatrix_equiv]
  have hs : ∀ z, srcCol E (fun x => v (x + o)) (fun x => a (x + o)) (x₀ - o) z =
      srcCol E v a x₀ (z + o) := fun z => by
    simp only [srcCol, hG, Matrix.submatrix_apply, Equiv.coe_addRight, sub_add_cancel]
  refine ⟨hs y, ?_, ?_⟩
  · unfold bondCur
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (Equiv.sum_comp (Equiv.addRight o) fun x =>
      β₁ x * (star (srcCol E v a x₀ x) * srcCol E v a x₀ (x + (1, 0))).im +
        β₂ x * (star (srcCol E v a x₀ x) * srcCol E v a x₀ (x + (0, 1))).im)
    simp only [hs, Equiv.coe_addRight]
    rw [add_right_comm x ((1, 0) : Site N) o, add_right_comm x ((0, 1) : Site N) o]
  · unfold HasCap
    refine and_congr ?_ ?_
    · rw [hA, Matrix.det_submatrix_equiv_self]
    · rw [hG]
      exact current_opLe_submatrix _ _ _

end AndersonEdge.Screen
