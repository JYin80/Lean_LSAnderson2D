module

public import AndersonEdge.Restart.Scale

/-!
# The repeated-site identity

§23.2 [sub:warm-lift-2], the repeated-site term: the inverse of a pencil with a potential on the
representatives, the identity (23.8) [eq:G47] for `K' + cI`, and the change of the inverse under a
small change of the free kernel.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace AndersonEdge

/-- `R(K, W) = (I + KW)⁻¹K` of (23.8) [eq:G47], with `W = diag(w)`. -/
def repMat {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℂ) (w : ι → ℂ) : Matrix ι ι ℂ :=
  (1 + K * diagonal w)⁻¹ * K

/-- Before (23.8) [eq:G47]: for a potential supported on a set `S`, the inverse restricted to `S` is
exactly `R(K, W)` with `K` the restricted free inverse. -/
theorem repMat_restrict {l : ℕ} [NeZero l] {E : ℝ} {ζ : Site l → ℂ} (hζ : ∀ x, 0 < (ζ x).im)
    (S : Finset (Site l)) {Z : Site l → ℝ} (hZ : ∀ x ∉ S, Z x = 0) :
    IsUnit (1 + (Matrix.of fun x y : S => unitG E ζ 0 x y) *
        diagonal fun x : S => ((Z x : ℝ) : ℂ)).det ∧
      (Matrix.of fun x y : S => unitG E ζ Z x y) =
        repMat (Matrix.of fun x y : S => unitG E ζ 0 x y) fun x : S => ((Z x : ℝ) : ℂ) := by
  have hdet : ∀ V : Site l → ℝ, IsUnit (fieldPencil (respHam V) E 1 ζ).det := fun V =>
    isUnit_iff_ne_zero.2 (root_det_ne_zero (hopping_isHermitian.add
      (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (V x))))
      one_pos hζ)
  have hsub : fieldPencil (respHam Z) E 1 ζ - fieldPencil (respHam 0) E 1 ζ =
      diagonal fun x => ((Z x : ℝ) : ℂ) := by
    have h0 : (diagonal fun x : Site l => (((0 : Site l → ℝ) x : ℝ) : ℂ)) = 0 := by
      simp [diagonal_zero]
    unfold fieldPencil respHam
    rw [h0]
    abel
  -- the resolvent identity `G_Z = G - G diag(Z) G_Z`
  have hres : unitG E ζ Z =
      unitG E ζ 0 - unitG E ζ 0 * (diagonal fun x => ((Z x : ℝ) : ℂ)) * unitG E ζ Z := by
    unfold unitG
    rw [← hsub, Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ (hdet 0), Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv _ (hdet Z), Matrix.mul_one]
    abel
  have hK : (1 + (Matrix.of fun x y : S => unitG E ζ 0 x y) *
      diagonal fun x : S => ((Z x : ℝ) : ℂ)) * (Matrix.of fun x y : S => unitG E ζ Z x y) =
      Matrix.of fun x y : S => unitG E ζ 0 x y := by
    ext x y
    have h1 := congrFun (congrFun hres x.val) y.val
    rw [Matrix.sub_apply, Matrix.mul_apply] at h1
    have h2 : ∑ z : Site l, (unitG E ζ 0 * diagonal fun x => ((Z x : ℝ) : ℂ)) x.val z *
          unitG E ζ Z z y.val =
        ∑ z : S, unitG E ζ 0 x.val z.val * ((Z z.val : ℝ) : ℂ) * unitG E ζ Z z.val y.val := by
      simp only [mul_diagonal]
      rw [Finset.sum_coe_sort S fun z =>
        unitG E ζ 0 x.val z * ((Z z : ℝ) : ℂ) * unitG E ζ Z z y.val]
      refine (Finset.sum_subset (Finset.subset_univ S) fun z _ hz => ?_).symm
      rw [hZ z hz, Complex.ofReal_zero, mul_zero, zero_mul]
    rw [h2] at h1
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
    simp only [mul_diagonal, Matrix.of_apply]
    linear_combination h1
  have hu : IsUnit (1 + (Matrix.of fun x y : S => unitG E ζ 0 x y) *
      diagonal fun x : S => ((Z x : ℝ) : ℂ)).det := by
    refine isUnit_det_of_right_inverse (B := 1 - (Matrix.of fun x y : S => unitG E ζ Z x y) *
      diagonal fun x : S => ((Z x : ℝ) : ℂ)) ?_
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hK, add_sub_cancel_right]
  refine ⟨hu, ?_⟩
  unfold repMat
  conv_rhs => arg 2; rw [← hK]
  rw [nonsing_inv_mul_cancel_left _ _ hu]

/-- (23.8) [eq:G47]: with `D₀ = (I + cW)⁻¹` and `W₁ = WD₀`,
`R(K' + cI, W) = cD₀ + D₀R(K', W₁)D₀`, and the two inverses exist together. -/
theorem repMat_shift {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ} {w : ι → ℂ} {c : ℂ}
    (hc : ∀ i, 1 + c * w i ≠ 0) :
    (IsUnit (1 + (K + c • (1 : Matrix ι ι ℂ)) * diagonal w).det ↔
      IsUnit (1 + K * diagonal fun i => w i / (1 + c * w i)).det) ∧
    (IsUnit (1 + K * diagonal fun i => w i / (1 + c * w i)).det →
      repMat (K + c • (1 : Matrix ι ι ℂ)) w =
        c • diagonal (fun i => (1 + c * w i)⁻¹) +
          diagonal (fun i => (1 + c * w i)⁻¹) * repMat K (fun i => w i / (1 + c * w i)) *
            diagonal fun i => (1 + c * w i)⁻¹) := by
  have hCD : (diagonal fun i => 1 + c * w i) * (diagonal fun i => (1 + c * w i)⁻¹) =
      (1 : Matrix ι ι ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hc i))
  have hfac : 1 + (K + c • (1 : Matrix ι ι ℂ)) * diagonal w =
      (1 + K * diagonal fun i => w i / (1 + c * w i)) * diagonal fun i => 1 + c * w i := by
    have h1 : (diagonal fun i => w i / (1 + c * w i)) * (diagonal fun i => 1 + c * w i) =
        diagonal w := by
      rw [diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun i => div_mul_cancel₀ _ (hc i))
    have h2 : (diagonal fun i => 1 + c * w i) = 1 + c • diagonal w := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_add]
      exact congrArg diagonal (funext fun i => by rw [Pi.smul_apply, smul_eq_mul])
    rw [Matrix.add_mul 1, Matrix.one_mul, Matrix.mul_assoc, h1, h2, Matrix.add_mul,
      smul_mul_assoc, Matrix.one_mul]
    abel
  have hC : IsUnit (diagonal fun i => 1 + c * w i).det := by
    rw [det_diagonal]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => hc i)
  refine ⟨?_, fun hM => ?_⟩
  · rw [hfac, det_mul, IsUnit.mul_iff, and_iff_left hC]
  have hsum : K + c • (1 : Matrix ι ι ℂ) =
      (1 + K * diagonal fun i => w i / (1 + c * w i)) * (c • (1 : Matrix ι ι ℂ)) +
        K * diagonal fun i => (1 + c * w i)⁻¹ := by
    have h1 : c • (diagonal fun i => w i / (1 + c * w i)) +
        (diagonal fun i => (1 + c * w i)⁻¹) = 1 := by
      rw [← diagonal_smul, diagonal_add, ← diagonal_one]
      refine congrArg diagonal (funext fun i => ?_)
      have := hc i
      rw [Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [mul_smul_comm, Matrix.mul_one, smul_add, ← mul_smul_comm, add_assoc, ← Matrix.mul_add,
      h1, Matrix.mul_one, add_comm]
  have hinv : (diagonal fun i => 1 + c * w i)⁻¹ = diagonal fun i => (1 + c * w i)⁻¹ :=
    inv_eq_right_inv hCD
  have hmid : (1 + K * diagonal fun i => w i / (1 + c * w i))⁻¹ * (K + c • (1 : Matrix ι ι ℂ)) =
      c • (1 : Matrix ι ι ℂ) +
        repMat K (fun i => w i / (1 + c * w i)) * diagonal fun i => (1 + c * w i)⁻¹ := by
    conv_lhs => arg 2; rw [hsum]
    rw [Matrix.mul_add, nonsing_inv_mul_cancel_left _ _ hM, repMat, Matrix.mul_assoc]
  rw [repMat, hfac, Matrix.mul_inv_rev, hinv, Matrix.mul_assoc, hmid, Matrix.mul_add,
    mul_smul_comm, Matrix.mul_one, Matrix.mul_assoc]

section RowNorm

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A row of a matrix is at most its `∞ → ∞` norm. -/
private theorem repeat_row_le (M : Matrix ι ι ℂ) (i : ι) : ∑ j, ‖M i j‖ ≤ ‖M‖ := by
  rw [linfty_opNorm_def]
  have h := Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i)
  have h' := NNReal.coe_le_coe.2 h
  simpa only [NNReal.coe_sum, coe_nnNorm] using h'

/-- A bound of all rows bounds the `∞ → ∞` norm. -/
private theorem repeat_norm_le {M : Matrix ι ι ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ∑ j, ‖M i j‖ ≤ r) : ‖M‖ ≤ r := by
  rw [linfty_opNorm_def, ← Real.coe_toNNReal r hr, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr]
  simpa only [NNReal.coe_sum, coe_nnNorm] using h i

/-- The replacement of `K` by `K' + cI` after (23.8) [eq:G47]: if the rows of `R(K, W)` sum to at
most `A`, `|w| ≤ t` and the rows of `E₀` sum to at most `ε` with `2(1 + At)tε ≤ 1`, then the rows of
the change of `R` sum to at most `2(1 + At)²ε`. -/
theorem repMat_stable {ι : Type*} [Fintype ι] [DecidableEq ι] {K E₀ : Matrix ι ι ℂ} {w : ι → ℂ}
    {A t ε : ℝ} (hu : IsUnit (1 + K * diagonal w).det) (hA : ∀ i, ∑ j, ‖repMat K w i j‖ ≤ A)
    (hw : ∀ i, ‖w i‖ ≤ t) (hE : ∀ i, ∑ j, ‖E₀ i j‖ ≤ ε) (hs : 2 * (1 + A * t) * t * ε ≤ 1) :
    IsUnit (1 + (K + E₀) * diagonal w).det ∧
      ∀ i, ∑ j, ‖repMat (K + E₀) w i j - repMat K w i j‖ ≤ 2 * (1 + A * t) ^ 2 * ε := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨by rw [det_isEmpty]; exact isUnit_one, fun i => (h.false i).elim⟩
  obtain ⟨i₀⟩ := h
  have : Nonempty ι := ⟨i₀⟩
  have hA0 : 0 ≤ A := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hA i₀)
  have ht0 : 0 ≤ t := (norm_nonneg _).trans (hw i₀)
  have hε0 : 0 ≤ ε := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hE i₀)
  have hR : ‖repMat K w‖ ≤ A := repeat_norm_le hA0 hA
  have hE' : ‖E₀‖ ≤ ε := repeat_norm_le hε0 hE
  have hW : ‖diagonal w‖ ≤ t := by
    rw [linfty_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg ht0).2 hw
  have hMR : (1 + K * diagonal w) * repMat K w = K := by
    rw [repMat, mul_nonsing_inv_cancel_left _ _ hu]
  have hMV : (1 + K * diagonal w) * (1 - repMat K w * diagonal w) = 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hMR, add_sub_cancel_right]
  have hV : ‖1 - repMat K w * diagonal w‖ ≤ 1 + A * t := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    exact add_le_add_right ((norm_mul_le _ _).trans (mul_le_mul hR hW (norm_nonneg _) hA0)) 1
  have hU : ‖1 - diagonal w * repMat K w‖ ≤ 1 + A * t := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, mul_comm A]
    exact add_le_add_right ((norm_mul_le _ _).trans (mul_le_mul hW hR (norm_nonneg _) ht0)) 1
  have hP0 : 0 ≤ 1 + A * t := add_nonneg zero_le_one (mul_nonneg hA0 ht0)
  obtain ⟨X, hXdef⟩ : ∃ X, X = (1 - repMat K w * diagonal w) * E₀ * diagonal w := ⟨_, rfl⟩
  have hX : ‖X‖ ≤ 1 / 2 := by
    have h1 : ‖X‖ ≤ (1 + A * t) * ε * t := by
      rw [hXdef]
      exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hV hE' (norm_nonneg _) hP0)) hW (norm_nonneg _) (mul_nonneg hP0 hε0))
    linarith
  have hfac : 1 + (K + E₀) * diagonal w = (1 + K * diagonal w) * (1 + X) := by
    rw [hXdef, Matrix.mul_add (1 + K * diagonal w), Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hMV, Matrix.one_mul, Matrix.add_mul, add_assoc]
  have h1X : IsUnit (1 + X) := by
    have := isUnit_one_sub_of_norm_lt_one (x := -X) (by rw [norm_neg]; linarith)
    rwa [sub_neg_eq_add] at this
  have hN : IsUnit (1 + (K + E₀) * diagonal w).det := by
    rw [hfac, det_mul]
    exact hu.mul ((isUnit_iff_isUnit_det _).1 h1X)
  refine ⟨hN, fun i => ?_⟩
  -- the inverse of the perturbed pencil has norm at most `2 (1 + A t)`
  obtain ⟨V, hVdef⟩ : ∃ V, V = (1 + (K + E₀) * diagonal w)⁻¹ := ⟨_, rfl⟩
  have hVeq : V = (1 - repMat K w * diagonal w) - X * V := by
    have h1 : (1 + K * diagonal w) * ((1 + X) * V) = 1 := by
      rw [← Matrix.mul_assoc, ← hfac, hVdef, mul_nonsing_inv _ hN]
    have h2 : (1 + X) * V = 1 - repMat K w * diagonal w := by
      have h3 := congrArg ((1 + K * diagonal w)⁻¹ * ·) (h1.trans hMV.symm)
      simpa only [nonsing_inv_mul_cancel_left _ _ hu] using h3
    rw [Matrix.add_mul, Matrix.one_mul] at h2
    rw [← h2, add_sub_cancel_right]
  have hVn : ‖V‖ ≤ 2 * (1 + A * t) := by
    have h1 : ‖V‖ ≤ (1 + A * t) + 1 / 2 * ‖V‖ := by
      conv_lhs => rw [hVeq]
      exact (norm_sub_le _ _).trans (add_le_add hV
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hX (norm_nonneg _))))
    linarith
  have hdiff : repMat (K + E₀) w - repMat K w = V * E₀ * (1 - diagonal w * repMat K w) := by
    have h1 : (1 + (K + E₀) * diagonal w) * (repMat (K + E₀) w - repMat K w) =
        E₀ * (1 - diagonal w * repMat K w) := by
      have h2 : (1 + (K + E₀) * diagonal w) * repMat (K + E₀) w = K + E₀ := by
        rw [repMat, mul_nonsing_inv_cancel_left _ _ hN]
      have h3 : (1 + (K + E₀) * diagonal w) * repMat K w =
          K + E₀ * diagonal w * repMat K w := by
        rw [Matrix.add_mul K, ← add_assoc, Matrix.add_mul, hMR]
      rw [Matrix.mul_sub, h2, h3, Matrix.mul_sub E₀, Matrix.mul_one, ← Matrix.mul_assoc]
      abel
    rw [Matrix.mul_assoc, ← h1, hVdef, nonsing_inv_mul_cancel_left _ _ hN]
  have hD : ‖repMat (K + E₀) w - repMat K w‖ ≤ 2 * (1 + A * t) ^ 2 * ε := by
    rw [hdiff]
    calc _ ≤ 2 * (1 + A * t) * ε * (1 + A * t) :=
          (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
            (mul_le_mul hVn hE' (norm_nonneg _) (by positivity))) hU (norm_nonneg _)
            (mul_nonneg (by positivity) hε0))
      _ = _ := by ring
  exact (repeat_row_le (repMat (K + E₀) w - repMat K w) i).trans hD

end RowNorm

end AndersonEdge
