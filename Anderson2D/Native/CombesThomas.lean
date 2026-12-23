module

public import Anderson2D.Native.ExposedWindow

/-!
# Combes–Thomas at height `a`

Two samples that agree on the windows `x + Box(R_c)` and `x′ + Box(R_c)` of two tori have columns
of the scattering matrix at height `a` that differ on the window by `O(a⁻²e^{−aR_c/16})` in `ℓ²`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open scoped ENNReal
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native Anderson2D.Comparison

noncomputable section

namespace Anderson2D.Native

section Norm

variable {ι : Type*} [Fintype ι]

/-- The `ℓ²` norm of a vector `f : ι → ℂ`. -/
def combesThomas_nrm (f : ι → ℂ) : ℝ := ‖(WithLp.toLp 2 f : EuclideanSpace ℂ ι)‖

/-- The square of the `ℓ²` norm is the sum of the squared moduli. -/
theorem combesThomas_nrm_sq (f : ι → ℂ) : combesThomas_nrm f ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  simp [combesThomas_nrm, EuclideanSpace.norm_sq_eq]

/-- The `ℓ²` norm is nonnegative. -/
theorem combesThomas_nrm_nonneg (f : ι → ℂ) : 0 ≤ combesThomas_nrm f := norm_nonneg _

/-- The triangle inequality for the `ℓ²` norm of a difference. -/
theorem combesThomas_nrm_sub_le (f g : ι → ℂ) :
    combesThomas_nrm (f - g) ≤ combesThomas_nrm f + combesThomas_nrm g := by
  unfold combesThomas_nrm
  rw [WithLp.toLp_sub]
  exact norm_sub_le _ _

/-- Entrywise comparison of two vectors compares their `ℓ²` norms. -/
theorem combesThomas_nrm_le_of_norm_le {f g : ι → ℂ} (h : ∀ i, ‖f i‖ ≤ ‖g i‖) :
    combesThomas_nrm f ≤ combesThomas_nrm g := by
  refine le_of_sq_le_sq ?_ (combesThomas_nrm_nonneg g)
  rw [combesThomas_nrm_sq, combesThomas_nrm_sq]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2

/-- The `ℓ²` norm of the negative of a vector. -/
theorem combesThomas_nrm_neg (f : ι → ℂ) : combesThomas_nrm (-f) = combesThomas_nrm f := by
  unfold combesThomas_nrm
  rw [WithLp.toLp_neg]
  exact norm_neg _

/-- Cauchy–Schwarz for the form `∑ conj (u i) * f i`. -/
theorem combesThomas_form_le (u f : ι → ℂ) :
    ‖∑ i, (starRingEnd ℂ) (u i) * f i‖ ≤ combesThomas_nrm u * combesThomas_nrm f := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 f)
  rw [PiLp.inner_apply] at h
  simpa [combesThomas_nrm, mul_comm] using h

end Norm

section Torus

variable {l : ℕ} [NeZero l]

/-- The sum of a vector over the four neighbours of a site of the torus. -/
def combesThomas_nbr (u : Site l → ℂ) (y : Site l) : ℂ :=
  u (y + (1, 0)) + u (y - (1, 0)) + u (y + (0, 1)) + u (y - (0, 1))

/-- The matrix `Ĥ − E − iD − ia` of the scattering matrix, written on vectors. -/
def combesThomas_op (v s : Site l → ℝ) (E a : ℝ) (u : Site l → ℂ) : Site l → ℂ :=
  fun y => combesThomas_nbr u y + (((v y : ℝ) : ℂ) - (E : ℂ) - I * (s y : ℂ) - I * (a : ℂ)) * u y

/-- The entries of `Ĥ = Adj + diag v` on the torus. -/
theorem combesThomas_torusHam_apply (v : Site l → ℝ) (x y : Site l) :
    torusHam l v x y = (if y = x + (1, 0) then 1 else 0) + (if y = x - (1, 0) then 1 else 0) +
      (if y = x + (0, 1) then 1 else 0) + (if y = x - (0, 1) then 1 else 0) +
      (if x = y then v x else 0) := by
  simp [torusHam, hopping, apply_ite Complex.re, Matrix.diagonal_apply]

omit [NeZero l] in
/-- The operator `Ĥ − E − iD − ia` is additive. -/
theorem combesThomas_op_sub (v s : Site l → ℝ) (E a : ℝ) (f g : Site l → ℂ) :
    combesThomas_op v s E a (f - g) = combesThomas_op v s E a f - combesThomas_op v s E a g := by
  funext y
  simp only [combesThomas_op, combesThomas_nbr, Pi.sub_apply]
  ring

/-- `Ĥ` applied to a vector: the four neighbours plus the potential term. -/
theorem combesThomas_ham_mulVec (v : Site l → ℝ) (u : Site l → ℂ) (y : Site l) :
    ∑ x, ((torusHam l v y x : ℝ) : ℂ) * u x = combesThomas_nbr u y + (v y : ℂ) * u y := by
  simp only [combesThomas_torusHam_apply, Complex.ofReal_add, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    combesThomas_nbr]

/-- The argument of the scattering resolvent applied to a vector, in coordinates. -/
theorem combesThomas_arg_mulVec (v s : Site l → ℝ) (E a : ℝ) (u : Site l → ℂ) :
    scatArg (torusHam l v) s E a *ᵥ u = combesThomas_op v s E a u := by
  ext y
  have h := combesThomas_ham_mulVec v u y
  simp only [scatArg, combesThomas_op, Matrix.mulVec, dotProduct, Matrix.sub_apply,
    Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, sub_mul,
    Finset.sum_sub_distrib, h]
  simp [ite_mul, Finset.sum_ite_eq]
  ring

/-- The hopping form `∑ conj (u y) u (y + e)` has the conjugate `∑ conj (u y) u (y − e)`. -/
theorem combesThomas_form_conj (u : Site l → ℂ) (e : Site l) :
    (starRingEnd ℂ) (∑ y, (starRingEnd ℂ) (u y) * u (y + e)) =
      ∑ y, (starRingEnd ℂ) (u y) * u (y - e) := by
  rw [map_sum]
  rw [← Equiv.sum_comp (Equiv.addRight (-e))]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [sub_eq_add_neg, mul_comm]

/-- The hopping form `∑ conj (u y) (Adj u) y` is real. -/
theorem combesThomas_nbr_form_im (u : Site l → ℂ) :
    (∑ y, (starRingEnd ℂ) (u y) * combesThomas_nbr u y).im = 0 := by
  have h : ∀ e : Site l, ((∑ y, (starRingEnd ℂ) (u y) * u (y + e)) +
      (∑ y, (starRingEnd ℂ) (u y) * u (y - e))).im = 0 := by
    intro e
    rw [← combesThomas_form_conj, Complex.add_im, Complex.conj_im]
    ring
  have h1 := h (1, 0)
  have h2 := h (0, 1)
  have hsplit : ∑ y, (starRingEnd ℂ) (u y) * combesThomas_nbr u y =
      ((∑ y, (starRingEnd ℂ) (u y) * u (y + (1, 0))) +
        (∑ y, (starRingEnd ℂ) (u y) * u (y - (1, 0)))) +
      ((∑ y, (starRingEnd ℂ) (u y) * u (y + (0, 1))) +
        (∑ y, (starRingEnd ℂ) (u y) * u (y - (0, 1)))) := by
    simp only [combesThomas_nbr, mul_add, Finset.sum_add_distrib]
    ring
  rw [hsplit, Complex.add_im, h1, h2]
  simp

/-- The matrix `Ĥ − E − iD − ia` raises the norm by at least the height:
`a ‖u‖ ≤ ‖(Ĥ − E − iD − ia) u‖`. -/
theorem combesThomas_op_lower (v s : Site l → ℝ) (hs : ∀ y, 0 ≤ s y) (E a : ℝ)
    (u : Site l → ℂ) :
    a * combesThomas_nrm u ≤ combesThomas_nrm (combesThomas_op v s E a u) := by
  have hform : ∑ y, (starRingEnd ℂ) (u y) * combesThomas_op v s E a u y =
      (∑ y, (starRingEnd ℂ) (u y) * combesThomas_nbr u y) +
        (∑ y, (((v y - E : ℝ) : ℂ) - I * ((s y + a : ℝ) : ℂ)) * ((‖u y‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [combesThomas_op]
    have : (starRingEnd ℂ) (u y) * u y = ((‖u y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; ring
    push_cast at this ⊢
    linear_combination (((v y : ℂ) - E - I * s y - I * a)) * this
  have him : (∑ y, (starRingEnd ℂ) (u y) * combesThomas_op v s E a u y).im =
      -∑ y, (s y + a) * ‖u y‖ ^ 2 := by
    rw [hform, Complex.add_im, combesThomas_nbr_form_im, zero_add, Complex.im_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    generalize ‖u y‖ ^ 2 = n
    simp [Complex.sub_im, Complex.mul_im]
    ring
  have hge : a * combesThomas_nrm u ^ 2 ≤ ∑ y, (s y + a) * ‖u y‖ ^ 2 := by
    rw [combesThomas_nrm_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => by
      have := hs y
      nlinarith [sq_nonneg ‖u y‖]
  have hle : ∑ y, (s y + a) * ‖u y‖ ^ 2 ≤
      combesThomas_nrm u * combesThomas_nrm (combesThomas_op v s E a u) := by
    calc ∑ y, (s y + a) * ‖u y‖ ^ 2 = -(∑ y, (starRingEnd ℂ) (u y) *
            combesThomas_op v s E a u y).im := by rw [him]; ring
      _ ≤ ‖∑ y, (starRingEnd ℂ) (u y) * combesThomas_op v s E a u y‖ :=
          (neg_le_abs _).trans (Complex.abs_im_le_norm _)
      _ ≤ _ := combesThomas_form_le _ _
  by_cases h0 : combesThomas_nrm u = 0
  · rw [h0, mul_zero]; exact combesThomas_nrm_nonneg _
  · have hpos : 0 < combesThomas_nrm u := lt_of_le_of_ne (combesThomas_nrm_nonneg _) (Ne.symm h0)
    by_contra hcon
    rw [not_le] at hcon
    have := mul_lt_mul_of_pos_left hcon hpos
    nlinarith

/-- Four real numbers: the square of the sum is at most four times the sum of squares. -/
theorem combesThomas_sq_four (x₁ x₂ x₃ x₄ : ℝ) :
    (x₁ + x₂ + x₃ + x₄) ^ 2 ≤ 4 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) := by
  nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₁ - x₄), sq_nonneg (x₂ - x₃),
    sq_nonneg (x₂ - x₄), sq_nonneg (x₃ - x₄)]

/-- Summing a function over the sites translated by `e` gives the same sum. -/
theorem combesThomas_sum_add (f : Site l → ℝ) (e : Site l) : ∑ y, f (y + e) = ∑ y, f y :=
  Equiv.sum_comp (Equiv.addRight e) f

/-- Summing a function over the sites translated by `−e` gives the same sum. -/
theorem combesThomas_sum_sub (f : Site l → ℝ) (e : Site l) : ∑ y, f (y - e) = ∑ y, f y :=
  Equiv.sum_comp (Equiv.subRight e) f

/-- A weighted sum over the four neighbours, with weights of modulus at most `δ`, has `ℓ²` norm
at most `4 δ` times that of the vector. -/
theorem combesThomas_nbrW_le (a₁ a₂ a₃ a₄ : Site l → ℂ) {δ : ℝ} (h₁ : ∀ y, ‖a₁ y‖ ≤ δ)
    (h₂ : ∀ y, ‖a₂ y‖ ≤ δ) (h₃ : ∀ y, ‖a₃ y‖ ≤ δ) (h₄ : ∀ y, ‖a₄ y‖ ≤ δ) (u : Site l → ℂ) :
    combesThomas_nrm (fun y => a₁ y * u (y + (1, 0)) + a₂ y * u (y - (1, 0)) +
      a₃ y * u (y + (0, 1)) + a₄ y * u (y - (0, 1))) ≤ 4 * δ * combesThomas_nrm u := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (h₁ 0)
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (combesThomas_nrm_nonneg u))
  rw [combesThomas_nrm_sq]
  have key : ∀ y, ‖a₁ y * u (y + (1, 0)) + a₂ y * u (y - (1, 0)) + a₃ y * u (y + (0, 1)) +
      a₄ y * u (y - (0, 1))‖ ^ 2 ≤ 4 * δ ^ 2 * (‖u (y + (1, 0))‖ ^ 2 + ‖u (y - (1, 0))‖ ^ 2 +
        ‖u (y + (0, 1))‖ ^ 2 + ‖u (y - (0, 1))‖ ^ 2) := by
    intro y
    have t1 : ‖a₁ y * u (y + (1, 0))‖ ≤ δ * ‖u (y + (1, 0))‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h₁ y) (norm_nonneg _)
    have t2 : ‖a₂ y * u (y - (1, 0))‖ ≤ δ * ‖u (y - (1, 0))‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h₂ y) (norm_nonneg _)
    have t3 : ‖a₃ y * u (y + (0, 1))‖ ≤ δ * ‖u (y + (0, 1))‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h₃ y) (norm_nonneg _)
    have t4 : ‖a₄ y * u (y - (0, 1))‖ ≤ δ * ‖u (y - (0, 1))‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h₄ y) (norm_nonneg _)
    have tri := norm_add₄_le (a := a₁ y * u (y + (1, 0))) (b := a₂ y * u (y - (1, 0)))
      (c := a₃ y * u (y + (0, 1))) (d := a₄ y * u (y - (0, 1)))
    have hsum : ‖a₁ y * u (y + (1, 0)) + a₂ y * u (y - (1, 0)) + a₃ y * u (y + (0, 1)) +
        a₄ y * u (y - (0, 1))‖ ≤ δ * ‖u (y + (1, 0))‖ + δ * ‖u (y - (1, 0))‖ +
          δ * ‖u (y + (0, 1))‖ + δ * ‖u (y - (0, 1))‖ := by linarith
    calc _ ≤ (δ * ‖u (y + (1, 0))‖ + δ * ‖u (y - (1, 0))‖ + δ * ‖u (y + (0, 1))‖ +
          δ * ‖u (y - (0, 1))‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
      _ ≤ 4 * ((δ * ‖u (y + (1, 0))‖) ^ 2 + (δ * ‖u (y - (1, 0))‖) ^ 2 +
          (δ * ‖u (y + (0, 1))‖) ^ 2 + (δ * ‖u (y - (0, 1))‖) ^ 2) := combesThomas_sq_four _ _ _ _
      _ = _ := by ring
  calc _ ≤ ∑ y, 4 * δ ^ 2 * (‖u (y + (1, 0))‖ ^ 2 + ‖u (y - (1, 0))‖ ^ 2 +
        ‖u (y + (0, 1))‖ ^ 2 + ‖u (y - (0, 1))‖ ^ 2) := Finset.sum_le_sum fun y _ => key y
    _ = 4 * δ ^ 2 * (4 * ∑ y, ‖u y‖ ^ 2) := by
      rw [← Finset.mul_sum]
      simp only [Finset.sum_add_distrib]
      rw [combesThomas_sum_add (fun y => ‖u y‖ ^ 2), combesThomas_sum_sub (fun y => ‖u y‖ ^ 2),
        combesThomas_sum_add (fun y => ‖u y‖ ^ 2), combesThomas_sum_sub (fun y => ‖u y‖ ^ 2)]
      ring
    _ = (4 * δ * combesThomas_nrm u) ^ 2 := by
      rw [mul_pow, combesThomas_nrm_sq]; ring

/-- Conjugating by a weight `e^φ` that changes by at most `a/16` along every bond costs at most
half of the height `a`: `(a/2) ‖e^φ g‖ ≤ ‖e^φ (Ĥ − E − iD − ia) g‖` (Section 40.5). -/
theorem combesThomas_weighted (v s : Site l → ℝ) (hs : ∀ y, 0 ≤ s y) (E a : ℝ) (ha1 : a ≤ 1)
    (φ : Site l → ℝ) (hφ₁ : ∀ y, |φ y - φ (y + (1, 0))| ≤ a / 16)
    (hφ₂ : ∀ y, |φ y - φ (y - (1, 0))| ≤ a / 16) (hφ₃ : ∀ y, |φ y - φ (y + (0, 1))| ≤ a / 16)
    (hφ₄ : ∀ y, |φ y - φ (y - (0, 1))| ≤ a / 16) (g : Site l → ℂ) :
    a / 2 * combesThomas_nrm (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * g y) ≤
      combesThomas_nrm (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * combesThomas_op v s E a g y) := by
  set u : Site l → ℂ := fun y => ((Real.exp (φ y) : ℝ) : ℂ) * g y with hu
  have hexp : ∀ t : ℝ, |t| ≤ a / 16 → ‖((Real.exp t - 1 : ℝ) : ℂ)‖ ≤ a / 8 := by
    intro t ht
    have h1 : |t| ≤ 1 := by
      have : 0 ≤ |t| := abs_nonneg t
      linarith
    have := Real.abs_exp_sub_one_le h1
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  set a₁ : Site l → ℂ := fun y => ((Real.exp (φ y - φ (y + (1, 0))) - 1 : ℝ) : ℂ) with ha₁
  set a₂ : Site l → ℂ := fun y => ((Real.exp (φ y - φ (y - (1, 0))) - 1 : ℝ) : ℂ) with ha₂
  set a₃ : Site l → ℂ := fun y => ((Real.exp (φ y - φ (y + (0, 1))) - 1 : ℝ) : ℂ) with ha₃
  set a₄ : Site l → ℂ := fun y => ((Real.exp (φ y - φ (y - (0, 1))) - 1 : ℝ) : ℂ) with ha₄
  have hP := combesThomas_nbrW_le a₁ a₂ a₃ a₄ (δ := a / 8) (fun y => hexp _ (hφ₁ y))
    (fun y => hexp _ (hφ₂ y)) (fun y => hexp _ (hφ₃ y)) (fun y => hexp _ (hφ₄ y)) u
  have hdecomp : (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * combesThomas_op v s E a g y) =
      combesThomas_op v s E a u + (fun y => a₁ y * u (y + (1, 0)) + a₂ y * u (y - (1, 0)) +
        a₃ y * u (y + (0, 1)) + a₄ y * u (y - (0, 1))) := by
    funext y
    have rel : ∀ z : Site l, ((Real.exp (φ y) : ℝ) : ℂ) =
        ((Real.exp (φ y - φ z) : ℝ) : ℂ) * ((Real.exp (φ z) : ℝ) : ℂ) := by
      intro z
      rw [← Complex.ofReal_mul, ← Real.exp_add, sub_add_cancel]
    simp only [Pi.add_apply, combesThomas_op, combesThomas_nbr, hu, ha₁, ha₂, ha₃, ha₄]
    have r1 := rel (y + (1, 0))
    have r2 := rel (y - (1, 0))
    have r3 := rel (y + (0, 1))
    have r4 := rel (y - (0, 1))
    push_cast at r1 r2 r3 r4 ⊢
    linear_combination (g (y + (1, 0))) * r1 + (g (y - (1, 0))) * r2 + (g (y + (0, 1))) * r3 +
      (g (y - (0, 1))) * r4
  have hlow := combesThomas_op_lower v s hs E a u
  have hsub : combesThomas_op v s E a u = (fun y => ((Real.exp (φ y) : ℝ) : ℂ) *
        combesThomas_op v s E a g y) - (fun y => a₁ y * u (y + (1, 0)) + a₂ y * u (y - (1, 0)) +
        a₃ y * u (y + (0, 1)) + a₄ y * u (y - (0, 1))) := by
    rw [hdecomp]; abel
  rw [hsub] at hlow
  have := combesThomas_nrm_sub_le (fun y => ((Real.exp (φ y) : ℝ) : ℂ) *
        combesThomas_op v s E a g y) (fun y => a₁ y * u (y + (1, 0)) + a₂ y * u (y - (1, 0)) +
        a₃ y * u (y + (0, 1)) + a₄ y * u (y - (0, 1)))
  nlinarith

end Torus

section Geometry

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
theorem combesThomas_cyc_eq (x y : ZMod l) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Adding an integer `k` moves the least-absolute-value representative by at most `|k|`. -/
theorem combesThomas_valMinAbs_add_le (a : ZMod l) (k : ℤ) :
    (a + k).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs := by
  have h := ZMod.natAbs_min_of_le_div_two l (a + k).valMinAbs (a.valMinAbs + k)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  omega

omit [NeZero l] in
/-- The cyclic distance is symmetric. -/
theorem combesThomas_cyc_comm (a b : ZMod l) : cyclicDist a b = cyclicDist b a := by
  unfold cyclicDist
  exact min_comm _ _

/-- The triangle inequality for the cyclic distance. -/
theorem combesThomas_cyc_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [combesThomas_cyc_eq, combesThomas_cyc_eq, combesThomas_cyc_eq]
  have h := combesThomas_valMinAbs_add_le (a - b) (b - c).valMinAbs
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

omit [NeZero l] in
/-- A shift by an integer `δ` moves a coordinate by a cyclic distance at most `|δ|`. -/
theorem combesThomas_cyc_le (x : ZMod l) (δ : ℤ) : cyclicDist x (x + δ) ≤ δ.natAbs := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg δ
  · unfold cyclicDist
    apply min_le_of_right_le
    have h : (x + (m : ℤ)) - x = ((m : ℕ) : ZMod l) := by push_cast; ring
    rw [h, ZMod.val_natCast]
    simpa using Nat.mod_le m l
  · unfold cyclicDist
    apply min_le_of_left_le
    have h : x - (x + ((-(m : ℤ) : ℤ) : ZMod l)) = ((m : ℕ) : ZMod l) := by push_cast; ring
    rw [h, ZMod.val_natCast]
    simpa using Nat.mod_le m l

/-- A shift by an integer `δ` with `2|δ| < l` moves a coordinate by the cyclic distance `|δ|`. -/
theorem combesThomas_cyc_eq_natAbs (x : ZMod l) (δ : ℤ) (h : 2 * δ.natAbs < l) :
    cyclicDist x (x + δ) = δ.natAbs := by
  have key : ∀ (x : ZMod l) (m : ℕ), 2 * m < l → cyclicDist x (x + (m : ℤ)) = m := by
    intro x m hm
    unfold cyclicDist
    have h1 : (x + (m : ℤ)) - x = ((m : ℕ) : ZMod l) := by push_cast; ring
    have h2 : x - (x + (m : ℤ)) = -((m : ℕ) : ZMod l) := by push_cast; ring
    rw [h1, h2, ZMod.neg_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    split_ifs with h0
    · have h3 := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h3
      omega
    · omega
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg δ
  · exact key x m (by simpa using h)
  · have h4 := key (x + -(m : ℤ)) m (by simpa using h)
    rw [show x + -(m : ℤ) + (m : ℤ) = x by ring] at h4
    rw [combesThomas_cyc_comm]
    simpa using h4

/-- Moving a coordinate by an integer `δ` changes its cyclic distance to a point by at most
`|δ|`. -/
theorem combesThomas_cyc_step (y c : ZMod l) (δ : ℤ) :
    cyclicDist (y + (δ : ZMod l)) c ≤ cyclicDist y c + δ.natAbs := by
  have h1 := combesThomas_cyc_triangle (y + (δ : ZMod l)) y c
  have h2 := combesThomas_cyc_le y δ
  rw [combesThomas_cyc_comm (y + (δ : ZMod l)) y] at h1
  omega

/-- The torus distance to a fixed site changes by at most one along each of the four bonds. -/
theorem combesThomas_dist_step (y c : Site l) :
    torusDist (y + (1, 0)) c ≤ torusDist y c + 1 ∧ torusDist (y - (1, 0)) c ≤ torusDist y c + 1 ∧
    torusDist (y + (0, 1)) c ≤ torusDist y c + 1 ∧
      torusDist (y - (0, 1)) c ≤ torusDist y c + 1 := by
  have a1 := combesThomas_cyc_step y.1 c.1 1
  have a2 := combesThomas_cyc_step y.1 c.1 (-1)
  have a3 := combesThomas_cyc_step y.2 c.2 1
  have a4 := combesThomas_cyc_step y.2 c.2 (-1)
  simp only [Int.cast_one, Int.cast_neg, ← sub_eq_add_neg, Int.natAbs_one, Int.natAbs_neg]
    at a1 a2 a3 a4
  simp only [torusDist, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end Geometry

section Embedding

variable {l : ℕ} [NeZero l]

/-- The site `x + k` for an integer offset `k`. -/
def combesThomas_emb (x : Site l) (k : ℤ × ℤ) : Site l :=
  (x.1 + (k.1 : ZMod l), x.2 + (k.2 : ZMod l))

/-- The offsets `k ∈ ℤ²` with `|k|_∞ ≤ R`. -/
def combesThomas_box (R : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R

/-- Membership in `Box(R)` in terms of the two coordinates. -/
theorem combesThomas_mem_box {R : ℕ} {k : ℤ × ℤ} :
    k ∈ combesThomas_box R ↔ -(R : ℤ) ≤ k.1 ∧ k.1 ≤ R ∧ -(R : ℤ) ≤ k.2 ∧ k.2 ≤ R := by
  simp [combesThomas_box, and_assoc]

omit [NeZero l] in
/-- The zero offset is the centre. -/
theorem combesThomas_emb_zero (x : Site l) : combesThomas_emb x 0 = x := by
  simp [combesThomas_emb]

omit [NeZero l] in
/-- Offsets add. -/
theorem combesThomas_emb_emb (x : Site l) (k σ : ℤ × ℤ) :
    combesThomas_emb (combesThomas_emb x k) σ = combesThomas_emb x (k + σ) := by
  simp [combesThomas_emb, add_assoc]

/-- The site of an element of `Win R` is the site of its integer offset. -/
theorem combesThomas_winSite {N : ℕ} [NeZero N] (x : Site N) (R : ℕ) (v : Win R) :
    winSite x R v = combesThomas_emb x ((((v.1 : ℕ) : ℤ) - R), (((v.2 : ℕ) : ℤ) - R)) := rfl

omit [NeZero l] in
/-- The four neighbours of a site, as the offsets `(±1, 0)`, `(0, ±1)`. -/
theorem combesThomas_nbr_eq_emb (u : Site l → ℂ) (y : Site l) :
    combesThomas_nbr u y = u (combesThomas_emb y (1, 0)) + u (combesThomas_emb y (-1, 0)) +
      u (combesThomas_emb y (0, 1)) + u (combesThomas_emb y (0, -1)) := by
  have e1 : y + (1, 0) = combesThomas_emb y (1, 0) :=
    Prod.ext (by simp [combesThomas_emb]) (by simp [combesThomas_emb])
  have e2 : y - (1, 0) = combesThomas_emb y (-1, 0) :=
    Prod.ext (by simp [combesThomas_emb, sub_eq_add_neg]) (by simp [combesThomas_emb])
  have e3 : y + (0, 1) = combesThomas_emb y (0, 1) :=
    Prod.ext (by simp [combesThomas_emb]) (by simp [combesThomas_emb])
  have e4 : y - (0, 1) = combesThomas_emb y (0, -1) :=
    Prod.ext (by simp [combesThomas_emb]) (by simp [combesThomas_emb, sub_eq_add_neg])
  rw [combesThomas_nbr, e1, e2, e3, e4]

omit [NeZero l] in
/-- Distinct offsets of `Box(R)` with `2R < l` give distinct sites. -/
theorem combesThomas_emb_inj {x : Site l} {R : ℕ} (hR : 2 * R < l) {k k' : ℤ × ℤ}
    (hk : k ∈ combesThomas_box R) (hk' : k' ∈ combesThomas_box R)
    (h : combesThomas_emb x k = combesThomas_emb x k') : k = k' := by
  rw [combesThomas_mem_box] at hk hk'
  have key : ∀ a b : ℤ, -(R : ℤ) ≤ a → a ≤ R → -(R : ℤ) ≤ b → b ≤ R →
      ((a : ℤ) : ZMod l) = (b : ZMod l) → a = b := by
    intro a b ha1 ha2 hb1 hb2 hab
    have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub a b l).1 hab
    have h2 : b - a = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
    omega
  simp only [combesThomas_emb, Prod.mk.injEq, add_right_inj] at h
  exact Prod.ext (key _ _ hk.1 hk.2.1 hk'.1 hk'.2.1 h.1)
    (key _ _ hk.2.2.1 hk.2.2.2 hk'.2.2.1 hk'.2.2.2 h.2)

omit [NeZero l] in
omit [NeZero l] in
/-- Within `Box(R)`, `2R < l`, the site `x + k` is `x` only for `k = 0`. -/
theorem combesThomas_emb_eq_self_iff {x : Site l} {R : ℕ} (hR : 2 * R < l) {k : ℤ × ℤ}
    (hk : k ∈ combesThomas_box R) : combesThomas_emb x k = x ↔ k = 0 := by
  have h0 : (0 : ℤ × ℤ) ∈ combesThomas_box R := by simp [combesThomas_mem_box]
  constructor
  · intro h
    exact combesThomas_emb_inj hR hk h0 (by rw [combesThomas_emb_zero]; exact h)
  · intro h
    rw [h, combesThomas_emb_zero]

omit [NeZero l] in
/-- The torus distance from the centre of `x + k` is at most `|k|_∞`. -/
theorem combesThomas_torusDist_emb_le (x : Site l) (k : ℤ × ℤ) :
    torusDist (combesThomas_emb x k) x ≤ max k.1.natAbs k.2.natAbs := by
  unfold torusDist combesThomas_emb
  refine max_le_max ?_ ?_
  · rw [combesThomas_cyc_comm]; exact combesThomas_cyc_le _ _
  · rw [combesThomas_cyc_comm]; exact combesThomas_cyc_le _ _

/-- Away from wrap-around, the torus distance from the centre of `x + k` is `|k|_∞`. -/
theorem combesThomas_torusDist_emb (x : Site l) (k : ℤ × ℤ) (h1 : 2 * k.1.natAbs < l)
    (h2 : 2 * k.2.natAbs < l) :
    torusDist (combesThomas_emb x k) x = max k.1.natAbs k.2.natAbs := by
  unfold torusDist combesThomas_emb
  rw [combesThomas_cyc_comm, combesThomas_cyc_eq_natAbs _ _ h1, combesThomas_cyc_comm (x.2 + _),
    combesThomas_cyc_eq_natAbs _ _ h2]

/-- An offset of `Box(R)` that is within torus distance `r ≤ R` of the centre lies in `Box(r)`,
when `2R < l`. -/
theorem combesThomas_mem_box_of_dist {x : Site l} {R r : ℕ} (hR : 2 * R < l)
    {k : ℤ × ℤ} (hk : k ∈ combesThomas_box R) (hd : torusDist (combesThomas_emb x k) x ≤ r) :
    k ∈ combesThomas_box r := by
  rw [combesThomas_mem_box] at hk ⊢
  rw [combesThomas_torusDist_emb x k (by omega) (by omega)] at hd
  omega

end Embedding

section Transplant

variable {N L : ℕ}

/-- A vector on the torus of side `L`, copied by offsets from `x'` to `x` on the torus of side
`N`: the window `Box(R_c + 1)` is carried over and the rest is filled with zeros. -/
def combesThomas_transp (Rc : ℕ) (x : Site N) (x' : Site L) (f : Site L → ℂ) (y : Site N) : ℂ :=
  ∑ k ∈ combesThomas_box (Rc + 1),
    if combesThomas_emb x k = y then f (combesThomas_emb x' k) else 0

/-- The copy of a vector is additive. -/
theorem combesThomas_transp_add (Rc : ℕ) (x : Site N) (x' : Site L) (f g : Site L → ℂ) :
    combesThomas_transp Rc x x' (f + g) =
      combesThomas_transp Rc x x' f + combesThomas_transp Rc x x' g := by
  funext y
  simp only [combesThomas_transp, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- On `Box(R_c + 1)` the copy carries the vector over site by site. -/
theorem combesThomas_transp_emb {Rc : ℕ} (hN : 2 * (Rc + 1) < N) (x : Site N) (x' : Site L)
    (f : Site L → ℂ) {k : ℤ × ℤ} (hk : k ∈ combesThomas_box (Rc + 1)) :
    combesThomas_transp Rc x x' f (combesThomas_emb x k) = f (combesThomas_emb x' k) := by
  unfold combesThomas_transp
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' hk' hne
    have : combesThomas_emb x k' ≠ combesThomas_emb x k := fun h =>
      hne (combesThomas_emb_inj hN hk' hk h)
    simp [this]
  · intro h; exact absurd hk h

/-- A nonzero entry of the copy comes from a site of `Box(R_c + 1)`. -/
theorem combesThomas_transp_ne_zero {Rc : ℕ} {x : Site N} {x' : Site L} {f : Site L → ℂ}
    {y : Site N} (h : combesThomas_transp Rc x x' f y ≠ 0) :
    ∃ k ∈ combesThomas_box (Rc + 1), combesThomas_emb x k = y ∧ f (combesThomas_emb x' k) ≠ 0 := by
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hky : combesThomas_emb x k = y
  · simp only [hky, ite_true] at hne
    exact ⟨k, hk, hky, hne⟩
  · simp [hky] at hne

/-- Vanishing outside the image of `Box(R_c + 1)`. -/
theorem combesThomas_transp_eq_zero {Rc : ℕ} {x : Site N} {x' : Site L} {f : Site L → ℂ}
    {y : Site N} (h : ∀ k ∈ combesThomas_box (Rc + 1), combesThomas_emb x k ≠ y) :
    combesThomas_transp Rc x x' f y = 0 := by
  unfold combesThomas_transp
  exact Finset.sum_eq_zero fun k hk => by simp [h k hk]

/-- `Box(R)` increases with `R`. -/
theorem combesThomas_box_mono {R R' : ℕ} (h : R ≤ R') {k : ℤ × ℤ} (hk : k ∈ combesThomas_box R) :
    k ∈ combesThomas_box R' := by
  rw [combesThomas_mem_box] at hk ⊢
  omega

/-- On `Box(R_c + 2)` the copied vector is the original one when the latter lives in `Box(R_c)`. -/
theorem combesThomas_transp_emb_two [NeZero L] {Rc : ℕ} (hN : 2 * (Rc + 2) < N)
    (hL : 2 * (Rc + 2) < L)
    (x : Site N) (x' : Site L) (f : Site L → ℂ) (hf : ∀ y, f y ≠ 0 → torusDist y x' ≤ Rc)
    {k : ℤ × ℤ} (hk : k ∈ combesThomas_box (Rc + 2)) :
    combesThomas_transp Rc x x' f (combesThomas_emb x k) = f (combesThomas_emb x' k) := by
  by_cases hk1 : k ∈ combesThomas_box (Rc + 1)
  · exact combesThomas_transp_emb (by omega) x x' f hk1
  · have h1 : combesThomas_transp Rc x x' f (combesThomas_emb x k) = 0 := by
      refine combesThomas_transp_eq_zero fun k' hk' h => hk1 ?_
      have := combesThomas_emb_inj hN (combesThomas_box_mono (by omega) hk') hk h
      rw [← this]; exact hk'
    have h2 : f (combesThomas_emb x' k) = 0 := by
      by_contra hne
      exact hk1 (combesThomas_box_mono (by omega)
        (combesThomas_mem_box_of_dist hL hk (hf _ hne)))
    rw [h1, h2]

/-- Away from the image of `Box(R_c + 1)` the copy has no neighbour in its support. -/
theorem combesThomas_transp_shift_zero [NeZero L] {Rc : ℕ} (hL : 2 * (Rc + 2) < L)
    (x : Site N) (x' : Site L) (f : Site L → ℂ) (hf : ∀ y, f y ≠ 0 → torusDist y x' ≤ Rc)
    {y : Site N} (hy : ∀ k ∈ combesThomas_box (Rc + 1), combesThomas_emb x k ≠ y)
    {σ : ℤ × ℤ} (h1 : -1 ≤ σ.1) (h2 : σ.1 ≤ 1) (h3 : -1 ≤ σ.2) (h4 : σ.2 ≤ 1) :
    combesThomas_transp Rc x x' f (combesThomas_emb y σ) = 0 := by
  by_contra hne
  obtain ⟨k, hk, hkeq, hfk⟩ := combesThomas_transp_ne_zero hne
  have hk0 : k ∈ combesThomas_box Rc :=
    combesThomas_mem_box_of_dist hL (combesThomas_box_mono (by omega) hk) (hf _ hfk)
  refine hy (k - σ) ?_ ?_
  · rw [combesThomas_mem_box] at hk0 ⊢
    simp only [Prod.fst_sub, Prod.snd_sub]
    omega
  · have : combesThomas_emb (combesThomas_emb x k) (-σ) =
        combesThomas_emb (combesThomas_emb y σ) (-σ) := by rw [hkeq]
    rw [combesThomas_emb_emb, combesThomas_emb_emb, add_neg_cancel] at this
    rw [sub_eq_add_neg, this]
    exact combesThomas_emb_zero y

/-- The copy commutes with the operator when the samples agree on `Box(R_c)` and the vector lives
in `Box(R_c)`. -/
theorem combesThomas_transp_op [NeZero L] {Rc : ℕ} (hN : 2 * (Rc + 2) < N)
    (hL : 2 * (Rc + 2) < L) (x : Site N) (x' : Site L) (v s : Site N → ℝ) (v' s' : Site L → ℝ)
    (E a : ℝ)
    (hv : ∀ k ∈ combesThomas_box Rc, v (combesThomas_emb x k) = v' (combesThomas_emb x' k))
    (hs : ∀ k ∈ combesThomas_box Rc, s (combesThomas_emb x k) = s' (combesThomas_emb x' k))
    (f : Site L → ℂ) (hf : ∀ y, f y ≠ 0 → torusDist y x' ≤ Rc) :
    combesThomas_op v s E a (combesThomas_transp Rc x x' f) =
      combesThomas_transp Rc x x' (combesThomas_op v' s' E a f) := by
  funext y
  by_cases hy : ∃ k ∈ combesThomas_box (Rc + 1), combesThomas_emb x k = y
  · obtain ⟨k, hk, rfl⟩ := hy
    rw [combesThomas_transp_emb (by omega) x x' _ hk]
    have hk2 : k ∈ combesThomas_box (Rc + 2) := combesThomas_box_mono (by omega) hk
    have hstep : ∀ σ : ℤ × ℤ, -1 ≤ σ.1 → σ.1 ≤ 1 → -1 ≤ σ.2 → σ.2 ≤ 1 →
        combesThomas_transp Rc x x' f (combesThomas_emb (combesThomas_emb x k) σ) =
          f (combesThomas_emb (combesThomas_emb x' k) σ) := by
      intro σ h1 h2 h3 h4
      rw [combesThomas_emb_emb, combesThomas_emb_emb]
      refine combesThomas_transp_emb_two hN hL x x' f hf ?_
      rw [combesThomas_mem_box] at hk ⊢
      simp only [Prod.fst_add, Prod.snd_add]
      omega
    have hnbr : combesThomas_nbr (combesThomas_transp Rc x x' f) (combesThomas_emb x k) =
        combesThomas_nbr f (combesThomas_emb x' k) := by
      rw [combesThomas_nbr_eq_emb, combesThomas_nbr_eq_emb,
        hstep (1, 0) (by simp) (by simp) (by simp) (by simp),
        hstep (-1, 0) (by simp) (by simp) (by simp) (by simp),
        hstep (0, 1) (by simp) (by simp) (by simp) (by simp),
        hstep (0, -1) (by simp) (by simp) (by simp) (by simp)]
    have hdiag : ((v (combesThomas_emb x k) : ℂ) - E - I * (s (combesThomas_emb x k) : ℂ) -
        I * a) * f (combesThomas_emb x' k) =
        ((v' (combesThomas_emb x' k) : ℂ) - E - I * (s' (combesThomas_emb x' k) : ℂ) - I * a) *
          f (combesThomas_emb x' k) := by
      by_cases hk0 : k ∈ combesThomas_box Rc
      · rw [hv k hk0, hs k hk0]
      · have : f (combesThomas_emb x' k) = 0 := by
          by_contra hne
          exact hk0 (combesThomas_mem_box_of_dist hL (combesThomas_box_mono (by omega) hk)
            (hf _ hne))
        rw [this]; simp
    simp only [combesThomas_op]
    rw [hnbr, combesThomas_transp_emb (by omega) x x' f hk, hdiag]
  · have hy' : ∀ k ∈ combesThomas_box (Rc + 1), combesThomas_emb x k ≠ y := fun k hk h =>
      hy ⟨k, hk, h⟩
    rw [combesThomas_transp_eq_zero (f := combesThomas_op v' s' E a f) hy']
    simp only [combesThomas_op]
    rw [combesThomas_transp_eq_zero hy', combesThomas_nbr_eq_emb,
      combesThomas_transp_shift_zero hL x x' f hf hy' (σ := (1, 0)) (by simp) (by simp) (by simp)
        (by simp),
      combesThomas_transp_shift_zero hL x x' f hf hy' (σ := (-1, 0)) (by simp) (by simp)
        (by simp) (by simp),
      combesThomas_transp_shift_zero hL x x' f hf hy' (σ := (0, 1)) (by simp) (by simp) (by simp)
        (by simp),
      combesThomas_transp_shift_zero hL x x' f hf hy' (σ := (0, -1)) (by simp) (by simp)
        (by simp) (by simp)]
    simp

/-- The copy of the vector supported at the centre is the vector supported at the centre. -/
theorem combesThomas_transp_single {Rc : ℕ} (hN : 2 * (Rc + 1) < N) (hL : 2 * (Rc + 1) < L)
    (x : Site N) (x' : Site L) (σ : ℂ) :
    combesThomas_transp Rc x x' (fun y => if y = x' then σ else 0) =
      fun y => if y = x then σ else 0 := by
  funext y
  by_cases hy : ∃ k ∈ combesThomas_box (Rc + 1), combesThomas_emb x k = y
  · obtain ⟨k, hk, rfl⟩ := hy
    rw [combesThomas_transp_emb hN x x' _ hk]
    simp only [combesThomas_emb_eq_self_iff hL hk, combesThomas_emb_eq_self_iff hN hk]
  · have hy' : ∀ k ∈ combesThomas_box (Rc + 1), combesThomas_emb x k ≠ y := fun k hk h =>
      hy ⟨k, hk, h⟩
    rw [combesThomas_transp_eq_zero hy']
    have : y ≠ x := by
      rintro rfl
      exact hy ⟨0, by rw [combesThomas_mem_box]; simp only [Prod.fst_zero, Prod.snd_zero]; omega,
        combesThomas_emb_zero _⟩
    simp [this]

/-- Copying a vector does not increase its `ℓ²` norm. -/
theorem combesThomas_nrm_transp_le [NeZero N] [NeZero L] {Rc : ℕ} (hN : 2 * (Rc + 1) < N)
    (hL : 2 * (Rc + 1) < L) (x : Site N) (x' : Site L) (r : Site L → ℂ) :
    combesThomas_nrm (combesThomas_transp Rc x x' r) ≤ combesThomas_nrm r := by
  refine le_of_sq_le_sq ?_ (combesThomas_nrm_nonneg _)
  rw [combesThomas_nrm_sq, combesThomas_nrm_sq]
  classical
  have h1 : ∑ y, ‖combesThomas_transp Rc x x' r y‖ ^ 2 =
      ∑ k ∈ combesThomas_box (Rc + 1), ‖r (combesThomas_emb x' k)‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ ((combesThomas_box (Rc + 1)).image
      (combesThomas_emb x)))]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [combesThomas_transp_emb hN x x' r hk]
      · intro k hk k' hk' h
        exact combesThomas_emb_inj hN hk hk' h
    · intro y _ hy
      rw [combesThomas_transp_eq_zero, norm_zero]
      · ring
      · intro k hk h
        exact hy (Finset.mem_image.2 ⟨k, hk, h⟩)
  rw [h1, ← Finset.sum_image (f := fun y' => ‖r y'‖ ^ 2) (s := combesThomas_box (Rc + 1))
    (g := combesThomas_emb x')]
  · exact Finset.sum_le_univ_sum_of_nonneg fun y => by positivity
  · intro k hk k' hk' h
    exact combesThomas_emb_inj hL hk hk' h

end Transplant

section Column

variable {l : ℕ} [NeZero l]

/-- The Hamiltonian of the torus is symmetric. -/
theorem combesThomas_torusHam_symm (v : Site l → ℝ) : (torusHam l v)ᵀ = torusHam l v := by
  ext x y
  rw [Matrix.transpose_apply, combesThomas_torusHam_apply, combesThomas_torusHam_apply]
  have key : ∀ a b e : Site l, (a = b + e) ↔ (b = a - e) := fun a b e => by
    constructor <;> (rintro rfl; simp)
  have key' : ∀ a b e : Site l, (a = b - e) ↔ (b = a + e) := fun a b e => by
    constructor <;> (rintro rfl; simp)
  simp only [key x y (1, 0), key' x y (1, 0), key x y (0, 1), key' x y (0, 1)]
  have hd : (if y = x then v y else 0) = (if x = y then v x else 0) := by
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hd]
  ring

/-- The column of the resolvent at `x`, multiplied by `√(s x)`. -/
def combesThomas_col (v s : Site l → ℝ) (E a : ℝ) (x : Site l) : Site l → ℂ :=
  fun y => scatResolvent (torusHam l v) s E a y x * ((Real.sqrt (s x) : ℝ) : ℂ)

/-- The column solves `(Ĥ − E − iD − ia) g = √(s x) e_x`. -/
theorem combesThomas_col_op (v s : Site l → ℝ) (hs : ∀ y, 0 ≤ s y) (E : ℝ) {a : ℝ} (ha : 0 < a)
    (x : Site l) :
    combesThomas_op v s E a (combesThomas_col v s E a x) =
      fun y => if y = x then ((Real.sqrt (s x) : ℝ) : ℂ) else 0 := by
  have hinv := scatArg_isUnit (combesThomas_torusHam_symm v) hs E ha
  have hAG : scatArg (torusHam l v) s E a * scatResolvent (torusHam l v) s E a = 1 := by
    rw [scatResolvent_eq]; exact Matrix.mul_nonsing_inv _ hinv
  rw [← combesThomas_arg_mulVec]
  funext y
  have h1 : (scatArg (torusHam l v) s E a *ᵥ combesThomas_col v s E a x) y =
      (scatArg (torusHam l v) s E a * scatResolvent (torusHam l v) s E a) y x *
        ((Real.sqrt (s x) : ℝ) : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, combesThomas_col, Matrix.mul_apply, Finset.sum_mul,
      mul_assoc]
  rw [h1, hAG, Matrix.one_apply]
  by_cases h : y = x <;> simp [h]

/-- The entry `(y, x)` of `S_a` is `δ_{yx} + 2i √(s y)` times the column. -/
theorem combesThomas_scat_apply (v s : Site l → ℝ) (E a : ℝ) (x y : Site l) :
    scatMatrix (torusHam l v) s E a y x = (1 : Matrix (Site l) (Site l) ℂ) y x +
      2 * I * ((Real.sqrt (s y) : ℝ) : ℂ) * combesThomas_col v s E a x y := by
  simp only [scatMatrix, combesThomas_col, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
  ring

end Column

section Decay

variable {l : ℕ} [NeZero l]

/-- The `ℓ²` norm of a real multiple of a vector. -/
theorem combesThomas_nrm_const_mul {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ℂ) :
    combesThomas_nrm (fun i => (c : ℂ) * f i) = |c| * combesThomas_nrm f := by
  refine (sq_eq_sq₀ (combesThomas_nrm_nonneg _)
    (mul_nonneg (abs_nonneg c) (combesThomas_nrm_nonneg _))).1 ?_
  rw [combesThomas_nrm_sq, mul_pow, sq_abs, combesThomas_nrm_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The torus distance to a site changes by at most one along each of the four bonds. -/
theorem combesThomas_dist_lip (y c : Site l) :
    (torusDist (y + (1, 0)) c ≤ torusDist y c + 1 ∧ torusDist y c ≤ torusDist (y + (1, 0)) c + 1) ∧
    (torusDist (y - (1, 0)) c ≤ torusDist y c + 1 ∧ torusDist y c ≤ torusDist (y - (1, 0)) c + 1) ∧
    (torusDist (y + (0, 1)) c ≤ torusDist y c + 1 ∧ torusDist y c ≤ torusDist (y + (0, 1)) c + 1) ∧
    (torusDist (y - (0, 1)) c ≤ torusDist y c + 1 ∧
      torusDist y c ≤ torusDist (y - (0, 1)) c + 1) := by
  obtain ⟨a1, a2, a3, a4⟩ := combesThomas_dist_step y c
  have b1 := (combesThomas_dist_step (y + (1, 0)) c).2.1
  have b2 := (combesThomas_dist_step (y - (1, 0)) c).1
  have b3 := (combesThomas_dist_step (y + (0, 1)) c).2.2.2
  have b4 := (combesThomas_dist_step (y - (0, 1)) c).2.2.1
  rw [add_sub_cancel_right] at b1 b3
  rw [sub_add_cancel] at b2 b4
  exact ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩⟩

/-- Truncating at height `R` two integers that differ by at most one keeps this property. -/
theorem combesThomas_abs_min (p q R : ℕ) (h1 : p ≤ q + 1) (h2 : q ≤ p + 1) :
    |((min p R : ℕ) : ℝ) - ((min q R : ℕ) : ℝ)| ≤ 1 := by
  have h3 : min p R ≤ min q R + 1 := by omega
  have h4 : min q R ≤ min p R + 1 := by omega
  have h3' : ((min p R : ℕ) : ℝ) ≤ ((min q R : ℕ) : ℝ) + 1 := by exact_mod_cast h3
  have h4' : ((min q R : ℕ) : ℝ) ≤ ((min p R : ℕ) : ℝ) + 1 := by exact_mod_cast h4
  rw [abs_le]
  constructor <;> linarith

/-- Decay of the column at the centre `x'` and of the residual of its truncation to
`{torusDist · x' ≤ R_c}` (Section 40.5): with the weight `e^{(a/16) min (torusDist · x', R_c)}`,
the residual of the truncated vector has `ℓ²` norm at most `8 a⁻¹ e^{−a R_c/16}`. -/
theorem combesThomas_residual (v s : Site l → ℝ) (hs : ∀ y, 0 ≤ s y) (E a : ℝ) (ha : 0 < a)
    (ha1 : a ≤ 1) (Rc : ℕ) (x' : Site l) (σ : ℝ) (hσ : |σ| ≤ 1) (g : Site l → ℂ)
    (hg : combesThomas_op v s E a g = fun y => if y = x' then (σ : ℂ) else 0) :
    combesThomas_nrm (fun y => combesThomas_op v s E a
        (fun z => if torusDist z x' ≤ Rc then g z else 0) y -
        (if y = x' then (σ : ℂ) else 0)) ≤ 8 / a * Real.exp (-(a * Rc / 16)) := by
  set φ : Site l → ℝ := fun y => a / 16 * ((min (torusDist y x') Rc : ℕ) : ℝ) with hφ
  have hφ_step : ∀ y z : Site l, torusDist z x' ≤ torusDist y x' + 1 →
      torusDist y x' ≤ torusDist z x' + 1 → |φ y - φ z| ≤ a / 16 := by
    intro y z h1 h2
    have := combesThomas_abs_min (torusDist y x') (torusDist z x') Rc h2 h1
    simp only [hφ]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < a / 16)]
    calc a / 16 * _ ≤ a / 16 * 1 := by gcongr
      _ = a / 16 := mul_one _
  have hw := combesThomas_weighted v s hs E a ha1 φ
    (fun y => hφ_step y _ (combesThomas_dist_lip y x').1.1 (combesThomas_dist_lip y x').1.2)
    (fun y => hφ_step y _ (combesThomas_dist_lip y x').2.1.1 (combesThomas_dist_lip y x').2.1.2)
    (fun y => hφ_step y _ (combesThomas_dist_lip y x').2.2.1.1
      (combesThomas_dist_lip y x').2.2.1.2)
    (fun y => hφ_step y _ (combesThomas_dist_lip y x').2.2.2.1
      (combesThomas_dist_lip y x').2.2.2.2) g
  -- the right side of the weighted estimate
  have hφx : φ x' = 0 := by simp [hφ, torusDist_self]
  have hb : combesThomas_nrm (fun y => ((Real.exp (φ y) : ℝ) : ℂ) *
      combesThomas_op v s E a g y) ≤ 1 := by
    rw [hg]
    have : (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * (if y = x' then (σ : ℂ) else 0)) =
        fun y => if y = x' then (σ : ℂ) else 0 := by
      funext y
      by_cases h : y = x'
      · subst h; simp [hφx]
      · simp [h]
    rw [this]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [combesThomas_nrm_sq]
    simp [apply_ite, hσ]
  -- decay of the weighted column
  have hwg : combesThomas_nrm (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * g y) ≤ 2 / a := by
    rw [le_div_iff₀ ha]
    linarith
  set gt : Site l → ℂ := fun y => if Rc ≤ torusDist y x' then g y else 0 with hgt
  have hgt_le : combesThomas_nrm gt ≤ Real.exp (-(a * Rc / 16)) * (2 / a) := by
    have h1 : combesThomas_nrm gt ≤ combesThomas_nrm (fun y =>
        ((Real.exp (-(a * Rc / 16)) : ℝ) : ℂ) * (((Real.exp (φ y) : ℝ) : ℂ) * g y)) := by
      refine combesThomas_nrm_le_of_norm_le fun y => ?_
      by_cases h : Rc ≤ torusDist y x'
      · have hmin : min (torusDist y x') Rc = Rc := min_eq_right h
        simp only [hgt, h, ite_true, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        simp only [hφ, hmin]
        rw [← mul_assoc, ← Real.exp_add]
        have : -(a * (Rc : ℝ) / 16) + a / 16 * (Rc : ℝ) = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
      · have h0 : gt y = 0 := by simp [hgt, h]
        rw [h0, norm_zero]
        exact norm_nonneg _
    rw [combesThomas_nrm_const_mul, abs_of_pos (Real.exp_pos _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hwg (Real.exp_pos _).le)
  -- the residual in terms of the tail
  set χ : Site l → ℂ := fun y => if torusDist y x' ≤ Rc then 1 else 0 with hχ
  set h : Site l → ℂ := fun z => if torusDist z x' ≤ Rc then g z else 0 with hh
  have hhχ : ∀ z, h z = χ z * g z := by
    intro z; simp only [hh, hχ]; split_ifs <;> simp
  have hbχ : ∀ y, (if y = x' then (σ : ℂ) else 0) = χ y * (if y = x' then (σ : ℂ) else 0) := by
    intro y
    by_cases hy : y = x'
    · subst hy; simp [hχ, torusDist_self]
    · simp [hy]
  have hnb : ∀ y z : Site l, torusDist z x' ≤ torusDist y x' + 1 →
      torusDist y x' ≤ torusDist z x' + 1 → (χ z - χ y) * g z = (χ z - χ y) * gt z := by
    intro y z h1 h2
    by_cases hz : torusDist z x' ≤ Rc <;> by_cases hy : torusDist y x' ≤ Rc
    · simp [hχ, hz, hy]
    · have : Rc ≤ torusDist z x' := by omega
      simp [hχ, hgt, hz, hy, this]
    · have : Rc ≤ torusDist z x' := by omega
      simp [hχ, hgt, hz, hy, this]
    · simp [hχ, hz, hy]
  have hχn : ∀ y z : Site l, ‖χ z - χ y‖ ≤ 1 := by
    intro y z
    simp only [hχ]
    split_ifs <;> simp
  have hres : (fun y => combesThomas_op v s E a h y - (if y = x' then (σ : ℂ) else 0)) =
      fun y => (χ (y + (1, 0)) - χ y) * gt (y + (1, 0)) + (χ (y - (1, 0)) - χ y) * gt (y - (1, 0)) +
        (χ (y + (0, 1)) - χ y) * gt (y + (0, 1)) + (χ (y - (0, 1)) - χ y) * gt (y - (0, 1)) := by
    funext y
    have hgy := congrFun hg y
    have hlip := combesThomas_dist_lip y x'
    rw [← hnb y _ hlip.1.1 hlip.1.2, ← hnb y _ hlip.2.1.1 hlip.2.1.2,
      ← hnb y _ hlip.2.2.1.1 hlip.2.2.1.2, ← hnb y _ hlip.2.2.2.1 hlip.2.2.2.2]
    simp only [combesThomas_op, combesThomas_nbr, hhχ] at hgy ⊢
    have hb'' := hbχ y
    linear_combination (χ y) * hgy - hb''
  rw [hres]
  have := combesThomas_nbrW_le (fun y => χ (y + (1, 0)) - χ y) (fun y => χ (y - (1, 0)) - χ y)
    (fun y => χ (y + (0, 1)) - χ y) (fun y => χ (y - (0, 1)) - χ y) (δ := 1)
    (fun y => hχn _ _) (fun y => hχn _ _) (fun y => hχn _ _) (fun y => hχn _ _) gt
  refine this.trans ?_
  calc 4 * 1 * combesThomas_nrm gt ≤ 4 * 1 * (Real.exp (-(a * Rc / 16)) * (2 / a)) := by
        gcongr
    _ = 8 / a * Real.exp (-(a * Rc / 16)) := by ring

end Decay

section Final

/-- The integer offset of an element of `Win R` lies in `Box(R)`. -/
theorem combesThomas_off_mem {Rc : ℕ} (v : Win Rc) :
    ((((v.1 : ℕ) : ℤ) - Rc), (((v.2 : ℕ) : ℤ) - Rc)) ∈ combesThomas_box Rc := by
  rw [combesThomas_mem_box]
  have h1 := v.1.isLt
  have h2 := v.2.isLt
  simp only
  omega

/-- On `Win R` with `2R < N` the map `v ↦ x + v` is injective. -/
theorem combesThomas_winSite_inj {N : ℕ} [NeZero N] {Rc : ℕ} (hN : 2 * Rc < N) (x : Site N)
    (v v' : Win Rc)
    (h : winSite x Rc v = winSite x Rc v') : v = v' := by
  rw [combesThomas_winSite, combesThomas_winSite] at h
  have := combesThomas_emb_inj hN (combesThomas_off_mem v) (combesThomas_off_mem v') h
  rw [Prod.mk.injEq] at this
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Equal window data of two samples give equal potentials and strengths at the offsets of
`Box(R_c)`. -/
theorem combesThomas_window_agree {N L : ℕ} [NeZero N] [NeZero L] {Rc : ℕ} (x : Site N)
    (x' : Site L) (w : (Site N → ℝ) × (Site N → ℝ)) (w' : (Site L → ℝ) × (Site L → ℝ))
    (hag : ctWindow N Rc x w = ctWindow L Rc x' w') {k : ℤ × ℤ} (hk : k ∈ combesThomas_box Rc) :
    w.1 (combesThomas_emb x k) = w'.1 (combesThomas_emb x' k) ∧
      w.2 (combesThomas_emb x k) = w'.2 (combesThomas_emb x' k) := by
  rw [combesThomas_mem_box] at hk
  let v : Win Rc := (⟨(k.1 + Rc).toNat, by omega⟩, ⟨(k.2 + Rc).toNat, by omega⟩)
  have hoff : ((((v.1 : ℕ) : ℤ) - Rc), (((v.2 : ℕ) : ℤ) - Rc)) = k := by
    refine Prod.ext ?_ ?_ <;> simp only [v] <;> omega
  have h := congrFun hag v
  simp only [ctWindow, combesThomas_winSite, hoff, Prod.mk.injEq] at h
  exact h

end Final

/-- Two samples agreeing on `x + Box(R_c)` and `x′ + Box(R_c)`, strengths in `[0, 1]`: the
columns of `S_a` at `x`, `x′` differ on `Box(R_c)` by at most `32a⁻²e^{−aR_c/16}` in `ℓ²`. -/
theorem ct_combes_thomas {N L : ℕ} [NeZero N] [NeZero L] (Rc : ℕ) (hN : 2 * Rc + 5 ≤ N)
    (hL : 2 * Rc + 5 ≤ L) (x : Site N) (x' : Site L) (w : (Site N → ℝ) × (Site N → ℝ))
    (w' : (Site L → ℝ) × (Site L → ℝ)) (hw : ∀ z, 0 ≤ w.2 z ∧ w.2 z ≤ 1)
    (hw' : ∀ z, 0 ≤ w'.2 z ∧ w'.2 z ≤ 1) (hag : ctWindow N Rc x w = ctWindow L Rc x' w')
    (E a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∑ v : Win Rc, ‖scatMatrix (torusHam N w.1) w.2 E a (winSite x Rc v) x -
        scatMatrix (torusHam L w'.1) w'.2 E a (winSite x' Rc v) x'‖ ^ 2 ≤
      (32 * (a ^ 2)⁻¹ * Real.exp (-(a * Rc / 16))) ^ 2 := by
  have hs : ∀ y, 0 ≤ w.2 y := fun y => (hw y).1
  have hs' : ∀ y, 0 ≤ w'.2 y := fun y => (hw' y).1
  have hagk := fun (k : ℤ × ℤ) (hk : k ∈ combesThomas_box Rc) =>
    combesThomas_window_agree x x' w w' hag hk
  have hsx : w.2 x = w'.2 x' := by
    have h0 : (0 : ℤ × ℤ) ∈ combesThomas_box Rc := by
      rw [combesThomas_mem_box]; simp only [Prod.fst_zero, Prod.snd_zero]; omega
    have := (hagk 0 h0).2
    rwa [combesThomas_emb_zero, combesThomas_emb_zero] at this
  have hN' : 2 * (Rc + 2) < N := by omega
  have hL' : 2 * (Rc + 2) < L := by omega
  have hσ1 : |Real.sqrt (w'.2 x')| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (hw' x').2
  -- the two columns
  have hgN := combesThomas_col_op w.1 w.2 hs E ha x
  have hgL := combesThomas_col_op w'.1 w'.2 hs' E ha x'
  rw [hsx] at hgN
  -- the truncated column on side `L` and its residual
  obtain ⟨h, hh⟩ : ∃ h : Site L → ℂ, h = fun z => if torusDist z x' ≤ Rc then
      combesThomas_col w'.1 w'.2 E a x' z else 0 := ⟨_, rfl⟩
  have hres := combesThomas_residual w'.1 w'.2 hs' E a ha ha1 Rc x' _ hσ1 _ hgL
  rw [← hh] at hres
  obtain ⟨r, hr⟩ : ∃ r : Site L → ℂ, r = fun y => combesThomas_op w'.1 w'.2 E a h y -
      (if y = x' then ((Real.sqrt (w'.2 x') : ℝ) : ℂ) else 0) := ⟨_, rfl⟩
  rw [← hr] at hres
  have hf : ∀ y, h y ≠ 0 → torusDist y x' ≤ Rc := by
    intro y hy
    by_contra hc
    exact hy (by simp [hh, hc])
  have hT := combesThomas_transp_op hN' hL' x x' w.1 w.2 w'.1 w'.2 E a
    (fun k hk => (hagk k hk).1) (fun k hk => (hagk k hk).2) h hf
  have hopL : combesThomas_op w'.1 w'.2 E a h =
      (fun y => if y = x' then ((Real.sqrt (w'.2 x') : ℝ) : ℂ) else 0) + r := by
    funext y; simp [hr]
  have hTb := combesThomas_transp_single (Rc := Rc) (N := N) (L := L) (by omega) (by omega) x x'
    ((Real.sqrt (w'.2 x') : ℝ) : ℂ)
  -- the difference on side `N`
  obtain ⟨z, hz⟩ : ∃ z : Site N → ℂ, z = combesThomas_col w.1 w.2 E a x -
      combesThomas_transp Rc x x' h := ⟨_, rfl⟩
  have hopz : combesThomas_op w.1 w.2 E a z = -combesThomas_transp Rc x x' r := by
    rw [hz, combesThomas_op_sub, hgN, hT, hopL, combesThomas_transp_add, hTb]
    funext y
    simp
  have hzlow := combesThomas_op_lower w.1 w.2 hs E a z
  rw [hopz, combesThomas_nrm_neg] at hzlow
  have hzr := (combesThomas_nrm_transp_le (Rc := Rc) (by omega) (by omega) x x' r).trans hres
  have hzb : combesThomas_nrm z ≤ 8 * (a ^ 2)⁻¹ * Real.exp (-(a * Rc / 16)) := by
    have h1 : a * combesThomas_nrm z ≤ 8 / a * Real.exp (-(a * Rc / 16)) := hzlow.trans hzr
    have h2 : combesThomas_nrm z ≤ (8 / a * Real.exp (-(a * Rc / 16))) / a := by
      rw [le_div_iff₀ ha]; linarith
    refine h2.trans (le_of_eq ?_)
    field_simp
  -- the entries on the window
  have hent : ∀ v : Win Rc, ‖scatMatrix (torusHam N w.1) w.2 E a (winSite x Rc v) x -
      scatMatrix (torusHam L w'.1) w'.2 E a (winSite x' Rc v) x'‖ ^ 2 ≤
        4 * ‖z (winSite x Rc v)‖ ^ 2 := by
    intro v
    have hk := combesThomas_off_mem v
    set k : ℤ × ℤ := ((((v.1 : ℕ) : ℤ) - Rc), (((v.2 : ℕ) : ℤ) - Rc)) with hkdef
    have hy : winSite x Rc v = combesThomas_emb x k := rfl
    have hy' : winSite x' Rc v = combesThomas_emb x' k := rfl
    rw [hy, hy', combesThomas_scat_apply, combesThomas_scat_apply]
    have hk1 : k ∈ combesThomas_box (Rc + 1) := combesThomas_box_mono (by omega) hk
    have hone : (1 : Matrix (Site N) (Site N) ℂ) (combesThomas_emb x k) x =
        (1 : Matrix (Site L) (Site L) ℂ) (combesThomas_emb x' k) x' := by
      simp only [Matrix.one_apply, combesThomas_emb_eq_self_iff (show 2 * Rc < N by omega) hk,
        combesThomas_emb_eq_self_iff (show 2 * Rc < L by omega) hk]
    have hgh : combesThomas_col w'.1 w'.2 E a x' (combesThomas_emb x' k) =
        combesThomas_transp Rc x x' h (combesThomas_emb x k) := by
      rw [combesThomas_transp_emb (by omega) x x' h hk1, hh]
      have hd : torusDist (combesThomas_emb x' k) x' ≤ Rc := by
        refine (combesThomas_torusDist_emb_le x' k).trans ?_
        rw [combesThomas_mem_box] at hk
        omega
      simp [hd]
    have hsk : w.2 (combesThomas_emb x k) = w'.2 (combesThomas_emb x' k) := (hagk k hk).2
    have hdiff : (1 : Matrix (Site N) (Site N) ℂ) (combesThomas_emb x k) x +
        2 * I * ((Real.sqrt (w.2 (combesThomas_emb x k)) : ℝ) : ℂ) *
          combesThomas_col w.1 w.2 E a x (combesThomas_emb x k) -
        ((1 : Matrix (Site L) (Site L) ℂ) (combesThomas_emb x' k) x' +
        2 * I * ((Real.sqrt (w'.2 (combesThomas_emb x' k)) : ℝ) : ℂ) *
          combesThomas_col w'.1 w'.2 E a x' (combesThomas_emb x' k)) =
        2 * I * ((Real.sqrt (w.2 (combesThomas_emb x k)) : ℝ) : ℂ) * z (combesThomas_emb x k) := by
      rw [← hsk, hone, hgh, hz, Pi.sub_apply]
      ring
    rw [hdiff, norm_mul, mul_pow]
    have hn : ‖2 * I * ((Real.sqrt (w.2 (combesThomas_emb x k)) : ℝ) : ℂ)‖ ^ 2 =
        4 * w.2 (combesThomas_emb x k) := by
      rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (hs _)]
      norm_num
    rw [hn]
    have := (hw (combesThomas_emb x k)).2
    have h0 : 0 ≤ ‖z (combesThomas_emb x k)‖ ^ 2 := sq_nonneg _
    nlinarith
  -- the sum over the window
  have hinj : Function.Injective (winSite x Rc : Win Rc → Site N) :=
    fun v v' h => combesThomas_winSite_inj (by omega) x v v' h
  calc _ ≤ ∑ v : Win Rc, 4 * ‖z (winSite x Rc v)‖ ^ 2 := Finset.sum_le_sum fun v _ => hent v
    _ = 4 * ∑ v : Win Rc, ‖z (winSite x Rc v)‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 4 * ∑ y, ‖z y‖ ^ 2 := by
      gcongr
      rw [← Finset.sum_image (f := fun y => ‖z y‖ ^ 2) (s := Finset.univ) (g := winSite x Rc)
        (fun v _ v' _ h => hinj h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun y => by positivity
    _ = 4 * combesThomas_nrm z ^ 2 := by rw [combesThomas_nrm_sq]
    _ ≤ 4 * (8 * (a ^ 2)⁻¹ * Real.exp (-(a * Rc / 16))) ^ 2 := by
      gcongr
      exact combesThomas_nrm_nonneg _
    _ ≤ (32 * (a ^ 2)⁻¹ * Real.exp (-(a * Rc / 16))) ^ 2 := by
      have : 0 ≤ ((a ^ 2)⁻¹ * Real.exp (-(a * Rc / 16))) ^ 2 := sq_nonneg _
      nlinarith [mul_pow (a ^ 2)⁻¹ (Real.exp (-(a * Rc / 16))) 2]

end Anderson2D.Native
