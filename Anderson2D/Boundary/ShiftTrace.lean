module

public import Anderson2D.Boundary.Elementary
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The shifted trace bound, §38.1.2

For a passive complex matrix `A` of size `d`, the integral over real shifts `y` of
`Tr Im (A + y)⁻¹` is at most `π d`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

open Anderson2D.Transmission Anderson2D.Transmission.Resonant

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The real part of `Tr Im M` is the imaginary part of `Tr M`. -/
private theorem shiftTrace_re_trace_imPart (M : Matrix ι ι ℂ) :
    (Matrix.trace (Anderson2D.Warm.imPart M)).re = (Matrix.trace M).im := by
  simp only [Anderson2D.Warm.imPart, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_conjTranspose, smul_eq_mul]
  set t := Matrix.trace M
  have h : t - star t = ((2 * t.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp; ring
  rw [h]
  simp [Complex.mul_re, Complex.inv_re, Complex.inv_im]

/-- For `det (A + c) ≠ 0`, `Tr (A + c)⁻¹ = Σ_z 1/(c − z)` over the roots `z` of the
characteristic polynomial of `−A`, counted with multiplicity, §38.1.2. -/
private theorem shiftTrace_trace_inv {A : Matrix ι ι ℂ} {c : ℂ}
    (hc : (A + c • (1 : Matrix ι ι ℂ)).det ≠ 0) :
    Matrix.trace (A + c • (1 : Matrix ι ι ℂ))⁻¹ =
      ((-A).charpoly.roots.map fun z => 1 / (c - z)).sum := by
  set B := A + c • (1 : Matrix ι ι ℂ) with hB
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hc
  have hev : (-A).charpoly.eval c = B.det := by
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [B]; ring
    · simp [B, hij]
  have hcomp : (-A).charpoly.comp (Polynomial.X + Polynomial.C c) = (-B).charpoly := by
    rw [← Matrix.charpoly_sub_scalar]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [B]; ring
    · simp [B, hij]
  have hfac : (-B).charpoly =
      Polynomial.C B.det * (1 + (Polynomial.X : Polynomial ℂ) • B⁻¹.map Polynomial.C).det := by
    rw [Matrix.charpoly, RingHom.map_det, ← Matrix.det_mul]
    congr 1
    have hBB : B.map Polynomial.C * B⁻¹.map Polynomial.C = 1 := by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv B hu, Matrix.map_one _ (by simp) (by simp)]
    rw [RingHom.mapMatrix_apply, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hBB]
    ext i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  have hder : ((-A).charpoly.derivative).eval c = B.det * Matrix.trace B⁻¹ := by
    have h1 := congrArg (fun p => (Polynomial.derivative p).eval 0) hcomp
    simp only [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, one_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add] at h1
    rw [h1, hfac, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Matrix.derivative_det_one_add_X_smul]
  have hsplit := (IsAlgClosed.splits (-A).charpoly).eval_derivative_div_eval_of_ne_zero
    (x := c) (by rw [hev]; exact hc)
  rw [← hsplit, hder, hev, mul_div_cancel_left₀ _ hc]

/-- A root `z` of the characteristic polynomial of `−A` has `Im z ≥ 0` when `A` is passive. -/
private theorem shiftTrace_root_im {A : Matrix ι ι ℂ} (hA : IsPassive A) {z : ℂ}
    (hz : z ∈ (-A).charpoly.roots) : 0 ≤ z.im := by
  have h0 : ((-A).charpoly).eval z = 0 := (Polynomial.mem_roots'.mp hz).2
  rw [Matrix.eval_charpoly] at h0
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hAv' : A *ᵥ v = -(z • v) := by
    have h2 : (Matrix.scalar ι z - -A) *ᵥ v = z • v + A *ᵥ v := by
      rw [sub_neg_eq_add, Matrix.add_mulVec]
      congr 1
      ext x
      simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [h2] at hAv
    exact eq_neg_of_add_eq_zero_right hAv
  have key := hA v
  have hss : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, RCLike.star_def, Complex.mul_conj']
  have hpos : 0 < ∑ i, ‖v i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i))
  rw [hAv', dotProduct_neg, dotProduct_smul, smul_eq_mul, hss] at key
  simp only [Complex.neg_im, neg_neg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero] at key
  by_contra hneg
  push Not at hneg
  nlinarith

/-- `Im (1/(y − z)) = Im z / ((y − Re z)² + (Im z)²)` for real `y`. -/
private theorem shiftTrace_im_inv (z : ℂ) (y : ℝ) :
    (1 / ((y : ℂ) - z)).im = z.im * ((y - z.re) ^ 2 + z.im ^ 2)⁻¹ := by
  rw [one_div, Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.sub_re, Complex.ofReal_re, zero_sub,
    neg_neg, div_eq_mul_inv]
  congr 2
  ring

/-- The Cauchy integral `∫ Im (1/(y − z)) dy ≤ π` for `Im z ≥ 0`: it equals `π` for `Im z > 0`
and `0` for real `z`, §38.1.2. -/
private theorem shiftTrace_cauchy_le {z : ℂ} (hz : 0 ≤ z.im) :
    ∫⁻ y : ℝ, ENNReal.ofReal (1 / ((y : ℂ) - z)).im ≤ ENNReal.ofReal Real.pi := by
  simp only [shiftTrace_im_inv]
  set a := z.re
  set b := z.im
  rcases hz.lt_or_eq with hb | hb
  · have hfun : (fun y : ℝ => b * ((y - a) ^ 2 + b ^ 2)⁻¹) =
        fun y : ℝ => b⁻¹ * (fun x : ℝ => (1 + (x / b) ^ 2)⁻¹) (y - a) := by
      funext y
      have : 0 < (y - a) ^ 2 + b ^ 2 := by positivity
      field_simp
      ring
    have hint : Integrable (fun y : ℝ => b * ((y - a) ^ 2 + b ^ 2)⁻¹) := by
      rw [hfun]
      exact ((integrable_inv_one_add_sq.comp_div hb.ne').comp_sub_right a).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => by positivity), hfun,
      integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => (1 + (x / b) ^ 2)⁻¹) a,
      Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹), integral_univ_inv_one_add_sq,
      abs_of_pos hb, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  · simp [← hb]

/-- `ofReal (Im Σ f) ≤ Σ g` when `ofReal (Im f z) ≤ g z` on the multiset. -/
private theorem shiftTrace_ofReal_sum_le (m : Multiset ℂ) (f : ℂ → ℂ) (g : ℂ → ℝ≥0∞)
    (h : ∀ z ∈ m, ENNReal.ofReal (f z).im ≤ g z) :
    ENNReal.ofReal ((m.map f).sum.im) ≤ (m.map g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
    exact ENNReal.ofReal_add_le.trans (add_le_add (h a (Multiset.mem_cons_self a s))
      (ih fun z hz => h z (Multiset.mem_cons_of_mem hz)))

/-- The lower integral of a multiset sum of measurable functions is the sum of the integrals. -/
private theorem shiftTrace_lintegral_sum (m : Multiset ℂ) (F : ℂ → ℝ → ℝ≥0∞)
    (hF : ∀ z, Measurable (F z)) :
    ∫⁻ y, (m.map fun z => F z y).sum = (m.map fun z => ∫⁻ y, F z y).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [lintegral_add_left (hF a), ih]

/-- (38.3): for a passive `A` of size `d`, `∫ Tr Im (A + y)⁻¹ dy ≤ π d`. -/
theorem shift_trace {A : Matrix ι ι ℂ} (hA : IsPassive A) :
    ∫⁻ y : ℝ, ENNReal.ofReal
        (Matrix.trace (Anderson2D.Warm.imPart (A + (y : ℂ) • (1 : Matrix ι ι ℂ))⁻¹)).re ≤
      ENNReal.ofReal (Real.pi * Fintype.card ι) := by
  set m := (-A).charpoly.roots with hm
  set F : ℂ → ℝ → ℝ≥0∞ := fun z y => ENNReal.ofReal (1 / ((y : ℂ) - z)).im with hF
  have hFm : ∀ z, Measurable (F z) := fun z => by
    simp only [hF, shiftTrace_im_inv]
    fun_prop
  have hpt : ∀ y : ℝ, ENNReal.ofReal
      (Matrix.trace (Anderson2D.Warm.imPart (A + (y : ℂ) • (1 : Matrix ι ι ℂ))⁻¹)).re ≤
      (m.map fun z => F z y).sum := by
    intro y
    by_cases hdet : (A + (y : ℂ) • (1 : Matrix ι ι ℂ)).det = 0
    · rw [Matrix.nonsing_inv_apply_not_isUnit _
        (by rw [isUnit_iff_ne_zero]; exact not_not.mpr hdet)]
      simp [Anderson2D.Warm.imPart]
    · rw [shiftTrace_re_trace_imPart, shiftTrace_trace_inv hdet]
      exact shiftTrace_ofReal_sum_le m _ _ fun z _ => le_rfl
  calc ∫⁻ y : ℝ, ENNReal.ofReal
        (Matrix.trace (Anderson2D.Warm.imPart (A + (y : ℂ) • (1 : Matrix ι ι ℂ))⁻¹)).re
      ≤ ∫⁻ y : ℝ, (m.map fun z => F z y).sum := lintegral_mono hpt
    _ = (m.map fun z => ∫⁻ y, F z y).sum := shiftTrace_lintegral_sum m F hFm
    _ ≤ Multiset.card (m.map fun z => ∫⁻ y, F z y) • ENNReal.ofReal Real.pi := by
      refine Multiset.sum_le_card_nsmul _ _ fun x hx => ?_
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
      exact shiftTrace_cauchy_le (shiftTrace_root_im hA hz)
    _ ≤ Fintype.card ι • ENNReal.ofReal Real.pi := by
      rw [Multiset.card_map]
      refine nsmul_le_nsmul_left zero_le ?_
      calc Multiset.card m ≤ (-A).charpoly.natDegree := Polynomial.card_roots' _
        _ = Fintype.card ι := Matrix.charpoly_natDegree_eq_dim _
    _ = ENNReal.ofReal (Real.pi * Fintype.card ι) := by
      rw [nsmul_eq_mul, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_natCast]

end Generic

end Anderson2D.Boundary
