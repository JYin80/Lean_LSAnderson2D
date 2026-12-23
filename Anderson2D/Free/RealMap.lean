module

public import Anderson2D.Free.Double
public import Anderson2D.Model.Finite
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# The free kernel with a real diagonal displacement

The kernel `A_h = (A_*⁻¹ + diag h)⁻¹` of Lemma 6, its invertibility, and the first three bounds
of (12.8).
-/

@[expose] public section

open scoped Real
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Free

/-- The kernel `(A + η·diag h − z)⁻¹` in `μ` of `A_h = (A_*⁻¹ + diag h)⁻¹` of
Lemma 6 [fr:real]. -/
def realKernel (L : ℕ) [NeZero L] (z : ℂ) (h : Site L → ℝ) : Matrix (Site L) (Site L) ℂ :=
  (hopping L + Matrix.diagonal (fun x => ((z.im * h x : ℝ) : ℂ)) - z • 1)⁻¹

open Finset
open scoped Matrix

/-! ### Norms in `μ` -/

section Norms

variable {L : ℕ} [NeZero L]

private lemma realMap_sum_nonneg {η : ℝ} (hη : 0 ≤ η) (p : ℝ) (f : Site L → ℂ) :
    0 ≤ η * ∑ x, ‖f x‖ ^ p :=
  mul_nonneg hη (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)

/-- `‖f‖_{p,μ} ≥ 0`. -/
private lemma realMap_muNorm_nonneg {η p : ℝ} (hη : 0 ≤ η) (f : Site L → ℂ) :
    0 ≤ muNorm L η p f :=
  Real.rpow_nonneg (realMap_sum_nonneg hη p f) _

/-- `‖f‖_{p,μ}^p = η Σ |f|^p`. -/
private lemma realMap_muNorm_rpow {η p : ℝ} (hη : 0 ≤ η) (hp : 0 < p) (f : Site L → ℂ) :
    muNorm L η p f ^ p = η * ∑ x, ‖f x‖ ^ p := by
  rw [muNorm, ← Real.rpow_mul (realMap_sum_nonneg hη p f), one_div_mul_cancel hp.ne',
    Real.rpow_one]

/-- Pointwise domination `|a| ≤ c|b|` gives `‖a‖_{p,μ} ≤ c‖b‖_{p,μ}`. -/
private lemma realMap_muNorm_le {η p c : ℝ} (hη : 0 ≤ η) (hp : 0 < p) (hc : 0 ≤ c)
    {a b : Site L → ℂ} (hab : ∀ x, ‖a x‖ ≤ c * ‖b x‖) :
    muNorm L η p a ≤ c * muNorm L η p b := by
  have h0 : ∑ x, ‖a x‖ ^ p ≤ c ^ p * ∑ x, ‖b x‖ ^ p := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← Real.mul_rpow hc (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hab x) hp.le
  have h1 : η * ∑ x, ‖a x‖ ^ p ≤ c ^ p * (η * ∑ x, ‖b x‖ ^ p) := by
    calc η * ∑ x, ‖a x‖ ^ p ≤ η * (c ^ p * ∑ x, ‖b x‖ ^ p) :=
          mul_le_mul_of_nonneg_left h0 hη
      _ = c ^ p * (η * ∑ x, ‖b x‖ ^ p) := by ring
  calc muNorm L η p a ≤ (c ^ p * (η * ∑ x, ‖b x‖ ^ p)) ^ (1 / p) :=
        Real.rpow_le_rpow (realMap_sum_nonneg hη p a) h1 (by positivity)
    _ = c * muNorm L η p b := by
        rw [Real.mul_rpow (Real.rpow_nonneg hc _) (realMap_sum_nonneg hη p b),
          ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one, muNorm]

/-- Minkowski's inequality in `μ`: `|c| ≤ |a| + |b|` gives `‖c‖_{p,μ} ≤ ‖a‖_{p,μ} + ‖b‖_{p,μ}`
for `p ≥ 1`. -/
private lemma realMap_muNorm_tri {η p : ℝ} (hη : 0 ≤ η) (hp : 1 ≤ p) {a b c : Site L → ℂ}
    (habc : ∀ x, ‖c x‖ ≤ ‖a x‖ + ‖b x‖) :
    muNorm L η p c ≤ muNorm L η p a + muNorm L η p b := by
  have hp0 : 0 < p := by linarith
  have hS : ∀ g : Site L → ℝ, (∀ x, 0 ≤ g x) → 0 ≤ ∑ x, g x ^ p := fun g hg =>
    sum_nonneg fun x _ => Real.rpow_nonneg (hg x) _
  have hmono : muNorm L η p c ≤ (η * ∑ x, (‖a x‖ + ‖b x‖) ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (realMap_sum_nonneg hη p c)
      (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
        Real.rpow_le_rpow (norm_nonneg _) (habc x) hp0.le) hη) (by positivity)
  have hmk := Real.Lp_add_le_of_nonneg (s := univ) (f := fun x => ‖a x‖)
    (g := fun x => ‖b x‖) hp (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  refine hmono.trans ?_
  rw [Real.mul_rpow hη (hS _ fun x => add_nonneg (norm_nonneg _) (norm_nonneg _)), muNorm,
    muNorm, Real.mul_rpow hη (hS _ fun x => norm_nonneg _),
    Real.mul_rpow hη (hS _ fun x => norm_nonneg _), ← mul_add]
  exact mul_le_mul_of_nonneg_left hmk (Real.rpow_nonneg hη _)

/-- `‖ |a|^s ‖_{q,μ} = ‖a‖_{p,μ}^s` for `q s = p`. -/
private lemma realMap_muNorm_pow_norm {η p s q : ℝ} (hη : 0 ≤ η) (hs : 0 < s) (hq : 0 < q)
    (hqs : q * s = p) (a : Site L → ℂ) :
    muNorm L η q (fun x => ((‖a x‖ ^ s : ℝ) : ℂ)) = muNorm L η p a ^ s := by
  have hp : 0 < p := hqs ▸ mul_pos hq hs
  have e : ∀ x, ‖(((‖a x‖ ^ s : ℝ)) : ℂ)‖ ^ q = ‖a x‖ ^ p := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), mul_comm, hqs]
  simp only [muNorm, e]
  rw [← Real.rpow_mul (realMap_sum_nonneg hη p a)]
  congr 1
  rw [← hqs]
  field_simp

/-- Hölder's inequality for products in `μ`: `‖ab‖_{r,μ} ≤ ‖a‖_{p,μ}‖b‖_{q,μ}` for
`1/r = 1/p + 1/q`. -/
private lemma realMap_holder {η r p q : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (hp : 0 < p) (hq : 0 < q)
    (hrpq : 1 / r = 1 / p + 1 / q) (a b : Site L → ℂ) :
    muNorm L η r (fun x => a x * b x) ≤ muNorm L η p a * muNorm L η q b := by
  have hc : (p / r).HolderConjugate (q / r) := by
    refine ⟨?_, div_pos hp hr, div_pos hq hr⟩
    rw [inv_div, inv_div, inv_one]
    have : r / p + r / q = r * (1 / p + 1 / q) := by ring
    rw [this, ← hrpq, mul_one_div_cancel hr.ne']
  have h := hls_mu_holder hη hc (fun x => ((‖a x‖ ^ r : ℝ) : ℂ))
    (fun x => ((‖b x‖ ^ r : ℝ) : ℂ))
  rw [realMap_muNorm_pow_norm hη hr (div_pos hp hr) (div_mul_cancel₀ p hr.ne') a,
    realMap_muNorm_pow_norm hη hr (div_pos hq hr) (div_mul_cancel₀ q hr.ne') b,
    ← Real.mul_rpow (realMap_muNorm_nonneg hη a) (realMap_muNorm_nonneg hη b)] at h
  have hl : η * ∑ x, ‖(((‖a x‖ ^ r : ℝ)) : ℂ)‖ * ‖(((‖b x‖ ^ r : ℝ)) : ℂ)‖ =
      muNorm L η r (fun x => a x * b x) ^ r := by
    rw [realMap_muNorm_rpow hη hr]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [hl] at h
  exact (Real.rpow_le_rpow_iff (realMap_muNorm_nonneg hη _)
    (mul_nonneg (realMap_muNorm_nonneg hη a) (realMap_muNorm_nonneg hη b)) hr).1 h

/-- Interpolation in the output: `‖g‖_{4,μ} ≤ ‖g‖_{2,μ} + ‖g‖_{8,μ}`, from
`‖g‖_{4,μ}⁴ ≤ ‖g‖_{2,μ}^{4/3} ‖g‖_{8,μ}^{8/3}`. -/
private lemma realMap_interp {η : ℝ} (hη : 0 ≤ η) (g : Site L → ℂ) :
    muNorm L η 4 g ≤ muNorm L η 2 g + muNorm L η 8 g := by
  have hc : (3 / 2 : ℝ).HolderConjugate 3 := ⟨by norm_num, by norm_num, by norm_num⟩
  have h := hls_mu_holder hη hc (fun x => ((‖g x‖ ^ (4 / 3 : ℝ) : ℝ) : ℂ))
    (fun x => ((‖g x‖ ^ (8 / 3 : ℝ) : ℝ) : ℂ))
  rw [realMap_muNorm_pow_norm (p := 2) hη (by norm_num) (by norm_num) (by norm_num) g,
    realMap_muNorm_pow_norm (p := 8) hη (by norm_num) (by norm_num) (by norm_num) g] at h
  have hl : η * ∑ x, ‖(((‖g x‖ ^ (4 / 3 : ℝ) : ℝ)) : ℂ)‖ *
      ‖(((‖g x‖ ^ (8 / 3 : ℝ) : ℝ)) : ℂ)‖ = muNorm L η 4 g ^ (4 : ℝ) := by
    rw [realMap_muNorm_rpow hη (by norm_num)]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_add' (norm_nonneg _) (by norm_num)]
    norm_num
  rw [hl] at h
  set a := muNorm L η 2 g
  set b := muNorm L η 8 g
  have ha : 0 ≤ a := realMap_muNorm_nonneg hη g
  have hb : 0 ≤ b := realMap_muNorm_nonneg hη g
  set m := max a b
  have hm : 0 ≤ m := le_max_of_le_left ha
  have h2 : a ^ (4 / 3 : ℝ) * b ^ (8 / 3 : ℝ) ≤ m ^ (4 : ℝ) := by
    calc a ^ (4 / 3 : ℝ) * b ^ (8 / 3 : ℝ) ≤ m ^ (4 / 3 : ℝ) * m ^ (8 / 3 : ℝ) :=
          mul_le_mul (Real.rpow_le_rpow ha (le_max_left _ _) (by norm_num))
            (Real.rpow_le_rpow hb (le_max_right _ _) (by norm_num))
            (Real.rpow_nonneg hb _) (Real.rpow_nonneg hm _)
      _ = m ^ (4 : ℝ) := by rw [← Real.rpow_add' hm (by norm_num)]; norm_num
  have h3 := (Real.rpow_le_rpow_iff (realMap_muNorm_nonneg hη g) hm (by norm_num)).1
    (h.trans h2)
  exact h3.trans (max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha))

/-- `‖f̄‖_{p,μ} = ‖f‖_{p,μ}`. -/
private lemma realMap_muNorm_star {η p : ℝ} (f : Site L → ℂ) :
    muNorm L η p (fun x => star (f x)) = muNorm L η p f := by
  simp only [muNorm, norm_star]

end Norms

/-! ### Integral operators in `μ` -/

section Operators

variable {L : ℕ} [NeZero L]

/-- The integral operator in `μ` as a matrix-vector product: `K f = η (K *ᵥ f)`. -/
private lemma realMap_muApply_eq (η : ℝ) (K : Matrix (Site L) (Site L) ℂ) (f : Site L → ℂ) :
    muApply L η K f = (η : ℂ) • (K *ᵥ f) := by
  funext x
  simp [muApply, Matrix.mulVec, dotProduct]

/-- The operator of a weighted kernel: `(w K v) f = w · K(v f)`. -/
private lemma realMap_muApply_weighted (η : ℝ) (w v : Site L → ℝ)
    (K : Matrix (Site L) (Site L) ℂ) (f : Site L → ℂ) :
    muApply L η (weightedKernel L w v K) f =
      fun x => (w x : ℂ) * muApply L η K (fun y => (v y : ℂ) * f y) x := by
  funext x
  simp only [muApply, weightedKernel, Matrix.of_apply, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  ring

/-- The transpose of a weighted kernel: `(w K v)ᵀ = v Kᵀ w`. -/
private lemma realMap_weighted_transpose (w v : Site L → ℝ) (K : Matrix (Site L) (Site L) ℂ) :
    (weightedKernel L w v K)ᵀ = weightedKernel L v w Kᵀ := by
  ext x y
  simp only [Matrix.transpose_apply, weightedKernel, Matrix.of_apply]
  ring

/-- A bound for the transpose gives the same bound for the adjoint. -/
private lemma realMap_muBounded_conjTranspose {η p q C : ℝ} {K : Matrix (Site L) (Site L) ℂ}
    (h : MuBounded L η p q C Kᵀ) : MuBounded L η p q C Kᴴ := by
  intro g
  have e : muApply L η Kᴴ g =
      fun x => star (muApply L η Kᵀ (fun y => star (g y)) x) := by
    funext x
    simp only [muApply, Matrix.conjTranspose_apply, Matrix.transpose_apply, star_mul',
      star_sum, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  rw [e, realMap_muNorm_star]
  simpa only [realMap_muNorm_star] using h (fun y => star (g y))

/-- Duality in `μ`: if `Kᵀ` maps `L²(μ) → L⁴(μ)` with constant `C`, then `K` maps
`L^{4/3}(μ) → L²(μ)` with constant `C`. -/
private lemma realMap_dual {η C : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C) {K : Matrix (Site L) (Site L) ℂ}
    (h : MuBounded L η 2 4 C Kᵀ) : MuBounded L η (4 / 3) 2 C K := by
  intro f
  have hH := realMap_muBounded_conjTranspose h
  set g := muApply L η K f with hg
  have hadj := hls_mu_adjoint η K f g
  rw [← hg] at hadj
  have hsq : muNorm L η 2 g ^ 2 = ‖(η : ℂ) * ∑ x, star (g x) * g x‖ := by
    rw [← Real.rpow_two, realMap_muNorm_rpow hη (by norm_num)]
    have e : (η : ℂ) * ∑ x, star (g x) * g x = ((η * ∑ x, ‖g x‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
      push_cast
      congr 1
      refine sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Real.rpow_two]
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (realMap_sum_nonneg hη 2 g)]
  have hle : ‖(η : ℂ) * ∑ y, star (muApply L η Kᴴ g y) * f y‖ ≤
      η * ∑ y, ‖muApply L η Kᴴ g y‖ * ‖f y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) hη
    refine sum_congr rfl fun y _ => ?_
    rw [norm_mul, norm_star]
  have hc : (4 : ℝ).HolderConjugate (4 / 3) := ⟨by norm_num, by norm_num, by norm_num⟩
  have hhold := hls_mu_holder hη hc (muApply L η Kᴴ g) f
  have hb := hH g
  have hN2 := realMap_muNorm_nonneg (p := 2) hη g
  have hN43 := realMap_muNorm_nonneg (p := 4 / 3) hη f
  have key : muNorm L η 2 g * muNorm L η 2 g ≤ muNorm L η 2 g * (C * muNorm L η (4 / 3) f) := by
    calc muNorm L η 2 g * muNorm L η 2 g = muNorm L η 2 g ^ 2 := by ring
      _ ≤ muNorm L η 4 (muApply L η Kᴴ g) * muNorm L η (4 / 3) f := by
          rw [hsq, hadj]; exact hle.trans hhold
      _ ≤ C * muNorm L η 2 g * muNorm L η (4 / 3) f :=
          mul_le_mul_of_nonneg_right hb hN43
      _ = muNorm L η 2 g * (C * muNorm L η (4 / 3) f) := by ring
  rcases hN2.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hC hN43
  · exact le_of_mul_le_mul_left key hpos

end Operators

/-! ### The matrix `A + η·diag h − z` -/

section Matrices

variable {L : ℕ} [NeZero L]

/-- The hopping matrix is symmetric. -/
private lemma realMap_hopping_transpose : (hopping L)ᵀ = hopping L := by
  ext x y
  have h₁ : ∀ e : Site L, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site L, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring

/-- `A + η·diag h − z` has a unit determinant for `Im z > 0` and real `h`: its eigenvalues
`λ − z` with `λ` real have imaginary part `−Im z`. -/
private lemma realMap_isUnit_det (L : ℕ) [NeZero L] (z : ℂ) (hz : 0 < z.im)
    (h : Site L → ℝ) :
    IsUnit (hopping L + Matrix.diagonal (fun x => ((z.im * h x : ℝ) : ℂ)) - z • 1).det := by
  set H : Matrix (Site L) (Site L) ℂ :=
    hopping L + Matrix.diagonal (fun x => ((z.im * h x : ℝ) : ℂ)) with hHdef
  have hH : H.IsHermitian := hopping_isHermitian.add
    (Matrix.isHermitian_diagonal_of_self_adjoint _ (by
      funext x; simp [Complex.conj_ofReal]))
  rw [isUnit_iff_ne_zero]
  have e1 : H - z • 1 = -(Matrix.scalar (Site L) z - H) := by
    rw [neg_sub, Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
  rw [e1, Matrix.det_neg, ← Matrix.eval_charpoly, hH.charpoly_eq, Polynomial.eval_prod]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  intro h0
  have := congrArg Complex.im h0
  simp at this
  linarith

end Matrices

/-- `A + η·diag h − z` is invertible for `Im z > 0` and real `h`, with inverse `realKernel`. -/
theorem realKernel_mul (L : ℕ) [NeZero L] (z : ℂ) (hz : 0 < z.im) (h : Site L → ℝ) :
    (hopping L + Matrix.diagonal (fun x => ((z.im * h x : ℝ) : ℂ)) - z • 1) *
      realKernel L z h = 1 :=
  Matrix.mul_nonsing_inv _ (realMap_isUnit_det L z hz h)

/-- `A_h = (A_*⁻¹ + diag h)⁻¹` with `A_* = ηF` in Lemma 6 [fr:real]: for `Im z > 0` and real
`h`, `ηF` and `(ηF)⁻¹ + diag h` are invertible and `((ηF)⁻¹ + diag h)⁻¹ = η·realKernel`. -/
theorem realKernel_eq_inv (L : ℕ) [NeZero L] (z : ℂ) (hz : 0 < z.im) (h : Site L → ℝ) :
    IsUnit ((z.im : ℂ) • freeKernel L z).det ∧
      IsUnit (((z.im : ℂ) • freeKernel L z)⁻¹ + Matrix.diagonal (fun y => (h y : ℂ))).det ∧
      (((z.im : ℂ) • freeKernel L z)⁻¹ + Matrix.diagonal (fun y => (h y : ℂ)))⁻¹ =
        (z.im : ℂ) • realKernel L z h := by
  have hη : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz.ne'
  have hBF := hopping_sub_smul_mul_freeKernel (L := L) z hz.ne'
  set F := freeKernel L z
  set B : Matrix (Site L) (Site L) ℂ := hopping L - z • 1 with hB
  have hinv : ((z.im : ℂ) • F)⁻¹ = (z.im : ℂ)⁻¹ • B := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hBF, smul_smul, inv_mul_cancel₀ hη, one_smul]
  have hsum : ((z.im : ℂ) • F)⁻¹ + Matrix.diagonal (fun y => (h y : ℂ)) =
      (z.im : ℂ)⁻¹ • (hopping L + Matrix.diagonal (fun x => ((z.im * h x : ℝ) : ℂ)) - z • 1) := by
    rw [hinv, hB]
    have hd : Matrix.diagonal (fun y => (h y : ℂ)) =
        (z.im : ℂ)⁻¹ • Matrix.diagonal (fun x => ((z.im * h x : ℝ) : ℂ)) := by
      rw [← Matrix.diagonal_smul]
      congr 1
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
    rw [hd, ← smul_add]
    congr 1
    abel
  have hdetF : IsUnit F.det := Matrix.isUnit_det_of_left_inverse hBF
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_smul]
    exact (IsUnit.pow _ (isUnit_iff_ne_zero.2 hη)).mul hdetF
  · rw [hsum, Matrix.det_smul]
    exact (IsUnit.pow _ (isUnit_iff_ne_zero.2 (inv_ne_zero hη))).mul
      (realMap_isUnit_det L z hz h)
  · rw [hsum]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, realKernel_mul L z hz h, smul_smul,
      inv_mul_cancel₀ hη, one_smul]

/-! ### Identities, symmetry and the Hilbert bound -/

section Resolvent

variable {L : ℕ} [NeZero L]

/-- `realKernel` is a left inverse of `A + η·diag h − z`. -/
private lemma realMap_mul_left (z : ℂ) (hz : 0 < z.im) (h : Site L → ℝ) :
    realKernel L z h * (hopping L + Matrix.diagonal (fun x => ((z.im * h x : ℝ) : ℂ)) -
      z • 1) = 1 :=
  Matrix.nonsing_inv_mul _ (realMap_isUnit_det L z hz h)

/-- `G_hᵀ = G_h`. -/
private lemma realMap_transpose (z : ℂ) (h : Site L → ℝ) :
    (realKernel L z h)ᵀ = realKernel L z h := by
  rw [realKernel, Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_add,
    realMap_hopping_transpose, Matrix.diagonal_transpose, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- `F = G_0`. -/
private lemma realMap_freeKernel_eq (z : ℂ) (hz : 0 < z.im) :
    freeKernel L z = realKernel L z 0 := by
  rw [realKernel]
  simp only [Pi.zero_apply, mul_zero, Complex.ofReal_zero, Matrix.diagonal_zero, add_zero]
  exact (Matrix.inv_eq_right_inv (hopping_sub_smul_mul_freeKernel z hz.ne')).symm

/-- `Fᵀ = F`. -/
private lemma realMap_freeKernel_transpose (z : ℂ) (hz : 0 < z.im) :
    (freeKernel L z)ᵀ = freeKernel L z := by
  rw [realMap_freeKernel_eq z hz, realMap_transpose]

/-- `A_h = A_* − A_*[h]A_h` in `μ`. -/
private lemma realMap_eq_left (z : ℂ) (hz : 0 < z.im) (h : Site L → ℝ) (f : Site L → ℂ) :
    muApply L z.im (realKernel L z h) f = muApply L z.im (freeKernel L z) f -
      muApply L z.im (freeKernel L z)
        (fun y => (h y : ℂ) * muApply L z.im (realKernel L z h) f y) := by
  set F := freeKernel L z
  set G := realKernel L z h
  set D : Matrix (Site L) (Site L) ℂ := Matrix.diagonal (fun x => ((z.im * h x : ℝ) : ℂ))
    with hD
  set B : Matrix (Site L) (Site L) ℂ := hopping L - z • 1 with hB
  have hFB : F * B = 1 := mul_eq_one_comm.mp (hopping_sub_smul_mul_freeKernel z hz.ne')
  have hMG : (B + D) * G = 1 := by
    have := realKernel_mul L z hz h
    rwa [show hopping L + D - z • 1 = B + D by rw [hB]; abel] at this
  have key : G = F - F * D * G := by
    have e : F * ((B + D) * G) = F := by rw [hMG, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.mul_add, hFB, Matrix.add_mul, Matrix.one_mul] at e
    calc G = (G + F * D * G) - F * D * G := by abel
      _ = F - F * D * G := by rw [e]
  simp only [realMap_muApply_eq]
  have hv : (fun y => (h y : ℂ) * ((z.im : ℂ) • (G *ᵥ f)) y) = D *ᵥ (G *ᵥ f) := by
    funext y
    rw [hD, Matrix.mulVec_diagonal]
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← smul_sub, ← Matrix.sub_mulVec, ← key]

/-- `A_h = A_* − A_h[h]A_*` in `μ`. -/
private lemma realMap_eq_right (z : ℂ) (hz : 0 < z.im) (h : Site L → ℝ) (f : Site L → ℂ) :
    muApply L z.im (realKernel L z h) f = muApply L z.im (freeKernel L z) f -
      muApply L z.im (realKernel L z h)
        (fun y => (h y : ℂ) * muApply L z.im (freeKernel L z) f y) := by
  set F := freeKernel L z
  set G := realKernel L z h
  set D : Matrix (Site L) (Site L) ℂ := Matrix.diagonal (fun x => ((z.im * h x : ℝ) : ℂ))
    with hD
  set B : Matrix (Site L) (Site L) ℂ := hopping L - z • 1 with hB
  have hBF : B * F = 1 := hopping_sub_smul_mul_freeKernel z hz.ne'
  have hGM : G * (B + D) = 1 := by
    have := realMap_mul_left z hz h
    rwa [show hopping L + D - z • 1 = B + D by rw [hB]; abel] at this
  have key : G = F - G * D * F := by
    have e : (G * (B + D)) * F = F := by rw [hGM, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hBF, Matrix.mul_one] at e
    calc G = (G + G * D * F) - G * D * F := by abel
      _ = F - G * D * F := by rw [e]
  simp only [realMap_muApply_eq]
  have hv : (fun y => (h y : ℂ) * ((z.im : ℂ) • (F *ᵥ f)) y) = D *ᵥ (F *ᵥ f) := by
    funext y
    rw [hD, Matrix.mulVec_diagonal]
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← smul_sub, ← Matrix.sub_mulVec, ← key]

/-- The Hilbert bound `‖A_h‖_{2→2} ≤ 1`, from `Im ⟨g, (H_h − z) g⟩ = −η‖g‖²`. -/
private lemma realMap_hilbert (z : ℂ) (hz : 0 < z.im) (h : Site L → ℝ) :
    MuBounded L z.im 2 2 1 (realKernel L z h) := by
  intro f
  set η := z.im with hηdef
  set G := realKernel L z h
  set H : Matrix (Site L) (Site L) ℂ :=
    hopping L + Matrix.diagonal (fun x => ((z.im * h x : ℝ) : ℂ)) with hHdef
  have hH : H.IsHermitian := hopping_isHermitian.add
    (Matrix.isHermitian_diagonal_of_self_adjoint _ (by
      funext x; simp [Complex.conj_ofReal]))
  set g := muApply L η G f with hg
  have hMg : (H - z • 1) *ᵥ g = (η : ℂ) • f := by
    rw [hg, realMap_muApply_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, realKernel_mul L z hz h,
      Matrix.one_mulVec]
  set S : ℂ := star g ⬝ᵥ ((H - z • 1) *ᵥ g) with hS
  have hS1 : S = (η : ℂ) * (star g ⬝ᵥ f) := by
    rw [hS, hMg, dotProduct_smul, smul_eq_mul]
  have hS2 : S = star g ⬝ᵥ (H *ᵥ g) - z * ((∑ x, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hS, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    congr 2
    push_cast
    simp only [dotProduct, Pi.star_apply]
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  have hQ : (star g ⬝ᵥ (H *ᵥ g)).im = 0 := hH.im_star_dotProduct_mulVec_self g
  have hIm : S.im = -(η * ∑ x, ‖g x‖ ^ 2) := by
    rw [hS2, Complex.sub_im, hQ, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]
    ring
  have hN : muNorm L η 2 g ^ 2 = η * ∑ x, ‖g x‖ ^ 2 := by
    rw [← Real.rpow_two, realMap_muNorm_rpow hz.le (by norm_num)]
    simp only [Real.rpow_two]
  have hle : η * ∑ x, ‖g x‖ ^ 2 ≤ η * ∑ x, ‖g x‖ * ‖f x‖ := by
    have h1 : η * ∑ x, ‖g x‖ ^ 2 ≤ ‖S‖ := by
      rw [← neg_neg (η * ∑ x, ‖g x‖ ^ 2), ← hIm]
      exact (neg_le_abs _).trans (Complex.abs_im_le_norm S)
    refine h1.trans ?_
    rw [hS1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz.le]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) hz.le
    refine sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, norm_mul, norm_star]
  have hc : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hhold := hls_mu_holder hz.le hc g f
  have hN2 := realMap_muNorm_nonneg (p := 2) hz.le g
  have hNf := realMap_muNorm_nonneg (p := 2) hz.le f
  have key : muNorm L η 2 g * muNorm L η 2 g ≤ muNorm L η 2 g * muNorm L η 2 f := by
    calc muNorm L η 2 g * muNorm L η 2 g = muNorm L η 2 g ^ 2 := by ring
      _ ≤ _ := by rw [hN]; exact hle.trans hhold
  rw [one_mul]
  rcases hN2.eq_or_lt with h0 | hpos
  · rw [← h0]; exact hNf
  · exact le_of_mul_le_mul_left key hpos

end Resolvent

/-! ### The split at height `J` -/

section Split

variable {L : ℕ} [NeZero L]

/-- The large part `h₂ = h·1_{|h|>J}` of `h` at height `J = 16 C² R₀³` satisfies
`C‖h₂‖_{4/3,μ} ≤ 1/4` when `‖h‖_{2,μ} ≤ R₀`. -/
private lemma realMap_large {η C R₀ : ℝ} (hη : 0 ≤ η) (hC : 0 < C) (hR₀ : 0 < R₀)
    (h : Site L → ℝ) (hh : muNorm L η 2 (fun y => (h y : ℂ)) ≤ R₀) :
    C * muNorm L η (4 / 3)
      (fun y => ((if |h y| ≤ 16 * C ^ 2 * R₀ ^ 3 then 0 else h y : ℝ) : ℂ)) ≤ 1 / 4 := by
  set J : ℝ := 16 * C ^ 2 * R₀ ^ 3 with hJ
  have hJ0 : 0 < J := by positivity
  set h₂ : Site L → ℂ := fun y => ((if |h y| ≤ J then 0 else h y : ℝ) : ℂ) with hh₂
  have hpt : ∀ y, ‖h₂ y‖ ^ (4 / 3 : ℝ) ≤ J ^ (-(2 / 3) : ℝ) * ‖(h y : ℂ)‖ ^ (2 : ℝ) := by
    intro y
    simp only [hh₂, Complex.norm_real, Real.norm_eq_abs]
    split_ifs with hy
    · rw [abs_zero, Real.zero_rpow (by norm_num)]
      positivity
    · push Not at hy
      have hpos : 0 < |h y| := hJ0.trans hy
      have e : |h y| ^ (4 / 3 : ℝ) = |h y| ^ (-(2 / 3) : ℝ) * |h y| ^ (2 : ℝ) := by
        rw [← Real.rpow_add hpos]; norm_num
      rw [e]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hJ0 hy.le (by norm_num)) (by positivity)
  have hsum : η * ∑ y, ‖h₂ y‖ ^ (4 / 3 : ℝ) ≤ J ^ (-(2 / 3) : ℝ) * R₀ ^ (2 : ℝ) := by
    calc η * ∑ y, ‖h₂ y‖ ^ (4 / 3 : ℝ)
        ≤ η * ∑ y, J ^ (-(2 / 3) : ℝ) * ‖(h y : ℂ)‖ ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => hpt y) hη
      _ = J ^ (-(2 / 3) : ℝ) * muNorm L η 2 (fun y => (h y : ℂ)) ^ (2 : ℝ) := by
          rw [realMap_muNorm_rpow hη (by norm_num), ← mul_sum]; ring
      _ ≤ J ^ (-(2 / 3) : ℝ) * R₀ ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (realMap_muNorm_nonneg hη _) hh (by norm_num)) (by positivity)
  have hJr : J ^ (-(2 / 3) : ℝ) * R₀ ^ (2 : ℝ) = (1 / (4 * C)) ^ (4 / 3 : ℝ) := by
    have e1 : J = (4 * C) ^ (2 : ℝ) * R₀ ^ (3 : ℝ) := by
      rw [hJ, Real.rpow_two, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [e1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hR₀.le, one_div, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity)]
    have e2 : R₀ ^ ((3 : ℝ) * (-(2 / 3))) * R₀ ^ (2 : ℝ) = 1 := by
      rw [← Real.rpow_add hR₀]; norm_num
    calc (4 * C) ^ ((2 : ℝ) * (-(2 / 3))) * R₀ ^ ((3 : ℝ) * (-(2 / 3))) * R₀ ^ (2 : ℝ)
        = (4 * C) ^ ((2 : ℝ) * (-(2 / 3))) * (R₀ ^ ((3 : ℝ) * (-(2 / 3))) * R₀ ^ (2 : ℝ)) := by
          ring
      _ = (4 * C) ^ (-(4 / 3) : ℝ) := by rw [e2, mul_one]; norm_num
  have hN : muNorm L η (4 / 3) h₂ ≤ 1 / (4 * C) := by
    have h43 := realMap_muNorm_rpow (p := 4 / 3) hη (by norm_num) h₂
    rw [← (Real.rpow_le_rpow_iff (realMap_muNorm_nonneg hη _) (by positivity)
      (by norm_num : (0 : ℝ) < 4 / 3)), h43, ← hJr]
    exact hsum
  calc C * muNorm L η (4 / 3) h₂ ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left hN hC.le
    _ = 1 / 4 := by field_simp

/-- Absorption: from `‖A_*[h₂]‖_{8→8} ≤ 1/4` and `A_h = A_* − A_*[h₁]A_h − A_*[h₂]A_h`,
`‖A_h f‖_{8,μ} ≤ (4/3)(a + C J b)` whenever `‖A_* f‖_{8,μ} ≤ a` and `‖A_h f‖_{2,μ} ≤ b`. -/
private lemma realMap_absorb (z : ℂ) (hz : 0 < z.im) {C J : ℝ} (hC : 0 < C) (hJ : 0 ≤ J)
    (c1 : MuBounded L z.im (8 / 7) 8 C (freeKernel L z))
    (c3 : MuBounded L z.im 2 8 C (freeKernel L z)) (h : Site L → ℝ)
    (hsmall : C * muNorm L z.im (4 / 3)
      (fun y => ((if |h y| ≤ J then 0 else h y : ℝ) : ℂ)) ≤ 1 / 4)
    (f : Site L → ℂ) {a b : ℝ}
    (ha : muNorm L z.im 8 (muApply L z.im (freeKernel L z) f) ≤ a)
    (hb : muNorm L z.im 2 (muApply L z.im (realKernel L z h) f) ≤ b) :
    muNorm L z.im 8 (muApply L z.im (realKernel L z h) f) ≤ 4 / 3 * (a + C * J * b) := by
  set η := z.im
  have hη := hz.le
  set F := freeKernel L z
  set g := muApply L η (realKernel L z h) f with hg
  set h₁ : Site L → ℂ := fun y => ((if |h y| ≤ J then h y else 0 : ℝ) : ℂ) with hh₁
  set h₂ : Site L → ℂ := fun y => ((if |h y| ≤ J then 0 else h y : ℝ) : ℂ) with hh₂
  have hsplit : muApply L η F (fun y => (h y : ℂ) * g y) =
      muApply L η F (fun y => h₁ y * g y) + muApply L η F (fun y => h₂ y * g y) := by
    simp only [realMap_muApply_eq, ← smul_add, ← Matrix.mulVec_add]
    congr 2
    funext y
    simp only [hh₁, hh₂, Pi.add_apply]
    split_ifs <;> push_cast <;> ring
  have hid := realMap_eq_left z hz h f
  rw [← hg, hsplit] at hid
  have t1 : muNorm L η 8 g ≤ muNorm L η 8 (muApply L η F f) +
      muNorm L η 8 (muApply L η F (fun y => h₁ y * g y) +
        muApply L η F (fun y => h₂ y * g y)) := by
    refine realMap_muNorm_tri hη (by norm_num) fun x => ?_
    rw [congrFun hid x, Pi.sub_apply]
    exact norm_sub_le _ _
  have t2 : muNorm L η 8 (muApply L η F (fun y => h₁ y * g y) +
      muApply L η F (fun y => h₂ y * g y)) ≤
      muNorm L η 8 (muApply L η F (fun y => h₁ y * g y)) +
        muNorm L η 8 (muApply L η F (fun y => h₂ y * g y)) :=
    realMap_muNorm_tri hη (by norm_num) fun x => by rw [Pi.add_apply]; exact norm_add_le _ _
  have t3 : muNorm L η 8 (muApply L η F (fun y => h₁ y * g y)) ≤ C * (J * b) := by
    refine (c3 _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    refine (realMap_muNorm_le hη (by norm_num) hJ fun y => ?_).trans
      (mul_le_mul_of_nonneg_left hb hJ)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simp only [hh₁, Complex.norm_real, Real.norm_eq_abs]
    split_ifs with hy
    · exact hy
    · rw [abs_zero]; exact hJ
  have t4 : muNorm L η 8 (muApply L η F (fun y => h₂ y * g y)) ≤ 1 / 4 * muNorm L η 8 g := by
    refine (c1 _).trans ?_
    have hhol := realMap_holder (r := 8 / 7) (p := 4 / 3) (q := 8) hη (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h₂ g
    calc C * muNorm L η (8 / 7) (fun y => h₂ y * g y)
        ≤ C * (muNorm L η (4 / 3) h₂ * muNorm L η 8 g) :=
          mul_le_mul_of_nonneg_left hhol hC.le
      _ = (C * muNorm L η (4 / 3) h₂) * muNorm L η 8 g := by ring
      _ ≤ 1 / 4 * muNorm L η 8 g :=
          mul_le_mul_of_nonneg_right hsmall (realMap_muNorm_nonneg hη _)
  have hg0 := realMap_muNorm_nonneg (p := 8) hη g
  nlinarith

end Split

/-! ### Lemma 6 [fr:real], (12.8) [fr:pert] -/

section Close

variable {L : ℕ} [NeZero L]

/-- The first three bounds of (12.8) [fr:pert] at one `z` from the bounds of the free kernel, with
explicit constants built from `C`, `C_D`, `R₀` and the height `J = 16 C² R₀³`. -/
private lemma realMap_close (z : ℂ) (hz : 0 < z.im) {C CD R₀ : ℝ} (hC : 0 < C) (hR₀ : 0 < R₀)
    (c1 : MuBounded L z.im (8 / 7) 8 C (freeKernel L z))
    (c2 : MuBounded L z.im (4 / 3) 8 C (freeKernel L z))
    (c3 : MuBounded L z.im 2 8 C (freeKernel L z))
    (c6 : ∀ u : Site L,
      MuBounded L z.im 2 4 C (weightedKernel L 1 (colProfile L z u) (freeKernel L z)))
    (cD : ∀ x u : Site L, MuBounded L z.im 2 2 CD
      (weightedKernel L (colProfile L z x) (colProfile L z u) (freeKernel L z)))
    {J C₂₄ C₁ C₃ : ℝ} (hJdef : J = 16 * C ^ 2 * R₀ ^ 3)
    (h24 : C₂₄ = 1 + 4 / 3 * (C + C * J * 1)) (h1 : C₁ = C₂₄ + 4 / 3 * (C + C * J * C₂₄))
    (h3 : C₃ = C + C₁ * (R₀ * C))
    (h : Site L → ℝ) (hh : muNorm L z.im 2 (fun y => (h y : ℂ)) ≤ R₀) (x u : Site L) :
    MuBounded L z.im (4 / 3) 4 C₁ (realKernel L z h) ∧
      MuBounded L z.im 2 2 (CD + C * (R₀ * C₃))
        (weightedKernel L (colProfile L z x) (colProfile L z u) (realKernel L z h)) ∧
      MuBounded L z.im 2 4 C₃ (weightedKernel L 1 (colProfile L z u) (realKernel L z h)) := by
  subst hJdef h24 h1 h3
  set J := 16 * C ^ 2 * R₀ ^ 3 with hJdef
  set C₂₄ := 1 + 4 / 3 * (C + C * J * 1) with h24
  set C₁ := C₂₄ + 4 / 3 * (C + C * J * C₂₄) with h1
  set C₃ := C + C₁ * (R₀ * C) with h3
  set η := z.im with hηdef
  have hη := hz.le
  set F := freeKernel L z
  set G := realKernel L z h
  have hJ : 0 ≤ J := by positivity
  have hsmall := realMap_large hη hC hR₀ h hh
  have hC₂₄ : 0 ≤ C₂₄ := by positivity
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₃ : 0 ≤ C₃ := by positivity
  -- `2 → 4`
  have b24 : MuBounded L η 2 4 C₂₄ G := by
    intro f
    have hb := realMap_hilbert z hz h f
    rw [one_mul] at hb
    have h8 := realMap_absorb z hz hC hJ c1 c3 h hsmall f (c3 f) hb
    refine (realMap_interp hη _).trans ?_
    have := realMap_muNorm_nonneg (p := 2) hη f
    calc muNorm L η 2 (muApply L η G f) + muNorm L η 8 (muApply L η G f)
        ≤ muNorm L η 2 f + 4 / 3 * (C * muNorm L η 2 f + C * J * muNorm L η 2 f) :=
          add_le_add hb h8
      _ = C₂₄ * muNorm L η 2 f := by rw [h24]; ring
  -- `4/3 → 2`
  have b432 : MuBounded L η (4 / 3) 2 C₂₄ G := by
    refine realMap_dual hη hC₂₄ ?_
    rw [realMap_transpose]
    exact b24
  -- `4/3 → 4`
  have b434 : MuBounded L η (4 / 3) 4 C₁ G := by
    intro f
    have hb := b432 f
    have h8 := realMap_absorb z hz hC hJ c1 c3 h hsmall f (c2 f) hb
    refine (realMap_interp hη _).trans ?_
    calc muNorm L η 2 (muApply L η G f) + muNorm L η 8 (muApply L η G f)
        ≤ C₂₄ * muNorm L η (4 / 3) f +
            4 / 3 * (C * muNorm L η (4 / 3) f + C * J * (C₂₄ * muNorm L η (4 / 3) f)) :=
          add_le_add hb h8
      _ = C₁ * muNorm L η (4 / 3) f := by rw [h1]; ring
  -- single weight
  have bsingle : ∀ v : Site L,
      MuBounded L η 2 4 C₃ (weightedKernel L 1 (colProfile L z v) G) := by
    intro v f
    set φ : Site L → ℂ := fun y => (colProfile L z v y : ℂ) * f y
    have e1 : muApply L η (weightedKernel L 1 (colProfile L z v) G) f = muApply L η G φ := by
      rw [realMap_muApply_weighted]
      funext y
      simp only [Pi.one_apply, Complex.ofReal_one, one_mul, φ]
    have e2 : muApply L η (weightedKernel L 1 (colProfile L z v) F) f = muApply L η F φ := by
      rw [realMap_muApply_weighted]
      funext y
      simp only [Pi.one_apply, Complex.ofReal_one, one_mul, φ]
    rw [e1, realMap_eq_right z hz h φ]
    have hF := c6 v f
    rw [e2] at hF
    refine (realMap_muNorm_tri hη (by norm_num) fun y => norm_sub_le _ _).trans ?_
    have hG := b434 (fun y => (h y : ℂ) * muApply L η F φ y)
    have hhol := realMap_holder (r := 4 / 3) (p := 2) (q := 4) hη (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun y => (h y : ℂ)) (muApply L η F φ)
    have hN := realMap_muNorm_nonneg (p := 2) hη f
    have hN4 := realMap_muNorm_nonneg (p := 4) hη (muApply L η F φ)
    calc muNorm L η 4 (muApply L η F φ) +
          muNorm L η 4 (muApply L η G (fun y => (h y : ℂ) * muApply L η F φ y))
        ≤ C * muNorm L η 2 f + C₁ * (R₀ * (C * muNorm L η 2 f)) := by
          refine add_le_add hF (hG.trans (mul_le_mul_of_nonneg_left (hhol.trans ?_) hC₁))
          exact mul_le_mul hh hF hN4 hR₀.le
      _ = C₃ * muNorm L η 2 f := by rw [h3]; ring
  refine ⟨b434, ?_, bsingle u⟩
  -- double weight
  intro f
  set φ : Site L → ℂ := fun y => (colProfile L z u y : ℂ) * f y
  set ψ : Site L → ℂ := fun y => (h y : ℂ) * muApply L η G φ y
  have e1 : muApply L η (weightedKernel L (colProfile L z x) (colProfile L z u) G) f =
      fun y => (colProfile L z x y : ℂ) * muApply L η G φ y := realMap_muApply_weighted _ _ _ _ _
  have e2 : muApply L η (weightedKernel L (colProfile L z x) (colProfile L z u) F) f =
      fun y => (colProfile L z x y : ℂ) * muApply L η F φ y := realMap_muApply_weighted _ _ _ _ _
  have e3 : muApply L η (weightedKernel L (colProfile L z x) 1 F) ψ =
      fun y => (colProfile L z x y : ℂ) * muApply L η F ψ y := by
    rw [realMap_muApply_weighted]
    funext y
    simp only [Pi.one_apply, Complex.ofReal_one, one_mul, ψ]
  have e4 : muApply L η (weightedKernel L 1 (colProfile L z u) G) f = muApply L η G φ := by
    rw [realMap_muApply_weighted]
    funext y
    simp only [Pi.one_apply, Complex.ofReal_one, one_mul, φ]
  have hD := cD x u f
  rw [e2] at hD
  have hx : MuBounded L η (4 / 3) 2 C (weightedKernel L (colProfile L z x) 1 F) := by
    refine realMap_dual hη hC.le ?_
    rw [realMap_weighted_transpose, realMap_freeKernel_transpose z hz]
    exact c6 x
  have hX := hx ψ
  rw [e3] at hX
  have hS := bsingle u f
  rw [e4] at hS
  have hhol := realMap_holder (r := 4 / 3) (p := 2) (q := 4) hη (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun y => (h y : ℂ)) (muApply L η G φ)
  have hN := realMap_muNorm_nonneg (p := 2) hη f
  have hN4 := realMap_muNorm_nonneg (p := 4) hη (muApply L η G φ)
  rw [e1]
  have hid := realMap_eq_left z hz h φ
  refine (realMap_muNorm_tri (a := fun y => (colProfile L z x y : ℂ) * muApply L η F φ y)
    (b := fun y => (colProfile L z x y : ℂ) * muApply L η F ψ y) hη (by norm_num)
    fun y => ?_).trans ?_
  · rw [hid, Pi.sub_apply, mul_sub]
    exact norm_sub_le _ _
  calc muNorm L η 2 (fun y => (colProfile L z x y : ℂ) * muApply L η F φ y) +
        muNorm L η 2 (fun y => (colProfile L z x y : ℂ) * muApply L η F ψ y)
      ≤ CD * muNorm L η 2 f + C * (R₀ * (C₃ * muNorm L η 2 f)) := by
        refine add_le_add hD (hX.trans (mul_le_mul_of_nonneg_left (hhol.trans ?_) hC.le))
        exact mul_le_mul hh hS hN4 hR₀.le
    _ = (CD + C * (R₀ * C₃)) * muNorm L η 2 f := by ring

end Close

/-- The first three bounds of (12.8) [fr:pert] of Lemma 6 [fr:real] (no `ρ_u^{1/16}` weight)
for every `z` with `0 < η`, `|α| + η ≤ r₀` and `η²L ≥ 1`, every real `h` with `‖h‖_{2,μ} ≤ R₀`
and all centres `x, u`. -/
theorem realKernel_map : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ R₀ : ℝ, 0 < R₀ → ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (z : ℂ), 0 < z.im → |z.re| + z.im ≤ r₀ → 1 ≤ z.im ^ 2 * L →
    ∀ h : Site L → ℝ, muNorm L z.im 2 (fun y => (h y : ℂ)) ≤ R₀ → ∀ x u : Site L,
      MuBounded L z.im (4 / 3) 4 C (realKernel L z h) ∧
      MuBounded L z.im 2 2 C
        (weightedKernel L (colProfile L z x) (colProfile L z u) (realKernel L z h)) ∧
      MuBounded L z.im 2 4 C (weightedKernel L 1 (colProfile L z u) (realKernel L z h)) := by
  obtain ⟨rF, CF, hrF, hCF, hF⟩ := freeKernel_map
  obtain ⟨rD, CD, hrD, hCD, hD⟩ := freeKernel_map_double
  refine ⟨min rF rD, lt_min hrF hrD, fun R₀ hR₀ => ?_⟩
  set J := 16 * CF ^ 2 * R₀ ^ 3
  set C₂₄ := 1 + 4 / 3 * (CF + CF * J * 1)
  set C₁ := C₂₄ + 4 / 3 * (CF + CF * J * C₂₄)
  set C₃ := CF + C₁ * (R₀ * CF)
  set C₂ := CD + CF * (R₀ * C₃)
  have hJ : 0 ≤ J := by positivity
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₃ : 0 ≤ C₃ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂ + C₃, by positivity, fun L _ z hz hr hL h hh x u => ?_⟩
  have hrF' : |z.re| + z.im ≤ rF := hr.trans (min_le_left _ _)
  have hrD' : |z.re| + z.im ≤ rD := hr.trans (min_le_right _ _)
  obtain ⟨c1, c2, c3, -, -, c6⟩ := hF L z hz hrF' hL
  have c6' : ∀ v : Site L,
      MuBounded L z.im 2 4 CF (weightedKernel L 1 (colProfile L z v) (freeKernel L z)) := by
    intro v
    have := c6 v 0 ⟨le_rfl, by norm_num⟩
    simp only [Real.rpow_zero] at this
    exact this
  obtain ⟨b1, b2, b3⟩ := realMap_close (J := J) (C₂₄ := C₂₄) (C₁ := C₁) (C₃ := C₃) z hz hCF
    hR₀ c1 c2 c3 c6' (hD L z hz hrD' hL) rfl rfl rfl rfl h hh x u
  refine ⟨hls_muBounded_mono hz.le b1 (by linarith),
    hls_muBounded_mono hz.le b2 (by linarith), hls_muBounded_mono hz.le b3 (by linarith)⟩

end Anderson2D.Free
