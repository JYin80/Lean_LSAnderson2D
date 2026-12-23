module

public import Anderson2D.Unif.DynGenR

/-!
# The generator of F at order zero, (18.6)

For a real input, on the guard, the generator of `F = ‖RGξ‖⁴_{4,c}` at order zero with
coefficient `−1` on `F`, and its bracket.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists

noncomputable section

namespace Anderson2D.Unif

section Helpers

variable {l : ℕ} [NeZero l]

/-- The fourth power of `‖u‖_{4,c}` is `∑ c⁻¹ |u|⁴`, for positive weights `c`. -/
theorem dynGenF_wNorm4_pow (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (u : Site l → ℂ) :
    wNorm 4 c u ^ 4 = ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 := by
  have e : ∀ a, c a ^ (1 - (4 : ℝ) / 2) * ‖u a‖ ^ (4 : ℝ) = (c a)⁻¹ * ‖u a‖ ^ 4 := fun a => by
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hS : 0 ≤ ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (inv_nonneg.2 (hc a).le) (by positivity)
  unfold wNorm
  simp only [e]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

/-- `‖u‖_{4,c} ≥ 0`. -/
theorem dynGenF_wNorm4_nonneg (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (u : Site l → ℂ) :
    0 ≤ wNorm 4 c u :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The fourth power of `‖x‖_{4/3,c}` is the cube of `∑ c^{1/3} |x|^{4/3}`. -/
theorem dynGenF_wNorm43_pow (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (x : Site l → ℂ) :
    wNorm (4 / 3) c x ^ 4 = (∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ)) ^ 3 := by
  have hS : 0 ≤ ∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  unfold wNorm
  rw [show (1 - (4 / 3 : ℝ) / 2) = 1 / 3 by norm_num, show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num,
    ← Real.rpow_natCast, ← Real.rpow_mul hS, ← Real.rpow_natCast]
  norm_num

/-- `‖x‖_{4/3,c} ≥ 0`. -/
theorem dynGenF_wNorm43_nonneg (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (x : Site l → ℂ) :
    0 ≤ wNorm (4 / 3) c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- Weighted Hölder: `∑ |x_a||y_a| ≤ ‖x‖_{4/3,c} ‖y‖_{4,c}` for positive weights `c`. -/
theorem dynGenF_holder (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (x y : Site l → ℂ) :
    ∑ a, ‖x a‖ * ‖y a‖ ≤ wNorm (4 / 3) c x * wNorm 4 c y := by
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 :=
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩ : (4 : ℝ).HolderConjugate (4 / 3)).symm
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun a => c a ^ (1 / 4 : ℝ) * ‖x a‖) (g := fun a => c a ^ (-(1 / 4) : ℝ) * ‖y a‖)
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
  have h1 : ∀ a, (c a ^ (1 / 4 : ℝ) * ‖x a‖) ^ (4 / 3 : ℝ) =
      c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ) := fun a => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _),
      ← Real.rpow_mul (hc a).le]
    norm_num
  have h2 : ∀ a, (c a ^ (-(1 / 4) : ℝ) * ‖y a‖) ^ (4 : ℝ) =
      c a ^ (1 - (4 : ℝ) / 2) * ‖y a‖ ^ (4 : ℝ) := fun a => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _),
      ← Real.rpow_mul (hc a).le]
    norm_num
  have h3 : ∀ a, (c a ^ (1 / 4 : ℝ) * ‖x a‖) * (c a ^ (-(1 / 4) : ℝ) * ‖y a‖) =
      ‖x a‖ * ‖y a‖ := fun a => by
    have : c a ^ (1 / 4 : ℝ) * c a ^ (-(1 / 4) : ℝ) = 1 := by
      rw [← Real.rpow_add (hc a)]
      simp
    calc _ = (c a ^ (1 / 4 : ℝ) * c a ^ (-(1 / 4) : ℝ)) * (‖x a‖ * ‖y a‖) := by ring
      _ = _ := by rw [this, one_mul]
  simp only [h1, h2, h3] at hH
  exact hH

/-- A matrix `M` with `M − Mᴴ = 2i MᴴM` and `‖Mx‖_{4,c} ≤ A ‖x‖_{4/3,c}` satisfies
`‖Mx‖₂² ≤ A ‖x‖²_{4/3,c}`: `‖Mx‖₂² = Im x*Mx ≤ ‖x‖_{4/3,c} ‖Mx‖_{4,c}`. -/
theorem dynGenF_opSq {M : Matrix (Site l) (Site l) ℂ} (h : M - Mᴴ = (2 * Complex.I) • (Mᴴ * M))
    (c : Site l → ℝ) (hc : ∀ x, 0 < c x) {A : ℝ}
    (hA : ∀ x, wNorm 4 c (M *ᵥ x) ≤ A * wNorm (4 / 3) c x) (x : Site l → ℂ) :
    ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ A * wNorm (4 / 3) c x ^ 2 := by
  set S := ∑ a, ‖(M *ᵥ x) a‖ ^ 2 with hS
  set z := star x ⬝ᵥ (M *ᵥ x) with hz
  have hSz : (S : ℂ) = star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) := by
    have hsd : ∀ {ι : Type _} [Fintype ι] (v : ι → ℂ),
        star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := fun v => by
      push_cast
      exact Finset.sum_congr rfl fun a _ => by
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    rw [hS, ← hsd, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have hadj : star x ⬝ᵥ (Mᴴ *ᵥ x) = star z := by
    rw [hz, ← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec]
  have him : S = z.im := by
    have e : (2 * Complex.I) * (S : ℂ) = z - star z := by
      rw [hSz, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← h, sub_mulVec,
        dotProduct_sub, hadj]
    have e' := congrArg Complex.im e
    simp [Complex.mul_im] at e'
    linarith
  have hzle : z.im ≤ ∑ a, ‖x a‖ * ‖(M *ᵥ x) a‖ := by
    refine (Complex.im_le_norm z).trans ((norm_sum_le _ _).trans_eq ?_)
    exact Finset.sum_congr rfl fun a _ => by rw [norm_mul, Pi.star_apply, norm_star]
  have hW0 := dynGenF_wNorm43_nonneg c hc x
  calc S = z.im := him
    _ ≤ ∑ a, ‖x a‖ * ‖(M *ᵥ x) a‖ := hzle
    _ ≤ wNorm (4 / 3) c x * wNorm 4 c (M *ᵥ x) := dynGenF_holder c hc x (M *ᵥ x)
    _ ≤ wNorm (4 / 3) c x * (A * wNorm (4 / 3) c x) := mul_le_mul_of_nonneg_left (hA x) hW0
    _ = A * wNorm (4 / 3) c x ^ 2 := by ring

/-- `h = β/𝔪` gives `β = h 𝔪`. -/
theorem dynGenF_beta (d : RespData l) (hm : 0 < d.m) : d.β = d.h * d.m := by
  simp only [RespData.h]
  field_simp

/-- `C = R₀G'R₀` with `R₀ = diag √(hy)` and `G' = 𝔪G` (§9.1.9, (5.9)). -/
theorem dynGenF_C_eq (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) :
    d.C = rootR d * gPr d * rootR d := by
  have hh : 0 < d.h := div_pos hβ hm
  have hb := dynGenF_beta d hm
  ext a b
  simp only [RespData.C, rootR, gPr, of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul]
  have e1 : ∀ c : Site l, ((Real.sqrt (d.h * d.y c) : ℝ) : ℂ) =
      ((Real.sqrt d.h : ℝ) : ℂ) * ((Real.sqrt (d.y c) : ℝ) : ℂ) := fun c => by
    rw [Real.sqrt_mul hh.le, Complex.ofReal_mul]
  have hs : ((Real.sqrt d.h : ℝ) : ℂ) * ((Real.sqrt d.h : ℝ) : ℂ) = (d.h : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hh.le]
  rw [e1, e1, hb]
  push_cast
  linear_combination (-(d.m : ℂ) * d.G a b * ((Real.sqrt (d.y a) : ℝ) : ℂ) *
    ((Real.sqrt (d.y b) : ℝ) : ℂ)) * hs

/-- `|G'_xa|² = 𝔪 y_x y_a D_xa` (§9.1.9, (5.9)). -/
theorem dynGenF_Gp_sq (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (x a : Site l) : ‖gPr d x a‖ ^ 2 = d.m * d.y x * d.y a * d.D x a := by
  have hh : 0 < d.h := div_pos hβ hm
  have hb := dynGenF_beta d hm
  have hCn : ‖d.C x a‖ ^ 2 = d.β ^ 2 * d.y x * d.y a * ‖d.G x a‖ ^ 2 := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    rw [Real.sq_sqrt (hy x).le, Real.sq_sqrt (hy a).le]
    ring
  have hgn : ‖gPr d x a‖ ^ 2 = d.m ^ 2 * ‖d.G x a‖ ^ 2 := by
    simp only [gPr, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hm, mul_pow]
  have hyx := hy x
  have hya := hy a
  rw [hgn, RespData.D, hCn]
  simp only [RespData.mass]
  rw [hb]
  field_simp

/-- The noise insertion at order zero for an arbitrary input: the entry `x` of
`−G'[hyΞ_i]G'ξ` is `−∑_a c_a f_a Ξ(i)_a` with `f_a = G'_xa (G'ξ)_a / y_a`. -/
theorem dynGenF_noise_eq (d : RespData l) (hy : ∀ a, 0 < d.y a) (ξ : Site l → ℂ)
    (i x : Site l) :
    (noiseG d i *ᵥ ξ) x =
      -∑ a, ((d.mass a : ℝ) : ℂ) * (gPr d x a * (gPr d *ᵥ ξ) a / (d.y a : ℂ)) * d.ξ i a := by
  have hD : diagonal (fun a => ((d.h * d.y a : ℝ) : ℂ) * d.ξ i a) *ᵥ (gPr d *ᵥ ξ) =
      fun a => (((d.h * d.y a : ℝ) : ℂ) * d.ξ i a) * (gPr d *ᵥ ξ) a :=
    funext fun a => mulVec_diagonal _ _ a
  rw [noiseG, neg_mulVec, Pi.neg_apply, ← mulVec_mulVec, ← mulVec_mulVec, hD]
  congr 1
  change ∑ a, gPr d x a * ((((d.h * d.y a : ℝ) : ℂ) * d.ξ i a) * (gPr d *ᵥ ξ) a) = _
  refine Finset.sum_congr rfl fun a _ => ?_
  have hya : (d.y a : ℂ) ≠ 0 := by exact_mod_cast (hy a).ne'
  simp only [RespData.mass]
  push_cast
  field_simp

/-- The noise terms of `F` at order zero (§9.1.9, (18.6)): with `X_a = h y_a |(G'ξ)_a|²`
(that is `|z_a|²`) and the white-noise bound (5.14) (1), the quadratic terms of the generator
of `h ∑|g|⁴` are at most `6 (1−q)⁻² (∑ X) √(J ∑ X²/c)`, using `J₀ ≤ J`. -/
theorem dynGenF_noise_bound (d : RespData l) {q J : ℝ} (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (hq : q < 1)
    (hwhite : ∀ f : Site l → ℂ, ∑ j, ‖∑ a, (d.mass a : ℂ) * f a * d.ξ j a‖ ^ 2 ≤
      (∑ a, d.mass a * ‖f a‖ ^ 2) / (d.m * (1 - q) ^ 2))
    (hJ : ∀ x, ∑ a, d.mass a * d.D x a ^ 2 ≤ J) (ξ : Site l → ℂ) (X : Site l → ℝ)
    (hX : ∀ a, X a = d.h * d.y a * ‖(gPr d *ᵥ ξ) a‖ ^ 2) :
    d.h * ∑ x, (2 * ‖(gPr d *ᵥ ξ) x‖ ^ 2 * (∑ i, ‖(noiseG d i *ᵥ ξ) x‖ ^ 2) +
        ∑ i, (2 * (star ((gPr d *ᵥ ξ) x) * (noiseG d i *ᵥ ξ) x).re) ^ 2) ≤
      6 * ((1 - q) ^ 2)⁻¹ * ((∑ a, X a) * Real.sqrt ((∑ a, X a ^ 2 / d.mass a) * J)) := by
  set g := gPr d *ᵥ ξ with hg
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have h1q : 0 < 1 - q := sub_pos.2 hq
  have hX0 : ∀ a, 0 ≤ X a := fun a => by
    rw [hX a]
    exact mul_nonneg (mul_nonneg hh.le (hy a).le) (sq_nonneg _)
  have hD0 : ∀ x a, 0 ≤ d.D x a := fun x a =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (hmass x).le) (hmass a).le)
  set T := ∑ a, X a ^ 2 / d.mass a with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hmass a).le
  -- the noise of the entry `x`, by (5.14) (1)
  have hn : ∀ x, ∑ i, ‖(noiseG d i *ᵥ ξ) x‖ ^ 2 ≤
      d.y x * (∑ a, d.D x a * X a) / (1 - q) ^ 2 := by
    intro x
    have hw := hwhite (fun a => gPr d x a * g a / (d.y a : ℂ))
    have e1 : ∀ i, ‖(noiseG d i *ᵥ ξ) x‖ =
        ‖∑ a, (d.mass a : ℂ) * (gPr d x a * g a / (d.y a : ℂ)) * d.ξ i a‖ := fun i => by
      rw [dynGenF_noise_eq d hy ξ i x, norm_neg]
    simp only [e1]
    refine hw.trans (le_of_eq ?_)
    have e2 : ∑ a, d.mass a * ‖gPr d x a * g a / (d.y a : ℂ)‖ ^ 2 =
        d.m * d.y x * ∑ a, d.D x a * X a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hya := hy a
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hya, div_pow,
        mul_pow, dynGenF_Gp_sq d hm hβ hy x a, hX a]
      simp only [RespData.mass]
      field_simp
    rw [e2]
    have := hm.ne'
    field_simp
  -- one coordinate
  have hpt : ∀ x, 2 * ‖g x‖ ^ 2 * (∑ i, ‖(noiseG d i *ᵥ ξ) x‖ ^ 2) +
      ∑ i, (2 * (star (g x) * (noiseG d i *ᵥ ξ) x).re) ^ 2 ≤
        6 * ‖g x‖ ^ 2 * ∑ i, ‖(noiseG d i *ᵥ ξ) x‖ ^ 2 := by
    intro x
    have h4 : ∀ i, (2 * (star (g x) * (noiseG d i *ᵥ ξ) x).re) ^ 2 ≤
        4 * (‖g x‖ ^ 2 * ‖(noiseG d i *ᵥ ξ) x‖ ^ 2) := fun i => by
      have h := Complex.abs_re_le_norm (star (g x) * (noiseG d i *ᵥ ξ) x)
      rw [norm_mul, norm_star] at h
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, mul_pow] at h2
      nlinarith
    calc 2 * ‖g x‖ ^ 2 * (∑ i, ‖(noiseG d i *ᵥ ξ) x‖ ^ 2) +
          ∑ i, (2 * (star (g x) * (noiseG d i *ᵥ ξ) x).re) ^ 2
        ≤ 2 * ‖g x‖ ^ 2 * (∑ i, ‖(noiseG d i *ᵥ ξ) x‖ ^ 2) +
          ∑ i, 4 * (‖g x‖ ^ 2 * ‖(noiseG d i *ᵥ ξ) x‖ ^ 2) :=
          add_le_add_right (Finset.sum_le_sum fun i _ => h4 i) _
      _ = 6 * ‖g x‖ ^ 2 * ∑ i, ‖(noiseG d i *ᵥ ξ) x‖ ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
  have hsum : ∀ x, d.h * (2 * ‖g x‖ ^ 2 * (∑ i, ‖(noiseG d i *ᵥ ξ) x‖ ^ 2) +
      ∑ i, (2 * (star (g x) * (noiseG d i *ᵥ ξ) x).re) ^ 2) ≤
        6 * ((1 - q) ^ 2)⁻¹ * (X x * ∑ a, d.D x a * X a) := by
    intro x
    calc d.h * (2 * ‖g x‖ ^ 2 * (∑ i, ‖(noiseG d i *ᵥ ξ) x‖ ^ 2) +
          ∑ i, (2 * (star (g x) * (noiseG d i *ᵥ ξ) x).re) ^ 2)
        ≤ d.h * (6 * ‖g x‖ ^ 2 * ∑ i, ‖(noiseG d i *ᵥ ξ) x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hpt x) hh.le
      _ ≤ d.h * (6 * ‖g x‖ ^ 2 * (d.y x * (∑ a, d.D x a * X a) / (1 - q) ^ 2)) := by
          gcongr
          exact hn x
      _ = 6 * ((1 - q) ^ 2)⁻¹ * (X x * ∑ a, d.D x a * X a) := by
          rw [hX x]
          field_simp
  -- Cauchy–Schwarz in `a`, with `J₀ ≤ J`
  have hCS : ∀ x, ∑ a, d.D x a * X a ≤ Real.sqrt (T * J) := fun x => by
    have h2 : (∑ a, d.D x a * X a) ^ 2 ≤ (∑ a, X a ^ 2 / d.mass a) *
        ∑ a, d.mass a * d.D x a ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun a _ => div_nonneg (sq_nonneg _) (hmass a).le)
        (fun a _ => mul_nonneg (hmass a).le (sq_nonneg _)) fun a _ => le_of_eq (by
          have := (hmass a).ne'
          field_simp)
    exact (le_abs_self _).trans (Real.abs_le_sqrt (h2.trans
      (mul_le_mul_of_nonneg_left (hJ x) hT0)))
  calc d.h * ∑ x, (2 * ‖g x‖ ^ 2 * (∑ i, ‖(noiseG d i *ᵥ ξ) x‖ ^ 2) +
        ∑ i, (2 * (star (g x) * (noiseG d i *ᵥ ξ) x).re) ^ 2)
      = ∑ x, d.h * (2 * ‖g x‖ ^ 2 * (∑ i, ‖(noiseG d i *ᵥ ξ) x‖ ^ 2) +
        ∑ i, (2 * (star (g x) * (noiseG d i *ᵥ ξ) x).re) ^ 2) := Finset.mul_sum _ _ _
    _ ≤ ∑ x, 6 * ((1 - q) ^ 2)⁻¹ * (X x * ∑ a, d.D x a * X a) :=
        Finset.sum_le_sum fun x _ => hsum x
    _ ≤ ∑ x, 6 * ((1 - q) ^ 2)⁻¹ * (X x * Real.sqrt (T * J)) :=
        Finset.sum_le_sum fun x _ => by
          have := hX0 x
          have := hCS x
          gcongr
    _ = 6 * ((1 - q) ^ 2)⁻¹ * ((∑ a, X a) * Real.sqrt (T * J)) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- A symmetric matrix moves across the bilinear pairing. -/
theorem dynGenF_pair {M : Matrix (Site l) (Site l) ℂ} (hM : Mᵀ = M) (u w : Site l → ℂ) :
    u ⬝ᵥ (M *ᵥ w) = (M *ᵥ u) ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM]

/-- With `X_a = h y_a |g_a|²` and `v_a = (X_a/c_a) √(h y_a) ḡ_a`, one has `R₀v_a = h |g_a|² ḡ_a`
for `g = G'ξ` (§9.1.9). -/
theorem dynGenF_ut (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (ξ : Site l → ℂ) (X : Site l → ℝ) (hX : ∀ a, X a = d.h * d.y a * ‖(gPr d *ᵥ ξ) a‖ ^ 2)
    (v : Site l → ℂ) (hv : ∀ a, v a = ((X a / d.mass a : ℝ) : ℂ) *
      ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) * star ((gPr d *ᵥ ξ) a)) (x : Site l) :
    (rootR d *ᵥ v) x =
      ((d.h * ‖(gPr d *ᵥ ξ) x‖ ^ 2 : ℝ) : ℂ) * star ((gPr d *ᵥ ξ) x) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hS2 : Real.sqrt (d.h * d.y x) ^ 2 = d.h * d.y x := Real.sq_sqrt (mul_pos hh (hy x)).le
  have hr : Real.sqrt (d.h * d.y x) * (X x / d.mass x * Real.sqrt (d.h * d.y x)) =
      d.h * ‖(gPr d *ᵥ ξ) x‖ ^ 2 := by
    have hyx := (hy x).ne'
    have hhx := hh.ne'
    calc Real.sqrt (d.h * d.y x) * (X x / d.mass x * Real.sqrt (d.h * d.y x))
        = Real.sqrt (d.h * d.y x) ^ 2 * (X x / d.mass x) := by ring
      _ = (d.h * d.y x) * (d.h * d.y x * ‖(gPr d *ᵥ ξ) x‖ ^ 2 / (d.h * d.y x ^ 2)) := by
        rw [hS2, hX x]
        rfl
      _ = d.h * ‖(gPr d *ᵥ ξ) x‖ ^ 2 := by field_simp
  rw [rootR, mulVec_diagonal, hv x, ← hr]
  push_cast
  ring

/-- The drift term of `F` at order zero (§9.1.9, (18.6)): with `X_a = h y_a |(G'ξ)_a|²`,
`v_a = (X_a/c_a) √(h y_a) conj (G'ξ)_a` (so that `R₀v_a = h|g_a|² ḡ_a`), `C = R₀G'R₀` symmetric
and `‖Cx‖₂ ≤ 𝒜 ‖x‖_{4/3,c}`, `‖𝒱‖ ≤ t₂`: the drift insertion of `h ∑|g|⁴` is at most
`4 𝒜 ‖v‖_{4/3,c} t₂ (∑ X)^{1/2}`. -/
theorem dynGenF_drift_bound (d : RespData l) {Ac t₂ : ℝ} (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (hGs : d.Gᵀ = d.G) (hAc : 0 ≤ Ac) (ht₂ : 0 ≤ t₂)
    (hV : OpNormLe d.Vc t₂)
    (hC : ∀ x, ∑ a, ‖(d.C *ᵥ x) a‖ ^ 2 ≤ (Ac * wNorm (4 / 3) d.mass x) ^ 2)
    (ξ : Site l → ℂ) (X : Site l → ℝ) (hX : ∀ a, X a = d.h * d.y a * ‖(gPr d *ᵥ ξ) a‖ ^ 2)
    (v : Site l → ℂ) (hv : ∀ a, v a = ((X a / d.mass a : ℝ) : ℂ) *
      ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) * star ((gPr d *ᵥ ξ) a)) :
    d.h * ∑ x, 2 * ‖(gPr d *ᵥ ξ) x‖ ^ 2 *
        (2 * (star ((gPr d *ᵥ ξ) x) * (driftG d *ᵥ ξ) x).re) ≤
      4 * (Ac * wNorm (4 / 3) d.mass v) * (t₂ * Real.sqrt (∑ a, X a)) := by
  set g := gPr d *ᵥ ξ with hg
  have hh : 0 < d.h := div_pos hβ hm
  have hS2 : ∀ a, Real.sqrt (d.h * d.y a) ^ 2 = d.h * d.y a := fun a =>
    Real.sq_sqrt (mul_pos hh (hy a)).le
  have hGp : (gPr d)ᵀ = gPr d := by rw [gPr, transpose_smul, hGs]
  set ut : Site l → ℂ := rootR d *ᵥ v with hut
  set z : Site l → ℂ := rootR d *ᵥ g with hz
  set w : Site l → ℂ := driftG d *ᵥ ξ with hw
  -- `R₀ v = h |g|² ḡ`
  have hut' : ∀ x, ut x = ((d.h * ‖g x‖ ^ 2 : ℝ) : ℂ) * star (g x) := fun x =>
    dynGenF_ut d hm hβ hy ξ X hX v hv x
  -- the real part of the drift term
  have hA2 : d.h * ∑ x, 2 * ‖g x‖ ^ 2 * (2 * (star (g x) * w x).re) =
      4 * (∑ x, ut x * w x).re := by
    rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : ut x * w x = ((d.h * ‖g x‖ ^ 2 : ℝ) : ℂ) * (star (g x) * w x) := by
      rw [hut' x]
      ring
    rw [e, Complex.re_ofReal_mul]
    ring
  -- `∑ ut w = (Cv)·(𝒱z)`
  have hA3 : ∑ x, ut x * w x = (d.C *ᵥ v) ⬝ᵥ (d.Vc *ᵥ z) := by
    have hw' : w = gPr d *ᵥ (rootR d *ᵥ (d.Vc *ᵥ z)) := by
      rw [hw, hz, hg, driftG]
      simp only [← mulVec_mulVec]
    have hD : rootR d *ᵥ (gPr d *ᵥ ut) = d.C *ᵥ v := by
      rw [hut, dynGenF_C_eq d hm hβ]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    change ut ⬝ᵥ w = _
    rw [hw', dynGenF_pair hGp, ← hD]
    exact dynGenR_diag_pair _ _ _
  -- the bound
  set P := d.C *ᵥ v with hP
  set q := d.Vc *ᵥ z with hq
  have hz2 : ∑ a, ‖z a‖ ^ 2 = ∑ a, X a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hz, rootR, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, hS2, hX a]
  have hX0 : 0 ≤ ∑ a, X a := Finset.sum_nonneg fun a _ => by
    rw [hX a]
    exact mul_nonneg (mul_nonneg hh.le (hy a).le) (sq_nonneg _)
  have hW0 := dynGenF_wNorm43_nonneg d.mass (fun a => mul_pos hh (pow_pos (hy a) 2)) v
  have hPq : ∑ a, ‖P a‖ * ‖q a‖ ≤ Ac * wNorm (4 / 3) d.mass v * (t₂ * Real.sqrt (∑ a, X a)) := by
    have hCS : (∑ a, ‖P a‖ * ‖q a‖) ^ 2 ≤ (∑ a, ‖P a‖ ^ 2) * ∑ a, ‖q a‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h1 : ∑ a, ‖P a‖ ^ 2 ≤ (Ac * wNorm (4 / 3) d.mass v) ^ 2 := hC v
    have h2 : ∑ a, ‖q a‖ ^ 2 ≤ t₂ ^ 2 * ∑ a, X a := by
      rw [← hz2]
      exact hV z
    have hb : 0 ≤ Ac * wNorm (4 / 3) d.mass v * (t₂ * Real.sqrt (∑ a, X a)) :=
      mul_nonneg (mul_nonneg hAc hW0) (mul_nonneg ht₂ (Real.sqrt_nonneg _))
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ hb)
    calc (∑ a, ‖P a‖ * ‖q a‖) ^ 2 ≤ (∑ a, ‖P a‖ ^ 2) * ∑ a, ‖q a‖ ^ 2 := hCS
      _ ≤ (Ac * wNorm (4 / 3) d.mass v) ^ 2 * (t₂ ^ 2 * ∑ a, X a) :=
          mul_le_mul h1 h2 (Finset.sum_nonneg fun a _ => sq_nonneg _) (sq_nonneg _)
      _ = (Ac * wNorm (4 / 3) d.mass v * (t₂ * Real.sqrt (∑ a, X a))) ^ 2 := by
          have h := Real.sq_sqrt hX0
          linear_combination (-(Ac * wNorm (4 / 3) d.mass v) ^ 2 * t₂ ^ 2) * h
  rw [hA2, hA3]
  have hre : ((P ⬝ᵥ q).re) ≤ ∑ a, ‖P a‖ * ‖q a‖ := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans_eq ?_)
    exact Finset.sum_congr rfl fun a _ => norm_mul _ _
  linarith

/-- The bracket of `F` at order zero (§9.1.9, (18.6)): with `X`, `v` as in `dynGenF_drift_bound`
and `‖Cv‖_{4,c} ≤ W`, the bracket rate of `h ∑|g|⁴` is at most
`16 (1−q)⁻² 𝔪⁻¹ (∑ X²/c)^{1/2} W²`, by the white-noise bound (5.14) (1) and Cauchy–Schwarz. -/
theorem dynGenF_bracket_bound (d : RespData l) {q Wv : ℝ} (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (hq : q < 1) (hGs : d.Gᵀ = d.G)
    (hwhite : ∀ f : Site l → ℂ, ∑ j, ‖∑ a, (d.mass a : ℂ) * f a * d.ξ j a‖ ^ 2 ≤
      (∑ a, d.mass a * ‖f a‖ ^ 2) / (d.m * (1 - q) ^ 2))
    (ξ : Site l → ℂ) (X : Site l → ℝ) (hX : ∀ a, X a = d.h * d.y a * ‖(gPr d *ᵥ ξ) a‖ ^ 2)
    (v : Site l → ℂ) (hv : ∀ a, v a = ((X a / d.mass a : ℝ) : ℂ) *
      ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) * star ((gPr d *ᵥ ξ) a))
    (hCW : wNorm 4 d.mass (d.C *ᵥ v) ≤ Wv) :
    ∑ i, (4 * d.h * ∑ x, ‖(gPr d *ᵥ ξ) x‖ ^ 2 *
        (star ((gPr d *ᵥ ξ) x) * (noiseG d i *ᵥ ξ) x).re) ^ 2 ≤
      16 * (((1 - q) ^ 2)⁻¹ / d.m) * (Real.sqrt (∑ a, X a ^ 2 / d.mass a) * Wv ^ 2) := by
  set g := gPr d *ᵥ ξ with hg
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have h1q : 0 < 1 - q := sub_pos.2 hq
  have hS2 : ∀ a, Real.sqrt (d.h * d.y a) ^ 2 = d.h * d.y a := fun a =>
    Real.sq_sqrt (mul_pos hh (hy a)).le
  have hGp : (gPr d)ᵀ = gPr d := by rw [gPr, transpose_smul, hGs]
  have hsym : ∀ x a, gPr d x a = gPr d a x := fun x a => by
    have := transpose_apply (gPr d) x a
    rwa [hGp] at this
  set ut : Site l → ℂ := rootR d *ᵥ v with hut
  have hut' : ∀ x, ut x = ((d.h * ‖g x‖ ^ 2 : ℝ) : ℂ) * star (g x) := fun x =>
    dynGenF_ut d hm hβ hy ξ X hX v hv x
  have hD : rootR d *ᵥ (gPr d *ᵥ ut) = d.C *ᵥ v := by
    rw [hut, dynGenF_C_eq d hm hβ]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  set f : Site l → ℂ := fun a => g a * (gPr d *ᵥ ut) a / (d.y a : ℂ) with hf
  set T := ∑ a, X a ^ 2 / d.mass a with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hmass a).le
  -- the pairing of `R₀v` with the noise, as a white-noise sum
  have hN : ∀ i, ∑ x, ut x * (noiseG d i *ᵥ ξ) x = -∑ a, (d.mass a : ℂ) * f a * d.ξ i a := by
    intro i
    simp only [dynGenF_noise_eq d hy ξ i, mul_neg, Finset.sum_neg_distrib]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hya : (d.y a : ℂ) ≠ 0 := by exact_mod_cast (hy a).ne'
    have e : (gPr d *ᵥ ut) a = ∑ x, gPr d x a * ut x :=
      Finset.sum_congr rfl fun x _ => by rw [hsym x a]
    rw [hf]
    simp only [e, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp
    rw [hg]
    ring
  have hbr : ∀ i, 4 * d.h * ∑ x, ‖g x‖ ^ 2 * (star (g x) * (noiseG d i *ᵥ ξ) x).re =
      4 * (∑ x, ut x * (noiseG d i *ᵥ ξ) x).re := by
    intro i
    rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : ut x * (noiseG d i *ᵥ ξ) x =
        ((d.h * ‖g x‖ ^ 2 : ℝ) : ℂ) * (star (g x) * (noiseG d i *ᵥ ξ) x) := by
      rw [hut' x]
      ring
    rw [e, Complex.re_ofReal_mul]
    ring
  -- the white-noise sum equals `Y = ∑ X |Cv|²/c`
  have hCv : ∀ a, ‖(d.C *ᵥ v) a‖ ^ 2 = d.h * d.y a * ‖(gPr d *ᵥ ut) a‖ ^ 2 := fun a => by
    rw [← hD, rootR, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, hS2]
  have hY : ∑ a, d.mass a * ‖f a‖ ^ 2 = ∑ a, X a * ‖(d.C *ᵥ v) a‖ ^ 2 / d.mass a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hya := hy a
    rw [hf]
    simp only []
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hya, div_pow, mul_pow,
      hCv a, hX a]
    simp only [RespData.mass]
    have := hh.ne'
    field_simp
  -- Cauchy–Schwarz and the guard
  have hYb : ∑ a, X a * ‖(d.C *ᵥ v) a‖ ^ 2 / d.mass a ≤ Real.sqrt T * Wv ^ 2 := by
    have h2 : (∑ a, X a * ‖(d.C *ᵥ v) a‖ ^ 2 / d.mass a) ^ 2 ≤
        (∑ a, X a ^ 2 / d.mass a) * ∑ a, ‖(d.C *ᵥ v) a‖ ^ 4 / d.mass a :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun a _ => div_nonneg (sq_nonneg _) (hmass a).le)
        (fun a _ => div_nonneg (by positivity) (hmass a).le) fun a _ => le_of_eq (by
          have := (hmass a).ne'
          field_simp)
    have h4 : ∑ a, ‖(d.C *ᵥ v) a‖ ^ 4 / d.mass a = wNorm 4 d.mass (d.C *ᵥ v) ^ 4 := by
      rw [dynGenF_wNorm4_pow d.mass hmass]
      exact Finset.sum_congr rfl fun a _ => by rw [div_eq_inv_mul]
    have h5 : wNorm 4 d.mass (d.C *ᵥ v) ^ 4 ≤ Wv ^ 4 :=
      pow_le_pow_left₀ (dynGenF_wNorm4_nonneg d.mass hmass _) hCW 4
    have hb : 0 ≤ Real.sqrt T * Wv ^ 2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ hb)
    rw [h4] at h2
    calc _ ≤ T * wNorm 4 d.mass (d.C *ᵥ v) ^ 4 := h2
      _ ≤ T * Wv ^ 4 := mul_le_mul_of_nonneg_left h5 hT0
      _ = (Real.sqrt T * Wv ^ 2) ^ 2 := by
          have h := Real.sq_sqrt hT0
          linear_combination (-Wv ^ 4) * h
  -- assemble
  have hwf := hwhite f
  rw [hY] at hwf
  have hnorm : ∀ i, (4 * (∑ x, ut x * (noiseG d i *ᵥ ξ) x).re) ^ 2 ≤
      16 * ‖∑ a, (d.mass a : ℂ) * f a * d.ξ i a‖ ^ 2 := fun i => by
    have h1 := Complex.abs_re_le_norm (∑ x, ut x * (noiseG d i *ᵥ ξ) x)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, hN i, norm_neg] at h2
    rw [hN i, mul_pow]
    nlinarith
  calc ∑ i, (4 * d.h * ∑ x, ‖g x‖ ^ 2 * (star (g x) * (noiseG d i *ᵥ ξ) x).re) ^ 2
      = ∑ i, (4 * (∑ x, ut x * (noiseG d i *ᵥ ξ) x).re) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [hbr i]
    _ ≤ ∑ i, 16 * ‖∑ a, (d.mass a : ℂ) * f a * d.ξ i a‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hnorm i
    _ = 16 * ∑ i, ‖∑ a, (d.mass a : ℂ) * f a * d.ξ i a‖ ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ 16 * ((∑ a, X a * ‖(d.C *ᵥ v) a‖ ^ 2 / d.mass a) / (d.m * (1 - q) ^ 2)) := by
        gcongr
    _ ≤ 16 * ((Real.sqrt T * Wv ^ 2) / (d.m * (1 - q) ^ 2)) := by
        gcongr
    _ = 16 * (((1 - q) ^ 2)⁻¹ / d.m) * (Real.sqrt T * Wv ^ 2) := by
        field_simp

/-- `c^{1/3} (r³/c)^{4/3} = r⁴/c` for `c > 0`, `r ≥ 0`. -/
theorem dynGenF_term43 {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    c ^ (1 / 3 : ℝ) * (r ^ 3 / c) ^ (4 / 3 : ℝ) = r ^ 4 / c := by
  have h1 : (r ^ 3) ^ (4 / 3 : ℝ) = r ^ 4 := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_mul hr]
    norm_num
  have h2 : c ^ (4 / 3 : ℝ) = c ^ (1 / 3 : ℝ) * c := by
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add_one hc.ne']
  have h3 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
  rw [Real.div_rpow (pow_nonneg hr 3) hc.le, h1, h2]
  field_simp

/-- `|z_a|² = h y_a |(G'ξ)_a|²` for the order-zero output `z = R₀G'ξ` (§9.1.9). -/
theorem dynGenF_zj_sq (d : RespData l) (hh : 0 ≤ d.h) (hy : ∀ a, 0 < d.y a) (w : Site l → ℝ)
    (ξ : Site l → ℂ) (a : Site l) :
    ‖zj d w 0 false ξ a‖ ^ 2 = d.h * d.y a * ‖(gPr d *ᵥ ξ) a‖ ^ 2 := by
  simp only [zj, gj, Function.iterate_zero, id, Bool.false_eq_true, ↓reduceIte]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (mul_nonneg hh (hy a).le)]

/-- `‖z‖⁴_{4,c} = h ∑ |g|⁴` for the order-zero output `z = R₀G'ξ` (§9.1.9). -/
theorem dynGenF_wNorm_zj (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (w : Site l → ℝ) (ξ : Site l → ℂ) :
    wNorm 4 d.mass (zj d w 0 false ξ) ^ 4 =
      d.h * ∑ a, ‖(gPr d *ᵥ ξ) a‖ ^ 2 * ‖(gPr d *ᵥ ξ) a‖ ^ 2 := by
  have hh : 0 < d.h := div_pos hβ hm
  rw [dynGenF_wNorm4_pow d.mass (fun a => mul_pos hh (pow_pos (hy a) 2)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 := dynGenF_zj_sq d hh.le hy w ξ a
  have h4 : ‖zj d w 0 false ξ a‖ ^ 4 = (d.h * d.y a * ‖(gPr d *ᵥ ξ) a‖ ^ 2) ^ 2 := by
    rw [← h2]
    ring
  rw [h4]
  have := (hy a).ne'
  have := hh.ne'
  simp only [RespData.mass]
  field_simp

/-- `‖v‖⁴_{4/3,c} = (∑ X²/c)³` for `v_a = (X_a/c_a) √(h y_a) ḡ_a` (§9.1.9). -/
theorem dynGenF_W4 (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (ξ : Site l → ℂ) (X : Site l → ℝ) (hX : ∀ a, X a = d.h * d.y a * ‖(gPr d *ᵥ ξ) a‖ ^ 2)
    (v : Site l → ℂ) (hv : ∀ a, v a = ((X a / d.mass a : ℝ) : ℂ) *
      ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) * star ((gPr d *ᵥ ξ) a)) :
    wNorm (4 / 3) d.mass v ^ 4 = (∑ a, X a ^ 2 / d.mass a) ^ 3 := by
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  rw [dynGenF_wNorm43_pow d.mass hmass]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  set r := Real.sqrt (d.h * d.y a) * ‖(gPr d *ᵥ ξ) a‖ with hr
  have hr0 : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hXr : X a = r ^ 2 := by
    rw [hX a, hr, mul_pow, Real.sq_sqrt (mul_nonneg hh.le (hy a).le)]
  have hX0 : 0 ≤ X a := by rw [hXr]; exact sq_nonneg _
  have hvn : ‖v a‖ = r ^ 3 / d.mass a := by
    rw [hv a, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg hX0 (hmass a).le),
      abs_of_nonneg (Real.sqrt_nonneg _), norm_star, hXr]
    rw [hr]
    ring
  rw [hvn, dynGenF_term43 (hmass a) hr0, hXr]
  ring

/-- The generator and the bracket of `h ∑|g|⁴`, `g = G'ξ`, at one frozen state of the guard
(§9.1.9, (18.6)): for `‖𝒱‖ ≤ t₂`, `‖C‖_{4/3→4,c} ≤ 𝒜²`, `J₀ ≤ J` and the white-noise bound
(5.14) (1), with `T = 𝔪²F`, `N = 𝔪R'`, and `W = ‖v‖_{4/3,c}` (`W⁴ = T³`):
the generator is at most `−T + 4𝒜 W t₂ √N + 6 (1−q)⁻² N √(T J)` and the bracket rate is at most
`16 (1−q)⁻² 𝔪⁻¹ √T (𝒜² W)²`. -/
theorem dynGenF_frozen (d : RespData l) {q J Ac t₂ : ℝ} (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (hq : q < 1) (hGs : d.Gᵀ = d.G) (hAc : 0 ≤ Ac) (ht₂ : 0 ≤ t₂)
    (hV : OpNormLe d.Vc t₂) (hCm : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C))
    (hCg : ∀ x, wNorm 4 d.mass (d.C *ᵥ x) ≤ Ac ^ 2 * wNorm (4 / 3) d.mass x)
    (hwhite : ∀ f : Site l → ℂ, ∑ j, ‖∑ a, (d.mass a : ℂ) * f a * d.ξ j a‖ ^ 2 ≤
      (∑ a, d.mass a * ‖f a‖ ^ 2) / (d.m * (1 - q) ^ 2))
    (hJ : ∀ x, ∑ a, d.mass a * d.D x a ^ 2 ≤ J) (ξ : Site l → ℂ) :
    ∃ W : ℝ, 0 ≤ W ∧ W ^ 4 = (d.m ^ 2 * Fq d ξ) ^ 3 ∧
      d.h * ∑ x, (-‖(gPr d *ᵥ ξ) x‖ ^ 4 +
          2 * ‖(gPr d *ᵥ ξ) x‖ ^ 2 * (2 * (star ((gPr d *ᵥ ξ) x) * (driftG d *ᵥ ξ) x).re +
            ∑ i, ‖(noiseG d i *ᵥ ξ) x‖ ^ 2) +
          ∑ i, (2 * (star ((gPr d *ᵥ ξ) x) * (noiseG d i *ᵥ ξ) x).re) ^ 2) ≤
        -(d.m ^ 2 * Fq d ξ) + 4 * (Ac * W) * (t₂ * Real.sqrt (d.m * Rq d ξ)) +
          6 * ((1 - q) ^ 2)⁻¹ * ((d.m * Rq d ξ) * Real.sqrt ((d.m ^ 2 * Fq d ξ) * J)) ∧
      ∑ i, (4 * d.h * ∑ x, ‖(gPr d *ᵥ ξ) x‖ ^ 2 *
          (star ((gPr d *ᵥ ξ) x) * (noiseG d i *ᵥ ξ) x).re) ^ 2 ≤
        16 * (((1 - q) ^ 2)⁻¹ / d.m) * (Real.sqrt (d.m ^ 2 * Fq d ξ) * (Ac ^ 2 * W) ^ 2) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  set g := gPr d *ᵥ ξ with hg
  set X : Site l → ℝ := fun a => d.h * d.y a * ‖g a‖ ^ 2 with hXdef
  have hX : ∀ a, X a = d.h * d.y a * ‖(gPr d *ᵥ ξ) a‖ ^ 2 := fun a => rfl
  set v : Site l → ℂ := fun a => ((X a / d.mass a : ℝ) : ℂ) *
    ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) * star (g a) with hvdef
  have hv : ∀ a, v a = ((X a / d.mass a : ℝ) : ℂ) *
      ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) * star ((gPr d *ᵥ ξ) a) := fun a => rfl
  have hW0 := dynGenF_wNorm43_nonneg d.mass hmass v
  have hW4 := dynGenF_W4 d hm hβ hy ξ X hX v hv
  -- `T = 𝔪²F` and `N = 𝔪R'`
  have hTF : ∑ a, X a ^ 2 / d.mass a = d.m ^ 2 * Fq d ξ := by
    have h1 := dynGenR_wNorm_zj_zero d hm hβ.le hy 0 ξ
    rw [dynGenF_wNorm_zj d hm hβ hy _ ξ] at h1
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := (hy a).ne'
    have := hh.ne'
    simp only [hXdef, RespData.mass]
    field_simp
    rfl
  have hNR : ∑ a, X a = d.m * Rq d ξ := by
    have h1 := dynGenR_sqSum_zj_zero d hm hβ.le hy 0 ξ
    simp only [Anderson2D.Probe.sqSum] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun a _ => (dynGenF_zj_sq d hh.le hy _ ξ a).symm
  have hTg : d.h * ∑ x, ‖g x‖ ^ 4 = ∑ a, X a ^ 2 / d.mass a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := (hy a).ne'
    have := hh.ne'
    simp only [hXdef, RespData.mass]
    field_simp
  have hC' : ∀ x, ∑ a, ‖(d.C *ᵥ x) a‖ ^ 2 ≤ (Ac * wNorm (4 / 3) d.mass x) ^ 2 := fun x =>
    (dynGenF_opSq hCm d.mass hmass hCg x).trans_eq (by ring)
  have hnoise := dynGenF_noise_bound d hm hβ hy hq hwhite hJ ξ X hX
  have hdrift := dynGenF_drift_bound d hm hβ hy hGs hAc ht₂ hV hC' ξ X hX v hv
  have hbr := dynGenF_bracket_bound d hm hβ hy hq hGs hwhite ξ X hX v hv (hCg v)
  rw [hNR, hTF] at hnoise
  rw [hNR] at hdrift
  rw [hTF] at hbr
  refine ⟨wNorm (4 / 3) d.mass v, hW0, hW4.trans (by rw [hTF]), ?_, hbr⟩
  have hsplit : ∑ x, (-‖g x‖ ^ 4 + 2 * ‖g x‖ ^ 2 *
        (2 * (star (g x) * (driftG d *ᵥ ξ) x).re + ∑ i, ‖(noiseG d i *ᵥ ξ) x‖ ^ 2) +
        ∑ i, (2 * (star (g x) * (noiseG d i *ᵥ ξ) x).re) ^ 2) =
      -(∑ x, ‖g x‖ ^ 4) + (∑ x, 2 * ‖g x‖ ^ 2 * (2 * (star (g x) * (driftG d *ᵥ ξ) x).re)) +
        ∑ x, (2 * ‖g x‖ ^ 2 * (∑ i, ‖(noiseG d i *ᵥ ξ) x‖ ^ 2) +
          ∑ i, (2 * (star (g x) * (noiseG d i *ᵥ ξ) x).re) ^ 2) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsplit, mul_add, mul_add, mul_neg, hTg, hTF]
  linarith

/-- `(G'_0ξ)_x` at the state `p` is the entry `(G'ξ)_x` of the frozen data. -/
theorem dynGenF_gEnt {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (ξ : Site l → ℂ)
    (p : (Site l → ℝ) × ℝ) (x : Site l) :
    gEnt H0 E γ 0 0 false ξ x p = (gPr (stateData' H0 E γ p) *ᵥ ξ) x := by
  simp [gEnt, gj]

/-- The germ of `F` along the states (§9.1.9, (18.6)): at a state of the domain,
`‖z‖⁴_{4,c}`, `z = R₀G'ξ`, is `C²` along the states, and `F = γ² ‖z‖⁴_{4,c}` near the state. -/
theorem dynGenF_germ {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {Z : Site l → ℝ} {s : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hdom : (Z, s) ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) :
    ContDiffAt ℝ 2 (fun p => wNorm 4 (stateData' H0 E γ p).mass
      (zj (stateData' H0 E γ p) (lipW (stateData' H0 E γ p) 0) 0 false ξ) ^ 4) (Z, s) ∧
    ∀ᶠ p in nhds (Z, s), Fq (stateData' H0 E γ p) ξ =
      γ ^ 2 * wNorm 4 (stateData' H0 E γ p).mass
        (zj (stateData' H0 E γ p) (lipW (stateData' H0 E γ p) 0) 0 false ξ) ^ 4 := by
  have hev : ∀ᶠ p in nhds (Z, s), p ∈ rootDomain' H0 E γ :=
    ((rootField_smooth' (l := l) E γ hγ).1 H0 hH).1.mem_nhds hdom
  have hpos : ∀ p ∈ rootDomain' H0 E γ, 0 < (stateData' H0 E γ p).m ∧
      0 < (stateData' H0 E γ p).β ∧ ∀ a, 0 < (stateData' H0 E γ p).y a := fun p hp => by
    obtain ⟨hm, hβ, hν, -⟩ := dynGenR_state H0 E γ p.1 p.2 hH hγ hp
    exact ⟨hm, hβ, fun a => hν.2.2 a⟩
  refine ⟨?_, ?_⟩
  · have hg := fun x => sgen_gEnt_smooth (H0 := H0) (E := E) (γ := γ) hH hγ hdom 0 0 false ξ x
    have hh : ContDiffAt ℝ 2 (fun p : (Site l → ℝ) × ℝ => (stateData' H0 E γ p).h) (Z, s) := by
      have e : (fun p : (Site l → ℝ) × ℝ => (stateData' H0 E γ p).h) =
          fun p => γ ^ 2 * Real.exp (-p.2) := by
        funext p
        change remVar γ p.2 / (1 / γ) = _
        rw [remVar]
        field_simp
      rw [e]
      exact (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)).contDiffAt
    have hS : ContDiffAt ℝ 2 (fun p : (Site l → ℝ) × ℝ => (stateData' H0 E γ p).h *
        ∑ x, ‖gEnt H0 E γ 0 0 false ξ x p‖ ^ 2 * ‖gEnt H0 E γ 0 0 false ξ x p‖ ^ 2) (Z, s) :=
      hh.mul (ContDiffAt.sum fun x _ => ((hg x).norm_sq ℂ).mul ((hg x).norm_sq ℂ))
    refine hS.congr_of_eventuallyEq (hev.mono fun p hp => ?_)
    obtain ⟨hm, hβ, hy⟩ := hpos p hp
    beta_reduce
    rw [dynGenF_wNorm_zj _ hm hβ hy]
    simp only [dynGenF_gEnt]
  · refine hev.mono fun p hp => ?_
    obtain ⟨hm, hβ, hy⟩ := hpos p hp
    rw [dynGenR_wNorm_zj_zero _ hm hβ.le hy]
    have h1 : (stateData' H0 E γ p).m = 1 / γ := rfl
    rw [h1]
    field_simp

/-- The generator and the bracket rate of `‖z‖⁴_{4,c}` at order zero, in terms of the frozen data
(§9.1.9): `srcF_genAt` at `(φ, j, rev) = (0, 0, false)` with `gEnt_gen` and `gEnt_noise`. -/
theorem dynGenF_srcF {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {Z : Site l → ℝ} {s : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hdom : (Z, s) ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) :
    genAt H0 E γ (fun d' => wNorm 4 d'.mass (zj d' (lipW d' 0) 0 false ξ) ^ 4) Z s =
        (stateData' H0 E γ (Z, s)).h * ∑ x,
          (-‖(gPr (stateData' H0 E γ (Z, s)) *ᵥ ξ) x‖ ^ 4 +
            2 * ‖(gPr (stateData' H0 E γ (Z, s)) *ᵥ ξ) x‖ ^ 2 *
              (2 * (star ((gPr (stateData' H0 E γ (Z, s)) *ᵥ ξ) x) *
                (driftG (stateData' H0 E γ (Z, s)) *ᵥ ξ) x).re +
                ∑ i, ‖(noiseG (stateData' H0 E γ (Z, s)) i *ᵥ ξ) x‖ ^ 2) +
            ∑ i, (2 * (star ((gPr (stateData' H0 E γ (Z, s)) *ᵥ ξ) x) *
              (noiseG (stateData' H0 E γ (Z, s)) i *ᵥ ξ) x).re) ^ 2) ∧
      bracketAt H0 E γ (fun d' => wNorm 4 d'.mass (zj d' (lipW d' 0) 0 false ξ) ^ 4) Z s =
        ∑ i, (4 * (stateData' H0 E γ (Z, s)).h * ∑ x,
          ‖(gPr (stateData' H0 E γ (Z, s)) *ᵥ ξ) x‖ ^ 2 *
            (star ((gPr (stateData' H0 E γ (Z, s)) *ᵥ ξ) x) *
              (noiseG (stateData' H0 E γ (Z, s)) i *ᵥ ξ) x).re) ^ 2 := by
  obtain ⟨h1, h2⟩ := srcF_genAt H0 E γ Z s hH hγ hdom 0 0 false ξ
  have hg : ∀ x, gEnt H0 E γ 0 0 false ξ x (Z, s) =
      (gPr (stateData' H0 E γ (Z, s)) *ᵥ ξ) x := fun x => dynGenF_gEnt ξ (Z, s) x
  have hgen : ∀ x, gen γ (gEnt H0 E γ 0 0 false ξ x) (Z, s) =
      (driftG (stateData' H0 E γ (Z, s)) *ᵥ ξ) x := fun x => by
    rw [gEnt_gen H0 E γ Z s hH hγ hdom 0 0 false ξ x]
    simp
  have hnoise : ∀ x i, noiseCoef γ (gEnt H0 E γ 0 0 false ξ x) (Z, s) i =
      (noiseG (stateData' H0 E γ (Z, s)) i *ᵥ ξ) x := fun x i => by
    rw [gEnt_noise H0 E γ Z s hH hγ hdom 0 0 false ξ x i]
    simp
  refine ⟨?_, ?_⟩
  · rw [h1]
    simp only [hg, hgen, hnoise]
  · rw [h2]
    simp only [hg, hnoise]

/-- The constants of (18.6) for `F`: with `𝔪 = 1/γ`, `T = 𝔪²F`, `N = 𝔪R'`, `W⁴ = T³`, dividing
the frozen-state bounds by `𝔪²` (resp. `𝔪⁴`) gives the bounds below, for `Cs₂` at least
`6c√J`, `4𝒜 Cs J` and `16𝒜⁴c`, where `c = (1−q)⁻²`. -/
theorem dynGenF_arith {γ F R c J Ac Cs t₂ Cs₂ W : ℝ} (hγ : 0 < γ) (hF : 0 ≤ F) (hR : 0 ≤ R)
    (hAc : 1 ≤ Ac) (ht₂ : t₂ ≤ Cs * J * Real.sqrt γ) (hW0 : 0 ≤ W)
    (hW4 : W ^ 4 = ((1 / γ) ^ 2 * F) ^ 3) (ha : 6 * c * Real.sqrt J ≤ Cs₂)
    (hb : 4 * Ac * Cs * J ≤ Cs₂) (hc : 16 * Ac ^ 4 * c ≤ Cs₂) :
    γ ^ 2 * (-((1 / γ) ^ 2 * F) + 4 * (Ac * W) * (t₂ * Real.sqrt (1 / γ * R)) +
        6 * c * ((1 / γ * R) * Real.sqrt (((1 / γ) ^ 2 * F) * J))) ≤
      -F + Cs₂ * Real.sqrt F * R + Cs₂ * Real.sqrt γ * F ^ (3 / 4 : ℝ) * Real.sqrt R ∧
    γ ^ 4 * (16 * (c / (1 / γ)) *
        (Real.sqrt ((1 / γ) ^ 2 * F) * (Ac ^ 2 * W) ^ 2)) ≤ Cs₂ * γ * F ^ 2 := by
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ : ℝ, 0 < σ ∧ γ = σ ^ 2 :=
    ⟨Real.sqrt γ, Real.sqrt_pos.2 hγ, (Real.sq_sqrt hγ.le).symm⟩
  obtain ⟨φ, hφ, rfl⟩ : ∃ φ : ℝ, 0 ≤ φ ∧ F = φ ^ 4 :=
    ⟨F ^ (1 / 4 : ℝ), Real.rpow_nonneg hF _, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hF]
      norm_num⟩
  obtain ⟨ρ, hρ, rfl⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ R = ρ ^ 2 :=
    ⟨Real.sqrt R, Real.sqrt_nonneg _, (Real.sq_sqrt hR).symm⟩
  have hAc0 : 0 ≤ Ac := by linarith
  have hs1 : Real.sqrt (σ ^ 2) = σ := Real.sqrt_sq hσ.le
  have hs2 : Real.sqrt (φ ^ 4) = φ ^ 2 := by
    rw [show φ ^ 4 = (φ ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (sq_nonneg _)
  have hs3 : Real.sqrt (ρ ^ 2) = ρ := Real.sqrt_sq hρ
  have h34 : (φ ^ 4) ^ (3 / 4 : ℝ) = φ ^ 3 := by
    rw [← Real.rpow_natCast φ 4, ← Real.rpow_mul hφ]
    norm_num
  have hs4 : Real.sqrt (1 / σ ^ 2 * ρ ^ 2) = ρ / σ := by
    rw [show 1 / σ ^ 2 * ρ ^ 2 = (ρ / σ) ^ 2 by field_simp]
    exact Real.sqrt_sq (div_nonneg hρ hσ.le)
  have hs6 : Real.sqrt ((1 / σ ^ 2) ^ 2 * φ ^ 4) = φ ^ 2 / σ ^ 2 := by
    rw [show (1 / σ ^ 2) ^ 2 * φ ^ 4 = (φ ^ 2 / σ ^ 2) ^ 2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  have hs5 : Real.sqrt (((1 / σ ^ 2) ^ 2 * φ ^ 4) * J) = φ ^ 2 / σ ^ 2 * Real.sqrt J := by
    rw [show (1 / σ ^ 2) ^ 2 * φ ^ 4 = (φ ^ 2 / σ ^ 2) ^ 2 by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hW : W = φ ^ 3 / σ ^ 3 := by
    have h : W ^ 4 = (φ ^ 3 / σ ^ 3) ^ 4 := by
      rw [hW4]
      field_simp
    exact (pow_left_inj₀ hW0 (by positivity) (by norm_num)).1 h
  rw [hs1] at ht₂
  refine ⟨?_, ?_⟩
  · rw [hs1, hs2, h34, hs3, hs4, hs5, hW]
    have e : (σ ^ 2) ^ 2 * (-((1 / σ ^ 2) ^ 2 * φ ^ 4) +
        4 * (Ac * (φ ^ 3 / σ ^ 3)) * (t₂ * (ρ / σ)) +
        6 * c * ((1 / σ ^ 2 * ρ ^ 2) * (φ ^ 2 / σ ^ 2 * Real.sqrt J))) =
        -φ ^ 4 + 4 * Ac * t₂ * (φ ^ 3 * ρ) +
          6 * c * Real.sqrt J * (φ ^ 2 * ρ ^ 2) := by
      field_simp
    rw [e]
    have h1 : 4 * Ac * t₂ * (φ ^ 3 * ρ) ≤ 4 * Ac * (Cs * J * σ) * (φ ^ 3 * ρ) := by
      gcongr
    have h2 : 4 * Ac * (Cs * J * σ) * (φ ^ 3 * ρ) ≤ Cs₂ * σ * φ ^ 3 * ρ := by
      have : 0 ≤ σ * (φ ^ 3 * ρ) := by positivity
      nlinarith
    have h3 : 6 * c * Real.sqrt J * (φ ^ 2 * ρ ^ 2) ≤ Cs₂ * φ ^ 2 * ρ ^ 2 := by
      have : 0 ≤ φ ^ 2 * ρ ^ 2 := by positivity
      nlinarith
    linarith
  · rw [hs6, hW]
    have e : (σ ^ 2) ^ 4 * (16 * (c / (1 / σ ^ 2)) *
        (φ ^ 2 / σ ^ 2 * (Ac ^ 2 * (φ ^ 3 / σ ^ 3)) ^ 2)) =
        16 * Ac ^ 4 * c * (σ ^ 2 * (φ ^ 4) ^ 2) := by
      field_simp
    rw [e]
    have : 0 ≤ σ ^ 2 * (φ ^ 4) ^ 2 := by positivity
    nlinarith

end Helpers

/-- The generator and bracket of `F` at order zero, on the guard; coefficient
exactly `-1` on `F`. -/
theorem dynamics_genF (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) :
    ∃ Cs₂ : ℝ, 0 < Cs₂ ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ) (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ : ℝ) (g : GridNodes n) (k : ℕ) (Z : Site l → ℝ) (ξ : Site l → ℂ),
      RealSym H0 → 0 < γ → γ ≤ 1 →
      Z ∈ respGuardSet' H0 E γ gp.q gp.J gp.Ac gp.KV gp.K40 ((l : ℝ) ^ 2) 40 g k →
      (∀ x, (ξ x).im = 0) →
      let d := stateData' H0 E γ (Z, gridTime g k)
      genAt H0 E γ (fun d' => Fq d' ξ) Z (gridTime g k) ≤
          -Fq d ξ + Cs₂ * Real.sqrt (Fq d ξ) * Rq d ξ +
            Cs₂ * Real.sqrt γ * Fq d ξ ^ (3 / 4 : ℝ) * Real.sqrt (Rq d ξ) ∧
        bracketAt H0 E γ (fun d' => Fq d' ξ) Z (gridTime g k) ≤ Cs₂ * γ * Fq d ξ ^ 2 := by
  obtain ⟨hq0, hq1, hJ, hA⟩ := hgp
  obtain ⟨Cs, hCs, hsup⟩ := resp_supNorm gp.q gp.KV gp.K40 ⟨hq0.le, hq1⟩
  have h1q : 0 < 1 - gp.q := sub_pos.2 hq1
  have hJ0 : 0 < gp.J := by linarith
  have hA0 : 0 < gp.Ac := by linarith
  have hcq : 0 < ((1 - gp.q) ^ 2)⁻¹ := by positivity
  refine ⟨max (max (6 * ((1 - gp.q) ^ 2)⁻¹ * Real.sqrt gp.J) (4 * gp.Ac * Cs * gp.J))
    (16 * gp.Ac ^ 4 * ((1 - gp.q) ^ 2)⁻¹),
    lt_max_of_lt_left (lt_max_of_lt_left
      (mul_pos (mul_pos (by norm_num) hcq) (Real.sqrt_pos.2 hJ0))), ?_⟩
  intro l _ n H0 E γ g k Z ξ hH hγ _ hZ hξ d
  have hZ8 := i9_guard_order H0 E γ gp.q gp.J gp.Ac gp.KV gp.K40 ((l : ℝ) ^ 2) hγ g k hZ
  obtain ⟨hdom, -, -⟩ := hZ
  obtain ⟨-, hguard8, -⟩ := hZ8
  set s := gridTime g k with hs
  obtain ⟨hm, hβ, hν, hG, -⟩ := dynGenR_state H0 E γ Z s hH hγ hdom
  obtain ⟨hHh, hHr⟩ := dynGenR_ham H0 hH Z
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hGs := dynGenR_G_symm hHh hHr d hν hG
  -- the guard constants
  obtain ⟨-, t₁, t₂, ht₂, hsum, hv, hV⟩ :=
    hsup l (respHam' H0 Z) E gp.J gp.Ac d hHh hHr hβ hm hJ hν hG hguard8
  have ht₁ : 0 ≤ t₁ := (norm_nonneg _).trans (hv 0)
  have hsm : Real.sqrt d.m = 1 / Real.sqrt γ := by
    change Real.sqrt (1 / γ) = _
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have ht₂' : t₂ ≤ Cs * gp.J * Real.sqrt γ := by
    have : t₂ ≤ Cs * gp.J / Real.sqrt d.m := by linarith
    rw [hsm] at this
    calc t₂ ≤ Cs * gp.J / (1 / Real.sqrt γ) := this
      _ = Cs * gp.J * Real.sqrt γ := by field_simp
  obtain ⟨-, hCim, hCcomm, -⟩ := resp_markov hHh hHr d hm hβ hν hG ⟨hq0.le, hq1⟩ hguard8.1
  have hCm : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by rw [hCim, hCcomm]
  have hwhite := (resp_white hHh hHr d hm hβ hν hG ⟨hq0.le, hq1⟩ hguard8.1).1
  have hJbd : ∀ x, ∑ a, d.mass a * d.D x a ^ 2 ≤ gp.J := fun x => by
    refine le_trans (le_of_eq ?_) (le_trans (le_ciSup (Finite.bddAbove_range _) x) hguard8.2.1)
    exact Finset.sum_congr rfl fun a _ => by
      simp only [mul_zero, pow_zero, mul_one]
      rfl
  obtain ⟨W, hW0, hW4, hgen, hbr⟩ :=
    dynGenF_frozen d hm hβ hy hq1 hGs hA0.le ht₂ hV hCm hguard8.2.2.1 hwhite hJbd ξ
  -- the germ comparison with `‖z‖⁴_{4,c}`
  obtain ⟨hΨsm, hΨeq⟩ := dynGenF_germ hH hγ hdom ξ
  obtain ⟨hgc, hbc⟩ := dynGenR_genAt_congr (Φ := fun d' => Fq d' ξ)
    (Ψ := fun d' => wNorm 4 d'.mass (zj d' (lipW d' 0) 0 false ξ) ^ 4) (γ ^ 2) hΨsm hΨeq
  obtain ⟨hF1, hF2⟩ := dynGenF_srcF hH hγ hdom ξ
  have hFq := dynGenR_Fq_nonneg d hm hβ.le ξ
  have hRq := dynGenR_Rq_nonneg d ξ
  have hmγ : d.m = 1 / γ := rfl
  rw [hmγ] at hgen hbr
  have hW4' : W ^ 4 = ((1 / γ) ^ 2 * Fq d ξ) ^ 3 := by rw [← hmγ]; exact hW4
  obtain ⟨hA1, hA2⟩ := dynGenF_arith (γ := γ) (F := Fq d ξ) (R := Rq d ξ) (c := ((1 - gp.q) ^ 2)⁻¹)
    (J := gp.J) (Ac := gp.Ac) (Cs := Cs) (t₂ := t₂)
    (Cs₂ := max (max (6 * ((1 - gp.q) ^ 2)⁻¹ * Real.sqrt gp.J) (4 * gp.Ac * Cs * gp.J))
      (16 * gp.Ac ^ 4 * ((1 - gp.q) ^ 2)⁻¹)) hγ hFq hRq hA ht₂' hW0 hW4'
    (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)
  refine ⟨?_, ?_⟩
  · rw [hgc, hF1]
    exact le_trans (mul_le_mul_of_nonneg_left hgen (sq_nonneg γ)) hA1
  · rw [hbc, hF2]
    calc (γ ^ 2) ^ 2 * ∑ i, (4 * (stateData' H0 E γ (Z, s)).h * ∑ x,
          ‖(gPr (stateData' H0 E γ (Z, s)) *ᵥ ξ) x‖ ^ 2 *
            (star ((gPr (stateData' H0 E γ (Z, s)) *ᵥ ξ) x) *
              (noiseG (stateData' H0 E γ (Z, s)) i *ᵥ ξ) x).re) ^ 2
        ≤ (γ ^ 2) ^ 2 * (16 * (((1 - gp.q) ^ 2)⁻¹ / (1 / γ)) *
          (Real.sqrt ((1 / γ) ^ 2 * Fq d ξ) * (gp.Ac ^ 2 * W) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbr (sq_nonneg _)
      _ = γ ^ 4 * (16 * (((1 - gp.q) ^ 2)⁻¹ / (1 / γ)) *
          (Real.sqrt ((1 / γ) ^ 2 * Fq d ξ) * (gp.Ac ^ 2 * W) ^ 2)) := by ring
      _ ≤ _ := hA2

end Anderson2D.Unif
