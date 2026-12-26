module

public import AndersonEdge.Gap.Levels
public import AndersonEdge.Period.Test

/-!
# The matrix of the gap estimate and one Gaussian direction

The matrix `K + Z` of §69.2 [ss:limit:2] and §71.1 [ss:support:1] for the full and for the centred
field, the ranges of the parameters, and the component of the field along a unit vector.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The ranges of the gap estimate: mesh `h ≤ 1`, comparison size `R ≥ 20`, error parameter
`P ≥ R`, and scaled side `lh` in `[R/2, 4R]`, §69.2 [ss:limit:2]. In §71.1 [ss:support:1] the
parameter is `P = e^{√R}`. -/
structure GapRange (h R P : ℝ) (l : ℕ) : Prop where
  /-- The mesh is positive. -/
  h_pos : 0 < h
  /-- The mesh is at most one. -/
  h_le : h ≤ 1
  /-- The comparison size is at least `20`. -/
  R_ge : 20 ≤ R
  /-- The error parameter is at least the comparison size. -/
  R_le : R ≤ P
  /-- The scaled side is at least `R / 2`. -/
  side_ge : R / 2 ≤ l * h
  /-- The scaled side is at most `4 R`. -/
  side_le : l * h ≤ 4 * R

variable {l : ℕ} [NeZero l]

/-- The field itself, or the field with its mean over the torus removed, §69.2 [ss:limit:2]. -/
def residual (c : Bool) (V : Site l → ℝ) : Site l → ℝ :=
  bif c then centreOn Finset.univ V else V

/-- The matrix `K + Z` with `K = h⁻²(B_h - H)` for the field `U` and a deterministic real diagonal
`Z`; the bonds have the sign `sg`. §69.2 [ss:limit:2] and §71.1 [ss:support:1]. -/
def gapK (sg h : ℝ) (Z U : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  addDiag (scaledK sg h 0 U) Z

/-- The matrix `K + Z` is self-adjoint. -/
theorem gapK_isHermitian (sg h : ℝ) (Z U : Site l → ℝ) : (gapK sg h Z U).IsHermitian :=
  addDiag_isHermitian (torusK_isHermitian _ _ _ _ _) Z

/-- The field enters `K` as the real diagonal `-U / h`, for both signs of the bonds. -/
theorem gapK_eq (sg : ℝ) {h : ℝ} (hh : 0 < h) (Z U : Site l → ℝ) :
    gapK sg h Z U = addDiag (scaledK sg h 0 (0 : Site l → ℝ)) (fun x => Z x - U x / h) := by
  have hdiv : ∀ u : ℝ, invDisorder h * (h * u) = u / h := by
    intro u
    unfold invDisorder
    field_simp
  ext x y
  simp only [gapK, addDiag, scaledK, torusK, torusH, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq, Pi.zero_apply, mul_zero]
    rw [← hdiv (U x)]
    push_cast
    ring
  · simp only [Matrix.diagonal_apply_ne _ hxy, add_zero]

/-- The entries of `K + Z` are real. -/
theorem gapK_im (sg h : ℝ) (Z U : Site l → ℝ) (x y : Site l) : (gapK sg h Z U x y).im = 0 := by
  have hhop : (hopping l x y).im = 0 := by
    simp only [hopping, Matrix.of_apply, Complex.add_im, apply_ite Complex.im, Complex.one_im,
      Complex.zero_im, ite_self, add_zero]
  have hone : ((1 : Matrix (Site l) (Site l) ℂ) x y).im = 0 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have hdiag : ∀ a : Site l → ℝ,
      (Matrix.diagonal (fun z => ((a z : ℝ) : ℂ)) x y).im = 0 := by
    intro a
    rw [Matrix.diagonal_apply]
    split_ifs <;> simp
  simp only [gapK, addDiag, scaledK, torusK, torusH, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.sub_re, Complex.add_re, Complex.ofReal_im, hhop, hone, hdiag, mul_zero, zero_mul,
    add_zero, sub_zero]

/-- A direction of sum zero is a direction of the centred law as well, §69.2 [ss:limit:2],
item 2. -/
theorem residual_add (c : Bool) (V : Site l → ℝ) {e : Site l → ℝ} (he : ∑ x, e x = 0) (t : ℝ) :
    residual c (V + t • e) = residual c V + t • e ∧
      Continuous (residual c : (Site l → ℝ) → Site l → ℝ) := by
  have hfull : (residual false : (Site l → ℝ) → Site l → ℝ) = fun W => W := by
    funext W
    simp only [residual, Bool.cond_false]
  have hcentre : (residual true : (Site l → ℝ) → Site l → ℝ) =
      fun W => centreOn Finset.univ W := by
    funext W
    simp only [residual, Bool.cond_true]
  cases c
  · rw [hfull]
    exact ⟨by simp only, continuous_id⟩
  · rw [hcentre]
    refine ⟨?_, ?_⟩
    · funext x
      simp only [centreOn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, he, mul_zero, add_zero]
      ring
    · refine continuous_pi fun x => ?_
      simp only [centreOn]
      fun_prop

/-- The component of a standard Gaussian vector along a unit vector may be drawn afresh: the law is
unchanged, §69.2 [ss:limit:2], items 2 and 3. -/
private theorem field_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E} (he : ‖e‖ = 1) :
    MeasurePreserving (fun p : E × ℝ => p.1 + (p.2 - inner ℝ e p.1) • e)
      ((stdGaussian E).prod (gaussianReal 0 1)) (stdGaussian E) := by
  have hm : Measurable fun p : E × ℝ => p.1 + (p.2 - inner ℝ e p.1) • e := by fun_prop
  refine ⟨hm, Measure.ext_of_charFun (funext fun t => ?_)⟩
  have hsplit : ∀ p : E × ℝ,
      Complex.exp ((inner ℝ (p.1 + (p.2 - inner ℝ e p.1) • e) t : ℝ) * Complex.I) =
        Complex.exp ((inner ℝ p.1 (t - inner ℝ e t • e) : ℝ) * Complex.I) *
          Complex.exp ((inner ℝ p.2 (inner ℝ e t) : ℝ) * Complex.I) := by
    intro p
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 3
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      RCLike.inner_apply, conj_trivial]
    rw [real_inner_comm e p.1]
    ring
  have hpyth : ‖t - inner ℝ e t • e‖ ^ 2 + (inner ℝ e t) ^ 2 = ‖t‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm e t, norm_smul, he, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have hfactor : charFun (((stdGaussian E).prod (gaussianReal 0 1)).map
        fun p : E × ℝ => p.1 + (p.2 - inner ℝ e p.1) • e) t =
      charFun (stdGaussian E) (t - inner ℝ e t • e) *
        charFun (gaussianReal 0 1) (inner ℝ e t) := by
    simp only [charFun]
    rw [integral_map hm.aemeasurable (by fun_prop)]
    simp only [hsplit]
    exact integral_prod_mul
      (fun v : E => Complex.exp ((inner ℝ v (t - inner ℝ e t • e) : ℝ) * Complex.I))
      (fun g : ℝ => Complex.exp ((inner ℝ g (inner ℝ e t) : ℝ) * Complex.I))
  have hcast : ((‖t‖ : ℝ) : ℂ) ^ 2 = ((‖t - inner ℝ e t • e‖ : ℝ) : ℂ) ^ 2 +
      ((inner ℝ e t : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast hpyth.symm
  rw [hfactor, charFun_stdGaussian, charFun_stdGaussian, charFun_gaussianReal, ← Complex.exp_add,
    hcast]
  congr 1
  push_cast
  ring

/-- The component of the field along a unit vector is a standard Gaussian variable, independent of
the rest: it may be drawn again. §69.2 [ss:limit:2], items 2 and 3. -/
theorem noise_split_dir {e : Site l → ℝ} (he : ∑ x, e x ^ 2 = 1) {F : (Site l → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ V, F V ∂noiseLaw l =
      ∫⁻ V, ∫⁻ t, F (V + (t - ∑ x, e x * V x) • e) ∂gaussianReal 0 1 ∂noiseLaw l := by
  have : IsProbabilityMeasure (noiseLaw l) := by
    unfold noiseLaw
    infer_instance
  set u : EuclideanSpace ℝ (Site l) := WithLp.toLp 2 e with hu
  have hnorm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa only [hu] using he
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [hsq, one_pow])
  have htoLp : MeasurePreserving (MeasurableEquiv.toLp 2 (Site l → ℝ)) (noiseLaw l)
      (stdGaussian (EuclideanSpace ℝ (Site l))) :=
    ⟨(MeasurableEquiv.toLp 2 (Site l → ℝ)).measurable, map_pi_eq_stdGaussian⟩
  have hcomp := htoLp.symm.comp ((field_stdGaussian hnorm).comp
    (htoLp.prod (MeasurePreserving.id (gaussianReal 0 1))))
  have hinner : ∀ V : Site l → ℝ, inner ℝ u (WithLp.toLp 2 V) = ∑ x, e x * V x := by
    intro V
    rw [PiLp.inner_apply]
    refine Finset.sum_congr (by simp only) fun x _ => ?_
    simp only [hu, RCLike.inner_apply, conj_trivial, mul_comm]
  have hmap : (fun p : (Site l → ℝ) × ℝ => p.1 + (p.2 - ∑ x, e x * p.1 x) • e) =
      (MeasurableEquiv.toLp 2 (Site l → ℝ)).symm ∘
        (fun q : EuclideanSpace ℝ (Site l) × ℝ => q.1 + (q.2 - inner ℝ u q.1) • u) ∘
          Prod.map (MeasurableEquiv.toLp 2 (Site l → ℝ)) id := by
    funext p x
    change p.1 x + (p.2 - ∑ y, e y * p.1 y) * e x =
      p.1 x + (p.2 - inner ℝ u (WithLp.toLp 2 p.1)) * e x
    rw [hinner]
  have hpres : MeasurePreserving
      (fun p : (Site l → ℝ) × ℝ => p.1 + (p.2 - ∑ x, e x * p.1 x) • e)
      ((noiseLaw l).prod (gaussianReal 0 1)) (noiseLaw l) := by
    rw [hmap]
    exact hcomp
  rw [← hpres.lintegral_comp hF]
  exact lintegral_prod _ (hF.comp hpres.measurable).aemeasurable

end AndersonEdge
