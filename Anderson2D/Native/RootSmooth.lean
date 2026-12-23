module

public import Anderson2D.Native.RootAnalytic
public import Anderson2D.Sampling.EightSite
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Smoothness of the regularized root

The root of (40.6) [ct:ward] at `z = −i` is `C³` in the potential and the regularization `η` on
`η > 0`, with polynomial caps of its first three derivatives.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Native

variable {L : ℕ} [NeZero L]

section RootSmoothAux

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

open scoped ContDiff

/-! ### The pencil of (40.6) as a smooth map of (potential, `η`, `ν`) -/

/-- The diagonal matrix of a vector, as a continuous real-linear map. -/
def rootSmooth_dg : (Site L → ℂ) →L[ℝ] Matrix (Site L) (Site L) ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site L) ℝ ℂ)

/-- The diagonal of a matrix, as a continuous real-linear map. -/
def rootSmooth_dgo : Matrix (Site L) (Site L) ℂ →L[ℝ] (Site L → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.diagLinearMap (Site L) ℝ ℂ)

/-- A real potential as a complex vector. -/
def rootSmooth_cv : (Site L → ℝ) →L[ℝ] (Site L → ℂ) :=
  ContinuousLinearMap.pi fun x => Complex.ofRealCLM.comp (ContinuousLinearMap.proj x)

/-- The part of the pencil of (40.6) at `z = −i` that depends neither on the potential nor on
`η[ν]`. -/
def rootSmooth_base (a : Site L → ℝ) (E δ : ℝ) : Matrix (Site L) (Site L) ℂ :=
  ctPencil (torusHam L 0) a E δ 0 (-Complex.I) 0

/-- The pencil of (40.6) at `z = −i` at (potential, `η`) and `ν`. -/
def rootSmooth_pen (a : Site L → ℝ) (E δ : ℝ) (u : ((Site L → ℝ) × ℝ) × (Site L → ℂ)) :
    Matrix (Site L) (Site L) ℂ :=
  rootSmooth_base a E δ + rootSmooth_dg (rootSmooth_cv u.1.1 - u.1.2 • u.2)

/-- The equation `ν − diag (pencil)⁻¹ = 0` of (40.6) at `z = −i`. -/
def rootSmooth_eq (a : Site L → ℝ) (E δ : ℝ) (u : ((Site L → ℝ) × ℝ) × (Site L → ℂ)) :
    Site L → ℂ :=
  u.2 - rootSmooth_dgo (Ring.inverse (rootSmooth_pen a E δ u))

/-- The root of (40.6) at `z = −i` as a function of (potential, `η`). -/
def rootSmooth_f (a : Site L → ℝ) (E δ : ℝ) (p : (Site L → ℝ) × ℝ) : Site L → ℂ :=
  ctRoot (torusHam L p.1) a E δ p.2 (-Complex.I)

/-- The inverse pencil `G` of (40.6) at the root, `z = −i`. -/
def rootSmooth_G (a : Site L → ℝ) (E δ : ℝ) (p : (Site L → ℝ) × ℝ) :
    Matrix (Site L) (Site L) ℂ :=
  Ring.inverse (rootSmooth_pen a E δ (p, rootSmooth_f a E δ p))

private lemma rootSmooth_dg_apply (x : Site L → ℂ) :
    rootSmooth_dg x = diagonal x := rfl

private lemma rootSmooth_dgo_apply (M : Matrix (Site L) (Site L) ℂ) :
    rootSmooth_dgo M = Matrix.diag M := rfl

omit [NeZero L] in
private lemma rootSmooth_cv_apply (v : Site L → ℝ) (x : Site L) :
    rootSmooth_cv v x = (v x : ℂ) := rfl

/-- The pencil of (40.6) at `z = −i` in the form `rootSmooth_pen`. -/
private lemma rootSmooth_pencil_eq (a : Site L → ℝ) (E δ η : ℝ) (v : Site L → ℝ)
    (ν : Site L → ℂ) :
    ctPencil (torusHam L v) a E δ η (-Complex.I) ν = rootSmooth_pen a E δ ((v, η), ν) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [ctPencil, rootSmooth_pen, rootSmooth_base, torusHam, rootSmooth_dg_apply,
      rootSmooth_cv_apply]
    ring
  · simp [ctPencil, rootSmooth_pen, rootSmooth_base, torusHam, rootSmooth_dg_apply, h]

/-- The torus Hamiltonian is symmetric. -/
private lemma rootSmooth_torusHam_symm (v : Site L → ℝ) : (torusHam L v).IsSymm := by
  have hhop : ((hopping L).map Complex.re)ᵀ = (hopping L).map Complex.re := by
    ext x y
    have h₁ : ∀ e : Site L, (x = y + e) ↔ (y = x - e) := fun e => by
      constructor <;> rintro rfl <;> abel
    have h₂ : ∀ e : Site L, (x = y - e) ↔ (y = x + e) := fun e => by
      constructor <;> rintro rfl <;> abel
    simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
    ring_nf
  unfold Matrix.IsSymm
  simp only [torusHam, Matrix.transpose_add, hhop, Matrix.diagonal_transpose]


/-! ### Bounds at the root -/

/-- The diagonal entries of `G diag(x) G`. -/
private lemma rootSmooth_sand_apply (G : Matrix (Site L) (Site L) ℂ) (x : Site L → ℂ)
    (i : Site L) :
    rootSmooth_dgo (G * rootSmooth_dg x * G) i = ∑ j, G i j * x j * G j i := by
  rw [rootSmooth_dgo_apply, Matrix.diag_apply, Matrix.mul_apply]
  simp only [rootSmooth_dg_apply, Matrix.mul_diagonal]

/-- The root of (40.6) at `z = −i` for `η ≥ 0`. -/
private lemma rootSmooth_isRoot (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ : ℝ) (hδ : 0 < δ)
    (p : (Site L → ℝ) × ℝ) (hp : 0 ≤ p.2) :
    IsCtRoot (torusHam L p.1) a E δ p.2 (-Complex.I) (rootSmooth_f a E δ p) :=
  rootAnalytic_isCtRoot _ (rootSmooth_torusHam_symm p.1) a ha E δ p.2 hδ hp _ (by simp)

/-- `G` is the inverse of the pencil of (40.6) at the root. -/
private lemma rootSmooth_G_eq (a : Site L → ℝ) (E δ : ℝ) (p : (Site L → ℝ) × ℝ) :
    rootSmooth_G a E δ p =
      (ctPencil (torusHam L p.1) a E δ p.2 (-Complex.I) (rootSmooth_f a E δ p))⁻¹ := by
  rw [rootSmooth_G, rootSmooth_pencil_eq, nonsing_inv_eq_ringInverse]

/-- The pencil of (40.6) at the root is a unit. -/
private lemma rootSmooth_pen_isUnit (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ : ℝ)
    (hδ : 0 < δ) (p : (Site L → ℝ) × ℝ) (hp : 0 ≤ p.2) :
    IsUnit (rootSmooth_pen a E δ (p, rootSmooth_f a E δ p)) := by
  have h := (rootSmooth_isRoot a ha E δ hδ p hp).1
  rw [rootSmooth_pencil_eq] at h
  exact (Matrix.isUnit_iff_isUnit_det _).mpr h

/-- The facts at the root used below: symmetry of `G`, `ν = diag G`, `0 < Im νₓ ≤ δ⁻¹`, the
identity (40.6) [ct:ward] in column form, and `δ ≤ Im Gₓₓ ∑ⱼ |Pₓⱼ|²` for the pencil `P`. -/
private lemma rootSmooth_facts (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ : ℝ) (hδ : 0 < δ)
    (p : (Site L → ℝ) × ℝ) (hp : 0 ≤ p.2) :
    (∀ i j, rootSmooth_G a E δ p i j = rootSmooth_G a E δ p j i) ∧
    (∀ x, rootSmooth_f a E δ p x = rootSmooth_G a E δ p x x) ∧
    (∀ x, 0 < (rootSmooth_f a E δ p x).im ∧ δ * (rootSmooth_f a E δ p x).im ≤ 1) ∧
    (∀ x, (rootSmooth_f a E δ p x).im = ∑ i, (δ + a i + p.2 * (rootSmooth_f a E δ p i).im) *
      ‖rootSmooth_G a E δ p i x‖ ^ 2) ∧
    (∀ x, δ ≤ (rootSmooth_f a E δ p x).im *
      ∑ j, ‖ctPencil (torusHam L p.1) a E δ p.2 (-Complex.I) (rootSmooth_f a E δ p) x j‖ ^ 2) := by
  have hroot := rootSmooth_isRoot a ha E δ hδ p hp
  have hH := rootSmooth_torusHam_symm (L := L) p.1
  set ν := rootSmooth_f a E δ p with hν
  set P := ctPencil (torusHam L p.1) a E δ p.2 (-Complex.I) ν with hP
  have hG : rootSmooth_G a E δ p = P⁻¹ := rootSmooth_G_eq a E δ p
  have hfix : ∀ x, ν x = rootSmooth_G a E δ p x x := fun x => by rw [hG]; exact hroot.2.2 x
  have hz : (-Complex.I).im ≤ 0 := by simp
  refine ⟨fun i j => by rw [hG]; exact root_inv_symm _ hH a E δ p.2 _ ν i j, hfix,
    fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have h := root_im_pos_le _ hH a ha E δ p.2 hδ hp _ hz ν hroot.2.1 x
    rw [← hP, ← hroot.2.2 x] at h
    exact h
  · have h := root_ward _ hH a E δ p.2 _ ν hroot.1 x
    rw [← hP, ← hroot.2.2 x, ← hG] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  · have hu := hroot.1
    have hw := root_ward _ hH a E δ p.2 _ ν hu x
    rw [← hP] at hw hu
    have hAG : (P * P⁻¹) x x = 1 := by rw [mul_nonsing_inv _ hu, one_apply_eq]
    rw [Matrix.mul_apply] at hAG
    have h2 : (1 : ℝ) ≤ ∑ j, ‖P x j‖ * ‖P⁻¹ j x‖ := by
      calc (1 : ℝ) = ‖∑ j, P x j * P⁻¹ j x‖ := by rw [hAG, norm_one]
        _ ≤ ∑ j, ‖P x j * P⁻¹ j x‖ := norm_sum_le _ _
        _ = ∑ j, ‖P x j‖ * ‖P⁻¹ j x‖ := by simp only [norm_mul]
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖P x j‖) (fun j => ‖P⁻¹ j x‖)
    have h0 : (0 : ℝ) ≤ ∑ j, ‖P x j‖ * ‖P⁻¹ j x‖ := Finset.sum_nonneg fun j _ => by positivity
    have h4 : (1 : ℝ) ≤ (∑ j, ‖P x j‖ ^ 2) * ∑ j, ‖P⁻¹ j x‖ ^ 2 := by nlinarith
    have hlow : δ * ∑ i, ‖P⁻¹ i x‖ ^ 2 ≤ (P⁻¹ x x).im := by
      rw [hw, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := hroot.2.1 i
      simp only [Complex.neg_im, Complex.I_im]
      nlinarith [ha i, mul_nonneg hp this]
    have hA0 : (0 : ℝ) ≤ ∑ j, ‖P x j‖ ^ 2 := Finset.sum_nonneg fun j _ => by positivity
    rw [hroot.2.2 x]
    nlinarith [mul_le_mul_of_nonneg_left hlow hA0]

/-- The entries of `G` at the root are at most `δ⁻¹`. -/
private lemma rootSmooth_G_entry (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ : ℝ) (hδ : 0 < δ)
    (p : (Site L → ℝ) × ℝ) (hp : 0 ≤ p.2) (i j : Site L) :
    δ * ‖rootSmooth_G a E δ p i j‖ ≤ 1 := by
  obtain ⟨hs, -, hy, hw, -⟩ := rootSmooth_facts a ha E δ hδ p hp
  set G := rootSmooth_G a E δ p
  set ν := rootSmooth_f a E δ p
  have hlow : δ * ∑ k, ‖G k j‖ ^ 2 ≤ (ν j).im := by
    rw [hw j, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [ha k, mul_nonneg hp (hy k).1.le]
  have hsingle : ‖G i j‖ ^ 2 ≤ ∑ k, ‖G k j‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖G k j‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have h1 := (hy j).2
  have h3 := mul_le_mul_of_nonneg_left hlow hδ.le
  have h4 := mul_le_mul_of_nonneg_left hsingle (sq_nonneg δ)
  have h2 : (δ * ‖G i j‖) ^ 2 ≤ 1 := by nlinarith
  nlinarith [norm_nonneg (G i j)]

/-- `‖ν‖ ≤ δ⁻¹` at the root. -/
private lemma rootSmooth_f_norm (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ : ℝ) (hδ : 0 < δ)
    (p : (Site L → ℝ) × ℝ) (hp : 0 ≤ p.2) : ‖rootSmooth_f a E δ p‖ ≤ 1 / δ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
  rw [(rootSmooth_facts a ha E δ hδ p hp).2.1 x, le_div_iff₀ hδ, mul_comm]
  exact rootSmooth_G_entry a ha E δ hδ p hp x x

/-- The row sums of the pencil of (40.6) at the root are at most
`4 + ‖v‖ + |E| + ‖a‖ + δ + η/δ`. -/
private lemma rootSmooth_pen_row (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ : ℝ) (hδ : 0 < δ)
    (p : (Site L → ℝ) × ℝ) (hp : 0 ≤ p.2) (x : Site L) :
    ∑ j, ‖ctPencil (torusHam L p.1) a E δ p.2 (-Complex.I) (rootSmooth_f a E δ p) x j‖ ≤
      4 + ‖p.1‖ + |E| + ‖a‖ + δ + p.2 / δ := by
  set ν := rootSmooth_f a E δ p
  have hν : ‖ν x‖ ≤ 1 / δ :=
    (norm_le_pi_norm ν x).trans (rootSmooth_f_norm a ha E δ hδ p hp)
  have hent : ∀ j, ‖ctPencil (torusHam L p.1) a E δ p.2 (-Complex.I) ν x j‖ ≤
      ‖hopping L x j‖ + if x = j then ‖p.1‖ + |E| + ‖a‖ + δ + p.2 / δ else 0 := by
    intro j
    by_cases h : x = j
    · subst h
      have heq : ctPencil (torusHam L p.1) a E δ p.2 (-Complex.I) ν x x =
          ((((hopping L x x).re : ℝ) : ℂ)) + ((p.1 x : ℝ) : ℂ) - ((E : ℝ) : ℂ) +
            (-Complex.I) * ((a x : ℝ) : ℂ) - Complex.I * ((δ : ℝ) : ℂ) - ((p.2 : ℝ) : ℂ) * ν x := by
        simp [ctPencil, torusHam]
      rw [heq]
      simp only [↓reduceIte]
      have h1 : ‖((((hopping L x x).re : ℝ) : ℂ))‖ ≤ ‖hopping L x x‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
      have h2 : ‖((p.1 x : ℝ) : ℂ)‖ ≤ ‖p.1‖ := by
        rw [Complex.norm_real]; exact norm_le_pi_norm p.1 x
      have h3 : ‖(-Complex.I) * ((a x : ℝ) : ℂ)‖ ≤ ‖a‖ := by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
        exact norm_le_pi_norm a x
      have h4 : ‖((p.2 : ℝ) : ℂ) * ν x‖ ≤ p.2 / δ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
        calc p.2 * ‖ν x‖ ≤ p.2 * (1 / δ) := mul_le_mul_of_nonneg_left hν hp
          _ = p.2 / δ := by ring
      have h5 : ‖Complex.I * ((δ : ℝ) : ℂ)‖ = δ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hδ]
      have h6 : ‖((E : ℝ) : ℂ)‖ = |E| := by rw [Complex.norm_real, Real.norm_eq_abs]
      have k1 := norm_sub_le (((((hopping L x x).re : ℝ) : ℂ)) + ((p.1 x : ℝ) : ℂ) -
        ((E : ℝ) : ℂ) + (-Complex.I) * ((a x : ℝ) : ℂ) - Complex.I * ((δ : ℝ) : ℂ))
        (((p.2 : ℝ) : ℂ) * ν x)
      have k2 := norm_sub_le (((((hopping L x x).re : ℝ) : ℂ)) + ((p.1 x : ℝ) : ℂ) -
        ((E : ℝ) : ℂ) + (-Complex.I) * ((a x : ℝ) : ℂ)) (Complex.I * ((δ : ℝ) : ℂ))
      have k3 := norm_add_le (((((hopping L x x).re : ℝ) : ℂ)) + ((p.1 x : ℝ) : ℂ) -
        ((E : ℝ) : ℂ)) ((-Complex.I) * ((a x : ℝ) : ℂ))
      have k4 := norm_sub_le (((((hopping L x x).re : ℝ) : ℂ)) + ((p.1 x : ℝ) : ℂ))
        ((E : ℝ) : ℂ)
      have k5 := norm_add_le ((((hopping L x x).re : ℝ) : ℂ)) ((p.1 x : ℝ) : ℂ)
      linarith
    · simp only [ctPencil, torusHam, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.map_apply, one_apply_ne h, diagonal_apply_ne _ h, smul_eq_mul, h, ↓reduceIte]
      simp only [add_zero, mul_zero, sub_zero]
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
  have hhop : ∑ j, ‖hopping L x j‖ ≤ 4 := by
    have h1 : ∀ z, ‖hopping L x z‖ ≤ (if z = x + (1, 0) then 1 else 0) +
        (if z = x - (1, 0) then 1 else 0) + (if z = x + (0, 1) then 1 else 0) +
        (if z = x - (0, 1) then 1 else 0) := fun z => by
      simp only [hopping, of_apply]
      split_ifs <;> norm_num
    refine (Finset.sum_le_sum fun z _ => h1 z).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  calc _ ≤ ∑ j, (‖hopping L x j‖ + if x = j then ‖p.1‖ + |E| + ‖a‖ + δ + p.2 / δ else 0) :=
        Finset.sum_le_sum fun j _ => hent j
    _ = (∑ j, ‖hopping L x j‖) + (‖p.1‖ + |E| + ‖a‖ + δ + p.2 / δ) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq]; simp
    _ ≤ _ := by linarith

/-- The a priori bound for `I − ηQ`, `Q = G ∘ G`, at the root: if `x − η diag(G[x]G) = b` then
`‖x‖ ≤ (δ² + η) R² δ⁻⁴ ‖b‖` with `R = 4 + ‖v‖ + |E| + ‖a‖ + δ + η/δ`; this is the contraction
behind (40.6) [ct:ward] in the weighted norm `|xᵢ|/Im νᵢ`. -/
private lemma rootSmooth_apriori (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ : ℝ) (hδ : 0 < δ)
    (p : (Site L → ℝ) × ℝ) (hp : 0 ≤ p.2) (x b : Site L → ℂ)
    (h : x - p.2 • rootSmooth_dgo (rootSmooth_G a E δ p * rootSmooth_dg x * rootSmooth_G a E δ p)
      = b) :
    ‖x‖ ≤ (δ ^ 2 + p.2) * (4 + ‖p.1‖ + |E| + ‖a‖ + δ + p.2 / δ) ^ 2 / δ ^ 4 * ‖b‖ := by
  obtain ⟨hs, hfix, hy, hw, hl⟩ := rootSmooth_facts a ha E δ hδ p hp
  set G := rootSmooth_G a E δ p
  set ν := rootSmooth_f a E δ p
  set η := p.2
  set R := 4 + ‖p.1‖ + |E| + ‖a‖ + δ + η / δ
  set y : Site L → ℝ := fun i => (ν i).im with hydef
  have hR0 : 0 ≤ R := by
    have : 0 ≤ η / δ := div_nonneg hp hδ.le
    positivity
  -- `δ ≤ yᵢ R²`
  have hyR : ∀ i, δ ≤ y i * R ^ 2 := by
    intro i
    have hrow := rootSmooth_pen_row a ha E δ hδ p hp i
    set P := ctPencil (torusHam L p.1) a E δ p.2 (-Complex.I) ν
    have hsq : ∑ j, ‖P i j‖ ^ 2 ≤ R ^ 2 := by
      have h1 : ∑ j, ‖P i j‖ ^ 2 ≤ ∑ j, ‖P i j‖ * ∑ k, ‖P i k‖ :=
        Finset.sum_le_sum fun j _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun k => ‖P i k‖) (fun k _ => norm_nonneg _)
              (Finset.mem_univ j)) (norm_nonneg _)
      rw [← Finset.sum_mul] at h1
      have h0 : 0 ≤ ∑ j, ‖P i j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
      nlinarith
    exact (hl i).trans (mul_le_mul_of_nonneg_left hsq (hy i).1.le)
  -- the equation entrywise
  have hent : ∀ i, x i = b i + (η : ℂ) * ∑ j, G i j * x j * G j i := by
    intro i
    have := congrFun h i
    simp only [Pi.sub_apply, Pi.smul_apply, rootSmooth_sand_apply] at this
    rw [← this, Complex.real_smul]
    ring
  obtain ⟨j0, hj0⟩ := Finite.exists_max fun j => ‖x j‖ / y j
  set m := ‖x j0‖ / y j0 with hm
  have hm0 : 0 ≤ m := div_nonneg (norm_nonneg _) (hy j0).1.le
  have hxm : ∀ j, ‖x j‖ ≤ m * y j := fun j => by
    have := hj0 j
    rwa [div_le_iff₀ (hy j).1] at this
  -- the contraction row bound `(δ² + η) η ∑ⱼ |Gⱼᵢ|² yⱼ ≤ η yᵢ`
  have hW : ∀ i, (δ ^ 2 + η) * (η * ∑ j, ‖G j i‖ ^ 2 * y j) ≤ η * y i := by
    intro i
    change (δ ^ 2 + η) * (η * ∑ j, ‖G j i‖ ^ 2 * (ν j).im) ≤ η * (ν i).im
    rw [hw i, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj := hy j
    have hg : 0 ≤ ‖G j i‖ ^ 2 := sq_nonneg _
    have hfac : 0 ≤ η * (δ - δ ^ 2 * (ν j).im + a j) := by
      apply mul_nonneg hp; nlinarith [ha j]
    nlinarith [mul_nonneg hfac hg]
  have hxi : ∀ i, (δ ^ 2 + η) * ‖x i‖ ≤ (δ ^ 2 + η) * ‖b‖ + η * m * y i := by
    intro i
    have h1 : ‖x i‖ ≤ ‖b‖ + η * ∑ j, ‖G j i‖ ^ 2 * (m * y j) := by
      rw [hent i]
      refine (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm b i) ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => ?_)) hp
      rw [norm_mul, norm_mul, hs i j, mul_comm ‖G j i‖ ‖x j‖, mul_assoc, ← sq, mul_comm]
      exact mul_le_mul_of_nonneg_left (hxm j) (sq_nonneg _)
    have h2 : η * ∑ j, ‖G j i‖ ^ 2 * (m * y j) = m * (η * ∑ j, ‖G j i‖ ^ 2 * y j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2] at h1
    have hδη : 0 ≤ δ ^ 2 + η := by positivity
    have h3 := mul_le_mul_of_nonneg_left (hW i) hm0
    nlinarith
  -- at the maximizing site
  have hmax : δ ^ 2 * m * y j0 ≤ (δ ^ 2 + η) * ‖b‖ := by
    have h1 := hxi j0
    have h2 : ‖x j0‖ = m * y j0 := by
      rw [hm, div_mul_cancel₀ _ (hy j0).1.ne']
    rw [h2] at h1
    nlinarith
  have hm3 : δ ^ 3 * m ≤ (δ ^ 2 + η) * R ^ 2 * ‖b‖ := by
    have h1 := hyR j0
    have h2 : δ ^ 2 * m * δ ≤ δ ^ 2 * m * (y j0 * R ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : δ ^ 2 * m * (y j0 * R ^ 2) ≤ (δ ^ 2 + η) * ‖b‖ * R ^ 2 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmax (sq_nonneg _)
    nlinarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have h1 : δ * ‖x i‖ ≤ m := by
    have := hxm i
    have h2 := (hy i).2
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hδ3 : 0 < δ ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hδ3.le]

/-! ### Smoothness by the implicit function theorem -/

/-- The pencil of (40.6) is smooth in (potential, `η`, `ν`). -/
private lemma rootSmooth_pen_contDiff (a : Site L → ℝ) (E δ : ℝ) :
    ContDiff ℝ ∞ (rootSmooth_pen a E δ) := by
  change ContDiff ℝ ∞ fun u : ((Site L → ℝ) × ℝ) × (Site L → ℂ) =>
    rootSmooth_base a E δ + rootSmooth_dg (rootSmooth_cv u.1.1 - u.1.2 • u.2)
  fun_prop

/-- The equation of (40.6) is smooth where the pencil is invertible. -/
private lemma rootSmooth_eq_contDiffAt (a : Site L → ℝ) (E δ : ℝ)
    (u : ((Site L → ℝ) × ℝ) × (Site L → ℂ)) (hu : IsUnit (rootSmooth_pen a E δ u)) :
    ContDiffAt ℝ ∞ (rootSmooth_eq a E δ) u := by
  obtain ⟨U, hU⟩ := hu
  have h1 : ContDiffAt ℝ ∞ Ring.inverse (rootSmooth_pen a E δ u) :=
    hU ▸ contDiffAt_ringInverse ℝ U
  have h2 : ContDiffAt ℝ ∞ (fun u => Ring.inverse (rootSmooth_pen a E δ u)) u :=
    h1.comp u (rootSmooth_pen_contDiff a E δ).contDiffAt
  change ContDiffAt ℝ ∞ (fun u => u.2 - rootSmooth_dgo (Ring.inverse (rootSmooth_pen a E δ u))) u
  fun_prop

/-- The `ν`-derivative of the equation of (40.6) is `k ↦ k − η diag(G[k]G)`. -/
private lemma rootSmooth_eq_hasFDerivAt (a : Site L → ℝ) (E δ : ℝ) (p : (Site L → ℝ) × ℝ)
    (ν : Site L → ℂ) (U : (Matrix (Site L) (Site L) ℂ)ˣ)
    (hU : (U : Matrix (Site L) (Site L) ℂ) = rootSmooth_pen a E δ (p, ν)) :
    ∃ T : (Site L → ℂ) →L[ℝ] (Site L → ℂ),
      HasFDerivAt (fun ν' => rootSmooth_eq a E δ (p, ν')) T ν ∧
      ∀ k, T k = k - p.2 • rootSmooth_dgo (Ring.inverse (rootSmooth_pen a E δ (p, ν)) *
        rootSmooth_dg k * Ring.inverse (rootSmooth_pen a E δ (p, ν))) := by
  have hP : HasFDerivAt (fun ν' : Site L → ℂ => rootSmooth_pen a E δ (p, ν'))
      (rootSmooth_dg.comp ((0 : (Site L → ℂ) →L[ℝ] (Site L → ℂ)) -
        p.2 • ContinuousLinearMap.id ℝ (Site L → ℂ))) ν := by
    have h1 := ((hasFDerivAt_const (𝕜 := ℝ) (rootSmooth_cv p.1) ν).sub
      ((hasFDerivAt_id (𝕜 := ℝ) ν).const_smul p.2))
    exact (rootSmooth_dg.hasFDerivAt.comp ν h1).const_add (rootSmooth_base a E δ)
  have hI := hasFDerivAt_ringInverse (𝕜 := ℝ) U
  rw [hU] at hI
  have hT := (hasFDerivAt_id ν).sub (rootSmooth_dgo.hasFDerivAt.comp ν (hI.comp ν hP))
  refine ⟨_, hT, fun k => ?_⟩
  have hinv : ((U⁻¹ : (Matrix (Site L) (Site L) ℂ)ˣ) : Matrix (Site L) (Site L) ℂ) =
      Ring.inverse (rootSmooth_pen a E δ (p, ν)) := by
    rw [← hU, Ring.inverse_unit]
  change k - rootSmooth_dgo (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix (Site L) (Site L) ℂ)
    ((U⁻¹ : (Matrix (Site L) (Site L) ℂ)ˣ) : Matrix (Site L) (Site L) ℂ)
    ((U⁻¹ : (Matrix (Site L) (Site L) ℂ)ˣ) : Matrix (Site L) (Site L) ℂ))
    (rootSmooth_dg ((0 : (Site L → ℂ) →L[ℝ] (Site L → ℂ)) k - p.2 • k))) = _
  rw [hinv]
  simp only [zero_apply, zero_sub, map_neg, map_smul, ContinuousLinearMap.mulLeftRight_apply,
    neg_neg]

/-- The `ν`-derivative of the equation of (40.6) is invertible at the root for `η ≥ 0`. -/
private lemma rootSmooth_eq_isInvertible (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ : ℝ)
    (hδ : 0 < δ) (p : (Site L → ℝ) × ℝ) (hp : 0 ≤ p.2) :
    (fderiv ℝ (rootSmooth_eq a E δ) (p, rootSmooth_f a E δ p) ∘L
      ContinuousLinearMap.inr ℝ ((Site L → ℝ) × ℝ) (Site L → ℂ)).IsInvertible := by
  have hU0 := rootSmooth_pen_isUnit a ha E δ hδ p hp
  obtain ⟨U, hU⟩ := hU0
  obtain ⟨T, hT, hTk⟩ := rootSmooth_eq_hasFDerivAt a E δ p (rootSmooth_f a E δ p) U hU
  have hd : DifferentiableAt ℝ (rootSmooth_eq a E δ) (p, rootSmooth_f a E δ p) :=
    (rootSmooth_eq_contDiffAt a E δ _ ⟨U, hU⟩).differentiableAt (by simp)
  have h2 := hd.hasFDerivAt.comp (rootSmooth_f a E δ p)
    (hasFDerivAt_prodMk_right p (rootSmooth_f a E δ p))
  have heq : fderiv ℝ (rootSmooth_eq a E δ) (p, rootSmooth_f a E δ p) ∘L
      ContinuousLinearMap.inr ℝ ((Site L → ℝ) × ℝ) (Site L → ℂ) = T := h2.unique hT
  rw [heq]
  have hinj : Function.Injective T := by
    intro k1 k2 hk
    have h0 : T (k1 - k2) = 0 := by rw [map_sub, hk, sub_self]
    rw [hTk] at h0
    have hb := rootSmooth_apriori a ha E δ hδ p hp (k1 - k2) 0 h0
    rw [norm_zero, mul_zero] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)
  exact ⟨(LinearEquiv.ofInjectiveEndo (T : (Site L → ℂ) →ₗ[ℝ] (Site L → ℂ))
    hinj).toContinuousLinearEquiv, by ext k; rfl⟩

/-- The root of (40.6) at `z = −i` is smooth in (potential, `η`) at every `η > 0`. -/
private lemma rootSmooth_contDiffAt (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ : ℝ)
    (hδ : 0 < δ) (p : (Site L → ℝ) × ℝ) (hp : 0 < p.2) :
    ContDiffAt ℝ ∞ (rootSmooth_f a E δ) p := by
  have hU := rootSmooth_pen_isUnit a ha E δ hδ p hp.le
  have hcd := rootSmooth_eq_contDiffAt a E δ (p, rootSmooth_f a E δ p) hU
  have hinv := rootSmooth_eq_isInvertible a ha E δ hδ p hp.le
  have pn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hψ := hcd.contDiffAt_implicitFunction pn hinv
  have hψ0 := hcd.implicitFunction_apply_self pn hinv
  have hev := hcd.eventually_apply_implicitFunction pn hinv
  set ψ := hcd.implicitFunction pn hinv
  have hroot := rootSmooth_isRoot a ha E δ hδ p hp.le
  have hu0 : rootSmooth_eq a E δ (p, rootSmooth_f a E δ p) = 0 := by
    funext x
    simp only [rootSmooth_eq, Pi.sub_apply, rootSmooth_dgo_apply, Matrix.diag_apply,
      Pi.zero_apply]
    rw [← nonsing_inv_eq_ringInverse, ← rootSmooth_pencil_eq]
    exact sub_eq_zero.mpr (hroot.2.2 x)
  have hS : IsOpen {ν : Site L → ℂ | ∀ x, 0 < (ν x).im} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun x =>
      isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply x))
  have hmem : ψ p ∈ {ν : Site L → ℂ | ∀ x, 0 < (ν x).im} := by
    have h0 : ψ p = rootSmooth_f a E δ p := hψ0
    intro x
    rw [h0]
    have := (rootSmooth_facts a ha E δ hδ p hp.le).2.2.1 x
    exact this.1
  have hpos := hψ.continuousAt.preimage_mem_nhds (hS.mem_nhds hmem)
  have hη : ∀ᶠ q in nhds p, 0 < q.2 :=
    (continuous_snd.continuousAt (x := p)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hp)
  have heq : rootSmooth_f a E δ =ᶠ[nhds p] ψ := by
    filter_upwards [hev, hpos, hη] with q h1 h2 h3
    rw [hu0] at h1
    have hH := rootSmooth_torusHam_symm (L := L) q.1
    have hz : (-Complex.I).im ≤ 0 := by simp
    have hdet := root_isUnit_det _ hH a ha E δ q.2 hδ h3.le _ hz (ψ q) fun x => (h2 x).le
    have hr : IsCtRoot (torusHam L q.1) a E δ q.2 (-Complex.I) (ψ q) := by
      refine ⟨hdet, fun x => (h2 x).le, fun x => ?_⟩
      have := congrFun h1 x
      simp only [rootSmooth_eq, Pi.sub_apply, rootSmooth_dgo_apply, Matrix.diag_apply,
        Pi.zero_apply] at this
      rw [← nonsing_inv_eq_ringInverse] at this
      rw [rootSmooth_pencil_eq]
      exact sub_eq_zero.mp this
    exact (ctRoot_exists_unique _ hH a ha E δ q.2 hδ h3.le _ hz).unique
      (rootSmooth_isRoot a ha E δ hδ q h3.le) hr
  exact hψ.congr_of_eventuallyEq heq

/-- The root of (40.6) at `z = −i` is smooth on `η > 0`. -/
private lemma rootSmooth_contDiffOn (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ : ℝ)
    (hδ : 0 < δ) : ContDiffOn ℝ ∞ (rootSmooth_f a E δ) (Set.univ ×ˢ Set.Ioi 0) :=
  fun p hp => (rootSmooth_contDiffAt a ha E δ hδ p hp.2).contDiffWithinAt

end RootSmoothAux


/-- The regularized root at `−i` is `C³` in (potential, `η`) on `η > 0`. -/
theorem ctRoot_contDiff (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ : ℝ) (hδ : 0 < δ) :
    ContDiffOn ℝ 3
      (fun p : (Site L → ℝ) × ℝ => ctRoot (torusHam L p.1) a E δ p.2 (-Complex.I))
      (Set.univ ×ˢ Set.Ioi 0) := by
  exact (rootSmooth_contDiffOn a ha E δ hδ).of_le (WithTop.coe_le_coe.mpr le_top)

end Anderson2D.Native
