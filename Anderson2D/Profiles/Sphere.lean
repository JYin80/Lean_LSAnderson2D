module

public import Anderson2D.Profiles.Kernels
public import Anderson2D.Variation.Triangle
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sphere tests at a fixed scale, (42.1)–(42.4)

The stereographic map and the sphere tests `f_{R,x}`, the tests `Q_n`, `Z_n`, `E_n`, `B_{n,m}`
smoothed by the kernels, the chordal identity, conformal differential and gradient approximation
(42.2), the pair integrals (42.3) and the centroid bound (42.4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-- The stereographic map `X ↦ c (2u, 1 − |u|²)/(1 + |u|²)`, `u = (X − X₀)/R`. -/
def stereo (c R : ℝ) (X₀ X : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 5) :=
  (c / (1 + ‖R⁻¹ • (X - X₀)‖ ^ 2)) • WithLp.toLp 2 fun k : Fin 5 =>
    if h : (k : ℕ) < 4 then 2 * (WithLp.ofLp (R⁻¹ • (X - X₀))) ⟨k, h⟩
    else 1 - ‖R⁻¹ • (X - X₀)‖ ^ 2

/-- The sphere test `f_{R,x}(i)` (42.1). -/
def sphereTest (N : ℕ) (R : ℝ) (x : ℝ × ℝ) (i : Site N) : EuclideanSpace ℝ (Fin 5) :=
  stereo (sphereC N R) R (chordVec N x) (siteVec N i)

/-- `Q_n(x) = (P_{n−1} * Σ_i d_i(f_{R,·}))(x)`, `R = 2^n` (§42.1.2). -/
def testQ {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (n : ℕ) (x : ℝ × ℝ) : ℝ :=
  convPrev N n (fun y => ∑ i, rowEn W (sphereTest N (2 ^ n) y) i) x

/-- `Z_n(x) = (P_{n−1} * Σ_i Z_i(f_{R,·}))(x)` over the rows of `sel`. -/
def testZ {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (sel : Finset (Site N)) (n : ℕ)
    (x : ℝ × ℝ) : ℝ :=
  convPrev N n (fun y => ∑ i ∈ sel, rowZ W (sphereTest N (2 ^ n) y) i) x

/-- `E_n(x) = (P_{n−1} * Σ_i η_i d_i(f_{R,·}))(x)`. -/
def testE {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (η : Site N → ℝ) (n : ℕ)
    (x : ℝ × ℝ) : ℝ :=
  convPrev N n (fun y => ∑ i, η i * rowEn W (sphereTest N (2 ^ n) y) i) x

/-- `B_{n,m}(x) = Q_n(x) − (K_{n,m} * Q_m)(x)` (§42.2.1); zero at `n = m`. -/
def testB {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (n m : ℕ) (x : ℝ × ℝ) : ℝ :=
  if n ≤ m then 0 else
    testQ W n x - ∫ y in torusBox N, kerK N m (n - m) x y * testQ W m y

/-! ### The stereographic map on `ℝ⁴` -/

/-- The linear isometry `(a, t) ↦ (a, t)` of `ℝ⁴ × ℝ` onto `ℝ⁵`, the target of the stereographic
map of (42.1). -/
def sphere_embL : (EuclideanSpace ℝ (Fin 4) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 fun k : Fin 5 =>
        if h : (k : ℕ) < 4 then WithLp.ofLp p.1 ⟨k, h⟩ else p.2
      map_add' := fun p q => by
        ext k
        by_cases h : (k : ℕ) < 4 <;> simp [h]
      map_smul' := fun a p => by
        ext k
        by_cases h : (k : ℕ) < 4 <;> simp [h] }

private theorem sphere_embL_apply (a : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    sphere_embL (a, t) = WithLp.toLp 2 fun k : Fin 5 =>
      if h : (k : ℕ) < 4 then WithLp.ofLp a ⟨k, h⟩ else t := rfl

/-- `⟪(a, t), (b, s)⟫ = ⟪a, b⟫ + t s` in `ℝ⁵`. -/
private theorem sphere_inner_embL (a b : EuclideanSpace ℝ (Fin 4)) (t s : ℝ) :
    inner ℝ (sphere_embL (a, t)) (sphere_embL (b, s)) = inner ℝ a b + t * s := by
  simp only [sphere_embL_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, lt_irrefl, dite_false]
  simp [mul_comm]

/-- `‖(a, t)‖² = ‖a‖² + t²` in `ℝ⁵`. -/
private theorem sphere_norm_embL_sq (a : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    ‖sphere_embL (a, t)‖ ^ 2 = ‖a‖ ^ 2 + t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sphere_inner_embL, real_inner_self_eq_norm_sq]
  ring

/-- `‖(α v + β w, τ)‖² = α²‖v‖² + 2αβ⟪v, w⟫ + β²‖w‖² + τ²`. -/
private theorem sphere_norm_embL_comb (v w : EuclideanSpace ℝ (Fin 4)) (α β τ : ℝ) :
    ‖sphere_embL (α • v + β • w, τ)‖ ^ 2 =
      α ^ 2 * ‖v‖ ^ 2 + 2 * α * β * inner ℝ v w + β ^ 2 * ‖w‖ ^ 2 + τ ^ 2 := by
  rw [sphere_norm_embL_sq, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    sq_abs]
  ring

/-- The unit stereographic map `σ(v) = (2v, 1 − |v|²)/(1 + |v|²)` of (42.1), so that
`stereo c R X₀ X = c σ((X − X₀)/R)`. -/
def sphere_sig (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 5) :=
  (1 + ‖v‖ ^ 2)⁻¹ • sphere_embL ((2 : ℝ) • v, 1 - ‖v‖ ^ 2)

private theorem stereo_eq (c R : ℝ) (X₀ X : EuclideanSpace ℝ (Fin 4)) :
    stereo c R X₀ X = c • sphere_sig (R⁻¹ • (X - X₀)) := by
  rw [sphere_sig, smul_smul, ← div_eq_mul_inv, stereo, sphere_embL_apply]
  congr 1

/-- `|σ(v)| = 1`. -/
private theorem norm_sig (v : EuclideanSpace ℝ (Fin 4)) : ‖sphere_sig v‖ = 1 := by
  have hp : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have h2 : ‖sphere_sig v‖ ^ 2 = 1 := by
    rw [sphere_sig, norm_smul, mul_pow, sphere_norm_embL_sq, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_inv, abs_of_pos hp]
    field_simp
    norm_num
    ring
  have h0 : 0 ≤ ‖sphere_sig v‖ := norm_nonneg _
  nlinarith [h2, h0]

/-- The stereographic map of (42.1) takes values in the sphere of radius `|c|`:
`‖stereo c R X₀ X‖ = |c|`. -/
theorem sphere_norm_stereo (c R : ℝ) (X₀ X : EuclideanSpace ℝ (Fin 4)) :
    ‖stereo c R X₀ X‖ = |c| := by
  rw [stereo_eq, norm_smul, norm_sig, mul_one, Real.norm_eq_abs]

/-- `σ(v) − σ(w)` as a single vector of `ℝ⁴ × ℝ`. -/
private theorem sig_sub (v w : EuclideanSpace ℝ (Fin 4)) :
    sphere_sig v - sphere_sig w =
      sphere_embL ((2 * (1 + ‖v‖ ^ 2)⁻¹) • v + (-(2 * (1 + ‖w‖ ^ 2)⁻¹)) • w,
      (1 + ‖v‖ ^ 2)⁻¹ * (1 - ‖v‖ ^ 2) - (1 + ‖w‖ ^ 2)⁻¹ * (1 - ‖w‖ ^ 2)) := by
  rw [sphere_sig, sphere_sig, ← map_smul, ← map_smul, ← map_sub]
  refine congrArg sphere_embL (Prod.ext ?_ ?_)
  · simp only [Prod.fst_sub, Prod.smul_fst, smul_smul]
    module
  · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]

/-- The chordal identity `|σ(v) − σ(w)|² = 4|v − w|²/((1 + |v|²)(1 + |w|²))`. -/
private theorem norm_sig_sub_sq (v w : EuclideanSpace ℝ (Fin 4)) :
    ‖sphere_sig v - sphere_sig w‖ ^ 2 = 4 * ‖v - w‖ ^ 2 * (1 + ‖v‖ ^ 2)⁻¹ * (1 + ‖w‖ ^ 2)⁻¹ := by
  have hv : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hw : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [sig_sub, sphere_norm_embL_comb, norm_sub_sq_real]
  field_simp
  ring

/-- The differential `Dσ(v) k` of the unit stereographic map, the conformal differential of
(42.2). -/
def sphere_dsig (v k : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 5) :=
  (1 + ‖v‖ ^ 2)⁻¹ • sphere_embL ((2 : ℝ) • k, -(2 * inner ℝ v k)) -
    (2 * inner ℝ v k * ((1 + ‖v‖ ^ 2)⁻¹) ^ 2) • sphere_embL ((2 : ℝ) • v, 1 - ‖v‖ ^ 2)

private theorem dsig_eq (v k : EuclideanSpace ℝ (Fin 4)) :
    sphere_dsig v k = sphere_embL ((-(4 * inner ℝ v k * ((1 + ‖v‖ ^ 2)⁻¹) ^ 2)) • v +
      (2 * (1 + ‖v‖ ^ 2)⁻¹) • k, -(2 * inner ℝ v k) * (1 + ‖v‖ ^ 2)⁻¹ -
        2 * inner ℝ v k * ((1 + ‖v‖ ^ 2)⁻¹) ^ 2 * (1 - ‖v‖ ^ 2)) := by
  rw [sphere_dsig, ← map_smul, ← map_smul, ← map_sub]
  refine congrArg sphere_embL (Prod.ext ?_ ?_)
  · simp only [Prod.fst_sub, Prod.smul_fst, smul_smul]
    module
  · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    ring

/-- The conformal identity `|Dσ(v) k|² = 4|k|²/(1 + |v|²)²`. -/
private theorem norm_dsig_sq (v k : EuclideanSpace ℝ (Fin 4)) :
    ‖sphere_dsig v k‖ ^ 2 = 4 * ((1 + ‖v‖ ^ 2)⁻¹) ^ 2 * ‖k‖ ^ 2 := by
  have hv : 0 < 1 + ‖v‖ ^ 2 := by positivity
  rw [dsig_eq, sphere_norm_embL_comb]
  field_simp
  ring

/-- The exact remainder `|σ(v + h) − σ(v) − Dσ(v) h|² = 4|h|⁴/((1 + |v|²)²(1 + |v + h|²))`. -/
private theorem norm_sig_rem_sq (v h : EuclideanSpace ℝ (Fin 4)) :
    ‖sphere_sig (v + h) - sphere_sig v - sphere_dsig v h‖ ^ 2 =
      4 * ‖h‖ ^ 4 * ((1 + ‖v‖ ^ 2)⁻¹) ^ 2 * (1 + ‖v + h‖ ^ 2)⁻¹ := by
  have hv : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hw : 0 < 1 + ‖v + h‖ ^ 2 := by positivity
  have e : sphere_sig (v + h) - sphere_sig v - sphere_dsig v h =
      sphere_embL ((2 * (1 + ‖v + h‖ ^ 2)⁻¹ - 2 * (1 + ‖v‖ ^ 2)⁻¹ +
          4 * inner ℝ v h * ((1 + ‖v‖ ^ 2)⁻¹) ^ 2) • v +
        (2 * (1 + ‖v + h‖ ^ 2)⁻¹ - 2 * (1 + ‖v‖ ^ 2)⁻¹) • h,
        (1 + ‖v + h‖ ^ 2)⁻¹ * (1 - ‖v + h‖ ^ 2) - (1 + ‖v‖ ^ 2)⁻¹ * (1 - ‖v‖ ^ 2) +
          2 * inner ℝ v h * (1 + ‖v‖ ^ 2)⁻¹ +
          2 * inner ℝ v h * ((1 + ‖v‖ ^ 2)⁻¹) ^ 2 * (1 - ‖v‖ ^ 2)) := by
    rw [sig_sub, dsig_eq, ← map_sub]
    refine congrArg sphere_embL (Prod.ext ?_ ?_)
    · simp only [Prod.fst_sub]
      module
    · simp only [Prod.snd_sub]
      ring
  rw [e, sphere_norm_embL_comb]
  rw [norm_add_sq_real] at hw ⊢
  field_simp
  ring

/-- `σ` along the line `t ↦ v + t k` has derivative `Dσ(v) k` at `t = 0`. -/
private theorem hasDerivAt_sig_line (v k : EuclideanSpace ℝ (Fin 4)) :
    HasDerivAt (fun t : ℝ => sphere_sig (v + t • k)) (sphere_dsig v k) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => v + t • k) k 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const k).const_add v
  have hn := hγ.norm_sq
  have hne : (1 + ‖v + (0 : ℝ) • k‖ ^ 2) ≠ 0 := by positivity
  have hg := (hn.const_add 1).inv hne
  have he : HasDerivAt (fun t : ℝ => sphere_embL ((2 : ℝ) • (v + t • k), 1 - ‖v + t • k‖ ^ 2))
      (sphere_embL ((2 : ℝ) • k, -(2 * inner ℝ (v + (0 : ℝ) • k) k))) 0 := by
    have := sphere_embL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hγ.const_smul (2 : ℝ)).prodMk
      (hn.const_sub 1))
    convert this using 1
    rfl
  have := hg.smul he
  have hf : (fun t : ℝ => sphere_sig (v + t • k)) = fun t : ℝ =>
      (1 + ‖v + t • k‖ ^ 2)⁻¹ • sphere_embL ((2 : ℝ) • (v + t • k), 1 - ‖v + t • k‖ ^ 2) := rfl
  rw [hf]
  convert this using 1
  simp only [zero_smul, add_zero, sphere_dsig, Pi.inv_apply]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

/-- `σ` is differentiable. -/
private theorem differentiableAt_sig (v : EuclideanSpace ℝ (Fin 4)) :
    DifferentiableAt ℝ sphere_sig v := by
  have hn : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 4) => ‖w‖ ^ 2) v :=
    differentiableAt_id.norm_sq ℝ
  have hne : (1 + ‖v‖ ^ 2) ≠ 0 := by positivity
  have hg := (hn.const_add 1).inv hne
  have he : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin 4) => sphere_embL ((2 : ℝ) • w, 1 - ‖w‖ ^ 2)) v :=
    sphere_embL.differentiableAt.comp v ((differentiableAt_id.const_smul (2 : ℝ)).prodMk
      (hn.const_sub 1))
  exact hg.smul he

/-- The differential of `stereo` is `c R⁻¹ Dσ(u)`. -/
private theorem fderiv_stereo (c R : ℝ) (X₀ X w : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (stereo c R X₀) X w = c • sphere_dsig (R⁻¹ • (X - X₀)) (R⁻¹ • w) := by
  have hfun : stereo c R X₀ = fun Y => c • sphere_sig (R⁻¹ • (Y - X₀)) :=
    funext fun Y => stereo_eq c R X₀ Y
  have hd : DifferentiableAt ℝ (stereo c R X₀) X := by
    rw [hfun]
    have ha : DifferentiableAt ℝ (fun Y : EuclideanSpace ℝ (Fin 4) => R⁻¹ • (Y - X₀)) X :=
      (differentiableAt_id.sub_const X₀).const_smul R⁻¹
    exact ((differentiableAt_sig _).comp X ha).const_smul c
  have hl : HasLineDerivAt ℝ (stereo c R X₀) (c • sphere_dsig (R⁻¹ • (X - X₀)) (R⁻¹ • w)) X w := by
    unfold HasLineDerivAt
    have := (hasDerivAt_sig_line (R⁻¹ • (X - X₀)) (R⁻¹ • w)).const_smul c
    convert this using 2 with t
    rw [stereo_eq]
    congr 2
    rw [add_sub_right_comm, smul_add, smul_comm]
  rw [← hd.lineDeriv_eq_fderiv, hl.lineDeriv]

/-! ### The sphere tests -/

private theorem norm_inv_smul_sq (R : ℝ) (a : EuclideanSpace ℝ (Fin 4)) :
    ‖R⁻¹ • a‖ ^ 2 = (R ^ 2)⁻¹ * ‖a‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]

private theorem sphereTest_eq (N : ℕ) (R : ℝ) (x : ℝ × ℝ) (i : Site N) :
    sphereTest N R x i = sphereC N R • sphere_sig (R⁻¹ • (siteVec N i - chordVec N x)) :=
  stereo_eq _ _ _ _

/-- `λ_R(x − k) = 4c_R²/(R²(1 + |u_k|²)²)` with `u_k = (X_k − X_x)/R`. -/
private theorem sphereLam_site (N : ℕ) (R : ℝ) (x : ℝ × ℝ) (k : Site N) :
    sphereLam N R x (siteEmb k) = sphereC N R ^ 2 *
      (4 / R ^ 2 * ((1 + ‖R⁻¹ • (siteVec N k - chordVec N x)‖ ^ 2)⁻¹) ^ 2) := by
  rw [sphereLam, lamRaw, norm_inv_smul_sq, norm_sub_rev, siteVec]
  simp only [div_eq_mul_inv, mul_inv, inv_pow]
  ring

/-- (42.2): the chordal identity, the conformal differential and the gradient
approximation. -/
theorem sphere_identities :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (R : ℝ), 1 ≤ R → R ≤ N →
    ∀ (x : ℝ × ℝ) (i j : Site N),
      ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 = ‖siteVec N i - siteVec N j‖ ^ 2 *
          Real.sqrt (sphereLam N R x (siteEmb i) * sphereLam N R x (siteEmb j)) ∧
      (∀ w, ‖fderiv ℝ (stereo (sphereC N R) R (chordVec N x)) (siteVec N j) w‖ ^ 2 =
          sphereLam N R x (siteEmb j) * ‖w‖ ^ 2) ∧
      ‖sphereTest N R x i - sphereTest N R x j -
          fderiv ℝ (stereo (sphereC N R) R (chordVec N x)) (siteVec N j)
            (siteVec N i - siteVec N j)‖ ≤
        C * Real.sqrt (sphereLam N R x (siteEmb j)) * ‖siteVec N i - siteVec N j‖ ^ 2 / R := by
  refine ⟨1, one_pos, fun N _ R hR1 _ x i j => ?_⟩
  have hR : 0 < R := lt_of_lt_of_le one_pos hR1
  set c := sphereC N R with hc
  set X₀ := chordVec N x
  set vi := R⁻¹ • (siteVec N i - X₀) with hvi
  set vj := R⁻¹ • (siteVec N j - X₀) with hvj
  set gi := (1 + ‖vi‖ ^ 2)⁻¹ with hgi
  set gj := (1 + ‖vj‖ ^ 2)⁻¹ with hgj
  have hgi0 : 0 ≤ gi := by positivity
  have hgj0 : 0 ≤ gj := by positivity
  have hvij : vi = vj + R⁻¹ • (siteVec N i - siteVec N j) := by
    rw [hvi, hvj, ← smul_add]
    congr 1
    abel
  have hdiff : vi - vj = R⁻¹ • (siteVec N i - siteVec N j) := by
    rw [hvij]
    abel
  have hLi : sphereLam N R x (siteEmb i) = c ^ 2 * (4 / R ^ 2 * gi ^ 2) := sphereLam_site N R x i
  have hLj : sphereLam N R x (siteEmb j) = c ^ 2 * (4 / R ^ 2 * gj ^ 2) := sphereLam_site N R x j
  have hsqj : Real.sqrt (sphereLam N R x (siteEmb j)) = 2 * |c| * gj / R := by
    rw [hLj, show c ^ 2 * (4 / R ^ 2 * gj ^ 2) = (2 * |c| * gj / R) ^ 2 by
      rw [div_pow, mul_pow, mul_pow, sq_abs]
      ring]
    exact Real.sqrt_sq (by positivity)
  have hfd : ∀ w, fderiv ℝ (stereo c R X₀) (siteVec N j) w = c • sphere_dsig vj (R⁻¹ • w) :=
    fun w => fderiv_stereo c R X₀ (siteVec N j) w
  have e1 : sphereTest N R x i = c • sphere_sig vi := sphereTest_eq N R x i
  have e2 : sphereTest N R x j = c • sphere_sig vj := sphereTest_eq N R x j
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2, ← smul_sub, norm_smul, mul_pow, norm_sig_sub_sq, hdiff,
      norm_inv_smul_sq, hLi, hLj]
    rw [show c ^ 2 * (4 / R ^ 2 * gi ^ 2) * (c ^ 2 * (4 / R ^ 2 * gj ^ 2)) =
        (c ^ 2 * (4 / R ^ 2) * gi * gj) ^ 2 by ring,
      Real.sqrt_sq (by positivity), Real.norm_eq_abs, sq_abs]
    simp only [div_eq_mul_inv]
    ring
  · intro w
    rw [hfd, norm_smul, mul_pow, norm_dsig_sq, norm_inv_smul_sq R w, hLj, Real.norm_eq_abs, sq_abs]
    simp only [div_eq_mul_inv]
    ring
  · rw [hfd, e1, e2, ← smul_sub, ← smul_sub, norm_smul, hsqj, hvij,
      Real.norm_eq_abs]
    set h := R⁻¹ • (siteVec N i - siteVec N j) with hh
    have hrem : ‖sphere_sig (vj + h) - sphere_sig vj - sphere_dsig vj h‖ ≤ 2 * ‖h‖ ^ 2 * gj := by
      have hw : 0 < 1 + ‖vj + h‖ ^ 2 := by positivity
      have hw1 : (1 + ‖vj + h‖ ^ 2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖vj + h‖])
      rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, norm_sig_rem_sq]
      have : 0 ≤ ‖h‖ ^ 4 * gj ^ 2 := by positivity
      calc 4 * ‖h‖ ^ 4 * gj ^ 2 * (1 + ‖vj + h‖ ^ 2)⁻¹ ≤ 4 * ‖h‖ ^ 4 * gj ^ 2 * 1 := by
            gcongr
        _ = (2 * ‖h‖ ^ 2 * gj) ^ 2 := by ring
    have hh2 : ‖h‖ ^ 2 = (R ^ 2)⁻¹ * ‖siteVec N i - siteVec N j‖ ^ 2 := norm_inv_smul_sq _ _
    calc |c| * ‖sphere_sig (vj + h) - sphere_sig vj - sphere_dsig vj h‖
        ≤ |c| * (2 * ‖h‖ ^ 2 * gj) := by
          gcongr
      _ = 1 * (2 * |c| * gj / R) * ‖siteVec N i - siteVec N j‖ ^ 2 / R := by
          rw [hh2]
          field_simp

/-- `c_R > 0`. -/
private theorem sphereC_pos (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) : 0 < sphereC N R := by
  have h := sphereLam_pos N hR 0 0
  have h0 : 0 ≤ sphereC N R := by
    unfold sphereC
    positivity
  rcases h0.lt_or_eq with h0 | h0
  · exact h0
  · rw [sphereLam, ← h0] at h
    simp at h

/-- (42.4): `d_i(f)²/α_i ≤ 4c_R² Z_i(f)` for any nonnegative `W`. -/
theorem sphere_centroid {N : ℕ} [NeZero N] (R : ℝ) (hR : 0 < R) (x : ℝ × ℝ)
    (W : Site N → Site N → ℝ) (hW : ∀ i k, 0 ≤ W i k) (i : Site N) :
    rowEn W (sphereTest N R x) i ^ 2 / wAlpha W i ≤
      4 * sphereC N R ^ 2 * rowZ W (sphereTest N R x) i := by
  set f := sphereTest N R x with hf
  set c := sphereC N R
  have hnorm : ∀ k, ‖f k‖ = c := fun k => by
    rw [hf, sphereTest, sphere_norm_stereo, abs_of_pos (sphereC_pos N hR)]
  have hin : inner ℝ (f i) (rowCent W f i) = -(rowEn W f i / 2) := by
    rw [rowCent, inner_sum, rowEn, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      hnorm, hnorm]
    ring
  have hd : rowEn W f i ^ 2 ≤ 4 * c ^ 2 * ‖rowCent W f i‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm (f i) (rowCent W f i)
    rw [hin, abs_neg, hnorm, abs_div, abs_two] at h1
    have h2 : |rowEn W f i| ≤ 2 * (c * ‖rowCent W f i‖) := by linarith
    calc rowEn W f i ^ 2 = |rowEn W f i| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * (c * ‖rowCent W f i‖)) ^ 2 := by gcongr
      _ = 4 * c ^ 2 * ‖rowCent W f i‖ ^ 2 := by ring
  have hα : 0 ≤ wAlpha W i := Finset.sum_nonneg fun k _ => hW i k
  rw [rowZ, mul_div_assoc']
  exact div_le_div_of_nonneg_right hd hα

/-! ### Scalar inequalities for the pair integrals -/

/-- The profile `4s²/(s² + P)²` of (42.1), so that `λ_s = c_s² · sphere_kap s ρ²` at squared chord
distance `ρ²`. -/
def sphere_kap (s P : ℝ) : ℝ := 4 * s ^ 2 / (s ^ 2 + P) ^ 2

private theorem kap_nonneg (s P : ℝ) : 0 ≤ sphere_kap s P := by
  unfold sphere_kap
  positivity

/-- `R²/(R² + P) ≤ 4R² Σ_{m ≤ K} sphere_kap (2^m R) P` for `P ≤ (2^K R)²`. -/
private theorem dyadic_cover {R : ℝ} (hR : 0 < R) :
    ∀ (K : ℕ) {P : ℝ}, 0 ≤ P → P ≤ (2 ^ K * R) ^ 2 →
      R ^ 2 / (R ^ 2 + P) ≤ 4 * R ^ 2 * ∑ m ∈ Finset.range (K + 1), sphere_kap (2 ^ m * R) P := by
  intro K
  induction K with
  | zero =>
    intro P hP hPK
    simp only [pow_zero, one_mul] at hPK
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, sphere_kap]
    have hA : 0 < R ^ 2 + P := by positivity
    have h1 : R ^ 2 / (R ^ 2 + P) ≤ 1 := (div_le_one hA).mpr (by linarith)
    have h2 : 1 ≤ 4 * R ^ 2 * (4 * R ^ 2 / (R ^ 2 + P) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have : (R ^ 2 + P) ^ 2 ≤ (2 * R ^ 2) ^ 2 := by
        gcongr
        linarith
      nlinarith
    linarith
  | succ K ih =>
    intro P hP hPK
    rw [Finset.sum_range_succ, mul_add]
    have hk := kap_nonneg (2 ^ (K + 1) * R) P
    by_cases hc : P ≤ (2 ^ K * R) ^ 2
    · have := ih hP hc
      nlinarith [sq_nonneg R]
    · push Not at hc
      set s := 2 ^ (K + 1) * R with hs
      have hs2 : s ^ 2 = 4 * (2 ^ K * R) ^ 2 := by rw [hs, pow_succ]; ring
      have hs0 : 0 < s ^ 2 := by positivity
      have hS : 0 ≤ 4 * R ^ 2 * ∑ m ∈ Finset.range (K + 1), sphere_kap (2 ^ m * R) P :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => kap_nonneg _ P)
      have hP0 : 0 < P := lt_of_le_of_lt (by positivity) hc
      have h1 : R ^ 2 / (R ^ 2 + P) ≤ 4 * R ^ 2 / s ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) hs0]
        nlinarith [sq_nonneg R]
      have h2 : 4 * R ^ 2 / s ^ 2 ≤ 4 * R ^ 2 * sphere_kap s P := by
        unfold sphere_kap
        rw [div_le_iff₀ hs0, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : (s ^ 2 + P) ^ 2 ≤ (2 * s ^ 2) ^ 2 := by
          gcongr
          linarith
        nlinarith [sq_nonneg R,
          mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * R ^ 2)]
      linarith

/-- (42.3), first line, Cauchy–Schwarz: `4R²r²uw ≤ (r²/2)(4R²u² + 4R²w²)`. -/
private theorem pair_cs {R r u w : ℝ} :
    4 * R ^ 2 * r ^ 2 * u * w ≤ r ^ 2 / 2 * (4 * R ^ 2 * u ^ 2 + 4 * R ^ 2 * w ^ 2) := by
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg R)) (sq_nonneg (u - w))]

/-- (42.3), second line, pointwise: with `u = 1/(R² + a²)`, `w = 1/(R² + b²)` and
`|a − b| ≤ r`, `|4R²r²uw − 4R²r²w²| ≤ (r³/(4R))(12R²w² + 4R²u²)`. -/
private theorem pair_grad {R r a b : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : |a - b| ≤ r) :
    |4 * R ^ 2 * r ^ 2 * (R ^ 2 + a ^ 2)⁻¹ * (R ^ 2 + b ^ 2)⁻¹ -
        r ^ 2 * (4 * R ^ 2 * ((R ^ 2 + b ^ 2)⁻¹) ^ 2)| ≤
      r ^ 3 / (4 * R) * (3 * (4 * R ^ 2 * ((R ^ 2 + b ^ 2)⁻¹) ^ 2) +
        4 * R ^ 2 * ((R ^ 2 + a ^ 2)⁻¹) ^ 2) := by
  set u := (R ^ 2 + a ^ 2)⁻¹ with hu
  set w := (R ^ 2 + b ^ 2)⁻¹ with hw
  have hA : 0 < R ^ 2 + a ^ 2 := by positivity
  have hB : 0 < R ^ 2 + b ^ 2 := by positivity
  have hu0 : 0 < u := by positivity
  have hw0 : 0 < w := by positivity
  have hua : u * (R ^ 2 + a ^ 2) = 1 := inv_mul_cancel₀ hA.ne'
  have hwb : w * (R ^ 2 + b ^ 2) = 1 := inv_mul_cancel₀ hB.ne'
  have hdiff : u - w = (b ^ 2 - a ^ 2) * u * w := by
    have : u - w = u * w * ((R ^ 2 + b ^ 2) - (R ^ 2 + a ^ 2)) := by
      rw [mul_sub, mul_assoc, hwb, mul_comm u w, mul_assoc, hua]
      ring
    rw [this]
    ring
  have hsq : |b ^ 2 - a ^ 2| ≤ r * (a + b) := by
    rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring, abs_mul, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ b + a), abs_sub_comm]
    rw [add_comm b a]
    exact mul_le_mul_of_nonneg_right hab (by positivity)
  have h2a : 2 * R * a * u ≤ 1 := by
    have : 2 * R * a ≤ R ^ 2 + a ^ 2 := by nlinarith [sq_nonneg (R - a)]
    calc 2 * R * a * u ≤ (R ^ 2 + a ^ 2) * u := mul_le_mul_of_nonneg_right this hu0.le
      _ = 1 := by rw [mul_comm]; exact hua
  have h2b : 2 * R * b * w ≤ 1 := by
    have : 2 * R * b ≤ R ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (R - b)]
    calc 2 * R * b * w ≤ (R ^ 2 + b ^ 2) * w := mul_le_mul_of_nonneg_right this hw0.le
      _ = 1 := by rw [mul_comm]; exact hwb
  have key : 4 * R * u * w ^ 2 * (a + b) ≤ 3 * w ^ 2 + u ^ 2 := by
    have e1 : 4 * R * u * w ^ 2 * a ≤ 2 * w ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h2a (by positivity : (0 : ℝ) ≤ 2 * w ^ 2)]
    have e2 : 4 * R * u * w ^ 2 * b ≤ 2 * u * w := by
      nlinarith [mul_le_mul_of_nonneg_right h2b (by positivity : (0 : ℝ) ≤ 2 * u * w)]
    nlinarith [sq_nonneg (u - w)]
  have lhs : 4 * R ^ 2 * r ^ 2 * u * w - r ^ 2 * (4 * R ^ 2 * w ^ 2) =
      4 * R ^ 2 * r ^ 2 * w * ((b ^ 2 - a ^ 2) * u * w) := by
    rw [← hdiff]
    ring
  rw [lhs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * R ^ 2 * r ^ 2 * w),
    abs_mul, abs_mul, abs_of_pos hu0, abs_of_pos hw0]
  calc 4 * R ^ 2 * r ^ 2 * w * (|b ^ 2 - a ^ 2| * u * w)
      ≤ 4 * R ^ 2 * r ^ 2 * w * (r * (a + b) * u * w) := by gcongr
    _ = r ^ 3 * R * (4 * R * u * w ^ 2 * (a + b)) := by ring
    _ ≤ r ^ 3 * R * (3 * w ^ 2 + u ^ 2) := by gcongr
    _ = r ^ 3 / (4 * R) * (3 * (4 * R ^ 2 * w ^ 2) + 4 * R ^ 2 * u ^ 2) := by
      field_simp

/-- (42.3), first line, pointwise: the pair density is dominated by the profiles at the scales
`2^m R ≤ 2^K R` around both centres and by the profile at scale `2r` around `j`. -/
private theorem pair_log {R r a b : ℝ} {K : ℕ} (hR : 0 < R) (hr : 0 < r) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hrab : r ≤ a + b) (hab : |a - b| ≤ r) (hK : 3 * r ≤ 2 ^ K * R) :
    4 * R ^ 2 * r ^ 2 / ((R ^ 2 + a ^ 2) * (R ^ 2 + b ^ 2)) ≤
      32 * R ^ 2 * (∑ m ∈ Finset.range (K + 1),
        (sphere_kap (2 ^ m * R) (a ^ 2) + sphere_kap (2 ^ m * R) (b ^ 2))) +
        4 * R ^ 2 * sphere_kap (2 * r) (b ^ 2) := by
  have hA : 0 < R ^ 2 + a ^ 2 := by positivity
  have hB : 0 < R ^ 2 + b ^ 2 := by positivity
  have hS : 0 ≤ (∑ m ∈ Finset.range (K + 1),
      (sphere_kap (2 ^ m * R) (a ^ 2) + sphere_kap (2 ^ m * R) (b ^ 2))) :=
    Finset.sum_nonneg fun m _ => add_nonneg (kap_nonneg _ _) (kap_nonneg _ _)
  have hT := kap_nonneg (2 * r) (b ^ 2)
  have hab' := abs_le.mp hab
  by_cases hb2 : b ≤ 2 * r
  · have hK0 : 0 ≤ 2 ^ K * R := by positivity
    have hca := dyadic_cover hR K (sq_nonneg a) (pow_le_pow_left₀ ha (by linarith) 2)
    have hcb := dyadic_cover hR K (sq_nonneg b) (pow_le_pow_left₀ hb (by linarith) 2)
    have h1 : 4 * R ^ 2 * r ^ 2 / ((R ^ 2 + a ^ 2) * (R ^ 2 + b ^ 2)) ≤
        8 * (R ^ 2 / (R ^ 2 + a ^ 2) + R ^ 2 / (R ^ 2 + b ^ 2)) := by
      rw [div_add_div _ _ hA.ne' hB.ne', mul_div_assoc', div_le_div_iff₀ (by positivity)
        (by positivity)]
      have hr2 : r ^ 2 ≤ 2 * (R ^ 2 + a ^ 2) + 2 * (R ^ 2 + b ^ 2) := by
        nlinarith [sq_nonneg (a - b), mul_self_le_mul_self hr.le hrab]
      have := mul_le_mul_of_nonneg_left hr2 (by positivity :
        (0 : ℝ) ≤ 4 * R ^ 2 * ((R ^ 2 + a ^ 2) * (R ^ 2 + b ^ 2)))
      nlinarith [this]
    rw [Finset.sum_add_distrib]
    nlinarith [h1, hca, hcb]
  · push Not at hb2
    have hkap : 4 * R ^ 2 * r ^ 2 / ((R ^ 2 + a ^ 2) * (R ^ 2 + b ^ 2)) ≤
        4 * R ^ 2 * sphere_kap (2 * r) (b ^ 2) := by
      unfold sphere_kap
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : 4 * r ^ 2 + b ^ 2 ≤ 2 * b ^ 2 := by nlinarith
      have h5 : b ^ 2 ≤ 4 * a ^ 2 := by nlinarith
      have key : ((2 * r) ^ 2 + b ^ 2) ^ 2 ≤ 16 * ((R ^ 2 + a ^ 2) * (R ^ 2 + b ^ 2)) := by
        have e1 : ((2 * r) ^ 2 + b ^ 2) ^ 2 ≤ (2 * b ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have e2 : (2 * b ^ 2) ^ 2 ≤ 16 * (a ^ 2 * b ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg b)]
        have e3 : a ^ 2 * b ^ 2 ≤ (R ^ 2 + a ^ 2) * (R ^ 2 + b ^ 2) := by
          gcongr <;> nlinarith [sq_nonneg R]
        linarith
      nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 4 * R ^ 2 * r ^ 2)]
    nlinarith [hS]

/-! ### Integrals of the profiles over the fundamental domain -/

private theorem measurableSet_torusBox (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem integrableOn_box (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (torusBox N) := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

private theorem lamRaw_eq_kap (N : ℕ) {s : ℝ} (hs : s ≠ 0) (x y : ℝ × ℝ) :
    lamRaw N s x y = sphere_kap s (‖chordVec N x - chordVec N y‖ ^ 2) := by
  have hP : 0 ≤ ‖chordVec N x - chordVec N y‖ ^ 2 := by positivity
  have h2 : 0 < s ^ 2 := by positivity
  have h3 : 0 < s ^ 2 + ‖chordVec N x - chordVec N y‖ ^ 2 := by positivity
  unfold lamRaw sphere_kap
  field_simp

private theorem lamRaw_nonneg (N : ℕ) (s : ℝ) (x y : ℝ × ℝ) : 0 ≤ lamRaw N s x y := by
  unfold lamRaw
  positivity

/-- `λ_s(· − y)` is integrable over `[0, N)²`. -/
private theorem integrableOn_lamRaw (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (y : ℝ × ℝ) :
    IntegrableOn (fun x => lamRaw N s x y) (torusBox N) := by
  have h1 := sphereLam_integral N hs y
  have hI : Integrable (fun x => sphereLam N s x y) (volume.restrict (torusBox N)) :=
    Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hc : sphereC N s ≠ 0 := (sphereC_pos N hs).ne'
  have := hI.const_mul (sphereC N s ^ 2)⁻¹
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [sphereLam]
  field_simp

/-- `∫_{[0,N)²} λ_s^{raw}(x − y) dx = c_s^{−2}`. -/
private theorem integral_lamRaw (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (y : ℝ × ℝ) :
    ∫ x in torusBox N, lamRaw N s x y = (sphereC N s ^ 2)⁻¹ := by
  have h1 := sphereLam_integral N hs y
  simp only [sphereLam] at h1
  rw [integral_const_mul] at h1
  exact eq_inv_of_mul_eq_one_right h1

/-- The squared chord length `(N/π)²(2 − 2cos(2πt/N))` of one coordinate of `X_x − X_0`
(§42.1.1). -/
def sphere_chordE (N : ℕ) (t : ℝ) : ℝ :=
  ((N : ℝ) / Real.pi) ^ 2 * (2 - 2 * Real.cos (2 * Real.pi * t / N))

private theorem chord_sq_zero (N : ℕ) (x : ℝ × ℝ) :
    ‖chordVec N x - chordVec N 0‖ ^ 2 = sphere_chordE N x.1 + sphere_chordE N x.2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, chordVec]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Prod.fst_zero,
    Prod.snd_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, Matrix.head_cons,
    Matrix.tail_cons, sphere_chordE]
  have e1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x.1 / N)
  have e2 := Real.sin_sq_add_cos_sq (2 * Real.pi * x.2 / N)
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2

private theorem chordE_nonneg (N : ℕ) (t : ℝ) : 0 ≤ sphere_chordE N t := by
  unfold sphere_chordE
  have := Real.cos_le_one (2 * Real.pi * t / N)
  have : 0 ≤ 2 - 2 * Real.cos (2 * Real.pi * t / N) := by linarith
  positivity

/-- `e(t) ≤ 4t²`: the chord is at most the arc. -/
private theorem chordE_le (N : ℕ) [NeZero N] (t : ℝ) : sphere_chordE N t ≤ 4 * t ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hc := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * t / N)
  unfold sphere_chordE
  have hq : 0 ≤ ((N : ℝ) / Real.pi) ^ 2 := by positivity
  calc ((N : ℝ) / Real.pi) ^ 2 * (2 - 2 * Real.cos (2 * Real.pi * t / N))
      ≤ ((N : ℝ) / Real.pi) ^ 2 * (2 * Real.pi * t / N) ^ 2 := by
        gcongr
        linarith
    _ = 4 * t ^ 2 := by
        field_simp
        ring

private theorem chordE_eq_sin (N : ℕ) (t : ℝ) :
    sphere_chordE N t = 4 * ((N : ℝ) / Real.pi) ^ 2 * Real.sin (Real.pi * t / N) ^ 2 := by
  unfold sphere_chordE
  rw [show 2 * Real.pi * t / N = 2 * (Real.pi * t / N) by ring, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq (Real.pi * t / N)
  linear_combination (-4 * ((N : ℝ) / Real.pi) ^ 2) * this

/-- Jordan's inequality for the chord: `e(u) ≥ 16u²/π²` for `0 ≤ u ≤ N/2`. -/
private theorem chordE_ge_aux (N : ℕ) [NeZero N] {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ N / 2) :
    16 / Real.pi ^ 2 * u ^ 2 ≤
      4 * ((N : ℝ) / Real.pi) ^ 2 * Real.sin (Real.pi * u / N) ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hπ := Real.pi_pos
  have hz0 : 0 ≤ Real.pi * u / N := by positivity
  have hz1 : Real.pi * u / N ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hj := Real.mul_le_sin hz0 hz1
  have h2 : 2 / Real.pi * (Real.pi * u / N) = 2 * u / N := by field_simp
  rw [h2] at hj
  have h0 : 0 ≤ 2 * u / N := by positivity
  have hsq : (2 * u / N) ^ 2 ≤ Real.sin (Real.pi * u / N) ^ 2 := pow_le_pow_left₀ h0 hj 2
  calc 16 / Real.pi ^ 2 * u ^ 2 = 4 * ((N : ℝ) / Real.pi) ^ 2 * (2 * u / N) ^ 2 := by
        field_simp
        ring
    _ ≤ 4 * ((N : ℝ) / Real.pi) ^ 2 * Real.sin (Real.pi * u / N) ^ 2 := by gcongr

/-- `e(t) ≥ 16 min(t, N − t)²/π²` on `[0, N]`. -/
private theorem chordE_ge (N : ℕ) [NeZero N] {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ N) :
    16 / Real.pi ^ 2 * t ^ 2 ≤ sphere_chordE N t ∨
      16 / Real.pi ^ 2 * (N - t) ^ 2 ≤ sphere_chordE N t := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [chordE_eq_sin]
  by_cases h : t ≤ N / 2
  · exact Or.inl (chordE_ge_aux N ht0 h)
  · right
    have e : Real.sin (Real.pi * t / N) = Real.sin (Real.pi * (N - t) / N) := by
      rw [show Real.pi * (N - t) / N = Real.pi - Real.pi * t / N by field_simp, Real.sin_pi_sub]
    rw [e]
    exact chordE_ge_aux N (by linarith) (by linarith)

/-- The one-dimensional majorant `s/(s² + κt²) + s/(s² + κ(N − t)²)`, `κ = 16/π²`, of the
profile of (42.1) along one coordinate of `[0, N]`. -/
def sphere_hmaj (N : ℕ) (s t : ℝ) : ℝ :=
  s / (s ^ 2 + 16 / Real.pi ^ 2 * t ^ 2) + s / (s ^ 2 + 16 / Real.pi ^ 2 * ((N : ℝ) - t) ^ 2)

private theorem continuous_hmaj (N : ℕ) {s : ℝ} (hs : 0 < s) : Continuous (sphere_hmaj N s) := by
  unfold sphere_hmaj
  refine Continuous.add ?_ ?_
  · exact continuous_const.div (by fun_prop) fun t => by positivity
  · exact continuous_const.div (by fun_prop) fun t => by positivity

private theorem hmaj_nonneg (N : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 ≤ sphere_hmaj N s t := by
  unfold sphere_hmaj
  positivity

/-- `∫_0^N (s/(s² + κt²) + s/(s² + κ(N − t)²)) dt ≤ π²/4`. -/
private theorem integral_hmaj_le (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) :
    ∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t ≤ Real.pi ^ 2 / 4 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hπ := Real.pi_pos
  set F : ℝ → ℝ := fun t => Real.pi / 4 * (Real.arctan (4 * t / (Real.pi * s)) -
    Real.arctan (4 * ((N : ℝ) - t) / (Real.pi * s))) with hF
  have hd : ∀ t, HasDerivAt F (sphere_hmaj N s t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 4 * t / (Real.pi * s)) (4 * 1 / (Real.pi * s)) t :=
      ((hasDerivAt_id t).const_mul 4).div_const _
    have h2 : HasDerivAt (fun t : ℝ => 4 * ((N : ℝ) - t) / (Real.pi * s))
        (4 * (-1) / (Real.pi * s)) t :=
      (((hasDerivAt_id t).const_sub (N : ℝ)).const_mul 4).div_const _
    have := (h1.arctan.sub h2.arctan).const_mul (Real.pi / 4)
    convert this using 1
    unfold sphere_hmaj
    field_simp
    ring
  have hint : IntervalIntegrable (sphere_hmaj N s) volume 0 (N : ℝ) :=
    (continuous_hmaj N hs).intervalIntegrable _ _
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hN.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint]
  simp only [hF, sub_self, mul_zero, zero_div, Real.arctan_zero, sub_zero, zero_sub]
  have ha := Real.arctan_lt_pi_div_two (4 * N / (Real.pi * s))
  nlinarith

/-- `s/(s² + e(t)) ≤` the one-dimensional majorant on `[0, N]`. -/
private theorem chord_frac_le (N : ℕ) [NeZero N] {s t : ℝ} (hs : 0 < s) (ht0 : 0 ≤ t)
    (ht : t ≤ N) : s / (s ^ 2 + sphere_chordE N t) ≤ sphere_hmaj N s t := by
  unfold sphere_hmaj
  have h1 : 0 ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * t ^ 2) := by positivity
  have h2 : 0 ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * ((N : ℝ) - t) ^ 2) := by positivity
  rcases chordE_ge N ht0 ht with h | h
  · have : s / (s ^ 2 + sphere_chordE N t) ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * t ^ 2) :=
      div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)
    linarith
  · have : s / (s ^ 2 + sphere_chordE N t) ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * ((N : ℝ) - t) ^ 2) :=
      div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)
    linarith

/-- `c_s^{−2} = ∫_{[0,N)²} λ_s^{raw} ≤ 64` for every `s > 0`: the torus is two-dimensional. -/
private theorem integral_lamRaw_le (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) :
    ∫ x in torusBox N, lamRaw N s x 0 ≤ 64 := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have hmeas := measurableSet_torusBox N
  have hgi : Integrable (fun x : ℝ × ℝ => 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2))
      (volume.restrict (torusBox N)) :=
    integrableOn_box N (by
      have := continuous_hmaj N hs
      fun_prop)
  have hpt : ∀ x ∈ torusBox N,
      lamRaw N s x 0 ≤ 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2) := by
    intro x hx
    obtain ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩ := hx
    rw [lamRaw_eq_kap N hs.ne', chord_sq_zero]
    have e1 := chordE_nonneg N x.1
    have e2 := chordE_nonneg N x.2
    have f1 := chord_frac_le N hs h10 h11.le
    have f2 := chord_frac_le N hs h20 h21.le
    have hk : sphere_kap s (sphere_chordE N x.1 + sphere_chordE N x.2) ≤
        4 * (s / (s ^ 2 + sphere_chordE N x.1) * (s / (s ^ 2 + sphere_chordE N x.2))) := by
      unfold sphere_kap
      rw [div_mul_div_comm, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have : (s ^ 2 + sphere_chordE N x.1) * (s ^ 2 + sphere_chordE N x.2) ≤
          (s ^ 2 + (sphere_chordE N x.1 + sphere_chordE N x.2)) ^ 2 := by
        nlinarith [mul_nonneg e1 e2, sq_nonneg s]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * s ^ 2)]
    calc sphere_kap s (sphere_chordE N x.1 + sphere_chordE N x.2)
        ≤ 4 * (s / (s ^ 2 + sphere_chordE N x.1) * (s / (s ^ 2 + sphere_chordE N x.2))) := hk
      _ ≤ 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2) := by
        gcongr
        · exact hmaj_nonneg N hs _
  have hle := integral_mono_of_nonneg (ae_of_all _ fun x => lamRaw_nonneg N s x 0) hgi
    (ae_restrict_of_forall_mem hmeas hpt)
  have hprod : ∫ x in torusBox N, 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2) =
      4 * ((∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t) *
        ∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t) := by
    rw [integral_const_mul, torusBox, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul]
  have hI := integral_hmaj_le N hs
  have hI0 : 0 ≤ ∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t :=
    setIntegral_nonneg measurableSet_Ico fun t _ => hmaj_nonneg N hs t
  have hπ2 : Real.pi ^ 2 / 4 ≤ 4 := by nlinarith
  rw [hprod] at hle
  nlinarith [mul_le_mul hI hI hI0 (by positivity)]

/-- `∫_{[0,N)²} λ_R^{raw} ≥ 1/16` for `0 < R ≤ N`, from the square `[0, R/4)²`. -/
private theorem integral_lamRaw_ge (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) :
    1 / 16 ≤ ∫ x in torusBox N, lamRaw N R x 0 := by
  set S : Set (ℝ × ℝ) := Set.Ico 0 (R / 4) ×ˢ Set.Ico 0 (R / 4) with hS
  have hSm : MeasurableSet S := measurableSet_Ico.prod measurableSet_Ico
  have hSB : S ⊆ torusBox N :=
    Set.prod_mono (Set.Ico_subset_Ico_right (by linarith))
      (Set.Ico_subset_Ico_right (by linarith))
  have hint : IntegrableOn (fun x => lamRaw N R x 0) (torusBox N) := integrableOn_lamRaw N hR 0
  have h1 : ∫ x in S, lamRaw N R x 0 ≤ ∫ x in torusBox N, lamRaw N R x 0 :=
    setIntegral_mono_set hint (ae_of_all _ fun x => lamRaw_nonneg N R x 0)
      (Eventually.of_forall hSB)
  have hvol : volume.real S = (R / 4) ^ 2 := by
    rw [hS, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ R / 4 - 0), sub_zero]
    ring
  have hpt : ∀ x ∈ S, 1 / R ^ 2 ≤ lamRaw N R x 0 := by
    intro x hx
    obtain ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩ := hx
    rw [lamRaw_eq_kap N hR.ne', chord_sq_zero]
    have e1 := chordE_le N x.1
    have e2 := chordE_le N x.2
    have q1 : x.1 ^ 2 ≤ (R / 4) ^ 2 := pow_le_pow_left₀ h10 h11.le 2
    have q2 : x.2 ^ 2 ≤ (R / 4) ^ 2 := pow_le_pow_left₀ h20 h21.le 2
    have hE0 := add_nonneg (chordE_nonneg N x.1) (chordE_nonneg N x.2)
    have hE : sphere_chordE N x.1 + sphere_chordE N x.2 ≤ R ^ 2 := by nlinarith
    unfold sphere_kap
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (R ^ 2 + (sphere_chordE N x.1 + sphere_chordE N x.2)) ^ 2 ≤ (2 * R ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have h2 := setIntegral_ge_of_const_le_real hSm (by
      rw [hS, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hpt
    (hint.mono_set hSB)
  rw [hvol] at h2
  have : 1 / R ^ 2 * (R / 4) ^ 2 = 1 / 16 := by field_simp; ring
  linarith

/-- `c_R² ≤ 16` for `0 < R ≤ N` (§42.1.1): the normalization of `λ_R` in (42.1) is bounded
below by its mass on the square `[0, R/4)²`. -/
theorem sphere_c_sq_le (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) :
    sphereC N R ^ 2 ≤ 16 := by
  have h1 := integral_lamRaw_ge N hR hRN
  rw [integral_lamRaw N hR] at h1
  have h2 := inv_anti₀ (by norm_num) h1
  rwa [inv_inv, one_div, inv_inv] at h2

/-! ### The pair integrals -/

/-- `λ_R(x − k) = c_R² · 4R²/(R² + ρ_k²)²` with `ρ_k = |X_k − X_x|`. -/
private theorem lam_point (N : ℕ) {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) (k : Site N) :
    sphereLam N R x (siteEmb k) = sphereC N R ^ 2 *
      (4 * R ^ 2 * ((R ^ 2 + ‖siteVec N k - chordVec N x‖ ^ 2)⁻¹) ^ 2) := by
  rw [sphereLam_site, norm_inv_smul_sq]
  have h : 0 < R ^ 2 + ‖siteVec N k - chordVec N x‖ ^ 2 := by positivity
  field_simp

/-- `|f_{R,x}(i) − f_{R,x}(j)|² = c_R² · 4R² r²/((R² + ρ_i²)(R² + ρ_j²))`. -/
private theorem test_point (N : ℕ) {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) (i j : Site N) :
    ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 = sphereC N R ^ 2 *
      (4 * R ^ 2 * ‖siteVec N i - siteVec N j‖ ^ 2 *
        (R ^ 2 + ‖siteVec N i - chordVec N x‖ ^ 2)⁻¹ *
        (R ^ 2 + ‖siteVec N j - chordVec N x‖ ^ 2)⁻¹) := by
  rw [sphereTest_eq, sphereTest_eq, ← smul_sub, norm_smul, mul_pow, norm_sig_sub_sq,
    ← smul_sub, sub_sub_sub_cancel_right, norm_inv_smul_sq, norm_inv_smul_sq, norm_inv_smul_sq,
    Real.norm_eq_abs, sq_abs]
  have hA : 0 < R ^ 2 + ‖siteVec N i - chordVec N x‖ ^ 2 := by positivity
  have hB : 0 < R ^ 2 + ‖siteVec N j - chordVec N x‖ ^ 2 := by positivity
  field_simp

/-- `λ_s^{raw}(x − k) = sphere_kap s ρ_k²`. -/
private theorem lamRaw_site (N : ℕ) {s : ℝ} (hs : s ≠ 0) (x : ℝ × ℝ) (k : Site N) :
    lamRaw N s x (siteEmb k) = sphere_kap s (‖siteVec N k - chordVec N x‖ ^ 2) := by
  rw [lamRaw_eq_kap N hs, norm_sub_rev]
  rfl

/-- A dyadic index `K` with `3r ≤ 2^K R` and `K + 1 ≤ 8(1 + log₊(r/R))`. -/
private theorem dyadic_index {R r : ℝ} (hR : 0 < R) (hrR : R < r) :
    ∃ K : ℕ, 3 * r ≤ 2 ^ K * R ∧ (K : ℝ) + 1 ≤ 8 * (1 + Real.posLog (r / R)) := by
  have hq : 1 < r / R := (one_lt_div hR).mpr hrR
  set y := 3 * (r / R) with hy
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hlog0 : 0 ≤ Real.logb 2 y := Real.logb_nonneg (by norm_num) hy1
  refine ⟨⌈Real.logb 2 y⌉₊, ?_, ?_⟩
  · have h1 : y ≤ (2 : ℝ) ^ ⌈Real.logb 2 y⌉₊ := by
      calc y = (2 : ℝ) ^ Real.logb 2 y := (Real.rpow_logb two_pos (by norm_num) hy0).symm
        _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 y⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = (2 : ℝ) ^ ⌈Real.logb 2 y⌉₊ := Real.rpow_natCast _ _
    have h1' : 3 * r / R ≤ (2 : ℝ) ^ ⌈Real.logb 2 y⌉₊ := by
      rw [mul_div_assoc]; exact h1
    rwa [div_le_iff₀ hR] at h1'
  · have h2 : (⌈Real.logb 2 y⌉₊ : ℝ) < Real.logb 2 y + 1 := Nat.ceil_lt_add_one hlog0
    have hL : Real.posLog (r / R) = Real.log (r / R) :=
      Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hq.le)
    have hL0 : 0 ≤ Real.log (r / R) := Real.log_nonneg hq.le
    have hlogy : Real.log y = Real.log 3 + Real.log (r / R) :=
      Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have h3' : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h2l : 1 / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this
      linarith
    have hlb : Real.logb 2 y ≤ 2 * Real.log y := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      have : 0 ≤ Real.log y := by rw [hlogy]; linarith
      nlinarith
    rw [hL]
    linarith

/-- `∫ (α λ_R(x − i) + β λ_R(x − j)) dx = α + β`. -/
private theorem integral_lam_comb (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (i j : Site N)
    (α β : ℝ) :
    ∫ x in torusBox N, (α * sphereLam N R x (siteEmb i) + β * sphereLam N R x (siteEmb j)) =
      α + β := by
  have hI : ∀ k : Site N, Integrable (fun x => sphereLam N R x (siteEmb k))
      (volume.restrict (torusBox N)) := fun k =>
    Integrable.of_integral_ne_zero (by rw [sphereLam_integral N hR]; exact one_ne_zero)
  rw [integral_add ((hI i).const_mul α) ((hI j).const_mul β), integral_const_mul,
    integral_const_mul, sphereLam_integral N hR, sphereLam_integral N hR, mul_one, mul_one]

/-- (42.3): the two pair integrals over the centres. -/
theorem sphere_pair :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (R : ℝ), 1 ≤ R → R ≤ N → ∀ i j : Site N,
      let r := ‖siteVec N i - siteVec N j‖
      ∫ x in torusBox N, ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤
          min (r ^ 2) (C * R ^ 2 * (1 + Real.posLog (r / R))) ∧
        ∫ x in torusBox N, |‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 -
            r ^ 2 * sphereLam N R x (siteEmb j)| ≤ C * min (r ^ 2) (r ^ 3 / R) := by
  refine ⟨1000000, by norm_num, fun N _ R hR1 hRN i j => ?_⟩
  intro r
  have hR : 0 < R := by linarith
  have hr0 : 0 ≤ r := norm_nonneg _
  set c := sphereC N R with hcdef
  have hc0 : 0 < c := sphereC_pos N hR
  have hc2 : c ^ 2 ≤ 16 := sphere_c_sq_le N hR hRN
  have hscale : ∀ {s : ℝ}, 0 < s → ∀ k : Site N,
      ∫ x in torusBox N, lamRaw N s x (siteEmb k) ≤ 64 := fun hs k => by
    rw [integral_lamRaw N hs, ← integral_lamRaw N hs 0]
    exact integral_lamRaw_le N hs
  -- the distances `ρ_k(x) = |X_k − X_x|`
  have htri : ∀ x : ℝ × ℝ, r ≤ ‖siteVec N i - chordVec N x‖ + ‖siteVec N j - chordVec N x‖ ∧
      |‖siteVec N i - chordVec N x‖ - ‖siteVec N j - chordVec N x‖| ≤ r := by
    intro x
    have e : siteVec N i - siteVec N j =
        (siteVec N i - chordVec N x) - (siteVec N j - chordVec N x) := by abel
    refine ⟨?_, ?_⟩
    · change ‖siteVec N i - siteVec N j‖ ≤ _
      rw [e]
      exact norm_sub_le _ _
    · change _ ≤ ‖siteVec N i - siteVec N j‖
      rw [e]
      exact abs_norm_sub_norm_le _ _
  have hF0 : ∀ x : ℝ × ℝ, 0 ≤ ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 :=
    fun x => by positivity
  have hlam0 : ∀ (x : ℝ × ℝ) (k : Site N), 0 ≤ sphereLam N R x (siteEmb k) :=
    fun x k => (sphereLam_pos N hR x _).le
  have hlamI : ∀ k : Site N, Integrable (fun x => sphereLam N R x (siteEmb k))
      (volume.restrict (torusBox N)) := fun k =>
    Integrable.of_integral_ne_zero (by rw [sphereLam_integral N hR]; exact one_ne_zero)
  have hcombI : ∀ α β : ℝ, Integrable
      (fun x => α * sphereLam N R x (siteEmb i) + β * sphereLam N R x (siteEmb j))
      (volume.restrict (torusBox N)) := fun α β =>
    ((hlamI i).const_mul α).add ((hlamI j).const_mul β)
  -- pointwise Cauchy–Schwarz
  have hcs : ∀ x : ℝ × ℝ, ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤
      r ^ 2 / 2 * sphereLam N R x (siteEmb i) + r ^ 2 / 2 * sphereLam N R x (siteEmb j) := by
    intro x
    rw [test_point N hR, lam_point N hR, lam_point N hR]
    have := mul_le_mul_of_nonneg_left
      (pair_cs (R := R) (r := r) (u := (R ^ 2 + ‖siteVec N i - chordVec N x‖ ^ 2)⁻¹)
        (w := (R ^ 2 + ‖siteVec N j - chordVec N x‖ ^ 2)⁻¹)) (sq_nonneg c)
    calc _ ≤ _ := this
      _ = _ := by ring
  have hA : ∫ x in torusBox N, ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤ r ^ 2 := by
    have := integral_mono_of_nonneg (ae_of_all _ hF0) (hcombI (r ^ 2 / 2) (r ^ 2 / 2))
      (ae_of_all _ hcs)
    rw [integral_lam_comb N hR] at this
    linarith
  have hL0 : 0 ≤ Real.posLog (r / R) := Real.posLog_nonneg
  refine ⟨le_min hA ?_, ?_⟩
  · -- the logarithmic bound
    rcases le_or_gt r R with hrR | hrR
    · have : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr0 hrR 2
      nlinarith [sq_nonneg R]
    · obtain ⟨K, hK, hK1⟩ := dyadic_index hR hrR
      have hr : 0 < r := by linarith
      have hsm : ∀ m : ℕ, 0 < 2 ^ m * R := fun m => by positivity
      have hT : 0 < 2 * r := by linarith
      set g : ℝ × ℝ → ℝ := fun x => c ^ 2 * (32 * R ^ 2 *
          (∑ m ∈ Finset.range (K + 1), (lamRaw N (2 ^ m * R) x (siteEmb i) +
            lamRaw N (2 ^ m * R) x (siteEmb j))) + 4 * R ^ 2 * lamRaw N (2 * r) x (siteEmb j))
        with hg
      have hLI : ∀ {s : ℝ}, 0 < s → ∀ k : Site N, Integrable (fun x => lamRaw N s x (siteEmb k))
          (volume.restrict (torusBox N)) := fun hs k => integrableOn_lamRaw N hs _
      have hsumI : Integrable (fun x => ∑ m ∈ Finset.range (K + 1),
          (lamRaw N (2 ^ m * R) x (siteEmb i) + lamRaw N (2 ^ m * R) x (siteEmb j)))
          (volume.restrict (torusBox N)) :=
        integrable_finsetSum _ fun m _ => (hLI (hsm m) i).add (hLI (hsm m) j)
      have hgI : Integrable g (volume.restrict (torusBox N)) :=
        ((hsumI.const_mul (32 * R ^ 2)).add ((hLI hT j).const_mul (4 * R ^ 2))).const_mul _
      have hpt : ∀ x, ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤ g x := by
        intro x
        rw [test_point N hR, hg]
        simp only [lamRaw_site N (hsm _).ne', lamRaw_site N hT.ne']
        obtain ⟨h1, h2⟩ := htri x
        have := pair_log hR hr (norm_nonneg _) (norm_nonneg _) h1 h2 hK
        rw [mul_assoc (4 * R ^ 2 * r ^ 2), ← mul_inv, ← div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left this (sq_nonneg c)
      have hle := integral_mono_of_nonneg (ae_of_all _ hF0) hgI (ae_of_all _ hpt)
      have hgint : ∫ x in torusBox N, g x = c ^ 2 * (32 * R ^ 2 *
          (∑ m ∈ Finset.range (K + 1), ((∫ x in torusBox N, lamRaw N (2 ^ m * R) x (siteEmb i)) +
            ∫ x in torusBox N, lamRaw N (2 ^ m * R) x (siteEmb j))) +
          4 * R ^ 2 * ∫ x in torusBox N, lamRaw N (2 * r) x (siteEmb j)) := by
        rw [hg, integral_const_mul, integral_add (hsumI.const_mul _) ((hLI hT j).const_mul _),
          integral_const_mul, integral_const_mul,
          integral_finsetSum (f := fun m x => lamRaw N (2 ^ m * R) x (siteEmb i) +
            lamRaw N (2 ^ m * R) x (siteEmb j)) _ fun m _ => (hLI (hsm m) i).add (hLI (hsm m) j)]
        congr 3
        refine Finset.sum_congr rfl fun m _ => ?_
        exact integral_add (hLI (hsm m) i) (hLI (hsm m) j)
      have hsum : (∑ m ∈ Finset.range (K + 1), ((∫ x in torusBox N,
            lamRaw N (2 ^ m * R) x (siteEmb i)) +
            ∫ x in torusBox N, lamRaw N (2 ^ m * R) x (siteEmb j))) ≤ ((K : ℝ) + 1) * 128 := by
        calc _ ≤ (∑ m ∈ Finset.range (K + 1), (128 : ℝ)) :=
              Finset.sum_le_sum fun m _ => by
                linarith [hscale (hsm m) i, hscale (hsm m) j]
          _ = ((K : ℝ) + 1) * 128 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              push_cast
              ring
      have hsum0 : 0 ≤ (∑ m ∈ Finset.range (K + 1), ((∫ x in torusBox N,
            lamRaw N (2 ^ m * R) x (siteEmb i)) +
            ∫ x in torusBox N, lamRaw N (2 ^ m * R) x (siteEmb j))) :=
        Finset.sum_nonneg fun m _ => add_nonneg
          (setIntegral_nonneg (measurableSet_torusBox N) fun x _ => lamRaw_nonneg N _ x _)
          (setIntegral_nonneg (measurableSet_torusBox N) fun x _ => lamRaw_nonneg N _ x _)
      have hTb := hscale hT j
      have hT0 : 0 ≤ ∫ x in torusBox N, lamRaw N (2 * r) x (siteEmb j) :=
        setIntegral_nonneg (measurableSet_torusBox N) fun x _ => lamRaw_nonneg N _ x _
      rw [hgint] at hle
      have hR2 : 0 < R ^ 2 := by positivity
      have hin : 32 * R ^ 2 * (∑ m ∈ Finset.range (K + 1), ((∫ x in torusBox N,
            lamRaw N (2 ^ m * R) x (siteEmb i)) +
            ∫ x in torusBox N, lamRaw N (2 ^ m * R) x (siteEmb j))) +
          4 * R ^ 2 * ∫ x in torusBox N, lamRaw N (2 * r) x (siteEmb j) ≤
          R ^ 2 * (4096 * ((K : ℝ) + 1) + 256) := by
        nlinarith [mul_le_mul_of_nonneg_left hsum hR2.le, mul_le_mul_of_nonneg_left hTb hR2.le]
      have hin0 : 0 ≤ 32 * R ^ 2 * (∑ m ∈ Finset.range (K + 1), ((∫ x in torusBox N,
            lamRaw N (2 ^ m * R) x (siteEmb i)) +
            ∫ x in torusBox N, lamRaw N (2 ^ m * R) x (siteEmb j))) +
          4 * R ^ 2 * ∫ x in torusBox N, lamRaw N (2 * r) x (siteEmb j) := by positivity
      have hfin : c ^ 2 * (R ^ 2 * (4096 * ((K : ℝ) + 1) + 256)) ≤
          1000000 * R ^ 2 * (1 + Real.posLog (r / R)) := by
        have hK0 : 0 ≤ (K : ℝ) + 1 := by positivity
        have h16 := mul_le_mul_of_nonneg_right hc2
          (by positivity : (0 : ℝ) ≤ R ^ 2 * (4096 * ((K : ℝ) + 1) + 256))
        nlinarith [mul_le_mul_of_nonneg_left hK1 hR2.le]
      calc _ ≤ _ := hle
        _ ≤ c ^ 2 * (R ^ 2 * (4096 * ((K : ℝ) + 1) + 256)) :=
            mul_le_mul_of_nonneg_left hin (sq_nonneg c)
        _ ≤ _ := hfin
  · -- the gradient approximation in the mean
    have hC : ∫ x in torusBox N, |‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 -
        r ^ 2 * sphereLam N R x (siteEmb j)| ≤ 2 * r ^ 2 := by
      have hpt : ∀ x, |‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 -
          r ^ 2 * sphereLam N R x (siteEmb j)| ≤
          r ^ 2 / 2 * sphereLam N R x (siteEmb i) +
            (r ^ 2 / 2 + r ^ 2) * sphereLam N R x (siteEmb j) := by
        intro x
        have h1 := hcs x
        have h2 := hlam0 x j
        have h3 : 0 ≤ r ^ 2 * sphereLam N R x (siteEmb j) := by positivity
        rw [abs_le]
        constructor <;> nlinarith [hF0 x]
      have := integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
        (hcombI (r ^ 2 / 2) (r ^ 2 / 2 + r ^ 2)) (ae_of_all _ hpt)
      rw [integral_lam_comb N hR] at this
      linarith
    have hD : ∫ x in torusBox N, |‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 -
        r ^ 2 * sphereLam N R x (siteEmb j)| ≤ r ^ 3 / R := by
      have hpt : ∀ x, |‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 -
          r ^ 2 * sphereLam N R x (siteEmb j)| ≤
          r ^ 3 / (4 * R) * sphereLam N R x (siteEmb i) +
            3 * (r ^ 3 / (4 * R)) * sphereLam N R x (siteEmb j) := by
        intro x
        rw [test_point N hR, lam_point N hR, lam_point N hR]
        obtain ⟨_, h2⟩ := htri x
        have := mul_le_mul_of_nonneg_left
          (pair_grad hR hr0 (norm_nonneg (siteVec N i - chordVec N x))
            (norm_nonneg (siteVec N j - chordVec N x)) h2) (sq_nonneg c)
        rw [← abs_of_nonneg (sq_nonneg c), ← abs_mul, abs_of_nonneg (sq_nonneg c)] at this
        calc _ = |c ^ 2 * (4 * R ^ 2 * r ^ 2 * (R ^ 2 + ‖siteVec N i - chordVec N x‖ ^ 2)⁻¹ *
                (R ^ 2 + ‖siteVec N j - chordVec N x‖ ^ 2)⁻¹ - r ^ 2 * (4 * R ^ 2 *
                ((R ^ 2 + ‖siteVec N j - chordVec N x‖ ^ 2)⁻¹) ^ 2))| := by
              congr 1
              ring
          _ ≤ _ := this
          _ = _ := by ring
      have := integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
        (hcombI (r ^ 3 / (4 * R)) (3 * (r ^ 3 / (4 * R)))) (ae_of_all _ hpt)
      rw [integral_lam_comb N hR] at this
      have e : r ^ 3 / (4 * R) + 3 * (r ^ 3 / (4 * R)) = r ^ 3 / R := by
        field_simp
        ring
      linarith
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1000000)]
    have h3 : 0 ≤ r ^ 3 / R := by positivity
    refine le_min ?_ ?_
    · nlinarith [sq_nonneg r]
    · linarith

end Anderson2D.Variation
