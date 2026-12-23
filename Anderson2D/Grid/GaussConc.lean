module

public import Anderson2D.Grid.Space
public import Anderson2D.Grid.Restart
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gaussian concentration

The exponential moment bound `E e^{t(F − EF)} ≤ e^{t²L²/2}` for a Euclidean `L`-Lipschitz
function of a standard Gaussian vector, and its conditional form for the draws after a node of
the grid.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace Anderson2D.Grid

/-! ### The bound for `1`-Lipschitz functions on a Euclidean space

The derivative of `s ↦ E e^{s f}` is bounded through the rotation invariance of `γ ⊗ γ` and
Gaussian integration by parts, for continuously differentiable `f`; a general `1`-Lipschitz `f`
is approximated uniformly by smooth `1`-Lipschitz functions. This proves (8.21) of Section 8.5. -/

section Helpers

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Exponential moments of the standard Gaussian measure -/

/-- Under the standard Gaussian measure, `x ↦ exp (a ‖x‖)` is integrable for every real `a`. -/
private theorem gaussConc_integrable_exp_mul_norm (a : ℝ) :
    Integrable (fun x : E => Real.exp (a * ‖x‖)) (stdGaussian E) := by
  obtain ⟨C, hC, hint⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  refine (hint.const_mul (Real.exp (a ^ 2 / (4 * C)))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h := sq_nonneg (2 * C * ‖x‖ - a)
  rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith

private lemma gc_integrable_of_abs_le {u : E → ℝ} (hu : Continuous u) (K a : ℝ)
    (h : ∀ x, |u x| ≤ K * Real.exp (a * ‖x‖)) : Integrable u (stdGaussian E) :=
  ((gaussConc_integrable_exp_mul_norm a).const_mul K).mono' hu.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using h x)

private lemma gc_integrable_prod_of_abs_le {U : E × E → ℝ} (hU : Continuous U) (K a : ℝ)
    (h : ∀ p : E × E, |U p| ≤ K * Real.exp (a * (‖p.1‖ + ‖p.2‖))) :
    Integrable U ((stdGaussian E).prod (stdGaussian E)) := by
  refine (((gaussConc_integrable_exp_mul_norm a).mul_prod
    (gaussConc_integrable_exp_mul_norm a)).const_mul K).mono' hU.aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, ← Real.exp_add, ← mul_add]
  exact h p

private lemma gc_le_exp_self (s : ℝ) : s ≤ Real.exp s :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp s)

private lemma gc_abs_le_of_lipschitz {F : Type*} [NormedAddCommGroup F] {f : F → ℝ}
    (hf : LipschitzWith 1 f) (x : F) :
    |f x| ≤ |f 0| + ‖x‖ := by
  have h := hf.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right, NNReal.coe_one, one_mul] at h
  calc |f x| = |f 0 + (f x - f 0)| := by ring_nf
    _ ≤ |f 0| + |f x - f 0| := abs_add_le _ _
    _ ≤ |f 0| + ‖x‖ := by gcongr

private lemma gc_abs_le_exp_of_lipschitz {F : Type*} [NormedAddCommGroup F] {f : F → ℝ}
    (hf : LipschitzWith 1 f) (x : F) :
    |f x| ≤ (|f 0| + 1) * Real.exp ‖x‖ := by
  have h1 : 1 ≤ Real.exp ‖x‖ := Real.one_le_exp (norm_nonneg x)
  have h2 := gc_le_exp_self ‖x‖
  have h3 := abs_nonneg (f 0)
  nlinarith [gc_abs_le_of_lipschitz hf x]

private lemma gc_integrable_of_lipschitz {f : E → ℝ} (hf : LipschitzWith 1 f) :
    Integrable f (stdGaussian E) :=
  gc_integrable_of_abs_le hf.continuous (|f 0| + 1) 1 fun x => by
    simpa using gc_abs_le_exp_of_lipschitz hf x

private lemma gc_exp_mul_le_of_lipschitz {F : Type*} [NormedAddCommGroup F] {f : F → ℝ}
    (hf : LipschitzWith 1 f) (s : ℝ) (x : F) :
    Real.exp (s * f x) ≤ Real.exp (|s| * |f 0|) * Real.exp (|s| * ‖x‖) := by
  rw [← Real.exp_add, ← mul_add]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (gc_abs_le_of_lipschitz hf x) (abs_nonneg s)

private lemma gc_integrable_exp_mul_of_lipschitz {f : E → ℝ} (hf : LipschitzWith 1 f) (s : ℝ) :
    Integrable (fun x => Real.exp (s * f x)) (stdGaussian E) :=
  gc_integrable_of_abs_le (Real.continuous_exp.comp (continuous_const.mul hf.continuous))
    (Real.exp (|s| * |f 0|)) |s| fun x => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact gc_exp_mul_le_of_lipschitz hf s x

private lemma gc_lipschitz_sub_const {F : Type*} [NormedAddCommGroup F] {f : F → ℝ}
    (hf : LipschitzWith 1 f) (m : ℝ) :
    LipschitzWith 1 (fun x => f x - m) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_sub_right]
    exact hf.dist_le_mul x y

/-! ### Rotations of the product measure -/

/-- The product `γ ⊗ γ` of the standard Gaussian measure with itself is invariant under the
rotation `(x, y) ↦ (x cos θ + y sin θ, −x sin θ + y cos θ)`. -/
private theorem gaussConc_map_rotation (θ : ℝ) :
    ((stdGaussian E).prod (stdGaussian E)).map (ContinuousLinearMap.rotation θ) =
      (stdGaussian E).prod (stdGaussian E) :=
  IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero
    (fun L => integral_strongDual_stdGaussian L) θ

private lemma gc_norm_rot_fst_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ) (x y : F) :
    ‖Real.cos α • x + Real.sin α • y‖ ≤ ‖x‖ + ‖y‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
  · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one α)
  · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one α)

private lemma gc_norm_rot_snd_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ) (x y : F) :
    ‖-Real.sin α • x + Real.cos α • y‖ ≤ ‖x‖ + ‖y‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
  · rw [abs_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one α)
  · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one α)

private lemma gc_hasDerivAt_rot_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ) (x y : F) :
    HasDerivAt (fun β => Real.cos β • x + Real.sin β • y)
      (-Real.sin α • x + Real.cos α • y) α :=
  ((Real.hasDerivAt_cos α).smul_const x).add ((Real.hasDerivAt_sin α).smul_const y)

private lemma gc_hasDerivAt_rot_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ) (x y : F) :
    HasDerivAt (fun β => -Real.sin β • x + Real.cos β • y)
      (-(Real.cos α • x + Real.sin α • y)) α :=
  (((Real.hasDerivAt_sin α).neg.smul_const x).add
    ((Real.hasDerivAt_cos α).smul_const y)).congr_deriv (by module)

private lemma gc_poly_le_exp {S : ℝ} (hS : 0 ≤ S) : S * S + S ≤ 2 * Real.exp (2 * S) := by
  have h1 := gc_le_exp_self S
  have h2 : 1 ≤ Real.exp S := Real.one_le_exp hS
  have h3 : Real.exp (2 * S) = Real.exp S * Real.exp S := by
    rw [← Real.exp_add]; ring_nf
  rw [h3]
  nlinarith

/-! ### Gaussian integration by parts -/

/-- The covariance of the standard Gaussian measure is the inner product: for a linear functional
`L` and a vector `v`, `∫ L(y) ⟪v, y⟫ dγ(y) = L(v)`. -/
private theorem gaussConc_integral_clm_mul_inner (L : E →L[ℝ] ℝ) (v : E) :
    ∫ y, L y * ⟪v, y⟫ ∂(stdGaussian E) = L v := by
  set w := (InnerProductSpace.toDual ℝ E).symm L
  have hL : ∀ y, L y = ⟪w, y⟫ := fun y => (InnerProductSpace.toDual_symm_apply).symm
  have h := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id w v
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at h
  simp only [id_eq, integral_id_stdGaussian, sub_zero] at h
  simp_rw [hL]
  rw [← h]

/-- Gaussian integration by parts (Stein's identity) for the standard Gaussian measure: if `h` is
differentiable with continuous derivative `h'`, and `h` and `h'` grow at most like `exp (a ‖y‖)`,
then `∫ h(y) ⟪v, y⟫ dγ(y) = ∫ h'(y) v dγ(y)`. -/
private theorem gaussConc_stein {h : E → ℝ} {h' : E → E →L[ℝ] ℝ} (hh : ∀ y, HasFDerivAt h (h' y) y)
    (hh' : Continuous h') {K a : ℝ} (ha : 0 ≤ a) (hbd : ∀ y, |h y| ≤ K * Real.exp (a * ‖y‖))
    (hbd' : ∀ y, ‖h' y‖ ≤ K * Real.exp (a * ‖y‖)) (v : E) :
    ∫ y, h y * ⟪v, y⟫ ∂(stdGaussian E) = ∫ y, h' y v ∂(stdGaussian E) := by
  have hc : Continuous h := continuous_iff_continuousAt.2 fun y => (hh y).continuousAt
  have hK : 0 ≤ K := (abs_nonneg _).trans ((hbd 0).trans (by simp))
  -- the rotated integrand and its derivative in the angle
  let F : ℝ → E × E → ℝ := fun α p =>
    h (Real.cos α • p.1 + Real.sin α • p.2) * ⟪v, -Real.sin α • p.1 + Real.cos α • p.2⟫
  let F' : ℝ → E × E → ℝ := fun α p =>
    h' (Real.cos α • p.1 + Real.sin α • p.2) (-Real.sin α • p.1 + Real.cos α • p.2) *
        ⟪v, -Real.sin α • p.1 + Real.cos α • p.2⟫ +
      h (Real.cos α • p.1 + Real.sin α • p.2) * ⟪v, -(Real.cos α • p.1 + Real.sin α • p.2)⟫
  have hF_deriv : ∀ α p, HasDerivAt (fun β => F β p) (F' α p) α := fun α p =>
    ((hh _).comp_hasDerivAt α (gc_hasDerivAt_rot_fst α p.1 p.2)).mul
      (((innerSL ℝ v).hasFDerivAt).comp_hasDerivAt α (gc_hasDerivAt_rot_snd α p.1 p.2))
  -- a common bound
  have hbound : ∀ α p, |F' α p| ≤
      2 * (K * ‖v‖) * Real.exp ((a + 2) * (‖(p : E × E).1‖ + ‖p.2‖)) := by
    intro α p
    set S := ‖p.1‖ + ‖p.2‖
    have hS : 0 ≤ S := by positivity
    have hZ := gc_norm_rot_fst_le α p.1 p.2
    have hW := gc_norm_rot_snd_le α p.1 p.2
    have hE : Real.exp (a * ‖Real.cos α • p.1 + Real.sin α • p.2‖) ≤ Real.exp (a * S) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hZ ha)
    have h1 : |h' (Real.cos α • p.1 + Real.sin α • p.2) (-Real.sin α • p.1 + Real.cos α • p.2)|
        ≤ K * Real.exp (a * S) * S := by
      rw [← Real.norm_eq_abs]
      refine ((h' _).le_opNorm _).trans (mul_le_mul ((hbd' _).trans ?_) hW (norm_nonneg _)
        (by positivity))
      exact mul_le_mul_of_nonneg_left hE hK
    have h2 : |h (Real.cos α • p.1 + Real.sin α • p.2)| ≤ K * Real.exp (a * S) :=
      (hbd _).trans (mul_le_mul_of_nonneg_left hE hK)
    have h3 : |⟪v, -Real.sin α • p.1 + Real.cos α • p.2⟫| ≤ ‖v‖ * S :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hW (norm_nonneg _))
    have h4 : |⟪v, -(Real.cos α • p.1 + Real.sin α • p.2)⟫| ≤ ‖v‖ * S := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rwa [norm_neg]
    have hP := gc_poly_le_exp hS
    have hexp : Real.exp ((a + 2) * S) = Real.exp (a * S) * Real.exp (2 * S) := by
      rw [← Real.exp_add]; ring_nf
    have hEa : 0 ≤ Real.exp (a * S) := (Real.exp_pos _).le
    calc |F' α p| ≤ K * Real.exp (a * S) * S * (‖v‖ * S) + K * Real.exp (a * S) * (‖v‖ * S) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
          · exact mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
          · exact mul_le_mul h2 h4 (abs_nonneg _) (by positivity)
      _ = K * ‖v‖ * Real.exp (a * S) * (S * S + S) := by ring
      _ ≤ K * ‖v‖ * Real.exp (a * S) * (2 * Real.exp (2 * S)) := by
          gcongr
      _ = 2 * (K * ‖v‖) * Real.exp ((a + 2) * S) := by rw [hexp]; ring
  have hF'c : ∀ α, Continuous (F' α) := fun α => by fun_prop
  have hFc : ∀ α, Continuous (F α) := fun α => by fun_prop
  have hF0 : Integrable (F 0) ((stdGaussian E).prod (stdGaussian E)) := by
    refine gc_integrable_prod_of_abs_le (hFc 0) (K * ‖v‖) (a + 1) fun p => ?_
    have hS : 0 ≤ ‖p.1‖ + ‖p.2‖ := by positivity
    simp only [F, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, neg_zero,
      zero_add]
    rw [abs_mul]
    have hexp : Real.exp ((a + 1) * (‖p.1‖ + ‖p.2‖)) =
        Real.exp (a * (‖p.1‖ + ‖p.2‖)) * Real.exp (‖p.1‖ + ‖p.2‖) := by
      rw [← Real.exp_add]; ring_nf
    have hx : Real.exp (a * ‖p.1‖) ≤ Real.exp (a * (‖p.1‖ + ‖p.2‖)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by simp) ha)
    have hy : ‖p.2‖ ≤ Real.exp (‖p.1‖ + ‖p.2‖) :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans (gc_le_exp_self _)
    calc |h p.1| * |⟪v, p.2⟫| ≤ K * Real.exp (a * (‖p.1‖ + ‖p.2‖)) * (‖v‖ * ‖p.2‖) :=
          mul_le_mul ((hbd _).trans (mul_le_mul_of_nonneg_left hx hK))
            (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
      _ ≤ K * Real.exp (a * (‖p.1‖ + ‖p.2‖)) * (‖v‖ * Real.exp (‖p.1‖ + ‖p.2‖)) := by
          gcongr
      _ = K * ‖v‖ * Real.exp ((a + 1) * (‖p.1‖ + ‖p.2‖)) := by rw [hexp]; ring
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (stdGaussian E).prod
    (stdGaussian E)) (x₀ := (0 : ℝ)) Filter.univ_mem
    (Filter.Eventually.of_forall fun α => (hFc α).aestronglyMeasurable) hF0
    (hF'c 0).aestronglyMeasurable (ae_of_all _ fun p α _ => by
      simpa [Real.norm_eq_abs] using hbound α p)
    (gc_integrable_prod_of_abs_le (by fun_prop) (2 * (K * ‖v‖)) (a + 2) fun p => by
      rw [abs_of_nonneg (by positivity)])
    (ae_of_all _ fun p α _ => hF_deriv α p)
  have hderiv := hdom.2
  -- the integral of `F α` does not depend on `α`
  set H0 : E × E → ℝ := fun q => h q.1 * ⟪v, q.2⟫
  have hH0c : Continuous H0 := by fun_prop
  have hconst : (fun α => ∫ p, F α p ∂((stdGaussian E).prod (stdGaussian E))) =
      fun _ => ∫ q, H0 q ∂((stdGaussian E).prod (stdGaussian E)) := by
    funext α
    calc ∫ p, F α p ∂((stdGaussian E).prod (stdGaussian E))
        = ∫ p, H0 (ContinuousLinearMap.rotation α p) ∂((stdGaussian E).prod (stdGaussian E)) :=
          rfl
      _ = ∫ q, H0 q ∂(((stdGaussian E).prod (stdGaussian E)).map
            (ContinuousLinearMap.rotation α)) :=
          (integral_map (ContinuousLinearMap.rotation α).continuous.aemeasurable
            hH0c.aestronglyMeasurable).symm
      _ = ∫ q, H0 q ∂((stdGaussian E).prod (stdGaussian E)) := by rw [gaussConc_map_rotation]
  rw [hconst] at hderiv
  have hzero := (hasDerivAt_const (0 : ℝ) (∫ q, H0 q ∂((stdGaussian E).prod
    (stdGaussian E)))).unique hderiv
  -- evaluate the derivative at `α = 0`
  have hF'0 : F' 0 = fun p => h' p.1 p.2 * ⟪v, p.2⟫ - h p.1 * ⟪v, p.1⟫ := by
    funext p
    simp [F', inner_neg_right, sub_eq_add_neg]
  have hB : Integrable (fun p : E × E => h p.1 * ⟪v, p.1⟫)
      ((stdGaussian E).prod (stdGaussian E)) := by
    refine gc_integrable_prod_of_abs_le (by fun_prop) (K * ‖v‖) (a + 1) fun p => ?_
    have hS : 0 ≤ ‖p.1‖ + ‖p.2‖ := by positivity
    rw [abs_mul]
    have hexp : Real.exp ((a + 1) * (‖p.1‖ + ‖p.2‖)) =
        Real.exp (a * (‖p.1‖ + ‖p.2‖)) * Real.exp (‖p.1‖ + ‖p.2‖) := by
      rw [← Real.exp_add]; ring_nf
    have hx : Real.exp (a * ‖p.1‖) ≤ Real.exp (a * (‖p.1‖ + ‖p.2‖)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by simp) ha)
    have hy : ‖p.1‖ ≤ Real.exp (‖p.1‖ + ‖p.2‖) :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans (gc_le_exp_self _)
    calc |h p.1| * |⟪v, p.1⟫| ≤ K * Real.exp (a * (‖p.1‖ + ‖p.2‖)) * (‖v‖ * ‖p.1‖) :=
          mul_le_mul ((hbd _).trans (mul_le_mul_of_nonneg_left hx hK))
            (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
      _ ≤ K * Real.exp (a * (‖p.1‖ + ‖p.2‖)) * (‖v‖ * Real.exp (‖p.1‖ + ‖p.2‖)) := by
          gcongr
      _ = K * ‖v‖ * Real.exp ((a + 1) * (‖p.1‖ + ‖p.2‖)) := by rw [hexp]; ring
  have hA : Integrable (fun p : E × E => h' p.1 p.2 * ⟪v, p.2⟫)
      ((stdGaussian E).prod (stdGaussian E)) :=
    (hdom.1.add hB).congr (ae_of_all _ fun p => by simp [hF'0])
  rw [hF'0, integral_sub hA hB, eq_comm, sub_eq_zero] at hzero
  rw [integral_fun_fst (fun x => h x * ⟪v, x⟫)] at hzero
  rw [integral_prod _ hA] at hzero
  simp only [probReal_univ, one_smul] at hzero
  rw [← hzero]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact gaussConc_integral_clm_mul_inner (h' x) v

/-! ### The derivative of the exponential moment -/

private lemma gc_norm_smul_add_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x y : F) : ‖a • x + b • y‖ ≤ ‖x‖ + ‖y‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
  · exact mul_le_of_le_one_left (norm_nonneg _) ha
  · exact mul_le_of_le_one_left (norm_nonneg _) hb

private lemma gc_rot_inv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (θ : ℝ) (x y : F) :
    Real.cos θ • (Real.cos θ • x + Real.sin θ • y) +
      (-Real.sin θ) • (-Real.sin θ • x + Real.cos θ • y) = x := by
  linear_combination (norm := module) (Real.cos_sq_add_sin_sq θ) • x

private lemma gc_exp_le_of_lipschitz {F : Type*} [NormedAddCommGroup F] {f : F → ℝ}
    (hf : LipschitzWith 1 f) {t S : ℝ} (ht : 0 ≤ t) {z : F} (hz : ‖z‖ ≤ S) :
    Real.exp (t * f z) ≤ Real.exp (t * |f 0|) * Real.exp (t * S) := by
  rw [← Real.exp_add, ← mul_add]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht)
  exact (le_abs_self _).trans ((gc_abs_le_of_lipschitz hf z).trans (by linarith))

private lemma gc_bound_aux {c t S A B C : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (hS : 0 ≤ S)
    (hA : |A| ≤ c + S) (hB0 : 0 ≤ B) (hB : B ≤ Real.exp (t * c) * Real.exp (t * S))
    (hC : |C| ≤ S) :
    |A * (B * (t * C))| ≤ (c + 1) * t * Real.exp (t * c) * Real.exp ((t + 2) * S) := by
  have hu1 : 1 ≤ Real.exp S := Real.one_le_exp hS
  have hu := gc_le_exp_self S
  have hA' : |A| ≤ (c + 1) * Real.exp S := by nlinarith
  have hexp : Real.exp ((t + 2) * S) = Real.exp (t * S) * Real.exp S * Real.exp S := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hB0, abs_of_nonneg ht, hexp]
  calc |A| * (B * (t * |C|))
      ≤ ((c + 1) * Real.exp S) * ((Real.exp (t * c) * Real.exp (t * S)) * (t * Real.exp S)) := by
        gcongr
        exact hC.trans hu
    _ = _ := by ring

private lemma gc_bound_aux' {c t S A B : ℝ} (hc : 0 ≤ c) (hS : 0 ≤ S)
    (hA : |A| ≤ c + S) (hB0 : 0 ≤ B) (hB : B ≤ Real.exp (t * c) * Real.exp (t * S)) :
    |A * B| ≤ (c + 1) * Real.exp (t * c) * Real.exp ((t + 1) * S) := by
  have hu1 : 1 ≤ Real.exp S := Real.one_le_exp hS
  have hu := gc_le_exp_self S
  have hA' : |A| ≤ (c + 1) * Real.exp S := by nlinarith
  have hexp : Real.exp ((t + 1) * S) = Real.exp (t * S) * Real.exp S := by
    rw [← Real.exp_add]; ring_nf
  rw [abs_mul, abs_of_nonneg hB0, hexp]
  calc |A| * B ≤ ((c + 1) * Real.exp S) * (Real.exp (t * c) * Real.exp (t * S)) := by
        gcongr
    _ = _ := by ring

/-- For a continuously differentiable 1-Lipschitz `f` and `t ≥ 0`, the covariance of `f` and
`exp (t f)` under the standard Gaussian measure is at most `t ∫ exp (t f) dγ`. -/
private theorem gaussConc_cov_le {f : E → ℝ} (hf : LipschitzWith 1 f) (hfd : ContDiff ℝ 1 f) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ x, f x * Real.exp (t * f x) ∂(stdGaussian E) ≤
      (∫ x, f x ∂(stdGaussian E)) * (∫ x, Real.exp (t * f x) ∂(stdGaussian E)) +
        t * ∫ x, Real.exp (t * f x) ∂(stdGaussian E) := by
  have hfc := hf.continuous
  have hf'c : Continuous (fderiv ℝ f) := hfd.continuous_fderiv one_ne_zero
  have hfD : ∀ x, HasFDerivAt f (fderiv ℝ f x) x := fun x =>
    (hfd.differentiable one_ne_zero x).hasFDerivAt
  have hf'1 : ∀ x, ‖fderiv ℝ f x‖ ≤ 1 := fun x => by
    simpa using norm_fderiv_le_of_lipschitz ℝ hf (x₀ := x)
  have hc : 0 ≤ |f 0| := abs_nonneg _
  have hgi : Integrable (fun x => Real.exp (t * f x)) (stdGaussian E) :=
    gc_integrable_exp_mul_of_lipschitz hf t
  set ν := (stdGaussian E).prod (stdGaussian E) with hν
  -- the interpolated integrand and its derivative in the angle
  let Φ : ℝ → E × E → ℝ := fun θ p =>
    f p.1 * Real.exp (t * f (Real.cos θ • p.1 + Real.sin θ • p.2))
  let Φ' : ℝ → E × E → ℝ := fun θ p =>
    f p.1 * (Real.exp (t * f (Real.cos θ • p.1 + Real.sin θ • p.2)) *
      (t * fderiv ℝ f (Real.cos θ • p.1 + Real.sin θ • p.2) (-Real.sin θ • p.1 + Real.cos θ • p.2)))
  have hΦ_deriv : ∀ θ p, HasDerivAt (fun β => Φ β p) (Φ' θ p) θ := fun θ p =>
    ((((hfD _).comp_hasDerivAt θ (gc_hasDerivAt_rot_fst θ p.1 p.2)).const_mul t).exp).const_mul
      (f p.1)
  have hΦc : ∀ θ, Continuous (Φ θ) := fun θ => by fun_prop
  have hΦ'c : ∀ θ, Continuous (Φ' θ) := fun θ => by fun_prop
  have hΦ'bd : ∀ θ p, |Φ' θ p| ≤
      (|f 0| + 1) * t * Real.exp (t * |f 0|) * Real.exp ((t + 2) * (‖(p : E × E).1‖ + ‖p.2‖)) := by
    intro θ p
    have hS : 0 ≤ ‖p.1‖ + ‖p.2‖ := by positivity
    refine gc_bound_aux hc ht hS ?_ (Real.exp_pos _).le
      (gc_exp_le_of_lipschitz hf ht (gc_norm_rot_fst_le θ p.1 p.2)) ?_
    · exact (gc_abs_le_of_lipschitz hf p.1).trans (by linarith [norm_nonneg p.2])
    · rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ f _).le_opNorm _).trans ?_
      exact (mul_le_mul (hf'1 _) (gc_norm_rot_snd_le θ p.1 p.2) (norm_nonneg _) zero_le_one).trans
        (by rw [one_mul])
  have hΦ0 : Integrable (Φ 0) ν := by
    refine gc_integrable_prod_of_abs_le (hΦc 0) ((|f 0| + 1) * Real.exp (t * |f 0|)) (t + 1)
      fun p => ?_
    have hS : 0 ≤ ‖p.1‖ + ‖p.2‖ := by positivity
    refine (gc_bound_aux' hc hS ?_ (Real.exp_pos _).le
      (gc_exp_le_of_lipschitz hf ht (gc_norm_rot_fst_le 0 p.1 p.2))).trans (le_of_eq (by ring))
    exact (gc_abs_le_of_lipschitz hf p.1).trans (by linarith [norm_nonneg p.2])
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (x₀ := (0 : ℝ))
    Filter.univ_mem (Filter.Eventually.of_forall fun θ => (hΦc θ).aestronglyMeasurable) hΦ0
    (hΦ'c 0).aestronglyMeasurable (ae_of_all _ fun p θ _ => by
      simpa [Real.norm_eq_abs] using hΦ'bd θ p)
    (gc_integrable_prod_of_abs_le (by fun_prop) ((|f 0| + 1) * t * Real.exp (t * |f 0|)) (t + 2)
      fun p => by rw [abs_of_nonneg (by positivity)])
    (ae_of_all _ fun p θ _ => hΦ_deriv θ p)
  have hφ : ∀ θ, HasDerivAt (fun θ => ∫ p, Φ θ p ∂ν) (∫ p, Φ' θ p ∂ν) θ := by
    intro θ
    have hΦθ : Integrable (Φ θ) ν := by
      refine gc_integrable_prod_of_abs_le (hΦc θ) ((|f 0| + 1) * Real.exp (t * |f 0|)) (t + 1)
        fun p => ?_
      have hS : 0 ≤ ‖p.1‖ + ‖p.2‖ := by positivity
      refine (gc_bound_aux' hc hS ?_ (Real.exp_pos _).le
        (gc_exp_le_of_lipschitz hf ht (gc_norm_rot_fst_le θ p.1 p.2))).trans (le_of_eq (by ring))
      exact (gc_abs_le_of_lipschitz hf p.1).trans (by linarith [norm_nonneg p.2])
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (x₀ := θ)
      Filter.univ_mem (Filter.Eventually.of_forall fun θ => (hΦc θ).aestronglyMeasurable) hΦθ
      (hΦ'c θ).aestronglyMeasurable (ae_of_all _ fun p θ _ => by
        simpa [Real.norm_eq_abs] using hΦ'bd θ p)
      (gc_integrable_prod_of_abs_le (by fun_prop) ((|f 0| + 1) * t * Real.exp (t * |f 0|)) (t + 2)
        fun p => by rw [abs_of_nonneg (by positivity)])
      (ae_of_all _ fun p θ _ => hΦ_deriv θ p)).2
  -- the lower bound on the derivative, by rotation and Gaussian integration by parts
  have hlow : ∀ θ, 0 ≤ Real.sin θ →
      -(t * ∫ x, Real.exp (t * f x) ∂(stdGaussian E)) * Real.sin θ ≤ ∫ p, Φ' θ p ∂ν := by
    intro θ hs
    set s := Real.sin θ
    let Kθ : E × E → ℝ := fun q =>
      f (Real.cos θ • q.1 + (-s) • q.2) * (Real.exp (t * f q.1) * (t * fderiv ℝ f q.1 q.2))
    have hKc : Continuous Kθ := by fun_prop
    have hKi : Integrable Kθ ν := by
      refine gc_integrable_prod_of_abs_le hKc ((|f 0| + 1) * t * Real.exp (t * |f 0|)) (t + 2)
        fun q => ?_
      have hS : 0 ≤ ‖q.1‖ + ‖q.2‖ := by positivity
      refine gc_bound_aux hc ht hS ?_ (Real.exp_pos _).le
        (gc_exp_le_of_lipschitz hf ht (le_add_of_nonneg_right (norm_nonneg q.2))) ?_
      · refine (gc_abs_le_of_lipschitz hf _).trans ?_
        have := gc_norm_smul_add_smul_le (Real.abs_cos_le_one θ)
          (by rw [abs_neg]; exact Real.abs_sin_le_one θ) q.1 q.2
        linarith
      · rw [← Real.norm_eq_abs]
        refine ((fderiv ℝ f _).le_opNorm _).trans ?_
        exact (mul_le_mul (hf'1 _) (le_add_of_nonneg_left (norm_nonneg q.1)) (norm_nonneg _)
          zero_le_one).trans (by rw [one_mul])
    have hrot : ∫ p, Φ' θ p ∂ν = ∫ q, Kθ q ∂ν := by
      calc ∫ p, Φ' θ p ∂ν = ∫ p, Kθ (ContinuousLinearMap.rotation θ p) ∂ν := by
            refine integral_congr_ae (ae_of_all _ fun p => ?_)
            simp only [Φ', Kθ, ContinuousLinearMap.rotation_apply, s, gc_rot_inv]
        _ = ∫ q, Kθ q ∂(ν.map (ContinuousLinearMap.rotation θ)) :=
            (integral_map (ContinuousLinearMap.rotation θ).continuous.aemeasurable
              hKc.aestronglyMeasurable).symm
        _ = ∫ q, Kθ q ∂ν := by rw [hν, gaussConc_map_rotation]
    -- the inner integral in `y`, for fixed `x`
    have hinner : ∀ x : E, -s ≤ ∫ y, f (Real.cos θ • x + (-s) • y) * fderiv ℝ f x y
        ∂(stdGaussian E) := by
      intro x
      set w := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)
      have hw : ∀ y, fderiv ℝ f x y = ⟪w, y⟫ := fun y =>
        (InnerProductSpace.toDual_symm_apply).symm
      have hw1 : ‖w‖ ≤ 1 := by simpa [w] using hf'1 x
      have hD : ∀ y, HasFDerivAt (fun y => f (Real.cos θ • x + (-s) • y))
          ((-s) • fderiv ℝ f (Real.cos θ • x + (-s) • y)) y := by
        intro y
        refine ((hfD _).comp y ((hasFDerivAt_const _ _).add
          ((hasFDerivAt_id y).const_smul (-s)))).congr_fderiv ?_
        ext u
        simp
      have hst := gaussConc_stein hD (by fun_prop) zero_le_one
        (K := |f 0| + ‖x‖ + 1) (fun y => ?_) (fun y => ?_) w
      · simp_rw [hw]
        rw [hst]
        have hint : Integrable (fun y => ((-s) • fderiv ℝ f (Real.cos θ • x + (-s) • y)) w)
            (stdGaussian E) := by
          refine gc_integrable_of_abs_le (by fun_prop) 1 0 fun y => ?_
          simp only [zero_mul, Real.exp_zero, mul_one]
          rw [← Real.norm_eq_abs]
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_neg]
          have h1 := hf'1 (Real.cos θ • x + (-s) • y)
          have h2 := Real.abs_sin_le_one θ
          have : |s| * ‖fderiv ℝ f (Real.cos θ • x + (-s) • y)‖ * ‖w‖ ≤ 1 * 1 * 1 := by
            gcongr
          linarith
        calc -s = ∫ _y, -s ∂(stdGaussian E) := by simp
          _ ≤ _ := by
            refine integral_mono (integrable_const _) hint fun y => ?_
            simp only [smul_apply, smul_eq_mul]
            have h1 : |fderiv ℝ f (Real.cos θ • x + (-s) • y) w| ≤ 1 := by
              rw [← Real.norm_eq_abs]
              refine ((fderiv ℝ f _).le_opNorm _).trans ?_
              have := hf'1 (Real.cos θ • x + (-s) • y)
              nlinarith [norm_nonneg w, norm_nonneg (fderiv ℝ f (Real.cos θ • x + (-s) • y))]
            have := (abs_le.mp h1).2
            nlinarith
      · have hy : ‖Real.cos θ • x + (-s) • y‖ ≤ ‖x‖ + ‖y‖ := gc_norm_smul_add_smul_le
          (Real.abs_cos_le_one θ) (by rw [abs_neg]; exact Real.abs_sin_le_one θ) x y
        have h1 : 1 ≤ Real.exp (1 * ‖y‖) := Real.one_le_exp (by positivity)
        have h2 : ‖y‖ ≤ Real.exp (1 * ‖y‖) := by rw [one_mul]; exact gc_le_exp_self _
        refine (gc_abs_le_of_lipschitz hf _).trans ?_
        nlinarith [norm_nonneg x, abs_nonneg (f 0)]
      · rw [norm_smul, Real.norm_eq_abs, abs_neg]
        have h1 : 1 ≤ Real.exp (1 * ‖y‖) := Real.one_le_exp (by positivity)
        have h2 := hf'1 (Real.cos θ • x + (-s) • y)
        have h3 := Real.abs_sin_le_one θ
        have : |s| * ‖fderiv ℝ f (Real.cos θ • x + (-s) • y)‖ ≤ 1 * 1 := by gcongr
        nlinarith [norm_nonneg x, abs_nonneg (f 0)]
    rw [hrot, integral_prod _ hKi]
    calc -(t * ∫ x, Real.exp (t * f x) ∂(stdGaussian E)) * s
        = ∫ x, (Real.exp (t * f x) * t) * (-s) ∂(stdGaussian E) := by
          rw [integral_mul_const, integral_mul_const]; ring
      _ ≤ _ := by
          refine integral_mono ((hgi.mul_const t).mul_const _) hKi.integral_prod_left fun x => ?_
          have heq : ∫ y, Kθ (x, y) ∂(stdGaussian E) = (Real.exp (t * f x) * t) *
              ∫ y, f (Real.cos θ • x + (-s) • y) * fderiv ℝ f x y ∂(stdGaussian E) := by
            rw [← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun y => ?_)
            simp only [Kθ]
            ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left (hinner x) (by positivity)
  -- monotonicity in the angle on `[0, π/2]`
  set G := ∫ x, Real.exp (t * f x) ∂(stdGaussian E)
  have hψ : ∀ θ, HasDerivAt (fun θ => ∫ p, Φ θ p ∂ν - (t * G) * Real.cos θ)
      (∫ p, Φ' θ p ∂ν - (t * G) * -Real.sin θ) θ := fun θ =>
    (hφ θ).sub ((Real.hasDerivAt_cos θ).const_mul (t * G))
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (Real.pi / 2))
    (fun θ _ => (hψ θ).continuousAt.continuousWithinAt) (fun θ _ => (hψ θ).hasDerivWithinAt)
    (fun θ hθ => by
      rw [interior_Icc] at hθ
      have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le
        (hθ.2.le.trans (by linarith [Real.pi_pos]))
      have := hlow θ hs
      linarith)
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have key := hmono ⟨le_rfl, hpi⟩ ⟨hpi, le_rfl⟩ hpi
  simp only [Real.cos_zero, Real.cos_pi_div_two, mul_one, mul_zero, sub_zero] at key
  have h0 : ∫ p, Φ 0 p ∂ν = ∫ x, f x * Real.exp (t * f x) ∂(stdGaussian E) := by
    simp only [Φ, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    rw [hν, integral_fun_fst (fun x => f x * Real.exp (t * f x))]
    simp
  have h1 : ∫ p, Φ (Real.pi / 2) p ∂ν =
      (∫ x, f x ∂(stdGaussian E)) * ∫ x, Real.exp (t * f x) ∂(stdGaussian E) := by
    simp only [Φ, Real.cos_pi_div_two, Real.sin_pi_div_two, one_smul, zero_smul, zero_add]
    rw [hν]
    exact integral_prod_mul (fun x => f x) (fun x => Real.exp (t * f x))
  rw [h0, h1] at key
  linarith

/-! ### The exponential moment bound -/

/-- Sub-Gaussian moment generating function of a continuously differentiable 1-Lipschitz function
with mean `0` under the standard Gaussian measure: `∫ exp (t f) dγ ≤ exp (t²/2)` for `t ≥ 0`. -/
private theorem gaussConc_mgf_le_of_contDiff {f : E → ℝ} (hf : LipschitzWith 1 f)
    (hfd : ContDiff ℝ 1 f) (h0 : ∫ x, f x ∂(stdGaussian E) = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, Real.exp (t * f x) ∂(stdGaussian E) ≤ Real.exp (t ^ 2 / 2) := by
  have hfc := hf.continuous
  have hc : 0 ≤ |f 0| := abs_nonneg _
  have hM : ∀ u, HasDerivAt (fun u => ∫ x, Real.exp (u * f x) ∂(stdGaussian E))
      (∫ x, f x * Real.exp (u * f x) ∂(stdGaussian E)) u := by
    intro u
    have hbd : ∀ w ∈ Metric.ball u 1, ∀ x, ‖f x * Real.exp (w * f x)‖ ≤
        (|f 0| + 1) * Real.exp ((|u| + 1) * |f 0|) * Real.exp ((|u| + 2) * ‖x‖) := by
      intro w hw x
      have hw' : |w| ≤ |u| + 1 := by
        have := abs_sub_abs_le_abs_sub w u
        rw [Metric.mem_ball, Real.dist_eq] at hw
        linarith
      have hx := gc_abs_le_of_lipschitz hf x
      have hu1 : 1 ≤ Real.exp ‖x‖ := Real.one_le_exp (norm_nonneg x)
      have hu := gc_le_exp_self ‖x‖
      have hA : |f x| ≤ (|f 0| + 1) * Real.exp ‖x‖ := by nlinarith
      have hB : Real.exp (w * f x) ≤ Real.exp ((|u| + 1) * |f 0|) * Real.exp ((|u| + 1) * ‖x‖) := by
        rw [← Real.exp_add, ← mul_add]
        refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
        rw [abs_mul]
        exact mul_le_mul hw' hx (abs_nonneg _) (by positivity)
      have hexp : Real.exp ((|u| + 2) * ‖x‖) = Real.exp ((|u| + 1) * ‖x‖) * Real.exp ‖x‖ := by
        rw [← Real.exp_add]; ring_nf
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hexp]
      calc |f x| * Real.exp (w * f x)
          ≤ ((|f 0| + 1) * Real.exp ‖x‖) *
              (Real.exp ((|u| + 1) * |f 0|) * Real.exp ((|u| + 1) * ‖x‖)) := by
            gcongr
        _ = _ := by ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u one_pos)
      (Filter.Eventually.of_forall fun w =>
        (by fun_prop : Continuous fun x => Real.exp (w * f x)).aestronglyMeasurable)
      (gc_integrable_exp_mul_of_lipschitz hf u) (by fun_prop : Continuous fun x =>
        f x * Real.exp (u * f x)).aestronglyMeasurable
      (ae_of_all _ fun x w hw => hbd w hw x)
      (gc_integrable_of_abs_le (u := fun x => (|f 0| + 1) * Real.exp ((|u| + 1) * |f 0|) *
          Real.exp ((|u| + 2) * ‖x‖)) (by fun_prop) ((|f 0| + 1) * Real.exp ((|u| + 1) * |f 0|))
        (|u| + 2) fun x => by rw [abs_of_nonneg (by positivity)])
      (ae_of_all _ fun x w _ =>
        ((hasDerivAt_mul_const (f x)).exp).congr_deriv (mul_comm _ _))).2
  have hq : ∀ u : ℝ, HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-u) u := fun u => by
    convert ((hasDerivAt_pow 2 u).neg.div_const 2) using 1
    norm_num
    ring
  have hG : ∀ u, HasDerivAt
      (fun u => (∫ x, Real.exp (u * f x) ∂(stdGaussian E)) * Real.exp (-u ^ 2 / 2))
      ((∫ x, f x * Real.exp (u * f x) ∂(stdGaussian E)) * Real.exp (-u ^ 2 / 2) +
        (∫ x, Real.exp (u * f x) ∂(stdGaussian E)) * (Real.exp (-u ^ 2 / 2) * -u)) u :=
    fun u => (hM u).mul (hq u).exp
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun u _ => (hG u).continuousAt.continuousWithinAt) (fun u _ => (hG u).hasDerivWithinAt)
    (fun u hu => by
      rw [interior_Ici] at hu
      have hcov := gaussConc_cov_le hf hfd (le_of_lt hu)
      rw [h0, zero_mul, zero_add] at hcov
      have he := Real.exp_pos (-u ^ 2 / 2)
      nlinarith)
  have key := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div] at key
  calc ∫ x, Real.exp (t * f x) ∂(stdGaussian E)
      = (∫ x, Real.exp (t * f x) ∂(stdGaussian E)) * Real.exp (-t ^ 2 / 2) *
          Real.exp (t ^ 2 / 2) := by
        rw [mul_assoc, ← Real.exp_add, show -t ^ 2 / 2 + t ^ 2 / 2 = 0 by ring, Real.exp_zero,
          mul_one]
    _ ≤ 1 * Real.exp (t ^ 2 / 2) := by gcongr
    _ = Real.exp (t ^ 2 / 2) := one_mul _

private lemma gc_exists_smooth_approx {f : E → ℝ} (hf : LipschitzWith 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ 1 g ∧ LipschitzWith 1 g ∧ ∀ x, |g x - f x| ≤ ε := by
  let φ : ContDiffBump (0 : E) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hψc : HasCompactSupport (φ.normed (volume : Measure E)) := φ.hasCompactSupport_normed
  have hfl : LocallyIntegrable f (volume : Measure E) := hf.continuous.locallyIntegrable
  have hex : ∀ x, Integrable (fun t => φ.normed volume t * f (x - t)) (volume : Measure E) :=
    fun x => by
    simpa [ConvolutionExistsAt] using
      hψc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hfl x
  refine ⟨convolution (φ.normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume, ?_, ?_, ?_⟩
  · exact hψc.contDiff_convolution_left _ (φ.contDiff_normed (n := 1)) hfl
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Real.dist_eq,
      NNReal.coe_one, one_mul]
    rw [← integral_sub (hex x) (hex y), ← Real.norm_eq_abs]
    calc ‖∫ t, (φ.normed volume t * f (x - t) - φ.normed volume t * f (y - t))‖
        ≤ ∫ t, φ.normed volume t * dist x y := by
          refine norm_integral_le_of_norm_le
            ((φ.integrable_normed (μ := (volume : Measure E))).mul_const _)
            (ae_of_all _ fun t => ?_)
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (φ.nonneg_normed t)]
          refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
          have := hf.dist_le_mul (x - t) (y - t)
          rwa [Real.dist_eq, dist_sub_right, NNReal.coe_one, one_mul] at this
      _ = dist x y := by rw [integral_mul_const, φ.integral_normed, one_mul]
  · intro x
    have := φ.dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := ε)
      hf.continuous.aestronglyMeasurable (fun y hy => ?_)
    · simpa [Real.dist_eq] using this
    · refine (hf.dist_le_mul y x).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact (Metric.mem_ball.mp hy).le

/-- Sub-Gaussian moment generating function of a 1-Lipschitz function under the standard Gaussian
measure: `∫ exp (t (f − ∫ f dγ)) dγ ≤ exp (t²/2)` for `t ≥ 0`. -/
private theorem gaussConc_mgf_le {f : E → ℝ} (hf : LipschitzWith 1 f) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, Real.exp (t * (f x - ∫ y, f y ∂(stdGaussian E))) ∂(stdGaussian E) ≤
      Real.exp (t ^ 2 / 2) := by
  set m := ∫ y, f y ∂(stdGaussian E)
  set I := ∫ x, Real.exp (t * (f x - m)) ∂(stdGaussian E)
  have hI : Integrable (fun x => Real.exp (t * (f x - m))) (stdGaussian E) :=
    gc_integrable_exp_mul_of_lipschitz (gc_lipschitz_sub_const hf m) t
  have hle : ∀ ε : ℝ, 0 < ε → I ≤ Real.exp (2 * t * ε) * Real.exp (t ^ 2 / 2) := by
    intro ε hε
    obtain ⟨g, hgd, hgl, hgf⟩ := gc_exists_smooth_approx hf hε
    set mg := ∫ y, g y ∂(stdGaussian E)
    have hgi := gc_integrable_of_lipschitz hgl
    have hfi := gc_integrable_of_lipschitz hf
    have hg0 : ∫ y, (g y - mg) ∂(stdGaussian E) = 0 := by
      rw [integral_sub hgi (integrable_const _)]
      simp [mg]
    have hH := gaussConc_mgf_le_of_contDiff (gc_lipschitz_sub_const hgl mg)
      (hgd.sub contDiff_const) hg0 ht
    have hm : |m - mg| ≤ ε := by
      have hb : ∀ x, ‖f x - g x‖ ≤ ε := fun x => by
        rw [Real.norm_eq_abs, abs_sub_comm]; exact hgf x
      have := norm_integral_le_of_norm_le (integrable_const (μ := stdGaussian E) ε)
        (ae_of_all _ hb)
      rw [integral_sub hfi hgi] at this
      simpa using this
    calc I ≤ ∫ x, Real.exp (2 * t * ε) * Real.exp (t * (g x - mg)) ∂(stdGaussian E) := by
          refine integral_mono hI ((gc_integrable_exp_mul_of_lipschitz
            (gc_lipschitz_sub_const hgl mg) t).const_mul _) fun x => ?_
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 := (abs_le.mp (hgf x)).1
          have h2 := (abs_le.mp hm).1
          have h3 : f x - m ≤ 2 * ε + (g x - mg) := by linarith
          nlinarith [mul_le_mul_of_nonneg_left h3 ht]
      _ = Real.exp (2 * t * ε) * ∫ x, Real.exp (t * (g x - mg)) ∂(stdGaussian E) :=
          integral_const_mul _ _
      _ ≤ Real.exp (2 * t * ε) * Real.exp (t ^ 2 / 2) := by gcongr
  have hlim : Filter.Tendsto (fun ε => Real.exp (2 * t * ε) * Real.exp (t ^ 2 / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (t ^ 2 / 2))) := by
    have : Filter.Tendsto (fun ε => Real.exp (2 * t * ε) * Real.exp (t ^ 2 / 2)) (nhds 0)
        (nhds (Real.exp (2 * t * 0) * Real.exp (t ^ 2 / 2))) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hle ε hε)
/-! ### Lipschitz functions with an arbitrary constant -/

private lemma gc_abs_le_nnreal {F : Type*} [NormedAddCommGroup F] {f : F → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (x : F) : |f x| ≤ |f 0| + K * ‖x‖ := by
  have h := hf.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at h
  calc |f x| = |f 0 + (f x - f 0)| := by ring_nf
    _ ≤ |f 0| + |f x - f 0| := abs_add_le _ _
    _ ≤ |f 0| + K * ‖x‖ := by gcongr

private lemma gc_integrable_nnreal {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    Integrable f (stdGaussian E) := by
  refine gc_integrable_of_abs_le hf.continuous (|f 0| + 1) K fun x => ?_
  have h1 : 1 ≤ Real.exp (K * ‖x‖) := Real.one_le_exp (by positivity)
  have h2 := gc_le_exp_self (K * ‖x‖)
  have h3 := abs_nonneg (f 0)
  nlinarith [gc_abs_le_nnreal hf x]

private lemma gc_integrable_exp_nnreal {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (t m : ℝ) : Integrable (fun x => Real.exp (t * (f x - m))) (stdGaussian E) := by
  refine gc_integrable_of_abs_le
    (Real.continuous_exp.comp (continuous_const.mul (hf.continuous.sub continuous_const)))
    (Real.exp (|t| * (|f 0| + |m|))) (|t| * K) fun x => ?_
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  have h1 : |f x - m| ≤ |f 0| + |m| + K * ‖x‖ :=
    (abs_sub _ _).trans (by linarith [gc_abs_le_nnreal hf x])
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
  linarith

/-- The case `t ≥ 0` of the bound for a `K`-Lipschitz function. -/
private lemma gc_mgf_le_nnreal_of_nonneg {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ x, Real.exp (t * (f x - ∫ y, f y ∂(stdGaussian E))) ∂(stdGaussian E) ≤
      Real.exp (t ^ 2 * (K : ℝ) ^ 2 / 2) := by
  rcases eq_zero_or_pos K with hK | hK
  · subst hK
    have hc : ∀ x, f x = f 0 := fun x => by
      have h := hf.dist_le_mul x 0
      rw [NNReal.coe_zero, zero_mul] at h
      exact dist_le_zero.mp h
    have hm : ∫ y, f y ∂(stdGaussian E) = f 0 := by
      rw [integral_congr_ae (ae_of_all _ hc)]
      simp
    have hfun : (fun x => Real.exp (t * (f x - ∫ y, f y ∂(stdGaussian E)))) = fun _ => 1 := by
      funext x
      rw [hc x, hm, sub_self, mul_zero, Real.exp_zero]
    rw [hfun]
    simp
  · have hK' : (0 : ℝ) < K := hK
    have hg : LipschitzWith 1 (fun x => f x / K) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hK', NNReal.coe_one, one_mul,
        div_le_iff₀ hK', mul_comm]
      simpa [Real.dist_eq] using hf.dist_le_mul x y
    have h := gaussConc_mgf_le hg (t := t * K) (mul_nonneg ht hK'.le)
    rw [integral_div] at h
    have hfun : (fun x => Real.exp (t * K * (f x / K - (∫ y, f y ∂(stdGaussian E)) / K))) =
        fun x => Real.exp (t * (f x - ∫ y, f y ∂(stdGaussian E))) := by
      funext x
      congr 1
      field_simp
    rw [hfun] at h
    calc _ ≤ Real.exp ((t * K) ^ 2 / 2) := h
      _ = Real.exp (t ^ 2 * (K : ℝ) ^ 2 / 2) := by ring_nf

/-- Sub-Gaussian exponential moment of a `K`-Lipschitz function under the standard Gaussian
measure: `∫ exp (t (f − ∫ f dγ)) dγ ≤ exp (t²K²/2)` for every real `t`. -/
private lemma gc_mgf_le_nnreal {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (t : ℝ) :
    ∫ x, Real.exp (t * (f x - ∫ y, f y ∂(stdGaussian E))) ∂(stdGaussian E) ≤
      Real.exp (t ^ 2 * (K : ℝ) ^ 2 / 2) := by
  rcases le_or_gt 0 t with ht | ht
  · exact gc_mgf_le_nnreal_of_nonneg hf ht
  · have hn : LipschitzWith K (fun x => -f x) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_neg_neg]
      exact hf.dist_le_mul x y
    have h := gc_mgf_le_nnreal_of_nonneg hn (t := -t) (by linarith)
    rw [integral_neg] at h
    calc _ = ∫ x, Real.exp (-t * (-f x - -∫ y, f y ∂(stdGaussian E))) ∂(stdGaussian E) := by
          congr 1
          funext x
          ring_nf
      _ ≤ _ := h
      _ = _ := by ring_nf

end Helpers

/-! ### The bound on `ℝ^ι` -/

/-- (8.21) with the sharp constant (H-R3, H-R6): for `F` Lipschitz for the
Euclidean norm on `ℝ^ι` with constant `L`, `E e^{t(F(g) − EF(g))} ≤ e^{t²L²/2}`. -/
theorem gauss_conc {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℝ) (L t : ℝ) (hL : 0 ≤ L)
    (hF : ∀ x y, |F x - F y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2)) :
    Integrable F (stdGauss ι) ∧
      Integrable (fun x => Real.exp (t * (F x - ∫ y, F y ∂stdGauss ι))) (stdGauss ι) ∧
      ∫ x, Real.exp (t * (F x - ∫ y, F y ∂stdGauss ι)) ∂stdGauss ι ≤
        Real.exp (t ^ 2 * L ^ 2 / 2) := by
  set K : ℝ≥0 := ⟨L, hL⟩
  let f : EuclideanSpace ℝ ι → ℝ := fun x => F x.ofLp
  have hf : LipschitzWith K f := LipschitzWith.of_dist_le_mul fun a b => by
    have hd : dist a b = Real.sqrt (∑ i, (a.ofLp i - b.ofLp i) ^ 2) := by
      rw [EuclideanSpace.dist_eq]
      simp [Real.dist_eq, sq_abs]
    rw [Real.dist_eq, hd]
    exact hF a.ofLp b.ofLp
  set e := MeasurableEquiv.toLp 2 (ι → ℝ)
  have he := e.measurableEmbedding
  have hmap : (stdGauss ι).map e = stdGaussian (EuclideanSpace ℝ ι) := by
    rw [MeasurableEquiv.coe_toLp]
    exact map_pi_eq_stdGaussian
  have hint : ∀ G : EuclideanSpace ℝ ι → ℝ,
      ∫ x, G (e x) ∂stdGauss ι = ∫ y, G y ∂stdGaussian (EuclideanSpace ℝ ι) := fun G => by
    rw [← hmap, he.integral_map]
  have hintg : ∀ G : EuclideanSpace ℝ ι → ℝ, Integrable G (stdGaussian (EuclideanSpace ℝ ι)) →
      Integrable (fun x => G (e x)) (stdGauss ι) := fun G hG => by
    rw [← hmap, he.integrable_map_iff] at hG
    exact hG
  have hm : ∫ y, F y ∂stdGauss ι = ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι) := hint f
  refine ⟨hintg f (gc_integrable_nnreal hf), ?_, ?_⟩
  · rw [hm]
    exact hintg _ (gc_integrable_exp_nnreal hf t _)
  · rw [hm]
    calc _ = ∫ y, Real.exp (t * (f y - ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι)))
          ∂stdGaussian (EuclideanSpace ℝ ι) := hint (fun y => Real.exp (t * (f y -
            ∫ y, f y ∂stdGaussian (EuclideanSpace ℝ ι))))
      _ ≤ _ := gc_mgf_le_nnreal hf t

/-! ### Blocks of draws -/

/-- (8.21) for a block of `r` independent standard Gaussian vectors in `ℝ^ι`, for a function
Lipschitz for the Euclidean norm on `ℝ^{r × ι}`. -/
private theorem gc_block {ι : Type*} [Fintype ι] {r : ℕ} (F : (Fin r → ι → ℝ) → ℝ)
    (L t : ℝ) (hL : 0 ≤ L)
    (hF : ∀ w w', |F w - F w'| ≤ L * Real.sqrt (∑ i, ∑ a, (w i a - w' i a) ^ 2)) :
    Integrable F (Measure.pi fun _ : Fin r => stdGauss ι) ∧
      Integrable (fun w => Real.exp (t * (F w - ∫ v, F v ∂(Measure.pi fun _ : Fin r =>
        stdGauss ι)))) (Measure.pi fun _ : Fin r => stdGauss ι) ∧
      ∫ w, Real.exp (t * (F w - ∫ v, F v ∂(Measure.pi fun _ : Fin r => stdGauss ι)))
        ∂(Measure.pi fun _ : Fin r => stdGauss ι) ≤ Real.exp (t ^ 2 * L ^ 2 / 2) := by
  set e := MeasurableEquiv.piCurry (fun (_ : Fin r) (_ : ι) => ℝ)
  have he := e.measurableEmbedding
  have hmap : (stdGauss ((_ : Fin r) × ι)).map e = Measure.pi fun _ : Fin r => stdGauss ι := by
    have h := Measure.infinitePi_map_piCurry (X := fun (_ : Fin r) (_ : ι) => ℝ)
      (fun (_ : Fin r) (_ : ι) => gaussianReal 0 1)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  set F' : ((_ : Fin r) × ι → ℝ) → ℝ := fun v => F (e v)
  have hF' : ∀ x y, |F' x - F' y| ≤ L * Real.sqrt (∑ p, (x p - y p) ^ 2) := fun x y => by
    rw [Fintype.sum_sigma]
    exact hF _ _
  obtain ⟨h1, h2, h3⟩ := gauss_conc F' L t hL hF'
  have hint : ∀ G : (Fin r → ι → ℝ) → ℝ,
      ∫ w, G w ∂(Measure.pi fun _ : Fin r => stdGauss ι) =
        ∫ v, G (e v) ∂stdGauss ((_ : Fin r) × ι) := fun G => by
    rw [← hmap, he.integral_map]
  have hintg : ∀ G : (Fin r → ι → ℝ) → ℝ, Integrable (fun v => G (e v))
      (stdGauss ((_ : Fin r) × ι)) → Integrable G (Measure.pi fun _ : Fin r => stdGauss ι) :=
    fun G hG => by
    rw [← hmap, he.integrable_map_iff]
    exact hG
  have hm : ∫ v, F v ∂(Measure.pi fun _ : Fin r => stdGauss ι) =
      ∫ y, F' y ∂stdGauss ((_ : Fin r) × ι) := hint F
  rw [hm]
  refine ⟨hintg F h1, hintg _ h2, ?_⟩
  rw [hint]
  exact h3

/-! ### The conditional bound at a node -/

/-- The conditional form of (8.21) at a restart (, Target 4): for
data `Y` measurable for the past at node `k` and `F(y, ·)` Euclidean `L`-Lipschitz in the next
`r` draws, `E[e^{t(F(Y, draws) − m(Y))} | ℱ_k] ≤ e^{t²L²/2}` a.s., `m(y) = ∫F(y, ·)dγ^{⊗r}`. -/
theorem gauss_conc_cond {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k r : ℕ) (hkr : k + r ≤ n) {β : Type*} [MeasurableSpace β] (Y : GridSpace ι n Ωs → β)
    (hY : Measurable[gridPast k] Y) (F : β → (Fin r → ι → ℝ) → ℝ)
    (hF : Measurable (Function.uncurry F)) (L t : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ y w w', |F y w - F y w'| ≤ L * Real.sqrt (∑ i, ∑ a, (w i a - w' i a) ^ 2)) :
    Integrable (fun ω => Real.exp (t * (F (Y ω) (fun i => drawAt ω (k + i)) -
        ∫ w, F (Y ω) w ∂(Measure.pi fun _ : Fin r => stdGauss ι)))) (gridMeasure P) ∧
      (gridMeasure P)[fun ω => Real.exp (t * (F (Y ω) (fun i => drawAt ω (k + i)) -
          ∫ w, F (Y ω) w ∂(Measure.pi fun _ : Fin r => stdGauss ι))) | gridPast k]
        ≤ᵐ[gridMeasure P] fun _ => Real.exp (t ^ 2 * L ^ 2 / 2) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  set μr := Measure.pi fun _ : Fin r => stdGauss ι with hμr
  set C := Real.exp (t ^ 2 * L ^ 2 / 2) with hC
  set φ : β → (Fin r → ι → ℝ) → ℝ := fun y w => Real.exp (t * (F y w - ∫ v, F y v ∂μr))
    with hφdef
  have hm : Measurable fun y => ∫ v, F y v ∂μr :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := μr)).measurable
  have hφ : Measurable (Function.uncurry φ) :=
    Real.measurable_exp.comp (measurable_const.mul (hF.sub (hm.comp measurable_fst)))
  have hφ0 : ∀ y w, 0 ≤ φ y w := fun _ _ => (Real.exp_pos _).le
  have hφi : ∀ y, Integrable (φ y) μr := fun y => (gc_block (F y) L t hL (hLip y)).2.1
  have hφle : ∀ y, ∫ w, φ y w ∂μr ≤ C := fun y => (gc_block (F y) L t hL (hLip y)).2.2
  -- measurability of the draws and of the past data
  have hdraw : ∀ j : ℕ, Measurable fun ω : GridSpace ι n Ωs => drawAt ω j := fun j => by
    unfold drawAt
    split_ifs with h
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    · exact measurable_const
  have hG : Measurable fun ω : GridSpace ι n Ωs => fun i : Fin r => drawAt ω (k + i) :=
    measurable_pi_iff.mpr fun i => hdraw _
  have hYm : Measurable Y := hY.mono (gridPast_le k) le_rfl
  have hφYG : ∀ {g : β → (Fin r → ι → ℝ) → ℝ}, Measurable (Function.uncurry g) →
      Measurable fun ω => g (Y ω) (fun i => drawAt ω (k + i)) := fun hg =>
    hg.comp (hYm.prodMk hG)
  -- integrability, through the truncations `min φ N`
  have hint : Integrable (fun ω => φ (Y ω) (fun i => drawAt ω (k + i))) (gridMeasure P) := by
    have hN : ∀ N : ℕ, ∫⁻ ω, ENNReal.ofReal (min (φ (Y ω) (fun i => drawAt ω (k + i))) N)
        ∂(gridMeasure P) ≤ ENNReal.ofReal C := by
      intro N
      have hgN : Measurable (Function.uncurry fun y w => min (φ y w) (N : ℝ)) :=
        hφ.min measurable_const
      have hbd : ∀ y w, ‖min (φ y w) (N : ℝ)‖ ≤ N := fun y w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hφ0 y w) (Nat.cast_nonneg N))]
        exact min_le_right _ _
      have hiN : Integrable (fun ω => min (φ (Y ω) (fun i => drawAt ω (k + i))) (N : ℝ))
          (gridMeasure P) :=
        (integrable_const (N : ℝ)).mono' (hφYG hgN).aestronglyMeasurable
          (ae_of_all _ fun ω => hbd _ _)
      have hr := grid_restart P k r hkr Y hY (fun y w => min (φ y w) (N : ℝ)) hgN hiN
      have hle : ∫ ω, min (φ (Y ω) (fun i => drawAt ω (k + i))) (N : ℝ) ∂(gridMeasure P) ≤ C := by
        rw [← integral_condExp (gridPast_le k), integral_congr_ae hr]
        calc _ ≤ ∫ _ω, C ∂(gridMeasure P) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun w =>
                le_min (hφ0 _ _) (Nat.cast_nonneg N)) (integrable_const C)
                (ae_of_all _ fun ω => ?_)
              refine (integral_mono ((integrable_const (N : ℝ)).mono'
                ((hgN.comp measurable_prodMk_left).aestronglyMeasurable)
                (ae_of_all _ fun w => hbd _ _)) (hφi (Y ω)) fun w => min_le_left _ _).trans ?_
              exact hφle (Y ω)
          _ = C := by simp
      rw [← ofReal_integral_eq_lintegral_ofReal hiN
        (ae_of_all _ fun ω => le_min (hφ0 _ _) (Nat.cast_nonneg N))]
      exact ENNReal.ofReal_le_ofReal hle
    have hsup : ∀ ω, ENNReal.ofReal (φ (Y ω) (fun i => drawAt ω (k + i))) =
        ⨆ N : ℕ, ENNReal.ofReal (min (φ (Y ω) (fun i => drawAt ω (k + i))) N) := fun ω => by
      refine le_antisymm ?_ (iSup_le fun N => ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨N, hN⟩ := exists_nat_ge (φ (Y ω) (fun i => drawAt ω (k + i)))
      refine le_iSup_of_le N (le_of_eq ?_)
      rw [min_eq_left hN]
    have hlint : ∫⁻ ω, ENNReal.ofReal (φ (Y ω) (fun i => drawAt ω (k + i))) ∂(gridMeasure P) ≤
        ENNReal.ofReal C := by
      simp_rw [hsup]
      rw [lintegral_iSup (f := fun (N : ℕ) ω =>
          ENNReal.ofReal (min (φ (Y ω) (fun i => drawAt ω (k + i))) (N : ℝ)))
        (fun N => ENNReal.measurable_ofReal.comp
          (hφYG (g := fun y w => min (φ y w) (N : ℝ)) (hφ.min measurable_const)))
        (fun N N' h ω => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr h)))]
      exact iSup_le hN
    refine ⟨(hφYG hφ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => hφ0 _ _)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  exact (grid_restart P k r hkr Y hY φ hφ hint).trans_le (ae_of_all _ fun ω => hφle (Y ω))

end Anderson2D.Grid
