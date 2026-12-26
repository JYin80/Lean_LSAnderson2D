module

public import AndersonEdge.Gs.ClassH
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The heat kernel and the inverse of `1 - Δ`

Bounds, first derivatives, symmetry and positivity.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace AndersonEdge

/-- The heat kernel of the plane. -/
def heat (t : ℝ) (x : ℝ × ℝ) : ℝ :=
  (4 * Real.pi * t)⁻¹ * Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * t))

section

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The heat semigroup. -/
def heatOp (t : ℝ) (f : ℝ × ℝ → 𝕜) (x : ℝ × ℝ) : 𝕜 := ∫ y, heat t (x - y) • f y

end

/-- The inverse of `1 - Δ`, as an integral of the heat semigroup. -/
def yuk (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * heatOp t f x

/-! ### The kernel

These facts serve the elliptic regularity of the minimizers of (5.3) [pt:action] at mesh zero,
used in §4.2 [ext:4.2]. -/

/-- Lebesgue measure on the plane is a Haar measure, as used for the translations in the heat
semigroup. -/
private lemma heat_isAddHaarMeasure : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] heat_isAddHaarMeasure

/-- The heat kernel is positive at positive times. -/
private lemma heat_pos {t : ℝ} (ht : 0 < t) (x : ℝ × ℝ) : 0 < heat t x := by
  unfold heat
  positivity

/-- The heat kernel is even. -/
private lemma heat_even (t : ℝ) (x : ℝ × ℝ) : heat t (-x) = heat t x := by
  simp [heat]

/-- The evenness of the heat kernel, written for a difference. -/
private lemma heat_comm (t : ℝ) (x y : ℝ × ℝ) : heat t (x - y) = heat t (y - x) := by
  rw [← heat_even, neg_sub]

/-- The heat kernel is a product of two one-dimensional Gaussians. -/
private lemma heat_eq_mul (t : ℝ) (x : ℝ × ℝ) : heat t x = (4 * Real.pi * t)⁻¹ *
    (Real.exp (-(4 * t)⁻¹ * x.1 ^ 2) * Real.exp (-(4 * t)⁻¹ * x.2 ^ 2)) := by
  unfold heat
  rw [← Real.exp_add]
  congr 2
  ring

/-- Measurability of the heat kernel with measurable time and argument. -/
private lemma heat_measurable_comp {α : Type*} [MeasurableSpace α] {τ : α → ℝ} (hτ : Measurable τ)
    {z : α → ℝ × ℝ} (hz : Measurable z) : Measurable fun a => heat (τ a) (z a) := by
  unfold heat
  fun_prop

/-- The heat kernel is continuous in space. -/
private lemma heat_continuous (t : ℝ) : Continuous (heat t) := by
  unfold heat
  fun_prop

/-- The heat kernel is integrable. -/
private lemma heat_integrable {t : ℝ} (ht : 0 < t) : Integrable (heat t) := by
  have hb : (0 : ℝ) < (4 * t)⁻¹ := by positivity
  exact (((integrable_exp_neg_mul_sq hb).mul_prod (integrable_exp_neg_mul_sq hb)).const_mul
    (4 * Real.pi * t)⁻¹).congr (Eventually.of_forall fun x => (heat_eq_mul t x).symm)

/-- The heat kernel has integral one. -/
private lemma heat_integral {t : ℝ} (ht : 0 < t) : ∫ x, heat t x = 1 := by
  have e : (fun x => heat t x) = fun x : ℝ × ℝ => (4 * Real.pi * t)⁻¹ *
      (Real.exp (-(4 * t)⁻¹ * x.1 ^ 2) * Real.exp (-(4 * t)⁻¹ * x.2 ^ 2)) :=
    funext (heat_eq_mul t)
  rw [e, integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun s : ℝ => Real.exp (-(4 * t)⁻¹ * s ^ 2))
      (fun s : ℝ => Real.exp (-(4 * t)⁻¹ * s ^ 2)), integral_gaussian,
    Real.mul_self_sqrt (by positivity)]
  field_simp

/-- The square of the heat kernel is a multiple of the heat kernel at half the time. -/
private lemma heat_sq {t : ℝ} (ht : 0 < t) (x : ℝ × ℝ) :
    heat t x ^ 2 = (8 * Real.pi * t)⁻¹ * heat (t / 2) x := by
  have e : Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * t)) ^ 2 =
      Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * (t / 2))) := by
    rw [sq, ← Real.exp_add]
    congr 1
    field_simp
    ring
  unfold heat
  rw [mul_pow, e]
  field_simp
  ring

/-- Translates of the heat kernel are square integrable. -/
private lemma heat_memLp {t : ℝ} (ht : 0 < t) (x : ℝ × ℝ) :
    MemLp (fun y => heat t (x - y)) 2 := by
  have hm : Continuous fun y => heat t (x - y) := (heat_continuous t).comp (by fun_prop)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have h2 : (0 : ℝ) < t / 2 := by positivity
  refine (((heat_integrable h2).comp_sub_left x).const_mul (8 * Real.pi * t)⁻¹).congr ?_
  exact Eventually.of_forall fun y => (heat_sq ht _).symm

/-- The `L²` norm of a translate of the heat kernel. -/
private lemma heat_integral_sq {t : ℝ} (ht : 0 < t) (x : ℝ × ℝ) :
    ∫ y, heat t (x - y) ^ 2 = (8 * Real.pi * t)⁻¹ := by
  have h2 : (0 : ℝ) < t / 2 := by positivity
  simp_rw [heat_sq ht]
  rw [integral_const_mul, integral_sub_left_eq_self (heat (t / 2)) volume x, heat_integral h2,
    mul_one]

/-- Cauchy–Schwarz for the heat kernel against a square integrable function. -/
private lemma heat_integral_mul_le {t : ℝ} (ht : 0 < t) (x : ℝ × ℝ) {g : ℝ × ℝ → ℝ}
    (hg : MemLp g 2) :
    ∫ y, heat t (x - y) * |g y| ≤
      (Real.sqrt (Real.pi * t))⁻¹ * Real.sqrt (∫ y, g y ^ 2) := by
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (f := fun y => heat t (x - y)) (g := fun y => |g y|)
    (Eventually.of_forall fun y => (heat_pos ht _).le)
    (Eventually.of_forall fun y => abs_nonneg _)
    (by rw [h2]; exact heat_memLp ht x) (by rw [h2]; exact hg.abs)
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
  rw [heat_integral_sq ht] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [← Real.sqrt_inv]
  refine Real.sqrt_le_sqrt (inv_anti₀ (by positivity) ?_)
  have : 0 < Real.pi * t := by positivity
  linarith

/-! ### The semigroup -/

/-- Measurability of the semigroup in time and space together. -/
private lemma heatOp_aesm {α : Type*} [MeasurableSpace α] (μ : Measure α) {τ : α → ℝ}
    (hτ : Measurable τ) {ξ : α → ℝ × ℝ} (hξ : Measurable ξ) {f : ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f) :
    AEStronglyMeasurable (fun a => heatOp (τ a) f (ξ a)) μ := by
  have hm : Measurable fun p : α × (ℝ × ℝ) => heat (τ p.1) (ξ p.1 - p.2) :=
    heat_measurable_comp (hτ.comp measurable_fst) ((hξ.comp measurable_fst).sub measurable_snd)
  exact (hm.aestronglyMeasurable.smul hf.comp_snd).integral_prod_right'

/-- The semigroup is bounded by the semigroup of the absolute value. -/
private lemma heatOp_abs_le {t : ℝ} (ht : 0 < t) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    |heatOp t f x| ≤ ∫ y, heat t (x - y) * |f y| := by
  refine (abs_integral_le_integral_abs).trans_eq (integral_congr_ae ?_)
  refine Eventually.of_forall fun y => ?_
  simp only [smul_eq_mul, abs_mul, abs_of_pos (heat_pos ht _)]

/-- The semigroup maps `L²` to bounded functions. -/
private lemma heatOp_le_L2 {t : ℝ} (ht : 0 < t) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2) (x : ℝ × ℝ) :
    |heatOp t f x| ≤ (Real.sqrt (Real.pi * t))⁻¹ * Real.sqrt (∫ y, f y ^ 2) :=
  (heatOp_abs_le ht f x).trans (heat_integral_mul_le ht x hf)

/-- The semigroup does not increase a uniform bound. -/
private lemma heatOp_le_bound {t : ℝ} (ht : 0 < t) {f : ℝ × ℝ → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (x : ℝ × ℝ) : |heatOp t f x| ≤ B := by
  have h1 : ‖heatOp t f x‖ ≤ ∫ y, B * heat t (x - y) := by
    refine norm_integral_le_of_norm_le (((heat_integrable ht).comp_sub_left x).const_mul B) ?_
    refine Eventually.of_forall fun y => ?_
    rw [norm_smul, Real.norm_of_nonneg (heat_pos ht _).le, Real.norm_eq_abs, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB y) (heat_pos ht _).le
  rwa [integral_const_mul, integral_sub_left_eq_self (heat t) volume x, heat_integral ht,
    mul_one] at h1

/-- A Gaussian majorant of the heat kernel, uniform for centres at distance at most one. -/
private lemma heat_le_of_near {t : ℝ} (ht : 0 < t) {x x₀ : ℝ × ℝ} (hx : ‖x - x₀‖ ≤ 1)
    (y : ℝ × ℝ) :
    heat t (x - y) ≤ 2 * Real.exp (2 * t)⁻¹ * heat (2 * t) (x₀ - y) := by
  have h1 : |x.1 - x₀.1| ≤ 1 := (norm_fst_le (x - x₀)).trans hx
  have h2 : |x.2 - x₀.2| ≤ 1 := (norm_snd_le (x - x₀)).trans hx
  have key : ∀ a b c : ℝ, |a - b| ≤ 1 → (b - c) ^ 2 / 2 - 1 ≤ (a - c) ^ 2 := by
    intro a b c h
    have h' : (a - b) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) h
    nlinarith [sq_nonneg ((b - c) + 2 * (a - b))]
  have e : 2 * Real.exp (2 * t)⁻¹ * heat (2 * t) (x₀ - y) = (4 * Real.pi * t)⁻¹ *
      Real.exp (-(((x₀.1 - y.1) ^ 2 / 2 - 1) + ((x₀.2 - y.2) ^ 2 / 2 - 1)) / (4 * t)) := by
    have h3 : -(((x₀.1 - y.1) ^ 2 / 2 - 1) + ((x₀.2 - y.2) ^ 2 / 2 - 1)) / (4 * t) =
        (2 * t)⁻¹ + -((x₀ - y).1 ^ 2 + (x₀ - y).2 ^ 2) / (4 * (2 * t)) := by
      simp only [Prod.fst_sub, Prod.snd_sub]
      field_simp
      ring
    rw [h3, Real.exp_add]
    unfold heat
    field_simp
  rw [e]
  unfold heat
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hA := add_le_add (key _ _ y.1 h1) (key _ _ y.2 h2)
  simp only [Prod.fst_sub, Prod.snd_sub]
  gcongr

/-- The semigroup of a square integrable function is continuous. -/
private lemma heatOp_continuous {t : ℝ} (ht : 0 < t) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2) :
    Continuous (heatOp t f) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  refine continuousAt_of_dominated
    (bound := fun y => 2 * Real.exp (2 * t)⁻¹ * (heat (2 * t) (x₀ - y) * |f y|)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun x => ?_
    exact ((heat_continuous t).comp (by fun_prop : Continuous fun y => x - y)
      ).aestronglyMeasurable.smul hf.aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds x₀ one_pos] with x hx
    refine Eventually.of_forall fun y => ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [norm_smul, Real.norm_of_nonneg (heat_pos ht _).le, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (heat_le_of_near ht hx y) (abs_nonneg _)
  · exact ((heat_memLp (by positivity) x₀).integrable_mul hf.abs).const_mul _
  · refine Eventually.of_forall fun y => ?_
    exact (((heat_continuous t).comp (by fun_prop : Continuous fun x => x - y)
      ).smul continuous_const).continuousAt

/-! ### First derivatives -/

/-- The derivative of the heat kernel. -/
private lemma heat_hasFDerivAt (t : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (heat t) (-(heat t z / (2 * t)) •
      (z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => x.1 ^ 2 + x.2 ^ 2)
      ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).pow 2)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, nsmul_eq_mul] at h
    exact h
  have h2 := ((h1.neg.mul_const (4 * t)⁻¹).exp).const_mul (4 * Real.pi * t)⁻¹
  refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · ext <;> simp [heat, div_eq_mul_inv] <;> ring
  · simp [heat, div_eq_mul_inv]

/-- The derivative of the heat kernel is continuous in space. -/
private lemma heat_continuous_fderiv (t : ℝ) : Continuous fun z => fderiv ℝ (heat t) z := by
  have e : (fun z => fderiv ℝ (heat t) z) = fun z => -(heat t z / (2 * t)) •
      (z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    funext fun z => (heat_hasFDerivAt t z).fderiv
  have := heat_continuous t
  rw [e]
  fun_prop

/-- A linear form on the plane is bounded by the sum of its two entries. -/
private lemma yuk_norm_clm_le (L : ℝ × ℝ →L[ℝ] ℝ) : ‖L‖ ≤ |L (1, 0)| + |L (0, 1)| := by
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  have e : L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : |v.1| ≤ ‖v‖ := norm_fst_le v
  have h2 : |v.2| ≤ ‖v‖ := norm_snd_le v
  rw [e, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul, mul_comm (|L (1, 0)|), mul_comm (|L (0, 1)|)]
  gcongr

/-- The first absolute moment of a one-dimensional Gaussian. -/
private lemma yuk_integral_abs_gauss {b : ℝ} (hb : 0 < b) :
    ∫ s : ℝ, |s| * Real.exp (-b * s ^ 2) = b⁻¹ := by
  have h1 : (fun s : ℝ => |s| * Real.exp (-b * s ^ 2)) =
      fun s => (fun r => r * Real.exp (-b * r ^ 2)) |s| := by
    funext s
    simp only [sq_abs]
  have h2 : ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-b * r ^ 2) =
      0 - (-(2 * b)⁻¹ * Real.exp (-b * 0 ^ 2)) := by
    refine integral_Ioi_of_hasDerivAt_of_nonneg'
      (g := fun r => -(2 * b)⁻¹ * Real.exp (-b * r ^ 2)) (fun r _ => ?_) (fun r hr => ?_) ?_
    · have h := (((hasDerivAt_pow 2 r).const_mul (-b)).exp).const_mul (-(2 * b)⁻¹)
      refine h.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
    · have : (0 : ℝ) < r := hr
      positivity
    · have h : Tendsto (fun r : ℝ => -b * r ^ 2) atTop atBot :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h).const_mul (-(2 * b)⁻¹)
  rw [h1, integral_comp_abs (f := fun r => r * Real.exp (-b * r ^ 2)), h2]
  simp [field]

/-- Integrability of the first moment of a one-dimensional Gaussian. -/
private lemma yuk_integrable_abs_gauss {b : ℝ} (hb : 0 < b) :
    Integrable fun s : ℝ => |s| * Real.exp (-b * s ^ 2) := by
  refine (integrable_mul_exp_neg_mul_sq hb).norm.congr (Eventually.of_forall fun s => ?_)
  simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]

/-- The first moment of the heat kernel in the first coordinate. -/
private lemma heat_moment_fst {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => heat t x * |x.1|) ∧
      ∫ x, heat t x * |x.1| = 2 * t / Real.sqrt (Real.pi * t) := by
  have hb : (0 : ℝ) < (4 * t)⁻¹ := by positivity
  have e : (fun x => heat t x * |x.1|) = fun x : ℝ × ℝ => (4 * Real.pi * t)⁻¹ *
      ((|x.1| * Real.exp (-(4 * t)⁻¹ * x.1 ^ 2)) * Real.exp (-(4 * t)⁻¹ * x.2 ^ 2)) := by
    funext x
    rw [heat_eq_mul]
    ring
  rw [e]
  refine ⟨((yuk_integrable_abs_gauss hb).mul_prod (integrable_exp_neg_mul_sq hb)).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun s : ℝ => |s| * Real.exp (-(4 * t)⁻¹ * s ^ 2))
      (fun s : ℝ => Real.exp (-(4 * t)⁻¹ * s ^ 2)), yuk_integral_abs_gauss hb, integral_gaussian,
    inv_inv, div_inv_eq_mul]
  have h3 : Real.sqrt (Real.pi * (4 * t)) = 2 * Real.sqrt (Real.pi * t) := by
    rw [show Real.pi * (4 * t) = 2 ^ 2 * (Real.pi * t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h4 : 0 < Real.sqrt (Real.pi * t) := by positivity
  have h5 : Real.sqrt (Real.pi * t) ^ 2 = Real.pi * t := Real.sq_sqrt (by positivity)
  rw [h3, eq_div_iff h4.ne']
  field_simp
  linear_combination h5

/-- The first moment of the heat kernel in the second coordinate. -/
private lemma heat_moment_snd {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => heat t x * |x.2|) ∧
      ∫ x, heat t x * |x.2| = 2 * t / Real.sqrt (Real.pi * t) := by
  have h := heat_moment_fst ht
  have hs : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  have e : (fun x => heat t x * |x.2|) = (fun x => heat t x * |x.1|) ∘ Prod.swap := by
    funext x
    simp only [heat, Function.comp_apply, Prod.fst_swap, Prod.snd_swap,
      add_comm (x.1 ^ 2) (x.2 ^ 2)]
  rw [e]
  refine ⟨hs.integrable_comp_of_integrable h.1, ?_⟩
  rw [← h.2]
  exact hs.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
    (fun x => heat t x * |x.1|)

/-- The semigroup of a bounded function is differentiable, with a continuous derivative, and the
derivative is bounded in each coordinate direction. -/
private lemma heatOp_deriv {t : ℝ} (ht : 0 < t) {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hf : AEStronglyMeasurable f) (hB : ∀ x, |f x| ≤ B) (x₀ : ℝ × ℝ) :
    HasFDerivAt (heatOp t f) (∫ y, f y • fderiv ℝ (heat t) (x₀ - y)) x₀ ∧
      ContinuousAt (fun x => ∫ y, f y • fderiv ℝ (heat t) (x - y)) x₀ ∧
      |(∫ y, f y • fderiv ℝ (heat t) (x₀ - y)) (1, 0)| ≤ (Real.sqrt (Real.pi * t))⁻¹ * B ∧
      |(∫ y, f y • fderiv ℝ (heat t) (x₀ - y)) (0, 1)| ≤ (Real.sqrt (Real.pi * t))⁻¹ * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h2t : (0 : ℝ) < 2 * t := by positivity
  set bd : ℝ × ℝ → ℝ := fun y => B * (Real.exp (2 * t)⁻¹ / t) *
    (heat (2 * t) (x₀ - y) * |(x₀ - y).1| + heat (2 * t) (x₀ - y) * |(x₀ - y).2| +
      2 * heat (2 * t) (x₀ - y)) with hbd
  have bd_int : Integrable bd := by
    have h1 := (heat_moment_fst h2t).1.comp_sub_left x₀
    have h2 := (heat_moment_snd h2t).1.comp_sub_left x₀
    have h3 := ((heat_integrable h2t).comp_sub_left x₀).const_mul 2
    exact ((h1.add h2).add h3).const_mul _
  have hfd : ∀ (x y : ℝ × ℝ), fderiv ℝ (heat t) (x - y) = -(heat t (x - y) / (2 * t)) •
      ((x - y).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (x - y).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    fun x y => (heat_hasFDerivAt t (x - y)).fderiv
  have bd_le : ∀ x ∈ Metric.closedBall x₀ 1, ∀ y,
      ‖f y • fderiv ℝ (heat t) (x - y)‖ ≤ bd y := by
    intro x hx y
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hn : ∀ a b : ℝ, ‖a • ContinuousLinearMap.fst ℝ ℝ ℝ +
        b • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ |a| + |b| := by
      intro a b
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
    have hc : ∀ u v w : ℝ, |u - v| ≤ 1 → |u - w| ≤ |v - w| + 1 := by
      intro u v w h
      calc |u - w| = |(v - w) + (u - v)| := by ring_nf
        _ ≤ |v - w| + |u - v| := abs_add_le _ _
        _ ≤ |v - w| + 1 := by gcongr
    have h1 : |(x - y).1| ≤ |(x₀ - y).1| + 1 := hc _ _ _ ((norm_fst_le (x - x₀)).trans hx)
    have h2 : |(x - y).2| ≤ |(x₀ - y).2| + 1 := hc _ _ _ ((norm_snd_le (x - x₀)).trans hx)
    have hp := (heat_pos ht (x - y)).le
    have hq := (heat_pos h2t (x₀ - y)).le
    rw [hfd, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hp h2t.le),
      Real.norm_eq_abs]
    calc |f y| * (heat t (x - y) / (2 * t) * ‖(x - y).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (x - y).2 • ContinuousLinearMap.snd ℝ ℝ ℝ‖)
        ≤ B * (2 * Real.exp (2 * t)⁻¹ * heat (2 * t) (x₀ - y) / (2 * t) *
          ((|(x₀ - y).1| + 1) + (|(x₀ - y).2| + 1))) := by
          refine mul_le_mul (hB y) (mul_le_mul ?_ ((hn _ _).trans (add_le_add h1 h2))
            (norm_nonneg _) (by positivity)) (by positivity) hB0
          exact div_le_div_of_nonneg_right (heat_le_of_near ht hx y) h2t.le
      _ = bd y := by
          simp only [hbd]
          ring
  have hm : ∀ x : ℝ × ℝ, AEStronglyMeasurable fun y => f y • fderiv ℝ (heat t) (x - y) :=
    fun x => hf.smul ((heat_continuous_fderiv t).comp
      (by fun_prop : Continuous fun y => x - y)).aestronglyMeasurable
  have hint : Integrable fun y => f y • fderiv ℝ (heat t) (x₀ - y) :=
    bd_int.mono' (hm x₀) (Eventually.of_forall (bd_le x₀ (Metric.mem_closedBall_self zero_le_one)))
  have hcomp : ∀ v : ℝ × ℝ, ∀ a : ℝ × ℝ → ℝ, (∀ z, |v.1 * z.1 + v.2 * z.2| = a z) →
      Integrable (fun z => heat t z * a z) → ∫ z, heat t z * a z = 2 * t / Real.sqrt (Real.pi * t) →
      |(∫ y, f y • fderiv ℝ (heat t) (x₀ - y)) v| ≤ (Real.sqrt (Real.pi * t))⁻¹ * B := by
    intro v a ha hai haint
    rw [ContinuousLinearMap.integral_apply hint]
    have hle : ‖∫ y, (f y • fderiv ℝ (heat t) (x₀ - y)) v‖ ≤
        ∫ y, B / (2 * t) * (heat t (x₀ - y) * a (x₀ - y)) := by
      refine norm_integral_le_of_norm_le ((hai.comp_sub_left x₀).const_mul _)
        (Eventually.of_forall fun y => ?_)
      have hp := (heat_pos ht (x₀ - y)).le
      have e : (f y • fderiv ℝ (heat t) (x₀ - y)) v =
          f y * (-(heat t (x₀ - y) / (2 * t)) *
            (v.1 * (x₀ - y).1 + v.2 * (x₀ - y).2)) := by
        rw [hfd]
        simp only [smul_apply, add_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        ring
      rw [e, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hp h2t.le),
        ha]
      have ha0 : 0 ≤ a (x₀ - y) := ha (x₀ - y) ▸ abs_nonneg _
      calc |f y| * (heat t (x₀ - y) / (2 * t) * a (x₀ - y))
          ≤ B * (heat t (x₀ - y) / (2 * t) * a (x₀ - y)) :=
            mul_le_mul_of_nonneg_right (hB y) (mul_nonneg (div_nonneg hp h2t.le) ha0)
        _ = B / (2 * t) * (heat t (x₀ - y) * a (x₀ - y)) := by ring
    rw [integral_const_mul,
      integral_sub_left_eq_self (fun z => heat t z * a z) volume x₀, haint,
      Real.norm_eq_abs] at hle
    refine hle.trans_eq ?_
    have h4 : 0 < Real.sqrt (Real.pi * t) := by positivity
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume) (bound := bd)
      (s := Metric.closedBall x₀ 1) (F := fun x y => heat t (x - y) • f y)
      (F' := fun x y => f y • fderiv ℝ (heat t) (x - y))
      (Metric.closedBall_mem_nhds x₀ one_pos) ?_ ?_ (hm x₀) ?_ bd_int ?_
    · refine Eventually.of_forall fun x => ?_
      exact ((heat_continuous t).comp (by fun_prop : Continuous fun y => x - y)
        ).aestronglyMeasurable.smul hf
    · exact ((heat_integrable ht).comp_sub_left x₀).mul_bdd hf
        (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hB y))
    · exact Eventually.of_forall fun y x hx => bd_le x hx y
    · refine Eventually.of_forall fun y x _ => ?_
      have h := ((heat_hasFDerivAt t (x - y)).comp x
        ((hasFDerivAt_id x).sub_const y)).mul_const (f y)
      rw [ContinuousLinearMap.comp_id, ← (heat_hasFDerivAt t (x - y)).fderiv] at h
      exact h
  · refine continuousAt_of_dominated (bound := bd) (Eventually.of_forall hm) ?_ bd_int ?_
    · filter_upwards [Metric.closedBall_mem_nhds x₀ one_pos] with x hx
      exact Eventually.of_forall (bd_le x hx)
    · refine Eventually.of_forall fun y => ?_
      exact (((heat_continuous_fderiv t).comp (by fun_prop : Continuous fun x => x - y)
        ).const_smul (f y)).continuousAt
  · refine hcomp (1, 0) (fun z => |z.1|) (fun z => by simp) (heat_moment_fst ht).1
      (heat_moment_fst ht).2
  · refine hcomp (0, 1) (fun z => |z.2|) (fun z => by simp) (heat_moment_snd ht).1
      (heat_moment_snd ht).2

/-! ### The integral in time -/

/-- The majorant in time of the bounds for the inverse of `1 - Δ` has integral one. -/
private lemma yuk_majorant :
    IntegrableOn (fun t => Real.exp (-t) * (Real.sqrt (Real.pi * t))⁻¹) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (Real.sqrt (Real.pi * t))⁻¹ = 1 := by
  have e : Set.EqOn (fun t => Real.exp (-t) * (Real.sqrt (Real.pi * t))⁻¹)
      (fun t => (Real.sqrt Real.pi)⁻¹ * (Real.exp (-t) * t ^ ((1 / 2 : ℝ) - 1)))
      (Set.Ioi 0) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have h1 : t ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt t)⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg ht0.le,
        ← Real.sqrt_eq_rpow]
    simp only [h1, Real.sqrt_mul Real.pi_pos.le, mul_inv]
    ring
  refine ⟨?_, ?_⟩
  · exact IntegrableOn.congr_fun ((Real.GammaIntegral_convergent (s := 1 / 2)
      (by norm_num)).const_mul (Real.sqrt Real.pi)⁻¹) e.symm measurableSet_Ioi
  · have h : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      ← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2), Real.Gamma_one_half_eq,
      inv_mul_cancel₀ h.ne']

/-- The bound in time of the integrand of the inverse of `1 - Δ` on `L²`. -/
private lemma yuk_integrand_le {f : ℝ × ℝ → ℝ} (h : MemLp f 2) (x : ℝ × ℝ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), ‖Real.exp (-t) * heatOp t f x‖ ≤
      Real.exp (-t) * (Real.sqrt (Real.pi * t))⁻¹ * Real.sqrt (∫ y, f y ^ 2) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (heatOp_le_L2 ht h x) (Real.exp_pos _).le

/-- Measurability in time of the integrand of the inverse of `1 - Δ`. -/
private lemma yuk_integrand_aesm {f : ℝ × ℝ → ℝ} (h : AEStronglyMeasurable f) (x : ℝ × ℝ)
    (μ : Measure ℝ) : AEStronglyMeasurable (fun t => Real.exp (-t) * heatOp t f x) μ :=
  (by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).aestronglyMeasurable.mul
    (heatOp_aesm μ measurable_id measurable_const h)

/-- The inverse of `1 - Δ` maps `L²` to bounded continuous functions. -/
theorem yuk_bounded {f : ℝ × ℝ → ℝ} (h : MemLp f 2) :
    Continuous (yuk f) ∧ ∀ x, |yuk f x| ≤ Real.sqrt (∫ y, f y ^ 2) := by
  have maj := yuk_majorant.1.mul_const (Real.sqrt (∫ y, f y ^ 2))
  constructor
  · refine continuous_of_dominated (fun x => yuk_integrand_aesm h.aestronglyMeasurable x _)
      (yuk_integrand_le h) maj ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact continuous_const.mul (heatOp_continuous ht h)
  · intro x
    have h1 := norm_integral_le_of_norm_le maj (yuk_integrand_le h x)
    rw [integral_mul_const, yuk_majorant.2, one_mul] at h1
    exact h1

/-- The inverse of `1 - Δ` maps bounded functions to `C¹` functions with bounded gradient. -/
theorem yuk_C1 {f : ℝ × ℝ → ℝ} {B : ℝ} (h : AEStronglyMeasurable f) (hB : ∀ x, |f x| ≤ B) :
    ContDiff ℝ 1 (yuk f) ∧ ∀ x, |pd (1, 0) (yuk f) x| ≤ B ∧ |pd (0, 1) (yuk f) x| ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set D : ℝ → ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) :=
    fun t x => ∫ y, f y • fderiv ℝ (heat t) (x - y) with hD
  set μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ)) with hμ
  have hae : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have Dm : ∀ x, AEStronglyMeasurable (fun t => D t x) μ := by
    intro x
    have hfd : ∀ (t : ℝ) (z : ℝ × ℝ), fderiv ℝ (heat t) z = -(heat t z / (2 * t)) •
        (z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      fun t z => (heat_hasFDerivAt t z).fderiv
    have hm : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) =>
        f p.2 • fderiv ℝ (heat p.1) (x - p.2)) (μ.prod volume) := by
      simp only [hfd]
      have h1 : Measurable fun p : ℝ × (ℝ × ℝ) => -(heat p.1 (x - p.2) / (2 * p.1)) :=
        ((heat_measurable_comp measurable_fst (measurable_const.sub measurable_snd)).div
          (measurable_fst.const_mul 2)).neg
      have h2 : Measurable fun p : ℝ × (ℝ × ℝ) => (x - p.2).1 := by fun_prop
      have h3 : Measurable fun p : ℝ × (ℝ × ℝ) => (x - p.2).2 := by fun_prop
      exact h.comp_snd.smul (h1.aestronglyMeasurable.smul
        ((h2.aestronglyMeasurable.smul_const _).add (h3.aestronglyMeasurable.smul_const _)))
    exact hm.integral_prod_right'
  have maj : Integrable (fun t => Real.exp (-t) * (Real.sqrt (Real.pi * t))⁻¹ * (2 * B)) μ :=
    yuk_majorant.1.mul_const _
  have Dle : ∀ᵐ t ∂μ, ∀ x, ‖Real.exp (-t) • D t x‖ ≤
      Real.exp (-t) * (Real.sqrt (Real.pi * t))⁻¹ * (2 * B) := by
    filter_upwards [hae] with t ht x
    have h1 := heatOp_deriv ht h hB x
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((yuk_norm_clm_le _).trans ?_) (Real.exp_pos _).le
    exact (add_le_add h1.2.2.1 h1.2.2.2).trans_eq (by ring)
  have D'm : ∀ x, AEStronglyMeasurable (fun t => Real.exp (-t) • D t x) μ := fun x =>
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).aestronglyMeasurable.smul (Dm x)
  have D'int : ∀ x, Integrable (fun t => Real.exp (-t) • D t x) μ := fun x =>
    maj.mono' (D'm x) (Dle.mono fun t ht => ht x)
  have hder : ∀ x, HasFDerivAt (yuk f) (∫ t, Real.exp (-t) • D t x ∂μ) x := by
    intro x₀
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ)
      (s := Set.univ) (F := fun x t => Real.exp (-t) * heatOp t f x)
      (F' := fun x t => Real.exp (-t) • D t x) univ_mem
      (Eventually.of_forall fun x => yuk_integrand_aesm h x _) ?_ (D'm x₀)
      (bound := fun t => Real.exp (-t) * (Real.sqrt (Real.pi * t))⁻¹ * (2 * B)) ?_ maj ?_
    · have e1 : Integrable (fun t => Real.exp (-t) * B) μ := by
        have h0 := (exp_neg_integrableOn_Ioi 0 one_pos).mul_const B
        simpa only [neg_one_mul] using h0
      refine e1.mono' (yuk_integrand_aesm h x₀ _) ?_
      filter_upwards [hae] with t ht
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (heatOp_le_bound ht hB x₀) (Real.exp_pos _).le
    · exact Dle.mono fun t ht x _ => ht x
    · filter_upwards [hae] with t ht x _
      exact (heatOp_deriv ht h hB x).1.const_mul _
  have hcont : Continuous fun x => ∫ t, Real.exp (-t) • D t x ∂μ := by
    refine continuous_of_dominated (F := fun x t => Real.exp (-t) • D t x) D'm
      (fun x => Dle.mono fun t ht => ht x) maj ?_
    filter_upwards [hae] with t ht
    have hD' : Continuous (D t) :=
      continuous_iff_continuousAt.2 fun x => (heatOp_deriv ht h hB x).2.1
    exact hD'.const_smul (Real.exp (-t))
  refine ⟨contDiff_one_iff_fderiv.2 ⟨fun x => (hder x).differentiableAt, ?_⟩, fun x => ?_⟩
  · have e : fderiv ℝ (yuk f) = fun x => ∫ t, Real.exp (-t) • D t x ∂μ :=
      funext fun x => (hder x).fderiv
    rw [e]
    exact hcont
  · have hv : ∀ v : ℝ × ℝ, (∀ t, 0 < t → |D t x v| ≤ (Real.sqrt (Real.pi * t))⁻¹ * B) →
        |pd v (yuk f) x| ≤ B := by
      intro v hv
      rw [pd, (hder x).fderiv, ContinuousLinearMap.integral_apply (D'int x)]
      have hle : ‖∫ t, (Real.exp (-t) • D t x) v ∂μ‖ ≤
          ∫ t, Real.exp (-t) * (Real.sqrt (Real.pi * t))⁻¹ * B ∂μ := by
        refine norm_integral_le_of_norm_le (yuk_majorant.1.mul_const B) ?_
        filter_upwards [hae] with t ht
        rw [smul_apply, norm_smul,
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hv t ht) (Real.exp_pos _).le
      rw [integral_mul_const, hμ, yuk_majorant.2, one_mul, Real.norm_eq_abs] at hle
      exact hle
    exact ⟨hv _ fun t ht => (heatOp_deriv ht h hB x).2.2.1,
      hv _ fun t ht => (heatOp_deriv ht h hB x).2.2.2⟩

/-! ### Symmetry -/

/-- Absolute convergence of the double integral of the heat kernel against an `L²` function and an
integrable function. -/
private lemma heat_integrable_pair {t : ℝ} (ht : 0 < t) {f ψ : ℝ × ℝ → ℝ} (hf : MemLp f 2)
    (hψ : Integrable ψ) :
    Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => heat t (p.1 - p.2) * (f p.1 * ψ p.2))
      (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      heat t (p.1 - p.2) * (f p.1 * ψ p.2)) (volume.prod volume) :=
    (heat_measurable_comp measurable_const
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_fst.mul hψ.aestronglyMeasurable.comp_snd)
  rw [integrable_prod_iff' hm]
  have hslice : ∀ y, Integrable (fun x => heat t (x - y) * (f x * ψ y)) := by
    intro y
    have h1 := ((heat_memLp ht y).integrable_mul hf).mul_const (ψ y)
    refine h1.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, heat_comm t y x]
    ring
  refine ⟨Eventually.of_forall hslice, ?_⟩
  refine Integrable.mono' (hψ.norm.const_mul
    ((Real.sqrt (Real.pi * t))⁻¹ * Real.sqrt (∫ y, f y ^ 2)))
    (AEStronglyMeasurable.prod_swap hm.norm).integral_prod_right'
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have e : (fun x => ‖heat t (x - y) * (f x * ψ y)‖) =
      fun x => heat t (y - x) * |f x| * ‖ψ y‖ := by
    funext x
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (heat_pos ht _).le, heat_comm, Real.norm_eq_abs,
      mul_assoc]
  rw [e, integral_mul_const]
  exact mul_le_mul_of_nonneg_right (heat_integral_mul_le ht y hf) (norm_nonneg _)

/-- The semigroup is symmetric. -/
private lemma heatOp_adjoint {t : ℝ} (ht : 0 < t) {f ψ : ℝ × ℝ → ℝ} (hf : MemLp f 2)
    (hψ : Integrable ψ) : ∫ x, heatOp t f x * ψ x = ∫ x, f x * heatOp t ψ x := by
  have hswap : Integrable (Function.uncurry fun x y => heat t (x - y) * (f y * ψ x))
      (volume.prod volume) := by
    refine (heat_integrable_pair ht hf hψ).swap.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, Function.uncurry,
      heat_comm t p.2 p.1]
  calc ∫ x, heatOp t f x * ψ x = ∫ x, ∫ y, heat t (x - y) * (f y * ψ x) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [heatOp, smul_eq_mul, ← integral_mul_const, mul_assoc]
    _ = ∫ y, ∫ x, heat t (x - y) * (f y * ψ x) := integral_integral_swap hswap
    _ = ∫ y, f y * heatOp t ψ y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [heatOp, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [heat_comm t x y]
        ring

/-- The inverse of `1 - Δ` is symmetric. -/
theorem yuk_adjoint {f ψ : ℝ × ℝ → ℝ} (h : MemLp f 2) (hψ : IsTest ψ) :
    ∫ x, yuk f x * ψ x = ∫ x, f x * yuk ψ x := by
  have hψc : Continuous ψ := hψ.1.continuous
  have hψi : Integrable ψ := hψc.integrable_of_hasCompactSupport hψ.2
  have hψ2 : MemLp ψ 2 := hψc.memLp_of_hasCompactSupport hψ.2
  set μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ)) with hμ
  have hae : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hexp : Continuous fun p : (ℝ × ℝ) × ℝ => Real.exp (-p.2) := by fun_prop
  have maj := yuk_majorant.1
  have hL : Integrable (Function.uncurry fun x t => Real.exp (-t) * heatOp t f x * ψ x)
      (volume.prod μ) := by
    have hm : AEStronglyMeasurable
        (Function.uncurry fun x t => Real.exp (-t) * heatOp t f x * ψ x) (volume.prod μ) :=
      (hexp.aestronglyMeasurable.mul
        (heatOp_aesm _ measurable_snd measurable_fst h.aestronglyMeasurable)).mul
          hψ2.aestronglyMeasurable.comp_fst
    refine (hψi.norm.mul_prod (maj.mul_const (Real.sqrt (∫ y, f y ^ 2)))).mono' hm ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae] with p hp
    obtain ⟨x, t⟩ := p
    simp only [Function.uncurry_apply_pair, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (heatOp_le_L2 hp h x) (Real.exp_pos (-t)).le) (norm_nonneg (ψ x))).trans_eq ?_
    ring
  have hR : Integrable (Function.uncurry fun x t => f x * (Real.exp (-t) * heatOp t ψ x))
      (volume.prod μ) := by
    have hm : AEStronglyMeasurable
        (Function.uncurry fun x t => f x * (Real.exp (-t) * heatOp t ψ x)) (volume.prod μ) :=
      h.aestronglyMeasurable.comp_fst.mul (hexp.aestronglyMeasurable.mul
        (heatOp_aesm _ measurable_snd measurable_fst hψ2.aestronglyMeasurable))
    rw [integrable_prod_iff' hm]
    have hslice : ∀ᵐ t ∂μ, Integrable (fun x => f x * (Real.exp (-t) * heatOp t ψ x)) := by
      filter_upwards [hae] with t ht
      have h1 := (heat_integrable_pair ht h hψi).integral_prod_left
      refine (h1.const_mul (Real.exp (-t))).congr (Eventually.of_forall fun x => ?_)
      have e : ∫ y, heat t (x - y) * (f x * ψ y) = f x * heatOp t ψ x := by
        simp only [heatOp, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        ring
      simp only [e]
      ring
    refine ⟨hslice, ?_⟩
    refine Integrable.mono' (maj.mul_const (Real.sqrt (∫ y, f y ^ 2) * ∫ y, |ψ y|))
      (AEStronglyMeasurable.prod_swap hm.norm).integral_prod_right' ?_
    filter_upwards [hae, hslice] with t ht hs
    simp only [Function.uncurry_apply_pair]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hfa : MemLp (fun x => |f x|) 2 := h.abs
    have hψa : Integrable fun x => |ψ x| := hψi.abs
    have hQ : Integrable (fun x => |f x| * heatOp t (fun y => |ψ y|) x) := by
      refine (heat_integrable_pair ht hfa hψa).integral_prod_left.congr
        (Eventually.of_forall fun x => ?_)
      simp only [heatOp, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      ring
    have h1 : ∫ x, ‖f x * (Real.exp (-t) * heatOp t ψ x)‖ ≤
        Real.exp (-t) * ∫ x, |f x| * heatOp t (fun y => |ψ y|) x := by
      rw [← integral_const_mul]
      refine integral_mono hs.norm (hQ.const_mul _) fun x => ?_
      have h2 : |heatOp t ψ x| ≤ heatOp t (fun y => |ψ y|) x := by
        refine (heatOp_abs_le ht ψ x).trans_eq ?_
        simp only [heatOp, smul_eq_mul]
      simp only [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        (Real.exp_pos _).le
    have h3 : ∫ x, |f x| * heatOp t (fun y => |ψ y|) x ≤
        (Real.sqrt (Real.pi * t))⁻¹ * (Real.sqrt (∫ y, f y ^ 2) * ∫ y, |ψ y|) := by
      have h4 : ∀ x, |heatOp t (fun y => |f y|) x| ≤
          (Real.sqrt (Real.pi * t))⁻¹ * Real.sqrt (∫ y, f y ^ 2) := by
        intro x
        have := heatOp_le_L2 ht hfa x
        simpa only [sq_abs] using this
      rw [← heatOp_adjoint ht hfa hψa, ← mul_assoc, ← integral_const_mul]
      have h5 : Integrable (fun x => heatOp t (fun y => |f y|) x * |ψ x|) :=
        hψa.bdd_mul (heatOp_aesm _ measurable_const measurable_id hfa.aestronglyMeasurable)
          (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (h4 x))
      refine integral_mono h5 (hψa.const_mul _) fun x => ?_
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h4 x)) (abs_nonneg _)
    calc _ ≤ _ := h1
      _ ≤ Real.exp (-t) *
            ((Real.sqrt (Real.pi * t))⁻¹ * (Real.sqrt (∫ y, f y ^ 2) * ∫ y, |ψ y|)) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = _ := by ring
  calc ∫ x, yuk f x * ψ x = ∫ x, ∫ t, Real.exp (-t) * heatOp t f x * ψ x ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [yuk, hμ, integral_mul_const]
    _ = ∫ t, ∫ x, Real.exp (-t) * heatOp t f x * ψ x ∂volume ∂μ := integral_integral_swap hL
    _ = ∫ t, ∫ x, f x * (Real.exp (-t) * heatOp t ψ x) ∂volume ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with t ht
        have e1 : ∫ x, Real.exp (-t) * heatOp t f x * ψ x =
            Real.exp (-t) * ∫ x, heatOp t f x * ψ x := by
          simp only [← integral_const_mul, mul_assoc]
        have e2 : ∫ x, f x * (Real.exp (-t) * heatOp t ψ x) =
            Real.exp (-t) * ∫ x, f x * heatOp t ψ x := by
          simp only [← integral_const_mul, mul_left_comm]
        rw [e1, e2, heatOp_adjoint ht h hψi]
    _ = ∫ x, ∫ t, f x * (Real.exp (-t) * heatOp t ψ x) ∂μ := (integral_integral_swap hR).symm
    _ = ∫ x, f x * yuk ψ x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [yuk, hμ, integral_const_mul]

/-! ### Positivity -/

/-- The kernel of the inverse of `1 - Δ` is positive. -/
theorem yuk_pos {f : ℝ × ℝ → ℝ} (h : MemLp f 2) (hc : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    (hne : f ≠ 0) (x : ℝ × ℝ) : 0 < yuk f x := by
  obtain ⟨y₀, hy₀⟩ : ∃ y, f y ≠ 0 := Function.ne_iff.1 hne
  have hpos : ∀ t : ℝ, 0 < t → 0 < heatOp t f x := by
    intro t ht
    have hi : Integrable fun y => heat t (x - y) * f y :=
      (heat_memLp ht x).integrable_mul h
    have hcont : Continuous fun y => heat t (x - y) * f y :=
      ((heat_continuous t).comp (by fun_prop : Continuous fun y => x - y)).mul hc
    exact integral_pos_of_integrable_nonneg_ne_zero (x := y₀) hcont hi
      (fun y => mul_nonneg (heat_pos ht _).le (h0 y))
      (mul_ne_zero (heat_pos ht _).ne' hy₀)
  have hint : IntegrableOn (fun t => Real.exp (-t) * heatOp t f x) (Set.Ioi 0) :=
    (yuk_majorant.1.mul_const (Real.sqrt (∫ y, f y ^ 2))).mono'
      (yuk_integrand_aesm h.aestronglyMeasurable x _) (yuk_integrand_le h x)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun t => Real.exp (-t) * heatOp t f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (mul_pos (Real.exp_pos _) (hpos t ht)).le
  refine (setIntegral_pos_iff_support_of_nonneg_ae hnn hint).2 ?_
  have hsub : Set.Ioi (0 : ℝ) ⊆
      Function.support (fun t => Real.exp (-t) * heatOp t f x) ∩ Set.Ioi 0 :=
    fun t ht => ⟨(mul_pos (Real.exp_pos _) (hpos t ht)).ne', ht⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  simp

end AndersonEdge
