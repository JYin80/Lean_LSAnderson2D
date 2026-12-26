module

public import Anderson2D.Grid.Space
public import Anderson2D.Sampling.OUMehler
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The Gaussian semigroup along rotations

The semigroup of §46.1 [sub:exposure-1] on bounded functions, its representation by rotations of one
pair, and the derivative bounds in the proof of (46.6) [eq:P40].
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid Anderson2D.Sampling
open scoped ContDiff

noncomputable section

namespace AndersonEdge.Exposure

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `P_t f(X) = E f(e^{-t} X + √(1 - e^{-2t}) W)` (§46.1). -/
def semi (t : ℝ) (f : (S → ℝ) → ℝ) : (S → ℝ) → ℝ := ouSemigroup 1 t f

/-- `X_θ = X cos θ + U sin θ` (§46.2). -/
def rotPt (p : (S → ℝ) × (S → ℝ)) (θ : ℝ) : S → ℝ := fun i =>
  p.1 i * Real.cos θ + p.2 i * Real.sin θ

/-! ### Functions of exponential growth -/

/-- Measurable functions on `ℝ^ι` with at most exponential growth. -/
def Semigroup_Grow {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) : Prop :=
  Measurable f ∧ ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ z, |f z| ≤ C * Real.exp (K * ∑ i, |z i|)

private theorem semi_isProb {ι : Type*} [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

attribute [local instance] semi_isProb

section Gauss

open ProbabilityTheory

variable {ι : Type*} [Fintype ι]

private theorem semi_exp_integrable (K : ℝ) :
    Integrable (fun z : ι → ℝ => Real.exp (K * ∑ i, |z i|)) (stdGauss ι) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (K * |x|)) (gaussianReal 0 1) := by
    refine Integrable.mono' ((integrable_exp_mul_gaussianReal K).add
      (integrable_exp_mul_gaussianReal (-K))) (by fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [h, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  have h2 : (fun z : ι → ℝ => Real.exp (K * ∑ i, |z i|)) =
      fun z => ∏ i, Real.exp (K * |z i|) := by
    funext z; rw [Finset.mul_sum, Real.exp_sum]
  rw [h2]
  exact Integrable.fintype_prod (f := fun _ x => Real.exp (K * |x|)) fun _ => h1

private theorem semi_grow_integrable {f : (ι → ℝ) → ℝ} (hf : Semigroup_Grow f) :
    Integrable f (stdGauss ι) := by
  obtain ⟨hm, C, K, _, _, h⟩ := hf
  exact Integrable.mono' ((semi_exp_integrable K).const_mul C) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h z)

private theorem semi_grow_bounded {f : (ι → ℝ) → ℝ} (hm : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : Semigroup_Grow f :=
  ⟨hm, max B 0, 0, le_max_right _ _, le_rfl, fun z => by
    rw [zero_mul, Real.exp_zero, mul_one]; exact (hB z).trans (le_max_left _ _)⟩

private theorem semi_grow_coord (k : ι) : Semigroup_Grow fun z : ι → ℝ => z k := by
  refine ⟨measurable_pi_apply k, 1, 1, zero_le_one, zero_le_one, fun z => ?_⟩
  rw [one_mul, one_mul]
  have h1 : |z k| ≤ ∑ i, |z i| :=
    Finset.single_le_sum (fun i _ => abs_nonneg (z i)) (Finset.mem_univ k)
  exact h1.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

private theorem semi_grow_add {f g : (ι → ℝ) → ℝ} (hf : Semigroup_Grow f) (hg : Semigroup_Grow g) :
    Semigroup_Grow fun z => f z + g z := by
  obtain ⟨hm, C, K, hC, hK, h⟩ := hf
  obtain ⟨hm', C', K', hC', hK', h'⟩ := hg
  refine ⟨hm.add hm', C + C', max K K', add_nonneg hC hC', hK.trans (le_max_left _ _),
    fun z => ?_⟩
  have hs : 0 ≤ ∑ i, |z i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ((h z).trans ?_) ((h' z).trans ?_)
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)) hC
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)) hC'

private theorem semi_grow_mul {f g : (ι → ℝ) → ℝ} (hf : Semigroup_Grow f) (hg : Semigroup_Grow g) :
    Semigroup_Grow fun z => f z * g z := by
  obtain ⟨hm, C, K, hC, hK, h⟩ := hf
  obtain ⟨hm', C', K', hC', hK', h'⟩ := hg
  refine ⟨hm.mul hm', C * C', K + K', mul_nonneg hC hC', add_nonneg hK hK', fun z => ?_⟩
  rw [abs_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h z) (h' z) (abs_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)

private theorem semi_grow_sq {f : (ι → ℝ) → ℝ} (hf : Semigroup_Grow f) :
    Semigroup_Grow fun z => f z ^ 2 := by
  simpa only [sq] using semi_grow_mul hf hf

private theorem semi_sum_affine (a b : ℝ) (x w : ι → ℝ) :
    ∑ i, |(a • x + b • w) i| ≤ (|a| * ∑ i, |x i|) + |b| * ∑ i, |w i| := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← abs_mul]
  exact abs_add_le _ _

private theorem semi_affine_bound {f : (ι → ℝ) → ℝ} {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (h : ∀ z, |f z| ≤ C * Real.exp (K * ∑ i, |z i|)) (a b : ℝ) (x w : ι → ℝ) :
    |f (a • x + b • w)| ≤
      C * Real.exp (K * |a| * ∑ i, |x i|) * Real.exp (K * |b| * ∑ i, |w i|) := by
  refine (h _).trans ?_
  rw [mul_assoc C, ← Real.exp_add, mul_assoc K, mul_assoc K, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (semi_sum_affine a b x w) hK)) hC

private theorem semi_grow_affine {f : (ι → ℝ) → ℝ} (hf : Semigroup_Grow f) (a b : ℝ)
    (x : ι → ℝ) : Semigroup_Grow fun w => f (a • x + b • w) := by
  obtain ⟨hm, C, K, hC, hK, h⟩ := hf
  refine ⟨hm.comp (by fun_prop), C * Real.exp (K * |a| * ∑ i, |x i|), K * |b|,
    mul_nonneg hC (Real.exp_pos _).le, mul_nonneg hK (abs_nonneg _),
    fun w => semi_affine_bound hC hK h a b x w⟩

private theorem semi_pair_integrable {F : (ι → ℝ) × (ι → ℝ) → ℝ} (hF : Measurable F) {C K L : ℝ}
    (h : ∀ p, |F p| ≤ C * Real.exp (K * ∑ i, |p.1 i|) * Real.exp (L * ∑ i, |p.2 i|)) :
    Integrable F ((stdGauss ι).prod (stdGauss ι)) :=
  Integrable.mono' (((semi_exp_integrable K).const_mul C).mul_prod (semi_exp_integrable L))
    hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact h p)

private theorem semi_comb_integrable {f : (ι → ℝ) → ℝ} (hf : Semigroup_Grow f) (a b : ℝ) :
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f (a • p.1 + b • p.2))
      ((stdGauss ι).prod (stdGauss ι)) := by
  obtain ⟨hm, C, K, hC, hK, h⟩ := hf
  exact semi_pair_integrable (hm.comp (by fun_prop))
    fun p => semi_affine_bound hC hK h a b p.1 p.2

/-! ### Invariance of the Gaussian pair -/

private theorem semi_mp_pair (θ : ℝ) :
    MeasurePreserving (fun p : (ι → ℝ) × (ι → ℝ) =>
      (Real.cos θ • p.1 + Real.sin θ • p.2, -Real.sin θ • p.1 + Real.cos θ • p.2))
      ((stdGauss ι).prod (stdGauss ι)) ((stdGauss ι).prod (stdGauss ι)) := by
  have h1 : MeasurePreserving (ContinuousLinearMap.rotation (E := ℝ) θ)
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨(ContinuousLinearMap.rotation (E := ℝ) θ).continuous.measurable,
      IsGaussian.map_rotation_eq_self (by simp) θ⟩
  have h2 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1)
  have h3 := measurePreserving_pi (fun _ : ι => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ : ι => (gaussianReal 0 1).prod (gaussianReal 0 1)) (fun _ => h1)
  exact h2.comp (h3.comp (h2.symm _))

private theorem semi_mp_neg :
    MeasurePreserving (fun x : ι → ℝ => -x) (stdGauss ι) (stdGauss ι) := by
  have h : MeasurePreserving (fun y : ℝ => -y) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  exact measurePreserving_pi (fun _ : ι => gaussianReal 0 1) (fun _ : ι => gaussianReal 0 1)
    (fun _ => h)

private theorem semi_int_comb {f : (ι → ℝ) → ℝ} (hf : Measurable f) (θ : ℝ) :
    ∫ p, f (Real.cos θ • p.1 + Real.sin θ • p.2) ∂(stdGauss ι).prod (stdGauss ι) =
      ∫ x, f x ∂stdGauss ι := by
  have h := semi_mp_pair (ι := ι) θ
  have h2 : ∫ q, f q.1 ∂(stdGauss ι).prod (stdGauss ι) = ∫ x, f x ∂stdGauss ι := by
    rw [integral_fun_fst]; simp
  rw [← h2]
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable
    (hf.comp measurable_fst).aestronglyMeasurable).symm

private theorem semi_exp_angle {t : ℝ} (ht : 0 ≤ t) :
    ∃ θ : ℝ, θ = Real.arccos (Real.exp (-t)) ∧ Real.cos θ = Real.exp (-t) ∧
      Real.sin θ = √(1 - Real.exp (-(2 * t))) := by
  refine ⟨_, rfl, Real.cos_arccos (by linarith [Real.exp_pos (-t)])
    (Real.exp_le_one_iff.2 (by linarith)), ?_⟩
  rw [Real.sin_arccos, sq, ← Real.exp_add]
  ring_nf

end Gauss

/-! ### The semigroup on functions of exponential growth -/

section Semi

open ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem semi_eq {f : (ι → ℝ) → ℝ} (hf : Measurable f) (t : ℝ) (x : ι → ℝ) :
    semi t f x =
      ∫ w, f (Real.exp (-t) • x + √(1 - Real.exp (-(2 * t))) • w) ∂stdGauss ι := by
  set σ := √(1 - Real.exp (-(2 * t))) with hσ
  have hmul : Measurable fun (w : ι → ℝ) (i : ι) => σ * w i :=
    measurable_pi_iff.2 fun i => measurable_const.mul (measurable_pi_apply i)
  have hmap : (stdGauss ι).map (fun w i => σ * w i) = Measure.pi fun _ : ι =>
      gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-(2 * t))) / 1)) := by
    have h1 : (gaussianReal 0 1).map (fun y => σ * y) =
        gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-(2 * t))) / 1)) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one, div_one]
      congr 1
      apply NNReal.eq
      change σ ^ 2 = _
      rw [hσ, Real.sq_sqrt', Real.coe_toNNReal']
    unfold stdGauss
    rw [Measure.pi_map_pi (f := fun _ y => σ * y) (fun _ => by fun_prop)]
    simp_rw [h1]
  unfold semi ouSemigroup
  rw [← hmap]
  exact integral_map hmul.aemeasurable (hf.comp (by fun_prop)).aestronglyMeasurable

private theorem semi_zero {f : (ι → ℝ) → ℝ} (hf : Measurable f) : semi 0 f = f := by
  funext x
  rw [semi_eq hf]
  simp

private theorem semi_measurable {f : (ι → ℝ) → ℝ} (hf : Measurable f) (t : ℝ) :
    Measurable (semi t f) := by
  have h : semi t f = fun x =>
      ∫ w, f (Real.exp (-t) • x + √(1 - Real.exp (-(2 * t))) • w) ∂stdGauss ι :=
    funext (semi_eq hf t)
  rw [h]
  have h2 : StronglyMeasurable (Function.uncurry fun x w : ι → ℝ =>
      f (Real.exp (-t) • x + √(1 - Real.exp (-(2 * t))) • w)) :=
    (hf.comp (by fun_prop)).stronglyMeasurable
  exact h2.integral_prod_right.measurable

private theorem semi_grow {f : (ι → ℝ) → ℝ} (hf : Semigroup_Grow f) (t : ℝ) :
    Semigroup_Grow (semi t f) := by
  have hm := hf.1
  obtain ⟨_, C, K, hC, hK, h⟩ := hf
  refine ⟨semi_measurable hm t,
    C * ∫ w : ι → ℝ, Real.exp (K * |√(1 - Real.exp (-(2 * t)))| * ∑ i, |w i|) ∂stdGauss ι,
    K * |Real.exp (-t)|, mul_nonneg hC (integral_nonneg fun _ => (Real.exp_pos _).le),
    mul_nonneg hK (abs_nonneg _), fun x => ?_⟩
  rw [semi_eq hm, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((semi_exp_integrable (K * |√(1 - Real.exp (-(2 * t)))|)).const_mul
      (C * Real.exp (K * |Real.exp (-t)| * ∑ i, |x i|)))
    (Filter.Eventually.of_forall fun w => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    exact semi_affine_bound hC hK h _ _ x w
  · rw [integral_const_mul]; ring

private theorem semi_integral {f : (ι → ℝ) → ℝ} (hf : Semigroup_Grow f) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, semi t f x ∂stdGauss ι = ∫ x, f x ∂stdGauss ι := by
  obtain ⟨θ, -, hc, hs⟩ := semi_exp_angle ht
  rw [← semi_int_comb hf.1 θ, integral_prod _ (semi_comb_integrable hf _ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change semi t f x = ∫ y, f (Real.cos θ • x + Real.sin θ • y) ∂stdGauss ι
  rw [hc, hs]
  exact semi_eq hf.1 t x

private theorem semi_comp {f : (ι → ℝ) → ℝ} (hf : Semigroup_Grow f) {t t' : ℝ} (ht : 0 ≤ t)
    (ht' : 0 ≤ t') : semi t (semi t' f) = semi (t + t') f := by
  rcases ht.eq_or_lt with rfl | htpos
  · rw [semi_zero (semi_measurable hf.1 _), zero_add]
  funext x
  set a := Real.exp (-t) with ha
  set a' := Real.exp (-t') with ha'
  set σ := √(1 - Real.exp (-(2 * t))) with hσ
  set σ' := √(1 - Real.exp (-(2 * t'))) with hσ'
  set k := √(1 - Real.exp (-(2 * (t + t')))) with hk
  have hpos : 0 < 1 - Real.exp (-(2 * (t + t'))) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hk0 : 0 < k := Real.sqrt_pos.2 hpos
  have hsq : σ ^ 2 = 1 - a ^ 2 := by
    rw [hσ, Real.sq_sqrt, ha, sq, ← Real.exp_add]
    · ring_nf
    · rw [sub_nonneg, Real.exp_le_one_iff]; linarith
  have hsq' : σ' ^ 2 = 1 - a' ^ 2 := by
    rw [hσ', Real.sq_sqrt, ha', sq, ← Real.exp_add]
    · ring_nf
    · rw [sub_nonneg, Real.exp_le_one_iff]; linarith
  have hksq : k ^ 2 = 1 - (a * a') ^ 2 := by
    rw [hk, Real.sq_sqrt hpos.le, ha, ha', ← Real.exp_add, sq, ← Real.exp_add]
    ring_nf
  have haa : Real.exp (-(t + t')) = a * a' := by
    rw [ha, ha', ← Real.exp_add]; ring_nf
  set α := a' * σ / k with hα
  set β := σ' / k with hβ
  have h1 : α ^ 2 + β ^ 2 = 1 := by
    rw [hα, hβ, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hk0.ne'),
      mul_pow, hsq, hsq', hksq]
    ring
  have hα0 : 0 ≤ α := div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) hk0.le
  have hβ0 : 0 ≤ β := div_nonneg (Real.sqrt_nonneg _) hk0.le
  have hα1 : α ≤ 1 := by nlinarith [sq_nonneg β]
  have hcos : Real.cos (Real.arccos α) = α := Real.cos_arccos (by linarith) hα1
  have hsin : Real.sin (Real.arccos α) = β := by
    rw [Real.sin_arccos, show 1 - α ^ 2 = β ^ 2 by linarith, Real.sqrt_sq hβ0]
  have hg : Semigroup_Grow fun u => f ((a * a') • x + k • u) := semi_grow_affine hf _ _ _
  have hvec : ∀ y z : ι → ℝ, a' • (a • x + σ • y) + σ' • z =
      (a * a') • x + k • (α • y + β • z) := by
    intro y z
    have e1 : k * α = a' * σ := by rw [hα]; field_simp
    have e2 : k * β = σ' := by rw [hβ]; field_simp
    rw [smul_add k, smul_smul k, smul_smul k, e1, e2]
    module
  have hR : semi (t + t') f x = ∫ u, f ((a * a') • x + k • u) ∂stdGauss ι := by
    rw [semi_eq hf.1, haa]
  have hL : semi t (semi t' f) x =
      ∫ y, ∫ z, f (a' • (a • x + σ • y) + σ' • z) ∂stdGauss ι ∂stdGauss ι := by
    rw [semi_eq (semi_measurable hf.1 _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => semi_eq hf.1 _ _)
  rw [hL, hR, ← semi_int_comb hg.1 (Real.arccos α), hcos, hsin,
    integral_prod _ (semi_comb_integrable hg _ _)]
  simp only [hvec]

private theorem semi_symm {f g : (ι → ℝ) → ℝ} (hf : Semigroup_Grow f) (hg : Semigroup_Grow g)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, semi t f x * g x ∂stdGauss ι = ∫ x, f x * semi t g x ∂stdGauss ι := by
  obtain ⟨θ, -, hc, hs⟩ := semi_exp_angle ht
  set c := Real.cos θ with hcθ
  set s := Real.sin θ with hsθ
  have hcs : c * c + s * s = 1 := by
    rw [hcθ, hsθ, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq θ
  have hR : MeasurePreserving (fun p : (ι → ℝ) × (ι → ℝ) =>
      (c • p.1 + s • p.2, s • p.1 + (-c) • p.2))
      ((stdGauss ι).prod (stdGauss ι)) ((stdGauss ι).prod (stdGauss ι)) := by
    have h := ((MeasurePreserving.id (stdGauss ι)).prod (semi_mp_neg (ι := ι))).comp
      (semi_mp_pair (ι := ι) θ)
    have e : (fun p : (ι → ℝ) × (ι → ℝ) => (c • p.1 + s • p.2, s • p.1 + (-c) • p.2)) =
        Prod.map id (fun x => -x) ∘ fun p : (ι → ℝ) × (ι → ℝ) =>
          (c • p.1 + s • p.2, -s • p.1 + c • p.2) := by
      funext p
      refine Prod.ext rfl ?_
      change s • p.1 + (-c) • p.2 = -(-s • p.1 + c • p.2)
      module
    rw [e]; exact h
  have hF : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f (c • p.1 + s • p.2) * g p.1)
      ((stdGauss ι).prod (stdGauss ι)) := by
    obtain ⟨hm, C, K, hC, hK, h⟩ := hf
    obtain ⟨hm', C', K', hC', hK', h'⟩ := hg
    refine semi_pair_integrable ((hm.comp (by fun_prop)).mul (hm'.comp measurable_fst))
      (C := C * C') (K := K * |c| + K') (L := K * |s|) fun p => ?_
    rw [abs_mul]
    refine (mul_le_mul (semi_affine_bound hC hK h c s p.1 p.2) (h' p.1) (abs_nonneg _)
      (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le)).trans_eq ?_
    rw [add_mul, Real.exp_add]; ring
  have hG : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 * g (c • p.1 + s • p.2))
      ((stdGauss ι).prod (stdGauss ι)) := by
    obtain ⟨hm, C, K, hC, hK, h⟩ := hf
    obtain ⟨hm', C', K', hC', hK', h'⟩ := hg
    refine semi_pair_integrable ((hm.comp measurable_fst).mul (hm'.comp (by fun_prop)))
      (C := C * C') (K := K + K' * |c|) (L := K' * |s|) fun p => ?_
    rw [abs_mul]
    refine (mul_le_mul (h p.1) (semi_affine_bound hC' hK' h' c s p.1 p.2) (abs_nonneg _)
      (mul_nonneg hC (Real.exp_pos _).le)).trans_eq ?_
    rw [add_mul, Real.exp_add]; ring
  have hL : ∫ x, semi t f x * g x ∂stdGauss ι =
      ∫ p, f (c • p.1 + s • p.2) * g p.1 ∂(stdGauss ι).prod (stdGauss ι) := by
    rw [integral_prod _ hF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change semi t f x * g x = ∫ y, f (c • x + s • y) * g x ∂stdGauss ι
    rw [integral_mul_const, semi_eq hf.1, hc, hs]
  have hM : ∫ x, f x * semi t g x ∂stdGauss ι =
      ∫ p, f p.1 * g (c • p.1 + s • p.2) ∂(stdGauss ι).prod (stdGauss ι) := by
    rw [integral_prod _ hG]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change f x * semi t g x = ∫ y, f x * g (c • x + s • y) ∂stdGauss ι
    rw [integral_const_mul, semi_eq hg.1, hc, hs]
  rw [hL, hM]
  conv_lhs => rw [← hR.map_eq]
  rw [integral_map hR.measurable.aemeasurable
    (by rw [hR.map_eq]; exact hF.aestronglyMeasurable)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  have e : c • (c • p.1 + s • p.2) + s • (s • p.1 + (-c) • p.2) = p.1 := by
    have : c • (c • p.1 + s • p.2) + s • (s • p.1 + (-c) • p.2) = (c * c + s * s) • p.1 := by
      module
    rw [this, hcs, one_smul]
  simp only [e]

/-! ### The density, the shift formula and the first derivative -/

omit [DecidableEq ι] in
private theorem semi_stdGauss_eq : stdGauss ι =
    volume.withDensity fun z => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i)) := by
  unfold stdGauss
  refine Measure.pi_eq fun s hs => ?_
  have hpi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have key : (Set.univ.pi s).indicator
      (fun z : ι → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i))) =
      fun z => ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 1) (z i)) := by
    funext z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  have hint : ∀ i, Integrable ((s i).indicator (gaussianPDFReal 0 1)) :=
    fun i => (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hnn : ∀ i x, 0 ≤ (s i).indicator (gaussianPDFReal 0 1) x :=
    fun i x => Set.indicator_nonneg (fun y _ => gaussianPDFReal_nonneg 0 1 y) x
  rw [withDensity_apply _ hpi, ← lintegral_indicator hpi, key,
    ← ofReal_integral_eq_lintegral_ofReal
      (show Integrable _ (volume : Measure (ι → ℝ)) from Integrable.fintype_prod hint)
      (Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => hnn i (z i)),
    integral_fintype_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hnn i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply 0 one_ne_zero, ← lintegral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hint i) (Filter.Eventually.of_forall (hnn i))]
  congr 1
  funext x
  by_cases hx : x ∈ s i
  · simp [Set.indicator_of_mem hx, gaussianPDF]
  · simp [Set.indicator_of_notMem hx]

omit [DecidableEq ι] in
private theorem semi_shift (g : (ι → ℝ) → ℝ) (h : ι → ℝ) :
    ∫ w, g (w + h) ∂stdGauss ι =
      ∫ w, g w * Real.exp (∑ i, (h i * w i - h i ^ 2 / 2)) ∂stdGauss ι := by
  have key : ∀ u : (ι → ℝ) → ℝ,
      ∫ w, u w ∂stdGauss ι = ∫ w, (∏ i, gaussianPDFReal 0 1 (w i)) * u w := by
    intro u
    rw [semi_stdGauss_eq, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal
      (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 _), smul_eq_mul]
  have h1 : ∀ x y : ℝ, gaussianPDFReal 0 1 (x - y) =
      gaussianPDFReal 0 1 x * Real.exp (y * x - y ^ 2 / 2) := by
    intro x y
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [key, key,
    ← integral_sub_right_eq_self (fun w => (∏ i, gaussianPDFReal 0 1 (w i)) * g (w + h)) h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [sub_add_cancel, Pi.sub_apply, h1, Finset.prod_mul_distrib, ← Real.exp_sum]
  ring

private theorem semi_tilt_hasFDerivAt {g : (ι → ℝ) → ℝ} (hg : Semigroup_Grow g) (h₀ : ι → ℝ) :
    HasFDerivAt (fun h => ∫ w, g w * Real.exp (∑ i, (h i * w i - h i ^ 2 / 2)) ∂stdGauss ι)
      (∑ i, (∫ w, g (w + h₀) * w i ∂stdGauss ι) •
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) h₀ := by
  have hg' := hg
  obtain ⟨hm, C, K, hC, hK, hb⟩ := hg
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖h₀‖ + 1 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hEb : ∀ h : ι → ℝ, ‖h‖ ≤ M → ∀ w : ι → ℝ,
      Real.exp (∑ i, (h i * w i - h i ^ 2 / 2)) ≤ Real.exp (M * ∑ i, |w i|) := by
    intro h hh w
    refine Real.exp_le_exp.2 ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : |h i| ≤ M := by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm h i).trans hh
    have h2 : h i * w i ≤ M * |w i| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
    nlinarith [sq_nonneg (h i)]
  have hsum : ∀ w : ι → ℝ, ∑ i, |w i| ≤ Real.exp (∑ i, |w i|) := fun w =>
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hmeas : ∀ h : ι → ℝ,
      Measurable fun w : ι → ℝ => g w * Real.exp (∑ i, (h i * w i - h i ^ 2 / 2)) :=
    fun h => hm.mul (by fun_prop)
  have htilt : ∀ h : ι → ℝ, ‖h‖ ≤ M → ∀ w : ι → ℝ,
      |g w * Real.exp (∑ i, (h i * w i - h i ^ 2 / 2))| ≤
        C * Real.exp ((K + M) * ∑ i, |w i|) := by
    intro h hh w
    rw [abs_mul, Real.abs_exp, add_mul, Real.exp_add, ← mul_assoc]
    exact mul_le_mul (hb w) (hEb h hh w) (Real.exp_pos _).le
      (mul_nonneg hC (Real.exp_pos _).le)
  have h0M : ‖h₀‖ ≤ M := by rw [hM]; linarith
  have hmain : HasFDerivAt
      (fun h => ∫ w, g w * Real.exp (∑ i, (h i * w i - h i ^ 2 / 2)) ∂stdGauss ι)
      (∫ w, (g w * Real.exp (∑ i, (h₀ i * w i - h₀ i ^ 2 / 2))) •
        ∑ i, (w i - h₀ i) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) ∂stdGauss ι) h₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F' := fun (h w : ι → ℝ) => (g w * Real.exp (∑ i, (h i * w i - h i ^ 2 / 2))) •
        ∑ i, (w i - h i) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ))
      (bound := fun w => C * (1 + Fintype.card ι * M) * Real.exp ((K + M + 1) * ∑ i, |w i|))
      (Metric.ball_mem_nhds h₀ one_pos)
      (Filter.Eventually.of_forall fun h => (hmeas h).aestronglyMeasurable) ?_ ?_ ?_
      ((semi_exp_integrable _).const_mul _) ?_
    · refine Integrable.mono' ((semi_exp_integrable (K + M)).const_mul C)
        (hmeas h₀).aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs]
      exact htilt h₀ h0M w
    · exact (hmeas h₀).aestronglyMeasurable.smul
        (Continuous.aestronglyMeasurable (by fun_prop))
    · refine Filter.Eventually.of_forall fun w h hh => ?_
      have hhM : ‖h‖ ≤ M := by
        have h1 : ‖h - h₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hh
        have h2 := norm_add_le (h - h₀) h₀
        rw [sub_add_cancel] at h2
        rw [hM]; linarith
      have h3 : ‖∑ i, (w i - h i) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)‖ ≤
          (1 + Fintype.card ι * M) * Real.exp (∑ i, |w i|) := by
        have h4 : ‖∑ i, (w i - h i) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)‖ ≤
            ∑ i, (|w i| + M) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          have hp : ‖(ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
              rw [one_mul]; exact norm_le_pi_norm v i
          have h5 : |h i| ≤ M := by
            rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm h i).trans hhM
          rw [norm_smul, Real.norm_eq_abs]
          refine (mul_le_of_le_one_right (abs_nonneg _) hp).trans ?_
          exact (abs_sub _ _).trans (by linarith)
        refine h4.trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_mul,
          one_mul]
        refine add_le_add (hsum w) (le_mul_of_one_le_right ?_ (Real.one_le_exp ?_))
        · exact mul_nonneg (Nat.cast_nonneg _) hM0
        · exact Finset.sum_nonneg fun i _ => abs_nonneg _
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul (htilt h hhM w) h3 (norm_nonneg _)
        (mul_nonneg hC (Real.exp_pos _).le)).trans_eq ?_
      rw [add_mul (K + M), one_mul (∑ i, |w i|), Real.exp_add ((K + M) * ∑ i, |w i|)]
      ring
    · refine Filter.Eventually.of_forall fun w h _ => ?_
      have h1 : HasFDerivAt (fun h : ι → ℝ => ∑ i, (h i * w i - h i ^ 2 / 2))
          (∑ i, (w i - h i) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) h := by
        refine HasFDerivAt.fun_sum fun i _ => ?_
        have h2 : HasDerivAt (fun y : ℝ => y * w i - y ^ 2 / 2) (w i - h i) (h i) := by
          have h3 := ((hasDerivAt_id (h i)).mul_const (w i)).sub
            (((hasDerivAt_id (h i)).pow 2).div_const 2)
          refine h3.congr_deriv ?_
          simp
        have h5 : HasFDerivAt (fun y : ι → ℝ => y i)
            (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) h := hasFDerivAt_apply i h
        exact h2.comp_hasFDerivAt (f := fun y : ι → ℝ => y i) h h5
      have h4 := (h1.exp).const_mul (g w)
      rwa [smul_smul] at h4
  refine hmain.congr_fderiv ?_
  have hbound : ∀ i, Integrable (fun w => (g w *
      Real.exp (∑ i, (h₀ i * w i - h₀ i ^ 2 / 2))) * (w i - h₀ i)) (stdGauss ι) := by
    intro i
    have hg1 : Semigroup_Grow fun w : ι → ℝ => g w *
        Real.exp (∑ i, (h₀ i * w i - h₀ i ^ 2 / 2)) :=
      ⟨hmeas h₀, C, K + M, hC, add_nonneg hK hM0, htilt h₀ h0M⟩
    have hg2 : Semigroup_Grow fun w : ι → ℝ => w i - h₀ i := by
      simpa only [sub_eq_add_neg] using
        semi_grow_add (semi_grow_coord i)
          (semi_grow_bounded measurable_const (B := |-(h₀ i)|) fun _ => le_rfl)
    exact semi_grow_integrable (semi_grow_mul hg1 hg2)
  have hint : Integrable (fun w => (g w * Real.exp (∑ i, (h₀ i * w i - h₀ i ^ 2 / 2))) •
      ∑ i, (w i - h₀ i) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) (stdGauss ι) := by
    have e : (fun w : ι → ℝ => (g w * Real.exp (∑ i, (h₀ i * w i - h₀ i ^ 2 / 2))) •
        ∑ i, (w i - h₀ i) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) =
        fun w => ∑ i, ((g w * Real.exp (∑ i, (h₀ i * w i - h₀ i ^ 2 / 2))) * (w i - h₀ i)) •
          (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) := by
      funext w
      simp only [Finset.smul_sum, smul_smul]
    rw [e]
    exact integrable_finsetSum _ fun i _ => (hbound i).smul_const _
  have hgi : ∀ i, Integrable (fun w => g (w + h₀) * w i) (stdGauss ι) := by
    intro i
    have h1 : Semigroup_Grow fun w => g (w + h₀) := by
      have := semi_grow_affine hg' 1 1 h₀
      simpa only [one_smul, add_comm] using this
    exact semi_grow_integrable (semi_grow_mul h1 (semi_grow_coord i))
  ext v
  rw [ContinuousLinearMap.integral_apply hint]
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  have h6 := semi_shift (fun u => g u * ∑ i, (u i - h₀ i) * v i) h₀
  have h7 : (fun w : ι → ℝ => g w * Real.exp (∑ i, (h₀ i * w i - h₀ i ^ 2 / 2)) *
        ∑ i, (w i - h₀ i) * v i) =
      fun w => (g w * ∑ i, (w i - h₀ i) * v i) *
        Real.exp (∑ i, (h₀ i * w i - h₀ i ^ 2 / 2)) := by
    funext w; ring
  have h8 : (fun w : ι → ℝ => g (w + h₀) * ∑ i, ((w + h₀) i - h₀ i) * v i) =
      fun w => ∑ i, (g (w + h₀) * w i) * v i := by
    funext w
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
  rw [h7, ← h6, h8, integral_finsetSum _ fun i _ => (hgi i).mul_const _]
  exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _

private theorem semi_hasFDerivAt {f : (ι → ℝ) → ℝ} (hf : Semigroup_Grow f) {t : ℝ} (ht : 0 < t)
    (x : ι → ℝ) :
    HasFDerivAt (semi t f)
      (∑ i, (Real.exp (-t) / √(1 - Real.exp (-(2 * t))) *
        ∫ w, f (Real.exp (-t) • x + √(1 - Real.exp (-(2 * t))) • w) * w i ∂stdGauss ι) •
          (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) x := by
  obtain ⟨a, ha⟩ : ∃ a, a = Real.exp (-t) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = √(1 - Real.exp (-(2 * t))) := ⟨_, rfl⟩
  rw [← ha, ← hσ]
  have hσ0 : 0 < σ := by
    rw [hσ]
    refine Real.sqrt_pos.2 ?_
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hg : Semigroup_Grow fun u : ι → ℝ => f (σ • u) := by
    simpa only [zero_smul, zero_add] using semi_grow_affine hf 0 σ 0
  have hshift : ∀ (y w : ι → ℝ), σ • (w + (a / σ) • y) = a • y + σ • w := by
    intro y w
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hσ0.ne', add_comm]
  have hsemi : semi t f = (fun h => ∫ w, f (σ • w) *
      Real.exp (∑ i, (h i * w i - h i ^ 2 / 2)) ∂stdGauss ι) ∘ fun y => (a / σ) • y := by
    funext y
    rw [semi_eq hf.1, ← ha, ← hσ, Function.comp_apply,
      ← semi_shift (fun u => f (σ • u)) ((a / σ) • y)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => by simp only [hshift])
  have hlin : HasFDerivAt (fun y : ι → ℝ => (a / σ) • y)
      ((a / σ) • ContinuousLinearMap.id ℝ (ι → ℝ)) x :=
    (hasFDerivAt_id x).const_smul (a / σ)
  rw [hsemi]
  refine ((semi_tilt_hasFDerivAt hg ((a / σ) • x)).comp x hlin).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, sum_apply,
    smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, hshift]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Partial derivatives -/

/-- The partial derivative in the coordinate `i`. -/
def semigroup_d (i : ι) (g : (ι → ℝ) → ℝ) (z : ι → ℝ) : ℝ := fderiv ℝ g z (Pi.single i 1)

private theorem semi_D_measurable (i : ι) (g : (ι → ℝ) → ℝ) : Measurable (semigroup_d i g) :=
  measurable_fderiv_apply_const ℝ g (Pi.single i 1)

private theorem semi_D_eq {f : (ι → ℝ) → ℝ} (hf : Semigroup_Grow f) {t : ℝ} (ht : 0 < t)
    (x : ι → ℝ) (i : ι) :
    semigroup_d i (semi t f) x = Real.exp (-t) / √(1 - Real.exp (-(2 * t))) *
      ∫ w, f (Real.exp (-t) • x + √(1 - Real.exp (-(2 * t))) • w) * w i ∂stdGauss ι := by
  unfold semigroup_d
  rw [(semi_hasFDerivAt hf ht x).fderiv, sum_apply]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem semi_D_grow {f : (ι → ℝ) → ℝ} (hf : Semigroup_Grow f) {t : ℝ} (ht : 0 < t)
    (i : ι) : Semigroup_Grow (semigroup_d i (semi t f)) := by
  have hf' := hf
  obtain ⟨hm, C, K, hC, hK, h⟩ := hf
  set a := Real.exp (-t) with ha
  set σ := √(1 - Real.exp (-(2 * t))) with hσ
  refine ⟨semi_D_measurable i _,
    |a / σ| * C * ∫ w : ι → ℝ, Real.exp ((K * |σ| + 1) * ∑ j, |w j|) ∂stdGauss ι,
    K * |a|, mul_nonneg (mul_nonneg (abs_nonneg _) hC)
      (integral_nonneg fun _ => (Real.exp_pos _).le), mul_nonneg hK (abs_nonneg _), fun x => ?_⟩
  rw [semi_D_eq hf' ht, ← ha, ← hσ, abs_mul]
  have h1 : |∫ w, f (a • x + σ • w) * w i ∂stdGauss ι| ≤
      C * Real.exp (K * |a| * ∑ j, |x j|) *
        ∫ w : ι → ℝ, Real.exp ((K * |σ| + 1) * ∑ j, |w j|) ∂stdGauss ι := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((semi_exp_integrable _).const_mul _)
      (Filter.Eventually.of_forall fun w => ?_)
    have h2 : |w i| ≤ Real.exp (∑ j, |w j|) :=
      (Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (mul_le_mul (semi_affine_bound hC hK h a σ x w) h2 (abs_nonneg _)
      (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le)).trans_eq ?_
    rw [add_mul, one_mul, Real.exp_add]; ring
  exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by ring)

private theorem semi_D_semi {g : (ι → ℝ) → ℝ} (hg : Differentiable ℝ g) (hgg : Semigroup_Grow g)
    (i : ι) (hD : Semigroup_Grow (semigroup_d i g)) {t : ℝ} (ht : 0 < t) (x : ι → ℝ) :
    semigroup_d i (semi t g) x = Real.exp (-t) * semi t (semigroup_d i g) x := by
  set a := Real.exp (-t) with ha
  set σ := √(1 - Real.exp (-(2 * t))) with hσ
  set e : ι → ℝ := Pi.single i 1 with he
  have h1 : HasDerivAt (fun s : ℝ => semi t g (x + s • e)) (semigroup_d i (semi t g) x) 0 := by
    have h2 : HasFDerivAt (semi t g) (fderiv ℝ (semi t g) x) (x + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]
      exact (semi_hasFDerivAt hgg ht x).differentiableAt.hasFDerivAt
    have h3 : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    exact h2.comp_hasDerivAt 0 h3
  have h4 : HasDerivAt (fun s : ℝ => ∫ w, g (a • (x + s • e) + σ • w) ∂stdGauss ι)
      (∫ w, a * semigroup_d i g (a • (x + (0 : ℝ) • e) + σ • w) ∂stdGauss ι) 0 := by
    have hDm := hD.1
    obtain ⟨-, C, K, hC, hK, h⟩ := hD
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGauss ι)
      (F := fun (s : ℝ) (w : ι → ℝ) => g (a • (x + s • e) + σ • w))
      (F' := fun (s : ℝ) (w : ι → ℝ) => a * semigroup_d i g (a • (x + s • e) + σ • w))
      (bound := fun w => |a| * (C * Real.exp (K * |a| * ((∑ j, |x j|) + 1)) *
        Real.exp (K * |σ| * ∑ j, |w j|)))
      (Metric.ball_mem_nhds (0 : ℝ) one_pos)
      (Filter.Eventually.of_forall fun s =>
        (hgg.1.comp (by fun_prop)).aestronglyMeasurable)
      (semi_grow_integrable (semi_grow_affine hgg a σ _))
      ((hDm.comp (by fun_prop)).const_mul a).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w s hs => ?_)
      (((semi_exp_integrable _).const_mul _).const_mul _)
      (Filter.Eventually.of_forall fun w s _ => ?_)).2
    · have hs1 : |s| ≤ 1 := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
        exact hs.le
      have hsum : ∑ j, |(x + s • e) j| ≤ (∑ j, |x j|) + 1 := by
        have h5 : ∀ j, |(x + s • e) j| ≤ |x j| + if j = i then |s| else 0 := by
          intro j
          rw [Pi.add_apply, Pi.smul_apply, he, Pi.single_apply]
          split
          · simpa using abs_add_le (x j) s
          · simp
        refine (Finset.sum_le_sum fun j _ => h5 j).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
        simpa using hs1
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (semi_affine_bound hC hK h a σ _ w).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (Real.exp_pos _).le
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsum (mul_nonneg hK (abs_nonneg _)))
    · have h6 : HasDerivAt (fun s : ℝ => a • (x + s • e) + σ • w) (a • e) s := by
        have h7 := (((hasDerivAt_id s).smul_const e).const_add x).const_smul a
        simpa using h7.add_const (σ • w)
      have h8 := (hg _).hasFDerivAt.comp_hasDerivAt s h6
      refine h8.congr_deriv ?_
      rw [map_smul, smul_eq_mul]
      rfl
  have h9 : (fun s : ℝ => semi t g (x + s • e)) =
      fun s => ∫ w, g (a • (x + s • e) + σ • w) ∂stdGauss ι := by
    funext s; exact semi_eq hgg.1 t _
  rw [h9] at h1
  rw [h1.unique h4, semi_eq hD.1, integral_const_mul, zero_smul, add_zero]

/-! ### The classes of differentiable functions -/

/-- `n` times differentiable functions whose partial derivatives up to order `n` have at most
exponential growth. -/
def Semigroup_Cls : ℕ → ((ι → ℝ) → ℝ) → Prop
  | 0, g => Continuous g ∧ Semigroup_Grow g
  | n + 1, g => Differentiable ℝ g ∧ Semigroup_Grow g ∧ ∀ i, Semigroup_Cls n (semigroup_d i g)

private theorem semi_cls_grow {n : ℕ} {g : (ι → ℝ) → ℝ} (h : Semigroup_Cls n g) :
    Semigroup_Grow g := by
  cases n with
  | zero => exact h.2
  | succ n => exact h.2.1

private theorem semi_cls_mono : ∀ (n : ℕ) (g : (ι → ℝ) → ℝ), Semigroup_Cls (n + 1) g →
    Semigroup_Cls n g
  | 0, _, h => ⟨h.1.continuous, h.2.1⟩
  | n + 1, _, h => ⟨h.1, h.2.1, fun i => semi_cls_mono n _ (h.2.2 i)⟩

private theorem semi_cls_const : ∀ (n : ℕ) (c : ℝ), Semigroup_Cls n fun _ : ι → ℝ => c
  | 0, c => ⟨continuous_const, semi_grow_bounded measurable_const fun _ => le_rfl⟩
  | n + 1, c => by
    refine ⟨differentiable_const c, semi_grow_bounded measurable_const fun _ => le_rfl,
      fun i => ?_⟩
    have : semigroup_d i (fun _ : ι → ℝ => c) = fun _ => 0 := by
      funext z; simp [semigroup_d]
    rw [this]
    exact semi_cls_const n 0

private theorem semi_cls_coord (n : ℕ) (k : ι) : Semigroup_Cls n fun z : ι → ℝ => z k := by
  cases n with
  | zero => exact ⟨continuous_apply k, semi_grow_coord k⟩
  | succ n =>
    refine ⟨differentiable_apply k, semi_grow_coord k, fun i => ?_⟩
    have : semigroup_d i (fun z : ι → ℝ => z k) = fun _ => (Pi.single i 1 : ι → ℝ) k := by
      funext z
      rw [semigroup_d, (hasFDerivAt_apply k z).fderiv, ContinuousLinearMap.proj_apply]
    rw [this]
    exact semi_cls_const n _

private theorem semi_cls_add : ∀ (n : ℕ) (f g : (ι → ℝ) → ℝ), Semigroup_Cls n f →
    Semigroup_Cls n g → Semigroup_Cls n fun z => f z + g z
  | 0, _, _, hf, hg => ⟨hf.1.add hg.1, semi_grow_add hf.2 hg.2⟩
  | n + 1, f, g, hf, hg => by
    refine ⟨hf.1.add hg.1, semi_grow_add hf.2.1 hg.2.1, fun i => ?_⟩
    have : semigroup_d i (fun z => f z + g z) =
        fun z => semigroup_d i f z + semigroup_d i g z := by
      funext z
      unfold semigroup_d
      rw [fderiv_fun_add (hf.1 z) (hg.1 z), add_apply]
    rw [this]
    exact semi_cls_add n _ _ (hf.2.2 i) (hg.2.2 i)

private theorem semi_D_mul {f g : (ι → ℝ) → ℝ} {z : ι → ℝ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (i : ι) :
    semigroup_d i (fun y => f y * g y) z =
      f z * semigroup_d i g z + g z * semigroup_d i f z := by
  unfold semigroup_d
  rw [fderiv_fun_mul hf hg]
  rfl

private theorem semi_cls_mul : ∀ (n : ℕ) (f g : (ι → ℝ) → ℝ), Semigroup_Cls n f →
    Semigroup_Cls n g → Semigroup_Cls n fun z => f z * g z
  | 0, _, _, hf, hg => ⟨hf.1.mul hg.1, semi_grow_mul hf.2 hg.2⟩
  | n + 1, f, g, hf, hg => by
    refine ⟨hf.1.mul hg.1, semi_grow_mul hf.2.1 hg.2.1, fun i => ?_⟩
    have : semigroup_d i (fun z => f z * g z) =
        fun z => f z * semigroup_d i g z + g z * semigroup_d i f z := by
      funext z
      exact semi_D_mul (hf.1 z) (hg.1 z) i
    rw [this]
    exact semi_cls_add n _ _ (semi_cls_mul n _ _ (semi_cls_mono n _ hf) (hg.2.2 i))
      (semi_cls_mul n _ _ (semi_cls_mono n _ hg) (hf.2.2 i))

private theorem semi_cls_const_mul {n : ℕ} {g : (ι → ℝ) → ℝ} (c : ℝ) (h : Semigroup_Cls n g) :
    Semigroup_Cls n fun z => c * g z :=
  semi_cls_mul n _ _ (semi_cls_const n c) h

private theorem semi_cls_sum {κ : Type*} (n : ℕ) (s : Finset κ) (g : κ → (ι → ℝ) → ℝ)
    (h : ∀ k ∈ s, Semigroup_Cls n (g k)) : Semigroup_Cls n fun z => ∑ k ∈ s, g k z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using semi_cls_const (ι := ι) n 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact semi_cls_add n _ _ (h k (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem semi_D_affine {g : (ι → ℝ) → ℝ} (hg : Differentiable ℝ g) (x : ι → ℝ) (c : ℝ)
    (i : ι) (w : ι → ℝ) :
    semigroup_d i (fun v => g (x + c • v)) w = c * semigroup_d i g (x + c • w) := by
  have h1 : HasFDerivAt (fun v : ι → ℝ => x + c • v)
      (c • ContinuousLinearMap.id ℝ (ι → ℝ)) w :=
    ((hasFDerivAt_id w).const_smul c).const_add x
  have h2 : HasFDerivAt (fun v => g (x + c • v))
      ((fderiv ℝ g (x + c • w)).comp (c • ContinuousLinearMap.id ℝ (ι → ℝ))) w :=
    (hg _).hasFDerivAt.comp w h1
  unfold semigroup_d
  rw [h2.fderiv]
  simp

private theorem semi_cls_affine : ∀ (n : ℕ) (g : (ι → ℝ) → ℝ), Semigroup_Cls n g →
    ∀ (x : ι → ℝ) (c : ℝ), Semigroup_Cls n fun w => g (x + c • w)
  | 0, g, h, x, c => by
    refine ⟨h.1.comp (by fun_prop), ?_⟩
    simpa only [one_smul] using semi_grow_affine h.2 1 c x
  | n + 1, g, h, x, c => by
    refine ⟨h.1.comp ((differentiable_id.const_smul c).const_add x), ?_, fun i => ?_⟩
    · simpa only [one_smul] using semi_grow_affine h.2.1 1 c x
    · have : semigroup_d i (fun w => g (x + c • w)) =
          fun w => c * semigroup_d i g (x + c • w) := by
        funext w; exact semi_D_affine h.1 x c i w
      rw [this]
      exact semi_cls_const_mul c (semi_cls_affine n _ (h.2.2 i) x c)

private theorem semi_fderiv_eq (L : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) :
    L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

private theorem semi_contDiff : ∀ (n : ℕ) (g : (ι → ℝ) → ℝ), Semigroup_Cls n g → ContDiff ℝ n g
  | 0, _, h => contDiff_zero.2 h.1
  | n + 1, g, h => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨h.1, by simp, ?_⟩
    have : fderiv ℝ g = fun z => ∑ i, semigroup_d i g z •
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) := by
      funext z
      ext v
      rw [semi_fderiv_eq (fderiv ℝ g z) v, sum_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
        rfl
    rw [this]
    exact ContDiff.sum fun i _ => (semi_contDiff n _ (h.2.2 i)).smul contDiff_const

private theorem semi_cls : ∀ (n : ℕ) {t : ℝ}, 0 < t → ∀ {f : (ι → ℝ) → ℝ}, Semigroup_Grow f →
    Semigroup_Cls n (semi t f) := by
  intro n
  induction n with
  | zero =>
    intro t ht f hf
    refine ⟨?_, semi_grow hf t⟩
    exact Differentiable.continuous fun x => (semi_hasFDerivAt hf ht x).differentiableAt
  | succ n ih =>
    intro t ht f hf
    have ht2 : 0 < t / 2 := by linarith
    refine ⟨fun x => (semi_hasFDerivAt hf ht x).differentiableAt, semi_grow hf t, fun i => ?_⟩
    have hG : Differentiable ℝ (semi (t / 2) f) :=
      fun x => (semi_hasFDerivAt hf ht2 x).differentiableAt
    have hDG : Semigroup_Grow (semigroup_d i (semi (t / 2) f)) := semi_D_grow hf ht2 i
    have : semigroup_d i (semi t f) = fun x =>
        Real.exp (-(t / 2)) * semi (t / 2) (semigroup_d i (semi (t / 2) f)) x := by
      funext x
      rw [← semi_D_semi hG (semi_grow hf _) i hDG ht2, semi_comp hf ht2.le ht2.le, add_halves]
    rw [this]
    exact semi_cls_const_mul _ (ih ht2 hDG)

/-! ### Integration by parts and the spatial estimates -/

private theorem semi_ibp {h : (ι → ℝ) → ℝ} (hh : Semigroup_Cls 1 h) (k : ι) :
    ∫ z, z k * h z ∂stdGauss ι = ∫ z, semigroup_d k h z ∂stdGauss ι := by
  set e : ι → ℝ := Pi.single k 1 with he
  obtain ⟨hd, hg, hD⟩ := hh
  have hDg : Semigroup_Grow (semigroup_d k h) := (hD k).2
  have h1 : HasDerivAt (fun s : ℝ => ∫ w, h (w + s • e) ∂stdGauss ι)
      (∫ w, semigroup_d k h (w + (0 : ℝ) • e) ∂stdGauss ι) 0 := by
    have hDm := hDg.1
    obtain ⟨-, C, K, hC, hK, hb⟩ := hDg
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGauss ι)
      (F := fun (s : ℝ) (w : ι → ℝ) => h (w + s • e))
      (F' := fun (s : ℝ) (w : ι → ℝ) => semigroup_d k h (w + s • e))
      (bound := fun w => C * Real.exp K * Real.exp (K * ∑ j, |w j|))
      (Metric.ball_mem_nhds (0 : ℝ) one_pos)
      (Filter.Eventually.of_forall fun s => (hg.1.comp (by fun_prop)).aestronglyMeasurable)
      (by simpa using semi_grow_integrable hg)
      (hDm.comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w s hs => ?_)
      ((semi_exp_integrable _).const_mul _)
      (Filter.Eventually.of_forall fun w s _ => ?_)).2
    · have hs1 : |s| ≤ 1 := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
        exact hs.le
      have hsum : ∑ j, |(w + s • e) j| ≤ (∑ j, |w j|) + 1 := by
        have h5 : ∀ j, |(w + s • e) j| ≤ |w j| + if j = k then |s| else 0 := by
          intro j
          rw [Pi.add_apply, Pi.smul_apply, he, Pi.single_apply]
          split
          · simpa using abs_add_le (w j) s
          · simp
        refine (Finset.sum_le_sum fun j _ => h5 j).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k]
        simpa using hs1
      rw [Real.norm_eq_abs, mul_assoc, ← Real.exp_add]
      refine (hb _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
      exact (mul_le_mul_of_nonneg_left hsum hK).trans_eq (by ring)
    · have h6 : HasDerivAt (fun s : ℝ => w + s • e) e s := by
        simpa using ((hasDerivAt_id s).smul_const e).const_add w
      exact (hd _).hasFDerivAt.comp_hasDerivAt s h6
  have h2 : HasDerivAt (fun s : ℝ => ∫ w, h w * Real.exp (s * w k - s ^ 2 / 2) ∂stdGauss ι)
      (∫ w, h w * (Real.exp ((0 : ℝ) * w k - (0 : ℝ) ^ 2 / 2) * (w k - 0)) ∂stdGauss ι) 0 := by
    have hg' := hg
    obtain ⟨hm, C, K, hC, hK, hb⟩ := hg
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGauss ι)
      (F := fun (s : ℝ) (w : ι → ℝ) => h w * Real.exp (s * w k - s ^ 2 / 2))
      (F' := fun (s : ℝ) (w : ι → ℝ) => h w * (Real.exp (s * w k - s ^ 2 / 2) * (w k - s)))
      (bound := fun w => C * 2 * Real.exp ((K + 2) * ∑ j, |w j|))
      (Metric.ball_mem_nhds (0 : ℝ) one_pos)
      (Filter.Eventually.of_forall fun s => (hm.mul (by fun_prop)).aestronglyMeasurable)
      (by simpa using semi_grow_integrable hg')
      (hm.mul (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w s hs => ?_)
      ((semi_exp_integrable _).const_mul _)
      (Filter.Eventually.of_forall fun w s _ => ?_)).2
    · have hs1 : |s| ≤ 1 := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
        exact hs.le
      have hwk : |w k| ≤ ∑ j, |w j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ k)
      have hsw : s * w k ≤ ∑ j, |w j| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans hwk
      have h3 : Real.exp (s * w k - s ^ 2 / 2) ≤ Real.exp (∑ j, |w j|) :=
        Real.exp_le_exp.2 (by nlinarith [sq_nonneg s])
      have h4 : |w k - s| ≤ 2 * Real.exp (∑ j, |w j|) := by
        have h5 := Real.add_one_le_exp (∑ j, |w j|)
        have h6 : 1 ≤ Real.exp (∑ j, |w j|) :=
          Real.one_le_exp (Finset.sum_nonneg fun j _ => abs_nonneg _)
        have h7 := abs_sub (w k) s
        linarith
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_eq_abs]
      refine (mul_le_mul (hb w) (mul_le_mul h3 h4 (abs_nonneg _) (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
        (mul_nonneg hC (Real.exp_pos _).le)).trans_eq ?_
      rw [add_mul, two_mul (∑ j, |w j|), Real.exp_add, Real.exp_add]
      ring
    · have h8 : HasDerivAt (fun s : ℝ => s * w k - s ^ 2 / 2) (w k - s) s := by
        have h9 := ((hasDerivAt_id s).mul_const (w k)).sub
          (((hasDerivAt_id s).pow 2).div_const 2)
        refine h9.congr_deriv ?_
        simp
      exact h8.exp.const_mul (h w)
  have h10 : (fun s : ℝ => ∫ w, h (w + s • e) ∂stdGauss ι) =
      fun s => ∫ w, h w * Real.exp (s * w k - s ^ 2 / 2) ∂stdGauss ι := by
    funext s
    rw [semi_shift h (s • e)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    have : ∑ i, ((s • e) i * w i - (s • e) i ^ 2 / 2) = s * w k - s ^ 2 / 2 := by
      rw [Finset.sum_eq_single k]
      · simp [he]
      · intro j _ hj
        simp [he, hj]
      · simp
    simp only [this]
  rw [h10] at h1
  have h11 := h1.unique h2
  simp only [zero_smul, add_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero, Real.exp_zero, one_mul] at h11
  rw [h11]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => mul_comm _ _)

private theorem semi_sq_integral_le {h : (ι → ℝ) → ℝ} (hh : Semigroup_Grow h) :
    (∫ w, h w ∂stdGauss ι) ^ 2 ≤ ∫ w, h w ^ 2 ∂stdGauss ι := by
  set m := ∫ w, h w ∂stdGauss ι with hm
  have h1 : 0 ≤ ∫ w, (h w - m) ^ 2 ∂stdGauss ι := integral_nonneg fun w => sq_nonneg _
  have h2 : (fun w => (h w - m) ^ 2) = fun w => h w ^ 2 - 2 * m * h w + m ^ 2 := by
    funext w; ring
  have i1 : Integrable (fun w => h w ^ 2) (stdGauss ι) := semi_grow_integrable (semi_grow_sq hh)
  have i2 : Integrable (fun w => 2 * m * h w) (stdGauss ι) :=
    (semi_grow_integrable hh).const_mul _
  have i3 : Integrable (fun w => h w ^ 2 - 2 * m * h w) (stdGauss ι) := i1.sub i2
  rw [h2, integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul,
    integral_const, ← hm] at h1
  simp only [probReal_univ, one_smul] at h1
  nlinarith

private theorem semi_L2 {f : (ι → ℝ) → ℝ} (hf : Semigroup_Grow f) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, semi t f x ^ 2 ∂stdGauss ι ≤ ∫ x, f x ^ 2 ∂stdGauss ι := by
  rw [← semi_integral (semi_grow_sq hf) ht]
  refine integral_mono (semi_grow_integrable (semi_grow_sq (semi_grow hf t)))
    (semi_grow_integrable (semi_grow (semi_grow_sq hf) t)) fun x => ?_
  change semi t f x ^ 2 ≤ semi t (fun y => f y ^ 2) x
  rw [semi_eq hf.1, semi_eq (semi_grow_sq hf).1]
  exact semi_sq_integral_le (semi_grow_affine hf _ _ x)

private theorem semi_bessel {h : (ι → ℝ) → ℝ} (hh : Semigroup_Grow h) :
    ∑ i, (∫ w, h w * w i ∂stdGauss ι) ^ 2 ≤ ∫ w, h w ^ 2 ∂stdGauss ι := by
  set c : ι → ℝ := fun i => ∫ w, h w * w i ∂stdGauss ι with hc
  set R : (ι → ℝ) → ℝ := fun w => ∑ i, c i * w i with hR
  have hRg : Semigroup_Grow R :=
    semi_cls_grow (semi_cls_sum 0 Finset.univ (fun i w => c i * w i)
      fun i _ => semi_cls_const_mul _ (semi_cls_coord 0 i))
  have hci : ∀ i, Integrable (fun w => h w * w i) (stdGauss ι) := fun i =>
    semi_grow_integrable (semi_grow_mul hh (semi_grow_coord i))
  have hcc : ∀ i j : ι, ∫ w : ι → ℝ, w i * w j ∂stdGauss ι = if i = j then 1 else 0 := by
    intro i j
    rw [semi_ibp (semi_cls_coord 1 j) i]
    have : semigroup_d i (fun z : ι → ℝ => z j) = fun _ => if i = j then (1 : ℝ) else 0 := by
      funext z
      rw [semigroup_d, (hasFDerivAt_apply j z).fderiv, ContinuousLinearMap.proj_apply,
        Pi.single_apply]
      simp only [eq_comm]
    rw [this]
    simp
  have h1 : ∫ w, h w * R w ∂stdGauss ι = ∑ i, c i ^ 2 := by
    have : (fun w => h w * R w) = fun w => ∑ i, c i * (h w * w i) := by
      funext w
      rw [hR, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, integral_finsetSum _ fun i _ => (hci i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, sq]
  have h2 : ∫ w, R w ^ 2 ∂stdGauss ι = ∑ i, c i ^ 2 := by
    have : (fun w => R w ^ 2) = fun w => ∑ i, ∑ j, c i * c j * (w i * w j) := by
      funext w
      rw [hR, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hww : ∀ i j : ι, Integrable (fun w : ι → ℝ => c i * c j * (w i * w j)) (stdGauss ι) :=
      fun i j => (semi_grow_integrable
        (semi_grow_mul (semi_grow_coord i) (semi_grow_coord j))).const_mul _
    rw [this, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hww i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hww i j]
    simp only [integral_const_mul, hcc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, sq]
  have h3 : 0 ≤ ∫ w, (h w - R w) ^ 2 ∂stdGauss ι := integral_nonneg fun w => sq_nonneg _
  have h4 : (fun w => (h w - R w) ^ 2) = fun w => h w ^ 2 - 2 * (h w * R w) + R w ^ 2 := by
    funext w; ring
  have i1 : Integrable (fun w => h w ^ 2) (stdGauss ι) := semi_grow_integrable (semi_grow_sq hh)
  have i2 : Integrable (fun w => 2 * (h w * R w)) (stdGauss ι) :=
    (semi_grow_integrable (semi_grow_mul hh hRg)).const_mul _
  have i3 : Integrable (fun w => R w ^ 2) (stdGauss ι) := semi_grow_integrable (semi_grow_sq hRg)
  have i4 : Integrable (fun w => h w ^ 2 - 2 * (h w * R w)) (stdGauss ι) := i1.sub i2
  rw [h4, integral_add i4 i3, integral_sub i1 i2, integral_const_mul, h1, h2] at h3
  change ∑ i, c i ^ 2 ≤ _
  linarith

private theorem semi_spatial {F : (ι → ℝ) → ℝ} (hF : Semigroup_Grow F) {t : ℝ} (ht : 0 < t) :
    ∑ i, ∫ x, semigroup_d i (semi t F) x ^ 2 ∂stdGauss ι ≤
      1 / (2 * t) * ∫ x, F x ^ 2 ∂stdGauss ι := by
  set a := Real.exp (-t) with ha
  set σ := √(1 - Real.exp (-(2 * t))) with hσ
  have hpos : 0 < 1 - Real.exp (-(2 * t)) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hκ : (a / σ) ^ 2 ≤ 1 / (2 * t) := by
    have h1 : σ ^ 2 = 1 - Real.exp (-(2 * t)) := Real.sq_sqrt hpos.le
    have h2 : a ^ 2 = Real.exp (-(2 * t)) := by
      rw [ha, sq, ← Real.exp_add]; ring_nf
    rw [div_pow, h1, h2, div_le_div_iff₀ hpos (by linarith)]
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * t))
      (Real.exp_pos (-(2 * t))).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
    linarith
  have hD : ∀ i, Integrable (fun x => semigroup_d i (semi t F) x ^ 2) (stdGauss ι) :=
    fun i => semi_grow_integrable (semi_grow_sq (semi_D_grow hF ht i))
  have hR : Integrable (fun x => (a / σ) ^ 2 * semi t (fun y => F y ^ 2) x) (stdGauss ι) :=
    (semi_grow_integrable (semi_grow (semi_grow_sq hF) t)).const_mul _
  rw [← integral_finsetSum _ fun i _ => hD i]
  refine (integral_mono (integrable_finsetSum _ fun i _ => hD i) hR fun x => ?_).trans ?_
  · have h1 : ∀ i, semigroup_d i (semi t F) x = a / σ * ∫ w, F (a • x + σ • w) * w i ∂stdGauss ι :=
      fun i => semi_D_eq hF ht x i
    simp only [h1, mul_pow, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [semi_eq (semi_grow_sq hF).1]
    exact semi_bessel (semi_grow_affine hF a σ x)
  · rw [integral_const_mul, semi_integral (semi_grow_sq hF) ht.le]
    exact mul_le_mul_of_nonneg_right hκ (integral_nonneg fun _ => sq_nonneg _)

private theorem semi_spatial_two {F : (ι → ℝ) → ℝ} (hF : Semigroup_Grow F) {t : ℝ}
    (ht : 0 < t) :
    ∑ k, ∑ l, ∫ x, semigroup_d l (semigroup_d k (semi t F)) x ^ 2 ∂stdGauss ι ≤
      1 / t ^ 2 * ∫ x, F x ^ 2 ∂stdGauss ι := by
  have ht2 : 0 < t / 2 := by linarith
  set G : ι → (ι → ℝ) → ℝ := fun k => semigroup_d k (semi (t / 2) F) with hG
  have hGg : ∀ k, Semigroup_Grow (G k) := fun k => semi_D_grow hF ht2 k
  have h2t : 1 / (2 * (t / 2)) = 1 / t := by ring
  have h1 : ∀ k, semigroup_d k (semi t F) =
      fun x => Real.exp (-(t / 2)) * semi (t / 2) (G k) x := by
    intro k
    funext x
    have hd : Differentiable ℝ (semi (t / 2) F) :=
      fun y => (semi_hasFDerivAt hF ht2 y).differentiableAt
    rw [← semi_D_semi hd (semi_grow hF _) k (hGg k) ht2, semi_comp hF ht2.le ht2.le, add_halves]
  have h2 : ∀ k l x, semigroup_d l (semigroup_d k (semi t F)) x =
      Real.exp (-(t / 2)) * semigroup_d l (semi (t / 2) (G k)) x := by
    intro k l x
    rw [h1 k]
    unfold semigroup_d
    rw [fderiv_const_mul ((semi_hasFDerivAt (hGg k) ht2 x).differentiableAt)]
    rfl
  have h3 : ∀ k, ∑ l, ∫ x, semigroup_d l (semigroup_d k (semi t F)) x ^ 2 ∂stdGauss ι ≤
      1 / t * ∫ x, G k x ^ 2 ∂stdGauss ι := by
    intro k
    have h4 := semi_spatial (hGg k) ht2
    rw [h2t] at h4
    refine le_trans (Finset.sum_le_sum fun l _ => ?_) h4
    simp only [h2, mul_pow]
    rw [integral_const_mul]
    refine mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) ?_
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
  refine (Finset.sum_le_sum fun k _ => h3 k).trans ?_
  rw [← Finset.mul_sum]
  have h5 := semi_spatial hF ht2
  rw [h2t] at h5
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
  ring

private theorem semi_D_comm {g : (ι → ℝ) → ℝ} (hg : Semigroup_Cls 2 g) (k l : ι) (z : ι → ℝ) :
    semigroup_d k (semigroup_d l g) z = semigroup_d l (semigroup_d k g) z := by
  have h2 : ContDiff ℝ 2 g := by exact_mod_cast semi_contDiff 2 g hg
  have hs : IsSymmSndFDerivAt ℝ g z :=
    h2.contDiffAt.isSymmSndFDerivAt (by simp)
  have hd : Differentiable ℝ (fderiv ℝ g) :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h3 : ∀ u v : ι → ℝ,
      fderiv ℝ (fun y => fderiv ℝ g y v) z u = fderiv ℝ (fderiv ℝ g) z u v := by
    intro u v
    rw [fderiv_clm_apply (hd z) (differentiableAt_const v)]
    simp
  unfold semigroup_d
  rw [h3, h3]
  exact hs _ _

/-- A divergence free field: the second moment of its pairing with the Gaussian vector. -/
private theorem semi_div_free (w : ι → (ι → ℝ) → ℝ) (hw : ∀ k, Semigroup_Cls 2 (w k))
    (hdiv : ∀ z, ∑ k, semigroup_d k (w k) z = 0) :
    ∫ z, (∑ k, z k * w k z) ^ 2 ∂stdGauss ι ≤
      (∑ k, ∫ z, w k z ^ 2 ∂stdGauss ι) +
        ∑ k, ∑ l, ∫ z, semigroup_d l (w k) z ^ 2 ∂stdGauss ι := by
  have hw1 : ∀ k, Semigroup_Cls 1 (w k) := fun k => semi_cls_mono 1 _ (hw k)
  have hDw : ∀ k l, Semigroup_Cls 1 (semigroup_d l (w k)) := fun k l => (hw k).2.2 l
  have int : ∀ g : (ι → ℝ) → ℝ, Semigroup_Cls 0 g → Integrable g (stdGauss ι) :=
    fun g hg => semi_grow_integrable (semi_cls_grow hg)
  have hw0 : ∀ k, Semigroup_Cls 0 (w k) := fun k => semi_cls_mono 0 _ (hw1 k)
  have hDw0 : ∀ k l, Semigroup_Cls 0 (semigroup_d l (w k)) :=
    fun k l => semi_cls_mono 0 _ (hDw k l)
  set h : ι → ι → (ι → ℝ) → ℝ := fun k l z => z l * w k z * w l z with hh
  have hh1 : ∀ k l, Semigroup_Cls 1 (h k l) := fun k l =>
    semi_cls_mul 1 _ _ (semi_cls_mul 1 _ _ (semi_cls_coord 1 l) (hw1 k)) (hw1 l)
  set m : ι → ι → (ι → ℝ) → ℝ := fun k l z => w k z * semigroup_d k (w l) z with hm
  have hm1 : ∀ k l, Semigroup_Cls 1 (m k l) := fun k l =>
    semi_cls_mul 1 _ _ (hw1 k) (hDw l k)
  have hzz : ∀ k l, Semigroup_Cls 0 fun z => z k * h k l z := fun k l =>
    semi_cls_mul 0 _ _ (semi_cls_coord 0 k) (semi_cls_mono 0 _ (hh1 k l))
  have hzm : ∀ k l, Semigroup_Cls 0 fun z => z l * m k l z := fun k l =>
    semi_cls_mul 0 _ _ (semi_cls_coord 0 l) (semi_cls_mono 0 _ (hm1 k l))
  have double : ∀ u : ι → ι → (ι → ℝ) → ℝ, (∀ k l, Semigroup_Cls 0 (u k l)) →
      ∑ k, ∑ l, ∫ z, u k l z ∂stdGauss ι = ∫ z, ∑ k, ∑ l, u k l z ∂stdGauss ι := by
    intro u hu
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => int _ (hu k l)]
    exact Finset.sum_congr rfl fun k _ => (integral_finsetSum _ fun l _ => int _ (hu k l)).symm
  have step1 : ∫ z, (∑ k, z k * w k z) ^ 2 ∂stdGauss ι =
      ∑ k, ∑ l, ∫ z, semigroup_d k (h k l) z ∂stdGauss ι := by
    have e : (fun z => (∑ k, z k * w k z) ^ 2) = fun z => ∑ k, ∑ l, z k * h k l z := by
      funext z
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
        simp only [hh]; ring
    rw [e, ← double _ hzz]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => semi_ibp (hh1 k l) k
  have hDh : ∀ k l z, semigroup_d k (h k l) z =
      (Pi.single k 1 : ι → ℝ) l * (w k z * w l z) +
        (z l * w l z) * semigroup_d k (w k) z + z l * m k l z := by
    intro k l z
    have d1 : DifferentiableAt ℝ (fun y : ι → ℝ => y l) z := differentiableAt_apply l z
    have d2 : DifferentiableAt ℝ (w k) z := (hw1 k).1 z
    have d3 : DifferentiableAt ℝ (w l) z := (hw1 l).1 z
    have d4 : semigroup_d k (fun y : ι → ℝ => y l) z = (Pi.single k 1 : ι → ℝ) l := by
      rw [semigroup_d, (hasFDerivAt_apply l z).fderiv, ContinuousLinearMap.proj_apply]
    simp only [hh, hm]
    rw [semi_D_mul (f := fun y : ι → ℝ => y l * w k y) (g := w l) (d1.fun_mul d2) d3,
      semi_D_mul d1 d2, d4]
    ring
  have hA : ∀ k l, Semigroup_Cls 0 fun z => (Pi.single k 1 : ι → ℝ) l * (w k z * w l z) :=
    fun k l => semi_cls_const_mul _ (semi_cls_mul 0 _ _ (hw0 k) (hw0 l))
  have hB : ∀ k l, Semigroup_Cls 0 fun z => (z l * w l z) * semigroup_d k (w k) z :=
    fun k l => semi_cls_mul 0 _ _ (semi_cls_mul 0 _ _ (semi_cls_coord 0 l) (hw0 l)) (hDw0 k k)
  have step2 : ∑ k, ∑ l, ∫ z, semigroup_d k (h k l) z ∂stdGauss ι =
      (∑ k, ∫ z, w k z ^ 2 ∂stdGauss ι) + ∑ k, ∑ l, ∫ z, z l * m k l z ∂stdGauss ι := by
    have hsq : ∀ k, Integrable (fun z => w k z ^ 2) (stdGauss ι) := fun k =>
      semi_grow_integrable (semi_grow_sq (semi_cls_grow (hw0 k)))
    have hS : Integrable (fun z => ∑ k, ∑ l, z l * m k l z) (stdGauss ι) :=
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => int _ (hzm k l)
    rw [double _ fun k l => by
      have : semigroup_d k (h k l) = fun z => (Pi.single k 1 : ι → ℝ) l * (w k z * w l z) +
          (z l * w l z) * semigroup_d k (w k) z + z l * m k l z := funext (hDh k l)
      rw [this]
      exact semi_cls_add 0 _ _ (semi_cls_add 0 _ _ (hA k l) (hB k l)) (hzm k l),
      double _ hzm, ← integral_finsetSum _ fun k _ => hsq k,
      ← integral_add (integrable_finsetSum _ fun k _ => hsq k) hS]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hDh, Finset.sum_add_distrib]
    have e1 : ∑ k, ∑ l, (Pi.single k 1 : ι → ℝ) l * (w k z * w l z) = ∑ k, w k z ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp [sq]
      · intro j _ hj
        simp [hj]
      · simp
    have e2 : ∑ k, ∑ l, (z l * w l z) * semigroup_d k (w k) z = 0 := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, hdiv, mul_zero]
    rw [e1, e2, add_zero]
  have hprod : ∀ k l, Semigroup_Cls 0 fun z => semigroup_d l (w k) z * semigroup_d k (w l) z :=
    fun k l => semi_cls_mul 0 _ _ (hDw0 k l) (hDw0 l k)
  have step3 : ∑ k, ∑ l, ∫ z, z l * m k l z ∂stdGauss ι =
      ∫ z, ∑ k, ∑ l, semigroup_d l (w k) z * semigroup_d k (w l) z ∂stdGauss ι := by
    have hDm : ∀ k l z, semigroup_d l (m k l) z =
        w k z * semigroup_d k (semigroup_d l (w l)) z +
          semigroup_d k (w l) z * semigroup_d l (w k) z := by
      intro k l z
      simp only [hm]
      rw [semi_D_mul ((hw1 k).1 z) ((hDw l k).1 z), semi_D_comm (hw l) l k]
    have hW : ∀ k l, Semigroup_Cls 0 fun z => w k z * semigroup_d k (semigroup_d l (w l)) z :=
      fun k l => semi_cls_mul 0 _ _ (hw0 k) ((hDw l l).2.2 k)
    have hDm0 : ∀ k l, Semigroup_Cls 0 (semigroup_d l (m k l)) := by
      intro k l
      have : semigroup_d l (m k l) = fun z => w k z * semigroup_d k (semigroup_d l (w l)) z +
          semigroup_d k (w l) z * semigroup_d l (w k) z := funext (hDm k l)
      rw [this]
      exact semi_cls_add 0 _ _ (hW k l) (semi_cls_mul 0 _ _ (hDw0 l k) (hDw0 k l))
    rw [show ∑ k, ∑ l, ∫ z, z l * m k l z ∂stdGauss ι =
        ∑ k, ∑ l, ∫ z, semigroup_d l (m k l) z ∂stdGauss ι from
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => semi_ibp (hm1 k l) l,
      double _ hDm0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have e3 : ∀ k, ∑ l, semigroup_d k (semigroup_d l (w l)) z = 0 := by
      intro k
      have h1 : semigroup_d k (fun y => ∑ l, semigroup_d l (w l) y) z =
          ∑ l, semigroup_d k (semigroup_d l (w l)) z := by
        unfold semigroup_d
        have d : ∀ l ∈ Finset.univ, DifferentiableAt ℝ (semigroup_d l (w l)) z :=
          fun l _ => (hDw l l).1 z
        have := fderiv_fun_sum (𝕜 := ℝ) d
        unfold semigroup_d at this
        rw [this, sum_apply]
      rw [← h1, funext hdiv]
      simp [semigroup_d]
    have e4 : ∑ k, ∑ l, w k z * semigroup_d k (semigroup_d l (w l)) z = 0 := by
      simp only [← Finset.mul_sum, e3, mul_zero, Finset.sum_const_zero]
    simp only [hDm, Finset.sum_add_distrib]
    rw [e4, zero_add]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hsqD : ∀ k l, Integrable (fun z => semigroup_d l (w k) z ^ 2) (stdGauss ι) := fun k l =>
    semi_grow_integrable (semi_grow_sq (semi_cls_grow (hDw0 k l)))
  rw [step1, step2, step3]
  refine add_le_add le_rfl ?_
  have hsqsum : Integrable (fun z => ∑ k, ∑ l, semigroup_d l (w k) z ^ 2) (stdGauss ι) :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hsqD k l
  have hR : ∑ k, ∑ l, ∫ z, semigroup_d l (w k) z ^ 2 ∂stdGauss ι =
      ∫ z, ∑ k, ∑ l, semigroup_d l (w k) z ^ 2 ∂stdGauss ι := by
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hsqD k l]
    exact Finset.sum_congr rfl fun k _ => (integral_finsetSum _ fun l _ => hsqD k l).symm
  rw [hR]
  refine integral_mono (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    int _ (hprod k l)) hsqsum fun z => ?_
  have h1 : ∑ k, ∑ l, semigroup_d l (w k) z * semigroup_d k (w l) z ≤
      ∑ k, ∑ l, (semigroup_d l (w k) z ^ 2 + semigroup_d k (w l) z ^ 2) / 2 := by
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    nlinarith [sq_nonneg (semigroup_d l (w k) z - semigroup_d k (w l) z)]
  have h2 : ∑ k, ∑ l, semigroup_d k (w l) z ^ 2 = ∑ k, ∑ l, semigroup_d l (w k) z ^ 2 :=
    Finset.sum_comm
  refine h1.trans_eq ?_
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [h2]
  ring

end Semi

/-! ### The rotation of a pair -/

/-- The quarter turn `(x, u) ↦ (u, -x)` of a pair. -/
def semigroup_turn {κ : Type*} (z : κ ⊕ κ → ℝ) : κ ⊕ κ → ℝ :=
  Sum.elim (fun i => z (Sum.inr i)) fun i => -z (Sum.inl i)

/-- The generator of the rotations of a pair: the derivative along the quarter turn. -/
def semigroup_gen {κ : Type*} (g : (κ ⊕ κ → ℝ) → ℝ) (z : κ ⊕ κ → ℝ) : ℝ :=
  fderiv ℝ g z (semigroup_turn z)

section Pair

open ProbabilityTheory

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem semi_gen_eq (g : (κ ⊕ κ → ℝ) → ℝ) (z : κ ⊕ κ → ℝ) :
    semigroup_gen g z = (∑ i, z (Sum.inr i) * semigroup_d (Sum.inl i) g z) +
      ∑ i, -z (Sum.inl i) * semigroup_d (Sum.inr i) g z := by
  unfold semigroup_gen semigroup_d
  rw [semi_fderiv_eq (fderiv ℝ g z), Fintype.sum_sum_type]
  rfl

private theorem semi_cls_gen {n : ℕ} {g : (κ ⊕ κ → ℝ) → ℝ} (hg : Semigroup_Cls (n + 1) g) :
    Semigroup_Cls n (semigroup_gen g) := by
  have : semigroup_gen g = fun z => (∑ i, z (Sum.inr i) * semigroup_d (Sum.inl i) g z) +
      ∑ i, (-1 * z (Sum.inl i)) * semigroup_d (Sum.inr i) g z := by
    funext z
    simp only [neg_one_mul]
    exact semi_gen_eq g z
  rw [this]
  refine semi_cls_add n _ _ (semi_cls_sum n _ _ fun i _ => ?_)
    (semi_cls_sum n _ _ fun i _ => ?_)
  · exact semi_cls_mul n _ _ (semi_cls_coord n _) (hg.2.2 _)
  · exact semi_cls_mul n _ _ (semi_cls_const_mul _ (semi_cls_coord n _)) (hg.2.2 _)

private theorem semi_cls_gen_iter (n : ℕ) : ∀ (b : ℕ) (g : (κ ⊕ κ → ℝ) → ℝ),
    Semigroup_Cls (n + b) g → Semigroup_Cls n (semigroup_gen^[b] g)
  | 0, _, h => h
  | b + 1, _, h => by
    rw [Function.iterate_succ_apply]
    exact semi_cls_gen_iter n b _ (semi_cls_gen h)

private theorem semi_gen_sq {g : (κ ⊕ κ → ℝ) → ℝ} (hg : Semigroup_Cls 3 g) :
    ∫ z, semigroup_gen g z ^ 2 ∂stdGauss (κ ⊕ κ) ≤
      (∑ k, ∫ z, semigroup_d k g z ^ 2 ∂stdGauss (κ ⊕ κ)) +
        ∑ k, ∑ l, ∫ z, semigroup_d l (semigroup_d k g) z ^ 2 ∂stdGauss (κ ⊕ κ) := by
  set s : κ ⊕ κ → ℝ := Sum.elim (fun _ => -1) fun _ => 1 with hs
  set w : κ ⊕ κ → (κ ⊕ κ → ℝ) → ℝ := fun k z => s k * semigroup_d k.swap g z with hw
  have hg2 : Semigroup_Cls 2 g := semi_cls_mono 2 _ hg
  have hw2 : ∀ k, Semigroup_Cls 2 (w k) := fun k => semi_cls_const_mul _ (hg.2.2 _)
  have hDw : ∀ k l z, semigroup_d l (w k) z =
      s k * semigroup_d l (semigroup_d k.swap g) z := by
    intro k l z
    have hd : DifferentiableAt ℝ (semigroup_d k.swap g) z := (hg.2.2 k.swap).1 z
    simp only [hw]
    unfold semigroup_d at hd ⊢
    rw [fderiv_const_mul hd]
    rfl
  have hs2 : ∀ k, s k ^ 2 = 1 := by
    rintro (i | i) <;> simp [hs]
  have hdiv : ∀ z, ∑ k, semigroup_d k (w k) z = 0 := by
    intro z
    rw [Fintype.sum_sum_type]
    simp only [hDw, hs, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr, neg_one_mul,
      one_mul, Finset.sum_neg_distrib]
    rw [neg_add_eq_zero]
    exact Finset.sum_congr rfl fun i _ => semi_D_comm hg2 _ _ z
  have h := semi_div_free w hw2 hdiv
  have e1 : ∀ z, ∑ k, z k * w k z = semigroup_gen g z := by
    intro z
    rw [semi_gen_eq, Fintype.sum_sum_type, add_comm]
    simp only [hw, hs, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr,
      one_mul, mul_neg, neg_mul]
  have e2 : ∑ k, ∫ z, w k z ^ 2 ∂stdGauss (κ ⊕ κ) =
      ∑ k, ∫ z, semigroup_d k g z ^ 2 ∂stdGauss (κ ⊕ κ) := by
    simp only [hw, mul_pow, hs2, one_mul]
    exact Equiv.sum_comp (Equiv.sumComm κ κ)
      fun k => ∫ z, semigroup_d k g z ^ 2 ∂stdGauss (κ ⊕ κ)
  have e3 : ∑ k, ∑ l, ∫ z, semigroup_d l (w k) z ^ 2 ∂stdGauss (κ ⊕ κ) =
      ∑ k, ∑ l, ∫ z, semigroup_d l (semigroup_d k g) z ^ 2 ∂stdGauss (κ ⊕ κ) := by
    simp only [hDw, mul_pow, hs2, one_mul]
    exact Equiv.sum_comp (Equiv.sumComm κ κ)
      fun k => ∑ l, ∫ z, semigroup_d l (semigroup_d k g) z ^ 2 ∂stdGauss (κ ⊕ κ)
  simp only [e1] at h
  rw [e2, e3] at h
  exact h

private theorem semi_angle_step {F : (κ ⊕ κ → ℝ) → ℝ} (hF : Semigroup_Grow F) {τ : ℝ}
    (h0 : 0 < τ) (h1 : τ ≤ 1) :
    ∫ z, semigroup_gen (semi τ F) z ^ 2 ∂stdGauss (κ ⊕ κ) ≤
      3 / (2 * τ ^ 2) * ∫ z, F z ^ 2 ∂stdGauss (κ ⊕ κ) := by
  refine (semi_gen_sq (semi_cls 3 h0 hF)).trans ?_
  refine (add_le_add (semi_spatial hF h0) (semi_spatial_two hF h0)).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _)
  have h2 : τ ^ 2 ≤ τ := by nlinarith
  have h3 : 1 / (2 * τ) ≤ 1 / (2 * τ ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h4 : 1 / (2 * τ ^ 2) + 1 / τ ^ 2 = 3 / (2 * τ ^ 2) := by
    field_simp
    ring
  linarith

private theorem semi_gen_semi {g : (κ ⊕ κ → ℝ) → ℝ} (hg : Semigroup_Cls 2 g) {t : ℝ}
    (ht : 0 < t) : semigroup_gen (semi t g) = semi t (semigroup_gen g) := by
  funext z
  set a := Real.exp (-t) with ha
  set σ := √(1 - Real.exp (-(2 * t))) with hσ
  have hg1 : Semigroup_Cls 1 g := semi_cls_mono 1 _ hg
  have hDg : ∀ k, Semigroup_Cls 1 (semigroup_d k g) := fun k => hg.2.2 k
  have hgen : Semigroup_Cls 1 (semigroup_gen g) := semi_cls_gen hg
  have hu : ∀ k, Semigroup_Cls 1 fun w => semigroup_d k g (a • z + σ • w) :=
    fun k => semi_cls_affine 1 _ (hDg k) (a • z) σ
  have int : ∀ u : (κ ⊕ κ → ℝ) → ℝ, Semigroup_Cls 0 u → Integrable u (stdGauss (κ ⊕ κ)) :=
    fun u hu => semi_grow_integrable (semi_cls_grow hu)
  have hA : ∀ (c : ℝ) k, Integrable (fun w => c * semigroup_d k g (a • z + σ • w))
      (stdGauss (κ ⊕ κ)) :=
    fun c k => int _ (semi_cls_const_mul c (semi_cls_mono 0 _ (hu k)))
  have hB : ∀ j k, Integrable (fun w => w j * semigroup_d k g (a • z + σ • w))
      (stdGauss (κ ⊕ κ)) :=
    fun j k => int _ (semi_cls_mul 0 _ _ (semi_cls_coord 0 j) (semi_cls_mono 0 _ (hu k)))
  have hibp : ∀ j k, ∫ w, w j * semigroup_d k g (a • z + σ • w) ∂stdGauss (κ ⊕ κ) =
      σ * ∫ w, semigroup_d j (semigroup_d k g) (a • z + σ • w) ∂stdGauss (κ ⊕ κ) := by
    intro j k
    rw [semi_ibp (hu k) j, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w =>
      semi_D_affine (hDg k).1 (a • z) σ j w)
  have hzero : ∀ i, ∫ w, w (Sum.inr i) * semigroup_d (Sum.inl i) g (a • z + σ • w)
        ∂stdGauss (κ ⊕ κ) =
      ∫ w, w (Sum.inl i) * semigroup_d (Sum.inr i) g (a • z + σ • w) ∂stdGauss (κ ⊕ κ) := by
    intro i
    rw [hibp, hibp]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => semi_D_comm hg _ _ _)
  have hDs : ∀ k, semigroup_d k (semi t g) z = a * semi t (semigroup_d k g) z := fun k =>
    semi_D_semi hg1.1 (semi_cls_grow hg1) k (semi_cls_grow (hDg k)) ht z
  have hsemi : ∀ k, semi t (semigroup_d k g) z =
      ∫ w, semigroup_d k g (a • z + σ • w) ∂stdGauss (κ ⊕ κ) := fun k =>
    semi_eq (semi_D_measurable k g) t z
  have hexp : (fun w => semigroup_gen g (a • z + σ • w)) = fun w =>
      (∑ i, ((a * z (Sum.inr i)) * semigroup_d (Sum.inl i) g (a • z + σ • w) +
          σ * (w (Sum.inr i) * semigroup_d (Sum.inl i) g (a • z + σ • w)))) +
        ∑ i, ((a * -z (Sum.inl i)) * semigroup_d (Sum.inr i) g (a • z + σ • w) +
          (-σ) * (w (Sum.inl i) * semigroup_d (Sum.inr i) g (a • z + σ • w))) := by
    funext w
    rw [semi_gen_eq]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have i1 : ∀ i : κ, Integrable (fun w =>
      (a * z (Sum.inr i)) * semigroup_d (Sum.inl i) g (a • z + σ • w) +
        σ * (w (Sum.inr i) * semigroup_d (Sum.inl i) g (a • z + σ • w)))
      (stdGauss (κ ⊕ κ)) := fun i => (hA _ _).add ((hB _ _).const_mul _)
  have i2 : ∀ i : κ, Integrable (fun w =>
      (a * -z (Sum.inl i)) * semigroup_d (Sum.inr i) g (a • z + σ • w) +
        (-σ) * (w (Sum.inl i) * semigroup_d (Sum.inr i) g (a • z + σ • w)))
      (stdGauss (κ ⊕ κ)) := fun i => (hA _ _).add ((hB _ _).const_mul _)
  have hR : semi t (semigroup_gen g) z =
      (∑ i, ((a * z (Sum.inr i)) * semi t (semigroup_d (Sum.inl i) g) z +
          σ * ∫ w, w (Sum.inr i) * semigroup_d (Sum.inl i) g (a • z + σ • w)
            ∂stdGauss (κ ⊕ κ))) +
        ∑ i, ((a * -z (Sum.inl i)) * semi t (semigroup_d (Sum.inr i) g) z +
          (-σ) * ∫ w, w (Sum.inl i) * semigroup_d (Sum.inr i) g (a • z + σ • w)
            ∂stdGauss (κ ⊕ κ)) := by
    rw [semi_eq (semi_cls_grow hgen).1, ← ha, ← hσ, hexp,
      integral_add (integrable_finsetSum _ fun i _ => i1 i)
        (integrable_finsetSum _ fun i _ => i2 i),
      integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · rw [integral_add (hA _ _) ((hB _ _).const_mul _), integral_const_mul, integral_const_mul,
        hsemi]
    · rw [integral_add (hA _ _) ((hB _ _).const_mul _), integral_const_mul, integral_const_mul,
        hsemi]
  rw [hR, semi_gen_eq]
  simp only [hDs]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hzero i]
  ring

private theorem semi_gen_semi_iter {t : ℝ} (ht : 0 < t) : ∀ (m : ℕ) (g : (κ ⊕ κ → ℝ) → ℝ),
    (∀ n, Semigroup_Cls n g) → semigroup_gen^[m] (semi t g) = semi t (semigroup_gen^[m] g)
  | 0, _, _ => rfl
  | m + 1, g, h => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, semi_gen_semi (h 2) ht]
    exact semi_gen_semi_iter ht m _ fun n => semi_cls_gen (h (n + 1))

private theorem semi_gen_const_mul (c : ℝ) : ∀ (m : ℕ) (g : (κ ⊕ κ → ℝ) → ℝ),
    (∀ n, Semigroup_Cls n g) →
      semigroup_gen^[m] (fun z => c * g z) = fun z => c * semigroup_gen^[m] g z
  | 0, _, _ => rfl
  | m + 1, g, h => by
    have h1 : semigroup_gen (fun z => c * g z) = fun z => c * semigroup_gen g z := by
      funext z
      unfold semigroup_gen
      rw [fderiv_const_mul ((h 1).1 z)]
      rfl
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1]
    exact semi_gen_const_mul c m _ fun n => semi_cls_gen (h (n + 1))

private theorem semi_angle_iter {H : (κ ⊕ κ → ℝ) → ℝ} (hH : Semigroup_Grow H) {τ : ℝ}
    (h0 : 0 < τ) (h1 : τ ≤ 1) (n : ℕ) :
    Semigroup_Grow (semigroup_gen^[n] (semi (n * τ) H)) ∧
      ∫ z, semigroup_gen^[n] (semi (n * τ) H) z ^ 2 ∂stdGauss (κ ⊕ κ) ≤
        (3 / (2 * τ ^ 2)) ^ n * ∫ z, H z ^ 2 ∂stdGauss (κ ⊕ κ) := by
  induction n with
  | zero => simpa [semi_zero hH.1] using hH
  | succ n ih =>
    have hnτ : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) h0.le
    have hpos : 0 < ((n + 1 : ℕ) : ℝ) * τ := by positivity
    refine ⟨semi_cls_grow (semi_cls_gen_iter 0 (n + 1) _ (semi_cls (0 + (n + 1)) hpos hH)), ?_⟩
    have e1 : semi (((n + 1 : ℕ) : ℝ) * τ) H = semi τ (semi (n * τ) H) := by
      rw [semi_comp hH h0.le hnτ]
      congr 1
      push_cast; ring
    have e2 : semigroup_gen^[n] (semi τ (semi (n * τ) H)) =
        semi τ (semigroup_gen^[n] (semi (n * τ) H)) := by
      cases n with
      | zero => rfl
      | succ m =>
        have hm : 0 < ((m + 1 : ℕ) : ℝ) * τ := by positivity
        exact semi_gen_semi_iter h0 (m + 1) _ fun j => semi_cls j hm hH
    rw [e1, Function.iterate_succ_apply', e2]
    refine (semi_angle_step ih.1 h0 h1).trans ?_
    rw [pow_succ' (3 / (2 * τ ^ 2)) n, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 (by positivity)

private theorem semi_mp_split :
    MeasurePreserving (fun z : κ ⊕ κ → ℝ => (fun i => z (Sum.inl i), fun i => z (Sum.inr i)))
      (stdGauss (κ ⊕ κ)) ((stdGauss κ).prod (stdGauss κ)) :=
  measurePreserving_sumPiEquivProdPi (X := fun _ : κ ⊕ κ => ℝ) fun _ => gaussianReal 0 1

private theorem semi_mp_elim :
    MeasurePreserving (fun p : (κ → ℝ) × (κ → ℝ) => Sum.elim p.1 p.2)
      ((stdGauss κ).prod (stdGauss κ)) (stdGauss (κ ⊕ κ)) := by
  have h := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : κ ⊕ κ => ℝ)
    fun _ => gaussianReal 0 1
  have e : (fun p : (κ → ℝ) × (κ → ℝ) => Sum.elim p.1 p.2) =
      (MeasurableEquiv.sumPiEquivProdPi fun _ : κ ⊕ κ => ℝ).symm := by
    funext p k
    cases k <;> rfl
  rw [e]
  exact h

private theorem semi_mp_rot (θ : ℝ) :
    MeasurePreserving (fun z : κ ⊕ κ → ℝ => Real.cos θ • z + Real.sin θ • semigroup_turn z)
      (stdGauss (κ ⊕ κ)) (stdGauss (κ ⊕ κ)) := by
  have h := (semi_mp_elim (κ := κ)).comp ((semi_mp_pair (ι := κ) θ).comp (semi_mp_split (κ := κ)))
  have e : (fun z : κ ⊕ κ → ℝ => Real.cos θ • z + Real.sin θ • semigroup_turn z) =
      (fun p : (κ → ℝ) × (κ → ℝ) => Sum.elim p.1 p.2) ∘
        (fun p : (κ → ℝ) × (κ → ℝ) =>
          (Real.cos θ • p.1 + Real.sin θ • p.2, -Real.sin θ • p.1 + Real.cos θ • p.2)) ∘
        fun z : κ ⊕ κ → ℝ => (fun i => z (Sum.inl i), fun i => z (Sum.inr i)) := by
    funext z k
    cases k <;> simp [semigroup_turn, add_comm]
  rw [e]
  exact h

private theorem semi_angle_deriv (z : κ ⊕ κ → ℝ) : ∀ (b : ℕ) (g : (κ ⊕ κ → ℝ) → ℝ),
    (∀ n, Semigroup_Cls n g) →
      iteratedDeriv b (fun θ => g (Real.cos θ • z + Real.sin θ • semigroup_turn z)) =
        fun θ => semigroup_gen^[b] g (Real.cos θ • z + Real.sin θ • semigroup_turn z)
  | 0, _, _ => by rw [iteratedDeriv_zero]; rfl
  | b + 1, g, h => by
    have h1 : deriv (fun θ => g (Real.cos θ • z + Real.sin θ • semigroup_turn z)) =
        fun θ => semigroup_gen g (Real.cos θ • z + Real.sin θ • semigroup_turn z) := by
      funext θ
      have h2 : HasDerivAt (fun θ => Real.cos θ • z + Real.sin θ • semigroup_turn z)
          (semigroup_turn (Real.cos θ • z + Real.sin θ • semigroup_turn z)) θ := by
        have h3 := ((Real.hasDerivAt_cos θ).smul_const z).add
          ((Real.hasDerivAt_sin θ).smul_const (semigroup_turn z))
        refine h3.congr_deriv ?_
        funext k
        cases k <;> simp [semigroup_turn, add_comm]
      exact (((h 1).1 _).hasFDerivAt.comp_hasDerivAt θ h2).deriv
    rw [iteratedDeriv_succ', h1, Function.iterate_succ_apply]
    exact semi_angle_deriv z b _ fun n => semi_cls_gen (h (n + 1))

private theorem semi_grow_lift {g : (κ → ℝ) → ℝ} (hg : Semigroup_Grow g) :
    Semigroup_Grow fun z : κ ⊕ κ → ℝ => g fun i => z (Sum.inl i) := by
  obtain ⟨hm, C, K, hC, hK, h⟩ := hg
  refine ⟨hm.comp (by fun_prop), C, K, hC, hK, fun z => (h _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hK)) hC
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem semi_cls_lift : ∀ (n : ℕ) (g : (κ → ℝ) → ℝ), Semigroup_Cls n g →
    Semigroup_Cls n fun z : κ ⊕ κ → ℝ => g fun i => z (Sum.inl i) := by
  set P : (κ ⊕ κ → ℝ) →L[ℝ] (κ → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl i) with hP
  intro n
  induction n with
  | zero => exact fun g h => ⟨h.1.comp (by fun_prop), semi_grow_lift h.2⟩
  | succ n ih =>
    intro g h
    have hd : ∀ z : κ ⊕ κ → ℝ, HasFDerivAt (fun y : κ ⊕ κ → ℝ => g fun i => y (Sum.inl i))
        ((fderiv ℝ g (P z)).comp P) z := fun z =>
      (h.1 (P z)).hasFDerivAt.comp z P.hasFDerivAt
    refine ⟨fun z => (hd z).differentiableAt, semi_grow_lift h.2.1, ?_⟩
    rintro (j | j)
    · have : semigroup_d (Sum.inl j) (fun y : κ ⊕ κ → ℝ => g fun i => y (Sum.inl i)) =
          fun z => semigroup_d j g fun i => z (Sum.inl i) := by
        funext z
        have e : P (Pi.single (Sum.inl j) 1) = Pi.single j 1 := by
          funext i
          simp [hP, Pi.single_apply]
        rw [semigroup_d, (hd z).fderiv, ContinuousLinearMap.comp_apply, e]
        rfl
      rw [this]
      exact ih _ (h.2.2 j)
    · have : semigroup_d (Sum.inr j) (fun y : κ ⊕ κ → ℝ => g fun i => y (Sum.inl i)) =
          fun _ => 0 := by
        funext z
        have e : P (Pi.single (Sum.inr j) 1) = 0 := by
          funext i
          simp [hP]
        rw [semigroup_d, (hd z).fderiv, ContinuousLinearMap.comp_apply, e, map_zero]
      rw [this]
      exact semi_cls_const n 0

private theorem semi_lift_integral {g : (κ → ℝ) → ℝ} (hg : Measurable g) :
    ∫ z : κ ⊕ κ → ℝ, g (fun i => z (Sum.inl i)) ∂stdGauss (κ ⊕ κ) =
      ∫ x, g x ∂stdGauss κ := by
  have h := semi_mp_split (κ := κ)
  have h2 : ∫ q, g q.1 ∂(stdGauss κ).prod (stdGauss κ) = ∫ x, g x ∂stdGauss κ := by
    rw [integral_fun_fst]; simp
  rw [← h2]
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable
    (hg.comp measurable_fst).aestronglyMeasurable).symm

private theorem semi_semi_lift {g : (κ → ℝ) → ℝ} (hg : Measurable g) (t : ℝ)
    (z : κ ⊕ κ → ℝ) :
    semi t (fun y : κ ⊕ κ → ℝ => g fun i => y (Sum.inl i)) z =
      semi t g fun i => z (Sum.inl i) := by
  have hg' : Measurable fun y : κ ⊕ κ → ℝ => g fun i => y (Sum.inl i) := hg.comp (by fun_prop)
  rw [semi_eq hg', semi_eq hg]
  exact semi_lift_integral (g := fun u => g (Real.exp (-t) • (fun i => z (Sum.inl i)) +
    √(1 - Real.exp (-(2 * t))) • u)) (hg.comp (by fun_prop))

end Pair

/-! ### Spatial derivative tensors -/

section Tensor

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem semi_iter_cons {g : (κ → ℝ) → ℝ} (hg : ∀ n, Semigroup_Cls n g) (a : ℕ)
    (i : Fin a → κ) (j : κ) :
    (fun x => iteratedFDeriv ℝ (a + 1) g x
        fun k => Pi.single ((Fin.cons j i : Fin (a + 1) → κ) k) 1) =
      semigroup_d j fun x => iteratedFDeriv ℝ a g x fun k => Pi.single (i k) 1 := by
  have hc : ContDiff ℝ ∞ g := contDiff_infty.2 fun n => semi_contDiff n g (hg n)
  funext x
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ a g) x :=
    (hc.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top a)) x
  rw [semigroup_d, fderiv_continuousMultilinear_apply_const_apply hd,
    iteratedFDeriv_succ_apply_left]
  rfl

private theorem semi_iter_zero (g : (κ → ℝ) → ℝ) (i : Fin 0 → κ) :
    (fun x => iteratedFDeriv ℝ 0 g x fun k => Pi.single (i k) 1) = g := by
  funext x
  rw [iteratedFDeriv_zero_apply]

private theorem semi_iter_cls {g : (κ → ℝ) → ℝ} (hg : ∀ n, Semigroup_Cls n g) :
    ∀ (a : ℕ) (i : Fin a → κ) (n : ℕ),
      Semigroup_Cls n fun x => iteratedFDeriv ℝ a g x fun k => Pi.single (i k) 1
  | 0, i, n => by rw [semi_iter_zero]; exact hg n
  | a + 1, i, n => by
    rw [← Fin.cons_self_tail i, semi_iter_cons hg]
    exact (semi_iter_cls hg a (Fin.tail i) (n + 1)).2.2 _

private theorem semi_iter_semi {g : (κ → ℝ) → ℝ} (hg : ∀ n, Semigroup_Cls n g) {t : ℝ}
    (ht : 0 < t) : ∀ (a : ℕ) (i : Fin a → κ),
      (fun x => iteratedFDeriv ℝ a (semi t g) x fun k => Pi.single (i k) 1) =
        fun x => Real.exp (-(a * t)) *
          semi t (fun y => iteratedFDeriv ℝ a g y fun k => Pi.single (i k) 1) x
  | 0, i => by
    rw [semi_iter_zero, semi_iter_zero]
    simp
  | a + 1, i => by
    have hgg : Semigroup_Grow g := semi_cls_grow (hg 0)
    have hsg : ∀ n, Semigroup_Cls n (semi t g) := fun n => semi_cls n ht hgg
    rw [← Fin.cons_self_tail i, semi_iter_cons hsg, semi_iter_cons hg,
      semi_iter_semi hg ht a (Fin.tail i)]
    set H := fun y => iteratedFDeriv ℝ a g y fun k => Pi.single (Fin.tail i k) 1 with hH
    have hHc : ∀ n, Semigroup_Cls n H := fun n => semi_iter_cls hg a (Fin.tail i) n
    have hHg : Semigroup_Grow H := semi_cls_grow (hHc 0)
    funext x
    have h1 : semigroup_d (i 0) (fun y => Real.exp (-(a * t)) * semi t H y) x =
        Real.exp (-(a * t)) * semigroup_d (i 0) (semi t H) x := by
      unfold semigroup_d
      rw [fderiv_const_mul ((semi_cls 1 ht hHg).1 x)]
      rfl
    rw [h1, semi_D_semi (hHc 1).1 hHg (i 0) (semi_cls_grow ((hHc 1).2.2 (i 0))) ht, ← mul_assoc,
      ← Real.exp_add]
    congr 2
    push_cast; ring

private theorem semi_spatial_iter {q : (κ → ℝ) → ℝ} (hq : Semigroup_Grow q) {τ : ℝ}
    (h0 : 0 < τ) (a : ℕ) :
    (∀ i : Fin a → κ, Semigroup_Grow fun x =>
        iteratedFDeriv ℝ a (semi (a * τ) q) x fun k => Pi.single (i k) 1) ∧
      ∑ i : Fin a → κ, ∫ x, (iteratedFDeriv ℝ a (semi (a * τ) q) x
          fun k => Pi.single (i k) 1) ^ 2 ∂stdGauss κ ≤
        (1 / (2 * τ)) ^ a * ∫ x, q x ^ 2 ∂stdGauss κ := by
  induction a with
  | zero =>
    have e : ∀ i : Fin 0 → κ, (fun x => iteratedFDeriv ℝ 0 (semi (((0 : ℕ) : ℝ) * τ) q) x
        fun k => Pi.single (i k) 1) = q := by
      intro i
      rw [semi_iter_zero, Nat.cast_zero, zero_mul, semi_zero hq.1]
    refine ⟨fun i => by rw [e]; exact hq, ?_⟩
    have e' : ∀ (i : Fin 0 → κ) x, (iteratedFDeriv ℝ 0 (semi (((0 : ℕ) : ℝ) * τ) q) x
        fun k => Pi.single (i k) 1) = q x := fun i x => congrFun (e i) x
    simp only [e', Fintype.sum_unique, pow_zero, one_mul, le_refl]
  | succ a ih =>
    have haτ : 0 ≤ (a : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) h0.le
    have hpos : 0 < ((a + 1 : ℕ) : ℝ) * τ := by positivity
    have hf : ∀ n, Semigroup_Cls n (semi (((a + 1 : ℕ) : ℝ) * τ) q) := fun n => semi_cls n hpos hq
    refine ⟨fun i => semi_cls_grow (semi_iter_cls hf (a + 1) i 0), ?_⟩
    have e1 : semi (((a + 1 : ℕ) : ℝ) * τ) q = semi τ (semi (a * τ) q) := by
      rw [semi_comp hq h0.le haτ]
      congr 1
      push_cast; ring
    set G : (Fin a → κ) → (κ → ℝ) → ℝ := fun i x =>
      iteratedFDeriv ℝ a (semi (a * τ) q) x fun k => Pi.single (i k) 1 with hG
    have hGg : ∀ i, Semigroup_Grow (G i) := ih.1
    have e2 : ∀ i : Fin a → κ, (fun x => iteratedFDeriv ℝ a (semi τ (semi (a * τ) q)) x
        fun k => Pi.single (i k) 1) = fun x => Real.exp (-(a * τ)) * semi τ (G i) x := by
      intro i
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · have hGq : G i = q := by
          rw [hG]
          simp only
          rw [semi_iter_zero, Nat.cast_zero, zero_mul, semi_zero hq.1]
        rw [semi_iter_zero, hGq, Nat.cast_zero, zero_mul, semi_zero hq.1, neg_zero,
          Real.exp_zero]
        simp
      · have hapos : 0 < (a : ℝ) * τ := mul_pos (by exact_mod_cast ha) h0
        exact semi_iter_semi (fun n => semi_cls n hapos hq) h0 a i
    have e3 : ∀ (i : Fin a → κ) (j : κ),
        (fun x => iteratedFDeriv ℝ (a + 1) (semi (((a + 1 : ℕ) : ℝ) * τ) q) x
          fun k => Pi.single ((Fin.cons j i : Fin (a + 1) → κ) k) 1) =
        fun x => Real.exp (-(a * τ)) * semigroup_d j (semi τ (G i)) x := by
      intro i j
      rw [semi_iter_cons hf, e1, e2 i]
      funext x
      unfold semigroup_d
      rw [fderiv_const_mul ((semi_cls 1 h0 (hGg i)).1 x)]
      rfl
    have hsplit : ∀ F : (Fin (a + 1) → κ) → ℝ,
        ∑ i, F i = ∑ i : Fin a → κ, ∑ j, F (Fin.cons j i) := by
      intro F
      rw [← (Fin.consEquiv fun _ : Fin (a + 1) => κ).sum_comp F, Fintype.sum_prod_type_right]
      rfl
    rw [hsplit]
    have h1 : ∀ i : Fin a → κ, ∑ j, ∫ x,
        (iteratedFDeriv ℝ (a + 1) (semi (((a + 1 : ℕ) : ℝ) * τ) q) x
          fun k => Pi.single ((Fin.cons j i : Fin (a + 1) → κ) k) 1) ^ 2 ∂stdGauss κ ≤
        1 / (2 * τ) * ∫ x, G i x ^ 2 ∂stdGauss κ := by
      intro i
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) (semi_spatial (hGg i) h0)
      have e4 := fun x => congrFun (e3 i j) x
      simp only [e4, mul_pow]
      rw [integral_const_mul]
      refine mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) ?_
      exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [← Finset.mul_sum, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 (by positivity)

end Tensor

/-! ### The bounds of §46 -/

/-- The bounds and symmetries of the semigroup on bounded measurable functions. -/
theorem semi_basic {f g : (S → ℝ) → ℝ} {B t t' : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hB : ∀ x, |f x| ≤ B) (hB' : ∀ x, |g x| ≤ B) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    Measurable (semi t f) ∧ (∀ x, |semi t f x| ≤ B) ∧ semi t (semi t' f) = semi (t + t') f ∧
      ∫ x, semi t f x * g x ∂stdGauss S = ∫ x, f x * semi t g x ∂stdGauss S ∧
      ∫ x, |semi t f x| ∂stdGauss S ≤ ∫ x, |f x| ∂stdGauss S := by
  have hfg := semi_grow_bounded hf hB
  have hgg := semi_grow_bounded hg hB'
  have hab : Semigroup_Grow fun x => |f x| :=
    semi_grow_bounded (B := B) (by fun_prop) fun x => by rw [abs_abs]; exact hB x
  refine ⟨semi_measurable hf t, fun x => ou_contract 1 t B one_pos ht f hB x,
    semi_comp hfg ht ht', semi_symm hfg hgg ht, ?_⟩
  rw [← semi_integral hab ht]
  refine integral_mono (semi_grow_integrable (semi_grow hfg t)).abs
    (semi_grow_integrable (semi_grow hab t)) fun x => ?_
  change |semi t f x| ≤ semi t (fun y => |f y|) x
  rw [semi_eq hf, semi_eq hab.1]
  exact abs_integral_le_integral_abs

/-- `P_t f(X)` is the mean over `U` of `f` at the two rotations by `± arccos (e^{-t})` of the same
pair (§46.3). -/
theorem semi_rotation {f : (S → ℝ) → ℝ} {B t : ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (ht : 0 ≤ t) (x : S → ℝ) :
    semi t f x = ∫ y, (f (rotPt (x, y) (Real.arccos (Real.exp (-t)))) +
      f (rotPt (x, y) (-Real.arccos (Real.exp (-t))))) / 2 ∂stdGauss S := by
  obtain ⟨θ, hθ, hc, hs⟩ := semi_exp_angle ht
  rw [← hθ]
  have hfg := semi_grow_bounded hf hB
  set h : (S → ℝ) → ℝ := fun y => f (Real.cos θ • x + Real.sin θ • y) with hh
  have hhg : Semigroup_Grow h := semi_grow_affine hfg _ _ x
  have h1 : ∀ y, f (rotPt (x, y) θ) = h y := by
    intro y
    refine congrArg f (funext fun i => ?_)
    simp only [rotPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : ∀ y, f (rotPt (x, y) (-θ)) = h (-y) := by
    intro y
    refine congrArg f (funext fun i => ?_)
    simp only [rotPt, Real.cos_neg, Real.sin_neg, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul]
    ring
  have hmp := semi_mp_neg (ι := S)
  have i1 : Integrable h (stdGauss S) := semi_grow_integrable hhg
  have i2 : Integrable (fun y => h (-y)) (stdGauss S) := hmp.integrable_comp_of_integrable i1
  have h3 : ∫ y, h (-y) ∂stdGauss S = ∫ y, h y ∂stdGauss S := by
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable hhg.1.aestronglyMeasurable]
  simp only [h1, h2]
  rw [integral_div, integral_add i1 i2, h3, add_self_div_two, semi_eq hf, ← hc, ← hs]

/-- The derivative bound in the proof of (46.6) [eq:P40]: for `f = P_r q`, the `b`-th angular
derivative of the `a`-th spatial derivative tensor along a rotation has squared `L²` norm at most
`(C (a + b + 1)/r)^{a + 2b} ‖q‖²`, with an absolute constant. -/
theorem semi_jet : ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Type) [Fintype S] [DecidableEq S] (r B : ℝ)
    (q : (S → ℝ) → ℝ), 0 < r → r ≤ 1 → Measurable q → (∀ x, |q x| ≤ B) →
    ContDiff ℝ ∞ (semi r q) ∧ ∀ (a b : ℕ) (θ : ℝ),
      ∫ p, ∑ i : Fin a → S, iteratedDeriv b (fun θ' => iteratedFDeriv ℝ a (semi r q) (rotPt p θ')
          fun k => Pi.single (i k) 1) θ ^ 2 ∂(stdGauss S).prod (stdGauss S) ≤
        (C * (a + b + 1) / r) ^ (a + 2 * b) * ∫ x, q x ^ 2 ∂stdGauss S := by
  refine ⟨2, one_le_two, ?_⟩
  intro S _ _ r B q hr hr1 hq hB
  have hqg : Semigroup_Grow q := semi_grow_bounded hq hB
  have hf : ∀ n, Semigroup_Cls n (semi r q) := fun n => semi_cls n hr hqg
  refine ⟨contDiff_infty.2 fun n => semi_contDiff n _ (hf n), fun a b θ => ?_⟩
  set G : (Fin a → S) → (S ⊕ S → ℝ) → ℝ := fun i z =>
    iteratedFDeriv ℝ a (semi r q) (fun j => z (Sum.inl j)) fun k => Pi.single (i k) 1 with hG
  have hGc : ∀ i n, Semigroup_Cls n (G i) := fun i n =>
    semi_cls_lift n _ (semi_iter_cls hf a i n)
  have hLc : ∀ i, Semigroup_Grow (semigroup_gen^[b] (G i)) := fun i =>
    semi_cls_grow (semi_cls_gen_iter 0 b _ (hGc i (0 + b)))
  have hL2 : ∀ i, Integrable (fun z => semigroup_gen^[b] (G i) z ^ 2) (stdGauss (S ⊕ S)) :=
    fun i => semi_grow_integrable (semi_grow_sq (hLc i))
  have htr : ∫ p, ∑ i : Fin a → S, iteratedDeriv b (fun θ' => iteratedFDeriv ℝ a (semi r q)
        (rotPt p θ') fun k => Pi.single (i k) 1) θ ^ 2 ∂(stdGauss S).prod (stdGauss S) =
      ∑ i, ∫ z, semigroup_gen^[b] (G i) z ^ 2 ∂stdGauss (S ⊕ S) := by
    set F : (S ⊕ S → ℝ) → ℝ := fun z => ∑ i, semigroup_gen^[b] (G i) z ^ 2 with hF
    have hFm : Measurable F := Finset.measurable_sum _ fun i _ => (hLc i).1.pow_const 2
    have hrot := semi_mp_rot (κ := S) θ
    have helim := semi_mp_elim (κ := S)
    have h1 : (fun p : (S → ℝ) × (S → ℝ) => ∑ i : Fin a → S, iteratedDeriv b (fun θ' =>
          iteratedFDeriv ℝ a (semi r q) (rotPt p θ') fun k => Pi.single (i k) 1) θ ^ 2) =
        fun p => F (Real.cos θ • Sum.elim p.1 p.2 +
          Real.sin θ • semigroup_turn (Sum.elim p.1 p.2)) := by
      funext p
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : (fun θ' => iteratedFDeriv ℝ a (semi r q) (rotPt p θ')
            fun k => Pi.single (i k) 1) =
          fun θ' => G i (Real.cos θ' • Sum.elim p.1 p.2 +
            Real.sin θ' • semigroup_turn (Sum.elim p.1 p.2)) := by
        funext θ'
        have : rotPt p θ' = fun j => (Real.cos θ' • Sum.elim p.1 p.2 +
            Real.sin θ' • semigroup_turn (Sum.elim p.1 p.2)) (Sum.inl j) := by
          funext j
          simp [rotPt, semigroup_turn, mul_comm]
        rw [this]
      rw [e, semi_angle_deriv (Sum.elim p.1 p.2) b (G i) (hGc i)]
    have h2 : ∫ p, F (Real.cos θ • Sum.elim p.1 p.2 +
          Real.sin θ • semigroup_turn (Sum.elim p.1 p.2)) ∂(stdGauss S).prod (stdGauss S) =
        ∫ z, F z ∂stdGauss (S ⊕ S) := by
      have h3 := hrot.comp helim
      conv_rhs => rw [← h3.map_eq]
      rw [integral_map h3.measurable.aemeasurable hFm.aestronglyMeasurable]
      rfl
    rw [h1, h2, hF, integral_finsetSum _ fun i _ => hL2 i]
  rw [htr]
  have hq2 : 0 ≤ ∫ x, q x ^ 2 ∂stdGauss S := integral_nonneg fun _ => sq_nonneg _
  rcases Nat.eq_zero_or_pos (a + b) with hn | hn
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    have e : ∀ i : Fin 0 → S, G i = fun z => semi r q fun j => z (Sum.inl j) := by
      intro i
      funext z
      simp only [hG, iteratedFDeriv_zero_apply]
    simp only [Function.iterate_zero, id_eq, e, Fintype.sum_unique, Nat.mul_zero, Nat.add_zero,
      pow_zero, one_mul]
    rw [semi_lift_integral (g := fun x => semi r q x ^ 2)
      ((semi_measurable hq r).pow_const 2)]
    exact semi_L2 hqg hr.le
  set n : ℝ := (a : ℝ) + b with hndef
  have hn1 : 1 ≤ n := by rw [hndef]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  set τ := r / n with hτ
  have hτ0 : 0 < τ := div_pos hr hn0
  have hτ1 : τ ≤ 1 := by
    rw [hτ, div_le_one hn0]; linarith
  have hsum : (b : ℝ) * τ + a * τ = r := by
    rw [hτ, hndef]
    have : (a : ℝ) + b ≠ 0 := by rw [← hndef]; exact hn0.ne'
    field_simp
    ring
  have haτ : 0 ≤ (a : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτ0.le
  have hbτ : 0 ≤ (b : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτ0.le
  have hsp := semi_spatial_iter (κ := S) hqg hτ0 a
  set H : (Fin a → S) → (S → ℝ) → ℝ := fun i x =>
    iteratedFDeriv ℝ a (semi (a * τ) q) x fun k => Pi.single (i k) 1 with hH
  have hHg : ∀ i, Semigroup_Grow (H i) := hsp.1
  have hfsplit : semi r q = semi (b * τ) (semi (a * τ) q) := by
    rw [semi_comp hqg hbτ haτ, hsum]
  have hcomm : ∀ i : Fin a → S, (fun x => iteratedFDeriv ℝ a (semi r q) x
        fun k => Pi.single (i k) 1) =
      fun x => Real.exp (-(a * (b * τ))) * semi (b * τ) (H i) x := by
    intro i
    rcases Nat.eq_zero_or_pos b with hb | hb
    · have hb' : (b : ℝ) * τ = 0 := by rw [hb, Nat.cast_zero, zero_mul]
      rw [hfsplit, hb', mul_zero, neg_zero, Real.exp_zero,
        semi_zero (semi_measurable hq _), semi_zero (hHg i).1]
      simp only [one_mul, hH]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have hHq : H i = q := by
        rw [hH]
        simp only
        rw [semi_iter_zero, Nat.cast_zero, zero_mul, semi_zero hq]
      rw [semi_iter_zero, hfsplit, hHq, Nat.cast_zero, zero_mul, zero_mul, semi_zero hq,
        neg_zero, Real.exp_zero]
      simp
    have hapos : 0 < (a : ℝ) * τ := mul_pos (by exact_mod_cast ha) hτ0
    have hbpos : 0 < (b : ℝ) * τ := mul_pos (by exact_mod_cast hb) hτ0
    rw [hfsplit]
    exact semi_iter_semi (fun m => semi_cls m hapos hqg) hbpos a i
  set Hl : (Fin a → S) → (S ⊕ S → ℝ) → ℝ := fun i z => H i fun j => z (Sum.inl j) with hHl
  have hHlg : ∀ i, Semigroup_Grow (Hl i) := fun i => semi_grow_lift (hHg i)
  have hGH : ∀ i, G i = fun z => Real.exp (-(a * (b * τ))) * semi (b * τ) (Hl i) z := by
    intro i
    funext z
    rw [hHl, semi_semi_lift (hHg i).1]
    exact congrFun (hcomm i) _
  have hterm : ∀ i, ∫ z, semigroup_gen^[b] (G i) z ^ 2 ∂stdGauss (S ⊕ S) ≤
      (3 / (2 * τ ^ 2)) ^ b * ∫ x, H i x ^ 2 ∂stdGauss S := by
    intro i
    set c := Real.exp (-(a * (b * τ))) with hc
    have hc1 : c ^ 2 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg _) hbτ)))
    have hL : semigroup_gen^[b] (G i) =
        fun z => c * semigroup_gen^[b] (semi (b * τ) (Hl i)) z := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · rw [hGH i]
        subst hb
        rfl
      have hbpos : 0 < (b : ℝ) * τ := mul_pos (by exact_mod_cast hb) hτ0
      rw [hGH i]
      exact semi_gen_const_mul c b _ fun m => semi_cls m hbpos (hHlg i)
    have hit := (semi_angle_iter (κ := S) (hHlg i) hτ0 hτ1 b).2
    have hint : ∫ z, Hl i z ^ 2 ∂stdGauss (S ⊕ S) = ∫ x, H i x ^ 2 ∂stdGauss S :=
      semi_lift_integral (g := fun x => H i x ^ 2) ((hHg i).1.pow_const 2)
    rw [hint] at hit
    rw [hL]
    simp only [mul_pow]
    rw [integral_const_mul]
    exact (mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) hc1).trans hit
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsp.2 (by positivity)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hq2
  set M : ℝ := 2 * (a + b + 1) / r with hM
  have hMn : M = 2 * (n + 1) / r := by rw [hM, hndef]
  have hinv : 1 / τ = n / r := by rw [hτ, one_div_div]
  have h1 : 1 / (2 * τ) ≤ M := by
    have e : 1 / (2 * τ) = n / (2 * r) := by
      rw [hτ]; field_simp
    rw [e, hMn, div_le_div_iff₀ (by positivity) hr]
    nlinarith [mul_pos hr hn0]
  have h2 : 3 / (2 * τ ^ 2) ≤ M ^ 2 := by
    have e : 3 / (2 * τ ^ 2) = 3 * n ^ 2 / (2 * r ^ 2) := by
      rw [hτ]; field_simp
    rw [e, hMn, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 3 * n ^ 2 ≤ 2 * (2 * (n + 1)) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg r)
    linarith
  calc (3 / (2 * τ ^ 2)) ^ b * (1 / (2 * τ)) ^ a ≤ (M ^ 2) ^ b * M ^ a :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h2 b)
          (pow_le_pow_left₀ (by positivity) h1 a) (by positivity) (by positivity)
    _ = M ^ (a + 2 * b) := by rw [← pow_mul, ← pow_add, add_comm]

/-- The integrand of the second-norm bound in the proof of (46.6) [eq:P40] is integrable. -/
theorem semi_jet_integrable {S : Type} [Fintype S] [DecidableEq S] {r B : ℝ} {q : (S → ℝ) → ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hq : Measurable q) (hB : ∀ x, |q x| ≤ B) (a b : ℕ) (θ : ℝ) :
    Integrable (fun p : (S → ℝ) × (S → ℝ) => ∑ i : Fin a → S,
      iteratedDeriv b (fun θ' => iteratedFDeriv ℝ a (semi r q) (rotPt p θ')
        fun k => Pi.single (i k) 1) θ ^ 2) ((stdGauss S).prod (stdGauss S)) := by
  have hf : ∀ n, Semigroup_Cls n (semi r q) := fun n => semi_cls n hr (semi_grow_bounded hq hB)
  refine integrable_finsetSum _ fun i _ => ?_
  set G : (S ⊕ S → ℝ) → ℝ := fun z =>
    iteratedFDeriv ℝ a (semi r q) (fun j => z (Sum.inl j)) fun k => Pi.single (i k) 1 with hG
  have hGc : ∀ n, Semigroup_Cls n G := fun n => semi_cls_lift n _ (semi_iter_cls hf a i n)
  have hL : Semigroup_Grow (semigroup_gen^[b] G) :=
    semi_cls_grow (semi_cls_gen_iter 0 b _ (hGc (0 + b)))
  have h := (semi_mp_rot (κ := S) θ).comp (semi_mp_elim (κ := S))
  refine (h.integrable_comp_of_integrable (semi_grow_integrable (semi_grow_sq hL))).congr
    (Filter.Eventually.of_forall fun p => ?_)
  have e : (fun θ' => iteratedFDeriv ℝ a (semi r q) (rotPt p θ') fun k => Pi.single (i k) 1) =
      fun θ' => G (Real.cos θ' • Sum.elim p.1 p.2 +
        Real.sin θ' • semigroup_turn (Sum.elim p.1 p.2)) := by
    funext θ'
    have : rotPt p θ' = fun j => (Real.cos θ' • Sum.elim p.1 p.2 +
        Real.sin θ' • semigroup_turn (Sum.elim p.1 p.2)) (Sum.inl j) := by
      funext j
      simp [rotPt, semigroup_turn, mul_comm]
    rw [this]
  simp only [Function.comp_apply]
  rw [e, semi_angle_deriv (Sum.elim p.1 p.2) b G hGc]

private theorem semi_gibbs {h : (S → ℝ) → ℝ} (hh : Measurable h)
    (h01 : ∀ w, 0 ≤ h w ∧ h w ≤ 1) :
    ∑ i, (∫ w, h w * w i ∂stdGauss S) ^ 2 ≤
      (∫ w, h w ∂stdGauss S) ^ 2 * (2 * -Real.log (∫ w, h w ∂stdGauss S)) := by
  have hhg : Semigroup_Grow h := semi_grow_bounded hh (B := 1) fun w =>
    abs_le.2 ⟨by linarith [(h01 w).1], (h01 w).2⟩
  set p := ∫ w, h w ∂stdGauss S with hp
  set m : S → ℝ := fun i => ∫ w, h w * w i ∂stdGauss S with hm
  change ∑ i, m i ^ 2 ≤ _
  have hp0 : 0 ≤ p := integral_nonneg fun w => (h01 w).1
  rcases hp0.eq_or_lt with h0 | h0
  · have h1 : h =ᵐ[stdGauss S] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun w => (h01 w).1) (semi_grow_integrable hhg)).1
        h0.symm
    have h2 : ∀ i, m i = 0 := fun i => by
      refine integral_eq_zero_of_ae (h1.mono fun w hw => ?_)
      simp [hw]
    simp [h2, ← h0]
  set v : S → ℝ := fun i => m i / p with hv
  set V := ∑ i, v i ^ 2 with hV
  set E : (S → ℝ) → ℝ := fun w => Real.exp (∑ i, v i * w i) with hE
  have hEg : Semigroup_Grow E := by
    refine ⟨by fun_prop, 1, ∑ i, |v i|, zero_le_one, Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun w => ?_⟩
    rw [one_mul, abs_of_pos (Real.exp_pos _ : 0 < E w)]
    refine Real.exp_le_exp.2 ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)) (abs_nonneg _)
  have hEint : ∫ w, E w ∂stdGauss S = Real.exp (V / 2) := by
    have h1 := semi_shift (fun _ : S → ℝ => (1 : ℝ)) v
    have h2 : (fun w : S → ℝ => (1 : ℝ) * Real.exp (∑ i, (v i * w i - v i ^ 2 / 2))) =
        fun w => E w * Real.exp (-(V / 2)) := by
      funext w
      rw [one_mul, hE, ← Real.exp_add, Finset.sum_sub_distrib, ← Finset.sum_div, ← hV,
        sub_eq_add_neg]
    rw [h2, integral_mul_const, integral_const, probReal_univ, one_smul] at h1
    rw [Real.exp_neg] at h1
    exact ((eq_mul_inv_iff_mul_eq₀ (Real.exp_pos _).ne').1 h1).symm.trans (one_mul _)
  have hlow : Real.exp V * p ≤ ∫ w, h w * E w ∂stdGauss S := by
    have i1 : ∀ i, Integrable (fun w => h w * w i) (stdGauss S) := fun i =>
      semi_grow_integrable (semi_grow_mul hhg (semi_grow_coord i))
    have i2 : Integrable h (stdGauss S) := semi_grow_integrable hhg
    have e1 : (fun w => Real.exp V * (h w * (1 - V) + ∑ i, v i * (h w * w i))) =
        fun w => h w * (Real.exp V * (1 + (∑ i, v i * w i) - V)) := by
      funext w
      have : ∑ i, v i * (h w * w i) = h w * ∑ i, v i * w i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; ring
    have i4 : Integrable (fun w => ∑ i, v i * (h w * w i)) (stdGauss S) :=
      integrable_finsetSum _ fun i _ => (i1 i).const_mul _
    have i3 : Integrable (fun w => h w * (1 - V) + ∑ i, v i * (h w * w i)) (stdGauss S) :=
      (i2.mul_const _).add i4
    have e2 : ∫ w, Real.exp V * (h w * (1 - V) + ∑ i, v i * (h w * w i)) ∂stdGauss S =
        Real.exp V * p := by
      rw [integral_const_mul, integral_add (i2.mul_const _) i4, integral_mul_const,
        integral_finsetSum _ fun i _ => (i1 i).const_mul _, ← hp]
      congr 1
      have h3 : ∑ i, ∫ w, v i * (h w * w i) ∂stdGauss S = p * V := by
        rw [hV, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul]
        change v i * m i = p * v i ^ 2
        rw [hv]
        field_simp
      rw [h3]; ring
    rw [← e2]
    refine integral_mono (i3.const_mul _)
      (semi_grow_integrable (semi_grow_mul hhg hEg)) fun w => ?_
    rw [congrFun e1 w]
    refine mul_le_mul_of_nonneg_left ?_ (h01 w).1
    have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((∑ i, v i * w i) - V))
      (Real.exp_pos V).le
    rw [← Real.exp_add, add_sub_cancel] at h4
    exact (le_of_eq (by ring)).trans h4
  have hup : ∫ w, h w * E w ∂stdGauss S ≤ Real.exp (V / 2) := by
    rw [← hEint]
    refine integral_mono (semi_grow_integrable (semi_grow_mul hhg hEg))
      (semi_grow_integrable hEg) fun w => ?_
    exact mul_le_of_le_one_left (Real.exp_pos _).le (h01 w).2
  have hlog : V + Real.log p ≤ V / 2 := by
    have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) h0) (hlow.trans hup)
    rwa [Real.log_mul (Real.exp_pos _).ne' h0.ne', Real.log_exp, Real.log_exp] at h1
  have hmV : ∑ i, m i ^ 2 = p ^ 2 * V := by
    rw [hV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv]
    field_simp
  rw [hmV]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

private theorem semi_log_bound {p b : ℝ} (hp : 0 ≤ p) (hb : 0 < b) (hb1 : b ≤ 1) :
    p ^ 2 * -Real.log p ≤ Real.log (2 / b) * (p + b) ^ 2 := by
  have h2 : Real.log 2 ≤ Real.log (2 / b) := by
    refine Real.log_le_log two_pos ?_
    rw [le_div_iff₀ hb]; linarith
  have h3 : (1 / 4 : ℝ) ≤ Real.log (2 / b) := by
    have := Real.log_two_gt_d9
    linarith
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0]
    have : 0 ≤ Real.log (2 / b) := by linarith
    simpa using mul_nonneg this (sq_nonneg b)
  have h4 : -Real.log p = Real.log (2 / b) + Real.log (b / (2 * p)) := by
    rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_inv]
    congr 1
    field_simp
  have h5 : Real.log (b / (2 * p)) ≤ b / (2 * p) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h6 : p ^ 2 * Real.log (b / (2 * p)) ≤ p * b / 2 := by
    refine (mul_le_mul_of_nonneg_left h5 (sq_nonneg p)).trans_eq ?_
    field_simp
  have h7 : p * b / 2 ≤ 2 * (p * b) * Real.log (2 / b) := by
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * (p * b) by positivity)
    linarith
  have h8 : 0 ≤ Real.log (2 / b) * b ^ 2 := mul_nonneg (by linarith) (sq_nonneg b)
  rw [h4]
  nlinarith

/-- The logarithmic gradient in §46.3: for `0 ≤ q ≤ 1` and `f = P_r q`, `0 < r ≤ 1`,
`|∇ log (f + b₀)| ≤ C √(log (2/b₀)/r)` at every point. -/
theorem semi_log_gradient : ∃ C : ℝ, 0 < C ∧ ∀ (S : Type) [Fintype S] [DecidableEq S] (r b₀ : ℝ)
    (q : (S → ℝ) → ℝ), 0 < r → r ≤ 1 → 0 < b₀ → b₀ ≤ 1 → Measurable q → (∀ x, 0 ≤ q x ∧ q x ≤ 1) →
    ∀ x, ∑ i, (fderiv ℝ (semi r q) x (Pi.single i 1)) ^ 2 ≤
      C * Real.log (2 / b₀) / r * (semi r q x + b₀) ^ 2 := by
  refine ⟨1, one_pos, ?_⟩
  intro S _ _ r b₀ q hr _ hb hb1 hq hq01 x
  have hqg : Semigroup_Grow q := semi_grow_bounded hq (B := 1) fun y =>
    abs_le.2 ⟨by linarith [(hq01 y).1], (hq01 y).2⟩
  set a := Real.exp (-r) with ha
  set σ := √(1 - Real.exp (-(2 * r))) with hσ
  set h : (S → ℝ) → ℝ := fun w => q (a • x + σ • w) with hh
  have hhm : Measurable h := hq.comp (by fun_prop)
  set p := ∫ w, h w ∂stdGauss S with hp
  have hsemi : semi r q x = p := semi_eq hq r x
  have hD : ∀ i, fderiv ℝ (semi r q) x (Pi.single i 1) =
      a / σ * ∫ w, h w * w i ∂stdGauss S := fun i => semi_D_eq hqg hr x i
  have hpos : 0 < 1 - Real.exp (-(2 * r)) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hκ : (a / σ) ^ 2 ≤ 1 / (2 * r) := by
    have h1 : σ ^ 2 = 1 - Real.exp (-(2 * r)) := Real.sq_sqrt hpos.le
    have h2 : a ^ 2 = Real.exp (-(2 * r)) := by
      rw [ha, sq, ← Real.exp_add]; ring_nf
    rw [div_pow, h1, h2, div_le_div_iff₀ hpos (by linarith)]
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * r))
      (Real.exp_pos (-(2 * r))).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
    linarith
  have hg := semi_gibbs (S := S) hhm fun w => hq01 _
  have hp0 : 0 ≤ p := integral_nonneg fun w => (hq01 _).1
  simp only [hD, mul_pow, ← Finset.mul_sum]
  rw [hsemi, one_mul]
  refine (mul_le_mul hκ hg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  rw [← hp]
  have e : 1 / (2 * r) * (p ^ 2 * (2 * -Real.log p)) = p ^ 2 * -Real.log p / r := by
    field_simp
  rw [e, div_mul_eq_mul_div]
  exact (div_le_div_iff_of_pos_right hr).2 (semi_log_bound hp0 hb hb1)

end AndersonEdge.Exposure
