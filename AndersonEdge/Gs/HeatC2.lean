module

public import AndersonEdge.Gs.Heat
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Second derivatives of the inverse of `1 - Δ`

The classical equation `-Δw + w = f`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace AndersonEdge

/-! ### The kernel

These facts serve the elliptic regularity of the minimizers of (5.3) [pt:action] at mesh zero,
used in §4.2 [ext:4.2]. -/

/-- Lebesgue measure on the plane is a Haar measure, as used for the translations and the scaling
in the heat semigroup. -/
private lemma heatC2_isAddHaarMeasure : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] heatC2_isAddHaarMeasure

/-- The heat kernel is nonnegative at positive times. -/
private lemma heatC2_kernel_nonneg {t : ℝ} (ht : 0 < t) (x : ℝ × ℝ) : 0 ≤ heat t x := by
  unfold heat
  positivity

/-- The heat kernel is continuous in space. -/
private lemma heatC2_kernel_continuous (t : ℝ) : Continuous (heat t) := by
  unfold heat
  fun_prop

/-- The heat kernel is a product of two one-dimensional Gaussians. -/
private lemma heatC2_kernel_eq_mul (t : ℝ) (x : ℝ × ℝ) : heat t x = (4 * Real.pi * t)⁻¹ *
    (Real.exp (-(4 * t)⁻¹ * x.1 ^ 2) * Real.exp (-(4 * t)⁻¹ * x.2 ^ 2)) := by
  unfold heat
  rw [← Real.exp_add]
  congr 2
  ring

/-- The heat kernel is integrable. -/
private lemma heatC2_kernel_integrable {t : ℝ} (ht : 0 < t) : Integrable (heat t) := by
  have hb : (0 : ℝ) < (4 * t)⁻¹ := by positivity
  exact (((integrable_exp_neg_mul_sq hb).mul_prod (integrable_exp_neg_mul_sq hb)).const_mul
    (4 * Real.pi * t)⁻¹).congr (Eventually.of_forall fun x => (heatC2_kernel_eq_mul t x).symm)

/-- The heat kernel has integral one. -/
private lemma heatC2_kernel_integral {t : ℝ} (ht : 0 < t) : ∫ x, heat t x = 1 := by
  have e : (fun x => heat t x) = fun x : ℝ × ℝ => (4 * Real.pi * t)⁻¹ *
      (Real.exp (-(4 * t)⁻¹ * x.1 ^ 2) * Real.exp (-(4 * t)⁻¹ * x.2 ^ 2)) :=
    funext (heatC2_kernel_eq_mul t)
  rw [e, integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun s : ℝ => Real.exp (-(4 * t)⁻¹ * s ^ 2))
      (fun s : ℝ => Real.exp (-(4 * t)⁻¹ * s ^ 2)), integral_gaussian,
    Real.mul_self_sqrt (by positivity)]
  field_simp

/-- The first absolute moments of the heat kernel are finite. -/
private lemma heatC2_kernel_moment {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ × ℝ => heat t x * |x.1|) ∧
      Integrable (fun x : ℝ × ℝ => heat t x * |x.2|) := by
  have hb : (0 : ℝ) < (4 * t)⁻¹ := by positivity
  have h0 := integrable_exp_neg_mul_sq hb
  have h1 : Integrable fun s : ℝ => |s| * Real.exp (-(4 * t)⁻¹ * s ^ 2) := by
    refine (integrable_mul_exp_neg_mul_sq hb).norm.congr (Eventually.of_forall fun s => ?_)
    simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
  constructor
  · refine ((h1.mul_prod h0).const_mul (4 * Real.pi * t)⁻¹).congr (Eventually.of_forall fun x => ?_)
    simp only [heatC2_kernel_eq_mul t x]
    ring
  · refine ((h0.mul_prod h1).const_mul (4 * Real.pi * t)⁻¹).congr (Eventually.of_forall fun x => ?_)
    simp only [heatC2_kernel_eq_mul t x]
    ring

/-- The moment of the heat kernel at time one that bounds the derivatives in time and space. -/
private lemma heatC2_kernel_moment_one :
    Integrable fun w : ℝ × ℝ => heat 1 w * (|w.1| + |w.2|) := by
  refine ((heatC2_kernel_moment one_pos).1.add (heatC2_kernel_moment one_pos).2).congr
    (Eventually.of_forall fun w => ?_)
  simp only [Pi.add_apply]
  ring

/-- Scaling `z = √t w` turns an integral against the heat kernel at time `t` into one against the
kernel at time one. -/
private lemma heatC2_scale {t : ℝ} (ht : 0 < t) (G : ℝ × ℝ → ℝ) :
    ∫ z, heat t z * G z = ∫ w, heat 1 w * G (Real.sqrt t • w) := by
  have h2 := Measure.integral_comp_smul volume (fun z : ℝ × ℝ => heat t z * G z) (Real.sqrt t)
  have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hfr, Real.sq_sqrt ht.le, abs_of_pos (inv_pos.2 ht), smul_eq_mul] at h2
  have h3 : ∀ w : ℝ × ℝ, heat t (Real.sqrt t • w) = t⁻¹ * heat 1 w := by
    intro w
    unfold heat
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, Real.sq_sqrt ht.le]
    rw [show -(t * w.1 ^ 2 + t * w.2 ^ 2) / (4 * t) = -(w.1 ^ 2 + w.2 ^ 2) / (4 * 1) by
      field_simp]
    rw [mul_one, mul_inv]
    ring
  have e : (∫ z, heat t z * G z) =
      t * ∫ w, heat t (Real.sqrt t • w) * G (Real.sqrt t • w) := by
    rw [h2, mul_inv_cancel_left₀ ht.ne']
  rw [e, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [h3]
  field_simp

/-- The semigroup written as an average against the heat kernel at time one. -/
private lemma heatC2_heatOp_eq {t : ℝ} (ht : 0 < t) (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    heatOp t g x = ∫ w, heat 1 w * g (x - Real.sqrt t • w) := by
  rw [← heatC2_scale ht fun z => g (x - z)]
  unfold heatOp
  rw [← integral_sub_left_eq_self (fun y => heat t (x - y) • g y) volume x]
  simp only [sub_sub_cancel, smul_eq_mul]

/-- The inverse of `1 - Δ` written with the averages against the heat kernel at time one. -/
private lemma heatC2_yuk_eq (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    yuk g x = ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-t) * ∫ w, heat 1 w * g (x - Real.sqrt t • w) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [heatC2_heatOp_eq ht]

/-! ### Averages of bounded continuous data -/

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The averages of a bounded continuous function against the heat kernel are bounded by the same
constant and are jointly continuous in time and space. -/
private lemma heatC2_avg {g : ℝ × ℝ → F} {C : ℝ} (hg : Continuous g) (hC : ∀ x, ‖g x‖ ≤ C) :
    (Continuous fun p : ℝ × (ℝ × ℝ) => ∫ w, heat 1 w • g (p.2 - Real.sqrt p.1 • w)) ∧
      ∀ (t : ℝ) (x : ℝ × ℝ), Integrable (fun w => heat 1 w • g (x - Real.sqrt t • w)) ∧
        ‖∫ w, heat 1 w • g (x - Real.sqrt t • w)‖ ≤ C := by
  have hle : ∀ (t : ℝ) (x w : ℝ × ℝ),
      ‖heat 1 w • g (x - Real.sqrt t • w)‖ ≤ heat 1 w * C := by
    intro t x w
    rw [norm_smul, Real.norm_of_nonneg (heatC2_kernel_nonneg one_pos w)]
    exact mul_le_mul_of_nonneg_left (hC _) (heatC2_kernel_nonneg one_pos w)
  have hm : ∀ (t : ℝ) (x : ℝ × ℝ),
      AEStronglyMeasurable fun w => heat 1 w • g (x - Real.sqrt t • w) := fun t x =>
    ((heatC2_kernel_continuous 1).smul (hg.comp (by fun_prop))).aestronglyMeasurable
  have maj : Integrable fun w => heat 1 w * C :=
    (heatC2_kernel_integrable one_pos).mul_const C
  refine ⟨continuous_of_dominated (fun p => hm p.1 p.2)
    (fun p => Eventually.of_forall (hle p.1 p.2)) maj (Eventually.of_forall fun w => ?_),
    fun t x => ⟨maj.mono' (hm t x) (Eventually.of_forall (hle t x)), ?_⟩⟩
  · exact (hg.comp (by fun_prop)).const_smul (heat 1 w)
  · refine (norm_integral_le_of_norm_le maj (Eventually.of_forall (hle t x))).trans_eq ?_
    rw [integral_mul_const, heatC2_kernel_integral one_pos, one_mul]

/-- The integral in time of the averages of a bounded continuous function converges, is bounded by
the same constant and is continuous in space. -/
private lemma heatC2_time {g : ℝ × ℝ → F} {C : ℝ} (hg : Continuous g) (hC : ∀ x, ‖g x‖ ≤ C) :
    (∀ x, IntegrableOn (fun t => Real.exp (-t) • ∫ w, heat 1 w • g (x - Real.sqrt t • w))
      (Set.Ioi 0)) ∧
    (∀ x, ‖∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-t) • ∫ w, heat 1 w • g (x - Real.sqrt t • w)‖ ≤ C) ∧
    Continuous fun x => ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-t) • ∫ w, heat 1 w • g (x - Real.sqrt t • w) := by
  have hA := heatC2_avg hg hC
  have hm : ∀ x : ℝ × ℝ, AEStronglyMeasurable
      (fun t => Real.exp (-t) • ∫ w, heat 1 w • g (x - Real.sqrt t • w))
      (volume.restrict (Set.Ioi (0 : ℝ))) := fun x =>
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).smul
      (hA.1.comp (by fun_prop : Continuous fun t : ℝ => (t, x)))).aestronglyMeasurable
  have hle : ∀ (x : ℝ × ℝ) (t : ℝ),
      ‖Real.exp (-t) • ∫ w, heat 1 w • g (x - Real.sqrt t • w)‖ ≤ Real.exp (-t) * C := by
    intro x t
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hA.2 t x).2 (Real.exp_pos _).le
  have maj : IntegrableOn (fun t => Real.exp (-t) * C) (Set.Ioi 0) := by
    have h0 := (exp_neg_integrableOn_Ioi 0 one_pos).mul_const C
    simpa only [neg_one_mul, IntegrableOn] using h0
  refine ⟨fun x => maj.mono' (hm x) (Eventually.of_forall (hle x)), fun x => ?_,
    continuous_of_dominated hm (fun x => Eventually.of_forall (hle x)) maj
      (Eventually.of_forall fun t => ?_)⟩
  · refine (norm_integral_le_of_norm_le maj (Eventually.of_forall (hle x))).trans_eq ?_
    rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  · exact (hA.1.comp (by fun_prop : Continuous fun x : ℝ × ℝ => (t, x))).const_smul
      (Real.exp (-t))

end

/-! ### First derivatives of `C¹` data -/

/-- A linear form on the plane is given by its two entries. -/
private lemma heatC2_clm_apply (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) :
    L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- A linear form on the plane is bounded by the sum of its two entries. -/
private lemma heatC2_norm_clm_le (L : ℝ × ℝ →L[ℝ] ℝ) : ‖L‖ ≤ |L (1, 0)| + |L (0, 1)| := by
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  have h1 : |v.1| ≤ ‖v‖ := norm_fst_le v
  have h2 : |v.2| ≤ ‖v‖ := norm_snd_le v
  rw [heatC2_clm_apply L v, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul, mul_comm (|L (1, 0)|), mul_comm (|L (0, 1)|)]
  gcongr

/-- For bounded `C¹` data with bounded derivative the derivative passes to the data. -/
private lemma heatC2_yuk_hasFDerivAt {f : ℝ × ℝ → ℝ} {B C : ℝ} (h : ContDiff ℝ 1 f)
    (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (x₀ : ℝ × ℝ) :
    HasFDerivAt (yuk f) (∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-t) • ∫ w, heat 1 w • fderiv ℝ f (x₀ - Real.sqrt t • w)) x₀ := by
  have hfc : Continuous f := h.continuous
  have hdc : Continuous (fderiv ℝ f) := h.continuous_fderiv one_ne_zero
  have hB' : ∀ x, ‖f x‖ ≤ B := fun x => (Real.norm_eq_abs _).trans_le (hB x)
  have hA := heatC2_avg hfc hB'
  have hD := heatC2_avg hdc hC
  have inner : ∀ (t : ℝ) (x : ℝ × ℝ),
      HasFDerivAt (fun x => ∫ w, heat 1 w * f (x - Real.sqrt t • w))
        (∫ w, heat 1 w • fderiv ℝ f (x - Real.sqrt t • w)) x := by
    intro t x
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
      (s := Set.univ) (F := fun x w => heat 1 w * f (x - Real.sqrt t • w))
      (F' := fun x w => heat 1 w • fderiv ℝ f (x - Real.sqrt t • w))
      (bound := fun w => heat 1 w * C) univ_mem
      (Eventually.of_forall fun x => ((hA.2 t x).1).aestronglyMeasurable) ((hA.2 t x).1)
      ((hD.2 t x).1).aestronglyMeasurable (Eventually.of_forall fun w y _ => ?_)
      ((heatC2_kernel_integrable one_pos).mul_const C) (Eventually.of_forall fun w y _ => ?_)
    · rw [norm_smul, Real.norm_of_nonneg (heatC2_kernel_nonneg one_pos w)]
      exact mul_le_mul_of_nonneg_left (hC _) (heatC2_kernel_nonneg one_pos w)
    · have h1 := ((h.differentiable one_ne_zero (y - Real.sqrt t • w)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const (Real.sqrt t • w))).const_mul (heat 1 w)
      rwa [ContinuousLinearMap.comp_id] at h1
  have e : yuk f = fun x => ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-t) * ∫ w, heat 1 w * f (x - Real.sqrt t • w) := funext (heatC2_yuk_eq f)
  have maj : IntegrableOn (fun t => Real.exp (-t) * C) (Set.Ioi 0) := by
    have h0 := (exp_neg_integrableOn_Ioi 0 one_pos).mul_const C
    simpa only [neg_one_mul, IntegrableOn] using h0
  rw [e]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (s := Set.univ)
    (F := fun x t => Real.exp (-t) * ∫ w, heat 1 w * f (x - Real.sqrt t • w))
    (F' := fun x t => Real.exp (-t) • ∫ w, heat 1 w • fderiv ℝ f (x - Real.sqrt t • w))
    (bound := fun t => Real.exp (-t) * C) univ_mem
    (Eventually.of_forall fun x => (((heatC2_time hfc hB').1 x)).aestronglyMeasurable)
    ((heatC2_time hfc hB').1 x₀) ((heatC2_time hdc hC).1 x₀).aestronglyMeasurable
    (Eventually.of_forall fun t x _ => ?_) maj
    (Eventually.of_forall fun t x _ => (inner t x).const_mul _)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (hD.2 t x).2 (Real.exp_pos _).le

/-- For bounded `C¹` data with bounded derivative the inverse of `1 - Δ` commutes with the
directional derivatives. -/
private lemma heatC2_pd_yuk {f : ℝ × ℝ → ℝ} {B C : ℝ} (h : ContDiff ℝ 1 f)
    (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (e : ℝ × ℝ) :
    pd e (yuk f) = yuk (pd e f) := by
  funext x
  have hdc : Continuous (fderiv ℝ f) := h.continuous_fderiv one_ne_zero
  rw [pd, (heatC2_yuk_hasFDerivAt h hB hC x).fderiv,
    ContinuousLinearMap.integral_apply ((heatC2_time hdc hC).1 x), heatC2_yuk_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [smul_apply, smul_eq_mul]
  rw [ContinuousLinearMap.integral_apply ((heatC2_avg hdc hC).2 t x).1]
  rfl

/-! ### Derivatives of the kernel -/

/-- The integrand of the derivative of the semigroup along a direction of `ℓ¹` norm at most one is
dominated by the moment of the heat kernel. -/
private lemma heatC2_moment_bound {g : ℝ × ℝ → ℝ} {B : ℝ} (hg : Continuous g)
    (hB : ∀ x, |g x| ≤ B) (t : ℝ) (x e : ℝ × ℝ) (he : |e.1| + |e.2| ≤ 1) :
    (∀ w, ‖heat 1 w * (e.1 * w.1 + e.2 * w.2) * g (x - Real.sqrt t • w)‖ ≤
        B * (heat 1 w * (|w.1| + |w.2|))) ∧
      Integrable fun w => heat 1 w * (e.1 * w.1 + e.2 * w.2) * g (x - Real.sqrt t • w) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have he1 : |e.1| ≤ 1 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) he
  have he2 : |e.2| ≤ 1 := le_trans (le_add_of_nonneg_left (abs_nonneg _)) he
  have hle : ∀ w, ‖heat 1 w * (e.1 * w.1 + e.2 * w.2) * g (x - Real.sqrt t • w)‖ ≤
      B * (heat 1 w * (|w.1| + |w.2|)) := by
    intro w
    have hk := heatC2_kernel_nonneg one_pos w
    have h1 : |e.1 * w.1 + e.2 * w.2| ≤ |w.1| + |w.2| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) he1
      · rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) he2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hk, mul_comm B]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hk) (hB _) (abs_nonneg _)
      (mul_nonneg hk (by positivity))
  refine ⟨hle, (heatC2_kernel_moment_one.const_mul B).mono' ?_ (Eventually.of_forall hle)⟩
  exact (((heatC2_kernel_continuous 1).mul (by fun_prop)).mul
    (hg.comp (by fun_prop))).aestronglyMeasurable

/-- The derivative of the semigroup of a bounded continuous function along a direction, at a
positive time. -/
private lemma heatC2_hasDerivAt_line {t : ℝ} (ht : 0 < t) {g : ℝ × ℝ → ℝ} {B : ℝ}
    (hg : Continuous g) (hB : ∀ x, |g x| ≤ B) (x e : ℝ × ℝ) (he : |e.1| + |e.2| ≤ 1) :
    HasDerivAt (fun s : ℝ => heatOp t g (x + s • e))
      (-(2 * Real.sqrt t)⁻¹ *
        ∫ w, heat 1 w * (e.1 * w.1 + e.2 * w.2) * g (x - Real.sqrt t • w)) 0 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h2t : (0 : ℝ) < 2 * t := by positivity
  have he1 : |e.1| ≤ 1 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) he
  have he2 : |e.2| ≤ 1 := le_trans (le_add_of_nonneg_left (abs_nonneg _)) he
  have htr : (fun s : ℝ => heatOp t g (x + s • e)) =
      fun s => ∫ z, heat t (z + s • e) * g (x - z) := by
    funext s
    unfold heatOp
    rw [← integral_sub_left_eq_self (fun y => heat t (x + s • e - y) • g y) volume x]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul]
    congr 2
    abel
  have hder : ∀ (z : ℝ × ℝ) (s : ℝ), HasDerivAt (fun r : ℝ => heat t (z + r • e))
      (heat t (z + s • e) *
        (-((z.1 + s * e.1) * e.1 + (z.2 + s * e.2) * e.2) / (2 * t))) s := by
    intro z s
    have h1 : HasDerivAt (fun r : ℝ => z.1 + r * e.1) e.1 s := by
      simpa using ((hasDerivAt_id s).mul_const e.1).const_add z.1
    have h2 : HasDerivAt (fun r : ℝ => z.2 + r * e.2) e.2 s := by
      simpa using ((hasDerivAt_id s).mul_const e.2).const_add z.2
    have h3 := ((((h1.pow 2).add (h2.pow 2)).neg.div_const (4 * t)).exp).const_mul
      (4 * Real.pi * t)⁻¹
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    · simp [heat]
      field_simp
      ring
    · simp [heat]
  have hgauss : ∀ (z : ℝ × ℝ) (s : ℝ), |s| ≤ 1 →
      heat t (z + s • e) ≤ 2 * Real.exp (4 * t)⁻¹ * heat (2 * t) z := by
    intro z s hs
    have key : ∀ a b : ℝ, |b| ≤ 1 → a ^ 2 / 2 - (s * b) ^ 2 ≤ (a + s * b) ^ 2 := by
      intro a b _
      nlinarith [sq_nonneg (a + 2 * (s * b))]
    have hsum : (s * e.1) ^ 2 + (s * e.2) ^ 2 ≤ 1 := by
      have h1 : e.1 ^ 2 + e.2 ^ 2 ≤ 1 := by
        have h2 : (|e.1| + |e.2|) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) he
        nlinarith [sq_abs e.1, sq_abs e.2, mul_nonneg (abs_nonneg e.1) (abs_nonneg e.2)]
      have h3 : s ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) hs
      calc (s * e.1) ^ 2 + (s * e.2) ^ 2 = s ^ 2 * (e.1 ^ 2 + e.2 ^ 2) := by ring
        _ ≤ 1 * 1 := mul_le_mul h3 h1 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    have hexp : -((z.1 + s * e.1) ^ 2 + (z.2 + s * e.2) ^ 2) / (4 * t) ≤
        (4 * t)⁻¹ + -(z.1 ^ 2 + z.2 ^ 2) / (4 * (2 * t)) := by
      have h4 : (4 * t)⁻¹ + -(z.1 ^ 2 + z.2 ^ 2) / (4 * (2 * t)) =
          (1 - (z.1 ^ 2 + z.2 ^ 2) / 2) / (4 * t) := by
        field_simp
        ring
      rw [h4]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith [key z.1 e.1 he1, key z.2 e.2 he2]
    have e2 : 2 * Real.exp (4 * t)⁻¹ * heat (2 * t) z = (4 * Real.pi * t)⁻¹ *
        Real.exp ((4 * t)⁻¹ + -(z.1 ^ 2 + z.2 ^ 2) / (4 * (2 * t))) := by
      rw [Real.exp_add]
      unfold heat
      field_simp
    rw [e2]
    unfold heat
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by positivity)
  set bd : ℝ × ℝ → ℝ := fun z => B * (2 * Real.exp (4 * t)⁻¹ / (2 * t)) *
    (heat (2 * t) z * |z.1| + heat (2 * t) z * |z.2| + heat (2 * t) z) with hbd
  have bd_int : Integrable bd :=
    (((heatC2_kernel_moment h2t).1.add (heatC2_kernel_moment h2t).2).add
      (heatC2_kernel_integrable h2t)).const_mul _
  have bd_le : ∀ (z : ℝ × ℝ) (s : ℝ), |s| ≤ 1 → ‖heat t (z + s • e) *
      (-((z.1 + s * e.1) * e.1 + (z.2 + s * e.2) * e.2) / (2 * t)) * g (x - z)‖ ≤ bd z := by
    intro z s hs
    have hk := heatC2_kernel_nonneg ht (z + s • e)
    have hk2 := heatC2_kernel_nonneg h2t z
    have hlin : |(z.1 + s * e.1) * e.1 + (z.2 + s * e.2) * e.2| ≤ |z.1| + |z.2| + 1 := by
      have h1 : |(z.1 + s * e.1) * e.1 + (z.2 + s * e.2) * e.2| ≤
          (|z.1| + |e.1|) * |e.1| + (|z.2| + |e.2|) * |e.2| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl ?_))
            (abs_nonneg _)
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) hs
        · rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl ?_))
            (abs_nonneg _)
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) hs
      have h2 : (|e.1| + |e.2|) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) he
      nlinarith [mul_le_of_le_one_right (abs_nonneg z.1) he1,
        mul_le_of_le_one_right (abs_nonneg z.2) he2,
        mul_nonneg (abs_nonneg e.1) (abs_nonneg e.2)]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hk, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_div, abs_neg, abs_of_pos h2t]
    calc heat t (z + s • e) *
          (|(z.1 + s * e.1) * e.1 + (z.2 + s * e.2) * e.2| / (2 * t)) * |g (x - z)|
        ≤ (2 * Real.exp (4 * t)⁻¹ * heat (2 * t) z) * ((|z.1| + |z.2| + 1) / (2 * t)) * B := by
          refine mul_le_mul (mul_le_mul (hgauss z s hs) ?_ (by positivity) (by positivity))
            (hB _) (abs_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right hlin h2t.le
      _ = bd z := by
          simp only [hbd]
          ring
  have hm : ∀ s : ℝ, AEStronglyMeasurable fun z => heat t (z + s • e) * g (x - z) := fun s =>
    (((heatC2_kernel_continuous t).comp (by fun_prop : Continuous fun z => z + s • e)).mul
      (hg.comp (by fun_prop))).aestronglyMeasurable
  have hint : Integrable fun z => heat t (z + (0 : ℝ) • e) * g (x - z) := by
    refine ((heatC2_kernel_integrable ht).const_mul B).mono' (hm 0)
      (Eventually.of_forall fun z => ?_)
    rw [zero_smul, add_zero, norm_mul, Real.norm_of_nonneg (heatC2_kernel_nonneg ht z),
      Real.norm_eq_abs, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB _) (heatC2_kernel_nonneg ht z)
  have hm' : AEStronglyMeasurable fun z => heat t (z + (0 : ℝ) • e) *
      (-((z.1 + 0 * e.1) * e.1 + (z.2 + 0 * e.2) * e.2) / (2 * t)) * g (x - z) :=
    ((((heatC2_kernel_continuous t).comp
      (by fun_prop : Continuous fun z => z + (0 : ℝ) • e)).mul (by fun_prop)).mul
      (hg.comp (by fun_prop))).aestronglyMeasurable
  have main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
    (F := fun (s : ℝ) z => heat t (z + s • e) * g (x - z))
    (F' := fun (s : ℝ) z => heat t (z + s • e) *
      (-((z.1 + s * e.1) * e.1 + (z.2 + s * e.2) * e.2) / (2 * t)) * g (x - z))
    (x₀ := 0) (s := Metric.ball 0 1) (bound := bd) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall hm) hint hm'
    (Eventually.of_forall fun z s hs => bd_le z s (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      exact hs.le)) bd_int
    (Eventually.of_forall fun z s _ => (hder z s).mul_const _)).2
  have hval : (∫ z, heat t (z + (0 : ℝ) • e) *
      (-((z.1 + 0 * e.1) * e.1 + (z.2 + 0 * e.2) * e.2) / (2 * t)) * g (x - z)) =
      -(2 * Real.sqrt t)⁻¹ *
        ∫ w, heat 1 w * (e.1 * w.1 + e.2 * w.2) * g (x - Real.sqrt t • w) := by
    have h1 : (∫ z, heat t (z + (0 : ℝ) • e) *
        (-((z.1 + 0 * e.1) * e.1 + (z.2 + 0 * e.2) * e.2) / (2 * t)) * g (x - z)) =
        ∫ z, heat t z * (-(z.1 * e.1 + z.2 * e.2) / (2 * t) * g (x - z)) := by
      simp only [zero_smul, add_zero, zero_mul, mul_assoc]
    rw [h1, heatC2_scale ht fun z => -(z.1 * e.1 + z.2 * e.2) / (2 * t) * g (x - z),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hc : Real.sqrt t / (2 * t) = (2 * Real.sqrt t)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq h2t.ne']
      linear_combination 2 * hsq
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [← hc]
    ring
  rw [htr, ← hval]
  exact main

/-- The derivative of the inverse of `1 - Δ` of bounded continuous data, as an integral in time of
the derivative of the kernel. -/
private lemma heatC2_pd_yuk_kernel {g : ℝ × ℝ → ℝ} {B : ℝ} (hg : Continuous g)
    (hB : ∀ x, |g x| ≤ B) (x e : ℝ × ℝ) (he : |e.1| + |e.2| ≤ 1) :
    IntegrableOn (fun t => Real.exp (-t) * (-(2 * Real.sqrt t)⁻¹ *
        ∫ w, heat 1 w * (e.1 * w.1 + e.2 * w.2) * g (x - Real.sqrt t • w))) (Set.Ioi 0) ∧
      pd e (yuk g) x = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (-(2 * Real.sqrt t)⁻¹ *
        ∫ w, heat 1 w * (e.1 * w.1 + e.2 * w.2) * g (x - Real.sqrt t • w)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hB' : ∀ x, ‖g x‖ ≤ B := fun x => (Real.norm_eq_abs _).trans_le (hB x)
  set μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ)) with hμ
  have hae : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  set D : ℝ → ℝ × ℝ → ℝ := fun t y => -(2 * Real.sqrt t)⁻¹ *
    ∫ w, heat 1 w * (e.1 * w.1 + e.2 * w.2) * g (y - Real.sqrt t • w) with hD
  set M : ℝ := B * ∫ w : ℝ × ℝ, heat 1 w * (|w.1| + |w.2|) with hM
  have Dle : ∀ t y, 0 < t → ‖D t y‖ ≤ (Real.sqrt t)⁻¹ * M := by
    intro t y ht
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have h1 : ‖∫ w, heat 1 w * (e.1 * w.1 + e.2 * w.2) * g (y - Real.sqrt t • w)‖ ≤ M := by
      refine (norm_integral_le_of_norm_le (heatC2_kernel_moment_one.const_mul B)
        (Eventually.of_forall (heatC2_moment_bound hg hB t y e he).1)).trans_eq ?_
      rw [integral_const_mul]
    have h2 : (2 * Real.sqrt t)⁻¹ ≤ (Real.sqrt t)⁻¹ := inv_anti₀ hs (by linarith)
    simp only [hD]
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
  have Dm : ∀ y, AEStronglyMeasurable (fun t => Real.exp (-t) * D t y) μ := by
    intro y
    have hc : Continuous fun t : ℝ =>
        ∫ w, heat 1 w * (e.1 * w.1 + e.2 * w.2) * g (y - Real.sqrt t • w) := by
      refine continuous_of_dominated (bound := fun w => B * (heat 1 w * (|w.1| + |w.2|)))
        (fun t => (heatC2_moment_bound hg hB t y e he).2.aestronglyMeasurable)
        (fun t => Eventually.of_forall (heatC2_moment_bound hg hB t y e he).1)
        (heatC2_kernel_moment_one.const_mul B) (Eventually.of_forall fun w => ?_)
      exact continuous_const.mul (hg.comp (by fun_prop))
    have h1 : Measurable fun t : ℝ => Real.exp (-t) * -(2 * Real.sqrt t)⁻¹ := by fun_prop
    refine (h1.aestronglyMeasurable.mul hc.aestronglyMeasurable).congr
      (Eventually.of_forall fun t => ?_)
    simp only [hD, Pi.mul_apply, mul_assoc]
  have maj : Integrable (fun t => Real.exp (-t) * (Real.sqrt t)⁻¹ * M) μ := by
    refine Integrable.mul_const ?_ M
    refine IntegrableOn.congr_fun (Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num))
      (fun t ht => ?_) measurableSet_Ioi
    have ht0 : (0 : ℝ) < t := ht
    change Real.exp (-t) * t ^ ((1 / 2 : ℝ) - 1) = Real.exp (-t) * (Real.sqrt t)⁻¹
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
  have Fle : ∀ᵐ t ∂μ, ∀ y, ‖Real.exp (-t) * D t y‖ ≤
      Real.exp (-t) * (Real.sqrt t)⁻¹ * M := by
    filter_upwards [hae] with t ht y
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Dle t y ht) (Real.exp_pos _).le
  have hint : Integrable (fun t => Real.exp (-t) * D t x) μ :=
    maj.mono' (Dm x) (Fle.mono fun t ht => ht x)
  refine ⟨hint, ?_⟩
  have hline : ∀ t, 0 < t → ∀ s : ℝ,
      HasDerivAt (fun r : ℝ => heatOp t g (x + r • e)) (D t (x + s • e)) s := by
    intro t ht s
    have h0 := heatC2_hasDerivAt_line ht hg hB (x + s • e) e he
    have h1 : HasDerivAt (fun r : ℝ => heatOp t g (x + s • e + r • e)) (D t (x + s • e))
        (s - s) := by
      rw [sub_self]
      exact h0
    refine (h1.comp_sub_const s s).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    simp only
    congr 1
    rw [sub_smul]
    abel
  have hF : ∀ y, Integrable (fun t => Real.exp (-t) * heatOp t g y) μ := by
    intro y
    refine ((heatC2_time hg hB').1 y).integrable.congr (hae.mono fun t ht => ?_)
    simp only [smul_eq_mul, heatC2_heatOp_eq ht]
  have main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := μ)
    (F := fun (s : ℝ) t => Real.exp (-t) * heatOp t g (x + s • e))
    (F' := fun (s : ℝ) t => Real.exp (-t) * D t (x + s • e))
    (x₀ := 0) (s := Set.univ) (bound := fun t => Real.exp (-t) * (Real.sqrt t)⁻¹ * M) univ_mem
    (Eventually.of_forall fun s => (hF _).aestronglyMeasurable) (hF _) (Dm _)
    (Fle.mono fun t ht s _ => ht _) maj
    (hae.mono fun t ht s _ => (hline t ht s).const_mul _)).2
  simp only [zero_smul, add_zero] at main
  have hC1 : ContDiff ℝ 1 (yuk g) := (yuk_C1 hg.aestronglyMeasurable hB).1
  have l : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hfd : HasFDerivAt (yuk g) (fderiv ℝ (yuk g) x) (x + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]
    exact (hC1.differentiable one_ne_zero x).hasFDerivAt
  have h2 := hfd.comp_hasDerivAt (0 : ℝ) l
  exact h2.unique main

/-- The derivative in time of the average of `C¹` data with bounded derivative is the sum of the
two kernel derivatives of the two partial derivatives, the identity `∂ₜ h = Δ h`. -/
private lemma heatC2_hasDerivAt_time {t : ℝ} (ht : 0 < t) {f : ℝ × ℝ → ℝ} {B : ℝ}
    (h : ContDiff ℝ 1 f) (hB : ∀ x, |f x| ≤ B)
    (hB' : ∀ x, |pd (1, 0) f x| ≤ B ∧ |pd (0, 1) f x| ≤ B) (x : ℝ × ℝ) :
    HasDerivAt (fun r : ℝ => ∫ w, heat 1 w * f (x - Real.sqrt r • w))
      (-(2 * Real.sqrt t)⁻¹ * (∫ w, heat 1 w * w.1 * pd (1, 0) f (x - Real.sqrt t • w)) +
        -(2 * Real.sqrt t)⁻¹ * (∫ w, heat 1 w * w.2 * pd (0, 1) f (x - Real.sqrt t • w))) t := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hfc : Continuous f := h.continuous
  have hdc : Continuous (fderiv ℝ f) := h.continuous_fderiv one_ne_zero
  have hC : ∀ x, ‖fderiv ℝ f x‖ ≤ 2 * B := fun y => by
    refine (heatC2_norm_clm_le _).trans ?_
    have h1 : |fderiv ℝ f y (1, 0)| ≤ B := (hB' y).1
    have h2 : |fderiv ℝ f y (0, 1)| ≤ B := (hB' y).2
    linarith
  have hA := heatC2_avg hfc (C := B) fun y => (Real.norm_eq_abs _).trans_le (hB y)
  have ht2 : 0 < t / 2 := by positivity
  have hpath : ∀ (w : ℝ × ℝ) (r : ℝ), 0 < r →
      HasDerivAt (fun r : ℝ => x - Real.sqrt r • w) (-((1 / (2 * Real.sqrt r)) • w)) r :=
    fun w r hr => ((Real.hasDerivAt_sqrt hr.ne').smul_const w).const_sub x
  have hm : AEStronglyMeasurable fun w => heat 1 w *
      (fderiv ℝ f (x - Real.sqrt t • w)) (-((1 / (2 * Real.sqrt t)) • w)) :=
    ((heatC2_kernel_continuous 1).mul ((hdc.comp (by fun_prop)).clm_apply
      (by fun_prop))).aestronglyMeasurable
  have main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
    (F := fun (r : ℝ) w => heat 1 w * f (x - Real.sqrt r • w))
    (F' := fun (r : ℝ) w => heat 1 w *
      (fderiv ℝ f (x - Real.sqrt r • w)) (-((1 / (2 * Real.sqrt r)) • w)))
    (x₀ := t) (s := Set.Ioi (t / 2))
    (bound := fun w => 2 * B * (1 / (2 * Real.sqrt (t / 2))) * (heat 1 w * (|w.1| + |w.2|)))
    (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun r => ((hA.2 r x).1).aestronglyMeasurable) ((hA.2 t x).1) hm
    (Eventually.of_forall fun w r hr => by
      have hr2 : t / 2 < r := hr
      have hk := heatC2_kernel_nonneg one_pos w
      have hs : 0 < Real.sqrt (t / 2) := Real.sqrt_pos.2 ht2
      have hsr : Real.sqrt (t / 2) ≤ Real.sqrt r := Real.sqrt_le_sqrt hr2.le
      have hw : ‖w‖ ≤ |w.1| + |w.2| := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)
      have h1 : 1 / (2 * Real.sqrt r) ≤ 1 / (2 * Real.sqrt (t / 2)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : ‖(fderiv ℝ f (x - Real.sqrt r • w)) (-((1 / (2 * Real.sqrt r)) • w))‖ ≤
          2 * B * (1 / (2 * Real.sqrt (t / 2)) * (|w.1| + |w.2|)) := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hC _) ?_ (norm_nonneg _) (by positivity))
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul h1 hw (norm_nonneg _) (by positivity)
      rw [norm_mul, Real.norm_of_nonneg hk]
      exact (mul_le_mul_of_nonneg_left h2 hk).trans_eq (by ring))
    (heatC2_kernel_moment_one.const_mul _)
    (Eventually.of_forall fun w r hr => by
      have hr2 : t / 2 < r := hr
      exact ((h.differentiable one_ne_zero (x - Real.sqrt r • w)).hasFDerivAt.comp_hasDerivAt r
        (hpath w r (ht2.trans hr2))).const_mul (heat 1 w))).2
  have i1 := (heatC2_moment_bound (g := pd (1, 0) f) (hdc.clm_apply continuous_const)
    (fun y => (hB' y).1) t x (1, 0) (by simp)).2
  have i2 := (heatC2_moment_bound (g := pd (0, 1) f) (hdc.clm_apply continuous_const)
    (fun y => (hB' y).2) t x (0, 1) (by simp)).2
  simp only [one_mul, zero_mul, add_zero, zero_add] at i1 i2
  refine main.congr_deriv ?_
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul _) (i2.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [pd]
  rw [map_neg, map_smul, heatC2_clm_apply (fderiv ℝ f (x - Real.sqrt t • w)) w, smul_eq_mul]
  ring

/-! ### The equation -/

/-- The second derivative of a `C²` function along `e` is the iterated directional derivative. -/
private lemma heatC2_dd_eq {Q : ℝ × ℝ → ℝ} (h : ContDiff ℝ 2 Q) (e x : ℝ × ℝ) :
    dd Q e x = pd e (pd e Q) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ Q) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h2 : pd e Q = fun y => fderiv ℝ Q y e := rfl
  rw [h2, dd, iteratedFDeriv_two_apply, pd, fderiv_clm_apply h1 (differentiableAt_const e)]
  simp

/-- For bounded `C¹` data with bounded gradient the inverse of `1 - Δ` solves the equation
classically. -/
theorem yuk_C2 {f : ℝ × ℝ → ℝ} {B : ℝ} (h : ContDiff ℝ 1 f) (hB : ∀ x, |f x| ≤ B)
    (hB' : ∀ x, |pd (1, 0) f x| ≤ B ∧ |pd (0, 1) f x| ≤ B) :
    ContDiff ℝ 2 (yuk f) ∧ ∀ x, -(dd (yuk f) (1, 0) x + dd (yuk f) (0, 1) x) + yuk f x = f x := by
  have hfc : Continuous f := h.continuous
  have hfB : ∀ x, ‖f x‖ ≤ B := fun x => (Real.norm_eq_abs _).trans_le (hB x)
  have hC : ∀ x, ‖fderiv ℝ f x‖ ≤ 2 * B := fun y => by
    refine (heatC2_norm_clm_le _).trans ?_
    have h1 : |fderiv ℝ f y (1, 0)| ≤ B := (hB' y).1
    have h2 : |fderiv ℝ f y (0, 1)| ≤ B := (hB' y).2
    linarith
  have hg : ∀ e : ℝ × ℝ, Continuous (pd e f) := fun e =>
    (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hbd1 : ∀ x, |pd (1, 0) f x| ≤ B := fun x => (hB' x).1
  have hbd2 : ∀ x, |pd (0, 1) f x| ≤ B := fun x => (hB' x).2
  have hpd : ∀ e, pd e (yuk f) = yuk (pd e f) := heatC2_pd_yuk h hB hC
  have h1 : ContDiff ℝ 1 (yuk f) := (yuk_C1 hfc.aestronglyMeasurable hB).1
  have hC1 : ContDiff ℝ 1 (pd (1, 0) (yuk f)) := by
    rw [hpd]
    exact (yuk_C1 (hg _).aestronglyMeasurable hbd1).1
  have hC2 : ContDiff ℝ 1 (pd (0, 1) (yuk f)) := by
    rw [hpd]
    exact (yuk_C1 (hg _).aestronglyMeasurable hbd2).1
  have h2 : ContDiff ℝ 2 (yuk f) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from one_add_one_eq_two.symm, contDiff_succ_iff_fderiv]
    refine ⟨h1.differentiable one_ne_zero, by simp, contDiff_clm_apply_iff.2 fun v => ?_⟩
    have e : (fun x => fderiv ℝ (yuk f) x v) =
        fun x => v.1 * pd (1, 0) (yuk f) x + v.2 * pd (0, 1) (yuk f) x :=
      funext fun x => heatC2_clm_apply _ v
    rw [e]
    exact (contDiff_const.mul hC1).add (contDiff_const.mul hC2)
  refine ⟨h2, fun x => ?_⟩
  have k1 := heatC2_pd_yuk_kernel (hg (1, 0)) hbd1 x (1, 0) (by simp)
  have k2 := heatC2_pd_yuk_kernel (hg (0, 1)) hbd2 x (0, 1) (by simp)
  simp only [one_mul, zero_mul, add_zero, zero_add] at k1 k2
  rw [heatC2_dd_eq h2, heatC2_dd_eq h2, hpd, hpd, k1.2, k2.2, ← integral_add k1.1 k2.1]
  set U : ℝ → ℝ := fun t => ∫ w, heat 1 w * f (x - Real.sqrt t • w) with hU
  have hyuk : yuk f x = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * U t := heatC2_yuk_eq f x
  have hUc : Continuous U :=
    (heatC2_avg hfc hfB).1.comp (by fun_prop : Continuous fun t : ℝ => (t, x))
  have hUB : ∀ t, ‖U t‖ ≤ B := fun t => ((heatC2_avg hfc hfB).2 t x).2
  have hU0 : U 0 = f x := by
    simp only [hU, Real.sqrt_zero, zero_smul, sub_zero]
    rw [integral_mul_const, heatC2_kernel_integral one_pos, one_mul]
  have hUi : IntegrableOn (fun t => Real.exp (-t) * U t) (Set.Ioi 0) :=
    (heatC2_time hfc hfB).1 x
  have hlim : Tendsto (fun t => Real.exp (-t) * U t) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t => Real.exp (-t) * B) (fun t => ?_) ?_
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hUB t) (Real.exp_pos _).le
    · simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const B
  have hsum : IntegrableOn (fun t => Real.exp (-t) * (-(2 * Real.sqrt t)⁻¹ *
        ∫ w, heat 1 w * w.1 * pd (1, 0) f (x - Real.sqrt t • w)) +
      Real.exp (-t) * (-(2 * Real.sqrt t)⁻¹ *
        ∫ w, heat 1 w * w.2 * pd (0, 1) f (x - Real.sqrt t • w))) (Set.Ioi 0) := k1.1.add k2.1
  have ftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (f := fun t => Real.exp (-t) * U t)
    (f' := fun t => (Real.exp (-t) * (-(2 * Real.sqrt t)⁻¹ *
          ∫ w, heat 1 w * w.1 * pd (1, 0) f (x - Real.sqrt t • w)) +
        Real.exp (-t) * (-(2 * Real.sqrt t)⁻¹ *
          ∫ w, heat 1 w * w.2 * pd (0, 1) f (x - Real.sqrt t • w))) - Real.exp (-t) * U t)
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).mul hUc).continuousWithinAt
    (fun t ht => by
      have hd := ((hasDerivAt_neg t).exp).mul (heatC2_hasDerivAt_time ht h hB hB' x)
      refine hd.congr_deriv ?_
      simp only [hU]
      ring)
    (hsum.sub hUi) hlim
  rw [integral_sub hsum hUi] at ftc
  simp only [neg_zero, Real.exp_zero, one_mul, hU0, zero_sub] at ftc
  rw [hyuk]
  linarith

/-! ### The class `H¹` -/

/-- The inverse of `1 - Δ` maps continuous functions of compact support to `L²`. -/
private lemma heatC2_memLp_yuk {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    MemLp (yuk g) 2 := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hg
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hT := heatC2_time hg hC
  have hcont : Continuous (yuk g) := by
    have e : yuk g = fun x => ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-t) • ∫ w, heat 1 w • g (x - Real.sqrt t • w) := funext (heatC2_yuk_eq g)
    rw [e]
    exact hT.2.2
  have hbound : ∀ x, ‖yuk g x‖ ≤ C := fun x => by
    rw [heatC2_yuk_eq]
    exact hT.2.1 x
  have hint : Integrable (yuk g) := by
    set μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ)) with hμ
    set F : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) → ℝ := fun p =>
      Real.exp (-p.2.1) * heat 1 p.2.2 * g (p.1 - Real.sqrt p.2.1 • p.2.2) with hF
    have hFc : Continuous F := by
      have h1 : Continuous fun p : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) => heat 1 p.2.2 :=
        (heatC2_kernel_continuous 1).comp (by fun_prop)
      exact ((by fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) =>
        Real.exp (-p.2.1)).mul h1).mul (hg.comp (by fun_prop))
    have he : Integrable (fun t : ℝ => Real.exp (-t)) μ := by
      have h0 := exp_neg_integrableOn_Ioi 0 (one_pos (α := ℝ))
      simpa only [neg_one_mul, IntegrableOn] using h0
    have hk : Integrable (fun q : ℝ × (ℝ × ℝ) => Real.exp (-q.1) * heat 1 q.2)
        (μ.prod volume) := he.mul_prod (heatC2_kernel_integrable one_pos)
    have hFint : Integrable F (volume.prod (μ.prod volume)) := by
      rw [integrable_prod_iff' hFc.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun q => ?_, ?_⟩
      · exact ((hg.integrable_of_hasCompactSupport hc).comp_sub_right
          (Real.sqrt q.1 • q.2)).const_mul (Real.exp (-q.1) * heat 1 q.2)
      · refine (hk.mul_const (∫ x, ‖g x‖)).congr (Eventually.of_forall fun q => ?_)
        have h0 : 0 ≤ Real.exp (-q.1) * heat 1 q.2 :=
          mul_nonneg (Real.exp_pos _).le (heatC2_kernel_nonneg one_pos _)
        have e : (fun x => ‖F (x, q)‖) = fun x =>
            Real.exp (-q.1) * heat 1 q.2 * ‖g (x - Real.sqrt q.1 • q.2)‖ := by
          funext x
          simp only [hF]
          rw [norm_mul, Real.norm_of_nonneg h0]
        change _ = ∫ x, ‖F (x, q)‖
        rw [e, integral_const_mul,
          integral_sub_right_eq_self (fun x => ‖g x‖) (Real.sqrt q.1 • q.2)]
    refine hFint.integral_prod_left.congr (Eventually.of_forall fun x => ?_)
    have hx : Integrable (fun q => F (x, q)) (μ.prod volume) := by
      refine (hk.mul_const C).mono'
        (hFc.comp (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) => (x, q))).aestronglyMeasurable
        (Eventually.of_forall fun q => ?_)
      have h0 : 0 ≤ Real.exp (-q.1) * heat 1 q.2 :=
        mul_nonneg (Real.exp_pos _).le (heatC2_kernel_nonneg one_pos _)
      simp only [hF]
      rw [norm_mul, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (hC _) h0
    change ∫ q, F (x, q) ∂(μ.prod volume) = yuk g x
    rw [integral_prod _ hx, heatC2_yuk_eq]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hF, mul_assoc, integral_const_mul]
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  refine (hint.norm.const_mul C).mono' (hcont.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_pow, sq]
  exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)

/-- The inverse of `1 - Δ` maps test functions to `H¹`. -/
theorem yuk_memH {ψ : ℝ × ℝ → ℝ} (h : IsTest ψ) :
    MemH (yuk ψ) (pd (1, 0) (yuk ψ)) (pd (0, 1) (yuk ψ)) := by
  have h1 : ContDiff ℝ 1 ψ := h.1.of_le (by exact_mod_cast le_top)
  have hdc : Continuous (fderiv ℝ ψ) := h1.continuous_fderiv one_ne_zero
  obtain ⟨B, hB⟩ := h.2.exists_bound_of_continuous h.1.continuous
  obtain ⟨C, hC⟩ := (h.2.fderiv ℝ).exists_bound_of_continuous hdc
  have hB' : ∀ x, |ψ x| ≤ B := fun x => (Real.norm_eq_abs _).symm.trans_le (hB x)
  have hpd : ∀ e : ℝ × ℝ, MemLp (pd e (yuk ψ)) 2 := fun e => by
    rw [heatC2_pd_yuk h1 hB' hC e]
    exact heatC2_memLp_yuk (hdc.clm_apply continuous_const) (h.2.fderiv_apply (𝕜 := ℝ) e)
  exact memH_of_contDiff (yuk_C1 h.1.continuous.aestronglyMeasurable hB').1
    (heatC2_memLp_yuk h.1.continuous h.2) (hpd _) (hpd _)

end AndersonEdge
