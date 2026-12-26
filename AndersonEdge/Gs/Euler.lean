module

public import AndersonEdge.Gs.Sharp
public import AndersonEdge.Gs.HeatC2

/-!
# The Euler equation of an optimizer

Weak form, representation by the inverse of `1 - Δ`, regularity, decay and positivity.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace AndersonEdge

/-! ### Tools

These facts serve the Euler equation of the minimizers of (5.3) [pt:action] at mesh zero and its
regularity, §4.2 [ext:4.2]. -/

/-- Lebesgue measure on the plane is a Haar measure, as used for the integration by parts and the
volume of balls in §4.2 [ext:4.2]. -/
private lemma euler_isAddHaarMeasure : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] euler_isAddHaarMeasure

/-- The source `(2/κ) w³` of the Euler equation is in `L²` for `w` in `H¹`, §4.2 [ext:4.2]. -/
private lemma euler_memLp_source {w w₁ w₂ : ℝ × ℝ → ℝ} (h : MemH w w₁ w₂) :
    MemLp (fun x => 2 / gnConst * w x ^ 3) 2 := by
  have h6 : Integrable (fun x => ‖w x‖ ^ 6) :=
    (sextic_memH h).1.integrable_norm_pow (by norm_num : (6 : ℕ) ≠ 0)
  have h3 : MemLp (fun x => w x ^ 3) 2 := by
    refine (memLp_two_iff_integrable_sq (h.1.aestronglyMeasurable.pow 3)).2 ?_
    refine h6.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, Even.pow_abs ⟨3, rfl⟩, Pi.pow_apply, ← pow_mul]
  exact h3.const_mul _

/-- The inverse of `1 - Δ` depends on its source only up to a null set, §4.2 [ext:4.2]. -/
private lemma euler_yuk_congr {f g : ℝ × ℝ → ℝ} (h : f =ᵐ[volume] g) : yuk f = yuk g := by
  funext x
  unfold yuk heatOp
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  congr 1
  exact integral_congr_ae (h.mono fun y hy => by simp only [hy])

/-- For a `C²` function the second derivative along `e` in the equation of §4.2 [ext:4.2] is the
iterated directional derivative. -/
private lemma euler_dd_eq {Q : ℝ × ℝ → ℝ} (h : ContDiff ℝ 2 Q) (e x : ℝ × ℝ) :
    dd Q e x = pd e (pd e Q) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ Q) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h2 : pd e Q = fun y => fderiv ℝ Q y e := rfl
  rw [h2, dd, iteratedFDeriv_two_apply, pd, fderiv_clm_apply h1 (differentiableAt_const e)]
  simp

/-- Convergence in `L²` passes to the integral against a function of `L²`, for the integration by
parts in `H¹` of §4.2 [ext:4.2]. -/
private lemma euler_tendsto_pair {u : ℕ → ℝ × ℝ → ℝ} {v g : ℝ × ℝ → ℝ} (hu : ∀ n, MemLp (u n) 2)
    (hv : MemLp v 2) (hg : MemLp g 2)
    (h : Tendsto (fun n => eLpNorm (u n - v) 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, u n x * g x) atTop (𝓝 (∫ x, v x * g x)) := by
  have t := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu v hv).2 h
  have t' := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hg.toLp g)) t
  have key : ∀ (a : ℝ × ℝ → ℝ) (ha : MemLp a 2),
      ⟪hg.toLp g, ha.toLp a⟫_ℝ = ∫ x, a x * g x := by
    intro a ha
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, ha.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp
  rw [key v hv] at t'
  exact t'.congr fun n => key (u n) (hu n)

/-- Integration by parts in `H¹` against a `C²` function whose Laplacian is square integrable,
§4.2 [ext:4.2]. -/
private lemma euler_ibp {w w₁ w₂ φ g : ℝ × ℝ → ℝ} (hw : MemH w w₁ w₂) (hφ : ContDiff ℝ 2 φ)
    (h₁ : MemLp (pd (1, 0) φ) 2) (h₂ : MemLp (pd (0, 1) φ) 2) (hg : MemLp g 2)
    (heq : ∀ x, -(dd φ (1, 0) x + dd φ (0, 1) x) = g x) :
    ∫ x, (w₁ x * pd (1, 0) φ x + w₂ x * pd (0, 1) φ x) = ∫ x, w x * g x := by
  obtain ⟨hw0, hw1, hw2, χ, hχ, t0, t1, t2⟩ := hw
  have hχc : ∀ n, Continuous (χ n) := fun n => (hχ n).1.continuous
  have hχ1 : ∀ n, ContDiff ℝ 1 (χ n) := fun n => (hχ n).1.of_le (by exact_mod_cast le_top)
  have hχ2 : ∀ n, MemLp (χ n) 2 := fun n => (hχc n).memLp_of_hasCompactSupport (hχ n).2
  have hpdc : ∀ n (e : ℝ × ℝ), Continuous (pd e (χ n)) := fun n e =>
    ((hχ1 n).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpds : ∀ n (e : ℝ × ℝ), HasCompactSupport (pd e (χ n)) := fun n e =>
    (hχ n).2.fderiv_apply (𝕜 := ℝ) e
  have hpd2 : ∀ n (e : ℝ × ℝ), MemLp (pd e (χ n)) 2 := fun n e =>
    (hpdc n e).memLp_of_hasCompactSupport (hpds n e)
  have hv1 : ∀ e : ℝ × ℝ, ContDiff ℝ 1 (pd e φ) := fun e =>
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hddc : ∀ e : ℝ × ℝ, Continuous (dd φ e) := fun e => by
    have e1 : dd φ e = fun x => pd e (pd e φ) x := funext (euler_dd_eq hφ e)
    rw [e1]
    exact ((hv1 e).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : ∀ n (e : ℝ × ℝ), Integrable (fun x => χ n x * dd φ e x) := fun n e =>
    ((hχc n).mul (hddc e)).integrable_of_hasCompactSupport (hχ n).2.mul_right
  have one : ∀ n (e : ℝ × ℝ), Integrable (fun x => pd e (χ n) x * pd e φ x) ∧
      ∫ x, χ n x * dd φ e x = -∫ x, pd e (χ n) x * pd e φ x := by
    intro n e
    have i1 : Integrable (fun x => pd e (χ n) x * pd e φ x) :=
      ((hpdc n e).mul (hv1 e).continuous).integrable_of_hasCompactSupport (hpds n e).mul_right
    have i2 : Integrable (fun x => χ n x * fderiv ℝ (pd e φ) x e) := by
      refine (hi n e).congr (Eventually.of_forall fun x => ?_)
      simp only [euler_dd_eq hφ]
      rfl
    have i3 : Integrable (fun x => χ n x * pd e φ x) :=
      ((hχc n).mul (hv1 e).continuous).integrable_of_hasCompactSupport (hχ n).2.mul_right
    refine ⟨i1, ?_⟩
    have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := e)
      (f := χ n) (g := pd e φ) i1 i2 i3
      (fun x _ => (hχ1 n).differentiable one_ne_zero x)
      (fun x _ => (hv1 e).differentiable one_ne_zero x)
    have e2 : (fun x => χ n x * dd φ e x) = fun x => χ n x * fderiv ℝ (pd e φ) x e := by
      funext x
      rw [euler_dd_eq hφ]
      rfl
    rw [e2]
    exact key
  have hn : ∀ n, (∫ x, pd (1, 0) (χ n) x * pd (1, 0) φ x) +
      ∫ x, pd (0, 1) (χ n) x * pd (0, 1) φ x = ∫ x, χ n x * g x := by
    intro n
    have e : (fun x => χ n x * g x) =
        fun x => -(χ n x * dd φ (1, 0) x + χ n x * dd φ (0, 1) x) := by
      funext x
      rw [← heq x]
      ring
    rw [e, integral_neg, integral_add (hi n _) (hi n _), (one n _).2, (one n _).2]
    ring
  have l1 := euler_tendsto_pair (fun n => hpd2 n (1, 0)) hw1 h₁ t1
  have l2 := euler_tendsto_pair (fun n => hpd2 n (0, 1)) hw2 h₂ t2
  have l0 := euler_tendsto_pair hχ2 hw0 hg t0
  have i1 : Integrable (fun x => w₁ x * pd (1, 0) φ x) := hw1.integrable_mul h₁
  have i2 : Integrable (fun x => w₂ x * pd (0, 1) φ x) := hw2.integrable_mul h₂
  rw [integral_add i1 i2]
  exact tendsto_nhds_unique ((l1.add l2).congr hn) l0

/-- The norm of a linear functional on the plane with the max norm is controlled by its two
partial derivatives, for the Lipschitz bound of the minimizer, §4.2 [ext:4.2]. -/
private lemma euler_norm_clm_le (L : ℝ × ℝ →L[ℝ] ℝ) : ‖L‖ ≤ |L (1, 0)| + |L (0, 1)| := by
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  have e : L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
    have h : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    conv_lhs => rw [h, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
  have h1 : |v.1| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_fst_le v)
  have h2 : |v.2| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_snd_le v)
  rw [e, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul, mul_comm |L (1, 0)|, mul_comm |L (0, 1)|]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))

/-- A Lipschitz function of `L²` on the plane tends to zero at infinity, for the decay of the
minimizer, §4.2 [ext:4.2]. -/
private lemma euler_tendsto_zero {v : ℝ × ℝ → ℝ} {K : ℝ≥0} (hv : LipschitzWith K v)
    (h2 : MemLp v 2) : Tendsto v (cocompact (ℝ × ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK : (0 : ℝ) < K + 1 := by positivity
  set r : ℝ := ε / (2 * (K + 1)) with hr
  have hr0 : 0 < r := by positivity
  set δ : ℝ := (ε / 2) ^ 2 * volume.real (Metric.ball (0 : ℝ × ℝ) r) with hδ
  have hvol : 0 < volume.real (Metric.ball (0 : ℝ × ℝ) r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hr0).ne' measure_ball_lt_top.ne
  have hδ0 : 0 < δ := mul_pos (by positivity) hvol
  have hi : Integrable (fun x => v x ^ 2) := h2.integrable_sq
  have hU : (⋃ n : ℕ, Metric.closedBall (0 : ℝ × ℝ) n) = Set.univ :=
    Metric.iUnion_closedBall_nat 0
  have hmono : Monotone fun n : ℕ => Metric.closedBall (0 : ℝ × ℝ) n := fun a b hab =>
    Metric.closedBall_subset_closedBall (by exact_mod_cast hab)
  have htail : Tendsto (fun n : ℕ => ∫ x in (Metric.closedBall (0 : ℝ × ℝ) n)ᶜ, v x ^ 2)
      atTop (𝓝 0) := by
    have h1 := tendsto_setIntegral_of_monotone (μ := volume) (f := fun x => v x ^ 2)
      (fun n : ℕ => (Metric.isClosed_closedBall (x := (0 : ℝ × ℝ)) (ε := n)).measurableSet)
      hmono hi.integrableOn
    rw [hU, setIntegral_univ] at h1
    have h3 := h1.const_sub (∫ x, v x ^ 2)
    rw [sub_self] at h3
    refine h3.congr fun n => ?_
    rw [← integral_add_compl (Metric.isClosed_closedBall (x := (0 : ℝ × ℝ))
      (ε := n)).measurableSet hi, add_sub_cancel_left]
  obtain ⟨R, hR⟩ := (htail.eventually (gt_mem_nhds hδ0)).exists
  refine Filter.mem_of_superset (isCompact_closedBall (0 : ℝ × ℝ) (R + r)).compl_mem_cocompact
    fun x hx => ?_
  rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hx
  rw [Set.mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs]
  by_contra hcon
  rw [not_lt] at hcon
  have hsub : Metric.ball x r ⊆ (Metric.closedBall (0 : ℝ × ℝ) R)ᶜ := by
    intro y hy
    rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
    rw [Metric.mem_ball] at hy
    have h3 := dist_triangle x y 0
    rw [dist_comm x y] at h3
    linarith
  have hlow : ∀ y ∈ Metric.ball x r, (ε / 2) ^ 2 ≤ v y ^ 2 := by
    intro y hy
    rw [Metric.mem_ball] at hy
    have h3 : |v x - v y| ≤ ε / 2 := by
      rw [← Real.dist_eq, dist_comm]
      refine (hv.dist_le_mul y x).trans ?_
      calc (K : ℝ) * dist y x ≤ (K + 1) * r :=
            mul_le_mul (by linarith) hy.le dist_nonneg hK.le
        _ = ε / 2 := by
            rw [hr]
            field_simp
    have h4 : ε / 2 ≤ |v y| := by
      have h5 := abs_sub_abs_le_abs_sub (v x) (v y)
      linarith
    rw [← sq_abs (v y)]
    exact pow_le_pow_left₀ (by positivity) h4 2
  have h6 : δ ≤ ∫ y in Metric.ball x r, v y ^ 2 := by
    have h7 := setIntegral_ge_of_const_le_real (μ := volume) (s := Metric.ball x r)
      (f := fun y => v y ^ 2) (c := (ε / 2) ^ 2) measurableSet_ball measure_ball_lt_top.ne hlow
      hi.integrableOn
    rwa [Measure.addHaar_real_ball_center] at h7
  have h8 : ∫ y in Metric.ball x r, v y ^ 2 ≤
      ∫ y in (Metric.closedBall (0 : ℝ × ℝ) R)ᶜ, v y ^ 2 :=
    setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall fun y hy => hsub hy)
  linarith

/-! ### The equation -/

/-- The Euler equation of a real optimizer in weak form. -/
theorem optimizer_weak {w w₁ w₂ φ φ₁ φ₂ : ℝ × ℝ → ℝ} (h : IsOptimizer w w₁ w₂)
    (hφ : MemH φ φ₁ φ₂) :
    (∫ x, (w₁ x * φ₁ x + w₂ x * φ₂ x)) + ∫ x, w x * φ x = 2 / gnConst * ∫ x, w x ^ 3 * φ x := by
  obtain ⟨hw, hm, hG, hF⟩ := h
  have hκ := gnConst_pos
  have hw4 : Integrable (fun x => w x ^ 4) := by
    refine ((gn_memH hw).1.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, Even.pow_abs ⟨2, rfl⟩]
  have hφ4 : Integrable (fun x => φ x ^ 4) := by
    refine ((gn_memH hφ).1.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, Even.pow_abs ⟨2, rfl⟩]
  have hwm := hw.1.aestronglyMeasurable
  have hφm := hφ.1.aestronglyMeasurable
  have hsum : Integrable (fun x => w x ^ 4 + φ x ^ 4) := hw4.add hφ4
  -- the mixed quartic terms, dominated by the two quartic terms
  have h31 : Integrable (fun x => w x ^ 3 * φ x) := by
    refine hsum.mono' ((hwm.pow 3).mul hφm) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;>
      nlinarith [sq_nonneg (w x ^ 2 - φ x ^ 2), sq_nonneg (w x ^ 2 - w x * φ x),
        sq_nonneg (w x ^ 2 + w x * φ x), sq_nonneg (w x * φ x), sq_nonneg (w x ^ 2),
        sq_nonneg (φ x ^ 2)]
  have h13 : Integrable (fun x => w x * φ x ^ 3) := by
    refine hsum.mono' (hwm.mul (hφm.pow 3)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;>
      nlinarith [sq_nonneg (w x ^ 2 - φ x ^ 2), sq_nonneg (φ x ^ 2 - w x * φ x),
        sq_nonneg (φ x ^ 2 + w x * φ x), sq_nonneg (w x * φ x), sq_nonneg (w x ^ 2),
        sq_nonneg (φ x ^ 2)]
  have h22 : Integrable (fun x => w x ^ 2 * φ x ^ 2) := by
    refine hsum.mono' ((hwm.pow 2).mul (hφm.pow 2)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (w x ^ 2 - φ x ^ 2), sq_nonneg (w x ^ 2), sq_nonneg (φ x ^ 2)]
  have hm2 : Integrable (fun x => w x ^ 2) := hw.1.integrable_sq
  have hmφ : Integrable (fun x => φ x ^ 2) := hφ.1.integrable_sq
  have hwφ : Integrable (fun x => w x * φ x) := hw.1.integrable_mul hφ.1
  have hG0 : Integrable (fun x => w₁ x ^ 2 + w₂ x ^ 2) :=
    hw.2.1.integrable_sq.add hw.2.2.1.integrable_sq
  have hGφ : Integrable (fun x => φ₁ x ^ 2 + φ₂ x ^ 2) :=
    hφ.2.1.integrable_sq.add hφ.2.2.1.integrable_sq
  have hc : Integrable (fun x => w₁ x * φ₁ x + w₂ x * φ₂ x) :=
    (hw.2.1.integrable_mul hφ.2.1).add (hw.2.2.1.integrable_mul hφ.2.2.1)
  set a0 := ∫ x, w x ^ 4 with ha0
  set a1 := ∫ x, w x ^ 3 * φ x with ha1
  set a2 := ∫ x, w x ^ 2 * φ x ^ 2 with ha2
  set a3 := ∫ x, w x * φ x ^ 3 with ha3
  set a4 := ∫ x, φ x ^ 4 with ha4
  set b1 := ∫ x, w x * φ x with hb1
  set b2 := ∫ x, φ x ^ 2 with hb2
  set c1 := ∫ x, (w₁ x * φ₁ x + w₂ x * φ₂ x) with hc1
  set c2 := ∫ x, (φ₁ x ^ 2 + φ₂ x ^ 2) with hc2
  have hm1 : ∫ x, w x ^ 2 = 1 := by
    simpa only [cMass, Real.norm_eq_abs, sq_abs] using hm
  have hG1 : ∫ x, (w₁ x ^ 2 + w₂ x ^ 2) = 1 := by
    simpa only [cKin, Real.norm_eq_abs, sq_abs] using hG
  have hF1 : a0 = gnConst := by
    simpa only [cQuart, Real.norm_eq_abs, Even.pow_abs (show Even 4 from ⟨2, rfl⟩)] using hF
  have eF : ∀ t : ℝ, cQuart (w + t • φ) =
      a0 + 4 * t * a1 + 6 * t ^ 2 * a2 + 4 * t ^ 3 * a3 + t ^ 4 * a4 := by
    intro t
    have e : (fun x => ‖(w + t • φ) x‖ ^ 4) = fun x => w x ^ 4 + 4 * t * (w x ^ 3 * φ x) +
        6 * t ^ 2 * (w x ^ 2 * φ x ^ 2) + 4 * t ^ 3 * (w x * φ x ^ 3) + t ^ 4 * φ x ^ 4 := by
      funext x
      rw [Real.norm_eq_abs, Even.pow_abs ⟨2, rfl⟩]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have i1 : Integrable (fun x => w x ^ 4 + 4 * t * (w x ^ 3 * φ x)) :=
      hw4.add (h31.const_mul _)
    have i2 : Integrable (fun x => w x ^ 4 + 4 * t * (w x ^ 3 * φ x) +
        6 * t ^ 2 * (w x ^ 2 * φ x ^ 2)) := i1.add (h22.const_mul _)
    have i3 : Integrable (fun x => w x ^ 4 + 4 * t * (w x ^ 3 * φ x) +
        6 * t ^ 2 * (w x ^ 2 * φ x ^ 2) + 4 * t ^ 3 * (w x * φ x ^ 3)) :=
      i2.add (h13.const_mul _)
    unfold cQuart
    rw [e, integral_add i3 (hφ4.const_mul _), integral_add i2 (h13.const_mul _),
      integral_add i1 (h22.const_mul _), integral_add hw4 (h31.const_mul _)]
    simp only [integral_const_mul, ← ha0, ← ha1, ← ha2, ← ha3, ← ha4]
  have em : ∀ t : ℝ, cMass (w + t • φ) = 1 + 2 * t * b1 + t ^ 2 * b2 := by
    intro t
    have e : (fun x => ‖(w + t • φ) x‖ ^ 2) =
        fun x => w x ^ 2 + 2 * t * (w x * φ x) + t ^ 2 * φ x ^ 2 := by
      funext x
      rw [Real.norm_eq_abs, sq_abs]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have i1 : Integrable (fun x => w x ^ 2 + 2 * t * (w x * φ x)) := hm2.add (hwφ.const_mul _)
    unfold cMass
    rw [e, integral_add i1 (hmφ.const_mul _), integral_add hm2 (hwφ.const_mul _)]
    simp only [integral_const_mul, hm1, ← hb1, ← hb2]
  have eG : ∀ t : ℝ, cKin (w₁ + t • φ₁) (w₂ + t • φ₂) = 1 + 2 * t * c1 + t ^ 2 * c2 := by
    intro t
    have e : (fun x => ‖(w₁ + t • φ₁) x‖ ^ 2 + ‖(w₂ + t • φ₂) x‖ ^ 2) =
        fun x => (w₁ x ^ 2 + w₂ x ^ 2) + 2 * t * (w₁ x * φ₁ x + w₂ x * φ₂ x) +
          t ^ 2 * (φ₁ x ^ 2 + φ₂ x ^ 2) := by
      funext x
      simp only [Real.norm_eq_abs, sq_abs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have i1 : Integrable (fun x => (w₁ x ^ 2 + w₂ x ^ 2) +
        2 * t * (w₁ x * φ₁ x + w₂ x * φ₂ x)) := hG0.add (hc.const_mul _)
    unfold cKin
    rw [e, integral_add i1 (hGφ.const_mul _), integral_add hG0 (hc.const_mul _)]
    simp only [integral_const_mul, hG1, ← hc1, ← hc2]
  -- the polynomial `F - κ m G` along `w + t φ` has its maximum at `t = 0`
  set P : ℝ → ℝ := fun t => a0 + 4 * t * a1 + 6 * t ^ 2 * a2 + 4 * t ^ 3 * a3 + t ^ 4 * a4 -
    gnConst * ((1 + 2 * t * b1 + t ^ 2 * b2) * (1 + 2 * t * c1 + t ^ 2 * c2)) with hP
  have hP0 : P 0 = 0 := by
    simp [hP, hF1]
  have hmax : IsLocalMax P 0 := by
    refine Eventually.of_forall fun t => ?_
    have h1 := (gn_memH (memH_add_smul hw hφ t)).2
    rw [eF, em, eG] at h1
    rw [hP0]
    simp only [hP]
    linarith
  have hder : HasDerivAt P (4 * a1 - gnConst * (2 * b1 + 2 * c1)) 0 := by
    have hid := hasDerivAt_id (0 : ℝ)
    have p2 := hasDerivAt_pow 2 (0 : ℝ)
    have p3 := hasDerivAt_pow 3 (0 : ℝ)
    have p4 := hasDerivAt_pow 4 (0 : ℝ)
    have hF' := ((((hid.const_mul 4).mul_const a1).const_add a0).add
      ((p2.const_mul 6).mul_const a2)).add ((p3.const_mul 4).mul_const a3)
      |>.add (p4.mul_const a4)
    have hm' := (((hid.const_mul 2).mul_const b1).const_add 1).add (p2.mul_const b2)
    have hG' := (((hid.const_mul 2).mul_const c1).const_add 1).add (p2.mul_const c2)
    refine (hF'.sub ((hm'.mul hG').const_mul gnConst)).congr_deriv ?_
    simp
  have h0 := hmax.hasDerivAt_eq_zero hder
  rw [div_mul_eq_mul_div, eq_div_iff hκ.ne']
  linarith

/-- A real optimizer is the image of its source under the inverse of `1 - Δ`. -/
theorem optimizer_repr {w w₁ w₂ : ℝ × ℝ → ℝ} (h : IsOptimizer w w₁ w₂) :
    w =ᵐ[volume] yuk fun x => 2 / gnConst * w x ^ 3 := by
  have hw := h.1
  set f : ℝ × ℝ → ℝ := fun x => 2 / gnConst * w x ^ 3 with hf
  have hf2 : MemLp f 2 := euler_memLp_source hw
  have hY := yuk_bounded hf2
  have hloc : LocallyIntegrable (w - yuk f) :=
    (hw.1.locallyIntegrable one_le_two).sub hY.1.locallyIntegrable
  refine (ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ψ hψ hc => ?_).mono
    fun x hx => sub_eq_zero.1 hx
  have hψt : IsTest ψ := ⟨hψ, hc⟩
  have hψ2 : MemLp ψ 2 := hψ.continuous.memLp_of_hasCompactSupport hc
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  obtain ⟨B₀, hB₀⟩ := hc.exists_bound_of_continuous hψ.continuous
  obtain ⟨B₁, hB₁⟩ := (hc.fderiv_apply (𝕜 := ℝ) (1, 0)).exists_bound_of_continuous
    ((hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  obtain ⟨B₂, hB₂⟩ := (hc.fderiv_apply (𝕜 := ℝ) (0, 1)).exists_bound_of_continuous
    ((hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  set B := max B₀ (max B₁ B₂) with hB
  have hC2 := yuk_C2 (f := ψ) (B := B) hψ1
    (fun x => ((Real.norm_eq_abs _).symm.trans_le (hB₀ x)).trans (le_max_left _ _))
    (fun x => ⟨((Real.norm_eq_abs _).symm.trans_le (hB₁ x)).trans
        ((le_max_left _ _).trans (le_max_right _ _)),
      ((Real.norm_eq_abs _).symm.trans_le (hB₂ x)).trans
        ((le_max_right _ _).trans (le_max_right _ _))⟩)
  have hφ := yuk_memH hψt
  set φ := yuk ψ with hφd
  have hibp := euler_ibp (g := ψ - φ) hw hC2.1 hφ.2.1 hφ.2.2.1 (hψ2.sub hφ.1) fun x => by
    have := hC2.2 x
    simp only [Pi.sub_apply]
    linarith
  have hweak := optimizer_weak h hφ
  have i1 : Integrable (fun x => w x * ψ x) := hw.1.integrable_mul hψ2
  have i2 : Integrable (fun x => w x * φ x) := hw.1.integrable_mul hφ.1
  have i3 : Integrable (fun x => yuk f x * ψ x) :=
    (hY.1.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have e1 : ∫ x, w x * (ψ - φ) x = (∫ x, w x * ψ x) - ∫ x, w x * φ x := by
    rw [← integral_sub i1 i2]
    simp only [Pi.sub_apply, mul_sub]
  have e2 : 2 / gnConst * ∫ x, w x ^ 3 * φ x = ∫ x, yuk f x * ψ x := by
    rw [yuk_adjoint hf2 hψt, ← integral_const_mul]
    simp only [hf, hφd, mul_assoc]
  have key : ∫ x, w x * ψ x = ∫ x, yuk f x * ψ x := by
    rw [hibp, e1, sub_add_cancel] at hweak
    rw [hweak, e2]
  have e3 : (fun x => ψ x • (w - yuk f) x) = fun x => w x * ψ x - yuk f x * ψ x := by
    funext x
    simp only [Pi.sub_apply, smul_eq_mul]
    ring
  rw [e3, integral_sub i1 i3, key, sub_self]

/-- A nonnegative optimizer has a positive `C²` representative that tends to zero and solves the
Euler equation classically. -/
theorem optimizer_regular {w w₁ w₂ : ℝ × ℝ → ℝ} (h : IsOptimizer w w₁ w₂) (h0 : ∀ᵐ x, 0 ≤ w x) :
    ∃ v : ℝ × ℝ → ℝ, v =ᵐ[volume] w ∧ ContDiff ℝ 2 v ∧ (∀ x, 0 < v x) ∧
      Tendsto v (cocompact (ℝ × ℝ)) (𝓝 0) ∧
      ∀ x, -(dd v (1, 0) x + dd v (0, 1) x) + v x = 2 / gnConst * v x ^ 3 := by
  have hb : 0 < 2 / gnConst := div_pos two_pos gnConst_pos
  set f : ℝ × ℝ → ℝ := fun x => 2 / gnConst * w x ^ 3 with hf
  set v := yuk f with hv
  have hrep : w =ᵐ[volume] v := optimizer_repr h
  have hf2 : MemLp f 2 := euler_memLp_source h.1
  have hY := yuk_bounded hf2
  set g : ℝ × ℝ → ℝ := fun x => 2 / gnConst * v x ^ 3 with hg
  have hgf : g =ᵐ[volume] f := hrep.mono fun x hx => by simp only [hg, hf, hx]
  -- the representative is the image of its own source at every point
  have hvg : yuk g = v := euler_yuk_congr hgf
  have hvc : Continuous v := hY.1
  set B₀ := Real.sqrt (∫ y, f y ^ 2) with hB₀
  have hvB : ∀ x, |v x| ≤ B₀ := hY.2
  have hB₀0 : 0 ≤ B₀ := Real.sqrt_nonneg _
  set B₁ := 2 / gnConst * B₀ ^ 3 with hB₁
  have hB₁0 : 0 ≤ B₁ := mul_nonneg hb.le (pow_nonneg hB₀0 _)
  have hgB : ∀ x, |g x| ≤ B₁ := fun x => by
    simp only [hg, hB₁, abs_mul, abs_pow, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hvB x) 3) hb.le
  have hgc : Continuous g := continuous_const.mul (hvc.pow 3)
  have hC1 := yuk_C1 hgc.aestronglyMeasurable hgB
  rw [hvg] at hC1
  obtain ⟨hv1, hv1B⟩ := hC1
  have hgC1 : ContDiff ℝ 1 g := contDiff_const.mul (hv1.pow 3)
  have hgpd : ∀ (e x : ℝ × ℝ), pd e g x = 2 / gnConst * (3 * v x ^ 2 * pd e v x) := by
    intro e x
    have h1 : HasFDerivAt g ((2 / gnConst) • ((3 • v x ^ 2) • fderiv ℝ v x)) x :=
      ((hv1.differentiable one_ne_zero x).hasFDerivAt.pow 3).const_mul (2 / gnConst)
    simp only [pd, h1.fderiv, smul_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat]
  set B₂ := 2 / gnConst * (3 * B₀ ^ 2 * B₁) with hB₂
  have hgpdB : ∀ (e x : ℝ × ℝ), |pd e v x| ≤ B₁ → |pd e g x| ≤ B₂ := by
    intro e x he
    rw [hgpd, hB₂, abs_mul, abs_of_pos hb, abs_mul, abs_mul, abs_pow,
      abs_of_pos (three_pos (α := ℝ))]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left ?_ zero_le_three)
      he (abs_nonneg _) (mul_nonneg zero_le_three (sq_nonneg _))) hb.le
    exact pow_le_pow_left₀ (abs_nonneg _) (hvB x) 2
  have hC2 := yuk_C2 (B := max B₁ B₂) hgC1 (fun x => (hgB x).trans (le_max_left _ _))
    (fun x => ⟨(hgpdB _ x (hv1B x).1).trans (le_max_right _ _),
      (hgpdB _ x (hv1B x).2).trans (le_max_right _ _)⟩)
  rw [hvg] at hC2
  have hv2 : MemLp v 2 := h.1.1.ae_eq hrep
  have hlip : LipschitzWith (Real.toNNReal (B₁ + B₁)) v := by
    refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (hv1.differentiable one_ne_zero)
      fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (add_nonneg hB₁0 hB₁0)]
    exact (euler_norm_clm_le _).trans (add_le_add (hv1B x).1 (hv1B x).2)
  -- positivity: the sign of `w` passes to `v`, and the kernel is positive
  have hv0 : ∀ x, 0 ≤ v x := by
    have h1 : ∀ᵐ x, 0 ≤ v x := by
      filter_upwards [h0, hrep] with x hx hx'
      rwa [← hx']
    have hopen : IsOpen {x | v x < 0} := isOpen_lt hvc continuous_const
    have hnull : volume {x | v x < 0} = 0 := by
      have h2 := ae_iff.1 h1
      simpa only [not_le] using h2
    rw [IsOpen.measure_eq_zero_iff (μ := volume) hopen] at hnull
    intro x
    by_contra hx
    exact Set.eq_empty_iff_forall_notMem.1 hnull x (not_le.1 hx)
  have hg0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg hb.le (pow_nonneg (hv0 x) 3)
  have hgne : g ≠ 0 := by
    intro hz
    have h1 : ∀ x, v x = 0 := fun x => by
      have h2 : 2 / gnConst * v x ^ 3 = 0 := congrFun hz x
      exact (pow_eq_zero_iff three_ne_zero).1 ((mul_eq_zero.1 h2).resolve_left hb.ne')
    have h3 : cMass w = 0 := by
      refine integral_eq_zero_of_ae (hrep.mono fun x hx => ?_)
      simp [hx, h1 x]
    exact zero_ne_one (h3.symm.trans h.2.1)
  have hpos : ∀ x, 0 < v x := fun x => by
    rw [← hvg]
    exact yuk_pos (hf2.ae_eq hgf.symm) hgc hg0 hgne x
  exact ⟨v, hrep.symm, hC2.1, hpos, euler_tendsto_zero hlip hv2, hC2.2⟩

end AndersonEdge
