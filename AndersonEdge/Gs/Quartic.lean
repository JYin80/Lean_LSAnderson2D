module

public import AndersonEdge.Gs.ClassH
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The quartic inequality for test functions

The sharp constant `κ_GN` is finite and positive, and the quotient of (5.3) [pt:action] comes
arbitrarily close to `2τ/κ_GN`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace AndersonEdge

/-- Lebesgue measure on the plane is a Haar measure, as used in the dilations of (5.3)
[pt:action]. -/
private lemma quartic_isAddHaarMeasure : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] quartic_isAddHaarMeasure

/-! ### The inequality with the constant `1/2` -/

/-- A `C¹` function of compact support on the line satisfies `g(x)² ≤ ∫ |g g'|`: the average of
the two half line representations of `g²`. -/
private lemma quartic_line {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s)
    (hg' : Continuous g') (hc : HasCompactSupport g) (x : ℝ) :
    g x ^ 2 ≤ ∫ s, |g s * g' s| := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  have hd : ∀ s, HasDerivAt (fun s => g s ^ 2) (2 * (g s * g' s)) s := fun s => by
    have h := (hg s).pow 2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_assoc] at h
    exact h
  have hderiv : deriv (fun s => g s ^ 2) = fun s => 2 * (g s * g' s) :=
    funext fun s => (hd s).deriv
  have hC1 : ContDiff ℝ 1 fun s => g s ^ 2 := by
    refine contDiff_one_iff_deriv.2 ⟨fun s => (hd s).differentiableAt, ?_⟩
    rw [hderiv]
    exact continuous_const.mul (hgc.mul hg')
  have hsupp : HasCompactSupport fun s => g s ^ 2 :=
    hc.comp_left (g := fun t : ℝ => t ^ 2) (zero_pow two_ne_zero)
  have hIic := hsupp.integral_Iic_deriv_eq hC1 x
  have hIoi := hsupp.integral_Ioi_deriv_eq hC1 x
  simp only [hderiv] at hIic hIoi
  have hint : Integrable fun s => 2 * (g s * g' s) :=
    (continuous_const.mul (hgc.mul hg')).integrable_of_hasCompactSupport
      (hc.mul_right (f' := g')).mul_left
  have habs : Integrable fun s => 2 * |g s * g' s| :=
    ((hgc.mul hg').integrable_of_hasCompactSupport (hc.mul_right (f' := g'))).abs.const_mul 2
  have h1 : ∫ s in Set.Iic x, 2 * (g s * g' s) ≤ ∫ s in Set.Iic x, 2 * |g s * g' s| :=
    integral_mono hint.integrableOn habs.integrableOn fun s =>
      mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
  have h2 : ∫ s in Set.Ioi x, -(2 * (g s * g' s)) ≤ ∫ s in Set.Ioi x, 2 * |g s * g' s| :=
    integral_mono hint.neg.integrableOn habs.integrableOn fun s => by
      have h := mul_le_mul_of_nonneg_left (neg_le_abs (g s * g' s)) zero_le_two
      rwa [mul_neg] at h
  rw [integral_neg] at h2
  have h3 := intervalIntegral.integral_Iic_add_Ioi (b := x) habs.integrableOn habs.integrableOn
  have h4 : ∫ s, 2 * |g s * g' s| = 2 * ∫ s, |g s * g' s| := integral_const_mul _ _
  linarith

/-- A directional derivative of a test function is continuous. -/
private lemma quartic_continuous_pd {φ : ℝ × ℝ → ℝ} (h : IsTest φ) (e : ℝ × ℝ) :
    Continuous (pd e φ) :=
  (h.1.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Cauchy–Schwarz for two continuous functions of compact support on the plane. -/
private lemma quartic_cauchy {u v : ℝ × ℝ → ℝ} (hu : Continuous u) (huc : HasCompactSupport u)
    (hv : Continuous v) (hvc : HasCompactSupport v) :
    (∫ p, |u p * v p|) ^ 2 ≤ (∫ p, u p ^ 2) * ∫ p, v p ^ 2 := by
  have iu : Integrable fun p => u p ^ 2 :=
    (hu.pow 2).integrable_of_hasCompactSupport
      (huc.comp_left (g := fun t : ℝ => t ^ 2) (zero_pow two_ne_zero))
  have iv : Integrable fun p => v p ^ 2 :=
    (hv.pow 2).integrable_of_hasCompactSupport
      (hvc.comp_left (g := fun t : ℝ => t ^ 2) (zero_pow two_ne_zero))
  have iuv : Integrable fun p => |u p * v p| :=
    ((hu.mul hv).integrable_of_hasCompactSupport (huc.mul_right (f' := v))).abs
  have key : ∀ t : ℝ, 0 ≤ (∫ p, u p ^ 2) * (t * t) + 2 * (∫ p, |u p * v p|) * t
      + ∫ p, v p ^ 2 := by
    intro t
    have e : (fun p => (t * |u p| + |v p|) ^ 2)
        = fun p => (t * t) * u p ^ 2 + (2 * t) * |u p * v p| + v p ^ 2 := by
      funext p
      rw [abs_mul, ← sq_abs (u p), ← sq_abs (v p)]
      ring
    have h0 : 0 ≤ ∫ p, (t * |u p| + |v p|) ^ 2 := integral_nonneg fun p => sq_nonneg _
    have i1 : Integrable fun p => (t * t) * u p ^ 2 := iu.const_mul _
    have i2 : Integrable fun p => (2 * t) * |u p * v p| := iuv.const_mul _
    have i12 : Integrable fun p => (t * t) * u p ^ 2 + (2 * t) * |u p * v p| := i1.add i2
    rw [e, integral_add i12 iv, integral_add i1 i2, integral_const_mul, integral_const_mul] at h0
    linarith
  have h := discrim_le_zero key
  rw [discrim] at h
  linarith

/-- The inequality `‖φ‖₄⁴ ≤ ‖φ‖₂²‖∇φ‖₂²/2` for test functions, with the integrals written out. -/
private lemma quartic_real {φ : ℝ × ℝ → ℝ} (h : IsTest φ) :
    ∫ p, φ p ^ 4 ≤ 1 / 2 * ((∫ p, φ p ^ 2) *
      ∫ p, (pd (1, 0) φ p ^ 2 + pd (0, 1) φ p ^ 2)) := by
  have hφ : Continuous φ := h.1.continuous
  have hd : Differentiable ℝ φ := h.1.differentiable (by simp)
  have h1 : Continuous (pd (1, 0) φ) := quartic_continuous_pd h _
  have h2 : Continuous (pd (0, 1) φ) := quartic_continuous_pd h _
  have c1 : HasCompactSupport (pd (1, 0) φ) := h.2.fderiv_apply (𝕜 := ℝ) _
  have c2 : HasCompactSupport (pd (0, 1) φ) := h.2.fderiv_apply (𝕜 := ℝ) _
  have iP : Integrable (fun p => |φ p * pd (1, 0) φ p|) (volume.prod volume) :=
    ((hφ.mul h1).integrable_of_hasCompactSupport (h.2.mul_right (f' := pd (1, 0) φ))).abs
  have iQ : Integrable (fun p => |φ p * pd (0, 1) φ p|) (volume.prod volume) :=
    ((hφ.mul h2).integrable_of_hasCompactSupport (h.2.mul_right (f' := pd (0, 1) φ))).abs
  set A : ℝ → ℝ := fun y => ∫ s, |φ (s, y) * pd (1, 0) φ (s, y)| with hA
  set B : ℝ → ℝ := fun x => ∫ t, |φ (x, t) * pd (0, 1) φ (x, t)| with hB
  have hAφ : ∀ x y, φ (x, y) ^ 2 ≤ A y := by
    intro x y
    refine quartic_line (g := fun s => φ (s, y)) (g' := fun s => pd (1, 0) φ (s, y))
      (fun s => ?_) (h1.comp (continuous_id.prodMk continuous_const)) ?_ x
    · exact (hd (s, y)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    · refine HasCompactSupport.intro (h.2.isCompact.image continuous_fst) fun s hs => ?_
      exact image_eq_zero_of_notMem_tsupport fun hm => hs ⟨(s, y), hm, rfl⟩
  have hBφ : ∀ x y, φ (x, y) ^ 2 ≤ B x := by
    intro x y
    refine quartic_line (g := fun t => φ (x, t)) (g' := fun t => pd (0, 1) φ (x, t))
      (fun t => ?_) (h2.comp (continuous_const.prodMk continuous_id)) ?_ y
    · exact (hd (x, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    · refine HasCompactSupport.intro (h.2.isCompact.image continuous_snd) fun t ht => ?_
      exact image_eq_zero_of_notMem_tsupport fun hm => ht ⟨(x, t), hm, rfl⟩
  have intA : ∫ y, A y = ∫ p, |φ p * pd (1, 0) φ p| := (integral_prod_symm _ iP).symm
  have intB : ∫ x, B x = ∫ p, |φ p * pd (0, 1) φ p| := (integral_prod _ iQ).symm
  have i4 : Integrable fun p => φ p ^ 4 :=
    (hφ.pow 4).integrable_of_hasCompactSupport
      (h.2.comp_left (g := fun t : ℝ => t ^ 4) (zero_pow four_ne_zero))
  have iBA : Integrable (fun p : ℝ × ℝ => B p.1 * A p.2) (volume.prod volume) :=
    Integrable.mul_prod iQ.integral_prod_left iP.integral_prod_right
  have hF : ∫ p, φ p ^ 4
      ≤ (∫ p, |φ p * pd (0, 1) φ p|) * ∫ p, |φ p * pd (1, 0) φ p| := by
    rw [← intA, ← intB, ← integral_prod_mul B A]
    refine integral_mono i4 iBA fun p => ?_
    have e : φ p ^ 4 = φ p ^ 2 * φ p ^ 2 := by ring
    dsimp only
    rw [e]
    exact mul_le_mul (hBφ p.1 p.2) (hAφ p.1 p.2) (sq_nonneg _)
      ((sq_nonneg _).trans (hBφ p.1 p.2))
  have hP := quartic_cauchy hφ h.2 h1 c1
  have hQ := quartic_cauchy hφ h.2 h2 c2
  have iG1 : Integrable fun p => pd (1, 0) φ p ^ 2 :=
    (h1.pow 2).integrable_of_hasCompactSupport
      (c1.comp_left (g := fun t : ℝ => t ^ 2) (zero_pow two_ne_zero))
  have iG2 : Integrable fun p => pd (0, 1) φ p ^ 2 :=
    (h2.pow 2).integrable_of_hasCompactSupport
      (c2.comp_left (g := fun t : ℝ => t ^ 2) (zero_pow two_ne_zero))
  rw [integral_add iG1 iG2]
  have hPQ := two_mul_le_add_sq (∫ p, |φ p * pd (0, 1) φ p|) (∫ p, |φ p * pd (1, 0) φ p|)
  linarith

/-- The mass of a real function, without norms. -/
private lemma quartic_cMass (g : ℝ × ℝ → ℝ) : cMass g = ∫ p, g p ^ 2 := by
  simp [cMass]

/-- The kinetic energy of a real gradient, without norms. -/
private lemma quartic_cKin (g₁ g₂ : ℝ × ℝ → ℝ) : cKin g₁ g₂ = ∫ p, (g₁ p ^ 2 + g₂ p ^ 2) := by
  simp [cKin]

/-- The quartic integral of a real function, without norms. -/
private lemma quartic_cQuart (g : ℝ × ℝ → ℝ) : cQuart g = ∫ p, g p ^ 4 := by
  simp only [cQuart, Real.norm_eq_abs, (by decide : Even 4).pow_abs]

/-- The inequality with the constant `1/2` for test functions. -/
theorem quartic_test {φ : ℝ × ℝ → ℝ} (h : IsTest φ) :
    cQuart φ ≤ 1 / 2 * (cMass φ * cKin (pd (1, 0) φ) (pd (0, 1) φ)) := by
  rw [quartic_cQuart, quartic_cMass, quartic_cKin]
  exact quartic_real h

/-! ### The sharp constant -/

/-- A bump function on the plane is a nonzero test function. -/
private lemma quartic_bump : ∃ φ : ℝ × ℝ → ℝ, IsTest φ ∧ φ ≠ 0 := by
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport⟩, fun h => ?_⟩
  have h1 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have h0 : b 0 = 0 := congrFun h 0
  exact one_ne_zero (h1.symm.trans h0)

/-- Every quotient in the definition of `κ_GN` is at most `1/2`. -/
private lemma quartic_quotient_le {φ : ℝ × ℝ → ℝ} (h : IsTest φ) :
    (∫ x, φ x ^ 4) / ((∫ x, φ x ^ 2) *
      ∫ x, (fderiv ℝ φ x (1, 0) ^ 2 + fderiv ℝ φ x (0, 1) ^ 2)) ≤ 1 / 2 :=
  div_le_of_le_mul₀ (mul_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (by norm_num) (quartic_real h)

/-- For a nonzero test function, `‖φ‖₄⁴` and `‖φ‖₂²‖∇φ‖₂²` are positive: no quotient in the
definition of `κ_GN` has denominator zero. -/
private lemma quartic_integrals_pos {φ : ℝ × ℝ → ℝ} (h : IsTest φ) (h0 : φ ≠ 0) :
    0 < ∫ x, φ x ^ 4 ∧ 0 < (∫ x, φ x ^ 2) *
      ∫ x, (fderiv ℝ φ x (1, 0) ^ 2 + fderiv ℝ φ x (0, 1) ^ 2) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hF : 0 < ∫ x, φ x ^ 4 :=
    (h.1.continuous.pow 4).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (h.2.comp_left (g := fun t : ℝ => t ^ 4) (zero_pow four_ne_zero))
      (fun y => (by decide : Even 4).pow_nonneg (φ y)) (x := x) (pow_ne_zero 4 hx)
  have hle : ∫ x, φ x ^ 4 ≤ 1 / 2 * ((∫ x, φ x ^ 2) *
      ∫ x, (fderiv ℝ φ x (1, 0) ^ 2 + fderiv ℝ φ x (0, 1) ^ 2)) := quartic_real h
  exact ⟨hF, by linarith⟩

/-- The sharp constant is positive. -/
theorem gnConst_pos : 0 < gnConst := by
  obtain ⟨φ, hφ, h0⟩ := quartic_bump
  obtain ⟨hF, hD⟩ := quartic_integrals_pos hφ h0
  refine (div_pos hF hD).trans_le (le_csSup ⟨1 / 2, ?_⟩ ⟨φ, hφ.1, hφ.2, h0, rfl⟩)
  rintro t ⟨f, hf, hfc, -, rfl⟩
  exact quartic_quotient_le ⟨hf, hfc⟩

/-- The sharp constant is at most `1/2`; in particular the supremum that defines it is finite. -/
theorem gnConst_le : gnConst ≤ 1 / 2 := by
  obtain ⟨φ, hφ, h0⟩ := quartic_bump
  refine csSup_le ⟨_, φ, hφ.1, hφ.2, h0, rfl⟩ ?_
  rintro t ⟨f, hf, hfc, -, rfl⟩
  exact quartic_quotient_le ⟨hf, hfc⟩

/-! ### Test functions with quotient close to `2τ/κ_GN` -/

/-- The integral of a dilate on the plane. -/
private lemma quartic_dilate (g : ℝ × ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ x, g (β • x) = (β ^ 2)⁻¹ * ∫ x, g x := by
  rw [Measure.integral_comp_smul_of_nonneg volume g β (hR := hβ)]
  simp [Module.finrank_prod, one_add_one_eq_two]

/-- The directional derivative of `x ↦ α f(β x)`. -/
private lemma quartic_pd_dilate {f : ℝ × ℝ → ℝ} (hf : IsTest f) (α β : ℝ) (e x : ℝ × ℝ) :
    pd e (fun y => α * f (β • y)) x = α * β * pd e f (β • x) := by
  have d : DifferentiableAt ℝ f (β • x) := (hf.1.differentiable (by simp)).differentiableAt
  have h := (d.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul β)).const_mul α
  simp only [Function.comp_def] at h
  unfold pd
  rw [h.fderiv]
  simp [mul_assoc]

/-- The infimum of the quotient (5.3) [pt:action] at `h = 0` over test functions is at most
`2τ/κ_GN`. -/
theorem action_near {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) : ∃ φ : ℝ × ℝ → ℝ, IsTest φ ∧ cMass φ = 1 ∧
    cAction τ φ (pd (1, 0) φ) (pd (0, 1) φ) ≤ 2 * τ / gnConst + η := by
  have hκ := gnConst_pos
  have hden : 0 < 2 * τ / gnConst + η := by positivity
  have ht₀ : 0 < 2 * τ / (2 * τ / gnConst + η) := by positivity
  have hlt : 2 * τ / (2 * τ / gnConst + η) < gnConst := by
    have e : gnConst * (2 * τ / gnConst + η) = 2 * τ + gnConst * η := by
      rw [mul_add, mul_div_cancel₀ _ hκ.ne']
    rw [div_lt_iff₀ hden, e]
    exact lt_add_of_pos_right _ (mul_pos hκ hη)
  obtain ⟨φ₀, hφ₀, h00⟩ := quartic_bump
  obtain ⟨t, ⟨f, hf, hfc, hf0, rfl⟩, ht⟩ :=
    exists_lt_of_lt_csSup (s := {t : ℝ | ∃ f : ℝ × ℝ → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧ f ≠ 0 ∧
      t = (∫ x, f x ^ 4) / ((∫ x, f x ^ 2) *
        ∫ x, (fderiv ℝ f x (1, 0) ^ 2 + fderiv ℝ f x (0, 1) ^ 2))})
      ⟨_, φ₀, hφ₀.1, hφ₀.2, h00, rfl⟩ hlt
  have htest : IsTest f := ⟨hf, hfc⟩
  obtain ⟨-, hD⟩ := quartic_integrals_pos htest hf0
  change 2 * τ / (2 * τ / gnConst + η) < (∫ x, f x ^ 4) / ((∫ x, f x ^ 2) *
    ∫ x, (pd (1, 0) f x ^ 2 + pd (0, 1) f x ^ 2)) at ht
  change 0 < (∫ x, f x ^ 2) * ∫ x, (pd (1, 0) f x ^ 2 + pd (0, 1) f x ^ 2) at hD
  set m := ∫ x, f x ^ 2 with hm
  set G := ∫ x, (pd (1, 0) f x ^ 2 + pd (0, 1) f x ^ 2) with hG
  set F := ∫ x, f x ^ 4 with hF
  have hm0 : 0 < m := pos_of_mul_pos_left hD (integral_nonneg fun _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hG0 : 0 < G := pos_of_mul_pos_right hD hm0.le
  set α := Real.sqrt (τ / G) with hα
  set β := Real.sqrt (τ * m / G) with hβ
  have hβ0 : 0 < β := Real.sqrt_pos.2 (by positivity)
  have hα2 : α ^ 2 = τ / G := Real.sq_sqrt (by positivity)
  have hβ2 : β ^ 2 = τ * m / G := Real.sq_sqrt (by positivity)
  have hmass : cMass (fun x => α * f (β • x)) = 1 := by
    have e : (fun x => (α * f (β • x)) ^ 2) = fun x => α ^ 2 * f (β • x) ^ 2 := by
      funext x
      ring
    rw [quartic_cMass, e, integral_const_mul, quartic_dilate (fun y => f y ^ 2) hβ0.le, ← hm,
      hα2, hβ2]
    field_simp
  have hkin : cKin (pd (1, 0) fun x => α * f (β • x)) (pd (0, 1) fun x => α * f (β • x)) = τ := by
    have e : (fun x => pd (1, 0) (fun y => α * f (β • y)) x ^ 2
          + pd (0, 1) (fun y => α * f (β • y)) x ^ 2)
        = fun x => α ^ 2 * β ^ 2 * (pd (1, 0) f (β • x) ^ 2 + pd (0, 1) f (β • x) ^ 2) := by
      funext x
      rw [quartic_pd_dilate htest, quartic_pd_dilate htest]
      ring
    rw [quartic_cKin, e, integral_const_mul,
      quartic_dilate (fun y => pd (1, 0) f y ^ 2 + pd (0, 1) f y ^ 2) hβ0.le, ← hG, hα2, hβ2]
    field_simp
  have hquart : cQuart (fun x => α * f (β • x)) = τ * (F / (m * G)) := by
    have e : (fun x => (α * f (β • x)) ^ 4) = fun x => (α ^ 2) ^ 2 * f (β • x) ^ 4 := by
      funext x
      ring
    rw [quartic_cQuart, e, integral_const_mul, quartic_dilate (fun y => f y ^ 4) hβ0.le, ← hF,
      hα2, hβ2]
    field_simp
  refine ⟨fun x => α * f (β • x), ⟨contDiff_const.mul (hf.comp (contDiff_id.const_smul β)),
    (hfc.comp_smul hβ0.ne').mul_left⟩, hmass, ?_⟩
  have ht0 : 0 < F / (m * G) := ht₀.trans ht
  have hval : cAction τ (fun x => α * f (β • x)) (pd (1, 0) fun x => α * f (β • x))
      (pd (0, 1) fun x => α * f (β • x)) = 2 * τ / (F / (m * G)) := by
    unfold cAction
    rw [hkin, hquart]
    generalize F / (m * G) = s at ht0 ⊢
    field_simp
    ring
  rw [hval]
  calc 2 * τ / (F / (m * G)) ≤ 2 * τ / (2 * τ / (2 * τ / gnConst + η)) :=
        div_le_div_of_nonneg_left (by positivity) ht₀ ht.le
    _ = 2 * τ / gnConst + η := div_div_cancel₀ (by positivity)

end AndersonEdge
