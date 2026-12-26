module

public import AndersonEdge.Gs.Radial
public import AndersonEdge.Gs.Uniqueness

/-!
# Classification of the optimizers

The ground state exists, and every optimizer is a translate and constant phase of its normalized
profile, §6.2 [ext:5.2].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- Lebesgue measure on the plane is a Haar measure, as used for the translations of
§6.2 [ext:5.2]. -/
private lemma classification_isAddHaarMeasure : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] classification_isAddHaarMeasure

/-! ### Second derivatives along a line -/

/-- `dd` is the second derivative along the line through `x` in direction `e`, for the equation of
§6.2 [ext:5.2]. -/
private lemma classification_dd_eq_deriv {Q : ℝ × ℝ → ℝ} (h : ContDiff ℝ 2 Q) (e x : ℝ × ℝ) :
    dd Q e x = deriv (deriv fun t : ℝ => Q (x + t • e)) 0 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ Q) := h.fderiv_right (by rw [one_add_one_eq_two])
  have l : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • e) e t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x
  have d : (deriv fun t : ℝ => Q (x + t • e)) = fun t => fderiv ℝ Q (x + t • e) e := by
    funext t
    exact ((h.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (l t)).deriv
  have h3 : HasFDerivAt (fderiv ℝ Q) (fderiv ℝ (fderiv ℝ Q) x) (x + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]
    exact (h1.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have h4 : HasDerivAt (fun t : ℝ => fderiv ℝ Q (x + t • e)) (fderiv ℝ (fderiv ℝ Q) x e) 0 :=
    h3.comp_hasDerivAt (0 : ℝ) (l 0)
  have h5 : HasDerivAt (fun t : ℝ => fderiv ℝ Q (x + t • e) e) (fderiv ℝ (fderiv ℝ Q) x e e) 0 := by
    simpa using h4.clm_apply (hasDerivAt_const (0 : ℝ) e)
  rw [d, h5.deriv]
  simp [dd, iteratedFDeriv_two_apply]

/-- The second derivative of a translated multiple, for the scaling of §6.2 [ext:5.2]. -/
private lemma dd_affine {v : ℝ × ℝ → ℝ} (h : ContDiff ℝ 2 v) (c : ℝ) (z e x : ℝ × ℝ) :
    dd (fun y => c * v (y + z)) e x = c * dd v e (x + z) := by
  have h' : ContDiff ℝ 2 fun y => c * v (y + z) :=
    contDiff_const.mul (h.comp (contDiff_id.add contDiff_const))
  rw [classification_dd_eq_deriv h',
    classification_dd_eq_deriv h]
  have e1 : (fun t : ℝ => c * v (x + t • e + z)) = fun t => c * v (x + z + t • e) := by
    funext t
    rw [add_right_comm]
  rw [e1]
  have e2 : (deriv fun t : ℝ => c * v (x + z + t • e)) =
      fun t => c * deriv (fun t : ℝ => v (x + z + t • e)) t := by
    funext t
    exact deriv_const_mul_field c
  rw [e2]
  exact deriv_const_mul_field c

/-! ### Translation and phase invariance of mass, kinetic energy and quartic integral -/

/-- The mass is translation invariant, §6.2 [ext:5.2]. -/
private lemma classification_mass_translate (v : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    cMass (fun x => v (x + z)) = cMass v := by
  unfold cMass
  exact integral_add_right_eq_self (fun x => ‖v x‖ ^ 2) z

/-- The kinetic energy is translation invariant, §6.2 [ext:5.2]. -/
private lemma classification_kin_translate (v₁ v₂ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    cKin (fun x => v₁ (x + z)) (fun x => v₂ (x + z)) = cKin v₁ v₂ := by
  unfold cKin
  exact integral_add_right_eq_self (fun x => ‖v₁ x‖ ^ 2 + ‖v₂ x‖ ^ 2) z

/-- The quartic integral is translation invariant, §6.2 [ext:5.2]. -/
private lemma classification_quart_translate (v : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    cQuart (fun x => v (x + z)) = cQuart v := by
  unfold cQuart
  exact integral_add_right_eq_self (fun x => ‖v x‖ ^ 4) z

/-- The norm of a constant phase times a real number, §6.2 [ext:5.2]. -/
private lemma classification_norm_phase {θ : ℂ} (hθ : ‖θ‖ = 1) (a : ℝ) :
    ‖θ * (a : ℂ)‖ = ‖a‖ := by
  rw [norm_mul, hθ, one_mul, Complex.norm_real]

/-- A constant phase and a translation preserve the mass, §6.2 [ext:5.2]. -/
private lemma classification_mass_phase (v : ℝ × ℝ → ℝ) (z : ℝ × ℝ) {θ : ℂ} (hθ : ‖θ‖ = 1) :
    cMass (fun x => θ * (v (x - z) : ℂ)) = cMass v := by
  unfold cMass
  simp only [classification_norm_phase hθ]
  exact integral_sub_right_eq_self (fun x => ‖v x‖ ^ 2) z

/-- A constant phase and a translation preserve the kinetic energy, §6.2 [ext:5.2]. -/
private lemma classification_kin_phase (v₁ v₂ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) {θ : ℂ} (hθ : ‖θ‖ = 1) :
    cKin (fun x => θ * (v₁ (x - z) : ℂ)) (fun x => θ * (v₂ (x - z) : ℂ)) = cKin v₁ v₂ := by
  unfold cKin
  simp only [classification_norm_phase hθ]
  exact integral_sub_right_eq_self (fun x => ‖v₁ x‖ ^ 2 + ‖v₂ x‖ ^ 2) z

/-- A constant phase and a translation preserve the quartic integral, §6.2 [ext:5.2]. -/
private lemma classification_quart_phase (v : ℝ × ℝ → ℝ) (z : ℝ × ℝ) {θ : ℂ} (hθ : ‖θ‖ = 1) :
    cQuart (fun x => θ * (v (x - z) : ℂ)) = cQuart v := by
  unfold cQuart
  simp only [classification_norm_phase hθ]
  exact integral_sub_right_eq_self (fun x => ‖v x‖ ^ 4) z

/-- A constant complex multiple of a real triple of the class of §6.2 [ext:5.2] is in the complex
class. -/
private lemma classification_memH_phase {f f₁ f₂ : ℝ × ℝ → ℝ} (h : MemH f f₁ f₂) (θ : ℂ) :
    MemH (fun x => θ * (f x : ℂ)) (fun x => θ * (f₁ x : ℂ)) (fun x => θ * (f₂ x : ℂ)) := by
  have mul : ∀ c : ℝ, MemH (fun x => c * f x) (fun x => c * f₁ x) (fun x => c * f₂ x) := by
    intro c
    have e : ∀ g : ℝ × ℝ → ℝ, g + (c - 1) • g = fun x => c * g x := fun g => by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simpa only [e] using memH_add_smul h h (c - 1)
  refine memH_complex.2 ⟨?_, ?_⟩
  · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      using mul θ.re
  · simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      using mul θ.im

/-! ### The classification -/

/-- A nonnegative optimizer is a translate of the normalized profile of a ground state, §6.2
    [ext:5.2]. -/
theorem groundState_of_optimizer {w w₁ w₂ : ℝ × ℝ → ℝ} (h : IsOptimizer w w₁ w₂)
    (h0 : ∀ᵐ x, 0 ≤ w x) : ∃ (Q : ℝ × ℝ → ℝ) (z : ℝ × ℝ), IsGroundState Q ∧ MemLp Q 2 ∧
      ∫ x, Q x ^ 2 = 2 / gnConst ∧ IsOptimizer (normProfile Q) (pd (1, 0) (normProfile Q))
        (pd (0, 1) (normProfile Q)) ∧ ∀ᵐ x, w x = normProfile Q (x - z) := by
  obtain ⟨v, hv, hC, hpos, hlim, heq⟩ := optimizer_regular h h0
  have hH : MemH v w₁ w₂ := memH_congr h.1 hv.symm (ae_eq_refl _) (ae_eq_refl _)
  obtain ⟨g1, g2⟩ := memH_grad hH (hC.of_le (by norm_num))
  have hH' : MemH v (pd (1, 0) v) (pd (0, 1) v) := memH_congr hH (ae_eq_refl _) g1 g2
  have m1 : cMass v = 1 := by
    rw [← h.2.1]
    exact integral_congr_ae (hv.mono fun x hx => by simp [hx])
  have k1 : cKin (pd (1, 0) v) (pd (0, 1) v) = 1 := by
    refine Eq.trans ?_ h.2.2.1
    exact integral_congr_ae (by filter_upwards [g1, g2] with x a b; rw [a, b])
  have f1 : cQuart v = gnConst := by
    rw [← h.2.2.2]
    exact integral_congr_ae (hv.mono fun x hx => by simp [hx])
  have ov : IsOptimizer v (pd (1, 0) v) (pd (0, 1) v) := ⟨hH', m1, k1, f1⟩
  obtain ⟨z, hz⟩ := optimizer_radial ov hC.continuous fun x => (hpos x).le
  have b0 : 0 < 2 / gnConst := div_pos two_pos gnConst_pos
  set b := 2 / gnConst with hb
  have sb : 0 < Real.sqrt b := Real.sqrt_pos.2 b0
  have sb2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt b0.le
  set Q : ℝ × ℝ → ℝ := fun x => Real.sqrt b * v (x + z) with hQdef
  have m1' : ∫ x, v x ^ 2 = 1 := by simpa [cMass] using m1
  have mQ : ∫ x, Q x ^ 2 = b := by
    simp only [hQdef, mul_pow, sb2]
    rw [integral_const_mul, integral_add_right_eq_self (fun x => v x ^ 2) z, m1', mul_one]
  have nQ : normProfile Q = fun x => v (x + z) := by
    funext x
    simp only [normProfile, mQ]
    exact mul_div_cancel_left₀ _ sb.ne'
  have gQ : ∀ e, pd e (normProfile Q) = fun x => pd e v (x + z) := by
    intro e
    funext x
    rw [nQ]
    exact congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T e)
      (fderiv_comp_add_right (𝕜 := ℝ) (f := v) (x := x) z)
  have hQ : IsGroundState Q := by
    refine ⟨contDiff_const.mul (hC.comp (contDiff_id.add contDiff_const)),
      fun x => mul_pos sb (hpos _), fun x y hxy => congrArg (Real.sqrt b * ·) (hz x y hxy),
      ?_, fun x => ?_⟩
    · have := (hlim.comp
        (Homeomorph.addRight z).isClosedEmbedding.tendsto_cocompact).const_mul (Real.sqrt b)
      rw [mul_zero] at this
      exact this
    · simp only [hQdef]
      rw [dd_affine hC, dd_affine hC]
      have := heq (x + z)
      linear_combination Real.sqrt b * this - Real.sqrt b * v (x + z) ^ 3 * sb2
  refine ⟨Q, z, hQ, (memH_translate hH' z).1.const_mul (Real.sqrt b), mQ, ?_, ?_⟩
  · rw [gQ, gQ, nQ]
    exact ⟨memH_translate hH' z, (classification_mass_translate v z).trans m1,
      (classification_kin_translate _ _ z).trans k1,
      (classification_quart_translate v z).trans f1⟩
  · filter_upwards [hv] with x hx
    rw [nQ, ← hx]
    simp

/-- The ground state exists, §6.2 [ext:5.2]. -/
theorem groundState_exists : ∃ Q, IsGroundState Q := by
  obtain ⟨w, w₁, w₂, h, h0⟩ := optimizer_exists
  obtain ⟨Q, -, hQ, -⟩ := groundState_of_optimizer h h0
  exact ⟨Q, hQ⟩

/-- The mass of a ground state is `2/κ_GN`, and its normalized profile is an optimizer,
§6.2 [ext:5.2]. -/
theorem groundState_profile {Q : ℝ × ℝ → ℝ} (h : IsGroundState Q) :
    MemLp Q 2 ∧ ∫ x, Q x ^ 2 = 2 / gnConst ∧
      IsOptimizer (normProfile Q) (pd (1, 0) (normProfile Q)) (pd (0, 1) (normProfile Q)) := by
  obtain ⟨w, w₁, w₂, hw, h0⟩ := optimizer_exists
  obtain ⟨Q', -, hQ, a, b, c, -⟩ := groundState_of_optimizer hw h0
  rw [groundState_unique h hQ]
  exact ⟨a, b, c⟩

/-- Every complex optimizer is a translate and constant phase of the normalized profile,
§6.2 [ext:5.2]. -/
theorem optimizer_orbit {Q : ℝ × ℝ → ℝ} (h : IsGroundState Q) {f f₁ f₂ : ℝ × ℝ → ℂ}
    (hf : IsOptimizer f f₁ f₂) :
    ∃ (z : ℝ × ℝ) (θ : ℂ), ‖θ‖ = 1 ∧ ∀ᵐ x, f x = θ * (normProfile Q (x - z) : ℂ) := by
  obtain ⟨θ, w, w₁, w₂, hθ, hw, h0, e⟩ := optimizer_phase hf
  obtain ⟨Q', z, hQ, -, -, -, e'⟩ := groundState_of_optimizer hw h0
  rw [groundState_unique h hQ]
  exact ⟨z, θ, hθ, by filter_upwards [e, e'] with x a b; rw [a, b]⟩

/-- Translates and constant phases of the normalized profile are optimizers, §6.2 [ext:5.2]. -/
theorem orbit_optimizer {Q : ℝ × ℝ → ℝ} (h : IsGroundState Q) (z : ℝ × ℝ) {θ : ℂ} (hθ : ‖θ‖ = 1) :
    ∃ f₁ f₂, IsOptimizer (fun x => θ * (normProfile Q (x - z) : ℂ)) f₁ f₂ := by
  obtain ⟨-, -, hH, hm, hG, hF⟩ := groundState_profile h
  have hT := memH_translate hH (-z)
  simp only [← sub_eq_add_neg] at hT
  exact ⟨_, _, classification_memH_phase hT θ,
    (classification_mass_phase _ z hθ).trans hm,
    (classification_kin_phase _ _ z hθ).trans hG,
    (classification_quart_phase _ z hθ).trans hF⟩

end AndersonEdge
