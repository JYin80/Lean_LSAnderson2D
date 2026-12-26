module

public import AndersonEdge.Gs.ClassHSymm
public import AndersonEdge.Gs.Compact
public import AndersonEdge.Gs.Euler

/-!
# Sign and phase of an optimizer

The strict positivity of the inverse of `1 - Δ` on a half plane, and the sign and the phase of an
optimizer, §6.2 [ext:5.2].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-! ### The heat kernel on a half plane -/

/-- Lebesgue measure on the plane is a Haar measure, as used for the translations in the heat
semigroup of §6.2 [ext:5.2]. -/
private lemma strict_isAddHaarMeasure : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] strict_isAddHaarMeasure

/-- The heat kernel is nonnegative at positive times, §6.2 [ext:5.2]. -/
private lemma strict_heat_nonneg {t : ℝ} (ht : 0 < t) (x : ℝ × ℝ) : 0 ≤ heat t x := by
  unfold heat
  positivity

/-- The heat kernel is a product of two one-dimensional Gaussians, §6.2 [ext:5.2]. -/
private lemma strict_heat_eq_mul (t : ℝ) (x : ℝ × ℝ) : heat t x = (4 * Real.pi * t)⁻¹ *
    (Real.exp (-(4 * t)⁻¹ * x.1 ^ 2) * Real.exp (-(4 * t)⁻¹ * x.2 ^ 2)) := by
  rw [heat, ← Real.exp_add]
  ring_nf

/-- The heat kernel is integrable, §6.2 [ext:5.2]. -/
private lemma strict_heat_integrable {t : ℝ} (ht : 0 < t) : Integrable (heat t) := by
  have hb : (0 : ℝ) < (4 * t)⁻¹ := by positivity
  exact (((integrable_exp_neg_mul_sq hb).mul_prod (integrable_exp_neg_mul_sq hb)).const_mul
    (4 * Real.pi * t)⁻¹).congr (Eventually.of_forall fun x => (strict_heat_eq_mul t x).symm)

/-- The heat kernel has integral one, §6.2 [ext:5.2]. -/
private lemma strict_heat_integral {t : ℝ} (ht : 0 < t) : ∫ x, heat t x = 1 := by
  have e : heat t = fun x : ℝ × ℝ => (4 * Real.pi * t)⁻¹ *
      (Real.exp (-(4 * t)⁻¹ * x.1 ^ 2) * Real.exp (-(4 * t)⁻¹ * x.2 ^ 2)) :=
    funext (strict_heat_eq_mul t)
  rw [e, integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun s : ℝ => Real.exp (-(4 * t)⁻¹ * s ^ 2))
      (fun s : ℝ => Real.exp (-(4 * t)⁻¹ * s ^ 2)), integral_gaussian,
    Real.mul_self_sqrt (by positivity)]
  field_simp

/-- The heat kernel decreases with the Euclidean distance, §6.2 [ext:5.2]. -/
private lemma strict_heat_le {t : ℝ} (ht : 0 < t) {a b : ℝ × ℝ}
    (h : a.1 ^ 2 + a.2 ^ 2 ≤ b.1 ^ 2 + b.2 ^ 2) : heat t b ≤ heat t a := by
  unfold heat
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  exact div_le_div_of_nonneg_right (neg_le_neg h) (by positivity)

/-- The heat kernel decreases strictly with the Euclidean distance, §6.2 [ext:5.2]. -/
private lemma strict_heat_lt {t : ℝ} (ht : 0 < t) {a b : ℝ × ℝ}
    (h : a.1 ^ 2 + a.2 ^ 2 < b.1 ^ 2 + b.2 ^ 2) : heat t b < heat t a := by
  unfold heat
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) (by positivity)
  exact div_lt_div_of_pos_right (neg_lt_neg h) (by positivity)

/-- The reflection in the line `x₁ = c` preserves Lebesgue measure and is a measurable embedding,
§6.2 [ext:5.2]. -/
private lemma strict_refl_measure (c : ℝ) :
    MeasurePreserving (refl c) volume volume ∧ MeasurableEmbedding (refl c) := by
  have hr : Function.Involutive (refl c) := fun x =>
    Prod.ext (by simp only [refl]; ring) (by simp only [refl])
  have hp : MeasurePreserving (refl c) volume volume :=
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * c)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  exact ⟨hp, (MeasurableEquiv.ofInvolutive (refl c) hr hp.measurable).measurableEmbedding⟩

/-- The heat semigroup of a source that is odd under `refl c`, nonnegative on one side and not zero
there, is positive on that side, §6.2 [ext:5.2]. -/
private lemma strict_heatOp_pos {f : ℝ × ℝ → ℝ} {B c t : ℝ} (ht : 0 < t) (hc : Continuous f)
    (hB : ∀ x, |f x| ≤ B) (hodd : ∀ x, f (refl c x) = -f x) (h0 : ∀ x, c < x.1 → 0 ≤ f x)
    {x y₀ : ℝ × ℝ} (hx : c < x.1) (hy₀ : c < y₀.1) (hf₀ : f y₀ ≠ 0) : 0 < heatOp t f x := by
  obtain ⟨hp, he⟩ := strict_refl_measure c
  have hi : Integrable fun y => heat t (x - y) * f y :=
    ((strict_heat_integrable ht).comp_sub_left x).mul_bdd hc.aestronglyMeasurable
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hB y))
  have hi' : Integrable fun y => heat t (x - refl c y) * f (refl c y) :=
    (hp.integrable_comp_emb he).2 hi
  have e' : ∫ y, heat t (x - refl c y) * f (refl c y) = ∫ y, heat t (x - y) * f y :=
    hp.integral_comp he fun y => heat t (x - y) * f y
  set J : ℝ × ℝ → ℝ := fun y =>
    heat t (x - y) * f y + heat t (x - refl c y) * f (refl c y) with hJ
  -- by oddness `J` is the difference of the two kernels times the source
  have hJe : ∀ y, J y = (heat t (x - y) - heat t (x - refl c y)) * f y := fun y => by
    simp only [hJ, hodd y]
    ring
  have hsq : ∀ y : ℝ × ℝ, (x - refl c y).1 ^ 2 + (x - refl c y).2 ^ 2 =
      (x - y).1 ^ 2 + (x - y).2 ^ 2 + 4 * ((x.1 - c) * (y.1 - c)) := fun y => by
    simp only [refl, Prod.fst_sub, Prod.snd_sub]
    ring
  have hJ0 : 0 ≤ J := fun y => by
    rw [Pi.zero_apply, hJe]
    rcases lt_trichotomy y.1 c with hy | hy | hy
    · have h1 : heat t (x - y) ≤ heat t (x - refl c y) := strict_heat_le ht (by
        rw [hsq]
        nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 hy)])
      have h2 : f y ≤ 0 := by
        have h3 := h0 (refl c y) (by simp only [refl]; linarith)
        rw [hodd] at h3
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h1) h2
    · have h1 : refl c y = y := Prod.ext (by simp only [refl]; linarith) (by simp only [refl])
      rw [h1, sub_self, zero_mul]
    · have h1 : heat t (x - refl c y) ≤ heat t (x - y) := strict_heat_le ht (by
        rw [hsq]
        nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 hy)])
      exact mul_nonneg (sub_nonneg.2 h1) (h0 y hy)
  have hJ₀ : 0 < J y₀ := by
    rw [hJe]
    refine mul_pos (sub_pos.2 (strict_heat_lt ht ?_)) ((h0 y₀ hy₀).lt_of_ne' hf₀)
    rw [hsq]
    nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 hy₀)]
  have hheat : Continuous fun y => heat t (x - y) := by
    unfold heat
    fun_prop
  have hrefl : Continuous (refl c) := by
    unfold refl
    fun_prop
  have hJc : Continuous J := by
    have h1 : Continuous fun y => heat t (x - refl c y) := hheat.comp hrefl
    exact (hheat.mul hc).add (h1.mul (hc.comp hrefl))
  have hpos : 0 < ∫ y, J y :=
    integral_pos_of_integrable_nonneg_ne_zero hJc (hi.add hi') hJ0 hJ₀.ne'
  have hsum : ∫ y, J y = 2 * ∫ y, heat t (x - y) * f y := by
    rw [hJ, integral_add hi hi', e', two_mul]
  simp only [heatOp, smul_eq_mul]
  linarith

/-- The inverse of `1 - Δ` on a source that is odd under `refl c` and nonnegative on one side,
§6.2 [ext:5.2]. -/
theorem yuk_half {f : ℝ × ℝ → ℝ} {B c : ℝ} (hc : Continuous f) (hB : ∀ x, |f x| ≤ B)
    (hodd : ∀ x, f (refl c x) = -f x) (h0 : ∀ x, c < x.1 → 0 ≤ f x) :
    (∀ x, c < x.1 → f x = 0) ∨ ∀ x, c < x.1 → 0 < yuk f x := by
  by_cases h : ∀ x, c < x.1 → f x = 0
  · exact Or.inl h
  refine Or.inr fun x hx => ?_
  push Not at h
  obtain ⟨y₀, hy₀, hf₀⟩ := h
  have hpos : ∀ t : ℝ, 0 < t → 0 < heatOp t f x := fun t ht =>
    strict_heatOp_pos ht hc hB hodd h0 hx hy₀ hf₀
  have hm : AEStronglyMeasurable (fun t => Real.exp (-t) * heatOp t f x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h1 : Measurable fun p : ℝ × (ℝ × ℝ) => heat p.1 (x - p.2) * f p.2 := by
      have h2 : Measurable fun p : ℝ × (ℝ × ℝ) => f p.2 := hc.measurable.comp measurable_snd
      unfold heat
      fun_prop
    have h3 : StronglyMeasurable fun t : ℝ => heatOp t f x := by
      simp only [heatOp, smul_eq_mul]
      exact h1.stronglyMeasurable.integral_prod_right'
    have h4 : Continuous fun t : ℝ => Real.exp (-t) := by fun_prop
    exact (h4.stronglyMeasurable.mul h3).aestronglyMeasurable
  have hb : ∀ t : ℝ, 0 < t → |heatOp t f x| ≤ B := fun t ht => by
    have h1 : ‖∫ y, heat t (x - y) * f y‖ ≤ ∫ y, heat t (x - y) * B := by
      refine norm_integral_le_of_norm_le
        (((strict_heat_integrable ht).comp_sub_left x).mul_const B)
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, Real.norm_of_nonneg (strict_heat_nonneg ht _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB y) (strict_heat_nonneg ht _)
    rw [integral_mul_const, integral_sub_left_eq_self (heat t) volume x, strict_heat_integral ht,
      one_mul, Real.norm_eq_abs] at h1
    simpa only [heatOp, smul_eq_mul] using h1
  have hint : IntegrableOn (fun t => Real.exp (-t) * heatOp t f x) (Set.Ioi (0 : ℝ)) := by
    refine ((integrableOn_exp_neg_Ioi 0).mul_const B).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos _).le
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t => Real.exp (-t) * heatOp t f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (mul_pos (Real.exp_pos _) (hpos t ht)).le
  refine (setIntegral_pos_iff_support_of_nonneg_ae hnn hint).2 ?_
  have hsub : Set.Ioi (0 : ℝ) ⊆
      Function.support (fun t => Real.exp (-t) * heatOp t f x) ∩ Set.Ioi 0 :=
    fun t ht => ⟨(mul_pos (Real.exp_pos _) (hpos t ht)).ne', ht⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  simp

/-! ### The sign of a real optimizer -/

/-- A multiple of an element of `H` is in `H`, §6.2 [ext:5.2]. -/
private lemma strict_memH_smul {f f₁ f₂ : ℝ × ℝ → ℝ} (h : MemH f f₁ f₂) (c : ℝ) :
    MemH (fun x => c * f x) (fun x => c * f₁ x) (fun x => c * f₂ x) := by
  have e : ∀ g : ℝ × ℝ → ℝ, g + (c - 1) • g = fun x => c * g x := fun g => by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simpa only [e] using memH_add_smul h h (c - 1)

/-- A linear combination of two real elements of `H` is in `H`, §6.2 [ext:5.2]. -/
private lemma strict_memH_comb {u u₁ u₂ v v₁ v₂ : ℝ × ℝ → ℝ} (hu : MemH u u₁ u₂)
    (hv : MemH v v₁ v₂) (α β : ℝ) :
    MemH (fun x => α * u x + β * v x) (fun x => α * u₁ x + β * v₁ x)
      (fun x => α * u₂ x + β * v₂ x) :=
  memH_add_smul (strict_memH_smul hu α) hv β

/-- The mass of a real function, without norms, §6.2 [ext:5.2]. -/
private lemma strict_cMass (g : ℝ × ℝ → ℝ) : cMass g = ∫ x, g x ^ 2 := by
  simp only [cMass, Real.norm_eq_abs, sq_abs]

/-- The kinetic energy of a real gradient, without norms, §6.2 [ext:5.2]. -/
private lemma strict_cKin (g₁ g₂ : ℝ × ℝ → ℝ) : cKin g₁ g₂ = ∫ x, (g₁ x ^ 2 + g₂ x ^ 2) := by
  simp only [cKin, Real.norm_eq_abs, sq_abs]

/-- The quartic integral of a real function, without norms, §6.2 [ext:5.2]. -/
private lemma strict_cQuart (g : ℝ × ℝ → ℝ) : cQuart g = ∫ x, g x ^ 4 := by
  simp only [cQuart, Real.norm_eq_abs, Even.pow_abs (show Even 4 from ⟨2, rfl⟩)]

/-- The fourth power of a real element of `H` is integrable, §6.2 [ext:5.2]. -/
private lemma strict_integrable_four {w w₁ w₂ : ℝ × ℝ → ℝ} (h : MemH w w₁ w₂) :
    Integrable fun x => w x ^ 4 := by
  refine ((gn_memH h).1.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr
    (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, Even.pow_abs (show Even 4 from ⟨2, rfl⟩)]

/-- A real element of `H` for which the sharp inequality is an equality has one sign,
§6.2 [ext:5.2]. -/
private lemma strict_sign {w w₁ w₂ : ℝ × ℝ → ℝ} (h : MemH w w₁ w₂)
    (he : cQuart w = gnConst * (cMass w * cKin w₁ w₂)) :
    (∀ᵐ x, 0 ≤ w x) ∨ ∀ᵐ x, w x ≤ 0 := by
  -- the positive part `p` and the negative part `q` of `w`
  set p : ℝ × ℝ → ℝ := fun x => 1 / 2 * |w x| + 1 / 2 * w x with hp
  set p₁ : ℝ × ℝ → ℝ := fun x => 1 / 2 * (Real.sign (w x) * w₁ x) + 1 / 2 * w₁ x with hp₁
  set p₂ : ℝ × ℝ → ℝ := fun x => 1 / 2 * (Real.sign (w x) * w₂ x) + 1 / 2 * w₂ x with hp₂
  set q : ℝ × ℝ → ℝ := fun x => 1 / 2 * |w x| + -1 / 2 * w x with hq
  set q₁ : ℝ × ℝ → ℝ := fun x => 1 / 2 * (Real.sign (w x) * w₁ x) + -1 / 2 * w₁ x with hq₁
  set q₂ : ℝ × ℝ → ℝ := fun x => 1 / 2 * (Real.sign (w x) * w₂ x) + -1 / 2 * w₂ x with hq₂
  have hP : MemH p p₁ p₂ := strict_memH_comb (memH_abs h) h (1 / 2) (1 / 2)
  have hQ : MemH q q₁ q₂ := strict_memH_comb (memH_abs h) h (1 / 2) (-1 / 2)
  have hsq : ∀ a : ℝ, (1 / 2 * |a| + 1 / 2 * a) ^ 2 + (1 / 2 * |a| + -1 / 2 * a) ^ 2 = a ^ 2 :=
    fun a => by rcases abs_choice a with ha | ha <;> rw [ha] <;> ring
  have hfour : ∀ a : ℝ, (1 / 2 * |a| + 1 / 2 * a) ^ 4 + (1 / 2 * |a| + -1 / 2 * a) ^ 4 = a ^ 4 :=
    fun a => by rcases abs_choice a with ha | ha <;> rw [ha] <;> ring
  have hgrad : ∀ a b : ℝ, (1 / 2 * (Real.sign a * b) + 1 / 2 * b) ^ 2 +
      (1 / 2 * (Real.sign a * b) + -1 / 2 * b) ^ 2 ≤ b ^ 2 := fun a b => by
    rcases Real.sign_apply_eq a with ha | ha | ha <;> rw [ha] <;> nlinarith [sq_nonneg b]
  have em : cMass w = cMass p + cMass q := by
    rw [strict_cMass, strict_cMass, strict_cMass,
      ← integral_add hP.1.integrable_sq hQ.1.integrable_sq]
    exact integral_congr_ae (Eventually.of_forall fun x => (hsq (w x)).symm)
  have eF : cQuart w = cQuart p + cQuart q := by
    rw [strict_cQuart, strict_cQuart, strict_cQuart,
      ← integral_add (strict_integrable_four hP) (strict_integrable_four hQ)]
    exact integral_congr_ae (Eventually.of_forall fun x => (hfour (w x)).symm)
  have eG : cKin p₁ p₂ + cKin q₁ q₂ ≤ cKin w₁ w₂ := by
    have iP : Integrable fun x => p₁ x ^ 2 + p₂ x ^ 2 :=
      hP.2.1.integrable_sq.add hP.2.2.1.integrable_sq
    have iQ : Integrable fun x => q₁ x ^ 2 + q₂ x ^ 2 :=
      hQ.2.1.integrable_sq.add hQ.2.2.1.integrable_sq
    have iw : Integrable fun x => w₁ x ^ 2 + w₂ x ^ 2 :=
      h.2.1.integrable_sq.add h.2.2.1.integrable_sq
    rw [strict_cKin, strict_cKin, strict_cKin, ← integral_add iP iQ]
    refine integral_mono (iP.add iQ) iw fun x => ?_
    have h1 := hgrad (w x) (w₁ x)
    have h2 := hgrad (w x) (w₂ x)
    simp only [hp₁, hp₂, hq₁, hq₂]
    linarith
  have hκ := gnConst_pos
  have gP := (gn_memH hP).2
  have gQ := (gn_memH hQ).2
  have mP : 0 ≤ cMass p := integral_nonneg fun _ => by positivity
  have mQ : 0 ≤ cMass q := integral_nonneg fun _ => by positivity
  have kP : 0 ≤ cKin p₁ p₂ := integral_nonneg fun _ => by positivity
  have kQ : 0 ≤ cKin q₁ q₂ := integral_nonneg fun _ => by positivity
  have hcross : cMass p * cKin q₁ q₂ = 0 := by
    have h1 : gnConst * (cMass w * (cKin p₁ p₂ + cKin q₁ q₂)) ≤
        gnConst * (cMass w * cKin w₁ w₂) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left eG ?_) hκ.le
      rw [em]
      exact add_nonneg mP mQ
    rw [← he, eF, em] at h1
    have h2 : gnConst * (cMass p * cKin q₁ q₂ + cMass q * cKin p₁ p₂) ≤ 0 := by
      linarith
    have h3 : cMass p * cKin q₁ q₂ + cMass q * cKin p₁ p₂ ≤ 0 :=
      le_of_mul_le_mul_left (h2.trans_eq (mul_zero _).symm) hκ
    have h4 := mul_nonneg mP kQ
    have h5 := mul_nonneg mQ kP
    linarith
  rcases mP.eq_or_lt with h0 | h0
  · refine Or.inr ?_
    have hz : ∫ x, p x ^ 2 = 0 := by rw [← strict_cMass, ← h0]
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      hP.1.integrable_sq).1 hz] with x hx
    have h1 : p x = 0 := (pow_eq_zero_iff two_ne_zero).1 hx
    simp only [hp] at h1
    linarith [le_abs_self (w x)]
  · refine Or.inl ?_
    have hk : cKin q₁ q₂ = 0 := (mul_eq_zero.1 hcross).resolve_left h0.ne'
    rw [hk, mul_zero, mul_zero, strict_cQuart] at gQ
    have hz : ∫ x, q x ^ 4 = 0 := le_antisymm gQ (integral_nonneg fun _ => by positivity)
    filter_upwards [(integral_eq_zero_iff_of_nonneg
      (fun x => Even.pow_nonneg (show Even 4 from ⟨2, rfl⟩) (q x))
      (strict_integrable_four hQ)).1 hz] with x hx
    have h1 : q x = 0 := (pow_eq_zero_iff four_ne_zero).1 hx
    simp only [hq] at h1
    linarith [abs_nonneg (w x)]

/-! ### The phase of a complex optimizer -/

/-- The equality case of the inequalities that give one sharp constant for real and complex
functions: `a`, `b` are the mass and the kinetic energy of the real part, `P`, `Q` the quartic
integrals of the two parts and `I` the mixed one, §6.2 [ext:5.2]. -/
private lemma strict_equality {κ a b P Q I : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hQ0 : 0 ≤ Q) (hI0 : 0 ≤ I) (hP : P ≤ κ * (a * b))
    (hQ : Q ≤ κ * ((1 - a) * (1 - b))) (hI : I ^ 2 ≤ P * Q) (hsum : P + 2 * I + Q = κ) :
    b = a ∧ P = κ * (a * a) ∧ Q = κ * ((1 - a) * (1 - a)) ∧ I = κ * (a * (1 - a)) := by
  have ha' : 0 ≤ 1 - a := sub_nonneg.2 ha1
  have hb' : 0 ≤ 1 - b := sub_nonneg.2 hb1
  have hPQ : P * Q ≤ κ ^ 2 * ((a * (1 - b)) * (b * (1 - a))) := by
    calc P * Q ≤ (κ * (a * b)) * (κ * ((1 - a) * (1 - b))) :=
          mul_le_mul hP hQ hQ0 (by positivity)
      _ = κ ^ 2 * ((a * (1 - b)) * (b * (1 - a))) := by ring
  have hIle : I ≤ κ * ((a * (1 - b) + b * (1 - a)) / 2) := by
    refine (pow_le_pow_iff_left₀ hI0 (by positivity) two_ne_zero).1 ((hI.trans hPQ).trans ?_)
    rw [mul_pow κ]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [sq_nonneg (a * (1 - b) - b * (1 - a))]
  have htot : κ * (a * b) + 2 * (κ * ((a * (1 - b) + b * (1 - a)) / 2)) +
      κ * ((1 - a) * (1 - b)) = κ := by ring
  have eP : P = κ * (a * b) := by linarith
  have eQ : Q = κ * ((1 - a) * (1 - b)) := by linarith
  have eI : I = κ * ((a * (1 - b) + b * (1 - a)) / 2) := by linarith
  have hab : b = a := by
    have h1 : κ ^ 2 * ((a - b) / 2) ^ 2 ≤ 0 := by
      have h2 := hI.trans hPQ
      rw [eI] at h2
      linear_combination h2
    have h3 : ((a - b) / 2) ^ 2 ≤ 0 :=
      le_of_mul_le_mul_left (h1.trans_eq (mul_zero _).symm) (by positivity)
    have h4 : (a - b) / 2 = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h3 (sq_nonneg _))
    linarith
  rw [hab] at eP eQ eI
  exact ⟨hab, eP, eQ, eI.trans (by ring)⟩

/-- A real number with a given sign and square `a N²` is that sign times `√a N`, §6.2
[ext:5.2]. -/
private lemma strict_split {a s y N : ℝ} (ha : 0 ≤ a) (hs : s ^ 2 = 1) (hN : 0 ≤ N)
    (h0 : 0 ≤ s * y) (h : y ^ 2 = a * N ^ 2) : y = s * √a * N := by
  have h1 : s * y = √a * N := by
    rw [← Real.sqrt_sq h0, mul_pow, hs, one_mul, h, Real.sqrt_mul ha, Real.sqrt_sq hN]
  calc y = s ^ 2 * y := by rw [hs, one_mul]
    _ = s * (s * y) := by ring
    _ = s * √a * N := by rw [h1, mul_assoc]

/-- The Cauchy–Schwarz inequality for a unit vector of the plane, §6.2 [ext:5.2]. -/
private lemma strict_unit {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) (y z : ℝ) :
    (α * y + β * z) ^ 2 ≤ y ^ 2 + z ^ 2 := by
  have e : (α * y + β * z) ^ 2 + (α * z - β * y) ^ 2 = y ^ 2 + z ^ 2 := by
    linear_combination (y ^ 2 + z ^ 2) * h
  linarith [sq_nonneg (α * z - β * y)]

/-- A complex optimizer is a constant phase times a nonnegative one, §6.2 [ext:5.2]. -/
theorem optimizer_phase {f f₁ f₂ : ℝ × ℝ → ℂ} (h : IsOptimizer f f₁ f₂) :
    ∃ (θ : ℂ) (w w₁ w₂ : ℝ × ℝ → ℝ), ‖θ‖ = 1 ∧ IsOptimizer w w₁ w₂ ∧ (∀ᵐ x, 0 ≤ w x) ∧
      ∀ᵐ x, f x = θ * w x := by
  obtain ⟨hf, hm, hG, hF⟩ := h
  obtain ⟨hu, hv⟩ := memH_complex.1 hf
  set u : ℝ × ℝ → ℝ := fun x => (f x).re with hud
  set u₁ : ℝ × ℝ → ℝ := fun x => (f₁ x).re with hu₁d
  set u₂ : ℝ × ℝ → ℝ := fun x => (f₂ x).re with hu₂d
  set v : ℝ × ℝ → ℝ := fun x => (f x).im with hvd
  set v₁ : ℝ × ℝ → ℝ := fun x => (f₁ x).im with hv₁d
  set v₂ : ℝ × ℝ → ℝ := fun x => (f₂ x).im with hv₂d
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have iu := strict_integrable_four hu
  have iv := strict_integrable_four hv
  have s2u : MemLp (fun x => u x ^ 2) 2 :=
    (memLp_two_iff_integrable_sq (hu.1.aestronglyMeasurable.pow 2)).2
      (iu.congr (Eventually.of_forall fun x => by simp only [Pi.pow_apply]; ring))
  have s2v : MemLp (fun x => v x ^ 2) 2 :=
    (memLp_two_iff_integrable_sq (hv.1.aestronglyMeasurable.pow 2)).2
      (iv.congr (Eventually.of_forall fun x => by simp only [Pi.pow_apply]; ring))
  have iuv : Integrable fun x => u x ^ 2 * v x ^ 2 := s2u.integrable_mul s2v
  -- mass, kinetic energy and quartic integral split between the real and imaginary parts
  have em : cMass u + cMass v = 1 := by
    rw [← hm, strict_cMass, strict_cMass, cMass,
      ← integral_add hu.1.integrable_sq hv.1.integrable_sq]
    exact integral_congr_ae (Eventually.of_forall fun x => (hn (f x)).symm)
  have iGu : Integrable fun x => u₁ x ^ 2 + u₂ x ^ 2 :=
    hu.2.1.integrable_sq.add hu.2.2.1.integrable_sq
  have iGv : Integrable fun x => v₁ x ^ 2 + v₂ x ^ 2 :=
    hv.2.1.integrable_sq.add hv.2.2.1.integrable_sq
  have eG : cKin u₁ u₂ + cKin v₁ v₂ = 1 := by
    rw [← hG, strict_cKin, strict_cKin, cKin, ← integral_add iGu iGv]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hu₁d, hu₂d, hv₁d, hv₂d, hn]
    ring
  have eF : cQuart u + 2 * (∫ x, u x ^ 2 * v x ^ 2) + cQuart v = gnConst := by
    have i1 : Integrable fun x => u x ^ 4 + 2 * (u x ^ 2 * v x ^ 2) := iu.add (iuv.const_mul 2)
    rw [← hF, strict_cQuart, strict_cQuart, cQuart, ← integral_const_mul,
      ← integral_add iu (iuv.const_mul 2), ← integral_add i1 iv]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e : ‖f x‖ ^ 2 = u x ^ 2 + v x ^ 2 := hn (f x)
    have e4 : ‖f x‖ ^ 4 = (‖f x‖ ^ 2) ^ 2 := by ring
    simp only [e4, e]
    ring
  -- the mixed quartic term, by the Cauchy–Schwarz inequality
  have hI : (∫ x, u x ^ 2 * v x ^ 2) ^ 2 ≤ cQuart u * cQuart v := by
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
      (f := fun x => u x ^ 2) (g := fun x => v x ^ 2)
      (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall fun x => sq_nonneg _)
      (by rw [h2]; exact s2u) (by rw [h2]; exact s2v)
    have e4 : ∀ g : ℝ × ℝ → ℝ, ∫ x, (g x ^ 2) ^ 2 = cQuart g := fun g => by
      simp only [strict_cQuart, ← pow_mul]
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h1
    rw [e4, e4] at h1
    have h3 := pow_le_pow_left₀ (integral_nonneg fun x => by positivity) h1 2
    have q0 : ∀ g : ℝ × ℝ → ℝ, 0 ≤ cQuart g := fun g => integral_nonneg fun _ => by positivity
    rwa [mul_pow, Real.sq_sqrt (q0 u), Real.sq_sqrt (q0 v)] at h3
  set a : ℝ := cMass u with had
  set b : ℝ := cKin u₁ u₂ with hbd
  have evm : cMass v = 1 - a := by linarith
  have evk : cKin v₁ v₂ = 1 - b := by linarith
  have ha : 0 ≤ a := integral_nonneg fun _ => by positivity
  have hb : 0 ≤ b := integral_nonneg fun _ => by positivity
  have ha1 : a ≤ 1 := by
    have : 0 ≤ cMass v := integral_nonneg fun _ => by positivity
    linarith
  have hb1 : b ≤ 1 := by
    have : 0 ≤ cKin v₁ v₂ := integral_nonneg fun _ => by positivity
    linarith
  have hPle : cQuart u ≤ gnConst * (a * b) := (gn_memH hu).2
  have hQle : cQuart v ≤ gnConst * ((1 - a) * (1 - b)) := by
    have h1 := (gn_memH hv).2
    rwa [evm, evk] at h1
  have hQ0 : 0 ≤ cQuart v := integral_nonneg fun _ => by positivity
  have hI0 : 0 ≤ ∫ x, u x ^ 2 * v x ^ 2 := integral_nonneg fun _ => by positivity
  obtain ⟨hba, hP, hQ, hIe⟩ :=
    strict_equality gnConst_pos ha ha1 hb hb1 hQ0 hI0 hPle hQle hI eF
  have ha' : 0 ≤ 1 - a := sub_nonneg.2 ha1
  -- the squares of the two parts are proportional
  have hprop : ∀ᵐ x, (1 - a) * u x ^ 2 = a * v x ^ 2 := by
    have iz : Integrable fun x => ((1 - a) * u x ^ 2 - a * v x ^ 2) ^ 2 :=
      ((s2u.const_mul (1 - a)).sub (s2v.const_mul a)).integrable_sq
    have hz : ∫ x, ((1 - a) * u x ^ 2 - a * v x ^ 2) ^ 2 = 0 := by
      have e : (fun x => ((1 - a) * u x ^ 2 - a * v x ^ 2) ^ 2) = fun x =>
          (1 - a) ^ 2 * u x ^ 4 - 2 * a * (1 - a) * (u x ^ 2 * v x ^ 2) + a ^ 2 * v x ^ 4 :=
        funext fun x => by ring
      have i1 : Integrable fun x => (1 - a) ^ 2 * u x ^ 4 := iu.const_mul _
      have i2 : Integrable fun x => 2 * a * (1 - a) * (u x ^ 2 * v x ^ 2) := iuv.const_mul _
      have i3 : Integrable fun x => a ^ 2 * v x ^ 4 := iv.const_mul _
      have i12 : Integrable fun x =>
          (1 - a) ^ 2 * u x ^ 4 - 2 * a * (1 - a) * (u x ^ 2 * v x ^ 2) := i1.sub i2
      rw [e, integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
        integral_const_mul, ← strict_cQuart, ← strict_cQuart, hP, hQ, hIe]
      ring
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) iz).1 hz] with x hx
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hx)
  -- each part has one sign
  have hsign : ∀ {z z₁ z₂ : ℝ × ℝ → ℝ}, MemH z z₁ z₂ →
      cQuart z = gnConst * (cMass z * cKin z₁ z₂) →
      ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ᵐ x, 0 ≤ s * z x := by
    intro z z₁ z₂ hz he
    rcases strict_sign hz he with h1 | h1
    · exact ⟨1, by norm_num, h1.mono fun x hx => by rwa [one_mul]⟩
    · refine ⟨-1, by norm_num, h1.mono fun x hx => ?_⟩
      rw [neg_one_mul]
      exact neg_nonneg.2 hx
  obtain ⟨s, hs, hsu⟩ := hsign hu (by rw [hP, ← had, ← hbd, hba])
  obtain ⟨t, ht, htv⟩ := hsign hv (by rw [hQ, evm, evk, hba])
  set α : ℝ := s * √a with hα
  set β : ℝ := t * √(1 - a) with hβ
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    rw [hα, hβ, mul_pow, mul_pow, hs, ht, Real.sq_sqrt ha, Real.sq_sqrt ha']
    ring
  have hpt : ∀ᵐ x, u x = α * ‖f x‖ ∧ v x = β * ‖f x‖ := by
    filter_upwards [hprop, hsu, htv] with x hx hux hvx
    have e : ‖f x‖ ^ 2 = u x ^ 2 + v x ^ 2 := hn (f x)
    have e1 : u x ^ 2 = a * ‖f x‖ ^ 2 := by
      rw [e]
      linear_combination hx
    have e2 : v x ^ 2 = (1 - a) * ‖f x‖ ^ 2 := by
      rw [e]
      linear_combination -hx
    exact ⟨strict_split ha hs (norm_nonneg _) hux e1, strict_split ha' ht (norm_nonneg _) hvx e2⟩
  -- the nonnegative optimizer is the combination of the two parts with the weights `α`, `β`
  set w : ℝ × ℝ → ℝ := fun x => α * u x + β * v x with hwd
  set w₁ : ℝ × ℝ → ℝ := fun x => α * u₁ x + β * v₁ x with hw₁d
  set w₂ : ℝ × ℝ → ℝ := fun x => α * u₂ x + β * v₂ x with hw₂d
  have hw : MemH w w₁ w₂ := strict_memH_comb hu hv α β
  have hwf : ∀ᵐ x, w x = ‖f x‖ := hpt.mono fun x hx => by
    simp only [hwd]
    rw [hx.1, hx.2]
    linear_combination ‖f x‖ * hαβ
  have wm : cMass w = 1 := by
    refine (integral_congr_ae (hwf.mono fun x hx => ?_)).trans hm
    simp only [hx, norm_norm]
  have wq : cQuart w = gnConst := by
    refine (integral_congr_ae (hwf.mono fun x hx => ?_)).trans hF
    simp only [hx, norm_norm]
  have wk_le : cKin w₁ w₂ ≤ 1 := by
    have iw : Integrable fun x => w₁ x ^ 2 + w₂ x ^ 2 :=
      hw.2.1.integrable_sq.add hw.2.2.1.integrable_sq
    rw [← eG, hbd, strict_cKin, strict_cKin, strict_cKin, ← integral_add iGu iGv]
    refine integral_mono iw (iGu.add iGv) fun x => ?_
    have h1 := strict_unit hαβ (u₁ x) (v₁ x)
    have h2 := strict_unit hαβ (u₂ x) (v₂ x)
    simp only [hw₁d, hw₂d]
    linarith
  have wk : cKin w₁ w₂ = 1 := by
    refine le_antisymm wk_le ?_
    have h1 := (gn_memH hw).2
    rw [wq, wm, one_mul] at h1
    exact le_of_mul_le_mul_left ((mul_one _).trans_le h1) gnConst_pos
  refine ⟨⟨α, β⟩, w, w₁, w₂, ?_, ⟨hw, wm, wk, wq⟩, ?_, ?_⟩
  · have e : α * α + β * β = 1 := by linear_combination hαβ
    rw [Complex.norm_def, Complex.normSq_mk, e, Real.sqrt_one]
  · exact hwf.mono fun x hx => (norm_nonneg (f x)).trans_eq hx.symm
  · filter_upwards [hpt, hwf] with x h1 h2
    have e1 : (f x).re = α * w x := by
      rw [h2]
      exact h1.1
    have e2 : (f x).im = β * w x := by
      rw [h2]
      exact h1.2
    refine Complex.ext ?_ ?_
    · rw [e1]
      simp
    · rw [e2]
      simp

end AndersonEdge
