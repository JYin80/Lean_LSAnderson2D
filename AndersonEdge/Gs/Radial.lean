module

public import AndersonEdge.Gs.Strict

/-!
# Radial symmetry of the optimizers

A nonnegative continuous optimizer is radial about a point, §6.2 [ext:5.2].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-! ### Changes of variables -/

/-- Lebesgue measure on the plane is a Haar measure, as used for the changes of variables of
§6.2 [ext:5.2]. -/
private lemma radial_isAddHaarMeasure : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] radial_isAddHaarMeasure

/-- The reflection in the line `x₁ = c` is an involution, §6.2 [ext:5.2]. -/
private lemma radial_refl_refl (c : ℝ) (x : ℝ × ℝ) : refl c (refl c x) = x :=
  Prod.ext (by simp only [refl]; ring) (by simp only [refl])

/-- The reflection in the line `x₁ = c` fixes the points of this line, §6.2 [ext:5.2]. -/
private lemma radial_refl_line {c : ℝ} {x : ℝ × ℝ} (hx : x.1 = c) : refl c x = x :=
  Prod.ext (by simp only [refl]; linarith) (by simp only [refl])

/-- The reflection in the line `x₁ = c` is continuous, §6.2 [ext:5.2]. -/
private lemma radial_refl_continuous (c : ℝ) : Continuous (refl c) := by
  unfold refl
  fun_prop

/-- The reflection in the line `x₁ = c` preserves Lebesgue measure and is a measurable embedding,
§6.2 [ext:5.2]. -/
private lemma radial_refl_measure (c : ℝ) :
    MeasurePreserving (refl c) volume volume ∧ MeasurableEmbedding (refl c) := by
  have hp : MeasurePreserving (refl c) volume volume :=
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * c)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  exact ⟨hp, (MeasurableEquiv.ofInvolutive (refl c) (radial_refl_refl c)
    hp.measurable).measurableEmbedding⟩

/-- A rotation of the plane preserves Lebesgue measure and is a measurable embedding,
§6.2 [ext:5.2]. -/
private lemma radial_rot_measure {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (rot a b) volume volume ∧ MeasurableEmbedding (rot a b) := by
  have hc : Continuous (rot a b) := by
    unfold rot
    fun_prop
  have hinj : Function.Injective (rot a b) := fun x y hxy => by
    have h1 : a * x.1 - b * x.2 = a * y.1 - b * y.2 := congrArg Prod.fst hxy
    have h2 : b * x.1 + a * x.2 = b * y.1 + a * y.2 := congrArg Prod.snd hxy
    refine Prod.ext ?_ ?_
    · linear_combination a * h1 + b * h2 - (x.1 - y.1) * hab
    · linear_combination a * h2 - b * h1 - (x.2 - y.2) * hab
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (a • LinearMap.fst ℝ ℝ ℝ - b • LinearMap.snd ℝ ℝ ℝ).prod
      (b • LinearMap.fst ℝ ℝ ℝ + a • LinearMap.snd ℝ ℝ ℝ)
  have hL : ⇑L = rot a b := by
    funext x
    simp [L, rot]
  have hdet : LinearMap.det L = 1 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, L]
    linear_combination hab
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℝ × ℝ)) (f := L)
    (by rw [hdet]; exact one_ne_zero)
  rw [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul, hL] at hmap
  exact ⟨⟨hc.measurable, hmap⟩, hc.measurableEmbedding hinj⟩

/-- Vertical lines have measure zero, §6.2 [ext:5.2]. -/
private lemma radial_line (c : ℝ) : ∀ᵐ x : ℝ × ℝ, x.1 ≠ c :=
  Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume c)

/-- A map that exchanges the two sides of a vertical line splits an integral into two integrals
over one side, §6.2 [ext:5.2]. -/
private lemma radial_split {f : ℝ × ℝ → ℝ} (hf : Integrable f) {T : ℝ × ℝ → ℝ × ℝ}
    (hT : MeasurePreserving T volume volume) (he : MeasurableEmbedding T) {c : ℝ}
    (hc : ∀ x, (T x).1 < c ↔ c < x.1) :
    (∫ x in {x : ℝ × ℝ | c < x.1}, f x) + ∫ x in {x : ℝ × ℝ | c < x.1}, f (T x) = ∫ x, f x := by
  have hm : MeasurableSet {x : ℝ × ℝ | c < x.1} := measurableSet_lt measurable_const measurable_fst
  have e1 : T ⁻¹' {x : ℝ × ℝ | x.1 < c} = {x : ℝ × ℝ | c < x.1} := Set.ext hc
  have e2 : ({x : ℝ × ℝ | x.1 < c} : Set (ℝ × ℝ)) =ᵐ[volume] ({x : ℝ × ℝ | c < x.1}ᶜ : Set _) := by
    filter_upwards [radial_line c] with x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact ⟨le_of_lt, fun h => h.lt_of_ne hx⟩
  have e3 := hT.setIntegral_preimage_emb he f {x : ℝ × ℝ | x.1 < c}
  rw [e1, setIntegral_congr_set e2] at e3
  rw [e3, integral_add_compl hm hf]

/-! ### Integrals of real functions -/

/-- The mass of a real function, without norms, §6.2 [ext:5.2]. -/
private lemma radial_cMass (g : ℝ × ℝ → ℝ) : cMass g = ∫ x, g x ^ 2 := by
  simp only [cMass, Real.norm_eq_abs, sq_abs]

/-- The kinetic energy of a real gradient, without norms, §6.2 [ext:5.2]. -/
private lemma radial_cKin (g₁ g₂ : ℝ × ℝ → ℝ) : cKin g₁ g₂ = ∫ x, (g₁ x ^ 2 + g₂ x ^ 2) := by
  simp only [cKin, Real.norm_eq_abs, sq_abs]

/-- The quartic integral of a real function, without norms, §6.2 [ext:5.2]. -/
private lemma radial_cQuart (g : ℝ × ℝ → ℝ) : cQuart g = ∫ x, g x ^ 4 := by
  simp only [cQuart, Real.norm_eq_abs, Even.pow_abs (show Even 4 from ⟨2, rfl⟩)]

/-- The fourth power of a real element of `H` is integrable, §6.2 [ext:5.2]. -/
private lemma radial_integrable_four {w w₁ w₂ : ℝ × ℝ → ℝ} (h : MemH w w₁ w₂) :
    Integrable fun x => w x ^ 4 := by
  refine ((gn_memH h).1.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr
    (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, Even.pow_abs (show Even 4 from ⟨2, rfl⟩)]

/-- The squared length of the gradient of a real element of `H` is integrable, §6.2 [ext:5.2]. -/
private lemma radial_integrable_grad {w w₁ w₂ : ℝ × ℝ → ℝ} (h : MemH w w₁ w₂) :
    Integrable fun x => w₁ x ^ 2 + w₂ x ^ 2 :=
  h.2.1.integrable_sq.add h.2.2.1.integrable_sq

/-- A measure preserving change of variables that keeps the length of the gradient maps optimizers
to optimizers, §6.2 [ext:5.2]. -/
private lemma radial_comp {w w₁ w₂ g₁ g₂ : ℝ × ℝ → ℝ} (h : IsOptimizer w w₁ w₂)
    {T : ℝ × ℝ → ℝ × ℝ} (hT : MeasurePreserving T volume volume) (he : MeasurableEmbedding T)
    (hH : MemH (fun x => w (T x)) g₁ g₂)
    (hg : ∀ x, g₁ x ^ 2 + g₂ x ^ 2 = w₁ (T x) ^ 2 + w₂ (T x) ^ 2) :
    IsOptimizer (fun x => w (T x)) g₁ g₂ := by
  obtain ⟨-, hm, hG, hF⟩ := h
  refine ⟨hH, ?_, ?_, ?_⟩
  · rw [← hm, radial_cMass, radial_cMass]
    exact hT.integral_comp he fun x => w x ^ 2
  · rw [← hG, radial_cKin, radial_cKin]
    simp only [hg]
    exact hT.integral_comp he fun x => w₁ x ^ 2 + w₂ x ^ 2
  · rw [← hF, radial_cQuart, radial_cQuart]
    exact hT.integral_comp he fun x => w x ^ 4

/-- Translates of optimizers are optimizers, §6.2 [ext:5.2]. -/
private lemma radial_translate {w w₁ w₂ : ℝ × ℝ → ℝ} (h : IsOptimizer w w₁ w₂) (z : ℝ × ℝ) :
    IsOptimizer (fun x => w (x + z)) (fun x => w₁ (x + z)) (fun x => w₂ (x + z)) :=
  radial_comp h (measurePreserving_add_right volume z) (measurableEmbedding_addRight z)
    (memH_translate h.1 z) fun _ => rfl

/-- Rotated optimizers are optimizers, §6.2 [ext:5.2]. -/
private lemma radial_rotate {w w₁ w₂ : ℝ × ℝ → ℝ} (h : IsOptimizer w w₁ w₂) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) : ∃ g₁ g₂, IsOptimizer (fun x => w (rot a b x)) g₁ g₂ := by
  obtain ⟨hT, he⟩ := radial_rot_measure hab
  refine ⟨_, _, radial_comp h hT he (memH_rot h.1 hab) fun x => ?_⟩
  simp only [smul_eq_mul]
  linear_combination (w₁ (rot a b x) ^ 2 + w₂ (rot a b x) ^ 2) * hab

/-! ### Polarization of an optimizer -/

/-- The polarization of a differentiable optimizer in the line `x₁ = c` is an optimizer,
§6.2 [ext:5.2]. -/
private lemma radial_polarize {w w₁ w₂ : ℝ × ℝ → ℝ} (h : IsOptimizer w w₁ w₂)
    (hw : ContDiff ℝ 1 w) (c : ℝ) :
    ∃ W₁ W₂, IsOptimizer (fun x => 1 / 2 * (w x + w (refl c x)) +
      Real.sign (x.1 - c) * |1 / 2 * (w x - w (refl c x))|) W₁ W₂ := by
  obtain ⟨hT, he⟩ := radial_refl_measure c
  obtain ⟨hH, hm, hG, hF⟩ := h
  have hr := memH_refl hH c
  have hrc : ContDiff ℝ 1 (refl c) := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  -- the even part `s` and the odd part `d` of `w`
  set s : ℝ × ℝ → ℝ := fun x => 1 / 2 * (w x + w (refl c x)) with hs
  set d : ℝ × ℝ → ℝ := fun x => 1 / 2 * (w x - w (refl c x)) with hd
  have hcomb : ∀ α β : ℝ, MemH (fun x => α * w x + β * w (refl c x))
      (fun x => α * w₁ x + β * -w₁ (refl c x)) (fun x => α * w₂ x + β * w₂ (refl c x)) := by
    intro α β
    have e : ∀ g : ℝ × ℝ → ℝ, g + (α - 1) • g = fun x => α * g x := fun g => by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h1 := memH_add_smul hH hH (α - 1)
    rw [e, e, e] at h1
    exact memH_add_smul h1 hr β
  have hsH : MemH s (fun x => 1 / 2 * w₁ x + 1 / 2 * -w₁ (refl c x))
      (fun x => 1 / 2 * w₂ x + 1 / 2 * w₂ (refl c x)) := by
    have e : s = fun x => 1 / 2 * w x + 1 / 2 * w (refl c x) := funext fun x => mul_add _ _ _
    rw [e]
    exact hcomb _ _
  have hdH : MemH d (fun x => 1 / 2 * w₁ x + -(1 / 2) * -w₁ (refl c x))
      (fun x => 1 / 2 * w₂ x + -(1 / 2) * w₂ (refl c x)) := by
    have e : d = fun x => 1 / 2 * w x + -(1 / 2) * w (refl c x) := funext fun x => by
      simp only [hd]
      ring
    rw [e]
    exact hcomb _ _
  have hdc : ContDiff ℝ 1 d := contDiff_const.mul (hw.sub (hw.comp hrc))
  obtain ⟨hd1, hd2⟩ := memH_grad hdH hdc
  have hodd : ∀ x, d (refl c x) = -d x := fun x => by
    simp only [hd, radial_refl_refl]
    ring
  have hseven : ∀ x, s (refl c x) = s x := fun x => by
    simp only [hs, radial_refl_refl]
    ring
  have hoH := memH_polarize hdc hdH.1 (hdH.2.1.ae_eq hd1) (hdH.2.2.1.ae_eq hd2) hodd
  set o : ℝ × ℝ → ℝ := fun x => Real.sign (x.1 - c) * |d x| with ho
  set o₁ : ℝ × ℝ → ℝ := fun x => Real.sign (x.1 - c) * (Real.sign (d x) * pd (1, 0) d x) with ho₁
  set o₂ : ℝ × ℝ → ℝ := fun x => Real.sign (x.1 - c) * (Real.sign (d x) * pd (0, 1) d x) with ho₂
  have hoodd : ∀ x, o (refl c x) = -o x := fun x => by
    have e : (refl c x).1 - c = -(x.1 - c) := by
      simp only [refl]
      ring
    simp only [ho, hodd, e, abs_neg, Real.sign_neg, neg_mul]
  have ho2 : ∀ x, o x ^ 2 = d x ^ 2 := fun x => by
    rcases lt_trichotomy x.1 c with hx | hx | hx
    · simp only [ho, Real.sign_of_neg (sub_neg.2 hx), neg_one_mul, neg_sq, sq_abs]
    · have e : d x = 0 := by
        simp only [hd, radial_refl_line hx, sub_self, mul_zero]
      simp only [ho, e, abs_zero, mul_zero]
    · simp only [ho, Real.sign_of_pos (sub_pos.2 hx), one_mul, sq_abs]
  have hP := memH_add_smul hsH hoH 1
  have hM := memH_add_smul hsH hoH (-1)
  have eP : s + (1 : ℝ) • o = fun x => s x + o x := funext fun x => by
    simp only [Pi.add_apply, one_smul]
  have eM : s + (-1 : ℝ) • o = fun x => s (refl c x) + o (refl c x) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hseven, hoodd, neg_one_mul]
  rw [eP] at hP
  rw [eM] at hM
  set P₁ := (fun x => 1 / 2 * w₁ x + 1 / 2 * -w₁ (refl c x)) + (1 : ℝ) • o₁ with hP₁
  set P₂ := (fun x => 1 / 2 * w₂ x + 1 / 2 * w₂ (refl c x)) + (1 : ℝ) • o₂ with hP₂
  set M₁ := (fun x => 1 / 2 * w₁ x + 1 / 2 * -w₁ (refl c x)) + (-1 : ℝ) • o₁ with hM₁
  set M₂ := (fun x => 1 / 2 * w₂ x + 1 / 2 * w₂ (refl c x)) + (-1 : ℝ) • o₂ with hM₂
  set W : ℝ × ℝ → ℝ := fun x => s x + o x with hW
  have eW : ∀ x, W (refl c x) = s x - o x := fun x => by
    simp only [hW, hseven, hoodd, sub_eq_add_neg]
  have ew : ∀ x, w x = s x + d x := fun x => by
    simp only [hs, hd]
    ring
  have ewr : ∀ x, w (refl c x) = s x - d x := fun x => by
    simp only [hs, hd]
    ring
  -- mass and quartic integral, by adding the mirror image
  have hdouble : ∀ f : ℝ × ℝ → ℝ, Integrable f →
      ∫ x, (f x + f (refl c x)) = 2 * ∫ x, f x := fun f hf => by
    have hf' : Integrable fun x => f (refl c x) := (hT.integrable_comp_emb he).2 hf
    rw [integral_add hf hf', hT.integral_comp he f, two_mul]
  have mP : cMass W = 1 := by
    have h1 := hdouble _ hP.1.integrable_sq
    have h2 := hdouble _ hH.1.integrable_sq
    have e : ∀ x, W x ^ 2 + W (refl c x) ^ 2 = w x ^ 2 + w (refl c x) ^ 2 := fun x => by
      rw [eW, ew, ewr]
      simp only [hW]
      linear_combination 2 * ho2 x
    simp only [e] at h1
    rw [radial_cMass] at hm ⊢
    linarith
  have fP : cQuart W = gnConst := by
    have h1 := hdouble _ (radial_integrable_four hP)
    have h2 := hdouble _ (radial_integrable_four hH)
    have e : ∀ x, W x ^ 4 + W (refl c x) ^ 4 = w x ^ 4 + w (refl c x) ^ 4 := fun x => by
      rw [eW, ew, ewr]
      simp only [hW]
      linear_combination (12 * s x ^ 2 + 2 * o x ^ 2 + 2 * d x ^ 2) * ho2 x
    simp only [e] at h1
    rw [radial_cQuart] at hF ⊢
    linarith
  have mM : cMass (fun x => W (refl c x)) = 1 := by
    rw [← mP, radial_cMass, radial_cMass]
    exact hT.integral_comp he fun x => W x ^ 2
  have fM : cQuart (fun x => W (refl c x)) = gnConst := by
    rw [← fP, radial_cQuart, radial_cQuart]
    exact hT.integral_comp he fun x => W x ^ 4
  -- the two kinetic energies are at least one, and their sum is at most two
  have kP : 1 ≤ cKin P₁ P₂ := by
    have h1 := (gn_memH hP).2
    rw [fP, mP, one_mul] at h1
    exact le_of_mul_le_mul_left ((mul_one _).trans_le h1) gnConst_pos
  have kM : 1 ≤ cKin M₁ M₂ := by
    have h1 := (gn_memH hM).2
    rw [fM, mM, one_mul] at h1
    exact le_of_mul_le_mul_left ((mul_one _).trans_le h1) gnConst_pos
  have hsum : cKin P₁ P₂ + cKin M₁ M₂ ≤ 2 := by
    have iw := radial_integrable_grad hH
    have h2 := hdouble _ iw
    rw [← radial_cKin, hG, mul_one] at h2
    rw [← h2, radial_cKin, radial_cKin,
      ← integral_add (radial_integrable_grad hP) (radial_integrable_grad hM)]
    refine integral_mono_ae ((radial_integrable_grad hP).add (radial_integrable_grad hM))
      (iw.add ((hT.integrable_comp_emb he).2 iw)) ?_
    have hle : ∀ r t y : ℝ, (Real.sign r * (Real.sign t * y)) ^ 2 ≤ y ^ 2 := fun r t y => by
      rcases Real.sign_apply_eq r with e | e | e <;>
        rcases Real.sign_apply_eq t with e' | e' | e' <;> rw [e, e'] <;> nlinarith [sq_nonneg y]
    filter_upwards [hd1, hd2] with x h1 h2
    have l1 : o₁ x ^ 2 ≤ pd (1, 0) d x ^ 2 := hle _ _ _
    have l2 : o₂ x ^ 2 ≤ pd (0, 1) d x ^ 2 := hle _ _ _
    rw [← h1] at l1
    rw [← h2] at l2
    simp only [hP₁, hP₂, hM₁, hM₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  exact ⟨P₁, P₂, hP, mP, by linarith, fP⟩

/-! ### The equation of an optimizer -/

/-- The inverse of `1 - Δ` is linear, §6.2 [ext:5.2]. -/
private lemma radial_yuk_sub {f g : ℝ × ℝ → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) (x : ℝ × ℝ) :
    yuk (fun y => f y - g y) x = yuk f x - yuk g x := by
  have hfg : MemLp (fun y => f y - g y) 2 := hf.sub hg
  have c1 := (yuk_bounded hf).1
  have c2 := (yuk_bounded hg).1
  have c3 := (yuk_bounded hfg).1
  have hc : Continuous fun y => yuk (fun y => f y - g y) y - (yuk f y - yuk g y) :=
    c3.sub (c1.sub c2)
  have h0 : ∀ᵐ y, yuk (fun y => f y - g y) y - (yuk f y - yuk g y) = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable fun ψ hψ hψ' => ?_
    have ht : IsTest ψ := ⟨hψ, hψ'⟩
    have hK : MemLp (yuk ψ) 2 := (yuk_memH ht).1
    have hi : ∀ u : ℝ × ℝ → ℝ, Continuous u → Integrable fun y => u y * ψ y := fun u hu =>
      (hu.mul hψ.continuous).integrable_of_hasCompactSupport hψ'.mul_left
    have e : (fun y => ψ y • (yuk (fun y => f y - g y) y - (yuk f y - yuk g y))) = fun y =>
        yuk (fun y => f y - g y) y * ψ y - (yuk f y * ψ y - yuk g y * ψ y) := funext fun y => by
      rw [smul_eq_mul]
      ring
    have e' : (fun y => (f y - g y) * yuk ψ y) = fun y => f y * yuk ψ y - g y * yuk ψ y :=
      funext fun y => sub_mul _ _ _
    have i1 : Integrable fun y => yuk f y * ψ y - yuk g y * ψ y := (hi _ c1).sub (hi _ c2)
    have i2 : Integrable fun y => f y * yuk ψ y := hf.integrable_mul hK
    have i3 : Integrable fun y => g y * yuk ψ y := hg.integrable_mul hK
    rw [e, integral_sub (hi _ c3) i1, integral_sub (hi _ c1) (hi _ c2), yuk_adjoint hfg ht,
      yuk_adjoint hf ht, yuk_adjoint hg ht, e', integral_sub i2 i3, sub_self]
  have h1 := congrFun (hc.ae_eq_iff_eq volume continuous_const |>.1 h0) x
  exact sub_eq_zero.1 h1

/-- A continuous optimizer solves its equation at every point, and it is bounded,
§6.2 [ext:5.2]. -/
private lemma radial_repr {w w₁ w₂ : ℝ × ℝ → ℝ} (h : IsOptimizer w w₁ w₂) (hc : Continuous w) :
    MemLp (fun x => 2 / gnConst * w x ^ 3) 2 ∧
      (∀ x, w x = yuk (fun x => 2 / gnConst * w x ^ 3) x) ∧ ∃ B, ∀ x, |w x| ≤ B := by
  have h3 : MemLp (fun x => 2 / gnConst * w x ^ 3) 2 := by
    have h6 := (sextic_memH h.1).1.integrable_norm_pow (by norm_num : (6 : ℕ) ≠ 0)
    refine ((memLp_two_iff_integrable_sq (hc.pow 3).aestronglyMeasurable).2
      (h6.congr (Eventually.of_forall fun x => ?_))).const_mul _
    simp only [Pi.pow_apply, Real.norm_eq_abs, Even.pow_abs (show Even 6 from ⟨3, rfl⟩)]
    ring
  obtain ⟨hK, hB⟩ := yuk_bounded h3
  have e := (hc.ae_eq_iff_eq volume hK).1 (optimizer_repr h)
  exact ⟨h3, congrFun e, _, fun x => (congrArg abs (congrFun e x)).trans_le (hB x)⟩

/-- A continuous integrable function that is nonnegative on a half plane and has integral zero
there vanishes there, §6.2 [ext:5.2]. -/
private lemma radial_zero {f : ℝ × ℝ → ℝ} {c : ℝ} (hc : Continuous f) (hi : Integrable f)
    (h0 : ∀ x : ℝ × ℝ, c < x.1 → 0 ≤ f x) (hz : ∫ x in {x : ℝ × ℝ | c < x.1}, f x = 0)
    {x : ℝ × ℝ} (hx : c < x.1) : f x = 0 := by
  have ho : IsOpen {x : ℝ × ℝ | c < x.1} := isOpen_lt continuous_const continuous_fst
  have h1 : 0 ≤ᵐ[volume.restrict {x : ℝ × ℝ | c < x.1}] f := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    exact h0 y hy
  have h2 := (setIntegral_eq_zero_iff_of_nonneg_ae h1 hi.integrableOn).1 hz
  exact Measure.eqOn_open_of_ae_eq h2 ho hc.continuousOn continuousOn_const hx

/-- An optimizer is symmetric in every vertical line that halves its mass, §6.2 [ext:5.2]. -/
theorem optimizer_refl {w w₁ w₂ : ℝ × ℝ → ℝ} (h : IsOptimizer w w₁ w₂) (hc : Continuous w)
    (h0 : ∀ x, 0 ≤ w x) {c : ℝ} (hhalf : ∫ x in {x : ℝ × ℝ | c < x.1}, w x ^ 2 = 1 / 2) (x : ℝ × ℝ)
    :
    w (refl c x) = w x := by
  obtain ⟨v, hvw, hv2, -, -, -⟩ := optimizer_regular h (Eventually.of_forall h0)
  rw [(hv2.continuous.ae_eq_iff_eq volume hc).1 hvw] at hv2
  have hrc := radial_refl_continuous c
  obtain ⟨hT, he⟩ := radial_refl_measure c
  obtain ⟨W₁, W₂, hW⟩ := radial_polarize h (hv2.of_le one_le_two) c
  set W : ℝ × ℝ → ℝ := fun x => 1 / 2 * (w x + w (refl c x)) +
    Real.sign (x.1 - c) * |1 / 2 * (w x - w (refl c x))| with hWd
  -- on the two sides of the line, `W` is the larger and the smaller of `w` and its mirror image
  have hmax : ∀ a b : ℝ, 1 / 2 * (a + b) + |1 / 2 * (a - b)| = max a b := fun a b => by
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab, abs_of_nonpos (by linarith)]
      ring
    · rw [max_eq_left hab, abs_of_nonneg (by linarith)]
      ring
  have hmin : ∀ a b : ℝ, 1 / 2 * (a + b) - |1 / 2 * (a - b)| = min a b := fun a b => by
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab, abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right hab, abs_of_nonneg (by linarith)]
      ring
  have hWp : ∀ x : ℝ × ℝ, c < x.1 → W x = max (w x) (w (refl c x)) := fun x hx => by
    simp only [hWd, Real.sign_of_pos (sub_pos.2 hx), one_mul, hmax]
  have hWm : ∀ x : ℝ × ℝ, x.1 < c → W x = min (w x) (w (refl c x)) := fun x hx => by
    simp only [hWd, Real.sign_of_neg (sub_neg.2 hx), neg_one_mul, ← sub_eq_add_neg, hmin]
  have hW0 : ∀ x : ℝ × ℝ, x.1 = c → W x = w x := fun x hx => by
    simp only [hWd, hx, sub_self, Real.sign_zero, zero_mul, radial_refl_line hx]
    ring
  have hWc : Continuous W := by
    have e : W = fun x => if c ≤ x.1 then max (w x) (w (refl c x)) else
        min (w x) (w (refl c x)) := by
      funext x
      rcases lt_trichotomy x.1 c with hx | hx | hx
      · rw [ite_eq_right (not_le.2 hx), hWm x hx]
      · rw [ite_eq_left hx.ge, hW0 x hx, radial_refl_line hx, max_self]
      · rw [ite_eq_left hx.le, hWp x hx]
    rw [e]
    refine (hc.max (hc.comp hrc)).if_le (hc.min (hc.comp hrc)) continuous_const continuous_fst
      fun x hx => ?_
    simp only [Function.comp_apply, radial_refl_line hx.symm, max_self, min_self]
  obtain ⟨hw3, hwK, B, hB⟩ := radial_repr h hc
  obtain ⟨hW3, hWK, B', hB'⟩ := radial_repr hW hWc
  have hb : 0 < 2 / gnConst := div_pos two_pos gnConst_pos
  -- the source of `W - w`
  set R : ℝ × ℝ → ℝ := fun x => 2 / gnConst * W x ^ 3 - 2 / gnConst * w x ^ 3 with hR
  have hRK : ∀ x, yuk R x = W x - w x := fun x => by
    rw [hWK x, hwK x]
    exact radial_yuk_sub hW3 hw3 x
  have hRc : Continuous R :=
    (continuous_const.mul (hWc.pow 3)).sub (continuous_const.mul (hc.pow 3))
  have hRB : ∀ x, |R x| ≤ 2 / gnConst * B' ^ 3 + 2 / gnConst * B ^ 3 := fun x => by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hb, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hB' x) 3) hb.le
    · rw [abs_mul, abs_of_pos hb, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hB x) 3) hb.le
  have hside : ∀ x : ℝ × ℝ, (refl c x).1 < c ↔ c < x.1 := fun x => by
    simp only [refl]
    constructor <;> intro hx <;> linarith
  have hRp : ∀ x : ℝ × ℝ, c < x.1 → R (refl c x) = -R x := fun x hx => by
    simp only [hR, hWp x hx, hWm _ ((hside x).2 hx), radial_refl_refl]
    rcases le_total (w x) (w (refl c x)) with hab | hab
    · rw [max_eq_right hab, min_eq_right hab]
      ring
    · rw [max_eq_left hab, min_eq_left hab]
      ring
  have hRodd : ∀ x, R (refl c x) = -R x := fun x => by
    rcases lt_trichotomy x.1 c with hx | hx | hx
    · have h1 := hRp (refl c x) (by rwa [← hside, radial_refl_refl])
      rw [radial_refl_refl] at h1
      rw [h1, neg_neg]
    · have e : R x = 0 := by simp only [hR, hW0 x hx, sub_self]
      rw [radial_refl_line hx, e, neg_zero]
    · exact hRp x hx
  have hR0 : ∀ x : ℝ × ℝ, c < x.1 → 0 ≤ R x := fun x hx => by
    refine sub_nonneg.2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 x) ?_ 3) hb.le)
    rw [hWp x hx]
    exact le_max_left _ _
  -- the difference of `w` and its mirror image has one sign on the half plane
  have hsign : (∀ x : ℝ × ℝ, c < x.1 → w (refl c x) ≤ w x) ∨
      ∀ x : ℝ × ℝ, c < x.1 → w x ≤ w (refl c x) := by
    refine (yuk_half hRc hRB hRodd hR0).imp (fun hz x hx => ?_) fun hp x hx => ?_
    · have h1 : W x ^ 3 = w x ^ 3 := mul_left_cancel₀ hb.ne' (sub_eq_zero.1 (hz x hx))
      have h2 : 0 ≤ W x := by
        rw [hWp x hx]
        exact (h0 x).trans (le_max_left _ _)
      have h3 : W x = w x := (pow_left_inj₀ h2 (h0 x) three_ne_zero).1 h1
      rw [hWp x hx] at h3
      exact max_eq_left_iff.1 h3
    · have h1 := hp x hx
      rw [hRK, hWp x hx, sub_pos] at h1
      rcases lt_max_iff.1 h1 with h2 | h2
      · exact absurd h2 (lt_irrefl _)
      · exact h2.le
  -- the two halves have equal mass
  have iw : Integrable fun x => w x ^ 2 := h.1.1.integrable_sq
  have iwr : Integrable fun x => w (refl c x) ^ 2 := (hT.integrable_comp_emb he).2 iw
  have hhalf' : ∫ x in {x : ℝ × ℝ | c < x.1}, w (refl c x) ^ 2 = 1 / 2 := by
    have h1 := radial_split iw hT he hside
    rw [← radial_cMass, h.2.1, hhalf] at h1
    linarith
  have cw : Continuous fun x => w x ^ 2 := hc.pow 2
  have cwr : Continuous fun x => w (refl c x) ^ 2 := (hc.comp hrc).pow 2
  have hpos : ∀ x : ℝ × ℝ, c < x.1 → w (refl c x) = w x := fun x hx => by
    refine (pow_left_inj₀ (h0 _) (h0 x) two_ne_zero).1 ?_
    rcases hsign with hs | hs
    · refine (sub_eq_zero.1 (radial_zero (f := fun x => w x ^ 2 - w (refl c x) ^ 2)
        (cw.sub cwr) (iw.sub iwr) (fun y hy => ?_) ?_ hx)).symm
      · exact sub_nonneg.2 (pow_le_pow_left₀ (h0 _) (hs y hy) 2)
      · rw [integral_sub iw.integrableOn iwr.integrableOn, hhalf, hhalf', sub_self]
    · refine sub_eq_zero.1 (radial_zero (f := fun x => w (refl c x) ^ 2 - w x ^ 2)
        (cwr.sub cw) (iwr.sub iw) (fun y hy => ?_) ?_ hx)
      · exact sub_nonneg.2 (pow_le_pow_left₀ (h0 _) (hs y hy) 2)
      · rw [integral_sub iwr.integrableOn iw.integrableOn, hhalf, hhalf', sub_self]
  rcases lt_trichotomy x.1 c with hx | hx | hx
  · have h1 := hpos (refl c x) (by rwa [← hside, radial_refl_refl])
    rw [radial_refl_refl] at h1
    exact h1.symm
  · rw [radial_refl_line hx]
  · exact hpos x hx

/-! ### Radial symmetry -/

/-- Some vertical line halves the integral of a function with integral one, §6.2 [ext:5.2]. -/
private lemma radial_half {f : ℝ × ℝ → ℝ} (hf : Integrable f) (h1 : ∫ x, f x = 1) :
    ∃ c : ℝ, ∫ x in {x : ℝ × ℝ | c < x.1}, f x = 1 / 2 := by
  have hm : ∀ c : ℝ, MeasurableSet {x : ℝ × ℝ | c < x.1} := fun c =>
    measurableSet_lt measurable_const measurable_fst
  set F : ℝ → ℝ × ℝ → ℝ := fun c => {x : ℝ × ℝ | c < x.1}.indicator f with hF
  have hFm : ∀ c, AEStronglyMeasurable (F c) := fun c => hf.aestronglyMeasurable.indicator (hm c)
  have hFb : ∀ c, ∀ᵐ x, ‖F c x‖ ≤ ‖f x‖ := fun c =>
    Eventually.of_forall fun x => norm_indicator_le_norm_self f x
  have hon : ∀ {c : ℝ} {x : ℝ × ℝ}, c < x.1 → F c x = f x := fun {c x} hx =>
    Set.indicator_of_mem (s := {x : ℝ × ℝ | c < x.1}) hx f
  have hoff : ∀ {c : ℝ} {x : ℝ × ℝ}, x.1 ≤ c → F c x = 0 := fun {c x} hx =>
    Set.indicator_of_notMem (s := {x : ℝ × ℝ | c < x.1}) (not_lt.2 hx) f
  have hcont : Continuous fun c => ∫ x, F c x := by
    refine continuous_iff_continuousAt.2 fun c => ?_
    refine continuousAt_of_dominated (Eventually.of_forall hFm) (Eventually.of_forall hFb)
      hf.norm ?_
    filter_upwards [radial_line c] with x hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [lt_mem_nhds hx] with t ht
      exact (hoff ht.le).symm
    · refine (continuousAt_const (y := f x)).congr ?_
      filter_upwards [gt_mem_nhds hx] with t ht
      exact (hon ht).symm
  have htop : Tendsto (fun c => ∫ x, F c x) atTop (𝓝 0) := by
    have h2 := tendsto_integral_filter_of_dominated_convergence (l := atTop) (F := F)
      (f := fun _ => (0 : ℝ)) _ (Eventually.of_forall hFm) (Eventually.of_forall hFb) hf.norm
      (Eventually.of_forall fun x => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop x.1] with t ht
        exact (hoff ht).symm))
    rwa [integral_zero] at h2
  have hbot : Tendsto (fun c => ∫ x, F c x) atBot (𝓝 1) := by
    have h2 := tendsto_integral_filter_of_dominated_convergence (l := atBot) (F := F)
      (f := f) _ (Eventually.of_forall hFm) (Eventually.of_forall hFb) hf.norm
      (Eventually.of_forall fun x => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_lt_atBot x.1] with t ht
        exact (hon ht).symm))
    rwa [h1] at h2
  obtain ⟨p, hp⟩ := (htop.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨q, hq⟩ := (hbot.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨p, hp.le⟩ ⟨q, hq.le⟩
  refine ⟨c, ?_⟩
  rw [← integral_indicator (hm c)]
  exact hc

/-- A nonnegative continuous optimizer that is even under `x ↦ -x` is symmetric in the line
`x₁ = 0`, §6.2 [ext:5.2]. -/
private lemma radial_even {u u₁ u₂ : ℝ × ℝ → ℝ} (h : IsOptimizer u u₁ u₂) (hc : Continuous u)
    (h0 : ∀ x, 0 ≤ u x) (he : ∀ x, u (-x) = u x) (x : ℝ × ℝ) : u (refl 0 x) = u x := by
  refine optimizer_refl h hc h0 ?_ x
  have h1 := radial_split h.1.1.integrable_sq (Measure.measurePreserving_neg volume)
    (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding (c := 0) fun y => by
      rw [Prod.fst_neg, neg_lt_zero]
  simp only [he] at h1
  rw [← radial_cMass, h.2.1] at h1
  linarith

/-- A nonnegative continuous optimizer is radial about some point, §6.2 [ext:5.2]. -/
theorem optimizer_radial {w w₁ w₂ : ℝ × ℝ → ℝ} (h : IsOptimizer w w₁ w₂) (hc : Continuous w)
    (h0 : ∀ x, 0 ≤ w x) : ∃ z : ℝ × ℝ, ∀ x y : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 = y.1 ^ 2 + y.2 ^ 2 →
      w (x + z) = w (y + z) := by
  have hrot : ∀ a b : ℝ, Continuous (rot a b) := fun a b => by
    unfold rot
    fun_prop
  -- the vertical and the horizontal line that halve the mass
  obtain ⟨c₁, hc₁⟩ := radial_half h.1.1.integrable_sq (by rw [← radial_cMass, h.2.1])
  obtain ⟨g₁, g₂, hg⟩ := radial_rotate h (a := 0) (b := 1) (by norm_num)
  obtain ⟨c₂, hc₂⟩ := radial_half hg.1.1.integrable_sq (by rw [← radial_cMass, hg.2.1])
  have s1 : ∀ p q : ℝ, w (2 * c₁ - p, q) = w (p, q) := fun p q =>
    optimizer_refl h hc h0 hc₁ (p, q)
  have s2 : ∀ p q : ℝ, w (p, 2 * c₂ - q) = w (p, q) := fun p q => by
    have h1 := optimizer_refl hg (hc.comp (hrot 0 1)) (fun x => h0 _) hc₂ (q, -p)
    have e1 : rot 0 1 (refl c₂ (q, -p)) = (p, 2 * c₂ - q) :=
      Prod.ext (by simp only [rot, refl]; ring) (by simp only [rot, refl]; ring)
    have e2 : rot 0 1 (q, -p) = (p, q) :=
      Prod.ext (by simp only [rot]; ring) (by simp only [rot]; ring)
    rwa [e1, e2] at h1
  refine ⟨(c₁, c₂), ?_⟩
  set u : ℝ × ℝ → ℝ := fun x => w (x + (c₁, c₂)) with hu
  have huc : Continuous u := hc.comp (continuous_id.add continuous_const)
  have hue : ∀ x, u (-x) = u x := fun x => by
    have e1 : -x + (c₁, c₂) = (2 * c₁ - (x.1 + c₁), 2 * c₂ - (x.2 + c₂)) :=
      Prod.ext (by simp only [Prod.fst_add, Prod.fst_neg]; ring)
        (by simp only [Prod.snd_add, Prod.snd_neg]; ring)
    have e2 : x + (c₁, c₂) = (x.1 + c₁, x.2 + c₂) :=
      Prod.ext (by simp only [Prod.fst_add]) (by simp only [Prod.snd_add])
    simp only [hu]
    rw [e1, e2, s1, s2]
  -- symmetry in every line through the centre
  have hline : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ∀ ξ, u (rot a b (refl 0 ξ)) = u (rot a b ξ) := by
    intro a b hab ξ
    obtain ⟨k₁, k₂, hk⟩ := radial_rotate (radial_translate h (c₁, c₂)) hab
    refine radial_even hk (huc.comp (hrot a b)) (fun x => h0 _) (fun x => ?_) ξ
    have e : rot a b (-x) = -rot a b x :=
      Prod.ext (by simp only [rot, Prod.fst_neg, Prod.snd_neg]; ring)
        (by simp only [rot, Prod.fst_neg, Prod.snd_neg]; ring)
    change u (rot a b (-x)) = u (rot a b x)
    rw [e, hue]
  intro x y hxy
  change u x = u y
  by_cases hne : x = y
  · rw [hne]
  have hpos : 0 < (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
    refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne' fun h1 => hne ?_
    have h2 : (x.1 - y.1) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
    have h3 : (x.2 - y.2) ^ 2 = 0 := by linarith
    exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
      (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
  -- `(a, b)` is the direction of `x - y` and `r` its length
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 :=
    ⟨_, Real.sqrt_pos.2 hpos, Real.sq_sqrt hpos.le⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a * r = x.1 - y.1 := ⟨_, div_mul_cancel₀ _ hr.ne'⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b * r = x.2 - y.2 := ⟨_, div_mul_cancel₀ _ hr.ne'⟩
  have hab : a ^ 2 + b ^ 2 = 1 := by
    refine mul_right_cancel₀ (pow_pos hr 2).ne' ?_
    rw [← ha, ← hb] at hr2
    linear_combination -hr2
  have hξ : 2 * (a * x.1 + b * x.2) = r := by
    refine mul_right_cancel₀ hr.ne' ?_
    linear_combination 2 * x.1 * ha + 2 * x.2 * hb - hr2 + hxy
  have h1 := hline a b hab (a * x.1 + b * x.2, -b * x.1 + a * x.2)
  have e1 : rot a b (a * x.1 + b * x.2, -b * x.1 + a * x.2) = x :=
    Prod.ext (by simp only [rot]; linear_combination x.1 * hab)
      (by simp only [rot]; linear_combination x.2 * hab)
  have e2 : rot a b (refl 0 (a * x.1 + b * x.2, -b * x.1 + a * x.2)) = y :=
    Prod.ext (by simp only [rot, refl]; linear_combination x.1 * hab - a * hξ - ha)
      (by simp only [rot, refl]; linear_combination x.2 * hab - b * hξ - hb)
  rw [e1, e2] at h1
  exact h1.symm

end AndersonEdge
