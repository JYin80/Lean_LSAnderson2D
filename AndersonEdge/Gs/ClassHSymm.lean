module

public import AndersonEdge.Gs.ClassHMaps

/-!
# Rotations, reflections and polarization in the class H

Maps of the plane that keep the integrals of (5.3) [pt:action], used in the classification of the
optimizers, §6.2 [ext:5.2].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Changes of variables in the class of (5.3) [pt:action] -/

/-- `H` is preserved by a measure preserving change of variables `T` with a constant derivative
`L`, with the gradient given by the chain rule. It gives the rotations and reflections used in
§6.2 [ext:5.2]. -/
private lemma classHSymm_memH_comp {f f₁ f₂ g₁ g₂ : ℝ × ℝ → 𝕜} (h : MemH f f₁ f₂)
    (T : ℝ × ℝ ≃ₜ ℝ × ℝ) (hT : MeasurePreserving T volume volume)
    (hTd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T)
    (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hL : ∀ x, HasFDerivAt T L x)
    (hg1 : g₁ = fun x => (L (1, 0)).1 • f₁ (T x) + (L (1, 0)).2 • f₂ (T x))
    (hg2 : g₂ = fun x => (L (0, 1)).1 • f₁ (T x) + (L (0, 1)).2 • f₂ (T x)) :
    MemH (fun x => f (T x)) g₁ g₂ := by
  obtain ⟨hf, hf1, hf2, φ, hφ, t0, t1, t2⟩ := h
  have htest : ∀ n, IsTest (fun x => φ n (T x)) := fun n =>
    ⟨(hφ n).1.comp hTd, (hφ n).2.comp_homeomorph T⟩
  have hpd : ∀ n (e x : ℝ × ℝ), pd e (fun y => φ n (T y)) x =
      (L e).1 • pd (1, 0) (φ n) (T x) + (L e).2 • pd (0, 1) (φ n) (T x) := by
    intro n e x
    have d : HasFDerivAt (φ n) (fderiv ℝ (φ n) (T x)) (T x) :=
      (((hφ n).1.differentiable (by simp)).differentiableAt).hasFDerivAt
    have hc : HasFDerivAt (fun y => φ n (T y)) ((fderiv ℝ (φ n) (T x)).comp L) x :=
      d.comp x (hL x)
    have hsplit : L e = (L e).1 • ((1 : ℝ), (0 : ℝ)) + (L e).2 • ((0 : ℝ), (1 : ℝ)) :=
      Prod.ext (by simp) (by simp)
    simp only [pd]
    rw [hc.fderiv, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, map_smul]
  have hcomp : ∀ g : ℝ × ℝ → 𝕜, AEStronglyMeasurable g →
      eLpNorm (fun x => g (T x)) 2 = eLpNorm g 2 := fun g hg =>
    eLpNorm_comp_measurePreserving hg hT
  have hmem : ∀ p q : ℝ, MemLp (fun x => p • f₁ (T x) + q • f₂ (T x)) 2 := fun p q =>
    ((hf1.comp_measurePreserving hT).const_smul p).add
      ((hf2.comp_measurePreserving hT).const_smul q)
  have h0 : Tendsto (fun n => eLpNorm ((fun x => φ n (T x)) - fun x => f (T x)) 2) atTop
      (𝓝 0) := by
    refine t0.congr fun n => ?_
    exact (hcomp _ ((hφ n).1.continuous.aestronglyMeasurable.sub hf.aestronglyMeasurable)).symm
  have hgrad : ∀ e : ℝ × ℝ, Tendsto (fun n => eLpNorm (pd e (fun x => φ n (T x)) -
      fun x => (L e).1 • f₁ (T x) + (L e).2 • f₂ (T x)) 2) atTop (𝓝 0) := by
    intro e
    have ht : Tendsto (fun n => ‖(L e).1‖ₑ * eLpNorm (pd (1, 0) (φ n) - f₁) 2 +
        ‖(L e).2‖ₑ * eLpNorm (pd (0, 1) (φ n) - f₂) 2) atTop (𝓝 0) := by
      have := (ENNReal.Tendsto.const_mul (a := ‖(L e).1‖ₑ) t1 (Or.inr eNorm_ne_top)).add
        (ENNReal.Tendsto.const_mul (a := ‖(L e).2‖ₑ) t2 (Or.inr eNorm_ne_top))
      simpa only [mul_zero, add_zero] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      fun n => ?_
    have hm : ∀ e' : ℝ × ℝ, AEStronglyMeasurable (pd e' (φ n)) := fun e' =>
      (((hφ n).1.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    have e1 : (pd e (fun x => φ n (T x)) - fun x => (L e).1 • f₁ (T x) + (L e).2 • f₂ (T x)) =
        (L e).1 • (fun x => (pd (1, 0) (φ n) - f₁) (T x)) +
          (L e).2 • fun x => (pd (0, 1) (φ n) - f₂) (T x) := by
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hpd, smul_sub]
      abel
    dsimp only
    rw [e1]
    refine (eLpNorm_add_le one_le_two).trans ?_
    rw [eLpNorm_const_smul, eLpNorm_const_smul,
      hcomp _ ((hm _).sub hf1.aestronglyMeasurable),
      hcomp _ ((hm _).sub hf2.aestronglyMeasurable)]
  subst hg1 hg2
  exact ⟨hf.comp_measurePreserving hT, hmem _ _, hmem _ _, fun n x => φ n (T x), htest, h0,
    hgrad (1, 0), hgrad (0, 1)⟩

/-- Rotation of the plane by the angle with cosine `a` and sine `b`, §6.2 [ext:5.2]. -/
def rot (a b : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (a * x.1 - b * x.2, b * x.1 + a * x.2)

/-- Rotations act on the class `H`, §6.2 [ext:5.2]. -/
theorem memH_rot {f f₁ f₂ : ℝ × ℝ → 𝕜} (h : MemH f f₁ f₂) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    MemH (fun x => f (rot a b x)) (fun x => a • f₁ (rot a b x) + b • f₂ (rot a b x))
      (fun x => a • f₂ (rot a b x) - b • f₁ (rot a b x)) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ - b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (b • ContinuousLinearMap.fst ℝ ℝ ℝ + a • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hLrot : ⇑L = rot a b := by
    funext x
    simp [L, rot]
  have hinv : ∀ b' : ℝ, a ^ 2 + b' ^ 2 = 1 → ∀ x, rot a (-b') (rot a b' x) = x := by
    intro b' hb x
    refine Prod.ext ?_ ?_
    · simp only [rot]
      linear_combination x.1 * hb
    · simp only [rot]
      linear_combination x.2 * hb
  let T : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := rot a b
      invFun := rot a (-b)
      left_inv := hinv b hab
      right_inv := fun x => by
        have := hinv (-b) (by rwa [neg_sq]) x
        rwa [neg_neg] at this
      continuous_toFun := hLrot ▸ L.continuous
      continuous_invFun := by
        unfold rot
        fun_prop }
  have hTL : ⇑T = ⇑L := hLrot.symm
  have hT : MeasurePreserving T volume volume := by
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have hdet : LinearMap.det (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 1 := by
      rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, L]
      linear_combination hab
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℝ × ℝ))
      (f := (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) (by rw [hdet]; exact one_ne_zero)
    rw [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at hmap
    rw [hTL]
    exact ⟨L.continuous.measurable, hmap⟩
  have hL10 : L (1, 0) = (a, b) := by simp [L]
  have hL01 : L (0, 1) = (-b, a) := by simp [L]
  have hTx : ∀ x, T x = rot a b x := fun x => by rw [hTL, hLrot]
  refine classHSymm_memH_comp h T hT (hTL ▸ L.contDiff) L (fun x => hTL ▸ L.hasFDerivAt) ?_ ?_
  · funext x
    simp only [hL10, hTx]
  · funext x
    simp only [hL01, hTx, neg_smul, neg_add_eq_sub]

/-- Reflection in the line `x₁ = c`, §6.2 [ext:5.2]. -/
def refl (c : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (2 * c - x.1, x.2)

/-- The reflection of §6.2 [ext:5.2] is an involution. -/
private lemma classHSymm_refl_refl (c : ℝ) (x : ℝ × ℝ) : refl c (refl c x) = x :=
  Prod.ext (by simp only [refl]; ring) (by simp only [refl])

/-- The reflection of §6.2 [ext:5.2] is smooth. -/
private lemma classHSymm_contDiff_refl (c : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (refl c) :=
  (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

/-- The reflection of §6.2 [ext:5.2] as a homeomorphism. -/
private lemma classHSymm_exists_refl (c : ℝ) : ∃ T : ℝ × ℝ ≃ₜ ℝ × ℝ, ⇑T = refl c :=
  ⟨{ toFun := refl c
     invFun := refl c
     left_inv := classHSymm_refl_refl c
     right_inv := classHSymm_refl_refl c
     continuous_toFun := (classHSymm_contDiff_refl c).continuous
     continuous_invFun := (classHSymm_contDiff_refl c).continuous }, rfl⟩

/-- Reflections act on the class `H`, §6.2 [ext:5.2]. -/
theorem memH_refl {f f₁ f₂ : ℝ × ℝ → 𝕜} (h : MemH f f₁ f₂) (c : ℝ) :
    MemH (fun x => f (refl c x)) (fun x => -f₁ (refl c x)) (fun x => f₂ (refl c x)) := by
  obtain ⟨T, hTr⟩ := classHSymm_exists_refl c
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hT : MeasurePreserving T volume volume := by
    rw [hTr]
    exact (Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * c)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  have hL : ∀ x, HasFDerivAt T L x := fun x => by
    rw [hTr]
    exact (hasFDerivAt_fst.const_sub (2 * c)).prodMk hasFDerivAt_snd
  have hL10 : L (1, 0) = (-1, 0) := by simp [L]
  have hL01 : L (0, 1) = (0, 1) := by simp [L]
  have key := classHSymm_memH_comp h T hT (hTr ▸ classHSymm_contDiff_refl c) L hL
    (g₁ := fun x => -f₁ (refl c x)) (g₂ := fun x => f₂ (refl c x))
    (by
      rw [hL10, hTr]
      funext x
      simp)
    (by
      rw [hL01, hTr]
      funext x
      simp)
  rwa [hTr] at key

/-! ### Polarization in the class of (5.3) [pt:action] -/

/-- Dominated convergence in `L²` with one square integrable majorant, for the limits in the
polarization of §6.2 [ext:5.2]. -/
private lemma classHSymm_tendsto_of_dominated {F : ℕ → ℝ × ℝ → ℝ} {g b : ℝ × ℝ → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n)) (hb : MemLp b 2) (hle : ∀ n x, ‖F n x‖ ≤ ‖b x‖)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    MemLp g 2 ∧ Tendsto (fun n => eLpNorm (F n - g) 2) atTop (𝓝 0) := by
  have hgm : AEStronglyMeasurable g :=
    aestronglyMeasurable_of_tendsto_ae atTop hF (Eventually.of_forall hlim)
  have hgle : ∀ x, ‖g x‖ ≤ ‖b x‖ := fun x =>
    le_of_tendsto (hlim x).norm (Eventually.of_forall fun n => hle n x)
  have hg : MemLp g 2 := hb.of_le hgm (Eventually.of_forall hgle)
  refine ⟨hg, ?_⟩
  have hFg : ∀ n, MemLp (F n - g) 2 := fun n =>
    (hb.of_le (hF n) (Eventually.of_forall (hle n))).sub hg
  have key : Tendsto (fun n => ∫ x, ‖(F n - g) x‖ ^ (2 : ℝ)) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := (volume : Measure (ℝ × ℝ)))
      (F := fun n x => ‖(F n - g) x‖ ^ (2 : ℝ)) (f := fun _ => (0 : ℝ))
      (fun x => 4 * ‖b x‖ ^ 2)
      (fun n => ((hFg n).aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable)
      ((hb.norm.integrable_sq).const_mul 4)
      (fun n => Eventually.of_forall fun x => by
        have h1 : ‖(F n - g) x‖ ≤ 2 * ‖b x‖ := by
          rw [Pi.sub_apply, two_mul]
          exact (norm_sub_le _ _).trans (add_le_add (hle n x) (hgle x))
        rw [Real.norm_of_nonneg (by positivity), Real.rpow_two]
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring))
      (Eventually.of_forall fun x => by
        have t : Tendsto (fun n => ‖(F n - g) x‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.1 (hlim x)
        simpa using t.pow 2)
    simpa using this
  have h2 := ENNReal.tendsto_ofReal
    (key.rpow_const (p := (2 : ℝ)⁻¹) (Or.inr (by norm_num)))
  rw [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero] at h2
  refine h2.congr fun n => ?_
  rw [(hFg n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]

/-- The class of (5.3) [pt:action] at mesh zero is closed for convergence in `L²` of the function
and of both entries of its gradient. -/
private lemma classHSymm_memH_of_tendsto {f f₁ f₂ : ℝ × ℝ → ℝ} {g g₁ g₂ : ℕ → ℝ × ℝ → ℝ}
    (hf : MemLp f 2) (hf1 : MemLp f₁ 2) (hf2 : MemLp f₂ 2) (hg : ∀ n, MemH (g n) (g₁ n) (g₂ n))
    (t0 : Tendsto (fun n => eLpNorm (g n - f) 2) atTop (𝓝 0))
    (t1 : Tendsto (fun n => eLpNorm (g₁ n - f₁) 2) atTop (𝓝 0))
    (t2 : Tendsto (fun n => eLpNorm (g₂ n - f₂) 2) atTop (𝓝 0)) : MemH f f₁ f₂ := by
  obtain ⟨K, hK, hmem⟩ := memH_closed (𝕜 := ℝ)
  let v : ℕ → PiLp 2 fun _ : Fin 3 => Lp ℝ 2 (volume : Measure (ℝ × ℝ)) := fun n =>
    WithLp.toLp 2 ![(hg n).1.toLp _, (hg n).2.1.toLp _, (hg n).2.2.1.toLp _]
  let w : PiLp 2 fun _ : Fin 3 => Lp ℝ 2 (volume : Measure (ℝ × ℝ)) :=
    WithLp.toLp 2 ![hf.toLp _, hf1.toLp _, hf2.toLp _]
  have hv : ∀ n, v n ∈ K := fun n => (hmem _).2
    (memH_congr (hg n) (hg n).1.coeFn_toLp.symm (hg n).2.1.coeFn_toLp.symm
      (hg n).2.2.1.coeFn_toLp.symm)
  have t : Tendsto v atTop (𝓝 w) := by
    refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    fin_cases i
    · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g (fun n => (hg n).1) f hf).2 t0
    · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g₁ (fun n => (hg n).2.1) f₁ hf1).2 t1
    · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g₂ (fun n => (hg n).2.2.1) f₂ hf2).2 t2
  have hw : w ∈ K := hK.mem_of_tendsto t (Eventually.of_forall hv)
  exact memH_congr ((hmem _).1 hw) hf.coeFn_toLp hf1.coeFn_toLp hf2.coeFn_toLp

/-- The product of the sign of `x₁ - c` with a continuous function that vanishes on the line
`x₁ = c` is continuous, for the polarization of §6.2 [ext:5.2]. -/
private lemma classHSymm_continuous_sign_mul {c : ℝ} {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (h0 : ∀ x : ℝ × ℝ, x.1 = c → g x = 0) : Continuous fun x => Real.sign (x.1 - c) * g x := by
  have e : (fun x : ℝ × ℝ => Real.sign (x.1 - c) * g x) =
      fun x => if c ≤ x.1 then g x else -g x := by
    funext x
    rcases lt_trichotomy x.1 c with hx | hx | hx
    · simp only [Real.sign_of_neg (sub_neg.2 hx), not_le.2 hx, ite_false, neg_one_mul]
    · simp only [h0 x hx, mul_zero, neg_zero, ite_self]
    · simp only [Real.sign_of_pos (sub_pos.2 hx), hx.le, ite_true, one_mul]
  rw [e]
  exact hg.if_le hg.neg continuous_const continuous_fst fun x hx => by simp [h0 x hx.symm]

/-- The derivative of the smoothing `√(s² + ε²) - ε` of the absolute value, for the polarization of
§6.2 [ext:5.2]. -/
private lemma classHSymm_hasDerivAt_smooth {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (fun t : ℝ => √(t ^ 2 + ε ^ 2) - ε) (s / √(s ^ 2 + ε ^ 2)) s := by
  have h0 : s ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h := (((hasDerivAt_pow 2 s).add_const (ε ^ 2)).sqrt h0).sub_const ε
  refine h.congr_deriv ?_
  rw [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one, mul_div_mul_left _ _ two_ne_zero]

/-- The smoothed polarization `sgn(x₁ - c) (√(d² + ε²) - ε)` of a function that vanishes on the line
`x₁ = c` is in `H`, with the gradient given by the chain rule, §6.2 [ext:5.2]. -/
private lemma classHSymm_memH_smooth {d : ℝ × ℝ → ℝ} {c : ℝ} (h : ContDiff ℝ 1 d) (h0 : MemLp d 2)
    (h1 : MemLp (pd (1, 0) d) 2) (h2 : MemLp (pd (0, 1) d) 2)
    (hline : ∀ x : ℝ × ℝ, x.1 = c → d x = 0) {ε : ℝ} (hε : 0 < ε) :
    MemH (fun x => Real.sign (x.1 - c) * (√(d x ^ 2 + ε ^ 2) - ε))
      (fun x => Real.sign (x.1 - c) * (d x / √(d x ^ 2 + ε ^ 2) * pd (1, 0) d x))
      (fun x => Real.sign (x.1 - c) * (d x / √(d x ^ 2 + ε ^ 2) * pd (0, 1) d x)) := by
  set u : ℝ × ℝ → ℝ := fun x => √(d x ^ 2 + ε ^ 2) - ε with hu
  set D : ℝ × ℝ → ℝ := fun x => d x / √(d x ^ 2 + ε ^ 2) with hD
  set w : ℝ × ℝ → ℝ := fun x => Real.sign (x.1 - c) * u x with hw
  have hsgn : ∀ r : ℝ, ‖Real.sign r‖ ≤ 1 := fun r => by
    rcases Real.sign_apply_eq r with e | e | e <;> simp [e]
  have hpos : ∀ x, 0 < √(d x ^ 2 + ε ^ 2) := fun x => Real.sqrt_pos.2 (by positivity)
  have huD : ∀ x, HasFDerivAt u (D x • fderiv ℝ d x) x := fun x =>
    (classHSymm_hasDerivAt_smooth hε (d x)).comp_hasFDerivAt x
      ((h.differentiable one_ne_zero).differentiableAt.hasFDerivAt)
  have hu0 : ∀ x, d x = 0 → u x = 0 := fun x hx => by
    simp [hu, hx, Real.sqrt_sq hε.le]
  have hD0 : ∀ x, d x = 0 → D x = 0 := fun x hx => by simp [hD, hx]
  have hwD : ∀ x, HasFDerivAt w (Real.sign (x.1 - c) • (D x • fderiv ℝ d x)) x := by
    intro x
    rcases lt_trichotomy x.1 c with hx | hx | hx
    · have e : w =ᶠ[𝓝 x] fun y => Real.sign (x.1 - c) * u y := by
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hx] with y hy
        simp only [hw, Real.sign_of_neg (sub_neg.2 hx), Real.sign_of_neg (sub_neg.2 hy)]
      exact ((huD x).const_mul _).congr_of_eventuallyEq e
    · have hux : HasFDerivAt u (0 : ℝ × ℝ →L[ℝ] ℝ) x := by
        have := huD x
        rwa [hD0 x (hline x hx), zero_smul] at this
      have hs0 : Real.sign (x.1 - c) = 0 := by rw [hx, sub_self, Real.sign_zero]
      rw [hs0, zero_smul]
      rw [hasFDerivAt_iff_isLittleO] at hux ⊢
      refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)).trans_isLittleO hux
      simp only [hw, hs0, zero_mul, sub_zero, hu0 x (hline x hx),
        zero_apply, one_mul]
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hsgn _)
    · have e : w =ᶠ[𝓝 x] fun y => Real.sign (x.1 - c) * u y := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hx] with y hy
        simp only [hw, Real.sign_of_pos (sub_pos.2 hx), Real.sign_of_pos (sub_pos.2 hy)]
      exact ((huD x).const_mul _).congr_of_eventuallyEq e
  have hDc : Continuous D :=
    h.continuous.div ((h.continuous.pow 2).add continuous_const).sqrt fun x => (hpos x).ne'
  have hwc : ContDiff ℝ 1 w := by
    refine contDiff_one_iff_hasFDerivAt.2
      ⟨fun x => (Real.sign (x.1 - c) * D x) • fderiv ℝ d x, ?_, fun x => ?_⟩
    · exact (classHSymm_continuous_sign_mul hDc fun x hx => hD0 x (hline x hx)).smul
        (h.continuous_fderiv one_ne_zero)
    · simpa only [mul_smul] using hwD x
  have hpd : ∀ e : ℝ × ℝ,
      pd e w = fun x => Real.sign (x.1 - c) * (D x * pd e d x) := by
    intro e
    funext x
    simp only [pd]
    rw [(hwD x).fderiv]
    simp only [smul_apply, smul_eq_mul]
  have hwm : ∀ x, ‖w x‖ ≤ ‖d x‖ := fun x => by
    have a1 : ε ≤ √(d x ^ 2 + ε ^ 2) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    have a2 : √(d x ^ 2 + ε ^ 2) ≤ |d x| + ε := by
      refine Real.sqrt_le_iff.2 ⟨add_nonneg (abs_nonneg _) hε.le, ?_⟩
      nlinarith [sq_abs (d x), mul_nonneg (abs_nonneg (d x)) hε.le]
    simp only [hw, hu]
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hsgn _)).trans ?_
    rw [Real.norm_of_nonneg (sub_nonneg.2 a1), Real.norm_eq_abs]
    linarith
  have hDle : ∀ x, ‖D x‖ ≤ 1 := fun x => by
    simp only [hD]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos x)]
    exact div_le_one_of_le₀ (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)))
      (hpos x).le
  have hmem : ∀ e : ℝ × ℝ, MemLp (pd e d) 2 → MemLp (pd e w) 2 := by
    intro e he
    have hm : AEStronglyMeasurable (pd e w) :=
      ((hwc.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
    refine he.of_le hm (Eventually.of_forall fun x => ?_)
    rw [hpd e]
    dsimp only
    rw [norm_mul, norm_mul]
    refine (mul_le_of_le_one_left (by positivity) (hsgn _)).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (hDle x)
  have hw0 : MemLp w 2 :=
    h0.of_le hwc.continuous.aestronglyMeasurable (Eventually.of_forall hwm)
  have key := memH_of_contDiff hwc hw0 (hmem _ h1) (hmem _ h2)
  rwa [hpd, hpd] at key

/-- The polarization of a function that is odd under a reflection is in `H`, §6.2 [ext:5.2]. -/
theorem memH_polarize {d : ℝ × ℝ → ℝ} {c : ℝ} (h : ContDiff ℝ 1 d) (h0 : MemLp d 2)
    (h1 : MemLp (pd (1, 0) d) 2) (h2 : MemLp (pd (0, 1) d) 2) (hodd : ∀ x, d (refl c x) = -d x) :
    MemH (fun x => Real.sign (x.1 - c) * |d x|)
      (fun x => Real.sign (x.1 - c) * (Real.sign (d x) * pd (1, 0) d x))
      (fun x => Real.sign (x.1 - c) * (Real.sign (d x) * pd (0, 1) d x)) := by
  have hline : ∀ x : ℝ × ℝ, x.1 = c → d x = 0 := fun x hx => by
    have e : refl c x = x := Prod.ext (by simp only [refl]; linarith) (by simp only [refl])
    have := hodd x
    rw [e] at this
    linarith
  let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hk := fun n => classHSymm_memH_smooth h h0 h1 h2 hline (hε n)
  have hsgn : ∀ r : ℝ, ‖Real.sign r‖ ≤ 1 := fun r => by
    rcases Real.sign_apply_eq r with e | e | e <;> simp [e]
  have hsq : ∀ s : ℝ, Tendsto (fun n => √(s ^ 2 + ε n ^ 2)) atTop (𝓝 |s|) := fun s => by
    have := ((hε0.pow 2).const_add (s ^ 2)).sqrt
    simpa [Real.sqrt_sq_eq_abs] using this
  have hsign : ∀ s : ℝ, Tendsto (fun n => s / √(s ^ 2 + ε n ^ 2)) atTop (𝓝 (Real.sign s)) := by
    intro s
    by_cases hs : s = 0
    · simp [hs, Real.sign_zero]
    have e : s / |s| = Real.sign s := by
      rcases lt_or_gt_of_ne hs with hn | hp
      · rw [abs_of_neg hn, Real.sign_of_neg hn, div_neg, div_self hs]
      · rw [abs_of_pos hp, Real.sign_of_pos hp, div_self hs]
    rw [← e]
    exact tendsto_const_nhds.div (hsq s) (abs_ne_zero.2 hs)
  have g0 := classHSymm_tendsto_of_dominated (g := fun x => Real.sign (x.1 - c) * |d x|)
    (fun n => (hk n).1.aestronglyMeasurable) h0
    (fun n x => by
      have a1 : ε n ≤ √(d x ^ 2 + ε n ^ 2) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
      have a2 : √(d x ^ 2 + ε n ^ 2) ≤ |d x| + ε n := by
        refine Real.sqrt_le_iff.2 ⟨add_nonneg (abs_nonneg _) (hε n).le, ?_⟩
        nlinarith [sq_abs (d x), mul_nonneg (abs_nonneg (d x)) (hε n).le]
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hsgn _)).trans ?_
      rw [Real.norm_of_nonneg (sub_nonneg.2 a1), Real.norm_eq_abs]
      linarith)
    (fun x => by
      have := ((hsq (d x)).sub hε0).const_mul (Real.sign (x.1 - c))
      rwa [sub_zero] at this)
  have grad : ∀ e : ℝ × ℝ, MemLp (pd e d) 2 →
      (∀ n, MemLp (fun x => Real.sign (x.1 - c) * (d x / √(d x ^ 2 + ε n ^ 2) * pd e d x)) 2) →
      MemLp (fun x => Real.sign (x.1 - c) * (Real.sign (d x) * pd e d x)) 2 ∧
        Tendsto (fun n => eLpNorm
          ((fun x => Real.sign (x.1 - c) * (d x / √(d x ^ 2 + ε n ^ 2) * pd e d x)) -
            fun x => Real.sign (x.1 - c) * (Real.sign (d x) * pd e d x)) 2) atTop (𝓝 0) := by
    intro e he hm
    refine classHSymm_tendsto_of_dominated (fun n => (hm n).aestronglyMeasurable) he
      (fun n x => ?_) (fun x => ((hsign (d x)).mul_const _).const_mul _)
    have hD : ‖d x / √(d x ^ 2 + ε n ^ 2)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_one_of_le₀ (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
        (Real.sqrt_nonneg _)
    rw [norm_mul, norm_mul]
    refine (mul_le_of_le_one_left (by positivity) (hsgn _)).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) hD
  have g1 := grad (1, 0) h1 fun n => (hk n).2.1
  have g2 := grad (0, 1) h2 fun n => (hk n).2.2.1
  exact classHSymm_memH_of_tendsto g0.1 g1.1 g2.1 hk g0.2 g1.2 g2.2

end AndersonEdge
