module

public import AndersonEdge.Invert.Radius
public import AndersonEdge.Scaling.Density
public import AndersonEdge.Support.Average
public import AndersonEdge.Support.Fixed

/-!
# Full support of the limiting law of the radius

(71.1) [disp:support:1]: for every real `v` the limiting law of the radius charges every interval
`(r₁, r₂)` with `0 < r₁ < r₂`, hence every nonempty open set, §71 [support].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The test of §71.4 [ss:support:4]: the product of two linear ramps at `r₁` and `r₂`. -/
def midTest (r₁ r₂ α : ℝ) (F : Curve) : ℝ :=
  max 0 (min 1 ((1 / 2 - α - F.fn r₁) / α)) * max 0 (min 1 ((F.fn r₂ - 1 / 2 - α) / α))

/-! ### The test -/

/-- The truncation to `[0, 1]` does not increase distances. -/
private lemma main_clip_dist (x y : ℝ) : |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

/-- The values of two curves differ by at most their distance. -/
private lemma main_fn_dist (F G : Curve) (t : ℝ) : |F.fn t - G.fn t| ≤ dist F G := by
  rw [← Real.dist_eq, Subtype.dist_eq]
  exact ContinuousMap.dist_apply_le_dist (f := F.val) (g := G.val) (ENNReal.ofReal t)

/-- A ramp takes values in `[0, 1]`. -/
private lemma main_clip_mem (x : ℝ) : 0 ≤ max 0 (min 1 x) ∧ max 0 (min 1 x) ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- A ramp is positive only where its argument is positive. -/
private lemma main_clip_pos {x : ℝ} (hx : 0 < max 0 (min 1 x)) : 0 < x := by
  by_contra hc
  exact hx.ne' (max_eq_left ((min_le_right _ _).trans (not_lt.1 hc)))

/-- A ramp of slope `1 / α` in the value of the curve at `t` has the Lipschitz constant `1 / α`. -/
private lemma main_ramp_dist {α : ℝ} (hα : 0 < α) {a b : ℝ} {F G : Curve} {t : ℝ}
    (hab : |a - b| = |F.fn t - G.fn t|) :
    |max 0 (min 1 (a / α)) - max 0 (min 1 (b / α))| ≤ dist F G / α := by
  refine (main_clip_dist _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hα, hab]
  exact div_le_div_of_nonneg_right (main_fn_dist F G t) hα.le

/-- The test takes values in `[0, 1]`, is Lipschitz, is one when both inequalities hold with margin
`2 α`, and where it is positive the curve first reaches `1/2` strictly between `r₁` and `r₂`,
§71.4 [ss:support:4]. -/
theorem midTest_spec {r₁ r₂ α : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) (hα : 0 < α) (hα' : α ≤ 1) :
    (∀ F, 0 ≤ midTest r₁ r₂ α F ∧ midTest r₁ r₂ α F ≤ 1) ∧
      IsBLTest (fun F => α / 2 * midTest r₁ r₂ α F) ∧
      (∀ F : Curve, F.fn r₁ ≤ 1 / 2 - 2 * α → 1 / 2 + 2 * α ≤ F.fn r₂ → midTest r₁ r₂ α F = 1) ∧
        ∀ F : Curve, 0 < midTest r₁ r₂ α F → r₁ < F.hit ∧ F.hit < r₂ := by
  have hb : ∀ F, 0 ≤ midTest r₁ r₂ α F ∧ midTest r₁ r₂ α F ≤ 1 := fun F =>
    ⟨mul_nonneg (main_clip_mem _).1 (main_clip_mem _).1,
      (mul_le_of_le_one_right (main_clip_mem _).1 (main_clip_mem _).2).trans (main_clip_mem _).2⟩
  refine ⟨hb, ⟨fun F => ?_, ?_⟩, fun F f1 f2 => ?_, fun F hF => ?_⟩
  · obtain ⟨a, b⟩ := hb F
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · refine LipschitzWith.of_dist_le_mul fun F G => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    unfold midTest
    have d1 := main_ramp_dist hα (a := 1 / 2 - α - F.fn r₁) (b := 1 / 2 - α - G.fn r₁) (F := F)
      (G := G) (t := r₁) (by rw [sub_sub_sub_cancel_left, abs_sub_comm])
    have d2 := main_ramp_dist hα (a := F.fn r₂ - 1 / 2 - α) (b := G.fn r₂ - 1 / 2 - α) (F := F)
      (G := G) (t := r₂) (by rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right])
    have q0 := main_clip_mem ((F.fn r₂ - 1 / 2 - α) / α)
    have p0 := main_clip_mem ((1 / 2 - α - G.fn r₁) / α)
    set p := max 0 (min 1 ((1 / 2 - α - F.fn r₁) / α))
    set p' := max 0 (min 1 ((1 / 2 - α - G.fn r₁) / α))
    set q := max 0 (min 1 ((F.fn r₂ - 1 / 2 - α) / α))
    set q' := max 0 (min 1 ((G.fn r₂ - 1 / 2 - α) / α))
    have : |p * q - p' * q'| ≤ dist F G / α + dist F G / α := by
      rw [show p * q - p' * q' = (p - p') * q + p' * (q - q') by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg q0.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) q0.2).trans d1
      · rw [abs_mul, abs_of_nonneg p0.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) p0.2).trans d2
    calc _ ≤ α / 2 * (dist F G / α + dist F G / α) := by gcongr
      _ = dist F G := by
        field_simp
        ring
  · have a1 : 1 ≤ (1 / 2 - α - F.fn r₁) / α := by
      rw [le_div_iff₀ hα]
      linarith
    have a2 : 1 ≤ (F.fn r₂ - 1 / 2 - α) / α := by
      rw [le_div_iff₀ hα]
      linarith
    unfold midTest
    rw [min_eq_left a1, min_eq_left a2, max_eq_right zero_le_one, one_mul]
  · unfold midTest at hF
    have k1 := (div_pos_iff_of_pos_right hα).1
      (main_clip_pos (pos_of_mul_pos_left hF (main_clip_mem _).1))
    have k2 := (div_pos_iff_of_pos_right hα).1
      (main_clip_pos (pos_of_mul_pos_right hF (main_clip_mem _).1))
    constructor
    · by_contra hc
      have := (curve_hit_le_iff F h₁.le).1 (not_lt.1 hc)
      linarith
    · refine lt_of_le_of_ne ((curve_hit_le_iff F (h₁.trans h₂).le).2 (by linarith)) fun hc => ?_
      have := (curve_hit_spec F).2
      rw [hc] at this
      linarith

/-- The test is a Borel function of the curve. -/
private lemma main_midTest_measurable {r₁ r₂ α : ℝ} (hα : 0 < α)
    (H : IsBLTest fun F => α / 2 * midTest r₁ r₂ α F) : Measurable (midTest r₁ r₂ α) := by
  have e : midTest r₁ r₂ α = fun F => (α / 2)⁻¹ * (α / 2 * midTest r₁ r₂ α F) := by
    funext F
    rw [inv_mul_cancel_left₀ (by positivity)]
  rw [e]
  exact H.lip.continuous.measurable.const_mul (α / 2)⁻¹

/-! ### The size of the error -/

/-- The growth used for the accuracy: `e^x` dominates `a x⁴ + b x + d` for large `x`. -/
private lemma main_exp_dominates (a b d : ℝ) :
    ∃ x₀ : ℝ, ∀ x, x₀ ≤ x → a * x ^ 4 + b * x + d ≤ Real.exp x := by
  have h4 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).const_mul a
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul b
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul d
  have h := (h4.add h1).add h0
  simp only [mul_zero, add_zero] at h
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (h.eventually (eventually_le_nhds one_pos))
  refine ⟨x₀, fun x hx => ?_⟩
  have := mul_le_mul_of_nonneg_right (hx₀ x hx) (Real.exp_pos x).le
  have e : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc a * x ^ 4 + b * x + d = (a * x ^ 4 + b * x + d) * (Real.exp (-x) * Real.exp x) := by
        rw [e, mul_one]
    _ = (a * (x ^ 4 * Real.exp (-x)) + b * (x ^ 1 * Real.exp (-x)) +
          d * (x ^ 0 * Real.exp (-x))) * Real.exp x := by ring
    _ ≤ _ := by rwa [one_mul] at this

/-- The accuracy `e^{-√R}` is smaller than every `R^{-k} e^{-C (log R)⁴}`. -/
theorem exp_sqrt_small {c C C' : ℝ} (hc : 0 < c) (k : ℕ) : ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
    C' * Real.exp (-Real.sqrt R) ≤ c / R ^ k * Real.exp (-(C * Real.log R ^ 4)) := by
  obtain ⟨x₀, hx₀⟩ := main_exp_dominates (|C| * 16) (2 * k) |Real.log ((|C'| + 1) / c)|
  refine ⟨Real.exp (2 * max x₀ 0), Real.one_le_exp (by positivity), fun R hR => ?_⟩
  have hR0 : 0 < R := (Real.exp_pos _).trans_le hR
  obtain ⟨x, hL⟩ : ∃ x, Real.log R = 2 * x := ⟨Real.log R / 2, by ring⟩
  have hxl : max x₀ 0 ≤ x := by
    have := (Real.le_log_iff_exp_le hR0).2 hR
    linarith
  have hx0 : 0 ≤ x := (le_max_right _ _).trans hxl
  have hRe : R = Real.exp x * Real.exp x := by
    rw [← Real.exp_add, ← two_mul, ← hL, Real.exp_log hR0]
  have hs : Real.sqrt R = Real.exp x := by
    rw [hRe, Real.sqrt_mul_self (Real.exp_pos x).le]
  have hk := hx₀ x ((le_max_left _ _).trans hxl)
  have hC : C * Real.log R ^ 4 ≤ |C| * 16 * x ^ 4 := by
    rw [hL]
    calc C * (2 * x) ^ 4 = C * (16 * x ^ 4) := by ring
      _ ≤ |C| * (16 * x ^ 4) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ = _ := by ring
  have hRk : R ^ k = Real.exp (2 * k * x) := by
    rw [hRe, ← Real.exp_add, ← Real.exp_natCast_mul]
    ring_nf
  have hq : 0 < (|C'| + 1) / c := by positivity
  rw [hs, hRk]
  calc C' * Real.exp (-Real.exp x) ≤ (|C'| + 1) * Real.exp (-Real.exp x) := by
        gcongr
        linarith [le_abs_self C']
    _ = c * (Real.exp (Real.log ((|C'| + 1) / c)) * Real.exp (-Real.exp x)) := by
        rw [Real.exp_log hq]
        field_simp
    _ ≤ c * Real.exp (-(2 * k * x) + -(C * Real.log R ^ 4)) := by
        rw [← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc.le
        linarith [le_abs_self (Real.log ((|C'| + 1) / c))]
    _ = _ := by
        rw [Real.exp_add, Real.exp_neg (2 * k * x)]
        ring

/-! ### The lower bound at one side -/

/-- The coordinate of the energy with coordinate `u` is `u`. -/
private lemma main_coord_energy {h : ℝ} (hh : 0 < h) (u : ℝ) :
    branchCoord 1 h (branchEnergy 1 h u) = u := by
  unfold branchCoord branchEnergy invDisorder
  field_simp
  ring

/-- The density of the scalar at an energy within `3 (log R) / R`: with `L = log R` and
`R ≤ s ≤ 2 R` it is at least a multiple of `R e^{-18 L²}`. -/
private lemma main_gauss_low {s x L R : ℝ} (hR : 0 < R) (h1 : R ≤ s) (h2 : s ≤ 2 * R)
    (hx : |x| ≤ 3 * L / R) : (Real.sqrt (2 * Real.pi))⁻¹ * R * Real.exp (-(18 * L ^ 2)) ≤
      s * ProbabilityTheory.gaussianPDFReal 0 1 (s * x) := by
  have hs0 : 0 < s := hR.trans_le h1
  have hL : |s * x| ≤ 6 * L := by
    rw [abs_mul, abs_of_pos hs0]
    calc s * |x| ≤ 2 * R * (3 * L / R) := by gcongr
      _ = 6 * L := by
        field_simp
        ring
  have h3 : (s * x) ^ 2 ≤ 36 * L ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (s * x)]
  have e : ProbabilityTheory.gaussianPDFReal 0 1 (s * x) = (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(s * x) ^ 2 / 2) := by simp [ProbabilityTheory.gaussianPDFReal]
  rw [e]
  have h4 : -(18 * L ^ 2) ≤ -(s * x) ^ 2 / 2 := by linarith
  calc _ = R * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(18 * L ^ 2))) := by ring
    _ ≤ s * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s * x) ^ 2 / 2)) := by gcongr

/-- The lower bound for the kernel, §71.4 [ss:support:4]: the scalar is restored by
(69.4) [disp:limit:4]. -/
theorem kernel_lower (v : ℝ) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) :
    ∃ α c C R₀ : ℝ, 0 < α ∧ α < 1 / 8 ∧ 0 < c ∧ 0 < C ∧ 20 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ (l : ℕ) [NeZero l],
        R ≤ l * h → l * h ≤ 2 * R → c / R ^ 3 * Real.exp (-(C * Real.log R ^ 4)) ≤
          ∫ F, midTest r₁ r₂ α F ∂curveKernel 1 h l v := by
  obtain ⟨α, c, C, R₀, hα, hα8, hc, hC, hR₀, H⟩ := centred_prob v h₁ h₂
  obtain ⟨t1, t2, t3, -⟩ := midTest_spec h₁ h₂ hα (by linarith)
  set κ := (Real.sqrt (2 * Real.pi))⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨α, κ * c / 4, C + 18, R₀, hα, hα8, by positivity, by positivity, hR₀, fun R hR => ?_⟩
  obtain ⟨h₀, hh₀, hh₀1, H⟩ := H R hR
  refine ⟨h₀, hh₀, hh₀1, fun h hh hhh l _ hl1 hl2 => ?_⟩
  have hP := H h hh hhh l hl1 hl2
  have hR0 : 0 < R := by linarith
  set L := Real.log R with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hR0]
    linarith [Real.exp_one_lt_d9]
  have hmeas := main_midTest_measurable hα t2
  have hs0 : (0 : ℝ) < l * h := hR0.trans_le hl1
  set G : Curve → ℝ≥0∞ := fun F => ENNReal.ofReal (midTest r₁ r₂ α F) with hG
  have hGm : Measurable G := hmeas.ennreal_ofReal
  have := (curveKernel_spec (l := l) 1 hh v).1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun F => (t1 F).1)
    hmeas.aestronglyMeasurable]
  have hfin : ∫⁻ F, G F ∂curveKernel 1 h l v ≠ ⊤ := by
    refine ((lintegral_mono fun F => (ENNReal.ofReal_le_ofReal (t1 F).2)).trans_lt ?_).ne
    simp [measure_lt_top]
  rw [← ENNReal.ofReal_le_iff_le_toReal hfin, (curveKernel_spec (l := l) 1 hh v).2 G hGm, kernelNu]
  set f : (Site l → ℝ) → ℝ≥0∞ := fun ω => torusSum (invDisorder h) Set.univ (fun e ψ =>
    ENNReal.ofReal (l * h * ProbabilityTheory.gaussianPDFReal 0 1 (l * h *
      (v - branchCoord 1 h e))) * G (torusCurve h ψ)) (centreOn Finset.univ ω) with hf
  have hbc : Measurable (branchCoord 1 h) := by
    unfold branchCoord
    fun_prop
  have hfm : AEMeasurable f (noiseLaw l) := by
    refine (aemeasurable_torusSum_field (l := l) (M := invDisorder h)
      (by unfold invDisorder; positivity) MeasurableSet.univ
      (g := fun _ e ψ => ENNReal.ofReal (l * h * ProbabilityTheory.gaussianPDFReal 0 1 (l * h *
        (v - branchCoord 1 h e))) * G (torusCurve h ψ)) ?_ ?_).2
    · refine Measurable.mul ?_
        (hGm.comp ((measurable_torusCurve hh).comp (measurable_snd.comp measurable_snd)))
      refine Measurable.ennreal_ofReal (Measurable.const_mul ?_ _)
      exact (ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp (((hbc.comp
        (measurable_fst.comp measurable_snd)).const_sub v).const_mul _)
    · intro U e ψ z hz
      have hcurve : torusCurve h (z • ψ) = torusCurve h ψ := torusCurve_congr h fun x => by
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, hz, one_mul]
      simp only [hcurve]
  set q := ENNReal.ofReal (κ * R * Real.exp (-(18 * L ^ 2))) with hq
  -- on the centred event one term of the sum is at least `q`
  have hev : {V : Site l → ℝ | CentredGood h (3 * L / R) v r₁ r₂ (2 * α)
      (centreOn Finset.univ V)} ⊆ {V | q ≤ f V} := by
    rintro V ⟨u, g, hu, hg, he, a1, a2⟩
    have hst : TorusState (invDisorder h) (centreOn Finset.univ V) (branchEnergy 1 h u) g := by
      have := (torusState_iff (Or.inl rfl) hh (centreOn Finset.univ V) u g).2 ⟨he, hg⟩
      rwa [one_smul] at this
    refine le_trans ?_ (le_tsum (α := ℝ≥0∞) _ (branchEnergy 1 h u))
    refine le_trans ?_ (le_iSup₂_of_le g ⟨Set.mem_univ _, hst⟩ le_rfl)
    simp only [hG]
    rw [main_coord_energy hh, t3 _ a1 a2, ENNReal.ofReal_one, mul_one]
    exact ENNReal.ofReal_le_ofReal (main_gauss_low hR0 hl1 hl2 (by rwa [abs_sub_comm] at hu))
  have h1 := mul_meas_ge_le_lintegral₀ hfm q
  have h2 : q * ENNReal.ofReal (c / R ^ 2 * Real.exp (-(C * L ^ 4))) ≤ ∫⁻ ω, f ω ∂noiseLaw l :=
    (mul_le_mul_right (hP.trans (measure_mono hev)) q).trans h1
  refine le_trans ?_ (mul_le_mul_right h2 _)
  rw [hq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : Real.exp (-((C + 18) * L ^ 4)) ≤
      Real.exp (-(18 * L ^ 2)) * Real.exp (-(C * L ^ 4)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_nonneg (sq_nonneg L) (by nlinarith : 0 ≤ L ^ 2 - 1)]
  have e2 : (4 * R ^ 2)⁻¹ ≤ ((l * h : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  calc κ * c / 4 / R ^ 3 * Real.exp (-((C + 18) * L ^ 4)) ≤
      κ * c / 4 / R ^ 3 * (Real.exp (-(18 * L ^ 2)) * Real.exp (-(C * L ^ 4))) := by gcongr
    _ = (4 * R ^ 2)⁻¹ * (κ * R * Real.exp (-(18 * L ^ 2)) *
        (c / R ^ 2 * Real.exp (-(C * L ^ 4)))) := by field_simp
    _ ≤ _ := by gcongr

/-! ### The limiting law -/

/-- A side of the torus with scaled length between `R` and `2 R`. -/
private lemma main_side {h R : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hR : 1 ≤ R) :
    ∃ l : ℕ, 0 < l ∧ R ≤ l * h ∧ l * h ≤ 2 * R := by
  have h0 : 0 < R / h := by positivity
  refine ⟨⌈R / h⌉₊, Nat.ceil_pos.2 h0, (div_le_iff₀ hh).1 (Nat.le_ceil _), ?_⟩
  calc (⌈R / h⌉₊ : ℝ) * h ≤ (R / h + 1) * h := by
        gcongr
        exact (Nat.ceil_lt_add_one h0.le).le
    _ = R + h := by field_simp
    _ ≤ 2 * R := by linarith

/-- The test has a positive mean under the limit measure: `R` is fixed first, then the number of
doublings, then the mesh, §71.4 [ss:support:4]. -/
private lemma main_mean_pos (hL : LastTest) (hG : GrowTest) (v : ℝ) {r₁ r₂ : ℝ} (h₁ : 0 < r₁)
    (h₂ : r₁ < r₂) : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < ∫ F, midTest r₁ r₂ α F ∂limitLaw v := by
  obtain ⟨α, c, C, R₁, hα, hα8, hc, hC, hR₁, K⟩ := kernel_lower v h₁ h₂
  obtain ⟨C₁, h₃, s₀, hC₁, hh₃, hs₀, F⟩ := fixed_double hL hG v
  obtain ⟨-, t2, -, -⟩ := midTest_spec h₁ h₂ hα (by linarith)
  obtain ⟨R₂, hR₂, E⟩ := exp_sqrt_small (C := C) (C' := 4 * (2 / α * C₁)) hc 3
  obtain ⟨C₂, hC₂, L⟩ := limitLaw_rate hL hG
  obtain ⟨A, C₃, hA, hC₃, L⟩ := L 0 1
  refine ⟨α, hα, by linarith, ?_⟩
  set R := max (max R₁ R₂) (max s₀ (Real.exp (C₂ * (1 + |v|)))) with hRdef
  have g1 : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have g2 : R₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have g3 : s₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have g4 : Real.exp (C₂ * (1 + |v|)) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR0 : 0 < R := by linarith
  obtain ⟨h₄, hh₄, hh₄1, K⟩ := K R g1
  set Θ := c / R ^ 3 * Real.exp (-(C * Real.log R ^ 4)) with hΘ
  have hΘ0 : 0 < Θ := by positivity
  -- the number of doublings
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 4 * (2 / α * C₃) / (R * Θ) < 2 ^ k := pow_unbounded_of_one_lt _
    (by norm_num)
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  set h := min (min h₃ h₄) ((2 ^ k * R) ^ (-A)) with hh
  have hh0 : 0 < h := by positivity
  have i1 : h ≤ h₃ := (min_le_left _ _).trans (min_le_left _ _)
  have i2 : h ≤ h₄ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨l, hl, l1, l2⟩ := main_side hh0 (i2.trans hh₄1) (by linarith : 1 ≤ R)
  have : NeZero l := ⟨hl.ne'⟩
  have : NeZero (2 ^ k * l) := ⟨by positivity⟩
  have a1 := K h hh0 i2 l l1 l2
  have a2 := F h hh0 i1 l k (g3.trans l1) 1 (Or.inl rfl) _ t2
  have a3 := L (2 ^ k * R) v h
    (g4.trans (le_mul_of_one_le_left hR0.le (one_le_pow₀ (by norm_num))))
    hh0 (min_le_right _ _) 1 (Or.inl rfl) (2 ^ k * l) (by push_cast; rw [mul_assoc]; gcongr) _ t2
  simp only [iteratedDeriv_zero, curveMean, limitMean] at a3
  simp only [integral_const_mul] at a2 a3
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < α / 2)] at a2 a3
  have hmono : Real.exp (-Real.sqrt (l * h)) ≤ Real.exp (-Real.sqrt R) :=
    Real.exp_le_exp.2 (neg_le_neg (Real.sqrt_le_sqrt l1))
  have b1 := E R g2
  have b2 : |∫ F, midTest r₁ r₂ α F ∂curveKernel 1 h l v -
      ∫ F, midTest r₁ r₂ α F ∂curveKernel 1 h (2 ^ k * l) v| ≤ Θ / 4 := by
    have := a2.trans (mul_le_mul_of_nonneg_left hmono hC₁.le)
    rw [← le_div_iff₀' (by positivity)] at this
    refine this.trans ?_
    calc C₁ * Real.exp (-Real.sqrt R) / (α / 2) =
        (4 * (2 / α * C₁) * Real.exp (-Real.sqrt R)) / 4 := by field_simp
      _ ≤ Θ / 4 := by gcongr
  have b3 : |∫ F, midTest r₁ r₂ α F ∂curveKernel 1 h (2 ^ k * l) v -
      ∫ F, midTest r₁ r₂ α F ∂limitLaw v| ≤ Θ / 4 := by
    rw [← le_div_iff₀' (by positivity)] at a3
    refine a3.trans ?_
    rw [div_lt_iff₀ (by positivity)] at hk
    rw [Real.rpow_neg_one]
    have : C₃ * (2 ^ k * R)⁻¹ / (α / 2) = 4 * (2 / α * C₃) / (4 * (2 ^ k * R)) := by field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have := (abs_le.1 b2).2
  have := (abs_le.1 b3).2
  linarith

/-- (71.1) [disp:support:1]. -/
theorem radius_between (hL : LastTest) (hG : GrowTest) (v : ℝ) {r₁ r₂ : ℝ} (h₁ : 0 < r₁)
    (h₂ : r₁ < r₂) : 0 < (radiusLaw v : Measure (Set.Ioi (0 : ℝ))) {x | r₁ < x ∧ (x : ℝ) < r₂} := by
  obtain ⟨α, hα, hα1, pos⟩ := main_mean_pos hL hG v h₁ h₂
  obtain ⟨t1, -, -, t4⟩ := midTest_spec h₁ h₂ hα hα1
  have := (limitLaw_spec hL hG).1 v
  have hset : limitLaw v {F | r₁ < F.hit ∧ F.hit < r₂} ≠ 0 := by
    intro h0
    refine pos.ne' (integral_eq_zero_of_ae ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with F hF
    exact le_antisymm (not_lt.1 fun hh => hF (t4 F hh)) (t1 F).1
  have hm : MeasurableSet {x : ℝ | r₁ < x ∧ x < r₂} := measurableSet_Ioo
  have e := congrArg (fun μ : Measure ℝ => μ {x | r₁ < x ∧ x < r₂}) (radiusLaw_spec hL hG v)
  simp only [_root_.smul_apply, smul_eq_mul] at e
  rw [Measure.map_apply measurable_subtypeVal hm, Measure.map_apply measurable_curve_hit hm] at e
  refine pos_iff_ne_zero.2 fun h0 => mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) hset
    (e.symm.trans h0)

/-- The limiting law of the radius has full support in `(0, ∞)`, §71 [support]. -/
theorem radius_full_support (hL : LastTest) (hG : GrowTest) (v : ℝ) (V : Set (Set.Ioi (0 : ℝ)))
    (hV : IsOpen V) (hne : V.Nonempty) : 0 < (radiusLaw v : Measure (Set.Ioi (0 : ℝ))) V := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV x hx
  have hx0 : (0 : ℝ) < x := x.property
  refine lt_of_lt_of_le (radius_between hL hG v (r₁ := x) (r₂ := x + ε) hx0 (by linarith))
    (measure_mono ?_)
  rintro y ⟨h1, h2⟩
  refine hb ?_
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
  constructor <;> linarith

end AndersonEdge
