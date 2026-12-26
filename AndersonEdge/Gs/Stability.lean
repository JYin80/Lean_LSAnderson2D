module

public import AndersonEdge.Gs.Classification
public import AndersonEdge.Gs.Lemma14

/-!
# Stability of the optimizers and the half mass radius

Functions of nearly minimal action (5.3) [pt:action] are close to the orbit of the ground state, and
their half mass radius is close to that of the profile, §6.2 [ext:5.2].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- `m_f(t)` of §6.2 [ext:5.2]: the largest mass of `f` in a closed ball of radius `t`. -/
def massFun {𝕜 : Type*} [RCLike 𝕜] (f : ℝ × ℝ → 𝕜) (t : ℝ) : ℝ := ⨆ z : ℝ × ℝ, ∫ x in
    Metric.closedBall z t, ‖f x‖ ^ 2

/-! ### The mass function in `L²` -/

/-- Lebesgue measure on the plane is a Haar measure, as used for the translations of
§6.2 [ext:5.2]. -/
private lemma stability_isAddHaarMeasure : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] stability_isAddHaarMeasure

/-- The square of the `L²` norm of the class of `f`, for the mass function of §6.2 [ext:5.2]. -/
private lemma stability_norm_toLp_sq {E : Type*} [NormedAddCommGroup E] {μ : Measure (ℝ × ℝ)}
    {f : ℝ × ℝ → E} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat]
  simp only [Real.rpow_two]
  exact_mod_cast Real.rpow_inv_natCast_pow (n := 2)
    (integral_nonneg fun x => by positivity : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ) two_ne_zero

/-- On any set the mass of `f` exceeds that of `g` by at most `2‖f − g‖₂`, for normalized `f` and
`g`, §6.2 [ext:5.2]. -/
private lemma stability_set_le {𝕜 : Type*} [RCLike 𝕜] {f g : ℝ × ℝ → 𝕜} (hf : MemLp f 2)
    (hg : MemLp g 2) (h1 : cMass f = 1) (h2 : cMass g = 1) (B : Set (ℝ × ℝ)) :
    ∫ x in B, ‖f x‖ ^ 2 ≤
      (∫ x in B, ‖g x‖ ^ 2) + 2 * Real.sqrt (cMass fun x => f x - g x) := by
  have le : ∀ u : ℝ × ℝ → 𝕜, MemLp u 2 → ∫ x in B, ‖u x‖ ^ 2 ≤ cMass u := fun u hu =>
    setIntegral_le_integral (hu.integrable_norm_pow two_ne_zero)
      (Eventually.of_forall fun x => by positivity)
  have hd : MemLp (fun x => f x - g x) 2 := hf.sub hg
  set a := ‖(hf.restrict B).toLp f‖ with ha
  set b := ‖(hg.restrict B).toLp g‖ with hb
  set d := ‖(hd.restrict B).toLp (fun x => f x - g x)‖ with hd'
  have a2 : a ^ 2 = ∫ x in B, ‖f x‖ ^ 2 := stability_norm_toLp_sq _
  have b2 : b ^ 2 = ∫ x in B, ‖g x‖ ^ 2 := stability_norm_toLp_sq _
  have d2 : d ^ 2 = ∫ x in B, ‖f x - g x‖ ^ 2 := stability_norm_toLp_sq _
  have tri : a ≤ b + d := by
    have e : (hd.restrict B).toLp (fun x => f x - g x) =
        (hf.restrict B).toLp f - (hg.restrict B).toLp g :=
      MemLp.toLp_sub (hf.restrict B) (hg.restrict B)
    rw [ha, hb, hd', e]
    exact norm_le_norm_add_norm_sub' _ _
  have a0 : 0 ≤ a := norm_nonneg _
  have b0 : 0 ≤ b := norm_nonneg _
  have d0 : 0 ≤ d := norm_nonneg _
  have a1 : a ≤ 1 := by
    have := le f hf
    rw [h1, ← a2] at this
    exact (sq_le_one_iff₀ a0).1 this
  have b1 : b ≤ 1 := by
    have := le g hg
    rw [h2, ← b2] at this
    exact (sq_le_one_iff₀ b0).1 this
  have ds : d ≤ Real.sqrt (cMass fun x => f x - g x) :=
    Real.le_sqrt_of_sq_le (d2.le.trans (le _ hd))
  rw [← a2, ← b2]
  rcases le_total a b with h | h
  · have := pow_le_pow_left₀ a0 h 2
    linarith [Real.sqrt_nonneg (cMass fun x => f x - g x)]
  · have : (a - b) * (a + b) ≤ d * 2 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) d0
    nlinarith

/-- The masses of an `L²` function on the balls of one radius are bounded, so that the supremum of
§6.2 [ext:5.2] is a true supremum. -/
private lemma stability_bdd {𝕜 : Type*} [RCLike 𝕜] {f : ℝ × ℝ → 𝕜} (hf : MemLp f 2) (t : ℝ) :
    BddAbove (Set.range fun z : ℝ × ℝ => ∫ x in Metric.closedBall z t, ‖f x‖ ^ 2) :=
  ⟨cMass f, Set.forall_mem_range.2 fun _ =>
    setIntegral_le_integral (hf.integrable_norm_pow two_ne_zero)
      (Eventually.of_forall fun x => by positivity)⟩

/-- One side of the bound `|m_f(t) − m_g(t)| ≤ 2‖f − g‖₂` of §6.2 [ext:5.2]. -/
private lemma stability_massFun_le {𝕜 : Type*} [RCLike 𝕜] {f g : ℝ × ℝ → 𝕜} (hf : MemLp f 2)
    (hg : MemLp g 2) (h1 : cMass f = 1) (h2 : cMass g = 1) (t : ℝ) :
    massFun f t ≤ massFun g t + 2 * Real.sqrt (cMass fun x => f x - g x) :=
  ciSup_le fun z => (stability_set_le hf hg h1 h2 _).trans
    (add_le_add (le_ciSup (stability_bdd hg t) z) le_rfl)

/-- The mass function depends continuously on the function in `L²`, §6.2 [ext:5.2]. -/
theorem massFun_close {𝕜 : Type*} [RCLike 𝕜] {f g : ℝ × ℝ → 𝕜} (hf : MemLp f 2) (hg : MemLp g 2)
    (h1 : cMass f = 1)
    (h2 : cMass g = 1) (t : ℝ) :
    |massFun f t - massFun g t| ≤ 2 * Real.sqrt (cMass fun x => f x - g x) := by
  have a := stability_massFun_le hf hg h1 h2 t
  have b := stability_massFun_le hg hf h2 h1 t
  have e : (cMass fun x => g x - f x) = cMass fun x => f x - g x :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only [norm_sub_rev (g x)])
  rw [e] at b
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- `f` is within `ε` in `L²` of a translate and constant phase of `q`, §6.2 [ext:5.2]. -/
def NearOrbit (ε : ℝ) (q : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℂ) : Prop :=
  ∃ (z : ℝ × ℝ) (θ : ℂ), ‖θ‖ = 1 ∧ ∫⁻ x, ‖f x - θ * (q (x - z) : ℂ)‖ₑ ^ 2 ≤ ENNReal.ofReal (ε ^ 2)

/-! ### Stability -/

/-- The squared `L²` distance of `NearOrbit`, as a lower integral and as the mass of §6.2
[ext:5.2]. -/
private lemma stability_lintegral_eq {u : ℝ × ℝ → ℂ} (hu : MemLp u 2) :
    ∫⁻ x, ‖u x‖ₑ ^ 2 = ENNReal.ofReal (cMass u) := by
  rw [cMass, ofReal_integral_eq_lintegral_ofReal
    (by simpa using hu.integrable_norm_pow two_ne_zero) (ae_of_all _ fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Functions of nearly minimal action at `τ = 1` are close to the orbit of the profile,
§6.2 [ext:5.2]. -/
theorem stability {Q : ℝ × ℝ → ℝ} (h : IsGroundState Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ f f₁ f₂ : ℝ × ℝ → ℂ, MemH f f₁ f₂ → cMass f = 1 →
      cAction 1 f f₁ f₂ ≤ 2 / gnConst + η → NearOrbit ε (normProfile Q) f := by
  by_contra hcon
  push Not at hcon
  choose f f₁ f₂ hH hm hA hfar using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have κ0 := gnConst_pos
  set κ := gnConst
  have G0 : ∀ n, 0 ≤ cKin (f₁ n) (f₂ n) := fun n => integral_nonneg fun x => by positivity
  have F0 : ∀ n, 0 ≤ cQuart (f n) := fun n => integral_nonneg fun x => by positivity
  have FG : ∀ n, cQuart (f n) ≤ κ * cKin (f₁ n) (f₂ n) := fun n => by
    simpa [hm n] using (gn_memH (hH n)).2
  have A2 : ∀ n, 2 / κ ≤ cAction 1 (f n) (f₁ n) (f₂ n) := fun n => by
    simpa using action_ge (hH n) (hm n) one_pos
  have Fp : ∀ n, 0 < cQuart (f n) := fun n => by
    refine (F0 n).lt_of_ne fun e => ?_
    have := A2 n
    rw [cAction, ← e] at this
    simp only [mul_zero, div_zero] at this
    exact absurd this (not_le.2 (by positivity))
  have e0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have Alim : Tendsto (fun n => cAction 1 (f n) (f₁ n) (f₂ n)) atTop (𝓝 (2 / κ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add e0) A2 hA
  -- `(1 - G)² ≤ 2 κ δ G` with `δ` the excess of the action
  have key : ∀ n, (1 - cKin (f₁ n) (f₂ n)) ^ 2 ≤
      2 * κ * (1 / ((n : ℝ) + 1)) * cKin (f₁ n) (f₂ n) := fun n => by
    have a := hA n
    have d0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    rw [cAction, div_le_iff₀ (by linarith [Fp n])] at a
    have b : (2 / κ + 1 / ((n : ℝ) + 1)) * (2 * cQuart (f n)) ≤
        (2 / κ + 1 / ((n : ℝ) + 1)) * (2 * (κ * cKin (f₁ n) (f₂ n))) :=
      mul_le_mul_of_nonneg_left (by linarith [FG n]) (by positivity)
    have c : (2 / κ + 1 / ((n : ℝ) + 1)) * (2 * (κ * cKin (f₁ n) (f₂ n))) =
        4 * cKin (f₁ n) (f₂ n) + 2 * κ * (1 / ((n : ℝ) + 1)) * cKin (f₁ n) (f₂ n) := by
      field_simp
      ring
    nlinarith
  have Gb : ∀ n, cKin (f₁ n) (f₂ n) ≤ 2 + 2 * κ := fun n => by
    have a := key n
    have d1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have : 2 * κ * (1 / ((n : ℝ) + 1)) * cKin (f₁ n) (f₂ n) ≤ 2 * κ * cKin (f₁ n) (f₂ n) := by
      have := mul_le_mul_of_nonneg_left d1 (mul_nonneg (by positivity : 0 ≤ 2 * κ) (G0 n))
      nlinarith
    by_contra hc
    push Not at hc
    nlinarith [G0 n]
  have Glim : Tendsto (fun n => cKin (f₁ n) (f₂ n)) atTop (𝓝 1) := by
    have a : Tendsto (fun n => (1 - cKin (f₁ n) (f₂ n)) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => sq_nonneg _) (fun n => (key n).trans
        (mul_le_mul_of_nonneg_left (Gb n) (by positivity))) ?_
      simpa using (e0.const_mul (2 * κ)).mul_const (2 + 2 * κ)
    have b : Tendsto (fun n => |1 - cKin (f₁ n) (f₂ n)|) atTop (𝓝 0) := by
      simpa [Real.sqrt_sq_eq_abs] using a.sqrt
    have c := (tendsto_zero_iff_abs_tendsto_zero _).2 b
    simpa using c.const_sub 1
  have Flim : Tendsto (fun n => cQuart (f n)) atTop (𝓝 κ) := by
    have a : ∀ n, cQuart (f n) =
        (1 + cKin (f₁ n) (f₂ n)) ^ 2 / (2 * cAction 1 (f n) (f₁ n) (f₂ n)) := fun n => by
      have := (Fp n).ne'
      have g : (1 + cKin (f₁ n) (f₂ n)) ≠ 0 := by linarith [G0 n]
      rw [cAction]
      field_simp
    have b := ((Glim.const_add 1).pow 2).div (Alim.const_mul 2) (by positivity)
    rw [show ((1 : ℝ) + 1) ^ 2 / (2 * (2 / κ)) = κ by field_simp; norm_num] at b
    exact b.congr fun n => (a n).symm
  obtain ⟨k, y, g, g₁, g₂, -, og, conv, -⟩ := compactness hH hm Glim Flim
  obtain ⟨z, θ, hθ, eg⟩ := optimizer_orbit h og
  obtain ⟨n, hn⟩ := (conv.eventually_lt_const (show 0 < ε ^ 2 by positivity)).exists
  refine hfar (k n) ⟨z + y n, θ, hθ, ?_⟩
  have L : MemLp (fun x => f (k n) (x + y n) - g x) 2 :=
    (memH_translate (hH (k n)) (y n)).1.sub og.1.1
  have t : ∫⁻ x, ‖f (k n) x - θ * (normProfile Q (x - (z + y n)) : ℂ)‖ₑ ^ 2 =
      ∫⁻ x, ‖f (k n) (x + y n) - g x‖ₑ ^ 2 := by
    rw [← lintegral_add_right_eq_self _ (y n)]
    refine lintegral_congr_ae ?_
    filter_upwards [eg] with x hx
    rw [hx, add_sub_add_right_eq_sub]
  rw [t, stability_lintegral_eq L]
  exact ENNReal.ofReal_le_ofReal hn.le

/-! ### The mass function of the profile -/

/-- The normalized profile of a ground state is continuous, positive, tends to zero at infinity and
has mass one, as used for the mass function of §6.2 [ext:5.2]. -/
private lemma stability_profile {Q : ℝ × ℝ → ℝ} (h : IsGroundState Q) :
    Continuous (normProfile Q) ∧ (∀ x, 0 < normProfile Q x) ∧
      Tendsto (normProfile Q) (cocompact (ℝ × ℝ)) (𝓝 0) ∧ MemLp (normProfile Q) 2 ∧
      cMass (normProfile Q) = 1 := by
  obtain ⟨-, hQ, hH, hm, -, -⟩ := groundState_profile h
  have s0 : 0 < Real.sqrt (∫ y, Q y ^ 2) := by
    rw [hQ]
    exact Real.sqrt_pos.2 (div_pos two_pos gnConst_pos)
  refine ⟨h.1.continuous.div_const _, fun x => div_pos (h.2.1 x) s0, ?_, hH.1, hm⟩
  have := h.2.2.2.1.div_const (Real.sqrt (∫ y, Q y ^ 2))
  rwa [zero_div] at this

/-- For a real function the mass function of §6.2 [ext:5.2] integrates the square. -/
private lemma stability_massFun_sq (q : ℝ × ℝ → ℝ) (t : ℝ) :
    massFun q t = ⨆ z : ℝ × ℝ, ∫ x in Metric.closedBall z t, q x ^ 2 := by
  simp only [massFun, Real.norm_eq_abs, sq_abs]

/-- The mass function of §6.2 [ext:5.2] vanishes at radii that are not positive. -/
private lemma stability_massFun_nonpos {𝕜 : Type*} [RCLike 𝕜] (f : ℝ × ℝ → 𝕜) {t : ℝ}
    (ht : t ≤ 0) : massFun f t = 0 := by
  have e : ∀ z : ℝ × ℝ, ∫ x in Metric.closedBall z t, ‖f x‖ ^ 2 = 0 := fun z => by
    refine setIntegral_measure_zero _
      (measure_mono_null (Metric.closedBall_subset_closedBall ht) ?_)
    rw [Metric.closedBall_zero]
    exact measure_singleton z
  simp only [massFun, e, ciSup_const]

/-- The area of the square `z + [-t, t]²` of §6.2 [ext:5.2]. -/
private lemma stability_area (z : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (Metric.closedBall z t) = (2 * t) ^ 2 := by
  rw [← closedBall_prod_same, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_closedBall ht, Real.volume_real_closedBall ht, sq]

/-- Translation of the integral over a square, §6.2 [ext:5.2]. -/
private lemma stability_ball_sub (F : ℝ × ℝ → ℝ) (c z : ℝ × ℝ) (t : ℝ) :
    ∫ x in Metric.closedBall c t, F (x - z) = ∫ y in Metric.closedBall (c - z) t, F y := by
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet,
    ← integral_indicator Metric.isClosed_closedBall.measurableSet,
    ← integral_sub_right_eq_self ((Metric.closedBall (c - z) t).indicator F) z]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : x ∈ Metric.closedBall c t ↔ x - z ∈ Metric.closedBall (c - z) t := by
    rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_sub_right]
  dsimp only
  by_cases hx : x ∈ Metric.closedBall c t
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (e.1 hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt e.2 hx)]

/-- The masses of translated squares depend continuously on the centre, §6.2 [ext:5.2]. -/
private lemma stability_ball_continuous {q : ℝ × ℝ → ℝ} (hq : Continuous q) (t : ℝ) :
    Continuous fun z : ℝ × ℝ => ∫ x in Metric.closedBall z t, q x ^ 2 := by
  have e : (fun z : ℝ × ℝ => ∫ x in Metric.closedBall z t, q x ^ 2) =
      fun z => ∫ y in Metric.closedBall 0 t, q (y + z) ^ 2 := by
    funext z
    have := stability_ball_sub (fun y => q (y + z) ^ 2) z z t
    simpa only [sub_add_cancel, sub_self] using this
  rw [e]
  exact continuous_parametric_integral_of_continuous (by fun_prop) (isCompact_closedBall _ _)

/-- The square of a continuous positive function that tends to zero at infinity is bounded, as the
profile of §6.2 [ext:5.2]. -/
private lemma stability_sq_bounded {q : ℝ × ℝ → ℝ} (hq : Continuous q) (hpos : ∀ x, 0 < q x)
    (h0 : Tendsto q (cocompact (ℝ × ℝ)) (𝓝 0)) : ∃ B : ℝ, ∀ x, q x ^ 2 ≤ B := by
  have l : Tendsto (fun x => q x ^ 2) (cocompact (ℝ × ℝ)) (𝓝 0) := by simpa using h0.pow 2
  obtain ⟨y, hy⟩ := (hq.pow 2).exists_forall_ge' 0 (l.eventually_le_const (pow_pos (hpos 0) 2))
  exact ⟨_, hy⟩

/-- A square of positive side carries positive mass of the profile, §6.2 [ext:5.2]. -/
private lemma stability_ball_pos {q : ℝ × ℝ → ℝ} (hpos : ∀ x, 0 < q x)
    (hi : Integrable fun x => q x ^ 2) (z : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    0 < ∫ x in Metric.closedBall z t, q x ^ 2 := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg (q x))
    hi.integrableOn]
  have e : Function.support (fun x => q x ^ 2) = Set.univ :=
    Function.support_eq_univ fun x => (pow_pos (hpos x) 2).ne'
  rw [e, Set.univ_inter]
  exact Metric.measure_closedBall_pos volume z ht

/-- At a fixed positive radius the supremum of §6.2 [ext:5.2] is attained by the profile. -/
private lemma stability_ball_max {q : ℝ × ℝ → ℝ} (hq : Continuous q) (hpos : ∀ x, 0 < q x)
    (h0 : Tendsto q (cocompact (ℝ × ℝ)) (𝓝 0)) (hi : Integrable fun x => q x ^ 2) {t : ℝ}
    (ht : 0 < t) : ∃ z : ℝ × ℝ, ∀ z' : ℝ × ℝ,
      ∫ x in Metric.closedBall z' t, q x ^ 2 ≤ ∫ x in Metric.closedBall z t, q x ^ 2 := by
  refine (stability_ball_continuous hq t).exists_forall_ge' 0 ?_
  set m := ∫ x in Metric.closedBall (0 : ℝ × ℝ) t, q x ^ 2 with hm
  have m0 : 0 < m := stability_ball_pos hpos hi 0 ht
  have l : Tendsto (fun x => q x ^ 2) (cocompact (ℝ × ℝ)) (𝓝 0) := by simpa using h0.pow 2
  have a0 : (0 : ℝ) < (2 * t) ^ 2 := by positivity
  obtain ⟨K, hK, hsub⟩ := mem_cocompact.1 (l.eventually_le_const (div_pos m0 a0))
  filter_upwards [(hK.cthickening (r := t)).compl_mem_cocompact] with z hz
  have b : ∀ x ∈ Metric.closedBall z t, q x ^ 2 ≤ m / (2 * t) ^ 2 := fun x hx =>
    hsub fun hxK => hz (Metric.mem_cthickening_of_dist_le z x t K hxK
      (by rw [dist_comm]; exact Metric.mem_closedBall.1 hx))
  refine (setIntegral_mono_on hi.integrableOn
    (integrableOn_const (measure_closedBall_lt_top).ne)
    Metric.isClosed_closedBall.measurableSet b).trans_eq ?_
  rw [setIntegral_const, stability_area z ht.le, smul_eq_mul, mul_div_cancel₀ _ a0.ne']

/-- The mass function of the profile is strictly increasing, §6.2 [ext:5.2]. -/
private lemma stability_strictMono {q : ℝ × ℝ → ℝ} (hq : Continuous q) (hpos : ∀ x, 0 < q x)
    (h0 : Tendsto q (cocompact (ℝ × ℝ)) (𝓝 0)) (hi : Integrable fun x => q x ^ 2) :
    StrictMonoOn (massFun q) (Set.Ici 0) := by
  intro s hs t _ hst
  have t0 : 0 < t := lt_of_le_of_lt (Set.mem_Ici.1 hs) hst
  have bdd : BddAbove (Set.range fun z : ℝ × ℝ => ∫ x in Metric.closedBall z t, q x ^ 2) :=
    ⟨∫ x, q x ^ 2, Set.forall_mem_range.2 fun _ =>
      setIntegral_le_integral hi (ae_of_all _ fun x => sq_nonneg _)⟩
  rcases (Set.mem_Ici.1 hs).eq_or_lt with rfl | s0
  · rw [stability_massFun_nonpos q le_rfl, stability_massFun_sq]
    exact (stability_ball_pos hpos hi 0 t0).trans_le (le_ciSup bdd 0)
  obtain ⟨z, hz⟩ := stability_ball_max hq hpos h0 hi s0
  have lt : ∫ x in Metric.closedBall z s, q x ^ 2 < ∫ x in Metric.closedBall z t, q x ^ 2 := by
    have split := integral_inter_add_sdiff (s := Metric.closedBall z t)
      (t := Metric.closedBall z s) (f := fun x => q x ^ 2) (μ := volume)
      Metric.isClosed_closedBall.measurableSet hi.integrableOn
    rw [Set.inter_eq_right.2 (Metric.closedBall_subset_closedBall hst.le)] at split
    have pos : 0 < ∫ x in Metric.closedBall z t \ Metric.closedBall z s, q x ^ 2 := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg (q x))
        hi.integrableOn]
      have e : Function.support (fun x => q x ^ 2) = Set.univ :=
        Function.support_eq_univ fun x => (pow_pos (hpos x) 2).ne'
      rw [e, Set.univ_inter]
      have o : IsOpen (Metric.ball z t \ Metric.closedBall z s) :=
        Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
      have d : dist (z + ((s + t) / 2, 0)) z = (s + t) / 2 := by
        rw [dist_self_add_left, Prod.norm_def, norm_zero,
          Real.norm_of_nonneg (by linarith), max_eq_left (by linarith)]
      have ne : (Metric.ball z t \ Metric.closedBall z s).Nonempty := by
        refine ⟨z + ((s + t) / 2, 0), ?_, ?_⟩
        · rw [Metric.mem_ball, d]
          linarith
        · rw [Metric.mem_closedBall, d, not_le]
          linarith
      exact (o.measure_pos volume ne).trans_le
        (measure_mono (Set.sdiff_subset_sdiff_left Metric.ball_subset_closedBall))
    linarith
  rw [stability_massFun_sq, stability_massFun_sq]
  exact (ciSup_le hz).trans_lt (lt.trans_le (le_ciSup bdd z))

/-- The mass function of the profile is continuous, §6.2 [ext:5.2]. -/
private lemma stability_continuousOn {q : ℝ × ℝ → ℝ} (hq : Continuous q) (hpos : ∀ x, 0 < q x)
    (h0 : Tendsto q (cocompact (ℝ × ℝ)) (𝓝 0)) (hi : Integrable fun x => q x ^ 2) :
    ContinuousOn (massFun q) (Set.Ici 0) := by
  obtain ⟨B, hB⟩ := stability_sq_bounded hq hpos h0
  have B0 : 0 ≤ B := (sq_nonneg _).trans (hB 0)
  have mono := (stability_strictMono hq hpos h0 hi).monotoneOn
  have bdd : ∀ t : ℝ,
      BddAbove (Set.range fun z : ℝ × ℝ => ∫ x in Metric.closedBall z t, q x ^ 2) := fun t =>
    ⟨∫ x, q x ^ 2, Set.forall_mem_range.2 fun _ =>
      setIntegral_le_integral hi (ae_of_all _ fun x => sq_nonneg _)⟩
  have step : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      massFun q t ≤ massFun q s + B * ((2 * t) ^ 2 - (2 * s) ^ 2) := by
    intro s t s0 hst
    rw [stability_massFun_sq, stability_massFun_sq]
    refine ciSup_le fun z => ?_
    have sub : Metric.closedBall z s ⊆ Metric.closedBall z t :=
      Metric.closedBall_subset_closedBall hst
    have split := integral_inter_add_sdiff (s := Metric.closedBall z t)
      (t := Metric.closedBall z s) (f := fun x => q x ^ 2) (μ := volume)
      Metric.isClosed_closedBall.measurableSet hi.integrableOn
    rw [Set.inter_eq_right.2 sub] at split
    have fin : volume (Metric.closedBall z t \ Metric.closedBall z s) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne
    have ring_le : ∫ x in Metric.closedBall z t \ Metric.closedBall z s, q x ^ 2 ≤
        B * ((2 * t) ^ 2 - (2 * s) ^ 2) := by
      refine (setIntegral_mono_on hi.integrableOn (integrableOn_const fin)
        (Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet)
        fun x _ => hB x).trans_eq ?_
      rw [setIntegral_const, measureReal_sdiff sub Metric.isClosed_closedBall.measurableSet
        measure_closedBall_lt_top.ne, stability_area z (s0.trans hst), stability_area z s0,
        smul_eq_mul, mul_comm]
    have le := le_ciSup (bdd s) z
    linarith
  have key : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      |massFun q t - massFun q s| ≤ B * |(2 * t) ^ 2 - (2 * s) ^ 2| := by
    have aux : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        |massFun q t - massFun q s| ≤ B * |(2 * t) ^ 2 - (2 * s) ^ 2| := by
      intro s t s0 hst
      have m := mono (Set.mem_Ici.2 s0) (Set.mem_Ici.2 (s0.trans hst)) hst
      have p : (2 * s) ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [abs_of_nonneg (sub_nonneg.2 m), abs_of_nonneg (sub_nonneg.2 p)]
      linarith [step s t s0 hst]
    intro s t s0 t0
    rcases le_total s t with hst | hst
    · exact aux s t s0 hst
    · rw [abs_sub_comm, abs_sub_comm ((2 * t) ^ 2)]
      exact aux t s t0 hst
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have lim : Tendsto (fun y : ℝ => B * |(2 * y) ^ 2 - (2 * x) ^ 2|) (𝓝[Set.Ici 0] x) (𝓝 0) := by
    have c : Continuous fun y : ℝ => B * |(2 * y) ^ 2 - (2 * x) ^ 2| := by fun_prop
    have := (c.tendsto x).mono_left (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)))
    simpa only [sub_self, abs_zero, mul_zero] using this
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.dist_eq]
  exact key x y (Set.mem_Ici.1 hx) (Set.mem_Ici.1 hy)

/-- The mass function of the profile is continuous and strictly increasing, and equals one half at
the radius of (2.17), §6.2 [ext:5.2]. -/
theorem halfMass {Q : ℝ × ℝ → ℝ} (h : IsGroundState Q) :
    ContinuousOn (massFun (normProfile Q)) (Set.Ici 0) ∧
      StrictMonoOn (massFun (normProfile Q)) (Set.Ici 0) ∧
      0 < squareRadius (normProfile Q) ∧
      massFun (normProfile Q) (squareRadius (normProfile Q)) = 1 / 2 := by
  obtain ⟨hq, hpos, h0, hL, hm⟩ := stability_profile h
  set q := normProfile Q
  have hi : Integrable fun x => q x ^ 2 := hL.integrable_sq
  have mono := stability_strictMono hq hpos h0 hi
  have cont := stability_continuousOn hq hpos h0 hi
  have bdd : ∀ t : ℝ,
      BddAbove (Set.range fun z : ℝ × ℝ => ∫ x in Metric.closedBall z t, q x ^ 2) := fun t =>
    ⟨∫ x, q x ^ 2, Set.forall_mem_range.2 fun _ =>
      setIntegral_le_integral hi (ae_of_all _ fun x => sq_nonneg _)⟩
  have M0 : massFun q 0 = 0 := stability_massFun_nonpos q le_rfl
  have one : ∫ x, q x ^ 2 = 1 := by simpa only [cMass, Real.norm_eq_abs, sq_abs] using hm
  have lim : Tendsto (fun n : ℕ => ∫ x in Metric.closedBall (0 : ℝ × ℝ) n, q x ^ 2) atTop
      (𝓝 1) := by
    have := tendsto_setIntegral_of_monotone (μ := volume) (f := fun x => q x ^ 2)
      (s := fun n : ℕ => Metric.closedBall (0 : ℝ × ℝ) n)
      (fun _ => Metric.isClosed_closedBall.measurableSet)
      (fun a b hab => Metric.closedBall_subset_closedBall (Nat.cast_le.2 hab)) hi.integrableOn
    rwa [Metric.iUnion_closedBall_nat, setIntegral_univ, one] at this
  obtain ⟨n, hn⟩ := (lim.eventually_const_le (show (1 / 2 : ℝ) < 1 by norm_num)).exists
  have big : 1 / 2 ≤ massFun q n := by
    rw [stability_massFun_sq]
    exact hn.trans (le_ciSup (bdd n) 0)
  obtain ⟨r, hr, er⟩ : (1 / 2 : ℝ) ∈ massFun q '' Set.Icc 0 (n : ℝ) :=
    intermediate_value_Icc (Nat.cast_nonneg n) (cont.mono Set.Icc_subset_Ici_self)
      ⟨by rw [M0]; norm_num, big⟩
  have r0 : 0 < r := by
    refine hr.1.lt_of_ne fun e => ?_
    rw [← e, M0] at er
    norm_num at er
  have rad : squareRadius q = r := by
    refine IsLeast.csInf_eq ⟨⟨r0.le, ?_⟩, ?_⟩
    · obtain ⟨z, hz⟩ := stability_ball_max hq hpos h0 hi r0
      refine ⟨z, ?_⟩
      rw [← er, stability_massFun_sq]
      exact ciSup_le hz
    · rintro t ⟨t0, z, hz⟩
      refine (mono.le_iff_le (Set.mem_Ici.2 r0.le) (Set.mem_Ici.2 t0)).1 ?_
      rw [er, stability_massFun_sq]
      exact hz.trans (le_ciSup (bdd t) z)
  rw [rad]
  exact ⟨cont, mono, r0, er⟩

/-- A translate and constant phase of `q` has the mass function of `q`, §6.2 [ext:5.2]. -/
private lemma stability_massFun_orbit (q : ℝ × ℝ → ℝ) (z : ℝ × ℝ) {θ : ℂ} (hθ : ‖θ‖ = 1)
    (t : ℝ) : massFun (fun x => θ * (q (x - z) : ℂ)) t = massFun q t := by
  have e : ∀ c : ℝ × ℝ, ∫ x in Metric.closedBall c t, ‖θ * (q (x - z) : ℂ)‖ ^ 2 =
      ∫ y in Metric.closedBall (c - z) t, ‖q y‖ ^ 2 := fun c => by
    simp only [norm_mul, hθ, one_mul, Complex.norm_real]
    exact stability_ball_sub (fun y => ‖q y‖ ^ 2) c z t
  simp only [massFun, e]
  exact (Equiv.subRight z).iSup_comp
    (g := fun c : ℝ × ℝ => ∫ y in Metric.closedBall c t, ‖q y‖ ^ 2)

/-- Near the orbit of the profile the mass function crosses one half near the radius of the profile,
§6.2 [ext:5.2]. -/
theorem radius_window {Q : ℝ × ℝ → ℝ} (h : IsGroundState Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > (0 : ℝ), ∀ f : ℝ × ℝ → ℂ, MemLp f 2 → cMass f = 1 → NearOrbit γ (normProfile Q) f →
      massFun f (squareRadius (normProfile Q) - ε) < 1 / 2 ∧
        1 / 2 < massFun f (squareRadius (normProfile Q) + ε) := by
  obtain ⟨-, mono, r0, er⟩ := halfMass h
  set q := normProfile Q with hqdef
  set r := squareRadius q
  have lo : massFun q (r - ε) < 1 / 2 := by
    rcases le_or_gt (r - ε) 0 with h' | h'
    · rw [stability_massFun_nonpos q h']
      norm_num
    · rw [← er]
      exact mono (Set.mem_Ici.2 h'.le) (Set.mem_Ici.2 r0.le) (sub_lt_self r hε)
  have up : 1 / 2 < massFun q (r + ε) := by
    rw [← er]
    exact mono (Set.mem_Ici.2 r0.le) (Set.mem_Ici.2 (by linarith)) (lt_add_of_pos_right r hε)
  set γ := min (1 / 2 - massFun q (r - ε)) (massFun q (r + ε) - 1 / 2) / 3 with hγ
  have γ0 : 0 < γ := div_pos (lt_min (sub_pos.2 lo) (sub_pos.2 up)) three_pos
  refine ⟨γ, γ0, fun f hf hm ⟨z, θ, hθ, hn⟩ => ?_⟩
  obtain ⟨p₁, p₂, hp⟩ := orbit_optimizer h z hθ
  rw [← hqdef] at hp
  have pL : MemLp (fun x => θ * (q (x - z) : ℂ)) 2 := hp.1.1
  have pm : cMass (fun x => θ * (q (x - z) : ℂ)) = 1 := hp.2.1
  have d : cMass (fun x => f x - θ * (q (x - z) : ℂ)) ≤ γ ^ 2 := by
    have L : MemLp (fun x => f x - θ * (q (x - z) : ℂ)) 2 := hf.sub pL
    rw [stability_lintegral_eq L] at hn
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg γ)).1 hn
  have s : Real.sqrt (cMass fun x => f x - θ * (q (x - z) : ℂ)) ≤ γ :=
    (Real.sqrt_le_left γ0.le).2 d
  have close : ∀ t : ℝ, |massFun f t - massFun q t| ≤ 2 * γ := fun t => by
    rw [← stability_massFun_orbit q z hθ t]
    exact (massFun_close hf pL hm pm t).trans (by linarith)
  have g1 : 3 * γ ≤ 1 / 2 - massFun q (r - ε) := by
    rw [hγ, mul_div_cancel₀ _ (three_ne_zero' ℝ)]
    exact min_le_left _ _
  have g2 : 3 * γ ≤ massFun q (r + ε) - 1 / 2 := by
    rw [hγ, mul_div_cancel₀ _ (three_ne_zero' ℝ)]
    exact min_le_right _ _
  have c1 := abs_le.1 (close (r - ε))
  have c2 := abs_le.1 (close (r + ε))
  constructor
  · linarith [c1.2]
  · linarith [c2.1]

end AndersonEdge
