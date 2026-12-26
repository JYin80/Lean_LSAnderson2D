module

public import AndersonEdge.Invert.Law

/-!
# The limiting law of the radius

The measures `m_v = q_* μ(v)` of §69.6 [ss:limit:6] and the laws `P_v = m_v / ρ(v)` of Theorem 2
[th:law] on `(0, ∞)`, with their weak continuity in the energy.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- The law `P_v` of Theorem 2 [th:law] on `(0, ∞)`: the image `m_v` of the limit measure `μ(v)`
under the first level, §69.6 [ss:limit:6], divided by the mass `ρ(v)`. -/
def radiusLaw (v : ℝ) : ProbabilityMeasure (Set.Ioi (0 : ℝ)) :=
  haveI : Nonempty (ProbabilityMeasure (Set.Ioi (0 : ℝ))) := ⟨⟨Measure.dirac ⟨1, one_pos⟩,
    Measure.dirac.isProbabilityMeasure⟩⟩
  Classical.epsilon fun P : ProbabilityMeasure (Set.Ioi (0 : ℝ)) =>
    (P : Measure (Set.Ioi (0 : ℝ))).map Subtype.val =
      ((limitLaw v) Set.univ)⁻¹ • (limitLaw v).map Curve.hit

/-! ### Auxiliary statements -/

/-- The mass `ρ(v)` of the limit measure is positive, (69.1) [disp:limit:1]. -/
private theorem radiusLaw_mass_pos (hL : LastTest) (hG : GrowTest) (v : ℝ) :
    0 < (limitLaw v).real Set.univ := by
  obtain ⟨-, c, C, hc, -, H⟩ := limitLaw_mass_bounds hL hG
  rw [measureReal_def]
  exact (mul_pos hc (Real.exp_pos _)).trans_le (H v).1

/-- A size above `a` at which `C R⁻¹` is at most `ε`. -/
private theorem radiusLaw_size (a C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, a ≤ R ∧ C * R ^ (-(1 : ℝ)) ≤ ε := by
  refine ⟨max (max a 1) (C / ε), (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  have h0 : (0 : ℝ) < max (max a 1) (C / ε) :=
    zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ h0, ← div_le_iff₀' hε]
  exact le_max_right _ _

/-- A bounded Lipschitz function on the line is a multiple of a function with bound one and
Lipschitz constant one. -/
private theorem radiusLaw_lip_scale {f : ℝ → ℝ} {B : ℝ} {L : NNReal} (hB : ∀ x, |f x| ≤ B)
    (hL : LipschitzWith L f) : ∃ a : ℝ, 0 < a ∧ (∀ x, |a⁻¹ * f x| ≤ 1) ∧
      LipschitzWith 1 fun x => a⁻¹ * f x := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = |B| + L + 1 := ⟨_, rfl⟩
  have h0 : 0 < a := by rw [ha]; positivity
  refine ⟨a, h0, fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · rw [abs_mul, abs_of_pos (inv_pos.2 h0), inv_mul_le_one₀ h0]
    have := hB x
    have := le_abs_self B
    have := L.coe_nonneg
    linarith
  · rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 h0), ← Real.dist_eq,
      NNReal.coe_one, one_mul, inv_mul_le_iff₀ h0]
    refine (hL.dist_le_mul x y).trans ?_
    gcongr
    have := abs_nonneg B
    linarith

/-- On a torus the kernel of the space is the kernel of the torus. -/
private theorem radiusLaw_torus_kernel (sg h v : ℝ) (l : ℕ) [NeZero l] (hl : 0 < l) :
    (Space.torus l hl).curveMeasure sg h v = curveKernel sg h l v := by
  simp only [Space.curveMeasure]

/-- On a torus the mean of a test of the first level is continuous in the energy, by (69.4)
[disp:limit:4]. -/
private theorem radiusLaw_torus_continuous {h R : ℝ} {l : ℕ} [NeZero l] (hr : GapRange h R R l)
    {sg : ℝ} (hsg : IsEdgeSign sg) {φ : ℝ → ℝ} (hφ : ∀ x, |φ x| ≤ 1) (hφ' : LipschitzWith 1 φ) :
    Continuous fun v => ∫ F, φ F.hit ∂curveKernel sg h l v := by
  obtain ⟨C, -, H⟩ := kernelMean_deriv 0
  have hm : Measurable fun F : Curve => φ F.hit :=
    hφ'.continuous.measurable.comp measurable_curve_hit
  have h1 := (H h R l hr sg hsg (fun _ ψ => φ (torusCurve h ψ).hit) (isMark_curve hr.h_pos hm) 1
    fun _ _ => hφ _).1.continuous
  exact h1.congr fun v => (integral_curveKernel sg hr.h_pos hm (B := 1) (fun _ => hφ _) v).symm

/-- The mean of a test of the first level under `μ(v)` is continuous in `v`: the continuous torus
means converge to it locally uniformly, §69.6 [ss:limit:6]. -/
private theorem radiusLaw_test_continuous (hL : LastTest) (hG : GrowTest) {φ : ℝ → ℝ}
    (hφ : ∀ x, |φ x| ≤ 1) (hφ' : LipschitzWith 1 φ) :
    Continuous fun v => ∫ F, φ F.hit ∂limitLaw v := by
  obtain ⟨C₃, hC₃, H1⟩ := radius_law hL hG
  obtain ⟨A, C, hA, hC, H1⟩ := H1 1 le_rfl
  obtain ⟨-, cm, Cm, -, -, H2⟩ := limitLaw_mass_bounds hL hG
  have key : ∀ (U ε : ℝ), 0 < ε → ∃ f : ℝ → ℝ, Continuous f ∧
      ∀ v, |v| ≤ U → |f v - ∫ F, φ F.hit ∂limitLaw v| ≤ ε := by
    intro U ε hε
    obtain ⟨R, hR1, hR3⟩ := radiusLaw_size (max (Real.exp (C₃ * (1 + U))) 20) C hε
    have hR20 : 20 ≤ R := (le_max_right _ _).trans hR1
    have hR0 : 0 < R := by linarith
    obtain ⟨h, hh⟩ : ∃ h : ℝ, h = R ^ (-A) := ⟨_, rfl⟩
    have hh0 : 0 < h := by rw [hh]; positivity
    have hh1 : h ≤ 1 := by
      rw [hh]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    -- the side `l = ⌈R/h⌉`
    obtain ⟨l, hl1, hl2⟩ : ∃ l : ℕ, R / h ≤ l ∧ (l : ℝ) ≤ R / h + 1 :=
      ⟨⌈R / h⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
    have hl3 : R ≤ l * h := (div_le_iff₀ hh0).1 hl1
    have hl4 : l * h ≤ R + h := by
      calc (l : ℝ) * h ≤ (R / h + 1) * h := by gcongr
        _ = R + h := by field_simp
    have hl0 : 0 < l := by
      have h1 : (0 : ℝ) < l := (div_pos hR0 hh0).trans_le hl1
      exact_mod_cast h1
    have : NeZero l := ⟨hl0.ne'⟩
    have hr : GapRange h R R l := ⟨hh0, hh1, hR20, le_rfl, by linarith, by linarith⟩
    refine ⟨_, radiusLaw_torus_continuous hr (sg := 1) (Or.inl rfl) hφ hφ', fun v hv => ?_⟩
    have hRv : Real.exp (C₃ * (1 + |v|)) ≤ R := by
      refine le_trans (Real.exp_le_exp.2 ?_) ((le_max_left _ _).trans hR1)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 := (H1 h R v hh0 hh.le hRv (Space.torus l hl0) hl1 1 (Or.inl rfl)).2 φ hφ hφ'
    rw [radiusLaw_torus_kernel] at h2
    refine h2.trans (le_trans ?_ hR3)
    have h3 : (limitLaw v).real Set.univ ≤ 1 := by
      rw [measureReal_def]
      refine (H2 v).2.trans ?_
      rw [div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    exact mul_le_of_le_one_right (by positivity) h3
  refine continuous_iff_continuousAt.2 fun v₀ => Metric.continuousAt_iff'.2 fun ε hε => ?_
  obtain ⟨f, hf, hf'⟩ := key (|v₀| + 1) (ε / 4) (by positivity)
  filter_upwards [Metric.continuousAt_iff'.1 hf.continuousAt (ε / 4) (by positivity),
    Metric.ball_mem_nhds v₀ one_pos] with v h1 h2
  rw [Metric.mem_ball, Real.dist_eq] at h2
  have h3 := hf' v (by linarith [abs_sub_abs_le_abs_sub v v₀])
  have h4 := hf' v₀ (by linarith)
  rw [Real.dist_eq] at h1 ⊢
  rw [abs_lt] at h1 ⊢
  rw [abs_le] at h3 h4
  constructor <;> linarith

/-! ### The radius law -/

/-- "Every curve in `𝒞` has `0 < q(F) < ∞`", §69.6 [ss:limit:6]: `P_v` is a probability measure on
`(0, ∞)`, since the mass is positive and no first level is zero. -/
theorem radiusLaw_spec (hL : LastTest) (hG : GrowTest) (v : ℝ) :
    (radiusLaw v : Measure (Set.Ioi (0 : ℝ))).map Subtype.val =
      ((limitLaw v) Set.univ)⁻¹ • (limitLaw v).map Curve.hit := by
  have := (limitLaw_spec hL hG).1 v
  have hm : limitLaw v Set.univ ≠ 0 := fun h0 => by
    have h1 := radiusLaw_mass_pos hL hG v
    rw [measureReal_def, h0, ENNReal.toReal_zero] at h1
    exact lt_irrefl _ h1
  have hm' : limitLaw v Set.univ ≠ ⊤ := measure_ne_top _ _
  obtain ⟨ν, hν⟩ : ∃ ν : Measure ℝ,
      ν = ((limitLaw v) Set.univ)⁻¹ • (limitLaw v).map Curve.hit := ⟨_, rfl⟩
  have h1 : ν (Set.Ioi 0)ᶜ = 0 := by
    rw [hν, smul_apply, Measure.map_apply measurable_curve_hit measurableSet_Ioi.compl]
    have h2 : Curve.hit ⁻¹' (Set.Ioi (0 : ℝ))ᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun F hF => hF (curve_hit_spec F).1
    rw [h2, measure_empty, smul_zero]
  have h2 : (ν.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)).map Subtype.val = ν := by
    rw [map_comap_subtypeVal measurableSet_Ioi, Measure.restrict_eq_self_of_ae_mem]
    exact h1
  have h3 : IsProbabilityMeasure (ν.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) := ⟨by
    have e : (ν.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) Set.univ =
        ((ν.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)).map Subtype.val) Set.univ := by
      rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, Set.preimage_univ]
    rw [e, h2, hν, smul_apply,
      Measure.map_apply measurable_curve_hit MeasurableSet.univ, Set.preimage_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hm hm']⟩
  rw [← hν]
  unfold radiusLaw
  rw [← hν]
  exact Classical.epsilon_spec (p := fun P : ProbabilityMeasure (Set.Ioi (0 : ℝ)) =>
    (P : Measure (Set.Ioi (0 : ℝ))).map Subtype.val = ν) ⟨⟨_, h3⟩, h2⟩

/-- `ρ(v) ∫ φ dP_v = ∫ φ(q(F)) μ(v)(dF)`, §69.6 [ss:limit:6], for every Borel function. -/
theorem radiusLaw_integral (hL : LastTest) (hG : GrowTest) (v : ℝ) {φ : ℝ → ℝ}
    (hφ : Measurable φ) : (limitLaw v).real Set.univ *
      ∫ x, φ x ∂(radiusLaw v : Measure (Set.Ioi (0 : ℝ))) = ∫ F, φ F.hit ∂limitLaw v := by
  rw [← integral_map (φ := (Subtype.val : Set.Ioi (0 : ℝ) → ℝ))
      measurable_subtypeVal.aemeasurable hφ.aestronglyMeasurable,
    radiusLaw_spec hL hG v, integral_smul_measure,
    integral_map measurable_curve_hit.aemeasurable hφ.aestronglyMeasurable,
    ENNReal.toReal_inv, smul_eq_mul, ← measureReal_def, ← mul_assoc,
    mul_inv_cancel₀ (radiusLaw_mass_pos hL hG v).ne', one_mul]

/-- "`m_v` is weakly continuous, since the finite-radius kernels are continuous by (69.4)
[disp:limit:4] and converge locally uniformly", §69.6 [ss:limit:6]. -/
theorem hitMean_continuous (hL : LastTest) (hG : GrowTest) (φ : BoundedContinuousFunction ℝ ℝ) :
    Continuous fun v => ∫ F, φ F.hit ∂limitLaw v := by
  have hm : Continuous fun v => (limitLaw v).real Set.univ :=
    (limitLaw_mass_bounds hL hG).1.continuous
  have hm0 : ∀ v, (limitLaw v).real Set.univ ≠ 0 := fun v => (radiusLaw_mass_pos hL hG v).ne'
  -- the laws `m_v / ρ(v)` on the line
  obtain ⟨Q, hQm⟩ : ∃ Q : ℝ → ProbabilityMeasure ℝ, ∀ v, (Q v : Measure ℝ) =
      (radiusLaw v : Measure (Set.Ioi (0 : ℝ))).map Subtype.val :=
    ⟨fun v => (radiusLaw v).map Subtype.val, fun v => ProbabilityMeasure.toMeasure_map _⟩
  have hQ : ∀ v (f : ℝ → ℝ), Measurable f → (limitLaw v).real Set.univ *
      ∫ x, f x ∂(Q v : Measure ℝ) = ∫ F, f F.hit ∂limitLaw v := fun v f hf => by
    rw [← radiusLaw_integral hL hG v hf, hQm,
      integral_map measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable]
  have hlip : ∀ f : ℝ → ℝ, (∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C) → (∃ L, LipschitzWith L f) →
      Continuous fun v => ∫ x, f x ∂(Q v : Measure ℝ) := by
    rintro f ⟨C, hC⟩ ⟨L, hL'⟩
    have hB : ∀ x, |f x| ≤ |f 0| + C := fun x => by
      have h1 := hC x 0
      rw [Real.dist_eq] at h1
      linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]
    obtain ⟨a, ha, hb, hl⟩ := radiusLaw_lip_scale hB hL'
    have h2 := ((radiusLaw_test_continuous hL hG hb hl).const_mul a).div hm hm0
    refine h2.congr fun v => ?_
    have h3 := hQ v (fun x => a⁻¹ * f x) (hL'.continuous.measurable.const_mul _)
    rw [integral_const_mul] at h3
    have := hm0 v
    have := ha.ne'
    rw [Pi.div_apply, ← h3]
    field_simp
  have hQc : Continuous Q := continuous_iff_continuousAt.2 fun v₀ =>
    tendsto_iff_forall_lipschitz_integral_tendsto.2 fun f h1 h2 => (hlip f h1 h2).continuousAt
  have h3 : Continuous fun v => ∫ x, φ x ∂(Q v : Measure ℝ) :=
    continuous_iff_continuousAt.2 fun v₀ =>
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQc.continuousAt φ
  exact (hm.mul h3).congr fun v => hQ v φ φ.continuous.measurable

/-- The law `P_v` is weakly continuous in `v` on `(0, ∞)`, Theorem 2 [th:law]. -/
theorem radiusLaw_continuous (hL : LastTest) (hG : GrowTest) : Continuous radiusLaw := by
  have hm : Continuous fun v => (limitLaw v).real Set.univ :=
    (limitLaw_mass_bounds hL hG).1.continuous
  have hm0 : ∀ v, (limitLaw v).real Set.univ ≠ 0 := fun v => (radiusLaw_mass_pos hL hG v).ne'
  refine continuous_iff_continuousAt.2 fun v₀ => ?_
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun f h1 h2 => ?_
  obtain ⟨C, hC⟩ := h1
  obtain ⟨L, hL'⟩ := h2
  -- extend the test to the line
  have hf : LipschitzOnWith L (fun x : ℝ => if hx : 0 < x then f ⟨x, hx⟩ else 0)
      (Set.Ioi 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dite_eq_left (show 0 < x from hx), dite_eq_left (show 0 < y from hy)]
    exact hL'.dist_le_mul _ _
  obtain ⟨g, hg, hgf⟩ := hf.extend_real
  -- truncate the extension
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |f ⟨1, one_pos⟩| + C := ⟨_, rfl⟩
  have hfM : ∀ x, |f x| ≤ M := fun x => by
    have h1 := hC x ⟨1, one_pos⟩
    rw [Real.dist_eq] at h1
    linarith [abs_sub_abs_le_abs_sub (f x) (f ⟨1, one_pos⟩)]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hfM ⟨1, one_pos⟩)
  obtain ⟨G, hGg⟩ : ∃ G : BoundedContinuousFunction ℝ ℝ, ∀ x, G x = max (-M) (min (g x) M) :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max (-M) (min (g x) M))
      (by have := hg.continuous; fun_prop) M fun x => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩, fun _ => rfl⟩
  have hGf : ∀ x : Set.Ioi (0 : ℝ), G x = f x := fun x => by
    have h1 : g x = f x := by
      rw [← hgf x.property]
      exact dite_eq_left (show 0 < (x : ℝ) from x.property)
    have h2 := abs_le.1 (hfM x)
    rw [hGg, h1, min_eq_left h2.2, max_eq_right h2.1]
  have h4 := (hitMean_continuous hL hG G).div hm hm0
  have h5 : Continuous fun v => ∫ x, f x ∂(radiusLaw v : Measure (Set.Ioi (0 : ℝ))) := by
    refine h4.congr fun v => ?_
    rw [Pi.div_apply, ← radiusLaw_integral hL hG v G.continuous.measurable,
      mul_div_cancel_left₀ _ (hm0 v)]
    exact integral_congr_ae (ae_of_all _ hGf)
  exact h5.continuousAt

end AndersonEdge
