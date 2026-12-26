module

public import AndersonEdge.Count.Mass
public import AndersonEdge.Volume.Limit
public import AndersonEdge.Volume.Whole

/-!
# The kernel at infinite side is the kernel of the plane

The identification at the end of §69.4 [ss:limit:4]: the limit of the kernels of the tori is the
intensity of the curves of the eigenfunctions on the plane per unit scaled area and unit `dv`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### The intensity of the pairs of the coordinate and the curve -/

/-- The total variation of `μ_00` of (2.18) [main:variation] at one energy is jointly Borel in the
sample and the energy. -/
private theorem value_variation_meas (M : ℝ) :
    Measurable fun p : (Plane → ℝ) × ℝ => (planeKernel M p.1 0 0).variation {p.2} := by
  have h : ∀ (ω : Plane → ℝ) (e : ℝ), (planeKernel M ω 0 0).variation {e} =
      ENNReal.ofReal (planeKernel M ω 0 0 {e}).re := fun ω e => by
    rw [planeKernel_eq, (Anderson2D.spectralKernel_diag M ω 0).2 _ (measurableSet_singleton e),
      Complex.ofReal_re, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp only [h]
  simp only [planeKernel_eq]
  exact ENNReal.measurable_ofReal.comp (Complex.measurable_re.comp
    ((Anderson2D.reset_measurable_atom M 0 0).comp measurable_swap))

/-- The intensity on the plane of the pairs of the coordinate and the curve, with the mass at the
origin as weight, is a measure on `ℝ × 𝒞`, §69.4 [ss:limit:4]. -/
theorem plane_measure {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) :
    ∃ ρ : Measure (ℝ × Curve), IsFiniteMeasure ρ ∧ ∀ J : Set ℝ, MeasurableSet J →
      ∀ H : Curve → ℝ≥0∞, Measurable H → ∫⁻ p in J ×ˢ Set.univ, H p.2 ∂ρ =
        ENNReal.ofReal (h ^ 2)⁻¹ * ∫⁻ ω, planeSum (invDisorder h) (branchSet sg h J)
          (fun _ ψ => ‖ψ 0‖ₑ ^ 2 * H (planeCurve h ψ)) ω ∂planeLaw := by
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have : IsProbabilityMeasure planeLaw := by unfold planeLaw; infer_instance
  have hνm : Measurable fun ω => (planeKernel (invDisorder h) ω 0 0).variation := by
    simp only [planeKernel_eq]
    exact Anderson2D.densityMass_measurable_variation _ 0
  obtain ⟨κ, hκv⟩ : ∃ κ : ProbabilityTheory.Kernel (Plane → ℝ) ℝ,
      ∀ ω, κ ω = (planeKernel (invDisorder h) ω 0 0).variation :=
    ⟨⟨fun ω => (planeKernel (invDisorder h) ω 0 0).variation, hνm⟩, fun _ => rfl⟩
  have hκ1 : ∀ ω, κ ω Set.univ = 1 := fun ω => by
    rw [hκv, planeKernel_eq]
    exact (Anderson2D.spectralKernel_diag _ ω 0).1
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun ω => ⟨hκ1 ω⟩⟩
  -- the indicator of the atoms, and the pair of an atom
  obtain ⟨d, hdv, hdm⟩ : ∃ d : (Plane → ℝ) → ℝ → ℝ≥0∞, (∀ ω e, d ω e =
      if (planeKernel (invDisorder h) ω 0 0).variation {e} = 0 then 0 else 1) ∧
      Measurable (Function.uncurry d) :=
    ⟨fun ω e => if (planeKernel (invDisorder h) ω 0 0).variation {e} = 0 then 0 else 1,
      fun _ _ => rfl, Measurable.ite (value_variation_meas _ (measurableSet_singleton 0))
        measurable_const measurable_const⟩
  have hcoord : Measurable (branchCoord sg h) := by
    unfold branchCoord
    fun_prop
  obtain ⟨f, hfv, hfm⟩ : ∃ f : (Plane → ℝ) → ℝ → ℝ × Curve, (∀ ω e, f ω e =
      (branchCoord sg h e, planeCurve h (atomVec (invDisorder h) ω 0 e))) ∧
      Measurable (Function.uncurry f) :=
    ⟨fun ω e => (branchCoord sg h e, planeCurve h (atomVec (invDisorder h) ω 0 e)),
      fun _ _ => rfl, (hcoord.comp measurable_snd).prodMk
        ((measurable_planeCurve hh).comp (measurable_atomVec _ 0))⟩
  obtain ⟨m, hmv⟩ : ∃ m : (Plane → ℝ) → Measure (ℝ × Curve),
      ∀ ω, m ω = ((κ ω).withDensity (d ω)).map (f ω) := ⟨_, fun _ => rfl⟩
  have hint : ∀ ω (Φ : ℝ × Curve → ℝ≥0∞), Measurable Φ →
      ∫⁻ p, Φ p ∂m ω = ∫⁻ e, d ω e * Φ (f ω e) ∂κ ω := fun ω Φ hΦ => by
    have h1 : Measurable (d ω) := hdm.of_uncurry_left
    have h2 : Measurable (f ω) := hfm.of_uncurry_left
    have h3 := lintegral_withDensity_eq_lintegral_mul (κ ω) h1 (g := fun e => Φ (f ω e))
      (hΦ.comp h2)
    rw [hmv, lintegral_map hΦ h2]
    exact h3
  have hmm : Measurable m := by
    refine Measure.measurable_of_measurable_coe _ fun T hT => ?_
    have e : (fun ω => m ω T) = fun ω => ∫⁻ e, d ω e * T.indicator 1 (f ω e) ∂κ ω := by
      funext ω
      rw [← lintegral_indicator_one hT, hint ω _ (measurable_one.indicator hT)]
    rw [e]
    exact Measurable.lintegral_kernel_prod_right
      (hdm.mul ((measurable_one.indicator hT).comp hfm))
  have hm1 : ∀ ω, m ω Set.univ ≤ 1 := fun ω => by
    calc m ω Set.univ = ∫⁻ e, d ω e * 1 ∂κ ω := by
          rw [← lintegral_one, hint ω _ measurable_const]
      _ ≤ ∫⁻ _, 1 ∂κ ω := lintegral_mono fun e => by
          rw [mul_one, hdv]
          split_ifs <;> simp
      _ = 1 := by rw [lintegral_one, hκ1]
  refine ⟨ENNReal.ofReal (h ^ 2)⁻¹ • planeLaw.bind m, ?_, fun J hJ H hH => ?_⟩
  · have : IsFiniteMeasure (planeLaw.bind m) := ⟨by
      rw [Measure.bind_apply .univ hmm.aemeasurable]
      exact (lintegral_mono hm1).trans_lt (by simp)⟩
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hJb := (measurableSet_branchSet_iff hsg hh J).2 hJ
  have hΦ : Measurable ((J ×ˢ (Set.univ : Set Curve)).indicator fun p => H p.2) :=
    (hH.comp measurable_snd).indicator (hJ.prod .univ)
  rw [Measure.restrict_smul, lintegral_smul_measure, ← lintegral_indicator (hJ.prod .univ),
    Measure.lintegral_bind hmm.aemeasurable hΦ.aemeasurable, smul_eq_mul]
  refine congrArg (fun t => ENNReal.ofReal (h ^ 2)⁻¹ * t) (lintegral_congr_ae ?_)
  have hph : ∀ (_ : ℝ) (ψ : Plane → ℂ) (c : ℂ), ‖c‖ = 1 →
      H (planeCurve h (c • ψ)) = H (planeCurve h ψ) := fun _ ψ c hc =>
    congrArg H (planeCurve_congr h fun x => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul])
  filter_upwards [planeSum_eq_lintegral hM 0 hJb (g := fun _ ψ => H (planeCurve h ψ))
    (hH.comp ((measurable_planeCurve hh).comp measurable_snd)) hph] with ω hω
  rw [hint ω _ hΦ, hω, ← lintegral_indicator hJb, hκv]
  refine lintegral_congr fun e => ?_
  have hmem : e ∈ branchSet sg h J ↔ branchCoord sg h e ∈ J := mem_branchSet_iff hsg hh J e
  by_cases he : branchCoord sg h e ∈ J
  · have hf : f ω e ∈ J ×ˢ (Set.univ : Set Curve) := by
      rw [hfv]
      exact ⟨he, trivial⟩
    rw [Set.indicator_of_mem (hmem.2 he), Set.indicator_of_mem hf, hdv, hfv]
    split_ifs <;> simp
  · have hf : f ω e ∉ J ×ˢ (Set.univ : Set Curve) := by
      rw [hfv]
      exact fun h' => he h'.1
    rw [Set.indicator_of_notMem (fun h' => he (hmem.1 h')), Set.indicator_of_notMem hf, mul_zero]

/-! ### The strip at one mesh -/

/-- All large periods have scaled side at least `R`, §69.4 [ss:limit:4]. -/
private theorem value_side {h R : ℝ} (hh : 0 < h) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → R ≤ (n : ℝ) * h := by
  refine ⟨⌈R / h⌉₊, fun n hn => ?_⟩
  have h1 : R / h ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rwa [div_le_iff₀ hh] at h1

/-- What the logarithmic strip of §69.2 [ss:limit:2] gives at one mesh `h`, on the open set `S` of
scaled energies: the kernel at `s = ∞` is finite with continuous test means, the kernels of large
tori are uniformly near it, the plane has a simple pure point family, and the tori are tight. -/
private theorem value_mesh (hL : LastTest) (hG : GrowTest) : ∃ C₀ h₀ : ℝ, 2 * Real.pi ≤ C₀ ∧
    0 < h₀ ∧ h₀ ≤ 1 / 20 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ S : Set ℝ,
      S = {v | |v| + 3 < C₀⁻¹ * Real.log (1 / h)} →
      IsOpen S ∧ Bornology.IsBounded S ∧ (∀ v ∈ S, IsFiniteMeasure (limitKernel h v)) ∧
      (∀ G : Curve → ℝ, IsBLTest G → ContinuousOn (fun u => ∫ F, G F ∂limitKernel h u) S) ∧
      (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (l : ℕ) [NeZero l], n₀ ≤ l → ∀ sg, IsEdgeSign sg → ∀ v ∈ S,
        ∀ G : Curve → ℝ, IsBLTest G →
          |∫ F, G F ∂curveKernel sg h l v - ∫ F, G F ∂limitKernel h v| ≤ ε) ∧
      (∀ sg, IsEdgeSign sg → PlaneLocalized (invDisorder h) (branchSet sg h S)) ∧
      ∀ sg, IsEdgeSign sg → ToriTight (invDisorder h) (branchSet sg h S) := by
  obtain ⟨C₁, h₁, C₂, a1, a2, a3, a4, H1, H1'⟩ := limitKernel_spec hL hG
  obtain ⟨C₃, h₃, b1, b2, b3, H2⟩ := strip_tight hL hG
  have p1 : 0 < C₁ := by linarith [Real.pi_pos]
  have p3 : 0 < C₃ := by linarith [Real.pi_pos]
  refine ⟨max C₁ C₃, min h₁ h₃, a1.trans (le_max_left _ _), lt_min a2 b2,
    (min_le_left _ _).trans a3, fun h hh hhh S hSd => ?_⟩
  have h1 : h ≤ h₁ := hhh.trans (min_le_left _ _)
  have h3 : h ≤ h₃ := hhh.trans (min_le_right _ _)
  have hlog : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  set Λ := (max C₁ C₃)⁻¹ * Real.log (1 / h) with hΛ
  have mem : ∀ v ∈ S, |v| + 3 < Λ := fun v hv => by
    rw [hSd] at hv
    exact hv
  have s1 : ∀ v ∈ S, |v| + 3 ≤ C₁⁻¹ * Real.log (1 / h) := fun v hv =>
    (mem v hv).le.trans (by rw [hΛ]; gcongr; exact le_max_left _ _)
  have s3 : S ⊆ {v | |v| + 3 ≤ C₃⁻¹ * Real.log (1 / h)} := fun v hv =>
    (mem v hv).le.trans (by rw [hΛ]; gcongr; exact le_max_right _ _)
  have hSo : IsOpen S := by
    rw [hSd]
    exact isOpen_lt (by fun_prop) continuous_const
  refine ⟨hSo, ?_, fun v hv => (H1 h v hh h1 (s1 v hv)).1, fun G hGt v hv => ?_,
    fun ε hε => ?_, fun sg hsg => ?_, fun sg hsg => ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := Λ)).subset fun v hv => ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have := mem v hv
    linarith
  · have := ((H1 h v hh h1 (s1 v hv)).2 G hGt).continuousOn
    exact (this.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))).continuousWithinAt
  · obtain ⟨C, hC, H⟩ := H1' 0 1
    obtain ⟨n₀, hn₀⟩ := value_side (h := h) (R := max (Real.exp (C₂ * (1 + Λ))) (C / ε)) hh
    refine ⟨n₀, fun l _ hl sg hsg v hv G hGt => ?_⟩
    have hv' : |v| ≤ Λ := by
      have := mem v hv
      linarith
    have := H h (max (Real.exp (C₂ * (1 + Λ))) (C / ε)) v hh h1 ⟨s1 v hv,
      le_trans (Real.exp_le_exp.2 (by gcongr)) (le_max_left _ _)⟩ l (hn₀ l hl) sg hsg G hGt
    simp only [iteratedDeriv_zero] at this
    refine this.trans ?_
    have hp : 0 < max (Real.exp (C₂ * (1 + Λ))) (C / ε) := lt_max_of_lt_left (Real.exp_pos _)
    rw [Real.rpow_neg_one, mul_inv_le_iff₀ hp]
    calc C = ε * (C / ε) := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have hloc := (H2 h hh h3 sg hsg).1
    have sub : branchSet sg h S ⊆ branchSet sg h {v | |v| + 3 ≤ C₃⁻¹ * Real.log (1 / h)} :=
      Set.image_mono s3
    filter_upwards [hloc] with ω hω
    exact ⟨hω.1.mono sub, fun e he => hω.2.1 e (sub he), fun e he => hω.2.2 e (sub he)⟩
  · exact fun J hJ => (H2 h hh h3 sg hsg).2 J (hJ.trans (Set.image_mono s3))

/-! ### Tests and densities -/

/-- The constant one is a test of the bounded-Lipschitz distance, §69.4 [ss:limit:4]. -/
private theorem value_test_one : IsBLTest fun _ : Curve => (1 : ℝ) :=
  ⟨fun _ => by simp, (LipschitzWith.const (1 : ℝ)).weaken zero_le_one⟩

/-- The complement `1 - G` of a test `0 ≤ G ≤ 1` is a test, "Applying the same inequality to
`1 - H`", §69.4 [ss:limit:4]. -/
private theorem value_test_compl {G : Curve → ℝ} (hG : IsBLTest G) (hG0 : ∀ F, 0 ≤ G F) :
    IsBLTest (fun F => 1 - G F) ∧ ∀ F, 0 ≤ 1 - G F := by
  have h1 : ∀ F, G F ≤ 1 := fun F => (abs_le.1 (hG.bound F)).2
  refine ⟨⟨fun F => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, fun F => by linarith [h1 F]⟩
  · rw [abs_le]
    constructor <;> linarith [h1 F, hG0 F]
  · have := hG.lip.dist_le_mul x y
    rw [Real.dist_eq] at this ⊢
    rwa [show 1 - G x - (1 - G y) = -(G x - G y) by ring, abs_neg]

/-- The test `(G + 1) / 2` with values in `[0, 1]`, §69.4 [ss:limit:4]. -/
private theorem value_test_half {G : Curve → ℝ} (hG : IsBLTest G) :
    IsBLTest (fun F => (G F + 1) / 2) ∧ ∀ F, 0 ≤ (G F + 1) / 2 := by
  have h1 : ∀ F, -1 ≤ G F ∧ G F ≤ 1 := fun F => abs_le.1 (hG.bound F)
  refine ⟨⟨fun F => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩,
    fun F => by linarith [(h1 F).1]⟩
  · rw [abs_le]
    constructor <;> linarith [(h1 F).1, (h1 F).2]
  · have := hG.lip.dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at *
    rw [show (G x + 1) / 2 - (G y + 1) / 2 = (G x - G y) / 2 by ring, abs_div, abs_two]
    linarith [abs_nonneg (G x - G y)]

/-- For a test `G ≥ 0` the lower integral is the integral, for a finite measure on `𝒞`. -/
private theorem value_ofReal (μ : Measure Curve) [IsFiniteMeasure μ] {G : Curve → ℝ}
    (hG : IsBLTest G) (hG0 : ∀ F, 0 ≤ G F) :
    ∫⁻ F, ENNReal.ofReal (G F) ∂μ = ENNReal.ofReal (∫ F, G F ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound
    hG.lip.continuous.aestronglyMeasurable 1 (Eventually.of_forall hG.bound))
      (Eventually.of_forall hG0)).symm

/-- The mean of a test under the kernel at `s = ∞`, cut to an open set of scaled energies, is
Borel in the energy, §69.4 [ss:limit:4]. -/
private theorem value_dens_meas {h : ℝ} {S : Set ℝ} (hSo : IsOpen S)
    (fin : ∀ v ∈ S, IsFiniteMeasure (limitKernel h v))
    (cont : ∀ G : Curve → ℝ, IsBLTest G → ContinuousOn (fun u => ∫ F, G F ∂limitKernel h u) S)
    {G : Curve → ℝ} (hG : IsBLTest G) (hG0 : ∀ F, 0 ≤ G F) :
    Measurable (S.indicator fun v => ∫⁻ F, ENNReal.ofReal (G F) ∂limitKernel h v) := by
  classical
  have h1 : Measurable (S.piecewise (fun v => ∫ F, G F ∂limitKernel h v) fun _ => 0) :=
    ContinuousOn.measurable_piecewise (cont G hG) continuousOn_const hSo.measurableSet
  have e : (S.indicator fun v => ∫⁻ F, ENNReal.ofReal (G F) ∂limitKernel h v) =
      fun v => ENNReal.ofReal
        (S.piecewise (fun v => ∫ F, G F ∂limitKernel h v) (fun _ => 0) v) := by
    funext v
    by_cases hv : v ∈ S
    · have := fin v hv
      rw [Set.indicator_of_mem hv, Set.piecewise_eq_of_mem _ _ _ hv, value_ofReal _ hG hG0]
    · rw [Set.indicator_of_notMem hv, Set.piecewise_eq_of_notMem _ _ _ hv, ENNReal.ofReal_zero]
  rw [e]
  exact h1.ennreal_ofReal

/-- "The comparison is locally uniform in energy", §69.4 [ss:limit:4]: the means of the nonnegative
tests on large tori and at `s = ∞` differ by at most `ε`. -/
private theorem value_dens_near {h : ℝ} (hh : 0 < h) {S : Set ℝ}
    (fin : ∀ v ∈ S, IsFiniteMeasure (limitKernel h v))
    (near : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (l : ℕ) [NeZero l], n₀ ≤ l → ∀ sg, IsEdgeSign sg →
      ∀ v ∈ S, ∀ G : Curve → ℝ, IsBLTest G →
        |∫ F, G F ∂curveKernel sg h l v - ∫ F, G F ∂limitKernel h v| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ (l : ℕ) [NeZero l], n₀ ≤ l → ∀ sg, IsEdgeSign sg →
      ∀ v ∈ S, ∀ G : Curve → ℝ, IsBLTest G → (∀ F, 0 ≤ G F) →
        ∫⁻ F, ENNReal.ofReal (G F) ∂curveKernel sg h l v ≤
          S.indicator (fun v => ∫⁻ F, ENNReal.ofReal (G F) ∂limitKernel h v) v +
            ENNReal.ofReal ε ∧
        S.indicator (fun v => ∫⁻ F, ENNReal.ofReal (G F) ∂limitKernel h v) v ≤
          ∫⁻ F, ENNReal.ofReal (G F) ∂curveKernel sg h l v + ENNReal.ofReal ε := by
  obtain ⟨n₀, hn⟩ := near ε hε
  refine ⟨n₀, fun l _ hl sg hsg v hv G hG hG0 => ?_⟩
  have h1 := abs_le.1 (hn l hl sg hsg v hv G hG)
  have p1 : 0 ≤ ∫ F, G F ∂curveKernel sg h l v := integral_nonneg hG0
  have p2 : 0 ≤ ∫ F, G F ∂limitKernel h v := integral_nonneg hG0
  have := fin v hv
  have := (curveKernel_spec (l := l) sg hh v).1
  rw [Set.indicator_of_mem hv, value_ofReal _ hG hG0, value_ofReal _ hG hG0,
    ← ENNReal.ofReal_add p2 hε.le, ← ENNReal.ofReal_add p1 hε.le]
  exact ⟨ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal (by linarith)⟩

/-- A finite measure of a window, times a small enough shift, is below any `ε`. -/
private theorem value_small {m : ℝ≥0∞} (hm : m ≠ ∞) {ε : NNReal} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ * m ≤ ε := by
  have h0 : (0 : ℝ) < ε := by exact_mod_cast hε
  refine ⟨ε / (m.toReal + 1), by positivity, ?_⟩
  rw [← ENNReal.ofReal_toReal hm, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hm, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-! ### The two branches -/

/-- The scaled energy of the energy `±(B_h - h² v)` of §2.1 [sec:intro] is `v`. -/
private theorem value_coord_energy {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (v : ℝ) :
    branchCoord sg h (branchEnergy sg h v) = v := by
  have hsq : sg ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
  unfold branchCoord branchEnergy invDisorder
  rw [← mul_assoc sg sg, ← sq, hsq, one_mul, sub_sub_cancel, inv_mul_cancel_left₀ (by positivity)]

/-- `J_±(I)` of §2.1 [sec:intro] is open for open `I`. -/
private theorem value_branch_open {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) {I : Set ℝ}
    (hI : IsOpen I) : IsOpen (branchSet sg h I) := by
  have e : branchSet sg h I = (fun e => invDisorder h * (shiftedEdge h - sg * e)) ⁻¹' I :=
    Set.ext (mem_branchSet_iff hsg hh I)
  rw [e]
  exact hI.preimage (by fun_prop)

/-- `J_±(I)` of §2.1 [sec:intro] is bounded for bounded `I`. -/
private theorem value_branch_bdd {sg h : ℝ} {I : Set ℝ} (hI : Bornology.IsBounded I) :
    Bornology.IsBounded (branchSet sg h I) := by
  obtain ⟨r, hr⟩ := hI.subset_closedBall 0
  exact ((isCompact_closedBall (0 : ℝ) r).image (f := branchEnergy sg h)
    (by unfold branchEnergy; fun_prop)).isBounded.subset (Set.image_mono hr)

/-! ### The states of the tori with the mass at the origin -/

/-- The mean of the sum over the states of a torus with the mass at the origin is `ν(J)` of
(2.4) [eq:intensity]. -/
private theorem value_origin_total {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) :
    ∫⁻ V, torusSum M J (fun _ (ψ : Site l → ℂ) => ‖ψ 0‖ₑ ^ 2) V ∂noiseLaw l =
      (Space.torus l (NeZero.pos l)).total M J fun _ => 1 := by
  have h := lintegral_torusSum_site (l := l) hM hJ (g := fun _ _ => 1) measurable_const
    (fun _ _ _ _ => Eq.refl (1 : ℝ≥0∞)) (fun _ _ _ => Eq.refl (1 : ℝ≥0∞)) 0
  simp only [mul_one] at h
  exact h

/-- The mean of a mark of the curve over the states of a torus with the mass at the origin is the
integral of the kernel, by (69.4) [disp:limit:4] and translation invariance. -/
private theorem value_torus_side {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {J : Set ℝ} (hJ : MeasurableSet J) {G : Curve → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ V, torusSum (invDisorder h) (branchSet sg h J)
      (fun _ (ψ : Site l → ℂ) => ‖ψ 0‖ₑ ^ 2 * G (torusCurve h ψ)) V ∂noiseLaw l =
      ENNReal.ofReal (h ^ 2) * ∫⁻ v in J, ∫⁻ F, G F ∂curveKernel sg h l v := by
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have hJb := (measurableSet_branchSet_iff hsg hh J).2 hJ
  have hGc : Measurable fun p : ℝ × (Site l → ℂ) => G (torusCurve h p.2) :=
    hG.comp ((measurable_torusCurve hh).comp measurable_snd)
  have hmk : IsMark fun (_ : Site l → ℝ) (ψ : Site l → ℂ) => G (torusCurve h ψ) := {
    meas := hG.comp ((measurable_torusCurve hh).comp measurable_snd)
    phase := fun _ ψ c hc => congrArg G (torusCurve_congr h fun x => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]) }
  have e1 := lintegral_torusSum_site (l := l) hM hJb (g := fun _ ψ => G (torusCurve h ψ)) hGc
    (fun _ ψ c hc => hmk.phase 0 ψ c hc)
    (fun _ ψ a => congrArg G (torusCurve_shift hh ψ a)) 0
  have e2 := lintegral_kernelNu (l := l) hsg hh hJ hmk
  have hl : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have e3 : h ^ 2 * (((l : ℝ) * h) ^ 2)⁻¹ = ((l : ℝ) ^ 2)⁻¹ := by field_simp
  rw [e1]
  simp only [(curveKernel_spec (l := l) sg hh _).2 G hG]
  rw [e2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), e3, ENNReal.div_eq_inv_mul,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hl.le, ENNReal.ofReal_natCast]

/-! ### The total mass -/

/-- "For `H = 1` equality follows from strong resolvent convergence and `Σ_j w(f_j) = h⁻²` on the
tori", §69.4 [ss:limit:4]: `ν(J_±(J))` of the plane is `h²` times the integral over `J` of the mass
of the kernel at `s = ∞`. -/
private theorem value_mass {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) {S : Set ℝ}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (fin : ∀ v ∈ S, IsFiniteMeasure (limitKernel h v))
    (cont : ∀ G : Curve → ℝ, IsBLTest G → ContinuousOn (fun u => ∫ F, G F ∂limitKernel h u) S)
    (near : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (l : ℕ) [NeZero l], n₀ ≤ l → ∀ sg, IsEdgeSign sg →
      ∀ v ∈ S, ∀ G : Curve → ℝ, IsBLTest G →
        |∫ F, G F ∂curveKernel sg h l v - ∫ F, G F ∂limitKernel h v| ≤ ε)
    {J : Set ℝ} (hJ : MeasurableSet J) (hJS : J ⊆ S) :
    Space.plane.total (invDisorder h) (branchSet sg h J) (fun _ => 1) =
      ENNReal.ofReal (h ^ 2) * ∫⁻ v in J,
        S.indicator (fun v => ∫⁻ _F : Curve, ENNReal.ofReal 1 ∂limitKernel h v) v := by
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have hO := value_branch_open hsg hh hSo
  have hJb := (measurableSet_branchSet_iff hsg hh J).2 hJ
  have hsub : branchSet sg h J ⊆ branchSet sg h S := Set.image_mono hJS
  set f := S.indicator fun v => ∫⁻ _F : Curve, ENNReal.ofReal 1 ∂limitKernel h v with hf
  have hfm : Measurable f :=
    value_dens_meas hSo fin cont value_test_one fun _ => zero_le_one
  have hvol : volume (branchSet sg h J) ≠ ∞ :=
    ((value_branch_bdd hSb).subset hsub).measure_lt_top.ne
  have henergy : Measurable (branchEnergy sg h) := by
    unfold branchEnergy
    fun_prop
  have hcoord : Measurable (branchCoord sg h) := by
    unfold branchCoord
    fun_prop
  -- the torus totals
  have tor : ∀ (l : ℕ) (hl : 0 < l) (A : Set ℝ), MeasurableSet A →
      (Space.torus l hl).total (invDisorder h) A (fun _ => 1) = haveI : NeZero l := ⟨hl.ne'⟩
        ENNReal.ofReal (h ^ 2) * ∫⁻ v in branchEnergy sg h ⁻¹' A,
          ∫⁻ _F : Curve, ENNReal.ofReal 1 ∂curveKernel sg h l v := by
    intro l hl A hA
    have : NeZero l := ⟨hl.ne'⟩
    have := value_torus_side (l := l) hsg hh (J := branchEnergy sg h ⁻¹' A) (henergy hA)
      (G := fun _ => ENNReal.ofReal 1) measurable_const
    rw [branchSet_preimage hsg hh] at this
    rw [← this, ← value_origin_total hM hA]
    simp
  have conv : ∀ (A : Set ℝ) (w : ℝ → ℝ≥0∞), ∫⁻ e in A, w (branchCoord sg h e) =
      ENNReal.ofReal (h ^ 2) * ∫⁻ v in branchEnergy sg h ⁻¹' A, w v := by
    intro A w
    have := lintegral_branchSet hsg hh (branchEnergy sg h ⁻¹' A) fun e => w (branchCoord sg h e)
    rw [branchSet_preimage hsg hh] at this
    rw [this]
    simp only [value_coord_energy hsg hh]
  have pre : branchEnergy sg h ⁻¹' branchSet sg h J = J := by
    refine Set.preimage_image_eq J fun x y hxy => ?_
    have := congrArg (branchCoord sg h) hxy
    rwa [value_coord_energy hsg hh, value_coord_energy hsg hh] at this
  have inS : ∀ {A : Set ℝ}, A ⊆ branchSet sg h S → branchEnergy sg h ⁻¹' A ⊆ S := by
    intro A hA v hv
    have h1 : branchCoord sg h (branchEnergy sg h v) ∈ S :=
      (mem_branchSet_iff hsg hh S _).1 (hA hv)
    rwa [value_coord_energy hsg hh] at h1
  have e0 : ∫⁻ v in J, f v = ∫⁻ v in branchEnergy sg h ⁻¹' branchSet sg h J, f v := by rw [pre]
  rw [e0, ← conv _ f]
  have hfc : Measurable fun e => f (branchCoord sg h e) := hfm.comp hcoord
  -- finiteness on compact sets
  obtain ⟨n₁, hn₁⟩ := value_dens_near hh fin near one_pos
  have fbd : ∀ A : Set ℝ, MeasurableSet A → A ⊆ branchSet sg h S →
      ∫⁻ e in A, f (branchCoord sg h e) ≠ ∞ := by
    intro A hA hAS
    have hA' : volume A ≠ ∞ := ((value_branch_bdd hSb).subset hAS).measure_lt_top.ne
    refine ne_top_of_le_ne_top (b := 1 + ENNReal.ofReal 1 * volume A)
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA'⟩) ?_
    have hl : 0 < n₁ + 1 := by omega
    calc ∫⁻ e in A, f (branchCoord sg h e) = ENNReal.ofReal (h ^ 2) *
          ∫⁻ v in branchEnergy sg h ⁻¹' A, f v := conv A f
      _ ≤ ENNReal.ofReal (h ^ 2) * ∫⁻ v in branchEnergy sg h ⁻¹' A,
          (∫⁻ _F : Curve, ENNReal.ofReal 1 ∂curveKernel sg h (n₁ + 1) v + ENNReal.ofReal 1) := by
            refine mul_le_mul_right ?_ _
            refine setLIntegral_mono' (henergy hA) fun v hv => ?_
            exact (hn₁ (n₁ + 1) (by omega) sg hsg v (inS hAS hv) _ value_test_one
              fun _ => zero_le_one).2
      _ = (Space.torus (n₁ + 1) hl).total (invDisorder h) A (fun _ => 1) +
            ENNReal.ofReal 1 * volume A := by
          have e1 := conv A fun _ => ENNReal.ofReal 1
          rw [lintegral_const, Measure.restrict_apply_univ] at e1
          rw [lintegral_add_right _ measurable_const, mul_add, tor _ hl A hA, e1,
            lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := by gcongr; exact Space.total_le_one _ _ _
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨δ, hδ, hδε⟩ := value_small hvol hε
    obtain ⟨n₀, hn₀⟩ := value_dens_near hh fin near hδ
    refine (total_le_of_tori hM hO (w := fun e => f (branchCoord sg h e) + ENNReal.ofReal δ)
      (hfc.add_const _) (fun K hK hKS => ?_) n₀ (fun l hl hl' A hAS hA => ?_) hsub hJb).trans ?_
    · rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.add_ne_top.2 ⟨fbd K hK.measurableSet hKS,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne⟩
    · have : NeZero l := ⟨hl.ne'⟩
      rw [tor l hl A hA, conv A fun v => f v + ENNReal.ofReal δ]
      refine mul_le_mul_right ?_ _
      exact setLIntegral_mono' (henergy hA) fun v hv =>
        (hn₀ l hl' sg hsg v (inS hAS hv) _ value_test_one fun _ => zero_le_one).1
    · rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ]
      gcongr
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨δ, hδ, hδε⟩ := value_small hvol hε
    obtain ⟨n₀, hn₀⟩ := value_dens_near hh fin near hδ
    have := total_ge_of_tori hM hO (w := fun e => f (branchCoord sg h e) - ENNReal.ofReal δ)
      (hfc.sub_const _) n₀ (fun l hl hl' A hAS hA => ?_) hsub hJb
    · beta_reduce at this
      calc ∫⁻ e in branchSet sg h J, f (branchCoord sg h e)
          ≤ ∫⁻ e in branchSet sg h J, ((f (branchCoord sg h e) - ENNReal.ofReal δ) +
              ENNReal.ofReal δ) := lintegral_mono fun e => le_tsub_add
        _ = (∫⁻ e in branchSet sg h J, (f (branchCoord sg h e) - ENNReal.ofReal δ)) +
              ENNReal.ofReal δ * volume (branchSet sg h J) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const,
              Measure.restrict_apply_univ]
        _ ≤ _ := add_le_add this hδε
    · have : NeZero l := ⟨hl.ne'⟩
      rw [tor l hl A hA, conv A fun v => f v - ENNReal.ofReal δ]
      refine mul_le_mul_right ?_ _
      exact setLIntegral_mono' (henergy hA) fun v hv => tsub_le_iff_right.2
        (hn₀ l hl' sg hsg v (inS hAS hv) _ value_test_one fun _ => zero_le_one).2

/-- Under pure point spectrum the sum over the states with the mass at the origin has mean
`ν(J)`, "Stationarity converts the local weight into the scaled mass at the origin",
§69.4 [ss:limit:4]. -/
private theorem value_planeSum_one {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    (hloc : PlaneLocalized M J) :
    ∫⁻ ω, planeSum M J (fun _ ψ => ‖ψ 0‖ₑ ^ 2) ω ∂planeLaw =
      Space.plane.total M J fun _ => 1 := by
  rw [← Space.intensity_eq_total hM hJ (hloc.mono fun _ h => h.1) measurable_const]
  simp only [Space.intensity, mul_one]

/-- A simple pure point family on a set of energies is one on every subset, §69.2 [ss:limit:2]. -/
private theorem value_localized_mono {M : ℝ} {S T : Set ℝ} (h : PlaneLocalized M T)
    (hST : S ⊆ T) : PlaneLocalized M S := by
  filter_upwards [h] with ω hω
  exact ⟨hω.1.mono hST, fun e he => hω.2.1 e (hST he), fun e he => hω.2.2 e (hST he)⟩

/-- **The total mass of the kernel at `s = ∞`:** "For `H = 1` equality follows from strong resolvent
convergence and `Σ_j w(f_j) = h⁻²` on the tori", §69.4 [ss:limit:4]. For Borel windows in the
interior of the strip, at both edges. -/
theorem limitKernel_mass (hL : LastTest) (hG : GrowTest) : ∃ C₀ h₀ : ℝ, 2 * Real.pi ≤ C₀ ∧
    0 < h₀ ∧ h₀ ≤ 1 / 20 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ,
    MeasurableSet J → J ⊆ {v | |v| + 3 < C₀⁻¹ * Real.log (1 / h)} →
      ∫⁻ v in J, limitKernel h v Set.univ = ENNReal.ofReal (h ^ 2)⁻¹ *
        ∫⁻ ω, planeSum (invDisorder h) (branchSet sg h J) (fun _ ψ => ‖ψ 0‖ₑ ^ 2) ω
          ∂planeLaw := by
  obtain ⟨C₀, h₀, a1, a2, a3, H⟩ := value_mesh hL hG
  refine ⟨C₀, h₀, a1, a2, a3, fun h hh hhh sg hsg J hJ hJS => ?_⟩
  obtain ⟨hSo, hSb, fin, cont, near, loc, -⟩ := H h hh hhh _ rfl
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have hJb := (measurableSet_branchSet_iff hsg hh J).2 hJ
  rw [value_planeSum_one hM hJb (value_localized_mono (loc sg hsg) (Set.image_mono hJS)),
    value_mass hsg hh hSo hSb fin cont near hJ hJS, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one,
    one_mul]
  refine setLIntegral_congr_fun hJ fun v hv => ?_
  rw [Set.indicator_of_mem (hJS hv), lintegral_one]

/-! ### The tests of the curve -/

/-- "Fatou with the fixed local weight `w` bounds the plane integral by the limit of torus
integrals", §69.4 [ss:limit:4], on all Borel windows in `S`. -/
private theorem value_plane_le {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) {S : Set ℝ}
    (hSo : IsOpen S) (fin : ∀ v ∈ S, IsFiniteMeasure (limitKernel h v))
    (cont : ∀ G : Curve → ℝ, IsBLTest G → ContinuousOn (fun u => ∫ F, G F ∂limitKernel h u) S)
    (near : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (l : ℕ) [NeZero l], n₀ ≤ l → ∀ sg, IsEdgeSign sg →
      ∀ v ∈ S, ∀ G : Curve → ℝ, IsBLTest G →
        |∫ F, G F ∂curveKernel sg h l v - ∫ F, G F ∂limitKernel h v| ≤ ε)
    (tight : ToriTight (invDisorder h) (branchSet sg h S))
    {G : Curve → ℝ} (hG : IsBLTest G) (hG0 : ∀ F, 0 ≤ G F) {J : Set ℝ} (hJ : MeasurableSet J)
    (hJS : J ⊆ S) :
    ∫⁻ ω, planeSum (invDisorder h) (branchSet sg h J)
      (fun _ ψ => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (G (planeCurve h ψ))) ω ∂planeLaw ≤
        ENNReal.ofReal (h ^ 2) * ∫⁻ v in J,
          S.indicator (fun v => ∫⁻ F, ENNReal.ofReal (G F) ∂limitKernel h v) v := by
  have hGm : Measurable fun F => ENNReal.ofReal (G F) :=
    hG.lip.continuous.measurable.ennreal_ofReal
  have hfm := value_dens_meas hSo fin cont hG hG0
  set f := S.indicator fun v => ∫⁻ F, ENNReal.ofReal (G F) ∂limitKernel h v with hf
  obtain ⟨ρ, hρ, hρ'⟩ := plane_measure hsg hh
  -- the plane sums of the test as a measure on the scaled energies
  set μ : Measure ℝ := (ρ.withDensity fun p => ENNReal.ofReal (G p.2)).map Prod.fst with hμ
  have hμv : ∀ A : Set ℝ, MeasurableSet A → μ A = ENNReal.ofReal (h ^ 2)⁻¹ *
      ∫⁻ ω, planeSum (invDisorder h) (branchSet sg h A)
        (fun _ ψ => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (G (planeCurve h ψ))) ω ∂planeLaw := by
    intro A hA
    rw [hμ, Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
      ← Set.prod_univ]
    exact hρ' A hA _ hGm
  have hle : μ J ≤ volume.withDensity f J := by
    refine measure_le_of_Ioo hSo (fun K hK hKS => ?_) (fun a b _ hab => ?_) hJS hJ
    · obtain ⟨C, hC⟩ := (hK.image_of_continuousOn ((cont G hG).mono hKS)).isBounded.bddAbove
      rw [withDensity_apply _ hK.measurableSet]
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal C * volume K)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne) ?_
      refine (setLIntegral_mono' hK.measurableSet fun v hv => ?_).trans_eq
        (setLIntegral_const K (ENNReal.ofReal C))
      have := fin v (hKS hv)
      rw [hf, Set.indicator_of_mem (hKS hv), value_ofReal _ hG hG0]
      exact ENNReal.ofReal_le_ofReal (hC ⟨v, hv, rfl⟩)
    · have hIS : Set.Ioo a b ⊆ S := Set.Ioo_subset_Icc_self.trans hab
      have hvol : volume (Set.Ioo a b) ≠ ∞ := measure_Ioo_lt_top.ne
      rw [hμv _ measurableSet_Ioo, withDensity_apply _ measurableSet_Ioo]
      refine (mul_le_mul_right (plane_open_le hsg hh tight isOpen_Ioo hIS
        (Metric.isBounded_Ioo a b) hG hG0) _).trans ?_
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨δ, hδ, hδε⟩ := value_small hvol hε
      obtain ⟨n₀, hn₀⟩ := value_dens_near hh fin near hδ
      have bd : ∀ᶠ l : ℕ in atTop, ∫⁻ V, torusSum (invDisorder h) (branchSet sg h (Set.Ioo a b))
          (fun _ (ψ : Site (l + 1) → ℂ) => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (G (torusCurve h ψ))) V
            ∂noiseLaw (l + 1) ≤
          ENNReal.ofReal (h ^ 2) * ((∫⁻ v in Set.Ioo a b, f v) + ε) := by
        filter_upwards [eventually_ge_atTop n₀] with l hl
        rw [value_torus_side hsg hh measurableSet_Ioo hGm]
        refine mul_le_mul_right ?_ _
        calc ∫⁻ v in Set.Ioo a b, ∫⁻ F, ENNReal.ofReal (G F) ∂curveKernel sg h (l + 1) v
            ≤ ∫⁻ v in Set.Ioo a b, (f v + ENNReal.ofReal δ) :=
              setLIntegral_mono' measurableSet_Ioo fun v hv =>
                (hn₀ (l + 1) (by omega) sg hsg v (hIS hv) G hG hG0).1
          _ = (∫⁻ v in Set.Ioo a b, f v) + ENNReal.ofReal δ * volume (Set.Ioo a b) := by
              rw [lintegral_add_right _ measurable_const, lintegral_const,
                Measure.restrict_apply_univ]
          _ ≤ _ := add_le_add le_rfl hδε
      have h1 := liminf_le_of_frequently_le' bd.frequently
      refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
        ENNReal.ofReal_one, one_mul]
  rw [hμv J hJ, withDensity_apply _ hJ] at hle
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hle _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]

/-- "Applying the same inequality to `1 - H` proves equality for every such mark",
§69.4 [ss:limit:4]: for a test `0 ≤ G ≤ 1` and a Borel window in `S`. -/
private theorem value_plane_eq {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) {S : Set ℝ}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (fin : ∀ v ∈ S, IsFiniteMeasure (limitKernel h v))
    (cont : ∀ G : Curve → ℝ, IsBLTest G → ContinuousOn (fun u => ∫ F, G F ∂limitKernel h u) S)
    (near : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (l : ℕ) [NeZero l], n₀ ≤ l → ∀ sg, IsEdgeSign sg →
      ∀ v ∈ S, ∀ G : Curve → ℝ, IsBLTest G →
        |∫ F, G F ∂curveKernel sg h l v - ∫ F, G F ∂limitKernel h v| ≤ ε)
    (loc : PlaneLocalized (invDisorder h) (branchSet sg h S))
    (tight : ToriTight (invDisorder h) (branchSet sg h S))
    {G : Curve → ℝ} (hG : IsBLTest G) (hG0 : ∀ F, 0 ≤ G F) {J : Set ℝ} (hJ : MeasurableSet J)
    (hJS : J ⊆ S) :
    ∫⁻ ω, planeSum (invDisorder h) (branchSet sg h J)
      (fun _ ψ => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (G (planeCurve h ψ))) ω ∂planeLaw =
        ENNReal.ofReal (h ^ 2) * ∫⁻ v in J,
          S.indicator (fun v => ∫⁻ F, ENNReal.ofReal (G F) ∂limitKernel h v) v := by
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have hJb := (measurableSet_branchSet_iff hsg hh J).2 hJ
  obtain ⟨hG', hG0'⟩ := value_test_compl hG hG0
  refine le_antisymm (value_plane_le hsg hh hSo fin cont near tight hG hG0 hJ hJS) ?_
  have a1 := value_plane_le hsg hh hSo fin cont near tight hG' hG0' hJ hJS
  have a2 := value_mass hsg hh hSo hSb fin cont near hJ hJS
  have nt : Space.plane.total (invDisorder h) (branchSet sg h J) (fun _ => 1) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Space.total_le_one _ _ _)
  rw [a2] at nt
  rw [← value_planeSum_one hM hJb (value_localized_mono loc (Set.image_mono hJS))] at a2
  have e : ∀ v, S.indicator (fun v => ∫⁻ _F : Curve, ENNReal.ofReal 1 ∂limitKernel h v) v =
      S.indicator (fun v => ∫⁻ F, ENNReal.ofReal (G F) ∂limitKernel h v) v +
        S.indicator (fun v => ∫⁻ F, ENNReal.ofReal (1 - G F) ∂limitKernel h v) v := by
    intro v
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, Set.indicator_of_mem hv,
        ← lintegral_add_left hG.lip.continuous.measurable.ennreal_ofReal]
      refine lintegral_congr fun F => ?_
      rw [← ENNReal.ofReal_add (hG0 F) (hG0' F), add_sub_cancel]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, Set.indicator_of_notMem hv,
        add_zero]
  simp only [e] at a2 nt
  rw [lintegral_add_left (value_dens_meas hSo fin cont hG hG0), mul_add] at a2 nt
  have a3 : ∫⁻ ω, planeSum (invDisorder h) (branchSet sg h J) (fun _ ψ => ‖ψ 0‖ₑ ^ 2) ω
        ∂planeLaw ≤
      ∫⁻ ω, planeSum (invDisorder h) (branchSet sg h J)
        (fun _ ψ => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (G (planeCurve h ψ))) ω ∂planeLaw +
      ∫⁻ ω, planeSum (invDisorder h) (branchSet sg h J)
        (fun _ ψ => ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (1 - G (planeCurve h ψ))) ω ∂planeLaw := by
    have hgm : Measurable fun p : ℝ × (Plane → ℂ) => ENNReal.ofReal (G (planeCurve h p.2)) :=
      (hG.lip.continuous.measurable.comp
        ((measurable_planeCurve hh).comp measurable_snd)).ennreal_ofReal
    have hph : ∀ (_ : ℝ) (ψ : Plane → ℂ) (c : ℂ), ‖c‖ = 1 →
        ENNReal.ofReal (G (planeCurve h (c • ψ))) = ENNReal.ofReal (G (planeCurve h ψ)) :=
      fun _ ψ c hc => congrArg (fun F => ENNReal.ofReal (G F)) (planeCurve_congr h fun x => by
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul])
    have mk := aemeasurable_planeSum hM 0 hJb
      (g := fun _ ψ => ENNReal.ofReal (G (planeCurve h ψ))) hgm hph
    rw [← lintegral_add_left' mk]
    refine lintegral_mono fun ω => ?_
    rw [planeSum, planeSum, planeSum, ← tsum_add]
    refine tsum_le_tsum fun e => iSup₂_le fun ψ hψ => ?_
    have split : ‖ψ 0‖ₑ ^ 2 = ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (G (planeCurve h ψ)) +
        ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (1 - G (planeCurve h ψ)) := by
      rw [← mul_add, ← ENNReal.ofReal_add (hG0 _) (hG0' _), add_sub_cancel, ENNReal.ofReal_one,
        mul_one]
    refine split.le.trans (add_le_add ?_ ?_)
    · exact le_iSup₂ (f := fun (ψ : Plane → ℂ)
        (_ : e ∈ branchSet sg h J ∧ PlaneState (invDisorder h) ω e ψ) =>
          ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (G (planeCurve h ψ))) ψ hψ
    · exact le_iSup₂ (f := fun (ψ : Plane → ℂ)
        (_ : e ∈ branchSet sg h J ∧ PlaneState (invDisorder h) ω e ψ) =>
          ‖ψ 0‖ₑ ^ 2 * ENNReal.ofReal (1 - G (planeCurve h ψ))) ψ hψ
  rw [a2] at a3
  have a4 := a3.trans (add_le_add le_rfl a1)
  exact (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.1 nt).2).1 a4

/-! ### The kernel of the plane -/

/-- **The kernel at `s = ∞` is the kernel of the plane,** end of §69.4 [ss:limit:4]: "equality of
measures on Borel windows. Stationarity converts the local weight into the scaled mass at the
origin." For Borel windows `J` in the interior of the strip, Borel tests `H ≥ 0` of the curve and
both edges, the integral of the kernel over `J` is the plane mean of `h⁻² Σ_{v_j ∈ J} |f_j(0)|²
H(F_{f_j})`; the family is measurable in the energy. The kernel does not depend on the edge. -/
theorem limitKernel_value (hL : LastTest) (hG : GrowTest) : ∃ C₀ h₀ : ℝ, 2 * Real.pi ≤ C₀ ∧
    0 < h₀ ∧ h₀ ≤ 1 / 20 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    (Measurable fun v : {v : ℝ // |v| + 3 < C₀⁻¹ * Real.log (1 / h)} => limitKernel h v) ∧
    ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J →
    J ⊆ {v | |v| + 3 < C₀⁻¹ * Real.log (1 / h)} → ∀ H : Curve → ℝ≥0∞, Measurable H →
      ∫⁻ v in J, ∫⁻ F, H F ∂limitKernel h v = ENNReal.ofReal (h ^ 2)⁻¹ *
        ∫⁻ ω, planeSum (invDisorder h) (branchSet sg h J)
          (fun _ ψ => ‖ψ 0‖ₑ ^ 2 * H (planeCurve h ψ)) ω ∂planeLaw := by
  obtain ⟨C₀, h₀, a1, a2, a3, H⟩ := value_mesh hL hG
  refine ⟨C₀, h₀, a1, a2, a3, fun h hh hhh => ?_⟩
  set S : Set ℝ := {v | |v| + 3 < C₀⁻¹ * Real.log (1 / h)} with hSd
  obtain ⟨hSo, hSb, fin, cont, near, loc, tight⟩ := H h hh hhh S hSd
  have km : Measurable fun v : S => limitKernel h v :=
    measurable_of_tests (fun t => fin _ t.property) fun G hG =>
      continuousOn_iff_continuous_domRestrict.1 (cont G hG)
  refine ⟨km, fun sg hsg J hJ hJS K hK => ?_⟩
  have hae : AEMeasurable (limitKernel h) (volume.restrict J) :=
    ((aemeasurable_restrict_iff_comap_subtype (f := limitKernel h) hSo.measurableSet).2
      km.aemeasurable).mono_set hJS
  obtain ⟨ρ, hρ, hρ'⟩ := plane_measure hsg hh
  set A : Measure Curve := (volume.restrict J).bind (limitKernel h) with hA
  set B : Measure Curve := (ρ.restrict (J ×ˢ Set.univ)).map Prod.snd with hB
  have Aval : ∀ T : Curve → ℝ≥0∞, Measurable T →
      ∫⁻ F, T F ∂A = ∫⁻ v in J, ∫⁻ F, T F ∂limitKernel h v := fun T hT =>
    Measure.lintegral_bind hae hT.aemeasurable
  have Bval : ∀ T : Curve → ℝ≥0∞, Measurable T → ∫⁻ F, T F ∂B = ENNReal.ofReal (h ^ 2)⁻¹ *
      ∫⁻ ω, planeSum (invDisorder h) (branchSet sg h J)
        (fun _ ψ => ‖ψ 0‖ₑ ^ 2 * T (planeCurve h ψ)) ω ∂planeLaw := by
    intro T hT
    rw [hB, lintegral_map hT measurable_snd]
    exact hρ' J hJ T hT
  have eqT : ∀ G : Curve → ℝ, IsBLTest G → (∀ F, 0 ≤ G F) →
      ∫⁻ F, ENNReal.ofReal (G F) ∂A = ∫⁻ F, ENNReal.ofReal (G F) ∂B := by
    intro G hG hG0
    have hGm : Measurable fun F => ENNReal.ofReal (G F) :=
      hG.lip.continuous.measurable.ennreal_ofReal
    rw [Aval _ hGm, Bval _ hGm,
      value_plane_eq hsg hh hSo hSb fin cont near (loc sg hsg) (tight sg hsg) hG hG0 hJ hJS,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one, one_mul]
    refine setLIntegral_congr_fun hJ fun v hv => ?_
    rw [Set.indicator_of_mem (hJS hv)]
  have : IsFiniteMeasure B := by
    rw [hB]
    infer_instance
  have : IsFiniteMeasure A := by
    refine ⟨?_⟩
    have := eqT _ value_test_one fun _ => zero_le_one
    simp only [ENNReal.ofReal_one, lintegral_one] at this
    rw [this]
    exact measure_lt_top _ _
  have pos : ∀ G : Curve → ℝ, IsBLTest G → (∀ F, 0 ≤ G F) → ∫ F, G F ∂A = ∫ F, G F ∂B := by
    intro G hG hG0
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hG0)
      hG.lip.continuous.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall hG0) hG.lip.continuous.aestronglyMeasurable, eqT G hG hG0]
  have hz : ∀ G : Curve → ℝ, IsBLTest G → ∫ F, G F ∂A = ∫ F, G F ∂B := by
    intro G hG
    have p1 := pos _ (value_test_half hG).1 (value_test_half hG).2
    have p2 := pos _ value_test_one fun _ => zero_le_one
    have e : ∀ (μ : Measure Curve) [IsFiniteMeasure μ], ∫ F, G F ∂μ =
        2 * ∫ F, (G F + 1) / 2 ∂μ - ∫ _F : Curve, (1 : ℝ) ∂μ := by
      intro μ _
      have hi : ∀ G : Curve → ℝ, IsBLTest G → Integrable G μ := fun G hG =>
        Integrable.of_bound hG.lip.continuous.aestronglyMeasurable 1
          (Eventually.of_forall hG.bound)
      rw [← integral_const_mul,
        ← integral_sub ((hi _ (value_test_half hG).1).const_mul 2) (hi _ value_test_one)]
      refine integral_congr_ae (Eventually.of_forall fun F => ?_)
      simp only
      ring
    rw [e A, e B, p1, p2]
  have hAB : A = B := by
    refine (blDist_metric A B B).2.2.2 (le_antisymm ?_ (blDist_metric A B B).1)
    refine (blDist_le_iff A B).2 fun G hG => ?_
    rw [hz G hG, sub_self, abs_zero]
  rw [← Aval K hK, hAB, Bval K hK]

end AndersonEdge
