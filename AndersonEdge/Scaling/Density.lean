module

public import AndersonEdge.Heat.Total
public import AndersonEdge.Scaling.Law
public import AndersonEdge.Scaling.Outer

/-!
# The mass of the limiting intensity

`ρ(v) = μ(v)(1)` is the density of (2.10) [eq:D], and (69.1) [disp:limit:1].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

open Filter Topology

/-! ### The count per unit scaled area on a torus -/

/-- The energy coordinate of §9 [density] is that of (69.4) [disp:limit:4]. -/
private theorem density_coord (sg h e : ℝ) : edgeCoord sg h e = branchCoord sg h e := by
  simp only [edgeCoord, branchCoord]

/-- The normalization of (69.4) [disp:limit:4] on the torus of `l` sites: `(lh)⁻² = h⁻² l⁻²`. -/
private theorem density_side {l : ℕ} [NeZero l] {h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal ((l * h) ^ 2)⁻¹ =
      ENNReal.ofReal (invDisorder h) * ((l : ℝ≥0∞) ^ 2)⁻¹ := by
  have hl : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have hM : 0 ≤ invDisorder h := by unfold invDisorder; positivity
  rw [← ENNReal.ofReal_natCast l, ← ENNReal.ofReal_pow hl.le,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul hM]
  refine congrArg ENNReal.ofReal ?_
  rw [invDisorder, mul_pow, mul_inv, mul_comm]

/-- The total mass of the kernel is (69.4) [disp:limit:4] at the mark `1`. -/
private theorem density_kernel_one {l : ℕ} [NeZero l] (sg : ℝ) {h : ℝ} (hh : 0 < h) (v : ℝ) :
    curveKernel sg h l v Set.univ = kernelNu (l := l) sg h v fun _ _ => 1 := by
  rw [← lintegral_one, (curveKernel_spec (l := l) sg hh v).2 _ measurable_const]

/-- The mass of the kernel is the density in `v` of the count per unit scaled area of §9 [density],
from (69.4) [disp:limit:4]. -/
theorem curveKernel_total {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f v * curveKernel sg h l v Set.univ =
      edgeTotal (Space.torus l (NeZero.pos l)) sg h f := by
  have hmark : IsMark (l := l) fun (_ : Site l → ℝ) (_ : Site l → ℂ) => (1 : ℝ≥0∞) :=
    ⟨measurable_const, fun _ _ _ _ => by simp only⟩
  simp only [density_kernel_one sg hh]
  rw [lintegral_kernelNu_test hsg hh hf hmark, density_side hh, edgeTotal]
  simp only [Space.total, Space.intensity, density_coord, mul_one]
  rw [mul_assoc, ENNReal.div_eq_inv_mul]

/-! ### The identification of the mass -/

/-- The constant `1` is a test of the bounded-Lipschitz distance, §69.4 [ss:limit:4]. -/
private theorem density_one_test : IsBLTest fun _ : Curve => (1 : ℝ) :=
  ⟨fun _ => abs_one.le, (LipschitzWith.const 1).weaken zero_le_one⟩

/-- The mass of a finite measure on `𝒞` is its integral of the constant `1`. -/
private theorem density_integral_one (μ : Measure Curve) [IsFiniteMeasure μ] :
    ENNReal.ofReal (∫ _ : Curve, (1 : ℝ) ∂μ) = μ Set.univ := by
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- On a torus `∫ f dμ_h` of §9 [density] is the integral of `f` against the mass of the kernel. -/
private theorem density_torus {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (h0 : ∀ x, 0 ≤ f x) :
    edgeTotal (Space.torus l (NeZero.pos l)) sg h (fun v => ENNReal.ofReal (f v)) =
      ENNReal.ofReal (∫ v, f v * curveMean sg h l (fun _ => 1) v) := by
  have hc : Continuous (curveMean sg h l fun _ => 1) :=
    (curveMean_smooth hsg hh density_one_test).continuous
  have hi : Integrable fun v => f v * curveMean sg h l (fun _ => 1) v :=
    (hf.mul hc).integrable_of_hasCompactSupport hs.mul_right
  have hn : ∀ v, 0 ≤ f v * curveMean sg h l (fun _ => 1) v := fun v =>
    mul_nonneg (h0 v) (integral_nonneg fun _ => zero_le_one)
  rw [← curveKernel_total hsg hh hf.measurable.ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  refine lintegral_congr fun v => ?_
  have := (curveKernel_spec (l := l) sg hh v).1
  rw [ENNReal.ofReal_mul (h0 v), curveMean, density_integral_one]

/-- A size beyond a given bound at which `C R⁻¹` is at most `ε`. -/
private theorem density_size (a C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, a ≤ R ∧ 1 ≤ R ∧ C * R ^ (-(1 : ℝ)) ≤ ε := by
  have h : Tendsto (fun R : ℝ => C * R ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop one_pos).const_mul C
  obtain ⟨R, h1, h2⟩ := ((h.eventually_le_const hε).and (eventually_ge_atTop (max a 1))).exists
  exact ⟨R, (le_max_left _ _).trans h2, (le_max_right _ _).trans h2, h1⟩

/-- `∫ f(v) μ(v)(1) dv = ∫ f(v) ρ(v) dv` for continuous `f ≥ 0` of compact support: both are the
vague limit of (9.1) [disp:density:1], §69.5 [ss:limit:5]. -/
private theorem density_pairing (hL : LastTest) (hP : GrowTest) {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (h0 : ∀ x, 0 ≤ f x) :
    ∫ v, f v * limitMean (fun _ => 1) v = ∫ v, f v * ρ v := by
  have hgc : Continuous (limitMean fun _ => 1) :=
    ((limitLaw_spec hL hP).2 _ density_one_test).continuous
  have hρc : Continuous ρ := (edgeDensity_shape hρ).2.1.continuous
  have hρ0 : ∀ v, 0 ≤ ρ v := fun v => ((edgeDensity_bounds hρ).2.2 v).1.le
  obtain ⟨V, hV⟩ : ∃ V : ℝ, ∀ v, f v ≠ 0 → |v| ≤ V := by
    obtain ⟨V, hV⟩ := hs.isCompact.isBounded.exists_norm_le
    exact ⟨V, fun v hv => hV v (subset_tsupport _ hv)⟩
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hs
  have hI0 : 0 ≤ ∫ v, f v := integral_nonneg h0
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨C₂, hC₂, H⟩ := limitLaw_rate hL hP
  obtain ⟨A, C, -, hC, H⟩ := H 0 1
  obtain ⟨R, hR1, hR2, hR3⟩ := density_size (Real.exp (C₂ * (1 + V))) (C * ∫ v, f v) hε
  have hR0 : 0 < R := by linarith
  set I := ∫ v, f v * limitMean (fun _ => 1) v with hI
  have hIn : 0 ≤ I := integral_nonneg fun v =>
    mul_nonneg (h0 v) (integral_nonneg fun _ => zero_le_one)
  -- one mesh, all large sides
  have key : ∀ h : ℝ, 0 < h → h ≤ R ^ (-A) → ∀ l : ℕ, R / h ≤ (l + 1 : ℕ) →
      |(∫ v, f v * curveMean 1 h (l + 1) (fun _ => 1) v) - I| ≤ ε := by
    intro h hh hhA l hl
    have hc : Continuous (curveMean 1 h (l + 1) fun _ => 1) :=
      (curveMean_smooth (Or.inl rfl) hh density_one_test).continuous
    have i1 : Integrable fun v => f v * curveMean 1 h (l + 1) (fun _ => 1) v :=
      (hf.mul hc).integrable_of_hasCompactSupport hs.mul_right
    have i2 : Integrable fun v => f v * limitMean (fun _ => 1) v :=
      (hf.mul hgc).integrable_of_hasCompactSupport hs.mul_right
    rw [hI, ← integral_sub i1 i2]
    refine abs_integral_le_integral_abs.trans (le_trans ?_ hR3)
    have e : C * (∫ v, f v) * R ^ (-(1 : ℝ)) = ∫ v, f v * (C * R ^ (-(1 : ℝ))) := by
      rw [integral_mul_const]; ring
    rw [e]
    refine integral_mono (i1.sub i2).abs (hfi.mul_const _) fun v => ?_
    by_cases hv : f v = 0
    · simp [hv]
    beta_reduce
    rw [← mul_sub, abs_mul, abs_of_nonneg (h0 v)]
    refine mul_le_mul_of_nonneg_left ?_ (h0 v)
    have hC₂0 : 0 ≤ C₂ := by linarith
    have hRv : Real.exp (C₂ * (1 + |v|)) ≤ R :=
      (Real.exp_le_exp.2 (by gcongr; exact hV v hv)).trans hR1
    have := H R v h hRv hh hhA 1 (Or.inl rfl) (l + 1) ((div_le_iff₀ hh).1 hl) _ density_one_test
    rwa [iteratedDeriv_zero, iteratedDeriv_zero] at this
  -- the plane at one mesh, as the limit of tori of growing side
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hf
  have pl : ∀ h : ℝ, 0 < h → h ≤ R ^ (-A) →
      edgeTotal Space.plane 1 h (fun v => ENNReal.ofReal (f v)) ≤ ENNReal.ofReal (I + ε) ∧
        ENNReal.ofReal (I - ε) ≤ edgeTotal Space.plane 1 h (fun v => ENNReal.ofReal (f v)) := by
    intro h hh hhA
    have hb : ∀ x y, dist (Real.toNNReal (f x)) (Real.toNNReal (f y)) ≤ 2 * B := fun x y => by
      rw [NNReal.dist_eq, Real.coe_toNNReal _ (h0 x), Real.coe_toNNReal _ (h0 y)]
      have h1 := hB x
      have h2 := hB y
      rw [Real.norm_eq_abs, abs_le] at h1 h2
      rw [abs_le]; constructor <;> linarith [h0 x, h0 y]
    have h1 := edgeTotal_tendsto (sg := 1) (Or.inl rfl) hh
      (BoundedContinuousFunction.mkOfBound ⟨fun v => Real.toNNReal (f v), by fun_prop⟩ _ hb)
    have hev : ∀ᶠ l : ℕ in atTop, R / h ≤ (l + 1 : ℕ) := by
      obtain ⟨N, hN⟩ := exists_nat_ge (R / h)
      filter_upwards [eventually_ge_atTop N] with k hk
      exact hN.trans (by exact_mod_cast hk.trans (Nat.le_succ k))
    constructor
    · refine le_of_tendsto h1 (hev.mono fun l hl => ?_)
      refine (density_torus (l := l + 1) (Or.inl rfl) hh hf hs h0).le.trans
        (ENNReal.ofReal_le_ofReal ?_)
      linarith [(abs_le.1 (key h hh hhA l hl)).2]
    · refine ge_of_tendsto h1 (hev.mono fun l hl => ?_)
      refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        (density_torus (l := l + 1) (Or.inl rfl) hh hf hs h0).ge
      linarith [(abs_le.1 (key h hh hhA l hl)).1]
  -- the same plane values tend to the integral against the density
  have i3 : Integrable fun v => f v * ρ v :=
    (hf.mul hρc).integrable_of_hasCompactSupport hs.mul_right
  have hn : ∀ v, 0 ≤ f v * ρ v := fun v => mul_nonneg (h0 v) (hρ0 v)
  have lim : Tendsto (fun h : ℝ => edgeTotal Space.plane 1 h fun v => ENNReal.ofReal (f v))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (∫ v, f v * ρ v))) := by
    rw [ofReal_integral_eq_lintegral_ofReal i3 (ae_of_all _ hn)]
    simpa only [edgeTotal, edgeCoord] using edgeDensity_vague hρ (Or.inl rfl) hf hs h0
  have hIρ : 0 ≤ ∫ v, f v * ρ v := integral_nonneg hn
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ R ^ (-A) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (Real.rpow_pos_of_pos hR0 (-A)))] with h h1 h2
    exact ⟨h1, h2⟩
  have u1 := le_of_tendsto lim (hev.mono fun h hh => (pl h hh.1 hh.2).1)
  have u2 := ge_of_tendsto lim (hev.mono fun h hh => (pl h hh.1 hh.2).2)
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at u1
  rw [ENNReal.ofReal_le_ofReal_iff hIρ] at u2
  rw [Real.dist_eq, abs_le]; constructor <;> linarith

/-- The continuous functions `μ(v)(1)` and `ρ(v)` of `v` are equal, since their integrals against
all smooth functions of compact support agree, §69.5 [ss:limit:5]. -/
private theorem density_eq (hL : LastTest) (hP : GrowTest) {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) :
    (limitMean fun _ => 1) = ρ := by
  have hgc : Continuous (limitMean fun _ => 1) :=
    ((limitLaw_spec hL hP).2 _ density_one_test).continuous
  have hρc : Continuous ρ := (edgeDensity_shape hρ).2.1.continuous
  refine (Continuous.ae_eq_iff_eq volume hgc hρc).1 ?_
  refine ae_eq_of_integral_contDiff_smul_eq hgc.locallyIntegrable hρc.locallyIntegrable ?_
  intro g hg hs
  have hgcont : Continuous g := hg.continuous
  have hsp : HasCompactSupport fun x => max (g x) 0 :=
    hs.comp_left (g := fun t => max t 0) (max_self 0)
  have hsm : HasCompactSupport fun x => max (-g x) 0 :=
    hs.comp_left (g := fun t => max (-t) 0) (by simp)
  -- the positive and the negative part
  have split : ∀ u : ℝ → ℝ, Continuous u →
      ∫ x, g x • u x = (∫ x, max (g x) 0 * u x) - ∫ x, max (-g x) 0 * u x := fun u hu => by
    have i1 : Integrable fun x => max (g x) 0 * u x :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) hsp.mul_right
    have i2 : Integrable fun x => max (-g x) 0 * u x :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) hsm.mul_right
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [← sub_mul, max_zero_sub_eq_self, smul_eq_mul]
  have k1 := density_pairing hL hP hρ (f := fun x => max (g x) 0) (by fun_prop) hsp
    fun x => le_max_right _ _
  have k2 := density_pairing hL hP hρ (f := fun x => max (-g x) 0) (by fun_prop) hsm
    fun x => le_max_right _ _
  rw [split _ hgc, split _ hρc, k1, k2]

/-- **The identification of the mass, §69.5 [ss:limit:5]**: `μ(v)(1)` is the density `ρ(v)` of
(2.10) [eq:D], since both are continuous and have the same integrals against continuous functions of
compact support, (9.1) [disp:density:1]. -/
theorem limitLaw_mass (hL : LastTest) (hP : GrowTest) {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) (v : ℝ) :
    limitLaw v Set.univ = ENNReal.ofReal (ρ v) := by
  have := (limitLaw_spec hL hP).1 v
  rw [← density_integral_one (limitLaw v), ← congrFun (density_eq hL hP hρ) v, limitMean]

/-- **(69.1) [disp:limit:1]**: the mass of `μ(v)` is smooth in `v`, at least `c e^{-C|v|}`, and at
most `1/(4π)`, which is stronger than `C (1 + |v|)`. In particular the measures are not zero. -/
theorem limitLaw_mass_bounds (hL : LastTest) (hP : GrowTest) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v => (limitLaw v Set.univ).toReal) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ v : ℝ, c * Real.exp (-(C * |v|)) ≤
        (limitLaw v Set.univ).toReal ∧ (limitLaw v Set.univ).toReal ≤ 1 / (4 * Real.pi) := by
  obtain ⟨ρ, hρ, -⟩ := edgeDensity_unique
  have hb := (edgeDensity_bounds hρ).2.2
  have e : ∀ v, (limitLaw v Set.univ).toReal = ρ v := fun v => by
    rw [limitLaw_mass hL hP hρ v, ENNReal.toReal_ofReal (hb v).1.le]
  refine ⟨?_, ?_⟩
  · rw [funext e]
    exact contDiffOn_univ.1 ((edgeDensity_shape hρ).2.1.contDiffOn uniqueDiffOn_univ)
  · obtain ⟨c, C, hc, hC, h⟩ := edgeDensity_ge hρ
    exact ⟨c, C, hc, hC, fun v => by rw [e]; exact ⟨h v, (hb v).2.le⟩⟩

/-! ### The plane -/

/-- A family of kernels at `s = ∞` with a value formula gives the density of the plane: on an open
set of energies where the plane operator has pure point spectrum, `h² ∫_J κ(v)(1) dv` is the mean
spectral mass of `J` at the origin, end of §69.4 [ss:limit:4]. -/
theorem planeKernel_total {h : ℝ} (hh : 0 < h) {sg : ℝ} (hsg : IsEdgeSign sg) {J : Set ℝ}
    (hJ : MeasurableSet J) (hloc : PlaneLocalized (invDisorder h) (branchSet sg h J))
    {κ : ℝ → Measure Curve} (hv : ∫⁻ v in J, κ v Set.univ = ENNReal.ofReal (h ^ 2)⁻¹ *
      ∫⁻ ω, planeSum (invDisorder h) (branchSet sg h J) (fun _ ψ => ‖ψ 0‖ₑ ^ 2) ω ∂planeLaw) :
    Space.plane.total (invDisorder h) (branchSet sg h J) (fun _ => 1) =
      ENNReal.ofReal (h ^ 2) * ∫⁻ v in J, κ v Set.univ := by
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have hJ' : MeasurableSet (branchSet sg h J) := (measurableSet_branchSet_iff hsg hh J).2 hJ
  have hpp : ∀ᵐ ω ∂planeLaw, PurePointOn (branchSet sg h J) (planeKernel (invDisorder h) ω) :=
    hloc.mono fun _ h => h.1
  rw [← Space.intensity_eq_total hM hJ' hpp measurable_const, hv, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one,
    one_mul]
  simp only [Space.intensity, mul_one]

end AndersonEdge
