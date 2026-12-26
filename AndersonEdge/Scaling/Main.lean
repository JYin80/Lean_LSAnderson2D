module

public import AndersonEdge.Scaling.Density
public import AndersonEdge.Strip.Main
public import AndersonEdge.Volume.Value

/-!
# The density at small disorder

(2.11) [eq:E] and Theorem 3 [th:density] under the premises of §65.5 [ss:last-scale:5] and
§66.3 [ss:growing:3].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### The range of the energies -/

/-- The choice of the size `R = L^θ` and of the strip `|v| ≤ b₀ log L`: the mesh `L⁻¹` is at most
`R^{-A}`, the energies satisfy `e^{C₂(1+|v|)} ≤ R`, and `R⁻¹` is at most `L^{-θ/2}` times the lower
bound `c e^{-C|v|}` of (69.1) [disp:limit:1], up to the factor `c⁻¹`. -/
private theorem physical_range {C₂ A c C : ℝ} (hC₂ : 0 < C₂) (hA : 0 < A) (hc : 0 < c)
    (hC : 0 < C) : ∃ b₁ θ L₁ : ℝ, 0 < b₁ ∧ 0 < θ ∧ 1 < L₁ ∧ ∀ b₀ : ℝ, 0 < b₀ → b₀ ≤ b₁ →
      ∀ L : ℝ, L₁ ≤ L → L ^ θ ≤ L ∧ L⁻¹ ≤ (L ^ θ) ^ (-A) ∧ ∀ v : ℝ, |v| ≤ b₀ * Real.log L →
        Real.exp (C₂ * (1 + |v|)) ≤ L ^ θ ∧
          (L ^ θ) ^ (-(1 : ℝ)) ≤ c⁻¹ * L ^ (-(θ / 2)) * (c * Real.exp (-(C * |v|))) := by
  have hm : 0 < max A 1 := lt_max_of_lt_left hA
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / max A 1 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by rw [hθ]; exact (div_le_one hm).2 (le_max_right _ _)
  have hθA : θ * A ≤ 1 := by
    rw [hθ, one_div_mul_eq_div]
    exact (div_le_one hm).2 (le_max_left _ _)
  refine ⟨min (θ / (2 * C₂)) (θ / (2 * C)), θ, Real.exp (2 * C₂ / θ), by positivity, hθ0,
    Real.one_lt_exp_iff.2 (by positivity), fun b₀ hb hb1 L hL => ?_⟩
  have hL0 : 0 < L := (Real.exp_pos _).trans_le hL
  have hlog : 2 * C₂ / θ ≤ Real.log L := (Real.le_log_iff_exp_le hL0).2 hL
  have hL1 : 1 ≤ L := (Real.one_le_exp (by positivity)).trans hL
  refine ⟨?_, ?_, fun v hv => ⟨?_, ?_⟩⟩
  · calc L ^ θ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hθ1
      _ = L := Real.rpow_one L
  · rw [← Real.rpow_mul hL0.le, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  · rw [Real.rpow_def_of_pos hL0]
    refine Real.exp_le_exp.2 ?_
    have h1 : b₀ * (2 * C₂) ≤ θ := (le_div_iff₀ (by positivity)).1 (hb1.trans (min_le_left _ _))
    have h2 : 2 * C₂ ≤ Real.log L * θ := (div_le_iff₀ hθ0).1 hlog
    have h3 : C₂ * |v| ≤ C₂ * (b₀ * Real.log L) := by gcongr
    have h4 : b₀ * (2 * C₂) * Real.log L ≤ θ * Real.log L :=
      mul_le_mul_of_nonneg_right h1 (Real.log_nonneg hL1)
    linarith
  · have h1 : b₀ * (2 * C) ≤ θ := (le_div_iff₀ (by positivity)).1 (hb1.trans (min_le_right _ _))
    have e : c⁻¹ * L ^ (-(θ / 2)) * (c * Real.exp (-(C * |v|))) =
        L ^ (-(θ / 2)) * Real.exp (-(C * |v|)) := by field_simp
    rw [e, ← Real.rpow_mul hL0.le, Real.rpow_def_of_pos hL0, Real.rpow_def_of_pos hL0,
      ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : C * |v| ≤ C * (b₀ * Real.log L) := by gcongr
    have h4 : b₀ * (2 * C) * Real.log L ≤ θ * Real.log L :=
      mul_le_mul_of_nonneg_right h1 (Real.log_nonneg hL1)
    linarith

/-! ### The density with respect to the physical energy -/

/-- The constant `1` is a test of the bounded-Lipschitz distance, §69.4 [ss:limit:4]. -/
private theorem physical_one_test : IsBLTest fun _ : Curve => (1 : ℝ) :=
  ⟨fun _ => abs_one.le, (LipschitzWith.const 1).weaken zero_le_one⟩

/-- The mass of a finite measure on `𝒞` is its integral of the constant `1`. -/
private theorem physical_mass (μ : Measure Curve) [IsFiniteMeasure μ] :
    μ Set.univ = ENNReal.ofReal (∫ _ : Curve, (1 : ℝ) ∂μ) := by
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The count per unit scaled area of §9 [density] at the indicator of `I` is `h⁻²` times the
mean spectral mass of the physical set of `I`. -/
private theorem physical_indicator {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (X : Space)
    {I : Set ℝ} (hI : MeasurableSet I) :
    edgeTotal X sg h (I.indicator 1) = ENNReal.ofReal (invDisorder h) *
      X.total (invDisorder h) (branchSet sg h I) (fun _ => 1) := by
  have hJ : MeasurableSet (branchSet sg h I) := (measurableSet_branchSet_iff hsg hh I).2 hI
  have e : (fun E => I.indicator (1 : ℝ → ℝ≥0∞) (edgeCoord sg h E)) =
      (branchSet sg h I).indicator 1 := by
    funext E
    have h1 : E ∈ branchSet sg h I ↔ edgeCoord sg h E ∈ I := by
      rw [edgeCoord]
      exact mem_branchSet_iff hsg hh I E
    by_cases hE : E ∈ branchSet sg h I
    · rw [Set.indicator_of_mem hE, Set.indicator_of_mem (h1.1 hE), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem hE, Set.indicator_of_notMem fun h2 => hE (h1.2 h2)]
  obtain ⟨d, -, -, hd⟩ := X.exists_density (M := invDisorder h) (by unfold invDisorder; positivity)
  rw [edgeTotal, e, hd _ _ hJ measurable_const,
    hd _ _ MeasurableSet.univ (measurable_one.indicator hJ), Measure.restrict_univ,
    ← lintegral_indicator hJ]
  refine congrArg (ENNReal.ofReal (invDisorder h) * ·) (lintegral_congr fun E => ?_)
  by_cases hE : E ∈ branchSet sg h I
  · rw [Set.indicator_of_mem hE, Set.indicator_of_mem hE, Pi.one_apply]
  · rw [Set.indicator_of_notMem hE, Set.indicator_of_notMem hE, zero_mul]

/-- On a torus the mass of the kernel is the density of the mean spectral mass with respect to the
physical energy, for every Borel set of energies. -/
private theorem physical_torus {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {I : Set ℝ} (hI : MeasurableSet I) :
    (Space.torus l (NeZero.pos l)).total (invDisorder h) (branchSet sg h I) (fun _ => 1) =
      ENNReal.ofReal (h ^ 2) *
        ∫⁻ v in I, ENNReal.ofReal (curveMean sg h l (fun _ => 1) v) := by
  have h1 := curveKernel_total (l := l) hsg hh (measurable_one.indicator hI)
  have e : ∫⁻ v, I.indicator (1 : ℝ → ℝ≥0∞) v * curveKernel sg h l v Set.univ =
      ∫⁻ v in I, ENNReal.ofReal (curveMean sg h l (fun _ => 1) v) := by
    rw [← lintegral_indicator hI]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ I
    · have := (curveKernel_spec (l := l) sg hh v).1
      rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, Pi.one_apply, one_mul, curveMean,
        physical_mass]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, zero_mul]
  have hM : h ^ 2 * invDisorder h = 1 := by unfold invDisorder; field_simp
  rw [← e, h1, physical_indicator hsg hh _ hI, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    hM, ENNReal.ofReal_one, one_mul]

/-- On the plane the kernel at `s = ∞` of §69.4 [ss:limit:4] is a kernel in the sense of (69.6)
[disp:limit:6] on the logarithmic strip of §69.2 [ss:limit:2], and its mass is there the density of
the mean spectral mass with respect to the physical energy. -/
private theorem physical_plane (hL : LastTest) (hP : GrowTest) : ∃ C₀ h₀ : ℝ, 0 < C₀ ∧ 0 < h₀ ∧
    ∀ h : ℝ, 0 < h → h ≤ h₀ →
      IsPlaneKernel h {v | |v| + 3 < C₀⁻¹ * Real.log (1 / h)} (limitKernel h) ∧
      ∀ sg, IsEdgeSign sg → ∀ I : Set ℝ, MeasurableSet I →
        I ⊆ {v | |v| + 3 < C₀⁻¹ * Real.log (1 / h)} →
          Space.plane.total (invDisorder h) (branchSet sg h I) (fun _ => 1) =
            ENNReal.ofReal (h ^ 2) *
              ∫⁻ v in I, ENNReal.ofReal (∫ _ : Curve, (1 : ℝ) ∂limitKernel h v) := by
  obtain ⟨C₁, h₁, hC₁, hh₁, H₁⟩ := planeKernel_limit hL hP
  obtain ⟨C₂, h₂, hC₂, hh₂, -, H₂⟩ := limitKernel_mass hL hP
  obtain ⟨C₃, h₃, hC₃, hh₃, -, H₃⟩ := strip_tight hL hP
  have hC₂0 : 0 < C₂ := lt_of_lt_of_le (by positivity) hC₂
  have hC₃0 : 0 < C₃ := lt_of_lt_of_le (by positivity) hC₃
  refine ⟨max C₁ (max C₂ C₃), min (min h₁ 1) (min h₂ h₃), lt_max_of_lt_left hC₁,
    lt_min (lt_min hh₁ one_pos) (lt_min hh₂ hh₃), fun h hh hhh => ?_⟩
  have m₁ : h ≤ h₁ := hhh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have m₀ : h ≤ 1 := hhh.trans ((min_le_left _ _).trans (min_le_right _ _))
  have m₂ : h ≤ h₂ := hhh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have m₃ : h ≤ h₃ := hhh.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlog : 0 ≤ Real.log (1 / h) := Real.log_nonneg ((one_le_div hh).2 m₀)
  -- a smaller constant gives a larger strip
  have sub : ∀ C : ℝ, 0 < C → C ≤ max C₁ (max C₂ C₃) →
      ∀ v : ℝ, |v| + 3 < (max C₁ (max C₂ C₃))⁻¹ * Real.log (1 / h) →
        |v| + 3 < C⁻¹ * Real.log (1 / h) := fun C hC hle v hv =>
    hv.trans_le (mul_le_mul_of_nonneg_right (inv_anti₀ hC hle) hlog)
  have s₁ := sub C₁ hC₁ (le_max_left _ _)
  have s₂ := sub C₂ hC₂0 ((le_max_left _ _).trans (le_max_right _ _))
  have s₃ := sub C₃ hC₃0 ((le_max_right _ _).trans (le_max_right _ _))
  have hk := H₁ h hh m₁
  refine ⟨⟨fun v hv => hk.finite v (s₁ v hv), fun G hG => (hk.smooth G hG).mono s₁,
    fun m sg hsg G hG v hv => hk.limit m sg hsg G hG v (s₁ v hv)⟩, fun sg hsg I hI hIs => ?_⟩
  have hloc : PlaneLocalized (invDisorder h) (branchSet sg h I) := by
    have hsub : branchSet sg h I ⊆ branchSet sg h {v | |v| + 3 ≤ C₃⁻¹ * Real.log (1 / h)} :=
      Set.image_mono fun v hv => (s₃ v (hIs hv)).le
    filter_upwards [(H₃ h hh m₃ sg hsg).1] with ω hω
    exact ⟨hω.1.mono hsub, fun E hE => hω.2.1 E (hsub hE), fun E hE => hω.2.2 E (hsub hE)⟩
  rw [planeKernel_total hh hsg hI hloc (H₂ h hh m₂ sg hsg I hI fun v hv => s₂ v (hIs hv))]
  refine congrArg (ENNReal.ofReal (h ^ 2) * ·) (setLIntegral_congr_fun hI fun v hv => ?_)
  have := hk.finite v (s₁ v (hIs hv))
  exact physical_mass _

/-! ### The main statements -/

/-- The length `L` is at most `λ⁻¹`, Theorem 2 [th:law]. -/
private theorem physical_size (X : Space) (lam : ℝ) : X.sizeL lam ≤ lam⁻¹ := by
  cases X with
  | plane => rw [Space.sizeL]
  | torus l hl => rw [Space.sizeL]; exact min_le_left _ _

/-- **(2.11) [eq:E]**: on the logarithmic strip the scaled intensity has a continuous density with
relative error `C L^{-η}`, on the plane and on tori, at both edges. -/
theorem density_physical (hL : LastTest) (hP : GrowTest) {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) :
    ∃ b₀ η C L₀ : ℝ, 0 < b₀ ∧ 0 < η ∧ 0 < C ∧ 1 < L₀ ∧ ∀ lam : ℝ, 0 < lam → ∀ sg, IsEdgeSign sg →
      ∀ X : Space, L₀ ≤ X.sizeL lam →
      let S := Set.Icc (-(b₀ * Real.log (X.sizeL lam))) (b₀ * Real.log (X.sizeL lam))
      ∃ ρlam : ℝ → ℝ, ContinuousOn ρlam S ∧
        (∀ I ⊆ S, MeasurableSet I → X.total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) =
          ENNReal.ofReal (lam ^ 2) * ∫⁻ v in I, ENNReal.ofReal (ρlam v)) ∧
        ∀ v ∈ S, |ρlam v - ρ v| ≤ C * X.sizeL lam ^ (-η) * ρ v := by
  -- the mass of the limiting intensity is the density
  have hmass : ∀ v, limitMean (fun _ => 1) v = ρ v := fun v => by
    have := (limitLaw_spec hL hP).1 v
    have h1 := limitLaw_mass hL hP hρ v
    rw [physical_mass] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => zero_le_one)
      ((edgeDensity_bounds hρ).2.2 v).1.le).1 h1
  -- the constants
  obtain ⟨c, Cρ, hc, hCρ, hlow⟩ := edgeDensity_ge hρ
  obtain ⟨C₂, hC₂, h1⟩ := limitLaw_rate hL hP
  obtain ⟨A, C, hA, hC, h1⟩ := h1 0 1
  obtain ⟨C₂', hC₂', h2⟩ := limitLaw_rate_plane hL hP
  obtain ⟨A', C', hA', hC', h2⟩ := h2 0 1
  obtain ⟨C₄, h₄, hC₄, hh₄, hpl⟩ := physical_plane hL hP
  obtain ⟨b₁, θ, L₁, hb₁, hθ, hL₁, hr⟩ := physical_range (C₂ := max C₂ C₂') (A := max A A')
    (lt_max_of_lt_left (by linarith)) (lt_max_of_lt_left hA) hc hCρ
  have hb₀ : 0 < min b₁ (1 / (2 * C₄)) := lt_min hb₁ (by positivity)
  refine ⟨min b₁ (1 / (2 * C₄)), θ / 2, max C C' * c⁻¹,
    max (max L₁ (Real.exp (8 * C₄))) h₄⁻¹, hb₀, by positivity,
    mul_pos (lt_max_of_lt_left hC) (inv_pos.2 hc), lt_max_of_lt_left (lt_max_of_lt_left hL₁), ?_⟩
  intro h hh sg hsg X hX S
  have hLh := physical_size X h
  obtain ⟨L, hLd⟩ : ∃ L, L = X.sizeL h := ⟨_, rfl⟩
  have hSd : ∀ v ∈ S, |v| ≤ min b₁ (1 / (2 * C₄)) * Real.log L := fun v hv => by
    rw [hLd]; exact abs_le.2 hv
  rw [← hLd] at hX hLh ⊢
  have hL1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hL2 : Real.exp (8 * C₄) ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hL3 : h₄⁻¹ ≤ L := (le_max_right _ _).trans hX
  have hL0 : 0 < L := by linarith
  have hhL : h ≤ L⁻¹ := (le_inv_comm₀ hL0 hh).1 hLh
  obtain ⟨r1, r2, r3⟩ := hr _ hb₀ (min_le_left _ _) L hL1
  have hR1 : 1 ≤ L ^ θ := Real.one_le_rpow (by linarith) hθ.le
  -- division by the density
  have err : ∀ x C₁ v : ℝ, C₁ ≤ max C C' → v ∈ S →
      |x - limitMean (fun _ => 1) v| ≤ C₁ * (L ^ θ) ^ (-(1 : ℝ)) →
        |x - ρ v| ≤ max C C' * c⁻¹ * L ^ (-(θ / 2)) * ρ v := by
    intro x C₁ v h0 hv h3
    rw [hmass] at h3
    have hm : 0 ≤ max C C' := hC.le.trans (le_max_left _ _)
    calc |x - ρ v| ≤ C₁ * (L ^ θ) ^ (-(1 : ℝ)) := h3
      _ ≤ max C C' * (c⁻¹ * L ^ (-(θ / 2)) * (c * Real.exp (-(Cρ * |v|)))) :=
        mul_le_mul h0 (r3 v (hSd v hv)).2 (by positivity) hm
      _ ≤ max C C' * (c⁻¹ * L ^ (-(θ / 2)) * ρ v) := by gcongr; exact hlow v
      _ = _ := by ring
  have hexp : ∀ v ∈ S, ∀ a ≤ max C₂ C₂', Real.exp (a * (1 + |v|)) ≤ L ^ θ := fun v hv a ha =>
    (Real.exp_le_exp.2 (by gcongr)).trans (r3 v (hSd v hv)).1
  have hmesh : ∀ a ≤ max A A', h ≤ (L ^ θ) ^ (-a) := fun a ha =>
    (hhL.trans r2).trans (Real.rpow_le_rpow_of_exponent_le hR1 (neg_le_neg ha))
  cases X with
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    have hside : L ≤ l * h := by rw [hLd, Space.sizeL]; exact min_le_right _ _
    refine ⟨curveMean sg h l fun _ => 1,
      (curveMean_smooth hsg hh physical_one_test).continuous.continuousOn,
      fun I _ hI => physical_torus hsg hh hI, fun v hv => err _ C v (le_max_left _ _) hv ?_⟩
    have h3 := h1 (L ^ θ) v h (hexp v hv _ (le_max_left _ _)) hh (hmesh _ (le_max_left _ _)) sg hsg
      l (r1.trans hside) _ physical_one_test
    rwa [iteratedDeriv_zero, iteratedDeriv_zero] at h3
  | plane =>
    have hLe : 1 / h = L := by rw [hLd, Space.sizeL, one_div]
    have hl8 : 8 * C₄ ≤ Real.log L := (Real.le_log_iff_exp_le hL0).2 hL2
    obtain ⟨hκ, hval⟩ := hpl h hh (hhL.trans (inv_le_of_inv_le₀ hh₄ hL3))
    have hSs : S ⊆ {v | |v| + 3 < C₄⁻¹ * Real.log (1 / h)} := fun v hv => by
      have h3 : 8 ≤ C₄⁻¹ * Real.log L := by
        rw [inv_mul_eq_div, le_div_iff₀ hC₄]
        exact hl8
      have h4 : min b₁ (1 / (2 * C₄)) * Real.log L ≤ 1 / (2 * C₄) * Real.log L :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      have h5 : 1 / (2 * C₄) * Real.log L = C₄⁻¹ * Real.log L / 2 := by field_simp
      rw [Set.mem_ofPred_eq, hLe]
      linarith [hSd v hv]
    refine ⟨fun v => ∫ _ : Curve, (1 : ℝ) ∂limitKernel h v,
      (hκ.smooth _ physical_one_test).continuousOn.mono hSs,
      fun I hI hIm => hval sg hsg I hIm (hI.trans hSs),
      fun v hv => err _ C' v (le_max_right _ _) hv ?_⟩
    have h3 := h2 (L ^ θ) v h (hexp v hv _ (le_max_right _ _)) hh (hmesh _ (le_max_right _ _)) _ _
      hκ (hSs hv) _ physical_one_test
    rwa [iteratedDeriv_zero, iteratedDeriv_zero] at h3

/-- **Theorem 3 [th:density]** under the premises of §65.5 [ss:last-scale:5] and
§66.3 [ss:growing:3]. -/
theorem density_holds (hL : LastTest) (hP : GrowTest) : DensityTarget := by
  obtain ⟨ρ, hρ, -⟩ := edgeDensity_unique
  obtain ⟨hmono, han, -, -, hexp⟩ := edgeDensity_shape hρ
  exact ⟨ρ, hρ, hmono, han, fun sg hsg f hf hs h0 => edgeDensity_vague hρ hsg hf hs h0, hexp,
    density_physical hL hP hρ, edgeDensity_outer hρ⟩

end AndersonEdge
