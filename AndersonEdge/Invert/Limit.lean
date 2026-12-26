module

public import AndersonEdge.Count.Mass
public import AndersonEdge.Scaling.Law
public import AndersonEdge.Volume.Value

/-!
# The kernels of all spaces near the limit

The kernels on `𝒞` of the tori and of the plane under one name, their distance to the limit measure
`μ(v)` of §69.5 [ss:limit:5], and their values as sums over states.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The kernel on `𝒞` of a space at the mesh `h`: `μ_{h,s}(v)` on the torus of scaled side `s = lh`,
and the kernel at `s = ∞` on the plane, §69.4 [ss:limit:4]. -/
def Space.curveMeasure (X : Space) (sg h v : ℝ) : Measure Curve :=
  match X with
  | plane => limitKernel h v
  | torus l hl => haveI : NeZero l := ⟨hl.ne'⟩; curveKernel sg h l v

/-- The intensity (2.4) [eq:intensity] of the states with energy in `J`, weighted by a mark of the
concentration curve. -/
def Space.curveIntensity (X : Space) (h : ℝ) (J : Set ℝ) (H : Curve → ℝ≥0∞) : ℝ≥0∞ :=
  match X with
  | plane => ∫⁻ ω, planeSum (invDisorder h) J (fun _ ψ => ‖ψ 0‖ₑ ^ 2 * H (planeCurve h ψ)) ω
      ∂planeLaw
  | torus l hl =>
    haveI : NeZero l := ⟨hl.ne'⟩
    (∫⁻ ω, torusSum (l := l) (invDisorder h) J (fun _ ψ => H (torusCurve h ψ)) ω ∂noiseLaw l) /
      (l : ℝ≥0∞) ^ 2

/-! ### Auxiliary statements -/

/-- Below `R^{-A}`, with `A` large, the mesh is at most `h₀` and the energy `v` lies in the
logarithmic strip of §69.2 [ss:limit:2]. -/
private theorem limit_mesh_small {h R v A C₀ h₀ : ℝ} (hC₀ : 0 < C₀) (hh₀ : 0 < h₀)
    (hA : 2 * C₀ ≤ A) (hA' : -Real.log h₀ ≤ A) (hR : Real.exp (3 * (1 + |v|)) ≤ R) (hh : 0 < h)
    (hhR : h ≤ R ^ (-A)) : h ≤ h₀ ∧ |v| + 3 < C₀⁻¹ * Real.log (1 / h) := by
  have hv := abs_nonneg v
  have hR0 : 0 < R := (Real.exp_pos _).trans_le hR
  have hlogR : 3 * (1 + |v|) ≤ Real.log R := (Real.le_log_iff_exp_le hR0).2 hR
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have h1 : Real.log h ≤ -A * Real.log R := by
    rw [← Real.log_rpow hR0]
    exact Real.log_le_log hh hhR
  have h2 : A * (3 * (1 + |v|)) ≤ A * Real.log R := mul_le_mul_of_nonneg_left hlogR hA0.le
  constructor
  · refine (Real.log_le_log_iff hh hh₀).1 ?_
    nlinarith [mul_nonneg hA0.le hv]
  · have h3 : 2 * C₀ * (3 * (1 + |v|)) ≤ A * (3 * (1 + |v|)) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    have h4 : C₀ * (|v| + 3) < Real.log (1 / h) := by
      rw [one_div, Real.log_inv]
      nlinarith [mul_nonneg hC₀.le hv]
    rw [inv_mul_eq_div, lt_div_iff₀ hC₀, mul_comm]
    exact h4

/-- A Borel function of the curve, read at the curve of a torus state, is a mark,
§69.3 [ss:limit:3]. -/
private theorem limit_curve_mark {l : ℕ} [NeZero l] {h : ℝ} (hh : 0 < h) {H : Curve → ℝ≥0∞}
    (hH : Measurable H) :
    IsMark fun (_ : Site l → ℝ) (ψ : Site l → ℂ) => H (torusCurve h ψ) where
  meas := hH.comp ((measurable_torusCurve hh).comp measurable_snd)
  phase _ ψ c hc := congrArg H
    (torusCurve_congr h fun x => by rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul])

/-- A simple pure point family on a set of energies is one on every subset, §69.2 [ss:limit:2]. -/
private theorem limit_localized_mono {M : ℝ} {S T : Set ℝ} (h : PlaneLocalized M T)
    (hST : S ⊆ T) : PlaneLocalized M S := by
  filter_upwards [h] with ω hω
  exact ⟨hω.1.mono hST, fun e he => hω.2.1 e (hST he), fun e he => hω.2.2 e (hST he)⟩

/-- Under pure point spectrum the sum over the states of the mass at the origin has mean `ν(J)`,
(2.4) [eq:intensity]. -/
private theorem limit_planeSum_one {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    (hloc : PlaneLocalized M J) :
    ∫⁻ ω, planeSum M J (fun _ ψ => ‖ψ 0‖ₑ ^ 2) ω ∂planeLaw =
      Space.plane.total M J fun _ => 1 := by
  rw [← Space.intensity_eq_total hM hJ (hloc.mono fun _ h => h.1) measurable_const]
  simp only [Space.intensity, mul_one]

/-! ### The three statements -/

/-- **(69.6) [disp:limit:6] with one endpoint at the limit,** in the bounded-Lipschitz distance and
for all spaces at once: the kernels of the tori of scaled side at least `R` at both edges and of the
plane, at a mesh `h ≤ R^{-A}`, are within `C R^{-D}` of the limit measure `μ(v)` of
§69.5 [ss:limit:5]. The constant `C₂` of the range of the energy is chosen before the power `D`. -/
theorem limitLaw_near (hL : LastTest) (hG : GrowTest) : ∃ C₂ : ℝ, 3 ≤ C₂ ∧ ∀ D : ℝ, ∃ A C : ℝ,
    0 < A ∧ 0 < C ∧ ∀ h R v : ℝ, 0 < h → h ≤ R ^ (-A) → Real.exp (C₂ * (1 + |v|)) ≤ R →
    ∀ X : Space, X.SideGE (R / h) → ∀ sg, IsEdgeSign sg →
      IsFiniteMeasure (X.curveMeasure sg h v) ∧
        blDist (X.curveMeasure sg h v) (limitLaw v) ≤ C * R ^ (-D) := by
  obtain ⟨C₂, hC₂, Ht⟩ := limitLaw_rate hL hG
  obtain ⟨C₂', -, Hp⟩ := limitLaw_rate_plane hL hG
  obtain ⟨C₀, h₀, hC₀, hh₀, Hk⟩ := planeKernel_limit hL hG
  obtain ⟨hf, -⟩ := limitLaw_spec hL hG
  refine ⟨max C₂ C₂', hC₂.trans (le_max_left _ _), fun D => ?_⟩
  obtain ⟨A, C, hA, hC, Ht⟩ := Ht 0 D
  obtain ⟨A', C', -, -, Hp⟩ := Hp 0 D
  refine ⟨max (max A A') (max (2 * C₀) (-Real.log h₀)), max C C',
    lt_max_of_lt_left (lt_max_of_lt_left hA), lt_max_of_lt_left hC, ?_⟩
  intro h R v hh hhR hR X hX sg hsg
  have hv := abs_nonneg v
  have hR1 : 1 ≤ R :=
    (Real.one_le_exp (mul_nonneg (by linarith [le_max_left C₂ C₂']) (by positivity))).trans hR
  have low : ∀ x, x ≤ max (max A A') (max (2 * C₀) (-Real.log h₀)) → h ≤ R ^ (-x) := fun x hx =>
    hhR.trans (Real.rpow_le_rpow_of_exponent_le hR1 (neg_le_neg hx))
  have r1 : Real.exp (C₂ * (1 + |v|)) ≤ R :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans hR
  have r2 : Real.exp (C₂' * (1 + |v|)) ≤ R :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))).trans hR
  have hp : 0 ≤ R ^ (-D) := Real.rpow_nonneg (zero_le_one.trans hR1) _
  have := hf v
  cases X with
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    have hfin : IsFiniteMeasure (curveKernel sg h l v) := (curveKernel_spec sg hh v).1
    simp only [Space.curveMeasure]
    refine ⟨hfin, (blDist_le_iff (curveKernel sg h l v) (limitLaw v)).2 fun G hG' => ?_⟩
    have key := Ht R v h r1 hh (low A ((le_max_left _ _).trans (le_max_left _ _))) sg hsg l
      ((div_le_iff₀ hh).1 hX) G hG'
    rw [iteratedDeriv_zero, iteratedDeriv_zero] at key
    unfold curveMean limitMean at key
    exact key.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  | plane =>
    obtain ⟨s1, s2⟩ := limit_mesh_small (A := max (max A A') (max (2 * C₀) (-Real.log h₀)))
      (v := v) hC₀ hh₀ ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
      ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC₂ (by positivity))).trans r1) hh hhR
    have hK := Hk h hh s1
    have hfin : IsFiniteMeasure (limitKernel h v) := hK.finite v s2
    simp only [Space.curveMeasure]
    refine ⟨hfin, (blDist_le_iff (limitKernel h v) (limitLaw v)).2 fun G hG' => ?_⟩
    have key := Hp R v h r2 hh (low A' ((le_max_right _ _).trans (le_max_left _ _))) _ _ hK s2 G hG'
    rw [iteratedDeriv_zero, iteratedDeriv_zero] at key
    unfold limitMean at key
    exact key.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)

/-- (69.4) [disp:limit:4] integrated over a Borel window, for tori and for the plane: the kernel on
`𝒞` has the values of the sums over the states, and for the mark one the full intensity `ν` of
(2.4) [eq:intensity], end of §69.4 [ss:limit:4]. On the plane the window lies in the strip. -/
theorem curveMeasure_value (hL : LastTest) (hG : GrowTest) : ∃ C₀ h₀ : ℝ, 0 < C₀ ∧ 0 < h₀ ∧
    h₀ ≤ 1 / 20 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ sg, IsEdgeSign sg → ∀ X : Space, ∀ J : Set ℝ,
    MeasurableSet J → J ⊆ {v | |v| + 3 < C₀⁻¹ * Real.log (1 / h)} →
      (∀ H : Curve → ℝ≥0∞, Measurable H → ∫⁻ v in J, ∫⁻ F, H F ∂X.curveMeasure sg h v =
        ENNReal.ofReal (h ^ 2)⁻¹ * X.curveIntensity h (branchSet sg h J) H) ∧
      ∫⁻ v in J, X.curveMeasure sg h v Set.univ =
        ENNReal.ofReal (h ^ 2)⁻¹ * X.total (invDisorder h) (branchSet sg h J) fun _ => 1 := by
  obtain ⟨C₁, h₁, a1, a2, a3, H1⟩ := limitKernel_value hL hG
  obtain ⟨C₂, h₂, b1, b2, -, H2⟩ := strip_tight hL hG
  have p1 : 0 < C₁ := by linarith [Real.pi_pos]
  have p2 : 0 < C₂ := by linarith [Real.pi_pos]
  refine ⟨max C₁ C₂, min h₁ h₂, lt_max_of_lt_left p1, lt_min a2 b2, (min_le_left _ _).trans a3, ?_⟩
  intro h hh hhh sg hsg X J hJ hJs
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have h1 : h ≤ h₁ := hhh.trans (min_le_left _ _)
  have h2 : h ≤ h₂ := hhh.trans (min_le_right _ _)
  cases X with
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
    -- the factor `s⁻² = h⁻² l⁻²`
    have fac : ENNReal.ofReal (((l : ℝ) * h) ^ 2)⁻¹ =
        ENNReal.ofReal (h ^ 2)⁻¹ * ((l : ℝ≥0∞) ^ 2)⁻¹ := by
      rw [← ENNReal.ofReal_natCast (n := l), ← ENNReal.ofReal_pow hl0.le,
        ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
        mul_pow, mul_inv, mul_comm ((h ^ 2)⁻¹)]
    have key : ∀ H : Curve → ℝ≥0∞, Measurable H → ∫⁻ v in J, ∫⁻ F, H F ∂curveKernel sg h l v =
        ENNReal.ofReal (h ^ 2)⁻¹ * ((∫⁻ ω, torusSum (l := l) (invDisorder h) (branchSet sg h J)
          (fun _ ψ => H (torusCurve h ψ)) ω ∂noiseLaw l) / (l : ℝ≥0∞) ^ 2) := by
      intro H hH
      simp only [(curveKernel_spec (l := l) sg hh _).2 _ hH]
      rw [lintegral_kernelNu hsg hh hJ (limit_curve_mark hh hH), fac, ENNReal.div_eq_inv_mul,
        mul_assoc]
    simp only [Space.curveMeasure, Space.curveIntensity, Space.total, Space.intensity]
    refine ⟨key, ?_⟩
    have one := key (fun _ => 1) measurable_const
    simp only [lintegral_one] at one
    exact one
  | plane =>
    have hlog : 0 ≤ Real.log (1 / h) :=
      Real.log_nonneg (by rw [le_div_iff₀ hh]; linarith [h1.trans a3])
    have s1 : J ⊆ {v | |v| + 3 < C₁⁻¹ * Real.log (1 / h)} := fun v hv => by
      have h3 : |v| + 3 < (max C₁ C₂)⁻¹ * Real.log (1 / h) := hJs hv
      exact h3.trans_le (mul_le_mul_of_nonneg_right (inv_anti₀ p1 (le_max_left _ _)) hlog)
    have s2 : J ⊆ {v | |v| + 3 ≤ C₂⁻¹ * Real.log (1 / h)} := fun v hv => by
      have h3 : |v| + 3 < (max C₁ C₂)⁻¹ * Real.log (1 / h) := hJs hv
      exact h3.le.trans (mul_le_mul_of_nonneg_right (inv_anti₀ p2 (le_max_right _ _)) hlog)
    have key := (H1 h hh h1).2 sg hsg J hJ s1
    simp only [Space.curveMeasure, Space.curveIntensity]
    refine ⟨key, ?_⟩
    have one := key (fun _ => 1) measurable_const
    simp only [lintegral_one, mul_one] at one
    refine one.trans (congrArg _ ?_)
    exact limit_planeSum_one hM ((measurableSet_branchSet_iff hsg hh J).2 hJ)
      (limit_localized_mono (H2 h hh h2 sg hsg).1 (Set.image_mono s2))

/-- The curve of a state against its radius: `|q(F_f) - h r(f)| ≤ 2h`, §69.3 [ss:limit:3], in the
sums over the states, for tests of the radius with values in `[0, ∞)`. -/
theorem curveIntensity_hit (X : Space) {h : ℝ} (hh : 0 < h) (J : Set ℝ) {φ : ℝ → ℝ}
    (hφ : LipschitzWith 1 φ) :
    X.curveIntensity h J (fun F => ENNReal.ofReal (φ F.hit - 2 * h)) ≤
        X.intensity (invDisorder h) J (fun _ r => ENNReal.ofReal (φ (h * r))) ∧
      X.intensity (invDisorder h) J (fun _ r => ENNReal.ofReal (φ (h * r))) ≤
        X.curveIntensity h J fun F => ENNReal.ofReal (φ F.hit + 2 * h) := by
  -- the two one-sided bounds for one state with first level `q` and radius `r`
  have key : ∀ (r : ℕ) (q : ℝ), h * r ≤ q + 3 / 2 * h → q ≤ h * r + h / 2 →
      ENNReal.ofReal (φ q - 2 * h) ≤ ENNReal.ofReal (φ (h * r)) ∧
        ENNReal.ofReal (φ (h * r)) ≤ ENNReal.ofReal (φ q + 2 * h) := by
    intro r q h1 h2
    have h3 := hφ.dist_le_mul q (h * r)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h3
    have h4 : |q - h * r| ≤ 2 * h := abs_le.2 ⟨by linarith, by linarith⟩
    have h5 := abs_le.1 (h3.trans h4)
    exact ⟨ENNReal.ofReal_le_ofReal (by linarith [h5.2]),
      ENNReal.ofReal_le_ofReal (by linarith [h5.1])⟩
  cases X with
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    simp only [Space.curveIntensity, Space.intensity]
    constructor <;> refine ENNReal.div_le_div_right (lintegral_mono fun ω =>
      tsum_le_tsum fun e => iSup_mono fun ψ => iSup_mono fun hψ => ?_) _
    · obtain ⟨q1, q2⟩ := torusCurve_hit hh hψ.2.2
      exact (key _ _ q1 q2).1
    · obtain ⟨q1, q2⟩ := torusCurve_hit hh hψ.2.2
      exact (key _ _ q1 q2).2
  | plane =>
    simp only [Space.curveIntensity, Space.intensity]
    constructor <;> refine lintegral_mono fun ω =>
      tsum_le_tsum fun e => iSup_mono fun ψ => iSup_mono fun hψ => mul_le_mul_right ?_ _
    · obtain ⟨q1, q2⟩ := planeCurve_hit hh hψ.2.2
      exact (key _ _ q1 q2).1
    · obtain ⟨q1, q2⟩ := planeCurve_hit hh hψ.2.2
      exact (key _ _ q1 q2).2

end AndersonEdge
