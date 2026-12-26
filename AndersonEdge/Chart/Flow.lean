module

public import AndersonEdge.Chart.Form
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The flow of a field that is holomorphic on a tube, §29.3

A vector field on `ℝ^ι` with a bounded holomorphic extension, together with its Gaussian divergence,
to a tube about a set of complex points; its flow from the real points, the group law, and the
change of the Gaussian law. The constants are powers of one number `Q` and do not depend on the
dimension. The centers of the tube are complex because the rotations of (29.6) [eq:P31] with a
complex angle are not close to real points.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid ProbabilityTheory Metric Set

noncomputable section

namespace AndersonEdge.Chart

variable {ι : Type} [Fintype ι]

/-- The open neighbourhood of radius `ρ` of a set of complex points. -/
def tube (S : Set (ι → ℂ)) (ρ : ℝ) : Set (ι → ℂ) := {Z | ∃ Z₀ ∈ S, vlen (Z - Z₀) < ρ}

/-- The real points of a set of complex points. -/
def rePts (S : Set (ι → ℂ)) : Set (ι → ℝ) := {X | cvec X ∈ S}

/-- The real field given by a field that is real at real points. -/
def reField (b : (ι → ℂ) → ι → ℂ) (X : ι → ℝ) (i : ι) : ℝ := (b (cvec X) i).re

/-- The working domain of §29.3 [sub:map-3]: `b` and the function `g` are holomorphic on the tube of
radius `1 / Q` about `S`, real at real points, and `b`, its Gaussian divergence and `g` are bounded
there by `Q`. -/
structure TubeField [DecidableEq ι] (Q : ℝ) (S : Set (ι → ℂ)) (b : (ι → ℂ) → ι → ℂ)
    (g : (ι → ℂ) → ℂ) : Prop where
  /-- The field is holomorphic. -/
  hol : DifferentiableOn ℂ b (tube S Q⁻¹)
  /-- The observed function is holomorphic. -/
  hol_obs : DifferentiableOn ℂ g (tube S Q⁻¹)
  /-- The bound of the field. -/
  bound : ∀ Z ∈ tube S Q⁻¹, vlen (b Z) ≤ Q
  /-- The bound of the Gaussian divergence. -/
  bound_div : ∀ Z ∈ tube S Q⁻¹, ‖holDiv b Z‖ ≤ Q
  /-- The bound of the observed function. -/
  bound_obs : ∀ Z ∈ tube S Q⁻¹, ‖g Z‖ ≤ Q
  /-- The field is real at real points. -/
  real : ∀ X ∈ rePts (tube S Q⁻¹), ∀ i, (b (cvec X) i).im = 0
  /-- The observed function is real at real points. -/
  real_obs : ∀ X ∈ rePts (tube S Q⁻¹), (g (cvec X)).im = 0

/-- The flow `Φ` of a real field from the points of `S'` for `|t| ≤ 1 / q`, §29.3 [sub:map-3]: the
equation, the displacement, the Lipschitz bound of the field along a path, and the group law from
the points of `S`. -/
structure RealFlow (q : ℝ) (S S' : Set (ι → ℝ)) (b : (ι → ℝ) → ι → ℝ) (Φ : ℝ → (ι → ℝ) → ι → ℝ) :
    Prop where
  /-- Joint measurability. -/
  meas : Measurable fun p : ℝ × (ι → ℝ) => Φ p.1 p.2
  /-- The start. -/
  zero : ∀ X ∈ S', Φ 0 X = X
  /-- The equation. -/
  deriv : ∀ X ∈ S', ∀ t : ℝ, |t| ≤ q⁻¹ → HasDerivAt (fun s => Φ s X) (b (Φ t X)) t
  /-- The displacement. -/
  disp : ∀ X ∈ S', ∀ t : ℝ, |t| ≤ q⁻¹ → vlen (Φ t X - X) ≤ q * |t|
  /-- The Lipschitz bound of the field along a path. -/
  lip : ∀ X ∈ S', ∀ s t : ℝ, |s| ≤ q⁻¹ → |t| ≤ q⁻¹ → vlen (b (Φ t X) - b (Φ s X)) ≤ q * |t - s|
  /-- The group law. -/
  group : ∀ X ∈ S, ∀ s t : ℝ, |s| + |t| ≤ q⁻¹ → Φ t (Φ s X) = Φ (s + t) X
  /-- Each flow map is one-to-one. -/
  inj : ∀ t : ℝ, |t| ≤ q⁻¹ → Set.InjOn (Φ t) S'

/-! ### The Gaussian density -/

private lemma flow_pi_density {ι : Type*} [Fintype ι] (g : ℝ → ℝ) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : Integrable g) :
    Measure.pi (fun _ : ι => volume.withDensity fun x => ENNReal.ofReal (g x)) =
      volume.withDensity fun z : ι → ℝ => ENNReal.ofReal (∏ i, g (z i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hpi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have key : (Set.univ.pi s).indicator (fun z : ι → ℝ => ENNReal.ofReal (∏ i, g (z i))) =
      fun z => ENNReal.ofReal (∏ i, (s i).indicator g (z i)) := by
    funext z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  have hint : ∀ i, Integrable ((s i).indicator g) := fun i => hgi.indicator (hs i)
  have hnn : ∀ i x, 0 ≤ (s i).indicator g x :=
    fun i x => Set.indicator_nonneg (fun y _ => hg0 y) x
  rw [withDensity_apply _ hpi, ← lintegral_indicator hpi, key,
    ← ofReal_integral_eq_lintegral_ofReal
      (show Integrable _ (volume : Measure (ι → ℝ)) from Integrable.fintype_prod hint)
      (Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => hnn i (z i)),
    integral_fintype_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hnn i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hint i) (Filter.Eventually.of_forall (hnn i))]
  congr 1
  funext x
  by_cases hx : x ∈ s i
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

private lemma flow_stdGauss (ι : Type*) [Fintype ι] :
    stdGauss ι = (volume : Measure (ι → ℝ)).withDensity
      fun X => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (X i)) := by
  rw [← flow_pi_density _ (gaussianPDFReal_nonneg 0 1) (integrable_gaussianPDFReal 0 1), stdGauss,
    gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rfl

private lemma flow_pdf_ratio {ι : Type*} [Fintype ι] (X Y : ι → ℝ) :
    ∏ i, gaussianPDFReal 0 1 (Y i) = (∏ i, gaussianPDFReal 0 1 (X i)) *
      Real.exp (((∑ i, X i ^ 2) - ∑ i, Y i ^ 2) / 2) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_div, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianPDFReal_def]
  simp only [mul_assoc, ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_one]
  ring

/-- The Gaussian law under a one-to-one differentiable map, §29.3 [sub:map-3]. -/
theorem stdGauss_image {A : Set (ι → ℝ)} (hA : MeasurableSet A)
    (f : (ι → ℝ) → ι → ℝ) (f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ)
    (hf : ∀ X ∈ A, HasFDerivWithinAt f (f' X) A X) (hi : Set.InjOn f A) :
    stdGauss ι (f '' A) = ∫⁻ X in A, ENNReal.ofReal
      (|(f' X).det| * Real.exp (((∑ i, X i ^ 2) - ∑ i, f X i ^ 2) / 2)) ∂stdGauss ι := by
  have hm : Measurable fun X : ι → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (X i)) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i))
  rw [flow_stdGauss, withDensity_apply' _ (f '' A),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA hf hi,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ hm _ hA
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine lintegral_congr fun X => ?_
  have h0 : 0 ≤ ∏ i, gaussianPDFReal 0 1 (X i) :=
    Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 _
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (abs_nonneg _),
    flow_pdf_ratio X (f X)]
  congr 1
  ring

/-! ### The determinant of a linear flow -/

/-- The derivative of the determinant along a linear equation. -/
private lemma flow_det_deriv [DecidableEq ι] {N : ℝ → Matrix ι ι ℝ} {A : Matrix ι ι ℝ} {s : Set ℝ}
    {t : ℝ} (h : ∀ i j, HasDerivWithinAt (fun r => N r i j) ((A * N t) i j) s t) :
    HasDerivWithinAt (fun r => (N r).det) (A.trace * (N t).det) s t := by
  let D : ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ :=
    ⟨(Matrix.detRowAlternating (n := ι) (R := ℝ)).toMultilinearMap, by
      change Continuous fun M : Matrix ι ι ℝ => M.det
      fun_prop⟩
  have h1 : HasDerivWithinAt (fun r i => N r i) (fun i => (A * N t) i) s t :=
    hasDerivWithinAt_pi.2 fun i => hasDerivWithinAt_pi.2 fun j => h i j
  have h2 : HasDerivWithinAt (fun r => (N r).det)
      (D.linearDeriv (fun i => N t i) fun i => (A * N t) i) s t :=
    (D.hasFDerivAt (fun i => N t i)).comp_hasDerivWithinAt t h1
  have h3 : D.linearDeriv (fun i => N t i) (fun i => (A * N t) i) = A.trace * (N t).det := by
    rw [ContinuousMultilinearMap.linearDeriv_apply, Matrix.trace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (A * N t) i = ∑ k, A i k • N t k := by
      funext j; simp [Matrix.mul_apply, Finset.sum_apply]
    have := Matrix.det_updateRow_sum (N t) i (A i)
    rw [e]
    exact this
  rwa [h3] at h2

/-! ### Cauchy bounds -/

section Cauchy
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

private lemma flow_cauchy {f : V → W} {c : V} {R C : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (ball c R)) (hb : ∀ z ∈ ball c R, ‖f z‖ ≤ C) :
    ‖fderiv ℂ f c‖ ≤ 2 * C / R :=
  Complex.norm_fderiv_le_div_of_mapsTo_ball hd (fun z hz => by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (f z) (f c), hb z hz, hb c (mem_ball_self hR)]) hR

/-- Two Cauchy bounds on concentric balls. -/
private lemma flow_cauchy₂ {f : V → W} {c : V} {ρ C : ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ f (ball c (3 * ρ))) (hb : ∀ z ∈ ball c (3 * ρ), ‖f z‖ ≤ C) :
    (∀ z ∈ ball c (2 * ρ), ‖fderiv ℂ f z‖ ≤ 2 * C / ρ) ∧
      ∀ z ∈ ball c ρ, ∀ w ∈ ball c ρ,
        ‖fderiv ℂ f z - fderiv ℂ f w‖ ≤ 2 * (2 * C / ρ) / ρ * ‖z - w‖ := by
  have hdat : ∀ z ∈ ball c (3 * ρ), DifferentiableAt ℂ f z := fun z hz =>
    hd.differentiableAt (isOpen_ball.mem_nhds hz)
  have h1 : ∀ z ∈ ball c (2 * ρ), ‖fderiv ℂ f z‖ ≤ 2 * C / ρ := by
    intro z hz
    have hs : ball z ρ ⊆ ball c (3 * ρ) := by
      refine ball_subset_ball' ?_
      rw [mem_ball] at hz; linarith
    exact flow_cauchy hρ (hd.mono hs) fun w hw => hb w (hs hw)
  refine ⟨h1, fun z hz w hw => ?_⟩
  have hsz : ∀ v ∈ ball c ρ, ∀ x ∈ ball (0 : V) ρ, x + v ∈ ball c (2 * ρ) := by
    intro v hv x hx
    rw [mem_ball_iff_norm] at hv ⊢
    rw [mem_ball_zero_iff] at hx
    calc ‖x + v - c‖ = ‖x + (v - c)‖ := by rw [add_sub_assoc]
      _ ≤ ‖x‖ + ‖v - c‖ := norm_add_le _ _
      _ < 2 * ρ := by linarith
  have hsub : ball c (2 * ρ) ⊆ ball c (3 * ρ) := ball_subset_ball (by linarith)
  have hF : ∀ v ∈ ball c ρ, ∀ x ∈ ball (0 : V) ρ, HasFDerivAt (fun x => f (x + v))
      (fderiv ℂ f (x + v)) x := fun v hv x hx =>
    ((hdat _ (hsub (hsz v hv x hx))).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const v)).congr_fderiv (ContinuousLinearMap.comp_id _)
  have h0 : (0 : V) ∈ ball (0 : V) ρ := mem_ball_self hρ
  have h2 := flow_cauchy (f := fun x => f (x + z) - f (x + w)) (c := 0) (C := 2 * C / ρ * ‖z - w‖)
    hρ (fun x hx => ((hF z hz x hx).sub (hF w hw x hx)).differentiableAt.differentiableWithinAt)
    fun x hx => by
      have := (convex_ball c (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
        (fun y hy => hdat y (hsub hy)) h1 (hsz w hw x hx) (hsz z hz x hx)
      simpa using this
  have h3 := ((hF z hz 0 h0).sub (hF w hw 0 h0)).fderiv
  rw [zero_add, zero_add] at h3
  rw [← h3]
  calc _ ≤ _ := h2
    _ = _ := by ring

end Cauchy

/-! ### Curves over a short time -/

section Curves
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear differential inequality over a time `T` with `K T ≤ 1 / 2`. -/
private lemma flow_short {f f' : ℝ → E} {T K ε : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hKT : K * T ≤ 1 / 2) (hf : ∀ t ∈ Icc (-T) T, HasDerivWithinAt f (f' t) (Icc (-T) T) t)
    (hb : ∀ t ∈ Icc (-T) T, ‖f' t‖ ≤ K * ‖f t‖ + ε) :
    ∀ t ∈ Icc (-T) T, ‖f t‖ ≤ 2 * (‖f 0‖ + ε * T) := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩
    (HasDerivWithinAt.continuousOn hf).norm
  have hmax' : ∀ t ∈ Icc (-T) T, ‖f t‖ ≤ ‖f m‖ := fun t ht => hmax ht
  have h1 := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun t ht => (hb t ht).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hmax' t ht) hK) ε))
    h0 hm
  have hε : 0 ≤ K * ‖f m‖ + ε := (norm_nonneg _).trans (hb m hm)
  have h2 : ‖m - 0‖ ≤ T := by rw [sub_zero, Real.norm_eq_abs]; exact abs_le.2 hm
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hε)
  have h4 := norm_le_norm_add_norm_sub' (f m) (f 0)
  have h5 := mul_le_mul_of_nonneg_right hKT (norm_nonneg (f m))
  intro t ht
  nlinarith [hmax' t ht]

/-- A scalar linear equation. -/
private lemma flow_exp {y a : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (ha : ContinuousOn a (Icc (-T) T))
    (hy : ∀ t ∈ Icc (-T) T, HasDerivWithinAt y (a t * y t) (Icc (-T) T) t) :
    ∀ t ∈ Icc (-T) T, y t = y 0 * Real.exp (∫ s in (0 : ℝ)..t, a s) := by
  have hle : -T ≤ T := by linarith
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  let c : ℝ → ℝ := fun s => a (projIcc (-T) T hle s)
  have hc : Continuous c := ha.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    fun s => (projIcc (-T) T hle s).property
  have hca : ∀ t ∈ Icc (-T) T, c t = a t := fun t ht => by simp only [c, projIcc_of_mem hle ht]
  have hF : ∀ t, HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, c s) (c t) t := fun t =>
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hG : ∀ t ∈ Icc (-T) T, HasDerivWithinAt
      (fun r => y r * Real.exp (-∫ s in (0 : ℝ)..r, c s)) 0 (Icc (-T) T) t := by
    intro t ht
    refine ((hy t ht).mul (hF t).neg.exp.hasDerivWithinAt).congr_deriv ?_
    rw [hca t ht]; ring
  intro t ht
  have h1 := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hG
    (fun _ _ => by simp) h0 ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, intervalIntegral.integral_same, neg_zero,
    Real.exp_zero, mul_one] at h1
  have h2 : ∫ s in (0 : ℝ)..t, a s = ∫ s in (0 : ℝ)..t, c s :=
    intervalIntegral.integral_congr fun s hs => (hca s (uIcc_subset_Icc h0 ht hs)).symm
  rw [h2, ← h1, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The first variation of a flow in the starting point, and the image of the field. -/
private lemma flow_variation [CompleteSpace E] {f : E → E} {f' : E → E →L[ℝ] E} {X : E}
    {ρ K L T : ℝ}
    (hT : 0 < T) (hK : 0 ≤ K) (hKT : K * T ≤ 1 / 2)
    (hf : ∀ x ∈ ball X ρ, HasFDerivAt f (f' x) x) (hfK : ∀ x ∈ ball X ρ, ‖f' x‖ ≤ K)
    (hfL : ∀ x ∈ ball X ρ, ∀ y ∈ ball X ρ, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {Φ : ℝ → E → E}
    (hΦ : ∀ᶠ x in nhds X, Φ 0 x = x ∧ ∀ t ∈ Icc (-T) T,
      HasDerivWithinAt (fun s => Φ s x) (f (Φ t x)) (Icc (-T) T) t ∧ Φ t x ∈ ball X ρ) :
    ContinuousOn (fun t => f' (Φ t X)) (Icc (-T) T) ∧
    ∃ M : ℝ → E →L[ℝ] E, M 0 = ContinuousLinearMap.id ℝ E ∧ ∀ t ∈ Icc (-T) T,
      HasDerivWithinAt M ((f' (Φ t X)).comp (M t)) (Icc (-T) T) t ∧ HasFDerivAt (Φ t) (M t) X ∧
        M t (f X) = f (Φ t X) := by
  obtain ⟨hX0, hX⟩ := hΦ.self_of_nhds
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hXρ : X ∈ ball X ρ := by simpa [hX0] using (hX 0 h0).2
  have hρ : 0 < ρ := by simpa using hXρ
  have hL : ∀ x ∈ ball X ρ, 0 ≤ L * ‖x - X‖ := fun x hx => (norm_nonneg _).trans (hfL x hx X hXρ)
  have hA : ContinuousOn (fun t => f' (Φ t X)) (Icc (-T) T) := by
    have h1 : ContinuousOn f' (ball X ρ) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := L.toNNReal) fun x hx y hy => ?_).continuousOn
      rw [dist_eq_norm, dist_eq_norm]
      exact (hfL x hx y hy).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L)
        (norm_nonneg _))
    exact h1.comp (HasDerivWithinAt.continuousOn fun t ht => (hX t ht).1) fun t ht => (hX t ht).2
  -- the linear equation
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ → E →L[ℝ] E, M 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Icc (-T) T, HasDerivWithinAt M ((f' (Φ t X)).comp (M t)) (Icc (-T) T) t := by
    lift K to NNReal using hK
    have hP : IsPicardLindelof (fun (t : ℝ) (N : E →L[ℝ] E) => (f' (Φ t X)).comp N)
        (tmin := -T) (tmax := T) ⟨0, h0⟩ (ContinuousLinearMap.id ℝ E) 1 0 (2 * K) K := by
      refine ⟨fun t ht => LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_, fun N _ => ?_,
        fun t ht N hN => ?_, ?_⟩
      · rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hfK _ (hX t ht).2) (norm_nonneg _))
      · exact hA.clm_comp continuousOn_const
      · rw [mem_closedBall_iff_norm] at hN
        have h1 : ‖N‖ ≤ 2 := by
          have h2 := norm_le_norm_add_norm_sub' N (ContinuousLinearMap.id ℝ E)
          have h3 : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          simp only [NNReal.coe_one] at hN
          linarith
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [NNReal.coe_mul, mul_comm]
        exact mul_le_mul h1 (hfK _ (hX t ht).2) (norm_nonneg _) zero_le_two
      · simp only [NNReal.coe_mul, NNReal.coe_ofNat, sub_zero, zero_sub, neg_neg, max_self,
          NNReal.coe_one, NNReal.coe_zero]
        linarith
    exact hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨hA, M, hM0, fun t ht => ⟨hM t ht, ?_, ?_⟩⟩
  · -- the remainder is quadratic
    have hseg : ∀ u ∈ ball X ρ, ∀ v ∈ ball X ρ, ‖f v - f u - f' u (v - u)‖ ≤
        |L| * ‖v - u‖ * ‖v - u‖ := by
      intro u hu v hv
      have hs := (convex_ball X ρ).segment_subset hu hv
      refine (convex_segment u v).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun x hx => (hf x (hs hx)).hasFDerivWithinAt) (fun x hx => ?_)
        (left_mem_segment ℝ u v) (right_mem_segment ℝ u v)
      refine (hfL x (hs hx) u hu).trans ?_
      exact mul_le_mul (le_abs_self L) (norm_sub_le_of_mem_segment hx) (norm_nonneg _)
        (abs_nonneg L)
    have hlip : ∀ u ∈ ball X ρ, ∀ v ∈ ball X ρ, ‖f v - f u‖ ≤ K * ‖v - u‖ := fun u hu v hv =>
      (convex_ball X ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun x hx => (hf x hx).hasFDerivWithinAt) hfK hu hv
    have hq : ∀ᶠ x in nhds X, ‖Φ t x - Φ t X - M t (x - X)‖ ≤ 8 * |L| * T * ‖x - X‖ ^ 2 := by
      filter_upwards [hΦ] with x hx
      have h1 : ∀ s ∈ Icc (-T) T, ‖Φ s x - Φ s X‖ ≤ 2 * (‖x - X‖ + 0 * T) := by
        have := flow_short (f := fun s => Φ s x - Φ s X) (K := K) (ε := 0) hT.le hK hKT
          (fun s hs => (hx.2 s hs).1.sub (hX s hs).1) fun s hs => by
            rw [add_zero]; exact hlip _ (hX s hs).2 _ (hx.2 s hs).2
        simpa only [hx.1, hX0] using this
      rw [zero_mul, add_zero] at h1
      have h2 := flow_short (f := fun s => Φ s x - Φ s X - M s (x - X)) (K := K)
        (ε := 4 * |L| * ‖x - X‖ ^ 2) hT.le hK hKT
        (fun s hs => ((hx.2 s hs).1.sub (hX s hs).1).sub
          ((hM s hs).clm_apply (hasDerivWithinAt_const s _ (x - X)))) fun s hs => by
          have e : f (Φ s x) - f (Φ s X) - (((f' (Φ s X)).comp (M s)) (x - X) + M s 0) =
              (f (Φ s x) - f (Φ s X) - f' (Φ s X) (Φ s x - Φ s X)) +
                f' (Φ s X) (Φ s x - Φ s X - M s (x - X)) := by
            simp only [map_zero, ContinuousLinearMap.comp_apply, map_sub]; abel
          rw [e]
          refine (norm_add_le _ _).trans ?_
          have h3 := (f' (Φ s X)).le_of_opNorm_le (hfK _ (hX s hs).2)
            (Φ s x - Φ s X - M s (x - X))
          have h4 := hseg _ (hX s hs).2 _ (hx.2 s hs).2
          have h5 := h1 s hs
          have h6 : |L| * ‖Φ s x - Φ s X‖ * ‖Φ s x - Φ s X‖ ≤ 4 * |L| * ‖x - X‖ ^ 2 := by
            have := mul_le_mul h5 h5 (norm_nonneg _) (by positivity)
            have := mul_le_mul_of_nonneg_left this (abs_nonneg L)
            linarith
          linarith
      have h7 := h2 t ht
      simp only [hx.1, hX0, hM0, ContinuousLinearMap.id_apply, sub_self, norm_zero, zero_add] at h7
      linarith
    rw [hasFDerivAt_iff_isLittleO]
    have hO : (fun x => Φ t x - Φ t X - M t (x - X)) =O[nhds X] fun x => ‖x - X‖ ^ 2 :=
      Asymptotics.IsBigO.of_bound (8 * |L| * T) (by
        filter_upwards [hq] with x hx
        rwa [Real.norm_of_nonneg (by positivity)])
    refine hO.trans_isLittleO ?_
    have h8 : Filter.Tendsto (fun x => x - X) (nhds X) (nhds (X - X)) :=
      (continuous_id.sub (continuous_const (y := X))).tendsto X
    rw [sub_self] at h8
    exact (Asymptotics.isLittleO_norm_pow_id (E' := E) one_lt_two).comp_tendsto h8
  · have h1 := flow_short (f := fun s => M s (f X) - f (Φ s X)) (K := K) (ε := 0) hT.le hK hKT
      (fun s hs => ((hM s hs).clm_apply (hasDerivWithinAt_const s _ (f X))).sub
        ((hf _ (hX s hs).2).comp_hasDerivWithinAt s (hX s hs).1)) (fun s hs => by
          have e : ((f' (Φ s X)).comp (M s)) (f X) + M s 0 - f' (Φ s X) (f (Φ s X)) =
              f' (Φ s X) (M s (f X) - f (Φ s X)) := by
            simp only [map_zero, ContinuousLinearMap.comp_apply, map_sub, add_zero]
          rw [e, add_zero]
          exact (f' (Φ s X)).le_of_opNorm_le (hfK _ (hX s hs).2) _) t ht
    simp only [hM0, hX0, ContinuousLinearMap.id_apply, sub_self, norm_zero, zero_mul, add_zero,
      mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
/-- The Picard iterates of a field with parameters, on a set of times and parameters. -/
def flow_iter {P : Type*} (x₀ : P → E) (G : Set (ℝ × P)) (f : P → E → E) : ℕ → ℝ × P → E
  | 0, r => x₀ r.2
  | n + 1, r => x₀ r.2 + G.indicator
      (fun r => r.1 • ∫ u in (0 : ℝ)..1, f r.2 (flow_iter x₀ G f n (r.1 * u, r.2))) r

private lemma flow_iter_meas {P : Type*} [MeasurableSpace P] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {x₀ : P → E} (hx : Measurable x₀) {G : Set (ℝ × P)}
    (hG : MeasurableSet G) {f : P → E → E} (hf : Measurable fun r : P × E => f r.1 r.2) (n : ℕ) :
    Measurable (flow_iter x₀ G f n) := by
  induction n with
  | zero => exact hx.comp measurable_snd
  | succ n ih =>
    refine (hx.comp measurable_snd).add (Measurable.indicator ?_ hG)
    refine measurable_fst.smul ?_
    simp only [intervalIntegral.integral_of_le zero_le_one]
    have h : Measurable fun r : (ℝ × P) × ℝ => f r.1.2 (flow_iter x₀ G f n (r.1.1 * r.2, r.1.2)) :=
      hf.comp ((measurable_snd.comp measurable_fst).prodMk (ih.comp
        (((measurable_fst.comp measurable_fst).mul measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))))
    exact (h.stronglyMeasurable.integral_prod_right
      (f := fun (r : ℝ × P) (u : ℝ) => f r.2 (flow_iter x₀ G f n (r.1 * u, r.2)))).measurable

variable [CompleteSpace E]

/-- The solution from one point over a short time. -/
private lemma flow_solution {f : E → E} {x₀ : E} {T ρ Q K : ℝ} (hT : 0 < T) (hQ : 0 ≤ Q)
    (hK : 0 ≤ K) (hQT : Q * T < ρ) (hb : ∀ x ∈ ball x₀ ρ, ‖f x‖ ≤ Q)
    (hl : ∀ x ∈ ball x₀ ρ, ∀ y ∈ ball x₀ ρ, ‖f x - f y‖ ≤ K * ‖x - y‖) :
    ∃ α : ℝ → E, Continuous α ∧ (∀ t, α t ∈ ball x₀ ρ) ∧
      ∀ t ∈ Icc (-T) T, α t = x₀ + ∫ s in (0 : ℝ)..t, f (α s) := by
  lift Q to NNReal using hQ
  lift K to NNReal using hK
  lift T to NNReal using hT.le
  have h0 : (0 : ℝ) ∈ Icc (-(T : ℝ)) T := ⟨by linarith, hT.le⟩
  have hsub : closedBall x₀ ((Q * T : NNReal) : ℝ) ⊆ ball x₀ ρ := closedBall_subset_ball (by simpa)
  have hP : IsPicardLindelof (fun _ : ℝ => f) (tmin := -T) (tmax := T) ⟨0, h0⟩ x₀
      (Q * T) 0 Q K := by
    refine ⟨fun _ _ => LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_,
      fun _ _ => continuousOn_const, fun _ _ x hx => hb x (hsub hx), ?_⟩
    · rw [dist_eq_norm, dist_eq_norm]; exact hl x (hsub hx) y (hsub hy)
    · simp
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hP (mem_closedBall_self le_rfl)
  refine ⟨α.compProj, α.continuous_compProj,
    fun t => hsub (α.compProj_mem_closedBall hP.mul_max_le), fun t ht => ?_⟩
  rw [ODE.FunSpace.compProj_of_mem ht]
  exact (ODE.FunSpace.isFixedPt_next_iff hP _).1 hα ⟨t, ht⟩

/-- The flow of a field with parameters over a short time, jointly measurable. -/
private lemma flow_picard {P : Type*} [MeasurableSpace P] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {x₀ : P → E} (hx : Measurable x₀) {D : Set P}
    (hD : MeasurableSet D) {f : P → E → E} (hf : Measurable fun r : P × E => f r.1 r.2)
    {T ρ Q K : ℝ} (hT : 0 < T) (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hQT : Q * T < ρ) (hKT : K * T ≤ 1 / 2)
    (hb : ∀ p ∈ D, ∀ x ∈ ball (x₀ p) ρ, ‖f p x‖ ≤ Q)
    (hl : ∀ p ∈ D, ∀ x ∈ ball (x₀ p) ρ, ∀ y ∈ ball (x₀ p) ρ, ‖f p x - f p y‖ ≤ K * ‖x - y‖) :
    ∃ α : ℝ → P → E, (Measurable fun r : ℝ × P => α r.1 r.2) ∧ ∀ p ∈ D, α 0 p = x₀ p ∧
      (∀ t, |t| < T → HasDerivAt (fun s => α s p) (f p (α t p)) t) ∧
      (∀ t, |t| < T → ‖α t p - x₀ p‖ ≤ Q * |t|) := by
  classical
  have hsol := fun p hp => flow_solution hT hQ hK hQT (hb p hp) (hl p hp)
  choose! β hβc hβb hβe using hsol
  set G : Set (ℝ × P) := Icc (-T) T ×ˢ D with hG
  have hGm : MeasurableSet G := measurableSet_Icc.prod hD
  have hρ : 0 < ρ := lt_of_le_of_lt (by positivity) hQT
  -- the iterates stay in the ball
  have hin : ∀ n, ∀ p ∈ D, ∀ t, flow_iter x₀ G f n (t, p) ∈ ball (x₀ p) ρ := by
    intro n
    induction n with
    | zero => intro p _ t; exact mem_ball_self hρ
    | succ n ih =>
      intro p hp t
      rw [flow_iter, mem_ball_iff_norm, add_sub_cancel_left]
      by_cases ht : (t, p) ∈ G
      · rw [indicator_of_mem ht, norm_smul]
        have h1 : ‖∫ u in (0 : ℝ)..1, f p (flow_iter x₀ G f n (t * u, p))‖ ≤ Q * |1 - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hb p hp _ (ih p hp _)
        have h2 : ‖t‖ ≤ T := abs_le.2 ht.1
        rw [sub_zero, abs_one, mul_one] at h1
        calc _ ≤ T * Q := mul_le_mul h2 h1 (norm_nonneg _) hT.le
          _ < ρ := by linarith
      · rw [indicator_of_notMem ht, norm_zero]; exact hρ
  have hmeas : ∀ n, Measurable (flow_iter x₀ G f n) := flow_iter_meas hx hGm hf
  have hfβ : ∀ p ∈ D, Continuous fun s => f p (β p s) := fun p hp => by
    have : ContinuousOn (f p) (ball (x₀ p) ρ) :=
      (LipschitzOnWith.of_dist_le_mul (K := ⟨K, hK⟩) fun x hx y hy => by
        rw [dist_eq_norm, dist_eq_norm]; exact hl p hp x hx y hy).continuousOn
    exact this.comp_continuous (hβc p hp) (hβb p hp)
  have hdist : ∀ n, ∀ p ∈ D, ∀ t ∈ Icc (-T) T,
      ‖flow_iter x₀ G f n (t, p) - β p t‖ ≤ (1 / 2) ^ n * ρ := by
    intro n p hp
    induction n with
    | zero =>
      intro t _
      have := hβb p hp t
      rw [mem_ball_iff_norm'] at this
      simpa [flow_iter] using this.le
    | succ n ih =>
      intro t ht
      have ht' : (t, p) ∈ G := ⟨ht, hp⟩
      have h1 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun s => f p (β p s)) t
      rw [mul_zero, mul_one] at h1
      have i1 : IntervalIntegrable (fun u => f p (flow_iter x₀ G f n (t * u, p))) volume 0 1 := by
        refine (intervalIntegrable_const (c := Q)).mono_fun' ?_ ?_
        · exact (hf.comp (measurable_const.prodMk ((hmeas n).comp
            ((measurable_const.mul measurable_id).prodMk measurable_const)))).aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun u => hb p hp _ (hin n p hp _)
      have i2 : IntervalIntegrable (fun u => f p (β p (t * u))) volume 0 1 :=
        ((hfβ p hp).comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
      rw [flow_iter, indicator_of_mem ht', hβe p hp t ht, ← h1, add_sub_add_left_eq_sub, ← smul_sub,
        ← intervalIntegral.integral_sub i1 i2, norm_smul]
      have h2 : ‖∫ u in (0 : ℝ)..1, (f p (flow_iter x₀ G f n (t * u, p)) - f p (β p (t * u)))‖ ≤
          K * ((1 / 2) ^ n * ρ) * |1 - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
        rw [uIoc_of_le zero_le_one] at hu
        have htu : t * u ∈ Icc (-T) T := by
          have h3 : |t * u| ≤ T := by
            rw [abs_mul, abs_of_pos hu.1]
            exact (mul_le_of_le_one_right (abs_nonneg t) hu.2).trans (abs_le.2 ht)
          exact abs_le.1 h3
        exact (hl p hp _ (hin n p hp _) _ (hβb p hp _)).trans
          (mul_le_mul_of_nonneg_left (ih _ htu) hK)
      rw [sub_zero, abs_one, mul_one] at h2
      have h3 : ‖t‖ ≤ T := abs_le.2 ht
      have h4 : (0 : ℝ) ≤ (1 / 2) ^ n * ρ := by positivity
      calc _ ≤ T * (K * ((1 / 2) ^ n * ρ)) := mul_le_mul h3 h2 (norm_nonneg _) hT.le
        _ = K * T * ((1 / 2) ^ n * ρ) := by ring
        _ ≤ 1 / 2 * ((1 / 2) ^ n * ρ) := mul_le_mul_of_nonneg_right hKT h4
        _ = _ := by ring
  let α : ℝ → P → E := fun t p => if (t, p) ∈ G then β p t else x₀ p
  have hα : ∀ p ∈ D, ∀ t ∈ Icc (-T) T, α t p = β p t := fun p hp t ht =>
    ite_eq_left (show (t, p) ∈ G from ⟨ht, hp⟩)
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  refine ⟨α, ?_, fun p hp => ⟨?_, fun t ht => ?_, fun t ht => ?_⟩⟩
  · refine measurable_of_tendsto_metrizable (f := fun n => flow_iter x₀ G f (n + 1))
      (fun n => hmeas _) (tendsto_pi_nhds.2 fun r => ?_)
    obtain ⟨t, p⟩ := r
    by_cases hr : (t, p) ∈ G
    · change Filter.Tendsto _ _ (nhds (α t p))
      rw [hα p hr.2 t hr.1, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hdist (n + 1) p hr.2 t hr.1) ?_
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).mul_const ρ
      rw [zero_mul] at h1
      exact h1.comp (Filter.tendsto_add_atTop_nat 1)
    · have e : ∀ n, flow_iter x₀ G f (n + 1) (t, p) = α t p := fun n => by
        rw [flow_iter, indicator_of_notMem hr, add_zero]
        exact (ite_eq_right hr).symm
      simp only [e]
      exact tendsto_const_nhds
  · rw [hα p hp 0 h0, hβe p hp 0 h0, intervalIntegral.integral_same, add_zero]
  · have ht' := abs_lt.1 ht
    have h1 : HasDerivAt (fun r => x₀ p + ∫ s in (0 : ℝ)..r, f p (β p s)) (f p (β p t)) t :=
      ((hfβ p hp).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
    rw [hα p hp t ⟨ht'.1.le, ht'.2.le⟩]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with r hr
    rw [hα p hp r ⟨hr.1.le, hr.2.le⟩, hβe p hp r ⟨hr.1.le, hr.2.le⟩]
  · have ht' := abs_lt.1 ht
    rw [hα p hp t ⟨ht'.1.le, ht'.2.le⟩, hβe p hp t ⟨ht'.1.le, ht'.2.le⟩, add_sub_cancel_left]
    have h1 : ‖∫ s in (0 : ℝ)..t, f p (β p s)‖ ≤ Q * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hb p hp _ (hβb p hp _)
    rwa [sub_zero] at h1

end Curves

/-! ### Euclidean coordinates -/

private lemma flow_vlen {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (x : EuclideanSpace 𝕜 ι) :
    vlen (WithLp.ofLp x) = ‖x‖ := (EuclideanSpace.norm_eq x).symm

/-- Real points as complex points. -/
private lemma flow_toC (ι : Type*) [Fintype ι] :
    ∃ J : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℂ ι, ‖J‖ ≤ 1 ∧
      ∀ x, J x = WithLp.toLp 2 (cvec (WithLp.ofLp x)) := by
  let J₀ : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℂ ι :=
    { toFun := fun x => WithLp.toLp 2 (cvec (WithLp.ofLp x))
      map_add' := fun x y => by ext i; simp [cvec]
      map_smul' := fun c x => by ext i; simp [cvec] }
  refine ⟨J₀.mkContinuous 1 fun x => ?_, J₀.mkContinuous_norm_le zero_le_one _, fun _ => rfl⟩
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [J₀, cvec]

/-- The real parts of the coordinates. -/
private lemma flow_toR (ι : Type*) [Fintype ι] :
    ∃ R : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι, ‖R‖ ≤ 1 ∧
      ∀ z, R z = WithLp.toLp 2 fun i => (WithLp.ofLp z i).re := by
  let R₀ : EuclideanSpace ℂ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun z => WithLp.toLp 2 fun i => (WithLp.ofLp z i).re
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }
  refine ⟨R₀.mkContinuous 1 fun x => ?_, R₀.mkContinuous_norm_le zero_le_one _, fun _ => rfl⟩
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) 2

private lemma flow_tube_open (S : Set (ι → ℂ)) (r : ℝ) : IsOpen (tube S r) := by
  have e : tube S r = ⋃ Z₀ ∈ S, {Z | vlen (Z - Z₀) < r} := by
    ext Z; simp [tube]
  rw [e]
  refine isOpen_biUnion fun Z₀ _ => isOpen_lt ?_ continuous_const
  unfold vlen
  fun_prop

private lemma flow_cvec_cont {ι : Type*} : Continuous (cvec : (ι → ℝ) → ι → ℂ) := by
  unfold cvec; fun_prop

private lemma flow_rePts_open (S : Set (ι → ℂ)) (r : ℝ) : IsOpen (rePts (tube S r)) :=
  (flow_tube_open S r).preimage flow_cvec_cont

/-- The field in Euclidean coordinates. -/
def flow_field (b : (ι → ℂ) → ι → ℂ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (reField b (WithLp.ofLp x))

section Aux

variable [DecidableEq ι] {Q : ℝ} {S : Set (ι → ℂ)} {b : (ι → ℂ) → ι → ℂ} {g : (ι → ℂ) → ℂ}

omit [DecidableEq ι] in
/-- Points near the inner tube are in the tube. -/
private lemma flow_near (hQ : 0 < Q) {X : ι → ℝ} (hX : X ∈ rePts (tube S (4 * Q)⁻¹))
    {x : EuclideanSpace ℝ ι} (hx : x ∈ ball (WithLp.toLp 2 X) (4 * Q)⁻¹) :
    WithLp.ofLp x ∈ rePts (tube S Q⁻¹) := by
  obtain ⟨J, hJ, hJe⟩ := flow_toC ι
  obtain ⟨Z₀, h0, h1⟩ := hX
  refine ⟨Z₀, h0, ?_⟩
  have h2 : ‖J x - WithLp.toLp 2 Z₀‖ < Q⁻¹ := by
    have h3 : ‖J (WithLp.toLp 2 X) - WithLp.toLp 2 Z₀‖ < (4 * Q)⁻¹ := by
      rw [hJe, ← flow_vlen]; exact h1
    have h4 : ‖J x - J (WithLp.toLp 2 X)‖ < (4 * Q)⁻¹ := by
      rw [← map_sub]
      rw [mem_ball_iff_norm] at hx
      exact ((J.le_of_opNorm_le hJ _).trans_eq (one_mul _)).trans_lt hx
    have h5 := norm_sub_le_norm_sub_add_norm_sub (J x) (J (WithLp.toLp 2 X)) (WithLp.toLp 2 Z₀)
    have h6 : (4 * Q)⁻¹ + (4 * Q)⁻¹ ≤ Q⁻¹ := by
      rw [mul_inv]; have := inv_pos.2 hQ; linarith
    linarith
  rw [hJe, ← flow_vlen] at h2
  exact h2

/-- The field near a real point of the inner tube. -/
private lemma flow_local (hF : TubeField Q S b g) (hQ : 0 < Q) {X : ι → ℝ}
    (hX : X ∈ rePts (tube S (4 * Q)⁻¹)) :
    (∀ x ∈ ball (WithLp.toLp 2 X : EuclideanSpace ℝ ι) (4 * Q)⁻¹,
      HasFDerivAt (flow_field b) (fderiv ℝ (flow_field b) x) x ∧ ‖flow_field b x‖ ≤ Q ∧
        ‖fderiv ℝ (flow_field b) x‖ ≤ 8 * Q ^ 2) ∧
    ∀ x ∈ ball (WithLp.toLp 2 X : EuclideanSpace ℝ ι) (4 * Q)⁻¹, ∀ y ∈ ball (WithLp.toLp 2 X)
      (4 * Q)⁻¹, ‖fderiv ℝ (flow_field b) x - fderiv ℝ (flow_field b) y‖ ≤
        64 * Q ^ 3 * ‖x - y‖ := by
  obtain ⟨J, hJ, hJe⟩ := flow_toC ι
  obtain ⟨R, hR, hRe⟩ := flow_toR ι
  set ρ := (4 * Q)⁻¹ with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ4 : 4 * ρ = Q⁻¹ := by rw [hρ, mul_inv]; ring
  let e := EuclideanSpace.equiv ι ℂ
  let B : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι := fun z => e.symm (b (e z))
  have hB : flow_field b = fun x => R (B (J x)) := by
    funext x; rw [hRe, hJe]; rfl
  obtain ⟨Z₀, h0, h1⟩ := hX
  set c := J (WithLp.toLp 2 X) with hc
  have hball : ∀ z ∈ ball c (3 * ρ), e z ∈ tube S Q⁻¹ := by
    intro z hz
    refine ⟨Z₀, h0, ?_⟩
    have h2 : ‖c - WithLp.toLp 2 Z₀‖ < ρ := by rw [hc, hJe, ← flow_vlen]; exact h1
    rw [mem_ball_iff_norm] at hz
    have h3 := norm_sub_le_norm_sub_add_norm_sub z c (WithLp.toLp 2 Z₀)
    have h4 : vlen (e z - Z₀) = ‖z - WithLp.toLp 2 Z₀‖ := (flow_vlen (z - WithLp.toLp 2 Z₀))
    rw [h4]; linarith
  have hBd : DifferentiableOn ℂ B (ball c (3 * ρ)) :=
    e.symm.differentiable.comp_differentiableOn
      (hF.hol.comp e.differentiable.differentiableOn hball)
  have hBb : ∀ z ∈ ball c (3 * ρ), ‖B z‖ ≤ Q := fun z hz => by
    rw [← flow_vlen]; exact hF.bound _ (hball z hz)
  obtain ⟨hc1, hc2⟩ := flow_cauchy₂ hρ0 hBd hBb
  have hJb : ∀ x ∈ ball (WithLp.toLp 2 X : EuclideanSpace ℝ ι) ρ, J x ∈ ball c ρ := by
    intro x hx
    rw [mem_ball_iff_norm] at hx ⊢
    rw [hc, ← map_sub]
    exact ((J.le_of_opNorm_le hJ _).trans_eq (one_mul _)).trans_lt hx
  have hder : ∀ x ∈ ball (WithLp.toLp 2 X : EuclideanSpace ℝ ι) ρ, HasFDerivAt (flow_field b)
      (R.comp (((fderiv ℂ B (J x)).restrictScalars ℝ).comp J)) x := by
    intro x hx
    rw [hB]
    have h3 := (hBd.differentiableAt (isOpen_ball.mem_nhds
      (ball_subset_ball (by linarith) (hJb x hx)))).hasFDerivAt.restrictScalars ℝ
    exact R.hasFDerivAt.comp x (h3.comp x J.hasFDerivAt)
  have hnorm : ∀ D : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι,
      ‖R.comp ((D.restrictScalars ℝ).comp J)‖ ≤ ‖D‖ := by
    intro D
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h4 := (ContinuousLinearMap.opNorm_comp_le (D.restrictScalars ℝ) J)
    rw [ContinuousLinearMap.norm_restrictScalars] at h4
    have h5 : ‖D‖ * ‖J‖ ≤ ‖D‖ := mul_le_of_le_one_right (norm_nonneg _) hJ
    exact (mul_le_of_le_one_left (norm_nonneg _) hR).trans (h4.trans h5)
  have eK : 2 * Q / ρ = 8 * Q ^ 2 := by rw [hρ]; field_simp; ring
  have eL : 2 * (2 * Q / ρ) / ρ = 64 * Q ^ 3 := by rw [eK, hρ]; field_simp; ring
  rw [eL] at hc2
  rw [eK] at hc1
  refine ⟨fun x hx => ⟨?_, ?_, ?_⟩, fun x hx y hy => ?_⟩
  · rw [(hder x hx).fderiv]; exact hder x hx
  · rw [hB]
    exact ((R.le_of_opNorm_le hR _).trans_eq (one_mul _)).trans
      (hBb _ (ball_subset_ball (by linarith) (hJb x hx)))
  · rw [(hder x hx).fderiv]
    exact (hnorm _).trans (hc1 _ (ball_subset_ball (by linarith) (hJb x hx)))
  · rw [(hder x hx).fderiv, (hder y hy).fderiv, ← ContinuousLinearMap.comp_sub,
      ← ContinuousLinearMap.sub_comp]
    have h6 := hnorm (fderiv ℂ B (J x) - fderiv ℂ B (J y))
    refine h6.trans ((hc2 _ (hJb x hx) _ (hJb y hy)).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← map_sub]
    exact (J.le_of_opNorm_le hJ _).trans_eq (one_mul _)

/-- The Gaussian divergence at a real point of the tube. -/
private lemma flow_div (hF : TubeField Q S b g) {X : ι → ℝ} (hX : X ∈ rePts (tube S Q⁻¹)) :
    |gaussDiv (reField b) X| ≤ Q := by
  have h1 : HasFDerivAt b (fderiv ℂ b (cvec X)) (cvec X) :=
    (hF.hol.differentiableAt ((flow_tube_open S _).mem_nhds hX)).hasFDerivAt
  let J : (ι → ℝ) →L[ℝ] ι → ℂ :=
    ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  let R : (ι → ℂ) →L[ℝ] ι → ℝ :=
    ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)
  have h2 : HasFDerivAt (reField b)
      (R.comp (((fderiv ℂ b (cvec X)).restrictScalars ℝ).comp J)) X :=
    R.hasFDerivAt.comp X ((h1.restrictScalars ℝ).comp X J.hasFDerivAt)
  have h3 : gaussDiv (reField b) X = (holDiv b (cvec X)).re := by
    rw [gaussDiv, holDiv, h2.fderiv, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : J (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases h : j = i
      · subst h; simp [J]
      · simp [J, h]
    have e2 : (R.comp (((fderiv ℂ b (cvec X)).restrictScalars ℝ).comp J)) (Pi.single i 1) i =
        (fderiv ℂ b (cvec X) (J (Pi.single i 1)) i).re := rfl
    rw [e2, e, Complex.sub_re]
    simp [cvec, reField]
  rw [h3]
  exact (Complex.abs_re_le_norm _).trans (hF.bound_div _ hX)
/-! ### The first variation of the flow -/

omit [DecidableEq ι] in
private lemma flow_size (hQ : 2 ≤ Q) {q : ℝ} (hq : 64 * Q ^ 2 ≤ q) :
    0 < q ∧ Q ^ 2 * q⁻¹ ≤ 1 / 64 ∧ ∀ c : ℝ, 0 ≤ c → c < 16 → c * Q * q⁻¹ < (4 * Q)⁻¹ := by
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have h1 : Q ^ 2 * q⁻¹ ≤ 1 / 64 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hq0]; linarith
  refine ⟨hq0, h1, fun c h0 hc => ?_⟩
  have hQ0 : 0 < Q := by linarith
  rw [← one_div (4 * Q), lt_div_iff₀ (by positivity)]
  have h2 : c * Q * q⁻¹ * (4 * Q) = 4 * c * (Q ^ 2 * q⁻¹) := by ring
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left h1 h0
  linarith

omit [DecidableEq ι] in
private lemma flow_pow {ℓ : ℕ} (hℓ : 8 ≤ ℓ) (hQ : 2 ≤ Q) : 64 * Q ^ 2 ≤ Q ^ ℓ :=
  calc 64 * Q ^ 2 = 2 ^ 6 * Q ^ 2 := by norm_num
    _ ≤ Q ^ 6 * Q ^ 2 := by gcongr
    _ = Q ^ 8 := by ring
    _ ≤ Q ^ ℓ := pow_le_pow_right₀ (by linarith) hℓ

/-- The field in Euclidean coordinates has the derivative of the field. -/
private lemma flow_fderiv_field (hF : TubeField Q S b g) {X : ι → ℝ}
    (hX : X ∈ rePts (tube S Q⁻¹)) (v : EuclideanSpace ℝ ι) :
    fderiv ℝ (flow_field b) (WithLp.toLp 2 X) v =
      WithLp.toLp 2 (fderiv ℝ (reField b) X (WithLp.ofLp v)) := by
  let e := EuclideanSpace.equiv ι ℝ
  have h1 : HasFDerivAt b (fderiv ℂ b (cvec X)) (cvec X) :=
    (hF.hol.differentiableAt ((flow_tube_open S _).mem_nhds hX)).hasFDerivAt
  let J : (ι → ℝ) →L[ℝ] ι → ℂ :=
    ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  let R : (ι → ℂ) →L[ℝ] ι → ℝ :=
    ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)
  have h2 : HasFDerivAt (reField b)
      (R.comp (((fderiv ℂ b (cvec X)).restrictScalars ℝ).comp J)) X :=
    R.hasFDerivAt.comp X ((h1.restrictScalars ℝ).comp X J.hasFDerivAt)
  have h3 : HasFDerivAt (reField b) (fderiv ℝ (reField b) X) (e (WithLp.toLp 2 X)) := by
    rw [h2.fderiv]; exact h2
  have h4 : HasFDerivAt (flow_field b) ((e.symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).comp
      ((fderiv ℝ (reField b) X).comp (e : EuclideanSpace ℝ ι →L[ℝ] ι → ℝ))) (WithLp.toLp 2 X) :=
    e.symm.hasFDerivAt.comp _ (h3.comp _ e.hasFDerivAt)
  rw [h4.fderiv]; rfl

/-- The path from a point of the inner tube, its derivative in the starting point, the determinant
and the Gaussian weight. -/
private lemma flow_core (hF : TubeField Q S b g) (hQ : 2 ≤ Q) {q : ℝ} (hq : 64 * Q ^ 2 ≤ q)
    {S₀ : Set (ι → ℝ)} {Φ : ℝ → (ι → ℝ) → ι → ℝ}
    (hΦ : RealFlow q S₀ (rePts (tube S (4 * Q)⁻¹)) (reField b) Φ) {X : ι → ℝ}
    (hX : X ∈ rePts (tube S (4 * Q)⁻¹)) :
    (∀ t : ℝ, |t| ≤ q⁻¹ → Φ t X ∈ rePts (tube S Q⁻¹)) ∧ ∀ t : ℝ, |t| ≤ q⁻¹ →
      ∃ D : (ι → ℝ) →L[ℝ] ι → ℝ, HasFDerivAt (Φ t) D X ∧
        D.det = Real.exp (∫ s in (0 : ℝ)..t, ∑ i, fderiv ℝ (reField b) (Φ s X) (Pi.single i 1) i) ∧
        D (reField b X) = reField b (Φ t X) ∧
        D.det * Real.exp (((∑ i, X i ^ 2) - ∑ i, Φ t X i ^ 2) / 2) =
          Real.exp (∫ s in (0 : ℝ)..t, gaussDiv (reField b) (Φ s X)) := by
  obtain ⟨hq0, hQq, hc⟩ := flow_size hQ hq
  have hQ0 : 0 < Q := by linarith
  have hτ : 0 < q⁻¹ := inv_pos.2 hq0
  set ρ := (4 * Q)⁻¹ with hρ
  have hρ0 : 0 < ρ := by positivity
  let e := EuclideanSpace.equiv ι ℝ
  let Ψ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun t x => e.symm (Φ t (e x))
  let x₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 X
  obtain ⟨hl1, hl2⟩ := flow_local hF hQ0 hX
  have habs : ∀ {t : ℝ}, t ∈ Icc (-q⁻¹) q⁻¹ → |t| ≤ q⁻¹ := fun ht => abs_le.2 ht
  have h0 : (0 : ℝ) ∈ Icc (-q⁻¹) q⁻¹ := ⟨by linarith, hτ.le⟩
  -- the paths from the points of the inner tube
  have hpath : ∀ x : EuclideanSpace ℝ ι, e x ∈ rePts (tube S ρ) → Ψ 0 x = x ∧
      ∀ t ∈ Icc (-q⁻¹) q⁻¹,
        HasDerivWithinAt (fun s => Ψ s x) (flow_field b (Ψ t x)) (Icc (-q⁻¹) q⁻¹) t ∧
          ‖Ψ t x - x‖ ≤ (Q + 1) * q⁻¹ := by
    intro x hx
    have hz : Ψ 0 x = x := by
      change e.symm (Φ 0 (e x)) = x
      rw [hΦ.zero _ hx, e.symm_apply_apply]
    have hd : ∀ t ∈ Icc (-q⁻¹) q⁻¹,
        HasDerivWithinAt (fun s => Ψ s x) (flow_field b (Ψ t x)) (Icc (-q⁻¹) q⁻¹) t := fun t ht =>
      (e.symm.hasFDerivAt.comp_hasDerivAt t (hΦ.deriv _ hx t (habs ht))).hasDerivWithinAt
    have hb0 : ‖flow_field b x‖ ≤ Q :=
      ((flow_local hF hQ0 hx).1 x (mem_ball_self hρ0)).2.1
    have hsp : ∀ t ∈ Icc (-q⁻¹) q⁻¹, ‖flow_field b (Ψ t x)‖ ≤ Q + 1 := by
      intro t ht
      have h1 : ‖flow_field b (Ψ t x) - flow_field b (Ψ 0 x)‖ ≤ q * |t - 0| := by
        have := hΦ.lip _ hx 0 t (by rw [abs_zero]; exact hτ.le) (habs ht)
        rw [← flow_vlen]; exact this
      rw [hz, sub_zero] at h1
      have h2 : q * |t| ≤ 1 := by
        calc q * |t| ≤ q * q⁻¹ := mul_le_mul_of_nonneg_left (habs ht) hq0.le
          _ = 1 := mul_inv_cancel₀ hq0.ne'
      have h3 := norm_le_norm_add_norm_sub' (flow_field b (Ψ t x)) (flow_field b x)
      linarith
    refine ⟨hz, fun t ht => ⟨hd t ht, ?_⟩⟩
    have h1 := (convex_Icc (-q⁻¹) q⁻¹).norm_image_sub_le_of_norm_hasDerivWithin_le hd hsp h0 ht
    rw [hz, sub_zero, Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (habs ht) (by positivity))
  have hsmall : (Q + 1) * q⁻¹ < ρ / 4 := by
    have h1 := hc 8 (by norm_num) (by norm_num)
    have h2 : (Q + 1) * q⁻¹ ≤ 2 * Q * q⁻¹ := mul_le_mul_of_nonneg_right (by linarith) hτ.le
    linarith
  have hev : ∀ᶠ x in nhds x₀, Ψ 0 x = x ∧ ∀ t ∈ Icc (-q⁻¹) q⁻¹,
      HasDerivWithinAt (fun s => Ψ s x) (flow_field b (Ψ t x)) (Icc (-q⁻¹) q⁻¹) t ∧
        Ψ t x ∈ ball x₀ ρ := by
    have h1 : ∀ᶠ x in nhds x₀, e x ∈ rePts (tube S ρ) :=
      e.continuous.continuousAt.preimage_mem_nhds ((flow_rePts_open S ρ).mem_nhds hX)
    filter_upwards [h1, ball_mem_nhds x₀ (half_pos hρ0)] with x hx hx2
    refine ⟨(hpath x hx).1, fun t ht => ⟨((hpath x hx).2 t ht).1, ?_⟩⟩
    have h2 := ((hpath x hx).2 t ht).2
    rw [mem_ball_iff_norm] at hx2 ⊢
    have h3 := norm_sub_le_norm_sub_add_norm_sub (Ψ t x) x x₀
    linarith
  have hKT : 8 * Q ^ 2 * q⁻¹ ≤ 1 / 2 := by linarith
  obtain ⟨hcont, M, hM0, hM⟩ := flow_variation hτ (by positivity) hKT (fun x hx => (hl1 x hx).1)
    (fun x hx => (hl1 x hx).2.2) hl2 hev
  have hin : ∀ t ∈ Icc (-q⁻¹) q⁻¹, Φ t X ∈ rePts (tube S Q⁻¹) := fun t ht =>
    flow_near hQ0 hX (x := Ψ t x₀) (hev.self_of_nhds.2 t ht).2
  refine ⟨fun t ht => hin t (abs_le.1 ht), ?_⟩
  -- the derivative in the coordinates
  let D : ℝ → (ι → ℝ) →L[ℝ] ι → ℝ := fun t =>
    (e : EuclideanSpace ℝ ι →L[ℝ] ι → ℝ).comp ((M t).comp (e.symm : (ι → ℝ) →L[ℝ] _))
  let A : ℝ → Matrix ι ι ℝ := fun t =>
    LinearMap.toMatrix' (fderiv ℝ (reField b) (Φ t X)).toLinearMap
  let N : ℝ → Matrix ι ι ℝ := fun t => LinearMap.toMatrix' (D t).toLinearMap
  have hDdet : ∀ t, (D t).det = (N t).det := fun t => (LinearMap.det_toMatrix' _).symm
  have hN : ∀ t ∈ Icc (-q⁻¹) q⁻¹, HasDerivWithinAt (fun r => (N r).det)
      ((A t).trace * (N t).det) (Icc (-q⁻¹) q⁻¹) t := by
    intro t ht
    refine flow_det_deriv fun i j => ?_
    have h1 := ((hM t ht).1.clm_apply
      (hasDerivWithinAt_const t _ (WithLp.toLp 2 (Pi.single j (1 : ℝ)) : EuclideanSpace ℝ ι)))
    have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
      (e : EuclideanSpace ℝ ι →L[ℝ] ι → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t h1
    refine h2.congr_deriv ?_
    rw [map_zero, add_zero, ← LinearMap.toMatrix'_comp, LinearMap.toMatrix'_apply]
    exact congrArg (fun v : EuclideanSpace ℝ ι => WithLp.ofLp v i)
      (flow_fderiv_field hF (hin t ht) _)
  have hN0 : (N 0).det = 1 := by
    rw [← hDdet]
    have : D 0 = ContinuousLinearMap.id ℝ (ι → ℝ) := by
      ext v i
      change e (M 0 (e.symm v)) i = v i
      rw [hM0]; rfl
    rw [this]; exact LinearMap.det_id
  have htr : ∀ t, (A t).trace = ∑ i, fderiv ℝ (reField b) (Φ t X) (Pi.single i 1) i := fun t => rfl
  have htrc : ContinuousOn (fun t => (A t).trace) (Icc (-q⁻¹) q⁻¹) := by
    simp only [htr]
    refine continuousOn_finsetSum _ fun i _ => ?_
    have h1 : ContinuousOn (fun t => ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ι => ℝ) i).comp (e : EuclideanSpace ℝ ι →L[ℝ] ι → ℝ))
          (fderiv ℝ (flow_field b) (Ψ t x₀) (WithLp.toLp 2 (Pi.single i (1 : ℝ)))))
        (Icc (-q⁻¹) q⁻¹) :=
      (ContinuousLinearMap.continuous _).comp_continuousOn (hcont.clm_apply continuousOn_const)
    refine h1.congr fun t ht => ?_
    exact (congrArg (fun v : EuclideanSpace ℝ ι => WithLp.ofLp v i)
      (flow_fderiv_field hF (hin t ht) (WithLp.toLp 2 (Pi.single i (1 : ℝ))))).symm
  -- the square of the length
  have hcoord : ∀ t ∈ Icc (-q⁻¹) q⁻¹, ∀ i, HasDerivWithinAt (fun s => Φ s X i)
      (reField b (Φ t X) i) (Icc (-q⁻¹) q⁻¹) t := fun t ht i =>
    (hasDerivAt_pi.1 (hΦ.deriv X hX t (habs ht)) i).hasDerivWithinAt
  have hsq : ∀ t ∈ Icc (-q⁻¹) q⁻¹,
      HasDerivWithinAt (fun s => ((∑ i, X i ^ 2) - ∑ i, Φ s X i ^ 2) / 2)
        (-∑ i, Φ t X i * reField b (Φ t X) i) (Icc (-q⁻¹) q⁻¹) t := by
    intro t ht
    have h1 := ((HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
      (hcoord t ht i).fun_pow 2).const_sub (∑ i, X i ^ 2)).div_const 2
    refine h1.congr_deriv ?_
    rw [neg_div, Finset.sum_div]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
    push_cast; ring
  have hgd : ∀ t, gaussDiv (reField b) (Φ t X) =
      (A t).trace + -∑ i, Φ t X i * reField b (Φ t X) i := fun t => by
    rw [htr, gaussDiv, Finset.sum_sub_distrib, sub_eq_add_neg]
  have hgdc : ContinuousOn (fun t => gaussDiv (reField b) (Φ t X)) (Icc (-q⁻¹) q⁻¹) := by
    simp only [hgd]
    have h1 : ContinuousOn (fun t => flow_field b (Ψ t x₀)) (Icc (-q⁻¹) q⁻¹) := fun t ht =>
      ContinuousAt.comp_continuousWithinAt (f := fun s => Ψ s x₀) (g := flow_field b)
        (hl1 _ (hev.self_of_nhds.2 t ht).2).1.continuousAt
        (hev.self_of_nhds.2 t ht).1.continuousWithinAt
    refine htrc.add (continuousOn_finsetSum _ fun i _ => ?_).neg
    refine ContinuousOn.mul (fun t ht => (hcoord t ht i).continuousWithinAt) ?_
    exact ((continuous_apply i).comp e.continuous).comp_continuousOn h1
  intro t ht
  have ht' := abs_le.1 ht
  have hzero : Φ 0 X = X := hΦ.zero X hX
  refine ⟨D t, ?_, ?_, ?_, ?_⟩
  · exact e.hasFDerivAt.comp X (HasFDerivAt.comp X (hM t ht').2.1 e.symm.hasFDerivAt)
  · have h1 := flow_exp hτ.le htrc hN t ht'
    rw [hN0, one_mul, ← hDdet] at h1
    simp only [htr] at h1
    exact h1
  · exact congrArg e (hM t ht').2.2
  · have h1 := flow_exp (y := fun s => (N s).det *
      Real.exp (((∑ i, X i ^ 2) - ∑ i, Φ s X i ^ 2) / 2)) hτ.le hgdc (fun s hs => by
        refine ((hN s hs).mul (hsq s hs).exp).congr_deriv ?_
        rw [hgd]; ring) t ht'
    simp only [hN0, hzero, sub_self, zero_div, Real.exp_zero, one_mul, ← hDdet] at h1
    exact h1

end Aux

/-! ### The flow -/

/-- Existence of the flow from the real points of the tube of radius `1 / (4 Q)`,
§29.3 [sub:map-3], jointly measurable in a parameter (the sketch) of the field. -/
theorem flow_exists : ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ (ι Υ : Type) [Fintype ι] [DecidableEq ι]
    [TopologicalSpace Υ] [SecondCountableTopology Υ] [MeasurableSpace Υ] [BorelSpace Υ] (Q : ℝ),
    2 ≤ Q → ∀ (S : Υ → Set (ι → ℂ)) (b : Υ → (ι → ℂ) → ι → ℂ) (g : Υ → (ι → ℂ) → ℂ),
    (∀ Y, TubeField Q (S Y) (b Y) (g Y)) → IsOpen {p : (ι → ℂ) × Υ | p.1 ∈ S p.2} →
    (Measurable fun p : (ι → ℂ) × Υ => b p.2 p.1) →
    ∃ Φ : ℝ → (ι → ℝ) × Υ → ι → ℝ, (Measurable fun p : ℝ × ((ι → ℝ) × Υ) => Φ p.1 p.2) ∧
      ∀ Y, RealFlow (Q ^ ℓ) (rePts (S Y)) (rePts (tube (S Y) (4 * Q)⁻¹)) (reField (b Y))
        fun t X => Φ t (X, Y) := by
  refine ⟨8, fun ℓ hℓ ι Υ _ _ _ _ _ _ Q hQ S b g hF hO hb => ?_⟩
  have hq := flow_pow hℓ hQ
  set q := Q ^ ℓ
  obtain ⟨hq0, hQq, hc⟩ := flow_size hQ hq
  have hQ0 : 0 < Q := by linarith
  have hτ : 0 < q⁻¹ := inv_pos.2 hq0
  set ρ := (4 * Q)⁻¹ with hρ
  have hρ0 : 0 < ρ := by positivity
  let e := EuclideanSpace.equiv ι ℝ
  let x₀ : (ι → ℝ) × Υ → EuclideanSpace ℝ ι := fun p => e.symm p.1
  let D : Set ((ι → ℝ) × Υ) := {p | p.1 ∈ rePts (tube (S p.2) ρ)}
  have hD : IsOpen D := by
    have h1 : D = ⋃ v ∈ {v : ι → ℂ | vlen v < ρ},
        (fun p : (ι → ℝ) × Υ => (cvec p.1 - v, p.2)) ⁻¹' {p : (ι → ℂ) × Υ | p.1 ∈ S p.2} := by
      ext p
      simp only [D, rePts, tube, mem_ofPred_eq, mem_iUnion, mem_preimage, exists_prop]
      constructor
      · rintro ⟨Z₀, h0, h⟩
        exact ⟨cvec p.1 - Z₀, h, by rwa [sub_sub_cancel]⟩
      · rintro ⟨v, hv, h⟩
        exact ⟨_, h, by rwa [sub_sub_cancel]⟩
    rw [h1]
    exact isOpen_biUnion fun v _ => hO.preimage
      (((flow_cvec_cont.comp continuous_fst).sub continuous_const).prodMk continuous_snd)
  have hfm : Measurable fun r : ((ι → ℝ) × Υ) × EuclideanSpace ℝ ι =>
      flow_field (b r.1.2) r.2 := by
    refine e.symm.continuous.measurable.comp (measurable_pi_iff.2 fun i => ?_)
    have h1 : Measurable fun r : ((ι → ℝ) × Υ) × EuclideanSpace ℝ ι =>
        b r.1.2 (cvec (e r.2)) :=
      hb.comp (((flow_cvec_cont.comp e.continuous).measurable.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
    exact Complex.measurable_re.comp ((measurable_pi_apply i).comp h1)
  have hloc := fun (p : (ι → ℝ) × Υ) (hp : p ∈ D) => flow_local (hF p.2) hQ0 hp
  have hlip : ∀ p ∈ D, ∀ x ∈ ball (x₀ p) ρ, ∀ y ∈ ball (x₀ p) ρ,
      ‖flow_field (b p.2) x - flow_field (b p.2) y‖ ≤ 8 * Q ^ 2 * ‖x - y‖ := fun p hp x hx y hy =>
    (convex_ball (x₀ p) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => ((hloc p hp).1 z hz).1.hasFDerivWithinAt)
      (fun z hz => ((hloc p hp).1 z hz).2.2) hy hx
  have h4 : Q * (4 * q⁻¹) < ρ := by
    have := hc 4 (by norm_num) (by norm_num); linarith
  obtain ⟨α, hαm, hα⟩ := flow_picard (x₀ := x₀)
    (e.symm.continuous.measurable.comp measurable_fst) hD.measurableSet hfm
    (T := 4 * q⁻¹) (by positivity) hQ0.le (by positivity : 0 ≤ 8 * Q ^ 2) h4 (by linarith)
    (fun p hp x hx => ((hloc p hp).1 x hx).2.1) hlip
  refine ⟨fun t p => e (α t p), e.continuous.measurable.comp hαm, fun Y => ?_⟩
  have hmem : ∀ X ∈ rePts (tube (S Y) ρ), (X, Y) ∈ D := fun X hX => hX
  have hball : ∀ p ∈ D, ∀ t : ℝ, |t| < 4 * q⁻¹ → α t p ∈ ball (x₀ p) ρ := by
    intro p hp t ht
    rw [mem_ball_iff_norm]
    exact ((hα p hp).2.2 t ht).trans_lt ((mul_le_mul_of_nonneg_left ht.le hQ0.le).trans_lt h4)
  have hspeed : ∀ p ∈ D, ∀ s t : ℝ, |s| ≤ q⁻¹ → |t| ≤ q⁻¹ → ‖α t p - α s p‖ ≤ Q * |t - s| := by
    intro p hp s t hs ht
    have hlt : ∀ r ∈ Icc (-q⁻¹) q⁻¹, |r| < 4 * q⁻¹ := fun r hr => by
      have := abs_le.2 hr; linarith
    exact (convex_Icc (-q⁻¹) q⁻¹).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => ((hα p hp).2.1 r (hlt r hr)).hasDerivWithinAt)
      (fun r hr => ((hloc p hp).1 _ (hball p hp r (hlt r hr))).2.1) (abs_le.1 hs) (abs_le.1 ht)
  have hQle : Q ≤ q := by nlinarith
  have hinn : ∀ X ∈ rePts (S Y), ∀ X' : ι → ℝ, vlen (X' - X) < ρ → X' ∈ rePts (tube (S Y) ρ) := by
    intro X hX X' h
    refine ⟨cvec X, hX, ?_⟩
    have : vlen (cvec X' - cvec X) = vlen (X' - X) := by
      simp only [vlen, cvec, Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real]
    rwa [this]
  have hlipN : ∀ p ∈ D, LipschitzOnWith (8 * Q ^ 2).toNNReal (flow_field (b p.2))
      (ball (x₀ p) ρ) := fun p hp => LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact hlip p hp x hx y hy
  refine ⟨?_, fun X hX => ?_, fun X hX t ht => ?_, fun X hX t ht => ?_, fun X hX s t hs ht => ?_,
    fun X hX s t hst => ?_, fun t ht X hX X' hX' h => ?_⟩
  · exact e.continuous.measurable.comp
      (hαm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  · change e (α 0 (X, Y)) = X
    rw [(hα _ (hmem X hX)).1]; exact e.apply_symm_apply X
  · exact e.hasFDerivAt.comp_hasDerivAt t ((hα _ (hmem X hX)).2.1 t (by linarith))
  · have h1 := (hα _ (hmem X hX)).2.2 t (by linarith)
    rw [← flow_vlen] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hQle (abs_nonneg t))
  · have h1 := hlip _ (hmem X hX) _ (hball _ (hmem X hX) t (by linarith)) _
      (hball _ (hmem X hX) s (by linarith))
    have h2 := hspeed _ (hmem X hX) s t hs ht
    rw [← flow_vlen] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc 8 * Q ^ 2 * Q = 2 ^ 3 * Q ^ 3 := by ring
      _ ≤ Q ^ 3 * Q ^ 3 := by gcongr
      _ = Q ^ 6 := by ring
      _ ≤ q := pow_le_pow_right₀ (by linarith) (by omega)
  · -- the group law
    have hX' : X ∈ rePts (tube (S Y) ρ) := hinn X hX X (by simpa [vlen] using hρ0)
    have hs : |s| ≤ q⁻¹ := by linarith [abs_nonneg t]
    have ht : |t| ≤ q⁻¹ := by linarith [abs_nonneg s]
    have hd1 : ‖α s (X, Y) - x₀ (X, Y)‖ ≤ Q * q⁻¹ :=
      ((hα _ (hmem X hX')).2.2 s (by linarith)).trans (mul_le_mul_of_nonneg_left hs hQ0.le)
    have h5 := hc 1 (by norm_num) (by norm_num)
    have h6 := hc 3 (by norm_num) (by norm_num)
    have hsX : e (α s (X, Y)) ∈ rePts (tube (S Y) ρ) := by
      refine hinn X hX _ ?_
      have h1 : vlen (e (α s (X, Y)) - X) = ‖α s (X, Y) - x₀ (X, Y)‖ := by
        rw [← flow_vlen]; rfl
      rw [h1]; linarith
    have hx0 : x₀ (e (α s (X, Y)), Y) = α s (X, Y) := e.symm_apply_apply _
    have key : EqOn (fun r => α r (e (α s (X, Y)), Y)) (fun r => α (s + r) (X, Y))
        (Ioo (-(2 * q⁻¹)) (2 * q⁻¹)) := by
      refine ODE_solution_unique_of_mem_Ioo (v := fun _ => flow_field (b Y))
        (s := fun _ => ball (x₀ (X, Y)) ρ) (t₀ := 0) (fun _ _ => hlipN _ (hmem X hX'))
        ⟨by linarith, by linarith⟩ (fun r hr => ?_) (fun r hr => ?_) ?_
      · have hr' : |r| < 2 * q⁻¹ := abs_lt.2 hr
        refine ⟨(hα _ (hmem _ hsX)).2.1 r (by linarith), ?_⟩
        have h1 := (hα _ (hmem _ hsX)).2.2 r (by linarith)
        rw [hx0] at h1
        have h2 := norm_sub_le_norm_sub_add_norm_sub (α r (e (α s (X, Y)), Y)) (α s (X, Y))
          (x₀ (X, Y))
        have h3 := mul_le_mul_of_nonneg_left hr'.le hQ0.le
        rw [mem_ball_iff_norm]; linarith
      · have hr' : |r| < 2 * q⁻¹ := abs_lt.2 hr
        have hsr : |s + r| < 4 * q⁻¹ := by linarith [abs_add_le s r]
        exact ⟨((hα _ (hmem X hX')).2.1 (s + r) hsr).comp_const_add s r,
          hball _ (hmem X hX') _ hsr⟩
      · rw [(hα _ (hmem _ hsX)).1, hx0, add_zero]
    have ht' := abs_le.1 ht
    exact congrArg e (key ⟨by linarith, by linarith⟩)
  · -- injectivity
    have h6 := hc 4 (by norm_num) (by norm_num)
    have h' : α t (X, Y) = α t (X', Y) := e.injective h
    have hdisp : ∀ X₁ ∈ rePts (tube (S Y) ρ), ∀ r : ℝ, |r| < 2 * q⁻¹ →
        ‖α r (X₁, Y) - x₀ (X₁, Y)‖ ≤ Q * |r| := fun X₁ h₁ r hr =>
      (hα _ (hmem X₁ h₁)).2.2 r (by linarith)
    have key : EqOn (fun r => α r (X, Y)) (fun r => α r (X', Y))
        (Ioo (-(2 * q⁻¹)) (2 * q⁻¹)) := by
      have ht' := abs_le.1 ht
      refine ODE_solution_unique_of_mem_Ioo (v := fun _ => flow_field (b Y))
        (s := fun _ => ball (x₀ (X, Y)) ρ) (t₀ := t) (fun _ _ => hlipN _ (hmem X hX))
        ⟨by linarith, by linarith⟩ (fun r hr => ?_) (fun r hr => ?_) h'
      · have hr' : |r| < 2 * q⁻¹ := abs_lt.2 hr
        exact ⟨(hα _ (hmem X hX)).2.1 r (by linarith), hball _ (hmem X hX) _ (by linarith)⟩
      · have hr' : |r| < 2 * q⁻¹ := abs_lt.2 hr
        refine ⟨(hα _ (hmem X' hX')).2.1 r (by linarith), ?_⟩
        have h1 := hdisp X' hX' r hr'
        have h2 := hdisp X' hX' t (by linarith)
        have h3 := hdisp X hX t (by linarith)
        rw [h'] at h3
        rw [norm_sub_rev] at h2
        have h7 := norm_sub_le_norm_sub_add_norm_sub (α r (X', Y)) (x₀ (X', Y)) (x₀ (X, Y))
        have h8 := norm_sub_le_norm_sub_add_norm_sub (x₀ (X', Y)) (α t (X', Y)) (x₀ (X, Y))
        have h9 := mul_le_mul_of_nonneg_left hr'.le hQ0.le
        have h10 := mul_le_mul_of_nonneg_left ht hQ0.le
        rw [mem_ball_iff_norm]; linarith
    have h0 := key (x := 0) ⟨by linarith, by linarith⟩
    simp only [(hα _ (hmem X hX)).1, (hα _ (hmem X' hX')).1] at h0
    exact e.symm.injective h0

/-- The derivative of the flow in the starting point: its determinant is `exp ∫₀ᵗ div b`, and it
maps the field at the start to the field at time `t`, §29.3 [sub:map-3]. -/
theorem flow_derivative : ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (Q : ℝ), 2 ≤ Q → ∀ (S : Set (ι → ℂ)) (b : (ι → ℂ) → ι → ℂ) (g : (ι → ℂ) → ℂ),
    TubeField Q S b g →
    ∀ Φ, RealFlow (Q ^ ℓ) (rePts S) (rePts (tube S (4 * Q)⁻¹)) (reField b) Φ →
    ∀ t : ℝ, |t| ≤ (Q ^ ℓ)⁻¹ → ∀ X ∈ rePts (tube S (4 * Q)⁻¹),
      ∃ D : (ι → ℝ) →L[ℝ] ι → ℝ, HasFDerivAt (Φ t) D X ∧
        D.det = Real.exp (∫ s in (0 : ℝ)..t,
          ∑ i, fderiv ℝ (reField b) (Φ s X) (Pi.single i 1) i) ∧
        D (reField b X) = reField b (Φ t X) := by
  refine ⟨8, fun ℓ hℓ ι _ _ Q hQ S b g hF Φ hΦ t ht X hX => ?_⟩
  obtain ⟨D, h1, h2, h3, -⟩ := (flow_core hF hQ (flow_pow hℓ hQ) hΦ hX).2 t ht
  exact ⟨D, h1, h2, h3⟩

/-- The change of the Gaussian law under the flow, with density `exp ∫₀ᵗ L_b`: the first term of
(29.8) [eq:P33]. -/
theorem flow_density : ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (Q : ℝ), 2 ≤ Q → ∀ (S : Set (ι → ℂ)) (b : (ι → ℂ) → ι → ℂ) (g : (ι → ℂ) → ℂ),
    TubeField Q S b g →
    ∀ Φ, RealFlow (Q ^ ℓ) (rePts S) (rePts (tube S (4 * Q)⁻¹)) (reField b) Φ →
    ∀ t : ℝ, |t| ≤ (Q ^ ℓ)⁻¹ → ∀ A ⊆ rePts (tube S (4 * Q)⁻¹), MeasurableSet A →
      (∀ X ∈ A, |∫ s in (0 : ℝ)..t, gaussDiv (reField b) (Φ s X)| ≤ Q * |t|) ∧
      stdGauss ι (Φ t '' A) = ∫⁻ X in A,
        ENNReal.ofReal (Real.exp (∫ s in (0 : ℝ)..t, gaussDiv (reField b) (Φ s X)))
          ∂stdGauss ι := by
  refine ⟨8, fun ℓ hℓ ι _ _ Q hQ S b g hF Φ hΦ t ht A hAS hA => ?_⟩
  have hq := flow_pow hℓ hQ
  have hcore := fun X (hX : X ∈ A) => flow_core hF hQ hq hΦ (hAS hX)
  refine ⟨fun X hX => ?_, ?_⟩
  · have h1 : ‖∫ s in (0 : ℝ)..t, gaussDiv (reField b) (Φ s X)‖ ≤ Q * |t - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      have hs' : |s| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
      exact flow_div hF ((hcore X hX).1 s (hs'.trans ht))
    rwa [sub_zero, Real.norm_eq_abs] at h1
  · choose! D hD using fun X (hX : X ∈ A) => (hcore X hX).2 t ht
    rw [stdGauss_image hA (Φ t) D (fun X hX => (hD X hX).1.hasFDerivWithinAt)
      ((hΦ.inj t ht).mono hAS)]
    refine setLIntegral_congr_fun hA fun X hX => ?_
    obtain ⟨-, h2, -, h4⟩ := hD X hX
    have h5 : 0 < (D X).det := by rw [h2]; exact Real.exp_pos _
    simp only [abs_of_pos h5, h4]

end AndersonEdge.Chart
