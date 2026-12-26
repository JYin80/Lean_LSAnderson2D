module

public import AndersonEdge.Chart.Form
public import AndersonEdge.Exposure.Semigroup
public import Anderson2D.Model.Finite
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Densities on Gaussian circles

The smoothed prior, its restriction and its images under a family of maps with holomorphic inverses,
and the representation (46.3) [eq:P37], (46.4) [eq:P38] of the image densities along rotations.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Exposure

open Chart

variable {S : Type} [Fintype S] [DecidableEq S] {K L : Type} [MeasurableSpace K] [MeasurableSpace L]

/-- The data of §46.2 [sub:exposure-2]. The selected joint density `q` of field and label relative
to the prior is at most `Λ₀` and carried by the retained set `Ret`. It is smoothed for the time
`r`, restricted to the inner domain `Dom`, normalized, and moved by the maps `T k`, `k ∈ adm`; the
result has the density `F k ℓ`. The inverse maps `Ψ k` and their log Jacobians `Λ k` are
holomorphic and at most `κ` away from the identity and from zero. The orbits are those of (29.6)
[eq:P31], with radius `u^{-C₁}`. -/
structure RotSystem (u C₁ r Λ₀ κ : ℝ) (π : Measure L) (adm : Set K) (q : (S → ℝ) × L → ℝ)
    (Dom Ret : Set ((S → ℝ) × L)) (T : K → (S → ℝ) × L → S → ℝ) (F : K → L → (S → ℝ) → ℝ)
    (DomC : L → Set (S → ℂ)) (Ψ : K → L → (S → ℂ) → S → ℂ) (Λ : K → L → (S → ℂ) → ℂ) : Prop where
  /-- The labels have a probability law. -/
  prior : IsProbabilityMeasure π
  /-- The selected density is measurable. -/
  meas_dens : Measurable q
  /-- The bounds of the selected density. -/
  dens_le : ∀ w, 0 ≤ q w ∧ q w ≤ Λ₀
  /-- The selected law has mass one. -/
  mass : ∫ w, q w ∂(stdGauss S).prod π = 1
  /-- It is carried by the retained set. -/
  dens_ret : ∀ w ∉ Ret, q w = 0
  /-- The inner domain is measurable. -/
  meas_dom : MeasurableSet Dom
  /-- The retained set is measurable. -/
  meas_ret : MeasurableSet Ret
  /-- Retained pairs are in the inner domain. -/
  ret_sub : Ret ⊆ Dom
  /-- The maps are measurable. -/
  meas_map : ∀ k, Measurable (T k)
  /-- The complex domain is open. -/
  isOpen : ∀ ℓ, IsOpen (DomC ℓ)
  /-- The inverse maps and their log Jacobians are holomorphic. -/
  hol : ∀ k ∈ adm, ∀ ℓ, DifferentiableOn ℂ (Ψ k ℓ) (DomC ℓ) ∧ DifferentiableOn ℂ (Λ k ℓ) (DomC ℓ)
  /-- They are small. -/
  small : ∀ k ∈ adm, ∀ ℓ, ∀ Z ∈ DomC ℓ, vlen (Ψ k ℓ Z - Z) ≤ κ ∧ ‖Λ k ℓ Z‖ ≤ κ
  /-- They invert the maps on the inner domain, whose image is in the complex domain; the log
  Jacobian is real there. -/
  inv : ∀ k ∈ adm, ∀ w ∈ Dom, Ψ k w.2 (cvec (T k w)) = cvec w.1 ∧
    (Λ k w.2 (cvec (T k w))).im = 0 ∧ cvec (T k w) ∈ DomC w.2
  /-- The maps are one-to-one and change the Gaussian law with density `exp (-Λ)`. -/
  density : ∀ k ∈ adm, ∀ ℓ, ∀ A ⊆ {x | (x, ℓ) ∈ Dom}, MeasurableSet A →
    stdGauss S ((fun x => T k (x, ℓ)) '' A) =
      ∫⁻ x in A, ENNReal.ofReal (Real.exp (-(Λ k ℓ (cvec (T k (x, ℓ)))).re)) ∂stdGauss S
  /-- The complex orbits of retained pairs. -/
  orbit : ∀ w ∈ Ret, ((stdGauss S).prod (stdGauss S)) {p | ∃ (α : ℝ) (z : ℂ) (v' : S → ℂ),
      |α| ≤ (u ^ (-C₁)) ^ 2 ∧ ‖z‖ ≤ u ^ (-C₁) ∧ vlen v' ≤ 9 * u ^ (-C₁) ∧
        orbitPt w.1 p.1 p.2 α z v' ∉ DomC w.2} ≤ ENNReal.ofReal (Real.exp (-(2 * u ^ 2)))
  /-- The real orbits of retained pairs are in the inner domain and are values of all the maps. -/
  orbit_real : ∀ w ∈ Ret, ((stdGauss S).prod (stdGauss S)) {p | ∃ (α θ : ℝ) (v' : S → ℝ),
      |α| ≤ (u ^ (-C₁)) ^ 2 ∧ |θ| ≤ u ^ (-C₁) ∧ vlen v' ≤ 9 * u ^ (-C₁) ∧
        let X : S → ℝ := fun x =>
          (w.1 x * Real.cos α + p.1 x * Real.sin α) * Real.cos θ + p.2 x * Real.sin θ + v' x
        ¬ ((X, w.2) ∈ Dom ∧ ∀ k ∈ adm, ∃ X', (X', w.2) ∈ Dom ∧ T k (X', w.2) = X)} ≤
    ENNReal.ofReal (Real.exp (-(2 * u ^ 2)))
  /-- The output densities are jointly measurable. -/
  meas_out : Measurable fun w : K × (L × (S → ℝ)) => F w.1 w.2.1 w.2.2
  /-- The output density at the image of a point of the inner domain. -/
  out : ∀ k ∈ adm, ∀ w ∈ Dom, F k w.2 (T k w) =
    (∫ w', Dom.indicator (fun w' => semi r (fun x => q (x, w'.2)) w'.1) w' ∂(stdGauss S).prod π)⁻¹ *
      semi r (fun x => q (x, w.2)) w.1 * Real.exp (Λ k w.2 (cvec (T k w))).re
  /-- The output density is zero off the image and at the other parameters. -/
  out_off : ∀ k ℓ z, (k ∈ adm → ∀ x, (x, ℓ) ∈ Dom → T k (x, ℓ) ≠ z) → F k ℓ z = 0

/-- The conclusion of (46.3) [eq:P37] and (46.4) [eq:P38] for one family `F` of densities on the
pairs of `𝒷`: with `R = u^{-C₁}`, `F(X_θ) = L_θ (P_r f)(X_θ + η_θ)` for real `|θ| ≤ R/100`, where
`L` and `η` are holomorphic and at most `2` on `|z| < R/50`. -/
structure IsCircle (u C₁ r Λ₀ : ℝ) (π : Measure L) (f F : L → (S → ℝ) → ℝ)
    (𝒷 : Set (L × ((S → ℝ) × (S → ℝ)))) (Lf : L × ((S → ℝ) × (S → ℝ)) → ℂ → ℂ)
    (η : L × ((S → ℝ) × (S → ℝ)) → ℂ → S → ℂ) : Prop where
  /-- The labels have a probability law. -/
  prior : IsProbabilityMeasure π
  /-- The first family is measurable. -/
  meas_dens : Measurable fun w : L × (S → ℝ) => f w.1 w.2
  /-- The bounds of the first family. -/
  dens_le : ∀ ℓ x, 0 ≤ f ℓ x ∧ f ℓ x ≤ Λ₀
  /-- The second family is measurable. -/
  meas_out : Measurable fun w : L × (S → ℝ) => F w.1 w.2
  /-- The bounds of the second family. -/
  out_le : ∀ ℓ x, 0 ≤ F ℓ x ∧ F ℓ x ≤ 3 * Λ₀
  /-- The set of pairs is measurable. -/
  meas_set : MeasurableSet 𝒷
  /-- The coefficients are measurable at each real angle. -/
  meas_coeff : ∀ θ : ℝ, Measurable (fun w => Lf w θ) ∧ Measurable fun w => η w θ
  /-- The coefficients are holomorphic. -/
  hol : ∀ w ∈ 𝒷, DifferentiableOn ℂ (Lf w) (Metric.ball 0 (u ^ (-C₁) / 50)) ∧
    DifferentiableOn ℂ (η w) (Metric.ball 0 (u ^ (-C₁) / 50))
  /-- The coefficients are bounded. -/
  bound : ∀ w ∈ 𝒷, ∀ z : ℂ, ‖z‖ < u ^ (-C₁) / 50 → ‖Lf w z‖ ≤ 2 ∧ vlen (η w z) ≤ 2
  /-- The coefficients are real at real angles. -/
  real : ∀ w ∈ 𝒷, ∀ θ : ℝ, |θ| ≤ u ^ (-C₁) / 100 →
    (Lf w θ).im = 0 ∧ 1 / 2 ≤ (Lf w θ).re ∧ ∀ i, (η w θ i).im = 0
  /-- (46.3) [eq:P37]. -/
  rep : ∀ w ∈ 𝒷, ∀ θ : ℝ, |θ| ≤ u ^ (-C₁) / 100 → F w.1 (rotPt w.2 θ) =
    (Lf w θ).re * semi r (f w.1) (fun i => rotPt w.2 θ i + (η w θ i).re)
  /-- The law of the preimage and of the rotated direction is at most twice the Gaussian law. -/
  dominated : ∀ θ : ℝ, |θ| ≤ u ^ (-C₁) / 100 → ∀ ℓ,
    (((stdGauss S).prod (stdGauss S)).restrict {p | (ℓ, p) ∈ 𝒷}).map
        (fun p => ((fun i => rotPt p θ i + (η (ℓ, p) θ i).re), rotPt p (θ + Real.pi / 2))) ≤
      (2 : ℝ≥0∞) • (stdGauss S).prod (stdGauss S)
  /-- (46.4) [eq:P38]. -/
  exception : ∀ θ : ℝ, |θ| ≤ u ^ (-C₁) / 200 →
    ∫⁻ ℓ, ∫⁻ p in {p | (ℓ, p) ∉ 𝒷}, ENNReal.ofReal (F ℓ (rotPt p θ))
      ∂(stdGauss S).prod (stdGauss S) ∂π ≤ ENNReal.ofReal (Real.exp (-u ^ 2))

/-! ### Images of Borel sets -/

section Analytic

open Filter Topology Set

/-- An analytic set is measurable for the completion of every finite measure. -/
private theorem circle_analytic_null {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {s : Set α} (hs : AnalyticSet s)
    (μ : Measure α) [IsFiniteMeasure μ] : NullMeasurableSet s μ := by
  obtain ⟨β, _, _, f₀, hf₀, rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 hs
  rcases isEmpty_or_nonempty β with hβ | hβ
  · rw [range_eq_empty]; exact MeasurableSet.empty.nullMeasurableSet
  obtain ⟨g, hg, hgs⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  rw [← hgs.range_comp]
  have hf := hf₀.comp hg
  generalize f₀ ∘ g = f at hf
  -- compact sets of almost full measure
  have key : ∀ c < μ (range f), ∃ K ⊆ range f, MeasurableSet K ∧ c ≤ μ K := by
    intro c hc
    -- the cylinders
    have step : ∀ (n : ℕ) (t : Set (ℕ → ℕ)), c < μ (f '' t) →
        ∃ b, c < μ (f '' (t ∩ {x | x n ≤ b})) := by
      intro n t ht
      have e : f '' t = ⋃ b, f '' (t ∩ {x | x n ≤ b}) := by
        rw [← image_iUnion, ← inter_iUnion]
        congr 1
        refine (inter_eq_left.2 fun x _ => mem_iUnion.2 ⟨x n, by simp⟩).symm
      rw [e, Monotone.measure_iUnion, lt_iSup_iff] at ht
      · exact ht
      · intro a b hab
        exact image_mono (inter_subset_inter_right _ fun x hx => le_trans hx hab)
    choose! B hB using step
    let C : ℕ → Set (ℕ → ℕ) := fun n =>
      Nat.rec univ (fun n t => t ∩ {x | x n ≤ B n t}) n
    let b : ℕ → ℕ := fun n => B n (C n)
    have hCs : ∀ n, C (n + 1) = C n ∩ {x | x n ≤ b n} := fun n => rfl
    have hCc : ∀ n, c < μ (f '' C n) := by
      intro n
      induction n with
      | zero => simpa [C] using hc
      | succ n ih => exact hB n _ ih
    have hCm : ∀ n x, x ∈ C n ↔ ∀ i < n, x i ≤ b i := by
      intro n
      induction n with
      | zero => intro x; simp [C]
      | succ n ih =>
        intro x
        rw [hCs, mem_inter_iff, ih, mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩ i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
          exacts [h1 i h, h2]
        · intro h
          exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
    have hK : IsCompact (univ.pi fun i => Iic (b i)) :=
      isCompact_univ_pi fun i => (finite_Iic (b i)).isCompact
    refine ⟨f '' (univ.pi fun i => Iic (b i)), image_subset_range _ _,
      (hK.image hf).isClosed.measurableSet, ?_⟩
    have hsub : ⋂ n, closure (f '' C n) ⊆ f '' (univ.pi fun i => Iic (b i)) := by
      intro y hy
      by_contra hny
      obtain ⟨U, V, hU, hV, hyU, hKV, hUV⟩ :=
        SeparatedNhds.of_isCompact_isCompact (isCompact_singleton (x := y)) (hK.image hf)
          (disjoint_singleton_left.2 hny)
      have h1 : ∀ n, ∃ x ∈ C n, f x ∈ U := by
        intro n
        obtain ⟨z, hz, x, hx, rfl⟩ :=
          mem_closure_iff.1 (mem_iInter.1 hy n) U hU (hyU rfl)
        exact ⟨x, hx, hz⟩
      choose x hx hxU using h1
      have h2 : ∀ n, (fun i => min (x n i) (b i)) ∈ univ.pi fun i => Iic (b i) :=
        fun n i _ => mem_Iic.2 (min_le_right _ _)
      obtain ⟨z, hz, φ, hφ, hlim⟩ := hK.tendsto_subseq h2
      have h3 : Tendsto (fun n => x (φ n)) atTop (𝓝 z) := by
        rw [tendsto_pi_nhds] at hlim ⊢
        intro i
        refine (hlim i).congr' ?_
        filter_upwards [eventually_gt_atTop i] with n hn
        exact min_eq_left ((hCm _ _).1 (hx (φ n)) i (hn.trans_le (hφ.id_le n)))
      have h4 : ∀ᶠ n in atTop, f (x (φ n)) ∈ V :=
        ((hf.tendsto z).comp h3) (hV.mem_nhds (hKV (mem_image_of_mem _ hz)))
      obtain ⟨n, hn⟩ := h4.exists
      exact disjoint_left.1 hUV (hxU _) hn
    refine le_trans ?_ (measure_mono hsub)
    rw [Antitone.measure_iInter]
    · exact le_iInf fun n => (hCc n).le.trans (measure_mono subset_closure)
    · refine antitone_nat_of_succ_le fun n => closure_mono (image_mono ?_)
      rw [hCs]; exact inter_subset_left
    · exact fun n => isClosed_closure.measurableSet.nullMeasurableSet
    · exact ⟨0, measure_ne_top _ _⟩
  choose! K hKs hKm hKc using key
  rcases eq_or_ne (μ (range f)) 0 with h0 | h0
  · exact .of_null h0
  obtain ⟨c, -, hc, hlim⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 h0)
  have hsub : ⋃ n, K (c n) ⊆ range f := iUnion_subset fun n => hKs _ (hc n).2
  have hm : MeasurableSet (⋃ n, K (c n)) := .iUnion fun n => hKm _ (hc n).2
  refine hm.nullMeasurableSet.congr (ae_eq_of_subset_of_measure_ge hsub ?_ hm.nullMeasurableSet
    (measure_ne_top _ _))
  exact le_of_tendsto' hlim fun n =>
    (hKc _ (hc n).2).trans (measure_mono (subset_iUnion (fun n => K (c n)) n))

/-- So is the image of a Borel set under a Borel map. -/
private theorem circle_null_image {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {f : X → Y} (hf : Measurable f) {s : Set X}
    (hs : MeasurableSet s) (μ : Measure Y) [IsFiniteMeasure μ] : NullMeasurableSet (f '' s) μ := by
  let _ := upgradeStandardBorel Y
  exact circle_analytic_null (hs.analyticSet_image hf) μ

end Analytic

/-! ### Holomorphic extensions of a measurable family -/

section Select

open Filter Topology Set Metric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The extension by zero of a function on a closed disk. -/
def circle_ext {ρ : ℝ} (f : C(closedBall (0 : ℂ) ρ, V)) (z : ℂ) : V :=
  open Classical in if h : z ∈ closedBall (0 : ℂ) ρ then f ⟨z, h⟩ else 0

/-- The functions on a closed disk that are holomorphic inside and at most `B`. -/
def circle_hol (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] (ρ B : ℝ) :
    Set C(closedBall (0 : ℂ) ρ, V) :=
  {f | DifferentiableOn ℂ (circle_ext f) (ball 0 ρ) ∧ ∀ z, ‖f z‖ ≤ B}

omit [NormedSpace ℂ V] in
private theorem circle_ext_apply {ρ : ℝ} (f : C(closedBall (0 : ℂ) ρ, V)) {z : ℂ}
    (h : z ∈ closedBall (0 : ℂ) ρ) : circle_ext f z = f ⟨z, h⟩ := dite_eq_left h

private theorem circle_hol_closed [CompleteSpace V] (ρ B : ℝ) : IsClosed (circle_hol V ρ B) := by
  rw [circle_hol, ofPred_and]
  refine IsClosed.inter ?_ ?_
  · refine IsSeqClosed.isClosed fun F f hF hlim => ?_
    refine TendstoLocallyUniformlyOn.differentiableOn (F := fun n => circle_ext (F n))
      (φ := atTop) ?_ (Eventually.of_forall hF) isOpen_ball
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with n hn z hz
    have hz' := ball_subset_closedBall hz
    rw [circle_ext_apply _ hz', circle_ext_apply _ hz', dist_comm]
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt hn
  · have : {f : C(closedBall (0 : ℂ) ρ, V) | ∀ z, ‖f z‖ ≤ B} = ⋂ z, {f | ‖f z‖ ≤ B} := by
      ext; simp
    change IsClosed {f : C(closedBall (0 : ℂ) ρ, V) | ∀ z, ‖f z‖ ≤ B}
    rw [this]
    exact isClosed_iInter fun z => isClosed_le (by fun_prop) continuous_const

/-- A real angle, cut off at `± ρ`, as a point of the disk. -/
def circle_clamp {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) : closedBall (0 : ℂ) ρ :=
  ⟨((max (-ρ) (min ρ θ) : ℝ) : ℂ), by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩

private theorem circle_clamp_cont {ρ : ℝ} (hρ : 0 ≤ ρ) : Continuous (circle_clamp hρ) := by
  unfold circle_clamp; fun_prop

private theorem circle_clamp_eq {ρ : ℝ} (hρ : 0 ≤ ρ) {θ : ℝ} (hθ : |θ| < ρ) :
    ((circle_clamp hρ θ : closedBall (0 : ℂ) ρ) : ℂ) = θ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hθ
  change ((max (-ρ) (min ρ θ) : ℝ) : ℂ) = θ
  rw [min_eq_right h2.le, max_eq_right h1.le]

private theorem circle_select {W : Type*} [MeasurableSpace W] [StandardBorelSpace W]
    [CompleteSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure W) [IsFiniteMeasure μ] {ρ : ℝ} (hρ : 0 < ρ) (B : ℝ) {I : Set (W × ℝ)}
    (hI : MeasurableSet I) {g : W × ℝ → V} (hg : Measurable g) :
    NullMeasurableSet {w | ∃ f : ℂ → V, ContinuousOn f (closedBall 0 ρ) ∧
      DifferentiableOn ℂ f (ball 0 ρ) ∧ (∀ z ∈ closedBall (0 : ℂ) ρ, ‖f z‖ ≤ B) ∧
      ∀ θ : ℝ, |θ| < ρ → (w, θ) ∈ I ∧ f θ = g (w, θ)} μ := by
  let _ : MeasurableSpace C(closedBall (0 : ℂ) ρ, V) := borel _
  have _ : BorelSpace C(closedBall (0 : ℂ) ρ, V) := ⟨rfl⟩
  set c := circle_clamp hρ.le with hc
  have hcc : Continuous c := circle_clamp_cont hρ.le
  have hH := (circle_hol_closed (V := V) ρ B).measurableSet
  have hev : Measurable fun p : C(closedBall (0 : ℂ) ρ, V) × ℝ => p.1 (c p.2) :=
    Continuous.measurable (by fun_prop)
  set Q : Set (W × C(closedBall (0 : ℂ) ρ, V)) :=
    {p | p.2 ∈ circle_hol V ρ B ∧ ∀ q : ℚ, |(q : ℝ)| < ρ → p.2 (c q) = g (p.1, (q : ℝ))} with hQ
  have hQm : MeasurableSet Q := by
    rw [hQ, ofPred_and]
    refine (measurable_snd hH).inter ?_
    have : {p : W × C(closedBall (0 : ℂ) ρ, V) |
        ∀ q : ℚ, |(q : ℝ)| < ρ → p.2 (c q) = g (p.1, (q : ℝ))} =
        ⋂ (q : ℚ) (_ : |(q : ℝ)| < ρ), {p | p.2 (c q) = g (p.1, (q : ℝ))} := by ext; simp
    refine this ▸ .iInter fun q => .iInter fun _ => measurableSet_eq_fun ?_ ?_
    · exact hev.comp (measurable_snd.prodMk measurable_const)
    · exact hg.comp (measurable_fst.prodMk measurable_const)
  set P : Set (W × (ℝ × C(closedBall (0 : ℂ) ρ, V))) :=
    {p | (p.1, p.2.2) ∈ Q ∧ |p.2.1| < ρ ∧ ¬ ((p.1, p.2.1) ∈ I ∧ p.2.2 (c p.2.1) = g (p.1, p.2.1))}
    with hP
  have hPm : MeasurableSet P := by
    rw [hP, ofPred_and, ofPred_and, ← compl_ofPred, ofPred_and]
    refine ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hQm).inter
      ((measurableSet_lt (by fun_prop) measurable_const).inter (MeasurableSet.compl ?_))
    refine MeasurableSet.inter ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hI)
      (measurableSet_eq_fun ?_ ?_)
    · exact hev.comp ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_snd))
    · exact hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h1 := circle_null_image measurable_fst hQm μ
  have h2 := circle_null_image measurable_fst hPm μ
  convert h1.inter h2.compl using 1
  ext w
  constructor
  · rintro ⟨f, hfc, hfd, hfB, hf⟩
    set f₀ : C(closedBall (0 : ℂ) ρ, V) := ⟨_, hfc.domRestrict⟩ with hf₀
    have hf₀a : ∀ θ : ℝ, |θ| < ρ → f₀ (c θ) = f θ := by
      intro θ hθ
      change f (c θ) = _
      rw [circle_clamp_eq hρ.le hθ]
    have hfH : f₀ ∈ circle_hol V ρ B := by
      refine ⟨hfd.congr fun z hz => ?_, fun z => hfB z z.property⟩
      rw [circle_ext_apply _ (ball_subset_closedBall hz)]; rfl
    refine ⟨⟨(w, f₀), ⟨hfH, fun q hq => ?_⟩, rfl⟩, ?_⟩
    · exact (hf₀a _ hq).trans (hf q hq).2
    · rintro ⟨⟨w', θ, f'⟩, ⟨⟨hH', hq'⟩, hθ, hn⟩, rfl⟩
      refine hn ⟨(hf θ hθ).1, ?_⟩
      rw [← (hf θ hθ).2, ← hf₀a θ hθ]
      have hcl : IsClosed {t : ℝ | f' (c t) = f₀ (c t)} :=
        isClosed_eq (by fun_prop) (by fun_prop)
      have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
      have hO : IsOpen {t : ℝ | |t| < ρ} := isOpen_lt (by fun_prop) continuous_const
      refine closure_minimal ?_ hcl (hd.open_subset_closure_inter hO hθ)
      rintro _ ⟨hq, q, rfl⟩
      exact (hq' q hq).trans (((hf₀a _ hq).trans (hf q hq).2).symm)
  · rintro ⟨⟨⟨w', f⟩, hfQ, rfl⟩, hn⟩
    refine ⟨circle_ext f, ?_, hfQ.1.1, fun z hz => ?_, fun θ hθ => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      convert f.continuous using 1
      ext z
      exact circle_ext_apply f z.property
    · rw [circle_ext_apply _ hz]; exact hfQ.1.2 _
    · by_contra hcon
      refine hn ⟨(w', θ, f), ⟨hfQ, hθ, fun h => hcon ⟨h.1, ?_⟩⟩, rfl⟩
      have hm : (θ : ℂ) ∈ closedBall (0 : ℂ) ρ := by
        rw [mem_closedBall_zero_iff, Complex.norm_real]; exact hθ.le
      rw [circle_ext_apply _ hm, ← h.2]
      congr 1
      exact Subtype.ext (circle_clamp_eq hρ.le hθ).symm

end Select

/-! ### Gaussian pairs and the smoothing -/

section Smooth

open ProbabilityTheory Filter Topology Set

variable {S : Type*} [Fintype S]

private theorem circle_prob : IsProbabilityMeasure (stdGauss S) := by
  unfold stdGauss; infer_instance

attribute [local instance] circle_prob

omit [Fintype S] in
private theorem circle_rot_add (p : (S → ℝ) × (S → ℝ)) (θ φ : ℝ) :
    rotPt (rotPt p θ, rotPt p (θ + Real.pi / 2)) φ = rotPt p (θ + φ) := by
  funext i
  simp only [rotPt]
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add, Real.sin_add]
  ring

omit [Fintype S] in
private theorem circle_rot_zero (p : (S → ℝ) × (S → ℝ)) : rotPt p 0 = p.1 := by
  funext i; simp [rotPt]

omit [Fintype S] in
private theorem circle_rot_quarter (p : (S → ℝ) × (S → ℝ)) : rotPt p (Real.pi / 2) = p.2 := by
  funext i; simp [rotPt]

omit [Fintype S] in
private theorem circle_rot_meas (θ : ℝ) :
    Measurable fun p : (S → ℝ) × (S → ℝ) => rotPt p θ := by
  unfold rotPt; fun_prop

private theorem circle_mp (θ : ℝ) :
    MeasurePreserving (fun p : (S → ℝ) × (S → ℝ) => (rotPt p θ, rotPt p (θ + Real.pi / 2)))
      ((stdGauss S).prod (stdGauss S)) ((stdGauss S).prod (stdGauss S)) := by
  have h1 : MeasurePreserving (ContinuousLinearMap.rotation (E := ℝ) θ)
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨(ContinuousLinearMap.rotation (E := ℝ) θ).continuous.measurable,
      IsGaussian.map_rotation_eq_self (by simp) θ⟩
  have h2 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ S (fun _ => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1)
  have h3 := measurePreserving_pi (fun _ : S => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ : S => (gaussianReal 0 1).prod (gaussianReal 0 1)) (fun _ => h1)
  have h4 : MeasurePreserving _ ((stdGauss S).prod (stdGauss S))
      ((stdGauss S).prod (stdGauss S)) := h2.comp (h3.comp (h2.symm _))
  convert h4 using 1
  funext p
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change p.1 i * Real.cos θ + p.2 i * Real.sin θ = Real.cos θ • p.1 i + Real.sin θ • p.2 i
    simp only [smul_eq_mul]; ring
  · change p.1 i * Real.cos (θ + Real.pi / 2) + p.2 i * Real.sin (θ + Real.pi / 2) =
      -Real.sin θ • p.1 i + Real.cos θ • p.2 i
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    simp only [smul_eq_mul]; ring

private theorem circle_shift_null (y : S → ℝ) {A : Set (S → ℝ)} (hA : stdGauss S A = 0) :
    stdGauss S ((fun x => x + y) ⁻¹' A) = 0 := by
  have h1 : stdGauss S ≪ (volume : Measure (S → ℝ)) := by
    rw [volume_pi]
    exact Anderson2D.finite_pi_absolutelyContinuous
      (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  have h2 : (volume : Measure (S → ℝ)) ≪ stdGauss S := by
    rw [volume_pi]
    exact Anderson2D.finite_pi_absolutelyContinuous
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  refine h1 ?_
  rw [measure_preimage_add_right]
  exact h2 hA

variable [DecidableEq S]

/-- The smoothed density as an integral of nonnegative functions. -/
private theorem circle_semi_lint {f : (S → ℝ) → ℝ} {B t : ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) (ht : 0 ≤ t) (x : S → ℝ) :
    ENNReal.ofReal (semi t f x) = 2⁻¹ *
      ((∫⁻ y, ENNReal.ofReal (f (rotPt (x, y) (Real.arccos (Real.exp (-t))))) ∂stdGauss S) +
        ∫⁻ y, ENNReal.ofReal (f (rotPt (x, y) (-Real.arccos (Real.exp (-t))))) ∂stdGauss S) := by
  have hm : ∀ s, Measurable fun y => f (rotPt (x, y) s) := fun s =>
    hf.comp ((circle_rot_meas s).comp measurable_prodMk_left)
  have hi : ∀ s, Integrable (fun y => f (rotPt (x, y) s)) (stdGauss S) := fun s =>
    Integrable.of_bound (hm s).aestronglyMeasurable B (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (h0 _)]; exact hB _)
  rw [semi_rotation hf (B := B) (fun x => by rw [abs_of_nonneg (h0 x)]; exact hB x) ht x,
    integral_div, integral_add (hi _) (hi _), div_eq_inv_mul,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (integral_nonneg fun _ => h0 _)
      (integral_nonneg fun _ => h0 _), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal (hi _) (Eventually.of_forall fun _ => h0 _),
    ofReal_integral_eq_lintegral_ofReal (hi _) (Eventually.of_forall fun _ => h0 _)]

private theorem circle_semi_nonneg {f : (S → ℝ) → ℝ} {B t : ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) (ht : 0 ≤ t) (x : S → ℝ) : 0 ≤ semi t f x := by
  rw [semi_rotation hf (B := B) (fun x => by rw [abs_of_nonneg (h0 x)]; exact hB x) ht x]
  exact integral_nonneg fun y => div_nonneg (add_nonneg (h0 _) (h0 _)) zero_le_two

private theorem circle_semi_le {f : (S → ℝ) → ℝ} {B t : ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) (ht : 0 ≤ t) (x : S → ℝ) : semi t f x ≤ B :=
  (le_abs_self _).trans ((semi_basic hf hf
    (fun x => by rw [abs_of_nonneg (h0 x)]; exact hB x)
    (fun x => by rw [abs_of_nonneg (h0 x)]; exact hB x) ht ht).2.1 x)

omit [DecidableEq S] in
private theorem circle_swap {f φ : (S → ℝ) → ℝ≥0∞} (hf : Measurable f) (hφ : Measurable φ)
    (s : ℝ) : ∫⁻ x, φ x * ∫⁻ y, f (rotPt (x, y) s) ∂stdGauss S ∂stdGauss S =
      ∫⁻ x, f x * ∫⁻ y, φ (rotPt (x, y) (-s)) ∂stdGauss S ∂stdGauss S := by
  have hr := fun s : ℝ => circle_rot_meas (S := S) s
  have e1 : ∀ (a b : (S → ℝ) → ℝ≥0∞) (s : ℝ), Measurable a → Measurable b →
      ∫⁻ x, a x * ∫⁻ y, b (rotPt (x, y) s) ∂stdGauss S ∂stdGauss S =
        ∫⁻ p, a p.1 * b (rotPt p s) ∂(stdGauss S).prod (stdGauss S) := by
    intro a b s ha hb
    rw [lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    have hbx : Measurable fun y => b (rotPt (x, y) s) :=
      hb.comp ((hr s).comp measurable_prodMk_left)
    exact (lintegral_const_mul _ hbx).symm
  rw [e1 _ _ _ hφ hf, e1 _ _ _ hf hφ, ← (circle_mp (-s)).lintegral_comp (by fun_prop)]
  refine lintegral_congr fun p => ?_
  rw [circle_rot_add, neg_add_cancel, circle_rot_zero, mul_comm]

/-- The smoothing moves to the test function. -/
private theorem circle_dual {f : (S → ℝ) → ℝ} {φ : (S → ℝ) → ℝ≥0∞} {B t : ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) (ht : 0 ≤ t) (hφ : Measurable φ) :
    ∫⁻ x, φ x * ENNReal.ofReal (semi t f x) ∂stdGauss S = 2⁻¹ *
      ((∫⁻ x, ENNReal.ofReal (f x) *
          ∫⁻ y, φ (rotPt (x, y) (-Real.arccos (Real.exp (-t)))) ∂stdGauss S ∂stdGauss S) +
        ∫⁻ x, ENNReal.ofReal (f x) *
          ∫⁻ y, φ (rotPt (x, y) (Real.arccos (Real.exp (-t)))) ∂stdGauss S ∂stdGauss S) := by
  have hr := fun s : ℝ => circle_rot_meas (S := S) s
  have hF : Measurable fun x => ENNReal.ofReal (f x) := hf.ennreal_ofReal
  have hm : ∀ s, Measurable fun x => ∫⁻ y, ENNReal.ofReal (f (rotPt (x, y) s)) ∂stdGauss S :=
    fun s => (hF.comp (hr s)).lintegral_prod_right'
  simp_rw [circle_semi_lint hf h0 hB ht]
  have e : ∀ x, φ x * (2⁻¹ *
      ((∫⁻ y, ENNReal.ofReal (f (rotPt (x, y) (Real.arccos (Real.exp (-t))))) ∂stdGauss S) +
        ∫⁻ y, ENNReal.ofReal (f (rotPt (x, y) (-Real.arccos (Real.exp (-t))))) ∂stdGauss S)) =
      2⁻¹ * (φ x * (∫⁻ y, ENNReal.ofReal (f (rotPt (x, y) (Real.arccos (Real.exp (-t)))))
          ∂stdGauss S) +
        φ x * ∫⁻ y, ENNReal.ofReal (f (rotPt (x, y) (-Real.arccos (Real.exp (-t)))))
          ∂stdGauss S) := fun x => by ring
  have hp : ∀ s, Measurable fun x =>
      φ x * ∫⁻ y, ENNReal.ofReal (f (rotPt (x, y) s)) ∂stdGauss S := fun s => hφ.mul (hm s)
  simp_rw [e]
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left (hp _), circle_swap hF hφ,
    circle_swap hF hφ, neg_neg]

private theorem circle_dual_le {f : (S → ℝ) → ℝ} {φ : (S → ℝ) → ℝ≥0∞} {B t : ℝ} {c : ℝ≥0∞}
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) (ht : 0 ≤ t) (hφ : Measurable φ)
    (h : ∀ x, f x ≠ 0 → ∀ s, |s| = Real.arccos (Real.exp (-t)) →
      ∫⁻ y, φ (rotPt (x, y) s) ∂stdGauss S ≤ c) :
    ∫⁻ x, φ x * ENNReal.ofReal (semi t f x) ∂stdGauss S ≤
      c * ∫⁻ x, ENNReal.ofReal (f x) ∂stdGauss S := by
  have hF : Measurable fun x => ENNReal.ofReal (f x) := hf.ennreal_ofReal
  have ha := Real.arccos_nonneg (Real.exp (-t))
  have key : ∀ s, |s| = Real.arccos (Real.exp (-t)) →
      ∫⁻ x, ENNReal.ofReal (f x) * ∫⁻ y, φ (rotPt (x, y) s) ∂stdGauss S ∂stdGauss S ≤
        c * ∫⁻ x, ENNReal.ofReal (f x) ∂stdGauss S := by
    intro s hs
    rw [← lintegral_const_mul _ hF]
    refine lintegral_mono fun x => ?_
    rcases eq_or_ne (f x) 0 with h1 | h1
    · simp [h1]
    · rw [mul_comm]; exact mul_le_mul_left (h x h1 s hs) _
  rw [circle_dual hf h0 hB ht hφ]
  refine (mul_le_mul_right (add_le_add (key _ (by rw [abs_neg, abs_of_nonneg ha]))
    (key _ (abs_of_nonneg ha))) _).trans_eq ?_
  rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

private theorem circle_dual_one {f : (S → ℝ) → ℝ} {B t : ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) (ht : 0 ≤ t) :
    ∫⁻ x, ENNReal.ofReal (semi t f x) ∂stdGauss S = ∫⁻ x, ENNReal.ofReal (f x) ∂stdGauss S := by
  have h := circle_dual hf h0 hB ht (φ := fun _ => 1) measurable_const
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at h
  rw [h, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- A smoothed nonnegative density vanishes everywhere or nowhere. -/
private theorem circle_semi_zero {f : (S → ℝ) → ℝ} {B t : ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) (ht : 0 < t) {x₀ : S → ℝ} (h : semi t f x₀ = 0)
    (x : S → ℝ) : semi t f x = 0 := by
  set a := Real.arccos (Real.exp (-t)) with ha
  have hs : Real.sin a ≠ 0 := by
    rw [ha, Real.sin_arccos, Real.sqrt_ne_zero', sub_pos, sq, ← Real.exp_add, Real.exp_lt_one_iff]
    linarith
  have hm : ∀ x s, Measurable fun y => ENNReal.ofReal (f (rotPt (x, y) s)) := fun x s =>
    (hf.comp ((circle_rot_meas s).comp measurable_prodMk_left)).ennreal_ofReal
  have e := circle_semi_lint hf h0 hB ht.le x₀
  rw [h, ENNReal.ofReal_zero, eq_comm, mul_eq_zero, or_iff_right (by simp), add_eq_zero] at e
  have key : ∀ s, Real.sin s ≠ 0 → Real.cos s = Real.cos a →
      ∫⁻ y, ENNReal.ofReal (f (rotPt (x₀, y) s)) ∂stdGauss S = 0 →
      ∫⁻ y, ENNReal.ofReal (f (rotPt (x, y) s)) ∂stdGauss S = 0 := by
    intro s hs _ h1
    rw [lintegral_eq_zero_iff (hm _ _)] at h1 ⊢
    have h2 := circle_shift_null (fun i => (x i - x₀ i) * Real.cos s / Real.sin s) (ae_iff.1 h1)
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy => ?_) h2
    refine fun h3 => hy ?_
    have e3 : rotPt (x, y) s =
        rotPt (x₀, y + fun i => (x i - x₀ i) * Real.cos s / Real.sin s) s := by
      funext i
      simp only [rotPt, Pi.add_apply]
      field_simp
      ring
    change ENNReal.ofReal (f (rotPt (x, y) s)) = 0
    rw [e3]
    exact h3
  have e2 := circle_semi_lint hf h0 hB ht.le x
  rw [key _ hs rfl e.1, key _ (by rwa [Real.sin_neg, neg_ne_zero]) (Real.cos_neg _) e.2, add_zero,
    mul_zero, ENNReal.ofReal_eq_zero] at e2
  exact le_antisymm e2 (circle_semi_nonneg hf h0 hB ht.le x)

private theorem circle_semi_meas {L : Type*} [MeasurableSpace L] {q : (S → ℝ) × L → ℝ} {B t : ℝ}
    (hq : Measurable q) (hB : ∀ w, |q w| ≤ B) (ht : 0 ≤ t) :
    Measurable fun w : (S → ℝ) × L => semi t (fun x => q (x, w.2)) w.1 := by
  have e : (fun w : (S → ℝ) × L => semi t (fun x => q (x, w.2)) w.1) = fun w =>
      ∫ y, (q (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2) +
        q (rotPt (w.1, y) (-Real.arccos (Real.exp (-t))), w.2)) / 2 ∂stdGauss S :=
    funext fun w => semi_rotation (hq.comp measurable_prodMk_right) (fun x => hB _) ht w.1
  rw [e]
  have hr : ∀ s : ℝ, Measurable fun p : ((S → ℝ) × L) × (S → ℝ) =>
      q (rotPt (p.1.1, p.2) s, p.1.2) := fun s =>
    hq.comp (((circle_rot_meas s).comp (by fun_prop)).prodMk (by fun_prop))
  have h2 : StronglyMeasurable (Function.uncurry fun (w : (S → ℝ) × L) (y : S → ℝ) =>
      (q (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2) +
        q (rotPt (w.1, y) (-Real.arccos (Real.exp (-t))), w.2)) / 2) :=
    (((hr _).add (hr _)).div_const 2).stronglyMeasurable
  exact h2.integral_prod_right.measurable

omit [DecidableEq S] in
/-- Change of variables from the image of a map. -/
private theorem circle_cov {D : Set (S → ℝ)} (hD : MeasurableSet D) {T : (S → ℝ) → S → ℝ}
    (hT : Measurable T) {J : (S → ℝ) → ℝ≥0∞} (hJ : Measurable J)
    (hd : ∀ A ⊆ D, MeasurableSet A → stdGauss S (T '' A) = ∫⁻ x in A, J x ∂stdGauss S)
    {φ : (S → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    (h0 : ∀ y ∉ T '' D, φ y = 0) :
    ∫⁻ y, φ y ∂stdGauss S = ∫⁻ x in D, φ (T x) * J x ∂stdGauss S := by
  have e : (stdGauss S).restrict (T '' D) =
      (((stdGauss S).restrict D).withDensity J).map T := by
    ext A hA
    rw [Measure.restrict_apply hA, Measure.map_apply hT hA, withDensity_apply _ (hT hA),
      Measure.restrict_restrict (hT hA), ← hd _ inter_subset_right ((hT hA).inter hD)]
    congr 1
    rw [inter_comm (T ⁻¹' A), image_inter_preimage, inter_comm]
  rw [← setLIntegral_eq_of_support_subset (s := T '' D)
    (fun y hy => by_contra fun h => hy (h0 y h)), e, lintegral_map hφ hT,
    lintegral_withDensity_eq_lintegral_mul _ hJ (g := fun x => φ (T x)) (hφ.comp hT)]
  exact lintegral_congr fun x => mul_comm _ _

end Smooth

/-! ### The system at one parameter -/

section System

open Filter Topology Set

attribute [local instance] circle_prob

/-- The smoothed density of field and label. -/
def circle_sm (r : ℝ) (q : (S → ℝ) × L → ℝ) (w : (S → ℝ) × L) : ℝ :=
  semi r (fun x => q (x, w.2)) w.1

/-- The joint mass of the inner domain under the smoothed density. -/
def circle_norm (r : ℝ) (π : Measure L) (q : (S → ℝ) × L → ℝ) (Dom : Set ((S → ℝ) × L)) : ℝ :=
  ∫ w, Dom.indicator (circle_sm r q) w ∂(stdGauss S).prod π

/-- The pair `(X, U)` with `X_θ = Y` and `U_θ = V`. -/
def circle_back (θ : ℝ) (Y V : S → ℝ) : (S → ℝ) × (S → ℝ) :=
  (rotPt (Y, V) (-θ), rotPt (Y, V) (-θ + Real.pi / 2))

omit [Fintype S] [DecidableEq S] in
private theorem circle_back_rot (θ θ' : ℝ) (Y V : S → ℝ) :
    rotPt (circle_back θ Y V) θ' = rotPt (Y, V) (θ' - θ) := by
  rw [circle_back, circle_rot_add]; congr 1; ring

omit [Fintype S] [DecidableEq S] in
private theorem circle_rot_back (θ : ℝ) (p : (S → ℝ) × (S → ℝ)) :
    circle_back θ (rotPt p θ) (rotPt p (θ + Real.pi / 2)) = p := by
  rw [circle_back, circle_rot_add, circle_rot_add, add_neg_cancel, circle_rot_zero,
    show θ + (-θ + Real.pi / 2) = Real.pi / 2 by ring, circle_rot_quarter]

variable {u C₁ r Λ₀ κ : ℝ} {π : Measure L} {adm : Set K} {q : (S → ℝ) × L → ℝ}
    {Dom Ret : Set ((S → ℝ) × L)} {T : K → (S → ℝ) × L → S → ℝ} {F : K → L → (S → ℝ) → ℝ}
    {DomC : L → Set (S → ℂ)} {Ψ : K → L → (S → ℂ) → S → ℂ} {Λ : K → L → (S → ℂ) → ℂ}

private theorem circle_sm_meas (h : RotSystem u C₁ r Λ₀ κ π adm q Dom Ret T F DomC Ψ Λ)
    (hr : 0 < r) : Measurable (circle_sm r q) :=
  circle_semi_meas h.meas_dens (B := Λ₀)
    (fun w => by rw [abs_of_nonneg (h.dens_le w).1]; exact (h.dens_le w).2) hr.le

omit [DecidableEq S] in
private theorem circle_slice (h : RotSystem u C₁ r Λ₀ κ π adm q Dom Ret T F DomC Ψ Λ) (ℓ : L) :
    Measurable fun x => q (x, ℓ) := h.meas_dens.comp measurable_prodMk_right

private theorem circle_sm_bd (h : RotSystem u C₁ r Λ₀ κ π adm q Dom Ret T F DomC Ψ Λ)
    (hr : 0 < r) (w : (S → ℝ) × L) : 0 ≤ circle_sm r q w ∧ circle_sm r q w ≤ Λ₀ :=
  ⟨circle_semi_nonneg (circle_slice h _) (fun _ => (h.dens_le _).1) (fun _ => (h.dens_le _).2)
    hr.le _, circle_semi_le (circle_slice h _) (fun _ => (h.dens_le _).1)
    (fun _ => (h.dens_le _).2) hr.le _⟩

omit [DecidableEq S] in
private theorem circle_mass (h : RotSystem u C₁ r Λ₀ κ π adm q Dom Ret T F DomC Ψ Λ) :
    ∫⁻ ℓ, ∫⁻ x, ENNReal.ofReal (q (x, ℓ)) ∂stdGauss S ∂π = 1 := by
  have := h.prior
  rw [← lintegral_prod_symm (fun w : (S → ℝ) × L => ENNReal.ofReal (q w))
    h.meas_dens.ennreal_ofReal.aemeasurable, ← ofReal_integral_eq_lintegral_ofReal, h.mass,
    ENNReal.ofReal_one]
  · exact Integrable.of_bound h.meas_dens.aestronglyMeasurable Λ₀ (Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (h.dens_le w).1]; exact (h.dens_le w).2)
  · exact Eventually.of_forall fun w => (h.dens_le w).1

/-- An event of small probability from every retained pair has small mass under the smoothed
density. -/
private theorem circle_transfer (h : RotSystem u C₁ r Λ₀ κ π adm q Dom Ret T F DomC Ψ Λ)
    (hr : 0 < r) {φ : (S → ℝ) × L → ℝ≥0∞} (hφ : Measurable φ) {c : ℝ≥0∞}
    (hc : ∀ w ∈ Ret, ∀ s, |s| = Real.arccos (Real.exp (-r)) →
      ∫⁻ y, φ (rotPt (w.1, y) s, w.2) ∂stdGauss S ≤ c) :
    ∫⁻ ℓ, ∫⁻ x, φ (x, ℓ) * ENNReal.ofReal (circle_sm r q (x, ℓ)) ∂stdGauss S ∂π ≤ c := by
  have hm : Measurable fun ℓ => ∫⁻ x, ENNReal.ofReal (q (x, ℓ)) ∂stdGauss S :=
    h.meas_dens.ennreal_ofReal.lintegral_prod_left'
  calc _ ≤ ∫⁻ ℓ, c * ∫⁻ x, ENNReal.ofReal (q (x, ℓ)) ∂stdGauss S ∂π := by
        refine lintegral_mono fun ℓ => ?_
        refine circle_dual_le (φ := fun x => φ (x, ℓ)) (circle_slice h ℓ)
          (fun _ => (h.dens_le _).1) (fun _ => (h.dens_le _).2) hr.le
          (hφ.comp measurable_prodMk_right) fun x hx s hs => ?_
        exact hc (x, ℓ) (by_contra fun hn => hx (h.dens_ret _ hn)) s hs
    _ = c := by rw [lintegral_const_mul _ hm, circle_mass h, mul_one]

private theorem circle_transfer_one (h : RotSystem u C₁ r Λ₀ κ π adm q Dom Ret T F DomC Ψ Λ)
    (hr : 0 < r) :
    ∫⁻ ℓ, ∫⁻ x, ENNReal.ofReal (circle_sm r q (x, ℓ)) ∂stdGauss S ∂π = 1 := by
  rw [← circle_mass h]
  exact lintegral_congr fun ℓ => circle_dual_one (circle_slice h ℓ)
    (fun _ => (h.dens_le _).1) (fun _ => (h.dens_le _).2) hr.le

private theorem circle_norm_bd (h : RotSystem u C₁ r Λ₀ κ π adm q Dom Ret T F DomC Ψ Λ)
    (hu : 0 < u) (hr : 0 < r) (hα : Real.arccos (Real.exp (-r)) ≤ (u ^ (-C₁)) ^ 2) :
    1 - Real.exp (-(2 * u ^ 2)) ≤ circle_norm r π q Dom ∧ circle_norm r π q Dom ≤ 1 := by
  have := h.prior
  have hR : 0 < u ^ (-C₁) := Real.rpow_pos_of_pos hu _
  have hm := circle_sm_meas h hr
  have hbd := circle_sm_bd h hr
  have hi : Integrable (circle_sm r q) ((stdGauss S).prod π) :=
    Integrable.of_bound hm.aestronglyMeasurable Λ₀ (Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (hbd w).1]; exact (hbd w).2)
  have h1 : ∫ w, circle_sm r q w ∂(stdGauss S).prod π = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => (hbd w).1)
      hm.aestronglyMeasurable, lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable,
      circle_transfer_one h hr, ENNReal.toReal_one]
  have h2 : ∫ w in Domᶜ, circle_sm r q w ∂(stdGauss S).prod π ≤ Real.exp (-(2 * u ^ 2)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => (hbd w).1)
      hm.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ?_
    rw [← lintegral_indicator h.meas_dom.compl, lintegral_prod_symm _
      ((hm.ennreal_ofReal.indicator h.meas_dom.compl).aemeasurable)]
    have e : ∀ (ℓ : L) (x : S → ℝ),
        Domᶜ.indicator (fun w => ENNReal.ofReal (circle_sm r q w)) (x, ℓ) =
          Domᶜ.indicator 1 (x, ℓ) * ENNReal.ofReal (circle_sm r q (x, ℓ)) := fun ℓ x => by
      by_cases hx : (x, ℓ) ∈ Domᶜ <;> simp [hx]
    simp_rw [e]
    refine circle_transfer h hr (measurable_one.indicator h.meas_dom.compl) fun w hw s hs => ?_
    have hs' : |s| ≤ (u ^ (-C₁)) ^ 2 := hs.trans_le hα
    have hA : MeasurableSet {y : S → ℝ | (rotPt (w.1, y) s, w.2) ∈ Domᶜ} :=
      (((circle_rot_meas s).comp measurable_prodMk_left).prodMk measurable_const) h.meas_dom.compl
    have e2 : ∫⁻ y, Domᶜ.indicator (1 : (S → ℝ) × L → ℝ≥0∞) (rotPt (w.1, y) s, w.2) ∂stdGauss S =
        stdGauss S {y : S → ℝ | (rotPt (w.1, y) s, w.2) ∈ Domᶜ} := by
      rw [← lintegral_indicator_one hA]; rfl
    rw [e2, ← (measurePreserving_fst (μ := stdGauss S) (ν := stdGauss S)).measure_preimage
      hA.nullMeasurableSet]
    refine (measure_mono fun p hp => ?_).trans (h.orbit_real w hw)
    refine ⟨s, 0, 0, hs', by simpa using hR.le, by simpa [vlen] using hR.le, fun hn => hp ?_⟩
    convert hn.1 using 2
    funext i
    simp [rotPt]
  have h3 := integral_add_compl h.meas_dom hi
  have h4 : 0 ≤ ∫ w in Domᶜ, circle_sm r q w ∂(stdGauss S).prod π :=
    integral_nonneg fun w => (hbd w).1
  rw [circle_norm, integral_indicator h.meas_dom]
  constructor <;> linarith

omit [DecidableEq S] in
private theorem circle_vlen_mul {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (v : S → 𝕜) :
    vlen (fun i => v i * c) = vlen v * ‖c‖ := by
  simp only [vlen, norm_mul, mul_pow, ← Finset.sum_mul]
  rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => by positivity), Real.sqrt_sq (norm_nonneg c)]

omit [DecidableEq S] in
private theorem circle_vlen_ofReal (v : S → ℝ) : vlen (fun i => (v i : ℂ)) = vlen v := by
  simp only [vlen, Complex.norm_real]

omit [DecidableEq S] in
private theorem circle_vlen_neg {𝕜 : Type*} [RCLike 𝕜] (v : S → 𝕜) : vlen (-v) = vlen v := by
  simp only [vlen, Pi.neg_apply, norm_neg]

omit [DecidableEq S] in
private theorem circle_vlen_eq (v : S → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ S)‖ = vlen v := EuclideanSpace.norm_eq _

omit [DecidableEq S] in
/-- The displacement and the log Jacobian on the inner domain. -/
private theorem circle_small (h : RotSystem u C₁ r Λ₀ κ π adm q Dom Ret T F DomC Ψ Λ) {k : K}
    (hk : k ∈ adm) {w : (S → ℝ) × L} (hw : w ∈ Dom) :
    vlen (T k w - w.1) ≤ κ ∧ |(Λ k w.2 (cvec (T k w))).re| ≤ κ := by
  obtain ⟨h1, -, h3⟩ := h.inv k hk w hw
  obtain ⟨h4, h5⟩ := h.small k hk w.2 _ h3
  refine ⟨?_, (Complex.abs_re_le_norm _).trans h5⟩
  rw [h1] at h4
  rw [← circle_vlen_neg, ← circle_vlen_ofReal]
  convert h4 using 2
  funext i
  simp [cvec]

omit [DecidableEq S] in
/-- The image is a Borel set and the inverse is a Borel map. -/
private theorem circle_inverse [StandardBorelSpace L]
    (h : RotSystem u C₁ r Λ₀ κ π adm q Dom Ret T F DomC Ψ Λ) {k : K} (hk : k ∈ adm) :
    MeasurableSet ((fun w : (S → ℝ) × L => (T k w, w.2)) '' Dom) ∧
      ∃ V : (S → ℝ) × L → S → ℝ, Measurable V ∧ ∀ w ∈ Dom, V (T k w, w.2) = w.1 := by
  have hm : Measurable fun w : (S → ℝ) × L => (T k w, w.2) := (h.meas_map k).prodMk measurable_snd
  have hinj : InjOn (fun w : (S → ℝ) × L => (T k w, w.2)) Dom := by
    intro w hw w' hw' he
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
    have h1 := (h.inv k hk w hw).1
    have h2 := (h.inv k hk w' hw').1
    dsimp only at e1 e2
    rw [e1, e2, h2] at h1
    refine Prod.ext (funext fun i => ?_) e2
    have := congrFun h1 i
    simpa [cvec] using this.symm
  refine ⟨h.meas_dom.image_of_measurable_injOn hm hinj, ?_⟩
  have := h.meas_dom.standardBorel
  have hemb : MeasurableEmbedding fun w : Dom => (T k w.1, w.1.2) :=
    (hm.comp measurable_subtypeVal).measurableEmbedding fun a b hab =>
      Subtype.ext (hinj a.2 b.2 hab)
  obtain ⟨V, hV, hVe⟩ := hemb.exists_measurable_extend
    (measurable_fst.comp measurable_subtypeVal : Measurable fun w : Dom => w.1.1)
    fun _ => inferInstance
  exact ⟨V, hV, fun w hw => congrFun hVe ⟨w, hw⟩⟩

/-- The output density is zero on the labels with no smoothed mass. -/
private theorem circle_out_zero (h : RotSystem u C₁ r Λ₀ κ π adm q Dom Ret T F DomC Ψ Λ)
    (hr : 0 < r) {k : K} (hk : k ∈ adm) {ℓ : L} (h0 : ¬ 0 < circle_sm r q (0, ℓ)) (y : S → ℝ) :
    F k ℓ y = 0 := by
  by_cases hy : ∃ x, (x, ℓ) ∈ Dom ∧ T k (x, ℓ) = y
  · obtain ⟨x, hx, rfl⟩ := hy
    have h1 : circle_sm r q (0, ℓ) = 0 := le_antisymm (not_lt.1 h0) (circle_sm_bd h hr _).1
    have h2 : semi r (fun x => q (x, ℓ)) x = 0 := circle_semi_zero (circle_slice h ℓ)
      (fun _ => (h.dens_le _).1) (fun _ => (h.dens_le _).2) hr h1 x
    rw [h.out k hk _ hx, h2]; ring
  · exact h.out_off k ℓ y fun _ x hx he => hy ⟨x, hx, he⟩

omit [DecidableEq S] in
/-- The output law is the image of the smoothed law on the inner domain. -/
private theorem circle_push (h : RotSystem u C₁ r Λ₀ κ π adm q Dom Ret T F DomC Ψ Λ)
    {k : K} (hk : k ∈ adm) (hN : 0 < circle_norm r π q Dom) (ℓ : L) {φ : (S → ℝ) → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ y, ENNReal.ofReal (F k ℓ y) * φ y ∂stdGauss S =
      ∫⁻ x in {x | (x, ℓ) ∈ Dom}, ENNReal.ofReal (circle_norm r π q Dom)⁻¹ *
        (φ (T k (x, ℓ)) * ENNReal.ofReal (circle_sm r q (x, ℓ))) ∂stdGauss S := by
  classical
  have hD : MeasurableSet {x : S → ℝ | (x, ℓ) ∈ Dom} := measurable_prodMk_right h.meas_dom
  have hT : Measurable fun x => T k (x, ℓ) := (h.meas_map k).comp measurable_prodMk_right
  have hcv : Continuous (cvec : (S → ℝ) → S → ℂ) := by unfold cvec; fun_prop
  set O : Set (S → ℝ) := cvec ⁻¹' DomC ℓ with hO
  have hOo : IsOpen O := (h.isOpen ℓ).preimage hcv
  have hG : Measurable (O.piecewise (fun y => (Λ k ℓ (cvec y)).re) fun _ => 0) := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hOo.measurableSet
    exact Complex.continuous_re.comp_continuousOn
      ((h.hol k hk ℓ).2.continuousOn.comp hcv.continuousOn fun _ hy => hy)
  have hGe : ∀ x, (x, ℓ) ∈ Dom → O.piecewise (fun y => (Λ k ℓ (cvec y)).re) (fun _ => 0)
      (T k (x, ℓ)) = (Λ k ℓ (cvec (T k (x, ℓ)))).re := fun x hx =>
    piecewise_eq_of_mem _ _ _ (h.inv k hk _ hx).2.2
  have hF : Measurable (F k ℓ) := h.meas_out.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [circle_cov hD hT (φ := fun y => ENNReal.ofReal (F k ℓ y) * φ y)
    (J := fun x => ENNReal.ofReal (Real.exp
    (-O.piecewise (fun y => (Λ k ℓ (cvec y)).re) (fun _ => 0) (T k (x, ℓ)))))
    ((Real.measurable_exp.comp (hG.comp hT).neg).ennreal_ofReal) ?_
    (hF.ennreal_ofReal.mul hφ) ?_]
  · refine setLIntegral_congr_fun hD fun x hx => ?_
    have hx' : (x, ℓ) ∈ Dom := hx
    have hS := h.out k hk _ hx'
    change ENNReal.ofReal (F k ℓ (T k (x, ℓ))) * _ * _ = _
    dsimp only at hS ⊢
    rw [hS, hGe x hx']
    change ENNReal.ofReal ((circle_norm r π q Dom)⁻¹ * circle_sm r q (x, ℓ) * _) * _ * _ = _
    rw [mul_right_comm, ← ENNReal.ofReal_mul' (Real.exp_pos _).le, mul_assoc (_ * _),
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
      ENNReal.ofReal_mul (inv_nonneg.2 hN.le)]
    ring
  · intro A hA hAm
    rw [h.density k hk ℓ A hA hAm]
    exact setLIntegral_congr_fun hAm fun x hx => by rw [hGe x (hA hx)]
  · intro y hy
    rw [h.out_off k ℓ y fun _ x hx he => hy ⟨x, hx, he⟩, ENNReal.ofReal_zero, zero_mul]

/-- An event of the output pair is an event of the prior and of the directions. -/
private theorem circle_exc (h : RotSystem u C₁ r Λ₀ κ π adm q Dom Ret T F DomC Ψ Λ)
    (hr : 0 < r) {k : K} (hk : k ∈ adm) (hN : 0 < circle_norm r π q Dom) (θ : ℝ)
    {G : Set (L × ((S → ℝ) × (S → ℝ)))} (hG : MeasurableSet G) {c : ℝ≥0∞}
    (hc : ∀ w ∈ Ret, ∀ s, |s| = Real.arccos (Real.exp (-r)) →
      ((stdGauss S).prod (stdGauss S)) {p | (rotPt (w.1, p.1) s, w.2) ∈ Dom ∧
        (w.2, circle_back θ (T k (rotPt (w.1, p.1) s, w.2)) p.2) ∈ G} ≤ c) :
    ∫⁻ ℓ, ∫⁻ p in {p | (ℓ, p) ∈ G}, ENNReal.ofReal (F k ℓ (rotPt p θ))
      ∂(stdGauss S).prod (stdGauss S) ∂π ≤ ENNReal.ofReal (circle_norm r π q Dom)⁻¹ * c := by
  have hbm : Measurable fun p : (S → ℝ) × (S → ℝ) => circle_back θ p.1 p.2 :=
    (circle_rot_meas (-θ)).prodMk (circle_rot_meas _)
  set A : Set (((S → ℝ) × L) × (S → ℝ)) :=
    {p | p.1 ∈ Dom ∧ (p.1.2, circle_back θ (T k p.1) p.2) ∈ G} with hA
  have hAm : MeasurableSet A := by
    rw [hA, ofPred_and]
    refine (measurable_fst h.meas_dom).inter ?_
    have h1 : Measurable fun p : ((S → ℝ) × L) × (S → ℝ) =>
        (p.1.2, circle_back θ (T k p.1) p.2) :=
      (measurable_snd.comp measurable_fst).prodMk
        (hbm.comp (((h.meas_map k).comp measurable_fst).prodMk measurable_snd))
    exact h1 hG
  have hψ : Measurable fun w : (S → ℝ) × L => stdGauss S {V | (w, V) ∈ A} :=
    measurable_measure_prodMk_left hAm
  refine le_trans ?_ (mul_le_mul_right (circle_transfer h hr hψ (c := c) ?_) _)
  · have hm2 : Measurable fun ℓ => ∫⁻ x, stdGauss S {V | ((x, ℓ), V) ∈ A} *
        ENNReal.ofReal (circle_sm r q (x, ℓ)) ∂stdGauss S :=
      (hψ.mul (circle_sm_meas h hr).ennreal_ofReal).lintegral_prod_left'
    rw [← lintegral_const_mul _ hm2]
    refine lintegral_mono fun ℓ => le_of_eq ?_
    have hF : Measurable (F k ℓ) := h.meas_out.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hGl : MeasurableSet {p | (ℓ, p) ∈ G} := measurable_prodMk_left hG
    set φ : (S → ℝ) → ℝ≥0∞ := fun Y => stdGauss S {V | (ℓ, circle_back θ Y V) ∈ G} with hφ
    have hGb : MeasurableSet {p : (S → ℝ) × (S → ℝ) | (ℓ, circle_back θ p.1 p.2) ∈ G} :=
      (measurable_const.prodMk hbm) hG
    have hφm : Measurable φ := measurable_measure_prodMk_left hGb
    have hD : MeasurableSet {x : S → ℝ | (x, ℓ) ∈ Dom} := measurable_prodMk_right h.meas_dom
    have h1 : ∫⁻ p in {p | (ℓ, p) ∈ G}, ENNReal.ofReal (F k ℓ (rotPt p θ))
        ∂(stdGauss S).prod (stdGauss S) = ∫⁻ Y, ENNReal.ofReal (F k ℓ Y) * φ Y ∂stdGauss S := by
      have hint : Measurable fun p : (S → ℝ) × (S → ℝ) => ENNReal.ofReal (F k ℓ p.1) *
          {p : (S → ℝ) × (S → ℝ) | (ℓ, circle_back θ p.1 p.2) ∈ G}.indicator 1 p :=
        (hF.comp measurable_fst).ennreal_ofReal.mul (measurable_one.indicator hGb)
      rw [← lintegral_indicator hGl]
      have e : ∀ p : (S → ℝ) × (S → ℝ), {p | (ℓ, p) ∈ G}.indicator
          (fun p => ENNReal.ofReal (F k ℓ (rotPt p θ))) p =
          (fun p : (S → ℝ) × (S → ℝ) => ENNReal.ofReal (F k ℓ p.1) *
          {p : (S → ℝ) × (S → ℝ) | (ℓ, circle_back θ p.1 p.2) ∈ G}.indicator 1 p)
            (rotPt p θ, rotPt p (θ + Real.pi / 2)) := by
        intro p
        by_cases hp : (ℓ, p) ∈ G <;> simp [hp, indicator, circle_rot_back]
      simp_rw [e]
      rw [(circle_mp θ).lintegral_comp hint, lintegral_prod _ hint.aemeasurable]
      refine lintegral_congr fun Y => ?_
      dsimp only
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      exact lintegral_indicator_one (μ := stdGauss S) (measurable_prodMk_left (x := Y) hGb)
    rw [h1, circle_push h hk hN ℓ hφm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [← lintegral_indicator hD]
    refine lintegral_congr fun x => ?_
    by_cases hx : (x, ℓ) ∈ Dom
    · simp [hx, hA, hφ]
    · simp [hx, hA]
  · intro w hw s hs
    refine le_trans (le_of_eq ?_) (hc w hw s hs)
    have h2 : MeasurableSet {p : (S → ℝ) × (S → ℝ) | (rotPt (w.1, p.1) s, w.2) ∈ Dom ∧
        (w.2, circle_back θ (T k (rotPt (w.1, p.1) s, w.2)) p.2) ∈ G} := by
      have h3 : Measurable fun p : (S → ℝ) × (S → ℝ) => ((rotPt (w.1, p.1) s, w.2), p.2) :=
        (((circle_rot_meas s).comp (measurable_const.prodMk measurable_fst)).prodMk
          measurable_const).prodMk measurable_snd
      exact h3 hAm
    rw [Measure.prod_apply h2]
    rfl

omit [DecidableEq S] in
/-- The law of the preimage and of the rotated direction. -/
private theorem circle_dom (h : RotSystem u C₁ r Λ₀ κ π adm q Dom Ret T F DomC Ψ Λ)
    {k : K} (hk : k ∈ adm) (hκ : Real.exp κ ≤ 2) (θ : ℝ) (ℓ : L)
    {V : (S → ℝ) × L → S → ℝ} (hV : Measurable V)
    (hVi : ∀ w ∈ Dom, V (T k w, w.2) = w.1)
    (hIm : MeasurableSet ((fun w : (S → ℝ) × L => (T k w, w.2)) '' Dom))
    {A : Set ((S → ℝ) × (S → ℝ))} (hA : MeasurableSet A) :
    ((stdGauss S).prod (stdGauss S)) {p |
        (rotPt p θ, ℓ) ∈ (fun w : (S → ℝ) × L => (T k w, w.2)) '' Dom ∧
        (V (rotPt p θ, ℓ), rotPt p (θ + Real.pi / 2)) ∈ A} ≤
      2 * ((stdGauss S).prod (stdGauss S)) A := by
  set B : Set ((S → ℝ) × (S → ℝ)) := {p | (p.1, ℓ) ∈
    (fun w : (S → ℝ) × L => (T k w, w.2)) '' Dom ∧ (V (p.1, ℓ), p.2) ∈ A} with hB
  have hBm : MeasurableSet B := by
    rw [hB, ofPred_and]
    refine MeasurableSet.inter ((measurable_fst.prodMk measurable_const) hIm) ?_
    have h1 : Measurable fun p : (S → ℝ) × (S → ℝ) => (V (p.1, ℓ), p.2) :=
      (hV.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd
    exact h1 hA
  change ((stdGauss S).prod (stdGauss S))
    ((fun p : (S → ℝ) × (S → ℝ) => (rotPt p θ, rotPt p (θ + Real.pi / 2))) ⁻¹' B) ≤ _
  rw [(circle_mp θ).measure_preimage hBm.nullMeasurableSet, Measure.prod_apply_symm hBm,
    Measure.prod_apply_symm hA, ← lintegral_const_mul _ (measurable_measure_prodMk_right hA)]
  refine lintegral_mono fun U => ?_
  set D : Set (S → ℝ) := {x | (x, ℓ) ∈ Dom ∧ (x, U) ∈ A} with hD
  have hDm : MeasurableSet D := by
    rw [hD, ofPred_and]
    exact (measurable_prodMk_right h.meas_dom).inter (measurable_prodMk_right hA)
  have e : (fun Y => (Y, U)) ⁻¹' B = (fun x => T k (x, ℓ)) '' D := by
    ext Y
    constructor
    · rintro ⟨⟨⟨x, ℓ'⟩, hx, he⟩, h2⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      dsimp only at h2 hx ⊢
      rw [hVi _ hx] at h2
      exact ⟨x, ⟨hx, h2⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h2⟩, rfl⟩
      refine ⟨⟨(x, ℓ), hx, rfl⟩, ?_⟩
      have := hVi _ hx
      dsimp only at this ⊢
      rwa [this]
  rw [e, h.density k hk ℓ D (fun x hx => hx.1) hDm]
  calc _ ≤ ∫⁻ x in D, 2 ∂stdGauss S := by
        refine setLIntegral_mono measurable_const fun x hx => ?_
        rw [← ENNReal.ofReal_ofNat]
        refine ENNReal.ofReal_le_ofReal (le_trans (Real.exp_le_exp.2 ?_) hκ)
        exact (neg_le_abs _).trans (circle_small h hk hx.1).2
    _ = 2 * stdGauss S D := setLIntegral_const _ _
    _ ≤ _ := mul_le_mul_right (measure_mono fun x (hx : x ∈ D) => hx.2) _

/-- The displacement and the ratio of the densities at a real angle. -/
def circle_val (r : ℝ) (q : (S → ℝ) × L → ℝ) (f : L → (S → ℝ) → ℝ) (V : (S → ℝ) × L → S → ℝ)
    (w : (L × ((S → ℝ) × (S → ℝ))) × ℝ) : EuclideanSpace ℂ S × ℂ :=
  (WithLp.toLp 2 fun i => ((V (rotPt w.1.2 w.2, w.1.1) i - rotPt w.1.2 w.2 i : ℝ) : ℂ),
    ((f w.1.1 (rotPt w.1.2 w.2) / circle_sm r q (V (rotPt w.1.2 w.2, w.1.1), w.1.1) : ℝ) : ℂ))

omit [DecidableEq S] in
private theorem circle_ratio (h : RotSystem u C₁ r Λ₀ κ π adm q Dom Ret T F DomC Ψ Λ) {k : K}
    (hk : k ∈ adm) {V : (S → ℝ) × L → S → ℝ} (hVi : ∀ w ∈ Dom, V (T k w, w.2) = w.1)
    {w : (S → ℝ) × L} (hw : w ∈ Dom) (hpos : 0 < circle_sm r q w) :
    F k w.2 (T k w) / circle_sm r q (V (T k w, w.2), w.2) =
      (circle_norm r π q Dom)⁻¹ * Real.exp (Λ k w.2 (cvec (T k w))).re := by
  rw [hVi w hw, h.out k hk w hw]
  change (circle_norm r π q Dom)⁻¹ * circle_sm r q w * _ / circle_sm r q w = _
  field_simp

omit [DecidableEq S] in
/-- Outside the exceptional events of a retained pair the inverse along the circle is holomorphic
on a disk. -/
private theorem circle_good (h : RotSystem u C₁ r Λ₀ κ π adm q Dom Ret T F DomC Ψ Λ) {k : K}
    (hk : k ∈ adm) {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) (hκ : κ ≤ R / 100)
    (hN : 99 / 100 ≤ circle_norm r π q Dom) {V : (S → ℝ) × L → S → ℝ}
    (hVi : ∀ w ∈ Dom, V (T k w, w.2) = w.1) {w : (S → ℝ) × L}
    (hpos : ∀ x, 0 < circle_sm r q (x, w.2)) {s θ : ℝ} (hs : |s| ≤ R ^ 2) (hθ : |θ| ≤ R / 200)
    {W U : S → ℝ}
    (h1 : ∀ (α : ℝ) (z : ℂ) (v' : S → ℂ), |α| ≤ R ^ 2 → ‖z‖ ≤ R → vlen v' ≤ 9 * R →
      orbitPt w.1 W U α z v' ∈ DomC w.2)
    (h2 : ∀ (α θ : ℝ) (v' : S → ℝ), |α| ≤ R ^ 2 → |θ| ≤ R → vlen v' ≤ 9 * R →
      let X : S → ℝ := fun x =>
        (w.1 x * Real.cos α + W x * Real.sin α) * Real.cos θ + U x * Real.sin θ + v' x
      (X, w.2) ∈ Dom ∧ ∀ k ∈ adm, ∃ X', (X', w.2) ∈ Dom ∧ T k (X', w.2) = X) :
    (rotPt (w.1, W) s, w.2) ∈ Dom ∧ ∃ f : ℂ → EuclideanSpace ℂ S × ℂ,
      ContinuousOn f (Metric.closedBall 0 (R / 50)) ∧
      DifferentiableOn ℂ f (Metric.ball 0 (R / 50)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) (R / 50), ‖f z‖ ≤ 2) ∧
      ∀ θ' : ℝ, |θ'| < R / 50 →
        (rotPt (circle_back θ (T k (rotPt (w.1, W) s, w.2)) U) θ', w.2) ∈
          (fun w : (S → ℝ) × L => (T k w, w.2)) '' Dom ∧
        f θ' = circle_val r q (F k) V
          ((w.2, circle_back θ (T k (rotPt (w.1, W) s, w.2)) U), θ') := by
  set y := rotPt (w.1, W) s with hy
  have hv0 : vlen (0 : S → ℝ) ≤ 9 * R := by simpa [vlen] using hR0.le
  have hyD : (y, w.2) ∈ Dom := by
    have := (h2 s 0 0 hs (by simpa using hR0.le) hv0).1
    convert this using 2
    funext i
    simp [hy, rotPt]
  refine ⟨hyD, ?_⟩
  set Y := T k (y, w.2) with hY
  have hdisp : vlen (Y - y) ≤ κ := (circle_small h hk hyD).1
  have hvd : 0 ≤ vlen (Y - y) := Real.sqrt_nonneg _
  set Z : ℂ → S → ℂ := fun z i => (Y i : ℂ) * Complex.cos (z - θ) + U i * Complex.sin (z - θ)
    with hZ
  have hzθ : ∀ z : ℂ, ‖z‖ ≤ R / 50 → ‖z - θ‖ ≤ R := fun z hz => by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hcos : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖Complex.cos z‖ ≤ 3 := fun z hz => by
    have e1 : ‖Complex.exp (z * Complex.I)‖ ≤ 3 := by
      refine (Complex.norm_exp_le_exp_norm _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one]
      exact (Real.exp_le_exp.2 hz).trans Real.exp_one_lt_three.le
    have e2 : ‖Complex.exp (-z * Complex.I)‖ ≤ 3 := by
      refine (Complex.norm_exp_le_exp_norm _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, norm_neg]
      exact (Real.exp_le_exp.2 hz).trans Real.exp_one_lt_three.le
    rw [Complex.cos, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
    exact (norm_add_le _ _).trans (by linarith)
  have hZD : ∀ z : ℂ, ‖z‖ ≤ R / 50 → Z z ∈ DomC w.2 := by
    intro z hz
    have e := h1 s (z - θ) (fun i => ((Y - y) i : ℂ) * Complex.cos (z - θ)) hs (hzθ z hz) (by
      rw [circle_vlen_mul, circle_vlen_ofReal]
      have := hcos (z - θ) ((hzθ z hz).trans hR1)
      nlinarith [norm_nonneg (Complex.cos (z - θ))])
    convert e using 1
    funext i
    simp only [hZ, orbitPt, hy, rotPt, Pi.sub_apply]
    push_cast
    ring
  have hexp : Real.exp κ ≤ 100 / 99 := by
    have e1 := Real.add_one_le_exp (-κ)
    have e2 : 99 / 100 ≤ Real.exp (-κ) := by linarith
    rw [← neg_neg κ, Real.exp_neg]
    exact (inv_anti₀ (by norm_num) e2).trans (by norm_num)
  have hNi : (circle_norm r π q Dom)⁻¹ ≤ 100 / 99 :=
    (inv_anti₀ (by norm_num) hN).trans (by norm_num)
  have hNi0 : 0 ≤ (circle_norm r π q Dom)⁻¹ := inv_nonneg.2 (by linarith)
  set f : ℂ → EuclideanSpace ℂ S × ℂ := fun z =>
    (WithLp.toLp 2 (Ψ k w.2 (Z z) - Z z),
      ((circle_norm r π q Dom)⁻¹ : ℝ) * Complex.exp (Λ k w.2 (Z z))) with hf
  have hZd : Differentiable ℂ Z := by
    rw [differentiable_pi]; intro i; fun_prop
  have hfd : ∀ z : ℂ, ‖z‖ ≤ R / 50 → DifferentiableAt ℂ f z := by
    intro z hz
    have hn := (h.isOpen w.2).mem_nhds (hZD z hz)
    have d1 : DifferentiableAt ℂ (fun z => Ψ k w.2 (Z z)) z :=
      ((h.hol k hk w.2).1.differentiableAt hn).comp z (hZd z)
    have d2 : DifferentiableAt ℂ (fun z => Λ k w.2 (Z z)) z :=
      ((h.hol k hk w.2).2.differentiableAt hn).comp z (hZd z)
    refine DifferentiableAt.prodMk ?_ (d2.cexp.const_mul _)
    exact ((PiLp.continuousLinearEquiv 2 ℂ fun _ : S => ℂ).symm.differentiableAt).comp z
      (d1.sub (hZd z))
  refine ⟨f, fun z hz => (hfd z (mem_closedBall_zero_iff.1 hz)).continuousAt.continuousWithinAt,
    fun z hz => (hfd z (mem_ball_zero_iff.1 hz).le).differentiableWithinAt, fun z hz => ?_,
    fun θ' hθ' => ?_⟩
  · obtain ⟨b1, b2⟩ := h.small k hk w.2 _ (hZD z (mem_closedBall_zero_iff.1 hz))
    refine max_le ?_ ?_
    · change ‖(WithLp.toLp 2 (Ψ k w.2 (Z z) - Z z) : EuclideanSpace ℂ S)‖ ≤ 2
      rw [circle_vlen_eq]; linarith
    · change ‖((circle_norm r π q Dom)⁻¹ : ℝ) * Complex.exp (Λ k w.2 (Z z))‖ ≤ 2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hNi0, Complex.norm_exp]
      have b3 : Real.exp (Λ k w.2 (Z z)).re ≤ 100 / 99 :=
        (Real.exp_le_exp.2 ((Complex.re_le_norm _).trans b2)).trans hexp
      nlinarith [Real.exp_pos (Λ k w.2 (Z z)).re]
  · have hz' : ‖(θ' : ℂ)‖ ≤ R / 50 := by
      rw [Complex.norm_real]; exact hθ'.le
    have hzr : ‖(((θ' - θ : ℝ)) : ℂ)‖ ≤ R := by
      have := hzθ θ' hz'
      rwa [← Complex.ofReal_sub] at this
    have hcr : |Real.cos (θ' - θ)| ≤ 1 := Real.abs_cos_le_one _
    obtain ⟨-, h3⟩ := h2 s (θ' - θ) (fun i => (Y - y) i * Real.cos (θ' - θ)) hs
      (by rwa [Complex.norm_real] at hzr) (by
        rw [circle_vlen_mul, Real.norm_eq_abs]
        nlinarith [abs_nonneg (Real.cos (θ' - θ))])
    obtain ⟨X', hX', hX⟩ := h3 k hk
    set p := circle_back θ Y U with hp
    have hrp : T k (X', w.2) = rotPt p θ' := by
      rw [hX, hp, circle_back_rot]
      funext i
      simp only [hy, rotPt, Pi.sub_apply]
      ring
    refine ⟨⟨(X', w.2), hX', by dsimp only; rw [hrp]⟩, ?_⟩
    have hZr : Z θ' = cvec (T k (X', w.2)) := by
      rw [hrp, hp, circle_back_rot]
      funext i
      simp only [hZ, cvec, rotPt]
      push_cast
      ring
    obtain ⟨i1, i2, -⟩ := h.inv k hk _ hX'
    have hrat := circle_ratio h hk hVi hX' (hpos X')
    have hVX := hVi _ hX'
    dsimp only at i1 i2 hrat hVX
    refine Prod.ext ?_ ?_
    · change (WithLp.toLp 2 (Ψ k w.2 (Z θ') - Z θ') : EuclideanSpace ℂ S) = WithLp.toLp 2 _
      rw [hZr, i1]
      dsimp only
      rw [← hrp, hVX]
      congr 1
      funext i
      simp [cvec]
    · change (((circle_norm r π q Dom)⁻¹ : ℝ) : ℂ) * Complex.exp (Λ k w.2 (Z θ')) =
        ((F k w.2 (rotPt p θ') / circle_sm r q (V (rotPt p θ', w.2), w.2) : ℝ) : ℂ)
      rw [← hrp, hrat, hZr, Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2
      exact Complex.ext rfl i2

private theorem circle_main [StandardBorelSpace L]
    (h : RotSystem u C₁ r Λ₀ κ π adm q Dom Ret T F DomC Ψ Λ) (hC₁ : 0 < C₁) (hu : 2 ≤ u)
    (hr : 0 < r) (hα : Real.arccos (Real.exp (-r)) ≤ (u ^ (-C₁)) ^ 2)
    (hκ : κ ≤ u ^ (-C₁) / 100) {k : K} (hk : k ∈ adm) :
    ∃ 𝒷 Lf η, IsCircle u C₁ r Λ₀ π (fun ℓ x => q (x, ℓ)) (F k) 𝒷 Lf η := by
  classical
  have hprior := h.prior
  have hR0 : 0 < u ^ (-C₁) := Real.rpow_pos_of_pos (by linarith) _
  have hR1 : u ^ (-C₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  obtain ⟨hN1, hN2⟩ := circle_norm_bd h (by linarith) hr hα
  set R := u ^ (-C₁) with hR
  have hN : 99 / 100 ≤ circle_norm r π q Dom := by
    refine le_trans ?_ hN1
    have e1 : Real.exp (-(2 * u ^ 2)) ≤ Real.exp (-8) := Real.exp_le_exp.2 (by nlinarith)
    have e2 : (256 : ℝ) ≤ Real.exp 8 := by
      have e3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (256 : ℝ) = 2 ^ 8 := by norm_num
        _ ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) e3 8
        _ = Real.exp 8 := by rw [← Real.exp_natCast_mul]; norm_num
    have e4 : Real.exp (-8) ≤ 1 / 100 := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num) e2).trans (by norm_num)
    linarith
  have hN0 : 0 < circle_norm r π q Dom := by linarith
  have hNi : (circle_norm r π q Dom)⁻¹ ≤ 100 / 99 :=
    (inv_anti₀ (by norm_num) hN).trans (by norm_num)
  have hNi1 : 1 ≤ (circle_norm r π q Dom)⁻¹ := (one_le_inv₀ hN0).2 hN2
  have hexpn : 99 / 100 ≤ Real.exp (-κ) := by linarith [Real.add_one_le_exp (-κ)]
  have hexp : Real.exp κ ≤ 100 / 99 := by
    rw [← neg_neg κ, Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hexpn).trans (by norm_num)
  obtain ⟨hIm, V, hV, hVi⟩ := circle_inverse h hk
  set Im := (fun w : (S → ℝ) × L => (T k w, w.2)) '' Dom with hImd
  have hSm := circle_sm_meas h hr
  have hFm : Measurable fun w : L × (S → ℝ) => F k w.1 w.2 :=
    h.meas_out.comp (measurable_const.prodMk measurable_id)
  -- the point of the circle, jointly measurable
  have hrot : Measurable fun w : (L × ((S → ℝ) × (S → ℝ))) × ℝ => (rotPt w.1.2 w.2, w.1.1) := by
    refine Measurable.prodMk ?_ (measurable_fst.comp measurable_fst)
    unfold rotPt; fun_prop
  have hval : Measurable (circle_val r q (F k) V) := by
    refine Measurable.prodMk ?_ ?_
    · refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)
      refine Complex.measurable_ofReal.comp (Measurable.sub ?_ ?_)
      · exact (measurable_pi_apply i).comp (hV.comp hrot)
      · exact (measurable_pi_apply i).comp (measurable_fst.comp hrot)
    · refine Complex.measurable_ofReal.comp (Measurable.div ?_ ?_)
      · exact hFm.comp ((measurable_snd.comp hrot).prodMk (measurable_fst.comp hrot))
      · exact hSm.comp ((hV.comp hrot).prodMk (measurable_snd.comp hrot))
  set Pos : Set (L × ((S → ℝ) × (S → ℝ))) := {w | 0 < circle_sm r q (0, w.1)} with hPos
  have hPosm : MeasurableSet Pos := measurableSet_lt measurable_const
    (hSm.comp (measurable_const.prodMk measurable_fst))
  have hposall : ∀ {ℓ : L}, 0 < circle_sm r q (0, ℓ) → ∀ x, 0 < circle_sm r q (x, ℓ) := by
    intro ℓ hℓ x
    refine lt_of_le_of_ne (circle_sm_bd h hr _).1 fun h0 => hℓ.ne' ?_
    exact circle_semi_zero (circle_slice h ℓ) (fun _ => (h.dens_le _).1)
      (fun _ => (h.dens_le _).2) hr h0.symm 0
  set I : Set ((L × ((S → ℝ) × (S → ℝ))) × ℝ) := {w | (rotPt w.1.2 w.2, w.1.1) ∈ Im} with hI
  have hIm' : MeasurableSet I := hrot hIm
  have hρ : 0 < R / 50 := by positivity
  set μ := π.prod ((stdGauss S).prod (stdGauss S)) with hμ
  set A := {w : L × ((S → ℝ) × (S → ℝ)) | ∃ f : ℂ → EuclideanSpace ℂ S × ℂ,
      ContinuousOn f (Metric.closedBall 0 (R / 50)) ∧
      DifferentiableOn ℂ f (Metric.ball 0 (R / 50)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) (R / 50), ‖f z‖ ≤ 2) ∧
      ∀ θ : ℝ, |θ| < R / 50 → (w, θ) ∈ I ∧ f θ = circle_val r q (F k) V (w, θ)} with hA
  have hAn : NullMeasurableSet A μ := circle_select μ hρ 2 hIm' hval
  have hBn : NullMeasurableSet (Aᶜ ∩ Pos) μ := hAn.compl.inter hPosm.nullMeasurableSet
  obtain ⟨H, hHs, hHm, hHe⟩ := hBn.exists_measurable_superset_ae_eq
  obtain ⟨G, hGs, hGm, hGe⟩ := hBn.exists_measurable_subset_ae_eq
  set 𝒷 : Set (L × ((S → ℝ) × (S → ℝ))) := Hᶜ ∩ Pos with h𝒷
  have h𝒷m : MeasurableSet 𝒷 := hHm.compl.inter hPosm
  have h𝒷A : ∀ w ∈ 𝒷, w ∈ A := fun w hw => by_contra fun hn => hw.1 (hHs ⟨hn, hw.2⟩)
  choose! f hfc hfd hfb hfv using h𝒷A
  set Lf : L × ((S → ℝ) × (S → ℝ)) → ℂ → ℂ := fun w z =>
    if w ∈ 𝒷 ∧ ‖z‖ < R / 50 then (f w z).2 else 0 with hLf
  set η : L × ((S → ℝ) × (S → ℝ)) → ℂ → S → ℂ := fun w z =>
    if w ∈ 𝒷 ∧ ‖z‖ < R / 50 then WithLp.ofLp (f w z).1 else 0 with hη
  have hLfe : ∀ w ∈ 𝒷, ∀ z : ℂ, ‖z‖ < R / 50 → Lf w z = (f w z).2 := fun w hw z hz =>
    ite_eq_left ⟨hw, hz⟩
  have hηe : ∀ w ∈ 𝒷, ∀ z : ℂ, ‖z‖ < R / 50 → η w z = WithLp.ofLp (f w z).1 := fun w hw z hz =>
    ite_eq_left ⟨hw, hz⟩
  have hnr : ∀ {θ : ℝ}, |θ| < R / 50 → ‖(θ : ℂ)‖ < R / 50 := fun hθ => by
    rwa [Complex.norm_real]
  -- the values at a real angle
  have hreal : ∀ w ∈ 𝒷, ∀ θ : ℝ, |θ| < R / 50 → ∃ x, (x, w.1) ∈ Dom ∧
      T k (x, w.1) = rotPt w.2 θ ∧ V (rotPt w.2 θ, w.1) = x ∧
      (∀ i, η w θ i = ((x i - rotPt w.2 θ i : ℝ) : ℂ)) ∧
      Lf w θ = ((F k w.1 (rotPt w.2 θ) / circle_sm r q (x, w.1) : ℝ) : ℂ) ∧
      F k w.1 (rotPt w.2 θ) / circle_sm r q (x, w.1) =
        (circle_norm r π q Dom)⁻¹ * Real.exp (Λ k w.1 (cvec (T k (x, w.1)))).re := by
    intro w hw θ hθ
    obtain ⟨⟨⟨x, ℓ⟩, hx, he⟩, hv⟩ := hfv w hw θ hθ
    obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
    dsimp only at he1 he2
    subst he2
    have hVx : V (rotPt w.2 θ, w.1) = x := he1 ▸ hVi _ hx
    refine ⟨x, hx, he1, hVx, fun i => ?_, ?_, ?_⟩
    · rw [hηe w hw _ (hnr hθ), hv]
      simp only [circle_val, hVx]
    · rw [hLfe w hw _ (hnr hθ), hv]
      simp only [circle_val, hVx]
    · have := circle_ratio h hk hVi hx (hposall hw.2 x)
      dsimp only at this
      rw [he1, hVx] at this
      rwa [he1]
  have hcoeff : ∀ θ : ℝ, Measurable (fun w => Lf w θ) ∧ Measurable fun w => η w θ := by
    intro θ
    by_cases hθ : |θ| < R / 50
    · have hv : Measurable fun w => circle_val r q (F k) V (w, θ) :=
        hval.comp (measurable_id.prodMk measurable_const)
      have e1 : (fun w => Lf w θ) = 𝒷.indicator fun w => (circle_val r q (F k) V (w, θ)).2 := by
        funext w
        by_cases hw : w ∈ 𝒷
        · rw [indicator_of_mem hw, hLfe w hw _ (hnr hθ), (hfv w hw θ hθ).2]
        · rw [indicator_of_notMem hw]; exact ite_eq_right fun h => hw h.1
      have e2 : (fun w => η w θ) =
          𝒷.indicator fun w => WithLp.ofLp (circle_val r q (F k) V (w, θ)).1 := by
        funext w
        by_cases hw : w ∈ 𝒷
        · rw [indicator_of_mem hw, hηe w hw _ (hnr hθ), (hfv w hw θ hθ).2]
        · rw [indicator_of_notMem hw]; exact ite_eq_right fun h => hw h.1
      rw [e1, e2]
      exact ⟨hv.snd.indicator h𝒷m,
        ((WithLp.measurable_ofLp 2 _).comp hv.fst).indicator h𝒷m⟩
    · have hθ' : ¬ ‖(θ : ℂ)‖ < R / 50 := by rwa [Complex.norm_real]
      have e1 : (fun w => Lf w θ) = fun _ => 0 := by
        funext w; exact ite_eq_right fun h => hθ' h.2
      have e2 : (fun w => η w θ) = fun _ => 0 := by
        funext w; exact ite_eq_right fun h => hθ' h.2
      rw [e1, e2]
      exact ⟨measurable_const, measurable_const⟩
  have hhalf : ∀ {θ : ℝ}, |θ| ≤ R / 100 → |θ| < R / 50 := fun hθ => by linarith
  have hball : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) (R / 50) → ‖z‖ < R / 50 := fun hz =>
    mem_ball_zero_iff.1 hz
  refine ⟨𝒷, Lf, η, hprior, h.meas_dens.comp measurable_swap, fun ℓ x => h.dens_le _, hFm,
    fun ℓ x => ?_, h𝒷m, hcoeff, fun w hw => ⟨?_, ?_⟩, fun w hw z hz => ⟨?_, ?_⟩,
    fun w hw θ hθ => ?_, fun w hw θ hθ => ?_, fun θ hθ ℓ => ?_, fun θ hθ => ?_⟩
  · -- the density bound
    by_cases hx : ∃ y, (y, ℓ) ∈ Dom ∧ T k (y, ℓ) = x
    · obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨b1, b2⟩ := circle_sm_bd h hr (y, ℓ)
      have b3 := (le_abs_self _).trans (circle_small h hk hy).2
      have b4 := (Real.exp_le_exp.2 b3).trans hexp
      have b5 := Real.exp_pos (Λ k ℓ (cvec (T k (y, ℓ)))).re
      have e := h.out k hk _ hy
      change F k ℓ (T k (y, ℓ)) = (circle_norm r π q Dom)⁻¹ * circle_sm r q (y, ℓ) * _ at e
      rw [e]
      have b6 : 0 ≤ (circle_norm r π q Dom)⁻¹ * circle_sm r q (y, ℓ) :=
        mul_nonneg (by linarith) b1
      have b7 : (circle_norm r π q Dom)⁻¹ * circle_sm r q (y, ℓ) ≤ 100 / 99 * Λ₀ :=
        mul_le_mul hNi b2 b1 (by norm_num)
      refine ⟨mul_nonneg b6 b5.le, (mul_le_mul b7 b4 b5.le (by linarith)).trans ?_⟩
      nlinarith
    · rw [h.out_off k ℓ x fun _ y hy he => hx ⟨y, hy, he⟩]
      have := (h.dens_le (0, ℓ)).1.trans (h.dens_le (0, ℓ)).2
      exact ⟨le_rfl, by linarith⟩
  · exact (hfd w hw).snd.congr fun z hz => hLfe w hw z (hball hz)
  · have e : DifferentiableOn ℂ (fun z => WithLp.ofLp (f w z).1) (Metric.ball 0 (R / 50)) :=
      (PiLp.continuousLinearEquiv 2 ℂ fun _ : S => ℂ).differentiable.comp_differentiableOn
        (hfd w hw).fst
    exact e.congr fun z hz => hηe w hw z (hball hz)
  · rw [hLfe w hw z hz]
    exact (le_max_right _ _).trans (hfb w hw z (mem_closedBall_zero_iff.2 hz.le))
  · rw [hηe w hw z hz, ← circle_vlen_eq]
    exact (le_max_left _ _).trans (hfb w hw z (mem_closedBall_zero_iff.2 hz.le))
  · obtain ⟨x, hx, hT, hVx, hη', hL, hrat⟩ := hreal w hw θ (hhalf hθ)
    refine ⟨by rw [hL, Complex.ofReal_im], ?_, fun i => by rw [hη', Complex.ofReal_im]⟩
    rw [hL, Complex.ofReal_re, hrat]
    have b1 := neg_le_of_abs_le (circle_small h hk hx).2
    have b2 := hexpn.trans (Real.exp_le_exp.2 b1)
    nlinarith
  · obtain ⟨x, hx, hT, hVx, hη', hL, hrat⟩ := hreal w hw θ (hhalf hθ)
    have e : (fun i => rotPt w.2 θ i + (η w θ i).re) = x := by
      funext i; rw [hη', Complex.ofReal_re]; ring
    rw [e, hL, Complex.ofReal_re]
    exact (div_mul_cancel₀ _ (hposall hw.2 x).ne').symm
  · -- the law of the preimage and of the direction
    refine Measure.le_iff.2 fun B hB => ?_
    have hm : Measurable fun p : (S → ℝ) × (S → ℝ) =>
        ((fun i => rotPt p θ i + (η (ℓ, p) θ i).re), rotPt p (θ + Real.pi / 2)) := by
      refine Measurable.prodMk (measurable_pi_iff.2 fun i => ?_) (circle_rot_meas _)
      refine ((measurable_pi_apply i).comp (circle_rot_meas θ)).add
        (Complex.measurable_re.comp ((measurable_pi_apply i).comp ?_))
      exact (hcoeff θ).2.comp measurable_prodMk_left
    rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB), smul_apply, smul_eq_mul]
    refine (measure_mono ?_).trans (circle_dom h hk (hexp.trans (by norm_num)) θ ℓ hV hVi hIm hB)
    rintro p ⟨hp, hpb⟩
    obtain ⟨x, hx, hT, hVx, hη', -, -⟩ := hreal (ℓ, p) hpb θ (hhalf hθ)
    dsimp only at hT hVx hη' hx
    have e : (fun i => rotPt p θ i + (η (ℓ, p) θ i).re) = x := by
      funext i; rw [hη', Complex.ofReal_re]; ring
    refine ⟨⟨(x, ℓ), hx, by dsimp only; rw [hT]⟩, ?_⟩
    rw [hVx]
    have hp' : ((fun i => rotPt p θ i + (η (ℓ, p) θ i).re), rotPt p (θ + Real.pi / 2)) ∈ B := hp
    rwa [e] at hp'
  · -- the exceptional mass
    set Φ : L × ((S → ℝ) × (S → ℝ)) → ℝ≥0∞ := fun w => ENNReal.ofReal (F k w.1 (rotPt w.2 θ))
      with hΦ
    have hΦm : Measurable Φ := (hFm.comp (measurable_fst.prodMk
      ((circle_rot_meas θ).comp measurable_snd))).ennreal_ofReal
    have hprod : ∀ B : Set (L × ((S → ℝ) × (S → ℝ))), MeasurableSet B →
        ∫⁻ ℓ, ∫⁻ p in {p | (ℓ, p) ∈ B}, Φ (ℓ, p) ∂(stdGauss S).prod (stdGauss S) ∂π =
          ∫⁻ w in B, Φ w ∂μ := by
      intro B hB
      rw [← lintegral_indicator hB, lintegral_prod _ (hΦm.indicator hB).aemeasurable]
      refine lintegral_congr fun ℓ => ?_
      have hBl : MeasurableSet {p | (ℓ, p) ∈ B} := measurable_prodMk_left hB
      rw [← lintegral_indicator hBl]
      rfl
    calc ∫⁻ ℓ, ∫⁻ p in {p | (ℓ, p) ∉ 𝒷}, ENNReal.ofReal (F k ℓ (rotPt p θ))
          ∂(stdGauss S).prod (stdGauss S) ∂π = ∫⁻ w in 𝒷ᶜ, Φ w ∂μ := hprod 𝒷ᶜ h𝒷m.compl
      _ ≤ ∫⁻ w in H, Φ w ∂μ := by
          rw [← lintegral_indicator h𝒷m.compl, ← lintegral_indicator hHm]
          refine lintegral_mono fun w => ?_
          by_cases hw : w ∈ H
          · rw [indicator_of_mem hw]; exact indicator_le_self _ _ _
          · rw [indicator_of_notMem hw]
            by_cases hw' : w ∈ Pos
            · rw [indicator_of_notMem fun hn : w ∈ 𝒷ᶜ => hn ⟨hw, hw'⟩]
            · refine (indicator_le_self _ _ _).trans (le_of_eq ?_)
              rw [hΦ]
              dsimp only
              rw [circle_out_zero h hr hk hw', ENNReal.ofReal_zero]
      _ = ∫⁻ w in G, Φ w ∂μ := setLIntegral_congr (hHe.trans hGe.symm)
      _ = ∫⁻ ℓ, ∫⁻ p in {p | (ℓ, p) ∈ G}, Φ (ℓ, p) ∂(stdGauss S).prod (stdGauss S) ∂π :=
          (hprod G hGm).symm
      _ ≤ ENNReal.ofReal (circle_norm r π q Dom)⁻¹ *
          (ENNReal.ofReal (Real.exp (-(2 * u ^ 2))) +
            ENNReal.ofReal (Real.exp (-(2 * u ^ 2)))) := by
          refine circle_exc h hr hk hN0 θ hGm fun w hw s hs => ?_
          refine le_trans (measure_mono fun p hp => ?_) ((measure_union_le _ _).trans
            (add_le_add (h.orbit w hw) (h.orbit_real w hw)))
          by_contra hn
          rw [mem_union, not_or] at hn
          obtain ⟨hn1, hn2⟩ := hn
          have hg := hGs hp.2
          refine hg.1 (circle_good h hk hR0 hR1 hκ hN hVi (w := w) (hposall hg.2)
            (hs.trans_le hα) hθ ?_ ?_).2
          · exact fun α z v' a1 a2 a3 => by_contra fun a4 => hn1 ⟨α, z, v', a1, a2, a3, a4⟩
          · exact fun α t v' a1 a2 a3 => by_contra fun a4 => hn2 ⟨α, t, v', a1, a2, a3, a4⟩
      _ ≤ ENNReal.ofReal (Real.exp (-u ^ 2)) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (by linarith)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : Real.exp (-(2 * u ^ 2)) = Real.exp (-u ^ 2) * Real.exp (-u ^ 2) := by
            rw [← Real.exp_add]; ring_nf
          have e2 : Real.exp (-u ^ 2) ≤ 1 / 5 := by
            rw [Real.exp_neg]
            refine (inv_anti₀ (by norm_num) (?_ : (5 : ℝ) ≤ _)).trans (by norm_num)
            nlinarith [Real.add_one_le_exp (u ^ 2)]
          have e3 := Real.exp_pos (-u ^ 2)
          rw [e1]
          have e4 : Real.exp (-u ^ 2) * Real.exp (-u ^ 2) ≤ Real.exp (-u ^ 2) * (1 / 5) :=
            mul_le_mul_of_nonneg_left e2 e3.le
          have e5 : 0 ≤ Real.exp (-u ^ 2) * Real.exp (-u ^ 2) := by positivity
          nlinarith

end System

/-- (46.3) [eq:P37] and (46.4) [eq:P38] for every admissible parameter. -/
theorem circle_rep (C₁ : ℝ) (hC₁ : 0 < C₁) : ∃ u₀ : ℝ, ∀ (S : Type) [Fintype S] [DecidableEq S]
    (K L : Type) [MeasurableSpace K] [MeasurableSpace L] [StandardBorelSpace L] (u r Λ₀ κ : ℝ)
    (π : Measure L) (adm : Set K) (q : (S → ℝ) × L → ℝ) (Dom Ret : Set ((S → ℝ) × L))
    (T : K → (S → ℝ) × L → S → ℝ) (F : K → L → (S → ℝ) → ℝ) (DomC : L → Set (S → ℂ))
    (Ψ : K → L → (S → ℂ) → S → ℂ) (Λ : K → L → (S → ℂ) → ℂ), u₀ ≤ u → 0 < r →
    Real.arccos (Real.exp (-r)) ≤ (u ^ (-C₁)) ^ 2 → κ ≤ u ^ (-C₁) / 100 →
    RotSystem u C₁ r Λ₀ κ π adm q Dom Ret T F DomC Ψ Λ → ∀ k ∈ adm,
      ∃ 𝒷 Lf η, IsCircle u C₁ r Λ₀ π (fun ℓ x => q (x, ℓ)) (F k) 𝒷 Lf η := by
  refine ⟨2, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu hr hα hκ h _ hk
  exact circle_main h hC₁ hu hr hα hκ hk

end AndersonEdge.Exposure
