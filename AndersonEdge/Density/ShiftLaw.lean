module

public import AndersonEdge.Lower.CenteredWitness
public import Anderson2D.Grid.Space

/-!
# The density comparison of the shifts

§39.2 [inw:33.2]: the effective shift `x(z)` has derivative `−1 + o(1)`, and
`x = ξ + X^{(1)} + X^{(2)}` with a small independent Gaussian vector `X^{(2)}`. The law of
`(X^{(1)}, X^{(2)})` is compared with the centered law of (39.3) [eq:D10], one coordinate at a time.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Anderson2D.Grid
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- An effective shift on `|t| ≤ ρ`: it vanishes at zero, and `x(t) + t` has the Lipschitz constant
`δ`, §39.2 [inw:33.2]. -/
structure ShiftOk (ρ δ : ℝ) (x : ℝ → ℝ) : Prop where
  /-- The shift of the anchor. -/
  zero : x 0 = 0
  /-- The derivative is `−1` up to `δ`. -/
  lip : ∀ r t : ℝ, |r| ≤ ρ → |t| ≤ ρ → |(x t + t) - (x r + r)| ≤ δ * |t - r|

/-- The radius `σ(1 + √σ)` of the enlarged interval, §39.2 [inw:33.2]. -/
def wideDev (σ : ℝ) : ℝ := σ * (1 + √σ)

/-! ### One coordinate -/

/-- The uniform law on `[−a, a]` of any set is the normalized length of its part in `[−a, a]`. -/
private theorem shiftLaw_interval_apply (a : ℝ) (S : Set ℝ) :
    intervalLaw a S = ENNReal.ofReal (2 * a)⁻¹ * volume (S ∩ Set.Icc (-a) a) := by
  rw [intervalLaw, _root_.smul_apply, Measure.restrict_apply' measurableSet_Icc, smul_eq_mul]

/-- A set on which `φ` contracts distances by at most the factor `κ` has at most `κ⁻¹` times the
length of its image. -/
private theorem shiftLaw_volume_le {φ : ℝ → ℝ} {A : Set ℝ} {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ a ∈ A, ∀ b ∈ A, κ * |a - b| ≤ |φ a - φ b|) :
    volume A ≤ ENNReal.ofReal κ⁻¹ * volume (φ '' A) := by
  have hinj : Set.InjOn φ A := by
    intro a ha b hb hab
    have h1 := h a ha b hb
    rw [hab, sub_self, abs_zero] at h1
    have h2 : |a - b| ≤ 0 := nonpos_of_mul_nonpos_right h1 hκ
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)
  have hψ : ∀ a ∈ A, Function.invFunOn φ A (φ a) = a := fun a ha => hinj.leftInvOn_invFunOn ha
  have hlip : LipschitzOnWith (Real.toNNReal κ⁻¹) (Function.invFunOn φ A) (φ '' A) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [hψ a ha, hψ b hb, Real.dist_eq, Real.dist_eq,
      Real.coe_toNNReal _ (inv_nonneg.2 hκ.le), inv_mul_eq_div, le_div_iff₀ hκ, mul_comm]
    exact h a ha b hb
  have himg : Function.invFunOn φ A '' (φ '' A) = A := by
    ext a
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      rwa [hψ b hb]
    · exact fun ha => ⟨φ a, ⟨a, ha, rfl⟩, hψ a ha⟩
  have h1 := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [himg, ENNReal.rpow_one, hausdorffMeasure_real] at h1
  exact h1

/-- One coordinate of (39.3) [eq:D10]: `z` is uniform on `[−σ, σ]`, `|z₀| ≤ σ` is the value at the
anchor and `|r| ≤ σ√σ/2` the value of `X^{(2)}`; the law of `x(z − z₀) − z₀ − r` has at most the
density of the uniform law on the wider interval, up to the factor `(1 + √σ)/(1 − δ)`. -/
theorem shift_one {ρ δ σ z₀ r : ℝ} {x : ℝ → ℝ} (hx : ShiftOk ρ δ x) (hσ : 0 < σ) (hρ : 2 * σ ≤ ρ)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hδσ : 4 * δ ≤ √σ) (hz : |z₀| ≤ σ) (hr : |r| ≤ σ * √σ / 2)
    (S : Set ℝ) :
    intervalLaw σ {z | x (z - z₀) - z₀ - r ∈ S} ≤
      ENNReal.ofReal ((1 + √σ) / (1 - δ)) * intervalLaw (wideDev σ) S := by
  have h1δ : 0 < 1 - δ := by linarith
  have h0 : |(0 : ℝ)| ≤ ρ := by rw [abs_zero]; linarith
  have htime : ∀ z, |z| ≤ σ → |z - z₀| ≤ 2 * σ := fun z hz' =>
    (abs_sub _ _).trans (by linarith)
  obtain ⟨A, hA⟩ : ∃ A, A = {z | x (z - z₀) - z₀ - r ∈ S} ∩ Set.Icc (-σ) σ := ⟨_, rfl⟩
  have hmem : ∀ z ∈ A, |z| ≤ σ := fun z hz' => by
    rw [hA] at hz'; exact abs_le.2 hz'.2
  have hexp : ∀ a ∈ A, ∀ b ∈ A, (1 - δ) * |a - b| ≤
      |(x (a - z₀) - z₀ - r) - (x (b - z₀) - z₀ - r)| := by
    intro a ha b hb
    have h := hx.lip (b - z₀) (a - z₀) ((htime b (hmem b hb)).trans hρ)
      ((htime a (hmem a ha)).trans hρ)
    have e1 : (x (a - z₀) + (a - z₀)) - (x (b - z₀) + (b - z₀)) =
        ((x (a - z₀) - z₀ - r) - (x (b - z₀) - z₀ - r)) + (a - b) := by ring
    have e2 : (a - z₀) - (b - z₀) = a - b := by ring
    rw [e1, e2] at h
    have h3 := abs_sub ((x (a - z₀) - z₀ - r) - (x (b - z₀) - z₀ - r) + (a - b))
      ((x (a - z₀) - z₀ - r) - (x (b - z₀) - z₀ - r))
    rw [add_sub_cancel_left] at h3
    linarith
  have himg : (fun z => x (z - z₀) - z₀ - r) '' A ⊆ S ∩ Set.Icc (-(wideDev σ)) (wideDev σ) := by
    rintro _ ⟨z, hz', rfl⟩
    refine ⟨by rw [hA] at hz'; exact hz'.1, abs_le.1 ?_⟩
    have h := hx.lip 0 (z - z₀) h0 ((htime z (hmem z hz')).trans hρ)
    rw [hx.zero, add_zero, sub_zero, sub_zero] at h
    have h2 : |x (z - z₀) + (z - z₀)| ≤ δ * (2 * σ) :=
      h.trans (mul_le_mul_of_nonneg_left (htime z (hmem z hz')) hδ)
    have e : x (z - z₀) - z₀ - r = (x (z - z₀) + (z - z₀)) - z - r := by ring
    have h3 : δ * (2 * σ) ≤ σ * √σ / 2 := by
      have := mul_le_mul_of_nonneg_left hδσ hσ.le
      linarith
    have h4 : |x (z - z₀) - z₀ - r| ≤ |x (z - z₀) + (z - z₀)| + |z| + |r| := by
      rw [e]
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have h5 : wideDev σ = σ + σ * √σ := by unfold wideDev; ring
    have h6 := hmem z hz'
    linarith
  have hvol : volume A ≤ ENNReal.ofReal (1 - δ)⁻¹ *
      volume (S ∩ Set.Icc (-(wideDev σ)) (wideDev σ)) :=
    (shiftLaw_volume_le h1δ hexp).trans (mul_le_mul' le_rfl (measure_mono himg))
  have hconst : ENNReal.ofReal (2 * σ)⁻¹ * ENNReal.ofReal (1 - δ)⁻¹ =
      ENNReal.ofReal ((1 + √σ) / (1 - δ)) * ENNReal.ofReal (2 * wideDev σ)⁻¹ := by
    have h1 : 0 < 1 + √σ := by positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine congrArg ENNReal.ofReal ?_
    unfold wideDev
    field_simp
  rw [shiftLaw_interval_apply, shiftLaw_interval_apply, ← hA, ← mul_assoc, ← hconst, mul_assoc]
  exact mul_le_mul' le_rfl hvol

/-! ### The `n` kept labels -/

/-- The coordinates of an i.i.d. vector at distinct labels form an i.i.d. vector. -/
private theorem shiftLaw_marginal {m n : ℕ} (f : Fin n ↪ Fin m) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    Measure.map (fun (z : Fin m → ℝ) (i : Fin n) => z (f i)) (Measure.pi fun _ : Fin m => ν) =
      Measure.pi fun _ : Fin n => ν := by
  classical
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hm : Measurable fun (z : Fin m → ℝ) (i : Fin n) => z (f i) := by fun_prop
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : (fun (z : Fin m → ℝ) (i : Fin n) => z (f i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Function.extend f s fun _ => Set.univ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h j
      by_cases hj : ∃ i, f i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [f.injective.extend_apply]
        exact h i
      · rw [Function.extend_apply' _ _ _ hj]
        trivial
    · intro h i
      have h1 := h (f i)
      rwa [f.injective.extend_apply] at h1
  rw [e, Measure.pi_pi]
  refine (Fintype.prod_of_injective f f.injective _ _ (fun j hj => ?_) fun i => ?_).symm
  · rw [Function.extend_apply' _ _ _ hj, measure_univ]
  · rw [f.injective.extend_apply]

/-- If each factor is at most `c` times another one, the product is at most `c ^ n` times the other
product. -/
private theorem shiftLaw_pi_le {c : ENNReal} : ∀ {n : ℕ} (μ ν : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)], (∀ i, μ i ≤ c • ν i) →
    Measure.pi μ ≤ c ^ n • Measure.pi ν
  | 0, μ, ν, _, _, _ => by
    rw [pow_zero, one_smul, Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | n + 1, μ, ν, _, _, h => by
    have hμ := measurePreserving_piFinSuccAbove μ 0
    have hν := measurePreserving_piFinSuccAbove ν 0
    have ih := shiftLaw_pi_le (fun i => μ (Fin.succAbove 0 i)) (fun i => ν (Fin.succAbove 0 i))
      fun i => h _
    have h1 := Measure.prod_mono (h 0) ih
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← pow_succ'] at h1
    rw [← (hμ.symm _).map_eq, ← (hν.symm _).map_eq,
      ← Measure.map_smul (c ^ (n + 1)) (MeasurableEquiv.measurable _).aemeasurable]
    exact Measure.map_mono h1 (MeasurableEquiv.measurable _)

/-- An effective shift agrees on `|t| ≤ ρ` with a continuous function. -/
private theorem shiftLaw_continuous {ρ δ : ℝ} {x : ℝ → ℝ} (hx : ShiftOk ρ δ x) (hρ : 0 ≤ ρ)
    (hδ : 0 ≤ δ) : ∃ y : ℝ → ℝ, Continuous y ∧ ∀ t, |t| ≤ ρ → y t = x t := by
  have hlip : LipschitzOnWith (Real.toNNReal (δ + 1)) x (Set.Icc (-ρ) ρ) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ δ + 1)]
    have h := hx.lip b a (abs_le.2 hb) (abs_le.2 ha)
    have h1 := abs_sub ((x a + a) - (x b + b)) (a - b)
    have e : (x a + a) - (x b + b) - (a - b) = x a - x b := by ring
    rw [e] at h1
    linarith
  have hclamp : ∀ t, max (-ρ) (min t ρ) ∈ Set.Icc (-ρ) ρ := fun t =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  refine ⟨fun t => x (max (-ρ) (min t ρ)),
    hlip.continuousOn.comp_continuous (by fun_prop) hclamp, fun t ht => ?_⟩
  have h := abs_le.1 ht
  refine congrArg x ?_
  rw [min_eq_left h.2, max_eq_right h.1]

/-- The uniform law on `[−a, a]` gives no mass to `a < |y|`. -/
private theorem shiftLaw_interval_null (a : ℝ) : intervalLaw a {y | a < |y|} = 0 := by
  have he : {y : ℝ | a < |y|} ∩ Set.Icc (-a) a = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy => absurd (abs_le.2 hy.2) (not_le.2 hy.1)
  rw [shiftLaw_interval_apply, he, measure_empty, mul_zero]

/-- Under independent uniform laws on `[−a, a]` all coordinates lie in `[−a, a]`, almost surely. -/
private theorem shiftLaw_pi_null (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (Measure.pi fun _ : Fin m => intervalLaw a) {z | ∃ j, a < |z j|} = 0 := by
  have := (halfMoment_interval ha).1
  have h : {z : Fin m → ℝ | ∃ j, a < |z j|} = ⋃ j, Function.eval j ⁻¹' {y : ℝ | a < |y|} := by
    ext z
    simp
  rw [h]
  exact measure_iUnion_null fun j => Measure.pi_eval_preimage_null _ (shiftLaw_interval_null a)

/-- **(39.3) [eq:D10]**, the loss `(1 + √σ)^n(1 − δ)^{−n}`: the law of the two shifts of the `n`
kept labels `f i`, on the part `|X^{(2)}| ≤ σ√σ/2`, against `centeredLaw`, for every set `N`. -/
theorem shift_compare {m n : ℕ} (f : Fin n ↪ Fin m) {ρ δ σ R : ℝ} {x : Fin n → ℝ → ℝ}
    (hx : ∀ i, ShiftOk ρ δ (x i)) (hσ : 0 < σ) (hρ : 2 * σ ≤ ρ) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hδσ : 4 * δ ≤ √σ) {z₀ : Fin m → ℝ} (hz : ∀ j, |z₀ j| ≤ σ)
    (N : Set ((Fin n → ℝ) × (Fin n → ℝ))) :
    ((Measure.pi fun _ : Fin m => intervalLaw σ).prod (stdGauss (Fin m)))
        {w | (∀ i, |Real.exp (-(20 * R)) * w.2 (f i)| ≤ σ * √σ / 2) ∧
          (fun i => x i (w.1 (f i) - z₀ (f i)) - z₀ (f i) - Real.exp (-(20 * R)) * w.2 (f i),
            fun i => Real.exp (-(20 * R)) * w.2 (f i)) ∈ N} ≤
      ENNReal.ofReal ((1 + √σ) / (1 - δ)) ^ n * centeredLaw n (wideDev σ) R N := by
  have hα : 0 < wideDev σ := mul_pos hσ (by positivity)
  have := (halfMoment_interval hσ).1
  have := (halfMoment_interval hα).1
  have hγ : IsProbabilityMeasure (stdGauss (Fin m)) := by unfold stdGauss; infer_instance
  have hρ0 : 0 ≤ ρ := by linarith
  -- continuous shifts
  choose y hyc hyx using fun i => shiftLaw_continuous (hx i) hρ0 hδ
  have hy : ∀ i, ShiftOk ρ δ (y i) := fun i =>
    { zero := by rw [hyx i 0 (by rwa [abs_zero]), (hx i).zero]
      lip := fun a b ha hb => by
        rw [hyx i a ha, hyx i b hb]
        exact (hx i).lip a b ha hb }
  -- a measurable set of outputs
  obtain ⟨N', hNN, hN', hNeq⟩ : ∃ N', N ⊆ N' ∧ MeasurableSet N' ∧
      centeredLaw n (wideDev σ) R N' = centeredLaw n (wideDev σ) R N :=
    ⟨_, subset_toMeasurable _ _, measurableSet_toMeasurable _ _, measure_toMeasurable _⟩
  rw [← hNeq]
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(20 * R)) := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨E, hE⟩ : ∃ E : Set ((Fin m → ℝ) × (Fin m → ℝ)), E =
      {w | (∀ i, |c * w.2 (f i)| ≤ σ * √σ / 2) ∧
        (fun i => y i (w.1 (f i) - z₀ (f i)) - z₀ (f i) - c * w.2 (f i),
          fun i => c * w.2 (f i)) ∈ N'} := ⟨_, rfl⟩
  have hEm : MeasurableSet E := by
    have h1 : MeasurableSet
        {w : (Fin m → ℝ) × (Fin m → ℝ) | ∀ i, |c * w.2 (f i)| ≤ σ * √σ / 2} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
    have h2 : Measurable fun w : (Fin m → ℝ) × (Fin m → ℝ) =>
        (fun i => y i (w.1 (f i) - z₀ (f i)) - z₀ (f i) - c * w.2 (f i),
          fun i => c * w.2 (f i)) := by
      refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (by fun_prop)
      exact (((hyc i).measurable.comp (by fun_prop)).sub measurable_const).sub (by fun_prop)
    rw [hE]
    exact h1.inter (hN'.preimage h2)
  -- the event of the shifts lies in `E`, up to a null set
  have hsub : {w : (Fin m → ℝ) × (Fin m → ℝ) | (∀ i, |c * w.2 (f i)| ≤ σ * √σ / 2) ∧
        (fun i => x i (w.1 (f i) - z₀ (f i)) - z₀ (f i) - c * w.2 (f i),
          fun i => c * w.2 (f i)) ∈ N} ⊆ E ∪ {z | ∃ j, σ < |z j|} ×ˢ Set.univ := by
    rintro w ⟨h1, h2⟩
    by_cases hw : ∃ j, σ < |w.1 j|
    · exact Or.inr ⟨hw, trivial⟩
    · push Not at hw
      refine Or.inl ?_
      rw [hE]
      refine ⟨h1, hNN ?_⟩
      have e : (fun i => y i (w.1 (f i) - z₀ (f i)) - z₀ (f i) - c * w.2 (f i)) =
          fun i => x i (w.1 (f i) - z₀ (f i)) - z₀ (f i) - c * w.2 (f i) := by
        funext i
        rw [hyx i _ ((abs_sub _ _).trans (by linarith [hw (f i), hz (f i)]))]
      rw [e]
      exact h2
  have hnull : ((Measure.pi fun _ : Fin m => intervalLaw σ).prod (stdGauss (Fin m)))
      ({z | ∃ j, σ < |z j|} ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, shiftLaw_pi_null m hσ, zero_mul]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hnull, add_zero, Measure.prod_apply_symm hEm]
  -- the law of the first shift at a fixed value of the Gaussian vector
  obtain ⟨F, hF⟩ : ∃ F : (Fin n → ℝ) → ENNReal, F = fun r =>
      (Measure.pi fun _ : Fin n => intervalLaw (wideDev σ)) ((fun a => (a, r)) ⁻¹' N') := ⟨_, rfl⟩
  have hFm : Measurable F := hF ▸ measurable_measure_prodMk_right hN'
  have hsec : ∀ g : Fin m → ℝ,
      (Measure.pi fun _ : Fin m => intervalLaw σ) ((fun z => (z, g)) ⁻¹' E) ≤
        ENNReal.ofReal ((1 + √σ) / (1 - δ)) ^ n * F (fun i => c * g (f i)) := by
    intro g
    by_cases hg : ∀ i, |c * g (f i)| ≤ σ * √σ / 2
    swap
    · have h0 : (fun z => (z, g)) ⁻¹' E = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun z hz' => hg ?_
        rw [hE] at hz'
        exact hz'.1
      rw [h0, measure_empty]
      exact zero_le
    obtain ⟨φ, hφ⟩ : ∃ φ : Fin n → ℝ → ℝ, φ = fun i u =>
        y i (u - z₀ (f i)) - z₀ (f i) - c * g (f i) := ⟨_, rfl⟩
    have hφm : ∀ i, Measurable (φ i) := fun i => by
      have := hyc i
      rw [hφ]; fun_prop
    have hΦ : Measurable fun (u : Fin n → ℝ) i => φ i (u i) :=
      Measurable.of_eval fun i => (hφm i).comp (measurable_pi_apply i)
    have hproj : Measurable fun (z : Fin m → ℝ) (i : Fin n) => z (f i) := by fun_prop
    have hsecm : MeasurableSet ((fun a => (a, fun i => c * g (f i))) ⁻¹' N') :=
      measurable_prodMk_right hN'
    have hpre : (fun z => (z, g)) ⁻¹' E = (fun (z : Fin m → ℝ) (i : Fin n) => z (f i)) ⁻¹'
        ((fun (u : Fin n → ℝ) i => φ i (u i)) ⁻¹'
          ((fun a => (a, fun i => c * g (f i))) ⁻¹' N')) := by
      ext z
      rw [hE, hφ]
      exact and_iff_right hg
    have hprob : ∀ i, IsProbabilityMeasure (Measure.map (φ i) (intervalLaw σ)) := fun i =>
      ⟨by rw [Measure.map_apply (hφm i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hone : ∀ i, Measure.map (φ i) (intervalLaw σ) ≤
        ENNReal.ofReal ((1 + √σ) / (1 - δ)) • intervalLaw (wideDev σ) := by
      intro i
      refine Measure.le_iff.2 fun S hS => ?_
      rw [Measure.map_apply (hφm i) hS, _root_.smul_apply, smul_eq_mul, hφ]
      exact shift_one (hy i) hσ hρ hδ hδ1 hδσ (hz (f i)) (hg i) S
    rw [hpre, ← Measure.map_apply hproj (hΦ hsecm), shiftLaw_marginal f,
      ← Measure.map_apply hΦ hsecm,
      Measure.pi_map_pi (μ := fun _ : Fin n => intervalLaw σ) fun i => (hφm i).aemeasurable, hF]
    refine (shiftLaw_pi_le _ _ hone _).trans_eq ?_
    rw [_root_.smul_apply, smul_eq_mul]
  -- the law of the second shift
  have hr : Measurable fun (g : Fin m → ℝ) (i : Fin n) => c * g (f i) := by fun_prop
  have hlaw : Measure.map (fun (g : Fin m → ℝ) (i : Fin n) => c * g (f i)) (stdGauss (Fin m)) =
      Measure.pi fun _ : Fin n => gaussianReal 0 (Real.exp (-(40 * R))).toNNReal := by
    have hproj : Measurable fun (z : Fin m → ℝ) (i : Fin n) => z (f i) := by fun_prop
    have hmul : Measurable fun (u : Fin n → ℝ) (i : Fin n) => c * u i := by fun_prop
    have hcomp : (fun (g : Fin m → ℝ) (i : Fin n) => c * g (f i)) =
        (fun (u : Fin n → ℝ) (i : Fin n) => c * u i) ∘ fun z i => z (f i) := rfl
    have hmap : Measure.map (fun u => c * u) (gaussianReal 0 1) =
        gaussianReal 0 (Real.exp (-(40 * R))).toNNReal := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      refine congrArg (gaussianReal 0) (NNReal.eq ?_)
      rw [NNReal.coe_mk, Real.coe_toNNReal _ (Real.exp_pos _).le, hc, sq, ← Real.exp_add]
      refine congrArg Real.exp ?_
      ring
    have : IsProbabilityMeasure (Measure.map (fun u => c * u) (gaussianReal 0 1)) := by
      rw [hmap]; infer_instance
    rw [hcomp, ← Measure.map_map hmul hproj, stdGauss, shiftLaw_marginal f,
      Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1) fun _ => by fun_prop, hmap]
  have hFr : Measurable fun g : Fin m → ℝ => F fun i => c * g (f i) := hFm.comp hr
  refine (lintegral_mono hsec).trans_eq ?_
  rw [lintegral_const_mul _ hFr, ← lintegral_map hFm hr, hlaw, centeredLaw,
    Measure.prod_apply_symm hN', hF]

/-! ### The room for the two shifts -/

/-- The tail of one standard Gaussian coordinate. -/
private theorem shiftLaw_coord_tail {ι : Type} [Fintype ι] (o : ι) {t : ℝ} (ht : 0 ≤ t) :
    stdGauss ι {X | t < |X o|} ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / 2))) := by
  have hm : ∀ s : ℝ, mgf id (gaussianReal 0 1) s = Real.exp (s ^ 2 / 2) := by
    intro s
    rw [mgf_id_gaussianReal]
    simp
  have h1 := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) t ht
    (integrable_exp_mul_gaussianReal t)
  have h2 := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) (t := -t) (-t)
    (neg_nonpos.2 ht) (integrable_exp_mul_gaussianReal (-t))
  rw [hm, ← Real.exp_add] at h1 h2
  have e1 : -t * t + t ^ 2 / 2 = -(t ^ 2 / 2) := by ring
  have e2 : - -t * -t + (-t) ^ 2 / 2 = -(t ^ 2 / 2) := by ring
  rw [e1] at h1
  rw [e2] at h2
  have h : stdGauss ι {X | t < |X o|} = gaussianReal 0 1 {x | t < |x|} :=
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) o).measure_preimage
      (measurableSet_lt measurable_const measurable_norm).nullMeasurableSet
  rw [h, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsub : {x : ℝ | t < |x|} ⊆ {x | t ≤ id x} ∪ {x | id x ≤ -t} := by
    intro x (hx : t < |x|)
    rcases lt_abs.1 hx with h | h
    · exact Or.inl h.le
    · exact Or.inr (show x ≤ -t by linarith)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- The part of the law of `(z, g)` on which `|z_j| ≤ σ` for all labels and `|X^{(2)}| ≤ σ√σ/2` for
the labels of `K`, §39.2 [inw:33.2]. -/
theorem shift_room {m : ℕ} (K : Finset (Fin m)) {σ : ℝ} (hσ : 0 < σ) (R : ℝ) :
    ENNReal.ofReal (1 - 2 * K.card * Real.exp (-(σ ^ 3 * Real.exp (40 * R) / 8))) ≤
      ((Measure.pi fun _ : Fin m => intervalLaw σ).prod (stdGauss (Fin m)))
        {w | (∀ j, |w.1 j| ≤ σ) ∧ ∀ j ∈ K, |Real.exp (-(20 * R)) * w.2 j| ≤ σ * √σ / 2} := by
  have := (halfMoment_interval hσ).1
  have hγ : IsProbabilityMeasure (stdGauss (Fin m)) := by unfold stdGauss; infer_instance
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = σ * √σ / 2 * Real.exp (20 * R) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = Real.exp (-(σ ^ 3 * Real.exp (40 * R) / 8)) := ⟨_, rfl⟩
  rw [← hp]
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hpτ : Real.exp (-(τ ^ 2 / 2)) = p := by
    have h1 : τ ^ 2 / 2 = σ ^ 3 * Real.exp (40 * R) / 8 := by
      have h2 : Real.exp (20 * R) ^ 2 = Real.exp (40 * R) := by
        rw [sq, ← Real.exp_add]
        refine congrArg Real.exp ?_
        ring
      rw [hτ, mul_pow, div_pow, mul_pow, Real.sq_sqrt hσ.le, h2]
      ring
    rw [h1, hp]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (Measure.pi fun _ : Fin m => intervalLaw σ).prod (stdGauss (Fin m)) :=
    ⟨_, rfl⟩
  have hμp : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  rw [← hμ]
  obtain ⟨G, hG⟩ : ∃ G : Set ((Fin m → ℝ) × (Fin m → ℝ)), G =
      {w | (∀ j, |w.1 j| ≤ σ) ∧ ∀ j ∈ K, |Real.exp (-(20 * R)) * w.2 j| ≤ σ * √σ / 2} :=
    ⟨_, rfl⟩
  rw [← hG]
  have hcover : (Set.univ : Set ((Fin m → ℝ) × (Fin m → ℝ))) ⊆
      G ∪ ({z | ∃ j, σ < |z j|} ×ˢ Set.univ ∪
        ⋃ j ∈ K, (Set.univ : Set (Fin m → ℝ)) ×ˢ {g | τ < |g j|}) := by
    intro w _
    by_cases h1 : ∃ j, σ < |w.1 j|
    · exact Or.inr (Or.inl ⟨h1, trivial⟩)
    by_cases h2 : ∃ j ∈ K, τ < |w.2 j|
    · obtain ⟨j, hj, hlt⟩ := h2
      exact Or.inr (Or.inr (Set.mem_iUnion₂.2 ⟨j, hj, trivial, hlt⟩))
    push Not at h1 h2
    refine Or.inl ?_
    rw [hG]
    refine ⟨h1, fun j hj => ?_⟩
    have h3 := mul_le_mul_of_nonneg_left (h2 j hj) (Real.exp_pos (-(20 * R))).le
    have h4 : Real.exp (-(20 * R)) * τ = σ * √σ / 2 := by
      rw [hτ, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [abs_mul, Real.abs_exp]
    exact h3.trans_eq h4
  have hz : μ ({z | ∃ j, σ < |z j|} ×ˢ Set.univ) = 0 := by
    rw [hμ, Measure.prod_prod, shiftLaw_pi_null m hσ, zero_mul]
  have hg : ∀ j, μ ((Set.univ : Set (Fin m → ℝ)) ×ˢ {g | τ < |g j|}) ≤ ENNReal.ofReal (2 * p) := by
    intro j
    rw [hμ, Measure.prod_prod, measure_univ, one_mul, ← hpτ]
    exact shiftLaw_coord_tail j hτ0
  have hbad : μ ({z | ∃ j, σ < |z j|} ×ˢ Set.univ ∪
      ⋃ j ∈ K, (Set.univ : Set (Fin m → ℝ)) ×ˢ {g | τ < |g j|}) ≤
        ENNReal.ofReal (2 * K.card * p) := by
    refine (measure_union_le _ _).trans ?_
    rw [hz, zero_add]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j _ => hg j).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine congrArg ENNReal.ofReal ?_
    ring
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, tsub_le_iff_right,
    ← measure_univ (μ := μ)]
  exact (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add le_rfl hbad))

end AndersonEdge
