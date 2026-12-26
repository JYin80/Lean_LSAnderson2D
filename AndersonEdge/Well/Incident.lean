module

public import AndersonEdge.Well.Response

/-!
# The incident average for a law with pins at a free size

§47 [sec:incident] and §60.4 [ss:well:4] for any tile law with pins whose base satisfies the column
relation (47.3) [eq:P53]: the local incident average with factor `κ^{-600}`, threshold `κ^{604}` and
error `e^{-Dκ}`, for every residual fraction, every number of pieces, every exterior and every
source. The strength is `e^{-c κ^{0.9}}`, `c ≥ 1`: `c = 1` in §§47, 60 and `c = 100` in §66.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge.Well

open Anderson2D.Transmission

/-! ### The two defects -/

/-- The two defects of a closing piece are at most `C/(1 + A |G|)`, also for a piece of strength
zero, where the first one vanishes. -/
private theorem incident_defect {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ σ β A : ℝ, 0 < σ → 0 ≤ β → 0 < A → σ * β ≤ c * A →
      ∀ G : ℂ, σ * β * ‖G‖ ^ 2 ≤ G.im → Complex.I + ξ * A * G ≠ 0 ∧
        ‖closeMean (shiftLaw χ (A / σ) β.toNNReal) β
            (1 + 2 * Complex.I * ((σ * β : ℝ) : ℂ) * G)‖ +
          (‖Complex.I + ξ * A * G‖ ^ 2)⁻¹ ≤ C / (1 + A * ‖G‖) := by
  obtain ⟨c, C, hc, hC, h⟩ := Incident.defect_le hχ hξ
  refine ⟨c, max (2 * C) (max (3 / 2) (1 / (2 * ξ ^ 2))), hc, lt_max_of_lt_left (by positivity),
    fun σ β A hσ hβ hA hs G hG => ?_⟩
  set K := max (2 * C) (max (3 / 2) (1 / (2 * ξ ^ 2))) with hK
  have hx : 0 ≤ A * ‖G‖ := by positivity
  have hx1 : 0 < 1 + A * ‖G‖ := by linarith
  have hne : 0 < ‖Complex.I + ξ * A * G‖ ^ 2 → Complex.I + ξ * A * G ≠ 0 := fun h0 =>
    norm_ne_zero_iff.1 (pow_ne_zero_iff two_ne_zero |>.1 h0.ne')
  rcases hβ.lt_or_eq with hβ | rfl
  · obtain ⟨h1, h2⟩ := h σ β A hσ hβ hA hs G hG
    have h3 : 0 < ‖Complex.I + ξ * A * G‖ ^ 2 := pos_of_mul_pos_right (hx1.trans_le h2) hC.le
    refine ⟨hne h3, ?_⟩
    have h4 : (‖Complex.I + ξ * A * G‖ ^ 2)⁻¹ ≤ C / (1 + A * ‖G‖) := by
      rw [inv_eq_one_div, div_le_div_iff₀ h3 hx1]
      linarith
    calc _ ≤ C / (1 + A * ‖G‖) + C / (1 + A * ‖G‖) := add_le_add h1 h4
      _ = 2 * C / (1 + A * ‖G‖) := by ring
      _ ≤ K / (1 + A * ‖G‖) := by gcongr; exact le_max_left _ _
  · have h0 : closeMean (shiftLaw χ (A / σ) (0 : ℝ).toNNReal) 0
        (1 + 2 * Complex.I * ((σ * 0 : ℝ) : ℂ) * G) = 0 := by
      rw [closeMean, ite_eq_left (by simp)]
    have him : 0 ≤ G.im := by simpa using hG
    have hsq : ‖Complex.I + ξ * A * G‖ ^ 2 =
        1 + 2 * (ξ * A) * G.im + ξ ^ 2 * (A * ‖G‖) ^ 2 := by
      rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
        ← Complex.ofReal_mul]
      simp only [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]
      ring
    have h1 : 0 ≤ 2 * (ξ * A) * G.im := by positivity
    have h3 : 0 < ‖Complex.I + ξ * A * G‖ ^ 2 := by rw [hsq]; positivity
    refine ⟨hne h3, ?_⟩
    rw [h0, norm_zero, zero_add, inv_eq_one_div, div_le_div_iff₀ h3 hx1, one_mul, hsq]
    have k1 : 3 / 2 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have k2 : 1 / 2 ≤ K * ξ ^ 2 := by
      have : 1 / (2 * ξ ^ 2) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
      calc (1 / 2 : ℝ) = 1 / (2 * ξ ^ 2) * ξ ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    have k3 := mul_le_mul_of_nonneg_right k2 (sq_nonneg (A * ‖G‖))
    have k4 : 0 ≤ K * (2 * (ξ * A) * G.im) := mul_nonneg (by linarith) h1
    nlinarith [sq_nonneg (A * ‖G‖ - 1)]

/-! ### Exceptional sets in the average -/

section Average

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X} {ρ : Measure Θ}
  {ν : Measure ℝ}

/-- A measurable function with values in `[0, 1]` is integrable. -/
private theorem incident_int {Y : Type*} [MeasurableSpace Y] {π : Measure Y} [IsFiniteMeasure π]
    {f : Y → ℝ} (hf : Measurable f) (h : ∀ p, 0 ≤ f p ∧ f p ≤ 1) : Integrable f π :=
  Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (h p).1]; exact (h p).2)

/-- A function with values in `[0, 1]` restricted by a condition. -/
private theorem incident_ite (q : Prop) [Decidable q] {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) :
    0 ≤ (if q then t else 0) ∧ (if q then t else 0) ≤ 1 := by
  split_ifs
  · exact ht
  · norm_num

/-- Iterated averages of functions with values in `[0, 1]`. -/
private theorem incident_inner [IsProbabilityMeasure ν] {f : X → ℝ → ℝ}
    (mf : Measurable (Function.uncurry f)) (hf : ∀ w y, 0 ≤ f w y ∧ f w y ≤ 1) :
    (∀ w, Integrable (f w) ν) ∧ Measurable (fun w => ∫ y, f w y ∂ν) ∧
      ∀ w, 0 ≤ ∫ y, f w y ∂ν ∧ ∫ y, f w y ∂ν ≤ 1 := by
  have h1 : ∀ w, Integrable (f w) ν := fun w =>
    incident_int (mf.comp measurable_prodMk_left) (hf w)
  refine ⟨h1, mf.stronglyMeasurable.integral_prod_right.measurable, fun w =>
    ⟨integral_nonneg fun y => (hf w y).1, ?_⟩⟩
  refine (integral_mono (h1 w) (integrable_const 1) fun y => (hf w y).2).trans_eq ?_
  simp

/-- The iterated average of a weighted amplitude, from a pointwise bound by two terms. -/
private theorem incident_double [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F f f' : X → ℝ → ℝ} (mf : Measurable (Function.uncurry f)) (hf : ∀ w y, 0 ≤ f w y ∧ f w y ≤ 1)
    (mf' : Measurable (Function.uncurry f')) (hf' : ∀ w y, 0 ≤ f' w y ∧ f' w y ≤ 1) {α α' : ℝ}
    (h : ∀ w y, 0 ≤ F w y ∧ F w y ≤ α * f w y + α' * f' w y) :
    ∫ w, ∫ y, F w y ∂ν ∂μ ≤ α * ∫ w, ∫ y, f w y ∂ν ∂μ + α' * ∫ w, ∫ y, f' w y ∂ν ∂μ := by
  obtain ⟨i1, i2, i3⟩ := incident_inner (ν := ν) mf hf
  obtain ⟨j1, j2, j3⟩ := incident_inner (ν := ν) mf' hf'
  have i4 : Integrable (fun w => ∫ y, f w y ∂ν) μ := incident_int i2 i3
  have j4 : Integrable (fun w => ∫ y, f' w y ∂ν) μ := incident_int j2 j3
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (i4.const_mul _) (j4.const_mul _)]
  refine integral_mono_of_nonneg (ae_of_all _ fun w => integral_nonneg fun y => (h w y).1)
    ((i4.const_mul _).add (j4.const_mul _)) (ae_of_all _ fun w => ?_)
  beta_reduce
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((i1 w).const_mul _) ((j1 w).const_mul _)]
  exact integral_mono_of_nonneg (ae_of_all _ fun y => (h w y).1)
    (((i1 w).const_mul _).add ((j1 w).const_mul _)) (ae_of_all _ fun y => (h w y).2)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]

/-- The average of the amplitude on the small responses, §60.4 [ss:well:4]. `T`, `R` are the
amplitude and the response with literal pins, `T'`, `R'` those of the law; `K` and `C` are the
exceptional sets of the pin maps and of the bound of the inverse. -/
private theorem incident_average {T T' R R' : (X × Θ) × ℝ → ℝ} (hT : Measurable T)
    (hT' : Measurable T') (hR : Measurable R) (hR' : Measurable R')
    (h01 : ∀ p, 0 ≤ T p ∧ T p ≤ 1) (h01' : ∀ p, 0 ≤ T' p ∧ T' p ≤ 1) {K : Set (X × Θ)}
    {C : Set ((X × Θ) × ℝ)} (hC : MeasurableSet C) {b η δ Q : ℝ} (hb : 0 ≤ b) (hη : 0 ≤ η)
    (hη' : 6 * η ≤ 1) (hK : (μ.prod ρ) K ≤ ENNReal.ofReal b)
    (hCb : ∀ θ y, μ {w | ((w, θ), y) ∈ C} ≤ ENNReal.ofReal b)
    (h1 : ∀ y, |y| ≤ δ → ∫ w, ∫ θ, (if R ((w, θ), y) ≤ 2 * Q then T ((w, θ), y) else 0) ∂ρ ∂μ ≤
      η * ∫ w, ∫ θ, T ((w, θ), y) ∂ρ ∂μ + 3 * b)
    (h2 : ∀ v, ∫ y in {y | δ < |y| ∧ R (v, y) ≤ 2 * Q}, T (v, y) ∂ν ≤ η * ∫ y, T (v, y) ∂ν)
    (h3 : ∀ v y, v ∉ K → (v, y) ∉ C → |T' (v, y) - T (v, y)| ≤ b ∧
      (R' (v, y) ≤ Q → R (v, y) ≤ 2 * Q)) :
    ∫ v, ∫ y, (if R' (v, y) ≤ Q then T' (v, y) else 0) ∂ν ∂μ.prod ρ ≤
      2 * η * ∫ v, ∫ y, T' (v, y) ∂ν ∂μ.prod ρ + 7 * b := by
  classical
  set π := (μ.prod ρ).prod ν with hPi
  set K₁ := toMeasurable (μ.prod ρ) K with hK₁
  have mK : MeasurableSet K₁ := measurableSet_toMeasurable _ _
  have hK' : (μ.prod ρ) K₁ ≤ ENNReal.ofReal b := by rwa [hK₁, measure_toMeasurable]
  -- the indicators of the exceptional sets
  set k : (X × Θ) × ℝ → ℝ := (Prod.fst ⁻¹' K₁).indicator 1 with hk
  set c : (X × Θ) × ℝ → ℝ := C.indicator 1 with hc
  have mk' : MeasurableSet (Prod.fst ⁻¹' K₁ : Set ((X × Θ) × ℝ)) := measurable_fst mK
  have ind01 : ∀ (S : Set ((X × Θ) × ℝ)) p, 0 ≤ S.indicator (1 : (X × Θ) × ℝ → ℝ) p ∧
      S.indicator (1 : (X × Θ) × ℝ → ℝ) p ≤ 1 := fun S p => by
    by_cases h : p ∈ S <;> simp [h]
  have ik : Integrable k π := incident_int (measurable_one.indicator mk') (ind01 _)
  have ic : Integrable c π := incident_int (measurable_one.indicator hC) (ind01 _)
  have iT : Integrable T π := incident_int hT h01
  have iT' : Integrable T' π := incident_int hT' h01'
  have Ik : ∫ p, k p ∂π ≤ b := by
    rw [hk, integral_indicator_one mk']
    refine ENNReal.toReal_le_of_le_ofReal hb ?_
    rw [hPi, (measurePreserving_fst (μ := μ.prod ρ) (ν := ν)).measure_preimage mK.nullMeasurableSet]
    exact hK'
  have Ic : ∫ p, c p ∂π ≤ b := by
    rw [hc, integral_indicator_one hC]
    refine ENNReal.toReal_le_of_le_ofReal hb ?_
    rw [hPi, Measure.prod_apply_symm hC]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal b) fun y => ?_).trans (by simp)
    rw [Measure.prod_apply_symm (measurable_prodMk_right hC)]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal b) fun θ => ?_).trans (by simp)
    exact hCb θ y
  -- the amplitude on the small responses
  set S : (X × Θ) × ℝ → ℝ := fun p => if R p ≤ 2 * Q then T p else 0 with hS
  set S₁ : (X × Θ) × ℝ → ℝ := fun p => if |p.2| ≤ δ ∧ R p ≤ 2 * Q then T p else 0 with hS₁
  set S₂ : (X × Θ) × ℝ → ℝ := fun p => if δ < |p.2| ∧ R p ≤ 2 * Q then T p else 0 with hS₂
  set S' : (X × Θ) × ℝ → ℝ := fun p => if R' p ≤ Q then T' p else 0 with hS'
  have sR : MeasurableSet {p | R p ≤ 2 * Q} := measurableSet_le hR measurable_const
  have sR' : MeasurableSet {p | R' p ≤ Q} := measurableSet_le hR' measurable_const
  have sy : MeasurableSet {p : (X × Θ) × ℝ | |p.2| ≤ δ} :=
    measurableSet_le measurable_snd.norm measurable_const
  have sy' : MeasurableSet {p : (X × Θ) × ℝ | δ < |p.2|} :=
    measurableSet_lt measurable_const measurable_snd.norm
  have iS : Integrable S π := incident_int (Measurable.ite sR hT measurable_const)
    fun p => incident_ite _ (h01 p)
  have iS₁ : Integrable S₁ π := incident_int (Measurable.ite (sy.inter sR) hT measurable_const)
    fun p => incident_ite _ (h01 p)
  have iS₂ : Integrable S₂ π := incident_int (Measurable.ite (sy'.inter sR) hT measurable_const)
    fun p => incident_ite _ (h01 p)
  have iS' : Integrable S' π := incident_int (Measurable.ite sR' hT' measurable_const)
    fun p => incident_ite _ (h01' p)
  have J₂ : ∫ p, S₂ p ∂π ≤ η * ∫ p, T p ∂π := by
    rw [hPi, integral_prod _ iS₂, integral_prod _ iT, ← integral_const_mul]
    refine integral_mono iS₂.integral_prod_left (iT.integral_prod_left.const_mul η) fun v => ?_
    refine le_trans (le_of_eq ?_) (h2 v)
    have hm : MeasurableSet {y | δ < |y| ∧ R (v, y) ≤ 2 * Q} :=
      measurable_prodMk_left (sy'.inter sR)
    rw [← integral_indicator hm]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hS₂, Set.indicator_apply, Set.mem_ofPred_eq]
  have J₁ : ∫ p, S₁ p ∂π ≤ η * ∫ p, T p ∂π + 3 * b := by
    have e : η * ∫ p, T p ∂π + 3 * b = ∫ y, (η * ∫ v, T (v, y) ∂μ.prod ρ + 3 * b) ∂ν := by
      rw [hPi, integral_prod_symm _ iT, integral_add (iT.integral_prod_right.const_mul η)
        (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [e, hPi, integral_prod_symm _ iS₁]
    refine integral_mono iS₁.integral_prod_right
      ((iT.integral_prod_right.const_mul η).add (integrable_const _)) fun y => ?_
    have h0 : 0 ≤ ∫ v, T (v, y) ∂μ.prod ρ := integral_nonneg fun v => (h01 _).1
    beta_reduce
    by_cases hy : |y| ≤ δ
    · have j1 : Integrable (fun v => if R (v, y) ≤ 2 * Q then T (v, y) else 0) (μ.prod ρ) :=
        incident_int (Measurable.ite (measurable_prodMk_right sR) (hT.comp measurable_prodMk_right)
          measurable_const) fun v => incident_ite _ (h01 _)
      have j2 : Integrable (fun v => T (v, y)) (μ.prod ρ) :=
        incident_int (hT.comp measurable_prodMk_right) fun v => h01 _
      simp only [hS₁, hy, true_and]
      rw [integral_prod _ j1, integral_prod _ j2]
      exact h1 y hy
    · simp only [hS₁, hy, false_and, ite_false, integral_zero]
      positivity
  have hsum : ∫ p, S p ∂π = ∫ p, S₁ p ∂π + ∫ p, S₂ p ∂π := by
    rw [← integral_add iS₁ iS₂]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hS, hS₁, hS₂]
    by_cases h : |p.2| ≤ δ
    · simp [h, not_lt.2 h]
    · simp [h, not_le.1 h]
  have hk0 : ∀ p, 0 ≤ k p := fun p => (ind01 _ p).1
  have hc0 : ∀ p, 0 ≤ c p := fun p => (ind01 _ p).1
  have ind1 : ∀ p : (X × Θ) × ℝ, p.1 ∈ K₁ ∨ p ∈ C → 1 ≤ k p + c p := by
    intro p hp
    rcases hp with hp | hp
    · have : k p = 1 := Set.indicator_of_mem (s := (Prod.fst ⁻¹' K₁ : Set ((X × Θ) × ℝ))) hp _
      linarith [hc0 p]
    · have : c p = 1 := Set.indicator_of_mem hp _
      linarith [hk0 p]
  have hgood : ∀ p : (X × Θ) × ℝ, ¬ (p.1 ∈ K₁ ∨ p ∈ C) → |T' p - T p| ≤ b ∧
      (R' p ≤ Q → R p ≤ 2 * Q) := fun p hp =>
    h3 p.1 p.2 (fun h => hp (Or.inl (subset_toMeasurable _ _ h))) fun h => hp (Or.inr h)
  -- a comparison outside the exceptional sets
  have cmp : ∀ {f f' : (X × Θ) × ℝ → ℝ}, Integrable f π → Integrable f' π →
      (∀ p, f p ≤ f' p + b + k p + c p) → ∫ p, f p ∂π ≤ ∫ p, f' p ∂π + 3 * b := by
    intro f f' hf hf' h
    have i1 : Integrable (fun p => f' p + b) π := hf'.add (integrable_const b)
    have i2 : Integrable (fun p => f' p + b + k p) π := i1.add ik
    have e := integral_mono hf (i2.add ic) h
    simp only [Pi.add_apply] at e
    rw [integral_add i2 ic, integral_add i1 ik, integral_add hf' (integrable_const b),
      integral_const, probReal_univ, one_smul] at e
    linarith
  have M₁ : ∫ p, S' p ∂π ≤ ∫ p, S p ∂π + 3 * b := by
    refine cmp iS' iS fun p => ?_
    have s0 := incident_ite (R p ≤ 2 * Q) (h01 p)
    have s1 := incident_ite (R' p ≤ Q) (h01' p)
    by_cases hp : p.1 ∈ K₁ ∨ p ∈ C
    · linarith [ind1 p hp, s0.1, s1.2]
    · obtain ⟨g1, g2⟩ := hgood p hp
      by_cases hq : R' p ≤ Q
      · have a1 : S' p = T' p := ite_eq_left hq
        have a2 : S p = T p := ite_eq_left (g2 hq)
        rw [a1, a2]
        linarith [(abs_le.1 g1).2, hk0 p, hc0 p]
      · have a1 : S' p = 0 := ite_eq_right hq
        rw [a1]
        linarith [s0.1, hk0 p, hc0 p]
  have M₂ : ∫ p, T p ∂π ≤ ∫ p, T' p ∂π + 3 * b := by
    refine cmp iT iT' fun p => ?_
    by_cases hp : p.1 ∈ K₁ ∨ p ∈ C
    · linarith [ind1 p hp, (h01 p).2, (h01' p).1]
    · linarith [hk0 p, hc0 p, (abs_le.1 (hgood p hp).1).1]
  have f1 : ∫ v, ∫ y, (if R' (v, y) ≤ Q then T' (v, y) else 0) ∂ν ∂μ.prod ρ = ∫ p, S' p ∂π :=
    (integral_prod _ iS').symm
  have f2 : ∫ v, ∫ y, T' (v, y) ∂ν ∂μ.prod ρ = ∫ p, T' p ∂π := (integral_prod _ iT').symm
  rw [f1, f2]
  have f4 : η * ∫ p, T p ∂π ≤ η * (∫ p, T' p ∂π + 3 * b) := mul_le_mul_of_nonneg_left M₂ hη
  have f5 : 6 * η * b ≤ 1 * b := mul_le_mul_of_nonneg_right hη' hb
  linarith

end Average

/-- (47.2) [eq:P52] for the shifts of any number of closed pieces, also of scale zero. -/
private theorem incident_partial {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A b σ : ℝ} {k : ℕ}
    (hb : 0 ≤ b) (hσ : 0 < σ) (hA : 4 * σ ≤ A) (hk : k * b ≤ σ) :
    ∃ R, IsCentralShift 3 A σ R (partialShift χ A b k) := by
  rcases hb.lt_or_eq with hb | rfl
  · exact ⟨_, partialShift_isCentralShift hχ hb hσ hA hk⟩
  have hA0 : 0 < A := by linarith
  have hdirac : partialShift χ A 0 k = Measure.dirac 0 := by
    have h1 : χ (0 / A) = 1 := hχ.2.2.2.1 _ (by norm_num)
    have h2 : shiftLaw χ A (0 : ℝ).toNNReal = Measure.dirac 0 := by
      rw [shiftLaw, Real.toNNReal_zero, ProbabilityTheory.cauchyMeasure_zero_scale,
        dirac_withDensity, h1]
      simp
    have h3 : Measure.pi (fun _ : Fin k => Measure.dirac (0 : ℝ)) = Measure.dirac 0 := by
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
      by_cases h : ∀ i, (0 : ℝ) ∈ s i
      · rw [Set.indicator_of_mem fun i _ => h i, Finset.prod_eq_one fun i _ => ?_]
        · simp
        · rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (h i)]
          simp
      · obtain ⟨i, hi⟩ := not_forall.1 h
        rw [Set.indicator_of_notMem fun h0 : (0 : Fin k → ℝ) ∈ Set.univ.pi s =>
          hi (h0 i (Set.mem_univ i))]
        refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
        rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi]
    have h4 : Measurable fun y : Fin k → ℝ => ∑ i, y i := by fun_prop
    rw [partialShift, h2, h3, Measure.map_dirac' h4]
    simp
  have hlog : 0 ≤ Real.log (A / σ) := Real.log_nonneg (by rw [le_div_iff₀ hσ]; linarith)
  rw [hdirac]
  refine ⟨0, inferInstance, ?_, ?_, fun x hx => ?_, ?_, ?_⟩
  · have h : MeasurableSet {y : ℝ | |y| ≤ 0} := measurableSet_le measurable_norm measurable_const
    rw [ae_dirac_iff h, abs_zero]
  · have h : Measurable fun y : ℝ => -y := measurable_neg
    rw [Measure.map_dirac' h, neg_zero]
  · have h1 : (Measure.dirac (0 : ℝ)).real {y | x < |y|} = 0 := by
      have h : MeasurableSet {y : ℝ | x < |y|} := measurableSet_lt measurable_const measurable_norm
      rw [measureReal_def, Measure.dirac_apply' _ h, Set.indicator_of_notMem (by simp [hx.le]),
        ENNReal.toReal_zero]
    rw [h1]
    have : 0 < σ / x := div_pos hσ hx
    positivity
  · rw [integral_dirac]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · rw [integral_dirac, abs_zero]
    positivity

/-! ### Measurability and the bound of the inverse -/

section Law

open Matrix Chart Incident

variable {b q : ℕ} [NeZero b] [NeZero q] {s : TileScale}
  {Z : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ}
  {g : Fin (b * q) × Fin (b * q) → ℂ}

private theorem incident_localG (x : TileField (b * q)) (y a : ℝ) :
    localG s x y a Z = (response_mat s x y a Z)⁻¹ := by
  rw [localG]
  refine congrArg _ ?_
  ext i j
  by_cases h : i = j
  · subst h
    simp only [response_mat, siteMat, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  · simp [response_mat, siteMat, h]

/-- The matrix of a tile is continuous in the field and the shift. -/
private theorem incident_cont (a : ℝ) :
    Continuous fun u : TileField (b * q) × ℝ => response_mat s u.1 u.2 a Z := by
  refine continuous_matrix fun i j => ?_
  simp only [response_mat, siteMat, Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply,
    Matrix.diagonal_apply]
  split_ifs <;> fun_prop

/-- The entries of the inverse are measurable in the field and the shift. -/
private theorem incident_meas (a : ℝ) (i j : Fin (b * q) × Fin (b * q)) :
    Measurable fun u : TileField (b * q) × ℝ => localG s u.1 u.2 a Z i j := by
  have hc := incident_cont (s := s) (Z := Z) a
  simp only [incident_localG, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact hc.matrix_det.measurable.inv.mul (hc.matrix_adjugate.matrix_elem i j).measurable

private theorem incident_meas_amp (a : ℝ) {α : Type*} [MeasurableSpace α]
    {f : α → TileField (b * q)} (hf : Measurable f) {y : α → ℝ} (hy : Measurable y) :
    Measurable fun u => tileAmp s (f u) (y u) a Z g := by
  unfold tileAmp
  exact ((Finset.measurable_fun_sum _ fun j _ =>
    ((incident_meas a _ j).comp (hf.prodMk hy)).mul_const _).norm.pow_const 2).const_mul _

private theorem incident_meas_resp (a : ℝ) {α : Type*} [MeasurableSpace α]
    {f : α → TileField (b * q)} (hf : Measurable f) {y : α → ℝ} (hy : Measurable y) :
    Measurable fun u => ‖localG s (f u) (y u) a Z (tileCtr b q) (tileCtr b q)‖ :=
  ((incident_meas a _ _).comp (hf.prodMk hy)).norm

private theorem incident_amp_mem (h : IsExterior s Z g) (x : TileField (b * q)) (y : ℝ) {a : ℝ}
    (ha : 0 ≤ a) : 0 ≤ tileAmp s x y a Z g ∧ tileAmp s x y a Z g ≤ 1 :=
  ⟨mul_nonneg (by linarith) (sq_nonneg _), (localG_passive h x y ha).1⟩

open Classical in
/-- The fields and shifts with an invertible matrix whose inverse on the core is at most `L`. -/
private theorem incident_meas_cap (a L : ℝ) :
    MeasurableSet {u : TileField (b * q) × ℝ | IsUnit (localG s u.1 u.2 a Z).det ∧
      OpLe (coreInv s (localG s u.1 u.2 a Z)) L} := by
  have hu : MeasurableSet {u : TileField (b * q) × ℝ | IsUnit (localG s u.1 u.2 a Z).det} := by
    simp only [incident_localG, isUnit_nonsing_inv_det_iff]
    simp only [isUnit_iff_ne_zero]
    exact (measurableSet_eq_fun (incident_cont (s := s) (Z := Z) a).matrix_det.measurable
      measurable_const).compl
  refine hu.inter (?_ : MeasurableSet {u : TileField (b * q) × ℝ |
    OpLe (coreInv s (localG s u.1 u.2 a Z)) L})
  have hm : Measurable fun (u : TileField (b * q) × ℝ) (i j : tileSquare b q s.rc) =>
      localG s u.1 u.2 a Z i.val j.val :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => incident_meas a _ _
  have hc : IsClosed {f : tileSquare b q s.rc → tileSquare b q s.rc → ℂ |
      OpLe (Matrix.of f) L} := by
    simp only [OpLe, Set.ofPred_forall]
    refine isClosed_iInter fun u => isClosed_le ?_ continuous_const
    have hmul : Continuous fun f : tileSquare b q s.rc → tileSquare b q s.rc → ℂ =>
        Matrix.of f *ᵥ u := Continuous.matrix_mulVec continuous_id continuous_const
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp hmul).norm).pow 2)
  exact hm hc.measurableSet

/-- The core has at most `(2 r + 1)²` sites. -/
private theorem incident_card (r : ℕ) [Fintype (tileSquare b q r)] :
    (Fintype.card (tileSquare b q r) : ℝ) ≤ (2 * r + 1 : ℝ) ^ 2 := by
  let I : Finset ℤ := Finset.Icc (-(r : ℤ)) r
  have hI : I.card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  have h : Fintype.card (tileSquare b q r) ≤ (I ×ˢ I).card := by
    refine Finset.card_le_card_of_injOn
      (fun x : tileSquare b q r =>
        ((x.val.1 : ℤ) - (tileCtr b q).1, (x.val.2 : ℤ) - (tileCtr b q).2))
      (fun x _ => ?_) fun x _ y _ hxy => ?_
    · have h1 := abs_le.1 x.property.1
      have h2 := abs_le.1 x.property.2
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, I, Finset.mem_Icc]
      exact ⟨h1, h2⟩
    · simp only [Prod.mk.injEq] at hxy
      refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · have := hxy.1
        omega
      · have := hxy.2
        omega
  rw [Finset.card_product, hI] at h
  calc (Fintype.card (tileSquare b q r) : ℝ) ≤ ((2 * r + 1) * (2 * r + 1) : ℕ) := by
        exact_mod_cast h
    _ = _ := by push_cast; ring

variable {κ acc exc Cn W : ℝ} {p : PinTile b q}

/-- The base law is dominated by the prior law, by the bound of its density. -/
private theorem incident_dom (hp : IsPinLaw s κ acc exc Cn W p) :
    p.base ≤ ENNReal.ofReal (Real.exp (κ ^ (0.85 : ℝ))) • p.skLaw.prod (tileGauss (b * q)) := by
  rw [PinTile.base, ← withDensity_const]
  exact withDensity_mono (ae_of_all _ hp.base_le)

open Classical in
/-- At fixed shifts the matrix of the tile is singular, or its inverse on the core exceeds `v⁻¹`,
with small probability under the base law. -/
private theorem incident_cap (h : IsExterior s Z g) (hp : IsPinLaw s κ acc exc Cn W p)
    (sh : TileField (b * q)) (y : ℝ) {a v t : ℝ} (ha : 0 ≤ a) (hv : 0 < v)
    (ht : Real.exp (κ ^ (0.85 : ℝ)) * (6 * v * Real.sqrt s.M *
      (Fintype.card (tileSquare b q s.rc) : ℝ) ^ (3 / 2 : ℝ)) ≤ t) :
    p.base {w | ¬ (IsUnit (localG s (w.2 + sh) y a Z).det ∧
      OpLe (coreInv s (localG s (w.2 + sh) y a Z)) v⁻¹)} ≤ ENNReal.ofReal t := by
  have := hp.prior
  have hM := hp.tile.M_pos
  have : IsProbabilityMeasure (tileGauss (b * q)) := by
    unfold tileGauss
    infer_instance
  set S : Set (TileField (b * q)) := {x | ¬ (IsUnit (localG s (x + sh) y a Z).det ∧
      OpLe (coreInv s (localG s (x + sh) y a Z)) v⁻¹)} with hS
  have hSm : MeasurableSet S := by
    have hm : Measurable fun x : TileField (b * q) => (x + sh, y) :=
      (measurable_id.add_const _).prodMk measurable_const
    exact (hm (incident_meas_cap (s := s) (Z := Z) a v⁻¹)).compl
  have h1 : tileGauss (b * q) {x | ¬ IsUnit (localG s (x + sh) y a Z).det} = 0 := by
    have h := Anderson2D.finite_ae_isUnit_det (response_mat s sh y a Z)
      (inv_ne_zero (Real.sqrt_pos.2 hM).ne')
    rw [ae_iff] at h
    refine measure_mono_null ?_ h
    intro x hx hu
    refine hx ?_
    rw [incident_localG, isUnit_nonsing_inv_det_iff]
    convert hu using 2
    ext i j
    simp only [response_mat, siteMat, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
      Matrix.diagonal_apply, Pi.add_apply]
    split_ifs <;> push_cast <;> ring
  have h2 : tileGauss (b * q) S ≤ ENNReal.ofReal (6 * v * Real.sqrt s.M *
      (Fintype.card (tileSquare b q s.rc) : ℝ) ^ (3 / 2 : ℝ)) := by
    refine (measure_mono (t := {x | ¬ IsUnit (localG s (x + sh) y a Z).det} ∪
      {x | ¬ OpLe (coreInv s (localG s (x + sh) y a Z)) v⁻¹}) fun x hx => not_and_or.1 hx).trans ?_
    refine (measure_union_le _ _).trans ?_
    rw [h1, zero_add]
    exact localG_core_norm h hM (by constructor <;> simp) sh y ha hv
  refine (incident_dom hp _).trans ?_
  rw [smul_apply, smul_eq_mul]
  have h3 : (p.skLaw.prod (tileGauss (b * q))) {w | w.2 ∈ S} = tileGauss (b * q) S :=
    measurePreserving_snd.measure_preimage hSm.nullMeasurableSet
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal ht)
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h3.trans_le h2) zero_le

/-! ### From literal pins to the law of the tile -/

/-- Amplitudes at most one with close transmissions are close. -/
private theorem incident_amp {a x x' r : ℝ} {S S' : ℂ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hx : x = 4 * a * ‖S‖ ^ 2) (hx' : x' = 4 * a * ‖S'‖ ^ 2) (h1 : x ≤ 1) (h1' : x' ≤ 1)
    (hr : 0 ≤ r) (h : 2 * Real.sqrt a * ‖S' - S‖ ≤ 4 * Real.sqrt a * r) : |x' - x| ≤ 8 * r := by
  have hs1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.2 ha1
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  set p := 2 * Real.sqrt a * ‖S‖ with hp
  set p' := 2 * Real.sqrt a * ‖S'‖ with hp'
  have e : x = p ^ 2 := by rw [hx, hp, mul_pow, mul_pow, hsq]; ring
  have e' : x' = p' ^ 2 := by rw [hx', hp', mul_pow, mul_pow, hsq]; ring
  have p0 : 0 ≤ p := by positivity
  have p0' : 0 ≤ p' := by positivity
  have p1 : p ≤ 1 := by rw [e] at h1; nlinarith
  have p1' : p' ≤ 1 := by rw [e'] at h1'; nlinarith
  have hd : |p' - p| ≤ 4 * r := by
    have h2 : |‖S'‖ - ‖S‖| ≤ ‖S' - S‖ := abs_norm_sub_norm_le _ _
    have h3 : p' - p = 2 * Real.sqrt a * (‖S'‖ - ‖S‖) := by rw [hp, hp']; ring
    rw [h3, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt a)]
    calc 2 * Real.sqrt a * |‖S'‖ - ‖S‖| ≤ 2 * Real.sqrt a * ‖S' - S‖ := by gcongr
      _ ≤ 4 * Real.sqrt a * r := h
      _ ≤ 4 * 1 * r := by gcongr
      _ = _ := by ring
  have hf : x' - x = (p' - p) * (p' + p) := by rw [e, e']; ring
  rw [hf, abs_mul, abs_of_nonneg (by positivity : 0 ≤ p' + p)]
  calc |p' - p| * (p' + p) ≤ 4 * r * 2 := by gcongr; linarith
    _ = _ := by ring

open Classical in
/-- The small responses for the pin maps, from those for literal pins at small old shifts and from
the bound at large old shifts, §60.4 [ss:well:4]: `β` is the size of the exceptional sets, `v⁻¹` the
bound of the inverse on the core and `Q ≥ 1` the threshold of the response. -/
private theorem incident_transfer (h : IsExterior s Z g) (hp : IsPinLaw s κ acc exc Cn W p)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {a β η v Q : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hβ : 0 ≤ β) (hη : 0 ≤ η) (hη' : 6 * η ≤ 1) (hv : 0 < v) (hQ : 1 ≤ Q) (hacc : 0 ≤ acc)
    (hexc : exc ≤ β) (hcap : Real.exp (κ ^ (0.85 : ℝ)) * (6 * v * Real.sqrt s.M *
      (Fintype.card (tileSquare b q s.rc) : ℝ) ^ (3 / 2 : ℝ)) ≤ β)
    (hv1 : v⁻¹ * acc < 1 / 2) (hv2 : 2 * v⁻¹ ^ 2 * acc ≤ 1)
    (hv3 : 8 * (v⁻¹ ^ (3 / 2 : ℝ) * acc) ≤ β)
    (h1 : ∀ y, |y| ≤ p.amp → ∫ w, ∫ t,
      (if ‖localG s (pinField p.pos s.M (fun j => p.amp * t j) w.2) y a Z (tileCtr b q)
          (tileCtr b q)‖ ≤ 2 * Q then
        tileAmp s (pinField p.pos s.M (fun j => p.amp * t j) w.2) y a Z g else 0)
          ∂cubeLaw p.J ∂p.base ≤
      η * ∫ w, ∫ t, tileAmp s (pinField p.pos s.M (fun j => p.amp * t j) w.2) y a Z g
        ∂cubeLaw p.J ∂p.base + 3 * β)
    (h2 : ∀ x : TileField (b * q), ∫ y in {y | p.amp < |y| ∧
      ‖localG s x y a Z (tileCtr b q) (tileCtr b q)‖ ≤ 2 * Q}, tileAmp s x y a Z g ∂ν ≤
        η * ∫ y, tileAmp s x y a Z g ∂ν) :
    ∫ u, ∫ y, (if ‖localG s (p.pinMap (fun j => p.amp * u.2 j) u.1) y a Z (tileCtr b q)
        (tileCtr b q)‖ ≤ Q then tileAmp s (p.pinMap (fun j => p.amp * u.2 j) u.1) y a Z g else 0)
          ∂ν ∂p.base.prod (cubeLaw p.J) ≤
      2 * η * ∫ u, ∫ y, tileAmp s (p.pinMap (fun j => p.amp * u.2 j) u.1) y a Z g
        ∂ν ∂p.base.prod (cubeLaw p.J) + 7 * β := by
  have hbase : IsProbabilityMeasure p.base := ⟨hp.base_mass⟩
  have hM := hp.tile.M_pos
  let X : (p.Sk × TileField (b * q)) × (p.J → ℝ) → TileField (b * q) := fun u =>
    pinField p.pos s.M (fun j => p.amp * u.2 j) u.1.2
  let X' : (p.Sk × TileField (b * q)) × (p.J → ℝ) → TileField (b * q) := fun u =>
    p.pinMap (fun j => p.amp * u.2 j) u.1
  have mX : Measurable X := by
    refine Measurable.add (measurable_snd.comp measurable_fst) (Measurable.of_eval fun i => ?_)
    simp only [Finset.sum_apply, Pi.single_apply]
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    split_ifs <;> fun_prop
  have mX' : Measurable X' := by
    refine hp.meas_pin.comp (Measurable.prodMk ?_ measurable_fst)
    exact Measurable.of_eval fun j => ((measurable_pi_apply j).comp measurable_snd).const_mul _
  have m1 : Measurable fun u : ((p.Sk × TileField (b * q)) × (p.J → ℝ)) × ℝ => X u.1 :=
    mX.comp measurable_fst
  have m1' : Measurable fun u : ((p.Sk × TileField (b * q)) × (p.J → ℝ)) × ℝ => X' u.1 :=
    mX'.comp measurable_fst
  let C : Set (((p.Sk × TileField (b * q)) × (p.J → ℝ)) × ℝ) :=
    {u | ¬ (IsUnit (localG s (X u.1) u.2 a Z).det ∧
      OpLe (coreInv s (localG s (X u.1) u.2 a Z)) v⁻¹)}
  have mC : MeasurableSet C :=
    ((m1.prodMk measurable_snd) (incident_meas_cap (s := s) (Z := Z) a v⁻¹)).compl
  have hC : ∀ θ y, p.base {w | ((w, θ), y) ∈ C} ≤ ENNReal.ofReal β := fun θ y =>
    incident_cap h hp (∑ j, Pi.single (p.pos j) (Real.sqrt s.M * (p.amp * θ j))) y ha hv hcap
  refine incident_average
    (T := fun u => tileAmp s (X u.1) u.2 a Z g) (T' := fun u => tileAmp s (X' u.1) u.2 a Z g)
    (R := fun u => ‖localG s (X u.1) u.2 a Z (tileCtr b q) (tileCtr b q)‖)
    (R' := fun u => ‖localG s (X' u.1) u.2 a Z (tileCtr b q) (tileCtr b q)‖)
    (K := {w | ¬ p.PinsOK s acc (fun j => p.amp * w.2 j) w.1}) (C := C) (δ := p.amp)
    (incident_meas_amp a m1 measurable_snd) (incident_meas_amp a m1' measurable_snd)
    (incident_meas_resp a m1 measurable_snd) (incident_meas_resp a m1' measurable_snd)
    (fun u => incident_amp_mem h _ _ ha) (fun u => incident_amp_mem h _ _ ha)
    mC hβ hη hη' (hp.compare.trans (ENNReal.ofReal_le_ofReal hexc)) hC h1 (fun u => h2 (X u))
    fun u y hK hCu => ?_
  · obtain ⟨c1, c2⟩ := not_not.1 hCu
    obtain ⟨p1, p2⟩ := map_response h hM p hp.region_core (hp.pin_off _ u.1) ha hacc (not_not.1 hK)
      (inv_nonneg.2 hv.le) c2 c1 hv1
    constructor
    · refine le_trans ?_ hv3
      refine incident_amp ha ha1 (S := ∑ j, localG s (X u) y a Z (tileCtr b q) j * g j)
        (S' := ∑ j, localG s (X' u) y a Z (tileCtr b q) j * g j) (by rw [tileAmp])
        (by rw [tileAmp]) (incident_amp_mem h _ _ ha).2 (incident_amp_mem h _ _ ha).2
        (by positivity) ?_
      rw [← Finset.sum_sub_distrib]
      simp only [← sub_mul]
      rw [← mul_assoc (4 * Real.sqrt a)]
      exact p2
    · intro hR
      have h3 := norm_sub_norm_le (localG s (X u) y a Z (tileCtr b q) (tileCtr b q))
        (localG s (X' u) y a Z (tileCtr b q) (tileCtr b q))
      rw [norm_sub_rev] at h3
      linarith

open Classical in
/-- The small responses for literal pins at one small old shift: `ideal_response` for the base law,
with the threshold in the form `2 Q` and the three exceptional terms at most `β`. -/
private theorem incident_literal : ∃ C : ℝ, 1 ≤ C ∧ ∀ (b q : ℕ) [NeZero b] [NeZero q]
    (s : TileScale) (Z : Matrix (Fin (b * q) × Fin (b * q)) (Fin (b * q) × Fin (b * q)) ℂ)
    (g : Fin (b * q) × Fin (b * q) → ℂ) (p : PinTile b q) (κ acc exc Cn W a y B η Q H ε v β : ℝ),
    IsExterior s Z g → IsPinLaw s κ acc exc Cn W p → 0 ≤ a → a ≤ p.amp → |y| ≤ p.amp →
    0 < p.amp → 4 ≤ B → 0 ≤ H → 0 < η → η < 1 / 2 → 0 < Q → p.amp * (2 * Q) ≤ 1 / 8 →
    p.amp * (2 * Q) ≤
      (C * Fintype.card p.J * B * (2 + H + Fintype.card p.J * H) / η) ^ (-C) → 0 < v →
    ε ≤ v / 4 → 0 ≤ β → Real.exp (-B) ≤ β →
    Real.exp (κ ^ (0.85 : ℝ)) * (6 * v * Real.sqrt s.M *
      (Fintype.card (tileSquare b q s.rc) : ℝ) ^ (3 / 2 : ℝ)) ≤ β →
    p.base {w | ¬ PinColumn s.M s.E p.pos (tileCtr b q) (tileSquare b q s.rc) H p.amp ε w.2} ≤
      ENNReal.ofReal β →
    ∫ w, ∫ t, (if ‖localG s (pinField p.pos s.M (fun j => p.amp * t j) w.2) y a Z (tileCtr b q)
          (tileCtr b q)‖ ≤ 2 * Q then
        tileAmp s (pinField p.pos s.M (fun j => p.amp * t j) w.2) y a Z g else 0)
          ∂cubeLaw p.J ∂p.base ≤
      η * ∫ w, ∫ t, tileAmp s (pinField p.pos s.M (fun j => p.amp * t j) w.2) y a Z g
        ∂cubeLaw p.J ∂p.base + 3 * β := by
  obtain ⟨C, hC, hid⟩ := ideal_response
  refine ⟨C, hC, ?_⟩
  intro b q _ _ s Z g p κ acc exc Cn W a y B η Q H ε v β hZ hp ha haδ hy hδ hB hH hη0 hη hQ hq8 hq
    hv hε hβ hBβ hcap hcol
  have hJ := hp.pins
  have hbase : IsProbabilityMeasure p.base := ⟨hp.base_mass⟩
  have key := hid b q s Z g p.Sk p.J p.skLaw p.base p.pos (Real.exp (κ ^ (0.85 : ℝ))) p.amp a y
    B H η (p.amp * (2 * Q)) ε v β hZ hp.tile.M_pos hp.pos_inj hp.pos_core hp.prior hbase
    (Real.exp_pos _).le (incident_dom hp) hδ ha haδ hy hB hH hη0 hη (by positivity) hq8 hq hv hε hβ
    hcol
  simp only [mul_le_mul_iff_right₀ hδ] at key
  refine key.trans ?_
  linarith

end Law

/-! ### The rows of exponents -/

section Rows

open Filter Topology

/-- The base density `e^{κ^{0.85}}` and the constants cost less than `e^κ`. -/
private theorem incident_rows_base : ∀ᶠ κ : ℝ in atTop, κ ^ (0.85 : ℝ) + 15 ≤ κ := by
  filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 0.15 by norm_num)).eventually_ge_atTop 2,
    eventually_ge_atTop 30] with κ h1 h2
  have h0 : 0 < κ := by linarith
  have h3 : κ ^ (0.85 : ℝ) * κ ^ (0.15 : ℝ) = κ := by
    rw [← Real.rpow_add h0]
    norm_num
  have h4 : 0 ≤ κ ^ (0.85 : ℝ) := Real.rpow_nonneg h0.le _
  nlinarith

private theorem incident_exp {x K : ℝ} (hK : 0 < K) (h : K ≤ x) : Real.exp (-x) ≤ 1 / K := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hK (by linarith [Real.add_one_le_exp x])

/-- The bound of the inverse on the core at `v = e^{-(2 Λ + D + 3)κ}`, for a core of `N ≤ 289 M`
sites with `log M ≤ Λ κ`. -/
private theorem incident_rows_cap {κ Λ D M N : ℝ} (hκ : κ ^ (0.85 : ℝ) + 15 ≤ κ) (hM : 1 ≤ M)
    (hl : Real.log M ≤ Λ * κ) (hN : 0 ≤ N) (hNM : N ≤ (17 * Real.sqrt M) ^ 2) :
    Real.exp (κ ^ (0.85 : ℝ)) * (6 * Real.exp (-((2 * Λ + D + 3) * κ)) * Real.sqrt M *
      N ^ (3 / 2 : ℝ)) ≤ Real.exp (-((D + 2) * κ)) := by
  have hs : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
  have hs2 : Real.sqrt M ^ 2 = M := Real.sq_sqrt (by linarith)
  have h1 : N ^ (3 / 2 : ℝ) ≤ (17 * Real.sqrt M) ^ 3 := by
    refine (Real.rpow_le_rpow hN hNM (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h2 : M ≤ Real.exp (Λ * κ) := (Real.log_le_iff_le_exp (by linarith)).1 hl
  have h3 : (29478 : ℝ) ≤ Real.exp 15 := by
    have h : Real.exp 15 = Real.exp 1 ^ 15 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [h]
    calc (29478 : ℝ) ≤ 2 ^ 15 := by norm_num
      _ ≤ _ := by gcongr
  calc _ ≤ Real.exp (κ ^ (0.85 : ℝ)) * (6 * Real.exp (-((2 * Λ + D + 3) * κ)) * Real.sqrt M *
        (17 * Real.sqrt M) ^ 3) := by gcongr
    _ = 29478 * Real.exp (κ ^ (0.85 : ℝ)) * Real.exp (-((2 * Λ + D + 3) * κ)) *
        (Real.sqrt M ^ 2) ^ 2 := by ring
    _ ≤ Real.exp 15 * Real.exp (κ ^ (0.85 : ℝ)) * Real.exp (-((2 * Λ + D + 3) * κ)) *
        Real.exp (Λ * κ) ^ 2 := by
        rw [hs2]
        gcongr
    _ = Real.exp (15 + κ ^ (0.85 : ℝ) + -((2 * Λ + D + 3) * κ) + 2 * (Λ * κ)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, two_mul (Λ * κ), Real.exp_add, sq]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- A stretched exponential beats every power. -/
private theorem incident_beat (K r : ℝ) :
    ∀ᶠ κ : ℝ in atTop, K * (κ ^ r * Real.exp (-κ ^ (0.9 : ℝ))) ≤ 1 := by
  have h1 : Tendsto (fun κ : ℝ => (κ ^ (0.9 : ℝ)) ^ (r / 0.9) * Real.exp (-1 * κ ^ (0.9 : ℝ)))
      atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r / 0.9) 1 one_pos).comp
      (tendsto_rpow_atTop (by norm_num))
  have h2 := h1.const_mul K
  rw [mul_zero] at h2
  filter_upwards [h2.eventually_le_const one_pos, eventually_ge_atTop 0] with κ hκ hκ0
  rwa [← Real.rpow_mul hκ0, mul_div_cancel₀ _ (by norm_num), neg_one_mul] at hκ

/-- The strength against the powers: the amplitude `κ^{-W}` of the pins, the cutoff `κ^{-C₀}`, and
the factor of the large old shifts at the threshold `2 κ^{604 + C₀}`. -/
private theorem incident_rows_pow (C₀ W : ℝ) {Cs : ℝ} (hCs : 0 < Cs) (hC₀ : 0 < C₀) :
    ∀ᶠ κ : ℝ in atTop, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Real.exp (-κ ^ (0.9 : ℝ)) →
      12 * σ ≤ κ ^ (-W) ∧ 4 * σ ≤ κ ^ (-C₀) ∧
      Cs * (σ / κ ^ (-W) + σ * κ ^ (-C₀) * (2 * κ ^ (604 + C₀)) ^ 2 +
        (κ ^ (-W)) ^ 2 * (2 * κ ^ (604 + C₀)) ^ 2 * (σ / κ ^ (-W))) ≤ κ ^ (-604 : ℝ) := by
  set V := |W| + 1208 + 2 * C₀ with hV
  filter_upwards [incident_beat 12 W, incident_beat 4 C₀, incident_beat (9 * Cs) (V + 604),
    eventually_ge_atTop 1] with κ h1 h2 h3 hκ σ hσ hσ'
  have h0 : 0 < κ := by linarith
  have hp : ∀ r : ℝ, 0 < κ ^ r := fun r => Real.rpow_pos_of_pos h0 r
  have key : ∀ {K r : ℝ}, 0 ≤ K → K * (κ ^ r * Real.exp (-κ ^ (0.9 : ℝ))) ≤ 1 →
      K * σ ≤ κ ^ (-r) := fun {K r} hK h => by
    rw [Real.rpow_neg h0.le, ← one_div, le_div_iff₀ (hp r)]
    refine le_trans ?_ h
    calc K * σ * κ ^ r ≤ K * Real.exp (-κ ^ (0.9 : ℝ)) * κ ^ r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ' hK) (hp r).le
      _ = _ := by ring
  refine ⟨key (by norm_num) h1, key (by norm_num) h2, ?_⟩
  have hV0 : ∀ {r : ℝ}, r ≤ V → κ ^ r ≤ κ ^ V := fun h => Real.rpow_le_rpow_of_exponent_le hκ h
  have e1 : σ / κ ^ (-W) = σ * κ ^ W := by rw [Real.rpow_neg h0.le, div_inv_eq_mul]
  have e2 : κ ^ (-C₀) * (κ ^ (604 + C₀)) ^ 2 = κ ^ (1208 + C₀) := by
    rw [← Real.rpow_mul_natCast h0.le, ← Real.rpow_add h0]
    congr 1
    push_cast
    ring
  have e3 : (κ ^ (-W)) ^ 2 * (κ ^ (604 + C₀)) ^ 2 * κ ^ W = κ ^ (1208 + 2 * C₀ - W) := by
    rw [← Real.rpow_mul_natCast h0.le, ← Real.rpow_mul_natCast h0.le, ← Real.rpow_add h0,
      ← Real.rpow_add h0]
    congr 1
    push_cast
    ring
  have b1 : κ ^ W ≤ κ ^ V := hV0 (by linarith [le_abs_self W])
  have b2 : κ ^ (1208 + C₀) ≤ κ ^ V := hV0 (by linarith [abs_nonneg W])
  have b3 : κ ^ (1208 + 2 * C₀ - W) ≤ κ ^ V := hV0 (by linarith [neg_abs_le W])
  have h4 := key (by positivity) h3
  have e4 : κ ^ (-(V + 604)) * κ ^ V = κ ^ (-604 : ℝ) := by
    rw [← Real.rpow_add h0]
    congr 1
    ring
  calc _ = Cs * σ * (κ ^ W + 4 * (κ ^ (-C₀) * (κ ^ (604 + C₀)) ^ 2) +
        4 * ((κ ^ (-W)) ^ 2 * (κ ^ (604 + C₀)) ^ 2 * κ ^ W)) := by
        rw [e1]
        ring
    _ ≤ Cs * σ * (κ ^ V + 4 * κ ^ V + 4 * κ ^ V) := by
        rw [e2, e3]
        gcongr
    _ = 9 * Cs * σ * κ ^ V := by ring
    _ ≤ κ ^ (-(V + 604)) * κ ^ V := mul_le_mul_of_nonneg_right h4 (hp V).le
    _ = _ := e4

/-- The threshold of the small responses against the power of `ideal_response`, for the exponent
`W ≥ C₀ + 605 + C (606 + 2 Cn⁺ + C'⁺)`. -/
private theorem incident_rows_scalar {C : ℝ} (hC : 1 ≤ C) {D C₀ Cn C' W : ℝ} (hD : 0 < D)
    (hW : C₀ + 605 + C * (606 + 2 * max Cn 0 + max C' 0) ≤ W) : ∀ᶠ κ : ℝ in atTop,
    κ ^ (-W) * (2 * κ ^ (604 + C₀)) ≤ 1 / 8 ∧ ∀ n : ℝ, 1 ≤ n → n ≤ κ ^ Cn →
      κ ^ (-W) * (2 * κ ^ (604 + C₀)) ≤
        (C * n * ((D + 2) * κ) * (2 + κ ^ C' + n * κ ^ C') / κ ^ (-604 : ℝ)) ^ (-C) := by
  filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop (4 * C * (D + 2))] with κ hκ hκ'
  have h0 : 0 < κ := by linarith
  have h1 : 1 ≤ κ := by linarith
  have hp : ∀ r : ℝ, 0 < κ ^ r := fun r => Real.rpow_pos_of_pos h0 r
  set G := max Cn 0 with hG
  set F := max C' 0 with hF
  have hG0 : 0 ≤ G := le_max_right _ _
  have hF0 : 0 ≤ F := le_max_right _ _
  set Y := 606 + 2 * G + F with hY
  have hY0 : 0 ≤ C * Y := by positivity
  have a1 : κ ^ (-W) * (2 * κ ^ (604 + C₀)) ≤ 2 * κ ^ (-1 : ℝ) * κ ^ (-(C * Y)) := by
    calc _ = 2 * κ ^ (604 + C₀ - W) := by
          rw [sub_eq_add_neg (604 + C₀), Real.rpow_add h0 (604 + C₀) (-W)]
          ring
      _ ≤ 2 * κ ^ (-1 + -(C * Y)) := by
          gcongr
          linarith
      _ = _ := by rw [Real.rpow_add h0, mul_assoc]
  have a2 : 2 * κ ^ (-1 : ℝ) ≤ 1 / 8 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ h0 (by norm_num)]
    linarith
  have a3 : κ ^ (-(C * Y)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  constructor
  · calc _ ≤ _ := a1
      _ ≤ 1 / 8 * 1 := by gcongr
      _ = _ := mul_one _
  · intro n hn hn'
    have hn0 : 0 < n := by linarith
    have c1 : n ≤ κ ^ G := hn'.trans (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _))
    have c2 : κ ^ C' ≤ κ ^ F := Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)
    have c3 : 1 ≤ κ ^ G := Real.one_le_rpow h1 hG0
    have c4 : 1 ≤ κ ^ F := Real.one_le_rpow h1 hF0
    have hX : 0 < C * n * ((D + 2) * κ) * (2 + κ ^ C' + n * κ ^ C') / κ ^ (-604 : ℝ) := by
      have := hp C'
      have := hp (-604)
      positivity
    have c5 : 2 + κ ^ C' + n * κ ^ C' ≤ 4 * (κ ^ G * κ ^ F) := by
      have d1 : n * κ ^ C' ≤ κ ^ G * κ ^ F := mul_le_mul c1 c2 (hp _).le (by positivity)
      have d2 : κ ^ F ≤ κ ^ G * κ ^ F := le_mul_of_one_le_left (hp _).le c3
      linarith
    have c6 : C * n * ((D + 2) * κ) * (2 + κ ^ C' + n * κ ^ C') / κ ^ (-604 : ℝ) ≤ κ ^ Y := by
      have d3 : (κ ^ (-604 : ℝ))⁻¹ = κ ^ (604 : ℝ) := by rw [Real.rpow_neg h0.le, inv_inv]
      calc _ ≤ C * κ ^ G * ((D + 2) * κ) * (4 * (κ ^ G * κ ^ F)) / κ ^ (-604 : ℝ) := by
            have := hp (-604)
            have := hp C'
            gcongr
        _ = 4 * C * (D + 2) * (κ * (κ ^ G * (κ ^ G * κ ^ F)) * κ ^ (604 : ℝ)) := by
            rw [div_eq_mul_inv, d3]
            ring
        _ ≤ κ * (κ * (κ ^ G * (κ ^ G * κ ^ F)) * κ ^ (604 : ℝ)) := by
            gcongr
        _ = κ ^ (1 : ℝ) * (κ ^ (1 : ℝ) * (κ ^ G * (κ ^ G * κ ^ F)) * κ ^ (604 : ℝ)) := by
            rw [Real.rpow_one]
        _ = κ ^ Y := by
            rw [← Real.rpow_add h0, ← Real.rpow_add h0, ← Real.rpow_add h0, ← Real.rpow_add h0,
              ← Real.rpow_add h0]
            congr 1
            ring
    calc _ ≤ _ := a1
      _ ≤ 1 * κ ^ (-(C * Y)) := by
          gcongr
          linarith
      _ = (κ ^ Y) ^ (-C) := by
          rw [one_mul, ← Real.rpow_mul h0.le]
          congr 1
          ring
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hX c6 (by linarith)

end Rows

/-! ### The law of the tile -/

section Present

variable {b q : ℕ} [NeZero b] [NeZero q] {s : TileScale} {κ acc exc Cn W : ℝ} {p : PinTile b q}

/-- An average over the law on presence is an average over the base law and the cube. -/
private theorem incident_image (hp : IsPinLaw s κ acc exc Cn W p) {ν : Measure ℝ} [SFinite ν]
    {F : TileField (b * q) → ℝ → ℝ} (mF : Measurable (Function.uncurry F)) :
    ∫ w, ∫ y, F w.2 y ∂ν ∂p.toTile.present =
      ∫ u, ∫ y, F (p.pinMap (fun j => p.amp * u.2 j) u.1) y ∂ν ∂p.base.prod (cubeLaw p.J) := by
  have m1 : Measurable fun x => ∫ y, F x y ∂ν :=
    mF.stronglyMeasurable.integral_prod_right.measurable
  have mX : Measurable fun u : (p.Sk × TileField (b * q)) × (p.J → ℝ) =>
      p.pinMap (fun j => p.amp * u.2 j) u.1 := by
    refine hp.meas_pin.comp (Measurable.prodMk ?_ measurable_fst)
    exact Measurable.of_eval fun j => ((measurable_pi_apply j).comp measurable_snd).const_mul _
  rw [hp.present]
  exact integral_map (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
    mX).aemeasurable (m1.comp measurable_snd).aestronglyMeasurable

end Present

/-! ### The small responses and the incident average -/

/-- The small responses of the actual tile, §60.4 [ss:well:4]: the intensity on `A |G_oo| ≤ κ^{604}`
is relatively at most `κ^{-603}`, up to `e^{-Dκ}`, for the average over the law on presence and over
a partial sum of `r` old shifts of scale `σ' ≥ 0`, `r σ' ≤ σ`. Order of the constants: `ΛM`, `D`,
`c`; then the exceptional exponent `D₂`, the exponent `D₁` of the error of the column relation and
the accuracy `a₂`; then the powers `Cn`, `C'`, `C₀`; then `W`; then the threshold. -/
theorem small_response (ΛM D c : ℝ) (hΛM : 0 < ΛM) (hD : 0 < D) (hc : 1 ≤ c) :
    ∃ D₂ D₁ a₂ : ℝ, 0 < D₂ ∧ 0 < D₁ ∧ 0 < a₂ ∧ ∀ Cn C' C₀ : ℝ, 0 < C₀ → ∃ W₀ : ℝ, ∀ W : ℝ,
    W₀ ≤ W → ∃ κ₀ : ℝ, ∀ χ : ℝ → ℝ, IsShiftCutoff χ → ∀ κ : ℝ, κ₀ ≤ κ → ∀ (b q : ℕ) [NeZero b]
    [NeZero q] (s : TileScale) (p : PinTile b q), s.p = Real.exp (-(c * κ ^ (0.9 : ℝ))) →
    1 ≤ s.M → Real.log s.M ≤ ΛM * κ → (2 * s.rc + 1 : ℝ) ≤ 17 * Real.sqrt s.M →
    IsPinLaw s κ (Real.exp (-(a₂ * κ))) (Real.exp (-(D₂ * κ))) Cn W p →
    p.base {w | ¬ PinColumn s.M s.E p.pos (tileCtr b q) (tileSquare b q s.rc) (κ ^ C') p.amp
      (Real.exp (-(D₁ * κ))) w.2} ≤ ENNReal.ofReal (Real.exp (-(D₂ * κ))) →
    ∀ Z g, IsExterior s Z g → ∀ (a σ' : ℝ) (r : ℕ), 0 ≤ a → a ≤ s.p → 0 ≤ σ' → r * σ' ≤ s.p →
      ∫ w, ∫ y, (if κ ^ (-C₀) * ‖localG s w.2 y a Z (tileCtr b q) (tileCtr b q)‖ ≤ κ ^ (604 : ℝ)
          then tileAmp s w.2 y a Z g else 0) ∂partialShift χ (κ ^ (-C₀)) σ' r ∂p.toTile.present ≤
        κ ^ (-603 : ℝ) * ∫ w, ∫ y, tileAmp s w.2 y a Z g ∂partialShift χ (κ ^ (-C₀)) σ' r
          ∂p.toTile.present + Real.exp (-(D * κ)) := by
  classical
  obtain ⟨Ci, hCi1, hid⟩ := incident_literal
  obtain ⟨Cs, hCs, hold⟩ := old_shift_tile
  refine ⟨D + 2, 2 * (2 * ΛM + D + 3), 4 * ΛM + 3 * D + 8, by linarith, by linarith, by linarith,
    fun Cn C' C₀ hC₀ => ⟨C₀ + 605 + Ci * (606 + 2 * max Cn 0 + max C' 0), fun W hW => ?_⟩⟩
  obtain ⟨κ₀, hκ₀⟩ := Filter.eventually_atTop.1 (incident_rows_base.and
    ((incident_rows_pow C₀ W hCs hC₀).and ((incident_rows_scalar hCi1 hD hW).and
      (Filter.eventually_ge_atTop 16))))
  refine ⟨κ₀, ?_⟩
  intro χ hχ κ hκ b q _ _ s p hsp hM1 hlog hrc hp hcol Z g hZ a σ' r ha haσ hσ' hr
  obtain ⟨r1, r2, ⟨r3, r4⟩, hκ16⟩ := hκ₀ κ hκ
  have h0 : 0 < κ := by linarith
  have h1 : 1 ≤ κ := by linarith
  have hpow : ∀ e : ℝ, 0 < κ ^ e := fun e => Real.rpow_pos_of_pos h0 e
  have hM : 0 < s.M := by linarith
  have hσ : 0 < s.p := by rw [hsp]; exact Real.exp_pos _
  have hσe : s.p ≤ Real.exp (-κ ^ (0.9 : ℝ)) := by
    rw [hsp]
    exact Real.exp_le_exp.2 (neg_le_neg (le_mul_of_one_le_left (hpow _).le hc))
  have hσ1 : s.p ≤ 1 := hσe.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (hpow _).le))
  obtain ⟨t1, t2, t3⟩ := r2 s.p hσ.le hσe
  obtain ⟨R, hν⟩ := incident_partial hχ hσ' hσ t2 hr
  have hνp := hν.prob
  set ν := partialShift χ (κ ^ (-C₀)) σ' r with hνdef
  have hamp : p.amp = κ ^ (-W) := hp.amp_eq
  have hδ : 0 < p.amp := by rw [hamp]; exact hpow _
  have hJ := hp.pins
  have hbase : IsProbabilityMeasure p.base := ⟨hp.base_mass⟩
  -- the constants of the statement
  set β := Real.exp (-((D + 2) * κ)) with hβ
  set v := Real.exp (-((2 * ΛM + D + 3) * κ)) with hv
  set Q := κ ^ (604 + C₀) with hQ
  have hQ1 : 1 ≤ Q := Real.one_le_rpow h1 (by linarith)
  have hη2 : κ ^ (-604 : ℝ) ≤ 1 / 16 := by
    calc κ ^ (-604 : ℝ) ≤ κ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = κ⁻¹ := Real.rpow_neg_one κ
      _ ≤ 1 / 16 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hκ16
  have hcard : (Fintype.card (tileSquare b q s.rc) : ℝ) ≤ (17 * Real.sqrt s.M) ^ 2 :=
    (incident_card s.rc).trans (by gcongr)
  have hcap := incident_rows_cap (D := D) r1 hM1 hlog
    (Nat.cast_nonneg (Fintype.card (tileSquare b q s.rc))) hcard
  have hvi : v⁻¹ = Real.exp ((2 * ΛM + D + 3) * κ) := by rw [hv, Real.exp_neg, inv_inv]
  have hΛκ : 0 < ΛM * κ := by positivity
  have hDκ : 0 < D * κ := by positivity
  have small := incident_transfer (ν := ν) (a := a) (β := β) (η := κ ^ (-604 : ℝ)) (v := v) (Q := Q)
    hZ hp ha (haσ.trans hσ1) (Real.exp_pos _).le (hpow _).le (by linarith) (Real.exp_pos _) hQ1
    (Real.exp_pos _).le le_rfl hcap ?_ ?_ ?_ (fun y hy => ?_) (fun x => ?_)
  · -- back to the law on presence
    have hiff : ∀ x : ℝ, κ ^ (-C₀) * x ≤ κ ^ (604 : ℝ) ↔ x ≤ Q := fun x => by
      rw [Real.rpow_neg h0.le, inv_mul_le_iff₀ (hpow C₀), hQ, Real.rpow_add h0, mul_comm (κ ^ C₀)]
    have mA : Measurable (Function.uncurry fun (x : TileField (b * q)) (y : ℝ) =>
        tileAmp s x y a Z g) := incident_meas_amp a measurable_fst measurable_snd
    have mS : Measurable (Function.uncurry fun (x : TileField (b * q)) (y : ℝ) =>
        if ‖localG s x y a Z (tileCtr b q) (tileCtr b q)‖ ≤ Q then tileAmp s x y a Z g else 0) :=
      Measurable.ite (measurableSet_le (incident_meas_resp a measurable_fst measurable_snd)
        measurable_const) mA measurable_const
    simp only [hiff]
    rw [incident_image hp mS, incident_image hp mA]
    refine small.trans ?_
    set I := ∫ u, ∫ y, tileAmp s (p.pinMap (fun j => p.amp * u.2 j) u.1) y a Z g
      ∂ν ∂p.base.prod (cubeLaw p.J) with hI
    have hI0 : 0 ≤ I := integral_nonneg fun u => integral_nonneg fun y => (incident_amp_mem hZ _ y
      ha).1
    have e1 : 2 * κ ^ (-604 : ℝ) ≤ κ ^ (-603 : ℝ) := by
      have : κ ^ (-603 : ℝ) = κ * κ ^ (-604 : ℝ) := by
        rw [← Real.rpow_one_add' h0.le (by norm_num)]
        norm_num
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (hpow _).le
    have e2 : 7 * β ≤ Real.exp (-(D * κ)) := by
      have e3 : β = Real.exp (-(D * κ)) * Real.exp (-(2 * κ)) := by
        rw [hβ, ← Real.exp_add]
        congr 1
        ring
      have e4 : Real.exp (-(2 * κ)) ≤ 1 / 7 := incident_exp (K := 7) (by norm_num) (by linarith)
      rw [e3]
      nlinarith [Real.exp_pos (-(D * κ))]
    have e5 := mul_le_mul_of_nonneg_right e1 hI0
    linarith
  · -- the accuracy of the pins
    rw [hvi, ← Real.exp_add]
    refine lt_of_le_of_lt (b := 1 / 3) ?_ (by norm_num)
    refine le_trans (le_of_eq ?_) (incident_exp (x := (2 * ΛM + 2 * D + 5) * κ)
      (K := 3) (by norm_num) ?_)
    · congr 1
      ring
    · linarith
  · rw [hvi, sq, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    have : Real.exp ((2 * ΛM + D + 3) * κ + ((2 * ΛM + D + 3) * κ +
        -((4 * ΛM + 3 * D + 8) * κ))) ≤ 1 / 2 := by
      refine le_trans (le_of_eq ?_) (incident_exp (x := (D + 2) * κ) (K := 2)
        (by norm_num) (by linarith))
      congr 1
      ring
    linarith
  · rw [hvi, ← Real.exp_mul, ← Real.exp_add]
    have e3 : Real.exp ((2 * ΛM + D + 3) * κ * (3 / 2) + -((4 * ΛM + 3 * D + 8) * κ)) =
        β * Real.exp (-((ΛM + D / 2 + 3 / 2) * κ)) := by
      rw [hβ, ← Real.exp_add]
      congr 1
      ring
    have e4 : Real.exp (-((ΛM + D / 2 + 3 / 2) * κ)) ≤ 1 / 8 :=
      incident_exp (K := 8) (by norm_num) (by linarith)
    rw [e3]
    nlinarith [Real.exp_pos (-((D + 2) * κ))]
  · -- small old shifts
    have hn : (1 : ℝ) ≤ Fintype.card p.J := by exact_mod_cast Fintype.card_pos (α := p.J)
    have e3 : Real.exp (-(2 * (2 * ΛM + D + 3) * κ)) = v * v := by
      rw [hv, ← Real.exp_add]
      congr 1
      ring
    have e4 : v ≤ 1 / 4 := incident_exp (K := 4) (by norm_num) (by linarith)
    have hv0 : 0 < v := Real.exp_pos _
    have e5 : v * v ≤ v / 4 := by nlinarith
    exact hid b q s Z g p κ _ _ Cn W a y ((D + 2) * κ) (κ ^ (-604 : ℝ)) Q (κ ^ C') _ v β hZ hp ha
      (by rw [hamp]; linarith) hy hδ (by linarith) (hpow _).le (hpow _) (by linarith) (by linarith)
      (by rw [hamp]; exact r3) (by rw [hamp]; exact r4 _ hn hp.card_le) hv0 (e3.trans_le e5)
      (Real.exp_pos _).le le_rfl hcap hcol
  · -- large old shifts
    have key := hold b q s Z g a s.p (κ ^ (-C₀)) R p.amp (2 * Q) ν hZ ha hσ (hpow _)
      (by rw [hamp]; exact t1) (by linarith) hν x
    refine key.trans (mul_le_mul_of_nonneg_right ?_
      (integral_nonneg fun y => (incident_amp_mem hZ x y ha).1))
    rw [hamp]
    exact t3

/-- The incident average (44.2) [eq:A3], (47.1) [eq:P51], and that of §60.4 [ss:well:4], for every
law with pins at the size `κ`. The constants come in the order of `small_response`; the factor `ξ`
enters in the threshold only. -/
theorem incident_of_pins {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (ΛM D c : ℝ) (hΛM : 0 < ΛM)
    (hD : 0 < D) (hc : 1 ≤ c) : ∃ D₂ D₁ a₂ : ℝ, 0 < D₂ ∧ 0 < D₁ ∧ 0 < a₂ ∧
    ∀ Cn C' C₀ ξ : ℝ, 0 < C₀ → 0 < ξ → ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∃ κ₀ : ℝ, ∀ κ : ℝ, κ₀ ≤ κ →
    ∀ (b q : ℕ) [NeZero b] [NeZero q] (s : TileScale) (p : PinTile b q),
    s.p = Real.exp (-(c * κ ^ (0.9 : ℝ))) → 1 ≤ s.M → Real.log s.M ≤ ΛM * κ →
    (2 * s.rc + 1 : ℝ) ≤ 17 * Real.sqrt s.M →
    IsPinLaw s κ (Real.exp (-(a₂ * κ))) (Real.exp (-(D₂ * κ))) Cn W p →
    p.base {w | ¬ PinColumn s.M s.E p.pos (tileCtr b q) (tileSquare b q s.rc) (κ ^ C') p.amp
      (Real.exp (-(D₁ * κ))) w.2} ≤ ENNReal.ofReal (Real.exp (-(D₂ * κ))) →
    ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ n : ℕ, 1 ≤ n →
      LocalIncident χ s (κ ^ (-C₀)) τ ξ (κ ^ (-600 : ℝ)) (κ ^ (604 : ℝ)) (Real.exp (-(D * κ)))
        p.toTile n := by
  obtain ⟨D₂, D₁, a₂, hD₂, hD₁, ha₂, H⟩ := small_response ΛM (D + 1) c hΛM (by linarith) hc
  refine ⟨D₂, D₁, a₂, hD₂, hD₁, ha₂, fun Cn C' C₀ ξ hC₀ hξ => ?_⟩
  obtain ⟨W₀, H⟩ := H Cn C' C₀ hC₀
  obtain ⟨cd, Cd, hcd, hCd, hdef⟩ := incident_defect hχ hξ
  refine ⟨W₀, fun W hW => ?_⟩
  obtain ⟨κ₁, H⟩ := H W hW
  obtain ⟨κ₂, hκ₂⟩ := Filter.eventually_atTop.1 ((incident_beat (4 + cd⁻¹) C₀).and
    (Filter.eventually_ge_atTop (2 * Cd + 2)))
  refine ⟨max κ₁ κ₂, ?_⟩
  intro κ hκ b q _ _ s p hsp hM1 hlog hrc hp hcol τ hτ hτ1 n hn r hr Z g hZ
  obtain ⟨r1, r2⟩ := hκ₂ κ ((le_max_right _ _).trans hκ)
  have h1 : 1 ≤ κ := by linarith
  have h0 : 0 < κ := by linarith
  have hpow : ∀ e : ℝ, 0 < κ ^ e := fun e => Real.rpow_pos_of_pos h0 e
  -- the strength of the remaining pieces
  have hσ : 0 < s.p := by rw [hsp]; exact Real.exp_pos _
  have hσe : s.p ≤ Real.exp (-κ ^ (0.9 : ℝ)) := by
    rw [hsp]
    exact Real.exp_le_exp.2 (neg_le_neg (le_mul_of_one_le_left (hpow _).le hc))
  have hσA : (4 + cd⁻¹) * s.p ≤ κ ^ (-C₀) := by
    rw [Real.rpow_neg h0.le C₀, inv_eq_one_div (κ ^ C₀), le_div_iff₀ (hpow C₀)]
    refine le_trans ?_ r1
    calc (4 + cd⁻¹) * s.p * κ ^ C₀ ≤ (4 + cd⁻¹) * Real.exp (-κ ^ (0.9 : ℝ)) * κ ^ C₀ := by
          have := hpow C₀
          gcongr
      _ = _ := by ring
  have hci : 0 < cd⁻¹ * s.p := by positivity
  have hσ4 : 4 * s.p ≤ κ ^ (-C₀) := by linarith
  have hσc : s.p ≤ cd * κ ^ (-C₀) := by
    calc s.p = cd * (cd⁻¹ * s.p) := by field_simp
      _ ≤ cd * κ ^ (-C₀) := by gcongr; linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
  set β := copyBeta τ n with hβd
  have hβ : 0 ≤ β := div_nonneg (by linarith) hn0.le
  have hβn : β * n = 1 - τ := div_mul_cancel₀ _ hn0.ne'
  have hβr : τ + β * r ≤ 1 := by
    have : β * r ≤ β * n := by gcongr
    linarith
  have hβr0 : 0 ≤ β * r := by positivity
  set a := s.p * (τ + β * r) with had
  have ha : 0 ≤ a := by positivity
  have haσ : a ≤ s.p := mul_le_of_le_one_right hσ.le hβr
  have hold : ((n - r : ℕ) : ℝ) * (s.p * β) ≤ s.p := by
    calc ((n - r : ℕ) : ℝ) * (s.p * β) ≤ n * (s.p * β) := by
          gcongr
          exact Nat.sub_le n r
      _ = s.p * (β * n) := by ring
      _ ≤ s.p * 1 := by
          gcongr
          linarith
      _ = s.p := mul_one _
  have small := H χ hχ κ ((le_max_left _ _).trans hκ) b q s p hsp hM1 hlog hrc hp hcol Z g hZ a
    (s.p * β) (n - r) ha haσ (by positivity) hold
  obtain ⟨R, hν⟩ := incident_partial hχ (mul_nonneg hσ.le hβ) hσ hσ4 hold
  have hνp := hν.prob
  set ν := partialShift χ (κ ^ (-C₀)) (s.p * β) (n - r) with hνdef
  have hpr : IsProbabilityMeasure p.toTile.present := ⟨hp.tile.mass⟩
  let G : p.toTile.Lab × TileField (b * q) → ℝ → ℂ := fun w y =>
    localG s w.2 y a Z (tileCtr b q) (tileCtr b q)
  -- the weight of the two defects
  let ω : p.toTile.Lab × TileField (b * q) → ℝ → ℝ := fun w y =>
    ‖(if 0 < r then closeMean (shiftLaw χ (κ ^ (-C₀) / s.p) β.toNNReal) β
      (1 + 2 * Complex.I * ((s.p * β : ℝ) : ℂ) * G w y) else 0)‖ +
        (‖Complex.I + ξ * (κ ^ (-C₀) : ℝ) * G w y‖ ^ 2)⁻¹
  have hω : ∀ w y, 0 ≤ ω w y ∧ ω w y ≤ Cd / (1 + κ ^ (-C₀) * ‖G w y‖) := by
    intro w y
    refine ⟨by positivity, ?_⟩
    have hG := (Incident.localG_passive hZ w.2 y ha).2
    by_cases hr0 : 0 < r
    · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
      have h2 : β * 1 ≤ β * r := by gcongr
      have h3 := (hdef s.p β (κ ^ (-C₀)) hσ hβ (hpow _) (le_trans (mul_le_of_le_one_right hσ.le
        (by linarith)) hσc) (G w y) (le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hσ.le) (sq_nonneg _)) hG)).2
      simp only [ω, ite_eq_left hr0]
      exact h3
    · have h3 := (hdef s.p 0 (κ ^ (-C₀)) hσ le_rfl (hpow _) (by rw [mul_zero]; positivity) (G w y)
        (by rw [mul_zero, zero_mul]; exact (mul_nonneg ha (sq_nonneg _)).trans hG)).2
      simp only [ω, ite_eq_right hr0, norm_zero, zero_add]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans h3
  have hS : ∀ (w : p.toTile.Lab × TileField (b * q)) (y : ℝ),
      0 ≤ tileAmp s w.2 y a Z g ∧ tileAmp s w.2 y a Z g ≤ 1 := fun w y =>
    incident_amp_mem hZ w.2 y ha
  have m1 : Measurable fun u : (p.toTile.Lab × TileField (b * q)) × ℝ => u.1.2 :=
    measurable_snd.comp measurable_fst
  have mA : Measurable (Function.uncurry fun (w : p.toTile.Lab × TileField (b * q)) (y : ℝ) =>
      tileAmp s w.2 y a Z g) := incident_meas_amp a m1 measurable_snd
  have mS : Measurable (Function.uncurry fun (w : p.toTile.Lab × TileField (b * q)) (y : ℝ) =>
      if κ ^ (-C₀) * ‖localG s w.2 y a Z (tileCtr b q) (tileCtr b q)‖ ≤ κ ^ (604 : ℝ) then
        tileAmp s w.2 y a Z g else 0) :=
    Measurable.ite (measurableSet_le ((incident_meas_resp a m1 measurable_snd).const_mul _)
      measurable_const) mA measurable_const
  have hθ : 0 < κ ^ (604 : ℝ) := hpow _
  have hθi : (κ ^ (604 : ℝ))⁻¹ = κ ^ (-604 : ℝ) := (Real.rpow_neg h0.le _).symm
  have hdom := incident_double (μ := p.toTile.present) (ν := ν)
    (F := fun w y => (ω w y + if κ ^ (-C₀) * ‖G w y‖ ≤ κ ^ (604 : ℝ) then 1 else 0) *
      tileAmp s w.2 y a Z g) (α := Cd * κ ^ (-604 : ℝ)) (α' := Cd + 1) mA hS mS
    (fun w y => incident_ite _ (hS w y)) fun w y => by
      obtain ⟨o1, o2⟩ := hω w y
      obtain ⟨s1, s2⟩ := hS w y
      have hx : 0 ≤ κ ^ (-C₀) * ‖G w y‖ := mul_nonneg (hpow _).le (norm_nonneg _)
      by_cases hle : κ ^ (-C₀) * ‖G w y‖ ≤ κ ^ (604 : ℝ)
      · rw [ite_eq_left hle, ite_eq_left (show κ ^ (-C₀) * ‖localG s w.2 y a Z (tileCtr b q)
          (tileCtr b q)‖ ≤ κ ^ (604 : ℝ) from hle)]
        refine ⟨mul_nonneg (by linarith) s1, ?_⟩
        have o3 : ω w y ≤ Cd := o2.trans (div_le_self hCd.le (by linarith))
        have o4 : 0 ≤ Cd * κ ^ (-604 : ℝ) * tileAmp s w.2 y a Z g :=
          mul_nonneg (mul_nonneg hCd.le (hpow _).le) s1
        have o5 := mul_le_mul_of_nonneg_right (show ω w y + 1 ≤ Cd + 1 by linarith) s1
        linarith
      · rw [ite_eq_right hle, ite_eq_right (show ¬ κ ^ (-C₀) * ‖localG s w.2 y a Z (tileCtr b q)
          (tileCtr b q)‖ ≤ κ ^ (604 : ℝ) from hle), add_zero, mul_zero, add_zero]
        refine ⟨mul_nonneg o1 s1, mul_le_mul_of_nonneg_right ?_ s1⟩
        rw [← hθi, ← div_eq_mul_inv]
        exact o2.trans (div_le_div_of_nonneg_left hCd.le hθ (by linarith [not_le.1 hle]))
  set I := ∫ w, ∫ y, tileAmp s w.2 y a Z g ∂ν ∂p.toTile.present with hI
  have hI0 : 0 ≤ I := integral_nonneg fun w => integral_nonneg fun y => (hS w y).1
  have e1 : Cd * κ ^ (-604 : ℝ) + (Cd + 1) * κ ^ (-603 : ℝ) ≤ κ ^ (-600 : ℝ) := by
    have b1 : κ ^ (-604 : ℝ) ≤ κ ^ (-603 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have b2 : κ * κ ^ (-603 : ℝ) = κ ^ (-602 : ℝ) := by
      rw [← Real.rpow_one_add' h0.le (by norm_num)]
      norm_num
    have b3 : κ ^ (-602 : ℝ) ≤ κ ^ (-600 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have b4 := mul_le_mul_of_nonneg_left b1 hCd.le
    have b5 := mul_le_mul_of_nonneg_right (show 2 * Cd + 1 ≤ κ by linarith) (hpow (-603)).le
    linarith
  have e2 : (Cd + 1) * Real.exp (-((D + 1) * κ)) ≤ Real.exp (-(D * κ)) := by
    have b1 : Real.exp (-((D + 1) * κ)) = Real.exp (-(D * κ)) * Real.exp (-κ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have b2 : Real.exp (-κ) ≤ 1 / (Cd + 1) :=
      incident_exp (K := Cd + 1) (by linarith) (by linarith)
    have b3 : (Cd + 1) * Real.exp (-κ) ≤ 1 := by
      rw [le_div_iff₀ (by linarith)] at b2
      linarith
    have b4 := mul_le_mul_of_nonneg_left b3 (Real.exp_pos (-(D * κ))).le
    rw [b1]
    linarith
  have e3 := mul_le_mul_of_nonneg_left small (show 0 ≤ Cd + 1 by linarith)
  have e4 := mul_le_mul_of_nonneg_right e1 hI0
  refine hdom.trans (?_ : _ ≤ κ ^ (-600 : ℝ) * I + Real.exp (-(D * κ)))
  linarith

end AndersonEdge.Well
