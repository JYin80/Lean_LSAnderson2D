module

public import AndersonEdge.Volume.Outer
public import AndersonEdge.Volume.Test

/-!
# The integrated comparison of two tori

The comparison of the kernels of two tori against a Lipschitz energy test, §69.4 [ss:limit:4], with
a free error parameter `P ≥ R` and the bound of (69.3) [disp:limit:3] at large distance as a
hypothesis, and the approximate identity that passes to a fixed energy.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The bound of (69.3) [disp:limit:3] for the window `[v - 1, v + 1]` at scaled distance at least
`R / 200`, with the value `A P^{-D}`; there is no condition at smaller distance. -/
def StripTail (sg h R P v A D : ℝ) (l : ℕ) [NeZero l] : Prop :=
  (Space.torus l (NeZero.pos l)).PairLe sg h (Set.Icc (v - 1) (v + 1)) fun d =>
    if R / 200 ≤ h * d then ENNReal.ofReal (A * P ^ (-D)) else ⊤

/-! ### The number of states and the error rows -/

/-- The law of the field on the torus is symmetric, (2.2) [eq:model]: a mean does not change when
the field gets the sign of the edge. -/
private theorem integrated_sign {l : ℕ} [NeZero l] {sg : ℝ} (hsg : IsEdgeSign sg)
    (f : (Site l → ℝ) → ℝ≥0∞) : ∫⁻ V, f (sg • V) ∂noiseLaw l = ∫⁻ V, f V ∂noiseLaw l := by
  have h1 : MeasurePreserving (fun x : ℝ => -x) (ProbabilityTheory.gaussianReal 0 1)
      (ProbabilityTheory.gaussianReal 0 1) :=
    ⟨measurable_neg, by rw [ProbabilityTheory.gaussianReal_map_neg, neg_zero]⟩
  have h2 : MeasurePreserving (fun U : Site l → ℝ => -U) (noiseLaw l) (noiseLaw l) :=
    measurePreserving_pi (fun _ : Site l => ProbabilityTheory.gaussianReal 0 1)
      (fun _ => ProbabilityTheory.gaussianReal 0 1) fun _ => h1
  rcases hsg with rfl | rfl
  · simp only [one_smul]
  · simp only [neg_one_smul]
    exact h2.lintegral_comp_emb (MeasurableEquiv.neg (Site l → ℝ)).measurableEmbedding f

/-- The moments of the number of states in the window `[v - 1, v + 1]`, §69.2 [ss:limit:2]. -/
private theorem integrated_count (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h R v : ℝ) (l : ℕ) [NeZero l], GapRange h R R l → |v| + 2 ≤ R → ∀ sg,
      IsEdgeSign sg → ∫⁻ V, torusSum (invDisorder h) (branchSet sg h (Set.Icc (v - 1) (v + 1)))
        (fun _ _ => 1) V ^ k ∂noiseLaw l ≤ ENNReal.ofReal (C * R ^ (3 * k)) := by
  obtain ⟨C, hC⟩ := opWeight_moment
  refine ⟨max (C k) 1, by positivity, fun h R v l _ hR hv sg hsg => ?_⟩
  have hR0 : 0 < R := by linarith [hR.R_ge]
  have hpt : ∀ V : Site l → ℝ, torusSum (invDisorder h)
      (branchSet sg h (Set.Icc (v - 1) (v + 1))) (fun _ _ => 1) (sg • V) ^ k ≤
        ENNReal.ofReal (R ^ k) * ENNReal.ofReal (opWeight (scaledK_herm sg h V) ^ k) := by
    intro V
    have h0 : 0 ≤ opWeight (scaledK_herm sg h V) := by
      linarith [(opWeight_spec (scaledK_herm sg h V)).1]
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, ENNReal.ofReal_pow (by positivity)]
    refine pow_le_pow_left₀ zero_le ((states_count hsg hR.h_pos V (T := |v| + 1) (by positivity)
      fun u hu => ?_).trans (ENNReal.ofReal_le_ofReal ?_)) k
    · exact hu.2.trans (by linarith [le_abs_self v])
    · rw [mul_comm]
      gcongr
      linarith
  rw [← integrated_sign hsg]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm := hC h R l hR sg hsg false k
  simp only [residual, Bool.cond_false] at hm
  refine (mul_le_mul_right hm _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc R ^ k * (C k * R ^ (2 * k)) = C k * R ^ (3 * k) := by ring
    _ ≤ _ := by
      gcongr
      exact le_max_left _ _

/-- The three error rows of §69.4 [ss:limit:4] in powers of `P`. -/
private theorem integrated_rows {P R b H Dg D' C₁ C₂ Cg A : ℝ} (hP : 1 ≤ P) (hRP : R ≤ P)
    (hR : 0 ≤ R) (hH : b + 6 ≤ H) (hDg : Dg = 2 * b + 12) (hD' : D' = 2 * H + 4 + b + 3)
    (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (hg : 0 ≤ Cg) (hA : 0 ≤ A) :
    3 * P ^ (-H) * (C₁ * R ^ (3 * 1)) ≤ 3 * C₁ * P ^ (-b) ∧
    P ^ (2 * H + 4) * (25 * R ^ 2 * (A * P ^ (-D') * 2)) ≤ 50 * A * P ^ (-b) ∧
    Real.sqrt (Cg * P ^ (-Dg) * (C₂ * R ^ (3 * 2))) ≤ Real.sqrt (Cg * C₂) * P ^ (-b) := by
  have hP0 : 0 < P := by linarith
  have mono : ∀ {x y : ℝ}, x ≤ y → P ^ x ≤ P ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le hP h
  refine ⟨?_, ?_, ?_⟩
  · have : P ^ (-H) * R ^ (3 * 1) ≤ P ^ (-b) := by
      calc P ^ (-H) * R ^ (3 * 1) ≤ P ^ (-H) * P ^ (3 * 1) := by gcongr
        _ = P ^ (-H + 3) := by rw [Real.rpow_add hP0]; norm_num
        _ ≤ _ := mono (by linarith)
    calc _ = 3 * C₁ * (P ^ (-H) * R ^ (3 * 1)) := by ring
      _ ≤ _ := by gcongr
  · have : P ^ (2 * H + 4) * (R ^ 2 * P ^ (-D')) ≤ P ^ (-b) := by
      calc P ^ (2 * H + 4) * (R ^ 2 * P ^ (-D')) ≤ P ^ (2 * H + 4) * (P ^ 2 * P ^ (-D')) := by
            gcongr
        _ = P ^ (2 * H + 4 + (2 + -D')) := by
            rw [Real.rpow_add hP0 (2 * H + 4), Real.rpow_add hP0 2, Real.rpow_two]
        _ ≤ _ := mono (by linarith)
    calc _ = 50 * A * (P ^ (2 * H + 4) * (R ^ 2 * P ^ (-D'))) := by ring
      _ ≤ _ := by gcongr
  · rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    have : P ^ (-Dg) * R ^ (3 * 2) ≤ (P ^ (-b)) ^ 2 := by
      calc P ^ (-Dg) * R ^ (3 * 2) ≤ P ^ (-Dg) * P ^ (3 * 2) := by gcongr
        _ = P ^ (-Dg + 6) := by rw [Real.rpow_add hP0]; norm_num
        _ ≤ P ^ (-b + -b) := mono (by linarith)
        _ = _ := by rw [Real.rpow_add hP0, sq]
    calc _ = Cg * C₂ * (P ^ (-Dg) * R ^ (3 * 2)) := by ring
      _ ≤ _ := by gcongr

/-- The central ball does not wrap around a torus in range, end of §69.3 [ss:limit:3]. -/
private theorem integrated_side {h R P : ℝ} {l m : ℕ} (hR : GapRange h R P l)
    (hm : IsCentral h m) : 2 * m + 1 ≤ l := by
  have h1 := hR.side_ge
  have h2 := hR.R_ge
  have h3 := hm.le
  have h4 := hR.h_le
  have h5 := hR.h_pos
  have : ((2 * m + 1 : ℕ) : ℝ) ≤ l := by
    push_cast
    refine le_of_mul_le_mul_right ?_ h5
    nlinarith
  exact_mod_cast this

/-- The local weight of a unit vector is at most one, end of §69.3 [ss:limit:3]. -/
private theorem integrated_weight {h R P : ℝ} {l m : ℕ} [NeZero l] (hR : GapRange h R P l)
    (hm : IsCentral h m) {ψ : Site l → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    localWeight h (tball 0 m) ψ ≤ 1 := by
  have hcard : h ^ 2 * ((tball (0 : Site l) m).card : ℝ) = h ^ 2 * (2 * m + 1) ^ 2 := by
    rw [tball_card 0 (integrated_side hR hm)]
    push_cast
    ring
  have hden : 1 ≤ ENNReal.ofReal (h ^ 2 * (tball (0 : Site l) m).card) := by
    rw [ENNReal.one_le_ofReal, hcard]
    exact hm.area
  have hnum : ∑ x ∈ tball (0 : Site l) m, ‖ψ x‖ₑ ^ 2 ≤ 1 := by
    have e : ∑ x ∈ tball (0 : Site l) m, ‖ψ x‖ₑ ^ 2 =
        ENNReal.ofReal (∑ x ∈ tball (0 : Site l) m, ‖ψ x‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
      exact Finset.sum_congr rfl fun x _ => by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [e, ENNReal.ofReal_le_one, ← hψ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  exact ENNReal.div_le_of_le_mul (hnum.trans (by rwa [one_mul]))

/-! ### One direction -/


/-- **The integrated comparison in one direction,** §69.4 [ss:limit:4]: for tests with values in
`[0, 1]` the mean of the first torus is at most that of the second one plus `C P^{-B}`. The order
`D'` of the bound at large distance comes after `B`, its constant `A` after `D'`, and `C` last. -/
theorem volume_one_sided : ∃ R₀ : ℝ, 220 ≤ R₀ ∧ ∀ B : ℝ, ∃ D' : ℝ, ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
    ∀ (h R P v : ℝ) (l₁ l₂ : ℕ) [NeZero l₁] [NeZero l₂], GapRange h R P l₁ → GapRange h R P l₂ →
    h ≤ 1 / 20 → R₀ ≤ R → |v| + 2 ≤ R → ∀ sg₁ sg₂, IsEdgeSign sg₁ → IsEdgeSign sg₂ →
    StripTail sg₁ h R P v A D' l₁ → ∀ m, IsCentral h m → ∀ (z : ℝ → ℝ) (G : Curve → ℝ),
    IsEnergyTest v z → IsBLTest G → (∀ u, 0 ≤ z u) → (∀ F, 0 ≤ G F) →
      ∫⁻ V, torusSum (invDisorder h) Set.univ (testMark sg₁ h (tball 0 m) z G) V ∂noiseLaw l₁ ≤
        ∫⁻ V, torusSum (invDisorder h) Set.univ (testMark sg₂ h (tball 0 m) z G) V ∂noiseLaw l₂ +
          ENNReal.ofReal (C * P ^ (-B)) := by
  obtain ⟨R₁, hR₁48, HS⟩ := sum_compare
  refine ⟨max R₁ 220, le_max_right _ _, fun B => ?_⟩
  set b := max B 0 with hb
  have hb0 : 0 ≤ b := le_max_right _ _
  obtain ⟨a, Cg, ha, hCg, Hg⟩ := torusGood_prob (2 * b + 12)
  set H := max (a + 2) (b + 6) with hH
  refine ⟨2 * H + 4 + b + 3, fun A hA => ?_⟩
  obtain ⟨C₁, hC₁, HC₁⟩ := integrated_count 1
  obtain ⟨C₂, hC₂, HC₂⟩ := integrated_count 2
  refine ⟨3 * C₁ + 50 * A + Real.sqrt (2 * Cg * C₂), by positivity, ?_⟩
  intro h R P v l₁ l₂ _ _ hR₁ hR₂ hh20 hR0 hv sg₁ sg₂ hsg₁ hsg₂ hfar m hm z G hz hG hz0 hG0
  have hh := hR₁.h_pos
  have hP1 : 1 ≤ P := by linarith [hR₁.R_ge, hR₁.R_le]
  have hP0 : 0 < P := by linarith
  have hR00 : 0 ≤ R := by linarith [hR₁.R_ge]
  have hRR : GapRange h R R l₁ := ⟨hR₁.h_pos, hR₁.h_le, hR₁.R_ge, le_rfl, hR₁.side_ge, hR₁.side_le⟩
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have hp1 : IsProbabilityMeasure planeLaw := by unfold planeLaw; infer_instance
  set I := Set.Icc (v - 1) (v + 1) with hI
  have hIm : MeasurableSet I := measurableSet_Icc
  have hzm : Measurable z := hz.test.lip.continuous.measurable
  have hGm : Measurable G := hG.lip.continuous.measurable
  set r := ⌊R / (100 * h)⌋₊ with hr
  -- transfer to the tori
  have tr : ∀ {l : ℕ} [NeZero l] {sg : ℝ}, IsEdgeSign sg → ∀ {f : (Site l → ℝ) → ℝ≥0∞},
      AEMeasurable f (noiseLaw l) →
        ∫⁻ ω, f (sg • Anderson2D.planeSquare l ω 0) ∂planeLaw = ∫⁻ V, f V ∂noiseLaw l := by
    intro l _ sg hsg f hf
    have := coupling_law hsg l
    rw [← this.map_eq] at hf ⊢
    exact (lintegral_map' hf this.measurable.aemeasurable).symm
  have tra : ∀ {l : ℕ} [NeZero l] {sg : ℝ}, IsEdgeSign sg → ∀ {f : (Site l → ℝ) → ℝ≥0∞},
      AEMeasurable f (noiseLaw l) →
        AEMeasurable (fun ω => f (sg • Anderson2D.planeSquare l ω 0)) planeLaw := by
    intro l _ sg hsg f hf
    have := coupling_law hsg l
    rw [← this.map_eq] at hf
    exact hf.comp_measurable this.measurable
  set X₁ : (Plane → ℝ) → Site l₁ → ℝ := fun ω => sg₁ • Anderson2D.planeSquare l₁ ω 0 with hX₁
  set X₂ : (Plane → ℝ) → Site l₂ → ℝ := fun ω => sg₂ • Anderson2D.planeSquare l₂ ω 0 with hX₂
  set S₁ : (Site l₁ → ℝ) → ℝ≥0∞ :=
    torusSum (invDisorder h) Set.univ (testMark sg₁ h (tball 0 m) z G) with hS₁
  set S₂ : (Site l₂ → ℝ) → ℝ≥0∞ :=
    torusSum (invDisorder h) Set.univ (testMark sg₂ h (tball 0 m) z G) with hS₂
  set N : (Site l₁ → ℝ) → ℝ≥0∞ :=
    torusSum (invDisorder h) (branchSet sg₁ h I) (fun _ _ => 1) with hN
  set F : (Site l₁ → ℝ) → ℝ≥0∞ :=
    torusSum (invDisorder h) (branchSet sg₁ h I) (fun _ => tailMark h (tball 0 m) r) with hF
  have hIb : MeasurableSet (branchSet sg₁ h I) := (measurableSet_branchSet_iff hsg₁ hh I).2 hIm
  have mS₁ : AEMeasurable S₁ (noiseLaw l₁) := aemeasurable_torusSum hM MeasurableSet.univ
    (testMark_spec sg₁ hh (tball 0 m) hzm hGm r).1
      fun e ψ c hc => ((testMark_spec sg₁ hh _ hzm hGm r).2.2 e ψ c hc).1
  have mS₂ : AEMeasurable S₂ (noiseLaw l₂) := aemeasurable_torusSum hM MeasurableSet.univ
    (testMark_spec sg₂ hh (tball 0 m) hzm hGm r).1
      fun e ψ c hc => ((testMark_spec sg₂ hh _ hzm hGm r).2.2 e ψ c hc).1
  have mN : AEMeasurable N (noiseLaw l₁) :=
    aemeasurable_torusSum hM hIb measurable_const fun _ _ _ _ => rfl
  have mF : AEMeasurable F (noiseLaw l₁) := aemeasurable_torusSum hM hIb
    ((testMark_spec sg₁ hh (tball 0 m) hzm hGm r).2.1.comp measurable_snd)
      fun e ψ c hc => ((testMark_spec sg₁ hh _ hzm hGm r).2.2 e ψ c hc).2
  -- the bad event
  set bad : Set (Plane → ℝ) := {ω | ¬(TorusGood sg₁ h R P a (Anderson2D.planeSquare l₁ ω 0) ∧
    TorusGood sg₂ h R P a (Anderson2D.planeSquare l₂ ω 0))} with hbad
  have pgood : ∀ {l : ℕ} [NeZero l] {sg : ℝ}, IsEdgeSign sg → GapRange h R P l →
      planeLaw {ω | ¬TorusGood sg h R P a (Anderson2D.planeSquare l ω 0)} ≤
        ENNReal.ofReal (Cg * P ^ (-(2 * b + 12))) := by
    intro l _ sg hsg hRl
    have h1 := coupling_law (sg := 1) (Or.inl rfl) l
    simp only [one_smul] at h1
    refine le_trans ?_ (Hg h R P l hRl sg hsg)
    rw [← h1.map_eq]
    exact Measure.le_map_apply (μ := planeLaw) h1.measurable.aemeasurable
      {U | ¬TorusGood sg h R P a U}
  have pbad : planeLaw bad ≤ ENNReal.ofReal (2 * Cg * P ^ (-(2 * b + 12))) := by
    have : bad ⊆ {ω | ¬TorusGood sg₁ h R P a (Anderson2D.planeSquare l₁ ω 0)} ∪
        {ω | ¬TorusGood sg₂ h R P a (Anderson2D.planeSquare l₂ ω 0)} := by
      intro ω hω
      by_contra hc
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at hc
      exact hω hc
    refine (measure_mono this).trans ((measure_union_le _ _).trans ((add_le_add (pgood hsg₁ hR₁)
      (pgood hsg₂ hR₂)).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set bad' := toMeasurable planeLaw bad with hbad'
  have mbad : MeasurableSet bad' := measurableSet_toMeasurable _ _
  -- pointwise
  have hpt : ∀ ω, S₁ (X₁ ω) ≤ S₂ (X₂ ω) + (ENNReal.ofReal (3 * P ^ (-H)) * N (X₁ ω) +
      (ENNReal.ofReal (P ^ (2 * H + 4)) * F (X₁ ω) + bad'.indicator 1 ω * N (X₁ ω))) := by
    intro ω
    by_cases hω : ω ∈ bad
    · have h1 : bad'.indicator (1 : (Plane → ℝ) → ℝ≥0∞) ω = 1 := by
        rw [Set.indicator_of_mem (subset_toMeasurable _ _ hω)]; rfl
      rw [h1, one_mul]
      refine le_trans ?_ (le_add_self.trans (le_add_self.trans le_add_self))
      refine tsum_le_tsum fun e => iSup₂_le fun f hf => ?_
      by_cases hI' : branchCoord sg₁ h e ∈ I
      · refine le_iSup₂_of_le f ⟨(mem_branchSet_iff hsg₁ hh I e).2 hI', hf.2⟩ ?_
        have hw := integrated_weight hR₁ hm hf.2.2
        calc testMark sg₁ h (tball 0 m) z G e f ≤ 1 * (1 * 1) := by
              unfold testMark
              gcongr
              · exact ENNReal.ofReal_le_one.2 ((le_abs_self _).trans (hz.test.bound _))
              · exact ENNReal.ofReal_le_one.2 ((le_abs_self _).trans (hG.bound _))
          _ = 1 := by simp
      · have : z (branchCoord sg₁ h e) = 0 := by
          refine hz.supp _ (not_le.1 fun h1 => hI' ?_)
          rw [abs_le] at h1; exact ⟨by linarith, by linarith⟩
        simp [testMark, this]
    · have hg := not_not.1 hω
      have hag : ∀ y, 5 * (h * planeDist y 0) ≤ R →
          torusPull 0 (Anderson2D.planeSquare l₁ ω 0) y =
            torusPull 0 (Anderson2D.planeSquare l₂ ω 0) y := by
        intro y hy
        have k : ∀ {l : ℕ}, GapRange h R P l → 2 * planeDist y 0 < l := by
          intro l hl
          have a1 := hl.side_ge
          have a2 := hl.R_ge
          have : ((2 * planeDist y 0 : ℕ) : ℝ) < l := by
            push_cast
            refine lt_of_mul_lt_mul_right (a := h) ?_ hh.le
            nlinarith
          exact_mod_cast this
        rw [planeSquare_pull ω (k hR₁), planeSquare_pull ω (k hR₂)]
      have := HS h R P a H v l₁ l₂ hR₁ hR₂ hh20 ((le_max_left _ _).trans hR0) ha.le
        (le_max_left _ _) hv sg₁ sg₂ hsg₁ hsg₂ _ _ hag hg.1 hg.2 m hm z G hz hG hz0 hG0
      refine this.trans ?_
      rw [add_assoc]
      exact add_le_add_right (add_le_add_right le_self_add _) _
  -- the means
  have rows := integrated_rows (R := R) (C₁ := C₁) (C₂ := C₂) (Cg := 2 * Cg) (A := A) hP1
    hR₁.R_le hR00 (le_max_right (a + 2) (b + 6)) rfl rfl hC₁.le hC₂.le (by positivity) hA.le
  obtain ⟨w1, w2, w3⟩ := rows
  rw [← hH] at w1 w2
  have aN := tra hsg₁ mN
  have aF := tra hsg₁ mF
  have aS := tra hsg₂ mS₂
  have e1 : ENNReal.ofReal (3 * P ^ (-H)) * ∫⁻ ω, N (X₁ ω) ∂planeLaw ≤
      ENNReal.ofReal (3 * C₁ * P ^ (-b)) := by
    rw [tr hsg₁ mN]
    have := HC₁ h R v l₁ hRR hv sg₁ hsg₁
    simp only [pow_one] at this
    refine (mul_le_mul_right this _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal w1
  have e2 : ENNReal.ofReal (P ^ (2 * H + 4)) * ∫⁻ ω, F (X₁ ω) ∂planeLaw ≤
      ENNReal.ofReal (50 * A * P ^ (-b)) := by
    rw [tr hsg₁ mF]
    have := outer_weight hRR ((le_max_right _ _).trans hR0) hsg₁ hIm hm hfar
    refine (mul_le_mul_right this _).trans ?_
    have hvol : volume I = ENNReal.ofReal 2 := by rw [hI, Real.volume_Icc]; congr 1; ring
    rw [hvol, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal w2
  have e3 : ∫⁻ ω, bad'.indicator 1 ω * N (X₁ ω) ∂planeLaw ≤
      ENNReal.ofReal (Real.sqrt (2 * Cg * C₂) * P ^ (-b)) := by
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq planeLaw Real.HolderConjugate.two_two
      (f := bad'.indicator 1) (g := fun ω => N (X₁ ω)) (aemeasurable_one.indicator mbad) aN
    refine hcs.trans (le_trans ?_ (ENNReal.ofReal_le_ofReal w3))
    have i1 : ∫⁻ ω, bad'.indicator (1 : (Plane → ℝ) → ℝ≥0∞) ω ^ (2 : ℝ) ∂planeLaw ≤
        ENNReal.ofReal (2 * Cg * P ^ (-(2 * b + 12))) := by
      have : ∀ ω, bad'.indicator (1 : (Plane → ℝ) → ℝ≥0∞) ω ^ (2 : ℝ) =
          bad'.indicator (1 : (Plane → ℝ) → ℝ≥0∞) ω := fun ω => by
        by_cases hω : ω ∈ bad' <;> simp [hω]
      simp only [this]
      rw [lintegral_indicator_one mbad, hbad', measure_toMeasurable]
      exact pbad
    have i2 : ∫⁻ ω, N (X₁ ω) ^ (2 : ℝ) ∂planeLaw ≤ ENNReal.ofReal (C₂ * R ^ (3 * 2)) := by
      simp only [ENNReal.rpow_two]
      have := tr hsg₁ (f := fun V => N V ^ 2) (mN.pow_const 2)
      rw [this]
      exact HC₂ h R v l₁ hRR hv sg₁ hsg₁
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    gcongr
  have hPb : P ^ (-b) ≤ P ^ (-B) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by linarith [le_max_left B 0])
  rw [← tr hsg₁ mS₁, ← tr hsg₂ mS₂]
  calc ∫⁻ ω, S₁ (X₁ ω) ∂planeLaw ≤ ∫⁻ ω, (S₂ (X₂ ω) + (ENNReal.ofReal (3 * P ^ (-H)) * N (X₁ ω) +
      (ENNReal.ofReal (P ^ (2 * H + 4)) * F (X₁ ω) + bad'.indicator 1 ω * N (X₁ ω)))) ∂planeLaw :=
        lintegral_mono hpt
    _ = ∫⁻ ω, S₂ (X₂ ω) ∂planeLaw + (ENNReal.ofReal (3 * P ^ (-H)) * ∫⁻ ω, N (X₁ ω) ∂planeLaw +
          (ENNReal.ofReal (P ^ (2 * H + 4)) * ∫⁻ ω, F (X₁ ω) ∂planeLaw +
            ∫⁻ ω, bad'.indicator 1 ω * N (X₁ ω) ∂planeLaw)) := by
        rw [lintegral_add_left' aS, lintegral_add_left' (aN.const_mul _),
          lintegral_add_left' (aF.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ ω, S₂ (X₂ ω) ∂planeLaw + (ENNReal.ofReal (3 * C₁ * P ^ (-b)) +
          (ENNReal.ofReal (50 * A * P ^ (-b)) +
            ENNReal.ofReal (Real.sqrt (2 * Cg * C₂) * P ^ (-b)))) := by gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _
        calc _ = (3 * C₁ + 50 * A + Real.sqrt (2 * Cg * C₂)) * P ^ (-b) := by ring
          _ ≤ _ := by gcongr

/-! ### Both directions and general tests -/

/-- A central radius exists for every mesh `h ≤ 1`, end of §69.3 [ss:limit:3]. -/
private theorem integrated_central {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) : ∃ m, IsCentral h m := by
  have h1 : 1 ≤ 1 / h := by rwa [le_div_iff₀ hh, one_mul]
  have a := Nat.floor_le (show 0 ≤ 1 / h by positivity)
  have b := Nat.lt_floor_add_one (1 / h)
  refine ⟨⌊1 / h⌋₊, ⟨?_, ?_⟩⟩
  · calc h * ⌊1 / h⌋₊ ≤ h * (1 / h) := by gcongr
      _ = 1 := by field_simp
  · rw [← mul_pow]
    refine one_le_pow₀ ?_
    calc (1 : ℝ) = h * (1 / h) := by field_simp
      _ ≤ _ := by gcongr; linarith

/-- The ranges with `P = R`. -/
private theorem integrated_range {h R P : ℝ} {l : ℕ} (hR : GapRange h R P l) : GapRange h R R l :=
  ⟨hR.h_pos, hR.h_le, hR.R_ge, le_rfl, hR.side_ge, hR.side_le⟩

/-- `(G + 1) / 2` is a test of the distance of §69.4 [ss:limit:4] if `G` is one. -/
private theorem integrated_half {X : Type*} [MetricSpace X] {G : X → ℝ} (hG : IsBLTest G) :
    IsBLTest fun x => (G x + 1) / 2 := by
  refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · have := abs_le.1 (hG.bound x)
    rw [abs_le]; constructor <;> linarith
  · have := hG.lip.dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at *
    rw [show (G x + 1) / 2 - (G y + 1) / 2 = (G x - G y) / 2 by ring, abs_div, abs_two]
    linarith [abs_nonneg (G x - G y)]

/-- The constant one is a test of the distance of §69.4 [ss:limit:4]. -/
private theorem integrated_one {X : Type*} [MetricSpace X] : IsBLTest fun _ : X => (1 : ℝ) :=
  ⟨fun _ => by simp, (LipschitzWith.const (1 : ℝ)).weaken zero_le⟩

/-- The positive part of an energy test is an energy test. -/
private theorem integrated_pos {v : ℝ} {z : ℝ → ℝ} (hz : IsEnergyTest v z) :
    IsEnergyTest v fun u => max (z u) 0 := by
  refine ⟨⟨fun x => ?_, ?_⟩, fun u hu => by simp [hz.supp u hu]⟩
  · have := abs_le.1 (hz.test.bound x)
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le this.2 zero_le_one
  · exact hz.test.lip.max_const 0

/-- The negative of an energy test is an energy test. -/
private theorem integrated_neg {v : ℝ} {z : ℝ → ℝ} (hz : IsEnergyTest v z) :
    IsEnergyTest v fun u => -z u := by
  refine ⟨⟨fun x => by rw [abs_neg]; exact hz.test.bound x, ?_⟩,
    fun u hu => by simp [hz.supp u hu]⟩
  exact hz.test.lip.neg

/-- The mean of a test as an integral over the energy, end of §69.3 [ss:limit:3]. -/
private theorem integrated_mean {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    (m : ℕ) {z : ℝ → ℝ} {G : Curve → ℝ} (hz : Measurable z) (hG : IsBLTest G)
    (hz0 : ∀ u, 0 ≤ z u) (hG0 : ∀ F, 0 ≤ G F) :
    ∫⁻ V, torusSum (invDisorder h) Set.univ (testMark sg h (tball 0 m) z G) V ∂noiseLaw l =
      ∫⁻ u, ENNReal.ofReal (z u * ∫ F, G F ∂curveKernel sg h l u) := by
  have hX : (tball (0 : Site l) m).Nonempty := ⟨0, by simp [tball, torusDist, cyclicDist]⟩
  rw [← kernel_local_test hsg hh hz hG.lip.continuous.measurable hX]
  refine lintegral_congr fun u => ?_
  have := (curveKernel_spec (l := l) sg hh u).1
  have hi : Integrable G (curveKernel sg h l u) :=
    Integrable.of_bound hG.lip.continuous.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hG.bound)
  rw [ENNReal.ofReal_mul (hz0 _), ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall hG0)]

/-- **The integrated comparison of §69.4 [ss:limit:4].** For every power `B`, the integrals of the
kernels of two tori against a Lipschitz energy test `z` supported in `[v - 1, v + 1]` differ by at
most `C P^{-B}`, uniformly in the test `G` of the curve, for any two periods in range and any two
signs of the bonds. -/
theorem volume_integrated : ∃ R₀ : ℝ, 220 ≤ R₀ ∧ ∀ B : ℝ, ∃ D' : ℝ, ∀ A : ℝ, 0 < A → ∃ C : ℝ,
    0 < C ∧ ∀ (h R P v : ℝ) (l₁ l₂ : ℕ) [NeZero l₁] [NeZero l₂], GapRange h R P l₁ →
    GapRange h R P l₂ → h ≤ 1 / 20 → R₀ ≤ R → |v| + 2 ≤ R → ∀ sg₁ sg₂, IsEdgeSign sg₁ →
    IsEdgeSign sg₂ → StripTail sg₁ h R P v A D' l₁ → StripTail sg₂ h R P v A D' l₂ →
    ∀ (z : ℝ → ℝ) (G : Curve → ℝ), IsEnergyTest v z → IsBLTest G →
      |∫ u, z u * (∫ F, G F ∂curveKernel sg₁ h l₁ u - ∫ F, G F ∂curveKernel sg₂ h l₂ u)| ≤
        C * P ^ (-B) := by
  obtain ⟨R₀, hR₀, H⟩ := volume_one_sided
  obtain ⟨C₁, hC₁, HC⟩ := curveMean_deriv 0
  refine ⟨R₀, hR₀, fun B => ?_⟩
  obtain ⟨D', H⟩ := H B
  refine ⟨D', fun A hA => ?_⟩
  obtain ⟨C, hC, H⟩ := H A hA
  refine ⟨6 * C, by positivity, ?_⟩
  intro h R P v l₁ l₂ _ _ hR₁ hR₂ hh20 hR hv sg₁ sg₂ hsg₁ hsg₂ hf₁ hf₂ z G hz hG
  have hh := hR₁.h_pos
  obtain ⟨m, hm⟩ := integrated_central hh hR₁.h_le
  have hP0 : 0 < P := by linarith [hR₁.R_ge, hR₁.R_le]
  set E := C * P ^ (-B) with hE
  have hE0 : 0 ≤ E := by positivity
  have cont : ∀ {l : ℕ} [NeZero l] {sg : ℝ}, GapRange h R P l → IsEdgeSign sg → ∀ G : Curve → ℝ,
      IsBLTest G → Continuous fun u => ∫ F, G F ∂curveKernel sg h l u := fun hl hs G hG =>
    (HC h R _ (integrated_range hl) _ hs G hG).1.continuous
  have supp : ∀ {z : ℝ → ℝ}, IsEnergyTest v z → HasCompactSupport z := fun hz =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := v - 1) (b := v + 1))
      fun u hu => by
        by_contra h1
        refine hu (hz.supp u (not_le.1 fun h2 => h1 ?_))
        rw [abs_le] at h2; exact ⟨by linarith, by linarith⟩
  have int : ∀ {l : ℕ} [NeZero l] {sg : ℝ}, GapRange h R P l → IsEdgeSign sg → ∀ (z : ℝ → ℝ)
      (G : Curve → ℝ), IsEnergyTest v z → IsBLTest G →
        Integrable fun u => z u * ∫ F, G F ∂curveKernel sg h l u := fun hl hs z G hz hG =>
    (hz.test.lip.continuous.mul (cont hl hs G hG)).integrable_of_hasCompactSupport
      (supp hz).mul_right
  -- one side for nonnegative tests
  have pos : ∀ (z : ℝ → ℝ) (G : Curve → ℝ), IsEnergyTest v z → IsBLTest G → (∀ u, 0 ≤ z u) →
      (∀ F, 0 ≤ G F) → |∫ u, z u * (∫ F, G F ∂curveKernel sg₁ h l₁ u -
        ∫ F, G F ∂curveKernel sg₂ h l₂ u)| ≤ E := by
    intro z G hz hG hz0 hG0
    have a1 := H h R P v l₁ l₂ hR₁ hR₂ hh20 hR hv sg₁ sg₂ hsg₁ hsg₂ hf₁ m hm z G hz hG hz0 hG0
    have a2 := H h R P v l₂ l₁ hR₂ hR₁ hh20 hR hv sg₂ sg₁ hsg₂ hsg₁ hf₂ m hm z G hz hG hz0 hG0
    have hzm := hz.test.lip.continuous.measurable
    rw [integrated_mean hsg₁ hh m hzm hG hz0 hG0,
      integrated_mean hsg₂ hh m hzm hG hz0 hG0] at a1 a2
    have n0 : ∀ {l : ℕ} [NeZero l] (sg u : ℝ), 0 ≤ z u * ∫ F, G F ∂curveKernel sg h l u :=
      fun sg u => mul_nonneg (hz0 u) (integral_nonneg hG0)
    have i1 := int hR₁ hsg₁ z G hz hG
    have i2 := int hR₂ hsg₂ z G hz hG
    rw [← ofReal_integral_eq_lintegral_ofReal i1 (Filter.Eventually.of_forall (n0 sg₁)),
      ← ofReal_integral_eq_lintegral_ofReal i2 (Filter.Eventually.of_forall (n0 sg₂)),
      ← ENNReal.ofReal_add (integral_nonneg (n0 _)) hE0,
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_nonneg (n0 _)) hE0)] at a1 a2
    simp only [mul_sub]
    rw [integral_sub i1 i2, abs_le]
    constructor <;> linarith
  -- general tests of the curve
  have half : ∀ z, IsEnergyTest v z → (∀ u, 0 ≤ z u) →
      |∫ u, z u * (∫ F, G F ∂curveKernel sg₁ h l₁ u - ∫ F, G F ∂curveKernel sg₂ h l₂ u)| ≤
        3 * E := by
    intro z hz hz0
    have b1 := pos z _ hz (integrated_half hG) hz0 fun F => by
      have := (abs_le.1 (hG.bound F)).1; linarith
    have b2 := pos z _ hz integrated_one hz0 fun _ => zero_le_one
    have e : ∀ {l : ℕ} [NeZero l] (sg u : ℝ), ∫ F, G F ∂curveKernel sg h l u =
        2 * ∫ F, (G F + 1) / 2 ∂curveKernel sg h l u -
          ∫ _F : Curve, (1 : ℝ) ∂curveKernel sg h l u := by
      intro l _ sg u
      have := (curveKernel_spec (l := l) sg hh u).1
      have hi : ∀ G : Curve → ℝ, IsBLTest G → Integrable G (curveKernel sg h l u) := fun G hG =>
        Integrable.of_bound hG.lip.continuous.aestronglyMeasurable 1
          (Filter.Eventually.of_forall hG.bound)
      rw [← integral_const_mul,
        ← integral_sub ((hi _ (integrated_half hG)).const_mul 2) (hi _ integrated_one)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun F => ?_)
      simp only; ring
    have i1 : Integrable fun u => z u * (∫ F, (G F + 1) / 2 ∂curveKernel sg₁ h l₁ u -
        ∫ F, (G F + 1) / 2 ∂curveKernel sg₂ h l₂ u) := by
      simp only [mul_sub]
      exact (int hR₁ hsg₁ z _ hz (integrated_half hG)).sub
        (int hR₂ hsg₂ z _ hz (integrated_half hG))
    have i2 : Integrable fun u => z u * (∫ _F : Curve, (1 : ℝ) ∂curveKernel sg₁ h l₁ u -
        ∫ _F : Curve, (1 : ℝ) ∂curveKernel sg₂ h l₂ u) := by
      simp only [mul_sub]
      exact (int hR₁ hsg₁ z _ hz integrated_one).sub (int hR₂ hsg₂ z _ hz integrated_one)
    have e2 : ∫ u, z u * (∫ F, G F ∂curveKernel sg₁ h l₁ u - ∫ F, G F ∂curveKernel sg₂ h l₂ u) =
        2 * (∫ u, z u * (∫ F, (G F + 1) / 2 ∂curveKernel sg₁ h l₁ u -
          ∫ F, (G F + 1) / 2 ∂curveKernel sg₂ h l₂ u)) -
        ∫ u, z u * (∫ _F : Curve, (1 : ℝ) ∂curveKernel sg₁ h l₁ u -
          ∫ _F : Curve, (1 : ℝ) ∂curveKernel sg₂ h l₂ u) := by
      rw [← integral_const_mul, ← integral_sub (i1.const_mul 2) i2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only
      rw [e sg₁ u, e sg₂ u]; ring
    rw [e2]
    rw [abs_le] at *
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have p1 := half _ (integrated_pos hz) fun u => le_max_right _ _
  have p2 := half _ (integrated_pos (integrated_neg hz)) fun u => le_max_right _ _
  have ic : ∀ z, IsEnergyTest v z → Integrable fun u => z u * (∫ F, G F ∂curveKernel sg₁ h l₁ u -
        ∫ F, G F ∂curveKernel sg₂ h l₂ u) := fun z hz => by
    simp only [mul_sub]
    exact (int hR₁ hsg₁ z _ hz hG).sub (int hR₂ hsg₂ z _ hz hG)
  have e3 : ∫ u, z u * (∫ F, G F ∂curveKernel sg₁ h l₁ u - ∫ F, G F ∂curveKernel sg₂ h l₂ u) =
      (∫ u, max (z u) 0 * (∫ F, G F ∂curveKernel sg₁ h l₁ u - ∫ F, G F ∂curveKernel sg₂ h l₂ u)) -
      ∫ u, max (-z u) 0 * (∫ F, G F ∂curveKernel sg₁ h l₁ u -
        ∫ F, G F ∂curveKernel sg₂ h l₂ u) := by
    rw [← integral_sub (ic _ (integrated_pos hz)) (ic _ (integrated_pos (integrated_neg hz)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only
    rw [← sub_mul]
    congr 1
    rcases le_total 0 (z u) with h1 | h1
    · rw [max_eq_left h1, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
  rw [e3]
  rw [abs_le] at *
  constructor <;> linarith [p1.1, p1.2, p2.1, p2.2]

/-! ### The approximate identity -/

/-- A smooth profile on `[-1, 1]` with integral one, and bounds of its derivatives. -/
private theorem integrated_profile : ∃ η : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η ∧
    (∀ x, 0 ≤ η x) ∧ ∫ x, η x = 1 ∧ (∀ n x, 1 < |x| → iteratedDeriv n η x = 0) ∧
      ∀ n, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |iteratedDeriv n η x| ≤ M := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ.normed volume) := φ.contDiff_normed
  have h0 : ∀ n x, 1 < |x| → iteratedDeriv n (φ.normed volume) x = 0 := by
    intro n x hx
    have ho : IsOpen {y : ℝ | 1 < |y|} := isOpen_lt continuous_const continuous_abs
    have he : φ.normed volume =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hx] with y hy
      by_contra hne
      have : y ∈ Function.support (φ.normed volume) := hne
      rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
      exact lt_asymm hy this
    rw [he.iteratedDeriv_eq n]
    simp
  refine ⟨φ.normed volume, hs, φ.nonneg_normed, φ.integral_normed, h0, fun n => ?_⟩
  have hc : Continuous (iteratedDeriv n (φ.normed volume)) :=
    hs.continuous_iteratedDeriv n (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : 1 < |x|
  · rw [h0 n x hx, abs_zero]
    exact le_max_right _ _
  · exact (hM x (abs_le.1 (not_lt.1 hx))).trans (le_max_left _ _)

/-- "Finally test with a smooth approximate identity", §69.4 [ss:limit:4], for one function: a
bound `E` against all tests at `v` and a bound `A` of the derivative of order `m + 1` near `v`
bound the derivative of order `m` at `v`. -/
private theorem integrated_smooth (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : ℝ → ℝ) (v w E A : ℝ),
    ContDiff ℝ (m + 1) f → 0 < w → w ≤ 1 → (∀ z, IsEnergyTest v z → |∫ u, z u * f u| ≤ E) →
    (∀ u, |u - v| ≤ 1 → |iteratedDeriv (m + 1) f u| ≤ A) →
      |iteratedDeriv m f v| ≤ C * (w ^ (m + 2))⁻¹ * E + w * A := by
  obtain ⟨η, hs, hη0, hη1, hsupp, hbd⟩ := integrated_profile
  obtain ⟨M₀, hM₀, b₀⟩ := hbd m
  obtain ⟨M₁, hM₁, b₁⟩ := hbd (m + 1)
  refine ⟨1 + M₀ + M₁, by linarith, fun f v w E A hf hw hw1 hE hA => ?_⟩
  set C := 1 + M₀ + M₁ with hC
  have hC0 : 0 < C := by positivity
  have hi : 0 < w⁻¹ := inv_pos.2 hw
  -- the profile at the scale `w` and its derivatives
  let g : ℕ → ℝ → ℝ := fun n u => w⁻¹ ^ (n + 1) * iteratedDeriv n η (w⁻¹ * (u - v))
  have hg : ∀ n u, HasDerivAt (g n) (g (n + 1) u) u := by
    intro n u
    have h1 : HasDerivAt (iteratedDeriv n η) (iteratedDeriv (n + 1) η (w⁻¹ * (u - v)))
        (w⁻¹ * (u - v)) := by
      rw [iteratedDeriv_succ]
      exact (hs.differentiable_iteratedDeriv n
        (by exact_mod_cast ENat.natCast_lt_top n) _).hasDerivAt
    have h2 : HasDerivAt (fun u => w⁻¹ * (u - v)) w⁻¹ u := by
      simpa using ((hasDerivAt_id u).sub_const v).const_mul w⁻¹
    have h3 := (h1.comp u h2).const_mul (w⁻¹ ^ (n + 1))
    refine h3.congr_deriv ?_
    simp only [g]
    ring
  have hgc : ∀ n, Continuous (g n) := fun n =>
    continuous_iff_continuousAt.2 fun u => (hg n u).continuousAt
  have hgs : ∀ n u, w < |u - v| → g n u = 0 := by
    intro n u hu
    have : 1 < |w⁻¹ * (u - v)| := by
      rw [abs_mul, abs_of_pos hi, ← div_eq_inv_mul, lt_div_iff₀ hw, one_mul]
      exact hu
    simp only [g, hsupp n _ this, mul_zero]
  have hgk : ∀ n, HasCompactSupport (g n) := fun n =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := v - w) (b := v + w))
      fun u hu => by
        by_contra h1
        refine hu (hgs n u (not_le.1 fun h2 => h1 ?_))
        rw [abs_le] at h2
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have int : ∀ n (F : ℝ → ℝ), Continuous F → Integrable fun u => g n u * F u := fun n F hF =>
    ((hgc n).mul hF).integrable_of_hasCompactSupport (hgk n).mul_right
  have hfc : ∀ k ≤ m + 1, Continuous (iteratedDeriv k f) := fun k hk =>
    hf.continuous_iteratedDeriv k (by exact_mod_cast hk)
  have hfd : ∀ k ≤ m, ∀ u, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f u) u := by
    intro k hk u
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_of_le hk) u).hasDerivAt
  -- integration by parts
  have parts : ∀ n k, n + k ≤ m →
      |∫ u, g n u * iteratedDeriv k f u| = |∫ u, g 0 u * iteratedDeriv (n + k) f u| := by
    intro n
    induction n with
    | zero => intro k _; rw [zero_add]
    | succ n ih =>
      intro k hk
      have h1 := integral_mul_deriv_eq_deriv_mul_of_integrable
        (u := g n) (v := iteratedDeriv k f) (u' := g (n + 1)) (v' := iteratedDeriv (k + 1) f)
        (fun u _ => hg n u) (fun u _ => hfd k (by omega) u)
        (int n _ (hfc (k + 1) (by omega))) (int (n + 1) _ (hfc k (by omega)))
        (int n _ (hfc k (by omega)))
      have h2 := ih (k + 1) (by omega)
      rw [h1, abs_neg] at h2
      rw [h2, show n + (k + 1) = n + 1 + k by omega]
  -- the energy test
  have hz : IsEnergyTest v fun u => C⁻¹ * w ^ (m + 2) * g m u := by
    have hpow : ∀ n u, w ^ (n + 1) * g n u = iteratedDeriv n η (w⁻¹ * (u - v)) := fun n u => by
      simp only [g]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hw.ne', one_pow, one_mul]
    have hsmall : ∀ t M : ℝ, |t| ≤ M → M ≤ C → |C⁻¹ * t| ≤ 1 := fun t M h1 h2 => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hC0), ← div_eq_inv_mul, div_le_one hC0]
      exact h1.trans h2
    have hd : ∀ u, HasDerivAt (fun u => C⁻¹ * w ^ (m + 2) * g m u)
        (C⁻¹ * iteratedDeriv (m + 1) η (w⁻¹ * (u - v))) u := fun u => by
      refine ((hg m u).const_mul (C⁻¹ * w ^ (m + 2))).congr_deriv ?_
      rw [← hpow (m + 1) u, mul_assoc]
    refine ⟨⟨fun u => ?_, ?_⟩, fun u hu => ?_⟩
    · have e : C⁻¹ * w ^ (m + 2) * g m u =
          C⁻¹ * (w * iteratedDeriv m η (w⁻¹ * (u - v))) := by
        rw [← hpow m u]
        ring
      rw [e]
      refine hsmall _ M₀ ?_ (by linarith)
      rw [abs_mul, abs_of_pos hw]
      have := mul_le_mul hw1 (b₀ (w⁻¹ * (u - v))) (abs_nonneg _) zero_le_one
      rwa [one_mul] at this
    · refine lipschitzWith_of_nnNorm_deriv_le (fun u => (hd u).differentiableAt) fun u => ?_
      rw [(hd u).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs]
      exact hsmall _ M₁ (b₁ _) (by linarith)
    · rw [hgs m u (hw1.trans_lt hu), mul_zero]
  -- the mean of the derivative of order `m`
  have mean : |∫ u, g 0 u * iteratedDeriv m f u| ≤ C * (w ^ (m + 2))⁻¹ * E := by
    have h1 := hE _ hz
    have e : ∀ u, C⁻¹ * w ^ (m + 2) * g m u * f u = C⁻¹ * w ^ (m + 2) * (g m u * f u) :=
      fun u => mul_assoc _ _ _
    have h2 := parts m 0 le_rfl
    rw [iteratedDeriv_zero, add_zero] at h2
    simp only [e] at h1
    rw [integral_const_mul, abs_mul, h2, abs_of_pos (by positivity)] at h1
    calc |∫ u, g 0 u * iteratedDeriv m f u| = C * (w ^ (m + 2))⁻¹ *
          (C⁻¹ * w ^ (m + 2) * |∫ u, g 0 u * iteratedDeriv m f u|) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  -- the integral of the profile
  have one : ∫ u, g 0 u = 1 := by
    have e : ∀ u, g 0 u = w⁻¹ * η (w⁻¹ * (u - v)) := fun u => by
      simp only [g, zero_add, pow_one, iteratedDeriv_zero]
    simp only [e]
    rw [integral_const_mul, integral_sub_right_eq_self (fun u => η (w⁻¹ * u)) v,
      Measure.integral_comp_mul_left, hη1, inv_inv, abs_of_pos hw, smul_eq_mul, mul_one,
      inv_mul_cancel₀ hw.ne']
  have pos : ∀ u, 0 ≤ g 0 u := fun u => by
    simp only [g, iteratedDeriv_zero]
    exact mul_nonneg (by positivity) (hη0 _)
  have near : ∀ u, |u - v| ≤ w → |iteratedDeriv m f u - iteratedDeriv m f v| ≤ w * A := by
    intro u hu
    have h1 := (convex_Icc (v - 1) (v + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := iteratedDeriv m f) (f' := iteratedDeriv (m + 1) f) (C := A) (x := v) (y := u)
      (fun x _ => (hfd m le_rfl x).hasDerivWithinAt)
      (fun x hx => hA x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
      ⟨by linarith, by linarith⟩
      ⟨by linarith [(abs_le.1 hu).1], by linarith [(abs_le.1 hu).2]⟩
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA v (by simp))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hu hA0)
  have diff : |∫ u, g 0 u * (iteratedDeriv m f u - iteratedDeriv m f v)| ≤ w * A := by
    have h1 := norm_integral_le_of_norm_le (((hgc 0).integrable_of_hasCompactSupport
      (μ := volume) (hgk 0)).mul_const (w * A)) (f := fun u => g 0 u * (iteratedDeriv m f u -
        iteratedDeriv m f v)) (Filter.Eventually.of_forall fun u => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pos u)]
          by_cases hu : |u - v| ≤ w
          · exact mul_le_mul_of_nonneg_left (near u hu) (pos u)
          · rw [hgs 0 u (not_le.1 hu), zero_mul, zero_mul])
    rwa [integral_mul_const, one, one_mul, Real.norm_eq_abs] at h1
  have split : iteratedDeriv m f v = (∫ u, g 0 u * iteratedDeriv m f u) -
      ∫ u, g 0 u * (iteratedDeriv m f u - iteratedDeriv m f v) := by
    have hc := hfc m (by omega)
    simp only [mul_sub]
    rw [integral_sub (int 0 _ hc) (int 0 _ continuous_const), integral_mul_const, one, one_mul,
      sub_sub_cancel]
  rw [split]
  exact (abs_sub _ _).trans (add_le_add mean diff)


/-- "Finally test with a smooth approximate identity", §69.4 [ss:limit:4]: for smooth functions
`p`, `q` whose difference is at most `E` against every test supported in `[v - 1, v + 1]` and whose
derivatives of order `m + 1` are at most `A` there, the derivatives of order `m` at `v` differ by at
most `C (w^{-(m+2)} E + w A)`, for every width `w`. -/
theorem smooth_compare (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (p q : ℝ → ℝ) (v w E A : ℝ),
    ContDiff ℝ (m + 1) p → ContDiff ℝ (m + 1) q → 0 < w → w ≤ 1 →
    (∀ z, IsEnergyTest v z → |∫ u, z u * (p u - q u)| ≤ E) →
    (∀ u, |u - v| ≤ 1 → |iteratedDeriv (m + 1) p u| ≤ A ∧ |iteratedDeriv (m + 1) q u| ≤ A) →
      |iteratedDeriv m p v - iteratedDeriv m q v| ≤ C * (w ^ (-(m + 2 : ℝ)) * E + w * A) := by
  obtain ⟨C, hC, H⟩ := integrated_smooth m
  refine ⟨2 * C, by linarith, fun p q v w E A hp hq hw hw1 hE hA => ?_⟩
  have hd : ∀ k ≤ m + 1, ∀ u, iteratedDeriv k (fun u => p u - q u) u =
      iteratedDeriv k p u - iteratedDeriv k q u := fun k hk u =>
    iteratedDeriv_fun_sub (hp.contDiffAt.of_le (by exact_mod_cast hk))
      (hq.contDiffAt.of_le (by exact_mod_cast hk))
  have h1 := H (fun u => p u - q u) v w E (2 * A) (hp.sub hq) hw hw1 hE fun u hu => by
    rw [hd (m + 1) le_rfl u]
    obtain ⟨a, b⟩ := hA u hu
    exact (abs_sub _ _).trans (by linarith)
  rw [hd m (by omega) v] at h1
  have e : w ^ (-(m + 2 : ℝ)) = (w ^ (m + 2))⁻¹ := by
    rw [Real.rpow_neg hw.le]
    exact_mod_cast congrArg Inv.inv (Real.rpow_natCast w (m + 2))
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA v (by simp)).1
  have hE0 : 0 ≤ E := by
    refine (abs_nonneg _).trans (hE (fun _ => 0) ⟨⟨fun _ => by simp, ?_⟩, fun _ _ => rfl⟩)
    exact (LipschitzWith.const (0 : ℝ)).weaken zero_le
  rw [e]
  have a1 : 0 ≤ C * ((w ^ (m + 2))⁻¹ * E) := by positivity
  have a2 : 1 * (w * A) ≤ C * (w * A) := mul_le_mul_of_nonneg_right hC (by positivity)
  calc _ ≤ _ := h1
    _ ≤ _ := by linarith

end AndersonEdge
