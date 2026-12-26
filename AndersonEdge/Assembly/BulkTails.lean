module

public import Anderson2D.Count.WindowScales
public import AndersonEdge.Count.Tail
public import Anderson2D.Statement.Main
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The counts of the bulk theorem as ratios

The counts of the bulk theorem, in the two conventions of (2.5) [eq:counts], as used in the proof of
Corollary 5 [cor:band].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AndersonEdge

open Anderson2D (bulk scale energyWindow)

/-- The small-radius event of Corollary 5 [cor:band] is Borel in the energy. -/
private theorem bulkTails_measurableSet_le (r : ℕ) (c M : ℝ) :
    MeasurableSet {e | (r : ℝ) ≤ Real.exp (c * scale M e)} := by
  have : Measurable fun e => Real.exp (c * scale M e) := by
    unfold Anderson2D.scale Anderson2D.height; fun_prop
  exact this measurableSet_Ici

/-- The large-radius event of Corollary 5 [cor:band] is Borel in the energy. -/
private theorem bulkTails_measurableSet_lt (r : ℕ) (c M : ℝ) :
    MeasurableSet {e | Real.exp (c * scale M e) < (r : ℝ)} := by
  have : Measurable fun e => Real.exp (c * scale M e) := by
    unfold Anderson2D.scale Anderson2D.height; fun_prop
  exact this measurableSet_Iio

open Classical in
/-- For a simple frame, the sum over states in the window of (2.4) [eq:intensity] is the number of
columns of the frame in the window that pass the test. -/
private theorem bulkTails_torusSum_eq_tally {l : ℕ} [NeZero l] {M : ℝ} {W : Set ℝ}
    {ω v : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ} (h : simpleFrame M ω v U)
    {F : ℝ → ℕ → Prop} {test : ℝ → (Site l → ℂ) → Prop}
    (ht : ∀ e ψ, ∑ y, ‖ψ y‖ ^ 2 = 1 → (test e ψ ↔ F e (torusRadius ψ))) :
    torusSum M W (fun e ψ => Space.ind F e (torusRadius ψ)) ω =
      ENNReal.ofReal (Anderson2D.tally fun j => v j ∈ W ∧ test (v j) fun x => U x j) := by
  rw [torusSum_eq_frame h W (fun e ψ c hc => by simp only [torusRadius_smul ψ hc])]
  have hu : ∀ j, ∑ x, ‖U x j‖ ^ 2 = 1 := fun j => by
    have := congrFun (congrFun h.2.1 j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have h6 : ((∑ x, ‖U x j‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← this]; push_cast
      exact Finset.sum_congr rfl fun x _ => by
        rw [Matrix.conjTranspose_apply, ← Complex.conj_mul']; rfl
    exact_mod_cast h6
  rw [Anderson2D.tally, ENNReal.ofReal_natCast, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ht _ _ (hu j), Space.ind]
  by_cases h1 : v j ∈ W <;> simp [h1]

/-- On a torus, the density bound of the bulk theorem and the two mean ratios of its count clause
give both ratios of (2.5) [eq:counts] for one event, with the loss `M / c`. -/
private theorem bulkTails_torus_one {l : ℕ} [NeZero l] {M c q : ℝ} {W : Set ℝ} (hM : 0 < M)
    (hc : 0 < c) (hcM : 1 ≤ M / c) (hq : 0 ≤ q) {n bad : (Site l → ℝ) → ℝ} {F : ℝ → ℕ → Prop}
    (hF : ∀ r, MeasurableSet {e | F e r})
    (hn : ∀ᵐ ω ∂noiseLaw l, torusSum M W (fun _ _ => 1) ω = ENNReal.ofReal (n ω) ∧ 0 ≤ n ω ∧
      n ω ≤ (l : ℝ) ^ 2 ∧ (n ω = 0 ∨ 1 ≤ n ω))
    (hb : ∀ᵐ ω ∂noiseLaw l,
      torusSum M W (fun e ψ => Space.ind F e (torusRadius ψ)) ω = ENNReal.ofReal (bad ω) ∧
        0 ≤ bad ω ∧ bad ω ≤ n ω)
    (hi : Integrable n (noiseLaw l)) (hd : c / M ≤ (∫ ω, n ω ∂noiseLaw l) / (l : ℝ) ^ 2)
    (ht : Anderson2D.tailBound n bad q) :
    (Space.torus l (NeZero.pos l)).BothTail M W F (M / c * q) := by
  obtain ⟨i1, i2, t1, t2⟩ := ht
  change Integrable bad (noiseLaw l) at i1
  change Integrable (fun ω => bad ω / max (n ω) 1) (noiseLaw l) at i2
  change (∫ ω, bad ω ∂noiseLaw l) / (∫ ω, n ω ∂noiseLaw l) ≤ q at t1
  change ∫ ω, bad ω / max (n ω) 1 ∂noiseLaw l ≤ q at t2
  have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
  have hl : (0 : ℝ) < (l : ℝ) ^ 2 := by have := NeZero.pos l; positivity
  have hpos : 0 < ∫ ω, n ω ∂noiseLaw l := by
    have := (div_pos hc hM).trans_le hd
    exact (div_pos_iff_of_pos_right hl).1 this
  constructor
  · intro hJ hv
    rw [Space.intensityTail_iff _ hM hJ hv hF]
    change (∫⁻ ω, _ ∂noiseLaw l) / _ ≤ _ * ((∫⁻ ω, _ ∂noiseLaw l) / _)
    rw [lintegral_congr_ae (hb.mono fun ω h => h.1), lintegral_congr_ae (hn.mono fun ω h => h.1),
      ← ofReal_integral_eq_lintegral_ofReal i1 (hb.mono fun ω h => h.2.1),
      ← ofReal_integral_eq_lintegral_ofReal hi (hn.mono fun ω h => h.2.1), ← mul_div_assoc]
    refine ENNReal.div_le_div_right ?_ _
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (((div_le_iff₀ hpos).1 t1).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hq hcM) hpos.le
  · intro hJ hv
    rw [Space.condTail_iff hM hJ.measurableSet hv]
    have e1 : ∫⁻ ω, torusSum (l := l) M W (fun e ψ => Space.ind F e (torusRadius ψ)) ω /
        torusSum (l := l) M W (fun _ _ => 1) ω ∂noiseLaw l =
        ENNReal.ofReal (∫ ω, bad ω / max (n ω) 1 ∂noiseLaw l) := by
      rw [ofReal_integral_eq_lintegral_ofReal i2]
      · refine lintegral_congr_ae ?_
        filter_upwards [hn, hb] with ω h1 h2
        rw [h1.1, h2.1]
        rcases h1.2.2.2 with h0 | h0
        · have : bad ω = 0 := le_antisymm (h0 ▸ h2.2.2) h2.2.1
          simp [this]
        · rw [max_eq_left h0, ENNReal.ofReal_div_of_pos (by linarith)]
      · filter_upwards [hb] with ω h using div_nonneg h.2.1 (by positivity)
    rw [e1]
    have hP : ENNReal.ofReal (c / M) ≤ noiseLaw l {ω | torusSum M W (fun _ _ => 1) ω ≠ 0} := by
      have h1 : ENNReal.ofReal (∫ ω, n ω ∂noiseLaw l) ≤
          ENNReal.ofReal ((l : ℝ) ^ 2) * noiseLaw l {ω | torusSum M W (fun _ _ => 1) ω ≠ 0} := by
        rw [ofReal_integral_eq_lintegral_ofReal hi (hn.mono fun ω h => h.2.1)]
        calc _ ≤ ∫⁻ ω, {ω | torusSum M W (fun _ _ => 1) ω ≠ 0}.indicator
              (fun _ => ENNReal.ofReal ((l : ℝ) ^ 2)) ω ∂noiseLaw l := by
              refine lintegral_mono_ae ?_
              filter_upwards [hn] with ω h
              by_cases h0 : torusSum M W (fun _ _ => 1) ω = 0
              · rw [← h.1, h0]; exact zero_le
              · rw [Set.indicator_of_mem h0]; exact ENNReal.ofReal_le_ofReal h.2.2.1
          _ ≤ _ := lintegral_indicator_const_le _ _
      have h2 : ENNReal.ofReal ((l : ℝ) ^ 2) * ENNReal.ofReal (c / M) ≤
          ENNReal.ofReal ((l : ℝ) ^ 2) * noiseLaw l {ω | torusSum M W (fun _ _ => 1) ω ≠ 0} := by
        refine le_trans ?_ h1
        rw [← ENNReal.ofReal_mul hl.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ hl] at hd; linarith
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hl).ne' ENNReal.ofReal_ne_top).1 h2
    calc _ ≤ ENNReal.ofReal (M / c * q * (c / M)) := by
          refine ENNReal.ofReal_le_ofReal (t2.trans (le_of_eq ?_)); field_simp
      _ = ENNReal.ofReal (M / c * q) * ENNReal.ofReal (c / M) := ENNReal.ofReal_mul (by positivity)
      _ ≤ _ := mul_le_mul_right hP _

/-- On a torus, the count clause of the bulk theorem gives both ratios of (2.5) [eq:counts], with
the loss `M / c` of the division by `P(n > 0)`, in the proof of Corollary 5 [cor:band]. -/
theorem bothTail_of_countBound {l : ℕ} [NeZero l] {M E cLow cHigh c C : ℝ} (hM : 1 < M)
    (hc : 0 < c) (hC : 0 < C) (h : Anderson2D.countBound l M 1 E cLow cHigh c C) :
    (Space.torus l (NeZero.pos l)).BothTail M (energyWindow M 1 E)
        (fun e r => (r : ℝ) ≤ Real.exp (cLow * scale M e))
        (M / c * (C * Real.exp (-c * scale M E))) ∧
      (Space.torus l (NeZero.pos l)).BothTail M (energyWindow M 1 E)
        (fun e r => Real.exp (cHigh * scale M e) < r)
        (M / c * (C * Real.exp (-Real.exp (c * scale M E)))) := by
  obtain ⟨N, hN, hi, ⟨hd, -⟩, hs, hg⟩ := h
  change Integrable (fun ω => (N ω).total) (noiseLaw l) at hi
  change ∀ᵐ ω ∂noiseLaw l, (∃ v U, simpleFrame M ω v U) ∧
    ∀ v U, simpleFrame M ω v U → N ω = Anderson2D.frameCounts M 1 E cLow cHigh v U at hN
  have hM0 : 0 < M := by linarith
  have hl : (0 : ℝ) < (l : ℝ) ^ 2 := by have := NeZero.pos l; positivity
  have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
  have hh : 1 ≤ Anderson2D.height M E := Anderson2D.one_le_height M E
  have hd' : c / M ≤ (∫ ω, (N ω).total ∂noiseLaw l) / (l : ℝ) ^ 2 := by
    refine le_trans ?_ hd
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hc.le (one_le_pow₀ hh)) hM0.le
  have hnn : ∀ p : Site l → Prop, Anderson2D.tally p = 0 ∨ 1 ≤ Anderson2D.tally p := fun p => by
    unfold Anderson2D.tally
    classical
    generalize Finset.card _ = k
    rcases Nat.eq_zero_or_pos k with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have hn : ∀ᵐ ω ∂noiseLaw l, torusSum M (energyWindow M 1 E) (fun _ _ => 1) ω =
      ENNReal.ofReal ((N ω).total) ∧ 0 ≤ (N ω).total ∧ (N ω).total ≤ (l : ℝ) ^ 2 ∧
        ((N ω).total = 0 ∨ 1 ≤ (N ω).total) := by
    filter_upwards [hN] with ω ⟨⟨v, U, hvU⟩, hω⟩
    have hb := Anderson2D.frameCounts_bounds M 1 E cLow cHigh v U
    have ht := bulkTails_torusSum_eq_tally (W := energyWindow M 1 E) hvU (F := fun _ _ => True)
      (test := fun _ _ => True) (fun _ _ _ => Iff.rfl)
    rw [hω v U hvU]
    refine ⟨?_, hb.1.trans hb.2.1, hb.2.2.2.2, hnn _⟩
    simpa [Space.ind, Anderson2D.frameCounts] using ht
  have hcM : 1 ≤ M / c := by
    rw [one_le_div hc]
    have h2 : ∫ ω, (N ω).total ∂noiseLaw l ≤ (l : ℝ) ^ 2 := by
      have := integral_mono_ae hi (integrable_const ((l : ℝ) ^ 2)) (hn.mono fun ω h => h.2.2.1)
      simpa using this
    have := hd'.trans ((div_le_one hl).2 h2)
    rwa [div_le_one hM0] at this
  have hq1 : 0 ≤ C * Real.exp (-c * scale M E) := by positivity
  have hq2 : 0 ≤ C * Real.exp (-Real.exp (c * scale M E)) := by positivity
  constructor
  · refine bulkTails_torus_one (n := fun ω => (N ω).total) (bad := fun ω => (N ω).small)
      hM0 hc hcM hq1 (fun r => bulkTails_measurableSet_le r _ _) hn ?_ hi hd' hs
    filter_upwards [hN] with ω ⟨⟨v, U, hvU⟩, hω⟩
    have hb := Anderson2D.frameCounts_bounds M 1 E cLow cHigh v U
    have key := bulkTails_torusSum_eq_tally (W := energyWindow M 1 E) hvU
      (F := fun e r => (r : ℝ) ≤ Real.exp (cLow * scale M e))
      (test := fun e ψ => halfMassWithin ψ (Real.exp (cLow * scale M e))) fun e ψ hu => by
        have := (torusRadius_tests hu (Real.exp (cLow * scale M e))).2.not
        rw [not_lt, not_not] at this; exact this.symm
    simp only [hω v U hvU]
    exact ⟨key, hb.1, hb.2.1⟩
  · refine bulkTails_torus_one (n := fun ω => (N ω).total) (bad := fun ω => (N ω).large)
      hM0 hc hcM hq2 (fun r => bulkTails_measurableSet_lt r _ _) hn ?_ hi hd' hg
    filter_upwards [hN] with ω ⟨⟨v, U, hvU⟩, hω⟩
    have hb := Anderson2D.frameCounts_bounds M 1 E cLow cHigh v U
    have key := bulkTails_torusSum_eq_tally (W := energyWindow M 1 E) hvU
      (F := fun e r => Real.exp (cHigh * scale M e) < r)
      (test := fun e ψ => ¬halfMassWithin ψ (Real.exp (cHigh * scale M e)))
      fun e ψ hu => (torusRadius_tests hu _).2.symm
    simp only [hω v U hvU]
    exact ⟨key, hb.2.2.1, hb.2.2.2.1⟩

/-- On the plane, one inequality between the anchored counts of the bulk theorem gives the first
ratio of (2.5) [eq:counts] for the event that the test expresses. -/
private theorem bulkTails_plane_one {M E q : ℝ} (hM : 1 < M) {F : ℝ → ℕ → Prop}
    (hF : ∀ r, MeasurableSet {e | F e r}) {test : ℝ → (Plane → ℂ) → Prop}
    (ht : ∀ e ψ, IsUnitVec ψ → (test e ψ ↔ F e (planeRadius ψ)))
    (h : ∫⁻ ω, Anderson2D.anchoredCount M (energyWindow M 1 E) test ω ∂planeLaw ≤
      ENNReal.ofReal q *
        ∫⁻ ω, Anderson2D.anchoredCount M (energyWindow M 1 E) (fun _ _ => True) ω ∂planeLaw) :
    Space.plane.BothTail M (energyWindow M 1 E) F q := by
  refine ⟨fun hJ hv => ?_, fun _ _ => trivial⟩
  have hM0 : 0 < M := by linarith
  rw [Space.intensityTail_iff _ hM0 hJ hv hF, Space.intensity_ind_eq_anchoredCount hM0 hJ hF]
  have e1 : ∀ ω, Anderson2D.anchoredCount M (energyWindow M 1 E) (fun e ψ => F e (planeRadius ψ)) ω
      = Anderson2D.anchoredCount M (energyWindow M 1 E) test ω := fun ω => by
    unfold Anderson2D.anchoredCount
    congr! 5 with e
    refine exists_congr fun ψ => ?_
    refine and_congr_right fun _ => and_congr_right fun hu => and_congr_right fun _ => ?_
    exact (ht e ψ hu).symm
  simp_rw [e1]
  refine h.trans (mul_le_mul_right ?_ _)
  have := Space.intensity_ind_eq_anchoredCount (F := fun _ _ => True) hM0 hJ (fun _ => .const _)
  rw [← this]
  have h2 := Space.intensity_le_total .plane hM0 hJ (w := fun _ => 1) measurable_const
  have h3 : (Space.ind fun _ _ => True) = fun _ _ => 1 := by funext; simp [Space.ind]
  rw [h3]; exact h2

/-- On the plane, the count clause of the bulk theorem gives the first ratio of (2.5) [eq:counts],
in the proof of Corollary 5 [cor:band]. Pure point spectrum is not used. -/
theorem bothTail_of_planeCountBound {M E cLow cHigh c C : ℝ} (hM : 1 < M)
    (h : Anderson2D.planeCountBound M 1 E cLow cHigh c C) :
    Space.plane.BothTail M (energyWindow M 1 E)
        (fun e r => (r : ℝ) ≤ Real.exp (cLow * scale M e)) (C * Real.exp (-c * scale M E)) ∧
      Space.plane.BothTail M (energyWindow M 1 E)
        (fun e r => Real.exp (cHigh * scale M e) < r)
        (C * Real.exp (-Real.exp (c * scale M E))) := by
  obtain ⟨-, -, -, -, -, h1, h2⟩ := h
  exact ⟨bulkTails_plane_one hM (fun r => bulkTails_measurableSet_le r _ _)
      (fun e ψ hu => planeHalfMassWithin_iff_radius_le hu _) h1,
    bulkTails_plane_one hM (fun r => bulkTails_measurableSet_lt r _ _)
      (fun e ψ hu => (planeRadius_tests hu _).2.symm) h2⟩

/-- The bulk theorem at the margin `κ`, window constant one and side exponent one, in both
conventions of (2.5) [eq:counts] and on both spaces, as used for Corollary 5 [cor:band]. -/
theorem bulk_tails (h : Anderson2D.BulkTheorem) {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) :
    ∃ cLow cHigh c C M₀ : ℝ, 0 < cLow ∧ cLow < cHigh ∧ 0 < c ∧ 0 < C ∧ 1 < M₀ ∧
      ∀ M : ℝ, M₀ ≤ M →
        (∀ E ∈ bulk κ, ∀ X : Space, X.SideGE (Real.exp (scale M E)) →
          X.BothTail M (energyWindow M 1 E) (fun e r => (r : ℝ) ≤ Real.exp (cLow * scale M e))
              (C * (M * Real.exp (-c * scale M E))) ∧
            X.BothTail M (energyWindow M 1 E) (fun e r => Real.exp (cHigh * scale M e) < r)
              (C * (M * Real.exp (-Real.exp (c * scale M E))))) ∧
        ∀ᵐ ω ∂planeLaw, PurePointOn (bulk κ) (planeKernel M ω) := by
  obtain ⟨cl, ch, c, C, C₀, M₀, h1, h2, h3, h4, -, h6, H⟩ := h κ 1 1 hκ hκ4 one_pos one_pos
  refine ⟨cl, ch, c, max C (C / c), M₀, h1, h2, h3, lt_max_of_lt_left h4, h6, fun M hM => ?_⟩
  obtain ⟨H1, -, -, μ, Hμ, -, Hs, H2⟩ := H M hM
  have hM1 : 1 < M := h6.trans_le hM
  have hM0 : 0 < M := by linarith
  refine ⟨fun E hE X hX => ?_, ?_⟩
  · cases X with
    | plane =>
      obtain ⟨T1, T2⟩ := bothTail_of_planeCountBound hM1 (H2 E hE)
      have hk : ∀ t : ℝ, C * Real.exp t ≤ max C (C / c) * (M * Real.exp t) := fun t => by
        have : Real.exp t ≤ M * Real.exp t := le_mul_of_one_le_left (Real.exp_pos t).le hM1.le
        exact mul_le_mul (le_max_left _ _) this (Real.exp_pos t).le (h4.le.trans (le_max_left _ _))
      exact ⟨T1.mono hM0 (fun r => bulkTails_measurableSet_le r _ _) (fun _ _ _ h => h) (hk _),
        T2.mono hM0 (fun r => bulkTails_measurableSet_lt r _ _) (fun _ _ _ h => h) (hk _)⟩
    | torus l hl =>
      have : NeZero l := ⟨hl.ne'⟩
      obtain ⟨T1, T2⟩ := bothTail_of_countBound hM1 h3 h4 (H1 E hE l (by rw [one_mul]; exact hX))
      have hk : ∀ t : ℝ, M / c * (C * Real.exp t) ≤ max C (C / c) * (M * Real.exp t) := fun t => by
        have e : M / c * (C * Real.exp t) = C / c * (M * Real.exp t) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      exact ⟨T1.mono hM0 (fun r => bulkTails_measurableSet_le r _ _) (fun _ _ _ h => h) (hk _),
        T2.mono hM0 (fun r => bulkTails_measurableSet_lt r _ _) (fun _ _ _ h => h) (hk _)⟩
  · filter_upwards [Hμ, Hs] with ω h1 h2
    rw [← Anderson2D.isSpectralKernel_unique h1 (planeKernel_spec M ω)]
    exact h2.1

end AndersonEdge
