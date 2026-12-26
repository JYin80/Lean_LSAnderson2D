module

public import AndersonEdge.Cumul.Close

/-!
# The mean count of a window

The window `±(4 + δ + λ² J)` in the linear coordinate and the subtraction of the two endpoints of
`s - J`, §74 [pow:sec].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- In the linear coordinate of §9 [density] the window `±(4 + δ + λ² J)` is `s - J`, with
`s = c_λ - δ/λ²`, for both signs; it is again an interval, §74 [pow:sec]. -/
theorem freeWindow_coord {sg lam δ : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) (J : Set ℝ) :
    (∀ E, E ∈ freeWindow sg lam δ J ↔ edgeShift lam - δ / lam ^ 2 - edgeCoord sg lam E ∈ J) ∧
      (J.OrdConnected → (freeWindow sg lam δ J).OrdConnected) := by
  have hl2 : lam ^ 2 ≠ 0 := by positivity
  have hs : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have key : ∀ E, E ∈ freeWindow sg lam δ J ↔
      edgeShift lam - δ / lam ^ 2 - edgeCoord sg lam E ∈ J := fun E => by
    have h1 : edgeShift lam - δ / lam ^ 2 - edgeCoord sg lam E =
        (lam ^ 2)⁻¹ * (sg * E - 4 - δ) := by
      rw [edgeCoord, invDisorder, shiftedEdge]; field_simp; ring
    rw [h1]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have : (lam ^ 2)⁻¹ * (sg * (sg * (4 + δ + lam ^ 2 * t)) - 4 - δ) = t := by
        rw [← mul_assoc, hs]; field_simp; ring
      rwa [this]
    · intro h
      refine ⟨_, h, ?_⟩
      have : lam ^ 2 * ((lam ^ 2)⁻¹ * (sg * E - 4 - δ)) = sg * E - 4 - δ := by field_simp
      have h5 : sg * (4 + δ + (sg * E - 4 - δ)) = E := by linear_combination E * hs
      simpa only [this] using h5
  refine ⟨key, fun hJ => ⟨fun x hx y hy z hz => ?_⟩⟩
  rw [key] at hx hy ⊢
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  rcases hsg with rfl | rfl
  · refine hJ.out hx hy ⟨?_, ?_⟩ <;> · unfold edgeCoord; nlinarith [hz.1, hz.2]
  · refine hJ.out hy hx ⟨?_, ?_⟩ <;> · unfold edgeCoord; nlinarith [hz.1, hz.2]

/-- An interval of positive length is, up to its endpoints, an open interval, §74 [pow:sec]. -/
theorem exists_ends {B : ℝ} {J : Set ℝ} (hJB : J ⊆ Set.Icc (-B) B) (hJ : J.OrdConnected)
    (hv : 0 < volume J) : ∃ a b : ℝ, -B ≤ a ∧ a < b ∧ b ≤ B ∧ Set.Ioo a b ⊆ J ∧
      J ⊆ Set.Icc a b ∧ (volume J).toReal = b - a := by
  have hne : J.Nonempty := nonempty_of_measure_ne_zero hv.ne'
  have hb : BddBelow J := ⟨-B, fun x hx => (hJB hx).1⟩
  have ha : BddAbove J := ⟨B, fun x hx => (hJB hx).2⟩
  have h1 : J ⊆ Set.Icc (sInf J) (sSup J) := fun x hx => ⟨csInf_le hb hx, le_csSup ha hx⟩
  have h2 : Set.Ioo (sInf J) (sSup J) ⊆ J := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne hx.1
    obtain ⟨z, hz, hxz⟩ := exists_lt_of_lt_csSup hne hx.2
    exact hJ.out hy hz ⟨hyx.le, hxz.le⟩
  have h3 : volume J = ENNReal.ofReal (sSup J - sInf J) := le_antisymm
    ((measure_mono h1).trans_eq Real.volume_Icc) (Real.volume_Ioo.symm.trans_le (measure_mono h2))
  have h4 : 0 < sSup J - sInf J := by rwa [h3, ENNReal.ofReal_pos] at hv
  exact ⟨sInf J, sSup J, le_csInf hne fun x hx => (hJB hx).1, by linarith,
    csSup_le hne fun x hx => (hJB hx).2, h2, h1, by rw [h3, ENNReal.toReal_ofReal h4.le]⟩

/-- The mean count of the window is the difference of the cumulative counts at the two endpoints of
`s - J`; the factor `λ²` is the one of (74.1) [pow:count]. The endpoints carry no mass. -/
theorem window_total (X : Space) {sg lam δ a b : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam)
    {J : Set ℝ} (hab : a < b) (hJ : Set.Ioo a b ⊆ J) (hJ' : J ⊆ Set.Icc a b) :
    cumCount X sg lam (edgeShift lam - δ / lam ^ 2 - a) =
      ENNReal.ofReal (invDisorder lam) *
          X.total (invDisorder lam) (freeWindow sg lam δ J) (fun _ => 1) +
        cumCount X sg lam (edgeShift lam - δ / lam ^ 2 - b) := by
  obtain ⟨μ, hμ, hμ1, hac⟩ := edgeTotal_measure X hsg hlam
  set s := edgeShift lam - δ / lam ^ 2 with hs
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  -- The window in the linear coordinate.
  have hord : J.OrdConnected := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    rcases eq_or_lt_of_le (hJ' hx).1 with h | h
    · rcases eq_or_lt_of_le hz.1 with h1 | h1
      · rwa [← h1]
      rcases eq_or_lt_of_le hz.2 with h2 | h2
      · rwa [h2]
      exact hJ ⟨h.trans_lt h1, h2.trans_le (hJ' hy).2⟩
    · rcases eq_or_lt_of_le hz.2 with h2 | h2
      · rwa [h2]
      exact hJ ⟨h.trans_le hz.1, h2.trans_le (hJ' hy).2⟩
  have hW : MeasurableSet (freeWindow sg lam δ J) :=
    ((freeWindow_coord hsg hlam J).2 hord).measurableSet
  have hJm : MeasurableSet {v : ℝ | s - v ∈ J} := hord.measurableSet.preimage (by fun_prop)
  have h1 : ENNReal.ofReal (invDisorder lam) *
      X.total (invDisorder lam) (freeWindow sg lam δ J) (fun _ => 1) = μ {v | s - v ∈ J} := by
    have h2 : edgeTotal X sg lam ({v : ℝ | s - v ∈ J}.indicator 1) = μ {v | s - v ∈ J} := by
      rw [hμ _ (measurable_one.indicator hJm), lintegral_indicator_one hJm]
    rw [← h2, edgeTotal]
    refine congrArg (ENNReal.ofReal (invDisorder lam) * ·) ?_
    obtain ⟨ρ, hρ, -, hX⟩ := X.exists_density hM
    have hc : Measurable (edgeCoord sg lam) := by unfold edgeCoord; fun_prop
    have h4 := hX _ _ MeasurableSet.univ ((measurable_one.indicator hJm).comp hc)
    simp only [Function.comp_def] at h4
    rw [hX _ _ hW measurable_const, h4, Measure.restrict_univ, ← lintegral_indicator hW]
    refine lintegral_congr fun E => ?_
    have := (freeWindow_coord (δ := δ) hsg hlam J).1 E
    by_cases hE : E ∈ freeWindow sg lam δ J
    · have h3 : edgeCoord sg lam E ∈ {v : ℝ | s - v ∈ J} := this.1 hE
      simp [hE, h3]
    · have h3 : edgeCoord sg lam E ∉ {v : ℝ | s - v ∈ J} := fun h => hE (this.2 h)
      simp [hE, h3]
  have hF : ∀ v, cumCount X sg lam v = μ (Set.Iic v) := fun v => by
    rw [cumCount, hμ _ (measurable_one.indicator measurableSet_Iic),
      lintegral_indicator_one measurableSet_Iic]
  rw [h1, hF, hF]
  -- The endpoints carry no mass.
  have h0 : ∀ x : ℝ, μ {x} = 0 := fun x => hac Real.volume_singleton
  have hd : Disjoint {v : ℝ | s - v ∈ J} (Set.Iio (s - b)) := by
    refine Set.disjoint_left.2 fun v hv hv' => ?_
    have := (hJ' hv).2
    have : v < s - b := hv'
    linarith
  have h2 : μ (Set.Iio (s - b)) = μ (Set.Iic (s - b)) := by
    rw [← Set.Iio_union_right]
    exact le_antisymm (measure_mono Set.subset_union_left)
      ((measure_union_le _ _).trans_eq (by rw [h0, add_zero]))
  rw [← h2, ← measure_union hd measurableSet_Iio]
  refine le_antisymm ?_ (measure_mono ?_)
  · have h3 : Set.Iic (s - a) ⊆ ({v : ℝ | s - v ∈ J} ∪ Set.Iio (s - b)) ∪ ({s - a} ∪ {s - b}) := by
      intro v hv
      rcases lt_trichotomy v (s - b) with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
      · rcases eq_or_lt_of_le (show v ≤ s - a from hv) with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inl (Or.inl (hJ ⟨by linarith, by linarith⟩))
    refine (measure_mono h3).trans ((measure_union_le _ _).trans_eq ?_)
    rw [measure_union_null (h0 _) (h0 _), add_zero]
  · rintro v (hv | hv)
    · have := (hJ' hv).1
      exact Set.mem_Iic.2 (by linarith)
    · have : v < s - b := hv
      exact Set.mem_Iic.2 (by linarith)

/-- The integral of the density over `s - J` is the difference of `F` at the two endpoints,
§74 [pow:sec]. -/
theorem density_total {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) (s : ℝ) {a b : ℝ} {J : Set ℝ}
    (hab : a < b) (hJ : Set.Ioo a b ⊆ J) (hJ' : J ⊆ Set.Icc a b) :
    0 ≤ (∫ t in J, ρ (s - t)) ∧
      cumDensity ρ (s - a) = ENNReal.ofReal (∫ t in J, ρ (s - t)) + cumDensity ρ (s - b) := by
  obtain ⟨hb, -, -⟩ := cumDensity_shift hρ
  have hc : Continuous ρ := continuousOn_univ.1 (edgeDensity_shape hρ).2.1.continuousOn
  have h0 : 0 ≤ ∫ t in J, ρ (s - t) := integral_nonneg fun t => (hb _).1
  refine ⟨h0, ?_⟩
  have hJv : volume J ≤ volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo, ← Real.volume_Icc]; exact measure_mono hJ'
  have hJab : Set.Ioo a b =ᵐ[volume] J := ae_eq_of_subset_of_measure_ge hJ hJv
    measurableSet_Ioo.nullMeasurableSet (hJv.trans_lt (by simp)).ne
  have h1 : ∫ t in J, ρ (s - t) = ∫ t in a..b, ρ (s - t) := by
    rw [intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set hJab,
      setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [h1, intervalIntegral.integral_comp_sub_left (fun x => ρ x) s,
    intervalIntegral.integral_of_le (by linarith), ofReal_integral_eq_lintegral_ofReal
      (hc.integrableOn_Ioc) (ae_of_all _ fun x => (hb x).1), cumDensity, cumDensity,
    ← lintegral_union measurableSet_Iic (Set.disjoint_left.2 fun x hx hx' => by
      have := hx.1; have : x ≤ s - b := hx'; linarith)]
  rw [Set.union_comm, Set.Iic_union_Ioc_eq_Iic (by linarith)]

/-- The average of the density over `s - J` tends to `1/(4π)`, uniformly in the interval `J`,
§74 [pow:sec]. -/
theorem density_average {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ J ⊆ Set.Icc (-B) B, J.OrdConnected → 0 < volume J →
      |(∫ t in J, ρ (s - t)) / (volume J).toReal - 1 / (4 * Real.pi)| ≤ ε := by
  obtain ⟨hb, -, -⟩ := cumDensity_shift hρ
  have hc : Continuous ρ := continuousOn_univ.1 (edgeDensity_shape hρ).2.1.continuousOn
  obtain ⟨x₀, h1⟩ := Filter.eventually_atTop.1
    ((edgeDensity_shape hρ).2.2.2.1.eventually (Metric.closedBall_mem_nhds _ hε))
  refine ⟨max 2 (x₀ + B), lt_of_lt_of_le one_lt_two (le_max_left _ _), ?_⟩
  intro s hs J hJB hJ hv
  have hs' := (le_max_right _ _).trans hs
  obtain ⟨a, b, -, hab, -, -, hJ', hvol⟩ := exists_ends hJB hJ hv
  have hw0 : 0 < (volume J).toReal := by rw [hvol]; linarith
  have hfin : volume J < ∞ := lt_top_iff_ne_top.2 fun h => by simp [h] at hw0
  have hint : IntegrableOn (fun t => ρ (s - t)) J :=
    ((hc.comp (by fun_prop : Continuous fun t : ℝ => s - t)).integrableOn_Icc (a := a)
      (b := b)).mono_set hJ'
  have h2 : ∫ t in J, (ρ (s - t) - 1 / (4 * Real.pi)) =
      (∫ t in J, ρ (s - t)) - 1 / (4 * Real.pi) * (volume J).toReal := by
    rw [integral_sub hint (integrableOn_const hfin.ne)]
    simp [mul_comm, Measure.real]
  have h3 : ‖∫ t in J, (ρ (s - t) - 1 / (4 * Real.pi))‖ ≤ ε * (volume J).toReal := by
    refine norm_setIntegral_le_of_norm_le_const hfin fun t ht => ?_
    have := h1 (s - t) (by linarith [(hJB ht).2])
    rwa [Real.dist_eq] at this
  rw [h2, Real.norm_eq_abs] at h3
  have h4 : (∫ t in J, ρ (s - t)) / (volume J).toReal - 1 / (4 * Real.pi) =
      ((∫ t in J, ρ (s - t)) - 1 / (4 * Real.pi) * (volume J).toReal) / (volume J).toReal := by
    field_simp
  rw [h4, abs_div, abs_of_pos hw0, div_le_iff₀ hw0]
  exact h3

/-- The normalized mean of (74.1) [pow:count] differs from the average of the density over `s - J`
by `O(e^{-c√s}/w)`, for every interval `J` in `[-B, B]`, §74 [pow:sec]. -/
theorem window_mean : ∃ c : ℝ, 0 < c ∧ ∀ B : ℝ, 0 < B → ∃ C s₀ : ℝ, 0 < C ∧ 1 < s₀ ∧
    ∀ ρ : ℝ → ℝ, IsEdgeDensity ρ → ∀ lam δ : ℝ, 0 < lam → lam < 1 → 0 ≤ δ →
      s₀ ≤ edgeShift lam - δ / lam ^ 2 → ∀ sg, IsEdgeSign sg → ∀ J ⊆ Set.Icc (-B) B,
      J.OrdConnected → 0 < volume J → ∀ X : Space, X.SideGE (lam ^ (-3 : ℤ)) →
        |(X.total (invDisorder lam) (freeWindow sg lam δ J) fun _ => 1).toReal /
            (lam ^ 2 * (volume J).toReal) -
          (∫ t in J, ρ (edgeShift lam - δ / lam ^ 2 - t)) / (volume J).toReal| ≤
            C * Real.exp (-(c * Real.sqrt (edgeShift lam - δ / lam ^ 2))) / (volume J).toReal := by
  obtain ⟨c, hc, h⟩ := cumulative_close
  refine ⟨c, hc, fun B hB => ?_⟩
  obtain ⟨C, s₀, hC, hs₀, h⟩ := h B hB
  refine ⟨2 * C, s₀, by positivity, hs₀, ?_⟩
  intro ρ hρ lam δ hl hl1 hδ hs sg hsg J hJB hJ hv X hX
  obtain ⟨a, b, ha, hab, hb, hJ1, hJ2, hvol⟩ := exists_ends hJB hJ hv
  have hw0 : 0 < (volume J).toReal := by rw [hvol]; linarith
  set s := edgeShift lam - δ / lam ^ 2 with hsd
  have hsc : s ≤ edgeShift lam := by
    have : 0 ≤ δ / lam ^ 2 := by positivity
    linarith
  set e := C * Real.exp (-(c * Real.sqrt s)) with he
  have he0 : 0 ≤ e := by positivity
  have ka := h ρ hρ lam s hl hl1 hs hsc sg hsg X hX (s - a) (abs_le.2 ⟨by linarith, by linarith⟩)
  have kb := h ρ hρ lam s hl hl1 hs hsc sg hsg X hX (s - b) (abs_le.2 ⟨by linarith, by linarith⟩)
  have h1 := window_total (δ := δ) X hsg hl hab hJ1 hJ2
  obtain ⟨hi0, h2⟩ := density_total hρ s hab hJ1 hJ2
  rw [← hsd] at h1
  obtain ⟨-, hFfin, -⟩ := cumDensity_shift hρ
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hT : X.total (invDisorder lam) (freeWindow sg lam δ J) (fun _ => 1) ≠ ∞ :=
    ((X.total_le_one _ _).trans_lt ENNReal.one_lt_top).ne
  set T := X.total (invDisorder lam) (freeWindow sg lam δ J) (fun _ => 1)
  have hCfin : cumCount X sg lam (s - b) ≠ ∞ :=
    (kb.1.trans_lt (ENNReal.add_lt_top.2 ⟨(hFfin _).lt_top, ENNReal.ofReal_lt_top⟩)).ne
  -- The four quantities as real numbers.
  obtain ⟨x, hx0, hx⟩ : ∃ x : ℝ, 0 ≤ x ∧ cumCount X sg lam (s - b) = ENNReal.ofReal x :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hCfin).symm⟩
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 ≤ y ∧ cumDensity ρ (s - b) = ENNReal.ofReal y :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (hFfin _)).symm⟩
  have hT0 : 0 ≤ T.toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_mul hM.le, hx,
    ← ENNReal.ofReal_add (by positivity) hx0] at h1
  rw [hy, ← ENNReal.ofReal_add hi0 hy0] at h2
  rw [h1, h2, ← ENNReal.ofReal_add (by positivity) he0,
    ← ENNReal.ofReal_add (by positivity) he0, ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at ka
  rw [hx, hy, ← ENNReal.ofReal_add (by positivity) he0,
    ← ENNReal.ofReal_add (by positivity) he0, ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at kb
  have h3 : T.toReal / (lam ^ 2 * (volume J).toReal) =
      invDisorder lam * T.toReal / (volume J).toReal := by
    rw [invDisorder]; field_simp
  rw [h3, ← sub_div, abs_div, abs_of_pos hw0]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hw0.le <;>
    linarith [ka.1, ka.2, kb.1, kb.2]

end AndersonEdge
