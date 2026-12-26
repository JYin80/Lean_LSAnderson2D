module

public import AndersonEdge.Assembly.BulkTails
public import AndersonEdge.Scale
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Corollary 5 from Corollary 4 and the bulk theorem

The proof of Corollary 5 [cor:band]: the window `I(E)` near the edge and in the bulk, the comparison
of the thresholds, and the absorption of the factor `M`.
-/

@[expose] public section

namespace AndersonEdge

open Anderson2D (scale energyWindow)

/-- The window `I(E)` of (2.14) [eq:fullscale] is an interval of positive length for every `E` of
the closed free band. -/
theorem bandWindow_interval {M E : ℝ} (hM : 1 ≤ M) (hE : |E| ≤ 4) :
    (bandWindow M E).OrdConnected ∧ 0 < MeasureTheory.volume (bandWindow M E) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hE
  have hh : 0 < height M E / M :=
    div_pos (by unfold height; positivity) (by linarith)
  refine ⟨Set.OrdConnected.inter Set.ordConnected_Icc Set.ordConnected_Icc, ?_⟩
  rw [bandWindow, Set.Icc_inter_Icc, Real.volume_Icc, ENNReal.ofReal_pos, sub_pos]
  exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by norm_num))

/-- Near the edge, `𝓛(E) = K_E` and `I(E)` lies in the window (2.12) [eq:inward], in the proof of
Corollary 5 [cor:band]. -/
theorem bandWindow_edge {d₀ M E : ℝ} (hd : 0 < d₀) (hd1 : d₀ < 1) (hM : 2 / d₀ ≤ M)
    (hE0 : |E| ≤ 4) (hE : 4 - |E| ≤ d₀ / 2) :
    bandScale M E = edgeScale M E ∧
      bandWindow M E ⊆ Set.Icc (E - 1 / M) (E + 1 / M) ∩ {v | 0 ≤ 4 - |v| ∧ 4 - |v| ≤ d₀} := by
  have hM0 : 0 < M := (by positivity : (0 : ℝ) < 2 / d₀).trans_le hM
  have hh : height M E = 1 := by
    have : Real.log (1 / (|E| + M⁻¹)) ≤ 0 := by
      refine Real.log_nonpos (by positivity) ?_
      rw [div_le_one (by positivity)]
      have := inv_pos.2 hM0
      linarith
    rw [height, max_eq_right this, add_zero]
  refine ⟨by rw [bandScale, hh, div_one], fun v hv => ?_⟩
  rw [bandWindow, hh] at hv
  obtain ⟨h1, h2⟩ := hv
  have h3 : |v| ≤ 4 := abs_le.2 h2
  refine ⟨h1, by linarith, ?_⟩
  have h4 : |E - v| ≤ 1 / M := abs_le.2 ⟨by linarith [h1.2], by linarith [h1.1]⟩
  have h5 : |E| ≤ |v| + |E - v| := by simpa using abs_add_le v (E - v)
  have h6 : 1 / M ≤ d₀ / 2 := by
    rw [div_le_iff₀ hd] at hM
    rw [div_le_iff₀ hM0]
    linarith
  linarith

/-- Away from the edge the window `I(E)` of (2.14) [eq:fullscale] is not clipped, in the proof of
Corollary 5 [cor:band]. -/
theorem bandWindow_bulk {d M E : ℝ} (hM : 1 ≤ M) (hd : 1 + Real.log M ≤ d * M)
    (hE : d ≤ 4 - |E|) : bandWindow M E = energyWindow M 1 E := by
  have hM0 : 0 < M := by linarith
  have h1 : height M E ≤ 1 + Real.log M := Anderson2D.height_le_one_add_log hM E
  have h2 : height M E / M ≤ d := by
    rw [div_le_iff₀ hM0]
    linarith
  have h3 : energyWindow M 1 E = Set.Icc (E - height M E / M) (E + height M E / M) := by
    have : 1 / scale M E = height M E / M := one_div_div _ _
    rw [Anderson2D.energyWindow, this]
  rw [h3, bandWindow, Set.inter_eq_left]
  have := neg_abs_le E
  have := le_abs_self E
  exact Set.Icc_subset_Icc (by linarith) (by linarith)

/-- The thresholds of the bulk theorem at `v` in `I(E)` against those of (2.15) [eq:band], in the
proof of Corollary 5 [cor:band]. -/
theorem band_thresholds {d₀ M E v cLow cHigh : ℝ} (hd : 0 < d₀) (hM : 1 ≤ M)
    (hE : d₀ / 2 ≤ 4 - |E|) (hv : v ∈ bandWindow M E) (hl : 0 < cLow) (hh : 0 < cHigh) :
    cLow / 10 * bandScale M E ≤ cLow * scale M v ∧
      cHigh * scale M v ≤ 8 * cHigh / d₀ * bandScale M E := by
  obtain ⟨h1, h2⟩ := height_comparable hM hv
  have h3 := le_bandScale hM hE
  have h4 := bandScale_le (E := E) hM
  have hM0 : 0 < M := by linarith
  have hE0 : 0 < height M E := by unfold height; positivity
  have hv0 : 0 < height M v := by unfold height; positivity
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hs : scale M v = M / height M v := rfl
  have h5 : M / height M E ≤ 2 * scale M v := by
    rw [hs, ← mul_div_assoc, div_le_div_iff₀ hE0 hv0]
    have : height M v ≤ 2 * height M E :=
      h2.trans (mul_le_mul_of_nonneg_right (by linarith) hE0.le)
    nlinarith
  have h6 : scale M v ≤ 4 * (M / height M E) := by
    rw [hs, ← mul_div_assoc, div_le_div_iff₀ hv0 hE0]
    have : height M E ≤ 4 * height M v := by
      have := mul_le_mul_of_nonneg_right (show 1 / 4 ≤ 1 - Real.log 2 by linarith) hE0.le
      linarith
    nlinarith
  refine ⟨by nlinarith, ?_⟩
  calc cHigh * scale M v ≤ cHigh * (4 * (M / height M E)) := mul_le_mul_of_nonneg_left h6 hh.le
    _ = 8 * cHigh / d₀ * (d₀ / 2 * (M / height M E)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The factor `M` of the conditional convention is absorbed in both tails of (2.15) [eq:band], in
the proof of Corollary 5 [cor:band]. -/
theorem band_absorb {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ E : ℝ,
      M * Real.exp (-c * scale M E) ≤ Real.exp (-(c / 10) * bandScale M E) ∧
        M * Real.exp (-Real.exp (c * scale M E)) ≤
          Real.exp (-Real.exp (c / 10 * bandScale M E)) := by
  obtain ⟨M₀, h1, H⟩ := Anderson2D.log_le_mul_scale (half_pos hc)
  refine ⟨max M₀ 2, h1.trans_le (le_max_left _ _), fun M hM E => ?_⟩
  have hM2 : 2 ≤ M := (le_max_right _ _).trans hM
  have hlog := H M ((le_max_left _ _).trans hM) E
  have hb : c / 10 * bandScale M E ≤ c / 2 * scale M E := by
    have := bandScale_le (E := E) (by linarith : 1 ≤ M)
    have h2 : scale M E = M / height M E := rfl
    rw [← h2] at this
    nlinarith
  set Y := scale M E
  have hMe : M = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
  have hZ : M ≤ Real.exp (c / 2 * Y) := by
    rw [hMe]
    exact Real.exp_le_exp.2 hlog
  have hl : Real.log M ≤ M := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  constructor
  · nth_rw 1 [hMe]
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  · nth_rw 1 [hMe]
    rw [← Real.exp_add, Real.exp_le_exp]
    have h3 : Real.exp (c * Y) = Real.exp (c / 2 * Y) * Real.exp (c / 2 * Y) := by
      rw [← Real.exp_add]
      ring_nf
    have h4 : Real.exp (c / 10 * bandScale M E) ≤ Real.exp (c / 2 * Y) := Real.exp_le_exp.2 hb
    rw [h3]
    nlinarith

/-- A weaker side condition of a space. -/
private theorem bandOfEdge_sideGE_mono {X : Space} {S T : ℝ} (h : X.SideGE T) (hST : S ≤ T) :
    X.SideGE S := by
  cases X with
  | plane => trivial
  | torus l hl => exact hST.trans h

/-- Corollary 5 [cor:band] follows from Corollary 4 [th:edge] and the bulk theorem. -/
theorem bandTarget_of_edgeTarget (h : EdgeTarget) (hb : Anderson2D.BulkTheorem) :
    BandTarget := by
  obtain ⟨d₀, BE, cm, Cp, c₁, ME, hd, hd1, hBE, hcm, hcp, hc₁, hME, H⟩ := h
  obtain ⟨cl, ch, c, C, Mb, hcl, hch, hc, hC, hMb, Hb⟩ :=
    bulk_tails hb (half_pos hd) (by linarith)
  obtain ⟨Ma, hMa, Ha⟩ := band_absorb hc
  have hch0 : 0 < ch := hcl.trans hch
  -- the window is not clipped
  have hwin : ∃ M₁ : ℝ, ∀ M : ℝ, M₁ ≤ M → 1 + Real.log M ≤ d₀ / 2 * M := by
    have h1 : Filter.Tendsto (fun M : ℝ => d₀ / 2 * M - Real.log M) Filter.atTop Filter.atTop := by
      have := Real.isLittleO_log_id_atTop.def (show (0 : ℝ) < d₀ / 4 by positivity)
      refine Filter.tendsto_atTop_mono' _ ?_
        (Filter.tendsto_id.const_mul_atTop (show (0 : ℝ) < d₀ / 4 by positivity))
      filter_upwards [this, Filter.eventually_ge_atTop 0] with M h1 h2
      have := (le_abs_self _).trans h1
      simp only [id, Real.norm_eq_abs, abs_of_nonneg h2] at this ⊢
      linarith
    obtain ⟨M₁, h2⟩ := Filter.eventually_atTop.1 (h1.eventually_ge_atTop 1)
    exact ⟨M₁, fun M hM => by have := h2 M hM; linarith⟩
  obtain ⟨M₁, HM₁⟩ := hwin
  set c' := min cm (cl / 20)
  set C' := max (max 1 Cp) (max (8 * ch / d₀) C)
  set b := min c₁ (c / 10)
  have hC1 : 1 ≤ C' := (le_max_left _ _).trans (le_max_left _ _)
  have hCp' : Cp ≤ C' := (le_max_right _ _).trans (le_max_left _ _)
  have hC8 : 8 * ch / d₀ ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hCC : C ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
  have hbp : 0 < b := lt_min hc₁ (by positivity)
  set M₀ := max (max ME Mb) (max (max Ma M₁) (2 / d₀))
  have hM₀ : 1 < M₀ := hME.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨b, BE + 2 / d₀, c', C', M₀, hbp, by positivity, lt_min hcm (by positivity),
    (min_le_left _ _).trans_lt (hcp.trans_le hCp'), hM₀, fun M hM => ?_⟩
  have g1 : ME ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have g2 : Mb ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have g3 : Ma ≤ M :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hM
  have g4 : M₁ ≤ M :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hM
  have g5 : 2 / d₀ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM1 : 1 < M := hM₀.trans_le hM
  have hMp : 0 < M := by linarith
  obtain ⟨HE, HEp⟩ := H M g1
  obtain ⟨HB, HBp⟩ := Hb M g2
  refine ⟨fun E hE X hX => ?_, ?_⟩
  · have hE4 : |E| ≤ 4 := abs_le.2 hE
    have hE0 : 0 ≤ 4 - |E| := by linarith
    have hh0 : 0 < height M E := by unfold height; positivity
    have hL : 0 ≤ bandScale M E :=
      div_nonneg (add_nonneg (mul_nonneg hMp.le hE0) (Real.log_nonneg hM1.le)) hh0.le
    have hq1 : ∀ {a : ℝ}, b ≤ a →
        Real.exp (-a * bandScale M E) ≤ Real.exp (-b * bandScale M E) := fun ha =>
      Real.exp_le_exp.2 (by nlinarith)
    have hq2 : ∀ {a : ℝ}, b ≤ a → Real.exp (-Real.exp (a * bandScale M E)) ≤
        Real.exp (-Real.exp (b * bandScale M E)) := fun ha =>
      Real.exp_le_exp.2 (neg_le_neg (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ha hL)))
    have hCe : ∀ t : ℝ, Real.exp t ≤ C' * Real.exp t := fun t =>
      le_mul_of_one_le_left (Real.exp_pos t).le hC1
    rcases le_total (4 - |E|) (d₀ / 2) with hn | hf
    · obtain ⟨hs, hw⟩ := bandWindow_edge hd hd1 g5 hE4 hn
      obtain ⟨ho, hv⟩ := bandWindow_interval (E := E) hM1.le hE4
      obtain ⟨T1, T2⟩ := HE E hE0 (by linarith) _ ho hv hw X
      rw [← hs] at T1 T2
      have hside : Real.exp (BE * bandScale M E) ≤
          Real.exp ((BE + 2 / d₀) * bandScale M E) :=
        Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_right (by linarith [show 0 < 2 / d₀ by positivity]) hL)
      refine ⟨(T1 (bandOfEdge_sideGE_mono hX hside)).mono hMp (fun r => .const _)
          (fun e _ r hr => ?_) ?_,
        (T2 (bandOfEdge_sideGE_mono hX ((min_le_left _ _).trans hside))).mono hMp
          (fun r => .const _) (fun e _ r hr => ?_) ?_⟩
      · exact hr.trans_le (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_left _ _) hL))
      · exact (hq1 (min_le_left _ _)).trans (hCe _)
      · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCp' hL)).trans_lt hr
      · exact (hq2 (min_le_left _ _)).trans (hCe _)
    · have hwb := bandWindow_bulk hM1.le (HM₁ M g4) hf
      have hEb : E ∈ Anderson2D.bulk (d₀ / 2) := by
        have := abs_le.1 (show |E| ≤ 4 - d₀ / 2 by linarith)
        exact ⟨by linarith [this.1], this.2⟩
      have hscale : scale M E ≤ (BE + 2 / d₀) * bandScale M E := by
        have h1 := le_bandScale hM1.le hf
        have h2 : scale M E = 2 / d₀ * (d₀ / 2 * (M / height M E)) := by
          have : scale M E = M / height M E := rfl
          rw [this]
          field_simp
        rw [h2]
        calc _ ≤ 2 / d₀ * bandScale M E := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hL
      obtain ⟨T1, T2⟩ := HB E hEb X (bandOfEdge_sideGE_mono hX (Real.exp_le_exp.2 hscale))
      obtain ⟨a1, a2⟩ := Ha M g3 E
      rw [← hwb] at T1 T2
      refine ⟨T1.mono hMp (fun r => .const _) (fun e he r hr => ?_) ?_,
        T2.mono hMp (fun r => .const _) (fun e he r hr => ?_) ?_⟩
      · refine hr.le.trans (Real.exp_le_exp.2 ?_)
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hL)
          (band_thresholds hd hM1.le hf he hcl hch0).1
        exact (min_le_right _ _).trans (by linarith)
      · exact mul_le_mul hCC (a1.trans (hq1 (min_le_right _ _))) (by positivity) (by linarith)
      · refine (Real.exp_le_exp.2 ?_).trans_lt hr
        exact (band_thresholds hd hM1.le hf he hcl hch0).2.trans
          (mul_le_mul_of_nonneg_right hC8 hL)
      · exact mul_le_mul hCC (a2.trans (hq2 (min_le_right _ _))) (by positivity) (by linarith)
  · filter_upwards [HEp, HBp] with ω h1 h2
    refine (h2.union h1.1).mono fun v hv => ?_
    have hv4 : |v| ≤ 4 := abs_le.2 hv
    rcases le_total (4 - |v|) (d₀ / 2) with hn | hf
    · exact .inr ⟨by linarith, by linarith⟩
    · have := abs_le.1 (show |v| ≤ 4 - d₀ / 2 by linarith)
      exact .inl ⟨by linarith [this.1], this.2⟩

end AndersonEdge
