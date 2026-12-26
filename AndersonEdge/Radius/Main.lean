module

public import AndersonEdge.Cumul.Main
public import AndersonEdge.Plane.Small
public import AndersonEdge.Radius.Rows
public import AndersonEdge.Radius.Window

/-!
# Small radii in Theorem 34 and Corollary 35

(74.3) [up:radius] and (74.4) [flow:radius] from the first bound of (68.8) [disp:lower:7], and the
two main statements with this bound as their only hypothesis.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The low range of (74.3) [up:radius]: (5.10) [pt:smallcores] with `m = 2` and `T = s + B` on the
window `±(4 + δ + λ² J)`, on tori and on the plane. The constants do not depend on `B`. -/
theorem window_small_cores : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ lam δ B : ℝ, 0 < lam → lam ≤ 1 / 4 →
    0 < B → 1 ≤ edgeShift lam - δ / lam ^ 2 → ∀ sg, IsEdgeSign sg → ∀ J ⊆ Set.Icc (-B) B,
    MeasurableSet J → ∀ X : Space, X.SideGE (r₀ / lam) → ∀ R : ℝ, 1 ≤ R →
      X.intensity (invDisorder lam) (freeWindow sg lam δ J) (Space.ind fun _ r => r ≤ R) ≤
        ENNReal.ofReal (lam ^ 2 * (C * (edgeShift lam - δ / lam ^ 2 + B) ^ 2 * (lam * R) ^ 2)) *
          volume J := by
  obtain ⟨r₀, C, hr, hC, h⟩ := space_small_cores (m := 2) one_le_two
  refine ⟨r₀, 4 * C, hr, by positivity, ?_⟩
  intro lam δ B hlam hlam4 hB hs sg hsg J hJB hJ X hX R hR
  obtain ⟨s, hsd⟩ : ∃ s, s = edgeShift lam - δ / lam ^ 2 := ⟨_, rfl⟩
  rw [← hsd] at hs ⊢
  obtain ⟨-, hv, hm⟩ := freeWindow_branch (δ := δ) hsg hlam J
  have hT : 1 ≤ s + B := by linarith
  have hE : ∀ E ∈ freeWindow sg lam δ J, |sg * E - shiftedEdge lam| ≤ (s + B) * lam ^ 2 := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 : sg * (sg * (4 + δ + lam ^ 2 * t)) - shiftedEdge lam = -(s - t) * lam ^ 2 := by
      have h2 : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
      rw [← mul_assoc, h2, hsd, shiftedEdge]
      field_simp
      ring
    rw [h1, abs_mul, abs_of_nonneg (sq_nonneg lam), abs_neg]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (sq_nonneg lam) <;>
      linarith [(hJB ht).1, (hJB ht).2]
  refine (h sg lam (s + B) hsg hlam hlam4 hT _ (hm hJ) hE X hX R (by linarith)).trans ?_
  rw [hv, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have h3 : lam * (R + 1) ≤ 2 * (lam * R) := by nlinarith
  calc C * (s + B) * (lam * (R + 1) * Real.sqrt (s + B)) ^ 2 * lam ^ 2
      = C * (s + B) ^ 2 * (lam * (R + 1)) ^ 2 * lam ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        ring
    _ ≤ C * (s + B) ^ 2 * (2 * (lam * R)) ^ 2 * lam ^ 2 := by gcongr
    _ = _ := by ring

/-- (74.3) [up:radius] of Theorem 34 [up:thm] from the first bound of (68.8) [disp:lower:7]: the
total count for `λ R ≥ √s`, the strips for `e^{-c s} ≤ λ R ≤ √s`, and (5.10) [pt:smallcores] for
`λ ≤ λ R ≤ e^{-c s}`. -/
theorem coreRadius_of_smallRadius (h : SmallRadiusBound) : CoreRadius := by
  classical
  obtain ⟨c, lam₀, u₀, d₀, hc, hc', hl₀, hd₀, hP⟩ := h
  obtain ⟨r₀, C₂, hr, hC₂, hlow⟩ := window_small_cores
  intro J hJ hb hv
  obtain ⟨r, hr'⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hb
  obtain ⟨B, hBd⟩ : ∃ B, B = max r 1 := ⟨_, rfl⟩
  have hB : 0 < B := by rw [hBd]; exact lt_max_of_lt_right one_pos
  have hJB : J ⊆ Set.Icc (-B) B := by
    refine hr'.trans ?_
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add, hBd]
    exact Set.Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _)
  have hJm : MeasurableSet J := hJ.measurableSet
  have hfin : volume J ≠ ∞ := hb.measure_lt_top.ne
  obtain ⟨w, hwd⟩ : ∃ w, w = (volume J).toReal := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hwd]; exact ENNReal.toReal_pos hv.ne' hfin
  have hwJ : volume J = ENNReal.ofReal w := by rw [hwd, ENNReal.ofReal_toReal hfin]
  obtain ⟨_, a₂, s₁, _, _, hcount⟩ := width_count hB one_pos
  obtain ⟨s₂, -, hstrip⟩ := window_small_radius hc hc' hl₀ hd₀ hB hP
  obtain ⟨s₃, -, hscale⟩ := radius_scales (u₀ := 0) (r₀ := r₀) (B := 0) hc'
    (show (0 : ℝ) < 1 / 4 by norm_num) one_pos
  obtain ⟨s₄, -, hradii⟩ := radii_row hc 1 (1 / 2) B
  obtain ⟨s₅, -, hmid⟩ := middle_row hc one_pos (w * Real.exp (39 * (c * (B - 1))))
  obtain ⟨s₆, -, hlo⟩ := low_row hc one_pos (mul_nonneg hw0.le hC₂.le) B
  -- the width condition of (74.1) holds for large `s`
  have hγ : Filter.Tendsto (fun s : ℝ => widthGamma s ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto widthGamma Filter.atTop (nhds 0) := by
      have h3 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).add
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      rw [add_zero] at h3
      refine h3.congr fun s => ?_
      rw [widthGamma, add_div, one_div, id]
    have h2 := h1.rpow_const (Or.inr (show (0 : ℝ) ≤ 1 / 4 by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at h2
  obtain ⟨s₇, hs₇⟩ := Filter.eventually_atTop.1 (hγ.eventually (ge_mem_nhds hw0))
  refine ⟨max 1 (a₂ * w), max 2 (max s₁ (max s₂ (max s₃ (max s₄ (max s₅ (max s₆ s₇)))))),
    lt_max_of_lt_left one_pos, lt_of_lt_of_le one_lt_two (le_max_left _ _), ?_⟩
  intro lam δ hlam hlam1 hδ hs sg hsg R hR X hX
  simp only [max_le_iff] at hs
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hs
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hcnt := (hcount lam δ hlam hlam1 hδ e1 sg hsg J hJB hJ hv
    (by rw [one_mul, ← hwd]; exact hs₇ _ e7) X hX).2
  have hst := hstrip lam δ hlam hδ e2 sg hsg J hJB hJm X hX R
  obtain ⟨hl4, hside, -⟩ := hscale lam δ hlam hδ e3
  have hsm := hlow lam δ B hlam hl4 hB (by linarith) sg hsg J hJB hJm X (by
    cases X with
    | plane => exact trivial
    | torus l hl => exact hside.trans hX) R hR
  obtain ⟨-, -, hWm⟩ := freeWindow_branch (δ := δ) hsg hlam J
  have hW := hWm hJm
  obtain ⟨s, hsd⟩ : ∃ s, s = edgeShift lam - δ / lam ^ 2 := ⟨_, rfl⟩
  rw [← hsd] at e0 e4 e5 e6 hst hsm ⊢
  obtain ⟨x, hx⟩ : ∃ x, x = lam * R := ⟨_, rfl⟩
  rw [← hx] at hst hsm ⊢
  have hx0 : 0 < x := by rw [hx]; positivity
  have hs0 : 0 < s := by linarith
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hq : 0 ≤ (x / Real.sqrt s) ^ (2 / 3 : ℝ) := by positivity
  rw [hwJ] at hcnt hst hsm
  rcases le_total (Real.sqrt s) x with hxs | hxs
  · -- the total count
    have h1 : 1 ≤ (x / Real.sqrt s) ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow ((one_le_div hsq).2 hxs) (by norm_num)
    have h2 : X.intensity (invDisorder lam) (freeWindow sg lam δ J) (Space.ind fun _ r => r ≤ R) ≤
        X.total (invDisorder lam) (freeWindow sg lam δ J) fun _ => 1 := by
      refine (X.intensity_mono _ subset_rfl fun e _ r => ?_).trans
        (X.intensity_le_total hM hW measurable_const)
      unfold Space.ind
      split_ifs
      · exact le_rfl
      · exact zero_le
    refine h2.trans (hcnt.trans ?_)
    rw [← ENNReal.ofReal_mul' hw0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : a₂ * w ≤ max 1 (a₂ * w) * (x / Real.sqrt s) ^ (2 / 3 : ℝ) := by
      calc a₂ * w ≤ max 1 (a₂ * w) * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ _ := by gcongr
    calc a₂ * lam ^ 2 * w = lam ^ 2 * (a₂ * w) := by ring
      _ ≤ lam ^ 2 * (max 1 (a₂ * w) * (x / Real.sqrt s) ^ (2 / 3 : ℝ)) := by gcongr
      _ = _ := by ring
  have key : ∀ y : ℝ, y ≤ 1 * (x / Real.sqrt s) ^ (2 / 3 : ℝ) → lam ^ 2 * y ≤
      max 1 (a₂ * w) * lam ^ 2 * (x / Real.sqrt s) ^ (2 / 3 : ℝ) := fun y hy => by
    calc lam ^ 2 * y ≤ lam ^ 2 * (max 1 (a₂ * w) * (x / Real.sqrt s) ^ (2 / 3 : ℝ)) := by
          gcongr
          exact hy.trans (by gcongr; exact le_max_left _ _)
      _ = _ := by ring
  rcases le_total (Real.exp (-(c * s))) x with hxe | hxe
  · -- finitely many strips
    have h1 := hradii s e4
    rw [one_mul, ← Real.sqrt_eq_rpow] at h1
    refine (hst (hxs.trans h1)).trans ?_
    rw [← ENNReal.ofReal_mul' hw0.le]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (key _ (hmid s x e5 hxe)))
    ring
  · -- small radii
    refine hsm.trans ?_
    rw [← ENNReal.ofReal_mul' hw0.le]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (key _ (hlo s x e6 hx0.le hxe)))
    ring

/-- (74.4) [flow:radius] of Corollary 35 [flow:main] from the first bound of
(68.8) [disp:lower:7]. The constants `C_B = 1` and `κ = 1` serve every `B` and `ε`. -/
theorem widthRadius_of_smallRadius (h : SmallRadiusBound) : WidthRadius := by
  obtain ⟨c, lam₀, u₀, d₀, hc, hc', hl₀, hd₀, hP⟩ := h
  refine fun B hB => ⟨1, one_pos, fun ε hε => ?_⟩
  obtain ⟨s₁, hs₁, hstrip⟩ := window_small_radius hc hc' hl₀ hd₀ hB hP
  obtain ⟨s₂, -, hradii⟩ := radii_row hc (1 * (2 * B) ^ (1 / 6 : ℝ)) (2 / 3) B
  obtain ⟨s₃, -, hmass⟩ := mass_row hc hε B
  refine ⟨1, max s₁ (max s₂ s₃), one_pos, hs₁.trans_le (le_max_left _ _), ?_⟩
  intro lam δ hlam _ hδ hs sg hsg J hJB hJ hv _ X hX R _ hR
  simp only [max_le_iff] at hs
  obtain ⟨e1, e2, e3⟩ := hs
  have hvB : volume J ≤ ENNReal.ofReal (2 * B) := by
    refine (measure_mono hJB).trans_eq ?_
    rw [Real.volume_Icc, sub_neg_eq_add, two_mul]
  have hfin : volume J ≠ ∞ := (hvB.trans_lt ENNReal.ofReal_lt_top).ne
  have hw0 : 0 < (volume J).toReal := ENNReal.toReal_pos hv.ne' hfin
  have hwB : (volume J).toReal ≤ 2 * B := ENNReal.toReal_le_of_le_ofReal (by linarith) hvB
  have h1 := scaled_radius_le hlam one_pos (hs₁.le.trans e1) hw0 hwB hR
  refine (hstrip lam δ hlam hδ e1 sg hsg J hJB hJ.measurableSet X hX R
    (h1.trans (hradii _ e2))).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left (hmass _ e3) (sq_nonneg lam)

/-- Theorem 33 [pow:main] with Corollary 35 [flow:main] from the first bound of
(68.8) [disp:lower:7]. -/
theorem widthTarget_holds (h : SmallRadiusBound) : WidthTarget :=
  width_of_radius (widthRadius_of_smallRadius h)

/-- Theorem 34 [up:thm] from the first bound of (68.8) [disp:lower:7]. -/
theorem coreTarget_holds (h : SmallRadiusBound) : CoreTarget :=
  core_of_radius (coreRadius_of_smallRadius h)

end AndersonEdge
