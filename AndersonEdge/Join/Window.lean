module

public import AndersonEdge.Count.Radius
public import AndersonEdge.Period.Common

/-!
# The outputs of a window with a common bound of the test sides

Operations on `CommonWindow`, and the estimates of §67 [unified-test] for one window: (67.1)
[eq:commonblock], both bounds of (67.2) [eq:commonupper], the spectral statement, and the relative
tail on every torus and on the plane, small tori included.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Operations on windows -/

/-- A Borel subset of a window, with a smaller constant in `κ` and a larger common bound of the
sides, is a window. -/
theorem CommonWindow.mono {C C' lam p T N N' : ℝ} {J J' : Set ℝ} (h : CommonWindow C' lam p T N J)
    (hC : C ≤ C') (hN : N ≤ N') (hJ : J' ⊆ J) (hm : MeasurableSet J') :
    CommonWindow C lam p T N' J' := by
  refine ⟨h.lam_pos, h.lam_le, hm, h.one_le, fun u hu => h.bound u (hJ hu), h.size.trans hN, ?_⟩
  filter_upwards [ae_mono (Measure.restrict_mono hJ le_rfl) h.test] with u hu
  obtain ⟨m, i, B, h1, h2, h3, h4⟩ := hu
  refine ⟨m, i, B, h1, h2.trans hN, h3, le_trans ?_ h4⟩
  have : (0 : ℝ) ≤ m * lam := by linarith
  unfold periodRatio
  gcongr

/-- **The two subintervals.** Two windows with the same common bound of the sides form a window, so
no sum of two outputs and no division by the length of a part occurs, §67 [unified-test]. -/
theorem CommonWindow.union {C lam p T N : ℝ} {J J' : Set ℝ} (h : CommonWindow C lam p T N J)
    (h' : CommonWindow C lam p T N J') : CommonWindow C lam p T N (J ∪ J') := by
  refine ⟨h.lam_pos, h.lam_le, h.meas.union h'.meas, h.one_le,
    fun u hu => hu.elim (h.bound u) (h'.bound u), h.size, ?_⟩
  rw [ae_restrict_union_iff]
  exact ⟨h.test, h'.test⟩

/-! ### Small tori -/

/-- On a torus of side at most `2D/λ` no state has a radius above `D/λ`, and the mean count is
positive, so the relative tail holds with every bound `q`, §67 [unified-test]. -/
theorem intensityTail_small {l : ℕ} (hl : 0 < l) {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) (hv : 0 < volume J) {lam D : ℝ} (hlam : 0 < lam) (hD : l * lam ≤ 2 * D)
    (q : ℝ) : (Space.torus l hl).IntensityTail M J (fun _ r => D < lam * r) q := by
  have : NeZero l := ⟨hl.ne'⟩
  refine ((Space.torus l hl).intensityTail_iff hM hJ hv (F := fun _ r => D < lam * r)
    fun r => MeasurableSet.const _).2 (le_trans (le_of_eq ?_) zero_le)
  have h0 : ∀ ω, torusSum (l := l) M J
      (fun e ψ => Space.ind (fun _ r => D < lam * r) e (torusRadius ψ)) ω = 0 := by
    intro ω
    refine tsum_eq_zero_iff.2 fun e => nonpos_iff_eq_zero.1 (iSup₂_le fun ψ hψ => ?_)
    have h1 : (2 * torusRadius ψ : ℝ) ≤ l := by exact_mod_cast two_mul_torusRadius_le hψ.2.2
    have h2 : ¬D < lam * torusRadius ψ := by
      have := mul_le_mul_of_nonneg_right h1 hlam.le
      linarith
    simp only [Space.ind, ite_eq_right h2, le_refl]
  unfold Space.intensity
  simp only [h0, lintegral_zero, ENNReal.zero_div]

/-! ### The estimates for one window -/

/-- (67.1) [eq:commonblock] and (67.2) [eq:commonupper] for one window `J` of scaled energies, one
common bound `N` of the test sides, one sign of the energy and one space, with the constant `C` and
the rate `c`. -/
structure CommonBounds (C c lam T N sg : ℝ) (J : Set ℝ) (X : Space) : Prop where
  /-- (67.1) [eq:commonblock] at every pair of sites. -/
  pairs : X.PairLe sg lam J fun d => ENNReal.ofReal (C * T ^ 2 * Real.exp (-(c * (lam * d / N))))
  /-- The first bound of (67.2) [eq:commonupper]. -/
  radius : ∀ D : ℝ, 12 * N ≤ D →
    X.intensity (invDisorder lam) (branchSet sg lam J) (Space.ind fun _ r => D < lam * r) ≤
      ENNReal.ofReal (C * lam ^ 2 * T ^ 2 * N ^ 2 * Real.exp (-(c * (D / N)))) * volume J
  /-- The second bound of (67.2) [eq:commonupper]. -/
  lower : ENNReal.ofReal (c * lam ^ 2 * Real.exp (-(C * T ^ 2))) * volume J ≤
    X.total (invDisorder lam) (branchSet sg lam J) fun _ => 1
  /-- The upper bound of the intensity. -/
  upper : X.total (invDisorder lam) (branchSet sg lam J) (fun _ => 1) ≤
    ENNReal.ofReal (C * T * lam ^ 2) * volume J

/-- **The outputs of a window.** One constant `C`, one rate `c` and one least length `r₀` serve
(67.1) [eq:commonblock], (67.2) [eq:commonupper], the spectral statement and the relative tail. The
relative tail has no condition on the side of the torus. -/
theorem window_outputs : ∃ C c r₀ : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < r₀ ∧ ∀ sg lam T N : ℝ, IsEdgeSign sg →
    ∀ J : Set ℝ, CommonWindow C lam (1 / 16) T N J → r₀ ≤ N →
      PlaneLocalized (invDisorder lam) (branchSet sg lam J) ∧
      (∀ X : Space, X.SideGE (10 * N / lam) → CommonBounds C c lam T N sg J X) ∧
      (0 < volume J → ∀ X : Space, ∀ D : ℝ, 12 * N ≤ D →
        X.IntensityTail (invDisorder lam) (branchSet sg lam J) (fun _ r => D < lam * r)
          (C * N ^ 2 * Real.exp (C * T ^ 2 - Real.log 2 / 32 * (D / N)))) := by
  obtain ⟨C1, h1, H1⟩ := common_pairs (p := 1 / 16) (by norm_num) le_rfl
  obtain ⟨C2, h2, H2⟩ := common_localized (p := 1 / 16) (by norm_num) le_rfl
  obtain ⟨C3, h3, H3⟩ := common_radius (p := 1 / 16) (by norm_num) le_rfl
  obtain ⟨C4, r₁, h4, hr₁, H4⟩ := common_tail (p := 1 / 16) (by norm_num) le_rfl
  obtain ⟨r₂, c, C5, hr₂, hc, h5, H5⟩ := period_density
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C := max (max C1 C2) (max C3 (max C4 C5)) with hCd
  have c1 : C1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have c2 : C2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have c3 : C3 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have c4 : C4 ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have c5 : C5 ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC : 1 ≤ C := h1.trans c1
  have hC0 : 0 < C := by linarith
  refine ⟨C, min (Real.log 2 / 32) c, max r₁ r₂, hC, lt_min (by positivity) hc,
    lt_max_of_lt_left hr₁, ?_⟩
  intro sg lam T N hsg J hw hN
  have hlam := hw.lam_pos
  have hNp : 0 < N := by linarith [hw.size]
  have hT : 1 ≤ T := hw.one_le
  have hT0 : 0 < T := by linarith
  have hJ' := (measurableSet_branchSet_iff hsg hlam J).2 hw.meas
  have hM : 0 < invDisorder lam := by
    unfold invDisorder
    positivity
  have side : ∀ r : ℝ, 0 < r → r ≤ N → ∀ X : Space, X.SideGE (10 * N / lam) →
      X.SideGE (r / lam) := by
    intro r hr hrN X hX
    cases X with
    | plane => trivial
    | torus l hl =>
      have h : 10 * N / lam ≤ l := hX
      have h' : r / lam ≤ 10 * N / lam := by
        gcongr
        linarith
      exact h'.trans h
  refine ⟨H2 C c2 sg lam T N hsg J hw, fun X hX => ?_, fun hv X D hD => ?_⟩
  · obtain ⟨d1, d2⟩ := H5 sg lam T hsg hlam hw.lam_le hT J hw.meas
      (fun u hu => by linarith [hw.bound u hu]) X (side r₂ hr₂ ((le_max_right _ _).trans hN) X hX)
    refine ⟨?_, fun D hD => ?_, ?_, ?_⟩
    · have h := H1 C c1 sg lam T N hsg J hw X hX
      have key : ∀ d : ℕ, ENNReal.ofReal
          (C * T ^ 2 * Real.exp (-(Real.log 2 / 8 * (lam * d / N)))) ≤ ENNReal.ofReal
          (C * T ^ 2 * Real.exp (-(min (Real.log 2 / 32) c * (lam * d / N)))) := by
        intro d
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr
        exact (min_le_left _ _).trans (by linarith)
      cases X with
      | plane => exact fun x y => (h x y).trans (mul_le_mul_left (key _) _)
      | torus l hl => exact fun x y => (h x y).trans (mul_le_mul_left (key _) _)
    · refine (H3 C c3 sg lam T N hsg J hw X hX D hD).trans (mul_le_mul_left ?_ _)
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ D / N := div_nonneg (by linarith) hNp.le
      gcongr
      exact min_le_left _ _
    · refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) d1
      gcongr
      exact min_le_right _ _
    · refine d2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      gcongr
  · have hv' : 0 < volume (branchSet sg lam J) := by
      rw [volume_branchSet hsg hlam]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hv.ne'
    by_cases hX : X.SideGE (10 * N / lam)
    · exact H4 C c4 sg lam T N hsg J hw hv X hX
        (side r₁ hr₁ ((le_max_left _ _).trans hN) X hX) D hD
    · cases X with
      | plane => exact absurd trivial hX
      | torus l hl =>
        have h : ¬10 * N / lam ≤ l := hX
        rw [div_le_iff₀ hlam] at h
        exact intensityTail_small hl hM hJ' hv' hlam (by linarith) _

end AndersonEdge
