module

public import AndersonEdge.Period.Criterion

/-!
# The periodic criterion with a test side that varies in the window

(67.1) [eq:commonblock] and (67.2) [eq:commonupper] in terms of the criterion of
§10.1 [ss:two-cuts:1]: the side of the test may depend on `u`, and the conclusions contain a common
upper bound of the sides.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- At almost every `u` of the window some period `m(u)` of scaled length between `2048` and `N'`
satisfies the test (10.1) [disp:two-cuts:1] with `κ ≤ 1/2`, before (67.1) [eq:commonblock]. The
function `m(u)` need not be measurable. -/
structure CommonWindow (C lam p T N' : ℝ) (J : Set ℝ) : Prop where
  /-- The mesh is positive. -/
  lam_pos : 0 < lam
  /-- The mesh is at most `1/4`. -/
  lam_le : lam ≤ 1 / 4
  /-- The window is a Borel set. -/
  meas : MeasurableSet J
  /-- The size `T` is at least one. -/
  one_le : 1 ≤ T
  /-- The window is bounded: `T ≥ 1 + sup |u|`. -/
  bound : ∀ u ∈ J, 1 + |u| ≤ T
  /-- The common bound is at least `2048`. -/
  size : 2048 ≤ N'
  /-- A test at almost every parameter. -/
  test : ∀ᵐ u ∂volume.restrict J, ∃ (m : ℕ) (_ : NeZero m) (B : ℝ), 2048 ≤ m * lam ∧
    m * lam ≤ N' ∧ PeriodTest lam u p B m ∧ periodRatio C T (m * lam) B ≤ 1 / 2

/-! ### Lengths and constants -/

/-- The length `L = ⌈1/λ⌉` satisfies `λ L ≤ 5/4`. -/
private theorem periodCommon_len {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 4) :
    lam * scaleLen lam 1 ≤ 5 / 4 := by
  have e : scaleLen lam 1 = ⌈1 / lam⌉₊ := by simp [scaleLen, formLen]
  rw [e]
  have b := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / lam)).le
  have d := mul_le_mul_of_nonneg_left b h0.le
  have hi : lam * (1 / lam) = 1 := by field_simp
  rw [mul_add, hi, mul_one] at d
  linarith

/-- A side of scaled length at least `2048` is at least `1000 L`. -/
private theorem periodCommon_side {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 4) {l : ℕ}
    (hN : 2048 ≤ l * lam) : 1000 * scaleLen lam 1 ≤ l := by
  have h := periodCommon_len h0 h1
  have : (1000 * scaleLen lam 1 : ℝ) ≤ l := by nlinarith
  exact_mod_cast this

/-- The hypotheses on a window with a larger constant give those with a smaller one. -/
private theorem periodCommon_mono {C C' lam p T N' : ℝ} {J : Set ℝ} (h : C ≤ C')
    (hw : CommonWindow C' lam p T N' J) : CommonWindow C lam p T N' J := by
  refine ⟨hw.lam_pos, hw.lam_le, hw.meas, hw.one_le, hw.bound, hw.size,
    hw.test.mono fun u hu => ?_⟩
  obtain ⟨m, i, B, h1, h2, h3, h4⟩ := hu
  refine ⟨m, i, B, h1, h2, h3, le_trans ?_ h4⟩
  have : (0 : ℝ) ≤ m * lam := by linarith
  unfold periodRatio
  gcongr

/-- `C₂ T √(4 C T^{1+p}) ≤ C T²` for `C ≥ 4 C₂²`. -/
private theorem periodCommon_pre {C₂ C T p : ℝ} (h2 : 0 ≤ C₂) (hC : 4 * C₂ ^ 2 ≤ C) (hC0 : 0 ≤ C)
    (hT : 1 ≤ T) (hp : p ≤ 1) : C₂ * T * Real.sqrt (4 * C * T ^ (1 + p)) ≤ C * T ^ 2 := by
  have h1 : T ^ (1 + p) ≤ T ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith)
  have h3 : C₂ * Real.sqrt (4 * C * T ^ (1 + p)) ≤ C * T := by
    have : C₂ * Real.sqrt (4 * C * T ^ (1 + p)) =
        Real.sqrt (C₂ ^ 2 * (4 * C * T ^ (1 + p))) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2]
    rw [this]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ = (4 * C₂ ^ 2) * C * T ^ (1 + p) := by ring
      _ ≤ C * C * T ^ 2 := by gcongr
      _ = _ := by ring
  calc _ = T * (C₂ * Real.sqrt (4 * C * T ^ (1 + p))) := by ring
    _ ≤ T * (C * T) := by gcongr
    _ = _ := by ring

/-! ### One period, and the pairs on tori -/

/-- (67.1) [eq:commonblock] on every torus of side at least `10 N'/λ`, for every Borel subset of
the window. -/
private theorem periodCommon_tori {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∀ sg lam T N' : ℝ, IsEdgeSign sg → ∀ J : Set ℝ,
    CommonWindow C lam p T N' J → ToriPairLe sg lam J (fun d => ENNReal.ofReal
      (C * T ^ 2 * Real.exp (-(Real.log 2 / 8 * (lam * d / N'))))) ⌈10 * N' / lam⌉₊ := by
  obtain ⟨C1, h1, H1⟩ := pair_near
  obtain ⟨C2, h2, H2⟩ := pair_of_rate hp hp'
  obtain ⟨C3, h3, H3⟩ := blockRate_common hp hp'
  refine ⟨max C3 (max (2 * C1) (4 * C2 ^ 2)), h3.trans (le_max_left _ _), ?_⟩
  intro C hC sg lam T N' hsg J hw l hl hlm J' hJJ hJ'
  have c3 : C3 ≤ C := (le_max_left _ _).trans hC
  have c1 : 2 * C1 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans hC)
  have c2 : 4 * C2 ^ 2 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans hC)
  have c0 : 0 < C := by linarith
  obtain ⟨hlam, hlam', hJ, hT1, hT, hN, ht⟩ := hw
  have hT0 : 0 < T := by linarith
  have hN0 : 0 < N' := by linarith
  have : NeZero l := ⟨hl.ne'⟩
  have hT' : ∀ u ∈ J', 1 + |u| ≤ T := fun u hu => hT u (hJJ hu)
  have hl' : 10 * N' ≤ l * lam := by
    have := Nat.ceil_le.1 hlm
    rwa [div_le_iff₀ hlam] at this
  have hL : 1000 * scaleLen lam 1 ≤ l := periodCommon_side hlam hlam' (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro x y
  by_cases hd : torusDist x y < 33 * scaleLen lam 1
  · refine (H1 sg lam T hsg hlam hlam' J' hJ' hT' l hl (by omega) x y).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have a1 : lam * torusDist x y ≤ 42 := by
      have : (torusDist x y : ℝ) ≤ 33 * scaleLen lam 1 := by exact_mod_cast hd.le
      have := mul_le_mul_of_nonneg_left this hlam.le
      nlinarith [periodCommon_len hlam hlam']
    have a2 : lam * torusDist x y / N' ≤ 1 := by
      rw [div_le_one hN0]
      linarith
    have a3 : 1 / 2 ≤ Real.exp (-(Real.log 2 / 8 * (lam * torusDist x y / N'))) := by
      have e : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
      rw [e]
      exact Real.exp_le_exp.2 (by nlinarith)
    calc C1 * T = 2 * C1 * T * (1 / 2) := by ring
      _ ≤ C * T ^ 2 * Real.exp (-(Real.log 2 / 8 * (lam * torusDist x y / N'))) := by
          gcongr
          nlinarith
  · have hr : ∀ᵐ u ∂volume.restrict J', BlockRate sg lam u p (4 * C * T ^ (1 + p))
        (Real.log 2 / 2 * (lam / N')) 0 l := by
      filter_upwards [ae_mono (Measure.restrict_mono hJJ le_rfl) ht, ae_restrict_mem hJ']
        with u hu hu'
      obtain ⟨m, i, B, m1, m2, m3, m4⟩ := hu
      exact H3 C c3 sg lam u T B N' hsg hlam hlam' (hT' u hu') m m1 m2 m3 m4 l hl'
    refine (H2 sg lam T _ _ hsg hlam hlam' (by positivity) (by positivity) J' hJ' hT' 0 l
      (by omega) hr x y (by omega)).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have e : Real.log 2 / 2 * (lam / N') * torusDist x y / 4 =
        Real.log 2 / 8 * (lam * torusDist x y / N') := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right
      (periodCommon_pre (p := p) h2.le c2 c0.le hT1 (by linarith)) (Real.exp_pos _).le

/-! ### The conclusions with a common bound -/

/-- (67.1) [eq:commonblock]: pairs of blocks at every distance, on tori of scaled side at least
`10 N'` and on the plane. -/
theorem common_pairs {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ C : ℝ, C₀ ≤ C → ∀ sg lam T N' : ℝ, IsEdgeSign sg → ∀ J : Set ℝ,
    CommonWindow C lam p T N' J → ∀ X : Space, X.SideGE (10 * N' / lam) →
      X.PairLe sg lam J fun d => ENNReal.ofReal
        (C * T ^ 2 * Real.exp (-(Real.log 2 / 8 * (lam * d / N')))) := by
  obtain ⟨C₀, h0, H⟩ := periodCommon_tori hp hp'
  refine ⟨C₀, h0, fun C hC sg lam T N' hsg J hw X hX => ?_⟩
  have ht := H C hC sg lam T N' hsg J hw
  have hlam := hw.lam_pos
  have hN0 : 0 < N' := by linarith [hw.size]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  cases X with
  | plane =>
    exact plane_pairLe hsg hlam hw.lam_le hw.meas hw.bound (A := C * T ^ 2)
      (a := Real.log 2 / 8 * (lam / N')) (by positivity)
      (fun d => ENNReal.ofReal_le_ofReal (le_of_eq
        (congrArg (fun r => C * T ^ 2 * Real.exp r) (by ring)))) ht
  | torus l hl => exact ht l hl (Nat.ceil_le.2 hX) J subset_rfl hw.meas

/-- The spectral statement on the whole window, after (67.2) [eq:commonupper]. -/
theorem common_localized {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ C : ℝ, C₀ ≤ C → ∀ sg lam T N' : ℝ, IsEdgeSign sg → ∀ J : Set ℝ,
    CommonWindow C lam p T N' J → PlaneLocalized (invDisorder lam) (branchSet sg lam J) := by
  obtain ⟨C₀, h0, H⟩ := periodCommon_tori hp hp'
  refine ⟨C₀, h0, fun C hC sg lam T N' hsg J hw => ?_⟩
  have hlam := hw.lam_pos
  have hN0 : 0 < N' := by linarith [hw.size]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact plane_localized hsg hlam hw.lam_le hw.meas hw.bound (A := C * T ^ 2)
    (a := Real.log 2 / 8 * (lam / N')) (by positivity)
    (fun d => ENNReal.ofReal_le_ofReal (le_of_eq
      (congrArg (fun r => C * T ^ 2 * Real.exp r) (by ring))))
    (H C hC sg lam T N' hsg J hw)

/-- The first bound of (67.2) [eq:commonupper], for every `D ≥ 12 N'`. -/
theorem common_radius {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ C : ℝ, C₀ ≤ C → ∀ sg lam T N' : ℝ, IsEdgeSign sg → ∀ J : Set ℝ,
    CommonWindow C lam p T N' J → ∀ X : Space, X.SideGE (10 * N' / lam) → ∀ D : ℝ, 12 * N' ≤ D →
      X.intensity (invDisorder lam) (branchSet sg lam J) (Space.ind fun _ r => D < lam * r) ≤
        ENNReal.ofReal (C * lam ^ 2 * T ^ 2 * N' ^ 2 * Real.exp (-(Real.log 2 / 32 * (D / N')))) *
          volume J := by
  obtain ⟨C1, h1, H1⟩ := common_pairs hp hp'
  obtain ⟨C2, h2, H2⟩ := common_localized hp hp'
  obtain ⟨C3, h3, H3⟩ := radius_tail
  set K := max C1 C2 with hK
  have hK1 : 1 ≤ K := h1.trans (le_max_left _ _)
  refine ⟨max K (136 * C3 * K), hK1.trans (le_max_left _ _), ?_⟩
  intro C hC sg lam T N' hsg J hw X hX D hD
  have cK : K ≤ C := (le_max_left _ _).trans hC
  have cK' : 136 * C3 * K ≤ C := (le_max_right _ _).trans hC
  have hw' := periodCommon_mono cK hw
  have hlam := hw.lam_pos
  have hN := hw.size
  have hN0 : 0 < N' := by linarith
  have hT0 : 0 < T := by linarith [hw.one_le]
  have hL := periodCommon_len hlam hw.lam_le
  have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set a := Real.log 2 / 8 * (lam / N') with ha
  have ha0 : 0 < a := by
    have : 0 < Real.log 2 := by linarith
    positivity
  have hside : X.SideGE (40 * scaleLen lam 1) := by
    cases X with
    | plane => trivial
    | torus l hl =>
      have h : 10 * N' / lam ≤ l := hX
      have : (40 * scaleLen lam 1 : ℝ) ≤ l := by
        refine le_trans ?_ h
        rw [le_div_iff₀ hlam]
        nlinarith
      exact this
  have hev : (fun (_ : ℝ) (r : ℕ) => D < lam * r) = fun (_ : ℝ) (r : ℕ) => D / lam < r := by
    funext _ r
    rw [div_lt_iff₀' hlam]
  have hR : (0 : ℕ) + 20 * scaleLen lam 1 ≤ D / lam := by
    rw [le_div_iff₀ hlam]
    push_cast
    nlinarith
  have h := H3 X sg lam hsg hlam hw.lam_le hside J hw.meas
    (fun _ => H2 K (le_max_right _ _) sg lam T N' hsg J hw') _
    (H1 K (le_max_left _ _) sg lam T N' hsg J hw' X hX) 0 (K * T ^ 2) a (by positivity) ha0
    (fun d _ => ENNReal.ofReal_le_ofReal (le_of_eq
      (congrArg (fun r => K * T ^ 2 * Real.exp r) (by rw [ha]; ring)))) (D / lam) hR
  rw [hev]
  refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have e1 : a * (D / lam) / 4 = Real.log 2 / 32 * (D / N') := by
    rw [ha]
    field_simp
    ring
  have e3 : lam ^ 4 * (1 + (a ^ 2)⁻¹) ≤ 136 * lam ^ 2 * N' ^ 2 := by
    have ha1 : 0.69 / 8 * (lam / N') ≤ a := by
      rw [ha]
      gcongr
    have : (a ^ 2)⁻¹ ≤ 135 * (N' / lam) ^ 2 := by
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      calc (135 * (N' / lam) ^ 2)⁻¹ ≤ (0.69 / 8 * (lam / N')) ^ 2 := by
            have e : (135 * (N' / lam) ^ 2)⁻¹ = 1 / 135 * (lam / N') ^ 2 := by field_simp
            rw [e, mul_pow]
            gcongr
            norm_num
        _ ≤ _ := by gcongr
    have hm1 : 1 ≤ (N' / lam) ^ 2 := one_le_pow₀ (by
      rw [one_le_div hlam]
      linarith [hw.lam_le])
    calc _ ≤ lam ^ 4 * (136 * (N' / lam) ^ 2) := by
          gcongr
          linarith
      _ = _ := by field_simp
  rw [e1]
  calc _ = C3 * K * T ^ 2 * (lam ^ 4 * (1 + (a ^ 2)⁻¹)) *
        Real.exp (-(Real.log 2 / 32 * (D / N'))) := by ring
    _ ≤ C3 * K * T ^ 2 * (136 * lam ^ 2 * N' ^ 2) *
        Real.exp (-(Real.log 2 / 32 * (D / N'))) := by gcongr
    _ = 136 * C3 * K * (lam ^ 2 * T ^ 2 * N' ^ 2 *
        Real.exp (-(Real.log 2 / 32 * (D / N')))) := by ring
    _ ≤ C * (lam ^ 2 * T ^ 2 * N' ^ 2 * Real.exp (-(Real.log 2 / 32 * (D / N')))) := by gcongr
    _ = _ := by ring

/-- The ratio of an upper bound of the tail and a lower bound of the density. -/
private theorem periodCommon_tail {X : Space} {sg lam : ℝ} (hsg : IsEdgeSign sg)
    (hlam : 0 < lam) {J : Set ℝ} (hJ : MeasurableSet J) (hv : 0 < volume J) {D a b q : ℝ}
    (hq : 0 ≤ q)
    (h1 : X.intensity (invDisorder lam) (branchSet sg lam J) (Space.ind fun _ r => D < lam * r) ≤
      ENNReal.ofReal a * volume J)
    (h2 : ENNReal.ofReal b * volume J ≤
      X.total (invDisorder lam) (branchSet sg lam J) fun _ => 1) (hab : a ≤ q * b) :
    X.IntensityTail (invDisorder lam) (branchSet sg lam J) (fun _ r => D < lam * r) q := by
  have hM : 0 < invDisorder lam := by
    unfold invDisorder
    positivity
  have hv' : 0 < volume (branchSet sg lam J) := by
    rw [volume_branchSet hsg hlam]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hv.ne'
  refine (X.intensityTail_iff hM ((measurableSet_branchSet_iff hsg hlam J).2 hJ) hv'
    (F := fun _ r => D < lam * r) fun r => MeasurableSet.const _).2 (h1.trans ?_)
  calc _ ≤ ENNReal.ofReal (q * b) * volume J := by gcongr
    _ = ENNReal.ofReal q * (ENNReal.ofReal b * volume J) := by
        rw [ENNReal.ofReal_mul hq, mul_assoc]
    _ ≤ _ := by gcongr

/-- The relative upper tail after (67.2) [eq:commonupper]: the ratio of the two bounds there. -/
theorem common_tail {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C₀ r₀ : ℝ, 1 ≤ C₀ ∧ 0 < r₀ ∧
    ∀ C : ℝ, C₀ ≤ C → ∀ sg lam T N' : ℝ, IsEdgeSign sg → ∀ J : Set ℝ,
    CommonWindow C lam p T N' J → 0 < volume J → ∀ X : Space, X.SideGE (10 * N' / lam) →
    X.SideGE (r₀ / lam) → ∀ D : ℝ, 12 * N' ≤ D →
      X.IntensityTail (invDisorder lam) (branchSet sg lam J) (fun _ r => D < lam * r)
        (C * N' ^ 2 * Real.exp (C * T ^ 2 - Real.log 2 / 32 * (D / N'))) := by
  obtain ⟨C1, h1, H1⟩ := common_radius hp hp'
  obtain ⟨r₀, c, C2, hr, hc, h2, H2⟩ := period_density
  refine ⟨max C1 (max (C1 / c) (C2 + 1)), r₀, h1.trans (le_max_left _ _), hr, ?_⟩
  intro C hC sg lam T N' hsg J hw hv X hX hX' D hD
  have cC1 : C1 ≤ C := (le_max_left _ _).trans hC
  have cC2 : C1 / c ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans hC)
  have cC3 : C2 + 1 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans hC)
  have hC0 : 0 < C := by linarith
  have hw' := periodCommon_mono cC1 hw
  have hlam := hw.lam_pos
  refine periodCommon_tail hsg hlam hw.meas hv (by positivity)
    (H1 C1 le_rfl sg lam T N' hsg J hw' X hX D hD)
    (H2 sg lam T hsg hlam hw.lam_le hw.one_le J hw.meas
      (fun u hu => by linarith [hw.bound u hu]) X hX').1 ?_
  have e3 : T ^ 2 ≤ Real.exp (T ^ 2) := by linarith [Real.add_one_le_exp (T ^ 2)]
  have e5 : C1 ≤ C * c := by rwa [div_le_iff₀ hc] at cC2
  have hE : Real.exp (T ^ 2) * Real.exp (-(Real.log 2 / 32 * (D / N'))) ≤
      Real.exp (C * T ^ 2 - Real.log 2 / 32 * (D / N')) * Real.exp (-(C2 * T ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_right cC3 (sq_nonneg T)]
  calc _ ≤ C * c * lam ^ 2 * Real.exp (T ^ 2) * N' ^ 2 *
        Real.exp (-(Real.log 2 / 32 * (D / N'))) := by gcongr
    _ = C * c * lam ^ 2 * N' ^ 2 * (Real.exp (T ^ 2) *
        Real.exp (-(Real.log 2 / 32 * (D / N')))) := by ring
    _ ≤ C * c * lam ^ 2 * N' ^ 2 * (Real.exp (C * T ^ 2 - Real.log 2 / 32 * (D / N')) *
        Real.exp (-(C2 * T ^ 2))) := by gcongr
    _ = _ := by ring

end AndersonEdge
