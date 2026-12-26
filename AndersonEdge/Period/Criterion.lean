module

public import AndersonEdge.Count.Tail
public import AndersonEdge.Period.Plane
public import AndersonEdge.Period.Radius
public import AndersonEdge.Plane.Total
public import AndersonEdge.Window.Density

/-!
# The periodic criterion

(10.3) [disp:two-cuts:3], the spectral statement on the plane, (10.4) [disp:two-cuts:4] and the
relative radius at the end of §10.1 [ss:two-cuts:1], from one test (10.1) [disp:two-cuts:1] at
almost every `u` of a window, on tori and on the plane, at both edges.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The hypotheses of §10.1 [ss:two-cuts:1] on a window: the test (10.1) [disp:two-cuts:1] on the
torus of side `m` at almost every `u ∈ J`, with common parameters and `κ ≤ 1/2`. -/
structure PeriodWindow (C lam p T B : ℝ) (J : Set ℝ) (m : ℕ) [NeZero m] : Prop where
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
  /-- The scaled period `N = m λ` is at least `2048`. -/
  size : 2048 ≤ m * lam
  /-- (10.1) [disp:two-cuts:1] at almost every parameter. -/
  test : ∀ᵐ u ∂volume.restrict J, PeriodTest lam u p B m
  /-- `κ ≤ 1/2`. -/
  ratio : periodRatio C T (m * lam) B ≤ 1 / 2

/-! ### Lengths and the ratio `κ` -/

/-- The length `L = ⌈1/λ⌉` is positive, with `λ L ≤ 5/4`. -/
private theorem periodCriterion_len {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 4) :
    lam * scaleLen lam 1 ≤ 5 / 4 ∧ 1 ≤ scaleLen lam 1 := by
  have e : scaleLen lam 1 = ⌈1 / lam⌉₊ := by simp [scaleLen, formLen]
  rw [e]
  have b := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / lam)).le
  have d := mul_le_mul_of_nonneg_left b h0.le
  have hi : lam * (1 / lam) = 1 := by field_simp
  rw [mul_add, hi, mul_one] at d
  exact ⟨by linarith, Nat.one_le_ceil_iff.2 (by positivity)⟩

/-- A side of scaled length at least `2048` is at least `1000 L`. -/
private theorem periodCriterion_side {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 4) {m : ℕ}
    (hN : 2048 ≤ m * lam) : 1000 * scaleLen lam 1 ≤ m := by
  have h := (periodCriterion_len h0 h1).1
  have : (1000 * scaleLen lam 1 : ℝ) ≤ m := by nlinarith
  exact_mod_cast this

/-- `κ` is positive. -/
private theorem periodCriterion_ratio_pos {C T N B : ℝ} (h : 0 < C) (hT : 0 < T) (hN : 0 < N) :
    0 < periodRatio C T N B := by
  unfold periodRatio; positivity

/-- `κ` grows with the constant. -/
private theorem periodCriterion_ratio_mono {C C' T N B : ℝ} (h : C ≤ C') (hN : 0 ≤ N) :
    periodRatio C T N B ≤ periodRatio C' T N B := by
  unfold periodRatio; gcongr

/-- The hypotheses on a window with a larger constant give those with a smaller one. -/
private theorem periodCriterion_mono {C C' lam p T B : ℝ} {J : Set ℝ} {m : ℕ} [NeZero m]
    (h : C ≤ C') (hw : PeriodWindow C' lam p T B J m) : PeriodWindow C lam p T B J m :=
  ⟨hw.lam_pos, hw.lam_le, hw.meas, hw.one_le, hw.bound, hw.size, hw.test,
    (periodCriterion_ratio_mono h (by linarith [hw.size])).trans hw.ratio⟩

/-! ### The pairs on tori -/

/-- `C₂ T √(C T^{1+p}) ≤ C T²` for `C ≥ C₂²`. -/
private theorem periodCriterion_pre {C₂ C T p : ℝ} (h2 : 0 ≤ C₂) (hC : C₂ ^ 2 ≤ C) (hC0 : 0 ≤ C)
    (hT : 1 ≤ T) (hp : p ≤ 1) : C₂ * T * Real.sqrt (C * T ^ (1 + p)) ≤ C * T ^ 2 := by
  have h1 : T ^ (1 + p) ≤ T ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith)
  have h3 : C₂ * Real.sqrt (C * T ^ (1 + p)) ≤ C * T := by
    have : C₂ * Real.sqrt (C * T ^ (1 + p)) = Real.sqrt (C₂ ^ 2 * (C * T ^ (1 + p))) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2]
    rw [this]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ = C₂ ^ 2 * C * T ^ (1 + p) := by ring
      _ ≤ C * C * T ^ 2 := by gcongr
      _ = _ := by ring
  calc _ = T * (C₂ * Real.sqrt (C * T ^ (1 + p))) := by ring
    _ ≤ T * (C * T) := by gcongr
    _ = _ := by ring

/-- (10.3) [disp:two-cuts:3] on every torus of side at least `10 m`, for every Borel subset of the
window: the near bound below `6 m` and the far bound from there on. -/
private theorem periodCriterion_tori {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∀ sg lam T B : ℝ, IsEdgeSign sg →
    ∀ (J : Set ℝ) (m : ℕ) [NeZero m], PeriodWindow C lam p T B J m →
      ToriPairLe sg lam J (fun d => ENNReal.ofReal (C * T ^ 2 * if d < 6 * m then 1 else
        periodRatio C T (m * lam) B ^ ((d : ℝ) / (8 * m)))) (10 * m) := by
  obtain ⟨C1, h1, H1⟩ := pair_near
  obtain ⟨C2, h2, H2⟩ := pair_of_rate hp hp'
  obtain ⟨C3, h3, H3⟩ := blockRate_sharp hp hp'
  refine ⟨max C3 (max C1 (C2 ^ 2)), h3.trans (le_max_left _ _), ?_⟩
  intro C hC sg lam T B hsg J m _ hw l hl hlm J' hJJ hJ'
  have c3 : C3 ≤ C := (le_max_left _ _).trans hC
  have c1 : C1 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans hC)
  have c2 : C2 ^ 2 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans hC)
  have c0 : 0 < C := by linarith
  obtain ⟨hlam, hlam', hJ, hT1, hT, hN, ht, hκ⟩ := hw
  have hT0 : 0 < T := by linarith
  have : NeZero l := ⟨hl.ne'⟩
  have hT' : ∀ u ∈ J', 1 + |u| ≤ T := fun u hu => hT u (hJJ hu)
  have hL := periodCriterion_side hlam hlam' hN
  have hκ0 : 0 < periodRatio C T (m * lam) B :=
    periodCriterion_ratio_pos c0 hT0 (by linarith)
  intro x y
  by_cases hd : torusDist x y < 6 * m
  · refine (H1 sg lam T hsg hlam hlam' J' hJ' hT' l hl (by omega) x y).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [ite_eq_left hd]
    calc C1 * T ≤ C * T ^ 2 := by gcongr; nlinarith
      _ = _ := by ring
  · have hr : ∀ᵐ u ∂volume.restrict J', BlockRate sg lam u p (C * T ^ (1 + p))
        (Real.log (periodRatio C T (m * lam) B)⁻¹ / (2 * m)) (4 * m) l := by
      filter_upwards [ae_mono (Measure.restrict_mono hJJ le_rfl) ht, ae_restrict_mem hJ']
        with u hu hu'
      exact H3 C c3 sg lam u T B hsg hlam hlam' (hT' u hu') m hN hu hκ l hlm
    have hlog : 0 ≤ Real.log (periodRatio C T (m * lam) B)⁻¹ :=
      Real.log_nonneg (by rw [one_le_inv₀ hκ0]; linarith)
    refine (H2 sg lam T _ _ hsg hlam hlam' (by positivity) (by positivity) J' hJ' hT' (4 * m) l
      (by omega) hr x y (by omega)).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [ite_eq_right hd]
    have e : Real.exp (-(Real.log (periodRatio C T (m * lam) B)⁻¹ / (2 * m) *
        torusDist x y / 4)) = periodRatio C T (m * lam) B ^ ((torusDist x y : ℝ) / (8 * m)) := by
      rw [Real.rpow_def_of_pos hκ0, Real.log_inv]
      exact congrArg Real.exp (by ring)
    rw [e]
    exact mul_le_mul_of_nonneg_right
      (periodCriterion_pre (p := p) h2.le c2 c0.le hT1 (by linarith)) (by positivity)

/-- The bound of (10.3) [disp:two-cuts:3] is exponential at every distance, with the positive rate
`log(1/κ) / (8 m)`. -/
private theorem periodCriterion_rate {C lam p T B : ℝ} {J : Set ℝ} {m : ℕ} [NeZero m]
    (hC : 1 ≤ C) (hw : PeriodWindow C lam p T B J m) :
    0 < Real.log (periodRatio C T (m * lam) B)⁻¹ / (8 * m) ∧
    ∀ d : ℕ, ENNReal.ofReal (C * T ^ 2 * if d < 6 * m then 1 else
        periodRatio C T (m * lam) B ^ ((d : ℝ) / (8 * m))) ≤
      ENNReal.ofReal (C * T ^ 2 * (periodRatio C T (m * lam) B)⁻¹ *
        Real.exp (-(Real.log (periodRatio C T (m * lam) B)⁻¹ / (8 * m) * d))) := by
  have hT0 : 0 < T := by linarith [hw.one_le]
  have hκ0 : 0 < periodRatio C T (m * lam) B :=
    periodCriterion_ratio_pos (by linarith) hT0 (by linarith [hw.size])
  have hκ1 := hw.ratio
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set κ := periodRatio C T (m * lam) B
  have hlog : 0 < Real.log κ⁻¹ := Real.log_pos (by rw [one_lt_inv₀ hκ0]; linarith)
  refine ⟨by positivity, fun d => ENNReal.ofReal_le_ofReal ?_⟩
  have e : Real.exp (-(Real.log κ⁻¹ / (8 * m) * d)) = κ ^ ((d : ℝ) / (8 * m)) := by
    rw [Real.rpow_def_of_pos hκ0, Real.log_inv]
    exact congrArg Real.exp (by ring)
  have h1 : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ0).2 (by linarith)
  have hA : 0 ≤ C * T ^ 2 := by positivity
  rw [e, mul_assoc (C * T ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ hA
  split_ifs with h
  · have h2 : (d : ℝ) / (8 * m) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (d : ℝ) < 6 * m := by exact_mod_cast h
      linarith
    have h3 := Real.rpow_le_rpow_of_exponent_ge hκ0 (by linarith) h2
    rw [Real.rpow_one] at h3
    calc (1 : ℝ) = κ⁻¹ * κ := (inv_mul_cancel₀ hκ0.ne').symm
      _ ≤ _ := by gcongr
  · exact le_mul_of_one_le_left (by positivity) h1

/-! ### The conclusions of §10.1 -/

/-- (10.3) [disp:two-cuts:3] on tori of scaled side at least `10 N` and on the plane. -/
theorem period_pairs {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ C : ℝ, C₀ ≤ C → ∀ sg lam T B : ℝ, IsEdgeSign sg → ∀ (J : Set ℝ) (m : ℕ) [NeZero m],
    PeriodWindow C lam p T B J m → ∀ X : Space, X.SideGE (10 * m) →
      X.PairLe sg lam J fun d => ENNReal.ofReal (C * T ^ 2 * if d < 6 * m then 1 else
        periodRatio C T (m * lam) B ^ ((d : ℝ) / (8 * m))) := by
  obtain ⟨C₀, h0, H⟩ := periodCriterion_tori hp hp'
  refine ⟨C₀, h0, fun C hC sg lam T B hsg J m _ hw X hX => ?_⟩
  have ht := H C hC sg lam T B hsg J m hw
  cases X with
  | plane =>
    obtain ⟨ha, hexp⟩ := periodCriterion_rate (h0.trans hC) hw
    exact plane_pairLe hsg hw.lam_pos hw.lam_le hw.meas hw.bound ha hexp ht
  | torus l hl =>
    have h : (10 * m : ℝ) ≤ l := hX
    exact ht l hl (by exact_mod_cast h) J subset_rfl hw.meas

/-- The spectral statement after (10.3) [disp:two-cuts:3]: on the plane the spectrum in the window
is almost surely pure point with simple, exponentially localized eigenfunctions. -/
theorem period_localized {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ C : ℝ, C₀ ≤ C → ∀ sg lam T B : ℝ, IsEdgeSign sg → ∀ (J : Set ℝ) (m : ℕ) [NeZero m],
    PeriodWindow C lam p T B J m → PlaneLocalized (invDisorder lam) (branchSet sg lam J) := by
  obtain ⟨C₀, h0, H⟩ := periodCriterion_tori hp hp'
  refine ⟨C₀, h0, fun C hC sg lam T B hsg J m _ hw => ?_⟩
  obtain ⟨ha, hexp⟩ := periodCriterion_rate (h0.trans hC) hw
  exact plane_localized hsg hw.lam_pos hw.lam_le hw.meas hw.bound ha hexp
    (H C hC sg lam T B hsg J m hw)

/-- The first line of (10.4) [disp:two-cuts:4], per unit of energy: `|branchSet J| = λ² |J|`. No
test is needed. -/
theorem period_density : ∃ r₀ c C : ℝ, 0 < r₀ ∧ 0 < c ∧ 0 < C ∧ ∀ sg lam T : ℝ, IsEdgeSign sg →
    0 < lam → lam ≤ 1 / 4 → 1 ≤ T → ∀ J : Set ℝ, MeasurableSet J → (∀ u ∈ J, |u| ≤ T) →
    ∀ X : Space, X.SideGE (r₀ / lam) →
      ENNReal.ofReal (c * lam ^ 2 * Real.exp (-(C * T ^ 2))) * volume J ≤
          X.total (invDisorder lam) (branchSet sg lam J) (fun _ => 1) ∧
        X.total (invDisorder lam) (branchSet sg lam J) (fun _ => 1) ≤
          ENNReal.ofReal (C * T * lam ^ 2) * volume J := by
  obtain ⟨r₀, c, C, hr, hc, hC, H⟩ := local_density
  refine ⟨r₀, c, 4 * C, hr, hc, by positivity, ?_⟩
  intro sg lam T hsg hlam hlam' hT J hJ hJT X hX
  have hJ' := (measurableSet_branchSet_iff hsg hlam J).2 hJ
  have h2 : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hE : ∀ E ∈ branchSet sg lam J, |sg * E - shiftedEdge lam| ≤ T * lam ^ 2 := by
    rintro _ ⟨u, hu, rfl⟩
    have e : sg * branchEnergy sg lam u - shiftedEdge lam = -(lam ^ 2 * u) := by
      rw [branchEnergy, ← mul_assoc, h2, one_mul]; ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg lam), mul_comm]
    exact mul_le_mul_of_nonneg_right (hJT u hu) (sq_nonneg _)
  have hv := volume_branchSet hsg hlam J
  have e1 : ENNReal.ofReal (c * lam ^ 2 * Real.exp (-(4 * C * T ^ 2))) * volume J =
      ENNReal.ofReal (c * Real.exp (-(C * (2 * T) ^ 2))) * volume (branchSet sg lam J) := by
    rw [hv, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact congrArg (fun r => ENNReal.ofReal r * volume J) (by ring_nf)
  have e2 : ENNReal.ofReal (4 * C * T * lam ^ 2) * volume J =
      ENNReal.ofReal (4 * C * T) * volume (branchSet sg lam J) := by
    rw [hv, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rw [e1, e2]
  have key : ∀ (l : ℕ) (hl : 0 < l), r₀ / lam ≤ l → ∀ J : Set ℝ, MeasurableSet J →
      (∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ 2 * T * lam ^ 2) →
      ENNReal.ofReal (c * Real.exp (-(C * (2 * T) ^ 2))) * volume J ≤
          (Space.torus l hl).total (invDisorder lam) J (fun _ => 1) ∧
        (Space.torus l hl).total (invDisorder lam) J (fun _ => 1) ≤
          ENNReal.ofReal (4 * C * T) * volume J := fun l hl hlr J hJ hJ2 => by
    have h := H sg lam (2 * T) hsg hlam hlam' (by linarith) J hJ hJ2 l hl hlr
    exact ⟨h.1, h.2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (by nlinarith [mul_pos hC (by linarith : 0 < T)])) le_rfl)⟩
  have hTl : 0 < T * lam ^ 2 := by
    have : 0 < T := by linarith
    positivity
  cases X with
  | torus l hl =>
    exact key l hl hX _ hJ' fun E hE' => (hE E hE').trans (by linarith)
  | plane =>
    refine total_of_tori (M := invDisorder lam) (by unfold invDisorder; positivity)
      (G := {E | |sg * E - shiftedEdge lam| < 2 * T * lam ^ 2})
      (isOpen_lt (by fun_prop) continuous_const) ENNReal.ofReal_ne_top ⌈r₀ / lam⌉₊ ?_ ?_ hJ'
    · intro l hl hlr J hJG hJ
      exact key l hl (Nat.ceil_le.1 hlr) J hJ fun E hE => (hJG hE).le
    · intro E hE'
      have h3 : |sg * E - shiftedEdge lam| < 2 * T * lam ^ 2 := by linarith [hE E hE']
      exact h3

/-- The second line of (10.4) [disp:two-cuts:4], for every `D ≥ 12 N`. -/
theorem period_radius {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ C : ℝ, C₀ ≤ C → ∀ sg lam T B : ℝ, IsEdgeSign sg → ∀ (J : Set ℝ) (m : ℕ) [NeZero m],
    PeriodWindow C lam p T B J m → ∀ X : Space, X.SideGE (10 * m) → ∀ D : ℝ,
    12 * (m * lam) ≤ D →
      X.intensity (invDisorder lam) (branchSet sg lam J) (Space.ind fun _ r => D < lam * r) ≤
        ENNReal.ofReal (C * lam ^ 2 * T ^ 2 * (m * lam) ^ 2 *
          periodRatio C T (m * lam) B ^ (D / (32 * (m * lam)))) * volume J := by
  obtain ⟨C1, h1, H1⟩ := period_pairs hp hp'
  obtain ⟨C2, h2, H2⟩ := period_localized hp hp'
  obtain ⟨C3, h3, H3⟩ := radius_tail
  set K := max C1 C2 with hK
  have hK1 : 1 ≤ K := h1.trans (le_max_left _ _)
  refine ⟨max K (135 * C3 * K), hK1.trans (le_max_left _ _), ?_⟩
  intro C hC sg lam T B hsg J m _ hw X hX D hD
  have cK : K ≤ C := (le_max_left _ _).trans hC
  have cK' : 135 * C3 * K ≤ C := (le_max_right _ _).trans hC
  have hw' := periodCriterion_mono cK hw
  have hlam := hw.lam_pos
  have hT0 : 0 < T := by linarith [hw.one_le]
  have hN := hw.size
  have hN0 : (0 : ℝ) < m * lam := by linarith
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL := periodCriterion_side hlam hw.lam_le hN
  have hL1 := (periodCriterion_len hlam hw.lam_le).2
  have hL' : (1000 * scaleLen lam 1 : ℝ) ≤ m := by exact_mod_cast hL
  have hL1' : (1 : ℝ) ≤ scaleLen lam 1 := by exact_mod_cast hL1
  set κ := periodRatio K T (m * lam) B with hκd
  have hκ0 : 0 < κ := periodCriterion_ratio_pos (by linarith) hT0 hN0
  have hκ1 : κ ≤ 1 / 2 := hw'.ratio
  set a := Real.log κ⁻¹ / (8 * m) with ha
  have hl2 : (0.69 : ℝ) ≤ Real.log κ⁻¹ := by
    have : (2 : ℝ) ≤ κ⁻¹ := by rw [le_inv_comm₀ (by norm_num) hκ0]; linarith
    have := Real.log_le_log (by norm_num) this
    linarith [Real.log_two_gt_d9]
  have ha0 : 0 < a := by
    have : 0 < Real.log κ⁻¹ := by linarith
    positivity
  have hside : X.SideGE (40 * scaleLen lam 1) := by
    cases X with
    | plane => trivial
    | torus l hl =>
      have h : (10 * m : ℝ) ≤ l := hX
      have : (40 * scaleLen lam 1 : ℝ) ≤ l := by linarith
      exact this
  have hev : (fun (_ : ℝ) (r : ℕ) => D < lam * r) = fun (_ : ℝ) (r : ℕ) => D / lam < r := by
    funext _ r
    rw [div_lt_iff₀' hlam]
  have hR : (6 * m : ℕ) + 20 * scaleLen lam 1 ≤ D / lam := by
    rw [le_div_iff₀ hlam]
    push_cast
    have : (6 * m + 20 * scaleLen lam 1 : ℝ) * lam ≤ 12 * m * lam :=
      mul_le_mul_of_nonneg_right (by linarith) hlam.le
    linarith
  have h := H3 X sg lam hsg hlam hw.lam_le hside J hw.meas
    (fun _ => H2 K (le_max_right _ _) sg lam T B hsg J m hw') _
    (H1 K (le_max_left _ _) sg lam T B hsg J m hw' X hX) (6 * m) (K * T ^ 2) a (by positivity) ha0
    (fun d hd => ENNReal.ofReal_le_ofReal (le_of_eq (by
      rw [ite_eq_right (not_lt.2 hd), ha, Real.rpow_def_of_pos hκ0, Real.log_inv]
      exact congrArg (fun r => K * T ^ 2 * Real.exp r) (by ring)))) (D / lam) hR
  rw [hev]
  refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have e1 : Real.exp (-(a * (D / lam) / 4)) = κ ^ (D / (32 * (m * lam))) := by
    rw [Real.rpow_def_of_pos hκ0, ha, Real.log_inv]
    exact congrArg Real.exp (by field_simp; ring)
  have e2 : κ ^ (D / (32 * (m * lam))) ≤ periodRatio C T (m * lam) B ^ (D / (32 * (m * lam))) :=
    Real.rpow_le_rpow hκ0.le (periodCriterion_ratio_mono cK hN0.le) (by
      have : 0 ≤ D := by linarith
      positivity)
  have e3 : lam ^ 4 * (1 + (a ^ 2)⁻¹) ≤ 135 * lam ^ 2 * (m * lam) ^ 2 := by
    have ha1 : 0.69 / (8 * (m : ℝ)) ≤ a := by rw [ha]; gcongr
    have : (a ^ 2)⁻¹ ≤ 134.5 * (m : ℝ) ^ 2 := by
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      calc (134.5 * (m : ℝ) ^ 2)⁻¹ ≤ (0.69 / (8 * (m : ℝ))) ^ 2 := by
            rw [div_pow, mul_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg (m : ℝ)]
        _ ≤ _ := by gcongr
    have hm1 : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
    have hm2 : (2 : ℝ) ≤ m ^ 2 := by nlinarith
    calc _ ≤ lam ^ 4 * (135 * m ^ 2) := by gcongr; linarith
      _ = _ := by ring
  rw [e1]
  have h0 : (0 : ℝ) ≤ κ ^ (D / (32 * (m * lam))) := by positivity
  calc _ = C3 * K * T ^ 2 * (lam ^ 4 * (1 + (a ^ 2)⁻¹)) * κ ^ (D / (32 * (m * lam))) := by ring
    _ ≤ C3 * K * T ^ 2 * (135 * lam ^ 2 * (m * lam) ^ 2) *
        periodRatio C T (m * lam) B ^ (D / (32 * (m * lam))) := by gcongr
    _ = 135 * C3 * K * (lam ^ 2 * T ^ 2 * (m * lam) ^ 2 *
        periodRatio C T (m * lam) B ^ (D / (32 * (m * lam)))) := by ring
    _ ≤ C * (lam ^ 2 * T ^ 2 * (m * lam) ^ 2 *
        periodRatio C T (m * lam) B ^ (D / (32 * (m * lam)))) := by
        have := h0.trans e2
        gcongr
    _ = _ := by ring

/-- The ratio of an upper bound of the tail and a lower bound of the density. -/
private theorem periodCriterion_tail {X : Space} {sg lam : ℝ} (hsg : IsEdgeSign sg)
    (hlam : 0 < lam) {J : Set ℝ} (hJ : MeasurableSet J) (hv : 0 < volume J) {D a b q : ℝ}
    (hq : 0 ≤ q)
    (h1 : X.intensity (invDisorder lam) (branchSet sg lam J) (Space.ind fun _ r => D < lam * r) ≤
      ENNReal.ofReal a * volume J)
    (h2 : ENNReal.ofReal b * volume J ≤
      X.total (invDisorder lam) (branchSet sg lam J) fun _ => 1) (hab : a ≤ q * b) :
    X.IntensityTail (invDisorder lam) (branchSet sg lam J) (fun _ r => D < lam * r) q := by
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hv' : 0 < volume (branchSet sg lam J) := by
    rw [volume_branchSet hsg hlam]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hv.ne'
  refine (X.intensityTail_iff hM ((measurableSet_branchSet_iff hsg hlam J).2 hJ) hv'
    (F := fun _ r => D < lam * r) fun r => MeasurableSet.const _).2 (h1.trans ?_)
  calc _ ≤ ENNReal.ofReal (q * b) * volume J := by gcongr
    _ = ENNReal.ofReal q * (ENNReal.ofReal b * volume J) := by
        rw [ENNReal.ofReal_mul hq, mul_assoc]
    _ ≤ _ := by gcongr

/-- The radius for a relative exceptional intensity at most `q`, end of §10.1 [ss:two-cuts:1]:
`D = C N (1 + (T² + log(1/q)) / log N)` when `κ ≤ N⁻⁴`. -/
theorem period_quantile {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C₀ r₀ : ℝ, 1 ≤ C₀ ∧ 0 < r₀ ∧
    ∀ C : ℝ, C₀ ≤ C → ∀ sg lam T B : ℝ, IsEdgeSign sg → ∀ (J : Set ℝ) (m : ℕ) [NeZero m],
    PeriodWindow C lam p T B J m → 0 < volume J →
    periodRatio C T (m * lam) B ≤ (m * lam) ^ (-4 : ℝ) → ∀ X : Space, X.SideGE (10 * m) →
    X.SideGE (r₀ / lam) → ∀ q : ℝ, 0 < q → q < 1 →
      X.IntensityTail (invDisorder lam) (branchSet sg lam J) (fun _ r =>
        C * (m * lam) * (1 + (T ^ 2 + Real.log (1 / q)) / Real.log (m * lam)) < lam * r) q := by
  obtain ⟨C1, h1, H1⟩ := period_radius hp hp'
  obtain ⟨r₀, c, C2, hr, hc, h2, H2⟩ := period_density
  set K := Real.log (max 1 (C1 / c)) with hK
  have hK0 : 0 ≤ K := Real.log_nonneg (le_max_left _ _)
  have hKe : C1 / c ≤ Real.exp K := by
    rw [hK, Real.exp_log (by positivity)]; exact le_max_right _ _
  refine ⟨max C1 (8 * (K + C2 + 3)), r₀, h1.trans (le_max_left _ _), hr, ?_⟩
  intro C hC sg lam T B hsg J m _ hw hv hκ X hX hX' q hq hq'
  have cC1 : C1 ≤ C := (le_max_left _ _).trans hC
  have cK : 8 * (K + C2 + 3) ≤ C := (le_max_right _ _).trans hC
  have hC0 : 0 < C := by linarith
  have hw' := periodCriterion_mono cC1 hw
  have hlam := hw.lam_pos
  have hT1 := hw.one_le
  have hT0 : 0 < T := by linarith
  set N : ℝ := (m : ℝ) * lam with hNd
  have hN : 2048 ≤ N := hw.size
  have hN0 : 0 < N := by linarith
  set ℓ := Real.log N with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hN0]; linarith [Real.exp_one_lt_d9]
  set Q := Real.log (1 / q) with hQ
  have hQ0 : 0 ≤ Q := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hq).2 hq'.le)
  set D := C * N * (1 + (T ^ 2 + Q) / ℓ) with hD
  have hDN : D / N = C * (1 + (T ^ 2 + Q) / ℓ) := by rw [hD]; field_simp
  have hD12 : 12 * N ≤ D := by
    have : 0 ≤ (T ^ 2 + Q) / ℓ := by positivity
    rw [hD]
    have h3 : 12 ≤ C := by linarith
    calc 12 * N ≤ C * N * 1 := by nlinarith
      _ ≤ _ := by gcongr; linarith
  refine periodCriterion_tail hsg hlam hw.meas hv hq.le
    (H1 C1 le_rfl sg lam T B hsg J m hw' X hX D hD12)
    (H2 sg lam T hsg hlam hw.lam_le hT1 J hw.meas
      (fun u hu => by linarith [hw.bound u hu]) X hX').1 ?_
  have hκ0 : 0 < periodRatio C1 T N B := periodCriterion_ratio_pos (by linarith) hT0 hN0
  have hκ1 : periodRatio C1 T N B ≤ N ^ (-4 : ℝ) :=
    (periodCriterion_ratio_mono cC1 hN0.le).trans hκ
  have e1 : periodRatio C1 T N B ^ (D / (32 * N)) ≤ Real.exp (-(C / 8) * (ℓ + T ^ 2 + Q)) := by
    refine (Real.rpow_le_rpow hκ0.le hκ1 (by positivity)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul hN0.le, Real.rpow_def_of_pos hN0, ← hℓ]
    have : D / (32 * N) = C / 32 * (1 + (T ^ 2 + Q) / ℓ) := by
      calc D / (32 * N) = D / N / 32 := by ring
        _ = _ := by rw [hDN]; ring
    have hℓ0 : ℓ ≠ 0 := by linarith
    exact congrArg Real.exp (by rw [this]; field_simp; ring)
  have e2 : N ^ 2 = Real.exp (2 * ℓ) := by
    rw [hℓ, mul_comm, Real.exp_mul, Real.exp_log hN0]; norm_num
  have e3 : T ^ 2 ≤ Real.exp (T ^ 2) := by linarith [Real.add_one_le_exp (T ^ 2)]
  have e4 : q = Real.exp (-Q) := by
    rw [hQ, one_div, Real.log_inv, neg_neg, Real.exp_log hq]
  have e5 : C1 ≤ c * Real.exp K := by rw [div_le_iff₀ hc] at hKe; linarith
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT1
  calc C1 * lam ^ 2 * T ^ 2 * N ^ 2 * periodRatio C1 T N B ^ (D / (32 * N))
      ≤ c * Real.exp K * lam ^ 2 * Real.exp (T ^ 2) * Real.exp (2 * ℓ) *
          Real.exp (-(C / 8) * (ℓ + T ^ 2 + Q)) := by rw [e2]; gcongr
    _ = c * lam ^ 2 * Real.exp (K + T ^ 2 + 2 * ℓ + -(C / 8) * (ℓ + T ^ 2 + Q)) := by
        simp only [Real.exp_add]; ring
    _ ≤ c * lam ^ 2 * Real.exp (-Q + -(C2 * T ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have a1 : K + C2 + 3 ≤ C / 8 := by linarith
        have a2 : (K + C2 + 3) * (ℓ + T ^ 2 + Q) ≤ C / 8 * (ℓ + T ^ 2 + Q) := by gcongr
        have a3 : 0 ≤ C2 * ℓ := by positivity
        have a4 : 0 ≤ (K + C2) * Q := by positivity
        have a5 : 0 ≤ K * T ^ 2 := by positivity
        have a6 : K * 1 ≤ K * ℓ := by gcongr
        nlinarith
    _ = q * (c * lam ^ 2 * Real.exp (-(C2 * T ^ 2))) := by rw [Real.exp_add, ← e4]; ring

end AndersonEdge
