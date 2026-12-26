module

public import AndersonEdge.Lists.ListCharge
public import AndersonEdge.Warm.FreeFourth
public import AndersonEdge.Warm.FreeRoot
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Lists of probability columns at time zero (§17.1 [sub:warm-1], §19 [sec:primary])
-/

@[expose] public section

open Matrix Filter
open Anderson2D Anderson2D.Flow Anderson2D.Evol Anderson2D.Free Anderson2D.CommonJump
open Anderson2D.Stage

noncomputable section

namespace AndersonEdge

/-! ### Distances on the torus -/

/-- The cyclic distance is the absolute value of the least representative. -/
private theorem listStart_cyclic {n : ℕ} [NeZero n] (x y : ZMod n) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  have h : y - x = -(x - y) := (neg_sub _ _).symm
  rw [cyclicDist, h, ZMod.valMinAbs_natAbs_eq_min, ZMod.neg_val]
  split_ifs with h0
  · simp [h0]
  · rfl

/-- The triangle inequality of the max distance on the torus. -/
private theorem listStart_triangle {l : ℕ} [NeZero l] (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have key : ∀ a b c : ZMod l, cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
    intro a b c
    simp only [listStart_cyclic]
    have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
    rw [sub_add_sub_cancel] at h
    exact h.trans (Int.natAbs_add_le _ _)
  have h1 := key x.1 y.1 z.1
  have h2 := key x.2 y.2 z.2
  unfold torusDist
  omega

/-- The max distance on the torus is symmetric. -/
private theorem listStart_symm {l : ℕ} [NeZero l] (x y : Site l) :
    torusDist x y = torusDist y x := by
  unfold torusDist cyclicDist
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

/-! ### The chart of one frequency and the tent -/

/-- The chart `σ ↦ 2 arcsin(σ/2)` of one frequency, inverse to `k ↦ 2 sin(k/2)`. -/
def listStart_chart (σ : ℝ) : ℝ := 2 * Real.arcsin (σ / 2)

/-- The derivative `(1 − σ²/4)^{−1/2}` of the chart. -/
def listStart_jac (σ : ℝ) : ℝ := (Real.sqrt (1 - σ ^ 2 / 4))⁻¹

/-- The tent of half width `2w` at `s`, with value `1` at `s`. -/
def listStart_tent (s w q : ℝ) : ℝ := max 0 (1 - |q - s| / (2 * w))

/-- The tent is continuous. -/
private theorem listStart_tent_cont (s w : ℝ) : Continuous (listStart_tent s w) := by
  unfold listStart_tent
  fun_prop

/-- The tent is nonnegative. -/
private theorem listStart_tent_nonneg (s w q : ℝ) : 0 ≤ listStart_tent s w q := le_max_left _ _

/-- The tent is at most one. -/
private theorem listStart_tent_le {w : ℝ} (hw : 0 < w) (s q : ℝ) : listStart_tent s w q ≤ 1 := by
  refine max_le zero_le_one (sub_le_self _ ?_)
  positivity

/-- The tent vanishes at distance `2w` or more. -/
private theorem listStart_tent_zero {s w q : ℝ} (hw : 0 < w) (h : 2 * w ≤ |q - s|) :
    listStart_tent s w q = 0 := by
  have h1 : 1 ≤ |q - s| / (2 * w) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact max_eq_left (by linarith)

/-- The tent is at least one half at distance at most `w`. -/
private theorem listStart_tent_half {s w q : ℝ} (hw : 0 < w) (h : |q - s| ≤ w) :
    1 / 2 ≤ listStart_tent s w q := by
  have h1 : |q - s| / (2 * w) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact le_trans (by linarith) (le_max_right _ _)

/-- The tent is Lipschitz with constant `1/(2w)`. -/
private theorem listStart_tent_lip {w : ℝ} (hw : 0 < w) (s q q' : ℝ) :
    |listStart_tent s w q - listStart_tent s w q'| ≤ |q - q'| / (2 * w) := by
  unfold listStart_tent
  rw [max_comm 0 (1 - |q - s| / (2 * w)), max_comm 0 (1 - |q' - s| / (2 * w))]
  refine (abs_max_sub_max_le_abs (1 - |q - s| / (2 * w)) (1 - |q' - s| / (2 * w)) 0).trans ?_
  have h :(1 - |q - s| / (2 * w)) - (1 - |q' - s| / (2 * w)) =
      (|q' - s| - |q - s|) / (2 * w) := by ring
  rw [h, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * w)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
  rw [show q' - s - (q - s) = q' - q by ring, abs_sub_comm]

/-- The integral of `r` times the tent in `r²` is the half width of the tent. -/
private theorem listStart_tent_int {s w R : ℝ} (hw : 0 < w) (h1 : 0 ≤ s - 2 * w)
    (h2 : s + 2 * w ≤ R ^ 2) :
    ∫ r in (0 : ℝ)..R, r * listStart_tent s w (r ^ 2) = w := by
  have c := listStart_tent_cont s w
  have hsub : ∫ r in (0 : ℝ)..R, r * listStart_tent s w (r ^ 2) =
      (1 / 2) * ∫ q in (0 : ℝ)..R ^ 2, listStart_tent s w q := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := R)
      (f := fun r : ℝ => r ^ 2) (f' := fun r : ℝ => 2 * r) (g := listStart_tent s w)
      (fun x _ => by simpa using hasDerivAt_pow 2 x) (by fun_prop) c
    rw [zero_pow two_ne_zero] at h
    rw [← h, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [Function.comp_apply]
    ring
  have hzero : ∀ a b : ℝ, a ≤ b → (∀ q ∈ Set.Icc a b, 2 * w ≤ |q - s|) →
      ∫ q in a..b, listStart_tent s w q = 0 := by
    intro a b hab h
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun q hq => ?_]
    · exact intervalIntegral.integral_zero
    · rw [Set.uIcc_of_le hab] at hq
      exact listStart_tent_zero hw (h q hq)
  have hmid : ∫ q in (s - 2 * w)..(s + 2 * w), listStart_tent s w q = 2 * w := by
    have hL : ∫ q in (s - 2 * w)..s, listStart_tent s w q =
        ∫ q in (s - 2 * w)..s, (1 + (q - s) / (2 * w)) := by
      refine intervalIntegral.integral_congr fun q hq => ?_
      rw [Set.uIcc_of_le (by linarith)] at hq
      have e : |q - s| = s - q := by rw [abs_sub_comm, abs_of_nonneg (by linarith [hq.2])]
      have h0 : (s - q) / (2 * w) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [hq.1]
      simp only [listStart_tent, e, max_eq_right (sub_nonneg.2 h0)]
      ring
    have hR : ∫ q in s..(s + 2 * w), listStart_tent s w q =
        ∫ q in s..(s + 2 * w), (1 - (q - s) / (2 * w)) := by
      refine intervalIntegral.integral_congr fun q hq => ?_
      rw [Set.uIcc_of_le (by linarith)] at hq
      have e : |q - s| = q - s := abs_of_nonneg (by linarith [hq.1])
      have h0 : (q - s) / (2 * w) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [hq.2]
      simp only [listStart_tent, e, max_eq_right (sub_nonneg.2 h0)]
    have hD : ∀ x : ℝ, HasDerivAt (fun q : ℝ => (q - s) ^ 2 / (4 * w)) ((x - s) / (2 * w)) x := by
      intro x
      refine ((((hasDerivAt_id x).sub_const s).pow 2).div_const (4 * w)).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    have hI : ∀ a b : ℝ, ∫ q in a..b, (q - s) / (2 * w) =
        (b - s) ^ 2 / (4 * w) - (a - s) ^ 2 / (4 * w) := fun a b =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
        ((by fun_prop : Continuous fun q : ℝ => (q - s) / (2 * w)).intervalIntegrable _ _)
    have i1 : ∀ a b : ℝ, IntervalIntegrable (fun q : ℝ => (q - s) / (2 * w))
        MeasureTheory.volume a b := fun a b =>
      (by fun_prop : Continuous fun q : ℝ => (q - s) / (2 * w)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ s)
      (c.intervalIntegrable s _), hL, hR,
      intervalIntegral.integral_add intervalIntegrable_const (i1 _ _),
      intervalIntegral.integral_sub intervalIntegrable_const (i1 _ _), hI, hI,
      intervalIntegral.integral_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul, mul_one]
    field_simp
    ring
  have htot : ∫ q in (0 : ℝ)..R ^ 2, listStart_tent s w q = 2 * w := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 (s - 2 * w))
      (c.intervalIntegrable _ (R ^ 2)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (c.intervalIntegrable (s - 2 * w) (s + 2 * w)) (c.intervalIntegrable _ (R ^ 2)),
      hmid, hzero 0 (s - 2 * w) h1 fun q hq => ?_, hzero (s + 2 * w) (R ^ 2) h2 fun q hq => ?_]
    · ring
    · exact le_trans (by linarith [hq.1]) (le_abs_self _)
    · rw [abs_sub_comm]
      exact le_trans (by linarith [hq.2]) (le_abs_self _)
  rw [hsub, htot]
  ring

/-! ### Oscillatory integrals -/

/-- Integration by parts for `∫ A cos φ` when `|φ'| ≥ μ`. -/
private theorem listStart_parts {a b μ A0 A1 Q : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    {φ φ' φ'' A A' : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x, HasDerivAt φ' (φ'' x) x) (hA : ∀ x, HasDerivAt A (A' x) x)
    (cφ'' : Continuous φ'') (cA' : Continuous A')
    (h1 : ∀ x ∈ Set.Icc a b, μ ≤ |φ' x|) (h0 : ∀ x ∈ Set.Icc a b, |A x| ≤ A0)
    (h1' : ∀ x ∈ Set.Icc a b, |A' x| ≤ A1)
    (hQ : ∫ x in a..b, |φ'' x| / φ' x ^ 2 ≤ Q) :
    |∫ x in a..b, A x * Real.cos (φ x)| ≤ 2 * A0 / μ + (b - a) * (A1 / μ) + A0 * Q := by
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have cφ' : Continuous φ' := continuous_iff_continuousAt.2 fun x => (hφ' x).continuousAt
  have cA : Continuous A := continuous_iff_continuousAt.2 fun x => (hA x).continuousAt
  have hne : ∀ x ∈ Set.uIcc a b, φ' x ≠ 0 := fun x hx => by
    rw [Set.uIcc_of_le hab] at hx
    exact abs_pos.1 (hμ.trans_le (h1 x hx))
  have hA0 : 0 ≤ A0 := (abs_nonneg _).trans (h0 a ⟨le_rfl, hab⟩)
  have hA1 : 0 ≤ A1 := (abs_nonneg _).trans (h1' a ⟨le_rfl, hab⟩)
  have iu' : IntervalIntegrable (fun x => (A' x * φ' x - A x * φ'' x) / φ' x ^ 2)
      MeasureTheory.volume a b :=
    (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => pow_ne_zero 2 (hne x hx)).intervalIntegrable
  have iv' : IntervalIntegrable (fun x => Real.cos (φ x) * φ' x) MeasureTheory.volume a b :=
    (by fun_prop : Continuous fun x => Real.cos (φ x) * φ' x).intervalIntegrable a b
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x => A x / φ' x) (v := fun x => Real.sin (φ x))
    (fun x hx => (hA x).div (hφ' x) (hne x hx)) (fun x _ => (hφ x).sin) iu' iv'
  have e : ∫ x in a..b, A x * Real.cos (φ x) =
      ∫ x in a..b, A x / φ' x * (Real.cos (φ x) * φ' x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    have := hne x hx
    field_simp
  have hbd : ∀ x ∈ Set.Icc a b, |A x / φ' x * Real.sin (φ x)| ≤ A0 / μ := by
    intro x hx
    rw [abs_mul, abs_div]
    refine (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans ?_
    exact div_le_div₀ hA0 (h0 x hx) hμ (h1 x hx)
  have iQ : IntervalIntegrable (fun x => |φ'' x| / φ' x ^ 2) MeasureTheory.volume a b :=
    (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => pow_ne_zero 2 (hne x hx)).intervalIntegrable
  have hrest : |∫ x in a..b, (A' x * φ' x - A x * φ'' x) / φ' x ^ 2 * Real.sin (φ x)| ≤
      (b - a) * (A1 / μ) + A0 * Q := by
    have hpt : ∀ x ∈ Set.Ioc a b,
        ‖(A' x * φ' x - A x * φ'' x) / φ' x ^ 2 * Real.sin (φ x)‖ ≤
          A1 / μ + A0 * (|φ'' x| / φ' x ^ 2) := by
      intro x hx
      have hx' : x ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hx
      have hp : φ' x ≠ 0 := hne x (by rwa [Set.uIcc_of_le hab])
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
      have e1 : (A' x * φ' x - A x * φ'' x) / φ' x ^ 2 =
          A' x / φ' x - A x * (φ'' x / φ' x ^ 2) := by
        field_simp
      rw [e1]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div]
        exact div_le_div₀ hA1 (h1' x hx') hμ (h1 x hx')
      · rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (φ' x))]
        exact mul_le_mul_of_nonneg_right (h0 x hx') (by positivity)
    have h2 := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun x => (A' x * φ' x - A x * φ'' x) / φ' x ^ 2 * Real.sin (φ x))
      (g := fun x => A1 / μ + A0 * (|φ'' x| / φ' x ^ 2)) hab
      (Filter.Eventually.of_forall hpt) (intervalIntegrable_const.add (iQ.const_mul A0))
    rw [Real.norm_eq_abs, intervalIntegral.integral_add intervalIntegrable_const (iQ.const_mul A0),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at h2
    exact h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hQ hA0))
  rw [e, h]
  have h3 := hbd b ⟨hab, le_rfl⟩
  have h4 := hbd a ⟨le_rfl, hab⟩
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add h3 h4)) hrest).trans (le_of_eq ?_)
  ring

/-- The first derivative test with a monotone derivative: `|∫ cos φ| ≤ 4/μ`. -/
private theorem listStart_mono {a b μ : ℝ} (hab : a ≤ b) (hμ : 0 < μ) {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : ∀ x, HasDerivAt φ' (φ'' x) x)
    (cφ'' : Continuous φ'') (h1 : ∀ x ∈ Set.Icc a b, μ ≤ |φ' x|)
    (h2 : ∀ x ∈ Set.Icc a b, 0 ≤ φ'' x) :
    |∫ x in a..b, Real.cos (φ x)| ≤ 4 / μ := by
  have cφ' : Continuous φ' := continuous_iff_continuousAt.2 fun x => (hφ' x).continuousAt
  have hne : ∀ x ∈ Set.uIcc a b, φ' x ≠ 0 := fun x hx => by
    rw [Set.uIcc_of_le hab] at hx
    exact abs_pos.1 (hμ.trans_le (h1 x hx))
  have hD : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => -(φ' x)⁻¹) (|φ'' x| / φ' x ^ 2) x := by
    intro x hx
    refine ((hφ' x).fun_inv (hne x hx)).neg.congr_deriv ?_
    rw [abs_of_nonneg (h2 x (by rwa [Set.uIcc_of_le hab] at hx)), neg_div, neg_neg]
  have iQ : IntervalIntegrable (fun x => |φ'' x| / φ' x ^ 2) MeasureTheory.volume a b :=
    (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => pow_ne_zero 2 (hne x hx)).intervalIntegrable
  have hQ : ∫ x in a..b, |φ'' x| / φ' x ^ 2 ≤ 2 / μ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD iQ]
    have h3 : ∀ x ∈ Set.Icc a b, |(φ' x)⁻¹| ≤ 1 / μ := fun x hx => by
      rw [abs_inv, ← one_div]
      exact one_div_le_one_div_of_le hμ (h1 x hx)
    have h4 := (abs_le.1 (h3 b ⟨hab, le_rfl⟩)).1
    have h5 := (abs_le.1 (h3 a ⟨le_rfl, hab⟩)).2
    have e : (2 : ℝ) / μ = 1 / μ + 1 / μ := by ring
    rw [e]
    linarith
  have h := listStart_parts (A := fun _ => 1) (A' := fun _ => 0) (A0 := 1) (A1 := 0) hab hμ
    hφ hφ' (fun x => hasDerivAt_const x 1) cφ'' continuous_const h1 (fun _ _ => by simp)
    (fun _ _ => by simp) hQ
  simp only [one_mul] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- The second derivative test: `|∫_a^x cos φ| ≤ 10/√λ` if `φ'' ≥ λ` on `[a, b]`. -/
private theorem listStart_second {a b lam : ℝ} (hlam : 0 < lam) {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : ∀ x, HasDerivAt φ' (φ'' x) x)
    (cφ'' : Continuous φ'') (h2 : ∀ x ∈ Set.Icc a b, lam ≤ φ'' x) :
    ∀ x ∈ Set.Icc a b, |∫ t in a..x, Real.cos (φ t)| ≤ 10 / Real.sqrt lam := by
  intro x hx
  have hax : a ≤ x := hx.1
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have cφ' : Continuous φ' := continuous_iff_continuousAt.2 fun x => (hφ' x).continuousAt
  have hsq : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
  have hgrow : ∀ y ∈ Set.Icc a b, ∀ z ∈ Set.Icc a b, y ≤ z → lam * (z - y) ≤ φ' z - φ' y :=
    Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc a b) cφ'.continuousOn
      (fun y _ => (hφ' y).differentiableAt.differentiableWithinAt)
      fun y hy => by
        rw [(hφ' y).deriv]
        exact h2 y (interior_subset hy)
  obtain ⟨c, hc, hmin⟩ := (isCompact_Icc : IsCompact (Set.Icc a x)).exists_isMinOn
    (Set.nonempty_Icc.2 hax) (cφ'.abs.continuousOn)
  have hmin' : ∀ y ∈ Set.Icc a x, |φ' c| ≤ |φ' y| := fun y hy => hmin hy
  have hfar : ∀ y ∈ Set.Icc a x, lam * |y - c| ≤ |φ' y| := by
    intro y hy
    rcases lt_trichotomy c y with h | h | h
    · have hg := hgrow c (hsub hc) y (hsub hy) h.le
      have hd : 0 < lam * (y - c) := mul_pos hlam (by linarith)
      have h0 : 0 ≤ φ' c := by
        by_contra hneg
        rw [not_le] at hneg
        have h3 := hmin' y hy
        rw [abs_of_neg hneg] at h3
        have h4 : 0 < φ' y := by
          rcases le_abs.1 h3 with h5 | h5 <;> linarith
        obtain ⟨t, ht, ht0⟩ : ∃ t ∈ Set.Icc c y, φ' t = 0 :=
          intermediate_value_Icc h.le cφ'.continuousOn ⟨hneg.le, h4.le⟩
        have h6 := hmin' t ⟨hc.1.trans ht.1, ht.2.trans hy.2⟩
        rw [ht0, abs_zero, abs_of_neg hneg] at h6
        linarith
      rw [abs_of_pos (by linarith : (0 : ℝ) < y - c)]
      exact le_trans (by linarith) (le_abs_self _)
    · simp [h]
    · have hg := hgrow y (hsub hy) c (hsub hc) h.le
      have hd : 0 < lam * (c - y) := mul_pos hlam (by linarith)
      have h0 : φ' c ≤ 0 := by
        by_contra hpos
        rw [not_le] at hpos
        have h3 := hmin' y hy
        rw [abs_of_pos hpos] at h3
        have h4 : φ' y < 0 := by
          rcases le_abs.1 h3 with h5 | h5 <;> linarith
        obtain ⟨t, ht, ht0⟩ : ∃ t ∈ Set.Icc y c, φ' t = 0 :=
          intermediate_value_Icc h.le cφ'.continuousOn ⟨h4.le, hpos.le⟩
        have h6 := hmin' t ⟨hy.1.trans ht.1, ht.2.trans hc.2⟩
        rw [ht0, abs_zero, abs_of_pos hpos] at h6
        linarith
      rw [abs_of_neg (by linarith : y - c < (0 : ℝ))]
      exact le_trans (by linarith) (neg_le_abs _)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (Real.sqrt lam)⁻¹ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ inv_pos.2 hsq
  have hlamδ : lam * δ = Real.sqrt lam := by
    rw [hδ, ← div_eq_mul_inv, Real.div_sqrt]
  obtain ⟨p, hp⟩ : ∃ p, p = max a (c - δ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = min x (c + δ) := ⟨_, rfl⟩
  have hap : a ≤ p := hp ▸ le_max_left _ _
  have hqx : q ≤ x := hq ▸ min_le_left _ _
  have hpc : p ≤ c := hp ▸ max_le hc.1 (by linarith)
  have hcq : c ≤ q := hq ▸ le_min hc.2 (by linarith)
  have ccos : Continuous fun t => Real.cos (φ t) := by fun_prop
  have i := fun y z : ℝ => ccos.intervalIntegrable (μ := MeasureTheory.volume) y z
  have h4 : ∀ y z : ℝ, a ≤ y → y ≤ z → z ≤ x → (∀ t ∈ Set.Icc y z, δ ≤ |t - c|) →
      |∫ t in y..z, Real.cos (φ t)| ≤ 4 / Real.sqrt lam := by
    intro y z hay hyz hzx hd
    refine listStart_mono hyz hsq hφ hφ' cφ'' (fun t ht => ?_) fun t ht => ?_
    · have h5 := hfar t ⟨hay.trans ht.1, ht.2.trans hzx⟩
      rw [← hlamδ]
      exact (mul_le_mul_of_nonneg_left (hd t ht) hlam.le).trans h5
    · exact hlam.le.trans (h2 t (hsub ⟨hay.trans ht.1, ht.2.trans hzx⟩))
  have hL : |∫ t in a..p, Real.cos (φ t)| ≤ 4 / Real.sqrt lam := by
    rcases le_or_gt (c - δ) a with h | h
    · rw [hp, max_eq_left h, intervalIntegral.integral_same, abs_zero]
      positivity
    · have e : p = c - δ := hp.trans (max_eq_right h.le)
      refine h4 a p le_rfl hap (hpc.trans hc.2) fun t ht => ?_
      rw [abs_sub_comm]
      exact le_trans (by linarith [ht.2]) (le_abs_self _)
  have hR : |∫ t in q..x, Real.cos (φ t)| ≤ 4 / Real.sqrt lam := by
    rcases le_or_gt x (c + δ) with h | h
    · rw [hq, min_eq_left h, intervalIntegral.integral_same, abs_zero]
      positivity
    · have e : q = c + δ := hq.trans (min_eq_right h.le)
      refine h4 q x (hc.1.trans hcq) hqx le_rfl fun t ht => ?_
      exact le_trans (by linarith [ht.1]) (le_abs_self _)
  have hM : |∫ t in p..q, Real.cos (φ t)| ≤ 2 / Real.sqrt lam := by
    have h5 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := p) (b := q)
      (f := fun t => Real.cos (φ t)) fun t _ => by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
    rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (by linarith : 0 ≤ q - p)] at h5
    refine h5.trans ?_
    have h6 : q - p ≤ 2 * δ := by
      have h7 : q ≤ c + δ := hq ▸ min_le_right _ _
      have h8 : c - δ ≤ p := hp ▸ le_max_right _ _
      linarith
    rwa [hδ, ← div_eq_mul_inv] at h6
  rw [← intervalIntegral.integral_add_adjacent_intervals (i a p) (i p x),
    ← intervalIntegral.integral_add_adjacent_intervals (i p q) (i q x)]
  have e : (10 : ℝ) / Real.sqrt lam =
      4 / Real.sqrt lam + (2 / Real.sqrt lam + 4 / Real.sqrt lam) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add hL ((abs_add_le _ _).trans (add_le_add hM hR)))

/-- An amplitude of bounded variation costs a constant factor. -/
private theorem listStart_amp {a b K A0 A1 : ℝ} (hab : a ≤ b) {φ A A' : ℝ → ℝ}
    (cφ : Continuous φ) (hA : ∀ x, HasDerivAt A (A' x) x) (cA' : Continuous A')
    (h0 : ∀ x ∈ Set.Icc a b, |A x| ≤ A0) (h1 : ∀ x ∈ Set.Icc a b, |A' x| ≤ A1)
    (hI : ∀ x ∈ Set.Icc a b, |∫ t in a..x, Real.cos (φ t)| ≤ K) :
    |∫ x in a..b, A x * Real.cos (φ x)| ≤ K * (A0 + (b - a) * A1) := by
  have ccos : Continuous fun t => Real.cos (φ t) := by fun_prop
  have hD : ∀ x, HasDerivAt (fun u => ∫ t in a..u, Real.cos (φ t)) (Real.cos (φ x)) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (ccos.intervalIntegrable _ _)
      (ccos.stronglyMeasurableAtFilter _ _) ccos.continuousAt
  have cI : Continuous fun u => ∫ t in a..u, Real.cos (φ t) :=
    continuous_iff_continuousAt.2 fun x => (hD x).continuousAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := A) (v := fun u => ∫ t in a..u, Real.cos (φ t)) (fun x _ => hA x) (fun x _ => hD x)
    (cA'.intervalIntegrable _ _) (ccos.intervalIntegrable _ _)
  rw [h, intervalIntegral.integral_same, mul_zero, sub_zero]
  have hK : 0 ≤ K := (abs_nonneg _).trans (hI a ⟨le_rfl, hab⟩)
  have h2 : |∫ x in a..b, A' x * ∫ t in a..x, Real.cos (φ t)| ≤ (A1 * K) * (b - a) := by
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (C := A1 * K) (a := a) (b := b)
      (f := fun x => A' x * ∫ t in a..x, Real.cos (φ t)) fun x hx => by
        rw [Set.uIoc_of_le hab] at hx
        have hx' := Set.Ioc_subset_Icc_self hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (h1 x hx') (hI x hx') (abs_nonneg _) ((abs_nonneg _).trans (h1 x hx'))
    rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a)] at h3
  have h4 : |A b * ∫ t in a..b, Real.cos (φ t)| ≤ A0 * K := by
    rw [abs_mul]
    exact mul_le_mul (h0 b ⟨hab, le_rfl⟩) (hI b ⟨hab, le_rfl⟩) (abs_nonneg _)
      ((abs_nonneg _).trans (h0 b ⟨hab, le_rfl⟩))
  refine (abs_sub _ _).trans ((add_le_add h4 h2).trans (le_of_eq ?_))
  ring

/-! ### The level curves of the dispersion near the band edge -/

/-- The derivative of the chart. -/
private theorem listStart_chart_deriv {σ : ℝ} (h1 : -2 < σ) (h2 : σ < 2) :
    HasDerivAt listStart_chart (listStart_jac σ) σ := by
  have e1 : σ / 2 ≠ -1 := by
    intro h
    linarith
  have e2 : σ / 2 ≠ 1 := by
    intro h
    linarith
  have h := (Real.hasDerivAt_arcsin e1 e2).comp σ ((hasDerivAt_id σ).div_const 2)
  refine (h.const_mul 2).congr_deriv ?_
  unfold listStart_jac
  rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  ring

/-- The derivative of the Jacobian of the chart. -/
private theorem listStart_jac_deriv {σ : ℝ} (h1 : -2 < σ) (h2 : σ < 2) :
    HasDerivAt listStart_jac (σ / 4 * listStart_jac σ ^ 3) σ := by
  have hpos : 0 < 1 - σ ^ 2 / 4 := by nlinarith
  have hs : 0 < Real.sqrt (1 - σ ^ 2 / 4) := Real.sqrt_pos.2 hpos
  have h := (((hasDerivAt_pow 2 σ).div_const 4).const_sub 1).sqrt hpos.ne'
  refine (h.fun_inv hs.ne').congr_deriv ?_
  unfold listStart_jac
  push_cast
  field_simp

/-- The chain rule through the chart. -/
private theorem listStart_chart_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (h1 : -2 < f x) (h2 : f x < 2) :
    HasDerivAt (fun t => listStart_chart (f t)) (listStart_jac (f x) * f') x :=
  HasDerivAt.comp (h₂ := listStart_chart) x (listStart_chart_deriv h1 h2) hf

/-- The chain rule through the Jacobian of the chart. -/
private theorem listStart_jac_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (h1 : -2 < f x) (h2 : f x < 2) :
    HasDerivAt (fun t => listStart_jac (f t)) (f x / 4 * listStart_jac (f x) ^ 3 * f') x :=
  HasDerivAt.comp (h₂ := listStart_jac) x (listStart_jac_deriv h1 h2) hf

/-- The Jacobian is between `1` and `501/500` near `0`. -/
private theorem listStart_jac_bounds {σ : ℝ} (h : |σ| ≤ 1 / 10) :
    1 ≤ listStart_jac σ ∧ listStart_jac σ ≤ 501 / 500 := by
  have h2 : σ ^ 2 ≤ 1 / 100 := by
    have h3 := pow_le_pow_left₀ (abs_nonneg σ) h 2
    rw [sq_abs] at h3
    exact h3.trans (by norm_num)
  have hlo : (500 / 501 : ℝ) ≤ Real.sqrt (1 - σ ^ 2 / 4) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hhi : Real.sqrt (1 - σ ^ 2 / 4) ≤ 1 :=
    Real.sqrt_le_one.2 (by nlinarith [sq_nonneg σ])
  have hs : 0 < Real.sqrt (1 - σ ^ 2 / 4) := lt_of_lt_of_le (by norm_num) hlo
  unfold listStart_jac
  refine ⟨(one_le_inv₀ hs).2 hhi, ?_⟩
  rw [inv_le_comm₀ hs (by norm_num)]
  exact le_trans (by norm_num) hlo

/-- The chart is `501/500`-Lipschitz at `0` near `0`. -/
private theorem listStart_chart_le {σ : ℝ} (h : |σ| ≤ 1 / 10) :
    |listStart_chart σ| ≤ 501 / 500 * |σ| := by
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := listStart_chart)
    (f' := listStart_jac) (s := Set.Icc (-(1 / 10) : ℝ) (1 / 10)) (C := 501 / 500)
    (x := 0) (y := σ)
    (fun x hx => (listStart_chart_deriv (by linarith [hx.1])
      (by linarith [hx.2])).hasDerivWithinAt)
    (fun x hx => by
      have hb := listStart_jac_bounds (abs_le.2 ⟨by linarith [hx.1], hx.2⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hb.1])]
      exact hb.2)
    (convex_Icc _ _) ⟨by norm_num, by norm_num⟩ (abs_le.1 h)
  have h0 : listStart_chart 0 = 0 := by simp [listStart_chart]
  simpa only [h0, sub_zero, Real.norm_eq_abs] using key

/-- `2 − 2cos` of the chart is the square of its argument. -/
private theorem listStart_chart_cos {σ : ℝ} (h1 : -2 ≤ σ) (h2 : σ ≤ 2) :
    2 - 2 * Real.cos (listStart_chart σ) = σ ^ 2 := by
  unfold listStart_chart
  rw [Real.cos_two_mul', Real.cos_sq', Real.sin_arcsin (by linarith) (by linarith)]
  ring

/-- The angular integral over a level curve decays like the inverse square root of `r|y|`. -/
private theorem listStart_angle {r y1 y2 : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 10) (hy : |y2| ≤ y1) :
    |∫ θ in (0 : ℝ)..(Real.pi / 2),
        listStart_jac (r * Real.cos θ) * listStart_jac (r * Real.sin θ) *
          Real.cos (y1 * listStart_chart (r * Real.cos θ) +
            y2 * listStart_chart (r * Real.sin θ))| ≤ 100 / Real.sqrt (1 + r * y1) := by
  have hy1 : 0 ≤ y1 := (abs_nonneg _).trans hy
  have hπ := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  have harg : ∀ t : ℝ, |t| ≤ 1 → |r * t| ≤ 1 / 10 := fun t ht => by
    rw [abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le ht).trans hr1
  have hc10 : ∀ θ : ℝ, |r * Real.cos θ| ≤ 1 / 10 := fun θ => harg _ (Real.abs_cos_le_one θ)
  have hs10 : ∀ θ : ℝ, |r * Real.sin θ| ≤ 1 / 10 := fun θ => harg _ (Real.abs_sin_le_one θ)
  have hr2 : ∀ {t : ℝ}, |t| ≤ 1 / 10 → -2 < t ∧ t < 2 := fun ht => by
    have := abs_le.1 ht
    constructor <;> linarith [this.1, this.2]
  set w : ℝ → ℝ := listStart_jac with hw
  set dw : ℝ → ℝ := fun σ => σ / 4 * listStart_jac σ ^ 3 with hdw
  set φ : ℝ → ℝ := fun θ => y1 * listStart_chart (r * Real.cos θ) +
    y2 * listStart_chart (r * Real.sin θ) with hφdef
  set φ' : ℝ → ℝ := fun θ => y1 * (w (r * Real.cos θ) * (r * -Real.sin θ)) +
    y2 * (w (r * Real.sin θ) * (r * Real.cos θ)) with hφ'def
  set φ'' : ℝ → ℝ := fun θ =>
    y1 * (dw (r * Real.cos θ) * (r * -Real.sin θ) * (r * -Real.sin θ) +
      w (r * Real.cos θ) * (r * -Real.cos θ)) +
    y2 * (dw (r * Real.sin θ) * (r * Real.cos θ) * (r * Real.cos θ) +
      w (r * Real.sin θ) * (r * -Real.sin θ)) with hφ''def
  set A : ℝ → ℝ := fun θ => w (r * Real.cos θ) * w (r * Real.sin θ) with hAdef
  set A' : ℝ → ℝ := fun θ => dw (r * Real.cos θ) * (r * -Real.sin θ) * w (r * Real.sin θ) +
    w (r * Real.cos θ) * (dw (r * Real.sin θ) * (r * Real.cos θ)) with hA'def
  have hdc : ∀ θ : ℝ, HasDerivAt (fun t => w (r * Real.cos t))
      (dw (r * Real.cos θ) * (r * -Real.sin θ)) θ := fun θ =>
    listStart_jac_comp (f := fun t => r * Real.cos t)
      ((Real.hasDerivAt_cos θ).const_mul r) (hr2 (hc10 θ)).1 (hr2 (hc10 θ)).2
  have hds : ∀ θ : ℝ, HasDerivAt (fun t => w (r * Real.sin t))
      (dw (r * Real.sin θ) * (r * Real.cos θ)) θ := fun θ =>
    listStart_jac_comp (f := fun t => r * Real.sin t)
      ((Real.hasDerivAt_sin θ).const_mul r) (hr2 (hs10 θ)).1 (hr2 (hs10 θ)).2
  have hφ : ∀ θ, HasDerivAt φ (φ' θ) θ := fun θ => by
    have h1 := listStart_chart_comp (f := fun t => r * Real.cos t)
      ((Real.hasDerivAt_cos θ).const_mul r) (hr2 (hc10 θ)).1 (hr2 (hc10 θ)).2
    have h2 := listStart_chart_comp (f := fun t => r * Real.sin t)
      ((Real.hasDerivAt_sin θ).const_mul r) (hr2 (hs10 θ)).1 (hr2 (hs10 θ)).2
    exact (h1.const_mul y1).add (h2.const_mul y2)
  have hφ' : ∀ θ, HasDerivAt φ' (φ'' θ) θ := fun θ => by
    have h1 := (hdc θ).mul (((Real.hasDerivAt_sin θ).neg).const_mul r)
    have h2 := (hds θ).mul ((Real.hasDerivAt_cos θ).const_mul r)
    exact (h1.const_mul y1).add (h2.const_mul y2)
  have hA : ∀ θ, HasDerivAt A (A' θ) θ := fun θ => (hdc θ).mul (hds θ)
  have cw : ∀ f : ℝ → ℝ, Continuous f → (∀ θ, |f θ| ≤ 1 / 10) →
      Continuous fun θ => w (f θ) := fun f hf hb => by
    refine continuous_iff_continuousAt.2 fun θ => ?_
    exact ContinuousAt.comp (g := w)
      (listStart_jac_deriv (hr2 (hb θ)).1 (hr2 (hb θ)).2).continuousAt hf.continuousAt
  have cwc := cw (fun θ => r * Real.cos θ) (by fun_prop) hc10
  have cws := cw (fun θ => r * Real.sin θ) (by fun_prop) hs10
  have cdc : Continuous fun θ => dw (r * Real.cos θ) := by
    simp only [hdw]
    exact (by fun_prop : Continuous fun θ => r * Real.cos θ / 4).mul (cwc.pow 3)
  have cds : Continuous fun θ => dw (r * Real.sin θ) := by
    simp only [hdw]
    exact (by fun_prop : Continuous fun θ => r * Real.sin θ / 4).mul (cws.pow 3)
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have crc : Continuous fun θ => r * -Real.cos θ := by fun_prop
  have crc' : Continuous fun θ => r * Real.cos θ := by fun_prop
  have crs : Continuous fun θ => r * -Real.sin θ := by fun_prop
  have cφ'' : Continuous φ'' :=
    (continuous_const.mul (((cdc.mul crs).mul crs).add (cwc.mul crc))).add
      (continuous_const.mul (((cds.mul crc').mul crc').add (cws.mul crs)))
  have cA' : Continuous A' := ((cdc.mul crs).mul cws).add (cwc.mul (cds.mul crc'))
  have hwb : ∀ t : ℝ, |t| ≤ 1 / 10 → 1 ≤ w t ∧ w t ≤ 501 / 500 := fun t ht =>
    listStart_jac_bounds ht
  have hdwb : ∀ t : ℝ, |t| ≤ 1 → |r * t| ≤ 1 / 10 → |dw (r * t)| ≤ 13 / 50 * r := by
    intro t ht ht'
    have h1 := hwb _ ht'
    have h2 : w (r * t) ^ 3 ≤ (501 / 500) ^ 3 := pow_le_pow_left₀ (by linarith [h1.1]) h1.2 3
    have h3 : |r * t| ≤ r := by
      rw [abs_mul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le ht
    change |r * t / 4 * w (r * t) ^ 3| ≤ 13 / 50 * r
    rw [abs_mul, abs_div, abs_of_nonneg (pow_nonneg (by linarith [h1.1] : 0 ≤ w (r * t)) 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    refine (mul_le_mul (div_le_div_of_nonneg_right h3 (by norm_num)) h2
      (pow_nonneg (by linarith [h1.1] : 0 ≤ w (r * t)) 3) (by positivity)).trans ?_
    have e : ((501 : ℝ) / 500) ^ 3 ≤ 26 / 25 := by norm_num
    refine (mul_le_mul_of_nonneg_left e (by positivity)).trans (le_of_eq ?_)
    ring
  have hfirst : ∀ θ, 0 ≤ Real.cos θ → 0 ≤ Real.sin θ →
      |φ'' θ + (y1 * (r * Real.cos θ) * w (r * Real.cos θ) +
        y2 * (r * Real.sin θ) * w (r * Real.sin θ))| ≤ 3 / 1000 * (r * y1) := by
    intro θ hc hs
    have h1 := hdwb _ (Real.abs_cos_le_one θ) (hc10 θ)
    have h2 := hdwb _ (Real.abs_sin_le_one θ) (hs10 θ)
    have e : φ'' θ + (y1 * (r * Real.cos θ) * w (r * Real.cos θ) +
        y2 * (r * Real.sin θ) * w (r * Real.sin θ)) =
        y1 * dw (r * Real.cos θ) * (r ^ 2 * Real.sin θ ^ 2) +
          y2 * dw (r * Real.sin θ) * (r ^ 2 * Real.cos θ ^ 2) := by
      simp only [hφ''def]
      ring
    have hr3 : 13 / 50 * r * r ^ 2 ≤ 3 / 1000 * r := by
      have h3 : r ^ 2 ≤ 1 / 100 := (pow_le_pow_left₀ hr.le hr1 2).trans (by norm_num)
      have h4 := mul_le_mul_of_nonneg_left h3 hr.le
      linarith
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have hterm : ∀ y d s : ℝ, |y| ≤ y1 → |d| ≤ 13 / 50 * r →
        |y * d * (r ^ 2 * s ^ 2)| ≤ 3 / 1000 * (r * y1) * s ^ 2 := by
      intro y d s hy' hd
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2 * s ^ 2)]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul hy' hd (abs_nonneg _) hy1)
        (by positivity)).trans ?_
      have h5 := mul_le_mul_of_nonneg_left hr3 (mul_nonneg hy1 (sq_nonneg s))
      linarith
    have h6 := hterm y1 _ (Real.sin θ) (abs_of_nonneg hy1).le h1
    have h7 := hterm y2 _ (Real.cos θ) hy h2
    refine (add_le_add h6 h7).trans (le_of_eq ?_)
    rw [← mul_add, Real.sin_sq_add_cos_sq, mul_one]
  -- the split point
  obtain ⟨θs, hθs0, hθs1, hsecond, hfar⟩ : ∃ θs : ℝ, 0 ≤ θs ∧ θs ≤ Real.pi / 2 ∧
      (∀ θ ∈ Set.Icc 0 θs, 35 / 100 * (r * y1) ≤ -φ'' θ) ∧
      (∀ θ ∈ Set.Icc θs (Real.pi / 2), 35 / 100 * (r * y1) ≤ |φ' θ|) := by
    have hry : 0 ≤ r * y1 := mul_nonneg hr.le hy1
    have h32 : (86 / 100 : ℝ) ≤ Real.sqrt 3 / 2 := by
      have : (172 / 100 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    have hmain : ∀ θ, 0 ≤ Real.cos θ → 0 ≤ Real.sin θ → ∀ a : ℝ,
        a * y1 ≤ y1 * Real.cos θ * w (r * Real.cos θ) +
          y2 * Real.sin θ * w (r * Real.sin θ) → 35 / 100 + 3 / 1000 ≤ a →
        35 / 100 * (r * y1) ≤ -φ'' θ := by
      intro θ hc hs a ha ha'
      have h1 := (abs_le.1 (hfirst θ hc hs)).2
      have h2 := mul_le_mul_of_nonneg_left ha hr.le
      have h3 := mul_le_mul_of_nonneg_right ha' hry
      linarith
    have hfirst' : ∀ θ, 0 ≤ Real.sin θ → 0 ≤ Real.cos θ →
        -φ' θ = r * (y1 * Real.sin θ * w (r * Real.cos θ) -
          y2 * Real.cos θ * w (r * Real.sin θ)) := by
      intro θ _ _
      simp only [hφ'def]
      ring
    have hfar' : ∀ θ, 0 ≤ Real.cos θ → 0 ≤ Real.sin θ →
        35 / 100 * y1 ≤ y1 * Real.sin θ * w (r * Real.cos θ) -
          y2 * Real.cos θ * w (r * Real.sin θ) → 35 / 100 * (r * y1) ≤ |φ' θ| := by
      intro θ hc hs h
      refine le_trans ?_ (neg_le_abs _)
      rw [hfirst' θ hs hc]
      have h2 := mul_le_mul_of_nonneg_left h hr.le
      linarith
    have hcs : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 ≤ Real.cos θ ∧ 0 ≤ Real.sin θ := by
      intro θ hθ
      exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩,
        Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2])⟩
    have hcos_ge : ∀ θ a : ℝ, 0 ≤ θ → θ ≤ a → a ≤ Real.pi → Real.cos a ≤ Real.cos θ :=
      fun θ a h0 h ha => Real.cos_le_cos_of_nonneg_of_le_pi h0 ha h
    have hsin_le : ∀ θ a : ℝ, 0 ≤ θ → θ ≤ a → a ≤ Real.pi / 2 → Real.sin θ ≤ Real.sin a :=
      fun θ a h0 h ha => Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ha h
    rcases le_or_gt 0 y2 with h2 | h2
    · refine ⟨Real.pi / 3, by positivity, by linarith, fun θ hθ => ?_, fun θ hθ => ?_⟩
      · obtain ⟨hc, hs⟩ := hcs θ ⟨hθ.1, by linarith [hθ.2]⟩
        have hch : 1 / 2 ≤ Real.cos θ := by
          rw [← Real.cos_pi_div_three]
          exact hcos_ge θ _ hθ.1 hθ.2 (by linarith)
        refine hmain θ hc hs (1 / 2) ?_ (by norm_num)
        have h3 := hwb _ (hc10 θ)
        have h4 := hwb _ (hs10 θ)
        have h5 : y1 * (1 / 2) * 1 ≤ y1 * Real.cos θ * w (r * Real.cos θ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hch hy1) h3.1 zero_le_one (mul_nonneg hy1 hc)
        have h6 : 0 ≤ y2 * Real.sin θ * w (r * Real.sin θ) :=
          mul_nonneg (mul_nonneg h2 hs) (by linarith [h4.1])
        linarith
      · obtain ⟨hc, hs⟩ := hcs θ ⟨le_trans (by positivity) hθ.1, hθ.2⟩
        have hch : Real.cos θ ≤ 1 / 2 := by
          rw [← Real.cos_pi_div_three]
          exact hcos_ge _ θ (by positivity) hθ.1 (by linarith [hθ.2])
        have hsh : 86 / 100 ≤ Real.sin θ := by
          refine h32.trans ?_
          rw [← Real.sin_pi_div_three]
          exact hsin_le _ θ (by positivity) hθ.1 hθ.2
        refine hfar' θ hc hs ?_
        have h3 := hwb _ (hc10 θ)
        have h4 := hwb _ (hs10 θ)
        have h5 : y1 * (86 / 100) * 1 ≤ y1 * Real.sin θ * w (r * Real.cos θ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsh hy1) h3.1 zero_le_one (mul_nonneg hy1 hs)
        have h6 : y2 * Real.cos θ * w (r * Real.sin θ) ≤ y1 * (1 / 2) * (501 / 500) :=
          mul_le_mul (mul_le_mul (le_abs_self y2 |>.trans hy) hch hc hy1) h4.2
            (by linarith [h4.1]) (mul_nonneg hy1 (by norm_num))
        linarith
    · refine ⟨Real.pi / 6, by positivity, by linarith, fun θ hθ => ?_, fun θ hθ => ?_⟩
      · obtain ⟨hc, hs⟩ := hcs θ ⟨hθ.1, by linarith [hθ.2]⟩
        have hch : 86 / 100 ≤ Real.cos θ := by
          refine h32.trans ?_
          rw [← Real.cos_pi_div_six]
          exact hcos_ge θ _ hθ.1 hθ.2 (by linarith)
        have hsh : Real.sin θ ≤ 1 / 2 := by
          rw [← Real.sin_pi_div_six]
          exact hsin_le θ _ hθ.1 hθ.2 (by linarith)
        refine hmain θ hc hs (355 / 1000) ?_ (by norm_num)
        have h3 := hwb _ (hc10 θ)
        have h4 := hwb _ (hs10 θ)
        have h5 : y1 * (86 / 100) * 1 ≤ y1 * Real.cos θ * w (r * Real.cos θ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hch hy1) h3.1 zero_le_one (mul_nonneg hy1 hc)
        have h6 : |y2| * Real.sin θ * w (r * Real.sin θ) ≤ y1 * (1 / 2) * (501 / 500) :=
          mul_le_mul (mul_le_mul hy hsh hs hy1) h4.2
            (by linarith [h4.1]) (mul_nonneg hy1 (by norm_num))
        rw [abs_of_neg h2] at h6
        linarith
      · obtain ⟨hc, hs⟩ := hcs θ ⟨le_trans (by positivity) hθ.1, hθ.2⟩
        have hsh : 1 / 2 ≤ Real.sin θ := by
          rw [← Real.sin_pi_div_six]
          exact hsin_le _ θ (by positivity) hθ.1 hθ.2
        refine hfar' θ hc hs ?_
        have h3 := hwb _ (hc10 θ)
        have h4 := hwb _ (hs10 θ)
        have h5 : y1 * (1 / 2) * 1 ≤ y1 * Real.sin θ * w (r * Real.cos θ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsh hy1) h3.1 zero_le_one (mul_nonneg hy1 hs)
        have h6 : y2 * Real.cos θ * w (r * Real.sin θ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h2.le hc)
            (by linarith [h4.1])
        have h7 : 0 ≤ y1 := hy1
        linarith
  -- bounds of the amplitude
  have hAb : ∀ θ : ℝ, |A θ| ≤ 101 / 100 := by
    intro θ
    have h3 := hwb _ (hc10 θ)
    have h4 := hwb _ (hs10 θ)
    have h5 : 0 ≤ A θ := mul_nonneg (by linarith [h3.1]) (by linarith [h4.1])
    rw [abs_of_nonneg h5]
    refine (mul_le_mul h3.2 h4.2 (by linarith [h4.1]) (by norm_num)).trans (by norm_num)
  have hA'b : ∀ θ : ℝ, |A' θ| ≤ 1 / 100 := by
    intro θ
    have h3 := hwb _ (hc10 θ)
    have h4 := hwb _ (hs10 θ)
    have h1 := hdwb _ (Real.abs_cos_le_one θ) (hc10 θ)
    have h2 := hdwb _ (Real.abs_sin_le_one θ) (hs10 θ)
    have hb : ∀ d s v : ℝ, |d| ≤ 13 / 50 * r → |s| ≤ 1 → 0 ≤ v → v ≤ 501 / 500 →
        |d| * (r * |s|) * v ≤ 1 / 200 := by
      intro d s v hd hs hv hv'
      have h5 : r * |s| ≤ 1 / 10 := (mul_le_of_le_one_right hr.le hs).trans hr1
      have h6 : |d| ≤ 13 / 500 := hd.trans (by linarith)
      refine (mul_le_mul (mul_le_mul h6 h5 (by positivity) (by norm_num)) hv' hv
        (by norm_num)).trans (by norm_num)
    have t1 : |dw (r * Real.cos θ) * (r * -Real.sin θ) * w (r * Real.sin θ)| ≤ 1 / 200 := by
      rw [abs_mul, abs_mul, abs_mul r, abs_neg, abs_of_pos hr,
        abs_of_nonneg (by linarith [h4.1] : 0 ≤ w (r * Real.sin θ))]
      exact hb _ _ _ h1 (Real.abs_sin_le_one θ) (by linarith [h4.1]) h4.2
    have t2 : |w (r * Real.cos θ) * (dw (r * Real.sin θ) * (r * Real.cos θ))| ≤ 1 / 200 := by
      rw [abs_mul, abs_mul, abs_mul r, abs_of_pos hr,
        abs_of_nonneg (by linarith [h3.1] : 0 ≤ w (r * Real.cos θ)), mul_comm]
      exact hb _ _ _ h2 (Real.abs_cos_le_one θ) (by linarith [h3.1]) h3.2
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans (by norm_num))
  change |∫ θ in (0 : ℝ)..(Real.pi / 2), A θ * Real.cos (φ θ)| ≤ _
  have htriv : |∫ θ in (0 : ℝ)..(Real.pi / 2), A θ * Real.cos (φ θ)| ≤ 2 := by
    have h5 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 101 / 100) (a := 0)
      (b := Real.pi / 2) (f := fun θ => A θ * Real.cos (φ θ)) fun θ _ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hAb θ)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)] at h5
    linarith
  have h1X : 0 ≤ r * y1 := mul_nonneg hr.le hy1
  have hsX : 0 < Real.sqrt (1 + r * y1) := Real.sqrt_pos.2 (by linarith)
  rcases le_or_gt (r * y1) 3 with h3 | h3
  · refine htriv.trans ((le_div_iff₀ hsX).2 ?_)
    have h4 : Real.sqrt (1 + r * y1) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    linarith
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = 35 / 100 * (r * y1) := ⟨_, rfl⟩
  have hlam1 : 1 ≤ lam := by linarith
  have hlam0 : 0 < lam := by linarith
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam0
  have hsl' : Real.sqrt lam ≤ lam := by
    rw [Real.sqrt_le_iff]
    exact ⟨hlam0.le, by nlinarith⟩
  have i1 : ∀ a b : ℝ, IntervalIntegrable (fun θ => A θ * Real.cos (φ θ))
      MeasureTheory.volume a b := fun a b => by
    have cA : Continuous A := continuous_iff_continuousAt.2 fun x => (hA x).continuousAt
    exact (by fun_prop : Continuous fun θ => A θ * Real.cos (φ θ)).intervalIntegrable a b
  have hpieceA : |∫ θ in (0 : ℝ)..θs, A θ * Real.cos (φ θ)| ≤ 11 / Real.sqrt lam := by
    have hK := listStart_second (a := 0) (b := θs) hlam0 (φ := fun θ => -φ θ)
      (φ' := fun θ => -φ' θ) (φ'' := fun θ => -φ'' θ) (fun θ => (hφ θ).neg)
      (fun θ => (hφ' θ).neg) cφ''.neg (fun θ hθ => hlam ▸ hsecond θ hθ)
    simp only [Real.cos_neg] at hK
    have h5 := listStart_amp hθs0 cφ hA cA' (fun θ _ => hAb θ) (fun θ _ => hA'b θ) hK
    refine h5.trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hsl.le
    have h6 : θs ≤ 2 := by linarith
    linarith
  have hpieceB : |∫ θ in θs..(Real.pi / 2), A θ * Real.cos (φ θ)| ≤ 12 / lam := by
    have hQ : ∫ θ in θs..(Real.pi / 2), |φ'' θ| / φ' θ ^ 2 ≤
        (Real.pi / 2 - θs) * (6 / lam) := by
      have hpt : ∀ θ ∈ Set.Ioc θs (Real.pi / 2), ‖|φ'' θ| / φ' θ ^ 2‖ ≤ 6 / lam := by
        intro θ hθ
        have hθ' : θ ∈ Set.Icc θs (Real.pi / 2) := Set.Ioc_subset_Icc_self hθ
        have h5 := hfar θ hθ'
        rw [← hlam] at h5
        have h6 : lam ^ 2 ≤ φ' θ ^ 2 := by
          rw [← sq_abs (φ' θ)]
          exact pow_le_pow_left₀ hlam0.le h5 2
        have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [hθ'.1], hθ'.2⟩
        have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ'.1])
          (by linarith [hθ'.2])
        have h7 : |φ'' θ| ≤ 6 * lam := by
          have h8 := abs_le.1 (hfirst θ hc hs)
          have hu : ∀ y t v : ℝ, |y| ≤ y1 → |t| ≤ 1 → 0 ≤ v → v ≤ 501 / 500 →
              |y * (r * t) * v| ≤ r * y1 * (501 / 500) := by
            intro y t v hy' ht hv hv'
            rw [abs_mul, abs_mul, abs_mul r, abs_of_pos hr, abs_of_nonneg hv]
            have h9 : |y| * (r * |t|) ≤ r * y1 := by
              have h10 := mul_le_mul hy' (mul_le_of_le_one_right hr.le ht) (by positivity) hy1
              linarith
            exact mul_le_mul h9 hv' hv (mul_nonneg hr.le hy1)
          have h3' := hwb _ (hc10 θ)
          have h4' := hwb _ (hs10 θ)
          have u1 := abs_le.1 (hu y1 (Real.cos θ) _ (abs_of_nonneg hy1).le
            (Real.abs_cos_le_one θ) (by linarith [h3'.1]) h3'.2)
          have u2 := abs_le.1 (hu y2 (Real.sin θ) _ hy
            (Real.abs_sin_le_one θ) (by linarith [h4'.1]) h4'.2)
          rw [abs_le]
          constructor <;> linarith [h8.1, h8.2, u1.1, u1.2, u2.1, u2.2]
        have hpos : 0 < φ' θ ^ 2 := lt_of_lt_of_le (pow_pos hlam0 2) h6
        rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ hpos hlam0]
        have h9 := mul_le_mul_of_nonneg_right h7 hlam0.le
        have h10 := mul_le_mul_of_nonneg_left h6 (by norm_num : (0 : ℝ) ≤ 6)
        nlinarith
      have h5 := intervalIntegral.norm_integral_le_of_norm_le_const (a := θs) (b := Real.pi / 2)
        (C := 6 / lam) (f := fun θ => |φ'' θ| / φ' θ ^ 2)
        (by rwa [Set.uIoc_of_le hθs1])
      rw [abs_of_nonneg (by linarith : 0 ≤ Real.pi / 2 - θs), mul_comm] at h5
      exact (le_abs_self _).trans h5
    have h5 := listStart_parts hθs1 hlam0 hφ hφ' hA cφ'' cA'
      (fun θ hθ => hlam ▸ hfar θ hθ) (fun θ _ => hAb θ) (fun θ _ => hA'b θ) hQ
    refine h5.trans ?_
    have h6 : 0 ≤ Real.pi / 2 - θs := by linarith
    have h7 : Real.pi / 2 - θs ≤ 158 / 100 := by linarith
    have e : 2 * (101 / 100) / lam + (Real.pi / 2 - θs) * (1 / 100 / lam) +
        101 / 100 * ((Real.pi / 2 - θs) * (6 / lam)) =
        (2 * (101 / 100) + (Real.pi / 2 - θs) * (1 / 100) +
          101 / 100 * ((Real.pi / 2 - θs) * 6)) / lam := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hlam0.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1 0 θs) (i1 θs (Real.pi / 2))]
  have h4 : 12 / lam ≤ 12 / Real.sqrt lam := div_le_div_of_nonneg_left (by norm_num) hsl hsl'
  refine (abs_add_le _ _).trans ((add_le_add hpieceA (hpieceB.trans h4)).trans ?_)
  rw [← add_div, div_le_div_iff₀ hsl hsX]
  have h5 : Real.sqrt (1 + r * y1) * 23 ≤ 100 * Real.sqrt lam := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hlam0.le, hlam]
    nlinarith
  linarith

/-! ### Changes of variables on the frequency torus -/

/-- The chart is continuous. -/
private theorem listStart_chart_cont : Continuous listStart_chart := by
  unfold listStart_chart
  fun_prop

/-- One frequency near `0`: the substitution `k = chart σ` on the support. -/
private theorem listStart_subst {F : ℝ → ℝ} (hF : Continuous F) {R : ℝ} (hR : 0 ≤ R)
    (hR1 : R ≤ 1) (h0 : ∀ k ∈ Set.Icc (listStart_chart R) Real.pi, F k = 0) :
    ∫ k in (0 : ℝ)..Real.pi, F k =
      ∫ σ in (0 : ℝ)..R, F (listStart_chart σ) * listStart_jac σ := by
  have hπR : listStart_chart R ≤ Real.pi := by
    have := Real.arcsin_le_pi_div_two (R / 2)
    unfold listStart_chart
    linarith
  have hb : ∀ x ∈ Set.uIcc (0 : ℝ) R, -2 < x ∧ x < 2 := fun x hx => by
    rw [Set.uIcc_of_le hR] at hx
    constructor <;> linarith [hx.1, hx.2]
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := R) (f := listStart_chart)
    (f' := listStart_jac) (g := F)
    (fun x hx => listStart_chart_deriv (hb x hx).1 (hb x hx).2)
    (fun x hx => (listStart_jac_deriv (hb x hx).1
      (hb x hx).2).continuousAt.continuousWithinAt) hF
  have h00 : listStart_chart 0 = 0 := by simp [listStart_chart]
  rw [h00] at h
  simp only [Function.comp_apply] at h
  rw [h, ← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable 0 (listStart_chart R)) (hF.intervalIntegrable _ Real.pi)]
  have hz : ∫ k in listStart_chart R..Real.pi, F k = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun k hk => ?_]
    · exact intervalIntegral.integral_zero
    · rw [Set.uIcc_of_le hπR] at hk
      exact h0 k hk
  rw [hz, add_zero]

/-- The quadrant of the frequency torus near the band edge in polar coordinates of
`σ_i = 2 sin(k_i/2)`. -/
private theorem listStart_polar {g : ℝ → ℝ} {c : ℝ → ℝ → ℝ} (hg : Continuous g)
    (hc : Continuous (Function.uncurry c)) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hsupp : ∀ q, R ^ 2 ≤ q → g q = 0) :
    ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
        g (4 - 2 * Real.cos x - 2 * Real.cos y) * c x y =
      ∫ r in (0 : ℝ)..R, r * g (r ^ 2) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        listStart_jac (r * Real.cos θ) * listStart_jac (r * Real.sin θ) *
          c (listStart_chart (r * Real.cos θ)) (listStart_chart (r * Real.sin θ)) := by
  have hπ := Real.pi_pos
  have hchart := listStart_chart_cont
  set F : ℝ → ℝ → ℝ := fun x y => g (4 - 2 * Real.cos x - 2 * Real.cos y) * c x y with hF
  have cF : Continuous (Function.uncurry F) := by
    have : Function.uncurry F = fun p : ℝ × ℝ =>
        g (4 - 2 * Real.cos p.1 - 2 * Real.cos p.2) * Function.uncurry c p := rfl
    rw [this]
    exact (hg.comp (by fun_prop)).mul hc
  have hb : ∀ x ∈ Set.Icc (0 : ℝ) R, -2 < x ∧ x < 2 ∧ -2 ≤ x ∧ x ≤ 2 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2], by linarith [hx.1], by linarith [hx.2]⟩
  have hRb := hb R ⟨hR.le, le_rfl⟩
  have hfar : ∀ k ∈ Set.Icc (listStart_chart R) Real.pi, ∀ y : ℝ,
      F k y = 0 ∧ F y k = 0 := by
    intro k hk y
    have h0R : 0 ≤ listStart_chart R := by
      have := Real.arcsin_nonneg.2 (by positivity : 0 ≤ R / 2)
      unfold listStart_chart
      linarith
    have h1 := listStart_chart_cos hRb.2.2.1 hRb.2.2.2
    have h2 : Real.cos k ≤ Real.cos (listStart_chart R) :=
      Real.cos_le_cos_of_nonneg_of_le_pi h0R hk.2 hk.1
    have h3 := Real.cos_le_one y
    constructor
    · simp only [hF]
      rw [hsupp _ (by linarith), zero_mul]
    · simp only [hF]
      rw [hsupp _ (by linarith), zero_mul]
  set H : ℝ × ℝ → ℝ := fun p => g (p.1 ^ 2 + p.2 ^ 2) *
    c (listStart_chart p.1) (listStart_chart p.2) * listStart_jac p.1 * listStart_jac p.2 with hH
  have cinner : ∀ x, Continuous (F x) := fun x => cF.comp (Continuous.prodMk_right x)
  have cG : Continuous fun x => ∫ y in (0 : ℝ)..Real.pi, F x y :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cF 0 Real.pi
  have hinner : ∀ x, ∫ y in (0 : ℝ)..Real.pi, F x y =
      ∫ σ in (0 : ℝ)..R, F x (listStart_chart σ) * listStart_jac σ := fun x =>
    listStart_subst (cinner x) hR.le hR1 fun k hk => (hfar k hk x).2
  have houter : ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, F x y =
      ∫ σ in (0 : ℝ)..R, (∫ y in (0 : ℝ)..Real.pi, F (listStart_chart σ) y) *
        listStart_jac σ :=
    listStart_subst cG hR.le hR1 fun k hk => by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun y _ => (hfar k hk y).1]
      exact intervalIntegral.integral_zero
  have hbox : ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, F x y =
      ∫ x in (0 : ℝ)..R, ∫ y in (0 : ℝ)..R, H (x, y) := by
    rw [houter]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hR.le] at hx
    rw [hinner, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hR.le] at hy
    have h1 := listStart_chart_cos (hb x hx).2.2.1 (hb x hx).2.2.2
    have h2 := listStart_chart_cos (hb y hy).2.2.1 (hb y hy).2.2.2
    have e : 4 - 2 * Real.cos (listStart_chart x) - 2 * Real.cos (listStart_chart y) =
        x ^ 2 + y ^ 2 := by linarith
    simp only [hF, hH, e]
    ring
  have hjc : ∀ p : ℝ × ℝ → ℝ, Continuous p → ∀ s : Set (ℝ × ℝ), (∀ z ∈ s, -2 < p z ∧ p z < 2) →
      ContinuousOn (fun z => listStart_jac (p z)) s := fun p hp s hs z hz =>
    ((listStart_jac_deriv (hs z hz).1 (hs z hz).2).continuousAt.comp
      hp.continuousAt).continuousWithinAt
  have cHc : Continuous fun p : ℝ × ℝ => g (p.1 ^ 2 + p.2 ^ 2) *
      c (listStart_chart p.1) (listStart_chart p.2) :=
    (hg.comp (by fun_prop)).mul
      (hc.comp ((hchart.comp continuous_fst).prodMk (hchart.comp continuous_snd)))
  have cHon : ContinuousOn H (Set.Icc 0 R ×ˢ Set.Icc 0 R) :=
    (cHc.continuousOn.mul (hjc _ continuous_fst (Set.Icc 0 R ×ˢ Set.Icc 0 R) fun z hz =>
      ⟨(hb _ hz.1).1, (hb _ hz.1).2.1⟩)).mul
      (hjc _ continuous_snd (Set.Icc 0 R ×ˢ Set.Icc 0 R) fun z hz =>
        ⟨(hb _ hz.2).1, (hb _ hz.2).2.1⟩)
  have iH : MeasureTheory.IntegrableOn H (Set.Ioc 0 R ×ˢ Set.Ioc 0 R)
      MeasureTheory.volume :=
    (cHon.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hprod : ∫ x in (0 : ℝ)..R, ∫ y in (0 : ℝ)..R, H (x, y) =
      ∫ p in Set.Ioc 0 R ×ˢ Set.Ioc 0 R, H p := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setIntegral_prod H
      (by rwa [MeasureTheory.Measure.volume_eq_prod] at iH),
      intervalIntegral.integral_of_le hR.le]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ =>
      intervalIntegral.integral_of_le hR.le
  set f : ℝ × ℝ → ℝ := (Set.Ioc 0 R ×ˢ Set.Ioc 0 R).indicator H with hf
  have hff : ∫ p in Set.Ioc 0 R ×ˢ Set.Ioc 0 R, H p = ∫ p, f p :=
    (MeasureTheory.integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)).symm
  set K : ℝ × ℝ → ℝ := fun p => p.1 * H (p.1 * Real.cos p.2, p.1 * Real.sin p.2) with hK
  set S : Set (ℝ × ℝ) := Set.Ioc 0 R ×ˢ Set.Ioo 0 (Real.pi / 2) with hS
  have hST : S ⊆ polarCoord.target := by
    intro p hp
    exact ⟨hp.1.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hpolar : ∫ p, f p = ∫ p in S, K p := by
    rw [← integral_comp_polarCoord_symm f]
    have e : ∀ p ∈ polarCoord.target, p.1 • f (polarCoord.symm p) = S.indicator K p := by
      rintro ⟨r, θ⟩ hp
      obtain ⟨hr, hθ⟩ : 0 < r ∧ θ ∈ Set.Ioo (-Real.pi) Real.pi := hp
      change r * f (r * Real.cos θ, r * Real.sin θ) = S.indicator K (r, θ)
      by_cases hmem : (r, θ) ∈ S
      · have hθ' : θ ∈ Set.Ioo 0 (Real.pi / 2) := hmem.2
        have hrR : r ≤ R := hmem.1.2
        have hcpos : 0 < Real.cos θ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ'.1], hθ'.2⟩
        have hspos : 0 < Real.sin θ :=
          Real.sin_pos_of_pos_of_lt_pi hθ'.1 (by linarith [hθ'.2])
        have hin : (r * Real.cos θ, r * Real.sin θ) ∈ Set.Ioc 0 R ×ˢ Set.Ioc 0 R :=
          ⟨⟨mul_pos hr hcpos,
              (mul_le_of_le_one_right hr.le (Real.cos_le_one θ)).trans hrR⟩,
            ⟨mul_pos hr hspos,
              (mul_le_of_le_one_right hr.le (Real.sin_le_one θ)).trans hrR⟩⟩
        rw [Set.indicator_of_mem hmem, hf, Set.indicator_of_mem hin]
      · rw [Set.indicator_of_notMem hmem]
        by_cases hin : (r * Real.cos θ, r * Real.sin θ) ∈ Set.Ioc 0 R ×ˢ Set.Ioc 0 R
        · have hcpos : 0 < Real.cos θ := pos_of_mul_pos_right hin.1.1 hr.le
          have hspos : 0 < Real.sin θ := pos_of_mul_pos_right hin.2.1 hr.le
          have hθ0 : 0 < θ := by
            by_contra h
            have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h) hθ.1.le
            linarith
          have hθ1 : θ < Real.pi / 2 := by
            by_contra h
            have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h)
              (by linarith [hθ.2])
            linarith
          have hrR : R < r := by
            by_contra h
            exact hmem ⟨⟨hr, not_lt.1 h⟩, hθ0, hθ1⟩
          have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
          rw [hf, Set.indicator_of_mem hin]
          simp only [hH, hsq]
          rw [hsupp _ (pow_le_pow_left₀ hR.le hrR.le 2)]
          ring
        · rw [hf, Set.indicator_of_notMem hin, mul_zero]
    rw [MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet e,
      MeasureTheory.setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo),
      Set.inter_eq_self_of_subset_right hST]
  have cKon : ContinuousOn K (Set.Icc 0 R ×ˢ Set.Icc 0 (Real.pi / 2)) := by
    have cmap : Continuous fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
      fun_prop
    refine continuous_fst.continuousOn.mul (cHon.comp cmap.continuousOn fun p hp => ?_)
    have h1 : p.2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hp.2.1], hp.2.2⟩
    have hc0 : 0 ≤ Real.cos p.2 := Real.cos_nonneg_of_mem_Icc h1
    have hs0 : 0 ≤ Real.sin p.2 :=
      Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 (by linarith [hp.2.2])
    exact ⟨⟨mul_nonneg hp.1.1 hc0,
        (mul_le_of_le_one_right hp.1.1 (Real.cos_le_one _)).trans hp.1.2⟩,
      ⟨mul_nonneg hp.1.1 hs0,
        (mul_le_of_le_one_right hp.1.1 (Real.sin_le_one _)).trans hp.1.2⟩⟩
  have iK : MeasureTheory.IntegrableOn K S MeasureTheory.volume :=
    (cKon.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hKint : ∫ p in S, K p = ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..(Real.pi / 2), K (r, θ) := by
    rw [hS, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setIntegral_prod K
      (by rwa [MeasureTheory.Measure.volume_eq_prod] at iK),
      intervalIntegral.integral_of_le hR.le]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    change ∫ θ in Set.Ioo 0 (Real.pi / 2), K (r, θ) = _
    rw [intervalIntegral.integral_of_le (by positivity),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  change ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, F x y = _
  rw [hbox, hprod, hff, hpolar, hKint]
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  simp only [hK, hH, hsq]
  ring

/-- Reflection of one frequency: the full period is twice the half period. -/
private theorem listStart_reflect {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), h x =
      ∫ x in (0 : ℝ)..Real.pi, (h x + h (2 * Real.pi - x)) := by
  have ch : Continuous fun x => h (2 * Real.pi - x) := hh.comp (by fun_prop)
  rw [intervalIntegral.integral_add (hh.intervalIntegrable _ _) (ch.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left h (2 * Real.pi), sub_zero,
    show 2 * Real.pi - Real.pi = Real.pi by ring,
    intervalIntegral.integral_add_adjacent_intervals (hh.intervalIntegrable _ _)
      (hh.intervalIntegrable _ _)]

/-- The integral over the torus folded onto one quadrant. -/
private theorem listStart_quarter {F G : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (h : ∀ x y, F x y + F (2 * Real.pi - x) y + F x (2 * Real.pi - y) +
      F (2 * Real.pi - x) (2 * Real.pi - y) = 4 * G x y) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), F x y =
      4 * ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, G x y := by
  have cin : ∀ x, Continuous (F x) := fun x => hF.comp (Continuous.prodMk_right x)
  have cG : Continuous fun x => ∫ y in (0 : ℝ)..(2 * Real.pi), F x y :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 _
  have cr : Continuous (Function.uncurry fun x y => F x y + F x (2 * Real.pi - y)) :=
    hF.add (hF.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd)))
  have cH : Continuous fun x => ∫ y in (0 : ℝ)..Real.pi, (F x y + F x (2 * Real.pi - y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cr 0 _
  have hin : ∀ x, ∫ y in (0 : ℝ)..(2 * Real.pi), F x y =
      ∫ y in (0 : ℝ)..Real.pi, (F x y + F x (2 * Real.pi - y)) := fun x =>
    listStart_reflect (cin x)
  have cH' : Continuous fun x => ∫ y in (0 : ℝ)..Real.pi,
      (F (2 * Real.pi - x) y + F (2 * Real.pi - x) (2 * Real.pi - y)) :=
    cH.comp (continuous_const.sub continuous_id)
  rw [listStart_reflect cG, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [hin]
  have i1 : IntervalIntegrable (fun y => F x y + F x (2 * Real.pi - y))
      MeasureTheory.volume 0 Real.pi :=
    (cr.comp (Continuous.prodMk_right x)).intervalIntegrable _ _
  have i2 : IntervalIntegrable
      (fun y => F (2 * Real.pi - x) y + F (2 * Real.pi - x) (2 * Real.pi - y))
      MeasureTheory.volume 0 Real.pi :=
    (cr.comp (Continuous.prodMk_right (2 * Real.pi - x))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [← h]
  ring

/-- A Riemann sum on the grid of side `l` against the integral over the torus, with an error
bounded by a continuous majorant. -/
private theorem listStart_riemann {F G : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) {l : ℕ} (hl : 0 < l) {E : ℝ}
    (h : ∀ i j : ℕ, ∀ x ∈ Set.Icc (2 * Real.pi / l * i) (2 * Real.pi / l * (i + 1)),
      ∀ y ∈ Set.Icc (2 * Real.pi / l * j) (2 * Real.pi / l * (j + 1)),
        |F (2 * Real.pi / l * i) (2 * Real.pi / l * j) - F x y| ≤ E * G x y) :
    |(2 * Real.pi / l) ^ 2 * (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l,
        F (2 * Real.pi / l * i) (2 * Real.pi / l * j)) -
      ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), F x y| ≤
      E * ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), G x y := by
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * Real.pi / (l : ℝ) := ⟨_, rfl⟩
  rw [← hD]
  simp only [← hD] at h
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hD0 : 0 < D := hD ▸ div_pos (by positivity) hl'
  have hDl : D * l = 2 * Real.pi := by
    rw [hD, div_mul_cancel₀ _ hl'.ne']
  have split : ∀ f : ℝ → ℝ, Continuous f → ∫ x in (0 : ℝ)..(2 * Real.pi), f x =
      ∑ i ∈ Finset.range l, ∫ x in (D * i)..(D * (i + 1)), f x := by
    intro f hf
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (f := f)
      (a := fun i : ℕ => D * i) (n := l) (μ := MeasureTheory.volume)
      fun k _ => hf.intervalIntegrable _ _
    simp only [Nat.cast_zero, mul_zero, Nat.cast_add, Nat.cast_one] at h1
    rw [hDl] at h1
    exact h1.symm
  have cin : ∀ x, Continuous (F x) := fun x => hF.comp (Continuous.prodMk_right x)
  have cinG : ∀ x, Continuous (G x) := fun x => hG.comp (Continuous.prodMk_right x)
  have cI : ∀ a b : ℝ, Continuous fun x => ∫ y in a..b, F x y := fun a b =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF a b
  have cIG : ∀ a b : ℝ, Continuous fun x => ∫ y in a..b, G x y := fun a b =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG a b
  have cell : ∀ i j : ℕ, |D ^ 2 * F (D * i) (D * j) -
      ∫ x in (D * i)..(D * (i + 1)), ∫ y in (D * j)..(D * (j + 1)), F x y| ≤
      E * ∫ x in (D * i)..(D * (i + 1)), ∫ y in (D * j)..(D * (j + 1)), G x y := by
    intro i j
    have hi : D * (i : ℝ) ≤ D * (i + 1) := by linarith
    have hj : D * (j : ℝ) ≤ D * (j + 1) := by linarith
    have len : ∀ a : ℝ, D * (a + 1) - D * a = D := fun a => by ring
    have hconst : D ^ 2 * F (D * i) (D * j) = ∫ _ in (D * i)..(D * (i + 1)),
        ∫ _ in (D * j)..(D * (j + 1)), F (D * i) (D * j) := by
      simp only [intervalIntegral.integral_const, len, smul_eq_mul]
      ring
    have cd : Continuous fun x => ∫ y in (D * j)..(D * (j + 1)), (F (D * i) (D * j) - F x y) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x y => F (D * i) (D * j) - F x y) (continuous_const.sub hF) _ _
    have hsub : D ^ 2 * F (D * i) (D * j) -
        ∫ x in (D * i)..(D * (i + 1)), ∫ y in (D * j)..(D * (j + 1)), F x y =
        ∫ x in (D * i)..(D * (i + 1)), ∫ y in (D * j)..(D * (j + 1)),
          (F (D * i) (D * j) - F x y) := by
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
        ((cI _ _).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      exact (intervalIntegral.integral_sub intervalIntegrable_const
        ((cin x).intervalIntegrable _ _)).symm
    rw [hsub, ← intervalIntegral.integral_const_mul]
    have hin : ∀ x ∈ Set.Ioc (D * i) (D * (i + 1)),
        ‖∫ y in (D * j)..(D * (j + 1)), (F (D * i) (D * j) - F x y)‖ ≤
          E * ∫ y in (D * j)..(D * (j + 1)), G x y := by
      intro x hx
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le hj (Filter.Eventually.of_forall
        fun y hy => ?_) (((cinG x).const_mul E).intervalIntegrable _ _)
      rw [Real.norm_eq_abs]
      exact h i j x (Set.Ioc_subset_Icc_self hx) y (Set.Ioc_subset_Icc_self hy)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun x => ∫ y in (D * j)..(D * (j + 1)), (F (D * i) (D * j) - F x y))
      (g := fun x => E * ∫ y in (D * j)..(D * (j + 1)), G x y)
      (μ := MeasureTheory.volume) hi
      (Filter.Eventually.of_forall hin) (((cIG _ _).const_mul E).intervalIntegrable _ _)
    exact (Real.norm_eq_abs _ ▸ h1)
  have dF : ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), F x y =
      ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l,
        ∫ x in (D * i)..(D * (i + 1)), ∫ y in (D * j)..(D * (j + 1)), F x y := by
    rw [split _ (cI _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← intervalIntegral.integral_finsetSum fun j _ => (cI _ _).intervalIntegrable _ _]
    exact intervalIntegral.integral_congr fun x _ => split _ (cin x)
  have dG : ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), G x y =
      ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l,
        ∫ x in (D * i)..(D * (i + 1)), ∫ y in (D * j)..(D * (j + 1)), G x y := by
    rw [split _ (cIG _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← intervalIntegral.integral_finsetSum fun j _ => (cIG _ _).intervalIntegrable _ _]
    exact intervalIntegral.integral_congr fun x _ => split _ (cinG x)
  rw [dF, dG]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => cell i j)

/-! ### Fourier multipliers on the torus -/

/-- The real matrix with the Fourier multiplier `f` on the torus. -/
def listStart_kernel (l : ℕ) [NeZero l] (f : Site l → ℝ) : Matrix (Site l) (Site l) ℝ :=
  of fun x x' => ((l : ℝ) ^ 2)⁻¹ *
    ∑ k : Site l, f k * (Anderson2D.Fourier.phase l k (x - x')).re

/-- The character of a difference of sites. -/
private theorem listStart_phase_sub {l : ℕ} [NeZero l] (k x x' : Site l) :
    Anderson2D.Fourier.phase l k (x - x') =
      Anderson2D.Fourier.phase l k x *
        (starRingEnd ℂ) (Anderson2D.Fourier.phase l k x') := by
  have h : ∀ a b : ZMod l, ZMod.stdAddChar (a - b) =
      (ZMod.stdAddChar a : ℂ) * (starRingEnd ℂ) (ZMod.stdAddChar b) := fun a b => by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  simp only [Anderson2D.Fourier.phase, Prod.fst_sub, Prod.snd_sub, mul_sub, h, map_mul]
  ring

/-- The character at the opposite frequency is the conjugate. -/
private theorem listStart_phase_neg {l : ℕ} [NeZero l] (k y : Site l) :
    Anderson2D.Fourier.phase l (-k) y = (starRingEnd ℂ) (Anderson2D.Fourier.phase l k y) := by
  simp only [Anderson2D.Fourier.phase, Prod.fst_neg, Prod.snd_neg, neg_mul,
    AddChar.map_neg_eq_conj, map_mul]

/-- The form of a multiplier is a weighted sum of squares. -/
private theorem listStart_form {l : ℕ} [NeZero l] (f : Site l → ℝ) (v : Site l → ℝ) :
    v ⬝ᵥ (listStart_kernel l f *ᵥ v) = ((l : ℝ) ^ 2)⁻¹ * ∑ k : Site l, f k *
      ((∑ x, v x * (Anderson2D.Fourier.phase l k x).re) ^ 2 +
        (∑ x, v x * (Anderson2D.Fourier.phase l k x).im) ^ 2) := by
  have e : ∀ x x' : Site l, v x * (listStart_kernel l f x x' * v x') =
      ∑ k : Site l, ((l : ℝ) ^ 2)⁻¹ * (f k *
        ((v x * (Anderson2D.Fourier.phase l k x).re) *
            (v x' * (Anderson2D.Fourier.phase l k x').re) +
          (v x * (Anderson2D.Fourier.phase l k x).im) *
            (v x' * (Anderson2D.Fourier.phase l k x').im))) := by
    intro x x'
    simp only [listStart_kernel, of_apply]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [listStart_phase_sub, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp only [dotProduct, mulVec, Finset.mul_sum, e]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sq (∑ x, v x * (Anderson2D.Fourier.phase l k x).re),
    sq (∑ x, v x * (Anderson2D.Fourier.phase l k x).im), Finset.sum_mul_sum,
    Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- A multiplier matrix is symmetric. -/
private theorem listStart_kernel_symm {l : ℕ} [NeZero l] (f : Site l → ℝ) :
    (listStart_kernel l f).IsSymm := by
  refine IsSymm.ext fun x x' => ?_
  simp only [listStart_kernel, of_apply]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [listStart_phase_sub, listStart_phase_sub]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- A nonnegative multiplier gives a positive matrix. -/
private theorem listStart_kernel_pos {l : ℕ} [NeZero l] {f : Site l → ℝ} (hf : ∀ k, 0 ≤ f k) :
    (listStart_kernel l f).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun v => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact listStart_kernel_symm f
  · rw [star_trivial, listStart_form]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (hf k) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- The order of multipliers is the order of the forms. -/
private theorem listStart_kernel_le {l : ℕ} [NeZero l] {f g : Site l → ℝ}
    (h : ∀ k, f k ≤ g k) : LoewnerLe (listStart_kernel l f) (listStart_kernel l g) := by
  intro v
  rw [listStart_form, listStart_form]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (h k) (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)

/-! ### The free resolvent -/

/-- The resolvent of the free data is the free kernel divided by `Y`. -/
private theorem listStart_green {l : ℕ} [NeZero l] {u γ d : ℝ} {m : ℂ}
    (hz : 0 < (freeZ γ (4 - d) m).im) :
    (clData (l := l) (4 - d) u γ m.im (0, 0) (fun _ => m)).G =
      ((m.im⁻¹ : ℝ) : ℂ) • Anderson2D.Fourier.freeKernel l (freeZ γ (4 - d) m) := by
  have h0 : Anderson2D.Grid.remVar γ (0 : ℝ) = γ := by simp [Anderson2D.Grid.remVar]
  have h1 : fieldPencil (respHam (0 : Site l → ℝ)) (4 - d) γ (fun _ => m) =
      hopping l - freeZ γ (4 - d) m • (1 : Matrix (Site l) (Site l) ℂ) := by
    ext a b
    by_cases h : a = b
    · subst h
      simp [fieldPencil, respHam, freeZ]
      ring
    · simp [fieldPencil, respHam, freeZ, h]
  change ((m.im⁻¹ : ℝ) : ℂ) •
    (fieldPencil (respHam (0 : Site l → ℝ)) (4 - d) (Anderson2D.Grid.remVar γ 0)
      (fun _ => m))⁻¹ = _
  rw [h0, h1, Matrix.inv_eq_right_inv
    (Anderson2D.Fourier.hopping_sub_smul_mul_freeKernel _ hz.ne')]

/-- `Im G` of the free data is the multiplier `γ/|e − z|²`. -/
private theorem listStart_greenIm {l : ℕ} [NeZero l] {u γ d : ℝ} {m : ℂ} (hγ : 0 < γ)
    (hY : 0 < m.im) :
    (clData (l := l) (4 - d) u γ m.im (0, 0) (fun _ => m)).G.map Complex.im =
      listStart_kernel l (fun k => γ /
        ((Anderson2D.Fourier.dispersion l k - (freeZ γ (4 - d) m).re) ^ 2 + (γ * m.im) ^ 2)) := by
  have him : (freeZ γ (4 - d) m).im = γ * m.im := by simp [freeZ]
  have hz : 0 < (freeZ γ (4 - d) m).im := him ▸ mul_pos hγ hY
  set z := freeZ γ (4 - d) m with hzdef
  ext x x'
  rw [map_apply, listStart_green hz, Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul]
  simp only [Anderson2D.Fourier.freeKernel, of_apply, listStart_kernel]
  have hc : ((l : ℂ) ^ 2)⁻¹ = ((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by simp
  rw [hc, Complex.im_ofReal_mul, Complex.im_sum, ← mul_assoc,
    mul_comm (m.im⁻¹) (((l : ℝ) ^ 2)⁻¹), mul_assoc]
  refine congrArg _ ?_
  have hinv : ∀ k : Site l, (((Anderson2D.Fourier.dispersion l k : ℂ) - z)⁻¹).im =
      γ * m.im / ((Anderson2D.Fourier.dispersion l k - z.re) ^ 2 + (γ * m.im) ^ 2) ∧
      (((Anderson2D.Fourier.dispersion l k : ℂ) - z)⁻¹).re =
      (Anderson2D.Fourier.dispersion l k - z.re) /
        ((Anderson2D.Fourier.dispersion l k - z.re) ^ 2 + (γ * m.im) ^ 2) := by
    intro k
    have hn : Complex.normSq ((Anderson2D.Fourier.dispersion l k : ℂ) - z) =
        (Anderson2D.Fourier.dispersion l k - z.re) ^ 2 + (γ * m.im) ^ 2 := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, him]
      ring
    constructor
    · rw [Complex.inv_im, hn, Complex.sub_im, Complex.ofReal_im, him, zero_sub, neg_neg]
    · rw [Complex.inv_re, hn, Complex.sub_re, Complex.ofReal_re]
  -- the odd part cancels under `k → -k`
  set D : Site l → ℝ := fun k =>
    (Anderson2D.Fourier.dispersion l k - z.re) ^ 2 + (γ * m.im) ^ 2 with hD
  set O : Site l → ℝ := fun k => (Anderson2D.Fourier.phase l k (x - x')).im *
    ((Anderson2D.Fourier.dispersion l k - z.re) / D k) with hO
  have hodd : ∑ k, O k = 0 := by
    have h1 : ∑ k, O (-k) = ∑ k, O k :=
      Fintype.sum_equiv (Equiv.neg (Site l)) (fun k => O (-k)) O fun _ => rfl
    have h2 : ∀ k, O (-k) = -O k := by
      intro k
      simp only [hO, hD, Anderson2D.Fourier.dispersion_neg, listStart_phase_neg,
        Complex.conj_im, neg_mul]
    simp only [h2, Finset.sum_neg_distrib] at h1
    linarith
  have hterm : ∀ k : Site l, (Anderson2D.Fourier.phase l k (x - x') *
      ((Anderson2D.Fourier.dispersion l k : ℂ) - z)⁻¹).im =
      m.im * (γ / D k * (Anderson2D.Fourier.phase l k (x - x')).re) + O k := by
    intro k
    rw [Complex.mul_im, (hinv k).1, (hinv k).2]
    simp only [hO, hD]
    ring
  rw [← hzdef]
  simp only [hterm]
  rw [Finset.sum_add_distrib, hodd, add_zero, ← Finset.mul_sum, inv_mul_cancel_left₀ hY.ne']

/-! ### The tent multiplier near the band edge -/

/-- The sum over residues as a sum over `0 ≤ j < l`. -/
private theorem listStart_sum_zmod {l : ℕ} [NeZero l] (f : ℕ → ℝ) :
    ∑ a : ZMod l, f a.val = ∑ j ∈ Finset.range l, f j := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos l)).symm⟩
  exact Fin.sum_univ_eq_sum_range f (n + 1)

/-- The real part of the character at integer representatives of the site. -/
private theorem listStart_phase_cos {l : ℕ} [NeZero l] (k y : Site l) {n1 n2 : ℤ}
    (h1 : (n1 : ZMod l) = y.1) (h2 : (n2 : ZMod l) = y.2) :
    (Anderson2D.Fourier.phase l k y).re =
      Real.cos (2 * Real.pi / l * k.1.val * n1 + 2 * Real.pi / l * k.2.val * n2) := by
  have h : ∀ (a : ZMod l) (n : ℤ), ZMod.stdAddChar (a * (n : ZMod l)) =
      Complex.exp (((2 * Real.pi / l * a.val * n : ℝ) : ℂ) * Complex.I) := by
    intro a n
    have e : a * (n : ZMod l) = (((a.val : ℤ) * n : ℤ) : ZMod l) := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [e, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [Anderson2D.Fourier.phase, ← h1, ← h2, h, h, ← Complex.exp_add, ← add_mul,
    ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]

/-- The multiplier matrix of a function of `4 − e(k)` as a Riemann sum. -/
private theorem listStart_entry {l : ℕ} [NeZero l] (τ : ℝ → ℝ) (x x' : Site l) {n1 n2 : ℤ}
    (h1 : (n1 : ZMod l) = (x - x').1) (h2 : (n2 : ZMod l) = (x - x').2) :
    listStart_kernel l (fun k => τ (4 - Anderson2D.Fourier.dispersion l k)) x x' =
      ((2 * Real.pi) ^ 2)⁻¹ * ((2 * Real.pi / l) ^ 2 *
        ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l,
          τ (4 - 2 * Real.cos (2 * Real.pi / l * i) - 2 * Real.cos (2 * Real.pi / l * j)) *
            Real.cos (n1 * (2 * Real.pi / l * i) + n2 * (2 * Real.pi / l * j))) := by
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  have hc : ((2 * Real.pi) ^ 2)⁻¹ * (2 * Real.pi / l) ^ 2 = ((l : ℝ) ^ 2)⁻¹ := by
    have := Real.pi_ne_zero
    field_simp
  set F : ℕ → ℕ → ℝ := fun i j =>
    τ (4 - 2 * Real.cos (2 * Real.pi / l * i) - 2 * Real.cos (2 * Real.pi / l * j)) *
      Real.cos (n1 * (2 * Real.pi / l * i) + n2 * (2 * Real.pi / l * j)) with hF
  have hk : ∀ k : Site l, τ (4 - Anderson2D.Fourier.dispersion l k) *
      (Anderson2D.Fourier.phase l k (x - x')).re = F k.1.val k.2.val := by
    intro k
    have e : 4 - Anderson2D.Fourier.dispersion l k =
        4 - 2 * Real.cos (2 * Real.pi / l * k.1.val) -
          2 * Real.cos (2 * Real.pi / l * k.2.val) := by
      simp only [Anderson2D.Fourier.dispersion, Anderson2D.Fourier.symbol,
        Anderson2D.Fourier.freq]
      rw [mul_div_right_comm, mul_div_right_comm (2 * Real.pi) (k.2.val : ℝ)]
      ring
    rw [listStart_phase_cos k _ h1 h2, e]
    simp only [hF]
    congr 2
    ring
  rw [← mul_assoc, hc]
  simp only [listStart_kernel, of_apply]
  refine congrArg _ ?_
  rw [Finset.sum_congr rfl fun k _ => hk k, Fintype.sum_prod_type]
  simp only
  rw [listStart_sum_zmod (l := l) fun i => ∑ b : ZMod l, F i b.val]
  exact Finset.sum_congr rfl fun i _ => listStart_sum_zmod (F i)

/-- The angular integral of a product of two cosines. -/
private theorem listStart_angle2 {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 10) (a b : ℝ) :
    |∫ θ in (0 : ℝ)..(Real.pi / 2),
        listStart_jac (r * Real.cos θ) * listStart_jac (r * Real.sin θ) *
          (Real.cos (a * listStart_chart (r * Real.cos θ)) *
            Real.cos (b * listStart_chart (r * Real.sin θ)))| ≤
      100 / Real.sqrt (1 + r * max |a| |b|) := by
  have hchart := listStart_chart_cont
  have harg : ∀ t : ℝ, |t| ≤ 1 → -2 < r * t ∧ r * t < 2 := fun t ht => by
    have : |r * t| ≤ 1 / 10 := by
      rw [abs_mul, abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le ht).trans hr1
    have := abs_le.1 this
    constructor <;> linarith [this.1, this.2]
  have cw : ∀ f : ℝ → ℝ, Continuous f → (∀ θ, |f θ| ≤ 1) →
      Continuous fun θ => listStart_jac (r * f θ) := fun f hf hb =>
    continuous_iff_continuousAt.2 fun θ => ContinuousAt.comp (g := listStart_jac)
      (listStart_jac_deriv (harg _ (hb θ)).1 (harg _ (hb θ)).2).continuousAt
      (continuous_const.mul hf).continuousAt
  have cwc := cw _ Real.continuous_cos Real.abs_cos_le_one
  have cws := cw _ Real.continuous_sin Real.abs_sin_le_one
  have cch : Continuous fun θ => listStart_chart (r * Real.cos θ) :=
    hchart.comp (by fun_prop)
  have csh : Continuous fun θ => listStart_chart (r * Real.sin θ) :=
    hchart.comp (by fun_prop)
  have main : ∀ y1 y2 : ℝ, |y2| ≤ |y1| →
      |∫ θ in (0 : ℝ)..(Real.pi / 2),
        listStart_jac (r * Real.cos θ) * listStart_jac (r * Real.sin θ) *
          (Real.cos (y1 * listStart_chart (r * Real.cos θ)) *
            Real.cos (y2 * listStart_chart (r * Real.sin θ)))| ≤
        100 / Real.sqrt (1 + r * |y1|) := by
    intro y1 y2 hy
    have h1 := listStart_angle hr hr1 (y1 := |y1|) (y2 := |y2|) (by rwa [abs_abs])
    have h2 := listStart_angle hr hr1 (y1 := |y1|) (y2 := -|y2|) (by rwa [abs_neg, abs_abs])
    have i : ∀ y : ℝ, IntervalIntegrable (fun θ =>
        listStart_jac (r * Real.cos θ) * listStart_jac (r * Real.sin θ) *
          Real.cos (|y1| * listStart_chart (r * Real.cos θ) +
            y * listStart_chart (r * Real.sin θ))) MeasureTheory.volume 0 (Real.pi / 2) :=
      fun y => ((cwc.mul cws).mul (Real.continuous_cos.comp
        ((continuous_const.mul cch).add (continuous_const.mul csh)))).intervalIntegrable _ _
    have e : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        listStart_jac (r * Real.cos θ) * listStart_jac (r * Real.sin θ) *
          (Real.cos (y1 * listStart_chart (r * Real.cos θ)) *
            Real.cos (y2 * listStart_chart (r * Real.sin θ))) =
        (1 / 2) * ((∫ θ in (0 : ℝ)..(Real.pi / 2),
          listStart_jac (r * Real.cos θ) * listStart_jac (r * Real.sin θ) *
            Real.cos (|y1| * listStart_chart (r * Real.cos θ) +
              |y2| * listStart_chart (r * Real.sin θ))) +
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            listStart_jac (r * Real.cos θ) * listStart_jac (r * Real.sin θ) *
              Real.cos (|y1| * listStart_chart (r * Real.cos θ) +
                -|y2| * listStart_chart (r * Real.sin θ))) := by
      rw [← intervalIntegral.integral_add (i _) (i _), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have habs : ∀ y t : ℝ, Real.cos (|y| * t) = Real.cos (y * t) := fun y t => by
        rw [← Real.cos_abs (y * t), abs_mul, ← Real.cos_abs (|y| * t), abs_mul, abs_abs]
      simp only [neg_mul, ← sub_eq_add_neg]
      rw [Real.cos_add, Real.cos_sub, habs, habs]
      have hs : Real.sin (|y1| * listStart_chart (r * Real.cos θ)) *
          Real.sin (|y2| * listStart_chart (r * Real.sin θ)) =
          Real.sin (|y1| * listStart_chart (r * Real.cos θ)) *
          Real.sin (|y2| * listStart_chart (r * Real.sin θ)) := rfl
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h3 := (abs_add_le _ _).trans (add_le_add h1 h2)
    linarith
  rcases le_total |b| |a| with h | h
  · rw [max_eq_left h]
    exact main a b h
  · rw [max_eq_right h]
    have hswap := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2)
      (fun θ => listStart_jac (r * Real.cos θ) * listStart_jac (r * Real.sin θ) *
        (Real.cos (a * listStart_chart (r * Real.cos θ)) *
          Real.cos (b * listStart_chart (r * Real.sin θ)))) (Real.pi / 2)
    rw [sub_self, sub_zero] at hswap
    rw [← hswap]
    refine le_of_eq_of_le (congrArg _ (intervalIntegral.integral_congr fun θ _ => ?_))
      (main b a h)
    simp only [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    ring

/-- The torus integrals of the tent of half width `2w` at `s`: an upper bound and a lower bound
of its Fourier coefficients. -/
private theorem listStart_tent_fourier {s w R : ℝ} (hw : 0 < w) (hws : 4 * w ≤ s)
    (hR : 0 < R) (hR1 : R ≤ 1 / 10) (hsR : s + 2 * w ≤ R ^ 2) (n1 n2 : ℤ) :
    |∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        listStart_tent s w (4 - 2 * Real.cos x - 2 * Real.cos y) *
          Real.cos (n1 * x + n2 * y)| ≤
      400 * w / Real.sqrt (1 + Real.sqrt (s / 2) * max |(n1 : ℝ)| |(n2 : ℝ)|) ∧
    (|(n1 : ℝ)| * R ≤ 1 / 2 → |(n2 : ℝ)| * R ≤ 1 / 2 →
      (22 / 5) * w ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        listStart_tent s w (4 - 2 * Real.cos x - 2 * Real.cos y) *
          Real.cos (n1 * x + n2 * y)) := by
  have hπ := Real.pi_pos
  have hτ := listStart_tent_cont s w
  have hsupp : ∀ q, R ^ 2 ≤ q → listStart_tent s w q = 0 := fun q hq =>
    listStart_tent_zero hw (le_trans (by linarith) (le_abs_self _))
  have hchart := listStart_chart_cont
  have per : ∀ (n : ℤ) (x : ℝ), Real.cos (n * (2 * Real.pi - x)) = Real.cos (n * x) ∧
      Real.sin (n * (2 * Real.pi - x)) = -Real.sin (n * x) := by
    intro n x
    have e : (n : ℝ) * (2 * Real.pi - x) = -((n : ℝ) * x) + (n : ℤ) * (2 * Real.pi) := by ring
    constructor
    · rw [e, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    · rw [e, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  have perc : ∀ x : ℝ, Real.cos (2 * Real.pi - x) = Real.cos x := fun x =>
    Real.cos_two_pi_sub x
  set F : ℝ → ℝ → ℝ := fun x y =>
    listStart_tent s w (4 - 2 * Real.cos x - 2 * Real.cos y) * Real.cos (n1 * x + n2 * y)
    with hF
  have cF : Continuous (Function.uncurry F) :=
    (hτ.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
      4 - 2 * Real.cos p.1 - 2 * Real.cos p.2)).mul
      (by fun_prop : Continuous fun p : ℝ × ℝ => Real.cos (n1 * p.1 + n2 * p.2))
  have hfold := listStart_quarter (G := fun x y =>
    listStart_tent s w (4 - 2 * Real.cos x - 2 * Real.cos y) *
      (Real.cos (n1 * x) * Real.cos (n2 * y))) cF (fun x y => by
      simp only [hF, perc, Real.cos_add, (per n1 x).1, (per n1 x).2, (per n2 y).1,
        (per n2 y).2]
      ring)
  have hpol := listStart_polar (g := listStart_tent s w)
    (c := fun x y => Real.cos (n1 * x) * Real.cos (n2 * y)) hτ
    ((by fun_prop : Continuous fun p : ℝ × ℝ => Real.cos (n1 * p.1) * Real.cos (n2 * p.2)))
    hR (hR1.trans (by norm_num)) hsupp
  set A : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(Real.pi / 2),
    listStart_jac (r * Real.cos θ) * listStart_jac (r * Real.sin θ) *
      (Real.cos (n1 * listStart_chart (r * Real.cos θ)) *
        Real.cos (n2 * listStart_chart (r * Real.sin θ))) with hA
  have hval : ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), F x y =
      4 * ∫ r in (0 : ℝ)..R, r * listStart_tent s w (r ^ 2) * A r := by
    rw [hfold, hpol]
  have hint := listStart_tent_int (s := s) (w := w) (R := R) hw (by linarith) hsR
  have cwt : Continuous fun r => r * listStart_tent s w (r ^ 2) :=
    continuous_id.mul (hτ.comp (by fun_prop))
  -- continuity of the angular integral on `[0, R]`
  set jc : ℝ → ℝ := fun σ => (Real.sqrt (max (1 - σ ^ 2 / 4) (1 / 2)))⁻¹ with hjc
  have cjc : Continuous jc :=
    (Real.continuous_sqrt.comp (by fun_prop)).inv₀ fun σ =>
      (Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) (le_max_right _ _))).ne'
  have hjceq : ∀ σ : ℝ, |σ| ≤ 1 / 10 → listStart_jac σ = jc σ := by
    intro σ hσ
    have h2 : σ ^ 2 ≤ 1 / 100 := by
      have h3 := pow_le_pow_left₀ (abs_nonneg σ) hσ 2
      rw [sq_abs] at h3
      exact h3.trans (by norm_num)
    simp only [listStart_jac, hjc]
    rw [max_eq_left (by linarith)]
  set A' : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(Real.pi / 2),
    jc (r * Real.cos θ) * jc (r * Real.sin θ) *
      (Real.cos (n1 * listStart_chart (r * Real.cos θ)) *
        Real.cos (n2 * listStart_chart (r * Real.sin θ))) with hA'
  have cA' : Continuous A' := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 _
    have c1 : Continuous fun p : ℝ × ℝ => p.1 * Real.cos p.2 := by fun_prop
    have c2 : Continuous fun p : ℝ × ℝ => p.1 * Real.sin p.2 := by fun_prop
    exact ((cjc.comp c1).mul (cjc.comp c2)).mul
      ((Real.continuous_cos.comp (continuous_const.mul (hchart.comp c1))).mul
        (Real.continuous_cos.comp (continuous_const.mul (hchart.comp c2))))
  have hr10 : ∀ r ∈ Set.Icc (0 : ℝ) R, ∀ t : ℝ, |t| ≤ 1 → |r * t| ≤ 1 / 10 := by
    intro r hr t ht
    rw [abs_mul, abs_of_nonneg hr.1]
    exact ((mul_le_of_le_one_right hr.1 ht).trans hr.2).trans hR1
  have hAA : ∀ r ∈ Set.Icc (0 : ℝ) R, A r = A' r := by
    intro r hr
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [hjceq _ (hr10 r hr _ (Real.abs_cos_le_one θ)),
      hjceq _ (hr10 r hr _ (Real.abs_sin_le_one θ))]
  have hval' : ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), F x y =
      4 * ∫ r in (0 : ℝ)..R, r * listStart_tent s w (r ^ 2) * A' r := by
    rw [hval]
    refine congrArg _ (intervalIntegral.integral_congr fun r hr => ?_)
    rw [Set.uIcc_of_le hR.le] at hr
    rw [hAA r hr]
  have hsuppr : ∀ r ∈ Set.Icc (0 : ℝ) R, listStart_tent s w (r ^ 2) ≠ 0 →
      Real.sqrt (s / 2) ≤ r ∧ 0 < r := by
    intro r hr h
    have h1 : s / 2 ≤ r ^ 2 := by
      by_contra hc
      rw [not_le] at hc
      refine h (listStart_tent_zero hw ?_)
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    have h2 : Real.sqrt (s / 2) ≤ r := Real.sqrt_le_iff.2 ⟨hr.1, h1⟩
    exact ⟨h2, lt_of_lt_of_le (Real.sqrt_pos.2 (by linarith)) h2⟩
  change |∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), F x y| ≤ _ ∧
    (_ → _ → _ ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), F x y)
  rw [hval']
  obtain ⟨N, hN⟩ : ∃ N, N = max |(n1 : ℝ)| |(n2 : ℝ)| := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ le_trans (abs_nonneg _) (le_max_left _ _)
  rw [← hN]
  constructor
  · set K : ℝ := 100 / Real.sqrt (1 + Real.sqrt (s / 2) * N) with hK
    have hK0 : 0 ≤ K := by positivity
    have hpt : ∀ r ∈ Set.Ioc (0 : ℝ) R,
        ‖r * listStart_tent s w (r ^ 2) * A' r‖ ≤ K * (r * listStart_tent s w (r ^ 2)) := by
      intro r hr
      have hr' : r ∈ Set.Icc (0 : ℝ) R := Set.Ioc_subset_Icc_self hr
      have h0 : 0 ≤ r * listStart_tent s w (r ^ 2) :=
        mul_nonneg hr'.1 (listStart_tent_nonneg _ _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, mul_comm K]
      by_cases ht : listStart_tent s w (r ^ 2) = 0
      · simp [ht]
      refine mul_le_mul_of_nonneg_left ?_ h0
      obtain ⟨h1, h2⟩ := hsuppr r hr' ht
      rw [← hAA r hr']
      refine (listStart_angle2 h2 (hr.2.trans hR1) _ _).trans ?_
      rw [← hN]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) (Real.sqrt_le_sqrt ?_)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h1 hN0)
    have h := intervalIntegral.norm_integral_le_of_norm_le hR.le
      (Filter.Eventually.of_forall hpt)
      ((continuous_const.mul cwt).intervalIntegrable (μ := MeasureTheory.volume) 0 R)
    rw [intervalIntegral.integral_const_mul, hint, Real.norm_eq_abs] at h
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)).trans (le_of_eq ?_)
    rw [hK]
    ring
  · intro hn1 hn2
    have hlow : ∀ r ∈ Set.Icc (0 : ℝ) R, 0 < r → 11 / 10 ≤ A r := by
      intro r hr hr0
      have hr1 : r ≤ 1 / 10 := hr.2.trans hR1
      have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), (3 / 4 : ℝ) ≤
          listStart_jac (r * Real.cos θ) * listStart_jac (r * Real.sin θ) *
            (Real.cos (n1 * listStart_chart (r * Real.cos θ)) *
              Real.cos (n2 * listStart_chart (r * Real.sin θ))) := by
        intro θ _
        have h1 := hr10 r hr _ (Real.abs_cos_le_one θ)
        have h2 := hr10 r hr _ (Real.abs_sin_le_one θ)
        have hcos : ∀ (n : ℤ) (t : ℝ), |(n : ℝ)| * R ≤ 1 / 2 → |t| ≤ 1 →
            |r * t| ≤ 1 / 10 → 87 / 100 ≤ Real.cos (n * listStart_chart (r * t)) := by
          intro n t hn ht hrt
          have h3 : |listStart_chart (r * t)| ≤ 501 / 500 * R := by
            refine (listStart_chart_le hrt).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            rw [abs_mul, abs_of_pos hr0]
            exact (mul_le_of_le_one_right hr0.le ht).trans hr.2
          have h4 : |(n : ℝ) * listStart_chart (r * t)| ≤ 501 / 1000 := by
            rw [abs_mul]
            have h5 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (n : ℝ))
            linarith
          have h6 := pow_le_pow_left₀ (abs_nonneg _) h4 2
          rw [sq_abs] at h6
          refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos)
          have e : ((501 : ℝ) / 1000) ^ 2 ≤ 26 / 100 := by norm_num
          linarith
        have c1 := hcos n1 _ hn1 (Real.abs_cos_le_one θ) h1
        have c2 := hcos n2 _ hn2 (Real.abs_sin_le_one θ) h2
        have w1 := (listStart_jac_bounds h1).1
        have w2 := (listStart_jac_bounds h2).1
        have p1 : (1 : ℝ) * 1 ≤
            listStart_jac (r * Real.cos θ) * listStart_jac (r * Real.sin θ) :=
          mul_le_mul w1 w2 zero_le_one (by linarith)
        have p2 : (87 / 100 : ℝ) * (87 / 100) ≤
            Real.cos (n1 * listStart_chart (r * Real.cos θ)) *
              Real.cos (n2 * listStart_chart (r * Real.sin θ)) :=
          mul_le_mul c1 c2 (by norm_num) (le_trans (by norm_num) c1)
        refine le_trans (by norm_num : (3 / 4 : ℝ) ≤ (1 * 1) * ((87 / 100) * (87 / 100))) ?_
        exact mul_le_mul p1 p2 (by norm_num) (le_trans (by norm_num) p1)
      have cA : ContinuousOn (fun θ =>
          listStart_jac (r * Real.cos θ) * listStart_jac (r * Real.sin θ) *
            (Real.cos (n1 * listStart_chart (r * Real.cos θ)) *
              Real.cos (n2 * listStart_chart (r * Real.sin θ)))) Set.univ := by
        have c1 : Continuous fun θ => r * Real.cos θ := by fun_prop
        have c2 : Continuous fun θ => r * Real.sin θ := by fun_prop
        have c : Continuous fun θ =>
            jc (r * Real.cos θ) * jc (r * Real.sin θ) *
              (Real.cos (n1 * listStart_chart (r * Real.cos θ)) *
                Real.cos (n2 * listStart_chart (r * Real.sin θ))) :=
          ((cjc.comp c1).mul (cjc.comp c2)).mul
            ((Real.continuous_cos.comp (continuous_const.mul (hchart.comp c1))).mul
              (Real.continuous_cos.comp (continuous_const.mul (hchart.comp c2))))
        refine c.continuousOn.congr fun θ _ => ?_
        rw [hjceq _ (hr10 r hr _ (Real.abs_cos_le_one θ)),
          hjceq _ (hr10 r hr _ (Real.abs_sin_le_one θ))]
      have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
        (by positivity : (0 : ℝ) ≤ Real.pi / 2)
        (intervalIntegrable_const (c := (3 / 4 : ℝ)))
        ((continuousOn_univ.1 cA).intervalIntegrable _ _) hpt
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
      refine le_trans ?_ h
      linarith [Real.pi_gt_three]
    have hpt : ∀ r ∈ Set.Icc (0 : ℝ) R,
        11 / 10 * (r * listStart_tent s w (r ^ 2)) ≤
          r * listStart_tent s w (r ^ 2) * A' r := by
      intro r hr
      have h0 : 0 ≤ r * listStart_tent s w (r ^ 2) :=
        mul_nonneg hr.1 (listStart_tent_nonneg _ _ _)
      rw [mul_comm (11 / 10 : ℝ)]
      by_cases ht : listStart_tent s w (r ^ 2) = 0
      · simp [ht]
      refine mul_le_mul_of_nonneg_left ?_ h0
      rw [← hAA r hr]
      exact hlow r hr (hsuppr r hr ht).2
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hR.le
      ((continuous_const.mul cwt).intervalIntegrable 0 R)
      ((cwt.mul cA').intervalIntegrable 0 R) hpt
    simp only [Pi.mul_apply] at h
    rw [intervalIntegral.integral_const_mul, hint] at h
    linarith

/-! ### The parameters at the band edge -/

/-- The variance, the free root and the mesh at one point, for large `u`. -/
private theorem listStart_params (B B₀ : ℝ) (hB : 0 < B) (hB₀ : 40 < B₀) : ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ᶠ u : ℝ in atTop,
    ∀ M T d : ℝ, EdgeParams B d₀ u M T d → ∀ (l : ℕ) [NeZero l], Even l →
    u ^ 63 ≤ edgeVar M T * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∀ m : ℂ, FreeRoot l (4 - d) (edgeVar M T) m →
    0 < edgeVar M T ∧ 1 / 8 ≤ m.im ∧ m.im ≤ 1 / 2 ∧
    ∃ h s η : ℝ, h = Real.sqrt (u / M) ∧ s = 4 - (freeZ (edgeVar M T) (4 - d) m).re ∧
      η = edgeVar M T * m.im ∧ 0 < h ∧ h ^ 2 / 2 ≤ s ∧ s ≤ 16 / 5 * h ^ 2 ∧ 600 * η ≤ s ∧
      h ^ 2 ≤ 8 * u * η ∧ h ^ 2 ≤ 1 / 500 ∧ u ^ 31 ≤ h * l := by
  obtain ⟨d₁, C₁, hd₁, -, -, hroot⟩ := edgeFree_root B B₀ hB hB₀
  refine ⟨min d₁ (1 / 1000), lt_min hd₁ (by norm_num), ?_⟩
  have hlog : ∀ᶠ u : ℝ in atTop, Real.log u ≤ 1 / 1000 * u := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 1000),
      eventually_ge_atTop (1 : ℝ)] with u h hu
    rw [Real.norm_of_nonneg (Real.log_nonneg hu), id_eq,
      Real.norm_of_nonneg (by linarith)] at h
    exact h
  filter_upwards [hroot, edgeParams_facts B hB, eventually_ge_atTop (600 : ℝ), hlog]
    with u hur hfacts hu hlogu M T d hP l _ heven hlow hup m hm
  have hu0 : 0 < u := by linarith
  have hP₁ : EdgeParams B d₁ u M T d :=
    ⟨hP.1, hP.2.1, hP.2.2.1.trans (min_le_left _ _), hP.2.2.2⟩
  have hdd : d ≤ 1 / 1000 := hP.2.2.1.trans (min_le_right _ _)
  have hP8 : EdgeParams B (1 / 8) u M T d :=
    ⟨hP.1, hP.2.1, hdd.trans (by norm_num), hP.2.2.2⟩
  obtain ⟨m', hm', h18, h12, -, hlo, hhi⟩ := hur M T d hP₁ l heven hlow hup
  obtain ⟨-, hγ, hγu1, -, -⟩ := hfacts M T d hP8
  obtain rfl := freeRoot_unique l (4 - d) (edgeVar M T) hγ hm' hm
  obtain ⟨hM, -, -, hT, hueq, -⟩ := hP
  have hk1 : 1 - Real.exp (-T) ≤ 1 := by linarith [Real.exp_pos (-T)]
  have hk2 : 5 / 8 ≤ 1 - Real.exp (-T) := by
    have h1 : Real.exp (-T) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h2 := Real.exp_neg_one_lt_d9
    have h3 : (0.3678794412 : ℝ) ≤ 3 / 8 := by norm_num
    linarith
  have hk0 : 0 < 1 - Real.exp (-T) := by linarith
  have hγ1 : 1 ≤ edgeVar M T * M := by
    have e : edgeVar M T * M = (1 - Real.exp (-T))⁻¹ := by
      unfold edgeVar
      field_simp
    rw [e]
    exact (one_le_inv₀ hk0).2 hk1
  have hγ2 : edgeVar M T * M ≤ 8 / 5 := by
    have e : edgeVar M T * M = (1 - Real.exp (-T))⁻¹ := by
      unfold edgeVar
      field_simp
    rw [e, inv_le_comm₀ hk0 (by norm_num)]
    exact le_trans (by norm_num) hk2
  obtain ⟨γ, hγdef⟩ : ∃ γ, γ = edgeVar M T := ⟨_, rfl⟩
  rw [← hγdef] at hγ hγu1 hγ1 hγ2 hlo hhi hlow ⊢
  have huM0 : 0 ≤ u / M := div_nonneg hu0.le hM.le
  have hlo' : u / M ≤ γ * u := by
    rw [div_le_iff₀ hM]
    have h1 := mul_le_mul_of_nonneg_right hγ1 hu0.le
    linarith
  have hhi' : γ * u ≤ 8 / 5 * (u / M) := by
    rw [← mul_div_assoc, le_div_iff₀ hM]
    have h1 := mul_le_mul_of_nonneg_right hγ2 hu0.le
    linarith
  have huM : u ≤ M := by
    have h1 := hlo'.trans hγu1
    rwa [div_le_one hM] at h1
  have hsq : Real.sqrt (u / M) ^ 2 = u / M := Real.sq_sqrt huM0
  have hsmall : u / M ≤ 1 / 500 := by
    have he : u / M = d + Real.log M / M / (4 * Real.pi) := by
      have := Real.pi_ne_zero
      have hM' := hM.ne'
      rw [hueq]
      field_simp
    have hexp : Real.exp 1 ≤ u := by
      have := Real.exp_one_lt_d9
      linarith
    have hmono : Real.log M / M ≤ Real.log u / u :=
      Real.log_div_self_antitoneOn hexp (hexp.trans huM) huM
    have h2 : Real.log u / u ≤ 1 / 1000 := by
      rw [div_le_iff₀ hu0]
      exact hlogu
    have h3 : Real.log M / M / (4 * Real.pi) ≤ 1 / 1000 := by
      have h4 : 0 ≤ Real.log M / M :=
        div_nonneg (Real.log_nonneg (by linarith)) hM.le
      exact (div_le_self h4 (by linarith [Real.pi_gt_three])).trans (hmono.trans h2)
    rw [he]
    linarith
  refine ⟨hγ, h18, h12, Real.sqrt (u / M), 4 - (freeZ γ (4 - d) m').re, γ * m'.im, rfl, rfl,
    rfl, Real.sqrt_pos.2 (div_pos hu0 hM), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsq]
    linarith
  · rw [hsq]
    linarith
  · have h1 : γ * m'.im ≤ γ * (1 / 2) := mul_le_mul_of_nonneg_left h12 hγ.le
    have h2 := mul_le_mul_of_nonneg_left hu hγ.le
    linarith
  · rw [hsq]
    have h1 : γ * (1 / 8) ≤ γ * m'.im := mul_le_mul_of_nonneg_left h18 hγ.le
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 8 * u)
    linarith
  · rwa [hsq]
  · have h1 : u ^ 63 * M ≤ 8 / 5 * (l : ℝ) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_right hlow hM.le
      have h3 := mul_le_mul_of_nonneg_right hγ2 (sq_nonneg (l : ℝ))
      linarith
    have h4 : (u ^ 31) ^ 2 ≤ (Real.sqrt (u / M) * l) ^ 2 := by
      rw [mul_pow, hsq, div_mul_eq_mul_div, le_div_iff₀ hM]
      have h5 : (8 / 5 : ℝ) ≤ u ^ 2 := by nlinarith
      have h6 : 8 / 5 * ((u ^ 31) ^ 2 * M) ≤ 8 / 5 * (u * (l : ℝ) ^ 2) := by
        have h7 : (u ^ 31) ^ 2 * u ^ 2 * M = u * (u ^ 63 * M) := by ring
        have h8 := mul_le_mul_of_nonneg_left h1 hu0.le
        have h9 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ (u ^ 31) ^ 2 * M)
        linarith
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h4

/-- The change of the shell term within one cell of the grid. -/
private theorem listStart_cell {s η Δ : ℝ} (hη : 0 < η) (hs : 12 * η ≤ s)
    (hΔ : 10 * Δ ≤ Real.sqrt s) (hD : 10 * Δ * Real.sqrt s ≤ η) (n1 n2 : ℤ) {a b x y : ℝ}
    (hx : |a - x| ≤ Δ) (hy : |b - y| ≤ Δ) :
    |listStart_tent s η (4 - 2 * Real.cos a - 2 * Real.cos b) * Real.cos (n1 * a + n2 * b) -
      listStart_tent s η (4 - 2 * Real.cos x - 2 * Real.cos y) * Real.cos (n1 * x + n2 * y)| ≤
    (10 * Δ * Real.sqrt s / (2 * η) + (|(n1 : ℝ)| + |(n2 : ℝ)|) * Δ) *
      (2 * listStart_tent s (3 * η) (4 - 2 * Real.cos x - 2 * Real.cos y)) := by
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans hx
  have hs0 : 0 ≤ s := by linarith
  have hr0 := Real.sqrt_nonneg s
  have hr2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 4 - 2 * Real.cos x - 2 * Real.cos y := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q', Q' = 4 - 2 * Real.cos a - 2 * Real.cos b := ⟨_, rfl⟩
  rw [← hQ, ← hQ']
  have hcx := Real.cos_le_one x
  have hcy := Real.cos_le_one y
  have hQ0 : 0 ≤ Q := by linarith
  have taylor : ∀ a x : ℝ, |a - x| ≤ Δ → 2 - 2 * Real.cos x ≤ Q →
      |Real.cos a - Real.cos x| ≤ Real.sqrt Q * Δ + Δ ^ 2 / 2 := by
    intro a x h hq
    have e : Real.cos a - Real.cos x =
        Real.cos x * (Real.cos (a - x) - 1) - Real.sin x * Real.sin (a - x) := by
      have h1 := Real.cos_add x (a - x)
      rw [add_sub_cancel] at h1
      rw [h1]
      ring
    have h1 : |Real.cos (a - x) - 1| ≤ Δ ^ 2 / 2 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one (a - x)])]
      have h2 := Real.one_sub_sq_div_two_le_cos (x := a - x)
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at h3
      linarith
    have h4 : |Real.sin x| ≤ Real.sqrt Q := by
      refine Real.abs_le_sqrt (le_trans ?_ hq)
      have h5 := Real.sin_sq_add_cos_sq x
      nlinarith [sq_nonneg (1 - Real.cos x)]
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, add_comm (Real.sqrt Q * Δ)]
    refine add_le_add ?_ ?_
    · exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one x)).trans h1
    · exact mul_le_mul h4 (Real.abs_sin_le_abs.trans h) (abs_nonneg _) (Real.sqrt_nonneg _)
  have hQQ : |Q' - Q| ≤ 4 * Δ * Real.sqrt Q + 2 * Δ ^ 2 := by
    have h1 := abs_le.1 (taylor a x hx (by linarith))
    have h2 := abs_le.1 (taylor b y hy (by linarith))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hcos : |Real.cos (n1 * a + n2 * b) - Real.cos (n1 * x + n2 * y)| ≤
      (|(n1 : ℝ)| + |(n2 : ℝ)|) * Δ := by
    have h1 : ∀ p q : ℝ, |Real.cos p - Real.cos q| ≤ |p - q| := fun p q => by
      have := Real.abs_cos_sub_cos_le p q
      exact this
    refine (h1 _ _).trans ?_
    have e : (n1 : ℝ) * a + n2 * b - (n1 * x + n2 * y) = n1 * (a - x) + n2 * (b - y) := by ring
    rw [e, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have hrhs : 0 ≤ 10 * Δ * Real.sqrt s / (2 * η) + (|(n1 : ℝ)| + |(n2 : ℝ)|) * Δ := by
    positivity
  have hsmallD : 2 * Δ ^ 2 ≤ 2 * Δ * Real.sqrt s := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith : Δ ≤ Real.sqrt s) hΔ0
    nlinarith
  have hnear : Q ≤ 4 * s → |Q' - Q| ≤ 10 * Δ * Real.sqrt s := by
    intro h
    have h1 : Real.sqrt Q ≤ 2 * Real.sqrt s := by
      rw [Real.sqrt_le_left (by positivity)]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * Δ)
    linarith
  by_cases hcase : |Q - s| ≤ 3 * η
  · have h1 : Q ≤ 4 * s := by
      have := (abs_le.1 hcase).2
      linarith
    have h2 : 1 ≤ 2 * listStart_tent s (3 * η) Q := by
      have := listStart_tent_half (s := s) (w := 3 * η) (q := Q) (by positivity) hcase
      linarith
    refine le_trans ?_ (le_mul_of_one_le_right hrhs h2)
    have e : listStart_tent s η Q' * Real.cos (n1 * a + n2 * b) -
        listStart_tent s η Q * Real.cos (n1 * x + n2 * y) =
        (listStart_tent s η Q' - listStart_tent s η Q) * Real.cos (n1 * a + n2 * b) +
        listStart_tent s η Q *
          (Real.cos (n1 * a + n2 * b) - Real.cos (n1 * x + n2 * y)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
      exact (listStart_tent_lip hη s Q' Q).trans
        (div_le_div_of_nonneg_right (hnear h1) (by positivity))
    · rw [abs_mul, abs_of_nonneg (listStart_tent_nonneg _ _ _)]
      exact (mul_le_mul (listStart_tent_le hη s Q) hcos (abs_nonneg _) zero_le_one).trans
        (le_of_eq (one_mul _))
  · rw [not_le] at hcase
    have h1 : listStart_tent s η Q = 0 := listStart_tent_zero hη (by linarith)
    have h2 : listStart_tent s η Q' = 0 := by
      refine listStart_tent_zero hη ?_
      rcases le_or_gt Q (4 * s) with h | h
      · have h3 := hnear h
        have h4 := abs_sub_le Q Q' s
        rw [abs_sub_comm Q Q'] at h4
        linarith
      · have h3 := (abs_le.1 hQQ).1
        obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt Q := ⟨_, rfl⟩
        have ht2 : t ^ 2 = Q := by rw [ht, Real.sq_sqrt hQ0]
        have ht0 : 2 * Real.sqrt s ≤ t := by
          rw [ht]
          exact Real.le_sqrt_of_sq_le (by nlinarith)
        have h4 : 4 * s - 8 * Δ * Real.sqrt s ≤ t ^ 2 - 4 * Δ * t := by
          have h5 := mul_nonneg (by linarith : 0 ≤ t - 2 * Real.sqrt s)
            (by linarith : 0 ≤ t + 2 * Real.sqrt s - 4 * Δ)
          nlinarith
        have h6 : Δ * Real.sqrt s ≤ s / 10 := by
          have := mul_le_mul_of_nonneg_right hΔ hr0
          nlinarith
        rw [← ht] at h3
        refine le_trans ?_ (le_abs_self _)
        linarith
    rw [h1, h2, zero_mul, zero_mul, sub_zero, abs_zero]
    exact mul_nonneg hrhs (mul_nonneg zero_le_two (listStart_tent_nonneg _ _ _))

/-- The entries of the shell matrix: decay like the inverse square root of the scaled distance,
and a lower bound within a support. -/
private theorem listStart_shellEntry {l : ℕ} [NeZero l] {u γ Y h s η Cs : ℝ} (hu : 600 ≤ u)
    (huC : 100 * (1000 + 30 * Cs) * (Cs + 2) ≤ u) (hCs : 0 < Cs) (hγ : 0 < γ)
    (hY1 : 1 / 8 ≤ Y) (hY2 : Y ≤ 1 / 2) (hη : η = γ * Y) (h0 : 0 < h) (hs1 : h ^ 2 / 2 ≤ s)
    (hs2 : s ≤ 16 / 5 * h ^ 2) (h600 : 600 * η ≤ s) (hηlow : h ^ 2 ≤ 8 * u * η)
    (hh500 : h ^ 2 ≤ 1 / 500) (hhl : u ^ 31 ≤ h * l) (x x' : Site l)
    (hdist : h * (torusDist x x' : ℝ) ≤ Cs * u + 1) :
    |listStart_kernel l (fun k => γ / (5 * η ^ 2) *
        listStart_tent s η (4 - Anderson2D.Fourier.dispersion l k)) x x'| ≤
      26 / Real.sqrt (1 + h * (torusDist x x' : ℝ)) ∧
    (h * (torusDist x x' : ℝ) ≤ 1 / 4 → 1 / 25 ≤ listStart_kernel l (fun k => γ / (5 * η ^ 2) *
        listStart_tent s η (4 - Anderson2D.Fourier.dispersion l k)) x x') := by
  have hu0 : 0 < u := by linarith only [hu]
  have hu1 : 1 ≤ u := by linarith only [hu]
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_d4
  have hY0 : 0 < Y := by linarith only [hY1]
  have hη0 : 0 < η := hη ▸ mul_pos hγ hY0
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs1
  have hl : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  obtain ⟨n1, hn1⟩ : ∃ n : ℤ, n = (x - x').1.valMinAbs := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ n : ℤ, n = (x - x').2.valMinAbs := ⟨_, rfl⟩
  have h1 : (n1 : ZMod l) = (x - x').1 := by rw [hn1, ZMod.coe_valMinAbs]
  have h2 : (n2 : ZMod l) = (x - x').2 := by rw [hn2, ZMod.coe_valMinAbs]
  obtain ⟨N, hN⟩ : ∃ N, N = max |(n1 : ℝ)| |(n2 : ℝ)| := ⟨_, rfl⟩
  have hdN : (torusDist x x' : ℝ) = N := by
    rw [hN, hn1, hn2, torusDist, listStart_cyclic, listStart_cyclic, Nat.cast_max,
      Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    rfl
  have hN0 : 0 ≤ N := hN ▸ le_trans (abs_nonneg _) (le_max_left _ _)
  have hn1N : |(n1 : ℝ)| ≤ N := hN ▸ le_max_left _ _
  have hn2N : |(n2 : ℝ)| ≤ N := hN ▸ le_max_right _ _
  rw [hdN] at hdist ⊢
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = γ / (5 * η ^ 2) := ⟨_, rfl⟩
  have hc00 : 0 < c0 := hc0 ▸ div_pos hγ (by positivity)
  have hcη : c0 * η = 1 / (5 * Y) := by
    rw [hc0, hη]
    have := hγ.ne'
    have := hY0.ne'
    field_simp
  obtain ⟨R, hR⟩ : ∃ R, R = Real.sqrt (s + 6 * η) := ⟨_, rfl⟩
  have hs6 : 0 < s + 6 * η := by linarith only [hs0, hη0]
  have hR0 : 0 < R := hR ▸ Real.sqrt_pos.2 hs6
  have hR2 : R ^ 2 = s + 6 * η := by rw [hR, Real.sq_sqrt hs6.le]
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hRh : R ≤ 9 / 5 * h := by
    rw [hR, Real.sqrt_le_left (by positivity)]
    have e : (9 / 5 * h) ^ 2 = 81 / 25 * h ^ 2 := by ring
    rw [e]
    linarith only [h600, hs2, hη0, hh2]
  have hR10 : R ≤ 1 / 10 := by
    rw [hR, Real.sqrt_le_left (by norm_num)]
    linarith only [h600, hs2, hη0, hh500, hh2]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = 2 * Real.pi / (l : ℝ) := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := hΔ ▸ div_pos (by positivity) hl
  have h31 : u ^ 3 ≤ u ^ 31 := pow_le_pow_right₀ hu1 (by norm_num)
  have h2u : 1000 * u ≤ u ^ 3 := by
    have h3 : 1000 ≤ u ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 600) hu 2
      exact le_trans (by norm_num) this
    refine (mul_le_mul_of_nonneg_right h3 hu0.le).trans (le_of_eq ?_)
    ring
  have hhl1 : 1000 * u ≤ h * l := h2u.trans (h31.trans hhl)
  have hhl0 : 0 < h * l := mul_pos h0 hl
  have hsh : Real.sqrt s ≤ 9 / 5 * h := by
    rw [Real.sqrt_le_left (by positivity)]
    have e : (9 / 5 * h) ^ 2 = 81 / 25 * h ^ 2 := by ring
    rw [e]
    linarith only [hs2, hh2]
  have hsh' : 7 / 10 * h ≤ Real.sqrt s := by
    refine Real.le_sqrt_of_sq_le ?_
    have e : (7 / 10 * h) ^ 2 = 49 / 100 * h ^ 2 := by ring
    rw [e]
    linarith only [hs1, hh2]
  have hΔh : Δ * (h * l) = 2 * Real.pi * h := by
    rw [hΔ]
    field_simp
  have hΔs : 10 * Δ ≤ Real.sqrt s := by
    refine le_trans ?_ hsh'
    refine le_of_mul_le_mul_right ?_ hhl0
    have h3 := mul_le_mul_of_nonneg_left (show (600000 : ℝ) ≤ h * l by
      linarith only [hhl1, hu]) (by positivity : 0 ≤ 7 / 10 * h)
    have h5 := mul_le_mul_of_nonneg_right hπ'.le h0.le
    have e : 10 * Δ * (h * l) = 10 * (Δ * (h * l)) := by ring
    rw [e, hΔh]
    linarith only [h3, h5, h0]
  have hΔD : 10 * Δ * Real.sqrt s ≤ η := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hhl0 (by positivity : 0 < 8 * u))
    have h3 : 10 * Δ * Real.sqrt s * (h * l * (8 * u)) ≤
        h ^ 2 * (912 * u) := by
      have e : 10 * Δ * Real.sqrt s * (h * l * (8 * u)) =
          80 * u * (Δ * (h * l)) * Real.sqrt s := by ring
      rw [e, hΔh]
      have h4 := mul_le_mul_of_nonneg_left hsh (by positivity : 0 ≤ 80 * u * (2 * Real.pi * h))
      have h5 := mul_le_mul_of_nonneg_right hπ'.le (by positivity : 0 ≤ h ^ 2 * u)
      have e1 : 80 * u * (2 * Real.pi * h) * (9 / 5 * h) = 288 * (Real.pi * (h ^ 2 * u)) := by
        ring
      have h6 : 0 ≤ h ^ 2 * u := by positivity
      have e2 : h ^ 2 * (912 * u) = 912 * (h ^ 2 * u) := by ring
      rw [e2]
      linarith only [h4, h5, e1, h6]
    have h6 : h ^ 2 * (912 * u) ≤ η * (h * l * (8 * u)) := by
      have h912 : 912 * u ≤ h * l := by linarith only [hhl1, hu0]
      have h7 := mul_le_mul hηlow h912 (by positivity : 0 ≤ 912 * u)
        (by positivity : 0 ≤ 8 * u * η)
      refine h7.trans (le_of_eq ?_)
      ring
    exact h3.trans h6
  obtain ⟨E0, hE0⟩ : ∃ E0, E0 = 10 * Δ * Real.sqrt s / (2 * η) +
      (|(n1 : ℝ)| + |(n2 : ℝ)|) * Δ := ⟨_, rfl⟩
  have hE00 : 0 ≤ E0 := by
    rw [hE0]
    positivity
  have hτ := listStart_tent_cont s η
  set F : ℝ → ℝ → ℝ := fun a b => c0 *
    (listStart_tent s η (4 - 2 * Real.cos a - 2 * Real.cos b) * Real.cos (n1 * a + n2 * b))
    with hF
  set G : ℝ → ℝ → ℝ := fun a b =>
    2 * listStart_tent s (3 * η) (4 - 2 * Real.cos a - 2 * Real.cos b) with hG
  have cq : Continuous fun p : ℝ × ℝ => 4 - 2 * Real.cos p.1 - 2 * Real.cos p.2 := by fun_prop
  have cF : Continuous (Function.uncurry F) :=
    continuous_const.mul ((hτ.comp cq).mul
      (by fun_prop : Continuous fun p : ℝ × ℝ => Real.cos (n1 * p.1 + n2 * p.2)))
  have cG : Continuous (Function.uncurry G) :=
    continuous_const.mul ((listStart_tent_cont s (3 * η)).comp cq)
  have hcell := listStart_riemann cF cG (l := l) (NeZero.pos l) (E := c0 * E0)
    (fun i j a ha b hb => by
      rw [← hΔ] at ha hb ⊢
      have hx : |Δ * i - a| ≤ Δ := by
        rw [abs_le]
        have e : Δ * ((i : ℝ) + 1) = Δ * i + Δ := by ring
        constructor <;> linarith only [ha.1, ha.2, e, hΔ0]
      have hy : |Δ * j - b| ≤ Δ := by
        rw [abs_le]
        have e : Δ * ((j : ℝ) + 1) = Δ * j + Δ := by ring
        constructor <;> linarith only [hb.1, hb.2, e, hΔ0]
      have h3 := listStart_cell hη0 (by linarith only [h600, hη0] : 12 * η ≤ s) hΔs hΔD n1 n2
        hx hy
      rw [← hE0] at h3
      simp only [hF, hG]
      rw [← mul_sub, abs_mul, abs_of_pos hc00, mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 hc00.le)
  have hmaj : ∫ a in (0 : ℝ)..(2 * Real.pi), ∫ b in (0 : ℝ)..(2 * Real.pi), G a b ≤
      2400 * η := by
    have h3 := (listStart_tent_fourier (s := s) (w := 3 * η) (R := R) (by positivity)
      (by linarith only [h600, hη0]) hR0 hR10 (by linarith only [hR2]) 0 0).1
    simp only [Int.cast_zero, zero_mul, add_zero, Real.cos_zero, mul_one, abs_zero, max_self,
      mul_zero, Real.sqrt_one, div_one] at h3
    simp only [hG, intervalIntegral.integral_const_mul]
    have h4 := (le_abs_self _).trans h3
    linarith only [h4]
  obtain ⟨V, hV⟩ : ∃ V, V = ∫ a in (0 : ℝ)..(2 * Real.pi), ∫ b in (0 : ℝ)..(2 * Real.pi),
      listStart_tent s η (4 - 2 * Real.cos a - 2 * Real.cos b) * Real.cos (n1 * a + n2 * b) :=
    ⟨_, rfl⟩
  have hFV : ∫ a in (0 : ℝ)..(2 * Real.pi), ∫ b in (0 : ℝ)..(2 * Real.pi), F a b = c0 * V := by
    simp only [hF, intervalIntegral.integral_const_mul, hV]
  have hentry := listStart_entry (fun q => c0 * listStart_tent s η q) x x' h1 h2
  rw [← hc0, hentry]
  obtain ⟨Sm, hSm⟩ : ∃ Sm : ℝ, Sm = (2 * Real.pi / l) ^ 2 * ∑ i ∈ Finset.range l,
    ∑ j ∈ Finset.range l, F (2 * Real.pi / l * i) (2 * Real.pi / l * j) := ⟨_, rfl⟩
  have eS : (2 * Real.pi / l) ^ 2 * ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l,
      c0 * listStart_tent s η (4 - 2 * Real.cos (2 * Real.pi / l * i) -
        2 * Real.cos (2 * Real.pi / l * j)) *
        Real.cos (n1 * (2 * Real.pi / l * i) + n2 * (2 * Real.pi / l * j)) = Sm := by
    rw [hSm]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    simp only [hF, mul_assoc]
  rw [eS]
  rw [hFV, ← hSm] at hcell
  have hIpi' : 1 / (395 / 10) ≤ ((2 * Real.pi) ^ 2)⁻¹ := by
    rw [one_div]
    refine inv_anti₀ (by positivity) ?_
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (by linarith only [hπ'] : 2 * Real.pi ≤ 6.2832) 2
    exact this.trans (by norm_num)
  have hIpi'' : ((2 * Real.pi) ^ 2)⁻¹ ≤ 1 / 39 := by
    rw [one_div]
    have h3 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    refine inv_anti₀ (by norm_num) ?_
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6.28)
      (by linarith only [h3] : (6.28 : ℝ) ≤ 2 * Real.pi) 2
    exact le_trans (by norm_num) this
  have hI0 : 0 ≤ ((2 * Real.pi) ^ 2)⁻¹ := by positivity
  have herr : |((2 * Real.pi) ^ 2)⁻¹ * Sm - ((2 * Real.pi) ^ 2)⁻¹ * (c0 * V)| ≤ 100 * E0 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hI0]
    have h3 : c0 * E0 * ∫ a in (0 : ℝ)..(2 * Real.pi), ∫ b in (0 : ℝ)..(2 * Real.pi), G a b ≤
        3840 * E0 := by
      refine (mul_le_mul_of_nonneg_left hmaj (mul_nonneg hc00.le hE00)).trans ?_
      have e : c0 * E0 * (2400 * η) = 2400 * (c0 * η) * E0 := by ring
      rw [e, hcη]
      refine mul_le_mul_of_nonneg_right ?_ hE00
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith only [hY1]
    refine (mul_le_mul hIpi'' (hcell.trans h3) (abs_nonneg _) (by norm_num)).trans ?_
    linarith only [hE00]
  have hmain : |((2 * Real.pi) ^ 2)⁻¹ * (c0 * V)| ≤ 17 / Real.sqrt (1 + Real.sqrt (s / 2) * N) := by
    have h3 := (listStart_tent_fourier (s := s) (w := η) (R := R) hη0
      (by linarith only [h600, hη0]) hR0 hR10 (by linarith only [hR2, hη0]) n1 n2).1
    rw [← hV, ← hN] at h3
    rw [abs_mul, abs_mul, abs_of_nonneg hI0, abs_of_pos hc00]
    have h4 := mul_le_mul hIpi'' (mul_le_mul_of_nonneg_left h3 hc00.le)
      (mul_nonneg hc00.le (abs_nonneg _)) (by norm_num)
    refine h4.trans ?_
    have e : 1 / 39 * (c0 * (400 * η / Real.sqrt (1 + Real.sqrt (s / 2) * N))) =
        (400 / 39 * (c0 * η)) / Real.sqrt (1 + Real.sqrt (s / 2) * N) := by ring
    rw [e, hcη]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h5 : 1 / (5 * Y) ≤ 8 / 5 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hY1]
    linarith only [h5]
  have herr2 : E0 ≤ (453 * u + 2 * (2 * Real.pi) * (h * N)) / (h * l) := by
    rw [le_div_iff₀ hhl0, hE0, add_mul]
    refine add_le_add ?_ ?_
    · have e : 10 * Δ * Real.sqrt s / (2 * η) * (h * l) =
          5 * (Δ * (h * l)) * Real.sqrt s / η := by ring
      rw [e, hΔh, div_le_iff₀ hη0]
      have h4 := mul_le_mul_of_nonneg_left hsh (by positivity : 0 ≤ 5 * (2 * Real.pi * h))
      have h5 := mul_le_mul_of_nonneg_right hπ'.le (sq_nonneg h)
      have h6 := mul_le_mul_of_nonneg_left hηlow (by norm_num : (0 : ℝ) ≤ 18 * 3.1416)
      have h7 : (0 : ℝ) ≤ u * η := mul_nonneg hu0.le hη0.le
      have e1 : 5 * (2 * Real.pi * h) * (9 / 5 * h) = 18 * (Real.pi * h ^ 2) := by ring
      have e2 : 18 * 3.1416 * (8 * u * η) = 452.3904 * (u * η) := by ring
      have e3 : 453 * u * η = 453 * (u * η) := by ring
      rw [e3]
      linarith only [h4, h5, h6, h7, e1, e2]
    · have e : (|(n1 : ℝ)| + |(n2 : ℝ)|) * Δ * (h * l) =
          (|(n1 : ℝ)| + |(n2 : ℝ)|) * (Δ * (h * l)) := by ring
      rw [e, hΔh]
      have h3 := mul_le_mul_of_nonneg_right (add_le_add hn1N hn2N)
        (by positivity : 0 ≤ 2 * Real.pi * h)
      have e1 : (N + N) * (2 * Real.pi * h) = 2 * (2 * Real.pi) * (h * N) := by ring
      linarith only [h3, e1]
  have hdiv : ∀ X : ℝ, 0 ≤ X → X * u / (h * l) ≤ X / u ^ 30 := by
    intro X hX
    rw [div_le_div_iff₀ hhl0 (by positivity)]
    have e : X * u * u ^ 30 = X * u ^ 31 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hhl hX
  constructor
  · have hNs : 0 ≤ h * N := mul_nonneg h0.le hN0
    have h3 : 100 * E0 ≤ 100 * (1000 + 30 * Cs) / u ^ 30 := by
      refine le_trans ?_ (hdiv _ (by positivity))
      rw [mul_assoc, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (herr2.trans
        (div_le_div_of_nonneg_right ?_ hhl0.le)) (by norm_num)
      have h4 := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2 * (2 * Real.pi))
      have h5 : 2 * (2 * Real.pi) ≤ 13 := by linarith only [hπ']
      have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ Cs * u + 1)
      have h7 : 0 ≤ Cs * u := mul_nonneg hCs.le hu0.le
      have e1 : (1000 + 30 * Cs) * u = 1000 * u + 30 * (Cs * u) := by ring
      have e2 : 13 * (Cs * u + 1) = 13 * (Cs * u) + 13 := by ring
      linarith only [h4, h6, h7, e1, e2, hu1]
    have hsq : 0 < Real.sqrt (1 + h * N) := Real.sqrt_pos.2 (by linarith only [hNs])
    have h4 : 100 * E0 ≤ 1 / Real.sqrt (1 + h * N) := by
      refine h3.trans ?_
      rw [div_le_div_iff₀ (by positivity) hsq, one_mul]
      have h5 : Real.sqrt (1 + h * N) ≤ (Cs + 2) * u := by
        rw [Real.sqrt_le_left (by positivity)]
        have e1 : (Cs + 2) * u = Cs * u + 2 * u := by ring
        have h8 : 0 ≤ Cs * u := mul_nonneg hCs.le hu0.le
        have h6 : 1 ≤ (Cs + 2) * u := by linarith only [e1, h8, hu1]
        have h7 : 1 + h * N ≤ (Cs + 2) * u := by linarith only [e1, hdist, hu1]
        exact h7.trans (le_self_pow₀ h6 two_ne_zero)
      refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_
      have e : 100 * (1000 + 30 * Cs) * ((Cs + 2) * u) =
          100 * (1000 + 30 * Cs) * (Cs + 2) * u := by ring
      rw [e]
      refine (mul_le_mul_of_nonneg_right huC hu0.le).trans ?_
      rw [← sq]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    have h8 : 17 / Real.sqrt (1 + Real.sqrt (s / 2) * N) ≤ 25 / Real.sqrt (1 + h * N) := by
      have h9 : h / 2 ≤ Real.sqrt (s / 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        have e1 : (h / 2) ^ 2 = h ^ 2 / 4 := by ring
        rw [e1]
        linarith only [hs1, hh2]
      have h10 : 0 < 1 + Real.sqrt (s / 2) * N := by positivity
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 h10) hsq]
      have h11 : 17 * Real.sqrt (1 + h * N) ≤ 25 * Real.sqrt (1 + Real.sqrt (s / 2) * N) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hNs]), Real.sq_sqrt h10.le]
        have h12 := mul_le_mul_of_nonneg_right h9 hN0
        have e1 : h / 2 * N = h * N / 2 := by ring
        linarith only [h12, e1, hNs]
      exact h11
    have h13 := abs_sub_abs_le_abs_sub (((2 * Real.pi) ^ 2)⁻¹ * Sm)
      (((2 * Real.pi) ^ 2)⁻¹ * (c0 * V))
    have e : (26 : ℝ) / Real.sqrt (1 + h * N) =
        25 / Real.sqrt (1 + h * N) + 1 / Real.sqrt (1 + h * N) := by ring
    rw [e]
    linarith only [h13, herr.trans h4, hmain.trans h8]
  · intro hnear
    have hn : ∀ n : ℝ, |n| ≤ N → |n| * R ≤ 1 / 2 := by
      intro n hn
      refine (mul_le_mul hn hRh hR0.le hN0).trans ?_
      have e1 : N * (9 / 5 * h) = 9 / 5 * (h * N) := by ring
      linarith only [e1, hnear]
    have h3 := (listStart_tent_fourier (s := s) (w := η) (R := R) hη0
      (by linarith only [h600, hη0]) hR0 hR10 (by linarith only [hR2, hη0]) n1 n2).2
      (hn _ hn1N) (hn _ hn2N)
    rw [← hV] at h3
    have h4 : 44 / 1000 ≤ ((2 * Real.pi) ^ 2)⁻¹ * (c0 * V) := by
      have h5 := mul_le_mul_of_nonneg_left h3 hc00.le
      have e : c0 * (22 / 5 * η) = 22 / 5 * (c0 * η) := by ring
      rw [e, hcη] at h5
      have h6 : 2 / 5 ≤ 1 / (5 * Y) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith only [hY2]
      have h7 : 44 / 25 ≤ c0 * V := by linarith only [h5, h6]
      refine le_trans ?_ (mul_le_mul hIpi' h7 (by norm_num) hI0)
      norm_num
    have h8 : 100 * E0 ≤ 4 / 1000 := by
      have h9 : E0 ≤ 457 * u / (h * l) := by
        refine herr2.trans (div_le_div_of_nonneg_right ?_ hhl0.le)
        have h10 := mul_le_mul_of_nonneg_left hnear (by positivity : 0 ≤ 2 * (2 * Real.pi))
        linarith only [h10, hπ', hu1]
      have h11 := h9.trans (hdiv 457 (by norm_num))
      have h12 : (457 : ℝ) / u ^ 30 ≤ 4 / 100000 := by
        rw [div_le_iff₀ (by positivity)]
        have h13 : u ^ 3 ≤ u ^ 30 := pow_le_pow_right₀ hu1 (by norm_num)
        have h14 : (600 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu 3
        have h15 : (600 : ℝ) ^ 3 = 216000000 := by norm_num
        linarith only [h13, h14, h15]
      linarith only [h11, h12]
    have h16 := (abs_le.1 herr).1
    linarith only [h16, h4, h8]

/-- The lists of (17.3) [eq:W3] at the mesh `h`: real probability columns with support in disks of
scaled radius at most `1/8` and centers separated by at least `c|i − j| − C` in the list order, in a
common chart of diameter `Cu`. -/
def PrimaryList {l : ℕ} [NeZero l] {kk : ℕ} (h u c C : ℝ)
    (S₀ : Matrix (Site l) (Fin kk) ℝ) : Prop :=
  (∀ x j, 0 ≤ S₀ x j) ∧ (∀ j, ∑ x, S₀ x j = 1) ∧
  ∃ z : Fin kk → Site l, (∀ x j, S₀ x j ≠ 0 → h * (torusDist x (z j) : ℝ) ≤ 1 / 8) ∧
    ∀ i j : Fin kk, c * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| - C ≤ h * (torusDist (z i) (z j) : ℝ) ∧
      h * (torusDist (z i) (z j) : ℝ) ≤ C * u

/-! ### Counting eigenvalues -/

/-- The row sum of `(1 + |i − j|)^{−1}` over a list of length `kk`. -/
private theorem listStart_rowSum {kk : ℕ} (i : Fin kk) :
    (∀ j : Fin kk, 1 + |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ≠ 0) ∧
      ∑ j : Fin kk, (1 + |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)⁻¹ ≤ 1 + 2 * Real.log kk := by
  refine ⟨fun j => (by positivity : (0 : ℝ) < 1 + |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|).ne', ?_⟩
  have hi : (i : ℕ) < kk := i.isLt
  have hh : (harmonic kk : ℝ) = ∑ m ∈ Finset.range kk, (1 + (m : ℝ))⁻¹ := by
    simp [harmonic, add_comm]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (1 + |((i : ℕ) : ℝ) - (j : ℝ)|)⁻¹),
    ← Finset.sum_range_add_sum_Ico _ (by omega : (i : ℕ) + 1 ≤ kk)]
  have h1 : ∑ j ∈ Finset.range ((i : ℕ) + 1), (1 + |((i : ℕ) : ℝ) - (j : ℝ)|)⁻¹ ≤
      (harmonic kk : ℝ) := by
    have e : ∑ j ∈ Finset.range ((i : ℕ) + 1), (1 + |((i : ℕ) : ℝ) - (j : ℝ)|)⁻¹ =
        ∑ m ∈ Finset.range ((i : ℕ) + 1), (1 + (m : ℝ))⁻¹ := by
      rw [← Finset.sum_range_reflect (fun m : ℕ => (1 + (m : ℝ))⁻¹) ((i : ℕ) + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ (i : ℕ) := by
        have := Finset.mem_range.1 hj
        omega
      have e1 : (i : ℕ) + 1 - 1 - j = (i : ℕ) - j := by omega
      rw [e1, Nat.cast_sub hj', abs_of_nonneg]
      exact sub_nonneg.2 (by exact_mod_cast hj')
    rw [e, hh]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
      fun m _ _ => by positivity
  have h2 : ∑ j ∈ Finset.Ico ((i : ℕ) + 1) kk, (1 + |((i : ℕ) : ℝ) - (j : ℝ)|)⁻¹ ≤
      (harmonic kk : ℝ) - 1 := by
    have e : (harmonic kk : ℝ) - 1 = ∑ m ∈ Finset.range (kk - 1), (1 + ((m : ℝ) + 1))⁻¹ := by
      obtain ⟨n, rfl⟩ : ∃ n, kk = n + 1 := ⟨kk - 1, by omega⟩
      rw [hh, Finset.sum_range_succ']
      simp
    rw [e, Finset.sum_Ico_eq_sum_range]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : kk - ((i : ℕ) + 1) ≤ kk - 1))
        fun m _ _ => by positivity)
    have e1 : ((i : ℕ) : ℝ) - (((i : ℕ) + 1 + m : ℕ) : ℝ) = -((m : ℝ) + 1) := by
      push_cast
      ring
    rw [e1, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
  have h3 := harmonic_le_one_add_log kk
  linarith only [h1, h2, h3]

/-- The sum of the squared eigenvalues of a real symmetric matrix is the sum of its squared
entries. -/
private theorem listStart_frobenius {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) : ∑ i, hA.eigenvalues i ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  have h1 : (A * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
    rw [trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : A j i = A i j := by
      have := hA.apply i j
      simpa using this
    rw [e, sq]
  have h2 : (A * A).trace = ∑ i, hA.eigenvalues i ^ 2 := by
    have h3 : A = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
        (diagonal hA.eigenvalues) := by
      conv_lhs => rw [hA.spectral_theorem]
      rfl
    conv_lhs => rw [h3, ← map_mul, diagonal_mul_diagonal]
    rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
      trace_diagonal]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [← h2, h1]

/-- The eigenvalue count behind (17.3) [eq:W3] by Cauchy–Schwarz: a positive semidefinite matrix of
size `k` with trace at least `ck` and entries at most `C(1 + |i − j|)^{−1/2}` has at least
`c²k/(12C² log(2 + k))` eigenvalues above `c/2`. -/
theorem listStart_count {kk : ℕ} {A : Matrix (Fin kk) (Fin kk) ℝ} (hA : A.PosSemidef) {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C) (htr : c * kk ≤ A.trace)
    (hent : ∀ i j, |A i j| ≤ C * (1 + |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) ^ (-(1 / 2 : ℝ))) :
    c ^ 2 / (12 * C ^ 2) * (kk / Real.log (2 + kk)) ≤
      (Fintype.card {k // c / 2 ≤ hA.isHermitian.eigenvalues k} : ℝ) := by
  rcases Nat.eq_zero_or_pos kk with hk | hk
  · subst hk
    simp
  have hk1 : (1 : ℝ) ≤ kk := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < kk := by linarith only [hk1]
  set ev := hA.isHermitian.eigenvalues with hev
  set S := Finset.univ.filter fun i => c / 2 ≤ ev i with hS
  have hcard : Fintype.card {k // c / 2 ≤ ev k} = S.card := Fintype.card_subtype _
  rw [hcard]
  have htr' : A.trace = ∑ i, ev i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    simp [hev]
  have hsplit : ∑ i, ev i = (∑ i ∈ S, ev i) +
      ∑ i ∈ Finset.univ.filter (fun i => ¬ c / 2 ≤ ev i), ev i :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hlow : ∑ i ∈ Finset.univ.filter (fun i => ¬ c / 2 ≤ ev i), ev i ≤ c / 2 * kk := by
    refine (Finset.sum_le_card_nsmul _ _ (c / 2) fun i hi => ?_).trans ?_
    · exact (not_le.1 (Finset.mem_filter.1 hi).2).le
    · rw [nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
  have hhigh : c / 2 * kk ≤ ∑ i ∈ S, ev i := by
    rw [htr', hsplit] at htr
    linarith only [htr, hlow]
  have hCS : (∑ i ∈ S, ev i) ^ 2 ≤ S.card * ∑ i ∈ S, ev i ^ 2 := sq_sum_le_card_mul_sum_sq
  have hsq : ∑ i ∈ S, ev i ^ 2 ≤ C ^ 2 * (kk * (1 + 2 * Real.log kk)) := by
    refine (Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _).trans ?_
    rw [hev, listStart_frobenius]
    have h1 : ∀ i : Fin kk, ∑ j, A i j ^ 2 ≤ C ^ 2 * (1 + 2 * Real.log kk) := by
      intro i
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (listStart_rowSum i).2 (sq_nonneg C))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (hent i j) 2
      rw [sq_abs, mul_pow] at h2
      refine h2.trans_eq ?_
      have h3 : (0 : ℝ) ≤ 1 + |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by positivity
      rw [← Real.rpow_natCast (_ ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul h3]
      norm_num [Real.rpow_neg_one]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hlog1 : 1 ≤ Real.log (2 + kk) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    have h3 : (2.7182818286 : ℝ) ≤ 3 := by norm_num
    linarith only [this, h3, hk1]
  have hlog2 : Real.log kk ≤ Real.log (2 + kk) :=
    Real.log_le_log hk0 (by linarith only)
  have hfin : (c / 2 * kk) ^ 2 ≤ S.card * (C ^ 2 * (kk * (3 * Real.log (2 + kk)))) := by
    refine (pow_le_pow_left₀ (by positivity) hhigh 2).trans (hCS.trans ?_)
    refine mul_le_mul_of_nonneg_left (hsq.trans ?_) (Nat.cast_nonneg _)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hk0.le) (sq_nonneg C)
    linarith only [hlog1, hlog2]
  have hlog0 : 0 < Real.log (2 + kk) := by linarith only [hlog1]
  have e : c ^ 2 / (12 * C ^ 2) * (kk / Real.log (2 + kk)) =
      c ^ 2 * kk / (12 * C ^ 2 * Real.log (2 + kk)) := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hk0
  have e1 : c ^ 2 * kk * kk = 4 * (c / 2 * kk) ^ 2 := by ring
  have e2 : (S.card : ℝ) * (12 * C ^ 2 * Real.log (2 + kk)) * kk =
      4 * (S.card * (C ^ 2 * (kk * (3 * Real.log (2 + kk))))) := by ring
  rw [e1, e2]
  linarith only [hfin]

/-- The quadratic form of a real symmetric matrix in the coordinates of its eigenbasis. -/
private theorem listStart_diagonalize {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) : ∃ U : Matrix n n ℝ, (∀ x : n → ℝ,
      x ⬝ᵥ (A *ᵥ x) = ∑ i, hA.eigenvalues i * (Uᵀ *ᵥ x) i ^ 2) ∧
      ∀ x : n → ℝ, x ⬝ᵥ x = ∑ i, (Uᵀ *ᵥ x) i ^ 2 := by
  obtain ⟨U, hU⟩ : ∃ U : Matrix n n ℝ, U = (hA.eigenvectorUnitary : Matrix n n ℝ) := ⟨_, rfl⟩
  have hstar : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hUU : U * Uᵀ = 1 := by
    rw [← hstar, hU]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hAU : A = U * diagonal hA.eigenvalues * Uᵀ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← hU, hstar]
    rfl
  have key : ∀ (D : Matrix n n ℝ) (x : n → ℝ),
      x ⬝ᵥ ((U * D * Uᵀ) *ᵥ x) = (Uᵀ *ᵥ x) ⬝ᵥ (D *ᵥ (Uᵀ *ᵥ x)) := by
    intro D x
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  refine ⟨U, fun x => ?_, fun x => ?_⟩
  · conv_lhs => rw [hAU, key]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]
    ring
  · have h1 : x ⬝ᵥ x = x ⬝ᵥ ((U * 1 * Uᵀ) *ᵥ x) := by
      rw [mul_one, hUU, one_mulVec]
    rw [h1, key, one_mulVec]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm

/-- The number of eigenvalues above a level is monotone for the order of quadratic forms. -/
private theorem listStart_minmax {kk : ℕ} {A B : Matrix (Fin kk) (Fin kk) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hle : ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x))
    (t : ℝ) : Fintype.card {k // t ≤ hA.eigenvalues k} ≤
      Fintype.card {k // t ≤ hB.eigenvalues k} := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨U, hU1, hU2⟩ := listStart_diagonalize hA
  obtain ⟨V, hV1, hV2⟩ := listStart_diagonalize hB
  let f : (Fin kk → ℝ) →ₗ[ℝ] ({k // ¬ t ≤ hA.eigenvalues k} → ℝ) ×
      ({k // t ≤ hB.eigenvalues k} → ℝ) :=
    (LinearMap.pi fun i => (LinearMap.proj i.val).comp Uᵀ.mulVecLin).prod
      (LinearMap.pi fun i => (LinearMap.proj i.val).comp Vᵀ.mulVecLin)
  have hker : LinearMap.ker f ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_subtype_compl]
    have := Fintype.card_subtype_le fun k => t ≤ hA.eigenvalues k
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hker
  rw [LinearMap.mem_ker] at hx
  have h1 : ∀ i, ¬ t ≤ hA.eigenvalues i → (Uᵀ *ᵥ x) i = 0 := fun i hi =>
    congrFun (congrArg Prod.fst hx) ⟨i, hi⟩
  have h2 : ∀ i, t ≤ hB.eigenvalues i → (Vᵀ *ᵥ x) i = 0 := fun i hi =>
    congrFun (congrArg Prod.snd hx) ⟨i, hi⟩
  have hxx : 0 < x ⬝ᵥ x :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      fun h => hx0 (dotProduct_self_eq_zero.1 h.symm)
  have hlow : t * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
    rw [hU1, hU2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : t ≤ hA.eigenvalues i
    · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    · rw [h1 i hi]
      simp
  have hup : x ⬝ᵥ (B *ᵥ x) < t * (x ⬝ᵥ x) := by
    rw [hV1, hV2, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ => ?_) ?_
    · by_cases hi : t ≤ hB.eigenvalues i
      · rw [h2 i hi]
        simp
      · exact mul_le_mul_of_nonneg_right (not_le.1 hi).le (sq_nonneg _)
    · have h3 : ∃ i, (Vᵀ *ᵥ x) i ≠ 0 := by
        by_contra h
        have h4 : ∀ i, (Vᵀ *ᵥ x) i = 0 := fun i => not_not.1 fun hi => h ⟨i, hi⟩
        rw [hV2] at hxx
        simp [h4] at hxx
      obtain ⟨i, hi⟩ := h3
      refine ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_right (not_le.1 fun h => hi (h2 i h)) ?_⟩
      positivity
  exact absurd (hlow.trans (hle x)) (not_le.2 hup)

/-! ### The shell below `Im G` -/

/-- The quadratic form of `Sᵀ T S`. -/
private theorem listStart_congrForm {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n k ℝ)
    (T : Matrix n n ℝ) (x : k → ℝ) :
    x ⬝ᵥ ((Sᵀ * T * S) *ᵥ x) = (S *ᵥ x) ⬝ᵥ (T *ᵥ (S *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- The list bounds for a matrix whose entries decay like the inverse square root of the scaled
distance and are bounded below within a support. -/
private theorem listStart_listBounds {l : ℕ} [NeZero l] {kk : ℕ} {h u cs Cs : ℝ}
    (hcs : 0 < cs) (hCs : 0 < Cs) (h0 : 0 < h) {S₀ : Matrix (Site l) (Fin kk) ℝ}
    (hL : PrimaryList h u cs Cs S₀) {T : Matrix (Site l) (Site l) ℝ}
    (hT : ∀ x x' : Site l, h * (torusDist x x' : ℝ) ≤ Cs * u + 1 →
      |T x x'| ≤ 26 / Real.sqrt (1 + h * (torusDist x x' : ℝ)) ∧
        (h * (torusDist x x' : ℝ) ≤ 1 / 4 → 1 / 25 ≤ T x x')) :
    (∀ j, 1 / 25 ≤ (S₀ᵀ * T * S₀) j j) ∧
    ∀ i j, |(S₀ᵀ * T * S₀) i j| ≤
      26 / Real.sqrt (min (min 1 (cs / 2)) (1 / (1 + 2 * (Cs + 1 / 4) / cs))) *
        (1 + |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hS0, hS1, z, hz, hsep⟩ := hL
  have hentry : ∀ i j, (S₀ᵀ * T * S₀) i j = ∑ x, ∑ x', S₀ x i * S₀ x' j * T x x' := by
    intro i j
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring
  have htot : ∀ i j : Fin kk, ∑ x, ∑ x', S₀ x i * S₀ x' j = 1 := by
    intro i j
    rw [← Finset.sum_mul_sum, hS1, hS1, mul_one]
  have htri : ∀ a b c e : Site l, (torusDist a e : ℝ) ≤
      torusDist a b + torusDist b c + torusDist c e := by
    intro a b c e
    have h1 := listStart_triangle a b e
    have h2 := listStart_triangle b c e
    exact_mod_cast (show torusDist a e ≤ torusDist a b + torusDist b c + torusDist c e by omega)
  have hpair : ∀ (i j : Fin kk) (x x' : Site l), S₀ x i ≠ 0 → S₀ x' j ≠ 0 →
      h * (torusDist x x' : ℝ) ≤ h * (torusDist (z i) (z j) : ℝ) + 1 / 4 ∧
      h * (torusDist (z i) (z j) : ℝ) ≤ h * (torusDist x x' : ℝ) + 1 / 4 := by
    intro i j x x' hx hx'
    have h1 := hz x i hx
    have h2 := hz x' j hx'
    have h3 := mul_le_mul_of_nonneg_left (htri x (z i) (z j) x') h0.le
    have h4 := mul_le_mul_of_nonneg_left (htri (z i) x x' (z j)) h0.le
    rw [listStart_symm (z j) x'] at h3
    rw [listStart_symm (z i) x] at h4
    rw [mul_add, mul_add] at h3 h4
    exact ⟨by linarith only [h1, h2, h3], by linarith only [h1, h2, h4]⟩
  have hbase : ∀ (i j : Fin kk) (x x' : Site l), S₀ x i ≠ 0 → S₀ x' j ≠ 0 →
      h * (torusDist x x' : ℝ) ≤ Cs * u + 1 := by
    intro i j x x' hx hx'
    linarith only [(hpair i j x x' hx hx').1, (hsep i j).2]
  constructor
  · intro j
    rw [hentry]
    have h1 : ∑ x, ∑ x', S₀ x j * S₀ x' j * (1 / 25) = 1 / 25 := by
      simp only [← Finset.sum_mul]
      rw [htot, one_mul]
    rw [← h1]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => ?_
    by_cases hx : S₀ x j = 0
    · simp [hx]
    by_cases hx' : S₀ x' j = 0
    · simp [hx']
    refine mul_le_mul_of_nonneg_left ((hT x x' (hbase j j x x' hx hx')).2 ?_)
      (mul_nonneg (hS0 x j) (hS0 x' j))
    have h2 := (hpair j j x x' hx hx').1
    have h3 : torusDist (z j) (z j) = 0 := by simp [torusDist, listStart_cyclic]
    rw [h3, Nat.cast_zero, mul_zero, zero_add] at h2
    exact h2
  · intro i j
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := ⟨_, rfl⟩
    rw [← hn]
    have hn0 : 0 ≤ n := hn ▸ abs_nonneg _
    obtain ⟨R, hR⟩ : ∃ R, R = 2 * (Cs + 1 / 4) / cs := ⟨_, rfl⟩
    rw [← hR]
    have hR0 : 0 < R := hR ▸ div_pos (by linarith only [hCs]) hcs
    obtain ⟨a, ha⟩ : ∃ a, a = min (min 1 (cs / 2)) (1 / (1 + R)) := ⟨_, rfl⟩
    rw [← ha]
    have ha0 : 0 < a := ha ▸ lt_min (lt_min one_pos (by positivity)) (by positivity)
    have ha1 : a ≤ 1 := ha ▸ (min_le_left _ _).trans (min_le_left _ _)
    have ha2 : a ≤ cs / 2 := ha ▸ (min_le_left _ _).trans (min_le_right _ _)
    have ha3 : a ≤ 1 / (1 + R) := ha ▸ min_le_right _ _
    have h1n : (0 : ℝ) < 1 + n := by linarith only [hn0]
    have hbound : ∀ x x' : Site l, S₀ x i ≠ 0 → S₀ x' j ≠ 0 →
        |T x x'| ≤ 26 / Real.sqrt a * (1 + n) ^ (-(1 / 2 : ℝ)) := by
      intro x x' hx hx'
      refine (hT x x' (hbase i j x x' hx hx')).1.trans ?_
      have e : 26 / Real.sqrt a * (1 + n) ^ (-(1 / 2 : ℝ)) = 26 / Real.sqrt (a * (1 + n)) := by
        rw [Real.rpow_neg h1n.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul ha0.le, ← div_eq_mul_inv,
          div_div]
      rw [e]
      refine div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (mul_pos ha0 h1n))
        (Real.sqrt_le_sqrt ?_)
      have hd0 : 0 ≤ h * (torusDist x x' : ℝ) := mul_nonneg h0.le (Nat.cast_nonneg _)
      rcases le_or_gt n R with hc | hc
      · have h2 := mul_le_mul ha3 (by linarith only [hc] : 1 + n ≤ 1 + R) h1n.le
          (by positivity : (0 : ℝ) ≤ 1 / (1 + R))
        have h3 : 1 / (1 + R) * (1 + R) = 1 :=
          one_div_mul_cancel (by linarith only [hR0] : (0 : ℝ) < 1 + R).ne'
        linarith only [h2, h3, hd0]
      · have h2 : cs * R = 2 * (Cs + 1 / 4) := by
          rw [hR]
          field_simp
        have h3 := mul_lt_mul_of_pos_left hc hcs
        have h4 := mul_le_mul_of_nonneg_right ha2 hn0
        have h5 := (hsep i j).1
        rw [← hn] at h5
        have h6 := (hpair i j x x' hx hx').2
        linarith only [h2, h3, h4, h5, h6, ha1]
    rw [hentry]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ x, ∑ x', S₀ x i * S₀ x' j * (26 / Real.sqrt a * (1 + n) ^ (-(1 / 2 : ℝ))) =
        26 / Real.sqrt a * (1 + n) ^ (-(1 / 2 : ℝ)) := by
      simp only [← Finset.sum_mul]
      rw [htot, one_mul]
    rw [← h1]
    refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x' _ => ?_)
    by_cases hx : S₀ x i = 0
    · simp [hx]
    by_cases hx' : S₀ x' j = 0
    · simp [hx']
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hS0 x i) (hS0 x' j))]
    exact mul_le_mul_of_nonneg_left (hbound x x' hx hx') (mul_nonneg (hS0 x i) (hS0 x' j))

/-- The shell `|e − α| ≤ 2η` of the free spectrum below (17.3) [eq:W3] at time zero: a positive
symmetric matrix below `Im G` whose restriction to a list has diagonal at least `c` and entries at
most `C(1 + |i − j|)^{−1/2}`. The constant `c` does not depend on the separation. -/
theorem listStart_shell (B B₀ : ℝ) (hB : 0 < B) (hB₀ : 40 < B₀) : ∃ d₀ c : ℝ, 0 < d₀ ∧ 0 < c ∧
    ∀ cs Cs : ℝ, 0 < cs → 0 < Cs → ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop,
    ∀ M T d : ℝ, EdgeParams B d₀ u M T d → ∀ (l : ℕ) [NeZero l], Even l →
    u ^ 63 ≤ edgeVar M T * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∀ m : ℂ, FreeRoot l (4 - d) (edgeVar M T) m →
    ∃ T₀ : Matrix (Site l) (Site l) ℝ, T₀.PosSemidef ∧
      LoewnerLe T₀ ((clData (l := l) (4 - d) u (edgeVar M T) m.im (0, 0) (fun _ => m)).G.map
        Complex.im) ∧
      ∀ (kk : ℕ) (S₀ : Matrix (Site l) (Fin kk) ℝ), PrimaryList (Real.sqrt (u / M)) u cs Cs S₀ →
        (∀ j, c ≤ (S₀ᵀ * T₀ * S₀) j j) ∧
        ∀ i j, |(S₀ᵀ * T₀ * S₀) i j| ≤
          C * (1 + |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨d₀, hd₀, hp⟩ := listStart_params B B₀ hB hB₀
  refine ⟨d₀, 1 / 25, hd₀, by norm_num, fun cs Cs hcs hCs => ?_⟩
  refine ⟨26 / Real.sqrt (min (min 1 (cs / 2)) (1 / (1 + 2 * (Cs + 1 / 4) / cs))), ?_, ?_⟩
  · refine div_pos (by norm_num) (Real.sqrt_pos.2 (lt_min (lt_min one_pos (by positivity)) ?_))
    positivity
  filter_upwards [hp, eventually_ge_atTop (600 : ℝ),
    eventually_ge_atTop (100 * (1000 + 30 * Cs) * (Cs + 2))]
    with u hu h600u hCu M T d hP l _ heven hlow hup m hm
  obtain ⟨hγ, h18, h12, h, s, η, hh, hs, hη, h0, hs1, hs2, h600, hηlow, hh500, hhl⟩ :=
    hu M T d hP l heven hlow hup m hm
  have hη0 : 0 < η := hη ▸ mul_pos hγ (by linarith only [h18])
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Matrix (Site l) (Site l) ℝ,
      T₀ = listStart_kernel l (fun k => edgeVar M T / (5 * η ^ 2) *
        listStart_tent s η (4 - Anderson2D.Fourier.dispersion l k)) := ⟨_, rfl⟩
  refine ⟨T₀, ?_, ?_, fun kk S₀ hL => ?_⟩
  · rw [hT₀]
    exact listStart_kernel_pos fun k =>
      mul_nonneg (div_nonneg hγ.le (by positivity)) (listStart_tent_nonneg _ _ _)
  · rw [hT₀, listStart_greenIm hγ (by linarith only [h18] : 0 < m.im)]
    refine listStart_kernel_le fun k => ?_
    have e : 4 - Anderson2D.Fourier.dispersion l k - s =
        -(Anderson2D.Fourier.dispersion l k - (freeZ (edgeVar M T) (4 - d) m).re) := by
      rw [hs]
      ring
    rw [← hη]
    have hden : 0 < (Anderson2D.Fourier.dispersion l k -
        (freeZ (edgeVar M T) (4 - d) m).re) ^ 2 + η ^ 2 := by positivity
    rcases le_or_gt |4 - Anderson2D.Fourier.dispersion l k - s| (2 * η) with hc | hc
    · refine (mul_le_of_le_one_right (div_nonneg hγ.le (by positivity))
        (listStart_tent_le hη0 _ _)).trans ?_
      refine div_le_div_of_nonneg_left hγ.le hden ?_
      rw [e, abs_neg] at hc
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hc 2
      rw [sq_abs] at h2
      linarith only [h2]
    · rw [listStart_tent_zero hη0 hc.le, mul_zero]
      exact div_nonneg hγ.le hden.le
  · rw [← hh] at hL
    exact listStart_listBounds hcs hCs h0 hL fun x x' hdist => by
      rw [hT₀]
      exact listStart_shellEntry h600u hCu hCs hγ h18 h12 hη h0 hs1 hs2 h600 hηlow hh500 hhl
        x x' hdist

/-! ### The Gram of a list and its eigenspace -/

/-- (17.3) [eq:W3] at time zero: the Gram `S₀ᵗ(Im G)S₀` of a list has at least `c'k/log(2 + k)`
eigenvalues above `c'`. -/
theorem listStart_gram (B B₀ : ℝ) (hB : 0 < B) (hB₀ : 40 < B₀) : ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ cs Cs : ℝ, 0 < cs → 0 < Cs → ∃ c : ℝ, 0 < c ∧ ∀ᶠ u : ℝ in atTop,
    ∀ M T d : ℝ, EdgeParams B d₀ u M T d → ∀ (l : ℕ) [NeZero l], Even l →
    u ^ 63 ≤ edgeVar M T * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∀ m : ℂ, FreeRoot l (4 - d) (edgeVar M T) m →
    ∀ (kk : ℕ) (S₀ : Matrix (Site l) (Fin kk) ℝ), PrimaryList (Real.sqrt (u / M)) u cs Cs S₀ →
    ∀ hA : (srcGram (clData (l := l) (4 - d) u (edgeVar M T) m.im (0, 0) (fun _ => m))
        S₀).IsHermitian,
      c * (kk / Real.log (2 + kk)) ≤ (Fintype.card {k // c ≤ hA.eigenvalues k} : ℝ) := by
  obtain ⟨d₀, c₀, hd₀, hc₀, hsh⟩ := listStart_shell B B₀ hB hB₀
  refine ⟨d₀, hd₀, fun cs Cs hcs hCs => ?_⟩
  obtain ⟨C, hC, hev⟩ := hsh cs Cs hcs hCs
  refine ⟨min (c₀ / 2) (c₀ ^ 2 / (12 * C ^ 2)), lt_min (by positivity) (by positivity), ?_⟩
  filter_upwards [hev] with u hu M T d hP l _ heven hlow hup m hm kk S₀ hL hA
  obtain ⟨T₀, hT, hle, hlist⟩ := hu M T d hP l heven hlow hup m hm
  obtain ⟨hdiag, hent⟩ := hlist kk S₀ hL
  have hApsd : (S₀ᵀ * T₀ * S₀).PosSemidef := by
    have h := hT.conjTranspose_mul_mul_same S₀
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have htr : c₀ * kk ≤ (S₀ᵀ * T₀ * S₀).trace := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hdiag j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hcount := listStart_count hApsd hc₀ hC htr hent
  have hmm := listStart_minmax hApsd.isHermitian hA (fun x => by
    rw [srcGram, listStart_congrForm, listStart_congrForm]
    exact hle (S₀ *ᵥ x)) (c₀ / 2)
  have hlog : 0 ≤ (kk : ℝ) / Real.log (2 + kk) := by
    refine div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
    have : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
    linarith only [this]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hlog).trans
    (hcount.trans (Nat.cast_le.2 (hmm.trans ?_)))
  exact Fintype.card_subtype_mono _ _ fun k hk => (min_le_left _ _).trans hk

/-- The spectral projection of a symmetric matrix above a level `c > 0` and the normalization of
its range. -/
private theorem listStart_normalize {kk : ℕ} {A : Matrix (Fin kk) (Fin kk) ℝ} (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 < c) : ∃ P B : Matrix (Fin kk) (Fin kk) ℝ, IsOrthProj P ∧ Bᵀ = B ∧
      B * P = B ∧ B * A * B = P ∧ (∀ v : Fin kk → ℝ, ∑ j, (B *ᵥ v) j ^ 2 ≤ c⁻¹ * ∑ j, v j ^ 2) ∧
      P.rank = Fintype.card {k // c ≤ hA.eigenvalues k} := by
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin kk) (Fin kk) ℝ,
    U = (hA.eigenvectorUnitary : Matrix (Fin kk) (Fin kk) ℝ) := ⟨_, rfl⟩
  have hstar : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hUU : U * Uᵀ = 1 := by
    rw [← hstar, hU]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUU' : Uᵀ * U = 1 := by
    rw [← hstar, hU]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAU : A = U * diagonal hA.eigenvalues * Uᵀ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← hU, hstar]
    rfl
  have hmul : ∀ a b : Fin kk → ℝ,
      (U * diagonal a * Uᵀ) * (U * diagonal b * Uᵀ) = U * diagonal (fun i => a i * b i) * Uᵀ := by
    intro a b
    rw [← diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hUU', Matrix.one_mul]
  have hsymm : ∀ a : Fin kk → ℝ, (U * diagonal a * Uᵀ)ᵀ = U * diagonal a * Uᵀ := by
    intro a
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  obtain ⟨ev, hev⟩ : ∃ ev : Fin kk → ℝ, ev = hA.eigenvalues := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin kk → ℝ, p = fun i => if c ≤ ev i then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin kk → ℝ,
    b = fun i => if c ≤ ev i then (Real.sqrt (ev i))⁻¹ else 0 := ⟨_, rfl⟩
  have hpp : (fun i => p i * p i) = p := by
    funext i
    simp only [hp]
    split_ifs <;> simp
  have hbp : (fun i => b i * p i) = b := by
    funext i
    simp only [hp, hb]
    split_ifs <;> simp
  have hbab : (fun i => b i * ev i * b i) = p := by
    funext i
    simp only [hp, hb]
    split_ifs with h
    · have h0 : 0 < ev i := hc.trans_le h
      have h1 := Real.sq_sqrt h0.le
      have h2 : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
      field_simp
      exact h1.symm
    · simp
  refine ⟨U * diagonal p * Uᵀ, U * diagonal b * Uᵀ, ⟨hsymm p, by rw [hmul, hpp]⟩, hsymm b,
    by rw [hmul, hbp], ?_, fun v => ?_, ?_⟩
  · have e : A = U * diagonal ev * Uᵀ := hev ▸ hAU
    rw [e, hmul, hmul, hbab]
  · have hnorm : ∀ w : Fin kk → ℝ, ∑ j, (U *ᵥ w) j ^ 2 = ∑ j, w j ^ 2 := by
      intro w
      have h1 : (U *ᵥ w) ⬝ᵥ (U *ᵥ w) = w ⬝ᵥ w := by
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hUU', one_mulVec]
      simpa only [dotProduct, ← sq] using h1
    have hnorm' : ∑ j, (Uᵀ *ᵥ v) j ^ 2 = ∑ j, v j ^ 2 := by
      have h1 := hnorm (Uᵀ *ᵥ v)
      rw [mulVec_mulVec, hUU, one_mulVec] at h1
      exact h1.symm
    rw [← mulVec_mulVec, ← mulVec_mulVec, hnorm, ← hnorm', Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mulVec_diagonal, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simp only [hb]
    split_ifs with h
    · rw [inv_pow, Real.sq_sqrt (hc.le.trans h)]
      exact inv_anti₀ hc h
    · rw [zero_pow two_ne_zero]
      exact inv_nonneg.2 hc.le
  · have hdet : IsUnit U.det := isUnit_det_of_right_inverse hUU
    have hdet' : IsUnit Uᵀ.det := isUnit_det_of_right_inverse hUU'
    rw [rank_mul_eq_left_of_isUnit_det _ _ hdet', rank_mul_eq_right_of_isUnit_det _ _ hdet,
      rank_diagonal]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun k => ?_)
    rw [hp, ← hev]
    simp

/-- A real symmetric matrix with `‖Bv‖² ≤ b‖v‖²` satisfies the same bound on complex rows. -/
private theorem listStart_rowBound {kk : ℕ} {B : Matrix (Fin kk) (Fin kk) ℝ} (hB : Bᵀ = B) {b : ℝ}
    (hb : ∀ v : Fin kk → ℝ, ∑ j, (B *ᵥ v) j ^ 2 ≤ b * ∑ j, v j ^ 2) (a : Fin kk → ℂ) :
    ∑ j, ‖∑ i, a i * (B i j : ℂ)‖ ^ 2 ≤ b * ∑ i, ‖a i‖ ^ 2 := by
  have hsym : ∀ i j, B i j = B j i := fun i j => by
    conv_lhs => rw [← hB]
    rfl
  have hre : ∀ j, (∑ i, a i * (B i j : ℂ)).re = (B *ᵥ fun i => (a i).re) j := by
    intro j
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_mul_ofReal, hsym, mul_comm]
  have him : ∀ j, (∑ i, a i * (B i j : ℂ)).im = (B *ᵥ fun i => (a i).im) j := by
    intro j
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_mul_ofReal, hsym, mul_comm]
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  simp only [hsq, hre, him, Finset.sum_add_distrib]
  rw [mul_add]
  exact add_le_add (hb _) (hb _)

/-- Column Jensen for the fourth moment of a source `S₀B`, with a translation invariant
resolvent. -/
private theorem listStart_fBound {l : ℕ} [NeZero l] {kk : ℕ} {u γ d b : ℝ} {m : ℂ} (hu : 0 < u)
    (hγ : 0 < γ) (hY : 0 < m.im) {S₀ : Matrix (Site l) (Fin kk) ℝ}
    (hS0 : ∀ x j, 0 ≤ S₀ x j) (hS1 : ∀ j, ∑ x, S₀ x j = 1)
    {B : Matrix (Fin kk) (Fin kk) ℝ} (hB : Bᵀ = B)
    (hb : ∀ v : Fin kk → ℝ, ∑ j, (B *ᵥ v) j ^ 2 ≤ b * ∑ j, v j ^ 2) :
    listF (clData (l := l) (4 - d) u γ m.im (0, 0) (fun _ => m)) (S₀ * B) ≤
      b ^ 2 * kk ^ 2 * (m.im / u) *
        (clData (l := l) (4 - d) u γ m.im (0, 0) (fun _ => m)).J 0 := by
  obtain ⟨D, hD⟩ : ∃ D : RespData l,
    D = clData (l := l) (4 - d) u γ m.im (0, 0) (fun _ => m) := ⟨_, rfl⟩
  rw [← hD]
  have h0 : Anderson2D.Grid.remVar γ (0 : ℝ) = γ := by simp [Anderson2D.Grid.remVar]
  have hm : D.m = u / m.im := by rw [hD]; rfl
  have hβ : D.β = m.im ^ 2 * γ := by
    have h1 : D.β = m.im ^ 2 * Anderson2D.Grid.remVar γ (0 : ℝ) := by rw [hD]; rfl
    rw [h1, h0]
  have hν : ∀ x, D.ν x = m / (m.im : ℂ) := fun x => by rw [hD]; rfl
  have hy : ∀ x, D.y x = 1 := fun x => by
    rw [RespData.y, hν, Complex.div_ofReal_im, div_self hY.ne']
  have hmass : ∀ x, D.mass x = m.im ^ 3 * γ / u := fun x => by
    rw [RespData.mass, RespData.h, hy, hm, hβ]
    field_simp
  have hjump : ∀ x, jumpW D x = m.im ^ 2 * γ := fun x => by
    simp only [jumpW, hy, hβ, one_pow, mul_one]
  have hz : 0 < (freeZ γ (4 - d) m).im := by
    have : (freeZ γ (4 - d) m).im = γ * m.im := by simp [freeZ]
    exact this ▸ mul_pos hγ hY
  have hG : ∃ F : Site l → ℂ, ∀ x x', D.G x x' = F (x - x') := by
    refine ⟨fun c => ((m.im⁻¹ : ℝ) : ℂ) * (((l : ℂ) ^ 2)⁻¹ * ∑ k : Site l,
      Anderson2D.Fourier.phase l k c *
        ((Anderson2D.Fourier.dispersion l k : ℂ) - freeZ γ (4 - d) m)⁻¹), fun x x' => ?_⟩
    rw [hD, listStart_green hz, Matrix.smul_apply, smul_eq_mul]
    rfl
  obtain ⟨F, hF⟩ := hG
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ c : Site l, ‖F c‖ ^ 4 := ⟨_, rfl⟩
  have hQrow : ∀ x, ∑ x', ‖D.G x x'‖ ^ 4 = Q := fun x => by
    simp only [hF, hQ]
    exact Equiv.sum_comp (Equiv.subLeft x) fun c => ‖F c‖ ^ 4
  have hQcol : ∀ x', ∑ x, ‖D.G x x'‖ ^ 4 = Q := fun x' => by
    simp only [hF, hQ]
    exact Equiv.sum_comp (Equiv.subRight x') fun c => ‖F c‖ ^ 4
  have hJ : D.J 0 = u * m.im * γ * Q := by
    have hterm : ∀ a c : Site l, D.mass c * D.rho a c ^ (2 * 0) * D.D a c ^ 2 =
        u * m.im * γ * ‖D.G a c‖ ^ 4 := by
      intro a c
      have hC : ‖D.C a c‖ = m.im ^ 2 * γ * ‖D.G a c‖ := by
        have e : D.C a c = ((m.im ^ 2 * γ : ℝ) : ℂ) * D.G a c := by
          simp only [RespData.C, of_apply, hy, hβ, Real.sqrt_one, Complex.ofReal_one, mul_one]
        rw [e, norm_mul, Complex.norm_of_nonneg (by positivity)]
      rw [mul_zero, pow_zero, mul_one, RespData.D, hC, hmass, hmass, hm]
      field_simp
    have h1 : ∀ a, ∑ c, D.mass c * D.rho a c ^ (2 * 0) * D.D a c ^ 2 = u * m.im * γ * Q := by
      intro a
      simp only [hterm, ← Finset.mul_sum, hQrow]
    simp only [RespData.J, h1, ciSup_const]
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Site l) (Fin kk) ℂ, W = D.G * S₀.map Complex.ofReal := ⟨_, rfl⟩
  have hU : ∀ x j, ‖srcU D (S₀ * B) x j‖ ^ 2 =
      m.im ^ 2 * γ * ‖∑ i, W x i * (B i j : ℂ)‖ ^ 2 := by
    intro x j
    have hmap : (S₀ * B).map Complex.ofReal = S₀.map Complex.ofReal * B.map Complex.ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    have e : srcU D (S₀ * B) x j =
        ((Real.sqrt (m.im ^ 2 * γ) : ℝ) : ℂ) * ∑ i, W x i * (B i j : ℂ) := by
      rw [srcU, hmap, Matrix.mul_assoc, diagonal_mul, ← Matrix.mul_assoc, ← hW, hβ, hy, mul_one,
        Matrix.mul_apply]
      rfl
    rw [e, norm_mul, mul_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hcol : ∀ j, ∑ x, ‖W x j‖ ^ 4 ≤ Q := by
    intro j
    have h1 : ∀ x, ‖W x j‖ ^ 4 ≤ ∑ x', S₀ x' j * ‖D.G x x'‖ ^ 4 := by
      intro x
      have h2 : ‖W x j‖ ≤ ∑ x', S₀ x' j * ‖D.G x x'‖ := by
        rw [hW, Matrix.mul_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x' _ => le_of_eq ?_)
        rw [norm_mul, map_apply, Complex.norm_of_nonneg (hS0 x' j), mul_comm]
      exact (pow_le_pow_left₀ (norm_nonneg _) h2 4).trans
        (Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun x' _ => hS0 x' j) (hS1 j)
          (fun x' _ => norm_nonneg _) 4)
    refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hQcol]
    rw [← Finset.sum_mul, hS1, one_mul]
  have hrow : ∀ x, (∑ j, ‖∑ i, W x i * (B i j : ℂ)‖ ^ 2) ^ 2 ≤
      b ^ 2 * (kk * ∑ j, ‖W x j‖ ^ 4) := by
    intro x
    have h1 := listStart_rowBound hB hb (fun i => W x i)
    have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => sq_nonneg _) h1 2
    rw [mul_pow] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg b))
    refine (sq_sum_le_card_mul_sum_sq).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin]
    simp only [← pow_mul]
  have hsum : ∑ x, (∑ j, ‖∑ i, W x i * (B i j : ℂ)‖ ^ 2) ^ 2 ≤ b ^ 2 * (kk * (kk * Q)) := by
    refine (Finset.sum_le_sum fun x _ => hrow x).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      (sq_nonneg b)
    refine (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcol j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hFv : listF D (S₀ * B) =
      m.im ^ 2 * γ * ∑ x, (∑ j, ‖∑ i, W x i * (B i j : ℂ)‖ ^ 2) ^ 2 := by
    rw [listF, srcI, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [srcPhi, hm, hmass, hjump]
    simp only [hU, ← Finset.mul_sum]
    field_simp
  rw [hFv, hJ]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- The start of a list (§20.2 [sub:closure-4]): the eigenspace of the free Gram above `c`,
normalized on the right, is a source `S₀B` with Gram the identity, `‖B‖² ≤ C`, at least
`ck/log(2 + k)` directions and `F ≤ Ck²(1 + log u)⁵/u` by column Jensen. -/
theorem listStart_source (B B₀ : ℝ) (hB : 0 < B) (hB₀ : 40 < B₀) : ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ cs Cs : ℝ, 0 < cs → 0 < Cs → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ u : ℝ in atTop,
    ∀ M T d : ℝ, EdgeParams B d₀ u M T d → ∀ (l : ℕ) [NeZero l], Even l →
    u ^ 63 ≤ edgeVar M T * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∀ m : ℂ, FreeRoot l (4 - d) (edgeVar M T) m →
    ∀ (kk : ℕ) (S₀ : Matrix (Site l) (Fin kk) ℝ), PrimaryList (Real.sqrt (u / M)) u cs Cs S₀ →
    let d₀' := clData (l := l) (4 - d) u (edgeVar M T) m.im (0, 0) (fun _ => m)
    ∃ q : Src l kk, ListSrc S₀ C q ∧ srcGram d₀' q.1 = q.2 ∧
      listF d₀' q.1 ≤ C * kk ^ 2 * (1 + Real.log u) ^ 5 / u ∧
      c * (kk / Real.log (2 + kk)) ≤ (q.2.rank : ℝ) := by
  obtain ⟨d₁, hd₁, hgram⟩ := listStart_gram B B₀ hB hB₀
  obtain ⟨d₂, C₄, hd₂, hC₄, hfourth⟩ := edgeFree_fourth B B₀ hB hB₀
  obtain ⟨d₃, hd₃, hpar⟩ := listStart_params B B₀ hB hB₀
  refine ⟨min d₁ (min d₂ d₃), lt_min hd₁ (lt_min hd₂ hd₃), fun cs Cs hcs hCs => ?_⟩
  obtain ⟨c₁, hc₁, hg⟩ := hgram cs Cs hcs hCs
  refine ⟨c₁, max c₁⁻¹ (C₄ / (2 * c₁ ^ 2)), hc₁, lt_max_of_lt_left (inv_pos.2 hc₁), ?_⟩
  filter_upwards [hg, hfourth, hpar, eventually_ge_atTop (1 : ℝ)]
    with u hgu hfu hpu hu1 M T d hP l _ heven hlow hup m hm kk S₀ hL d₀'
  have hmono : ∀ e : ℝ, min d₁ (min d₂ d₃) ≤ e → EdgeParams B e u M T d := fun e he =>
    ⟨hP.1, hP.2.1, hP.2.2.1.trans he, hP.2.2.2⟩
  have hP₁ := hmono d₁ (min_le_left _ _)
  have hP₂ := hmono d₂ ((min_le_right _ _).trans (min_le_left _ _))
  have hP₃ := hmono d₃ ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hγ, h18, h12, -⟩ := hpu M T d hP₃ l heven hlow hup m hm
  have hY : 0 < m.im := by linarith only [h18]
  have hu0 : 0 < u := by linarith only [hu1]
  have hAh : (srcGram d₀' S₀).IsHermitian := by
    have h1 : d₀'.G.map Complex.im = listStart_kernel l (fun k => edgeVar M T /
        ((Anderson2D.Fourier.dispersion l k - (freeZ (edgeVar M T) (4 - d) m).re) ^ 2 +
          (edgeVar M T * m.im) ^ 2)) := listStart_greenIm hγ hY
    have h2 : (d₀'.G.map Complex.im)ᵀ = d₀'.G.map Complex.im := by
      rw [h1]
      exact listStart_kernel_symm _
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, srcGram, transpose_mul,
      transpose_mul, transpose_transpose, h2, Matrix.mul_assoc]
  have hcount := hgu M T d hP₁ l heven hlow hup m hm kk S₀ hL hAh
  obtain ⟨P, Bm, hP1, hBsym, hBP, hBAB, hBv, hrank⟩ := listStart_normalize hAh hc₁
  have hsum : ∀ v : Fin kk → ℝ, 0 ≤ ∑ j, v j ^ 2 := fun v =>
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hgr : srcGram d₀' (S₀ * Bm) = P := by
    rw [← hBAB, srcGram, srcGram, transpose_mul, hBsym]
    simp only [Matrix.mul_assoc]
  refine ⟨(S₀ * Bm, P), ⟨hP1, Bm, rfl, hBP, fun v =>
    (hBv v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hsum v))⟩, hgr, ?_, ?_⟩
  · have hF := listStart_fBound (l := l) (d := d) hu0 hγ hY hL.1 hL.2.1
      hBsym hBv
    have hJ : (clData (l := l) (4 - d) u (edgeVar M T) m.im (0, 0) (fun _ => m)).J 0 ≤
        C₄ * (1 + Real.log u) ^ 5 := by
      have h := hfu M T d hP₂ l heven hlow hup m hm
      rwa [freeJ0] at h
    have hlog : 0 ≤ (1 + Real.log u) ^ 5 := by
      have := Real.log_nonneg hu1
      positivity
    refine hF.trans ?_
    refine (mul_le_mul_of_nonneg_left hJ (by positivity)).trans ?_
    have e1 : c₁⁻¹ ^ 2 * (kk : ℝ) ^ 2 * (m.im / u) * (C₄ * (1 + Real.log u) ^ 5) =
        (m.im * (C₄ / c₁ ^ 2)) * kk ^ 2 * (1 + Real.log u) ^ 5 / u := by
      field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hlog) hu0.le
    refine le_trans ?_ (le_max_right _ _)
    have e2 : C₄ / (2 * c₁ ^ 2) = 1 / 2 * (C₄ / c₁ ^ 2) := by
      field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_right h12 (by positivity)
  · rw [hrank]
    exact hcount

end AndersonEdge
