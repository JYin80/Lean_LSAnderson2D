module

public import AndersonEdge.Across.Main
public import AndersonEdge.Join.Window
public import AndersonEdge.Plane.Rare
public import AndersonEdge.Sides.Point

/-!
# Matching the two sides

(69.8) [disp:limit:8]: the limit law at large energies inside the band, from the lower radius bound
of §68 [lower] and the last periodic test of §66 [growing], and far outside, from Theorem 6
[main:rare].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

noncomputable section

namespace AndersonEdge

/-- All small positive meshes are at most a given positive number: "take `h ↓ 0`", §69.7
[ss:limit:7]. -/
private theorem sides_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < lam ∧ lam ≤ a := by
  filter_upwards [Ioc_mem_nhdsGT ha] with x hx using ⟨hx.1, hx.2⟩

/-- The double exponential of the window bound beats every quadratic exponent: the factor behind
the upper end of the first line of (69.8) [disp:limit:8]. -/
private theorem sides_double_exp {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) : ∀ᶠ u in atTop,
    C * Real.exp (a * u) ^ 2 * Real.exp (C * (2 + u) ^ 2 - Real.log 2 / 32 * Real.exp (a * u)) ≤
      Real.exp (-(2 * u)) := by
  have hk : 0 < Real.log 2 / 32 := div_pos (Real.log_pos one_lt_two) (by norm_num)
  -- one constant for the whole quadratic
  set M := 10 * C + 2 * a + 2 with hM
  have hM0 : 0 < M := by positivity
  filter_upwards [(isLittleO_pow_exp_pos_mul_atTop 2 ha).def (div_pos hk hM0),
    eventually_ge_atTop 1] with u h hu
  rw [Real.norm_of_nonneg (sq_nonneg u), Real.norm_of_nonneg (Real.exp_pos _).le,
    div_mul_eq_mul_div, le_div_iff₀ hM0] at h
  have h1 : (2 + u) ^ 2 ≤ 9 * u ^ 2 := by nlinarith
  have hu2 : u ≤ u ^ 2 := by nlinarith
  have h2 : C * (2 + u) ^ 2 + 2 * (a * u) + 2 * u + C ≤ Real.log 2 / 32 * Real.exp (a * u) := by
    have h3 : C * (2 + u) ^ 2 ≤ C * (9 * u ^ 2) := mul_le_mul_of_nonneg_left h1 hC
    have h4 : (2 * a + 2) * u ≤ (2 * a + 2) * u ^ 2 := mul_le_mul_of_nonneg_left hu2 (by linarith)
    have h5 : C ≤ C * u ^ 2 := le_mul_of_one_le_right hC (one_le_pow₀ hu)
    have h6 : u ^ 2 * M = C * (9 * u ^ 2) + (2 * a + 2) * u ^ 2 + C * u ^ 2 := by
      rw [hM]; ring
    linarith
  have h7 : C ≤ Real.exp C := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp C)
  calc C * Real.exp (a * u) ^ 2 * Real.exp (C * (2 + u) ^ 2 - Real.log 2 / 32 * Real.exp (a * u))
      ≤ Real.exp C * Real.exp (a * u) ^ 2 *
          Real.exp (C * (2 + u) ^ 2 - Real.log 2 / 32 * Real.exp (a * u)) := by gcongr
    _ = Real.exp (C + (a * u + a * u) +
          (C * (2 + u) ^ 2 - Real.log 2 / 32 * Real.exp (a * u))) := by
        rw [sq, Real.exp_add, Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (-(2 * u)) := Real.exp_le_exp.2 (by linarith)

/-- The mass `ρ(v)` of the limit law, §69.6 [ss:limit:6], is positive at every energy. -/
private theorem sides_mass_pos (hL : LastTest) (hG : GrowTest) (v : ℝ) :
    0 < (limitLaw v).real Set.univ := by
  obtain ⟨-, c, C, hc, -, H⟩ := limitLaw_mass_bounds hL hG
  rw [measureReal_def]
  exact lt_of_lt_of_le (mul_pos hc (Real.exp_pos _)) (H v).1

/-- A bound relative to `ρ(v)` for the first levels in a Borel set `S` is the same bound for the
probability of `S` under the law of `𝓡_v`, which is `m_v / ρ(v)`, §69.7 [ss:limit:7]. -/
private theorem sides_prob (hL : LastTest) (hG : GrowTest) (v : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) {q : ℝ}
    (h : (limitLaw v).real {F | F.hit ∈ S} ≤ q * (limitLaw v).real Set.univ) :
    (radiusLaw v : Measure (Set.Ioi (0 : ℝ))).real {x | (x : ℝ) ∈ S} ≤ q := by
  have e := radiusLaw_integral hL hG v (φ := S.indicator 1) (measurable_one.indicator hS)
  have e1 : ∫ x : Set.Ioi (0 : ℝ), S.indicator (1 : ℝ → ℝ) x
        ∂(radiusLaw v : Measure (Set.Ioi (0 : ℝ))) =
      (radiusLaw v : Measure (Set.Ioi (0 : ℝ))).real {x | (x : ℝ) ∈ S} :=
    integral_indicator_one (measurable_subtypeVal hS)
  have e2 : ∫ F : Curve, S.indicator (1 : ℝ → ℝ) F.hit ∂limitLaw v =
      (limitLaw v).real {F | F.hit ∈ S} :=
    integral_indicator_one (measurable_curve_hit hS)
  rw [e1, e2] at e
  refine le_of_mul_le_mul_left ?_ (sides_mass_pos hL hG v)
  rw [e, mul_comm]
  exact h

/-- The lower end of the first line of (69.8) [disp:limit:8], from (68.8) [disp:lower:7]. -/
theorem inner_lower (hL : LastTest) (hG : GrowTest) (hA : AcrossBounds) :
    ∃ c v₀ : ℝ, 0 < c ∧ ∀ v : ℝ, v₀ ≤ v →
      (limitLaw v).real {F | F.hit < Real.exp (c * v)} ≤
        Real.exp (-(2 * c * v)) * (limitLaw v).real Set.univ := by
  obtain ⟨c, lam₀, u₀, d₀, hc, -, hl, hd, -, -, H⟩ := hA
  refine ⟨c / 5, max u₀ 1, by positivity, fun v hv => ?_⟩
  have hv0 : u₀ ≤ v := (le_max_left _ _).trans hv
  have hv1 : 1 ≤ v := (le_max_right _ _).trans hv
  have hcv : 0 < c * v := mul_pos hc (by linarith)
  -- the slack in the radius
  have hε : 0 < Real.exp (0.29 * (c * v)) - Real.exp (c / 5 * v) :=
    sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  have key : (limitLaw v).real {F | F.hit ∈ {x | x < Real.exp (c / 5 * v)}} ≤
      Real.exp (-37 * (c * v)) * (limitLaw v).real Set.univ := by
    refine point_set_le hL hG (S := {x | x ≤ Real.exp (0.29 * (c * v))}) (Real.exp_pos _).le
      one_pos hε (fun x (hx : x < Real.exp (c / 5 * v)) y hy => ?_) fun w hw hww => ?_
    · rw [Set.mem_ofPred_eq]
      linarith [(abs_lt.1 hy).2]
    · filter_upwards [sides_small hl, sides_small (a := min 1 (d₀ / v)) (by positivity),
        edgeShift_tendsto.eventually_ge_atTop 0] with lam h1 h2 h3
      have h4 : lam ≤ 1 := h2.2.trans (min_le_left _ _)
      have h5 : lam * v ≤ d₀ := (le_div_iff₀ (by linarith)).1 (h2.2.trans (min_le_right _ _))
      have h6 : lam ^ 2 * (v - edgeShift lam) ≤ d₀ :=
        calc lam ^ 2 * (v - edgeShift lam) ≤ lam ^ 2 * v :=
              mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
          _ = lam * (lam * v) := by ring
          _ ≤ 1 * d₀ := mul_le_mul h4 h5 (mul_nonneg h1.1.le (by linarith)) zero_le_one
          _ = d₀ := one_mul _
      exact H lam h1.1 h1.2 1 (Or.inl rfl) v hv0 h6 _
        (Set.Icc_subset_Icc (by linarith) (by linarith)) measurableSet_Icc Space.plane trivial
  refine key.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) measureReal_nonneg)
  linarith

/-- The upper end of the first line of (69.8) [disp:limit:8], from the last periodic test of
§66.3 [ss:growing:3], as (66.2) [disp:growing:2]. -/
theorem inner_upper (hL : LastTest) (hG : GrowTest) : ∃ C v₀ : ℝ, 0 < C ∧ ∀ v : ℝ, v₀ ≤ v →
      (limitLaw v).real {F | Real.exp (C * v) < F.hit} ≤
        Real.exp (-(2 * v)) * (limitLaw v).real Set.univ := by
  obtain ⟨C, c, r₀, hC, -, -, H3⟩ := window_outputs
  obtain ⟨CN, hCN, H2⟩ := grow_window hG
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = CN + 1 := ⟨_, rfl⟩
  have ha0 : 0 < a := by linarith
  obtain ⟨u₀, -, H2⟩ := H2 a (by linarith) C (by linarith)
  have e1 : ∀ᶠ u in atTop, max r₀ 12 ≤ Real.exp (a * u) :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha0)).eventually_ge_atTop _
  obtain ⟨v₀, hv₀⟩ := eventually_atTop.1 ((sides_double_exp (C := C) (by linarith) ha0).and
    (e1.and (eventually_ge_atTop (max u₀ 1))))
  refine ⟨3 * a, v₀, by positivity, fun v hv => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hv₀ v hv
  have hvu : u₀ ≤ v := (le_max_left _ _).trans h3
  have hv1 : 1 ≤ v := (le_max_right _ _).trans h3
  have hav : 0 < a * v := mul_pos ha0 (by linarith)
  have hE : 0 < Real.exp (a * v) := Real.exp_pos _
  have hsq : Real.exp (2 * a * v) = Real.exp (a * v) * Real.exp (a * v) := by
    rw [← Real.exp_add]; ring_nf
  -- the slack in the radius
  have hε : 0 < Real.exp (3 * a * v) - Real.exp (2 * a * v) :=
    sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  refine point_set_le hL hG (T := {x | Real.exp (3 * a * v) < x})
    (S := {x | Real.exp (2 * a * v) < x}) (Real.exp_pos (-(2 * v))).le one_pos hε
    (fun x (hx : Real.exp (3 * a * v) < x) y hy => ?_) fun w hw hww => ?_
  · rw [Set.mem_ofPred_eq]
    linarith [(abs_lt.1 hy).1]
  · filter_upwards [sides_small (show (0 : ℝ) < 1 / 4 by norm_num),
      edgeShift_tendsto.eventually_ge_atTop (v + 1)] with lam l1 l2
    have hW := H2 v lam (Set.Icc (v - w) (v + w)) hvu l1.1 l1.2 measurableSet_Icc fun x hx =>
      ⟨by linarith [hx.2], abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    have hvol : 0 < volume (Set.Icc (v - w) (v + w)) := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.2 (by linarith)
    have hD : 12 * Real.exp (a * v) ≤ Real.exp (2 * a * v) := by
      rw [hsq]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h2) hE.le
    have T := (((H3 1 lam _ _ (Or.inl rfl) _ hW ((le_max_left _ _).trans h2)).2.2 hvol
      Space.plane _ hD).2.2.2)
    refine T.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    rw [hsq, mul_div_cancel_right₀ _ hE.ne']
    exact h1

/-- The second line of (69.8) [disp:limit:8] with a rate, from Theorem 6 [main:rare]: "with slack in
the tolerance". -/
theorem outer_radius (hL : LastTest) (hG : GrowTest) {Q : ℝ × ℝ → ℝ} (hQ : IsGroundState Q)
    {ε : ℝ} (hε : 0 < ε) : ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      (limitLaw (-s)).real {F | ε ≤ |Real.sqrt s * F.hit - squareRadius (normProfile Q)|} ≤
        Real.exp (-(c * s)) * (limitLaw (-s)).real Set.univ := by
  obtain ⟨c, hc, h₀, hh₀, δ, hδ, s₀, S, hs₀, H⟩ := rare_scales.2 Q hQ (ε / 2) (half_pos hε)
  refine ⟨c, s₀, hc, hs₀, fun s hs => ?_⟩
  have hs0 : 0 < s := hs₀.trans_le hs
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = squareRadius (normProfile Q) := ⟨_, rfl⟩
  rw [← hr, ← neg_mul]
  refine point_set_le hL hG (v := -s) (T := {x | ε ≤ |Real.sqrt s * x - r|})
    (S := {x | ε / 2 < |Real.sqrt s * x - r|}) (Real.exp_pos (-c * s)).le (mul_pos hδ hs0)
    (show 0 < ε / 2 / Real.sqrt s by positivity)
    (fun x (hx : ε ≤ |Real.sqrt s * x - r|) y hy => ?_) fun w hw hww => ?_
  · -- the slack in the tolerance
    have h2 : |Real.sqrt s * y - Real.sqrt s * x| < ε / 2 := by
      rw [← mul_sub, abs_mul, abs_of_pos hq, mul_comm]
      exact (lt_div_iff₀ hq).1 hy
    have h3 := abs_sub_le (Real.sqrt s * x) (Real.sqrt s * y) r
    rw [abs_sub_comm (Real.sqrt s * x) (Real.sqrt s * y)] at h3
    rw [Set.mem_ofPred_eq]
    linarith
  · filter_upwards [sides_small (a := h₀ / Real.sqrt s) (by positivity)] with lam l1
    have hvol : 0 < volume (Set.Icc (-s - w) (-s + w)) := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.2 (by linarith)
    have T := (H lam s l1.1 hs ((le_div_iff₀ hq).1 l1.2) 1 (Or.inl rfl) _ measurableSet_Icc hvol
      (fun x hx => abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) Space.plane trivial).2.2.2
    have hmark : (fun (_ : ℝ) (k : ℕ) => ε / 2 < |Real.sqrt s * (lam * k) - r|) =
        fun (_ : ℝ) (k : ℕ) => ε / 2 < |lam * Real.sqrt s * k - squareRadius (normProfile Q)| := by
      funext _ k
      rw [hr, ← mul_assoc, mul_comm (Real.sqrt s) lam]
    exact hmark ▸ T

/-- **The first line of (69.8) [disp:limit:8]**, in the form of the last clause of `LawTarget`. The
premise is Proposition 15 [pr:lower]. -/
theorem law_inner (hL : LastTest) (hG : GrowTest) (hLo : LowerStmt) :
    ∃ c C v₀ : ℝ, 0 < c ∧ c < C ∧ ∀ v : ℝ, v₀ ≤ v →
      1 - Real.exp (-c * v) ≤ ((radiusLaw v : Measure (Set.Ioi (0 : ℝ)))
        {x | Real.exp (c * v) ≤ x ∧ (x : ℝ) ≤ Real.exp (C * v)}).toReal := by
  obtain ⟨c, v₁, hc, H1⟩ := inner_lower hL hG (acrossBounds_of_lower hLo)
  obtain ⟨C, v₂, -, H2⟩ := inner_upper hL hG
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = min c 1 := ⟨_, rfl⟩
  have hc'0 : 0 < c' := hc' ▸ lt_min hc one_pos
  have hcc : c' ≤ c := hc' ▸ min_le_left _ _
  have hc1 : c' ≤ 1 := hc' ▸ min_le_right _ _
  refine ⟨c', max C (c' + 1), max (max v₁ v₂) (Real.log 2 / c'), hc'0,
    (lt_add_one c').trans_le (le_max_right _ _), fun v hv => ?_⟩
  have a1 : v₁ ≤ v := ((le_max_left _ _).trans (le_max_left _ _)).trans hv
  have a2 : v₂ ≤ v := ((le_max_right _ _).trans (le_max_left _ _)).trans hv
  have a3 : Real.log 2 ≤ v * c' := (div_le_iff₀ hc'0).1 ((le_max_right _ _).trans hv)
  have hv0 : 0 < v :=
    (div_pos (Real.log_pos one_lt_two) hc'0).trans_le ((le_max_right _ _).trans hv)
  -- the two tails
  have b1 := sides_prob hL hG v (S := Set.Iio (Real.exp (c * v))) measurableSet_Iio (H1 v a1)
  have b2 := sides_prob hL hG v (S := Set.Ioi (Real.exp (C * v))) measurableSet_Ioi (H2 v a2)
  have hGm : MeasurableSet {x : Set.Ioi (0 : ℝ) |
      Real.exp (c' * v) ≤ x ∧ (x : ℝ) ≤ Real.exp (max C (c' + 1) * v)} :=
    measurable_subtypeVal (measurableSet_Icc
      (a := Real.exp (c' * v)) (b := Real.exp (max C (c' + 1) * v)))
  have b3 : (radiusLaw v : Measure (Set.Ioi (0 : ℝ))).real {x : Set.Ioi (0 : ℝ) |
        Real.exp (c' * v) ≤ x ∧ (x : ℝ) ≤ Real.exp (max C (c' + 1) * v)}ᶜ ≤
      Real.exp (-(2 * c * v)) + Real.exp (-(2 * v)) := by
    refine le_trans (measureReal_mono (fun x hx => ?_)) ((measureReal_union_le _ _).trans
      (add_le_add b1 b2))
    rcases not_and_or.1 hx with h | h
    · refine Or.inl ((not_le.1 h).trans_le (Real.exp_le_exp.2 ?_))
      exact mul_le_mul_of_nonneg_right hcc hv0.le
    · refine Or.inr (lt_of_le_of_lt (Real.exp_le_exp.2 ?_) (not_le.1 h))
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hv0.le
  rw [probReal_compl_eq_one_sub hGm] at b3
  have b5 : Real.exp (-(2 * c * v)) ≤ Real.exp (-(2 * c' * v)) := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right hcc hv0.le
    linarith)
  have b6 : Real.exp (-(2 * v)) ≤ Real.exp (-(2 * c' * v)) := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right hc1 hv0.le
    linarith)
  have b7 : Real.exp (-(2 * c' * v)) + Real.exp (-(2 * c' * v)) ≤ Real.exp (-c' * v) := by
    calc Real.exp (-(2 * c' * v)) + Real.exp (-(2 * c' * v))
        = Real.exp (Real.log 2 + -(2 * c' * v)) := by
          rw [Real.exp_add, Real.exp_log two_pos]
          ring
      _ ≤ Real.exp (-c' * v) := Real.exp_le_exp.2 (by linarith)
  rw [← measureReal_def]
  linarith

/-- **The second line of (69.8) [disp:limit:8]**, in the form of the clause of `LawTarget`: `√s 𝓡₋ₛ`
converges in probability to `r_□`. -/
theorem law_outer (hL : LastTest) (hG : GrowTest) {Q : ℝ × ℝ → ℝ} (hQ : IsGroundState Q)
    (f : ℝ →ᵇ ℝ) : Tendsto (fun s : ℝ =>
      ∫ x, f (Real.sqrt s * x) ∂(radiusLaw (-s) : Measure (Set.Ioi (0 : ℝ)))) atTop
      (𝓝 (f (squareRadius (normProfile Q)))) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = squareRadius (normProfile Q) := ⟨_, rfl⟩
  rw [← hr, Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδ, hf⟩ := Metric.continuous_iff.1 f.continuous r (η / 4) (by positivity)
  obtain ⟨c, s₀, hc, -, H⟩ := outer_radius hL hG hQ hδ
  rw [← hr] at H
  have hlim : Tendsto (fun s : ℝ => Real.exp (-(c * s)) * (2 * ‖f‖)) atTop (𝓝 (0 * (2 * ‖f‖))) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).mul_const _
  rw [zero_mul] at hlim
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hlim.eventually_le_const (show 0 < η / 4 by positivity))
  refine ⟨max s₀ s₁, fun s hs => ?_⟩
  have h2 := hs₁ s ((le_max_right _ _).trans hs)
  -- the probability of the radii far from `r`
  have hSm : MeasurableSet {x : ℝ | δ ≤ |Real.sqrt s * x - r|} :=
    measurableSet_le measurable_const (by fun_prop)
  have b1 : (radiusLaw (-s) : Measure (Set.Ioi (0 : ℝ))).real
      {x : Set.Ioi (0 : ℝ) | δ ≤ |Real.sqrt s * (x : ℝ) - r|} ≤ Real.exp (-(c * s)) :=
    sides_prob hL hG (-s) hSm (H s ((le_max_left _ _).trans hs))
  have hBm : MeasurableSet {x : Set.Ioi (0 : ℝ) | δ ≤ |Real.sqrt s * (x : ℝ) - r|} :=
    measurable_subtypeVal hSm
  have hfm : Measurable fun x : Set.Ioi (0 : ℝ) => f (Real.sqrt s * x) :=
    f.continuous.measurable.comp (measurable_subtypeVal.const_mul _)
  have hfi : Integrable (fun x : Set.Ioi (0 : ℝ) => f (Real.sqrt s * x))
      (radiusLaw (-s) : Measure (Set.Ioi (0 : ℝ))) :=
    Integrable.of_bound hfm.aestronglyMeasurable ‖f‖ (ae_of_all _ fun x => f.norm_coe_le_norm _)
  have e : ∫ x, f (Real.sqrt s * x) ∂(radiusLaw (-s) : Measure (Set.Ioi (0 : ℝ))) - f r =
      ∫ x, (f (Real.sqrt s * x) - f r) ∂(radiusLaw (-s) : Measure (Set.Ioi (0 : ℝ))) := by
    rw [integral_sub hfi (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [dist_eq_norm, e]
  have hbd : ∀ x : Set.Ioi (0 : ℝ), ‖f (Real.sqrt s * x) - f r‖ ≤ η / 4 +
      {x : Set.Ioi (0 : ℝ) | δ ≤ |Real.sqrt s * (x : ℝ) - r|}.indicator (fun _ => 2 * ‖f‖) x := by
    intro x
    by_cases hx : δ ≤ |Real.sqrt s * (x : ℝ) - r|
    · rw [Set.indicator_of_mem (by exact hx)]
      have := norm_sub_le (f (Real.sqrt s * x)) (f r)
      linarith [f.norm_coe_le_norm (Real.sqrt s * x), f.norm_coe_le_norm r]
    · rw [Set.indicator_of_notMem (by exact hx), add_zero, ← dist_eq_norm]
      refine (hf _ ?_).le
      rw [Real.dist_eq]
      exact not_le.1 hx
  have hib : Integrable (fun x => η / 4 +
      {x : Set.Ioi (0 : ℝ) | δ ≤ |Real.sqrt s * (x : ℝ) - r|}.indicator (fun _ => 2 * ‖f‖) x)
      (radiusLaw (-s) : Measure (Set.Ioi (0 : ℝ))) :=
    (integrable_const _).add ((integrable_const _).indicator hBm)
  refine (norm_integral_le_of_norm_le hib (ae_of_all _ hbd)).trans_lt ?_
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hBm), integral_const,
    probReal_univ, one_smul, integral_indicator_const _ hBm, smul_eq_mul]
  have := mul_le_mul_of_nonneg_right b1 (show 0 ≤ 2 * ‖f‖ by positivity)
  linarith

end AndersonEdge
