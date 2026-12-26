module

public import AndersonEdge.Heat.Count
public import AndersonEdge.Heat.Tail

/-!
# Integrable spectral tails and heat traces

(9.3) [disp:density:3] on tori and on the plane, and the heat traces for small times with
uniformly negligible tails, §9.1 [ss:density:1].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

open Filter Topology
open scoped NNReal

/-! ### (9.3) on every space -/

/-- The functional of §9 [density] is monotone in the test. -/
private theorem trace_mono (X : Space) {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hfg : ∀ v, f v ≤ g v) :
    edgeTotal X sg h f ≤ edgeTotal X sg h g := by
  obtain ⟨μ, h1, -, -⟩ := edgeTotal_measure X hsg hh
  rw [h1 f hf, h1 g hg]
  exact lintegral_mono hfg

/-- Indicators of half lines are measurable tests, §9.1 [ss:density:1]. -/
private theorem trace_half (w : ℝ) : Measurable ((Set.Iic w).indicator (1 : ℝ → ℝ≥0∞)) :=
  measurable_one.indicator measurableSet_Iic

/-- A continuous test between the indicators of `(-∞, w]` and `(-∞, w + 1]`, §9.1
[ss:density:1]. -/
private theorem trace_test (w : ℝ) : ∃ f : BoundedContinuousFunction ℝ ℝ≥0,
    (∀ v, (Set.Iic w).indicator (1 : ℝ → ℝ≥0∞) v ≤ f v) ∧
      ∀ v, (f v : ℝ≥0∞) ≤ (Set.Iic (w + 1)).indicator 1 v := by
  refine ⟨thickenedIndicator one_pos (Set.Iic w), fun v => ?_, fun v => ?_⟩
  · by_cases hv : v ∈ Set.Iic w
    · have h1 := indicator_le_thickenedIndicator one_pos (Set.Iic w) v
      rw [Set.indicator_of_mem hv] at h1 ⊢
      rw [Pi.one_apply]
      exact_mod_cast h1
    · rw [Set.indicator_of_notMem hv]
      exact zero_le
  · by_cases hv : v ∈ Set.Iic (w + 1)
    · rw [Set.indicator_of_mem hv, Pi.one_apply]
      exact_mod_cast thickenedIndicator_le_one one_pos (Set.Iic w) v
    · have h1 : v ∉ Metric.thickening 1 (Set.Iic w) := fun h2 => by
        obtain ⟨z, hz, hd⟩ := Metric.mem_thickening_iff.1 h2
        rw [Real.dist_eq, abs_lt] at hd
        exact hv (Set.mem_Iic.2 (by linarith [hd.2, Set.mem_Iic.1 hz]))
      rw [thickenedIndicator_zero one_pos _ h1, ENNReal.coe_zero]
      exact zero_le

/-- A bound at the level `w + 1` on all large tori gives the bound at `w` on the plane, §9.1
[ss:density:1]. -/
private theorem trace_plane {sg h w B : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (l₀ : ℕ)
    (hb : ∀ (l : ℕ) (hl : 0 < l), l₀ ≤ l →
      edgeTotal (Space.torus l hl) sg h ((Set.Iic (w + 1)).indicator 1) ≤ ENNReal.ofReal B) :
    edgeTotal Space.plane sg h ((Set.Iic w).indicator 1) ≤ ENNReal.ofReal B := by
  obtain ⟨f, hf1, hf2⟩ := trace_test w
  have hm : Measurable fun v => (f v : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  refine (trace_mono _ hsg hh (trace_half w) hm hf1).trans ?_
  refine le_of_tendsto (edgeTotal_tendsto hsg hh f) ?_
  filter_upwards [eventually_ge_atTop l₀] with n hn
  exact (trace_mono _ hsg hh hm (trace_half _) hf2).trans
    (hb (n + 1) n.succ_pos (hn.trans n.le_succ))

/-- A side at least `max r 4 / h` has scaled side at least `r` and is at least twice the length
of §4 [ext:3]. -/
private theorem trace_side {r h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {l : ℕ} (hl : max r 4 / h ≤ l) :
    r ≤ l * h ∧ 2 * formLen h ≤ l := by
  rw [div_le_iff₀ hh] at hl
  refine ⟨(le_max_left _ _).trans hl, ?_⟩
  have h4 : 4 * (1 / h) ≤ l := by
    rw [mul_one_div, div_le_iff₀ hh]
    exact (le_max_right _ _).trans hl
  have h5 : (formLen h : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
  have h6 : 1 ≤ 1 / h := by rwa [le_div_iff₀ hh, one_mul]
  have h7 : ((2 * formLen h : ℕ) : ℝ) ≤ l := by
    push_cast
    linarith
  exact_mod_cast h7

/-- (9.3) [disp:density:3], on every torus of scaled side at least `r₀` and on the plane, for both
signs of the energy. -/
theorem edge_tail : ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ (sg h : ℝ) (X : Space), IsEdgeSign sg →
    0 < h → h ≤ 1 → X.SideGE (r₀ / h) →
      (∀ s : ℝ, 1 ≤ s → edgeTotal X sg h ((Set.Iic (-s)).indicator 1) ≤
        ENNReal.ofReal (C * Real.exp (-(c * s)))) ∧
      ∀ w : ℝ, 0 ≤ w → edgeTotal X sg h ((Set.Iic w).indicator 1) ≤
        ENNReal.ofReal (C * (1 + w)) := by
  obtain ⟨c, C, r₁, hc, hC, ht⟩ := edgeTotal_tail_le
  obtain ⟨C', hC', hw⟩ := edgeTotal_count_le
  set D := 2 * C' * Real.exp (2 * c) + C * Real.exp c with hD
  have e1 : 1 ≤ Real.exp (2 * c) := Real.one_le_exp (by positivity)
  have e2 : 1 ≤ Real.exp c := Real.one_le_exp hc.le
  have d1 : 2 * C' ≤ D := by nlinarith [mul_pos hC (Real.exp_pos c)]
  have d2 : C ≤ D := by nlinarith [mul_pos hC' (Real.exp_pos (2 * c))]
  refine ⟨c, D, max r₁ 4, hc, by positivity, fun sg h X hsg hh h1 hX => ?_⟩
  cases X with
  | torus l hl =>
    obtain ⟨b1, b2⟩ := trace_side (r := r₁) hh h1 (l := l) hX
    refine ⟨fun s hs => ?_, fun w hw0 => ?_⟩
    · exact (ht sg h hsg hh h1 l hl b1 s hs).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right d2 (Real.exp_pos _).le))
    · exact (hw sg h hsg hh h1 l hl b2 w hw0).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
  | plane =>
    have big : ∀ l : ℕ, ⌈max r₁ 4 / h⌉₊ ≤ l → r₁ ≤ l * h ∧ 2 * formLen h ≤ l := fun l hl =>
      trace_side hh h1 (Nat.ceil_le.1 hl)
    refine ⟨fun s hs => ?_, fun w hw0 => ?_⟩
    · rcases le_total 2 s with h2 | h2
      · refine (trace_plane (B := C * Real.exp (-(c * (s - 1)))) hsg hh ⌈max r₁ 4 / h⌉₊
          fun l hl hll => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
        · rw [show -s + 1 = -(s - 1) by ring]
          exact ht sg h hsg hh h1 l hl (big l hll).1 (s - 1) (by linarith)
        · rw [show -(c * (s - 1)) = c + -(c * s) by ring, Real.exp_add, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have : 0 < 2 * C' * Real.exp (2 * c) := by positivity
          linarith
      · refine (trace_plane (B := C' * (1 + 0)) hsg hh ⌈max r₁ 4 / h⌉₊
          fun l hl hll => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
        · refine (trace_mono _ hsg hh (trace_half _) (trace_half 0) fun v =>
            Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.2 (by linarith))
              (fun _ => zero_le) v).trans ?_
          exact hw sg h hsg hh h1 l hl (big l hll).2 0 le_rfl
        · have h3 : 1 ≤ Real.exp (2 * c) * Real.exp (-(c * s)) := by
            rw [← Real.exp_add]
            exact Real.one_le_exp (by nlinarith)
          have h4 : 0 < C * Real.exp c * Real.exp (-(c * s)) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h3 hC'.le]
    · refine (trace_plane (B := C' * (1 + (w + 1))) hsg hh ⌈max r₁ 4 / h⌉₊
        fun l hl hll => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
      · exact hw sg h hsg hh h1 l hl (big l hll).2 (w + 1) (by linarith)
      · have : 2 * C' * (1 + w) ≤ D * (1 + w) := mul_le_mul_of_nonneg_right d1 (by linarith)
        nlinarith

/-! ### Heat integrals of measures with the two bounds of (9.3) -/

/-- The integral of `e^{-tv}` over `(-n - 1, -n]` under the two bounds of (9.3)
[disp:density:3]. -/
private theorem trace_left {c C t : ℝ} (ht : 0 < t) (μ : Measure ℝ)
    (h1 : ∀ s : ℝ, 1 ≤ s → μ (Set.Iic (-s)) ≤ ENNReal.ofReal (C * Real.exp (-(c * s))))
    (h2 : ∀ w : ℝ, 0 ≤ w → μ (Set.Iic w) ≤ ENNReal.ofReal (C * (1 + w))) (n : ℕ) :
    ∫⁻ v in Set.Ioc (-((n : ℝ) + 1)) (-(n : ℝ)), ENNReal.ofReal (Real.exp (-(t * v))) ∂μ ≤
      ENNReal.ofReal (C * Real.exp t * Real.exp (-(c - t)) ^ n) := by
  have hμ : μ (Set.Iic (-(n : ℝ))) ≤ ENNReal.ofReal (C * Real.exp (-(c * n))) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using h2 0 le_rfl
    · exact h1 n (by exact_mod_cast hn)
  have hf : ∀ v ∈ Set.Ioc (-((n : ℝ) + 1)) (-(n : ℝ)),
      ENNReal.ofReal (Real.exp (-(t * v))) ≤ ENNReal.ofReal (Real.exp (t * (n + 1))) :=
    fun v hv => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
      nlinarith [mul_le_mul_of_nonneg_left hv.1.le ht.le]))
  refine (setLIntegral_mono measurable_const hf).trans ?_
  rw [setLIntegral_const]
  refine (mul_le_mul_right ((measure_mono Set.Ioc_subset_Iic_self).trans hμ) _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have he : Real.exp (t * (n + 1)) * Real.exp (-(c * n)) =
      Real.exp t * Real.exp (-(c - t)) ^ n := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  linear_combination C * he

/-- The integral of `e^{-tv}` over `(n, n + 1]` under the second bound of (9.3)
[disp:density:3]. -/
private theorem trace_right {C t : ℝ} (ht : 0 < t) (μ : Measure ℝ)
    (h2 : ∀ w : ℝ, 0 ≤ w → μ (Set.Iic w) ≤ ENNReal.ofReal (C * (1 + w))) (n : ℕ) :
    ∫⁻ v in Set.Ioc (n : ℝ) ((n : ℝ) + 1), ENNReal.ofReal (Real.exp (-(t * v))) ∂μ ≤
      ENNReal.ofReal (C * ((n : ℝ) + 2) * Real.exp (-t) ^ n) := by
  have hf : ∀ v ∈ Set.Ioc (n : ℝ) ((n : ℝ) + 1),
      ENNReal.ofReal (Real.exp (-(t * v))) ≤ ENNReal.ofReal (Real.exp (-(t * n))) :=
    fun v hv => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
      nlinarith [mul_le_mul_of_nonneg_left hv.1.le ht.le]))
  refine (setLIntegral_mono measurable_const hf).trans ?_
  rw [setLIntegral_const]
  refine (mul_le_mul_right
    ((measure_mono Set.Ioc_subset_Iic_self).trans (h2 _ (by positivity))) _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have he : Real.exp (-(t * n)) = Real.exp (-t) ^ n := by
    rw [← Real.exp_natCast_mul]
    exact congrArg Real.exp (by ring)
  rw [he]
  ring

/-- The unit intervals at distance at least `N` from the origin cover what lies beyond `N`,
§9.1 [ss:density:1]. -/
private theorem trace_cover (N : ℕ) (v : ℝ)
    (hv : (v ≤ 0 → (N : ℝ) ≤ -v) ∧ (0 < v → (N : ℝ) < v)) :
    ∃ n : ℕ, v ∈ Set.Ioc (-(((n + N : ℕ) : ℝ) + 1)) (-((n + N : ℕ) : ℝ)) ∪
      Set.Ioc ((n + N : ℕ) : ℝ) (((n + N : ℕ) : ℝ) + 1) := by
  rcases le_or_gt v 0 with h | h
  · have h0 : 0 ≤ -v := neg_nonneg.2 h
    have hm : N ≤ ⌊-v⌋₊ := Nat.le_floor (hv.1 h)
    refine ⟨⌊-v⌋₊ - N, Or.inl ?_⟩
    rw [Nat.sub_add_cancel hm]
    exact ⟨by linarith [Nat.lt_floor_add_one (-v)], by linarith [Nat.floor_le h0]⟩
  · have hpos : 0 < ⌈v⌉₊ := Nat.ceil_pos.2 h
    obtain ⟨m, hm⟩ : ∃ m, ⌈v⌉₊ = m + 1 := ⟨⌈v⌉₊ - 1, by omega⟩
    have h3 : v ≤ (m : ℝ) + 1 := by
      have := Nat.le_ceil v
      rwa [hm, Nat.cast_add_one] at this
    have h4 : (m : ℝ) < v := by
      have := Nat.ceil_lt_add_one h.le
      rw [hm, Nat.cast_add_one] at this
      linarith
    have h5 : N ≤ m := by
      have : (N : ℝ) < ((m + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add_one]
        exact (hv.2 h).trans_le h3
      exact Nat.lt_add_one_iff.1 (by exact_mod_cast this)
    refine ⟨m - N, Or.inr ?_⟩
    rw [Nat.sub_add_cancel h5]
    exact ⟨h4, h3⟩

/-- The integral of `e^{-tv}` over a set beyond `N`, under the two bounds of (9.3)
[disp:density:3]: the sum of the two geometric series of the unit intervals from the `N`-th on,
which tends to zero. -/
private theorem trace_far {c C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (htc : t < c) :
    ∃ T : ℕ → ℝ, Tendsto T atTop (𝓝 0) ∧ ∀ μ : Measure ℝ,
      (∀ s : ℝ, 1 ≤ s → μ (Set.Iic (-s)) ≤ ENNReal.ofReal (C * Real.exp (-(c * s)))) →
      (∀ w : ℝ, 0 ≤ w → μ (Set.Iic w) ≤ ENNReal.ofReal (C * (1 + w))) →
      ∀ (N : ℕ) (A : Set ℝ), (∀ v ∈ A, (v ≤ 0 → (N : ℝ) ≤ -v) ∧ (0 < v → (N : ℝ) < v)) →
        ∫⁻ v in A, ENNReal.ofReal (Real.exp (-(t * v))) ∂μ ≤ ENNReal.ofReal (T N) := by
  have hq1 : Real.exp (-(c - t)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨fun N => C * Real.exp t * Real.exp (-(c - t)) ^ N * (1 - Real.exp (-(c - t)))⁻¹ +
    C * Real.exp (-t) ^ N * (((N : ℝ) + 2) * (1 - Real.exp (-t))⁻¹ +
      Real.exp (-t) / (1 - Real.exp (-t)) ^ 2), ?_, fun μ h1 h2 N A hA => ?_⟩
  · have l1 := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-(c - t))).le hq1
    have l2 := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-t)).le hq
    have l3 := tendsto_self_mul_const_pow_of_lt_one (Real.exp_pos (-t)).le hq
    have h := ((l1.const_mul (C * Real.exp t * (1 - Real.exp (-(c - t)))⁻¹)).add
      (l3.const_mul (C * (1 - Real.exp (-t))⁻¹))).add
      (l2.const_mul (C * (2 * (1 - Real.exp (-t))⁻¹ +
        Real.exp (-t) / (1 - Real.exp (-t)) ^ 2)))
    simp only [mul_zero, add_zero] at h
    exact h.congr fun N => by ring
  have hsub : A ⊆ ⋃ n : ℕ, Set.Ioc (-(((n + N : ℕ) : ℝ) + 1)) (-((n + N : ℕ) : ℝ)) ∪
      Set.Ioc ((n + N : ℕ) : ℝ) (((n + N : ℕ) : ℝ) + 1) := fun v hv =>
    Set.mem_iUnion.2 (trace_cover N v (hA v hv))
  refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans ?_)
  refine (tsum_le_tsum fun n => (lintegral_union_le _ _ _).trans
    (add_le_add (trace_left ht μ h1 h2 (n + N)) (trace_right ht μ h2 (n + N)))).trans ?_
  have hs1 := hasSum_geometric_of_lt_one (Real.exp_pos (-(c - t))).le hq1
  have hs := hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le hq
  have hns := hasSum_coe_mul_geometric_of_norm_lt_one (r := Real.exp (-t))
    (by rwa [Real.norm_of_nonneg (Real.exp_pos _).le])
  have hsum : HasSum (fun n : ℕ => C * Real.exp t * Real.exp (-(c - t)) ^ (n + N) +
      C * (((n + N : ℕ) : ℝ) + 2) * Real.exp (-t) ^ (n + N))
      (C * Real.exp t * Real.exp (-(c - t)) ^ N * (1 - Real.exp (-(c - t)))⁻¹ +
        C * Real.exp (-t) ^ N * (((N : ℝ) + 2) * (1 - Real.exp (-t))⁻¹ +
          Real.exp (-t) / (1 - Real.exp (-t)) ^ 2)) := by
    refine ((hs1.mul_left (C * Real.exp t * Real.exp (-(c - t)) ^ N)).add
      (((hs.mul_left ((N : ℝ) + 2)).add hns).mul_left (C * Real.exp (-t) ^ N))).congr_fun
      fun n => ?_
    rw [pow_add, pow_add, Nat.cast_add]
    ring
  have h0 : ∀ n : ℕ, 0 ≤ C * Real.exp t * Real.exp (-(c - t)) ^ (n + N) := fun n => by positivity
  have h0' : ∀ n : ℕ, 0 ≤ C * (((n + N : ℕ) : ℝ) + 2) * Real.exp (-t) ^ (n + N) :=
    fun n => by positivity
  simp only [← ENNReal.ofReal_add (h0 _) (h0' _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => add_nonneg (h0 n) (h0' n)) hsum.summable,
    hsum.tsum_eq]

/-- A measure with the two bounds of (9.3) [disp:density:3] has a finite heat trace at `0 < t < c`,
and the part outside `[-S, S]` is small, uniformly in the measure. -/
theorem tail_exp_le {c C t : ℝ} (ht : 0 < t) (htc : t < c) :
    (∃ K : ℝ, ∀ μ : Measure ℝ,
      (∀ s : ℝ, 1 ≤ s → μ (Set.Iic (-s)) ≤ ENNReal.ofReal (C * Real.exp (-(c * s)))) →
      (∀ w : ℝ, 0 ≤ w → μ (Set.Iic w) ≤ ENNReal.ofReal (C * (1 + w))) →
        ∫⁻ v, ENNReal.ofReal (Real.exp (-(t * v))) ∂μ ≤ ENNReal.ofReal K) ∧
    ∀ ε : ℝ, 0 < ε → ∃ S : ℝ, 0 < S ∧ ∀ μ : Measure ℝ,
      (∀ s : ℝ, 1 ≤ s → μ (Set.Iic (-s)) ≤ ENNReal.ofReal (C * Real.exp (-(c * s)))) →
      (∀ w : ℝ, 0 ≤ w → μ (Set.Iic w) ≤ ENNReal.ofReal (C * (1 + w))) →
        ∫⁻ v in {v | S ≤ |v|}, ENNReal.ofReal (Real.exp (-(t * v))) ∂μ ≤ ENNReal.ofReal ε := by
  obtain ⟨T, hT, hfar⟩ := trace_far (C := max C 0) (le_max_right _ _) ht htc
  have weaken : ∀ μ : Measure ℝ,
      (∀ s : ℝ, 1 ≤ s → μ (Set.Iic (-s)) ≤ ENNReal.ofReal (C * Real.exp (-(c * s)))) →
      (∀ w : ℝ, 0 ≤ w → μ (Set.Iic w) ≤ ENNReal.ofReal (C * (1 + w))) →
      ∀ (N : ℕ) (A : Set ℝ), (∀ v ∈ A, (v ≤ 0 → (N : ℝ) ≤ -v) ∧ (0 < v → (N : ℝ) < v)) →
        ∫⁻ v in A, ENNReal.ofReal (Real.exp (-(t * v))) ∂μ ≤ ENNReal.ofReal (T N) := by
    intro μ h1 h2 N A hA
    refine hfar μ (fun s hs => ?_) (fun w hw => ?_) N A hA
    · exact (h1 s hs).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    · exact (h2 w hw).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
  refine ⟨⟨T 0, fun μ h1 h2 => ?_⟩, fun ε hε => ?_⟩
  · rw [← setLIntegral_univ]
    refine weaken μ h1 h2 0 Set.univ fun v _ => ⟨fun hv => ?_, fun hv => ?_⟩
    · simpa using hv
    · simpa using hv
  · obtain ⟨N, hN⟩ := (hT.eventually_lt_const hε).exists
    refine ⟨(N : ℝ) + 1, by positivity, fun μ h1 h2 => ?_⟩
    refine (weaken μ h1 h2 N _ fun v (hv : (N : ℝ) + 1 ≤ |v|) => ?_).trans
      (ENNReal.ofReal_le_ofReal hN.le)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [abs_of_nonpos h] at hv
      linarith
    · rw [abs_of_pos h] at hv
      linarith

/-! ### Heat traces -/

/-- The heat traces are bounded at every fixed `0 < t < t₀`, with uniformly negligible tails, on
tori of scaled side at least `r₀` and on the plane, §9.1 [ss:density:1]. -/
theorem heatTrace_bounds : ∃ t₀ r₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
    (∃ K : ℝ, ∀ (sg h : ℝ) (X : Space), IsEdgeSign sg → 0 < h → h ≤ 1 → X.SideGE (r₀ / h) →
      heatTrace X sg h t ≤ ENNReal.ofReal K) ∧
    ∀ ε : ℝ, 0 < ε → ∃ S : ℝ, 0 < S ∧ ∀ (sg h : ℝ) (X : Space), IsEdgeSign sg → 0 < h → h ≤ 1 →
      X.SideGE (r₀ / h) →
        edgeTotal X sg h ({v | S ≤ |v|}.indicator fun v => ENNReal.ofReal (Real.exp (-(t * v)))) ≤
          ENNReal.ofReal ε := by
  obtain ⟨c, C, r₀, hc, -, h⟩ := edge_tail
  refine ⟨c, r₀, hc, fun t ht htc => ?_⟩
  obtain ⟨⟨K, hK⟩, hS⟩ := tail_exp_le (C := C) ht htc
  have key : ∀ (sg x : ℝ) (X : Space), IsEdgeSign sg → 0 < x → x ≤ 1 → X.SideGE (r₀ / x) →
      ∃ μ : Measure ℝ, (∀ f : ℝ → ℝ≥0∞, Measurable f → edgeTotal X sg x f = ∫⁻ v, f v ∂μ) ∧
        (∀ s : ℝ, 1 ≤ s → μ (Set.Iic (-s)) ≤ ENNReal.ofReal (C * Real.exp (-(c * s)))) ∧
        ∀ w : ℝ, 0 ≤ w → μ (Set.Iic w) ≤ ENNReal.ofReal (C * (1 + w)) := by
    intro sg x X hsg hx hx1 hX
    obtain ⟨μ, h1, -, -⟩ := edgeTotal_measure X hsg hx
    have h2 : ∀ w, μ (Set.Iic w) = edgeTotal X sg x ((Set.Iic w).indicator 1) := fun w => by
      rw [h1 _ (trace_half w), lintegral_indicator_one measurableSet_Iic]
    obtain ⟨a1, a2⟩ := h sg x X hsg hx hx1 hX
    exact ⟨μ, h1, fun s hs => by rw [h2]; exact a1 s hs, fun w hw => by rw [h2]; exact a2 w hw⟩
  refine ⟨⟨K, fun sg x X hsg hx hx1 hX => ?_⟩, fun ε hε => ?_⟩
  · obtain ⟨μ, h1, a1, a2⟩ := key sg x X hsg hx hx1 hX
    rw [heatTrace, h1 _ (by fun_prop)]
    exact hK μ a1 a2
  · obtain ⟨S, hS0, hS1⟩ := hS ε hε
    refine ⟨S, hS0, fun sg x X hsg hx hx1 hX => ?_⟩
    obtain ⟨μ, h1, a1, a2⟩ := key sg x X hsg hx hx1 hX
    have hm : MeasurableSet {v : ℝ | S ≤ |v|} := measurableSet_le measurable_const (by fun_prop)
    rw [h1 _ (Measurable.indicator (by fun_prop) hm), lintegral_indicator hm]
    exact hS1 μ a1 a2

end AndersonEdge
