module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# The bounded-Lipschitz distance of finite measures

"In this distance both the sup norm and the Lipschitz constant are bounded by one",
§69.4 [ss:limit:4], with the bound for neighbourhoods of closed sets that §§69.5 and 69.6 read.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace AndersonEdge

variable {X : Type*} [MetricSpace X]

/-- The tests of the bounded-Lipschitz distance: sup norm and Lipschitz constant at most one,
§69.4 [ss:limit:4]. -/
structure IsBLTest (G : X → ℝ) : Prop where
  /-- The test is bounded by one. -/
  bound : ∀ x, |G x| ≤ 1
  /-- The test has Lipschitz constant at most one. -/
  lip : LipschitzWith 1 G

/-- A constant of absolute value at most one is a test. -/
private theorem blDist_const_test {c : ℝ} (hc : |c| ≤ 1) : IsBLTest fun _ : X => c :=
  ⟨fun _ => hc, (LipschitzWith.const c).weaken zero_le_one⟩

variable [MeasurableSpace X] [BorelSpace X]

/-- The bounded-Lipschitz distance `d_BL(μ, ν)` of (69.5) [disp:limit:5]: the supremum of
`|∫ G dμ - ∫ G dν|` over the tests with sup norm and Lipschitz constant at most one. -/
def blDist (μ ν : Measure X) : ℝ :=
  ⨆ G : {G : X → ℝ // IsBLTest G}, |∫ x, G.val x ∂μ - ∫ x, G.val x ∂ν|

/-- A test is integrable for a finite measure. -/
private theorem blDist_integrable {G : X → ℝ} (hG : IsBLTest G) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable G μ :=
  Integrable.of_bound hG.lip.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hG.bound x)

omit [BorelSpace X] in
/-- The differences over all tests are bounded by the sum of the masses. -/
private theorem blDist_bddAbove (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove (Set.range fun G : {G : X → ℝ // IsBLTest G} =>
      |∫ x, G.val x ∂μ - ∫ x, G.val x ∂ν|) := by
  refine ⟨1 * μ.real Set.univ + 1 * ν.real Set.univ, ?_⟩
  rintro _ ⟨G, rfl⟩
  have h : ∀ (κ : Measure X) [IsFiniteMeasure κ], |∫ x, G.val x ∂κ| ≤ 1 * κ.real Set.univ :=
    fun κ _ => by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const
        (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using G.property.bound x)
  exact (abs_sub _ _).trans (add_le_add (h μ) (h ν))

-- the statement takes `[BorelSpace X]` from the section, the proof does not read it
set_option linter.unusedSectionVars false in
/-- For finite measures a bound of the distance is a bound for every test. -/
theorem blDist_le_iff (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ} :
    blDist μ ν ≤ ε ↔ ∀ G : X → ℝ, IsBLTest G → |∫ x, G x ∂μ - ∫ x, G x ∂ν| ≤ ε := by
  refine ⟨fun h G hG => (le_ciSup (blDist_bddAbove μ ν) ⟨G, hG⟩).trans h, fun h => ?_⟩
  have : Nonempty {G : X → ℝ // IsBLTest G} :=
    ⟨⟨_, blDist_const_test (c := 0) (by norm_num)⟩⟩
  exact ciSup_le fun G => h G.val G.property

omit [BorelSpace X] in
/-- The distance is not negative. -/
private theorem blDist_nonneg (μ ν : Measure X) : 0 ≤ blDist μ ν :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- Two finite measures with equal integrals of all tests agree on closed sets. -/
private theorem blDist_closed_eq (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ G : X → ℝ, IsBLTest G → ∫ x, G x ∂μ = ∫ x, G x ∂ν) {F : Set X} (hF : IsClosed F) :
    μ F = ν F := by
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have δpos : ∀ n, 0 < δ n := fun n => Nat.one_div_pos_of_nat
  have δle : ∀ n, δ n ≤ 1 := fun n => by
    refine (div_le_one (by positivity)).2 ?_
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have δlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have eq : ∀ n, ∫ x, (thickenedIndicator (δpos n) F x : ℝ) ∂μ =
      ∫ x, (thickenedIndicator (δpos n) F x : ℝ) ∂ν := fun n => by
    have test : IsBLTest fun x => δ n * (thickenedIndicator (δpos n) F x : ℝ) := by
      refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      · have one : (thickenedIndicator (δpos n) F x : ℝ) ≤ 1 := by
          exact_mod_cast thickenedIndicator_le_one (δpos n) F x
        rw [abs_of_nonneg (mul_nonneg (δpos n).le (NNReal.coe_nonneg _))]
        exact (mul_le_mul (δle n) one (NNReal.coe_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · have l := (lipschitzWith_thickenedIndicator (δpos n) F).dist_le_mul x y
        rw [NNReal.coe_inv, Real.coe_toNNReal _ (δpos n).le, NNReal.dist_eq] at l
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (δpos n), NNReal.coe_one, one_mul]
        refine (mul_le_mul_of_nonneg_left l (δpos n).le).trans_eq ?_
        rw [mul_inv_cancel_left₀ (δpos n).ne']
    have := h _ test
    rw [integral_const_mul, integral_const_mul] at this
    exact mul_left_cancel₀ (δpos n).ne' this
  have lμ := tendsto_integral_thickenedIndicator_of_isClosed μ hF δpos δlim
  have lν := tendsto_integral_thickenedIndicator_of_isClosed ν hF δpos δlim
  simp only [eq] at lμ
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ F) (measure_ne_top ν F)).1
    (tendsto_nhds_unique lμ lν)

/-- The distance is symmetric, satisfies the triangle inequality, and vanishes only for equal
finite measures. -/
theorem blDist_metric (μ ν ρ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure ρ] : 0 ≤ blDist μ ν ∧ blDist μ ν = blDist ν μ ∧
      blDist μ ρ ≤ blDist μ ν + blDist ν ρ ∧ (blDist μ ν = 0 → μ = ν) := by
  refine ⟨blDist_nonneg μ ν, iSup_congr fun G => abs_sub_comm _ _, ?_, fun h0 => ?_⟩
  · exact (blDist_le_iff μ ρ).2 fun G hG => (abs_sub_le _ _ _).trans
      (add_le_add ((blDist_le_iff μ ν).1 le_rfl G hG) ((blDist_le_iff ν ρ).1 le_rfl G hG))
  · have eq : ∀ G : X → ℝ, IsBLTest G → ∫ x, G x ∂μ = ∫ x, G x ∂ν := fun G hG =>
      sub_eq_zero.1 (abs_nonpos_iff.1 ((blDist_le_iff μ ν).1 h0.le G hG))
    refine ext_of_generate_finite {F : Set X | IsClosed F}
      (by rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed])
      isPiSystem_isClosed (fun F hF => blDist_closed_eq μ ν eq hF)
      (blDist_closed_eq μ ν eq isClosed_univ)

/-- Closed sets and their neighbourhoods: "Lipschitz neighborhoods of closed sets",
§69.5 [ss:limit:5], used again for the plateaus in §69.6 [ss:limit:6]. -/
theorem measure_le_thickening (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {S : Set X}
    (hS : IsClosed S) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    μ.real S ≤ ν.real (Metric.thickening r S) + blDist μ ν / r := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [measureReal_empty]
    exact add_nonneg measureReal_nonneg (div_nonneg (blDist_nonneg μ ν) hr.le)
  let G : X → ℝ := fun x => max (r - Metric.infDist x S) 0
  have G0 : ∀ x, 0 ≤ G x := fun x => le_max_right _ _
  have Gr : ∀ x, G x ≤ r := fun x =>
    max_le (sub_le_self r Metric.infDist_nonneg) hr.le
  have test : IsBLTest G := by
    refine ⟨fun x => ?_, ?_⟩
    · rw [abs_of_nonneg (G0 x)]
      exact (Gr x).trans hr'
    · have l := ((LipschitzWith.const r).sub (Metric.lipschitz_infDist_pt S)).max_const 0
      rwa [zero_add] at l
  have low : μ.real S * r ≤ ∫ x, G x ∂μ := by
    rw [← smul_eq_mul, ← integral_indicator_const r hS.measurableSet]
    refine integral_mono ((integrable_const r).indicator hS.measurableSet)
      (blDist_integrable test μ) fun x => ?_
    refine Set.indicator_le' (fun y hy => ?_) (fun y _ => G0 y) x
    have : Metric.infDist y S = 0 := Metric.infDist_zero_of_mem hy
    exact (le_max_left (r - Metric.infDist y S) 0).trans' (by rw [this, sub_zero])
  have up : ∫ x, G x ∂ν ≤ ν.real (Metric.thickening r S) * r := by
    have m : MeasurableSet (Metric.thickening r S) := Metric.isOpen_thickening.measurableSet
    rw [← smul_eq_mul, ← integral_indicator_const r m]
    refine integral_mono (blDist_integrable test ν) ((integrable_const r).indicator m) fun x => ?_
    by_cases hx : x ∈ Metric.thickening r S
    · rw [Set.indicator_of_mem hx]
      exact Gr x
    · rw [Set.indicator_of_notMem hx]
      have : r ≤ Metric.infDist x S := by
        rw [Metric.mem_thickening_iff_infDist_lt hne] at hx
        exact not_lt.1 hx
      exact max_le (sub_nonpos.2 this) le_rfl
  have d := (le_abs_self _).trans ((blDist_le_iff μ ν).1 le_rfl G test)
  rw [← sub_le_iff_le_add', le_div_iff₀ hr, sub_mul]
  linarith

end AndersonEdge
