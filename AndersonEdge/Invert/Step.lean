module

public import AndersonEdge.Across.Cutoff
public import AndersonEdge.Curve.Torus
public import AndersonEdge.Invert.Perp
public import AndersonEdge.Period.Test
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The deterministic step of the plateau estimate

An eigenvector on a torus whose curve is flat at one half has a small gap: the argument of §69.6
[ss:limit:6] for one matrix and one vector, with the length of the plateau, the tolerance, the side
of the patches, the form bound and the gap as free parameters.
-/

@[expose] public section

open Matrix

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The periodic scaled distance in the max metric from the corner `h x` of the cell of the site `x`
to the point `z`, on the torus of scaled side `l h`, §69.6 [ss:limit:6]. -/
def cornerDist (h : ℝ) (z : ℝ × ℝ) (x : Site l) : ℝ :=
  max ‖((h * x.1.val - z.1 : ℝ) : AddCircle ((l : ℝ) * h))‖
    ‖((h * x.2.val - z.2 : ℝ) : AddCircle ((l : ℝ) * h))‖

/-! ### The distance -/

/-- The cyclic distance is the size of the representative of least absolute value. -/
private theorem step_cyc_abs (a b : ZMod l) : cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The difference of two residues, up to a multiple of `l`, has the size of the cyclic distance. -/
private theorem step_cyc_int (a b : ZMod l) :
    ∃ k : ℤ, |((a.val : ℝ) - b.val) - k * l| = cyclicDist a b := by
  have h1 : (((a.val : ℤ) - b.val : ℤ) : ZMod l) = (((a - b).valMinAbs : ℤ) : ZMod l) := by
    rw [ZMod.coe_valMinAbs]; push_cast; simp
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  refine ⟨-k, ?_⟩
  rw [step_cyc_abs]
  have h2 : ((a.val : ℝ) - b.val) - ((-k : ℤ) : ℝ) * l = (((a - b).valMinAbs : ℤ) : ℝ) := by
    have : ((a - b).valMinAbs : ℤ) = (a.val : ℤ) - b.val + l * k := by linarith
    rw [this]; push_cast; ring
  rw [h2, Nat.cast_natAbs, Int.cast_abs]

/-- In one coordinate the periodic distance changes by at most `h` times the cyclic distance. -/
private theorem step_circle_lip {h : ℝ} (hh : 0 < h) (c : ℝ) (a b : ZMod l) :
    |‖((h * a.val - c : ℝ) : AddCircle ((l : ℝ) * h))‖ -
      ‖((h * b.val - c : ℝ) : AddCircle ((l : ℝ) * h))‖| ≤ h * cyclicDist a b := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← AddCircle.coe_sub]
  obtain ⟨k, hk⟩ := step_cyc_int a b
  have e : ((h * a.val - c - (h * b.val - c) : ℝ) : AddCircle ((l : ℝ) * h)) =
      ((h * (((a.val : ℝ) - b.val) - k * l) : ℝ) : AddCircle ((l : ℝ) * h)) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simp; ring⟩
  rw [e]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hh, hk]
/-- The distance changes by at most `h` along a bond. -/
theorem cornerDist_lip {h : ℝ} (hh : 0 < h) (z : ℝ × ℝ) (x y : Site l) :
    |cornerDist h z x - cornerDist h z y| ≤ h * torusDist x y := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  have h1 := step_circle_lip hh z.1 x.1 y.1
  have h2 := step_circle_lip hh z.2 x.2 y.2
  refine max_le (h1.trans ?_) (h2.trans ?_)
  · gcongr; exact_mod_cast le_max_left _ _
  · gcongr; exact_mod_cast le_max_right _ _

section

open MeasureTheory

/-! ### Whole cells -/

/-- The class of the step_cell of a point. -/
def step_cell (l : ℕ) (h u : ℝ) : ZMod l := (⌊u / h⌋ : ZMod l)

omit [NeZero l] in
/-- The class of the cell is periodic. -/
private theorem step_cell_periodic {h : ℝ} (hh : 0 < h) :
    Function.Periodic (step_cell l h) (l * h) := fun u => by
  unfold step_cell
  rw [add_div, mul_div_cancel_right₀ _ hh.ne', Int.floor_add_natCast]; push_cast; simp

/-- The integral over one period of a function of the class is a sum over the classes. -/
private theorem step_cell_int {h : ℝ} (hh : 0 < h) (φ : ZMod l → ℝ) (a : ℝ) :
    ∫ u in a..a + l * h, φ (step_cell l h u) = h * ∑ i, φ i := by
  have h00 := ((step_cell_periodic hh).comp φ).intervalIntegral_add_eq a 0
  simp only [Function.comp_def, zero_add] at h00
  rw [h00]
  have hp : ∀ k : ℕ, ∀ u ∈ Set.uIoc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h),
      u ≠ ((k + 1 : ℕ) : ℝ) * h → φ (step_cell l h u) = φ (k : ZMod l) := fun k u hu hne => by
    have h0 : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by gcongr; exact Nat.le_succ k
    rw [Set.uIoc_of_le h0] at hu
    have hu2 : u < ((k + 1 : ℕ) : ℝ) * h := lt_of_le_of_ne hu.2 hne
    have : ⌊u / h⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]
      push_cast at hu2 ⊢
      exact ⟨hu.1.le, hu2⟩
    unfold step_cell; rw [this]; simp
  have hae : ∀ k : ℕ, ∀ᵐ u : ℝ ∂volume, u ∈ Set.uIoc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) →
      φ (step_cell l h u) = φ (k : ZMod l) := fun k => by
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ ((k + 1 : ℕ) : ℝ) * h := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with u h1 h2 using hp k u h2 h1
  have hi : ∀ k : ℕ, IntervalIntegrable (fun u => φ (step_cell l h u)) volume ((k : ℝ) * h)
      (((k + 1 : ℕ) : ℝ) * h) := fun k =>
    (intervalIntegrable_const (c := φ (k : ZMod l))).congr_ae (by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hae k] with u h1 h2 using (h1 h2).symm)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := l) fun k _ => hi k
  rw [Nat.cast_zero, zero_mul] at hsum
  rw [← hsum]
  have : ∀ k ∈ Finset.range l, ∫ u in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), φ (step_cell l h u) =
      h * φ (k : ZMod l) := fun k _ => by
    rw [intervalIntegral.integral_congr_ae (hae k), intervalIntegral.integral_const, smul_eq_mul]
    push_cast; ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_nbij' (fun k => (k : ZMod l)) (fun i => i.val) (fun _ _ => Finset.mem_univ _)
    (fun i _ => Finset.mem_range.2 (ZMod.val_lt i)) (fun k hk => ?_) (fun i _ => ?_) fun _ _ => rfl
  · exact ZMod.val_cast_of_lt (Finset.mem_range.1 hk)
  · exact ZMod.natCast_zmod_val i

/-- One step_period of the plane about a point. -/
def step_period (l : ℕ) (h : ℝ) (z : ℝ × ℝ) : Set (ℝ × ℝ) :=
  Set.Ioc (z.1 - l * h / 2) (z.1 - l * h / 2 + l * h) ×ˢ
    Set.Ioc (z.2 - l * h / 2) (z.2 - l * h / 2 + l * h)

/-- A function of the step_cell. -/
def step_onCell (h : ℝ) (φ : Site l → ℝ) (x : ℝ × ℝ) : ℝ :=
  φ (step_cell l h x.1, step_cell l h x.2) / h ^ 2

omit [NeZero l] in
/-- A function of the cell is measurable. -/
private theorem step_onCell_meas (h : ℝ) (φ : Site l → ℝ) : Measurable (step_onCell h φ) := by
  have h1 : Measurable fun p : ℤ × ℤ => φ ((p.1 : ZMod l), (p.2 : ZMod l)) / h ^ 2 :=
    Measurable.of_discrete
  have h2 : Measurable fun x : ℝ × ℝ => (⌊x.1 / h⌋, ⌊x.2 / h⌋) :=
    (Int.measurable_floor.comp (measurable_fst.div_const h)).prodMk
      (Int.measurable_floor.comp (measurable_snd.div_const h))
  exact h1.comp h2

/-- A function of the cell is integrable on a set of finite measure. -/
private theorem step_onCell_int {h : ℝ} (φ : Site l → ℝ) {S : Set (ℝ × ℝ)} (hS : volume S ≠ ⊤) :
    IntegrableOn (step_onCell h φ) S volume := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hS.lt_top⟩
  refine Integrable.of_bound (step_onCell_meas h φ).aestronglyMeasurable ((∑ x, |φ x|) / h ^ 2)
    (ae_of_all _ fun x => ?_)
  rw [step_onCell, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg h)]
  gcongr
  exact Finset.single_le_sum (f := fun x => |φ x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

/-- One period has finite measure. -/
private theorem step_period_fin (l : ℕ) (h : ℝ) (z : ℝ × ℝ) : volume (step_period l h z) ≠ ⊤ := by
  unfold step_period
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- The integral over one period is the sum over the sites. -/
private theorem step_period_int {h : ℝ} (hh : 0 < h) (φ : Site l → ℝ) (z : ℝ × ℝ) :
    ∫ x in step_period l h z, step_onCell h φ x = ∑ x, φ x := by
  have hi := step_onCell_int (h := h) φ (step_period_fin l h z)
  have hL : ∀ c : ℝ, c ≤ c + l * h := fun c => by
    have : 0 ≤ (l : ℝ) * h := by positivity
    linarith
  unfold step_period at hi ⊢
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi, ← intervalIntegral.integral_of_le (hL _)]
  have e : ∀ u : ℝ, ∫ w in Set.Ioc (z.2 - l * h / 2) (z.2 - l * h / 2 + l * h),
      step_onCell h φ (u, w) = (h * ∑ j, φ (step_cell l h u, j)) / h ^ 2 := fun u => by
    rw [← intervalIntegral.integral_of_le (hL _)]
    simp only [step_onCell]
    rw [intervalIntegral.integral_div, step_cell_int hh fun j => φ (step_cell l h u, j)]
  simp only [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    step_cell_int hh fun i => ∑ j, φ (i, j), Fintype.sum_prod_type]
  field_simp

/-- The corner of the cell of `u` on the circle is that of its class. -/
private theorem step_cell_circle (h u c : ℝ) :
    ((h * (step_cell l h u).val - c : ℝ) : AddCircle ((l : ℝ) * h)) =
      ((h * ⌊u / h⌋ - c : ℝ) : AddCircle ((l : ℝ) * h)) := by
  have h1 : (((step_cell l h u).val : ℤ) : ZMod l) = ((⌊u / h⌋ : ℤ) : ZMod l) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, step_cell]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-k, ?_⟩
  have : (⌊u / h⌋ : ℝ) - (step_cell l h u).val = l * k := by exact_mod_cast hk
  simp only [zsmul_eq_mul]; push_cast
  linear_combination h * this

/-- A point is within `h` of the corner of its cell. -/
private theorem step_cell_floor {h : ℝ} (hh : 0 < h) (u : ℝ) : |h * ⌊u / h⌋ - u| ≤ h := by
  have a := Int.floor_le (u / h)
  have b := Int.lt_floor_add_one (u / h)
  rw [le_div_iff₀ hh] at a
  rw [div_lt_iff₀ hh] at b
  rw [abs_le]; constructor <;> nlinarith

/-- The corner of the cell of `u` is at periodic distance at most `|u - c| + h` from `c`. -/
private theorem step_cell_le {h : ℝ} (hh : 0 < h) (u c : ℝ) :
    ‖((h * (step_cell l h u).val - c : ℝ) : AddCircle ((l : ℝ) * h))‖ ≤ |u - c| + h := by
  rw [step_cell_circle]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  have := abs_add_le (u - c) (h * ⌊u / h⌋ - u)
  rw [Real.norm_eq_abs, show h * (⌊u / h⌋ : ℝ) - c = u - c + (h * ⌊u / h⌋ - u) by ring]
  linarith [step_cell_floor hh u]

/-- Within one period, the distance to `c` is at most the periodic one of the corner plus `h`. -/
private theorem step_cell_ge {h : ℝ} (hh : 0 < h) {u c : ℝ} (hu : |u - c| ≤ l * h / 2) :
    |u - c| ≤ ‖((h * (step_cell l h u).val - c : ℝ) : AddCircle ((l : ℝ) * h))‖ + h := by
  have hl : (0 : ℝ) < l * h := mul_pos (by exact_mod_cast NeZero.pos l) hh
  have h1 := (AddCircle.norm_coe_eq_abs_iff (p := (l : ℝ) * h) (x := u - c) hl.ne').2
    (by rwa [abs_of_pos hl])
  rw [← h1, step_cell_circle]
  have h2 : ((u - c : ℝ) : AddCircle ((l : ℝ) * h)) =
      ((h * ⌊u / h⌋ - c : ℝ) : AddCircle ((l : ℝ) * h)) +
        ((u - h * ⌊u / h⌋ : ℝ) : AddCircle ((l : ℝ) * h)) := by
    rw [← AddCircle.coe_add]; congr 1; ring
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  gcongr
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  rw [Real.norm_eq_abs, abs_sub_comm]; exact step_cell_floor hh u

omit [NeZero l] in
/-- A ball of radius below half of the side lies in one period. -/
private theorem step_ball_period {h t : ℝ} {z x : ℝ × ℝ} (ht' : t < l * h / 2)
    (hx : x ∈ Metric.closedBall z t) : x ∈ step_period l h z := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hx
  have a := abs_le.1 hx.1
  have b := abs_le.1 hx.2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

omit [NeZero l] in
/-- The step density is a function of the cell. -/
private theorem step_fun_sq (h : ℝ) (f : Site l → ℂ) (x : ℝ × ℝ) :
    ‖stepFun h (periodic f) x‖ ^ 2 = step_onCell h (fun y => ‖f y‖ ^ 2) x := by
  rw [stepFun, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl

/-- The mass of a ball is at most that of the cells that meet it. -/
private theorem step_ball_le {h : ℝ} (hh : 0 < h) (f : Site l → ℂ) {t : ℝ}
    (ht' : t < l * h / 2) (z : ℝ × ℝ) :
    ∫ x in Metric.closedBall z t, ‖stepFun h (periodic f) x‖ ^ 2 ≤
      ∑ x with cornerDist h z x ≤ t + h, ‖f x‖ ^ 2 := by
  classical
  simp only [step_fun_sq]
  set φ : Site l → ℝ := fun y => if cornerDist h z y ≤ t + h then ‖f y‖ ^ 2 else 0 with hφ
  have h0 : ∀ x, 0 ≤ step_onCell h φ x := fun x => by
    unfold step_onCell; simp only [hφ]; split_ifs <;> positivity
  have h1 : ∫ x in Metric.closedBall z t, step_onCell h (fun y => ‖f y‖ ^ 2) x =
      ∫ x in Metric.closedBall z t, step_onCell h φ x := by
    refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun x hx => ?_
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hx
    have : cornerDist h z (step_cell l h x.1, step_cell l h x.2) ≤ t + h :=
      max_le ((step_cell_le hh _ _).trans (by linarith [hx.1])) ((step_cell_le hh _ _).trans
        (by linarith [hx.2]))
    simp only [step_onCell, hφ, ite_eq_left this]
  rw [h1, Finset.sum_filter, ← step_period_int hh φ z]
  exact setIntegral_mono_set (step_onCell_int φ (step_period_fin l h z)) (ae_of_all _ h0)
    (ae_of_all _ fun x hx => step_ball_period ht' hx)

/-- The mass of a ball is at least that of the cells inside it. -/
private theorem step_le_ball {h : ℝ} (hh : 0 < h) (f : Site l → ℂ) {t : ℝ} (z : ℝ × ℝ) :
    ∑ x with cornerDist h z x ≤ t - h, ‖f x‖ ^ 2 ≤
      ∫ x in Metric.closedBall z t, ‖stepFun h (periodic f) x‖ ^ 2 := by
  classical
  simp only [step_fun_sq]
  set φ : Site l → ℝ := fun y => if cornerDist h z y ≤ t - h then ‖f y‖ ^ 2 else 0 with hφ
  have hb : volume (Metric.closedBall z t) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hm : MeasurableSet (Metric.closedBall z t) := Metric.isClosed_closedBall.measurableSet
  have h0 : ∀ x, 0 ≤ step_onCell h (fun y => ‖f y‖ ^ 2) x := fun x => by
    unfold step_onCell; positivity
  rw [Finset.sum_filter, ← step_period_int hh φ z,
    ← integral_indicator (show MeasurableSet (step_period l h z) from
      measurableSet_Ioc.prod measurableSet_Ioc), ← integral_indicator hm]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
    ((step_onCell_int (fun y => ‖f y‖ ^ 2) hb).integrable_indicator hm) (ae_of_all _ fun x => ?_)
  · refine Set.indicator_nonneg (fun x _ => ?_) x
    unfold step_onCell; simp only [hφ]; split_ifs <;> positivity
  · by_cases hx : x ∈ step_period l h z
    swap
    · rw [Set.indicator_of_notMem hx]; exact Set.indicator_nonneg (fun x _ => h0 x) x
    rw [Set.indicator_of_mem hx]
    by_cases hd : cornerDist h z (step_cell l h x.1, step_cell l h x.2) ≤ t - h
    · have hd1 := (le_max_left _ _).trans hd
      have hd2 := (le_max_right _ _).trans hd
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hx
      have c1 := step_cell_ge (l := l) hh (u := x.1) (c := z.1)
        (abs_le.2 ⟨by linarith, by linarith⟩)
      have c2 := step_cell_ge (l := l) hh (u := x.2) (c := z.2)
        (abs_le.2 ⟨by linarith, by linarith⟩)
      have : x ∈ Metric.closedBall z t := by
        rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨c1.trans (by linarith), c2.trans (by linarith)⟩
      rw [Set.indicator_of_mem this]
      simp only [step_onCell, hφ, ite_eq_left hd]; exact le_rfl
    · have : step_onCell h φ x = 0 := by simp only [step_onCell, hφ, ite_eq_right hd, zero_div]
      rw [this]; exact Set.indicator_nonneg (fun x _ => h0 x) x

/-- The mass function of §69.3 [ss:limit:3] at a radius below half of the side against the masses of
whole cells: a maximizing ball exists, "use a maximizing ball at `t`", and "the cell thickness is
negligible in the two buffers", §69.6 [ss:limit:6]. -/
theorem torusMass_cells {h : ℝ} (hh : 0 < h) (f : Site l → ℂ) {t : ℝ}
    (ht' : t < l * h / 2) :
    (∃ z : ℝ × ℝ, torusMass h f t ≤ ∑ x with cornerDist h z x ≤ t + h, ‖f x‖ ^ 2) ∧
      ∀ z : ℝ × ℝ, ∑ x with cornerDist h z x ≤ t - h, ‖f x‖ ^ 2 ≤ torusMass h f t := by
  have e : torusMass h f t = ⨆ z : ℝ × ℝ, ∫ x in Metric.closedBall z t,
      ‖stepFun h (periodic f) x‖ ^ 2 := by
    unfold torusMass boxMass; rw [min_eq_left ht'.le]
  rw [e]
  constructor
  · have hf : (Set.range fun z : ℝ × ℝ => Finset.univ.filter fun x : Site l =>
        cornerDist h z x ≤ t + h).Finite := Set.toFinite _
    obtain ⟨S, ⟨z, hz⟩, hS⟩ := hf.exists_maximalFor (fun S => ∑ x ∈ S, ‖f x‖ ^ 2) _
      (Set.range_nonempty _)
    refine ⟨z, ciSup_le fun w => (step_ball_le hh f ht' w).trans ?_⟩
    subst hz
    rcases le_total (∑ x ∈ Finset.univ.filter fun x : Site l => cornerDist h w x ≤ t + h, ‖f x‖ ^ 2)
      (∑ x ∈ Finset.univ.filter fun x : Site l => cornerDist h z x ≤ t + h, ‖f x‖ ^ 2) with h1 | h1
    · exact h1
    · exact hS ⟨w, rfl⟩ h1
  · intro z
    refine (step_le_ball hh f z).trans (le_ciSup
      (f := fun z : ℝ × ℝ => ∫ x in Metric.closedBall z t,
        ‖stepFun h (periodic f) x‖ ^ 2) ⟨∑ x, ‖f x‖ ^ 2, ?_⟩ z)
    rintro _ ⟨w, rfl⟩
    exact (step_ball_le hh f ht' w).trans (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)

end

/-! ### The cutoff -/

/-- The cutoff in the distance to a point of the plane. -/
def step_clip (t η : ℝ) (d : ℝ) : ℝ := max 0 (min 1 ((t + 2 * η / 3 - d) / (η / 3)))

/-- The cutoff has values in `[0, 1]`. -/
private theorem step_clip_mem (t η d : ℝ) : 0 ≤ step_clip t η d ∧ step_clip t η d ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The cutoff is one up to `t + η / 3`. -/
private theorem step_clip_one {t η d : ℝ} (hη : 0 < η) (h : d ≤ t + η / 3) :
    step_clip t η d = 1 := by
  unfold step_clip
  rw [min_eq_left ((one_le_div (by positivity)).2 (by linarith)), max_eq_right zero_le_one]

/-- The cutoff is zero from `t + 2 η / 3` on. -/
private theorem step_clip_zero {t η d : ℝ} (hη : 0 < η) (h : t + 2 * η / 3 ≤ d) :
    step_clip t η d = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by positivity)))

/-- The cutoff has slope `3 / η`. -/
private theorem step_clip_lip {t η : ℝ} (hη : 0 < η) (d d' : ℝ) :
    |step_clip t η d - step_clip t η d'| ≤ 3 / η * |d - d'| := by
  have lip : LipschitzWith 1 fun t : ℝ => max 0 (min 1 t) :=
    (LipschitzWith.id.const_min 1).const_max 0
  have := lip.dist_le_mul ((t + 2 * η / 3 - d) / (η / 3)) ((t + 2 * η / 3 - d') / (η / 3))
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div,
    abs_of_pos (show 0 < η / 3 by positivity),
    show t + 2 * η / 3 - d - (t + 2 * η / 3 - d') = -(d - d') by ring, abs_neg] at this
  exact this.trans (le_of_eq (by field_simp))
/-! ### The matrix and the norms -/

omit [NeZero l] in
/-- The max distance of the torus is symmetric. -/
private theorem step_dist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- A bond has length at most one in the max distance. -/
private theorem step_hop_dist {x y : Site l} (h : hopping l x y ≠ 0) : torusDist x y ≤ 1 := by
  have h1 : (1 : ZMod l).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have hp : ∀ a : ZMod l, cyclicDist (a + 1) a ≤ 1 := fun a =>
    (min_le_left _ _).trans (by rwa [add_sub_cancel_left])
  have hm : ∀ a : ZMod l, cyclicDist (a - 1) a ≤ 1 := fun a =>
    (min_le_right _ _).trans (by rwa [sub_sub_cancel])
  have h0 : ∀ a : ZMod l, cyclicDist a a ≤ 1 := fun a => by simp [cyclicDist]
  have hy : y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1) := by
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨c1, c2, c3, c4⟩ := hc
    exact h (by simp [hopping, c1, c2, c3, c4])
  rw [step_dist_comm]
  rcases hy with rfl | rfl | rfl | rfl <;> refine max_le ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero,
      hp, hm, h0]

/-- The matrix with the energy moved to `a`. -/
private theorem step_energy (sg h a : ℝ) (hh : 0 < h) (V : Site l → ℝ) :
    torusK sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0 - h ^ 2 * a) V =
      scaledK sg h 0 V - (a : ℂ) • 1 := by
  have e : (invDisorder h : ℂ) * ((h ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, invDisorder, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  unfold scaledK torusK
  push_cast at e ⊢
  have : (invDisorder h : ℂ) • (((h : ℂ) ^ 2 * a) • (1 : Matrix (Site l) (Site l) ℂ)) =
      (a : ℂ) • 1 := by rw [smul_smul, ← mul_assoc, e, one_mul]
  rw [← this, ← smul_sub, sub_smul _ ((h : ℂ) ^ 2 * a), sub_right_comm]

/-- A multiple of the identity does not change the commutator. -/
private theorem step_comm_shift {n : Type*} [DecidableEq n] (K : Matrix n n ℂ) (a : ℂ)
    (χ : n → ℝ) :
    cutComm (K - a • 1) χ = cutComm K χ := by
  ext x y
  simp only [cutComm, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : x = y
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

/-- The square of the norm on a set is the mass of the set. -/
private theorem step_vecOn_sq {n : Type*} (ψ : n → ℂ) (S : Finset n) :
    vecOn ψ S ^ 2 = ∑ x ∈ S, ‖ψ x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

/-- The norm on a set is monotone in the set. -/
private theorem step_vecOn_mono {n : Type*} (ψ : n → ℂ) {S T : Finset n} (h : S ⊆ T) :
    vecOn ψ S ≤ vecOn ψ T :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity)

/-! ### The estimate -/

/-- **The deterministic step of (69.7) [disp:limit:7],** §69.6 [ss:limit:6], for one matrix and one
vector. A unit eigenvector `f` at `a` whose curve rises from `1/2 - 2ε` to at most `1/2 + 2ε` over
the length `η`, with a form of `K - a` bounded below by `-W` on the balls of scaled radius `s`, and
all other eigenvalues at distance at least `γ`: the display `‖z‖² = ⟨g, [K, χ] f⟩ ≤ C √ε` with the
costs of the slope `1/η`, of the patch side `s`, of the form and of the gap. From (68.4)
[disp:lower:3]. -/
theorem flat_step : ∃ C : ℝ, 0 < C ∧ ∀ sg h s W a γ ε t η : ℝ, IsEdgeSign sg → 0 < h →
    20 * h ≤ s → s ≤ 1 → s + 3 * h ≤ η / 3 → 1 ≤ W → 0 < γ → 0 ≤ ε → ε ≤ 1 / 12 → 0 ≤ t →
    ∀ (l : ℕ) [NeZero l], 4 * ⌈s / h⌉₊ + 2 ≤ l → ∀ (V : Site l → ℝ) (f : Site l → ℂ),
    ∑ x, ‖f x‖ ^ 2 = 1 → scaledK sg h 0 V *ᵥ f = (a : ℂ) • f →
    1 / 2 - 2 * ε ≤ (torusCurve h f).fn t → (torusCurve h f).fn (t + η) ≤ 1 / 2 + 2 * ε →
    (∀ x, FormGE (scaledK sg h a V) W (tball x ⌈s / h⌉₊)) →
    ∀ hK : (scaledK sg h 0 V).IsHermitian,
    (∀ i j, |hK.eigenvalues i - a| < γ → |hK.eigenvalues j - a| < γ → i = j) →
      (1 / 2 - 2 * ε) ^ 2 ≤ C * (W / (η * s)) * (1 + 1 / γ) * Real.sqrt ε := by
  obtain ⟨C, hC, HC⟩ := cutoff_comm_le
  refine ⟨3 * C, by positivity, ?_⟩
  intro sg h s W a γ ε t η hsg hh hs hs1 hsη hW hγ hε hε' ht l _ hl V f hf hKf hlo hhi hF hK hu
  have hs0 : 0 < s := by linarith
  have hη : 0 < η := by linarith
  have hW0 : 0 < W := by linarith
  rw [torusCurve_fn hh hf ht] at hlo
  rw [torusCurve_fn hh hf (by linarith)] at hhi
  obtain ⟨-, -, -, hone⟩ := torusMass_spec hh hf
  have hside : t + η < l * h / 2 := by
    by_contra hc
    rw [hone _ (not_lt.1 hc)] at hhi; linarith
  obtain ⟨⟨z, hz⟩, -⟩ := torusMass_cells hh f (t := t) (by linarith)
  have hz' := (torusMass_cells hh f hside).2 z
  set d := cornerDist h z with hd
  set K := scaledK sg h 0 V with hKd
  set χ : Site l → ℝ := fun x => step_clip t η (d x) with hχ
  classical
  have hsplit : ∀ r : ℝ, (∑ x with d x ≤ r, ‖f x‖ ^ 2) + ∑ x with ¬d x ≤ r, ‖f x‖ ^ 2 = 1 :=
      fun r => by
    rw [Finset.sum_filter_add_sum_filter_not, hf]
  have hle : ∀ (p q : Site l → Prop) [DecidablePred p] [DecidablePred q], (∀ x, p x → q x) →
      ∑ x with p x, ‖f x‖ ^ 2 ≤ ∑ x with q x, ‖f x‖ ^ 2 := fun p q _ _ hpq =>
    Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hpq x hx)
      fun _ _ _ => by positivity
  have m1 : 1 / 2 - 2 * ε ≤ ∑ x with χ x = 1, ‖f x‖ ^ 2 :=
    (hlo.trans hz).trans (hle _ _ fun x hx => step_clip_one hη (by linarith))
  have m0 : 1 / 2 - 2 * ε ≤ ∑ x with χ x = 0, ‖f x‖ ^ 2 := by
    have a1 := hsplit (t + η - h)
    have a2 : ∑ x with ¬d x ≤ t + η - h, ‖f x‖ ^ 2 ≤ ∑ x with χ x = 0, ‖f x‖ ^ 2 :=
      hle (fun x => ¬d x ≤ t + η - h) (fun x => χ x = 0) fun x hx =>
        step_clip_zero hη (by
          have h1 : t + η - h < d x := not_le.1 hx
          linarith)
    have a3 : ∑ x with d x ≤ t + η - h, ‖f x‖ ^ 2 ≤ torusMass h f (t + η) := hz'
    linarith
  obtain ⟨zo, zl, zu⟩ := perpCut_spec hf (χ := χ) (fun x => step_clip_mem _ _ _) (by linarith)
    m1 m0
  obtain ⟨g, hg, hgn⟩ := perp_inverse hK hγ hf hKf hu zo
  have hp := perp_pairing hK hKf hg
  set P : Finset (Site l) := Finset.univ.filter fun x => t + h < d x ∧ d x ≤ t + η - h with hP
  have vf : vecOn f P ≤ 2 * Real.sqrt ε := by
    have : vecOn f P ^ 2 ≤ (2 * Real.sqrt ε) ^ 2 := by
      rw [step_vecOn_sq, mul_pow, Real.sq_sqrt hε]
      have b1 := hsplit (t + h)
      have b2 := hsplit (t + η - h)
      have b3 : (∑ x with d x ≤ t + h, ‖f x‖ ^ 2) + ∑ x ∈ P, ‖f x‖ ^ 2 ≤
          ∑ x with d x ≤ t + η - h, ‖f x‖ ^ 2 := by
        have hdj : Disjoint (Finset.univ.filter fun x => d x ≤ t + h) P := by
          rw [hP, Finset.disjoint_filter]; intro x _ h1 h2; linarith [h2.1]
        rw [← Finset.sum_disjUnion hdj]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => by positivity
        rw [Finset.mem_disjUnion] at hx
        simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with hx | hx
        · linarith
        · exact hx.2
      linarith
    exact le_of_sq_le_sq this (by positivity)
  set K' := torusK sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0 - h ^ 2 * a) V with hK'
  have eK : K' = K - (a : ℂ) • 1 := step_energy sg h a hh V
  have eKv : ∀ y : Site l → ℂ, K' *ᵥ y = K *ᵥ y - (a : ℂ) • y := fun y => by
    rw [eK, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have eS : scaledK sg h a V = K' := by
    rw [hK', mul_zero, sub_zero, scaledK]
  have comm := HC sg h s (3 / η) W (shiftedEdge h - h ^ 2 * 0 - h ^ 2 * a) hsg hh hs hs1
    (by positivity) hW l hl V χ P (fun x y hxy => by
      refine (step_clip_lip hη _ _).trans ?_
      have c1 := cornerDist_lip hh z x y
      have c2 := step_hop_dist hxy
      have c3 : (torusDist x y : ℝ) ≤ 1 := by exact_mod_cast c2
      have : |d x - d y| ≤ h := c1.trans (by nlinarith)
      gcongr) (fun x y hxy hne => by
      refine ⟨fun w hw => ?_, by have := hF x; rw [eS] at this; exact this⟩
      have c1 := abs_le.1 (cornerDist_lip hh z x y)
      have c2 := step_hop_dist hxy
      have c3 : (torusDist x y : ℝ) ≤ 1 := by exact_mod_cast c2
      have c4 : h * torusDist x y ≤ h := by nlinarith
      have c5 : torusDist w x ≤ ⌈s / h⌉₊ := by simpa [tball] using hw
      have c6 : h * torusDist w x < s + h := by
        have : (torusDist w x : ℝ) < s / h + 1 := lt_of_le_of_lt (by exact_mod_cast c5)
          (Nat.ceil_lt_add_one (by positivity))
        calc h * (torusDist w x : ℝ) < h * (s / h + 1) := by gcongr
          _ = s + h := by field_simp
      have c7 := abs_le.1 (cornerDist_lip hh z w x)
      change -(h * _) ≤ d w - d x ∧ d w - d x ≤ _ at c7
      change -(h * _) ≤ d x - d y ∧ d x - d y ≤ _ at c1
      have c8 : t + η / 3 - h ≤ d x := by
        by_contra hc
        have hc := not_le.1 hc
        exact hne ((step_clip_one hη (by linarith)).trans
          (step_clip_one hη (by linarith [c1.1])).symm)
      have c9 : d x ≤ t + 2 * η / 3 + h := by
        by_contra hc
        have hc := not_le.1 hc
        exact hne ((step_clip_zero hη (by linarith)).trans
          (step_clip_zero hη (by linarith [c1.2])).symm)
      rw [hP, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by linarith [c7.1], by linarith [c7.2]⟩)
  have hc := comm f g
  have vz : vecOn (K' *ᵥ f) P = 0 := by
    rw [eKv, hKf, sub_self]; simp [vecOn]
  rw [vz, add_zero, eKv, hg, ← hK', eK, step_comm_shift, ← hp] at hc
  have g1 : vecOn g P ≤ 1 / 2 / γ := (step_vecOn_mono g (Finset.subset_univ P)).trans
    (hgn.trans (by gcongr))
  have g2 : vecOn (perpCut χ f) P ≤ 1 / 2 := (step_vecOn_mono _ (Finset.subset_univ P)).trans zu
  have g0 : 0 ≤ vecOn g P := Real.sqrt_nonneg _
  have g0' : 0 ≤ vecOn (perpCut χ f) P := Real.sqrt_nonneg _
  calc (1 / 2 - 2 * ε) ^ 2 ≤ vecOn (perpCut χ f) Finset.univ ^ 2 :=
        pow_le_pow_left₀ (by linarith) zl 2
    _ ≤ C * (3 / η / s) * W * (vecOn g P + vecOn (perpCut χ f) P) * vecOn f P := hc
    _ ≤ C * (3 / η / s) * W * (1 / 2 / γ + 1 / 2) * (2 * Real.sqrt ε) := by
        have : 0 ≤ C * (3 / η / s) * W := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add g1 g2) this) vf
          (Real.sqrt_nonneg _) (by positivity)
    _ = 3 * C * (W / (η * s)) * (1 + 1 / γ) * Real.sqrt ε := by field_simp; ring

end AndersonEdge
