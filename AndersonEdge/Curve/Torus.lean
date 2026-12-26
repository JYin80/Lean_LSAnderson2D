module

public import AndersonEdge.Curve.Space
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The concentration curve of a state on a torus

The curve `F_f` of §69.3 [ss:limit:3] for the step density `h⁻² |f(x)|²` on cells of side `h`, with
periodic balls, its first level against the radius of (2.3) [eq:radius], and its dependence on the
state.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- The largest mass of the step density of `g` in a closed ball of radius `t` in the max metric,
§69.3 [ss:limit:3]. -/
def boxMass (h : ℝ) (g : Plane → ℂ) (t : ℝ) : ℝ :=
  ⨆ z : ℝ × ℝ, ∫ x in Metric.closedBall z t, ‖stepFun h g x‖ ^ 2

/-- The periodic function on the plane of a function on the torus. -/
def periodic {l : ℕ} (ψ : Site l → ℂ) (y : Plane) : ℂ := ψ ((y.1 : ZMod l), (y.2 : ZMod l))

/-- `F_f(t)` on the torus with periodic balls, §69.3 [ss:limit:3]: a ball of radius `t` below half
of the scaled side is a square of the plane, and the ball of radius `lh / 2` is the whole torus. -/
def torusMass {l : ℕ} (h : ℝ) (ψ : Site l → ℂ) (t : ℝ) : ℝ :=
  boxMass h (periodic ψ) (min t (l * h / 2))

variable {l : ℕ} [NeZero l]

/-! ### The cells of one residue class on the line -/

omit [NeZero l] in
/-- The union of the cells of side `h` with index in one class modulo `l` is measurable. -/
private theorem torus_cell_measurable (h : ℝ) (a : ZMod l) :
    MeasurableSet {u : ℝ | (⌊u / h⌋ : ZMod l) = a} :=
  (Int.measurable_floor.comp (measurable_id.div_const h))
    (MeasurableSet.of_discrete (s := {k : ℤ | (k : ZMod l) = a}))

omit [NeZero l] in
/-- The length of a class in an interval grows at most as the length of the interval. -/
private theorem torus_len_increment (h : ℝ) (a : ZMod l) (w : ℝ) {t t' : ℝ} (htt : t ≤ t') :
    volume.real (Set.Icc (w - t') (w + t') ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = a}) ≤
      volume.real (Set.Icc (w - t) (w + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = a}) +
        2 * (t' - t) := by
  set A : Set ℝ := {u : ℝ | (⌊u / h⌋ : ZMod l) = a}
  have hsub : Set.Icc (w - t') (w + t') ∩ A ⊆
      Set.Icc (w - t) (w + t) ∩ A ∪ (Set.Icc (w - t') (w - t) ∪ Set.Icc (w + t) (w + t')) := by
    rintro u ⟨⟨h1, h2⟩, hA⟩
    rcases le_total u (w - t) with h3 | h3
    · exact Or.inr (Or.inl ⟨h1, h3⟩)
    rcases le_total (w + t) u with h4 | h4
    · exact Or.inr (Or.inr ⟨h4, h2⟩)
    exact Or.inl ⟨⟨h3, h4⟩, hA⟩
  have hfin : volume (Set.Icc (w - t) (w + t) ∩ A ∪
      (Set.Icc (w - t') (w - t) ∪ Set.Icc (w + t) (w + t'))) ≠ ⊤ :=
    measure_union_ne_top (measure_inter_ne_top_of_left_ne_top measure_Icc_lt_top.ne)
      (measure_union_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne)
  have h1 := measureReal_mono hsub hfin
  have h2 := measureReal_union_le (μ := volume) (Set.Icc (w - t) (w + t) ∩ A)
    (Set.Icc (w - t') (w - t) ∪ Set.Icc (w + t) (w + t'))
  have h3 := measureReal_union_le (μ := volume) (Set.Icc (w - t') (w - t))
    (Set.Icc (w + t) (w + t'))
  rw [Real.volume_real_Icc_of_le (by linarith : w - t' ≤ w - t),
    Real.volume_real_Icc_of_le (by linarith : w + t ≤ w + t')] at h3
  linarith

omit [NeZero l] in
/-- The length of a class in an interval is monotone in the radius. -/
private theorem torus_len_mono (h : ℝ) (a : ZMod l) (w : ℝ) {t t' : ℝ} (htt : t ≤ t') :
    volume.real (Set.Icc (w - t) (w + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = a}) ≤
      volume.real (Set.Icc (w - t') (w + t') ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = a}) :=
  measureReal_mono (Set.inter_subset_inter_left _ (Set.Icc_subset_Icc (by linarith) (by linarith)))
    (measure_inter_ne_top_of_left_ne_top measure_Icc_lt_top.ne)

omit [NeZero l] in
/-- The length of a class in an interval is at most the length of the interval. -/
private theorem torus_len_le_diam (h : ℝ) (a : ZMod l) (w : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (Set.Icc (w - t) (w + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = a}) ≤ 2 * t := by
  refine (measureReal_mono Set.inter_subset_left measure_Icc_lt_top.ne).trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- One period of the line contains exactly one cell of each class. -/
private theorem torus_len_period {h : ℝ} (hh : 0 < h) (a : ZMod l) (w : ℝ) :
    volume.real (Set.Icc w (w + l * h) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = a}) = h := by
  set A : Set ℝ := {u : ℝ | (⌊u / h⌋ : ZMod l) = a} with hA
  have hmeas : MeasurableSet A := torus_cell_measurable h a
  have hT : (0 : ℝ) ≤ l * h := mul_nonneg (Nat.cast_nonneg l) hh.le
  have hper : Function.Periodic (A.indicator (1 : ℝ → ℝ)) (l * h) := by
    intro u
    have e : (u + l * h) / h = u / h + (l : ℕ) := by
      rw [add_div, mul_div_cancel_right₀ _ hh.ne']
    have hiff : u + l * h ∈ A ↔ u ∈ A := by
      simp only [hA, Set.mem_ofPred_eq, e, Int.floor_add_natCast, Int.cast_add, Int.cast_natCast,
        ZMod.natCast_self, add_zero]
    by_cases hu : u ∈ A
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hiff.2 hu), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hiff.1 hu)]
  have key : ∀ s : ℝ, ∫ u in s..s + l * h, A.indicator (1 : ℝ → ℝ) u =
      volume.real (Set.Icc s (s + l * h) ∩ A) := by
    intro s
    rw [intervalIntegral.integral_of_le (by linarith), integral_indicator_one hmeas,
      measureReal_restrict_apply hmeas, Set.inter_comm]
    exact measureReal_congr (Ioc_ae_eq_Icc.inter (Filter.EventuallyEqSet.refl _ A))
  have hcell : Set.Ico 0 (l * h) ∩ A = Set.Ico (a.val * h) ((a.val + 1) * h) := by
    have hav : (a.val : ℝ) + 1 ≤ l := by exact_mod_cast ZMod.val_lt a
    ext u
    constructor
    · rintro ⟨⟨h0, h1⟩, hu⟩
      have k0 : 0 ≤ ⌊u / h⌋ := Int.floor_nonneg.2 (div_nonneg h0 hh.le)
      have k1 : ⌊u / h⌋ < (l : ℤ) := by
        rw [Int.floor_lt, div_lt_iff₀ hh]
        exact_mod_cast h1
      have k2 : ⌊u / h⌋ = (a.val : ℤ) := by
        have := ZMod.val_intCast (n := l) ⌊u / h⌋
        rw [hu, Int.emod_eq_of_lt k0 k1] at this
        exact this.symm
      rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh] at k2
      exact_mod_cast k2
    · rintro ⟨h0, h1⟩
      have k : ⌊u / h⌋ = (a.val : ℤ) := by
        rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]
        exact_mod_cast And.intro h0 h1
      refine ⟨⟨(mul_nonneg (Nat.cast_nonneg _) hh.le).trans h0,
        h1.trans_le (mul_le_mul_of_nonneg_right hav hh.le)⟩, ?_⟩
      simp only [hA, Set.mem_ofPred_eq, k, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← key w, hper.intervalIntegral_add_eq w 0, key 0, zero_add,
    ← measureReal_congr (Ico_ae_eq_Icc.inter (Filter.EventuallyEqSet.refl _ A)), hcell,
    Real.volume_real_Ico_of_le (mul_le_mul_of_nonneg_right (by linarith) hh.le)]
  ring

/-- An interval of length at most one period holds a length at most `h` of each class. -/
private theorem torus_len_le_cell {h : ℝ} (hh : 0 < h) (a : ZMod l) (w : ℝ) {t : ℝ}
    (ht : 2 * t ≤ l * h) :
    volume.real (Set.Icc (w - t) (w + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = a}) ≤ h := by
  refine (measureReal_mono (Set.inter_subset_inter_left _ (Set.Icc_subset_Icc le_rfl
    (by linarith : w + t ≤ w - t + l * h)))
    (measure_inter_ne_top_of_left_ne_top measure_Icc_lt_top.ne)).trans_eq ?_
  exact torus_len_period hh a (w - t)

/-- The ball of radius `lh / 2` holds the length `h` of each class. -/
private theorem torus_len_half {h : ℝ} (hh : 0 < h) (a : ZMod l) (w : ℝ) :
    volume.real (Set.Icc (w - l * h / 2) (w + l * h / 2) ∩
      {u : ℝ | (⌊u / h⌋ : ZMod l) = a}) = h := by
  have e : w + l * h / 2 = w - l * h / 2 + l * h := by ring
  rw [e]
  exact torus_len_period hh a _

omit [NeZero l] in
/-- A residue within `n` of `c` in the periodic distance. -/
private theorem torus_cyclic_le (c : ZMod l) (d : ℤ) {n : ℕ} (hd : |d| ≤ n) :
    cyclicDist (c + (d : ZMod l)) c ≤ n := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · rw [Nat.abs_cast] at hd
    have hk : k ≤ n := by exact_mod_cast hd
    refine (min_le_left _ _).trans ?_
    rw [Int.cast_natCast, add_sub_cancel_left, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans hk
  · rw [abs_neg, Nat.abs_cast] at hd
    have hk : k ≤ n := by exact_mod_cast hd
    refine (min_le_right _ _).trans ?_
    rw [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg, sub_sub_cancel, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans hk

/-- The square of half side `h (r + 1/2)` about the centre of a cell holds a whole cell of each
class within periodic distance `r` of the class of that cell. -/
private theorem torus_len_ge {h : ℝ} (hh : 0 < h) (c b : ZMod l) {r : ℕ}
    (hb : cyclicDist b c ≤ r) :
    h ≤ volume.real (Set.Icc (h * (c.val + 1 / 2) - h * (r + 1 / 2))
      (h * (c.val + 1 / 2) + h * (r + 1 / 2)) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = b}) := by
  obtain ⟨k, hk, hkb⟩ : ∃ k : ℤ, |k| ≤ r ∧ (((c.val : ℤ) + k : ℤ) : ZMod l) = b := by
    rcases min_le_iff.1 hb with h1 | h1
    · refine ⟨((b - c).val : ℤ), ?_, ?_⟩
      · rw [Nat.abs_cast]
        exact_mod_cast h1
      · rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, add_sub_cancel]
    · refine ⟨-((c - b).val : ℤ), ?_, ?_⟩
      · rw [abs_neg, Nat.abs_cast]
        exact_mod_cast h1
      · rw [Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, ← sub_eq_add_neg, sub_sub_cancel]
  obtain ⟨hk1, hk2⟩ := abs_le.1 hk
  have r1 : -(r : ℝ) ≤ k := by exact_mod_cast hk1
  have r2 : (k : ℝ) ≤ r := by exact_mod_cast hk2
  have hsub : Set.Ico (h * ((c.val : ℤ) + k : ℤ)) (h * (((c.val : ℤ) + k : ℤ) + 1)) ⊆
      Set.Icc (h * (c.val + 1 / 2) - h * (r + 1 / 2))
        (h * (c.val + 1 / 2) + h * (r + 1 / 2)) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = b} := by
    rintro u ⟨h1, h2⟩
    have hf : ⌊u / h⌋ = (c.val : ℤ) + k := by
      rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh, mul_comm _ h, mul_comm _ h]
      exact ⟨h1, h2⟩
    have e1 : (((c.val : ℤ) + k : ℤ) : ℝ) = (c.val : ℝ) + k := by push_cast; ring
    rw [e1] at h1 h2
    refine ⟨⟨?_, ?_⟩, by rw [Set.mem_ofPred_eq, hf, hkb]⟩
    · nlinarith [mul_le_mul_of_nonneg_left r1 hh.le]
    · nlinarith [mul_le_mul_of_nonneg_left r2 hh.le]
  refine le_trans ?_ (measureReal_mono hsub
    (measure_inter_ne_top_of_left_ne_top measure_Icc_lt_top.ne))
  rw [Real.volume_real_Ico_of_le (mul_le_mul_of_nonneg_left (by linarith) hh.le)]
  exact le_of_eq (by ring)

omit [NeZero l] in
/-- An interval of half length `q ≤ h m` meets only the classes within periodic distance `m` of the
class of the cell at `m` steps from its left end. -/
private theorem torus_len_eq_zero {h : ℝ} (hh : 0 < h) (b : ZMod l) (w : ℝ) {q : ℝ} {m : ℕ}
    (hm : q ≤ h * m) (hb : m < cyclicDist b ((⌊(w - q) / h⌋ + m : ℤ) : ZMod l)) :
    volume.real (Set.Icc (w - q) (w + q) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = b}) = 0 := by
  have he : Set.Icc (w - q) (w + q) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = b} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun u hu => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hu
    have k1 : ⌊(w - q) / h⌋ ≤ ⌊u / h⌋ := Int.floor_le_floor (by gcongr)
    have k2 : ⌊u / h⌋ ≤ ⌊(w - q) / h⌋ + 2 * (m : ℤ) := by
      have e : ⌊(w - q) / h + ((2 * (m : ℤ) : ℤ) : ℝ)⌋ = ⌊(w - q) / h⌋ + 2 * (m : ℤ) :=
        Int.floor_add_intCast _ _
      rw [← e]
      refine Int.floor_le_floor ?_
      rw [div_add' _ _ _ hh.ne']
      refine div_le_div_of_nonneg_right ?_ hh.le
      push_cast
      nlinarith
    have hd : |⌊u / h⌋ - (⌊(w - q) / h⌋ + m)| ≤ (m : ℤ) := abs_le.2 ⟨by omega, by omega⟩
    have hc := torus_cyclic_le ((⌊(w - q) / h⌋ + m : ℤ) : ZMod l) _ hd
    rw [← Int.cast_add, add_sub_cancel, h3] at hc
    exact absurd hc (not_le.2 hb)
  rw [he, measureReal_empty]

/-! ### The mass of a square as a sum over the sites -/

/-- The mass of the periodic step density in a square of the max metric is a sum over the sites of
one period of the products of the two lengths, §69.3 [ss:limit:3]. -/
private theorem torus_box_integral (h : ℝ) (ψ : Site l → ℂ) (z : ℝ × ℝ) (t : ℝ) :
    ∫ x in Metric.closedBall z t, ‖stepFun h (periodic ψ) x‖ ^ 2 =
      ∑ y : Site l, ‖ψ y / (h : ℂ)‖ ^ 2 *
        (volume.real (Set.Icc (z.1 - t) (z.1 + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.1}) *
          volume.real (Set.Icc (z.2 - t) (z.2 + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.2})) := by
  set S : Site l → Set (ℝ × ℝ) := fun y =>
    {u : ℝ | (⌊u / h⌋ : ZMod l) = y.1} ×ˢ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.2} with hS
  have hm : ∀ y, MeasurableSet (S y) := fun y =>
    (torus_cell_measurable h y.1).prod (torus_cell_measurable h y.2)
  have e : (fun x => ‖stepFun h (periodic ψ) x‖ ^ 2) =
      fun x => ∑ y, (S y).indicator (fun _ => ‖ψ y / (h : ℂ)‖ ^ 2) x := by
    funext x
    rw [Finset.sum_eq_single (((⌊x.1 / h⌋ : ZMod l), (⌊x.2 / h⌋ : ZMod l)) : Site l)]
    · rw [Set.indicator_of_mem]
      · simp only [stepFun, periodic]
      · simp only [hS, Set.mem_prod, Set.mem_ofPred_eq, and_self]
    · intro y _ hy
      refine Set.indicator_of_notMem (fun hx => hy ?_) _
      exact Prod.ext hx.1.symm hx.2.symm
    · exact fun hx => absurd (Finset.mem_univ _) hx
  rw [e, integral_finsetSum _ fun y _ =>
    (integrableOn_const measure_closedBall_lt_top.ne).indicator (hm y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hv : volume.real (Metric.closedBall z t ∩ S y) =
      volume.real (Set.Icc (z.1 - t) (z.1 + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.1}) *
        volume.real (Set.Icc (z.2 - t) (z.2 + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.2}) := by
    rw [hS, ← closedBall_prod_same, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc,
      Set.prod_inter_prod, Measure.volume_eq_prod, measureReal_prod_prod]
  rw [setIntegral_indicator (hm y), setIntegral_const, smul_eq_mul, hv, mul_comm]

/-- The largest mass of a square as a supremum of sums over the sites. -/
private theorem torus_boxMass_eq (h : ℝ) (ψ : Site l → ℂ) (t : ℝ) :
    boxMass h (periodic ψ) t = ⨆ z : ℝ × ℝ, ∑ y : Site l, ‖ψ y / (h : ℂ)‖ ^ 2 *
      (volume.real (Set.Icc (z.1 - t) (z.1 + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.1}) *
        volume.real (Set.Icc (z.2 - t) (z.2 + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.2})) := by
  unfold boxMass
  exact iSup_congr fun z => torus_box_integral h ψ z t

/-- A square of half side `t` has mass at most its area times the bound of the density. -/
private theorem torus_square_le (h : ℝ) (ψ : Site l → ℂ) (z : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ y : Site l, ‖ψ y / (h : ℂ)‖ ^ 2 *
      (volume.real (Set.Icc (z.1 - t) (z.1 + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.1}) *
        volume.real (Set.Icc (z.2 - t) (z.2 + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.2})) ≤
      (∑ y : Site l, ‖ψ y / (h : ℂ)‖ ^ 2) * (2 * t * (2 * t)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact mul_le_mul (torus_len_le_diam h y.1 z.1 ht) (torus_len_le_diam h y.2 z.2 ht)
    measureReal_nonneg (by linarith)

/-- The masses of the squares of one radius are bounded over the centres. -/
private theorem torus_bddAbove (h : ℝ) (ψ : Site l → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (Set.range fun z : ℝ × ℝ => ∑ y : Site l, ‖ψ y / (h : ℂ)‖ ^ 2 *
      (volume.real (Set.Icc (z.1 - t) (z.1 + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.1}) *
        volume.real (Set.Icc (z.2 - t) (z.2 + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.2}))) :=
  ⟨_, Set.forall_mem_range.2 fun z => torus_square_le h ψ z ht⟩

/-- The mass of the square about one centre grows with the radius, by at most the area of the ring
times the bound of the density. -/
private theorem torus_sum_step (h : ℝ) (ψ : Site l → ℂ) (z : ℝ × ℝ) {t t' : ℝ} (ht : 0 ≤ t)
    (htt : t ≤ t') :
    (∑ y : Site l, ‖ψ y / (h : ℂ)‖ ^ 2 *
      (volume.real (Set.Icc (z.1 - t) (z.1 + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.1}) *
        volume.real (Set.Icc (z.2 - t) (z.2 + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.2}))) ≤
      (∑ y : Site l, ‖ψ y / (h : ℂ)‖ ^ 2 *
        (volume.real (Set.Icc (z.1 - t') (z.1 + t') ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.1}) *
          volume.real (Set.Icc (z.2 - t') (z.2 + t') ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.2}))) ∧
    (∑ y : Site l, ‖ψ y / (h : ℂ)‖ ^ 2 *
      (volume.real (Set.Icc (z.1 - t') (z.1 + t') ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.1}) *
        volume.real (Set.Icc (z.2 - t') (z.2 + t') ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.2}))) ≤
      (∑ y : Site l, ‖ψ y / (h : ℂ)‖ ^ 2 *
        (volume.real (Set.Icc (z.1 - t) (z.1 + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.1}) *
          volume.real (Set.Icc (z.2 - t) (z.2 + t) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.2}))) +
        (∑ y : Site l, ‖ψ y / (h : ℂ)‖ ^ 2) * (4 * (t' - t) * (t' + t)) := by
  constructor
  · refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact mul_le_mul (torus_len_mono h y.1 z.1 htt) (torus_len_mono h y.2 z.2 htt)
      measureReal_nonneg measureReal_nonneg
  · rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have a1 := torus_len_increment h y.1 z.1 htt
    have b1 := torus_len_increment h y.2 z.2 htt
    have a2 := torus_len_mono h y.1 z.1 htt
    have b2 := torus_len_mono h y.2 z.2 htt
    have a3 := torus_len_le_diam h y.1 z.1 ht
    have b3 := torus_len_le_diam h y.2 z.2 (ht.trans htt)
    have a4 : 0 ≤ volume.real (Set.Icc (z.1 - t) (z.1 + t) ∩
        {u : ℝ | (⌊u / h⌋ : ZMod l) = y.1}) := measureReal_nonneg
    have b4 : 0 ≤ volume.real (Set.Icc (z.2 - t') (z.2 + t') ∩
        {u : ℝ | (⌊u / h⌋ : ZMod l) = y.2}) := measureReal_nonneg
    nlinarith [mul_le_mul (sub_le_iff_le_add'.2 a1) b3 b4 (by linarith : 0 ≤ 2 * (t' - t)),
      mul_le_mul a3 (sub_le_iff_le_add'.2 b1) (sub_nonneg.2 b2) (by linarith : 0 ≤ 2 * t)]

/-- `boxMass` of a periodic density is nondecreasing on `[0, ∞)`, with an increment at most the area
of the ring times the bound of the density, §69.3 [ss:limit:3]. -/
private theorem torus_boxMass_step (h : ℝ) (ψ : Site l → ℂ) {t t' : ℝ} (ht : 0 ≤ t)
    (htt : t ≤ t') :
    boxMass h (periodic ψ) t ≤ boxMass h (periodic ψ) t' ∧
      boxMass h (periodic ψ) t' ≤ boxMass h (periodic ψ) t +
        (∑ y : Site l, ‖ψ y / (h : ℂ)‖ ^ 2) * (4 * (t' - t) * (t' + t)) := by
  rw [torus_boxMass_eq, torus_boxMass_eq]
  constructor
  · exact ciSup_le fun z => (torus_sum_step h ψ z ht htt).1.trans
      (le_ciSup (torus_bddAbove h ψ (ht.trans htt)) z)
  · exact ciSup_le fun z => (torus_sum_step h ψ z ht htt).2.trans
      (add_le_add (le_ciSup (torus_bddAbove h ψ ht) z) le_rfl)

/-- `boxMass` of a periodic density is continuous on `[0, ∞)`, uniformly in the centre. -/
private theorem torus_boxMass_continuousOn (h : ℝ) (ψ : Site l → ℂ) :
    ContinuousOn (boxMass h (periodic ψ)) (Set.Ici 0) := by
  set C : ℝ := ∑ y : Site l, ‖ψ y / (h : ℂ)‖ ^ 2 with hC
  have hb : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      dist (boxMass h (periodic ψ) y) (boxMass h (periodic ψ) x) ≤
        C * (4 * |y - x| * (y + x)) := by
    intro x y hx hy
    rcases le_total x y with hxy | hxy
    · obtain ⟨h1, h2⟩ := torus_boxMass_step h ψ hx hxy
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 hxy)]
      exact sub_le_iff_le_add'.2 h2
    · obtain ⟨h1, h2⟩ := torus_boxMass_step h ψ hy hxy
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hxy), add_comm y x]
      exact sub_le_iff_le_add'.2 h2
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hg : Filter.Tendsto (fun y : ℝ => C * (4 * |y - x| * (y + x)))
      (nhdsWithin x (Set.Ici 0)) (nhds 0) := by
    have : Continuous fun y : ℝ => C * (4 * |y - x| * (y + x)) := by fun_prop
    have h2 := this.tendsto x
    simp only [sub_self, abs_zero, mul_zero, zero_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
    (eventually_nhdsWithin_of_forall fun y hy => hb x y hx hy) hg

/-- The point ball carries no mass. -/
private theorem torus_boxMass_zero (h : ℝ) (ψ : Site l → ℂ) : boxMass h (periodic ψ) 0 = 0 := by
  rw [torus_boxMass_eq]
  refine le_antisymm (ciSup_le fun z => ?_) (le_ciSup_of_le (torus_bddAbove h ψ le_rfl) (0, 0)
    (Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _)
      (mul_nonneg measureReal_nonneg measureReal_nonneg)))
  exact (torus_square_le h ψ z le_rfl).trans_eq (by ring)

/-- The density `h⁻² |f|²` times the area of a cell. -/
private theorem torus_coeff {h : ℝ} (hh : 0 < h) (c : ℂ) :
    ‖c / (h : ℂ)‖ ^ 2 * (h * h) = ‖c‖ ^ 2 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le]
  field_simp

/-- The square of radius `lh / 2` carries the whole mass of one period. -/
private theorem torus_boxMass_full {h : ℝ} (hh : 0 < h) (ψ : Site l → ℂ) :
    boxMass h (periodic ψ) (l * h / 2) = ∑ y, ‖ψ y‖ ^ 2 := by
  have e : ∀ z : ℝ × ℝ, ∑ y : Site l, ‖ψ y / (h : ℂ)‖ ^ 2 *
      (volume.real (Set.Icc (z.1 - l * h / 2) (z.1 + l * h / 2) ∩
          {u : ℝ | (⌊u / h⌋ : ZMod l) = y.1}) *
        volume.real (Set.Icc (z.2 - l * h / 2) (z.2 + l * h / 2) ∩
          {u : ℝ | (⌊u / h⌋ : ZMod l) = y.2})) = ∑ y, ‖ψ y‖ ^ 2 := fun z =>
    Finset.sum_congr rfl fun y _ => by
      rw [torus_len_half hh, torus_len_half hh, torus_coeff hh]
  rw [torus_boxMass_eq]
  simp only [e]
  exact ciSup_const

/-! ### The mass function and the curve -/

/-- The mass function of a unit vector on the torus: continuous and nondecreasing, `0` at `0`, and
`1` from half of the scaled side on, §69.3 [ss:limit:3]. -/
theorem torusMass_spec {h : ℝ} (hh : 0 < h) {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) :
    ContinuousOn (torusMass h ψ) (Set.Ici 0) ∧ MonotoneOn (torusMass h ψ) (Set.Ici 0) ∧
      torusMass h ψ 0 = 0 ∧ ∀ t : ℝ, l * h / 2 ≤ t → torusMass h ψ t = 1 := by
  have hb0 : (0 : ℝ) ≤ l * h / 2 := by positivity
  have hmin : ∀ t : ℝ, 0 ≤ t → 0 ≤ min t (l * h / 2) := fun t ht => le_min ht hb0
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (torus_boxMass_continuousOn h ψ).comp
      (continuous_id.min continuous_const).continuousOn fun t ht => hmin t ht
  · intro a ha b _ hab
    exact (torus_boxMass_step h ψ (hmin a ha) (min_le_min_right _ hab)).1
  · unfold torusMass
    rw [min_eq_left hb0, torus_boxMass_zero]
  · intro t ht
    unfold torusMass
    rw [min_eq_right ht, torus_boxMass_full hh, hψ]

/-- `∫ ||f|² - |g|²| ≤ 2 ‖f - g‖₂` for unit vectors, as a sum over the sites. -/
private theorem torus_sq_diff_le {ψ φ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1)
    (hφ : ∑ y, ‖φ y‖ ^ 2 = 1) :
    ∑ y, |‖ψ y‖ ^ 2 - ‖φ y‖ ^ 2| ≤ 2 * Real.sqrt (∑ y, ‖ψ y - φ y‖ ^ 2) := by
  have h1 : ∑ y, |‖ψ y‖ ^ 2 - ‖φ y‖ ^ 2| ≤ ∑ y, ‖ψ y - φ y‖ * (‖ψ y‖ + ‖φ y‖) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have hn : (0 : ℝ) ≤ ‖ψ y‖ + ‖φ y‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [sq_sub_sq, abs_mul, abs_of_nonneg hn, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) hn
  have h2 : ∑ y, (‖ψ y‖ + ‖φ y‖) ^ 2 ≤ 2 ^ 2 := by
    refine (Finset.sum_le_sum fun y _ => add_sq_le).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hψ, hφ]
    norm_num
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
  rw [mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq zero_le_two)

/-- `|F_f(t) - F_g(t)| ≤ ∫ ||f|² - |g|²| ≤ 2 ‖f - g‖₂` for unit vectors, §69.3 [ss:limit:3]. -/
theorem torusMass_sub_le {h : ℝ} (hh : 0 < h) {ψ φ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1)
    (hφ : ∑ y, ‖φ y‖ ^ 2 = 1) {t : ℝ} (ht : 0 ≤ t) :
    |torusMass h ψ t - torusMass h φ t| ≤ 2 * Real.sqrt (∑ y, ‖ψ y - φ y‖ ^ 2) := by
  have hb0 : (0 : ℝ) ≤ l * h / 2 := by positivity
  unfold torusMass
  set r : ℝ := min t (l * h / 2) with hr
  have hr0 : 0 ≤ r := le_min ht hb0
  have hrs : 2 * r ≤ l * h := by linarith [min_le_right t (l * h / 2)]
  have key : ∀ α β : Site l → ℂ, boxMass h (periodic α) r - boxMass h (periodic β) r ≤
      ∑ y, |‖α y‖ ^ 2 - ‖β y‖ ^ 2| := by
    intro α β
    rw [sub_le_iff_le_add', torus_boxMass_eq h α]
    refine ciSup_le fun z => ?_
    have hβ : (∑ y : Site l, ‖β y / (h : ℂ)‖ ^ 2 *
        (volume.real (Set.Icc (z.1 - r) (z.1 + r) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.1}) *
          volume.real (Set.Icc (z.2 - r) (z.2 + r) ∩ {u : ℝ | (⌊u / h⌋ : ZMod l) = y.2}))) ≤
        boxMass h (periodic β) r := by
      rw [torus_boxMass_eq]
      exact le_ciSup (torus_bddAbove h β hr0) z
    refine le_trans ?_ (add_le_add hβ le_rfl)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have a0 : ∀ (b : ZMod l) (w : ℝ), 0 ≤ volume.real (Set.Icc (w - r) (w + r) ∩
        {u : ℝ | (⌊u / h⌋ : ZMod l) = b}) := fun _ _ => measureReal_nonneg
    have hP := mul_le_mul (torus_len_le_cell hh y.1 z.1 hrs) (torus_len_le_cell hh y.2 z.2 hrs)
      (a0 _ _) hh.le
    have hP0 := mul_nonneg (a0 y.1 z.1) (a0 y.2 z.2)
    have hsq : |‖α y‖ ^ 2 - ‖β y‖ ^ 2| =
        |‖α y / (h : ℂ)‖ ^ 2 - ‖β y / (h : ℂ)‖ ^ 2| * (h * h) := by
      rw [← torus_coeff hh (α y), ← torus_coeff hh (β y), ← sub_mul, abs_mul,
        abs_of_nonneg (mul_nonneg hh.le hh.le)]
    rw [hsq]
    have h3 := mul_le_mul (le_abs_self (‖α y / (h : ℂ)‖ ^ 2 - ‖β y / (h : ℂ)‖ ^ 2)) hP hP0
      (abs_nonneg _)
    rw [sub_mul] at h3
    exact sub_le_iff_le_add'.1 h3
  refine le_trans (abs_sub_le_iff.2 ⟨key ψ φ, ?_⟩) (torus_sq_diff_le hψ hφ)
  refine (key φ ψ).trans_eq (Finset.sum_congr rfl fun y _ => abs_sub_comm _ _)

/-- The curve `F_f` of a unit vector on the torus as a point of `𝒞`, §69.3 [ss:limit:3]; a fixed
curve for the other vectors. -/
def torusCurve (h : ℝ) (ψ : Site l → ℂ) : Curve :=
  Classical.epsilon fun F : Curve => ∑ y, ‖ψ y‖ ^ 2 = 1 ∧ ∀ t : ℝ, 0 ≤ t → F.fn t = torusMass h ψ t

/-- The curve of a unit vector has the values of §69.3 [ss:limit:3]: `F_f` is continuous and
nondecreasing with `F_f(0) = 0` and `F_f(∞) = 1`. -/
theorem torusCurve_fn {h : ℝ} (hh : 0 < h) {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) {t : ℝ}
    (ht : 0 ≤ t) : (torusCurve h ψ).fn t = torusMass h ψ t := by
  obtain ⟨hc, hm, h0, h1⟩ := torusMass_spec hh hψ
  have hl : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  set b : ℝ := l * h / 2 with hb
  have hb0 : 0 < b := by positivity
  let r : ENNReal → ℝ := fun t => (min t (ENNReal.ofReal b)).toReal
  have hne : ∀ t, min t (ENNReal.ofReal b) ≠ ⊤ := fun t =>
    ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne
  have hr : Continuous r := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (ENNReal.tendsto_toReal (hne t)).comp
      (by fun_prop : Continuous fun t : ENNReal => min t (ENNReal.ofReal b)).continuousAt
  have hr0 : ∀ t, r t ∈ Set.Ici (0 : ℝ) := fun t => ENNReal.toReal_nonneg
  have key : ∀ s : ℝ, 0 ≤ s → torusMass h ψ (r (ENNReal.ofReal s)) = torusMass h ψ s := by
    intro s hs
    rcases le_total s b with hsb | hsb
    · simp only [r]
      rw [min_eq_left (ENNReal.ofReal_le_ofReal hsb), ENNReal.toReal_ofReal hs]
    · simp only [r]
      rw [min_eq_right (ENNReal.ofReal_le_ofReal hsb), ENNReal.toReal_ofReal hb0.le, h1 _ le_rfl,
        h1 _ hsb]
  have hF0 : torusMass h ψ (r 0) = 0 := by
    rw [← ENNReal.ofReal_zero, key 0 le_rfl, h0]
  have hF1 : torusMass h ψ (r ⊤) = 1 := by
    simp only [r]
    rw [min_eq_right le_top, ENNReal.toReal_ofReal hb0.le, h1 _ le_rfl]
  let F : Curve := ⟨⟨fun t => torusMass h ψ (r t), hc.comp_continuous hr hr0⟩,
    fun a a' haa => hm (hr0 a) (hr0 a') (ENNReal.toReal_mono (hne a') (min_le_min_right _ haa)),
    hF0, hF1⟩
  have hex : ∃ F : Curve, ∑ y, ‖ψ y‖ ^ 2 = 1 ∧ ∀ t : ℝ, 0 ≤ t → F.fn t = torusMass h ψ t :=
    ⟨F, hψ, fun s hs => key s hs⟩
  exact (Classical.epsilon_spec hex).2 t ht

/-- The curve depends on the masses only: phases, bond signs and the alternating sign do not change
it, §69.3 [ss:limit:3]. -/
theorem torusCurve_congr (h : ℝ) {ψ φ : Site l → ℂ} (hn : ∀ x, ‖ψ x‖ = ‖φ x‖) :
    torusCurve h ψ = torusCurve h φ := by
  have e : ∀ t, torusMass h ψ t = torusMass h φ t := fun t => by
    unfold torusMass boxMass stepFun periodic
    simp only [norm_div, hn]
  unfold torusCurve
  simp only [hn, e]

/-- The mass function is invariant under translations of the state: the translated density is the
density moved by an integer number of cells. -/
private theorem torus_mass_shift {h : ℝ} (hh : 0 < h) (ψ : Site l → ℂ) (a : Site l) (t : ℝ) :
    torusMass h (fun y => ψ (y + a)) t = torusMass h ψ t := by
  set v : ℝ × ℝ := (h * a.1.val, h * a.2.val) with hv
  have hfl : ∀ (u : ℝ) (b : ZMod l), (⌊(u + h * b.val) / h⌋ : ZMod l) = (⌊u / h⌋ : ZMod l) + b := by
    intro u b
    rw [add_div, mul_div_cancel_left₀ _ hh.ne', Int.floor_add_natCast, Int.cast_add,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  have hρ : ∀ x : ℝ × ℝ, stepFun h (periodic fun y => ψ (y + a)) x =
      stepFun h (periodic ψ) (x + v) := by
    intro x
    simp only [stepFun, periodic, hv, Prod.fst_add, Prod.snd_add, hfl]
    simp only [Prod.add_def]
  have hint : ∀ (z : ℝ × ℝ) (s : ℝ),
      ∫ x in Metric.closedBall z s, ‖stepFun h (periodic fun y => ψ (y + a)) x‖ ^ 2 =
        ∫ x in Metric.closedBall (z + v) s, ‖stepFun h (periodic ψ) x‖ ^ 2 := by
    intro z s
    have e : (fun x => x + v) ⁻¹' Metric.closedBall (z + v) s = Metric.closedBall z s := by
      rw [Metric.preimage_add_right_closedBall, add_sub_cancel_right]
    have hmp : MeasurePreserving (fun x : ℝ × ℝ => x + v) volume volume := by
      have := (measurePreserving_add_right (volume : Measure ℝ) v.1).prod
        (measurePreserving_add_right (volume : Measure ℝ) v.2)
      rw [← Measure.volume_eq_prod] at this
      exact this
    have key := hmp.setIntegral_preimage_emb
      (measurableEmbedding_addRight v) (fun x => ‖stepFun h (periodic ψ) x‖ ^ 2)
      (Metric.closedBall (z + v) s)
    rw [e] at key
    simp only [hρ]
    exact key
  unfold torusMass boxMass
  simp only [hint]
  exact (Equiv.addRight v).surjective.iSup_comp
    (fun z => ∫ x in Metric.closedBall z (min t (l * h / 2)), ‖stepFun h (periodic ψ) x‖ ^ 2)

/-- The curve is invariant under translations of the state. -/
theorem torusCurve_shift {h : ℝ} (hh : 0 < h) (ψ : Site l → ℂ) (a : Site l) :
    torusCurve h (fun y => ψ (y + a)) = torusCurve h ψ := by
  have hs : ∑ y, ‖ψ (y + a)‖ ^ 2 = ∑ y, ‖ψ y‖ ^ 2 :=
    Equiv.sum_comp (Equiv.addRight a) fun y => ‖ψ y‖ ^ 2
  unfold torusCurve
  simp only [hs, torus_mass_shift hh ψ a]

/-! ### The first level and the radius -/

/-- A lattice ball of radius `r` fills a square of half side `h (r + 1/2)`, so the mass function
there is at least the mass of the lattice ball, §69.3 [ss:limit:3]. -/
private theorem torus_half_le_mass {h : ℝ} (hh : 0 < h) {ψ : Site l → ℂ}
    (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) {r : ℕ} (hr : halfMassWithin ψ r) :
    1 / 2 ≤ torusMass h ψ (h * (r + 1 / 2)) := by
  obtain ⟨c, hc⟩ := hr
  have hq0 : (0 : ℝ) ≤ h * (r + 1 / 2) := by positivity
  rcases le_total (h * (r + 1 / 2)) (l * h / 2) with hle | hle
  · unfold torusMass
    rw [min_eq_left hle, torus_boxMass_eq]
    refine le_ciSup_of_le (torus_bddAbove h ψ hq0)
      (h * (c.1.val + 1 / 2), h * (c.2.val + 1 / 2)) (hc.trans (Finset.sum_le_sum fun y _ => ?_))
    split_ifs with hy
    · have hy' : torusDist y c ≤ r := by exact_mod_cast hy
      rw [← torus_coeff hh (ψ y)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact mul_le_mul (torus_len_ge hh c.1 y.1 ((le_max_left _ _).trans hy'))
        (torus_len_ge hh c.2 y.2 ((le_max_right _ _).trans hy')) hh.le measureReal_nonneg
    · exact mul_nonneg (sq_nonneg _) (mul_nonneg measureReal_nonneg measureReal_nonneg)
  · rw [(torusMass_spec hh hψ).2.2.2 _ hle]
    norm_num

/-- A square of half side `q ≤ h m` carries at most the mass of some lattice ball of radius `m`,
§69.3 [ss:limit:3]. -/
private theorem torus_radius_le {h : ℝ} (hh : 0 < h) (ψ : Site l → ℂ) {q : ℝ} {m : ℕ}
    (hqm : q ≤ h * m) (hqs : 2 * q ≤ l * h)
    (hq : 1 / 2 ≤ boxMass h (periodic ψ) q) : halfMassWithin ψ m := by
  obtain ⟨c₀, hc₀⟩ := Finite.exists_max fun c : Site l =>
    ∑ y : Site l, if (torusDist y c : ℝ) ≤ m then ‖ψ y‖ ^ 2 else 0
  refine ⟨c₀, hq.trans ?_⟩
  rw [torus_boxMass_eq]
  refine ciSup_le fun z => le_trans (Finset.sum_le_sum fun y _ => ?_)
    (hc₀ (((⌊(z.1 - q) / h⌋ + m : ℤ) : ZMod l), ((⌊(z.2 - q) / h⌋ + m : ℤ) : ZMod l)))
  split_ifs with hy
  · rw [← torus_coeff hh (ψ y)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact mul_le_mul (torus_len_le_cell hh y.1 z.1 hqs) (torus_len_le_cell hh y.2 z.2 hqs)
      measureReal_nonneg hh.le
  · rw [Nat.cast_le, torusDist, max_le_iff, not_and_or, not_le, not_le] at hy
    rcases hy with hy | hy
    · rw [torus_len_eq_zero hh y.1 z.1 hqm hy, zero_mul, mul_zero]
    · rw [torus_len_eq_zero hh y.2 z.2 hqm hy, mul_zero, mul_zero]

/-- `|q(F_f) - h r(f)| ≤ 2h`, §69.3 [ss:limit:3], with the two one-sided bounds; `r` is the radius
(2.3) [eq:radius]. -/
theorem torusCurve_hit {h : ℝ} (hh : 0 < h) {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) :
    h * torusRadius ψ ≤ (torusCurve h ψ).hit + 3 / 2 * h ∧
      (torusCurve h ψ).hit ≤ h * torusRadius ψ + h / 2 := by
  have hb0 : (0 : ℝ) ≤ l * h / 2 := by positivity
  have hfn : ∀ t : ℝ, 0 ≤ t → (torusCurve h ψ).fn t = torusMass h ψ t :=
    fun t ht => torusCurve_fn hh hψ ht
  obtain ⟨hq0, hq⟩ := curve_hit_spec (torusCurve h ψ)
  have hqs : (torusCurve h ψ).hit ≤ l * h / 2 := by
    rw [curve_hit_le_iff _ hb0, hfn _ hb0, (torusMass_spec hh hψ).2.2.2 _ le_rfl]
    norm_num
  constructor
  · set q : ℝ := (torusCurve h ψ).hit with hqdef
    have hm : halfMassWithin ψ ⌈q / h⌉₊ := by
      refine torus_radius_le (q := q) hh ψ ?_ (by linarith) ?_
      · rw [mul_comm]
        exact (div_le_iff₀ hh).1 (Nat.le_ceil _)
      · rw [hfn q hq0.le] at hq
        unfold torusMass at hq
        rw [min_eq_left hqs] at hq
        exact hq.ge
    have h1 : torusRadius ψ ≤ ⌈q / h⌉₊ := Nat.sInf_le hm
    have h2 : (⌈q / h⌉₊ : ℝ) < q / h + 1 := Nat.ceil_lt_add_one (div_nonneg hq0.le hh.le)
    have h3 : h * (q / h + 1) = q + h := by
      rw [mul_add, mul_div_cancel₀ _ hh.ne', mul_one]
    have h4 : h * (torusRadius ψ : ℝ) ≤ h * (q / h + 1) :=
      mul_le_mul_of_nonneg_left ((Nat.cast_le.2 h1).trans h2.le) hh.le
    linarith
  · have hne : {m : ℕ | halfMassWithin ψ m}.Nonempty := by
      refine ⟨l, 0, ?_⟩
      have hd : ∀ y : Site l, (torusDist y 0 : ℝ) ≤ (l : ℕ) := fun y => by
        have : torusDist y 0 ≤ l := max_le ((min_le_left _ _).trans (ZMod.val_lt _).le)
          ((min_le_left _ _).trans (ZMod.val_lt _).le)
        exact_mod_cast this
      rw [Finset.sum_congr rfl fun y _ => ite_eq_left (hd y), hψ]
      norm_num
    have hr : halfMassWithin ψ (torusRadius ψ) := Nat.sInf_mem hne
    have h0 : (0 : ℝ) ≤ h * (torusRadius ψ + 1 / 2) := by positivity
    have h1 : (torusCurve h ψ).hit ≤ h * (torusRadius ψ + 1 / 2) := by
      rw [curve_hit_le_iff _ h0, hfn _ h0]
      exact torus_half_le_mass hh hψ hr
    linarith

/-- The distance of the curves of two unit vectors is at most `2 ‖f - g‖₂`, §69.3 [ss:limit:3]. -/
theorem torusCurve_dist {h : ℝ} (hh : 0 < h) {ψ φ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1)
    (hφ : ∑ y, ‖φ y‖ ^ 2 = 1) :
    dist (torusCurve h ψ) (torusCurve h φ) ≤ 2 * Real.sqrt (∑ y, ‖ψ y - φ y‖ ^ 2) := by
  refine (curve_dist_le_iff _ _ (by positivity)).2 fun t ht => ?_
  rw [torusCurve_fn hh hψ ht, torusCurve_fn hh hφ ht]
  exact torusMass_sub_le hh hψ hφ ht

/-- `f ↦ F_f` is Borel on the vectors of the torus. -/
theorem measurable_torusCurve {h : ℝ} (hh : 0 < h) :
    Measurable (torusCurve h : (Site l → ℂ) → Curve) := by
  refine measurable_toCurve fun t ht => ?_
  classical
  set A : Set (Site l → ℂ) := {ψ | ∑ y, ‖ψ y‖ ^ 2 = 1} with hA
  have hAc : IsClosed A := isClosed_eq (by fun_prop) continuous_const
  let k : Curve := Classical.epsilon fun _ : Curve => False
  have e : (fun ψ : Site l → ℂ => (torusCurve h ψ).fn t) =
      A.piecewise (fun ψ => torusMass h ψ t) fun _ => k.fn t := by
    funext ψ
    by_cases hψ : ψ ∈ A
    · rw [Set.piecewise_eq_of_mem _ _ _ hψ]
      exact torusCurve_fn hh hψ ht
    · rw [Set.piecewise_eq_of_notMem _ _ _ hψ]
      have : torusCurve h ψ = k := by
        unfold torusCurve
        have hn : ¬∑ y, ‖ψ y‖ ^ 2 = 1 := hψ
        simp only [hn, false_and, k]
      rw [this]
  rw [e]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hAc.measurableSet
  intro ψ hψ
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hg : Filter.Tendsto (fun φ : Site l → ℂ => 2 * Real.sqrt (∑ y, ‖φ y - ψ y‖ ^ 2))
      (nhdsWithin ψ A) (nhds 0) := by
    have : Continuous fun φ : Site l → ℂ => 2 * Real.sqrt (∑ y, ‖φ y - ψ y‖ ^ 2) := by fun_prop
    have h2 := this.tendsto ψ
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Real.sqrt_zero, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
    (eventually_nhdsWithin_of_forall fun φ hφ => ?_) hg
  rw [Real.dist_eq]
  exact torusMass_sub_le hh hφ hψ ht

end AndersonEdge
