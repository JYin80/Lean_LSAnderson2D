module

public import AndersonEdge.Curve.Torus
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# The concentration curve of a state on the plane

The curve `F_f` of §69.3 [ss:limit:3] on the plane, with the same properties, and the comparison of
the two curves for a vector supported in a small square of the torus.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-! ### Cells and the step density -/

/-- The index of the cell that holds a point is a measurable function. -/
private theorem plane_index_measurable (h : ℝ) :
    Measurable fun x : ℝ × ℝ => ((⌊x.1 / h⌋, ⌊x.2 / h⌋) : Plane) :=
  (Int.measurable_floor.comp (measurable_fst.div_const h)).prodMk
    (Int.measurable_floor.comp (measurable_snd.div_const h))

/-- The pushforward of the area by the index of the cell is the area of a cell times the counting
measure. -/
private theorem plane_index_map {h : ℝ} (hh : 0 < h) :
    Measure.map (fun x : ℝ × ℝ => ((⌊x.1 / h⌋, ⌊x.2 / h⌋) : Plane)) volume =
      ENNReal.ofReal (h * h) • Measure.count := by
  refine Measure.ext_of_singleton fun y => ?_
  have e : (fun x : ℝ × ℝ => ((⌊x.1 / h⌋, ⌊x.2 / h⌋) : Plane)) ⁻¹' {y} =
      Set.Ico (h * y.1) (h * (y.1 + 1)) ×ˢ Set.Ico (h * y.2) (h * (y.2 + 1)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, Set.mem_prod, Set.mem_Ico,
      Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh, mul_comm h]
  rw [Measure.map_apply (plane_index_measurable h) (measurableSet_singleton _), e,
    smul_apply, Measure.count_singleton, smul_eq_mul, mul_one, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, ENNReal.ofReal_mul hh.le]
  congr 2 <;> ring

/-- The integral of a function of the cell is the sum over the cells times the area of a cell. -/
private theorem plane_index_integral {h : ℝ} (hh : 0 < h) {f : Plane → ℝ}
    (hf : Summable fun y => ‖f y‖) :
    Integrable (fun x : ℝ × ℝ => f (⌊x.1 / h⌋, ⌊x.2 / h⌋)) ∧
      ∫ x : ℝ × ℝ, f (⌊x.1 / h⌋, ⌊x.2 / h⌋) = h * h * ∑' y, f y := by
  have hm := plane_index_measurable h
  have hc : Integrable f Measure.count := integrable_count_iff.2 hf
  have hi : Integrable f
      (Measure.map (fun x : ℝ × ℝ => ((⌊x.1 / h⌋, ⌊x.2 / h⌋) : Plane)) volume) := by
    rw [plane_index_map hh]
    exact hc.smul_measure ENNReal.ofReal_ne_top
  refine ⟨(integrable_map_measure hi.aestronglyMeasurable hm.aemeasurable).1 hi, ?_⟩
  rw [← integral_map hm.aemeasurable hi.aestronglyMeasurable, plane_index_map hh,
    integral_smul_measure, integral_countable hc, ENNReal.toReal_ofReal (mul_nonneg hh.le hh.le)]
  simp [measureReal_def]

/-- The density `h⁻² |c|²` times the area of a cell. -/
private theorem plane_coeff {h : ℝ} (hh : 0 < h) (c : ℂ) :
    ‖c / (h : ℂ)‖ ^ 2 * (h * h) = ‖c‖ ^ 2 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le]
  field_simp

/-- The step density of a square summable function is integrable, with the integral equal to the
square of the norm. -/
private theorem plane_density_integral {h : ℝ} (hh : 0 < h) {ψ : Plane → ℂ}
    (hψ : Summable fun y => ‖ψ y‖ ^ 2) :
    Integrable (fun x => ‖stepFun h ψ x‖ ^ 2) ∧
      ∫ x, ‖stepFun h ψ x‖ ^ 2 = ∑' y, ‖ψ y‖ ^ 2 := by
  have e : ∀ y, ‖ψ y / (h : ℂ)‖ ^ 2 = ‖ψ y‖ ^ 2 * (h * h)⁻¹ := fun y => by
    rw [← plane_coeff hh (ψ y), mul_inv_cancel_right₀ (mul_pos hh hh).ne']
  have hs : Summable fun y => ‖ψ y / (h : ℂ)‖ ^ 2 := by
    simp only [e]
    exact hψ.mul_right _
  obtain ⟨h1, h2⟩ := plane_index_integral hh hs.norm
  refine ⟨h1, h2.trans ?_⟩
  rw [← tsum_mul_left]
  exact tsum_congr fun y => by rw [mul_comm, plane_coeff hh]

/-- The step density is measurable. -/
private theorem plane_density_measurable (h : ℝ) (ψ : Plane → ℂ) :
    Measurable fun x => ‖stepFun h ψ x‖ ^ 2 :=
  (measurable_of_countable fun y : Plane => ‖ψ y / (h : ℂ)‖ ^ 2).comp (plane_index_measurable h)

/-- The step density of a function bounded by one is at most `h⁻²`. -/
private theorem plane_density_le {h : ℝ} (hh : 0 < h) {ψ : Plane → ℂ} (hψ : ∀ y, ‖ψ y‖ ≤ 1)
    (x : ℝ × ℝ) : ‖stepFun h ψ x‖ ^ 2 ≤ h⁻¹ ^ 2 := by
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [stepFun, norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (hψ _) hh.le

/-! ### The mass of squares -/

/-- The area of a closed square of half side `t`. -/
private theorem plane_ball_area (z : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (Metric.closedBall z t) = (2 * t) ^ 2 := by
  rw [← closedBall_prod_same, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc,
    Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc_of_le (by linarith),
    Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- The step density of a function bounded by one is integrable on every square. -/
private theorem plane_integrableOn {h : ℝ} (hh : 0 < h) {ψ : Plane → ℂ} (hψ : ∀ y, ‖ψ y‖ ≤ 1)
    (z : ℝ × ℝ) (t : ℝ) :
    IntegrableOn (fun x => ‖stepFun h ψ x‖ ^ 2) (Metric.closedBall z t) := by
  refine Measure.integrableOn_of_bounded (M := h⁻¹ ^ 2) measure_closedBall_lt_top.ne
    (plane_density_measurable h ψ).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact plane_density_le hh hψ x

/-- The masses of the squares of one half side are bounded over the centres. -/
private theorem plane_bddAbove {h : ℝ} (hh : 0 < h) {ψ : Plane → ℂ} (hψ : ∀ y, ‖ψ y‖ ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) : BddAbove (Set.range fun z : ℝ × ℝ =>
      ∫ x in Metric.closedBall z t, ‖stepFun h ψ x‖ ^ 2) := by
  refine ⟨h⁻¹ ^ 2 * (2 * t) ^ 2, Set.forall_mem_range.2 fun z => ?_⟩
  refine (setIntegral_mono_on (plane_integrableOn hh hψ z t)
    (integrableOn_const (C := h⁻¹ ^ 2) measure_closedBall_lt_top.ne) measurableSet_closedBall
    fun x _ => plane_density_le hh hψ x).trans_eq ?_
  rw [setIntegral_const, plane_ball_area z ht, smul_eq_mul, mul_comm]

/-- The mass of one square is at most the largest mass. -/
private theorem plane_le_boxMass {h : ℝ} (hh : 0 < h) {ψ : Plane → ℂ} (hψ : ∀ y, ‖ψ y‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (z : ℝ × ℝ) :
    ∫ x in Metric.closedBall z t, ‖stepFun h ψ x‖ ^ 2 ≤ boxMass h ψ t :=
  le_ciSup (plane_bddAbove hh hψ ht) z

/-- The largest mass of a square is nonnegative. -/
private theorem plane_boxMass_nonneg (h : ℝ) (ψ : Plane → ℂ) (t : ℝ) : 0 ≤ boxMass h ψ t :=
  Real.iSup_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

/-- The largest mass grows with the radius, by at most the area of the ring times the bound of the
density. -/
private theorem plane_boxMass_step {h : ℝ} (hh : 0 < h) {ψ : Plane → ℂ} (hψ : ∀ y, ‖ψ y‖ ≤ 1)
    {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') :
    boxMass h ψ t ≤ boxMass h ψ t' ∧
      boxMass h ψ t' ≤ boxMass h ψ t + h⁻¹ ^ 2 * ((2 * t') ^ 2 - (2 * t) ^ 2) := by
  have ht' : 0 ≤ t' := ht.trans htt
  have hsub : ∀ z : ℝ × ℝ, Metric.closedBall z t ⊆ Metric.closedBall z t' := fun z =>
    Metric.closedBall_subset_closedBall htt
  constructor
  · exact ciSup_le fun z => (setIntegral_mono_set (plane_integrableOn hh hψ z t')
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (hsub z))).trans (plane_le_boxMass hh hψ ht' z)
  · refine ciSup_le fun z => ?_
    have hi := plane_integrableOn hh hψ z t'
    have e := integral_inter_add_sdiff (s := Metric.closedBall z t') (t := Metric.closedBall z t)
      measurableSet_closedBall hi
    rw [Set.inter_eq_self_of_subset_right (hsub z)] at e
    rw [← e]
    refine add_le_add (plane_le_boxMass hh hψ ht z) ?_
    have hfin : volume (Metric.closedBall z t' \ Metric.closedBall z t) ≠ ⊤ :=
      measure_ne_top_of_subset Set.sdiff_subset measure_closedBall_lt_top.ne
    refine (setIntegral_mono_on (hi.mono_set Set.sdiff_subset)
      (integrableOn_const (C := h⁻¹ ^ 2) hfin)
      (measurableSet_closedBall.diff measurableSet_closedBall)
      fun x _ => plane_density_le hh hψ x).trans_eq ?_
    rw [setIntegral_const, measureReal_sdiff (hsub z) measurableSet_closedBall
      measure_closedBall_lt_top.ne, plane_ball_area z ht', plane_ball_area z ht, smul_eq_mul,
      mul_comm]

/-- The point square carries no mass. -/
private theorem plane_boxMass_zero (h : ℝ) (ψ : Plane → ℂ) : boxMass h ψ 0 = 0 := by
  refine le_antisymm (ciSup_le fun z => ?_) (plane_boxMass_nonneg h ψ 0)
  have h0 : volume (Metric.closedBall z (0 : ℝ)) = 0 := by
    refine (measureReal_eq_zero_iff measure_closedBall_lt_top.ne).1 ?_
    rw [plane_ball_area z le_rfl]
    norm_num
  rw [setIntegral_measure_zero _ h0]

/-- The largest mass is continuous on `[0, ∞)`. -/
private theorem plane_boxMass_continuousOn {h : ℝ} (hh : 0 < h) {ψ : Plane → ℂ}
    (hψ : ∀ y, ‖ψ y‖ ≤ 1) : ContinuousOn (boxMass h ψ) (Set.Ici 0) := by
  have hb : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      dist (boxMass h ψ y) (boxMass h ψ x) ≤ h⁻¹ ^ 2 * |(2 * y) ^ 2 - (2 * x) ^ 2| := by
    intro x y hx hy
    rcases le_total x y with hxy | hxy
    · obtain ⟨h1, h2⟩ := plane_boxMass_step hh hψ hx hxy
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2
        (pow_le_pow_left₀ (by linarith) (by linarith) 2))]
      exact sub_le_iff_le_add'.2 h2
    · obtain ⟨h1, h2⟩ := plane_boxMass_step hh hψ hy hxy
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (by linarith) (by linarith) 2))]
      exact sub_le_iff_le_add'.2 h2
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hg : Filter.Tendsto (fun y : ℝ => h⁻¹ ^ 2 * |(2 * y) ^ 2 - (2 * x) ^ 2|)
      (nhdsWithin x (Set.Ici 0)) (nhds 0) := by
    have : Continuous fun y : ℝ => h⁻¹ ^ 2 * |(2 * y) ^ 2 - (2 * x) ^ 2| := by fun_prop
    have h2 := this.tendsto x
    simp only [sub_self, abs_zero, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
    (eventually_nhdsWithin_of_forall fun y hy => hb x y hx hy) hg

/-- A function with smaller moduli has a smaller largest mass. -/
private theorem plane_boxMass_le_of_norm {h : ℝ} (hh : 0 < h) {ψ φ : Plane → ℂ}
    (hψ : ∀ y, ‖ψ y‖ ≤ 1) (hn : ∀ y, ‖φ y‖ ≤ ‖ψ y‖) {t : ℝ} (ht : 0 ≤ t) :
    boxMass h φ t ≤ boxMass h ψ t := by
  have hφ : ∀ y, ‖φ y‖ ≤ 1 := fun y => (hn y).trans (hψ y)
  refine ciSup_le fun z => (setIntegral_mono_on (plane_integrableOn hh hφ z t)
    (plane_integrableOn hh hψ z t) measurableSet_closedBall fun x _ => ?_).trans
      (plane_le_boxMass hh hψ ht z)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [stepFun, stepFun, norm_div, norm_div]
  exact div_le_div_of_nonneg_right (hn _) (norm_nonneg _)

/-! ### Unit vectors on the plane -/

/-- A unit vector is a function whose squared moduli have the sum one. -/
private theorem plane_unit_iff (ψ : Plane → ℂ) :
    IsUnitVec ψ ↔ HasSum (fun y => ‖ψ y‖ ^ 2) 1 := by
  have e : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  unfold IsUnitVec
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [e, Real.rpow_natCast]
  exact ⟨fun ⟨h1, h2⟩ => h2 ▸ h1.hasSum, fun h => ⟨h.summable, h.tsum_eq⟩⟩

/-- The moduli of a unit vector are at most one. -/
private theorem plane_unit_le_one {ψ : Plane → ℂ} (hψ : HasSum (fun y => ‖ψ y‖ ^ 2) 1)
    (y : Plane) : ‖ψ y‖ ≤ 1 :=
  (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    (le_hasSum hψ y fun _ _ => sq_nonneg _)

/-- The largest mass of a unit vector is at most one. -/
private theorem plane_boxMass_le_one {h : ℝ} (hh : 0 < h) {ψ : Plane → ℂ}
    (hψ : HasSum (fun y => ‖ψ y‖ ^ 2) 1) (t : ℝ) : boxMass h ψ t ≤ 1 := by
  obtain ⟨h1, h2⟩ := plane_density_integral hh hψ.summable
  refine ciSup_le fun z => (setIntegral_le_integral h1
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans_eq (h2.trans hψ.tsum_eq)

/-- The cells of the sites within `m` of `c` fill a part of the square of half side `h (m + 1/2)`
about the centre of the cell of `c`. -/
private theorem plane_ball_mass {h : ℝ} (hh : 0 < h) {ψ : Plane → ℂ} (hψ : ∀ y, ‖ψ y‖ ≤ 1)
    (c : Plane) (m : ℕ) (S : Finset Plane) (hS : ∀ y ∈ S, planeDist y c ≤ m) :
    ∑ y ∈ S, ‖ψ y‖ ^ 2 ≤ boxMass h ψ (h * (m + 1 / 2)) := by
  classical
  set φ : Plane → ℂ := fun y => if y ∈ S then ψ y else 0 with hφ
  have h0 : ∀ y ∉ S, ‖φ y‖ ^ 2 = 0 := fun y hy => by simp [hφ, hy]
  have hs : Summable fun y => ‖φ y‖ ^ 2 := summable_of_ne_finset_zero h0
  have hsum : ∑' y, ‖φ y‖ ^ 2 = ∑ y ∈ S, ‖ψ y‖ ^ 2 := by
    rw [tsum_eq_sum h0]
    exact Finset.sum_congr rfl fun y hy => by simp [hφ, hy]
  have hr : (0 : ℝ) ≤ h * (m + 1 / 2) := by positivity
  set z : ℝ × ℝ := (h * (c.1 + 1 / 2), h * (c.2 + 1 / 2)) with hz
  have hout : ∀ x ∉ Metric.closedBall z (h * (m + 1 / 2)), ‖stepFun h φ x‖ ^ 2 = 0 := by
    intro x hx
    have hy : ((⌊x.1 / h⌋, ⌊x.2 / h⌋) : Plane) ∉ S := by
      intro hy
      refine hx ?_
      have key : ∀ (u : ℝ) (k : ℤ), (⌊u / h⌋ - k).natAbs ≤ m →
          u ∈ Metric.closedBall (h * (k + 1 / 2)) (h * (m + 1 / 2)) := by
        intro u k hk
        have k1 : (k : ℤ) - m ≤ ⌊u / h⌋ := by omega
        have k2 : ⌊u / h⌋ ≤ k + m := by omega
        have r1 : (k : ℝ) - m ≤ ⌊u / h⌋ := by exact_mod_cast k1
        have r2 : (⌊u / h⌋ : ℝ) ≤ k + m := by exact_mod_cast k2
        have f1 := (le_div_iff₀ hh).1 (Int.floor_le (u / h))
        have f2 := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one (u / h))
        rw [Real.closedBall_eq_Icc]
        constructor
        · nlinarith [mul_le_mul_of_nonneg_left r1 hh.le]
        · nlinarith [mul_le_mul_of_nonneg_left r2 hh.le]
      have hd := hS _ hy
      rw [planeDist, max_le_iff] at hd
      rw [hz, ← closedBall_prod_same]
      exact ⟨key x.1 c.1 hd.1, key x.2 c.2 hd.2⟩
    simp [stepFun, hφ, hy]
  have hφ1 : ∀ y, ‖φ y‖ ≤ 1 := fun y => by
    simp only [hφ]
    split_ifs
    · exact hψ y
    · simp
  rw [← hsum, ← (plane_density_integral hh hs).2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  refine (plane_le_boxMass hh hφ1 hr z).trans (plane_boxMass_le_of_norm hh hψ (fun y => ?_) hr)
  simp only [hφ]
  split_ifs
  · exact le_rfl
  · simp

/-- A square of half side `q ≤ h m` carries at most the mass of the sites within `m` of the site at
`m` steps from its lower corner. -/
private theorem plane_box_le_ball {h : ℝ} (hh : 0 < h) {ψ : Plane → ℂ}
    (hψ : Summable fun y => ‖ψ y‖ ^ 2) (z : ℝ × ℝ) {q : ℝ} {m : ℕ} (hqm : q ≤ h * m) :
    ∫ x in Metric.closedBall z q, ‖stepFun h ψ x‖ ^ 2 ≤
      ∑' y, if (planeDist y (⌊(z.1 - q) / h⌋ + m, ⌊(z.2 - q) / h⌋ + m) : ℝ) ≤ m
        then ‖ψ y‖ ^ 2 else 0 := by
  set c : Plane := (⌊(z.1 - q) / h⌋ + m, ⌊(z.2 - q) / h⌋ + m) with hc
  set φ : Plane → ℂ := fun y => if (planeDist y c : ℝ) ≤ m then ψ y else 0 with hφ
  have e : ∀ y, ‖φ y‖ ^ 2 = if (planeDist y c : ℝ) ≤ m then ‖ψ y‖ ^ 2 else 0 := fun y => by
    simp only [hφ]
    split_ifs <;> simp
  have hs : Summable fun y => ‖φ y‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun y => ?_) hψ
    rw [e]
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  obtain ⟨h1, h2⟩ := plane_density_integral hh hs
  have key : ∀ (w u : ℝ), u ∈ Metric.closedBall w q →
      (⌊u / h⌋ - (⌊(w - q) / h⌋ + m)).natAbs ≤ m := by
    intro w u hu
    rw [Real.closedBall_eq_Icc] at hu
    have k1 : ⌊(w - q) / h⌋ ≤ ⌊u / h⌋ :=
      Int.floor_le_floor (div_le_div_of_nonneg_right hu.1 hh.le)
    have k2 : ⌊u / h⌋ ≤ ⌊(w - q) / h⌋ + 2 * (m : ℤ) := by
      have e' : ⌊(w - q) / h + ((2 * (m : ℤ) : ℤ) : ℝ)⌋ = ⌊(w - q) / h⌋ + 2 * (m : ℤ) :=
        Int.floor_add_intCast _ _
      rw [← e']
      refine Int.floor_le_floor ?_
      rw [div_add' _ _ _ hh.ne']
      refine div_le_div_of_nonneg_right ?_ hh.le
      push_cast
      nlinarith [hu.2]
    omega
  have hin : Set.EqOn (fun x => ‖stepFun h ψ x‖ ^ 2) (fun x => ‖stepFun h φ x‖ ^ 2)
      (Metric.closedBall z q) := by
    intro x hx
    rw [← closedBall_prod_same] at hx
    have hd : (planeDist (⌊x.1 / h⌋, ⌊x.2 / h⌋) c : ℝ) ≤ m := by
      rw [Nat.cast_le, planeDist, max_le_iff]
      exact ⟨key z.1 x.1 hx.1, key z.2 x.2 hx.2⟩
    simp only [stepFun, hφ, ite_eq_left hd]
  rw [setIntegral_congr_fun measurableSet_closedBall hin]
  refine (setIntegral_le_integral h1 (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans_eq ?_
  rw [h2]
  exact tsum_congr e

/-- The integral over a square of a translated function is the integral over the translated
square. -/
private theorem plane_integral_translate (F : ℝ × ℝ → ℝ) (z v : ℝ × ℝ) (s : ℝ) :
    ∫ x in Metric.closedBall z s, F (x + v) = ∫ x in Metric.closedBall (z + v) s, F x := by
  have e : (fun x => x + v) ⁻¹' Metric.closedBall (z + v) s = Metric.closedBall z s := by
    rw [Metric.preimage_add_right_closedBall, add_sub_cancel_right]
  have hmp : MeasurePreserving (fun x : ℝ × ℝ => x + v) volume volume := by
    have := (measurePreserving_add_right (volume : Measure ℝ) v.1).prod
      (measurePreserving_add_right (volume : Measure ℝ) v.2)
    rw [← Measure.volume_eq_prod] at this
    exact this
  have key := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight v) F
    (Metric.closedBall (z + v) s)
  rwa [e] at key

/-! ### The curve -/

/-- The mass function of a unit vector on the plane tends to one. -/
private theorem plane_boxMass_tail {h : ℝ} (hh : 0 < h) {ψ : Plane → ℂ}
    (hψ : HasSum (fun y => ‖ψ y‖ ^ 2) 1) {a : ℝ} (ha : a < 1) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → a < boxMass h ψ t := by
  obtain ⟨S, hS⟩ := (Filter.Tendsto.eventually hψ (lt_mem_nhds ha)).exists
  set m : ℕ := S.sup fun y => planeDist y 0 with hm
  refine ⟨h * (m + 1 / 2), fun t ht => hS.trans_le ?_⟩
  have hr : (0 : ℝ) ≤ h * (m + 1 / 2) := by positivity
  refine (plane_ball_mass hh (plane_unit_le_one hψ) 0 m S fun y hy => ?_).trans
    (plane_boxMass_step hh (plane_unit_le_one hψ) hr ht).1
  exact Finset.le_sup (f := fun y => planeDist y 0) hy

/-- The mass function of a unit vector on the plane is the restriction of a curve. -/
private theorem plane_curve_exists {h : ℝ} (hh : 0 < h) {ψ : Plane → ℂ}
    (hψ : HasSum (fun y => ‖ψ y‖ ^ 2) 1) :
    ∃ F : Curve, ∀ t : ℝ, 0 ≤ t → F.fn t = boxMass h ψ t := by
  classical
  have h1 := plane_unit_le_one hψ
  set G : ENNReal → ℝ := fun t => if t = ⊤ then 1 else boxMass h ψ t.toReal with hG
  have hle : ∀ t, G t ≤ 1 := fun t => by
    simp only [hG]
    split_ifs
    · exact le_rfl
    · exact plane_boxMass_le_one hh hψ _
  have hcont : Continuous G := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x = ⊤
    · have hGx : G x = 1 := by simp only [hG, ite_eq_left hx]
      rw [ContinuousAt, hGx, hx, tendsto_order]
      refine ⟨fun a ha => ?_, fun a ha => Filter.Eventually.of_forall fun t => (hle t).trans_lt ha⟩
      obtain ⟨T, hT⟩ := plane_boxMass_tail hh hψ ha
      filter_upwards [Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := T))] with t ht
      simp only [hG]
      split_ifs with htt
      · exact ha
      refine hT _ ?_
      exact (ENNReal.ofReal_le_iff_le_toReal htt).1 (le_of_lt ht)
    · have hc : ContinuousAt (fun t : ENNReal => boxMass h ψ t.toReal) x := by
        refine (plane_boxMass_continuousOn hh h1 _ ENNReal.toReal_nonneg).tendsto.comp ?_
        exact tendsto_nhdsWithin_iff.2 ⟨ENNReal.tendsto_toReal hx,
          Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg⟩
      refine hc.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with t ht
      simp only [hG, ite_eq_right ht]
  have hmono : Monotone G := by
    intro a b hab
    by_cases hb : b = ⊤
    · have : G b = 1 := by simp only [hG, ite_eq_left hb]
      rw [this]
      exact hle a
    · have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
      simp only [hG, ite_eq_right ha, ite_eq_right hb]
      exact (plane_boxMass_step hh h1 ENNReal.toReal_nonneg (ENNReal.toReal_mono hb hab)).1
  have h0 : G 0 = 0 := by
    simp only [hG, ite_eq_right ENNReal.zero_ne_top, ENNReal.toReal_zero]
    exact plane_boxMass_zero h ψ
  have htop : G ⊤ = 1 := by simp only [hG, ite_true]
  refine ⟨⟨⟨G, hcont⟩, hmono, h0, htop⟩, fun t ht => ?_⟩
  simp only [Curve.fn, ContinuousMap.coe_mk, hG, ite_eq_right ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal ht]

/-- The curve `F_f` of a unit vector on the plane as a point of `𝒞`, §69.3 [ss:limit:3]; a fixed
curve for the other functions. -/
def planeCurve (h : ℝ) (ψ : Plane → ℂ) : Curve :=
  Classical.epsilon fun F : Curve => IsUnitVec ψ ∧ ∀ t : ℝ, 0 ≤ t → F.fn t = boxMass h ψ t

/-- The curve of a unit vector on the plane has the values of §69.3 [ss:limit:3]. -/
theorem planeCurve_fn {h : ℝ} (hh : 0 < h) {ψ : Plane → ℂ} (hψ : IsUnitVec ψ) {t : ℝ}
    (ht : 0 ≤ t) : (planeCurve h ψ).fn t = boxMass h ψ t := by
  obtain ⟨F, hF⟩ := plane_curve_exists hh ((plane_unit_iff ψ).1 hψ)
  have hex : ∃ F : Curve, IsUnitVec ψ ∧ ∀ t : ℝ, 0 ≤ t → F.fn t = boxMass h ψ t :=
    ⟨F, hψ, hF⟩
  exact (Classical.epsilon_spec hex).2 t ht

/-- The curve on the plane depends on the masses only. -/
theorem planeCurve_congr (h : ℝ) {ψ φ : Plane → ℂ} (hn : ∀ x, ‖ψ x‖ = ‖φ x‖) :
    planeCurve h ψ = planeCurve h φ := by
  have e1 : IsUnitVec ψ ↔ IsUnitVec φ := by
    rw [plane_unit_iff, plane_unit_iff]
    simp only [hn]
  have e2 : ∀ t, boxMass h ψ t = boxMass h φ t := fun t => by
    unfold boxMass stepFun
    simp only [norm_div, hn]
  unfold planeCurve
  simp only [e1, e2]

/-- `|q(F_f) - h r(f)| ≤ 2h` on the plane, §69.3 [ss:limit:3], with the two one-sided bounds. -/
theorem planeCurve_hit {h : ℝ} (hh : 0 < h) {ψ : Plane → ℂ} (hψ : IsUnitVec ψ) :
    h * planeRadius ψ ≤ (planeCurve h ψ).hit + 3 / 2 * h ∧
      (planeCurve h ψ).hit ≤ h * planeRadius ψ + h / 2 := by
  classical
  have hu := (plane_unit_iff ψ).1 hψ
  have h1 := plane_unit_le_one hu
  have hfn : ∀ t : ℝ, 0 ≤ t → (planeCurve h ψ).fn t = boxMass h ψ t :=
    fun t ht => planeCurve_fn hh hψ ht
  obtain ⟨hq0, hq⟩ := curve_hit_spec (planeCurve h ψ)
  have hball : ∀ (c : Plane) (m : ℕ) (y : Plane), planeDist y c ≤ m ↔
      y ∈ Finset.Icc (c.1 - m) (c.1 + m) ×ˢ Finset.Icc (c.2 - m) (c.2 + m) := by
    intro c m y
    rw [planeDist, max_le_iff, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    omega
  have hsite : ∀ (c : Plane) (m : ℕ), Summable fun y : Plane =>
      if (planeDist y c : ℝ) ≤ m then ‖ψ y‖ ^ 2 else 0 := by
    intro c m
    refine Summable.of_nonneg_of_le (fun y => ?_) (fun y => ?_) hu.summable
    · split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact sq_nonneg _
  constructor
  · set q : ℝ := (planeCurve h ψ).hit with hqdef
    set m : ℕ := ⌈q / h⌉₊ with hmdef
    have hqm : q ≤ h * m := by
      rw [mul_comm]
      exact (div_le_iff₀ hh).1 (Nat.le_ceil _)
    have hm : planeHalfMassWithin ψ m := by
      by_contra hc
      unfold planeHalfMassWithin at hc
      push Not at hc
      obtain ⟨S, hS⟩ := (Filter.Tendsto.eventually hu
        (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))).exists
      set T : Finset Plane := S.biUnion fun y =>
        Finset.Icc (y.1 - m) (y.1 + m) ×ˢ Finset.Icc (y.2 - m) (y.2 + m) with hT
      have hTne : T.Nonempty := by
        obtain ⟨y, hy⟩ : S.Nonempty := by
          refine Finset.nonempty_of_ne_empty ?_
          rintro rfl
          norm_num at hS
        refine ⟨y, Finset.mem_biUnion.2 ⟨y, hy, (hball y m y).1 ?_⟩⟩
        simp [planeDist]
      have hfar : ∀ z ∉ T, (∑' y, if (planeDist y z : ℝ) ≤ m then ‖ψ y‖ ^ 2 else 0) ≤ 1 / 4 := by
        intro z hz
        have hS' : HasSum (fun y => if y ∈ S then ‖ψ y‖ ^ 2 else 0) (∑ y ∈ S, ‖ψ y‖ ^ 2) := by
          have := hasSum_sum_of_ne_finset_zero (s := S) (L := SummationFilter.unconditional Plane)
            (f := fun y => if y ∈ S then ‖ψ y‖ ^ 2 else 0) fun y hy => ite_eq_right hy
          rwa [Finset.sum_congr rfl fun y hy => ite_eq_left hy] at this
        refine (hasSum_le (fun y => ?_) (hsite z m).hasSum (hu.sub hS')).trans (by linarith)
        by_cases hy : y ∈ S
        · have hd : ¬(planeDist y z : ℝ) ≤ m := by
            intro hd
            have hd' : planeDist y z ≤ m := by exact_mod_cast hd
            refine hz (Finset.mem_biUnion.2 ⟨y, hy, (hball y m z).1 ?_⟩)
            unfold planeDist at hd' ⊢
            omega
          rw [ite_eq_right hd, ite_eq_left hy, sub_self]
        · rw [ite_eq_right hy, sub_zero]
          split_ifs
          · exact le_rfl
          · exact sq_nonneg _
      set M : Plane → ℝ := fun z => ∑' y, if (planeDist y z : ℝ) ≤ m then ‖ψ y‖ ^ 2 else 0 with hM
      set γ : ℝ := max (T.sup' hTne M) (1 / 4) with hγ
      have hγ2 : γ < 1 / 2 := max_lt ((Finset.sup'_lt_iff hTne).2 fun z _ => hc z) (by norm_num)
      have hMγ : ∀ z, M z ≤ γ := fun z => by
        by_cases hz : z ∈ T
        · exact (Finset.le_sup' M hz).trans (le_max_left _ _)
        · exact (hfar z hz).trans (le_max_right _ _)
      have hbox : boxMass h ψ q ≤ γ :=
        ciSup_le fun z => (plane_box_le_ball hh hu.summable z hqm).trans (hMγ _)
      rw [hfn q hq0.le] at hq
      linarith
    have h2 : planeRadius ψ ≤ m := Nat.sInf_le hm
    have h3 : (m : ℝ) < q / h + 1 := Nat.ceil_lt_add_one (div_nonneg hq0.le hh.le)
    have h4 : h * (q / h + 1) = q + h := by
      rw [mul_add, mul_div_cancel₀ _ hh.ne', mul_one]
    have h5 : h * (planeRadius ψ : ℝ) ≤ h * (q / h + 1) :=
      mul_le_mul_of_nonneg_left ((Nat.cast_le.2 h2).trans h3.le) hh.le
    linarith
  · have hne : {m : ℕ | planeHalfMassWithin ψ m}.Nonempty := by
      obtain ⟨S, hS⟩ := (Filter.Tendsto.eventually hu
        (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
      set m : ℕ := S.sup fun y => planeDist y 0 with hm
      refine ⟨m, 0, le_of_lt (lt_of_lt_of_le hS ?_)⟩
      have hd : ∀ y ∈ S, (planeDist y 0 : ℝ) ≤ m := fun y hy => by
        exact_mod_cast Finset.le_sup (f := fun y => planeDist y 0) hy
      rw [← Finset.sum_congr rfl fun y hy => ite_eq_left (hd y hy)]
      refine Summable.sum_le_tsum S (fun y _ => ?_) (hsite 0 m)
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    have hr : planeHalfMassWithin ψ (planeRadius ψ) := Nat.sInf_mem hne
    obtain ⟨c, hc⟩ := hr
    set r : ℕ := planeRadius ψ with hrdef
    have h0 : (0 : ℝ) ≤ h * (r + 1 / 2) := by positivity
    set B : Finset Plane := Finset.Icc (c.1 - r) (c.1 + r) ×ˢ Finset.Icc (c.2 - r) (c.2 + r) with hB
    have hsum : (∑' y, if (planeDist y c : ℝ) ≤ r then ‖ψ y‖ ^ 2 else 0) = ∑ y ∈ B, ‖ψ y‖ ^ 2 := by
      rw [tsum_eq_sum (s := B) fun y hy => ite_eq_right fun hd => hy
        ((hball c r y).1 (by exact_mod_cast hd))]
      exact Finset.sum_congr rfl fun y hy => ite_eq_left (by exact_mod_cast (hball c r y).2 hy)
    have h2 : (planeCurve h ψ).hit ≤ h * (r + 1 / 2) := by
      rw [curve_hit_le_iff _ h0, hfn _ h0]
      exact (hsum ▸ hc).trans (plane_ball_mass hh h1 c r B fun y hy => (hball c r y).2 hy)
    linarith

/-- The distance of the curves of two unit vectors on the plane is at most `2 ‖f - g‖₂`,
§69.3 [ss:limit:3]. -/
theorem planeCurve_dist {h : ℝ} (hh : 0 < h) {ψ φ : Plane → ℂ} (hψ : IsUnitVec ψ)
    (hφ : IsUnitVec φ) :
    dist (planeCurve h ψ) (planeCurve h φ) ≤ 2 * Real.sqrt (∑' y, ‖ψ y - φ y‖ ^ 2) := by
  have huψ := (plane_unit_iff ψ).1 hψ
  have huφ := (plane_unit_iff φ).1 hφ
  have hd : Summable fun y => ‖ψ y - φ y‖ ^ 2 := by
    have := (hψ.1.sub hφ.1).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    have e : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
    simpa only [e, Real.rpow_natCast, Pi.sub_apply] using this
  have habs : Summable fun y => |‖ψ y‖ ^ 2 - ‖φ y‖ ^ 2| :=
    (huψ.summable.sub huφ.summable).abs
  have htsum : ∑' y, |‖ψ y‖ ^ 2 - ‖φ y‖ ^ 2| ≤ 2 * Real.sqrt (∑' y, ‖ψ y - φ y‖ ^ 2) := by
    refine habs.tsum_le_of_sum_le fun s => ?_
    have h1 : ∑ y ∈ s, |‖ψ y‖ ^ 2 - ‖φ y‖ ^ 2| ≤
        ∑ y ∈ s, ‖ψ y - φ y‖ * (‖ψ y‖ + ‖φ y‖) := by
      refine Finset.sum_le_sum fun y _ => ?_
      have hn : (0 : ℝ) ≤ ‖ψ y‖ + ‖φ y‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [sq_sub_sq, abs_mul, abs_of_nonneg hn, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) hn
    have h2 : ∑ y ∈ s, (‖ψ y‖ + ‖φ y‖) ^ 2 ≤ 2 ^ 2 := by
      refine (Finset.sum_le_sum fun y _ => add_sq_le).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have a := sum_le_hasSum s (fun _ _ => sq_nonneg _) huψ
      have b := sum_le_hasSum s (fun _ _ => sq_nonneg _) huφ
      linarith
    refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
    rw [mul_comm 2]
    refine mul_le_mul (Real.sqrt_le_sqrt (hd.sum_le_tsum s fun _ _ => sq_nonneg _))
      ((Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq zero_le_two)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  refine (curve_dist_le_iff _ _ (by positivity)).2 fun t ht => ?_
  rw [planeCurve_fn hh hψ ht, planeCurve_fn hh hφ ht]
  have key : ∀ α β : Plane → ℂ, HasSum (fun y => ‖α y‖ ^ 2) 1 → HasSum (fun y => ‖β y‖ ^ 2) 1 →
      boxMass h α t - boxMass h β t ≤ ∑' y, |‖α y‖ ^ 2 - ‖β y‖ ^ 2| := by
    intro α β hα hβ
    have hα1 := plane_unit_le_one hα
    have hβ1 := plane_unit_le_one hβ
    set D : Plane → ℝ := fun y => |‖α y / (h : ℂ)‖ ^ 2 - ‖β y / (h : ℂ)‖ ^ 2| with hD
    have hDe : ∀ y, h * h * D y = |‖α y‖ ^ 2 - ‖β y‖ ^ 2| := fun y => by
      rw [← plane_coeff hh (α y), ← plane_coeff hh (β y), ← sub_mul, abs_mul,
        abs_of_nonneg (mul_nonneg hh.le hh.le), mul_comm]
    have hDs : Summable fun y => ‖D y‖ := by
      have : Summable fun y => (h * h)⁻¹ * |‖α y‖ ^ 2 - ‖β y‖ ^ 2| :=
        (hα.summable.sub hβ.summable).abs.mul_left _
      refine this.congr fun y => ?_
      rw [← hDe, inv_mul_cancel_left₀ (mul_pos hh hh).ne', Real.norm_of_nonneg]
      exact abs_nonneg _
    obtain ⟨hDi, hDint⟩ := plane_index_integral hh hDs
    have htot : ∫ x : ℝ × ℝ, D (⌊x.1 / h⌋, ⌊x.2 / h⌋) = ∑' y, |‖α y‖ ^ 2 - ‖β y‖ ^ 2| := by
      rw [hDint, ← tsum_mul_left]
      exact tsum_congr hDe
    rw [sub_le_iff_le_add', ← htot]
    refine ciSup_le fun z => ?_
    have hint := plane_integrableOn hh hβ1 z t
    refine (setIntegral_mono_on (plane_integrableOn hh hα1 z t)
      (hint.add hDi.integrableOn) measurableSet_closedBall fun x _ => ?_).trans ?_
    · have := le_abs_self (‖stepFun h α x‖ ^ 2 - ‖stepFun h β x‖ ^ 2)
      simp only [stepFun, Pi.add_apply, hD] at this ⊢
      linarith
    · simp only [Pi.add_apply]
      rw [integral_add hint hDi.integrableOn]
      exact add_le_add (plane_le_boxMass hh hβ1 ht z)
        (setIntegral_le_integral hDi (Filter.Eventually.of_forall fun _ => abs_nonneg _))
  refine le_trans (abs_sub_le_iff.2 ⟨key ψ φ huψ huφ, ?_⟩) htsum
  refine (key φ ψ huφ huψ).trans_eq (tsum_congr fun y => abs_sub_comm _ _)

/-! ### Measurability -/

/-- The mass of one square depends continuously on the values at finitely many sites. -/
private theorem plane_box_continuous {h : ℝ} (hh : 0 < h) (z : ℝ × ℝ) (t : ℝ) :
    Continuous fun ψ : Plane → ℂ => ∫ x in Metric.closedBall z t, ‖stepFun h ψ x‖ ^ 2 := by
  set Y : Finset Plane := Finset.Icc ⌊(z.1 - t) / h⌋ ⌊(z.1 + t) / h⌋ ×ˢ
    Finset.Icc ⌊(z.2 - t) / h⌋ ⌊(z.2 + t) / h⌋ with hY
  set S : Plane → Set (ℝ × ℝ) := fun y =>
    (fun x : ℝ × ℝ => ((⌊x.1 / h⌋, ⌊x.2 / h⌋) : Plane)) ⁻¹' {y} with hS
  have hm : ∀ y, MeasurableSet (S y) := fun y =>
    plane_index_measurable h (measurableSet_singleton y)
  have key : ∀ (w u : ℝ), u ∈ Metric.closedBall w t →
      ⌊u / h⌋ ∈ Finset.Icc ⌊(w - t) / h⌋ ⌊(w + t) / h⌋ := by
    intro w u hu
    rw [Real.closedBall_eq_Icc] at hu
    exact Finset.mem_Icc.2 ⟨Int.floor_le_floor (div_le_div_of_nonneg_right hu.1 hh.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right hu.2 hh.le)⟩
  have e : ∀ ψ : Plane → ℂ, ∫ x in Metric.closedBall z t, ‖stepFun h ψ x‖ ^ 2 =
      ∑ y ∈ Y, volume.real (Metric.closedBall z t ∩ S y) * ‖ψ y / (h : ℂ)‖ ^ 2 := by
    intro ψ
    have hsum : Set.EqOn (fun x => ‖stepFun h ψ x‖ ^ 2)
        (fun x => ∑ y ∈ Y, (S y).indicator (fun _ => ‖ψ y / (h : ℂ)‖ ^ 2) x)
        (Metric.closedBall z t) := by
      intro x hx
      rw [← closedBall_prod_same] at hx
      have hx0 : ((⌊x.1 / h⌋, ⌊x.2 / h⌋) : Plane) ∈ Y :=
        Finset.mem_product.2 ⟨key z.1 x.1 hx.1, key z.2 x.2 hx.2⟩
      dsimp only
      rw [Finset.sum_eq_single_of_mem _ hx0]
      · rw [Set.indicator_of_mem]
        · rw [stepFun]
        · simp only [hS, Set.mem_preimage, Set.mem_singleton_iff]
      · intro y _ hy
        refine Set.indicator_of_notMem (fun hmem => hy ?_) _
        simpa only [hS, Set.mem_preimage, Set.mem_singleton_iff] using hmem.symm
    rw [setIntegral_congr_fun measurableSet_closedBall hsum, integral_finsetSum _ fun y _ =>
      (integrableOn_const measure_closedBall_lt_top.ne).indicator (hm y)]
    exact Finset.sum_congr rfl fun y _ => by
      rw [setIntegral_indicator (hm y), setIntegral_const, smul_eq_mul]
  simp only [e]
  exact continuous_finsetSum _ fun y _ =>
    continuous_const.mul (((continuous_apply y).div_const _).norm.pow 2)

/-- The unit vectors form a Borel set of the functions on the plane. -/
private theorem plane_unit_measurableSet : MeasurableSet {ψ : Plane → ℂ | IsUnitVec ψ} := by
  have e : {ψ : Plane → ℂ | IsUnitVec ψ} =
      {ψ | ∑' y, ENNReal.ofReal (‖ψ y‖ ^ 2) = 1} := by
    ext ψ
    simp only [Set.mem_ofPred_eq, plane_unit_iff]
    constructor
    · intro hu
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hu.summable, hu.tsum_eq,
        ENNReal.ofReal_one]
    · intro hu
      have hs : Summable fun y => ‖ψ y‖ ^ 2 := by
        have := ENNReal.summable_toReal (hu.symm ▸ ENNReal.one_ne_top)
        simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using this
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs, ENNReal.ofReal_eq_one] at hu
      exact hu ▸ hs.hasSum
  rw [e]
  exact (Measurable.tsum fun y => ((measurable_pi_apply y).norm.pow_const 2).ennreal_ofReal)
    (measurableSet_singleton 1)

/-- `f ↦ F_f` is Borel on the functions on the plane. -/
theorem measurable_planeCurve {h : ℝ} (hh : 0 < h) :
    Measurable (planeCurve h : (Plane → ℂ) → Curve) := by
  refine measurable_toCurve fun t ht => ?_
  classical
  set A : Set (Plane → ℂ) := {ψ | IsUnitVec ψ} with hA
  let G : (Plane → ℂ) → ENNReal := fun ψ =>
    ⨆ z : ℝ × ℝ, ENNReal.ofReal (∫ x in Metric.closedBall z t, ‖stepFun h ψ x‖ ^ 2)
  have hG : Measurable G :=
    (lowerSemicontinuous_iSup fun z =>
      (ENNReal.continuous_ofReal.comp (plane_box_continuous hh z t)).lowerSemicontinuous).measurable
  let k : Curve := Classical.epsilon fun _ : Curve => False
  have e : (fun ψ : Plane → ℂ => (planeCurve h ψ).fn t) =
      A.piecewise (fun ψ => (G ψ).toReal) fun _ => k.fn t := by
    funext ψ
    by_cases hψ : ψ ∈ A
    · rw [Set.piecewise_eq_of_mem _ _ _ hψ, planeCurve_fn hh hψ ht]
      have hu := (plane_unit_iff ψ).1 hψ
      have e' : ENNReal.ofReal (boxMass h ψ t) = G ψ := by
        simp only [G]
        unfold boxMass
        exact Monotone.map_ciSup_of_continuousAt ENNReal.continuous_ofReal.continuousAt
          (fun _ _ => ENNReal.ofReal_le_ofReal) (plane_bddAbove hh (plane_unit_le_one hu) ht)
      rw [← e', ENNReal.toReal_ofReal (plane_boxMass_nonneg h ψ t)]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hψ]
      have : planeCurve h ψ = k := by
        unfold planeCurve
        have hn : ¬IsUnitVec ψ := hψ
        simp only [hn, false_and, k]
      rw [this]
  rw [e]
  exact hG.ennreal_toReal.piecewise plane_unit_measurableSet measurable_const

/-! ### The common step embedding -/

/-- An integer whose class is within periodic distance `ρ` of zero is within `ρ` of a multiple of
`l`. -/
private theorem plane_near_period {l : ℕ} [NeZero l] (n : ℤ) {ρ : ℕ}
    (hn : min (n : ZMod l).val (-(n : ZMod l)).val ≤ ρ) : ∃ k : ℤ, |n - l * k| ≤ ρ := by
  rcases min_le_iff.1 hn with h1 | h1
  · refine ⟨n / l, ?_⟩
    have e := ZMod.val_intCast (n := l) n
    have h2 : n % (l : ℤ) ≤ ρ := by
      rw [← e]
      exact_mod_cast h1
    have h3 : 0 ≤ n % (l : ℤ) := by
      rw [← e]
      exact Nat.cast_nonneg _
    rw [← Int.emod_def]
    exact abs_le.2 ⟨by omega, h2⟩
  · refine ⟨-(-n / l), ?_⟩
    have e := ZMod.val_intCast (n := l) (-n)
    rw [Int.cast_neg] at e
    have h2 : -n % (l : ℤ) ≤ ρ := by
      rw [← e]
      exact_mod_cast h1
    have h3 : 0 ≤ -n % (l : ℤ) := by
      rw [← e]
      exact Nat.cast_nonneg _
    have e' : n - (l : ℤ) * -(-n / l) = -(-n % (l : ℤ)) := by
      rw [Int.emod_def]
      ring
    rw [e', abs_neg]
    exact abs_le.2 ⟨by omega, h2⟩

/-- The common step embedding for the centre `0`: the mass function of a vector on the torus
supported within distance `ρ` of `0`, with `4ρ + 2 ≤ l`, is that of its copy on one period of the
plane. -/
private theorem plane_lift_mass {l : ℕ} [NeZero l] {h : ℝ} (hh : 0 < h) {ρ : ℕ}
    (hρ : 4 * ρ + 2 ≤ l) {χ : Site l → ℂ} (hχ : ∑ y, ‖χ y‖ ^ 2 = 1) {g : Plane → ℂ}
    (hg : ∀ y : Plane, g y = if (-(l : ℤ) < 2 * y.1 ∧ 2 * y.1 ≤ l) ∧ -(l : ℤ) < 2 * y.2 ∧
      2 * y.2 ≤ l then χ ((y.1 : ZMod l), (y.2 : ZMod l)) else 0)
    (hs : ∀ y : Plane, χ ((y.1 : ZMod l), (y.2 : ZMod l)) ≠ 0 →
      ∃ k : ℤ × ℤ, |y.1 - l * k.1| ≤ ρ ∧ |y.2 - l * k.2| ≤ ρ) :
    HasSum (fun y => ‖g y‖ ^ 2) 1 ∧
      ∀ t : ℝ, 0 ≤ t → torusMass h χ t = boxMass h g t := by
  classical
  have hwin : ∀ y : Plane, |y.1| ≤ ρ → |y.2| ≤ ρ →
      g y = χ ((y.1 : ZMod l), (y.2 : ZMod l)) := by
    intro y h1 h2
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 h2
    rw [hg, ite_eq_left]
    omega
  have hsupp : ∀ y : Plane, g y ≠ 0 → |y.1| ≤ ρ ∧ |y.2| ≤ ρ := by
    intro y hy
    rw [hg] at hy
    split_ifs at hy with hw
    swap
    · exact absurd rfl hy
    obtain ⟨k, k1, k2⟩ := hs y hy
    have key : ∀ n m : ℤ, -(l : ℤ) < 2 * n → 2 * n ≤ l → |n - l * m| ≤ ρ → |n| ≤ ρ := by
      intro n m w1 w2 hm
      obtain ⟨c1, c2⟩ := abs_le.1 hm
      have hm0 : m = 0 := by
        rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
        · have : (l : ℤ) * m ≤ l * (-1) :=
            mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · exact hm0
        · have : (l : ℤ) * 1 ≤ l * m := mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
      rw [hm0, mul_zero, sub_zero] at hm
      exact hm
    exact ⟨key y.1 k.1 hw.1.1 hw.1.2 k1, key y.2 k.2 hw.2.1 hw.2.2 k2⟩
  have hunit : HasSum (fun y => ‖g y‖ ^ 2) 1 := by
    set L : Site l → Plane := fun x => (x.1.valMinAbs, x.2.valMinAbs) with hL
    have hLc : ∀ x : Site l, ((((L x).1 : ℤ) : ZMod l), (((L x).2 : ℤ) : ZMod l)) = x :=
      fun x => Prod.ext (ZMod.coe_valMinAbs _) (ZMod.coe_valMinAbs _)
    have hinj : Function.Injective L := fun x x' hxx => by
      rw [← hLc x, ← hLc x', hxx]
    have hout : ∀ y ∉ Set.range L, ‖g y‖ ^ 2 = 0 := by
      intro y hy
      rw [hg, ite_eq_right, norm_zero, zero_pow two_ne_zero]
      intro hw
      refine hy ⟨((y.1 : ZMod l), (y.2 : ZMod l)), ?_⟩
      have key : ∀ n : ℤ, -(l : ℤ) < 2 * n → 2 * n ≤ l → (n : ZMod l).valMinAbs = n := by
        intro n w1 w2
        exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, Set.mem_Ioc.2 ⟨by omega, by omega⟩⟩
      exact Prod.ext (key y.1 hw.1.1 hw.1.2) (key y.2 hw.2.1 hw.2.2)
    refine (hinj.hasSum_iff hout).1 ?_
    have e : ((fun y => ‖g y‖ ^ 2) ∘ L) = fun x => ‖χ x‖ ^ 2 := by
      funext x
      have w1 := Set.mem_Ioc.1 (ZMod.valMinAbs_mem_Ioc x.1)
      have w2 := Set.mem_Ioc.1 (ZMod.valMinAbs_mem_Ioc x.2)
      have hw : (-(l : ℤ) < 2 * (L x).1 ∧ 2 * (L x).1 ≤ l) ∧ -(l : ℤ) < 2 * (L x).2 ∧
          2 * (L x).2 ≤ l := by
        simp only [hL]
        omega
      rw [Function.comp_apply, hg, ite_eq_left hw, hLc]
    rw [e, ← hχ]
    exact hasSum_fintype _
  refine ⟨hunit, fun t ht => ?_⟩
  have hg1 := plane_unit_le_one hunit
  have hχ1 : ∀ y : Plane, ‖periodic χ y‖ ≤ 1 := fun y =>
    (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      (hχ ▸ Finset.single_le_sum (f := fun x => ‖χ x‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ _))
  have hfull : ∀ s : ℝ, h * (ρ + 1 / 2) ≤ s → boxMass h g s = 1 := by
    intro s hsr
    refine le_antisymm (plane_boxMass_le_one hh hunit s) ?_
    set B : Finset Plane := Finset.Icc (-(ρ : ℤ)) ρ ×ˢ Finset.Icc (-(ρ : ℤ)) ρ with hB
    have h1 : ∑ y ∈ B, ‖g y‖ ^ 2 = 1 := by
      rw [← tsum_eq_sum (L := SummationFilter.unconditional Plane) (s := B)
        (f := fun y => ‖g y‖ ^ 2) fun y hy => ?_]
      · exact hunit.tsum_eq
      by_contra hne
      have hne' : g y ≠ 0 := fun e => hne (by rw [e, norm_zero, zero_pow two_ne_zero])
      obtain ⟨c1, c2⟩ := hsupp y hne'
      exact hy (Finset.mem_product.2 ⟨Finset.mem_Icc.2 (abs_le.1 c1),
        Finset.mem_Icc.2 (abs_le.1 c2)⟩)
    have h2 := plane_ball_mass hh hg1 0 ρ B fun y hy => by
      rw [hB, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hy
      rw [planeDist, max_le_iff, Prod.fst_zero, Prod.snd_zero]
      omega
    rw [h1] at h2
    have hr : (0 : ℝ) ≤ h * (ρ + 1 / 2) := by positivity
    exact h2.trans (plane_boxMass_step hh hg1 hr hsr).1
  have hρl : (4 : ℝ) * ρ + 2 ≤ l := by exact_mod_cast hρ
  obtain ⟨-, hmono, -, hone⟩ := torusMass_spec hh hχ
  have hb0 : (0 : ℝ) ≤ l * h / 2 := by positivity
  have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  rcases le_total t (l * h / 2) with htl | htl
  swap
  · rw [hone t htl, hfull t]
    refine le_trans ?_ htl
    nlinarith [mul_le_mul_of_nonneg_left hρl hh.le, mul_nonneg hh.le hρ0]
  have htm : torusMass h χ t = boxMass h (periodic χ) t := by
    rw [torusMass, min_eq_left htl]
  have hlow : boxMass h g t ≤ boxMass h (periodic χ) t := by
    refine plane_boxMass_le_of_norm hh hχ1 (fun y => ?_) ht
    rw [hg]
    split_ifs
    · exact le_of_eq (by rw [periodic])
    · rw [norm_zero]
      exact norm_nonneg _
  by_cases hgap : 2 * t ≤ h * (l - 2 * ρ - 1)
  swap
  · have h1 : boxMass h g t = 1 := by
      refine hfull t ?_
      nlinarith [mul_le_mul_of_nonneg_left hρl hh.le, mul_nonneg hh.le hρ0, not_le.1 hgap]
    have h2 : torusMass h χ t ≤ 1 :=
      (hmono ht hb0 htl).trans_eq (hone _ le_rfl)
    refine le_antisymm (h2.trans_eq h1.symm) ?_
    rw [htm]
    exact hlow
  rw [htm]
  refine le_antisymm (ciSup_le fun z => ?_) hlow
  by_cases hex : ∃ x0 ∈ Metric.closedBall z t, periodic χ (⌊x0.1 / h⌋, ⌊x0.2 / h⌋) ≠ 0
  swap
  · push Not at hex
    rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_]
    · exact plane_boxMass_nonneg h g t
    rw [stepFun, hex x hx, zero_div, norm_zero, zero_pow two_ne_zero]
  obtain ⟨x0, hx0, hne0⟩ := hex
  obtain ⟨k, k1, k2⟩ := hs _ hne0
  set v : ℝ × ℝ := (-(h * (l * k.1 : ℤ)), -(h * (l * k.2 : ℤ))) with hv
  have hcell : ∀ (u : ℝ) (n : ℤ), ⌊(u + -(h * (n : ℤ))) / h⌋ = ⌊u / h⌋ - n := by
    intro u n
    rw [add_div, neg_div, mul_div_cancel_left₀ _ hh.ne', ← sub_eq_add_neg, Int.floor_sub_intCast]
  have hstep : ∀ (w u u0 : ℝ) (m m' : ℤ), u ∈ Metric.closedBall w t →
      u0 ∈ Metric.closedBall w t → |⌊u0 / h⌋ - l * m| ≤ ρ → |⌊u / h⌋ - l * m'| ≤ ρ →
      m' = m := by
    intro w u u0 m m' hu hu0 hm hm'
    rw [Real.closedBall_eq_Icc] at hu hu0
    have hN : ∀ a b : ℝ, a ≤ b + 2 * t → ⌊a / h⌋ ≤ ⌊b / h⌋ + ((l : ℤ) - 2 * ρ - 1) := by
      intro a b hab
      rw [← Int.floor_add_intCast]
      refine Int.floor_le_floor ?_
      rw [div_add' _ _ _ hh.ne']
      refine div_le_div_of_nonneg_right ?_ hh.le
      push_cast
      linarith
    have d1 := hN u u0 (by linarith [hu.2, hu0.1])
    have d2 := hN u0 u (by linarith [hu0.2, hu.1])
    obtain ⟨c1, c2⟩ := abs_le.1 hm
    obtain ⟨c3, c4⟩ := abs_le.1 hm'
    have e1 : (l : ℤ) * (m' - m) < l * 1 := by
      rw [mul_sub, mul_one]
      omega
    have e2 : (l : ℤ) * (-1) < l * (m' - m) := by
      rw [mul_sub, mul_neg, mul_one]
      omega
    have f1 := lt_of_mul_lt_mul_left e1 (by omega : (0 : ℤ) ≤ l)
    have f2 := lt_of_mul_lt_mul_left e2 (by omega : (0 : ℤ) ≤ l)
    omega
  have hle : ∀ x ∈ Metric.closedBall z t,
      ‖stepFun h (periodic χ) x‖ ^ 2 ≤ ‖stepFun h g (x + v)‖ ^ 2 := by
    intro x hx
    by_cases hne : periodic χ (⌊x.1 / h⌋, ⌊x.2 / h⌋) = 0
    · rw [stepFun, hne, zero_div, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
    obtain ⟨k', k1', k2'⟩ := hs _ hne
    rw [← closedBall_prod_same] at hx hx0
    have m1 := hstep z.1 x.1 x0.1 k.1 k'.1 hx.1 hx0.1 k1 k1'
    have m2 := hstep z.2 x.2 x0.2 k.2 k'.2 hx.2 hx0.2 k2 k2'
    rw [m1] at k1'
    rw [m2] at k2'
    have e : stepFun h g (x + v) = stepFun h (periodic χ) x := by
      have a1 : ⌊(x + v).1 / h⌋ = ⌊x.1 / h⌋ - l * k.1 := hcell x.1 _
      have a2 : ⌊(x + v).2 / h⌋ = ⌊x.2 / h⌋ - l * k.2 := hcell x.2 _
      rw [stepFun, stepFun, a1, a2, hwin _ k1' k2']
      simp only [periodic, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
        zero_mul, sub_zero]
    rw [e]
  have hint : IntegrableOn (fun x => ‖stepFun h g (x + v)‖ ^ 2) (Metric.closedBall z t) := by
    refine Measure.integrableOn_of_bounded (M := h⁻¹ ^ 2) measure_closedBall_lt_top.ne
      ((plane_density_measurable h g).comp (measurable_add_const v)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact plane_density_le hh hg1 _
  refine (setIntegral_mono_on (plane_integrableOn hh hχ1 z t) hint measurableSet_closedBall
    hle).trans ?_
  rw [plane_integral_translate (fun x => ‖stepFun h g x‖ ^ 2)]
  exact plane_le_boxMass hh hg1 ht _

/-- The common step embedding of §69.3 [ss:limit:3]: a vector on the torus that vanishes outside a
ball of radius `ρ` with `4ρ + 2 ≤ l` has the curve of its lift to the plane. -/
theorem torusCurve_lift {l : ℕ} [NeZero l] {h : ℝ} (hh : 0 < h) (sg : ℝ) (a : Site l) {ρ : ℕ}
    (hρ : 4 * ρ + 2 ≤ l) (ψ : Site l → ℂ) (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1)
    (hs : ∀ y, ρ < torusDist y a → ψ y = 0) :
    torusCurve h ψ = planeCurve h (torusLift sg a ψ) := by
  set χ : Site l → ℂ := fun y => ψ (y + a) with hχdef
  have hχ : ∑ y, ‖χ y‖ ^ 2 = 1 :=
    (Equiv.sum_comp (Equiv.addRight a) fun y => ‖ψ y‖ ^ 2).trans hψ
  set g : Plane → ℂ := fun y => if (-(l : ℤ) < 2 * y.1 ∧ 2 * y.1 ≤ l) ∧ -(l : ℤ) < 2 * y.2 ∧
    2 * y.2 ≤ l then χ ((y.1 : ZMod l), (y.2 : ZMod l)) else 0 with hgdef
  have hlift : planeCurve h (torusLift sg a ψ) = planeCurve h g := by
    refine planeCurve_congr h fun y => ?_
    have hst : ‖stagger sg y‖ = 1 := by
      unfold stagger
      split_ifs <;> simp
    simp only [torusLift, hgdef, hχdef]
    split_ifs
    · rw [norm_mul, hst, one_mul, add_comm a]
    · rfl
  have hsupp : ∀ y : Plane, χ ((y.1 : ZMod l), (y.2 : ZMod l)) ≠ 0 →
      ∃ k : ℤ × ℤ, |y.1 - l * k.1| ≤ ρ ∧ |y.2 - l * k.2| ≤ ρ := by
    intro y hy
    have hd : torusDist (((y.1 : ZMod l), (y.2 : ZMod l)) + a) a ≤ ρ :=
      not_lt.1 fun hlt => hy (hs _ hlt)
    rw [torusDist, max_le_iff, cyclicDist, cyclicDist, Prod.fst_add, Prod.snd_add,
      add_sub_cancel_right, add_sub_cancel_right, sub_add_cancel_right,
      sub_add_cancel_right] at hd
    obtain ⟨k1, h1⟩ := plane_near_period y.1 hd.1
    obtain ⟨k2, h2⟩ := plane_near_period y.2 hd.2
    exact ⟨(k1, k2), h1, h2⟩
  obtain ⟨hu, hmass⟩ := plane_lift_mass hh hρ hχ (g := g) (fun _ => rfl) hsupp
  rw [← torusCurve_shift hh ψ a, hlift]
  have hunit : IsUnitVec g := (plane_unit_iff g).2 hu
  refine dist_le_zero.1 ((curve_dist_le_iff _ _ le_rfl).2 fun t ht => ?_)
  rw [torusCurve_fn hh hχ ht, planeCurve_fn hh hunit ht, hmass t ht, sub_self, abs_zero]

end AndersonEdge
