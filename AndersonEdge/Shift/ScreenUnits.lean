module

public import AndersonEdge.Removal.Start
public import AndersonEdge.Screen.Current
public import AndersonEdge.Screen.Recurrence

/-!
# The screen in units

The bounds of the screen at time zero, with distances in units, from the mean power absorbed beyond
the layers of tiles, §61.3 [ss:screencheck:3]; the tori with few tiles; and the estimate
(61.1) [disp:screencheck:1] for all pairs of marks and probes.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Screen Anderson2D.Transmission Anderson2D.Sampling

/-! ### Finite matrices -/

section Finite

open Matrix

variable {N : ℕ} [NeZero N]

/-- The Hamiltonian on the torus is symmetric. -/
private lemma screenUnits_ham_symm (v : Site N → ℝ) : (torusHam N v)ᵀ = torusHam N v := by
  simpa [physHam] using
    Anderson2D.Variation.physHam_symm (ncp := 0) v (fun _ => 0) ∅ (fun _ => 0)

/-- The squared entries of `S - 1` are `4 a_x a_y |G_{xy}|²`. -/
private lemma screenUnits_entry (H : Matrix (Site N) (Site N) ℝ) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) (x y : Site N) :
    ‖(scatMatrix H a E 0 - 1) x y‖ ^ 2 = 4 * (a x * a y * ‖scatResolvent H a E 0 x y‖ ^ 2) := by
  rw [Matrix.sub_apply, masked_scat_apply, add_sub_cancel_left, norm_mul, norm_mul, norm_mul,
    norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    mul_pow, mul_pow, Real.sq_sqrt (ha x), Real.sq_sqrt (ha y), Complex.norm_ofNat]
  ring

/-- A column of `S - 1` has squared norm at most four. -/
private lemma screenUnits_col (v : Site N → ℝ) {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ)
    (x : Site N) : ∑ y, ‖(scatMatrix (torusHam N v) a E 0 - 1) y x‖ ^ 2 ≤ 4 := by
  obtain ⟨hU, hT⟩ := masked_scat_unitary (screenUnits_ham_symm v) ha E
  set S := scatMatrix (torusHam N v) a E 0
  have h1 : ∑ y, ‖S y x‖ ^ 2 = 1 := by
    rw [← masked_row_sum hU x]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Matrix.transpose_apply S x y, hT]
  have h2 : ∑ y, ‖(1 : Matrix (Site N) (Site N) ℂ) y x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [Matrix.one_apply_ne hy]; simp) (by simp)]
    simp
  calc ∑ y, ‖(S - 1) y x‖ ^ 2
      ≤ ∑ y, (2 * ‖S y x‖ ^ 2 + 2 * ‖(1 : Matrix (Site N) (Site N) ℂ) y x‖ ^ 2) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [Matrix.sub_apply]
        have h3 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le (S y x) ((1 : Matrix (Site N) (Site N) ℂ) y x)) 2
        nlinarith [sq_nonneg (‖S y x‖ - ‖(1 : Matrix (Site N) (Site N) ℂ) y x‖)]
    _ = 4 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
        norm_num

end Finite

/-! ### Distances -/

/-- Twice the cyclic distance is at most the side. -/
private lemma screenUnits_cyc_le {N : ℕ} [NeZero N] (x y : ZMod N) : 2 * cyclicDist x y ≤ N := by
  unfold cyclicDist
  have h1 : (x - y).val + (y - x).val ≤ N := by
    rw [← neg_sub x y, ZMod.neg_val]
    have := ZMod.val_lt (x - y)
    split_ifs with h
    · simp [h]
    · omega
  omega

/-- Twice the distance on the torus is at most the side. -/
private lemma screenUnits_dist_le {N : ℕ} [NeZero N] (x y : Site N) : 2 * torusDist x y ≤ N := by
  have h1 := screenUnits_cyc_le x.1 y.1
  have h2 := screenUnits_cyc_le x.2 y.2
  unfold torusDist
  omega

/-- The distance of a site from itself is zero. -/
private lemma screenUnits_dist_self {N : ℕ} [NeZero N] (x : Site N) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- The cyclic distance is at most the modulus of every integer representing the difference. -/
private lemma screenUnits_cyc_int {N : ℕ} [NeZero N] (x y : ZMod N) (n : ℤ)
    (h : x - y = (n : ZMod N)) : cyclicDist x y ≤ n.natAbs := by
  have h1 : cyclicDist x y = (x - y).valMinAbs.natAbs := by
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
    split_ifs with h0
    · simp [h0]
    · rfl
  rw [h1]
  exact ZMod.natAbs_min_of_le_div_two N _ _ (by rw [ZMod.coe_valMinAbs, h])
    (ZMod.natAbs_valMinAbs_le _)

/-- One coordinate of the comparison of the distance of two sites with the one of their tiles. -/
private lemma screenUnits_cyc_tile {P m N : ℕ} [NeZero P] [NeZero m] [NeZero N] (hN : N = m * P)
    (x y : ZMod N) : cyclicDist x y + 1 ≤
      (cyclicDist ((y.val / P : ℕ) : ZMod m) ((x.val / P : ℕ) : ZMod m) + 1) * P := by
  set α := x.val / P
  set β := y.val / P
  have hP : 0 < P := Nat.pos_of_neZero P
  set δ : ZMod m := ((β : ℕ) : ZMod m) - ((α : ℕ) : ZMod m) with hδ
  have h1 : cyclicDist ((β : ℕ) : ZMod m) ((α : ℕ) : ZMod m) = δ.valMinAbs.natAbs := by
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, hδ, ← neg_sub ((β : ℕ) : ZMod m), ZMod.neg_val]
    split_ifs with h0
    · simp [h0]
    · rfl
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (β : ℤ) - α - δ.valMinAbs = m * j := by
    have h2 : (((β : ℤ) - α - δ.valMinAbs : ℤ) : ZMod m) = 0 := by
      rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.coe_valMinAbs,
        hδ, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 h2
  have h3 : x - y = ((-(δ.valMinAbs * P) + ((x.val % P : ℕ) - (y.val % P : ℕ) : ℤ) : ℤ) :
      ZMod N) := by
    have hx : (x.val : ℤ) = P * α + (x.val % P : ℕ) := by exact_mod_cast (Nat.div_add_mod _ _).symm
    have hy : (y.val : ℤ) = P * β + (y.val % P : ℕ) := by exact_mod_cast (Nat.div_add_mod _ _).symm
    have h4 : (x.val : ℤ) - y.val =
        -(δ.valMinAbs * P) + ((x.val % P : ℕ) - (y.val % P : ℕ) : ℤ) + (N : ℤ) * (-j) := by
      have hN' : (N : ℤ) = m * P := by exact_mod_cast hN
      linear_combination hx - hy - (P : ℤ) * hj + j * hN'
    have h5 : x - y = (((x.val : ℤ) - y.val : ℤ) : ZMod N) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [h5, h4]
    push_cast
    rw [ZMod.natCast_self]
    ring
  have h6 := screenUnits_cyc_int x y _ h3
  have h7 := Nat.mod_lt x.val hP
  have h8 := Nat.mod_lt y.val hP
  have h9 : (-(δ.valMinAbs * P) + ((x.val % P : ℕ) - (y.val % P : ℕ) : ℤ)).natAbs + 1 ≤
      δ.valMinAbs.natAbs * P + P := by
    have h10 := Int.natAbs_add_le (-(δ.valMinAbs * P)) ((x.val % P : ℕ) - (y.val % P : ℕ) : ℤ)
    rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at h10
    omega
  rw [h1, add_mul, one_mul]
  omega

/-! ### The entries in the sample -/

section Sample

open Matrix

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] {s : TileScale} {t : Tile b q}
  {ν : Measure ℝ}

/-- The distance of a site from itself in units is zero. -/
private lemma screenUnits_unit_self (x : Site (b * m * q)) : unitDist x x = 0 := by
  unfold unitDist
  rw [screenUnits_dist_self, Nat.cast_zero, zero_div]

omit [NeZero m] in
/-- The strengths at time zero are nonnegative. -/
private lemma screenUnits_str_nonneg (h : t.IsTileLaw s) (w : Site m → t.Sample)
    (z : Site (b * m * q)) : 0 ≤ atCentres b q m (startStr s w) z := by
  unfold atCentres startStr
  split_ifs
  exacts [h.p_pos.le, h.late_nonneg.2, le_rfl, le_rfl]

omit [NeZero m] in
/-- So are the strengths with further absorbers. -/
private lemma screenUnits_add_nonneg (h : t.IsTileLaw s) {pr : Site (b * m * q) → ℝ}
    (hpr : ∀ z, 0 ≤ pr z) (w : Site m → t.Sample) (z : Site (b * m * q)) :
    0 ≤ (atCentres b q m (startStr s w) + pr) z :=
  add_nonneg (screenUnits_str_nonneg h w z) (hpr z)

/-- A unit probe has nonnegative strengths. -/
private lemma screenUnits_single {N : ℕ} (x z : Site N) :
    0 ≤ (Pi.single x 1 : Site N → ℝ) z := by
  rw [Pi.single_apply]
  split_ifs <;> norm_num

/-- The entries of the scattering matrix with further absorbers are measurable in the sample. -/
private lemma screenUnits_meas (pr : Site (b * m * q) → ℝ) (i j : Site (b * m * q)) :
    Measurable fun w : Site m → t.Sample =>
      scatMatrix (startHam s t m w) (atCentres b q m (startStr s w) + pr) s.E 0 i j := by
  refine masked_meas_scat _ _ _ (fun k l => ?_) (fun z => ?_) i j
  · have hv : Measurable fun w : Site m → t.Sample =>
        gluePot b q m s.M (fun c => (w c).2.2) k := by
      unfold gluePot
      exact ((measurable_pi_apply (tilePos b q m k)).comp (measurable_snd.comp
        (measurable_snd.comp (measurable_pi_apply (tileOf b q m k))))).div_const _
    simp only [startHam, torusHam, Matrix.add_apply, Matrix.diagonal_apply]
    exact measurable_const.add (Measurable.ite (MeasurableSet.const _) hv measurable_const)
  · refine (masked_meas_atCentres _ (fun c => ?_) z).add measurable_const
    have hc : ∀ k : Fin 3, MeasurableSet {w : Site m → t.Sample | (w c).1 = k} := fun k =>
      (measurable_fst.comp (measurable_pi_apply c)) (measurableSet_singleton k)
    unfold startStr
    exact Measurable.ite (hc 1) measurable_const
      (Measurable.ite (hc 2) measurable_const measurable_const)

/-- The law of the tiles is a probability law. -/
private lemma screenUnits_prob (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) : IsProbabilityMeasure (startLaw s t ν m) := by
  have := t.law_isProbability h hν hR
  unfold startLaw
  infer_instance

/-- Every squared entry of `S - 1` is at most four. -/
private lemma screenUnits_entry_le (h : t.IsTileLaw s) {pr : Site (b * m * q) → ℝ}
    (hpr : ∀ z, 0 ≤ pr z) (w : Site m → t.Sample) (y x : Site (b * m * q)) :
    ‖(scatMatrix (startHam s t m w) (atCentres b q m (startStr s w) + pr) s.E 0 - 1) y x‖ ^ 2 ≤
      4 := by
  unfold startHam
  exact (Finset.single_le_sum (f := fun y => ‖(scatMatrix (torusHam (b * m * q)
    (gluePot b q m s.M fun c => (w c).2.2)) (atCentres b q m (startStr s w) + pr) s.E 0 - 1)
      y x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)).trans
    (screenUnits_col _ (screenUnits_add_nonneg h hpr w) _ x)

/-- The squared entries are integrable. -/
private lemma screenUnits_int (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) {pr : Site (b * m * q) → ℝ} (hpr : ∀ z, 0 ≤ pr z)
    (y x : Site (b * m * q)) : Integrable (fun w => ‖(scatMatrix (startHam s t m w)
      (atCentres b q m (startStr s w) + pr) s.E 0 - 1) y x‖ ^ 2) (startLaw s t ν m) := by
  have := screenUnits_prob (m := m) h hν hR
  refine masked_integrable (C := 4) ?_ fun w => ?_
  · simp only [Matrix.sub_apply]
    exact ((screenUnits_meas pr y x).sub measurable_const).norm.pow_const 2
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact screenUnits_entry_le h hpr w y x

/-- So are their weighted sums over a column. -/
private lemma screenUnits_int_sum (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) {pr : Site (b * m * q) → ℝ} (hpr : ∀ z, 0 ≤ pr z)
    (x : Site (b * m * q)) (f : Site (b * m * q) → ℝ) :
    Integrable (fun w => ∑ y, f y * ‖(scatMatrix (startHam s t m w)
      (atCentres b q m (startStr s w) + pr) s.E 0 - 1) y x‖ ^ 2) (startLaw s t ν m) :=
  integrable_finsetSum _ fun y _ => (screenUnits_int h hν hR hpr y x).const_mul _

/-- Without the second alternative no tile has the status `2`. -/
private lemma screenUnits_status (ν : Measure ℝ) (h : t.IsTileLaw s) (hp : s.p' = 0) :
    ∀ᵐ w ∂startLaw s t ν m, ∀ c, (w c).1 ≠ 2 := by
  have := h.prior
  have : IsProbabilityMeasure t.present := ⟨h.mass⟩
  have : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  have : IsFiniteMeasure ((tileGauss (b * q)).withDensity (t.absent s ν)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top ?_)
    refine (lintegral_mono fun x => (tsub_le_self : t.absent s ν x ≤ 1)).trans ?_
    simp
  have : IsFiniteMeasure (ENNReal.ofReal s.p • t.present) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hlaw : t.law s ν = (Measure.dirac 1).prod (ENNReal.ofReal s.p • t.present) +
      (Measure.dirac 0).prod (t.prior.prod ((tileGauss (b * q)).withDensity (t.absent s ν))) := by
    unfold Tile.law
    rw [hp, ENNReal.ofReal_zero, zero_smul, Measure.prod_zero, add_zero]
  have : IsFiniteMeasure (t.law s ν) := by
    rw [hlaw]
    infer_instance
  have h0 : ∀ (i : Fin 3) (μ : Measure (t.Lab × TileField (b * q))) [SFinite μ], i ≠ 2 →
      ∀ᵐ x ∂(Measure.dirac i).prod μ, x.1 ≠ 2 := fun i μ _ hi =>
    Measure.quasiMeasurePreserving_fst.ae ((ae_dirac_iff
      (measurableSet_singleton (2 : Fin 3)).compl).2 hi)
  have h1 : ∀ᵐ x ∂t.law s ν, x.1 ≠ 2 := by
    rw [hlaw, ae_add_measure_iff]
    exact ⟨h0 1 _ (by decide), h0 0 _ (by decide)⟩
  rw [ae_all_iff]
  intro c
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Site m => t.law s ν) (i := c)).eventually h1

/-- The absorbed power is a quarter of the squared entry of `S - 1`. -/
private lemma screenUnits_absorbed (hs : 0 ≤ s.p) {pr : Site (b * m * q) → ℝ}
    (hpr : ∀ z, 0 ≤ pr z) (x₀ : Site (b * m * q))
    (r : (Site m → Fin 3) × (Site (b * m * q) → ℝ)) (y : Site (b * m * q)) :
    absorbed s pr x₀ r y = 1 / 4 * ‖(scatMatrix (torusHam (b * m * q)
      fun x => r.2 x / Real.sqrt s.M) (markStr b q s.p pr r.1) s.E 0 - 1) y x₀‖ ^ 2 := by
  have ha : ∀ z, 0 ≤ markStr b q s.p pr r.1 z := fun z => by
    unfold markStr atCentres
    refine add_nonneg ?_ (hpr z)
    by_cases hz : tilePos b q m z = tileCtr b q
    · rw [ite_eq_left hz]
      simp only []
      split_ifs
      exacts [hs, le_rfl]
    · rw [ite_eq_right hz]
  rw [screenUnits_entry _ ha]
  simp only [absorbed, srcCol]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (ha x₀)]
  ring

/-- The power absorbed beyond `k` layers of tiles as an average over the tiles. -/
private lemma screenUnits_far (h : t.IsTileLaw s) (hp : s.p' = 0) {pr : Site (b * m * q) → ℝ}
    (hpr : ∀ z, 0 ≤ pr z) (x₀ : Site (b * m * q)) (k : ℕ) :
    farPower t s ν pr x₀ k = ∫ w, ∑ y,
      (if k ≤ torusDist (tileOf b q m y) (tileOf b q m x₀) then (1 / 4 : ℝ) else 0) *
        ‖(scatMatrix (startHam s t m w) (atCentres b q m (startStr s w) + pr) s.E 0 - 1) y x₀‖ ^ 2
          ∂startLaw s t ν m := by
  have hΦ : Measurable fun w : Site m → t.Sample =>
      ((fun c => (w c).1, glueField fun c => (w c).2.2) :
        (Site m → Fin 3) × (Site (b * m * q) → ℝ)) := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun c =>
      measurable_fst.comp (measurable_pi_apply c)) (measurable_pi_iff.2 fun x => ?_)
    unfold glueField
    exact (measurable_pi_apply (tilePos b q m x)).comp (measurable_snd.comp
      (measurable_snd.comp (measurable_pi_apply (tileOf b q m x))))
  have hmeas : ∀ y, Measurable fun r : (Site m → Fin 3) × (Site (b * m * q) → ℝ) =>
      absorbed s pr x₀ r y := fun y => by
    simp only [screenUnits_absorbed h.p_pos.le hpr, Matrix.sub_apply]
    refine (((masked_meas_scat _ _ _ (fun k l => ?_) (fun z => ?_) y x₀).sub
      measurable_const).norm.pow_const 2).const_mul _
    · simp only [torusHam, Matrix.add_apply, Matrix.diagonal_apply]
      exact measurable_const.add (Measurable.ite (MeasurableSet.const _)
        (((measurable_pi_apply k).comp measurable_snd).div_const _) measurable_const)
    · unfold markStr
      refine (masked_meas_atCentres _ (fun c => ?_) z).add measurable_const
      have hc : MeasurableSet {r : (Site m → Fin 3) × (Site (b * m * q) → ℝ) | r.1 c = 1} :=
        ((measurable_pi_apply c).comp measurable_fst) (measurableSet_singleton 1)
      exact Measurable.ite hc measurable_const measurable_const
  have hF : Measurable fun r : (Site m → Fin 3) × (Site (b * m * q) → ℝ) =>
      ∑ y, if k ≤ torusDist (tileOf b q m y) (tileOf b q m x₀) then absorbed s pr x₀ r y
        else 0 :=
    Finset.measurable_sum _ fun y _ => Measurable.ite (MeasurableSet.const _) (hmeas y)
      measurable_const
  unfold farPower markField
  rw [integral_map hΦ.aemeasurable hF.aestronglyMeasurable]
  refine integral_congr_ae ((screenUnits_status ν h hp).mono fun w hw => ?_)
  refine Finset.sum_congr rfl fun y _ => ?_
  have hstr : markStr b q s.p pr (fun c => (w c).1) = atCentres b q m (startStr s w) + pr := by
    have h1 : (fun c => if (w c).1 = 1 then s.p else 0) = startStr s w := by
      funext c
      unfold startStr
      rw [ite_eq_right (hw c)]
    funext z
    unfold markStr
    rw [h1, Pi.add_apply]
  have hham : torusHam (b * m * q) (fun x => glueField (fun c => (w c).2.2) x / Real.sqrt s.M) =
      startHam s t m w := by
    have h1 : (fun x => glueField (fun c => (w c).2.2) x / Real.sqrt s.M) =
        gluePot b q m s.M fun c => (w c).2.2 := by
      funext x
      simp only [glueField, gluePot]
    rw [h1, startHam]
  split_ifs with hk
  · rw [screenUnits_absorbed h.p_pos.le hpr, hstr, hham]
  · rw [zero_mul]

/-- The scattering matrix at time zero has no further absorbers. -/
private lemma screenUnits_sites (w : Site m → t.Sample) : startSites s t m w =
    scatMatrix (startHam s t m w) (atCentres b q m (startStr s w) + 0) s.E 0 := by
  rw [add_zero, startSites]

/-- The squared entry between two unit probes, from the entry of `S - 1`. -/
private lemma screenUnits_probe (h : t.IsTileLaw s) (x y : Site (b * m * q))
    (w : Site m → t.Sample) : ‖startProbe s t m x y w x y‖ ^ 2 ≤
      1 / 4 * ‖(scatMatrix (startHam s t m w) (atCentres b q m (startStr s w) +
        (Pi.single x 1 + Pi.single y 1)) s.E 0 - 1) x y‖ ^ 2 := by
  have ha := screenUnits_add_nonneg (pr := Pi.single x 1 + Pi.single y 1) h
    (fun z => add_nonneg (screenUnits_single x z) (screenUnits_single y z)) w
  have hx : 1 ≤ (atCentres b q m (startStr s w) + (Pi.single x 1 + Pi.single y 1) :
        Site (b * m * q) → ℝ) x := by
    simp only [Pi.add_apply, Pi.single_eq_same]
    linarith [screenUnits_str_nonneg h w x, screenUnits_single y x]
  have hy : 1 ≤ (atCentres b q m (startStr s w) + (Pi.single x 1 + Pi.single y 1) :
        Site (b * m * q) → ℝ) y := by
    simp only [Pi.add_apply, Pi.single_eq_same]
    linarith [screenUnits_str_nonneg h w y, screenUnits_single x y]
  rw [screenUnits_entry _ ha, startProbe, add_assoc]
  have h1 := le_mul_of_one_le_left (sq_nonneg ‖scatResolvent (startHam s t m w)
    (atCentres b q m (startStr s w) + (Pi.single x 1 + Pi.single y 1)) s.E 0 x y‖)
    (one_le_mul_of_one_le_of_one_le hx hy)
  linarith

end Sample

/-! ### Statements -/

section Units

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- The distance in units is less than the pitch times one plus the distance of the tiles. -/
theorem unitDist_lt (x y : Site (b * m * q)) :
    unitDist x y < ((torusDist (tileOf b q m y) (tileOf b q m x) : ℝ) + 1) * b := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  have h1 := screenUnits_cyc_tile (P := b * q) (m := m) (N := b * m * q) (by ring) x.1 y.1
  have h2 := screenUnits_cyc_tile (P := b * q) (m := m) (N := b * m * q) (by ring) x.2 y.2
  have h3 : torusDist x y < (torusDist (tileOf b q m y) (tileOf b q m x) + 1) * (b * q) := by
    unfold torusDist tileOf
    refine max_lt ?_ ?_
    · refine Nat.lt_of_succ_le (h1.trans (Nat.mul_le_mul_right _ ?_))
      exact Nat.succ_le_succ (le_max_left _ _)
    · refine Nat.lt_of_succ_le (h2.trans (Nat.mul_le_mul_right _ ?_))
      exact Nat.succ_le_succ (le_max_right _ _)
  unfold unitDist
  rw [div_lt_iff₀ hq]
  have h4 : (torusDist x y : ℝ) <
      (((torusDist (tileOf b q m y) (tileOf b q m x) + 1) * (b * q) : ℕ) : ℝ) := by
    exact_mod_cast h3
  refine h4.trans_eq ?_
  push_cast
  ring

variable {s : TileScale} {t : Tile b q} {ν : Measure ℝ}

/-- Sites at distance at least `(k + 1) b` units are in tiles at distance more than `k`. -/
private lemma screenUnits_layer_le {x y : Site (b * m * q)} {k : ℕ}
    (hxy : ((k + 1) * b : ℝ) ≤ unitDist x y) :
    k ≤ torusDist (tileOf b q m y) (tileOf b q m x) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_neZero b
  have h1 := lt_of_mul_lt_mul_right (hxy.trans_lt (unitDist_lt x y)) hb.le
  have h2 : (k : ℝ) < torusDist (tileOf b q m y) (tileOf b q m x) := by linarith
  exact_mod_cast h2.le

/-- Two sites at positive distance in units are different. -/
private lemma screenUnits_ne {x y : Site (b * m * q)} (hxy : 0 < unitDist x y) : x ≠ y := by
  rintro rfl
  rw [screenUnits_unit_self] at hxy
  exact lt_irrefl _ hxy

/-- The number of layers times the pitch is positive. -/
private lemma screenUnits_layer_pos (b k : ℕ) [NeZero b] : (0 : ℝ) < (k + 1) * b := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_neZero b
  positivity

/-- The layer profile of a scattering column, §61.3 [ss:screencheck:3]: the squared entries are four
times the absorbed powers. -/
theorem unit_layer (h : t.IsTileLaw s) (hp : s.p' = 0) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (c : Site m) {k : ℕ} (hk : 1 ≤ k) :
    ∫ w, ∑ y, (if ((k + 1) * b : ℝ) ≤ unitDist (centreSite b q m c) y then
      ‖startSites s t m w y (centreSite b q m c)‖ ^ 2 else 0) ∂startLaw s t ν m ≤
      4 * farPower t s ν 0 (centreSite b q m c) k := by
  have h0 : ∀ z : Site (b * m * q), 0 ≤ (0 : Site (b * m * q) → ℝ) z := fun _ => le_rfl
  rw [screenUnits_far h hp h0, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun w => Finset.sum_nonneg fun y _ => ?_)
    ((screenUnits_int_sum h hν hR h0 _ _).const_mul 4) (ae_of_all _ fun w => ?_)
  · split_ifs
    exacts [sq_nonneg _, le_rfl]
  · simp only []
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs with h1 h2 h2
    · have hne := screenUnits_ne ((screenUnits_layer_pos b k).trans_le h1)
      rw [screenUnits_sites, Matrix.sub_apply, Matrix.one_apply_ne hne.symm, sub_zero]
      exact le_of_eq (by ring)
    · exact absurd (screenUnits_layer_le h1) h2
    · positivity
    · simp

/-- The layer profile of two unit probes, §61.3 [ss:screencheck:3]. -/
theorem unit_probes (h : t.IsTileLaw s) (hp : s.p' = 0) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (x y : Site (b * m * q)) {k : ℕ} (hk : 1 ≤ k)
    (hxy : ((k + 1) * b : ℝ) ≤ unitDist x y) :
    ∫ w, ‖startProbe s t m x y w x y‖ ^ 2 ∂startLaw s t ν m ≤
      farPower t s ν (Pi.single x 1 + Pi.single y 1) x k := by
  have hpr : ∀ z, 0 ≤ (Pi.single x 1 + Pi.single y 1 : Site (b * m * q) → ℝ) z := fun z =>
    add_nonneg (screenUnits_single x z) (screenUnits_single y z)
  rw [screenUnits_far h hp hpr]
  refine integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _)
    (screenUnits_int_sum h hν hR hpr _ _) (ae_of_all _ fun w => ?_)
  refine (screenUnits_probe h x y w).trans ?_
  have hT := (masked_scat_unitary (screenUnits_ham_symm (gluePot b q m s.M fun c => (w c).2.2))
    (screenUnits_add_nonneg h hpr w) s.E).2
  have hS : (scatMatrix (startHam s t m w) (atCentres b q m (startStr s w) +
      (Pi.single x 1 + Pi.single y 1)) s.E 0 - 1) x y =
      (scatMatrix (startHam s t m w) (atCentres b q m (startStr s w) +
      (Pi.single x 1 + Pi.single y 1)) s.E 0 - 1) y x := by
    unfold startHam
    rw [Matrix.sub_apply, Matrix.sub_apply, ← Matrix.transpose_apply (scatMatrix _ _ _ _) y x, hT,
      ← Matrix.transpose_apply (1 : Matrix (Site (b * m * q)) (Site (b * m * q)) ℂ) y x,
      Matrix.transpose_one]
  rw [hS]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun z _ => ?_) (Finset.mem_univ y))
  · rw [ite_eq_left (screenUnits_layer_le hxy)]
  · refine mul_nonneg ?_ (sq_nonneg _)
    split_ifs <;> norm_num

/-- The fourth moment of a scattering column, §61.1 [ss:screencheck:1] and §61.3
[ss:screencheck:3], from the decay with the loss `A₁` of one layer. -/
theorem unit_moment (h : t.IsTileLaw s) (hp : s.p' = 0) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (c : Site m) {l A₁ δ : ℝ} (hl : 0 ≤ l) (hA : 1 ≤ A₁) (hδ : 0 ≤ δ)
    (hF : ∀ k : ℕ, 4 ≤ k → farPower t s ν 0 (centreSite b q m c) k ≤
      Real.exp (-((k - 3 : ℝ) / A₁)) + δ) :
    ∫ w, ∑ y, (l * unitDist (centreSite b q m c) y) ^ 4 *
      ‖(startSites s t m w - 1) y (centreSite b q m c)‖ ^ 2 ∂startLaw s t ν m ≤
        4 * (l * b) ^ 4 * (256 + 346 * A₁ ^ 4 + ((m : ℝ) + 1) ^ 4 * δ) := by
  have h0 : ∀ z : Site (b * m * q), 0 ≤ (0 : Site (b * m * q) → ℝ) z := fun _ => le_rfl
  have := screenUnits_prob (m := m) h hν hR
  set o := centreSite b q m c
  set d : Site (b * m * q) → ℕ := fun y => torusDist (tileOf b q m y) (tileOf b q m o) with hd
  set e : Site (b * m * q) → (Site m → t.Sample) → ℝ := fun y w => ‖(scatMatrix (startHam s t m w)
    (atCentres b q m (startStr s w) + 0) s.E 0 - 1) y o‖ ^ 2 with he
  set g : Site (b * m * q) → ℝ := fun y => ∫ w, e y w ∂startLaw s t ν m with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y => integral_nonneg fun w => sq_nonneg _
  have hsum : ∀ f : Site (b * m * q) → ℝ,
      ∫ w, ∑ y, f y * e y w ∂startLaw s t ν m = ∑ y, f y * g y := fun f => by
    rw [integral_finsetSum _ fun y _ => (screenUnits_int h hν hR h0 y o).const_mul _]
    exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
  have hdm : ∀ y, d y < m + 1 := fun y => by
    have := screenUnits_dist_le (tileOf b q m y) (tileOf b q m o)
    simp only [hd]
    omega
  -- the mean power absorbed at each distance of the tiles
  set a : ℕ → ℝ := fun j => ∑ y with d y = j, 1 / 4 * g y with ha
  have hφ : ∀ φ : ℕ → ℝ, ∑ j ∈ Finset.range (m + 1), φ j * a j =
      ∑ y, φ (d y) * (1 / 4 * g y) := fun φ => by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (m + 1)) (g := d)
      fun y _ => Finset.mem_range.2 (hdm y)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.1 hy).2]
  have ha0 : ∀ j, 0 ≤ a j := fun j =>
    Finset.sum_nonneg fun y _ => mul_nonneg (by norm_num) (hg0 y)
  have ha1 : ∑ j ∈ Finset.range (m + 1), a j ≤ 1 := by
    have h1 := hφ fun _ => 1
    simp only [one_mul] at h1
    rw [h1, ← hsum]
    refine (integral_mono_of_nonneg (ae_of_all _ fun w => Finset.sum_nonneg fun y _ =>
      mul_nonneg (by norm_num) (sq_nonneg _)) (integrable_const (1 : ℝ))
      (ae_of_all _ fun w => ?_)).trans (by simp)
    simp only [he]
    rw [← Finset.mul_sum]
    unfold startHam
    linarith [screenUnits_col (gluePot b q m s.M fun c => (w c).2.2)
      (screenUnits_add_nonneg h h0 w) s.E o]
  have haF : ∀ k, 4 ≤ k → k < m + 1 → ∑ j ∈ Finset.Ico k (m + 1), a j ≤
      Real.exp (-((k - 3 : ℝ) / A₁)) + δ := fun k hk _ => by
    refine le_of_eq_of_le ?_ (hF k hk)
    have h1 := hφ fun j => if k ≤ j then 1 else 0
    have h2 : Finset.Ico k (m + 1) = (Finset.range (m + 1)).filter fun j => k ≤ j := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      exact and_comm
    rw [h2, Finset.sum_filter, screenUnits_far h hp h0, hsum]
    simp only [ite_mul, one_mul, zero_mul] at h1 ⊢
    exact h1
  have hab := layer_abel hA hδ ha0 ha1 haF
  rw [hφ] at hab
  have hlb : (0 : ℝ) ≤ (l * b) ^ 4 := by positivity
  calc ∫ w, ∑ y, (l * unitDist o y) ^ 4 * ‖(startSites s t m w - 1) y o‖ ^ 2 ∂startLaw s t ν m
      ≤ ∫ w, ∑ y, ((l * b) ^ 4 * ((d y : ℝ) + 1) ^ 4) * e y w ∂startLaw s t ν m := by
        refine integral_mono_of_nonneg (ae_of_all _ fun w => Finset.sum_nonneg fun y _ =>
          mul_nonneg (Even.pow_nonneg (by decide) _) (sq_nonneg _))
          (screenUnits_int_sum h hν hR h0 _ _) (ae_of_all _ fun w => ?_)
        refine Finset.sum_le_sum fun y _ => ?_
        simp only [he]
        rw [screenUnits_sites]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← mul_pow]
        have hu : 0 ≤ unitDist o y := by unfold unitDist; positivity
        refine pow_le_pow_left₀ (mul_nonneg hl hu) ?_ 4
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hl
        rw [mul_comm]
        exact (unitDist_lt o y).le
    _ = 4 * (l * b) ^ 4 * ∑ y, ((d y : ℝ) + 1) ^ 4 * (1 / 4 * g y) := by
        rw [hsum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ 4 * (l * b) ^ 4 * (256 + 346 * A₁ ^ 4 + ((m : ℝ) + 1) ^ 4 * δ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        push_cast at hab
        exact hab

/-- The torus with at most nine tiles on a side: there are no far layers, and the fourth moment is
bounded by unitarity. -/
theorem small_screen (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hm : m ≤ 9) {l Pe η δ : ℝ} (hl : 0 ≤ l) (hδ : 0 ≤ δ)
    (hP : 4 * (5 * (l * b)) ^ 4 ≤ Real.exp ((8 + η) * Pe)) : LayerScreen s t ν m l Pe η δ := by
  have h0 : ∀ z : Site (b * m * q), 0 ≤ (0 : Site (b * m * q) → ℝ) z := fun _ => le_rfl
  have := screenUnits_prob (m := m) h hν hR
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_neZero b
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  have hdist : ∀ x y : Site (b * m * q), unitDist x y < 5 * b := fun x y => by
    unfold unitDist
    rw [div_lt_iff₀ hq]
    have h1 : (2 * torusDist x y : ℝ) ≤ b * m * q := by exact_mod_cast screenUnits_dist_le x y
    have h2 : (m : ℝ) ≤ 9 := by exact_mod_cast hm
    have h3 : (b * m * q : ℝ) ≤ b * 9 * q := by gcongr
    nlinarith [mul_pos hb hq]
  have hfar : ∀ (x y : Site (b * m * q)) (k : ℕ), 4 ≤ k → ¬ ((k + 1) * b : ℝ) ≤ unitDist x y :=
    fun x y k hk h1 => by
      have h2 : (4 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [hdist x y]
  refine ⟨fun c => ?_, fun c k hk => ?_, fun x y k hk hxy => absurd hxy (hfar x y k hk)⟩
  · refine (integral_mono_of_nonneg (ae_of_all _ fun w => Finset.sum_nonneg fun y _ =>
      mul_nonneg (Even.pow_nonneg (by decide) _) (sq_nonneg _))
      (integrable_const (4 * (5 * (l * b)) ^ 4)) (ae_of_all _ fun w => ?_)).trans ?_
    · simp only []
      have h1 := screenUnits_col (gluePot b q m s.M fun c => (w c).2.2)
        (screenUnits_add_nonneg h h0 w) s.E (centreSite b q m c)
      calc _ ≤ ∑ y, (5 * (l * b)) ^ 4 *
            ‖(startSites s t m w - 1) y (centreSite b q m c)‖ ^ 2 := by
            refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hu : 0 ≤ unitDist (centreSite b q m c) y := by unfold unitDist; positivity
            refine pow_le_pow_left₀ (mul_nonneg hl hu) ?_ 4
            calc _ ≤ l * (5 * b) := mul_le_mul_of_nonneg_left (hdist _ _).le hl
              _ = _ := by ring
        _ ≤ (5 * (l * b)) ^ 4 * 4 := by
            rw [← Finset.mul_sum, screenUnits_sites]
            unfold startHam
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := mul_comm _ _
    · simpa using hP
  · have h1 : ∀ w : Site m → t.Sample, (∑ y,
        if ((k + 1) * b : ℝ) ≤ unitDist (centreSite b q m c) y then
          ‖startSites s t m w y (centreSite b q m c)‖ ^ 2 else 0) = 0 := fun w =>
      Finset.sum_eq_zero fun y _ => ite_eq_right (hfar _ _ k hk)
    simp only [h1, integral_zero]
    positivity

end Units

end AndersonEdge
